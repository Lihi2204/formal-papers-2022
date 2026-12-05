module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Venus Pasandi, Hamid Sadeghian, Mehdi Keshmiri, and Daniele Pucci, "An Integrated Programmable
CPG with Bounded Output", arXiv:2204.07766 (v1), https://arxiv.org/abs/2204.07766 (DOI:
10.1109/TAC.2022.3166715). Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2204_07766.BoundedOutputOscillatorStability

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Bounded Output Oscillator Regularity & Forward Well-Posedness (`arXiv:2204.07766v1`, Sec. 6)

This module proves $\mathcal{C}^1$ regularity (`ContDiff ℝ 1`) of the transformed desired curves,
$\boldsymbol{\psi}$, $\boldsymbol{\psi}_\varphi$, $\boldsymbol{\psi}_t$, the phase feedback, and
the bounded-output programmable oscillator vector field `bmdvoVectorField`, together with
phase-shift periodicity, global target Lipschitz bounds, and global forward ODE existence and
uniqueness on $[t_0, \infty)$.

## Main declarations

* `contDiff_bmdvoDesiredPos`, `contDiff_bmdvoDesiredVel`, `contDiff_bmdvoGa`,
  `contDiff_bmdvoPsi`, `contDiff_bmdvoPsiPhi`, `contDiff_bmdvoPsiT`,
  `contDiff_bmdvoPhaseFeedback`, `contDiff_bmdvoVectorField`: $\mathcal{C}^1$ regularity under
  strict Eq. (17) and $\mathcal{C}^3$ desired trajectory.
* `periodic_phase_bmdvoVectorField`, `norm_bmdvoTarget_sub_le`: phase periodicity and global
  target Lipschitz estimate.
* `bmdvo_exists_unique_forward_solution`: global forward ODE existence and uniqueness under
  Assumptions A3.1–A3.3.

## Source correspondence

* Section 6, Theorem 3,
  and Appendix C.1.

## Formalization Notes

See `README.md#formalization-notes` for Errata 1–3.
-/

public section

namespace Papers.arxiv_2204_07766

open Filter MeasureTheory Set Topology
open scoped Matrix NNReal RealInnerProductSpace

private lemma one_sub_tanh_sq_pos_wp (x : ℝ) : 0 < 1 - Real.tanh x ^ 2 := by
  have h1 := Real.neg_one_lt_tanh x
  have h2 := Real.tanh_lt_one x
  nlinarith

private lemma shapeFst_sub_wp {n : ℕ} (x y : EuclideanSpace ℝ (Fin (2 * n))) :
    shapeFst (x - y) = shapeFst x - shapeFst y :=
  shapeFstCLM.map_sub x y

private lemma shapeSnd_sub_wp {n : ℕ} (x y : EuclideanSpace ℝ (Fin (2 * n))) :
    shapeSnd (x - y) = shapeSnd x - shapeSnd y :=
  shapeSndCLM.map_sub x y

section RegularityAndWellPosedness

private lemma contDiff_toLp_of_coord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {k : WithTop ℕ∞} {g : E → Fin m → ℝ}
    (hg : ∀ i : Fin m, ContDiff ℝ k (fun x ↦ g x i)) :
    ContDiff ℝ k (fun x ↦ WithLp.toLp 2 (g x)) := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm
  change ContDiff ℝ k (fun x ↦ e (g x))
  exact e.contDiff.comp (contDiff_pi.mpr hg)

private lemma contDiff_coord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {k : WithTop ℕ∞} {g : E → EuclideanSpace ℝ (Fin m)}
    (hg : ContDiff ℝ k g) (i : Fin m) :
    ContDiff ℝ k (fun x ↦ (g x i : ℝ)) :=
  ((coordCLM i).contDiff.of_le le_top).comp hg

private lemma contDiff_artanh_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : WithTop ℕ∞} {g : E → ℝ} (hg : ContDiff ℝ k g) (hbd : ∀ x, |g x| < 1) :
    ContDiff ℝ k (fun x ↦ Real.artanh (g x)) := by
  have heq : (fun x ↦ Real.artanh (g x)) =
      fun x ↦ (1 / 2 : ℝ) * Real.log ((1 + g x) / (1 - g x)) := by
    ext x
    exact Real.artanh_eq_half_log (Ioo_subset_Icc_self (abs_lt.mp (hbd x)))
  rw [heq]
  refine contDiff_const.mul (ContDiff.log ((contDiff_const.add hg).div
    (contDiff_const.sub hg) fun x ↦ ?_) fun x ↦ ?_)
  · have := (abs_lt.mp (hbd x)).2; linarith
  · obtain ⟨h1, h2⟩ := abs_lt.mp (hbd x)
    exact ne_of_gt (div_pos (by linarith) (by linarith))

private lemma contDiff_deriv1_wp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContDiff ℝ 3 f) : ContDiff ℝ 2 (deriv f) :=
  ((contDiff_succ_iff_deriv (n := 2)).mp hf).2.2

private lemma contDiff_deriv2_wp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContDiff ℝ 3 f) : ContDiff ℝ 1 (deriv (deriv f)) :=
  ((contDiff_succ_iff_deriv (n := 1)).mp (contDiff_deriv1_wp hf)).2.2

/-- Smoothness (`ContDiff ℝ 1`) of `bmdvoDesiredPos yMin yMax f` when `f ∈ Q` is `C¹`. -/
theorem contDiff_bmdvoDesiredPos {n : ℕ} {yMin yMax dyMax : EuclideanSpace ℝ (Fin n)}
    (hy : ∀ i, yMin i < yMax i) {f : ℝ → EuclideanSpace ℝ (Fin n)}
    (hf : ContDiff ℝ 1 f) (hfQ : IsCurveInQ yMin yMax dyMax f) :
    ContDiff ℝ 1 (bmdvoDesiredPos yMin yMax f) := by
  have heq : bmdvoDesiredPos yMin yMax f =
      fun φ ↦ WithLp.toLp 2 fun i ↦
        Real.artanh ((f φ i - bmdvoYAvg yMin yMax i) / bmdvoDeltaY yMin yMax i) := by
    ext φ i; rfl
  rw [heq]
  refine contDiff_toLp_of_coord fun i ↦ contDiff_artanh_comp ?_ (fun φ ↦
    abs_desiredPosArg_lt_one hy hfQ φ i)
  exact ((contDiff_coord hf i).sub contDiff_const).div_const _

/-- Smoothness (`ContDiff ℝ 1`) of `bmdvoDesiredVel dyMax f` when `f ∈ Q` is `C²`. -/
theorem contDiff_bmdvoDesiredVel {n : ℕ} {yMin yMax dyMax : EuclideanSpace ℝ (Fin n)}
    (hdy : ∀ i, 0 < dyMax i) {f : ℝ → EuclideanSpace ℝ (Fin n)}
    (hf : ContDiff ℝ 2 f) (hfQ : IsCurveInQ yMin yMax dyMax f) :
    ContDiff ℝ 1 (bmdvoDesiredVel dyMax f) := by
  have hdf : ContDiff ℝ 1 (deriv f) := ((contDiff_succ_iff_deriv (n := 1)).mp hf).2.2
  have heq : bmdvoDesiredVel dyMax f =
      fun φ ↦ WithLp.toLp 2 fun i ↦ Real.artanh (deriv f φ i / dyMax i) := by
    ext φ i; rfl
  rw [heq]
  refine contDiff_toLp_of_coord fun i ↦ contDiff_artanh_comp ?_ (fun φ ↦
    abs_desiredVelArg_lt_one hdy hfQ φ i)
  exact (contDiff_coord hdf i).div_const _

/-- Smoothness (`ContDiff ℝ 1`) of `bmdvoGa dyMax f` when `f ∈ Q` is `C³`. -/
theorem contDiff_bmdvoGa {n : ℕ} {yMin yMax dyMax : EuclideanSpace ℝ (Fin n)}
    (hdy : ∀ i, 0 < dyMax i) {f : ℝ → EuclideanSpace ℝ (Fin n)}
    (hf : ContDiff ℝ 3 f) (hfQ : IsCurveInQ yMin yMax dyMax f) :
    ContDiff ℝ 1 (bmdvoGa dyMax f) := by
  have hd2 : ContDiff ℝ 1 (deriv (deriv f)) := contDiff_deriv2_wp hf
  have hgv := contDiff_bmdvoDesiredVel hdy (hf.of_le (by decide)) hfQ
  have heq : bmdvoGa dyMax f = fun φ ↦ WithLp.toLp 2 fun i ↦ bmdvoGa dyMax f φ i := by
    ext φ i; rfl
  rw [heq]
  refine contDiff_toLp_of_coord fun i ↦ ?_
  have hgvi := contDiff_coord hgv i
  have hden : ContDiff ℝ 1 (fun φ ↦
      dyMax i * (1 - Real.tanh (bmdvoDesiredVel dyMax f φ i) ^ 2)) :=
    contDiff_const.mul (contDiff_const.sub (((Real.contDiff_tanh.of_le le_top).comp hgvi).pow 2))
  have hden_ne : ∀ φ, dyMax i * (1 - Real.tanh (bmdvoDesiredVel dyMax f φ i) ^ 2) ≠ 0 := fun φ ↦
    (mul_pos (hdy i) (one_sub_tanh_sq_pos_wp _)).ne'
  have hnum := contDiff_coord hd2 i
  have heq_i : (fun φ ↦ bmdvoGa dyMax f φ i) =
      fun φ ↦ (dyMax i * (1 - Real.tanh (bmdvoDesiredVel dyMax f φ i) ^ 2))⁻¹ *
        (deriv (deriv f) φ i : ℝ) := by
    ext φ; simp [bmdvoGa_apply]
  rw [heq_i]
  exact (hden.inv hden_ne).mul hnum

/-- Smoothness (`ContDiff ℝ 1`) of `(s₁, φ) ↦ bmdvoPsi yMin yMax dyMax f s₁ φ` under
strict Eq. (17) and `ContDiff ℝ 2 f`. -/
theorem contDiff_bmdvoPsi {n : ℕ} {yMin yMax dyMax : EuclideanSpace ℝ (Fin n)}
    (hy : ∀ i, yMin i < yMax i) (hdy : ∀ i, 0 < dyMax i)
    {f : ℝ → EuclideanSpace ℝ (Fin n)} (hf : ContDiff ℝ 2 f)
    {T : ℝ} (hT : 0 < T) (hf_per : Function.Periodic f T)
    (hf_pos_bd : ∀ φ ∈ Icc (0 : ℝ) T, ∀ i, yMin i < f φ i ∧ f φ i < yMax i)
    (hstrict : ∀ φ ∈ Icc (0 : ℝ) T, ∀ i,
      bmdvoDeltaY yMin yMax i ^ 2 * |deriv f φ i| <
        |bmdvoDeltaY yMin yMax i ^ 2 - (f φ i - bmdvoYAvg yMin yMax i) ^ 2| * dyMax i) :
    ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
      bmdvoPsi yMin yMax dyMax f p.1 p.2) := by
  obtain ⟨hfQ, θ, _, hθ_lt, hpsi_bd, _⟩ :=
    psiDefinable_strict hy hdy hf hT hf_per hf_pos_bd hstrict
  have hdf : ContDiff ℝ 1 (deriv f) := ((contDiff_succ_iff_deriv (n := 1)).mp hf).2.2
  have hf1 : ContDiff ℝ 1 f := hf.of_le one_le_two
  have heq : (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ bmdvoPsi yMin yMax dyMax f p.1 p.2) =
      fun p ↦ WithLp.toLp 2 fun i ↦ Real.artanh (bmdvoPsiArg yMin yMax dyMax f p.1 p.2 i) := by
    ext p i; rfl
  rw [heq]
  refine contDiff_toLp_of_coord fun i ↦ contDiff_artanh_comp ?_ (fun p ↦
    (hpsi_bd p.1 p.2 i).trans_lt hθ_lt)
  have hs1i := contDiff_coord (contDiff_fst : ContDiff ℝ 1
    (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ p.1)) i
  have hsnd_cd : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ p.2) := contDiff_snd
  have hfi := contDiff_coord (hf1.comp hsnd_cd) i
  have hdi := contDiff_coord (hdf.comp hsnd_cd) i
  have hnum1 : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
      1 - Real.tanh (p.1 i : ℝ) ^ 2) :=
    contDiff_const.sub (((Real.contDiff_tanh.of_le le_top).comp hs1i).pow 2)
  have hden : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
      1 - ((f p.2 i - bmdvoYAvg yMin yMax i) / bmdvoDeltaY yMin yMax i) ^ 2) :=
    contDiff_const.sub (((hfi.sub contDiff_const).div_const _).pow 2)
  have hden_ne : ∀ p : EuclideanSpace ℝ (Fin n) × ℝ,
      1 - ((f p.2 i - bmdvoYAvg yMin yMax i) / bmdvoDeltaY yMin yMax i) ^ 2 ≠ 0 := fun p ↦ by
    have habs := abs_lt.mp (abs_desiredPosArg_lt_one hy hfQ p.2 i)
    nlinarith [habs.1, habs.2]
  have heq_i : (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        (bmdvoPsiArg yMin yMax dyMax f p.1 p.2 i : ℝ)) =
      fun p ↦ ((1 - Real.tanh (p.1 i : ℝ) ^ 2) /
          (1 - ((f p.2 i - bmdvoYAvg yMin yMax i) / bmdvoDeltaY yMin yMax i) ^ 2)) *
        (deriv f p.2 i / dyMax i) := by
    ext p; simp [bmdvoPsiArg_apply]
  rw [heq_i]
  exact (hnum1.div hden hden_ne).mul (hdi.div_const _)

/-- Smoothness (`ContDiff ℝ 1`) of `(s₁, φ) ↦ bmdvoPsiPhi yMin yMax dyMax f s₁ φ` under
strict Eq. (17) and `ContDiff ℝ 3 f`. -/
theorem contDiff_bmdvoPsiPhi {n : ℕ} {yMin yMax dyMax : EuclideanSpace ℝ (Fin n)}
    (hy : ∀ i, yMin i < yMax i) (hdy : ∀ i, 0 < dyMax i)
    {f : ℝ → EuclideanSpace ℝ (Fin n)} (hf : ContDiff ℝ 3 f)
    {T : ℝ} (hT : 0 < T) (hf_per : Function.Periodic f T)
    (hf_pos_bd : ∀ φ ∈ Icc (0 : ℝ) T, ∀ i, yMin i < f φ i ∧ f φ i < yMax i)
    (hstrict : ∀ φ ∈ Icc (0 : ℝ) T, ∀ i,
      bmdvoDeltaY yMin yMax i ^ 2 * |deriv f φ i| <
        |bmdvoDeltaY yMin yMax i ^ 2 - (f φ i - bmdvoYAvg yMin yMax i) ^ 2| * dyMax i) :
    ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
      bmdvoPsiPhi yMin yMax dyMax f p.1 p.2) := by
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by decide)
  obtain ⟨hfQ, _⟩ := psiDefinable_strict hy hdy hf2 hT hf_per hf_pos_bd hstrict
  have hsnd_cd : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ p.2) := contDiff_snd
  have hpsi := contDiff_bmdvoPsi hy hdy hf2 hT hf_per hf_pos_bd hstrict
  have hgp := (contDiff_bmdvoDesiredPos hy (hf.of_le (by decide)) hfQ).comp hsnd_cd
  have hgv := (contDiff_bmdvoDesiredVel hdy hf2 hfQ).comp hsnd_cd
  have hga := (contDiff_bmdvoGa hdy hf hfQ).comp hsnd_cd
  have heq : (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ bmdvoPsiPhi yMin yMax dyMax f p.1 p.2) =
      fun p ↦ WithLp.toLp 2 fun i ↦ bmdvoPsiPhi yMin yMax dyMax f p.1 p.2 i := by
    ext p i; rfl
  rw [heq]
  refine contDiff_toLp_of_coord fun i ↦ ?_
  have hψi : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
      Real.tanh (bmdvoPsi yMin yMax dyMax f p.1 p.2 i)) :=
    (Real.contDiff_tanh.of_le le_top).comp (contDiff_coord hpsi i)
  have hgpi : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
      Real.tanh (bmdvoDesiredPos yMin yMax f p.2 i)) :=
    (Real.contDiff_tanh.of_le le_top).comp (contDiff_coord hgp i)
  have hgvi : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
      Real.tanh (bmdvoDesiredVel dyMax f p.2 i)) :=
    (Real.contDiff_tanh.of_le le_top).comp (contDiff_coord hgv i)
  have hs1i : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
      Real.tanh (p.1 i)) :=
    (Real.contDiff_tanh.of_le le_top).comp (contDiff_coord (contDiff_fst : ContDiff ℝ 1
      (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ p.1)) i)
  have hgai := contDiff_coord hga i
  have hjPsiInv : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
      (dyMax i * (1 - Real.tanh (bmdvoPsi yMin yMax dyMax f p.1 p.2 i) ^ 2))⁻¹) :=
    (contDiff_const.mul (contDiff_const.sub (hψi.pow 2))).inv fun _ ↦
      (mul_pos (hdy i) (one_sub_tanh_sq_pos_wp _)).ne'
  have hjGpInv : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
      (bmdvoDeltaY yMin yMax i * (1 - Real.tanh (bmdvoDesiredPos yMin yMax f p.2 i) ^ 2))⁻¹) :=
    (contDiff_const.mul (contDiff_const.sub (hgpi.pow 2))).inv fun _ ↦
      (mul_pos (bmdvoDeltaY_pos hy i) (one_sub_tanh_sq_pos_wp _)).ne'
  have hjS1 : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
      bmdvoDeltaY yMin yMax i * (1 - Real.tanh (p.1 i) ^ 2)) :=
    contDiff_const.mul (contDiff_const.sub (hs1i.pow 2))
  have hjGv : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
      dyMax i * (1 - Real.tanh (bmdvoDesiredVel dyMax f p.2 i) ^ 2)) :=
    contDiff_const.mul (contDiff_const.sub (hgvi.pow 2))
  have hterm1 : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
      2 * dyMax i ^ 2 *
          (bmdvoDeltaY yMin yMax i * (1 - Real.tanh (bmdvoDesiredPos yMin yMax f p.2 i) ^ 2))⁻¹ *
          Real.tanh (bmdvoDesiredVel dyMax f p.2 i) ^ 2 *
          Real.tanh (bmdvoDesiredPos yMin yMax f p.2 i)) :=
    (((contDiff_const.mul hjGpInv).mul (hgvi.pow 2)).mul hgpi)
  have hterm2 : ContDiff ℝ 1 (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
      dyMax i * (1 - Real.tanh (bmdvoDesiredVel dyMax f p.2 i) ^ 2) *
        (bmdvoGa dyMax f p.2 i : ℝ)) :=
    hjGv.mul hgai
  have heq_i : (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦
        (bmdvoPsiPhi yMin yMax dyMax f p.1 p.2 i : ℝ)) =
      fun p ↦
        (dyMax i * (1 - Real.tanh (bmdvoPsi yMin yMax dyMax f p.1 p.2 i) ^ 2))⁻¹ *
          (bmdvoDeltaY yMin yMax i * (1 - Real.tanh (p.1 i) ^ 2)) *
          (bmdvoDeltaY yMin yMax i *
            (1 - Real.tanh (bmdvoDesiredPos yMin yMax f p.2 i) ^ 2))⁻¹ *
          (2 * dyMax i ^ 2 *
              (bmdvoDeltaY yMin yMax i *
                (1 - Real.tanh (bmdvoDesiredPos yMin yMax f p.2 i) ^ 2))⁻¹ *
              Real.tanh (bmdvoDesiredVel dyMax f p.2 i) ^ 2 *
              Real.tanh (bmdvoDesiredPos yMin yMax f p.2 i) +
            dyMax i * (1 - Real.tanh (bmdvoDesiredVel dyMax f p.2 i) ^ 2) *
              (bmdvoGa dyMax f p.2 i : ℝ)) := by
    ext p; simp [bmdvoPsiPhi_apply]
  rw [heq_i]
  exact ((hjPsiInv.mul hjS1).mul hjGpInv).mul (hterm1.add hterm2)

/-- Smoothness (`ContDiff ℝ 1`) of `(s₁, s₂, φ) ↦ bmdvoPsiT yMin yMax dyMax f s₁ s₂ φ` under
strict Eq. (17) and `ContDiff ℝ 2 f`. -/
theorem contDiff_bmdvoPsiT {n : ℕ} {yMin yMax dyMax : EuclideanSpace ℝ (Fin n)}
    (hy : ∀ i, yMin i < yMax i) (hdy : ∀ i, 0 < dyMax i)
    {f : ℝ → EuclideanSpace ℝ (Fin n)} (hf : ContDiff ℝ 2 f)
    {T : ℝ} (hT : 0 < T) (hf_per : Function.Periodic f T)
    (hf_pos_bd : ∀ φ ∈ Icc (0 : ℝ) T, ∀ i, yMin i < f φ i ∧ f φ i < yMax i)
    (hstrict : ∀ φ ∈ Icc (0 : ℝ) T, ∀ i,
      bmdvoDeltaY yMin yMax i ^ 2 * |deriv f φ i| <
        |bmdvoDeltaY yMin yMax i ^ 2 - (f φ i - bmdvoYAvg yMin yMax i) ^ 2| * dyMax i) :
    ContDiff ℝ 1 (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ ↦
      bmdvoPsiT yMin yMax dyMax f q.1 q.2.1 q.2.2) := by
  obtain ⟨hfQ, _⟩ := psiDefinable_strict hy hdy hf hT hf_per hf_pos_bd hstrict
  have hfst : ContDiff ℝ 1
      (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ ↦ q.1) :=
    contDiff_fst
  have hsnd1 : ContDiff ℝ 1 (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ ↦
      q.2.1) := contDiff_fst.comp contDiff_snd
  have hsnd2 : ContDiff ℝ 1 (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ ↦
      q.2.2) := contDiff_snd.comp contDiff_snd
  have hpsi := (contDiff_bmdvoPsi hy hdy hf hT hf_per hf_pos_bd hstrict).comp (hfst.prodMk hsnd2)
  have hgp := (contDiff_bmdvoDesiredPos hy (hf.of_le one_le_two) hfQ).comp hsnd2
  have hgv := (contDiff_bmdvoDesiredVel hdy hf hfQ).comp hsnd2
  have heq : (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ ↦
        bmdvoPsiT yMin yMax dyMax f q.1 q.2.1 q.2.2) =
      fun q ↦ WithLp.toLp 2 fun i ↦ bmdvoPsiT yMin yMax dyMax f q.1 q.2.1 q.2.2 i := by
    ext q i; rfl
  rw [heq]
  refine contDiff_toLp_of_coord fun i ↦ ?_
  have hψi : ContDiff ℝ 1 (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ ↦
      Real.tanh (bmdvoPsi yMin yMax dyMax f q.1 q.2.2 i)) :=
    (Real.contDiff_tanh.of_le le_top).comp (contDiff_coord hpsi i)
  have hgpi : ContDiff ℝ 1 (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ ↦
      Real.tanh (bmdvoDesiredPos yMin yMax f q.2.2 i)) :=
    (Real.contDiff_tanh.of_le le_top).comp (contDiff_coord hgp i)
  have hgvi : ContDiff ℝ 1 (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ ↦
      Real.tanh (bmdvoDesiredVel dyMax f q.2.2 i)) :=
    (Real.contDiff_tanh.of_le le_top).comp (contDiff_coord hgv i)
  have hs1i : ContDiff ℝ 1 (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ ↦
      Real.tanh (q.1 i)) :=
    (Real.contDiff_tanh.of_le le_top).comp (contDiff_coord hfst i)
  have hs2i : ContDiff ℝ 1 (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ ↦
      Real.tanh (q.2.1 i)) :=
    (Real.contDiff_tanh.of_le le_top).comp (contDiff_coord hsnd1 i)
  have hjPsiInv : ContDiff ℝ 1 (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ ↦
      (dyMax i * (1 - Real.tanh (bmdvoPsi yMin yMax dyMax f q.1 q.2.2 i) ^ 2))⁻¹) :=
    (contDiff_const.mul (contDiff_const.sub (hψi.pow 2))).inv fun _ ↦
      (mul_pos (hdy i) (one_sub_tanh_sq_pos_wp _)).ne'
  have hjGpInv : ContDiff ℝ 1 (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ ↦
      (bmdvoDeltaY yMin yMax i * (1 - Real.tanh (bmdvoDesiredPos yMin yMax f q.2.2 i) ^ 2))⁻¹) :=
    (contDiff_const.mul (contDiff_const.sub (hgpi.pow 2))).inv fun _ ↦
      (mul_pos (bmdvoDeltaY_pos hy i) (one_sub_tanh_sq_pos_wp _)).ne'
  have heq_i : (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ ↦
        (bmdvoPsiT yMin yMax dyMax f q.1 q.2.1 q.2.2 i : ℝ)) =
      fun q ↦
        (-2 : ℝ) *
          (dyMax i * (1 - Real.tanh (bmdvoPsi yMin yMax dyMax f q.1 q.2.2 i) ^ 2))⁻¹ *
          dyMax i ^ 2 *
          (bmdvoDeltaY yMin yMax i * (1 - Real.tanh (bmdvoDesiredPos yMin yMax f q.2.2 i) ^ 2))⁻¹ *
          Real.tanh (bmdvoDesiredVel dyMax f q.2.2 i) *
            Real.tanh (q.1 i) * Real.tanh (q.2.1 i) := by
    ext q; simp [bmdvoPsiT_apply]
  rw [heq_i]
  exact ((((((contDiff_const.mul hjPsiInv).mul contDiff_const).mul hjGpInv).mul hgvi).mul
    hs1i).mul hs2i)

/-- Smoothness (`ContDiff ℝ 1`) of `bmdvoPhaseFeedback B K D yMin yMax dyMax f` under
strict Eq. (17) and `ContDiff ℝ 3 f`. -/
theorem contDiff_bmdvoPhaseFeedback {n : ℕ} (B K D : Matrix (Fin n) (Fin n) ℝ)
    {yMin yMax dyMax : EuclideanSpace ℝ (Fin n)}
    (hy : ∀ i, yMin i < yMax i) (hdy : ∀ i, 0 < dyMax i)
    {f : ℝ → EuclideanSpace ℝ (Fin n)} (hf : ContDiff ℝ 3 f)
    {T : ℝ} (hT : 0 < T) (hf_per : Function.Periodic f T)
    (hf_pos_bd : ∀ φ ∈ Icc (0 : ℝ) T, ∀ i, yMin i < f φ i ∧ f φ i < yMax i)
    (hstrict : ∀ φ ∈ Icc (0 : ℝ) T, ∀ i,
      bmdvoDeltaY yMin yMax i ^ 2 * |deriv f φ i| <
        |bmdvoDeltaY yMin yMax i ^ 2 - (f φ i - bmdvoYAvg yMin yMax i) ^ 2| * dyMax i) :
    ContDiff ℝ 1 (bmdvoPhaseFeedback B K D yMin yMax dyMax f) := by
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by decide)
  obtain ⟨hfQ, _⟩ := psiDefinable_strict hy hdy hf2 hT hf_per hf_pos_bd hstrict
  have hs1 : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin (2 * n + 1)) ↦
      shapeFst (stateShape z)) :=
    (shapeFstCLM.contDiff.comp stateShapeCLM.contDiff).of_le le_top
  have hs2 : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin (2 * n + 1)) ↦
      shapeSnd (stateShape z)) :=
    (shapeSndCLM.contDiff.comp stateShapeCLM.contDiff).of_le le_top
  have hph : ContDiff ℝ 1 (statePhase (n := n)) := statePhaseCLM.contDiff.of_le le_top
  have hgp := (contDiff_bmdvoDesiredPos hy (hf.of_le (by decide)) hfQ).comp hph
  have hgv := (contDiff_bmdvoDesiredVel hdy hf2 hfQ).comp hph
  have hpsi := (contDiff_bmdvoPsi hy hdy hf2 hT hf_per hf_pos_bd hstrict).comp (hs1.prodMk hph)
  have hpsiPhi := (contDiff_bmdvoPsiPhi hy hdy hf hT hf_per hf_pos_bd hstrict).comp (hs1.prodMk hph)
  have he1 : ContDiff ℝ 1 (bmdvoErr1 yMin yMax f) := hs1.sub hgp
  have he2 : ContDiff ℝ 1 (bmdvoErr2 yMin yMax dyMax f) := hs2.sub hpsi
  have hgp' : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin (2 * n + 1)) ↦
      matMulVec (bmdvoJacInvDiag (bmdvoDeltaY yMin yMax)
        (bmdvoDesiredPos yMin yMax f (statePhase z)))
        (matMulVec (diagVec dyMax) (vecTanh (bmdvoDesiredVel dyMax f (statePhase z))))) := by
    have heq : (fun z : EuclideanSpace ℝ (Fin (2 * n + 1)) ↦
          matMulVec (bmdvoJacInvDiag (bmdvoDeltaY yMin yMax)
            (bmdvoDesiredPos yMin yMax f (statePhase z)))
            (matMulVec (diagVec dyMax) (vecTanh (bmdvoDesiredVel dyMax f (statePhase z))))) =
        fun z ↦ WithLp.toLp 2 fun i ↦
          (bmdvoDeltaY yMin yMax i *
            (1 - Real.tanh (bmdvoDesiredPos yMin yMax f (statePhase z) i) ^ 2))⁻¹ *
            (dyMax i * Real.tanh (bmdvoDesiredVel dyMax f (statePhase z) i)) := by
      ext z i
      simp only [matMulVec_apply, bmdvoJacInvDiag_def, diagVec_def, Matrix.mulVec_diagonal,
        vecTanh_apply]
    rw [heq]
    refine contDiff_toLp_of_coord fun i ↦ ?_
    have hgpi : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin (2 * n + 1)) ↦
        Real.tanh (bmdvoDesiredPos yMin yMax f (statePhase z) i)) :=
      (Real.contDiff_tanh.of_le le_top).comp (contDiff_coord hgp i)
    have hgvi : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin (2 * n + 1)) ↦
        Real.tanh (bmdvoDesiredVel dyMax f (statePhase z) i)) :=
      (Real.contDiff_tanh.of_le le_top).comp (contDiff_coord hgv i)
    have hjGpInv : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin (2 * n + 1)) ↦
        (bmdvoDeltaY yMin yMax i *
          (1 - Real.tanh (bmdvoDesiredPos yMin yMax f (statePhase z) i) ^ 2))⁻¹) :=
      (contDiff_const.mul (contDiff_const.sub (hgpi.pow 2))).inv fun _ ↦
        (mul_pos (bmdvoDeltaY_pos hy i) (one_sub_tanh_sq_pos_wp _)).ne'
    exact hjGpInv.mul (contDiff_const.mul hgvi)
  have hw1 : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin (2 * n + 1)) ↦
      matMulVec Dᵀ (bmdvoErr1 yMin yMax f z) + matMulVec Bᵀ (bmdvoErr2 yMin yMax dyMax f z)) :=
    ((matMulVecCLM Dᵀ).contDiff.of_le le_top |>.comp he1).add
      ((matMulVecCLM Bᵀ).contDiff.of_le le_top |>.comp he2)
  have hw2 : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin (2 * n + 1)) ↦
      matMulVec Bᵀ (bmdvoErr1 yMin yMax f z) + matMulVec Kᵀ (bmdvoErr2 yMin yMax dyMax f z)) :=
    ((matMulVecCLM Bᵀ).contDiff.of_le le_top |>.comp he1).add
      ((matMulVecCLM Kᵀ).contDiff.of_le le_top |>.comp he2)
  exact (hw1.inner ℝ hgp').add (hw2.inner ℝ hpsiPhi)

/-- Smoothness (`ContDiff ℝ 1`) of `bmdvoVectorField B K D γ yMin yMax dyMax f` under
strict Eq. (17) and `ContDiff ℝ 3 f`. -/
theorem contDiff_bmdvoVectorField {n : ℕ} (B K D : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ)
    {yMin yMax dyMax : EuclideanSpace ℝ (Fin n)}
    (hy : ∀ i, yMin i < yMax i) (hdy : ∀ i, 0 < dyMax i)
    {f : ℝ → EuclideanSpace ℝ (Fin n)} (hf : ContDiff ℝ 3 f)
    {T : ℝ} (hT : 0 < T) (hf_per : Function.Periodic f T)
    (hf_pos_bd : ∀ φ ∈ Icc (0 : ℝ) T, ∀ i, yMin i < f φ i ∧ f φ i < yMax i)
    (hstrict : ∀ φ ∈ Icc (0 : ℝ) T, ∀ i,
      bmdvoDeltaY yMin yMax i ^ 2 * |deriv f φ i| <
        |bmdvoDeltaY yMin yMax i ^ 2 - (f φ i - bmdvoYAvg yMin yMax i) ^ 2| * dyMax i) :
    ContDiff ℝ 1 (bmdvoVectorField B K D γ yMin yMax dyMax f) := by
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by decide)
  obtain ⟨hfQ, _⟩ := psiDefinable_strict hy hdy hf2 hT hf_per hf_pos_bd hstrict
  have hs1 : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin (2 * n + 1)) ↦
      shapeFst (stateShape z)) :=
    (shapeFstCLM.contDiff.comp stateShapeCLM.contDiff).of_le le_top
  have hs2 : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin (2 * n + 1)) ↦
      shapeSnd (stateShape z)) :=
    (shapeSndCLM.contDiff.comp stateShapeCLM.contDiff).of_le le_top
  have hph : ContDiff ℝ 1 (statePhase (n := n)) := statePhaseCLM.contDiff.of_le le_top
  have hgp := (contDiff_bmdvoDesiredPos hy (hf.of_le (by decide)) hfQ).comp hph
  have hpsi := (contDiff_bmdvoPsi hy hdy hf2 hT hf_per hf_pos_bd hstrict).comp (hs1.prodMk hph)
  have hpsiPhi := (contDiff_bmdvoPsiPhi hy hdy hf hT hf_per hf_pos_bd hstrict).comp (hs1.prodMk hph)
  have hpsiT := (contDiff_bmdvoPsiT hy hdy hf2 hT hf_per hf_pos_bd hstrict).comp
    (hs1.prodMk (hs2.prodMk hph))
  have he1 : ContDiff ℝ 1 (bmdvoErr1 yMin yMax f) := hs1.sub hgp
  have he2 : ContDiff ℝ 1 (bmdvoErr2 yMin yMax dyMax f) := hs2.sub hpsi
  have hfb := contDiff_bmdvoPhaseFeedback B K D hy hdy hf hT hf_per hf_pos_bd hstrict
  have hflux : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin (2 * n + 1)) ↦
      matMulVec (bmdvoJacInvDiag (bmdvoDeltaY yMin yMax) (shapeFst (stateShape z)))
        (matMulVec (diagVec dyMax) (vecTanh (shapeSnd (stateShape z))))) := by
    have heq : (fun z : EuclideanSpace ℝ (Fin (2 * n + 1)) ↦
          matMulVec (bmdvoJacInvDiag (bmdvoDeltaY yMin yMax) (shapeFst (stateShape z)))
            (matMulVec (diagVec dyMax) (vecTanh (shapeSnd (stateShape z))))) =
        fun z ↦ WithLp.toLp 2 fun i ↦
          (bmdvoDeltaY yMin yMax i * (1 - Real.tanh (shapeFst (stateShape z) i) ^ 2))⁻¹ *
            (dyMax i * Real.tanh (shapeSnd (stateShape z) i)) := by
      ext z i
      simp only [matMulVec_apply, bmdvoJacInvDiag_def, diagVec_def, Matrix.mulVec_diagonal,
        vecTanh_apply]
    rw [heq]
    refine contDiff_toLp_of_coord fun i ↦ ?_
    have hs1i : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin (2 * n + 1)) ↦
        Real.tanh (shapeFst (stateShape z) i)) :=
      (Real.contDiff_tanh.of_le le_top).comp (contDiff_coord hs1 i)
    have hs2i : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin (2 * n + 1)) ↦
        Real.tanh (shapeSnd (stateShape z) i)) :=
      (Real.contDiff_tanh.of_le le_top).comp (contDiff_coord hs2 i)
    have hjS1Inv : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin (2 * n + 1)) ↦
        (bmdvoDeltaY yMin yMax i * (1 - Real.tanh (shapeFst (stateShape z) i) ^ 2))⁻¹) :=
      (contDiff_const.mul (contDiff_const.sub (hs1i.pow 2))).inv fun _ ↦
        (mul_pos (bmdvoDeltaY_pos hy i) (one_sub_tanh_sq_pos_wp _)).ne'
    exact hjS1Inv.mul (contDiff_const.mul hs2i)
  have hflux_diff : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin (2 * n + 1)) ↦
      matMulVec (bmdvoJacInvDiag (bmdvoDeltaY yMin yMax) (shapeFst (stateShape z)) * diagVec dyMax)
        (vecTanh (shapeSnd (stateShape z)) -
          vecTanh (bmdvoPsi yMin yMax dyMax f (shapeFst (stateShape z)) (statePhase z)))) := by
    have heq : (fun z : EuclideanSpace ℝ (Fin (2 * n + 1)) ↦
          matMulVec (bmdvoJacInvDiag (bmdvoDeltaY yMin yMax) (shapeFst (stateShape z)) *
              diagVec dyMax)
            (vecTanh (shapeSnd (stateShape z)) -
              vecTanh (bmdvoPsi yMin yMax dyMax f (shapeFst (stateShape z)) (statePhase z)))) =
        fun z ↦ WithLp.toLp 2 fun i ↦
          (bmdvoDeltaY yMin yMax i * (1 - Real.tanh (shapeFst (stateShape z) i) ^ 2))⁻¹ *
            dyMax i * (Real.tanh (shapeSnd (stateShape z) i) -
              Real.tanh (bmdvoPsi yMin yMax dyMax f
                (shapeFst (stateShape z)) (statePhase z) i)) := by
      ext z i
      simp only [matMulVec_apply, bmdvoJacInvDiag_def, diagVec_def, Matrix.diagonal_mul_diagonal,
        Matrix.mulVec_diagonal, PiLp.sub_apply, vecTanh_apply]
    rw [heq]
    refine contDiff_toLp_of_coord fun i ↦ ?_
    have hs1i : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin (2 * n + 1)) ↦
        Real.tanh (shapeFst (stateShape z) i)) :=
      (Real.contDiff_tanh.of_le le_top).comp (contDiff_coord hs1 i)
    have hs2i : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin (2 * n + 1)) ↦
        Real.tanh (shapeSnd (stateShape z) i)) :=
      (Real.contDiff_tanh.of_le le_top).comp (contDiff_coord hs2 i)
    have hψi : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin (2 * n + 1)) ↦
        Real.tanh (bmdvoPsi yMin yMax dyMax f (shapeFst (stateShape z)) (statePhase z) i)) :=
      (Real.contDiff_tanh.of_le le_top).comp (contDiff_coord hpsi i)
    have hjS1Inv : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin (2 * n + 1)) ↦
        (bmdvoDeltaY yMin yMax i * (1 - Real.tanh (shapeFst (stateShape z) i) ^ 2))⁻¹) :=
      (contDiff_const.mul (contDiff_const.sub (hs1i.pow 2))).inv fun _ ↦
        (mul_pos (bmdvoDeltaY_pos hy i) (one_sub_tanh_sq_pos_wp _)).ne'
    exact (hjS1Inv.mul contDiff_const).mul (hs2i.sub hψi)
  have hBD : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin (2 * n + 1)) ↦
      matMulVec (B⁻¹ * D *
        bmdvoJacInvDiag (bmdvoDeltaY yMin yMax) (shapeFst (stateShape z)) * diagVec dyMax)
        (vecTanh (shapeSnd (stateShape z)) -
          vecTanh (bmdvoPsi yMin yMax dyMax f (shapeFst (stateShape z)) (statePhase z)))) := by
    have heq : (fun z : EuclideanSpace ℝ (Fin (2 * n + 1)) ↦
          matMulVec (B⁻¹ * D *
            bmdvoJacInvDiag (bmdvoDeltaY yMin yMax) (shapeFst (stateShape z)) * diagVec dyMax)
            (vecTanh (shapeSnd (stateShape z)) -
              vecTanh (bmdvoPsi yMin yMax dyMax f (shapeFst (stateShape z)) (statePhase z)))) =
        fun z ↦ matMulVec (B⁻¹ * D)
          (matMulVec (bmdvoJacInvDiag (bmdvoDeltaY yMin yMax) (shapeFst (stateShape z)) *
            diagVec dyMax)
            (vecTanh (shapeSnd (stateShape z)) -
              vecTanh (bmdvoPsi yMin yMax dyMax f (shapeFst (stateShape z)) (statePhase z)))) := by
      ext z i
      simp only [← matMulVec_mul, Matrix.mul_assoc]
    rw [heq]
    exact (matMulVecCLM (B⁻¹ * D)).contDiff.of_le le_top |>.comp hflux_diff
  have hds2 : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin (2 * n + 1)) ↦
      bmdvoPsiPhi yMin yMax dyMax f (shapeFst (stateShape z)) (statePhase z) +
        bmdvoPsiT yMin yMax dyMax f (shapeFst (stateShape z))
          (shapeSnd (stateShape z)) (statePhase z) -
        matMulVec B (bmdvoErr1 yMin yMax f z) -
        matMulVec K (bmdvoErr2 yMin yMax dyMax f z) -
        matMulVec (B⁻¹ * D *
          bmdvoJacInvDiag (bmdvoDeltaY yMin yMax) (shapeFst (stateShape z)) * diagVec dyMax)
          (vecTanh (shapeSnd (stateShape z)) -
            vecTanh (bmdvoPsi yMin yMax dyMax f (shapeFst (stateShape z)) (statePhase z)))) :=
    ((((hpsiPhi.add hpsiT).sub ((matMulVecCLM B).contDiff.of_le le_top |>.comp he1)).sub
      ((matMulVecCLM K).contDiff.of_le le_top |>.comp he2)).sub hBD)
  have hshape := (mkShapeCLM.contDiff.of_le le_top).comp (hflux.prodMk hds2)
  have hdφ : ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin (2 * n + 1)) ↦
      1 + γ * bmdvoPhaseFeedback B K D yMin yMax dyMax f z) :=
    contDiff_const.add (contDiff_const.mul hfb)
  exact (mkStateCLM.contDiff.of_le le_top).comp (hshape.prodMk hdφ)

/-- Phase-shift periodicity of `bmdvoPsi`, `bmdvoPsiPhi`, `bmdvoPsiT`, and `bmdvoVectorField`
for `T`-periodic `f`. -/
theorem periodic_phase_bmdvoVectorField {n : ℕ} (B K D : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ)
    (yMin yMax dyMax : EuclideanSpace ℝ (Fin n))
    {f : ℝ → EuclideanSpace ℝ (Fin n)} {T : ℝ} (hf_per : Function.Periodic f T)
    (z : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    bmdvoVectorField B K D γ yMin yMax dyMax f (mkState (stateShape z) (statePhase z + T)) =
      bmdvoVectorField B K D γ yMin yMax dyMax f z := by
  have hd1 := periodic_deriv_of_periodic hf_per
  have hd2 := periodic_deriv_of_periodic hd1
  have hgp : bmdvoDesiredPos yMin yMax f (statePhase z + T) =
      bmdvoDesiredPos yMin yMax f (statePhase z) := by
    ext i; simp [bmdvoDesiredPos_apply, hf_per (statePhase z)]
  have hgv : bmdvoDesiredVel dyMax f (statePhase z + T) =
      bmdvoDesiredVel dyMax f (statePhase z) := by
    ext i; simp [bmdvoDesiredVel_apply, hd1 (statePhase z)]
  have hga : bmdvoGa dyMax f (statePhase z + T) = bmdvoGa dyMax f (statePhase z) := by
    ext i; simp [bmdvoGa_apply, hgv, hd2 (statePhase z)]
  have hpsi : bmdvoPsi yMin yMax dyMax f (shapeFst (stateShape z)) (statePhase z + T) =
      bmdvoPsi yMin yMax dyMax f (shapeFst (stateShape z)) (statePhase z) := by
    ext i
    simp [bmdvoPsi_apply, bmdvoPsiArg_apply, hf_per (statePhase z), hd1 (statePhase z)]
  have hpsiPhi : bmdvoPsiPhi yMin yMax dyMax f (shapeFst (stateShape z)) (statePhase z + T) =
      bmdvoPsiPhi yMin yMax dyMax f (shapeFst (stateShape z)) (statePhase z) := by
    ext i
    simp [bmdvoPsiPhi_apply, hpsi, hgp, hgv, hga]
  have hpsiT : bmdvoPsiT yMin yMax dyMax f
      (shapeFst (stateShape z)) (shapeSnd (stateShape z)) (statePhase z + T) =
      bmdvoPsiT yMin yMax dyMax f
        (shapeFst (stateShape z)) (shapeSnd (stateShape z)) (statePhase z) := by
    ext i
    simp [bmdvoPsiT_apply, hpsi, hgp, hgv]
  have he1 : bmdvoErr1 yMin yMax f (mkState (stateShape z) (statePhase z + T)) =
      bmdvoErr1 yMin yMax f z := by
    simp [bmdvoErr1_def, hgp]
  have he2 : bmdvoErr2 yMin yMax dyMax f (mkState (stateShape z) (statePhase z + T)) =
      bmdvoErr2 yMin yMax dyMax f z := by
    simp [bmdvoErr2_def, hpsi]
  have hfb : bmdvoPhaseFeedback B K D yMin yMax dyMax f
      (mkState (stateShape z) (statePhase z + T)) =
      bmdvoPhaseFeedback B K D yMin yMax dyMax f z := by
    simp only [bmdvoPhaseFeedback_def, stateShape_mkState, statePhase_mkState,
      he1, he2, hgp, hgv, hpsiPhi]
  simp only [bmdvoVectorField_def, stateShape_mkState, statePhase_mkState,
    he1, he2, hpsi, hpsiPhi, hpsiT, hfb]

/-- Global Lipschitz bound on `bmdvoTarget yMin yMax dyMax f` for `T`-periodic `C³` curves in
`Q`. -/
theorem norm_bmdvoTarget_sub_le {n : ℕ} {yMin yMax dyMax : EuclideanSpace ℝ (Fin n)}
    (hy : ∀ i, yMin i < yMax i) (hdy : ∀ i, 0 < dyMax i)
    {f : ℝ → EuclideanSpace ℝ (Fin n)} (hf : ContDiff ℝ 3 f)
    {T : ℝ} (hT : 0 < T) (hf_per : Function.Periodic f T)
    (hfQ : IsCurveInQ yMin yMax dyMax f) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ a b : ℝ,
      ‖bmdvoTarget yMin yMax dyMax f a - bmdvoTarget yMin yMax dyMax f b‖ ≤ L * |a - b| := by
  have hd1 := periodic_deriv_of_periodic hf_per
  have hd2 := periodic_deriv_of_periodic hd1
  have hgp_cont := (contDiff_bmdvoDesiredPos hy (hf.of_le (by decide)) hfQ).continuous
  have hgv_cont := (contDiff_bmdvoDesiredVel hdy (hf.of_le (by decide)) hfQ).continuous
  have hga_cont := (contDiff_bmdvoGa hdy hf hfQ).continuous
  have hgp_per : ∀ φ : ℝ, bmdvoDesiredPos yMin yMax f (φ + T) = bmdvoDesiredPos yMin yMax f φ :=
    fun φ ↦ by ext i; simp [bmdvoDesiredPos_apply, hf_per φ]
  have hgv_per : ∀ φ : ℝ, bmdvoDesiredVel dyMax f (φ + T) = bmdvoDesiredVel dyMax f φ :=
    fun φ ↦ by ext i; simp [bmdvoDesiredVel_apply, hd1 φ]
  have hgp'_per : Function.Periodic (fun φ : ℝ ↦
      matMulVec (bmdvoJacInvDiag (bmdvoDeltaY yMin yMax) (bmdvoDesiredPos yMin yMax f φ))
        (matMulVec (diagVec dyMax) (vecTanh (bmdvoDesiredVel dyMax f φ)))) T := fun φ ↦ by
    dsimp only; rw [hgp_per φ, hgv_per φ]
  have hgp'_cont : Continuous (fun φ : ℝ ↦
      matMulVec (bmdvoJacInvDiag (bmdvoDeltaY yMin yMax) (bmdvoDesiredPos yMin yMax f φ))
        (matMulVec (diagVec dyMax) (vecTanh (bmdvoDesiredVel dyMax f φ)))) := by
    have heq : (fun φ : ℝ ↦
          matMulVec (bmdvoJacInvDiag (bmdvoDeltaY yMin yMax) (bmdvoDesiredPos yMin yMax f φ))
            (matMulVec (diagVec dyMax) (vecTanh (bmdvoDesiredVel dyMax f φ)))) =
        fun φ ↦ WithLp.toLp 2 fun i ↦
          (bmdvoDeltaY yMin yMax i *
            (1 - Real.tanh (bmdvoDesiredPos yMin yMax f φ i) ^ 2))⁻¹ *
            (dyMax i * Real.tanh (bmdvoDesiredVel dyMax f φ i)) := by
      ext φ i
      simp only [matMulVec_apply, bmdvoJacInvDiag_def, diagVec_def, Matrix.mulVec_diagonal,
        vecTanh_apply]
    rw [heq]
    refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)).symm.continuous.comp
      (continuous_pi fun i ↦ ?_)
    have hgpi : Continuous (fun φ ↦ Real.tanh (bmdvoDesiredPos yMin yMax f φ i)) :=
      Real.continuous_tanh.comp ((coordCLM i).continuous.comp hgp_cont)
    have hgvi : Continuous (fun φ ↦ Real.tanh (bmdvoDesiredVel dyMax f φ i)) :=
      Real.continuous_tanh.comp ((coordCLM i).continuous.comp hgv_cont)
    have hinv : Continuous (fun φ ↦
        (bmdvoDeltaY yMin yMax i * (1 - Real.tanh (bmdvoDesiredPos yMin yMax f φ i) ^ 2))⁻¹) :=
      (continuous_const.mul (continuous_const.sub (hgpi.pow 2))).inv₀ fun _ ↦
        (mul_pos (bmdvoDeltaY_pos hy i) (one_sub_tanh_sq_pos_wp _)).ne'
    exact hinv.mul (continuous_const.mul hgvi)
  have hga_per : Function.Periodic (bmdvoGa dyMax f) T := fun φ ↦ by
    ext i
    simp [bmdvoGa_apply, bmdvoDesiredVel_apply, hd1 φ, hd2 φ]
  obtain ⟨M1, hM1_nn, hM1⟩ := periodic_bounded_norm hgp'_cont hT hgp'_per
  obtain ⟨M2, hM2_nn, hM2⟩ := periodic_bounded_norm hga_cont hT hga_per
  refine ⟨M1 + M2, add_nonneg hM1_nn hM2_nn, fun a b ↦ ?_⟩
  have hgp_ab : ‖bmdvoDesiredPos yMin yMax f a - bmdvoDesiredPos yMin yMax f b‖ ≤ M1 * |a - b| := by
    simpa only [Real.norm_eq_abs] using
      convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun r _ ↦ (hasDerivAt_bmdvoDesiredPos (φ := fun x ↦ x) (φ' := fun _ ↦ 1) hy hdy
          (hf.of_le (by decide)) hfQ (hasDerivAt_id r)).congr_deriv
          (one_smul _ _) |>.hasDerivWithinAt)
        (fun r _ ↦ hM1 r) trivial trivial
  have hgv_ab : ‖bmdvoDesiredVel dyMax f a - bmdvoDesiredVel dyMax f b‖ ≤ M2 * |a - b| := by
    simpa only [Real.norm_eq_abs] using
      convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun r _ ↦ (hasDerivAt_bmdvoDesiredVel (φ := fun x ↦ x) (φ' := fun _ ↦ 1) hdy
          (hf.of_le (by decide)) hfQ (hasDerivAt_id r)).congr_deriv
          (one_smul _ _) |>.hasDerivWithinAt)
        (fun r _ ↦ hM2 r) trivial trivial
  refine le_of_sq_le_sq ?_ (by positivity)
  have hdiff : bmdvoTarget yMin yMax dyMax f a - bmdvoTarget yMin yMax dyMax f b =
      mkShape (bmdvoDesiredPos yMin yMax f a - bmdvoDesiredPos yMin yMax f b)
        (bmdvoDesiredVel dyMax f a - bmdvoDesiredVel dyMax f b) := by
    apply shape_ext <;> simp [shapeFst_sub_wp, shapeSnd_sub_wp]
  rw [hdiff, norm_sq_mkShape]
  have h1 : ‖bmdvoDesiredPos yMin yMax f a - bmdvoDesiredPos yMin yMax f b‖ ^ 2 ≤
      (M1 * |a - b|) ^ 2 := by
    nlinarith [norm_nonneg (bmdvoDesiredPos yMin yMax f a - bmdvoDesiredPos yMin yMax f b),
      mul_nonneg hM1_nn (abs_nonneg (a - b))]
  have h2 : ‖bmdvoDesiredVel dyMax f a - bmdvoDesiredVel dyMax f b‖ ^ 2 ≤ (M2 * |a - b|) ^ 2 := by
    nlinarith [norm_nonneg (bmdvoDesiredVel dyMax f a - bmdvoDesiredVel dyMax f b),
      mul_nonneg hM2_nn (abs_nonneg (a - b))]
  nlinarith [mul_nonneg (mul_nonneg hM1_nn (abs_nonneg (a - b)))
    (mul_nonneg hM2_nn (abs_nonneg (a - b)))]

/-- Global forward ODE existence and uniqueness on `[t₀, ∞)` for
`bmdvoVectorField B K D γ yMin yMax dyMax f` under Assumptions A3.1–A3.3. -/
theorem bmdvo_exists_unique_forward_solution {n : ℕ} (B K D : Matrix (Fin n) (Fin n) ℝ)
    (hB : B.PosDef) (hK : K.PosDef) (hD : D.PosDef)
    (hB_diag : B.IsDiag) (hK_diag : K.IsDiag) (hD_diag : D.IsDiag)
    (hSchur : (K * B⁻¹ * D - B).PosDef)
    (γ : ℝ) (hγ : 0 ≤ γ)
    {yMin yMax dyMax : EuclideanSpace ℝ (Fin n)}
    (hy : ∀ i, yMin i < yMax i) (hdy : ∀ i, 0 < dyMax i)
    {f : ℝ → EuclideanSpace ℝ (Fin n)} (hf : ContDiff ℝ 3 f)
    {T : ℝ} (hT : 0 < T) (hf_per : Function.Periodic f T)
    (hf_pos_bd : ∀ φ ∈ Icc (0 : ℝ) T, ∀ i, yMin i < f φ i ∧ f φ i < yMax i)
    (hstrict : ∀ φ ∈ Icc (0 : ℝ) T, ∀ i,
      bmdvoDeltaY yMin yMax i ^ 2 * |deriv f φ i| <
        |bmdvoDeltaY yMin yMax i ^ 2 - (f φ i - bmdvoYAvg yMin yMax i) ^ 2| * dyMax i)
    (t₀ : ℝ) (z₀ : EuclideanSpace ℝ (Fin (2 * n + 1))) :
    ∃ z : ℝ → EuclideanSpace ℝ (Fin (2 * n + 1)),
      z t₀ = z₀ ∧ IsForwardSolutionOn (bmdvoVectorField B K D γ yMin yMax dyMax f) z t₀ ∧
      ∀ w : ℝ → EuclideanSpace ℝ (Fin (2 * n + 1)),
        IsForwardSolutionOn (bmdvoVectorField B K D γ yMin yMax dyMax f) w t₀ → w t₀ = z₀ →
          Set.EqOn w z (Ici t₀) := by
  have hf2 : ContDiff ℝ 2 f := hf.of_le (by decide)
  obtain ⟨hfQ, _⟩ := psiDefinable_strict hy hdy hf2 hT hf_per hf_pos_bd hstrict
  have hh : ContDiff ℝ 1 (bmdvoVectorField B K D γ yMin yMax dyMax f) :=
    contDiff_bmdvoVectorField B K D γ hy hdy hf hT hf_per hf_pos_bd hstrict
  have hgp_cont := (contDiff_bmdvoDesiredPos hy (hf.of_le (by decide)) hfQ).continuous
  have hgv_cont := (contDiff_bmdvoDesiredVel hdy hf2 hfQ).continuous
  have hpsi_cont := (contDiff_bmdvoPsi hy hdy hf2 hT hf_per hf_pos_bd hstrict).continuous
  have hV_cont : Continuous (lyapunovV3 B K D yMin yMax dyMax f) := by
    have hs1c : Continuous (fun z : EuclideanSpace ℝ (Fin (2 * n + 1)) ↦
        shapeFst (stateShape z)) :=
      shapeFstCLM.continuous.comp stateShapeCLM.continuous
    have hs2c : Continuous (fun z : EuclideanSpace ℝ (Fin (2 * n + 1)) ↦
        shapeSnd (stateShape z)) :=
      shapeSndCLM.continuous.comp stateShapeCLM.continuous
    have hphc : Continuous (statePhase (n := n)) := statePhaseCLM.continuous
    have hgpc : Continuous (fun z : EuclideanSpace ℝ (Fin (2 * n + 1)) ↦
        bmdvoDesiredPos yMin yMax f (statePhase z)) :=
      hgp_cont.comp hphc
    have hpair1 : Continuous (fun z : EuclideanSpace ℝ (Fin (2 * n + 1)) ↦
        (shapeFst (stateShape z), statePhase z)) :=
      hs1c.prodMk hphc
    have hpsic : Continuous (fun z : EuclideanSpace ℝ (Fin (2 * n + 1)) ↦
        bmdvoPsi yMin yMax dyMax f (shapeFst (stateShape z)) (statePhase z)) := by
      have h0 := Continuous.comp hpsi_cont hpair1
      simpa only [Function.comp_def] using h0
    have he1 : Continuous (bmdvoErr1 yMin yMax f) := by
      have h0 := hs1c.sub hgpc
      exact h0
    have he2 : Continuous (bmdvoErr2 yMin yMax dyMax f) := by
      have h0 := hs2c.sub hpsic
      exact h0
    have herr : Continuous (fun z : EuclideanSpace ℝ (Fin (2 * n + 1)) ↦
        mkShape (bmdvoErr1 yMin yMax f z) (bmdvoErr2 yMin yMax dyMax f z)) := by
      have h0 := mkShapeCLM.continuous.comp (he1.prodMk he2)
      simpa only [Function.comp_def, mkShapeCLM_apply] using h0
    have hquad : Continuous (fun z : EuclideanSpace ℝ (Fin (2 * n + 1)) ↦
        ⟪mkShape (bmdvoErr1 yMin yMax f z) (bmdvoErr2 yMin yMax dyMax f z),
          matMulVec (bmdvoBlockP B K D)
            (mkShape (bmdvoErr1 yMin yMax f z) (bmdvoErr2 yMin yMax dyMax f z))⟫) :=
      herr.inner ((matMulVecCLM (bmdvoBlockP B K D)).continuous.comp herr)
    have hV_eq : lyapunovV3 B K D yMin yMax dyMax f =
        fun z ↦ (1 / 2 : ℝ) *
          ⟪mkShape (bmdvoErr1 yMin yMax f z) (bmdvoErr2 yMin yMax dyMax f z),
            matMulVec (bmdvoBlockP B K D)
              (mkShape (bmdvoErr1 yMin yMax f z) (bmdvoErr2 yMin yMax dyMax f z))⟫ := by
      ext z; exact lyapunovV3_def B K D yMin yMax dyMax f z
    rw [hV_eq]
    exact continuous_const.mul hquad
  have htarg_cont : Continuous (bmdvoTarget yMin yMax dyMax f) :=
    mkShapeCLM.continuous.comp (hgp_cont.prodMk hgv_cont)
  obtain ⟨Mt, _, hMt⟩ := periodic_bounded_norm htarg_cont hT
    (periodic_bmdvoTarget yMin yMax dyMax hf_per)
  obtain ⟨m₁, _, hm₁, _, hbdV⟩ := lyapunovV3_quadratic_bounds hB hK hD hB_diag hK_diag hD_diag
    hSchur hy hdy hf2 hT hf_per hf_pos_bd hstrict
  have hcoercive : ∀ C : ℝ, ∃ R : ℝ,
      ∀ z, lyapunovV3 B K D yMin yMax dyMax f z ≤ C → ‖stateShape z‖ ≤ R := by
    intro C
    refine ⟨Real.sqrt (max C 0 / m₁) + Mt, fun z hzC ↦ ?_⟩
    have hdiff_sq : ‖stateShape z - bmdvoTarget yMin yMax dyMax f (statePhase z)‖ ^ 2 ≤
        max C 0 / m₁ := by
      have h1 := (hbdV z).1
      have h2 : lyapunovV3 B K D yMin yMax dyMax f z ≤ max C 0 := hzC.trans (le_max_left C 0)
      rw [le_div_iff₀ hm₁]
      linarith
    have hdiff : ‖stateShape z - bmdvoTarget yMin yMax dyMax f (statePhase z)‖ ≤
        Real.sqrt (max C 0 / m₁) := by
      refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
      calc ‖stateShape z - bmdvoTarget yMin yMax dyMax f (statePhase z)‖ ^ 2
          ≤ max C 0 / m₁ := hdiff_sq
        _ = Real.sqrt (max C 0 / m₁) ^ 2 :=
            (Real.sq_sqrt (div_nonneg (le_max_right C 0) hm₁.le)).symm
    calc ‖stateShape z‖
        = ‖(stateShape z - bmdvoTarget yMin yMax dyMax f (statePhase z)) +
            bmdvoTarget yMin yMax dyMax f (statePhase z)‖ := by abel_nf
      _ ≤ ‖stateShape z - bmdvoTarget yMin yMax dyMax f (statePhase z)‖ +
            ‖bmdvoTarget yMin yMax dyMax f (statePhase z)‖ := norm_add_le _ _
      _ ≤ Real.sqrt (max C 0 / m₁) + Mt := add_le_add hdiff (hMt _)
  obtain ⟨z, hz0, hzderiv⟩ := exists_forward_solution_of_barrier hh hT
    (periodic_phase_bmdvoVectorField B K D γ yMin yMax dyMax hf_per) hV_cont
    (fun u t hu ↦ (hasDerivWithinAt_lyapunovV3 B K D hB hB_diag hK_diag hD_diag γ hy hdy
      hf2 hT hf_per hf_pos_bd hstrict hu.hasDerivWithinAt).hasDerivAt Filter.univ_mem)
    (fun u ↦ lyapunovV3Deriv_nonpos hB hB_diag hK_diag hD_diag hSchur hy hdy hγ f u)
    hcoercive t₀ z₀
  have hfwd : IsForwardSolutionOn (bmdvoVectorField B K D γ yMin yMax dyMax f) z t₀ :=
    ⟨fun t ht ↦ (hzderiv t ht).continuousAt.continuousWithinAt,
      fun t ht ↦ (hzderiv t ht).hasDerivWithinAt⟩
  refine ⟨z, hz0, hfwd, fun w hw hw0 ↦
    eqOn_Ici_of_isForwardSolution_of_barrier hh hw hfwd (hw0.trans hz0.symm)⟩

end RegularityAndWellPosedness

end Papers.arxiv_2204_07766

end
