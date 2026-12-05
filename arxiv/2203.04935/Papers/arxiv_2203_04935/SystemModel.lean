module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javad Mirzaei, Shahram ShahbazPanahi,
   Raviraj Adve, Navaneetha Gopal, "Deep Generative Models for Downlink Channel Estimation in
   FDD Massive MIMO Systems", arXiv:2203.04935 (v1), https://arxiv.org/abs/2203.04935, DOI:
   https://doi.org/10.1109/TSP.2022.3163671. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Matrix.Mul

import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# System Model for FDD Massive MIMO Channel Estimation

This module formalizes the geometric channel model, uniform linear array and subarray responses,
uplink and downlink least-squares objectives, phase periodicity, constrained/unconstrained
equivalence, and downlink pilot-matrix reformulations from Sections 2, 3, and 6 of
`arXiv:2203.04935v1`. All results use only standard Lean axioms.
-/

noncomputable section

namespace Papers.arxiv_2203_04935

section CarrierAliases

/-- Frequency-independent channel parameters `(α, τ, θ)` stored in `L²`-product order:
index `0` is path gains `α`, index `1` is path delays `τ`, and index `2` is azimuth angles `θ`. -/
public abbrev FreqIndepParam (L : ℕ) : Type :=
  WithLp 2 (Fin 3 → EuclideanSpace ℝ (Fin L))

/-- Uplink channel parameters `(x, φ)` pairing frequency-independent parameters `x` with
frequency-dependent uplink phases `φ`. -/
public abbrev UplinkParam (L : ℕ) : Type :=
  WithLp 2 (FreqIndepParam L × EuclideanSpace ℝ (Fin L))

/-- Latent-space optimization parameters `(z, φ)` pairing a latent vector `z ∈ ℝ^d` with
phases `φ ∈ ℝ^L`. -/
public abbrev LatentParam (d L : ℕ) : Type :=
  WithLp 2 (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin L))

end CarrierAliases

public section

open scoped InnerProductSpace Matrix

/-! ### Parameter Accessors and Euclidean Norms -/

/-- Path-gain vector `α` extracted from a frequency-independent parameter tuple `x`. -/
def paramAlpha {L : ℕ} (x : FreqIndepParam L) : EuclideanSpace ℝ (Fin L) := x 0
theorem paramAlpha_def {L : ℕ} :
    (paramAlpha : FreqIndepParam L → EuclideanSpace ℝ (Fin L)) = fun x ↦ x 0 := by rfl
@[simp, grind =]
theorem paramAlpha_apply {L : ℕ} (x : FreqIndepParam L) : paramAlpha x = x 0 := by rfl

/-- Path-delay vector `τ` extracted from a frequency-independent parameter tuple `x`. -/
def paramTau {L : ℕ} (x : FreqIndepParam L) : EuclideanSpace ℝ (Fin L) := x 1
theorem paramTau_def {L : ℕ} :
    (paramTau : FreqIndepParam L → EuclideanSpace ℝ (Fin L)) = fun x ↦ x 1 := by rfl
@[simp, grind =]
theorem paramTau_apply {L : ℕ} (x : FreqIndepParam L) : paramTau x = x 1 := by rfl

/-- Path azimuth-angle vector `θ` extracted from a frequency-independent parameter tuple `x`. -/
def paramTheta {L : ℕ} (x : FreqIndepParam L) : EuclideanSpace ℝ (Fin L) := x 2
theorem paramTheta_def {L : ℕ} :
    (paramTheta : FreqIndepParam L → EuclideanSpace ℝ (Fin L)) = fun x ↦ x 2 := by rfl
@[simp, grind =]
theorem paramTheta_apply {L : ℕ} (x : FreqIndepParam L) : paramTheta x = x 2 := by rfl

/-- Squared Euclidean norm on `FreqIndepParam L` splits across `α`, `τ`, and `θ`. -/
theorem norm_sq_freqIndepParam {L : ℕ} (x : FreqIndepParam L) :
    ‖x‖ ^ 2 = ‖paramAlpha x‖ ^ 2 + ‖paramTau x‖ ^ 2 + ‖paramTheta x‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2 _ x, Fin.sum_univ_three]; simp [add_assoc]

/-- Inner product on `FreqIndepParam L` splits across `α`, `τ`, and `θ`. -/
theorem inner_freqIndepParam {L : ℕ} (x y : FreqIndepParam L) :
    ⟪x, y⟫_ℝ = ⟪paramAlpha x, paramAlpha y⟫_ℝ + ⟪paramTau x, paramTau y⟫_ℝ +
      ⟪paramTheta x, paramTheta y⟫_ℝ := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [add_assoc]

/-- Squared Euclidean norm on `UplinkParam L` splits across `x` and `φ`. -/
theorem norm_sq_uplinkParam {L : ℕ} (xp : UplinkParam L) :
    ‖xp‖ ^ 2 = ‖xp.fst‖ ^ 2 + ‖xp.snd‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 xp

/-- Inner product on `UplinkParam L` splits across `x` and `φ`. -/
theorem inner_uplinkParam {L : ℕ} (xp yp : UplinkParam L) :
    ⟪xp, yp⟫_ℝ = ⟪xp.fst, yp.fst⟫_ℝ + ⟪xp.snd, yp.snd⟫_ℝ := WithLp.prod_inner_apply xp yp

/-- Squared Euclidean norm on `LatentParam d L` splits across `z` and `φ`. -/
theorem norm_sq_latentParam {d L : ℕ} (p : LatentParam d L) :
    ‖p‖ ^ 2 = ‖p.fst‖ ^ 2 + ‖p.snd‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 p

/-- Inner product on `LatentParam d L` splits across `z` and `φ`. -/
theorem inner_latentParam {d L : ℕ} (p q : LatentParam d L) :
    ⟪p, q⟫_ℝ = ⟪p.fst, q.fst⟫_ℝ + ⟪p.snd, q.snd⟫_ℝ := WithLp.prod_inner_apply p q

/-! ### Uniform Linear Array and Subarray Responses -/

/-- Uniform linear array steering vector of dimension `M` with antenna spacing `dBar`,
wavelength `lam`, and azimuth angle `θ`. -/
def arrayResponse (M : ℕ) (dBar lam θ : ℝ) : EuclideanSpace ℂ (Fin M) :=
  WithLp.toLp 2 fun m : Fin M ↦
    Complex.exp (Complex.I * ↑(2 * Real.pi / lam * dBar * (m.1 : ℝ) * Real.sin θ))
theorem arrayResponse_def :
    arrayResponse = fun (M : ℕ) (dBar lam θ : ℝ) ↦ WithLp.toLp 2 fun m : Fin M ↦
      Complex.exp (Complex.I * ↑(2 * Real.pi / lam * dBar * (m.1 : ℝ) * Real.sin θ)) := by rfl
@[simp, grind =]
theorem arrayResponse_apply (M : ℕ) (dBar lam θ : ℝ) (m : Fin M) :
    arrayResponse M dBar lam θ m =
      Complex.exp (Complex.I * ↑(2 * Real.pi / lam * dBar * (m.1 : ℝ) * Real.sin θ)) := by rfl

/-- Every entry of the uniform linear array response has unit modulus. -/
theorem norm_arrayResponse_entry (M : ℕ) (dBar lam θ : ℝ) (m : Fin M) :
    ‖arrayResponse M dBar lam θ m‖ = 1 := by
  rw [arrayResponse_apply, Complex.norm_exp_I_mul_ofReal]

/-- The squared Euclidean norm of the `M`-element array response equals `M`. -/
theorem norm_sq_arrayResponse (M : ℕ) (dBar lam θ : ℝ) :
    ‖arrayResponse M dBar lam θ‖ ^ 2 = (M : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq]; simp_rw [norm_arrayResponse_entry]; simp

/-- Downlink subarray steering vector indexed in increasing order over `M_dl ⊆ Fin M`. -/
def subArrayResponse {M : ℕ} (M_dl : Finset (Fin M)) (dBar lam θ : ℝ) :
    EuclideanSpace ℂ (Fin M_dl.card) :=
  WithLp.toLp 2 fun i : Fin M_dl.card ↦ arrayResponse M dBar lam θ (M_dl.orderEmbOfFin rfl i)
theorem subArrayResponse_def {M : ℕ} (M_dl : Finset (Fin M)) :
    subArrayResponse M_dl = fun dBar lam θ ↦ WithLp.toLp 2 fun i : Fin M_dl.card ↦
      arrayResponse M dBar lam θ (M_dl.orderEmbOfFin rfl i) := by rfl
@[simp, grind =]
theorem subArrayResponse_apply {M : ℕ} (M_dl : Finset (Fin M)) (dBar lam θ : ℝ)
    (i : Fin M_dl.card) :
    subArrayResponse M_dl dBar lam θ i =
      arrayResponse M dBar lam θ (M_dl.orderEmbOfFin rfl i) := by rfl

/-- Every entry of the subarray response has unit modulus. -/
theorem norm_subArrayResponse_entry {M : ℕ} (M_dl : Finset (Fin M)) (dBar lam θ : ℝ)
    (i : Fin M_dl.card) :
    ‖subArrayResponse M_dl dBar lam θ i‖ = 1 := by
  rw [subArrayResponse_apply, norm_arrayResponse_entry]

/-- The squared Euclidean norm of the subarray response equals `M_dl.card`. -/
theorem norm_sq_subArrayResponse {M : ℕ} (M_dl : Finset (Fin M)) (dBar lam θ : ℝ) :
    ‖subArrayResponse M_dl dBar lam θ‖ ^ 2 = (M_dl.card : ℝ) := by
  rw [EuclideanSpace.norm_sq_eq]; simp_rw [norm_subArrayResponse_entry]; simp

/-! ### Uplink Channel Model and Least-Squares Objective -/

/-- Scalar phase contribution of a single propagation path at subcarrier `k` and antenna `m`. -/
def channelPhase {K : ℕ} (B : ℝ) (k : Fin K) (τ φ θ : ℝ) (lam dBar : ℝ) (m : ℕ) : ℝ :=
  φ + 2 * Real.pi * (k.1 : ℝ) / (K : ℝ) * τ * B +
    2 * Real.pi / lam * dBar * (m : ℝ) * Real.sin θ
theorem channelPhase_def {K : ℕ} :
    (channelPhase : ℝ → Fin K → ℝ → ℝ → ℝ → ℝ → ℝ → ℕ → ℝ) =
      fun (B : ℝ) (k : Fin K) (τ φ θ lam dBar : ℝ) (m : ℕ) ↦
        φ + 2 * Real.pi * (k.1 : ℝ) / (K : ℝ) * τ * B +
          2 * Real.pi / lam * dBar * (m : ℝ) * Real.sin θ := by rfl
@[simp, grind =]
theorem channelPhase_apply {K : ℕ} (B : ℝ) (k : Fin K) (τ φ θ : ℝ) (lam dBar : ℝ) (m : ℕ) :
    channelPhase B k τ φ θ lam dBar m = φ + 2 * Real.pi * (k.1 : ℝ) / (K : ℝ) * τ * B +
      2 * Real.pi / lam * dBar * (m : ℝ) * Real.sin θ := by rfl

/-- Scalar `m`-th antenna entry of the uplink channel vector at subcarrier `k`. -/
def uplinkChannelEntry {L K : ℕ} (B : ℝ) (lam : Fin K → ℝ) (dBar : ℝ) (k : Fin K) (m : ℕ)
    (xp : UplinkParam L) : ℂ :=
  ∑ l : Fin L, (xp.fst 0 l : ℂ) * Complex.exp
    (Complex.I * ↑(channelPhase B k (xp.fst 1 l) (xp.snd l) (xp.fst 2 l) (lam k) dBar m))
theorem uplinkChannelEntry_def {L K : ℕ} :
    (uplinkChannelEntry : ℝ → (Fin K → ℝ) → ℝ → Fin K → ℕ → UplinkParam L → ℂ) =
      fun B lam dBar k m xp ↦ ∑ l : Fin L, (xp.fst 0 l : ℂ) * Complex.exp (Complex.I *
        ↑(channelPhase B k (xp.fst 1 l) (xp.snd l) (xp.fst 2 l) (lam k) dBar m)) := by rfl
@[simp, grind =]
theorem uplinkChannelEntry_apply {L K : ℕ} (B : ℝ) (lam : Fin K → ℝ) (dBar : ℝ) (k : Fin K)
    (m : ℕ) (xp : UplinkParam L) :
    uplinkChannelEntry B lam dBar k m xp = ∑ l : Fin L, (xp.fst 0 l : ℂ) * Complex.exp
      (Complex.I * ↑(channelPhase B k (xp.fst 1 l) (xp.snd l) (xp.fst 2 l) (lam k) dBar m)) :=
  by rfl

/-- Uplink `M`-element channel vector at subcarrier `k`. -/
def uplinkChannel {L M K : ℕ} (dBar B : ℝ) (lam : Fin K → ℝ) (k : Fin K)
    (xp : UplinkParam L) : EuclideanSpace ℂ (Fin M) :=
  WithLp.toLp 2 fun m : Fin M ↦ uplinkChannelEntry B lam dBar k m.1 xp
theorem uplinkChannel_def {L M K : ℕ} :
    (uplinkChannel : ℝ → ℝ → (Fin K → ℝ) → Fin K → UplinkParam L → EuclideanSpace ℂ (Fin M)) =
      fun dBar B lam k xp ↦ WithLp.toLp 2 fun m : Fin M ↦ uplinkChannelEntry B lam dBar k m.1 xp :=
  by rfl
@[simp, grind =]
theorem uplinkChannel_apply {L M K : ℕ} (dBar B : ℝ) (lam : Fin K → ℝ) (k : Fin K)
    (xp : UplinkParam L) (m : Fin M) :
    uplinkChannel (M := M) dBar B lam k xp m = uplinkChannelEntry B lam dBar k m.1 xp := by rfl

/-- Decomposition of the uplink channel vector into a sum of scaled array steering vectors. -/
theorem uplinkChannel_eq_sum_arrayResponse {L M K : ℕ} (dBar B : ℝ) (lam : Fin K → ℝ)
    (k : Fin K) (xp : UplinkParam L) :
    uplinkChannel (M := M) dBar B lam k xp = ∑ l : Fin L, ((xp.fst 0 l : ℂ) * Complex.exp
        (Complex.I * ↑(xp.snd l + 2 * Real.pi * (k.1 : ℝ) / (K : ℝ) * xp.fst 1 l * B))) •
      arrayResponse M dBar (lam k) (xp.fst 2 l) := by
  ext m
  simp only [uplinkChannel_apply, uplinkChannelEntry_apply, channelPhase_apply,
    WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, arrayResponse_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  push_cast; rw [mul_add, Complex.exp_add]; ring

/-- Uplink least-squares objective summed over the training subcarrier subset `K_up`. -/
def uplinkLSObjective {L M K : ℕ} (K_up : Finset (Fin K)) (dBar B : ℝ) (lam : Fin K → ℝ)
    (s : Fin K → ℂ) (y : K_up → EuclideanSpace ℂ (Fin M)) (xp : UplinkParam L) : ℝ :=
  ∑ k : K_up, ‖y k - s k.1 • uplinkChannel dBar B lam k.1 xp‖ ^ 2
theorem uplinkLSObjective_def {L M K : ℕ} (K_up : Finset (Fin K)) :
    (uplinkLSObjective (L := L) (M := M) K_up) = fun dBar B lam s y xp ↦
      ∑ k : K_up, ‖y k - s k.1 • uplinkChannel dBar B lam k.1 xp‖ ^ 2 := by rfl
@[simp, grind =]
theorem uplinkLSObjective_apply {L M K : ℕ} (K_up : Finset (Fin K)) (dBar B : ℝ)
    (lam : Fin K → ℝ) (s : Fin K → ℂ) (y : K_up → EuclideanSpace ℂ (Fin M))
    (xp : UplinkParam L) :
    uplinkLSObjective K_up dBar B lam s y xp =
      ∑ k : K_up, ‖y k - s k.1 • uplinkChannel dBar B lam k.1 xp‖ ^ 2 := by rfl

/-- The uplink least-squares objective is nonnegative. -/
theorem uplinkLSObjective_nonneg {L M K : ℕ} (K_up : Finset (Fin K)) (dBar B : ℝ)
    (lam : Fin K → ℝ) (s : Fin K → ℂ) (y : K_up → EuclideanSpace ℂ (Fin M))
    (xp : UplinkParam L) :
    0 ≤ uplinkLSObjective K_up dBar B lam s y xp := by
  rw [uplinkLSObjective_apply]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-! ### Feasible Sets, Phase Periodicity, and Constrained/Unconstrained Equivalence -/

/-- Box constraint set for frequency-independent parameters `(α, τ, θ)`:
nonnegative gains and delays, and azimuth angles in `[0, 2π]`. -/
def feasibleChannelSet (L : ℕ) : Set (FreqIndepParam L) :=
  {x | ∀ l : Fin L, 0 ≤ x 0 l ∧ 0 ≤ x 1 l ∧ x 2 l ∈ Set.Icc 0 (2 * Real.pi)}
theorem feasibleChannelSet_def (L : ℕ) :
    feasibleChannelSet L =
      {x | ∀ l : Fin L, 0 ≤ x 0 l ∧ 0 ≤ x 1 l ∧ x 2 l ∈ Set.Icc 0 (2 * Real.pi)} := by rfl
@[simp, grind =]
theorem mem_feasibleChannelSet_iff {L : ℕ} (x : FreqIndepParam L) :
    x ∈ feasibleChannelSet L ↔
      ∀ l : Fin L, 0 ≤ x 0 l ∧ 0 ≤ x 1 l ∧ x 2 l ∈ Set.Icc 0 (2 * Real.pi) := by rfl

/-- Box constraint set `[0, 2π]^L` for path phases `φ`. -/
def feasiblePhaseSet (L : ℕ) : Set (EuclideanSpace ℝ (Fin L)) :=
  {φ | ∀ l : Fin L, φ l ∈ Set.Icc 0 (2 * Real.pi)}
theorem feasiblePhaseSet_def (L : ℕ) :
    feasiblePhaseSet L = {φ | ∀ l : Fin L, φ l ∈ Set.Icc 0 (2 * Real.pi)} := by rfl
@[simp, grind =]
theorem mem_feasiblePhaseSet_iff {L : ℕ} (φ : EuclideanSpace ℝ (Fin L)) :
    φ ∈ feasiblePhaseSet L ↔ ∀ l : Fin L, φ l ∈ Set.Icc 0 (2 * Real.pi) := by rfl

private theorem cexp_I_mul_add_two_pi_int (r : ℝ) (m : ℤ) :
    Complex.exp (Complex.I * ↑(r + 2 * Real.pi * (m : ℝ))) = Complex.exp (Complex.I * ↑r) := by
  push_cast
  have h :
      Complex.I * (↑r + 2 * ↑Real.pi * ↑m) = Complex.I * ↑r + ↑m * (2 * ↑Real.pi * Complex.I) :=
    by ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Shifting the uplink phase vector by integer multiples of `2π` preserves the uplink channel. -/
theorem uplinkChannel_periodic_phase {L M K : ℕ} (dBar B : ℝ) (lam : Fin K → ℝ) (k : Fin K)
    (x : FreqIndepParam L) (φ : EuclideanSpace ℝ (Fin L)) (m : Fin L → ℤ) :
    uplinkChannel (M := M) dBar B lam k
        (WithLp.toLp 2 (x, φ + WithLp.toLp 2 fun l ↦ (2 * Real.pi) * (m l : ℝ))) =
      uplinkChannel (M := M) dBar B lam k (WithLp.toLp 2 (x, φ)) := by
  ext n
  simp only [uplinkChannel_apply, uplinkChannelEntry_apply, WithLp.toLp_fst, WithLp.toLp_snd,
    PiLp.add_apply, channelPhase_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hshift :
      φ l + 2 * Real.pi * (m l : ℝ) + 2 * Real.pi * (k.1 : ℝ) / (K : ℝ) * x 1 l * B +
          2 * Real.pi / lam k * dBar * (n.1 : ℝ) * Real.sin (x 2 l) =
        (φ l + 2 * Real.pi * (k.1 : ℝ) / (K : ℝ) * x 1 l * B +
          2 * Real.pi / lam k * dBar * (n.1 : ℝ) * Real.sin (x 2 l)) +
          2 * Real.pi * (m l : ℝ) := by ring
  rw [hshift, cexp_I_mul_add_two_pi_int]

/-- Special case of phase periodicity for a uniform integer shift across all `L` paths. -/
theorem uplinkChannel_periodic_phase_const {L M K : ℕ} (dBar B : ℝ) (lam : Fin K → ℝ)
    (k : Fin K) (x : FreqIndepParam L) (φ : EuclideanSpace ℝ (Fin L)) (i : ℤ) :
    uplinkChannel (M := M) dBar B lam k
        (WithLp.toLp 2 (x, φ + WithLp.toLp 2 fun _ ↦ (2 * Real.pi) * (i : ℝ))) =
      uplinkChannel (M := M) dBar B lam k (WithLp.toLp 2 (x, φ)) :=
  uplinkChannel_periodic_phase dBar B lam k x φ fun _ ↦ i

/-- Shifting the uplink phases by integer multiples of `2π` preserves the uplink objective. -/
theorem uplinkLSObjective_periodic {L M K : ℕ} (K_up : Finset (Fin K)) (dBar B : ℝ)
    (lam : Fin K → ℝ) (s : Fin K → ℂ) (y : K_up → EuclideanSpace ℂ (Fin M))
    (x : FreqIndepParam L) (φ : EuclideanSpace ℝ (Fin L)) (m : Fin L → ℤ) :
    uplinkLSObjective K_up dBar B lam s y
        (WithLp.toLp 2 (x, φ + WithLp.toLp 2 fun l ↦ (2 * Real.pi) * (m l : ℝ))) =
      uplinkLSObjective K_up dBar B lam s y (WithLp.toLp 2 (x, φ)) := by
  simp only [uplinkLSObjective_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [uplinkChannel_periodic_phase]

/-- Uniform `2iπ` phase periodicity of the uplink least-squares objective. -/
theorem uplinkLSObjective_periodic_const {L M K : ℕ} (K_up : Finset (Fin K)) (dBar B : ℝ)
    (lam : Fin K → ℝ) (s : Fin K → ℂ) (y : K_up → EuclideanSpace ℂ (Fin M))
    (x : FreqIndepParam L) (φ : EuclideanSpace ℝ (Fin L)) (i : ℤ) :
    uplinkLSObjective K_up dBar B lam s y
        (WithLp.toLp 2 (x, φ + WithLp.toLp 2 fun _ ↦ (2 * Real.pi) * (i : ℝ))) =
      uplinkLSObjective K_up dBar B lam s y (WithLp.toLp 2 (x, φ)) :=
  uplinkLSObjective_periodic K_up dBar B lam s y x φ fun _ ↦ i

/-- Coordinatewise reduction modulo `2π` mapping any phase vector into `[0, 2π]^L`. -/
def phaseModTwoPi (L : ℕ) (φ : EuclideanSpace ℝ (Fin L)) : EuclideanSpace ℝ (Fin L) :=
  WithLp.toLp 2 fun l : Fin L ↦ φ l - 2 * Real.pi * (⌊φ l / (2 * Real.pi)⌋ : ℝ)
theorem phaseModTwoPi_def (L : ℕ) :
    phaseModTwoPi L = fun φ : EuclideanSpace ℝ (Fin L) ↦
      WithLp.toLp 2 fun l : Fin L ↦ φ l - 2 * Real.pi * (⌊φ l / (2 * Real.pi)⌋ : ℝ) := by rfl
@[simp, grind =]
theorem phaseModTwoPi_apply (L : ℕ) (φ : EuclideanSpace ℝ (Fin L)) (l : Fin L) :
    phaseModTwoPi L φ l = φ l - 2 * Real.pi * (⌊φ l / (2 * Real.pi)⌋ : ℝ) := by rfl

/-- Reducing any phase vector modulo `2π` lands in the feasible phase box `[0, 2π]^L`. -/
theorem phaseModTwoPi_mem_feasiblePhaseSet (L : ℕ) (φ : EuclideanSpace ℝ (Fin L)) :
    phaseModTwoPi L φ ∈ feasiblePhaseSet L := by
  rw [mem_feasiblePhaseSet_iff]; intro l; rw [phaseModTwoPi_apply]
  have hpi : 0 < 2 * Real.pi := Real.two_pi_pos
  have h1 : 2 * Real.pi * (⌊φ l / (2 * Real.pi)⌋ : ℝ) ≤ φ l :=
    (le_div_iff₀' hpi).mp (Int.floor_le _)
  have h2 : φ l < 2 * Real.pi * ((⌊φ l / (2 * Real.pi)⌋ : ℝ) + 1) :=
    (div_lt_iff₀' hpi).mp (Int.lt_floor_add_one _)
  constructor <;> linarith

private theorem phaseModTwoPi_eq_add (L : ℕ) (φ : EuclideanSpace ℝ (Fin L)) :
    phaseModTwoPi L φ =
      φ + WithLp.toLp 2 fun l ↦ (2 * Real.pi) * ((-⌊φ l / (2 * Real.pi)⌋ : ℤ) : ℝ) := by
  ext l; simp only [phaseModTwoPi_apply, PiLp.add_apply, Int.cast_neg]; ring

/-- The uplink objective is invariant under replacing `φ` with `phaseModTwoPi L φ`. -/
theorem uplinkLSObjective_phaseModTwoPi {L M K : ℕ} (K_up : Finset (Fin K)) (dBar B : ℝ)
    (lam : Fin K → ℝ) (s : Fin K → ℂ) (y : K_up → EuclideanSpace ℂ (Fin M))
    (x : FreqIndepParam L) (φ : EuclideanSpace ℝ (Fin L)) :
    uplinkLSObjective K_up dBar B lam s y (WithLp.toLp 2 (x, phaseModTwoPi L φ)) =
      uplinkLSObjective K_up dBar B lam s y (WithLp.toLp 2 (x, φ)) := by
  rw [phaseModTwoPi_eq_add]; exact uplinkLSObjective_periodic K_up dBar B lam s y x φ _

private theorem zero_mem_feasiblePhaseSet (L : ℕ) :
    (0 : EuclideanSpace ℝ (Fin L)) ∈ feasiblePhaseSet L := by
  rw [mem_feasiblePhaseSet_iff]; exact fun _ ↦ ⟨le_rfl, Real.two_pi_pos.le⟩

private theorem sInf_range_eq_image_subset {β : Type*} (f : β → ℝ) (S : Set β) (b₀ : β)
    (hb₀ : b₀ ∈ S) (hnonneg : ∀ b, 0 ≤ f b) (hproj : ∀ b, ∃ b' ∈ S, f b' = f b) :
    sInf (Set.range f) = sInf (f '' S) := by
  have hb_unc : BddBelow (Set.range f) := ⟨0, by rintro _ ⟨b, rfl⟩; exact hnonneg b⟩
  have hb_con : BddBelow (f '' S) := ⟨0, by rintro _ ⟨b, _, rfl⟩; exact hnonneg b⟩
  refine le_antisymm (csInf_le_csInf hb_unc ⟨f b₀, b₀, hb₀, rfl⟩ (Set.image_subset_range f S))
    (le_csInf ⟨f b₀, b₀, rfl⟩ ?_)
  rintro _ ⟨b, rfl⟩
  obtain ⟨b', hb', hfb⟩ := hproj b
  rw [← hfb]
  exact csInf_le hb_con ⟨b', hb', rfl⟩

/-- Equivalence between unconstrained and phase-constrained uplink least-squares infima under a
generative map `G`. -/
theorem uplink_sInf_unconstrained_eq_constrained {d L M K : ℕ} (K_up : Finset (Fin K))
    (dBar B : ℝ) (lam : Fin K → ℝ) (s : Fin K → ℂ) (y : K_up → EuclideanSpace ℂ (Fin M))
    (G : EuclideanSpace ℝ (Fin d) → FreqIndepParam L) :
    sInf (Set.range fun p : LatentParam d L ↦
        uplinkLSObjective K_up dBar B lam s y (WithLp.toLp 2 (G p.fst, p.snd))) =
      sInf ((fun p : LatentParam d L ↦
        uplinkLSObjective K_up dBar B lam s y (WithLp.toLp 2 (G p.fst, p.snd))) ''
          {p | p.snd ∈ feasiblePhaseSet L}) :=
  sInf_range_eq_image_subset _ _ 0 (zero_mem_feasiblePhaseSet L)
    (fun p ↦ uplinkLSObjective_nonneg K_up dBar B lam s y _) fun p ↦
    ⟨WithLp.toLp 2 (p.fst, phaseModTwoPi L p.snd), phaseModTwoPi_mem_feasiblePhaseSet L p.snd,
      by simpa using uplinkLSObjective_phaseModTwoPi K_up dBar B lam s y (G p.fst) p.snd⟩

/-- If `Set.range G ⊆ feasibleChannelSet L`, the full constrained uplink infimum is at most the
generator-constrained infimum. -/
theorem uplink_generator_range_inf_le {d L M K : ℕ} (K_up : Finset (Fin K)) (dBar B : ℝ)
    (lam : Fin K → ℝ) (s : Fin K → ℂ) (y : K_up → EuclideanSpace ℂ (Fin M))
    (G : EuclideanSpace ℝ (Fin d) → FreqIndepParam L)
    (hG : Set.range G ⊆ feasibleChannelSet L) :
    sInf (uplinkLSObjective K_up dBar B lam s y ''
        {xp : UplinkParam L | xp.fst ∈ feasibleChannelSet L ∧ xp.snd ∈ feasiblePhaseSet L}) ≤
      sInf (uplinkLSObjective K_up dBar B lam s y ''
        {xp : UplinkParam L | xp.fst ∈ Set.range G ∧ xp.snd ∈ feasiblePhaseSet L}) :=
  csInf_le_csInf
    ⟨0, by rintro _ ⟨xp, _, rfl⟩; exact uplinkLSObjective_nonneg ..⟩
    ⟨_, WithLp.toLp 2 (G 0, 0), ⟨⟨0, rfl⟩, zero_mem_feasiblePhaseSet L⟩, rfl⟩
    (Set.image_mono fun _ h ↦ ⟨hG h.1, h.2⟩)

/-- When `Set.range G ⊆ feasibleChannelSet L`, the constrained uplink infimum is at most the
unconstrained latent-space infimum. -/
theorem uplink_feasible_inf_le_latent_inf {d L M K : ℕ} (K_up : Finset (Fin K)) (dBar B : ℝ)
    (lam : Fin K → ℝ) (s : Fin K → ℂ) (y : K_up → EuclideanSpace ℂ (Fin M))
    (G : EuclideanSpace ℝ (Fin d) → FreqIndepParam L)
    (hG : Set.range G ⊆ feasibleChannelSet L) :
    sInf (uplinkLSObjective K_up dBar B lam s y ''
        {xp : UplinkParam L | xp.fst ∈ feasibleChannelSet L ∧ xp.snd ∈ feasiblePhaseSet L}) ≤
      sInf (Set.range fun p : LatentParam d L ↦
        uplinkLSObjective K_up dBar B lam s y (WithLp.toLp 2 (G p.fst, p.snd))) := by
  rw [uplink_sInf_unconstrained_eq_constrained]
  refine le_trans (uplink_generator_range_inf_le K_up dBar B lam s y G hG) (le_csInf
    ⟨_, 0, zero_mem_feasiblePhaseSet L, rfl⟩ ?_)
  rintro _ ⟨p, hp, rfl⟩
  exact csInf_le ⟨0, by rintro _ ⟨xp, _, rfl⟩; exact uplinkLSObjective_nonneg ..⟩
    ⟨WithLp.toLp 2 (G p.fst, p.snd), ⟨⟨p.fst, rfl⟩, hp⟩, rfl⟩

/-! ### Downlink Model, Stacked Pilot Reformulation, and Periodicity -/

/-- Downlink channel vector `h_k^{dl}` across the training antenna subset `M_dl`. -/
def downlinkChannel {L M K : ℕ} (M_dl : Finset (Fin M)) (dBar B lam_dl : ℝ) (k : Fin K)
    (xp : UplinkParam L) : EuclideanSpace ℂ (Fin M_dl.card) :=
  ∑ l : Fin L, ((xp.fst 0 l : ℂ) * Complex.exp (Complex.I *
      ↑(xp.snd l + 2 * Real.pi * (k.1 : ℝ) / (K : ℝ) * xp.fst 1 l * B))) •
    subArrayResponse M_dl dBar lam_dl (xp.fst 2 l)
theorem downlinkChannel_def {L M K : ℕ} (M_dl : Finset (Fin M)) :
    (downlinkChannel (L := L) (K := K) M_dl) =
      fun (dBar B lam_dl : ℝ) (k : Fin K) (xp : UplinkParam L) ↦
        ∑ l : Fin L, ((xp.fst 0 l : ℂ) * Complex.exp (Complex.I *
            ↑(xp.snd l + 2 * Real.pi * (k.1 : ℝ) / (K : ℝ) * xp.fst 1 l * B))) •
          subArrayResponse M_dl dBar lam_dl (xp.fst 2 l) := by rfl
@[simp, grind =]
theorem downlinkChannel_apply {L M K : ℕ} (M_dl : Finset (Fin M)) (dBar B lam_dl : ℝ)
    (k : Fin K) (xp : UplinkParam L) (i : Fin M_dl.card) :
    downlinkChannel M_dl dBar B lam_dl k xp i =
      ∑ l : Fin L, ((xp.fst 0 l : ℂ) * Complex.exp (Complex.I *
          ↑(xp.snd l + 2 * Real.pi * (k.1 : ℝ) / (K : ℝ) * xp.fst 1 l * B))) *
        subArrayResponse M_dl dBar lam_dl (xp.fst 2 l) i := by
  rw [downlinkChannel_def]; simp

/-- Unit-modulus complex phase vector `g(φ) = [exp(j φ_1), ..., exp(j φ_L)]ᵀ`. -/
def downlinkPhaseVec {L : ℕ} (φ : EuclideanSpace ℝ (Fin L)) : Fin L → ℂ :=
  fun l ↦ Complex.exp (Complex.I * ↑(φ l))
theorem downlinkPhaseVec_def {L : ℕ} :
    (downlinkPhaseVec : EuclideanSpace ℝ (Fin L) → Fin L → ℂ) =
      fun φ l ↦ Complex.exp (Complex.I * ↑(φ l)) := by rfl
@[simp, grind =]
theorem downlinkPhaseVec_apply {L : ℕ} (φ : EuclideanSpace ℝ (Fin L)) (l : Fin L) :
    downlinkPhaseVec φ l = Complex.exp (Complex.I * ↑(φ l)) := by rfl

/-- Per-subcarrier `p × L` downlink matrix `B_k(α, τ, θ)`. -/
def downlinkPilotMatrix {L M K p : ℕ} (M_dl : Finset (Fin M)) (dBar B lam_dl : ℝ)
    (S_dl : Fin K → Matrix (Fin p) (Fin M_dl.card) ℂ) (k : Fin K) (x : FreqIndepParam L) :
    Matrix (Fin p) (Fin L) ℂ :=
  S_dl k * Matrix.of fun i l ↦ ((x 0 l : ℂ) * Complex.exp
      (Complex.I * ↑(2 * Real.pi * (k.1 : ℝ) / (K : ℝ) * x 1 l * B))) *
    subArrayResponse M_dl dBar lam_dl (x 2 l) i
theorem downlinkPilotMatrix_def {L M K p : ℕ} (M_dl : Finset (Fin M)) :
    (downlinkPilotMatrix (L := L) (K := K) (p := p) M_dl) =
      fun (dBar B lam_dl : ℝ) (S_dl : Fin K → Matrix (Fin p) (Fin M_dl.card) ℂ)
          (k : Fin K) (x : FreqIndepParam L) ↦
        S_dl k * Matrix.of fun i l ↦ ((x 0 l : ℂ) * Complex.exp
            (Complex.I * ↑(2 * Real.pi * (k.1 : ℝ) / (K : ℝ) * x 1 l * B))) *
          subArrayResponse M_dl dBar lam_dl (x 2 l) i := by rfl
@[simp, grind =]
theorem downlinkPilotMatrix_apply {L M K p : ℕ} (M_dl : Finset (Fin M)) (dBar B lam_dl : ℝ)
    (S_dl : Fin K → Matrix (Fin p) (Fin M_dl.card) ℂ) (k : Fin K) (x : FreqIndepParam L)
    (r : Fin p) (l : Fin L) :
    downlinkPilotMatrix M_dl dBar B lam_dl S_dl k x r l =
      ∑ i : Fin M_dl.card, S_dl k r i * (((x 0 l : ℂ) * Complex.exp
          (Complex.I * ↑(2 * Real.pi * (k.1 : ℝ) / (K : ℝ) * x 1 l * B))) *
        subArrayResponse M_dl dBar lam_dl (x 2 l) i) := by
  rw [downlinkPilotMatrix_def]; dsimp only; rw [Matrix.mul_apply]; simp

/-- Stacked `(K_dl × Fin p) × Fin L` downlink pilot matrix `ℬ`. -/
def downlinkStackedMatrix {L M K p : ℕ} (K_dl : Finset (Fin K)) (M_dl : Finset (Fin M))
    (dBar B lam_dl : ℝ) (S_dl : Fin K → Matrix (Fin p) (Fin M_dl.card) ℂ)
    (x : FreqIndepParam L) : Matrix (K_dl × Fin p) (Fin L) ℂ :=
  Matrix.of fun kr l ↦ downlinkPilotMatrix M_dl dBar B lam_dl S_dl kr.1.1 x kr.2 l
theorem downlinkStackedMatrix_def {L M K p : ℕ} (K_dl : Finset (Fin K))
    (M_dl : Finset (Fin M)) :
    (downlinkStackedMatrix (L := L) (p := p) K_dl M_dl) = fun dBar B lam_dl S_dl x ↦
      Matrix.of fun kr l ↦ downlinkPilotMatrix M_dl dBar B lam_dl S_dl kr.1.1 x kr.2 l := by rfl
@[simp, grind =]
theorem downlinkStackedMatrix_apply {L M K p : ℕ} (K_dl : Finset (Fin K))
    (M_dl : Finset (Fin M)) (dBar B lam_dl : ℝ)
    (S_dl : Fin K → Matrix (Fin p) (Fin M_dl.card) ℂ) (x : FreqIndepParam L)
    (kr : K_dl × Fin p) (l : Fin L) :
    downlinkStackedMatrix K_dl M_dl dBar B lam_dl S_dl x kr l =
      downlinkPilotMatrix M_dl dBar B lam_dl S_dl kr.1.1 x kr.2 l := by rfl

/-- Downlink least-squares objective `J_dl(φ)` summed over `K_dl`. -/
def downlinkLSObjective {L M K p : ℕ} (K_dl : Finset (Fin K)) (M_dl : Finset (Fin M))
    (dBar B lam_dl : ℝ) (S_dl : Fin K → Matrix (Fin p) (Fin M_dl.card) ℂ)
    (y : K_dl → EuclideanSpace ℂ (Fin p)) (x : FreqIndepParam L)
    (φ : EuclideanSpace ℝ (Fin L)) : ℝ :=
  ∑ k : K_dl, ‖y k - WithLp.toLp 2 (S_dl k.1 *ᵥ
    WithLp.ofLp (downlinkChannel M_dl dBar B lam_dl k.1 (WithLp.toLp 2 (x, φ))))‖ ^ 2
theorem downlinkLSObjective_def {L M K p : ℕ} (K_dl : Finset (Fin K)) (M_dl : Finset (Fin M)) :
    (downlinkLSObjective (L := L) (p := p) K_dl M_dl) = fun dBar B lam_dl S_dl y x φ ↦
      ∑ k : K_dl, ‖y k - WithLp.toLp 2 (S_dl k.1 *ᵥ
        WithLp.ofLp (downlinkChannel M_dl dBar B lam_dl k.1 (WithLp.toLp 2 (x, φ))))‖ ^ 2 := by
  rfl
@[simp, grind =]
theorem downlinkLSObjective_apply {L M K p : ℕ} (K_dl : Finset (Fin K)) (M_dl : Finset (Fin M))
    (dBar B lam_dl : ℝ) (S_dl : Fin K → Matrix (Fin p) (Fin M_dl.card) ℂ)
    (y : K_dl → EuclideanSpace ℂ (Fin p)) (x : FreqIndepParam L)
    (φ : EuclideanSpace ℝ (Fin L)) :
    downlinkLSObjective K_dl M_dl dBar B lam_dl S_dl y x φ =
      ∑ k : K_dl, ‖y k - WithLp.toLp 2 (S_dl k.1 *ᵥ
        WithLp.ofLp (downlinkChannel M_dl dBar B lam_dl k.1 (WithLp.toLp 2 (x, φ))))‖ ^ 2 := by
  rfl

/-- Complex downlink path-gain vector `ρ_l = α_l^{dl} exp(j φ_l^{dl})` used in `DL-LS`. -/
def downlinkComplexGainVec {L : ℕ} (α_dl φ_dl : EuclideanSpace ℝ (Fin L)) : Fin L → ℂ :=
  fun l ↦ (α_dl l : ℂ) * Complex.exp (Complex.I * ↑(φ_dl l))
theorem downlinkComplexGainVec_def {L : ℕ} :
    (downlinkComplexGainVec : EuclideanSpace ℝ (Fin L) → EuclideanSpace ℝ (Fin L) → Fin L → ℂ) =
      fun α_dl φ_dl l ↦ (α_dl l : ℂ) * Complex.exp (Complex.I * ↑(φ_dl l)) := by rfl
@[simp, grind =]
theorem downlinkComplexGainVec_apply {L : ℕ} (α_dl φ_dl : EuclideanSpace ℝ (Fin L)) (l : Fin L) :
    downlinkComplexGainVec α_dl φ_dl l = (α_dl l : ℂ) * Complex.exp (Complex.I * ↑(φ_dl l)) :=
  by rfl

/-- Stacked `(K_dl × Fin p) × Fin L` matrix `ℬ̃(τ, θ)` for `DL-LS` estimation of `ρ`. -/
def downlinkComplexGainMatrix {L M K p : ℕ} (K_dl : Finset (Fin K)) (M_dl : Finset (Fin M))
    (dBar B lam_dl : ℝ) (S_dl : Fin K → Matrix (Fin p) (Fin M_dl.card) ℂ)
    (τ θ : EuclideanSpace ℝ (Fin L)) : Matrix (K_dl × Fin p) (Fin L) ℂ :=
  Matrix.of fun kr l ↦ ∑ i : Fin M_dl.card, S_dl kr.1.1 kr.2 i *
    (Complex.exp (Complex.I * ↑(2 * Real.pi * (kr.1.1.1 : ℝ) / (K : ℝ) * τ l * B)) *
      subArrayResponse M_dl dBar lam_dl (θ l) i)
theorem downlinkComplexGainMatrix_def {L M K p : ℕ} (K_dl : Finset (Fin K))
    (M_dl : Finset (Fin M)) :
    (downlinkComplexGainMatrix (L := L) (p := p) K_dl M_dl) = fun dBar B lam_dl S_dl τ θ ↦
      Matrix.of fun kr l ↦ ∑ i : Fin M_dl.card, S_dl kr.1.1 kr.2 i *
        (Complex.exp (Complex.I * ↑(2 * Real.pi * (kr.1.1.1 : ℝ) / (K : ℝ) * τ l * B)) *
          subArrayResponse M_dl dBar lam_dl (θ l) i) := by rfl
@[simp, grind =]
theorem downlinkComplexGainMatrix_apply {L M K p : ℕ} (K_dl : Finset (Fin K))
    (M_dl : Finset (Fin M)) (dBar B lam_dl : ℝ)
    (S_dl : Fin K → Matrix (Fin p) (Fin M_dl.card) ℂ) (τ θ : EuclideanSpace ℝ (Fin L))
    (kr : K_dl × Fin p) (l : Fin L) :
    downlinkComplexGainMatrix K_dl M_dl dBar B lam_dl S_dl τ θ kr l =
      ∑ i : Fin M_dl.card, S_dl kr.1.1 kr.2 i *
        (Complex.exp (Complex.I * ↑(2 * Real.pi * (kr.1.1.1 : ℝ) / (K : ℝ) * τ l * B)) *
          subArrayResponse M_dl dBar lam_dl (θ l) i) := by rfl

/-- Per-subcarrier downlink received signal equals `B_k(α, τ, θ) g(φ)`. -/
theorem downlinkSignal_eq_B_mulVec {L M K p : ℕ} (M_dl : Finset (Fin M)) (dBar B lam_dl : ℝ)
    (S_dl : Fin K → Matrix (Fin p) (Fin M_dl.card) ℂ) (k : Fin K) (x : FreqIndepParam L)
    (φ : EuclideanSpace ℝ (Fin L)) :
    S_dl k *ᵥ WithLp.ofLp (downlinkChannel M_dl dBar B lam_dl k (WithLp.toLp 2 (x, φ))) =
      downlinkPilotMatrix M_dl dBar B lam_dl S_dl k x *ᵥ downlinkPhaseVec φ := by
  ext r
  simp only [Matrix.mulVec, dotProduct, downlinkChannel_apply, downlinkPilotMatrix_apply,
    downlinkPhaseVec_apply, WithLp.toLp_fst, WithLp.toLp_snd, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  push_cast; rw [mul_add, Complex.exp_add]; ring

/-- Stacked downlink received signal equals `ℬ(α, τ, θ) g(φ)`. -/
theorem downlinkStackedSignal_eq_mulVec {L M K p : ℕ} (K_dl : Finset (Fin K))
    (M_dl : Finset (Fin M)) (dBar B lam_dl : ℝ)
    (S_dl : Fin K → Matrix (Fin p) (Fin M_dl.card) ℂ) (x : FreqIndepParam L)
    (φ : EuclideanSpace ℝ (Fin L)) :
    (fun kr : K_dl × Fin p ↦ (S_dl kr.1.1 *ᵥ
        WithLp.ofLp (downlinkChannel M_dl dBar B lam_dl kr.1.1 (WithLp.toLp 2 (x, φ)))) kr.2) =
      downlinkStackedMatrix K_dl M_dl dBar B lam_dl S_dl x *ᵥ downlinkPhaseVec φ := by
  ext kr
  have hk := congrFun (downlinkSignal_eq_B_mulVec M_dl dBar B lam_dl S_dl kr.1.1 x φ) kr.2
  simpa [Matrix.mulVec, dotProduct, downlinkStackedMatrix_apply] using hk

/-- Expressing `downlinkLSObjective` per subcarrier in terms of `B_k g(φ)`. -/
theorem downlinkLSObjective_eq_subcarrier_B_mulVec {L M K p : ℕ} (K_dl : Finset (Fin K))
    (M_dl : Finset (Fin M)) (dBar B lam_dl : ℝ)
    (S_dl : Fin K → Matrix (Fin p) (Fin M_dl.card) ℂ) (y : K_dl → EuclideanSpace ℂ (Fin p))
    (x : FreqIndepParam L) (φ : EuclideanSpace ℝ (Fin L)) :
    downlinkLSObjective K_dl M_dl dBar B lam_dl S_dl y x φ =
      ∑ k : K_dl, ‖y k - WithLp.toLp 2
        (downlinkPilotMatrix M_dl dBar B lam_dl S_dl k.1 x *ᵥ downlinkPhaseVec φ)‖ ^ 2 := by
  rw [downlinkLSObjective_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [downlinkSignal_eq_B_mulVec]

/-- Expressing `downlinkLSObjective` as the stacked squared Euclidean norm `‖y^{dl} - ℬ g(φ)‖²`. -/
theorem downlinkLSObjective_eq_stacked_norm_sq {L M K p : ℕ} (K_dl : Finset (Fin K))
    (M_dl : Finset (Fin M)) (dBar B lam_dl : ℝ)
    (S_dl : Fin K → Matrix (Fin p) (Fin M_dl.card) ℂ) (y : K_dl → EuclideanSpace ℂ (Fin p))
    (x : FreqIndepParam L) (φ : EuclideanSpace ℝ (Fin L)) :
    downlinkLSObjective K_dl M_dl dBar B lam_dl S_dl y x φ =
      ‖WithLp.toLp 2 (fun kr : K_dl × Fin p ↦ y kr.1 kr.2) - WithLp.toLp 2
        (downlinkStackedMatrix K_dl M_dl dBar B lam_dl S_dl x *ᵥ downlinkPhaseVec φ)‖ ^ 2 := by
  rw [downlinkLSObjective_apply, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hk := congrFun (downlinkSignal_eq_B_mulVec M_dl dBar B lam_dl S_dl k.1 x φ) r
  have hst : (downlinkStackedMatrix K_dl M_dl dBar B lam_dl S_dl x *ᵥ downlinkPhaseVec φ) (k, r) =
      (downlinkPilotMatrix M_dl dBar B lam_dl S_dl k.1 x *ᵥ downlinkPhaseVec φ) r := by
    simp [Matrix.mulVec, dotProduct]
  simp only [PiLp.sub_apply]
  change ‖y k r - (S_dl k.1 *ᵥ _) r‖ ^ 2 = ‖y k r - (downlinkStackedMatrix K_dl M_dl dBar B
    lam_dl S_dl x *ᵥ downlinkPhaseVec φ) (k, r)‖ ^ 2
  rw [hk, hst]

/-- The downlink least-squares objective is nonnegative. -/
theorem downlinkLSObjective_nonneg {L M K p : ℕ} (K_dl : Finset (Fin K))
    (M_dl : Finset (Fin M)) (dBar B lam_dl : ℝ)
    (S_dl : Fin K → Matrix (Fin p) (Fin M_dl.card) ℂ) (y : K_dl → EuclideanSpace ℂ (Fin p))
    (x : FreqIndepParam L) (φ : EuclideanSpace ℝ (Fin L)) :
    0 ≤ downlinkLSObjective K_dl M_dl dBar B lam_dl S_dl y x φ := by
  rw [downlinkLSObjective_apply]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Shifting `φ` by integer multiples of `2π` preserves `downlinkPhaseVec`. -/
theorem downlinkPhaseVec_periodic_phase {L : ℕ} (φ : EuclideanSpace ℝ (Fin L))
    (m : Fin L → ℤ) :
    downlinkPhaseVec (φ + WithLp.toLp 2 fun l ↦ (2 * Real.pi) * (m l : ℝ)) =
      downlinkPhaseVec φ := by
  ext l; simp only [downlinkPhaseVec_apply, PiLp.add_apply]; exact cexp_I_mul_add_two_pi_int _ _

/-- Shifting `φ` by integer multiples of `2π` preserves the downlink least-squares objective. -/
theorem downlinkLSObjective_periodic {L M K p : ℕ} (K_dl : Finset (Fin K))
    (M_dl : Finset (Fin M)) (dBar B lam_dl : ℝ)
    (S_dl : Fin K → Matrix (Fin p) (Fin M_dl.card) ℂ) (y : K_dl → EuclideanSpace ℂ (Fin p))
    (x : FreqIndepParam L) (φ : EuclideanSpace ℝ (Fin L)) (m : Fin L → ℤ) :
    downlinkLSObjective K_dl M_dl dBar B lam_dl S_dl y x
        (φ + WithLp.toLp 2 fun l ↦ (2 * Real.pi) * (m l : ℝ)) =
      downlinkLSObjective K_dl M_dl dBar B lam_dl S_dl y x φ := by
  rw [downlinkLSObjective_eq_subcarrier_B_mulVec, downlinkLSObjective_eq_subcarrier_B_mulVec,
    downlinkPhaseVec_periodic_phase]

/-- Uniform `2iπ` phase periodicity of the downlink least-squares objective. -/
theorem downlinkLSObjective_periodic_const {L M K p : ℕ} (K_dl : Finset (Fin K))
    (M_dl : Finset (Fin M)) (dBar B lam_dl : ℝ)
    (S_dl : Fin K → Matrix (Fin p) (Fin M_dl.card) ℂ) (y : K_dl → EuclideanSpace ℂ (Fin p))
    (x : FreqIndepParam L) (φ : EuclideanSpace ℝ (Fin L)) (i : ℤ) :
    downlinkLSObjective K_dl M_dl dBar B lam_dl S_dl y x
        (φ + WithLp.toLp 2 fun _ ↦ (2 * Real.pi) * (i : ℝ)) =
      downlinkLSObjective K_dl M_dl dBar B lam_dl S_dl y x φ :=
  downlinkLSObjective_periodic K_dl M_dl dBar B lam_dl S_dl y x φ fun _ ↦ i

/-- Invariance of the downlink least-squares objective under reduction modulo `2π`. -/
theorem downlinkLSObjective_phaseModTwoPi {L M K p : ℕ} (K_dl : Finset (Fin K))
    (M_dl : Finset (Fin M)) (dBar B lam_dl : ℝ)
    (S_dl : Fin K → Matrix (Fin p) (Fin M_dl.card) ℂ) (y : K_dl → EuclideanSpace ℂ (Fin p))
    (x : FreqIndepParam L) (φ : EuclideanSpace ℝ (Fin L)) :
    downlinkLSObjective K_dl M_dl dBar B lam_dl S_dl y x (phaseModTwoPi L φ) =
      downlinkLSObjective K_dl M_dl dBar B lam_dl S_dl y x φ := by
  rw [phaseModTwoPi_eq_add]; exact downlinkLSObjective_periodic K_dl M_dl dBar B lam_dl S_dl y x φ _

/-- Equivalence between unconstrained and `[0, 2π]^L`-constrained downlink phase infima. -/
theorem downlink_sInf_unconstrained_eq_constrained {L M K p : ℕ} (K_dl : Finset (Fin K))
    (M_dl : Finset (Fin M)) (dBar B lam_dl : ℝ)
    (S_dl : Fin K → Matrix (Fin p) (Fin M_dl.card) ℂ) (y : K_dl → EuclideanSpace ℂ (Fin p))
    (x : FreqIndepParam L) :
    sInf (Set.range (downlinkLSObjective K_dl M_dl dBar B lam_dl S_dl y x)) =
      sInf (downlinkLSObjective K_dl M_dl dBar B lam_dl S_dl y x '' feasiblePhaseSet L) :=
  sInf_range_eq_image_subset _ (feasiblePhaseSet L) 0 (zero_mem_feasiblePhaseSet L)
    (downlinkLSObjective_nonneg K_dl M_dl dBar B lam_dl S_dl y x) fun φ ↦
    ⟨phaseModTwoPi L φ, phaseModTwoPi_mem_feasiblePhaseSet L φ,
      downlinkLSObjective_phaseModTwoPi K_dl M_dl dBar B lam_dl S_dl y x φ⟩

/-- `DL-LS` reformulation: the stacked downlink received signal equals `ℬ̃(τ, θ) ρ(α^{dl}, φ)`. -/
theorem downlinkSignal_eq_tildeB_mulVec {L M K p : ℕ} (K_dl : Finset (Fin K))
    (M_dl : Finset (Fin M)) (dBar B lam_dl : ℝ)
    (S_dl : Fin K → Matrix (Fin p) (Fin M_dl.card) ℂ)
    (α_dl τ θ φ_dl : EuclideanSpace ℝ (Fin L)) :
    (fun kr : K_dl × Fin p ↦ (S_dl kr.1.1 *ᵥ WithLp.ofLp
        (downlinkChannel M_dl dBar B lam_dl kr.1.1
          (WithLp.toLp 2 (WithLp.toLp 2 ![α_dl, τ, θ], φ_dl)))) kr.2) =
      downlinkComplexGainMatrix K_dl M_dl dBar B lam_dl S_dl τ θ *ᵥ
        downlinkComplexGainVec α_dl φ_dl := by
  ext kr
  simp only [Matrix.mulVec, dotProduct, downlinkChannel_apply, downlinkComplexGainMatrix_apply,
    downlinkComplexGainVec_apply, WithLp.toLp_fst, WithLp.toLp_snd, PiLp.toLp_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  push_cast; rw [mul_add, Complex.exp_add]; ring

/-- Equivalence between `ℬ(x) g(φ)` and `ℬ̃(x₁, x₂) ρ(x₀, φ)` for shared path gains. -/
theorem downlinkStackedMatrix_mulVec_eq_tildeB_mulVec {L M K p : ℕ} (K_dl : Finset (Fin K))
    (M_dl : Finset (Fin M)) (dBar B lam_dl : ℝ)
    (S_dl : Fin K → Matrix (Fin p) (Fin M_dl.card) ℂ) (x : FreqIndepParam L)
    (φ : EuclideanSpace ℝ (Fin L)) :
    downlinkStackedMatrix K_dl M_dl dBar B lam_dl S_dl x *ᵥ downlinkPhaseVec φ =
      downlinkComplexGainMatrix K_dl M_dl dBar B lam_dl S_dl (x 1) (x 2) *ᵥ
        downlinkComplexGainVec (x 0) φ := by
  have hx : x = WithLp.toLp 2 ![x 0, x 1, x 2] := by ext i l; fin_cases i <;> rfl
  rw [← downlinkStackedSignal_eq_mulVec]
  conv_lhs => rw [hx]
  exact downlinkSignal_eq_tildeB_mulVec K_dl M_dl dBar B lam_dl S_dl (x 0) (x 1) (x 2) φ

/-! ### Received Signal Models (`§2.1`, `§3.1`, `§3.2`, `§6.3.1`) -/

/-- Uplink received signal `y_k^{up} = s_k h_k^{up} + n_k^{up}` at subcarrier `k`. -/
def uplinkReceivedSignal {L M K : ℕ} (dBar B : ℝ) (lam : Fin K → ℝ) (s : Fin K → ℂ)
    (k : Fin K) (xp : UplinkParam L) (n : EuclideanSpace ℂ (Fin M)) :
    EuclideanSpace ℂ (Fin M) :=
  s k • uplinkChannel dBar B lam k xp + n

/-- Definitional unfolding of `uplinkReceivedSignal`. -/
theorem uplinkReceivedSignal_def {L M K : ℕ} :
    (uplinkReceivedSignal (L := L) (M := M) (K := K)) = fun dBar B lam s k xp n ↦
      s k • uplinkChannel dBar B lam k xp + n := by rfl

/-- Evaluation of `uplinkReceivedSignal` at antenna `m`. -/
@[simp, grind =]
theorem uplinkReceivedSignal_apply {L M K : ℕ} (dBar B : ℝ) (lam : Fin K → ℝ) (s : Fin K → ℂ)
    (k : Fin K) (xp : UplinkParam L) (n : EuclideanSpace ℂ (Fin M)) (m : Fin M) :
    uplinkReceivedSignal dBar B lam s k xp n m =
      s k * uplinkChannel (M := M) dBar B lam k xp m + n m := by rfl

/-- When `y` follows the additive-noise uplink signal model at `xp`, the uplink LS objective
equals the total noise energy `∑ k, ‖n k‖²`. -/
theorem uplinkLSObjective_of_receivedSignal {L M K : ℕ} (K_up : Finset (Fin K)) (dBar B : ℝ)
    (lam : Fin K → ℝ) (s : Fin K → ℂ) (xp : UplinkParam L)
    (n : K_up → EuclideanSpace ℂ (Fin M)) :
    uplinkLSObjective K_up dBar B lam s
        (fun k ↦ uplinkReceivedSignal dBar B lam s k.1 xp (n k)) xp =
      ∑ k : K_up, ‖n k‖ ^ 2 := by
  rw [uplinkLSObjective_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [uplinkReceivedSignal_def]; simp

/-- Downlink received pilot vector `y_k^{dl} = S_k^{dl} h_k^{dl} + n_k^{dl}` at subcarrier `k`. -/
def downlinkReceivedSignal {L M K p : ℕ} (M_dl : Finset (Fin M)) (dBar B lam_dl : ℝ)
    (S_dl : Fin K → Matrix (Fin p) (Fin M_dl.card) ℂ) (k : Fin K) (xp : UplinkParam L)
    (n : EuclideanSpace ℂ (Fin p)) : EuclideanSpace ℂ (Fin p) :=
  WithLp.toLp 2 (S_dl k *ᵥ WithLp.ofLp (downlinkChannel M_dl dBar B lam_dl k xp)) + n

/-- Definitional unfolding of `downlinkReceivedSignal`. -/
theorem downlinkReceivedSignal_def {L M K p : ℕ} (M_dl : Finset (Fin M)) :
    (downlinkReceivedSignal (L := L) (K := K) (p := p) M_dl) =
      fun dBar B lam_dl S_dl k xp n ↦
        WithLp.toLp 2 (S_dl k *ᵥ WithLp.ofLp (downlinkChannel M_dl dBar B lam_dl k xp)) + n :=
  by rfl

/-- Coordinate `i`-th slot equation `y_k^{(i),dl} = s_k^{(i),dl} h_k^{dl} + n_k^{(i),dl}`. -/
@[simp, grind =]
theorem downlinkReceivedSignal_apply {L M K p : ℕ} (M_dl : Finset (Fin M)) (dBar B lam_dl : ℝ)
    (S_dl : Fin K → Matrix (Fin p) (Fin M_dl.card) ℂ) (k : Fin K) (xp : UplinkParam L)
    (n : EuclideanSpace ℂ (Fin p)) (i : Fin p) :
    downlinkReceivedSignal M_dl dBar B lam_dl S_dl k xp n i =
      (S_dl k i ⬝ᵥ WithLp.ofLp (downlinkChannel M_dl dBar B lam_dl k xp)) + n i := by
  rfl

/-- Per-subcarrier downlink received signal expressed via `B_k(x) g(φ)`. -/
theorem downlinkReceivedSignal_eq_B_mulVec {L M K p : ℕ} (M_dl : Finset (Fin M))
    (dBar B lam_dl : ℝ) (S_dl : Fin K → Matrix (Fin p) (Fin M_dl.card) ℂ) (k : Fin K)
    (x : FreqIndepParam L) (φ : EuclideanSpace ℝ (Fin L)) (n : EuclideanSpace ℂ (Fin p)) :
    downlinkReceivedSignal M_dl dBar B lam_dl S_dl k (WithLp.toLp 2 (x, φ)) n =
      WithLp.toLp 2 (downlinkPilotMatrix M_dl dBar B lam_dl S_dl k x *ᵥ downlinkPhaseVec φ) +
        n := by
  rw [downlinkReceivedSignal_def]; dsimp only; rw [downlinkSignal_eq_B_mulVec]

/-- Stacked downlink received signal expressed as `ℬ(x) g(φ) + n^{dl}`. -/
theorem downlinkStackedReceivedSignal_eq_mulVec {L M K p : ℕ} (K_dl : Finset (Fin K))
    (M_dl : Finset (Fin M)) (dBar B lam_dl : ℝ)
    (S_dl : Fin K → Matrix (Fin p) (Fin M_dl.card) ℂ) (x : FreqIndepParam L)
    (φ : EuclideanSpace ℝ (Fin L)) (n : K_dl → EuclideanSpace ℂ (Fin p)) :
    (fun kr : K_dl × Fin p ↦
        downlinkReceivedSignal M_dl dBar B lam_dl S_dl kr.1.1 (WithLp.toLp 2 (x, φ)) (n kr.1)
          kr.2) =
      downlinkStackedMatrix K_dl M_dl dBar B lam_dl S_dl x *ᵥ downlinkPhaseVec φ +
        fun kr ↦ n kr.1 kr.2 := by
  ext kr
  have hk := congrFun (downlinkSignal_eq_B_mulVec M_dl dBar B lam_dl S_dl kr.1.1 x φ) kr.2
  simp only [downlinkReceivedSignal_def, PiLp.add_apply, Pi.add_apply]
  change (S_dl kr.1.1 *ᵥ _) kr.2 + n kr.1 kr.2 =
    (downlinkStackedMatrix K_dl M_dl dBar B lam_dl S_dl x *ᵥ downlinkPhaseVec φ) kr + n kr.1 kr.2
  rw [hk]
  simp [Matrix.mulVec, dotProduct]

/-- Stacked downlink received signal in `DL-LS` form `ℬ̃(τ, θ) ρ(α^{dl}, φ) + n^{dl}`. -/
theorem downlinkStackedReceivedSignal_eq_tildeB_mulVec {L M K p : ℕ} (K_dl : Finset (Fin K))
    (M_dl : Finset (Fin M)) (dBar B lam_dl : ℝ)
    (S_dl : Fin K → Matrix (Fin p) (Fin M_dl.card) ℂ)
    (α_dl τ θ φ_dl : EuclideanSpace ℝ (Fin L)) (n : K_dl → EuclideanSpace ℂ (Fin p)) :
    (fun kr : K_dl × Fin p ↦
        downlinkReceivedSignal M_dl dBar B lam_dl S_dl kr.1.1
          (WithLp.toLp 2 (WithLp.toLp 2 ![α_dl, τ, θ], φ_dl)) (n kr.1) kr.2) =
      downlinkComplexGainMatrix K_dl M_dl dBar B lam_dl S_dl τ θ *ᵥ
          downlinkComplexGainVec α_dl φ_dl +
        fun kr ↦ n kr.1 kr.2 := by
  rw [downlinkStackedReceivedSignal_eq_mulVec, downlinkStackedMatrix_mulVec_eq_tildeB_mulVec]
  rfl

/-- When `y` follows the additive-noise downlink signal model at `(x, φ)`, `J_dl(φ)` equals the
total noise energy `∑ k, ‖n k‖²`. -/
theorem downlinkLSObjective_of_receivedSignal {L M K p : ℕ} (K_dl : Finset (Fin K))
    (M_dl : Finset (Fin M)) (dBar B lam_dl : ℝ)
    (S_dl : Fin K → Matrix (Fin p) (Fin M_dl.card) ℂ) (x : FreqIndepParam L)
    (φ : EuclideanSpace ℝ (Fin L)) (n : K_dl → EuclideanSpace ℂ (Fin p)) :
    downlinkLSObjective K_dl M_dl dBar B lam_dl S_dl
        (fun k ↦ downlinkReceivedSignal M_dl dBar B lam_dl S_dl k.1 (WithLp.toLp 2 (x, φ)) (n k))
        x φ =
      ∑ k : K_dl, ‖n k‖ ^ 2 := by
  rw [downlinkLSObjective_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [downlinkReceivedSignal_def]; simp

/-! ### Joint Non-Vacuity Witness (`L = 2, M = 4, K = 4`) -/

/-- Joint non-vacuity witness showing that `feasibleChannelSet 2` and `feasiblePhaseSet 2`
are inhabited by nontrivial positive parameters producing a nonzero uplink channel vector and
positive-norm ULA/subarray responses for `L = 2, M = 4, K = 4`. -/
theorem exists_nontrivial_feasible_systemModel_witness :
    ∃ (x : FreqIndepParam 2) (φ : EuclideanSpace ℝ (Fin 2)) (dBar B : ℝ)
      (lam : Fin 4 → ℝ) (M_dl : Finset (Fin 4)),
      x ∈ feasibleChannelSet 2 ∧ φ ∈ feasiblePhaseSet 2 ∧
      (∀ l : Fin 2, 0 < paramAlpha x l ∧ 0 < paramTau x l ∧
        paramTheta x l ∈ Set.Ioo 0 (2 * Real.pi) ∧ φ l ∈ Set.Ioo 0 (2 * Real.pi)) ∧
      paramTheta x 0 ≠ paramTheta x 1 ∧
      0 < dBar ∧ 0 < B ∧ (∀ k : Fin 4, 0 < lam k) ∧ M_dl.card = 2 ∧
      uplinkChannel (M := 4) dBar B lam 0 (WithLp.toLp 2 (x, φ)) ≠ 0 ∧
      ‖arrayResponse 4 dBar (lam 0) (paramTheta x 0)‖ ^ 2 = 4 ∧
      ‖subArrayResponse M_dl dBar (lam 0) (paramTheta x 0)‖ ^ 2 = 2 := by
  let x : FreqIndepParam 2 := WithLp.toLp 2 ![!₂[1, 2], !₂[1, 3], !₂[Real.pi / 6, Real.pi / 3]]
  let φ : EuclideanSpace ℝ (Fin 2) := !₂[Real.pi / 4, Real.pi / 2]
  let M_dl : Finset (Fin 4) := {0, 2}
  have hpi : 0 < Real.pi := Real.pi_pos
  have hx : x ∈ feasibleChannelSet 2 := by
    rw [mem_feasibleChannelSet_iff, Fin.forall_fin_two]
    simp only [x, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Set.mem_Icc]
    exact ⟨⟨by norm_num, by norm_num, by linarith, by linarith⟩,
      ⟨by norm_num, by norm_num, by linarith, by linarith⟩⟩
  have hφ : φ ∈ feasiblePhaseSet 2 := by
    rw [mem_feasiblePhaseSet_iff, Fin.forall_fin_two]
    simp only [φ, Matrix.cons_val_zero, Matrix.cons_val_one, Set.mem_Icc]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hpos : ∀ l : Fin 2, 0 < paramAlpha x l ∧ 0 < paramTau x l ∧
      paramTheta x l ∈ Set.Ioo 0 (2 * Real.pi) ∧ φ l ∈ Set.Ioo 0 (2 * Real.pi) := by
    rw [Fin.forall_fin_two]
    simp only [paramAlpha_apply, paramTau_apply, paramTheta_apply, x, PiLp.toLp_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, φ, Set.mem_Ioo]
    exact ⟨⟨by norm_num, by norm_num, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
      ⟨by norm_num, by norm_num, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩
  have hθ_ne : paramTheta x 0 ≠ paramTheta x 1 := by
    simp only [paramTheta_apply, x, PiLp.toLp_apply, Matrix.cons_val]; linarith
  have hMdl : M_dl.card = 2 := by decide
  have hchan :
      uplinkChannel (M := 4) (K := 4) (1 / 2) 1 (fun _ ↦ 1) 0 (WithLp.toLp 2 (x, φ)) ≠ 0 := by
    intro hzero
    have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 4) ↦ (v 0).re) hzero
    simp only [uplinkChannel_apply, uplinkChannelEntry_apply, channelPhase_apply, WithLp.toLp_fst,
      WithLp.toLp_snd, Fin.val_zero, CharP.cast_eq_zero, mul_zero, zero_div, zero_mul, add_zero,
      Fin.sum_univ_two, x, PiLp.toLp_apply, Matrix.cons_val_zero, φ, Matrix.cons_val_one,
      Complex.ofReal_one, one_mul, Complex.ofReal_ofNat, PiLp.zero_apply, Complex.zero_re] at h0
    have hre1 : (Complex.exp (Complex.I * ↑(Real.pi / 4))).re = Real.cos (Real.pi / 4) := by
      rw [mul_comm]; exact Complex.exp_ofReal_mul_I_re _
    have hre2 : (2 * Complex.exp (Complex.I * ↑(Real.pi / 2))).re = 2 * Real.cos (Real.pi / 2) := by
      rw [Complex.mul_re, mul_comm Complex.I]; simp
    rw [Complex.add_re, hre1, hre2, Real.cos_pi_div_four, Real.cos_pi_div_two] at h0
    have hsqrt : 0 < √2 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  refine ⟨x, φ, 1 / 2, 1, fun _ ↦ 1, M_dl, hx, hφ, hpos, hθ_ne, by norm_num, by norm_num,
    fun _ ↦ by norm_num, hMdl, hchan, ?_, ?_⟩
  · simpa using norm_sq_arrayResponse 4 (1 / 2) 1 (paramTheta x 0)
  · rw [norm_sq_subArrayResponse, hMdl]; norm_num

end

end Papers.arxiv_2203_04935
