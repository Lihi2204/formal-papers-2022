module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic

/-!
# Near-Field XL-MIMO Channel Model and Codebook Design Formulation

This module formalizes the system model, spherical-wave near-field array response, polar-domain
dictionary, ideal beam pattern specification, and hybrid digital-analog quantized-phase hardware
constraints from Section II of *Hierarchical Beam Training for Extremely Large-Scale MIMO: From
Far-Field to Near-Field* (`arXiv:2212.14705v2`).

## Main declarations

- `antennaOffset`: Zero-centered element displacement $\delta_n = (2n - N - 1)/2$ along an
  $N$-element uniform linear array (`antennaOffset_rev`, `sum_antennaOffset`).
- `antennaDistance`: Exact spherical-wave distance $r^{(n)} = \sqrt{r^2 + \delta_n^2 d^2 -
  2 r \delta_n d \theta}$ and its far-field planar-wave approximation bound
  `abs_antennaDistance_sub_farField`.
- `nearFieldResponse`: Unit-norm spherical-wave array response vector ${\bf b}(\theta, r) \in
  \mathbb{C}^N$ (`norm_nearFieldResponse_eq_one`, `inner_nearFieldResponse_self`).
- `downlinkReceivedSignal`, `beamformingGain`: Downlink signal model $y = {\bf h}^H {\bf v} s + n$
  and normalized beamforming gain $G({\bf v}, \theta, r) = \sqrt{N} \langle {\bf b}(\theta, r),
  {\bf v}\rangle$ (`norm_beamformingGain_le`, `beamformingGain_self`).
- `polarCodebookMatrix`, `idealBeamAmplitude`, `theoreticalCodewordObj`: Polar-domain codebook
  matrix ${\bf A} \in \mathbb{C}^{N \times S}$, piecewise-constant target amplitude $|g_{\bf v}|$,
  and fully digital codeword approximation objective $\|{\bf A}^H {\bf v} - {\bf g}\|_2^2$.
- `quantizedPhase`, `IsQuantizedPhaseMatrix`: $b$-bit quantized phase alphabet $\Phi_b$ and unit-
  modulus analog precoder constraint (`quantizedPhase_strictMono`,
  `frobeniusNormSq_of_isQuantizedPhaseMatrix`).

## Source correspondence

- Signal model (`eq1`), Section II-A.
- Near-field channel and array response (`eq6`, `eq7`), polar-domain codebook (`eq8`), Section II-B.
- Ideal beam pattern (`ideal_bp`, `coverage`), beamforming gain, fully digital codeword design
  (`P1`), and hybrid quantized-phase codeword design (`P2`), Section II-C.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2212_14705

open scoped BigOperators ComplexConjugate

/-- Zero-centered antenna element index offset $\delta_{i+1} = (2(i+1) - N - 1)/2$ for an
$N$-element uniform linear array, indexed by `i : Fin N`. -/
noncomputable def antennaOffset (N : ℕ) (i : Fin N) : ℝ :=
  (i : ℝ) - ((N : ℝ) - 1) / 2

theorem antennaOffset_def (N : ℕ) (i : Fin N) :
    antennaOffset N i = (i : ℝ) - ((N : ℝ) - 1) / 2 := rfl

@[simp]
theorem antennaOffset_apply (N : ℕ) (i : Fin N) :
    antennaOffset N i = (i : ℝ) - ((N : ℝ) - 1) / 2 := rfl

/-- Symmetric element indices have opposite offsets: $\delta_{N - i} = -\delta_{i+1}$. -/
theorem antennaOffset_rev (N : ℕ) (i : Fin N) :
    antennaOffset N i.rev = -antennaOffset N i := by
  simp only [antennaOffset_apply, Fin.val_rev]
  have hi : (i : ℕ) + 1 ≤ N := i.isLt
  have hcast : ((N - ((i : ℕ) + 1) : ℕ) : ℝ) = (N : ℝ) - ((i : ℝ) + 1) := by
    rw [Nat.cast_sub hi, Nat.cast_add, Nat.cast_one]
  rw [hcast]
  ring

/-- The antenna element offsets sum to zero across the uniform linear array. -/
theorem sum_antennaOffset (N : ℕ) :
    ∑ i : Fin N, antennaOffset N i = 0 := by
  have hrev : ∑ i : Fin N, antennaOffset N i.rev = ∑ i : Fin N, antennaOffset N i :=
    Equiv.sum_comp Fin.revPerm (fun i ↦ antennaOffset N i)
  have hneg : ∑ i : Fin N, antennaOffset N i.rev = -∑ i : Fin N, antennaOffset N i := by
    simp only [antennaOffset_rev, Finset.sum_neg_distrib]
  linarith

/-- The absolute element offset is bounded by $(N - 1) / 2$. -/
theorem abs_antennaOffset_le {N : ℕ} (hN : 1 ≤ N) (i : Fin N) :
    |antennaOffset N i| ≤ ((N : ℝ) - 1) / 2 := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
  have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg _
  have hiN : (i : ℝ) ≤ (N : ℝ) - 1 := by
    have : (i : ℕ) ≤ N - 1 := Nat.le_pred_of_lt i.isLt
    have hsub := (Nat.cast_le (α := ℝ)).mpr this
    rw [Nat.cast_sub hN, Nat.cast_one] at hsub
    exact hsub
  rw [antennaOffset_apply, abs_le]
  constructor <;> linarith

/-- Radicand $r^2 + \delta_{i+1}^2 d^2 - 2 r \delta_{i+1} d \theta$ inside the spherical-wave
distance formula for spatial angle $\theta = \sin \vartheta$, array-center distance $r$, and
antenna spacing $d$. -/
noncomputable def antennaDistanceRadicand (N : ℕ) (d θ r : ℝ) (i : Fin N) : ℝ :=
  r ^ 2 + (antennaOffset N i) ^ 2 * d ^ 2 - 2 * r * antennaOffset N i * d * θ

theorem antennaDistanceRadicand_def (N : ℕ) (d θ r : ℝ) (i : Fin N) :
    antennaDistanceRadicand N d θ r i =
      r ^ 2 + (antennaOffset N i) ^ 2 * d ^ 2 - 2 * r * antennaOffset N i * d * θ := rfl

@[simp]
theorem antennaDistanceRadicand_apply (N : ℕ) (d θ r : ℝ) (i : Fin N) :
    antennaDistanceRadicand N d θ r i =
      r ^ 2 + (antennaOffset N i) ^ 2 * d ^ 2 - 2 * r * antennaOffset N i * d * θ := rfl

/-- For any spatial angle $\theta \in [-1, 1]$, the spherical-wave distance radicand is
nonnegative. -/
theorem antennaDistanceRadicand_nonneg {N : ℕ} {d θ r : ℝ} (hθ : |θ| ≤ 1) (i : Fin N) :
    0 ≤ antennaDistanceRadicand N d θ r i := by
  rw [antennaDistanceRadicand_apply]
  have hθ2 : θ ^ 2 ≤ 1 := by
    nlinarith [abs_le.mp hθ]
  have hdecomp :
      r ^ 2 + (antennaOffset N i) ^ 2 * d ^ 2 - 2 * r * antennaOffset N i * d * θ =
        (r - antennaOffset N i * d * θ) ^ 2 +
          (antennaOffset N i * d) ^ 2 * (1 - θ ^ 2) := by ring
  rw [hdecomp]
  have h1 : 0 ≤ (r - antennaOffset N i * d * θ) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (antennaOffset N i * d) ^ 2 * (1 - θ ^ 2) :=
    mul_nonneg (sq_nonneg _) (by linarith)
  linarith

/-- Distance $r^{(i+1)} = \sqrt{r^2 + \delta_{i+1}^2 d^2 - 2 r \delta_{i+1} d \theta}$ from the
user equipment at $(\theta, r)$ to the $(i+1)$-th base-station antenna. -/
noncomputable def antennaDistance (N : ℕ) (d θ r : ℝ) (i : Fin N) : ℝ :=
  Real.sqrt (antennaDistanceRadicand N d θ r i)

theorem antennaDistance_def (N : ℕ) (d θ r : ℝ) (i : Fin N) :
    antennaDistance N d θ r i = Real.sqrt (antennaDistanceRadicand N d θ r i) := rfl

@[simp]
theorem antennaDistance_apply (N : ℕ) (d θ r : ℝ) (i : Fin N) :
    antennaDistance N d θ r i = Real.sqrt (antennaDistanceRadicand N d θ r i) := rfl

/-- The spherical-wave distance $r^{(i+1)}$ is always nonnegative. -/
theorem antennaDistance_nonneg (N : ℕ) (d θ r : ℝ) (i : Fin N) :
    0 ≤ antennaDistance N d θ r i :=
  Real.sqrt_nonneg _

/-- Squaring $r^{(i+1)}$ recovers $r^2 + \delta_{i+1}^2 d^2 - 2 r \delta_{i+1} d \theta$ whenever
$|\theta| \le 1$. -/
theorem antennaDistance_sq {N : ℕ} {d θ r : ℝ} (hθ : |θ| ≤ 1) (i : Fin N) :
    (antennaDistance N d θ r i) ^ 2 = antennaDistanceRadicand N d θ r i :=
  Real.sq_sqrt (antennaDistanceRadicand_nonneg hθ i)

/-- Far-field planar-wave approximation bound: for $r > 0$, $|\theta| \le 1$, and
$|\delta_{i+1} d| \le r / 2$, the spherical distance $r^{(i+1)}$ deviates from its first-order
planar approximation $r - \delta_{i+1} d \theta$ by at most $(\delta_{i+1} d)^2 / r$. -/
theorem abs_antennaDistance_sub_farField {N : ℕ} {d θ r : ℝ} (hr : 0 < r) (hθ : |θ| ≤ 1)
    (i : Fin N) (hfar : |antennaOffset N i * d| ≤ r / 2) :
    |antennaDistance N d θ r i - (r - antennaOffset N i * d * θ)| ≤
      (antennaOffset N i * d) ^ 2 / r := by
  set δd := antennaOffset N i * d
  set s := antennaDistance N d θ r i
  set p := r - δd * θ
  have hθ_bounds : -1 ≤ θ ∧ θ ≤ 1 := abs_le.mp hθ
  have hδd_bounds : -(r / 2) ≤ δd ∧ δd ≤ r / 2 := abs_le.mp hfar
  have hp_ge : r / 2 ≤ p := by
    have hprod : δd * θ ≤ r / 2 := by
      nlinarith [hθ_bounds.1, hθ_bounds.2, hδd_bounds.1, hδd_bounds.2]
    linarith
  have hs_nonneg : 0 ≤ s := antennaDistance_nonneg N d θ r i
  have hs_sq : s ^ 2 = p ^ 2 + δd ^ 2 * (1 - θ ^ 2) := by
    rw [antennaDistance_sq hθ i, antennaDistanceRadicand_apply]
    dsimp [p, δd]
    ring
  have hθ2 : θ ^ 2 ≤ 1 := by nlinarith [hθ_bounds.1, hθ_bounds.2]
  have hs_ge_p : p ≤ s := by
    have hp2_le_s2 : p ^ 2 ≤ s ^ 2 := by
      rw [hs_sq]
      nlinarith [sq_nonneg δd]
    nlinarith
  have hsp_ge : r ≤ s + p := by linarith
  have hsp_pos : 0 < s + p := by linarith
  rw [abs_of_nonneg (sub_nonneg.mpr hs_ge_p)]
  have hdiff_mul : (s - p) * (s + p) = δd ^ 2 * (1 - θ ^ 2) := by
    nlinarith [hs_sq]
  have hdiff_eq : s - p = δd ^ 2 * (1 - θ ^ 2) / (s + p) :=
    eq_div_of_mul_eq (ne_of_gt hsp_pos) hdiff_mul
  rw [hdiff_eq]
  have hnum_le : δd ^ 2 * (1 - θ ^ 2) ≤ δd ^ 2 := by
    nlinarith [sq_nonneg δd, sq_nonneg θ]
  calc
    δd ^ 2 * (1 - θ ^ 2) / (s + p) ≤ δd ^ 2 / (s + p) :=
      div_le_div_of_nonneg_right hnum_le (le_of_lt hsp_pos)
    _ ≤ δd ^ 2 / r :=
      div_le_div_of_nonneg_left (sq_nonneg δd) hr hsp_ge

/-- Near-field spherical-wave array response vector ${\bf b}(\theta, r) \in \mathbb{C}^N$ with
entries $\frac{1}{\sqrt{N}} \exp\bigl(j \frac{2\pi}{\lambda}(r^{(i+1)} - r)\bigr)$, matching
the conjugate-transposed row definition in `eq7`. -/
noncomputable def nearFieldResponse (N : ℕ) (lam d θ r : ℝ) : EuclideanSpace ℂ (Fin N) :=
  WithLp.toLp 2 fun i : Fin N ↦
    ((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((2 * Real.pi / lam *
        (antennaDistance N d θ r i - r) : ℝ) : ℂ))

theorem nearFieldResponse_def (N : ℕ) (lam d θ r : ℝ) :
    nearFieldResponse N lam d θ r = WithLp.toLp 2 fun i : Fin N ↦
      ((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((2 * Real.pi / lam *
          (antennaDistance N d θ r i - r) : ℝ) : ℂ)) := rfl

@[simp]
theorem nearFieldResponse_apply (N : ℕ) (lam d θ r : ℝ) (i : Fin N) :
    nearFieldResponse N lam d θ r i =
      ((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((2 * Real.pi / lam *
          (antennaDistance N d θ r i - r) : ℝ) : ℂ)) := rfl

/-- Each entry of ${\bf b}(\theta, r)$ has modulus $1 / \sqrt{N}$. -/
theorem norm_nearFieldResponse_entry (N : ℕ) (lam d θ r : ℝ) (i : Fin N) :
    ‖nearFieldResponse N lam d θ r i‖ = 1 / Real.sqrt (N : ℝ) := by
  rw [nearFieldResponse_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    Complex.norm_exp_I_mul_ofReal, mul_one]

/-- For $N \ge 1$, the near-field array response vector ${\bf b}(\theta, r)$ has unit
$\ell_2$-norm: $\|{\bf b}(\theta, r)\|_2 = 1$. -/
theorem norm_nearFieldResponse_eq_one {N : ℕ} (hN : 1 ≤ N) (lam d θ r : ℝ) :
    ‖nearFieldResponse N lam d θ r‖ = 1 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsq : ‖nearFieldResponse N lam d θ r‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [norm_nearFieldResponse_entry, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rw [div_pow, Real.sq_sqrt (le_of_lt hN_pos)]
    norm_num
    exact mul_inv_cancel₀ (ne_of_gt hN_pos)
  nlinarith [norm_nonneg (nearFieldResponse N lam d θ r)]

/-- The inner product of ${\bf b}(\theta, r)$ with itself equals $1$ whenever $N \ge 1$. -/
theorem inner_nearFieldResponse_self {N : ℕ} (hN : 1 ≤ N) (lam d θ r : ℝ) :
    inner ℂ (nearFieldResponse N lam d θ r) (nearFieldResponse N lam d θ r) = 1 := by
  rw [inner_self_eq_norm_sq_to_K, norm_nearFieldResponse_eq_one hN]
  norm_num

/-- Downlink received baseband signal $y = {\bf h}^H {\bf v} s + n$ (`eq1`). -/
noncomputable def downlinkReceivedSignal {N : ℕ} (h v : EuclideanSpace ℂ (Fin N))
    (s n : ℂ) : ℂ :=
  inner ℂ h v * s + n

theorem downlinkReceivedSignal_def {N : ℕ} (h v : EuclideanSpace ℂ (Fin N)) (s n : ℂ) :
    downlinkReceivedSignal h v s n = inner ℂ h v * s + n := rfl

@[simp]
theorem downlinkReceivedSignal_apply {N : ℕ} (h v : EuclideanSpace ℂ (Fin N)) (s n : ℂ) :
    downlinkReceivedSignal h v s n = inner ℂ h v * s + n := rfl

/-- Cauchy-Schwarz and triangle upper bound on the received signal amplitude $|y|$. -/
theorem norm_downlinkReceivedSignal_le {N : ℕ} (h v : EuclideanSpace ℂ (Fin N)) (s n : ℂ) :
    ‖downlinkReceivedSignal h v s n‖ ≤ ‖h‖ * ‖v‖ * ‖s‖ + ‖n‖ := by
  rw [downlinkReceivedSignal_apply]
  calc
    ‖inner ℂ h v * s + n‖ ≤ ‖inner ℂ h v * s‖ + ‖n‖ := norm_add_le _ _
    _ = ‖inner ℂ h v‖ * ‖s‖ + ‖n‖ := by rw [norm_mul]
    _ ≤ (‖h‖ * ‖v‖) * ‖s‖ + ‖n‖ := by
      gcongr
      exact norm_inner_le_norm h v

/-- Normalized beamforming gain $G({\bf v}, \theta, r) = \sqrt{N} {\bf b}(\theta, r)^H {\bf v}$
of codeword ${\bf v}$ at angle $\theta$ and distance $r$. -/
noncomputable def beamformingGain {N : ℕ} (v : EuclideanSpace ℂ (Fin N))
    (lam d θ r : ℝ) : ℂ :=
  ((Real.sqrt (N : ℝ) : ℝ) : ℂ) * inner ℂ (nearFieldResponse N lam d θ r) v

theorem beamformingGain_def {N : ℕ} (v : EuclideanSpace ℂ (Fin N)) (lam d θ r : ℝ) :
    beamformingGain v lam d θ r =
      ((Real.sqrt (N : ℝ) : ℝ) : ℂ) * inner ℂ (nearFieldResponse N lam d θ r) v := rfl

@[simp]
theorem beamformingGain_apply {N : ℕ} (v : EuclideanSpace ℂ (Fin N)) (lam d θ r : ℝ) :
    beamformingGain v lam d θ r =
      ((Real.sqrt (N : ℝ) : ℝ) : ℂ) * inner ℂ (nearFieldResponse N lam d θ r) v := rfl

/-- For any $N \ge 1$ and codeword ${\bf v}$, the beamforming gain amplitude satisfies
$|G({\bf v}, \theta, r)| \le \sqrt{N} \|{\bf v}\|_2$. -/
theorem norm_beamformingGain_le {N : ℕ} (hN : 1 ≤ N) (v : EuclideanSpace ℂ (Fin N))
    (lam d θ r : ℝ) :
    ‖beamformingGain v lam d θ r‖ ≤ Real.sqrt (N : ℝ) * ‖v‖ := by
  rw [beamformingGain_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  calc
    Real.sqrt (N : ℝ) * ‖inner ℂ (nearFieldResponse N lam d θ r) v‖
      ≤ Real.sqrt (N : ℝ) * (‖nearFieldResponse N lam d θ r‖ * ‖v‖) := by
        gcongr
        exact norm_inner_le_norm _ _
    _ = Real.sqrt (N : ℝ) * ‖v‖ := by
        rw [norm_nearFieldResponse_eq_one hN, one_mul]

/-- Focusing ${\bf v} = {\bf b}(\theta, r)$ achieves the maximum array gain $\sqrt{N}$. -/
theorem beamformingGain_self {N : ℕ} (hN : 1 ≤ N) (lam d θ r : ℝ) :
    beamformingGain (nearFieldResponse N lam d θ r) lam d θ r =
      ((Real.sqrt (N : ℝ) : ℝ) : ℂ) := by
  rw [beamformingGain_apply, inner_nearFieldResponse_self hN, mul_one]

/-- Polar-domain codebook matrix ${\bf A} \in \mathbb{C}^{N \times S}$ (`eq8`) whose $m$-th column
is the near-field array response vector ${\bf b}(\theta_m, r_m)$ for `grid m = (θ_m, r_m)`. -/
noncomputable def polarCodebookMatrix (N S : ℕ) (lam d : ℝ) (grid : Fin S → ℝ × ℝ) :
    Matrix (Fin N) (Fin S) ℂ :=
  Matrix.of fun i m ↦ nearFieldResponse N lam d (grid m).1 (grid m).2 i

theorem polarCodebookMatrix_def (N S : ℕ) (lam d : ℝ) (grid : Fin S → ℝ × ℝ) :
    polarCodebookMatrix N S lam d grid =
      Matrix.of fun i m ↦ nearFieldResponse N lam d (grid m).1 (grid m).2 i := rfl

@[simp]
theorem polarCodebookMatrix_apply (N S : ℕ) (lam d : ℝ) (grid : Fin S → ℝ × ℝ)
    (i : Fin N) (m : Fin S) :
    polarCodebookMatrix N S lam d grid i m =
      nearFieldResponse N lam d (grid m).1 (grid m).2 i := rfl

/-- Every column of the polar-domain codebook matrix ${\bf A}$ has unit $\ell_2$-norm for
$N \ge 1$. -/
theorem norm_polarCodebookMatrix_col {N S : ℕ} (hN : 1 ≤ N) (lam d : ℝ)
    (grid : Fin S → ℝ × ℝ) (m : Fin S) :
    ‖WithLp.toLp 2 (fun i : Fin N ↦ polarCodebookMatrix N S lam d grid i m)‖ = 1 := by
  have hcol :
      (WithLp.toLp 2 (fun i : Fin N ↦ polarCodebookMatrix N S lam d grid i m)) =
        nearFieldResponse N lam d (grid m).1 (grid m).2 := by
    ext i
    rfl
  rw [hcol]
  exact norm_nearFieldResponse_eq_one hN lam d (grid m).1 (grid m).2

/-- Ideal beam pattern amplitude $|g_{\bf v}(\theta, r)|$ (`coverage`): equal to $\sqrt{C_{\bf v}}$
inside the target angle-distance cell $B_\theta \times B_r$, and $0$ outside. -/
noncomputable def idealBeamAmplitude (Bθ Br : Set ℝ) (C_v θ r : ℝ) : ℝ :=
  by
    classical
    exact if θ ∈ Bθ ∧ r ∈ Br then Real.sqrt C_v else 0

theorem idealBeamAmplitude_def (Bθ Br : Set ℝ) (C_v θ r : ℝ) :
    idealBeamAmplitude Bθ Br C_v θ r =
      by
        classical
        exact if θ ∈ Bθ ∧ r ∈ Br then Real.sqrt C_v else 0 := rfl

/-- The ideal beam pattern amplitude is always nonnegative. -/
theorem idealBeamAmplitude_nonneg (Bθ Br : Set ℝ) (C_v θ r : ℝ) :
    0 ≤ idealBeamAmplitude Bθ Br C_v θ r := by
  rw [idealBeamAmplitude_def]
  split_ifs
  · exact Real.sqrt_nonneg _
  · exact le_rfl

/-- Inside the target angle-distance cell, $|g_{\bf v}(\theta, r)| = \sqrt{C_{\bf v}}$. -/
theorem idealBeamAmplitude_of_mem {Bθ Br : Set ℝ} {C_v θ r : ℝ} (hθ : θ ∈ Bθ) (hr : r ∈ Br) :
    idealBeamAmplitude Bθ Br C_v θ r = Real.sqrt C_v := by
  classical
  rw [idealBeamAmplitude_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨hθ, hr⟩ h

/-- Outside the target angle-distance cell, $|g_{\bf v}(\theta, r)| = 0$. -/
theorem idealBeamAmplitude_of_not_mem {Bθ Br : Set ℝ} {C_v θ r : ℝ}
    (h : ¬(θ ∈ Bθ ∧ r ∈ Br)) :
    idealBeamAmplitude Bθ Br C_v θ r = 0 := by
  classical
  rw [idealBeamAmplitude_def]
  exact ite_eq_right_iff.mpr fun h' ↦ absurd h' h

/-- Objective $\|{\bf A}^H {\bf v} - {\bf g}\|_2^2$ of the theoretical codeword design problem
(`P1`). -/
noncomputable def theoreticalCodewordObj {N S : ℕ} (A : Matrix (Fin N) (Fin S) ℂ)
    (v : EuclideanSpace ℂ (Fin N)) (g : EuclideanSpace ℂ (Fin S)) : ℝ :=
  ‖WithLp.toLp 2 (A.conjTranspose.mulVec v.ofLp) - g‖ ^ 2

theorem theoreticalCodewordObj_def {N S : ℕ} (A : Matrix (Fin N) (Fin S) ℂ)
    (v : EuclideanSpace ℂ (Fin N)) (g : EuclideanSpace ℂ (Fin S)) :
    theoreticalCodewordObj A v g =
      ‖WithLp.toLp 2 (A.conjTranspose.mulVec v.ofLp) - g‖ ^ 2 := rfl

/-- The theoretical codeword approximation objective (`P1`) is nonnegative. -/
theorem theoreticalCodewordObj_nonneg {N S : ℕ} (A : Matrix (Fin N) (Fin S) ℂ)
    (v : EuclideanSpace ℂ (Fin N)) (g : EuclideanSpace ℂ (Fin S)) :
    0 ≤ theoreticalCodewordObj A v g :=
  sq_nonneg _

/-- $b$-bit quantized phase level $\pi\bigl(-1 + \frac{2k + 1}{2^b}\bigr)$ for
$k \in \{0, \dots, 2^b - 1\}$ (`P2`). -/
noncomputable def quantizedPhase (b : ℕ) (k : Fin (2 ^ b)) : ℝ :=
  Real.pi * (-1 + (2 * (k : ℝ) + 1) / ((2 : ℝ) ^ b))

theorem quantizedPhase_def (b : ℕ) (k : Fin (2 ^ b)) :
    quantizedPhase b k = Real.pi * (-1 + (2 * (k : ℝ) + 1) / ((2 : ℝ) ^ b)) := rfl

@[simp]
theorem quantizedPhase_apply (b : ℕ) (k : Fin (2 ^ b)) :
    quantizedPhase b k = Real.pi * (-1 + (2 * (k : ℝ) + 1) / ((2 : ℝ) ^ b)) := rfl

/-- Every $b$-bit quantized phase lies strictly inside $(-\pi, \pi)$. -/
theorem quantizedPhase_mem_Ioo (b : ℕ) (k : Fin (2 ^ b)) :
    quantizedPhase b k ∈ Set.Ioo (-Real.pi) Real.pi := by
  rw [quantizedPhase_apply, Set.mem_Ioo]
  have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
  have hk1 : (k : ℝ) + 1 ≤ (2 : ℝ) ^ b := by
    have hle : ((k : ℕ) + 1 : ℝ) ≤ ((2 ^ b : ℕ) : ℝ) := by exact_mod_cast k.isLt
    simpa using hle
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
  have hfrac_pos : 0 < (2 * (k : ℝ) + 1) / ((2 : ℝ) ^ b) := by positivity
  have hfrac_lt : (2 * (k : ℝ) + 1) / ((2 : ℝ) ^ b) < 2 := by
    rw [div_lt_iff₀ hpow_pos]
    linarith
  constructor <;> nlinarith [Real.pi_pos]

/-- The $2^b$ quantized phase levels are strictly increasing in $k$. -/
theorem quantizedPhase_strictMono (b : ℕ) :
    StrictMono (quantizedPhase b) := by
  intro k₁ k₂ hk
  simp only [quantizedPhase_apply]
  have hk' : (k₁ : ℝ) < (k₂ : ℝ) := Nat.cast_lt.mpr hk
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
  have hdiv : (2 * (k₁ : ℝ) + 1) / ((2 : ℝ) ^ b) < (2 * (k₂ : ℝ) + 1) / ((2 : ℝ) ^ b) :=
    div_lt_div_of_pos_right (by linarith) hpow_pos
  nlinarith [Real.pi_pos]

/-- Predicate asserting that an $N \times N_{\rm RF}$ analog beamforming matrix ${\bf F}_{\rm RF}$
has entries drawn from the $b$-bit quantized unit-modulus phase shifter alphabet $\Phi_b$ (`P2`). -/
def IsQuantizedPhaseMatrix {N N_RF : ℕ} (b : ℕ) (F_RF : Matrix (Fin N) (Fin N_RF) ℂ) : Prop :=
  ∀ (n : Fin N) (i : Fin N_RF), ∃ k : Fin (2 ^ b),
    F_RF n i = Complex.exp (Complex.I * (quantizedPhase b k : ℂ))

theorem isQuantizedPhaseMatrix_def {N N_RF : ℕ} (b : ℕ) (F_RF : Matrix (Fin N) (Fin N_RF) ℂ) :
    IsQuantizedPhaseMatrix b F_RF ↔
      ∀ (n : Fin N) (i : Fin N_RF), ∃ k : Fin (2 ^ b),
        F_RF n i = Complex.exp (Complex.I * (quantizedPhase b k : ℂ)) := Iff.rfl

@[simp]
theorem isQuantizedPhaseMatrix_iff {N N_RF : ℕ} (b : ℕ) (F_RF : Matrix (Fin N) (Fin N_RF) ℂ) :
    IsQuantizedPhaseMatrix b F_RF ↔
      ∀ (n : Fin N) (i : Fin N_RF), ∃ k : Fin (2 ^ b),
        F_RF n i = Complex.exp (Complex.I * (quantizedPhase b k : ℂ)) := Iff.rfl

/-- Every entry of a quantized-phase analog beamforming matrix has unit modulus. -/
theorem norm_entry_of_isQuantizedPhaseMatrix {N N_RF b : ℕ}
    {F_RF : Matrix (Fin N) (Fin N_RF) ℂ} (hF : IsQuantizedPhaseMatrix b F_RF)
    (n : Fin N) (i : Fin N_RF) :
    ‖F_RF n i‖ = 1 := by
  obtain ⟨k, hk⟩ := hF n i
  rw [hk, Complex.norm_exp_I_mul_ofReal]

/-- The squared Frobenius norm $\|{\bf F}_{\rm RF}\|_F^2$ of a quantized-phase analog precoder
equals $N \cdot N_{\rm RF}$. -/
theorem frobeniusNormSq_of_isQuantizedPhaseMatrix {N N_RF b : ℕ}
    {F_RF : Matrix (Fin N) (Fin N_RF) ℂ} (hF : IsQuantizedPhaseMatrix b F_RF) :
    ∑ n : Fin N, ∑ i : Fin N_RF, ‖F_RF n i‖ ^ 2 = (N : ℝ) * (N_RF : ℝ) := by
  simp only [norm_entry_of_isQuantizedPhaseMatrix hF, one_pow, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

end Papers.arxiv_2212_14705

end
