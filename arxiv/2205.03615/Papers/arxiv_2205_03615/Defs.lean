module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Lu, Linglong Dai, "Near-Field Channel
   Estimation in Mixed LoS/NLoS Environments for Extremely Large-Scale MIMO Systems",
   arXiv:2205.03615 (v2), https://arxiv.org/abs/2205.03615, DOI:
   https://doi.org/10.1109/TCOMM.2023.3260242. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Definitions for Mixed LoS/NLoS Near-Field XL-MIMO Channel Estimation

This module defines the system model, near-field array response vectors, existing XL-MISO and
XL-MIMO channel models, the proposed geometric free-space LoS and mixed LoS/NLoS near-field
XL-MIMO channel models, MIMO Rayleigh distances (MIMO-RD and MIMO-ARD), the LoS parameter
estimation objective, matrix vectorization, and the closed-form Cramér-Rao lower bound (CRLB)
from Yu Lu and Linglong Dai, *Near-Field Channel Estimation in Mixed LoS/NLoS Environments for
Extremely Large-Scale MIMO Systems* (`arXiv:2205.03615v2`, Sections II-V).
-/

namespace Papers.arxiv_2205_03615

open scoped Matrix Kronecker ComplexConjugate Matrix.Norms.Frobenius

public section

/-- Centered antenna element offset $\delta_n = \frac{2(n+1) - N - 1}{2} = n - \frac{N - 1}{2}$
for element $n \in \{0, \dots, N-1\}$ of an $N$-element uniform linear array (Section II-B,
Eq. (4)). -/
noncomputable def elementOffset (N : ℕ) (n : Fin N) : ℝ :=
  (n : ℝ) - ((N : ℝ) - 1) / 2

theorem elementOffset_def (N : ℕ) (n : Fin N) :
    elementOffset N n = (n : ℝ) - ((N : ℝ) - 1) / 2 := by
  unfold elementOffset; rfl

theorem elementOffset_eq_oneBased (N : ℕ) (n : Fin N) :
    elementOffset N n = (2 * ((n : ℝ) + 1) - (N : ℝ) - 1) / 2 := by
  rw [elementOffset_def]
  ring

theorem elementOffset_rev (N : ℕ) (n : Fin N) :
    elementOffset N n.rev = -elementOffset N n := by
  simp only [elementOffset_def, Fin.val_rev]
  have hn : (n : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt n.isLt
  rw [Nat.cast_sub (by omega : n + 1 ≤ N), Nat.cast_add, Nat.cast_one]
  ring

/-- Distance $r_l^{(n)} = \sqrt{r_l^2 + \delta_n^2 d^2 - 2 r_l \delta_n d \sin\theta_l}$
between a scatterer at distance $r_l$ and angle $\theta_l$ from the array center and the
$n$-th antenna element with spacing $d$ (Section II-B, Eq. (4)). -/
noncomputable def scattererDistance (N : ℕ) (r θ d : ℝ) (n : Fin N) : ℝ :=
  Real.sqrt (r ^ 2 + (elementOffset N n) ^ 2 * d ^ 2 - 2 * r * elementOffset N n * d * Real.sin θ)

theorem scattererDistance_def (N : ℕ) (r θ d : ℝ) (n : Fin N) :
    scattererDistance N r θ d n =
      Real.sqrt
        (r ^ 2 + (elementOffset N n) ^ 2 * d ^ 2 - 2 * r * elementOffset N n * d * Real.sin θ) := by
  unfold scattererDistance; rfl

/-- Near-field spherical-wave array response vector
$\mathbf{b}(\theta, r) = \frac{1}{\sqrt{N}} [e^{j \frac{2\pi}{\lambda}(r^{(1)} - r)}, \dots,
e^{j \frac{2\pi}{\lambda}(r^{(N)} - r)}]^T \in \mathbb{C}^N$ (Section II-B, Eq. (4)). -/
noncomputable def nearFieldArrayResponse (N : ℕ) (θ r d lam : ℝ) : Fin N → ℂ :=
  fun n =>
    ((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ) *
      Complex.exp
        (Complex.I * ((2 * Real.pi / lam * (scattererDistance N r θ d n - r) : ℝ) : ℂ))

@[simp]
theorem nearFieldArrayResponse_apply (N : ℕ) (θ r d lam : ℝ) (n : Fin N) :
    nearFieldArrayResponse N θ r d lam n =
      ((1 / Real.sqrt (N : ℝ) : ℝ) : ℂ) *
        Complex.exp
          (Complex.I * ((2 * Real.pi / lam * (scattererDistance N r θ d n - r) : ℝ) : ℂ)) := by
  unfold nearFieldArrayResponse; rfl

/-- Existing near-field XL-MISO channel vector
$\mathbf{h}_{\mathrm{n\text{-}f}} = \sqrt{\frac{N_1}{L}} \sum_{l=1}^L \alpha_l
\mathbf{b}(\theta_l, r_l)$ (Section II-B, Eq. (3)). -/
noncomputable def nearFieldMISOChannel (N₁ L : ℕ) (α θ r : Fin L → ℝ) (d lam : ℝ) :
    Fin N₁ → ℂ :=
  fun n =>
    ((Real.sqrt ((N₁ : ℝ) / (L : ℝ)) : ℝ) : ℂ) *
      ∑ l : Fin L, (α l : ℂ) * nearFieldArrayResponse N₁ (θ l) (r l) d lam n

@[simp]
theorem nearFieldMISOChannel_apply (N₁ L : ℕ) (α θ r : Fin L → ℝ) (d lam : ℝ) (n : Fin N₁) :
    nearFieldMISOChannel N₁ L α θ r d lam n =
      ((Real.sqrt ((N₁ : ℝ) / (L : ℝ)) : ℝ) : ℂ) *
        ∑ l : Fin L, (α l : ℂ) * nearFieldArrayResponse N₁ (θ l) (r l) d lam n := by
  unfold nearFieldMISOChannel; rfl

/-- Polar-domain transform dictionary matrix $\mathbf{D} \in \mathbb{C}^{N \times S}$ whose
columns are near-field array response vectors sampled at polar grid points $(\theta_s, r_s)$
(Section II-B, Eq. (6), and Section II-C, Eq. (10)). -/
noncomputable def polarTransformMatrix (N S : ℕ) (θGrid rGrid : Fin S → ℝ) (d lam : ℝ) :
    Matrix (Fin N) (Fin S) ℂ :=
  fun n s => nearFieldArrayResponse N (θGrid s) (rGrid s) d lam n

@[simp]
theorem polarTransformMatrix_apply (N S : ℕ) (θGrid rGrid : Fin S → ℝ) (d lam : ℝ)
    (n : Fin N) (s : Fin S) :
    polarTransformMatrix N S θGrid rGrid d lam n s =
      nearFieldArrayResponse N (θGrid s) (rGrid s) d lam n := by
  unfold polarTransformMatrix; rfl

/-- Existing near-field XL-MIMO channel modeled as a sum of products of receiver and transmitter
near-field array response vectors
$\mathbf{H}_{\mathrm{n\text{-}f}} = \sum_{l=1}^L g_l \mathbf{b}(\theta_r^l, d_r^l)
\mathbf{b}^H(\theta_t^l, d_t^l)$ (Section II-C, Eq. (8)). -/
noncomputable def nearFieldMIMOChannel (N₁ N₂ L : ℕ) (g : Fin L → ℂ)
    (θr dr θt dt : Fin L → ℝ) (d lam : ℝ) : Matrix (Fin N₂) (Fin N₁) ℂ :=
  fun n₂ n₁ =>
    ∑ l : Fin L,
      g l * nearFieldArrayResponse N₂ (θr l) (dr l) d lam n₂ *
        star (nearFieldArrayResponse N₁ (θt l) (dt l) d lam n₁)

@[simp]
theorem nearFieldMIMOChannel_apply (N₁ N₂ L : ℕ) (g : Fin L → ℂ)
    (θr dr θt dt : Fin L → ℝ) (d lam : ℝ) (n₂ : Fin N₂) (n₁ : Fin N₁) :
    nearFieldMIMOChannel N₁ N₂ L g θr dr θt dt d lam n₂ n₁ =
      ∑ l : Fin L,
        g l * nearFieldArrayResponse N₂ (θr l) (dr l) d lam n₂ *
          star (nearFieldArrayResponse N₁ (θt l) (dt l) d lam n₁) := by
  unfold nearFieldMIMOChannel; rfl

/-- Polar-domain representation $\mathbf{H}_{\mathrm{n\text{-}f}} = \mathbf{D}_r
\mathbf{H}^P_{\mathrm{n\text{-}f}} \mathbf{D}_t^H$ (Section II-C, Eq. (11)). -/
noncomputable def polarMIMOChannel {N₁ N₂ S₁ S₂ : ℕ}
    (Dr : Matrix (Fin N₂) (Fin S₂) ℂ) (Dt : Matrix (Fin N₁) (Fin S₁) ℂ)
    (HP : Matrix (Fin S₂) (Fin S₁) ℂ) : Matrix (Fin N₂) (Fin N₁) ℂ :=
  Dr * HP * Dtᴴ

theorem polarMIMOChannel_def {N₁ N₂ S₁ S₂ : ℕ}
    (Dr : Matrix (Fin N₂) (Fin S₂) ℂ) (Dt : Matrix (Fin N₁) (Fin S₁) ℂ)
    (HP : Matrix (Fin S₂) (Fin S₁) ℂ) :
    polarMIMOChannel Dr Dt HP = Dr * HP * Dtᴴ := by
  unfold polarMIMOChannel; rfl

/-- Exact Euclidean squared distance $(r\cos\theta - d_2\sin\varphi)^2 +
(r\sin\theta + d_2\cos\varphi - d_1)^2$ between transmitter element $(0, d_1)$ and receiver
element $(r\cos\theta - d_2\sin\varphi, r\sin\theta + d_2\cos\varphi)$ (Section III-A,
first line of Eq. (13)). -/
noncomputable def losDistanceSqGeom (r θ φ d₁ d₂ : ℝ) : ℝ :=
  (r * Real.cos θ - d₂ * Real.sin φ) ^ 2 + (r * Real.sin θ + d₂ * Real.cos φ - d₁) ^ 2

theorem losDistanceSqGeom_def (r θ φ d₁ d₂ : ℝ) :
    losDistanceSqGeom r θ φ d₁ d₂ =
      (r * Real.cos θ - d₂ * Real.sin φ) ^ 2 + (r * Real.sin θ + d₂ * Real.cos φ - d₁) ^ 2 := by
  unfold losDistanceSqGeom; rfl

/-- Expanded trigonometric squared distance expression written in the second line of Eq. (13)
of the source manuscript (with $\sin(\varphi + \theta)$). -/
noncomputable def losDistanceSqExpanded (r θ φ d₁ d₂ : ℝ) : ℝ :=
  r ^ 2 + d₁ ^ 2 + d₂ ^ 2 +
    2 * (r * d₂ * Real.sin (φ + θ) - r * d₁ * Real.sin θ - d₁ * d₂ * Real.cos φ)

theorem losDistanceSqExpanded_def (r θ φ d₁ d₂ : ℝ) :
    losDistanceSqExpanded r θ φ d₁ d₂ =
      r ^ 2 + d₁ ^ 2 + d₂ ^ 2 +
        2 * (r * d₂ * Real.sin (φ + θ) - r * d₁ * Real.sin θ - d₁ * d₂ * Real.cos φ) := by
  unfold losDistanceSqExpanded; rfl

/-- Geometric free-space distance $r_{n_2, n_1}$ between the $n_1$-th transmitter antenna
($d_1 = (n_1 + 1) d$) and the $n_2$-th receiver antenna ($d_2 = (n_2 + 1) d$) (Section III-A,
Eq. (13)). -/
noncomputable def losDistance (N₁ N₂ : ℕ) (r θ φ d : ℝ) (n₂ : Fin N₂) (n₁ : Fin N₁) : ℝ :=
  Real.sqrt (losDistanceSqGeom r θ φ (((n₁ : ℝ) + 1) * d) (((n₂ : ℝ) + 1) * d))

theorem losDistance_def (N₁ N₂ : ℕ) (r θ φ d : ℝ) (n₂ : Fin N₂) (n₁ : Fin N₁) :
    losDistance N₁ N₂ r θ φ d n₂ n₁ =
      Real.sqrt (losDistanceSqGeom r θ φ (((n₁ : ℝ) + 1) * d) (((n₂ : ℝ) + 1) * d)) := by
  unfold losDistance; rfl

/-- Geometric free-space LoS channel matrix
$\mathbf{H}_{\mathrm{LoS}}(r, \theta, \varphi)_{n_2, n_1} =
\frac{1}{r_{n_2, n_1}} e^{-j \frac{2\pi}{\lambda} r_{n_2, n_1}}$ (Section III-A,
Eqs. (12) and (14)). -/
noncomputable def losChannelMatrix (N₁ N₂ : ℕ) (r θ φ d lam : ℝ) : Matrix (Fin N₂) (Fin N₁) ℂ :=
  fun n₂ n₁ =>
    let rmn := losDistance N₁ N₂ r θ φ d n₂ n₁
    ((1 / rmn : ℝ) : ℂ) * Complex.exp (-Complex.I * ((2 * Real.pi / lam * rmn : ℝ) : ℂ))

@[simp]
theorem losChannelMatrix_apply (N₁ N₂ : ℕ) (r θ φ d lam : ℝ) (n₂ : Fin N₂) (n₁ : Fin N₁) :
    losChannelMatrix N₁ N₂ r θ φ d lam n₂ n₁ =
      ((1 / losDistance N₁ N₂ r θ φ d n₂ n₁ : ℝ) : ℂ) *
        Complex.exp
          (-Complex.I * ((2 * Real.pi / lam * losDistance N₁ N₂ r θ φ d n₂ n₁ : ℝ) : ℂ)) := by
  unfold losChannelMatrix; rfl

/-- Proposed mixed LoS/NLoS near-field XL-MIMO channel model
$\mathbf{H} = \mathbf{H}_{\mathrm{LoS}}(r, \theta, \varphi) + \mathbf{D}_r
\left(\sum_{l=1}^L g_l \mathbf{b}(\theta_r^l, d_r^l)\mathbf{b}^H(\theta_t^l, d_t^l)\right)
\mathbf{D}_t^H$ (Section III-B, Eq. (15)). -/
noncomputable def mixedNearFieldMIMOChannel {N₁ N₂ S₁ S₂ : ℕ} (L : ℕ)
    (r θ φ d lam : ℝ)
    (Dr : Matrix (Fin N₂) (Fin S₂) ℂ) (Dt : Matrix (Fin N₁) (Fin S₁) ℂ)
    (g : Fin L → ℂ) (θr dr θt dt : Fin L → ℝ) : Matrix (Fin N₂) (Fin N₁) ℂ :=
  losChannelMatrix N₁ N₂ r θ φ d lam +
    polarMIMOChannel Dr Dt (nearFieldMIMOChannel S₁ S₂ L g θr dr θt dt d lam)

theorem mixedNearFieldMIMOChannel_def {N₁ N₂ S₁ S₂ : ℕ} (L : ℕ)
    (r θ φ d lam : ℝ)
    (Dr : Matrix (Fin N₂) (Fin S₂) ℂ) (Dt : Matrix (Fin N₁) (Fin S₁) ℂ)
    (g : Fin L → ℂ) (θr dr θt dt : Fin L → ℝ) :
    mixedNearFieldMIMOChannel L r θ φ d lam Dr Dt g θr dr θt dt =
      losChannelMatrix N₁ N₂ r θ φ d lam +
        polarMIMOChannel Dr Dt (nearFieldMIMOChannel S₁ S₂ L g θr dr θt dt d lam) := by
  unfold mixedNearFieldMIMOChannel; rfl

/-- Exact distance $r_{n_2, n_1} = \sqrt{(r\cos\theta)^2 + (r\sin\theta + d_2 - d_1)^2}$ between
parallel transmitter and receiver linear arrays at center distance $r$ and angle $\theta$
(Section IV, Eq. (16)). -/
noncomputable def parallelLosDistance (r θ d₁ d₂ : ℝ) : ℝ :=
  Real.sqrt ((r * Real.cos θ) ^ 2 + (r * Real.sin θ + d₂ - d₁) ^ 2)

theorem parallelLosDistance_def (r θ d₁ d₂ : ℝ) :
    parallelLosDistance r θ d₁ d₂ =
      Real.sqrt ((r * Real.cos θ) ^ 2 + (r * Real.sin θ + d₂ - d₁) ^ 2) := by
  unfold parallelLosDistance; rfl

/-- Far-field first-order planar-wavefront distance approximation
$r_{n_2, n_1}^{\mathrm{far}} = r + (d_2 - d_1)\sin\theta$ (Section IV-A, Eq. (18)). -/
noncomputable def farFieldApproxDistance (r θ d₁ d₂ : ℝ) : ℝ :=
  r + (d₂ - d₁) * Real.sin θ

theorem farFieldApproxDistance_def (r θ d₁ d₂ : ℝ) :
    farFieldApproxDistance r θ d₁ d₂ = r + (d₂ - d₁) * Real.sin θ := by
  unfold farFieldApproxDistance; rfl

/-- Second-order phase discrepancy $\Delta_{\mathrm{far}} =
\frac{\pi (d_2 - d_1)^2 \cos^2\theta}{\lambda r}$ between far-field planar wavefronts and
near-field spherical wavefronts (Section IV-A, Eq. (20)). -/
noncomputable def mimoPhaseDiscrepancyFar (r lam θ d₁ d₂ : ℝ) : ℝ :=
  Real.pi * (d₂ - d₁) ^ 2 * (Real.cos θ) ^ 2 / (lam * r)

theorem mimoPhaseDiscrepancyFar_def (r lam θ d₁ d₂ : ℝ) :
    mimoPhaseDiscrepancyFar r lam θ d₁ d₂ =
      Real.pi * (d₂ - d₁) ^ 2 * (Real.cos θ) ^ 2 / (lam * r) := by
  unfold mimoPhaseDiscrepancyFar; rfl

/-- MIMO Rayleigh distance $\mathrm{MIMO\text{-}RD} = \frac{2(D_1 + D_2)^2}{\lambda}$ for
transmitter aperture $D_1$, receiver aperture $D_2$, and wavelength $\lambda$ (Section IV-A,
Eq. (22)). -/
noncomputable def mimoRD (D₁ D₂ lam : ℝ) : ℝ :=
  2 * (D₁ + D₂) ^ 2 / lam

theorem mimoRD_def (D₁ D₂ lam : ℝ) :
    mimoRD D₁ D₂ lam = 2 * (D₁ + D₂) ^ 2 / lam := by
  unfold mimoRD; rfl

/-- Second-order phase discrepancy $\Delta_{\mathrm{near}} =
\frac{2\pi}{\lambda} \left|\frac{\cos^2\theta \, d_1 d_2}{r}\right|$ between the proposed
geometric LoS model and the existing two-MISO near-field model (Section IV-B, Eq. (24)). -/
noncomputable def mimoPhaseDiscrepancyNear (r lam θ d₁ d₂ : ℝ) : ℝ :=
  2 * Real.pi / lam * |(Real.cos θ) ^ 2 * d₁ * d₂ / r|

theorem mimoPhaseDiscrepancyNear_def (r lam θ d₁ d₂ : ℝ) :
    mimoPhaseDiscrepancyNear r lam θ d₁ d₂ =
      2 * Real.pi / lam * |(Real.cos θ) ^ 2 * d₁ * d₂ / r| := by
  unfold mimoPhaseDiscrepancyNear; rfl

/-- MIMO advanced Rayleigh distance $\mathrm{MIMO\text{-}ARD} = \frac{4 D_1 D_2}{\lambda}$
for transmitter aperture $D_1$, receiver aperture $D_2$, and wavelength $\lambda$ (Section IV-B,
Eq. (26)). -/
noncomputable def mimoARD (D₁ D₂ lam : ℝ) : ℝ :=
  4 * D₁ * D₂ / lam

theorem mimoARD_def (D₁ D₂ lam : ℝ) :
    mimoARD D₁ D₂ lam = 4 * D₁ * D₂ / lam := by
  unfold mimoARD; rfl

/-- Least-squares Frobenius objective
$G(\mathbf{H}) = \|\mathbf{Y} - \mathbf{W}\mathbf{H}\mathbf{P}\|_F^2$
for Stage 1 LoS channel estimation (Section V-A, Eqs. (27) and (29)). -/
noncomputable def losObjective {NrRF N₁ N₂ M : ℕ}
    (Y : Matrix (Fin NrRF) (Fin M) ℂ) (W : Matrix (Fin NrRF) (Fin N₂) ℂ)
    (H : Matrix (Fin N₂) (Fin N₁) ℂ) (P : Matrix (Fin N₁) (Fin M) ℂ) : ℝ :=
  ‖Y - W * H * P‖ ^ 2

theorem losObjective_def {NrRF N₁ N₂ M : ℕ}
    (Y : Matrix (Fin NrRF) (Fin M) ℂ) (W : Matrix (Fin NrRF) (Fin N₂) ℂ)
    (H : Matrix (Fin N₂) (Fin N₁) ℂ) (P : Matrix (Fin N₁) (Fin M) ℂ) :
    losObjective Y W H P = ‖Y - W * H * P‖ ^ 2 := by
  unfold losObjective; rfl

/-- Column-major matrix vectorization $\mathrm{vec}(\mathbf{A}) \in \mathbb{C}^{n \times m}$
given by $\mathrm{vec}(\mathbf{A})(j, i) = \mathbf{A}_{i, j}$ (Section V-C, Eq. (37)). -/
def vectorize {m n α : Type*} (A : Matrix m n α) : n × m → α :=
  fun ji => A ji.2 ji.1

@[simp]
theorem vectorize_apply {m n α : Type*} (A : Matrix m n α) (j : n) (i : m) :
    vectorize A (j, i) = A i j := by
  unfold vectorize; rfl

/-- Closed-form Cramér-Rao lower bound
$\mathrm{CRLB} = 2\sigma^2 \frac{N_1 N_2}{M N_{\mathrm{r}}^{\mathrm{RF}}}$
for unbiased estimation of an $N_2 \times N_1$ channel matrix from $M$ pilot slots with
$N_{\mathrm{r}}^{\mathrm{RF}}$ receiver RF chains and noise variance $\sigma^2$ (Section V-C,
Eq. (46)). -/
noncomputable def crlbClosedForm (σsq : ℝ) (N₁ N₂ M NrRF : ℕ) : ℝ :=
  2 * σsq * ((N₁ : ℝ) * (N₂ : ℝ) / ((M : ℝ) * (NrRF : ℝ)))

theorem crlbClosedForm_def (σsq : ℝ) (N₁ N₂ M NrRF : ℕ) :
    crlbClosedForm σsq N₁ N₂ M NrRF =
      2 * σsq * ((N₁ : ℝ) * (N₂ : ℝ) / ((M : ℝ) * (NrRF : ℝ))) := by
  unfold crlbClosedForm; rfl

end

end Papers.arxiv_2205_03615
