module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Lu, Linglong Dai, "Near-Field Channel
   Estimation in Mixed LoS/NLoS Environments for Extremely Large-Scale MIMO Systems",
   arXiv:2205.03615 (v1), https://arxiv.org/abs/2205.03615, DOI:
   https://doi.org/10.1109/TCOMM.2023.3260242. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2205_03615.Defs

/-!
# Channel Models and MIMO Rayleigh Distances (MIMO-RD & MIMO-ARD)

This module formalizes Sections II, III, and IV of Yu Lu and Linglong Dai (`arXiv:2205.03615v1`):
- Matrix pilot signal model aggregation $\mathbf{Y} = \mathbf{W}\mathbf{H}\mathbf{P} + \mathbf{N}$
  (Section II-A, Eqs. (1)-(2)).
- Unit-norm property and second-order spherical distance expansion of near-field array response
  vectors, and polar-domain MIMO factorization (Section II-B & II-C, Eqs. (3)-(11)).
- Non-degeneracy and parallel-array specialization of the proposed free-space LoS channel model
  (Section III, Eqs. (12)-(15)).
- Exact derivation of the MIMO Rayleigh distance $\mathrm{MIMO\text{-}RD} =
  \frac{2(D_1 + D_2)^2}{\lambda}$ and MIMO advanced Rayleigh distance $\mathrm{MIMO\text{-}ARD} =
  \frac{4 D_1 D_2}{\lambda}$ as closed-form maxima of the second-order phase discrepancies,
  together with the three-region distance partition (Section IV, Eqs. (16)-(26)).
-/

namespace Papers.arxiv_2205_03615

open scoped Matrix ComplexConjugate

public section

/-- **Section II-A, Eqs. (1)-(2)**: Collecting $M$ time slots of received pilot vectors
$\mathbf{y}_m = \mathbf{W}\mathbf{H}\mathbf{Q}\mathbf{s}_m + \mathbf{n}_m$ with
$\mathbf{p}_m = \mathbf{Q}\mathbf{s}_m$ yields the matrix observation model
$\mathbf{Y} = \mathbf{W}\mathbf{H}\mathbf{P} + \mathbf{N}$. -/
theorem pilotMatrix_eq {NrRF NtRF N₁ N₂ M : ℕ}
    (W : Matrix (Fin NrRF) (Fin N₂) ℂ) (H : Matrix (Fin N₂) (Fin N₁) ℂ)
    (Q : Matrix (Fin N₁) (Fin NtRF) ℂ) (s : Fin M → Fin NtRF → ℂ)
    (n : Fin M → Fin NrRF → ℂ) :
    Matrix.of (fun r m => (W *ᵥ (H *ᵥ (Q *ᵥ s m)) + n m) r) =
      W * H * Matrix.of (fun n₁ m => (Q *ᵥ s m) n₁) + Matrix.of (fun r m => n m r) := by
  ext r m
  simp only [Matrix.of_apply, Pi.add_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.mulVec,
    dotProduct]
  congr 1
  calc
    ∑ x : Fin N₂, W r x * ∑ x₁ : Fin N₁, H x x₁ * ∑ x₂ : Fin NtRF, Q x₁ x₂ * s m x₂
      = ∑ x : Fin N₂, ∑ x₁ : Fin N₁, W r x * (H x x₁ * ∑ x₂ : Fin NtRF, Q x₁ x₂ * s m x₂) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
    _ = ∑ x₁ : Fin N₁, ∑ x : Fin N₂, W r x * (H x x₁ * ∑ x₂ : Fin NtRF, Q x₁ x₂ * s m x₂) :=
        Finset.sum_comm
    _ = ∑ x₁ : Fin N₁, (∑ x : Fin N₂, W r x * H x x₁) * ∑ x₂ : Fin NtRF, Q x₁ x₂ * s m x₂ := by
        refine Finset.sum_congr rfl fun x₁ _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        ring

/-- **Section II-B, Eq. (4)**: Every near-field array response vector
$\mathbf{b}(\theta, r) \in \mathbb{C}^N$ has unit $\ell_2$-norm whenever $N \ge 1$. -/
theorem nearFieldArrayResponse_norm_sq {N : ℕ} (hN : 0 < N) (θ r d lam : ℝ) :
    ∑ n : Fin N, ‖nearFieldArrayResponse N θ r d lam n‖ ^ 2 = 1 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hterm : ∀ n : Fin N, ‖nearFieldArrayResponse N θ r d lam n‖ ^ 2 = 1 / (N : ℝ) := by
    intro n
    rw [nearFieldArrayResponse_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_exp_I_mul_ofReal, mul_one,
      abs_of_pos (div_pos one_pos (Real.sqrt_pos.mpr hN_pos)),
      div_pow, one_pow, Real.sq_sqrt hN_pos.le]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_one_div_cancel hN_pos.ne'

/-- **Section II-B, Eq. (5)**: Exact algebraic remainder for the second-order Taylor
approximation $r_l^{(n)} \approx r_l - \delta_n d \sin\theta_l +
\frac{\delta_n^2 d^2 \cos^2\theta_l}{2 r_l}$ of the scatterer-to-element distance. -/
theorem scattererDistance_sq_sub_secondOrder {N : ℕ} {r : ℝ} (hr : r ≠ 0) (θ d : ℝ) (n : Fin N) :
    (r ^ 2 + (elementOffset N n) ^ 2 * d ^ 2 - 2 * r * elementOffset N n * d * Real.sin θ) -
      (r - elementOffset N n * d * Real.sin θ +
        (elementOffset N n) ^ 2 * d ^ 2 * (Real.cos θ) ^ 2 / (2 * r)) ^ 2 =
      (elementOffset N n) ^ 3 * d ^ 3 * Real.sin θ * (Real.cos θ) ^ 2 / r -
        (elementOffset N n) ^ 4 * d ^ 4 * (Real.cos θ) ^ 4 / (4 * r ^ 2) := by
  have hsc : (Real.sin θ) ^ 2 = 1 - (Real.cos θ) ^ 2 := Real.sin_sq θ
  calc
    (r ^ 2 + (elementOffset N n) ^ 2 * d ^ 2 - 2 * r * elementOffset N n * d * Real.sin θ) -
        (r - elementOffset N n * d * Real.sin θ +
          (elementOffset N n) ^ 2 * d ^ 2 * (Real.cos θ) ^ 2 / (2 * r)) ^ 2
      = (elementOffset N n) ^ 2 * d ^ 2 * (1 - (Real.sin θ) ^ 2 - (Real.cos θ) ^ 2) +
          (elementOffset N n) ^ 3 * d ^ 3 * Real.sin θ * (Real.cos θ) ^ 2 / r -
          (elementOffset N n) ^ 4 * d ^ 4 * (Real.cos θ) ^ 4 / (4 * r ^ 2) := by
          field_simp
          ring
    _ = (elementOffset N n) ^ 3 * d ^ 3 * Real.sin θ * (Real.cos θ) ^ 2 / r -
          (elementOffset N n) ^ 4 * d ^ 4 * (Real.cos θ) ^ 4 / (4 * r ^ 2) := by
          rw [hsc]
          ring

/-- **Section II-C, Eqs. (8) & (11)**: When the NLoS path angles and distances lie on the
polar-domain sampling grids $(\theta_r^l, d_r^l) = (\theta_{r,\mathrm{grid}}(s_r(l)),
r_{r,\mathrm{grid}}(s_r(l)))$ and $(\theta_t^l, d_t^l) = (\theta_{t,\mathrm{grid}}(s_t(l)),
r_{t,\mathrm{grid}}(s_t(l)))$, the existing near-field XL-MIMO channel factors in the polar
domain as $\mathbf{H}_{\mathrm{n\text{-}f}} = \mathbf{D}_r \mathbf{H}^P_{\mathrm{n\text{-}f}}
\mathbf{D}_t^H$. -/
theorem nearFieldMIMOChannel_eq_polarMIMOChannel {N₁ N₂ S₁ S₂ L : ℕ}
    (g : Fin L → ℂ) (θrGrid rrGrid : Fin S₂ → ℝ) (θtGrid rtGrid : Fin S₁ → ℝ)
    (sr : Fin L → Fin S₂) (st : Fin L → Fin S₁) (d lam : ℝ) :
    nearFieldMIMOChannel N₁ N₂ L g (fun l => θrGrid (sr l)) (fun l => rrGrid (sr l))
      (fun l => θtGrid (st l)) (fun l => rtGrid (st l)) d lam =
      polarMIMOChannel (polarTransformMatrix N₂ S₂ θrGrid rrGrid d lam)
        (polarTransformMatrix N₁ S₁ θtGrid rtGrid d lam)
        (Matrix.of fun i₂ i₁ => ∑ l : Fin L, if sr l = i₂ ∧ st l = i₁ then g l else 0) := by
  ext n₂ n₁
  rw [nearFieldMIMOChannel_apply, polarMIMOChannel_def]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, polarTransformMatrix_apply,
    Matrix.of_apply]
  have hsum :
      ∑ k : Fin S₁,
        (∑ x : Fin S₂,
          nearFieldArrayResponse N₂ (θrGrid x) (rrGrid x) d lam n₂ *
            ∑ l : Fin L, if sr l = x ∧ st l = k then g l else 0) *
        star (nearFieldArrayResponse N₁ (θtGrid k) (rtGrid k) d lam n₁) =
      ∑ l : Fin L,
        g l * nearFieldArrayResponse N₂ (θrGrid (sr l)) (rrGrid (sr l)) d lam n₂ *
          star (nearFieldArrayResponse N₁ (θtGrid (st l)) (rtGrid (st l)) d lam n₁) := by
    calc
      ∑ k : Fin S₁,
          (∑ x : Fin S₂,
            nearFieldArrayResponse N₂ (θrGrid x) (rrGrid x) d lam n₂ *
              ∑ l : Fin L, if sr l = x ∧ st l = k then g l else 0) *
          star (nearFieldArrayResponse N₁ (θtGrid k) (rtGrid k) d lam n₁)
        = ∑ k : Fin S₁, ∑ x : Fin S₂, ∑ l : Fin L,
            (if sr l = x ∧ st l = k then
              g l * nearFieldArrayResponse N₂ (θrGrid x) (rrGrid x) d lam n₂ *
                star (nearFieldArrayResponse N₁ (θtGrid k) (rtGrid k) d lam n₁)
            else 0) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun l _ => ?_
          split_ifs <;> ring
      _ = ∑ k : Fin S₁, ∑ l : Fin L, ∑ x : Fin S₂,
            (if sr l = x ∧ st l = k then
              g l * nearFieldArrayResponse N₂ (θrGrid x) (rrGrid x) d lam n₂ *
                star (nearFieldArrayResponse N₁ (θtGrid k) (rtGrid k) d lam n₁)
            else 0) := by
          refine Finset.sum_congr rfl fun k _ => Finset.sum_comm
      _ = ∑ l : Fin L, ∑ k : Fin S₁, ∑ x : Fin S₂,
            (if sr l = x ∧ st l = k then
              g l * nearFieldArrayResponse N₂ (θrGrid x) (rrGrid x) d lam n₂ *
                star (nearFieldArrayResponse N₁ (θtGrid k) (rtGrid k) d lam n₁)
            else 0) := Finset.sum_comm
      _ = ∑ l : Fin L,
            g l * nearFieldArrayResponse N₂ (θrGrid (sr l)) (rrGrid (sr l)) d lam n₂ *
              star (nearFieldArrayResponse N₁ (θtGrid (st l)) (rtGrid (st l)) d lam n₁) := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.sum_eq_single (st l)]
          · rw [Finset.sum_eq_single (sr l)]
            · simp
            · intro x _ hx
              simp [hx.symm]
            · intro hmem
              exact False.elim (hmem (Finset.mem_univ _))
          · intro k _ hk
            refine Finset.sum_eq_zero fun x _ => ?_
            simp [hk.symm]
          · intro hmem
            exact False.elim (hmem (Finset.mem_univ _))
  exact hsum.symm

/-- **Section III-A & IV**: When $\varphi = 0$ (parallel transmitter and receiver arrays),
the general LoS squared distance `losDistanceSqGeom r θ 0 d₁ d₂` reduces identically to
$(r\cos\theta)^2 + (r\sin\theta + d_2 - d_1)^2$. -/
theorem losDistanceSqGeom_parallel (r θ d₁ d₂ : ℝ) :
    losDistanceSqGeom r θ 0 d₁ d₂ = (r * Real.cos θ) ^ 2 + (r * Real.sin θ + d₂ - d₁) ^ 2 := by
  rw [losDistanceSqGeom_def, Real.sin_zero, Real.cos_zero]
  ring

/-- Non-degeneracy / positivity of the free-space LoS path distance whenever $r > |d_1| + |d_2|$
(so transmitter and receiver elements cannot coincide). -/
theorem losDistanceSqGeom_pos {r d₁ d₂ : ℝ} (hr : |d₁| + |d₂| < r) (θ φ : ℝ) :
    0 < losDistanceSqGeom r θ φ d₁ d₂ := by
  have hd : 0 ≤ |d₁| + |d₂| := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hr_pos : 0 < r := lt_of_le_of_lt hd hr
  have hv_sq : (d₂ * Real.sin φ) ^ 2 + (d₂ * Real.cos φ - d₁) ^ 2 ≤ (|d₁| + |d₂|) ^ 2 := by
    have hφ : (Real.sin φ) ^ 2 + (Real.cos φ) ^ 2 = 1 := Real.sin_sq_add_cos_sq φ
    calc
      (d₂ * Real.sin φ) ^ 2 + (d₂ * Real.cos φ - d₁) ^ 2
        = d₁ ^ 2 + d₂ ^ 2 * ((Real.sin φ) ^ 2 + (Real.cos φ) ^ 2) - 2 * d₁ * d₂ * Real.cos φ := by
          ring
      _ = d₁ ^ 2 + d₂ ^ 2 - 2 * d₁ * d₂ * Real.cos φ := by rw [hφ, mul_one]
      _ ≤ |d₁| ^ 2 + |d₂| ^ 2 + 2 * |d₁| * |d₂| := by
          have hc : -(d₁ * d₂ * Real.cos φ) ≤ |d₁| * |d₂| := by
            calc
              -(d₁ * d₂ * Real.cos φ) ≤ |d₁ * d₂ * Real.cos φ| := neg_le_abs _
              _ = |d₁| * |d₂| * |Real.cos φ| := by simp [abs_mul]
              _ ≤ |d₁| * |d₂| * 1 := by gcongr; exact Real.abs_cos_le_one φ
              _ = |d₁| * |d₂| := mul_one _
          rw [sq_abs, sq_abs]
          linarith
      _ = (|d₁| + |d₂|) ^ 2 := by ring
  let b := Real.sqrt ((d₂ * Real.sin φ) ^ 2 + (d₂ * Real.cos φ - d₁) ^ 2)
  have hb_nonneg : 0 ≤ b := Real.sqrt_nonneg _
  have hb_le : b ≤ |d₁| + |d₂| := by
    rw [← Real.sqrt_sq hd]
    exact Real.sqrt_le_sqrt hv_sq
  have hb_lt : b < r := lt_of_le_of_lt hb_le hr
  have hprod :
      r * Real.cos θ * (d₂ * Real.sin φ) - r * Real.sin θ * (d₂ * Real.cos φ - d₁) ≤ r * b := by
    have hcs2 :
        (r * Real.cos θ * (d₂ * Real.sin φ) - r * Real.sin θ * (d₂ * Real.cos φ - d₁)) ^ 2 ≤
          r ^ 2 * b ^ 2 := by
      have hθ : (Real.cos θ) ^ 2 + (Real.sin θ) ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
      have hlag :
          ((r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2) *
            ((d₂ * Real.sin φ) ^ 2 + (d₂ * Real.cos φ - d₁) ^ 2) -
            (r * Real.cos θ * (d₂ * Real.sin φ) -
              r * Real.sin θ * (d₂ * Real.cos φ - d₁)) ^ 2 =
            (r * Real.cos θ * (d₂ * Real.cos φ - d₁) +
              r * Real.sin θ * (d₂ * Real.sin φ)) ^ 2 := by ring
      have hnonneg :
          0 ≤ (r * Real.cos θ * (d₂ * Real.cos φ - d₁) +
            r * Real.sin θ * (d₂ * Real.sin φ)) ^ 2 := sq_nonneg _
      have hru : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
        calc
          (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2
            = r ^ 2 * ((Real.cos θ) ^ 2 + (Real.sin θ) ^ 2) := by ring
          _ = r ^ 2 := by rw [hθ, mul_one]
      have hbv : (d₂ * Real.sin φ) ^ 2 + (d₂ * Real.cos φ - d₁) ^ 2 = b ^ 2 :=
        (Real.sq_sqrt (by positivity)).symm
      nlinarith
    nlinarith [mul_nonneg hr_pos.le hb_nonneg]
  rw [losDistanceSqGeom_def]
  have hθ : (Real.cos θ) ^ 2 + (Real.sin θ) ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hbv : (d₂ * Real.sin φ) ^ 2 + (d₂ * Real.cos φ - d₁) ^ 2 = b ^ 2 :=
    (Real.sq_sqrt (by positivity)).symm
  have hexp :
      (r * Real.cos θ - d₂ * Real.sin φ) ^ 2 + (r * Real.sin θ + d₂ * Real.cos φ - d₁) ^ 2 =
        r ^ 2 + b ^ 2 -
          2 * (r * Real.cos θ * (d₂ * Real.sin φ) - r * Real.sin θ * (d₂ * Real.cos φ - d₁)) := by
    calc
      (r * Real.cos θ - d₂ * Real.sin φ) ^ 2 + (r * Real.sin θ + d₂ * Real.cos φ - d₁) ^ 2
        = r ^ 2 * ((Real.cos θ) ^ 2 + (Real.sin θ) ^ 2) +
            ((d₂ * Real.sin φ) ^ 2 + (d₂ * Real.cos φ - d₁) ^ 2) -
            2 * (r * Real.cos θ * (d₂ * Real.sin φ) -
              r * Real.sin θ * (d₂ * Real.cos φ - d₁)) := by ring
      _ = r ^ 2 + b ^ 2 -
            2 * (r * Real.cos θ * (d₂ * Real.sin φ) -
              r * Real.sin θ * (d₂ * Real.cos φ - d₁)) := by rw [hθ, mul_one, hbv]
  rw [hexp]
  nlinarith

/-- **Section IV, Eq. (16)**: Exact factorization of the parallel-array LoS distance for
$r > 0$:
$$r_{n_2, n_1} = r\sqrt{1 + \frac{(d_2 - d_1)^2}{r^2} + \frac{2(d_2 - d_1)\sin\theta}{r}}.$$ -/
theorem parallelLosDistance_eq_mul_sqrt {r : ℝ} (hr : 0 < r) (θ d₁ d₂ : ℝ) :
    parallelLosDistance r θ d₁ d₂ =
      r * Real.sqrt (1 + (d₂ - d₁) ^ 2 / r ^ 2 + 2 * (d₂ - d₁) * Real.sin θ / r) := by
  have hθ : (Real.cos θ) ^ 2 + (Real.sin θ) ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hid :
      (r * Real.cos θ) ^ 2 + (r * Real.sin θ + d₂ - d₁) ^ 2 =
        r ^ 2 * (1 + (d₂ - d₁) ^ 2 / r ^ 2 + 2 * (d₂ - d₁) * Real.sin θ / r) := by
    calc
      (r * Real.cos θ) ^ 2 + (r * Real.sin θ + d₂ - d₁) ^ 2
        = r ^ 2 * ((Real.cos θ) ^ 2 + (Real.sin θ) ^ 2) + (d₂ - d₁) ^ 2 +
            2 * r * (d₂ - d₁) * Real.sin θ := by ring
      _ = r ^ 2 + (d₂ - d₁) ^ 2 + 2 * r * (d₂ - d₁) * Real.sin θ := by rw [hθ, mul_one]
      _ = r ^ 2 * (1 + (d₂ - d₁) ^ 2 / r ^ 2 + 2 * (d₂ - d₁) * Real.sin θ / r) := by
          field_simp [hr.ne']
  rw [parallelLosDistance_def, hid, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]

/-- **Section IV, Eq. (17)**: Exact algebraic remainder for the second-order Taylor
approximation $r_{n_2, n_1} \approx r + (d_2 - d_1)\sin\theta +
\frac{(d_2 - d_1)^2 \cos^2\theta}{2r}$. -/
theorem parallelLosDistance_secondOrder_remainder {r : ℝ} (hr : r ≠ 0) (θ d₁ d₂ : ℝ) :
    ((r * Real.cos θ) ^ 2 + (r * Real.sin θ + d₂ - d₁) ^ 2) -
      (r + (d₂ - d₁) * Real.sin θ + (d₂ - d₁) ^ 2 * (Real.cos θ) ^ 2 / (2 * r)) ^ 2 =
      -(d₂ - d₁) ^ 3 * Real.sin θ * (Real.cos θ) ^ 2 / r -
        (d₂ - d₁) ^ 4 * (Real.cos θ) ^ 4 / (4 * r ^ 2) := by
  have hsc : (Real.cos θ) ^ 2 = 1 - (Real.sin θ) ^ 2 := Real.cos_sq' θ
  field_simp [hr]
  rw [hsc]
  ring

/-- **Section IV-A, Eq. (21) (Upper Bound)**: Across all $\theta \in \mathbb{R}$,
$d_1 \in [-D_1/2, D_1/2]$, and $d_2 \in [-D_2/2, D_2/2]$, the far-field phase discrepancy
satisfies $\Delta_{\mathrm{far}} \le \frac{\pi (D_1 + D_2)^2}{4 r \lambda}$. -/
theorem mimoPhaseDiscrepancyFar_le {r lam D₁ D₂ θ d₁ d₂ : ℝ}
    (hr : 0 < r) (hlam : 0 < lam)
    (hd₁ : |d₁| ≤ D₁ / 2) (hd₂ : |d₂| ≤ D₂ / 2) :
    mimoPhaseDiscrepancyFar r lam θ d₁ d₂ ≤ Real.pi * (D₁ + D₂) ^ 2 / (4 * r * lam) := by
  rw [mimoPhaseDiscrepancyFar_def]
  have hD : 0 ≤ (D₁ + D₂) / 2 := by
    have h1 : 0 ≤ D₁ / 2 := le_trans (abs_nonneg d₁) hd₁
    have h2 : 0 ≤ D₂ / 2 := le_trans (abs_nonneg d₂) hd₂
    linarith
  have hdiff : |d₂ - d₁| ≤ (D₁ + D₂) / 2 := by
    calc
      |d₂ - d₁| ≤ |d₂| + |d₁| := abs_sub _ _
      _ ≤ D₂ / 2 + D₁ / 2 := add_le_add hd₂ hd₁
      _ = (D₁ + D₂) / 2 := by ring
  have hsq : (d₂ - d₁) ^ 2 ≤ ((D₁ + D₂) / 2) ^ 2 := by
    rw [← sq_abs (d₂ - d₁), ← sq_abs ((D₁ + D₂) / 2), abs_of_nonneg hD]
    exact sq_le_sq.mpr (by rw [abs_abs, abs_of_nonneg hD]; exact hdiff)
  have hcos : (Real.cos θ) ^ 2 ≤ 1 := Real.cos_sq_le_one θ
  have hnum :
      Real.pi * (d₂ - d₁) ^ 2 * (Real.cos θ) ^ 2 ≤ Real.pi * ((D₁ + D₂) / 2) ^ 2 * 1 := by
    have h1 : Real.pi * (d₂ - d₁) ^ 2 ≤ Real.pi * ((D₁ + D₂) / 2) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq Real.pi_pos.le
    exact mul_le_mul h1 hcos (sq_nonneg _) (mul_nonneg Real.pi_pos.le (sq_nonneg _))
  calc
    Real.pi * (d₂ - d₁) ^ 2 * (Real.cos θ) ^ 2 / (lam * r)
      ≤ Real.pi * ((D₁ + D₂) / 2) ^ 2 * 1 / (lam * r) :=
        div_le_div_of_nonneg_right hnum (mul_pos hlam hr).le
    _ = Real.pi * (D₁ + D₂) ^ 2 / (4 * r * lam) := by ring

/-- **Section IV-A, Eq. (21) (Attainment of Maximum)**: The upper bound
$\frac{\pi (D_1 + D_2)^2}{4 r \lambda}$ is attained at $\theta = 0$, $d_1 = D_1/2$,
$d_2 = -D_2/2$ (and symmetrically at $d_1 = -D_1/2$, $d_2 = D_2/2$). -/
theorem mimoPhaseDiscrepancyFar_max_attained (r lam D₁ D₂ : ℝ) :
    mimoPhaseDiscrepancyFar r lam 0 (D₁ / 2) (-D₂ / 2) =
      Real.pi * (D₁ + D₂) ^ 2 / (4 * r * lam) := by
  rw [mimoPhaseDiscrepancyFar_def, Real.cos_zero]
  ring

/-- **Section IV-A, Eq. (22) (MIMO-RD Threshold)**: The maximum far-field phase discrepancy
exceeds $\pi / 8$ if and only if $r < \mathrm{MIMO\text{-}RD} = \frac{2(D_1 + D_2)^2}{\lambda}$. -/
theorem mimoRD_threshold_iff {r lam D₁ D₂ : ℝ} (hr : 0 < r) (hlam : 0 < lam) :
    Real.pi / 8 < Real.pi * (D₁ + D₂) ^ 2 / (4 * r * lam) ↔ r < mimoRD D₁ D₂ lam := by
  rw [mimoRD_def]
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 8) (by positivity), lt_div_iff₀ hlam]
  constructor
  · intro h
    nlinarith
  · intro h
    nlinarith

/-- **Section IV-B, Eqs. (23)-(24)**: Subtracting the existing near-field second-order
distance approximation (sum of two MISO near-field expansions) from the exact MIMO
second-order distance approximation leaves $-\frac{d_1 d_2 \cos^2\theta}{r}$. -/
theorem twoMisoNearFieldPhase_sub_secondOrder {r : ℝ} (hr : r ≠ 0) (θ d₁ d₂ : ℝ) :
    (r + (d₂ - d₁) * Real.sin θ + (d₂ - d₁) ^ 2 * (Real.cos θ) ^ 2 / (2 * r)) -
      (r - d₁ * Real.sin θ + (Real.cos θ) ^ 2 * d₁ ^ 2 / (2 * r) +
        d₂ * Real.sin θ + (Real.cos θ) ^ 2 * d₂ ^ 2 / (2 * r)) =
      -((Real.cos θ) ^ 2 * d₁ * d₂ / r) := by
  field_simp
  ring

/-- **Section IV-B, Eq. (25) (Upper Bound)**: Across all $\theta \in \mathbb{R}$,
$d_1 \in [-D_1/2, D_1/2]$, and $d_2 \in [-D_2/2, D_2/2]$, the near-field phase discrepancy
between the proposed model and the two-MISO near-field model satisfies
$\Delta_{\mathrm{near}} \le \frac{\pi D_1 D_2}{2 r \lambda}$. -/
theorem mimoPhaseDiscrepancyNear_le {r lam D₁ D₂ θ d₁ d₂ : ℝ}
    (hr : 0 < r) (hlam : 0 < lam)
    (hd₁ : |d₁| ≤ D₁ / 2) (hd₂ : |d₂| ≤ D₂ / 2) :
    mimoPhaseDiscrepancyNear r lam θ d₁ d₂ ≤ Real.pi * D₁ * D₂ / (2 * r * lam) := by
  rw [mimoPhaseDiscrepancyNear_def]
  have hD₁ : 0 ≤ D₁ / 2 := le_trans (abs_nonneg d₁) hd₁
  have hprod : |d₁| * |d₂| ≤ (D₁ / 2) * (D₂ / 2) :=
    mul_le_mul hd₁ hd₂ (abs_nonneg d₂) hD₁
  have habs : |(Real.cos θ) ^ 2 * d₁ * d₂ / r| ≤ (D₁ / 2) * (D₂ / 2) / r := by
    rw [abs_div, abs_of_pos hr, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _)]
    have h1 : (Real.cos θ) ^ 2 * |d₁| * |d₂| ≤ 1 * ((D₁ / 2) * (D₂ / 2)) := by
      calc
        (Real.cos θ) ^ 2 * |d₁| * |d₂| = (Real.cos θ) ^ 2 * (|d₁| * |d₂|) := by ring
        _ ≤ 1 * ((D₁ / 2) * (D₂ / 2)) :=
            mul_le_mul (Real.cos_sq_le_one θ) hprod (by positivity) zero_le_one
    exact div_le_div_of_nonneg_right (by linarith) hr.le
  calc
    2 * Real.pi / lam * |(Real.cos θ) ^ 2 * d₁ * d₂ / r|
      ≤ 2 * Real.pi / lam * ((D₁ / 2) * (D₂ / 2) / r) :=
        mul_le_mul_of_nonneg_left habs (by positivity)
    _ = Real.pi * D₁ * D₂ / (2 * r * lam) := by ring

/-- **Section IV-B, Eq. (25) (Attainment of Maximum)**: For $D_1, D_2 \ge 0$ and $r > 0$,
the upper bound $\frac{\pi D_1 D_2}{2 r \lambda}$ is attained at $\theta = 0$, $d_1 = D_1/2$,
$d_2 = D_2/2$. -/
theorem mimoPhaseDiscrepancyNear_max_attained {r lam D₁ D₂ : ℝ}
    (hr : 0 < r) (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂) :
    mimoPhaseDiscrepancyNear r lam 0 (D₁ / 2) (D₂ / 2) =
      Real.pi * D₁ * D₂ / (2 * r * lam) := by
  rw [mimoPhaseDiscrepancyNear_def, Real.cos_zero,
    abs_of_nonneg (by positivity : 0 ≤ 1 ^ 2 * (D₁ / 2) * (D₂ / 2) / r)]
  ring

/-- **Section IV-B, Eq. (26) (MIMO-ARD Threshold)**: The maximum near-field phase discrepancy
exceeds $\pi / 8$ if and only if $r < \mathrm{MIMO\text{-}ARD} = \frac{4 D_1 D_2}{\lambda}$. -/
theorem mimoARD_threshold_iff {r lam D₁ D₂ : ℝ} (hr : 0 < r) (hlam : 0 < lam) :
    Real.pi / 8 < Real.pi * D₁ * D₂ / (2 * r * lam) ↔ r < mimoARD D₁ D₂ lam := by
  rw [mimoARD_def]
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 8) (by positivity), lt_div_iff₀ hlam]
  constructor
  · intro h
    nlinarith
  · intro h
    nlinarith

/-- **Section IV & Fig. 4 (Distance Hierarchy)**: For every $\lambda > 0$ and apertures
$D_1, D_2 \in \mathbb{R}$, $\mathrm{MIMO\text{-}ARD} \le \mathrm{MIMO\text{-}RD}$ with
$\mathrm{MIMO\text{-}RD} - \mathrm{MIMO\text{-}ARD} = \frac{2(D_1^2 + D_2^2)}{\lambda}$, so
$\mathrm{MIMO\text{-}ARD} < \mathrm{MIMO\text{-}RD}$ whenever $(D_1, D_2) \ne (0, 0)$. -/
theorem mimoRD_sub_mimoARD (D₁ D₂ lam : ℝ) :
    mimoRD D₁ D₂ lam - mimoARD D₁ D₂ lam = 2 * (D₁ ^ 2 + D₂ ^ 2) / lam := by
  rw [mimoRD_def, mimoARD_def]
  ring

theorem mimoARD_le_mimoRD {lam : ℝ} (hlam : 0 < lam) (D₁ D₂ : ℝ) :
    mimoARD D₁ D₂ lam ≤ mimoRD D₁ D₂ lam := by
  have hdiff : 0 ≤ mimoRD D₁ D₂ lam - mimoARD D₁ D₂ lam := by
    rw [mimoRD_sub_mimoARD]
    positivity
  linarith

/-- **Section IV & Fig. 4 (Three Propagation Regimes)**: Every positive distance $r > 0$
falls into one of three regimes separated by $\mathrm{MIMO\text{-}ARD}$ and
$\mathrm{MIMO\text{-}RD}$, characterized by whether the worst-case phase discrepancies
$\Delta_{\mathrm{near}}^{\max}$ and $\Delta_{\mathrm{far}}^{\max}$ exceed $\pi / 8$. -/
theorem three_region_partition {r lam D₁ D₂ : ℝ} (hr : 0 < r) (hlam : 0 < lam) :
    (r < mimoARD D₁ D₂ lam ∧
        Real.pi / 8 < Real.pi * D₁ * D₂ / (2 * r * lam) ∧
        Real.pi / 8 < Real.pi * (D₁ + D₂) ^ 2 / (4 * r * lam)) ∨
      (mimoARD D₁ D₂ lam ≤ r ∧ r < mimoRD D₁ D₂ lam ∧
        Real.pi * D₁ * D₂ / (2 * r * lam) ≤ Real.pi / 8 ∧
        Real.pi / 8 < Real.pi * (D₁ + D₂) ^ 2 / (4 * r * lam)) ∨
      (mimoRD D₁ D₂ lam ≤ r ∧
        Real.pi * D₁ * D₂ / (2 * r * lam) ≤ Real.pi / 8 ∧
        Real.pi * (D₁ + D₂) ^ 2 / (4 * r * lam) ≤ Real.pi / 8) := by
  by_cases h1 : r < mimoARD D₁ D₂ lam
  · left
    have h2 : r < mimoRD D₁ D₂ lam := lt_of_lt_of_le h1 (mimoARD_le_mimoRD hlam D₁ D₂)
    exact ⟨h1, (mimoARD_threshold_iff hr hlam).mpr h1, (mimoRD_threshold_iff hr hlam).mpr h2⟩
  · push Not at h1
    by_cases h2 : r < mimoRD D₁ D₂ lam
    · right; left
      have hnear : ¬ Real.pi / 8 < Real.pi * D₁ * D₂ / (2 * r * lam) := by
        rw [mimoARD_threshold_iff hr hlam]; linarith
      exact ⟨h1, h2, not_lt.mp hnear, (mimoRD_threshold_iff hr hlam).mpr h2⟩
    · right; right
      push Not at h2
      have hnear : ¬ Real.pi / 8 < Real.pi * D₁ * D₂ / (2 * r * lam) := by
        rw [mimoARD_threshold_iff hr hlam]; linarith
      have hfar : ¬ Real.pi / 8 < Real.pi * (D₁ + D₂) ^ 2 / (4 * r * lam) := by
        rw [mimoRD_threshold_iff hr hlam]; linarith
      exact ⟨h2, not_lt.mp hnear, not_lt.mp hfar⟩

/-- **Section VI (Simulation Parameters)**: For $N_1 = 256$, $N_2 = 128$, $\lambda = 0.006$,
and half-wavelength apertures $D_1 = N_1 \lambda / 2$, $D_2 = N_2 \lambda / 2$, the exact
values are $\mathrm{MIMO\text{-}RD} = 442.368\,\mathrm{m}$ and
$\mathrm{MIMO\text{-}ARD} = 196.608\,\mathrm{m}$. -/
theorem section6_rayleigh_values :
    mimoRD (256 * (0.006 / 2)) (128 * (0.006 / 2)) 0.006 = 442.368 ∧
      mimoARD (256 * (0.006 / 2)) (128 * (0.006 / 2)) 0.006 = 196.608 := by
  rw [mimoRD_def, mimoARD_def]
  norm_num

end

end Papers.arxiv_2205_03615
