module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lokendra Chouhan, Prabhat Kumar Upadhyay,
   Prabhat Kumar Sharma, Anas M. Salhab, "On Anomalous Diffusion of Devices in Molecular
   Communication Network", arXiv:2203.14808 (v1), https://arxiv.org/abs/2203.14808. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2203_14808.ChannelModel
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Averaged First Hitting Time Density

Formalizes the mobile-transceiver averaged first hitting time density (FHTD) from Section II
of *On Anomalous Diffusion of Devices in Molecular Communication Network*
(`arXiv:2203.14808v1`):
- Effective relative diffusion coefficients $D_{t,r} = D_{tx} + D_{rx}$ and
  $D_{m,r} = D_m + D_{rx}$, and scaled variance parameters $a = D_{m,r} t_h^\alpha$ and
  $b = k D_{t,r} T_s^\alpha$.
- Averaged FHTD integral $\overline{f_{T_h}(t_h; k)}$ (Eq. (3)).
- Exact closed-form evaluation via `TauCeti.Real.erf`, concrete counterexample showing the
  discrepancy in verbatim Eq. (4), non-negativity, and recovery of the static FHTD (Eq. (1))
  in the zero-mobility limit $(D_{tx}, D_{rx}) \to (0, 0)$ with $D_{tx} + D_{rx} > 0$.

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2203_14808.relDiffCoeffTR`: relative TX-RX diffusion coefficient $D_{t,r}$.
- `Papers.arxiv_2203_14808.relDiffCoeffMR`: relative molecule-RX diffusion coefficient $D_{m,r}$.
- `Papers.arxiv_2203_14808.scaledMolVar`: scaled molecular variance $a = D_{m,r} t_h^\alpha$.
- `Papers.arxiv_2203_14808.scaledDeviceVar`: scaled device variance $b = k D_{t,r} T_s^\alpha$.
- `Papers.arxiv_2203_14808.avgFHTDIntegral`: integral definition (Eq. (3)) of
  $\overline{f_{T_h}(t_h; k)}$.
- `Papers.arxiv_2203_14808.avgFHTDClosedForm`: exact closed-form evaluation of
  $\overline{f_{T_h}(t_h; k)}$.
- `Papers.arxiv_2203_14808.printedAvgFHTDEq18A`: verbatim formula printed in Eq. (4).
- `Papers.arxiv_2203_14808.avgFHTDIntegral_eq_closedForm`: exact identity equating
  `avgFHTDIntegral` and `avgFHTDClosedForm`.
- `Papers.arxiv_2203_14808.printedAvgFHTDEq18A_ne_avgFHTDIntegral`: explicit witness showing
  `printedAvgFHTDEq18A` differs from `avgFHTDIntegral`.
- `Papers.arxiv_2203_14808.tendsto_avgFHTDClosedForm_static`: static limit recovering Eq. (1).

## Source correspondence

- Section II (`relDiffCoeffTR`, `relDiffCoeffMR`, `scaledMolVar`, `scaledDeviceVar`).
- Section II, Eq. (3) (`avgFHTDIntegral`).
- Section II, Eq. (4) (`avgFHTDClosedForm`, `printedAvgFHTDEq18A`, `avgFHTDIntegral_eq_closedForm`,
  `printedAvgFHTDEq18A_ne_avgFHTDIntegral`, `tendsto_avgFHTDClosedForm_static`).

## Formalization notes

- In Section II, Eq. (4), the first term is printed with $a b \exp(-r_0^2 / (2b))$ in place of
  $\sqrt{ab} \exp(-r_0^2 / (4b))$, and the second term is printed with $r_0 / t_h$ in place of
  $(r_0 a) / t_h$. See `printedAvgFHTDEq18A_ne_avgFHTDIntegral` and `avgFHTDIntegral_eq_closedForm`.
-/

namespace Papers.arxiv_2203_14808

open MeasureTheory Real Set Filter Topology

public section

/-! ### Effective diffusion coefficients and scaled variances -/

/-- Effective relative diffusion coefficient $D_{t,r} = D_{tx} + D_{rx}$ capturing the relative
diffusivity between mobile transmitter and receiver. -/
@[expose] def relDiffCoeffTR (D_tx D_rx : ℝ) : ℝ :=
  D_tx + D_rx

/-- Definitional unfolding of `relDiffCoeffTR`. -/
lemma relDiffCoeffTR_def (D_tx D_rx : ℝ) :
    relDiffCoeffTR D_tx D_rx = D_tx + D_rx := rfl

/-- Effective relative diffusion coefficient $D_{m,r} = D_m + D_{rx}$ between information
molecules and mobile receiver. -/
@[expose] def relDiffCoeffMR (D_m D_rx : ℝ) : ℝ :=
  D_m + D_rx

/-- Definitional unfolding of `relDiffCoeffMR`. -/
lemma relDiffCoeffMR_def (D_m D_rx : ℝ) :
    relDiffCoeffMR D_m D_rx = D_m + D_rx := rfl

/-- Scaled molecular displacement variance parameter $a = D_{m,r} t_h^\alpha$. -/
@[expose] noncomputable def scaledMolVar (D_mr α t_h : ℝ) : ℝ :=
  D_mr * t_h ^ α

/-- Definitional unfolding of `scaledMolVar`. -/
lemma scaledMolVar_def (D_mr α t_h : ℝ) :
    scaledMolVar D_mr α t_h = D_mr * t_h ^ α := rfl

/-- `scaledMolVar` is strictly positive when $D_{m,r} > 0$ and $t_h > 0$. -/
lemma scaledMolVar_pos {D_mr α t_h : ℝ} (hD : 0 < D_mr) (ht : 0 < t_h) :
    0 < scaledMolVar D_mr α t_h := by
  rw [scaledMolVar_def]
  exact mul_pos hD (Real.rpow_pos_of_pos ht α)

/-- `scaledMolVar` is non-negative when $D_{m,r} \ge 0$ and $t_h \ge 0$. -/
lemma scaledMolVar_nonneg {D_mr α t_h : ℝ} (hD : 0 ≤ D_mr) (ht : 0 ≤ t_h) :
    0 ≤ scaledMolVar D_mr α t_h := by
  rw [scaledMolVar_def]
  exact mul_nonneg hD (Real.rpow_nonneg ht α)

/-- Scaled inter-device displacement variance parameter $b = k D_{t,r} T_s^\alpha$. -/
@[expose] noncomputable def scaledDeviceVar (D_tr T_s α : ℝ) (k : ℕ) : ℝ :=
  (k : ℝ) * D_tr * T_s ^ α

/-- Definitional unfolding of `scaledDeviceVar`. -/
lemma scaledDeviceVar_def (D_tr T_s α : ℝ) (k : ℕ) :
    scaledDeviceVar D_tr T_s α k = (k : ℝ) * D_tr * T_s ^ α := rfl

/-- `scaledDeviceVar` is strictly positive when $D_{t,r} > 0$, $T_s > 0$, and $k \ge 1$. -/
lemma scaledDeviceVar_pos {D_tr T_s α : ℝ} {k : ℕ}
    (hD : 0 < D_tr) (hTs : 0 < T_s) (hk : 1 ≤ k) :
    0 < scaledDeviceVar D_tr T_s α k := by
  rw [scaledDeviceVar_def]
  have hk' : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hk)
  exact mul_pos (mul_pos hk' hD) (Real.rpow_pos_of_pos hTs α)

/-- `scaledDeviceVar` is non-negative when $D_{t,r} \ge 0$ and $T_s \ge 0$. -/
lemma scaledDeviceVar_nonneg {D_tr T_s α : ℝ} (k : ℕ) (hD : 0 ≤ D_tr) (hTs : 0 ≤ T_s) :
    0 ≤ scaledDeviceVar D_tr T_s α k := by
  rw [scaledDeviceVar_def]
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg k) hD) (Real.rpow_nonneg hTs α)

/-! ### Averaged FHTD integral (Eq. (3)) and closed-form expression -/

/-- Averaged first hitting time density $\overline{f_{T_h}(t_h; k)}$ (Eq. (3)) obtained
by averaging the static FHTD `staticFHTD D_mr α r_k t_h` against the folded-normal inter-device
distance density `distancePDF r₀ (√(2 k T_s^α D_{t,r})) r_k` over $r_k \in (0, \infty)$. -/
@[expose] noncomputable def avgFHTDIntegral (D_mr D_tr T_s α r₀ t_h : ℝ) (k : ℕ) : ℝ :=
  ∫ r_k in Ioi (0 : ℝ),
    staticFHTD D_mr α r_k t_h *
      distancePDF r₀ (Real.sqrt (2 * (k : ℝ) * T_s ^ α * D_tr)) r_k

/-- Definitional unfolding of `avgFHTDIntegral`. -/
lemma avgFHTDIntegral_def (D_mr D_tr T_s α r₀ t_h : ℝ) (k : ℕ) :
    avgFHTDIntegral D_mr D_tr T_s α r₀ t_h k =
      ∫ r_k in Ioi (0 : ℝ),
        staticFHTD D_mr α r_k t_h *
          distancePDF r₀ (Real.sqrt (2 * (k : ℝ) * T_s ^ α * D_tr)) r_k := rfl

/-- Exact closed-form evaluation of the averaged first hitting time density
$\overline{f_{T_h}(t_h; k)}$, where $a = D_{m,r} t_h^\alpha$ and $b = k D_{t,r} T_s^\alpha$. -/
@[expose] noncomputable def avgFHTDClosedForm (D_mr D_tr T_s α r₀ t_h : ℝ) (k : ℕ) : ℝ :=
  let a := scaledMolVar D_mr α t_h
  let b := scaledDeviceVar D_tr T_s α k
  Real.sqrt (a * b) * Real.exp (-r₀ ^ 2 / (4 * b)) / (t_h * Real.pi * (a + b)) +
    r₀ * a / t_h * Real.sqrt (1 / (4 * Real.pi * (a + b) ^ 3)) *
      Real.exp (-r₀ ^ 2 / (4 * (a + b))) *
      TauCeti.Real.erf (r₀ / 2 * Real.sqrt (a / (b * (a + b))))

/-- Definitional unfolding of `avgFHTDClosedForm`. -/
lemma avgFHTDClosedForm_def (D_mr D_tr T_s α r₀ t_h : ℝ) (k : ℕ) :
    avgFHTDClosedForm D_mr D_tr T_s α r₀ t_h k =
      let a := scaledMolVar D_mr α t_h
      let b := scaledDeviceVar D_tr T_s α k
      Real.sqrt (a * b) * Real.exp (-r₀ ^ 2 / (4 * b)) / (t_h * Real.pi * (a + b)) +
        r₀ * a / t_h * Real.sqrt (1 / (4 * Real.pi * (a + b) ^ 3)) *
          Real.exp (-r₀ ^ 2 / (4 * (a + b))) *
          TauCeti.Real.erf (r₀ / 2 * Real.sqrt (a / (b * (a + b)))) := rfl

/-- Verbatim formula printed in Section II, Eq. (4). -/
@[expose] noncomputable def printedAvgFHTDEq18A (D_mr D_tr T_s α r₀ t_h : ℝ) (k : ℕ) : ℝ :=
  let a := scaledMolVar D_mr α t_h
  let b := scaledDeviceVar D_tr T_s α k
  a * b * Real.exp (-r₀ ^ 2 / (2 * b)) / (t_h * Real.pi * (a + b)) +
    r₀ / t_h * Real.sqrt (1 / (4 * Real.pi * (a + b) ^ 3)) *
      Real.exp (-r₀ ^ 2 / (4 * (a + b))) *
      TauCeti.Real.erf (r₀ / 2 * Real.sqrt (a / (b * (a + b))))

/-- Definitional unfolding of `printedAvgFHTDEq18A`. -/
lemma printedAvgFHTDEq18A_def (D_mr D_tr T_s α r₀ t_h : ℝ) (k : ℕ) :
    printedAvgFHTDEq18A D_mr D_tr T_s α r₀ t_h k =
      let a := scaledMolVar D_mr α t_h
      let b := scaledDeviceVar D_tr T_s α k
      a * b * Real.exp (-r₀ ^ 2 / (2 * b)) / (t_h * Real.pi * (a + b)) +
        r₀ / t_h * Real.sqrt (1 / (4 * Real.pi * (a + b) ^ 3)) *
          Real.exp (-r₀ ^ 2 / (4 * (a + b))) *
          TauCeti.Real.erf (r₀ / 2 * Real.sqrt (a / (b * (a + b)))) := rfl

/-! ### Gaussian-moment integrals on `(0, ∞)` -/

lemma hasDerivAt_neg_half_inv_mul_exp {μ : ℝ} (hμ : 0 < μ) (x : ℝ) :
    HasDerivAt (fun u : ℝ ↦ -(1 / (2 * μ)) * Real.exp (-μ * u ^ 2))
      (x * Real.exp (-μ * x ^ 2)) x := by
  have h1 : HasDerivAt (fun u : ℝ ↦ -μ * u ^ 2) (-μ * (2 * x)) x := by
    simpa using (hasDerivAt_pow 2 x).const_mul (-μ)
  have h2 := ((Real.hasDerivAt_exp (-μ * x ^ 2)).comp x h1).const_mul (-(1 / (2 * μ)))
  have hfn : (fun y : ℝ ↦ -(1 / (2 * μ)) * (Real.exp ∘ fun u : ℝ ↦ -μ * u ^ 2) y) =
      (fun u : ℝ ↦ -(1 / (2 * μ)) * Real.exp (-μ * u ^ 2)) := rfl
  rw [hfn] at h2
  convert h2 using 1
  field_simp [hμ.ne']

lemma tendsto_neg_half_inv_mul_exp_atTop {μ : ℝ} (hμ : 0 < μ) :
    Tendsto (fun u : ℝ ↦ -(1 / (2 * μ)) * Real.exp (-μ * u ^ 2)) atTop (nhds 0) := by
  have hpow : Tendsto (fun u : ℝ ↦ u ^ 2) atTop atTop :=
    tendsto_pow_atTop (by norm_num : 2 ≠ 0)
  have hmul : Tendsto (fun u : ℝ ↦ -μ * u ^ 2) atTop atBot :=
    hpow.const_mul_atTop_of_neg (neg_lt_zero.mpr hμ)
  have hexp : Tendsto (fun u : ℝ ↦ Real.exp (-μ * u ^ 2)) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp hmul
  have h0 : -(1 / (2 * μ)) * (0 : ℝ) = 0 := mul_zero _
  rw [← h0]
  exact hexp.const_mul (-(1 / (2 * μ)))

lemma integrableOn_Ioi_mul_exp_neg_sq_of_nonneg {μ c : ℝ} (hμ : 0 < μ) (hc : 0 ≤ c) :
    IntegrableOn (fun x : ℝ ↦ x * Real.exp (-μ * x ^ 2)) (Ioi c) := by
  have hcont : ContinuousWithinAt (fun u : ℝ ↦ -(1 / (2 * μ)) * Real.exp (-μ * u ^ 2)) (Ici c) c :=
    by fun_prop
  refine MeasureTheory.integrableOn_Ioi_deriv_of_nonneg
    hcont (fun x _ ↦ hasDerivAt_neg_half_inv_mul_exp hμ x) ?_
    (tendsto_neg_half_inv_mul_exp_atTop hμ)
  intro x hx
  exact mul_nonneg (hc.trans (mem_Ioi.mp hx).le) (Real.exp_nonneg _)

lemma integral_Ioi_mul_exp_neg_sq_of_nonneg {μ c : ℝ} (hμ : 0 < μ) (hc : 0 ≤ c) :
    ∫ x in Ioi c, x * Real.exp (-μ * x ^ 2) = 1 / (2 * μ) * Real.exp (-μ * c ^ 2) := by
  have hcont : ContinuousWithinAt (fun u : ℝ ↦ -(1 / (2 * μ)) * Real.exp (-μ * u ^ 2)) (Ici c) c :=
    by fun_prop
  have h := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg
    hcont (fun x _ ↦ hasDerivAt_neg_half_inv_mul_exp hμ x)
    (fun x hx ↦ mul_nonneg (hc.trans (mem_Ioi.mp hx).le) (Real.exp_nonneg _))
    (tendsto_neg_half_inv_mul_exp_atTop hμ)
  rw [h]
  ring

lemma integrableOn_Ioi_mul_exp_neg_sq {μ : ℝ} (hμ : 0 < μ) (c : ℝ) :
    IntegrableOn (fun x : ℝ ↦ x * Real.exp (-μ * x ^ 2)) (Ioi c) := by
  rcases le_total 0 c with hc | hc
  · exact integrableOn_Ioi_mul_exp_neg_sq_of_nonneg hμ hc
  · rw [← Set.Ioc_union_Ioi_eq_Ioi hc]
    refine IntegrableOn.union ?_ (integrableOn_Ioi_mul_exp_neg_sq_of_nonneg hμ le_rfl)
    exact (by fun_prop : Continuous fun x : ℝ ↦ x * Real.exp (-μ * x ^ 2)).integrableOn_Ioc

lemma integral_Ioi_mul_exp_neg_sq {μ : ℝ} (hμ : 0 < μ) (c : ℝ) :
    ∫ x in Ioi c, x * Real.exp (-μ * x ^ 2) = 1 / (2 * μ) * Real.exp (-μ * c ^ 2) := by
  rcases le_total 0 c with hc | hc
  · exact integral_Ioi_mul_exp_neg_sq_of_nonneg hμ hc
  · have hcont : Continuous (fun x : ℝ ↦ x * Real.exp (-μ * x ^ 2)) := by fun_prop
    have hint1 : IntegrableOn (fun x : ℝ ↦ x * Real.exp (-μ * x ^ 2)) (Ioc c 0) :=
      hcont.integrableOn_Ioc
    have hint2 : IntegrableOn (fun x : ℝ ↦ x * Real.exp (-μ * x ^ 2)) (Ioi 0) :=
      integrableOn_Ioi_mul_exp_neg_sq_of_nonneg hμ le_rfl
    rw [← Set.Ioc_union_Ioi_eq_Ioi hc,
      MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hint1 hint2,
      ← intervalIntegral.integral_of_le hc,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ ↦ hasDerivAt_neg_half_inv_mul_exp hμ x) (hcont.intervalIntegrable c 0),
      integral_Ioi_mul_exp_neg_sq_of_nonneg hμ le_rfl]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      Real.exp_zero, mul_one]
    ring

lemma integral_Ioi_exp_neg_sq (z : ℝ) :
    ∫ t in Ioi z, Real.exp (-t ^ 2) = Real.sqrt Real.pi / 2 * TauCeti.Real.erfc z := by
  have hint_all : Integrable (fun t : ℝ ↦ Real.exp (-t ^ 2)) := by
    simpa using integrable_exp_neg_mul_sq zero_lt_one
  have h0 : ∫ t in Ioi (0 : ℝ), Real.exp (-t ^ 2) = Real.sqrt Real.pi / 2 := by
    simpa using integral_gaussian_Ioi (1 : ℝ)
  have herf : ∫ t in (0 : ℝ)..z, Real.exp (-t ^ 2) =
      Real.sqrt Real.pi / 2 * TauCeti.Real.erf z := by
    rw [TauCeti.Real.erf_def z]
    have hpi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
    field_simp [hpi]
  have hsplit : (∫ t in Ioi (0 : ℝ), Real.exp (-t ^ 2)) -
      (∫ t in (0 : ℝ)..z, Real.exp (-t ^ 2)) = ∫ t in Ioi z, Real.exp (-t ^ 2) := by
    rcases le_total 0 z with hz | hz
    · rw [intervalIntegral.integral_of_le hz, ← Set.Ioc_union_Ioi_eq_Ioi hz,
        MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
          hint_all.integrableOn hint_all.integrableOn]
      ring
    · rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hz, sub_neg_eq_add,
        add_comm, ← MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
          hint_all.integrableOn hint_all.integrableOn, Set.Ioc_union_Ioi_eq_Ioi hz]
  rw [← hsplit, h0, herf, TauCeti.Real.erfc_def z]
  ring

lemma integral_Ioi_exp_neg_mul_sq_Ioi {μ : ℝ} (hμ : 0 < μ) (c : ℝ) :
    ∫ u in Ioi c, Real.exp (-μ * u ^ 2) =
      1 / 2 * Real.sqrt (Real.pi / μ) * TauCeti.Real.erfc (Real.sqrt μ * c) := by
  have hs : 0 < Real.sqrt μ := Real.sqrt_pos.mpr hμ
  let φ : ℝ → ℝ := fun t ↦ t / Real.sqrt μ
  have hφ_deriv : ∀ t ∈ Ioi (Real.sqrt μ * c),
      HasDerivWithinAt φ ((Real.sqrt μ)⁻¹) (Ioi (Real.sqrt μ * c)) t := by
    intro t _
    simpa [φ, div_eq_mul_inv] using
      ((hasDerivAt_id t).mul_const (Real.sqrt μ)⁻¹).hasDerivWithinAt
  have hφ_inj : InjOn φ (Ioi (Real.sqrt μ * c)) := by
    intro x _ y _ hxy
    dsimp only [φ] at hxy
    rw [div_eq_div_iff hs.ne' hs.ne'] at hxy
    exact mul_right_cancel₀ hs.ne' hxy
  have hφ_image : φ '' Ioi (Real.sqrt μ * c) = Ioi c := by
    ext u
    simp only [φ, mem_image, mem_Ioi]
    constructor
    · rintro ⟨t, ht, rfl⟩
      rw [lt_div_iff₀ hs]
      linarith
    · intro hu
      refine ⟨Real.sqrt μ * u, mul_lt_mul_of_pos_left hu hs, ?_⟩
      exact mul_div_cancel_left₀ u hs.ne'
  have hsubst := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioi hφ_deriv hφ_inj (fun u ↦ Real.exp (-μ * u ^ 2))
  rw [hφ_image] at hsubst
  rw [hsubst]
  have heq : EqOn
      (fun t : ℝ ↦ |(Real.sqrt μ)⁻¹| • Real.exp (-μ * φ t ^ 2))
      (fun t : ℝ ↦ (Real.sqrt μ)⁻¹ * Real.exp (-t ^ 2)) (Ioi (Real.sqrt μ * c)) := by
    intro t _
    dsimp only [φ]
    rw [smul_eq_mul, abs_of_pos (inv_pos.mpr hs)]
    congr 2
    rw [div_pow, Real.sq_sqrt hμ.le]
    field_simp [hμ.ne']
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi heq,
    MeasureTheory.integral_const_mul, integral_Ioi_exp_neg_sq,
    Real.sqrt_div Real.pi_pos.le μ]
  ring

lemma integrableOn_Ioi_mul_exp_neg_sq_sub {μ : ℝ} (hμ : 0 < μ) (v : ℝ) :
    IntegrableOn (fun x : ℝ ↦ x * Real.exp (-μ * x ^ 2 - 2 * v * x)) (Ioi 0) := by
  let c : ℝ := v / μ
  have hrewrite : (fun x : ℝ ↦ x * Real.exp (-μ * x ^ 2 - 2 * v * x)) =
      (fun x : ℝ ↦ Real.exp (v ^ 2 / μ) *
        ((x + c) * Real.exp (-μ * (x + c) ^ 2) - c * Real.exp (-μ * (x + c) ^ 2))) := by
    ext x
    calc x * Real.exp (-μ * x ^ 2 - 2 * v * x)
        = x * (Real.exp (v ^ 2 / μ) * Real.exp (-μ * (x + v / μ) ^ 2)) := by
            rw [← Real.exp_add]
            congr 2
            field_simp [hμ.ne']
            ring
      _ = Real.exp (v ^ 2 / μ) *
            ((x + c) * Real.exp (-μ * (x + c) ^ 2) - c * Real.exp (-μ * (x + c) ^ 2)) := by
            dsimp only [c]
            ring
  rw [hrewrite]
  have hpre : (MeasurableEquiv.addRight c) ⁻¹' Ioi c = Ioi 0 := by
    ext x; simp
  have hmp : MeasurePreserving (MeasurableEquiv.addRight c) (volume : Measure ℝ) volume :=
    ⟨(MeasurableEquiv.addRight c).measurable,
      MeasureTheory.map_add_right_eq_self (volume : Measure ℝ) c⟩
  have h1 : IntegrableOn (fun x : ℝ ↦ (x + c) * Real.exp (-μ * (x + c) ^ 2)) (Ioi 0) := by
    have h1' := (hmp.integrableOn_comp_preimage
      (MeasurableEquiv.addRight c).measurableEmbedding).mpr
      (integrableOn_Ioi_mul_exp_neg_sq hμ c)
    rw [hpre] at h1'
    exact h1'
  have h2 : IntegrableOn (fun x : ℝ ↦ Real.exp (-μ * (x + c) ^ 2)) (Ioi 0) := by
    have h2' := (hmp.integrableOn_comp_preimage
      (MeasurableEquiv.addRight c).measurableEmbedding).mpr
      ((integrable_exp_neg_mul_sq hμ).integrableOn (s := Ioi c))
    rw [hpre] at h2'
    exact h2'
  exact (h1.sub (h2.const_mul c)).const_mul _

lemma integral_Ioi_mul_exp_neg_sq_sub {μ : ℝ} (hμ : 0 < μ) (v : ℝ) :
    ∫ x in Ioi (0 : ℝ), x * Real.exp (-μ * x ^ 2 - 2 * v * x) =
      1 / (2 * μ) - v / (2 * μ) * Real.sqrt (Real.pi / μ) *
        Real.exp (v ^ 2 / μ) * TauCeti.Real.erfc (v / Real.sqrt μ) := by
  let c : ℝ := v / μ
  have hrewrite : (fun x : ℝ ↦ x * Real.exp (-μ * x ^ 2 - 2 * v * x)) =
      (fun x : ℝ ↦ Real.exp (v ^ 2 / μ) *
        ((x + c) * Real.exp (-μ * (x + c) ^ 2) - c * Real.exp (-μ * (x + c) ^ 2))) := by
    ext x
    calc x * Real.exp (-μ * x ^ 2 - 2 * v * x)
        = x * (Real.exp (v ^ 2 / μ) * Real.exp (-μ * (x + v / μ) ^ 2)) := by
            rw [← Real.exp_add]
            congr 2
            field_simp [hμ.ne']
            ring
      _ = Real.exp (v ^ 2 / μ) *
            ((x + c) * Real.exp (-μ * (x + c) ^ 2) - c * Real.exp (-μ * (x + c) ^ 2)) := by
            dsimp only [c]
            ring
  rw [hrewrite, MeasureTheory.integral_const_mul]
  let φ : ℝ → ℝ := fun x ↦ x + c
  have hφ_deriv : ∀ x ∈ Ioi (0 : ℝ), HasDerivWithinAt φ 1 (Ioi 0) x := by
    intro x _
    simpa [φ] using ((hasDerivAt_id x).add_const c).hasDerivWithinAt
  have hφ_inj : InjOn φ (Ioi 0) := fun _ _ _ _ h ↦ add_right_cancel h
  have hφ_image : φ '' Ioi 0 = Ioi c := by
    ext u
    simp only [φ, mem_image, mem_Ioi]
    constructor
    · rintro ⟨x, hx, rfl⟩; linarith
    · intro hu; exact ⟨u - c, sub_pos.mpr hu, sub_add_cancel u c⟩
  have hshift := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioi hφ_deriv hφ_inj
    (fun u : ℝ ↦ u * Real.exp (-μ * u ^ 2) - c * Real.exp (-μ * u ^ 2))
  simp only [abs_one, one_smul, φ] at hshift
  rw [hφ_image] at hshift
  rw [← hshift, MeasureTheory.integral_sub
      (integrableOn_Ioi_mul_exp_neg_sq hμ c)
      ((integrable_exp_neg_mul_sq hμ).integrableOn.const_mul c),
    MeasureTheory.integral_const_mul,
    integral_Ioi_mul_exp_neg_sq hμ c,
    integral_Ioi_exp_neg_mul_sq_Ioi hμ c]
  have hc_sq : -μ * c ^ 2 = -(v ^ 2 / μ) := by
    dsimp only [c]
    field_simp [hμ.ne']
  have hc_arg : Real.sqrt μ * c = v / Real.sqrt μ := by
    dsimp only [c]
    have hs : Real.sqrt μ ≠ 0 := (Real.sqrt_pos.mpr hμ).ne'
    calc Real.sqrt μ * (v / μ) = Real.sqrt μ * (v / (Real.sqrt μ * Real.sqrt μ)) := by
          rw [Real.mul_self_sqrt hμ.le]
      _ = v / Real.sqrt μ := by field_simp [hs]
  rw [hc_sq, hc_arg]
  calc Real.exp (v ^ 2 / μ) *
        (1 / (2 * μ) * Real.exp (-(v ^ 2 / μ)) -
          c * (1 / 2 * Real.sqrt (Real.pi / μ) * TauCeti.Real.erfc (v / Real.sqrt μ)))
      = 1 / (2 * μ) * (Real.exp (v ^ 2 / μ) * Real.exp (-(v ^ 2 / μ))) -
          c / 2 * Real.sqrt (Real.pi / μ) * Real.exp (v ^ 2 / μ) *
            TauCeti.Real.erfc (v / Real.sqrt μ) := by ring
    _ = 1 / (2 * μ) - v / (2 * μ) * Real.sqrt (Real.pi / μ) *
          Real.exp (v ^ 2 / μ) * TauCeti.Real.erfc (v / Real.sqrt μ) := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
        dsimp only [c]
        ring

lemma integral_Ioi_mul_exp_neg_sq_sub_add_neg {μ : ℝ} (hμ : 0 < μ) (v : ℝ) :
    (∫ x in Ioi (0 : ℝ), x * Real.exp (-μ * x ^ 2 - 2 * v * x)) +
      (∫ x in Ioi (0 : ℝ), x * Real.exp (-μ * x ^ 2 - 2 * (-v) * x)) =
      1 / μ + v / μ * Real.sqrt (Real.pi / μ) *
        Real.exp (v ^ 2 / μ) * TauCeti.Real.erf (v / Real.sqrt μ) := by
  rw [integral_Ioi_mul_exp_neg_sq_sub hμ v, integral_Ioi_mul_exp_neg_sq_sub hμ (-v)]
  have hneg_sq : (-v) ^ 2 / μ = v ^ 2 / μ := by ring
  have hneg_div : -v / Real.sqrt μ = -(v / Real.sqrt μ) := neg_div _ _
  rw [hneg_sq, hneg_div, TauCeti.Real.erfc_neg, TauCeti.Real.erfc_def]
  ring

/-! ### Exact evaluation of the averaged FHTD (Eq. (3)) -/

/-- Exact closed-form evaluation of `avgFHTDIntegral` (Eq. (3)) for positive parameters
$D_{m,r} > 0$, $D_{t,r} > 0$, $T_s > 0$, $t_h > 0$, $k \ge 1$, and $r_0 \in \mathbb{R}$. -/
theorem avgFHTDIntegral_eq_closedForm {D_mr D_tr T_s α r₀ t_h : ℝ} {k : ℕ}
    (hDmr : 0 < D_mr) (hDtr : 0 < D_tr) (hTs : 0 < T_s) (ht_h : 0 < t_h)
    (hk : 1 ≤ k) :
    avgFHTDIntegral D_mr D_tr T_s α r₀ t_h k =
      avgFHTDClosedForm D_mr D_tr T_s α r₀ t_h k := by
  let a : ℝ := scaledMolVar D_mr α t_h
  let b : ℝ := scaledDeviceVar D_tr T_s α k
  have ha : 0 < a := scaledMolVar_pos hDmr ht_h
  have hb : 0 < b := scaledDeviceVar_pos hDtr hTs hk
  have hab : 0 < a + b := add_pos ha hb
  let σ_k : ℝ := Real.sqrt (2 * (k : ℝ) * T_s ^ α * D_tr)
  have hσ_sq : σ_k ^ 2 = 2 * b := by
    dsimp only [σ_k, b, scaledDeviceVar]
    rw [Real.sq_sqrt (by positivity)]
    ring
  have ht_rpow : D_mr * t_h ^ (α + 2) = a * t_h ^ 2 := by
    dsimp only [a, scaledMolVar]
    rw [Real.rpow_add ht_h, Real.rpow_two]
    ring
  have hsqrt_prod : Real.sqrt (4 * Real.pi * D_mr * t_h ^ (α + 2)) *
      Real.sqrt (2 * Real.pi * σ_k ^ 2) = 4 * Real.pi * t_h * Real.sqrt (a * b) := by
    have h1 : 4 * Real.pi * D_mr * t_h ^ (α + 2) = (2 * t_h * Real.sqrt (Real.pi * a)) ^ 2 := by
      rw [mul_assoc (4 * Real.pi), ht_rpow, mul_pow, mul_pow,
        Real.sq_sqrt (mul_nonneg Real.pi_pos.le ha.le)]
      ring
    have h2 : 2 * Real.pi * σ_k ^ 2 = (2 * Real.sqrt (Real.pi * b)) ^ 2 := by
      rw [hσ_sq, mul_pow, Real.sq_sqrt (mul_nonneg Real.pi_pos.le hb.le)]
      ring
    rw [h1, h2, Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity),
      Real.sqrt_mul Real.pi_pos.le a, Real.sqrt_mul Real.pi_pos.le b,
      Real.sqrt_mul ha.le b]
    have hpi_sq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
      Real.mul_self_sqrt Real.pi_pos.le
    calc 2 * t_h * (Real.sqrt Real.pi * Real.sqrt a) * (2 * (Real.sqrt Real.pi * Real.sqrt b))
        = 4 * (Real.sqrt Real.pi * Real.sqrt Real.pi) * t_h * (Real.sqrt a * Real.sqrt b) := by ring
      _ = 4 * Real.pi * t_h * (Real.sqrt a * Real.sqrt b) := by rw [hpi_sq]
  let μ : ℝ := (a + b) / (4 * a * b)
  let v : ℝ := r₀ / (4 * b)
  have hμ : 0 < μ := by dsimp only [μ]; positivity
  let C : ℝ := Real.exp (-r₀ ^ 2 / (4 * b)) / (4 * Real.pi * t_h * Real.sqrt (a * b))
  have hintegrand : ∀ r_k : ℝ,
      staticFHTD D_mr α r_k t_h * distancePDF r₀ σ_k r_k =
        C * (r_k * Real.exp (-μ * r_k ^ 2 - 2 * v * r_k) +
          r_k * Real.exp (-μ * r_k ^ 2 - 2 * (-v) * r_k)) := by
    intro r_k
    have hIcc : Finset.Icc (1 : ℕ) 2 = {1, 2} := by decide
    have hpref : (r_k / Real.sqrt (4 * Real.pi * D_mr * t_h ^ (α + 2))) *
        (1 / Real.sqrt (2 * Real.pi * σ_k ^ 2) * Real.exp (-r₀ ^ 2 / (2 * σ_k ^ 2))) =
        C * r_k := by
      dsimp only [C]
      have hdiv_r0 : -r₀ ^ 2 / (2 * σ_k ^ 2) = -r₀ ^ 2 / (4 * b) := by
        rw [hσ_sq]; ring
      rw [hdiv_r0, ← hsqrt_prod]
      ring
    have hexp1 : Real.exp (-r_k ^ 2 / (4 * D_mr * t_h ^ α)) *
        Real.exp (-r_k ^ 2 / (2 * σ_k ^ 2) + (-1 : ℝ) ^ (1 : ℕ) * (r₀ * r_k / σ_k ^ 2)) =
        Real.exp (-μ * r_k ^ 2 - 2 * v * r_k) := by
      rw [← Real.exp_add]
      congr 1
      have ha_eq : D_mr * t_h ^ α = a := rfl
      rw [mul_assoc 4 D_mr, ha_eq, hσ_sq]
      dsimp only [μ, v]
      field_simp [ha.ne', hb.ne']
      ring
    have hexp2 : Real.exp (-r_k ^ 2 / (4 * D_mr * t_h ^ α)) *
        Real.exp (-r_k ^ 2 / (2 * σ_k ^ 2) + (-1 : ℝ) ^ (2 : ℕ) * (r₀ * r_k / σ_k ^ 2)) =
        Real.exp (-μ * r_k ^ 2 - 2 * (-v) * r_k) := by
      rw [← Real.exp_add]
      congr 1
      have ha_eq : D_mr * t_h ^ α = a := rfl
      rw [mul_assoc 4 D_mr, ha_eq, hσ_sq]
      dsimp only [μ, v]
      field_simp [ha.ne', hb.ne']
      ring
    rw [staticFHTD_def, distancePDF_def, hIcc, Finset.sum_pair (by decide)]
    have hfactor :
        r_k / Real.sqrt (4 * Real.pi * D_mr * t_h ^ (α + 2)) *
          Real.exp (-r_k ^ 2 / (4 * D_mr * t_h ^ α)) *
          (1 / Real.sqrt (2 * Real.pi * σ_k ^ 2) * Real.exp (-r₀ ^ 2 / (2 * σ_k ^ 2)) *
            (Real.exp (-r_k ^ 2 / (2 * σ_k ^ 2) + (-1 : ℝ) ^ (1 : ℕ) * (r₀ * r_k / σ_k ^ 2)) +
              Real.exp (-r_k ^ 2 / (2 * σ_k ^ 2) + (-1 : ℝ) ^ (2 : ℕ) * (r₀ * r_k / σ_k ^ 2)))) =
        (r_k / Real.sqrt (4 * Real.pi * D_mr * t_h ^ (α + 2)) *
            (1 / Real.sqrt (2 * Real.pi * σ_k ^ 2) * Real.exp (-r₀ ^ 2 / (2 * σ_k ^ 2)))) *
          (Real.exp (-r_k ^ 2 / (4 * D_mr * t_h ^ α)) *
              Real.exp (-r_k ^ 2 / (2 * σ_k ^ 2) + (-1 : ℝ) ^ (1 : ℕ) * (r₀ * r_k / σ_k ^ 2)) +
            Real.exp (-r_k ^ 2 / (4 * D_mr * t_h ^ α)) *
              Real.exp (-r_k ^ 2 / (2 * σ_k ^ 2) + (-1 : ℝ) ^ (2 : ℕ) * (r₀ * r_k / σ_k ^ 2))) := by
      ring
    rw [hfactor, hpref, hexp1, hexp2]
    ring
  rw [avgFHTDIntegral_def]
  have hfun : (fun r_k : ℝ ↦ staticFHTD D_mr α r_k t_h * distancePDF r₀ σ_k r_k) =
      (fun r_k : ℝ ↦ C * (r_k * Real.exp (-μ * r_k ^ 2 - 2 * v * r_k) +
        r_k * Real.exp (-μ * r_k ^ 2 - 2 * (-v) * r_k))) :=
    funext hintegrand
  change ∫ r_k in Ioi (0 : ℝ), staticFHTD D_mr α r_k t_h * distancePDF r₀ σ_k r_k = _
  rw [hfun, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_add
      (integrableOn_Ioi_mul_exp_neg_sq_sub hμ v)
      (integrableOn_Ioi_mul_exp_neg_sq_sub hμ (-v)),
    integral_Ioi_mul_exp_neg_sq_sub_add_neg hμ v]
  rw [avgFHTDClosedForm_def]
  dsimp only [C, μ, v]
  have hsqrt_ab : Real.sqrt (a * b) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos ha hb)).ne'
  have hterm1 : Real.exp (-r₀ ^ 2 / (4 * b)) / (4 * Real.pi * t_h * Real.sqrt (a * b)) *
      (1 / ((a + b) / (4 * a * b))) =
      Real.sqrt (a * b) * Real.exp (-r₀ ^ 2 / (4 * b)) / (t_h * Real.pi * (a + b)) := by
    have hsq : Real.sqrt (a * b) * Real.sqrt (a * b) = a * b :=
      Real.mul_self_sqrt (mul_nonneg ha.le hb.le)
    calc Real.exp (-r₀ ^ 2 / (4 * b)) / (4 * Real.pi * t_h * Real.sqrt (a * b)) *
          (1 / ((a + b) / (4 * a * b)))
        = Real.exp (-r₀ ^ 2 / (4 * b)) / (4 * Real.pi * t_h * Real.sqrt (a * b)) *
            (4 * (Real.sqrt (a * b) * Real.sqrt (a * b)) / (a + b)) := by
          rw [hsq]
          field_simp [ha.ne', hb.ne', hab.ne']
      _ = Real.sqrt (a * b) * Real.exp (-r₀ ^ 2 / (4 * b)) / (t_h * Real.pi * (a + b)) := by
          field_simp [hsqrt_ab, ht_h.ne', Real.pi_pos.ne', hab.ne', ha.ne', hb.ne']
  have hexp_comb : Real.exp (-r₀ ^ 2 / (4 * b)) *
      Real.exp ((r₀ / (4 * b)) ^ 2 / ((a + b) / (4 * a * b))) =
      Real.exp (-r₀ ^ 2 / (4 * (a + b))) := by
    rw [← Real.exp_add]
    congr 1
    field_simp [hb.ne', hab.ne']
    ring
  have herf_arg : (r₀ / (4 * b)) / Real.sqrt ((a + b) / (4 * a * b)) =
      r₀ / 2 * Real.sqrt (a / (b * (a + b))) := by
    have harg : (a + b) / (4 * a * b) = (1 / (4 * b ^ 2)) / (a / (b * (a + b))) := by
      field_simp [ha.ne', hb.ne', hab.ne']
    rw [harg, Real.sqrt_div (by positivity), Real.sqrt_div one_pos.le,
      Real.sqrt_one, show (4 : ℝ) * b ^ 2 = (2 * b) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
    have hsq_pos : 0 < Real.sqrt (a / (b * (a + b))) := Real.sqrt_pos.mpr (by positivity)
    field_simp [hb.ne', hsq_pos.ne']
    norm_num
  have hcoeff2 : 1 / (4 * Real.pi * t_h * Real.sqrt (a * b)) *
      ((r₀ / (4 * b)) / ((a + b) / (4 * a * b)) *
        Real.sqrt (Real.pi / ((a + b) / (4 * a * b)))) =
      r₀ * a / t_h * Real.sqrt (1 / (4 * Real.pi * (a + b) ^ 3)) := by
    have hpi_div : Real.pi / ((a + b) / (4 * a * b)) =
        (2 * Real.sqrt (a * b) * Real.sqrt Real.pi) ^ 2 / (a + b) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg ha.le hb.le),
        Real.sq_sqrt Real.pi_pos.le]
      field_simp [hab.ne']
      ring
    have hcubed : 4 * Real.pi * (a + b) ^ 3 =
        (2 * Real.sqrt Real.pi * (a + b) * Real.sqrt (a + b)) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le, Real.sq_sqrt hab.le]
      ring
    rw [hpi_div, Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity),
      hcubed, Real.sqrt_div one_pos.le, Real.sqrt_one, Real.sqrt_sq (by positivity)]
    have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hab_sqrt_ne : Real.sqrt (a + b) ≠ 0 := (Real.sqrt_pos.mpr hab).ne'
    field_simp [hsqrt_ab, ht_h.ne', hb.ne', hab.ne', hpi_ne, hab_sqrt_ne]
    rw [Real.sq_sqrt Real.pi_pos.le]
    ring
  calc Real.exp (-r₀ ^ 2 / (4 * b)) / (4 * Real.pi * t_h * Real.sqrt (a * b)) *
        (1 / ((a + b) / (4 * a * b)) +
          (r₀ / (4 * b)) / ((a + b) / (4 * a * b)) *
            Real.sqrt (Real.pi / ((a + b) / (4 * a * b))) *
            Real.exp ((r₀ / (4 * b)) ^ 2 / ((a + b) / (4 * a * b))) *
            TauCeti.Real.erf ((r₀ / (4 * b)) / Real.sqrt ((a + b) / (4 * a * b))))
      = Real.exp (-r₀ ^ 2 / (4 * b)) / (4 * Real.pi * t_h * Real.sqrt (a * b)) *
          (1 / ((a + b) / (4 * a * b))) +
        (1 / (4 * Real.pi * t_h * Real.sqrt (a * b)) *
          ((r₀ / (4 * b)) / ((a + b) / (4 * a * b)) *
            Real.sqrt (Real.pi / ((a + b) / (4 * a * b))))) *
        (Real.exp (-r₀ ^ 2 / (4 * b)) *
          Real.exp ((r₀ / (4 * b)) ^ 2 / ((a + b) / (4 * a * b)))) *
        TauCeti.Real.erf ((r₀ / (4 * b)) / Real.sqrt ((a + b) / (4 * a * b))) := by ring
    _ = Real.sqrt (a * b) * Real.exp (-r₀ ^ 2 / (4 * b)) / (t_h * Real.pi * (a + b)) +
          r₀ * a / t_h * Real.sqrt (1 / (4 * Real.pi * (a + b) ^ 3)) *
            Real.exp (-r₀ ^ 2 / (4 * (a + b))) *
            TauCeti.Real.erf (r₀ / 2 * Real.sqrt (a / (b * (a + b)))) := by
        rw [hterm1, hcoeff2, hexp_comb, herf_arg]

/-! ### Counterexample for verbatim Eq. (4), non-negativity, and static limit -/

/-- Concrete witness demonstrating that the formula printed verbatim in Eq. (4)
(`printedAvgFHTDEq18A`) does not equal the true averaged FHTD integral `avgFHTDIntegral`:
at $(D_{m,r}, D_{t,r}, T_s, \alpha, r_0, t_h, k) = (4, 1, 1, 1, 0, 1, 1)$,
`printedAvgFHTDEq18A` evaluates to $4 / (5\pi)$ whereas `avgFHTDIntegral` equals $2 / (5\pi)$. -/
theorem printedAvgFHTDEq18A_ne_avgFHTDIntegral :
    printedAvgFHTDEq18A 4 1 1 1 0 1 1 ≠ avgFHTDIntegral 4 1 1 1 0 1 1 := by
  rw [avgFHTDIntegral_eq_closedForm (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) le_rfl]
  rw [printedAvgFHTDEq18A_def, avgFHTDClosedForm_def]
  simp only [scaledMolVar, scaledDeviceVar, Nat.cast_one, Real.rpow_one]
  norm_num
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsqrt4]
  intro h
  exact absurd h (by norm_num)

/-- The exact closed-form averaged FHTD is non-negative for all $D_{m,r} \ge 0$, $D_{t,r} \ge 0$,
$T_s \ge 0$, $t_h > 0$, and $r_0 \ge 0$. -/
theorem avgFHTDClosedForm_nonneg {D_mr D_tr T_s α r₀ t_h : ℝ} {k : ℕ}
    (hDmr : 0 ≤ D_mr) (hDtr : 0 ≤ D_tr) (hTs : 0 ≤ T_s) (ht_h : 0 < t_h) (hr₀ : 0 ≤ r₀) :
    0 ≤ avgFHTDClosedForm D_mr D_tr T_s α r₀ t_h k := by
  rw [avgFHTDClosedForm_def]
  dsimp only
  have ha : 0 ≤ scaledMolVar D_mr α t_h := scaledMolVar_nonneg hDmr ht_h.le
  have hb : 0 ≤ scaledDeviceVar D_tr T_s α k := scaledDeviceVar_nonneg k hDtr hTs
  have herf : 0 ≤ TauCeti.Real.erf
      (r₀ / 2 * Real.sqrt (scaledMolVar D_mr α t_h /
        (scaledDeviceVar D_tr T_s α k *
          (scaledMolVar D_mr α t_h + scaledDeviceVar D_tr T_s α k)))) :=
    TauCeti.Real.erf_nonneg (by positivity)
  positivity

/-- In the static transceiver limit $(D_{tx}, D_{rx}) \to (0, 0)$ with $D_{tx} + D_{rx} > 0$,
the closed-form averaged FHTD converges to the static first hitting time density
`staticFHTD D_m α r₀ t_h` (Eq. (1)). -/
theorem tendsto_avgFHTDClosedForm_static {D_m α r₀ t_h T_s : ℝ} {k : ℕ}
    (hDm : 0 < D_m) (hr₀ : 0 < r₀) (ht_h : 0 < t_h) (hTs : 0 < T_s) (hk : 1 ≤ k) :
    Tendsto
      (fun p : ℝ × ℝ ↦
        avgFHTDClosedForm (relDiffCoeffMR D_m p.2) (relDiffCoeffTR p.1 p.2) T_s α r₀ t_h k)
      (nhdsWithin (0, 0) {p : ℝ × ℝ | 0 < p.1 + p.2})
      (nhds (staticFHTD D_m α r₀ t_h)) := by
  let F : Filter (ℝ × ℝ) := nhdsWithin (0, 0) {p : ℝ × ℝ | 0 < p.1 + p.2}
  let a₀ : ℝ := scaledMolVar D_m α t_h
  have ha₀ : 0 < a₀ := scaledMolVar_pos hDm ht_h
  let c₀ : ℝ := (k : ℝ) * T_s ^ α
  have hk' : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hk)
  have hc₀ : 0 < c₀ := by dsimp only [c₀]; positivity
  let aFn : ℝ × ℝ → ℝ := fun p ↦ scaledMolVar (relDiffCoeffMR D_m p.2) α t_h
  let bFn : ℝ × ℝ → ℝ := fun p ↦ scaledDeviceVar (relDiffCoeffTR p.1 p.2) T_s α k
  have ha_tendsto : Tendsto aFn F (nhds a₀) := by
    have hcont : Continuous aFn := by
      dsimp only [aFn, scaledMolVar, relDiffCoeffMR]
      fun_prop
    have h0 : aFn (0, 0) = a₀ := by simp [aFn, a₀, scaledMolVar, relDiffCoeffMR]
    rw [← h0]
    exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hb_eq : bFn = fun p : ℝ × ℝ ↦ c₀ * (p.1 + p.2) := by
    ext p
    dsimp only [bFn, c₀, scaledDeviceVar, relDiffCoeffTR]
    ring
  have hb_tendsto : Tendsto bFn F (nhds 0) := by
    rw [hb_eq]
    have hcont : Continuous (fun p : ℝ × ℝ ↦ c₀ * (p.1 + p.2)) := by fun_prop
    have hlim : Tendsto (fun p : ℝ × ℝ ↦ c₀ * (p.1 + p.2)) F (nhds (c₀ * ((0 : ℝ) + 0))) :=
      hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa using hlim
  have hb_pos : Tendsto bFn F (nhdsWithin 0 (Ioi 0)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hb_tendsto, ?_⟩
    exact eventually_mem_nhdsWithin.mono fun p hp ↦ by
      rw [hb_eq]
      exact mul_pos hc₀ hp
  have hab_tendsto : Tendsto (fun p ↦ aFn p + bFn p) F (nhds a₀) := by
    have hlim : Tendsto (fun p ↦ aFn p + bFn p) F (nhds (a₀ + 0)) :=
      ha_tendsto.add hb_tendsto
    rwa [add_zero] at hlim
  have hterm1 : Tendsto (fun p : ℝ × ℝ ↦
      Real.sqrt (aFn p * bFn p) * Real.exp (-r₀ ^ 2 / (4 * bFn p)) /
        (t_h * Real.pi * (aFn p + bFn p)))
      F (nhds 0) := by
    have hnum1 : Tendsto (fun p : ℝ × ℝ ↦ Real.sqrt (aFn p * bFn p)) F (nhds 0) := by
      have hlim : Tendsto (fun p : ℝ × ℝ ↦ Real.sqrt (aFn p * bFn p))
          F (nhds (Real.sqrt (a₀ * 0))) :=
        (ha_tendsto.mul hb_tendsto).sqrt
      simpa using hlim
    have hnum2 : Tendsto (fun p : ℝ × ℝ ↦ Real.exp (-r₀ ^ 2 / (4 * bFn p))) F (nhds 0) := by
      have h4b : Tendsto (fun p : ℝ × ℝ ↦ 4 * bFn p) F (nhdsWithin 0 (Ioi 0)) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · have hlim : Tendsto (fun p : ℝ × ℝ ↦ 4 * bFn p) F (nhds (4 * 0)) :=
            hb_tendsto.const_mul 4
          rwa [mul_zero] at hlim
        · exact eventually_mem_nhdsWithin.mono fun p hp ↦ by
            rw [hb_eq]
            exact mul_pos (by norm_num) (mul_pos hc₀ hp)
      have hinv : Tendsto (fun p : ℝ × ℝ ↦ (4 * bFn p)⁻¹) F atTop :=
        tendsto_inv_nhdsGT_zero.comp h4b
      have harg : Tendsto (fun p : ℝ × ℝ ↦ -r₀ ^ 2 / (4 * bFn p)) F atBot := by
        have hrew : (fun p : ℝ × ℝ ↦ -r₀ ^ 2 / (4 * bFn p)) =
            (fun p : ℝ × ℝ ↦ -(r₀ ^ 2) * (4 * bFn p)⁻¹) := by
          ext p; ring
        rw [hrew]
        exact hinv.const_mul_atTop_of_neg (neg_lt_zero.mpr (sq_pos_of_pos hr₀))
      exact Real.tendsto_exp_atBot.comp harg
    have hden : Tendsto (fun p : ℝ × ℝ ↦ t_h * Real.pi * (aFn p + bFn p))
        F (nhds (t_h * Real.pi * a₀)) :=
      hab_tendsto.const_mul (t_h * Real.pi)
    have hden_ne : t_h * Real.pi * a₀ ≠ 0 := by positivity
    have hlim : Tendsto (fun p : ℝ × ℝ ↦
        Real.sqrt (aFn p * bFn p) * Real.exp (-r₀ ^ 2 / (4 * bFn p)) /
          (t_h * Real.pi * (aFn p + bFn p)))
        F (nhds (0 * 0 / (t_h * Real.pi * a₀))) :=
      (hnum1.mul hnum2).div hden hden_ne
    simpa using hlim
  have herf : Tendsto (fun p : ℝ × ℝ ↦
      TauCeti.Real.erf (r₀ / 2 * Real.sqrt (aFn p / (bFn p * (aFn p + bFn p)))))
      F (nhds 1) := by
    have hbinv : Tendsto (fun p : ℝ × ℝ ↦ (bFn p)⁻¹) F atTop :=
      tendsto_inv_nhdsGT_zero.comp hb_pos
    have hratio : Tendsto (fun p : ℝ × ℝ ↦ aFn p / (aFn p + bFn p)) F (nhds 1) := by
      have hlim : Tendsto (fun p : ℝ × ℝ ↦ aFn p / (aFn p + bFn p)) F (nhds (a₀ / a₀)) :=
        ha_tendsto.div hab_tendsto ha₀.ne'
      rwa [div_self ha₀.ne'] at hlim
    have hprod : Tendsto (fun p : ℝ × ℝ ↦ (bFn p)⁻¹ * (aFn p / (aFn p + bFn p))) F atTop :=
      Filter.Tendsto.atTop_mul_pos zero_lt_one hbinv hratio
    have hrew : (fun p : ℝ × ℝ ↦ aFn p / (bFn p * (aFn p + bFn p))) =
        (fun p : ℝ × ℝ ↦ (bFn p)⁻¹ * (aFn p / (aFn p + bFn p))) := by
      ext p
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]
      ring
    have harg_sq : Tendsto (fun p : ℝ × ℝ ↦ aFn p / (bFn p * (aFn p + bFn p))) F atTop := by
      rwa [hrew]
    have harg_sqrt : Tendsto (fun p : ℝ × ℝ ↦ Real.sqrt (aFn p / (bFn p * (aFn p + bFn p))))
        F atTop :=
      Real.tendsto_sqrt_atTop.comp harg_sq
    have harg : Tendsto (fun p : ℝ × ℝ ↦ r₀ / 2 * Real.sqrt (aFn p / (bFn p * (aFn p + bFn p))))
        F atTop :=
      harg_sqrt.const_mul_atTop (half_pos hr₀)
    exact TauCeti.Real.tendsto_erf_atTop.comp harg
  have hterm2 : Tendsto (fun p : ℝ × ℝ ↦
      r₀ * aFn p / t_h * Real.sqrt (1 / (4 * Real.pi * (aFn p + bFn p) ^ 3)) *
        Real.exp (-r₀ ^ 2 / (4 * (aFn p + bFn p))) *
        TauCeti.Real.erf (r₀ / 2 * Real.sqrt (aFn p / (bFn p * (aFn p + bFn p)))))
      F
      (nhds (r₀ * a₀ / t_h * Real.sqrt (1 / (4 * Real.pi * a₀ ^ 3)) *
        Real.exp (-r₀ ^ 2 / (4 * a₀)) * 1)) := by
    have h1 : Tendsto (fun p : ℝ × ℝ ↦ r₀ * aFn p / t_h) F (nhds (r₀ * a₀ / t_h)) :=
      (ha_tendsto.const_mul r₀).div_const t_h
    have h2 : Tendsto (fun p : ℝ × ℝ ↦ Real.sqrt (1 / (4 * Real.pi * (aFn p + bFn p) ^ 3)))
        F (nhds (Real.sqrt (1 / (4 * Real.pi * a₀ ^ 3)))) := by
      have hden : Tendsto (fun p : ℝ × ℝ ↦ 4 * Real.pi * (aFn p + bFn p) ^ 3)
          F (nhds (4 * Real.pi * a₀ ^ 3)) :=
        (hab_tendsto.pow 3).const_mul (4 * Real.pi)
      have hden_ne : 4 * Real.pi * a₀ ^ 3 ≠ 0 := by positivity
      exact (tendsto_const_nhds.div hden hden_ne).sqrt
    have h3 : Tendsto (fun p : ℝ × ℝ ↦ Real.exp (-r₀ ^ 2 / (4 * (aFn p + bFn p))))
        F (nhds (Real.exp (-r₀ ^ 2 / (4 * a₀)))) := by
      have hden : Tendsto (fun p : ℝ × ℝ ↦ 4 * (aFn p + bFn p)) F (nhds (4 * a₀)) :=
        hab_tendsto.const_mul 4
      exact (Real.continuous_exp.tendsto _).comp (tendsto_const_nhds.div hden (by positivity))
    exact ((h1.mul h2).mul h3).mul herf
  have hlim_eq : 0 + r₀ * a₀ / t_h * Real.sqrt (1 / (4 * Real.pi * a₀ ^ 3)) *
      Real.exp (-r₀ ^ 2 / (4 * a₀)) * 1 = staticFHTD D_m α r₀ t_h := by
    rw [zero_add, staticFHTD_def]
    have ht_rpow : 4 * Real.pi * D_m * t_h ^ (α + 2) =
        (2 * t_h * Real.sqrt Real.pi * Real.sqrt a₀) ^ 2 := by
      dsimp only [a₀, scaledMolVar]
      rw [Real.rpow_add ht_h, Real.rpow_two, mul_pow, mul_pow, mul_pow,
        Real.sq_sqrt Real.pi_pos.le, Real.sq_sqrt (mul_nonneg hDm.le (Real.rpow_nonneg ht_h.le α))]
      ring
    have ha_cubed : 4 * Real.pi * a₀ ^ 3 =
        (2 * Real.sqrt Real.pi * a₀ * Real.sqrt a₀) ^ 2 := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le, Real.sq_sqrt ha₀.le]
      ring
    rw [ht_rpow, ha_cubed, Real.sqrt_div one_pos.le, Real.sqrt_one,
      Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)]
    have ha_exp : 4 * D_m * t_h ^ α = 4 * a₀ := by
      dsimp only [a₀, scaledMolVar]; ring
    rw [ha_exp]
    have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have ha_sqrt_ne : Real.sqrt a₀ ≠ 0 := (Real.sqrt_pos.mpr ha₀).ne'
    field_simp [ht_h.ne', ha₀.ne', hpi_ne, ha_sqrt_ne]
  rw [← hlim_eq]
  exact hterm1.add hterm2

/-- Equal-mobility diagonal specialization $D_{tx} = D_{rx} = \varepsilon \to 0^+$ of
`tendsto_avgFHTDClosedForm_static`. -/
theorem tendsto_avgFHTDClosedForm_static_diag {D_m α r₀ t_h T_s : ℝ} {k : ℕ}
    (hDm : 0 < D_m) (hr₀ : 0 < r₀) (ht_h : 0 < t_h) (hTs : 0 < T_s) (hk : 1 ≤ k) :
    Tendsto (fun ε : ℝ ↦ avgFHTDClosedForm (D_m + ε) (2 * ε) T_s α r₀ t_h k)
      (nhdsWithin 0 (Ioi 0)) (nhds (staticFHTD D_m α r₀ t_h)) := by
  have hdiag : Tendsto (fun ε : ℝ ↦ (ε, ε)) (nhdsWithin 0 (Ioi 0))
      (nhdsWithin (0, 0) {p : ℝ × ℝ | 0 < p.1 + p.2}) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact ((continuous_id.prodMk continuous_id).continuousAt.tendsto).mono_left
        nhdsWithin_le_nhds
    · exact eventually_mem_nhdsWithin.mono fun ε hε ↦ add_pos hε hε
  simpa only [Function.comp_def, relDiffCoeffMR, relDiffCoeffTR, two_mul] using
    (tendsto_avgFHTDClosedForm_static hDm hr₀ ht_h hTs hk).comp hdiag

end

end Papers.arxiv_2203_14808
