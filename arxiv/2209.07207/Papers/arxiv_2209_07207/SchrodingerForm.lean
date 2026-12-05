module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. Dugandžija, A. Michelangeli, I.
   Vojnović, "Generalised solutions to linear and non-linear Schr\"{o}dinger-type equations with
   point defect: Colombeau and non-Colombeau regimes", arXiv:2209.07207,
   https://arxiv.org/abs/2209.07207, DOI: https://doi.org/10.1016/j.exmath.2023.125533. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import PaperLib.Analysis.OperatorIdeal.IntegralKernel
public import Papers.arxiv_2209_07207.FreeLaplacian

import PaperLib.Analysis.MagneticSchrodinger.HarmonicOscillator
import PaperLib.Analysis.UnboundedOperator.FormPerturbation
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Rollnik `H¹ → L²` Embeddings, KLMN Schrödinger Form Sums, and Kato Monotonicity

Rollnik-class `H¹(ℝ³) → L²(ℝ³)` multiplication operators, Birman–Schwinger duality, infinitesimal
relative form bounds, KLMN form-sum Schrödinger Hamiltonians `-\Delta + V` (`V ∈ ℛ + L^∞`),
shrinking Hamiltonians `H_ε = -\Delta + V_ε`, and Kato form-order resolvent monotonicity for
`arXiv:2209.07207` (`v1`) under standard Lean axioms.

## Main declarations

* `ℛ + L^∞` potential class and positive Birman–Schwinger kernel (Remark 2.2):
  `MemRollnikPlusLInfty`, `posBirmanSchwingerKernel`,
  `posBirmanSchwingerOp`, `hilbertSchmidtNorm_posBirmanSchwingerOp_le`,
  `tendsto_hilbertSchmidtNorm_posBirmanSchwingerOp_nat`.
* Rollnik–Sobolev `H¹(ℝ³) → L²(ℝ³)` embeddings and infinitesimal relative form bound:
  `lintegral_rollnik_mul_h1ToL2_le`, `potSqrtCLM`, `potSignedSqrtCLM`,
  `exists_potSqrtCLM_norm_sq_le`.
* KLMN form-sum Schrödinger operators and Kato resolvent monotonicity: `potentialForm`,
  `schrodingerForm`, `schrodingerFormOp`, `isSelfAdjoint_schrodingerFormOp`,
  `isNonnegative_schrodingerFormOp_of_ae_nonneg`, `scaledSchrodingerOp`,
  `re_inner_neg_resolvent_schrodingerFormOp_mono`,
  `norm_neg_resolvent_schrodingerFormOp_sub_sq_le_of_ae_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2209_07207

open Filter MeasureTheory Metric Set Topology
open scoped BesselPotentialSpace ComplexConjugate ENNReal InnerProductSpace LinearPMap NNReal Real

/-! ### Section 1: `ℛ + L^∞` potentials and positive Birman–Schwinger kernels -/

/-- Real potentials `V ∈ ℛ + L^∞(ℝ³, ℝ)` (Remark 2.2). -/
def MemRollnikPlusLInfty (V : R3 → ℝ) : Prop :=
  ∃ W B : R3 → ℝ, V = W + B ∧ MemRealRollnik W ∧ MeasureTheory.MemLp B ∞ MeasureTheory.volume

theorem memRollnikPlusLInfty_def (V : R3 → ℝ) :
    MemRollnikPlusLInfty V =
      (∃ W B : R3 → ℝ, V = W + B ∧ MemRealRollnik W ∧
        MeasureTheory.MemLp B ∞ MeasureTheory.volume) := by rfl

@[simp] theorem memRollnikPlusLInfty_iff (V : R3 → ℝ) :
    MemRollnikPlusLInfty V ↔
      ∃ W B : R3 → ℝ, V = W + B ∧ MemRealRollnik W ∧
        MeasureTheory.MemLp B ∞ MeasureTheory.volume := by rfl

theorem MemRealRollnik.aestronglyMeasurable {W : R3 → ℝ} (hW : MemRealRollnik W) :
    AEStronglyMeasurable W MeasureTheory.volume :=
  ((memRealRollnik_iff W).mp hW).1

theorem MemRealRollnik.integrable {W : R3 → ℝ} (hW : MemRealRollnik W) :
    Integrable (fun p : R3 × R3 ↦ |W p.1| * |W p.2| / ‖p.1 - p.2‖ ^ 2)
      (MeasureTheory.volume.prod MeasureTheory.volume) :=
  ((memRealRollnik_iff W).mp hW).2

theorem MemRealRollnik.memRollnikPlusLInfty {V : R3 → ℝ} (hV : MemRealRollnik V) :
    MemRollnikPlusLInfty V :=
  ⟨V, 0, (add_zero V).symm, hV, MemLp.zero⟩

theorem memRollnikPlusLInfty_zero : MemRollnikPlusLInfty 0 :=
  ⟨0, 0, (add_zero 0).symm, (memRealRollnik_iff 0).mpr ⟨aestronglyMeasurable_zero, by simp⟩,
    MemLp.zero⟩

theorem MemLpPlusLInfty.memRollnikPlusLInfty {V : R3 → ℝ} (hV : MemLpPlusLInfty V) :
    MemRollnikPlusLInfty V := by
  obtain ⟨W, B, rfl, hW, -, hB⟩ := hV.exists_memRealRollnik_add_memLp_top one_pos
  exact ⟨W, B, rfl, hW, hB⟩

theorem MemRollnikPlusLInfty.aestronglyMeasurable {V : R3 → ℝ} (hV : MemRollnikPlusLInfty V) :
    AEStronglyMeasurable V MeasureTheory.volume := by
  rcases hV with ⟨W, B, rfl, hW, hB⟩
  exact hW.aestronglyMeasurable.add hB.aestronglyMeasurable

theorem memRollnikPlusLInfty_scaledPotential {V : R3 → ℝ} (hV : MemRollnikPlusLInfty V)
    (η : ℝ → ℝ) (σ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    MemRollnikPlusLInfty (scaledPotential η σ V ε) := by
  rcases hV with ⟨W, B, rfl, hW, hB⟩
  exact ⟨scaledPotential η σ W ε, scaledPotential η σ B ε,
    funext fun x ↦ by simp [scaledPotential_apply, mul_add],
    memRealRollnik_scaledPotential hW η σ hε,
    ((memLp_comp_smul_r3 hB (inv_ne_zero hε.ne')).const_mul (η ε / ε ^ σ)).ae_eq
      (ae_of_all _ fun x ↦ (scaledPotential_apply η σ B ε x).symm)⟩

theorem ae_ne_prod_r3 :
    ∀ᵐ p : R3 × R3 ∂(MeasureTheory.volume.prod MeasureTheory.volume), p.1 ≠ p.2 := by
  rw [MeasureTheory.Measure.ae_prod_iff_ae_ae (p := fun p : R3 × R3 ↦ p.1 ≠ p.2)
    measurableSet_diagonal.compl]
  refine ae_of_all _ fun x ↦ ?_
  have h0 : (MeasureTheory.volume : MeasureTheory.Measure R3) {x} = 0 := by simp
  exact mem_ae_iff.mpr (by simp [Set.compl_ofPred, h0])

/-- Nonnegative Birman–Schwinger kernel `|V(x)|^{1/2} G_μ(x - y) |V(y)|^{1/2}` (`μ ≥ 0`). -/
def posBirmanSchwingerKernel (W : R3 → ℝ) (μ : ℝ) (x y : R3) : ℂ :=
  ((potSqrt W x * (Real.exp (-Real.sqrt μ * ‖x - y‖) / (4 * Real.pi * ‖x - y‖)) *
    potSqrt W y : ℝ) : ℂ)

theorem posBirmanSchwingerKernel_apply (W : R3 → ℝ) (μ : ℝ) (x y : R3) :
    posBirmanSchwingerKernel W μ x y =
      ((potSqrt W x * (Real.exp (-Real.sqrt μ * ‖x - y‖) / (4 * Real.pi * ‖x - y‖)) *
        potSqrt W y : ℝ) : ℂ) := by rfl

private def rollnikMajorantKernel (W : R3 → ℝ) (x y : R3) : ℝ :=
  potSqrt W x * potSqrt W y / (4 * Real.pi * ‖x - y‖)

private theorem memLp_uncurry_rollnikMajorantKernel {W : R3 → ℝ} (hW : MemRealRollnik W) :
    MemLp (Function.uncurry (rollnikMajorantKernel W)) 2
      (MeasureTheory.volume.prod MeasureTheory.volume) := by
  have hm1 : AEStronglyMeasurable (fun p : R3 × R3 ↦ potSqrt W p.1)
      (MeasureTheory.volume.prod MeasureTheory.volume) :=
    (aestronglyMeasurable_potSqrt hW.aestronglyMeasurable).comp_quasiMeasurePreserving
      MeasureTheory.Measure.quasiMeasurePreserving_fst
  have hm2 : AEStronglyMeasurable (fun p : R3 × R3 ↦ potSqrt W p.2)
      (MeasureTheory.volume.prod MeasureTheory.volume) :=
    (aestronglyMeasurable_potSqrt hW.aestronglyMeasurable).comp_quasiMeasurePreserving
      MeasureTheory.Measure.quasiMeasurePreserving_snd
  have hmn : Measurable (fun p : R3 × R3 ↦ (4 * Real.pi * ‖p.1 - p.2‖)⁻¹) := by fun_prop
  have hm : AEStronglyMeasurable (Function.uncurry (rollnikMajorantKernel W))
      (MeasureTheory.volume.prod MeasureTheory.volume) :=
    ((hm1.mul hm2).mul hmn.aestronglyMeasurable).congr
      (ae_of_all _ fun p ↦ (div_eq_mul_inv _ _).symm)
  rw [← integrable_norm_rpow_iff hm two_ne_zero ENNReal.ofNat_ne_top]
  refine (hW.integrable.const_mul ((16 * Real.pi ^ 2)⁻¹)).congr (ae_of_all _ fun p ↦ ?_)
  dsimp only [Function.uncurry, rollnikMajorantKernel]
  have hnn : 0 ≤ potSqrt W p.1 * potSqrt W p.2 / (4 * Real.pi * ‖p.1 - p.2‖) :=
    div_nonneg (mul_nonneg (potSqrt_nonneg W p.1) (potSqrt_nonneg W p.2)) (by positivity)
  rw [ENNReal.toReal_ofNat, Real.rpow_ofNat, Real.norm_of_nonneg hnn, div_pow, mul_pow,
    potSqrt_sq, potSqrt_sq, mul_pow]
  ring

private theorem norm_posBirmanSchwingerKernel_le {W : R3 → ℝ} {μ : ℝ} (_hμ : 0 ≤ μ) (x y : R3) :
    ‖posBirmanSchwingerKernel W μ x y‖ ≤ rollnikMajorantKernel W x y := by
  have hexp : Real.exp (-Real.sqrt μ * ‖x - y‖) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [Real.sqrt_nonneg μ, norm_nonneg (x - y)])
  have h0x : 0 ≤ potSqrt W x := potSqrt_nonneg W x
  have h0y : 0 ≤ potSqrt W y := potSqrt_nonneg W y
  have hnn : 0 ≤ potSqrt W x *
      (Real.exp (-Real.sqrt μ * ‖x - y‖) / (4 * Real.pi * ‖x - y‖)) * potSqrt W y :=
    mul_nonneg (mul_nonneg h0x (by positivity)) h0y
  rw [posBirmanSchwingerKernel_apply, Complex.norm_real, Real.norm_of_nonneg hnn,
    rollnikMajorantKernel]
  calc potSqrt W x * (Real.exp (-Real.sqrt μ * ‖x - y‖) / (4 * Real.pi * ‖x - y‖)) * potSqrt W y
      ≤ potSqrt W x * (1 / (4 * Real.pi * ‖x - y‖)) * potSqrt W y := by gcongr
    _ = potSqrt W x * potSqrt W y / (4 * Real.pi * ‖x - y‖) := by ring

theorem memLp_uncurry_posBirmanSchwingerKernel {W : R3 → ℝ} (hW : MemRealRollnik W)
    {μ : ℝ} (hμ : 0 ≤ μ) :
    MemLp (Function.uncurry (posBirmanSchwingerKernel W μ)) 2
      (MeasureTheory.volume.prod MeasureTheory.volume) := by
  have hm1 : AEStronglyMeasurable (fun p : R3 × R3 ↦ potSqrt W p.1)
      (MeasureTheory.volume.prod MeasureTheory.volume) :=
    (aestronglyMeasurable_potSqrt hW.aestronglyMeasurable).comp_quasiMeasurePreserving
      MeasureTheory.Measure.quasiMeasurePreserving_fst
  have hm2 : AEStronglyMeasurable (fun p : R3 × R3 ↦ potSqrt W p.2)
      (MeasureTheory.volume.prod MeasureTheory.volume) :=
    (aestronglyMeasurable_potSqrt hW.aestronglyMeasurable).comp_quasiMeasurePreserving
      MeasureTheory.Measure.quasiMeasurePreserving_snd
  have hmk : Measurable (fun p : R3 × R3 ↦
      Real.exp (-Real.sqrt μ * ‖p.1 - p.2‖) / (4 * Real.pi * ‖p.1 - p.2‖)) := by fun_prop
  have hm : AEStronglyMeasurable (Function.uncurry (posBirmanSchwingerKernel W μ))
      (MeasureTheory.volume.prod MeasureTheory.volume) :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable
      ((hm1.mul hmk.aestronglyMeasurable).mul hm2)
  exact (memLp_uncurry_rollnikMajorantKernel hW).mono' hm
    (ae_of_all _ fun p ↦ norm_posBirmanSchwingerKernel_le hμ p.1 p.2)

/-- Bounded Hilbert–Schmidt integral operator on `L²(ℝ³)` with kernel
`posBirmanSchwingerKernel W μ` (`μ ≥ 0`). -/
@[expose] def posBirmanSchwingerOp (W : R3 → ℝ) (hW : MemRealRollnik W) (μ : ℝ) (hμ : 0 ≤ μ) :
    L2R3 →L[ℂ] L2R3 :=
  MeasureTheory.Lp.hilbertSchmidtIntegralOfKernel (memLp_uncurry_posBirmanSchwingerKernel hW hμ)

theorem posBirmanSchwingerOp_def (W : R3 → ℝ) (hW : MemRealRollnik W) (μ : ℝ) (hμ : 0 ≤ μ) :
    posBirmanSchwingerOp W hW μ hμ =
      MeasureTheory.Lp.hilbertSchmidtIntegralOfKernel
        (memLp_uncurry_posBirmanSchwingerKernel hW hμ) :=
  rfl

theorem hilbertSchmidtNorm_posBirmanSchwingerOp_le {W : R3 → ℝ} (hW : MemRealRollnik W)
    {μ : ℝ} (hμ : 0 ≤ μ) :
    (posBirmanSchwingerOp W hW μ hμ).hilbertSchmidtNorm ≤ rollnikNorm W / (4 * Real.pi) := by
  rw [posBirmanSchwingerOp, MeasureTheory.Lp.hilbertSchmidtNorm_hilbertSchmidtIntegralOfKernel]
  have hle : ∫ p : R3 × R3, ‖posBirmanSchwingerKernel W μ p.1 p.2‖ ^ 2 ∂
      (MeasureTheory.volume.prod MeasureTheory.volume) ≤
      (rollnikNorm W / (4 * Real.pi)) ^ 2 := by
    have hint1 := (memLp_uncurry_posBirmanSchwingerKernel hW hμ).integrable_norm_rpow
      two_ne_zero ENNReal.ofNat_ne_top
    simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat] at hint1
    have hint2 : Integrable (fun p : R3 × R3 ↦
        (16 * Real.pi ^ 2)⁻¹ * (|W p.1| * |W p.2| / ‖p.1 - p.2‖ ^ 2))
        (MeasureTheory.volume.prod MeasureTheory.volume) :=
      hW.integrable.const_mul _
    refine (integral_mono hint1 hint2 fun p ↦ ?_).trans_eq ?_
    · calc ‖posBirmanSchwingerKernel W μ p.1 p.2‖ ^ 2
          ≤ (rollnikMajorantKernel W p.1 p.2) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_posBirmanSchwingerKernel_le hμ p.1 p.2) 2
        _ = (16 * Real.pi ^ 2)⁻¹ * (|W p.1| * |W p.2| / ‖p.1 - p.2‖ ^ 2) := by
            dsimp only [rollnikMajorantKernel]
            rw [div_pow, mul_pow, potSqrt_sq, potSqrt_sq, mul_pow]; ring
    · rw [integral_const_mul, ← MeasureTheory.Measure.volume_eq_prod, ← rollnikNorm_sq, div_pow]
      ring
  exact (Real.sqrt_le_sqrt hle).trans_eq
    (Real.sqrt_sq (div_nonneg (rollnikNorm_nonneg W) (by positivity)))

theorem tendsto_hilbertSchmidtNorm_posBirmanSchwingerOp_nat {W : R3 → ℝ} (hW : MemRealRollnik W) :
    Tendsto (fun n : ℕ ↦
      (posBirmanSchwingerOp W hW (n + 1 : ℝ) (by positivity)).hilbertSchmidtNorm)
      atTop (𝓝 0) := by
  let k₀ : R3 → R3 → ℂ := fun _ _ ↦ 0
  have hk₀ : MemLp (Function.uncurry k₀) 2 (MeasureTheory.volume.prod MeasureTheory.volume) :=
    MemLp.zero
  have hlim : ∀ᵐ p : R3 × R3 ∂(MeasureTheory.volume.prod MeasureTheory.volume),
      Tendsto (fun n : ℕ ↦ posBirmanSchwingerKernel W (n + 1 : ℝ) p.1 p.2) atTop
        (𝓝 (k₀ p.1 p.2)) := by
    filter_upwards [ae_ne_prod_r3] with p hp
    have hd : 0 < ‖p.1 - p.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hp)
    have hsq : Tendsto (fun n : ℕ ↦ Real.sqrt (n + 1 : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hexp : Tendsto (fun n : ℕ ↦ Real.exp (-Real.sqrt (n + 1 : ℝ) * ‖p.1 - p.2‖))
        atTop (𝓝 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      have hneg := Filter.tendsto_neg_atTop_atBot.comp (hsq.atTop_mul_const hd)
      simpa only [Function.comp_def, neg_mul] using hneg
    have hreal : Tendsto (fun n : ℕ ↦ potSqrt W p.1 *
        (Real.exp (-Real.sqrt (n + 1 : ℝ) * ‖p.1 - p.2‖) / (4 * Real.pi * ‖p.1 - p.2‖)) *
        potSqrt W p.2) atTop (𝓝 0) := by
      simpa using ((hexp.div_const (4 * Real.pi * ‖p.1 - p.2‖)).const_mul
        (potSqrt W p.1)).mul_const (potSqrt W p.2)
    simp_rw [posBirmanSchwingerKernel_apply]
    dsimp only [k₀]
    rw [← Complex.ofReal_zero]
    exact (Complex.continuous_ofReal.tendsto 0).comp hreal
  have hdom := MeasureTheory.Lp.tendsto_hilbertSchmidtNorm_of_dominated
    (fun n : ℕ ↦ memLp_uncurry_posBirmanSchwingerKernel hW (by positivity : (0 : ℝ) ≤ n + 1))
    hk₀ (memLp_uncurry_rollnikMajorantKernel hW)
    (Eventually.of_forall fun n ↦ ae_of_all _ fun p ↦
      norm_posBirmanSchwingerKernel_le (by positivity) p.1 p.2)
    hlim
  have hzero : MeasureTheory.Lp.hilbertSchmidtIntegralOfKernel hk₀ = 0 := by
    rw [MeasureTheory.Lp.hilbertSchmidtIntegralOfKernel_def]
    have h0 : hk₀.toLp (Function.uncurry k₀) = 0 :=
      Lp.ext (hk₀.coeFn_toLp.trans (Lp.coeFn_zero ℂ 2 _).symm)
    rw [h0, ← MeasureTheory.Lp.hilbertSchmidtIntegralOpCLM_apply, map_zero]
  simpa only [posBirmanSchwingerOp, hzero, sub_zero] using hdom

theorem exists_posBirmanSchwingerOp_hilbertSchmidtNorm_lt {W : R3 → ℝ} (hW : MemRealRollnik W)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ μ : ℝ, ∃ hμ : 0 < μ,
      (posBirmanSchwingerOp W hW μ hμ.le).hilbertSchmidtNorm < ε := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
    (tendsto_hilbertSchmidtNorm_posBirmanSchwingerOp_nat hW) ε hε
  refine ⟨(N + 1 : ℝ), by positivity, ?_⟩
  have h := hN N le_rfl
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)] at h
  exact h

/-! ### Section 2: Rollnik `H¹ → L²` embeddings and KLMN Schrödinger form sums -/

theorem memLp_bdd_real_mul_l2 {m : R3 → ℝ}
    (hm : AEStronglyMeasurable m MeasureTheory.volume) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ᵐ x ∂MeasureTheory.volume, |m x| ≤ M) (f : L2R3) :
    MemLp (fun x : R3 ↦ (m x : ℂ) * f x) 2 MeasureTheory.volume :=
  ((Lp.memLp f).const_mul (M : ℂ)).mono
    ((Complex.continuous_ofReal.comp_aestronglyMeasurable hm).mul (Lp.aestronglyMeasurable f))
    (hM.mono fun x hx ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hM0]
      exact mul_le_mul_of_nonneg_right hx (norm_nonneg _))

private theorem re_apply_sq_le_mul_sesq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {q : V →L⋆[ℂ] V →L[ℂ] ℂ} (hq_herm : ∀ u v : V, conj (q u v) = q v u)
    (hq_nonneg : ∀ u : V, 0 ≤ (q u u).re) (v w : V) :
    ((q v w).re) ^ 2 ≤ (q v v).re * (q w w).re := by
  have hquad : ∀ t : ℝ, 0 ≤ (q v v).re + 2 * t * (q v w).re + t ^ 2 * (q w w).re := fun t ↦ by
    have h0 := hq_nonneg (v + (t : ℂ) • w)
    have hexp : q (v + (t : ℂ) • w) (v + (t : ℂ) • w) =
        q v v + (t : ℂ) * (q v w + q w v) + ((t : ℂ) * (t : ℂ)) * q w w := by
      simp only [map_add, add_apply, map_smulₛₗ, smul_apply, RingHom.id_apply,
        Complex.conj_ofReal, smul_eq_mul]; ring
    have hsym : (q v w + q w v).re = 2 * (q v w).re := by
      rw [← hq_herm v w, Complex.add_re, Complex.conj_re]; ring
    rw [hexp, Complex.add_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, hsym, ← Complex.ofReal_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at h0; nlinarith
  rcases (hq_nonneg w).eq_or_lt with hdw | hdw
  · have hb : (q v w).re = 0 := by
      by_contra hne; have h1 := hquad (-(((q v v).re + 1) / (2 * (q v w).re)))
      rw [← hdw, mul_zero, add_zero] at h1
      have : 2 * (-(((q v v).re + 1) / (2 * (q v w).re))) * (q v w).re = -((q v v).re + 1) := by
        field_simp
      linarith
    rw [hb, sq, zero_mul, ← hdw, mul_zero]
  · have h1 := hquad (-(q v w).re / (q w w).re)
    have hcalc : (q v v).re + 2 * (-(q v w).re / (q w w).re) * (q v w).re +
        (-(q v w).re / (q w w).re) ^ 2 * (q w w).re =
        ((q v v).re * (q w w).re - ((q v w).re) ^ 2) / (q w w).re := by field_simp; ring
    rw [hcalc, div_nonneg_iff] at h1; rcases h1 with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith

/-- Sharp Rollnik–Sobolev quadratic-form estimate via Birman–Schwinger duality. -/
theorem lintegral_rollnik_mul_h1ToL2_le {W : R3 → ℝ} (hW : MemRealRollnik W) {μ : ℝ} (hμ : 0 < μ)
    (u : H1R3) :
    (∫⁻ x : R3, ENNReal.ofReal (|W x| * ‖h1ToL2 u x‖ ^ 2)) ≤
      ENNReal.ofReal ((posBirmanSchwingerOp W hW μ hμ.le).hilbertSchmidtNorm *
        ((freeDirichletForm u u).re + μ * ‖h1ToL2 u‖ ^ 2)) := by
  set Cμ : ℝ := (posBirmanSchwingerOp W hW μ hμ.le).hilbertSchmidtNorm
  have hCμ : 0 ≤ Cμ := ContinuousLinearMap.hilbertSchmidtNorm_nonneg _
  set qμ := MagneticSchrodinger.shiftedForm h1ToL2 freeDirichletForm μ
  have hq_herm := MagneticSchrodinger.shiftedForm_herm (ι := h1ToL2) freeDirichletForm_herm μ
  have hq_coer := MagneticSchrodinger.isSesqCoercive_shiftedForm freeDirichletForm_re_nonneg
    freeDirichletForm_shift_coercive hμ
  have hq_re (v : H1R3) : (qμ v v).re = (freeDirichletForm v v).re + μ * ‖h1ToL2 v‖ ^ 2 := by
    have hn : (⟪h1ToL2 v, h1ToL2 v⟫_ℂ).re = ‖h1ToL2 v‖ ^ 2 := by
      simpa only [RCLike.re_to_complex] using
        (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (h1ToL2 v)).symm
    rw [MagneticSchrodinger.shiftedForm_apply, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, hn]
  have hq_nn (v : H1R3) : 0 ≤ (qμ v v).re := by
    rw [hq_re]; exact add_nonneg (freeDirichletForm_re_nonneg v) (by positivity)
  have htrunc (n : ℕ) : (∫⁻ x : R3, ENNReal.ofReal (min (potSqrt W x) (n : ℝ) ^ 2 *
        ‖h1ToL2 u x‖ ^ 2)) ≤ ENNReal.ofReal (Cμ * (qμ u u).re) := by
    set wn : R3 → ℝ := fun x ↦ min (potSqrt W x) (n : ℝ)
    have hwn_nn (x : R3) : 0 ≤ wn x := le_min (potSqrt_nonneg W x) (Nat.cast_nonneg n)
    have hwn_le_n (x : R3) : |wn x| ≤ (n : ℝ) := by
      rw [abs_of_nonneg (hwn_nn x)]; exact min_le_right _ _
    have hwn_le_sqrt (x : R3) : wn x ≤ potSqrt W x := min_le_left _ _
    have hwn_meas : AEStronglyMeasurable wn MeasureTheory.volume :=
      (aestronglyMeasurable_potSqrt hW.aestronglyMeasurable).inf aestronglyMeasurable_const
    have hgn_mem := memLp_bdd_real_mul_l2 hwn_meas (Nat.cast_nonneg n) (ae_of_all _ hwn_le_n)
      (h1ToL2 u)
    set gn : L2R3 := hgn_mem.toLp _
    have hhn_mem := memLp_bdd_real_mul_l2 hwn_meas (Nat.cast_nonneg n) (ae_of_all _ hwn_le_n) gn
    set hn : L2R3 := hhn_mem.toLp _
    set zn : H1R3 := MagneticSchrodinger.formInvV h1ToL2 qμ hq_herm hq_coer hn
    have hzn_l2 : h1ToL2 zn = (-freeNegLaplacian.resolvent (-(μ : ℂ))) hn := by
      rw [freeNegLaplacian_eq_formOperator,
        MagneticSchrodinger.resolvent_formOperator_neg_of_shiftedForm_coercive
          h1ToL2_injective denseRange_h1ToL2 freeDirichletForm_herm hq_coer, neg_neg,
        MagneticSchrodinger.formInv_apply]
    have hpair : (qμ u zn).re = ‖gn‖ ^ 2 := by
      rw [MagneticSchrodinger.apply_formInvV hq_herm hq_coer hn u, L2.inner_def]
      have hgn_sq : ‖gn‖ ^ 2 = (⟪gn, gn⟫_ℂ).re := by
        simpa only [RCLike.re_to_complex] using InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) gn
      rw [hgn_sq, L2.inner_def, ← Complex.reCLM_apply, ← Complex.reCLM_apply,
        ← Complex.reCLM.integral_comp_comm (L2.integrable_inner (h1ToL2 u) hn),
        ← Complex.reCLM.integral_comp_comm (L2.integrable_inner gn gn)]
      refine integral_congr_ae ?_
      filter_upwards [hgn_mem.coeFn_toLp, hhn_mem.coeFn_toLp] with x hgx hhx
      change (⟪h1ToL2 u x, hn x⟫_ℂ).re = (⟪gn x, gn x⟫_ℂ).re
      rw [hhx, hgx, RCLike.inner_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
      congr 1; ring
    let kn : R3 → R3 → ℂ := fun x y ↦
      ((wn x * greenKernel μ (x - y) * wn y : ℝ) : ℂ)
    have hkn_le (x y : R3) : ‖kn x y‖ ≤ ‖posBirmanSchwingerKernel W μ x y‖ := by
      have h1 : 0 ≤ wn x * greenKernel μ (x - y) * wn y :=
        mul_nonneg (mul_nonneg (hwn_nn x) (greenKernel_nonneg μ _)) (hwn_nn y)
      have h2 : 0 ≤ potSqrt W x * greenKernel μ (x - y) * potSqrt W y :=
        mul_nonneg (mul_nonneg (potSqrt_nonneg W x) (greenKernel_nonneg μ _)) (potSqrt_nonneg W y)
      rw [Complex.norm_real, Real.norm_of_nonneg h1, posBirmanSchwingerKernel_apply,
        ← greenKernel_apply, Complex.norm_real, Real.norm_of_nonneg h2]
      exact mul_le_mul (mul_le_mul_of_nonneg_right (hwn_le_sqrt x) (greenKernel_nonneg μ _))
        (hwn_le_sqrt y) (hwn_nn y) (mul_nonneg (potSqrt_nonneg W x) (greenKernel_nonneg μ _))
    have hkn_mem : MemLp (Function.uncurry kn) 2
        (MeasureTheory.volume.prod MeasureTheory.volume) := by
      have hm1 : AEStronglyMeasurable (fun p : R3 × R3 ↦ wn p.1)
          (MeasureTheory.volume.prod MeasureTheory.volume) :=
        hwn_meas.comp_quasiMeasurePreserving MeasureTheory.Measure.quasiMeasurePreserving_fst
      have hm2 : AEStronglyMeasurable (fun p : R3 × R3 ↦ wn p.2)
          (MeasureTheory.volume.prod MeasureTheory.volume) :=
        hwn_meas.comp_quasiMeasurePreserving MeasureTheory.Measure.quasiMeasurePreserving_snd
      have hmg : Measurable (fun p : R3 × R3 ↦ greenKernel μ (p.1 - p.2)) := by
        simp only [greenKernel_apply]; fun_prop
      have hm : AEStronglyMeasurable (Function.uncurry kn)
          (MeasureTheory.volume.prod MeasureTheory.volume) :=
        Complex.continuous_ofReal.comp_aestronglyMeasurable
          ((hm1.mul hmg.aestronglyMeasurable).mul hm2)
      exact (memLp_uncurry_posBirmanSchwingerKernel hW hμ.le).norm.mono' hm
        (ae_of_all _ fun p ↦ hkn_le p.1 p.2)
    set Tn : L2R3 →L[ℂ] L2R3 := MeasureTheory.Lp.hilbertSchmidtIntegralOfKernel hkn_mem
    have hTn_norm : ‖Tn‖ ≤ Cμ := by
      calc ‖Tn‖ ≤ √(∫ p, ‖kn p.1 p.2‖ ^ 2 ∂(MeasureTheory.volume.prod MeasureTheory.volume)) :=
            MeasureTheory.Lp.norm_hilbertSchmidtIntegralOfKernel_le hkn_mem
        _ ≤ √(∫ p, ‖posBirmanSchwingerKernel W μ p.1 p.2‖ ^ 2 ∂
              (MeasureTheory.volume.prod MeasureTheory.volume)) := by
            refine Real.sqrt_le_sqrt (integral_mono ?_ ?_ fun p ↦
              pow_le_pow_left₀ (norm_nonneg _) (hkn_le p.1 p.2) 2)
            · refine (hkn_mem.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top).congr
                (ae_of_all _ fun p ↦ ?_)
              simp [ENNReal.toReal_ofNat, Real.rpow_ofNat, Function.uncurry]
            · refine ((memLp_uncurry_posBirmanSchwingerKernel hW hμ.le).integrable_norm_rpow
                two_ne_zero ENNReal.ofNat_ne_top).congr (ae_of_all _ fun p ↦ ?_)
              simp [ENNReal.toReal_ofNat, Real.rpow_ofNat, Function.uncurry]
        _ = Cμ := by
            rw [← MeasureTheory.Lp.hilbertSchmidtNorm_hilbertSchmidtIntegralOfKernel]; rfl
    have hTn_ae : (Tn gn : R3 → ℂ) =ᵐ[MeasureTheory.volume]
        fun x ↦ (wn x : ℂ) * ((-freeNegLaplacian.resolvent (-(μ : ℂ))) hn) x := by
      filter_upwards [MeasureTheory.Lp.coeFn_hilbertSchmidtIntegralOfKernel hkn_mem gn,
        coeFn_neg_resolvent_freeNegLaplacian hμ hn] with x hTx hRx
      rw [hTx, hRx, ← integral_const_mul]
      refine integral_congr_ae (hhn_mem.coeFn_toLp.mono fun y hhy ↦ ?_)
      dsimp only [kn]; rw [hhy]; push_cast; ring
    have hzz_eq : qμ zn zn = conj ⟪gn, Tn gn⟫_ℂ := by
      rw [MagneticSchrodinger.apply_formInvV hq_herm hq_coer hn zn, hzn_l2, ← inner_conj_symm]
      congr 1; rw [L2.inner_def, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hhn_mem.coeFn_toLp, hTn_ae] with x hhx hTx
      rw [hhx, hTx, RCLike.inner_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
      ring
    have hzz_le : (qμ zn zn).re ≤ Cμ * ‖gn‖ ^ 2 := by
      calc (qμ zn zn).re ≤ ‖qμ zn zn‖ := Complex.re_le_norm _
        _ = ‖⟪gn, Tn gn⟫_ℂ‖ := by rw [hzz_eq, RCLike.norm_conj]
        _ ≤ ‖gn‖ * ‖Tn gn‖ := norm_inner_le_norm _ _
        _ ≤ ‖gn‖ * (‖Tn‖ * ‖gn‖) :=
            mul_le_mul_of_nonneg_left (Tn.le_opNorm gn) (norm_nonneg gn)
        _ ≤ ‖gn‖ * (Cμ * ‖gn‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hTn_norm (norm_nonneg gn))
              (norm_nonneg gn)
        _ = Cμ * ‖gn‖ ^ 2 := by ring
    have hcs := re_apply_sq_le_mul_sesq hq_herm hq_nn u zn
    rw [hpair] at hcs
    have hgn_le : ‖gn‖ ^ 2 ≤ Cμ * (qμ u u).re := by
      rcases (sq_nonneg ‖gn‖).eq_or_lt with h0 | hpos
      · rw [← h0]; exact mul_nonneg hCμ (hq_nn u)
      · have h1 : (‖gn‖ ^ 2) ^ 2 ≤ Cμ * (qμ u u).re * ‖gn‖ ^ 2 :=
          hcs.trans ((mul_le_mul_of_nonneg_left hzz_le (hq_nn u)).trans_eq (by ring))
        nlinarith
    have hgn_lint : (∫⁻ x : R3, ENNReal.ofReal (wn x ^ 2 * ‖h1ToL2 u x‖ ^ 2)) =
        ENNReal.ofReal (‖gn‖ ^ 2) := by
      have hint_gn : Integrable (fun x : R3 ↦ ‖(wn x : ℂ) * h1ToL2 u x‖ ^ 2)
          MeasureTheory.volume := by
        simpa [ENNReal.toReal_ofNat, Real.rpow_ofNat] using
          hgn_mem.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
      rw [MeasureTheory.MemLp.norm_toLp_sq,
        ofReal_integral_eq_lintegral_ofReal hint_gn (ae_of_all _ fun _ ↦ sq_nonneg _)]
      refine lintegral_congr fun x ↦ ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [hgn_lint]
    exact ENNReal.ofReal_le_ofReal hgn_le
  have hmeas (n : ℕ) : AEMeasurable
      (fun x : R3 ↦ ENNReal.ofReal (min (potSqrt W x) (n : ℝ) ^ 2 * ‖h1ToL2 u x‖ ^ 2))
      MeasureTheory.volume :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      ((((aestronglyMeasurable_potSqrt hW.aestronglyMeasurable).inf
        aestronglyMeasurable_const).pow 2).aemeasurable.mul
        ((Lp.aestronglyMeasurable (h1ToL2 u)).norm.pow 2).aemeasurable)
  have hmono : ∀ᵐ x : R3 ∂MeasureTheory.volume, Monotone
      (fun n : ℕ ↦ ENNReal.ofReal (min (potSqrt W x) (n : ℝ) ^ 2 * ‖h1ToL2 u x‖ ^ 2)) :=
    ae_of_all _ fun x m n hmn ↦ ENNReal.ofReal_le_ofReal <|
      mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (le_min (potSqrt_nonneg W x) (Nat.cast_nonneg m))
          (min_le_min_left (potSqrt W x) (Nat.cast_le.mpr hmn)) 2) (sq_nonneg _)
  have hsup (x : R3) :
      (⨆ n : ℕ, ENNReal.ofReal (min (potSqrt W x) (n : ℝ) ^ 2 * ‖h1ToL2 u x‖ ^ 2)) =
        ENNReal.ofReal (|W x| * ‖h1ToL2 u x‖ ^ 2) := by
    refine le_antisymm (iSup_le fun n ↦ ENNReal.ofReal_le_ofReal ?_) ?_
    · rw [← potSqrt_sq]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (le_min (potSqrt_nonneg W x) (Nat.cast_nonneg n)) (min_le_left _ _) 2)
        (sq_nonneg _)
    · refine le_iSup_of_le ⌈potSqrt W x⌉₊ (le_of_eq ?_)
      rw [min_eq_left (Nat.le_ceil _), potSqrt_sq]
  rw [← lintegral_congr hsup, MeasureTheory.lintegral_iSup' hmeas hmono, ← hq_re u]
  exact iSup_le htrunc

theorem ae_abs_le_toReal_eLpNorm_top {B : R3 → ℝ}
    (hB : MeasureTheory.MemLp B ∞ MeasureTheory.volume) :
    ∀ᵐ x : R3 ∂MeasureTheory.volume, |B x| ≤ (eLpNorm B ∞ MeasureTheory.volume).toReal :=
  (ae_le_eLpNormEssSup (f := B) (μ := MeasureTheory.volume)).mono fun x hx ↦ by
    have htop : eLpNorm B ∞ MeasureTheory.volume < ⊤ := hB.eLpNorm_lt_top
    rw [← eLpNorm_exponent_top] at hx
    · have hlt : ‖B x‖ₑ < ⊤ := lt_of_le_of_lt hx htop
      rw [← ENNReal.toReal_le_toReal (ne_of_lt hlt) (ne_of_lt htop), toReal_eNorm,
        Real.norm_eq_abs] at hx
      exact hx
    · exact hB.aestronglyMeasurable

theorem memLp_potSqrt_mul_h1ToL2 {V : R3 → ℝ} (hV : MemRollnikPlusLInfty V) (u : H1R3) :
    MemLp (fun x : R3 ↦ (potSqrt V x : ℂ) * h1ToL2 u x) 2 MeasureTheory.volume := by
  rcases hV with ⟨W, B, rfl, hW, hB⟩
  have hm : AEStronglyMeasurable (fun x : R3 ↦ (potSqrt (W + B) x : ℂ) * h1ToL2 u x)
      MeasureTheory.volume :=
    (Complex.continuous_ofReal.comp_aestronglyMeasurable
      (aestronglyMeasurable_potSqrt
        (hW.aestronglyMeasurable.add hB.aestronglyMeasurable))).mul
      (Lp.aestronglyMeasurable (h1ToL2 u))
  have hB_ae := ae_abs_le_toReal_eLpNorm_top hB
  have hB_mem := memLp_bdd_real_mul_l2 (aestronglyMeasurable_potSqrt hB.aestronglyMeasurable)
    (Real.sqrt_nonneg _)
    (hB_ae.mono fun x hx ↦ by
      rw [abs_of_nonneg (potSqrt_nonneg B x), potSqrt_apply]; exact Real.sqrt_le_sqrt hx)
    (h1ToL2 u)
  have hW_lint := lintegral_rollnik_mul_h1ToL2_le hW one_pos u
  have hW_mem : MemLp (fun x : R3 ↦ (potSqrt W x : ℂ) * h1ToL2 u x) 2 MeasureTheory.volume := by
    have hmW : AEStronglyMeasurable (fun x : R3 ↦ (potSqrt W x : ℂ) * h1ToL2 u x)
        MeasureTheory.volume :=
      (Complex.continuous_ofReal.comp_aestronglyMeasurable
        (aestronglyMeasurable_potSqrt hW.aestronglyMeasurable)).mul
        (Lp.aestronglyMeasurable (h1ToL2 u))
    rw [← integrable_norm_rpow_iff hmW two_ne_zero ENNReal.ofNat_ne_top]
    refine ⟨((hW.aestronglyMeasurable.norm).mul
      ((Lp.aestronglyMeasurable (h1ToL2 u)).norm.pow 2)).congr (ae_of_all _ fun x ↦ ?_), ?_⟩
    · simp only [Pi.mul_apply, Pi.pow_apply, Real.norm_eq_abs, ENNReal.toReal_ofNat,
        Real.rpow_ofNat, norm_mul, Complex.norm_real, Real.norm_of_nonneg (potSqrt_nonneg W x),
        mul_pow, potSqrt_sq]
    · rw [HasFiniteIntegral]
      refine (lintegral_congr_ae (ae_of_all _ fun x ↦ ?_)).trans_lt
        (hW_lint.trans_lt ENNReal.ofReal_lt_top)
      rw [ENNReal.toReal_ofNat, Real.rpow_ofNat, ← ofReal_norm,
        Real.norm_of_nonneg (sq_nonneg _), norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (potSqrt_nonneg W x), mul_pow, potSqrt_sq]
  refine (hW_mem.norm.add hB_mem.norm).mono' hm (ae_of_all _ fun x ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (potSqrt_nonneg _ x), Real.norm_of_nonneg (potSqrt_nonneg W x),
    Real.norm_of_nonneg (potSqrt_nonneg B x), ← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have hsq : potSqrt (W + B) x ^ 2 ≤ (potSqrt W x + potSqrt B x) ^ 2 := by
    rw [potSqrt_sq, add_sq, potSqrt_sq, potSqrt_sq, Pi.add_apply]
    linarith [abs_add_le (W x) (B x), mul_nonneg (potSqrt_nonneg W x) (potSqrt_nonneg B x)]
  exact (abs_le_of_sq_le_sq' hsq (add_nonneg (potSqrt_nonneg W x) (potSqrt_nonneg B x))).2

theorem memLp_potSignedSqrt_mul_h1ToL2 {V : R3 → ℝ} (hV : MemRollnikPlusLInfty V) (u : H1R3) :
    MemLp (fun x : R3 ↦ (potSignedSqrt V x : ℂ) * h1ToL2 u x) 2 MeasureTheory.volume := by
  have hm : AEStronglyMeasurable (fun x : R3 ↦ (potSignedSqrt V x : ℂ) * h1ToL2 u x)
      MeasureTheory.volume :=
    (Complex.continuous_ofReal.comp_aestronglyMeasurable
      (aestronglyMeasurable_potSignedSqrt hV.aestronglyMeasurable)).mul
      (Lp.aestronglyMeasurable (h1ToL2 u))
  refine (memLp_potSqrt_mul_h1ToL2 hV u).norm.mono' hm (ae_of_all _ fun x ↦ ?_)
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    abs_potSignedSqrt, Real.norm_of_nonneg (potSqrt_nonneg V x)]

private def potSqrtLinear (V : R3 → ℝ) (hV : MemRollnikPlusLInfty V) : H1R3 →ₗ[ℂ] L2R3 where
  toFun u := (memLp_potSqrt_mul_h1ToL2 hV u).toLp _
  map_add' u₁ u₂ := Lp.ext <| by
    filter_upwards [(memLp_potSqrt_mul_h1ToL2 hV (u₁ + u₂)).coeFn_toLp,
      Lp.coeFn_add ((memLp_potSqrt_mul_h1ToL2 hV u₁).toLp _)
        ((memLp_potSqrt_mul_h1ToL2 hV u₂).toLp _),
      (memLp_potSqrt_mul_h1ToL2 hV u₁).coeFn_toLp,
      (memLp_potSqrt_mul_h1ToL2 hV u₂).coeFn_toLp,
      Lp.coeFn_add (h1ToL2 u₁) (h1ToL2 u₂)] with x h12 hadd h1 h2 hu
    rw [h12, hadd, Pi.add_apply, h1, h2, map_add h1ToL2, hu, Pi.add_apply, mul_add]
  map_smul' c u := Lp.ext <| by
    filter_upwards [(memLp_potSqrt_mul_h1ToL2 hV (c • u)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_potSqrt_mul_h1ToL2 hV u).toLp _),
      (memLp_potSqrt_mul_h1ToL2 hV u).coeFn_toLp,
      Lp.coeFn_smul c (h1ToL2 u)] with x hcu hsm h1 hu
    rw [RingHom.id_apply, hcu, hsm, Pi.smul_apply, h1, map_smul h1ToL2, hu, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul]
    ring

private def potSignedSqrtLinear (V : R3 → ℝ) (hV : MemRollnikPlusLInfty V) : H1R3 →ₗ[ℂ] L2R3 where
  toFun u := (memLp_potSignedSqrt_mul_h1ToL2 hV u).toLp _
  map_add' u₁ u₂ := Lp.ext <| by
    filter_upwards [(memLp_potSignedSqrt_mul_h1ToL2 hV (u₁ + u₂)).coeFn_toLp,
      Lp.coeFn_add ((memLp_potSignedSqrt_mul_h1ToL2 hV u₁).toLp _)
        ((memLp_potSignedSqrt_mul_h1ToL2 hV u₂).toLp _),
      (memLp_potSignedSqrt_mul_h1ToL2 hV u₁).coeFn_toLp,
      (memLp_potSignedSqrt_mul_h1ToL2 hV u₂).coeFn_toLp,
      Lp.coeFn_add (h1ToL2 u₁) (h1ToL2 u₂)] with x h12 hadd h1 h2 hu
    rw [h12, hadd, Pi.add_apply, h1, h2, map_add h1ToL2, hu, Pi.add_apply, mul_add]
  map_smul' c u := Lp.ext <| by
    filter_upwards [(memLp_potSignedSqrt_mul_h1ToL2 hV (c • u)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_potSignedSqrt_mul_h1ToL2 hV u).toLp _),
      (memLp_potSignedSqrt_mul_h1ToL2 hV u).coeFn_toLp,
      Lp.coeFn_smul c (h1ToL2 u)] with x hcu hsm h1 hu
    rw [RingHom.id_apply, hcu, hsm, Pi.smul_apply, h1, map_smul h1ToL2, hu, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul]
    ring

private theorem norm_potSqrtLinear_sq_eq {V : R3 → ℝ} (hV : MemRollnikPlusLInfty V) (u : H1R3) :
    ‖potSqrtLinear V hV u‖ ^ 2 = ∫ x : R3, |V x| * ‖h1ToL2 u x‖ ^ 2 := by
  change ‖(memLp_potSqrt_mul_h1ToL2 hV u).toLp _‖ ^ 2 = _
  rw [MeasureTheory.MemLp.norm_toLp_sq]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (potSqrt_nonneg V x), mul_pow,
    potSqrt_sq]

private theorem norm_potSignedSqrtLinear_eq {V : R3 → ℝ} (hV : MemRollnikPlusLInfty V) (u : H1R3) :
    ‖potSignedSqrtLinear V hV u‖ = ‖potSqrtLinear V hV u‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  change ‖(memLp_potSignedSqrt_mul_h1ToL2 hV u).toLp _‖ ^ 2 =
    ‖(memLp_potSqrt_mul_h1ToL2 hV u).toLp _‖ ^ 2
  rw [MeasureTheory.MemLp.norm_toLp_sq, MeasureTheory.MemLp.norm_toLp_sq]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    abs_potSignedSqrt, Real.norm_of_nonneg (potSqrt_nonneg V x)]

private theorem exists_potSqrtLinear_form_bound {V : R3 → ℝ} (hV : MemRollnikPlusLInfty V)
    {a : ℝ} (ha : 0 < a) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ u : H1R3,
      ‖potSqrtLinear V hV u‖ ^ 2 ≤ a * (freeDirichletForm u u).re + c * ‖h1ToL2 u‖ ^ 2 := by
  obtain ⟨W, B, hV_eq, hW, hB⟩ := (memRollnikPlusLInfty_iff V).mp hV
  subst hV_eq
  obtain ⟨μ, hμ, hCμ⟩ := exists_posBirmanSchwingerOp_hilbertSchmidtNorm_lt hW ha
  set M : ℝ := (eLpNorm B ∞ MeasureTheory.volume).toReal
  have hM0 : 0 ≤ M := ENNReal.toReal_nonneg
  have hB_ae : ∀ᵐ x : R3 ∂MeasureTheory.volume, |B x| ≤ M := ae_abs_le_toReal_eLpNorm_top hB
  refine ⟨a * μ + M, by positivity, fun u ↦ ?_⟩
  rw [norm_potSqrtLinear_sq_eq hV]
  have hint_WB : Integrable (fun x : R3 ↦ |(W + B) x| * ‖h1ToL2 u x‖ ^ 2) MeasureTheory.volume := by
    simpa [ENNReal.toReal_ofNat, Real.rpow_ofNat, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (potSqrt_nonneg _ _), mul_pow, potSqrt_sq] using
      (memLp_potSqrt_mul_h1ToL2 hV u).integrable_norm_rpow
        two_ne_zero ENNReal.ofNat_ne_top
  have hW_lint := lintegral_rollnik_mul_h1ToL2_le hW hμ u
  have hW_int : Integrable (fun x : R3 ↦ |W x| * ‖h1ToL2 u x‖ ^ 2) MeasureTheory.volume := by
    refine ⟨((hW.aestronglyMeasurable.norm).mul
      ((Lp.aestronglyMeasurable (h1ToL2 u)).norm.pow 2)), ?_⟩
    rw [HasFiniteIntegral]
    refine (lintegral_congr_ae (ae_of_all _ fun x ↦ ?_)).trans_lt
      (hW_lint.trans_lt ENNReal.ofReal_lt_top)
    rw [← ofReal_norm, Real.norm_of_nonneg (by positivity)]
  have hW_le : (∫ x : R3, |W x| * ‖h1ToL2 u x‖ ^ 2) ≤
      a * ((freeDirichletForm u u).re + μ * ‖h1ToL2 u‖ ^ 2) := by
    have hl := ENNReal.toReal_mono ENNReal.ofReal_ne_top hW_lint
    rw [← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ by positivity)
      hW_int.aestronglyMeasurable, ENNReal.toReal_ofReal
      (mul_nonneg (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)
        (add_nonneg (freeDirichletForm_re_nonneg u) (by positivity)))] at hl
    exact hl.trans (mul_le_mul_of_nonneg_right hCμ.le
      (add_nonneg (freeDirichletForm_re_nonneg u) (by positivity)))
  have hM_int : Integrable (fun x : R3 ↦ M * ‖h1ToL2 u x‖ ^ 2) MeasureTheory.volume := by
    have h2 := (Lp.memLp (h1ToL2 u)).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
    simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat] at h2
    exact h2.const_mul M
  have hM_eq : (∫ x : R3, M * ‖h1ToL2 u x‖ ^ 2) = M * ‖h1ToL2 u‖ ^ 2 := by
    rw [integral_const_mul]; congr 1
    have hto : (Lp.memLp (h1ToL2 u)).toLp (h1ToL2 u) = h1ToL2 u :=
      Lp.ext (Lp.memLp (h1ToL2 u)).coeFn_toLp
    have hsq := MeasureTheory.MemLp.norm_toLp_sq (Lp.memLp (h1ToL2 u))
    rw [hto] at hsq; exact hsq.symm
  calc (∫ x : R3, |(W + B) x| * ‖h1ToL2 u x‖ ^ 2)
      ≤ ∫ x : R3, (|W x| * ‖h1ToL2 u x‖ ^ 2 + M * ‖h1ToL2 u x‖ ^ 2) :=
        integral_mono_ae hint_WB (hW_int.add hM_int) (hB_ae.mono fun x hx ↦ by
          dsimp only [Pi.add_apply]; rw [← add_mul]
          exact mul_le_mul_of_nonneg_right (by linarith [abs_add_le (W x) (B x)]) (sq_nonneg _))
    _ = (∫ x : R3, |W x| * ‖h1ToL2 u x‖ ^ 2) + ∫ x : R3, M * ‖h1ToL2 u x‖ ^ 2 :=
        integral_add hW_int hM_int
    _ ≤ a * ((freeDirichletForm u u).re + μ * ‖h1ToL2 u‖ ^ 2) + M * ‖h1ToL2 u‖ ^ 2 := by
        rw [hM_eq]; linarith
    _ = a * (freeDirichletForm u u).re + (a * μ + M) * ‖h1ToL2 u‖ ^ 2 := by ring

theorem h1_energy_eq_norm_sq (u : H1R3) :
    (freeDirichletForm u u).re + ‖h1ToL2 u‖ ^ 2 = ‖u‖ ^ 2 := by
  rw [freeDirichletForm_apply, MagneticSchrodinger.magneticForm_self, Complex.ofReal_re,
    norm_h1ToL2, MagneticSchrodinger.norm_complexW12_sq_eq_toLp_add_magneticEnergy_zero, add_comm]

/-- Continuous linear map `u ↦ |V|^{1/2} u` from `H¹(ℝ³)` to `L²(ℝ³)` for `V ∈ ℛ + L^∞`. -/
def potSqrtCLM (V : R3 → ℝ) (hV : MemRollnikPlusLInfty V) : H1R3 →L[ℂ] L2R3 :=
  (potSqrtLinear V hV).mkContinuous
    (Real.sqrt (1 + (exists_potSqrtLinear_form_bound hV one_pos).choose)) fun u ↦ by
      set c := (exists_potSqrtLinear_form_bound hV one_pos).choose
      have hc := (exists_potSqrtLinear_form_bound hV one_pos).choose_spec
      have hbd : ‖potSqrtLinear V hV u‖ ^ 2 ≤ (1 + c) * ‖u‖ ^ 2 := by
        have h1 := hc.2 u
        have h2 := h1_energy_eq_norm_sq u
        nlinarith [freeDirichletForm_re_nonneg u, sq_nonneg ‖h1ToL2 u‖, hc.1]
      exact (abs_le_of_sq_le_sq'
        (hbd.trans_eq (by rw [mul_pow, Real.sq_sqrt (by linarith [hc.1])]))
        (by positivity)).2

/-- Continuous linear map `u ↦ sign(V) |V|^{1/2} u` from `H¹(ℝ³)` to `L²(ℝ³)`. -/
def potSignedSqrtCLM (V : R3 → ℝ) (hV : MemRollnikPlusLInfty V) : H1R3 →L[ℂ] L2R3 :=
  (potSignedSqrtLinear V hV).mkContinuous ‖potSqrtCLM V hV‖ fun u ↦ by
    rw [norm_potSignedSqrtLinear_eq]
    exact (potSqrtCLM V hV).le_opNorm u

theorem coeFn_potSqrtCLM {V : R3 → ℝ} (hV : MemRollnikPlusLInfty V) (u : H1R3) :
    (potSqrtCLM V hV u : R3 → ℂ) =ᵐ[MeasureTheory.volume]
      fun x ↦ (potSqrt V x : ℂ) * h1ToL2 u x :=
  (memLp_potSqrt_mul_h1ToL2 hV u).coeFn_toLp

theorem coeFn_potSignedSqrtCLM {V : R3 → ℝ} (hV : MemRollnikPlusLInfty V) (u : H1R3) :
    (potSignedSqrtCLM V hV u : R3 → ℂ) =ᵐ[MeasureTheory.volume]
      fun x ↦ (potSignedSqrt V x : ℂ) * h1ToL2 u x :=
  (memLp_potSignedSqrt_mul_h1ToL2 hV u).coeFn_toLp

@[simp] theorem norm_potSignedSqrtCLM_apply {V : R3 → ℝ} (hV : MemRollnikPlusLInfty V) (u : H1R3) :
    ‖potSignedSqrtCLM V hV u‖ = ‖potSqrtCLM V hV u‖ :=
  norm_potSignedSqrtLinear_eq hV u

theorem norm_potSqrtCLM_sq {V : R3 → ℝ} (hV : MemRollnikPlusLInfty V) (u : H1R3) :
    ‖potSqrtCLM V hV u‖ ^ 2 = ∫ x : R3, |V x| * ‖h1ToL2 u x‖ ^ 2 :=
  norm_potSqrtLinear_sq_eq hV u

theorem norm_potSqrtCLM_sq_le_of_memRealRollnik {W : R3 → ℝ} (hW : MemRealRollnik W)
    {μ : ℝ} (hμ : 0 < μ) (u : H1R3) :
    ‖potSqrtCLM W hW.memRollnikPlusLInfty u‖ ^ 2 ≤
      (posBirmanSchwingerOp W hW μ hμ.le).hilbertSchmidtNorm *
        ((freeDirichletForm u u).re + μ * ‖h1ToL2 u‖ ^ 2) := by
  rw [norm_potSqrtCLM_sq]
  have hl := ENNReal.toReal_mono ENNReal.ofReal_ne_top (lintegral_rollnik_mul_h1ToL2_le hW hμ u)
  have hint : Integrable (fun x : R3 ↦ |W x| * ‖h1ToL2 u x‖ ^ 2) MeasureTheory.volume := by
    simpa [ENNReal.toReal_ofNat, Real.rpow_ofNat, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (potSqrt_nonneg W _), mul_pow, potSqrt_sq] using
      (memLp_potSqrt_mul_h1ToL2 hW.memRollnikPlusLInfty u).integrable_norm_rpow
        two_ne_zero ENNReal.ofNat_ne_top
  rwa [← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ by positivity)
    hint.aestronglyMeasurable, ENNReal.toReal_ofReal
      (mul_nonneg (ContinuousLinearMap.hilbertSchmidtNorm_nonneg _)
        (add_nonneg (freeDirichletForm_re_nonneg u) (by positivity)))] at hl

/-- Infinitesimal `H¹(ℝ³)` relative form bound for `potSqrtCLM V hV` (`V ∈ ℛ + L^∞`). -/
theorem exists_potSqrtCLM_norm_sq_le {V : R3 → ℝ} (hV : MemRollnikPlusLInfty V)
    {a : ℝ} (ha : 0 < a) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ u : H1R3,
      ‖potSqrtCLM V hV u‖ ^ 2 ≤ a * (freeDirichletForm u u).re + c * ‖h1ToL2 u‖ ^ 2 :=
  exists_potSqrtLinear_form_bound hV ha

/-- Potential sesquilinear form `q_V(u, w) = ∫ V(x) conj(u(x)) w(x) dx` on `H¹(ℝ³)`. -/
def potentialForm (V : R3 → ℝ) (hV : MemRollnikPlusLInfty V) : H1R3 →L⋆[ℂ] H1R3 →L[ℂ] ℂ :=
  (ContinuousLinearMap.toSesqForm (potSignedSqrtCLM V hV)).comp (potSqrtCLM V hV)

@[simp] theorem potentialForm_apply {V : R3 → ℝ} (hV : MemRollnikPlusLInfty V) (u w : H1R3) :
    potentialForm V hV u w = ⟪potSqrtCLM V hV u, potSignedSqrtCLM V hV w⟫_ℂ := by
  rw [potentialForm, ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSesqForm_apply_coe,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply]

theorem potentialForm_eq_integral {V : R3 → ℝ} (hV : MemRollnikPlusLInfty V) (u w : H1R3) :
    potentialForm V hV u w = ∫ x : R3, (V x : ℂ) * conj (h1ToL2 u x) * h1ToL2 w x := by
  rw [potentialForm_apply, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_potSqrtCLM hV u, coeFn_potSignedSqrtCLM hV w] with x hu hw
  rw [hu, hw, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  have hV_eq : (potSqrt V x : ℂ) * (potSignedSqrt V x : ℂ) = (V x : ℂ) := by
    rw [← Complex.ofReal_mul, potSqrt_mul_potSignedSqrt]
  calc ((potSignedSqrt V x : ℂ) * h1ToL2 w x) * ((potSqrt V x : ℂ) * conj (h1ToL2 u x))
      = ((potSqrt V x : ℂ) * (potSignedSqrt V x : ℂ)) * conj (h1ToL2 u x) * h1ToL2 w x := by ring
    _ = (V x : ℂ) * conj (h1ToL2 u x) * h1ToL2 w x := by rw [hV_eq]

theorem potentialForm_herm {V : R3 → ℝ} (hV : MemRollnikPlusLInfty V) (u w : H1R3) :
    conj (potentialForm V hV u w) = potentialForm V hV w u := by
  rw [potentialForm_eq_integral, potentialForm_eq_integral, ← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [map_mul, map_mul, Complex.conj_ofReal, RCLike.conj_conj]; ring

theorem abs_potentialForm_re_le {V : R3 → ℝ} (hV : MemRollnikPlusLInfty V) (u : H1R3) :
    |(potentialForm V hV u u).re| ≤ ‖potSqrtCLM V hV u‖ ^ 2 := by
  calc |(potentialForm V hV u u).re|
      ≤ ‖potentialForm V hV u u‖ := Complex.abs_re_le_norm _
    _ = ‖⟪potSqrtCLM V hV u, potSignedSqrtCLM V hV u⟫_ℂ‖ := by rw [potentialForm_apply]
    _ ≤ ‖potSqrtCLM V hV u‖ * ‖potSignedSqrtCLM V hV u‖ := norm_inner_le_norm _ _
    _ = ‖potSqrtCLM V hV u‖ ^ 2 := by rw [norm_potSignedSqrtCLM_apply, sq]

theorem potentialForm_re_eq_integral {V : R3 → ℝ} (hV : MemRollnikPlusLInfty V) (u : H1R3) :
    (potentialForm V hV u u).re = ∫ x : R3, V x * ‖h1ToL2 u x‖ ^ 2 := by
  have hint : Integrable (fun x : R3 ↦ (V x : ℂ) * conj (h1ToL2 u x) * h1ToL2 u x)
      MeasureTheory.volume := by
    refine (L2.integrable_inner (potSqrtCLM V hV u) (potSignedSqrtCLM V hV u)).congr ?_
    filter_upwards [coeFn_potSqrtCLM hV u, coeFn_potSignedSqrtCLM hV u] with x hu hw
    rw [hu, hw, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
    have hV_eq : (potSqrt V x : ℂ) * (potSignedSqrt V x : ℂ) = (V x : ℂ) := by
      rw [← Complex.ofReal_mul, potSqrt_mul_potSignedSqrt]
    calc ((potSignedSqrt V x : ℂ) * h1ToL2 u x) * ((potSqrt V x : ℂ) * conj (h1ToL2 u x))
        = ((potSqrt V x : ℂ) * (potSignedSqrt V x : ℂ)) * conj (h1ToL2 u x) * h1ToL2 u x := by
            ring
      _ = (V x : ℂ) * conj (h1ToL2 u x) * h1ToL2 u x := by rw [hV_eq]
  rw [potentialForm_eq_integral, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [Complex.reCLM_apply]
  rw [mul_assoc, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Total KLMN Schrödinger sesquilinear form `q₀ + q_V` on `H¹(ℝ³)`. -/
@[expose] def schrodingerForm (V : R3 → ℝ) (hV : MemRollnikPlusLInfty V) :
    H1R3 →L⋆[ℂ] H1R3 →L[ℂ] ℂ :=
  freeDirichletForm + potentialForm V hV

theorem schrodingerForm_def (V : R3 → ℝ) (hV : MemRollnikPlusLInfty V) :
    schrodingerForm V hV = freeDirichletForm + potentialForm V hV :=
  rfl

@[simp] theorem schrodingerForm_apply (V : R3 → ℝ) (hV : MemRollnikPlusLInfty V) (u w : H1R3) :
    schrodingerForm V hV u w = freeDirichletForm u w + potentialForm V hV u w :=
  rfl

theorem schrodingerForm_herm {V : R3 → ℝ} (hV : MemRollnikPlusLInfty V) (u w : H1R3) :
    conj (schrodingerForm V hV u w) = schrodingerForm V hV w u := by
  simp only [schrodingerForm_apply, map_add, freeDirichletForm_herm, potentialForm_herm]

/-- KLMN form-sum Schrödinger operator `H_V = -\Delta + V` on `L²(ℝ³)`. -/
@[expose] def schrodingerFormOp (V : R3 → ℝ) (hV : MemRollnikPlusLInfty V) : L2R3 →ₗ.[ℂ] L2R3 :=
  MagneticSchrodinger.formOperator h1ToL2 (schrodingerForm V hV) h1ToL2_injective denseRange_h1ToL2

theorem schrodingerFormOp_def (V : R3 → ℝ) (hV : MemRollnikPlusLInfty V) :
    schrodingerFormOp V hV = MagneticSchrodinger.formOperator h1ToL2 (schrodingerForm V hV)
      h1ToL2_injective denseRange_h1ToL2 :=
  rfl

theorem schrodingerFormOp_zero :
    schrodingerFormOp 0 memRollnikPlusLInfty_zero = freeNegLaplacian := by
  have hp0 : potentialForm 0 memRollnikPlusLInfty_zero = 0 := by
    ext u w; rw [potentialForm_eq_integral]; simp
  rw [freeNegLaplacian_eq_formOperator, schrodingerFormOp, schrodingerForm, hp0, add_zero]

theorem exists_shiftedForm_schrodingerForm_coercive {V : R3 → ℝ} (hV : MemRollnikPlusLInfty V) :
    ∃ c : ℝ, 0 ≤ c ∧ (schrodingerFormOp V hV).HasLowerBound (-c) ∧
      ∀ μ : ℝ, 1 / 2 + c ≤ μ →
        (MagneticSchrodinger.shiftedForm h1ToL2 (schrodingerForm V hV) μ).IsSesqCoercive := by
  obtain ⟨c, hc0, hbd⟩ := exists_potSqrtCLM_norm_sq_le hV (a := 1 / 2) (by norm_num)
  have hq0_coer := MagneticSchrodinger.isSesqCoercive_shiftedForm freeDirichletForm_re_nonneg
    freeDirichletForm_shift_coercive one_pos
  have habs (u : H1R3) : |(potentialForm V hV u u).re| ≤
      (1 / 2 : ℝ) * (freeDirichletForm u u).re + c * ‖h1ToL2 u‖ ^ 2 :=
    (abs_potentialForm_re_le hV u).trans (hbd u)
  have hklmn := MagneticSchrodinger.isSelfAdjoint_formOperator_add_of_abs_re_le
    h1ToL2_injective denseRange_h1ToL2 freeDirichletForm_herm (potentialForm_herm hV)
    (γ := 0) (fun u ↦ by simpa using freeDirichletForm_re_nonneg u) hq0_coer
    (by norm_num : (1 / 2 : ℝ) < 1) habs
  refine ⟨c, hc0, ?_, fun μ hμ ↦ ?_⟩
  · rw [schrodingerFormOp, schrodingerForm]; simpa using hklmn.2
  · exact MagneticSchrodinger.isSesqCoercive_shiftedForm_add_of_abs_re_le hq0_coer
      (by norm_num : (1 / 2 : ℝ) < 1) habs (by linarith)

/-- Self-adjointness of `schrodingerFormOp V hV` (`H_V = -\Delta + V`) on `L²(ℝ³)`. -/
theorem isSelfAdjoint_schrodingerFormOp {V : R3 → ℝ} (hV : MemRollnikPlusLInfty V) :
    IsSelfAdjoint (schrodingerFormOp V hV) := by
  obtain ⟨c, _, _, hcoer⟩ := exists_shiftedForm_schrodingerForm_coercive hV
  exact MagneticSchrodinger.isSelfAdjoint_formOperator_of_semibounded
    h1ToL2_injective denseRange_h1ToL2 (schrodingerForm_herm hV) (hcoer (1 / 2 + c) le_rfl)

theorem isSesqCoercive_shiftedForm_schrodingerForm_of_ae_nonneg {V : R3 → ℝ}
    (hV : MemRollnikPlusLInfty V) (hV_nn : 0 ≤ᵐ[MeasureTheory.volume] V)
    {lam : ℝ} (hlam : 0 < lam) :
    (MagneticSchrodinger.shiftedForm h1ToL2 (schrodingerForm V hV) lam).IsSesqCoercive := by
  have hq_nn (u : H1R3) : 0 ≤ (schrodingerForm V hV u u).re := by
    simp only [schrodingerForm, add_apply, Complex.add_re, potentialForm_re_eq_integral]
    exact add_nonneg (freeDirichletForm_re_nonneg u)
      (integral_nonneg_of_ae (hV_nn.mono fun x (hx : 0 ≤ V x) ↦ mul_nonneg hx (sq_nonneg _)))
  have hq_shift : ∃ α > 0, ∀ u : H1R3, α * ‖u‖ ^ 2 ≤
      (schrodingerForm V hV u u).re + ‖h1ToL2 u‖ ^ 2 := by
    refine ⟨1, one_pos, fun u ↦ ?_⟩
    rw [one_mul, ← h1_energy_eq_norm_sq u]
    simp only [schrodingerForm, add_apply, Complex.add_re, potentialForm_re_eq_integral]
    have hint_nn : 0 ≤ ∫ x : R3, V x * ‖h1ToL2 u x‖ ^ 2 :=
      integral_nonneg_of_ae (hV_nn.mono fun x (hx : 0 ≤ V x) ↦ mul_nonneg hx (sq_nonneg _))
    linarith
  exact MagneticSchrodinger.isSesqCoercive_shiftedForm hq_nn hq_shift hlam

theorem isNonnegative_schrodingerFormOp_of_ae_nonneg {V : R3 → ℝ} (hV : MemRollnikPlusLInfty V)
    (hV_nn : 0 ≤ᵐ[MeasureTheory.volume] V) :
    (schrodingerFormOp V hV).IsNonnegative :=
  MagneticSchrodinger.formOperator_nonneg h1ToL2_injective denseRange_h1ToL2 fun u ↦ by
    simp only [schrodingerForm, add_apply, Complex.add_re, potentialForm_re_eq_integral]
    exact add_nonneg (freeDirichletForm_re_nonneg u)
      (integral_nonneg_of_ae (hV_nn.mono fun x (hx : 0 ≤ V x) ↦ mul_nonneg hx (sq_nonneg _)))

theorem neg_ofReal_mem_resolventSet_schrodingerFormOp_of_ae_nonneg {V : R3 → ℝ}
    (hV : MemRollnikPlusLInfty V) (hV_nn : 0 ≤ᵐ[MeasureTheory.volume] V)
    {lam : ℝ} (hlam : 0 < lam) :
    -(lam : ℂ) ∈ (schrodingerFormOp V hV).resolventSet :=
  MagneticSchrodinger.neg_ofReal_mem_resolventSet_formOperator h1ToL2_injective denseRange_h1ToL2
    (schrodingerForm_herm hV)
    (isSesqCoercive_shiftedForm_schrodingerForm_of_ae_nonneg hV hV_nn hlam)

/-- Shrinking Schrödinger Hamiltonian `H_ε = -\Delta + V_ε` on `L²(ℝ³)`. -/
@[expose] def scaledSchrodingerOp (η : ℝ → ℝ) (σ : ℝ) (V : R3 → ℝ) (hV : MemRollnikPlusLInfty V)
    (ε : ℝ) (hε : 0 < ε) : L2R3 →ₗ.[ℂ] L2R3 :=
  schrodingerFormOp (scaledPotential η σ V ε) (memRollnikPlusLInfty_scaledPotential hV η σ hε)

theorem scaledSchrodingerOp_def (η : ℝ → ℝ) (σ : ℝ) (V : R3 → ℝ) (hV : MemRollnikPlusLInfty V)
    (ε : ℝ) (hε : 0 < ε) :
    scaledSchrodingerOp η σ V hV ε hε =
      schrodingerFormOp (scaledPotential η σ V ε)
        (memRollnikPlusLInfty_scaledPotential hV η σ hε) :=
  rfl

theorem isSelfAdjoint_scaledSchrodingerOp (η : ℝ → ℝ) (σ : ℝ) {V : R3 → ℝ}
    (hV : MemRollnikPlusLInfty V) {ε : ℝ} (hε : 0 < ε) :
    IsSelfAdjoint (scaledSchrodingerOp η σ V hV ε hε) :=
  isSelfAdjoint_schrodingerFormOp (memRollnikPlusLInfty_scaledPotential hV η σ hε)

/-- **Kato form-order resolvent monotonicity**: if `0 ≤ V₁ ≤ V₂` a.e. on `ℝ³` and `lam > 0`, then
`(⟪F, (H_{V₂} + lam)⁻¹ F⟫_ℂ).re ≤ (⟪F, (H_{V₁} + lam)⁻¹ F⟫_ℂ).re`. -/
theorem re_inner_neg_resolvent_schrodingerFormOp_mono {V₁ V₂ : R3 → ℝ}
    (hV₁ : MemRollnikPlusLInfty V₁) (hV₂ : MemRollnikPlusLInfty V₂)
    (hV₁_nn : 0 ≤ᵐ[MeasureTheory.volume] V₁) (hle : V₁ ≤ᵐ[MeasureTheory.volume] V₂)
    {lam : ℝ} (hlam : 0 < lam) (F : L2R3) :
    (⟪F, (-(schrodingerFormOp V₂ hV₂).resolvent (-(lam : ℂ))) F⟫_ℂ).re ≤
      (⟪F, (-(schrodingerFormOp V₁ hV₁).resolvent (-(lam : ℂ))) F⟫_ℂ).re := by
  have hV₂_nn : 0 ≤ᵐ[MeasureTheory.volume] V₂ := hV₁_nn.mp (hle.mono fun _ h12 h1 ↦ h1.trans h12)
  set q₁ := MagneticSchrodinger.shiftedForm h1ToL2 (schrodingerForm V₁ hV₁) lam
  set q₂ := MagneticSchrodinger.shiftedForm h1ToL2 (schrodingerForm V₂ hV₂) lam
  have hh₁ := MagneticSchrodinger.shiftedForm_herm (ι := h1ToL2) (schrodingerForm_herm hV₁) lam
  have hh₂ := MagneticSchrodinger.shiftedForm_herm (ι := h1ToL2) (schrodingerForm_herm hV₂) lam
  have hc₁ := isSesqCoercive_shiftedForm_schrodingerForm_of_ae_nonneg hV₁ hV₁_nn hlam
  have hc₂ := isSesqCoercive_shiftedForm_schrodingerForm_of_ae_nonneg hV₂ hV₂_nn hlam
  rw [schrodingerFormOp, schrodingerFormOp,
      MagneticSchrodinger.resolvent_formOperator_neg_of_shiftedForm_coercive
        h1ToL2_injective denseRange_h1ToL2 (schrodingerForm_herm hV₁) hc₁,
      MagneticSchrodinger.resolvent_formOperator_neg_of_shiftedForm_coercive
        h1ToL2_injective denseRange_h1ToL2 (schrodingerForm_herm hV₂) hc₂,
      neg_neg, neg_neg, MagneticSchrodinger.inner_formInv_eq hh₁ hc₁,
      MagneticSchrodinger.inner_formInv_eq hh₂ hc₂]
  set u₁ := MagneticSchrodinger.formInvV h1ToL2 q₁ hh₁ hc₁ F
  set u₂ := MagneticSchrodinger.formInvV h1ToL2 q₂ hh₂ hc₂ F
  have hpair : q₁ u₂ u₁ = q₂ u₂ u₂ := by
    rw [MagneticSchrodinger.apply_formInvV hh₁ hc₁ F u₂,
      MagneticSchrodinger.apply_formInvV hh₂ hc₂ F u₂]
  have hq₁_le_q₂ (u : H1R3) : (q₁ u u).re ≤ (q₂ u u).re := by
    simp only [q₁, q₂, MagneticSchrodinger.shiftedForm_apply, schrodingerForm, add_apply,
      Complex.add_re, potentialForm_re_eq_integral]
    have hint₁ : Integrable (fun x : R3 ↦ V₁ x * ‖h1ToL2 u x‖ ^ 2) MeasureTheory.volume := by
      refine ((memLp_potSqrt_mul_h1ToL2 hV₁ u).integrable_norm_rpow
        two_ne_zero ENNReal.ofNat_ne_top).congr (hV₁_nn.mono fun x (hx : 0 ≤ V₁ x) ↦ ?_)
      simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (potSqrt_nonneg V₁ x), mul_pow, potSqrt_sq, abs_of_nonneg hx]
    have hint₂ : Integrable (fun x : R3 ↦ V₂ x * ‖h1ToL2 u x‖ ^ 2) MeasureTheory.volume := by
      refine ((memLp_potSqrt_mul_h1ToL2 hV₂ u).integrable_norm_rpow
        two_ne_zero ENNReal.ofNat_ne_top).congr (hV₂_nn.mono fun x (hx : 0 ≤ V₂ x) ↦ ?_)
      simp only [ENNReal.toReal_ofNat, Real.rpow_ofNat, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (potSqrt_nonneg V₂ x), mul_pow, potSqrt_sq, abs_of_nonneg hx]
    linarith [integral_mono_ae hint₁ hint₂
      (hle.mono fun x hx ↦ mul_le_mul_of_nonneg_right hx (sq_nonneg _))]
  have hq₁_nn (u : H1R3) : 0 ≤ (q₁ u u).re := by
    simpa only [RCLike.re_to_complex] using hc₁.re_apply_self_nonneg u
  have hq₂_nn (u : H1R3) : 0 ≤ (q₂ u u).re := by
    simpa only [RCLike.re_to_complex] using hc₂.re_apply_self_nonneg u
  have hcs := re_apply_sq_le_mul_sesq hh₁ hq₁_nn u₂ u₁
  rw [hpair] at hcs
  have hsq : ((q₂ u₂ u₂).re) ^ 2 ≤ (q₂ u₂ u₂).re * (q₁ u₁ u₁).re :=
    hcs.trans (mul_le_mul_of_nonneg_right (hq₁_le_q₂ u₂) (hq₁_nn u₁))
  rcases (hq₂_nn u₂).eq_or_lt with h0 | hpos
  · rw [← h0]; exact hq₁_nn u₁
  · nlinarith

theorem norm_neg_resolvent_schrodingerFormOp_sub_sq_le_of_ae_le {V₁ V₂ : R3 → ℝ}
    (hV₁ : MemRollnikPlusLInfty V₁) (hV₂ : MemRollnikPlusLInfty V₂)
    (hV₁_nn : 0 ≤ᵐ[MeasureTheory.volume] V₁) (hle : V₁ ≤ᵐ[MeasureTheory.volume] V₂)
    {lam : ℝ} (hlam : 0 < lam) (F : L2R3) :
    ‖((-(schrodingerFormOp V₁ hV₁).resolvent (-(lam : ℂ))) -
        (-(schrodingerFormOp V₂ hV₂).resolvent (-(lam : ℂ)))) F‖ ^ 2 ≤
      (2 / lam) *
        (⟪F, ((-(schrodingerFormOp V₁ hV₁).resolvent (-(lam : ℂ))) -
          (-(schrodingerFormOp V₂ hV₂).resolvent (-(lam : ℂ)))) F⟫_ℂ).re := by
  have hV₂_nn : 0 ≤ᵐ[MeasureTheory.volume] V₂ := hV₁_nn.mp (hle.mono fun _ h12 h1 ↦ h1.trans h12)
  have hc₁ := isSesqCoercive_shiftedForm_schrodingerForm_of_ae_nonneg hV₁ hV₁_nn hlam
  have hc₂ := isSesqCoercive_shiftedForm_schrodingerForm_of_ae_nonneg hV₂ hV₂_nn hlam
  set R₁ := -(schrodingerFormOp V₁ hV₁).resolvent (-(lam : ℂ))
  set R₂ := -(schrodingerFormOp V₂ hV₂).resolvent (-(lam : ℂ))
  set D := R₁ - R₂
  have hR₁_eq : R₁ = MagneticSchrodinger.formInv h1ToL2 _
      (MagneticSchrodinger.shiftedForm_herm (ι := h1ToL2) (schrodingerForm_herm hV₁) lam) hc₁ := by
    simp only [R₁, schrodingerFormOp,
      MagneticSchrodinger.resolvent_formOperator_neg_of_shiftedForm_coercive
        h1ToL2_injective denseRange_h1ToL2 (schrodingerForm_herm hV₁) hc₁, neg_neg]
  have hR₂_eq : R₂ = MagneticSchrodinger.formInv h1ToL2 _
      (MagneticSchrodinger.shiftedForm_herm (ι := h1ToL2) (schrodingerForm_herm hV₂) lam) hc₂ := by
    simp only [R₂, schrodingerFormOp,
      MagneticSchrodinger.resolvent_formOperator_neg_of_shiftedForm_coercive
        h1ToL2_injective denseRange_h1ToL2 (schrodingerForm_herm hV₂) hc₂, neg_neg]
  have hR₁_norm : ‖R₁‖ ≤ lam⁻¹ := by
    rw [hR₁_eq]
    refine MagneticSchrodinger.norm_formInv_le _ hc₁ hlam fun u ↦ ?_
    rw [MagneticSchrodinger.shiftedForm_apply, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    simp only [schrodingerForm, add_apply, Complex.add_re, potentialForm_re_eq_integral]
    have h1 : (⟪h1ToL2 u, h1ToL2 u⟫_ℂ).re = ‖h1ToL2 u‖ ^ 2 := by
      simpa only [RCLike.re_to_complex] using
        (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (h1ToL2 u)).symm
    have h2 : 0 ≤ ∫ x : R3, V₁ x * ‖h1ToL2 u x‖ ^ 2 :=
      integral_nonneg_of_ae (hV₁_nn.mono fun x (hx : 0 ≤ V₁ x) ↦ mul_nonneg hx (sq_nonneg _))
    rw [h1]
    linarith [freeDirichletForm_re_nonneg u]
  have hR₂_norm : ‖R₂‖ ≤ lam⁻¹ := by
    rw [hR₂_eq]
    refine MagneticSchrodinger.norm_formInv_le _ hc₂ hlam fun u ↦ ?_
    rw [MagneticSchrodinger.shiftedForm_apply, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    simp only [schrodingerForm, add_apply, Complex.add_re, potentialForm_re_eq_integral]
    have h1 : (⟪h1ToL2 u, h1ToL2 u⟫_ℂ).re = ‖h1ToL2 u‖ ^ 2 := by
      simpa only [RCLike.re_to_complex] using
        (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (h1ToL2 u)).symm
    have h2 : 0 ≤ ∫ x : R3, V₂ x * ‖h1ToL2 u x‖ ^ 2 :=
      integral_nonneg_of_ae (hV₂_nn.mono fun x (hx : 0 ≤ V₂ x) ↦ mul_nonneg hx (sq_nonneg _))
    rw [h1]
    linarith [freeDirichletForm_re_nonneg u]
  have hD_norm : ‖D‖ ≤ 2 / lam :=
    (norm_sub_le R₁ R₂).trans ((add_le_add hR₁_norm hR₂_norm).trans_eq (by ring))
  have hD_sym (x y : L2R3) : ⟪D x, y⟫_ℂ = ⟪x, D y⟫_ℂ := by
    rw [sub_apply, sub_apply, inner_sub_left, inner_sub_right, hR₁_eq, hR₂_eq]
    exact congrArg₂ Sub.sub
      (MagneticSchrodinger.formInv_isSymmetric _ hc₁ x y)
      (MagneticSchrodinger.formInv_isSymmetric _ hc₂ x y)
  let b : L2R3 →L⋆[ℂ] L2R3 →L[ℂ] ℂ := (ContinuousLinearMap.toSesqForm D).comp
    (ContinuousLinearMap.id ℂ L2R3)
  have hb_apply (x y : L2R3) : b x y = ⟪x, D y⟫_ℂ := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSesqForm_apply_coe,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
  have hb_herm (x y : L2R3) : conj (b x y) = b y x := by
    rw [hb_apply, hb_apply, inner_conj_symm, hD_sym]
  have hb_nn (x : L2R3) : 0 ≤ (b x x).re := by
    rw [hb_apply, sub_apply, inner_sub_right, Complex.sub_re, sub_nonneg]
    exact re_inner_neg_resolvent_schrodingerFormOp_mono hV₁ hV₂ hV₁_nn hle hlam x
  have hcs := re_apply_sq_le_mul_sesq hb_herm hb_nn F (D F)
  have h1 : (b F (D F)).re = ‖D F‖ ^ 2 := by
    rw [hb_apply, ← hD_sym F (D F)]
    simpa only [RCLike.re_to_complex] using
      (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (D F)).symm
  have h2 : (b (D F) (D F)).re ≤ (2 / lam) * ‖D F‖ ^ 2 := by
    calc (b (D F) (D F)).re ≤ ‖b (D F) (D F)‖ := Complex.re_le_norm _
      _ = ‖⟪D F, D (D F)⟫_ℂ‖ := by rw [hb_apply]
      _ ≤ ‖D F‖ * ‖D (D F)‖ := norm_inner_le_norm _ _
      _ ≤ ‖D F‖ * (‖D‖ * ‖D F‖) :=
          mul_le_mul_of_nonneg_left (D.le_opNorm (D F)) (norm_nonneg _)
      _ ≤ ‖D F‖ * ((2 / lam) * ‖D F‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hD_norm (norm_nonneg _)) (norm_nonneg _)
      _ = (2 / lam) * ‖D F‖ ^ 2 := by ring
  rw [h1] at hcs
  have h3 : (‖D F‖ ^ 2) ^ 2 ≤ (b F F).re * ((2 / lam) * ‖D F‖ ^ 2) :=
    hcs.trans (mul_le_mul_of_nonneg_left h2 (hb_nn F))
  rw [← hb_apply F F]
  rcases (sq_nonneg ‖D F‖).eq_or_lt with h0 | hpos
  · rw [← h0]; exact mul_nonneg (by positivity) (hb_nn F)
  · nlinarith

end Papers.arxiv_2209_07207
