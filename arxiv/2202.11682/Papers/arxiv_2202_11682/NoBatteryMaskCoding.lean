module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Omur Ozel, Aylin Yener, Sennur Ulukus,
"State Amplification and Masking While Timely Updating", arXiv:2202.11682 (v1),
https://arxiv.org/abs/2202.11682. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import Papers.arxiv_2202_11682.NoBatteryRandCoding

import PaperLib.InformationTheory.ChannelCapacity.CausalStateFactorization
import PaperLib.InformationTheory.ChannelCapacity.CausalStateMasking
import PaperLib.InformationTheory.Entropy.Typicality
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Zero-Battery State Masking Operational Achievability and Peak-AoI Coding

Operational coding theorems for zero-battery ($B_{\max} = 0$) state masking in Section IV of
Omur Ozel, Aylin Yener, and Sennur Ulukus, *"State Amplification and Masking While Timely
Updating"* (`arXiv:2202.11682v1`):

1. **Zero-battery randomized and deterministic block code lifts** (`mkZeroBatteryRandCode`,
   `mkZeroBatteryDetCode`) from effective channel encoders `enc_U : Fin M → (Fin N → Bool)` and
   decoders `dec_U : (Fin N → Bool) → Fin M`.
2. **Randomized zero-battery masking achievability** (`isZeroBatteryMaskAchievable_of_randParams`)
   and **peak-AoI-constrained randomized masking achievability**
   (`isZeroBatteryPeakMaskAchievable_of_randParams`).
3. **Deterministic operational characterizations for Eq. (18)**
   (`isZeroBatteryDetMaskAchievable_imp`, `isZeroBatteryDetMaskAchievable_iff`,
   `isZeroBatteryDetPeakMaskAchievable_imp_ioc`, `isZeroBatteryDetPeakMaskAchievable_iff`).

All proofs use standard Lean axioms only.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter Set MeasureTheory

namespace Papers.arxiv_2202_11682

/-! ### 1. Zero-Battery Code Lifts and Marginal Bridges -/

section CodeLiftsAndMarginals

/-- Randomized zero-battery causal block code lifting `(enc_U, dec_U)` by sampling i.i.d.
`Bernoulli(α₁)` coins as private randomness `k` and sending `k t && enc_U m t && s t`. -/
def mkZeroBatteryRandCode {N M : ℕ} (enc_U : Fin M → (Fin N → Bool))
    (dec_U : (Fin N → Bool) → Fin M) (α₁ : ℝ) :
    InfBatteryBlockCode N M (Fintype.card (Fin N → Bool)) :=
  let eF := Fintype.equivFin (Fin N → Bool)
  { pK := (PMF.pi fun _ : Fin N ↦ InformationTheory.bernoulliPMF α₁).map eF
    encoder := fun t m k h ↦ eF.symm k t && enc_U m t && h ⟨t.1, Nat.lt_succ_self t.1⟩
    decoder := dec_U }

/-- Definitional unfolding of `mkZeroBatteryRandCode`. -/
lemma mkZeroBatteryRandCode_def {N M : ℕ} (enc_U : Fin M → (Fin N → Bool))
    (dec_U : (Fin N → Bool) → Fin M) (α₁ : ℝ) :
    mkZeroBatteryRandCode enc_U dec_U α₁ =
      let eF := Fintype.equivFin (Fin N → Bool)
      { pK := (PMF.pi fun _ : Fin N ↦ InformationTheory.bernoulliPMF α₁).map eF
        encoder := fun t m k h ↦ eF.symm k t && enc_U m t && h ⟨t.1, Nat.lt_succ_self t.1⟩
        decoder := dec_U } := by rfl

/-- Decoder of `mkZeroBatteryRandCode enc_U dec_U α₁` equals `dec_U`. -/
@[simp, grind =] lemma mkZeroBatteryRandCode_decoder {N M : ℕ} (enc_U : Fin M → (Fin N → Bool))
    (dec_U : (Fin N → Bool) → Fin M) (α₁ : ℝ) :
    (mkZeroBatteryRandCode enc_U dec_U α₁).decoder = dec_U := by rfl

/-- Every `mkZeroBatteryRandCode enc_U dec_U α₁` satisfies zero-battery energy causality. -/
theorem isZeroBatteryCausalCode_mkZeroBatteryRandCode {N M : ℕ} (enc_U : Fin M → (Fin N → Bool))
    (dec_U : (Fin N → Bool) → Fin M) (α₁ : ℝ) :
    IsZeroBatteryCausalCode (mkZeroBatteryRandCode enc_U dec_U α₁) := by
  rw [isZeroBatteryCausalCode_iff]; intro t m k h htrue
  have h' : (Fintype.equivFin (Fin N → Bool)).symm k t && enc_U m t &&
      h ⟨t.1, Nat.lt_succ_self t.1⟩ = true := htrue
  exact ((Bool.and_eq_true _ _).mp h').2

/-- Deterministic (`K = 1`) zero-battery causal block code lifting `(enc_U, dec_U)` by sending
`enc_U m t && s t`. -/
def mkZeroBatteryDetCode {N M : ℕ} (enc_U : Fin M → (Fin N → Bool))
    (dec_U : (Fin N → Bool) → Fin M) : InfBatteryBlockCode N M 1 where
  pK := PMF.pure 0
  encoder := fun t m _ h ↦ enc_U m t && h ⟨t.1, Nat.lt_succ_self t.1⟩
  decoder := dec_U

/-- Definitional unfolding of `mkZeroBatteryDetCode`. -/
lemma mkZeroBatteryDetCode_def {N M : ℕ} (enc_U : Fin M → (Fin N → Bool))
    (dec_U : (Fin N → Bool) → Fin M) :
    mkZeroBatteryDetCode enc_U dec_U =
      { pK := PMF.pure 0
        encoder := fun t m _ h ↦ enc_U m t && h ⟨t.1, Nat.lt_succ_self t.1⟩
        decoder := dec_U } := by rfl

/-- Decoder of `mkZeroBatteryDetCode enc_U dec_U` equals `dec_U`. -/
@[simp, grind =] lemma mkZeroBatteryDetCode_decoder {N M : ℕ} (enc_U : Fin M → (Fin N → Bool))
    (dec_U : (Fin N → Bool) → Fin M) :
    (mkZeroBatteryDetCode enc_U dec_U).decoder = dec_U := by rfl

/-- Every `mkZeroBatteryDetCode enc_U dec_U` is deterministic (`K = 1`). -/
theorem isDeterministic_mkZeroBatteryDetCode {N M : ℕ} (enc_U : Fin M → (Fin N → Bool))
    (dec_U : (Fin N → Bool) → Fin M) :
    (mkZeroBatteryDetCode enc_U dec_U).IsDeterministic :=
  (mkZeroBatteryDetCode enc_U dec_U).isDeterministic_of_one

/-- Every `mkZeroBatteryDetCode enc_U dec_U` satisfies zero-battery energy causality. -/
theorem isZeroBatteryCausalCode_mkZeroBatteryDetCode {N M : ℕ} (enc_U : Fin M → (Fin N → Bool))
    (dec_U : (Fin N → Bool) → Fin M) :
    IsZeroBatteryCausalCode (mkZeroBatteryDetCode enc_U dec_U) := by
  rw [isZeroBatteryCausalCode_iff]; intro t m _ h htrue
  have h' : enc_U m t && h ⟨t.1, Nat.lt_succ_self t.1⟩ = true := htrue
  exact ((Bool.and_eq_true _ _).mp h').2

private lemma pmf_map_equiv {α β : Type*} (q : PMF α) (e : α ≃ β) (b : β) :
    q.map e b = q (e.symm b) := by
  classical
  rw [PMF.map_apply, tsum_eq_single (e.symm b)]
  · simp
  · intro a ha; exact ite_eq_right_iff.mpr fun h ↦ absurd (e.eq_symm_apply.mpr h.symm) ha

private lemma pmf_map_fiber_sum {Ω Γ Δ : Type*} [Fintype Δ]
    (q : PMF Ω) (e : Ω ≃ Γ × Δ) (c : Γ) :
    q.map (fun ω ↦ (e ω).1) c = ∑ d : Δ, q (e.symm (c, d)) := by
  rw [show (fun ω ↦ (e ω).1) = Prod.fst ∘ e from rfl, ← PMF.map_comp,
    PMF.map_fst_apply_fintype]
  exact Finset.sum_congr rfl fun d _ ↦ pmf_map_equiv q e (c, d)

private lemma sum_toReal_mul_comp {Ω β : Type*} [Fintype Ω] [Fintype β]
    (q : PMF Ω) (f : Ω → β) (φ : β → ℝ) :
    (∑ ω : Ω, (q ω).toReal * φ (f ω)) = ∑ b : β, (q.map f b).toReal * φ b := by
  classical
  have hmap : ∀ b : β, (q.map f b).toReal = ∑ ω with f ω = b, (q ω).toReal := fun b ↦ by
    have heq : q.map f b = ∑ ω with f ω = b, q ω := by
      rw [PMF.map_apply, tsum_fintype, Finset.sum_filter]
      exact Finset.sum_congr rfl fun ω _ ↦ by
        by_cases hfa : f ω = b <;> [simp [hfa]; simp [hfa, Ne.symm hfa]]
    rw [heq, ENNReal.toReal_sum fun ω _ ↦ q.apply_ne_top ω]
  rw [← Finset.sum_fiberwise_of_maps_to (g := f) (fun ω _ ↦ Finset.mem_univ (f ω))]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [hmap b, Finset.sum_mul]
  exact Finset.sum_congr rfl fun ω hω ↦ by rw [(Finset.mem_filter.mp hω).2]

private def condZeroOutPMF (q α₁ : ℝ) (u : Bool) : PMF (Bool × Bool) :=
  (zeroBatteryStatePMF q).bind fun s ↦
    (zeroBatteryRandEncoder α₁ u s).bind fun x ↦
      (noiselessBinaryChannel x s).map fun y ↦ (s, y)

private lemma condZeroOutPMF_apply (q α₁ : ℝ) (u s y : Bool) :
    condZeroOutPMF q α₁ u (s, y) = zeroBatteryStatePMF q s * zeroBatteryRandEncoder α₁ u s y := by
  classical
  rw [condZeroOutPMF, PMF.bind_apply, tsum_eq_single s]
  · rw [PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
    have hterm : ∀ x : Bool, zeroBatteryRandEncoder α₁ u s x *
        ((noiselessBinaryChannel x s).map fun y' ↦ (s, y')) (s, y) =
        if x = y then zeroBatteryRandEncoder α₁ u s x else 0 := fun x ↦ by
      rw [PMF.map_apply, tsum_eq_single y (fun y' hy' ↦ by simp [hy'.symm])]
      cases x <;> cases y <;> simp [noiselessBinaryChannel_apply]
    simp_rw [hterm]; cases y <;> simp
  · intro s' hs'; rw [PMF.bind_apply, tsum_eq_zero_iff.mpr fun x' ↦ by
      rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun y' ↦ by simp [hs'.symm], mul_zero], mul_zero]

private lemma map_fst_condZeroOutPMF (q α₁ : ℝ) (u : Bool) :
    (condZeroOutPMF q α₁ u).map Prod.fst = zeroBatteryStatePMF q := by
  simp only [condZeroOutPMF, PMF.map_bind, PMF.map_comp]
  simp_rw [show ∀ s x, PMF.map (Prod.fst ∘ fun y ↦ (s, y)) (noiselessBinaryChannel x s) =
      PMF.pure s from fun s x ↦ PMF.map_const _ _, PMF.bind_const, PMF.bind_pure]

private lemma map_snd_condZeroOutPMF (q α₁ : ℝ) (u : Bool) :
    (condZeroOutPMF q α₁ u).map Prod.snd =
      InformationTheory.causalStateEffChannel (zeroBatteryStatePMF q)
        (zeroBatteryRandEncoder α₁) noiselessBinaryChannel u := by
  rw [condZeroOutPMF, PMF.map_bind, InformationTheory.causalStateEffChannel_def]
  congr 1; funext s; rw [PMF.map_bind]; congr 1; funext x
  rw [PMF.map_comp, show Prod.snd ∘ (fun y : Bool ↦ (s, y)) = id from rfl, PMF.map_id]

private lemma map_msy_mkZeroBatteryRandCode (q α₁ : ℝ) {N M : ℕ} (hM : 0 < M)
    (enc_U : Fin M → (Fin N → Bool)) (dec_U : (Fin N → Bool) → Fin M)
    (m : Fin M) (s y : Fin N → Bool) :
    (((mkZeroBatteryRandCode enc_U dec_U α₁).blockFullPMF (zeroBatteryStatePMF q)
        noiselessBinaryChannel hM).map fun z ↦ (z.1, z.2.2.1, z.2.2.2)) (m, s, y) =
      (M : ℝ≥0∞)⁻¹ * ∏ t : Fin N, condZeroOutPMF q α₁ (enc_U m t) (s t, y t) := by
  classical
  let eF := Fintype.equivFin (Fin N → Bool)
  let e : (Fin M × Fin (Fintype.card (Fin N → Bool)) × (Fin N → Bool) × (Fin N → Bool)) ≃
      (Fin M × (Fin N → Bool) × (Fin N → Bool)) × Fin (Fintype.card (Fin N → Bool)) :=
    ⟨fun z ↦ ((z.1, z.2.2.1, z.2.2.2), z.2.1), fun z ↦ (z.1.1, z.2, z.1.2.1, z.1.2.2),
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [show (fun z : Fin M × Fin (Fintype.card (Fin N → Bool)) × (Fin N → Bool) × (Fin N → Bool) ↦
      (z.1, z.2.2.1, z.2.2.2)) = fun z ↦ (e z).1 from rfl, pmf_map_fiber_sum _ e (m, s, y)]
  simp only [e, Equiv.coe_fn_symm_mk,
    InformationTheory.CausalStateBlockCode.blockFullPMF_apply]
  rw [← eF.sum_comp]
  have hterm : ∀ f : Fin N → Bool,
      (M : ℝ≥0∞)⁻¹ * (mkZeroBatteryRandCode enc_U dec_U α₁).pK (eF f) *
          (∏ t : Fin N, zeroBatteryStatePMF q (s t)) *
          (∏ t : Fin N, noiselessBinaryChannel
            ((mkZeroBatteryRandCode enc_U dec_U α₁).encoder t m (eF f)
              (InformationTheory.statePrefix t s)) (s t) (y t)) =
        (M : ℝ≥0∞)⁻¹ * (∏ t : Fin N, zeroBatteryStatePMF q (s t)) *
          ∏ t : Fin N, InformationTheory.bernoulliPMF α₁ (f t) *
            noiselessBinaryChannel (f t && enc_U m t && s t) (s t) (y t) := fun f ↦ by
    dsimp [mkZeroBatteryRandCode]
    rw [pmf_map_equiv _ eF, Equiv.symm_apply_apply, PMF.pi_apply]
    simp_rw [InformationTheory.statePrefix_def, Finset.prod_mul_distrib]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  rw [← Fintype.prod_sum fun (t : Fin N) (b : Bool) ↦
      InformationTheory.bernoulliPMF α₁ b *
        noiselessBinaryChannel (b && enc_U m t && s t) (s t) (y t),
    mul_assoc, ← Finset.prod_mul_distrib]
  congr 1; refine Finset.prod_congr rfl fun t _ ↦ ?_
  rw [condZeroOutPMF_apply]; congr 1; rw [Fintype.sum_bool]
  have hber : InformationTheory.bernoulliPMF α₁ true +
      InformationTheory.bernoulliPMF α₁ false = 1 := by
    simpa [Fintype.sum_bool, tsum_fintype] using (InformationTheory.bernoulliPMF α₁).tsum_coe
  cases enc_U m t <;> cases s t <;> cases y t <;>
    simp [noiselessBinaryChannel_apply, zeroBatteryRandEncoder_apply] <;>
    simpa [add_comm] using hber

private lemma map_msy_mkZeroBatteryDetCode (q : ℝ) {N M : ℕ} (hM : 0 < M)
    (enc_U : Fin M → (Fin N → Bool)) (dec_U : (Fin N → Bool) → Fin M)
    (m : Fin M) (s y : Fin N → Bool) :
    (((mkZeroBatteryDetCode enc_U dec_U).blockFullPMF (zeroBatteryStatePMF q)
        noiselessBinaryChannel hM).map fun z ↦ (z.1, z.2.2.1, z.2.2.2)) (m, s, y) =
      (M : ℝ≥0∞)⁻¹ * ∏ t : Fin N, condZeroOutPMF q 1 (enc_U m t) (s t, y t) := by
  let e : (Fin M × Fin 1 × (Fin N → Bool) × (Fin N → Bool)) ≃
      (Fin M × (Fin N → Bool) × (Fin N → Bool)) × Fin 1 :=
    ⟨fun z ↦ ((z.1, z.2.2.1, z.2.2.2), z.2.1), fun z ↦ (z.1.1, z.2, z.1.2.1, z.1.2.2),
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [show (fun z : Fin M × Fin 1 × (Fin N → Bool) × (Fin N → Bool) ↦
      (z.1, z.2.2.1, z.2.2.2)) = fun z ↦ (e z).1 from rfl,
    pmf_map_fiber_sum _ e (m, s, y), Fin.sum_univ_one]
  change (mkZeroBatteryDetCode enc_U dec_U).blockFullPMF (zeroBatteryStatePMF q)
    noiselessBinaryChannel hM (m, 0, s, y) = _
  rw [InformationTheory.CausalStateBlockCode.blockFullPMF_apply]
  have hpK : (mkZeroBatteryDetCode enc_U dec_U).pK 0 = 1 := by simp [mkZeroBatteryDetCode]
  rw [hpK, mul_one, mul_assoc, ← Finset.prod_mul_distrib]
  congr 1; refine Finset.prod_congr rfl fun t _ ↦ ?_
  rw [condZeroOutPMF_apply, zeroBatteryRandEncoder_one, zeroBatteryEncoder_apply]
  dsimp [mkZeroBatteryDetCode]
  rw [InformationTheory.statePrefix_def, noiselessBinaryChannel_apply]; rfl

private lemma blockAvgError_eq_of_zeroMarginal (q α₁ : ℝ) {N M K : ℕ} (hM : 0 < M)
    (enc_U : Fin M → (Fin N → Bool)) (dec_U : (Fin N → Bool) → Fin M)
    (C : InfBatteryBlockCode N M K) (hdec : C.decoder = dec_U)
    (hMSY : ∀ m s y,
      ((C.blockFullPMF (zeroBatteryStatePMF q) noiselessBinaryChannel hM).map
        fun z ↦ (z.1, z.2.2.1, z.2.2.2)) (m, s, y) =
        (M : ℝ≥0∞)⁻¹ * ∏ t : Fin N, condZeroOutPMF q α₁ (enc_U m t) (s t, y t)) :
    C.blockAvgError (zeroBatteryStatePMF q) noiselessBinaryChannel hM =
      InformationTheory.avgDecoderErrProb
        (InformationTheory.pmfBlockChannel N
          (InformationTheory.causalStateEffChannel (zeroBatteryStatePMF q)
            (zeroBatteryRandEncoder α₁) noiselessBinaryChannel))
        enc_U dec_U := by
  classical
  let P := C.blockFullPMF (zeroBatteryStatePMF q) noiselessBinaryChannel hM
  let P_MSY := P.map fun z ↦ (z.1, z.2.2.1, z.2.2.2)
  let e : (Fin M × (Fin N → Bool) × (Fin N → Bool)) ≃
      (Fin M × (Fin N → Bool)) × (Fin N → Bool) :=
    ⟨fun w ↦ ((w.1, w.2.2), w.2.1), fun w ↦ (w.1.1, w.2, w.1.2), fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hMY : ∀ m y, (P.map fun z ↦ (z.1, z.2.2.2)) (m, y) =
      (M : ℝ≥0∞)⁻¹ * InformationTheory.pmfBlockChannel N
        (InformationTheory.causalStateEffChannel (zeroBatteryStatePMF q)
          (zeroBatteryRandEncoder α₁) noiselessBinaryChannel) (enc_U m) y :=
    fun m y ↦ by
      rw [show (fun z : Fin M × Fin K × (Fin N → Bool) × (Fin N → Bool) ↦ (z.1, z.2.2.2)) =
          (fun w ↦ (e w).1) ∘ (fun z ↦ (z.1, z.2.2.1, z.2.2.2)) from rfl,
        ← PMF.map_comp, pmf_map_fiber_sum P_MSY e (m, y)]
      simp_rw [show ∀ s : Fin N → Bool, P_MSY (e.symm ((m, y), s)) =
          (M : ℝ≥0∞)⁻¹ * ∏ t : Fin N, condZeroOutPMF q α₁ (enc_U m t) (s t, y t)
        from fun s ↦ hMSY m s y, ← Finset.mul_sum,
        ← Fintype.prod_sum fun t s_t ↦ condZeroOutPMF q α₁ (enc_U m t) (s_t, y t)]
      congr 1; rw [InformationTheory.pmfBlockChannel_apply_word]
      exact Finset.prod_congr rfl fun t _ ↦ by
        rw [← PMF.map_snd_apply_fintype, map_snd_condZeroOutPMF]
  rw [InformationTheory.CausalStateBlockCode.blockAvgError_def,
    PMF.toReal_toOuterMeasure_apply_fintype]
  have hind : (∑ z : Fin M × Fin K × (Fin N → Bool) × (Fin N → Bool),
      ({z | C.decoder z.2.2.2 ≠ z.1} : Set _).indicator (fun a ↦ (P a).toReal) z) =
      ∑ z : Fin M × Fin K × (Fin N → Bool) × (Fin N → Bool),
        (P z).toReal * (if dec_U z.2.2.2 = z.1 then (0 : ℝ) else 1) :=
    Finset.sum_congr rfl fun z _ ↦ by by_cases hz : dec_U z.2.2.2 = z.1 <;> simp [hdec, hz]
  rw [hind, sum_toReal_mul_comp P (fun z ↦ (z.1, z.2.2.2))
    (fun z ↦ if dec_U z.2 = z.1 then (0 : ℝ) else 1),
    Fintype.sum_prod_type, InformationTheory.avgDecoderErrProb_def, div_eq_inv_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [InformationTheory.decoderErrProb_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [hMY m y, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]; split_ifs <;> ring

private lemma condMutualInfoRVBits_map {Ω Ω' α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (P : PMF Ω) (f : Ω → Ω') (U : Ω' → α) (V : Ω' → β) (W : Ω' → γ) :
    InformationTheory.condMutualInfoRVBits (P.map f) U V W =
      InformationTheory.condMutualInfoRVBits P (U ∘ f) (V ∘ f) (W ∘ f) := by
  simp only [InformationTheory.condMutualInfoRVBits_def, InformationTheory.condEntropyRVBits_def,
    PMF.map_comp]; rfl

private lemma condMutualInfoRVBits_eq_sum_of_factor {Ω α β γ : Type*}
    [Fintype α] [Fintype β] [Fintype γ] (P : PMF Ω) (U : Ω → α) (V : Ω → β) (W : Ω → γ)
    (pW : PMF γ) (Q : γ → PMF (α × β))
    (hfac : ∀ a b w, (P.map fun ω ↦ ((U ω, V ω), W ω)) ((a, b), w) = pW w * Q w (a, b)) :
    InformationTheory.condMutualInfoRVBits P U V W =
      ∑ w : γ, (pW w).toReal *
        InformationTheory.condMutualInfoRVBits (Q w) Prod.fst Prod.snd (fun _ ↦ ()) := by
  classical
  let σ : Ω → Σ _ : γ, α × β := fun ω ↦ ⟨W ω, (U ω, V ω)⟩
  have hσ : P.map σ = pW.bind fun w ↦ (Q w).map (Sigma.mk w) := by
    ext ⟨w, a, b⟩
    have h1 : (P.map σ) ⟨w, (a, b)⟩ = (P.map fun ω ↦ ((U ω, V ω), W ω)) ((a, b), w) := by
      rw [PMF.map_apply, PMF.map_apply]
      refine tsum_congr fun ω ↦ ?_
      simp [σ, Sigma.ext_iff, Prod.mk.injEq, and_comm]
    have h2 : (pW.bind fun w' ↦ (Q w').map (Sigma.mk w')) ⟨w, (a, b)⟩ = pW w * Q w (a, b) := by
      rw [PMF.bind_apply, tsum_eq_single w]
      · rw [PMF.map_apply, tsum_eq_single (a, b) (fun ab' hab' ↦ by simp [hab'.symm])]; simp
      · intro w' hw'; rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun ab' ↦ by
          split_ifs with h <;> [exact absurd (congrArg Sigma.fst h).symm hw'; rfl], mul_zero]
    rw [h1, h2, hfac a b w]
  have hcm : InformationTheory.condMutualInfoRVBits P U V W =
      InformationTheory.condMutualInfoRVBits (P.map σ)
        (fun z ↦ z.2.1) (fun z ↦ z.2.2) Sigma.fst :=
    (condMutualInfoRVBits_map P σ (fun z ↦ z.2.1) (fun z ↦ z.2.2) Sigma.fst).symm
  rw [hcm, hσ]
  exact InformationTheory.condMutualInfoRVBits_sigma_bind_fst pW Q (fun _ z ↦ z.1) (fun _ z ↦ z.2)

private lemma blockESUReduction_le_of_zeroMarginal (q p α₁ : ℝ) {N M K : ℕ} (hM : 0 < M)
    (enc_U : Fin M → (Fin N → Bool))
    (C : InfBatteryBlockCode N M K) {δ : ℝ} (hδ : 0 ≤ δ)
    (htyp : ∀ m : Fin M,
      enc_U m ∈ InformationTheory.stronglyTypicalSet (zeroBatteryStrategyPMF p) N δ)
    (hMSY : ∀ m s y,
      ((C.blockFullPMF (zeroBatteryStatePMF q) noiselessBinaryChannel hM).map
        fun z ↦ (z.1, z.2.2.1, z.2.2.2)) (m, s, y) =
        (M : ℝ≥0∞)⁻¹ * ∏ t : Fin N, condZeroOutPMF q α₁ (enc_U m t) (s t, y t)) :
    C.blockESUReduction (zeroBatteryStatePMF q) noiselessBinaryChannel hM ≤
      (1 + δ) * InformationTheory.causalCondStateMutualInfoBits (zeroBatteryStatePMF q)
        (zeroBatteryStrategyPMF p) (zeroBatteryRandEncoder α₁) noiselessBinaryChannel := by
  classical
  rcases Nat.eq_zero_or_pos N with rfl | hn
  · rw [InformationTheory.CausalStateBlockCode.blockESUReduction_def, Nat.cast_zero, div_zero]
    exact mul_nonneg (by linarith) (InformationTheory.causalCondStateMutualInfoBits_nonneg _ _ _ _)
  have _ : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
  have hn_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hn
  let P := C.blockFullPMF (zeroBatteryStatePMF q) noiselessBinaryChannel hM
  let P_MSY := P.map fun z ↦ (z.1, z.2.2.1, z.2.2.2)
  let eQ : (Fin N → Bool) × (Fin N → Bool) ≃ (Fin N → Bool × Bool) :=
    ⟨fun p t ↦ (p.1 t, p.2 t), fun w ↦ (fun t ↦ (w t).1, fun t ↦ (w t).2), fun _ ↦ rfl,
      fun _ ↦ rfl⟩
  let Q : Fin M → PMF ((Fin N → Bool) × (Fin N → Bool)) := fun m ↦
    (PMF.pi fun t : Fin N ↦ condZeroOutPMF q α₁ (enc_U m t)).map eQ.symm
  have hQ_apply : ∀ m s y, Q m (s, y) =
      ∏ t : Fin N, condZeroOutPMF q α₁ (enc_U m t) (s t, y t) := fun m s y ↦ by
    rw [pmf_map_equiv _ eQ.symm (s, y), Equiv.symm_symm, PMF.pi_apply]; rfl
  have hSM_indep : ∀ s m, (P.map fun z ↦ (z.2.2.1, z.1)) (s, m) =
      (P.map fun z ↦ z.2.2.1) s * (P.map Prod.fst) m := fun s m ↦ by
    let e : (Fin M × (Fin N → Bool) × (Fin N → Bool)) ≃
        ((Fin N → Bool) × Fin M) × (Fin N → Bool) :=
      ⟨fun w ↦ ((w.2.1, w.1), w.2.2), fun w ↦ (w.1.2, w.1.1, w.2), fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [show (fun z : Fin M × Fin K × (Fin N → Bool) × (Fin N → Bool) ↦ (z.2.2.1, z.1)) =
        (fun w ↦ (e w).1) ∘ (fun z ↦ (z.1, z.2.2.1, z.2.2.2)) from rfl,
      ← PMF.map_comp, pmf_map_fiber_sum P_MSY e (s, m)]
    simp_rw [show ∀ y : Fin N → Bool, P_MSY (e.symm ((s, m), y)) =
        (M : ℝ≥0∞)⁻¹ * ∏ t : Fin N, condZeroOutPMF q α₁ (enc_U m t) (s t, y t)
      from fun y ↦ hMSY m s y, ← Finset.mul_sum,
      ← Fintype.prod_sum fun t y_t ↦ condZeroOutPMF q α₁ (enc_U m t) (s t, y_t),
      show ∀ t : Fin N, (∑ y_t : Bool, condZeroOutPMF q α₁ (enc_U m t) (s t, y_t)) =
        zeroBatteryStatePMF q (s t) from fun t ↦ by
          rw [← PMF.map_fst_apply_fintype, map_fst_condZeroOutPMF]]
    rw [InformationTheory.CausalStateBlockCode.map_state_blockFullPMF,
      InformationTheory.CausalStateBlockCode.map_msg_blockFullPMF,
      PMF.pi_apply, PMF.uniformFintype_apply, Fintype.card_fin, mul_comm]
  have hstep1 : InformationTheory.condMutualInfoRVBits
        (C.blockStateOutputPMF (zeroBatteryStatePMF q) noiselessBinaryChannel hM)
        Prod.fst Prod.snd (fun _ ↦ ()) ≤
      InformationTheory.condMutualInfoRVBits P (fun z ↦ z.2.2.1) (fun z ↦ z.2.2.2) Prod.fst := by
    rw [InformationTheory.CausalStateBlockCode.blockStateOutputPMF_def, condMutualInfoRVBits_map]
    have hle : InformationTheory.condMutualInfoRVBits P (fun z ↦ z.2.2.1) (fun z ↦ z.2.2.2)
          (fun _ ↦ ()) ≤
        InformationTheory.condMutualInfoRVBits P (fun z ↦ z.2.2.1) (fun z ↦ (z.1, z.2.2.2))
          (fun _ ↦ ()) := by
      rw [InformationTheory.condMutualInfoRVBits_eq_cond_sub,
        InformationTheory.condMutualInfoRVBits_eq_cond_sub,
        InformationTheory.condEntropyRVBits_equiv_right P (Equiv.prodPUnit _) (fun z ↦ z.2.2.1)
          _ (fun z ↦ z.2.2.2) (fun _ ↦ rfl),
        InformationTheory.condEntropyRVBits_equiv_right P (Equiv.prodPUnit _) (fun z ↦ z.2.2.1)
          _ (fun z ↦ (z.1, z.2.2.2)) (fun _ ↦ rfl)]
      linarith [InformationTheory.condEntropyRVBits_prod_right_le P (fun z ↦ z.2.2.1) Prod.fst
        (fun z ↦ z.2.2.2)]
    have heq : InformationTheory.condMutualInfoRVBits P (fun z ↦ z.2.2.1)
          (fun z ↦ (z.1, z.2.2.2)) (fun _ ↦ ()) =
        InformationTheory.condMutualInfoRVBits P (fun z ↦ z.2.2.1) (fun z ↦ z.2.2.2) Prod.fst := by
      rw [InformationTheory.condMutualInfoRVBits_eq_cond_sub,
        InformationTheory.condMutualInfoRVBits_eq_cond_sub,
        InformationTheory.condEntropyRVBits_unit_right,
        ← (InformationTheory.condEntropyRVBits_eq_entropyRVBits_iff P (fun z ↦ z.2.2.1)
          Prod.fst).mpr hSM_indep,
        InformationTheory.condEntropyRVBits_equiv_right P (Equiv.prodPUnit _) (fun z ↦ z.2.2.1)
          _ (fun z ↦ (z.1, z.2.2.2)) (fun _ ↦ rfl),
        InformationTheory.condEntropyRVBits_equiv_right P
          (Equiv.prodComm (Fin M) (Fin N → Bool)) (fun z ↦ z.2.2.1)
          (fun z ↦ (z.1, z.2.2.2)) (fun z ↦ (z.2.2.2, z.1)) (fun _ ↦ rfl)]
    exact hle.trans_eq heq
  have hfac_M : ∀ s y m, (P.map fun z ↦ ((z.2.2.1, z.2.2.2), z.1)) ((s, y), m) =
      PMF.uniformFintype (Fin M) m * Q m (s, y) := fun s y m ↦ by
    let e : (Fin M × (Fin N → Bool) × (Fin N → Bool)) ≃
        ((Fin N → Bool) × (Fin N → Bool)) × Fin M :=
      ⟨fun w ↦ ((w.2.1, w.2.2), w.1), fun w ↦ (w.2, w.1.1, w.1.2), fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [show (fun z : Fin M × Fin K × (Fin N → Bool) × (Fin N → Bool) ↦
        ((z.2.2.1, z.2.2.2), z.1)) = e ∘ (fun z ↦ (z.1, z.2.2.1, z.2.2.2)) from rfl,
      ← PMF.map_comp, pmf_map_equiv P_MSY e ((s, y), m)]
    change P_MSY (m, s, y) = _; rw [hMSY, hQ_apply, PMF.uniformFintype_apply, Fintype.card_fin]
  have hfac_U : ∀ s y u,
      ((InformationTheory.causalStateJointPMF (zeroBatteryStatePMF q) (zeroBatteryStrategyPMF p)
          (zeroBatteryRandEncoder α₁) noiselessBinaryChannel).map
        fun z ↦ ((z.1, z.2.2.2), z.2.1)) ((s, y), u) =
        zeroBatteryStrategyPMF p u * condZeroOutPMF q α₁ u (s, y) := fun s y u ↦ by
    let e : (Bool × Bool × Bool × Bool) ≃ ((Bool × Bool) × Bool) × Bool :=
      ⟨fun z ↦ (((z.1, z.2.2.2), z.2.1), z.2.2.1), fun z ↦ (z.1.1.1, z.1.2, z.2, z.1.1.2),
        fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [show (fun z : Bool × Bool × Bool × Bool ↦ ((z.1, z.2.2.2), z.2.1)) =
        fun z ↦ (e z).1 from rfl, pmf_map_fiber_sum _ e ((s, y), u)]
    simp_rw [show ∀ x : Bool, InformationTheory.causalStateJointPMF (zeroBatteryStatePMF q)
        (zeroBatteryStrategyPMF p) (zeroBatteryRandEncoder α₁) noiselessBinaryChannel
        (e.symm (((s, y), u), x)) = zeroBatteryStatePMF q s * zeroBatteryStrategyPMF p u *
          zeroBatteryRandEncoder α₁ u s x * noiselessBinaryChannel x s y
      from fun x ↦ InformationTheory.causalStateJointPMF_apply _ _ _ _ s u x y]
    rw [condZeroOutPMF_apply, Fintype.sum_bool]
    cases u <;> cases s <;> cases y <;>
      simp [noiselessBinaryChannel_apply, mul_left_comm, mul_comm]
  have hsingle : InformationTheory.causalCondStateMutualInfoBits (zeroBatteryStatePMF q)
        (zeroBatteryStrategyPMF p) (zeroBatteryRandEncoder α₁) noiselessBinaryChannel =
      ∑ u : Bool, (zeroBatteryStrategyPMF p u).toReal * InformationTheory.condMutualInfoRVBits
        (condZeroOutPMF q α₁ u) Prod.fst Prod.snd (fun _ ↦ ()) := by
    rw [InformationTheory.causalCondStateMutualInfoBits_def]
    exact condMutualInfoRVBits_eq_sum_of_factor _ _ _ _ _ _ hfac_U
  have hQ_bound : ∀ m : Fin M,
      InformationTheory.condMutualInfoRVBits (Q m) Prod.fst Prod.snd (fun _ ↦ ()) ≤
        (1 + δ) * (N : ℝ) * InformationTheory.causalCondStateMutualInfoBits (zeroBatteryStatePMF q)
          (zeroBatteryStrategyPMF p) (zeroBatteryRandEncoder α₁) noiselessBinaryChannel :=
    fun m ↦ by
      have hQm : InformationTheory.condMutualInfoRVBits (Q m) Prod.fst Prod.snd (fun _ ↦ ()) =
          ∑ t : Fin N, InformationTheory.condMutualInfoRVBits
            (condZeroOutPMF q α₁ (enc_U m t)) Prod.fst Prod.snd (fun _ ↦ ()) := by
        dsimp only [Q]; rw [condMutualInfoRVBits_map]
        exact InformationTheory.condMutualInfoRVBits_pi_pair_eq_sum _
      have hocc : (∑ t : Fin N, InformationTheory.condMutualInfoRVBits
            (condZeroOutPMF q α₁ (enc_U m t)) Prod.fst Prod.snd (fun _ ↦ ())) =
          ∑ u : Bool, (Function.occCount (enc_U m) u : ℝ) *
            InformationTheory.condMutualInfoRVBits (condZeroOutPMF q α₁ u)
              Prod.fst Prod.snd (fun _ ↦ ()) := by
        symm; simpa [nsmul_eq_mul] using Function.sum_occCount_nsmul (enc_U m)
          (T := (Finset.univ : Finset Bool)) (fun _ ↦ Finset.mem_univ _)
          (fun u ↦ InformationTheory.condMutualInfoRVBits
            (condZeroOutPMF q α₁ u) Prod.fst Prod.snd (fun _ ↦ ()))
      rw [hQm, hocc, hsingle, Finset.mul_sum]; refine Finset.sum_le_sum fun u _ ↦ ?_
      have hmul := mul_le_mul_of_nonneg_right
        (InformationTheory.occCount_le_of_mem_stronglyTypicalSet (htyp m) u)
        (InformationTheory.condMutualInfoRVBits_nonneg (condZeroOutPMF q α₁ u)
          Prod.fst Prod.snd (fun _ ↦ ()))
      linarith
  have hM_bound : InformationTheory.condMutualInfoRVBits P
        (fun z ↦ z.2.2.1) (fun z ↦ z.2.2.2) Prod.fst ≤
      (1 + δ) * (N : ℝ) * InformationTheory.causalCondStateMutualInfoBits (zeroBatteryStatePMF q)
        (zeroBatteryStrategyPMF p) (zeroBatteryRandEncoder α₁) noiselessBinaryChannel := by
    rw [condMutualInfoRVBits_eq_sum_of_factor P _ _ _ (PMF.uniformFintype (Fin M)) Q hfac_M]
    calc ∑ m : Fin M, (PMF.uniformFintype (Fin M) m).toReal *
            InformationTheory.condMutualInfoRVBits (Q m) Prod.fst Prod.snd (fun _ ↦ ())
        ≤ ∑ m : Fin M, (PMF.uniformFintype (Fin M) m).toReal *
            ((1 + δ) * (N : ℝ) * InformationTheory.causalCondStateMutualInfoBits
              (zeroBatteryStatePMF q) (zeroBatteryStrategyPMF p)
              (zeroBatteryRandEncoder α₁) noiselessBinaryChannel) :=
          Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left (hQ_bound m) ENNReal.toReal_nonneg
      _ = _ := by rw [← Finset.sum_mul, (PMF.uniformFintype (Fin M)).sum_toReal_eq_one, one_mul]
  rw [InformationTheory.CausalStateBlockCode.blockESUReduction_def, div_le_iff₀ hn_pos]
  exact hstep1.trans (hM_bound.trans_eq (by ring))

end CodeLiftsAndMarginals

/-! ### 2. Typical Random Coding and Unconstrained Randomized Masking -/

section RandMaskingAchievability

private lemma exists_eps_zeroMask_of_marginal {q p α₁ R Δ_m ε δ : ℝ}
    (hδ0 : 0 < δ)
    (hΔ : (1 + δ) * InformationTheory.causalCondStateMutualInfoBits (zeroBatteryStatePMF q)
      (zeroBatteryStrategyPMF p) (zeroBatteryRandEncoder α₁) noiselessBinaryChannel ≤ Δ_m + ε)
    (hreg : InformationTheory.InCausalMaskRegion (zeroBatteryStatePMF q)
      (zeroBatteryStrategyPMF p) (zeroBatteryRandEncoder α₁) noiselessBinaryChannel R Δ_m)
    (hε : 0 < ε) {K : ℕ → ℕ}
    (mkC : ∀ N M, (Fin M → (Fin N → Bool)) → ((Fin N → Bool) → Fin M) →
      InfBatteryBlockCode N M (K N))
    (hdec : ∀ N M (enc_U : Fin M → (Fin N → Bool)) (dec_U : (Fin N → Bool) → Fin M),
      (mkC N M enc_U dec_U).decoder = dec_U)
    (hMSY : ∀ N M (hM : 0 < M) (enc_U : Fin M → (Fin N → Bool))
      (dec_U : (Fin N → Bool) → Fin M) m s y,
      (((mkC N M enc_U dec_U).blockFullPMF (zeroBatteryStatePMF q)
        noiselessBinaryChannel hM).map fun z ↦ (z.1, z.2.2.1, z.2.2.2)) (m, s, y) =
        (M : ℝ≥0∞)⁻¹ * ∏ t : Fin N, condZeroOutPMF q α₁ (enc_U m t) (s t, y t)) :
    ∃ (M : ℕ → ℕ) (hM : ∀ N, 0 < M N)
      (enc_U : ∀ N, Fin (M N) → (Fin N → Bool))
      (dec_U : ∀ N, (Fin N → Bool) → Fin (M N)),
      ∀ᶠ N in atTop,
        (mkC N (M N) (enc_U N) (dec_U N)).blockAvgError (InformationTheory.bernoulliPMF q)
          noiselessBinaryChannel (hM N) ≤ ε ∧
        R - ε ≤ Real.logb 2 (M N) / (N : ℝ) ∧
        (mkC N (M N) (enc_U N) (dec_U N)).blockESUReduction (InformationTheory.bernoulliPMF q)
          noiselessBinaryChannel (hM N) ≤ Δ_m + ε ∧
        ∀ m : Fin (M N), enc_U N m ∈
          InformationTheory.stronglyTypicalSet (zeroBatteryStrategyPMF p) N δ := by
  obtain ⟨M, enc_U, dec_U, hM, herr_U, hlim_U⟩ :=
    InformationTheory.exists_stronglyTypical_causalEffChannel_codes
      (zeroBatteryStatePMF q) (zeroBatteryStrategyPMF p) (zeroBatteryRandEncoder α₁)
      noiselessBinaryChannel hreg hε hδ0
  have herr_C : Tendsto (fun N ↦ (mkC N (M N) (enc_U N) (dec_U N)).blockAvgError
      (InformationTheory.bernoulliPMF q) noiselessBinaryChannel (hM N)) atTop (𝓝 0) :=
    herr_U.congr fun N ↦ by
      rw [← zeroBatteryStatePMF_def]
      exact (blockAvgError_eq_of_zeroMarginal q α₁ (hM N) (enc_U N) (dec_U N)
        (mkC N (M N) (enc_U N) (dec_U N)) (hdec N (M N) (enc_U N) (dec_U N))
        (hMSY N (M N) (hM N) (enc_U N) (dec_U N))).symm
  refine ⟨M, hM, enc_U, dec_U, ?_⟩
  filter_upwards [herr_C.eventually (gt_mem_nhds hε), hlim_U] with N herr_N ⟨hR_N, htyp_N⟩
  refine ⟨herr_N.le, hR_N, ?_, htyp_N⟩
  rw [← zeroBatteryStatePMF_def]
  exact (blockESUReduction_le_of_zeroMarginal q p α₁ (hM N) (enc_U N)
    (mkC N (M N) (enc_U N) (dec_U N)) hδ0.le htyp_N
    (hMSY N (M N) (hM N) (enc_U N) (dec_U N))).trans hΔ

private lemma esu_delta_bound {I_S Δ_m ε : ℝ} (hI0 : 0 ≤ I_S) (hI : I_S ≤ Δ_m) (hε : 0 < ε) :
    0 < ε / (2 * (I_S + 1)) ∧ (1 + ε / (2 * (I_S + 1))) * I_S ≤ Δ_m + ε := by
  refine ⟨div_pos hε (by linarith), ?_⟩
  have hdiv : ε / (2 * (I_S + 1)) * I_S ≤ ε / 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith
  linarith

/-- Every single-letter pair `(R, Δ_m)` in `InCausalMaskRegion` of the randomized zero-battery
encoder `zeroBatteryRandEncoder α₁` with `Bernoulli(q)` state and `Bernoulli(p)` auxiliary is
operationally achievable under zero-battery causal block codes. -/
theorem isZeroBatteryMaskAchievable_of_randParams {q p α₁ R Δ_m : ℝ}
    (_hq0 : 0 ≤ q) (_hq1 : q ≤ 1) (_hp0 : 0 ≤ p) (_hp1 : p ≤ 1)
    (_hα0 : 0 ≤ α₁) (_hα1 : α₁ ≤ 1)
    (hreg : InformationTheory.InCausalMaskRegion (zeroBatteryStatePMF q)
      (zeroBatteryStrategyPMF p) (zeroBatteryRandEncoder α₁) noiselessBinaryChannel R Δ_m) :
    IsZeroBatteryMaskAchievable q R Δ_m := by
  have hR0 : 0 ≤ R := ((InformationTheory.inCausalMaskRegion_iff _ _ _ _ _ _).mp hreg).1
  rw [isZeroBatteryMaskAchievable_def]
  refine ⟨hR0, diagonalize_zeroBattery (q := q)
    (Inv := fun _ _ _ C ↦ IsZeroBatteryCausalCode C)
    (Q := fun ε N M _ hM C ↦ R - ε ≤ Real.logb 2 M / (N : ℝ) ∧
      C.blockESUReduction (InformationTheory.bernoulliPMF q) noiselessBinaryChannel hM ≤ Δ_m + ε)
    (fun hle H ↦ ⟨by linarith [H.1], by linarith [H.2]⟩) ?_⟩
  intro ε hε
  obtain ⟨hδ, hΔ⟩ := esu_delta_bound
    (InformationTheory.causalCondStateMutualInfoBits_nonneg _ _ _ _)
    ((InformationTheory.inCausalMaskRegion_iff _ _ _ _ _ _).mp hreg).2.2 hε
  obtain ⟨M, hM, enc_U, dec_U, hev⟩ := exists_eps_zeroMask_of_marginal hδ hΔ hreg hε
    (K := fun N ↦ Fintype.card (Fin N → Bool))
    (fun _ _ enc_U dec_U ↦ mkZeroBatteryRandCode enc_U dec_U α₁) (fun _ _ _ _ ↦ rfl)
    (fun _ _ hM enc_U dec_U m s y ↦ map_msy_mkZeroBatteryRandCode q α₁ hM enc_U dec_U m s y)
  exact ⟨M, fun N ↦ Fintype.card (Fin N → Bool), hM,
    fun N ↦ mkZeroBatteryRandCode (enc_U N) (dec_U N) α₁,
    fun N ↦ isZeroBatteryCausalCode_mkZeroBatteryRandCode (enc_U N) (dec_U N) α₁,
    hev.mono fun _ H ↦ ⟨H.1, H.2.1, H.2.2.1⟩⟩

end RandMaskingAchievability

/-! ### 3. Hoeffding Peak-AoI Concentration and Peak-Constrained Randomized Masking -/

section PeakMaskingAchievability

private lemma sum_pi_mul_blockPeakAoI_le {q p α₁ c_p ε δ : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hα0 : 0 < α₁) (hα1 : α₁ ≤ 1)
    (hcp : zeroBatteryPeakAoI (q * α₁) p ≤ c_p) (hε : 0 < ε)
    (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4)
    (hδ_aoi : 1 / ((1 - 2 * δ) * p * q * α₁) ≤ 1 / (p * q * α₁) + ε / 2)
    {N : ℕ} (hN2 : 2 ≤ N) (hNp : 1 ≤ (δ / 2) * (N : ℝ) * p)
    (hNexp : (N : ℝ) * Real.exp (-(2 * (δ / 2) ^ 2 * (q * α₁) ^ 2 * (p / 4)) * (N : ℝ)) ≤ ε / 2)
    {cw : Fin N → Bool}
    (hcw : cw ∈ InformationTheory.stronglyTypicalSet (zeroBatteryStrategyPMF p) N δ) :
    ∑ y : Fin N → Bool, ((PMF.pi fun t : Fin N ↦
        if cw t then InformationTheory.bernoulliPMF (q * α₁) else PMF.pure false) y).toReal *
      blockPeakAoI y ≤ c_p + ε := by
  classical
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hqα0 : 0 ≤ q * α₁ := mul_nonneg hq0.le hα0.le
  have hqα1 : q * α₁ ≤ 1 := (mul_le_of_le_one_right hq0.le hα1).trans hq1
  have hqα_pos : 0 < q * α₁ := mul_pos hq0 hα0
  let Q : PMF (Fin N → Bool) := PMF.pi fun t : Fin N ↦
    if cw t then InformationTheory.bernoulliPMF (q * α₁) else PMF.pure false
  let T_fin : Finset (Fin N) := Finset.univ.filter fun t : Fin N ↦ cw t = true ∧ t.1 < N - 1
  let k : ℕ := T_fin.card; let last : Fin N := ⟨N - 1, by omega⟩
  have hS_sub : (Finset.univ.filter fun t : Fin N ↦ cw t = true) ⊆ insert last T_fin := by
    intro t ht; rcases Finset.mem_filter.mp ht with ⟨_, hcw_t⟩
    by_cases hlt : t.1 < N - 1
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hcw_t, hlt⟩)
    · have heq : t = last := Fin.ext (by
        have htlt : t.1 < N := t.2; have hge : N - 1 ≤ t.1 := not_lt.mp hlt; change t.1 = N - 1
        omega)
      rw [heq]; exact Finset.mem_insert_self last T_fin
  have hocc_le : (Function.occCount cw true : ℝ) ≤ (k : ℝ) + 1 := by
    rw [Function.occCount_eq_card_filter]
    exact_mod_cast (Finset.card_le_card hS_sub).trans (Finset.card_insert_le _ _)
  have hk_low : (1 - 3 * δ / 2) * (N : ℝ) * p ≤ (k : ℝ) := by
    have hocc := InformationTheory.le_occCount_of_mem_stronglyTypicalSet hcw true
    simp [zeroBatteryStrategyPMF_def, toReal_bernoulliPMF_apply hp0.le hp1] at hocc
    linarith
  have hk_quarter : (p / 4) * (N : ℝ) ≤ (k : ℝ) := by
    have h2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) / 4 ≤ 1 - 3 * δ / 2) hNpos.le) hp0.le
    linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le (by positivity) hk_quarter
  let eT : Fin k ≃ T_fin := T_fin.equivFin.symm; let e : Fin k → Fin N := fun i ↦ (eT i).1
  have he_inj : Function.Injective e := fun i j h ↦ eT.injective (Subtype.ext h)
  have hcw_e : ∀ i : Fin k, cw (e i) = true := fun i ↦ (Finset.mem_filter.mp (eT i).2).2.1
  have hlt_e : ∀ i : Fin k, (e i).1 < N - 1 := fun i ↦ (Finset.mem_filter.mp (eT i).2).2.2
  have hupd_ge : ∀ y : Fin N → Bool,
      1 + ∑ i : Fin k, (if y (e i) then (1 : ℝ) else 0) ≤ (blockUpdateCount y : ℝ) := fun y ↦ by
    have hnat : 1 + ∑ i : Fin k, (if y (e i) then (1 : ℕ) else 0) ≤ blockUpdateCount y := by
      rw [blockUpdateCount_def]; refine Nat.add_le_add_left ?_ 1
      let f : Fin k → ℕ := fun i ↦ (e i).1
      calc ∑ i : Fin k, (if y (e i) then (1 : ℕ) else 0)
          = ∑ i : Fin k, extBoolBlock y (f i) := Finset.sum_congr rfl fun i _ ↦ by
            simp [f, extBoolBlock_apply, (e i).2]
        _ = ∑ t ∈ Finset.univ.image f, extBoolBlock y t :=
            (Finset.sum_image fun i _ j _ h ↦ he_inj (Fin.ext h)).symm
        _ ≤ ∑ t ∈ Finset.range (N - 1), extBoolBlock y t :=
            Finset.sum_le_sum_of_subset (Finset.image_subset_iff.mpr fun i _ ↦
              Finset.mem_range.mpr (hlt_e i))
    exact_mod_cast hnat
  set B : ℝ := (δ / 2) * (k : ℝ) * (q * α₁); have hB_pos : 0 < B := by positivity
  let Bad : Set (Fin N → Bool) :=
    {y | ∑ i : Fin k, (if y (e i) then (1 : ℝ) else 0) ≤ (k : ℝ) * (q * α₁) - B}
  let Bad_k : Set (Fin k → Bool) :=
    {x | ∑ i : Fin k, (if x i then (1 : ℝ) else 0) ≤ (k : ℝ) * (q * α₁) - B}
  have hGood_peak : ∀ y : Fin N → Bool, y ∉ Bad → blockPeakAoI y ≤ c_p + ε / 2 := fun y hy ↦ by
    have hy_gt : (k : ℝ) * (q * α₁) - B < ∑ i : Fin k, (if y (e i) then (1 : ℝ) else 0) :=
      not_le.mp hy
    have hcoeff : 1 - 2 * δ ≤ (1 - δ / 2) * (1 - 3 * δ / 2) := by nlinarith [sq_nonneg δ]
    have hden_pos : 0 < (1 - 2 * δ) * (N : ℝ) * p * q * α₁ := by
      have : 0 < 1 - 2 * δ := by linarith
      positivity
    have h1 := mul_le_mul_of_nonneg_right hcoeff (by positivity : 0 ≤ (N : ℝ) * p * q * α₁)
    have h2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hk_low (by linarith : 0 ≤ 1 - δ / 2)) hqα_pos.le
    have hcnt_low : (1 - 2 * δ) * (N : ℝ) * p * q * α₁ ≤ (blockUpdateCount y : ℝ) := by
      have h3 : (1 - δ / 2) * (k : ℝ) * (q * α₁) = (k : ℝ) * (q * α₁) - B := by dsimp [B]; ring
      linarith [hupd_ge y]
    rw [blockPeakAoI_def]
    calc (N : ℝ) / (blockUpdateCount y : ℝ)
        ≤ (N : ℝ) / ((1 - 2 * δ) * (N : ℝ) * p * q * α₁) :=
          div_le_div_of_nonneg_left hNpos.le hden_pos hcnt_low
      _ = 1 / ((1 - 2 * δ) * p * q * α₁) := by field_simp [hNpos.ne']
      _ ≤ 1 / (p * q * α₁) + ε / 2 := hδ_aoi
      _ = zeroBatteryPeakAoI (q * α₁) p + ε / 2 := by rw [zeroBatteryPeakAoI_def]; ring_nf
      _ ≤ c_p + ε / 2 := add_le_add hcp le_rfl
  have hBad_prob : (Q.toOuterMeasure Bad).toReal ≤
      Real.exp (-(2 * (δ / 2) ^ 2 * (q * α₁) ^ 2 * (p / 4)) * (N : ℝ)) := by
    have hmap_outer : (Q.toOuterMeasure Bad).toReal =
        ((Q.map fun y (i : Fin k) ↦ y (e i)).toOuterMeasure Bad_k).toReal := by
      rw [PMF.toReal_toOuterMeasure_apply_fintype, PMF.toReal_toOuterMeasure_apply_fintype]
      have h1 : (∑ y : Fin N → Bool, Bad.indicator (fun a ↦ (Q a).toReal) y) =
          ∑ y : Fin N → Bool, (Q y).toReal * (if (fun i : Fin k ↦ y (e i)) ∈ Bad_k
            then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl fun y _ ↦ by
          by_cases hy : y ∈ Bad <;> simp [hy, show ((fun i ↦ y (e i)) ∈ Bad_k) ↔
            y ∈ Bad from Iff.rfl]
      rw [h1, sum_toReal_mul_comp Q (fun y (i : Fin k) ↦ y (e i))
        (fun x ↦ if x ∈ Bad_k then (1 : ℝ) else 0)]
      refine Finset.sum_congr rfl fun x _ ↦ ?_; by_cases hx : x ∈ Bad_k <;> simp [hx]
    have hmap_law : (Q.map fun y (i : Fin k) ↦ y (e i)) =
        PMF.pi fun _ : Fin k ↦ InformationTheory.bernoulliPMF (q * α₁) := by
      dsimp only [Q]; rw [PMF.map_pi_comp_injective _ he_inj]; congr 1; funext i; simp [hcw_e i]
    have hBad_k_meas : MeasurableSet Bad_k := measurableSet_le
      (Finset.measurable_sum _ fun i _ ↦
        (Measurable.of_discrete (f := fun b : Bool ↦ if b then (1 : ℝ) else 0)).comp
          (measurable_pi_apply i)) measurable_const
    have hinf_pre : (fun (ω : ℕ → Bool) (i : Fin k) ↦ ω i.1) ⁻¹' Bad_k =
        {ω : ℕ → Bool | ∑ i ∈ Finset.range k, energyRV i ω ≤ (k : ℝ) * (q * α₁) - B} := by
      ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Bad_k, energyRV_apply]
      rw [Fin.sum_univ_eq_sum_range (fun i ↦ if ω i then (1 : ℝ) else 0)]
    have hmeas_le : ((PMF.pi fun _ : Fin k ↦
          InformationTheory.bernoulliPMF (q * α₁)).toOuterMeasure Bad_k) ≤
        ENNReal.ofReal (Real.exp (-2 * B ^ 2 / (k : ℝ))) := by
      rw [PMF.toOuterMeasure_apply, ← PMF.toMeasure_apply _ hBad_k_meas,
        ← map_energySeqMeasure_fin (q * α₁) k,
        Measure.map_apply (measurable_pi_iff.mpr fun i : Fin k ↦ measurable_pi_apply i.1)
          hBad_k_meas, hinf_pre]
      exact measure_sum_energyRV_le_le hqα0 hqα1 k hB_pos.le
    have hreal_le : (Q.toOuterMeasure Bad).toReal ≤ Real.exp (-2 * B ^ 2 / (k : ℝ)) := by
      rw [hmap_outer, hmap_law]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas_le).trans_eq
        (ENNReal.toReal_ofReal (Real.exp_pos _).le)
    refine hreal_le.trans (Real.exp_le_exp.mpr ?_)
    have hexp_eq : -2 * B ^ 2 / (k : ℝ) = -(2 * (δ / 2) ^ 2 * (q * α₁) ^ 2) * (k : ℝ) := by
      dsimp [B]; field_simp [hk_pos.ne']
    rw [hexp_eq]
    have hmul := mul_le_mul_of_nonneg_left hk_quarter
      (by positivity : 0 ≤ 2 * (δ / 2) ^ 2 * (q * α₁) ^ 2)
    linarith
  have hcp_pos : 0 < c_p := lt_of_lt_of_le (by rw [zeroBatteryPeakAoI_def]; positivity) hcp
  have hpart_le : ∀ (S : Set (Fin N → Bool)) {B : ℝ}, (∀ y ∈ S, blockPeakAoI y ≤ B) →
      (∑ y : Fin N → Bool, S.indicator (fun a ↦ (Q a).toReal * blockPeakAoI a) y) ≤
        (Q.toOuterMeasure S).toReal * B := fun S {B} hB ↦ by
    rw [PMF.toReal_toOuterMeasure_apply_fintype, Finset.sum_mul]
    refine Finset.sum_le_sum fun y _ ↦ ?_
    by_cases hy : y ∈ S
    · simp only [hy, Set.indicator_of_mem]
      exact mul_le_mul_of_nonneg_left (hB y hy) ENNReal.toReal_nonneg
    · simp [hy]
  have hsplit : (∑ y : Fin N → Bool, (Q y).toReal * blockPeakAoI y) =
      (∑ y : Fin N → Bool, Bad.indicator (fun a ↦ (Q a).toReal * blockPeakAoI a) y) +
      (∑ y : Fin N → Bool, Badᶜ.indicator (fun a ↦ (Q a).toReal * blockPeakAoI a) y) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ ↦ by by_cases hy : y ∈ Bad <;> simp [hy]
  have hbad_sum :
      (∑ y : Fin N → Bool, Bad.indicator (fun a ↦ (Q a).toReal * blockPeakAoI a) y) ≤ ε / 2 :=
    (hpart_le Bad fun y _ ↦ blockPeakAoI_le_len y).trans
      ((mul_le_mul_of_nonneg_right hBad_prob hNpos.le).trans
        ((le_of_eq (mul_comm _ _)).trans hNexp))
  have hgood_sum := (hpart_le Badᶜ hGood_peak).trans
    ((mul_le_mul_of_nonneg_right (PMF.toReal_toOuterMeasure_le_one Q Badᶜ)
      (by linarith)).trans_eq (one_mul _))
  linarith

private lemma codePeakAoI_le_of_marginal {q p α₁ c_p ε δ : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hα0 : 0 < α₁) (hα1 : α₁ ≤ 1)
    (hcp : zeroBatteryPeakAoI (q * α₁) p ≤ c_p) (hε : 0 < ε)
    (hδ0 : 0 < δ) (hδ4 : δ ≤ 1 / 4)
    (hδ_aoi : 1 / ((1 - 2 * δ) * p * q * α₁) ≤ 1 / (p * q * α₁) + ε / 2)
    {M K : ℕ → ℕ} (hM : ∀ N, 0 < M N)
    (enc_U : ∀ N, Fin (M N) → (Fin N → Bool))
    (C : ∀ N, InfBatteryBlockCode N (M N) (K N))
    (hMSY : ∀ N m s y,
      (((C N).blockFullPMF (zeroBatteryStatePMF q) noiselessBinaryChannel (hM N)).map
        fun z ↦ (z.1, z.2.2.1, z.2.2.2)) (m, s, y) =
        (M N : ℝ≥0∞)⁻¹ *
          ∏ t : Fin N, condZeroOutPMF q α₁ (enc_U N m t) (s t, y t))
    (htyp : ∀ᶠ N in atTop, ∀ m : Fin (M N),
      enc_U N m ∈ InformationTheory.stronglyTypicalSet (zeroBatteryStrategyPMF p) N δ) :
    ∀ᶠ N in atTop, codePeakAoI q (hM N) (C N) ≤ c_p + ε := by
  set c : ℝ := 2 * (δ / 2) ^ 2 * (q * α₁) ^ 2 * (p / 4)
  have hc_pos : 0 < c := by positivity
  have hNp_ev : ∀ᶠ N : ℕ in atTop, 1 ≤ (δ / 2) * (N : ℝ) * p := by
    have hmul := (tendsto_const_mul_atTop_of_pos (by positivity : 0 < δ / 2 * p)).mpr
      tendsto_natCast_atTop_atTop
    filter_upwards [hmul.eventually (eventually_ge_atTop (1 : ℝ))] with N hN; linarith
  have hNexp_ev : ∀ᶠ N : ℕ in atTop, (N : ℝ) * Real.exp (-c * (N : ℝ)) ≤ ε / 2 := by
    have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 c hc_pos).comp
      tendsto_natCast_atTop_atTop
    have hcongr : Tendsto (fun N : ℕ ↦ (N : ℝ) * Real.exp (-c * (N : ℝ))) atTop (𝓝 0) :=
      ht.congr' (eventually_ge_atTop 1 |>.mono fun N _ ↦ by simp [Real.rpow_one])
    exact (hcongr.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 2))).mono fun _ h ↦ h.le
  filter_upwards [eventually_ge_atTop 2, hNp_ev, hNexp_ev, htyp] with N hN2 hNp hNexp htypN
  let P := (C N).blockFullPMF (zeroBatteryStatePMF q) noiselessBinaryChannel (hM N)
  let P_MSY := P.map fun z ↦ (z.1, z.2.2.1, z.2.2.2)
  let Q_m : Fin (M N) → PMF (Fin N → Bool) := fun m ↦ PMF.pi fun t : Fin N ↦
    if enc_U N m t then InformationTheory.bernoulliPMF (q * α₁) else PMF.pure false
  let e : (Fin (M N) × (Fin N → Bool) × (Fin N → Bool)) ≃
      (Fin (M N) × (Fin N → Bool)) × (Fin N → Bool) :=
    ⟨fun w ↦ ((w.1, w.2.2), w.2.1), fun w ↦ (w.1.1, w.2, w.1.2), fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hMY : ∀ m y, (P.map fun z ↦ (z.1, z.2.2.2)) (m, y) = (M N : ℝ≥0∞)⁻¹ * Q_m m y :=
    fun m y ↦ by
    rw [show (fun z : Fin (M N) × Fin (K N) × (Fin N → Bool) × (Fin N → Bool) ↦
        (z.1, z.2.2.2)) = (fun w ↦ (e w).1) ∘ (fun z ↦ (z.1, z.2.2.1, z.2.2.2)) from rfl,
      ← PMF.map_comp, pmf_map_fiber_sum P_MSY e (m, y)]
    simp_rw [show ∀ s : Fin N → Bool, P_MSY (e.symm ((m, y), s)) =
        (M N : ℝ≥0∞)⁻¹ * ∏ t : Fin N, condZeroOutPMF q α₁ (enc_U N m t) (s t, y t)
      from fun s ↦ hMSY N m s y, ← Finset.mul_sum,
      ← Fintype.prod_sum fun t s_t ↦ condZeroOutPMF q α₁ (enc_U N m t) (s_t, y t)]
    dsimp only [Q_m]; congr 1; refine Finset.prod_congr rfl fun t _ ↦ ?_
    rw [← PMF.map_snd_apply_fintype, map_snd_condZeroOutPMF,
      causalStateEffChannel_zeroBatteryRandEncoder hq0.le hq1 hα0.le hα1]
  rw [codePeakAoI_def, ← zeroBatteryStatePMF_def]
  change ∑ z, (P z).toReal * blockPeakAoI z.2.2.2 ≤ c_p + ε
  rw [sum_toReal_mul_comp P (fun z ↦ (z.1, z.2.2.2)) (fun w ↦ blockPeakAoI w.2),
    Fintype.sum_prod_type]
  have hrew : (∑ m : Fin (M N), ∑ y : Fin N → Bool,
      ((P.map fun z ↦ (z.1, z.2.2.2)) (m, y)).toReal * blockPeakAoI y) =
      ∑ m : Fin (M N), (M N : ℝ)⁻¹ * ∑ y : Fin N → Bool, (Q_m m y).toReal * blockPeakAoI y :=
    Finset.sum_congr rfl fun m _ ↦ by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [hMY m y, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, mul_assoc]
  rw [hrew]
  calc ∑ m : Fin (M N), (M N : ℝ)⁻¹ * ∑ y : Fin N → Bool, (Q_m m y).toReal * blockPeakAoI y
      ≤ ∑ _m : Fin (M N), (M N : ℝ)⁻¹ * (c_p + ε) :=
        Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_left
          (sum_pi_mul_blockPeakAoI_le hq0 hq1 hp0 hp1 hα0 hα1 hcp hε hδ0 hδ4 hδ_aoi
            hN2 hNp hNexp (htypN m))
          (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = c_p + ε := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
          mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (hM N).ne'), one_mul]

private lemma exists_good_delta_for_peak {I_S Δ_m q p α₁ ε : ℝ}
    (hq0 : 0 < q) (hp0 : 0 < p) (hα0 : 0 < α₁)
    (hI_nn : 0 ≤ I_S) (hI_le : I_S ≤ Δ_m) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 4 ∧ (1 + δ) * I_S ≤ Δ_m + ε ∧
      1 / ((1 - 2 * δ) * p * q * α₁) ≤ 1 / (p * q * α₁) + ε / 2 := by
  set r := p * q * α₁; have hr : 0 < r := by positivity
  set δ := min (ε / (2 * (I_S + 1))) (min (1 / 4) (ε * r / 8))
  have hδ0 : 0 < δ := lt_min (div_pos hε (by linarith)) (lt_min (by norm_num) (by positivity))
  have hδ4 : δ ≤ 1 / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_esu : (1 + δ) * I_S ≤ Δ_m + ε := by
    have h1 := mul_le_mul_of_nonneg_right (min_le_left _ _ : δ ≤ ε / (2 * (I_S + 1))) hI_nn
    have hdiv : ε / (2 * (I_S + 1)) * I_S ≤ ε / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith
    linarith
  have hδ_aoi : 1 / ((1 - 2 * δ) * p * q * α₁) ≤ 1 / (p * q * α₁) + ε / 2 := by
    have h12 : (1 : ℝ) / 2 ≤ 1 - 2 * δ := by linarith
    have hle_r : δ ≤ ε * r / 8 := (min_le_right _ _).trans (min_le_right _ _)
    have hdiff : 2 * δ * r ≤ (ε / 2) * ((1 - 2 * δ) * r) * r := by
      have h1 : 2 * δ ≤ (ε / 2) * (1 / 2) * r := by linarith
      have h2 : (ε / 2) * (1 / 2) * r ≤ (ε / 2) * (1 - 2 * δ) * r := by
        nlinarith [mul_nonneg (by positivity : 0 ≤ ε / 2) hr.le]
      nlinarith
    have hprod_pos : 0 < (1 - 2 * δ) * r := mul_pos (by linarith) hr
    rw [show (1 - 2 * δ) * p * q * α₁ = (1 - 2 * δ) * r by dsimp [r]; ring, div_le_iff₀ hprod_pos]
    change 1 ≤ (1 / r + ε / 2) * ((1 - 2 * δ) * r)
    field_simp [hr.ne']; nlinarith
  exact ⟨δ, hδ0, hδ4, hδ_esu, hδ_aoi⟩

/-- Peak-AoI-constrained randomized zero-battery masking achievability: every single-letter pair
`(R, Δ_m)` in `InCausalMaskRegion` for `(zeroBatteryStatePMF q, zeroBatteryStrategyPMF p,
zeroBatteryRandEncoder α₁)` with `1 / (p * q * α₁) ≤ c_p` is operationally achievable with peak AoI
asymptotically at most `c_p`. -/
theorem isZeroBatteryPeakMaskAchievable_of_randParams {c_p q p α₁ R Δ_m : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1) (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hα0 : 0 < α₁) (hα1 : α₁ ≤ 1)
    (hcp : zeroBatteryPeakAoI (q * α₁) p ≤ c_p)
    (hreg : InformationTheory.InCausalMaskRegion (zeroBatteryStatePMF q)
      (zeroBatteryStrategyPMF p) (zeroBatteryRandEncoder α₁) noiselessBinaryChannel R Δ_m) :
    IsZeroBatteryPeakMaskAchievable c_p q R Δ_m := by
  have hR0 : 0 ≤ R := ((InformationTheory.inCausalMaskRegion_iff _ _ _ _ _ _).mp hreg).1
  rw [isZeroBatteryPeakMaskAchievable_def]
  refine ⟨hR0, diagonalize_zeroBattery (q := q)
    (Inv := fun _ _ _ C ↦ IsZeroBatteryCausalCode C)
    (Q := fun ε N M _ hM C ↦ R - ε ≤ Real.logb 2 M / (N : ℝ) ∧
      C.blockESUReduction (InformationTheory.bernoulliPMF q) noiselessBinaryChannel hM ≤ Δ_m + ε ∧
      codePeakAoI q hM C ≤ c_p + ε)
    (fun hle H ↦ ⟨by linarith [H.1], by linarith [H.2.1], by linarith [H.2.2]⟩) ?_⟩
  intro ε hε
  obtain ⟨δ, hδ0, hδ4, hΔ_bound, hδ_aoi⟩ := exists_good_delta_for_peak hq0 hp0 hα0
    (InformationTheory.causalCondStateMutualInfoBits_nonneg _ _ _ _)
    ((InformationTheory.inCausalMaskRegion_iff _ _ _ _ _ _).mp hreg).2.2 hε
  obtain ⟨M, hM, enc_U, dec_U, hev⟩ := exists_eps_zeroMask_of_marginal hδ0 hΔ_bound hreg hε
    (K := fun N ↦ Fintype.card (Fin N → Bool))
    (fun _ _ enc_U dec_U ↦ mkZeroBatteryRandCode enc_U dec_U α₁) (fun _ _ _ _ ↦ rfl)
    (fun _ _ hM enc_U dec_U m s y ↦ map_msy_mkZeroBatteryRandCode q α₁ hM enc_U dec_U m s y)
  have hpeak_C := codePeakAoI_le_of_marginal hq0 hq1 hp0 hp1 hα0 hα1 hcp hε hδ0 hδ4 hδ_aoi
    hM enc_U (fun N ↦ mkZeroBatteryRandCode (enc_U N) (dec_U N) α₁)
    (fun N m s y ↦ map_msy_mkZeroBatteryRandCode q α₁ (hM N) (enc_U N) (dec_U N) m s y)
    (hev.mono fun _ H ↦ H.2.2.2)
  refine ⟨M, fun N ↦ Fintype.card (Fin N → Bool), hM,
    fun N ↦ mkZeroBatteryRandCode (enc_U N) (dec_U N) α₁,
    fun N ↦ isZeroBatteryCausalCode_mkZeroBatteryRandCode (enc_U N) (dec_U N) α₁, ?_⟩
  filter_upwards [hev, hpeak_C] with N H hpk_N
  exact ⟨H.1, H.2.1, H.2.2.1, hpk_N⟩

end PeakMaskingAchievability

/-! ### 4. Deterministic Operational Characterizations for Eq. (18) -/

section DeterministicMaskingEq18

private lemma exists_det_subseq_converse {q R Δ_m : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hR0 : 0 ≤ R) {M K : ℕ → ℕ} (hM : ∀ N, 0 < M N)
    (C : ∀ N, InfBatteryBlockCode N (M N) (K N))
    (hdet : ∀ N, (C N).IsDeterministic) (hC : ∀ N, IsZeroBatteryCausalCode (C N))
    (herr : Tendsto (fun N ↦ (C N).blockAvgError (InformationTheory.bernoulliPMF q)
      noiselessBinaryChannel (hM N)) atTop (𝓝 0))
    (hlim : ∀ δ > 0, ∀ᶠ N in atTop,
      R - δ ≤ Real.logb 2 (M N) / (N : ℝ) ∧
      (C N).blockESUReduction (InformationTheory.bernoulliPMF q)
        noiselessBinaryChannel (hM N) ≤ Δ_m + δ) :
    ∃ (p : ℝ) (pSeq : ℕ → ℝ) (φ : ℕ → ℕ),
      p ∈ Set.Icc (0 : ℝ) 1 ∧ (∀ N, pSeq N ∈ Set.Icc (0 : ℝ) 1) ∧
      StrictMono φ ∧ Tendsto (pSeq ∘ φ) atTop (𝓝 p) ∧
      InZeroBatteryMaskRegion q p R Δ_m ∧
      ∀ N : ℕ, 1 ≤ N → 1 / (1 / (N : ℝ) + q * pSeq N) ≤ codePeakAoI q (hM N) (C N) := by
  have hseq : ∀ N : ℕ, ∃ p ∈ Set.Icc (0 : ℝ) 1, 1 ≤ N →
      (1 - (C N).blockAvgError (InformationTheory.bernoulliPMF q) noiselessBinaryChannel (hM N)) *
          Real.logb 2 (M N) / (N : ℝ) ≤
        zeroBatteryMaxRate q p + 1 / (N : ℝ) ∧
      zeroBatteryMinMask q p ≤
        (C N).blockESUReduction (InformationTheory.bernoulliPMF q) noiselessBinaryChannel (hM N) +
          (1 + (C N).blockAvgError (InformationTheory.bernoulliPMF q) noiselessBinaryChannel
            (hM N) * Real.logb 2 (M N)) / (N : ℝ) ∧
      1 / (1 / (N : ℝ) + q * p) ≤ codePeakAoI q (hM N) (C N) := fun N ↦ by
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, fun h ↦ absurd h (by omega)⟩
    · obtain ⟨p, hp, h1, h2, h3⟩ := exists_avgTxProb_det_converse hq0 hq1 hN (hM N) (C N)
        (hdet N) (hC N)
      exact ⟨p, hp, fun _ ↦ ⟨h1, h2, h3⟩⟩
  choose pSeq hpMem hpBd using hseq
  obtain ⟨p, hpIcc, φ, hφ_mono, hφ_lim⟩ := isCompact_Icc.tendsto_subseq hpMem
  have hR_le : R ≤ zeroBatteryMaxRate q p := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set δ := min (ε / 4) (1 / 2); have hδ : 0 < δ := by positivity
    have hRate := hφ_mono.tendsto_atTop.eventually (hlim δ hδ)
    have hErr := (herr.comp hφ_mono.tendsto_atTop).eventually
      (Metric.ball_mem_nhds 0 (by positivity : (0 : ℝ) < ε / (4 * (R + 1))))
    have hInv := (tendsto_one_div_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop).eventually
      (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 4))
    have hCont := ((continuous_zeroBatteryMaxRate q).continuousAt.tendsto.comp hφ_lim).eventually
      (gt_mem_nhds (by linarith : zeroBatteryMaxRate q p < zeroBatteryMaxRate q p + ε / 4))
    obtain ⟨k, hk1, hkR, hkE, hkI, hkC⟩ :=
      ((hφ_mono.tendsto_atTop.eventually (eventually_ge_atTop 1)).and
        (hRate.and (hErr.and (hInv.and hCont)))).exists
    have hbd := (hpBd (φ k) hk1).1
    dsimp only [Function.comp_apply] at hkI hkC
    have herr_le : (C (φ k)).blockAvgError (InformationTheory.bernoulliPMF q)
        noiselessBinaryChannel (hM (φ k)) < ε / (4 * (R + 1)) := by
      simpa [Real.dist_eq, abs_of_nonneg ((C (φ k)).blockAvgError_nonneg _ _ _)] using hkE
    have herr_le1 : (C (φ k)).blockAvgError (InformationTheory.bernoulliPMF q)
        noiselessBinaryChannel (hM (φ k)) ≤ 1 :=
      (C (φ k)).blockAvgError_le_one _ _ _
    have hprod := mul_le_mul_of_nonneg_left hkR.1 (sub_nonneg.mpr herr_le1)
    have hmul_err : (C (φ k)).blockAvgError (InformationTheory.bernoulliPMF q)
        noiselessBinaryChannel (hM (φ k)) * (R - δ) ≤ ε / 4 := by
      have h1 := mul_le_mul_of_nonneg_left (by linarith : R - δ ≤ R + 1)
        ((C (φ k)).blockAvgError_nonneg (InformationTheory.bernoulliPMF q)
          noiselessBinaryChannel (hM (φ k)))
      have h3 : ε / (4 * (R + 1)) * (R + 1) = ε / 4 := by field_simp [(by linarith : R + 1 ≠ 0)]
      nlinarith [herr_le.le, h1]
    have hsplit : R - δ =
        (1 - (C (φ k)).blockAvgError (InformationTheory.bernoulliPMF q)
          noiselessBinaryChannel (hM (φ k))) * (R - δ) +
        (C (φ k)).blockAvgError (InformationTheory.bernoulliPMF q)
          noiselessBinaryChannel (hM (φ k)) * (R - δ) := by ring
    rw [mul_div_assoc] at hbd; linarith [min_le_left (ε / 4) (1 / 2), hsplit]
  have hMask_le : zeroBatteryMinMask q p ≤ Δ_m := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hLim := hφ_mono.tendsto_atTop.eventually (hlim (ε / 4) (by positivity))
    have hErr := (herr.comp hφ_mono.tendsto_atTop).eventually
      (Metric.ball_mem_nhds 0 (by positivity : (0 : ℝ) < min (1 / 2) (ε / 16)))
    have hInv := (tendsto_one_div_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop).eventually
      (gt_mem_nhds (by positivity : (0 : ℝ) < min 1 (ε / 4)))
    have hCont := (((continuous_id.mul continuous_const).continuousAt (x := p)).tendsto.comp
      hφ_lim).eventually (lt_mem_nhds (by linarith :
        p * InformationTheory.realBinaryEntropyBits q - ε / 4 <
          p * InformationTheory.realBinaryEntropyBits q))
    obtain ⟨k, hk1, hkL, hkE, hkI, hkC⟩ :=
      ((hφ_mono.tendsto_atTop.eventually (eventually_ge_atTop 1)).and
        (hLim.and (hErr.and (hInv.and hCont)))).exists
    have hbd := (hpBd (φ k) hk1).2.1
    dsimp only [Function.comp_apply, Pi.mul_apply, id_eq] at hkI hkC
    have herr_lt : (C (φ k)).blockAvgError (InformationTheory.bernoulliPMF q)
        noiselessBinaryChannel (hM (φ k)) < min (1 / 2) (ε / 16) := by
      simpa [Real.dist_eq, abs_of_nonneg ((C (φ k)).blockAvgError_nonneg _ _ _)] using hkE
    have hfan := (C (φ k)).blockAvgError_mul_logb_div_le hk1 (hM (φ k))
      (InformationTheory.bernoulliPMF q) noiselessBinaryChannel
      (herr_lt.trans_le ((min_le_left _ _).trans (by norm_num)))
    have hcard : Real.logb 2 (Fintype.card Bool) = 1 := by simp [Real.logb_self_eq_one]
    rw [hcard] at hfan
    have hfan_le : (C (φ k)).blockAvgError (InformationTheory.bernoulliPMF q)
          noiselessBinaryChannel (hM (φ k)) * Real.logb 2 (M (φ k)) / (φ k : ℝ) ≤ ε / 4 := by
      have hden : (1 : ℝ) / 2 ≤ 1 - (C (φ k)).blockAvgError (InformationTheory.bernoulliPMF q)
          noiselessBinaryChannel (hM (φ k)) := by linarith [min_le_left (1 / 2) (ε / 16)]
      have hnum : 1 + 1 / (φ k : ℝ) ≤ 2 := by linarith [min_le_left (1 : ℝ) (ε / 4)]
      have hfrac : (1 + 1 / (φ k : ℝ)) / (1 - (C (φ k)).blockAvgError
          (InformationTheory.bernoulliPMF q) noiselessBinaryChannel (hM (φ k))) ≤ 4 := by
        rw [div_le_iff₀ (by linarith)]; linarith
      have hprod := mul_le_mul_of_nonneg_left hfrac ((C (φ k)).blockAvgError_nonneg
        (InformationTheory.bernoulliPMF q) noiselessBinaryChannel (hM (φ k)))
      linarith [hfan, min_le_right (1 / 2) (ε / 16)]
    rw [add_div] at hbd; rw [zeroBatteryMinMask_def] at hbd ⊢
    linarith [hkL.2, min_le_right (1 : ℝ) (ε / 4)]
  exact ⟨p, pSeq, φ, hpIcc, hpMem, hφ_mono, hφ_lim,
    (inZeroBatteryMaskRegion_iff q p R Δ_m).mpr ⟨hR0, hR_le, hMask_le⟩,
    fun N hN ↦ (hpBd N hN).2.2⟩

/-- Deterministic converse for unconstrained Section IV Eq. (18) state masking: every pair
`(R, Δ_m)` achievable by deterministic zero-battery causal codes lies in
`InZeroBatteryMaskRegion q p R Δ_m` for some `p ∈ [0, 1]`. -/
theorem isZeroBatteryDetMaskAchievable_imp {q R Δ_m : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (h : IsZeroBatteryDetMaskAchievable q R Δ_m) :
    ∃ p ∈ Set.Icc (0 : ℝ) 1, InZeroBatteryMaskRegion q p R Δ_m := by
  rw [isZeroBatteryDetMaskAchievable_def] at h
  rcases h with ⟨hR0, M, K, hM, C, hdet, hC, herr, hlim⟩
  obtain ⟨p, _, _, hpIcc, _, _, _, hreg, _⟩ :=
    exists_det_subseq_converse hq0 hq1 hR0 hM C hdet hC herr hlim
  exact ⟨p, hpIcc, hreg⟩

/-- Full operational equivalence for unconstrained Section IV Eq. (18) deterministic zero-battery
state masking. -/
theorem isZeroBatteryDetMaskAchievable_iff {q R Δ_m : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    IsZeroBatteryDetMaskAchievable q R Δ_m ↔
      ∃ p ∈ Set.Icc (0 : ℝ) 1, InZeroBatteryMaskRegion q p R Δ_m := by
  constructor
  · exact isZeroBatteryDetMaskAchievable_imp hq0 hq1
  · rintro ⟨p, ⟨hp0, hp1⟩, hreg⟩
    have hR0 : 0 ≤ R := ((inZeroBatteryMaskRegion_iff q p R Δ_m).mp hreg).1
    have hregC := (inCausalMaskRegion_zeroBattery_iff hq0 hq1 hp0 hp1 R Δ_m).mpr hreg
    rw [← zeroBatteryRandEncoder_one] at hregC
    obtain ⟨M, K, hM, C, hInv, herr, hlim⟩ := diagonalize_zeroBattery (q := q)
      (Inv := fun _ _ _ C ↦ C.IsDeterministic ∧ IsZeroBatteryCausalCode C)
      (Q := fun ε N M _ hM C ↦ R - ε ≤ Real.logb 2 M / (N : ℝ) ∧
        C.blockESUReduction (InformationTheory.bernoulliPMF q) noiselessBinaryChannel hM ≤
          Δ_m + ε)
      (fun hle H ↦ ⟨by linarith [H.1], by linarith [H.2]⟩) fun ε hε ↦ by
        obtain ⟨hδ, hΔ⟩ := esu_delta_bound
          (InformationTheory.causalCondStateMutualInfoBits_nonneg _ _ _ _)
          ((InformationTheory.inCausalMaskRegion_iff _ _ _ _ _ _).mp hregC).2.2 hε
        obtain ⟨M, hM, enc_U, dec_U, hev⟩ := exists_eps_zeroMask_of_marginal hδ hΔ hregC hε
          (K := fun _ ↦ 1) (fun _ _ enc_U dec_U ↦ mkZeroBatteryDetCode enc_U dec_U)
          (fun _ _ _ _ ↦ rfl)
          (fun _ _ hM enc_U dec_U m s y ↦ map_msy_mkZeroBatteryDetCode q hM enc_U dec_U m s y)
        exact ⟨M, fun _ ↦ 1, hM, fun N ↦ mkZeroBatteryDetCode (enc_U N) (dec_U N),
          fun N ↦ ⟨isDeterministic_mkZeroBatteryDetCode (enc_U N) (dec_U N),
            isZeroBatteryCausalCode_mkZeroBatteryDetCode (enc_U N) (dec_U N)⟩,
          hev.mono fun _ H ↦ ⟨H.1, H.2.1, H.2.2.1⟩⟩
    rw [isZeroBatteryDetMaskAchievable_def]
    exact ⟨hR0, M, K, hM, C, fun N ↦ (hInv N).1, fun N ↦ (hInv N).2, herr, hlim⟩

/-- Sharp deterministic converse for peak-AoI-constrained Section IV Eq. (18): every achievable
`(R, Δ_m)` under deterministic zero-battery causal codes with peak AoI `≤ c_p` admits
`p ∈ Set.Ioc (0 : ℝ) 1` (`0 < p ≤ 1`) satisfying `InZeroBatteryMaskRegion q p R Δ_m` and
`zeroBatteryPeakAoI q p ≤ c_p` (ruling out totalized-division `p = 0`). -/
theorem isZeroBatteryDetPeakMaskAchievable_imp_ioc {c_p q R Δ_m : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1) (hcp : 0 < c_p)
    (h : IsZeroBatteryDetPeakMaskAchievable c_p q R Δ_m) :
    ∃ p ∈ Set.Ioc (0 : ℝ) 1,
      InZeroBatteryMaskRegion q p R Δ_m ∧ zeroBatteryPeakAoI q p ≤ c_p := by
  rw [isZeroBatteryDetPeakMaskAchievable_def] at h
  rcases h with ⟨hR0, M, K, hM, C, hdet, hC, herr, hlim⟩
  obtain ⟨p, pSeq, φ, hpIcc, hpMem, hφ_mono, hφ_lim, hreg, hPeak_bd⟩ :=
    exists_det_subseq_converse hq0.le hq1 hR0 hM C hdet hC herr
      (fun δ hδ ↦ (hlim δ hδ).mono fun _ H ↦ ⟨H.1, H.2.1⟩)
  have h1_le : 1 ≤ c_p * (q * p) := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set δ := ε / (2 * (q + 1) + 2); have hδ : 0 < δ := by positivity
    have hLim := hφ_mono.tendsto_atTop.eventually (hlim δ hδ)
    have hInv := (tendsto_one_div_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop).eventually
      (gt_mem_nhds (by positivity : (0 : ℝ) < ε / (4 * (c_p + 1))))
    have hP := hφ_lim.eventually (gt_mem_nhds (lt_add_of_pos_right p
      (by positivity : (0 : ℝ) < ε / (4 * (c_p + 1) * (q + 1)))))
    obtain ⟨k, hk1, hkL, hkI, hkP⟩ :=
      ((hφ_mono.tendsto_atTop.eventually (eventually_ge_atTop 1)).and
        (hLim.and (hInv.and hP))).exists
    have hbd := hPeak_bd (φ k) hk1
    dsimp only [Function.comp_apply] at hkI hkP
    have hden_pos : 0 < 1 / (φ k : ℝ) + q * pSeq (φ k) := by
      have hpos : (0 : ℝ) < (φ k : ℝ) := by exact_mod_cast hk1
      have hqp : 0 ≤ q * pSeq (φ k) := mul_nonneg hq0.le (hpMem (φ k)).1
      positivity
    have hmul : 1 ≤ (c_p + δ) * (1 / (φ k : ℝ) + q * pSeq (φ k)) :=
      (div_le_iff₀ hden_pos).mp (hbd.trans hkL.2.2)
    have hδ_le : δ * (1 / (φ k : ℝ) + q * pSeq (φ k)) ≤ ε / 2 := by
      have hinv1 : 1 / (φ k : ℝ) ≤ 1 := (div_le_one (by exact_mod_cast hk1)).mpr
        (by exact_mod_cast hk1)
      have hsum_le : 1 / (φ k : ℝ) + q * pSeq (φ k) ≤ q + 1 := by nlinarith [(hpMem (φ k)).2]
      have h1 := mul_le_mul_of_nonneg_left hsum_le hδ.le
      have h2 : δ * (q + 1) ≤ ε / 2 := by
        dsimp only [δ]; rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      linarith
    have hc_inv : c_p * (1 / (φ k : ℝ)) ≤ ε / 4 := by
      have h1 := mul_le_mul_of_nonneg_left hkI.le hcp.le
      have h2 : c_p * (ε / (4 * (c_p + 1))) ≤ ε / 4 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      linarith
    have hc_p : c_p * q * (pSeq (φ k) - p) ≤ ε / 4 := by
      have h1 := mul_le_mul_of_nonneg_left (by linarith : pSeq (φ k) - p ≤
        ε / (4 * (c_p + 1) * (q + 1))) (mul_nonneg hcp.le hq0.le)
      have h2 : c_p * q * (ε / (4 * (c_p + 1) * (q + 1))) ≤ ε / 4 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [mul_nonneg hcp.le hq0.le]
      linarith
    nlinarith
  have hp_pos : 0 < p := by
    rcases hpIcc.1.eq_or_lt with h0 | hp
    · rw [← h0, mul_zero, mul_zero] at h1_le; linarith
    · exact hp
  have hPeak_le : zeroBatteryPeakAoI q p ≤ c_p := by
    rw [zeroBatteryPeakAoI_def, div_le_iff₀ (mul_pos hp_pos hq0)]; linarith
  exact ⟨p, ⟨hp_pos, hpIcc.2⟩, hreg, hPeak_le⟩

/-- Full operational equivalence for peak-AoI-constrained Section IV Eq. (18) deterministic
zero-battery state masking (with `p ∈ Set.Ioc (0 : ℝ) 1` excluding totalized `1 / 0 = 0`). -/
theorem isZeroBatteryDetPeakMaskAchievable_iff {c_p q R Δ_m : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1) (hcp : 0 < c_p) :
    IsZeroBatteryDetPeakMaskAchievable c_p q R Δ_m ↔
      ∃ p ∈ Set.Ioc (0 : ℝ) 1,
        InZeroBatteryMaskRegion q p R Δ_m ∧ zeroBatteryPeakAoI q p ≤ c_p := by
  constructor
  · exact isZeroBatteryDetPeakMaskAchievable_imp_ioc hq0 hq1 hcp
  · rintro ⟨p, ⟨hp0, hp1⟩, hreg, hpeak⟩
    have hR0 : 0 ≤ R := ((inZeroBatteryMaskRegion_iff q p R Δ_m).mp hreg).1
    have hregC := (inCausalMaskRegion_zeroBattery_iff hq0.le hq1 hp0.le hp1 R Δ_m).mpr hreg
    rw [← zeroBatteryRandEncoder_one] at hregC
    have hpeak' : zeroBatteryPeakAoI (q * 1) p ≤ c_p := by rwa [mul_one]
    obtain ⟨M, K, hM, C, hInv, herr, hlim⟩ := diagonalize_zeroBattery (q := q)
      (Inv := fun _ _ _ C ↦ C.IsDeterministic ∧ IsZeroBatteryCausalCode C)
      (Q := fun ε N M _ hM C ↦ R - ε ≤ Real.logb 2 M / (N : ℝ) ∧
        C.blockESUReduction (InformationTheory.bernoulliPMF q) noiselessBinaryChannel hM ≤
          Δ_m + ε ∧
        codePeakAoI q hM C ≤ c_p + ε)
      (fun hle H ↦ ⟨by linarith [H.1], by linarith [H.2.1], by linarith [H.2.2]⟩) fun ε hε ↦ by
        obtain ⟨δ, hδ0, hδ4, hΔ_bound, hδ_aoi⟩ := exists_good_delta_for_peak hq0 hp0 zero_lt_one
          (InformationTheory.causalCondStateMutualInfoBits_nonneg _ _ _ _)
          ((InformationTheory.inCausalMaskRegion_iff _ _ _ _ _ _).mp hregC).2.2 hε
        obtain ⟨M, hM, enc_U, dec_U, hev⟩ := exists_eps_zeroMask_of_marginal hδ0 hΔ_bound hregC hε
          (K := fun _ ↦ 1) (fun _ _ enc_U dec_U ↦ mkZeroBatteryDetCode enc_U dec_U)
          (fun _ _ _ _ ↦ rfl)
          (fun _ _ hM enc_U dec_U m s y ↦ map_msy_mkZeroBatteryDetCode q hM enc_U dec_U m s y)
        have hpeak_C := codePeakAoI_le_of_marginal hq0 hq1 hp0 hp1 zero_lt_one le_rfl hpeak' hε
          hδ0 hδ4 hδ_aoi hM enc_U (fun N ↦ mkZeroBatteryDetCode (enc_U N) (dec_U N))
          (fun N m s y ↦
            map_msy_mkZeroBatteryDetCode q (hM N) (enc_U N) (dec_U N) m s y)
          (hev.mono fun _ H ↦ H.2.2.2)
        refine ⟨M, fun _ ↦ 1, hM, fun N ↦ mkZeroBatteryDetCode (enc_U N) (dec_U N),
          fun N ↦ ⟨isDeterministic_mkZeroBatteryDetCode (enc_U N) (dec_U N),
            isZeroBatteryCausalCode_mkZeroBatteryDetCode (enc_U N) (dec_U N)⟩, ?_⟩
        filter_upwards [hev, hpeak_C] with N H hpk_N
        exact ⟨H.1, H.2.1, H.2.2.1, hpk_N⟩
    rw [isZeroBatteryDetPeakMaskAchievable_def]
    exact ⟨hR0, M, K, hM, C, fun N ↦ (hInv N).1, fun N ↦ (hInv N).2, herr, hlim⟩

end DeterministicMaskingEq18

end Papers.arxiv_2202_11682

end
