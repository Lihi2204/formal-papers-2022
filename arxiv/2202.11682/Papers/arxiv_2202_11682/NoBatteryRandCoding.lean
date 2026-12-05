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

public import Papers.arxiv_2202_11682.NoBatteryCoding

import PaperLib.InformationTheory.ChannelCapacity.CausalStateAmplification
import PaperLib.InformationTheory.ChannelCapacity.CausalStateConverse
import PaperLib.InformationTheory.Entropy.Typicality
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Zero-Battery Operational Coding Equivalences and Randomized Masking Codes

Operational coding theorems for Section IV (*No Battery Case: $B_{\max} = 0$*) of Omur Ozel,
Aylin Yener, and Sennur Ulukus, *"State Amplification and Masking While Timely Updating"*
(`arXiv:2202.11682v1`):

1. **Finite-horizon peak-AoI lower bound and converses**: Cauchy–Schwarz lower bound on
   `codePeakAoI`, simultaneous deterministic slotwise converse coupling rate, masking ESU, and
   `codePeakAoI` through a single average transmission probability $p_N \in [0, 1]$, full
   operational equivalence for Eq. (17) state amplification (both general and deterministic causal
   codes), and the deterministic peak-AoI-constrained Eq. (18) converse.

All proofs use standard Lean axioms only.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter Set MeasureTheory

namespace Papers.arxiv_2202_11682

/-! ### 1. Finite-Horizon Peak-AoI Lower Bound, Converses, and Eq. (17) Equivalence -/

section OperationalConversesAndEq17

private lemma sum_toReal_pmf_one {α : Type*} [Fintype α] (P : PMF α) :
    ∑ a : α, (P a).toReal = 1 := by
  have h : (∑ a : α, P a) = 1 := by simpa [tsum_fintype] using P.tsum_coe
  rw [← ENNReal.toReal_sum (fun a _ ↦ P.apply_ne_top a), h, ENNReal.toReal_one]

/-- Cauchy–Schwarz finite-horizon peak-AoI lower bound: for any block code `C` of length `N > 0`,
`1 / (1 / N + r_N) ≤ codePeakAoI q hM C`, where `r_N` is the expected fraction of `true` outputs.
-/
theorem inv_le_codePeakAoI {q : ℝ} {N M K : ℕ} (hN : 0 < N) (hM : 0 < M)
    (C : InfBatteryBlockCode N M K) :
    1 / (1 / (N : ℝ) +
      (∑ z : Fin M × Fin K × (Fin N → Bool) × (Fin N → Bool),
        (C.blockFullPMF (InformationTheory.bernoulliPMF q) noiselessBinaryChannel hM z).toReal *
          (∑ t : Fin N, if z.2.2.2 t then (1 : ℝ) else 0)) / (N : ℝ)) ≤
      codePeakAoI q hM C := by
  let P := C.blockFullPMF (InformationTheory.bernoulliPMF q) noiselessBinaryChannel hM
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set Ecnt : ℝ := ∑ z, (P z).toReal * (blockUpdateCount z.2.2.2 : ℝ)
  set Er : ℝ := ∑ z, (P z).toReal * (∑ t : Fin N, if z.2.2.2 t then (1 : ℝ) else 0)
  have hcnt_pos : ∀ z : Fin M × Fin K × (Fin N → Bool) × (Fin N → Bool),
      (0 : ℝ) < (blockUpdateCount z.2.2.2 : ℝ) := fun z ↦
    Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one (one_le_blockUpdateCount z.2.2.2))
  have hcnt_le : ∀ x : Fin N → Bool,
      (blockUpdateCount x : ℝ) ≤ 1 + ∑ t : Fin N, if x t then (1 : ℝ) else 0 := fun x ↦ by
    rw [blockUpdateCount_def, Nat.cast_add, Nat.cast_one, Nat.cast_sum]
    refine add_le_add le_rfl ?_
    have hsum : (∑ t ∈ Finset.range (N - 1), (extBoolBlock x t : ℝ)) ≤
        ∑ t ∈ Finset.range N, (extBoolBlock x t : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le N 1))
        (fun _ _ _ ↦ Nat.cast_nonneg _)
    refine hsum.trans_eq ?_
    rw [← Fin.sum_univ_eq_sum_range (fun t ↦ (extBoolBlock x t : ℝ))]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    simp only [extBoolBlock_apply, t.2, ↓reduceDIte]
    cases x t <;> simp
  have hEcnt_le : Ecnt ≤ 1 + Er := by
    calc Ecnt ≤ ∑ z, (P z).toReal * (1 + ∑ t : Fin N, if z.2.2.2 t then (1 : ℝ) else 0) :=
          Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left (hcnt_le z.2.2.2)
            ENNReal.toReal_nonneg
      _ = (∑ z, (P z).toReal) + Er := by
          simp_rw [mul_add, mul_one, Finset.sum_add_distrib]; rfl
      _ = 1 + Er := by rw [sum_toReal_pmf_one]
  have hEcnt_pos : 0 < Ecnt := by
    have h1 : (1 : ℝ) ≤ Ecnt := by
      calc (1 : ℝ) = ∑ z, (P z).toReal * 1 := by
            simp_rw [mul_one]; exact (sum_toReal_pmf_one P).symm
        _ ≤ Ecnt := Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left
            (by exact_mod_cast one_le_blockUpdateCount z.2.2.2) ENNReal.toReal_nonneg
    linarith
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun z : Fin M × Fin K × (Fin N → Bool) × (Fin N → Bool) ↦
      Real.sqrt ((P z).toReal * (blockUpdateCount z.2.2.2 : ℝ)))
    (fun z : Fin M × Fin K × (Fin N → Bool) × (Fin N → Bool) ↦
      Real.sqrt ((P z).toReal / (blockUpdateCount z.2.2.2 : ℝ)))
  have hlhs : (∑ z, Real.sqrt ((P z).toReal * (blockUpdateCount z.2.2.2 : ℝ)) *
      Real.sqrt ((P z).toReal / (blockUpdateCount z.2.2.2 : ℝ))) = 1 := by
    have hterm : ∀ z, Real.sqrt ((P z).toReal * (blockUpdateCount z.2.2.2 : ℝ)) *
        Real.sqrt ((P z).toReal / (blockUpdateCount z.2.2.2 : ℝ)) = (P z).toReal := fun z ↦ by
      rw [← Real.sqrt_mul (mul_nonneg ENNReal.toReal_nonneg (hcnt_pos z).le),
        show (P z).toReal * (blockUpdateCount z.2.2.2 : ℝ) *
          ((P z).toReal / (blockUpdateCount z.2.2.2 : ℝ)) = (P z).toReal * (P z).toReal by
          field_simp [(hcnt_pos z).ne'],
        Real.sqrt_mul_self ENNReal.toReal_nonneg]
    simp_rw [hterm]; exact sum_toReal_pmf_one P
  have hrhs1 : (∑ z, Real.sqrt ((P z).toReal * (blockUpdateCount z.2.2.2 : ℝ)) ^ 2) = Ecnt :=
    Finset.sum_congr rfl fun z _ ↦
      Real.sq_sqrt (mul_nonneg ENNReal.toReal_nonneg (hcnt_pos z).le)
  have hrhs2 : (∑ z, Real.sqrt ((P z).toReal / (blockUpdateCount z.2.2.2 : ℝ)) ^ 2) =
      codePeakAoI q hM C / (N : ℝ) := by
    rw [codePeakAoI_def, Finset.sum_div]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [Real.sq_sqrt (div_nonneg ENNReal.toReal_nonneg (hcnt_pos z).le), blockPeakAoI_def]
    dsimp only [P]; field_simp [hNpos.ne']
  rw [hlhs, one_pow, hrhs1, hrhs2] at hCS
  have h1 : (N : ℝ) / Ecnt ≤ codePeakAoI q hM C := by
    rw [div_le_iff₀ hEcnt_pos]
    have hmul : (N : ℝ) ≤ Ecnt * codePeakAoI q hM C := by
      have hcs' : (N : ℝ) * 1 ≤ (N : ℝ) * (Ecnt * (codePeakAoI q hM C / (N : ℝ))) :=
        mul_le_mul_of_nonneg_left hCS hNpos.le
      rw [mul_one, mul_left_comm, mul_div_cancel₀ _ hNpos.ne'] at hcs'
      exact hcs'
    linarith
  have hden_pos : 0 < 1 / (N : ℝ) + Er / (N : ℝ) := by
    have hEr0 : 0 ≤ Er := Finset.sum_nonneg fun z _ ↦ mul_nonneg ENNReal.toReal_nonneg
      (Finset.sum_nonneg fun t _ ↦ by split_ifs <;> norm_num)
    positivity
  have h2 : 1 / (1 / (N : ℝ) + Er / (N : ℝ)) ≤ (N : ℝ) / Ecnt := by
    rw [← add_div, one_div_div]
    exact div_le_div_of_nonneg_left hNpos.le hEcnt_pos hEcnt_le
  exact h2.trans h1

private lemma map_msg_state_blockFullPMF {q : ℝ} {N M K : ℕ} (hM : 0 < M)
    (C : InfBatteryBlockCode N M K) :
    (C.blockFullPMF (InformationTheory.bernoulliPMF q) noiselessBinaryChannel hM).map
        (fun z ↦ (z.1, z.2.2.1)) =
      (@PMF.uniformFintype (Fin M) _ (Fin.pos_iff_nonempty.mp hM)).bind fun m ↦
        (PMF.pi fun _ : Fin N ↦ InformationTheory.bernoulliPMF q).map fun s ↦ (m, s) := by
  have _ : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
  rw [InformationTheory.CausalStateBlockCode.blockFullPMF_def, PMF.map_bind]
  congr 1; funext m; rw [PMF.map_bind]
  rw [show (fun k : Fin K ↦ ((PMF.pi fun _ : Fin N ↦ InformationTheory.bernoulliPMF q).bind
      fun s ↦ (PMF.pi fun t : Fin N ↦ noiselessBinaryChannel
        (C.encoder t m k (InformationTheory.statePrefix t s)) (s t)).map
          fun y ↦ (m, k, s, y)).map fun z ↦ (z.1, z.2.2.1)) =
      fun _ ↦ (PMF.pi fun _ : Fin N ↦ InformationTheory.bernoulliPMF q).map fun s ↦ (m, s) by
    funext k; rw [PMF.map_bind, ← PMF.bind_pure_comp]
    congr 1; funext s; rw [PMF.map_comp]; dsimp only [Function.comp_def]
    exact PMF.map_const _ (m, s)]
  exact PMF.bind_const _ _

private lemma map_msg_state_apply {q : ℝ} {N M K : ℕ} (hM : 0 < M)
    (C : InfBatteryBlockCode N M K) (m : Fin M) (s : Fin N → Bool) :
    ((C.blockFullPMF (InformationTheory.bernoulliPMF q) noiselessBinaryChannel hM).map
        fun z ↦ (z.1, z.2.2.1)) (m, s) =
      (M : ℝ≥0∞)⁻¹ * ∏ t : Fin N, InformationTheory.bernoulliPMF q (s t) := by
  have _ : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
  rw [map_msg_state_blockFullPMF, PMF.bind_apply, tsum_eq_single m]
  · rw [PMF.map_apply, tsum_eq_single s]
    · simp [PMF.uniformFintype_apply, Fintype.card_fin, PMF.pi_apply]
    · intro s' hs'; simp [hs'.symm]
  · intro m' hm'
    rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun s' ↦ by simp [hm'.symm], mul_zero]

private lemma condEntropyRVBits_eq_zero_of_det {Ω α β : Type*} [Fintype α] [Fintype β]
    (P : PMF Ω) (U : Ω → α) (V : Ω → β) (g : β → α)
    (hdet : ∀ ω, P ω ≠ 0 → U ω = g (V ω)) :
    InformationTheory.condEntropyRVBits P U V = 0 := by
  classical
  rw [InformationTheory.condEntropyRVBits_def, InformationTheory.pmfCondEntropyReal_def,
    div_eq_zero_iff]
  left; refine Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun a _ ↦ ?_
  by_cases ha : a = g b
  · subst ha
    have heq : (P.map fun ω ↦ (U ω, V ω)) (g b, b) =
      ((P.map fun ω ↦ (U ω, V ω)).map Prod.snd) b := by
      rw [PMF.map_comp, PMF.map_apply, PMF.map_apply]
      refine tsum_congr fun ω ↦ ?_
      by_cases hP : P ω = 0
      · simp [hP]
      · by_cases hV : b = V ω
        · subst hV; simp [hdet ω hP]
        · simp [hV]
    rw [heq]; simp
  · have hz : (P.map fun ω ↦ (U ω, V ω)) (a, b) = 0 := by
      rw [PMF.map_apply, tsum_eq_zero_iff]; intro ω
      by_cases hP : P ω = 0
      · simp [hP]
      · split_ifs with h
        · rcases Prod.mk.inj h with ⟨hU, hV⟩
          exact absurd (hU.trans ((hdet ω hP).trans (congrArg g hV.symm))) ha
        · rfl
    simp [hz]

private lemma condEntropyRVBits_le_of_support_eq {Ω α β γ : Type*}
    [Fintype α] [Fintype β] [Fintype γ] (P : PMF Ω) (U : Ω → α) (V : Ω → β) (W : Ω → γ)
    (f : β → γ) (hf : ∀ ω, P ω ≠ 0 → W ω = f (V ω)) :
    InformationTheory.condEntropyRVBits P U V ≤ InformationTheory.condEntropyRVBits P U W := by
  have h1 : InformationTheory.condEntropyRVBits P U (fun ω ↦ f (V ω)) =
      InformationTheory.condEntropyRVBits P U W := by
    rw [InformationTheory.condEntropyRVBits_def, InformationTheory.condEntropyRVBits_def]
    congr 2; ext ⟨a, c⟩; rw [PMF.map_apply, PMF.map_apply]
    refine tsum_congr fun ω ↦ ?_
    by_cases hP : P ω = 0
    · simp [hP]
    · rw [hf ω hP]
  rw [← h1]; exact InformationTheory.condEntropyRVBits_le_comp_right P U V f

private lemma slot_bool_and_eval {Ω γ : Type*} [Fintype γ] {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (P : PMF Ω) (W : Ω → γ) (S : Ω → Bool) (b : γ → Bool)
    (hind : ∀ w s, (P.map fun ω ↦ (W ω, S ω)) (w, s) =
      (P.map W) w * InformationTheory.bernoulliPMF q s) :
    let p_t := ((P.map W).map b true).toReal
    P.map (fun ω ↦ b (W ω) && S ω) = InformationTheory.bernoulliPMF (q * p_t) ∧
    InformationTheory.condEntropyRVBits P (fun ω ↦ b (W ω) && S ω) W =
      p_t * InformationTheory.realBinaryEntropyBits q := by
  classical
  set p_t := ((P.map W).map b true).toReal
  have hp0 : 0 ≤ p_t := ENNReal.toReal_nonneg
  have hp1 : p_t ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top (((P.map W).map b).coe_le_one true)
  have hqp0 : 0 ≤ q * p_t := mul_nonneg hq0 hp0
  have hqp1 : q * p_t ≤ 1 := (mul_le_of_le_one_right hq0 hp1).trans hq1
  have hjoint : ∀ y w, (P.map fun ω ↦ (b (W ω) && S ω, W ω)) (y, w) =
      (P.map W) w * (if b w then InformationTheory.bernoulliPMF q y else PMF.pure false y) := by
    intro y w
    rw [show (fun ω ↦ (b (W ω) && S ω, W ω)) =
        (fun z : γ × Bool ↦ (b z.1 && z.2, z.1)) ∘ (fun ω ↦ (W ω, S ω)) from rfl,
      ← PMF.map_comp, PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single w]
    · rw [Fintype.sum_bool, hind w true, hind w false]
      cases hbw : b w <;> cases y <;> simp only [Bool.true_and, Bool.false_and, Prod.mk.injEq,
        and_true, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, PMF.pure_apply,
        add_zero, zero_add, mul_one, mul_zero]
      rw [← mul_add, show InformationTheory.bernoulliPMF q true +
          InformationTheory.bernoulliPMF q false = 1 by
        simpa [Fintype.sum_bool, tsum_fintype] using (InformationTheory.bernoulliPMF q).tsum_coe,
        mul_one]
    · intro w' _ hw'
      refine Finset.sum_eq_zero fun s _ ↦ by simp [hw'.symm]
    · intro h; exact absurd (Finset.mem_univ w) h
  have hpt_sum : ∑ w : γ, (if b w then (P.map W w).toReal else 0) = p_t := by
    dsimp only [p_t]; rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun w _ ↦ by
      split_ifs <;> [exact (P.map W).apply_ne_top w; exact ENNReal.zero_ne_top])]
    refine Finset.sum_congr rfl fun w _ ↦ by cases b w <;> simp
  have hmarg : P.map (fun ω ↦ b (W ω) && S ω) = InformationTheory.bernoulliPMF (q * p_t) := by
    ext y
    rw [show (fun ω ↦ b (W ω) && S ω) = Prod.fst ∘ (fun ω ↦ (b (W ω) && S ω, W ω)) from rfl,
      ← PMF.map_comp, PMF.map_fst_apply_fintype]
    simp_rw [hjoint y]
    cases y
    · rw [InformationTheory.bernoulliPMF_apply_false hqp0 hqp1]
      have hterm : ∀ w : γ, (P.map W) w *
          (if b w then InformationTheory.bernoulliPMF q false else PMF.pure false false) =
          ENNReal.ofReal ((P.map W w).toReal * (if b w then 1 - q else 1)) := fun w ↦ by
        cases b w
        · simp only [Bool.false_eq_true, ↓reduceIte, PMF.pure_apply, mul_one]
          exact (ENNReal.ofReal_toReal ((P.map W).apply_ne_top w)).symm
        · simp only [↓reduceIte, InformationTheory.bernoulliPMF_apply_false hq0 hq1]
          conv_lhs => rw [← ENNReal.ofReal_toReal ((P.map W).apply_ne_top w)]
          rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
      have hnn1 : ∀ w ∈ Finset.univ, 0 ≤ (P.map W w).toReal * (if b w then 1 - q else 1) :=
        fun w _ ↦ mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> linarith)
      simp_rw [hterm]
      rw [← ENNReal.ofReal_sum_of_nonneg hnn1]
      congr 1
      have hrew : (∑ w : γ, (P.map W w).toReal * (if b w then 1 - q else 1)) =
          (∑ w : γ, (P.map W w).toReal) - q * ∑ w : γ, (if b w then (P.map W w).toReal else 0) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun w _ ↦ by cases b w <;> simp; ring
      rw [hrew, sum_toReal_pmf_one, hpt_sum]
    · rw [InformationTheory.bernoulliPMF_apply_true hqp0 hqp1]
      have hterm : ∀ w : γ, (P.map W) w *
          (if b w then InformationTheory.bernoulliPMF q true else PMF.pure false true) =
          ENNReal.ofReal (q * (if b w then (P.map W w).toReal else 0)) := fun w ↦ by
        cases b w
        · simp
        · simp only [↓reduceIte, InformationTheory.bernoulliPMF_apply_true hq0 hq1]
          conv_lhs => rw [← ENNReal.ofReal_toReal ((P.map W).apply_ne_top w)]
          rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg, mul_comm]
      have hnn2 : ∀ w ∈ Finset.univ, 0 ≤ q * (if b w then (P.map W w).toReal else 0) :=
        fun w _ ↦ mul_nonneg hq0 (by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
      simp_rw [hterm]
      rw [← ENNReal.ofReal_sum_of_nonneg hnn2, ← Finset.mul_sum, hpt_sum]
  refine ⟨hmarg, ?_⟩
  rw [InformationTheory.condEntropyRVBits_def, InformationTheory.pmfCondEntropyReal_def]
  have hsnd : ∀ w : γ, ((P.map fun ω ↦ (b (W ω) && S ω, W ω)).map Prod.snd) w = (P.map W) w :=
    fun w ↦ by rw [PMF.map_comp]; rfl
  simp_rw [hsnd, hjoint, Fintype.sum_bool, ENNReal.toReal_mul]
  have hterm : ∀ w : γ,
      ((P.map W w).toReal *
            (if b w then InformationTheory.bernoulliPMF q true else PMF.pure false true).toReal *
          Real.log ((P.map W w).toReal / ((P.map W w).toReal *
            (if b w then InformationTheory.bernoulliPMF q true else PMF.pure false true).toReal)) +
        (P.map W w).toReal *
            (if b w then InformationTheory.bernoulliPMF q false else PMF.pure false false).toReal *
          Real.log ((P.map W w).toReal / ((P.map W w).toReal *
            (if b w then InformationTheory.bernoulliPMF q false
              else PMF.pure false false).toReal))) =
      (if b w then (P.map W w).toReal else 0) *
        (Real.negMulLog q + Real.negMulLog (1 - q)) := fun w ↦ by
    rcases eq_or_ne (P.map W w).toReal 0 with hw | hw
    · simp only [hw, zero_mul, add_zero, ite_self]
    · cases hbw : b w
      · simp
      · simp only [↓reduceIte, toReal_bernoulliPMF_apply hq0 hq1 true,
          toReal_bernoulliPMF_apply hq0 hq1 false, Bool.false_eq_true]
        have h1 : (P.map W w).toReal * q *
            Real.log ((P.map W w).toReal / ((P.map W w).toReal * q)) =
            (P.map W w).toReal * Real.negMulLog q := by
          rcases hq0.eq_or_lt with rfl | hqp
          · simp
          · rw [show (P.map W w).toReal / ((P.map W w).toReal * q) =
            1 / q by field_simp [hw, hqp.ne'],
              Real.log_div one_ne_zero hqp.ne', Real.log_one, zero_sub, Real.negMulLog_def]; ring
        have h2 : (P.map W w).toReal * (1 - q) *
            Real.log ((P.map W w).toReal / ((P.map W w).toReal * (1 - q))) =
            (P.map W w).toReal * Real.negMulLog (1 - q) := by
          rcases (sub_nonneg.mpr hq1).eq_or_lt with hqz | hqp
          · rw [← hqz]; simp
          · rw [show (P.map W w).toReal / ((P.map W w).toReal * (1 - q)) = 1 / (1 - q) by
                field_simp [hw, hqp.ne'],
              Real.log_div one_ne_zero hqp.ne', Real.log_one, zero_sub, Real.negMulLog_def]; ring
        rw [h1, h2, mul_add]
  simp_rw [hterm, ← Finset.sum_mul, hpt_sum, realBinaryEntropyBits_eq_negMulLog, mul_div_assoc]

/-- Simultaneous finite-horizon converse for deterministic zero-battery causal block codes: a
single average transmission probability $p_N \in [0, 1]$ simultaneously upper-bounds the message
rate, lower-bounds the masking ESU reduction, and lower-bounds `codePeakAoI`. -/
theorem exists_avgTxProb_det_converse {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {N M K : ℕ} (hN : 0 < N) (hM : 0 < M) (C : InfBatteryBlockCode N M K)
    (hdet : C.IsDeterministic) (hC : IsZeroBatteryCausalCode C) :
    ∃ p ∈ Set.Icc (0 : ℝ) 1,
      (1 - C.blockAvgError (InformationTheory.bernoulliPMF q) noiselessBinaryChannel hM) *
          Real.logb 2 M / (N : ℝ) ≤
        zeroBatteryMaxRate q p + 1 / (N : ℝ) ∧
      zeroBatteryMinMask q p ≤
        C.blockESUReduction (InformationTheory.bernoulliPMF q) noiselessBinaryChannel hM +
          (1 + C.blockAvgError (InformationTheory.bernoulliPMF q) noiselessBinaryChannel hM *
            Real.logb 2 M) / (N : ℝ) ∧
      1 / (1 / (N : ℝ) + q * p) ≤ codePeakAoI q hM C := by
  classical
  rw [InformationTheory.CausalStateBlockCode.isDeterministic_def] at hdet
  have _ : Nonempty (Fin M) := Fin.pos_iff_nonempty.mp hM
  obtain ⟨k₀, _⟩ := C.pK.support_nonempty
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let P := C.blockFullPMF (InformationTheory.bernoulliPMF q) noiselessBinaryChannel hM
  let pref : ∀ t : Fin N, (Fin N → Bool) → (Fin t.1 → Bool) :=
    fun t s j ↦ s ⟨j.1, lt_trans j.2 t.2⟩
  let b : ∀ t : Fin N, Fin M × (Fin t.1 → Bool) → Bool :=
    fun t w ↦ C.encoder t w.1 k₀ (Fin.snoc w.2 true)
  let pSlot : Fin N → ℝ := fun t ↦
    ((P.map fun z ↦ (z.1, pref t z.2.2.1)).map (b t) true).toReal
  set pN : ℝ := (∑ t : Fin N, pSlot t) / (N : ℝ)
  have hpSlot_mem : ∀ t, pSlot t ∈ Set.Icc (0 : ℝ) 1 := fun t ↦
    ⟨ENNReal.toReal_nonneg,
      ENNReal.toReal_mono ENNReal.one_ne_top (((P.map _).map (b t)).coe_le_one true)⟩
  have hpN_mem : pN ∈ Set.Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (Finset.sum_nonneg fun t _ ↦ (hpSlot_mem t).1) hNpos.le,
      (div_le_one hNpos).mpr ?_⟩
    calc ∑ t : Fin N, pSlot t ≤ ∑ _t : Fin N, (1 : ℝ) :=
          Finset.sum_le_sum fun t _ ↦ (hpSlot_mem t).2
      _ = (N : ℝ) := by simp
  have hY_eq : ∀ z, P z ≠ 0 →
    ∀ t : Fin N, z.2.2.2 t = (b t (z.1, pref t z.2.2.1) && z.2.2.1 t) := by
    intro z hz t
    have hcode := congrFun (eq_codeInputSeq_of_blockFullPMF_ne_zero hM C hz) t
    rw [hcode, codeInputSeq_apply, hdet t z.1 z.2.1 k₀ _]
    have hsnoc : InformationTheory.statePrefix t z.2.2.1 =
      Fin.snoc (pref t z.2.2.1) (z.2.2.1 t) := by
      ext ⟨j, hj⟩
      simp only [InformationTheory.statePrefix_def, Fin.snoc, pref]
      by_cases hlt : j < t.1
      · simp [hlt]
      · have hjeq : j = t.1 := by omega
        subst hjeq; simp
    rw [hsnoc]
    cases hs : z.2.2.1 t
    · simp only [Bool.and_false]
      cases hval : C.encoder t z.1 k₀ (Fin.snoc (pref t z.2.2.1) false)
      · rfl
      · exfalso
        have hbad := isZeroBatteryCausalCode_iff.mp hC t z.1 k₀
          (Fin.snoc (pref t z.2.2.1) false) hval
        simp [Fin.snoc] at hbad
    · simp [b]
  have hind : ∀ t : Fin N, ∀ w s_t,
      (P.map fun z ↦ ((z.1, pref t z.2.2.1), z.2.2.1 t)) (w, s_t) =
        (P.map fun z ↦ (z.1, pref t z.2.2.1)) w * InformationTheory.bernoulliPMF q s_t := by
    intro t ⟨m, sp⟩ s_t
    let eS : (Fin N → Bool) ≃ ((Fin t.1 → Bool) × Bool) × ({j : Fin N // t.1 < j.1} → Bool) :=
      { toFun := fun s ↦ ((pref t s, s t), fun j ↦ s j.1)
        invFun := fun r j ↦
          if h1 : j.1 < t.1 then r.1.1 ⟨j.1, h1⟩
          else if h2 : j.1 = t.1 then r.1.2
          else r.2 ⟨j, by omega⟩
        left_inv := fun s ↦ funext fun j ↦ by
          by_cases h1 : j.1 < t.1
          · simp [h1, pref]
          · by_cases h2 : j.1 = t.1
            · have hjeq : j = t := Fin.ext h2
              subst hjeq; simp
            · simp [h1, h2]
        right_inv := fun ⟨⟨sp', st'⟩, suf⟩ ↦ by
          refine Prod.ext (Prod.ext (funext fun j ↦ ?_) ?_) (funext fun j ↦ ?_)
          · dsimp only [pref]; split_ifs with h1 h2 <;>
              [rfl; exact absurd j.2 h1; exact absurd j.2 h1]
          · dsimp only; split_ifs with h1 h2 <;>
              [exact absurd h1 (lt_irrefl _); rfl; exact absurd rfl h2]
          · dsimp only; split_ifs with h1 h2 <;>
              [exact absurd h1 (not_lt.mpr j.2.le); exact absurd h2 (ne_of_gt j.2); rfl] }
    have hprod_split : ∀ s : Fin N → Bool,
        (∏ j : Fin N, InformationTheory.bernoulliPMF q (s j)) =
          (∏ j : Fin t.1, InformationTheory.bernoulliPMF q (pref t s j)) *
          InformationTheory.bernoulliPMF q (s t) *
          ∏ j : {j : Fin N // t.1 < j.1}, InformationTheory.bernoulliPMF q (s j.1) := fun s ↦ by
      have hpart1 : (∏ j : Fin N, InformationTheory.bernoulliPMF q (s j)) =
          (∏ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.1 < t.1),
            InformationTheory.bernoulliPMF q (s j)) *
          (∏ j ∈ Finset.univ.filter (fun j : Fin N ↦ ¬ j.1 < t.1),
            InformationTheory.bernoulliPMF q (s j)) :=
        (Finset.prod_filter_mul_prod_filter_not Finset.univ _ _).symm
      rw [hpart1]
      have hlt_eq : (∏ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.1 < t.1),
          InformationTheory.bernoulliPMF q (s j)) =
          ∏ j : Fin t.1, InformationTheory.bernoulliPMF q (pref t s j) := by
        refine (Finset.prod_nbij (fun j : Fin t.1 ↦ (⟨j.1, lt_trans j.2 t.2⟩ : Fin N))
          (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
          (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin N → ℕ) h))
          (fun j hj ↦ ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ ↦ rfl)).symm
      have hge_eq : (∏ j ∈ Finset.univ.filter (fun j : Fin N ↦ ¬ j.1 < t.1),
          InformationTheory.bernoulliPMF q (s j)) =
          InformationTheory.bernoulliPMF q (s t) *
          ∏ j : {j : Fin N // t.1 < j.1}, InformationTheory.bernoulliPMF q (s j.1) := by
        have ht_mem : t ∈ Finset.univ.filter (fun j : Fin N ↦ ¬ j.1 < t.1) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_irrefl _⟩
        rw [← Finset.mul_prod_erase _ _ ht_mem]; congr 1
        refine (Finset.prod_nbij (fun j : {j : Fin N // t.1 < j.1} ↦ j.1)
          (fun j _ ↦ Finset.mem_erase.mpr ⟨Fin.ne_of_gt j.2,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mpr j.2.le⟩⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun j hj ↦ by
            have hne := (Finset.mem_erase.mp hj).1
            have hge := (Finset.mem_filter.mp (Finset.mem_erase.mp hj).2).2
            exact ⟨⟨j, by omega⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ ↦ rfl)).symm
      rw [hlt_eq, hge_eq, mul_assoc]
    have hsum_suf : ∑ suf : {j : Fin N // t.1 < j.1} → Bool,
        (∏ j : {j : Fin N // t.1 < j.1}, InformationTheory.bernoulliPMF q (suf j)) = 1 := by
      rw [← Fintype.prod_sum]
      exact Finset.prod_eq_one fun _ _ ↦ by
        simpa [tsum_fintype] using (InformationTheory.bernoulliPMF q).tsum_coe
    have hLHS : ∀ s_t' : Bool, (P.map fun z ↦ ((z.1, pref t z.2.2.1), z.2.2.1 t)) ((m, sp), s_t') =
        (M : ℝ≥0∞)⁻¹ * (∏ j : Fin t.1, InformationTheory.bernoulliPMF q (sp j)) *
          InformationTheory.bernoulliPMF q s_t' := fun s_t' ↦ by
      rw [show (fun z : Fin M × Fin K × (Fin N → Bool) × (Fin N → Bool) ↦
            ((z.1, pref t z.2.2.1), z.2.2.1 t)) =
          (fun w : Fin M × (Fin N → Bool) ↦ ((w.1, pref t w.2), w.2 t)) ∘
            (fun z ↦ (z.1, z.2.2.1)) from rfl,
        ← PMF.map_comp, PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Finset.sum_eq_single m]
      · rw [← eS.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_eq_single (sp, s_t')]
        · have heq_cond : ∀ suf, ((m, pref t (eS.symm ((sp, s_t'), suf))),
              eS.symm ((sp, s_t'), suf) t) = ((m, sp), s_t') := fun suf ↦ by
            have hrt := eS.apply_symm_apply ((sp, s_t'), suf)
            have h1 : pref t (eS.symm ((sp, s_t'), suf)) = sp := congrArg (fun x ↦ x.1.1) hrt
            have h2 : eS.symm ((sp, s_t'), suf) t = s_t' := congrArg (fun x ↦ x.1.2) hrt
            rw [h1, h2]
          dsimp only [P]
          simp only [heq_cond, ↓reduceIte, map_msg_state_apply, hprod_split]
          have hstep : ∀ suf : {j : Fin N // t.1 < j.1} → Bool,
              (M : ℝ≥0∞)⁻¹ * ((∏ j : Fin t.1, InformationTheory.bernoulliPMF q
                  (pref t (eS.symm ((sp, s_t'), suf)) j)) *
                InformationTheory.bernoulliPMF q (eS.symm ((sp, s_t'), suf) t) *
                ∏ j : {j : Fin N // t.1 < j.1},
                  InformationTheory.bernoulliPMF q (eS.symm ((sp, s_t'), suf) j.1)) =
              ((M : ℝ≥0∞)⁻¹ * (∏ j : Fin t.1, InformationTheory.bernoulliPMF q (sp j)) *
                InformationTheory.bernoulliPMF q s_t') *
                ∏ j : {j : Fin N // t.1 < j.1}, InformationTheory.bernoulliPMF q (suf j) :=
            fun suf ↦ by
              have hrt := eS.apply_symm_apply ((sp, s_t'), suf)
              have h1 : pref t (eS.symm ((sp, s_t'), suf)) = sp := congrArg (fun x ↦ x.1.1) hrt
              have h2 : eS.symm ((sp, s_t'), suf) t = s_t' := congrArg (fun x ↦ x.1.2) hrt
              have h3 : (fun j : {j : Fin N // t.1 < j.1} ↦ eS.symm ((sp, s_t'), suf) j.1) = suf :=
                congrArg Prod.snd hrt
              rw [h1, h2]; simp_rw [show ∀ j, eS.symm ((sp, s_t'), suf) j.1 = suf j from
                congrFun h3]; ring
          simp_rw [hstep, ← Finset.mul_sum, hsum_suf, mul_one]
        · intro ⟨sp', st'⟩ _ hne
          refine Finset.sum_eq_zero fun suf _ ↦ ?_
          dsimp only; split_ifs with heq
          · have hrt := eS.apply_symm_apply ((sp', st'), suf)
            have h1 : pref t (eS.symm ((sp', st'), suf)) = sp' := congrArg (fun x ↦ x.1.1) hrt
            have h2 : eS.symm ((sp', st'), suf) t = st' := congrArg (fun x ↦ x.1.2) hrt
            rcases Prod.mk.inj heq with ⟨hmsp, hst⟩
            rcases Prod.mk.inj hmsp with ⟨_, hsp⟩
            rw [h1] at hsp; rw [h2] at hst
            exact absurd (Prod.ext hsp.symm hst.symm) hne
          · rfl
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro m' _ hm'; refine Finset.sum_eq_zero fun s _ ↦ ?_
        dsimp only; split_ifs with heq
        · exact absurd (congrArg (fun x ↦ x.1.1) heq).symm hm'
        · rfl
      · intro h; exact absurd (Finset.mem_univ m) h
    have hW : (P.map fun z ↦ (z.1, pref t z.2.2.1)) (m, sp) =
        (M : ℝ≥0∞)⁻¹ * ∏ j : Fin t.1, InformationTheory.bernoulliPMF q (sp j) := by
      have hcomp : (P.map fun z ↦ (z.1, pref t z.2.2.1)) =
          (P.map fun z ↦ ((z.1, pref t z.2.2.1), z.2.2.1 t)).map Prod.fst := by
        rw [PMF.map_comp]; rfl
      rw [hcomp, PMF.map_fst_apply_fintype, Fintype.sum_bool, hLHS true, hLHS false, ← mul_add,
        show InformationTheory.bernoulliPMF q true + InformationTheory.bernoulliPMF q false = 1 by
          simpa [Fintype.sum_bool, tsum_fintype] using (InformationTheory.bernoulliPMF q).tsum_coe,
        mul_one]
    rw [hLHS s_t, hW]
  have hslot_eval : ∀ t : Fin N,
      P.map (fun z ↦ z.2.2.2 t) = InformationTheory.bernoulliPMF (q * pSlot t) ∧
      InformationTheory.condEntropyRVBits P (fun z ↦ z.2.2.2 t) (fun z ↦ (z.1, pref t z.2.2.1)) =
        pSlot t * InformationTheory.realBinaryEntropyBits q := fun t ↦ by
    have heval := slot_bool_and_eval hq0 hq1 P (fun z ↦ (z.1, pref t z.2.2.1))
      (fun z ↦ z.2.2.1 t) (b t) (hind t)
    have hmap_eq : P.map (fun z ↦ z.2.2.2 t) =
        P.map (fun z ↦ b t (z.1, pref t z.2.2.1) && z.2.2.1 t) := by
      ext y; rw [PMF.map_apply, PMF.map_apply]
      refine tsum_congr fun z ↦ ?_
      by_cases hz : P z = 0
      · simp [hz]
      · rw [hY_eq z hz t]
    have hcond_eq : InformationTheory.condEntropyRVBits P (fun z ↦ z.2.2.2 t)
          (fun z ↦ (z.1, pref t z.2.2.1)) =
        InformationTheory.condEntropyRVBits P (fun z ↦ b t (z.1, pref t z.2.2.1) && z.2.2.1 t)
          (fun z ↦ (z.1, pref t z.2.2.1)) := by
      rw [InformationTheory.condEntropyRVBits_def, InformationTheory.condEntropyRVBits_def]
      congr 2; ext ⟨y, w⟩; rw [PMF.map_apply, PMF.map_apply]
      refine tsum_congr fun z ↦ ?_
      by_cases hz : P z = 0
      · simp [hz]
      · rw [hY_eq z hz t]
    exact ⟨hmap_eq.trans heval.1, hcond_eq.trans heval.2⟩
  have hHY_le : InformationTheory.entropyRVBits P (fun z ↦ z.2.2.2) ≤
      (N : ℝ) * InformationTheory.realBinaryEntropyBits (q * pN) := by
    rw [InformationTheory.entropyRVBits_pi_fin P (fun (t : Fin N) z ↦ z.2.2.2 t)]
    have h1 : (∑ t : Fin N, InformationTheory.condEntropyRVBits P (fun z ↦ z.2.2.2 t)
          (fun z (j : Fin t.1) ↦ z.2.2.2 ⟨j.1, j.2.trans t.2⟩)) ≤
        ∑ t : Fin N, InformationTheory.realBinaryEntropyBits (q * pSlot t) :=
      Finset.sum_le_sum fun t _ ↦
        (InformationTheory.condEntropyRVBits_le_entropyRVBits _ _ _).trans_eq (by
          rw [InformationTheory.entropyRVBits_def, (hslot_eval t).1,
            ← PMF.map_id (InformationTheory.bernoulliPMF (q * pSlot t)),
            ← InformationTheory.entropyRVBits_def,
            entropyRVBits_bernoulliPMF (mul_nonneg hq0 (hpSlot_mem t).1)
              ((mul_le_of_le_one_right hq0 (hpSlot_mem t).2).trans hq1)])
    have hconc := InformationTheory.strictConcaveOn_realBinaryEntropyBits.concaveOn.le_map_sum
      (t := (Finset.univ : Finset (Fin N))) (w := fun _ ↦ (N : ℝ)⁻¹)
      (p := fun t ↦ q * pSlot t) (fun _ _ ↦ inv_nonneg.mpr hNpos.le)
      (by simp [hNpos.ne'])
      (fun t _ ↦ ⟨mul_nonneg hq0 (hpSlot_mem t).1,
        (mul_le_of_le_one_right hq0 (hpSlot_mem t).2).trans hq1⟩)
    simp only [smul_eq_mul, ← Finset.mul_sum] at hconc
    have hmul_sum : (N : ℝ)⁻¹ * (q * ∑ t : Fin N, pSlot t) = q * pN := by
      dsimp only [pN]; field_simp [hNpos.ne']
    rw [hmul_sum] at hconc
    have h2 : (∑ t : Fin N, InformationTheory.realBinaryEntropyBits (q * pSlot t)) ≤
        (N : ℝ) * InformationTheory.realBinaryEntropyBits (q * pN) := by
      have := mul_le_mul_of_nonneg_left hconc hNpos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hNpos.ne', one_mul] at this
    exact h1.trans h2
  have hHY_M_ge : (N : ℝ) * pN * InformationTheory.realBinaryEntropyBits q ≤
      InformationTheory.condEntropyRVBits P (fun z ↦ z.2.2.2) Prod.fst := by
    rw [InformationTheory.condEntropyRVBits_pi_fin P (fun (t : Fin N) z ↦ z.2.2.2 t) Prod.fst]
    have hsum_eq : (N : ℝ) * pN * InformationTheory.realBinaryEntropyBits q =
        ∑ t : Fin N, pSlot t * InformationTheory.realBinaryEntropyBits q := by
      dsimp only [pN]; rw [← Finset.sum_mul, mul_div_cancel₀ _ hNpos.ne']
    rw [hsum_eq]; refine Finset.sum_le_sum fun t _ ↦ ?_
    rw [← (hslot_eval t).2]
    let f_t : Fin M × (Fin t.1 → Bool) → Fin M × (Fin t.1 → Bool) := fun w ↦
      (w.1, fun j : Fin t.1 ↦
        C.encoder ⟨j.1, j.2.trans t.2⟩ w.1 k₀
          (fun i : Fin (j.1 + 1) ↦ w.2 ⟨i.1, Nat.lt_of_lt_of_le i.2 j.2⟩))
    refine condEntropyRVBits_le_of_support_eq P (fun z ↦ z.2.2.2 t)
      (fun z ↦ (z.1, pref t z.2.2.1))
      (fun z ↦ (z.1, fun j : Fin t.1 ↦ z.2.2.2 ⟨j.1, j.2.trans t.2⟩)) f_t fun z hz ↦ ?_
    ext
    · rfl
    · rename_i j
      have hcode := congrFun (eq_codeInputSeq_of_blockFullPMF_ne_zero hM C hz)
        ⟨j.1, j.2.trans t.2⟩
      rw [hcode, codeInputSeq_apply, hdet _ z.1 z.2.1 k₀ _]
      congr 1; funext i; rw [InformationTheory.statePrefix_def]
  have hR_bound : (1 - C.blockAvgError (InformationTheory.bernoulliPMF q)
        noiselessBinaryChannel hM) * Real.logb 2 M / (N : ℝ) ≤
      zeroBatteryMaxRate q pN + 1 / (N : ℝ) := by
    have hfano := C.one_sub_blockAvgError_mul_logb_le (InformationTheory.bernoulliPMF q)
      noiselessBinaryChannel hM
    have hmi_eq : InformationTheory.condMutualInfoRVBits P Prod.fst (fun z ↦ z.2.2.2) (fun _ ↦ ()) =
        InformationTheory.entropyRVBits P (fun z ↦ z.2.2.2) -
          InformationTheory.condEntropyRVBits P (fun z ↦ z.2.2.2) Prod.fst := by
      rw [InformationTheory.condMutualInfoRVBits_comm,
        InformationTheory.condMutualInfoRVBits_eq_cond_sub,
        InformationTheory.condEntropyRVBits_unit_right,
        InformationTheory.condEntropyRVBits_equiv_right P (Equiv.prodPUnit _) (fun z ↦ z.2.2.2)
          (fun z ↦ (z.1, ())) Prod.fst (fun _ ↦ rfl)]
    rw [hmi_eq] at hfano
    have hnum : (1 - C.blockAvgError (InformationTheory.bernoulliPMF q)
          noiselessBinaryChannel hM) * Real.logb 2 M ≤
        (N : ℝ) * zeroBatteryMaxRate q pN + 1 := by
      rw [zeroBatteryMaxRate_def, mul_comm pN q]; linarith
    have hdiv := div_le_div_of_nonneg_right hnum hNpos.le
    rw [add_div, mul_div_cancel_left₀ _ hNpos.ne'] at hdiv; exact hdiv
  have hESU_bound : zeroBatteryMinMask q pN ≤
      C.blockESUReduction (InformationTheory.bernoulliPMF q) noiselessBinaryChannel hM +
        (1 + C.blockAvgError (InformationTheory.bernoulliPMF q) noiselessBinaryChannel hM *
          Real.logb 2 M) / (N : ℝ) := by
    have hHY_MS : InformationTheory.condEntropyRVBits P (fun z ↦ z.2.2.2)
        (fun z ↦ (z.1, z.2.2.1)) = 0 :=
      condEntropyRVBits_eq_zero_of_det P (fun z ↦ z.2.2.2) (fun z ↦ (z.1, z.2.2.1))
        (fun w ↦ codeInputSeq C w.1 k₀ w.2) fun z hz ↦ by
          rw [eq_codeInputSeq_of_blockFullPMF_ne_zero hM C hz]
          funext t
          rw [codeInputSeq_apply, codeInputSeq_apply, hdet t z.1 z.2.1 k₀ _]
    have hHS_indep : InformationTheory.condEntropyRVBits P (fun z ↦ z.2.2.1) Prod.fst =
        InformationTheory.entropyRVBits P (fun z ↦ z.2.2.1) := by
      rw [InformationTheory.condEntropyRVBits_eq_entropyRVBits_iff]
      intro s m
      rw [show (fun z : Fin M × Fin K × (Fin N → Bool) × (Fin N → Bool) ↦ (z.2.2.1, z.1)) =
          Prod.swap ∘ (fun z ↦ (z.1, z.2.2.1)) from rfl, ← PMF.map_comp,
        PMF.map_apply, tsum_eq_single (m, s) (fun x hx ↦ by
          rcases x with ⟨m', s'⟩; simp only [Prod.swap_prod_mk, Prod.mk.injEq]
          exact ite_eq_right_iff.mpr fun ⟨hs, hm⟩ ↦ absurd (Prod.ext hm.symm hs.symm) hx)]
      dsimp only [P]
      simp only [Prod.swap_prod_mk, ↓reduceIte, map_msg_state_apply,
        InformationTheory.CausalStateBlockCode.map_state_blockFullPMF,
        InformationTheory.CausalStateBlockCode.map_msg_blockFullPMF,
        PMF.pi_apply, PMF.uniformFintype_apply, Fintype.card_fin]
      rw [mul_comm]
    have hchain_SY : InformationTheory.condMutualInfoRVBits P (fun z ↦ z.2.2.1) (fun z ↦ z.2.2.2)
          Prod.fst =
        InformationTheory.condEntropyRVBits P (fun z ↦ z.2.2.2) Prod.fst := by
      rw [InformationTheory.condMutualInfoRVBits_comm,
        InformationTheory.condMutualInfoRVBits_eq_cond_sub,
        InformationTheory.condEntropyRVBits_equiv_right P (Equiv.prodComm _ _) (fun z ↦ z.2.2.2)
          (fun z ↦ (z.2.2.1, z.1)) (fun z ↦ (z.1, z.2.2.1)) (fun _ ↦ rfl),
        hHY_MS, sub_zero]
    have hESU_eq : InformationTheory.condMutualInfoRVBits
          (C.blockStateOutputPMF (InformationTheory.bernoulliPMF q) noiselessBinaryChannel hM)
          Prod.fst Prod.snd (fun _ ↦ ()) =
        InformationTheory.entropyRVBits P (fun z ↦ z.2.2.1) -
          InformationTheory.condEntropyRVBits P (fun z ↦ z.2.2.1) (fun z ↦ z.2.2.2) := by
      rw [InformationTheory.CausalStateBlockCode.blockStateOutputPMF_def,
        InformationTheory.condMutualInfoRVBits_eq_cond_sub,
        InformationTheory.condEntropyRVBits_unit_right,
        InformationTheory.condEntropyRVBits_equiv_right _ (Equiv.prodPUnit _) Prod.fst
          (fun z ↦ (z.2, ())) Prod.snd (fun _ ↦ rfl),
        InformationTheory.entropyRVBits_def, InformationTheory.entropyRVBits_def,
        InformationTheory.condEntropyRVBits_def, InformationTheory.condEntropyRVBits_def,
        PMF.map_comp, PMF.map_comp]; rfl
    have hSM_Y : InformationTheory.condEntropyRVBits P (fun z ↦ z.2.2.1) (fun z ↦ z.2.2.2) ≤
        InformationTheory.condEntropyRVBits P (fun z ↦ z.2.2.1) (fun z ↦ (z.2.2.2, z.1)) +
          InformationTheory.condEntropyRVBits P Prod.fst (fun z ↦ z.2.2.2) := by
      have hprod := InformationTheory.condEntropyRVBits_prod_left P (fun z ↦ z.2.2.1) Prod.fst
        (fun z ↦ z.2.2.2)
      have hle_joint : InformationTheory.condEntropyRVBits P (fun z ↦ z.2.2.1) (fun z ↦ z.2.2.2) ≤
          InformationTheory.condEntropyRVBits P (fun z ↦ (z.2.2.1, z.1)) (fun z ↦ z.2.2.2) := by
        rw [hprod]
        have hnn := InformationTheory.condEntropyRVBits_nonneg P Prod.fst
          (fun z ↦ (z.2.2.1, z.2.2.2))
        have hswap := InformationTheory.condEntropyRVBits_prod_left P Prod.fst (fun z ↦ z.2.2.1)
          (fun z ↦ z.2.2.2)
        have heq := InformationTheory.condEntropyRVBits_equiv_left P (Equiv.prodComm _ _)
          (fun z ↦ (z.1, z.2.2.1)) (fun z ↦ (z.2.2.1, z.1)) (fun _ ↦ rfl) (fun z ↦ z.2.2.2)
        linarith
      rw [hprod] at hle_joint
      have heq_right := InformationTheory.condEntropyRVBits_equiv_right P (Equiv.prodComm _ _)
        (fun z ↦ z.2.2.1) (fun z ↦ (z.1, z.2.2.2)) (fun z ↦ (z.2.2.2, z.1)) (fun _ ↦ rfl)
      linarith
    have hcond_SY : InformationTheory.condMutualInfoRVBits P (fun z ↦ z.2.2.1) (fun z ↦ z.2.2.2)
          Prod.fst =
        InformationTheory.condEntropyRVBits P (fun z ↦ z.2.2.1) Prod.fst -
          InformationTheory.condEntropyRVBits P (fun z ↦ z.2.2.1) (fun z ↦ (z.2.2.2, z.1)) :=
      InformationTheory.condMutualInfoRVBits_eq_cond_sub P _ _ _
    have hfano_M := C.condEntropyRVBits_msg_given_output_le (InformationTheory.bernoulliPMF q)
      noiselessBinaryChannel hM
    rw [InformationTheory.CausalStateBlockCode.blockESUReduction_def, hESU_eq,
      zeroBatteryMinMask_def]
    rw [← add_div, le_div_iff₀ hNpos]
    linarith
  have hAoI_bound : 1 / (1 / (N : ℝ) + q * pN) ≤ codePeakAoI q hM C := by
    have hEr : (∑ z, (P z).toReal * (∑ t : Fin N, if z.2.2.2 t then (1 : ℝ) else 0)) / (N : ℝ) =
        q * pN := by
      have hcomm : (∑ z, (P z).toReal * (∑ t : Fin N, if z.2.2.2 t then (1 : ℝ) else 0)) =
          ∑ t : Fin N, (P.map (fun z ↦ z.2.2.2 t) true).toReal := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun z _ ↦ by
          split_ifs <;> [exact P.apply_ne_top z; exact ENNReal.zero_ne_top])]
        refine Finset.sum_congr rfl fun z _ ↦ by cases z.2.2.2 t <;> simp
      rw [hcomm]; dsimp only [pN]
      have hslot_r : ∀ t : Fin N, (P.map (fun z ↦ z.2.2.2 t) true).toReal = q * pSlot t :=
        fun t ↦ by
        rw [(hslot_eval t).1, toReal_bernoulliPMF_apply (mul_nonneg hq0 (hpSlot_mem t).1)
          ((mul_le_of_le_one_right hq0 (hpSlot_mem t).2).trans hq1) true]; rfl
      simp_rw [hslot_r, ← Finset.mul_sum]; ring
    rw [← hEr]; exact inv_le_codePeakAoI hN hM C
  exact ⟨pN, hpN_mem, hR_bound, hESU_bound, hAoI_bound⟩

/-- Full operational equivalence for Section IV Eq. (17) zero-battery state amplification
(general causal block codes). -/
theorem isZeroBatteryAmpAchievable_iff {q R Δ_a : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    IsZeroBatteryAmpAchievable q R Δ_a ↔
      ∃ p ∈ Set.Icc (0 : ℝ) 1, InZeroBatteryAmpRegion q p R Δ_a := by
  constructor
  · rw [isZeroBatteryAmpAchievable_def]
    rintro ⟨hR0, hΔ0, M, K, hM, C, hC, herr, hlim⟩
    have hseq : ∀ N : ℕ, ∃ p ∈ Set.Icc (0 : ℝ) 1, 1 ≤ N →
        (1 - (C N).blockAvgError (InformationTheory.bernoulliPMF q) noiselessBinaryChannel (hM N)) *
            Real.logb 2 (M N) / (N : ℝ) ≤
          zeroBatteryMaxRate q p + 1 / (N : ℝ) ∧
        (1 - (C N).blockAvgError (InformationTheory.bernoulliPMF q) noiselessBinaryChannel (hM N)) *
            Real.logb 2 (M N) / (N : ℝ) +
          (C N).blockESUReduction (InformationTheory.bernoulliPMF q) noiselessBinaryChannel (hM N) ≤
          InformationTheory.realBinaryEntropyBits (p * q) + 1 / (N : ℝ) := fun N ↦ by
      rcases Nat.eq_zero_or_pos N with rfl | hN
      · exact ⟨0, ⟨le_rfl, zero_le_one⟩, fun h ↦ absurd h (by omega)⟩
      · obtain ⟨U, hFU, pU, pX, _, hPin, hR_bd, hsum_bd⟩ :=
          InformationTheory.exists_timeShared_causalAmp_of_blockCode.{0, 0, 0, 0} hN (hM N)
            (InformationTheory.bernoulliPMF q) noiselessBinaryChannel (C N)
            IsZeroBatteryCausalInput (fun t m k h ↦ (isZeroBatteryCausalInput_iff _ _).mpr
              ((isZeroBatteryCausalCode_iff.mp (hC N)) t m k h))
        have h0 : ∀ u : U, pX u false = PMF.pure false := fun u ↦ by
          ext b; cases b
          · have hzt : pX u false true = 0 := by
              by_contra hne
              exact Bool.false_ne_true ((isZeroBatteryCausalInput_iff _ _).mp
                (hPin u false true hne) rfl)
            have hsum : pX u false true + pX u false false = 1 := by
              simpa [Fintype.sum_bool, tsum_fintype] using (pX u false).tsum_coe
            rw [hzt, zero_add] at hsum; simp [hsum]
          · by_contra hne
            exact Bool.false_ne_true ((isZeroBatteryCausalInput_iff _ _).mp
              (hPin u false true (by simpa using hne)) rfl)
        refine ⟨∑ u : U, (pU u).toReal * (pX u true true).toReal,
          zeroBatteryAvgTxProb_mem_Icc pU pX, fun _ ↦ ⟨?_, ?_⟩⟩
        · exact hR_bd.trans (add_le_add
            (causalMessageMutualInfoBits_zeroBattery_le_maxRate hq0 hq1 pU pX h0) le_rfl)
        · rwa [causalJointInputStateMutualInfoBits_zeroBattery_general hq0 hq1 pU pX h0]
            at hsum_bd
    choose pSeq hpMem hpBd using hseq
    obtain ⟨p, hpIcc, φ, hφ_mono, hφ_lim⟩ := isCompact_Icc.tendsto_subseq hpMem
    refine ⟨p, hpIcc, (inZeroBatteryAmpRegion_iff q p R Δ_a).mpr ⟨hR0, hΔ0, ?_, ?_, ?_⟩⟩
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      set δ := min (ε / 4) (1 / 2); have hδ : 0 < δ := by positivity
      have hRate := hφ_mono.tendsto_atTop.eventually (hlim δ hδ)
      have hErr := (herr.comp hφ_mono.tendsto_atTop).eventually
        (Metric.ball_mem_nhds 0 (by positivity : (0 : ℝ) < ε / (4 * (R + 1))))
      have hInv := (tendsto_one_div_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop).eventually
        (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 4))
      have hCont := ((continuous_zeroBatteryMaxRate q).continuousAt.tendsto.comp hφ_lim).eventually
        (gt_mem_nhds (by linarith : zeroBatteryMaxRate q p < zeroBatteryMaxRate q p + ε / 4))
      have hGe1 := hφ_mono.tendsto_atTop.eventually (eventually_ge_atTop 1)
      obtain ⟨k, hk1, hkR, hkE, hkI, hkC⟩ :=
        (hGe1.and (hRate.and (hErr.and (hInv.and hCont)))).exists
      have hbd := (hpBd (φ k) hk1).1
      dsimp only [Function.comp_apply] at hkI hkC
      have herr_le : (C (φ k)).blockAvgError (InformationTheory.bernoulliPMF q)
          noiselessBinaryChannel (hM (φ k)) < ε / (4 * (R + 1)) := by
        simpa [Real.dist_eq, abs_of_nonneg ((C (φ k)).blockAvgError_nonneg _ _ _)] using hkE
      have herr_le1 : (C (φ k)).blockAvgError (InformationTheory.bernoulliPMF q)
          noiselessBinaryChannel (hM (φ k)) ≤ 1 := by
        have h1 : (C (φ k)).blockAvgError (InformationTheory.bernoulliPMF q)
            noiselessBinaryChannel (hM (φ k)) ≤ 1 := by
          rw [InformationTheory.CausalStateBlockCode.blockAvgError_def]
          exact ENNReal.toReal_le_of_le_ofReal zero_le_one
            (by rw [ENNReal.ofReal_one]; exact PMF.toOuterMeasure_apply_le_one _ _)
        exact h1
      have hlog_nn : 0 ≤ Real.logb 2 (M (φ k)) / (φ k : ℝ) :=
        div_nonneg (Real.logb_nonneg one_lt_two (by exact_mod_cast hM (φ k))) (Nat.cast_nonneg _)
      have hprod : (1 - (C (φ k)).blockAvgError (InformationTheory.bernoulliPMF q)
            noiselessBinaryChannel (hM (φ k))) * (R - δ) ≤
          (1 - (C (φ k)).blockAvgError (InformationTheory.bernoulliPMF q)
            noiselessBinaryChannel (hM (φ k))) * (Real.logb 2 (M (φ k)) / (φ k : ℝ)) :=
        mul_le_mul_of_nonneg_left hkR.1 (sub_nonneg.mpr herr_le1)
      have hmul_err : (C (φ k)).blockAvgError (InformationTheory.bernoulliPMF q)
            noiselessBinaryChannel (hM (φ k)) * (R - δ) ≤ ε / 4 := by
        have hleR : R - δ ≤ R + 1 := by linarith
        have h1 := mul_le_mul_of_nonneg_left hleR ((C (φ k)).blockAvgError_nonneg
          (InformationTheory.bernoulliPMF q) noiselessBinaryChannel (hM (φ k)))
        have h3 : ε / (4 * (R + 1)) * (R + 1) = ε / 4 := by field_simp [(by linarith : R + 1 ≠ 0)]
        nlinarith [herr_le.le, h1]
      have hsplit : R - δ =
          (1 - (C (φ k)).blockAvgError (InformationTheory.bernoulliPMF q)
            noiselessBinaryChannel (hM (φ k))) * (R - δ) +
          (C (φ k)).blockAvgError (InformationTheory.bernoulliPMF q)
            noiselessBinaryChannel (hM (φ k)) * (R - δ) := by ring
      rw [mul_div_assoc] at hbd; linarith [min_le_left (ε / 4) (1 / 2), hsplit]
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨N, hN⟩ := (hlim ε hε).exists
      have hle := blockESUReduction_causalStateBlockCode_le_realBinaryEntropyBits hq0 hq1
        noiselessBinaryChannel (hM N) (C N)
      linarith [hN.2]
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      set δ := min (ε / 5) (1 / 2); have hδ : 0 < δ := by positivity
      have hRate := hφ_mono.tendsto_atTop.eventually (hlim δ hδ)
      have hErr := (herr.comp hφ_mono.tendsto_atTop).eventually
        (Metric.ball_mem_nhds 0 (by positivity : (0 : ℝ) < ε / (5 * (R + 1))))
      have hInv := (tendsto_one_div_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop).eventually
        (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 5))
      have hCont := ((InformationTheory.continuous_realBinaryEntropyBits.comp
          (continuous_id.mul continuous_const)).continuousAt.tendsto.comp hφ_lim).eventually
        (gt_mem_nhds (by linarith : InformationTheory.realBinaryEntropyBits (p * q) <
          InformationTheory.realBinaryEntropyBits (p * q) + ε / 5))
      have hGe1 := hφ_mono.tendsto_atTop.eventually (eventually_ge_atTop 1)
      obtain ⟨k, hk1, hkR, hkE, hkI, hkC⟩ :=
        (hGe1.and (hRate.and (hErr.and (hInv.and hCont)))).exists
      have hbd := (hpBd (φ k) hk1).2
      dsimp only [Function.comp_apply, Pi.mul_apply, id_eq] at hkI hkC
      have herr_le : (C (φ k)).blockAvgError (InformationTheory.bernoulliPMF q)
          noiselessBinaryChannel (hM (φ k)) < ε / (5 * (R + 1)) := by
        simpa [Real.dist_eq, abs_of_nonneg ((C (φ k)).blockAvgError_nonneg _ _ _)] using hkE
      have herr_le1 : (C (φ k)).blockAvgError (InformationTheory.bernoulliPMF q)
          noiselessBinaryChannel (hM (φ k)) ≤ 1 := by
        rw [InformationTheory.CausalStateBlockCode.blockAvgError_def]
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one
          (by rw [ENNReal.ofReal_one]; exact PMF.toOuterMeasure_apply_le_one _ _)
      have hprod : (1 - (C (φ k)).blockAvgError (InformationTheory.bernoulliPMF q)
            noiselessBinaryChannel (hM (φ k))) * (R - δ) ≤
          (1 - (C (φ k)).blockAvgError (InformationTheory.bernoulliPMF q)
            noiselessBinaryChannel (hM (φ k))) * (Real.logb 2 (M (φ k)) / (φ k : ℝ)) :=
        mul_le_mul_of_nonneg_left hkR.1 (sub_nonneg.mpr herr_le1)
      have hmul_err : (C (φ k)).blockAvgError (InformationTheory.bernoulliPMF q)
            noiselessBinaryChannel (hM (φ k)) * (R - δ) ≤ ε / 5 := by
        have hleR : R - δ ≤ R + 1 := by linarith
        have h1 := mul_le_mul_of_nonneg_left hleR ((C (φ k)).blockAvgError_nonneg
          (InformationTheory.bernoulliPMF q) noiselessBinaryChannel (hM (φ k)))
        have h3 : ε / (5 * (R + 1)) * (R + 1) = ε / 5 := by field_simp [(by linarith : R + 1 ≠ 0)]
        nlinarith [herr_le.le, h1]
      have hsplit : R - δ =
          (1 - (C (φ k)).blockAvgError (InformationTheory.bernoulliPMF q)
            noiselessBinaryChannel (hM (φ k))) * (R - δ) +
          (C (φ k)).blockAvgError (InformationTheory.bernoulliPMF q)
            noiselessBinaryChannel (hM (φ k)) * (R - δ) := by ring
      rw [mul_div_assoc] at hbd; linarith [min_le_left (ε / 5) (1 / 2), hsplit]
  · rintro ⟨p, ⟨hp0, hp1⟩, hreg⟩
    have hregC := (inCausalAmpRegion_zeroBattery_iff hq0 hq1 hp0 hp1 R Δ_a).mpr hreg
    rcases (inZeroBatteryAmpRegion_iff q p R Δ_a).mp hreg with ⟨hR0, hΔ0, _⟩
    obtain ⟨M, K, hM, C, _, hPin, herr, hlim⟩ :=
      InformationTheory.exists_detCausalStateAmp_codes_of_inCausalAmpRegion
        (zeroBatteryStatePMF q) (zeroBatteryStrategyPMF p) zeroBatteryEncoder noiselessBinaryChannel
        IsZeroBatteryCausalInput isDetCausalEncoder_zeroBatteryEncoder
        (fun u s x hx ↦ by
          rw [isZeroBatteryCausalInput_iff]
          cases u <;> cases s <;> cases x <;> simp_all)
        hregC
    rw [isZeroBatteryAmpAchievable_def]
    rw [zeroBatteryStatePMF_def] at herr hlim
    exact ⟨hR0, hΔ0, M, K, hM, C,
      fun N ↦ isZeroBatteryCausalCode_iff.mpr
        fun t m k h ↦ (isZeroBatteryCausalInput_iff _ _).mp (hPin N t m k h),
      herr, hlim⟩

/-- Full operational equivalence for Section IV Eq. (17) zero-battery state amplification
(deterministic causal block codes). -/
theorem isZeroBatteryDetAmpAchievable_iff {q R Δ_a : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    IsZeroBatteryDetAmpAchievable q R Δ_a ↔
      ∃ p ∈ Set.Icc (0 : ℝ) 1, InZeroBatteryAmpRegion q p R Δ_a := by
  constructor
  · exact fun h ↦ (isZeroBatteryAmpAchievable_iff hq0 hq1).mp h.isZeroBatteryAmpAchievable
  · rintro ⟨p, ⟨hp0, hp1⟩, hreg⟩
    have hregC := (inCausalAmpRegion_zeroBattery_iff hq0 hq1 hp0 hp1 R Δ_a).mpr hreg
    rcases (inZeroBatteryAmpRegion_iff q p R Δ_a).mp hreg with ⟨hR0, hΔ0, _⟩
    obtain ⟨M, K, hM, C, hdet, hPin, herr, hlim⟩ :=
      InformationTheory.exists_detCausalStateAmp_codes_of_inCausalAmpRegion
        (zeroBatteryStatePMF q) (zeroBatteryStrategyPMF p) zeroBatteryEncoder noiselessBinaryChannel
        IsZeroBatteryCausalInput isDetCausalEncoder_zeroBatteryEncoder
        (fun u s x hx ↦ by
          rw [isZeroBatteryCausalInput_iff]
          cases u <;> cases s <;> cases x <;> simp_all)
        hregC
    rw [isZeroBatteryDetAmpAchievable_def]
    rw [zeroBatteryStatePMF_def] at herr hlim
    exact ⟨hR0, hΔ0, M, K, hM, C, hdet,
      fun N ↦ isZeroBatteryCausalCode_iff.mpr
        fun t m k h ↦ (isZeroBatteryCausalInput_iff _ _).mp (hPin N t m k h),
      herr, hlim⟩

/-- Deterministic converse for peak-AoI-constrained Section IV Eq. (18): every operationally
achievable `(R, Δ_m)` under deterministic zero-battery causal codes with peak AoI `≤ c_p` lies in
`InZeroBatteryMaskRegion q p R Δ_m` with `zeroBatteryPeakAoI q p ≤ c_p` for some `p ∈ (0, 1]`. -/
theorem isZeroBatteryDetPeakMaskAchievable_imp {c_p q R Δ_m : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1) (hcp : 0 < c_p)
    (h : IsZeroBatteryDetPeakMaskAchievable c_p q R Δ_m) :
    ∃ p ∈ Set.Ioc (0 : ℝ) 1,
      InZeroBatteryMaskRegion q p R Δ_m ∧ zeroBatteryPeakAoI q p ≤ c_p := by
  rw [isZeroBatteryDetPeakMaskAchievable_def] at h
  rcases h with ⟨hR0, M, K, hM, C, hdet, hC, herr, hlim⟩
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
    · obtain ⟨p, hp, h1, h2, h3⟩ := exists_avgTxProb_det_converse hq0.le hq1 hN (hM N) (C N)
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
    have hGe1 := hφ_mono.tendsto_atTop.eventually (eventually_ge_atTop 1)
    obtain ⟨k, hk1, hkR, hkE, hkI, hkC⟩ :=
      (hGe1.and (hRate.and (hErr.and (hInv.and hCont)))).exists
    have hbd := (hpBd (φ k) hk1).1
    dsimp only [Function.comp_apply] at hkI hkC
    have herr_le : (C (φ k)).blockAvgError (InformationTheory.bernoulliPMF q)
        noiselessBinaryChannel (hM (φ k)) < ε / (4 * (R + 1)) := by
      simpa [Real.dist_eq, abs_of_nonneg ((C (φ k)).blockAvgError_nonneg _ _ _)] using hkE
    have herr_le1 : (C (φ k)).blockAvgError (InformationTheory.bernoulliPMF q)
        noiselessBinaryChannel (hM (φ k)) ≤ 1 := by
      rw [InformationTheory.CausalStateBlockCode.blockAvgError_def]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one
        (by rw [ENNReal.ofReal_one]; exact PMF.toOuterMeasure_apply_le_one _ _)
    have hprod := mul_le_mul_of_nonneg_left hkR.1 (sub_nonneg.mpr herr_le1)
    have hmul_err : (C (φ k)).blockAvgError (InformationTheory.bernoulliPMF q)
        noiselessBinaryChannel (hM (φ k)) * (R - δ) ≤ ε / 4 := by
      have hleR : R - δ ≤ R + 1 := by linarith
      have h1 := mul_le_mul_of_nonneg_left hleR ((C (φ k)).blockAvgError_nonneg
        (InformationTheory.bernoulliPMF q) noiselessBinaryChannel (hM (φ k)))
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
    have hGe1 := hφ_mono.tendsto_atTop.eventually (eventually_ge_atTop 1)
    obtain ⟨k, hk1, hkL, hkE, hkI, hkC⟩ :=
      (hGe1.and (hLim.and (hErr.and (hInv.and hCont)))).exists
    have hbd := (hpBd (φ k) hk1).2.1
    dsimp only [Function.comp_apply, Pi.mul_apply, id_eq] at hkI hkC
    have herr_lt : (C (φ k)).blockAvgError (InformationTheory.bernoulliPMF q)
        noiselessBinaryChannel (hM (φ k)) < min (1 / 2) (ε / 16) := by
      simpa [Real.dist_eq, abs_of_nonneg ((C (φ k)).blockAvgError_nonneg _ _ _)] using hkE
    have herr_lt1 : (C (φ k)).blockAvgError (InformationTheory.bernoulliPMF q)
        noiselessBinaryChannel (hM (φ k)) < 1 :=
          herr_lt.trans_le ((min_le_left _ _).trans (by norm_num))
    have hfan := (C (φ k)).blockAvgError_mul_logb_div_le hk1 (hM (φ k))
      (InformationTheory.bernoulliPMF q) noiselessBinaryChannel herr_lt1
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
    linarith [hkL.2.1, min_le_right (1 : ℝ) (ε / 4)]
  have h1_le : 1 ≤ c_p * (q * p) := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set δ := ε / (2 * (q + 1) + 2); have hδ : 0 < δ := by positivity
    have hLim := hφ_mono.tendsto_atTop.eventually (hlim δ hδ)
    have hInv := (tendsto_one_div_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop).eventually
      (gt_mem_nhds (by positivity : (0 : ℝ) < ε / (4 * (c_p + 1))))
    have hP := hφ_lim.eventually
      (gt_mem_nhds (lt_add_of_pos_right p
        (by positivity : (0 : ℝ) < ε / (4 * (c_p + 1) * (q + 1)))))
    have hGe1 := hφ_mono.tendsto_atTop.eventually (eventually_ge_atTop 1)
    obtain ⟨k, hk1, hkL, hkI, hkP⟩ := (hGe1.and (hLim.and (hInv.and hP))).exists
    have hbd := (hpBd (φ k) hk1).2.2
    dsimp only [Function.comp_apply] at hkI hkP
    have hden_pos : 0 < 1 / (φ k : ℝ) + q * pSeq (φ k) := by
      have hpos : (0 : ℝ) < (φ k : ℝ) := by exact_mod_cast hk1
      have hqp : 0 ≤ q * pSeq (φ k) := mul_nonneg hq0.le (hpMem (φ k)).1
      positivity
    have hmul : 1 ≤ (c_p + δ) * (1 / (φ k : ℝ) + q * pSeq (φ k)) :=
      (div_le_iff₀ hden_pos).mp (hbd.trans hkL.2.2)
    have hinv_le : 1 / (φ k : ℝ) ≤ 1 := by
      have : (1 : ℝ) ≤ (φ k : ℝ) := by exact_mod_cast hk1
      exact (div_le_one (by linarith)).mpr this
    have hδ_le : δ * (1 / (φ k : ℝ) + q * pSeq (φ k)) ≤ ε / 2 := by
      have hsum_le : 1 / (φ k : ℝ) + q * pSeq (φ k) ≤ q + 1 := by
        nlinarith [(hpMem (φ k)).2]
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
    rw [zeroBatteryPeakAoI_def, div_le_iff₀ (mul_pos hp_pos hq0)]
    linarith
  exact ⟨p, ⟨hp_pos, hpIcc.2⟩, (inZeroBatteryMaskRegion_iff q p R Δ_m).mpr ⟨hR0, hR_le, hMask_le⟩,
    hPeak_le⟩

end OperationalConversesAndEq17

end Papers.arxiv_2202_11682

end

