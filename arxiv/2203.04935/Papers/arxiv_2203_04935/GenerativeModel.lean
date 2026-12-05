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

public import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2203_04935.SystemModel

import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Deep Generative Model, Complexity, Identifiability, and Metrics

Formalizes Sections 4, 5.2, 5.3, and 6 of `arXiv:2203.04935v1`:
1. Generator-range feasibility (`§4`, Footnote 2).
2. GAN minimax game, optimal discriminator, and JSD equilibrium (`§4.1.1`, Fig. 1).
3. Reg-GAN losses, Algorithm 1, `+λ₂` sign erratum in `(T_G)`/`(T_E)`, and repair (`§4.1.2`).
4. Computational complexity scaling and `O(log(1/ε))` iteration bounds (`§5.2`).
5. Downlink identifiability: formal refutations of `rank(ℬ) = min(|M_dl|, L)` under all
   standing assumptions, plus sharp rank and phase identifiability equivalences (`§5.3`).
6. Path-sorting permutation invariance, feature preprocessing, and NMSE (`§6.1.2`, `§6.3.1`).

All results use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

noncomputable section
namespace Papers.arxiv_2203_04935
public section

open MeasureTheory InformationTheory
open scoped ENNReal NNReal Matrix ComplexConjugate

/-! ### 1. Generator Range Feasibility (`§4`, Footnote 2) -/
/-- If `R_x ⊆ feasibleChannelSet L` and `Set.range G ⊆ R_x`, every `G z` is feasible. -/
theorem generator_range_feasible {Z : Type*} {L : ℕ} {R_x : Set (FreqIndepParam L)}
    {G : Z → FreqIndepParam L} (hRx : R_x ⊆ feasibleChannelSet L)
    (hRange : Set.range G ⊆ R_x) : ∀ z : Z, G z ∈ feasibleChannelSet L :=
  fun z ↦ hRx (hRange ⟨z, rfl⟩)
/-- If `Set.range G ⊆ R_x ⊆ feasibleChannelSet L`, constrained LS inf ≤ latent LS inf. -/
theorem uplink_feasible_inf_le_latent_inf_of_subset {d L M K : ℕ} (K_up : Finset (Fin K))
    (dBar B : ℝ) (lam : Fin K → ℝ) (s : Fin K → ℂ) (y : K_up → EuclideanSpace ℂ (Fin M))
    (R_x : Set (FreqIndepParam L)) (G : EuclideanSpace ℝ (Fin d) → FreqIndepParam L)
    (hRx : R_x ⊆ feasibleChannelSet L) (hRange : Set.range G ⊆ R_x) :
    sInf (uplinkLSObjective K_up dBar B lam s y ''
        {xp : UplinkParam L | xp.fst ∈ feasibleChannelSet L ∧ xp.snd ∈ feasiblePhaseSet L}) ≤
      sInf (Set.range fun p : LatentParam d L ↦
        uplinkLSObjective K_up dBar B lam s y (WithLp.toLp 2 (G p.fst, p.snd))) :=
  uplink_feasible_inf_le_latent_inf K_up dBar B lam s y G (hRange.trans hRx)

/-! ### 2. GAN Minimax Game and JSD Equilibrium (`§4.1.1`, Fig. 1) -/
private lemma mul_log_add_mul_log_lt_of_ne {a b d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : 0 < a + b) (hd : d ∈ Set.Icc 0 1) (hda : 0 < a → 0 < d) (hdb : 0 < b → d < 1)
    (hne : d ≠ a / (a + b)) : a * Real.log d + b * Real.log (1 - d) <
      a * Real.log (a / (a + b)) + b * Real.log (b / (a + b)) := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · have hb_pos : 0 < b := by linarith
    simpa [div_self hb_pos.ne'] using mul_neg_of_pos_of_neg hb_pos (Real.log_neg
      (sub_pos.mpr (hdb hb_pos)) (by linarith [lt_of_le_of_ne hd.1 (by simpa using hne.symm)]))
  rcases hb.eq_or_lt with rfl | hb_pos
  · simpa [div_self ha_pos.ne'] using mul_neg_of_pos_of_neg ha_pos (Real.log_neg (hda ha_pos)
      (lt_of_le_of_ne hd.2 (by simpa [ha_pos.ne'] using hne)))
  let c := a / (a + b); have hc : 0 < c := div_pos ha_pos hab
  have h1c : 1 - c = b / (a + b) := by dsimp [c]; field_simp [hab.ne']; ring
  have hlog1 := (Real.log_div (hda ha_pos).ne' hc.ne').symm ▸ Real.log_lt_sub_one_of_pos
    (div_pos (hda ha_pos) hc) fun hr ↦ hne ((div_eq_one_iff_eq hc.ne').1 hr)
  have hlog2 := (Real.log_div (sub_pos.mpr (hdb hb_pos)).ne' (h1c ▸ div_pos hb_pos hab).ne').symm ▸
    Real.log_le_sub_one_of_pos (div_pos (sub_pos.mpr (hdb hb_pos)) (h1c ▸ div_pos hb_pos hab))
  have hsum : a * (d / c - 1) + b * ((1 - d) / (1 - c) - 1) = 0 := by
    rw [h1c]; dsimp [c]; field_simp [hab.ne', ha_pos.ne', hb_pos.ne']; ring
  rw [← h1c]
  linarith [mul_lt_mul_of_pos_left hlog1 ha_pos, mul_le_mul_of_nonneg_left hlog2 hb_pos.le]
/-- Pointwise optimality inequality for `a log d + b log(1 - d)` on `[0, 1]`. -/
theorem mul_log_add_mul_log_le {a b d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b)
    (hd : d ∈ Set.Icc 0 1) (hda : 0 < a → 0 < d) (hdb : 0 < b → d < 1) :
    a * Real.log d + b * Real.log (1 - d) ≤
      a * Real.log (a / (a + b)) + b * Real.log (b / (a + b)) := by
  rcases eq_or_ne d (a / (a + b)) with rfl | hne
  · rw [show 1 - a / (a + b) = b / (a + b) by field_simp [hab.ne']; ring]
  · exact (mul_log_add_mul_log_lt_of_ne ha hb hab hd hda hdb hne).le
/-- Pointwise equality characterization for `a log d + b log(1 - d)`. -/
theorem mul_log_add_mul_log_eq_iff {a b d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b)
    (hd : d ∈ Set.Icc 0 1) (hda : 0 < a → 0 < d) (hdb : 0 < b → d < 1) :
    a * Real.log d + b * Real.log (1 - d) =
        a * Real.log (a / (a + b)) + b * Real.log (b / (a + b)) ↔ d = a / (a + b) :=
  ⟨fun heq ↦ by_contra fun hne ↦ (mul_log_add_mul_log_lt_of_ne ha hb hab hd hda hdb hne).ne heq,
    fun h ↦ by rw [h, show 1 - a / (a + b) = b / (a + b) by field_simp [hab.ne']; ring]⟩
/-- Specialization of `mul_log_add_mul_log_le` for interior values `d ∈ Set.Ioo 0 1`. -/
theorem mul_log_add_mul_log_le_of_mem_Ioo {a b d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : 0 < a + b) (hd : d ∈ Set.Ioo 0 1) :
    a * Real.log d + b * Real.log (1 - d) ≤
      a * Real.log (a / (a + b)) + b * Real.log (b / (a + b)) :=
  mul_log_add_mul_log_le ha hb hab ⟨hd.1.le, hd.2.le⟩ (fun _ ↦ hd.1) (fun _ ↦ hd.2)
section GAN
variable {X : Type*} [MeasurableSpace X]
/-- Population GAN value `E_{x ~ P_r}[log D(x)] + E_{x ~ P_g}[log(1 - D(x))]`. -/
def ganValue (P_r P_g : Measure X) (D : X → ℝ) : ℝ :=
  (∫ x, Real.log (D x) ∂P_r) + ∫ x, Real.log (1 - D x) ∂P_g
theorem ganValue_def : (ganValue : Measure X → Measure X → (X → ℝ) → ℝ) = fun P_r P_g D ↦
    (∫ x, Real.log (D x) ∂P_r) + ∫ x, Real.log (1 - D x) ∂P_g := by rfl
@[simp, grind =] theorem ganValue_apply (P_r P_g : Measure X) (D : X → ℝ) :
    ganValue P_r P_g D = (∫ x, Real.log (D x) ∂P_r) + ∫ x, Real.log (1 - D x) ∂P_g := by rfl
/-- Midpoint mixture measure `(1/2) P_r + (1/2) P_g`. -/
def ganMidpoint (P_r P_g : Measure X) : Measure X := (2⁻¹ : ℝ≥0) • P_r + (2⁻¹ : ℝ≥0) • P_g
theorem ganMidpoint_def : (ganMidpoint : Measure X → Measure X → Measure X) = fun P_r P_g ↦
    (2⁻¹ : ℝ≥0) • P_r + (2⁻¹ : ℝ≥0) • P_g := by rfl
private lemma ganMidpoint_eq (P_r P_g : Measure X) :
    ganMidpoint P_r P_g = (2⁻¹ : ℝ≥0) • P_r + (2⁻¹ : ℝ≥0) • P_g := by rfl
@[simp, grind =] theorem ganMidpoint_apply (P_r P_g : Measure X) (s : Set X) :
    ganMidpoint P_r P_g s = ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * P_r s + ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * P_g s := by
  simp only [ganMidpoint_eq, add_apply, smul_apply, ENNReal.smul_def, smul_eq_mul]
/-- Symmetry of the midpoint mixture measure. -/
theorem ganMidpoint_comm (P_r P_g : Measure X) : ganMidpoint P_r P_g = ganMidpoint P_g P_r := by
  rw [ganMidpoint_eq, ganMidpoint_eq, add_comm]
/-- Optimal Bayes discriminator `p_r / (p_r + p_g)` against `ganMidpoint` (`1/2` if `0/0`). -/
def optimalDiscriminator (P_r P_g : Measure X) (x : X) : ℝ :=
  let p_r := (P_r.rnDeriv (ganMidpoint P_r P_g) x).toReal
  let p_g := (P_g.rnDeriv (ganMidpoint P_r P_g) x).toReal
  if p_r + p_g = 0 then 2⁻¹ else p_r / (p_r + p_g)
theorem optimalDiscriminator_def : (optimalDiscriminator : Measure X → Measure X → X → ℝ) =
    fun P_r P_g x ↦ let p_r := (P_r.rnDeriv (ganMidpoint P_r P_g) x).toReal
      let p_g := (P_g.rnDeriv (ganMidpoint P_r P_g) x).toReal
      if p_r + p_g = 0 then 2⁻¹ else p_r / (p_r + p_g) := by rfl
@[simp, grind =] theorem optimalDiscriminator_apply (P_r P_g : Measure X) (x : X) :
    optimalDiscriminator P_r P_g x = if (P_r.rnDeriv (ganMidpoint P_r P_g) x).toReal +
        (P_g.rnDeriv (ganMidpoint P_r P_g) x).toReal = 0 then 2⁻¹ else
      (P_r.rnDeriv (ganMidpoint P_r P_g) x).toReal / ((P_r.rnDeriv (ganMidpoint P_r P_g) x).toReal
        + (P_g.rnDeriv (ganMidpoint P_r P_g) x).toReal) := by rfl
private lemma ae_imp_of_ac_ae {μ ν : Measure X} [SigmaFinite μ] [SigmaFinite ν] (hμν : μ ≪ ν)
    {P : X → Prop} (hP : ∀ᵐ x ∂μ, P x) : ∀ᵐ x ∂ν, 0 < (μ.rnDeriv ν x).toReal → P x := by
  obtain ⟨s, hs_sub, hs_meas, hs_null⟩ := exists_measurable_superset_of_null (ae_iff.1 hP)
  filter_upwards [(setLIntegral_eq_zero_iff' hs_meas (Measure.measurable_rnDeriv μ
    ν).aemeasurable).1 (by rw [Measure.setLIntegral_rnDeriv hμν, hs_null])] with x hx hpos
  by_contra hnP; simp [hx (hs_sub hnP)] at hpos
section WithMeasures
variable (P_r P_g : Measure X)
/-- The optimal discriminator always takes values in `[0, 1]`. -/
theorem optimalDiscriminator_mem_Icc (x : X) : optimalDiscriminator P_r P_g x ∈ Set.Icc 0 1 := by
  rw [optimalDiscriminator_apply]; set p_r := (P_r.rnDeriv (ganMidpoint P_r P_g) x).toReal
  set p_g := (P_g.rnDeriv (ganMidpoint P_r P_g) x).toReal
  split_ifs with h0 <;> [norm_num; exact ⟨by positivity, (div_le_one (lt_of_le_of_ne
    (by positivity) (Ne.symm h0))).2 (le_add_of_nonneg_right ENNReal.toReal_nonneg)⟩]
/-- When `P_g = P_r`, the optimal discriminator equals `1/2` identically everywhere. -/
theorem optimalDiscriminator_self (x : X) : optimalDiscriminator P_r P_r x = 1 / 2 := by
  rw [optimalDiscriminator_apply]; set p := (P_r.rnDeriv (ganMidpoint P_r P_r) x).toReal
  split_ifs with h0 <;> [norm_num;
    (have hp : p ≠ 0 := fun hp0 ↦ h0 (by rw [hp0, add_zero]); field_simp [hp]; ring)]
/-- Complement symmetry: `1 - optimalDiscriminator P_r P_g x = optimalDiscriminator P_g P_r x`. -/
theorem one_sub_optimalDiscriminator (x : X) :
    1 - optimalDiscriminator P_r P_g x = optimalDiscriminator P_g P_r x := by
  rw [optimalDiscriminator_apply, optimalDiscriminator_apply, ganMidpoint_comm P_g P_r,
    add_comm (P_g.rnDeriv _ x).toReal]
  split_ifs with h0 <;> [norm_num; (field_simp [h0]; ring)]
private lemma isFiniteMeasure_ganMidpoint [IsFiniteMeasure P_r] [IsFiniteMeasure P_g] :
    IsFiniteMeasure (ganMidpoint P_r P_g) := by rw [ganMidpoint_eq]; infer_instance
private lemma isProbabilityMeasure_ganMidpoint [IsProbabilityMeasure P_r]
    [IsProbabilityMeasure P_g] : IsProbabilityMeasure (ganMidpoint P_r P_g) :=
  ⟨by rw [ganMidpoint_apply, measure_univ, measure_univ, mul_one, ← ENNReal.coe_add,
    show (2⁻¹ + 2⁻¹ : ℝ≥0) = 1 by norm_num, ENNReal.coe_one]⟩
private lemma ac_ganMidpoint_left : P_r ≪ ganMidpoint P_r P_g :=
  (Measure.absolutelyContinuous_smul (ENNReal.coe_ne_zero.2 (by norm_num : (2⁻¹ : ℝ≥0) ≠ 0))).trans
    (Measure.absolutelyContinuous_of_le fun s ↦ by rw [ganMidpoint_apply]; exact le_self_add)
private lemma rnDeriv_ganMidpoint_add_ae [IsFiniteMeasure P_r] [IsFiniteMeasure P_g] :
    ∀ᵐ x ∂ganMidpoint P_r P_g, (P_r.rnDeriv (ganMidpoint P_r P_g) x).toReal +
      (P_g.rnDeriv (ganMidpoint P_r P_g) x).toReal = 2 := by
  set μ := ganMidpoint P_r P_g; have : IsFiniteMeasure μ := isFiniteMeasure_ganMidpoint P_r P_g
  filter_upwards [Measure.rnDeriv_add' ((2⁻¹ : ℝ≥0) • P_r) ((2⁻¹ : ℝ≥0) • P_g) μ,
    Measure.rnDeriv_smul_left' P_r μ (2⁻¹ : ℝ≥0), Measure.rnDeriv_smul_left' P_g μ (2⁻¹ : ℝ≥0),
    μ.rnDeriv_self, Measure.rnDeriv_lt_top P_r μ, Measure.rnDeriv_lt_top P_g μ]
    with x ha hr hg hs hr_lt hg_lt
  simp only [Pi.add_apply, Pi.smul_apply, ENNReal.smul_def, smul_eq_mul] at ha hr hg
  simp only [Measure.coe_nnreal_smul] at ha hr hg
  rw [← ganMidpoint_eq P_r P_g, hs, hr, hg] at ha; have h2 := congrArg (2 * ·) ha.symm
  rw [mul_add, ← mul_assoc, ← mul_assoc, show (2 : ℝ≥0∞) * ((2⁻¹ : ℝ≥0) : ℝ≥0∞) = 1 by
    exact_mod_cast (by norm_num : (2 : ℝ≥0) * 2⁻¹ = 1), one_mul, one_mul, mul_one] at h2
  simpa [ENNReal.toReal_add hr_lt.ne hg_lt.ne] using congrArg ENNReal.toReal h2
private lemma klDiv_ganMidpoint_ne_top_left [IsFiniteMeasure P_r] [IsFiniteMeasure P_g] :
    klDiv P_r (ganMidpoint P_r P_g) ≠ ∞ := fun htop ↦
  ne_top_of_le_ne_top jensenShannonDiv_ne_top (by rw [jensenShannonDiv_def P_r P_g,
    ← ganMidpoint_eq, htop, ENNReal.mul_top (by norm_num)]; exact le_self_add) rfl
private lemma log_optimalDiscriminator_ae_eq_llr [IsFiniteMeasure P_r] [IsFiniteMeasure P_g] :
    (fun x ↦ Real.log (optimalDiscriminator P_r P_g x)) =ᵐ[P_r]
      fun x ↦ llr P_r (ganMidpoint P_r P_g) x - Real.log 2 := by
  have : IsFiniteMeasure (ganMidpoint P_r P_g) := isFiniteMeasure_ganMidpoint P_r P_g
  have h_ac := ac_ganMidpoint_left P_r P_g
  filter_upwards [h_ac.ae_le (rnDeriv_ganMidpoint_add_ae P_r P_g), Measure.rnDeriv_pos h_ac,
    h_ac.ae_le (Measure.rnDeriv_lt_top P_r (ganMidpoint P_r P_g))] with x hsum hpos hlt
  rw [optimalDiscriminator_apply, hsum]; norm_num [llr_def]
  exact Real.log_div (ENNReal.toReal_pos hpos.ne' hlt.ne).ne' (by norm_num)
/-- The log optimal discriminator is `P_r`-integrable for finite measures. -/
theorem integrable_log_optimalDiscriminator [IsFiniteMeasure P_r] [IsFiniteMeasure P_g] :
    Integrable (fun x ↦ Real.log (optimalDiscriminator P_r P_g x)) P_r :=
  (integrable_congr (log_optimalDiscriminator_ae_eq_llr P_r P_g)).2
    (((klDiv_ne_top_iff.mp (klDiv_ganMidpoint_ne_top_left P_r P_g)).2).sub (integrable_const _))
/-- The log complement of the optimal discriminator is `P_g`-integrable for finite measures. -/
theorem integrable_log_one_sub_optimalDiscriminator [IsFiniteMeasure P_r] [IsFiniteMeasure P_g] :
    Integrable (fun x ↦ Real.log (1 - optimalDiscriminator P_r P_g x)) P_g := by
  simpa only [one_sub_optimalDiscriminator] using integrable_log_optimalDiscriminator P_g P_r
section Prob
variable [IsProbabilityMeasure P_r] [IsProbabilityMeasure P_g]
/-- Expectation of `log D*` under `P_r` equals `D_KL(P_r || M) - log 2`. -/
theorem integral_log_optimalDiscriminator :
    ∫ x, Real.log (optimalDiscriminator P_r P_g x) ∂P_r =
      (klDiv P_r (ganMidpoint P_r P_g)).toReal - Real.log 2 := by
  have : IsProbabilityMeasure (ganMidpoint P_r P_g) := isProbabilityMeasure_ganMidpoint P_r P_g
  have h_llr := (klDiv_ne_top_iff.mp (klDiv_ganMidpoint_ne_top_left P_r P_g)).2
  rw [integral_congr_ae (log_optimalDiscriminator_ae_eq_llr P_r P_g), integral_sub h_llr
    (integrable_const _), integral_const, probReal_univ, smul_eq_mul, one_mul,
    toReal_klDiv (ac_ganMidpoint_left P_r P_g) h_llr, probReal_univ, probReal_univ]; ring
/-- Expectation of `log (1 - D*)` under `P_g` equals `D_KL(P_g || M) - log 2`. -/
theorem integral_log_one_sub_optimalDiscriminator :
    ∫ x, Real.log (1 - optimalDiscriminator P_r P_g x) ∂P_g =
      (klDiv P_g (ganMidpoint P_r P_g)).toReal - Real.log 2 := by
  simp_rw [one_sub_optimalDiscriminator]
  rw [integral_log_optimalDiscriminator P_g P_r, ganMidpoint_comm P_g P_r]
/-- Global optimality of `optimalDiscriminator` for `ganValue` on probability measures. -/
theorem ganValue_le_optimalDiscriminator {D : X → ℝ} (hD_mem : ∀ x, D x ∈ Set.Icc 0 1)
    (hD_pos : ∀ᵐ x ∂P_r, 0 < D x) (hD_lt : ∀ᵐ x ∂P_g, D x < 1)
    (hInt_r : Integrable (fun x ↦ Real.log (D x)) P_r)
    (hInt_g : Integrable (fun x ↦ Real.log (1 - D x)) P_g) :
    ganValue P_r P_g D ≤ ganValue P_r P_g (optimalDiscriminator P_r P_g) := by
  have : IsProbabilityMeasure (ganMidpoint P_r P_g) := isProbabilityMeasure_ganMidpoint P_r P_g
  have hr := ac_ganMidpoint_left P_r P_g
  have hg : P_g ≪ ganMidpoint P_r P_g := ganMidpoint_comm P_g P_r ▸ ac_ganMidpoint_left P_g P_r
  have h1 := (integrable_toReal_rnDeriv_mul_iff hr).2 hInt_r
  have h2 := (integrable_toReal_rnDeriv_mul_iff hg).2 hInt_g
  have h3 := (integrable_toReal_rnDeriv_mul_iff hr).2 (integrable_log_optimalDiscriminator P_r P_g)
  have h4 := (integrable_toReal_rnDeriv_mul_iff hg).2
    (integrable_log_one_sub_optimalDiscriminator P_r P_g)
  simp_rw [ganValue_apply, ← integral_toReal_rnDeriv_mul hr, ← integral_toReal_rnDeriv_mul hg]
  rw [← integral_add h1 h2, ← integral_add h3 h4]
  refine integral_mono_ae (h1.add h2) (h3.add h4) ?_
  filter_upwards [rnDeriv_ganMidpoint_add_ae P_r P_g, ae_imp_of_ac_ae hr hD_pos,
    ae_imp_of_ac_ae hg hD_lt] with x hsum hr_pos hg_lt
  set p_r := (P_r.rnDeriv (ganMidpoint P_r P_g) x).toReal
  set p_g := (P_g.rnDeriv (ganMidpoint P_r P_g) x).toReal
  rw [show optimalDiscriminator P_r P_g x = p_r / (p_r + p_g) by
      rw [optimalDiscriminator_apply]; simp [p_r, p_g, hsum],
    show 1 - p_r / (p_r + p_g) = p_g / (p_r + p_g) by
      field_simp [show p_r + p_g ≠ 0 by linarith]; ring]
  exact mul_log_add_mul_log_le ENNReal.toReal_nonneg ENNReal.toReal_nonneg (by linarith)
    (hD_mem x) hr_pos hg_lt
/-- Specialization of `ganValue_le_optimalDiscriminator` to discriminators in `(0, 1)`. -/
theorem ganValue_le_optimalDiscriminator_of_Ioo {D : X → ℝ} (hD_mem : ∀ x, D x ∈ Set.Ioo 0 1)
    (hInt_r : Integrable (fun x ↦ Real.log (D x)) P_r)
    (hInt_g : Integrable (fun x ↦ Real.log (1 - D x)) P_g) :
    ganValue P_r P_g D ≤ ganValue P_r P_g (optimalDiscriminator P_r P_g) :=
  ganValue_le_optimalDiscriminator P_r P_g (fun x ↦ ⟨(hD_mem x).1.le, (hD_mem x).2.le⟩)
    (ae_of_all _ fun x ↦ (hD_mem x).1) (ae_of_all _ fun x ↦ (hD_mem x).2) hInt_r hInt_g
/-- Exact Jensen-Shannon identity: `V(G, D*) = 2 D_JS(P_r, P_g) - 2 log 2`. -/
theorem ganValue_optimalDiscriminator_eq :
    ganValue P_r P_g (optimalDiscriminator P_r P_g) =
      2 * (jensenShannonDiv P_r P_g).toReal - 2 * Real.log 2 := by
  rw [ganValue_apply, integral_log_optimalDiscriminator,
    integral_log_one_sub_optimalDiscriminator, jensenShannonDiv_def, ← ganMidpoint_eq,
    ENNReal.toReal_add
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (klDiv_ganMidpoint_ne_top_left P_r P_g))
      (ENNReal.mul_ne_top ENNReal.coe_ne_top (ganMidpoint_comm P_g P_r ▸
        klDiv_ganMidpoint_ne_top_left P_g P_r)),
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal]; norm_num; ring
/-- Global lower bound `-(2 log 2) ≤ V(G, D*)`. -/
theorem neg_two_log_two_le_ganValue_optimalDiscriminator :
    -(2 * Real.log 2) ≤ ganValue P_r P_g (optimalDiscriminator P_r P_g) := by
  rw [ganValue_optimalDiscriminator_eq]
  linarith [ENNReal.toReal_nonneg (a := jensenShannonDiv P_r P_g)]
/-- Equilibrium characterization: `V(G, D*) = -2 log 2` if and only if `P_r = P_g`. -/
theorem ganValue_optimalDiscriminator_eq_neg_two_log_two_iff :
    ganValue P_r P_g (optimalDiscriminator P_r P_g) = -(2 * Real.log 2) ↔ P_r = P_g := by
  rw [ganValue_optimalDiscriminator_eq]
  exact ⟨fun h ↦ jensenShannonDiv_eq_zero_iff.mp ((ENNReal.toReal_eq_zero_iff _).mp
    (by linarith) |>.resolve_right jensenShannonDiv_ne_top),
    fun h ↦ by subst h; rw [jensenShannonDiv_self, ENNReal.toReal_zero]; ring⟩
end Prob
/-- At `P_g = P_r`, the constant `1/2` discriminator achieves `-2 log 2`. -/
theorem ganValue_self_half [IsProbabilityMeasure P_r] :
    ganValue P_r P_r (fun _ ↦ 1 / 2) = -(2 * Real.log 2) := by
  simp only [ganValue_apply, integral_const, probReal_univ, smul_eq_mul, one_mul]
  norm_num; rw [one_div, Real.log_inv]; ring
end WithMeasures
section Latent
variable {Z : Type*} [MeasurableSpace Z]
/-- Latent-space GAN value `E_{x ~ P_r}[log D(x)] + E_{z ~ P_z}[log(1 - D(G z))]`. -/
def ganLatentValue (P_r : Measure X) (P_z : Measure Z) (G : Z → X) (D : X → ℝ) : ℝ :=
  (∫ x, Real.log (D x) ∂P_r) + ∫ z, Real.log (1 - D (G z)) ∂P_z
theorem ganLatentValue_def : (ganLatentValue : Measure X → Measure Z → (Z → X) → (X → ℝ) → ℝ) =
    fun P_r P_z G D ↦ (∫ x, Real.log (D x) ∂P_r) + ∫ z, Real.log (1 - D (G z)) ∂P_z := by rfl
@[simp, grind =] theorem ganLatentValue_apply (P_r : Measure X) (P_z : Measure Z) (G : Z → X)
    (D : X → ℝ) : ganLatentValue P_r P_z G D =
      (∫ x, Real.log (D x) ∂P_r) + ∫ z, Real.log (1 - D (G z)) ∂P_z := by rfl
/-- Change of variables from latent-space expectation to pushforward measure `P_z.map G`. -/
theorem ganLatentValue_eq_ganValue_map (P_r : Measure X) (P_z : Measure Z) {G : Z → X} {D : X → ℝ}
    (hG : AEMeasurable G P_z) (hD : AEStronglyMeasurable (fun x ↦ Real.log (1 - D x)) (P_z.map G)) :
    ganLatentValue P_r P_z G D = ganValue P_r (P_z.map G) D := by
  rw [ganLatentValue_apply, ganValue_apply, MeasureTheory.integral_map hG hD]
/-- Change of variables for `ganLatentValue` when `G` and `D` are measurable. -/
theorem ganLatentValue_eq_ganValue_map_of_measurable (P_r : Measure X) (P_z : Measure Z)
    {G : Z → X} {D : X → ℝ} (hG : Measurable G) (hD : Measurable D) :
    ganLatentValue P_r P_z G D = ganValue P_r (P_z.map G) D :=
  ganLatentValue_eq_ganValue_map P_r P_z hG.aemeasurable
    (Real.measurable_log.comp (measurable_const.sub hD)).aestronglyMeasurable
/-- Minimax equilibrium expressed directly on `ganLatentValue` when `G` is measurable. -/
theorem ganLatentValue_optimalDiscriminator_eq_iff (P_r : Measure X) (P_z : Measure Z)
    [IsProbabilityMeasure P_r] [IsProbabilityMeasure P_z] {G : Z → X} (hG : Measurable G) :
    ganLatentValue P_r P_z G (optimalDiscriminator P_r (P_z.map G)) = -(2 * Real.log 2) ↔
      P_r = P_z.map G := by
  have : IsProbabilityMeasure (P_z.map G) :=
    (Measure.isProbabilityMeasure_map_iff hG.aemeasurable).2 inferInstance
  have hr := (Measure.measurable_rnDeriv P_r (ganMidpoint P_r (P_z.map G))).ennreal_toReal
  have hg :=
    (Measure.measurable_rnDeriv (P_z.map G) (ganMidpoint P_r (P_z.map G))).ennreal_toReal
  have hopt : Measurable (optimalDiscriminator P_r (P_z.map G)) := by
    rw [optimalDiscriminator_def]
    exact .ite (measurableSet_eq_fun (hr.add hg) measurable_const) measurable_const
      (hr.div (hr.add hg))
  rw [ganLatentValue_eq_ganValue_map_of_measurable P_r P_z hG hopt,
    ganValue_optimalDiscriminator_eq_neg_two_log_two_iff]
end Latent
end GAN

/-! ### 3. Reg-GAN Objectives, Algorithm 1, and `+λ₂` Sign Erratum (`§4.1.2`) -/
private lemma integral_lt_of_forall_lt {X : Type*} [MeasurableSpace X] {P : Measure X}
    [IsProbabilityMeasure P] {f g : X → ℝ} (hf : Integrable f P) (hg : Integrable g P)
    (hfg : ∀ x, f x < g x) : ∫ x, f x ∂P < ∫ x, g x ∂P := by
  have hpos : 0 < ∫ x, (g x - f x) ∂P := by
    rw [integral_pos_iff_support_of_nonneg (fun x ↦ (sub_pos.mpr (hfg x)).le) (hg.sub hf),
      show Function.support (fun x ↦ g x - f x) = Set.univ from
        Set.eq_univ_iff_forall.2 fun x ↦ (sub_pos.mpr (hfg x)).ne']; simp
  linarith [integral_sub hg hf]
section RegGanPop
variable {X Z : Type*} [NormedAddCommGroup X] [MeasurableSpace X]
/-- Population encoder loss `T_E` from `(T_E)` (`§4.1.2`, Eq. 20). -/
def regGanEncLoss (P_r : Measure X) (lam₁ lam₂ : ℝ) (G : Z → X) (E : X → Z) (D : X → ℝ) : ℝ :=
  ∫ x, lam₁ * ‖x - G (E x)‖ ^ 2 + lam₂ * Real.log (D (G (E x))) ∂P_r
theorem regGanEncLoss_def : (regGanEncLoss (X := X) (Z := Z)) = fun P_r lam₁ lam₂ G E D ↦
    ∫ x, lam₁ * ‖x - G (E x)‖ ^ 2 + lam₂ * Real.log (D (G (E x))) ∂P_r := by rfl
@[simp, grind =] theorem regGanEncLoss_apply (P_r : Measure X) (lam₁ lam₂ : ℝ) (G : Z → X)
    (E : X → Z) (D : X → ℝ) : regGanEncLoss P_r lam₁ lam₂ G E D =
      ∫ x, lam₁ * ‖x - G (E x)‖ ^ 2 + lam₂ * Real.log (D (G (E x))) ∂P_r := by rfl
/-- Repaired population encoder loss using `- λ₂ log D(G(E(x)))`. -/
def regGanEncLossRepaired (P_r : Measure X) (lam₁ lam₂ : ℝ) (G : Z → X) (E : X → Z)
    (D : X → ℝ) : ℝ := ∫ x, lam₁ * ‖x - G (E x)‖ ^ 2 - lam₂ * Real.log (D (G (E x))) ∂P_r
theorem regGanEncLossRepaired_def : (regGanEncLossRepaired (X := X) (Z := Z)) = fun P_r lam₁ lam₂
    G E D ↦ ∫ x, lam₁ * ‖x - G (E x)‖ ^ 2 - lam₂ * Real.log (D (G (E x))) ∂P_r := by rfl
@[simp, grind =] theorem regGanEncLossRepaired_apply (P_r : Measure X) (lam₁ lam₂ : ℝ)
    (G : Z → X) (E : X → Z) (D : X → ℝ) : regGanEncLossRepaired P_r lam₁ lam₂ G E D =
      ∫ x, lam₁ * ‖x - G (E x)‖ ^ 2 - lam₂ * Real.log (D (G (E x))) ∂P_r := by rfl
/-- Under `0 < λ₂`, the repaired encoder loss strictly decreases as `D(G(E(x)))` increases. -/
theorem regGanEncLossRepaired_lt_of_lt (P_r : Measure X) [IsProbabilityMeasure P_r]
    {lam₁ lam₂ : ℝ} (hlam₂ : 0 < lam₂) {G₁ G₂ : Z → X} {E₁ E₂ : X → Z} {D : X → ℝ}
    (herr : ∀ x, ‖x - G₁ (E₁ x)‖ = ‖x - G₂ (E₂ x)‖) (hD_pos : ∀ x, 0 < D (G₁ (E₁ x)))
    (hD_lt : ∀ x, D (G₁ (E₁ x)) < D (G₂ (E₂ x)))
    (hInt₁ : Integrable (fun x ↦ lam₁ * ‖x - G₁ (E₁ x)‖ ^ 2 - lam₂ * Real.log (D (G₁ (E₁ x)))) P_r)
    (hInt₂ : Integrable
      (fun x ↦ lam₁ * ‖x - G₂ (E₂ x)‖ ^ 2 - lam₂ * Real.log (D (G₂ (E₂ x)))) P_r) :
    regGanEncLossRepaired P_r lam₁ lam₂ G₂ E₂ D < regGanEncLossRepaired P_r lam₁ lam₂ G₁ E₁ D := by
  refine integral_lt_of_forall_lt hInt₂ hInt₁ fun x ↦ ?_
  rw [← herr x]; linarith [mul_lt_mul_of_pos_left (Real.log_lt_log (hD_pos x) (hD_lt x)) hlam₂]
section WithZ
variable [MeasurableSpace Z]
/-- Population generator loss `T_G` from `(T_G)` (`§4.1.2`, Eq. 19). -/
def regGanGenLoss (P_r : Measure X) (P_z : Measure Z) (lam₁ lam₂ : ℝ) (G : Z → X) (E : X → Z)
    (D : X → ℝ) : ℝ := -(∫ z, Real.log (D (G z)) ∂P_z) +
  ∫ x, lam₁ * ‖x - G (E x)‖ ^ 2 + lam₂ * Real.log (D (G (E x))) ∂P_r
theorem regGanGenLoss_def : (regGanGenLoss (X := X) (Z := Z)) = fun P_r P_z lam₁ lam₂ G E D ↦
    -(∫ z, Real.log (D (G z)) ∂P_z) +
      ∫ x, lam₁ * ‖x - G (E x)‖ ^ 2 + lam₂ * Real.log (D (G (E x))) ∂P_r := by rfl
@[simp, grind =] theorem regGanGenLoss_apply (P_r : Measure X) (P_z : Measure Z) (lam₁ lam₂ : ℝ)
    (G : Z → X) (E : X → Z) (D : X → ℝ) : regGanGenLoss P_r P_z lam₁ lam₂ G E D =
      -(∫ z, Real.log (D (G z)) ∂P_z) +
        ∫ x, lam₁ * ‖x - G (E x)‖ ^ 2 + lam₂ * Real.log (D (G (E x))) ∂P_r := by rfl
/-- Exact decomposition `T_G = -E_z[log D(G z)] + T_E`. -/
theorem regGanGenLoss_eq_sub_add_encLoss (P_r : Measure X) (P_z : Measure Z) (lam₁ lam₂ : ℝ)
    (G : Z → X) (E : X → Z) (D : X → ℝ) : regGanGenLoss P_r P_z lam₁ lam₂ G E D =
      -(∫ z, Real.log (D (G z)) ∂P_z) + regGanEncLoss P_r lam₁ lam₂ G E D := by rfl
/-- Repaired population generator loss using `- λ₂ log D(G(E(x)))`. -/
def regGanGenLossRepaired (P_r : Measure X) (P_z : Measure Z) (lam₁ lam₂ : ℝ) (G : Z → X)
    (E : X → Z) (D : X → ℝ) : ℝ := -(∫ z, Real.log (D (G z)) ∂P_z) +
  ∫ x, lam₁ * ‖x - G (E x)‖ ^ 2 - lam₂ * Real.log (D (G (E x))) ∂P_r
theorem regGanGenLossRepaired_def : (regGanGenLossRepaired (X := X) (Z := Z)) =
    fun P_r P_z lam₁ lam₂ G E D ↦ -(∫ z, Real.log (D (G z)) ∂P_z) +
      ∫ x, lam₁ * ‖x - G (E x)‖ ^ 2 - lam₂ * Real.log (D (G (E x))) ∂P_r := by rfl
@[simp, grind =] theorem regGanGenLossRepaired_apply (P_r : Measure X) (P_z : Measure Z)
    (lam₁ lam₂ : ℝ) (G : Z → X) (E : X → Z) (D : X → ℝ) :
    regGanGenLossRepaired P_r P_z lam₁ lam₂ G E D = -(∫ z, Real.log (D (G z)) ∂P_z) +
      ∫ x, lam₁ * ‖x - G (E x)‖ ^ 2 - lam₂ * Real.log (D (G (E x))) ∂P_r := by rfl
/-- Under `0 < λ₂`, the repaired generator loss strictly decreases as `D(G(E(x)))` increases. -/
theorem regGanGenLossRepaired_lt_of_lt (P_r : Measure X) (P_z : Measure Z)
    [IsProbabilityMeasure P_r] {lam₁ lam₂ : ℝ} (hlam₂ : 0 < lam₂) {G₁ G₂ : Z → X}
    {E₁ E₂ : X → Z} {D : X → ℝ} (herr : ∀ x, ‖x - G₁ (E₁ x)‖ = ‖x - G₂ (E₂ x)‖)
    (hD_pos : ∀ x, 0 < D (G₁ (E₁ x))) (hD_lt : ∀ x, D (G₁ (E₁ x)) < D (G₂ (E₂ x)))
    (hInt₁ : Integrable (fun x ↦ lam₁ * ‖x - G₁ (E₁ x)‖ ^ 2 - lam₂ * Real.log (D (G₁ (E₁ x)))) P_r)
    (hInt₂ : Integrable
      (fun x ↦ lam₁ * ‖x - G₂ (E₂ x)‖ ^ 2 - lam₂ * Real.log (D (G₂ (E₂ x)))) P_r)
    (hDG : ∀ᵐ z ∂P_z, D (G₁ z) = D (G₂ z)) :
    regGanGenLossRepaired P_r P_z lam₁ lam₂ G₂ E₂ D <
      regGanGenLossRepaired P_r P_z lam₁ lam₂ G₁ E₁ D := by
  have henc := regGanEncLossRepaired_lt_of_lt P_r hlam₂ herr hD_pos hD_lt hInt₁ hInt₂
  have hadv := integral_congr_ae (hDG.mono fun _ hz ↦ congrArg Real.log hz)
  simp only [regGanGenLossRepaired_apply, ← regGanEncLossRepaired_apply, hadv]; linarith
end WithZ
end RegGanPop
section RegGanDisc
variable {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z]
/-- Population discriminator loss `T_D` from `(T_D)` (`§4.1.2`, Eq. 21). -/
def regGanDiscLoss (P_r : Measure X) (P_z : Measure Z) (G : Z → X) (D : X → ℝ) : ℝ :=
  (∫ x, Real.log (D x) ∂P_r) + ∫ z, Real.log (1 - D (G z)) ∂P_z
theorem regGanDiscLoss_def : (regGanDiscLoss (X := X) (Z := Z)) = fun P_r P_z G D ↦
    (∫ x, Real.log (D x) ∂P_r) + ∫ z, Real.log (1 - D (G z)) ∂P_z := by rfl
@[simp, grind =] theorem regGanDiscLoss_apply (P_r : Measure X) (P_z : Measure Z) (G : Z → X)
    (D : X → ℝ) : regGanDiscLoss P_r P_z G D =
      (∫ x, Real.log (D x) ∂P_r) + ∫ z, Real.log (1 - D (G z)) ∂P_z := by rfl
/-- Equality of `T_D` and `ganLatentValue`. -/
theorem regGanDiscLoss_eq_ganLatentValue (P_r : Measure X) (P_z : Measure Z) (G : Z → X)
    (D : X → ℝ) : regGanDiscLoss P_r P_z G D = ganLatentValue P_r P_z G D := by rfl
end RegGanDisc
section RegGanBatch
variable {X Z : Type*} {m : ℕ}
/-- Mini-batch discriminator objective from Algorithm 1 (`§4.1.2`). -/
def regGanDiscBatchLoss (xBatch : Fin m → X) (zBatch : Fin m → Z) (G : Z → X) (D : X → ℝ) : ℝ :=
  (m : ℝ)⁻¹ * ∑ i : Fin m, (Real.log (D (xBatch i)) + Real.log (1 - D (G (zBatch i))))
theorem regGanDiscBatchLoss_def : (regGanDiscBatchLoss (X := X) (Z := Z) (m := m)) =
    fun xBatch zBatch G D ↦ (m : ℝ)⁻¹ * ∑ i : Fin m,
      (Real.log (D (xBatch i)) + Real.log (1 - D (G (zBatch i)))) := by rfl
@[simp, grind =] theorem regGanDiscBatchLoss_apply (xBatch : Fin m → X) (zBatch : Fin m → Z)
    (G : Z → X) (D : X → ℝ) : regGanDiscBatchLoss xBatch zBatch G D = (m : ℝ)⁻¹ * ∑ i : Fin m,
      (Real.log (D (xBatch i)) + Real.log (1 - D (G (zBatch i)))) := by rfl
variable [NormedAddCommGroup X]
/-- Mini-batch generator objective from Algorithm 1 (`§4.1.2`). -/
def regGanGenBatchLoss (xBatch : Fin m → X) (zBatch : Fin m → Z) (lam₁ lam₂ : ℝ) (G : Z → X)
    (E : X → Z) (D : X → ℝ) : ℝ := (m : ℝ)⁻¹ * ∑ i : Fin m, (-Real.log (D (G (zBatch i))) +
  lam₁ * ‖xBatch i - G (E (xBatch i))‖ ^ 2 + lam₂ * Real.log (D (G (E (xBatch i)))))
theorem regGanGenBatchLoss_def : (regGanGenBatchLoss (X := X) (Z := Z) (m := m)) =
    fun xBatch zBatch lam₁ lam₂ G E D ↦ (m : ℝ)⁻¹ * ∑ i : Fin m, (-Real.log (D (G (zBatch i))) +
      lam₁ * ‖xBatch i - G (E (xBatch i))‖ ^ 2 + lam₂ * Real.log (D (G (E (xBatch i))))) := by rfl
@[simp, grind =] theorem regGanGenBatchLoss_apply (xBatch : Fin m → X) (zBatch : Fin m → Z)
    (lam₁ lam₂ : ℝ) (G : Z → X) (E : X → Z) (D : X → ℝ) :
    regGanGenBatchLoss xBatch zBatch lam₁ lam₂ G E D = (m : ℝ)⁻¹ * ∑ i : Fin m,
      (-Real.log (D (G (zBatch i))) + lam₁ * ‖xBatch i - G (E (xBatch i))‖ ^ 2 +
        lam₂ * Real.log (D (G (E (xBatch i))))) := by rfl
/-- Mini-batch encoder objective from Algorithm 1 (`§4.1.2`). -/
def regGanEncBatchLoss (xBatch : Fin m → X) (lam₁ lam₂ : ℝ) (G : Z → X) (E : X → Z)
    (D : X → ℝ) : ℝ := (m : ℝ)⁻¹ * ∑ i : Fin m,
  (lam₁ * ‖xBatch i - G (E (xBatch i))‖ ^ 2 + lam₂ * Real.log (D (G (E (xBatch i)))))
theorem regGanEncBatchLoss_def : (regGanEncBatchLoss (X := X) (Z := Z) (m := m)) =
    fun xBatch lam₁ lam₂ G E D ↦ (m : ℝ)⁻¹ * ∑ i : Fin m,
      (lam₁ * ‖xBatch i - G (E (xBatch i))‖ ^ 2 + lam₂ * Real.log (D (G (E (xBatch i))))) := by rfl
@[simp, grind =] theorem regGanEncBatchLoss_apply (xBatch : Fin m → X) (lam₁ lam₂ : ℝ)
    (G : Z → X) (E : X → Z) (D : X → ℝ) : regGanEncBatchLoss xBatch lam₁ lam₂ G E D =
      (m : ℝ)⁻¹ * ∑ i : Fin m, (lam₁ * ‖xBatch i - G (E (xBatch i))‖ ^ 2 +
        lam₂ * Real.log (D (G (E (xBatch i))))) := by rfl
end RegGanBatch
section RegGanEpoch
variable {X Z Wg Wd We : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Wg]
  [InnerProductSpace ℝ Wg] [CompleteSpace Wg] [NormedAddCommGroup Wd] [InnerProductSpace ℝ Wd]
  [CompleteSpace Wd] [NormedAddCommGroup We] [InnerProductSpace ℝ We] [CompleteSpace We] {m : ℕ}
  (G : Wg → Z → X) (E : We → X → Z) (D : Wd → X → ℝ)
/-- One epoch update relation of Algorithm 1: ascent on `D`, descent on `G`, descent on `E`. -/
def RegGanEpochStep (lam₁ lam₂ η_d η_g η_e : ℝ) (x₁ x₂ x₃ : Fin m → X) (z₁ z₂ : Fin m → Z)
    (w_g w_g' : Wg) (w_d w_d' : Wd) (w_e w_e' : We) : Prop :=
  (∃ g_d : Wd, HasGradientAt (fun w ↦ regGanDiscBatchLoss x₁ z₁ (G w_g) (D w)) g_d w_d ∧
    w_d' = w_d + η_d • g_d) ∧
  (∃ g_g : Wg, HasGradientAt (fun w ↦ regGanGenBatchLoss x₂ z₂ lam₁ lam₂ (G w) (E w_e) (D w_d'))
    g_g w_g ∧ w_g' = w_g - η_g • g_g) ∧
  (∃ g_e : We, HasGradientAt (fun w ↦ regGanEncBatchLoss x₃ lam₁ lam₂ (G w_g') (E w) (D w_d'))
    g_e w_e ∧ w_e' = w_e - η_e • g_e)
theorem RegGanEpochStep_def : RegGanEpochStep (m := m) G E D =
    fun lam₁ lam₂ η_d η_g η_e x₁ x₂ x₃ z₁ z₂ w_g w_g' w_d w_d' w_e w_e' ↦
      (∃ g_d : Wd, HasGradientAt (fun w ↦ regGanDiscBatchLoss x₁ z₁ (G w_g) (D w)) g_d w_d ∧
        w_d' = w_d + η_d • g_d) ∧
      (∃ g_g : Wg, HasGradientAt (fun w ↦ regGanGenBatchLoss x₂ z₂ lam₁ lam₂ (G w) (E w_e)
        (D w_d')) g_g w_g ∧ w_g' = w_g - η_g • g_g) ∧
      (∃ g_e : We, HasGradientAt (fun w ↦ regGanEncBatchLoss x₃ lam₁ lam₂ (G w_g') (E w) (D w_d'))
        g_e w_e ∧ w_e' = w_e - η_e • g_e) := by rfl
@[simp, grind =] theorem regGanEpochStep_iff (lam₁ lam₂ η_d η_g η_e : ℝ) (x₁ x₂ x₃ : Fin m → X)
    (z₁ z₂ : Fin m → Z) (w_g w_g' : Wg) (w_d w_d' : Wd) (w_e w_e' : We) :
    RegGanEpochStep G E D lam₁ lam₂ η_d η_g η_e x₁ x₂ x₃ z₁ z₂ w_g w_g' w_d w_d' w_e w_e' ↔
      (∃ g_d : Wd, HasGradientAt (fun w ↦ regGanDiscBatchLoss x₁ z₁ (G w_g) (D w)) g_d w_d ∧
        w_d' = w_d + η_d • g_d) ∧
      (∃ g_g : Wg, HasGradientAt (fun w ↦ regGanGenBatchLoss x₂ z₂ lam₁ lam₂ (G w) (E w_e)
        (D w_d')) g_g w_g ∧ w_g' = w_g - η_g • g_g) ∧
      (∃ g_e : We, HasGradientAt (fun w ↦ regGanEncBatchLoss x₃ lam₁ lam₂ (G w_g') (E w) (D w_d'))
        g_e w_e ∧ w_e' = w_e - η_e • g_e) := by rfl
end RegGanEpoch
/-- **Sign erratum (`§4.1.2`, `(T_G)` and `(T_E)`)**: `+ λ₂ log D(G(E(x)))` (`λ₂ > 0`)
assigns strictly lower encoder and generator loss to `D = 1/4` than to `D = 3/4`. -/
theorem not_regGan_plusSign_encourages_real :
    ∃ (P_r P_z : Measure ℝ) (G₁ G₂ E₁ E₂ D : ℝ → ℝ),
      IsProbabilityMeasure P_r ∧ IsProbabilityMeasure P_z ∧
      (∀ x : ℝ, D x ∈ Set.Ioo 0 1) ∧ (∀ z : ℝ, G₁ z = G₂ z → D (G₁ z) = D (G₂ z)) ∧
      ‖(0 : ℝ) - G₁ (E₁ 0)‖ = ‖(0 : ℝ) - G₂ (E₂ 0)‖ ∧
      D (G₁ (E₁ 0)) = 1 / 4 ∧ D (G₂ (E₂ 0)) = 3 / 4 ∧
      ∀ lam₁ lam₂ : ℝ, 0 < lam₂ →
        regGanEncLoss P_r lam₁ lam₂ G₁ E₁ D < regGanEncLoss P_r lam₁ lam₂ G₂ E₂ D ∧
        regGanGenLoss P_r P_z lam₁ lam₂ G₁ E₁ D < regGanGenLoss P_r P_z lam₁ lam₂ G₂ E₂ D := by
  let D : ℝ → ℝ := fun x ↦ if x < 0 then 1 / 4 else if x = 0 then 1 / 2 else 3 / 4
  refine ⟨Measure.dirac 0, Measure.dirac 0, fun z ↦ if z = 0 then 0 else -1 / 4,
    fun z ↦ if z = 0 then 0 else 1 / 4, fun _ ↦ 1, fun _ ↦ 1, D, inferInstance, inferInstance,
    fun x ↦ by dsimp [D]; split_ifs <;> norm_num, fun z hz ↦ by rw [hz], by simp,
    by simp [D]; norm_num, by simp [D], fun lam₁ lam₂ hlam₂ ↦ ?_⟩
  have hlt := mul_lt_mul_of_pos_left (Real.log_lt_log (by norm_num : (0 : ℝ) < 1 / 4)
    (by norm_num : (1 / 4 : ℝ) < 3 / 4)) hlam₂
  simp only [regGanEncLoss_apply, regGanGenLoss_apply, integral_dirac, D]
  constructor <;> norm_num <;> linarith

/-! ### 4. Computational Complexity Expressions (`§5.2`) -/
/-- Dominant per-iteration arithmetic scaling of uplink GD: `O(d n q M |K_up| L^3)`. -/
def uplinkComplexityScale (d n q M K_up_card L : ℕ) : ℝ :=
  ((d * n * q * M * K_up_card * L ^ 3 : ℕ) : ℝ)
theorem uplinkComplexityScale_def : uplinkComplexityScale = fun d n q M K_up_card L ↦
    ((d * n * q * M * K_up_card * L ^ 3 : ℕ) : ℝ) := by rfl
@[simp, grind =] theorem uplinkComplexityScale_apply (d n q M K_up_card L : ℕ) :
    uplinkComplexityScale d n q M K_up_card L =
      ((d * n * q * M * K_up_card * L ^ 3 : ℕ) : ℝ) := by rfl
/-- Dominant per-iteration arithmetic scaling of downlink GD: `O(p |K_dl| L^3)`. -/
def downlinkComplexityScale (p K_dl_card L : ℕ) : ℝ := ((p * K_dl_card * L ^ 3 : ℕ) : ℝ)
theorem downlinkComplexityScale_def :
    downlinkComplexityScale = fun p K_dl_card L ↦ ((p * K_dl_card * L ^ 3 : ℕ) : ℝ) := by rfl
@[simp, grind =] theorem downlinkComplexityScale_apply (p K_dl_card L : ℕ) :
    downlinkComplexityScale p K_dl_card L = ((p * K_dl_card * L ^ 3 : ℕ) : ℝ) := by rfl
/-- Iteration-count bound `log(C / ε) / (-log r)` for tolerance `ε` and contraction `0 < r < 1`. -/
def gdIterCountBound (C r eps : ℝ) : ℝ := Real.log (C / eps) / (-Real.log r)
theorem gdIterCountBound_def :
    gdIterCountBound = fun C r eps ↦ Real.log (C / eps) / (-Real.log r) := by rfl
@[simp, grind =] theorem gdIterCountBound_apply (C r eps : ℝ) :
    gdIterCountBound C r eps = Real.log (C / eps) / (-Real.log r) := by rfl
/-- The uplink per-iteration complexity scale is nonnegative. -/
theorem uplinkComplexityScale_nonneg (d n q M K_up_card L : ℕ) :
    0 ≤ uplinkComplexityScale d n q M K_up_card L := by
  rw [uplinkComplexityScale_apply]; exact Nat.cast_nonneg _
/-- The downlink per-iteration complexity scale is nonnegative. -/
theorem downlinkComplexityScale_nonneg (p K_dl_card L : ℕ) :
    0 ≤ downlinkComplexityScale p K_dl_card L := by
  rw [downlinkComplexityScale_apply]; exact Nat.cast_nonneg _
/-- Monotonicity of the uplink per-iteration complexity scale in all six parameters. -/
theorem uplinkComplexityScale_mono {d₁ d₂ n₁ n₂ q₁ q₂ M₁ M₂ K₁ K₂ L₁ L₂ : ℕ} (hd : d₁ ≤ d₂)
    (hn : n₁ ≤ n₂) (hq : q₁ ≤ q₂) (hM : M₁ ≤ M₂) (hK : K₁ ≤ K₂) (hL : L₁ ≤ L₂) :
    uplinkComplexityScale d₁ n₁ q₁ M₁ K₁ L₁ ≤ uplinkComplexityScale d₂ n₂ q₂ M₂ K₂ L₂ := by
  rw [uplinkComplexityScale_apply, uplinkComplexityScale_apply]
  exact_mod_cast Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul hd hn) hq) hM) hK) (Nat.pow_le_pow_left hL 3)
/-- Monotonicity of the downlink per-iteration complexity scale in all three parameters. -/
theorem downlinkComplexityScale_mono {p₁ p₂ K₁ K₂ L₁ L₂ : ℕ} (hp : p₁ ≤ p₂) (hK : K₁ ≤ K₂)
    (hL : L₁ ≤ L₂) : downlinkComplexityScale p₁ K₁ L₁ ≤ downlinkComplexityScale p₂ K₂ L₂ := by
  rw [downlinkComplexityScale_apply, downlinkComplexityScale_apply]
  exact_mod_cast Nat.mul_le_mul (Nat.mul_le_mul hp hK) (Nat.pow_le_pow_left hL 3)
/-- Bounding the uplink complexity scale over a pilot subcarrier subset `K_up ⊆ Fin K`. -/
theorem uplinkComplexityScale_le_of_finset {d n q M K L : ℕ} (K_up : Finset (Fin K)) :
    uplinkComplexityScale d n q M K_up.card L ≤ uplinkComplexityScale d n q M K L :=
  uplinkComplexityScale_mono le_rfl le_rfl le_rfl le_rfl
    (K_up.card_le_univ.trans_eq (Fintype.card_fin K)) le_rfl
/-- Bounding the downlink complexity scale over a pilot subcarrier subset `K_dl ⊆ Fin K`. -/
theorem downlinkComplexityScale_le_of_finset {p K L : ℕ} (K_dl : Finset (Fin K)) :
    downlinkComplexityScale p K_dl.card L ≤ downlinkComplexityScale p K L :=
  downlinkComplexityScale_mono le_rfl (K_dl.card_le_univ.trans_eq (Fintype.card_fin K)) le_rfl
/-- The geometric iteration-count bound is nonnegative when `0 < r < 1` and `0 < ε ≤ C`. -/
theorem gdIterCountBound_nonneg {C r eps : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (heps : 0 < eps)
    (hC : eps ≤ C) : 0 ≤ gdIterCountBound C r eps :=
  div_nonneg (Real.log_nonneg ((one_le_div heps).mpr hC)) (by linarith [Real.log_neg hr0 hr1])
/-- Smaller target tolerances `ε₁ ≤ ε₂` yield larger iteration-count bounds. -/
theorem gdIterCountBound_antitone_eps {C r eps₁ eps₂ : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hC : 0 < C)
    (h1 : 0 < eps₁) (h12 : eps₁ ≤ eps₂) : gdIterCountBound C r eps₂ ≤ gdIterCountBound C r eps₁ :=
  div_le_div_of_nonneg_right (Real.log_le_log (div_pos hC (lt_of_lt_of_le h1 h12))
    (div_le_div_of_nonneg_left hC.le h1 h12)) (by linarith [Real.log_neg hr0 hr1])
/-- `O(log(1/ε))` iteration bound under geometric contraction `e t ≤ r^t * e₀`. -/
theorem gd_geometric_decay_iter_bound {r e₀ : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (he₀ : 0 ≤ e₀)
    {e : ℕ → ℝ} (hdecay : ∀ t : ℕ, e t ≤ r ^ t * e₀) {eps : ℝ} (heps : 0 < eps)
    {N : ℕ} (hN : gdIterCountBound e₀ r eps ≤ N) : e N ≤ eps := by
  refine (hdecay N).trans ?_; rcases he₀.eq_or_lt with rfl | he₀_pos; · simpa using heps.le
  rw [gdIterCountBound_apply, div_le_iff₀ (by linarith [Real.log_neg hr0 hr1])] at hN
  have hexp := Real.exp_le_exp.mpr (by rw [Real.log_inv, Real.log_pow]; linarith :
    Real.log (e₀ / eps) ≤ Real.log ((r ^ N)⁻¹))
  rw [Real.exp_log (div_pos he₀_pos heps), Real.exp_log (inv_pos.mpr (pow_pos hr0 N)),
    div_le_iff₀ heps] at hexp
  exact (mul_le_mul_of_nonneg_left hexp (pow_pos hr0 N).le).trans_eq
    (mul_inv_cancel_left₀ (pow_pos hr0 N).ne' eps)
/-- Choosing `N = ⌈gdIterCountBound e₀ r ε⌉₊` yields `e N ≤ ε`. -/
theorem gd_geometric_decay_natCeil {r e₀ : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (he₀ : 0 ≤ e₀)
    {e : ℕ → ℝ} (hdecay : ∀ t : ℕ, e t ≤ r ^ t * e₀) {eps : ℝ} (heps : 0 < eps) :
    e (Nat.ceil (gdIterCountBound e₀ r eps)) ≤ eps :=
  gd_geometric_decay_iter_bound hr0 hr1 he₀ hdecay heps (Nat.le_ceil _)

/-! ### 5. Downlink Identifiability: Rank Refutations and Sharp Equivalence (`§5.3`) -/
/-- Rank of the stacked downlink pilot matrix `ℬ(α, τ, θ)`. -/
def downlinkMatrixRank {L M K p : ℕ} (K_dl : Finset (Fin K)) (M_dl : Finset (Fin M))
    (dBar B lam_dl : ℝ) (S_dl : Fin K → Matrix (Fin p) (Fin M_dl.card) ℂ)
    (x : FreqIndepParam L) : ℕ := (downlinkStackedMatrix K_dl M_dl dBar B lam_dl S_dl x).rank
theorem downlinkMatrixRank_def {L M K p : ℕ} (K_dl : Finset (Fin K)) (M_dl : Finset (Fin M)) :
    (downlinkMatrixRank (L := L) (p := p) K_dl M_dl) = fun dBar B lam_dl S_dl x ↦
      (downlinkStackedMatrix K_dl M_dl dBar B lam_dl S_dl x).rank := by rfl
@[simp, grind =] theorem downlinkMatrixRank_apply {L M K p : ℕ} (K_dl : Finset (Fin K))
    (M_dl : Finset (Fin M)) (dBar B lam_dl : ℝ)
    (S_dl : Fin K → Matrix (Fin p) (Fin M_dl.card) ℂ) (x : FreqIndepParam L) :
    downlinkMatrixRank K_dl M_dl dBar B lam_dl S_dl x =
      (downlinkStackedMatrix K_dl M_dl dBar B lam_dl S_dl x).rank := by rfl
private lemma cexp_I_mul_pi : Complex.exp (Complex.I * ↑Real.pi) = -1 := by
  rw [mul_comm, Complex.exp_ofReal_mul_I, Real.cos_pi, Real.sin_pi]; simp
private lemma sum_fin_card_three {α : Type*} [AddCommMonoid α] {n : ℕ} (h : n = 3) (f : Fin n → α) :
    ∑ i : Fin n, f i = f (Fin.cast h.symm 0) + f (Fin.cast h.symm 1) + f (Fin.cast h.symm 2) := by
  subst h; simp [Fin.sum_univ_three, add_assoc]
private lemma witness2_props {θ₀ θ₁ : ℝ} (hθ₀ : θ₀ ∈ Set.Ioo 0 (2 * Real.pi))
    (hθ₁ : θ₁ ∈ Set.Ioo 0 (2 * Real.pi)) (hθne : θ₀ ≠ θ₁) :
    let x : FreqIndepParam 2 := WithLp.toLp 2 ![!₂[1, 1], !₂[1, 2], !₂[θ₀, θ₁]]
    x ∈ feasibleChannelSet 2 ∧ (∀ l : Fin 2, 0 < paramAlpha x l ∧ 0 < paramTau x l ∧
      paramTheta x l ∈ Set.Ioo 0 (2 * Real.pi)) ∧ Function.Injective (paramTheta x) := by
  dsimp only; refine ⟨?_, ?_, fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩
  · simp only [mem_feasibleChannelSet_iff, Fin.forall_fin_two, PiLp.toLp_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact ⟨⟨by norm_num, by norm_num, hθ₀.1.le, hθ₀.2.le⟩,
      ⟨by norm_num, by norm_num, hθ₁.1.le, hθ₁.2.le⟩⟩
  · simp only [paramAlpha_apply, paramTau_apply, paramTheta_apply, PiLp.toLp_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_fin_one,
      Fin.isValue, Fin.forall_fin_two]
    exact ⟨⟨one_pos, one_pos, hθ₀⟩, ⟨one_pos, by norm_num, hθ₁⟩⟩
/-- **Identifiability refutation (`|M_dl| < L`)**: with `|M_dl| = 1 < 2 = L` and `|K_dl| = 2`,
`rank(ℬ) = 2 ≠ 1 = min(|M_dl|, L)` under all standing assumptions and orthonormal pilot rows. -/
theorem not_downlinkMatrix_rank_eq_min_of_lt :
    ∃ (K_dl : Finset (Fin 2)) (M_dl : Finset (Fin 4)) (dBar B lam_dl : ℝ)
      (S_dl : Fin 2 → Matrix (Fin 1) (Fin M_dl.card) ℂ) (x : FreqIndepParam 2),
      K_dl.Nonempty ∧ M_dl.Nonempty ∧ M_dl.card < 2 ∧ x ∈ feasibleChannelSet 2 ∧
      (∀ l : Fin 2, 0 < paramAlpha x l ∧ 0 < paramTau x l ∧
        paramTheta x l ∈ Set.Ioo 0 (2 * Real.pi)) ∧
      Function.Injective (paramTheta x) ∧ 0 < dBar ∧ 0 < B ∧ 0 < lam_dl ∧
      (∀ k : Fin 2, S_dl k * (S_dl k)ᴴ = (1 : Matrix (Fin 1) (Fin 1) ℂ)) ∧
      downlinkMatrixRank K_dl M_dl dBar B lam_dl S_dl x = 2 ∧
      downlinkMatrixRank K_dl M_dl dBar B lam_dl S_dl x ≠ min M_dl.card 2 ∧
      downlinkMatrixRank K_dl M_dl dBar B lam_dl S_dl x ≠ M_dl.card := by
  let K_dl : Finset (Fin 2) := Finset.univ; let M_dl : Finset (Fin 4) := {0}
  have hMcard : M_dl.card = 1 := by decide
  let S_dl : Fin 2 → Matrix (Fin 1) (Fin M_dl.card) ℂ := fun _ ↦ Matrix.of fun _ _ ↦ 1
  let x : FreqIndepParam 2 := WithLp.toLp 2 ![!₂[1, 1], !₂[1, 2], !₂[Real.pi / 6, Real.pi / 3]]
  have hpi := Real.pi_pos
  obtain ⟨hx, hpos, hinj⟩ := witness2_props (θ₀ := Real.pi / 6) (θ₁ := Real.pi / 3)
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hS : ∀ k : Fin 2, S_dl k * (S_dl k)ᴴ = (1 : Matrix (Fin 1) (Fin 1) ℂ) := fun _ ↦
    Matrix.ext fun i j ↦ by fin_cases i; fin_cases j; simp [Matrix.mul_apply, S_dl, hMcard]
  let e : (K_dl × Fin 1) ≃ Fin 2 := ⟨fun kr ↦ kr.1.1, fun i ↦ (⟨i, Finset.mem_univ i⟩, 0),
    fun ⟨⟨_, _⟩, r⟩ ↦ by fin_cases r; rfl, fun _ ↦ rfl⟩
  have hm : (M_dl.orderEmbOfFin rfl (Fin.cast hMcard.symm 0)).1 = 0 :=
    congrArg Fin.val (Finset.mem_singleton.mp (Finset.orderEmbOfFin_mem M_dl rfl _))
  have hBmat : (downlinkStackedMatrix K_dl M_dl 1 1 1 S_dl x).reindex e (Equiv.refl (Fin 2)) =
      !![(1 : ℂ), 1; -1, 1] := Matrix.ext fun i j ↦ by
    have hsum1 : ∀ {n : ℕ} (h : n = 1) (f : Fin n → ℂ), ∑ a, f a = f (Fin.cast h.symm 0) :=
      fun h f ↦ by subst h; simp
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, downlinkStackedMatrix_apply,
      downlinkPilotMatrix_apply, S_dl, Matrix.of_apply, one_mul, Equiv.refl_symm,
      Equiv.refl_apply, hsum1 hMcard, subArrayResponse_apply, arrayResponse_apply, hm]
    fin_cases i <;> fin_cases j <;> simp [e, x, cexp_I_mul_pi,
      show Complex.exp (Complex.I * (↑Real.pi * 2)) = 1 by
        rw [show Complex.I * (↑Real.pi * 2) = 2 * ↑Real.pi * Complex.I by ring,
          Complex.exp_two_pi_mul_I]]
  have hrank : downlinkMatrixRank K_dl M_dl 1 1 1 S_dl x = 2 := by
    rw [downlinkMatrixRank_apply, ← Matrix.rank_reindex e (Equiv.refl (Fin 2)), hBmat]
    exact (Matrix.rank_of_det_ne_zero (by rw [Matrix.det_fin_two_of]; norm_num)).trans
      (Fintype.card_fin 2)
  refine ⟨K_dl, M_dl, 1, 1, 1, S_dl, x, ⟨0, Finset.mem_univ 0⟩, ⟨0, by simp [M_dl]⟩,
    by simp [hMcard], hx, hpos, hinj, one_pos, one_pos, one_pos, hS, hrank, ?_, ?_⟩ <;>
    · rw [hrank, hMcard]; norm_num
/-- **Identifiability refutation (`|M_dl| > L`)**: with `|M_dl| = 3 > 2 = L` and `p |K_dl| = 2 ≥ L`,
under all standing assumptions and orthonormal pilot rows, `rank(ℬ) = 1 < 2 = min(|M_dl|, L)` and
distinct feasible phases collide. -/
theorem not_downlinkMatrix_rank_eq_min_of_gt :
    ∃ (K_dl : Finset (Fin 2)) (M_dl : Finset (Fin 4)) (dBar B lam_dl : ℝ)
      (S_dl : Fin 2 → Matrix (Fin 2) (Fin M_dl.card) ℂ) (x : FreqIndepParam 2)
      (φ₁ φ₂ : EuclideanSpace ℝ (Fin 2)),
      K_dl.Nonempty ∧ M_dl.Nonempty ∧ 2 < M_dl.card ∧ 2 ≤ 2 * K_dl.card ∧
      x ∈ feasibleChannelSet 2 ∧
      (∀ l : Fin 2, 0 < paramAlpha x l ∧ 0 < paramTau x l ∧
        paramTheta x l ∈ Set.Ioo 0 (2 * Real.pi)) ∧
      Function.Injective (paramTheta x) ∧ 0 < dBar ∧ 0 < B ∧ 0 < lam_dl ∧
      (∀ k : Fin 2, S_dl k * (S_dl k)ᴴ = (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∧
      downlinkMatrixRank K_dl M_dl dBar B lam_dl S_dl x = 1 ∧
      downlinkMatrixRank K_dl M_dl dBar B lam_dl S_dl x ≠ min M_dl.card 2 ∧
      φ₁ ∈ feasiblePhaseSet 2 ∧ φ₂ ∈ feasiblePhaseSet 2 ∧ φ₁ ≠ φ₂ ∧
      downlinkPhaseVec φ₁ ≠ downlinkPhaseVec φ₂ ∧
      downlinkStackedMatrix K_dl M_dl dBar B lam_dl S_dl x *ᵥ downlinkPhaseVec φ₁ =
        downlinkStackedMatrix K_dl M_dl dBar B lam_dl S_dl x *ᵥ downlinkPhaseVec φ₂ := by
  let K_dl : Finset (Fin 2) := {0}; let M_dl : Finset (Fin 4) := {0, 1, 2}
  have hMcard : M_dl.card = 3 := by decide
  let S_dl : Fin 2 → Matrix (Fin 2) (Fin M_dl.card) ℂ :=
    fun _ ↦ Matrix.of fun r i ↦ if r.1 = i.1 then 1 else 0
  let x : FreqIndepParam 2 :=
    WithLp.toLp 2 ![!₂[1, 1], !₂[1, 2], !₂[Real.pi / 6, 5 * Real.pi / 6]]
  let φ₁ : EuclideanSpace ℝ (Fin 2) := !₂[0, Real.pi]
  let φ₂ : EuclideanSpace ℝ (Fin 2) := !₂[Real.pi, 0]
  have hpi := Real.pi_pos
  obtain ⟨hx, hpos, hinj⟩ := witness2_props (θ₀ := Real.pi / 6) (θ₁ := 5 * Real.pi / 6)
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hS : ∀ k : Fin 2, S_dl k * (S_dl k)ᴴ = (1 : Matrix (Fin 2) (Fin 2) ℂ) := fun _ ↦
    Matrix.ext fun r₁ r₂ ↦ by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, S_dl, Matrix.of_apply,
        sum_fin_card_three hMcard]
      fin_cases r₁ <;> fin_cases r₂ <;> simp
  let Bmat := downlinkStackedMatrix K_dl M_dl 1 1 2 S_dl x
  have hcol_eq : Bmat.col 1 = Bmat.col 0 := funext fun ⟨⟨k, hk⟩, r⟩ ↦ by
    obtain rfl : k = 0 := by simpa [K_dl] using hk
    simp [Bmat, downlinkStackedMatrix_apply, downlinkPilotMatrix_apply, x,
      subArrayResponse_apply, arrayResponse_apply,
      show Real.sin (5 * Real.pi / 6) = Real.sin (Real.pi / 6) by
        rw [show 5 * Real.pi / 6 = Real.pi - Real.pi / 6 by ring, Real.sin_pi_sub]]
  have hrank : downlinkMatrixRank K_dl M_dl 1 1 2 S_dl x = 1 := by
    rw [downlinkMatrixRank_apply, Matrix.rank_eq_finrank_span_cols,
      show Set.range Bmat.col = {Bmat.col 0} from Set.ext fun v ↦
        ⟨fun ⟨j, hj⟩ ↦ by fin_cases j <;> simp [← hj, hcol_eq], by rintro rfl; exact ⟨0, rfl⟩⟩]
    exact finrank_span_singleton fun h ↦ by
      simpa [Bmat, downlinkStackedMatrix_apply, downlinkPilotMatrix_apply, S_dl,
        sum_fin_card_three hMcard, x, subArrayResponse_apply, arrayResponse_apply,
        Complex.exp_ne_zero] using congrFun h (⟨0, by simp [K_dl]⟩, 0)
  refine ⟨K_dl, M_dl, 1, 1, 2, S_dl, x, φ₁, φ₂, ⟨0, by simp [K_dl]⟩, ⟨0, by simp [M_dl]⟩,
    by simp [hMcard], by simp [K_dl], hx, hpos, hinj, one_pos, one_pos, by norm_num, hS, hrank,
    by rw [hrank, hMcard]; norm_num,
    (mem_feasiblePhaseSet_iff φ₁).2 (Fin.forall_fin_two.2 ⟨⟨le_rfl, Real.two_pi_pos.le⟩,
      ⟨hpi.le, by dsimp [φ₁]; linarith⟩⟩),
    (mem_feasiblePhaseSet_iff φ₂).2 (Fin.forall_fin_two.2 ⟨⟨hpi.le, by dsimp [φ₂]; linarith⟩,
      ⟨le_rfl, Real.two_pi_pos.le⟩⟩),
    fun h ↦ by have h0 := congrFun (congrArg WithLp.ofLp h) 0; simp [φ₁, φ₂] at h0; linarith,
    fun h ↦ by
      have h0 := congrFun h 0; simp [downlinkPhaseVec_apply, φ₁, φ₂, cexp_I_mul_pi] at h0
      norm_num at h0,
    by change Bmat *ᵥ _ = Bmat *ᵥ _; ext kr
       simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
         show Bmat kr 1 = Bmat kr 0 from congrFun hcol_eq kr, downlinkPhaseVec_apply, φ₁, φ₂,
         Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_zero, mul_zero,
         Complex.exp_zero, mul_one, cexp_I_mul_pi]; ring⟩
/-- Universal refutation of the literal rank claim `rank(ℬ) = min(|M_dl|, L)` from `§5.3`. -/
theorem not_literal_identifiability_rank_claim :
    ¬ (∀ {L M K p : ℕ} (K_dl : Finset (Fin K)) (M_dl : Finset (Fin M)) (dBar B lam_dl : ℝ)
        (S_dl : Fin K → Matrix (Fin p) (Fin M_dl.card) ℂ) (x : FreqIndepParam L),
        0 < L → 0 < M → 0 < K → 0 < p → K_dl.Nonempty → M_dl.Nonempty →
        x ∈ feasibleChannelSet L →
        (∀ l : Fin L, 0 < paramAlpha x l ∧ 0 < paramTau x l ∧
          paramTheta x l ∈ Set.Ioo 0 (2 * Real.pi)) →
        Function.Injective (paramTheta x) → 0 < dBar → 0 < B → 0 < lam_dl →
        (∀ k : Fin K, S_dl k * (S_dl k)ᴴ = (1 : Matrix (Fin p) (Fin p) ℂ)) →
        downlinkMatrixRank K_dl M_dl dBar B lam_dl S_dl x = min M_dl.card L) := by
  intro h; obtain ⟨K_dl, M_dl, dBar, B, lam_dl, S_dl, x, hK, hM, _, hx, hpos, hinj, hd, hB, hl,
    hS, _, hne, _⟩ := not_downlinkMatrix_rank_eq_min_of_lt
  exact hne (h K_dl M_dl dBar B lam_dl S_dl x (by decide) (by decide) (by decide) (by decide)
    hK hM hx hpos hinj hd hB hl hS)
/-- Universal refutation of the `|M_dl| > L`, `p |K_dl| ≥ L` full-column-rank claim (`§5.3`). -/
theorem not_literal_identifiability_fullRank_of_gt :
    ¬ (∀ {L M K p : ℕ} (K_dl : Finset (Fin K)) (M_dl : Finset (Fin M)) (dBar B lam_dl : ℝ)
        (S_dl : Fin K → Matrix (Fin p) (Fin M_dl.card) ℂ) (x : FreqIndepParam L),
        0 < L → 0 < M → 0 < K → 0 < p → K_dl.Nonempty → M_dl.Nonempty →
        L < M_dl.card → L ≤ p * K_dl.card → x ∈ feasibleChannelSet L →
        (∀ l : Fin L, 0 < paramAlpha x l ∧ 0 < paramTau x l ∧
          paramTheta x l ∈ Set.Ioo 0 (2 * Real.pi)) →
        Function.Injective (paramTheta x) → 0 < dBar → 0 < B → 0 < lam_dl →
        (∀ k : Fin K, S_dl k * (S_dl k)ᴴ = (1 : Matrix (Fin p) (Fin p) ℂ)) →
        downlinkMatrixRank K_dl M_dl dBar B lam_dl S_dl x = L) := by
  intro h; obtain ⟨K_dl, M_dl, dBar, B, lam_dl, S_dl, x, _, _, hK, hM, hgt, hpK, hx, hpos, hinj,
    hd, hB, hl, hS, hr1, _⟩ := not_downlinkMatrix_rank_eq_min_of_gt
  have hr2 := h K_dl M_dl dBar B lam_dl S_dl x (by decide) (by decide) (by decide) (by decide)
    hK hM hgt hpK hx hpos hinj hd hB hl hS; omega
/-- Joint non-vacuity witness showing all standing assumptions in `§5.3` hold with `rank = 2`. -/
theorem exists_nontrivial_downlink_identifiability_witness :
    ∃ (K_dl : Finset (Fin 2)) (M_dl : Finset (Fin 4)) (dBar B lam_dl : ℝ)
      (S_dl : Fin 2 → Matrix (Fin 1) (Fin M_dl.card) ℂ) (x : FreqIndepParam 2),
      K_dl.Nonempty ∧ M_dl.Nonempty ∧ x ∈ feasibleChannelSet 2 ∧
      (∀ l : Fin 2, 0 < paramAlpha x l ∧ 0 < paramTau x l ∧
        paramTheta x l ∈ Set.Ioo 0 (2 * Real.pi)) ∧
      Function.Injective (paramTheta x) ∧ 0 < dBar ∧ 0 < B ∧ 0 < lam_dl ∧
      (∀ k : Fin 2, S_dl k * (S_dl k)ᴴ = (1 : Matrix (Fin 1) (Fin 1) ℂ)) ∧
      downlinkMatrixRank K_dl M_dl dBar B lam_dl S_dl x = 2 := by
  obtain ⟨K_dl, M_dl, dBar, B, lam_dl, S_dl, x, hK, hM, _, hx, hpos, hinj, hd, hB, hl, hS,
    hr, _⟩ := not_downlinkMatrix_rank_eq_min_of_lt
  exact ⟨K_dl, M_dl, dBar, B, lam_dl, S_dl, x, hK, hM, hx, hpos, hinj, hd, hB, hl, hS, hr⟩
private lemma matrix_mulVec_injective_iff_rank_eq {L : ℕ} {α : Type*} (A : Matrix α (Fin L) ℂ) :
    Function.Injective (A *ᵥ ·) ↔ A.rank = L := by
  have hdim := A.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, ← Matrix.rank] at hdim
  change Function.Injective A.mulVecLin ↔ _
  rw [(LinearMap.ker_eq_bot (f := A.mulVecLin)).symm, ← Submodule.finrank_eq_zero]; omega
section Identifiability
variable {L M K p : ℕ} (K_dl : Finset (Fin K)) (M_dl : Finset (Fin M)) (dBar B lam_dl : ℝ)
  (S_dl : Fin K → Matrix (Fin p) (Fin M_dl.card) ℂ)
/-- Sharp universal upper bound `rank(ℬ) ≤ min(p |K_dl|, L)`. -/
theorem downlinkStackedMatrix_rank_le (x : FreqIndepParam L) :
    downlinkMatrixRank K_dl M_dl dBar B lam_dl S_dl x ≤ min (K_dl.card * p) L := by
  rw [downlinkMatrixRank_apply]
  exact le_min ((Matrix.rank_le_card_height _).trans_eq (by
    rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]))
    ((Matrix.rank_le_card_width _).trans_eq (Fintype.card_fin L))
/-- Single-subcarrier rank bound: when `|K_dl| = 1`, `rank(ℬ) ≤ |M_dl|`. -/
theorem downlinkStackedMatrix_rank_le_subarray_of_card_one (x : FreqIndepParam L)
    (hK : K_dl.card = 1) : downlinkMatrixRank K_dl M_dl dBar B lam_dl S_dl x ≤ M_dl.card := by
  obtain ⟨k₀, hk₀⟩ := Finset.card_eq_one.mp hK
  let e : (K_dl × Fin p) ≃ Fin p := ⟨fun kr ↦ kr.2, fun r ↦ (⟨k₀, by simp [hk₀]⟩, r),
    fun ⟨⟨_, hk⟩, _⟩ ↦ by simp [show _ = k₀ by simpa [hk₀] using hk], fun _ ↦ rfl⟩
  rw [downlinkMatrixRank_apply, ← Matrix.rank_reindex e (Equiv.refl _),
    show (downlinkStackedMatrix K_dl M_dl dBar B lam_dl S_dl x).reindex e (Equiv.refl _) =
      downlinkPilotMatrix M_dl dBar B lam_dl S_dl k₀ x from by ext r l; simp [e],
    downlinkPilotMatrix_def]
  exact (Matrix.rank_mul_le_right _ _).trans
    ((Matrix.rank_le_card_height _).trans_eq (Fintype.card_fin M_dl.card))
/-- Sharp gain-vector identifiability equivalence: `ℬ *ᵥ ·` is injective iff `rank(ℬ) = L`. -/
theorem downlinkComplexGain_identifiable_iff_rank_eq (x : FreqIndepParam L) :
    Function.Injective (downlinkStackedMatrix K_dl M_dl dBar B lam_dl S_dl x *ᵥ ·) ↔
      downlinkMatrixRank K_dl M_dl dBar B lam_dl S_dl x = L := matrix_mulVec_injective_iff_rank_eq _
/-- Sharp `DL-LS` gain-vector identifiability: `ℬ̃ *ᵥ ·` is injective iff `rank(ℬ̃) = L`. -/
theorem downlinkTildeMatrix_identifiable_iff_rank_eq (τ θ : EuclideanSpace ℝ (Fin L)) :
    Function.Injective (downlinkComplexGainMatrix K_dl M_dl dBar B lam_dl S_dl τ θ *ᵥ ·) ↔
      (downlinkComplexGainMatrix K_dl M_dl dBar B lam_dl S_dl τ θ).rank = L :=
  matrix_mulVec_injective_iff_rank_eq _
/-- When all path gains `α_l` are nonzero, `rank(ℬ) = rank(ℬ̃)`. -/
theorem downlinkStackedMatrix_rank_eq_tildeB_rank (x : FreqIndepParam L)
    (hα : ∀ l : Fin L, paramAlpha x l ≠ 0) :
    downlinkMatrixRank K_dl M_dl dBar B lam_dl S_dl x = (downlinkComplexGainMatrix K_dl M_dl dBar B
      lam_dl S_dl (paramTau x) (paramTheta x)).rank := by
  have hfac : downlinkStackedMatrix K_dl M_dl dBar B lam_dl S_dl x =
      downlinkComplexGainMatrix K_dl M_dl dBar B lam_dl S_dl (paramTau x) (paramTheta x) *
        Matrix.diagonal fun l ↦ (x 0 l : ℂ) := by
    ext kr l; simp only [Matrix.mul_diagonal, downlinkStackedMatrix_apply,
      downlinkPilotMatrix_apply, downlinkComplexGainMatrix_apply, paramTau_apply,
      paramTheta_apply, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [downlinkMatrixRank_apply, hfac, Matrix.rank_mul_eq_left_of_isUnit_det _ _ (by
    rw [Matrix.det_diagonal]; exact IsUnit.mk0 _ (Finset.prod_ne_zero_iff.2 fun l _ ↦
      Complex.ofReal_ne_zero.mpr (by simpa [paramAlpha_apply] using hα l)))]
/-- When `rank(ℬ) = L`, `g(φ)` is uniquely identifiable and `φ_l` is unique modulo `2π`. -/
theorem downlinkPhase_identifiable_of_rank_eq (x : FreqIndepParam L)
    (hrank : downlinkMatrixRank K_dl M_dl dBar B lam_dl S_dl x = L)
    {φ₁ φ₂ : EuclideanSpace ℝ (Fin L)}
    (heq : downlinkStackedMatrix K_dl M_dl dBar B lam_dl S_dl x *ᵥ downlinkPhaseVec φ₁ =
      downlinkStackedMatrix K_dl M_dl dBar B lam_dl S_dl x *ᵥ downlinkPhaseVec φ₂) :
    downlinkPhaseVec φ₁ = downlinkPhaseVec φ₂ ∧
      ∀ l : Fin L, ∃ m : ℤ, φ₁ l - φ₂ l = 2 * Real.pi * (m : ℝ) := by
  have hg := ((downlinkComplexGain_identifiable_iff_rank_eq K_dl M_dl dBar B lam_dl S_dl x).2
    hrank) heq
  refine ⟨hg, fun l ↦ ?_⟩
  have hl := congrFun hg l; simp only [downlinkPhaseVec_apply] at hl
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp (show Complex.exp (Complex.I * ↑(φ₁ l - φ₂ l)) = 1
    by push_cast; rw [mul_sub, Complex.exp_sub, hl, div_self (Complex.exp_ne_zero _)])
  have him := congrArg Complex.im hm; simp at him; exact ⟨m, by linarith⟩
/-- On `[0, 2π)^L`, full column rank `rank(ℬ) = L` yields exact phase equality `φ₁ = φ₂`. -/
theorem downlinkPhase_eq_of_rank_eq_of_mem_Ico (x : FreqIndepParam L)
    (hrank : downlinkMatrixRank K_dl M_dl dBar B lam_dl S_dl x = L)
    {φ₁ φ₂ : EuclideanSpace ℝ (Fin L)} (hφ₁ : ∀ l : Fin L, φ₁ l ∈ Set.Ico 0 (2 * Real.pi))
    (hφ₂ : ∀ l : Fin L, φ₂ l ∈ Set.Ico 0 (2 * Real.pi))
    (heq : downlinkStackedMatrix K_dl M_dl dBar B lam_dl S_dl x *ᵥ downlinkPhaseVec φ₁ =
      downlinkStackedMatrix K_dl M_dl dBar B lam_dl S_dl x *ᵥ downlinkPhaseVec φ₂) : φ₁ = φ₂ := by
  obtain ⟨_, hdiff⟩ := downlinkPhase_identifiable_of_rank_eq K_dl M_dl dBar B lam_dl S_dl x
    hrank heq
  ext l; obtain ⟨m, hm⟩ := hdiff l; have hpi := Real.two_pi_pos
  have : (-1 : ℤ) < m ∧ m < 1 :=
    ⟨by exact_mod_cast (by nlinarith [(hφ₁ l).1, (hφ₂ l).2] : (-1 : ℝ) < m),
     by exact_mod_cast (by nlinarith [(hφ₁ l).2, (hφ₂ l).1] : (m : ℝ) < 1)⟩
  rw [show m = 0 by omega, Int.cast_zero, mul_zero, sub_eq_zero] at hm; exact hm
end Identifiability

/-! ### 6. Data Preprocessing, Permutation Invariance, and NMSE (`§6.1.2`, `§6.3.1`) -/
section Preprocessing
variable {L : ℕ}
/-- Permuting the `L` propagation paths inside a frequency-independent parameter tuple. -/
def permuteFreqIndepParam (σ : Equiv.Perm (Fin L)) (x : FreqIndepParam L) : FreqIndepParam L :=
  WithLp.toLp 2 fun i : Fin 3 ↦ WithLp.toLp 2 fun l : Fin L ↦ x i (σ l)
theorem permuteFreqIndepParam_def : (permuteFreqIndepParam (L := L)) = fun σ x ↦
    WithLp.toLp 2 fun i : Fin 3 ↦ WithLp.toLp 2 fun l : Fin L ↦ x i (σ l) := by rfl
@[simp, grind =] theorem permuteFreqIndepParam_apply (σ : Equiv.Perm (Fin L))
    (x : FreqIndepParam L) (i : Fin 3) (l : Fin L) :
    permuteFreqIndepParam σ x i l = x i (σ l) := by rfl
/-- Permuting the `L` propagation paths inside an uplink parameter tuple `(x, φ)`. -/
def permuteUplinkParam (σ : Equiv.Perm (Fin L)) (xp : UplinkParam L) : UplinkParam L :=
  WithLp.toLp 2 (permuteFreqIndepParam σ xp.fst, WithLp.toLp 2 fun l : Fin L ↦ xp.snd (σ l))
theorem permuteUplinkParam_def : (permuteUplinkParam (L := L)) = fun σ xp ↦ WithLp.toLp 2
    (permuteFreqIndepParam σ xp.fst, WithLp.toLp 2 fun l : Fin L ↦ xp.snd (σ l)) := by rfl
@[simp, grind =] theorem permuteUplinkParam_fst (σ : Equiv.Perm (Fin L)) (xp : UplinkParam L) :
    (permuteUplinkParam σ xp).fst = permuteFreqIndepParam σ xp.fst := by rfl
@[simp, grind =] theorem permuteUplinkParam_snd (σ : Equiv.Perm (Fin L)) (xp : UplinkParam L)
    (l : Fin L) : (permuteUplinkParam σ xp).snd l = xp.snd (σ l) := by rfl
/-- Path permutation invariance of `uplinkChannelEntry` (`§6.1.2`). -/
theorem uplinkChannelEntry_permute {K : ℕ} (B : ℝ) (lam : Fin K → ℝ) (dBar : ℝ) (k : Fin K)
    (m : ℕ) (σ : Equiv.Perm (Fin L)) (xp : UplinkParam L) :
    uplinkChannelEntry B lam dBar k m (permuteUplinkParam σ xp) =
      uplinkChannelEntry B lam dBar k m xp := by
  simp only [uplinkChannelEntry_apply, channelPhase_apply, permuteUplinkParam_fst,
    permuteFreqIndepParam_apply, permuteUplinkParam_snd]; exact Fintype.sum_equiv σ _ _ fun _ ↦ rfl
/-- Path permutation invariance of `uplinkChannel`. -/
theorem uplinkChannel_permute {M K : ℕ} (dBar B : ℝ) (lam : Fin K → ℝ) (k : Fin K)
    (σ : Equiv.Perm (Fin L)) (xp : UplinkParam L) :
    uplinkChannel (M := M) dBar B lam k (permuteUplinkParam σ xp) =
      uplinkChannel (M := M) dBar B lam k xp := by
  ext m; simpa [uplinkChannel_apply] using uplinkChannelEntry_permute B lam dBar k m.1 σ xp
/-- Path permutation invariance of `downlinkChannel`. -/
theorem downlinkChannel_permute {M K : ℕ} (M_dl : Finset (Fin M)) (dBar B lam_dl : ℝ)
    (k : Fin K) (σ : Equiv.Perm (Fin L)) (xp : UplinkParam L) :
    downlinkChannel M_dl dBar B lam_dl k (permuteUplinkParam σ xp) =
      downlinkChannel M_dl dBar B lam_dl k xp := by
  ext i; simp only [downlinkChannel_apply, permuteUplinkParam_fst, permuteFreqIndepParam_apply,
    permuteUplinkParam_snd]; exact Fintype.sum_equiv σ _ _ fun _ ↦ rfl
/-- Path permutation preserves membership in `feasibleChannelSet L`. -/
theorem permuteFreqIndepParam_mem_feasibleChannelSet (σ : Equiv.Perm (Fin L))
    {x : FreqIndepParam L} (hx : x ∈ feasibleChannelSet L) :
    permuteFreqIndepParam σ x ∈ feasibleChannelSet L := by
  rw [mem_feasibleChannelSet_iff] at hx ⊢; exact fun l ↦ hx (σ l)
/-- Any frequency-independent parameter tuple can be sorted in nondecreasing delay order `τ`. -/
theorem exists_perm_monotone_tau (x : FreqIndepParam L) :
    ∃ σ : Equiv.Perm (Fin L), Monotone (paramTau (permuteFreqIndepParam σ x)) :=
  ⟨Tuple.sort (paramTau x), fun _ _ hij ↦ by
    simpa [paramTau_apply, permuteFreqIndepParam_apply] using Tuple.monotone_sort (paramTau x) hij⟩
/-- Log-scale path-gain preprocessing `α̃ = log₁₀(α)` (`§6.1.2`). -/
def preprocessAlpha (α : EuclideanSpace ℝ (Fin L)) : EuclideanSpace ℝ (Fin L) :=
  WithLp.toLp 2 fun l : Fin L ↦ Real.logb 10 (α l)
theorem preprocessAlpha_def : (preprocessAlpha (L := L)) = fun α ↦
    WithLp.toLp 2 fun l : Fin L ↦ Real.logb 10 (α l) := by rfl
@[simp, grind =] theorem preprocessAlpha_apply (α : EuclideanSpace ℝ (Fin L)) (l : Fin L) :
    preprocessAlpha α l = Real.logb 10 (α l) := by rfl
/-- Sample-period delay normalization `τ̃ = τ / T_s` (`§6.1.2`). -/
def preprocessTau (T_s : ℝ) (τ : EuclideanSpace ℝ (Fin L)) : EuclideanSpace ℝ (Fin L) :=
  WithLp.toLp 2 fun l : Fin L ↦ τ l / T_s
theorem preprocessTau_def :
    (preprocessTau (L := L)) = fun T_s τ ↦ WithLp.toLp 2 fun l : Fin L ↦ τ l / T_s := by rfl
@[simp, grind =] theorem preprocessTau_apply (T_s : ℝ) (τ : EuclideanSpace ℝ (Fin L))
    (l : Fin L) : preprocessTau T_s τ l = τ l / T_s := by rfl
/-- Concatenated preprocessed channel feature vector `[α̃, τ̃, θ, φ]` (Eqs. 22–23). -/
def preprocessChannelVec (T_s : ℝ) (x : FreqIndepParam L) (φ : EuclideanSpace ℝ (Fin L)) :
    WithLp 2 (Fin 4 → EuclideanSpace ℝ (Fin L)) :=
  WithLp.toLp 2 ![preprocessAlpha (paramAlpha x), preprocessTau T_s (paramTau x), paramTheta x, φ]
theorem preprocessChannelVec_def : (preprocessChannelVec (L := L)) = fun T_s x φ ↦ WithLp.toLp 2
    ![preprocessAlpha (paramAlpha x), preprocessTau T_s (paramTau x), paramTheta x, φ] := by rfl
@[simp, grind =] theorem preprocessChannelVec_apply (T_s : ℝ) (x : FreqIndepParam L)
    (φ : EuclideanSpace ℝ (Fin L)) (i : Fin 4) (l : Fin L) : preprocessChannelVec T_s x φ i l =
      (![preprocessAlpha (paramAlpha x), preprocessTau T_s (paramTau x), paramTheta x, φ] i) l :=
  by rfl
/-- Global max normalization dividing every entry by `maxVal` (`§6.1.2`). -/
def normalizeByGlobalMax (maxVal : ℝ) (v : WithLp 2 (Fin 4 → EuclideanSpace ℝ (Fin L))) :
    WithLp 2 (Fin 4 → EuclideanSpace ℝ (Fin L)) :=
  WithLp.toLp 2 fun i : Fin 4 ↦ WithLp.toLp 2 fun l : Fin L ↦ v i l / maxVal
theorem normalizeByGlobalMax_def : (normalizeByGlobalMax (L := L)) = fun maxVal v ↦
    WithLp.toLp 2 fun i : Fin 4 ↦ WithLp.toLp 2 fun l : Fin L ↦ v i l / maxVal := by rfl
@[simp, grind =] theorem normalizeByGlobalMax_apply (maxVal : ℝ)
    (v : WithLp 2 (Fin 4 → EuclideanSpace ℝ (Fin L))) (i : Fin 4) (l : Fin L) :
    normalizeByGlobalMax maxVal v i l = v i l / maxVal := by rfl
/-- Dividing by a positive global magnitude bound maps all entries into `[-1, 1]`. -/
theorem normalizeByGlobalMax_mem_Icc {maxVal : ℝ} (hmax : 0 < maxVal)
    {v : WithLp 2 (Fin 4 → EuclideanSpace ℝ (Fin L))}
    (hbdd : ∀ i : Fin 4, ∀ l : Fin L, |v i l| ≤ maxVal) :
    ∀ i : Fin 4, ∀ l : Fin L, normalizeByGlobalMax maxVal v i l ∈ Set.Icc (-1) 1 := by
  intro i l; obtain ⟨hlow, hhigh⟩ := abs_le.mp (hbdd i l)
  exact ⟨(le_div_iff₀ hmax).mpr (by linarith), (div_le_one hmax).mpr hhigh⟩
end Preprocessing
section NMSE
variable {K M : ℕ}
/-- Single-realization subcarrier-averaged normalized squared error across `K` subcarriers. -/
def channelSampleNMSE (h hHat : Fin K → EuclideanSpace ℂ (Fin M)) : ℝ :=
  (1 / (K : ℝ)) * ∑ k : Fin K, ‖h k - hHat k‖ ^ 2 / ‖h k‖ ^ 2
@[simp, grind =] theorem channelSampleNMSE_apply (h hHat : Fin K → EuclideanSpace ℂ (Fin M)) :
    channelSampleNMSE h hHat = (K : ℝ)⁻¹ * ∑ k : Fin K, ‖h k - hHat k‖ ^ 2 / ‖h k‖ ^ 2 := by
  simp [channelSampleNMSE, one_div]
/-- Single-realization normalized squared error is always nonnegative. -/
theorem channelSampleNMSE_nonneg (h hHat : Fin K → EuclideanSpace ℂ (Fin M)) :
    0 ≤ channelSampleNMSE h hHat := by
  rw [channelSampleNMSE_apply]; positivity
/-- Single-realization normalized squared error vanishes when `hHat = h`. -/
theorem channelSampleNMSE_self (h : Fin K → EuclideanSpace ℂ (Fin M)) :
    channelSampleNMSE h h = 0 := by
  simp [channelSampleNMSE_apply]
/-- For `0 < K` and nonzero true channels `h k ≠ 0`, `channelSampleNMSE h hHat = 0` iff
`hHat = h`. -/
theorem channelSampleNMSE_eq_zero_iff (hK : 0 < K) {h hHat : Fin K → EuclideanSpace ℂ (Fin M)}
    (hh : ∀ k : Fin K, h k ≠ 0) : channelSampleNMSE h hHat = 0 ↔ hHat = h := by
  refine ⟨fun heq ↦ funext fun k ↦ ?_, fun heq ↦ heq ▸ channelSampleNMSE_self h⟩
  rw [channelSampleNMSE_apply, mul_eq_zero] at heq
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ by positivity).mp
    (heq.resolve_left (inv_ne_zero (Nat.cast_ne_zero.mpr hK.ne'))) k (Finset.mem_univ k)
  have hk := (div_eq_zero_iff.mp hterm).resolve_right
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr (hh k)))
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hk))).symm
/-- Population normalized mean squared error (NMSE) across `K` subcarriers (`§6.3.1`, Eq. 24):
`(1 / K) ∑_{k=1}^K E[‖h_k - hHat_k‖^2 / ‖h_k‖^2]`. -/
def channelNMSE {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (h hHat : Ω → Fin K → EuclideanSpace ℂ (Fin M)) : ℝ :=
  (1 / (K : ℝ)) * ∑ k : Fin K, ∫ ω, ‖h ω k - hHat ω k‖ ^ 2 / ‖h ω k‖ ^ 2 ∂P
theorem channelNMSE_def {Ω : Type*} [MeasurableSpace Ω] :
    (channelNMSE (K := K) (M := M) (Ω := Ω)) = fun P h hHat ↦
      (1 / (K : ℝ)) * ∑ k : Fin K, ∫ ω, ‖h ω k - hHat ω k‖ ^ 2 / ‖h ω k‖ ^ 2 ∂P := by rfl
@[simp, grind =] theorem channelNMSE_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (h hHat : Ω → Fin K → EuclideanSpace ℂ (Fin M)) :
    channelNMSE P h hHat =
      (K : ℝ)⁻¹ * ∑ k : Fin K, ∫ ω, ‖h ω k - hHat ω k‖ ^ 2 / ‖h ω k‖ ^ 2 ∂P := by
  rw [channelNMSE_def]; dsimp only; rw [one_div]
/-- Population normalized MSE is always nonnegative. -/
theorem channelNMSE_nonneg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (h hHat : Ω → Fin K → EuclideanSpace ℂ (Fin M)) : 0 ≤ channelNMSE P h hHat := by
  rw [channelNMSE_apply]
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ MeasureTheory.integral_nonneg fun _ ↦ by positivity)
/-- Population normalized MSE vanishes when the estimator equals the true channel. -/
theorem channelNMSE_self {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (h : Ω → Fin K → EuclideanSpace ℂ (Fin M)) : channelNMSE P h h = 0 := by
  simp [channelNMSE_apply]
/-- By linearity of expectation, `channelNMSE` equals `E[channelSampleNMSE (h ω) (hHat ω)]`. -/
theorem channelNMSE_eq_integral_sample {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {h hHat : Ω → Fin K → EuclideanSpace ℂ (Fin M)}
    (hInt : ∀ k : Fin K, Integrable (fun ω ↦ ‖h ω k - hHat ω k‖ ^ 2 / ‖h ω k‖ ^ 2) P) :
    channelNMSE P h hHat = ∫ ω, channelSampleNMSE (h ω) (hHat ω) ∂P := by
  rw [channelNMSE_apply]
  simp only [channelSampleNMSE_apply, MeasureTheory.integral_const_mul]
  rw [← MeasureTheory.integral_finsetSum Finset.univ fun k _ ↦ hInt k]
/-- For deterministic channels under a probability measure, `channelNMSE` reduces to
`channelSampleNMSE`. -/
theorem channelNMSE_const {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (h hHat : Fin K → EuclideanSpace ℂ (Fin M)) :
    channelNMSE P (fun _ ↦ h) (fun _ ↦ hHat) = channelSampleNMSE h hHat := by
  simp [channelNMSE_apply, channelSampleNMSE_apply]
/-- Under the uniform empirical measure on `N > 0` test samples, `channelNMSE` equals the
empirical dataset average of `channelSampleNMSE`. -/
theorem channelNMSE_empirical {N : ℕ} (hN : 0 < N)
    (h hHat : Fin N → Fin K → EuclideanSpace ℂ (Fin M)) :
    let P : Measure (Fin N) := (N : ℝ≥0)⁻¹ • ∑ i : Fin N, Measure.dirac i
    IsProbabilityMeasure P ∧
      channelNMSE P h hHat = (N : ℝ)⁻¹ * ∑ i : Fin N, channelSampleNMSE (h i) (hHat i) := by
  let P : Measure (Fin N) := (N : ℝ≥0)⁻¹ • ∑ i : Fin N, Measure.dirac i
  have hP : IsProbabilityMeasure P := ⟨by
    simp only [P, smul_apply, FunLike.coe_sum, Finset.sum_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      ENNReal.smul_def, smul_eq_mul]
    rw [← ENNReal.coe_natCast, ← ENNReal.coe_mul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN.ne'), ENNReal.coe_one]⟩
  refine ⟨hP, ?_⟩
  have : IsProbabilityMeasure P := hP
  have hInt : ∀ k : Fin K, Integrable (fun i ↦ ‖h i k - hHat i k‖ ^ 2 / ‖h i k‖ ^ 2) P :=
    fun _ ↦ Integrable.of_finite
  rw [channelNMSE_eq_integral_sample P hInt]
  dsimp only [P]
  rw [integral_smul_nnreal_measure, integral_finsetSum_measure (fun _ _ ↦ Integrable.of_finite)]
  simp only [integral_dirac, NNReal.smul_def, smul_eq_mul, NNReal.coe_inv, NNReal.coe_natCast]
/-- For `0 < K`, integrable normalized errors, and a.e. nonzero true channels `h ω k ≠ 0`,
`channelNMSE P h hHat = 0` if and only if `hHat =ᵐ[P] h`. -/
theorem channelNMSE_eq_zero_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} (hK : 0 < K)
    {h hHat : Ω → Fin K → EuclideanSpace ℂ (Fin M)} (hh : ∀ k : Fin K, ∀ᵐ ω ∂P, h ω k ≠ 0)
    (hInt : ∀ k : Fin K, Integrable (fun ω ↦ ‖h ω k - hHat ω k‖ ^ 2 / ‖h ω k‖ ^ 2) P) :
    channelNMSE P h hHat = 0 ↔ hHat =ᵐ[P] h := by
  refine ⟨fun heq ↦ ?_, fun hae ↦ ?_⟩
  · rw [channelNMSE_apply, mul_eq_zero] at heq
    have hsum := heq.resolve_left (inv_ne_zero (Nat.cast_ne_zero.mpr hK.ne'))
    have hcoord : ∀ k : Fin K, ∀ᵐ ω ∂P, hHat ω k = h ω k := fun k ↦ by
      have hk0 : ∫ ω, ‖h ω k - hHat ω k‖ ^ 2 / ‖h ω k‖ ^ 2 ∂P = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
          MeasureTheory.integral_nonneg fun _ ↦ by positivity).mp hsum k (Finset.mem_univ k)
      have hae_k : (fun ω ↦ ‖h ω k - hHat ω k‖ ^ 2 / ‖h ω k‖ ^ 2) =ᵐ[P] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun _ ↦ by positivity) (hInt k)).mp hk0
      filter_upwards [hae_k, hh k] with ω hω0 hωne
      have hsq : ‖h ω k - hHat ω k‖ ^ 2 = 0 :=
        (div_eq_zero_iff.mp hω0).resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.mpr hωne))
      exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))).symm
    exact (ae_all_iff.mpr hcoord).mono fun ω hω ↦ funext hω
  · rw [channelNMSE_apply, mul_eq_zero]; right
    exact Finset.sum_eq_zero fun k _ ↦ integral_eq_zero_of_ae (hae.mono fun ω hω ↦ by simp [hω])
/-- Joint non-vacuity witness for `channelNMSE` over a non-Dirac probability measure (`§6.3.1`,
Eq. 24) with `K = 2`, `M = 2`, a.e. nonzero true channels, and strictly positive NMSE. -/
theorem exists_nontrivial_channelNMSE_witness :
    ∃ (P : Measure (Fin 2)) (h hHat : Fin 2 → Fin 2 → EuclideanSpace ℂ (Fin 2)),
      IsProbabilityMeasure P ∧ (∀ k ω, h ω k ≠ 0) ∧ hHat ≠ h ∧
      (∀ k, Integrable (fun ω ↦ ‖h ω k - hHat ω k‖ ^ 2 / ‖h ω k‖ ^ 2) P) ∧
      0 < channelNMSE P h hHat := by
  let P : Measure (Fin 2) := ((2 : ℕ) : ℝ≥0)⁻¹ • ∑ i : Fin 2, Measure.dirac i
  let h : Fin 2 → Fin 2 → EuclideanSpace ℂ (Fin 2) := fun ω _ ↦
    WithLp.toLp 2 ![((ω.1 : ℂ) + 1), 0]
  let hHat : Fin 2 → Fin 2 → EuclideanSpace ℂ (Fin 2) := fun _ _ ↦ WithLp.toLp 2 ![0, 0]
  have ⟨hP, hemp⟩ := channelNMSE_empirical (K := 2) (M := 2) (N := 2) (by decide) h hHat
  have hnz : ∀ k ω, h ω k ≠ 0 := fun k ω h0 ↦ by
    have h00 := congrFun (congrArg WithLp.ofLp h0) 0
    fin_cases ω <;> simp [h] at h00
  have : IsProbabilityMeasure P := hP
  refine ⟨P, h, hHat, hP, hnz, fun heq ↦ ?_, fun _ ↦ Integrable.of_finite, ?_⟩
  · have h00 := congrFun (congrArg WithLp.ofLp (congrFun (congrFun heq 0) 0)) 0
    simp [h, hHat] at h00
  · dsimp only [P]
    rw [hemp]
    have hsample : ∀ ω, channelSampleNMSE (h ω) (hHat ω) = 1 := fun ω ↦ by
      rw [channelSampleNMSE_apply]
      have hterm : ∀ k : Fin 2, ‖h ω k - hHat ω k‖ ^ 2 / ‖h ω k‖ ^ 2 = 1 := fun k ↦ by
        have hz : hHat ω k = 0 := by ext i; fin_cases i <;> simp [hHat]
        rw [hz, sub_zero, div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr (hnz k ω)))]
      simp_rw [hterm]
      norm_num
    simp_rw [hsample]
    norm_num
end NMSE

end
end Papers.arxiv_2203_04935
end
