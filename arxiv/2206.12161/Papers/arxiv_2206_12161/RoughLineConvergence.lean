module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Horatio Boedihardjo, Xi Geng, "On the lack
   of Gaussian tail for rough line integrals along fractional Brownian paths", arXiv:2206.12161,
   https://arxiv.org/abs/2206.12161, DOI: https://doi.org/10.1007/s00440-023-01242-4. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Probability.StochasticProcess.FbmSmallBall
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2206_12161.RoughLineIntegral
public import Papers.arxiv_2206_12161.SobolevFunctional

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Distributions.Gaussian.Real
import Papers.arxiv_2206_12161.HolderEmbedding

/-!
# Convergence of Dyadic Rough Line Integral Approximants

Formalizes Section 2 (a.s. and $L^p$ convergence of dyadic Riemann–Stieltjes approximants for all
$p \ge 1$) and the convergence of semi-discretized rough line integrals from Section 3.1
(`\label{lem:CVviaPLA}`) of Boedihardjo–Geng (`arXiv:2206.12161`), unconditionally under standard
Lean axioms, together with shared measurability and fractional Sobolev path-approximation helpers
used by `ConditionalVariance`.

## Main declarations

* `tendsto_ae_dyadicBilinearIntegral`, `tendsto_Lp_dyadicBilinearIntegral`,
  `tendsto_ae_dyadicRoughLineIntegral`, `tendsto_Lp_dyadicRoughLineIntegral`,
  `tendsto_ae_semiDiscreteRoughIntegral`, `tendsto_Lp_semiDiscreteRoughIntegral`:
  a.s. and $L^p$ ($p \ge 1$) convergence of dyadic and semi-discretized rough line integrals.
* `cellAvgCoeff`, `measurable_cellAvgCoeff`, `measurable_dyadicBilinearIntegral`,
  `measurable_norm_dyadicStep_cellAvg`, `uPli`, `uPath`, `norm_sq_uPli`, `norm_sq_uPath`,
  `norm_dyadicStep_sub_uPli_le`, `norm_uPli_sub_uPath_le`, `norm_dyadicStep_cellAvg_uniform_le`,
  `integrable_norm_rpow_dyadicStep_cellAvg`, `pos_of_quarter_lt`: shared measurability and
  Sobolev approximation API.

## Source correspondence (`main.tex`)

* Section 2 (lines 320–331): `tendsto_ae_dyadicBilinearIntegral`,
  `tendsto_Lp_dyadicBilinearIntegral`, `tendsto_ae_dyadicRoughLineIntegral`,
  `tendsto_Lp_dyadicRoughLineIntegral`.
* Section 3.1 (`\label{lem:CVviaPLA}`, line 405): `tendsto_ae_semiDiscreteRoughIntegral`,
  `tendsto_Lp_semiDiscreteRoughIntegral`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2206_12161

open Filter MeasureTheory ProbabilityTheory Set Real
open scoped Topology NNReal ENNReal RealInnerProductSpace

/-! ### Section 1: Measurability, good-path Sobolev elements, and geometric Cauchy engine -/

section Infrastructure

/-- Positivity of the Hurst parameter `H` from `1 / 4 < H`. -/
lemma pos_of_quarter_lt {H : ℝ} (hH0 : 1 / 4 < H) : 0 < H := by linarith

private noncomputable def evalVec (m : ℕ) (x : ℝ≥0 → ℝ) : Fin (2 ^ m + 1) → ℝ :=
  fun k ↦ x ⟨(k.1 : ℝ) / (2 : ℝ) ^ m, by positivity⟩

private noncomputable def pliVec (m : ℕ) (v : Fin (2 ^ m + 1) → ℝ) (t : ℝ) : ℝ :=
  if t ≤ 0 then v ⟨0, Nat.succ_pos _⟩
  else if 1 ≤ t then v ⟨2 ^ m, Nat.lt_succ_self _⟩
  else
    let k : ℕ := ⌊t * (2 : ℝ) ^ m⌋₊
    let h : ℝ := (2 : ℝ) ^ (-(m : ℝ))
    let t0 : ℝ := (k : ℝ) * h
    if hk : k < 2 ^ m then
      v ⟨k, Nat.lt_succ_of_lt hk⟩ +
        (t - t0) / h * (v ⟨k + 1, Nat.succ_lt_succ hk⟩ - v ⟨k, Nat.lt_succ_of_lt hk⟩)
    else 0

/-- Dyadic cell averages of `φ ∘ x^(m)` on level-`n` dyadic intervals `[j / 2^n, (j + 1) / 2^n]`.
-/
noncomputable def cellAvgCoeff (φ : ℝ → ℝ) (m n : ℕ) (x : ℝ≥0 → ℝ) :
    Fin (2 ^ n) → ℝ :=
  FbmSobolevSpace.dyadicCellAvg (fun t ↦ φ (dyadicPLI m (fun s ↦ x s.toNNReal) t)) n

/-- Definitional unfolding of `cellAvgCoeff`. -/
theorem cellAvgCoeff_def (φ : ℝ → ℝ) (m n : ℕ) (x : ℝ≥0 → ℝ) :
    cellAvgCoeff φ m n x =
      FbmSobolevSpace.dyadicCellAvg (fun t ↦ φ (dyadicPLI m (fun s ↦ x s.toNNReal) t)) n := by
  rfl

private lemma dyadicPLI_eq_pliVec_on (m : ℕ) (x : ℝ≥0 → ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dyadicPLI m (fun s ↦ x s.toNNReal) t = pliVec m (evalVec m x) t := by
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hh_pos : (0 : ℝ) < (2 : ℝ) ^ (-(m : ℝ)) := Real.rpow_pos_of_pos two_pos _
  have hh_inv : (2 : ℝ) ^ (-(m : ℝ)) * (2 : ℝ) ^ m = 1 := by
    rw [Real.rpow_neg two_pos.le, Real.rpow_natCast, inv_mul_cancel₀ h2m_pos.ne']
  rcases ht.1.eq_or_lt with rfl | ht0
  · rw [dyadicPLI_zero]
    unfold pliVec evalVec
    simp only [le_refl, ↓reduceIte, Nat.cast_zero, zero_div]
    exact congrArg x (NNReal.eq (by rw [Real.toNNReal_zero]; rfl))
  · rcases ht.2.eq_or_lt with rfl | ht1
    · rw [dyadicPLI_one]
      unfold pliVec evalVec
      simp only [show ¬(1 : ℝ) ≤ 0 by norm_num, le_refl, ↓reduceIte, Nat.cast_pow,
        Nat.cast_ofNat, div_self h2m_pos.ne']
      exact congrArg x (NNReal.eq (by rw [Real.toNNReal_one]; rfl))
    · set k : ℕ := ⌊t * (2 : ℝ) ^ m⌋₊
      have hk_lt : k < 2 ^ m :=
        (Nat.floor_lt (mul_nonneg ht0.le h2m_pos.le)).mpr
          (by exact_mod_cast mul_lt_of_lt_one_left h2m_pos ht1)
      have ht_lo : (k : ℝ) * (2 : ℝ) ^ (-(m : ℝ)) ≤ t := by
        have hfl : (k : ℝ) ≤ t * (2 : ℝ) ^ m := Nat.floor_le (mul_nonneg ht0.le h2m_pos.le)
        calc (k : ℝ) * (2 : ℝ) ^ (-(m : ℝ))
            ≤ (t * (2 : ℝ) ^ m) * (2 : ℝ) ^ (-(m : ℝ)) :=
              mul_le_mul_of_nonneg_right hfl hh_pos.le
          _ = t * ((2 : ℝ) ^ (-(m : ℝ)) * (2 : ℝ) ^ m) := by ring
          _ = t := by rw [hh_inv, mul_one]
      have ht_hi : t ≤ ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(m : ℝ)) := by
        have hfl : t * (2 : ℝ) ^ m ≤ ((k + 1 : ℕ) : ℝ) := by
          push_cast
          exact (Nat.lt_floor_add_one (t * (2 : ℝ) ^ m)).le
        calc t = t * ((2 : ℝ) ^ (-(m : ℝ)) * (2 : ℝ) ^ m) := by rw [hh_inv, mul_one]
          _ = (t * (2 : ℝ) ^ m) * (2 : ℝ) ^ (-(m : ℝ)) := by ring
          _ ≤ ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(m : ℝ)) :=
              mul_le_mul_of_nonneg_right hfl hh_pos.le
      rw [dyadicPLI_eq_linear_on hk_lt (fun s ↦ x s.toNNReal) ht_lo ht_hi]
      unfold pliVec evalVec
      have hnot0 : ¬t ≤ 0 := not_le.mpr ht0
      have hnot1 : ¬1 ≤ t := not_le.mpr ht1
      have hpt (j : ℕ) :
          ((j : ℝ) * (2 : ℝ) ^ (-(m : ℝ))).toNNReal =
            (⟨(j : ℝ) / (2 : ℝ) ^ m, by positivity⟩ : ℝ≥0) := by
        apply NNReal.eq
        change (((j : ℝ) * (2 : ℝ) ^ (-(m : ℝ))).toNNReal : ℝ) = (j : ℝ) / (2 : ℝ) ^ m
        rw [Real.coe_toNNReal _ (by positivity), Real.rpow_neg two_pos.le, Real.rpow_natCast,
          div_eq_mul_inv]
      simp only [hnot0, hnot1, ↓reduceIte, hpt]
      split_ifs with h
      · rfl
      · exact absurd hk_lt h

private lemma continuous_pliVec_eval (m : ℕ) (t : ℝ) :
    Continuous (fun v : Fin (2 ^ m + 1) → ℝ ↦ pliVec m v t) := by
  unfold pliVec
  split_ifs with ht0 ht1
  · fun_prop
  · fun_prop
  · dsimp only
    split_ifs
    · fun_prop
    · fun_prop

private lemma continuousOn_pliVec_Icc (m : ℕ) (v : Fin (2 ^ m + 1) → ℝ) :
    ContinuousOn (pliVec m v) (Icc (0 : ℝ) 1) := by
  classical
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  let x : ℝ≥0 → ℝ := fun s ↦
    if h : ∃ k : Fin (2 ^ m + 1), (k.1 : ℝ) / (2 : ℝ) ^ m = (s : ℝ) then v h.choose else 0
  have heval : evalVec m x = v := by
    ext k
    dsimp only [evalVec, x]
    split_ifs with h
    · have hnat : (h.choose.1 : ℝ) = (k.1 : ℝ) := (div_left_inj₀ h2m_pos.ne').mp h.choose_spec
      exact congrArg v (Fin.ext (Nat.cast_injective hnat))
    · exact (h ⟨k, rfl⟩).elim
  refine (continuousOn_dyadicPLI_Icc m (fun s ↦ x s.toNNReal)).congr fun t ht ↦ ?_
  rw [← heval, dyadicPLI_eq_pliVec_on m x ht]

/-- Measurability of the dyadic cell-average coefficient map `cellAvgCoeff φ m n` for continuous
bounded `φ`. -/
lemma measurable_cellAvgCoeff {φ : ℝ → ℝ} (hφ : Continuous φ) {M₀ : ℝ}
    (hM₀ : ∀ y, |φ y| ≤ M₀) (m n : ℕ) : Measurable (cellAvgCoeff φ m n) := by
  have heval_m : Measurable (evalVec m) := Measurable.of_eval fun _ ↦ measurable_pi_apply _
  refine Measurable.of_eval fun j ↦ ?_
  let F : (Fin (2 ^ m + 1) → ℝ) → ℝ := fun v ↦
    FbmSobolevSpace.dyadicCellAvg (fun t ↦ φ (pliVec m v t)) n j
  have hsub : Ioc ((j.1 : ℝ) / (2 : ℝ) ^ n) (((j.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n) ⊆ Icc (0 : ℝ) 1 :=
    fun t ht ↦ ⟨le_trans (by positivity) ht.1.le,
      ht.2.trans ((div_le_one (by positivity)).mpr (by exact_mod_cast j.isLt))⟩
  have hcomp : (fun x ↦ cellAvgCoeff φ m n x j) = F ∘ evalVec m := by
    funext x
    simp only [Function.comp_apply, cellAvgCoeff, F, FbmSobolevSpace.dyadicCellAvg_def]
    congr 1
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    rw [dyadicPLI_eq_pliVec_on m x (hsub ht)]
  rw [hcomp]
  refine (Continuous.measurable ?_).comp heval_m
  rw [continuous_iff_seqContinuous]
  intro u v huv
  simp only [F, FbmSobolevSpace.dyadicCellAvg_def]
  refine Tendsto.const_mul ((2 : ℝ) ^ n) ?_
  have hmeas : ∀ r : ℕ, AEStronglyMeasurable (fun t ↦ φ (pliVec m (u r) t))
      (volume.restrict (Ioc ((j.1 : ℝ) / (2 : ℝ) ^ n) (((j.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n))) :=
    fun r ↦
      (hφ.comp_continuousOn ((continuousOn_pliVec_Icc m (u r)).mono hsub)).aestronglyMeasurable
        measurableSet_Ioc
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ M₀) hmeas
    (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
    (fun r ↦ .of_forall fun t ↦ by simpa [Real.norm_eq_abs] using hM₀ _)
    (.of_forall fun t ↦ (hφ.tendsto _).comp ((continuous_pliVec_eval m t).tendsto v |>.comp huv))

/-- Measurability of the bilinear dyadic Riemann–Stieltjes approximant
`dyadicBilinearIntegral φ X Y m n`. -/
lemma measurable_dyadicBilinearIntegral {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {X Y : ℝ≥0 → Ω → ℝ} (hXm : ∀ t : ℝ≥0, Measurable (X t)) (hYm : ∀ t : ℝ≥0, Measurable (Y t))
    {φ : ℝ → ℝ} (hφ : Continuous φ) {M₀ : ℝ} (hM₀ : ∀ y, |φ y| ≤ M₀) (m n : ℕ) :
    Measurable (dyadicBilinearIntegral φ X Y m n) := by
  have hΦX : Measurable (fun ω (t : ℝ≥0) ↦ X t ω) := Measurable.of_eval hXm
  have hc : Measurable (cellAvgCoeff φ m n) := measurable_cellAvgCoeff hφ hM₀ m n
  have heq : dyadicBilinearIntegral φ X Y m n = fun ω ↦
      ∑ j : Fin (2 ^ n), cellAvgCoeff φ m n (fun t ↦ X t ω) j *
        (Y ⟨((j.1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ n, by positivity⟩ ω -
          Y ⟨(j.1 : ℝ) / (2 : ℝ) ^ n, by positivity⟩ ω) := by
    funext ω; exact dyadicBilinearIntegral_def φ X Y m n ω
  rw [heq]
  exact Finset.measurable_sum _ fun j _ ↦
    ((measurable_pi_apply j).comp (hc.comp hΦX)).mul ((hYm _).sub (hYm _))

/-- Measurability with respect to `σ(X)` of the fractional Sobolev norm of the dyadic step
element constructed from `cellAvgCoeff φ m n`. -/
lemma measurable_norm_dyadicStep_cellAvg {Ω : Type*} {H M₀ : ℝ} (hH0 : 0 < H)
    (hH1 : H < 1 / 2) {X : ℝ≥0 → Ω → ℝ} {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hM₀ : ∀ y, |φ y| ≤ M₀) (m n : ℕ) :
    Measurable[MeasurableSpace.comap (fun ω (t : ℝ≥0) ↦ X t ω) inferInstance]
      (fun ω ↦ ‖FbmSobolevSpace.dyadicStep hH0 hH1 n
        (cellAvgCoeff φ m n (fun t ↦ X t ω))‖) := by
  have hcont : Continuous (fun c : Fin (2 ^ n) → ℝ ↦
      ‖FbmSobolevSpace.dyadicStep hH0 hH1 n c‖) := by
    have hstep : Continuous (fun c : Fin (2 ^ n) → ℝ ↦
        FbmSobolevSpace.dyadicStep hH0 hH1 n c) := by
      simp only [FbmSobolevSpace.dyadicStep_def]
      fun_prop
    exact hstep.norm
  exact (hcont.measurable.comp (measurable_cellAvgCoeff hφ hM₀ m n)).comp
    (comap_measurable (fun ω (t : ℝ≥0) ↦ X t ω))

/-- Auxiliary lower Hölder exponent `(3 / 4 - H) / 2` lying strictly between `1 / 2 - H` and
`auxGamma H` when `H ∈ (1 / 4, 1 / 2)`. -/
noncomputable def auxBeta (H : ℝ) : ℝ := (3 / 4 - H) / 2

/-- Definitional unfolding of `auxBeta`. -/
theorem auxBeta_def (H : ℝ) : auxBeta H = (3 / 4 - H) / 2 := by rfl

/-- Auxiliary Hölder exponent `(1 / 4 + H) / 2` lying strictly between `auxBeta H` and `H`
when `H ∈ (1 / 4, 1 / 2)`. -/
noncomputable def auxGamma (H : ℝ) : ℝ := (1 / 4 + H) / 2

/-- Definitional unfolding of `auxGamma`. -/
theorem auxGamma_def (H : ℝ) : auxGamma H = (1 / 4 + H) / 2 := by rfl

/-- Nonnegative real version of `auxGamma H` for `1 / 4 < H`. -/
noncomputable def auxGammaNN {H : ℝ} (hH0 : 1 / 4 < H) : ℝ≥0 :=
  ⟨auxGamma H, by unfold auxGamma; linarith⟩

/-- Coercion of `auxGammaNN hH0` to `ℝ` equals `auxGamma H`. -/
theorem auxGammaNN_def {H : ℝ} (hH0 : 1 / 4 < H) : (auxGammaNN hH0 : ℝ) = auxGamma H := by rfl

/-- Order relations among `0`, `1 / 2 - H`, `auxBeta H`, `auxGamma H`, and `H` for
`H ∈ (1 / 4, 1 / 2)`. -/
lemma auxExponents {H : ℝ} (hH0 : 1 / 4 < H) (hH1 : H < 1 / 2) :
    0 < auxBeta H ∧ 1 / 2 - H < auxBeta H ∧ auxBeta H < auxGamma H ∧
      auxGamma H < H ∧ 1 / 2 - H < auxGamma H ∧ 0 < auxGamma H := by
  unfold auxBeta auxGamma
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Almost every sample path of a fractional Brownian motion with Hurst parameter
`H ∈ (1 / 4, 1 / 2)` is continuous, has finite `auxGamma H`-Hölder seminorm on `[0, 1]`, and its
seminorm agrees with `(fbmHolderNorm01 (auxGammaNN hH0) X ω).toReal`. -/
lemma ae_goodPath {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {H : ℝ} (hH0 : 1 / 4 < H) (hH1 : H < 1 / 2)
    {X : ℝ≥0 → Ω → ℝ} (hX : IsFractionalBrownianMotion H X P) :
    ∀ᵐ ω ∂P,
      Continuous (fun t : ℝ ↦ X t.toNNReal ω) ∧
      HasFiniteHolder01 (auxGamma H) (fun t : ℝ ↦ X t.toNNReal ω) ∧
      holderSeminorm01 (auxGamma H) (fun t : ℝ ↦ X t.toNNReal ω) =
        (fbmHolderNorm01 (auxGammaNN hH0) X ω).toReal := by
  have hexp := auxExponents hH0 hH1
  have hγ0 : 0 < (auxGammaNN hH0 : ℝ) := hexp.2.2.2.2.2
  have hγH : (auxGammaNN hH0 : ℝ) < H := hexp.2.2.2.1
  filter_upwards [hX.ae_continuous, hX.ae_fbmHolderNorm01_lt_top hγ0 hγH] with ω hcont hlt
  have hx : HasFiniteHolder01 (auxGamma H) (fun t : ℝ ↦ X t.toNNReal ω) :=
    (hasFiniteHolder01_iff_eHolderNorm_lt_top (auxGammaNN hH0) (fun t : ℝ ↦ X t.toNNReal ω)).mpr
      (by rwa [← fbmHolderNorm01_def])
  refine ⟨hcont.comp continuous_real_toNNReal, hx, ?_⟩
  rw [fbmHolderNorm01_def]
  exact holderSeminorm01_eq_eHolderNorm_toReal (γ := auxGammaNN hH0) hx

private lemma abs_add_rpow_le {p : ℝ} (hp : 0 < p) (a b : ℝ) :
    |a + b| ^ p ≤ (2 : ℝ) ^ p * (|a| ^ p + |b| ^ p) := by
  have h1 : |a + b| ≤ 2 * max |a| |b| := by
    calc |a + b| ≤ |a| + |b| := abs_add_le a b
      _ ≤ max |a| |b| + max |a| |b| := add_le_add (le_max_left _ _) (le_max_right _ _)
      _ = 2 * max |a| |b| := by ring
  have hmax : (max |a| |b|) ^ p ≤ |a| ^ p + |b| ^ p := by
    rcases le_total |a| |b| with h | h
    · rw [max_eq_right h]; linarith [Real.rpow_nonneg (abs_nonneg a) p]
    · rw [max_eq_left h]; linarith [Real.rpow_nonneg (abs_nonneg b) p]
  calc |a + b| ^ p ≤ (2 * max |a| |b|) ^ p := Real.rpow_le_rpow (abs_nonneg _) h1 hp.le
    _ = (2 : ℝ) ^ p * (max |a| |b|) ^ p :=
        Real.mul_rpow zero_le_two (le_max_of_le_left (abs_nonneg a))
    _ ≤ (2 : ℝ) ^ p * (|a| ^ p + |b| ^ p) := by gcongr

private lemma add_rpow_le {p : ℝ} (hp : 0 < p) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ p ≤ (2 : ℝ) ^ p * (a ^ p + b ^ p) := by
  simpa [abs_of_nonneg ha, abs_of_nonneg hb, abs_of_nonneg (add_nonneg ha hb)] using
    abs_add_rpow_le hp a b

private lemma holder_mono_exp {β γ : ℝ} (hβ0 : 0 < β) (hβγ : β ≤ γ) {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    |t - s| ^ γ ≤ |t - s| ^ β := by
  rcases eq_or_ne s t with rfl | hne
  · simp [Real.zero_rpow (by linarith : γ ≠ 0), Real.zero_rpow hβ0.ne']
  · have h1 : |t - s| ≤ 1 := by
      rw [abs_sub_le_iff]; constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
    exact Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr (sub_ne_zero.mpr hne.symm)) h1 hβγ

/-- Measurability, uniform bound, and `auxGamma H`-Hölder bound for `φ ∘ dyadicPLI m x` on `[0, 1]`.
-/
lemma ofHolder_pli_specs {H M₀ M₁ : ℝ} (hH0 : 1 / 4 < H) (hH1 : H < 1 / 2)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hM₀ : ∀ y, |φ y| ≤ M₀) (hM₁ : ∀ y, |deriv φ y| ≤ M₁)
    (m : ℕ) {x : ℝ → ℝ} (hx : HasFiniteHolder01 (auxGamma H) x) :
    AEStronglyMeasurable (φ ∘ dyadicPLI m x) (volume.restrict (Icc (0 : ℝ) 1)) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, |(φ ∘ dyadicPLI m x) t| ≤ M₀) ∧
    (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      |(φ ∘ dyadicPLI m x) t - (φ ∘ dyadicPLI m x) s| ≤
        (3 * M₁ * holderSeminorm01 (auxGamma H) x) * |t - s| ^ auxGamma H) := by
  have hγ0 : 0 < auxGamma H := (auxExponents hH0 hH1).2.2.2.2.2
  have hM₁_nn : 0 ≤ M₁ := (abs_nonneg _).trans (hM₁ 0)
  refine ⟨(hφ.continuous.comp_continuousOn (continuousOn_dyadicPLI_Icc m x)).aestronglyMeasurable
      measurableSet_Icc, fun t _ ↦ hM₀ _, fun s hs t ht ↦ ?_⟩
  calc |(φ ∘ dyadicPLI m x) t - (φ ∘ dyadicPLI m x) s|
      ≤ M₁ * |dyadicPLI m x t - dyadicPLI m x s| := contDiff_two_lip hφ hM₁ _ _
    _ ≤ M₁ * (3 * holderSeminorm01 (auxGamma H) x * |t - s| ^ auxGamma H) :=
        mul_le_mul_of_nonneg_left (abs_sub_dyadicPLI_le hγ0 m hx hs ht) hM₁_nn
    _ = 3 * M₁ * holderSeminorm01 (auxGamma H) x * |t - s| ^ auxGamma H := by ring

/-- Measurability, uniform bound, and `auxGamma H`-Hölder bound for `φ ∘ x` on `[0, 1]`. -/
lemma ofHolder_path_specs {H M₀ M₁ : ℝ} {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hM₀ : ∀ y, |φ y| ≤ M₀) (hM₁ : ∀ y, |deriv φ y| ≤ M₁)
    {x : ℝ → ℝ} (hxc : Continuous x) (hx : HasFiniteHolder01 (auxGamma H) x) :
    AEStronglyMeasurable (φ ∘ x) (volume.restrict (Icc (0 : ℝ) 1)) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, |(φ ∘ x) t| ≤ M₀) ∧
    (∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      |(φ ∘ x) t - (φ ∘ x) s| ≤
        (M₁ * holderSeminorm01 (auxGamma H) x) * |t - s| ^ auxGamma H) := by
  have hM₁_nn : 0 ≤ M₁ := (abs_nonneg _).trans (hM₁ 0)
  refine ⟨(hφ.continuous.comp hxc).aestronglyMeasurable, fun t _ ↦ hM₀ _, fun s hs t ht ↦ ?_⟩
  calc |(φ ∘ x) t - (φ ∘ x) s|
      ≤ M₁ * |x t - x s| := contDiff_two_lip hφ hM₁ _ _
    _ ≤ M₁ * (holderSeminorm01 (auxGamma H) x * |t - s| ^ auxGamma H) :=
        mul_le_mul_of_nonneg_left (hx.abs_sub_le hs ht) hM₁_nn
    _ = M₁ * holderSeminorm01 (auxGamma H) x * |t - s| ^ auxGamma H := by ring

/-- Element of `FbmSobolevSpace H` representing `1_{[0,1]} · (φ ∘ dyadicPLI m x)`. -/
noncomputable def uPli {H M₀ M₁ : ℝ} (hH0 : 1 / 4 < H) (hH1 : H < 1 / 2)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hM₀ : ∀ y, |φ y| ≤ M₀) (hM₁ : ∀ y, |deriv φ y| ≤ M₁)
    (m : ℕ) {x : ℝ → ℝ} (hx : HasFiniteHolder01 (auxGamma H) x) :
    FbmSobolevSpace H (pos_of_quarter_lt hH0) hH1 :=
  let hsp := ofHolder_pli_specs hH0 hH1 hφ hM₀ hM₁ m hx
  FbmSobolevSpace.ofHolder (pos_of_quarter_lt hH0) hH1 (auxExponents hH0 hH1).2.2.2.2.1
    ((abs_nonneg _).trans (hM₀ 0))
    (mul_nonneg (mul_nonneg (by positivity) ((abs_nonneg _).trans (hM₁ 0)))
      (holderSeminorm01_nonneg _ x))
    hsp.1 hsp.2.1 hsp.2.2

/-- Definitional unfolding of `uPli`. -/
theorem uPli_def {H M₀ M₁ : ℝ} (hH0 : 1 / 4 < H) (hH1 : H < 1 / 2)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hM₀ : ∀ y, |φ y| ≤ M₀) (hM₁ : ∀ y, |deriv φ y| ≤ M₁)
    (m : ℕ) {x : ℝ → ℝ} (hx : HasFiniteHolder01 (auxGamma H) x) :
    uPli hH0 hH1 hφ hM₀ hM₁ m hx =
      FbmSobolevSpace.ofHolder (pos_of_quarter_lt hH0) hH1 (auxExponents hH0 hH1).2.2.2.2.1
        ((abs_nonneg _).trans (hM₀ 0))
        (mul_nonneg (mul_nonneg (by positivity) ((abs_nonneg _).trans (hM₁ 0)))
          (holderSeminorm01_nonneg _ x))
        (ofHolder_pli_specs hH0 hH1 hφ hM₀ hM₁ m hx).1
        (ofHolder_pli_specs hH0 hH1 hφ hM₀ hM₁ m hx).2.1
        (ofHolder_pli_specs hH0 hH1 hφ hM₀ hM₁ m hx).2.2 := by
  rfl

/-- Element of `FbmSobolevSpace H` representing `1_{[0,1]} · (φ ∘ x)`. -/
noncomputable def uPath {H M₀ M₁ : ℝ} (hH0 : 1 / 4 < H) (hH1 : H < 1 / 2)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hM₀ : ∀ y, |φ y| ≤ M₀) (hM₁ : ∀ y, |deriv φ y| ≤ M₁)
    {x : ℝ → ℝ} (hxc : Continuous x) (hx : HasFiniteHolder01 (auxGamma H) x) :
    FbmSobolevSpace H (pos_of_quarter_lt hH0) hH1 :=
  let hsp := ofHolder_path_specs hφ hM₀ hM₁ hxc hx
  FbmSobolevSpace.ofHolder (pos_of_quarter_lt hH0) hH1 (auxExponents hH0 hH1).2.2.2.2.1
    ((abs_nonneg _).trans (hM₀ 0))
    (mul_nonneg ((abs_nonneg _).trans (hM₁ 0)) (holderSeminorm01_nonneg _ x))
    hsp.1 hsp.2.1 hsp.2.2

/-- Definitional unfolding of `uPath`. -/
theorem uPath_def {H M₀ M₁ : ℝ} (hH0 : 1 / 4 < H) (hH1 : H < 1 / 2)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hM₀ : ∀ y, |φ y| ≤ M₀) (hM₁ : ∀ y, |deriv φ y| ≤ M₁)
    {x : ℝ → ℝ} (hxc : Continuous x) (hx : HasFiniteHolder01 (auxGamma H) x) :
    uPath hH0 hH1 hφ hM₀ hM₁ hxc hx =
      FbmSobolevSpace.ofHolder (pos_of_quarter_lt hH0) hH1 (auxExponents hH0 hH1).2.2.2.2.1
        ((abs_nonneg _).trans (hM₀ 0))
        (mul_nonneg ((abs_nonneg _).trans (hM₁ 0)) (holderSeminorm01_nonneg _ x))
        (ofHolder_path_specs hφ hM₀ hM₁ hxc hx).1
        (ofHolder_path_specs hφ hM₀ hM₁ hxc hx).2.1
        (ofHolder_path_specs hφ hM₀ hM₁ hxc hx).2.2 := by
  rfl

/-- Squared fractional Sobolev norm of `uPli` equals `sobolevVarFunctional H φ (dyadicPLI m x)`. -/
lemma norm_sq_uPli {H M₀ M₁ : ℝ} (hH0 : 1 / 4 < H) (hH1 : H < 1 / 2)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hM₀ : ∀ y, |φ y| ≤ M₀) (hM₁ : ∀ y, |deriv φ y| ≤ M₁)
    (m : ℕ) {x : ℝ → ℝ} (hx : HasFiniteHolder01 (auxGamma H) x) :
    ‖uPli hH0 hH1 hφ hM₀ hM₁ m hx‖ ^ 2 = sobolevVarFunctional H φ (dyadicPLI m x) :=
  norm_sq_ofHolder_eq_sobolevVarFunctional _ _ _ _ _ _ _ _

/-- Squared fractional Sobolev norm of `uPath` equals `sobolevVarFunctional H φ x`. -/
lemma norm_sq_uPath {H M₀ M₁ : ℝ} (hH0 : 1 / 4 < H) (hH1 : H < 1 / 2)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hM₀ : ∀ y, |φ y| ≤ M₀) (hM₁ : ∀ y, |deriv φ y| ≤ M₁)
    {x : ℝ → ℝ} (hxc : Continuous x) (hx : HasFiniteHolder01 (auxGamma H) x) :
    ‖uPath hH0 hH1 hφ hM₀ hM₁ hxc hx‖ ^ 2 = sobolevVarFunctional H φ x :=
  norm_sq_ofHolder_eq_sobolevVarFunctional _ _ _ _ _ _ _ _

/-- Fractional Sobolev approximation rate of `dyadicStep n (cellAvgCoeff φ m n x)` to `uPli`. -/
lemma norm_dyadicStep_sub_uPli_le {H M₀ M₁ : ℝ} (hH0 : 1 / 4 < H) (hH1 : H < 1 / 2)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hM₀ : ∀ y, |φ y| ≤ M₀) (hM₁ : ∀ y, |deriv φ y| ≤ M₁)
    (m n : ℕ) (x : ℝ≥0 → ℝ) (hx : HasFiniteHolder01 (auxGamma H) (fun t ↦ x t.toNNReal)) :
    ‖FbmSobolevSpace.dyadicStep (pos_of_quarter_lt hH0) hH1 n (cellAvgCoeff φ m n x) -
        uPli hH0 hH1 hφ hM₀ hM₁ m hx‖ ≤
      (3 * M₁ * Real.sqrt (3 * FbmSobolevSpace.dyadicApproxConst H (auxGamma H))) *
        holderSeminorm01 (auxGamma H) (fun t ↦ x t.toNNReal) *
        (2 : ℝ) ^ (-(n : ℝ) * (auxGamma H + H - 1 / 2)) :=
  norm_dyadicStep_cellAvg_sub_ofHolder_pli_le (pos_of_quarter_lt hH0) hH1
    (auxExponents hH0 hH1).2.2.2.2.1 hM₀ hM₁ m n _ _ _

/-- Fractional Sobolev approximation rate of `uPli` to `uPath` as `m → ∞`. -/
lemma norm_uPli_sub_uPath_le {H M₀ M₁ M₂ : ℝ} (hH0 : 1 / 4 < H) (hH1 : H < 1 / 2)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hM₀ : ∀ y, |φ y| ≤ M₀) (hM₁ : ∀ y, |deriv φ y| ≤ M₁)
    (hM₂ : ∀ y, |deriv (deriv φ) y| ≤ M₂) (m : ℕ) {x : ℝ → ℝ} (hxc : Continuous x)
    (hx : HasFiniteHolder01 (auxGamma H) x) :
    ‖uPli hH0 hH1 hφ hM₀ hM₁ m hx - uPath hH0 hH1 hφ hM₀ hM₁ hxc hx‖ ≤
      Real.sqrt (1 + H * (1 - 2 * H) /
          ((2 * auxBeta H + 2 * H - 1) * (2 * auxBeta H + 2 * H))) *
        (4 * M₁ + 20 * M₂) * (1 + holderSeminorm01 (auxGamma H) x ^ 2) *
        (2 : ℝ) ^ (-(m : ℝ) * (auxGamma H - auxBeta H)) := by
  have hexp := auxExponents hH0 hH1
  have hsp1 := ofHolder_pli_specs hH0 hH1 hφ hM₀ hM₁ m hx
  have hsp2 := ofHolder_path_specs hφ hM₀ hM₁ hxc hx
  have hM₀_nn : 0 ≤ M₀ := (abs_nonneg _).trans (hM₀ 0)
  have hM₁_nn : 0 ≤ M₁ := (abs_nonneg _).trans (hM₁ 0)
  have hL₁_nn : 0 ≤ 3 * M₁ * holderSeminorm01 (auxGamma H) x :=
    mul_nonneg (mul_nonneg (by positivity) hM₁_nn) (holderSeminorm01_nonneg _ x)
  have hL₂_nn : 0 ≤ M₁ * holderSeminorm01 (auxGamma H) x :=
    mul_nonneg hM₁_nn (holderSeminorm01_nonneg _ x)
  have hh₁ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      |(φ ∘ dyadicPLI m x) t - (φ ∘ dyadicPLI m x) s| ≤
        (3 * M₁ * holderSeminorm01 (auxGamma H) x) * |t - s| ^ auxBeta H :=
    fun s hs t ht ↦ (hsp1.2.2 s hs t ht).trans
      (mul_le_mul_of_nonneg_left (holder_mono_exp hexp.1 hexp.2.2.1.le hs ht) hL₁_nn)
  have hh₂ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      |(φ ∘ x) t - (φ ∘ x) s| ≤
        (M₁ * holderSeminorm01 (auxGamma H) x) * |t - s| ^ auxBeta H :=
    fun s hs t ht ↦ (hsp2.2.2 s hs t ht).trans
      (mul_le_mul_of_nonneg_left (holder_mono_exp hexp.1 hexp.2.2.1.le hs ht) hL₂_nn)
  have hu1 : uPli hH0 hH1 hφ hM₀ hM₁ m hx =
      FbmSobolevSpace.ofHolder (pos_of_quarter_lt hH0) hH1 hexp.2.1 hM₀_nn hL₁_nn
        hsp1.1 hsp1.2.1 hh₁ :=
    FbmSobolevSpace.ext_toLp (Lp.ext ((FbmSobolevSpace.ofHolder_toLp_ae ..).trans
      (FbmSobolevSpace.ofHolder_toLp_ae ..).symm))
  have hu2 : uPath hH0 hH1 hφ hM₀ hM₁ hxc hx =
      FbmSobolevSpace.ofHolder (pos_of_quarter_lt hH0) hH1 hexp.2.1 hM₀_nn hL₂_nn
        hsp2.1 hsp2.2.1 hh₂ :=
    FbmSobolevSpace.ext_toLp (Lp.ext ((FbmSobolevSpace.ofHolder_toLp_ae ..).trans
      (FbmSobolevSpace.ofHolder_toLp_ae ..).symm))
  rw [hu1, hu2]
  exact norm_ofHolder_pli_sub_ofHolder_le (pos_of_quarter_lt hH0) hH1 hexp.2.1 hexp.2.2.1 hφ hM₀
    hM₁ hM₂ m hx hL₁_nn hL₂_nn hsp1.1 hsp2.1 hsp1.2.1 hsp2.2.1 hh₁ hh₂

/-- Uniform linear-in-Hölder-seminorm bound on the fractional Sobolev norm of
`dyadicStep n (cellAvgCoeff φ m n x)` across all `m, n : ℕ`. -/
lemma norm_dyadicStep_cellAvg_uniform_le {H M₀ M₁ : ℝ} (hH0 : 1 / 4 < H)
    (hH1 : H < 1 / 2) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hM₀ : ∀ y, |φ y| ≤ M₀)
    (hM₁ : ∀ y, |deriv φ y| ≤ M₁) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m n : ℕ) (x : ℝ≥0 → ℝ),
      HasFiniteHolder01 (auxGamma H) (fun t ↦ x t.toNNReal) →
        ‖FbmSobolevSpace.dyadicStep (pos_of_quarter_lt hH0) hH1 n (cellAvgCoeff φ m n x)‖ ≤
          C * (1 + holderSeminorm01 (auxGamma H) (fun t ↦ x t.toNNReal)) := by
  have hexp := auxExponents hH0 hH1
  have hM₀_nn : 0 ≤ M₀ := (abs_nonneg _).trans (hM₀ 0)
  have hM₁_nn : 0 ≤ M₁ := (abs_nonneg _).trans (hM₁ 0)
  set cH : ℝ := H * (1 - 2 * H) /
    ((2 * auxGamma H + 2 * H - 1) * (2 * auxGamma H + 2 * H))
  have hcH_nn : 0 ≤ cH := by
    have : 0 < 1 - 2 * H := by linarith
    have : 0 < 2 * auxGamma H + 2 * H - 1 := by linarith [hexp.2.2.2.2.1]
    have : 0 < 2 * auxGamma H + 2 * H := by linarith [hexp.2.2.2.2.1]
    positivity
  set C₁ : ℝ := 3 * M₁ * Real.sqrt (3 * FbmSobolevSpace.dyadicApproxConst H (auxGamma H))
  set C₀ : ℝ := max M₀ (Real.sqrt cH * (3 * M₁))
  refine ⟨C₁ + C₀, by positivity, fun m n x hx ↦ ?_⟩
  set N : ℝ := holderSeminorm01 (auxGamma H) (fun t ↦ x t.toNNReal)
  have hN_nn : 0 ≤ N := holderSeminorm01_nonneg _ _
  have h1 := norm_dyadicStep_sub_uPli_le hH0 hH1 hφ hM₀ hM₁ m n x hx
  have hpow : (2 : ℝ) ^ (-(n : ℝ) * (auxGamma H + H - 1 / 2)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos one_le_two
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg n))
        (by linarith [hexp.2.2.2.2.1]))
  have h1' : ‖FbmSobolevSpace.dyadicStep (pos_of_quarter_lt hH0) hH1 n (cellAvgCoeff φ m n x) -
      uPli hH0 hH1 hφ hM₀ hM₁ m hx‖ ≤ C₁ * N :=
    h1.trans (mul_le_of_le_one_right (by positivity) hpow)
  have hu_sq : ‖uPli hH0 hH1 hφ hM₀ hM₁ m hx‖ ^ 2 ≤ M₀ ^ 2 + cH * (3 * M₁ * N) ^ 2 :=
    FbmSobolevSpace.norm_sq_ofHolder_le _ _ _ _ _ _ _ _
  have hu_le : ‖uPli hH0 hH1 hφ hM₀ hM₁ m hx‖ ≤ C₀ * (1 + N) := by
    refine le_of_sq_le_sq (hu_sq.trans ?_) (by positivity)
    have hsq1 : M₀ ^ 2 ≤ C₀ ^ 2 := pow_le_pow_left₀ hM₀_nn (le_max_left _ _) 2
    have hsq2 : cH * (3 * M₁ * N) ^ 2 ≤ (C₀ * N) ^ 2 := by
      have : (Real.sqrt cH * (3 * M₁) * N) ^ 2 = cH * (3 * M₁ * N) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hcH_nn]; ring
      rw [← this]
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hN_nn) 2
    nlinarith [sq_nonneg C₀, hN_nn]
  have htri : ‖FbmSobolevSpace.dyadicStep (pos_of_quarter_lt hH0) hH1 n (cellAvgCoeff φ m n x)‖ ≤
      ‖FbmSobolevSpace.dyadicStep (pos_of_quarter_lt hH0) hH1 n (cellAvgCoeff φ m n x) -
        uPli hH0 hH1 hφ hM₀ hM₁ m hx‖ + ‖uPli hH0 hH1 hφ hM₀ hM₁ m hx‖ := by
    simpa [sub_add_cancel] using norm_add_le
      (FbmSobolevSpace.dyadicStep (pos_of_quarter_lt hH0) hH1 n (cellAvgCoeff φ m n x) -
        uPli hH0 hH1 hφ hM₀ hM₁ m hx) (uPli hH0 hH1 hφ hM₀ hM₁ m hx)
  nlinarith [show 0 ≤ C₁ by positivity]

/-- Integrability of `‖dyadicStep n (cellAvgCoeff φ m n (X ω))‖ ^ p` for every `p > 0`. -/
lemma integrable_norm_rpow_dyadicStep_cellAvg {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {H M₀ M₁ : ℝ} (hH0 : 1 / 4 < H) (hH1 : H < 1 / 2)
    {X : ℝ≥0 → Ω → ℝ} (hX : IsFractionalBrownianMotion H X P)
    (hXm : ∀ t : ℝ≥0, Measurable (X t))
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hM₀ : ∀ y, |φ y| ≤ M₀) (hM₁ : ∀ y, |deriv φ y| ≤ M₁)
    (m n : ℕ) {p : ℝ} (hp : 0 < p) :
    Integrable (fun ω ↦
      ‖FbmSobolevSpace.dyadicStep (pos_of_quarter_lt hH0) hH1 n
        (cellAvgCoeff φ m n (fun t ↦ X t ω))‖ ^ p) P := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hexp := auxExponents hH0 hH1
  have hγ0 : 0 < (auxGammaNN hH0 : ℝ) := hexp.2.2.2.2.2
  have hγH : (auxGammaNN hH0 : ℝ) < H := hexp.2.2.2.1
  obtain ⟨C, hC, hC_le⟩ := norm_dyadicStep_cellAvg_uniform_le hH0 hH1 hφ hM₀ hM₁
  have hmeas : Measurable (fun ω ↦
      ‖FbmSobolevSpace.dyadicStep (pos_of_quarter_lt hH0) hH1 n
        (cellAvgCoeff φ m n (fun t ↦ X t ω))‖ ^ p) :=
    ((measurable_norm_dyadicStep_cellAvg (pos_of_quarter_lt hH0) hH1 hφ.continuous hM₀ m n).mono
      (Measurable.of_eval hXm).comap_le le_rfl).pow_const p
  have hdom : Integrable (fun ω ↦
      (2 * C) ^ p * (1 + (fbmHolderNorm01 (auxGammaNN hH0) X ω).toReal ^ p)) P :=
    ((integrable_const (1 : ℝ)).add (hX.integrable_holderNorm01_rpow hγ0 hγH hp)).const_mul _
  refine hdom.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_goodPath hH0 hH1 hX] with ω ⟨_, hx, hN⟩
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
  calc ‖FbmSobolevSpace.dyadicStep (pos_of_quarter_lt hH0) hH1 n
        (cellAvgCoeff φ m n (fun t ↦ X t ω))‖ ^ p
      ≤ (C * (1 + (fbmHolderNorm01 (auxGammaNN hH0) X ω).toReal)) ^ p := by
        rw [← hN]
        exact Real.rpow_le_rpow (norm_nonneg _) (hC_le m n _ hx) hp.le
    _ = C ^ p * (1 + (fbmHolderNorm01 (auxGammaNN hH0) X ω).toReal) ^ p :=
        Real.mul_rpow hC (by positivity)
    _ ≤ C ^ p * ((2 : ℝ) ^ p * (1 ^ p + (fbmHolderNorm01 (auxGammaNN hH0) X ω).toReal ^ p)) :=
        mul_le_mul_of_nonneg_left (add_rpow_le hp zero_le_one ENNReal.toReal_nonneg)
          (Real.rpow_nonneg hC p)
    _ = (2 * C) ^ p * (1 + (fbmHolderNorm01 (auxGammaNN hH0) X ω).toReal ^ p) := by
        rw [Real.one_rpow, Real.mul_rpow zero_le_two hC]; ring

private lemma lintegral_abs_rpow_dyadicBilinear_sub_fixed_m {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {H M₀ M₁ : ℝ} (hH0 : 1 / 4 < H) (hH1 : H < 1 / 2)
    {X Y : ℝ≥0 → Ω → ℝ} (hX : IsFractionalBrownianMotion H X P)
    (hY : IsFractionalBrownianMotion H Y P)
    (hXm : ∀ t : ℝ≥0, Measurable (X t)) (hYm : ∀ t : ℝ≥0, Measurable (Y t))
    (hXY : IndepFun (fun ω (t : ℝ≥0) ↦ X t ω) (fun ω (t : ℝ≥0) ↦ Y t ω) P)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hM₀ : ∀ y, |φ y| ≤ M₀) (hM₁ : ∀ y, |deriv φ y| ≤ M₁)
    {p : ℝ} (hp : 0 < p) :
    ∃ A ≥ 0, ∀ m n₁ n₂ : ℕ, n₁ ≤ n₂ →
      (∫⁻ ω, ENNReal.ofReal
          (|dyadicBilinearIntegral φ X Y m n₂ ω - dyadicBilinearIntegral φ X Y m n₁ ω| ^ p) ∂P) ≤
        ENNReal.ofReal (A * ((2 : ℝ) ^ (-(auxGamma H + H - 1 / 2) * p)) ^ n₁) := by
  have hexp := auxExponents hH0 hH1
  have hρ : 0 < auxGamma H + H - 1 / 2 := by linarith [hexp.2.2.2.2.1]
  have hγ0 : 0 < (auxGammaNN hH0 : ℝ) := hexp.2.2.2.2.2
  have hγH : (auxGammaNN hH0 : ℝ) < H := hexp.2.2.2.1
  have hM₁_nn : 0 ≤ M₁ := (abs_nonneg _).trans (hM₁ 0)
  set C₁ : ℝ := 3 * M₁ * Real.sqrt (3 * FbmSobolevSpace.dyadicApproxConst H (auxGamma H))
  have hC₁_nn : 0 ≤ C₁ := by positivity
  set Zp : ℝ := ∫ z : ℝ, |z| ^ p ∂gaussianReal 0 1
  have hZp_nn : 0 ≤ Zp := integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p
  set IN : ℝ := ∫ ω, (fbmHolderNorm01 (auxGammaNN hH0) X ω).toReal ^ p ∂P
  have hIN_int : Integrable (fun ω ↦ (fbmHolderNorm01 (auxGammaNN hH0) X ω).toReal ^ p) P :=
    hX.integrable_holderNorm01_rpow hγ0 hγH hp
  have hIN_nn : 0 ≤ IN := integral_nonneg fun _ ↦ Real.rpow_nonneg ENNReal.toReal_nonneg p
  refine ⟨Zp * (2 * C₁) ^ p * IN, by positivity, fun m n₁ n₂ hle ↦ ?_⟩
  have hc₁ := measurable_cellAvgCoeff hφ.continuous hM₀ m n₁
  have hc₂ := measurable_cellAvgCoeff hφ.continuous hM₀ m n₂
  have hlint := lintegral_abs_rpow_dyadicStepSum_sub (pos_of_quarter_lt hH0) hH1 hX hY hXm hYm hXY
    n₂ n₁ hc₂ hc₁ hp
  have hrewrite :
      (∫⁻ ω, ENNReal.ofReal
          (|dyadicBilinearIntegral φ X Y m n₂ ω - dyadicBilinearIntegral φ X Y m n₁ ω| ^ p) ∂P) =
        ENNReal.ofReal Zp *
          ∫⁻ ω, ENNReal.ofReal (‖FbmSobolevSpace.dyadicStep (pos_of_quarter_lt hH0) hH1 n₂
              (cellAvgCoeff φ m n₂ (fun t ↦ X t ω)) -
            FbmSobolevSpace.dyadicStep (pos_of_quarter_lt hH0) hH1 n₁
              (cellAvgCoeff φ m n₁ (fun t ↦ X t ω))‖ ^ p) ∂P := by
    simpa only [dyadicBilinearIntegral_def, cellAvgCoeff] using hlint
  rw [hrewrite]
  have hae_le : ∀ᵐ ω ∂P,
      ENNReal.ofReal (‖FbmSobolevSpace.dyadicStep (pos_of_quarter_lt hH0) hH1 n₂
          (cellAvgCoeff φ m n₂ (fun t ↦ X t ω)) -
        FbmSobolevSpace.dyadicStep (pos_of_quarter_lt hH0) hH1 n₁
          (cellAvgCoeff φ m n₁ (fun t ↦ X t ω))‖ ^ p) ≤
      ENNReal.ofReal (((2 * C₁) ^ p * ((2 : ℝ) ^ (-(auxGamma H + H - 1 / 2) * p)) ^ n₁) *
        (fbmHolderNorm01 (auxGammaNN hH0) X ω).toReal ^ p) := by
    filter_upwards [ae_goodPath hH0 hH1 hX] with ω ⟨_, hx, hN⟩
    apply ENNReal.ofReal_le_ofReal
    have h1 := norm_dyadicStep_sub_uPli_le hH0 hH1 hφ hM₀ hM₁ m n₁ (fun t ↦ X t ω) hx
    have h2 := norm_dyadicStep_sub_uPli_le hH0 hH1 hφ hM₀ hM₁ m n₂ (fun t ↦ X t ω) hx
    have hpow_le : (2 : ℝ) ^ (-(n₂ : ℝ) * (auxGamma H + H - 1 / 2)) ≤
        (2 : ℝ) ^ (-(n₁ : ℝ) * (auxGamma H + H - 1 / 2)) := by
      apply Real.rpow_le_rpow_of_exponent_le one_le_two
      have : (n₁ : ℝ) ≤ (n₂ : ℝ) := Nat.cast_le.mpr hle
      nlinarith
    have htri : ‖FbmSobolevSpace.dyadicStep (pos_of_quarter_lt hH0) hH1 n₂
          (cellAvgCoeff φ m n₂ (fun t ↦ X t ω)) -
        FbmSobolevSpace.dyadicStep (pos_of_quarter_lt hH0) hH1 n₁
          (cellAvgCoeff φ m n₁ (fun t ↦ X t ω))‖ ≤
        2 * C₁ * (fbmHolderNorm01 (auxGammaNN hH0) X ω).toReal *
          (2 : ℝ) ^ (-(n₁ : ℝ) * (auxGamma H + H - 1 / 2)) := by
      have hsub := norm_sub_le
        (FbmSobolevSpace.dyadicStep (pos_of_quarter_lt hH0) hH1 n₂
          (cellAvgCoeff φ m n₂ (fun t ↦ X t ω)) - uPli hH0 hH1 hφ hM₀ hM₁ m hx)
        (FbmSobolevSpace.dyadicStep (pos_of_quarter_lt hH0) hH1 n₁
          (cellAvgCoeff φ m n₁ (fun t ↦ X t ω)) - uPli hH0 hH1 hφ hM₀ hM₁ m hx)
      rw [sub_sub_sub_cancel_right] at hsub
      rw [hN] at h1 h2
      have h2' : ‖FbmSobolevSpace.dyadicStep (pos_of_quarter_lt hH0) hH1 n₂
            (cellAvgCoeff φ m n₂ (fun t ↦ X t ω)) - uPli hH0 hH1 hφ hM₀ hM₁ m hx‖ ≤
          C₁ * (fbmHolderNorm01 (auxGammaNN hH0) X ω).toReal *
            (2 : ℝ) ^ (-(n₁ : ℝ) * (auxGamma H + H - 1 / 2)) :=
        h2.trans (mul_le_mul_of_nonneg_left hpow_le (by positivity))
      linarith
    have hpow_eq : ((2 : ℝ) ^ (-(n₁ : ℝ) * (auxGamma H + H - 1 / 2))) ^ p =
        ((2 : ℝ) ^ (-(auxGamma H + H - 1 / 2) * p)) ^ n₁ := by
      rw [← Real.rpow_mul zero_le_two, ← Real.rpow_natCast ((2 : ℝ) ^ _) n₁,
        ← Real.rpow_mul zero_le_two]
      congr 1; ring
    calc ‖FbmSobolevSpace.dyadicStep (pos_of_quarter_lt hH0) hH1 n₂
            (cellAvgCoeff φ m n₂ (fun t ↦ X t ω)) -
          FbmSobolevSpace.dyadicStep (pos_of_quarter_lt hH0) hH1 n₁
            (cellAvgCoeff φ m n₁ (fun t ↦ X t ω))‖ ^ p
        ≤ (2 * C₁ * (fbmHolderNorm01 (auxGammaNN hH0) X ω).toReal *
            (2 : ℝ) ^ (-(n₁ : ℝ) * (auxGamma H + H - 1 / 2))) ^ p :=
          Real.rpow_le_rpow (norm_nonneg _) htri hp.le
      _ = ((2 * C₁) ^ p * (fbmHolderNorm01 (auxGammaNN hH0) X ω).toReal ^ p) *
            ((2 : ℝ) ^ (-(n₁ : ℝ) * (auxGamma H + H - 1 / 2))) ^ p := by
          rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg zero_le_two _),
            Real.mul_rpow (by positivity) ENNReal.toReal_nonneg]
      _ = ((2 * C₁) ^ p * ((2 : ℝ) ^ (-(auxGamma H + H - 1 / 2) * p)) ^ n₁) *
            (fbmHolderNorm01 (auxGammaNN hH0) X ω).toReal ^ p := by rw [hpow_eq]; ring
  calc ENNReal.ofReal Zp * ∫⁻ ω, ENNReal.ofReal
          (‖FbmSobolevSpace.dyadicStep (pos_of_quarter_lt hH0) hH1 n₂
              (cellAvgCoeff φ m n₂ (fun t ↦ X t ω)) -
            FbmSobolevSpace.dyadicStep (pos_of_quarter_lt hH0) hH1 n₁
              (cellAvgCoeff φ m n₁ (fun t ↦ X t ω))‖ ^ p) ∂P
      ≤ ENNReal.ofReal Zp * ∫⁻ ω, ENNReal.ofReal
          (((2 * C₁) ^ p * ((2 : ℝ) ^ (-(auxGamma H + H - 1 / 2) * p)) ^ n₁) *
            (fbmHolderNorm01 (auxGammaNN hH0) X ω).toReal ^ p) ∂P :=
        mul_le_mul_right (lintegral_mono_ae hae_le) _
    _ = ENNReal.ofReal Zp * ENNReal.ofReal
          (((2 * C₁) ^ p * ((2 : ℝ) ^ (-(auxGamma H + H - 1 / 2) * p)) ^ n₁) * IN) := by
        rw [← ofReal_integral_eq_lintegral_ofReal (hIN_int.const_mul _)
          (.of_forall fun _ ↦ mul_nonneg (by positivity)
            (Real.rpow_nonneg ENNReal.toReal_nonneg p)),
          integral_const_mul]
    _ = ENNReal.ofReal (Zp * (2 * C₁) ^ p * IN *
          ((2 : ℝ) ^ (-(auxGamma H + H - 1 / 2) * p)) ^ n₁) := by
        rw [← ENNReal.ofReal_mul hZp_nn]; congr 1; ring

private lemma lintegral_abs_rpow_dyadicRough_sub {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {H M₀ M₁ M₂ : ℝ} (hH0 : 1 / 4 < H) (hH1 : H < 1 / 2)
    {X Y : ℝ≥0 → Ω → ℝ} (hX : IsFractionalBrownianMotion H X P)
    (hY : IsFractionalBrownianMotion H Y P)
    (hXm : ∀ t : ℝ≥0, Measurable (X t)) (hYm : ∀ t : ℝ≥0, Measurable (Y t))
    (hXY : IndepFun (fun ω (t : ℝ≥0) ↦ X t ω) (fun ω (t : ℝ≥0) ↦ Y t ω) P)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hM₀ : ∀ y, |φ y| ≤ M₀) (hM₁ : ∀ y, |deriv φ y| ≤ M₁)
    (hM₂ : ∀ y, |deriv (deriv φ) y| ≤ M₂) {p : ℝ} (hp : 0 < p) :
    ∃ A ≥ 0, ∃ r ∈ Ico (0 : ℝ) 1, ∀ m₁ m₂ : ℕ, m₁ ≤ m₂ →
      (∫⁻ ω, ENNReal.ofReal
          (|dyadicRoughLineIntegral φ X Y m₂ ω - dyadicRoughLineIntegral φ X Y m₁ ω| ^ p) ∂P) ≤
        ENNReal.ofReal (A * r ^ m₁) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hexp := auxExponents hH0 hH1
  set ρ₁ : ℝ := auxGamma H + H - 1 / 2
  set ρ₂ : ℝ := auxGamma H - auxBeta H
  set ρ : ℝ := min ρ₁ ρ₂
  have hρ : 0 < ρ :=
    lt_min (by dsimp [ρ₁]; linarith [hexp.2.2.2.2.1]) (by dsimp [ρ₂]; linarith [hexp.2.2.1])
  have hγ0 : 0 < (auxGammaNN hH0 : ℝ) := hexp.2.2.2.2.2
  have hγH : (auxGammaNN hH0 : ℝ) < H := hexp.2.2.2.1
  have hM₁_nn : 0 ≤ M₁ := (abs_nonneg _).trans (hM₁ 0)
  have hM₂_nn : 0 ≤ M₂ := (abs_nonneg _).trans (hM₂ 0)
  set C₁ : ℝ := 3 * M₁ * Real.sqrt (3 * FbmSobolevSpace.dyadicApproxConst H (auxGamma H))
  set C₂ : ℝ := Real.sqrt (1 + H * (1 - 2 * H) /
      ((2 * auxBeta H + 2 * H - 1) * (2 * auxBeta H + 2 * H))) * (4 * M₁ + 20 * M₂)
  set C : ℝ := 2 * (C₁ + C₂)
  have hC_nn : 0 ≤ C := by positivity
  set r : ℝ := (2 : ℝ) ^ (-ρ * p)
  have hr_mem : r ∈ Ico (0 : ℝ) 1 :=
    ⟨(Real.rpow_pos_of_pos two_pos _).le,
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by nlinarith)⟩
  set Zp : ℝ := ∫ z : ℝ, |z| ^ p ∂gaussianReal 0 1
  have hZp_nn : 0 ≤ Zp := integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p
  have hdom_int : Integrable (fun ω ↦
      (2 * C) ^ p * (1 + (fbmHolderNorm01 (auxGammaNN hH0) X ω).toReal ^ (2 * p))) P :=
    ((integrable_const (1 : ℝ)).add
      (hX.integrable_holderNorm01_rpow hγ0 hγH (by positivity : 0 < 2 * p))).const_mul _
  set Idom : ℝ := ∫ ω,
    (2 * C) ^ p * (1 + (fbmHolderNorm01 (auxGammaNN hH0) X ω).toReal ^ (2 * p)) ∂P
  have hIdom_nn : 0 ≤ Idom := integral_nonneg fun _ ↦
    mul_nonneg (by positivity) (add_nonneg zero_le_one (Real.rpow_nonneg ENNReal.toReal_nonneg _))
  refine ⟨Zp * Idom, by positivity, r, hr_mem, fun m₁ m₂ hle ↦ ?_⟩
  have hc₁ := measurable_cellAvgCoeff hφ.continuous hM₀ m₁ m₁
  have hc₂ := measurable_cellAvgCoeff hφ.continuous hM₀ m₂ m₂
  have hlint := lintegral_abs_rpow_dyadicStepSum_sub (pos_of_quarter_lt hH0) hH1 hX hY hXm hYm hXY
    m₂ m₁ hc₂ hc₁ hp
  have hrewrite :
      (∫⁻ ω, ENNReal.ofReal
          (|dyadicRoughLineIntegral φ X Y m₂ ω - dyadicRoughLineIntegral φ X Y m₁ ω| ^ p) ∂P) =
        ENNReal.ofReal Zp *
          ∫⁻ ω, ENNReal.ofReal (‖FbmSobolevSpace.dyadicStep (pos_of_quarter_lt hH0) hH1 m₂
              (cellAvgCoeff φ m₂ m₂ (fun t ↦ X t ω)) -
            FbmSobolevSpace.dyadicStep (pos_of_quarter_lt hH0) hH1 m₁
              (cellAvgCoeff φ m₁ m₁ (fun t ↦ X t ω))‖ ^ p) ∂P := by
    simpa only [dyadicRoughLineIntegral_def, dyadicBilinearIntegral_def, cellAvgCoeff] using hlint
  rw [hrewrite]
  have hdiag : ∀ (m : ℕ) (ω : Ω) (hxc : Continuous (fun t : ℝ ↦ X t.toNNReal ω))
      (hx : HasFiniteHolder01 (auxGamma H) (fun t : ℝ ↦ X t.toNNReal ω)),
      ‖FbmSobolevSpace.dyadicStep (pos_of_quarter_lt hH0) hH1 m
          (cellAvgCoeff φ m m (fun t ↦ X t ω)) -
        uPath hH0 hH1 hφ hM₀ hM₁ hxc hx‖ ≤
      (C₁ + C₂) * (1 + holderSeminorm01 (auxGamma H) (fun t ↦ X t.toNNReal ω) ^ 2) *
        (2 : ℝ) ^ (-(m : ℝ) * ρ) := fun m ω hxc hx ↦ by
    set N : ℝ := holderSeminorm01 (auxGamma H) (fun t ↦ X t.toNNReal ω)
    have hN_le : N ≤ 1 + N ^ 2 := by nlinarith [sq_nonneg (N - 1)]
    have h1 := norm_dyadicStep_sub_uPli_le hH0 hH1 hφ hM₀ hM₁ m m (fun t ↦ X t ω) hx
    have h2 := norm_uPli_sub_uPath_le hH0 hH1 hφ hM₀ hM₁ hM₂ m hxc hx
    have hp1 : (2 : ℝ) ^ (-(m : ℝ) * ρ₁) ≤ (2 : ℝ) ^ (-(m : ℝ) * ρ) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two
        (mul_le_mul_of_nonpos_left (min_le_left _ _) (neg_nonpos.mpr (Nat.cast_nonneg m)))
    have hp2 : (2 : ℝ) ^ (-(m : ℝ) * ρ₂) ≤ (2 : ℝ) ^ (-(m : ℝ) * ρ) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two
        (mul_le_mul_of_nonpos_left (min_le_right _ _) (neg_nonpos.mpr (Nat.cast_nonneg m)))
    have htri : ‖FbmSobolevSpace.dyadicStep (pos_of_quarter_lt hH0) hH1 m
          (cellAvgCoeff φ m m (fun t ↦ X t ω)) - uPath hH0 hH1 hφ hM₀ hM₁ hxc hx‖ ≤
        ‖FbmSobolevSpace.dyadicStep (pos_of_quarter_lt hH0) hH1 m
          (cellAvgCoeff φ m m (fun t ↦ X t ω)) - uPli hH0 hH1 hφ hM₀ hM₁ m hx‖ +
        ‖uPli hH0 hH1 hφ hM₀ hM₁ m hx - uPath hH0 hH1 hφ hM₀ hM₁ hxc hx‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le
        (FbmSobolevSpace.dyadicStep (pos_of_quarter_lt hH0) hH1 m
          (cellAvgCoeff φ m m (fun t ↦ X t ω)) - uPli hH0 hH1 hφ hM₀ hM₁ m hx)
        (uPli hH0 hH1 hφ hM₀ hM₁ m hx - uPath hH0 hH1 hφ hM₀ hM₁ hxc hx)
    have h1' : C₁ * N * (2 : ℝ) ^ (-(m : ℝ) * ρ₁) ≤
        C₁ * (1 + N ^ 2) * (2 : ℝ) ^ (-(m : ℝ) * ρ) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hN_le (by positivity)) hp1
        (Real.rpow_nonneg zero_le_two _) (by positivity)
    have h2' : C₂ * (1 + N ^ 2) * (2 : ℝ) ^ (-(m : ℝ) * ρ₂) ≤
        C₂ * (1 + N ^ 2) * (2 : ℝ) ^ (-(m : ℝ) * ρ) :=
      mul_le_mul_of_nonneg_left hp2 (by positivity)
    linarith
  have hae_le : ∀ᵐ ω ∂P,
      ENNReal.ofReal (‖FbmSobolevSpace.dyadicStep (pos_of_quarter_lt hH0) hH1 m₂
          (cellAvgCoeff φ m₂ m₂ (fun t ↦ X t ω)) -
        FbmSobolevSpace.dyadicStep (pos_of_quarter_lt hH0) hH1 m₁
          (cellAvgCoeff φ m₁ m₁ (fun t ↦ X t ω))‖ ^ p) ≤
      ENNReal.ofReal (r ^ m₁ *
        ((2 * C) ^ p * (1 + (fbmHolderNorm01 (auxGammaNN hH0) X ω).toReal ^ (2 * p)))) := by
    filter_upwards [ae_goodPath hH0 hH1 hX] with ω ⟨hxc, hx, hN⟩
    apply ENNReal.ofReal_le_ofReal
    have hd1 := hdiag m₁ ω hxc hx
    have hd2 := hdiag m₂ ω hxc hx
    have hpow_le : (2 : ℝ) ^ (-(m₂ : ℝ) * ρ) ≤ (2 : ℝ) ^ (-(m₁ : ℝ) * ρ) := by
      apply Real.rpow_le_rpow_of_exponent_le one_le_two
      have : (m₁ : ℝ) ≤ (m₂ : ℝ) := Nat.cast_le.mpr hle
      nlinarith
    have hsub := norm_sub_le
      (FbmSobolevSpace.dyadicStep (pos_of_quarter_lt hH0) hH1 m₂
        (cellAvgCoeff φ m₂ m₂ (fun t ↦ X t ω)) - uPath hH0 hH1 hφ hM₀ hM₁ hxc hx)
      (FbmSobolevSpace.dyadicStep (pos_of_quarter_lt hH0) hH1 m₁
        (cellAvgCoeff φ m₁ m₁ (fun t ↦ X t ω)) - uPath hH0 hH1 hφ hM₀ hM₁ hxc hx)
    rw [sub_sub_sub_cancel_right] at hsub
    rw [hN] at hd1 hd2
    have hnorm : ‖FbmSobolevSpace.dyadicStep (pos_of_quarter_lt hH0) hH1 m₂
          (cellAvgCoeff φ m₂ m₂ (fun t ↦ X t ω)) -
        FbmSobolevSpace.dyadicStep (pos_of_quarter_lt hH0) hH1 m₁
          (cellAvgCoeff φ m₁ m₁ (fun t ↦ X t ω))‖ ≤
        C * (1 + (fbmHolderNorm01 (auxGammaNN hH0) X ω).toReal ^ 2) *
          (2 : ℝ) ^ (-(m₁ : ℝ) * ρ) := by
      have hd2' : ‖FbmSobolevSpace.dyadicStep (pos_of_quarter_lt hH0) hH1 m₂
            (cellAvgCoeff φ m₂ m₂ (fun t ↦ X t ω)) - uPath hH0 hH1 hφ hM₀ hM₁ hxc hx‖ ≤
          (C₁ + C₂) * (1 + (fbmHolderNorm01 (auxGammaNN hH0) X ω).toReal ^ 2) *
            (2 : ℝ) ^ (-(m₁ : ℝ) * ρ) :=
        hd2.trans (mul_le_mul_of_nonneg_left hpow_le (by positivity))
      dsimp only [C]; linarith
    have hpow_eq : ((2 : ℝ) ^ (-(m₁ : ℝ) * ρ)) ^ p = r ^ m₁ := by
      dsimp only [r]
      rw [← Real.rpow_mul zero_le_two, ← Real.rpow_natCast ((2 : ℝ) ^ _) m₁,
        ← Real.rpow_mul zero_le_two]
      congr 1; ring
    have hsq_p : ((fbmHolderNorm01 (auxGammaNN hH0) X ω).toReal ^ 2) ^ p =
        (fbmHolderNorm01 (auxGammaNN hH0) X ω).toReal ^ (2 * p) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul ENNReal.toReal_nonneg, Nat.cast_ofNat]
    calc ‖FbmSobolevSpace.dyadicStep (pos_of_quarter_lt hH0) hH1 m₂
            (cellAvgCoeff φ m₂ m₂ (fun t ↦ X t ω)) -
          FbmSobolevSpace.dyadicStep (pos_of_quarter_lt hH0) hH1 m₁
            (cellAvgCoeff φ m₁ m₁ (fun t ↦ X t ω))‖ ^ p
        ≤ (C * (1 + (fbmHolderNorm01 (auxGammaNN hH0) X ω).toReal ^ 2) *
            (2 : ℝ) ^ (-(m₁ : ℝ) * ρ)) ^ p :=
          Real.rpow_le_rpow (norm_nonneg _) hnorm hp.le
      _ = C ^ p * (1 + (fbmHolderNorm01 (auxGammaNN hH0) X ω).toReal ^ 2) ^ p * r ^ m₁ := by
          rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg zero_le_two _),
            Real.mul_rpow hC_nn (by positivity), hpow_eq]
      _ ≤ C ^ p * ((2 : ℝ) ^ p *
            (1 ^ p + ((fbmHolderNorm01 (auxGammaNN hH0) X ω).toReal ^ 2) ^ p)) * r ^ m₁ := by
          gcongr
          exact add_rpow_le hp zero_le_one (sq_nonneg _)
      _ = r ^ m₁ * ((2 * C) ^ p *
            (1 + (fbmHolderNorm01 (auxGammaNN hH0) X ω).toReal ^ (2 * p))) := by
          rw [Real.one_rpow, hsq_p, Real.mul_rpow zero_le_two hC_nn]; ring
  calc ENNReal.ofReal Zp * ∫⁻ ω, ENNReal.ofReal
          (‖FbmSobolevSpace.dyadicStep (pos_of_quarter_lt hH0) hH1 m₂
              (cellAvgCoeff φ m₂ m₂ (fun t ↦ X t ω)) -
            FbmSobolevSpace.dyadicStep (pos_of_quarter_lt hH0) hH1 m₁
              (cellAvgCoeff φ m₁ m₁ (fun t ↦ X t ω))‖ ^ p) ∂P
      ≤ ENNReal.ofReal Zp * ∫⁻ ω, ENNReal.ofReal (r ^ m₁ *
          ((2 * C) ^ p * (1 + (fbmHolderNorm01 (auxGammaNN hH0) X ω).toReal ^ (2 * p)))) ∂P :=
        mul_le_mul_right (lintegral_mono_ae hae_le) _
    _ = ENNReal.ofReal Zp * ENNReal.ofReal (r ^ m₁ * Idom) := by
        rw [← ofReal_integral_eq_lintegral_ofReal (hdom_int.const_mul _)
          (.of_forall fun _ ↦ mul_nonneg (pow_nonneg hr_mem.1 _)
            (mul_nonneg (by positivity) (add_nonneg zero_le_one
              (Real.rpow_nonneg ENNReal.toReal_nonneg _)))),
          integral_const_mul]
    _ = ENNReal.ofReal (Zp * Idom * r ^ m₁) := by
        rw [← ENNReal.ofReal_mul hZp_nn]; congr 1; ring

private lemma ae_tendsto_of_geometric_L1 {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {F : ℕ → Ω → ℝ} (hFm : ∀ k, Measurable (F k))
    {A r : ℝ} (hA : 0 ≤ A) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hstep : ∀ k : ℕ, ∫⁻ ω, ENNReal.ofReal |F (k + 1) ω - F k ω| ∂P ≤
      ENNReal.ofReal (A * r ^ k)) :
    ∀ᵐ ω ∂P, Tendsto (fun k ↦ F k ω) atTop (𝓝 (limUnder atTop (fun k ↦ F k ω))) := by
  have hm_k : ∀ k : ℕ, Measurable (fun ω ↦ ENNReal.ofReal |F (k + 1) ω - F k ω|) := fun k ↦
    ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp ((hFm (k + 1)).sub (hFm k)))
  have htsum_lt :
      ∫⁻ ω, (∑' k : ℕ, ENNReal.ofReal |F (k + 1) ω - F k ω|) ∂P < ⊤ := by
    rw [lintegral_tsum fun k ↦ (hm_k k).aemeasurable]
    calc ∑' k : ℕ, ∫⁻ ω, ENNReal.ofReal |F (k + 1) ω - F k ω| ∂P
        ≤ ∑' k : ℕ, ENNReal.ofReal (A * r ^ k) := tsum_le_tsum hstep
      _ = ENNReal.ofReal (∑' k : ℕ, A * r ^ k) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
            ((summable_geometric_of_lt_one hr0 hr1).mul_left A)).symm
      _ < ⊤ := ENNReal.ofReal_lt_top
  filter_upwards [ae_lt_top (Measurable.tsum hm_k) htsum_lt.ne] with ω hω
  have hsum : Summable (fun k : ℕ ↦ dist (F k ω) (F (k + 1) ω)) := by
    have h1 : Summable (fun k : ℕ ↦ |F (k + 1) ω - F k ω|) := by
      simpa only [ENNReal.toReal_ofReal (abs_nonneg _)] using ENNReal.summable_toReal hω.ne
    simpa only [Real.dist_eq, abs_sub_comm] using h1
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist hsum)
  exact hL.limUnder_eq ▸ hL

private lemma tendsto_Lp_of_geometric_diff {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {F : ℕ → Ω → ℝ} (hFm : ∀ k, Measurable (F k))
    (hae : ∀ᵐ ω ∂P, Tendsto (fun k ↦ F k ω) atTop (𝓝 (limUnder atTop (fun k ↦ F k ω))))
    {p A r : ℝ} (hp : 0 < p) (hA : 0 ≤ A) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hF0 : Integrable (fun ω ↦ |F 0 ω| ^ p) P)
    (hdiff : ∀ k l : ℕ, k ≤ l →
      ∫⁻ ω, ENNReal.ofReal (|F l ω - F k ω| ^ p) ∂P ≤ ENNReal.ofReal (A * r ^ k)) :
    Integrable (fun ω ↦ |limUnder atTop (fun k ↦ F k ω)| ^ p) P ∧
      Tendsto (fun k ↦ ∫ ω, |F k ω - limUnder atTop (fun j ↦ F j ω)| ^ p ∂P) atTop (𝓝 0) := by
  let L : Ω → ℝ := fun ω ↦ limUnder atTop (fun k ↦ F k ω)
  have hL_asm : AEStronglyMeasurable L P :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun k ↦ (hFm k).aestronglyMeasurable) hae
  have hfatou : ∀ k : ℕ,
      ∫⁻ ω, ENNReal.ofReal (|F k ω - L ω| ^ p) ∂P ≤ ENNReal.ofReal (A * r ^ k) := fun k ↦ by
    have hlim_ae : ∀ᵐ ω ∂P,
        ENNReal.ofReal (|F k ω - L ω| ^ p) =
          liminf (fun l ↦ ENNReal.ofReal (|F l ω - F k ω| ^ p)) atTop := by
      filter_upwards [hae] with ω hω
      have ht : Tendsto (fun l ↦ ENNReal.ofReal (|F l ω - F k ω| ^ p)) atTop
          (𝓝 (ENNReal.ofReal (|L ω - F k ω| ^ p))) :=
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          ((Real.continuous_rpow_const hp.le).continuousAt.tendsto.comp
            (continuous_abs.continuousAt.tendsto.comp (hω.sub tendsto_const_nhds)))
      rw [abs_sub_comm (F k ω), ht.liminf_eq]
    calc ∫⁻ ω, ENNReal.ofReal (|F k ω - L ω| ^ p) ∂P
        = ∫⁻ ω, liminf (fun l ↦ ENNReal.ofReal (|F l ω - F k ω| ^ p)) atTop ∂P :=
          lintegral_congr_ae hlim_ae
      _ ≤ liminf (fun l ↦ ∫⁻ ω, ENNReal.ofReal (|F l ω - F k ω| ^ p) ∂P) atTop :=
          lintegral_liminf_le fun l ↦
            ((continuous_abs.measurable.comp ((hFm l).sub (hFm k))).pow_const p).ennreal_ofReal
      _ ≤ ENNReal.ofReal (A * r ^ k) :=
          liminf_le_of_frequently_le' (Eventually.frequently
            (eventually_atTop.mpr ⟨k, fun l hkl ↦ hdiff k l hkl⟩))
  have hdiff_int : ∀ k : ℕ, Integrable (fun ω ↦ |F k ω - L ω| ^ p) P := fun k ↦ by
    refine ⟨(Real.continuous_rpow_const hp.le).comp_aestronglyMeasurable
      (continuous_abs.comp_aestronglyMeasurable ((hFm k).aestronglyMeasurable.sub hL_asm)), ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)]
    exact (hfatou k).trans_lt ENNReal.ofReal_lt_top
  have hL_int : Integrable (fun ω ↦ |L ω| ^ p) P := by
    have hdom : Integrable (fun ω ↦ (2 : ℝ) ^ p * (|F 0 ω - L ω| ^ p + |F 0 ω| ^ p)) P :=
      ((hdiff_int 0).add hF0).const_mul _
    refine hdom.mono'
      ((Real.continuous_rpow_const hp.le).comp_aestronglyMeasurable
        (continuous_abs.comp_aestronglyMeasurable hL_asm))
      (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
    have h1 := abs_add_rpow_le hp (L ω - F 0 ω) (F 0 ω)
    rw [sub_add_cancel, abs_sub_comm (L ω) (F 0 ω)] at h1
    exact h1
  refine ⟨hL_int, squeeze_zero (fun k ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
    (fun k ↦ ?_) (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul A)⟩
  have hof := hfatou k
  rw [← ofReal_integral_eq_lintegral_ofReal (hdiff_int k)
    (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)] at hof
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hof

end Infrastructure

/-! ### Section 2: A.s. and `L^p` convergence of dyadic rough line integral approximants -/

section Convergence

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- For each fixed `m : ℕ`, the bilinear dyadic approximants `dyadicBilinearIntegral φ X Y m n`
converge almost surely as `n → ∞` to `semiDiscreteRoughIntegral φ X Y m`. -/
theorem tendsto_ae_dyadicBilinearIntegral {H M₀ M₁ : ℝ} (hH0 : 1 / 4 < H) (hH1 : H < 1 / 2)
    {X Y : ℝ≥0 → Ω → ℝ} (hX : IsFractionalBrownianMotion H X P)
    (hY : IsFractionalBrownianMotion H Y P)
    (hXm : ∀ t : ℝ≥0, Measurable (X t)) (hYm : ∀ t : ℝ≥0, Measurable (Y t))
    (hXY : IndepFun (fun ω (t : ℝ≥0) ↦ X t ω) (fun ω (t : ℝ≥0) ↦ Y t ω) P)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hM₀ : ∀ y, |φ y| ≤ M₀) (hM₁ : ∀ y, |deriv φ y| ≤ M₁)
    (m : ℕ) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ dyadicBilinearIntegral φ X Y m n ω) atTop
      (𝓝 (semiDiscreteRoughIntegral φ X Y m ω)) := by
  have hexp := auxExponents hH0 hH1
  obtain ⟨A, hA, hbound⟩ :=
    lintegral_abs_rpow_dyadicBilinear_sub_fixed_m hH0 hH1 hX hY hXm hYm hXY hφ hM₀ hM₁ zero_lt_one
  set r : ℝ := (2 : ℝ) ^ (-(auxGamma H + H - 1 / 2) * 1)
  have hr0 : 0 ≤ r := (Real.rpow_pos_of_pos two_pos _).le
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith [hexp.2.2.2.2.1])
  have h := ae_tendsto_of_geometric_L1
    (fun n ↦ measurable_dyadicBilinearIntegral hXm hYm hφ.continuous hM₀ m n) hA hr0 hr1
    (fun n ↦ by simpa only [Real.rpow_one] using hbound m n (n + 1) (Nat.le_succ n))
  filter_upwards [h] with ω hω
  rwa [semiDiscreteRoughIntegral_def]

/-- For each fixed `m : ℕ` and every `p ≥ 1`, `semiDiscreteRoughIntegral φ X Y m` lies in `L^p(P)`
and `dyadicBilinearIntegral φ X Y m n → semiDiscreteRoughIntegral φ X Y m` in `L^p(P)`. -/
theorem tendsto_Lp_dyadicBilinearIntegral {H M₀ M₁ : ℝ} (hH0 : 1 / 4 < H) (hH1 : H < 1 / 2)
    {X Y : ℝ≥0 → Ω → ℝ} (hX : IsFractionalBrownianMotion H X P)
    (hY : IsFractionalBrownianMotion H Y P)
    (hXm : ∀ t : ℝ≥0, Measurable (X t)) (hYm : ∀ t : ℝ≥0, Measurable (Y t))
    (hXY : IndepFun (fun ω (t : ℝ≥0) ↦ X t ω) (fun ω (t : ℝ≥0) ↦ Y t ω) P)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hM₀ : ∀ y, |φ y| ≤ M₀) (hM₁ : ∀ y, |deriv φ y| ≤ M₁)
    (m : ℕ) {p : ℝ} (hp : 1 ≤ p) :
    Integrable (fun ω ↦ |semiDiscreteRoughIntegral φ X Y m ω| ^ p) P ∧
      Tendsto (fun n ↦ ∫ ω,
          |dyadicBilinearIntegral φ X Y m n ω - semiDiscreteRoughIntegral φ X Y m ω| ^ p ∂P)
        atTop (𝓝 0) := by
  have hp0 : 0 < p := by linarith
  have hexp := auxExponents hH0 hH1
  obtain ⟨A, hA, hbound⟩ :=
    lintegral_abs_rpow_dyadicBilinear_sub_fixed_m hH0 hH1 hX hY hXm hYm hXY hφ hM₀ hM₁ hp0
  set r : ℝ := (2 : ℝ) ^ (-(auxGamma H + H - 1 / 2) * p)
  have hr0 : 0 ≤ r := (Real.rpow_pos_of_pos two_pos _).le
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two
    (mul_neg_of_neg_of_pos (by linarith [hexp.2.2.2.2.1]) hp0)
  have hF0 : Integrable (fun ω ↦ |dyadicBilinearIntegral φ X Y m 0 ω| ^ p) P := by
    have h := (integral_abs_rpow_dyadicStepSum (pos_of_quarter_lt hH0) hH1 hX hY hXm hYm hXY 0
      (measurable_cellAvgCoeff hφ.continuous hM₀ m 0) hp0
      (integrable_norm_rpow_dyadicStep_cellAvg hH0 hH1 hX hXm hφ hM₀ hM₁ m 0 hp0)).1
    simpa only [dyadicBilinearIntegral_def, cellAvgCoeff] using h
  have hae := tendsto_ae_dyadicBilinearIntegral hH0 hH1 hX hY hXm hYm hXY hφ hM₀ hM₁ m
  have hae' : ∀ᵐ ω ∂P, Tendsto (fun n ↦ dyadicBilinearIntegral φ X Y m n ω) atTop
      (𝓝 (limUnder atTop (fun n ↦ dyadicBilinearIntegral φ X Y m n ω))) := by
    simpa only [semiDiscreteRoughIntegral_def] using hae
  simpa only [semiDiscreteRoughIntegral_def] using
    tendsto_Lp_of_geometric_diff
      (fun n ↦ measurable_dyadicBilinearIntegral hXm hYm hφ.continuous hM₀ m n)
      hae' hp0 hA hr0 hr1 hF0 (fun k l hkl ↦ hbound m k l hkl)

/-- The diagonal dyadic Riemann–Stieltjes approximants `dyadicRoughLineIntegral φ X Y m` converge
almost surely as `m → ∞` to `roughLineIntegral φ X Y`. -/
theorem tendsto_ae_dyadicRoughLineIntegral {H M₀ M₁ M₂ : ℝ} (hH0 : 1 / 4 < H) (hH1 : H < 1 / 2)
    {X Y : ℝ≥0 → Ω → ℝ} (hX : IsFractionalBrownianMotion H X P)
    (hY : IsFractionalBrownianMotion H Y P)
    (hXm : ∀ t : ℝ≥0, Measurable (X t)) (hYm : ∀ t : ℝ≥0, Measurable (Y t))
    (hXY : IndepFun (fun ω (t : ℝ≥0) ↦ X t ω) (fun ω (t : ℝ≥0) ↦ Y t ω) P)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hM₀ : ∀ y, |φ y| ≤ M₀) (hM₁ : ∀ y, |deriv φ y| ≤ M₁)
    (hM₂ : ∀ y, |deriv (deriv φ) y| ≤ M₂) :
    ∀ᵐ ω ∂P, Tendsto (fun m ↦ dyadicRoughLineIntegral φ X Y m ω) atTop
      (𝓝 (roughLineIntegral φ X Y ω)) := by
  obtain ⟨A, hA, r, ⟨hr0, hr1⟩, hbound⟩ :=
    lintegral_abs_rpow_dyadicRough_sub hH0 hH1 hX hY hXm hYm hXY hφ hM₀ hM₁ hM₂ zero_lt_one
  have hm : ∀ m : ℕ, Measurable (dyadicRoughLineIntegral φ X Y m) := fun m ↦ by
    have : dyadicRoughLineIntegral φ X Y m = dyadicBilinearIntegral φ X Y m m :=
      funext (dyadicRoughLineIntegral_def φ X Y m)
    rw [this]; exact measurable_dyadicBilinearIntegral hXm hYm hφ.continuous hM₀ m m
  have h := ae_tendsto_of_geometric_L1 hm hA hr0 hr1
    (fun m ↦ by simpa only [Real.rpow_one] using hbound m (m + 1) (Nat.le_succ m))
  filter_upwards [h] with ω hω
  rwa [roughLineIntegral_def]

/-- For every `p ≥ 1`, `roughLineIntegral φ X Y` lies in `L^p(P)` and
`dyadicRoughLineIntegral φ X Y m → roughLineIntegral φ X Y` in `L^p(P)`. -/
theorem tendsto_Lp_dyadicRoughLineIntegral {H M₀ M₁ M₂ : ℝ} (hH0 : 1 / 4 < H) (hH1 : H < 1 / 2)
    {X Y : ℝ≥0 → Ω → ℝ} (hX : IsFractionalBrownianMotion H X P)
    (hY : IsFractionalBrownianMotion H Y P)
    (hXm : ∀ t : ℝ≥0, Measurable (X t)) (hYm : ∀ t : ℝ≥0, Measurable (Y t))
    (hXY : IndepFun (fun ω (t : ℝ≥0) ↦ X t ω) (fun ω (t : ℝ≥0) ↦ Y t ω) P)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hM₀ : ∀ y, |φ y| ≤ M₀) (hM₁ : ∀ y, |deriv φ y| ≤ M₁)
    (hM₂ : ∀ y, |deriv (deriv φ) y| ≤ M₂) {p : ℝ} (hp : 1 ≤ p) :
    Integrable (fun ω ↦ |roughLineIntegral φ X Y ω| ^ p) P ∧
      Tendsto (fun m ↦ ∫ ω,
          |dyadicRoughLineIntegral φ X Y m ω - roughLineIntegral φ X Y ω| ^ p ∂P)
        atTop (𝓝 0) := by
  have hp0 : 0 < p := by linarith
  obtain ⟨A, hA, r, ⟨hr0, hr1⟩, hbound⟩ :=
    lintegral_abs_rpow_dyadicRough_sub hH0 hH1 hX hY hXm hYm hXY hφ hM₀ hM₁ hM₂ hp0
  have hm : ∀ m : ℕ, Measurable (dyadicRoughLineIntegral φ X Y m) := fun m ↦ by
    have : dyadicRoughLineIntegral φ X Y m = dyadicBilinearIntegral φ X Y m m :=
      funext (dyadicRoughLineIntegral_def φ X Y m)
    rw [this]; exact measurable_dyadicBilinearIntegral hXm hYm hφ.continuous hM₀ m m
  have hF0 : Integrable (fun ω ↦ |dyadicRoughLineIntegral φ X Y 0 ω| ^ p) P := by
    have h := (integral_abs_rpow_dyadicStepSum (pos_of_quarter_lt hH0) hH1 hX hY hXm hYm hXY 0
      (measurable_cellAvgCoeff hφ.continuous hM₀ 0 0) hp0
      (integrable_norm_rpow_dyadicStep_cellAvg hH0 hH1 hX hXm hφ hM₀ hM₁ 0 0 hp0)).1
    simpa only [dyadicRoughLineIntegral_def, dyadicBilinearIntegral_def, cellAvgCoeff] using h
  have hae := tendsto_ae_dyadicRoughLineIntegral hH0 hH1 hX hY hXm hYm hXY hφ hM₀ hM₁ hM₂
  have hae' : ∀ᵐ ω ∂P, Tendsto (fun m ↦ dyadicRoughLineIntegral φ X Y m ω) atTop
      (𝓝 (limUnder atTop (fun m ↦ dyadicRoughLineIntegral φ X Y m ω))) := by
    simpa only [roughLineIntegral_def] using hae
  simpa only [roughLineIntegral_def] using
    tendsto_Lp_of_geometric_diff hm hae' hp0 hA hr0 hr1 hF0 hbound

private lemma lintegral_abs_rpow_semiDiscrete_sub_dyadic {H M₀ M₁ : ℝ} (hH0 : 1 / 4 < H)
    (hH1 : H < 1 / 2) {X Y : ℝ≥0 → Ω → ℝ} (hX : IsFractionalBrownianMotion H X P)
    (hY : IsFractionalBrownianMotion H Y P)
    (hXm : ∀ t : ℝ≥0, Measurable (X t)) (hYm : ∀ t : ℝ≥0, Measurable (Y t))
    (hXY : IndepFun (fun ω (t : ℝ≥0) ↦ X t ω) (fun ω (t : ℝ≥0) ↦ Y t ω) P)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hM₀ : ∀ y, |φ y| ≤ M₀) (hM₁ : ∀ y, |deriv φ y| ≤ M₁)
    {p : ℝ} (hp : 0 < p) :
    ∃ A ≥ 0, ∀ m : ℕ,
      (∫⁻ ω, ENNReal.ofReal
          (|semiDiscreteRoughIntegral φ X Y m ω - dyadicRoughLineIntegral φ X Y m ω| ^ p) ∂P) ≤
        ENNReal.ofReal (A * ((2 : ℝ) ^ (-(auxGamma H + H - 1 / 2) * p)) ^ m) := by
  obtain ⟨A, hA, hbound⟩ :=
    lintegral_abs_rpow_dyadicBilinear_sub_fixed_m hH0 hH1 hX hY hXm hYm hXY hφ hM₀ hM₁ hp
  refine ⟨A, hA, fun m ↦ ?_⟩
  have hae := tendsto_ae_dyadicBilinearIntegral hH0 hH1 hX hY hXm hYm hXY hφ hM₀ hM₁ m
  have hlim_ae : ∀ᵐ ω ∂P,
      ENNReal.ofReal
          (|semiDiscreteRoughIntegral φ X Y m ω - dyadicRoughLineIntegral φ X Y m ω| ^ p) =
        liminf (fun n ↦ ENNReal.ofReal
          (|dyadicBilinearIntegral φ X Y m n ω - dyadicBilinearIntegral φ X Y m m ω| ^ p))
          atTop := by
    filter_upwards [hae] with ω hω
    have ht : Tendsto (fun n ↦ ENNReal.ofReal
          (|dyadicBilinearIntegral φ X Y m n ω - dyadicBilinearIntegral φ X Y m m ω| ^ p))
        atTop (𝓝 (ENNReal.ofReal
          (|semiDiscreteRoughIntegral φ X Y m ω - dyadicBilinearIntegral φ X Y m m ω| ^ p))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        ((Real.continuous_rpow_const hp.le).continuousAt.tendsto.comp
          (continuous_abs.continuousAt.tendsto.comp (hω.sub tendsto_const_nhds)))
    rw [dyadicRoughLineIntegral_def, ht.liminf_eq]
  calc ∫⁻ ω, ENNReal.ofReal
          (|semiDiscreteRoughIntegral φ X Y m ω - dyadicRoughLineIntegral φ X Y m ω| ^ p) ∂P
      = ∫⁻ ω, liminf (fun n ↦ ENNReal.ofReal
          (|dyadicBilinearIntegral φ X Y m n ω - dyadicBilinearIntegral φ X Y m m ω| ^ p))
          atTop ∂P := lintegral_congr_ae hlim_ae
    _ ≤ liminf (fun n ↦ ∫⁻ ω, ENNReal.ofReal
          (|dyadicBilinearIntegral φ X Y m n ω - dyadicBilinearIntegral φ X Y m m ω| ^ p) ∂P)
          atTop :=
        lintegral_liminf_le fun n ↦
          ((continuous_abs.measurable.comp
            ((measurable_dyadicBilinearIntegral hXm hYm hφ.continuous hM₀ m n).sub
              (measurable_dyadicBilinearIntegral hXm hYm hφ.continuous hM₀ m m))).pow_const
            p).ennreal_ofReal
    _ ≤ ENNReal.ofReal (A * ((2 : ℝ) ^ (-(auxGamma H + H - 1 / 2) * p)) ^ m) :=
        liminf_le_of_frequently_le' (Eventually.frequently
          (eventually_atTop.mpr ⟨m, fun n hmn ↦ hbound m m n hmn⟩))

/-- The semi-discretized rough line integrals `semiDiscreteRoughIntegral φ X Y m` converge almost
surely as `m → ∞` to `roughLineIntegral φ X Y` (`main.tex` line 405). -/
theorem tendsto_ae_semiDiscreteRoughIntegral {H M₀ M₁ M₂ : ℝ} (hH0 : 1 / 4 < H) (hH1 : H < 1 / 2)
    {X Y : ℝ≥0 → Ω → ℝ} (hX : IsFractionalBrownianMotion H X P)
    (hY : IsFractionalBrownianMotion H Y P)
    (hXm : ∀ t : ℝ≥0, Measurable (X t)) (hYm : ∀ t : ℝ≥0, Measurable (Y t))
    (hXY : IndepFun (fun ω (t : ℝ≥0) ↦ X t ω) (fun ω (t : ℝ≥0) ↦ Y t ω) P)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hM₀ : ∀ y, |φ y| ≤ M₀) (hM₁ : ∀ y, |deriv φ y| ≤ M₁)
    (hM₂ : ∀ y, |deriv (deriv φ) y| ≤ M₂) :
    ∀ᵐ ω ∂P, Tendsto (fun m ↦ semiDiscreteRoughIntegral φ X Y m ω) atTop
      (𝓝 (roughLineIntegral φ X Y ω)) := by
  have hexp := auxExponents hH0 hH1
  obtain ⟨A, hA, hbound⟩ :=
    lintegral_abs_rpow_semiDiscrete_sub_dyadic hH0 hH1 hX hY hXm hYm hXY hφ hM₀ hM₁ zero_lt_one
  set r : ℝ := (2 : ℝ) ^ (-(auxGamma H + H - 1 / 2) * 1)
  have hr0 : 0 ≤ r := (Real.rpow_pos_of_pos two_pos _).le
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith [hexp.2.2.2.2.1])
  have hae_m : ∀ m : ℕ, AEMeasurable
      (fun ω ↦ ENNReal.ofReal
        |semiDiscreteRoughIntegral φ X Y m ω - dyadicRoughLineIntegral φ X Y m ω|) P := fun m ↦ by
    have hs_asm : AEStronglyMeasurable (semiDiscreteRoughIntegral φ X Y m) P :=
      aestronglyMeasurable_of_tendsto_ae atTop
        (fun n ↦
          (measurable_dyadicBilinearIntegral hXm hYm hφ.continuous hM₀ m n).aestronglyMeasurable)
        (tendsto_ae_dyadicBilinearIntegral hH0 hH1 hX hY hXm hYm hXY hφ hM₀ hM₁ m)
    have hd_asm : AEStronglyMeasurable (dyadicRoughLineIntegral φ X Y m) P := by
      have : dyadicRoughLineIntegral φ X Y m = dyadicBilinearIntegral φ X Y m m :=
        funext (dyadicRoughLineIntegral_def φ X Y m)
      rw [this]
      exact (measurable_dyadicBilinearIntegral hXm hYm hφ.continuous hM₀ m m).aestronglyMeasurable
    exact ENNReal.continuous_ofReal.measurable.comp_aemeasurable
      (continuous_abs.comp_aestronglyMeasurable (hs_asm.sub hd_asm)).aemeasurable
  have htsum_lt :
      ∫⁻ ω, (∑' m : ℕ, ENNReal.ofReal
        |semiDiscreteRoughIntegral φ X Y m ω - dyadicRoughLineIntegral φ X Y m ω|) ∂P < ⊤ := by
    rw [lintegral_tsum hae_m]
    calc ∑' m : ℕ, ∫⁻ ω, ENNReal.ofReal
            |semiDiscreteRoughIntegral φ X Y m ω - dyadicRoughLineIntegral φ X Y m ω| ∂P
        ≤ ∑' m : ℕ, ENNReal.ofReal (A * r ^ m) :=
          tsum_le_tsum fun m ↦ by simpa only [Real.rpow_one] using hbound m
      _ = ENNReal.ofReal (∑' m : ℕ, A * r ^ m) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
            ((summable_geometric_of_lt_one hr0 hr1).mul_left A)).symm
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hae_fin : ∀ᵐ ω ∂P,
      (∑' m : ℕ, ENNReal.ofReal
        |semiDiscreteRoughIntegral φ X Y m ω - dyadicRoughLineIntegral φ X Y m ω|) < ⊤ :=
    ae_lt_top' (AEMeasurable.tsum hae_m) htsum_lt.ne
  filter_upwards [hae_fin,
      tendsto_ae_dyadicRoughLineIntegral hH0 hH1 hX hY hXm hYm hXY hφ hM₀ hM₁ hM₂] with ω hω hD
  have hsum : Summable (fun m : ℕ ↦
      |semiDiscreteRoughIntegral φ X Y m ω - dyadicRoughLineIntegral φ X Y m ω|) := by
    simpa only [ENNReal.toReal_ofReal (abs_nonneg _)] using ENNReal.summable_toReal hω.ne
  have hdiff0 : Tendsto (fun m ↦
      semiDiscreteRoughIntegral φ X Y m ω - dyadicRoughLineIntegral φ X Y m ω) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (by simpa [Real.norm_eq_abs] using hsum.tendsto_atTop_zero)
  simpa only [sub_add_cancel, zero_add] using hdiff0.add hD

/-- For every `p ≥ 1`, the semi-discretized rough line integrals `semiDiscreteRoughIntegral φ X Y m`
converge in `L^p(P)` as `m → ∞` to `roughLineIntegral φ X Y`. -/
theorem tendsto_Lp_semiDiscreteRoughIntegral {H M₀ M₁ M₂ : ℝ} (hH0 : 1 / 4 < H) (hH1 : H < 1 / 2)
    {X Y : ℝ≥0 → Ω → ℝ} (hX : IsFractionalBrownianMotion H X P)
    (hY : IsFractionalBrownianMotion H Y P)
    (hXm : ∀ t : ℝ≥0, Measurable (X t)) (hYm : ∀ t : ℝ≥0, Measurable (Y t))
    (hXY : IndepFun (fun ω (t : ℝ≥0) ↦ X t ω) (fun ω (t : ℝ≥0) ↦ Y t ω) P)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (hM₀ : ∀ y, |φ y| ≤ M₀) (hM₁ : ∀ y, |deriv φ y| ≤ M₁)
    (hM₂ : ∀ y, |deriv (deriv φ) y| ≤ M₂) {p : ℝ} (hp : 1 ≤ p) :
    Tendsto (fun m ↦ ∫ ω,
        |semiDiscreteRoughIntegral φ X Y m ω - roughLineIntegral φ X Y ω| ^ p ∂P)
      atTop (𝓝 0) := by
  have hp0 : 0 < p := by linarith
  have hexp := auxExponents hH0 hH1
  obtain ⟨A, hA, hbound⟩ :=
    lintegral_abs_rpow_semiDiscrete_sub_dyadic hH0 hH1 hX hY hXm hYm hXY hφ hM₀ hM₁ hp0
  set r : ℝ := (2 : ℝ) ^ (-(auxGamma H + H - 1 / 2) * p)
  have hr0 : 0 ≤ r := (Real.rpow_pos_of_pos two_pos _).le
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two
    (mul_neg_of_neg_of_pos (by linarith [hexp.2.2.2.2.1]) hp0)
  have hrough := tendsto_Lp_dyadicRoughLineIntegral hH0 hH1 hX hY hXm hYm hXY hφ hM₀ hM₁ hM₂ hp
  have hd_asm : ∀ m, AEStronglyMeasurable (dyadicRoughLineIntegral φ X Y m) P := fun m ↦ by
    have : dyadicRoughLineIntegral φ X Y m = dyadicBilinearIntegral φ X Y m m :=
      funext (dyadicRoughLineIntegral_def φ X Y m)
    rw [this]
    exact (measurable_dyadicBilinearIntegral hXm hYm hφ.continuous hM₀ m m).aestronglyMeasurable
  have hI_asm : AEStronglyMeasurable (roughLineIntegral φ X Y) P :=
    aestronglyMeasurable_of_tendsto_ae atTop hd_asm
      (tendsto_ae_dyadicRoughLineIntegral hH0 hH1 hX hY hXm hYm hXY hφ hM₀ hM₁ hM₂)
  have hs_asm : ∀ m, AEStronglyMeasurable (semiDiscreteRoughIntegral φ X Y m) P := fun m ↦
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun n ↦
        (measurable_dyadicBilinearIntegral hXm hYm hφ.continuous hM₀ m n).aestronglyMeasurable)
      (tendsto_ae_dyadicBilinearIntegral hH0 hH1 hX hY hXm hYm hXY hφ hM₀ hM₁ m)
  have hS_int : ∀ m : ℕ, Integrable
      (fun ω ↦ |semiDiscreteRoughIntegral φ X Y m ω - dyadicRoughLineIntegral φ X Y m ω| ^ p) P :=
    fun m ↦ by
      refine ⟨(Real.continuous_rpow_const hp0.le).comp_aestronglyMeasurable
        (continuous_abs.comp_aestronglyMeasurable ((hs_asm m).sub (hd_asm m))), ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)]
      exact (hbound m).trans_lt ENNReal.ofReal_lt_top
  have hD_int : ∀ m : ℕ, Integrable
      (fun ω ↦ |dyadicRoughLineIntegral φ X Y m ω - roughLineIntegral φ X Y ω| ^ p) P :=
    fun m ↦ by
      have hDm_int : Integrable (fun ω ↦ |dyadicRoughLineIntegral φ X Y m ω| ^ p) P := by
        have h := (integral_abs_rpow_dyadicStepSum (pos_of_quarter_lt hH0) hH1 hX hY hXm hYm hXY m
          (measurable_cellAvgCoeff hφ.continuous hM₀ m m) hp0
          (integrable_norm_rpow_dyadicStep_cellAvg hH0 hH1 hX hXm hφ hM₀ hM₁ m m hp0)).1
        simpa only [dyadicRoughLineIntegral_def, dyadicBilinearIntegral_def, cellAvgCoeff] using h
      refine ((hDm_int.add hrough.1).const_mul ((2 : ℝ) ^ p)).mono'
        ((Real.continuous_rpow_const hp0.le).comp_aestronglyMeasurable
          (continuous_abs.comp_aestronglyMeasurable ((hd_asm m).sub hI_asm)))
        (.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
      have h1 := abs_add_rpow_le hp0
        (dyadicRoughLineIntegral φ X Y m ω) (-roughLineIntegral φ X Y ω)
      rw [← sub_eq_add_neg, abs_neg] at h1
      exact h1
  have hlim_rhs : Tendsto (fun m ↦ (2 : ℝ) ^ p *
      (A * r ^ m + ∫ ω, |dyadicRoughLineIntegral φ X Y m ω - roughLineIntegral φ X Y ω| ^ p ∂P))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun m ↦ A * r ^ m) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul A
    simpa using (h1.add hrough.2).const_mul ((2 : ℝ) ^ p)
  refine squeeze_zero (fun m ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
    (fun m ↦ ?_) hlim_rhs
  have hSD_le : ∫ ω, |semiDiscreteRoughIntegral φ X Y m ω -
        dyadicRoughLineIntegral φ X Y m ω| ^ p ∂P ≤ A * r ^ m := by
    have hof := hbound m
    rw [← ofReal_integral_eq_lintegral_ofReal (hS_int m)
      (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)] at hof
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hof
  have hSI_int : Integrable (fun ω ↦
      |semiDiscreteRoughIntegral φ X Y m ω - roughLineIntegral φ X Y ω| ^ p) P := by
    refine (((hS_int m).add (hD_int m)).const_mul ((2 : ℝ) ^ p)).mono'
      ((Real.continuous_rpow_const hp0.le).comp_aestronglyMeasurable
        (continuous_abs.comp_aestronglyMeasurable ((hs_asm m).sub hI_asm)))
      (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
    have hEq : semiDiscreteRoughIntegral φ X Y m ω - roughLineIntegral φ X Y ω =
        (semiDiscreteRoughIntegral φ X Y m ω - dyadicRoughLineIntegral φ X Y m ω) +
        (dyadicRoughLineIntegral φ X Y m ω - roughLineIntegral φ X Y ω) := by ring
    rw [hEq]; exact abs_add_rpow_le hp0 _ _
  calc ∫ ω, |semiDiscreteRoughIntegral φ X Y m ω - roughLineIntegral φ X Y ω| ^ p ∂P
      ≤ ∫ ω, (2 : ℝ) ^ p *
          (|semiDiscreteRoughIntegral φ X Y m ω - dyadicRoughLineIntegral φ X Y m ω| ^ p +
           |dyadicRoughLineIntegral φ X Y m ω - roughLineIntegral φ X Y ω| ^ p) ∂P := by
        refine integral_mono hSI_int (((hS_int m).add (hD_int m)).const_mul _) fun ω ↦ ?_
        have hEq : semiDiscreteRoughIntegral φ X Y m ω - roughLineIntegral φ X Y ω =
            (semiDiscreteRoughIntegral φ X Y m ω - dyadicRoughLineIntegral φ X Y m ω) +
            (dyadicRoughLineIntegral φ X Y m ω - roughLineIntegral φ X Y ω) := by ring
        rw [hEq]; exact abs_add_rpow_le hp0 _ _
    _ = (2 : ℝ) ^ p * (∫ ω, |semiDiscreteRoughIntegral φ X Y m ω -
            dyadicRoughLineIntegral φ X Y m ω| ^ p ∂P +
          ∫ ω, |dyadicRoughLineIntegral φ X Y m ω - roughLineIntegral φ X Y ω| ^ p ∂P) := by
        rw [integral_const_mul, integral_add (hS_int m) (hD_int m)]
    _ ≤ (2 : ℝ) ^ p * (A * r ^ m +
          ∫ ω, |dyadicRoughLineIntegral φ X Y m ω - roughLineIntegral φ X Y ω| ^ p ∂P) := by
        gcongr

end Convergence

end Papers.arxiv_2206_12161
