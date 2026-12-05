module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Nikolaev, "Borel Summability for
   Nonlinear Differential Systems on Characteristic Domains", arXiv:2201.04526 (v4),
   https://arxiv.org/abs/2201.04526. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Asymptotics.GevreyBorel.BorelDisc
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence
import PaperLib.Analysis.Asymptotics.GevreyBorel.LaplaceGevrey
import PaperLib.Analysis.Asymptotics.GevreyBorel.NevanlinnaSokal
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Complex.UniformLimit

/-!
# Parametric Uniform Gevrey-1 Expansions and Nevanlinna Uniqueness

Formalizes Section 1.2 of `arXiv:2201.04526v4` (`project.tex`, lines 281–314):

- Definition 4: `HasUniformGevrey1Param` and
  `HasUniformGevrey1Expansion`, together with closure, coordinatewise (`pi_coord`,
  `hasUniformGevrey1Param_pi`), precomposition (`comp_left`), differentiation, and
  coefficient-holomorphy API.
- Theorem 1 (, Nevanlinna's uniqueness theorem): `nevanlinna_uniqueness_zero`,
  `nevanlinna_uniqueness`, `nevanlinna_uniqueness_germ`, `nevanlinna_uniqueness_param`, and
  `nevanlinna_uniqueness_param_prod`.
- Uniform parametric Laplace-to-Gevrey-1 resummation (`hasUniformGevrey1Param_laplaceTransformDir`).
-/

public section

open Asymptotics Filter MeasureTheory Metric Set Topology
open scoped BigOperators Complex

namespace Papers.arxiv_2201_04526

open Finset (range sum_congr sum_nonneg sum_add_distrib sum_range_succ sum_range_succ'
  sum_eq_zero sum_eq_single)
open Complex (ofReal_zero ofReal_one real_smul norm_real norm_natCast)
open Real (exp)

section UniformGevreyParam

/-- Definition 4 (, `project.tex:287-303`): a parametric function
`f : ℂ → ℂ → E` admits `∑ k, h ^ k • c k x` as a uniform Gevrey-$1$ asymptotic expansion on
`U ×ˢ S` if `‖f x h - ∑ k < n, h ^ k • c k x‖ ≤ C M^n n! ‖h‖^n` holds with constants
`C > 0`, `M > 0` independent of `(x, h) ∈ U ×ˢ S` and `n : ℕ`. -/
def HasUniformGevrey1Param {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (U S : Set ℂ) (f : ℂ → ℂ → E) (c : ℕ → ℂ → E) : Prop :=
  ∃ C > 0, ∃ M > 0, ∀ n : ℕ, ∀ x ∈ U, ∀ h ∈ S,
    ‖f x h - ∑ k ∈ range n, h ^ k • c k x‖ ≤ C * M ^ n * (n.factorial : ℝ) * ‖h‖ ^ n

/-- Definitional unfolding of `HasUniformGevrey1Param`. -/
theorem hasUniformGevrey1Param_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (U S : Set ℂ) (f : ℂ → ℂ → E) (c : ℕ → ℂ → E) :
    HasUniformGevrey1Param U S f c =
      (∃ C > 0, ∃ M > 0, ∀ n : ℕ, ∀ x ∈ U, ∀ h ∈ S,
        ‖f x h - ∑ k ∈ range n, h ^ k • c k x‖ ≤ C * M ^ n * (n.factorial : ℝ) * ‖h‖ ^ n) := by
  rfl

@[simp, grind =]
theorem hasUniformGevrey1Param_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U S : Set ℂ} {f : ℂ → ℂ → E} {c : ℕ → ℂ → E} :
    HasUniformGevrey1Param U S f c ↔
      ∃ C > 0, ∃ M > 0, ∀ n : ℕ, ∀ x ∈ U, ∀ h ∈ S,
        ‖f x h - ∑ k ∈ range n, h ^ k • c k x‖ ≤ C * M ^ n * (n.factorial : ℝ) * ‖h‖ ^ n :=
  Iff.rfl

theorem HasUniformGevrey1Param.mono {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U U' S S' : Set ℂ} {f : ℂ → ℂ → E} {c : ℕ → ℂ → E}
    (hf : HasUniformGevrey1Param U S f c) (hU : U' ⊆ U) (hS : S' ⊆ S) :
    HasUniformGevrey1Param U' S' f c :=
  let ⟨C, hC, M, hM, hb⟩ := hf
  ⟨C, hC, M, hM, fun n x hx h hh ↦ hb n x (hU hx) h (hS hh)⟩

theorem HasUniformGevrey1Param.hasUniformGevrey1On {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {U S : Set ℂ} {f : ℂ → ℂ → E} {c : ℕ → ℂ → E}
    (hf : HasUniformGevrey1Param U S f c) {x : ℂ} (hx : x ∈ U) :
    HasUniformGevrey1On S (f x) (fun k ↦ c k x) :=
  let ⟨C, hC, M, hM, hb⟩ := hf
  hasUniformGevrey1On_iff.mpr ⟨C, hC, M, hM, fun n h hh ↦ hb n x hx h hh⟩

theorem HasUniformGevrey1Param.zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (U S : Set ℂ) : HasUniformGevrey1Param U S (0 : ℂ → ℂ → E) 0 :=
  ⟨1, one_pos, 1, one_pos, fun n _ _ h _ ↦ by
    simp only [Pi.zero_apply, smul_zero, Finset.sum_const_zero, sub_self, norm_zero, one_pow,
      mul_one, one_mul]
    positivity⟩

theorem HasUniformGevrey1Param.of_indep {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U S : Set ℂ} {g : ℂ → E} {B : ℝ} (hg : ∀ x ∈ U, ‖g x‖ ≤ B) :
    HasUniformGevrey1Param U S (fun x _ ↦ g x) (fun k x ↦ if k = 0 then g x else 0) := by
  refine ⟨max B 0 + 1, by positivity, 1, one_pos, fun n x hx h _ ↦ ?_⟩
  rcases n with _ | m
  · simpa using (hg x hx).trans (by linarith [le_max_left B 0])
  · have hs : ∑ k ∈ range (m + 1), h ^ k • (if k = 0 then g x else (0 : E)) = g x := by
      rw [sum_range_succ']; simp
    rw [hs, sub_self, norm_zero]; positivity

theorem HasUniformGevrey1Param.add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U S : Set ℂ} {f g : ℂ → ℂ → E} {c d : ℕ → ℂ → E}
    (hf : HasUniformGevrey1Param U S f c) (hg : HasUniformGevrey1Param U S g d) :
    HasUniformGevrey1Param U S (fun x h ↦ f x h + g x h) (fun k x ↦ c k x + d k x) := by
  obtain ⟨C₁, _, M₁, hM₁, hb₁⟩ := hf; obtain ⟨C₂, _, M₂, _, hb₂⟩ := hg
  refine ⟨C₁ + C₂, by positivity, max M₁ M₂, lt_max_of_lt_left hM₁, fun n x hx h hh ↦ ?_⟩
  rw [show f x h + g x h - ∑ k ∈ range n, h ^ k • (c k x + d k x) =
    (f x h - ∑ k ∈ range n, h ^ k • c k x) + (g x h - ∑ k ∈ range n, h ^ k • d k x) by
    simp only [smul_add, sum_add_distrib]; abel]
  calc _ ≤ _ + _ := norm_add_le _ _
    _ ≤ C₁ * M₁ ^ n * n.factorial * ‖h‖ ^ n + C₂ * M₂ ^ n * n.factorial * ‖h‖ ^ n :=
        add_le_add (hb₁ n x hx h hh) (hb₂ n x hx h hh)
    _ ≤ C₁ * (max M₁ M₂) ^ n * n.factorial * ‖h‖ ^ n +
          C₂ * (max M₁ M₂) ^ n * n.factorial * ‖h‖ ^ n := by
        gcongr; exacts [le_max_left _ _, le_max_right _ _]
    _ = (C₁ + C₂) * (max M₁ M₂) ^ n * n.factorial * ‖h‖ ^ n := by ring

theorem HasUniformGevrey1Param.clm_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {U S : Set ℂ} {T : ℂ → E →L[ℂ] F} {B : ℝ}
    (hT : ∀ x ∈ U, ‖T x‖ ≤ B) {f : ℂ → ℂ → E} {c : ℕ → ℂ → E}
    (hf : HasUniformGevrey1Param U S f c) :
    HasUniformGevrey1Param U S (fun x h ↦ T x (f x h)) (fun k x ↦ T x (c k x)) := by
  obtain ⟨C, hC, M, hM, hb⟩ := hf
  refine ⟨(max B 0 + 1) * C, by positivity, M, hM, fun n x hx h hh ↦ ?_⟩
  rw [show T x (f x h) - ∑ k ∈ range n, h ^ k • T x (c k x) =
      T x (f x h - ∑ k ∈ range n, h ^ k • c k x) by
    rw [map_sub, map_sum]; congr 1; exact sum_congr rfl fun _ _ ↦ ((T x).map_smul _ _).symm]
  have hB : ‖T x‖ ≤ max B 0 + 1 := (hT x hx).trans ((le_max_left B 0).trans (by linarith))
  exact ((T x).le_opNorm _).trans ((mul_le_mul hB (hb n x hx h hh) (norm_nonneg _)
    (by positivity)).trans_eq (by ring))

theorem HasUniformGevrey1Param.const_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U S : Set ℂ} (a : ℂ) {f : ℂ → ℂ → E} {c : ℕ → ℂ → E}
    (hf : HasUniformGevrey1Param U S f c) :
    HasUniformGevrey1Param U S (fun x h ↦ a • f x h) (fun k x ↦ a • c k x) :=
  hf.clm_apply (T := fun _ ↦ a • ContinuousLinearMap.id ℂ E) (B := ‖a‖) fun _ _ ↦
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) fun v ↦ by
      simp only [smul_apply, ContinuousLinearMap.id_apply, norm_smul, le_rfl]

theorem HasUniformGevrey1Param.sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U S : Set ℂ} {f g : ℂ → ℂ → E} {c d : ℕ → ℂ → E}
    (hf : HasUniformGevrey1Param U S f c) (hg : HasUniformGevrey1Param U S g d) :
    HasUniformGevrey1Param U S (fun x h ↦ f x h - g x h) (fun k x ↦ c k x - d k x) := by
  simpa [sub_eq_add_neg] using hf.add (hg.const_smul (-1))

theorem HasUniformGevrey1Param.scalar_smul_of_norm_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {U S : Set ℂ} {a : ℂ → ℂ} {B : ℝ} (ha : ∀ x ∈ U, ‖a x‖ ≤ B)
    {f : ℂ → ℂ → E} {c : ℕ → ℂ → E} (hf : HasUniformGevrey1Param U S f c) :
    HasUniformGevrey1Param U S (fun x h ↦ a x • f x h) (fun k x ↦ a x • c k x) :=
  hf.clm_apply (T := fun x ↦ a x • ContinuousLinearMap.id ℂ E) (B := B) fun x hx ↦
    ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg (a x)).trans (ha x hx)) fun v ↦ by
      simp only [smul_apply, ContinuousLinearMap.id_apply, norm_smul]
      exact mul_le_mul_of_nonneg_right (ha x hx) (norm_nonneg v)

theorem HasUniformGevrey1Param.id_smul_of_norm_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {U S : Set ℂ} {R : ℝ} (hR : ∀ h ∈ S, ‖h‖ ≤ R)
    {f : ℂ → ℂ → E} {c : ℕ → ℂ → E} (hf : HasUniformGevrey1Param U S f c) :
    HasUniformGevrey1Param U S (fun x h ↦ h • f x h)
      (fun k x ↦ if k = 0 then 0 else c (k - 1) x) := by
  obtain ⟨C, hC, M, hM, hb⟩ := hf
  refine ⟨C * max R 0 + C / M + 1, by positivity, M, hM, fun n x hx h hh ↦ ?_⟩
  rcases n with _ | m
  · have hdiv : 0 < C / M := div_pos hC hM
    have hmul : ‖h‖ * ‖f x h‖ ≤ max R 0 * C :=
      mul_le_mul ((hR h hh).trans (le_max_left R 0)) (by simpa using hb 0 x hx h hh)
        (norm_nonneg _) (le_max_right R 0)
    simpa only [Finset.range_zero, Finset.sum_empty, sub_zero, norm_smul, pow_zero,
      Nat.factorial_zero, Nat.cast_one, mul_one, one_mul] using hmul.trans (by linarith)
  · have hs : ∑ k ∈ range (m + 1), h ^ k • (if k = 0 then (0 : E) else c (k - 1) x) =
        h • ∑ j ∈ range m, h ^ j • c j x := by
      rw [sum_range_succ']
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, add_tsub_cancel_right,
        pow_zero, smul_zero, add_zero, Finset.smul_sum]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [smul_smul, pow_succ']
    have hfac : (m.factorial : ℝ) ≤ ((m + 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (Nat.le_succ m)
    rw [hs, ← smul_sub, norm_smul]
    calc ‖h‖ * ‖f x h - ∑ j ∈ range m, h ^ j • c j x‖
        ≤ ‖h‖ * (C * M ^ m * m.factorial * ‖h‖ ^ m) :=
          mul_le_mul_of_nonneg_left (hb m x hx h hh) (norm_nonneg h)
      _ = (C / M) * M ^ (m + 1) * m.factorial * ‖h‖ ^ (m + 1) := by
          rw [pow_succ M, pow_succ ‖h‖]; field_simp [hM.ne']
      _ ≤ (C * max R 0 + C / M + 1) * M ^ (m + 1) * (m + 1).factorial * ‖h‖ ^ (m + 1) := by
          gcongr; linarith [mul_nonneg hC.le (le_max_right R 0)]

theorem HasUniformGevrey1Param.id_smul_borelDisc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {U : Set ℂ} {θ R : ℝ} (hR : 0 < R) {f : ℂ → ℂ → E} {c : ℕ → ℂ → E}
    (hf : HasUniformGevrey1Param U (borelDisc θ R) f c) :
    HasUniformGevrey1Param U (borelDisc θ R) (fun x h ↦ h • f x h)
      (fun k x ↦ if k = 0 then 0 else c (k - 1) x) :=
  hf.id_smul_of_norm_le fun _ hh ↦ (norm_lt_of_mem_borelDisc hR hh).le

theorem HasUniformGevrey1Param.shift_div_id {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U S : Set ℂ} (hS0 : ∀ h ∈ S, h ≠ 0) {f : ℂ → ℂ → E} {c : ℕ → ℂ → E}
    (hc0 : ∀ x ∈ U, c 0 x = 0) (hf : HasUniformGevrey1Param U S f c) :
    HasUniformGevrey1Param U S (fun x h ↦ h⁻¹ • f x h) (fun k x ↦ c (k + 1) x) := by
  obtain ⟨C, _, M, hM, hb⟩ := hf
  refine ⟨C * M, by positivity, 2 * M, by positivity, fun n x hx h hh ↦ ?_⟩
  have hh0 : h ≠ 0 := hS0 h hh
  have hs : h⁻¹ • (f x h - ∑ k ∈ range (n + 1), h ^ k • c k x) =
      h⁻¹ • f x h - ∑ k ∈ range n, h ^ k • c (k + 1) x := by
    rw [smul_sub, sum_range_succ', pow_zero, one_smul, hc0 x hx, add_zero, Finset.smul_sum]
    congr 1; refine sum_congr rfl fun k _ ↦ ?_
    rw [smul_smul, pow_succ', ← mul_assoc, inv_mul_cancel₀ hh0, one_mul]
  have h2n : ((n + 1 : ℕ) : ℝ) ≤ 2 ^ n := by exact_mod_cast Nat.succ_le_of_lt Nat.lt_two_pow_self
  rw [← hs, norm_smul, norm_inv]
  calc ‖h‖⁻¹ * ‖f x h - ∑ k ∈ range (n + 1), h ^ k • c k x‖
      ≤ ‖h‖⁻¹ * (C * M ^ (n + 1) * (n + 1).factorial * ‖h‖ ^ (n + 1)) :=
        mul_le_mul_of_nonneg_left (hb (n + 1) x hx h hh) (by positivity)
    _ = (C * M) * M ^ n * (((n + 1 : ℕ) : ℝ) * n.factorial) * ‖h‖ ^ n := by
        rw [Nat.factorial_succ, Nat.cast_mul, pow_succ M, pow_succ ‖h‖]
        field_simp [norm_ne_zero_iff.mpr hh0]
    _ ≤ (C * M) * M ^ n * (2 ^ n * n.factorial) * ‖h‖ ^ n := by gcongr
    _ = (C * M) * (2 * M) ^ n * n.factorial * ‖h‖ ^ n := by rw [mul_pow]; ring

theorem HasUniformGevrey1Param.unique_coeff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U S : Set ℂ} (hS : (0 : ℂ) ∈ closure (S \ {0})) {f : ℂ → ℂ → E} {c d : ℕ → ℂ → E}
    (hc : HasUniformGevrey1Param U S f c) (hd : HasUniformGevrey1Param U S f d)
    {k : ℕ} {x : ℂ} (hx : x ∈ U) : c k x = d k x :=
  congrFun ((hc.hasUniformGevrey1On hx).unique_coeff hS (hd.hasUniformGevrey1On hx)) k

theorem HasUniformGevrey1Param.eqOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {U : Set ℂ} {θ d : ℝ} (hd : 0 < d) {f g : ℂ → ℂ → E} {c : ℕ → ℂ → E}
    (hf_diff : ∀ x ∈ U, DifferentiableOn ℂ (f x) (borelDisc θ d))
    (hg_diff : ∀ x ∈ U, DifferentiableOn ℂ (g x) (borelDisc θ d))
    (hf : HasUniformGevrey1Param U (borelDisc θ d) f c)
    (hg : HasUniformGevrey1Param U (borelDisc θ d) g c)
    {x : ℂ} (hx : x ∈ U) {h : ℂ} (hh : h ∈ borelDisc θ d) : f x h = g x h :=
  eqOn_of_hasUniformGevrey1On_borelDisc hd (hf_diff x hx) (hg_diff x hx)
    (hf.hasUniformGevrey1On hx) (hg.hasUniformGevrey1On hx) hh

theorem HasUniformGevrey1Param.differentiableOn_coeff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {U : Set ℂ} (hU : IsOpen U) {θ d : ℝ} (hd : 0 < d)
    {f : ℂ → ℂ → E} {c : ℕ → ℂ → E}
    (hf_diff : DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ f p.1 p.2) (U ×ˢ borelDisc θ d))
    (hf : HasUniformGevrey1Param U (borelDisc θ d) f c) (k : ℕ) :
    DifferentiableOn ℂ (c k) U := by
  obtain ⟨C, _, M, _, hb⟩ := hf
  induction k using Nat.strong_induction_on with | ind k ih =>
  let r : ℕ → ℝ := fun m ↦ min (d / 2) 1 / ((m + 1 : ℕ) : ℝ)
  let z : ℕ → ℂ := fun m ↦ (r m : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hr_pos (m : ℕ) : 0 < r m :=
    div_pos (lt_min (half_pos hd) zero_lt_one) (Nat.cast_pos.mpr (Nat.succ_pos m))
  have hz_mem (m : ℕ) : z m ∈ borelDisc θ d := by
    refine mem_borelDisc_rotate_iff.mpr (mem_borelDisc_iff.mpr ⟨?_, ?_⟩)
    · rw [← mul_assoc, mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add, neg_add_cancel,
        Complex.exp_zero, mul_one]; exact Complex.ofReal_ne_zero.mpr (hr_pos m).ne'
    · rw [← mul_assoc, mul_comm (Complex.exp _), mul_assoc, ← Complex.exp_add, neg_add_cancel,
        Complex.exp_zero, mul_one]; simp only [ofReal_zero, zero_mul, Complex.exp_zero, one_div,
        ← Complex.ofReal_inv, Complex.ofReal_re]
      refine inv_strictAnti₀ (hr_pos m) ((div_le_self (lt_min (half_pos hd) zero_lt_one).le
        (Nat.one_le_cast.mpr (Nat.succ_pos m))).trans_lt ((min_le_left _ _).trans_lt
        (half_lt_self hd)))
  have hz_norm (m : ℕ) : ‖z m‖ = r m := by
    simp [z, Real.norm_of_nonneg (hr_pos m).le]
  have hq : TendstoUniformlyOn (fun m x ↦ (z m ^ k)⁻¹ •
      (f x (z m) - ∑ j ∈ range k, z m ^ j • c j x)) (c k) atTop U := by
    refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ Filter.Eventually.mono
      ((by simpa [r] using tendsto_const_nhds.mul (tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))) :
        Tendsto (fun m : ℕ ↦ (C * M ^ (k + 1) * ((k + 1).factorial : ℝ)) * r m) atTop (𝓝 0)
        ).eventually (gt_mem_nhds hε)) fun m hm x hx ↦ ?_
    rw [dist_comm, dist_eq_norm, show (z m ^ k)⁻¹ • (f x (z m) - ∑ j ∈ range k, z m ^ j • c j x)
        - c k x = (z m ^ k)⁻¹ • (f x (z m) - ∑ j ∈ range (k + 1), z m ^ j • c j x) by
      symm; rw [sum_range_succ, ← sub_sub, smul_sub, smul_smul,
        inv_mul_cancel₀ (pow_ne_zero _ (norm_pos_iff.mp ((hz_norm m).symm ▸ hr_pos m))),
        one_smul], norm_smul, norm_inv, norm_pow, hz_norm]
    have hrem := hb (k + 1) x hx (z m) (hz_mem m); rw [hz_norm] at hrem
    refine (mul_le_mul_of_nonneg_left hrem (by positivity)).trans_lt ?_
    rw [pow_succ (r m) k]; exact (le_of_eq (by field_simp [(hr_pos m).ne'])).trans_lt hm
  exact hq.differentiableOn (Eventually.of_forall fun m ↦ (((hf_diff.comp
    (differentiable_id.prodMk (differentiable_const (z m))).differentiableOn
    fun x hx ↦ ⟨hx, hz_mem m⟩).sub (DifferentiableOn.fun_sum fun j hj ↦
    (ih j (Finset.mem_range.mp hj)).const_smul (z m ^ j))).const_smul (z m ^ k)⁻¹)) hU

theorem HasUniformGevrey1Param.deriv_x {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {U V : Set ℂ} (hU : IsOpen U) {θ d δ : ℝ} (hd : 0 < d) (hδ : 0 < δ)
    (hVU : ∀ x ∈ V, Metric.ball x δ ⊆ U) {f : ℂ → ℂ → E} {c : ℕ → ℂ → E}
    (hf_diff : DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ f p.1 p.2) (U ×ˢ borelDisc θ d))
    (hf : HasUniformGevrey1Param U (borelDisc θ d) f c) :
    HasUniformGevrey1Param V (borelDisc θ d)
      (fun x h ↦ deriv (fun u ↦ f u h) x) (fun k x ↦ deriv (c k) x) := by
  have hc_diff := hf.differentiableOn_coeff hU hd hf_diff
  obtain ⟨C, hC, M, hM, hb⟩ := hf
  refine ⟨2 * C / δ, by positivity, M, hM, fun n x hx h hh ↦ ?_⟩
  let g : ℂ → E := fun u ↦ f u h - ∑ k ∈ range n, h ^ k • c k u
  have hg_diff : DifferentiableOn ℂ g (ball x δ) :=
    ((hf_diff.comp (differentiable_id.prodMk (differentiable_const h)).differentiableOn
      fun u hu ↦ ⟨hVU x hx hu, hh⟩).sub (DifferentiableOn.fun_sum fun k _ ↦
      ((hc_diff k).mono (hVU x hx)).const_smul (h ^ k)))
  have hg_deriv : deriv g x = deriv (fun u ↦ f u h) x - ∑ k ∈ range n, h ^ k • deriv (c k) x := by
    have hf_at : DifferentiableAt ℂ (fun u ↦ f u h) x :=
      (hf_diff.comp (differentiable_id.prodMk (differentiable_const h)).differentiableOn
        fun u hu ↦ ⟨hu, hh⟩).differentiableAt (hU.mem_nhds (hVU x hx (mem_ball_self hδ)))
    have hsum_at : DifferentiableAt ℂ (fun u ↦ ∑ k ∈ range n, h ^ k • c k u) x :=
      DifferentiableAt.fun_sum fun k _ ↦
        ((hc_diff k).differentiableAt (hU.mem_nhds (hVU x hx (mem_ball_self hδ)))).const_smul _
    have hds : deriv (fun u ↦ ∑ k ∈ range n, h ^ k • c k u) x =
        ∑ k ∈ range n, h ^ k • deriv (c k) x := by
      have hhas : HasDerivAt (fun u ↦ ∑ k ∈ range n, h ^ k • c k u)
          (∑ k ∈ range n, h ^ k • deriv (c k) x) x :=
        HasDerivAt.fun_sum fun k _ ↦ (((hc_diff k).differentiableAt
          (hU.mem_nhds (hVU x hx (mem_ball_self hδ)))).hasDerivAt).const_smul (h ^ k)
      exact hhas.deriv
    exact (hf_at.hasDerivAt.sub hsum_at.hasDerivAt).deriv.trans (by rw [hds])
  have hfc := TauCeti.norm_fderiv_le_of_forall_mem_ball_norm_le hg_diff hδ
    fun u hu ↦ hb n u (hVU x hx hu) h hh
  rw [← norm_deriv_eq_norm_fderiv, hg_deriv] at hfc
  exact hfc.trans_eq (by ring)

theorem HasUniformGevrey1Param.comp_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U U' S : Set ℂ} {Ψ : ℂ → ℂ} (hΨ : MapsTo Ψ U' U)
    {f : ℂ → ℂ → E} {c : ℕ → ℂ → E} (hf : HasUniformGevrey1Param U S f c) :
    HasUniformGevrey1Param U' S (fun x h ↦ f (Ψ x) h) (fun k x ↦ c k (Ψ x)) :=
  let ⟨C, hC, M, hM, hb⟩ := hf
  ⟨C, hC, M, hM, fun n x hx h hh ↦ hb n (Ψ x) (hΨ hx) h hh⟩

theorem HasUniformGevrey1Param.pi_coord {N : ℕ} {U S : Set ℂ}
    {f : ℂ → ℂ → Fin N → ℂ} {c : ℕ → ℂ → Fin N → ℂ}
    (hf : HasUniformGevrey1Param U S f c) (i : Fin N) :
    HasUniformGevrey1Param U S (fun x h ↦ f x h i) (fun k x ↦ c k x i) := by
  obtain ⟨C, hC, M, hM, hb⟩ := hf
  refine ⟨C, hC, M, hM, fun n x hx h hh ↦ ?_⟩
  have hcoord : f x h i - ∑ k ∈ range n, h ^ k • c k x i =
      (f x h - ∑ k ∈ range n, h ^ k • c k x) i := by
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply]
  rw [hcoord]
  exact (norm_le_pi_norm _ i).trans (hb n x hx h hh)

theorem hasUniformGevrey1Param_pi {N : ℕ} {U S : Set ℂ}
    {f : ℂ → ℂ → Fin N → ℂ} {c : ℕ → ℂ → Fin N → ℂ} :
    HasUniformGevrey1Param U S f c ↔
      ∀ i : Fin N, HasUniformGevrey1Param U S (fun x h ↦ f x h i) (fun k x ↦ c k x i) := by
  refine ⟨fun hf i ↦ hf.pi_coord i, fun h ↦ ?_⟩
  choose C_i hC_i M_i hM_i hb_i using h
  let C : ℝ := 1 + ∑ i : Fin N, C_i i
  let M : ℝ := 1 + ∑ i : Fin N, M_i i
  have hC_pos : 0 < C := by
    have hsum : 0 ≤ ∑ i : Fin N, C_i i := sum_nonneg fun i _ ↦ (hC_i i).le
    linarith
  have hM_pos : 0 < M := by
    have hsum : 0 ≤ ∑ i : Fin N, M_i i := sum_nonneg fun i _ ↦ (hM_i i).le
    linarith
  refine ⟨C, hC_pos, M, hM_pos, fun n x hx h hh ↦ ?_⟩
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  have hcoord : (f x h - ∑ k ∈ range n, h ^ k • c k x) i =
      f x h i - ∑ k ∈ range n, h ^ k • c k x i := by
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply]
  rw [hcoord]
  have hCi_le : C_i i ≤ C := by
    have h1 : C_i i ≤ ∑ j : Fin N, C_i j :=
      Finset.single_le_sum (fun j _ ↦ (hC_i j).le) (Finset.mem_univ i)
    dsimp [C]; linarith
  have hMi_le : M_i i ≤ M := by
    have h1 : M_i i ≤ ∑ j : Fin N, M_i j :=
      Finset.single_le_sum (fun j _ ↦ (hM_i j).le) (Finset.mem_univ i)
    dsimp [M]; linarith
  have hpow : C_i i * M_i i ^ n ≤ C * M ^ n :=
    mul_le_mul hCi_le (pow_le_pow_left₀ (hM_i i).le hMi_le n) (pow_nonneg (hM_i i).le n)
      hC_pos.le
  exact (hb_i i n x hx h hh).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg _))
      (pow_nonneg (norm_nonneg h) n))

/-- Full Definition 4 (, `project.tex:287-303`) predicate combining joint
holomorphy of `f` on `U ×ˢ S`, coefficient holomorphy on `U`, and `HasUniformGevrey1Param`. -/
@[expose]
def HasUniformGevrey1Expansion {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (U S : Set ℂ) (f : ℂ → ℂ → E) (c : ℕ → ℂ → E) : Prop :=
  DifferentiableOn ℂ (Function.uncurry f) (U ×ˢ S) ∧
    (∀ k, DifferentiableOn ℂ (c k) U) ∧ HasUniformGevrey1Param U S f c

@[simp, grind =]
theorem hasUniformGevrey1Expansion_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U S : Set ℂ} {f : ℂ → ℂ → E} {c : ℕ → ℂ → E} :
    HasUniformGevrey1Expansion U S f c ↔
      DifferentiableOn ℂ (Function.uncurry f) (U ×ˢ S) ∧
        (∀ k, DifferentiableOn ℂ (c k) U) ∧ HasUniformGevrey1Param U S f c :=
  Iff.rfl

theorem HasUniformGevrey1Expansion.mono {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U U' S S' : Set ℂ} {f : ℂ → ℂ → E} {c : ℕ → ℂ → E}
    (hf : HasUniformGevrey1Expansion U S f c) (hU : U' ⊆ U) (hS : S' ⊆ S) :
    HasUniformGevrey1Expansion U' S' f c :=
  ⟨hf.1.mono (Set.prod_mono hU hS), fun k ↦ (hf.2.1 k).mono hU, hf.2.2.mono hU hS⟩

theorem HasUniformGevrey1Expansion.of_borelDisc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {U : Set ℂ} (hU : IsOpen U) {θ d : ℝ} (hd : 0 < d)
    {f : ℂ → ℂ → E} {c : ℕ → ℂ → E}
    (hf_diff : DifferentiableOn ℂ (Function.uncurry f) (U ×ˢ borelDisc θ d))
    (hf_gev : HasUniformGevrey1Param U (borelDisc θ d) f c) :
    HasUniformGevrey1Expansion U (borelDisc θ d) f c :=
  ⟨hf_diff, hf_gev.differentiableOn_coeff hU hd hf_diff, hf_gev⟩

end UniformGevreyParam

section NevanlinnaUniqueness

/-- **Nevanlinna's Uniqueness Theorem, zero case** (Theorem 1, ,
`project.tex:308-312`): a holomorphic function on `borelDisc θ r` (`r > 0`) with zero uniform
Gevrey-$1$ asymptotic expansion vanishes identically on `borelDisc θ r`. -/
theorem nevanlinna_uniqueness_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {θ r : ℝ} (hr : 0 < r) {f : ℂ → E}
    (hf_diff : DifferentiableOn ℂ f (borelDisc θ r))
    (hf_zero : HasUniformGevrey1On (borelDisc θ r) f 0) :
    Set.EqOn f 0 (borelDisc θ r) :=
  eqOn_zero_of_hasUniformGevrey1On_borelDisc hr hf_diff hf_zero

/-- **Nevanlinna's Uniqueness Theorem** (Theorem 1, ,
`project.tex:308-312`): two holomorphic functions on `borelDisc θ r` (`r > 0`) sharing the same
uniform Gevrey-$1$ asymptotic expansion coincide on `borelDisc θ r`. -/
theorem nevanlinna_uniqueness {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {θ r : ℝ} (hr : 0 < r) {f g : ℂ → E} {c : ℕ → E}
    (hf_diff : DifferentiableOn ℂ f (borelDisc θ r))
    (hg_diff : DifferentiableOn ℂ g (borelDisc θ r))
    (hfc : HasUniformGevrey1On (borelDisc θ r) f c)
    (hgc : HasUniformGevrey1On (borelDisc θ r) g c) :
    Set.EqOn f g (borelDisc θ r) :=
  eqOn_of_hasUniformGevrey1On_borelDisc hr hf_diff hg_diff hfc hgc

/-- Germ-level injectivity in Theorem 1: holomorphic functions on
`borelDisc θ r₁` and `borelDisc θ r₂` sharing the same uniform Gevrey-$1$ expansion coincide on
`borelDisc θ (min r₁ r₂)`. -/
theorem nevanlinna_uniqueness_germ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {θ r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) {f g : ℂ → E} {c : ℕ → E}
    (hf_diff : DifferentiableOn ℂ f (borelDisc θ r₁))
    (hg_diff : DifferentiableOn ℂ g (borelDisc θ r₂))
    (hfc : HasUniformGevrey1On (borelDisc θ r₁) f c)
    (hgc : HasUniformGevrey1On (borelDisc θ r₂) g c) :
    Set.EqOn f g (borelDisc θ (min r₁ r₂)) :=
  let hr : 0 < min r₁ r₂ := lt_min hr₁ hr₂
  eqOn_of_hasUniformGevrey1On_borelDisc hr
    (hf_diff.mono (borelDisc_mono hr (min_le_left _ _)))
    (hg_diff.mono (borelDisc_mono hr (min_le_right _ _)))
    (hfc.mono_set (borelDisc_mono hr (min_le_left _ _)))
    (hgc.mono_set (borelDisc_mono hr (min_le_right _ _)))

/-- Parametric **Nevanlinna's Uniqueness Theorem** (`project.tex:308-313`): applied fiberwise for
each `x ∈ U`, two families holomorphic in `ℏ` on `borelDisc θ r` sharing the same uniform
Gevrey-$1$ expansion coincide on `U ×ˢ borelDisc θ r`. -/
theorem nevanlinna_uniqueness_param {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {U : Set ℂ} {θ r : ℝ} (hr : 0 < r) {f g : ℂ → ℂ → E} {c : ℕ → ℂ → E}
    (hf_diff : ∀ x ∈ U, DifferentiableOn ℂ (f x) (borelDisc θ r))
    (hg_diff : ∀ x ∈ U, DifferentiableOn ℂ (g x) (borelDisc θ r))
    (hf : HasUniformGevrey1Param U (borelDisc θ r) f c)
    (hg : HasUniformGevrey1Param U (borelDisc θ r) g c) :
    ∀ x ∈ U, ∀ h ∈ borelDisc θ r, f x h = g x h :=
  fun _ hx _ hh ↦ hf.eqOn hr hf_diff hg_diff hg hx hh

/-- Jointly holomorphic parametric **Nevanlinna's Uniqueness Theorem** on
`U ×ˢ borelDisc θ r`. -/
theorem nevanlinna_uniqueness_param_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {U : Set ℂ} {θ r : ℝ} (hr : 0 < r) {f g : ℂ → ℂ → E} {c : ℕ → ℂ → E}
    (hf_diff : DifferentiableOn ℂ (Function.uncurry f) (U ×ˢ borelDisc θ r))
    (hg_diff : DifferentiableOn ℂ (Function.uncurry g) (U ×ˢ borelDisc θ r))
    (hf : HasUniformGevrey1Param U (borelDisc θ r) f c)
    (hg : HasUniformGevrey1Param U (borelDisc θ r) g c) :
    ∀ x ∈ U, ∀ h ∈ borelDisc θ r, f x h = g x h :=
  nevanlinna_uniqueness_param hr
    (fun x hx ↦ hf_diff.comp ((differentiableOn_const x).prodMk differentiableOn_id)
      fun _ hh ↦ ⟨hx, hh⟩)
    (fun x hx ↦ hg_diff.comp ((differentiableOn_const x).prodMk differentiableOn_id)
      fun _ hh ↦ ⟨hx, hh⟩)
    hf hg

end NevanlinnaUniqueness

section LaplaceUniformParam

private lemma norm_iteratedDeriv_le_of_closedBall' {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {φ : ℂ → E} {w₀ : ℂ} {r K : ℝ} (hr : 0 < r)
    (hφ : DifferentiableOn ℂ φ (Metric.closedBall w₀ r))
    (hb : ∀ w ∈ Metric.sphere w₀ r, ‖φ w‖ ≤ K) (n : ℕ) :
    ‖iteratedDeriv n φ w₀‖ ≤ (n.factorial : ℝ) * K / r ^ n := by
  have hcauchy := DifferentiableOn.circleIntegral_one_div_sub_center_pow_smul hr n hφ
  have hnorm_circ : ‖∮ w in C(w₀, r), (1 / (w - w₀) ^ (n + 1)) • φ w‖ ≤
      2 * Real.pi * r * (K / r ^ (n + 1)) := by
    refine circleIntegral.norm_integral_le_of_norm_le_const hr.le fun w hw ↦ ?_
    have hw_norm : ‖w - w₀‖ = r := by simpa [dist_eq_norm] using hw
    rw [norm_smul, one_div, norm_inv, norm_pow, hw_norm, ← div_eq_inv_mul]
    exact div_le_div_of_nonneg_right (hb w hw) (by positivity)
  have hnorm_lhs : ‖(2 * (Real.pi : ℂ) * Complex.I / (n.factorial : ℂ)) • iteratedDeriv n φ w₀‖ =
      (2 * Real.pi / (n.factorial : ℝ)) * ‖iteratedDeriv n φ w₀‖ := by
    rw [norm_smul, norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_natCast]
  rw [hcauchy, hnorm_lhs] at hnorm_circ
  have hrhs_eq : 2 * Real.pi * r * (K / r ^ (n + 1)) =
      (2 * Real.pi / (n.factorial : ℝ)) * ((n.factorial : ℝ) * K / r ^ n) := by
    rw [pow_succ']; field_simp [hr.ne', (Nat.cast_pos.mpr n.factorial_pos).ne', Real.two_pi_pos.ne']
  rw [hrhs_eq] at hnorm_circ
  exact le_of_mul_le_mul_left hnorm_circ (by positivity)

/-- Uniform parametric Laplace-to-Gevrey-$1$ resummation: if `φ x` is holomorphic on
`rayTube θ ε` with exponential growth `‖φ x ξ‖ ≤ M₀ exp (L ‖ξ‖)` (`L < 1 / R`) and power series
`∑ (ξ^n / n!) • c (n + 1) x` on `ball 0 ε` uniformly across `x ∈ U`, and `‖c 0 x‖ ≤ B₀` on `U`,
then `x z ↦ c 0 x + laplaceTransformDir θ (φ x) z` satisfies `HasUniformGevrey1Param` on
`U ×ˢ borelDisc θ R` with coefficients `c`. -/
theorem hasUniformGevrey1Param_laplaceTransformDir {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {U : Set ℂ} {θ ε M₀ L R B₀ : ℝ}
    (hε : 0 < ε) (hR : 0 < R) (hLR : L < 1 / R)
    {φ : ℂ → ℂ → E} {c : ℕ → ℂ → E}
    (hφ_diff : ∀ x ∈ U, DifferentiableOn ℂ (φ x) (rayTube θ ε))
    (hφ_exp : ∀ x ∈ U, ∀ ξ ∈ rayTube θ ε, ‖φ x ξ‖ ≤ M₀ * exp (L * ‖ξ‖))
    (hφ_sum : ∀ x ∈ U, ∀ ξ ∈ Metric.ball 0 ε,
      HasSum (fun n : ℕ ↦ (ξ ^ n / (n.factorial : ℂ)) • c (n + 1) x) (φ x ξ))
    (hc0_bd : ∀ x ∈ U, ‖c 0 x‖ ≤ B₀) :
    HasUniformGevrey1Param U (borelDisc θ R)
      (fun x z ↦ c 0 x + laplaceTransformDir θ (φ x) z) c := by
  let L' := max L 0; let M₀' := max M₀ 0; let B₀' := max B₀ 0
  have hL' : 0 ≤ L' := le_max_right L 0
  have hL'R : L' < 1 / R := max_lt hLR (one_div_pos.mpr hR)
  let r := ε / 2; have hr : 0 < r := half_pos hε
  let δ_rate := 1 / R - L'; have hδ_rate : 0 < δ_rate := sub_pos.mpr hL'R
  let uθ := Complex.exp ((θ : ℂ) * Complex.I)
  have huθ : ‖uθ‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  let C_g := B₀' + M₀' * exp (L' * r) * r + M₀' * exp (L' * r) / δ_rate + 1
  let M_g := 1 / r
  have hderiv_open x (hx : x ∈ U) (k : ℕ) : DifferentiableOn ℂ (iteratedDeriv k (φ x))
      (rayTube θ ε) := by
    induction k with
    | zero => simpa using hφ_diff x hx
    | succ m ih =>
      rw [iteratedDeriv_succ]
      intro w hw; exact ((ih.analyticOnNhd (isOpen_rayTube θ ε) w hw).deriv).differentiableWithinAt
  have hderiv_bd x (hx : x ∈ U) (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
      ‖iteratedDeriv k (φ x) ((t : ℂ) * uθ)‖ ≤
        ((k.factorial : ℝ) * M₀' * exp (L' * r) / r ^ k) * exp (L' * t) := by
    have hsub : closedBall ((t : ℂ) * uθ) r ⊆ rayTube θ ε := fun w hw ↦ by
      rw [mem_closedBall, dist_eq_norm] at hw
      exact mem_rayTube_iff.mpr ⟨t, ht, hw.trans_lt (half_lt_self hε)⟩
    have hsp : ∀ w ∈ sphere ((t : ℂ) * uθ) r, ‖φ x w‖ ≤ M₀' * exp (L' * (t + r)) := fun w hw ↦ by
      have hw_norm : ‖w‖ ≤ t + r := by
        have h1 : ‖w - (t : ℂ) * uθ‖ = r := by simpa [dist_eq_norm] using hw
        calc ‖w‖ = ‖(t : ℂ) * uθ + (w - (t : ℂ) * uθ)‖ := by abel_nf
          _ ≤ ‖(t : ℂ) * uθ‖ + ‖w - (t : ℂ) * uθ‖ := norm_add_le _ _
          _ = t + r := by rw [norm_mul, norm_real, Real.norm_of_nonneg ht, huθ, mul_one, h1]
      exact (hφ_exp x hx w (hsub (sphere_subset_closedBall hw))).trans (mul_le_mul
        (le_max_left _ _) (Real.exp_le_exp.mpr (by
          have : L * ‖w‖ ≤ L' * (t + r) := by
            calc L * ‖w‖ ≤ L' * ‖w‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
              _ ≤ L' * (t + r) := mul_le_mul_of_nonneg_left hw_norm hL'
          exact this)) (Real.exp_pos _).le (le_max_right M₀ 0))
    calc ‖iteratedDeriv k (φ x) ((t : ℂ) * uθ)‖
        ≤ k.factorial * (M₀' * exp (L' * (t + r))) / r ^ k :=
          norm_iteratedDeriv_le_of_closedBall' hr ((hφ_diff x hx).mono hsub) hsp k
      _ = (k.factorial * M₀' * exp (L' * r) / r ^ k) * exp (L' * t) := by
          rw [mul_add, Real.exp_add]; ring
  have hibp x (hx : x ∈ U) (n : ℕ) {z : ℂ} (hz : z ∈ borelDisc θ R) :
      laplaceTransformDir θ (φ x) z =
        (∑ k ∈ range n, z ^ (k + 1) • iteratedDeriv k (φ x) 0) +
          z ^ n • laplaceTransformDir θ (iteratedDeriv n (φ x)) z := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [ih, sum_range_succ]
      have hd := laplaceTransformDir_deriv (φ := iteratedDeriv k (φ x)) hε hL'R.le
        (hderiv_open x hx k) (fun t ht ↦ hderiv_bd x hx k ht)
        (fun t ht ↦ by rw [← iteratedDeriv_succ]; exact hderiv_bd x hx (k + 1) ht) hz
      have hdz := congrArg (z • ·) hd
      rw [smul_sub, smul_smul, mul_inv_cancel₀ (mem_borelDisc_iff.mp hz).1, one_smul] at hdz
      have hstep : laplaceTransformDir θ (iteratedDeriv k (φ x)) z =
          z • iteratedDeriv k (φ x) 0 +
            z • laplaceTransformDir θ (iteratedDeriv (k + 1) (φ x)) z := by
        rw [iteratedDeriv_succ, hdz]; abel
      rw [hstep, smul_add, smul_smul, smul_smul, pow_succ, add_assoc]
  have hrem_bd x (hx : x ∈ U) (k : ℕ) {z : ℂ} (hz : z ∈ borelDisc θ R) :
      ‖laplaceTransformDir θ (iteratedDeriv k (φ x)) z‖ ≤
        ((k.factorial : ℝ) * M₀' * exp (L' * r) / r ^ k) / δ_rate := by
    let K_k := (k.factorial : ℝ) * M₀' * exp (L' * r) / r ^ k
    have hK_k : 0 ≤ K_k := by positivity
    have hint_dom : IntegrableOn (fun t : ℝ ↦ K_k * exp (-δ_rate * t)) (Ioi 0) :=
      (integrableOn_exp_mul_Ioi (neg_neg_of_pos hδ_rate) 0).const_mul K_k
    have hval_dom : ∫ t in Ioi (0 : ℝ), K_k * exp (-δ_rate * t) = K_k / δ_rate := by
      rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos hδ_rate) 0]
      simp [div_eq_mul_inv]
    have hpoint (t : ℝ) (ht : 0 < t) : ‖Complex.exp (-((t : ℂ) * uθ / z)) •
        iteratedDeriv k (φ x) ((t : ℂ) * uθ)‖ ≤ K_k * exp (-δ_rate * t) := by
      have hre : (-((t : ℂ) * uθ / z)).re = -(uθ / z).re * t := by
        rw [show -((t : ℂ) * uθ / z) = -(uθ / z) * (t : ℂ) by ring, Complex.re_mul_ofReal,
          Complex.neg_re]
      rw [norm_smul, Complex.norm_exp, hre]
      have hzre : L' + δ_rate < (uθ / z).re := by
        dsimp [δ_rate]; linarith [(mem_borelDisc_iff.mp hz).2]
      calc exp (-(uθ / z).re * t) * ‖iteratedDeriv k (φ x) ((t : ℂ) * uθ)‖
          ≤ exp (-(uθ / z).re * t) * (K_k * exp (L' * t)) :=
            mul_le_mul_of_nonneg_left (hderiv_bd x hx k ht.le) (Real.exp_pos _).le
        _ = K_k * exp (-(((uθ / z).re - L') * t)) := by
            rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
        _ ≤ K_k * exp (-δ_rate * t) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hK_k
    have hcont_k : ContinuousOn (fun t : ℝ ↦ iteratedDeriv k (φ x) ((t : ℂ) * uθ)) (Ici 0) :=
      (hderiv_open x hx k).continuousOn.comp (Complex.continuous_ofReal.mul continuous_const
        |>.continuousOn) fun t ht ↦ ray_mem_rayTube hε ht
    have hint_norm : IntegrableOn (fun t : ℝ ↦ ‖Complex.exp (-((t : ℂ) * uθ / z)) •
        iteratedDeriv k (φ x) ((t : ℂ) * uθ)‖) (Ioi 0) := hint_dom.mono' (AEStronglyMeasurable.norm
      (((by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (-((t : ℂ) * uθ / z))).continuousOn.smul
        (hcont_k.mono Ioi_subset_Ici_self)).aestronglyMeasurable measurableSet_Ioi))
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
        simpa [Real.norm_of_nonneg (norm_nonneg _)] using hpoint t ht)
    rw [laplaceTransformDir_apply, norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact (norm_integral_le_integral_norm _).trans ((integral_mono_ae hint_norm hint_dom
      (ae_restrict_of_forall_mem measurableSet_Ioi hpoint)).trans_eq hval_dom)
  refine ⟨C_g, by positivity, M_g, by positivity, fun n x hx z hz ↦ ?_⟩
  let d_x : ℕ → E := fun k ↦ if k = 0 then c 0 x else iteratedDeriv (k - 1) (φ x) 0
  have hsingle : HasUniformGevrey1On (borelDisc θ R)
      (fun w ↦ c 0 x + laplaceTransformDir θ (φ x) w) (fun k ↦ c k x) :=
    hasUniformGevrey1On_add_laplaceTransformDir (c := fun k ↦ c k x) hε hR hLR (hφ_diff x hx)
      (hφ_exp x hx) (hφ_sum x hx)
  have hdx_bd (m : ℕ) (w : ℂ) (hw : w ∈ borelDisc θ R) :
      ‖(c 0 x + laplaceTransformDir θ (φ x) w) - ∑ k ∈ range m, w ^ k • d_x k‖ ≤
        C_g * M_g ^ m * (m.factorial : ℝ) * ‖w‖ ^ m := by
    rcases m with _ | m
    · rw [Finset.range_zero, Finset.sum_empty, sub_zero]
      have h0 := hrem_bd x hx 0 hw
      simp only [iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, one_mul, pow_zero,
        div_one] at h0
      have hbx : ‖c 0 x‖ ≤ B₀' := (hc0_bd x hx).trans (le_max_left _ _)
      have hmr : 0 ≤ M₀' * exp (L' * r) * r := by positivity
      calc ‖c 0 x + laplaceTransformDir θ (φ x) w‖
          ≤ ‖c 0 x‖ + ‖laplaceTransformDir θ (φ x) w‖ := norm_add_le _ _
        _ ≤ B₀' + M₀' * exp (L' * r) / δ_rate := add_le_add hbx h0
        _ ≤ C_g := by dsimp [C_g]; linarith
        _ = C_g * M_g ^ 0 * ((0 : ℕ).factorial : ℝ) * ‖w‖ ^ 0 := by
            simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one]
    · have hsum_split : ∑ k ∈ range (m + 1), w ^ k • d_x k =
          c 0 x + ∑ k ∈ range m, w ^ (k + 1) • iteratedDeriv k (φ x) 0 := by
        rw [sum_range_succ']; simp [d_x, add_comm]
      have hibp_m := hibp x hx (m + 1) hw; rw [sum_range_succ] at hibp_m
      have hdiff_eq : c 0 x + laplaceTransformDir θ (φ x) w - ∑ k ∈ range (m + 1), w ^ k • d_x k =
          w ^ (m + 1) • iteratedDeriv m (φ x) 0 +
            w ^ (m + 1) • laplaceTransformDir θ (iteratedDeriv (m + 1) (φ x)) w := by
        rw [hsum_split, hibp_m]; abel
      have hfac_le : (m.factorial : ℝ) ≤ ((m + 1).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_le (Nat.le_succ m)
      have h1 : ‖w ^ (m + 1) • iteratedDeriv m (φ x) 0‖ ≤
          (M₀' * exp (L' * r) * r) * M_g ^ (m + 1) * (m + 1).factorial * ‖w‖ ^ (m + 1) := by
        have hb0 := hderiv_bd x hx m le_rfl; simp only [ofReal_zero, zero_mul, mul_zero,
          Real.exp_zero, mul_one] at hb0
        rw [norm_smul, norm_pow]
        calc ‖w‖ ^ (m + 1) * ‖iteratedDeriv m (φ x) 0‖
            ≤ ‖w‖ ^ (m + 1) * (m.factorial * M₀' * exp (L' * r) / r ^ m) :=
              mul_le_mul_of_nonneg_left hb0 (by positivity)
          _ ≤ ‖w‖ ^ (m + 1) * ((m + 1).factorial * M₀' * exp (L' * r) / r ^ m) := by gcongr
          _ = (M₀' * exp (L' * r) * r) * M_g ^ (m + 1) * (m + 1).factorial * ‖w‖ ^ (m + 1) := by
              dsimp [M_g]; rw [one_div, inv_pow, pow_succ r]; field_simp [hr.ne']
      have h2 : ‖w ^ (m + 1) • laplaceTransformDir θ (iteratedDeriv (m + 1) (φ x)) w‖ ≤
          (M₀' * exp (L' * r) / δ_rate) * M_g ^ (m + 1) * (m + 1).factorial * ‖w‖ ^ (m + 1) := by
        rw [norm_smul, norm_pow]
        exact (mul_le_mul_of_nonneg_left (hrem_bd x hx (m + 1) hw) (by positivity)).trans_eq (by
          dsimp [M_g]; rw [one_div, inv_pow]; field_simp [hr.ne', hδ_rate.ne'])
      rw [hdiff_eq]
      refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
      have hC_le : M₀' * exp (L' * r) * r + M₀' * exp (L' * r) / δ_rate ≤ C_g := by
        dsimp [C_g]; linarith [le_max_right B₀ 0]
      calc _ = (M₀' * exp (L' * r) * r + M₀' * exp (L' * r) / δ_rate) * M_g ^ (m + 1) *
              (m + 1).factorial * ‖w‖ ^ (m + 1) := by ring
        _ ≤ C_g * M_g ^ (m + 1) * (m + 1).factorial * ‖w‖ ^ (m + 1) := by gcongr
  have hdx_gev : HasUniformGevrey1On (borelDisc θ R)
      (fun w ↦ c 0 x + laplaceTransformDir θ (φ x) w) d_x :=
    hasUniformGevrey1On_iff.mpr ⟨C_g, by positivity, M_g, by positivity, hdx_bd⟩
  have hsdiff : (borelDisc θ R : Set ℂ) \ {0} = borelDisc θ R :=
    Set.sdiff_singleton_eq_self fun h0 ↦ (mem_borelDisc_iff.mp h0).1 rfl
  have hcoeff_eq := hsingle.unique_coeff (hsdiff.symm ▸ zero_mem_closure_borelDisc hR) hdx_gev
  simpa only [← congrFun hcoeff_eq] using hdx_bd n z hz

end LaplaceUniformParam

end Papers.arxiv_2201_04526
