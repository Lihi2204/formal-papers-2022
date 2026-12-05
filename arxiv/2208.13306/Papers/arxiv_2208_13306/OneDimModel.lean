module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Longmei Shu, Feng Fu, "Eco-Evolutionary
   Dynamics of Bimatrix Games", arXiv:2208.13306, https://arxiv.org/abs/2208.13306v2, DOI:
   https://doi.org/10.1098/rspa.2022.0567. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.PiecewiseGluing
public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2208_13306.Model

import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Topology.Order.IntermediateValue

/-!
# One-Dimensional Switched Replicator Dynamics and Periodic Trapping

Phase-line equilibrium dichotomy, logarithmic potentials, implicit power-law conservation, transit
times, and continuous periodic switched trapping for the 1D cubic replicator ODE, proved under
standard Lean axioms.

## Main declarations
* `oneDimReplicatorVec_eq_zero_iff`, `leftLogPotential`, `rightLogPotential`,
  `oneDim_sym_left_power_law`, `oneDim_sym_right_power_law`, `oneDim_asym_left_power_law`,
  `transitTimeLeft`, `transitTimeRight`, `exists_periodic_trapped_from_left`,
  `exists_periodic_trapped_from_right`, `symUpperSwitchTime`, `symDwellPeriod`,
  `exists_sym_periodic_trapped`, `exists_sym_periodic_trapped_from_right`, `asymArrivalTime`.

## Source correspondence
* `main.tex` (`arXiv:2208.13306v2`, Section 3, lines 276–536:
  `\label{1d-eq}`, Fig. 2 `\label{1-d}`, `\label{1d1}`–`\label{right}`).

## Formalization Notes
* None in this module.
-/
public section
namespace Papers.arxiv_2208_13306
open Filter Metric Set Topology
open scoped ContDiff
/-! ### 1. Equilibria, Phase-Line Signs, and Local Stability Dichotomy -/
/-- When `a ≠ 0`, the zeros of `oneDimReplicatorVec a b` are precisely `0`, `1`, and `b / a`. -/
theorem oneDimReplicatorVec_eq_zero_iff {a : ℝ} (ha : a ≠ 0) (b x : ℝ) :
    oneDimReplicatorVec a b x = 0 ↔ x = 0 ∨ x = 1 ∨ x = b / a := by
  rw [oneDimReplicatorVec_apply, mul_eq_zero, mul_eq_zero]; refine ⟨fun h ↦ h.elim
    (fun h' ↦ h'.elim Or.inl fun _ ↦ Or.inr (Or.inl (by linarith)))
    fun _ ↦ Or.inr (Or.inr ((eq_div_iff ha).mpr (by linarith))), ?_⟩
  rintro (rfl | rfl | rfl) <;> [simp; simp; exact Or.inr (by rw [mul_div_cancel₀ _ ha]; ring)]
private lemma div_mem_Ioo_of_coord {a b : ℝ} (hb : 0 < b) (hba : b < a) : b / a ∈ Ioo (0 : ℝ) 1 :=
  ⟨div_pos hb (hb.trans hba), (div_lt_one (hb.trans hba)).mpr hba⟩
private lemma div_mem_Ioo_of_coexist {a b : ℝ} (hab : a < b) (hb : b < 0) : b / a ∈ Ioo (0 : ℝ) 1 :=
  ⟨div_pos_of_neg_of_neg hb (hab.trans hb), (div_lt_one_of_neg (hab.trans hb)).mpr hab⟩
/-- In the coordination regime `0 < b < a`, `oneDimReplicatorVec a b x < 0` on `(0, b / a)`. -/
theorem oneDimReplicatorVec_neg_of_coord_left {a b x : ℝ} (hb : 0 < b) (hba : b < a)
    (hx : x ∈ Ioo 0 (b / a)) : oneDimReplicatorVec a b x < 0 := by
  rw [oneDimReplicatorVec_apply]; exact mul_neg_of_pos_of_neg (mul_pos hx.1
    (by linarith [(div_mem_Ioo_of_coord hb hba).2, hx.2]))
    (by linarith [(lt_div_iff₀' (hb.trans hba)).mp hx.2])
/-- In the coordination regime `0 < b < a`, `0 < oneDimReplicatorVec a b x` on `(b / a, 1)`. -/
theorem oneDimReplicatorVec_pos_of_coord_right {a b x : ℝ} (hb : 0 < b) (hba : b < a)
    (hx : x ∈ Ioo (b / a) 1) : 0 < oneDimReplicatorVec a b x := by
  rw [oneDimReplicatorVec_apply]; exact mul_pos (mul_pos
    ((div_mem_Ioo_of_coord hb hba).1.trans hx.1) (by linarith [hx.2]))
    (by linarith [(div_lt_iff₀' (hb.trans hba)).mp hx.1])
/-- In the coexistence regime `a < b < 0`, `0 < oneDimReplicatorVec a b x` on `(0, b / a)`. -/
theorem oneDimReplicatorVec_pos_of_coexist_left {a b x : ℝ} (hab : a < b) (hb : b < 0)
    (hx : x ∈ Ioo 0 (b / a)) : 0 < oneDimReplicatorVec a b x := by
  have hm := mul_lt_mul_of_neg_left hx.2 (hab.trans hb); rw [oneDimReplicatorVec_apply]
  rw [mul_div_cancel₀ _ (hab.trans hb).ne] at hm; exact mul_pos
    (mul_pos hx.1 (by linarith [(div_mem_Ioo_of_coexist hab hb).2, hx.2])) (by linarith)
/-- In the coexistence regime `a < b < 0`, `oneDimReplicatorVec a b x < 0` on `(b / a, 1)`. -/
theorem oneDimReplicatorVec_neg_of_coexist_right {a b x : ℝ} (hab : a < b) (hb : b < 0)
    (hx : x ∈ Ioo (b / a) 1) : oneDimReplicatorVec a b x < 0 := by
  have hm := mul_lt_mul_of_neg_left hx.1 (hab.trans hb); rw [oneDimReplicatorVec_apply]
  rw [mul_div_cancel₀ _ (hab.trans hb).ne] at hm; exact mul_neg_of_pos_of_neg
    (mul_pos ((div_mem_Ioo_of_coexist hab hb).1.trans hx.1) (by linarith [hx.2])) (by linarith)
private lemma hasDerivAt_oneDimReplicatorVec (a b x : ℝ) :
    HasDerivAt (oneDimReplicatorVec a b) (((1 - 2 * x) * (a * x - b)) + x * (1 - x) * a) x :=
  ((((hasDerivAt_id' x).fun_mul ((hasDerivAt_const x (1 : ℝ)).fun_sub
    (hasDerivAt_id' x))).congr_deriv (by ring)).fun_mul
    ((((hasDerivAt_id' x).const_mul a).sub_const b).congr_deriv (by ring))).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ oneDimReplicatorVec_apply a b y)
private lemma contDiffAt_oneDimReplicatorVec (a b x : ℝ) :
    ContDiffAt ℝ 1 (oneDimReplicatorVec a b) x := by
  rw [funext (oneDimReplicatorVec_apply a b)]; fun_prop
private lemma hasFDerivAt_diag {f g : ℝ → ℝ} {x y a d : ℝ}
    (hf : HasDerivAt f a x) (hg : HasDerivAt g d y) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ (f p.1, g p.2)) (ODE.prodMatrixCLM !![a, 0; 0, d]) (x, y) :=
  ((hf.hasFDerivAt.comp (x, y) (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt).prodMk
    (hg.hasFDerivAt.comp (x, y) (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt)).congr_fderiv
    (ContinuousLinearMap.ext fun p ↦ by ext <;> simp [ODE.prodMatrixCLM_apply, mul_comm])
private lemma scalar_las_of_hasDerivAt_neg {f : ℝ → ℝ} {x₀ c : ℝ} (hf0 : f x₀ = 0)
    (hd : HasDerivAt f (-c) x₀) (hc : 0 < c) : ODE.IsLocallyAsymptoticallyStable f x₀ := by
  obtain ⟨hstab, δ₀, hδ₀, hattr⟩ := ODE.isLocallyAsymptoticallyStable_iff.mp
    (ODE.isLocallyAsymptoticallyStable_of_hasFDerivAt_hurwitz
      (f := fun p : ℝ × ℝ ↦ (f p.1, f p.2)) (by simp [hf0]) (hasFDerivAt_diag hd hd)
      (by rw [Matrix.trace_fin_two]; change -c + -c < 0; linarith)
      (by rw [Matrix.det_fin_two]; change 0 < -c * -c - 0 * 0; nlinarith))
  have hn : ∀ u : ℝ, ‖((u, u) : ℝ × ℝ) - (x₀, x₀)‖ = ‖u - x₀‖ := fun u ↦ max_self ‖u - x₀‖
  refine ODE.isLocallyAsymptoticallyStable_iff.mpr ⟨ODE.isLyapunovStable_iff.mpr ⟨hf0, ?_⟩,
    ⟨δ₀, hδ₀, fun x hx h0 ↦ (continuous_fst.tendsto (x₀, x₀)).comp (hattr (fun s ↦ (x s, x s))
      ⟨rfl, fun _ _ ↦ mem_univ _, fun s hs ↦ (hx.hasDerivWithinAt hs).prodMk
        (hx.hasDerivWithinAt hs)⟩ (by change ‖((x 0, x 0) : ℝ × ℝ) - (x₀, x₀)‖ < δ₀; rwa [hn]))⟩⟩
  intro ε hε; obtain ⟨δ, hδ, hs⟩ := (ODE.isLyapunovStable_iff.mp hstab).2 ε hε
  refine ⟨δ, hδ, fun T hT x hx h0 t ht ↦ ?_⟩
  simpa only [hn] using hs T hT (fun s ↦ (x s, x s)) ⟨hT, rfl, fun _ _ ↦ mem_univ _,
    fun s hs ↦ (hx.hasDerivWithinAt hs).prodMk (hx.hasDerivWithinAt hs)⟩
    (by change ‖((x 0, x 0) : ℝ × ℝ) - (x₀, x₀)‖ < δ; rwa [hn]) t ht
private lemma scalar_not_stable_of_hasDerivAt_pos {f : ℝ → ℝ} {x₀ c : ℝ} (hf0 : f x₀ = 0)
    (hc1 : ContDiffAt ℝ 1 f x₀) (hd : HasDerivAt f c x₀) (hc : 0 < c) :
    ¬ ODE.IsLyapunovStable f x₀ := fun hstab ↦ by
  have hs2 := (scalar_las_of_hasDerivAt_neg neg_zero (hasDerivAt_id' 0).neg zero_lt_one).1
  refine ODE.not_isLyapunovStable_of_contDiffAt_det_neg (f := fun p : ℝ × ℝ ↦ (f p.1, -p.2))
    (by simp [hf0]) ((hc1.comp (x₀, 0) contDiffAt_fst).prodMk contDiffAt_snd.neg)
    (hasFDerivAt_diag hd (hasDerivAt_id' (0 : ℝ)).neg)
    (by rw [Matrix.det_fin_two]; change c * -(1 : ℝ) - 0 * 0 < 0; linarith)
    ⟨by simp [hf0], fun ε hε ↦ ?_⟩
  obtain ⟨δ₁, hδ₁, h₁⟩ := hstab.2 ε hε; obtain ⟨δ₂, hδ₂, h₂⟩ := hs2.2 ε hε
  let fstL := ContinuousLinearMap.fst ℝ ℝ ℝ; let sndL := ContinuousLinearMap.snd ℝ ℝ ℝ
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun T hT z hz h0 t ht ↦ max_lt ?_ ?_⟩
  · exact h₁ T hT (fun s ↦ (z s).1) ⟨hT, rfl, fun _ _ ↦ mem_univ _,
      fun s hs ↦ fstL.hasFDerivAt.comp_hasDerivWithinAt s (hz.hasDerivWithinAt hs)⟩
      ((le_max_left _ _).trans_lt (h0.trans_le (min_le_left _ _))) t ht
  · exact h₂ T hT (fun s ↦ (z s).2) ⟨hT, rfl, fun _ _ ↦ mem_univ _,
      fun s hs ↦ sndL.hasFDerivAt.comp_hasDerivWithinAt s (hz.hasDerivWithinAt hs)⟩
      ((le_max_right _ _).trans_lt (h0.trans_le (min_le_right _ _))) t ht
/-- In the coordination regime `0 < b < a`, `0` is locally asymptotically stable. -/
theorem isLocallyAsymptoticallyStable_zero_of_coord {a b : ℝ} (hb : 0 < b) (_hba : b < a) :
    ODE.IsLocallyAsymptoticallyStable (oneDimReplicatorVec a b) 0 :=
  scalar_las_of_hasDerivAt_neg (by simp)
    ((hasDerivAt_oneDimReplicatorVec a b 0).congr_deriv (by ring)) hb
/-- In the coordination regime `0 < b < a`, `1` is locally asymptotically stable. -/
theorem isLocallyAsymptoticallyStable_one_of_coord {a b : ℝ} (_hb : 0 < b) (hba : b < a) :
    ODE.IsLocallyAsymptoticallyStable (oneDimReplicatorVec a b) 1 :=
  scalar_las_of_hasDerivAt_neg (by simp)
    ((hasDerivAt_oneDimReplicatorVec a b 1).congr_deriv (by ring)) (sub_pos.mpr hba)
/-- In the coordination regime `0 < b < a`, `b / a` is not Lyapunov stable. -/
theorem not_isLyapunovStable_interior_of_coord {a b : ℝ} (hb : 0 < b) (hba : b < a) :
    ¬ ODE.IsLyapunovStable (oneDimReplicatorVec a b) (b / a) :=
  scalar_not_stable_of_hasDerivAt_pos (c := b * (a - b) / a)
    ((oneDimReplicatorVec_eq_zero_iff (hb.trans hba).ne' b _).mpr (Or.inr (Or.inr rfl)))
    (contDiffAt_oneDimReplicatorVec a b _) ((hasDerivAt_oneDimReplicatorVec a b _).congr_deriv
      (by field_simp [(hb.trans hba).ne']; ring))
    (div_pos (mul_pos hb (sub_pos.mpr hba)) (hb.trans hba))
/-- In the coexistence regime `a < b < 0`, `b / a` is locally asymptotically stable. -/
theorem isLocallyAsymptoticallyStable_interior_of_coexist {a b : ℝ} (hab : a < b) (hb : b < 0) :
    ODE.IsLocallyAsymptoticallyStable (oneDimReplicatorVec a b) (b / a) :=
  scalar_las_of_hasDerivAt_neg (c := b * (a - b) / (-a))
    ((oneDimReplicatorVec_eq_zero_iff (hab.trans hb).ne b _).mpr (Or.inr (Or.inr rfl)))
    ((hasDerivAt_oneDimReplicatorVec a b _).congr_deriv (by field_simp [(hab.trans hb).ne]; ring))
    (div_pos (mul_pos_of_neg_of_neg hb (sub_neg.mpr hab)) (neg_pos.mpr (hab.trans hb)))
/-- In the coexistence regime `a < b < 0`, `0` is not Lyapunov stable. -/
theorem not_isLyapunovStable_zero_of_coexist {a b : ℝ} (_hab : a < b) (hb : b < 0) :
    ¬ ODE.IsLyapunovStable (oneDimReplicatorVec a b) 0 :=
  scalar_not_stable_of_hasDerivAt_pos (c := -b) (by simp) (contDiffAt_oneDimReplicatorVec a b 0)
    ((hasDerivAt_oneDimReplicatorVec a b 0).congr_deriv (by ring)) (neg_pos.mpr hb)
/-- In the coexistence regime `a < b < 0`, `1` is not Lyapunov stable. -/
theorem not_isLyapunovStable_one_of_coexist {a b : ℝ} (hab : a < b) (_hb : b < 0) :
    ¬ ODE.IsLyapunovStable (oneDimReplicatorVec a b) 1 :=
  scalar_not_stable_of_hasDerivAt_pos (c := b - a) (by simp)
    (contDiffAt_oneDimReplicatorVec a b 1) ((hasDerivAt_oneDimReplicatorVec a b 1).congr_deriv
      (by ring)) (sub_pos.mpr hab)
/-! ### 2. General Asymmetric 1D Model and Periodic Switched Trapping -/
/-- Partial fraction decomposition of `1 / (x (1 - x) (a x - b))` away from `0`, `1`, `b / a`. -/
theorem oneDim_partial_fraction {a b x : ℝ} (hb : b ≠ 0) (hab : a ≠ b)
    (hx0 : x ≠ 0) (hx1 : x ≠ 1) (haxb : a * x ≠ b) :
    1 / (x * (1 - x) * (a * x - b)) = -(1 / b) * (1 / x) + (1 / (a - b)) * (1 / (1 - x)) +
      (a ^ 2 / (b * (a - b))) * (1 / (a * x - b)) := by
  let u := a * x - b; change 1 / (x * (1 - x) * u) = _ + (a ^ 2 / (b * (a - b))) * (1 / u)
  have hu : u ≠ 0 := sub_ne_zero.mpr haxb; have hab' : a - b ≠ 0 := sub_ne_zero.mpr hab
  have hx1' : 1 - x ≠ 0 := sub_ne_zero.mpr hx1.symm; field_simp; dsimp only [u]; ring
/-- Logarithmic time-potential on `(b / a, 1)` for rightward trajectories under `0 < b < a`. -/
noncomputable def leftLogPotential (a b x : ℝ) : ℝ := -(1 / b) * Real.log x -
  (1 / (a - b)) * Real.log (1 - x) + (a / (b * (a - b))) * Real.log (a * x - b)
theorem leftLogPotential_def (a b : ℝ) : leftLogPotential a b = fun x ↦ -(1 / b) * Real.log x -
    (1 / (a - b)) * Real.log (1 - x) + (a / (b * (a - b))) * Real.log (a * x - b) := by rfl
@[simp, grind =] theorem leftLogPotential_apply (a b x : ℝ) : leftLogPotential a b x =
    -(1 / b) * Real.log x - (1 / (a - b)) * Real.log (1 - x) +
      (a / (b * (a - b))) * Real.log (a * x - b) := by rfl
/-- Logarithmic time-potential on `(0, b / a)` for leftward trajectories under `0 < b < a`. -/
noncomputable def rightLogPotential (a b x : ℝ) : ℝ := -(1 / b) * Real.log x -
  (1 / (a - b)) * Real.log (1 - x) + (a / (b * (a - b))) * Real.log (b - a * x)
theorem rightLogPotential_def (a b : ℝ) : rightLogPotential a b = fun x ↦ -(1 / b) * Real.log x -
    (1 / (a - b)) * Real.log (1 - x) + (a / (b * (a - b))) * Real.log (b - a * x) := by rfl
@[simp, grind =] theorem rightLogPotential_apply (a b x : ℝ) : rightLogPotential a b x =
    -(1 / b) * Real.log x - (1 / (a - b)) * Real.log (1 - x) +
      (a / (b * (a - b))) * Real.log (b - a * x) := by rfl
private lemma rightLogPotential_eq_dual (a b x : ℝ) :
    rightLogPotential a b x = leftLogPotential a (a - b) (1 - x) := by
  rw [rightLogPotential_apply, leftLogPotential_apply, sub_sub_cancel, sub_sub_cancel,
    show a * (1 - x) - (a - b) = b - a * x by ring]; ring
private lemma oneDimReplicatorVec_dual (a b x : ℝ) :
    oneDimReplicatorVec a (a - b) (1 - x) = -oneDimReplicatorVec a b x := by
  simp only [oneDimReplicatorVec_apply]; ring
private lemma one_sub_mem_Ioo_dual {a b x : ℝ} (hb : 0 < b) (hba : b < a)
    (hx : x ∈ Ioo 0 (b / a)) : 1 - x ∈ Ioo ((a - b) / a) 1 :=
  ⟨by rw [sub_div, div_self (hb.trans hba).ne']; linarith [hx.2], by linarith [hx.1]⟩
/-- Derivative of `leftLogPotential a b` on `(b / a, 1)` under `0 < b < a`. -/
theorem hasDerivAt_leftLogPotential {a b x : ℝ} (hb : 0 < b) (hba : b < a)
    (hx : x ∈ Ioo (b / a) 1) :
    HasDerivAt (leftLogPotential a b) (1 / oneDimReplicatorVec a b x) x := by
  have hx0 : 0 < x := (div_mem_Ioo_of_coord hb hba).1.trans hx.1
  have haxb : 0 < a * x - b := by linarith [(div_lt_iff₀' (hb.trans hba)).mp hx.1]
  have hd := ((((hasDerivAt_id' x).log hx0.ne').const_mul (-(1 / b))).fun_sub
    ((((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x)).log
      (sub_pos.mpr hx.2).ne').const_mul (1 / (a - b)))).fun_add
    (((((hasDerivAt_id' x).const_mul a).sub_const b).log haxb.ne').const_mul (a / (b * (a - b))))
  refine (hd.congr_of_eventuallyEq (Eventually.of_forall fun y ↦
    leftLogPotential_apply a b y)).congr_deriv ?_
  rw [oneDimReplicatorVec_apply,
    oneDim_partial_fraction hb.ne' hba.ne' hx0.ne' hx.2.ne (by linarith)]; ring
/-- Derivative of `rightLogPotential a b` on `(0, b / a)` under `0 < b < a`. -/
theorem hasDerivAt_rightLogPotential {a b x : ℝ} (hb : 0 < b) (hba : b < a)
    (hx : x ∈ Ioo 0 (b / a)) :
    HasDerivAt (rightLogPotential a b) (1 / oneDimReplicatorVec a b x) x :=
  (((hasDerivAt_leftLogPotential (sub_pos.mpr hba) (by linarith) (one_sub_mem_Ioo_dual hb hba
    hx)).comp x ((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x))).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ rightLogPotential_eq_dual a b y)).congr_deriv
    (by rw [oneDimReplicatorVec_dual]; ring)
private lemma eq_of_hasDerivAt_zero_uIcc {g : ℝ → ℝ} {t : ℝ}
    (hd : ∀ s ∈ uIcc 0 t, HasDerivAt g 0 s) : g t = g 0 := by
  have hle (u v : ℝ) (huv : u ≤ v) (h : ∀ s ∈ Icc u v, HasDerivAt g 0 s) : g v = g u :=
    (eq_or_lt_of_le huv).elim (fun heq ↦ heq ▸ rfl) fun hlt ↦ by
      obtain ⟨c, hc, hsl⟩ := exists_deriv_eq_slope g hlt
        (fun s hs ↦ (h s hs).continuousAt.continuousWithinAt)
        (fun s hs ↦ (h s ⟨hs.1.le, hs.2.le⟩).differentiableAt.differentiableWithinAt)
      rw [(h c ⟨hc.1.le, hc.2.le⟩).deriv] at hsl; field_simp [sub_ne_zero.mpr hlt.ne'] at hsl
      linarith
  exact (le_total 0 t).elim (fun ht ↦ hle 0 t ht fun s hs ↦ hd s (by rwa [uIcc_of_le ht]))
    fun ht ↦ (hle t 0 ht fun s hs ↦ hd s (by rwa [uIcc_of_ge ht])).symm
private lemma exp_mul_leftLogPotential {a b y : ℝ} (hb : 0 < b) (hba : b < a)
    (hy : y ∈ Ioo (b / a) 1) : Real.exp (b * (a - b) * leftLogPotential a b y) =
      (a * y - b) ^ a / (y ^ (a - b) * (1 - y) ^ b) := by
  have hy0 : 0 < y := (div_mem_Ioo_of_coord hb hba).1.trans hy.1
  have hayb : 0 < a * y - b := by linarith [(div_lt_iff₀' (hb.trans hba)).mp hy.1]
  rw [show b * (a - b) * leftLogPotential a b y = Real.log (a * y - b) * a -
      (Real.log y * (a - b) + Real.log (1 - y) * b) by
    rw [leftLogPotential_apply]; field_simp [hb.ne', (sub_pos.mpr hba).ne']; ring, Real.exp_sub,
    Real.exp_add, ← Real.rpow_def_of_pos hayb, ← Real.rpow_def_of_pos hy0,
    ← Real.rpow_def_of_pos (sub_pos.mpr hy.2)]
/-- Implicit power-law conservation for solutions in `(b₁ / a₁, 1)` under `0 < b₁ < a₁`. -/
theorem oneDim_left_power_law {a₁ b₁ t : ℝ} {x : ℝ → ℝ} (hb₁ : 0 < b₁) (hba₁ : b₁ < a₁)
    (hmem : ∀ s ∈ uIcc 0 t, x s ∈ Ioo (b₁ / a₁) 1)
    (hode : ∀ s ∈ uIcc 0 t, HasDerivAt x (oneDimReplicatorVec a₁ b₁ (x s)) s) :
    (a₁ * x t - b₁) ^ a₁ / (x t ^ (a₁ - b₁) * (1 - x t) ^ b₁) =
      ((a₁ * x 0 - b₁) ^ a₁ / (x 0 ^ (a₁ - b₁) * (1 - x 0) ^ b₁)) *
        Real.exp (b₁ * (a₁ - b₁) * t) := by
  have hpot : leftLogPotential a₁ b₁ (x t) - t = leftLogPotential a₁ b₁ (x 0) - 0 :=
    eq_of_hasDerivAt_zero_uIcc fun s hs ↦
      (((hasDerivAt_leftLogPotential hb₁ hba₁ (hmem s hs)).comp s (hode s hs)).fun_sub
        (hasDerivAt_id' s)).congr_deriv (by rw [one_div_mul_cancel
          (oneDimReplicatorVec_pos_of_coord_right hb₁ hba₁ (hmem s hs)).ne', sub_self])
  rw [← exp_mul_leftLogPotential hb₁ hba₁ (hmem t right_mem_uIcc),
    ← exp_mul_leftLogPotential hb₁ hba₁ (hmem 0 left_mem_uIcc), ← Real.exp_add]
  congr 1; linear_combination b₁ * (a₁ - b₁) * hpot
/-- Implicit power-law conservation for solutions in `(0, b₂ / a₂)` under `0 < b₂ < a₂`. -/
theorem oneDim_right_power_law {a₂ b₂ t : ℝ} {x : ℝ → ℝ} (hb₂ : 0 < b₂) (hba₂ : b₂ < a₂)
    (hmem : ∀ s ∈ uIcc 0 t, x s ∈ Ioo 0 (b₂ / a₂))
    (hode : ∀ s ∈ uIcc 0 t, HasDerivAt x (oneDimReplicatorVec a₂ b₂ (x s)) s) :
    (b₂ - a₂ * x t) ^ a₂ / (x t ^ (a₂ - b₂) * (1 - x t) ^ b₂) =
      ((b₂ - a₂ * x 0) ^ a₂ / (x 0 ^ (a₂ - b₂) * (1 - x 0) ^ b₂)) *
        Real.exp (b₂ * (a₂ - b₂) * t) := by
  have hdual := oneDim_left_power_law (a₁ := a₂) (b₁ := a₂ - b₂) (x := fun s ↦ 1 - x s)
    (sub_pos.mpr hba₂) (by linarith) (fun s hs ↦ one_sub_mem_Ioo_dual hb₂ hba₂ (hmem s hs))
    (fun s hs ↦ ((hasDerivAt_const s (1 : ℝ)).fun_sub (hode s hs)).congr_deriv
      (by rw [oneDimReplicatorVec_dual]; ring))
  simpa only [sub_sub_cancel, show ∀ y : ℝ, a₂ * (1 - y) - (a₂ - b₂) = b₂ - a₂ * y from
    fun _ ↦ by ring, show (a₂ - b₂) * b₂ = b₂ * (a₂ - b₂) by ring,
    mul_comm ((1 - x t) ^ b₂), mul_comm ((1 - x 0) ^ b₂)] using hdual
/-- Exact rightward transit time from `b₁ / a₁ + ε` to `b₂ / a₂ - δ` under `(a₁, b₁)`. -/
noncomputable def transitTimeLeft (a₁ b₁ a₂ b₂ ε δ : ℝ) : ℝ := (1 / (b₁ * (a₁ - b₁))) *
  (a₁ * (Real.log (a₁ * (b₂ / a₂) - a₁ * δ - b₁) - Real.log (a₁ * ε)) + (a₁ - b₁) *
    (Real.log (b₁ / a₁ + ε) - Real.log (b₂ / a₂ - δ)) + b₁ * (Real.log (1 - b₁ / a₁ - ε) -
    Real.log (1 - b₂ / a₂ + δ)))
theorem transitTimeLeft_def (a₁ b₁ a₂ b₂ : ℝ) : transitTimeLeft a₁ b₁ a₂ b₂ = fun ε δ ↦
    (1 / (b₁ * (a₁ - b₁))) * (a₁ * (Real.log (a₁ * (b₂ / a₂) - a₁ * δ - b₁) - Real.log (a₁ * ε)) +
      (a₁ - b₁) * (Real.log (b₁ / a₁ + ε) - Real.log (b₂ / a₂ - δ)) + b₁ *
      (Real.log (1 - b₁ / a₁ - ε) - Real.log (1 - b₂ / a₂ + δ))) := by rfl
@[simp, grind =] theorem transitTimeLeft_apply (a₁ b₁ a₂ b₂ ε δ : ℝ) :
    transitTimeLeft a₁ b₁ a₂ b₂ ε δ = (1 / (b₁ * (a₁ - b₁))) * (a₁ *
      (Real.log (a₁ * (b₂ / a₂) - a₁ * δ - b₁) - Real.log (a₁ * ε)) + (a₁ - b₁) *
      (Real.log (b₁ / a₁ + ε) - Real.log (b₂ / a₂ - δ)) + b₁ * (Real.log (1 - b₁ / a₁ - ε) -
      Real.log (1 - b₂ / a₂ + δ))) := by rfl
/-- Exact leftward transit time from `b₂ / a₂ - δ` to `b₁ / a₁ + ε` under `(a₂, b₂)`. -/
noncomputable def transitTimeRight (a₁ b₁ a₂ b₂ ε δ : ℝ) : ℝ := (1 / (b₂ * (a₂ - b₂))) *
  (a₂ * (Real.log (b₂ - a₂ * (b₁ / a₁) - a₂ * ε) - Real.log (a₂ * δ)) + (a₂ - b₂) *
    (Real.log (b₂ / a₂ - δ) - Real.log (b₁ / a₁ + ε)) + b₂ * (Real.log (1 - b₂ / a₂ + δ) -
    Real.log (1 - b₁ / a₁ - ε)))
theorem transitTimeRight_def (a₁ b₁ a₂ b₂ : ℝ) : transitTimeRight a₁ b₁ a₂ b₂ = fun ε δ ↦
    (1 / (b₂ * (a₂ - b₂))) * (a₂ * (Real.log (b₂ - a₂ * (b₁ / a₁) - a₂ * ε) - Real.log (a₂ * δ)) +
      (a₂ - b₂) * (Real.log (b₂ / a₂ - δ) - Real.log (b₁ / a₁ + ε)) + b₂ *
      (Real.log (1 - b₂ / a₂ + δ) - Real.log (1 - b₁ / a₁ - ε))) := by rfl
@[simp, grind =] theorem transitTimeRight_apply (a₁ b₁ a₂ b₂ ε δ : ℝ) :
    transitTimeRight a₁ b₁ a₂ b₂ ε δ = (1 / (b₂ * (a₂ - b₂))) * (a₂ *
      (Real.log (b₂ - a₂ * (b₁ / a₁) - a₂ * ε) - Real.log (a₂ * δ)) + (a₂ - b₂) *
      (Real.log (b₂ / a₂ - δ) - Real.log (b₁ / a₁ + ε)) + b₂ * (Real.log (1 - b₂ / a₂ + δ) -
      Real.log (1 - b₁ / a₁ - ε))) := by rfl
private lemma strictMonoOn_leftLogPotential {a b : ℝ} (hb : 0 < b) (hba : b < a) :
    StrictMonoOn (leftLogPotential a b) (Ioo (b / a) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo (b / a) 1)
    (fun x hx ↦ (hasDerivAt_leftLogPotential hb hba hx).continuousAt.continuousWithinAt) ?_
  rw [interior_Ioo]; intro x hx; rw [(hasDerivAt_leftLogPotential hb hba hx).deriv]
  exact one_div_pos.mpr (oneDimReplicatorVec_pos_of_coord_right hb hba hx)
private lemma transitTimeLeft_eq_sub_pot {a₁ b₁ a₂ b₂ ε δ : ℝ} (hb₁ : 0 < b₁) (hba₁ : b₁ < a₁) :
    transitTimeLeft a₁ b₁ a₂ b₂ ε δ =
      leftLogPotential a₁ b₁ (b₂ / a₂ - δ) - leftLogPotential a₁ b₁ (b₁ / a₁ + ε) := by
  rw [transitTimeLeft_apply, leftLogPotential_apply, leftLogPotential_apply,
    show a₁ * (b₂ / a₂ - δ) - b₁ = a₁ * (b₂ / a₂) - a₁ * δ - b₁ by ring,
    show a₁ * (b₁ / a₁ + ε) - b₁ = a₁ * ε by field_simp [(hb₁.trans hba₁).ne']; ring,
    show 1 - (b₂ / a₂ - δ) = 1 - b₂ / a₂ + δ by ring, show 1 - (b₁ / a₁ + ε) =
      1 - b₁ / a₁ - ε by ring]; field_simp [hb₁.ne', (sub_pos.mpr hba₁).ne']; ring
/-- `transitTimeLeft` equals the `leftLogPotential a₁ b₁` increment and is strictly positive. -/
theorem transitTimeLeft_eq_sub_and_pos {a₁ b₁ a₂ b₂ ε δ : ℝ} (hb₁ : 0 < b₁) (hba₁ : b₁ < a₁)
    (hb₂ : 0 < b₂) (hba₂ : b₂ < a₂) (_hlt : b₁ / a₁ < b₂ / a₂) (hε : 0 < ε) (hδ : 0 < δ)
    (hgap : ε + δ < b₂ / a₂ - b₁ / a₁) : transitTimeLeft a₁ b₁ a₂ b₂ ε δ =
      leftLogPotential a₁ b₁ (b₂ / a₂ - δ) - leftLogPotential a₁ b₁ (b₁ / a₁ + ε) ∧
    0 < transitTimeLeft a₁ b₁ a₂ b₂ ε δ := by
  have hb2lt1 := (div_mem_Ioo_of_coord hb₂ hba₂).2
  have heq := transitTimeLeft_eq_sub_pot (a₂ := a₂) (b₂ := b₂) (ε := ε) (δ := δ) hb₁ hba₁
  exact ⟨heq, heq.symm ▸ sub_pos.mpr (strictMonoOn_leftLogPotential hb₁ hba₁
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith))⟩
/-- `transitTimeRight` equals the `rightLogPotential a₂ b₂` increment and is strictly positive. -/
theorem transitTimeRight_eq_sub_and_pos {a₁ b₁ a₂ b₂ ε δ : ℝ} (hb₁ : 0 < b₁) (hba₁ : b₁ < a₁)
    (hb₂ : 0 < b₂) (hba₂ : b₂ < a₂) (_hlt : b₁ / a₁ < b₂ / a₂) (hε : 0 < ε) (hδ : 0 < δ)
    (hgap : ε + δ < b₂ / a₂ - b₁ / a₁) : transitTimeRight a₁ b₁ a₂ b₂ ε δ =
      rightLogPotential a₂ b₂ (b₁ / a₁ + ε) - rightLogPotential a₂ b₂ (b₂ / a₂ - δ) ∧
    0 < transitTimeRight a₁ b₁ a₂ b₂ ε δ := by
  have hb1gt0 := (div_mem_Ioo_of_coord hb₁ hba₁).1
  have heq : transitTimeRight a₁ b₁ a₂ b₂ ε δ =
      rightLogPotential a₂ b₂ (b₁ / a₁ + ε) - rightLogPotential a₂ b₂ (b₂ / a₂ - δ) := by
    rw [transitTimeRight_apply, rightLogPotential_apply, rightLogPotential_apply,
      show b₂ - a₂ * (b₁ / a₁ + ε) = b₂ - a₂ * (b₁ / a₁) - a₂ * ε by ring,
      show b₂ - a₂ * (b₂ / a₂ - δ) = a₂ * δ by field_simp [(hb₂.trans hba₂).ne']; ring,
      show 1 - (b₂ / a₂ - δ) = 1 - b₂ / a₂ + δ by ring, show 1 - (b₁ / a₁ + ε) =
        1 - b₁ / a₁ - ε by ring]; field_simp [hb₂.ne', (sub_pos.mpr hba₂).ne']; ring
  refine ⟨heq, ?_⟩; rw [heq, rightLogPotential_eq_dual, rightLogPotential_eq_dual, sub_pos]
  exact strictMonoOn_leftLogPotential (sub_pos.mpr hba₂) (by linarith)
    (one_sub_mem_Ioo_dual hb₂ hba₂ ⟨by linarith, by linarith⟩)
    (one_sub_mem_Ioo_dual hb₂ hba₂ ⟨by linarith, by linarith⟩) (by linarith)
private lemma tendsto_add_atTop_of_nhds {l : Filter ℝ} {f g : ℝ → ℝ} {c : ℝ}
    (hf : Tendsto f l (𝓝 c)) (hg : Tendsto g l atTop) : Tendsto (fun x ↦ f x + g x) l atTop := by
  rw [Filter.tendsto_atTop]; intro M; filter_upwards [hf.eventually (Ioi_mem_nhds (sub_one_lt c)),
    Filter.tendsto_atTop.mp hg (M - (c - 1))] with x hfx hgx; linarith [mem_Ioi.mp hfx]
private lemma tendsto_nhdsNE_zero_of_cont {s : Set ℝ} {x₀ : ℝ} {φ : ℝ → ℝ} (hφ : Continuous φ)
    (h0 : φ x₀ = 0) (hne : ∀ x ∈ s, φ x ≠ 0) : Tendsto φ (𝓝[s] x₀) (𝓝[≠] 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (h0 ▸ hφ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (eventually_nhdsWithin_of_forall hne)
private lemma tendsto_leftLogPotential_bot {a b : ℝ} (hb : 0 < b) (hba : b < a) :
    Tendsto (leftLogPotential a b) (𝓝[>] (b / a)) atBot := by
  have ha : 0 < a := hb.trans hba; obtain ⟨h0, h1⟩ := div_mem_Ioo_of_coord hb hba
  have hfin : ContinuousAt (fun x : ℝ ↦ -(1 / b) * Real.log x - (1 / (a - b)) * Real.log (1 - x))
      (b / a) := (continuousAt_const.mul (Real.continuousAt_log h0.ne')).sub
    (continuousAt_const.mul ((Real.continuousAt_log (sub_pos.mpr h1).ne').comp
      (f := fun x : ℝ ↦ 1 - x) (by fun_prop)))
  have hlin := tendsto_nhdsNE_zero_of_cont (s := Ioi (b / a)) (x₀ := b / a)
    (φ := fun x : ℝ ↦ a * x - b) (by fun_prop) (by rw [mul_div_cancel₀ _ ha.ne', sub_self])
    fun x hx ↦ (sub_pos.mpr ((div_lt_iff₀' ha).mp hx)).ne'
  rw [← tendsto_neg_atTop_iff]; refine (tendsto_add_atTop_of_nhds
    (hfin.neg.tendsto.mono_left nhdsWithin_le_nhds) (Filter.Tendsto.const_mul_atBot_of_neg
      (neg_neg_of_pos (div_pos ha (mul_pos hb (sub_pos.mpr hba))))
      (Real.tendsto_log_nhdsNE_zero.comp hlin))).congr
    fun x ↦ by dsimp [Function.comp_def]; rw [leftLogPotential_apply]; ring
private lemma tendsto_leftLogPotential_top {a b : ℝ} (_hb : 0 < b) (hba : b < a) :
    Tendsto (leftLogPotential a b) (𝓝[<] 1) atTop := by
  have hfin : ContinuousAt (fun x : ℝ ↦ -(1 / b) * Real.log x +
      (a / (b * (a - b))) * Real.log (a * x - b)) 1 :=
    (continuousAt_const.mul (Real.continuousAt_log one_ne_zero)).add
      (continuousAt_const.mul ((Real.continuousAt_log (by linarith : a * 1 - b ≠ 0)).comp
        (f := fun x : ℝ ↦ a * x - b) (by fun_prop)))
  have hlin := tendsto_nhdsNE_zero_of_cont (s := Iio 1) (x₀ := 1) (φ := fun x : ℝ ↦ 1 - x)
    (by fun_prop) (sub_self 1) fun x hx ↦ sub_ne_zero.mpr (mem_Iio.mp hx).ne'
  refine (tendsto_add_atTop_of_nhds (hfin.tendsto.mono_left nhdsWithin_le_nhds)
    (Filter.Tendsto.const_mul_atBot_of_neg (neg_neg_of_pos (one_div_pos.mpr (sub_pos.mpr hba)))
      (Real.tendsto_log_nhdsNE_zero.comp hlin))).congr
    fun x ↦ by dsimp [Function.comp_def]; rw [leftLogPotential_apply]; ring
private lemma exists_left_ode_arc {a b x₀ : ℝ} (hb : 0 < b) (hba : b < a)
    (hx₀ : x₀ ∈ Ioo (b / a) 1) : ∃ u : ℝ → ℝ, u 0 = x₀ ∧ StrictMono u ∧ Continuous u ∧
      (∀ x₁ ∈ Ioo (b / a) 1, u (leftLogPotential a b x₁ - leftLogPotential a b x₀) = x₁) ∧
      (∀ s, HasDerivAt u (oneDimReplicatorVec a b (u s)) s) := by
  let p := b / a; have hpq : p < 1 := (div_mem_Ioo_of_coord hb hba).2
  let f := leftLogPotential a b; have hf_mono := strictMonoOn_leftLogPotential hb hba
  have hf_cont : ContinuousOn f (Ioo p 1) :=
    fun x hx ↦ (hasDerivAt_leftLogPotential hb hba hx).continuousAt.continuousWithinAt
  have hsurj : ∀ y : ℝ, ∃ x ∈ Ioo p 1, f x = y := fun y ↦ by
    have _ : (𝓝[>] p).NeBot := nhdsGT_neBot p; have _ : (𝓝[<] (1 : ℝ)).NeBot := nhdsLT_neBot 1
    obtain ⟨x₁, hx₁, hfx₁⟩ := (Filter.eventually_and.mpr ⟨Ioo_mem_nhdsGT hpq,
      Filter.tendsto_atBot.mp (tendsto_leftLogPotential_bot hb hba) (y - 1)⟩).exists
    obtain ⟨x₂, hx₂, hfx₂⟩ := (Filter.eventually_and.mpr ⟨Ioo_mem_nhdsLT hpq,
      Filter.tendsto_atTop.mp (tendsto_leftLogPotential_top hb hba) (y + 1)⟩).exists
    have hx12 : x₁ < x₂ := lt_of_not_ge fun hge ↦ (eq_or_lt_of_le hge).elim
      (fun h ↦ by subst h; linarith) fun hlt ↦ by linarith [hf_mono hx₂ hx₁ hlt]
    have hsub : Icc x₁ x₂ ⊆ Ioo p 1 := fun z hz ↦ ⟨hx₁.1.trans_le hz.1, hz.2.trans_lt hx₂.2⟩
    obtain ⟨x, hxm, hfx⟩ : y ∈ f '' Ioo x₁ x₂ :=
      intermediate_value_Ioo hx12.le (hf_cont.mono hsub) ⟨by linarith, by linarith⟩
    exact ⟨x, hsub ⟨hxm.1.le, hxm.2.le⟩, hfx⟩
  let ψ (y : ℝ) := (hsurj y).choose; have hψ_s (y : ℝ) := (hsurj y).choose_spec
  have hψ_l : ∀ x ∈ Ioo p 1, ψ (f x) = x := fun x hx ↦ hf_mono.injOn (hψ_s (f x)).1 hx (hψ_s _).2
  have hψ_m : StrictMono ψ := fun y₁ y₂ hy ↦ lt_of_not_ge fun hge ↦
    (eq_or_lt_of_le hge).elim (fun h ↦ by linarith [congrArg f h, (hψ_s y₁).2, (hψ_s y₂).2])
      fun hlt ↦ by linarith [hf_mono (hψ_s y₂).1 (hψ_s y₁).1 hlt, (hψ_s y₁).2, (hψ_s y₂).2]
  have hψ_c : Continuous ψ := continuous_iff_continuousAt.mpr fun y₀ ↦ by
    rw [Metric.continuousAt_iff]; intro ε hε; let z := ψ y₀; have hz : z ∈ Ioo p 1 := (hψ_s y₀).1
    let r := min (ε / 2) (min ((z - p) / 2) ((1 - z) / 2))
    have hr : 0 < r := lt_min (half_pos hε)
      (lt_min (half_pos (sub_pos.mpr hz.1)) (half_pos (sub_pos.mpr hz.2)))
    have hr_ε : r < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
    have hrm := min_le_right (ε / 2) (min ((z - p) / 2) ((1 - z) / 2))
    have hzL : z - r ∈ Ioo p 1 := ⟨by linarith [hz.1, hrm.trans (min_le_left _ _)],
      by linarith [hz.2]⟩
    have hzR : z + r ∈ Ioo p 1 := ⟨by linarith [hz.1],
      by linarith [hz.2, hrm.trans (min_le_right _ _)]⟩
    refine ⟨min (y₀ - f (z - r)) (f (z + r) - y₀), lt_min (sub_pos.mpr ((hψ_s y₀).2 ▸
      hf_mono hzL hz (by linarith))) (sub_pos.mpr ((hψ_s y₀).2 ▸ hf_mono hz hzR (by linarith))),
      fun y hy ↦ ?_⟩
    rw [Real.dist_eq, abs_lt] at hy ⊢
    have h1 : z - r < ψ y := hψ_l (z - r) hzL ▸ hψ_m
      (by linarith [min_le_left (y₀ - f (z - r)) (f (z + r) - y₀)])
    have h2 : ψ y < z + r := hψ_l (z + r) hzR ▸ hψ_m
      (by linarith [min_le_right (y₀ - f (z - r)) (f (z + r) - y₀)])
    exact ⟨by dsimp [z] at h1; linarith, by dsimp [z] at h2; linarith⟩
  have hψ_d : ∀ y, HasDerivAt ψ (oneDimReplicatorVec a b (ψ y)) y := fun y ↦ by
    simpa only [one_div, inv_inv] using HasDerivAt.of_local_left_inverse hψ_c.continuousAt
      (hasDerivAt_leftLogPotential hb hba (hψ_s y).1)
      (one_div_ne_zero (oneDimReplicatorVec_pos_of_coord_right hb hba (hψ_s y).1).ne')
      (Eventually.of_forall fun z ↦ (hψ_s z).2)
  refine ⟨fun s ↦ ψ (f x₀ + s), by dsimp; rw [add_zero, hψ_l x₀ hx₀], fun _ _ hs ↦ hψ_m
    (by linarith), hψ_c.comp (by fun_prop),
    fun x₁ hx₁ ↦ by dsimp; rw [add_sub_cancel, hψ_l x₁ hx₁], fun s ↦ ?_⟩
  simpa only [Function.comp_def, mul_one] using
    (hψ_d (f x₀ + s)).comp s ((hasDerivAt_id' s).const_add (f x₀))
/-- General periodic switched trapping starting from `(a₁, b₁)` at `x 0 = b₁ / a₁ + ε`. -/
theorem exists_periodic_trapped_from_left {a₁ b₁ a₂ b₂ ε δ : ℝ} (hb₁ : 0 < b₁) (hba₁ : b₁ < a₁)
    (hb₂ : 0 < b₂) (hba₂ : b₂ < a₂) (hlt : b₁ / a₁ < b₂ / a₂) (hε : 0 < ε) (hδ : 0 < δ)
    (hgap : ε + δ < b₂ / a₂ - b₁ / a₁) :
    let t_l := transitTimeLeft a₁ b₁ a₂ b₂ ε δ; let t_r := transitTimeRight a₁ b₁ a₂ b₂ ε δ
    ∃ x : ℝ → ℝ, x 0 = b₁ / a₁ + ε ∧ (∀ k : ℤ, x ((k : ℝ) * (t_l + t_r) + t_l) = b₂ / a₂ - δ) ∧
      Continuous x ∧ Function.Periodic x (t_l + t_r) ∧
      (∀ k : ℤ, ∀ t ∈ Ioo ((k : ℝ) * (t_l + t_r)) ((k : ℝ) * (t_l + t_r) + t_l),
        twoPhaseSwitch t_l t_r t = 0 ∧ HasDerivAt x (oneDimReplicatorVec a₁ b₁ (x t)) t) ∧
      (∀ k : ℤ, ∀ t ∈ Ioo ((k : ℝ) * (t_l + t_r) + t_l) (((k : ℝ) + 1) * (t_l + t_r)),
        twoPhaseSwitch t_l t_r t = 1 ∧ HasDerivAt x (oneDimReplicatorVec a₂ b₂ (x t)) t) ∧
      (∀ t : ℝ, (b₁ / a₁ + ε ≤ x t ∧ x t ≤ b₂ / a₂ - δ) ∧ x t ∈ Ioo (b₁ / a₁) (b₂ / a₂)) := by
  intro t_l t_r; obtain ⟨ht_l_eq, ht_l⟩ :=
    transitTimeLeft_eq_sub_and_pos hb₁ hba₁ hb₂ hba₂ hlt hε hδ hgap
  obtain ⟨ht_r_eq, ht_r⟩ := transitTimeRight_eq_sub_and_pos hb₁ hba₁ hb₂ hba₂ hlt hε hδ hgap
  have hP : 0 < t_l + t_r := add_pos ht_l ht_r
  have hb1_0 := (div_mem_Ioo_of_coord hb₁ hba₁).1; have hb2_1 := (div_mem_Ioo_of_coord hb₂ hba₂).2
  obtain ⟨uL, huL0, huL_m, huL_c, huL_hit, huL_d⟩ :=
    exists_left_ode_arc (x₀ := b₁ / a₁ + ε) hb₁ hba₁ ⟨by linarith, by linarith⟩
  obtain ⟨v, hv0, hv_m, hv_c, hv_hit, hv_d⟩ := exists_left_ode_arc (sub_pos.mpr hba₂)
    (by linarith) (one_sub_mem_Ioo_dual (x := b₂ / a₂ - δ) hb₂ hba₂ ⟨by linarith, by linarith⟩)
  have huLt : uL t_l = b₂ / a₂ - δ := by
    dsimp [t_l]; rw [ht_l_eq]; exact huL_hit (b₂ / a₂ - δ) ⟨by linarith, by linarith⟩
  let uR (s : ℝ) := 1 - v s
  have huR0 : uR 0 = b₂ / a₂ - δ := by dsimp [uR]; rw [hv0, sub_sub_cancel]
  have huRt : uR t_r = b₁ / a₁ + ε := by
    dsimp [uR, t_r]; rw [ht_r_eq, rightLogPotential_eq_dual, rightLogPotential_eq_dual,
      hv_hit _ (one_sub_mem_Ioo_dual (x := b₁ / a₁ + ε) hb₂ hba₂ ⟨by linarith, by linarith⟩),
      sub_sub_cancel]
  have huR_d : ∀ s, HasDerivAt uR (oneDimReplicatorVec a₂ b₂ (uR s)) s := fun s ↦
    ((hasDerivAt_const s (1 : ℝ)).fun_sub (hv_d s)).congr_deriv
      (by dsimp [uR]; simp only [oneDimReplicatorVec_apply]; ring)
  let φ : ℝ → ℝ := ODE.glueTwoPiece t_l uL (fun s ↦ uR (s - t_l))
  have hφ_cont : Continuous φ := ODE.continuous_glueTwoPiece huL_c.continuousOn
    ((continuous_const.sub hv_c).comp (continuous_id.sub continuous_const)).continuousOn
    (by rw [huLt, sub_self, huR0])
  have hφ0 : φ 0 = b₁ / a₁ + ε := by dsimp only [φ]; rw [ODE.glueTwoPiece_of_lt ht_l, huL0]
  have hφtl : φ t_l = b₂ / a₂ - δ := by dsimp only [φ]; rw [ODE.glueTwoPiece_at, sub_self, huR0]
  have hφP : φ (t_l + t_r) = b₁ / a₁ + ε := by dsimp only [φ]; rw [ODE.glueTwoPiece_of_ge
    (by linarith), add_sub_cancel_left, huRt]
  let x : ℝ → ℝ := ODE.periodicExtendIco (t_l + t_r) φ
  have hcell : ∀ (k : ℤ) (s : ℝ), s - (k : ℝ) * (t_l + t_r) ∈ Ico 0 (t_l + t_r) →
      x s = φ (s - (k : ℝ) * (t_l + t_r)) := fun k s hs ↦ by
    have h1 := ODE.periodicExtendIco_add_int_mul hP φ (s - (k : ℝ) * (t_l + t_r)) k
    rw [sub_add_cancel] at h1; exact h1.trans (ODE.periodicExtendIco_eq_of_mem_Ico hP φ hs)
  have hode : ∀ {a b c : ℝ} {u : ℝ → ℝ} {I : Set ℝ}, IsOpen I →
      (∀ s, HasDerivAt u (oneDimReplicatorVec a b (u s)) s) → (∀ s ∈ I, x s = u (s - c)) →
      ∀ t ∈ I, HasDerivAt x (oneDimReplicatorVec a b (x t)) t := fun hI hu heq t ht ↦
    ((HasDerivAt.comp t (h₂ := _) (h := fun s ↦ s - _) (hu _)
      ((hasDerivAt_id' t).sub_const _)).congr_deriv
      (by rw [← heq t ht]; ring)).congr_of_eventuallyEq (Eventually.mono (hI.mem_nhds ht) heq)
  refine ⟨x, by dsimp only [x]; rw [ODE.periodicExtendIco_eq_of_mem_Ico hP φ ⟨le_rfl, hP⟩, hφ0],
    fun k ↦ by rw [hcell k _ ⟨by linarith, by linarith⟩, add_sub_cancel_left, hφtl],
    ODE.continuous_periodicExtendIco hP hφ_cont.continuousOn (hφ0.trans hφP.symm),
    ODE.periodic_periodicExtendIco hP φ, fun k t ht ↦ ⟨twoPhaseSwitch_eq_zero_of_mem ht_l ht_r k
      ht.1.le ht.2, hode isOpen_Ioo huL_d (fun s hs ↦ (hcell k s ⟨by linarith [hs.1],
      by linarith [hs.2]⟩).trans (ODE.glueTwoPiece_of_lt (by linarith [hs.2]) _ _)) t ht⟩,
    fun k t ht ↦ ⟨twoPhaseSwitch_eq_one_of_mem ht_l ht_r k ht.1.le ht.2, hode isOpen_Ioo huR_d
      (c := (k : ℝ) * (t_l + t_r) + t_l) (fun s hs ↦ by
        rw [hcell k s ⟨by linarith [hs.1], by linarith [hs.2]⟩]; dsimp only [φ]
        rw [ODE.glueTwoPiece_of_ge (by linarith [hs.1]), sub_sub]) t ht⟩, fun t ↦ ?_⟩
  let r := t - (⌊t / (t_l + t_r)⌋ : ℝ) * (t_l + t_r)
  have hr : r ∈ Ico 0 (t_l + t_r) := ODE.sub_floor_div_mul_mem_Ico hP t
  have hbd : b₁ / a₁ + ε ≤ φ r ∧ φ r ≤ b₂ / a₂ - δ := by
    dsimp only [φ]; by_cases hlt_r : r < t_l
    · rw [ODE.glueTwoPiece_of_lt hlt_r]
      exact ⟨huL0 ▸ huL_m.monotone hr.1, huLt ▸ huL_m.monotone hlt_r.le⟩
    · push Not at hlt_r; rw [ODE.glueTwoPiece_of_ge hlt_r]; dsimp [uR] at huRt huR0 ⊢
      exact ⟨by linarith [hv_m.monotone (by linarith [hr.2] : r - t_l ≤ t_r)],
        by linarith [hv_m.monotone (by linarith [hlt_r] : (0 : ℝ) ≤ r - t_l)]⟩
  exact show (b₁ / a₁ + ε ≤ φ r ∧ φ r ≤ b₂ / a₂ - δ) ∧ φ r ∈ Ioo (b₁ / a₁) (b₂ / a₂) from
    ⟨hbd, ⟨by linarith [hbd.1], by linarith [hbd.2]⟩⟩
/-- General periodic switched trapping starting from `(a₂, b₂)` at `y 0 = b₂ / a₂ - δ`. -/
theorem exists_periodic_trapped_from_right {a₁ b₁ a₂ b₂ ε δ : ℝ} (hb₁ : 0 < b₁) (hba₁ : b₁ < a₁)
    (hb₂ : 0 < b₂) (hba₂ : b₂ < a₂) (hlt : b₁ / a₁ < b₂ / a₂) (hε : 0 < ε) (hδ : 0 < δ)
    (hgap : ε + δ < b₂ / a₂ - b₁ / a₁) :
    let t_l := transitTimeLeft a₁ b₁ a₂ b₂ ε δ; let t_r := transitTimeRight a₁ b₁ a₂ b₂ ε δ
    ∃ y : ℝ → ℝ, y 0 = b₂ / a₂ - δ ∧ (∀ k : ℤ, y ((k : ℝ) * (t_r + t_l) + t_r) = b₁ / a₁ + ε) ∧
      Continuous y ∧ Function.Periodic y (t_r + t_l) ∧
      (∀ k : ℤ, ∀ t ∈ Ioo ((k : ℝ) * (t_r + t_l)) ((k : ℝ) * (t_r + t_l) + t_r),
        twoPhaseSwitch t_r t_l t = 0 ∧ HasDerivAt y (oneDimReplicatorVec a₂ b₂ (y t)) t) ∧
      (∀ k : ℤ, ∀ t ∈ Ioo ((k : ℝ) * (t_r + t_l) + t_r) (((k : ℝ) + 1) * (t_r + t_l)),
        twoPhaseSwitch t_r t_l t = 1 ∧ HasDerivAt y (oneDimReplicatorVec a₁ b₁ (y t)) t) ∧
      (∀ t : ℝ, (b₁ / a₁ + ε ≤ y t ∧ y t ≤ b₂ / a₂ - δ) ∧ y t ∈ Ioo (b₁ / a₁) (b₂ / a₂)) := by
  intro t_l t_r; have ht_l := (transitTimeLeft_eq_sub_and_pos hb₁ hba₁ hb₂ hba₂ hlt hε hδ hgap).2
  have ht_r := (transitTimeRight_eq_sub_and_pos hb₁ hba₁ hb₂ hba₂ hlt hε hδ hgap).2
  obtain ⟨x, hx0, hxtl, hxc, hxper, hx0_ode, hx1_ode, hx_bd⟩ :=
    exists_periodic_trapped_from_left hb₁ hba₁ hb₂ hba₂ hlt hε hδ hgap
  refine ⟨fun t ↦ x (t + t_l), by simpa only [Int.cast_zero, zero_mul, zero_add] using hxtl 0,
    fun k ↦ ?_, hxc.comp (by fun_prop), fun t ↦ ?_, fun k t ht ↦ ?_, fun k t ht ↦ ?_,
    fun t ↦ hx_bd (t + t_l)⟩
  · dsimp only; rw [show (k : ℝ) * (t_r + t_l) + t_r + t_l = 0 + (((k + 1 : ℤ) : ℝ) * (t_l + t_r))
      by push_cast; ring, hxper.int_mul (k + 1) 0, hx0]
  · dsimp only; rw [show t + (t_r + t_l) + t_l = (t + t_l) + (t_l + t_r) by ring]; exact hxper _
  · refine ⟨twoPhaseSwitch_eq_zero_of_mem ht_r ht_l k ht.1.le ht.2, ?_⟩
    simpa only [Function.comp_def, mul_one] using (hx1_ode k (t + t_l)
      ⟨by linarith [ht.1], by linarith [ht.2]⟩).2.comp t ((hasDerivAt_id' t).add_const t_l)
  · refine ⟨twoPhaseSwitch_eq_one_of_mem ht_r ht_l k ht.1.le ht.2, ?_⟩
    have hm : t + t_l ∈ Ioo (((k + 1 : ℤ) : ℝ) * (t_l + t_r))
      (((k + 1 : ℤ) : ℝ) * (t_l + t_r) + t_l) := by push_cast; exact ⟨by linarith [ht.1],
      by linarith [ht.2]⟩
    simpa only [Function.comp_def, mul_one] using
      (hx0_ode (k + 1) (t + t_l) hm).2.comp t ((hasDerivAt_id' t).add_const t_l)
/-! ### 3. Symmetric and Asymmetric Benchmark Models -/
private lemma tendsto_const_sub_pot_atTop {a c : ℝ} (ha : 1 < a) :
    Tendsto (fun ε : ℝ ↦ c - leftLogPotential a 1 (1 / a + ε)) (𝓝[>] 0) atTop := by
  have hc : Tendsto (fun ε : ℝ ↦ 1 / a + ε) (𝓝[>] 0) (𝓝[>] (1 / a)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by convert ((show Continuous fun ε : ℝ ↦ 1 / a + ε by fun_prop).continuousAt (x := 0)
            |>.tendsto.mono_left nhdsWithin_le_nhds) using 2; ring)
      (eventually_nhdsWithin_of_forall fun _ (hε : 0 < _) ↦ mem_Ioi.mpr (by linarith))
  exact (tendsto_add_atTop_of_nhds tendsto_const_nhds (Filter.Tendsto.const_mul_atBot_of_neg
    (r := -1) (by norm_num) ((tendsto_leftLogPotential_bot zero_lt_one ha).comp hc))).congr
    fun ε ↦ by dsimp [Function.comp_def]; ring
private lemma hasDerivAt_const_sub_pot {a c ε d : ℝ} (ha : 1 < a)
    (hm : 1 / a + ε ∈ Ioo (1 / a) 1) (hd : -(1 / oneDimReplicatorVec a 1 (1 / a + ε)) = d) :
    HasDerivAt (fun y ↦ c - leftLogPotential a 1 (1 / a + y)) d ε ∧ d < 0 :=
  ⟨(((hasDerivAt_const ε c).fun_sub ((hasDerivAt_leftLogPotential zero_lt_one ha hm).comp ε
    ((hasDerivAt_id' ε).const_add (1 / a)))).congr_deriv (by rw [← hd]; ring)), hd ▸
    neg_neg_of_pos (one_div_pos.mpr (oneDimReplicatorVec_pos_of_coord_right zero_lt_one ha hm))⟩
private lemma strictAntiOn_const_sub_pot {a m c : ℝ} (ha : 1 < a) (hm : 1 / a + m < 1) :
    StrictAntiOn (fun x ↦ c - leftLogPotential a 1 (1 / a + x)) (Ioc 0 m) :=
  fun x hx y hy hxy ↦ sub_lt_sub_left (strictMonoOn_leftLogPotential zero_lt_one ha
    ⟨by linarith [hx.1], by linarith [hx.2]⟩ ⟨by linarith [hy.1], by linarith [hy.2]⟩
    (by linarith)) c
private lemma hasDerivAt_pot3_neg {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) (1 / 3)) :
    HasDerivAt (fun y ↦ -leftLogPotential 3 1 (1 / 3 + y))
      ((1 / 2) * (-1 / (2 / 3 - z) + 2 / (1 / 3 + z) - 3 / z)) z ∧
    (1 / 2) * (-1 / (2 / 3 - z) + 2 / (1 / 3 + z) - 3 / z) < 0 := by
  simpa only [zero_sub] using hasDerivAt_const_sub_pot (a := 3) (c := 0) (ε := z)
    (d := (1 / 2) * (-1 / (2 / 3 - z) + 2 / (1 / 3 + z) - 3 / z)) (by norm_num)
    ⟨by linarith [hz.1], by linarith [hz.2]⟩ (by
      rw [oneDimReplicatorVec_apply, oneDim_partial_fraction (by norm_num) (by norm_num)
        (by linarith [hz.1]) (by linarith [hz.2]) (by linarith [hz.1]),
        show (1 : ℝ) - (1 / 3 + z) = 2 / 3 - z by ring,
        show (3 : ℝ) * (1 / 3 + z) - 1 = 3 * z by ring,
        show (1 : ℝ) / (3 * z) = (1 / 3) * (1 / z) by field_simp [hz.1.ne']]; ring)
/-- Reflection symmetry `oneDimReplicatorVec 3 2 (1 - x) = -oneDimReplicatorVec 3 1 x`. -/
theorem oneDimReplicatorVec_three_two_symm (x : ℝ) :
    oneDimReplicatorVec 3 2 (1 - x) = -oneDimReplicatorVec 3 1 x := by
  simp only [oneDimReplicatorVec_apply]; ring
/-- Implicit natural-power conservation on `(1 / 3, 1)` under `oneDimReplicatorVec 3 1`. -/
theorem oneDim_sym_left_power_law {t : ℝ} {x : ℝ → ℝ}
    (hmem : ∀ s ∈ uIcc 0 t, x s ∈ Ioo (1 / 3 : ℝ) 1)
    (hode : ∀ s ∈ uIcc 0 t, HasDerivAt x (oneDimReplicatorVec 3 1 (x s)) s) :
    (3 * x t - 1) ^ 3 / ((1 - x t) * x t ^ 2) =
      ((3 * x 0 - 1) ^ 3 / ((1 - x 0) * x 0 ^ 2)) * Real.exp (2 * t) := by
  have h := oneDim_left_power_law (a₁ := 3) (b₁ := 1) (by norm_num) (by norm_num) hmem hode
  have hp3 (u : ℝ) : u ^ (3 : ℝ) = u ^ (3 : ℕ) := by rw [← Real.rpow_natCast]; norm_num
  have hp2 (u : ℝ) : u ^ ((3 : ℝ) - 1) = u ^ (2 : ℕ) := by rw [← Real.rpow_natCast]; norm_num
  simpa only [hp3, hp2, Real.rpow_one, mul_comm (x _ ^ 2),
    show (1 : ℝ) * (3 - 1) * t = 2 * t by ring] using h
/-- Implicit natural-power conservation on `(0, 2 / 3)` under `oneDimReplicatorVec 3 2`. -/
theorem oneDim_sym_right_power_law {t : ℝ} {x : ℝ → ℝ}
    (hmem : ∀ s ∈ uIcc 0 t, x s ∈ Ioo (0 : ℝ) (2 / 3))
    (hode : ∀ s ∈ uIcc 0 t, HasDerivAt x (oneDimReplicatorVec 3 2 (x s)) s) :
    (2 - 3 * x t) ^ 3 / ((1 - x t) ^ 2 * x t) =
      ((2 - 3 * x 0) ^ 3 / ((1 - x 0) ^ 2 * x 0)) * Real.exp (2 * t) := by
  have h := oneDim_right_power_law (a₂ := 3) (b₂ := 2) (by norm_num) (by norm_num) hmem hode
  have hp3 (u : ℝ) : u ^ (3 : ℝ) = u ^ (3 : ℕ) := by rw [← Real.rpow_natCast]; norm_num
  have hp2 (u : ℝ) : u ^ (2 : ℝ) = u ^ (2 : ℕ) := by rw [← Real.rpow_natCast]; norm_num
  have hp1 (u : ℝ) : u ^ ((3 : ℝ) - 2) = u := by
    rw [show (3 : ℝ) - 2 = 1 by norm_num, Real.rpow_one]
  simpa only [hp3, hp2, hp1, mul_comm (x _), show (2 : ℝ) * (3 - 2) * t = 2 * t by ring] using h
/-- Upper switch time bound from `1 / 3 + ε` to `2 / 3` under `oneDimReplicatorVec 3 1`. -/
noncomputable def symUpperSwitchTime (ε : ℝ) : ℝ :=
  (1 / 2) * (Real.log (2 / 3 - ε) + 2 * Real.log (1 / 3 + ε) - 3 * Real.log ε - 2 * Real.log 2)
theorem symUpperSwitchTime_def : symUpperSwitchTime = fun ε ↦ (1 / 2) *
    (Real.log (2 / 3 - ε) + 2 * Real.log (1 / 3 + ε) - 3 * Real.log ε - 2 * Real.log 2) := by rfl
@[simp, grind =] theorem symUpperSwitchTime_apply (ε : ℝ) : symUpperSwitchTime ε = (1 / 2) *
    (Real.log (2 / 3 - ε) + 2 * Real.log (1 / 3 + ε) - 3 * Real.log ε - 2 * Real.log 2) := by rfl
/-- Symmetric half-period dwell time between `1 / 3 + ε` and `2 / 3 - ε` (`0 < ε < 1 / 6`). -/
noncomputable def symDwellPeriod (ε : ℝ) : ℝ := (1 / 2) *
  (3 * (Real.log (1 - 3 * ε) - Real.log (3 * ε)) + Real.log (1 / 3 + ε) - Real.log (2 / 3 - ε))
theorem symDwellPeriod_def : symDwellPeriod = fun ε ↦ (1 / 2) * (3 * (Real.log (1 - 3 * ε) -
    Real.log (3 * ε)) + Real.log (1 / 3 + ε) - Real.log (2 / 3 - ε)) := by rfl
@[simp, grind =] theorem symDwellPeriod_apply (ε : ℝ) : symDwellPeriod ε = (1 / 2) *
    (3 * (Real.log (1 - 3 * ε) - Real.log (3 * ε)) + Real.log (1 / 3 + ε) -
      Real.log (2 / 3 - ε)) := by rfl
private lemma log_div_nn {a b : ℝ} (ha : a ≠ 0 := by norm_num) (hb : b ≠ 0 := by norm_num) :
    Real.log (a / b) = Real.log a - Real.log b := Real.log_div ha hb
/-- Specialization `transitTimeLeft 3 1 3 2 ε 0 = symUpperSwitchTime ε` for `ε > 0`. -/
theorem transitTimeLeft_sym_upper {ε : ℝ} (hε : 0 < ε) :
    transitTimeLeft 3 1 3 2 ε 0 = symUpperSwitchTime ε := by
  rw [transitTimeLeft_apply, symUpperSwitchTime_apply, show (3 : ℝ) * (2 / 3) - 3 * 0 - 1 = 1 by
    ring, show (1 : ℝ) - 1 / 3 - ε = 2 / 3 - ε by ring, show (1 : ℝ) - 2 / 3 + 0 = 1 / 3 by ring,
    sub_zero, Real.log_one, Real.log_mul (by norm_num) hε.ne', log_div_nn, log_div_nn,
    Real.log_one]; ring
/-- Specialization `transitTimeLeft 3 1 3 2 ε ε = symDwellPeriod ε`. -/
theorem transitTimeLeft_sym_dwell (ε : ℝ) : transitTimeLeft 3 1 3 2 ε ε = symDwellPeriod ε := by
  rw [transitTimeLeft_apply, symDwellPeriod_apply, show (3 : ℝ) * (2 / 3) - 3 * ε - 1 = 1 - 3 * ε
    by ring, show (1 : ℝ) - 1 / 3 - ε = 2 / 3 - ε by ring, show (1 : ℝ) - 2 / 3 + ε = 1 / 3 + ε
    by ring]; ring
/-- Specialization `transitTimeRight 3 1 3 2 ε ε = symDwellPeriod ε`. -/
theorem transitTimeRight_sym_dwell (ε : ℝ) : transitTimeRight 3 1 3 2 ε ε = symDwellPeriod ε := by
  rw [transitTimeRight_apply, symDwellPeriod_apply, show (2 : ℝ) - 3 * (1 / 3) - 3 * ε = 1 - 3 * ε
    by ring, show (1 : ℝ) - 2 / 3 + ε = 1 / 3 + ε by ring, show (1 : ℝ) - 1 / 3 - ε = 2 / 3 - ε
    by ring]; ring
private lemma symUpper_eq_pot {ε : ℝ} (hε : 0 < ε) :
    symUpperSwitchTime ε = leftLogPotential 3 1 (2 / 3) - leftLogPotential 3 1 (1 / 3 + ε) := by
  rw [← transitTimeLeft_sym_upper hε, transitTimeLeft_eq_sub_pot (by norm_num) (by norm_num),
    sub_zero]
private lemma symDwell_eq_pot (ε : ℝ) :
    symDwellPeriod ε = leftLogPotential 3 1 (2 / 3 - ε) - leftLogPotential 3 1 (1 / 3 + ε) := by
  rw [← transitTimeLeft_sym_dwell ε, transitTimeLeft_eq_sub_pot (by norm_num) (by norm_num)]
/-- Exact negative derivative of `symUpperSwitchTime` on `(0, 1 / 3)`. -/
theorem hasDerivAt_symUpperSwitchTime_neg {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) (1 / 3)) :
    HasDerivAt symUpperSwitchTime ((1 / 2) * (-1 / (2 / 3 - ε) + 2 / (1 / 3 + ε) - 3 / ε)) ε ∧
    (1 / 2) * (-1 / (2 / 3 - ε) + 2 / (1 / 3 + ε) - 3 / ε) < 0 := by
  have ⟨hd, hneg⟩ := hasDerivAt_pot3_neg hε
  refine ⟨(((hasDerivAt_const ε (leftLogPotential 3 1 (2 / 3))).fun_add hd).congr_of_eventuallyEq
    (Eventually.mono (Ioi_mem_nhds hε.1) fun y hy ↦ by rw [symUpper_eq_pot hy]; ring)).congr_deriv
    (by ring), hneg⟩
/-- `symUpperSwitchTime` is strictly decreasing on `(0, 1 / 3]`. -/
theorem strictAntiOn_symUpperSwitchTime : StrictAntiOn symUpperSwitchTime (Ioc 0 (1 / 3)) :=
  fun x hx y hy hxy ↦ by rw [symUpper_eq_pot hx.1, symUpper_eq_pot hy.1]; exact
    strictAntiOn_const_sub_pot (by norm_num) (by norm_num) hx hy hxy
/-- At the upper endpoint `ε = 1 / 3`, `symUpperSwitchTime (1 / 3) = 0`. -/
theorem symUpperSwitchTime_one_third : symUpperSwitchTime (1 / 3) = 0 := by
  rw [symUpper_eq_pot (by norm_num), show (1 / 3 : ℝ) + 1 / 3 = 2 / 3 by ring, sub_self]
/-- As `ε → 0⁺`, `symUpperSwitchTime ε → +∞`. -/
theorem tendsto_symUpperSwitchTime_nhdsGT_zero : Tendsto symUpperSwitchTime (𝓝[>] 0) atTop :=
  (tendsto_const_sub_pot_atTop (a := 3) (c := leftLogPotential 3 1 (2 / 3)) (by norm_num)).congr'
    (Eventually.mono self_mem_nhdsWithin fun _ hε ↦ (symUpper_eq_pot hε).symm)
/-- Exact negative derivative of `symDwellPeriod` on `(0, 1 / 6)`. -/
theorem hasDerivAt_symDwellPeriod_neg {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) (1 / 6)) :
    HasDerivAt symDwellPeriod
      ((1 / 2) * ((1 / (1 / 3 + ε) - 3 / ε) + (1 / (2 / 3 - ε) - 3 / (1 / 3 - ε)))) ε ∧
    (1 / 2) * ((1 / (1 / 3 + ε) - 3 / ε) + (1 / (2 / 3 - ε) - 3 / (1 / 3 - ε))) < 0 := by
  have ⟨hd1, hn1⟩ := hasDerivAt_pot3_neg (z := ε) ⟨hε.1, by linarith [hε.2]⟩
  have ⟨hd2, hn2⟩ := hasDerivAt_pot3_neg (z := 1 / 3 - ε) ⟨by linarith [hε.2], by linarith [hε.1]⟩
  have hd : HasDerivAt symDwellPeriod _ ε := (hd1.fun_sub (HasDerivAt.comp ε
    (h₂ := fun y ↦ -leftLogPotential 3 1 (1 / 3 + y)) (h := fun y ↦ 1 / 3 - y) hd2
    ((hasDerivAt_const ε (1 / 3 : ℝ)).fun_sub (hasDerivAt_id' ε)))).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ by dsimp only [Function.comp_def]; rw [symDwell_eq_pot y,
      show (2 / 3 : ℝ) - y = 1 / 3 + (1 / 3 - y) by ring]; ring)
  have hval : (1 / 2) * (-1 / (2 / 3 - ε) + 2 / (1 / 3 + ε) - 3 / ε) - ((1 / 2) *
      (-1 / (2 / 3 - (1 / 3 - ε)) + 2 / (1 / 3 + (1 / 3 - ε)) - 3 / (1 / 3 - ε))) * (0 - 1) =
      (1 / 2) * ((1 / (1 / 3 + ε) - 3 / ε) + (1 / (2 / 3 - ε) - 3 / (1 / 3 - ε))) := by
    rw [show (2 / 3 : ℝ) - (1 / 3 - ε) = 1 / 3 + ε by ring,
      show (1 / 3 : ℝ) + (1 / 3 - ε) = 2 / 3 - ε by ring]; ring
  exact ⟨hd.congr_deriv hval, hval ▸ by linarith⟩
/-- `symDwellPeriod` is strictly decreasing on `(0, 1 / 6]`. -/
theorem strictAntiOn_symDwellPeriod : StrictAntiOn symDwellPeriod (Ioc 0 (1 / 6)) :=
  fun x hx y hy hxy ↦ by
    rw [symDwell_eq_pot x, symDwell_eq_pot y]
    have hm := strictMonoOn_leftLogPotential (a := 3) (b := 1) (by norm_num) (by norm_num)
    linarith [hm (⟨by linarith [hy.2], by linarith [hy.1]⟩ : 2 / 3 - y ∈ Ioo (1 / 3) 1)
      (⟨by linarith [hx.2], by linarith [hx.1]⟩ : 2 / 3 - x ∈ Ioo (1 / 3) 1) (by linarith),
      hm (⟨by linarith [hx.1], by linarith [hx.2]⟩ : 1 / 3 + x ∈ Ioo (1 / 3) 1)
      (⟨by linarith [hy.1], by linarith [hy.2]⟩ : 1 / 3 + y ∈ Ioo (1 / 3) 1) (by linarith)]
/-- At the symmetric midpoint pinch `ε = 1 / 6`, `symDwellPeriod (1 / 6) = 0`. -/
theorem symDwellPeriod_one_sixth : symDwellPeriod (1 / 6) = 0 := by
  rw [symDwell_eq_pot, show (2 / 3 : ℝ) - 1 / 6 = 1 / 2 by ring,
    show (1 / 3 : ℝ) + 1 / 6 = 1 / 2 by ring, sub_self]
/-- As `ε → 0⁺`, `symDwellPeriod ε → +∞`. -/
theorem tendsto_symDwellPeriod_nhdsGT_zero : Tendsto symDwellPeriod (𝓝[>] 0) atTop := by
  have hc1 := (hasDerivAt_leftLogPotential (a := 3) (b := 1) (by norm_num) (by norm_num)
    (x := 2 / 3 - 0) ⟨by norm_num, by norm_num⟩).continuousAt.comp (f := fun ε : ℝ ↦ 2 / 3 - ε)
    (by fun_prop)
  exact (tendsto_add_atTop_of_nhds (hc1.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_sub_pot_atTop (a := 3) (c := 0) (by norm_num))).congr
    fun ε ↦ by dsimp only [Function.comp_def]; rw [symDwell_eq_pot ε]; ring
/-- Equal-dwell symmetric periodic trapping with full period `2 * symDwellPeriod ε`. -/
theorem exists_sym_periodic_trapped {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) (1 / 6)) :
    let T := symDwellPeriod ε
    0 < T ∧ ∃ x : ℝ → ℝ, x 0 = 1 / 3 + ε ∧ (∀ k : ℤ, x ((k : ℝ) * (2 * T) + T) = 2 / 3 - ε) ∧
      Continuous x ∧ Function.Periodic x (2 * T) ∧
      (∀ k : ℤ, ∀ t ∈ Ioo ((k : ℝ) * (2 * T)) ((k : ℝ) * (2 * T) + T),
        periodicSwitch (2 * T) t = 0 ∧ HasDerivAt x (oneDimReplicatorVec 3 1 (x t)) t) ∧
      (∀ k : ℤ, ∀ t ∈ Ioo ((k : ℝ) * (2 * T) + T) (((k : ℝ) + 1) * (2 * T)),
        periodicSwitch (2 * T) t = 1 ∧ HasDerivAt x (oneDimReplicatorVec 3 2 (x t)) t) ∧
      (∀ t : ℝ, 1 / 3 + ε ≤ x t ∧ x t ≤ 2 / 3 - ε) := by
  intro T; have hT_pos : 0 < T := by
    have h := (transitTimeLeft_eq_sub_and_pos (a₁ := 3) (b₁ := 1) (a₂ := 3) (b₂ := 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hε.1 hε.1
      (by linarith [hε.2])).2; rwa [transitTimeLeft_sym_dwell] at h
  obtain ⟨x, hx0, hxtl, hxc, hxper, hx0_ode, hx1_ode, hx_bd⟩ := exists_periodic_trapped_from_left
    (a₁ := 3) (b₁ := 1) (a₂ := 3) (b₂ := 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hε.1 hε.1 (by linarith [hε.2])
  have h2T : symDwellPeriod ε + symDwellPeriod ε = 2 * T := (two_mul T).symm
  have h2T_pos : 0 < 2 * T := by linarith
  rw [transitTimeLeft_sym_dwell, transitTimeRight_sym_dwell, h2T] at hxtl hxper hx0_ode hx1_ode
  exact ⟨hT_pos, x, hx0, hxtl, hxc, hxper,
    fun k t ht ↦ ⟨periodicSwitch_eq_zero_of_mem_firstHalf h2T_pos k ht.1.le (by linarith [ht.2]),
      (hx0_ode k t ht).2⟩, fun k t ht ↦ ⟨periodicSwitch_eq_one_of_mem_secondHalf h2T_pos k
      (by linarith [ht.1]) ht.2, (hx1_ode k t ht).2⟩, fun t ↦ (hx_bd t).1⟩
/-- Right-start equal-dwell symmetric periodic trapping starting at `y 0 = 2 / 3 - ε`. -/
theorem exists_sym_periodic_trapped_from_right {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) (1 / 6)) :
    let T := symDwellPeriod ε
    0 < T ∧ ∃ y : ℝ → ℝ, y 0 = 2 / 3 - ε ∧ (∀ k : ℤ, y ((k : ℝ) * (2 * T) + T) = 1 / 3 + ε) ∧
      Continuous y ∧ Function.Periodic y (2 * T) ∧
      (∀ k : ℤ, ∀ t ∈ Ioo ((k : ℝ) * (2 * T)) ((k : ℝ) * (2 * T) + T),
        periodicSwitch (2 * T) t = 0 ∧ HasDerivAt y (oneDimReplicatorVec 3 2 (y t)) t) ∧
      (∀ k : ℤ, ∀ t ∈ Ioo ((k : ℝ) * (2 * T) + T) (((k : ℝ) + 1) * (2 * T)),
        periodicSwitch (2 * T) t = 1 ∧ HasDerivAt y (oneDimReplicatorVec 3 1 (y t)) t) ∧
      (∀ t : ℝ, 1 / 3 + ε ≤ y t ∧ y t ≤ 2 / 3 - ε) := by
  intro T; have hT_pos : 0 < T := by
    have h := (transitTimeLeft_eq_sub_and_pos (a₁ := 3) (b₁ := 1) (a₂ := 3) (b₂ := 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hε.1 hε.1
      (by linarith [hε.2])).2; rwa [transitTimeLeft_sym_dwell] at h
  obtain ⟨y, hy0, hytl, hyc, hyper, hy0_ode, hy1_ode, hy_bd⟩ := exists_periodic_trapped_from_right
    (a₁ := 3) (b₁ := 1) (a₂ := 3) (b₂ := 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hε.1 hε.1 (by linarith [hε.2])
  have h2T : symDwellPeriod ε + symDwellPeriod ε = 2 * T := (two_mul T).symm
  have h2T_pos : 0 < 2 * T := by linarith
  rw [transitTimeLeft_sym_dwell, transitTimeRight_sym_dwell, h2T] at hytl hyper hy0_ode hy1_ode
  exact ⟨hT_pos, y, hy0, hytl, hyc, hyper,
    fun k t ht ↦ ⟨periodicSwitch_eq_zero_of_mem_firstHalf h2T_pos k ht.1.le (by linarith [ht.2]),
      (hy0_ode k t ht).2⟩, fun k t ht ↦ ⟨periodicSwitch_eq_one_of_mem_secondHalf h2T_pos k
      (by linarith [ht.1]) ht.2, (hy1_ode k t ht).2⟩, fun t ↦ (hy_bd t).1⟩
/-- Implicit natural-power conservation on `(1 / 4, 1)` under `oneDimReplicatorVec 4 1`. -/
theorem oneDim_asym_left_power_law {t : ℝ} {x : ℝ → ℝ}
    (hmem : ∀ s ∈ uIcc 0 t, x s ∈ Ioo (1 / 4 : ℝ) 1)
    (hode : ∀ s ∈ uIcc 0 t, HasDerivAt x (oneDimReplicatorVec 4 1 (x s)) s) :
    (4 * x t - 1) ^ 4 / (x t ^ 3 * (1 - x t)) =
      ((4 * x 0 - 1) ^ 4 / (x 0 ^ 3 * (1 - x 0))) * Real.exp (3 * t) := by
  have h := oneDim_left_power_law (a₁ := 4) (b₁ := 1) (by norm_num) (by norm_num) hmem hode
  have hp4 (u : ℝ) : u ^ (4 : ℝ) = u ^ (4 : ℕ) := by rw [← Real.rpow_natCast]; norm_num
  have hp3 (u : ℝ) : u ^ ((4 : ℝ) - 1) = u ^ (3 : ℕ) := by rw [← Real.rpow_natCast]; norm_num
  simpa only [hp4, hp3, Real.rpow_one, show (1 : ℝ) * (4 - 1) * t = 3 * t by ring] using h
/-- Arrival time from `1 / 4 + ε` to `2 / 3` under `oneDimReplicatorVec 4 1`. -/
noncomputable def asymArrivalTime (ε : ℝ) : ℝ := (1 / 3) * (4 * (Real.log 5 - Real.log (4 * ε)) +
  3 * (Real.log (1 / 4 + ε) - Real.log 2) + Real.log (3 / 4 - ε))
theorem asymArrivalTime_def : asymArrivalTime = fun ε ↦ (1 / 3) * (4 * (Real.log 5 -
    Real.log (4 * ε)) + 3 * (Real.log (1 / 4 + ε) - Real.log 2) + Real.log (3 / 4 - ε)) := by rfl
@[simp, grind =] theorem asymArrivalTime_apply (ε : ℝ) : asymArrivalTime ε = (1 / 3) *
    (4 * (Real.log 5 - Real.log (4 * ε)) + 3 * (Real.log (1 / 4 + ε) - Real.log 2) +
      Real.log (3 / 4 - ε)) := by rfl
/-- Rightward dwell time from `1 / 4 + ε` to `2 / 3 - δ` under `oneDimReplicatorVec 4 1`. -/
noncomputable def asymLeftTime (ε δ : ℝ) : ℝ := (1 / 3) *
  (4 * (Real.log (5 / 3 - 4 * δ) - Real.log (4 * ε)) + 3 * (Real.log (1 / 4 + ε) -
    Real.log (2 / 3 - δ)) + Real.log (3 / 4 - ε) - Real.log (1 / 3 + δ))
theorem asymLeftTime_def : asymLeftTime = fun ε δ ↦ (1 / 3) *
    (4 * (Real.log (5 / 3 - 4 * δ) - Real.log (4 * ε)) + 3 * (Real.log (1 / 4 + ε) -
      Real.log (2 / 3 - δ)) + Real.log (3 / 4 - ε) - Real.log (1 / 3 + δ)) := by rfl
@[simp, grind =] theorem asymLeftTime_apply (ε δ : ℝ) : asymLeftTime ε δ = (1 / 3) *
    (4 * (Real.log (5 / 3 - 4 * δ) - Real.log (4 * ε)) + 3 * (Real.log (1 / 4 + ε) -
      Real.log (2 / 3 - δ)) + Real.log (3 / 4 - ε) - Real.log (1 / 3 + δ)) := by rfl
/-- Leftward dwell time from `2 / 3 - δ` to `1 / 4 + ε` under `oneDimReplicatorVec 3 2`. -/
noncomputable def asymRightTime (ε δ : ℝ) : ℝ := (1 / 2) *
  (3 * (Real.log (5 / 4 - 3 * ε) - Real.log (3 * δ)) + 2 * (Real.log (1 / 3 + δ) -
    Real.log (3 / 4 - ε)) + Real.log (2 / 3 - δ) - Real.log (1 / 4 + ε))
theorem asymRightTime_def : asymRightTime = fun ε δ ↦ (1 / 2) *
    (3 * (Real.log (5 / 4 - 3 * ε) - Real.log (3 * δ)) + 2 * (Real.log (1 / 3 + δ) -
      Real.log (3 / 4 - ε)) + Real.log (2 / 3 - δ) - Real.log (1 / 4 + ε)) := by rfl
@[simp, grind =] theorem asymRightTime_apply (ε δ : ℝ) : asymRightTime ε δ = (1 / 2) *
    (3 * (Real.log (5 / 4 - 3 * ε) - Real.log (3 * δ)) + 2 * (Real.log (1 / 3 + δ) -
      Real.log (3 / 4 - ε)) + Real.log (2 / 3 - δ) - Real.log (1 / 4 + ε)) := by rfl
/-- Specialization `transitTimeLeft 4 1 3 2 ε δ = asymLeftTime ε δ`. -/
theorem transitTimeLeft_asym (ε δ : ℝ) : transitTimeLeft 4 1 3 2 ε δ = asymLeftTime ε δ := by
  rw [transitTimeLeft_apply, asymLeftTime_apply,
    show (4 : ℝ) * (2 / 3) - 4 * δ - 1 = 5 / 3 - 4 * δ by ring,
    show (1 : ℝ) - 1 / 4 - ε = 3 / 4 - ε by ring,
    show (1 : ℝ) - 2 / 3 + δ = 1 / 3 + δ by ring]; ring
/-- Specialization `transitTimeLeft 4 1 3 2 ε 0 = asymArrivalTime ε`. -/
theorem transitTimeLeft_asym_zero (ε : ℝ) : transitTimeLeft 4 1 3 2 ε 0 = asymArrivalTime ε := by
  rw [transitTimeLeft_asym, asymLeftTime_apply, asymArrivalTime_apply, show (5 / 3 : ℝ) - 4 * 0 =
    5 / 3 by ring, show (2 / 3 : ℝ) - 0 = 2 / 3 by ring, show (1 / 3 : ℝ) + 0 = 1 / 3 by ring,
    log_div_nn, log_div_nn, log_div_nn, Real.log_one]; ring
/-- Specialization `transitTimeRight 4 1 3 2 ε δ = asymRightTime ε δ`. -/
theorem transitTimeRight_asym (ε δ : ℝ) : transitTimeRight 4 1 3 2 ε δ = asymRightTime ε δ := by
  rw [transitTimeRight_apply, asymRightTime_apply, show (2 : ℝ) - 3 * (1 / 4) - 3 * ε =
    5 / 4 - 3 * ε by ring, show (1 : ℝ) - 2 / 3 + δ = 1 / 3 + δ by ring,
    show (1 : ℝ) - 1 / 4 - ε = 3 / 4 - ε by ring]; ring
private lemma asymArrival_eq_pot (ε : ℝ) :
    asymArrivalTime ε = leftLogPotential 4 1 (2 / 3) - leftLogPotential 4 1 (1 / 4 + ε) := by
  rw [← transitTimeLeft_asym_zero ε,
    transitTimeLeft_eq_sub_pot (a₂ := 3) (b₂ := 2) (by norm_num) (by norm_num), sub_zero]
/-- Exact negative derivative of `asymArrivalTime` on `(0, 5 / 12)`. -/
theorem hasDerivAt_asymArrivalTime_neg {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) (5 / 12)) :
    HasDerivAt asymArrivalTime ((1 / 3) * (-4 / ε + 3 / (1 / 4 + ε) - 1 / (3 / 4 - ε))) ε ∧
    (1 / 3) * (-4 / ε + 3 / (1 / 4 + ε) - 1 / (3 / 4 - ε)) < 0 := by
  have ⟨hd, hneg⟩ := hasDerivAt_const_sub_pot (a := 4) (c := leftLogPotential 4 1 (2 / 3))
    (ε := ε) (d := (1 / 3) * (-4 / ε + 3 / (1 / 4 + ε) - 1 / (3 / 4 - ε))) (by norm_num)
    ⟨by linarith [hε.1], by linarith [hε.2]⟩ (by
      rw [oneDimReplicatorVec_apply, oneDim_partial_fraction (by norm_num) (by norm_num)
        (by linarith [hε.1]) (by linarith [hε.2]) (by linarith [hε.1]),
        show (1 : ℝ) - (1 / 4 + ε) = 3 / 4 - ε by ring,
        show (4 : ℝ) * (1 / 4 + ε) - 1 = 4 * ε by ring,
        show (1 : ℝ) / (4 * ε) = (1 / 4) * (1 / ε) by field_simp [hε.1.ne']]; ring)
  exact ⟨hd.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ asymArrival_eq_pot y), hneg⟩
/-- `asymArrivalTime` is strictly decreasing on `(0, 5 / 12]`. -/
theorem strictAntiOn_asymArrivalTime : StrictAntiOn asymArrivalTime (Ioc 0 (5 / 12)) :=
  fun x hx y hy hxy ↦ by rw [asymArrival_eq_pot x, asymArrival_eq_pot y]; exact
    strictAntiOn_const_sub_pot (by norm_num) (by norm_num) hx hy hxy
/-- At the upper endpoint `ε = 5 / 12`, `asymArrivalTime (5 / 12) = 0`. -/
theorem asymArrivalTime_five_twelfths : asymArrivalTime (5 / 12) = 0 := by
  rw [asymArrival_eq_pot, show (1 / 4 : ℝ) + 5 / 12 = 2 / 3 by ring, sub_self]
/-- As `ε → 0⁺`, `asymArrivalTime ε → +∞`. -/
theorem tendsto_asymArrivalTime_nhdsGT_zero : Tendsto asymArrivalTime (𝓝[>] 0) atTop :=
  (tendsto_const_sub_pot_atTop (a := 4) (c := leftLogPotential 4 1 (2 / 3)) (by norm_num)).congr
    fun ε ↦ (asymArrival_eq_pot ε).symm
/-- Concrete evaluation `asymLeftTime (1 / 12) (1 / 6) = (5 / 3) * Real.log 2`. -/
theorem asymLeftTime_concrete : asymLeftTime (1 / 12) (1 / 6) = (5 / 3) * Real.log 2 := by
  rw [asymLeftTime_apply, show (5 / 3 : ℝ) - 4 * (1 / 6) = 1 by ring, show (4 : ℝ) * (1 / 12) =
    1 / 3 by ring, show (1 / 4 : ℝ) + 1 / 12 = 1 / 3 by ring, show (2 / 3 : ℝ) - 1 / 6 = 1 / 2 by
    ring, show (3 / 4 : ℝ) - 1 / 12 = 2 / 3 by ring, show (1 / 3 : ℝ) + 1 / 6 = 1 / 2 by ring,
    log_div_nn, log_div_nn, log_div_nn, Real.log_one]; ring
/-- Concrete evaluation `asymRightTime (1 / 12) (1 / 6) = (1 / 2) * Real.log (27 / 4)`. -/
theorem asymRightTime_concrete :
    asymRightTime (1 / 12) (1 / 6) = (1 / 2) * Real.log (27 / 4) := by
  rw [asymRightTime_apply, show (5 / 4 : ℝ) - 3 * (1 / 12) = 1 by ring, show (3 : ℝ) * (1 / 6) =
    1 / 2 by ring, show (1 / 3 : ℝ) + 1 / 6 = 1 / 2 by ring, show (3 / 4 : ℝ) - 1 / 12 = 2 / 3 by
    ring, show (2 / 3 : ℝ) - 1 / 6 = 1 / 2 by ring, show (1 / 4 : ℝ) + 1 / 12 = 1 / 3 by ring,
    show (27 / 4 : ℝ) = (3 : ℝ) ^ 3 / (2 : ℝ) ^ 2 by norm_num, log_div_nn, log_div_nn, log_div_nn,
    log_div_nn, Real.log_pow, Real.log_pow, Real.log_one]; push_cast; ring
/-- At `ε = 1 / 12, δ = 1 / 6`, the asymmetric dwell times are strictly unequal. -/
theorem asymLeftTime_ne_asymRightTime_concrete :
    asymLeftTime (1 / 12) (1 / 6) ≠ asymRightTime (1 / 12) (1 / 6) := by
  rw [asymLeftTime_concrete, asymRightTime_concrete]; intro heq
  have hlt := Real.log_lt_log (by norm_num) (by norm_num : ((27 / 4 : ℝ) ^ 3) < (2 : ℝ) ^ 10)
  rw [Real.log_pow, Real.log_pow] at hlt; push_cast at hlt; linarith
end Papers.arxiv_2208_13306
