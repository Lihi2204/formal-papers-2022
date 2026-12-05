module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julián López-Gómez, Eduardo
   Muñoz-Hernández, Fabio Zanolin, "Subharmonic solutions for a class of predator-prey models
   with degenerate weights in periodic environments", arXiv:2212.11280 (v1),
   https://arxiv.org/abs/2212.11280. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2212_11280.AnnularChaosModel
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Autonomous Lotka-Volterra Period Function and Waldvogel Monotonicity

Formalization of the autonomous planar logarithmic Lotka-Volterra period function
`volterraPeriod`, the exact four-quadrant integral representation on every energy level
`volterraEnergy α₀ β₀ = h` (`h > α₀ + β₀`), Waldvogel's strict monotonicity theorem, and the
asymptotic limits as `h → (α₀ + β₀)⁺` and `h → +∞` (`LG-MH-Z4.tex`, Section 3.2; standard
Lean axioms). -/

public section
namespace Papers.arxiv_2212_11280
open Filter intervalIntegral Metric Real Set Topology

/-! ### 1. Exponential Potentials and Their Inverse Branches -/

/-- Positive-branch exponential potential `φ₊(s) = e^s - s - 1`. -/
noncomputable def phiExp (s : ℝ) : ℝ := exp s - s - 1
theorem phiExp_def : phiExp = fun s ↦ exp s - s - 1 := by rfl
@[simp] theorem phiExp_apply (s : ℝ) : phiExp s = exp s - s - 1 := by rfl

/-- Reflected exponential potential `φ₋(s) = e^{-s} + s - 1 = φ₊(-s)`. -/
noncomputable def phiExpNeg (s : ℝ) : ℝ := exp (-s) + s - 1
theorem phiExpNeg_def : phiExpNeg = fun s ↦ exp (-s) + s - 1 := by rfl
@[simp] theorem phiExpNeg_apply (s : ℝ) : phiExpNeg s = exp (-s) + s - 1 := by rfl
theorem phiExpNeg_eq_phiExp_neg (s : ℝ) : phiExpNeg s = phiExp (-s) := by
  rw [phiExpNeg_apply, phiExp_apply]; ring
theorem phiExp_zero : phiExp 0 = 0 := by simp [phiExp_apply]
theorem phiExpNeg_zero : phiExpNeg 0 = 0 := by simp [phiExpNeg_apply]

theorem hasDerivAt_phiExp (s : ℝ) : HasDerivAt phiExp (exp s - 1) s :=
  (((hasDerivAt_exp s).sub (hasDerivAt_id' s)).sub_const 1).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)
theorem hasDerivAt_phiExpNeg (s : ℝ) : HasDerivAt phiExpNeg (1 - exp (-s)) s :=
  ((((hasDerivAt_neg s).exp.add (hasDerivAt_id' s)).sub_const 1).congr_deriv (by ring))
    |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
theorem continuous_phiExp : Continuous phiExp :=
  Differentiable.continuous fun s ↦ (hasDerivAt_phiExp s).differentiableAt
theorem continuous_phiExpNeg : Continuous phiExpNeg :=
  Differentiable.continuous fun s ↦ (hasDerivAt_phiExpNeg s).differentiableAt
theorem phiExp_nonneg (s : ℝ) : 0 ≤ phiExp s := by rw [phiExp_apply]; linarith [add_one_le_exp s]
theorem phiExpNeg_nonneg (s : ℝ) : 0 ≤ phiExpNeg s :=
  phiExpNeg_eq_phiExp_neg s ▸ phiExp_nonneg (-s)

theorem abs_sub_one_le_phiExp (s : ℝ) : |s| - 1 ≤ phiExp s := by
  rw [phiExp_apply]; rcases le_total 0 s with hs | hs
  · rw [abs_of_nonneg hs]
    have h1 : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
    have h2 : s ≤ exp (s - 1) := by linarith [add_one_le_exp (s - 1)]
    have h3 : exp 1 * exp (s - 1) = exp s := by rw [← exp_add]; ring_nf
    nlinarith [exp_pos (s - 1)]
  · rw [abs_of_nonpos hs]; linarith [exp_pos s]

theorem strictMonoOn_phiExp : StrictMonoOn phiExp (Ici 0) :=
  strictMonoOn_of_deriv_pos (convex_Ici 0) continuous_phiExp.continuousOn fun s hs ↦ by
    rw [interior_Ici] at hs; rw [(hasDerivAt_phiExp s).deriv]
    exact sub_pos.mpr (one_lt_exp_iff.mpr hs)
theorem strictMonoOn_phiExpNeg : StrictMonoOn phiExpNeg (Ici 0) :=
  strictMonoOn_of_deriv_pos (convex_Ici 0) continuous_phiExpNeg.continuousOn fun s hs ↦ by
    rw [interior_Ici] at hs; rw [(hasDerivAt_phiExpNeg s).deriv]
    exact sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hs))
theorem phiExp_pos_of_pos {s : ℝ} (hs : 0 < s) : 0 < phiExp s :=
  phiExp_zero ▸ strictMonoOn_phiExp le_rfl hs.le hs
theorem phiExpNeg_pos_of_pos {s : ℝ} (hs : 0 < s) : 0 < phiExpNeg s :=
  phiExpNeg_zero ▸ strictMonoOn_phiExpNeg le_rfl hs.le hs
theorem tendsto_phiExp_atTop : Tendsto phiExp atTop atTop :=
  tendsto_atTop_mono (fun s ↦ (sub_le_sub_right (le_abs_self s) 1).trans (abs_sub_one_le_phiExp s))
    (tendsto_id.atTop_add (tendsto_const_nhds (x := (-1 : ℝ))))
theorem tendsto_phiExpNeg_atTop : Tendsto phiExpNeg atTop atTop :=
  tendsto_atTop_mono (fun s ↦ by dsimp only [id]; rw [phiExpNeg_apply]; linarith [exp_pos (-s)])
    (tendsto_id.atTop_add (tendsto_const_nhds (x := (-1 : ℝ))))

private lemma exists_mem_Ici_eq {f : ℝ → ℝ} (hc : Continuous f) (h0 : f 0 = 0)
    (htop : Tendsto f atTop atTop) {w : ℝ} (hw : 0 ≤ w) : ∃ s ≥ 0, f s = w := by
  obtain ⟨M, hM⟩ := (tendsto_atTop.mp htop w).exists_forall_of_atTop
  obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc (le_max_right M 0) hc.continuousOn
    ⟨h0.symm ▸ hw, hM (max M 0) (le_max_left M 0)⟩
  exact ⟨s, hs.1, hfs⟩
private lemma phi_surj {w : ℝ} (hw : 0 ≤ w) : ∃ s ≥ 0, phiExp s = w :=
  exists_mem_Ici_eq continuous_phiExp phiExp_zero tendsto_phiExp_atTop hw
private lemma phiNeg_surj {w : ℝ} (hw : 0 ≤ w) : ∃ s ≥ 0, phiExpNeg s = w :=
  exists_mem_Ici_eq continuous_phiExpNeg phiExpNeg_zero tendsto_phiExpNeg_atTop hw

/-- Inverse of `phiExp` on `[0, ∞)` (extended by `0` on `(-∞, 0)`). -/
noncomputable def posPhiInv (w : ℝ) : ℝ := if h : 0 ≤ w then Classical.choose (phi_surj h) else 0
/-- Inverse of `phiExpNeg` on `[0, ∞)` (extended by `0` on `(-∞, 0)`). -/
noncomputable def negPhiInv (w : ℝ) : ℝ :=
  if h : 0 ≤ w then Classical.choose (phiNeg_surj h) else 0

theorem posPhiInv_nonneg (w : ℝ) : 0 ≤ posPhiInv w := by
  rw [posPhiInv]; split_ifs with h
  · exact (Classical.choose_spec (phi_surj h)).1
  · exact le_rfl
theorem negPhiInv_nonneg (w : ℝ) : 0 ≤ negPhiInv w := by
  rw [negPhiInv]; split_ifs with h
  · exact (Classical.choose_spec (phiNeg_surj h)).1
  · exact le_rfl
theorem phiExp_posPhiInv {w : ℝ} (hw : 0 ≤ w) : phiExp (posPhiInv w) = w := by
  rw [posPhiInv, dite_eq_left hw]; exact (Classical.choose_spec (phi_surj hw)).2
theorem phiExpNeg_negPhiInv {w : ℝ} (hw : 0 ≤ w) : phiExpNeg (negPhiInv w) = w := by
  rw [negPhiInv, dite_eq_left hw]; exact (Classical.choose_spec (phiNeg_surj hw)).2
theorem posPhiInv_phiExp {s : ℝ} (hs : 0 ≤ s) : posPhiInv (phiExp s) = s :=
  strictMonoOn_phiExp.injOn (posPhiInv_nonneg _) hs (phiExp_posPhiInv (phiExp_nonneg s))
theorem negPhiInv_phiExpNeg {s : ℝ} (hs : 0 ≤ s) : negPhiInv (phiExpNeg s) = s :=
  strictMonoOn_phiExpNeg.injOn (negPhiInv_nonneg _) hs (phiExpNeg_negPhiInv (phiExpNeg_nonneg s))
@[simp] theorem posPhiInv_zero : posPhiInv 0 = 0 := by
  have := posPhiInv_phiExp le_rfl; rwa [phiExp_zero] at this
@[simp] theorem negPhiInv_zero : negPhiInv 0 = 0 := by
  have := negPhiInv_phiExpNeg le_rfl; rwa [phiExpNeg_zero] at this

private lemma strictMonoOn_inv_Ici {f g : ℝ → ℝ} (hf : StrictMonoOn f (Ici 0))
    (hg_nn : ∀ w, 0 ≤ g w) (hfg : ∀ w ≥ 0, f (g w) = w) : StrictMonoOn g (Ici 0) :=
  fun w₁ hw₁ w₂ hw₂ hlt ↦ by
    by_contra! hle
    have := hf.monotoneOn (hg_nn w₂) (hg_nn w₁) hle; rw [hfg w₂ hw₂, hfg w₁ hw₁] at this; linarith

theorem strictMonoOn_posPhiInv : StrictMonoOn posPhiInv (Ici 0) :=
  strictMonoOn_inv_Ici strictMonoOn_phiExp posPhiInv_nonneg fun _ hw ↦ phiExp_posPhiInv hw
theorem strictMonoOn_negPhiInv : StrictMonoOn negPhiInv (Ici 0) :=
  strictMonoOn_inv_Ici strictMonoOn_phiExpNeg negPhiInv_nonneg fun _ hw ↦ phiExpNeg_negPhiInv hw
theorem posPhiInv_pos {w : ℝ} (hw : 0 < w) : 0 < posPhiInv w :=
  posPhiInv_zero ▸ strictMonoOn_posPhiInv le_rfl hw.le hw
theorem negPhiInv_pos {w : ℝ} (hw : 0 < w) : 0 < negPhiInv w :=
  negPhiInv_zero ▸ strictMonoOn_negPhiInv le_rfl hw.le hw

private lemma continuousOn_inv_Ici {f g : ℝ → ℝ} (hf0 : f 0 = 0) (hf_m : StrictMonoOn f (Ici 0))
    (hg_m : StrictMonoOn g (Ici 0)) (hg_nn : ∀ w ≥ 0, 0 ≤ g w) (hfg : ∀ w ≥ 0, f (g w) = w)
    (hgf : ∀ s ≥ 0, g (f s) = s) : ContinuousOn g (Ici 0) := fun w₀ hw₀ ↦ by
  rw [Metric.continuousWithinAt_iff]; intro ε hε
  have hx₀ := hg_nn w₀ hw₀
  have hup : w₀ < f (g w₀ + ε) :=
    (hfg w₀ hw₀).symm.trans_lt (hf_m hx₀ (mem_Ici.mpr (by linarith)) (by linarith))
  rcases eq_or_lt_of_le (mem_Ici.mp hw₀) with rfl | hw₀_pos
  · refine ⟨f (g 0 + ε), hup, fun w hw hd ↦ ?_⟩; rw [Real.dist_eq] at hd ⊢
    have h1 := hgf (g 0 + ε) (by linarith) ▸ hg_m hw hup.le (by linarith [(abs_lt.mp hd).2])
    exact abs_lt.mpr ⟨by linarith [hg_m.monotoneOn le_rfl hw hw], by linarith⟩
  · let a := max 0 (g w₀ - ε / 2); have ha_nn : 0 ≤ a := le_max_left _ _
    have hlo : f a < w₀ := (hf_m ha_nn hx₀ (max_lt
      ((hg_nn 0 le_rfl).trans_lt (hg_m le_rfl hw₀ hw₀_pos)) (by linarith))).trans_eq (hfg w₀ hw₀)
    have hfa_nn : 0 ≤ f a := hf0 ▸ hf_m.monotoneOn le_rfl ha_nn ha_nn
    refine ⟨min (f (g w₀ + ε) - w₀) (w₀ - f a), lt_min (sub_pos.mpr hup) (sub_pos.mpr hlo),
      fun w hw hd ↦ ?_⟩; rw [Real.dist_eq] at hd ⊢
    have h1 := hgf (g w₀ + ε) (by linarith) ▸ hg_m hw (hw₀.trans hup.le)
      (by linarith [(abs_lt.mp hd).2, min_le_left (f (g w₀ + ε) - w₀) (w₀ - f a)])
    have h2 := hgf a ha_nn ▸ hg_m hfa_nn hw
      (by linarith [(abs_lt.mp hd).1, min_le_right (f (g w₀ + ε) - w₀) (w₀ - f a)])
    exact abs_lt.mpr ⟨by linarith [le_max_right 0 (g w₀ - ε / 2)], by linarith⟩

theorem continuousOn_posPhiInv : ContinuousOn posPhiInv (Ici 0) :=
  continuousOn_inv_Ici phiExp_zero strictMonoOn_phiExp strictMonoOn_posPhiInv
    (fun w _ ↦ posPhiInv_nonneg w) (fun _ hw ↦ phiExp_posPhiInv hw) (fun _ hs ↦ posPhiInv_phiExp hs)
theorem continuousOn_negPhiInv : ContinuousOn negPhiInv (Ici 0) :=
  continuousOn_inv_Ici phiExpNeg_zero strictMonoOn_phiExpNeg strictMonoOn_negPhiInv
    (fun w _ ↦ negPhiInv_nonneg w) (fun _ hw ↦ phiExpNeg_negPhiInv hw)
    (fun _ hs ↦ negPhiInv_phiExpNeg hs)
theorem hasDerivAt_posPhiInv {w : ℝ} (hw : 0 < w) :
    HasDerivAt posPhiInv (exp (posPhiInv w) - 1)⁻¹ w :=
  HasDerivAt.of_local_left_inverse (continuousOn_posPhiInv.continuousAt (Ici_mem_nhds hw))
    (hasDerivAt_phiExp (posPhiInv w)) (sub_pos.mpr (one_lt_exp_iff.mpr (posPhiInv_pos hw))).ne'
    (Filter.eventually_of_mem (Ioi_mem_nhds hw) fun _ hy ↦ phiExp_posPhiInv hy.le)
theorem hasDerivAt_negPhiInv {w : ℝ} (hw : 0 < w) :
    HasDerivAt negPhiInv (1 - exp (-negPhiInv w))⁻¹ w :=
  HasDerivAt.of_local_left_inverse (continuousOn_negPhiInv.continuousAt (Ici_mem_nhds hw))
    (hasDerivAt_phiExpNeg (negPhiInv w))
    (sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr (negPhiInv_pos hw)))).ne'
    (Filter.eventually_of_mem (Ioi_mem_nhds hw) fun _ hy ↦ phiExpNeg_negPhiInv hy.le)

/-! ### 2. Waldvogel Speed Functions and Strict Monotonicity -/

/-- Positive-branch Waldvogel speed function `Q₊(w) = √w / (e^{φ₊⁻¹(w)} - 1)` for `w > 0`. -/
noncomputable def posQ (w : ℝ) : ℝ :=
  if w ≤ 0 then 1 / √2 else √w / (exp (posPhiInv w) - 1)
theorem posQ_def : posQ = fun w ↦ if w ≤ 0 then 1 / √2 else √w / (exp (posPhiInv w) - 1) := by rfl
@[simp] theorem posQ_zero : posQ 0 = 1 / √2 := by rw [posQ_def]; simp
theorem posQ_of_pos {w : ℝ} (hw : 0 < w) : posQ w = √w / (exp (posPhiInv w) - 1) := by
  rw [posQ_def]; exact ite_eq_right (not_le.mpr hw)

/-- Negative-branch Waldvogel speed function `Q₋(w) = √w / (1 - e^{-φ₋⁻¹(w)})` for `w > 0`. -/
noncomputable def negQ (w : ℝ) : ℝ :=
  if w ≤ 0 then 1 / √2 else √w / (1 - exp (-negPhiInv w))
theorem negQ_def :
    negQ = fun w ↦ if w ≤ 0 then 1 / √2 else √w / (1 - exp (-negPhiInv w)) := by rfl
@[simp] theorem negQ_zero : negQ 0 = 1 / √2 := by rw [negQ_def]; simp
theorem negQ_of_pos {w : ℝ} (hw : 0 < w) : negQ w = √w / (1 - exp (-negPhiInv w)) := by
  rw [negQ_def]; exact ite_eq_right (not_le.mpr hw)

/-- Sum `W(w) = Q₊(w) + Q₋(w)` appearing in Waldvogel's period integral. -/
noncomputable def waldvogelSum (w : ℝ) : ℝ := posQ w + negQ w
theorem waldvogelSum_def : waldvogelSum = fun w ↦ posQ w + negQ w := by rfl
@[simp] theorem waldvogelSum_apply (w : ℝ) : waldvogelSum w = posQ w + negQ w := by rfl
theorem waldvogelSum_zero : waldvogelSum 0 = √2 := by
  rw [waldvogelSum_apply, posQ_zero, negQ_zero]
  have h2 : √(2 : ℝ) ≠ 0 := (sqrt_pos.mpr two_pos).ne'; field_simp [h2]; norm_num

private lemma nonneg_of_deriv_convex {D : Set ℝ} (hD : Convex ℝ D) (h0D : (0 : ℝ) ∈ D)
    {F F' : ℝ → ℝ} (h0 : F 0 = 0) (hd : ∀ t ∈ D, HasDerivAt F (F' t) t)
    (hnn : ∀ t ∈ interior D, 0 ≤ F' t) {u : ℝ} (huD : u ∈ D) (hu : 0 ≤ u) : 0 ≤ F u := by
  have hm := monotoneOn_of_deriv_nonneg hD (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    fun t ht ↦ (hd t (interior_subset ht)).deriv ▸ hnn t ht
  simpa [h0] using hm h0D huD hu

private lemma pos_of_deriv_convex {D : Set ℝ} (hD : Convex ℝ D) (h0D : (0 : ℝ) ∈ D)
    {F F' : ℝ → ℝ} (h0 : F 0 = 0) (hd : ∀ t ∈ D, HasDerivAt F (F' t) t)
    (hpos : ∀ t ∈ interior D, 0 < F' t) {u : ℝ} (huD : u ∈ D) (hu : 0 < u) : 0 < F u := by
  have hm := strictMonoOn_of_deriv_pos hD (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    fun t ht ↦ (hd t (interior_subset ht)).deriv ▸ hpos t ht
  simpa [h0] using hm h0D huD hu

private lemma hd_log_add {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun s ↦ s - log (1 + s)) (t / (1 + t)) t := by
  have hpos : (0 : ℝ) < 1 + t := by linarith
  exact ((hasDerivAt_id' t).sub (((hasDerivAt_id' t).const_add 1).log hpos.ne')).congr_deriv (by
    field_simp [hpos.ne']; ring)
private lemma hd_log_sub {t : ℝ} (ht : t < 1) :
    HasDerivAt (fun s ↦ -s - log (1 - s)) (t / (1 - t)) t := by
  have hpos : (0 : ℝ) < 1 - t := by linarith
  have hdl : HasDerivAt (fun s ↦ log (1 - s)) (-1 / (1 - t)) t := by
    simpa using ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)).log hpos.ne'
  exact ((hasDerivAt_neg t).fun_sub hdl).congr_deriv (by field_simp [hpos.ne']; ring)
private lemma posPhiInv_log_eq {w : ℝ} (hw : 0 ≤ w) :
    w = (exp (posPhiInv w) - 1) - log (1 + (exp (posPhiInv w) - 1)) := by
  have h := (phiExp_posPhiInv hw).symm; rw [phiExp_apply] at h
  rw [add_sub_cancel, log_exp]; linarith
private lemma negPhiInv_log_eq {w : ℝ} (hw : 0 ≤ w) :
    w = -(1 - exp (-negPhiInv w)) - log (1 - (1 - exp (-negPhiInv w))) := by
  have h := (phiExpNeg_negPhiInv hw).symm; rw [phiExpNeg_apply] at h
  rw [sub_sub_cancel, log_exp]; linarith

theorem posQ_bounds {w : ℝ} (hw : 0 < w) :
    √(1 / (2 * exp (posPhiInv w))) ≤ posQ w ∧ posQ w ≤ 1 / √2 := by
  set u := exp (posPhiInv w) - 1
  have hu : 0 < u := sub_pos.mpr (one_lt_exp_iff.mpr (posPhiInv_pos hw))
  have h1u : 1 + u = exp (posPhiInv w) := by simp [u]
  have hw_eq : w = u - log (1 + u) := posPhiInv_log_eq hw.le
  have hlo := nonneg_of_deriv_convex (convex_Ici 0) le_rfl
    (F := fun s ↦ (s - log (1 + s)) - s ^ 2 / (2 * (1 + s)))
    (F' := fun s ↦ s ^ 2 / (2 * (1 + s) ^ 2)) (by norm_num) (fun t ht ↦ by
      have hpos : (0 : ℝ) < 1 + t := by linarith [mem_Ici.mp ht]
      exact ((hd_log_add ht).fun_sub ((hasDerivAt_pow 2 t).fun_div
        (((hasDerivAt_id' t).const_add 1).const_mul 2) (by positivity))).congr_deriv
        (by field_simp [hpos.ne']; ring)) (fun _ _ ↦ by positivity) hu.le hu.le
  have hhi := nonneg_of_deriv_convex (convex_Ici 0) le_rfl
    (F := fun s ↦ s ^ 2 / 2 - (s - log (1 + s))) (F' := fun s ↦ s ^ 2 / (1 + s)) (by norm_num)
    (fun t ht ↦ by
      have hpos : (0 : ℝ) < 1 + t := by linarith [mem_Ici.mp ht]
      exact (((hasDerivAt_pow 2 t).div_const 2).fun_sub (hd_log_add ht)).congr_deriv
        (by field_simp [hpos.ne']; ring))
    (fun t ht ↦ by
      rw [interior_Ici] at ht; have : 0 < 1 + t := by linarith [mem_Ioi.mp ht]
      positivity) hu.le hu.le
  rw [← hw_eq, h1u] at hlo; rw [← hw_eq] at hhi; rw [posQ_of_pos hw]
  change √(1 / (2 * exp (posPhiInv w))) ≤ √w / u ∧ √w / u ≤ 1 / √2
  rw [← sqrt_sq hu.le, ← sqrt_div hw.le,
    show 1 / √2 = √(1 / 2 : ℝ) by rw [sqrt_div zero_le_one, sqrt_one]]
  exact ⟨sqrt_le_sqrt (by rw [le_div_iff₀ (sq_pos_of_pos hu)]; linarith [show
      1 / (2 * exp (posPhiInv w)) * u ^ 2 = u ^ 2 / (2 * exp (posPhiInv w)) by ring]),
    sqrt_le_sqrt (by rw [div_le_iff₀ (sq_pos_of_pos hu)]; linarith)⟩

theorem negQ_bounds {w : ℝ} (hw : 0 < w) :
    1 / √2 ≤ negQ w ∧ negQ w ≤ √(1 / (2 * exp (-negPhiInv w))) := by
  set v := 1 - exp (-negPhiInv w)
  have hv0 : 0 < v := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr (negPhiInv_pos hw)))
  have hv1 : v < 1 := by simp [v, exp_pos]
  have h1v : 1 - v = exp (-negPhiInv w) := by simp [v]
  have hw_eq : w = -v - log (1 - v) := negPhiInv_log_eq hw.le
  have hlo := nonneg_of_deriv_convex (convex_Ico 0 1) ⟨le_rfl, zero_lt_one⟩
    (F := fun s ↦ (-s - log (1 - s)) - s ^ 2 / 2) (F' := fun s ↦ s ^ 2 / (1 - s)) (by norm_num)
    (fun t ht ↦ by
      have hpos : (0 : ℝ) < 1 - t := by linarith [ht.2]
      exact ((hd_log_sub ht.2).fun_sub ((hasDerivAt_pow 2 t).div_const 2)).congr_deriv
        (by field_simp [hpos.ne']; ring))
    (fun t ht ↦ by rw [interior_Ico] at ht; exact div_nonneg (sq_nonneg _) (by linarith [ht.2]))
    ⟨hv0.le, hv1⟩ hv0.le
  have hhi := nonneg_of_deriv_convex (convex_Ico 0 1) ⟨le_rfl, zero_lt_one⟩
    (F := fun s ↦ s ^ 2 / (2 * (1 - s)) - (-s - log (1 - s)))
    (F' := fun s ↦ s ^ 2 / (2 * (1 - s) ^ 2)) (by norm_num) (fun t ht ↦ by
      have hpos : (0 : ℝ) < 1 - t := by linarith [ht.2]
      have hden : HasDerivAt (fun s : ℝ ↦ 2 * (1 - s)) (-2) t := by
        simpa using ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)).const_mul 2
      exact (((hasDerivAt_pow 2 t).fun_div hden (by positivity)).fun_sub
        (hd_log_sub ht.2)).congr_deriv (by field_simp [hpos.ne']; ring))
    (fun t ht ↦ by
      rw [interior_Ico] at ht; have : 0 < 1 - t := by linarith [ht.2]
      positivity) ⟨hv0.le, hv1⟩ hv0.le
  rw [← hw_eq] at hlo; rw [← hw_eq, h1v] at hhi; rw [negQ_of_pos hw]
  change 1 / √2 ≤ √w / v ∧ √w / v ≤ √(1 / (2 * exp (-negPhiInv w)))
  rw [← sqrt_sq hv0.le, ← sqrt_div hw.le,
    show 1 / √2 = √(1 / 2 : ℝ) by rw [sqrt_div zero_le_one, sqrt_one]]
  exact ⟨sqrt_le_sqrt (by rw [le_div_iff₀ (sq_pos_of_pos hv0)]; linarith),
    sqrt_le_sqrt (by rw [div_le_iff₀ (sq_pos_of_pos hv0)]; linarith [show
      1 / (2 * exp (-negPhiInv w)) * v ^ 2 = v ^ 2 / (2 * exp (-negPhiInv w)) by ring])⟩

private lemma tendsto_sqrt_inv_two_exp {g : ℝ → ℝ} (hg : Tendsto g (𝓝[≥] 0) (𝓝 0)) :
    Tendsto (fun t ↦ √(1 / (2 * exp (g t)))) (𝓝[≥] 0) (𝓝 (1 / √2)) := by
  have h1 : Tendsto (fun t ↦ exp (g t)) (𝓝[≥] 0) (𝓝 1) := by
    simpa [Function.comp_def] using continuous_exp.continuousAt.tendsto.comp hg
  simpa [sqrt_div zero_le_one] using ((tendsto_const_nhds (x := (1 : ℝ))).div
    ((tendsto_const_nhds (x := (2 : ℝ))).mul h1) (by norm_num)).sqrt

theorem continuousOn_posQ : ContinuousOn posQ (Ici 0) := fun w hw ↦ by
  rcases eq_or_lt_of_le (mem_Ici.mp hw) with rfl | hpos
  · rw [ContinuousWithinAt, posQ_zero]
    have hg : Tendsto posPhiInv (𝓝[≥] 0) (𝓝 0) := by
      have h := continuousOn_posPhiInv 0 le_rfl; rwa [ContinuousWithinAt, posPhiInv_zero] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_sqrt_inv_two_exp hg)
      tendsto_const_nhds
      (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦
        (eq_or_lt_of_le ht).elim (fun h ↦ by subst h; simp) fun h ↦ (posQ_bounds h).1)
      (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦
        (eq_or_lt_of_le ht).elim (fun h ↦ by subst h; simp) fun h ↦ (posQ_bounds h).2)
  · exact ((continuous_sqrt.continuousAt.div ((continuous_exp.continuousAt.comp
        (continuousOn_posPhiInv.continuousAt (Ici_mem_nhds hpos))).sub continuousAt_const)
        (sub_pos.mpr (one_lt_exp_iff.mpr (posPhiInv_pos hpos))).ne').congr
      (Filter.eventually_of_mem (Ioi_mem_nhds hpos) fun _ ht ↦
        (posQ_of_pos ht).symm)).continuousWithinAt

theorem continuousOn_negQ : ContinuousOn negQ (Ici 0) := fun w hw ↦ by
  rcases eq_or_lt_of_le (mem_Ici.mp hw) with rfl | hpos
  · rw [ContinuousWithinAt, negQ_zero]
    have hg : Tendsto (fun t ↦ -negPhiInv t) (𝓝[≥] 0) (𝓝 0) := by
      have h := continuousOn_negPhiInv 0 le_rfl
      rw [ContinuousWithinAt, negPhiInv_zero] at h; simpa using h.neg
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_sqrt_inv_two_exp hg)
      (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦
        (eq_or_lt_of_le ht).elim (fun h ↦ by subst h; simp) fun h ↦ (negQ_bounds h).1)
      (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦
        (eq_or_lt_of_le ht).elim (fun h ↦ by subst h; simp) fun h ↦ (negQ_bounds h).2)
  · exact ((continuous_sqrt.continuousAt.div (continuousAt_const.sub
        (continuous_exp.continuousAt.comp (continuous_neg.continuousAt.comp
          (continuousOn_negPhiInv.continuousAt (Ici_mem_nhds hpos)))))
        (sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr (negPhiInv_pos hpos)))).ne').congr
      (Filter.eventually_of_mem (Ioi_mem_nhds hpos) fun _ ht ↦
        (negQ_of_pos ht).symm)).continuousWithinAt

theorem continuousOn_waldvogelSum : ContinuousOn waldvogelSum (Ici 0) :=
  continuousOn_posQ.add continuousOn_negQ

/-- Derivative of `waldvogelSum` is strictly positive on `(0, ∞)` (Waldvogel 1986). -/
theorem deriv_waldvogelSum_pos {w : ℝ} (hw : 0 < w) : 0 < deriv waldvogelSum w := by
  set u := exp (posPhiInv w) - 1; set v := 1 - exp (-negPhiInv w)
  have hu : 0 < u := sub_pos.mpr (one_lt_exp_iff.mpr (posPhiInv_pos hw))
  have hv : 0 < v := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr (negPhiInv_pos hw)))
  have hv1 : v < 1 := by simp [v, exp_pos]
  have hsqw : 0 < √w := sqrt_pos.mpr hw
  have hdu : HasDerivAt (fun t ↦ exp (posPhiInv t) - 1) ((1 + u) / u) w :=
    (((hasDerivAt_posPhiInv hw).exp).sub_const 1).congr_deriv
      (by simp only [u, div_eq_mul_inv]; ring)
  have hdv : HasDerivAt (fun t ↦ 1 - exp (-negPhiInv t)) ((1 - v) / v) w :=
    ((hasDerivAt_const w (1 : ℝ)).fun_sub ((hasDerivAt_negPhiInv hw).fun_neg.exp)).congr_deriv
      (by simp only [v, div_eq_mul_inv]; ring)
  have hd_posQ : HasDerivAt posQ ((u ^ 2 - 2 * w * (1 + u)) / (2 * √w * u ^ 3)) w :=
    (show HasDerivAt (fun t ↦ √t / (exp (posPhiInv t) - 1)) _ w from
      ((hasDerivAt_sqrt hw.ne').fun_div hdu hu.ne').congr_deriv (by
        change (1 / (2 * √w) * u - √w * ((1 + u) / u)) / u ^ 2 = _
        field_simp [hsqw.ne', hu.ne']; rw [sq_sqrt hw.le]; ring)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds hw) fun _ ht ↦ posQ_of_pos ht)
  have hd_negQ : HasDerivAt negQ ((v ^ 2 - 2 * w * (1 - v)) / (2 * √w * v ^ 3)) w :=
    (show HasDerivAt (fun t ↦ √t / (1 - exp (-negPhiInv t))) _ w from
      ((hasDerivAt_sqrt hw.ne').fun_div hdv hv.ne').congr_deriv (by
        change (1 / (2 * √w) * v - √w * ((1 - v) / v)) / v ^ 2 = _
        field_simp [hsqw.ne', hv.ne']; rw [sq_sqrt hw.le]; ring)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds hw) fun _ ht ↦ negQ_of_pos ht)
  have hd_sum : HasDerivAt waldvogelSum
      (((u ^ 2 - 2 * w * (1 + u)) / u ^ 3 + (v ^ 2 - 2 * w * (1 - v)) / v ^ 3) / (2 * √w)) w :=
    (hd_posQ.add hd_negQ).congr_deriv (by field_simp [hsqw.ne', hu.ne', hv.ne'])
  rw [hd_sum.deriv]
  have hw_u : w = u - log (1 + u) := posPhiInv_log_eq hw.le
  have hw_v : w = -v - log (1 - v) := negPhiInv_log_eq hw.le
  have hP := pos_of_deriv_convex (convex_Ici 0) le_rfl
    (F := fun s ↦ (3 * s ^ 2 + s ^ 3) / (6 * (1 + s)) - (s - log (1 + s)))
    (F' := fun s ↦ s ^ 3 / (3 * (1 + s) ^ 2)) (by norm_num) (fun t ht ↦ by
      have hpos : (0 : ℝ) < 1 + t := by linarith [mem_Ici.mp ht]
      exact (((((hasDerivAt_pow 2 t).const_mul (3 : ℝ)).fun_add (hasDerivAt_pow 3 t)).fun_div
        (((hasDerivAt_id' t).const_add 1).const_mul (6 : ℝ)) (by positivity)).fun_sub
        (hd_log_add ht)).congr_deriv (by field_simp [hpos.ne']; ring))
    (fun t ht ↦ by
      rw [interior_Ici] at ht; have : 0 < t := ht; have : 0 < 1 + t := by linarith
      positivity) hu.le hu
  have hQ := pos_of_deriv_convex (convex_Ico 0 1) ⟨le_rfl, zero_lt_one⟩
    (F := fun s ↦ (3 * s ^ 2 - s ^ 3) / (6 * (1 - s)) - (-s - log (1 - s)))
    (F' := fun s ↦ s ^ 3 / (3 * (1 - s) ^ 2)) (by norm_num) (fun t ht ↦ by
      have hpos : (0 : ℝ) < 1 - t := by linarith [ht.2]
      have hden : HasDerivAt (fun s : ℝ ↦ 6 * (1 - s)) (-6) t := by
        simpa using ((hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id' t)).const_mul (6 : ℝ)
      exact (((((hasDerivAt_pow 2 t).const_mul (3 : ℝ)).fun_sub (hasDerivAt_pow 3 t)).fun_div
        hden (by positivity)).fun_sub (hd_log_sub ht.2)).congr_deriv
        (by field_simp [hpos.ne']; ring))
    (fun t ht ↦ by
      rw [interior_Ico] at ht; have : 0 < 1 - t := by linarith [ht.2]
      have : 0 < t := ht.1; positivity) ⟨hv.le, hv1⟩ hv
  have h1 : -(1 / 3 : ℝ) < (u ^ 2 - 2 * w * (1 + u)) / u ^ 3 := by
    rw [lt_div_iff₀ (pow_pos hu 3)]
    have := (lt_div_iff₀ (by linarith : (0 : ℝ) < 6 * (1 + u))).mp (by linarith : w < _); linarith
  have h2 : (1 / 3 : ℝ) < (v ^ 2 - 2 * w * (1 - v)) / v ^ 3 := by
    rw [lt_div_iff₀ (pow_pos hv 3)]
    have := (lt_div_iff₀ (by linarith : (0 : ℝ) < 6 * (1 - v))).mp (by linarith : w < _); linarith
  exact div_pos (by linarith) (by positivity)

/-- Waldvogel's Monotonicity Lemma: `waldvogelSum` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_waldvogelSum : StrictMonoOn waldvogelSum (Ici 0) :=
  strictMonoOn_of_deriv_pos (convex_Ici 0) continuousOn_waldvogelSum fun w hw ↦ by
    rw [interior_Ici] at hw; exact deriv_waldvogelSum_pos hw
theorem waldvogelSum_pos {w : ℝ} (hw : 0 ≤ w) : 0 < waldvogelSum w := by
  have := strictMonoOn_waldvogelSum.monotoneOn le_rfl hw hw
  rw [waldvogelSum_zero] at this; linarith [sqrt_pos.mpr two_pos]
theorem sqrt_lt_waldvogelSum {w : ℝ} (hw : 0 < w) : √w < waldvogelSum w := by
  rw [waldvogelSum_apply, posQ_of_pos hw, negQ_of_pos hw]
  have hp : 0 < √w / (exp (posPhiInv w) - 1) :=
    div_pos (sqrt_pos.mpr hw) (sub_pos.mpr (one_lt_exp_iff.mpr (posPhiInv_pos hw)))
  have hv0 : 0 < 1 - exp (-negPhiInv w) :=
    sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr (negPhiInv_pos hw)))
  have : √w < √w / (1 - exp (-negPhiInv w)) := by
    rw [lt_div_iff₀ hv0]; nlinarith [sqrt_pos.mpr hw, exp_pos (-negPhiInv w)]
  linarith
theorem tendsto_waldvogelSum_atTop : Tendsto waldvogelSum atTop atTop :=
  tendsto_atTop_mono' atTop (Filter.eventually_of_mem (Ioi_mem_atTop 0) fun _ hw ↦
    (sqrt_lt_waldvogelSum hw).le) tendsto_sqrt_atTop
theorem tendsto_waldvogelSum_nhdsWithin : Tendsto waldvogelSum (𝓝[>] 0) (𝓝 √2) := by
  have h := (continuousOn_waldvogelSum 0 le_rfl).mono Ioi_subset_Ici_self
  rw [ContinuousWithinAt, waldvogelSum_zero] at h; exact h

/-! ### 3. Period Integral, Monotonicity, Asymptotics, and Quadrant Time Lemma -/

/-- Autonomous Lotka-Volterra period function `τ(α₀, β₀, h)` on energy level `h > α₀ + β₀`. -/
noncomputable def volterraPeriod (α₀ β₀ h : ℝ) : ℝ :=
  (π / √(α₀ * β₀)) * ∫ r in (0 : ℝ)..1,
    waldvogelSum ((h - α₀ - β₀) * sin (π * r / 2) ^ 2 / β₀) *
    waldvogelSum ((h - α₀ - β₀) * cos (π * r / 2) ^ 2 / α₀)
theorem volterraPeriod_def (α₀ β₀ h : ℝ) :
    volterraPeriod α₀ β₀ h = (π / √(α₀ * β₀)) * ∫ r in (0 : ℝ)..1,
      waldvogelSum ((h - α₀ - β₀) * sin (π * r / 2) ^ 2 / β₀) *
      waldvogelSum ((h - α₀ - β₀) * cos (π * r / 2) ^ 2 / α₀) := by rfl

private lemma cont_quadProd {Q₁ Q₂ : ℝ → ℝ} (hQ₁ : ContinuousOn Q₁ (Ici 0))
    (hQ₂ : ContinuousOn Q₂ (Ici 0)) {α₀ β₀ E : ℝ} (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) (hE : 0 ≤ E) :
    Continuous (fun r : ℝ ↦ Q₁ (E * sin (π * r / 2) ^ 2 / β₀) *
      Q₂ (E * cos (π * r / 2) ^ 2 / α₀)) :=
  (hQ₁.comp_continuous (by fun_prop) fun _ ↦ mem_Ici.mpr (by positivity)).mul
    (hQ₂.comp_continuous (by fun_prop) fun _ ↦ mem_Ici.mpr (by positivity))

/-- Strict monotonicity of `h ↦ volterraPeriod α₀ β₀ h` on `(α₀ + β₀, ∞)` (Waldvogel 1986). -/
theorem strictMonoOn_volterraPeriod {α₀ β₀ : ℝ} (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) :
    StrictMonoOn (volterraPeriod α₀ β₀) (Ioi (α₀ + β₀)) := fun h₁ hh₁ h₂ hh₂ hlt ↦ by
  have hE₁ : 0 < h₁ - α₀ - β₀ := by linarith [mem_Ioi.mp hh₁]
  have hE₂ : 0 < h₂ - α₀ - β₀ := by linarith [mem_Ioi.mp hh₂]
  have hWm := strictMonoOn_waldvogelSum.monotoneOn
  refine mul_lt_mul_of_pos_left (integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
    (cont_quadProd continuousOn_waldvogelSum continuousOn_waldvogelSum hα₀ hβ₀ hE₁.le).continuousOn
    (cont_quadProd continuousOn_waldvogelSum continuousOn_waldvogelSum hα₀ hβ₀ hE₂.le).continuousOn
    (fun _ _ ↦ mul_le_mul (hWm (mem_Ici.mpr (by positivity)) (mem_Ici.mpr (by positivity))
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
          hβ₀.le))
      (hWm (mem_Ici.mpr (by positivity)) (mem_Ici.mpr (by positivity))
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
          hα₀.le)) (waldvogelSum_pos (by positivity)).le (waldvogelSum_pos (by positivity)).le)
    ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩) (div_pos pi_pos (sqrt_pos.mpr (mul_pos hα₀ hβ₀)))
  have hs : 0 < sin (π * (1 / 2) / 2) ^ 2 := by
    rw [show π * (1 / 2 : ℝ) / 2 = π / 4 by ring, sin_pi_div_four]; positivity
  have hc : 0 < cos (π * (1 / 2) / 2) ^ 2 := by
    rw [show π * (1 / 2 : ℝ) / 2 = π / 4 by ring, cos_pi_div_four]; positivity
  exact mul_lt_mul'' (strictMonoOn_waldvogelSum (mem_Ici.mpr (by positivity))
      (mem_Ici.mpr (by positivity))
      (div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (by linarith) hs) hβ₀))
    (strictMonoOn_waldvogelSum (mem_Ici.mpr (by positivity)) (mem_Ici.mpr (by positivity))
      (div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (by linarith) hc) hα₀))
    (waldvogelSum_pos (by positivity)).le (waldvogelSum_pos (by positivity)).le

/-- Divergence `volterraPeriod α₀ β₀ h → +∞` as `h → +∞`. -/
theorem tendsto_volterraPeriod_atTop {α₀ β₀ : ℝ} (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) :
    Tendsto (volterraPeriod α₀ β₀) atTop atTop := by
  have hlin : Tendsto (fun h : ℝ ↦ (π / (12 * α₀ * β₀)) * (h - α₀ - β₀)) atTop atTop :=
    (show Tendsto (fun h : ℝ ↦ h - α₀ - β₀) atTop atTop by
      simpa [sub_eq_add_neg] using (tendsto_id.atTop_add
        (tendsto_const_nhds (x := -α₀))).atTop_add (tendsto_const_nhds (x := -β₀))).const_mul_atTop
      (by positivity)
  refine tendsto_atTop_mono' atTop
    (Filter.eventually_of_mem (Ioi_mem_atTop (α₀ + β₀)) fun h hh ↦ ?_) hlin
  set E := h - α₀ - β₀; have hE : 0 < E := by linarith [mem_Ioi.mp hh]
  set f := fun r : ℝ ↦ waldvogelSum (E * sin (π * r / 2) ^ 2 / β₀) *
    waldvogelSum (E * cos (π * r / 2) ^ 2 / α₀)
  have hfc := cont_quadProd continuousOn_waldvogelSum continuousOn_waldvogelSum hα₀ hβ₀ hE.le
  have hf_nn : ∀ r : ℝ, 0 ≤ f r := fun _ ↦
    mul_nonneg (waldvogelSum_pos (by positivity)).le (waldvogelSum_pos (by positivity)).le
  have hsplit : ∫ r in (0 : ℝ)..1, f r = (∫ r in (0 : ℝ)..(1 / 3), f r) +
      ((∫ r in (1 / 3 : ℝ)..(2 / 3), f r) + ∫ r in (2 / 3 : ℝ)..1, f r) := by
    rw [integral_add_adjacent_intervals (hfc.intervalIntegrable _ _) (hfc.intervalIntegrable _ _),
      integral_add_adjacent_intervals (hfc.intervalIntegrable _ _) (hfc.intervalIntegrable _ _)]
  have hmo := integral_mono_on (μ := MeasureTheory.volume) (by norm_num : (1 / 3 : ℝ) ≤ 2 / 3)
    intervalIntegrable_const (hfc.intervalIntegrable _ _) fun r hr ↦ by
      have hs : (1 / 2 : ℝ) ≤ sin (π * r / 2) := sin_pi_div_six ▸ sin_le_sin_of_le_of_le_pi_div_two
        (by nlinarith [pi_pos]) (by nlinarith [hr.2, pi_pos]) (by nlinarith [hr.1, pi_pos])
      have hc : (1 / 2 : ℝ) ≤ cos (π * r / 2) := cos_pi_div_three ▸ cos_le_cos_of_nonneg_of_le_pi
        (by nlinarith [hr.1, pi_pos]) (by nlinarith [pi_pos]) (by nlinarith [hr.2, pi_pos])
      have hs2 : E / (4 * β₀) ≤ E * sin (π * r / 2) ^ 2 / β₀ := by
        have : (1 / 4 : ℝ) ≤ sin (π * r / 2) ^ 2 := by nlinarith
        rw [div_le_div_iff₀ (by positivity) hβ₀]; nlinarith [mul_pos hE hβ₀]
      have hc2 : E / (4 * α₀) ≤ E * cos (π * r / 2) ^ 2 / α₀ := by
        have : (1 / 4 : ℝ) ≤ cos (π * r / 2) ^ 2 := by nlinarith
        rw [div_le_div_iff₀ (by positivity) hα₀]; nlinarith [mul_pos hE hα₀]
      have hprod : √(E / (4 * β₀)) * √(E / (4 * α₀)) = E / (4 * √(α₀ * β₀)) := by
        rw [← sqrt_mul (by positivity), show E / (4 * β₀) * (E / (4 * α₀)) =
          (E / 4) ^ 2 / (α₀ * β₀) by ring, sqrt_div (sq_nonneg _), sqrt_sq (by positivity), div_div]
      exact hprod ▸ mul_le_mul ((sqrt_lt_waldvogelSum (by positivity)).le.trans
          (strictMonoOn_waldvogelSum.monotoneOn (mem_Ici.mpr (by positivity))
            (mem_Ici.mpr (by positivity)) hs2))
        ((sqrt_lt_waldvogelSum (by positivity)).le.trans (strictMonoOn_waldvogelSum.monotoneOn
          (mem_Ici.mpr (by positivity)) (mem_Ici.mpr (by positivity)) hc2))
        (sqrt_nonneg _) (waldvogelSum_pos (by positivity)).le
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmo
  have hint : (1 / 3 : ℝ) * (E / (4 * √(α₀ * β₀))) ≤ ∫ r in (0 : ℝ)..1, f r := by
    linarith [hsplit, show ((2 / 3 : ℝ) - 1 / 3) * (E / (4 * √(α₀ * β₀))) =
        (1 / 3 : ℝ) * (E / (4 * √(α₀ * β₀))) by ring,
      integral_nonneg (μ := MeasureTheory.volume) (by norm_num : (0 : ℝ) ≤ 1 / 3) fun r _ ↦ hf_nn r,
      integral_nonneg (μ := MeasureTheory.volume) (by norm_num : (2 / 3 : ℝ) ≤ 1) fun r _ ↦ hf_nn r]
  rw [volterraPeriod_def]; refine le_trans ?_ (mul_le_mul_of_nonneg_left hint (by positivity))
  have hsq : √(α₀ * β₀) * √(α₀ * β₀) = α₀ * β₀ := mul_self_sqrt (mul_pos hα₀ hβ₀).le
  have hne : √(α₀ * β₀) ≠ 0 := (sqrt_pos.mpr (mul_pos hα₀ hβ₀)).ne'
  field_simp [hne, hα₀.ne', hβ₀.ne']; nlinarith [hsq]

/-- Small-amplitude limit `volterraPeriod α₀ β₀ h → 2 * π / √(α₀ * β₀)` as `h → (α₀ + β₀)⁺`. -/
theorem tendsto_volterraPeriod_nhdsWithin {α₀ β₀ : ℝ} (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) :
    Tendsto (volterraPeriod α₀ β₀) (𝓝[>] (α₀ + β₀)) (𝓝 (2 * π / √(α₀ * β₀))) := by
  have hW : ∀ {c : ℝ}, 0 < c → Tendsto (fun h ↦ waldvogelSum ((h - α₀ - β₀) / c))
      (𝓝[>] (α₀ + β₀)) (𝓝 √2) := fun {c} hc ↦ tendsto_waldvogelSum_nhdsWithin.comp <|
    tendsto_nhdsWithin_iff.mpr ⟨by
      have hc' : Continuous (fun h : ℝ ↦ (h - α₀ - β₀) / c) := by fun_prop
      simpa [sub_sub] using (hc'.continuousAt (x := α₀ + β₀)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi (α₀ + β₀))),
      Filter.eventually_of_mem self_mem_nhdsWithin fun _ hh ↦
        div_pos (by linarith [mem_Ioi.mp hh]) hc⟩
  have hhi : Tendsto (fun h ↦ (π / √(α₀ * β₀)) *
      (waldvogelSum ((h - α₀ - β₀) / β₀) * waldvogelSum ((h - α₀ - β₀) / α₀)))
      (𝓝[>] (α₀ + β₀)) (𝓝 (2 * π / √(α₀ * β₀))) := by
    have h1 := (tendsto_const_nhds (x := π / √(α₀ * β₀))).mul ((hW hβ₀).mul (hW hα₀))
    rwa [show (π / √(α₀ * β₀)) * (√2 * √2) = 2 * π / √(α₀ * β₀) by
      rw [mul_self_sqrt (by norm_num)]; ring] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi
    (Filter.eventually_of_mem self_mem_nhdsWithin fun h hh ↦ ?_)
    (Filter.eventually_of_mem self_mem_nhdsWithin fun h hh ↦ ?_)
  · have hEp : 0 < h - α₀ - β₀ := by linarith [mem_Ioi.mp hh]
    have hmo := integral_mono_on (μ := MeasureTheory.volume) zero_le_one intervalIntegrable_const
      ((cont_quadProd continuousOn_waldvogelSum continuousOn_waldvogelSum hα₀ hβ₀
        hEp.le).intervalIntegrable 0 1) fun _ _ ↦ by
      calc (2 : ℝ) = √2 * √2 := (mul_self_sqrt (by norm_num)).symm
        _ ≤ _ := mul_le_mul (waldvogelSum_zero ▸ strictMonoOn_waldvogelSum.monotoneOn le_rfl
            (mem_Ici.mpr (by positivity)) (by positivity))
          (waldvogelSum_zero ▸ strictMonoOn_waldvogelSum.monotoneOn le_rfl
            (mem_Ici.mpr (by positivity)) (by positivity))
          (sqrt_nonneg _) (waldvogelSum_pos (by positivity)).le
    simp only [intervalIntegral.integral_const, sub_zero, one_smul] at hmo; rw [volterraPeriod_def]
    exact (show 2 * π / √(α₀ * β₀) = (π / √(α₀ * β₀)) * 2 by ring) ▸
      mul_le_mul_of_nonneg_left hmo (by positivity)
  · have hEp : 0 < h - α₀ - β₀ := by linarith [mem_Ioi.mp hh]
    have hmo := integral_mono_on (μ := MeasureTheory.volume) zero_le_one
      ((cont_quadProd continuousOn_waldvogelSum continuousOn_waldvogelSum hα₀ hβ₀
        hEp.le).intervalIntegrable 0 1) intervalIntegrable_const fun _ _ ↦ mul_le_mul
      (strictMonoOn_waldvogelSum.monotoneOn (mem_Ici.mpr (by positivity))
        (mem_Ici.mpr (by positivity))
        (div_le_div_of_nonneg_right (mul_le_of_le_one_right hEp.le (sin_sq_le_one _)) hβ₀.le))
      (strictMonoOn_waldvogelSum.monotoneOn (mem_Ici.mpr (by positivity))
        (mem_Ici.mpr (by positivity))
        (div_le_div_of_nonneg_right (mul_le_of_le_one_right hEp.le (cos_sq_le_one _)) hα₀.le))
      (waldvogelSum_pos (by positivity)).le (waldvogelSum_pos (by positivity)).le
    rw [volterraPeriod_def]; exact mul_le_mul_of_nonneg_left (by simpa using hmo) (by positivity)

/-- General first-quadrant traversal-time integral for separable planar Hamiltonian systems
`X' = -α₀ Φ₂'(Y)`, `Y' = β₀ Φ₁'(X)` moving from `(X 0, 0)` to `(0, Y T_q)` with energy `E`. -/
theorem genQuadTime_eq_integral {α₀ β₀ E T_q : ℝ} (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) (hE : 0 < E)
    (hTq : 0 < T_q) {Φ₁ Φ₂ Φ₁' Φ₂' Q₁ Q₂ X Y : ℝ → ℝ} (hΦ₁_0 : Φ₁ 0 = 0) (hΦ₂_0 : Φ₂ 0 = 0)
    (hΦ₁_d : ∀ s ≥ 0, HasDerivAt Φ₁ (Φ₁' s) s) (hΦ₂_d : ∀ s ≥ 0, HasDerivAt Φ₂ (Φ₂' s) s)
    (hΦ₁'_pos : ∀ s > 0, 0 < Φ₁' s) (hΦ₂'_pos : ∀ s > 0, 0 < Φ₂' s)
    (hQ₁_c : ContinuousOn Q₁ (Ici 0)) (hQ₂_c : ContinuousOn Q₂ (Ici 0))
    (hQ₁_eq : ∀ s > 0, Q₁ (Φ₁ s) = √(Φ₁ s) / Φ₁' s)
    (hQ₂_eq : ∀ s > 0, Q₂ (Φ₂ s) = √(Φ₂ s) / Φ₂' s)
    (hX_c : ContinuousOn X (Icc 0 T_q)) (hY_c : ContinuousOn Y (Icc 0 T_q))
    (hX_d : ∀ s ∈ Ioo 0 T_q, HasDerivAt X (-α₀ * Φ₂' (Y s)) s)
    (hY_d : ∀ s ∈ Ioo 0 T_q, HasDerivAt Y (β₀ * Φ₁' (X s)) s)
    (hX0 : 0 < X 0) (hY0 : Y 0 = 0) (hXT : X T_q = 0) (hYT : 0 < Y T_q)
    (hXY_pos : ∀ s ∈ Ioo 0 T_q, 0 < X s ∧ 0 < Y s) (hE0 : β₀ * Φ₁ (X 0) = E) :
    T_q = (π / √(α₀ * β₀)) * ∫ r in (0 : ℝ)..1,
      Q₁ (E * sin (π * r / 2) ^ 2 / β₀) * Q₂ (E * cos (π * r / 2) ^ 2 / α₀) := by
  have hX_nn : ∀ s ∈ Icc 0 T_q, 0 ≤ X s := fun s hs ↦ (eq_or_lt_of_le hs.1).elim (· ▸ hX0.le)
    fun h1 ↦ (eq_or_lt_of_le hs.2).elim (fun h2 ↦ h2 ▸ hXT.ge) fun h2 ↦ (hXY_pos s ⟨h1, h2⟩).1.le
  have hY_nn : ∀ s ∈ Icc 0 T_q, 0 ≤ Y s := fun s hs ↦ (eq_or_lt_of_le hs.1).elim
    (fun h1 ↦ h1 ▸ hY0.ge) fun h1 ↦ (eq_or_lt_of_le hs.2).elim (· ▸ hYT.le)
    fun h2 ↦ (hXY_pos s ⟨h1, h2⟩).2.le
  have hΦ₁_c : ContinuousOn Φ₁ (Ici 0) := fun s hs ↦ (hΦ₁_d s hs).continuousAt.continuousWithinAt
  have hΦ₂_c : ContinuousOn Φ₂ (Ici 0) := fun s hs ↦ (hΦ₂_d s hs).continuousAt.continuousWithinAt
  have hΦ₁_pos : ∀ s > 0, 0 < Φ₁ s := fun s hs ↦ pos_of_deriv_convex (convex_Ici 0) le_rfl hΦ₁_0
    hΦ₁_d (fun t ht ↦ by rw [interior_Ici] at ht; exact hΦ₁'_pos t ht) hs.le hs
  have hΦ₂_pos : ∀ s > 0, 0 < Φ₂ s := fun s hs ↦ pos_of_deriv_convex (convex_Ici 0) le_rfl hΦ₂_0
    hΦ₂_d (fun t ht ↦ by rw [interior_Ici] at ht; exact hΦ₂'_pos t ht) hs.le hs
  have hE_eq : ∀ s ∈ Icc 0 T_q, β₀ * Φ₁ (X s) + α₀ * Φ₂ (Y s) = E := fun s hs ↦ by
    rcases eq_or_lt_of_le hs.1 with rfl | hs0
    · rw [hY0, hΦ₂_0, mul_zero, add_zero, hE0]
    · obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope (fun s ↦ β₀ * Φ₁ (X s) + α₀ * Φ₂ (Y s))
        (fun _ ↦ 0) hs0 (((continuousOn_const.mul (hΦ₁_c.comp hX_c hX_nn)).add
          (continuousOn_const.mul (hΦ₂_c.comp hY_c hY_nn))).mono (Icc_subset_Icc_right hs.2))
        fun t ht ↦ by
          have hts : t ∈ Ioo 0 T_q := ⟨ht.1, ht.2.trans_le hs.2⟩
          exact ((((hΦ₁_d (X t) (hXY_pos t hts).1.le).comp t (hX_d t hts)).const_mul β₀).add
            (((hΦ₂_d (Y t) (hXY_pos t hts).2.le).comp t (hY_d t hts)).const_mul α₀)).congr_deriv
            (by ring)
      have := (div_eq_zero_iff.mp hslope.symm).resolve_right (sub_pos.mpr hs0).ne'
      rw [hY0, hΦ₂_0, mul_zero, add_zero, hE0] at this; linarith
  set integrand := fun r : ℝ ↦
    Q₁ (E * sin (π * r / 2) ^ 2 / β₀) * Q₂ (E * cos (π * r / 2) ^ 2 / α₀)
  let G := fun r : ℝ ↦ (π / √(α₀ * β₀)) * ∫ u in (0 : ℝ)..r, integrand u
  have hG_d : ∀ r : ℝ, HasDerivAt G ((π / √(α₀ * β₀)) * integrand r) r := fun r ↦
    ((cont_quadProd hQ₁_c hQ₂_c hα₀ hβ₀ hE.le).integral_hasStrictDerivAt 0 r).hasDerivAt.const_mul _
  let u := fun s : ℝ ↦ β₀ * Φ₁ (X s) / E; let r := fun s : ℝ ↦ (2 / π) * arcsin √(u s)
  let H := fun s : ℝ ↦ G (r s) + s
  have hHc : ContinuousOn H (Icc 0 T_q) :=
    ((Differentiable.continuous fun x ↦ (hG_d x).differentiableAt).comp_continuousOn
      (continuousOn_const.mul (continuous_arcsin.comp_continuousOn
        (continuous_sqrt.comp_continuousOn
          ((continuousOn_const.mul (hΦ₁_c.comp hX_c hX_nn)).div_const E))))).add continuousOn_id
  have hHd : ∀ s ∈ Ioo 0 T_q, HasDerivAt H 0 s := fun s hs ↦ by
    obtain ⟨hXs, hYs⟩ := hXY_pos s hs
    have hΦ₁s := hΦ₁_pos (X s) hXs; have hΦ₂s := hΦ₂_pos (Y s) hYs
    have hEs := hE_eq s (Ioo_subset_Icc_self hs)
    have hus_pos : 0 < u s := div_pos (mul_pos hβ₀ hΦ₁s) hE
    have h1mu : 1 - u s = α₀ * Φ₂ (Y s) / E := by dsimp only [u]; field_simp [hE.ne']; linarith
    have hus_lt : u s < 1 := by linarith [show 0 < α₀ * Φ₂ (Y s) / E by positivity]
    have hsq_pos : 0 < √(u s) := sqrt_pos.mpr hus_pos
    have hsq_lt : √(u s) < 1 := (sqrt_lt' zero_lt_one).mpr (by simpa using hus_lt)
    have hdu : HasDerivAt u (-(α₀ * β₀ / E) * Φ₁' (X s) * Φ₂' (Y s)) s :=
      ((((hΦ₁_d (X s) hXs.le).comp s (hX_d s hs)).const_mul β₀).div_const E).congr_deriv (by ring)
    have hdas : HasDerivAt (fun t ↦ arcsin √(u t))
        ((1 / √(1 - √(u s) ^ 2)) *
          ((-(α₀ * β₀ / E) * Φ₁' (X s) * Φ₂' (Y s)) / (2 * √(u s)))) s := by
      simpa [Function.comp_def] using
        (hasDerivAt_arcsin (x := √(u s)) (by linarith) hsq_lt.ne).comp s (hdu.sqrt hus_pos.ne')
    have h1msq : 1 - √(u s) ^ 2 = α₀ * Φ₂ (Y s) / E := by rw [sq_sqrt hus_pos.le, h1mu]
    have hden_eq : √(1 - √(u s) ^ 2) * √(u s) = √(α₀ * β₀) * √(Φ₁ (X s)) * √(Φ₂ (Y s)) / E := by
      rw [h1msq, ← sqrt_mul (by positivity), show α₀ * Φ₂ (Y s) / E * (β₀ * Φ₁ (X s) / E) =
          (α₀ * β₀) * Φ₁ (X s) * Φ₂ (Y s) / E ^ 2 by ring,
        sqrt_div (by positivity), sqrt_sq hE.le, sqrt_mul (by positivity), sqrt_mul (by positivity)]
    have hab := (sqrt_pos.mpr (mul_pos hα₀ hβ₀)).ne'
    have hsq1 := (sqrt_pos.mpr hΦ₁s).ne'; have hsq2 := (sqrt_pos.mpr hΦ₂s).ne'
    have hdr : HasDerivAt r (-(√(α₀ * β₀) / π) *
        (Φ₁' (X s) / √(Φ₁ (X s))) * (Φ₂' (Y s) / √(Φ₂ (Y s)))) s := by
      refine (hdas.const_mul (2 / π)).congr_deriv ?_
      have hsq_1m : √(1 - √(u s) ^ 2) ≠ 0 := by
        rw [h1msq]; exact (sqrt_pos.mpr (div_pos (mul_pos hα₀ hΦ₂s) hE)).ne'
      have hre : (2 / π) * ((1 / √(1 - √(u s) ^ 2)) *
          ((-(α₀ * β₀ / E) * Φ₁' (X s) * Φ₂' (Y s)) / (2 * √(u s)))) =
          (-(α₀ * β₀ / E) * Φ₁' (X s) * Φ₂' (Y s)) /
          (π * (√(1 - √(u s) ^ 2) * √(u s))) := by field_simp [pi_pos.ne', hsq_1m, hsq_pos.ne']
      rw [hre, hden_eq]; field_simp [pi_pos.ne', hE.ne', hab, hsq1, hsq2]
      rw [sq_sqrt (mul_pos hα₀ hβ₀).le]; ring
    have hsin_r : sin (π * r s / 2) = √(u s) := by
      rw [show π * r s / 2 = arcsin √(u s) by dsimp only [r]; field_simp [pi_pos.ne'],
        sin_arcsin (by linarith) hsq_lt.le]
    have harg1 : E * sin (π * r s / 2) ^ 2 / β₀ = Φ₁ (X s) := by
      rw [hsin_r, sq_sqrt hus_pos.le]; dsimp only [u]; field_simp [hE.ne', hβ₀.ne']
    have harg2 : E * cos (π * r s / 2) ^ 2 / α₀ = Φ₂ (Y s) := by
      rw [cos_sq', hsin_r, sq_sqrt hus_pos.le, h1mu]; field_simp [hE.ne', hα₀.ne']
    refine (((hG_d (r s)).comp s hdr).add (hasDerivAt_id' s)).congr_deriv ?_
    have h1' := (hΦ₁'_pos (X s) hXs).ne'; have h2' := (hΦ₂'_pos (Y s) hYs).ne'
    dsimp only [integrand]; rw [harg1, harg2, hQ₁_eq (X s) hXs, hQ₂_eq (Y s) hYs]
    field_simp [pi_pos.ne', hab, hsq1, hsq2, h1', h2']; ring
  obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope H (fun _ ↦ 0) hTq hHc hHd
  have hH_eq : H T_q = H 0 := by
    have := (div_eq_zero_iff.mp hslope.symm).resolve_right (sub_pos.mpr hTq).ne'; linarith
  have hr0 : r 0 = 1 := by
    dsimp only [r, u]; rw [hE0, div_self hE.ne', sqrt_one, arcsin_one]; field_simp [pi_pos.ne']
  have hrT : r T_q = 0 := by
    dsimp only [r, u]; rw [hXT, hΦ₁_0, mul_zero, zero_div, sqrt_zero, arcsin_zero, mul_zero]
  dsimp only [H] at hH_eq
  rw [hrT, hr0, show G 0 = 0 by simp [G], zero_add, add_zero] at hH_eq; exact hH_eq

/-! ### 4. Autonomous Periodic Orbits, Minimal Period, and Polar Angle Winding -/

private lemma planarFlow_aut_add {lam α₀ β₀ : ℝ} (hlam : 0 ≤ lam) (hα₀ : 0 ≤ α₀) (hβ₀ : 0 ≤ β₀)
    (t₁ t₂ : ℝ) (z₀ : ℝ × ℝ) :
    planarFlow lam (fun _ ↦ α₀) (fun _ ↦ β₀) expSubOne expSubOne 0 (t₁ + t₂) z₀ =
      planarFlow lam (fun _ ↦ α₀) (fun _ ↦ β₀) expSubOne expSubOne 0 t₂
        (planarFlow lam (fun _ ↦ α₀) (fun _ ↦ β₀) expSubOne expSubOne 0 t₁ z₀) := by
  rw [← planarFlow_comp hlam continuous_const continuous_const (fun _ ↦ hα₀) (fun _ ↦ hβ₀)
    admissibleNonlinearities_expSubOne 0 t₁ (t₁ + t₂) z₀]
  let γ := fun t ↦ planarFlow lam (fun _ ↦ α₀) (fun _ ↦ β₀) expSubOne expSubOne 0 (t - t₁)
    (planarFlow lam (fun _ ↦ α₀) (fun _ ↦ β₀) expSubOne expSubOne 0 t₁ z₀)
  have hγ : IsGlobalODESol (generalPlanarField lam (fun _ ↦ α₀) (fun _ ↦ β₀) expSubOne expSubOne)
      γ := fun t ↦ by
    simpa [γ, Function.comp_def, generalPlanarField_apply] using
      (hasDerivAt_planarFlow hlam continuous_const continuous_const (fun _ ↦ hα₀) (fun _ ↦ hβ₀)
        admissibleNonlinearities_expSubOne 0 _ (t - t₁)).scomp t ((hasDerivAt_id' t).sub_const t₁)
  simpa [γ, planarFlow_init] using
    (eq_planarFlow_of_isGlobalODESol continuous_const continuous_const
      admissibleNonlinearities_expSubOne.1 admissibleNonlinearities_expSubOne.2.1
      hγ t₁ (t₁ + t₂)).symm

private lemma planarFlow_aut_scale {lam α₀ β₀ : ℝ} (hα₀ : 0 ≤ α₀) (hβ₀ : 0 ≤ β₀)
    (t : ℝ) (z₀ : ℝ × ℝ) :
    planarFlow lam (fun _ ↦ α₀) (fun _ ↦ β₀) expSubOne expSubOne 0 t z₀ =
      planarFlow 1 (fun _ ↦ α₀) (fun _ ↦ β₀) expSubOne expSubOne 0 (lam * t) z₀ := by
  let γ := fun s ↦ planarFlow 1 (fun _ ↦ α₀) (fun _ ↦ β₀) expSubOne expSubOne 0 (lam * s) z₀
  have hγ : IsGlobalODESol (generalPlanarField lam (fun _ ↦ α₀) (fun _ ↦ β₀) expSubOne expSubOne)
      γ := fun s ↦ ((hasDerivAt_planarFlow zero_le_one continuous_const continuous_const
    (fun _ ↦ hα₀) (fun _ ↦ hβ₀) admissibleNonlinearities_expSubOne 0 z₀ (lam * s)).scomp s
    (by simpa using (hasDerivAt_id' s).const_mul lam)).congr_deriv
    (by ext <;> simp [generalPlanarField_apply] <;> ring)
  simpa [γ, planarFlow_init] using
    (eq_planarFlow_of_isGlobalODESol continuous_const continuous_const
      admissibleNonlinearities_expSubOne.1 admissibleNonlinearities_expSubOne.2.1 hγ 0 t).symm

private lemma odePolarAngle_aut_scale {lam α₀ β₀ : ℝ} (hlam : 0 ≤ lam) (hα₀ : 0 ≤ α₀)
    (hβ₀ : 0 ≤ β₀) {z₀ : ℝ × ℝ} (hz₀ : z₀ ≠ (0, 0)) (θ₀ t : ℝ) :
    odePolarAngle lam (fun _ ↦ α₀) (fun _ ↦ β₀) expSubOne expSubOne θ₀ z₀ t =
      odePolarAngle 1 (fun _ ↦ α₀) (fun _ ↦ β₀) expSubOne expSubOne θ₀ z₀ (lam * t) := by
  have hD : ∀ s : ℝ, HasDerivAt (fun u ↦
      odePolarAngle lam (fun _ ↦ α₀) (fun _ ↦ β₀) expSubOne expSubOne θ₀ z₀ u -
      odePolarAngle 1 (fun _ ↦ α₀) (fun _ ↦ β₀) expSubOne expSubOne θ₀ z₀ (lam * u)) 0 s :=
    fun s ↦ ((hasDerivAt_odePolarAngle hlam continuous_const continuous_const (fun _ ↦ hα₀)
      (fun _ ↦ hβ₀) admissibleNonlinearities_expSubOne hz₀ θ₀ s).fun_sub
      ((hasDerivAt_odePolarAngle zero_le_one continuous_const continuous_const (fun _ ↦ hα₀)
        (fun _ ↦ hβ₀) admissibleNonlinearities_expSubOne hz₀ θ₀ (lam * s)).comp s
        (by simpa using (hasDerivAt_id' s).const_mul lam))).congr_deriv (by
      rw [planarFlow_aut_scale hα₀ hβ₀]; simp only [polarAngVel_def]; ring)
  have h0 := is_const_of_deriv_eq_zero (fun s ↦ (hD s).differentiableAt) (fun s ↦ (hD s).deriv) t 0
  simp only [mul_zero, odePolarAngle_zero, sub_self] at h0; linarith

private lemma odePolarAngle_shift_sub_const {α₀ β₀ : ℝ} (hα₀ : 0 ≤ α₀) (hβ₀ : 0 ≤ β₀)
    {z₁ z₂ : ℝ × ℝ} (hz₁ : z₁ ≠ (0, 0)) (hz₂ : z₂ ≠ (0, 0)) (θ₁ θ₂ a b : ℝ)
    (hfl : ∀ u : ℝ, planarFlow 1 (fun _ ↦ α₀) (fun _ ↦ β₀) expSubOne expSubOne 0 (a + u) z₁ =
      planarFlow 1 (fun _ ↦ α₀) (fun _ ↦ β₀) expSubOne expSubOne 0 (b + u) z₂) (u₁ u₂ : ℝ) :
    odePolarAngle 1 (fun _ ↦ α₀) (fun _ ↦ β₀) expSubOne expSubOne θ₁ z₁ (a + u₁) -
      odePolarAngle 1 (fun _ ↦ α₀) (fun _ ↦ β₀) expSubOne expSubOne θ₂ z₂ (b + u₁) =
    odePolarAngle 1 (fun _ ↦ α₀) (fun _ ↦ β₀) expSubOne expSubOne θ₁ z₁ (a + u₂) -
      odePolarAngle 1 (fun _ ↦ α₀) (fun _ ↦ β₀) expSubOne expSubOne θ₂ z₂ (b + u₂) := by
  have hd : ∀ u : ℝ, HasDerivAt (fun s ↦
      odePolarAngle 1 (fun _ ↦ α₀) (fun _ ↦ β₀) expSubOne expSubOne θ₁ z₁ (a + s) -
      odePolarAngle 1 (fun _ ↦ α₀) (fun _ ↦ β₀) expSubOne expSubOne θ₂ z₂ (b + s)) 0 u := fun u ↦
    (((hasDerivAt_odePolarAngle zero_le_one continuous_const continuous_const (fun _ ↦ hα₀)
      (fun _ ↦ hβ₀) admissibleNonlinearities_expSubOne hz₁ θ₁ (a + u)).comp u
      ((hasDerivAt_id' u).const_add a)).fun_sub
      ((hasDerivAt_odePolarAngle zero_le_one continuous_const continuous_const (fun _ ↦ hα₀)
        (fun _ ↦ hβ₀) admissibleNonlinearities_expSubOne hz₂ θ₂ (b + u)).comp u
        ((hasDerivAt_id' u).const_add b))).congr_deriv
      (by rw [mul_one, mul_one, hfl u]; simp [polarAngVel_def])
  exact is_const_of_deriv_eq_zero (fun u ↦ (hd u).differentiableAt) (fun u ↦ (hd u).deriv) u₁ u₂

private lemma volterraEnergy_eq_phiExp (α₀ β₀ : ℝ) (p : ℝ × ℝ) :
    volterraEnergy α₀ β₀ p = α₀ + β₀ + α₀ * phiExp p.2 + β₀ * phiExp p.1 := by
  rw [volterraEnergy_def, phiExp_apply, phiExp_apply]; ring
private lemma ne_zero_of_volterraEnergy_gt {α₀ β₀ h : ℝ} (hh : α₀ + β₀ < h) {p : ℝ × ℝ}
    (hp : volterraEnergy α₀ β₀ p = h) : p ≠ (0, 0) := fun h0 ↦ by
  rw [h0, volterraEnergy_eq_phiExp, phiExp_zero] at hp; linarith

private lemma exists_polarAngVel_lower_bound {α₀ β₀ h : ℝ} (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀)
    (hh : α₀ + β₀ < h) :
    ∃ c > 0, ∀ p : ℝ × ℝ, volterraEnergy α₀ β₀ p = h →
      c ≤ polarAngVel 1 (fun _ ↦ α₀) (fun _ ↦ β₀) expSubOne expSubOne 0 p := by
  set Γ := {p : ℝ × ℝ | volterraEnergy α₀ β₀ p = h}; set E := h - α₀ - β₀
  have hve_c : Continuous (volterraEnergy α₀ β₀) := by
    rw [show volterraEnergy α₀ β₀ = fun p ↦ α₀ * (exp p.2 - p.2) + β₀ * (exp p.1 - p.1) from
      funext (volterraEnergy_def α₀ β₀)]; fun_prop
  have hK : IsCompact Γ := (isCompact_closedBall (0 : ℝ × ℝ)
      (max (E / β₀ + 1) (E / α₀ + 1))).of_isClosed_subset (isClosed_eq hve_c continuous_const)
    fun p hp ↦ by
      rw [mem_closedBall, dist_zero_right]
      have hEq : α₀ * phiExp p.2 + β₀ * phiExp p.1 = E := by
        have := volterraEnergy_eq_phiExp α₀ β₀ p; change volterraEnergy α₀ β₀ p = h at hp; linarith
      have hx := (le_div_iff₀' hβ₀).mpr (show β₀ * phiExp p.1 ≤ E by
        linarith [mul_nonneg hα₀.le (phiExp_nonneg p.2)])
      have hy := (le_div_iff₀' hα₀).mpr (show α₀ * phiExp p.2 ≤ E by
        linarith [mul_nonneg hβ₀.le (phiExp_nonneg p.1)])
      exact max_le ((by linarith [abs_sub_one_le_phiExp p.1] : |p.1| ≤ _).trans (le_max_left _ _))
        ((by linarith [abs_sub_one_le_phiExp p.2] : |p.2| ≤ _).trans (le_max_right _ _))
  have hne : Γ.Nonempty := ⟨(posPhiInv (E / β₀), 0), by
    change volterraEnergy α₀ β₀ _ = h
    rw [volterraEnergy_eq_phiExp, phiExp_zero, phiExp_posPhiInv (div_nonneg (by linarith) hβ₀.le)]
    field_simp [hβ₀.ne']; linarith⟩
  have hcont : ContinuousOn (polarAngVel 1 (fun _ ↦ α₀) (fun _ ↦ β₀) expSubOne expSubOne 0) Γ :=
    fun p hp ↦ ((show ContinuousAt (fun q : ℝ × ℝ ↦
        1 * (β₀ * q.1 * expSubOne q.1 + α₀ * q.2 * expSubOne q.2)) p by
      simp only [expSubOne_apply]; fun_prop).div (by fun_prop)
      (sum_sq_pos_iff.mpr (ne_zero_of_volterraEnergy_gt hh hp)).ne').continuousWithinAt
  obtain ⟨p₀, hp₀, hmin⟩ := hK.exists_isMinOn hne hcont
  refine ⟨_, ?_, fun p hp ↦ hmin hp⟩
  have hp₀_ne := ne_zero_of_volterraEnergy_gt hh hp₀
  rw [polarAngVel_def, one_mul]; refine div_pos ?_ (sum_sq_pos_iff.mpr hp₀_ne)
  have h2 : ∀ s ≠ 0, 0 < s * expSubOne s := fun s hs ↦ by
    linarith [(admissibleNonlinearities_expSubOne.2.2.2.2.2.2.1 s hs).1]
  have h1 : ∀ s : ℝ, 0 ≤ s * expSubOne s := fun s ↦ (eq_or_ne s 0).elim (by simp +contextual)
    fun hs ↦ (h2 s hs).le
  by_cases hx : p₀.1 = 0
  · nlinarith [mul_pos hα₀ (h2 p₀.2 fun hy ↦ hp₀_ne (Prod.ext hx hy)), mul_nonneg hβ₀.le (h1 p₀.1)]
  · nlinarith [mul_pos hβ₀ (h2 p₀.1 hx), mul_nonneg hα₀.le (h1 p₀.2)]

private lemma polarAngle_exists_unique {α₀ β₀ h : ℝ} (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀)
    (hh : α₀ + β₀ < h) {z₀ : ℝ × ℝ} (hz₀ : volterraEnergy α₀ β₀ z₀ = h) (θ₀ : ℝ) :
    StrictMono (odePolarAngle 1 (fun _ ↦ α₀) (fun _ ↦ β₀) expSubOne expSubOne θ₀ z₀) ∧
      ∀ φ : ℝ, ∃! t : ℝ,
        odePolarAngle 1 (fun _ ↦ α₀) (fun _ ↦ β₀) expSubOne expSubOne θ₀ z₀ t = φ := by
  have hz₀_ne := ne_zero_of_volterraEnergy_gt hh hz₀
  obtain ⟨c, hc, hcb⟩ := exists_polarAngVel_lower_bound hα₀ hβ₀ hh
  set θ := odePolarAngle 1 (fun _ ↦ α₀) (fun _ ↦ β₀) expSubOne expSubOne θ₀ z₀
  have hθ0 : θ 0 = θ₀ := odePolarAngle_zero ..
  have hθd : ∀ t : ℝ, HasDerivAt θ (polarAngVel 1 (fun _ ↦ α₀) (fun _ ↦ β₀) expSubOne expSubOne 0
      (planarFlow 1 (fun _ ↦ α₀) (fun _ ↦ β₀) expSubOne expSubOne 0 t z₀)) t := fun t ↦
    hasDerivAt_odePolarAngle zero_le_one continuous_const continuous_const (fun _ ↦ hα₀.le)
      (fun _ ↦ hβ₀.le) admissibleNonlinearities_expSubOne hz₀_ne θ₀ t
  have hθ'_ge : ∀ t : ℝ, c ≤ deriv θ t := fun t ↦
    (hθd t).deriv ▸ hcb _ (by rw [volterraEnergy_planarFlow_eq zero_le_one hα₀.le hβ₀.le, hz₀])
  have hsm : StrictMono θ := strictMono_of_deriv_pos fun t ↦ hc.trans_le (hθ'_ge t)
  have hdiff : Monotone (fun s ↦ θ s - c * s) := monotone_of_deriv_nonneg
    (fun s ↦ (hθd s).differentiableAt.sub ((hasDerivAt_id' s).const_mul c).differentiableAt)
    fun s ↦ by
      rw [((hθd s).fun_sub (by simpa using (hasDerivAt_id' s).const_mul c)).deriv]
      linarith [hθ'_ge s, (hθd s).deriv]
  have htop : Tendsto θ atTop atTop := tendsto_atTop_mono' atTop
    (Filter.eventually_of_mem (Ici_mem_atTop 0) fun t ht ↦ by
      have := hdiff ht; dsimp at this ⊢; rw [hθ0] at this; linarith)
    ((tendsto_id.const_mul_atTop hc).atTop_add (tendsto_const_nhds (x := θ₀)))
  have hbot : Tendsto θ atBot atBot := tendsto_atBot_mono' atBot
    (Filter.eventually_of_mem (Iic_mem_atBot 0) fun t ht ↦ by
      have := hdiff ht; dsimp at this ⊢; rw [hθ0] at this; linarith)
    ((tendsto_id.const_mul_atBot hc).atBot_add (tendsto_const_nhds (x := θ₀)))
  refine ⟨hsm, fun φ ↦ ?_⟩
  obtain ⟨a, ha⟩ := (tendsto_atBot.mp hbot φ).exists_forall_of_atBot
  obtain ⟨b, hb⟩ := (tendsto_atTop.mp htop φ).exists_forall_of_atTop
  obtain ⟨t, _, hteq⟩ := intermediate_value_Icc ((min_le_right a 0).trans (le_max_right b 0))
    (Differentiable.continuous fun s ↦ (hθd s).differentiableAt).continuousOn
    ⟨ha (min a 0) (min_le_left a 0), hb (max b 0) (le_max_left b 0)⟩
  exact ⟨t, hteq, fun t' ht' ↦ hsm.injective (ht'.trans hteq.symm)⟩

private lemma volterra_quad_time {α₀ β₀ E t₀ T_q ε₁ ε₂ : ℝ} (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀)
    (hE : 0 < E) (hTq : 0 < T_q) (hε₁ : ε₁ = 1 ∨ ε₁ = -1) (hε₂ : ε₂ = 1 ∨ ε₂ = -1)
    {z₀ : ℝ × ℝ} {Q₁ Q₂ : ℝ → ℝ}
    (hQ₁ : if ε₁ = 1 then Q₁ = posQ else Q₁ = negQ) (hQ₂ : if ε₂ = 1 then Q₂ = posQ else Q₂ = negQ)
    (hX0 : 0 < ε₁ * (planarFlow 1 (fun _ ↦ α₀) (fun _ ↦ β₀) expSubOne expSubOne 0 t₀ z₀).1)
    (hY0 : (planarFlow 1 (fun _ ↦ α₀) (fun _ ↦ β₀) expSubOne expSubOne 0 t₀ z₀).2 = 0)
    (hXT : (planarFlow 1 (fun _ ↦ α₀) (fun _ ↦ β₀) expSubOne expSubOne 0
      (t₀ + ε₁ * ε₂ * T_q) z₀).1 = 0)
    (hYT : 0 < ε₂ * (planarFlow 1 (fun _ ↦ α₀) (fun _ ↦ β₀) expSubOne expSubOne 0
      (t₀ + ε₁ * ε₂ * T_q) z₀).2)
    (hXY : ∀ s ∈ Ioo 0 T_q,
      0 < ε₁ * (planarFlow 1 (fun _ ↦ α₀) (fun _ ↦ β₀) expSubOne expSubOne 0
        (t₀ + ε₁ * ε₂ * s) z₀).1 ∧
      0 < ε₂ * (planarFlow 1 (fun _ ↦ α₀) (fun _ ↦ β₀) expSubOne expSubOne 0
        (t₀ + ε₁ * ε₂ * s) z₀).2)
    (hEn : β₀ * phiExp (planarFlow 1 (fun _ ↦ α₀) (fun _ ↦ β₀) expSubOne expSubOne 0 t₀ z₀).1 = E) :
    T_q = (π / √(α₀ * β₀)) * ∫ r in (0 : ℝ)..1,
      Q₁ (E * sin (π * r / 2) ^ 2 / β₀) * Q₂ (E * cos (π * r / 2) ^ 2 / α₀) := by
  let z := fun t ↦ planarFlow 1 (fun _ ↦ α₀) (fun _ ↦ β₀) expSubOne expSubOne 0 t z₀
  have hε₁sq : ε₁ * ε₁ = 1 := by rcases hε₁ with rfl | rfl <;> norm_num
  have hε₂sq : ε₂ * ε₂ = 1 := by rcases hε₂ with rfl | rfl <;> norm_num
  have hΦd : ∀ ε : ℝ, (ε = 1 ∨ ε = -1) → ∀ s ≥ 0,
      HasDerivAt (fun u ↦ phiExp (ε * u)) (ε * expSubOne (ε * s)) s := fun ε _ s _ ↦
    ((hasDerivAt_phiExp (ε * s)).comp s
      (by simpa using (hasDerivAt_id' s).const_mul ε)).congr_deriv (by rw [expSubOne_apply]; ring)
  have hΦp : ∀ ε : ℝ, (ε = 1 ∨ ε = -1) → ∀ s > 0, 0 < ε * expSubOne (ε * s) := fun ε hε s hs ↦ by
    rw [expSubOne_apply]; rcases hε with rfl | rfl
    · simpa using sub_pos.mpr (one_lt_exp_iff.mpr hs)
    · have : exp (-s) < 1 := exp_lt_one_iff.mpr (neg_lt_zero.mpr hs)
      rw [neg_one_mul, neg_one_mul]; linarith
  have hQprop : ∀ (ε : ℝ) (Q : ℝ → ℝ), (ε = 1 ∨ ε = -1) → (if ε = 1 then Q = posQ else Q = negQ) →
      ContinuousOn Q (Ici 0) ∧ ∀ s > 0, Q (phiExp (ε * s)) =
        √(phiExp (ε * s)) / (ε * expSubOne (ε * s)) := fun ε Q hε hQ ↦ by
    rcases hε with rfl | rfl
    · rw [ite_eq_left rfl] at hQ; subst hQ; refine ⟨continuousOn_posQ, fun s hs ↦ ?_⟩
      rw [one_mul, one_mul, posQ_of_pos (phiExp_pos_of_pos hs), posPhiInv_phiExp hs.le,
        expSubOne_apply]
    · rw [ite_eq_right (by norm_num)] at hQ; subst hQ; refine ⟨continuousOn_negQ, fun s hs ↦ ?_⟩
      rw [neg_one_mul, ← phiExpNeg_eq_phiExp_neg, negQ_of_pos (phiExpNeg_pos_of_pos hs),
        negPhiInv_phiExpNeg hs.le, expSubOne_apply]; congr 1; ring
  have hcoords (s : ℝ) := hasDerivAt_planarFlow_fst_snd zero_le_one continuous_const
    continuous_const (fun _ ↦ hα₀.le) (fun _ ↦ hβ₀.le) admissibleNonlinearities_expSubOne 0 z₀ s
  have hdt : ∀ s : ℝ, HasDerivAt (fun u ↦ t₀ + ε₁ * ε₂ * u) (ε₁ * ε₂) s := fun s ↦ by
    simpa using ((hasDerivAt_id' s).const_mul (ε₁ * ε₂)).const_add t₀
  refine genQuadTime_eq_integral hα₀ hβ₀ hE hTq (by simp) (by simp) (hΦd ε₁ hε₁) (hΦd ε₂ hε₂)
    (hΦp ε₁ hε₁) (hΦp ε₂ hε₂) (hQprop ε₁ Q₁ hε₁ hQ₁).1 (hQprop ε₂ Q₂ hε₂ hQ₂).1
    (hQprop ε₁ Q₁ hε₁ hQ₁).2 (hQprop ε₂ Q₂ hε₂ hQ₂).2
    (X := fun s ↦ ε₁ * (z (t₀ + ε₁ * ε₂ * s)).1) (Y := fun s ↦ ε₂ * (z (t₀ + ε₁ * ε₂ * s)).2)
    (continuous_const.mul ((Differentiable.continuous fun s ↦ (hcoords s).1.differentiableAt).comp
      (by fun_prop))).continuousOn
    (continuous_const.mul ((Differentiable.continuous fun s ↦ (hcoords s).2.differentiableAt).comp
      (by fun_prop))).continuousOn
    (fun s _ ↦ by
      have h1 : ε₂ * (ε₂ * (z (t₀ + ε₁ * ε₂ * s)).2) = (z (t₀ + ε₁ * ε₂ * s)).2 := by
        rw [← mul_assoc, hε₂sq, one_mul]
      simpa [Function.comp_def, z] using
        (((hcoords (t₀ + ε₁ * ε₂ * s)).1.comp s (hdt s)).const_mul ε₁).congr_deriv (by
          change ε₁ * (-1 * α₀ * expSubOne (z (t₀ + ε₁ * ε₂ * s)).2 * (ε₁ * ε₂)) =
            -(α₀ * (ε₂ * expSubOne (ε₂ * (ε₂ * (z (t₀ + ε₁ * ε₂ * s)).2))))
          rw [h1]; linear_combination -α₀ * ε₂ * expSubOne (z (t₀ + ε₁ * ε₂ * s)).2 * hε₁sq))
    (fun s _ ↦ by
      have h1 : ε₁ * (ε₁ * (z (t₀ + ε₁ * ε₂ * s)).1) = (z (t₀ + ε₁ * ε₂ * s)).1 := by
        rw [← mul_assoc, hε₁sq, one_mul]
      simpa [Function.comp_def, z] using
        (((hcoords (t₀ + ε₁ * ε₂ * s)).2.comp s (hdt s)).const_mul ε₂).congr_deriv (by
          change ε₂ * (1 * β₀ * expSubOne (z (t₀ + ε₁ * ε₂ * s)).1 * (ε₁ * ε₂)) =
            β₀ * (ε₁ * expSubOne (ε₁ * (ε₁ * (z (t₀ + ε₁ * ε₂ * s)).1)))
          rw [h1]; linear_combination β₀ * ε₁ * expSubOne (z (t₀ + ε₁ * ε₂ * s)).1 * hε₂sq))
    (by simpa [z] using hX0) (by simp [z, hY0]) (by simp [z, hXT]) (by simpa [z] using hYT) hXY
    (by simpa [z, show ε₁ * (ε₁ * (z t₀).1) = (z t₀).1 by rw [← mul_assoc, hε₁sq, one_mul]]
      using hEn)

/-- Canonical autonomous periodic orbit on `volterraEnergy α₀ β₀ = h`: starting at
`z₀ = (posPhiInv ((h - α₀ - β₀)/β₀), 0)`, the trajectory crosses the axes at unique times
`0 < t₁ < t₂ < t₃ < t₄`, closes cleanly at `t₄`, and satisfies `t₄ = volterraPeriod α₀ β₀ h`. -/
theorem autonomous_orbit_periodic {α₀ β₀ h : ℝ} (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀)
    (hh : α₀ + β₀ < h) :
    let z₀ : ℝ × ℝ := (posPhiInv ((h - α₀ - β₀) / β₀), 0)
    let z := fun t ↦ planarFlow 1 (fun _ ↦ α₀) (fun _ ↦ β₀) expSubOne expSubOne 0 t z₀
    let θ := odePolarAngle 1 (fun _ ↦ α₀) (fun _ ↦ β₀) expSubOne expSubOne 0 z₀
    ∃ t₁ t₂ t₃ t₄ : ℝ, 0 < t₁ ∧ t₁ < t₂ ∧ t₂ < t₃ ∧ t₃ < t₄ ∧
      θ t₁ = π / 2 ∧ θ t₂ = π ∧ θ t₃ = 3 * π / 2 ∧ θ t₄ = 2 * π ∧
      z t₄ = z₀ ∧ t₄ = volterraPeriod α₀ β₀ h := by
  set E := h - α₀ - β₀; have hE : 0 < E := by linarith
  set z₀ : ℝ × ℝ := (posPhiInv (E / β₀), 0)
  have hz₀_x : 0 < z₀.1 := posPhiInv_pos (div_pos hE hβ₀)
  have hz₀_ne : z₀ ≠ (0, 0) := fun h0 ↦ hz₀_x.ne' (congrArg Prod.fst h0)
  have hz₀_en : volterraEnergy α₀ β₀ z₀ = h := by
    rw [volterraEnergy_eq_phiExp]; dsimp [z₀]
    rw [phiExp_zero, phiExp_posPhiInv (div_pos hE hβ₀).le]; field_simp [hβ₀.ne']; linarith
  set z := fun t ↦ planarFlow 1 (fun _ ↦ α₀) (fun _ ↦ β₀) expSubOne expSubOne 0 t z₀
  set θ := odePolarAngle 1 (fun _ ↦ α₀) (fun _ ↦ β₀) expSubOne expSubOne 0 z₀
  obtain ⟨hsm, hsurj⟩ := polarAngle_exists_unique hα₀ hβ₀ hh hz₀_en 0; change StrictMono θ at hsm
  obtain ⟨t₁, ht₁, _⟩ := hsurj (π / 2); change θ t₁ = π / 2 at ht₁
  obtain ⟨t₂, ht₂, _⟩ := hsurj π; change θ t₂ = π at ht₂
  obtain ⟨t₃, ht₃, _⟩ := hsurj (3 * π / 2); change θ t₃ = 3 * π / 2 at ht₃
  obtain ⟨t₄, ht₄, _⟩ := hsurj (2 * π); change θ t₄ = 2 * π at ht₄
  have hθ0 : θ 0 = 0 := odePolarAngle_zero ..
  have h01 : 0 < t₁ := hsm.lt_iff_lt.mp (by rw [hθ0, ht₁]; positivity)
  have h12 : t₁ < t₂ := hsm.lt_iff_lt.mp (by rw [ht₁, ht₂]; linarith [pi_pos])
  have h23 : t₂ < t₃ := hsm.lt_iff_lt.mp (by rw [ht₂, ht₃]; linarith [pi_pos])
  have h34 : t₃ < t₄ := hsm.lt_iff_lt.mp (by rw [ht₃, ht₄]; linarith [pi_pos])
  have hpol : ∀ t, z t = (euclidRad (z t) * cos (θ t), euclidRad (z t) * sin (θ t)) :=
    planarFlow_eq_euclidRad_polar zero_le_one continuous_const continuous_const
      (fun _ ↦ hα₀.le) (fun _ ↦ hβ₀.le) admissibleNonlinearities_expSubOne hz₀_ne (by
        rw [cos_zero, sin_zero, mul_one, mul_zero, euclidRad_def]
        exact Prod.ext (by dsimp [z₀]; rw [zero_pow two_ne_zero, add_zero, sqrt_sq hz₀_x.le]) rfl)
  have hρ_pos : ∀ t, 0 < euclidRad (z t) := fun t ↦ euclidRad_pos_iff.mpr
    ((planarFlow_eq_zero_iff zero_le_one continuous_const continuous_const
      (fun _ ↦ hα₀.le) (fun _ ↦ hβ₀.le) admissibleNonlinearities_expSubOne 0 t z₀).not.mpr hz₀_ne)
  have hz_en : ∀ t, α₀ * phiExp (z t).2 + β₀ * phiExp (z t).1 = E := fun t ↦ by
    have h1 := volterraEnergy_planarFlow_eq zero_le_one hα₀.le hβ₀.le z₀ t
    rw [volterraEnergy_eq_phiExp, hz₀_en] at h1; linarith
  have hx0_eq : (z 0).1 = z₀.1 := congrArg Prod.fst (planarFlow_init ..)
  have hy0_eq : (z 0).2 = 0 := congrArg Prod.snd (planarFlow_init ..)
  have hx1_eq : (z t₁).1 = 0 := by rw [hpol t₁, ht₁, cos_pi_div_two, mul_zero]
  have hy1_pos : 0 < (z t₁).2 := by rw [hpol t₁, ht₁, sin_pi_div_two, mul_one]; exact hρ_pos t₁
  have hx2_neg : (z t₂).1 < 0 := by rw [hpol t₂, ht₂, cos_pi, mul_neg_one]; linarith [hρ_pos t₂]
  have hy2_eq : (z t₂).2 = 0 := by rw [hpol t₂, ht₂, sin_pi, mul_zero]
  have hx3_eq : (z t₃).1 = 0 := by
    rw [hpol t₃, ht₃, show (3 * π / 2 : ℝ) = π + π / 2 by ring, cos_add_pi_div_two, sin_pi,
      neg_zero, mul_zero]
  have hy3_neg : (z t₃).2 < 0 := by
    rw [hpol t₃, ht₃, show (3 * π / 2 : ℝ) = π + π / 2 by ring, sin_add_pi_div_two, cos_pi,
      mul_neg_one]; linarith [hρ_pos t₃]
  have hx4_pos : 0 < (z t₄).1 := by rw [hpol t₄, ht₄, cos_two_pi, mul_one]; exact hρ_pos t₄
  have hy4_eq : (z t₄).2 = 0 := by rw [hpol t₄, ht₄, sin_two_pi, mul_zero]
  have hz4_eq : z t₄ = z₀ := by
    have h4 := hz_en t₄; rw [hy4_eq, phiExp_zero, mul_zero, zero_add] at h4
    have h0 := hz_en 0; rw [hy0_eq, phiExp_zero, mul_zero, zero_add, hx0_eq] at h0
    exact Prod.ext (strictMonoOn_phiExp.injOn hx4_pos.le hz₀_x.le
      (mul_left_cancel₀ hβ₀.ne' (h4.trans h0.symm))) hy4_eq
  let I := fun Q₁ Q₂ : ℝ → ℝ ↦ ∫ r in (0 : ℝ)..1,
    Q₁ (E * sin (π * r / 2) ^ 2 / β₀) * Q₂ (E * cos (π * r / 2) ^ 2 / α₀)
  have hQ1 : t₁ = (π / √(α₀ * β₀)) * I posQ posQ :=
    volterra_quad_time hα₀ hβ₀ hE h01 (Or.inl rfl) (Or.inl rfl) (by simp) (by simp)
      (by simp [hz₀_x]) hy0_eq (by simpa [z] using hx1_eq) (by simpa [z] using hy1_pos)
      (fun s hs ↦ by
        have hθs : θ s ∈ Ioo 0 (π / 2) := ⟨hθ0 ▸ hsm hs.1, ht₁ ▸ hsm hs.2⟩
        simp only [zero_add, one_mul]; rw [show planarFlow 1 (fun _ ↦ α₀) (fun _ ↦ β₀)
          expSubOne expSubOne 0 s z₀ = z s from rfl, hpol s]
        exact ⟨mul_pos (hρ_pos s) (cos_pos_of_mem_Ioo ⟨by linarith [hθs.1, pi_pos], hθs.2⟩),
          mul_pos (hρ_pos s) (sin_pos_of_pos_of_lt_pi hθs.1 (by linarith [hθs.2, pi_pos]))⟩)
      (by have := hz_en 0; rwa [hy0_eq, phiExp_zero, mul_zero, zero_add] at this)
  have hQ2 : t₂ - t₁ = (π / √(α₀ * β₀)) * I negQ posQ :=
    volterra_quad_time hα₀ hβ₀ hE (sub_pos.mpr h12) (Or.inr rfl) (Or.inl rfl)
      (by norm_num) (by simp) (by simp; linarith) hy2_eq
      (by rw [show t₂ + -1 * 1 * (t₂ - t₁) = t₁ by ring]; exact hx1_eq)
      (by rw [show t₂ + -1 * 1 * (t₂ - t₁) = t₁ by ring]; simpa [z] using hy1_pos)
      (fun s hs ↦ by
        rw [show t₂ + -1 * 1 * s = t₂ - s by ring]
        have hθs : θ (t₂ - s) ∈ Ioo (π / 2) π :=
          ⟨ht₁ ▸ hsm (by linarith [hs.2]), ht₂ ▸ hsm (by linarith [hs.1])⟩
        change 0 < -1 * (z (t₂ - s)).1 ∧ 0 < 1 * (z (t₂ - s)).2; rw [hpol (t₂ - s)]
        have hcos : cos (θ (t₂ - s)) < 0 := by
          rw [← neg_neg (cos _), ← sin_sub_pi_div_two]
          linarith [sin_pos_of_pos_of_lt_pi (x := θ (t₂ - s) - π / 2)
            (by linarith [hθs.1]) (by linarith [hθs.2, pi_pos])]
        exact ⟨by nlinarith [hρ_pos (t₂ - s)], by
          rw [one_mul]; exact mul_pos (hρ_pos _) (sin_pos_of_pos_of_lt_pi
            (by linarith [hθs.1, pi_pos]) hθs.2)⟩)
      (by have := hz_en t₂; rwa [hy2_eq, phiExp_zero, mul_zero, zero_add] at this)
  have hQ3 : t₃ - t₂ = (π / √(α₀ * β₀)) * I negQ negQ :=
    volterra_quad_time hα₀ hβ₀ hE (sub_pos.mpr h23) (Or.inr rfl) (Or.inr rfl)
      (by norm_num) (by norm_num) (by simp; linarith) hy2_eq
      (by rw [show t₂ + -1 * -1 * (t₃ - t₂) = t₃ by ring]; exact hx3_eq)
      (by rw [show t₂ + -1 * -1 * (t₃ - t₂) = t₃ by ring]; change 0 < -1 * (z t₃).2; linarith)
      (fun s hs ↦ by
        rw [show t₂ + -1 * -1 * s = t₂ + s by ring]
        have hθs : θ (t₂ + s) ∈ Ioo π (3 * π / 2) :=
          ⟨ht₂ ▸ hsm (by linarith [hs.1]), ht₃ ▸ hsm (by linarith [hs.2])⟩
        change 0 < -1 * (z (t₂ + s)).1 ∧ 0 < -1 * (z (t₂ + s)).2; rw [hpol (t₂ + s)]
        have hcos : cos (θ (t₂ + s)) < 0 := by
          rw [← neg_neg (cos _), ← cos_sub_pi]
          linarith [cos_pos_of_mem_Ioo (x := θ (t₂ + s) - π)
            ⟨by linarith [hθs.1, pi_pos], by linarith [hθs.2]⟩]
        have hsin : sin (θ (t₂ + s)) < 0 := by
          rw [← neg_neg (sin _), ← sin_sub_pi]
          linarith [sin_pos_of_pos_of_lt_pi (x := θ (t₂ + s) - π)
            (by linarith [hθs.1]) (by linarith [hθs.2, pi_pos])]
        exact ⟨by nlinarith [hρ_pos (t₂ + s)], by nlinarith [hρ_pos (t₂ + s)]⟩)
      (by have := hz_en t₂; rwa [hy2_eq, phiExp_zero, mul_zero, zero_add] at this)
  have hQ4 : t₄ - t₃ = (π / √(α₀ * β₀)) * I posQ negQ :=
    volterra_quad_time hα₀ hβ₀ hE (sub_pos.mpr h34) (Or.inl rfl) (Or.inr rfl)
      (by simp) (by norm_num) (by simpa [z] using hx4_pos) hy4_eq
      (by rw [show t₄ + 1 * -1 * (t₄ - t₃) = t₃ by ring]; exact hx3_eq)
      (by rw [show t₄ + 1 * -1 * (t₄ - t₃) = t₃ by ring]; change 0 < -1 * (z t₃).2; linarith)
      (fun s hs ↦ by
        rw [show t₄ + 1 * -1 * s = t₄ - s by ring]
        have hθs : θ (t₄ - s) ∈ Ioo (3 * π / 2) (2 * π) :=
          ⟨ht₃ ▸ hsm (by linarith [hs.2]), ht₄ ▸ hsm (by linarith [hs.1])⟩
        change 0 < 1 * (z (t₄ - s)).1 ∧ 0 < -1 * (z (t₄ - s)).2; rw [hpol (t₄ - s)]
        have hcos : 0 < cos (θ (t₄ - s)) := (cos_two_pi_sub _).symm ▸
          cos_pos_of_mem_Ioo ⟨by linarith [hθs.2, pi_pos], by linarith [hθs.1]⟩
        have hsin : sin (θ (t₄ - s)) < 0 := by
          rw [← neg_neg (sin _), ← sin_two_pi_sub]
          linarith [sin_pos_of_pos_of_lt_pi (x := 2 * π - θ (t₄ - s))
            (by linarith [hθs.2]) (by linarith [hθs.1, pi_pos])]
        exact ⟨by rw [one_mul]; exact mul_pos (hρ_pos _) hcos, by nlinarith [hρ_pos (t₄ - s)]⟩)
      (by have := hz_en t₄; rwa [hy4_eq, phiExp_zero, mul_zero, zero_add] at this)
  refine ⟨t₁, t₂, t₃, t₄, h01, h12, h23, h34, ht₁, ht₂, ht₃, ht₄, hz4_eq, ?_⟩
  have hc1 := cont_quadProd continuousOn_posQ continuousOn_posQ hα₀ hβ₀ hE.le
  have hc2 := cont_quadProd continuousOn_negQ continuousOn_posQ hα₀ hβ₀ hE.le
  have hc3 := cont_quadProd continuousOn_negQ continuousOn_negQ hα₀ hβ₀ hE.le
  have hc4 := cont_quadProd continuousOn_posQ continuousOn_negQ hα₀ hβ₀ hE.le
  rw [show t₄ = (π / √(α₀ * β₀)) * ((I posQ posQ + I negQ posQ) + (I negQ negQ + I posQ negQ)) by
    linarith, volterraPeriod_def]; congr 1; dsimp only [I]
  rw [(integral_add (μ := MeasureTheory.volume) (hc1.intervalIntegrable 0 1)
      (hc2.intervalIntegrable 0 1)).symm, (integral_add (μ := MeasureTheory.volume)
      (hc3.intervalIntegrable 0 1) (hc4.intervalIntegrable 0 1)).symm]
  refine (integral_add (μ := MeasureTheory.volume) ((hc1.add hc2).intervalIntegrable 0 1)
    ((hc3.add hc4).intervalIntegrable 0 1)).symm.trans (integral_congr fun _ _ ↦ ?_)
  simp only [Pi.add_apply, waldvogelSum_apply]; ring

theorem volterraPeriod_pos {α₀ β₀ h : ℝ} (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) (hh : α₀ + β₀ < h) :
    0 < volterraPeriod α₀ β₀ h := by
  obtain ⟨_, _, _, _, h01, h12, h23, h34, _, _, _, _, _, hper⟩ :=
    autonomous_orbit_periodic hα₀ hβ₀ hh; linarith

private lemma exists_polar_angle {p : ℝ × ℝ} (hp : p ≠ (0, 0)) :
    ∃ φ : ℝ, p = (euclidRad p * cos φ, euclidRad p * sin φ) := by
  have hρ : 0 < euclidRad p := euclidRad_pos_iff.mpr hp
  have hr2 : euclidRad p ^ 2 = p.1 ^ 2 + p.2 ^ 2 := sq_sqrt (by positivity)
  have habs : |p.1 / euclidRad p| ≤ 1 := by
    rw [abs_div, abs_of_pos hρ, div_le_one hρ]; exact (le_max_left _ _).trans (norm_le_euclidRad p)
  have hsq : euclidRad p ^ 2 * (1 - (p.1 / euclidRad p) ^ 2) = p.2 ^ 2 := by
    field_simp [hρ.ne']; nlinarith
  have hsin : euclidRad p * sin (arccos (p.1 / euclidRad p)) = |p.2| := by
    rw [sin_arccos, ← sqrt_sq hρ.le, ← sqrt_mul (sq_nonneg _), sqrt_sq hρ.le, hsq, sqrt_sq_eq_abs]
  have hcos : euclidRad p * cos (arccos (p.1 / euclidRad p)) = p.1 := by
    rw [cos_arccos (abs_le.mp habs).1 (abs_le.mp habs).2, mul_div_cancel₀ _ hρ.ne']
  rcases le_total 0 p.2 with hy | hy
  · exact ⟨arccos (p.1 / euclidRad p), Prod.ext hcos.symm (by rw [hsin, abs_of_nonneg hy])⟩
  · exact ⟨-arccos (p.1 / euclidRad p), Prod.ext (by rw [cos_neg, hcos])
      (by rw [sin_neg, mul_neg, hsin, abs_of_nonpos hy, neg_neg])⟩

private lemma exists_time_on_canonical_orbit {α₀ β₀ h : ℝ} (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀)
    (hh : α₀ + β₀ < h) {z₀ : ℝ × ℝ} (hz₀ : volterraEnergy α₀ β₀ z₀ = h) :
    ∃ s₀ : ℝ, z₀ = planarFlow 1 (fun _ ↦ α₀) (fun _ ↦ β₀) expSubOne expSubOne 0 s₀
      (posPhiInv ((h - α₀ - β₀) / β₀), 0) := by
  have hz₀_ne := ne_zero_of_volterraEnergy_gt hh hz₀
  obtain ⟨φ₀, hinit⟩ := exists_polar_angle hz₀_ne
  obtain ⟨t₀, ht₀, _⟩ := (polarAngle_exists_unique hα₀ hβ₀ hh hz₀ φ₀).2 0
  set p := planarFlow 1 (fun _ ↦ α₀) (fun _ ↦ β₀) expSubOne expSubOne 0 t₀ z₀
  have hpol := planarFlow_eq_euclidRad_polar zero_le_one continuous_const continuous_const
    (fun _ ↦ hα₀.le) (fun _ ↦ hβ₀.le) admissibleNonlinearities_expSubOne hz₀_ne hinit t₀
  have hp_ne : p ≠ (0, 0) := (planarFlow_eq_zero_iff zero_le_one continuous_const continuous_const
    (fun _ ↦ hα₀.le) (fun _ ↦ hβ₀.le) admissibleNonlinearities_expSubOne 0 t₀ z₀).not.mpr hz₀_ne
  have hpx : 0 < p.1 := by
    rw [show p = _ from hpol, ht₀, cos_zero, mul_one]; exact euclidRad_pos_iff.mpr hp_ne
  have hpy : p.2 = 0 := by rw [show p = _ from hpol, ht₀, sin_zero, mul_zero]
  have hpen : volterraEnergy α₀ β₀ p = h := by
    rw [volterraEnergy_planarFlow_eq zero_le_one hα₀.le hβ₀.le, hz₀]
  have hp_eq : p = (posPhiInv ((h - α₀ - β₀) / β₀), 0) := by
    rw [volterraEnergy_eq_phiExp, hpy, phiExp_zero, mul_zero, add_zero] at hpen
    have hphi : phiExp p.1 = (h - α₀ - β₀) / β₀ := (eq_div_iff hβ₀.ne').mpr (by linarith)
    exact Prod.ext (by rw [← hphi, posPhiInv_phiExp hpx.le]) hpy
  exact ⟨-t₀, by rw [← hp_eq, ← planarFlow_aut_add zero_le_one hα₀.le hβ₀.le, add_neg_cancel,
    planarFlow_init]⟩

/-- Every autonomous trajectory on `volterraEnergy α₀ β₀ = h` (`h > α₀ + β₀`) is periodic with
period `volterraPeriod α₀ β₀ h / lam`. -/
theorem planarFlow_periodic_volterraEnergy {lam α₀ β₀ h : ℝ} (hlam : 0 < lam) (hα₀ : 0 < α₀)
    (hβ₀ : 0 < β₀) (hh : α₀ + β₀ < h) {z₀ : ℝ × ℝ} (hz₀ : volterraEnergy α₀ β₀ z₀ = h) :
    planarFlow lam (fun _ ↦ α₀) (fun _ ↦ β₀) expSubOne expSubOne 0
      (volterraPeriod α₀ β₀ h / lam) z₀ = z₀ := by
  rw [planarFlow_aut_scale hα₀.le hβ₀.le, mul_div_cancel₀ _ hlam.ne']
  obtain ⟨_, _, _, t₄, _, _, _, _, _, _, _, _, hz4, hper⟩ := autonomous_orbit_periodic hα₀ hβ₀ hh
  obtain ⟨s₀, hs₀⟩ := exists_time_on_canonical_orbit hα₀ hβ₀ hh hz₀
  dsimp only at hz4; rw [← hper, hs₀, ← planarFlow_aut_add zero_le_one hα₀.le hβ₀.le, add_comm,
    planarFlow_aut_add zero_le_one hα₀.le hβ₀.le, hz4]

/-- Over each integer multiple `k` of `volterraPeriod α₀ β₀ h / lam`, the continuous polar angle
`odePolarAngle` increases by exactly `2 * k * π`. -/
theorem odePolarAngle_mul_volterraPeriod {lam α₀ β₀ h : ℝ} (hlam : 0 < lam) (hα₀ : 0 < α₀)
    (hβ₀ : 0 < β₀) (hh : α₀ + β₀ < h) {z₀ : ℝ × ℝ} (hz₀ : volterraEnergy α₀ β₀ z₀ = h)
    (θ₀ : ℝ) (k : ℤ) :
    odePolarAngle lam (fun _ ↦ α₀) (fun _ ↦ β₀) expSubOne expSubOne θ₀ z₀
      ((k : ℝ) * (volterraPeriod α₀ β₀ h / lam)) = θ₀ + 2 * (k : ℝ) * π := by
  have hz₀_ne := ne_zero_of_volterraEnergy_gt hh hz₀
  rw [odePolarAngle_aut_scale hlam.le hα₀.le hβ₀.le hz₀_ne,
    show lam * ((k : ℝ) * (volterraPeriod α₀ β₀ h / lam)) =
      (k : ℝ) * volterraPeriod α₀ β₀ h by field_simp [hlam.ne']]
  set τ := volterraPeriod α₀ β₀ h
  set F := fun t ↦ odePolarAngle 1 (fun _ ↦ α₀) (fun _ ↦ β₀) expSubOne expSubOne θ₀ z₀ t
  have hstep : ∀ t : ℝ, F (t + τ) - F t = 2 * π := by
    have hper1 : ∀ s : ℝ, planarFlow 1 (fun _ ↦ α₀) (fun _ ↦ β₀) expSubOne expSubOne 0 (τ + s) z₀ =
        planarFlow 1 (fun _ ↦ α₀) (fun _ ↦ β₀) expSubOne expSubOne 0 (0 + s) z₀ := fun s ↦ by
      rw [zero_add, add_comm, planarFlow_aut_add zero_le_one hα₀.le hβ₀.le]
      simpa [τ] using planarFlow_periodic_volterraEnergy zero_lt_one hα₀ hβ₀ hh
        (z₀ := planarFlow 1 (fun _ ↦ α₀) (fun _ ↦ β₀) expSubOne expSubOne 0 s z₀)
        (by rw [volterraEnergy_planarFlow_eq zero_le_one hα₀.le hβ₀.le, hz₀])
    obtain ⟨_, _, _, t₄, _, _, _, _, _, _, _, ht₄, _, ht₄_eq⟩ :=
      autonomous_orbit_periodic hα₀ hβ₀ hh
    obtain ⟨s₀, hs₀⟩ := exists_time_on_canonical_orbit hα₀ hβ₀ hh hz₀
    set p₀ : ℝ × ℝ := (posPhiInv ((h - α₀ - β₀) / β₀), 0)
    have hp₀_ne : p₀ ≠ (0, 0) := fun h0 ↦
      (posPhiInv_pos (div_pos (by linarith) hβ₀)).ne' (congrArg Prod.fst h0)
    have hGeq := odePolarAngle_shift_sub_const hα₀.le hβ₀.le hz₀_ne hp₀_ne θ₀ 0 (-s₀) 0 (fun u ↦ by
      rw [zero_add, hs₀, ← planarFlow_aut_add zero_le_one hα₀.le hβ₀.le, add_neg_cancel_left]) τ 0
    rw [zero_add, add_zero, zero_add, odePolarAngle_zero, sub_zero, show τ = t₄ from ht₄_eq.symm]
      at hGeq
    intro t
    have hconst := odePolarAngle_shift_sub_const hα₀.le hβ₀.le hz₀_ne hz₀_ne θ₀ θ₀ τ 0 hper1 t (-s₀)
    simp only [zero_add, add_comm τ] at hconst
    change F (t + τ) - F t = F (-s₀ + τ) - F (-s₀) at hconst
    rw [hconst, show τ = t₄ from ht₄_eq.symm]; linarith
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have hs := hstep ((n : ℝ) * τ)
    dsimp only [F] at hs ih ⊢
    simp only [Int.cast_add, Int.cast_natCast, Int.cast_one] at ih ⊢
    rw [show ((n : ℝ) + 1) * τ = (n : ℝ) * τ + τ by ring]
    linarith
  | pred n ih =>
    have hs := hstep ((-((n : ℝ)) - 1) * τ)
    dsimp only [F] at hs ih ⊢
    simp only [Int.cast_sub, Int.cast_neg, Int.cast_natCast, Int.cast_one] at ih ⊢
    rw [show (-((n : ℝ)) - 1) * τ + τ = -((n : ℝ)) * τ by ring] at hs
    linarith

/-- Minimal positive period of every autonomous trajectory on `volterraEnergy α₀ β₀ = h`:
no time `t ∈ (0, volterraPeriod α₀ β₀ h / lam)` returns to `z₀`. -/
theorem planarFlow_minimalPeriod_volterraEnergy {lam α₀ β₀ h : ℝ} (hlam : 0 < lam)
    (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀) (hh : α₀ + β₀ < h) {z₀ : ℝ × ℝ}
    (hz₀ : volterraEnergy α₀ β₀ z₀ = h) {t : ℝ} (ht0 : 0 < t)
    (ht1 : t < volterraPeriod α₀ β₀ h / lam) :
    planarFlow lam (fun _ ↦ α₀) (fun _ ↦ β₀) expSubOne expSubOne 0 t z₀ ≠ z₀ := by
  have hz₀_ne := ne_zero_of_volterraEnergy_gt hh hz₀
  obtain ⟨φ₀, hinit⟩ := exists_polar_angle hz₀_ne
  obtain ⟨hsm, _⟩ := polarAngle_exists_unique hα₀ hβ₀ hh hz₀ φ₀
  intro heq; rw [planarFlow_aut_scale hα₀.le hβ₀.le] at heq
  have hpol := planarFlow_eq_euclidRad_polar zero_le_one continuous_const continuous_const
    (fun _ ↦ hα₀.le) (fun _ ↦ hβ₀.le) admissibleNonlinearities_expSubOne hz₀_ne hinit (lam * t)
  rw [heq] at hpol
  set φ₁ := odePolarAngle 1 (fun _ ↦ α₀) (fun _ ↦ β₀) expSubOne expSubOne φ₀ z₀ (lam * t)
  have hρ : 0 < euclidRad z₀ := euclidRad_pos_iff.mpr hz₀_ne
  have hcos : cos φ₁ = cos φ₀ := mul_left_cancel₀ hρ.ne'
    ((congrArg Prod.fst hpol).symm.trans (congrArg Prod.fst hinit))
  have hsin : sin φ₁ = sin φ₀ := mul_left_cancel₀ hρ.ne'
    ((congrArg Prod.snd hpol).symm.trans (congrArg Prod.snd hinit))
  have hφ_gt : φ₀ < φ₁ := by have := hsm (mul_pos hlam ht0); rwa [odePolarAngle_zero] at this
  have hφ_lt : φ₁ < φ₀ + 2 * π := by
    have h2 := odePolarAngle_mul_volterraPeriod zero_lt_one hα₀ hβ₀ hh hz₀ φ₀ 1
    simpa using (hsm ((lt_div_iff₀' hlam).mp ht1)).trans_eq (by simpa using h2)
  have hcos_sub : cos (φ₁ - φ₀) = 1 := by
    rw [cos_sub, hcos, hsin, ← sq, ← sq, cos_sq_add_sin_sq]
  have hsin_half : sin ((φ₁ - φ₀) / 2) = 0 := by
    have h1 := cos_two_mul ((φ₁ - φ₀) / 2)
    rw [show 2 * ((φ₁ - φ₀) / 2) = φ₁ - φ₀ by ring, hcos_sub, cos_sq'] at h1; nlinarith
  exact (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne' hsin_half

end Papers.arxiv_2212_11280
