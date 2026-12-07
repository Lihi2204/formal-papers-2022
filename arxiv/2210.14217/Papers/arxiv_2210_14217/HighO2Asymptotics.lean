module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacobo Ayensa-Jiménez, Mohamed H. Doweidar,
   Manuel Doblaré, Eamonn A. Gaffney, "Cell dynamics in microfluidic devices under heterogeneous
   chemotaxis and growth conditions: a mathematical study", arXiv:2210.14217,
   https://arxiv.org/abs/2210.14217v2. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Papers.arxiv_2210_14217.Characteristics
public import Papers.arxiv_2210_14217.Model
public import Papers.arxiv_2210_14217.MicrofluidicHighO2

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# High-O₂ Small-`λ` Asymptotics and Wavefront Sensitivity (Section 3.1.2 & Section 4)

Formalization in Lean with standard Lean axioms of the small-`λ` asymptotic expansions (`h₁`, `h₂`,
and exact `c₀`) in Section 3.1.2 (L884–893) and the high-O₂ wavefront speed sensitivity in
Section 4 (L1019–1021) of Ayensa-Jiménez, Doweidar, Doblaré, and Gaffney (`arXiv:2210.14217`):
- `abs_highO2PaperH1_const_sub_le`, `highO2PaperH1_const_isBigO` (`h₁(t, λ)` for `ψ₂ = 1`, L884)
- `highO2PaperH1_id_isBigO` (`h₁(t, λ)` for `ψ₂ = t`, L886)
- `highO2PaperH2_const_isBigO` (`h₂(t, λ)` for `ψ₂ = 1`, L889)
- `highO2PaperH2_id_isBigO` (`h₂(t, λ)` for `ψ₂ = t`, L891)
- `highO2ExactC0_const_isBigO` (repaired `c₀(t, λ)` for `ψ₂ = 1`)
- `hasDerivAt_highO2Front_const`, `hasDerivAt_highO2Front_const_speed_lam`,
  `highO2Front_const_speed_lam_sign_flip`, and `highO2FrontPaper_speed_lam_neg` (Section 4).
-/

public section

open Filter MeasureTheory Set
open scoped Topology intervalIntegral

namespace Papers.arxiv_2210_14217

private lemma projIcc_val_eq {a b x : ℝ} (hab : a ≤ b) (hx : x ∈ Icc a b) :
    (projIcc a b hab x : ℝ) = x :=
  congrArg Subtype.val (projIcc_of_mem hab hx)

private lemma continuousOn_primitive_uIcc {f : ℝ → ℝ} {t : ℝ}
    (hf : ContinuousOn f (uIcc (0 : ℝ) t)) :
    ContinuousOn (fun η ↦ ∫ ξ in (0 : ℝ)..η, f ξ) (uIcc (0 : ℝ) t) := by
  let f' : ℝ → ℝ := fun ξ ↦ f (projIcc (min 0 t) (max 0 t) min_le_max ξ)
  have hf' : Continuous f' :=
    hf.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun _ ↦ Subtype.mem _
  have hc : ContinuousOn (fun η ↦ ∫ ξ in (0 : ℝ)..η, f' ξ) (uIcc (0 : ℝ) t) :=
    (intervalIntegral.continuous_primitive (fun u v ↦ hf'.intervalIntegrable u v) 0).continuousOn
  refine hc.congr fun η hη ↦ intervalIntegral.integral_congr fun ξ hξ ↦ ?_
  dsimp only [f']
  rw [projIcc_val_eq min_le_max
    ((convex_uIcc (0 : ℝ) t).ordConnected.uIcc_subset left_mem_uIcc hη hξ)]

private lemma continuousOn_highO2Front {lam : ℝ} {ψ₂ : ℝ → ℝ} {t : ℝ}
    (hψ₂ : ContinuousOn ψ₂ (uIcc (0 : ℝ) t)) :
    ContinuousOn (highO2Front 1 lam ψ₂) (uIcc (0 : ℝ) t) := by
  have hi : ContinuousOn (fun η ↦ ∫ ξ in (0 : ℝ)..η, ψ₂ ξ * Real.exp (-1 * lam * ξ))
      (uIcc (0 : ℝ) t) :=
    continuousOn_primitive_uIcc (hψ₂.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id)).continuousOn)
  have hexp : ContinuousOn (fun η ↦ Real.exp (1 * lam * η)) (uIcc (0 : ℝ) t) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hfn : ContinuousOn (fun η ↦ (1 / 2 : ℝ) * (1 - Real.exp (1 * lam * η)) +
      (1 : ℝ) * Real.exp (1 * lam * η) * ∫ ξ in (0 : ℝ)..η, ψ₂ ξ * Real.exp (-1 * lam * ξ))
      (uIcc (0 : ℝ) t) :=
    (continuousOn_const.mul (continuousOn_const.sub hexp)).add
      ((continuousOn_const.mul hexp).mul hi)
  exact hfn.congr fun η _ ↦ highO2Front_apply 1 lam ψ₂ η

private lemma continuousOn_highO2FrontPaper {lam : ℝ} {ψ₂ : ℝ → ℝ} {t : ℝ}
    (hψ₂ : ContinuousOn ψ₂ (uIcc (0 : ℝ) t)) :
    ContinuousOn (highO2FrontPaper 1 lam ψ₂) (uIcc (0 : ℝ) t) := by
  have hi : ContinuousOn (fun η ↦ ∫ ξ in (0 : ℝ)..η, ψ₂ ξ * Real.exp (-1 * lam * ξ))
      (uIcc (0 : ℝ) t) :=
    continuousOn_primitive_uIcc (hψ₂.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id)).continuousOn)
  have hexp : ContinuousOn (fun η ↦ Real.exp (1 * lam * η)) (uIcc (0 : ℝ) t) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hfn : ContinuousOn (fun η ↦ (1 / 2 : ℝ) * (1 - Real.exp (1 * lam * η)) +
      (1 : ℝ) * ∫ ξ in (0 : ℝ)..η, ψ₂ ξ * Real.exp (-1 * lam * ξ))
      (uIcc (0 : ℝ) t) :=
    (continuousOn_const.mul (continuousOn_const.sub hexp)).add
      (continuousOn_const.mul hi)
  exact hfn.congr fun η _ ↦ highO2FrontPaper_apply 1 lam ψ₂ η


/-! #### Small-`λ` Taylor bounds and `O(λ² t²)` / `O(λ²)` expansions -/

private lemma abs_exp_sub_one_add_le {z : ℝ} (hz : |z| ≤ 1) :
    |Real.exp z - (1 + z)| ≤ z ^ 2 := by
  have hb := Real.exp_bound hz (by norm_num : 0 < 2)
  simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, pow_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two,
    Nat.succ_eq_add_one, Nat.cast_ofNat] at hb
  rw [sq_abs] at hb
  norm_num at hb
  nlinarith [sq_nonneg z]

private lemma abs_exp_le_three {z : ℝ} (hz : |z| ≤ 1) : |Real.exp z| ≤ 3 := by
  have h := Real.exp_bound hz one_pos
  simp only [Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero, Nat.cast_one,
    div_one, pow_one, Nat.succ_eq_add_one, mul_one] at h
  have h1 : |Real.exp z - 1| ≤ 2 := h.trans (by linarith)
  have h2 := (abs_sub_abs_le_abs_sub (Real.exp z) 1).trans h1
  rw [abs_one] at h2
  linarith

private lemma mem_uIcc_abs_le {η t : ℝ} (hη : η ∈ uIcc (0 : ℝ) t) : |η| ≤ |t| ∧ |η - t| ≤ |t| := by
  rcases le_total 0 t with ht | ht
  · rw [uIcc_of_le ht] at hη
    rw [abs_of_nonneg hη.1, abs_of_nonneg ht, abs_of_nonpos (sub_nonpos.mpr hη.2), neg_sub]
    exact ⟨hη.2, by linarith [hη.1]⟩
  · rw [uIcc_of_ge ht] at hη
    rw [abs_of_nonpos hη.2, abs_of_nonpos ht, abs_of_nonneg (sub_nonneg.mpr hη.1)]
    exact ⟨by linarith [hη.1], by linarith [hη.2]⟩

private lemma mul_sq_le_of_abs_le {a b : ℝ} (h : |a| ≤ |b|) : a ^ 2 ≤ b ^ 2 := by
  rw [← sq_abs a, ← sq_abs b]; exact sq_le_sq' (by linarith [abs_nonneg a]) h

private lemma integral_exp_neg_mul_approx {lam η : ℝ} (hη : |lam * η| ≤ 1) :
    |(∫ ξ in (0 : ℝ)..η, Real.exp (-lam * ξ)) - (η - lam * η ^ 2 / 2)| ≤
      |η| * (lam * η) ^ 2 := by
  have hi_lin : IntervalIntegrable (fun ξ : ℝ ↦ lam * ξ) volume 0 η :=
    (by fun_prop : Continuous (fun ξ : ℝ ↦ lam * ξ)).intervalIntegrable 0 η
  have hpoly : ∫ ξ in (0 : ℝ)..η, (1 - lam * ξ) = η - lam * η ^ 2 / 2 := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const hi_lin,
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]; ring
  have hi1 : IntervalIntegrable (fun ξ : ℝ ↦ Real.exp (-lam * ξ)) volume 0 η :=
    (by fun_prop : Continuous (fun ξ : ℝ ↦ Real.exp (-lam * ξ))).intervalIntegrable 0 η
  have hi2 : IntervalIntegrable (fun ξ : ℝ ↦ 1 - lam * ξ) volume 0 η :=
    (by fun_prop : Continuous (fun ξ : ℝ ↦ 1 - lam * ξ)).intervalIntegrable 0 η
  rw [← hpoly, ← intervalIntegral.integral_sub hi1 hi2]
  have hbd : ∀ ξ ∈ uIoc (0 : ℝ) η, ‖Real.exp (-lam * ξ) - (1 - lam * ξ)‖ ≤ (lam * η) ^ 2 :=
    fun ξ hξ ↦ by
      have h1 : |-lam * ξ| ≤ |lam * η| := by
        rw [abs_mul, abs_neg, abs_mul]
        exact mul_le_mul_of_nonneg_left (mem_uIcc_abs_le (uIoc_subset_uIcc hξ)).1 (abs_nonneg _)
      have h2 := abs_exp_sub_one_add_le (h1.trans hη)
      rw [show 1 + -lam * ξ = 1 - lam * ξ by ring] at h2
      have h3 : (-lam * ξ) ^ 2 ≤ (lam * η) ^ 2 := mul_sq_le_of_abs_le h1
      rw [Real.norm_eq_abs]
      exact h2.trans h3
  have hres := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  rw [Real.norm_eq_abs, sub_zero] at hres
  exact hres.trans_eq (mul_comm _ _)

private lemma integral_id_mul_exp_neg_mul_approx {lam η : ℝ} (hη : |lam * η| ≤ 1) :
    |(∫ ξ in (0 : ℝ)..η, ξ * Real.exp (-lam * ξ)) - (η ^ 2 / 2 - lam * η ^ 3 / 3)| ≤
      η ^ 2 * (lam * η) ^ 2 := by
  have hi_id : IntervalIntegrable (fun ξ : ℝ ↦ ξ) volume 0 η :=
    continuous_id.intervalIntegrable 0 η
  have hi_sq : IntervalIntegrable (fun ξ : ℝ ↦ lam * ξ ^ 2) volume 0 η :=
    (by fun_prop : Continuous (fun ξ : ℝ ↦ lam * ξ ^ 2)).intervalIntegrable 0 η
  have hpoly : ∫ ξ in (0 : ℝ)..η, (ξ - lam * ξ ^ 2) = η ^ 2 / 2 - lam * η ^ 3 / 3 := by
    rw [intervalIntegral.integral_sub hi_id hi_sq,
      integral_id, intervalIntegral.integral_const_mul, integral_pow]; ring
  have hi1 : IntervalIntegrable (fun ξ : ℝ ↦ ξ * Real.exp (-lam * ξ)) volume 0 η :=
    (by fun_prop : Continuous (fun ξ : ℝ ↦ ξ * Real.exp (-lam * ξ))).intervalIntegrable 0 η
  have hi2 : IntervalIntegrable (fun ξ : ℝ ↦ ξ - lam * ξ ^ 2) volume 0 η :=
    (by fun_prop : Continuous (fun ξ : ℝ ↦ ξ - lam * ξ ^ 2)).intervalIntegrable 0 η
  rw [← hpoly, ← intervalIntegral.integral_sub hi1 hi2]
  have hbd : ∀ ξ ∈ uIoc (0 : ℝ) η,
      ‖ξ * Real.exp (-lam * ξ) - (ξ - lam * ξ ^ 2)‖ ≤ |η| * (lam * η) ^ 2 := fun ξ hξ ↦ by
    have hξ_le := (mem_uIcc_abs_le (uIoc_subset_uIcc hξ)).1
    have h1 : |-lam * ξ| ≤ |lam * η| := by
      rw [abs_mul, abs_neg, abs_mul]; exact mul_le_mul_of_nonneg_left hξ_le (abs_nonneg _)
    have h2 := abs_exp_sub_one_add_le (h1.trans hη)
    have h3 : (-lam * ξ) ^ 2 ≤ (lam * η) ^ 2 := mul_sq_le_of_abs_le h1
    rw [show ξ * Real.exp (-lam * ξ) - (ξ - lam * ξ ^ 2) =
        ξ * (Real.exp (-lam * ξ) - (1 + -lam * ξ)) by ring, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul hξ_le (h2.trans h3) (abs_nonneg _) (abs_nonneg _)
  have hres := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  rw [Real.norm_eq_abs, sub_zero] at hres
  refine hres.trans_eq ?_
  calc |η| * (lam * η) ^ 2 * |η| = (|η| * |η|) * (lam * η) ^ 2 := by ring
    _ = η ^ 2 * (lam * η) ^ 2 := by rw [abs_mul_abs_self, ← sq]

private lemma frontPaper_const_approx {lam t η : ℝ} (hlt : |lam * t| ≤ 1)
    (hη : η ∈ uIcc (0 : ℝ) t) :
    |highO2FrontPaper 1 lam (fun _ ↦ 1) η - (η - lam / 2 * (η + η ^ 2))| ≤
      (1 / 2 + |t|) * (lam * t) ^ 2 := by
  have hηt := (mem_uIcc_abs_le hη).1
  have hlη : |lam * η| ≤ |lam * t| := by
    rw [abs_mul, abs_mul]; exact mul_le_mul_of_nonneg_left hηt (abs_nonneg _)
  have he := abs_exp_sub_one_add_le (hlη.trans hlt)
  have hi := integral_exp_neg_mul_approx (hlη.trans hlt)
  have hcongr : ∫ ξ in (0 : ℝ)..η, (fun _ : ℝ ↦ (1 : ℝ)) ξ * Real.exp (-1 * lam * ξ) =
      ∫ ξ in (0 : ℝ)..η, Real.exp (-lam * ξ) := by
    refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
    rw [one_mul, neg_mul, one_mul]
  have hrew : highO2FrontPaper 1 lam (fun _ ↦ 1) η - (η - lam / 2 * (η + η ^ 2)) =
      -(1 / 2) * (Real.exp (lam * η) - (1 + lam * η)) +
        ((∫ ξ in (0 : ℝ)..η, Real.exp (-lam * ξ)) - (η - lam * η ^ 2 / 2)) := by
    rw [highO2FrontPaper_apply, hcongr, one_mul, one_mul]; ring
  have hsq := mul_sq_le_of_abs_le hlη
  rw [hrew]
  calc |-(1 / 2) * (Real.exp (lam * η) - (1 + lam * η)) +
          ((∫ ξ in (0 : ℝ)..η, Real.exp (-lam * ξ)) - (η - lam * η ^ 2 / 2))|
      ≤ |-(1 / 2) * (Real.exp (lam * η) - (1 + lam * η))| +
          |(∫ ξ in (0 : ℝ)..η, Real.exp (-lam * ξ)) - (η - lam * η ^ 2 / 2)| := abs_add_le _ _
    _ = (1 / 2) * |Real.exp (lam * η) - (1 + lam * η)| +
          |(∫ ξ in (0 : ℝ)..η, Real.exp (-lam * ξ)) - (η - lam * η ^ 2 / 2)| := by
        rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    _ ≤ (1 / 2) * (lam * t) ^ 2 + |t| * (lam * t) ^ 2 := by
        gcongr
        · exact he.trans hsq
        · exact hi.trans (mul_le_mul hηt hsq (sq_nonneg _) (abs_nonneg _))
    _ = (1 / 2 + |t|) * (lam * t) ^ 2 := by ring

private lemma frontPaper_id_approx {lam t η : ℝ} (hlt : |lam * t| ≤ 1)
    (hη : η ∈ uIcc (0 : ℝ) t) :
    |highO2FrontPaper 1 lam id η - (η ^ 2 / 2 - lam * (η / 2 + η ^ 3 / 3))| ≤
      (1 / 2 + t ^ 2) * (lam * t) ^ 2 := by
  have hηt := (mem_uIcc_abs_le hη).1
  have hlη : |lam * η| ≤ |lam * t| := by
    rw [abs_mul, abs_mul]; exact mul_le_mul_of_nonneg_left hηt (abs_nonneg _)
  have he := abs_exp_sub_one_add_le (hlη.trans hlt)
  have hi := integral_id_mul_exp_neg_mul_approx (hlη.trans hlt)
  have hcongr : ∫ ξ in (0 : ℝ)..η, id ξ * Real.exp (-1 * lam * ξ) =
      ∫ ξ in (0 : ℝ)..η, ξ * Real.exp (-lam * ξ) := by
    refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
    rw [id, neg_mul, one_mul]
  have hrew : highO2FrontPaper 1 lam id η - (η ^ 2 / 2 - lam * (η / 2 + η ^ 3 / 3)) =
      -(1 / 2) * (Real.exp (lam * η) - (1 + lam * η)) +
        ((∫ ξ in (0 : ℝ)..η, ξ * Real.exp (-lam * ξ)) - (η ^ 2 / 2 - lam * η ^ 3 / 3)) := by
    rw [highO2FrontPaper_apply, hcongr, one_mul, one_mul]; ring
  have hsq := mul_sq_le_of_abs_le hlη
  have hη2 := mul_sq_le_of_abs_le hηt
  rw [hrew]
  calc |-(1 / 2) * (Real.exp (lam * η) - (1 + lam * η)) +
          ((∫ ξ in (0 : ℝ)..η, ξ * Real.exp (-lam * ξ)) - (η ^ 2 / 2 - lam * η ^ 3 / 3))|
      ≤ |-(1 / 2) * (Real.exp (lam * η) - (1 + lam * η))| +
          |(∫ ξ in (0 : ℝ)..η, ξ * Real.exp (-lam * ξ)) - (η ^ 2 / 2 - lam * η ^ 3 / 3)| :=
        abs_add_le _ _
    _ = (1 / 2) * |Real.exp (lam * η) - (1 + lam * η)| +
          |(∫ ξ in (0 : ℝ)..η, ξ * Real.exp (-lam * ξ)) - (η ^ 2 / 2 - lam * η ^ 3 / 3)| := by
        rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    _ ≤ (1 / 2) * (lam * t) ^ 2 + t ^ 2 * (lam * t) ^ 2 := by
        gcongr
        · exact he.trans hsq
        · exact hi.trans (mul_le_mul hη2 hsq (sq_nonneg _) (sq_nonneg _))
    _ = (1 / 2 + t ^ 2) * (lam * t) ^ 2 := by ring

private lemma frontExact_const_approx {lam t η : ℝ} (hlt : |lam * t| ≤ 1)
    (hη : η ∈ uIcc (0 : ℝ) t) :
    |highO2Front 1 lam (fun _ ↦ 1) η - (η + lam * (η ^ 2 / 2 - η / 2))| ≤
      (1 / 2 + 6 * |t|) * (lam * t) ^ 2 := by
  have hηt := (mem_uIcc_abs_le hη).1
  have hlη : |lam * η| ≤ |lam * t| := by
    rw [abs_mul, abs_mul]; exact mul_le_mul_of_nonneg_left hηt (abs_nonneg _)
  have hlη1 : |lam * η| ≤ 1 := hlη.trans hlt
  have he := abs_exp_sub_one_add_le hlη1
  have hi := integral_exp_neg_mul_approx hlη1
  let I := ∫ ξ in (0 : ℝ)..η, Real.exp (-lam * ξ)
  have hI_bd : |I| ≤ 3 * |η| := by
    have hbd : ∀ ξ ∈ uIoc (0 : ℝ) η, ‖Real.exp (-lam * ξ)‖ ≤ 3 := fun ξ hξ ↦ by
      have h1 : |-lam * ξ| ≤ 1 := by
        rw [abs_mul, abs_neg]
        exact (mul_le_mul_of_nonneg_left (mem_uIcc_abs_le (uIoc_subset_uIcc hξ)).1
          (abs_nonneg _)).trans (by simpa [abs_mul] using hlη1)
      simpa [Real.norm_eq_abs] using abs_exp_le_three h1
    simpa [I, Real.norm_eq_abs, mul_comm] using
      intervalIntegral.norm_integral_le_of_norm_le_const hbd
  have hcongr : ∫ ξ in (0 : ℝ)..η, (fun _ : ℝ ↦ (1 : ℝ)) ξ * Real.exp (-1 * lam * ξ) = I := by
    refine intervalIntegral.integral_congr fun ξ _ ↦ ?_; rw [one_mul, neg_mul, one_mul]
  have hrew : highO2Front 1 lam (fun _ ↦ 1) η - (η + lam * (η ^ 2 / 2 - η / 2)) =
      -(1 / 2) * (Real.exp (lam * η) - (1 + lam * η)) +
        (Real.exp (lam * η) - (1 + lam * η)) * I +
        (1 + lam * η) * (I - (η - lam * η ^ 2 / 2)) - (1 / 2) * η * (lam * η) ^ 2 := by
    rw [highO2Front_apply, hcongr, one_mul, one_mul]; ring
  have hsq := mul_sq_le_of_abs_le hlη
  have h1l : |1 + lam * η| ≤ 2 := abs_le.mpr ⟨by linarith [(abs_le.mp hlη1).1],
    by linarith [(abs_le.mp hlη1).2]⟩
  rw [hrew]
  have htri : |-(1 / 2) * (Real.exp (lam * η) - (1 + lam * η)) +
        (Real.exp (lam * η) - (1 + lam * η)) * I + (1 + lam * η) * (I - (η - lam * η ^ 2 / 2)) -
        (1 / 2) * η * (lam * η) ^ 2| ≤
      (1 / 2) * |Real.exp (lam * η) - (1 + lam * η)| +
        |Real.exp (lam * η) - (1 + lam * η)| * |I| +
        |1 + lam * η| * |I - (η - lam * η ^ 2 / 2)| + (1 / 2) * |η| * (lam * η) ^ 2 := by
    have ht1 := abs_sub
      (-(1 / 2) * (Real.exp (lam * η) - (1 + lam * η)) +
        (Real.exp (lam * η) - (1 + lam * η)) * I + (1 + lam * η) * (I - (η - lam * η ^ 2 / 2)))
      ((1 / 2) * η * (lam * η) ^ 2)
    have ht2 := abs_add_le
      (-(1 / 2) * (Real.exp (lam * η) - (1 + lam * η)) + (Real.exp (lam * η) - (1 + lam * η)) * I)
      ((1 + lam * η) * (I - (η - lam * η ^ 2 / 2)))
    have ht3 := abs_add_le
      (-(1 / 2) * (Real.exp (lam * η) - (1 + lam * η)))
      ((Real.exp (lam * η) - (1 + lam * η)) * I)
    simp only [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      abs_of_nonneg (sq_nonneg (lam * η))] at ht1 ht2 ht3
    linarith
  calc _ ≤ (1 / 2) * (lam * η) ^ 2 + (lam * η) ^ 2 * (3 * |η|) + 2 * (|η| * (lam * η) ^ 2) +
          (1 / 2) * |η| * (lam * η) ^ 2 := by
        refine htri.trans ?_; gcongr
    _ ≤ (1 / 2 + 6 * |t|) * (lam * t) ^ 2 := by
        have : (1 / 2 + 11 / 2 * |η|) * (lam * η) ^ 2 ≤ (1 / 2 + 6 * |t|) * (lam * t) ^ 2 := by
          gcongr; linarith [abs_nonneg η]
        linarith

private lemma frontExact_id_approx {lam t η : ℝ} (hlt : |lam * t| ≤ 1)
    (hη : η ∈ uIcc (0 : ℝ) t) :
    |highO2Front 1 lam id η - (η ^ 2 / 2 + lam * (η ^ 3 / 6 - η / 2))| ≤
      (1 / 2 + 6 * t ^ 2) * (lam * t) ^ 2 := by
  have hηt := (mem_uIcc_abs_le hη).1
  have hlη : |lam * η| ≤ |lam * t| := by
    rw [abs_mul, abs_mul]; exact mul_le_mul_of_nonneg_left hηt (abs_nonneg _)
  have hlη1 : |lam * η| ≤ 1 := hlη.trans hlt
  have he := abs_exp_sub_one_add_le hlη1
  have hi := integral_id_mul_exp_neg_mul_approx hlη1
  let I := ∫ ξ in (0 : ℝ)..η, ξ * Real.exp (-lam * ξ)
  have hI_bd : |I| ≤ 3 * η ^ 2 := by
    have hbd : ∀ ξ ∈ uIoc (0 : ℝ) η, ‖ξ * Real.exp (-lam * ξ)‖ ≤ 3 * |η| := fun ξ hξ ↦ by
      have hξ_le := (mem_uIcc_abs_le (uIoc_subset_uIcc hξ)).1
      have h1 : |-lam * ξ| ≤ 1 := by
        rw [abs_mul, abs_neg]
        exact (mul_le_mul_of_nonneg_left hξ_le (abs_nonneg _)).trans
          (by simpa [abs_mul] using hlη1)
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul hξ_le (abs_exp_le_three h1) (abs_nonneg _) (abs_nonneg _)).trans
        (by ring_nf; rfl)
    have hres := intervalIntegral.norm_integral_le_of_norm_le_const hbd
    rw [Real.norm_eq_abs, sub_zero] at hres
    refine hres.trans_eq ?_
    rw [mul_assoc, abs_mul_abs_self, sq]
  have hcongr : ∫ ξ in (0 : ℝ)..η, id ξ * Real.exp (-1 * lam * ξ) = I := by
    refine intervalIntegral.integral_congr fun ξ _ ↦ ?_; rw [id, neg_mul, one_mul]
  have hrew : highO2Front 1 lam id η - (η ^ 2 / 2 + lam * (η ^ 3 / 6 - η / 2)) =
      -(1 / 2) * (Real.exp (lam * η) - (1 + lam * η)) +
        (Real.exp (lam * η) - (1 + lam * η)) * I +
        (1 + lam * η) * (I - (η ^ 2 / 2 - lam * η ^ 3 / 3)) - (1 / 3) * η ^ 2 * (lam * η) ^ 2 := by
    rw [highO2Front_apply, hcongr, one_mul, one_mul]; ring
  have hsq := mul_sq_le_of_abs_le hlη
  have hη2 := mul_sq_le_of_abs_le hηt
  have h1l : |1 + lam * η| ≤ 2 := abs_le.mpr ⟨by linarith [(abs_le.mp hlη1).1],
    by linarith [(abs_le.mp hlη1).2]⟩
  rw [hrew]
  have htri : |-(1 / 2) * (Real.exp (lam * η) - (1 + lam * η)) +
        (Real.exp (lam * η) - (1 + lam * η)) * I +
        (1 + lam * η) * (I - (η ^ 2 / 2 - lam * η ^ 3 / 3)) -
        (1 / 3) * η ^ 2 * (lam * η) ^ 2| ≤
      (1 / 2) * |Real.exp (lam * η) - (1 + lam * η)| +
        |Real.exp (lam * η) - (1 + lam * η)| * |I| +
        |1 + lam * η| * |I - (η ^ 2 / 2 - lam * η ^ 3 / 3)| + (1 / 3) * η ^ 2 * (lam * η) ^ 2 := by
    have ht1 := abs_sub
      (-(1 / 2) * (Real.exp (lam * η) - (1 + lam * η)) +
        (Real.exp (lam * η) - (1 + lam * η)) * I +
        (1 + lam * η) * (I - (η ^ 2 / 2 - lam * η ^ 3 / 3)))
      ((1 / 3) * η ^ 2 * (lam * η) ^ 2)
    have ht2 := abs_add_le
      (-(1 / 2) * (Real.exp (lam * η) - (1 + lam * η)) + (Real.exp (lam * η) - (1 + lam * η)) * I)
      ((1 + lam * η) * (I - (η ^ 2 / 2 - lam * η ^ 3 / 3)))
    have ht3 := abs_add_le
      (-(1 / 2) * (Real.exp (lam * η) - (1 + lam * η)))
      ((Real.exp (lam * η) - (1 + lam * η)) * I)
    simp only [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3),
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_nonneg (sq_nonneg η),
      abs_of_nonneg (sq_nonneg (lam * η))] at ht1 ht2 ht3
    linarith
  calc _ ≤ (1 / 2) * (lam * η) ^ 2 + (lam * η) ^ 2 * (3 * η ^ 2) + 2 * (η ^ 2 * (lam * η) ^ 2) +
          (1 / 3) * η ^ 2 * (lam * η) ^ 2 := by
        refine htri.trans ?_; gcongr
    _ ≤ (1 / 2 + 6 * t ^ 2) * (lam * t) ^ 2 := by
        have : (1 / 2 + 16 / 3 * η ^ 2) * (lam * η) ^ 2 ≤ (1 / 2 + 6 * t ^ 2) * (lam * t) ^ 2 := by
          gcongr; linarith [sq_nonneg η]
        linarith

private lemma exp_mul_approx_integral_le {lam t M₀ K₁ K_R : ℝ} (hlt : |lam * t| ≤ 1)
    {F A₀ A₁ : ℝ → ℝ}
    (hF : ContinuousOn F (uIcc 0 t)) (hA₀ : ContinuousOn A₀ (uIcc 0 t))
    (hA₁ : ContinuousOn A₁ (uIcc 0 t)) (hM₀ : ∀ η ∈ uIcc (0 : ℝ) t, |A₀ η| ≤ M₀)
    (hK₁ : ∀ η ∈ uIcc (0 : ℝ) t, |A₁ η| ≤ K₁)
    (hR : ∀ η ∈ uIcc (0 : ℝ) t, |F η - (A₀ η + lam * A₁ η)| ≤ K_R * (lam * t) ^ 2) :
    |(∫ η in (0 : ℝ)..t, Real.exp (lam * (η - t)) * F η) -
        ∫ η in (0 : ℝ)..t, (A₀ η + lam * ((η - t) * A₀ η + A₁ η))| ≤
      (|t| * M₀ + 3 * |t| * K_R + 2 * K₁) * (lam * t) ^ 2 := by
  have hint1 : IntervalIntegrable (fun η ↦ Real.exp (lam * (η - t)) * F η) volume 0 t :=
    ((Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn.mul
      hF).intervalIntegrable
  have hint2 : IntervalIntegrable (fun η ↦ A₀ η + lam * ((η - t) * A₀ η + A₁ η)) volume 0 t :=
    (hA₀.add (continuousOn_const.mul
      (((continuousOn_id.sub continuousOn_const).mul hA₀).add hA₁))).intervalIntegrable
  rw [← intervalIntegral.integral_sub hint1 hint2]
  have hbd : ∀ η ∈ uIoc (0 : ℝ) t,
      ‖Real.exp (lam * (η - t)) * F η - (A₀ η + lam * ((η - t) * A₀ η + A₁ η))‖ ≤
        (M₀ + 3 * K_R) * (lam * t) ^ 2 + 2 * K₁ * |lam| * |lam * t| := fun η hη ↦ by
    have hη_mem := uIoc_subset_uIcc hη
    have hηt := (mem_uIcc_abs_le hη_mem).2
    have hlηt : |lam * (η - t)| ≤ |lam * t| := by
      rw [abs_mul, abs_mul]; exact mul_le_mul_of_nonneg_left hηt (abs_nonneg _)
    have hlη1 : |lam * (η - t)| ≤ 1 := hlηt.trans hlt
    have he1 := abs_exp_sub_one_add_le hlη1
    have hsq := mul_sq_le_of_abs_le hlηt
    have he2 := abs_exp_le_three hlη1
    let E₁ := Real.exp (lam * (η - t)) - (1 + lam * (η - t))
    let R := F η - (A₀ η + lam * A₁ η)
    have he_bd : |E₁| ≤ |lam * t| := by
      calc |E₁| ≤ (lam * (η - t)) ^ 2 := he1
        _ ≤ (lam * t) ^ 2 := hsq
        _ = |lam * t| * |lam * t| := by rw [← sq_abs (lam * t), sq]
        _ ≤ 1 * |lam * t| := mul_le_mul_of_nonneg_right hlt (abs_nonneg _)
        _ = |lam * t| := one_mul _
    rw [Real.norm_eq_abs, show Real.exp (lam * (η - t)) * F η -
        (A₀ η + lam * ((η - t) * A₀ η + A₁ η)) = E₁ * A₀ η + E₁ * (lam * A₁ η) +
        lam ^ 2 * (η - t) * A₁ η + Real.exp (lam * (η - t)) * R by dsimp [E₁, R]; ring]
    have htri : |E₁ * A₀ η + E₁ * (lam * A₁ η) + lam ^ 2 * (η - t) * A₁ η +
          Real.exp (lam * (η - t)) * R| ≤
        |E₁| * |A₀ η| + |E₁| * (|lam| * |A₁ η|) + |lam| ^ 2 * |η - t| * |A₁ η| +
          |Real.exp (lam * (η - t))| * |R| := by
      have ht1 := abs_add_le
        (E₁ * A₀ η + E₁ * (lam * A₁ η) + lam ^ 2 * (η - t) * A₁ η)
        (Real.exp (lam * (η - t)) * R)
      have ht2 := abs_add_le (E₁ * A₀ η + E₁ * (lam * A₁ η)) (lam ^ 2 * (η - t) * A₁ η)
      have ht3 := abs_add_le (E₁ * A₀ η) (E₁ * (lam * A₁ η))
      simp only [abs_mul, abs_pow] at ht1 ht2 ht3
      linarith
    calc _ ≤ (lam * t) ^ 2 * M₀ + |lam * t| * (|lam| * K₁) + |lam| ^ 2 * |t| * K₁ +
            3 * (K_R * (lam * t) ^ 2) := by
          refine htri.trans ?_
          gcongr
          · exact he1.trans hsq
          · exact hM₀ η hη_mem
          · exact hK₁ η hη_mem
          · exact hK₁ η hη_mem
          · exact hR η hη_mem
      _ = (M₀ + 3 * K_R) * (lam * t) ^ 2 + 2 * K₁ * |lam| * |lam * t| := by
          rw [show |lam| ^ 2 * |t| * K₁ = |lam| * (|lam| * |t|) * K₁ by ring, ← abs_mul lam t]; ring
  have hint_norm := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  rw [Real.norm_eq_abs, sub_zero] at hint_norm
  refine hint_norm.trans_eq ?_
  calc ((M₀ + 3 * K_R) * (lam * t) ^ 2 + 2 * K₁ * |lam| * |lam * t|) * |t|
      = (|t| * M₀ + 3 * |t| * K_R) * (lam * t) ^ 2 + 2 * K₁ * (|lam| * |t|) * |lam * t| := by ring
    _ = (|t| * M₀ + 3 * |t| * K_R + 2 * K₁) * (lam * t) ^ 2 := by
        rw [← abs_mul lam t, mul_assoc (2 * K₁), ← sq_abs (lam * t), sq]; ring

private lemma quadPaper_pointwise_le {lam t M₀ K₁ Mψ K_R Xη P₀η P₁η ψ₂η : ℝ}
    (hlt : |lam * t| ≤ 1) (hK₁ : 0 ≤ K₁) (hMψ : 0 ≤ Mψ) (hK_R0 : 0 ≤ K_R)
    (hP₀ : |P₀η| ≤ M₀) (hP₁ : |P₁η| ≤ K₁ * |t|) (hψ₂ : |ψ₂η| ≤ Mψ)
    (hR : |Xη - (P₀η + lam * P₁η)| ≤ K_R * (lam * t) ^ 2) :
    ‖((1 / 2) * Xη ^ 2 + (ψ₂η - lam / 2) * Xη) -
        (((1 / 2) * P₀η ^ 2 + ψ₂η * P₀η) + lam * ((P₀η + ψ₂η) * P₁η - P₀η / 2))‖ ≤
      (K₁ ^ 2 / 2 + (M₀ + K₁ + Mψ + K_R / 2) * K_R) * (lam * t) ^ 2 +
        ((K₁ + K_R) / 2) * |lam| * |lam * t| := by
  let R := Xη - (P₀η + lam * P₁η)
  have hM₀ : 0 ≤ M₀ := (abs_nonneg _).trans hP₀
  have hlt_sq : (lam * t) ^ 2 ≤ 1 := by
    rw [← sq_abs (lam * t)]; nlinarith [abs_nonneg (lam * t)]
  have hlP₁ : |lam * P₁η| ≤ K₁ := by
    rw [abs_mul]
    calc |lam| * |P₁η| ≤ |lam| * (K₁ * |t|) := mul_le_mul_of_nonneg_left hP₁ (abs_nonneg _)
      _ = K₁ * (|lam| * |t|) := by ring
      _ = K₁ * |lam * t| := by rw [← abs_mul lam t]
      _ ≤ K₁ * 1 := mul_le_mul_of_nonneg_left hlt hK₁
      _ = K₁ := mul_one _
  have hX_bd : |Xη| ≤ M₀ + K₁ + K_R := by
    have htri : |Xη| ≤ |P₀η| + |lam * P₁η| + |R| := by
      have ht1 := abs_add_le (P₀η + lam * P₁η) R
      have ht2 := abs_add_le P₀η (lam * P₁η)
      rw [show Xη = (P₀η + lam * P₁η) + R by dsimp [R]; ring]
      linarith
    have hKR1 : K_R * (lam * t) ^ 2 ≤ K_R := by
      calc K_R * (lam * t) ^ 2 ≤ K_R * 1 := mul_le_mul_of_nonneg_left hlt_sq hK_R0
        _ = K_R := mul_one _
    linarith
  have hrew : ((1 / 2) * Xη ^ 2 + (ψ₂η - lam / 2) * Xη) -
      (((1 / 2) * P₀η ^ 2 + ψ₂η * P₀η) + lam * ((P₀η + ψ₂η) * P₁η - P₀η / 2)) =
      (1 / 2) * (lam * P₁η) ^ 2 - (1 / 2) * lam ^ 2 * P₁η +
        (1 / 2) * R * (Xη + P₀η + lam * P₁η) + (ψ₂η - lam / 2) * R := by
    dsimp only [R]; ring
  rw [Real.norm_eq_abs, hrew]
  have h1 : |(1 / 2) * (lam * P₁η) ^ 2| ≤ (K₁ ^ 2 / 2) * (lam * t) ^ 2 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_pow, abs_mul]
    calc (1 / 2) * (|lam| * |P₁η|) ^ 2 ≤ (1 / 2) * (|lam| * (K₁ * |t|)) ^ 2 := by gcongr
      _ = (K₁ ^ 2 / 2) * (|lam| * |t|) ^ 2 := by ring
      _ = (K₁ ^ 2 / 2) * (lam * t) ^ 2 := by rw [← abs_mul lam t, sq_abs]
  have h2 : |(1 / 2) * lam ^ 2 * P₁η| ≤ (K₁ / 2) * |lam| * |lam * t| := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_pow]
    calc (1 / 2) * |lam| ^ 2 * |P₁η| ≤ (1 / 2) * |lam| ^ 2 * (K₁ * |t|) := by gcongr
      _ = (K₁ / 2) * |lam| * (|lam| * |t|) := by ring
      _ = (K₁ / 2) * |lam| * |lam * t| := by rw [← abs_mul lam t]
  have h3 : |(1 / 2) * R * (Xη + P₀η + lam * P₁η)| ≤
      (M₀ + K₁ + K_R / 2) * K_R * (lam * t) ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hsum : |Xη + P₀η + lam * P₁η| ≤ 2 * (M₀ + K₁) + K_R := by
      have ht1 := abs_add_le (Xη + P₀η) (lam * P₁η)
      have ht2 := abs_add_le Xη P₀η
      linarith
    have hR0 : 0 ≤ K_R * (lam * t) ^ 2 := mul_nonneg hK_R0 (sq_nonneg _)
    calc (1 / 2) * |R| * |Xη + P₀η + lam * P₁η| ≤
          (1 / 2) * (K_R * (lam * t) ^ 2) * (2 * (M₀ + K₁) + K_R) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hR (by positivity)) hsum
              (abs_nonneg _) (by positivity)
      _ = (M₀ + K₁ + K_R / 2) * K_R * (lam * t) ^ 2 := by ring
  have h4 : |(ψ₂η - lam / 2) * R| ≤
      Mψ * K_R * (lam * t) ^ 2 + (K_R / 2) * |lam| * |lam * t| := by
    rw [sub_mul]
    have h4a : |ψ₂η * R| ≤ Mψ * K_R * (lam * t) ^ 2 := by
      rw [abs_mul]
      exact (mul_le_mul hψ₂ hR (abs_nonneg _) hMψ).trans (by ring_nf; rfl)
    have h4b : |(lam / 2) * R| ≤ (K_R / 2) * |lam| * |lam * t| := by
      rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc |lam| / 2 * |R| ≤ |lam| / 2 * (K_R * (lam * t) ^ 2) := by gcongr
        _ = (K_R / 2) * |lam| * |lam * t| ^ 2 := by rw [← sq_abs (lam * t)]; ring
        _ ≤ (K_R / 2) * |lam| * (1 * |lam * t|) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [sq]; exact mul_le_mul_of_nonneg_right hlt (abs_nonneg _)
        _ = (K_R / 2) * |lam| * |lam * t| := by ring
    exact (abs_sub _ _).trans (add_le_add h4a h4b)
  have ht1 := abs_add_le
    ((1 / 2) * (lam * P₁η) ^ 2 - (1 / 2) * lam ^ 2 * P₁η + (1 / 2) * R * (Xη + P₀η + lam * P₁η))
    ((ψ₂η - lam / 2) * R)
  have ht2 := abs_add_le
    ((1 / 2) * (lam * P₁η) ^ 2 - (1 / 2) * lam ^ 2 * P₁η)
    ((1 / 2) * R * (Xη + P₀η + lam * P₁η))
  have ht3 := abs_sub ((1 / 2) * (lam * P₁η) ^ 2) ((1 / 2) * lam ^ 2 * P₁η)
  linarith

private lemma quadPaper_approx_integral_le {lam t M₀ K₁ Mψ K_R : ℝ} (hlt : |lam * t| ≤ 1)
    (hK₁ : 0 ≤ K₁) (hMψ : 0 ≤ Mψ) (hK_R : 0 ≤ K_R) {X P₀ P₁ ψ₂ : ℝ → ℝ}
    (hX : ContinuousOn X (uIcc 0 t)) (hP₀ : ContinuousOn P₀ (uIcc 0 t))
    (hP₁ : ContinuousOn P₁ (uIcc 0 t)) (hψ₂ : ContinuousOn ψ₂ (uIcc 0 t))
    (hM₀_bd : ∀ η ∈ uIcc (0 : ℝ) t, |P₀ η| ≤ M₀)
    (hK₁_bd : ∀ η ∈ uIcc (0 : ℝ) t, |P₁ η| ≤ K₁ * |t|)
    (hMψ_bd : ∀ η ∈ uIcc (0 : ℝ) t, |ψ₂ η| ≤ Mψ)
    (hR : ∀ η ∈ uIcc (0 : ℝ) t, |X η - (P₀ η + lam * P₁ η)| ≤ K_R * (lam * t) ^ 2) :
    |(∫ η in (0 : ℝ)..t, ((1 / 2) * (X η) ^ 2 + (ψ₂ η - lam / 2) * X η)) -
        ∫ η in (0 : ℝ)..t, (((1 / 2) * (P₀ η) ^ 2 + ψ₂ η * P₀ η) +
          lam * ((P₀ η + ψ₂ η) * P₁ η - P₀ η / 2))| ≤
      (|t| * (K₁ ^ 2 / 2 + (M₀ + K₁ + Mψ + K_R / 2) * K_R) + (K₁ + K_R) / 2) * (lam * t) ^ 2 := by
  have hint1 : IntervalIntegrable (fun η ↦ (1 / 2) * (X η) ^ 2 + (ψ₂ η - lam / 2) * X η)
      volume 0 t :=
    ((continuousOn_const.mul (hX.pow 2)).add
      ((hψ₂.sub continuousOn_const).mul hX)).intervalIntegrable
  have hint2 : IntervalIntegrable (fun η ↦ ((1 / 2) * (P₀ η) ^ 2 + ψ₂ η * P₀ η) +
      lam * ((P₀ η + ψ₂ η) * P₁ η - P₀ η / 2)) volume 0 t :=
    (((continuousOn_const.mul (hP₀.pow 2)).add (hψ₂.mul hP₀)).add (continuousOn_const.mul
      (((hP₀.add hψ₂).mul hP₁).sub (hP₀.div_const 2)))).intervalIntegrable
  rw [← intervalIntegral.integral_sub hint1 hint2]
  have hbd : ∀ η ∈ uIoc (0 : ℝ) t,
      ‖((1 / 2) * (X η) ^ 2 + (ψ₂ η - lam / 2) * X η) -
        (((1 / 2) * (P₀ η) ^ 2 + ψ₂ η * P₀ η) + lam * ((P₀ η + ψ₂ η) * P₁ η - P₀ η / 2))‖ ≤
        (K₁ ^ 2 / 2 + (M₀ + K₁ + Mψ + K_R / 2) * K_R) * (lam * t) ^ 2 +
          ((K₁ + K_R) / 2) * |lam| * |lam * t| := fun η hη ↦ by
    have hm := uIoc_subset_uIcc hη
    exact quadPaper_pointwise_le hlt hK₁ hMψ hK_R (hM₀_bd η hm) (hK₁_bd η hm) (hMψ_bd η hm)
      (hR η hm)
  have hint_norm := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  rw [Real.norm_eq_abs, sub_zero] at hint_norm
  refine hint_norm.trans_eq ?_
  calc ((K₁ ^ 2 / 2 + (M₀ + K₁ + Mψ + K_R / 2) * K_R) * (lam * t) ^ 2 +
          ((K₁ + K_R) / 2) * |lam| * |lam * t|) * |t|
      = |t| * (K₁ ^ 2 / 2 + (M₀ + K₁ + Mψ + K_R / 2) * K_R) * (lam * t) ^ 2 +
          ((K₁ + K_R) / 2) * (|lam| * |t|) * |lam * t| := by ring
    _ = (|t| * (K₁ ^ 2 / 2 + (M₀ + K₁ + Mψ + K_R / 2) * K_R) + (K₁ + K_R) / 2) *
          (lam * t) ^ 2 := by
        rw [← abs_mul lam t, mul_assoc ((K₁ + K_R) / 2), ← sq_abs (lam * t), sq]; ring

private lemma quadExact_pointwise_le {lam t M₀ K₁ Mψ K_R Xη P₀η P₁η ψ₂η : ℝ}
    (hlt : |lam * t| ≤ 1) (hK₁ : 0 ≤ K₁) (hMψ : 0 ≤ Mψ) (hK_R : 0 ≤ K_R)
    (hP₀ : |P₀η| ≤ M₀) (hP₁ : |P₁η| ≤ K₁ * |t|) (hψ₂ : |ψ₂η| ≤ Mψ)
    (hR : |Xη - (P₀η + lam * P₁η)| ≤ K_R * (lam * t) ^ 2) :
    ‖((lam / 2) * Xη ^ 2 + (ψ₂η - lam / 2) * Xη) -
        (ψ₂η * P₀η + lam * ((1 / 2) * P₀η ^ 2 + ψ₂η * P₁η - P₀η / 2))‖ ≤
      Mψ * K_R * (lam * t) ^ 2 +
        ((2 * M₀ + 1) * K₁ / 2 + K₁ ^ 2 / 2 +
          (M₀ + K₁ + 1 / 2 + K_R / 2) * K_R) * |lam| * |lam * t| := by
  let R := Xη - (P₀η + lam * P₁η)
  have hM₀ : 0 ≤ M₀ := (abs_nonneg _).trans hP₀
  have hlt_sq : (lam * t) ^ 2 ≤ 1 := by
    rw [← sq_abs (lam * t)]; nlinarith [abs_nonneg (lam * t)]
  have hlP₁ : |lam * P₁η| ≤ K₁ := by
    rw [abs_mul]
    calc |lam| * |P₁η| ≤ |lam| * (K₁ * |t|) := mul_le_mul_of_nonneg_left hP₁ (abs_nonneg _)
      _ = K₁ * (|lam| * |t|) := by ring
      _ = K₁ * |lam * t| := by rw [← abs_mul lam t]
      _ ≤ K₁ * 1 := mul_le_mul_of_nonneg_left hlt hK₁
      _ = K₁ := mul_one _
  have hX_bd : |Xη| ≤ M₀ + K₁ + K_R := by
    have htri : |Xη| ≤ |P₀η| + |lam * P₁η| + |R| := by
      have ht1 := abs_add_le (P₀η + lam * P₁η) R
      have ht2 := abs_add_le P₀η (lam * P₁η)
      rw [show Xη = (P₀η + lam * P₁η) + R by dsimp [R]; ring]
      linarith
    calc |Xη| ≤ M₀ + K₁ + K_R * (lam * t) ^ 2 := by linarith
      _ ≤ M₀ + K₁ + K_R * 1 := by gcongr
      _ = M₀ + K₁ + K_R := by ring
  have hrew : ((lam / 2) * Xη ^ 2 + (ψ₂η - lam / 2) * Xη) -
      (ψ₂η * P₀η + lam * ((1 / 2) * P₀η ^ 2 + ψ₂η * P₁η - P₀η / 2)) =
      lam ^ 2 * P₀η * P₁η - (1 / 2) * lam ^ 2 * P₁η +
        (lam / 2) * (lam * P₁η) ^ 2 +
        (lam / 2) * R * (Xη + P₀η + lam * P₁η) + (ψ₂η - lam / 2) * R := by
    dsimp only [R]; ring
  rw [Real.norm_eq_abs, hrew]
  have h1 : |lam ^ 2 * P₀η * P₁η| ≤ M₀ * K₁ * |lam| * |lam * t| := by
    rw [abs_mul, abs_mul, abs_pow]
    calc |lam| ^ 2 * |P₀η| * |P₁η| ≤ |lam| ^ 2 * M₀ * (K₁ * |t|) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hP₀ (by positivity)) hP₁ (abs_nonneg _)
            (by positivity)
      _ = M₀ * K₁ * |lam| * (|lam| * |t|) := by ring
      _ = M₀ * K₁ * |lam| * |lam * t| := by rw [← abs_mul lam t]
  have h2 : |(1 / 2) * lam ^ 2 * P₁η| ≤ (K₁ / 2) * |lam| * |lam * t| := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_pow]
    calc (1 / 2) * |lam| ^ 2 * |P₁η| ≤ (1 / 2) * |lam| ^ 2 * (K₁ * |t|) := by gcongr
      _ = (K₁ / 2) * |lam| * (|lam| * |t|) := by ring
      _ = (K₁ / 2) * |lam| * |lam * t| := by rw [← abs_mul lam t]
  have h3 : |(lam / 2) * (lam * P₁η) ^ 2| ≤ (K₁ ^ 2 / 2) * |lam| * |lam * t| := by
    rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow, abs_mul]
    calc |lam| / 2 * (|lam| * |P₁η|) ^ 2 ≤ |lam| / 2 * (|lam| * (K₁ * |t|)) ^ 2 := by gcongr
      _ = (K₁ ^ 2 / 2) * |lam| * (|lam| * |t|) ^ 2 := by ring
      _ = (K₁ ^ 2 / 2) * |lam| * |lam * t| ^ 2 := by rw [← abs_mul lam t]
      _ ≤ (K₁ ^ 2 / 2) * |lam| * (1 * |lam * t|) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [sq]; exact mul_le_mul_of_nonneg_right hlt (abs_nonneg _)
      _ = (K₁ ^ 2 / 2) * |lam| * |lam * t| := by ring
  have h4 : |(lam / 2) * R * (Xη + P₀η + lam * P₁η)| ≤
      (M₀ + K₁ + K_R / 2) * K_R * |lam| * |lam * t| := by
    rw [abs_mul, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hsum : |Xη + P₀η + lam * P₁η| ≤ 2 * (M₀ + K₁) + K_R := by
      have ht1 := abs_add_le (Xη + P₀η) (lam * P₁η)
      have ht2 := abs_add_le Xη P₀η
      linarith
    have hKR_pos : 0 ≤ (M₀ + K₁ + K_R / 2) * K_R := by positivity
    calc |lam| / 2 * |R| * |Xη + P₀η + lam * P₁η| ≤
          |lam| / 2 * (K_R * (lam * t) ^ 2) * (2 * (M₀ + K₁) + K_R) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hR (by positivity)) hsum
              (abs_nonneg _) (by positivity)
      _ = (M₀ + K₁ + K_R / 2) * K_R * |lam| * |lam * t| ^ 2 := by
          rw [← sq_abs (lam * t)]; ring
      _ ≤ (M₀ + K₁ + K_R / 2) * K_R * |lam| * (1 * |lam * t|) := by
          refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hKR_pos (abs_nonneg _))
          rw [sq]; exact mul_le_mul_of_nonneg_right hlt (abs_nonneg _)
      _ = (M₀ + K₁ + K_R / 2) * K_R * |lam| * |lam * t| := by ring
  have h5 : |(ψ₂η - lam / 2) * R| ≤
      Mψ * K_R * (lam * t) ^ 2 + (K_R / 2) * |lam| * |lam * t| := by
    rw [sub_mul]
    have h5a : |ψ₂η * R| ≤ Mψ * K_R * (lam * t) ^ 2 := by
      rw [abs_mul]
      exact (mul_le_mul hψ₂ hR (abs_nonneg _) hMψ).trans (by ring_nf; rfl)
    have h5b : |(lam / 2) * R| ≤ (K_R / 2) * |lam| * |lam * t| := by
      rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc |lam| / 2 * |R| ≤ |lam| / 2 * (K_R * (lam * t) ^ 2) := by gcongr
        _ = (K_R / 2) * |lam| * |lam * t| ^ 2 := by rw [← sq_abs (lam * t)]; ring
        _ ≤ (K_R / 2) * |lam| * (1 * |lam * t|) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [sq]; exact mul_le_mul_of_nonneg_right hlt (abs_nonneg _)
        _ = (K_R / 2) * |lam| * |lam * t| := by ring
    exact (abs_sub _ _).trans (add_le_add h5a h5b)
  have ht1 := abs_add_le
    (lam ^ 2 * P₀η * P₁η - (1 / 2) * lam ^ 2 * P₁η +
      (lam / 2) * (lam * P₁η) ^ 2 + (lam / 2) * R * (Xη + P₀η + lam * P₁η))
    ((ψ₂η - lam / 2) * R)
  have ht2 := abs_add_le
    (lam ^ 2 * P₀η * P₁η - (1 / 2) * lam ^ 2 * P₁η + (lam / 2) * (lam * P₁η) ^ 2)
    ((lam / 2) * R * (Xη + P₀η + lam * P₁η))
  have ht3 := abs_add_le
    (lam ^ 2 * P₀η * P₁η - (1 / 2) * lam ^ 2 * P₁η)
    ((lam / 2) * (lam * P₁η) ^ 2)
  have ht4 := abs_sub (lam ^ 2 * P₀η * P₁η) ((1 / 2) * lam ^ 2 * P₁η)
  linarith

private lemma quadExact_approx_integral_le {lam t M₀ K₁ Mψ K_R : ℝ} (hlt : |lam * t| ≤ 1)
    (hK₁ : 0 ≤ K₁) (hMψ : 0 ≤ Mψ) (hK_R : 0 ≤ K_R) {X P₀ P₁ ψ₂ : ℝ → ℝ}
    (hX : ContinuousOn X (uIcc 0 t)) (hP₀ : ContinuousOn P₀ (uIcc 0 t))
    (hP₁ : ContinuousOn P₁ (uIcc 0 t)) (hψ₂ : ContinuousOn ψ₂ (uIcc 0 t))
    (hM₀_bd : ∀ η ∈ uIcc (0 : ℝ) t, |P₀ η| ≤ M₀)
    (hK₁_bd : ∀ η ∈ uIcc (0 : ℝ) t, |P₁ η| ≤ K₁ * |t|)
    (hMψ_bd : ∀ η ∈ uIcc (0 : ℝ) t, |ψ₂ η| ≤ Mψ)
    (hR : ∀ η ∈ uIcc (0 : ℝ) t, |X η - (P₀ η + lam * P₁ η)| ≤ K_R * (lam * t) ^ 2) :
    |(∫ η in (0 : ℝ)..t, ((lam / 2) * (X η) ^ 2 + (ψ₂ η - lam / 2) * X η)) -
        ∫ η in (0 : ℝ)..t, (ψ₂ η * P₀ η +
          lam * ((1 / 2) * (P₀ η) ^ 2 + ψ₂ η * P₁ η - P₀ η / 2))| ≤
      (|t| * Mψ * K_R + (2 * M₀ + 1) * K₁ / 2 + K₁ ^ 2 / 2 +
        (M₀ + K₁ + 1 / 2 + K_R / 2) * K_R) * (lam * t) ^ 2 := by
  have hint1 : IntervalIntegrable (fun η ↦ (lam / 2) * (X η) ^ 2 + (ψ₂ η - lam / 2) * X η)
      volume 0 t :=
    ((continuousOn_const.mul (hX.pow 2)).add
      ((hψ₂.sub continuousOn_const).mul hX)).intervalIntegrable
  have hint2 : IntervalIntegrable (fun η ↦ ψ₂ η * P₀ η +
      lam * ((1 / 2) * (P₀ η) ^ 2 + ψ₂ η * P₁ η - P₀ η / 2)) volume 0 t :=
    ((hψ₂.mul hP₀).add (continuousOn_const.mul
      (((continuousOn_const.mul (hP₀.pow 2)).add (hψ₂.mul hP₁)).sub
        (hP₀.div_const 2)))).intervalIntegrable
  rw [← intervalIntegral.integral_sub hint1 hint2]
  have hbd : ∀ η ∈ uIoc (0 : ℝ) t,
      ‖((lam / 2) * (X η) ^ 2 + (ψ₂ η - lam / 2) * X η) -
        (ψ₂ η * P₀ η + lam * ((1 / 2) * (P₀ η) ^ 2 + ψ₂ η * P₁ η - P₀ η / 2))‖ ≤
        Mψ * K_R * (lam * t) ^ 2 +
          ((2 * M₀ + 1) * K₁ / 2 + K₁ ^ 2 / 2 +
            (M₀ + K₁ + 1 / 2 + K_R / 2) * K_R) * |lam| * |lam * t| := fun η hη ↦ by
    have hm := uIoc_subset_uIcc hη
    exact quadExact_pointwise_le hlt hK₁ hMψ hK_R (hM₀_bd η hm) (hK₁_bd η hm) (hMψ_bd η hm)
      (hR η hm)
  have hint_norm := intervalIntegral.norm_integral_le_of_norm_le_const hbd
  rw [Real.norm_eq_abs, sub_zero] at hint_norm
  refine hint_norm.trans_eq ?_
  calc (Mψ * K_R * (lam * t) ^ 2 +
          ((2 * M₀ + 1) * K₁ / 2 + K₁ ^ 2 / 2 +
            (M₀ + K₁ + 1 / 2 + K_R / 2) * K_R) * |lam| * |lam * t|) * |t|
      = |t| * Mψ * K_R * (lam * t) ^ 2 +
          ((2 * M₀ + 1) * K₁ / 2 + K₁ ^ 2 / 2 +
            (M₀ + K₁ + 1 / 2 + K_R / 2) * K_R) * (|lam| * |t|) * |lam * t| := by ring
    _ = (|t| * Mψ * K_R + (2 * M₀ + 1) * K₁ / 2 + K₁ ^ 2 / 2 +
          (M₀ + K₁ + 1 / 2 + K_R / 2) * K_R) * (lam * t) ^ 2 := by
        rw [← abs_mul lam t,
          mul_assoc ((2 * M₀ + 1) * K₁ / 2 + K₁ ^ 2 / 2 + (M₀ + K₁ + 1 / 2 + K_R / 2) * K_R),
          ← sq_abs (lam * t), sq]; ring

/-! #### Explicit small-`λ` expansions (exact and printed) -/

/-- Quantitative `O(λ² t²)` error bound for the source-printed expansion of `h₁(t, λ)` with
`ψ₂ ≡ 1` (`template_v1.2.tex`, L884). -/
theorem abs_highO2PaperH1_const_sub_le {lam t : ℝ} (hlt : |lam * t| ≤ 1) :
    |highO2PaperH1 lam (fun _ ↦ 1) t -
        ((3 * t + 3 / 2 * t ^ 2) - (3 / 2 + 9 / 4 * t + t ^ 2) * lam * t)| ≤
      (3 * (|t| * (|t| + 1) + 3 * |t| * (1 / 2 + |t|) + 2 * ((|t| + |t| ^ 2 + 1) / 2))) *
        (lam * t) ^ 2 := by
  let F : ℝ → ℝ := fun η ↦ highO2FrontPaper 1 lam (fun _ ↦ 1) η + (1 - lam / 2)
  let A₀ : ℝ → ℝ := fun η ↦ η + 1
  let A₁ : ℝ → ℝ := fun η ↦ -(1 + η + η ^ 2) / 2
  have hF : ContinuousOn F (uIcc 0 t) :=
    (continuousOn_highO2FrontPaper continuousOn_const).add continuousOn_const
  have hA₀ : ContinuousOn A₀ (uIcc 0 t) := continuousOn_id.add continuousOn_const
  have hA₁ : ContinuousOn A₁ (uIcc 0 t) :=
    ((continuousOn_const.add continuousOn_id).add (continuousOn_id.pow 2)).neg.div_const 2
  have hpoly : 3 * ∫ η in (0 : ℝ)..t, (A₀ η + lam * ((η - t) * A₀ η + A₁ η)) =
      (3 * t + 3 / 2 * t ^ 2) - (3 / 2 + 9 / 4 * t + t ^ 2) * lam * t := by
    have hsplit : (fun η ↦ A₀ η + lam * ((η - t) * A₀ η + A₁ η)) =
        fun η ↦ (1 + lam * (-1 / 2 - t)) + ((1 + lam * (1 / 2 - t)) * η + (lam / 2) * η ^ 2) := by
      ext η; dsimp [A₀, A₁]; ring
    have hi1 : IntervalIntegrable (fun η : ℝ ↦ (1 + lam * (1 / 2 - t)) * η) volume 0 t :=
      (by fun_prop : Continuous (fun η : ℝ ↦ (1 + lam * (1 / 2 - t)) * η)).intervalIntegrable 0 t
    have hi2 : IntervalIntegrable (fun η : ℝ ↦ (lam / 2) * η ^ 2) volume 0 t :=
      (by fun_prop : Continuous (fun η : ℝ ↦ (lam / 2) * η ^ 2)).intervalIntegrable 0 t
    have hi12 : IntervalIntegrable
        (fun η : ℝ ↦ (1 + lam * (1 / 2 - t)) * η + (lam / 2) * η ^ 2) volume 0 t := hi1.add hi2
    rw [hsplit, intervalIntegral.integral_add intervalIntegrable_const hi12,
      intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id,
      intervalIntegral.integral_const_mul, integral_pow]
    ring
  have hbd := exp_mul_approx_integral_le hlt
    (M₀ := |t| + 1) (K₁ := (|t| + |t| ^ 2 + 1) / 2) (K_R := 1 / 2 + |t|)
    hF hA₀ hA₁
    (fun η hη ↦ by
      have h1 := (mem_uIcc_abs_le hη).1
      calc |η + 1| ≤ |η| + 1 := by simpa using abs_add_le η 1
        _ ≤ |t| + 1 := by linarith)
    (fun η hη ↦ by
      have h1 := (mem_uIcc_abs_le hη).1
      have h2 : η ^ 2 ≤ |t| ^ 2 := by simpa [sq_abs] using mul_sq_le_of_abs_le h1
      change |-(1 + η + η ^ 2) / 2| ≤ (|t| + |t| ^ 2 + 1) / 2
      rw [neg_div, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have : |1 + η + η ^ 2| ≤ 1 + |η| + η ^ 2 := by
        calc |1 + η + η ^ 2| ≤ |1 + η| + |η ^ 2| := abs_add_le _ _
          _ ≤ (1 + |η|) + η ^ 2 := by
              gcongr
              · simpa using abs_add_le 1 η
              · rw [abs_pow, sq_abs]
      linarith)
    (fun η hη ↦ by
      have hrew : F η - (A₀ η + lam * A₁ η) =
          highO2FrontPaper 1 lam (fun _ ↦ 1) η - (η - lam / 2 * (η + η ^ 2)) := by
        dsimp [F, A₀, A₁]; ring
      rw [hrew]; exact frontPaper_const_approx hlt hη)
  rw [highO2PaperH1_apply, ← hpoly, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
    mul_assoc 3]
  exact mul_le_mul_of_nonneg_left (hbd.trans_eq (by ring)) (by norm_num)

private lemma isBigO_lam_sq_mul_t_sq_of_bound {f : ℝ → ℝ} {t C : ℝ}
    (hf : ∀ lam : ℝ, |lam * t| ≤ 1 → |f lam| ≤ C * (lam * t) ^ 2) :
    f =O[𝓝 (0 : ℝ)] (fun lam ↦ lam ^ 2 * t ^ 2) := by
  refine Asymptotics.IsBigO.of_bound C ?_
  have hlim : Tendsto (fun lam : ℝ ↦ |lam * t|) (𝓝 (0 : ℝ)) (𝓝 0) := by
    simpa using ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).mul
      (tendsto_const_nhds (x := t))).abs
  filter_upwards [hlim (Iic_mem_nhds one_pos)] with lam hlt
  simpa [Real.norm_eq_abs, abs_pow, mul_pow] using hf lam hlt

/-- Small-`λ` `O(λ² t²)` asymptotic expansion of `highO2PaperH1` for `ψ₂ ≡ 1` (L884). -/
theorem highO2PaperH1_const_isBigO (t : ℝ) :
    (fun lam ↦ highO2PaperH1 lam (fun _ ↦ 1) t -
        ((3 * t + 3 / 2 * t ^ 2) - (3 / 2 + 9 / 4 * t + t ^ 2) * lam * t)) =O[𝓝 (0 : ℝ)]
      (fun lam ↦ lam ^ 2 * t ^ 2) :=
  isBigO_lam_sq_mul_t_sq_of_bound fun _ hlt ↦ abs_highO2PaperH1_const_sub_le hlt

/-- Small-`λ` `O(λ² t²)` asymptotic expansion of `highO2PaperH1` for `ψ₂(t) = t` (L886). -/
theorem highO2PaperH1_id_isBigO (t : ℝ) :
    (fun lam ↦ highO2PaperH1 lam id t -
        ((3 / 2 * t ^ 2 + 1 / 2 * t ^ 3) -
          (3 / 2 + 3 / 4 * t + 1 / 2 * t ^ 2 + 3 / 8 * t ^ 3) * lam * t)) =O[𝓝 (0 : ℝ)]
      (fun lam ↦ lam ^ 2 * t ^ 2) := by
  let A₀ : ℝ → ℝ := fun η ↦ η ^ 2 / 2 + η
  let A₁ : ℝ → ℝ := fun η ↦ -(1 / 2 + η / 2 + η ^ 3 / 3)
  let M₀ := t ^ 2 / 2 + |t|; let K₁ := 1 / 2 + |t| / 2 + |t| ^ 3 / 3; let K_R := 1 / 2 + t ^ 2
  refine isBigO_lam_sq_mul_t_sq_of_bound
    (C := 3 * (|t| * M₀ + 3 * |t| * K_R + 2 * K₁)) fun lam hlt ↦ ?_
  have hF : ContinuousOn (fun η ↦ highO2FrontPaper 1 lam id η + (η - lam / 2)) (uIcc 0 t) :=
    (continuousOn_highO2FrontPaper continuousOn_id).add (continuousOn_id.sub continuousOn_const)
  have hA₀ : ContinuousOn A₀ (uIcc 0 t) :=
    (continuousOn_id.pow 2 |>.div_const 2).add continuousOn_id
  have hA₁ : ContinuousOn A₁ (uIcc 0 t) :=
    ((continuousOn_const.add (continuousOn_id.div_const 2)).add
      (continuousOn_id.pow 3 |>.div_const 3)).neg
  have hpoly : 3 * ∫ η in (0 : ℝ)..t, (A₀ η + lam * ((η - t) * A₀ η + A₁ η)) =
      (3 / 2 * t ^ 2 + 1 / 2 * t ^ 3) -
        (3 / 2 + 3 / 4 * t + 1 / 2 * t ^ 2 + 3 / 8 * t ^ 3) * lam * t := by
    have hsplit : (fun η ↦ A₀ η + lam * ((η - t) * A₀ η + A₁ η)) =
        fun η ↦ (-lam / 2) + ((1 - lam * (t + 1 / 2)) * η +
          (1 / 2 + lam * (1 - t / 2)) * η ^ 2 + (lam / 6) * η ^ 3) := by
      ext η; dsimp [A₀, A₁]; ring
    have hi1 : IntervalIntegrable (fun η : ℝ ↦ (1 - lam * (t + 1 / 2)) * η) volume 0 t :=
      (by fun_prop : Continuous (fun η : ℝ ↦ (1 - lam * (t + 1 / 2)) * η)).intervalIntegrable 0 t
    have hi2 : IntervalIntegrable (fun η : ℝ ↦ (1 / 2 + lam * (1 - t / 2)) * η ^ 2) volume 0 t :=
      (by fun_prop :
        Continuous (fun η : ℝ ↦ (1 / 2 + lam * (1 - t / 2)) * η ^ 2)).intervalIntegrable 0 t
    have hi3 : IntervalIntegrable (fun η : ℝ ↦ (lam / 6) * η ^ 3) volume 0 t :=
      (by fun_prop : Continuous (fun η : ℝ ↦ (lam / 6) * η ^ 3)).intervalIntegrable 0 t
    rw [hsplit, intervalIntegral.integral_add intervalIntegrable_const ((hi1.add hi2).add hi3),
      intervalIntegral.integral_add (hi1.add hi2) hi3,
      intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id,
      intervalIntegral.integral_const_mul, integral_pow,
      intervalIntegral.integral_const_mul, integral_pow]
    ring
  have hbd := exp_mul_approx_integral_le hlt (M₀ := M₀) (K₁ := K₁) (K_R := K_R)
    (F := fun η ↦ highO2FrontPaper 1 lam id η + (η - lam / 2)) hF hA₀ hA₁
    (fun η hη ↦ by
      have h1 := (mem_uIcc_abs_le hη).1
      have h2 : η ^ 2 ≤ t ^ 2 := by simpa [sq_abs] using mul_sq_le_of_abs_le h1
      calc |η ^ 2 / 2 + η| ≤ |η ^ 2 / 2| + |η| := abs_add_le _ _
        _ = η ^ 2 / 2 + |η| := by
            rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow, sq_abs]
        _ ≤ M₀ := by dsimp [M₀]; linarith)
    (fun η hη ↦ by
      have h1 := (mem_uIcc_abs_le hη).1
      have h3 : |η| ^ 3 ≤ |t| ^ 3 := by gcongr
      rw [abs_neg]
      have htri : |1 / 2 + η / 2 + η ^ 3 / 3| ≤ 1 / 2 + |η| / 2 + |η| ^ 3 / 3 := by
        calc _ ≤ |1 / 2 + η / 2| + |η ^ 3 / 3| := abs_add_le _ _
          _ ≤ (1 / 2 + |η| / 2) + |η| ^ 3 / 3 := by
              gcongr
              · exact (abs_add_le (1 / 2 : ℝ) (η / 2)).trans_eq (by
                  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_div,
                    abs_of_pos (by norm_num : (0 : ℝ) < 2)])
              · rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_pow]
      dsimp [K₁]; linarith)
    (fun η hη ↦ by
      have hrew : (highO2FrontPaper 1 lam id η + (η - lam / 2)) - (A₀ η + lam * A₁ η) =
          highO2FrontPaper 1 lam id η - (η ^ 2 / 2 - lam * (η / 2 + η ^ 3 / 3)) := by
        dsimp [A₀, A₁]; ring
      rw [hrew]; exact frontPaper_id_approx hlt hη)
  rw [highO2PaperH1_apply, ← hpoly, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
    mul_assoc 3]
  exact mul_le_mul_of_nonneg_left hbd (by norm_num)

/-- Small-`λ` `O(λ² t²)` asymptotic expansion of `highO2PaperH2` for `ψ₂ ≡ 1` (L889). -/
theorem highO2PaperH2_const_isBigO (t : ℝ) :
    (fun lam ↦ highO2PaperH2 lam (fun _ ↦ 1) t -
        ((1 / 2) * t ^ 2 * (1 + 1 / 3 * t) -
          t * (1 / 2 + 1 / 3 * t + 1 / 8 * t ^ 2) * lam * t)) =O[𝓝 (0 : ℝ)]
      (fun lam ↦ lam ^ 2 * t ^ 2) := by
  let P₀ : ℝ → ℝ := fun η ↦ η; let P₁ : ℝ → ℝ := fun η ↦ -(η + η ^ 2) / 2
  let M₀ := |t|; let K₁ := (1 + |t|) / 2; let Mψ := (1 : ℝ); let K_R := 1 / 2 + |t|
  refine isBigO_lam_sq_mul_t_sq_of_bound
    (C := |t| * (K₁ ^ 2 / 2 + (M₀ + K₁ + Mψ + K_R / 2) * K_R) + (K₁ + K_R) / 2) fun lam hlt ↦ ?_
  have hpoly : ∫ η in (0 : ℝ)..t, (((1 / 2) * (P₀ η) ^ 2 + (1 : ℝ) * P₀ η) +
      lam * ((P₀ η + 1) * P₁ η - P₀ η / 2)) =
      (1 / 2) * t ^ 2 * (1 + 1 / 3 * t) - t * (1 / 2 + 1 / 3 * t + 1 / 8 * t ^ 2) * lam * t := by
    have hsplit : (fun η ↦ ((1 / 2) * (P₀ η) ^ 2 + (1 : ℝ) * P₀ η) +
        lam * ((P₀ η + 1) * P₁ η - P₀ η / 2)) =
        fun η ↦ (1 - lam) * η + (1 / 2 - lam) * η ^ 2 + (-lam / 2) * η ^ 3 := by
      ext η; dsimp [P₀, P₁]; ring
    have hi1 : IntervalIntegrable (fun η : ℝ ↦ (1 - lam) * η) volume 0 t :=
      (by fun_prop : Continuous (fun η : ℝ ↦ (1 - lam) * η)).intervalIntegrable 0 t
    have hi2 : IntervalIntegrable (fun η : ℝ ↦ (1 / 2 - lam) * η ^ 2) volume 0 t :=
      (by fun_prop : Continuous (fun η : ℝ ↦ (1 / 2 - lam) * η ^ 2)).intervalIntegrable 0 t
    have hi3 : IntervalIntegrable (fun η : ℝ ↦ (-lam / 2) * η ^ 3) volume 0 t :=
      (by fun_prop : Continuous (fun η : ℝ ↦ (-lam / 2) * η ^ 3)).intervalIntegrable 0 t
    rw [hsplit, intervalIntegral.integral_add (hi1.add hi2) hi3,
      intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const_mul, integral_id,
      intervalIntegral.integral_const_mul, integral_pow,
      intervalIntegral.integral_const_mul, integral_pow]
    ring
  have hbd := quadPaper_approx_integral_le hlt (M₀ := M₀) (K₁ := K₁) (Mψ := Mψ) (K_R := K_R)
    (X := highO2FrontPaper 1 lam (fun _ ↦ 1)) (P₀ := P₀) (P₁ := P₁) (ψ₂ := fun _ ↦ 1)
    (by positivity) (by norm_num : (0 : ℝ) ≤ Mψ) (by positivity)
    (continuousOn_highO2FrontPaper continuousOn_const) continuousOn_id
    ((continuousOn_id.add (continuousOn_id.pow 2)).neg.div_const 2) continuousOn_const
    (fun η hη ↦ (mem_uIcc_abs_le hη).1)
    (fun η hη ↦ by
      have h1 := (mem_uIcc_abs_le hη).1
      change |-(η + η ^ 2) / 2| ≤ K₁ * |t|
      rw [neg_div, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have htri : |η + η ^ 2| ≤ (1 + |t|) * |t| := by
        calc |η + η ^ 2| ≤ |η| + |η ^ 2| := abs_add_le η (η ^ 2)
          _ = |η| + |η| ^ 2 := by rw [abs_pow]
          _ ≤ |t| + |t| ^ 2 := by gcongr
          _ = (1 + |t|) * |t| := by ring
      dsimp [K₁]; linarith)
    (fun _ _ ↦ by dsimp [Mψ]; norm_num)
    (fun η hη ↦ by
      have h := frontPaper_const_approx hlt hη
      rwa [show η - lam / 2 * (η + η ^ 2) = P₀ η + lam * P₁ η by dsimp [P₀, P₁]; ring] at h)
  rw [highO2PaperH2_apply, ← hpoly]; exact hbd

/-- Small-`λ` `O(λ² t²)` asymptotic expansion of `highO2PaperH2` for `ψ₂(t) = t` (L891). -/
theorem highO2PaperH2_id_isBigO (t : ℝ) :
    (fun lam ↦ highO2PaperH2 lam id t -
        ((t ^ 4 / 40) * (5 + t) -
          t ^ 2 * (1 / 4 + 1 / 16 * t + 1 / 15 * t ^ 2 + 1 / 36 * t ^ 3) * lam * t)) =O[𝓝 (0 : ℝ)]
      (fun lam ↦ lam ^ 2 * t ^ 2) := by
  let P₀ : ℝ → ℝ := fun η ↦ η ^ 2 / 2; let P₁ : ℝ → ℝ := fun η ↦ -(η / 2 + η ^ 3 / 3)
  let M₀ := t ^ 2 / 2; let K₁ := 1 / 2 + t ^ 2 / 3; let Mψ := |t|; let K_R := 1 / 2 + t ^ 2
  refine isBigO_lam_sq_mul_t_sq_of_bound
    (C := |t| * (K₁ ^ 2 / 2 + (M₀ + K₁ + Mψ + K_R / 2) * K_R) + (K₁ + K_R) / 2) fun lam hlt ↦ ?_
  have hpoly : ∫ η in (0 : ℝ)..t, (((1 / 2) * (P₀ η) ^ 2 + id η * P₀ η) +
      lam * ((P₀ η + id η) * P₁ η - P₀ η / 2)) =
      (t ^ 4 / 40) * (5 + t) -
        t ^ 2 * (1 / 4 + 1 / 16 * t + 1 / 15 * t ^ 2 + 1 / 36 * t ^ 3) * lam * t := by
    have hsplit : (fun η ↦ ((1 / 2) * (P₀ η) ^ 2 + id η * P₀ η) +
        lam * ((P₀ η + id η) * P₁ η - P₀ η / 2)) =
        fun η ↦ (-3 / 4 * lam) * η ^ 2 + ((1 / 2 - lam / 4) * η ^ 3 +
          ((1 / 8 - lam / 3) * η ^ 4 + (-lam / 6) * η ^ 5)) := by
      ext η; dsimp [P₀, P₁, id]; ring
    have hi2 : IntervalIntegrable (fun η : ℝ ↦ (-3 / 4 * lam) * η ^ 2) volume 0 t :=
      (by fun_prop : Continuous (fun η : ℝ ↦ (-3 / 4 * lam) * η ^ 2)).intervalIntegrable 0 t
    have hi3 : IntervalIntegrable (fun η : ℝ ↦ (1 / 2 - lam / 4) * η ^ 3) volume 0 t :=
      (by fun_prop : Continuous (fun η : ℝ ↦ (1 / 2 - lam / 4) * η ^ 3)).intervalIntegrable 0 t
    have hi4 : IntervalIntegrable (fun η : ℝ ↦ (1 / 8 - lam / 3) * η ^ 4) volume 0 t :=
      (by fun_prop : Continuous (fun η : ℝ ↦ (1 / 8 - lam / 3) * η ^ 4)).intervalIntegrable 0 t
    have hi5 : IntervalIntegrable (fun η : ℝ ↦ (-lam / 6) * η ^ 5) volume 0 t :=
      (by fun_prop : Continuous (fun η : ℝ ↦ (-lam / 6) * η ^ 5)).intervalIntegrable 0 t
    rw [hsplit, intervalIntegral.integral_add hi2 (hi3.add (hi4.add hi5)),
      intervalIntegral.integral_add hi3 (hi4.add hi5),
      intervalIntegral.integral_add hi4 hi5,
      intervalIntegral.integral_const_mul, integral_pow,
      intervalIntegral.integral_const_mul, integral_pow,
      intervalIntegral.integral_const_mul, integral_pow,
      intervalIntegral.integral_const_mul, integral_pow]
    ring
  have hbd := quadPaper_approx_integral_le hlt (M₀ := M₀) (K₁ := K₁) (Mψ := Mψ) (K_R := K_R)
    (by positivity) (by positivity) (by positivity)
    (continuousOn_highO2FrontPaper continuousOn_id)
    (continuousOn_id.pow 2 |>.div_const 2)
    ((continuousOn_id.div_const 2 |>.add (continuousOn_id.pow 3 |>.div_const 3)).neg)
    continuousOn_id
    (fun η hη ↦ by
      have h2 : η ^ 2 ≤ t ^ 2 := by simpa [sq_abs] using mul_sq_le_of_abs_le (mem_uIcc_abs_le hη).1
      change |η ^ 2 / 2| ≤ M₀
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow, sq_abs]
      dsimp [M₀]; linarith)
    (fun η hη ↦ by
      have h1 := (mem_uIcc_abs_le hη).1
      have h2 : η ^ 2 ≤ t ^ 2 := by simpa [sq_abs] using mul_sq_le_of_abs_le h1
      change |-(η / 2 + η ^ 3 / 3)| ≤ K₁ * |t|
      rw [show |-(η / 2 + η ^ 3 / 3)| = |η * (1 / 2 + η ^ 2 / 3)| by
        rw [abs_neg]; congr 1; ring, abs_mul]
      have hpos : |1 / 2 + η ^ 2 / 3| = 1 / 2 + η ^ 2 / 3 := abs_of_pos (by positivity)
      rw [hpos]
      calc |η| * (1 / 2 + η ^ 2 / 3) ≤ |t| * (1 / 2 + t ^ 2 / 3) := by gcongr
        _ = K₁ * |t| := by dsimp [K₁]; ring)
    (fun η hη ↦ (mem_uIcc_abs_le hη).1)
    (fun η hη ↦ by
      have h := frontPaper_id_approx hlt hη
      rwa [show η ^ 2 / 2 - lam * (η / 2 + η ^ 3 / 3) = P₀ η + lam * P₁ η by
        dsimp [P₀, P₁]; ring] at h)
  rw [highO2PaperH2_apply, ← hpoly]; exact hbd

/-- Small-`λ` `O(λ² t²)` asymptotic expansion of the exact zero-order phase integral
`highO2ExactC0` for `ψ₂ ≡ 1`. -/
theorem highO2ExactC0_const_isBigO (t : ℝ) :
    (fun lam ↦ highO2ExactC0 lam (fun _ ↦ 1) t -
        (t ^ 2 / 2 + (-1 / 2 * t + 1 / 3 * t ^ 2) * lam * t)) =O[𝓝 (0 : ℝ)]
      (fun lam ↦ lam ^ 2 * t ^ 2) := by
  let P₀ : ℝ → ℝ := fun η ↦ η; let P₁ : ℝ → ℝ := fun η ↦ η ^ 2 / 2 - η / 2
  let M₀ := |t|; let K₁ := (|t| + 1) / 2; let Mψ := (1 : ℝ); let K_R := 1 / 2 + 6 * |t|
  refine isBigO_lam_sq_mul_t_sq_of_bound
    (C := |t| * Mψ * K_R + (2 * M₀ + 1) * K₁ / 2 + K₁ ^ 2 / 2 +
      (M₀ + K₁ + 1 / 2 + K_R / 2) * K_R) fun lam hlt ↦ ?_
  have hpoly : ∫ η in (0 : ℝ)..t, ((1 : ℝ) * P₀ η +
      lam * ((1 / 2) * (P₀ η) ^ 2 + (1 : ℝ) * P₁ η - P₀ η / 2)) =
      t ^ 2 / 2 + (-1 / 2 * t + 1 / 3 * t ^ 2) * lam * t := by
    have hsplit : (fun η ↦ (1 : ℝ) * P₀ η +
        lam * ((1 / 2) * (P₀ η) ^ 2 + (1 : ℝ) * P₁ η - P₀ η / 2)) =
        fun η ↦ (1 - lam) * η + lam * η ^ 2 := by ext η; dsimp [P₀, P₁]; ring
    have hi1 : IntervalIntegrable (fun η : ℝ ↦ (1 - lam) * η) volume 0 t :=
      (by fun_prop : Continuous (fun η : ℝ ↦ (1 - lam) * η)).intervalIntegrable 0 t
    have hi2 : IntervalIntegrable (fun η : ℝ ↦ lam * η ^ 2) volume 0 t :=
      (by fun_prop : Continuous (fun η : ℝ ↦ lam * η ^ 2)).intervalIntegrable 0 t
    have hint_id : ∫ η in (0 : ℝ)..t, (1 - lam) * η = (1 - lam) * (t ^ 2 / 2) := by
      rw [intervalIntegral.integral_const_mul, integral_id]; ring
    have hint_sq : ∫ η in (0 : ℝ)..t, lam * η ^ 2 = lam * (t ^ 3 / 3) := by
      rw [intervalIntegral.integral_const_mul, integral_pow]; ring
    have hleft : ∫ η in (0 : ℝ)..t, ((1 - lam) * η + lam * η ^ 2) =
        (1 - lam) * (t ^ 2 / 2) + lam * (t ^ 3 / 3) := by
      rw [intervalIntegral.integral_add hi1 hi2, hint_id, hint_sq]
    change ∫ η in (0 : ℝ)..t, ((1 : ℝ) * P₀ η +
        lam * ((1 / 2) * (P₀ η) ^ 2 + (1 : ℝ) * P₁ η - P₀ η / 2)) = _
    rw [hsplit, hleft]
    ring
  have hbd := quadExact_approx_integral_le hlt (M₀ := M₀) (K₁ := K₁) (Mψ := Mψ) (K_R := K_R)
    (X := highO2Front 1 lam (fun _ ↦ 1)) (P₀ := P₀) (P₁ := P₁) (ψ₂ := fun _ ↦ 1)
    (by positivity) (by norm_num : (0 : ℝ) ≤ Mψ) (by positivity)
    (continuousOn_highO2Front continuousOn_const) continuousOn_id
    ((continuousOn_id.pow 2 |>.div_const 2).sub (continuousOn_id.div_const 2)) continuousOn_const
    (fun η hη ↦ (mem_uIcc_abs_le hη).1)
    (fun η hη ↦ by
      have h1 := (mem_uIcc_abs_le hη).1
      change |η ^ 2 / 2 - η / 2| ≤ K₁ * |t|
      have htri : |η ^ 2 / 2 - η / 2| ≤ (|t| + 1) / 2 * |t| := by
        calc |η ^ 2 / 2 - η / 2| ≤ |η ^ 2 / 2| + |η / 2| := abs_sub _ _
          _ = |η| ^ 2 / 2 + |η| / 2 := by
              rw [abs_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow]
          _ ≤ |t| ^ 2 / 2 + |t| / 2 := by gcongr
          _ = (|t| + 1) / 2 * |t| := by ring
      simpa [K₁] using htri)
    (fun _ _ ↦ by dsimp [Mψ]; norm_num)
    (fun η hη ↦ by
      have h := frontExact_const_approx hlt hη
      rwa [show η + lam * (η ^ 2 / 2 - η / 2) = P₀ η + lam * P₁ η by dsimp [P₀, P₁]] at h)
  rw [highO2ExactC0_apply, ← hpoly]; exact hbd

/-! ### 4. High-O₂ wavefront speed and uptake sensitivity (Section 4, L1019–1021) -/

private lemma mul_integral_exp_neg_eq (a t : ℝ) :
    a * ∫ η in (0 : ℝ)..t, Real.exp (-a * η) = 1 - Real.exp (-a * t) := by
  have hder : ∀ η ∈ uIcc (0 : ℝ) t,
      HasDerivAt (fun τ ↦ -Real.exp (-a * τ)) (a * Real.exp (-a * η)) η := fun η _ ↦ by
    have hl : HasDerivAt (fun τ : ℝ ↦ -a * τ) (-a) η :=
      ((hasDerivAt_id' η).const_mul (-a)).congr_deriv (by ring)
    exact (hl.exp.neg).congr_deriv (by ring)
  have hint : IntervalIntegrable (fun η ↦ a * Real.exp (-a * η)) volume 0 t :=
    (by fun_prop : Continuous (fun η ↦ a * Real.exp (-a * η))).intervalIntegrable 0 t
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint
  rw [intervalIntegral.integral_const_mul] at hftc
  have hr : -Real.exp (-a * t) - -Real.exp (-a * 0) = 1 - Real.exp (-a * t) := by
    rw [mul_zero, Real.exp_zero]; ring
  exact hftc.trans hr

/-- Exact wavefront velocity `d/dt x*(t) = k (ψ₂ - λ / 2) exp(k λ t)` for constant `Δψ = ψ₂`. -/
theorem hasDerivAt_highO2Front_const (k lam ψ₂ t : ℝ) :
    HasDerivAt (highO2Front k lam (fun _ ↦ ψ₂))
      (k * (ψ₂ - lam / 2) * Real.exp (k * lam * t)) t := by
  have hF := hasDerivAt_highO2CharF_time k lam (Δψ := fun _ ↦ ψ₂) continuous_const t 0
  have hcongr : (fun τ ↦ highO2CharF k lam (fun _ ↦ ψ₂) τ 0) = highO2Front k lam (fun _ ↦ ψ₂) :=
    funext fun τ ↦ (highO2Front_eq_highO2CharF_zero k lam (fun _ ↦ ψ₂) τ).symm
  rw [hcongr] at hF
  refine hF.congr_deriv ?_
  simp only [highO2CharF_apply, zero_mul, zero_add]
  have hint : (k * lam) * ∫ η in (0 : ℝ)..t, ψ₂ * Real.exp (-k * lam * η) =
      ψ₂ * (1 - Real.exp (-k * lam * t)) := by
    have hi : (∫ η in (0 : ℝ)..t, ψ₂ * Real.exp (-k * lam * η)) =
        ψ₂ * ∫ η in (0 : ℝ)..t, Real.exp (-(k * lam) * η) := by
      have hcongr2 : (fun η : ℝ ↦ ψ₂ * Real.exp (-k * lam * η)) =
          fun η ↦ ψ₂ * Real.exp (-(k * lam) * η) := by
        ext η; ring_nf
      rw [hcongr2, intervalIntegral.integral_const_mul]
    rw [hi, show (k * lam) * (ψ₂ * ∫ η in (0 : ℝ)..t, Real.exp (-(k * lam) * η)) =
        ψ₂ * ((k * lam) * ∫ η in (0 : ℝ)..t, Real.exp (-(k * lam) * η)) by ring,
      mul_integral_exp_neg_eq, show -(k * lam) * t = -k * lam * t by ring]
  have he : Real.exp (k * lam * t) * Real.exp (-k * lam * t) = 1 := by
    rw [← Real.exp_add, show k * lam * t + -k * lam * t = 0 by ring, Real.exp_zero]
  have hsplit : k * lam * ((1 / 2) * (1 - Real.exp (k * lam * t)) +
        k * Real.exp (k * lam * t) * ∫ η in (0 : ℝ)..t, ψ₂ * Real.exp (-k * lam * η)) +
      k * (ψ₂ - lam / 2) =
      (1 / 2) * k * lam * (1 - Real.exp (k * lam * t)) +
        k * Real.exp (k * lam * t) *
          ((k * lam) * ∫ η in (0 : ℝ)..t, ψ₂ * Real.exp (-k * lam * η)) +
        k * (ψ₂ - lam / 2) := by ring
  rw [hsplit, hint]
  linear_combination -k * ψ₂ * he

/-- Sensitivity of the exact high-O₂ wavefront speed with respect to uptake rate `λ`:
`∂/∂λ (dx*/dt) = (k / 2) exp(k λ t) (k t (2 ψ₂ - λ) - 1)`. -/
theorem hasDerivAt_highO2Front_const_speed_lam (k ψ₂ t lam : ℝ) :
    HasDerivAt (fun l ↦ k * (ψ₂ - l / 2) * Real.exp (k * l * t))
      ((k / 2) * Real.exp (k * lam * t) * (k * t * (2 * ψ₂ - lam) - 1)) lam := by
  have hlin : HasDerivAt (fun l ↦ k * (ψ₂ - l / 2)) (-k / 2) lam := by
    simpa using (((hasDerivAt_id' lam).div_const 2).const_sub ψ₂ |>.const_mul k).congr_deriv
      (by ring)
  have hexp : HasDerivAt (fun l ↦ Real.exp (k * l * t)) (k * t * Real.exp (k * lam * t)) lam :=
    (((hasDerivAt_id' lam).const_mul k).mul_const t).exp.congr_deriv (by ring)
  exact (hlin.mul hexp).congr_deriv (by ring)

/-- Sign-flip refutation of Section 4's claim that `λ` always slows a right-moving front in the
high-O₂ model: when `k > 0` and `2 ψ₂ > λ`, the wave is right-moving (`dx*/dt > 0`), yet the
uptake sensitivity `∂/∂λ (dx*/dt)` is negative for `k t (2 ψ₂ - λ) < 1` and strictly positive for
`k t (2 ψ₂ - λ) > 1`. -/
theorem highO2Front_const_speed_lam_sign_flip {k ψ₂ t lam : ℝ} (hk : 0 < k) (hψ : lam < 2 * ψ₂) :
    0 < deriv (highO2Front k lam (fun _ ↦ ψ₂)) t ∧
    (k * t * (2 * ψ₂ - lam) < 1 →
      deriv (fun l ↦ k * (ψ₂ - l / 2) * Real.exp (k * l * t)) lam < 0) ∧
    (1 < k * t * (2 * ψ₂ - lam) →
      0 < deriv (fun l ↦ k * (ψ₂ - l / 2) * Real.exp (k * l * t)) lam) := by
  have hfront : 0 < deriv (highO2Front k lam (fun _ ↦ ψ₂)) t := by
    rw [(hasDerivAt_highO2Front_const k lam ψ₂ t).deriv]
    have hsub : 0 < ψ₂ - lam / 2 := by linarith
    positivity
  have hder := (hasDerivAt_highO2Front_const_speed_lam k ψ₂ t lam).deriv
  have hpos : 0 < (k / 2) * Real.exp (k * lam * t) := by positivity
  rw [hder]
  exact ⟨hfront, fun hlt ↦ mul_neg_of_pos_of_neg hpos (sub_neg.mpr hlt),
    fun hgt ↦ mul_pos hpos (sub_pos.mpr hgt)⟩

/-- For the source-printed front speed `-(1/2) k λ exp(k λ t) + k ψ₂ exp(-k λ t)` (L1020), the
`λ`-derivative is strictly negative whenever `k > 0`, `λ ≥ 0`, `t ≥ 0`, `ψ₂ ≥ 0`, explaining how
the typo in `eq:ex2_3` produced Section 4's unconditional slowing-down statement. -/
theorem highO2FrontPaper_speed_lam_neg {k ψ₂ t lam : ℝ} (hk : 0 < k) (hlam : 0 ≤ lam)
    (ht : 0 ≤ t) (hψ : 0 ≤ ψ₂) :
    deriv (fun l ↦ -(1 / 2) * k * l * Real.exp (k * l * t) + k * ψ₂ * Real.exp (-k * l * t)) lam <
      0 := by
  have h1 : HasDerivAt (fun l ↦ -(1 / 2) * k * l) (-(1 / 2) * k) lam := by
    simpa using ((hasDerivAt_id' lam).const_mul (-(1 / 2) * k))
  have he1 : HasDerivAt (fun l ↦ Real.exp (k * l * t)) (k * t * Real.exp (k * lam * t)) lam :=
    (((hasDerivAt_id' lam).const_mul k).mul_const t).exp.congr_deriv (by ring)
  have he2 : HasDerivAt (fun l ↦ Real.exp (-k * l * t)) (-k * t * Real.exp (-k * lam * t)) lam :=
    (((hasDerivAt_id' lam).const_mul (-k)).mul_const t).exp.congr_deriv (by ring)
  have htot : HasDerivAt
      (fun l ↦ -(1 / 2) * k * l * Real.exp (k * l * t) + k * ψ₂ * Real.exp (-k * l * t))
      (-((1 / 2) * k * (1 + k * lam * t) * Real.exp (k * lam * t) +
        k ^ 2 * t * ψ₂ * Real.exp (-k * lam * t))) lam :=
    ((h1.mul he1).add (he2.const_mul (k * ψ₂))).congr_deriv (by ring)
  rw [htot.deriv]
  have hp1 : 0 < (1 / 2) * k * (1 + k * lam * t) * Real.exp (k * lam * t) := by positivity
  have hp2 : 0 ≤ k ^ 2 * t * ψ₂ * Real.exp (-k * lam * t) := by positivity
  linarith

end Papers.arxiv_2210_14217
