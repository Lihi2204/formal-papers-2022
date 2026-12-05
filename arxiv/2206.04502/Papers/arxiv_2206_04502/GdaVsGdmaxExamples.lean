module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asuman Ozdaglar, Sarath Pattathil, Jiawei
   Zhang, Kaiqing Zhang, "What is a Good Metric to Study Generalization of Minimax Learners?",
   arXiv:2206.04502 (v1), https://arxiv.org/abs/2206.04502. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_04502.Defs
public import Papers.arxiv_2206_04502.PrimalGapBounds
public import Papers.arxiv_2206_04502.AnalyticalExample
public import Papers.arxiv_2206_04502.GdaVsGdmax

/-!
# Comparison of GDA and GDMax: Concrete Examples

Formalizes `Example \ref{example2}` (`Comparison_GDA_GDMax.tex:68-79`) under both its literal
`-θ² / (2n)` formula and its intended `-θ² / (2n²)` scaling, together with the one-step GDA vs.
GDMax comparison on `Example \ref{example:main_ex}` (`Comparison_GDA_GDMax.tex:91`), under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `ex2Sign`, `ex2BoolMeasure`: symmetric Rademacher distribution over `Bool` (`±1`).
* `ex2ObjLiteral`, `ex2ObjRepaired`: literal (`-θ² / (2n)`) and repaired (`-θ² / (2n²)`)
  objectives of `Example \ref{example2}`.
* `ex2_literal_genErr_eq`, `ex2_repaired_genErr_eq`: exact calculations showing `ζ_{gen}^P = 1/(2n)`
  literally versus constant `ζ_{gen}^P = 1/2` and `IsGDMaxIter` attainment under `-θ² / (2n²)`.
* `gdaStep_exRisk_one_step`, `gdmax_exRisk_pop_risk_gap_ge`: GDA reaches `w¹ = 1` (`0` gap) in
  one step while GDMax reaches `exEmpMinimizer` (`≥ 0.02` gap) on `Example \ref{example:main_ex}`.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace Papers.arxiv_2206_04502

section LocalHelpers

private lemma isConvexProj_Icc_real' {a b : ℝ} (hab : a ≤ b) :
    TauCeti.IsConvexProj (Set.Icc a b) (fun x : ℝ ↦ max a (min b x)) := by
  rw [TauCeti.isConvexProj_iff]; intro z
  refine ⟨⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩, fun y hy ↦ ?_⟩
  simp only [RCLike.inner_apply, conj_trivial]; rcases lt_or_ge z a with h | h
  · rw [min_eq_right (h.le.trans hab), max_eq_left h.le]; nlinarith [hy.1]
  rcases le_or_gt z b with h' | h'
  · rw [min_eq_right h', max_eq_right h, sub_self, mul_zero]
  · rw [min_eq_left h'.le, max_eq_right hab]; nlinarith [hy.2]

/-- Symmetric Rademacher sign `±1` for `Example \ref{example2}`. -/
def ex2Sign (b : Bool) : ℝ := if b then 1 else -1

@[simp]
theorem ex2Sign_true : ex2Sign true = 1 := by unfold ex2Sign; rfl

@[simp]
theorem ex2Sign_false : ex2Sign false = -1 := by unfold ex2Sign; rfl

/-- Uniform distribution on `Bool` (`{±1}` via `ex2Sign`). -/
def ex2BoolMeasure : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac true + (2 : ℝ≥0∞)⁻¹ • Measure.dirac false

theorem isProb_ex2BoolMeasure : IsProbabilityMeasure ex2BoolMeasure :=
  ⟨by simp [ex2BoolMeasure, ENNReal.inv_two_add_inv_two]⟩

private lemma ex2BoolMeasure_singleton (b : Bool) : ex2BoolMeasure {b} = (2 : ℝ≥0∞)⁻¹ := by
  cases b <;> simp [ex2BoolMeasure]

private lemma integral_ex2BoolMeasure (g : Bool → ℝ) :
    ∫ z, g z ∂ex2BoolMeasure = (g true + g false) / 2 := by
  have := isProb_ex2BoolMeasure
  rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
  simp [Measure.real_def, ex2BoolMeasure_singleton]; ring

private lemma integral_pi_ex2BoolMeasure {n : ℕ} (g : (Fin n → Bool) → ℝ) :
    ∫ S, g S ∂(Measure.pi fun _ : Fin n ↦ ex2BoolMeasure) = (∑ S, g S) / (2 : ℝ) ^ n := by
  have := isProb_ex2BoolMeasure; rw [integral_fintype Integrable.of_finite]
  simp_rw [Measure.real_def, show ∀ S : Fin n → Bool, ({S} : Set (Fin n → Bool)) =
    univ.pi fun i ↦ {S i} from fun S ↦ by ext T; simp [funext_iff], Measure.pi_pi,
    ex2BoolMeasure_singleton]; simp [div_eq_inv_mul, Finset.mul_sum]

private def sumEx2Sign {n : ℕ} (S : Fin n → Bool) : ℝ := ∑ i : Fin n, ex2Sign (S i)

private lemma sum_sq_sumEx2Sign (n : ℕ) :
    ∑ S : Fin n → Bool, (sumEx2Sign S) ^ 2 = (n : ℝ) * (2 : ℝ) ^ n := by
  induction n with
  | zero => simp [sumEx2Sign]
  | succ m ih =>
    have hs : ∑ S : Fin (m + 1) → Bool, (sumEx2Sign S) ^ 2 =
        ∑ T : Fin m → Bool, ((1 + sumEx2Sign T) ^ 2 + (-1 + sumEx2Sign T) ^ 2) := by
      rw [Fintype.sum_equiv ⟨fun S ↦ (S 0, fun i ↦ S i.succ), fun p ↦ Fin.cons p.1 p.2,
        fun _ ↦ funext (Fin.cases rfl fun _ ↦ rfl), fun _ ↦ rfl⟩ _ (fun p ↦ (ex2Sign p.1 +
        sumEx2Sign p.2) ^ 2) fun S ↦ by simp [sumEx2Sign, Fin.sum_univ_succ]; rfl,
        Fintype.sum_prod_type_right]; simp
    rw [hs]; simp_rw [show ∀ x : ℝ, (1 + x) ^ 2 + (-1 + x) ^ 2 = 2 * x ^ 2 + 2 by intro; ring,
      Finset.sum_add_distrib, ← Finset.mul_sum, ih]
    simp [pow_succ']; ring

end LocalHelpers

/-! ### `Example \ref{example2}` (`Comparison_GDA_GDMax.tex:68-79`) -/

section Example2

/-- Literal formula written in `Comparison_GDA_GDMax.tex:71`:
`f_lit(w, θ; z) = (w / n^2 - z) * θ - θ^2 / (2 * n)` (for `z = ex2Sign b / √n`). -/
def ex2ObjLiteral (n : ℕ) (w θ : ℝ) (b : Bool) : ℝ :=
  (w / (n : ℝ) ^ 2 - ex2Sign b / Real.sqrt n) * θ - θ ^ 2 / (2 * (n : ℝ))

/-- Repaired formula intended in `Comparison_GDA_GDMax.tex:74-78`:
`f(w, θ; z) = (w / n^2 - z) * θ - θ^2 / (2 * n^2)` (giving `r(w) = w^2 / (2 * n^2)` and
`ζ_{gen}^P(GDMax) = 1 / 2`). -/
def ex2ObjRepaired (n : ℕ) (w θ : ℝ) (b : Bool) : ℝ :=
  (w / (n : ℝ) ^ 2 - ex2Sign b / Real.sqrt n) * θ - θ ^ 2 / (2 * (n : ℝ) ^ 2)

private lemma sSup_quad_sub_eq {a c : ℝ} (hc : 0 < c) :
    sSup ((fun θ : ℝ ↦ a * θ - c * θ ^ 2) '' Set.univ) = a ^ 2 / (4 * c) := by
  refine IsGreatest.csSup_eq ⟨⟨a / (2 * c), mem_univ _, by field_simp [hc.ne']; ring⟩, ?_⟩
  rintro _ ⟨θ, _, rfl⟩
  rw [le_div_iff₀ (by positivity)]; nlinarith [sq_nonneg (2 * c * θ - a)]

private lemma empMaxSet_quad_sub_eq {Hw : Type*} {n : ℕ} {f : Hw → ℝ → Bool → ℝ}
    {S : Fin n → Bool} {w : Hw} {a c : ℝ} (hc : 0 < c)
    (hemp : ∀ θ : ℝ, empRisk f S w θ = a * θ - c * θ ^ 2) :
    empMaxSet f Set.univ S w = {a / (2 * c)} := by
  ext θ; simp only [mem_empMaxSet_iff, mem_univ, true_and, mem_singleton_iff]
  constructor
  · intro h
    have h0 := h (mem_univ (a / (2 * c)))
    simp only [hemp, Set.mem_ofPred_eq] at h0
    have hsq : (2 * c * θ - a) ^ 2 ≤ 0 := by
      have : (2 * c * θ - a) ^ 2 =
          4 * c * ((a * (a / (2 * c)) - c * (a / (2 * c)) ^ 2) - (a * θ - c * θ ^ 2)) := by
        field_simp [hc.ne']; ring
      nlinarith [hc]
    have hzero : 2 * c * θ - a = 0 := sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
    field_simp [hc.ne']; linarith
  · rintro rfl θ' _
    simp only [hemp, Set.mem_ofPred_eq]
    have hdiff : (a * (a / (2 * c)) - c * (a / (2 * c)) ^ 2) - (a * θ' - c * θ' ^ 2) =
        (2 * c * θ' - a) ^ 2 / (4 * c) := by
      field_simp [hc.ne']; ring
    have hnn : 0 ≤ (2 * c * θ' - a) ^ 2 / (4 * c) := div_nonneg (sq_nonneg _) (by positivity)
    linarith

/-- On `ex2ObjLiteral` (the literal `-θ² / (2n)` of `Comparison_GDA_GDMax.tex:71`), the empirical
minimizer `w_S = n² m_S` achieves `r_S(w_S) = 0`, yet `ζ_{gen}^P = 1 / (2n)` (vanishing as
`n → ∞`). -/
theorem ex2_literal_genErr_eq {n : ℕ} (hn : 1 ≤ n) :
    let W := Set.Icc (-(n : ℝ) * Real.sqrt n) ((n : ℝ) * Real.sqrt n)
    let wS (S : Fin n → Bool) := (n : ℝ) * ∑ i : Fin n, ex2Sign (S i) / Real.sqrt n
    (∀ S, wS S ∈ W) ∧
    (∀ S, primalEmpRisk (ex2ObjLiteral n) Set.univ S (wS S) = 0 ∧
      sInf (primalEmpRisk (ex2ObjLiteral n) Set.univ S '' W) = 0) ∧
    genErrPrimalRisk (ex2ObjLiteral n) ex2BoolMeasure Set.univ (Measure.dirac ())
      (fun S _ ↦ (wS S, 0)) = 1 / (2 * (n : ℝ)) := by
  intro W wS
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm_sq : (n : ℝ) = Real.sqrt n * Real.sqrt n := (Real.mul_self_sqrt hn_pos.le).symm
  have hwS_eq (S : Fin n → Bool) :
      wS S = (n : ℝ) ^ 2 * (sumEx2Sign S / ((n : ℝ) * Real.sqrt n)) := by
    dsimp [wS, sumEx2Sign]; rw [← Finset.sum_div]
    field_simp [hn_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne']
  have hwS_mem (S : Fin n → Bool) : wS S ∈ W := by
    have hsum : |sumEx2Sign S| ≤ (n : ℝ) := (Finset.abs_sum_le_sum_abs _ _).trans (by
      simp [show ∀ i : Fin n, |ex2Sign (S i)| = 1 from fun i ↦ by cases S i <;> norm_num])
    have hws_abs : |wS S| ≤ (n : ℝ) * Real.sqrt n := by
      rw [hwS_eq, abs_mul, abs_div, abs_of_pos (sq_pos_of_pos hn_pos),
        abs_of_pos (mul_pos hn_pos (Real.sqrt_pos.mpr hn_pos))]
      calc (n : ℝ) ^ 2 * (|sumEx2Sign S| / ((n : ℝ) * Real.sqrt n))
          ≤ (n : ℝ) ^ 2 * ((n : ℝ) / ((n : ℝ) * Real.sqrt n)) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsum (by positivity))
              (sq_nonneg _)
        _ = (n : ℝ) * Real.sqrt n := by
            nth_rw 2 [hm_sq]; field_simp [(Real.sqrt_pos.mpr hn_pos).ne']
    exact abs_le.mp hws_abs |> fun h ↦ by simpa only [W, Set.mem_Icc, neg_mul] using h
  have hpop (w : ℝ) : primalPopRisk (ex2ObjLiteral n) ex2BoolMeasure Set.univ w =
      w ^ 2 / (2 * (n : ℝ) ^ 3) := by
    rw [primalPopRisk_def]
    simp_rw [popRisk_def, integral_ex2BoolMeasure, ex2ObjLiteral]
    have heq : (fun θ : ℝ ↦ ((w / (n : ℝ) ^ 2 - ex2Sign true / Real.sqrt n) * θ -
          θ ^ 2 / (2 * (n : ℝ)) + ((w / (n : ℝ) ^ 2 - ex2Sign false / Real.sqrt n) * θ -
          θ ^ 2 / (2 * (n : ℝ)))) / 2) =
        fun θ ↦ (w / (n : ℝ) ^ 2) * θ - (1 / (2 * (n : ℝ))) * θ ^ 2 :=
      funext fun θ ↦ by simp; ring
    rw [heq, sSup_quad_sub_eq (by positivity)]; field_simp [hn_pos.ne']; ring
  have hemp (S : Fin n → Bool) (w : ℝ) : primalEmpRisk (ex2ObjLiteral n) Set.univ S w =
      ((n : ℝ) / 2) * (w / (n : ℝ) ^ 2 - sumEx2Sign S / ((n : ℝ) * Real.sqrt n)) ^ 2 := by
    rw [primalEmpRisk_def]
    have heq : (fun θ : ℝ ↦ empRisk (ex2ObjLiteral n) S w θ) =
        fun θ ↦ (w / (n : ℝ) ^ 2 - sumEx2Sign S / ((n : ℝ) * Real.sqrt n)) * θ -
          (1 / (2 * (n : ℝ))) * θ ^ 2 := funext fun θ ↦ by
      simp only [empRisk_def, ex2ObjLiteral, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul, sub_mul,
        ← Finset.sum_div, sumEx2Sign]
      field_simp [hn_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne']
    rw [heq, sSup_quad_sub_eq (by positivity)]; field_simp [hn_pos.ne']; ring
  refine ⟨hwS_mem, fun S ↦ ⟨?_, ?_⟩, ?_⟩
  · rw [hemp, hwS_eq]; field_simp [hn_pos.ne']; ring
  · refine IsLeast.csInf_eq ⟨⟨wS S, hwS_mem S, by rw [hemp, hwS_eq]; field_simp [hn_pos.ne']; ring⟩,
      ?_⟩
    rintro _ ⟨w, _, rfl⟩; rw [hemp]; positivity
  · rw [genErrPrimalRisk_def]
    simp_rw [integral_dirac, hpop, hemp, hwS_eq, integral_pi_ex2BoolMeasure]
    have hsimp (S : Fin n → Bool) :
        ((n : ℝ) ^ 2 * (sumEx2Sign S / ((n : ℝ) * Real.sqrt n))) ^ 2 / (2 * (n : ℝ) ^ 3) -
          (n : ℝ) / 2 * ((n : ℝ) ^ 2 * (sumEx2Sign S / ((n : ℝ) * Real.sqrt n)) / (n : ℝ) ^ 2 -
            sumEx2Sign S / ((n : ℝ) * Real.sqrt n)) ^ 2 =
        (sumEx2Sign S) ^ 2 / (2 * (n : ℝ) ^ 2) := by
      field_simp [hn_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne']; rw [Real.sq_sqrt hn_pos.le]; ring
    simp_rw [hsimp, ← Finset.sum_div, sum_sq_sumEx2Sign]
    field_simp [hn_pos.ne']

/-- On `ex2ObjRepaired` (the repaired `-θ² / (2n²)` of `Comparison_GDA_GDMax.tex:74-78`),
2 steps of `IsGDMaxIter` from `(0, 0)` (or 1 step from `(0, θ_S^*(0))`) hit `w_S = n² m_S`,
giving `r_S(w) = (n² / 2)(w / n² - m_S)²`, `r(w) = w² / (2n²)`, `min_W r = 0`, and constant
generalization error `ζ_{gen}^P = 1 / 2`. -/
theorem ex2_repaired_genErr_eq {n : ℕ} (hn : 1 ≤ n) :
    let W := Set.Icc (-(n : ℝ) * Real.sqrt n) ((n : ℝ) * Real.sqrt n)
    let gw : ℝ → ℝ → Bool → ℝ := fun _ θ _ ↦ θ / (n : ℝ) ^ 2
    let P := fun x : ℝ ↦ max (-(n : ℝ) * Real.sqrt n) (min ((n : ℝ) * Real.sqrt n) x)
    let wS (S : Fin n → Bool) := (n : ℝ) * ∑ i : Fin n, ex2Sign (S i) / Real.sqrt n
    (∀ w, primalPopRisk (ex2ObjRepaired n) ex2BoolMeasure Set.univ w = w ^ 2 / (2 * (n : ℝ) ^ 2)) ∧
    sInf (primalPopRisk (ex2ObjRepaired n) ex2BoolMeasure Set.univ '' W) = 0 ∧
    (∀ S w, primalEmpRisk (ex2ObjRepaired n) Set.univ S w =
      ((n : ℝ) ^ 2 / 2) * (w / (n : ℝ) ^ 2 - (∑ i : Fin n, ex2Sign (S i) / Real.sqrt n) / n) ^ 2) ∧
    (∀ S, ∃ u : ℕ → ℝ × ℝ,
      IsGDMaxIter (ex2ObjRepaired n) P Set.univ gw S (fun _ ↦ (n : ℝ) ^ 2) (0, 0) u ∧
      (u 2).1 = wS S) ∧
    genErrPrimalRisk (ex2ObjRepaired n) ex2BoolMeasure Set.univ (Measure.dirac ())
      (fun S _ ↦ (wS S, 0)) = 1 / 2 := by
  intro W gw P wS
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpop (w : ℝ) : primalPopRisk (ex2ObjRepaired n) ex2BoolMeasure Set.univ w =
      w ^ 2 / (2 * (n : ℝ) ^ 2) := by
    rw [primalPopRisk_def]; simp_rw [popRisk_def, integral_ex2BoolMeasure, ex2ObjRepaired]
    have heq : (fun θ : ℝ ↦ ((w / (n : ℝ) ^ 2 - ex2Sign true / Real.sqrt n) * θ -
        θ ^ 2 / (2 * (n : ℝ) ^ 2) + ((w / (n : ℝ) ^ 2 - ex2Sign false / Real.sqrt n) * θ -
        θ ^ 2 / (2 * (n : ℝ) ^ 2))) / 2) =
        fun θ ↦ (w / (n : ℝ) ^ 2) * θ - (1 / (2 * (n : ℝ) ^ 2)) * θ ^ 2 :=
      funext fun θ ↦ by simp; ring
    rw [heq, sSup_quad_sub_eq (by positivity)]; field_simp [hn_pos.ne']; ring
  have hemp (S : Fin n → Bool) (w : ℝ) : primalEmpRisk (ex2ObjRepaired n) Set.univ S w =
      ((n : ℝ) ^ 2 / 2) * (w / (n : ℝ) ^ 2 - sumEx2Sign S / ((n : ℝ) * Real.sqrt n)) ^ 2 := by
    rw [primalEmpRisk_def]
    have heq : (fun θ : ℝ ↦ empRisk (ex2ObjRepaired n) S w θ) =
        fun θ ↦ (w / (n : ℝ) ^ 2 - sumEx2Sign S / ((n : ℝ) * Real.sqrt n)) * θ -
          (1 / (2 * (n : ℝ) ^ 2)) * θ ^ 2 := funext fun θ ↦ by
      simp only [empRisk_def, ex2ObjRepaired, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul, sub_mul,
        ← Finset.sum_div, sumEx2Sign]
      field_simp [hn_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne']
    rw [heq, sSup_quad_sub_eq (by positivity)]; field_simp [hn_pos.ne']; ring
  have hwS_eq (S : Fin n → Bool) :
      wS S = (n : ℝ) ^ 2 * (sumEx2Sign S / ((n : ℝ) * Real.sqrt n)) := by
    dsimp [wS, sumEx2Sign]; rw [← Finset.sum_div]
    field_simp [hn_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne']
  have hwS_mem (S : Fin n → Bool) : wS S ∈ W := by
    have hsum : |sumEx2Sign S| ≤ (n : ℝ) := (Finset.abs_sum_le_sum_abs _ _).trans (by
      simp [show ∀ i : Fin n, |ex2Sign (S i)| = 1 from fun i ↦ by cases S i <;> norm_num])
    have hws_abs : |wS S| ≤ (n : ℝ) * Real.sqrt n := by
      rw [hwS_eq, abs_mul, abs_div, abs_of_pos (sq_pos_of_pos hn_pos),
        abs_of_pos (mul_pos hn_pos (Real.sqrt_pos.mpr hn_pos))]
      calc (n : ℝ) ^ 2 * (|sumEx2Sign S| / ((n : ℝ) * Real.sqrt n))
          ≤ (n : ℝ) ^ 2 * ((n : ℝ) / ((n : ℝ) * Real.sqrt n)) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsum (by positivity))
              (sq_nonneg _)
        _ = (n : ℝ) * Real.sqrt n := by
            nth_rw 2 [(Real.mul_self_sqrt hn_pos.le).symm]
            field_simp [(Real.sqrt_pos.mpr hn_pos).ne']
    exact abs_le.mp hws_abs |> fun h ↦ by simpa only [W, Set.mem_Icc, neg_mul] using h
  have h0_mem : (0 : ℝ) ∈ W :=
    ⟨mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg n)) (Real.sqrt_nonneg n),
      mul_nonneg (Nat.cast_nonneg n) (Real.sqrt_nonneg n)⟩
  have hInf : sInf (primalPopRisk (ex2ObjRepaired n) ex2BoolMeasure Set.univ '' W) = 0 := by
    refine IsLeast.csInf_eq ⟨⟨0, h0_mem, by rw [hpop]; norm_num⟩, ?_⟩
    rintro _ ⟨w, _, rfl⟩; rw [hpop]; positivity
  refine ⟨hpop, hInf, fun S w ↦ ?_, fun S ↦ ?_, ?_⟩
  · rw [hemp, show (∑ i : Fin n, ex2Sign (S i) / Real.sqrt n) / n =
      sumEx2Sign S / ((n : ℝ) * Real.sqrt n) by
        simp [sumEx2Sign, ← Finset.sum_div, div_div, mul_comm]]
  · let mS := sumEx2Sign S / ((n : ℝ) * Real.sqrt n)
    let θ₁ := -(n : ℝ) ^ 2 * mS
    let u : ℕ → ℝ × ℝ := fun t ↦ if t = 0 then (0, 0) else if t = 1 then (0, θ₁) else (wS S, 0)
    have hmax (w : ℝ) : empMaxSet (ex2ObjRepaired n) Set.univ S w =
        {(n : ℝ) ^ 2 * (w / (n : ℝ) ^ 2 - mS)} := by
      have heq := empMaxSet_quad_sub_eq (f := ex2ObjRepaired n) (S := S) (w := w)
        (a := w / (n : ℝ) ^ 2 - mS) (c := 1 / (2 * (n : ℝ) ^ 2)) (by positivity) fun θ ↦ by
          simp only [empRisk_def, ex2ObjRepaired, Finset.sum_sub_distrib, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_mul, sub_mul,
            ← Finset.sum_div, sumEx2Sign, mS]
          field_simp [hn_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne']
      rw [heq]; congr 2; field_simp [hn_pos.ne']
    have hP_proj := isConvexProj_Icc_real' (h0_mem.1.trans h0_mem.2)
    refine ⟨u, isGDMaxIter_iff.mpr ⟨rfl, fun t ↦ ?_⟩, rfl⟩
    have hgw (w θ : ℝ) : empGradW gw S w θ = θ / (n : ℝ) ^ 2 := by
      simp [empGradW_apply, gw, hn_pos.ne']
    have hu0 : u 0 = (0, 0) := rfl
    have hu1 : u 1 = (0, θ₁) := rfl
    have hu_ge (m : ℕ) (hm : 2 ≤ m) : u m = (wS S, 0) := by
      dsimp only [u]; split_ifs <;> first | rfl | omega
    rcases t with _ | _ | k
    · refine ⟨?_, ?_⟩
      · rw [hu1, hu0, hgw, zero_div, smul_zero, sub_zero]
        exact (hP_proj.eq_of_mem h0_mem).symm
      · simp [u, hmax, θ₁]
    · refine ⟨?_, ?_⟩
      · have hstep : (0 : ℝ) - (n : ℝ) ^ 2 * (θ₁ / (n : ℝ) ^ 2) = wS S := by
          dsimp [θ₁, mS]; rw [hwS_eq]; field_simp [hn_pos.ne']; ring
        rw [hu_ge 2 le_rfl, hu1, hgw, smul_eq_mul, hstep]
        exact (hP_proj.eq_of_mem (hwS_mem S)).symm
      · simp [u, hmax, hwS_eq, mS, hn_pos.ne']
    · refine ⟨?_, ?_⟩
      · rw [hu_ge (k + 3) (by omega), hu_ge (k + 2) (by omega), hgw, zero_div, smul_zero, sub_zero]
        exact (hP_proj.eq_of_mem (hwS_mem S)).symm
      · simp [u, hmax, hwS_eq, mS, hn_pos.ne']
  · rw [genErrPrimalRisk_def]
    simp_rw [integral_dirac, hpop, hemp, hwS_eq, integral_pi_ex2BoolMeasure]
    have hsimp (S : Fin n → Bool) :
        ((n : ℝ) ^ 2 * (sumEx2Sign S / ((n : ℝ) * Real.sqrt n))) ^ 2 / (2 * (n : ℝ) ^ 2) -
          (n : ℝ) ^ 2 / 2 * ((n : ℝ) ^ 2 * (sumEx2Sign S / ((n : ℝ) * Real.sqrt n)) / (n : ℝ) ^ 2 -
            sumEx2Sign S / ((n : ℝ) * Real.sqrt n)) ^ 2 =
        (sumEx2Sign S) ^ 2 / (2 * (n : ℝ)) := by
      field_simp [hn_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne']; rw [Real.sq_sqrt hn_pos.le]; ring
    simp_rw [hsimp, ← Finset.sum_div, sum_sq_sumEx2Sign]
    field_simp [hn_pos.ne']

end Example2

/-! ### Comparison of GDA and GDMax on `Example \ref{example:main_ex}` -/

section MainExComparison

/-- On `Example \ref{example:main_ex}` (`Comparison_GDA_GDMax.tex:91`), `1` step of GDA from
`(0, 0)` with primal stepsize `1` reaches `w^1 = 1 = w^*`, attaining zero population primal gap. -/
theorem gdaStep_exRisk_one_step {n : ℕ} (hn : 1 ≤ n) {lam : ℝ} (hlam : 0 ≤ lam) (S : Fin n → ℝ)
    (β₀ : ℝ) :
    let Pw : ℝ → ℝ := fun x ↦ max 0 (min 1 x)
    let Pθ : ℝ → ℝ := fun x ↦ max (-lam * n) (min (lam * n) x)
    let gw (w θ z : ℝ) : ℝ := w - (θ ^ 2 / (2 * (n : ℝ) ^ 2) - z * θ + 1)
    let gθ (w θ z : ℝ) : ℝ := -(w * (θ / (n : ℝ) ^ 2 - z))
    let u₁ := gdaStep Pw Pθ (empGradW gw S) (empGradθ gθ S) 1 β₀ (0, 0)
    u₁.1 = 1 ∧ popPrimalGap (exRisk n) (truncGaussMeasure n lam) exW (exTheta n lam) u₁.1 = 0 := by
  intro Pw Pθ gw gθ u₁
  have hw1 : u₁.1 = 1 := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    simp [u₁, gdaStep_fst, empGradW_apply, gw, Pw, hn_pos.ne']
  refine ⟨hw1, ?_⟩
  rw [hw1, popPrimalGap_def, primalPopRisk_exRisk hn hlam (by rw [exW_def]; norm_num),
    sInf_primalPopRisk_exRisk hn hlam]; norm_num

/-- On `Example \ref{example:main_ex}` (`Comparison_GDA_GDMax.tex:91`), `1` step of GDMax with
stepsize `1` from `(w₀, θ₀)` where `θ₀` maximizes `r_S(w, ·)` for all `w ∈ (0, 1]` hits
`w^1 = exEmpMinimizer lam S` (and `IsGDMaxIter` from `(0, 0)` with `α ≡ 1` hits it at `t = 2`),
yielding expected population risk gap `≥ 0.02` (`> 0.005`) for `n ≥ 2` and `lam ≥ 6`. -/
theorem gdmax_exRisk_pop_risk_gap_ge {n : ℕ} (hn : 2 ≤ n) {lam : ℝ} (hlam : 6 ≤ lam) :
    let Pw : ℝ → ℝ := fun x ↦ max 0 (min 1 x)
    let gw (w θ z : ℝ) : ℝ := w - (θ ^ 2 / (2 * (n : ℝ) ^ 2) - z * θ + 1)
    let wGDMax (S : Fin n → ℝ) (w₀ : ℝ) : ℝ :=
      let θ₀ := max (-lam * n) (min (lam * n) (n * ∑ i : Fin n, S i))
      Pw (w₀ - 1 * empGradW gw S w₀ θ₀)
    (∀ (S : Fin n → ℝ) w₀, wGDMax S w₀ = exEmpMinimizer lam S) ∧
    (∀ (S : Fin n → ℝ), ∃ u : ℕ → ℝ × ℝ,
      IsGDMaxIter (exRisk n) Pw (exTheta n lam) gw S (fun _ ↦ 1) (0, 0) u ∧
      (u 2).1 = exEmpMinimizer lam S) ∧
    (∀ w₀ : ℝ, (0.02 : ℝ) ≤
      ∫ S, (primalPopRisk (exRisk n) (truncGaussMeasure n lam) (exTheta n lam) (wGDMax S w₀) -
        sInf (primalPopRisk (exRisk n) (truncGaussMeasure n lam) (exTheta n lam) '' exW))
        ∂(Measure.pi fun _ : Fin n ↦ truncGaussMeasure n lam)) := by
  intro Pw gw wGDMax
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hstep_eq (S : Fin n → ℝ) (w₀ : ℝ) : wGDMax S w₀ = exEmpMinimizer lam S := by
    dsimp only [wGDMax]
    set s := ∑ i : Fin n, S i
    set θ₀ := max (-lam * n) (min (lam * n) (n * s))
    have hgrad : w₀ - 1 * empGradW gw S w₀ θ₀ = θ₀ ^ 2 / (2 * (n : ℝ) ^ 2) - (s / n) * θ₀ + 1 := by
      simp only [empGradW_apply, gw, smul_eq_mul, one_mul, Finset.sum_sub_distrib,
        Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.sum_mul, inv_eq_one_div, s]
      field_simp [hn_pos.ne']; ring
    rw [hgrad, exEmpMinimizer_def]
    split_ifs with hs
    · have hθ_eq : θ₀ = n * s := by
        have habs : |n * s| ≤ lam * n := by
          rw [abs_mul, abs_of_pos hn_pos]; nlinarith [hs]
        have hle := abs_le.mp habs
        dsimp only [θ₀]
        rw [min_eq_right hle.2, max_eq_right (by linarith [neg_mul lam (n : ℝ), hle.1])]
      rw [hθ_eq]
      have harg : (n * s) ^ 2 / (2 * (n : ℝ) ^ 2) - (s / n) * (n * s) + 1 = 1 - s ^ 2 / 2 := by
        field_simp [hn_pos.ne']; ring
      rw [harg]; dsimp only [Pw]
      rw [min_eq_right (by linarith [sq_nonneg s])]
    · have hgt : lam < |s| := lt_of_not_ge hs
      have hθ_sq : θ₀ ^ 2 / (2 * (n : ℝ) ^ 2) - (s / n) * θ₀ + 1 =
          lam ^ 2 / 2 - lam * |s| + 1 := by
        rcases le_or_gt 0 s with hs_pos | hs_neg
        · have hns : lam * n ≤ n * s := by nlinarith [hgt, hn_pos, abs_of_nonneg hs_pos]
          have hθ : θ₀ = lam * n := by
            dsimp only [θ₀]; rw [min_eq_left hns, max_eq_right (by nlinarith [hlam, hn_pos])]
          rw [hθ, abs_of_nonneg hs_pos]; field_simp [hn_pos.ne']
        · have hns : n * s ≤ -lam * n := by nlinarith [hgt, hn_pos, abs_of_neg hs_neg]
          have hθ : θ₀ = -lam * n := by
            dsimp only [θ₀]
            rw [min_eq_right (hns.trans (by nlinarith [hlam, hn_pos])), max_eq_left hns]
          rw [hθ, abs_of_neg hs_neg]; field_simp [hn_pos.ne']
      have hneg : lam ^ 2 / 2 - lam * |s| + 1 ≤ 0 := by nlinarith [hlam, hgt]
      rw [hθ_sq]; dsimp only [Pw]
      rw [min_eq_right (hneg.trans zero_le_one), max_eq_left hneg]
  refine ⟨hstep_eq, fun S ↦ ?_, fun w₀ ↦ by
    simp_rw [hstep_eq]; exact example_pop_risk_gap_ge_of_six_le hn (by linarith)⟩
  set s := ∑ i : Fin n, S i
  set θ₁ := max (-lam * n) (min (lam * n) (n * s))
  have hθ₁_mem : θ₁ ∈ exTheta n lam := by
    rw [exTheta_def, Set.mem_Icc]
    exact ⟨le_max_left _ _, max_le (by nlinarith [hlam, hn_pos]) (min_le_left _ _)⟩
  have hθ₁_max (w : ℝ) (hw : 0 ≤ w) : θ₁ ∈ empMaxSet (exRisk n) (exTheta n lam) S w := by
    rw [mem_empMaxSet_iff]; refine ⟨hθ₁_mem, fun θ hθ ↦ ?_⟩
    rw [Set.mem_ofPred_eq, empRisk_exRisk hn1, empRisk_exRisk hn1]
    have hquad (y : ℝ) : (y ^ 2 / (2 * (n : ℝ) ^ 2) - (s / n) * y + 1) =
        (y - n * s) ^ 2 / (2 * (n : ℝ) ^ 2) + (1 - s ^ 2 / 2) := by
      field_simp [hn_pos.ne']; ring
    have hdist : (θ₁ - n * s) ^ 2 ≤ (θ - n * s) ^ 2 := by
      rw [exTheta_def, Set.mem_Icc] at hθ
      have hproj := isConvexProj_Icc_real' (by nlinarith [hlam, hn_pos] : -lam * n ≤ lam * n)
      have hmin := (TauCeti.isConvexProj_iff.mp hproj (n * s)).2 θ hθ
      simp only [RCLike.inner_apply, conj_trivial] at hmin
      have hsq : (θ - n * s) ^ 2 = (θ₁ - n * s) ^ 2 + (θ - θ₁) ^ 2 + 2 * (θ₁ - n * s) * (θ - θ₁) :=
        by ring
      nlinarith [sq_nonneg (θ - θ₁)]
    rw [hquad θ, hquad θ₁]
    have hdiv : (θ₁ - n * s) ^ 2 / (2 * (n : ℝ) ^ 2) ≤ (θ - n * s) ^ 2 / (2 * (n : ℝ) ^ 2) :=
      div_le_div_of_nonneg_right hdist (by positivity)
    nlinarith
  let u : ℕ → ℝ × ℝ := fun t ↦
    if t = 0 then (0, 0) else if t = 1 then (1, θ₁) else (exEmpMinimizer lam S, θ₁)
  have hu0 : u 0 = (0, 0) := rfl
  have hu1 : u 1 = (1, θ₁) := rfl
  have hu_ge (m : ℕ) (hm : 2 ≤ m) : u m = (exEmpMinimizer lam S, θ₁) := by
    dsimp only [u]; split_ifs <;> first | rfl | omega
  have hw_ge0 : 0 ≤ exEmpMinimizer lam S := by
    have h := exEmpMinimizer_mem_exW lam S
    rw [exW_def, Set.mem_Icc] at h; exact h.1
  refine ⟨u, isGDMaxIter_iff.mpr ⟨rfl, fun t ↦ ?_⟩, rfl⟩
  have hgw0 : empGradW gw S 0 0 = -1 := by
    have hsum : ∑ i : Fin n, gw 0 0 (S i) = -(n : ℝ) := by simp [gw]
    rw [empGradW_apply, hsum, smul_eq_mul, inv_eq_one_div]
    field_simp [hn_pos.ne']
  rcases t with _ | _ | k
  · refine ⟨?_, hθ₁_max 1 zero_le_one⟩
    rw [hu1, hu0, hgw0]; dsimp only [Pw]; norm_num
  · refine ⟨?_, hθ₁_max _ hw_ge0⟩
    rw [hu_ge 2 le_rfl, hu1]
    simpa [wGDMax, θ₁, s, one_mul] using (hstep_eq S 1).symm
  · refine ⟨?_, hθ₁_max _ hw_ge0⟩
    rw [hu_ge (k + 3) (by omega), hu_ge (k + 2) (by omega)]
    simpa [wGDMax, θ₁, s, one_mul] using (hstep_eq S (exEmpMinimizer lam S)).symm

end MainExComparison

end Papers.arxiv_2206_04502

end
