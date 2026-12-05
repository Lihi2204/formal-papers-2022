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

public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
public import Papers.arxiv_2206_04502.Defs
public import Papers.arxiv_2206_04502.ProjectedAscent
public import Papers.arxiv_2206_04502.Stability

import PaperLib.Optimization.FirstOrder.AdaptiveStepsize
import Mathlib.Data.Finset.Powerset
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Nonconvex-Nonconcave Minimax Generalization Bounds

Formalizes Section 3.4 and Appendix C.3–C.4 of Ozdaglar, Pattathil, Zhang, and Zhang, *What is a
Good Metric to Study Generalization of Minimax Learners?* (`arXiv:2206.04502v1`).
Covers `Assumption \ref{oracle1}`/`\ref{oracle2}`, `Lemma \ref{sufficient}` + errata witnesses,
and `Lemma \ref{ncncp}` / `Theorem \ref{ncncpg}` + factor-of-`2` sharpness witnesses.

## Source correspondence & errata
* `Metric.tex:216-267`, `Appendix.tex:294-346`: `\ref{oracle1}`, `\ref{oracle2}`,
  `\ref{sufficient}`, `\ref{ncncp}`, `\ref{ncncpg}`.
* `Appendix.tex:323-325` omits `Real.exp (c₀ * ℓ_θθ)` and `c₀ * ℓ_θθ ≤ 1` in `sufficient` (Parts
  1, 3); `Metric.tex:240, 242` omits `(1 + c₀ * ℓ_θθ) * η ≤ 1` (Parts 2, 4); Parts 3–4 write
  `D_p / s`, `r_S(w, θ)`, `θ_e^γ(w)` for `D_e / s`, `r_S(w^*, θ)`, `θ_e^γ(S)`.
* `Metric.tex:261, 266` and `Appendix.tex:345-346` omit the factor of `2` in `2 √(L λ ε)` and
  `2 √(L λ_e / n)`.
-/

public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace Papers.arxiv_2206_04502

/-! ### Inner-maximization oracle assumptions -/

section OracleAssumptions
variable {Hw Hθ Z : Type*} [SeminormedAddCommGroup Hθ] [MeasurableSpace Z]
section PopOracle
variable [SeminormedAddCommGroup Hw]
/-- Bounded-accuracy `Assumption \ref{oracle1}` (`Metric.tex:216-222`). -/
def IsPopMaxOracleUpTo (f : Hw → Hθ → Z → ℝ) (Pz : Measure Z) (W : Set Hw) (Θ : Set Hθ)
    (Dp lamP : ℝ) : Prop := 0 < lamP ∧ ∀ γ : ℝ, 0 < γ → γ ≤ Dp → ∃ θP : Hw → Hθ, (∀ w ∈ W,
  θP w ∈ Θ) ∧ (∀ w ∈ W, primalPopRisk f Pz Θ w - popRisk f Pz w (θP w) ≤ γ) ∧ (∀ w ∈ W,
  ∀ w' ∈ W, ‖θP w - θP w'‖ ≤ (lamP / γ) * ‖w - w'‖)
theorem isPopMaxOracleUpTo_def (f : Hw → Hθ → Z → ℝ) (Pz : Measure Z) (W : Set Hw) (Θ : Set Hθ)
    (Dp lamP : ℝ) : IsPopMaxOracleUpTo f Pz W Θ Dp lamP = (0 < lamP ∧ ∀ γ : ℝ, 0 < γ → γ ≤ Dp →
    ∃ θP : Hw → Hθ, (∀ w ∈ W, θP w ∈ Θ) ∧ (∀ w ∈ W, primalPopRisk f Pz Θ w - popRisk f Pz w
      (θP w) ≤ γ) ∧ (∀ w ∈ W, ∀ w' ∈ W, ‖θP w - θP w'‖ ≤ (lamP / γ) * ‖w - w'‖)) := by
  unfold IsPopMaxOracleUpTo; rfl
@[simp] theorem isPopMaxOracleUpTo_iff {f : Hw → Hθ → Z → ℝ} {Pz : Measure Z} {W : Set Hw}
    {Θ : Set Hθ} {Dp lamP : ℝ} : IsPopMaxOracleUpTo f Pz W Θ Dp lamP ↔ (0 < lamP ∧ ∀ γ : ℝ,
    0 < γ → γ ≤ Dp → ∃ θP : Hw → Hθ, (∀ w ∈ W, θP w ∈ Θ) ∧ (∀ w ∈ W, primalPopRisk f Pz Θ w -
      popRisk f Pz w (θP w) ≤ γ) ∧ (∀ w ∈ W, ∀ w' ∈ W, ‖θP w - θP w'‖ ≤
      (lamP / γ) * ‖w - w'‖)) := by rw [isPopMaxOracleUpTo_def]
/-- Population inner-maximization oracle (`Assumption \ref{oracle1}`, `Metric.tex:216-222`). -/
def IsPopMaxOracle (f : Hw → Hθ → Z → ℝ) (Pz : Measure Z) (W : Set Hw) (Θ : Set Hθ) (lamP : ℝ) :
    Prop := 0 < lamP ∧ ∀ γ : ℝ, 0 < γ → ∃ θP : Hw → Hθ, (∀ w ∈ W, θP w ∈ Θ) ∧ (∀ w ∈ W,
  primalPopRisk f Pz Θ w - popRisk f Pz w (θP w) ≤ γ) ∧ (∀ w ∈ W, ∀ w' ∈ W, ‖θP w - θP w'‖ ≤
  (lamP / γ) * ‖w - w'‖)
theorem isPopMaxOracle_def (f : Hw → Hθ → Z → ℝ) (Pz : Measure Z) (W : Set Hw) (Θ : Set Hθ)
    (lamP : ℝ) : IsPopMaxOracle f Pz W Θ lamP = (0 < lamP ∧ ∀ γ : ℝ, 0 < γ → ∃ θP : Hw → Hθ,
    (∀ w ∈ W, θP w ∈ Θ) ∧ (∀ w ∈ W, primalPopRisk f Pz Θ w - popRisk f Pz w (θP w) ≤ γ) ∧
    (∀ w ∈ W, ∀ w' ∈ W, ‖θP w - θP w'‖ ≤ (lamP / γ) * ‖w - w'‖)) := by
  unfold IsPopMaxOracle; rfl
@[simp] theorem isPopMaxOracle_iff {f : Hw → Hθ → Z → ℝ} {Pz : Measure Z} {W : Set Hw}
    {Θ : Set Hθ} {lamP : ℝ} : IsPopMaxOracle f Pz W Θ lamP ↔ (0 < lamP ∧ ∀ γ : ℝ, 0 < γ →
    ∃ θP : Hw → Hθ, (∀ w ∈ W, θP w ∈ Θ) ∧ (∀ w ∈ W, primalPopRisk f Pz Θ w - popRisk f Pz w
      (θP w) ≤ γ) ∧ (∀ w ∈ W, ∀ w' ∈ W, ‖θP w - θP w'‖ ≤ (lamP / γ) * ‖w - w'‖)) := by
  rw [isPopMaxOracle_def]
/-- Restricting a full population oracle to `(0, Dp]` yields `IsPopMaxOracleUpTo`. -/
theorem IsPopMaxOracle.upTo {f : Hw → Hθ → Z → ℝ} {Pz : Measure Z} {W : Set Hw} {Θ : Set Hθ}
    {lamP : ℝ} (h : IsPopMaxOracle f Pz W Θ lamP) (Dp : ℝ) :
    IsPopMaxOracleUpTo f Pz W Θ Dp lamP := ⟨h.1, fun γ hγ _ ↦ h.2 γ hγ⟩
/-- Extending a bounded-accuracy population oracle to all `γ > 0` under bounded initial gap. -/
theorem isPopMaxOracle_of_upTo_of_init_gap {f : Hw → Hθ → Z → ℝ} {Pz : Measure Z} {W : Set Hw}
    {Θ : Set Hθ} {Dp lamP : ℝ} (hUp : IsPopMaxOracleUpTo f Pz W Θ Dp lamP) {θ₀ : Hθ}
    (hθ₀ : θ₀ ∈ Θ) (hgap : ∀ w ∈ W, primalPopRisk f Pz Θ w - popRisk f Pz w θ₀ ≤ Dp) :
    IsPopMaxOracle f Pz W Θ lamP := ⟨hUp.1, fun γ hγ ↦ (le_or_gt γ Dp).elim (hUp.2 γ hγ)
  fun hgt ↦ ⟨fun _ ↦ θ₀, fun _ _ ↦ hθ₀, fun w hw ↦ (hgap w hw).trans hgt.le, fun _ _ _ _ ↦ by
    rw [sub_self, norm_zero]; exact mul_nonneg (div_nonneg hUp.1.le hγ.le) (norm_nonneg _)⟩⟩
end PopOracle

section EmpOracle
variable [MeasurableSpace Hθ]
/-- Bounded-accuracy `Assumption \ref{oracle2}` (`Metric.tex:224-233`). -/
def IsEmpMaxOracleUpTo (f : Hw → Hθ → Z → ℝ) (Θ : Set Hθ) (n : ℕ) (wStar : Hw) (De lamE : ℝ) :
    Prop := 0 < lamE ∧ ∀ γ : ℝ, 0 < γ → γ ≤ De → ∃ θE : (Fin n → Z) → Hθ, Measurable θE ∧
  (∀ S : Fin n → Z, θE S ∈ Θ) ∧ (∀ S : Fin n → Z, primalEmpRisk f Θ S wStar - empRisk f S wStar
  (θE S) ≤ γ) ∧ (∀ S S' : Fin n → Z, Neighboring S S' → ‖θE S - θE S'‖ ≤ lamE / ((n : ℝ) * γ))
theorem isEmpMaxOracleUpTo_def (f : Hw → Hθ → Z → ℝ) (Θ : Set Hθ) (n : ℕ) (wStar : Hw)
    (De lamE : ℝ) : IsEmpMaxOracleUpTo f Θ n wStar De lamE = (0 < lamE ∧ ∀ γ : ℝ, 0 < γ →
    γ ≤ De → ∃ θE : (Fin n → Z) → Hθ, Measurable θE ∧ (∀ S : Fin n → Z, θE S ∈ Θ) ∧
      (∀ S : Fin n → Z, primalEmpRisk f Θ S wStar - empRisk f S wStar (θE S) ≤ γ) ∧
      (∀ S S' : Fin n → Z, Neighboring S S' → ‖θE S - θE S'‖ ≤ lamE / ((n : ℝ) * γ))) := by
  unfold IsEmpMaxOracleUpTo; rfl
@[simp] theorem isEmpMaxOracleUpTo_iff {f : Hw → Hθ → Z → ℝ} {Θ : Set Hθ} {n : ℕ} {wStar : Hw}
    {De lamE : ℝ} : IsEmpMaxOracleUpTo f Θ n wStar De lamE ↔ (0 < lamE ∧ ∀ γ : ℝ, 0 < γ →
    γ ≤ De → ∃ θE : (Fin n → Z) → Hθ, Measurable θE ∧ (∀ S : Fin n → Z, θE S ∈ Θ) ∧
      (∀ S : Fin n → Z, primalEmpRisk f Θ S wStar - empRisk f S wStar (θE S) ≤ γ) ∧
      (∀ S S' : Fin n → Z, Neighboring S S' → ‖θE S - θE S'‖ ≤ lamE / ((n : ℝ) * γ))) := by
  rw [isEmpMaxOracleUpTo_def]
/-- Empirical inner-maximization oracle (`Assumption \ref{oracle2}`, `Metric.tex:224-233`). -/
def IsEmpMaxOracle (f : Hw → Hθ → Z → ℝ) (Θ : Set Hθ) (n : ℕ) (wStar : Hw) (lamE : ℝ) : Prop :=
  0 < lamE ∧ ∀ γ : ℝ, 0 < γ → ∃ θE : (Fin n → Z) → Hθ, Measurable θE ∧ (∀ S : Fin n → Z, θE S ∈ Θ)
  ∧ (∀ S : Fin n → Z, primalEmpRisk f Θ S wStar - empRisk f S wStar (θE S) ≤ γ) ∧
  (∀ S S' : Fin n → Z, Neighboring S S' → ‖θE S - θE S'‖ ≤ lamE / ((n : ℝ) * γ))
theorem isEmpMaxOracle_def (f : Hw → Hθ → Z → ℝ) (Θ : Set Hθ) (n : ℕ) (wStar : Hw) (lamE : ℝ) :
    IsEmpMaxOracle f Θ n wStar lamE = (0 < lamE ∧ ∀ γ : ℝ, 0 < γ → ∃ θE : (Fin n → Z) → Hθ,
    Measurable θE ∧ (∀ S : Fin n → Z, θE S ∈ Θ) ∧ (∀ S : Fin n → Z, primalEmpRisk f Θ S wStar -
      empRisk f S wStar (θE S) ≤ γ) ∧ (∀ S S' : Fin n → Z, Neighboring S S' → ‖θE S - θE S'‖ ≤
        lamE / ((n : ℝ) * γ))) := by unfold IsEmpMaxOracle; rfl
@[simp] theorem isEmpMaxOracle_iff {f : Hw → Hθ → Z → ℝ} {Θ : Set Hθ} {n : ℕ} {wStar : Hw}
    {lamE : ℝ} : IsEmpMaxOracle f Θ n wStar lamE ↔ (0 < lamE ∧ ∀ γ : ℝ, 0 < γ → ∃ θE :
    (Fin n → Z) → Hθ, Measurable θE ∧ (∀ S : Fin n → Z, θE S ∈ Θ) ∧ (∀ S : Fin n → Z,
      primalEmpRisk f Θ S wStar - empRisk f S wStar (θE S) ≤ γ) ∧
    (∀ S S' : Fin n → Z, Neighboring S S' → ‖θE S - θE S'‖ ≤ lamE / ((n : ℝ) * γ))) := by
  rw [isEmpMaxOracle_def]
/-- Restricting a full empirical oracle to `(0, De]` yields `IsEmpMaxOracleUpTo`. -/
theorem IsEmpMaxOracle.upTo {f : Hw → Hθ → Z → ℝ} {Θ : Set Hθ} {n : ℕ} {wStar : Hw} {lamE : ℝ}
    (h : IsEmpMaxOracle f Θ n wStar lamE) (De : ℝ) :
    IsEmpMaxOracleUpTo f Θ n wStar De lamE := ⟨h.1, fun γ hγ _ ↦ h.2 γ hγ⟩
/-- Extending a bounded-accuracy empirical oracle to all `γ > 0` under bounded initial gap. -/
theorem isEmpMaxOracle_of_upTo_of_init_gap {f : Hw → Hθ → Z → ℝ} {Θ : Set Hθ} {n : ℕ} {wStar : Hw}
    {De lamE : ℝ} (hUp : IsEmpMaxOracleUpTo f Θ n wStar De lamE) {θ₀ : Hθ} (hθ₀ : θ₀ ∈ Θ)
    (hgap : ∀ S : Fin n → Z, primalEmpRisk f Θ S wStar - empRisk f S wStar θ₀ ≤ De) :
    IsEmpMaxOracle f Θ n wStar lamE := ⟨hUp.1, fun γ hγ ↦ (le_or_gt γ De).elim (hUp.2 γ hγ)
  fun hgt ↦ ⟨fun _ ↦ θ₀, measurable_const, fun _ ↦ hθ₀, fun S ↦ (hgap S).trans hgt.le,
    fun _ _ _ ↦ by rw [sub_self, norm_zero]; exact div_nonneg hUp.1.le (mul_nonneg
      (Nat.cast_nonneg n) hγ.le)⟩⟩
end EmpOracle
end OracleAssumptions

/-! ### Sufficient conditions for projected gradient ascent (`Lemma \ref{sufficient}`) -/

section SufficientConditions
section AscentIterates
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
/-- Projected gradient ascent iterate with diminishing stepsizes `c₀ / (t + 1)`. -/
def diminishingAscentIter (P g : H → H) (c₀ : ℝ) (θ₀ : H) : ℕ → H
  | 0 => θ₀
  | t + 1 => projAscentStep P g (c₀ / ((t : ℝ) + 1)) (diminishingAscentIter P g c₀ θ₀ t)
@[simp] theorem diminishingAscentIter_zero (P g : H → H) (c₀ : ℝ) (θ₀ : H) :
    diminishingAscentIter P g c₀ θ₀ 0 = θ₀ := by rfl
@[simp] theorem diminishingAscentIter_succ (P g : H → H) (c₀ : ℝ) (θ₀ : H) (t : ℕ) :
    diminishingAscentIter P g c₀ θ₀ (t + 1) = projAscentStep P g (c₀ / ((t : ℝ) + 1))
      (diminishingAscentIter P g c₀ θ₀ t) := by rfl
/-- Every iterate of `diminishingAscentIter` remains in `Θ` when `θ₀ ∈ Θ`. -/
theorem diminishingAscentIter_mem {Θ : Set H} {P : H → H} (hP : TauCeti.IsConvexProj Θ P)
    (g : H → H) (c₀ : ℝ) {θ₀ : H} (hθ₀ : θ₀ ∈ Θ) (s : ℕ) : diminishingAscentIter P g c₀ θ₀ s ∈ Θ :=
  by induction s with | zero => simpa using hθ₀ | succ _ _ => exact projAscentStep_mem hP g _ _
/-- Projected gradient ascent iterate with constant stepsize `c₀`. -/
def constAscentIter (P g : H → H) (c₀ : ℝ) (θ₀ : H) (s : ℕ) : H := projAscentIter P g c₀ θ₀ s
theorem constAscentIter_def (P g : H → H) (c₀ : ℝ) (θ₀ : H) (s : ℕ) :
    constAscentIter P g c₀ θ₀ s = projAscentIter P g c₀ θ₀ s := by rfl
@[simp] theorem constAscentIter_zero (P g : H → H) (c₀ : ℝ) (θ₀ : H) :
    constAscentIter P g c₀ θ₀ 0 = θ₀ := by rw [constAscentIter_def, projAscentIter_zero]
@[simp] theorem constAscentIter_succ (P g : H → H) (c₀ : ℝ) (θ₀ : H) (s : ℕ) :
    constAscentIter P g c₀ θ₀ (s + 1) = projAscentStep P g c₀ (constAscentIter P g c₀ θ₀ s) := by
  rw [constAscentIter_def, constAscentIter_def, projAscentIter_succ]
/-- Every iterate of `constAscentIter` remains in `Θ` when `θ₀ ∈ Θ`. -/
theorem constAscentIter_mem {Θ : Set H} {P : H → H} (hP : TauCeti.IsConvexProj Θ P)
    (g : H → H) (c₀ : ℝ) {θ₀ : H} (hθ₀ : θ₀ ∈ Θ) (s : ℕ) : constAscentIter P g c₀ θ₀ s ∈ Θ := by
  rw [constAscentIter_def]; exact projAscentIter_mem hP g c₀ hθ₀ s
end AscentIterates

/-- **Discrete Gronwall inequality with harmonic stepsizes**:
`δ (t + 1) ≤ (1 + a / (t + 1)) * δ t + b / (t + 1)` implies
`δ t ≤ (exp a * t ^ a - 1) * (b / a)`. -/
theorem discrete_gronwall_harmonic {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) {δ : ℕ → ℝ} (hδ₀ : δ 0 = 0)
    (hrec : ∀ t : ℕ, δ (t + 1) ≤ (1 + a / ((t : ℝ) + 1)) * δ t + b / ((t : ℝ) + 1))
    {t : ℕ} (ht : 1 ≤ t) : δ t ≤ (Real.exp a * (t : ℝ) ^ a - 1) * (b / a) := by
  let c : ℝ := b / a
  have hprod (m : ℕ) : δ m + c ≤ (∏ i ∈ Finset.range m, (1 + a / ((i : ℝ) + 1))) * c := by
    induction m with | zero => simp [hδ₀] | succ m ih =>
      rw [Finset.prod_range_succ, mul_comm _ (1 + a / ((m : ℝ) + 1)), mul_assoc]
      have hm : δ (m + 1) + c ≤ (1 + a / ((m : ℝ) + 1)) * (δ m + c) := by
        have hb_eq : b / ((m : ℝ) + 1) = (a / ((m : ℝ) + 1)) * c := by
          dsimp [c]; field_simp [ha.ne']
        linarith [hrec m]
      exact hm.trans (mul_le_mul_of_nonneg_left ih (by positivity))
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht
  have hsum : ∑ i ∈ Finset.range (m + 1), a / ((i : ℝ) + 1) ≤ a + a * Real.log ((m : ℝ) + 1) := by
    rw [Finset.sum_range_succ', add_comm, Nat.cast_zero, zero_add, div_one, Finset.sum_congr rfl
      fun i _ ↦ show a / (((i + 1 : ℕ) : ℝ) + 1) = a * (1 / ((i : ℝ) + 2)) by push_cast; ring,
      ← Finset.mul_sum]
    linarith [mul_le_mul_of_nonneg_left (Optimization.sum_range_inv_add_two_le_log m) ha.le]
  have hp : ∏ i ∈ Finset.range (m + 1), (1 + a / ((i : ℝ) + 1)) ≤
      Real.exp a * ((m + 1 : ℕ) : ℝ) ^ a := by
    refine ((Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦ by
      linarith [Real.add_one_le_exp (a / ((j : ℝ) + 1))]).trans_eq (Real.exp_sum _ _).symm).trans
      ((Real.exp_le_exp.mpr hsum).trans_eq ?_)
    rw [Real.exp_add, Real.rpow_def_of_pos (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ))]
    push_cast; rw [mul_comm a _]
  linarith [(hprod (m + 1)).trans (mul_le_mul_of_nonneg_right hp (div_nonneg hb ha.le))]

/-- Linear discrete Gronwall bound when `0 < a ≤ 1`: `δ t ≤ Real.exp a * t * (b / a)`. -/
theorem discrete_gronwall_harmonic_linear {a b : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) (hb : 0 ≤ b)
    {δ : ℕ → ℝ} (hδ₀ : δ 0 = 0) (hrec : ∀ t : ℕ, δ (t + 1) ≤ (1 + a / ((t : ℝ) + 1)) * δ t +
      b / ((t : ℝ) + 1)) (t : ℕ) : δ t ≤ Real.exp a * (t : ℝ) * (b / a) := by
  rcases Nat.eq_zero_or_pos t with rfl | ht; · simp [hδ₀]
  have hr := (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast ht : (1 : ℝ) ≤ t) ha1).trans_eq
    (Real.rpow_one _)
  exact (discrete_gronwall_harmonic ha0 hb hδ₀ hrec ht).trans
    (mul_le_mul_of_nonneg_right (by nlinarith [Real.exp_pos a]) (div_nonneg hb ha0.le))

/-- Discrete geometric Gronwall bound for constant-stepsize iterations. -/
theorem discrete_gronwall_const {q d : ℝ} (hq : 0 < q) {δ : ℕ → ℝ} (hδ₀ : δ 0 = 0)
    (hrec : ∀ t : ℕ, δ (t + 1) ≤ (1 + q) * δ t + d) (t : ℕ) :
    δ t ≤ ((1 + q) ^ t - 1) * (d / q) := by
  have hprod : δ t + d / q ≤ (1 + q) ^ t * (d / q) := by
    induction t with | zero => simp [hδ₀] | succ t ih =>
      have h1 : δ (t + 1) + d / q ≤ (1 + q) * (δ t + d / q) := by
        have hd : d = q * (d / q) := by field_simp [hq.ne']
        linarith [hrec t]
      exact h1.trans ((mul_le_mul_of_nonneg_left ih (by linarith)).trans_eq
        (by rw [pow_succ']; ring))
  linarith [show (1 + q) ^ t * (d / q) - d / q = ((1 + q) ^ t - 1) * (d / q) by ring]

section IterSensitivity
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
private lemma norm_projAscentStep_sub_projAscentStep_le {Θ : Set H} {P : H → H}
    (hP : TauCeti.IsConvexProj Θ P) {g₁ g₂ : H → H} {α ℓ_θθ δ_g : ℝ} (hα : 0 ≤ α) {u v : H}
    (hu : u ∈ Θ) (hv : v ∈ Θ) (hLip₁ : ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ‖g₁ θ₁ - g₁ θ₂‖ ≤ ℓ_θθ * ‖θ₁ - θ₂‖)
    (hDiff : ∀ θ ∈ Θ, ‖g₁ θ - g₂ θ‖ ≤ δ_g) :
    ‖projAscentStep P g₁ α u - projAscentStep P g₂ α v‖ ≤ (1 + α * ℓ_θθ) * ‖u - v‖ + α * δ_g := by
  rw [projAscentStep_apply, projAscentStep_apply]
  have hP_lip : ‖P (u + α • g₁ u) - P (v + α • g₂ v)‖ ≤ ‖(u + α • g₁ u) - (v + α • g₂ v)‖ := by
    simpa only [dist_eq_norm, NNReal.coe_one, one_mul] using hP.lipschitzWith.dist_le_mul _ _
  have h1 : ‖α • (g₁ u - g₁ v)‖ ≤ α * (ℓ_θθ * ‖u - v‖) := by
    rw [norm_smul, Real.norm_of_nonneg hα]; exact mul_le_mul_of_nonneg_left (hLip₁ u hu v hv) hα
  have h2 : ‖α • (g₁ v - g₂ v)‖ ≤ α * δ_g := by
    rw [norm_smul, Real.norm_of_nonneg hα]; exact mul_le_mul_of_nonneg_left (hDiff v hv) hα
  have htri : ‖(u + α • g₁ u) - (v + α • g₂ v)‖ ≤
      ‖u - v‖ + ‖α • (g₁ u - g₁ v)‖ + ‖α • (g₁ v - g₂ v)‖ := by
    rw [show (u + α • g₁ u) - (v + α • g₂ v) = ((u - v) + α • (g₁ u - g₁ v)) + α • (g₁ v - g₂ v)
      by simp only [smul_sub]; abel]
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  linarith

/-- Parameter sensitivity of `diminishingAscentIter` for `0 < c₀`, `0 < ℓ_θθ`, `c₀ * ℓ_θθ ≤ 1`. -/
theorem norm_diminishingAscentIter_sub_le {Θ : Set H} {P : H → H} (hP : TauCeti.IsConvexProj Θ P)
    {g₁ g₂ : H → H} {c₀ ℓ_θθ δ_g : ℝ} (hc₀ : 0 < c₀) (hℓ : 0 < ℓ_θθ) (hstep : c₀ * ℓ_θθ ≤ 1)
    (hδ : 0 ≤ δ_g) (hLip₁ : ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ‖g₁ θ₁ - g₁ θ₂‖ ≤ ℓ_θθ * ‖θ₁ - θ₂‖)
    (hDiff : ∀ θ ∈ Θ, ‖g₁ θ - g₂ θ‖ ≤ δ_g) {θ₀ : H} (hθ₀ : θ₀ ∈ Θ) (s : ℕ) :
    ‖diminishingAscentIter P g₁ c₀ θ₀ s - diminishingAscentIter P g₂ c₀ θ₀ s‖ ≤
      Real.exp (c₀ * ℓ_θθ) * (s : ℝ) * (δ_g / ℓ_θθ) := by
  let δ t := ‖diminishingAscentIter P g₁ c₀ θ₀ t - diminishingAscentIter P g₂ c₀ θ₀ t‖
  have hrec t :
      δ (t + 1) ≤ (1 + (c₀ * ℓ_θθ) / ((t : ℝ) + 1)) * δ t + (c₀ * δ_g) / ((t : ℝ) + 1) := by
    simpa [δ, diminishingAscentIter_succ, mul_div_assoc', div_mul_eq_mul_div] using
      norm_projAscentStep_sub_projAscentStep_le hP (div_nonneg hc₀.le (by positivity))
        (diminishingAscentIter_mem hP g₁ c₀ hθ₀ t) (diminishingAscentIter_mem hP g₂ c₀ hθ₀ t)
        hLip₁ hDiff
  exact (discrete_gronwall_harmonic_linear (mul_pos hc₀ hℓ) hstep (mul_nonneg hc₀.le hδ)
    (by simp [δ]) hrec s).trans_eq (by field_simp [hc₀.ne', hℓ.ne'])

/-- Parameter sensitivity of `constAscentIter` for `0 ≤ c₀` and `0 < ℓ_θθ`. -/
theorem norm_constAscentIter_sub_le {Θ : Set H} {P : H → H} (hP : TauCeti.IsConvexProj Θ P)
    {g₁ g₂ : H → H} {c₀ ℓ_θθ δ_g : ℝ} (hc₀ : 0 ≤ c₀) (hℓ : 0 < ℓ_θθ)
    (hLip₁ : ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ‖g₁ θ₁ - g₁ θ₂‖ ≤ ℓ_θθ * ‖θ₁ - θ₂‖)
    (hDiff : ∀ θ ∈ Θ, ‖g₁ θ - g₂ θ‖ ≤ δ_g) {θ₀ : H} (hθ₀ : θ₀ ∈ Θ) (s : ℕ) :
    ‖constAscentIter P g₁ c₀ θ₀ s - constAscentIter P g₂ c₀ θ₀ s‖ ≤
      ((1 + c₀ * ℓ_θθ) ^ s - 1) * (δ_g / ℓ_θθ) := by
  rcases hc₀.eq_or_lt with rfl | hc₀_pos
  · have hz (t : ℕ) : constAscentIter P g₁ 0 θ₀ t = θ₀ ∧ constAscentIter P g₂ 0 θ₀ t = θ₀ := by
      induction t with | zero => simp | succ t ih => simp [ih.1, ih.2, hP.eq_of_mem hθ₀]
    simp [(hz s).1, (hz s).2]
  · let δ t := ‖constAscentIter P g₁ c₀ θ₀ t - constAscentIter P g₂ c₀ θ₀ t‖
    have hrec t : δ (t + 1) ≤ (1 + c₀ * ℓ_θθ) * δ t + c₀ * δ_g := by
      simpa [δ, constAscentIter_succ] using norm_projAscentStep_sub_projAscentStep_le hP
        hc₀_pos.le (constAscentIter_mem hP g₁ c₀ hθ₀ t) (constAscentIter_mem hP g₂ c₀ hθ₀ t)
        hLip₁ hDiff
    exact (discrete_gronwall_const (mul_pos hc₀_pos hℓ) (by simp [δ]) hrec s).trans_eq
      (by field_simp [hc₀_pos.ne', hℓ.ne'])
end IterSensitivity

section SufficientLemmas
private lemma floor_succ_bounds {D γ : ℝ} (hγ : 0 < γ) (hγD : γ ≤ D) :
    let s : ℕ := Nat.floor (D / γ) + 1; 1 ≤ s ∧ D / (s : ℝ) ≤ γ ∧ (s : ℝ) ≤ 2 * D / γ := by
  intro s; have hlt : D / γ < (s : ℝ) := by dsimp [s]; push_cast; exact Nat.lt_floor_add_one _
  have hfl : (Nat.floor (D / γ) : ℝ) ≤ D / γ := Nat.floor_le (div_nonneg (hγ.trans_le hγD).le hγ.le)
  have h1 : D / (s : ℝ) ≤ γ :=
    (div_le_iff₀ (by positivity)).mpr (by nlinarith [(div_lt_iff₀ hγ).mp hlt])
  exact ⟨Nat.le_add_left 1 _, h1, by
    dsimp [s]; push_cast; rw [mul_div_assoc]; linarith [hfl, (one_le_div hγ).mpr hγD]⟩
private lemma ceil_log_bounds {D γ η : ℝ} (hγ : 0 < γ) (hγD : γ ≤ D) (hη0 : 0 < η) (hη1 : η < 1)
    {q : ℝ} (hq : 0 ≤ q) (hqη : q * η ≤ 1) :
    let s : ℕ := Nat.ceil (Real.log (D / γ) / Real.log (1 / η))
    D * η ^ s ≤ γ ∧ q ^ s ≤ (D / γ) * (1 / η) := by
  intro s; have hD := hγ.trans_le hγD; have h1η : 1 < 1 / η := (one_lt_div hη0).mpr hη1
  have hlogη := Real.log_pos h1η
  have hmul1 : Real.log (D / γ) ≤ (s : ℝ) * Real.log (1 / η) :=
    (div_le_iff₀ hlogη).mp (Nat.le_ceil _); rw [one_div, Real.log_inv] at hmul1
  have hlog_le : Real.log (η ^ s) ≤ Real.log (γ / D) := by
    rw [Real.log_pow, Real.log_div hγ.ne' hD.ne']
    rw [Real.log_div hD.ne' hγ.ne'] at hmul1; linarith
  have hexp := Real.exp_le_exp.mpr hlog_le
  rw [Real.exp_log (pow_pos hη0 s), Real.exp_log (div_pos hγ hD)] at hexp
  have hrpow := ((Real.rpow_natCast _ _).symm.trans_le (Real.rpow_le_rpow_of_exponent_le h1η.le
    (Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg ((one_le_div hγ).mpr hγD))
      hlogη.le)).le)).trans_eq (by rw [Real.rpow_add (by positivity), Real.rpow_one,
      Real.rpow_def_of_pos (by positivity), show Real.log (1 / η) * (Real.log (D / γ) /
      Real.log (1 / η)) = Real.log (D / γ) by field_simp [hlogη.ne'], Real.exp_log (div_pos hD hγ)])
  exact ⟨((le_div_iff₀ hD).mp hexp).trans_eq' (by ring),
    (pow_le_pow_left₀ hq ((le_div_iff₀ hη0).mpr hqη) s).trans hrpow⟩

section PopSufficient
variable {Hw Hθ Z : Type*} [SeminormedAddCommGroup Hw] [NormedAddCommGroup Hθ]
  [InnerProductSpace ℝ Hθ] [MeasurableSpace Z]

/-- **Lemma `sufficient` (Part 1, `Metric.tex:239`, `Appendix.tex:296-331`)**. -/
theorem sufficient_diminishing_pop {f : Hw → Hθ → Z → ℝ} {Pz : Measure Z} {W : Set Hw}
    {Θ : Set Hθ} {P : Hθ → Hθ} (hP : TauCeti.IsConvexProj Θ P) (g : Hw → Hθ → Hθ) {θ₀ : Hθ}
    (hθ₀ : θ₀ ∈ Θ) {c₀ ℓ_θθ ℓ Dp : ℝ} (hc₀ : 0 < c₀) (hℓ_θθ : 0 < ℓ_θθ) (hstep : c₀ * ℓ_θθ ≤ 1)
    (hℓ : 0 < ℓ) (hDp : 0 < Dp) (hLipθ : ∀ w ∈ W, ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ‖g w θ₁ - g w θ₂‖ ≤
      ℓ_θθ * ‖θ₁ - θ₂‖) (hLipw : ∀ w₁ ∈ W, ∀ w₂ ∈ W, ∀ θ ∈ Θ, ‖g w₁ θ - g w₂ θ‖ ≤ ℓ * ‖w₁ - w₂‖)
    (hrate : ∀ s : ℕ, 1 ≤ s → ∀ w ∈ W, primalPopRisk f Pz Θ w - popRisk f Pz w
      (diminishingAscentIter P (g w) c₀ θ₀ s) ≤ Dp / (s : ℝ)) :
    IsPopMaxOracleUpTo f Pz W Θ Dp (2 * Real.exp (c₀ * ℓ_θθ) * Dp * ℓ / ℓ_θθ) := by
  refine ⟨by positivity, fun γ hγ hγD ↦ ?_⟩
  obtain ⟨hs1, hgap, hs_le⟩ := floor_succ_bounds hγ hγD; let s : ℕ := Nat.floor (Dp / γ) + 1
  exact ⟨fun w ↦ diminishingAscentIter P (g w) c₀ θ₀ s, fun w _ ↦ diminishingAscentIter_mem hP
    (g w) c₀ hθ₀ s, fun w hw ↦ (hrate s hs1 w hw).trans hgap, fun w hw w' hw' ↦
    (norm_diminishingAscentIter_sub_le hP hc₀ hℓ_θθ hstep (by positivity) (hLipθ w hw)
      (hLipw w hw w' hw') hθ₀ s).trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs_le
      (Real.exp_pos _).le) (by positivity)).trans_eq (by ring))⟩

/-- **Lemma `sufficient` (Part 2, `Metric.tex:240`)**. -/
theorem sufficient_const_pop {f : Hw → Hθ → Z → ℝ} {Pz : Measure Z} {W : Set Hw} {Θ : Set Hθ}
    {P : Hθ → Hθ} (hP : TauCeti.IsConvexProj Θ P) (g : Hw → Hθ → Hθ) {θ₀ : Hθ} (hθ₀ : θ₀ ∈ Θ)
    {c₀ ℓ_θθ ℓ η Dp : ℝ} (hc₀ : 0 ≤ c₀) (hℓ_θθ : 0 < ℓ_θθ) (hη0 : 0 < η) (hη1 : η < 1)
    (hcontr : (1 + c₀ * ℓ_θθ) * η ≤ 1) (hℓ : 0 < ℓ) (hDp : 0 < Dp)
    (hLipθ : ∀ w ∈ W, ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ‖g w θ₁ - g w θ₂‖ ≤ ℓ_θθ * ‖θ₁ - θ₂‖)
    (hLipw : ∀ w₁ ∈ W, ∀ w₂ ∈ W, ∀ θ ∈ Θ, ‖g w₁ θ - g w₂ θ‖ ≤ ℓ * ‖w₁ - w₂‖)
    (hrate : ∀ s : ℕ, ∀ w ∈ W, primalPopRisk f Pz Θ w - popRisk f Pz w
      (constAscentIter P (g w) c₀ θ₀ s) ≤ Dp * η ^ s) :
    IsPopMaxOracleUpTo f Pz W Θ Dp ((ℓ / ℓ_θθ) * (1 / η) * Dp) := by
  refine ⟨by positivity, fun γ hγ hγD ↦ ?_⟩
  obtain ⟨hrate_s, hpow_s⟩ := ceil_log_bounds hγ hγD hη0 hη1 (by positivity) hcontr
  let s : ℕ := Nat.ceil (Real.log (Dp / γ) / Real.log (1 / η))
  exact ⟨fun w ↦ constAscentIter P (g w) c₀ θ₀ s, fun w _ ↦ constAscentIter_mem hP (g w) c₀
    hθ₀ s, fun w hw ↦ (hrate s w hw).trans hrate_s, fun w hw w' hw' ↦
    (norm_constAscentIter_sub_le hP hc₀ hℓ_θθ (hLipθ w hw) (hLipw w hw w' hw') hθ₀ s).trans
      ((mul_le_mul_of_nonneg_right (by linarith : (1 + c₀ * ℓ_θθ) ^ s - 1 ≤ (Dp / γ) * (1 / η))
      (by positivity)).trans_eq (by ring))⟩
end PopSufficient

section EmpSufficient
variable {Hθ Z : Type*} [NormedAddCommGroup Hθ] [InnerProductSpace ℝ Hθ]
private lemma empGrad_lip {Θ : Set Hθ} {g : Hθ → Z → Hθ} {ℓ_θθ : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hLip : ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ∀ z : Z, ‖g θ₁ z - g θ₂ z‖ ≤ ℓ_θθ * ‖θ₁ - θ₂‖) (S : Fin n → Z)
    {θ₁ θ₂ : Hθ} (h₁ : θ₁ ∈ Θ) (h₂ : θ₂ ∈ Θ) : ‖((n : ℝ)⁻¹ • ∑ i : Fin n, g θ₁ (S i)) -
      ((n : ℝ)⁻¹ • ∑ i : Fin n, g θ₂ (S i))‖ ≤ ℓ_θθ * ‖θ₁ - θ₂‖ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [← smul_sub, ← Finset.sum_sub_distrib, norm_smul, Real.norm_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦
    hLip θ₁ h₁ θ₂ h₂ (S i))) (by positivity)).trans_eq (by simp [← mul_assoc, hn_pos.ne'])
private lemma empGrad_diff_le {Θ : Set Hθ} {g : Hθ → Z → Hθ} {Lθ : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hBound : ∀ θ ∈ Θ, ∀ z : Z, ‖g θ z‖ ≤ Lθ) {S S' : Fin n → Z} (hnb : Neighboring S S')
    {θ : Hθ} (hθ : θ ∈ Θ) : ‖((n : ℝ)⁻¹ • ∑ i : Fin n, g θ (S i)) - ((n : ℝ)⁻¹ • ∑ i : Fin n,
      g θ (S' i))‖ ≤ 2 * Lθ / (n : ℝ) := by
  obtain ⟨i₀, hi₀⟩ := hnb; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [← smul_sub, ← Finset.sum_sub_distrib, Finset.sum_eq_single i₀ (fun j _ hj ↦ by
    rw [hi₀ j hj, sub_self]) fun hm ↦ absurd (Finset.mem_univ i₀) hm, norm_smul,
    Real.norm_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
    (add_le_add (hBound θ hθ _) (hBound θ hθ _))) (by positivity)).trans_eq (by ring)

section
variable [MeasurableSpace Hθ] [BorelSpace Hθ] [SecondCountableTopology Hθ] [MeasurableSpace Z]
private lemma measurable_emp_rec {Θ : Set Hθ} {P : Hθ → Hθ} (hP : TauCeti.IsConvexProj Θ P)
    {g : Hθ → Z → Hθ} {ℓ_θθ : ℝ} (hLip : ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ∀ z : Z, ‖g θ₁ z - g θ₂ z‖ ≤
      ℓ_θθ * ‖θ₁ - θ₂‖) (hMeas : ∀ θ ∈ Θ, Measurable (fun z ↦ g θ z)) {n : ℕ} (α : ℕ → ℝ)
    {θ₀ : Hθ} {u : (Fin n → Z) → ℕ → Hθ} (hu0 : ∀ S, u S 0 = θ₀) (hustep : ∀ S t, u S (t + 1) =
      projAscentStep P (fun θ ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, g θ (S i)) (α t) (u S t))
    (humem : ∀ S t, u S t ∈ Θ) (s : ℕ) : Measurable (fun S ↦ u S s) := by
  have hgc (z : Z) : Continuous fun θ : ↥Θ ↦ g θ.1 z :=
    (lipschitzWith_iff_dist_le_mul (K := Real.toNNReal ℓ_θθ).mpr fun θ₁ θ₂ ↦ by
      rw [Subtype.dist_eq, dist_eq_norm, dist_eq_norm, Real.coe_toNNReal']
      exact (hLip θ₁.1 θ₁.2 θ₂.1 θ₂.2 z).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ 0) (norm_nonneg _))).continuous
  have hgm := measurable_uncurry_of_continuous_of_measurable hgc fun θ ↦ hMeas θ.1 θ.2
  induction s with | zero => simp [hu0, measurable_const] | succ t ih =>
    have hsum : Measurable (fun S : Fin n → Z ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, g (u S t) (S i)) :=
      (Finset.measurable_sum Finset.univ fun i _ ↦ hgm.comp ((ih.subtype_mk
        (h := fun S ↦ humem S t)).prodMk (measurable_pi_apply i))).const_smul _
    simpa only [hustep, projAscentStep_apply, Function.comp_def, Pi.add_apply, Pi.smul_apply] using
      hP.continuous.measurable.comp (ih.add (hsum.const_smul (α t)))

/-- **Lemma `sufficient` (Part 3, `Metric.tex:241`)**. -/
theorem sufficient_diminishing_emp {Hw : Type*} {f : Hw → Hθ → Z → ℝ} {Θ : Set Hθ} {P : Hθ → Hθ}
    (hP : TauCeti.IsConvexProj Θ P) (g : Hθ → Z → Hθ) {θ₀ : Hθ} (hθ₀ : θ₀ ∈ Θ) {n : ℕ}
    (hn : 1 ≤ n) {wStar : Hw} {c₀ ℓ_θθ Lθ De : ℝ} (hc₀ : 0 < c₀) (hℓ_θθ : 0 < ℓ_θθ)
    (hstep : c₀ * ℓ_θθ ≤ 1) (hLθ : 0 < Lθ) (hDe : 0 < De) (hLipθ : ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ∀ z : Z,
      ‖g θ₁ z - g θ₂ z‖ ≤ ℓ_θθ * ‖θ₁ - θ₂‖) (hBound : ∀ θ ∈ Θ, ∀ z : Z, ‖g θ z‖ ≤ Lθ)
    (hMeas : ∀ θ ∈ Θ, Measurable (fun z ↦ g θ z)) (hrate : ∀ s : ℕ, 1 ≤ s → ∀ S : Fin n → Z,
      primalEmpRisk f Θ S wStar - empRisk f S wStar (diminishingAscentIter P
        (fun θ ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, g θ (S i)) c₀ θ₀ s) ≤ De / (s : ℝ)) :
    IsEmpMaxOracleUpTo f Θ n wStar De (4 * Real.exp (c₀ * ℓ_θθ) * De * Lθ / ℓ_θθ) := by
  refine ⟨by positivity, fun γ hγ hγD ↦ ?_⟩
  obtain ⟨hs1, hgap, hs_le⟩ := floor_succ_bounds hγ hγD; let s : ℕ := Nat.floor (De / γ) + 1
  let gEmp : (Fin n → Z) → Hθ → Hθ := fun S θ ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, g θ (S i)
  exact ⟨fun S ↦ diminishingAscentIter P (gEmp S) c₀ θ₀ s, measurable_emp_rec hP hLipθ hMeas
    (fun t ↦ c₀ / ((t : ℝ) + 1)) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun S t ↦
    diminishingAscentIter_mem hP (gEmp S) c₀ hθ₀ t) s, fun S ↦ diminishingAscentIter_mem hP
    (gEmp S) c₀ hθ₀ s, fun S ↦ (hrate s hs1 S).trans hgap, fun S S' hnb ↦
    (norm_diminishingAscentIter_sub_le hP hc₀ hℓ_θθ hstep (by positivity) (fun _ h₁ _ h₂ ↦
      empGrad_lip hn hLipθ S h₁ h₂) (fun _ hθ ↦ empGrad_diff_le hn hBound hnb hθ) hθ₀ s).trans
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs_le (Real.exp_pos _).le)
      (by positivity)).trans_eq (by ring))⟩

/-- **Lemma `sufficient` (Part 4, `Metric.tex:242`)**. -/
theorem sufficient_const_emp {Hw : Type*} {f : Hw → Hθ → Z → ℝ} {Θ : Set Hθ} {P : Hθ → Hθ}
    (hP : TauCeti.IsConvexProj Θ P) (g : Hθ → Z → Hθ) {θ₀ : Hθ} (hθ₀ : θ₀ ∈ Θ) {n : ℕ}
    (hn : 1 ≤ n) {wStar : Hw} {c₀ ℓ_θθ Lθ η De : ℝ} (hc₀ : 0 ≤ c₀) (hℓ_θθ : 0 < ℓ_θθ)
    (hη0 : 0 < η) (hη1 : η < 1) (hcontr : (1 + c₀ * ℓ_θθ) * η ≤ 1) (hLθ : 0 < Lθ) (hDe : 0 < De)
    (hLipθ : ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ∀ z : Z, ‖g θ₁ z - g θ₂ z‖ ≤ ℓ_θθ * ‖θ₁ - θ₂‖)
    (hBound : ∀ θ ∈ Θ, ∀ z : Z, ‖g θ z‖ ≤ Lθ) (hMeas : ∀ θ ∈ Θ, Measurable (fun z ↦ g θ z))
    (hrate : ∀ s : ℕ, ∀ S : Fin n → Z, primalEmpRisk f Θ S wStar - empRisk f S wStar
      (constAscentIter P (fun θ ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, g θ (S i)) c₀ θ₀ s) ≤ De * η ^ s) :
    IsEmpMaxOracleUpTo f Θ n wStar De ((2 * Lθ / ℓ_θθ) * (1 / η) * De) := by
  refine ⟨by positivity, fun γ hγ hγD ↦ ?_⟩
  obtain ⟨hrate_s, hpow_s⟩ := ceil_log_bounds hγ hγD hη0 hη1 (by positivity) hcontr
  let s : ℕ := Nat.ceil (Real.log (De / γ) / Real.log (1 / η))
  let gEmp : (Fin n → Z) → Hθ → Hθ := fun S θ ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, g θ (S i)
  exact ⟨fun S ↦ constAscentIter P (gEmp S) c₀ θ₀ s, measurable_emp_rec hP hLipθ hMeas (fun _ ↦ c₀)
    (fun S ↦ constAscentIter_zero P _ c₀ θ₀) (fun S t ↦ constAscentIter_succ P _ c₀ θ₀ t)
    (fun S t ↦ constAscentIter_mem hP (gEmp S) c₀ hθ₀ t) s, fun S ↦ constAscentIter_mem hP
    (gEmp S) c₀ hθ₀ s, fun S ↦ (hrate s S).trans hrate_s, fun S S' hnb ↦
    (norm_constAscentIter_sub_le hP hc₀ hℓ_θθ (fun _ h₁ _ h₂ ↦ empGrad_lip hn hLipθ S h₁ h₂)
      (fun _ hθ ↦ empGrad_diff_le hn hBound hnb hθ) hθ₀ s).trans ((mul_le_mul_of_nonneg_right
      (by linarith : (1 + c₀ * ℓ_θθ) ^ s - 1 ≤ (De / γ) * (1 / η)) (div_nonneg
      (by positivity : 0 ≤ 2 * Lθ / (n : ℝ)) hℓ_θθ.le)).trans_eq (by ring))⟩
end
end EmpSufficient
end SufficientLemmas
end SufficientConditions

/-! ### Sharpness counterexamples for `Lemma \ref{sufficient}` -/

section SufficientSharpness
private lemma isConvexProj_Icc_real {a b : ℝ} (hab : a ≤ b) :
    TauCeti.IsConvexProj (Set.Icc a b) (fun x : ℝ ↦ max a (min b x)) := by
  rw [TauCeti.isConvexProj_iff]; intro z
  refine ⟨⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩, fun y hy ↦ ?_⟩
  simp only [RCLike.inner_apply, conj_trivial]; rcases lt_or_ge z a with h | h
  · rw [min_eq_right (h.le.trans hab), max_eq_left h.le]; nlinarith [hy.1]
  rcases le_or_gt z b with h' | h'
  · rw [min_eq_right h', max_eq_right h, sub_self, mul_zero]
  · rw [min_eq_left h'.le, max_eq_right hab]; nlinarith [hy.2]
private lemma abs_clamp_sub_le {a b : ℝ} (hab : a ≤ b) (x y : ℝ) :
    |max a (min b x) - max a (min b y)| ≤ |x - y| := by
  simpa [Real.dist_eq] using (isConvexProj_Icc_real hab).lipschitzWith.dist_le_mul x y
private def sawDeriv (a y : ℕ → ℝ) (u : ℝ) : ℝ := min 1 (⨅ t : ℕ, (y t + |u - a t|))
private def sawP (x : ℝ) : ℝ := max (-1) (min 0 x)
private def sawF (a y : ℕ → ℝ) (w θ : ℝ) (_ : Unit) : ℝ :=
  (∫ u in (0 : ℝ)..θ, sawDeriv a y u) + w * θ
private def sawG (a y : ℕ → ℝ) (w θ : ℝ) : ℝ := sawDeriv a y θ + w
private lemma sawDeriv_lip {a y : ℕ → ℝ} (hy_nn : ∀ t, 0 ≤ y t) (u v : ℝ) :
    |sawDeriv a y u - sawDeriv a y v| ≤ |u - v| := by
  let φ (x : ℝ) := ⨅ t : ℕ, (y t + |x - a t|)
  have hbb (x : ℝ) : BddBelow (Set.range fun t : ℕ ↦ y t + |x - a t|) :=
    ⟨0, Set.forall_mem_range.mpr fun k ↦ add_nonneg (hy_nn k) (abs_nonneg _)⟩
  have hφ (x w : ℝ) : φ x - |x - w| ≤ φ w :=
    le_ciInf fun t ↦ by linarith [ciInf_le (hbb x) t, abs_sub_le x w (a t)]
  have hmin (x w : ℝ) : min (1 : ℝ) x - min 1 w ≤ |x - w| := by
    rcases le_total 1 x with hx | hx <;> rcases le_total 1 w with hw | hw <;>
      simp only [min_eq_left, min_eq_right, hx, hw] <;>
      linarith [le_abs_self (x - w), abs_nonneg (x - w)]
  have hφa : |φ u - φ v| ≤ |u - v| :=
    abs_le.mpr ⟨by linarith [hφ v u, abs_sub_comm u v], by linarith [hφ u v]⟩
  have h1 := hmin (φ v) (φ u); rw [abs_sub_comm] at h1; dsimp only [sawDeriv]
  exact abs_le.mpr ⟨by linarith, (hmin (φ u) (φ v)).trans hφa⟩
private lemma abs_sub_le_sub_of_step {a y : ℕ → ℝ}
    (hy_lip : ∀ t, |y (t + 1) - y t| ≤ a (t + 1) - a t) {i j : ℕ} (hij : i ≤ j) :
    |y j - y i| ≤ a j - a i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hij; induction m with | zero => simp | succ m ih =>
    have := hy_lip (i + m); rw [← Nat.add_assoc]
    linarith [abs_sub_le (y (i + m + 1)) (y (i + m)) (y i), ih (Nat.le_add_right i m)]
private lemma sawDeriv_add_eq {a y : ℕ → ℝ} (ha : Monotone a) (hy_nn : ∀ t, 0 ≤ y t)
    (hy_lip : ∀ t, |y (t + 1) - y t| ≤ a (t + 1) - a t) (hy1 : ∀ t, y t + (a (t + 1) - a t) ≤ 1)
    (t : ℕ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδη : δ ≤ ((a (t + 1) - a t) + (y (t + 1) - y t)) / 2) :
    sawDeriv a y (a t + δ) = y t + δ := by
  have hdy : y (t + 1) - y t ≤ a (t + 1) - a t := (abs_le.mp (hy_lip t)).2
  have hinf : (⨅ k : ℕ, (y k + |a t + δ - a k|)) = y t + δ := by
    refine le_antisymm ((ciInf_le ⟨0, Set.forall_mem_range.mpr fun k ↦
      add_nonneg (hy_nn k) (abs_nonneg _)⟩ t).trans_eq (by simp [abs_of_nonneg hδ0]))
      (le_ciInf fun k ↦ ?_)
    rcases le_or_gt k t with hk | hk
    · rw [abs_of_nonneg (by linarith [ha hk])]
      linarith [(abs_le.mp (abs_sub_le_sub_of_step hy_lip hk)).2]
    · have hk1 := Nat.succ_le_of_lt hk; rw [abs_of_nonpos (by linarith [ha hk1, hδη, hdy])]
      linarith [(abs_le.mp (abs_sub_le_sub_of_step hy_lip hk1)).1]
  dsimp only [sawDeriv]; rw [hinf, min_eq_right (by linarith [hy1 t, hδη, hdy])]
private lemma saw_setup {a y : ℕ → ℝ} (ha : Monotone a) (ha_neg : ∀ t, a t < 0)
    (hy_nn : ∀ t, 0 ≤ y t) (hy_lip : ∀ t, |y (t + 1) - y t| ≤ a (t + 1) - a t)
    (hy1 : ∀ t, y t + (a (t + 1) - a t) ≤ 1) (ha0 : a 0 = -1) :
    TauCeti.IsConvexProj (Set.Icc (-1) 0) sawP ∧ Monotone sawP ∧ (∀ t, sawP (a t) = a t) ∧
    (∀ u v, |sawDeriv a y u - sawDeriv a y v| ≤ |u - v|) ∧ (∀ t, sawDeriv a y (a t) = y t) ∧
    (∀ t {δ : ℝ}, 0 ≤ δ → δ ≤ ((a (t + 1) - a t) + (y (t + 1) - y t)) / 2 →
      sawDeriv a y (a t + δ) = y t + δ) ∧ (∀ w θ, HasDerivAt (popRisk (sawF a y)
      (Measure.dirac ()) w) (sawG a y w θ) θ) ∧ (∀ w ∈ Set.Icc (0 : ℝ) 1, ∀ θ₁ ∈ Set.Icc (-1 : ℝ) 0,
      ∀ θ₂ ∈ Set.Icc (-1 : ℝ) 0, ‖sawG a y w θ₁ - sawG a y w θ₂‖ ≤ 1 * ‖θ₁ - θ₂‖) ∧
    (∀ w₁ ∈ Set.Icc (0 : ℝ) 1, ∀ w₂ ∈ Set.Icc (0 : ℝ) 1, ∀ θ ∈ Set.Icc (-1 : ℝ) 0,
      ‖sawG a y w₁ θ - sawG a y w₂ θ‖ ≤ 1 * ‖w₁ - w₂‖) ∧ (∀ w ∈ Set.Icc (0 : ℝ) 1, ∀ {u θ : ℝ},
      u ≤ θ → θ ≤ 0 → primalPopRisk (sawF a y) (Measure.dirac ()) (Set.Icc (-1) 0) w -
        popRisk (sawF a y) (Measure.dirac ()) w θ ≤ 2 * (-u)) := by
  have hd_lip := sawDeriv_lip (a := a) hy_nn
  have hd_cont : Continuous (sawDeriv a y) := (lipschitzWith_iff_dist_le_mul (K := 1).mpr
    fun u v ↦ by simpa [Real.dist_eq] using hd_lip u v).continuous
  have hd_bd u : 0 ≤ sawDeriv a y u ∧ sawDeriv a y u ≤ 1 := ⟨le_min zero_le_one (le_ciInf fun t ↦
    by linarith [hy_nn t, abs_nonneg (u - a t)]), min_le_left _ _⟩
  have hP := isConvexProj_Icc_real (by norm_num : (-1 : ℝ) ≤ 0)
  have hpop w θ : popRisk (sawF a y) (Measure.dirac ()) w θ =
      (∫ u in (0 : ℝ)..θ, sawDeriv a y u) + w * θ := by rw [popRisk_def, integral_dirac, sawF]
  have hprimal w (hw : w ∈ Set.Icc (0 : ℝ) 1) :
      primalPopRisk (sawF a y) (Measure.dirac ()) (Set.Icc (-1) 0) w = 0 := by
    rw [primalPopRisk_def]; refine IsGreatest.csSup_eq ⟨⟨0, ⟨by norm_num, le_rfl⟩,
      by simp [hpop]⟩, fun _ ⟨θ, hθ, h⟩ ↦ ?_⟩
    have hint := intervalIntegral.integral_nonneg (μ := volume) hθ.2 fun u _ ↦ (hd_bd u).1
    dsimp only at h; rw [← h, hpop]; rw [intervalIntegral.integral_symm 0 θ] at hint
    linarith [mul_nonneg hw.1 (neg_nonneg.mpr hθ.2)]
  refine ⟨hP, fun _ _ hxy ↦ max_le_max_left _ (min_le_min_left _ hxy),
    fun t ↦ hP.eq_of_mem ⟨ha0 ▸ ha (Nat.zero_le t), (ha_neg t).le⟩, hd_lip, fun t ↦ by
      simpa only [add_zero] using sawDeriv_add_eq ha hy_nn hy_lip hy1 t le_rfl
        (by linarith [(abs_le.mp (hy_lip t)).1]),
    fun t {δ} ↦ sawDeriv_add_eq ha hy_nn hy_lip hy1 t, fun w θ ↦ ?_,
    fun _ _ θ₁ _ θ₂ _ ↦ by simpa [sawG, Real.norm_eq_abs] using hd_lip θ₁ θ₂,
    fun _ _ _ _ _ _ ↦ by simp [sawG, Real.norm_eq_abs], fun w hw {u θ} huθ hθ0 ↦ ?_⟩
  · rw [show popRisk (sawF a y) (Measure.dirac ()) w = fun t ↦
      (∫ u in (0 : ℝ)..t, sawDeriv a y u) + w * t from funext (hpop w)]
    exact (intervalIntegral.integral_hasDerivAt_right (hd_cont.intervalIntegrable 0 θ)
      (hd_cont.stronglyMeasurableAtFilter _ _) hd_cont.continuousAt).add
      (hasDerivAt_iff_tendsto.mpr (by simp [mul_sub, mul_comm, smul_eq_mul]))
  · rw [hprimal w hw, zero_sub, hpop]
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hd_cont.intervalIntegrable u θ) (hd_cont.intervalIntegrable θ 0)
    have h1 := intervalIntegral.integral_nonneg (μ := volume) huθ fun v _ ↦ (hd_bd v).1
    have h2 : ∫ v in u..0, sawDeriv a y v ≤ -u := by
      simpa [intervalIntegral.integral_const] using intervalIntegral.integral_mono_on (μ := volume)
        (huθ.trans hθ0) (hd_cont.intervalIntegrable u 0) (continuous_const.intervalIntegrable u 0)
        fun v _ ↦ (hd_bd v).2
    rw [intervalIntegral.integral_symm 0 θ] at hsplit
    nlinarith only [hw.1, hw.2, huθ, hθ0, hsplit, h1, h2]
private lemma saw_traj_eq {a y δ α : ℕ → ℝ} {w : ℝ} {s : ℕ} (ha0 : a 0 = -1) (ha_mono : Monotone a)
    (hP : TauCeti.IsConvexProj (Set.Icc (-1) 0) sawP)
    (hd_add : ∀ t {x : ℝ}, 0 ≤ x → x ≤ ((a (t + 1) - a t) + (y (t + 1) - y t)) / 2 →
      sawDeriv a y (a t + x) = y t + x) (u : ℕ → ℝ) (hu0 : u 0 = -1)
    (hustep : ∀ t, u (t + 1) = sawP (u t + α t * sawG a y w (u t))) (hδ0 : δ 0 = 0)
    (hδnn : ∀ t ≤ s, 0 ≤ δ t) (hδeta : ∀ t < s, δ t ≤ ((a (t + 1) - a t) + (y (t + 1) - y t)) / 2)
    (ha_step : ∀ t, a t + α t * y t = a (t + 1))
    (hδ_rec : ∀ t < s, (1 + α t) * δ t + α t * w = δ (t + 1))
    (hδ_ub : ∀ t < s, a (t + 1) + δ (t + 1) ≤ 0) : u s = a s + δ s := by
  have h (t : ℕ) (ht : t ≤ s) : u t = a t + δ t := by
    induction t with | zero => simp [hu0, ha0, hδ0] | succ t ih =>
      have hts : t < s := ht
      have hmem : a (t + 1) + δ (t + 1) ∈ Set.Icc (-1 : ℝ) 0 :=
        ⟨(ha_mono (Nat.zero_le _)).trans' ha0.symm.le |>.trans (le_add_of_nonneg_right
          (hδnn (t + 1) ht)), hδ_ub t hts⟩
      rw [hustep, ih (Nat.le_of_succ_le ht), sawG, hd_add t (hδnn t hts.le) (hδeta t hts),
        show (a t + δ t) + α t * (y t + δ t + w) = a (t + 1) + δ (t + 1) by
          linear_combination ha_step t + hδ_rec t hts, hP.eq_of_mem hmem]
  exact h s le_rfl
private lemma saw_traj_zero {a y α : ℕ → ℝ} (ha0 : a 0 = -1)
    (hda : ∀ t, sawDeriv a y (a t) = y t) (hPa : ∀ t, sawP (a t) = a t) (u : ℕ → ℝ)
    (hu0 : u 0 = -1) (hustep : ∀ t, u (t + 1) = sawP (u t + α t * sawG a y 0 (u t)))
    (ha_step : ∀ t, a t + α t * y t = a (t + 1)) (s : ℕ) : u s = a s := by
  induction s with | zero => rw [hu0, ha0] | succ t ih =>
    rw [hustep, ih, sawG, add_zero, hda, ha_step, hPa]

/-- **Errata witness for `Lemma \ref{sufficient}` (Parts 1 & 3, `Metric.tex:239,241`)**. -/
theorem not_sufficient_diminishing_without_step_bound : ∃ (Pz : Measure Unit)
      (_ : IsProbabilityMeasure Pz) (f : ℝ → ℝ → Unit → ℝ) (W Θ : Set ℝ) (P : ℝ → ℝ)
      (g : ℝ → ℝ → ℝ) (θ₀ c₀ ℓ_θθ ℓ Dp : ℝ), TauCeti.IsConvexProj Θ P ∧ θ₀ ∈ Θ ∧ 0 < c₀ ∧
      0 < ℓ_θθ ∧ 1 < c₀ * ℓ_θθ ∧ 0 < ℓ ∧ 0 < Dp ∧ (∀ w ∈ W, ∀ θ, HasDerivAt (popRisk f Pz w)
      (g w θ) θ) ∧ (∀ w ∈ W, ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ‖g w θ₁ - g w θ₂‖ ≤ ℓ_θθ * ‖θ₁ - θ₂‖) ∧
      (∀ w₁ ∈ W, ∀ w₂ ∈ W, ∀ θ ∈ Θ, ‖g w₁ θ - g w₂ θ‖ ≤ ℓ * ‖w₁ - w₂‖) ∧ (∀ s : ℕ, 1 ≤ s →
      ∀ w ∈ W, primalPopRisk f Pz Θ w - popRisk f Pz w (diminishingAscentIter P (g w) c₀ θ₀ s) ≤
      Dp / (s : ℝ)) ∧ (∀ lamP : ℝ, ∃ γ ∈ Set.Ioc (0 : ℝ) Dp, ∃ w₁ ∈ W, ∃ w₂ ∈ W,
      let s : ℕ := Nat.floor (Dp / γ) + 1; (lamP / γ) * ‖w₁ - w₂‖ < ‖diminishingAscentIter P
      (g w₁) c₀ θ₀ s - diminishingAscentIter P (g w₂) c₀ θ₀ s‖) := by
  let a : ℕ → ℝ := fun t ↦ -1 / ((t : ℝ) + 1); let y : ℕ → ℝ := fun t ↦ 1 / (2 * ((t : ℝ) + 2))
  have ha0 : a 0 = -1 := by simp [a]
  have ha_mono : Monotone a := fun i j hij ↦ by
    simpa [a, neg_div] using one_div_le_one_div_of_le (by positivity)
      (by linarith [Nat.cast_le (α := ℝ).mpr hij] : (i : ℝ) + 1 ≤ j + 1)
  have hdiff_a t : a (t + 1) - a t = 1 / (((t : ℝ) + 1) * ((t : ℝ) + 2)) := by
    dsimp [a]; push_cast; field_simp; ring
  have hdiff_y t : y (t + 1) - y t = -1 / (2 * ((t : ℝ) + 2) * ((t : ℝ) + 3)) := by
    dsimp [y]; push_cast; field_simp; ring
  have hy_lip t : |y (t + 1) - y t| ≤ a (t + 1) - a t := by
    rw [hdiff_y, hdiff_a, neg_div, abs_neg, abs_of_pos (by positivity)]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith only [Nat.cast_nonneg (α := ℝ) t])
  have hy1 t : y t + (a (t + 1) - a t) ≤ 1 := by
    rw [hdiff_a]; dsimp [y]
    linarith [one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) t] :
      (4 : ℝ) ≤ 2 * (t + 2)), one_div_le_one_div_of_le (by norm_num)
      (by nlinarith [Nat.cast_nonneg (α := ℝ) t] : (2 : ℝ) ≤ (t + 1) * (t + 2))]
  obtain ⟨hP, hP_mono, hPa, hd_lip, hda, hd_add, hderiv, hgθ, hgw, hgap⟩ := saw_setup ha_mono
    (fun t ↦ by dsimp [a]; rw [neg_div]; exact neg_lt_zero.mpr (by positivity))
    (fun t ↦ by dsimp [y]; positivity) hy_lip hy1 ha0
  have ha_step t : a t + (2 / ((t : ℝ) + 1)) * y t = a (t + 1) := by
    dsimp [a, y]; push_cast; field_simp; ring
  have hIter_ge w (hw : w ∈ Set.Icc (0 : ℝ) 1) s :
      a s ≤ diminishingAscentIter sawP (sawG a y w) 2 (-1) s := by
    induction s with | zero => simp [a] | succ t ih =>
      rw [diminishingAscentIter_succ, projAscentStep_apply, smul_eq_mul]
      refine hPa (t + 1) ▸ hP_mono ?_
      rcases Nat.eq_zero_or_pos t with rfl | ht_pos
      · dsimp [sawG]; rw [diminishingAscentIter_zero, ← ha0, hda 0]; dsimp [a, y]; linarith [hw.1]
      · have hα : 2 / ((t : ℝ) + 1) ≤ 1 :=
          div_le_one_of_le₀ (by exact_mod_cast (by omega : 2 ≤ t + 1)) (by positivity)
        have hd := (abs_le.mp (hd_lip (a t) (diminishingAscentIter sawP (sawG a y w) 2 (-1) t))).2
        rw [abs_of_nonpos (sub_nonpos.mpr ih), neg_sub, hda t] at hd
        dsimp only [sawG]; linarith [ha_step t, mul_le_mul_of_nonneg_left hd
          (by positivity : 0 ≤ 2 / ((t : ℝ) + 1)), mul_le_of_le_one_left (sub_nonneg.mpr ih) hα,
          mul_nonneg (by positivity : 0 ≤ 2 / ((t : ℝ) + 1)) hw.1]
  refine ⟨Measure.dirac (), inferInstance, sawF a y, Set.Icc 0 1, Set.Icc (-1) 0, sawP, sawG a y,
    -1, 2, 1, 1, 2, hP, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, fun w _ θ ↦ hderiv w θ, hgθ, hgw, fun s hs w hw ↦ ?_, fun lamP ↦ ?_⟩
  · refine (hgap w hw (hIter_ge w hw s) (diminishingAscentIter_mem hP (sawG a y w) 2
      (by norm_num : (-1 : ℝ) ∈ Set.Icc (-1) 0) s).2).trans ?_
    dsimp [a]; rw [neg_div, neg_neg, mul_one_div]
    exact div_le_div_of_nonneg_left (by norm_num) (Nat.cast_pos.mpr hs) (by linarith)
  · let s : ℕ := Nat.ceil (max 2 (2 * lamP + 1)); let γ : ℝ := 2 / ((s - 1 : ℕ) : ℝ)
    have hs_ge2' : (2 : ℝ) ≤ s := (le_max_left _ _).trans (Nat.le_ceil _)
    have hs_ge2 : 2 ≤ s := by exact_mod_cast hs_ge2'
    have hs_lam : 2 * lamP + 1 ≤ s := (le_max_right _ _).trans (Nat.le_ceil _)
    have hs1_pos : (0 : ℝ) < ((s - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hs_eq : Nat.floor (2 / γ) + 1 = s := by
      rw [show 2 / γ = ((s - 1 : ℕ) : ℝ) by dsimp [γ]; field_simp [hs1_pos.ne'], Nat.floor_natCast]
      omega
    let w₁ : ℝ := 1 / (32 * (s : ℝ) ^ 4)
    let δ (t : ℕ) : ℝ := ((t : ℝ) * ((t : ℝ) + 3) / 2) * w₁
    have hδ_ub (t : ℕ) (ht : t ≤ s) : δ t ≤ 1 / (16 * (s : ℝ) ^ 2) := by
      have ht' : (t : ℝ) * ((t : ℝ) + 3) / 2 ≤ 2 * (s : ℝ) ^ 2 := by
        nlinarith [(by exact_mod_cast ht : (t : ℝ) ≤ s), hs_ge2', Nat.cast_nonneg (α := ℝ) t]
      exact (mul_le_mul_of_nonneg_right ht' (by positivity)).trans_eq
        (by dsimp [w₁]; field_simp [(by positivity : (0 : ℝ) < s)]; ring)
    have htraj : diminishingAscentIter sawP (sawG a y w₁) 2 (-1) s = a s + δ s := by
      refine saw_traj_eq (w := w₁) ha0 ha_mono hP hd_add _ rfl
        (fun _ ↦ by simp [diminishingAscentIter_succ, projAscentStep_apply]) (by simp [δ])
        (fun _ _ ↦ by positivity) (fun t hts ↦ ?_) ha_step (fun t _ ↦ by
          dsimp [δ]; push_cast; field_simp [(by positivity : (0 : ℝ) < (t : ℝ) + 1).ne']; ring)
        fun t hts ↦ ?_
      · have hts' : (t : ℝ) + 1 ≤ s := by exact_mod_cast hts
        have h2 : 1 / (16 * (s : ℝ) ^ 2) ≤ (1 / (((t : ℝ) + 1) * ((t : ℝ) + 2))) / 4 := by
          rw [div_div, mul_comm _ 4]
          exact one_div_le_one_div_of_le (by positivity) (by nlinarith [Nat.cast_nonneg (α := ℝ) t])
        have hy_bd : -(1 / (((t : ℝ) + 1) * ((t : ℝ) + 2))) / 2 ≤ y (t + 1) - y t := by
          rw [hdiff_y, neg_div, neg_div, div_div, neg_le_neg_iff]
          exact one_div_le_one_div_of_le (by positivity) (by nlinarith [Nat.cast_nonneg (α := ℝ) t])
        rw [hdiff_a]; linarith [hδ_ub t hts.le]
      · have hgap_s := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < ((t + 1 : ℕ) : ℝ) + 1)
          (by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) t,
            (by exact_mod_cast hts : (t : ℝ) + 1 ≤ s), hs_ge2'] :
            ((t + 1 : ℕ) : ℝ) + 1 ≤ 16 * (s : ℝ) ^ 2)
        have hdu := hδ_ub (t + 1) hts; dsimp [a] at hdu ⊢; rw [neg_div]; linarith
    refine ⟨γ, ⟨by positivity, div_le_self (by norm_num)
      (by exact_mod_cast (by omega : 1 ≤ s - 1))⟩, w₁, ⟨by positivity, div_le_one_of_le₀
      (by linarith [one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ s) : (1 : ℝ) ≤ s) (n := 4)])
      (by positivity)⟩, 0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    have hzero : diminishingAscentIter sawP (sawG a y 0) 2 (-1) s = a s := saw_traj_zero ha0 hda
      hPa _ rfl (fun _ ↦ by simp [diminishingAscentIter_succ, projAscentStep_apply]) ha_step s
    dsimp only; rw [hs_eq, htraj, hzero, add_sub_cancel_left, sub_zero, Real.norm_of_nonneg
      (by positivity), Real.norm_of_nonneg (by positivity)]
    refine mul_lt_mul_of_pos_right ?_ (by positivity)
    dsimp [γ, δ]; rw [div_div_eq_mul_div, Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one]
    nlinarith only [hs_lam, hs_ge2']

/-- **Errata witness for `Lemma \ref{sufficient}` (Parts 2 & 4, `Metric.tex:240,242`)**. -/
theorem not_sufficient_const_without_contraction_bound : ∃ (Pz : Measure Unit)
      (_ : IsProbabilityMeasure Pz) (f : ℝ → ℝ → Unit → ℝ) (W Θ : Set ℝ) (P : ℝ → ℝ)
      (g : ℝ → ℝ → ℝ) (θ₀ c₀ ℓ_θθ ℓ η Dp : ℝ), TauCeti.IsConvexProj Θ P ∧ θ₀ ∈ Θ ∧ 0 ≤ c₀ ∧
      0 < ℓ_θθ ∧ 0 < η ∧ η < 1 ∧ 1 < (1 + c₀ * ℓ_θθ) * η ∧ 0 < ℓ ∧ 0 < Dp ∧ (∀ w ∈ W, ∀ θ,
      HasDerivAt (popRisk f Pz w) (g w θ) θ) ∧ (∀ w ∈ W, ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ‖g w θ₁ - g w θ₂‖
      ≤ ℓ_θθ * ‖θ₁ - θ₂‖) ∧ (∀ w₁ ∈ W, ∀ w₂ ∈ W, ∀ θ ∈ Θ, ‖g w₁ θ - g w₂ θ‖ ≤ ℓ * ‖w₁ - w₂‖) ∧
      (∀ s : ℕ, ∀ w ∈ W, primalPopRisk f Pz Θ w - popRisk f Pz w (constAscentIter P (g w) c₀ θ₀ s)
      ≤ Dp * η ^ s) ∧ (∀ lamP : ℝ, ∃ γ ∈ Set.Ioc (0 : ℝ) Dp, ∃ w₁ ∈ W, ∃ w₂ ∈ W,
      let s : ℕ := Nat.ceil (Real.log (Dp / γ) / Real.log (1 / η)); (lamP / γ) * ‖w₁ - w₂‖ <
      ‖constAscentIter P (g w₁) c₀ θ₀ s - constAscentIter P (g w₂) c₀ θ₀ s‖) := by
  let a : ℕ → ℝ := fun t ↦ -(1 / 2 : ℝ) ^ t; let y : ℕ → ℝ := fun t ↦ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ t
  have ha0 : a 0 = -1 := by simp [a]
  have ha_mono : Monotone a := fun _ _ h ↦
    neg_le_neg_iff.mpr (pow_le_pow_of_le_one (by norm_num) (by norm_num) h)
  have ha_neg (t : ℕ) : a t < 0 := by dsimp [a]; exact neg_lt_zero.mpr (by positivity)
  have hy_nn (t : ℕ) : 0 ≤ y t := by dsimp [y]; positivity
  have hdiff_a (t : ℕ) : a (t + 1) - a t = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ t := by
    dsimp [a]; rw [pow_succ']; ring
  have hdiff_y (t : ℕ) : y (t + 1) - y t = -(1 / 8 : ℝ) * (1 / 2 : ℝ) ^ t := by
    dsimp [y]; rw [pow_succ']; ring
  have hy_lip (t : ℕ) : |y (t + 1) - y t| ≤ a (t + 1) - a t := by
    rw [hdiff_y, hdiff_a, neg_mul, abs_neg, abs_of_nonneg (by positivity)]
    nlinarith only [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) t]
  have hy1 (t : ℕ) : y t + (a (t + 1) - a t) ≤ 1 := by
    rw [hdiff_a]; dsimp [y]
    linarith [pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (n := t)]
  obtain ⟨hP, hP_mono, hPa, _, hda, hd_add, hderiv, hgθ, hgw, hgap⟩ :=
    saw_setup ha_mono ha_neg hy_nn hy_lip hy1 ha0
  have ha_step (t : ℕ) : a t + 2 * y t = a (t + 1) := by dsimp [a, y]; rw [pow_succ']; ring
  have hstep_ge (t : ℕ) {u : ℝ} (hu1 : a t ≤ u) : a (t + 1) ≤ u + 2 * sawDeriv a y u := by
    rcases le_total 1 (⨅ k : ℕ, (y k + |u - a k|)) with h1 | h1
    · rw [show sawDeriv a y u = 1 from min_eq_left h1]
      linarith [ha_mono (Nat.zero_le t), ha0, ha_neg (t + 1)]
    · rw [show sawDeriv a y u = ⨅ k : ℕ, (y k + |u - a k|) from min_eq_right h1]
      have htwo : (a (t + 1) - u) / 2 ≤ ⨅ k : ℕ, (y k + |u - a k|) := le_ciInf fun k ↦ by
        rcases le_or_gt k t with hk | hk
        · rw [abs_of_nonneg (by linarith [ha_mono hk])]
          linarith [(abs_le.mp (abs_sub_le_sub_of_step hy_lip hk)).2, ha_step t]
        · have hak := ha_mono (by omega : t + 1 ≤ k)
          linarith [neg_le_abs (u - a k), abs_nonneg (u - a k), hy_nn k]
      linarith
  have hIter_ge (w : ℝ) (hw : w ∈ Set.Icc (0 : ℝ) 1) (s : ℕ) :
      a s ≤ constAscentIter sawP (sawG a y w) 2 (-1) s := by
    induction s with | zero => simp [a] | succ t ih =>
      rw [constAscentIter_succ, projAscentStep_apply, smul_eq_mul]
      refine (hPa (t + 1)).symm.trans_le (hP_mono ?_)
      change a (t + 1) ≤ _ + 2 * (sawDeriv a y _ + w); linarith [hstep_ge t ih, hw.1]
  refine ⟨Measure.dirac (), inferInstance, sawF a y, Set.Icc 0 1, Set.Icc (-1) 0, sawP, sawG a y,
    -1, 2, 1, 1, 1 / 2, 2, hP, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, fun w _ θ ↦ hderiv w θ, hgθ, hgw,
    fun s w hw ↦ ?_, fun lamP ↦ ?_⟩
  · simpa [a, neg_neg] using hgap w hw (hIter_ge w hw s)
      (constAscentIter_mem hP (sawG a y w) 2 (by norm_num : (-1 : ℝ) ∈ Set.Icc (-1) 0) s).2
  let s : ℕ := Nat.ceil (2 * max lamP 0 + 4); let γ : ℝ := 2 * (1 / 2 : ℝ) ^ s
  have hs_pos : 0 < s := Nat.cast_pos.mp <|
    show (0 : ℝ) < s by linarith [le_max_right lamP 0, Nat.le_ceil (2 * max lamP 0 + 4)]
  have hs_bd : 2 * lamP + 4 ≤ s :=
    (show 2 * lamP + 4 ≤ 2 * max lamP 0 + 4 by linarith [le_max_left lamP 0]).trans (Nat.le_ceil _)
  have hdiv (c : ℝ) : c / γ = (c / 2) * (2 : ℝ) ^ s := by
    dsimp [γ]; rw [div_mul_eq_div_div, div_pow, one_pow, div_div_eq_mul_div, div_one]
  have hs_eq : Nat.ceil (Real.log (2 / γ) / Real.log (1 / (1 / 2 : ℝ))) = s := by
    rw [show 2 / γ = (2 : ℝ) ^ s by simpa using hdiv 2, show (1 : ℝ) / (1 / 2 : ℝ) = 2 by norm_num,
      Real.log_pow, mul_div_cancel_right₀ _ (Real.log_pos (by norm_num)).ne', Nat.ceil_natCast]
  let w₁ : ℝ := (3 / 16 : ℝ) * (1 / 6 : ℝ) ^ s; let δ (t : ℕ) : ℝ := ((3 : ℝ) ^ t - 1) * w₁
  have hpow_ub (t : ℕ) (ht : t ≤ s) : ((3 : ℝ) ^ t - 1) * w₁ ≤ (3 / 16 : ℝ) * (1 / 2 : ℝ) ^ t := by
    have ht' : (3 : ℝ) ^ t - 1 ≤ (3 : ℝ) ^ s := by
      linarith [pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) ht]
    refine (mul_le_mul_of_nonneg_right ht' (by positivity)).trans ?_
    rw [show (3 : ℝ) ^ s * w₁ = (3 / 16 : ℝ) * (1 / 2 : ℝ) ^ s by
      dsimp [w₁]; rw [mul_left_comm, ← mul_pow]; norm_num]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) ht) (by norm_num)
  have htraj : constAscentIter sawP (sawG a y w₁) 2 (-1) s = a s + δ s := by
    refine saw_traj_eq (w := w₁) ha0 ha_mono hP hd_add _ (constAscentIter_zero _ _ _ _)
      (fun _ ↦ by simp [constAscentIter_succ, projAscentStep_apply]) (by dsimp [δ]; simp)
      (fun _ _ ↦ mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num))) (by positivity))
      (fun t hts ↦ (hpow_ub t hts.le).trans_eq (by rw [hdiff_a, hdiff_y]; ring)) ha_step
      (fun t _ ↦ by dsimp [δ]; rw [pow_succ']; ring) fun t hts ↦ by
        have h2 := hpow_ub (t + 1) hts; dsimp [δ, a] at h2 ⊢
        linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (t + 1)]
  refine ⟨γ, ⟨by positivity, mul_le_of_le_one_right (by norm_num)
    (pow_le_one₀ (by norm_num) (by norm_num))⟩, w₁, ⟨by positivity, (mul_le_of_le_one_right
    (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))).trans (by norm_num)⟩, 0,
    ⟨le_rfl, zero_le_one⟩, ?_⟩
  have hzero : constAscentIter sawP (sawG a y 0) 2 (-1) s = a s :=
    saw_traj_zero ha0 hda hPa _ (constAscentIter_zero _ _ _ _)
      (fun _ ↦ by simp [constAscentIter_succ, projAscentStep_apply]) ha_step s
  dsimp only; rw [hs_eq, htraj, hzero, add_sub_cancel_left, sub_zero, Real.norm_of_nonneg
    (by positivity), Real.norm_of_nonneg (mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num)))
    (by positivity))]; refine mul_lt_mul_of_pos_right ?_ (by positivity)
  have hmul : (1 + (s : ℝ) * (1 / 2 : ℝ)) * (2 : ℝ) ^ s ≤ (3 : ℝ) ^ s :=
    (mul_le_mul_of_nonneg_right (by
      simpa only [one_div, show (1 : ℝ) + 2⁻¹ = 3 / 2 by norm_num] using
        one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1 / 2) s) (by positivity)).trans_eq
      (by rw [← mul_pow, show (3 / 2 : ℝ) * 2 = 3 by norm_num])
  rw [hdiv lamP]; have h2pos : (1 : ℝ) < (2 : ℝ) ^ s := one_lt_pow₀ (by norm_num) hs_pos.ne'
  nlinarith only [hs_bd, hmul, h2pos]
end SufficientSharpness

/-! ### Nonconvex-nonconcave generalization bounds (`Lemma \ref{ncncp}`, `Theorem \ref{ncncpg}`) -/
section GeneralizationBounds

private lemma le_of_forall_pos_add_div_upTo {B C Dp X : ℝ} (hB : 0 ≤ B) (hDp : 0 < Dp)
    (hBDp : Real.sqrt B ≤ Dp) (hX : ∀ γ : ℝ, 0 < γ → γ ≤ Dp → X ≤ γ + B / γ + C) :
    X ≤ 2 * Real.sqrt B + C := by
  rcases hB.eq_or_lt with rfl | hBpos
  · rw [Real.sqrt_zero, mul_zero, zero_add]; exact le_of_forall_pos_lt_add fun δ hδ ↦ by
      have h := hX (min Dp (δ / 2)) (lt_min hDp (half_pos hδ)) (min_le_left _ _)
      rw [zero_div, add_zero] at h; linarith [min_le_right Dp (δ / 2)]
  · linarith [hX (Real.sqrt B) (Real.sqrt_pos.mpr hBpos) hBDp,
      (div_eq_iff (Real.sqrt_pos.mpr hBpos).ne').mpr (Real.mul_self_sqrt hB).symm]

private lemma aestronglyMeasurable_eval_of_continuousOn {α E₁ E₂ : Type*} [MeasurableSpace α]
    {μ : Measure α} [PseudoMetricSpace E₁] [SeminormedAddCommGroup E₂] {K₁ : Set E₁}
    (h : E₁ → α → E₂) {u : α → E₁} (hu : AEStronglyMeasurable u μ) (hu_mem : ∀ a, u a ∈ K₁)
    (hmeas : ∀ e ∈ K₁, AEStronglyMeasurable (fun a ↦ h e a) μ)
    (hcont : ∀ a, ContinuousOn (fun e ↦ h e a) K₁) :
    AEStronglyMeasurable (fun a ↦ h (u a) a) μ := by
  classical
  rcases isEmpty_or_nonempty α with _ | ⟨⟨a₀⟩⟩
  · exact (Measure.eq_zero_of_isEmpty μ) ▸ aestronglyMeasurable_zero_measure _
  have : Nonempty K₁ := ⟨u a₀, hu_mem a₀⟩
  have hproj (k : ℕ) y : ∃ e ∈ K₁, dist y e < Metric.infDist y K₁ + 1 / ((k : ℝ) + 1) := by
    have hlt := lt_add_of_pos_right (Metric.infDist y K₁) (by positivity : (0 : ℝ) < 1 / (k + 1))
    rw [Metric.infDist_eq_iInf] at hlt; obtain ⟨e, he⟩ := exists_lt_of_ciInf_lt hlt
    exact ⟨e.1, e.2, by simpa only [← Metric.infDist_eq_iInf] using he⟩
  let u' := hu.mk u; have hu' := hu.stronglyMeasurable_mk
  let s k : SimpleFunc α E₁ := (hu'.approx k).map fun y ↦ (hproj k y).choose
  refine aestronglyMeasurable_of_tendsto_ae (f := fun k a ↦ h (s k a) a) atTop (fun k ↦ ?_) ?_
  · rw [show (fun a ↦ h (s k a) a) = fun a ↦ ∑ e ∈ (s k).range, (s k ⁻¹' {e}).indicator
      (fun b ↦ h e b) a by ext a; symm; rw [Finset.sum_eq_single_of_mem (s k a)
        (SimpleFunc.mem_range_self _ _) (fun _ _ hne ↦ by simp [hne.symm])]; simp]
    exact Finset.aestronglyMeasurable_fun_sum _ fun e he ↦
      (hmeas e ((SimpleFunc.mem_range.mp he).choose_spec ▸ (hproj k _).choose_spec.1)).indicator
        ((s k).measurableSet_fiber e)
  · filter_upwards [hu.ae_eq_mk] with a ha
    have hbd k : dist (s k a) (u a) ≤ 2 * dist (hu'.approx k a) (u a) + 1 / ((k : ℝ) + 1) := by
      have h1 := (hproj k (hu'.approx k a)).choose_spec.2.trans_le
        (add_le_add (Metric.infDist_le_dist_of_mem (hu_mem a)) le_rfl)
      change dist ((hproj k (hu'.approx k a)).choose) (u a) ≤ _
      linarith [dist_triangle (hproj k (hu'.approx k a)).choose (hu'.approx k a) (u a),
        dist_comm (hproj k (hu'.approx k a)).choose (hu'.approx k a)]
    have hlim : Tendsto (fun k ↦ 2 * dist (hu'.approx k a) (u a) + 1 / ((k : ℝ) + 1)) atTop
        (𝓝 (2 * 0 + 0)) := ((tendsto_iff_dist_tendsto_zero.mp
          (ha ▸ hu'.tendsto_approx a)).const_mul 2).add tendsto_one_div_add_atTop_nhds_zero_nat
    exact ((hcont a (u a) (hu_mem a)).tendsto).comp (tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg) hbd (by
        simpa only [mul_zero, add_zero] using hlim)),
        Eventually.of_forall fun k ↦ (hproj k _).choose_spec.1⟩)
private lemma continuousOn_of_norm_sub_le {E₁ E₂ : Type*} [SeminormedAddCommGroup E₁]
    [SeminormedAddCommGroup E₂] {K : Set E₁} {φ : E₁ → E₂} {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ x ∈ K, ∀ y ∈ K, ‖φ x - φ y‖ ≤ L * ‖x - y‖) : ContinuousOn φ K :=
  ((lipschitzOnWith_iff_dist_le_mul (K := Real.toNNReal L)).mpr fun x hx y hy ↦ by
    simpa only [dist_eq_norm, Real.coe_toNNReal L hL] using h x hx y hy).continuousOn
private lemma measurePreserving_prodMk_dirac {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [SFinite μ] : MeasurePreserving (fun a : α ↦ (a, ())) μ (μ.prod (Measure.dirac ())) :=
  ⟨measurable_id'.prodMk measurable_const, by ext s hs; rw [Measure.map_apply
    (measurable_id'.prodMk measurable_const) hs, Measure.prod_apply_symm hs, lintegral_dirac]⟩
private lemma integrable_eval_prod_and_emp {E Z ΩA : Type*} [PseudoMetricSpace E]
    [MeasurableSpace Z] [MeasurableSpace ΩA] {Pz : Measure Z} [IsProbabilityMeasure Pz]
    {PA : Measure ΩA} [IsProbabilityMeasure PA] {n : ℕ} {K : Set E} {u : (Fin n → Z) × ΩA → E}
    {φ : E → Z → ℝ} {M : (Fin n → Z) × ΩA → ℝ} {e₀ : E} (hu : AEStronglyMeasurable u
    ((Measure.pi fun _ : Fin n ↦ Pz).prod PA)) (hu_mem : ∀ p, u p ∈ K) (hφ_meas : ∀ e ∈ K,
    AEStronglyMeasurable (φ e) Pz) (hφ_int : Integrable (φ e₀) Pz) (hφ_cont : ∀ z, ContinuousOn
    (fun e ↦ φ e z) K) (hM : Integrable M ((Measure.pi fun _ : Fin n ↦ Pz).prod PA))
    (hpt : ∀ p z, ‖φ (u p) z‖ ≤ ‖φ e₀ z‖ + M p) : Integrable (fun q : ((Fin n → Z) × ΩA) × Z ↦
    φ (u q.1) q.2) (((Measure.pi fun _ : Fin n ↦ Pz).prod PA).prod Pz) ∧ ∀ i : Fin n, Integrable
    (fun p : (Fin n → Z) × ΩA ↦ φ (u p) (p.1 i)) ((Measure.pi fun _ : Fin n ↦ Pz).prod PA) :=
  ⟨((measurePreserving_snd.integrable_comp_of_integrable hφ_int.norm).add
      (measurePreserving_fst.integrable_comp_of_integrable hM)).mono'
      (aestronglyMeasurable_eval_of_continuousOn (fun e (q : ((Fin n → Z) × ΩA) × Z) ↦ φ e q.2)
        (hu.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst) (fun q ↦ hu_mem q.1)
        (fun e he ↦ (hφ_meas e he).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
        fun q ↦ hφ_cont q.2) (Eventually.of_forall fun q ↦ hpt q.1 q.2), fun i ↦
    let hmp := (measurePreserving_eval (fun _ : Fin n ↦ Pz) i).comp
      (measurePreserving_fst (μ := Measure.pi fun _ : Fin n ↦ Pz) (ν := PA))
    ((hmp.integrable_comp_of_integrable hφ_int.norm).add hM).mono'
      (aestronglyMeasurable_eval_of_continuousOn (fun e (p : (Fin n → Z) × ΩA) ↦ φ e (p.1 i)) hu
        hu_mem (fun e he ↦ (hφ_meas e he).comp_quasiMeasurePreserving hmp.quasiMeasurePreserving)
        fun p ↦ hφ_cont (p.1 i)) (Eventually.of_forall fun p ↦ hpt p (p.1 i))⟩

section WithVariables
variable {Hw Hθ Z ΩA : Type*} [SeminormedAddCommGroup Hw] [SeminormedAddCommGroup Hθ]
  [MeasurableSpace Z] [MeasurableSpace ΩA] {Pz : Measure Z} [IsProbabilityMeasure Pz]
  {PA : Measure ΩA} [IsProbabilityMeasure PA] {f : Hw → Hθ → Z → ℝ} {W : Set Hw} {Θ : Set Hθ}
  {n : ℕ} {alg : (Fin n → Z) → ΩA → Hw × Hθ}

private lemma primalPopRisk_lipschitzOn_of_oracle {Dp lamP L : ℝ} (hDp : 0 < Dp)
    (hPop : IsPopMaxOracleUpTo f Pz W Θ Dp lamP) (hBddPop : ∀ w ∈ W, BddAbove ((fun θ ↦ popRisk f
    Pz w θ) '' Θ)) (hLip : ∀ w₁ ∈ W, ∀ w₂ ∈ W, ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ∀ z : Z, |f w₁ θ₁ z - f w₂ θ₂
    z| ≤ L * (‖w₁ - w₂‖ + ‖θ₁ - θ₂‖)) (hfInt : ∀ w ∈ W, ∀ θ ∈ Θ, Integrable (f w θ) Pz) :
    ∀ w₁ ∈ W, ∀ w₂ ∈ W, |primalPopRisk f Pz Θ w₁ - primalPopRisk f Pz Θ w₂| ≤ L * ‖w₁ - w₂‖ := by
  have hone w₁ (hw₁ : w₁ ∈ W) w₂ (hw₂ : w₂ ∈ W) :
      primalPopRisk f Pz Θ w₁ - primalPopRisk f Pz Θ w₂ ≤ L * ‖w₁ - w₂‖ :=
    le_of_forall_pos_lt_add fun δ hδ ↦ by
      obtain ⟨θP, hmem, hgap, _⟩ := hPop.2 (min Dp (δ / 2)) (lt_min hDp (half_pos hδ))
        (min_le_left _ _)
      have hle₂ : popRisk f Pz w₂ (θP w₁) ≤ primalPopRisk f Pz Θ w₂ :=
        le_csSup (hBddPop w₂ hw₂) ⟨θP w₁, hmem w₁ hw₁, rfl⟩
      have hdiff : |popRisk f Pz w₁ (θP w₁) - popRisk f Pz w₂ (θP w₁)| ≤ L * ‖w₁ - w₂‖ := by
        rw [popRisk_def, popRisk_def, ← integral_sub (hfInt w₁ hw₁ _ (hmem w₁ hw₁))
          (hfInt w₂ hw₂ _ (hmem w₁ hw₁)), ← Real.norm_eq_abs]
        have hm := integral_mono ((hfInt w₁ hw₁ _ (hmem w₁ hw₁)).sub
          (hfInt w₂ hw₂ _ (hmem w₁ hw₁))).norm (integrable_const (L * ‖w₁ - w₂‖)) fun z ↦ by
            simpa only [Pi.sub_apply, Real.norm_eq_abs, sub_self, norm_zero, add_zero] using
              hLip w₁ hw₁ w₂ hw₂ _ (hmem w₁ hw₁) _ (hmem w₁ hw₁) z
        rw [integral_const, smul_eq_mul, probReal_univ, one_mul] at hm
        exact (norm_integral_le_integral_norm _).trans hm
      linarith [hgap w₁ hw₁, (abs_le.mp hdiff).2,
        (min_le_right Dp (δ / 2)).trans_lt (half_lt_self hδ)]
  intro w₁ hw₁ w₂ hw₂; have h2 := hone w₂ hw₂ w₁ hw₁; rw [norm_sub_rev] at h2
  exact abs_le.mpr ⟨by linarith, hone w₁ hw₁ w₂ hw₂⟩

private lemma integrable_primalPopRisk_prod_of_oracle {Dp lamP L : ℝ} (hL : 0 ≤ L) (hDp : 0 < Dp)
    (hW : ∀ S ω, (alg S ω).1 ∈ W) (hPop : IsPopMaxOracleUpTo f Pz W Θ Dp lamP) (hBddPop : ∀ w ∈ W,
    BddAbove ((fun θ ↦ popRisk f Pz w θ) '' Θ)) (hLip : ∀ w₁ ∈ W, ∀ w₂ ∈ W, ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ,
    ∀ z : Z, |f w₁ θ₁ z - f w₂ θ₂ z| ≤ L * (‖w₁ - w₂‖ + ‖θ₁ - θ₂‖)) (hAlgMeasProd :
    AEStronglyMeasurable (fun p : (Fin n → Z) × ΩA ↦ (alg p.1 p.2).1) ((Measure.pi fun _ : Fin n ↦
    Pz).prod PA)) (hAlgBound : Integrable (fun p : (Fin n → Z) × ΩA ↦ ‖(alg p.1 p.2).1‖)
    ((Measure.pi fun _ : Fin n ↦ Pz).prod PA)) (hfInt : ∀ w ∈ W, ∀ θ ∈ Θ, Integrable (f w θ) Pz) :
    Integrable (fun p : (Fin n → Z) × ΩA ↦ primalPopRisk f Pz Θ (alg p.1 p.2).1)
      ((Measure.pi fun _ : Fin n ↦ Pz).prod PA) := by
  let w₀ := (alg (fun _ ↦ (nonempty_of_isProbabilityMeasure Pz).some)
    (nonempty_of_isProbabilityMeasure PA).some).1
  have hLipP := primalPopRisk_lipschitzOn_of_oracle hDp hPop hBddPop hLip hfInt
  refine ((hAlgBound.add (integrable_const ‖w₀‖)).const_mul L |>.add
    (integrable_const |primalPopRisk f Pz Θ w₀|)).mono' (aestronglyMeasurable_eval_of_continuousOn
      (fun w (_ : (Fin n → Z) × ΩA) ↦ primalPopRisk f Pz Θ w) hAlgMeasProd (fun p ↦ hW p.1 p.2)
      (fun _ _ ↦ aestronglyMeasurable_const) fun _ ↦ continuousOn_of_norm_sub_le hL
        fun w₁ hw₁ w₂ hw₂ ↦ by simpa only [Real.norm_eq_abs] using hLipP w₁ hw₁ w₂ hw₂)
    (Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_eq_abs]; dsimp only [Pi.add_apply]
  have h1 := (abs_sub_abs_le_abs_sub (primalPopRisk f Pz Θ (alg p.1 p.2).1)
    (primalPopRisk f Pz Θ w₀)).trans (hLipP _ (hW p.1 p.2) w₀ (hW _ _))
  have h2 := mul_le_mul_of_nonneg_left (norm_sub_le (alg p.1 p.2).1 w₀) hL
  linarith [abs_nonneg (primalPopRisk f Pz Θ (alg p.1 p.2).1), norm_nonneg (alg p.1 p.2).1,
    norm_nonneg w₀, abs_nonneg (primalPopRisk f Pz Θ w₀)]
private lemma virtual_oracle_gen_bound {θP : Hw → Hθ} {L C ε : ℝ} (hn : 1 ≤ n) (hL : 0 ≤ L)
    (hC : 0 ≤ C) (hW : ∀ S ω, (alg S ω).1 ∈ W) (hθP_mem : ∀ w ∈ W, θP w ∈ Θ) (hSens : ∀ w ∈ W,
    ∀ w' ∈ W, ‖θP w - θP w'‖ ≤ C * ‖w - w'‖) (hLip : ∀ w₁ ∈ W, ∀ w₂ ∈ W, ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ,
    ∀ z : Z, |f w₁ θ₁ z - f w₂ θ₂ z| ≤ L * (‖w₁ - w₂‖ + ‖θ₁ - θ₂‖)) (hStab : IsStableAlg ε PA alg)
    (hAlgMeasS : ∀ S, AEStronglyMeasurable (fun ω ↦ (alg S ω).1) PA) (hAlgMeasProd :
    AEStronglyMeasurable (fun p : (Fin n → Z) × ΩA ↦ (alg p.1 p.2).1) ((Measure.pi fun _ : Fin n ↦
    Pz).prod PA)) (hAlgBound : Integrable (fun p : (Fin n → Z) × ΩA ↦ ‖(alg p.1 p.2).1‖)
    ((Measure.pi fun _ : Fin n ↦ Pz).prod PA)) (hIntNorm : ∀ S S' : Fin n → Z, Neighboring S S' →
    Integrable (fun ω ↦ ‖(alg S ω).1 - (alg S' ω).1‖) PA) (hfMeas : ∀ w ∈ W, ∀ θ ∈ Θ,
    AEStronglyMeasurable (f w θ) Pz) (hfInt : ∀ w ∈ W, ∀ θ ∈ Θ, Integrable (f w θ) Pz) :
    Integrable (fun p : (Fin n → Z) × ΩA ↦ popRisk f Pz (alg p.1 p.2).1 (θP (alg p.1 p.2).1))
      ((Measure.pi fun _ : Fin n ↦ Pz).prod PA) ∧ Integrable (fun p : (Fin n → Z) × ΩA ↦ empRisk f
      p.1 (alg p.1 p.2).1 (θP (alg p.1 p.2).1)) ((Measure.pi fun _ : Fin n ↦ Pz).prod PA) ∧
      |genErrPrimalRiskMin (fun (x : WithLp 1 (Hw × Hθ)) z ↦ f x.fst x.snd z) Pz PA
        (fun S ω ↦ WithLp.toLp 1 ((alg S ω).1, θP (alg S ω).1))| ≤ L * (ε * (1 + C)) := by
  have : Fact (1 ≤ (1 : ENNReal)) := ⟨le_rfl⟩
  let algBar S ω : WithLp 1 (Hw × Hθ) := WithLp.toLp 1 ((alg S ω).1, θP (alg S ω).1)
  have hPt S S' ω : ‖algBar S ω - algBar S' ω‖ ≤ (1 + C) * ‖(alg S ω).1 - (alg S' ω).1‖ := by
    rw [WithLp.prod_norm_eq_of_L1, WithLp.sub_fst, WithLp.sub_snd, WithLp.toLp_fst, WithLp.toLp_snd,
      WithLp.toLp_fst, WithLp.toLp_snd]; linarith [hSens _ (hW S ω) _ (hW S' ω)]
  have hIntBar S S' (hnb : Neighboring S S') : Integrable (fun ω ↦ ‖algBar S ω - algBar S' ω‖) PA :=
    let hm R := aestronglyMeasurable_eval_of_continuousOn (fun w (_ : ΩA) ↦ WithLp.toLp 1
      (w, θP w)) (hAlgMeasS R) (fun ω ↦ hW R ω) (fun _ _ ↦ aestronglyMeasurable_const) fun _ ↦
      (WithLp.prod_continuous_toLp 1 Hw Hθ).continuousOn.comp (continuousOn_id.prodMk
      (continuousOn_of_norm_sub_le hC hSens)) (mapsTo_univ _ _)
    ((hIntNorm S S' hnb).const_mul (1 + C)).mono' ((hm S).sub (hm S')).norm
      (Eventually.of_forall fun ω ↦ (Real.norm_of_nonneg (norm_nonneg _)).trans_le (hPt S S' ω))
  have hStabBar : IsStableMinAlg (ε * (1 + C)) PA algBar :=
    isStableMinAlg_iff.mpr ⟨mul_nonneg hStab.1 (by linarith), fun S S' hnb ↦ by
      have hm := integral_mono (hIntBar S S' hnb) ((hIntNorm S S' hnb).const_mul (1 + C)) (hPt S S')
      rw [integral_const_mul] at hm; exact hm.trans ((mul_le_mul_of_nonneg_left (hStab.2 S S' hnb).1
        (by linarith)).trans_eq (mul_comm _ _))⟩
  let w₀ := (alg (fun _ ↦ (nonempty_of_isProbabilityMeasure Pz).some)
    (nonempty_of_isProbabilityMeasure PA).some).1
  have hLipW w₁ w₂ (hw₁ : w₁ ∈ W) (hw₂ : w₂ ∈ W) z :
      |f w₁ (θP w₁) z - f w₂ (θP w₂) z| ≤ L * (1 + C) * ‖w₁ - w₂‖ := by
    linarith [hLip w₁ hw₁ w₂ hw₂ _ (hθP_mem w₁ hw₁) _ (hθP_mem w₂ hw₂) z,
      mul_le_mul_of_nonneg_left (add_le_add_left (hSens w₁ hw₁ w₂ hw₂) ‖w₁ - w₂‖) hL]
  obtain ⟨hIntPop, hIntEmp⟩ := integrable_eval_prod_and_emp (φ := fun w z ↦ f w (θP w) z)
    (e₀ := w₀) hAlgMeasProd (fun p ↦ hW p.1 p.2) (fun w hw ↦ hfMeas w hw _ (hθP_mem w hw))
    (hfInt w₀ (hW _ _) _ (hθP_mem w₀ (hW _ _))) (fun z ↦ continuousOn_of_norm_sub_le
      (L := L * (1 + C)) (by positivity) fun w₁ hw₁ w₂ hw₂ ↦ by
        simpa only [Real.norm_eq_abs] using hLipW w₁ w₂ hw₁ hw₂ z)
    ((hAlgBound.add (integrable_const ‖w₀‖)).const_mul (L * (1 + C))) fun p z ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]; dsimp only [Pi.add_apply]
      have h1 := (abs_sub_abs_le_abs_sub (f (alg p.1 p.2).1 (θP (alg p.1 p.2).1) z)
        (f w₀ (θP w₀) z)).trans (hLipW _ w₀ (hW p.1 p.2) (hW _ _) z)
      have h2 := mul_le_mul_of_nonneg_left (norm_sub_le (alg p.1 p.2).1 w₀)
        (by positivity : 0 ≤ L * (1 + C))
      linarith
  refine ⟨by simpa only [popRisk_def, algBar, WithLp.toLp_fst, WithLp.toLp_snd] using
      hIntPop.integral_prod_left, by simpa only [empRisk_def, algBar, WithLp.toLp_fst,
      WithLp.toLp_snd] using (integrable_finsetSum Finset.univ fun i _ ↦ hIntEmp i).const_mul _,
    thm_hardt (Hw := WithLp 1 (Hw × Hθ)) (W := {x : WithLp 1 (Hw × Hθ) | x.fst ∈ W ∧ x.snd ∈ Θ})
      (alg := algBar) hn hL (fun S ω ↦ ⟨hW S ω, hθP_mem _ (hW S ω)⟩) (fun x₁ h₁ x₂ h₂ z ↦ by
        rw [WithLp.prod_norm_eq_of_L1, WithLp.sub_fst, WithLp.sub_snd]
        exact hLip x₁.fst h₁.1 x₂.fst h₂.1 x₁.snd h₁.2 x₂.snd h₂.2 z)
      hStabBar hIntPop hIntEmp hIntBar⟩

/-- **Bounded-accuracy `Lemma \ref{ncncp}` (`Metric.tex:257-262`, `Appendix.tex:334-346`)**. -/
theorem lemma_ncncp_upTo {Dp lamP L ε : ℝ} (hn : 1 ≤ n) (hL : 0 ≤ L) (hDp : 0 < Dp)
    (hBDp : Real.sqrt (L * lamP * ε) ≤ Dp) (hW : ∀ S ω, (alg S ω).1 ∈ W) (hPop : IsPopMaxOracleUpTo
    f Pz W Θ Dp lamP) (hBddPop : ∀ w ∈ W, BddAbove ((fun θ ↦ popRisk f Pz w θ) '' Θ)) (hBddEmp :
    ∀ S : Fin n → Z, ∀ w ∈ W, BddAbove ((fun θ ↦ empRisk f S w θ) '' Θ)) (hLip : ∀ w₁ ∈ W, ∀ w₂ ∈
    W, ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ∀ z : Z, |f w₁ θ₁ z - f w₂ θ₂ z| ≤ L * (‖w₁ - w₂‖ + ‖θ₁ - θ₂‖))
    (hStab : IsStableAlg ε PA alg) (hAlgMeasS : ∀ S, AEStronglyMeasurable (fun ω ↦ (alg S ω).1) PA)
    (hAlgMeasProd : AEStronglyMeasurable (fun p : (Fin n → Z) × ΩA ↦ (alg p.1 p.2).1) ((Measure.pi
    fun _ : Fin n ↦ Pz).prod PA)) (hAlgBound : Integrable (fun p : (Fin n → Z) × ΩA ↦ ‖(alg p.1
    p.2).1‖) ((Measure.pi fun _ : Fin n ↦ Pz).prod PA)) (hIntNorm : ∀ S S' : Fin n → Z, Neighboring
    S S' → Integrable (fun ω ↦ ‖(alg S ω).1 - (alg S' ω).1‖) PA) (hfMeas : ∀ w ∈ W, ∀ θ ∈ Θ,
    AEStronglyMeasurable (f w θ) Pz) (hfInt : ∀ w ∈ W, ∀ θ ∈ Θ, Integrable (f w θ) Pz)
    (hIntEmpRisk : Integrable (fun p : (Fin n → Z) × ΩA ↦ primalEmpRisk f Θ p.1 (alg p.1 p.2).1)
    ((Measure.pi fun _ : Fin n ↦ Pz).prod PA)) : genErrPrimalRisk f Pz Θ PA alg ≤ L * ε + 2 *
      Real.sqrt (L * lamP * ε) := by
  let PS := Measure.pi fun _ : Fin n ↦ Pz
  have hIntPop := integrable_primalPopRisk_prod_of_oracle hL hDp hW hPop hBddPop hLip hAlgMeasProd
    hAlgBound hfInt
  refine (le_of_forall_pos_add_div_upTo (mul_nonneg (mul_nonneg hL hPop.1.le) hStab.1) hDp hBDp
    fun γ hγ hγD ↦ ?_).trans_eq (add_comm _ _)
  obtain ⟨θP, hθP_mem, hθP_gap, hθP_sens⟩ := hPop.2 γ hγ hγD
  obtain ⟨hPopθ, hEmpθ, hHardt⟩ := virtual_oracle_gen_bound hn hL (div_nonneg hPop.1.le hγ.le)
    hW hθP_mem hθP_sens hLip hStab hAlgMeasS hAlgMeasProd hAlgBound hIntNorm hfMeas hfInt
  let dL (p : (Fin n → Z) × ΩA) :=
    primalPopRisk f Pz Θ (alg p.1 p.2).1 - primalEmpRisk f Θ p.1 (alg p.1 p.2).1
  let dR (p : (Fin n → Z) × ΩA) := popRisk f Pz (alg p.1 p.2).1 (θP (alg p.1 p.2).1) -
    empRisk f p.1 (alg p.1 p.2).1 (θP (alg p.1 p.2).1)
  have hLint : Integrable dL (PS.prod PA) := hIntPop.sub hIntEmpRisk
  have hRint : Integrable dR (PS.prod PA) := hPopθ.sub hEmpθ
  have hmono : ∫ p, dL p ∂(PS.prod PA) ≤ ∫ p, (dR p + γ) ∂(PS.prod PA) :=
    integral_mono hLint (hRint.add (integrable_const γ)) fun p ↦ by
      have h2 : empRisk f p.1 (alg p.1 p.2).1 (θP (alg p.1 p.2).1) ≤
          primalEmpRisk f Θ p.1 (alg p.1 p.2).1 :=
        le_csSup (hBddEmp p.1 _ (hW p.1 p.2)) ⟨θP _, hθP_mem _ (hW p.1 p.2), rfl⟩
      dsimp only [dL, dR]; linarith [hθP_gap _ (hW p.1 p.2)]
  rw [integral_add hRint (integrable_const γ), integral_const, smul_eq_mul, probReal_univ, one_mul,
    integral_prod dL hLint, integral_prod dR hRint] at hmono
  have hGen : (∫ S, ∫ ω, dR (S, ω) ∂PA ∂PS) ≤ L * (ε * (1 + lamP / γ)) := by
    have h0 := (le_abs_self _).trans hHardt
    simp only [genErrPrimalRiskMin_def, popRiskMin_apply, empRiskMin_apply, WithLp.toLp_fst,
      WithLp.toLp_snd] at h0; simpa only [dR, popRisk_def, empRisk_def] using h0
  rw [genErrPrimalRisk_def]; change (∫ S, ∫ ω, dL (S, ω) ∂PA ∂PS) ≤ _
  linarith [show L * (ε * (1 + lamP / γ)) + γ = γ + (L * lamP * ε) / γ + L * ε by
    field_simp [hγ.ne']; ring]

/-- **Lemma `ncncp` (`Metric.tex:257-262`, `Appendix.tex:334-346`)**:
`ζ_{gen}^P(A) ≤ L * ε + 2 * Real.sqrt (L * λp * ε)` (restoring the factor of `2`). -/
theorem lemma_ncncp {lamP L ε : ℝ} (hn : 1 ≤ n) (hL : 0 ≤ L) (hW : ∀ S ω, (alg S ω).1 ∈ W)
    (hPop : IsPopMaxOracle f Pz W Θ lamP) (hBddPop : ∀ w ∈ W, BddAbove ((fun θ ↦ popRisk f Pz w θ)
    '' Θ)) (hBddEmp : ∀ S : Fin n → Z, ∀ w ∈ W, BddAbove ((fun θ ↦ empRisk f S w θ) '' Θ))
    (hLip : ∀ w₁ ∈ W, ∀ w₂ ∈ W, ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ∀ z : Z, |f w₁ θ₁ z - f w₂ θ₂ z| ≤ L *
    (‖w₁ - w₂‖ + ‖θ₁ - θ₂‖)) (hStab : IsStableAlg ε PA alg) (hAlgMeasS : ∀ S,
    AEStronglyMeasurable (fun ω ↦ (alg S ω).1) PA) (hAlgMeasProd : AEStronglyMeasurable (fun p :
    (Fin n → Z) × ΩA ↦ (alg p.1 p.2).1) ((Measure.pi fun _ : Fin n ↦ Pz).prod PA)) (hAlgBound :
    Integrable (fun p : (Fin n → Z) × ΩA ↦ ‖(alg p.1 p.2).1‖) ((Measure.pi fun _ : Fin n ↦
    Pz).prod PA)) (hIntNorm : ∀ S S' : Fin n → Z, Neighboring S S' → Integrable (fun ω ↦ ‖(alg S
    ω).1 - (alg S' ω).1‖) PA) (hfMeas : ∀ w ∈ W, ∀ θ ∈ Θ, AEStronglyMeasurable (f w θ) Pz)
    (hfInt : ∀ w ∈ W, ∀ θ ∈ Θ, Integrable (f w θ) Pz) (hIntEmpRisk : Integrable (fun p :
    (Fin n → Z) × ΩA ↦ primalEmpRisk f Θ p.1 (alg p.1 p.2).1) ((Measure.pi fun _ : Fin n ↦
    Pz).prod PA)) : genErrPrimalRisk f Pz Θ PA alg ≤ L * ε + 2 * Real.sqrt (L * lamP * ε) :=
  lemma_ncncp_upTo hn hL (by positivity : (0 : ℝ) < Real.sqrt (L * lamP * ε) + 1) (by linarith)
    hW (hPop.upTo _) hBddPop hBddEmp hLip hStab hAlgMeasS hAlgMeasProd hAlgBound hIntNorm hfMeas
    hfInt hIntEmpRisk

section Ncncpg
variable [MeasurableSpace Hθ] [BorelSpace Hθ] [SecondCountableTopology Hθ]

omit [SeminormedAddCommGroup Hw] in
/-- **Primal-min gap bound under `Assumption \ref{oracle2}`**. -/
theorem thm_ncncpg_primalMinError_upTo {wStar : Hw} {De lamE L : ℝ} (hn : 1 ≤ n) (hL : 0 ≤ L)
    (hDe : 0 < De) (hBDe : Real.sqrt (L * lamE / (n : ℝ)) ≤ De) (hwStar : wStar ∈ W)
    (hMinStar : IsMinOn (primalPopRisk f Pz Θ) W wStar) (hEmp : IsEmpMaxOracleUpTo f Θ n wStar De
    lamE) (hBddPopStar : BddAbove ((fun θ ↦ popRisk f Pz wStar θ) '' Θ)) (hBddW : ∀ S : Fin n → Z,
    BddBelow (primalEmpRisk f Θ S '' W)) (hLipStar : ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ∀ z : Z, |f wStar θ₁ z - f
    wStar θ₂ z| ≤ L * ‖θ₁ - θ₂‖) (hfMeasStar : ∀ θ ∈ Θ, AEStronglyMeasurable (f wStar θ) Pz)
    (hfIntStar : ∀ θ ∈ Θ, Integrable (f wStar θ) Pz) (hIntMin : Integrable (fun S : Fin n → Z ↦
    sInf (primalEmpRisk f Θ S '' W) - sInf (primalPopRisk f Pz Θ '' W)) (Measure.pi fun _ : Fin n ↦
    Pz)) : ∫ S, (sInf (primalEmpRisk f Θ S '' W) - sInf (primalPopRisk f Pz Θ '' W)) ∂(Measure.pi
      fun _ : Fin n ↦ Pz) ≤ 2 * Real.sqrt (L * lamE / (n : ℝ)) := by
  let PS := Measure.pi fun _ : Fin n ↦ Pz
  let S₀ : Fin n → Z := fun _ ↦ (nonempty_of_isProbabilityMeasure Pz).some
  have hInfPopEq : sInf (primalPopRisk f Pz Θ '' W) = primalPopRisk f Pz Θ wStar :=
    IsLeast.csInf_eq ⟨⟨wStar, hwStar, rfl⟩, fun _ ⟨w, hw, h⟩ ↦ h ▸ hMinStar hw⟩
  refine (le_of_forall_pos_add_div_upTo (div_nonneg (mul_nonneg hL hEmp.1.le) (Nat.cast_nonneg n))
    hDe hBDe fun γ hγ hγD ↦ ?_).trans_eq (add_zero _)
  obtain ⟨θE, hθE_meas, hθE_mem, hθE_gap, hθE_nb⟩ := hEmp.2 γ hγ hγD
  have hθE_dist (S : Fin n → Z) : ‖θE S - θE S₀‖ ≤ lamE / γ := by
    let seq : ℕ → (Fin n → Z) := fun k i ↦ if i.1 < k then S i else S₀ i
    have hch (k : ℕ) (hk : k ≤ n) : ‖θE (seq k) - θE S₀‖ ≤ (k : ℝ) * (lamE / ((n : ℝ) * γ)) := by
      induction k with | zero => simp [seq] | succ k ih =>
        have hnb : Neighboring (seq k) (seq (k + 1)) := ⟨⟨k, hk⟩, fun j hj ↦ by
          have hne : j.1 ≠ k := fun h ↦ hj (Fin.ext h); dsimp only [seq]
          split_ifs with h1 h2 h2 <;> first | rfl | omega⟩
        push_cast; linarith [norm_sub_rev (θE (seq (k + 1))) _ ▸ hθE_nb _ _ hnb,
          norm_sub_le_norm_sub_add_norm_sub (θE (seq (k + 1))) (θE (seq k)) (θE S₀),
          ih (Nat.le_of_succ_le hk)]
    exact ((show seq n = S from funext fun i ↦ by simp [seq, i.isLt]) ▸ hch n le_rfl).trans_eq
      (by field_simp [(Nat.cast_ne_zero.mpr (by omega) : (n : ℝ) ≠ 0), hγ.ne'])
  obtain ⟨hIntPop, hIntEmp⟩ := integrable_eval_prod_and_emp (PA := Measure.dirac ())
    (u := fun p : (Fin n → Z) × Unit ↦ θE p.1) (φ := fun θ z ↦ f wStar θ z) (e₀ := θE S₀)
    (hθE_meas.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)
    (fun p ↦ hθE_mem p.1) hfMeasStar (hfIntStar _ (hθE_mem S₀))
    (fun z ↦ continuousOn_of_norm_sub_le hL fun θ₁ h₁ θ₂ h₂ ↦ by
      simpa only [Real.norm_eq_abs] using hLipStar θ₁ h₁ θ₂ h₂ z)
    (integrable_const (L * (lamE / γ))) fun p z ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]; linarith [abs_sub_abs_le_abs_sub (f wStar (θE p.1) z)
        (f wStar (θE S₀) z), (hLipStar _ (hθE_mem p.1) _ (hθE_mem S₀) z).trans
        (mul_le_mul_of_nonneg_left (hθE_dist p.1) hL)]
  have hHardt := hardt_stability_bound (U := Hθ) (K := Θ) (g := fun θ z ↦ f wStar θ z)
    (PA := Measure.dirac ()) (alg := fun S (_ : Unit) ↦ θE S) (Lbar := L)
    (ε := lamE / ((n : ℝ) * γ)) hn hL (div_nonneg hEmp.1.le (by positivity))
    (fun S _ ↦ hθE_mem S) hLipStar (fun S S' hnb ↦ by rw [integral_dirac]; exact hθE_nb S S' hnb)
    hIntPop hIntEmp (fun _ _ _ ↦ integrable_const _)
  have hPopS : Integrable (fun S ↦ popRisk f Pz wStar (θE S)) PS := by
    simpa only [Function.comp_def, popRisk_def] using
      (measurePreserving_prodMk_dirac PS).integrable_comp_of_integrable hIntPop.integral_prod_left
  have hEmpS : Integrable (fun S ↦ empRisk f S wStar (θE S)) PS := by
    simpa only [Function.comp_def, empRisk_def] using
      (measurePreserving_prodMk_dirac PS).integrable_comp_of_integrable
        ((integrable_finsetSum Finset.univ fun i _ ↦ hIntEmp i).const_mul (n : ℝ)⁻¹)
  have hGen : ∫ S, (empRisk f S wStar (θE S) - popRisk f Pz wStar (θE S)) ∂PS ≤
      L * (lamE / ((n : ℝ) * γ)) := by
    rw [genErrPrimalRiskMin_def] at hHardt
    simp only [popRiskMin_apply, empRiskMin_apply, integral_dirac] at hHardt
    have hneg := neg_le.mp (abs_le.mp hHardt).1; rw [← integral_neg] at hneg
    simpa only [popRisk_def, empRisk_def, neg_sub] using hneg
  have hDiff : Integrable (fun S ↦ empRisk f S wStar (θE S) - popRisk f Pz wStar (θE S)) PS :=
    hEmpS.sub hPopS
  have hmono : ∫ S, (sInf (primalEmpRisk f Θ S '' W) - sInf (primalPopRisk f Pz Θ '' W)) ∂PS ≤
      ∫ S, (empRisk f S wStar (θE S) - popRisk f Pz wStar (θE S) + γ) ∂PS :=
    integral_mono hIntMin (hDiff.add (integrable_const γ)) fun S ↦ by
      have h1 := csInf_le (hBddW S) ⟨wStar, hwStar, rfl⟩; have h2 := hθE_gap S
      have h3 : popRisk f Pz wStar (θE S) ≤ primalPopRisk f Pz Θ wStar :=
        le_csSup hBddPopStar ⟨θE S, hθE_mem S, rfl⟩
      rw [hInfPopEq]; linarith
  rw [integral_add hDiff (integrable_const γ), integral_const, smul_eq_mul, probReal_univ, one_mul]
    at hmono
  linarith [show L * (lamE / ((n : ℝ) * γ)) + γ = γ + (L * lamE / (n : ℝ)) / γ + 0 by ring]

/-- **Bounded-accuracy `Theorem \ref{ncncpg}` (`Metric.tex:264-267`)**. -/
theorem thm_ncncpg_upTo {wStar : Hw} {Dp De lamP lamE L : ℝ} (hn : 1 ≤ n) (hL : 0 ≤ L)
    (hDp : 0 < Dp) (hDe : 0 < De) (hBDe : Real.sqrt (L * lamE / (n : ℝ)) ≤ De) (hW : ∀ S ω, (alg
    S ω).1 ∈ W) (hwStar : wStar ∈ W) (hMinStar : IsMinOn (primalPopRisk f Pz Θ) W wStar) (hPop :
    IsPopMaxOracleUpTo f Pz W Θ Dp lamP) (hEmp : IsEmpMaxOracleUpTo f Θ n wStar De lamE) (hBddPop :
    ∀ w ∈ W, BddAbove ((fun θ ↦ popRisk f Pz w θ) '' Θ)) (hBddW : ∀ S : Fin n → Z, BddBelow
    (primalEmpRisk f Θ S '' W)) (hLip : ∀ w₁ ∈ W, ∀ w₂ ∈ W, ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ∀ z : Z, |f w₁ θ₁
    z - f w₂ θ₂ z| ≤ L * (‖w₁ - w₂‖ + ‖θ₁ - θ₂‖)) (hAlgMeasProd : AEStronglyMeasurable (fun p :
    (Fin n → Z) × ΩA ↦ (alg p.1 p.2).1) ((Measure.pi fun _ : Fin n ↦ Pz).prod PA)) (hAlgBound :
    Integrable (fun p : (Fin n → Z) × ΩA ↦ ‖(alg p.1 p.2).1‖) ((Measure.pi fun _ : Fin n ↦
    Pz).prod PA)) (hfMeas : ∀ w ∈ W, ∀ θ ∈ Θ, AEStronglyMeasurable (f w θ) Pz) (hfInt : ∀ w ∈ W,
    ∀ θ ∈ Θ, Integrable (f w θ) Pz) (hIntEmpRisk : Integrable (fun p : (Fin n → Z) × ΩA ↦
    primalEmpRisk f Θ p.1 (alg p.1 p.2).1) ((Measure.pi fun _ : Fin n ↦ Pz).prod PA)) (hAlgIntP :
    ∀ S, Integrable (fun ω ↦ primalPopRisk f Pz Θ (alg S ω).1 - primalEmpRisk f Θ S (alg S ω).1) PA)
    (hIntMin : Integrable (fun S : Fin n → Z ↦ sInf (primalEmpRisk f Θ S '' W) - sInf
    (primalPopRisk f Pz Θ '' W)) (Measure.pi fun _ : Fin n ↦ Pz)) : genErrPrimalGap f Pz W Θ PA
      alg ≤ genErrPrimalRisk f Pz Θ PA alg + 2 * Real.sqrt (L * lamE / (n : ℝ)) := by
  have hIntPop := integrable_primalPopRisk_prod_of_oracle hL hDp hW hPop hBddPop hLip hAlgMeasProd
    hAlgBound hfInt
  have hDecomp :=
    genErrPrimalGap_eq_add (hIntPop.sub hIntEmpRisk).integral_prod_left hIntMin hAlgIntP
  have hmin := thm_ncncpg_primalMinError_upTo hn hL hDe hBDe hwStar hMinStar hEmp
    (hBddPop wStar hwStar) hBddW (fun θ₁ h₁ θ₂ h₂ z ↦ by
      simpa only [sub_self, norm_zero, zero_add] using hLip wStar hwStar wStar hwStar θ₁ h₁ θ₂ h₂ z)
    (hfMeas wStar hwStar) (hfInt wStar hwStar) hIntMin
  linarith

/-- **Theorem `ncncpg` (`Metric.tex:264-267`)**:
`ζ_{gen}^{PG}(A) ≤ ζ_{gen}^P(A) + 2 * Real.sqrt (L * λe / n)` (restoring the factor of `2`). -/
theorem thm_ncncpg {wStar : Hw} {lamP lamE L : ℝ} (hn : 1 ≤ n) (hL : 0 ≤ L) (hW : ∀ S ω, (alg S
    ω).1 ∈ W) (hwStar : wStar ∈ W) (hMinStar : IsMinOn (primalPopRisk f Pz Θ) W wStar) (hPop :
    IsPopMaxOracle f Pz W Θ lamP) (hEmp : IsEmpMaxOracle f Θ n wStar lamE) (hBddPop : ∀ w ∈ W,
    BddAbove ((fun θ ↦ popRisk f Pz w θ) '' Θ)) (hBddW : ∀ S : Fin n → Z, BddBelow (primalEmpRisk f
    Θ S '' W)) (hLip : ∀ w₁ ∈ W, ∀ w₂ ∈ W, ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ∀ z : Z, |f w₁ θ₁ z - f w₂ θ₂ z| ≤
    L * (‖w₁ - w₂‖ + ‖θ₁ - θ₂‖)) (hAlgMeasProd : AEStronglyMeasurable (fun p : (Fin n → Z) × ΩA ↦
    (alg p.1 p.2).1) ((Measure.pi fun _ : Fin n ↦ Pz).prod PA)) (hAlgBound : Integrable (fun p :
    (Fin n → Z) × ΩA ↦ ‖(alg p.1 p.2).1‖) ((Measure.pi fun _ : Fin n ↦ Pz).prod PA)) (hfMeas : ∀ w
    ∈ W, ∀ θ ∈ Θ, AEStronglyMeasurable (f w θ) Pz) (hfInt : ∀ w ∈ W, ∀ θ ∈ Θ, Integrable (f w θ)
    Pz) (hIntEmpRisk : Integrable (fun p : (Fin n → Z) × ΩA ↦ primalEmpRisk f Θ p.1 (alg p.1
    p.2).1) ((Measure.pi fun _ : Fin n ↦ Pz).prod PA)) (hAlgIntP : ∀ S, Integrable (fun ω ↦
    primalPopRisk f Pz Θ (alg S ω).1 - primalEmpRisk f Θ S (alg S ω).1) PA) (hIntMin : Integrable
    (fun S : Fin n → Z ↦ sInf (primalEmpRisk f Θ S '' W) - sInf (primalPopRisk f Pz Θ '' W))
    (Measure.pi fun _ : Fin n ↦ Pz)) : genErrPrimalGap f Pz W Θ PA alg ≤ genErrPrimalRisk f Pz Θ
      PA alg + 2 * Real.sqrt (L * lamE / (n : ℝ)) :=
  thm_ncncpg_upTo hn hL zero_lt_one (by positivity : (0 : ℝ) < Real.sqrt (L * lamE / (n : ℝ)) + 1)
    (by linarith) hW hwStar hMinStar (hPop.upTo 1) (hEmp.upTo _) hBddPop hBddW hLip hAlgMeasProd
    hAlgBound hfMeas hfInt hIntEmpRisk hAlgIntP hIntMin

/-- **Combined nonconvex-nonconcave primal-gap bound** (`Lemma \ref{ncncp}` +
`Theorem \ref{ncncpg}`). -/
theorem thm_ncncpg_combined {wStar : Hw} {lamP lamE L ε : ℝ} (hn : 1 ≤ n) (hL : 0 ≤ L) (hW : ∀ S
    ω, (alg S ω).1 ∈ W) (hwStar : wStar ∈ W) (hMinStar : IsMinOn (primalPopRisk f Pz Θ) W wStar)
    (hPop : IsPopMaxOracle f Pz W Θ lamP) (hEmp : IsEmpMaxOracle f Θ n wStar lamE) (hBddPop : ∀ w ∈
    W, BddAbove ((fun θ ↦ popRisk f Pz w θ) '' Θ)) (hBddEmp : ∀ S : Fin n → Z, ∀ w ∈ W, BddAbove
    ((fun θ ↦ empRisk f S w θ) '' Θ)) (hBddW : ∀ S : Fin n → Z, BddBelow (primalEmpRisk f Θ S ''
    W)) (hLip : ∀ w₁ ∈ W, ∀ w₂ ∈ W, ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ∀ z : Z, |f w₁ θ₁ z - f w₂ θ₂ z| ≤ L *
    (‖w₁ - w₂‖ + ‖θ₁ - θ₂‖)) (hStab : IsStableAlg ε PA alg) (hAlgMeasS : ∀ S, AEStronglyMeasurable
    (fun ω ↦ (alg S ω).1) PA) (hAlgMeasProd : AEStronglyMeasurable (fun p : (Fin n → Z) × ΩA ↦
    (alg p.1 p.2).1) ((Measure.pi fun _ : Fin n ↦ Pz).prod PA)) (hAlgBound : Integrable (fun p :
    (Fin n → Z) × ΩA ↦ ‖(alg p.1 p.2).1‖) ((Measure.pi fun _ : Fin n ↦ Pz).prod PA)) (hIntNorm : ∀
    S S' : Fin n → Z, Neighboring S S' → Integrable (fun ω ↦ ‖(alg S ω).1 - (alg S' ω).1‖) PA)
    (hfMeas : ∀ w ∈ W, ∀ θ ∈ Θ, AEStronglyMeasurable (f w θ) Pz) (hfInt : ∀ w ∈ W, ∀ θ ∈ Θ,
    Integrable (f w θ) Pz) (hIntEmpRisk : Integrable (fun p : (Fin n → Z) × ΩA ↦ primalEmpRisk f Θ
    p.1 (alg p.1 p.2).1) ((Measure.pi fun _ : Fin n ↦ Pz).prod PA)) (hAlgIntP : ∀ S, Integrable
    (fun ω ↦ primalPopRisk f Pz Θ (alg S ω).1 - primalEmpRisk f Θ S (alg S ω).1) PA) (hIntMin :
    Integrable (fun S : Fin n → Z ↦ sInf (primalEmpRisk f Θ S '' W) - sInf (primalPopRisk f Pz Θ ''
    W)) (Measure.pi fun _ : Fin n ↦ Pz)) : genErrPrimalGap f Pz W Θ PA alg ≤ L * ε + 2 *
      Real.sqrt (L * lamP * ε) + 2 * Real.sqrt (L * lamE / (n : ℝ)) := by
  linarith [thm_ncncpg hn hL hW hwStar hMinStar hPop hEmp hBddPop hBddW hLip hAlgMeasProd hAlgBound
    hfMeas hfInt hIntEmpRisk hAlgIntP hIntMin, lemma_ncncp hn hL hW hPop hBddPop hBddEmp hLip hStab
    hAlgMeasS hAlgMeasProd hAlgBound hIntNorm hfMeas hfInt hIntEmpRisk]

end Ncncpg
end WithVariables
end GeneralizationBounds

/-! ### Sharpness of the factor of `2` in `Lemma \ref{ncncp}` and `Theorem \ref{ncncpg}` -/

section FactorTwoSharpness
private def boolVal (b : Bool) : ℝ := if b then 1 else -1
private def uniformBool : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac true + (2 : ℝ≥0∞)⁻¹ • Measure.dirac false
private lemma isProb_uniformBool : IsProbabilityMeasure uniformBool :=
  ⟨by simp [uniformBool, ENNReal.inv_two_add_inv_two]⟩
private lemma uniformBool_singleton (b : Bool) : uniformBool {b} = (2 : ℝ≥0∞)⁻¹ := by
  cases b <;> simp [uniformBool]
private lemma integral_uniformBool (g : Bool → ℝ) :
    ∫ z, g z ∂uniformBool = (g true + g false) / 2 := by
  have := isProb_uniformBool; rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
  simp [Measure.real_def, uniformBool_singleton]; ring
private lemma integral_pi_uniformBool {n : ℕ} (g : (Fin n → Bool) → ℝ) :
    ∫ S, g S ∂(Measure.pi fun _ : Fin n ↦ uniformBool) = (∑ S, g S) / (2 : ℝ) ^ n := by
  have := isProb_uniformBool; rw [integral_fintype Integrable.of_finite]
  simp_rw [Measure.real_def, show ∀ S : Fin n → Bool, ({S} : Set (Fin n → Bool)) =
    univ.pi fun i ↦ {S i} from fun S ↦ by ext T; simp [funext_iff], Measure.pi_pi,
    uniformBool_singleton]; simp [div_eq_inv_mul, Finset.mul_sum]
private def sumBool {n : ℕ} (S : Fin n → Bool) : ℝ := ∑ i : Fin n, boolVal (S i)

private lemma sum_sumBool_even (m : ℕ) : (∑ S : Fin m → Bool, (sumBool S) ^ 2 = (m : ℝ) *
    (2 : ℝ) ^ m) ∧ (∑ S : Fin m → Bool, (sumBool S) ^ 4 = (3 * (m : ℝ) ^ 2 - 2 * (m : ℝ)) *
    (2 : ℝ) ^ m) := by
  induction m with | zero => simp [sumBool] | succ m ih =>
    have hs k : ∑ S : Fin (m + 1) → Bool, (sumBool S) ^ k =
        ∑ T : Fin m → Bool, ((1 + sumBool T) ^ k + (-1 + sumBool T) ^ k) := by
      rw [Fintype.sum_equiv ⟨fun S ↦ (S 0, fun i ↦ S i.succ), fun p ↦ Fin.cons p.1 p.2,
        fun _ ↦ funext (Fin.cases rfl fun _ ↦ rfl), fun _ ↦ rfl⟩ _ (fun p ↦ (boolVal p.1 +
        sumBool p.2) ^ k) fun S ↦ by simp [sumBool, Fin.sum_univ_succ]; rfl,
        Fintype.sum_prod_type_right]; simp [boolVal]
    refine ⟨by rw [hs 2]; simp_rw [show ∀ x : ℝ, (1 + x) ^ 2 + (-1 + x) ^ 2 = 2 * x ^ 2 + 2 by
      intro; ring, Finset.sum_add_distrib, ← Finset.mul_sum, ih.1]; simp [pow_succ']; ring, by
      rw [hs 4]; simp_rw [show ∀ x : ℝ, (1 + x) ^ 4 + (-1 + x) ^ 4 = 2 * x ^ 4 + 12 * x ^ 2 + 2 by
        intro; ring, Finset.sum_add_distrib, ← Finset.mul_sum, ih.1, ih.2]; simp [pow_succ']; ring⟩

private lemma sum_abs_sumBool_two_mul (k : ℕ) :
    ∑ S : Fin (2 * k) → Bool, |sumBool S| = ((2 * k * Nat.choose (2 * k) k : ℕ) : ℝ) := by
  let e : (Fin (2 * k) → Bool) ≃ Finset (Fin (2 * k)) := ⟨fun S ↦ Finset.univ.filter (S · = true),
    fun A i ↦ decide (i ∈ A), fun S ↦ funext fun i ↦ by cases h : S i <;> simp [h],
    fun _ ↦ by ext; simp⟩
  have he (S : Fin (2 * k) → Bool) : |sumBool S| = 2 * |((e S).card : ℝ) - (k : ℝ)| := by
    have hsum : sumBool S = 2 * ((e S).card : ℝ) - (2 * k : ℝ) := by
      dsimp only [sumBool]
      change _ = 2 * ((Finset.univ.filter (S · = true)).card : ℝ) - (2 * k : ℝ)
      simp_rw [fun i ↦ show boolVal (S i) = (if S i = true then (2 : ℝ) else 0) - 1 by
        cases S i <;> norm_num [boolVal], Finset.sum_sub_distrib, Finset.sum_ite, Finset.sum_const,
        nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, mul_zero, add_zero]; push_cast; ring
    rw [hsum, show 2 * ((e S).card : ℝ) - (2 * k : ℝ) = 2 * (((e S).card : ℝ) - k) by ring,
      abs_mul, abs_of_pos two_pos]
  rw [Fintype.sum_equiv e _ (fun A ↦ 2 * |(A.card : ℝ) - k|) he,
    ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (2 * k + 1))
      (g := Finset.card) fun A _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le
        (by simpa [Fintype.card_fin] using A.card_le_univ)),
    Finset.sum_congr rfl fun j _ ↦ show (∑ A ∈ (Finset.univ : Finset (Finset (Fin (2 * k)))) with
      A.card = j, 2 * |(A.card : ℝ) - (k : ℝ)|) = (Nat.choose (2 * k) j : ℝ) * (2 * |(j : ℝ) -
      (k : ℝ)|) by rw [show (Finset.univ : Finset (Finset (Fin (2 * k)))).filter (·.card = j) =
        Finset.powersetCard j Finset.univ by ext; simp, Finset.sum_congr rfl fun A hA ↦ by
          rw [(Finset.mem_powersetCard.mp hA).2], Finset.sum_const, Finset.card_powersetCard,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul],
    show 2 * k + 1 = k + (k + 1) by omega, Finset.sum_range_add, Finset.sum_range_succ']
  simp only [add_zero, sub_self, abs_zero, mul_zero]
  rw [show ∑ x ∈ Finset.range k, (Nat.choose (2 * k) (k + (x + 1)) : ℝ) * (2 * |((k + (x + 1) : ℕ)
      : ℝ) - k|) = ∑ x ∈ Finset.range k, (Nat.choose (2 * k) x : ℝ) * (2 * ((k : ℝ) - x)) by
      rw [← Finset.sum_range_reflect]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have := Finset.mem_range.mp hj
      rw [show k + (k - 1 - j + 1) = 2 * k - j by omega, Nat.choose_symm (by omega), abs_of_nonneg
        (sub_nonneg.mpr (by exact_mod_cast (by omega : k ≤ 2 * k - j))),
        Nat.cast_sub (by omega : j ≤ 2 * k), Nat.cast_mul, Nat.cast_ofNat]; ring,
    Finset.sum_congr rfl fun j hj ↦ by rw [abs_of_nonpos (sub_nonpos.mpr
      (by exact_mod_cast (Finset.mem_range.mp hj).le)), neg_sub], ← two_mul, Finset.mul_sum,
    Finset.sum_congr rfl fun j hj ↦ show 2 * ((Nat.choose (2 * k) j : ℝ) * (2 * ((k : ℝ) - j))) =
      2 * (((j + 1 : ℕ) : ℝ) * (Nat.choose (2 * k) (j + 1) : ℝ)) - 2 * ((j : ℝ) *
      (Nat.choose (2 * k) j : ℝ)) by
      have hch := congrArg (Nat.cast (R := ℝ)) (Nat.choose_succ_right_eq (2 * k) j)
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by have := Finset.mem_range.mp hj; omega),
        Nat.cast_mul] at hch; push_cast at hch ⊢; linear_combination -2 * hch,
    Finset.sum_range_sub fun j ↦ 2 * ((j : ℝ) * (Nat.choose (2 * k) j : ℝ))]; push_cast; ring

private lemma central_binom_sq_lower_bound {k : ℕ} (hk : 1 ≤ k) :
    (5 / 16 : ℝ) ≤ ((k : ℝ) + 1 / 4) * ((Nat.choose (2 * k) k : ℝ) / (4 : ℝ) ^ k) ^ 2 := by
  induction k, hk using Nat.le_induction with | base => norm_num [Nat.choose] | succ k hk ih =>
    have hch : (Nat.choose (2 * (k + 1)) (k + 1) : ℝ) / (4 : ℝ) ^ (k + 1) = ((2 * (k : ℝ) + 1) /
        (2 * ((k : ℝ) + 1))) * ((Nat.choose (2 * k) k : ℝ) / (4 : ℝ) ^ k) := by
      have hcr := congrArg (Nat.cast (R := ℝ)) (show (k + 1) * Nat.choose (2 * (k + 1)) (k + 1) =
        2 * (2 * k + 1) * Nat.choose (2 * k) k by
        have h2 := Nat.add_one_mul_choose_eq (2 * k) k; rw [Nat.choose_symm_half] at h2
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.choose_succ_succ,
          Nat.choose_symm_half, ← two_mul]; linarith)
      push_cast at hcr; rw [pow_succ]
      field_simp [(by positivity : (0 : ℝ) < (k : ℝ) + 1)]; linarith
    have hfac : (k : ℝ) + 1 / 4 ≤ (((k + 1 : ℕ) : ℝ) + 1 / 4) * ((2 * (k : ℝ) + 1) /
        (2 * ((k : ℝ) + 1))) ^ 2 := by
      rw [div_pow, mul_div_assoc', le_div_iff₀ (by positivity)]; push_cast
      nlinarith only [Nat.cast_nonneg (α := ℝ) k]
    rw [hch, mul_pow, ← mul_assoc]; exact ih.trans (mul_le_mul_of_nonneg_right hfac (sq_nonneg _))

private lemma mul_Icc_le_abs {c θ : ℝ} (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) : c * θ ≤ |c| :=
  (le_abs_self (c * θ)).trans ((abs_mul c θ).symm ▸ mul_le_of_le_one_right (abs_nonneg c)
    (abs_le.mpr hθ))
private lemma sSup_mul_Icc_neg_one_one (c : ℝ) :
    sSup ((fun θ : ℝ ↦ c * θ) '' Set.Icc (-1) 1) = |c| :=
  IsGreatest.csSup_eq ⟨⟨if 0 ≤ c then 1 else -1, by split_ifs <;> norm_num, by
    split_ifs with hc <;> [simp [abs_of_nonneg hc]; simp [abs_of_neg (lt_of_not_ge hc)]]⟩,
    fun _ ⟨_, hθ, h⟩ ↦ h ▸ mul_Icc_le_abs hθ⟩

/-- **Necessity of the factor of `2` in `Theorem \ref{ncncpg}` (`Metric.tex:264-267`)**. -/
theorem not_thm_ncncpg_without_factor_two : ∃ (Z ΩA : Type) (_ : MeasurableSpace Z)
      (_ : MeasurableSpace ΩA) (Pz : Measure Z) (_ : IsProbabilityMeasure Pz) (PA : Measure ΩA)
      (_ : IsProbabilityMeasure PA) (n : ℕ) (f : ℝ → ℝ → Z → ℝ) (W Θ : Set ℝ)
      (wStar lamP lamE L : ℝ) (alg : (Fin n → Z) → ΩA → ℝ × ℝ), 1 ≤ n ∧ 0 ≤ L ∧ (∀ S ω,
      (alg S ω).1 ∈ W) ∧ wStar ∈ W ∧ IsMinOn (primalPopRisk f Pz Θ) W wStar ∧ IsPopMaxOracle f Pz
      W Θ lamP ∧ IsEmpMaxOracle f Θ n wStar lamE ∧ (∀ w ∈ W, BddAbove ((fun θ ↦ popRisk f Pz w θ)
      '' Θ)) ∧ (∀ S : Fin n → Z, BddBelow (primalEmpRisk f Θ S '' W)) ∧ (∀ w₁ ∈ W, ∀ w₂ ∈ W,
      ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ∀ z : Z, |f w₁ θ₁ z - f w₂ θ₂ z| ≤ L * (‖w₁ - w₂‖ + ‖θ₁ - θ₂‖)) ∧
      AEStronglyMeasurable (fun p : (Fin n → Z) × ΩA ↦ (alg p.1 p.2).1) ((Measure.pi fun _ : Fin n
      ↦ Pz).prod PA) ∧ Integrable (fun p : (Fin n → Z) × ΩA ↦ ‖(alg p.1 p.2).1‖) ((Measure.pi
      fun _ : Fin n ↦ Pz).prod PA) ∧ (∀ w ∈ W, ∀ θ ∈ Θ, AEStronglyMeasurable (f w θ) Pz) ∧ (∀ w ∈
      W, ∀ θ ∈ Θ, Integrable (f w θ) Pz) ∧ Integrable (fun p : (Fin n → Z) × ΩA ↦ primalEmpRisk f
      Θ p.1 (alg p.1 p.2).1) ((Measure.pi fun _ : Fin n ↦ Pz).prod PA) ∧ (∀ S, Integrable (fun ω ↦
      primalPopRisk f Pz Θ (alg S ω).1 - primalEmpRisk f Θ S (alg S ω).1) PA) ∧ Integrable (fun S
      : Fin n → Z ↦ sInf (primalEmpRisk f Θ S '' W) - sInf (primalPopRisk f Pz Θ '' W))
      (Measure.pi fun _ : Fin n ↦ Pz) ∧ genErrPrimalRisk f Pz Θ PA alg +
      Real.sqrt (L * lamE / (n : ℝ)) < genErrPrimalGap f Pz W Θ PA alg := by
  have := isProb_uniformBool; let f : ℝ → ℝ → Bool → ℝ := fun _ θ z ↦ -boolVal z * θ
  let W : Set ℝ := {0}; let Θ : Set ℝ := Set.Icc (-1) 1
  let alg : (Fin 1 → Bool) → Unit → ℝ × ℝ := fun _ _ ↦ (0, 0)
  have hpop w θ : popRisk f uniformBool w θ = 0 := by
    rw [popRisk_def, integral_uniformBool]; simp [f, boolVal]
  have hprimalPop w : primalPopRisk f uniformBool Θ w = 0 := by
    rw [primalPopRisk_def]; simp_rw [hpop]
    exact IsGreatest.csSup_eq ⟨⟨0, by norm_num [Θ], rfl⟩, fun _ ⟨_, _, h⟩ ↦ h ▸ le_rfl⟩
  have hemp (S : Fin 1 → Bool) w θ : empRisk f S w θ = -boolVal (S 0) * θ := by
    simp [empRisk_def, f]
  have hprimalEmp (S : Fin 1 → Bool) w : primalEmpRisk f Θ S w = 1 := by
    rw [primalEmpRisk_def]; dsimp only [Θ]; simp_rw [hemp, sSup_mul_Icc_neg_one_one]
    cases S 0 <;> norm_num [boolVal]
  refine ⟨Bool, Unit, inferInstance, inferInstance, uniformBool, isProb_uniformBool,
    Measure.dirac (), inferInstance, 1, f, W, Θ, 0, 1, 1 / 2, 1, alg, le_rfl, zero_le_one,
    fun _ _ ↦ rfl, rfl, fun _ _ ↦ by simp [hprimalPop], ⟨one_pos, fun γ hγ ↦ ⟨fun _ ↦ 0,
      fun _ _ ↦ by norm_num [Θ], fun _ _ ↦ by simp [hprimalPop, hpop, hγ.le], fun _ _ _ _ ↦ by
      simp only [sub_self, norm_zero]; positivity⟩⟩, ⟨by norm_num, fun γ hγ ↦ ?_⟩, fun _ _ ↦ ⟨0,
    fun _ h ↦ by rcases h with ⟨_, _, rfl⟩; simp [hpop]⟩, fun _ ↦ ⟨1, fun _ h ↦ by
    rcases h with ⟨_, _, rfl⟩; simp [hprimalEmp]⟩, fun _ _ _ _ θ₁ _ θ₂ _ z ↦ by
    dsimp only [f]; rw [show -boolVal z * θ₁ - -boolVal z * θ₂ = -boolVal z * (θ₁ - θ₂) by ring,
      abs_mul, show |-boolVal z| = 1 by cases z <;> norm_num [boolVal], one_mul, one_mul]
    exact le_add_of_nonneg_left (norm_nonneg _), aestronglyMeasurable_const, Integrable.of_finite,
    fun _ _ _ _ ↦ Measurable.of_discrete.aestronglyMeasurable, fun _ _ _ _ ↦ Integrable.of_finite,
    Integrable.of_finite, fun _ ↦ Integrable.of_finite, Integrable.of_finite, ?_⟩
  · let θE : (Fin 1 → Bool) → ℝ := fun S ↦ if γ ≤ 1 then -(1 - γ) * boolVal (S 0) else 0
    refine ⟨θE, Measurable.of_discrete, fun S ↦ by dsimp only [θE]; split_ifs <;> cases S 0 <;>
      simp [Θ, boolVal] <;> constructor <;> linarith, fun S ↦ by
      rw [hprimalEmp, hemp]; dsimp only [θE]; split_ifs
      · nlinarith [show boolVal (S 0) * boolVal (S 0) = 1 by cases S 0 <;> norm_num [boolVal]]
      · linarith, fun S S' _ ↦ by
      dsimp only [θE]; split_ifs with h1
      · rw [Real.norm_eq_abs, show -(1 - γ) * boolVal (S 0) - -(1 - γ) * boolVal (S' 0) =
          (1 - γ) * (boolVal (S' 0) - boolVal (S 0)) by ring, abs_mul, abs_of_nonneg
          (sub_nonneg.mpr h1)]
        exact (mul_le_mul_of_nonneg_left (by cases S 0 <;> cases S' 0 <;> norm_num [boolVal] :
          |boolVal (S' 0) - boolVal (S 0)| ≤ 2) (sub_nonneg.mpr h1)).trans ((le_div_iff₀
          (by positivity)).mpr (by push_cast; nlinarith only [sq_nonneg (2 * γ - 1)]))
      · rw [sub_self, norm_zero]; positivity⟩
  · rw [show genErrPrimalRisk f uniformBool Θ (Measure.dirac ()) alg = -1 by
      rw [genErrPrimalRisk_def]; simp_rw [hprimalPop, hprimalEmp, integral_dirac]; simp,
      show genErrPrimalGap f uniformBool W Θ (Measure.dirac ()) alg = 0 by
      rw [genErrPrimalGap_def]
      simp [popPrimalGap_def, empPrimalGap_def, hprimalPop, hprimalEmp, W],
      show (1 : ℝ) * (1 / 2) / (1 : ℕ) = 1 / 2 by norm_num]
    linarith [(Real.sqrt_lt' (by norm_num)).mpr (by norm_num : (1 / 2 : ℝ) < 1 ^ 2)]

/-- **Necessity of the factor of `2` in `Lemma \ref{ncncp}` (`Metric.tex:257-262`)**. -/
theorem not_lemma_ncncp_without_factor_two : ∃ (Z ΩA : Type) (_ : MeasurableSpace Z)
      (_ : MeasurableSpace ΩA) (Pz : Measure Z) (_ : IsProbabilityMeasure Pz) (PA : Measure ΩA)
      (_ : IsProbabilityMeasure PA) (n : ℕ) (f : ℝ → ℝ → Z → ℝ) (W Θ : Set ℝ) (lamP L ε : ℝ)
      (alg : (Fin n → Z) → ΩA → ℝ × ℝ), 1 ≤ n ∧ 0 ≤ L ∧ (∀ S ω, (alg S ω).1 ∈ W) ∧
      IsPopMaxOracle f Pz W Θ lamP ∧ (∀ w ∈ W, BddAbove ((fun θ ↦ popRisk f Pz w θ) '' Θ)) ∧
      (∀ S : Fin n → Z, ∀ w ∈ W, BddAbove ((fun θ ↦ empRisk f S w θ) '' Θ)) ∧ (∀ w₁ ∈ W, ∀ w₂ ∈ W,
      ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ∀ z : Z, |f w₁ θ₁ z - f w₂ θ₂ z| ≤ L * (‖w₁ - w₂‖ + ‖θ₁ - θ₂‖)) ∧
      IsStableAlg ε PA alg ∧ (∀ S, AEStronglyMeasurable (fun ω ↦ (alg S ω).1) PA) ∧
      AEStronglyMeasurable (fun p : (Fin n → Z) × ΩA ↦ (alg p.1 p.2).1) ((Measure.pi fun _ : Fin n
      ↦ Pz).prod PA) ∧ Integrable (fun p : (Fin n → Z) × ΩA ↦ ‖(alg p.1 p.2).1‖) ((Measure.pi
      fun _ : Fin n ↦ Pz).prod PA) ∧ (∀ S S' : Fin n → Z, Neighboring S S' → Integrable (fun ω ↦
      ‖(alg S ω).1 - (alg S' ω).1‖) PA) ∧ (∀ w ∈ W, ∀ θ ∈ Θ, AEStronglyMeasurable (f w θ) Pz) ∧
      (∀ w ∈ W, ∀ θ ∈ Θ, Integrable (f w θ) Pz) ∧ Integrable (fun p : (Fin n → Z) × ΩA ↦
      primalEmpRisk f Θ p.1 (alg p.1 p.2).1) ((Measure.pi fun _ : Fin n ↦ Pz).prod PA) ∧ L * ε +
      Real.sqrt (L * lamP * ε) < genErrPrimalRisk f Pz Θ PA alg := by
  have := isProb_uniformBool; let k : ℕ := 100000; let n : ℕ := 2 * k
  let f : ℝ → ℝ → Bool → ℝ := fun w θ z ↦ (w - boolVal z) * θ
  let W : Set ℝ := Set.Icc (-1 / 20) (1 / 20); let Θ : Set ℝ := Set.Icc (-1) 1
  let m : (Fin n → Bool) → ℝ := fun S ↦ sumBool S / n
  let alg : (Fin n → Bool) → Unit → ℝ × ℝ := fun S _ ↦ (max (-1 / 20) (min (1 / 20) (m S)), 0)
  let L : ℝ := 21 / 20; let lamP : ℝ := 1 / 4; let ε : ℝ := 2 / n
  have hpop w θ : popRisk f uniformBool w θ = w * θ := by
    rw [popRisk_def, integral_uniformBool]; simp [f, boolVal]; ring
  have hprimalPop w : primalPopRisk f uniformBool Θ w = |w| := by
    rw [primalPopRisk_def]; dsimp only [Θ]; simp_rw [hpop, sSup_mul_Icc_neg_one_one]
  have hemp S w θ : empRisk f S w θ = (w - m S) * θ := by
    rw [empRisk_def]; simp only [f, ← Finset.sum_mul, sub_eq_add_neg, Finset.sum_add_distrib,
      Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      sumBool, m]; field_simp [(by norm_num [n, k] : (n : ℝ) ≠ 0)]
  have hprimalEmp S w : primalEmpRisk f Θ S w = |w - m S| := by
    rw [primalEmpRisk_def]; dsimp only [Θ]; simp_rw [hemp, sSup_mul_Icc_neg_one_one]
  refine ⟨Bool, Unit, inferInstance, inferInstance, uniformBool, isProb_uniformBool,
    Measure.dirac (), inferInstance, n, f, W, Θ, lamP, L, ε, alg, by omega, by norm_num [L],
    fun S _ ↦ ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩, ⟨by norm_num [lamP],
    fun γ hγ ↦ ?_⟩, fun w _ ↦ ⟨|w|, fun _ h ↦ by
      rcases h with ⟨θ, hθ, rfl⟩; dsimp only; rw [hpop]; exact mul_Icc_le_abs hθ⟩,
    fun S w _ ↦ ⟨|w - m S|, fun _ h ↦ by
      rcases h with ⟨θ, hθ, rfl⟩; dsimp only; rw [hemp]; exact mul_Icc_le_abs hθ⟩,
    fun w₁ _ w₂ hw₂ θ₁ hθ₁ θ₂ _ z ↦ by
      have hz : |boolVal z| ≤ 1 := by cases z <;> norm_num [boolVal]
      have hw : |w₂| ≤ 1 / 20 := abs_le.mpr ⟨by linarith [hw₂.1], hw₂.2⟩
      have hθ : |θ₁| ≤ 1 := abs_le.mpr ⟨by linarith [hθ₁.1], hθ₁.2⟩
      rw [show f w₁ θ₁ z - f w₂ θ₂ z = (w₁ - w₂) * θ₁ + (w₂ - boolVal z) * (θ₁ - θ₂) by
        dsimp only [f]; ring, Real.norm_eq_abs, Real.norm_eq_abs]
      refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]; dsimp only [L]
      nlinarith [abs_nonneg (w₁ - w₂), abs_nonneg (θ₁ - θ₂), abs_sub w₂ (boolVal z)],
    ⟨by positivity, fun S S' ⟨i₀, hi₀⟩ ↦ ⟨by
      have hdiff : sumBool S - sumBool S' = boolVal (S i₀) - boolVal (S' i₀) := by
        rw [sumBool, sumBool, ← Finset.sum_sub_distrib]; exact Finset.sum_eq_single i₀
          (fun j _ hj ↦ by rw [hi₀ j hj, sub_self]) fun hm ↦ absurd (Finset.mem_univ i₀) hm
      rw [integral_dirac]; refine (abs_clamp_sub_le (by norm_num) _ _).trans ?_
      rw [show m S - m S' = (sumBool S - sumBool S') / n by dsimp [m]; ring, hdiff, abs_div,
        abs_of_pos (by norm_num [n, k] : (0 : ℝ) < n)]
      exact div_le_div_of_nonneg_right (by cases S i₀ <;> cases S' i₀ <;> norm_num [boolVal])
        (by positivity), by simp only [alg, sub_self, norm_zero, integral_dirac]; positivity⟩⟩,
    fun _ ↦ aestronglyMeasurable_const, Measurable.of_discrete.aestronglyMeasurable,
    Integrable.of_finite, fun _ _ _ ↦ Integrable.of_finite,
    fun _ _ _ _ ↦ Measurable.of_discrete.aestronglyMeasurable, fun _ _ _ _ ↦ Integrable.of_finite,
    Integrable.of_finite, ?_⟩
  · let θP : ℝ → ℝ := fun w ↦ max (-1) (min 1 (w / (4 * γ)))
    refine ⟨θP, fun _ _ ↦ ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩, fun w _ ↦ ?_,
      fun w _ w' _ ↦ ?_⟩
    · rw [hprimalPop, hpop]; dsimp only [θP]; rcases le_or_gt (w / (4 * γ)) (-1) with hlo | hlo
      · rw [min_eq_right (hlo.trans (by norm_num)), max_eq_left hlo,
          abs_of_neg (by linarith [(div_le_iff₀ (by positivity)).mp hlo])]; linarith
      · rcases le_or_gt (w / (4 * γ)) 1 with hhi | hhi
        · rw [min_eq_right hhi, max_eq_right hlo.le]
          have h4 : 4 * γ * (|w| - w * (w / (4 * γ)) - γ) = -(|w| - 2 * γ) ^ 2 := by
            field_simp [hγ.ne']; rw [← sq_abs w]; ring
          nlinarith only [sq_nonneg (|w| - 2 * γ), h4, hγ]
        · rw [min_eq_left hhi.le, max_eq_right (by norm_num : (-1 : ℝ) ≤ 1),
            abs_of_pos (by linarith [(one_lt_div (by positivity)).mp hhi])]; linarith
    · rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact (abs_clamp_sub_le (by norm_num : (-1 : ℝ) ≤ 1)
        _ _).trans_eq (by rw [show w / (4 * γ) - w' / (4 * γ) = (lamP / γ) * (w - w') by
        dsimp [lamP]; ring, abs_mul, abs_of_nonneg (div_nonneg (by norm_num [lamP]) hγ.le)])
  · let PS := Measure.pi fun _ : Fin n ↦ uniformBool
    have hmono : ∫ S, (|m S| - 16000 * (m S) ^ 4) ∂PS ≤
        ∫ S, (|(alg S ()).1| - |(alg S ()).1 - m S|) ∂PS :=
      integral_mono Integrable.of_finite Integrable.of_finite fun S ↦ by
        dsimp only [alg]; set x := m S; rcases le_or_gt (1 / 20) x with hx | hx
        · rw [min_eq_left hx, max_eq_right (by norm_num), abs_of_pos (by linarith),
            abs_of_pos (by norm_num : (0 : ℝ) < 1 / 20), abs_of_nonpos (by linarith)]
          linarith [mul_nonneg (by linarith : 0 ≤ 20 * x - 1)
            (by positivity : 0 ≤ (20 * x) ^ 3 + (20 * x) ^ 2 + 20 * x)]
        · rcases le_or_gt x (-1 / 20) with hxl | hxl
          · rw [min_eq_right (by linarith), max_eq_left hxl, abs_of_neg (by linarith),
              abs_of_neg (by norm_num : (-1 / 20 : ℝ) < 0), abs_of_nonneg (by linarith)]
            have hx' : 0 ≤ -20 * x := by linarith
            linarith [mul_nonneg (by linarith : 0 ≤ -20 * x - 1)
              (by positivity : 0 ≤ (-20 * x) ^ 3 + (-20 * x) ^ 2 + (-20 * x))]
          · rw [min_eq_right hx.le, max_eq_right hxl.le, sub_self, abs_zero, sub_zero]
            linarith [pow_nonneg (sq_nonneg x) 2]
    have hRisk_ge : (∫ S, |m S| ∂PS) - 16000 * (∫ S, (m S) ^ 4 ∂PS) ≤
        genErrPrimalRisk f uniformBool Θ (Measure.dirac ()) alg := by
      rw [integral_sub Integrable.of_finite (Integrable.of_finite.const_mul 16000),
        integral_const_mul] at hmono
      rw [genErrPrimalRisk_def]; simp_rw [integral_dirac, hprimalPop, hprimalEmp]; exact hmono
    have hEabs : (∫ S, |m S| ∂PS) = (Nat.choose (2 * k) k : ℝ) / (4 : ℝ) ^ k := by
      rw [integral_pi_uniformBool]; simp_rw [m, abs_div, abs_of_pos (by norm_num [n, k] : (0 : ℝ) <
        n), ← Finset.sum_div]; rw [sum_abs_sumBool_two_mul k, show (2 : ℝ) ^ n = (4 : ℝ) ^ k by
        dsimp [n]; rw [pow_mul]; norm_num, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat,
        mul_div_cancel_left₀ _ (by norm_num [k] : 2 * (k : ℝ) ≠ 0)]
    have hEm4 : (∫ S, (m S) ^ 4 ∂PS) ≤ 12 / (16000 * 10000000 : ℝ) := by
      rw [integral_pi_uniformBool, show ∑ S : Fin n → Bool, (m S) ^ 4 = (3 * (n : ℝ) ^ 2 - 2 *
        (n : ℝ)) * (2 : ℝ) ^ n / (n : ℝ) ^ 4 by simp_rw [m, div_pow, ← Finset.sum_div,
        (sum_sumBool_even n).2], div_right_comm, mul_div_cancel_right₀ _ (by positivity)]
      norm_num [n, k]
    have hcb := central_binom_sq_lower_bound (by norm_num [k] : 1 ≤ k)
    rw [show (k : ℝ) + 1 / 4 = 400001 / 4 by norm_num [k]] at hcb
    have hEabs_gt : (175 / 100000 : ℝ) < ∫ S, |m S| ∂PS := by
      have hnn : 0 ≤ (Nat.choose (2 * k) k : ℝ) / (4 : ℝ) ^ k := by positivity
      rw [hEabs]; by_contra hle; push Not at hle
      generalize (Nat.choose (2 * k) k : ℝ) / (4 : ℝ) ^ k = x at hcb hle hnn; nlinarith
    have hsqrt_lt : Real.sqrt (L * lamP * ε) < 163 / 100000 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num [L, lamP, ε, n, k]
    rw [show L * ε = 105 / 10000000 by norm_num [L, ε, n, k]]; linarith
end FactorTwoSharpness
end Papers.arxiv_2206_04502
end
