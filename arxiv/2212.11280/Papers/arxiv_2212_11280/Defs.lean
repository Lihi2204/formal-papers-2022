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
public import PaperLib.Analysis.ODE.NonautonomousFlow
public import PaperLib.Analysis.ODE.PeriodicPoincare
public import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Core Planar Predator-Prey ODEs, Global Flow Homeomorphisms, and Discrete Shear Maps
Shared ODE predicates, global flow homeomorphisms, logarithmic conjugacies, and closed-form shear
maps for `arXiv:2212.11280v1` (`\label{sec1}`–`\label{sec3}` of `LG-MH-Z4.tex`; errata: none). -/
@[expose] public section
namespace Papers.arxiv_2212_11280
open Function intervalIntegral Metric Real Set Topology
/-! ### 1. Periodic, Subharmonic, and Periodicity-Class Predicates -/
section Predicates
variable {n : ℕ} {ω T τ : ℝ} {F : ℝ → ℝ × ℝ → ℝ × ℝ} {z z₁ z₂ z₃ w : ℝ → ℝ × ℝ}
/-- A curve `z : ℝ → ℝ × ℝ` is a global solution of `z'(t) = F t (z t)` on `ℝ`. -/
def IsGlobalODESol (F : ℝ → ℝ × ℝ → ℝ × ℝ) (z : ℝ → ℝ × ℝ) : Prop := ∀ t, HasDerivAt z (F t (z t)) t
@[simp, grind =] theorem isGlobalODESol_iff :
    IsGlobalODESol F z ↔ ∀ t, HasDerivAt z (F t (z t)) t := Iff.rfl
/-- A curve `z : ℝ → ℝ × ℝ` is an `ω`-periodic global solution of `z'(t) = F t (z t)`. -/
def IsPeriodicSol (ω : ℝ) (F : ℝ → ℝ × ℝ → ℝ × ℝ) (z : ℝ → ℝ × ℝ) : Prop :=
  ODE.IsNonautPeriodicODESol ω F z
theorem isPeriodicSol_def (ω : ℝ) (F : ℝ → ℝ × ℝ → ℝ × ℝ) (z : ℝ → ℝ × ℝ) :
    IsPeriodicSol ω F z = ODE.IsNonautPeriodicODESol ω F z := rfl
@[simp, grind =] theorem isPeriodicSol_iff :
    IsPeriodicSol ω F z ↔ Periodic z ω ∧ IsGlobalODESol F z := Iff.rfl
/-- A planar trajectory `z` is nontrivial (distinct from `(1, 1)` at some time). -/
def IsNontrivialSol (z : ℝ → ℝ × ℝ) : Prop := ∃ t : ℝ, z t ≠ (1, 1)
@[simp, grind =] theorem isNontrivialSol_iff : IsNontrivialSol z ↔ ∃ t : ℝ, z t ≠ (1, 1) := Iff.rfl
/-- A planar trajectory `z` is nonconstant on `ℝ`. -/
def IsNonconstantSol (z : ℝ → ℝ × ℝ) : Prop := ∃ t : ℝ, z t ≠ z 0
@[simp, grind =] theorem isNonconstantSol_iff : IsNonconstantSol z ↔ ∃ t : ℝ, z t ≠ z 0 := Iff.rfl
theorem IsNonconstantSol.isNontrivialSol : IsNonconstantSol z → IsNontrivialSol z :=
  fun ⟨t, ht⟩ ↦ if h0 : z 0 = (1, 1) then ⟨t, h0 ▸ ht⟩ else ⟨0, h0⟩
/-- Minimal integer-multiple period `n * T` (`n ≥ 1`) for a nonconstant planar trajectory `z`. -/
def HasMinimalPeriodMultiple (n : ℕ) (T : ℝ) (z : ℝ → ℝ × ℝ) : Prop :=
  1 ≤ n ∧ IsNonconstantSol z ∧ Periodic z ((n : ℝ) * T) ∧
    ∀ d : ℕ, 1 ≤ d → d < n → ¬ Periodic z ((d : ℝ) * T)
@[simp, grind =] theorem hasMinimalPeriodMultiple_iff : HasMinimalPeriodMultiple n T z ↔
    1 ≤ n ∧ IsNonconstantSol z ∧ Periodic z ((n : ℝ) * T) ∧
      ∀ d : ℕ, 1 ≤ d → d < n → ¬ Periodic z ((d : ℝ) * T) := Iff.rfl
/-- Time translation `(timeShift τ z)(t) = z(t + τ)` of a planar trajectory. -/
def timeShift (τ : ℝ) (z : ℝ → ℝ × ℝ) : ℝ → ℝ × ℝ := fun t ↦ z (t + τ)
@[simp, grind =] theorem timeShift_apply (τ : ℝ) (z : ℝ → ℝ × ℝ) (t : ℝ) :
    timeShift τ z t = z (t + τ) := rfl
private lemma periodic_timeShift_iff : Periodic (timeShift τ z) ω ↔ Periodic z ω :=
  ⟨fun h t ↦ by simpa only [timeShift_apply, sub_add_cancel,
      show t - τ + ω + τ = t + ω by ring] using h (t - τ),
   fun h t ↦ by simpa only [timeShift_apply, show t + ω + τ = t + τ + ω by ring] using h (t + τ)⟩
theorem hasMinimalPeriodMultiple_timeShift_iff :
    HasMinimalPeriodMultiple n T (timeShift τ z) ↔ HasMinimalPeriodMultiple n T z := by
  have hnc : IsNonconstantSol (timeShift τ z) ↔ IsNonconstantSol z := ⟨fun ⟨t, ht⟩ ↦
    if h0 : z τ = z 0 then ⟨t + τ, by simpa [h0] using ht⟩ else ⟨τ, h0⟩, fun ⟨t, ht⟩ ↦
    if h0 : z 0 = z τ then ⟨t - τ, by simpa [← h0] using ht⟩ else ⟨-τ, by simpa using h0⟩⟩
  simp only [hasMinimalPeriodMultiple_iff, hnc, periodic_timeShift_iff]
theorem isGlobalODESol_timeShift_int_mul (hF_per : ∀ t p, F (t + T) p = F t p) (k : ℤ)
    (hz : IsGlobalODESol F z) : IsGlobalODESol F (timeShift ((k : ℝ) * T) z) := fun t ↦ by
  change HasDerivAt (fun s ↦ z (s + (k : ℝ) * T)) (F t (z (t + (k : ℝ) * T))) t
  have hp := Periodic.int_mul (f := (F · (z (t + k * T)))) (hF_per · _) k t
  simpa [comp_def, hp] using (hz (t + k * T)).scomp t ((hasDerivAt_id' t).add_const _)
theorem isPeriodicSol_timeShift_nat_mul_iff (hF_per : ∀ t p, F (t + T) p = F t p) (j : ℕ) :
    IsPeriodicSol ω F (timeShift ((j : ℝ) * T) z) ↔ IsPeriodicSol ω F z :=
  and_congr periodic_timeShift_iff ⟨fun h ↦ (show timeShift (((-(j : ℤ) : ℤ) : ℝ) * T)
    (timeShift ((j : ℝ) * T) z) = z from funext fun _ ↦ by simp [add_assoc]) ▸
    isGlobalODESol_timeShift_int_mul hF_per (-(j : ℤ)) h,
    fun h ↦ by simpa using isGlobalODESol_timeShift_int_mul hF_per j h⟩
/-- The `ℤ_n`-orbit `Θ(z) = {z(· + j T) : 0 ≤ j < n}` of an `nT`-periodic trajectory `z`. -/
def znOrbit (n : ℕ) (T : ℝ) (z : ℝ → ℝ × ℝ) : Set (ℝ → ℝ × ℝ) :=
  (fun j : Fin n ↦ timeShift ((j : ℝ) * T) z) '' univ
/-- Equivalence relation identifying `z₂ = timeShift (j * T) z₁` for some `j ∈ Fin n`. -/
def SamePeriodicityClass (n : ℕ) (T : ℝ) (z₁ z₂ : ℝ → ℝ × ℝ) : Prop :=
  ∃ j : Fin n, z₂ = timeShift ((j : ℝ) * T) z₁
@[simp, grind =] theorem mem_znOrbit_iff : w ∈ znOrbit n T z ↔ SamePeriodicityClass n T z w := by
  simp [znOrbit, SamePeriodicityClass, eq_comm]
theorem SamePeriodicityClass.refl (hn : 1 ≤ n) (T : ℝ) (z : ℝ → ℝ × ℝ) :
    SamePeriodicityClass n T z z := ⟨⟨0, by omega⟩, funext fun _ ↦ by simp⟩
theorem SamePeriodicityClass.symm (hz₁ : Periodic z₁ ((n : ℝ) * T)) :
    SamePeriodicityClass n T z₁ z₂ → SamePeriodicityClass n T z₂ z₁ := fun ⟨j, hj⟩ ↦ by
  subst hj; by_cases hj0 : (j : ℕ) = 0; · exact ⟨j, funext fun _ ↦ by simp [hj0]⟩
  exact ⟨⟨n - j, by omega⟩, funext fun t ↦ by rw [timeShift_apply, timeShift_apply,
    show t + ↑(n - (j : ℕ)) * T + j * T = t + n * T by rw [Nat.cast_sub j.isLt.le]; ring, hz₁ t]⟩
theorem SamePeriodicityClass.trans (hz₁ : Periodic z₁ ((n : ℝ) * T)) :
    SamePeriodicityClass n T z₁ z₂ → SamePeriodicityClass n T z₂ z₃ →
      SamePeriodicityClass n T z₁ z₃ := fun ⟨j₁, h1⟩ ⟨j₂, h2⟩ ↦
  let s := (j₁ : ℕ) + j₂; ⟨⟨s % n, Nat.mod_lt _ j₁.pos⟩, funext fun t ↦ by
    have hd : (s : ℝ) = ↑(s % n) + n * ↑(s / n) := by exact_mod_cast (Nat.mod_add_div s n).symm
    simp only [h1, h2, timeShift_apply, show t + (j₂ : ℝ) * T + j₁ * T =
      (t + ↑(s % n) * T) + ↑(s / n) * (n * T) by
        rw [show t + (j₂ : ℝ) * T + j₁ * T = t + (s : ℝ) * T by push_cast [s]; ring, hd]; ring,
      hz₁.nat_mul (s / n) _]⟩
theorem injective_timeShift_of_hasMinimalPeriodMultiple (hz : HasMinimalPeriodMultiple n T z) :
    Injective (fun j : Fin n ↦ timeShift ((j : ℝ) * T) z) := by
  intro j₁ j₂ heq; by_contra hne; wlog hlt : j₁ < j₂ generalizing j₁ j₂
  · exact this heq.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
  exact hz.2.2.2 ((j₂ : ℕ) - j₁) (by omega) (by omega) fun t ↦ by
    simpa only [timeShift_apply, sub_add_cancel, Nat.cast_sub hlt.le, show t - (j₁ : ℝ) * T +
      (j₂ : ℝ) * T = t + ((j₂ : ℝ) - j₁) * T by ring] using (congrFun heq (t - (j₁ : ℝ) * T)).symm
end Predicates
/-! ### 2. Vector Fields, Coexistence States, and Logarithmic Conjugacy -/
section Conjugacy
variable {ω lam : ℝ} {α β : ℝ → ℝ} {p q : ℝ × ℝ} {z w : ℝ → ℝ × ℝ}
/-- The open positive quadrant `(0, ∞) × (0, ∞)` of `ℝ × ℝ`. -/
def posQuadrant : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2}
@[simp, grind =] theorem mem_posQuadrant_iff : p ∈ posQuadrant ↔ 0 < p.1 ∧ 0 < p.2 := Iff.rfl
/-- Multiplicative nonautonomous Lotka-Volterra predator-prey vector field. -/
def volterraField (lam : ℝ) (α β : ℝ → ℝ) (t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (lam * α t * p.1 * (1 - p.2), lam * β t * p.2 * (-1 + p.1))
theorem volterraField_apply (lam : ℝ) (α β : ℝ → ℝ) (t : ℝ) (p : ℝ × ℝ) :
    volterraField lam α β t p =
      (lam * α t * p.1 * (1 - p.2), lam * β t * p.2 * (-1 + p.1)) := rfl
@[simp] theorem volterraField_equilibrium (lam : ℝ) (α β : ℝ → ℝ) (t : ℝ) :
    volterraField lam α β t (1, 1) = 0 := by ext <;> simp [volterraField]
/-- Componentwise strictly positive `ω`-periodic global solution of `volterraField lam α β`. -/
def IsCoexistenceState (ω lam : ℝ) (α β : ℝ → ℝ) (z : ℝ → ℝ × ℝ) : Prop :=
  IsPeriodicSol ω (volterraField lam α β) z ∧ ∀ t : ℝ, 0 < (z t).1 ∧ 0 < (z t).2
@[simp, grind =] theorem isCoexistenceState_iff : IsCoexistenceState ω lam α β z ↔
    IsPeriodicSol ω (volterraField lam α β) z ∧ ∀ t : ℝ, 0 < (z t).1 ∧ 0 < (z t).2 := Iff.rfl
theorem equilibrium_isCoexistenceState (ω lam : ℝ) (α β : ℝ → ℝ) :
    IsCoexistenceState ω lam α β (fun _ ↦ (1, 1)) := ⟨⟨fun _ ↦ rfl, fun t ↦ by
  simpa using hasDerivAt_const t ((1 : ℝ), (1 : ℝ))⟩, fun _ ↦ ⟨zero_lt_one, zero_lt_one⟩⟩
/-- A nontrivial `ω`-periodic coexistence state is a coexistence state with `z 0 ≠ (1, 1)`. -/
def IsNontrivialCoexistenceState (ω lam : ℝ) (α β : ℝ → ℝ) (z : ℝ → ℝ × ℝ) : Prop :=
  IsCoexistenceState ω lam α β z ∧ z 0 ≠ (1, 1)
@[simp, grind =] theorem isNontrivialCoexistenceState_iff : IsNontrivialCoexistenceState ω lam α β
    z ↔ IsCoexistenceState ω lam α β z ∧ z 0 ≠ (1, 1) := Iff.rfl
/-- General planar Hamiltonian-type vector field `(-lam * α(t) * f(y), lam * β(t) * g(x))`. -/
def generalPlanarField (lam : ℝ) (α β f g : ℝ → ℝ) (t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (-lam * α t * f p.2, lam * β t * g p.1)
theorem generalPlanarField_apply (lam : ℝ) (α β f g : ℝ → ℝ) (t : ℝ) (p : ℝ × ℝ) :
    generalPlanarField lam α β f g t p = (-lam * α t * f p.2, lam * β t * g p.1) := rfl
/-- Exponential nonlinearity `s ↦ exp(s) - 1`. -/
noncomputable def expSubOne (s : ℝ) : ℝ := exp s - 1
theorem expSubOne_apply (s : ℝ) : expSubOne s = exp s - 1 := rfl
/-- Logarithmic Lotka-Volterra planar Hamiltonian vector field. -/
noncomputable def logVolterraField (lam : ℝ) (α β : ℝ → ℝ) : ℝ → ℝ × ℝ → ℝ × ℝ :=
  generalPlanarField lam α β expSubOne expSubOne
theorem logVolterraField_def (lam : ℝ) (α β : ℝ → ℝ) :
    logVolterraField lam α β = generalPlanarField lam α β expSubOne expSubOne := rfl
theorem logVolterraField_apply (lam : ℝ) (α β : ℝ → ℝ) (t : ℝ) (p : ℝ × ℝ) :
    logVolterraField lam α β t p =
      (-lam * α t * (exp p.2 - 1), lam * β t * (exp p.1 - 1)) := rfl
/-- Componentwise exponential map `(x, y) ↦ (exp x, exp y)`. -/
noncomputable def expCoord (p : ℝ × ℝ) : ℝ × ℝ := (exp p.1, exp p.2)
theorem expCoord_apply (p : ℝ × ℝ) : expCoord p = (exp p.1, exp p.2) := rfl
theorem expCoord_injective : Injective expCoord := fun _ _ h ↦
  Prod.ext (exp_injective (congrArg Prod.fst h)) (exp_injective (congrArg Prod.snd h))
/-- Componentwise logarithmic map `(u, v) ↦ (log u, log v)`. -/
noncomputable def logCoord (q : ℝ × ℝ) : ℝ × ℝ := (log q.1, log q.2)
theorem logCoord_apply (q : ℝ × ℝ) : logCoord q = (log q.1, log q.2) := rfl
@[simp] theorem logCoord_expCoord (p : ℝ × ℝ) : logCoord (expCoord p) = p :=
  Prod.ext (log_exp p.1) (log_exp p.2)
theorem expCoord_logCoord (hq : 0 < q.1 ∧ 0 < q.2) : expCoord (logCoord q) = q :=
  Prod.ext (exp_log hq.1) (exp_log hq.2)
theorem isGlobalODESol_expCoord_iff :
    IsGlobalODESol (volterraField lam α β) (expCoord ∘ w) ↔
      IsGlobalODESol (logVolterraField lam α β) w := by
  have h1 {u : ℝ → ℝ} {c t : ℝ} (hd : HasDerivAt (fun s ↦ exp (u s)) (exp (u t) * c) t) :
      HasDerivAt u c t := by simpa only [mul_div_cancel_left₀ c (exp_pos _).ne'] using
    (hd.log (exp_pos _).ne').congr_of_eventuallyEq (.of_forall fun s ↦ (log_exp (u s)).symm)
  have df {r} := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt (x := r)
  have ds {r} := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := r)
  exact ⟨fun hw t ↦ (h1 ((df.comp_hasDerivAt t (hw t)).congr_deriv (by
      simp [volterraField, expCoord, expSubOne]; ring))).prodMk (h1 ((ds.comp_hasDerivAt t
      (hw t)).congr_deriv (by simp [volterraField, expCoord, expSubOne]; ring))),
    fun hw t ↦ ((df.comp_hasDerivAt t (hw t)).exp.congr_deriv (by
      simp [logVolterraField, generalPlanarField, expSubOne, expCoord]; ring)).prodMk
      ((ds.comp_hasDerivAt t (hw t)).exp.congr_deriv (by
        simp [logVolterraField, generalPlanarField, expSubOne, expCoord]; ring))⟩
theorem isGlobalODESol_logCoord_iff (hz : ∀ t, 0 < (z t).1 ∧ 0 < (z t).2) :
    IsGlobalODESol (logVolterraField lam α β) (logCoord ∘ z) ↔
      IsGlobalODESol (volterraField lam α β) z := by
  rw [← isGlobalODESol_expCoord_iff, show expCoord ∘ (logCoord ∘ z) = z from
    funext fun t ↦ expCoord_logCoord (hz t)]
theorem isCoexistenceState_expCoord_iff : IsCoexistenceState ω lam α β (expCoord ∘ w) ↔
    IsPeriodicSol ω (logVolterraField lam α β) w := by
  simp only [isCoexistenceState_iff, isPeriodicSol_iff, isGlobalODESol_expCoord_iff]
  exact ⟨fun h ↦ ⟨fun t ↦ expCoord_injective (h.1.1 t), h.1.2⟩,
    fun h ↦ ⟨⟨fun t ↦ by simp [h.1 t], h.2⟩, fun _ ↦ ⟨exp_pos _, exp_pos _⟩⟩⟩
theorem isPeriodicSol_logCoord_iff (hz : ∀ t, 0 < (z t).1 ∧ 0 < (z t).2) :
    IsPeriodicSol ω (logVolterraField lam α β) (logCoord ∘ z) ↔
      IsCoexistenceState ω lam α β z := by
  rw [← isCoexistenceState_expCoord_iff, show expCoord ∘ (logCoord ∘ z) = z from
    funext fun t ↦ expCoord_logCoord (hz t)]
end Conjugacy
/-! ### 3. Standing Hypotheses, Four-Step Bootstrap Flow, and Poincaré Homeomorphisms -/
/-- Standing admissibility hypotheses for `T`-periodic nonnegative continuous weights `α, β`. -/
def AdmissibleWeights (T : ℝ) (α β : ℝ → ℝ) : Prop :=
  0 < T ∧ Continuous α ∧ Continuous β ∧ Periodic α T ∧ Periodic β T ∧ ∀ t, 0 ≤ α t ∧ 0 ≤ β t
theorem AdmissibleWeights.alpha_nonneg {T : ℝ} {α β : ℝ → ℝ} (hw : AdmissibleWeights T α β)
    (t : ℝ) : 0 ≤ α t := (hw.2.2.2.2.2 t).1
theorem AdmissibleWeights.beta_nonneg {T : ℝ} {α β : ℝ → ℝ} (hw : AdmissibleWeights T α β)
    (t : ℝ) : 0 ≤ β t := (hw.2.2.2.2.2 t).2
/-- Standing `C¹` sign and one-sided boundedness hypotheses on the planar nonlinearities `f, g`. -/
def AdmissibleNonlinearities (f g : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 f ∧ ContDiff ℝ 1 g ∧ f 0 = 0 ∧ g 0 = 0 ∧ 0 < deriv f 0 ∧ 0 < deriv g 0 ∧
    (∀ s ≠ 0, 0 < f s * s ∧ 0 < g s * s) ∧ ∃ B_f ≥ 0, ∀ s ≤ 0, |f s| ≤ B_f
theorem admissibleNonlinearities_expSubOne : AdmissibleNonlinearities expSubOne expSubOne := by
  have hc : ContDiff ℝ 1 expSubOne := contDiff_exp.sub contDiff_const
  have hd0 : deriv expSubOne 0 = 1 := by simpa only [exp_zero] using
    (show HasDerivAt expSubOne (exp 0) 0 from (hasDerivAt_exp 0).sub_const 1).deriv
  refine ⟨hc, hc, by simp [expSubOne], by simp [expSubOne], by linarith, by linarith,
    fun s hs ↦ ?_, 1, zero_le_one, fun s h ↦ abs_le.mpr ⟨by dsimp [expSubOne]; linarith [exp_pos s],
      by dsimp [expSubOne]; linarith [exp_le_one_iff.mpr h]⟩⟩
  rcases lt_or_gt_of_ne hs with h | h
  · have hm := mul_pos_of_neg_of_neg (sub_neg.mpr (exp_lt_one_iff.mpr h)) h; exact ⟨hm, hm⟩
  · have hm := mul_pos (sub_pos.mpr (one_lt_exp_iff.mpr h)) h; exact ⟨hm, hm⟩
/-- Nonnegative supremum of `|φ|` on `Icc a b`. -/
noncomputable def supAbsIcc (φ : ℝ → ℝ) (a b : ℝ) : ℝ := max (sSup ((fun s ↦ |φ s|) '' Icc a b)) 0
theorem supAbsIcc_nonneg (φ : ℝ → ℝ) (a b : ℝ) : 0 ≤ supAbsIcc φ a b := le_max_right _ 0
theorem le_supAbsIcc {φ : ℝ → ℝ} {a b s : ℝ} (hφ : Continuous φ) (hs : s ∈ Icc a b) :
    |φ s| ≤ supAbsIcc φ a b := (le_csSup (isCompact_Icc.image_of_continuousOn
  hφ.continuousOn.abs).bddAbove (mem_image_of_mem _ hs)).trans (le_max_left _ 0)
/-- Four-step forward and backward a priori bound radius on `[a, b]` from `closedBall 0 B`. -/
noncomputable def planarAprBound (lam : ℝ) (α β f g : ℝ → ℝ) (a b B : ℝ) : ℝ :=
  let L := max (b - a) 0; let B0 := max B 0; let Bf := max (sSup ((fun s ↦ |f s|) '' Iic 0)) 0
  let cα := max lam 0 * supAbsIcc α a b; let cβ := max lam 0 * supAbsIcc β a b
  let X₁ := B0 + cα * Bf * L; let Y₁ := B0 + cβ * supAbsIcc g (-X₁) X₁ * L
  let X₂ := B0 + cα * max Bf (supAbsIcc f (-Y₁) Y₁) * L
  max X₂ (B0 + cβ * supAbsIcc g (-X₂) X₂ * L)
theorem le_planarAprBound (lam : ℝ) (α β f g : ℝ → ℝ) (a b B : ℝ) :
    max B 0 ≤ planarAprBound lam α β f g a b B := by
  have := supAbsIcc_nonneg α a b; dsimp only [planarAprBound]
  exact (le_add_of_nonneg_right (by positivity)).trans (le_max_left _ _)
private lemma sol_sub_le {φ φ' : ℝ → ℝ} {a b c d : ℝ} (C : ℝ) (hc : c ∈ Icc a b) (hd : d ∈ Icc a b)
    (hcd : c ≤ d) (hC : 0 ≤ C) (hcont : ContinuousOn φ (Icc a b))
    (hderiv : ∀ s ∈ Icc a b, HasDerivWithinAt φ (φ' s) (Icc a b) s)
    (hle : ∀ s ∈ Icc c d, φ' s ≤ C) : φ d - φ c ≤ C * max (b - a) 0 := by
  have hsub := Icc_subset_Icc hc.1 hd.2
  have hdi (s : ℝ) (hs : s ∈ interior (Icc c d)) : HasDerivAt φ (φ' s) s := by
    rw [interior_Icc] at hs; exact ((hderiv s (hsub (Ioo_subset_Icc_self hs))).mono
      hsub).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  exact ((convex_Icc c d).image_sub_le_mul_sub_of_deriv_le (hcont.mono hsub)
    (fun s hs ↦ (hdi s hs).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ (hdi s hs).deriv.le.trans (hle s (interior_subset hs))) c (left_mem_Icc.mpr hcd)
    d (right_mem_Icc.mpr hcd) hcd).trans (mul_le_mul_of_nonneg_left
    ((show d - c ≤ b - a by linarith [hc.1, hd.2]).trans (le_max_left _ _)) hC)
private lemma abs_le_of_derivWithin_abs_le {φ φ' : ℝ → ℝ} {a b t₀ B0 C s : ℝ} (ht₀ : t₀ ∈ Icc a b)
    (hcont : ContinuousOn φ (Icc a b)) (h0 : |φ t₀| ≤ B0) (hC : 0 ≤ C)
    (hd : ∀ τ ∈ Icc a b, HasDerivWithinAt φ (φ' τ) (Icc a b) τ) (hle : ∀ τ ∈ Icc a b, |φ' τ| ≤ C)
    (hs : s ∈ Icc a b) : |φ s| ≤ B0 + C * max (b - a) 0 := by
  have hst {c d : ℝ} (hc : c ∈ Icc a b) (hd' : d ∈ Icc a b) (hcd : c ≤ d) :
      |φ d - φ c| ≤ C * max (b - a) 0 := abs_le.mpr ⟨by linarith [(sol_sub_le (φ := fun r ↦ -φ r)
    C hc hd' hcd hC hcont.neg (fun τ hτ ↦ (hd τ hτ).neg) fun τ hτ ↦ (neg_le_abs _).trans
      (hle τ (Icc_subset_Icc hc.1 hd'.2 hτ)))], sol_sub_le C hc hd' hcd hC hcont hd fun τ hτ ↦
    (le_abs_self _).trans (hle τ (Icc_subset_Icc hc.1 hd'.2 hτ))⟩
  have hb : |φ s - φ t₀| ≤ C * max (b - a) 0 := (le_total t₀ s).elim (hst ht₀ hs) fun h ↦
    abs_sub_comm (φ s) (φ t₀) ▸ hst hs ht₀ h
  linarith [abs_sub_abs_le_abs_sub (φ s) (φ t₀)]
private noncomputable def clampedFn (φ : ℝ → ℝ) (K s : ℝ) : ℝ :=
  φ (projIcc (-max K 0) (max K 0) (by linarith [le_max_right K 0]) s)
/-- Global nonautonomous planar flow sending `z₀` at `t₀` to time `t`. -/
noncomputable def planarFlow (lam : ℝ) (α β f g : ℝ → ℝ) (t₀ t : ℝ) (z₀ : ℝ × ℝ) : ℝ × ℝ :=
  @dite _ (∃ γ : ℝ → ℝ × ℝ, γ t₀ = z₀ ∧
      ODE.IsNonautODESolOn (generalPlanarField lam α β f g) γ (Icc (min t₀ t) (max t₀ t)))
    (Classical.propDecidable _) (fun h ↦ Classical.choose h t) (fun _ ↦ z₀)
@[simp, grind =] theorem planarFlow_init (lam : ℝ) (α β f g : ℝ → ℝ) (t₀ : ℝ) (z₀ : ℝ × ℝ) :
    planarFlow lam α β f g t₀ t₀ z₀ = z₀ := by
  dsimp [planarFlow]; split_ifs with h; exacts [(Classical.choose_spec h).1, rfl]
section ClampedBootstrap
variable {lam a b t₀ t B K : ℝ} {α β f g : ℝ → ℝ}
private lemma isSolOn_clamped {γ : ℝ → ℝ × ℝ} (hK : 0 ≤ K) (hbd : ∀ s ∈ Icc a b, ‖γ s‖ ≤ K) :
    ODE.IsNonautODESolOn (generalPlanarField lam α β (clampedFn f K) (clampedFn g K)) γ (Icc a b) ↔
      ODE.IsNonautODESolOn (generalPlanarField lam α β f g) γ (Icc a b) := by
  have hcl {φ : ℝ → ℝ} {s : ℝ} (hs : |s| ≤ K) : clampedFn φ K s = φ s := by
    dsimp only [clampedFn]; rw [projIcc_of_mem _ (by rw [max_eq_left hK]; exact abs_le.mp hs)]
  exact forall₂_congr fun s hs ↦ by rw [generalPlanarField, generalPlanarField,
    hcl ((le_max_right _ _).trans (hbd s hs)), hcl ((le_max_left _ _).trans (hbd s hs))]
private lemma clampedPlanarField_lipschitz (hα : Continuous α) (hβ : Continuous β)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) :
    Continuous (uncurry (generalPlanarField lam α β (clampedFn f K) (clampedFn g K))) ∧
      ∃ L : ℝ, ∀ τ ∈ Icc a b, ∀ p q : ℝ × ℝ,
        ‖generalPlanarField lam α β (clampedFn f K) (clampedFn g K) τ p -
          generalPlanarField lam α β (clampedFn f K) (clampedFn g K) τ q‖ ≤ L * ‖p - q‖ := by
  have hc {φ : ℝ → ℝ} (hφ : Continuous φ) : Continuous (clampedFn φ K) :=
    hφ.comp (continuous_subtype_val.comp continuous_projIcc)
  set K0 := max K 0; have hK0 : -K0 ≤ K0 := by linarith [le_max_right K 0]
  have hcrd {c : ℝ} {w φ : ℝ → ℝ} (hw : Continuous w) (hφ : ContDiff ℝ 1 φ) {τ u v D : ℝ}
      (ht : τ ∈ Icc a b) (huv : |u - v| ≤ D) : |c * w τ * clampedFn φ K u -
        c * w τ * clampedFn φ K v| ≤ |c| * supAbsIcc w a b * supAbsIcc (deriv φ) (-K0) K0 * D := by
    have hp0 : |(projIcc (-K0) K0 hK0 u : ℝ) - (projIcc (-K0) K0 hK0 v : ℝ)| ≤ |u - v| := by
      simpa [Subtype.dist_eq, dist_eq] using (LipschitzWith.projIcc hK0).dist_le_mul u v
    have hlip : |clampedFn φ K u - clampedFn φ K v| ≤ supAbsIcc (deriv φ) (-K0) K0 * D := by
      simpa only [norm_eq_abs, clampedFn] using ((convex_Icc (-K0) K0
        ).norm_image_sub_le_of_norm_deriv_le (fun z _ ↦ hφ.differentiable one_ne_zero z)
        (fun z hz ↦ by simpa only [norm_eq_abs] using le_supAbsIcc (hφ.continuous_deriv le_rfl) hz)
        (projIcc (-K0) K0 hK0 v).2 (projIcc (-K0) K0 hK0 u).2).trans
        (mul_le_mul_of_nonneg_left (hp0.trans huv) (supAbsIcc_nonneg _ _ _))
    have := supAbsIcc_nonneg w a b; have := supAbsIcc_nonneg (deriv φ) (-K0) K0
    rw [← mul_sub, abs_mul, abs_mul]; exact (mul_le_mul (mul_le_mul_of_nonneg_left
      (le_supAbsIcc hw ht) (abs_nonneg c)) hlip (abs_nonneg _) (by positivity)).trans_eq (by ring)
  refine ⟨by have := hc hf.continuous; have := hc hg.continuous
             unfold uncurry generalPlanarField; fun_prop,
    max (|lam| * supAbsIcc α a b * supAbsIcc (deriv f) (-K0) K0)
      (|lam| * supAbsIcc β a b * supAbsIcc (deriv g) (-K0) K0), fun τ hτ p q ↦ max_le ?_ ?_⟩
  · have h := hcrd (c := -lam) hα hf hτ (le_max_right |p.1 - q.1| |p.2 - q.2|); rw [abs_neg] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg (p - q)))
  · exact (hcrd (c := lam) hβ hg hτ (le_max_left |p.1 - q.1| |p.2 - q.2|)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg (p - q)))
theorem eq_planarFlow_of_hasDerivWithinAt (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b)
    (hα : Continuous α) (hβ : Continuous β) (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    {γ : ℝ → ℝ × ℝ} {z₀ : ℝ × ℝ} (hinit : γ t₀ = z₀)
    (hsol : ODE.IsNonautODESolOn (generalPlanarField lam α β f g) γ (Icc a b)) :
    γ t = planarFlow lam α β f g t₀ t z₀ := by
  let a' := min t₀ t; let b' := max t₀ t
  have h1 := hsol.mono (Icc_subset_Icc (le_min ht₀.1 ht.1) (max_le ht₀.2 ht.2))
  have hex : ∃ w, w t₀ = z₀ ∧ ODE.IsNonautODESolOn (generalPlanarField lam α β f g) w
      (Icc a' b') := ⟨γ, hinit, h1⟩
  rw [planarFlow, dite_eq_left hex]; set h2 := (Classical.choose_spec hex).2
  obtain ⟨R, hR⟩ := ((isCompact_Icc.image_of_continuousOn h1.continuousOn).union
    (isCompact_Icc.image_of_continuousOn h2.continuousOn)).isBounded.subset_closedBall 0
  set C := max R 0 + 1; obtain ⟨hFK_c, L, hFK_l⟩ := clampedPlanarField_lipschitz
    (lam := lam) (a := a') (b := b') (K := C) hα hβ hf hg
  have hbd {w : ℝ → ℝ × ℝ} (hsub : w '' Icc a' b' ⊆ closedBall 0 R) (s : ℝ) (hs : s ∈ Icc a' b') :
      ‖w s‖ ≤ C := by linarith [le_max_left R 0, (show ‖w s‖ ≤ R by
    simpa [mem_closedBall, dist_eq_norm] using hsub (mem_image_of_mem _ hs))]
  have ht₀' : t₀ ∈ Icc a' b' := ⟨min_le_left _ _, le_max_left _ _⟩
  have ht' : t ∈ Icc a' b' := ⟨min_le_right _ _, le_max_right _ _⟩
  exact (ODE.eq_nonautFlow_of_hasDerivWithinAt ht₀' hFK_c.continuousOn hFK_l h1.continuousOn rfl
    ((isSolOn_clamped (by positivity) (hbd (subset_union_left.trans hR))).mpr h1) ht').trans
    (ODE.eq_nonautFlow_of_hasDerivWithinAt ht₀' hFK_c.continuousOn hFK_l h2.continuousOn
      ((Classical.choose_spec hex).1.trans hinit.symm) ((isSolOn_clamped (by positivity)
        (hbd (subset_union_right.trans hR))).mpr h2) ht').symm
theorem eq_planarFlow_of_isGlobalODESol (hα : Continuous α) (hβ : Continuous β)
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) {γ : ℝ → ℝ × ℝ}
    (hγ : IsGlobalODESol (generalPlanarField lam α β f g) γ) (t₀ t : ℝ) :
    γ t = planarFlow lam α β f g t₀ t (γ t₀) :=
  eq_planarFlow_of_hasDerivWithinAt ⟨min_le_left t₀ t, le_max_left t₀ t⟩
    ⟨min_le_right t₀ t, le_max_right t₀ t⟩ hα hβ hf hg rfl fun s _ ↦ (hγ s).hasDerivWithinAt
theorem planarFlow_zero (hα : Continuous α) (hβ : Continuous β) (hf : ContDiff ℝ 1 f)
    (hg : ContDiff ℝ 1 g) (hf0 : f 0 = 0) (hg0 : g 0 = 0) (t₀ t : ℝ) :
    planarFlow lam α β f g t₀ t (0, 0) = (0, 0) :=
  (eq_planarFlow_of_isGlobalODESol (γ := fun _ ↦ (0, 0)) hα hβ hf hg (fun s ↦ by
    have h0 : generalPlanarField lam α β f g s (0, 0) = 0 := by
      ext <;> simp [generalPlanarField, hf0, hg0]
    simpa only [h0] using hasDerivAt_const s ((0 : ℝ), (0 : ℝ))) t₀ t).symm
end ClampedBootstrap
section PlanarNonnegAPI
variable {lam : ℝ} {α β f g : ℝ → ℝ} (hlam : 0 ≤ lam) (hα : Continuous α) (hβ : Continuous β)
  (hα_nn : ∀ s, 0 ≤ α s) (hβ_nn : ∀ s, 0 ≤ β s) (hfg : AdmissibleNonlinearities f g)
include hlam hα hβ hα_nn hβ_nn hfg
private lemma planarFlow_clamped_spec {a b t₀ B : ℝ} (ht₀ : t₀ ∈ Icc a b) {z₀ : ℝ × ℝ}
    (hz₀ : ‖z₀‖ ≤ B) : let R := planarAprBound lam α β f g a b B
    (∀ t ∈ Icc a b, planarFlow lam α β f g t₀ t z₀ = ODE.nonautFlow (generalPlanarField lam α β
        (clampedFn f (R + 1)) (clampedFn g (R + 1))) a b t₀ z₀ t ∧
      ‖planarFlow lam α β f g t₀ t z₀‖ ≤ R) ∧
    ∀ t ∈ Ioo a b, HasDerivAt (fun s ↦ planarFlow lam α β f g t₀ s z₀)
      (generalPlanarField lam α β f g t (planarFlow lam α β f g t₀ t z₀)) t := by
  intro R; set K := R + 1; set FK := generalPlanarField lam α β (clampedFn f K) (clampedFn g K)
  obtain ⟨hFK_c, L, hFK_l⟩ := clampedPlanarField_lipschitz (lam := lam) (a := a) (b := b)
    (K := K) hα hβ hfg.1 hfg.2.1
  set γ := ODE.nonautFlow FK a b t₀ z₀; have hγ_init : γ t₀ = z₀ := ODE.nonautFlow_init FK ht₀ z₀
  have hγ_solK : ODE.IsNonautODESolOn FK γ (Icc a b) := fun s hs ↦
    ODE.hasDerivWithinAt_nonautFlow ht₀ hFK_c.continuousOn hFK_l z₀ hs
  have hγc := hγ_solK.continuousOn
  have hx_c : ContinuousOn (fun s ↦ (γ s).1) (Icc a b) := continuous_fst.comp_continuousOn hγc
  have hy_c : ContinuousOn (fun s ↦ (γ s).2) (Icc a b) := continuous_snd.comp_continuousOn hγc
  have hx_d (s : ℝ) (hs : s ∈ Icc a b) : HasDerivWithinAt (fun r ↦ (γ r).1)
      (-lam * α s * clampedFn f K (γ s).2) (Icc a b) s :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s (hγ_solK s hs)
  have hy_d (s : ℝ) (hs : s ∈ Icc a b) : HasDerivWithinAt (fun r ↦ (γ r).2)
      (lam * β s * clampedFn g K (γ s).1) (Icc a b) s :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt s (hγ_solK s hs)
  set K0 := max K 0; have h0 : 0 ≤ K0 := le_max_right K 0; have hK0 : -K0 ≤ K0 := by linarith
  have hp (s : ℝ) : (0 ≤ s → 0 ≤ (projIcc (-K0) K0 hK0 s : ℝ)) ∧
      (s ≤ 0 → (projIcc (-K0) K0 hK0 s : ℝ) ≤ 0) ∧ |(projIcc (-K0) K0 hK0 s : ℝ)| ≤ |s| := by
    rw [coe_projIcc]; exact ⟨fun hs ↦ le_max_of_le_right (le_min h0 hs),
      fun hs ↦ max_le (by linarith) (min_le_of_right_le hs),
      abs_le.mpr ⟨le_max_of_le_right (le_min (by linarith [abs_nonneg s]) (neg_abs_le s)),
        max_le (by linarith [abs_nonneg s]) (min_le_of_right_le (le_abs_self s))⟩⟩
  have hsign {φ : ℝ → ℝ} (hz0 : φ 0 = 0) (hm : ∀ u ≠ 0, 0 < φ u * u) (s : ℝ) :
      (0 ≤ s → 0 ≤ clampedFn φ K s) ∧ (s ≤ 0 → clampedFn φ K s ≤ 0) := by
    dsimp only [clampedFn]; rcases eq_or_ne (projIcc (-K0) K0 hK0 s : ℝ) 0 with heq | hne
    · rw [heq, hz0]; exact ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
    · exact ⟨fun hs ↦ ((pos_iff_pos_of_mul_pos (hm _ hne)).mpr
          (lt_of_le_of_ne ((hp s).1 hs) hne.symm)).le,
        fun hs ↦ ((neg_iff_neg_of_mul_pos (hm _ hne)).mpr (lt_of_le_of_ne ((hp s).2.1 hs) hne)).le⟩
  have hgs := hsign hfg.2.2.2.1 fun u hu ↦ (hfg.2.2.2.2.2.2.1 u hu).2
  set Bf := max (sSup ((fun s ↦ |f s|) '' Iic 0)) 0; have hBf0 : 0 ≤ Bf := le_max_right _ 0
  have hbf {s : ℝ} (hs : s ≤ 0) : |f s| ≤ Bf := let ⟨B_f, _, h⟩ := hfg.2.2.2.2.2.2.2
    (le_csSup ⟨B_f, forall_mem_image.mpr h⟩ (mem_image_of_mem (fun u ↦ |f u|) hs)).trans
      (le_max_left _ 0)
  set L0 := max (b - a) 0; set B0 := max B 0; have hγ0 : ‖γ t₀‖ ≤ B := hγ_init.symm ▸ hz₀
  set cα := max lam 0 * supAbsIcc α a b; set cβ := max lam 0 * supAbsIcc β a b
  have hcα : 0 ≤ cα := mul_nonneg (le_max_right _ _) (supAbsIcc_nonneg _ _ _)
  have hcβ : 0 ≤ cβ := mul_nonneg (le_max_right _ _) (supAbsIcc_nonneg _ _ _)
  have hx0 : |(γ t₀).1| ≤ B0 := (le_max_left _ |(γ t₀).2|).trans (hγ0.trans (le_max_left B 0))
  have hy0 : |(γ t₀).2| ≤ B0 := (le_max_right |(γ t₀).1| _).trans (hγ0.trans (le_max_left B 0))
  have hmw {w : ℝ → ℝ} (hw : Continuous w) {C s v : ℝ} (hs : s ∈ Icc a b) (hv : |v| ≤ C) :
      |lam * w s * v| ≤ max lam 0 * supAbsIcc w a b * C := by
    rw [max_eq_left hlam, abs_mul, abs_mul, abs_of_nonneg hlam]; exact mul_le_mul
      (mul_le_mul_of_nonneg_left (le_supAbsIcc hw hs) hlam) hv (abs_nonneg _)
      (mul_nonneg hlam (supAbsIcc_nonneg _ _ _))
  have hmα {C s v : ℝ} (hs : s ∈ Icc a b) (hv : |v| ≤ C) : |-lam * α s * v| ≤ cα * C := by
    simpa only [neg_mul, abs_neg] using hmw hα hs hv
  have hdom {φ : ℝ → ℝ} (hφ : Continuous φ) {C s : ℝ} (hs : s ∈ Icc (-C) C) : |clampedFn φ K s| ≤
      supAbsIcc φ (-C) C := le_supAbsIcc hφ (abs_le.mp (((hp s).2.2).trans (abs_le.mpr hs)))
  set X₁ := B0 + cα * Bf * L0; have hX₁ : 0 ≤ X₁ := by positivity
  have hx'_up (s : ℝ) (hs : s ∈ Icc a b) : -lam * α s * clampedFn f K (γ s).2 ≤ cα * Bf := by
    rcases le_total 0 (γ s).2 with hy | hy
    · linarith [mul_nonneg (mul_nonneg hlam (hα_nn s))
        ((hsign hfg.2.2.1 (fun u hu ↦ (hfg.2.2.2.2.2.2.1 u hu).1) _).1 hy), mul_nonneg hcα hBf0]
    · exact (le_abs_self _).trans (hmα hs (hbf ((hp _).2.1 hy)))
  have hx_fwd (s : ℝ) (hs : s ∈ Icc t₀ b) : (γ s).1 ≤ X₁ := by
    linarith [(le_abs_self _).trans hx0, (sol_sub_le (cα * Bf) ht₀ ⟨ht₀.1.trans hs.1, hs.2⟩ hs.1
      (by positivity) hx_c hx_d fun τ hτ ↦ hx'_up τ ⟨ht₀.1.trans hτ.1, hτ.2.trans hs.2⟩)]
  have hx_bwd (s : ℝ) (hs : s ∈ Icc a t₀) : -X₁ ≤ (γ s).1 := by
    linarith [(neg_le_abs _).trans hx0, (sol_sub_le (cα * Bf) ⟨hs.1, hs.2.trans ht₀.2⟩ ht₀ hs.2
      (by positivity) hx_c hx_d fun τ hτ ↦ hx'_up τ ⟨hs.1.trans hτ.1, hτ.2.trans ht₀.2⟩)]
  set G₁ := supAbsIcc g (-X₁) X₁; have hG₁ : 0 ≤ G₁ := supAbsIcc_nonneg _ _ _
  set Y₁ := B0 + cβ * G₁ * L0; have hY₁ : 0 ≤ Y₁ := by positivity
  have hy_up (s : ℝ) (hs : s ∈ Icc a b) : (γ s).2 ≤ Y₁ := by
    rcases le_total t₀ s with hts | hst
    · linarith [(le_abs_self _).trans hy0, (sol_sub_le (cβ * G₁) ht₀ hs hts (by positivity) hy_c
        hy_d fun τ hτ ↦ (le_total (γ τ).1 0).elim (fun hx ↦ (mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg hlam (hβ_nn τ)) ((hgs _).2 hx)).trans (by positivity)) fun hx ↦
          (le_abs_self _).trans (hmw hβ ⟨ht₀.1.trans hτ.1, hτ.2.trans hs.2⟩
            (hdom hfg.2.1.continuous ⟨by linarith, hx_fwd τ ⟨hτ.1, hτ.2.trans hs.2⟩⟩)))]
    · linarith [(le_abs_self _).trans hy0, (sol_sub_le (φ := fun r ↦ -(γ r).2) (cβ * G₁) hs ht₀
        hst (by positivity) hy_c.neg (fun τ hτ ↦ (hy_d τ hτ).neg) fun τ hτ ↦
          (le_total 0 (γ τ).1).elim (fun hx ↦ by
            linarith [mul_nonneg (mul_nonneg hlam (hβ_nn τ)) ((hgs _).1 hx), mul_nonneg hcβ hG₁])
          fun hx ↦ (neg_le_abs _).trans (hmw hβ ⟨hs.1.trans hτ.1, hτ.2.trans ht₀.2⟩
            (hdom hfg.2.1.continuous ⟨hx_bwd τ ⟨hs.1.trans hτ.1, hτ.2⟩, by linarith⟩)))]
  set F₁ := max Bf (supAbsIcc f (-Y₁) Y₁); set X₂ := B0 + cα * F₁ * L0
  have hx_bd (s : ℝ) (hs : s ∈ Icc a b) : |(γ s).1| ≤ X₂ :=
    abs_le_of_derivWithin_abs_le ht₀ hx_c hx0 (by positivity) hx_d (fun τ hτ ↦ hmα hτ <| by
      rcases le_total (γ τ).2 0 with hy | hy
      · exact (hbf ((hp _).2.1 hy)).trans (le_max_left _ _)
      · exact (hdom hfg.1.continuous ⟨by linarith, hy_up τ hτ⟩).trans (le_max_right _ _)) hs
  have hbd (s : ℝ) (hs : s ∈ Icc a b) : ‖γ s‖ ≤ R := by
    have := supAbsIcc_nonneg g (-X₂) X₂; exact max_le ((hx_bd s hs).trans (le_max_left _ _))
      ((abs_le_of_derivWithin_abs_le ht₀ hy_c hy0 (by positivity) hy_d
        (fun τ hτ ↦ hmw hβ hτ (hdom hfg.2.1.continuous (abs_le.mp (hx_bd τ hτ)))) hs).trans
        (le_max_right _ _))
  have hK : 0 ≤ K := by linarith [(le_max_right B 0).trans (le_planarAprBound lam α β f g a b B)]
  have hγ_sol := (isSolOn_clamped hK fun s hs ↦ (hbd s hs).trans (by linarith)).mp hγ_solK
  have heq (t : ℝ) (ht : t ∈ Icc a b) : planarFlow lam α β f g t₀ t z₀ = γ t :=
    (eq_planarFlow_of_hasDerivWithinAt ht₀ ht hα hβ hfg.1 hfg.2.1 hγ_init hγ_sol).symm
  refine ⟨fun t ht ↦ ⟨heq t ht, heq t ht ▸ hbd t ht⟩, fun t ht ↦ ?_⟩
  have hd := ((hγ_sol t ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    ).congr_of_eventuallyEq (Filter.eventually_of_mem (Icc_mem_nhds ht.1 ht.2) heq)
  rwa [← heq t ⟨ht.1.le, ht.2.le⟩] at hd
theorem norm_planarFlow_le_planarAprBound {a b t₀ t B : ℝ} (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b)
    {z₀ : ℝ × ℝ} (hz₀ : ‖z₀‖ ≤ B) :
    ‖planarFlow lam α β f g t₀ t z₀‖ ≤ planarAprBound lam α β f g a b B :=
  ((planarFlow_clamped_spec hlam hα hβ hα_nn hβ_nn hfg ht₀ hz₀).1 t ht).2
theorem hasDerivAt_planarFlow (t₀ : ℝ) (z₀ : ℝ × ℝ) (t : ℝ) : HasDerivAt
    (fun s ↦ planarFlow lam α β f g t₀ s z₀)
    (generalPlanarField lam α β f g t (planarFlow lam α β f g t₀ t z₀)) t :=
  (planarFlow_clamped_spec (a := min t₀ t - 1) (b := max t₀ t + 1) hlam hα hβ hα_nn hβ_nn hfg
    ⟨by linarith [min_le_left t₀ t], by linarith [le_max_left t₀ t]⟩ le_rfl).2 t
    ⟨by linarith [min_le_right t₀ t], by linarith [le_max_right t₀ t]⟩
theorem planarFlow_comp (t₀ t₁ t₂ : ℝ) (z₀ : ℝ × ℝ) :
    planarFlow lam α β f g t₁ t₂ (planarFlow lam α β f g t₀ t₁ z₀) =
      planarFlow lam α β f g t₀ t₂ z₀ := (eq_planarFlow_of_isGlobalODESol hα hβ hfg.1 hfg.2.1
  (hasDerivAt_planarFlow hlam hα hβ hα_nn hβ_nn hfg t₀ z₀) t₁ t₂).symm
theorem continuous_planarFlow (t₀ t : ℝ) : Continuous (planarFlow lam α β f g t₀ t) := by
  rw [continuous_iff_continuousAt]; intro w₀; let a := min t₀ t; let b := max t₀ t
  have ht₀ : t₀ ∈ Icc a b := ⟨min_le_left _ _, le_max_left _ _⟩
  have ht : t ∈ Icc a b := ⟨min_le_right _ _, le_max_right _ _⟩
  obtain ⟨hFK_c, L, hFK_l⟩ := clampedPlanarField_lipschitz (lam := lam) (a := a) (b := b)
    (K := planarAprBound lam α β f g a b (‖w₀‖ + 1) + 1) hα hβ hfg.1 hfg.2.1
  exact ((LipschitzWith.of_dist_le_mul (K := (exp (L * |t - t₀|)).toNNReal) fun x y ↦ by
      rw [coe_toNNReal _ (exp_pos _).le, mul_comm]
      exact ODE.dist_nonautFlow_self_le ht₀ ht hFK_c.continuousOn hFK_l x y).continuous
    ).continuousAt.congr (Filter.eventually_of_mem (ball_mem_nhds w₀ zero_lt_one) fun z₀ hz₀ ↦
      (((planarFlow_clamped_spec hlam hα hβ hα_nn hβ_nn hfg ht₀ (by
        rw [mem_ball, dist_eq_norm] at hz₀; linarith [norm_sub_norm_le z₀ w₀])).1 t ht).1).symm)
/-- Global nonautonomous flow homeomorphism `(ℝ × ℝ) ≃ₜ (ℝ × ℝ)` from time `t₀` to time `t`. -/
noncomputable def planarFlowHomeo (t₀ t : ℝ) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
  ⟨⟨planarFlow lam α β f g t₀ t, planarFlow lam α β f g t t₀,
    fun _ ↦ by rw [planarFlow_comp hlam hα hβ hα_nn hβ_nn hfg, planarFlow_init],
    fun _ ↦ by rw [planarFlow_comp hlam hα hβ hα_nn hβ_nn hfg, planarFlow_init]⟩,
   continuous_planarFlow hlam hα hβ hα_nn hβ_nn hfg t₀ t,
   continuous_planarFlow hlam hα hβ hα_nn hβ_nn hfg t t₀⟩
@[simp] theorem planarFlowHomeo_apply (t₀ t : ℝ) (z₀ : ℝ × ℝ) :
    planarFlowHomeo hlam hα hβ hα_nn hβ_nn hfg t₀ t z₀ = planarFlow lam α β f g t₀ t z₀ := rfl
@[simp] theorem planarFlowHomeo_symm_apply (t₀ t : ℝ) (p : ℝ × ℝ) :
    (planarFlowHomeo hlam hα hβ hα_nn hβ_nn hfg t₀ t).symm p = planarFlow lam α β f g t t₀ p := rfl
end PlanarNonnegAPI
section PlanarPeriodicAPI
variable {T lam : ℝ} {α β f g : ℝ → ℝ} (hlam : 0 ≤ lam) (hw : AdmissibleWeights T α β)
  (hfg : AdmissibleNonlinearities f g)
include hlam hw hfg
theorem planarFlow_shift_period (k : ℤ) (t₀ t : ℝ) (z₀ : ℝ × ℝ) :
    planarFlow lam α β f g (t₀ + (k : ℝ) * T) (t + (k : ℝ) * T) z₀ =
      planarFlow lam α β f g t₀ t z₀ := by
  let γ : ℝ → ℝ × ℝ := timeShift (-(k : ℝ) * T) (fun s ↦ planarFlow lam α β f g t₀ s z₀)
  have hγ : IsGlobalODESol (generalPlanarField lam α β f g) γ := by
    simpa only [Int.cast_neg, neg_mul, γ] using isGlobalODESol_timeShift_int_mul
      (fun s p ↦ by simp [generalPlanarField, hw.2.2.2.1 s, hw.2.2.2.2.1 s]) (-k)
      (hasDerivAt_planarFlow hlam hw.2.1 hw.2.2.1 hw.alpha_nonneg hw.beta_nonneg hfg t₀ z₀)
  have he := eq_planarFlow_of_isGlobalODESol hw.2.1 hw.2.2.1 hfg.1 hfg.2.1 hγ
    (t₀ + (k : ℝ) * T) (t + (k : ℝ) * T)
  rw [show γ (t₀ + (k : ℝ) * T) = z₀ by simp [γ]] at he
  simpa only [γ, timeShift_apply, show t + (k : ℝ) * T + -(k : ℝ) * T = t by ring] using he.symm
/-- Period-`T` Poincaré return homeomorphism `(ℝ × ℝ) ≃ₜ (ℝ × ℝ)` for `generalPlanarField`. -/
noncomputable def planarPoincareMap : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
  planarFlowHomeo hlam hw.2.1 hw.2.2.1 hw.alpha_nonneg hw.beta_nonneg hfg 0 T
@[simp] theorem planarPoincareMap_apply (z₀ : ℝ × ℝ) :
    planarPoincareMap hlam hw hfg z₀ = planarFlow lam α β f g 0 T z₀ := rfl
theorem planarPoincareMap_zpow_nat (n : ℕ) (z₀ : ℝ × ℝ) :
    (planarPoincareMap hlam hw hfg ^ (n : ℤ)) z₀ = planarFlow lam α β f g 0 ((n : ℝ) * T) z₀ := by
  rw [zpow_natCast]; induction n with
  | zero => simp
  | succ m ih =>
    have hs := planarFlow_shift_period hlam hw hfg m 0 T (planarFlow lam α β f g 0 (m * T) z₀)
    rw [Int.cast_natCast, zero_add] at hs
    rw [pow_succ', Homeomorph.mul_apply, ih, planarPoincareMap_apply, ← hs,
      planarFlow_comp hlam hw.2.1 hw.2.2.1 hw.alpha_nonneg hw.beta_nonneg hfg]; push_cast; ring_nf
theorem periodic_sol_iff_poincare_fixed {n : ℕ} (hn : 1 ≤ n) (z₀ : ℝ × ℝ) :
    (planarPoincareMap hlam hw hfg ^ (n : ℤ)) z₀ = z₀ ↔ IsPeriodicSol ((n : ℝ) * T)
      (generalPlanarField lam α β f g) (fun t ↦ planarFlow lam α β f g 0 t z₀) := by
  rw [planarPoincareMap_zpow_nat]
  have hsol := hasDerivAt_planarFlow hlam hw.2.1 hw.2.2.1 hw.alpha_nonneg hw.beta_nonneg hfg 0 z₀
  refine ⟨fun hfix ↦ ?_, fun hper ↦ by simpa only [zero_add, planarFlow_init] using hper.1 0⟩
  obtain ⟨y, hy_per, hy_eq, -⟩ := ODE.exists_isNonautPeriodicODESol_of_eq_endpoint (t₀ := 0)
    (ω := (n : ℝ) * T) (K := univ) (mul_pos (Nat.cast_pos.mpr (by omega)) hw.1)
    (fun t p ↦ by simp [generalPlanarField, hw.2.2.2.1.nat_mul n t, hw.2.2.2.2.1.nat_mul n t])
    (fun _ _ ↦ mem_univ _) (fun s _ ↦ (hsol s).hasDerivWithinAt)
    (by simpa only [zero_add, planarFlow_init] using hfix)
  have hy0 := hy_eq ⟨le_rfl, by linarith [mul_nonneg (Nat.cast_nonneg n) hw.1.le]⟩
  have hy_all (t : ℝ) : y t = planarFlow lam α β f g 0 t z₀ := by
    simpa [hy0] using eq_planarFlow_of_isGlobalODESol hw.2.1 hw.2.2.1 hfg.1 hfg.2.1 hy_per.2 0 t
  exact ⟨fun t ↦ by dsimp only; rw [← hy_all (t + (n : ℝ) * T), ← hy_all t, hy_per.1 t], hsol⟩
end PlanarPeriodicAPI
/-- Positive-quadrant nonautonomous Lotka-Volterra flow via logarithmic conjugacy. -/
noncomputable def volterraFlow (lam : ℝ) (α β : ℝ → ℝ) (t₀ t : ℝ) (z₀ : ℝ × ℝ) : ℝ × ℝ :=
  expCoord (planarFlow lam α β expSubOne expSubOne t₀ t (logCoord z₀))
theorem volterraFlow_init (lam : ℝ) (α β : ℝ → ℝ) (t₀ : ℝ) {p : ℝ × ℝ} (hp : 0 < p.1 ∧ 0 < p.2) :
    volterraFlow lam α β t₀ t₀ p = p := by simp [volterraFlow, expCoord_logCoord hp]
theorem volterraFlow_pos (lam : ℝ) (α β : ℝ → ℝ) (t₀ t : ℝ) (z₀ : ℝ × ℝ) :
    0 < (volterraFlow lam α β t₀ t z₀).1 ∧ 0 < (volterraFlow lam α β t₀ t z₀).2 :=
  ⟨exp_pos _, exp_pos _⟩
theorem eq_volterraFlow_of_isGlobalODESol {lam : ℝ} {α β : ℝ → ℝ} (hα : Continuous α)
    (hβ : Continuous β) {z : ℝ → ℝ × ℝ} (hz_pos : ∀ s, 0 < (z s).1 ∧ 0 < (z s).2)
    (hz : IsGlobalODESol (volterraField lam α β) z) (t₀ t : ℝ) :
    z t = volterraFlow lam α β t₀ t (z t₀) :=
  (expCoord_logCoord (hz_pos t)).symm.trans <| congrArg expCoord <| eq_planarFlow_of_isGlobalODESol
    hα hβ admissibleNonlinearities_expSubOne.1 admissibleNonlinearities_expSubOne.2.1
    ((isGlobalODESol_logCoord_iff hz_pos).mpr hz) t₀ t
section VolterraNonnegAPI
variable {lam : ℝ} {α β : ℝ → ℝ} (hlam : 0 ≤ lam) (hα : Continuous α) (hβ : Continuous β)
  (hα_nn : ∀ s, 0 ≤ α s) (hβ_nn : ∀ s, 0 ≤ β s)
include hlam hα hβ hα_nn hβ_nn
theorem hasDerivAt_volterraFlow (t₀ : ℝ) (z₀ : ℝ × ℝ) (t : ℝ) : HasDerivAt
    (fun s ↦ volterraFlow lam α β t₀ s z₀) (volterraField lam α β t (volterraFlow lam α β t₀ t z₀))
    t := isGlobalODESol_expCoord_iff.mpr (hasDerivAt_planarFlow hlam hα hβ hα_nn hβ_nn
  admissibleNonlinearities_expSubOne t₀ (logCoord z₀)) t
theorem volterraFlow_comp (t₀ t₁ t₂ : ℝ) (z₀ : ℝ × ℝ) :
    volterraFlow lam α β t₁ t₂ (volterraFlow lam α β t₀ t₁ z₀) = volterraFlow lam α β t₀ t₂ z₀ :=
  (eq_volterraFlow_of_isGlobalODESol hα hβ (fun s ↦ volterraFlow_pos lam α β t₀ s z₀)
    (hasDerivAt_volterraFlow hlam hα hβ hα_nn hβ_nn t₀ z₀) t₁ t₂).symm
end VolterraNonnegAPI
@[simp] theorem volterraFlow_equilibrium {lam : ℝ} {α β : ℝ → ℝ} (hα : Continuous α)
    (hβ : Continuous β) (t₀ t : ℝ) : volterraFlow lam α β t₀ t (1, 1) = (1, 1) :=
  (eq_volterraFlow_of_isGlobalODESol hα hβ (fun _ ↦ ⟨zero_lt_one, zero_lt_one⟩)
    (equilibrium_isCoexistenceState 1 lam α β).1.2 t₀ t).symm
theorem isNontrivialCoexistenceState_iff_nontrivialSol {ω lam : ℝ} {α β : ℝ → ℝ}
    (hα : Continuous α) (hβ : Continuous β) {z : ℝ → ℝ × ℝ} :
    IsNontrivialCoexistenceState ω lam α β z ↔ IsCoexistenceState ω lam α β z ∧ IsNontrivialSol z :=
  and_congr_right fun hz ↦ ⟨fun h0 ↦ ⟨0, h0⟩, fun ⟨t, ht⟩ h0 ↦ ht <| by
    rw [eq_volterraFlow_of_isGlobalODESol hα hβ hz.2 hz.1.2 0 t, h0]
    exact volterraFlow_equilibrium hα hβ 0 t⟩
/-- Period-`T` Lotka-Volterra Poincaré map `z₀ ↦ volterraFlow lam α β 0 T z₀`. -/
noncomputable def volterraPoincareMap (T lam : ℝ) (α β : ℝ → ℝ) : ℝ × ℝ → ℝ × ℝ :=
  volterraFlow lam α β 0 T
@[simp] theorem volterraPoincareMap_apply (T lam : ℝ) (α β : ℝ → ℝ) (z₀ : ℝ × ℝ) :
    volterraPoincareMap T lam α β z₀ = volterraFlow lam α β 0 T z₀ := rfl
section VolterraPeriodicAPI
variable {T lam : ℝ} {α β : ℝ → ℝ} (hlam : 0 ≤ lam) (hw : AdmissibleWeights T α β)
include hlam hw
theorem volterraPoincareMap_iterate (n : ℕ) {z₀ : ℝ × ℝ} (hz₀ : 0 < z₀.1 ∧ 0 < z₀.2) :
    (volterraPoincareMap T lam α β)^[n] z₀ = volterraFlow lam α β 0 ((n : ℝ) * T) z₀ := by
  dsimp [volterraFlow]; rw [← planarPoincareMap_zpow_nat hlam hw admissibleNonlinearities_expSubOne]
  induction n with
  | zero => simp [expCoord_logCoord hz₀]
  | succ m ih => rw [iterate_succ_apply', ih, volterraPoincareMap_apply, volterraFlow,
      logCoord_expCoord, Nat.cast_succ, add_comm (m : ℤ) 1, zpow_add, zpow_one,
      Homeomorph.mul_apply, planarPoincareMap_apply]
theorem isCoexistenceState_volterraFlow_iff_iterate_eq {n : ℕ} (hn : 1 ≤ n) {z₀ : ℝ × ℝ}
    (hz₀ : 0 < z₀.1 ∧ 0 < z₀.2) : IsCoexistenceState ((n : ℝ) * T) lam α β
      (fun t ↦ volterraFlow lam α β 0 t z₀) ↔ (volterraPoincareMap T lam α β)^[n] z₀ = z₀ := by
  change IsCoexistenceState _ _ _ _ (expCoord ∘ _) ↔ _; rw [isCoexistenceState_expCoord_iff,
    logVolterraField, ← periodic_sol_iff_poincare_fixed hlam hw admissibleNonlinearities_expSubOne
      hn (logCoord z₀), planarPoincareMap_zpow_nat, volterraPoincareMap_iterate hlam hw n hz₀,
    volterraFlow]
  exact ⟨fun h ↦ by rw [h, expCoord_logCoord hz₀],
    fun h ↦ expCoord_injective (by rw [h, expCoord_logCoord hz₀])⟩
/-- Bijection between positive fixed points of `volterraPoincareMap^[n]` and coexistence states. -/
noncomputable def coexistenceStateEquivFixedPoints {n : ℕ} (hn : 1 ≤ n) :
    {z : ℝ → ℝ × ℝ // IsCoexistenceState ((n : ℝ) * T) lam α β z} ≃
      {z₀ : ℝ × ℝ // (0 < z₀.1 ∧ 0 < z₀.2) ∧ (volterraPoincareMap T lam α β)^[n] z₀ = z₀} where
  toFun z := ⟨z.1 0, z.2.2 0, (isCoexistenceState_volterraFlow_iff_iterate_eq hlam hw hn
    (z.2.2 0)).mp <| (show (fun t ↦ volterraFlow lam α β 0 t (z.1 0)) = z.1 from funext fun t ↦
      (eq_volterraFlow_of_isGlobalODESol hw.2.1 hw.2.2.1 z.2.2 z.2.1.2 0 t).symm).symm ▸ z.2⟩
  invFun z₀ := ⟨fun t ↦ volterraFlow lam α β 0 t z₀.1,
    (isCoexistenceState_volterraFlow_iff_iterate_eq hlam hw hn z₀.2.1).mpr z₀.2.2⟩
  left_inv z := Subtype.ext <| funext fun t ↦
    (eq_volterraFlow_of_isGlobalODESol hw.2.1 hw.2.2.1 z.2.2 z.2.1.2 0 t).symm
  right_inv z₀ := Subtype.ext <| volterraFlow_init lam α β 0 z₀.2.1
end VolterraPeriodicAPI
/-! ### 4. Closed-Form Step Integration and Single-Hump Shear Maps -/
theorem planarFlow_on_beta_zero {lam t₀ t₁ : ℝ} {α β f g : ℝ → ℝ} (hα : Continuous α)
    (hβ : Continuous β) (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hβ0 : ∀ s ∈ uIcc t₀ t₁, β s = 0) (z₀ : ℝ × ℝ) :
    planarFlow lam α β f g t₀ t₁ z₀ = (z₀.1 - lam * f z₀.2 * ∫ s in t₀..t₁, α s, z₀.2) :=
  (eq_planarFlow_of_hasDerivWithinAt (γ := fun t ↦ (z₀.1 - lam * f z₀.2 * ∫ s in t₀..t, α s, z₀.2))
    ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩ hα hβ hf hg (by simp)
    fun t ht ↦ HasDerivWithinAt.prodMk
      ((((hasDerivAt_const t z₀.1).fun_sub (((hα.integral_hasStrictDerivAt t₀ t).hasDerivAt
        ).const_mul (lam * f z₀.2))).congr_deriv (by ring)).hasDerivWithinAt)
      (by rw [hβ0 t ht, mul_zero, zero_mul]; exact (hasDerivAt_const t z₀.2).hasDerivWithinAt)).symm
theorem planarFlow_on_alpha_zero {lam t₀ t₁ : ℝ} {α β f g : ℝ → ℝ} (hα : Continuous α)
    (hβ : Continuous β) (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hα0 : ∀ s ∈ uIcc t₀ t₁, α s = 0) (z₀ : ℝ × ℝ) :
    planarFlow lam α β f g t₀ t₁ z₀ = (z₀.1, z₀.2 + lam * g z₀.1 * ∫ s in t₀..t₁, β s) :=
  (eq_planarFlow_of_hasDerivWithinAt (γ := fun t ↦ (z₀.1, z₀.2 + lam * g z₀.1 * ∫ s in t₀..t, β s))
    ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩ hα hβ hf hg (by simp)
    fun t ht ↦ HasDerivWithinAt.prodMk
      (by rw [hα0 t ht, mul_zero, zero_mul]; exact (hasDerivAt_const t z₀.1).hasDerivWithinAt)
      ((((hasDerivAt_const t z₀.2).fun_add (((hβ.integral_hasStrictDerivAt t₀ t).hasDerivAt
        ).const_mul (lam * g z₀.1))).congr_deriv (by ring)).hasDerivWithinAt)).symm
/-- Elementary `α`-interval shear `(u, v) ↦ (u * exp((1 - v) * lam * A), v)`. -/
noncomputable def alphaShear (lam A : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 * exp ((1 - p.2) * lam * A), p.2)
theorem alphaShear_apply (lam A : ℝ) (p : ℝ × ℝ) :
    alphaShear lam A p = (p.1 * exp ((1 - p.2) * lam * A), p.2) := rfl
theorem alphaShear_add (lam A₁ A₂ : ℝ) (p : ℝ × ℝ) : alphaShear lam A₂ (alphaShear lam A₁ p) =
    alphaShear lam (A₁ + A₂) p := by ext <;> simp only [alphaShear, mul_assoc, ← exp_add]; ring_nf
/-- Elementary `β`-interval shear `(u, v) ↦ (u, v * exp((u - 1) * lam * B))`. -/
noncomputable def betaShear (lam B : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1, p.2 * exp ((p.1 - 1) * lam * B))
theorem betaShear_apply (lam B : ℝ) (p : ℝ × ℝ) :
    betaShear lam B p = (p.1, p.2 * exp ((p.1 - 1) * lam * B)) := rfl
theorem betaShear_add (lam B₁ B₂ : ℝ) (p : ℝ × ℝ) : betaShear lam B₂ (betaShear lam B₁ p) =
    betaShear lam (B₁ + B₂) p := by ext <;> simp only [betaShear, mul_assoc, ← exp_add]; ring_nf
theorem volterraFlow_on_beta_zero {lam t₀ t₁ : ℝ} {α β : ℝ → ℝ} (hα : Continuous α)
    (hβ : Continuous β) (hβ0 : ∀ s ∈ uIcc t₀ t₁, β s = 0) {z₀ : ℝ × ℝ} (hz₀ : 0 < z₀.1 ∧ 0 < z₀.2) :
    volterraFlow lam α β t₀ t₁ z₀ = alphaShear lam (∫ s in t₀..t₁, α s) z₀ := by
  rw [volterraFlow, planarFlow_on_beta_zero hα hβ admissibleNonlinearities_expSubOne.1
    admissibleNonlinearities_expSubOne.2.1 hβ0]
  ext <;> simp only [expCoord, logCoord, expSubOne, exp_log hz₀.1, exp_log hz₀.2, alphaShear,
    sub_eq_add_neg, exp_add]; ring_nf
theorem volterraFlow_on_alpha_zero {lam t₀ t₁ : ℝ} {α β : ℝ → ℝ} (hα : Continuous α)
    (hβ : Continuous β) (hα0 : ∀ s ∈ uIcc t₀ t₁, α s = 0) {z₀ : ℝ × ℝ} (hz₀ : 0 < z₀.1 ∧ 0 < z₀.2) :
    volterraFlow lam α β t₀ t₁ z₀ = betaShear lam (∫ s in t₀..t₁, β s) z₀ := by
  rw [volterraFlow, planarFlow_on_alpha_zero hα hβ admissibleNonlinearities_expSubOne.1
    admissibleNonlinearities_expSubOne.2.1 hα0]
  ext <;> simp only [expCoord, logCoord, expSubOne, exp_log hz₀.1, exp_log hz₀.2, betaShear,
    exp_add]; ring_nf
/-- Single-hump `α`-then-`β` Poincaré shear map `betaShear lam B ∘ alphaShear lam A`. -/
noncomputable def singleHumpMapAB (lam A B : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  betaShear lam B (alphaShear lam A p)
theorem singleHumpMapAB_apply (lam A B : ℝ) (p : ℝ × ℝ) :
    singleHumpMapAB lam A B p = betaShear lam B (alphaShear lam A p) := rfl
/-- Single-hump `β`-then-`α` Poincaré shear map `alphaShear lam A ∘ betaShear lam B`. -/
noncomputable def singleHumpMapBA (lam A B : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  alphaShear lam A (betaShear lam B p)
theorem singleHumpMapBA_apply (lam A B : ℝ) (p : ℝ × ℝ) :
    singleHumpMapBA lam A B p = alphaShear lam A (betaShear lam B p) := rfl
@[simp] theorem alphaShear_inv (lam A : ℝ) (p : ℝ × ℝ) : alphaShear (-lam) A (alphaShear lam A p) =
    p := by simpa [alphaShear, mul_neg, neg_mul] using alphaShear_add lam A (-A) p
@[simp] theorem betaShear_inv (lam B : ℝ) (p : ℝ × ℝ) : betaShear (-lam) B (betaShear lam B p) =
    p := by simpa [betaShear, mul_neg, neg_mul] using betaShear_add lam B (-B) p
@[simp] theorem singleHumpMapBA_neg_comp_AB (lam A B : ℝ) (p : ℝ × ℝ) : singleHumpMapBA (-lam) A B
    (singleHumpMapAB lam A B p) = p := by simp [singleHumpMapAB, singleHumpMapBA]
@[simp] theorem singleHumpMapAB_neg_comp_BA (lam A B : ℝ) (p : ℝ × ℝ) : singleHumpMapAB (-lam) A B
    (singleHumpMapBA lam A B p) = p := by simp [singleHumpMapAB, singleHumpMapBA]
private lemma bijOn_posQ {F G : ℝ × ℝ → ℝ × ℝ} (hF : MapsTo F posQuadrant posQuadrant)
    (hG : MapsTo G posQuadrant posQuadrant) (h1 : LeftInverse G F) (h2 : LeftInverse F G) :
    BijOn F posQuadrant posQuadrant := ⟨hF, h1.injective.injOn, fun q hq ↦ ⟨G q, hG hq, h2 q⟩⟩
theorem bijOn_singleHumpMapAB_posQuadrant (lam A B : ℝ) :
    BijOn (singleHumpMapAB lam A B) posQuadrant posQuadrant :=
  bijOn_posQ (fun _ h ↦ ⟨mul_pos h.1 (exp_pos _), mul_pos h.2 (exp_pos _)⟩)
    (fun _ h ↦ ⟨mul_pos h.1 (exp_pos _), mul_pos h.2 (exp_pos _)⟩)
    (singleHumpMapBA_neg_comp_AB _ _ _)
    fun q ↦ by simpa using singleHumpMapAB_neg_comp_BA (-lam) _ _ q
theorem bijOn_singleHumpMapBA_posQuadrant (lam A B : ℝ) :
    BijOn (singleHumpMapBA lam A B) posQuadrant posQuadrant :=
  bijOn_posQ (fun _ h ↦ ⟨mul_pos h.1 (exp_pos _), mul_pos h.2 (exp_pos _)⟩)
    (fun _ h ↦ ⟨mul_pos h.1 (exp_pos _), mul_pos h.2 (exp_pos _)⟩)
    (singleHumpMapAB_neg_comp_BA _ _ _)
    fun q ↦ by simpa using singleHumpMapBA_neg_comp_AB (-lam) _ _ q
section DisjointHumpPoincare
variable {T lam t₀ t₁ t₂ t₃ : ℝ} {α β : ℝ → ℝ} (hlam : 0 ≤ lam) (hw : AdmissibleWeights T α β)
  (ht₀ : 0 ≤ t₀) (ht₀₁ : t₀ < t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂₃ : t₂ < t₃) (ht₃ : t₃ ≤ T)
include ht₀ ht₀₁ ht₁₂ ht₂₃ ht₃
private lemma supp_split_Icc {u v : ℝ → ℝ} (hu : Continuous u) (hv : Continuous v)
    (hu_s : ∀ t ∈ Icc 0 T, t ∉ Icc t₀ t₁ → u t = 0)
    (hv_s : ∀ t ∈ Icc 0 T, t ∉ Icc t₂ t₃ → v t = 0) :
    ((∀ s ∈ uIcc 0 t₁, v s = 0) ∧ ∫ s in 0..t₁, u s = ∫ s in 0..T, u s) ∧
      (∀ s ∈ uIcc t₁ T, u s = 0) ∧ ∫ s in t₁..T, v s = ∫ s in 0..T, v s := by
  have hz {w : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hc : Continuous w) (h : ∀ s ∈ Ioo a b, w s = 0) :
      ∀ s ∈ Icc a b, w s = 0 := fun _ hs ↦ closure_minimal (t := w ⁻¹' {0}) h
    (isClosed_singleton.preimage hc) (closure_Ioo hab.ne ▸ hs)
  have hv0 : ∀ s ∈ uIcc 0 t₁, v s = 0 := uIcc_of_le (a := 0) (b := t₁) (by linarith) ▸
    hz (by linarith) hv fun s r ↦ hv_s s ⟨r.1.le, by linarith [r.2]⟩ fun h ↦ by linarith [h.1, r.2]
  have hu0 : ∀ s ∈ uIcc t₁ T, u s = 0 := uIcc_of_le (a := t₁) (b := T) (by linarith) ▸
    hz (by linarith) hu fun s r ↦ hu_s s ⟨by linarith [r.1], r.2.le⟩ fun h ↦ by linarith [h.2, r.1]
  refine ⟨⟨hv0, ?_⟩, hu0, ?_⟩
  · rw [← integral_add_adjacent_intervals (hu.intervalIntegrable 0 t₁) (hu.intervalIntegrable t₁ T),
      integral_congr (a := t₁) (b := T) (g := fun _ ↦ (0 : ℝ)) hu0]; simp
  · rw [← integral_add_adjacent_intervals (hv.intervalIntegrable 0 t₁) (hv.intervalIntegrable t₁ T),
      integral_congr (a := 0) (b := t₁) (g := fun _ ↦ (0 : ℝ)) hv0]; simp
include hlam hw
theorem volterraPoincareMap_eq_singleHumpMapAB (hα_supp : ∀ t ∈ Icc 0 T, t ∉ Icc t₀ t₁ → α t = 0)
    (hβ_supp : ∀ t ∈ Icc 0 T, t ∉ Icc t₂ t₃ → β t = 0) {p : ℝ × ℝ} (hp : 0 < p.1 ∧ 0 < p.2) :
    volterraPoincareMap T lam α β p =
      singleHumpMapAB lam (∫ s in 0..T, α s) (∫ s in 0..T, β s) p := by
  obtain ⟨⟨hβ0, hαI⟩, hα0, hβI⟩ :=
    supp_split_Icc ht₀ ht₀₁ ht₁₂ ht₂₃ ht₃ hw.2.1 hw.2.2.1 hα_supp hβ_supp
  rw [volterraPoincareMap_apply,
    ← volterraFlow_comp hlam hw.2.1 hw.2.2.1 hw.alpha_nonneg hw.beta_nonneg 0 t₁ T p,
    volterraFlow_on_alpha_zero hw.2.1 hw.2.2.1 hα0 (volterraFlow_pos lam α β 0 t₁ p),
    volterraFlow_on_beta_zero hw.2.1 hw.2.2.1 hβ0 hp, singleHumpMapAB, hαI, hβI]
theorem volterraPoincareMap_eq_singleHumpMapBA (hβ_supp : ∀ t ∈ Icc 0 T, t ∉ Icc t₀ t₁ → β t = 0)
    (hα_supp : ∀ t ∈ Icc 0 T, t ∉ Icc t₂ t₃ → α t = 0) {p : ℝ × ℝ} (hp : 0 < p.1 ∧ 0 < p.2) :
    volterraPoincareMap T lam α β p =
      singleHumpMapBA lam (∫ s in 0..T, α s) (∫ s in 0..T, β s) p := by
  obtain ⟨⟨hα0, hβI⟩, hβ0, hαI⟩ :=
    supp_split_Icc ht₀ ht₀₁ ht₁₂ ht₂₃ ht₃ hw.2.2.1 hw.2.1 hβ_supp hα_supp
  rw [volterraPoincareMap_apply,
    ← volterraFlow_comp hlam hw.2.1 hw.2.2.1 hw.alpha_nonneg hw.beta_nonneg 0 t₁ T p,
    volterraFlow_on_beta_zero hw.2.1 hw.2.2.1 hβ0 (volterraFlow_pos lam α β 0 t₁ p),
    volterraFlow_on_alpha_zero hw.2.1 hw.2.2.1 hα0 hp, singleHumpMapBA, hαI, hβI]
end DisjointHumpPoincare
/-! ### 5. Topological Horseshoes and Coin-Tossing Chaotic Dynamics -/
/-- Coin-tossing chaotic dynamics on `ℓ ≥ 2` pairwise disjoint compact subsets of `Q`. -/
def InducesChaoticDynamics (ℓ : ℕ) (Φ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (Q : Set (ℝ × ℝ)) : Prop :=
  2 ≤ ℓ ∧ ∃ H : Fin ℓ → Set (ℝ × ℝ), (∀ j, (H j).Nonempty ∧ IsCompact (H j) ∧ H j ⊆ Q) ∧
    Pairwise (Disjoint on H) ∧ (∀ s : ℤ → Fin ℓ, ∃ z ∈ Q, ∀ i : ℤ, (Φ ^ i) z ∈ H (s i)) ∧
    ∀ n : ℕ, 1 ≤ n → ∀ s : ℤ → Fin ℓ, (∀ i : ℤ, s (i + (n : ℤ)) = s i) →
      ∃ z ∈ Q, (Φ ^ (n : ℤ)) z = z ∧ ∀ i : ℤ, (Φ ^ i) z ∈ H (s i)
@[simp, grind =] theorem inducesChaoticDynamics_iff {ℓ : ℕ} {Φ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
    {Q : Set (ℝ × ℝ)} : InducesChaoticDynamics ℓ Φ Q ↔ 2 ≤ ℓ ∧ ∃ H : Fin ℓ → Set (ℝ × ℝ),
      (∀ j, (H j).Nonempty ∧ IsCompact (H j) ∧ H j ⊆ Q) ∧ Pairwise (Disjoint on H) ∧
      (∀ s : ℤ → Fin ℓ, ∃ z ∈ Q, ∀ i : ℤ, (Φ ^ i) z ∈ H (s i)) ∧
      ∀ n : ℕ, 1 ≤ n → ∀ s : ℤ → Fin ℓ, (∀ i : ℤ, s (i + (n : ℤ)) = s i) →
        ∃ z ∈ Q, (Φ ^ (n : ℤ)) z = z ∧ ∀ i : ℤ, (Φ ^ i) z ∈ H (s i) := Iff.rfl
/-- Existence of a topological horseshoe (`InducesChaoticDynamics ℓ Φ Q` for some `ℓ ≥ 2`). -/
abbrev HasTopologicalHorseshoe (Φ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)) (Q : Set (ℝ × ℝ)) : Prop :=
  ∃ ℓ : ℕ, InducesChaoticDynamics ℓ Φ Q
theorem exists_minimalPeriod_of_inducesChaoticDynamics {ℓ n : ℕ} {Φ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
    {Q : Set (ℝ × ℝ)} (hchaos : InducesChaoticDynamics ℓ Φ Q) (hn : 1 ≤ n) (s : ℤ → Fin ℓ)
    (hs_per : ∀ i : ℤ, s (i + (n : ℤ)) = s i)
    (hs_min : ∀ d : ℕ, 1 ≤ d → d < n → ∃ i : ℤ, s (i + (d : ℤ)) ≠ s i) :
    ∃ z ∈ Q, (Φ ^ (n : ℤ)) z = z ∧ ∀ d : ℕ, 1 ≤ d → d < n → (Φ ^ (d : ℤ)) z ≠ z := by
  obtain ⟨_, H, _, hdisj, _, hper⟩ := hchaos; obtain ⟨z, hzQ, hzn, hzi⟩ := hper n hn s hs_per
  refine ⟨z, hzQ, hzn, fun d hd1 hdn hzd ↦ ?_⟩; obtain ⟨i, hi⟩ := hs_min d hd1 hdn
  have heq : (Φ ^ (i + (d : ℤ))) z = (Φ ^ i) z := by rw [zpow_add, Homeomorph.mul_apply, hzd]
  exact disjoint_left.mp (hdisj hi) (hzi (i + (d : ℤ))) (heq ▸ hzi i)
end Papers.arxiv_2212_11280
