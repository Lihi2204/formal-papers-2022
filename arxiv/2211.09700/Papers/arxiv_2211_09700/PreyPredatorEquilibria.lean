module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abha Tripathi, S. P. Tiwari, J. Kavikumar,
   "Granular F-transform and its application", arXiv:2211.09700 (v1),
   https://arxiv.org/abs/2211.09700. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_09700.Defs
public import PaperLib.Analysis.ODE.RouthHurwitz
public import Mathlib.Analysis.Calculus.FDeriv.Basic

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fuzzy Prey-Predator Formulation, Equilibria, and Stability Equivalence

Section 4.1 and the first half of Section 4.2 (`abb.tex:353-481`) of `arXiv:2211.09700v1`
(*Granular $F$-transform and its application* by Abha Tripathi, S. P. Tiwari, and J. Kavikumar),
formalized under standard Lean axioms.

## Main declarations

- **HMF formulation equivalence (Equations (1)–(3))**:
  `hasDerivWithinAt_hmf_of_grPreyPredator`, `hmf_grDeriv_eq_hmfPreyPredatorField_iff`,
  `grPreyPredatorIVP_iff_hmfIVP`.
- **Equilibrium predicates**:
  `IsPreyPredatorEquilibrium`, `IsFuzzyEquilibrium`, `IsCoupledFuzzyEquilibrium`,
  `isFuzzyEquilibrium_iff`, `isCoupledFuzzyEquilibrium_iff`.
- **Eight equilibrium families $E_0$–$E_7$, positivity, and boundary coincidence**:
  `isPreyPredatorEquilibrium_eqE0`–`isPreyPredatorEquilibrium_eqE7`,
  `isFuzzyEquilibrium_ofReal_eqE0`–`isFuzzyEquilibrium_ofReal_eqE3`, `eqE4_pos`, `eqE5_pos`,
  `eqE6_pos`, `eqE7_pos_iff`, `eqE7_lt_one_iff`, `eqE7_eq_eqE6_of_eq`, and the counterexample
  `erratum_eqE7_positivity_swapped_ratios`.
- **Fuzzy stability definitions and Theorem 4.1 (Definitions 4.2–4.4, Theorem 4.1)**:
  `hmfMatrix`, `hmfMatrixDecoupled`, `IsFuzzyMatrixStable`, `IsDecoupledFuzzyMatrixStable`,
  `isPositive_neg_one_smul_iff_hmf_neg`, `noncrispStableFuzzyMatrix`,
  `noncrispStableFuzzyMatrix_isFuzzyMatrixStable`,
  `noncrispStableFuzzyMatrix_isDecoupledFuzzyMatrixStable`, `coupledVsDecoupledStableMatrix`,
  `coupledVsDecoupledStableMatrix_separates`, `grLinearSystem_iff_hmfLinearSystem`,
  `grLinearSystem_iff_hmfLinearSystem_decoupled`, `IsDynamicallyLocallyAsymptoticallyStable`,
  `IsLocallyAsymptoticallyFuzzyStable`, `IsDecoupledLocallyAsymptoticallyFuzzyStable`,
  `IsFuzzyUnstable`, `IsDecoupledFuzzyUnstable`, `IsLyapunovFunctionOn`,
  `IsFuzzyLyapunovFunctionOn`, `IsParameterizedLyapunovStableOn`,
  `IsDecoupledParameterizedLyapunovStableOn`,
  `IsFuzzyLyapunovFunctionOn.isParameterizedLyapunovStableOn`,
  `erratum_thm4_1_fuzzyLyapunov_converse_false`.

## Source correspondence

From `abb.tex` (`arXiv:2211.09700v1`):
- Equations (1) and (3) (`abb.tex:358-387`):
  `hasDerivWithinAt_hmf_of_grPreyPredator`, `hmf_grDeriv_eq_hmfPreyPredatorField_iff`,
  `grPreyPredatorIVP_iff_hmfIVP`.
- Definition 4.1 (`abb.tex:392-399`) and Remark 4.1 (`abb.tex:400-402`):
  `IsPreyPredatorEquilibrium`, `IsFuzzyEquilibrium`,
  `IsCoupledFuzzyEquilibrium`, `isFuzzyEquilibrium_iff`, `isCoupledFuzzyEquilibrium_iff`.
- Equilibria (i)–(viii) and existence conditions (`abb.tex:404-458`):
  `isPreyPredatorEquilibrium_eqE0`–`isPreyPredatorEquilibrium_eqE7`, `eqE4_pos`, `eqE5_pos`,
  `eqE6_pos`, `eqE7_pos_iff`, `eqE7_lt_one_iff`, `eqE7_eq_eqE6_of_eq`,
  `erratum_eqE7_positivity_swapped_ratios`.
- Definitions 4.2–4.4 (`abb.tex:460-474`) and Theorem 4.1 (`abb.tex:475-481`):
  `IsFuzzyMatrixStable`, `IsDecoupledFuzzyMatrixStable`,
  `isPositive_neg_one_smul_iff_hmf_neg`, `noncrispStableFuzzyMatrix_isFuzzyMatrixStable`,
  `noncrispStableFuzzyMatrix_isDecoupledFuzzyMatrixStable`,
  `coupledVsDecoupledStableMatrix_separates`, `grLinearSystem_iff_hmfLinearSystem`,
  `grLinearSystem_iff_hmfLinearSystem_decoupled`, `IsDynamicallyLocallyAsymptoticallyStable`,
  `IsLocallyAsymptoticallyFuzzyStable`, `IsDecoupledLocallyAsymptoticallyFuzzyStable`,
  `IsFuzzyUnstable`, `IsDecoupledFuzzyUnstable`, `IsLyapunovFunctionOn`,
  `IsFuzzyLyapunovFunctionOn`, `IsParameterizedLyapunovStableOn`,
  `IsDecoupledParameterizedLyapunovStableOn`,
  `IsFuzzyLyapunovFunctionOn.isParameterizedLyapunovStableOn`,
  `erratum_thm4_1_fuzzyLyapunov_converse_false` (dynamical Hurwitz equivalences proved in
  `Papers.arxiv_2211_09700.PreyPredatorStability`).

## Formalization Notes

1. In `abb.tex:429-432`, the displayed positivity inequalities for $E_7$ swap the ratios inside
   both square roots ($\sqrt{a_2 / a_1}$ and $\sqrt{a_1 / a_2}$). The exact positivity
   characterization is proved in `eqE7_pos_iff`, while `erratum_eqE7_positivity_swapped_ratios`
   exhibits positive crisp parameters $(a_1, a_2, a_3, a_4, a_5) = (1, 16, 1, 1/4, 10)$ satisfying
   all three printed inequalities yet giving $p_{e_7} = -14/11 < 0$.
2. In Theorem 4.1 (`abb.tex:480`), a positive-definite crisp Lyapunov function $V$ ($V(x_e) = 0$
   and $V(x) > 0$ for $x \neq x_e$) cannot lift via $\mathbb{K}(\widehat{U}(\widehat{p})) =
   V(\mathbb{K}(\widehat{p}))$ to a `FuzzyNumber`-valued map on symmetric non-crisp fuzzy states
   centered at $x_e$ (`erratum_thm4_1_fuzzyLyapunov_converse_false`), whereas the forward HMF
   specialization from `IsFuzzyLyapunovFunctionOn` holds (`isParameterizedLyapunovStableOn`).
3. Following Remark 2.1(ii) (`abb.tex:72-74`) and Examples 4.1–4.4 (`abb.tex:529, 586, 643, 707`),
   the coupled-RDM predicates (`IsFuzzyMatrixStable`, `IsLocallyAsymptoticallyFuzzyStable`,
   `IsFuzzyUnstable`, `IsParameterizedLyapunovStableOn`) evaluate all parameter HMFs at a shared
   RDM coordinate $\mu \in [0, 1]$, while their `IsDecoupled*` counterparts quantify over
   independent parameter RDM coordinates (`μM : Fin m → Fin m → ℝ`, `μa : Fin 5 → ℝ`) matching
   Equation (3) (`abb.tex:379-386`). `coupledVsDecoupledStableMatrix_separates` shows the
   decoupled notion is strictly stronger. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2211_09700

open NumericalAnalysis

/-! ### Section 4.1: Equivalence of granular and HMF prey-predator formulations -/

/-- Forward HMF specialization (Equation (1) $\Rightarrow$ Equation (3)): if `x` has granular
derivatives `dx` within `s` at `u` whose HMF matches `hmfPreyPredatorField`, then each HMF
coordinate `t ↦ (x c t).hmf α (μx c)` satisfies the scalar ODE within `s` at `u`. -/
theorem hasDerivWithinAt_hmf_of_grPreyPredator
    (a : Fin 5 → FuzzyNumber) {x dx : Fin 3 → ℝ → FuzzyNumber} {s : Set ℝ} {u : ℝ}
    (hgr : ∀ c, HasGrDerivWithinAt (x c) (dx c u) s u)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (μa : Fin 5 → ℝ)
    {μx : Fin 3 → ℝ} (hμx : ∀ c, μx c ∈ Set.Icc (0 : ℝ) 1) (c : Fin 3)
    (heq : (dx c u).hmf α (μx c) =
      hmfPreyPredatorField a α μa (fun j ↦ (x j u).hmf α (μx j)) c) :
    HasDerivWithinAt (fun t ↦ (x c t).hmf α (μx c))
      (hmfPreyPredatorField a α μa (fun j ↦ (x j u).hmf α (μx j)) c) s u := by
  rw [← heq]
  exact hasDerivWithinAt_hmf_of_hasGrDerivWithinAt (hgr c) hα (hμx c)

/-- Componentwise equivalence (Equation (1) $\Leftrightarrow$ Equation (2) $\Leftrightarrow$
Equation (3)) under `UniqueDiffWithinAt ℝ s u`: the HMF of the granular derivative `dx c u`
equals `hmfPreyPredatorField` if and only if `t ↦ (x c t).hmf α (μx c)` has that derivative
within `s` at `u`. -/
theorem hmf_grDeriv_eq_hmfPreyPredatorField_iff
    (a : Fin 5 → FuzzyNumber) {x dx : Fin 3 → ℝ → FuzzyNumber} {s : Set ℝ} {u : ℝ}
    (hud : UniqueDiffWithinAt ℝ s u)
    (hgr : ∀ c, HasGrDerivWithinAt (x c) (dx c u) s u)
    {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (μa : Fin 5 → ℝ)
    {μx : Fin 3 → ℝ} (hμx : ∀ c, μx c ∈ Set.Icc (0 : ℝ) 1) (c : Fin 3) :
    (dx c u).hmf α (μx c) =
        hmfPreyPredatorField a α μa (fun j ↦ (x j u).hmf α (μx j)) c ↔
      HasDerivWithinAt (fun t ↦ (x c t).hmf α (μx c))
        (hmfPreyPredatorField a α μa (fun j ↦ (x j u).hmf α (μx j)) c) s u := by
  refine ⟨hasDerivWithinAt_hmf_of_grPreyPredator a hgr hα μa hμx c, fun hderiv ↦ ?_⟩
  exact hud.eq_deriv _ (hasDerivWithinAt_hmf_of_hasGrDerivWithinAt (hgr c) hα (hμx c)) hderiv

/-- Full initial-value problem equivalence on `[0, 1]` (`abb.tex:358-387`): for granular
differentiable trajectories `x : Fin 3 → ℝ → FuzzyNumber` on `[0, 1]`, the granular HMF system
with initial state `x₀` is equivalent to the parameterized family of real HMF initial-value
problems across `α ∈ [0, 1]`, `μa : Fin 5 → [0, 1]`, and `μx : Fin 3 → [0, 1]`. -/
theorem grPreyPredatorIVP_iff_hmfIVP
    (a : Fin 5 → FuzzyNumber) {x dx : Fin 3 → ℝ → FuzzyNumber} (x₀ : Fin 3 → FuzzyNumber)
    (hgr : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ c, HasGrDerivWithinAt (x c) (dx c u) (Set.Icc 0 1) u) :
    ((∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ μa : Fin 5 → ℝ,
        (∀ k, μa k ∈ Set.Icc (0 : ℝ) 1) → ∀ μx : Fin 3 → ℝ,
        (∀ c, μx c ∈ Set.Icc (0 : ℝ) 1) → ∀ c : Fin 3,
          (dx c u).hmf α (μx c) =
            hmfPreyPredatorField a α μa (fun j ↦ (x j u).hmf α (μx j)) c) ∧
      (∀ c, x c 0 = x₀ c)) ↔
    ((∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ μa : Fin 5 → ℝ,
        (∀ k, μa k ∈ Set.Icc (0 : ℝ) 1) → ∀ μx : Fin 3 → ℝ,
        (∀ c, μx c ∈ Set.Icc (0 : ℝ) 1) → ∀ c : Fin 3,
          HasDerivWithinAt (fun t ↦ (x c t).hmf α (μx c))
            (hmfPreyPredatorField a α μa (fun j ↦ (x j u).hmf α (μx j)) c) (Set.Icc 0 1) u) ∧
      (∀ c, ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ μ ∈ Set.Icc (0 : ℝ) 1,
        (x c 0).hmf α μ = (x₀ c).hmf α μ)) := by
  refine and_congr ?_ (forall_congr' fun c ↦ FuzzyNumber.ext_hmf_iff (x c 0) (x₀ c))
  refine forall₂_congr fun u hu ↦ forall₂_congr fun α hα ↦ forall₂_congr fun μa _ ↦
    forall₂_congr fun μx hμx ↦ forall_congr' fun c ↦ ?_
  exact hmf_grDeriv_eq_hmfPreyPredatorField_iff a
    (uniqueDiffOn_Icc zero_lt_one u hu) (hgr u hu) hα μa hμx c

/-! ### Definition 4.1 and Remark 4.1: Crisp and fuzzy equilibrium points -/

/-- Scalar equilibrium predicate for the three-species prey-predator vector field. -/
def IsPreyPredatorEquilibrium (a₁ a₂ a₃ a₄ a₅ : ℝ) (x : Fin 3 → ℝ) : Prop :=
  preyPredatorField a₁ a₂ a₃ a₄ a₅ x = 0

theorem isPreyPredatorEquilibrium_def (a₁ a₂ a₃ a₄ a₅ : ℝ) (x : Fin 3 → ℝ) :
    IsPreyPredatorEquilibrium a₁ a₂ a₃ a₄ a₅ x ↔ preyPredatorField a₁ a₂ a₃ a₄ a₅ x = 0 := by
  rfl

private lemma forall_fin_three {P : Fin 3 → Prop} : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> assumption⟩

@[simp, grind =]
theorem isPreyPredatorEquilibrium_iff (a₁ a₂ a₃ a₄ a₅ : ℝ) (x : Fin 3 → ℝ) :
    IsPreyPredatorEquilibrium a₁ a₂ a₃ a₄ a₅ x ↔
      a₁ * x 0 * (1 - x 0) - x 0 * x 2 + x 0 * x 1 * x 2 = 0 ∧
      a₂ * x 1 * (1 - x 1) - x 1 * x 2 + x 0 * x 1 * x 2 = 0 ∧
      -a₃ * (x 2) ^ 2 + a₄ * x 0 * x 2 + a₅ * x 1 * x 2 = 0 := by
  rw [isPreyPredatorEquilibrium_def, funext_iff, forall_fin_three]
  simp

/-- Definition 4.1 (`abb.tex:392-399`, decoupled RDM parameters): a fuzzy triple
`xe : Fin 3 → FuzzyNumber` is a fuzzy equilibrium point when the HMF vector field vanishes across
all `α ∈ [0, 1]`, `μa : Fin 5 → [0, 1]`, and `μx : Fin 3 → [0, 1]`. -/
def IsFuzzyEquilibrium (a : Fin 5 → FuzzyNumber) (xe : Fin 3 → FuzzyNumber) : Prop :=
  ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ μa : Fin 5 → ℝ, (∀ k, μa k ∈ Set.Icc (0 : ℝ) 1) →
    ∀ μx : Fin 3 → ℝ, (∀ c, μx c ∈ Set.Icc (0 : ℝ) 1) →
      hmfPreyPredatorField a α μa (fun c ↦ (xe c).hmf α (μx c)) = 0

theorem isFuzzyEquilibrium_def (a : Fin 5 → FuzzyNumber) (xe : Fin 3 → FuzzyNumber) :
    IsFuzzyEquilibrium a xe ↔
      ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ μa : Fin 5 → ℝ, (∀ k, μa k ∈ Set.Icc (0 : ℝ) 1) →
        ∀ μx : Fin 3 → ℝ, (∀ c, μx c ∈ Set.Icc (0 : ℝ) 1) →
          hmfPreyPredatorField a α μa (fun c ↦ (xe c).hmf α (μx c)) = 0 := by rfl

/-- Coupled-RDM fuzzy equilibrium predicate across `(α, μ) ∈ [0, 1]²`. -/
def IsCoupledFuzzyEquilibrium (a : Fin 5 → FuzzyNumber) (xe : Fin 3 → FuzzyNumber) : Prop :=
  ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ μ ∈ Set.Icc (0 : ℝ) 1,
    hmfPreyPredatorField a α (fun _ ↦ μ) (fun c ↦ (xe c).hmf α μ) = 0

theorem isCoupledFuzzyEquilibrium_def
    (a : Fin 5 → FuzzyNumber) (xe : Fin 3 → FuzzyNumber) :
    IsCoupledFuzzyEquilibrium a xe ↔
      ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ μ ∈ Set.Icc (0 : ℝ) 1,
        hmfPreyPredatorField a α (fun _ ↦ μ) (fun c ↦ (xe c).hmf α μ) = 0 := by rfl

/-- Remark 4.1 (decoupled form, `abb.tex:400-402`): `xe` is a fuzzy equilibrium of Equation (1)
iff its HMF evaluation is a scalar equilibrium of Equation (2) at every `(α, μa, μx)`. -/
theorem isFuzzyEquilibrium_iff (a : Fin 5 → FuzzyNumber) (xe : Fin 3 → FuzzyNumber) :
    IsFuzzyEquilibrium a xe ↔
      ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ μa : Fin 5 → ℝ, (∀ k, μa k ∈ Set.Icc (0 : ℝ) 1) →
        ∀ μx : Fin 3 → ℝ, (∀ c, μx c ∈ Set.Icc (0 : ℝ) 1) →
          IsPreyPredatorEquilibrium
            ((a 0).hmf α (μa 0)) ((a 1).hmf α (μa 1)) ((a 2).hmf α (μa 2))
            ((a 3).hmf α (μa 3)) ((a 4).hmf α (μa 4))
            (fun c ↦ (xe c).hmf α (μx c)) := by
  simp only [isFuzzyEquilibrium_def, hmfPreyPredatorField_def, isPreyPredatorEquilibrium_def]

/-- Remark 4.1 (coupled form, `abb.tex:400-402`): `xe` is a coupled fuzzy equilibrium iff its
coupled HMF evaluation is a scalar equilibrium of Equation (2) at every `(α, μ) ∈ [0, 1]²`. -/
theorem isCoupledFuzzyEquilibrium_iff
    (a : Fin 5 → FuzzyNumber) (xe : Fin 3 → FuzzyNumber) :
    IsCoupledFuzzyEquilibrium a xe ↔
      ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ μ ∈ Set.Icc (0 : ℝ) 1,
        IsPreyPredatorEquilibrium
          ((a 0).hmf α μ) ((a 1).hmf α μ) ((a 2).hmf α μ) ((a 3).hmf α μ) ((a 4).hmf α μ)
          (fun c ↦ (xe c).hmf α μ) := by
  simp only [isCoupledFuzzyEquilibrium_def, hmfPreyPredatorField_def,
    isPreyPredatorEquilibrium_def]

/-- Every decoupled fuzzy equilibrium is also a coupled fuzzy equilibrium. -/
theorem IsFuzzyEquilibrium.isCoupledFuzzyEquilibrium
    {a : Fin 5 → FuzzyNumber} {xe : Fin 3 → FuzzyNumber} (h : IsFuzzyEquilibrium a xe) :
    IsCoupledFuzzyEquilibrium a xe :=
  fun α hα μ hμ ↦ h α hα (fun _ ↦ μ) (fun _ ↦ hμ) (fun _ ↦ μ) (fun _ ↦ hμ)

/-! ### Equilibrium points $E_0$–$E_7$, positivity analysis, and swapped-ratio counterexample -/

/-- (i) Extinction state $E_0 = (0, 0, 0)$ is unconditionally an equilibrium. -/
theorem isPreyPredatorEquilibrium_eqE0 (a₁ a₂ a₃ a₄ a₅ : ℝ) :
    IsPreyPredatorEquilibrium a₁ a₂ a₃ a₄ a₅ eqE0 := by
  rw [isPreyPredatorEquilibrium_iff]; simp

/-- (ii) First axial state $E_1 = (1, 0, 0)$ is unconditionally an equilibrium. -/
theorem isPreyPredatorEquilibrium_eqE1 (a₁ a₂ a₃ a₄ a₅ : ℝ) :
    IsPreyPredatorEquilibrium a₁ a₂ a₃ a₄ a₅ eqE1 := by
  rw [isPreyPredatorEquilibrium_iff]; simp

/-- (iii) Second axial state $E_2 = (0, 1, 0)$ is unconditionally an equilibrium. -/
theorem isPreyPredatorEquilibrium_eqE2 (a₁ a₂ a₃ a₄ a₅ : ℝ) :
    IsPreyPredatorEquilibrium a₁ a₂ a₃ a₄ a₅ eqE2 := by
  rw [isPreyPredatorEquilibrium_iff]; simp

/-- (iv) Predator-free state $E_3 = (1, 1, 0)$ is unconditionally an equilibrium. -/
theorem isPreyPredatorEquilibrium_eqE3 (a₁ a₂ a₃ a₄ a₅ : ℝ) :
    IsPreyPredatorEquilibrium a₁ a₂ a₃ a₄ a₅ eqE3 := by
  rw [isPreyPredatorEquilibrium_iff]; simp

/-- Fuzzy lift of $E_0$ (`abb.tex:405`): `ofReal ∘ eqE0` is a fuzzy equilibrium for any fuzzy
parameter tuple `a : Fin 5 → FuzzyNumber`. -/
theorem isFuzzyEquilibrium_ofReal_eqE0 (a : Fin 5 → FuzzyNumber) :
    IsFuzzyEquilibrium a (fun c ↦ FuzzyNumber.ofReal (eqE0 c)) := by
  rw [isFuzzyEquilibrium_iff]
  intro α _ μa _ μx _
  simp [FuzzyNumber.hmf_ofReal]

/-- Fuzzy lift of $E_1$ (`abb.tex:406`): `ofReal ∘ eqE1` is a fuzzy equilibrium for all `a`. -/
theorem isFuzzyEquilibrium_ofReal_eqE1 (a : Fin 5 → FuzzyNumber) :
    IsFuzzyEquilibrium a (fun c ↦ FuzzyNumber.ofReal (eqE1 c)) := by
  rw [isFuzzyEquilibrium_iff]
  intro α _ μa _ μx _
  simp [FuzzyNumber.hmf_ofReal]

/-- Fuzzy lift of $E_2$ (`abb.tex:407`): `ofReal ∘ eqE2` is a fuzzy equilibrium for all `a`. -/
theorem isFuzzyEquilibrium_ofReal_eqE2 (a : Fin 5 → FuzzyNumber) :
    IsFuzzyEquilibrium a (fun c ↦ FuzzyNumber.ofReal (eqE2 c)) := by
  rw [isFuzzyEquilibrium_iff]
  intro α _ μa _ μx _
  simp [FuzzyNumber.hmf_ofReal]

/-- Fuzzy lift of $E_3$ (`abb.tex:408`): `ofReal ∘ eqE3` is a fuzzy equilibrium for all `a`. -/
theorem isFuzzyEquilibrium_ofReal_eqE3 (a : Fin 5 → FuzzyNumber) :
    IsFuzzyEquilibrium a (fun c ↦ FuzzyNumber.ofReal (eqE3 c)) := by
  rw [isFuzzyEquilibrium_iff]
  intro α _ μa _ μx _
  simp [FuzzyNumber.hmf_ofReal]

/-- (v) Boundary equilibrium $E_4$ (`abb.tex:409-412, 439-443`): for `0 < a₂`, `0 < a₃`, `0 < a₅`,
`eqE4 a₂ a₃ a₅` is an equilibrium for any `a₁, a₄ : ℝ`. -/
theorem isPreyPredatorEquilibrium_eqE4 (a₁ : ℝ) {a₂ a₃ : ℝ} (a₄ : ℝ) {a₅ : ℝ}
    (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (ha₅ : 0 < a₅) :
    IsPreyPredatorEquilibrium a₁ a₂ a₃ a₄ a₅ (eqE4 a₂ a₃ a₅) := by
  have hden : a₂ * a₃ + a₅ ≠ 0 := by positivity
  rw [isPreyPredatorEquilibrium_iff]
  simp only [eqE4_zero, eqE4_one, eqE4_two]
  refine ⟨by ring, ?_, ?_⟩ <;> field_simp <;> ring

/-- Strict positivity of the active prey and predator coordinates of $E_4$. -/
theorem eqE4_pos {a₂ a₃ a₅ : ℝ} (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (ha₅ : 0 < a₅) :
    0 < eqE4 a₂ a₃ a₅ 1 ∧ 0 < eqE4 a₂ a₃ a₅ 2 := by
  simp only [eqE4_one, eqE4_two]
  exact ⟨by positivity, by positivity⟩

/-- (vi) Boundary equilibrium $E_5$ (`abb.tex:413-417, 444-448`): for `0 < a₁`, `0 < a₃`, `0 < a₄`,
`eqE5 a₁ a₃ a₄` is an equilibrium for any `a₂, a₅ : ℝ`. -/
theorem isPreyPredatorEquilibrium_eqE5 {a₁ : ℝ} (a₂ : ℝ) {a₃ a₄ : ℝ} (a₅ : ℝ)
    (ha₁ : 0 < a₁) (ha₃ : 0 < a₃) (ha₄ : 0 < a₄) :
    IsPreyPredatorEquilibrium a₁ a₂ a₃ a₄ a₅ (eqE5 a₁ a₃ a₄) := by
  have hden : a₁ * a₃ + a₄ ≠ 0 := by positivity
  rw [isPreyPredatorEquilibrium_iff]
  simp only [eqE5_zero, eqE5_one, eqE5_two]
  refine ⟨?_, by ring, ?_⟩ <;> field_simp <;> ring

/-- Strict positivity of the active prey and predator coordinates of $E_5$. -/
theorem eqE5_pos {a₁ a₃ a₄ : ℝ} (ha₁ : 0 < a₁) (ha₃ : 0 < a₃) (ha₄ : 0 < a₄) :
    0 < eqE5 a₁ a₃ a₄ 0 ∧ 0 < eqE5 a₁ a₃ a₄ 2 := by
  simp only [eqE5_zero, eqE5_two]
  exact ⟨by positivity, by positivity⟩

/-- (vii) Carrying-capacity coexistence equilibrium $E_6$ (`abb.tex:418-419, 449-450`): for
`0 < a₃`, `eqE6 a₃ a₄ a₅` is an equilibrium for all `a₁, a₂, a₄, a₅ : ℝ`. -/
theorem isPreyPredatorEquilibrium_eqE6 (a₁ a₂ : ℝ) {a₃ : ℝ} (a₄ a₅ : ℝ) (ha₃ : 0 < a₃) :
    IsPreyPredatorEquilibrium a₁ a₂ a₃ a₄ a₅ (eqE6 a₃ a₄ a₅) := by
  have hne : a₃ ≠ 0 := ha₃.ne'
  rw [isPreyPredatorEquilibrium_iff]
  simp only [eqE6_zero, eqE6_one, eqE6_two]
  refine ⟨by ring, by ring, ?_⟩
  field_simp
  ring

/-- Strict positivity of all three coordinates of $E_6$ for positive `a₃, a₄, a₅`. -/
theorem eqE6_pos {a₃ a₄ a₅ : ℝ} (ha₃ : 0 < a₃) (ha₄ : 0 < a₄) (ha₅ : 0 < a₅) :
    ∀ c, 0 < eqE6 a₃ a₄ a₅ c := by
  rw [forall_fin_three, eqE6_zero, eqE6_one, eqE6_two]
  exact ⟨zero_lt_one, zero_lt_one, by positivity⟩

private lemma sqrt_mul_eq_mul_sqrt_div {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    Real.sqrt (a₁ * a₂) = a₁ * Real.sqrt (a₂ / a₁) := by
  have hprod : a₁ * a₂ = a₁ ^ 2 * (a₂ / a₁) := by field_simp
  rw [hprod, Real.sqrt_mul (sq_nonneg a₁), Real.sqrt_sq ha₁.le]

/-- Structural linear relations satisfied by the coordinates of `eqE7` (`abb.tex:770-779`):
`(a₅ + a₄ * s) * (1 - q) = a₄ + a₅ - a₃ * r`, `1 - p = s * (1 - q)`, and
`a₄ * p + a₅ * q = a₃ * r`, where `s = √(a₂ / a₁)` and `r = √(a₁ * a₂)`. -/
theorem eqE7_structural_relations {a₁ a₂ : ℝ} (a₃ : ℝ) {a₄ a₅ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₄ : 0 < a₄) (ha₅ : 0 < a₅) :
    let s := Real.sqrt (a₂ / a₁)
    let p := eqE7 a₁ a₂ a₃ a₄ a₅ 0
    let q := eqE7 a₁ a₂ a₃ a₄ a₅ 1
    let r := eqE7 a₁ a₂ a₃ a₄ a₅ 2
    (a₅ + a₄ * s) * (1 - q) = a₄ + a₅ - a₃ * r ∧
      1 - p = s * (1 - q) ∧
      a₄ * p + a₅ * q = a₃ * r := by
  intro s p q r
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (div_pos ha₂ ha₁)
  have hden : a₅ + a₄ * s ≠ 0 := by positivity
  have hs_sq : s ^ 2 = a₂ / a₁ := Real.sq_sqrt (div_pos ha₂ ha₁).le
  have ha₂_eq : a₂ = a₁ * s ^ 2 := by rw [hs_sq]; field_simp
  have hr_eq : r = a₁ * s := by
    dsimp only [r]
    rw [eqE7_two]
    exact sqrt_mul_eq_mul_sqrt_div ha₁ ha₂
  have hp_def : p = (a₂ * a₃ + a₅ * (1 - s)) / (a₅ + a₄ * s) := eqE7_zero a₁ a₂ a₃ a₄ a₅
  have hq_def : q = (a₃ * r - a₄ * (1 - s)) / (a₅ + a₄ * s) := by
    dsimp only [q, r]
    rw [eqE7_one, eqE7_two]
  refine ⟨?_, ?_, ?_⟩
  · rw [hq_def]; field_simp; ring
  · rw [hp_def, hq_def, hr_eq, ha₂_eq]; field_simp; ring
  · rw [hp_def, hq_def, hr_eq, ha₂_eq]; field_simp; ring

/-- Unscaled equilibrium equations (`abb.tex:770-779`) at `eqE7`. -/
theorem eqE7_factor_equations {a₁ a₂ : ℝ} (a₃ : ℝ) {a₄ a₅ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₄ : 0 < a₄) (ha₅ : 0 < a₅) :
    let p := eqE7 a₁ a₂ a₃ a₄ a₅ 0
    let q := eqE7 a₁ a₂ a₃ a₄ a₅ 1
    let r := eqE7 a₁ a₂ a₃ a₄ a₅ 2
    a₁ * (1 - p) - r * (1 - q) = 0 ∧
      a₂ * (1 - q) - r * (1 - p) = 0 ∧
      -a₃ * r + a₄ * p + a₅ * q = 0 := by
  intro p q r
  obtain ⟨_, h1p, hsum⟩ := eqE7_structural_relations a₃ ha₁ ha₂ ha₄ ha₅
  set s := Real.sqrt (a₂ / a₁)
  have hs_sq : s ^ 2 = a₂ / a₁ := Real.sq_sqrt (div_pos ha₂ ha₁).le
  have ha₂_eq : a₂ = a₁ * s ^ 2 := by rw [hs_sq]; field_simp
  have hr_eq : r = a₁ * s := by
    dsimp only [r]
    rw [eqE7_two]
    exact sqrt_mul_eq_mul_sqrt_div ha₁ ha₂
  refine ⟨?_, ?_, by linarith⟩
  · calc a₁ * (1 - p) - r * (1 - q)
        = a₁ * (s * (1 - q)) - (a₁ * s) * (1 - q) := by rw [h1p, hr_eq]
      _ = 0 := by ring
  · calc a₂ * (1 - q) - r * (1 - p)
        = (a₁ * s ^ 2) * (1 - q) - (a₁ * s) * (s * (1 - q)) := by
          rw [h1p, hr_eq]; nth_rw 1 [ha₂_eq]
      _ = 0 := by ring

/-- (viii) Interior equilibrium $E_7$ (`abb.tex:420-425, 451-457`): for `0 < a₁`, `0 < a₂`,
`0 < a₄`, `0 < a₅`, and arbitrary `a₃ : ℝ`, `eqE7 a₁ a₂ a₃ a₄ a₅` satisfies the full equilibrium
equations `IsPreyPredatorEquilibrium a₁ a₂ a₃ a₄ a₅ (eqE7 a₁ a₂ a₃ a₄ a₅)`. -/
theorem isPreyPredatorEquilibrium_eqE7 {a₁ a₂ : ℝ} (a₃ : ℝ) {a₄ a₅ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₄ : 0 < a₄) (ha₅ : 0 < a₅) :
    IsPreyPredatorEquilibrium a₁ a₂ a₃ a₄ a₅ (eqE7 a₁ a₂ a₃ a₄ a₅) := by
  obtain ⟨hf0, hf1, hf2⟩ := eqE7_factor_equations a₃ ha₁ ha₂ ha₄ ha₅
  rw [isPreyPredatorEquilibrium_iff]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination eqE7 a₁ a₂ a₃ a₄ a₅ 0 * hf0
  · linear_combination eqE7 a₁ a₂ a₃ a₄ a₅ 1 * hf1
  · linear_combination eqE7 a₁ a₂ a₃ a₄ a₅ 2 * hf2

/-- Exact coordinate positivity characterization for $E_7$ (correcting the inverted square-root
ratios in `abb.tex:430-431`): for positive parameters, `eqE7 a₁ a₂ a₃ a₄ a₅` lies in `(0, ∞)³`
if and only if `a₄ * √(a₁ / a₂) < a₁ * a₃ + a₄` and `a₅ * √(a₂ / a₁) < a₂ * a₃ + a₅`. -/
theorem eqE7_pos_iff {a₁ a₂ a₃ a₄ a₅ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (_ha₃ : 0 < a₃) (ha₄ : 0 < a₄) (ha₅ : 0 < a₅) :
    (∀ c, 0 < eqE7 a₁ a₂ a₃ a₄ a₅ c) ↔
      a₄ * Real.sqrt (a₁ / a₂) < a₁ * a₃ + a₄ ∧
        a₅ * Real.sqrt (a₂ / a₁) < a₂ * a₃ + a₅ := by
  set s := Real.sqrt (a₂ / a₁)
  set t := Real.sqrt (a₁ / a₂)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (div_pos ha₂ ha₁)
  have ht_pos : 0 < t := Real.sqrt_pos.mpr (div_pos ha₁ ha₂)
  have hden_pos : 0 < a₅ + a₄ * s := by positivity
  have hr_pos : 0 < Real.sqrt (a₁ * a₂) := Real.sqrt_pos.mpr (mul_pos ha₁ ha₂)
  have hts : t * s = 1 := by
    dsimp only [s, t]
    rw [← Real.sqrt_mul (div_pos ha₁ ha₂).le,
      show a₁ / a₂ * (a₂ / a₁) = 1 by field_simp, Real.sqrt_one]
  have htr : t * Real.sqrt (a₁ * a₂) = a₁ := by
    rw [sqrt_mul_eq_mul_sqrt_div ha₁ ha₂]
    calc t * (a₁ * s) = a₁ * (t * s) := by ring
      _ = a₁ := by rw [hts, mul_one]
  rw [forall_fin_three, eqE7_zero, eqE7_one, eqE7_two]
  have hp_iff : 0 < (a₂ * a₃ + a₅ * (1 - s)) / (a₅ + a₄ * s) ↔ a₅ * s < a₂ * a₃ + a₅ := by
    rw [div_pos_iff_of_pos_right hden_pos]
    constructor <;> intro h <;> linarith
  have hq_iff :
      0 < (a₃ * Real.sqrt (a₁ * a₂) - a₄ * (1 - s)) / (a₅ + a₄ * s) ↔
        a₄ * t < a₁ * a₃ + a₄ := by
    rw [div_pos_iff_of_pos_right hden_pos]
    constructor
    · intro h
      have hm := mul_lt_mul_of_pos_left (show a₄ * (1 - s) < a₃ * Real.sqrt (a₁ * a₂) by linarith)
        ht_pos
      have hlhs : t * (a₄ * (1 - s)) = a₄ * t - a₄ := by
        calc t * (a₄ * (1 - s)) = a₄ * t - a₄ * (t * s) := by ring
          _ = a₄ * t - a₄ := by rw [hts, mul_one]
      have hrhs : t * (a₃ * Real.sqrt (a₁ * a₂)) = a₁ * a₃ := by
        calc t * (a₃ * Real.sqrt (a₁ * a₂)) = a₃ * (t * Real.sqrt (a₁ * a₂)) := by ring
          _ = a₁ * a₃ := by rw [htr, mul_comm]
      linarith
    · intro h
      have hm := mul_lt_mul_of_pos_left h hs_pos
      have hlhs : s * (a₄ * t) = a₄ := by
        calc s * (a₄ * t) = a₄ * (t * s) := by ring
          _ = a₄ := by rw [hts, mul_one]
      have hrhs : s * (a₁ * a₃ + a₄) = a₃ * Real.sqrt (a₁ * a₂) + a₄ * s := by
        rw [sqrt_mul_eq_mul_sqrt_div ha₁ ha₂]; ring
      linarith
  rw [hp_iff, hq_iff]
  exact ⟨fun h ↦ ⟨h.2.1, h.1⟩, fun h ↦ ⟨h.2, h.1, hr_pos⟩⟩

/-- Sub-carrying-capacity characterization (`abb.tex:429`): both prey coordinates of `eqE7` lie
strictly below `1` if and only if `a₃ * √(a₁ * a₂) < a₄ + a₅`. -/
theorem eqE7_lt_one_iff {a₁ a₂ a₃ a₄ a₅ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₄ : 0 < a₄) (ha₅ : 0 < a₅) :
    (eqE7 a₁ a₂ a₃ a₄ a₅ 0 < 1 ∧ eqE7 a₁ a₂ a₃ a₄ a₅ 1 < 1) ↔
      a₃ * Real.sqrt (a₁ * a₂) < a₄ + a₅ := by
  obtain ⟨hrel, h1p, _⟩ := eqE7_structural_relations a₃ ha₁ ha₂ ha₄ ha₅
  set s := Real.sqrt (a₂ / a₁)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (div_pos ha₂ ha₁)
  have hden_pos : 0 < a₅ + a₄ * s := by positivity
  constructor
  · rintro ⟨_, hq1⟩
    have hpos : 0 < (a₅ + a₄ * s) * (1 - eqE7 a₁ a₂ a₃ a₄ a₅ 1) :=
      mul_pos hden_pos (sub_pos.mpr hq1)
    rw [hrel] at hpos
    simpa [eqE7_two] using hpos
  · intro hlt
    have hdiff : 0 < a₄ + a₅ - a₃ * eqE7 a₁ a₂ a₃ a₄ a₅ 2 := by simpa [eqE7_two] using hlt
    rw [← hrel] at hdiff
    have hq : 0 < 1 - eqE7 a₁ a₂ a₃ a₄ a₅ 1 :=
      (mul_pos_iff_of_pos_left hden_pos).mp hdiff
    have hp : 0 < 1 - eqE7 a₁ a₂ a₃ a₄ a₅ 0 := by rw [h1p]; exact mul_pos hs_pos hq
    exact ⟨sub_pos.mp hp, sub_pos.mp hq⟩

/-- Transcritical coincidence of $E_7$ and $E_6$: when `a₃ * √(a₁ * a₂) = a₄ + a₅`,
`eqE7 a₁ a₂ a₃ a₄ a₅ = eqE6 a₃ a₄ a₅`. -/
theorem eqE7_eq_eqE6_of_eq {a₁ a₂ a₃ a₄ a₅ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (ha₄ : 0 < a₄) (ha₅ : 0 < a₅)
    (heq : a₃ * Real.sqrt (a₁ * a₂) = a₄ + a₅) :
    eqE7 a₁ a₂ a₃ a₄ a₅ = eqE6 a₃ a₄ a₅ := by
  obtain ⟨hrel, h1p, _⟩ := eqE7_structural_relations a₃ ha₁ ha₂ ha₄ ha₅
  set s := Real.sqrt (a₂ / a₁)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (div_pos ha₂ ha₁)
  have hden_ne : a₅ + a₄ * s ≠ 0 := by positivity
  have hq0 : 1 - eqE7 a₁ a₂ a₃ a₄ a₅ 1 = 0 := by
    have hrhs : (a₅ + a₄ * s) * (1 - eqE7 a₁ a₂ a₃ a₄ a₅ 1) = 0 := by
      rw [hrel, eqE7_two, heq, sub_self]
    exact (mul_eq_zero.mp hrhs).resolve_left hden_ne
  have hp0 : 1 - eqE7 a₁ a₂ a₃ a₄ a₅ 0 = 0 := by rw [h1p, hq0, mul_zero]
  ext c
  fin_cases c
  · simp only [Fin.zero_eta, eqE6_zero]; linarith
  · simp only [Fin.mk_one, eqE6_one]; linarith
  · simp only [Fin.reduceFinMk, eqE7_two, eqE6_two]
    exact eq_div_of_mul_eq ha₃.ne' (by linarith)

/-- Counterexample to the printed $E_7$ existence conditions in `abb.tex:429-432`: the strictly
positive crisp parameters `(a₁, a₂, a₃, a₄, a₅) = (1, 16, 1, 1 / 4, 10)` satisfy all three
printed inequalities, yet the first prey density `eqE7 1 16 1 (1 / 4) 10 0 = -14 / 11` is
strictly negative. -/
theorem erratum_eqE7_positivity_swapped_ratios :
    let a₁ : ℝ := 1
    let a₂ : ℝ := 16
    let a₃ : ℝ := 1
    let a₄ : ℝ := 1 / 4
    let a₅ : ℝ := 10
    0 < a₁ ∧ 0 < a₂ ∧ 0 < a₃ ∧ 0 < a₄ ∧ 0 < a₅ ∧
      a₃ * Real.sqrt (a₁ * a₂) ≤ a₄ + a₅ ∧
      a₄ * Real.sqrt (a₂ / a₁) < a₁ * a₃ + a₄ ∧
      a₅ * Real.sqrt (a₁ / a₂) < a₂ * a₃ + a₅ ∧
      eqE7 a₁ a₂ a₃ a₄ a₅ 0 = -14 / 11 ∧
      eqE7 a₁ a₂ a₃ a₄ a₅ 0 < 0 := by
  have h16 : Real.sqrt 16 = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h1_16 : Real.sqrt (1 / 16) = 1 / 4 := by
    rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  dsimp only
  rw [eqE7_zero]
  norm_num [h16, h1_16]

/-- HMF equilibrium families $E_4, E_5, E_6, E_7$ (`abb.tex:439-458`): for any positive fuzzy
parameter tuple `a : Fin 5 → FuzzyNumber` (`∀ k, (a k).IsPositive`), any `α : ℝ`, and any RDM
vector `μa : Fin 5 → ℝ` in `[0, 1]`, each HMF family `eqE4`, `eqE5`, `eqE6`, `eqE7` vanishes
under `hmfPreyPredatorField a α μa`. -/
theorem hmfPreyPredatorField_equilibria_of_isPositive
    {a : Fin 5 → FuzzyNumber} (ha : ∀ k, (a k).IsPositive) (α : ℝ)
    {μa : Fin 5 → ℝ} (hμa : ∀ k, μa k ∈ Set.Icc (0 : ℝ) 1) :
    let a₁ := (a 0).hmf α (μa 0)
    let a₂ := (a 1).hmf α (μa 1)
    let a₃ := (a 2).hmf α (μa 2)
    let a₄ := (a 3).hmf α (μa 3)
    let a₅ := (a 4).hmf α (μa 4)
    hmfPreyPredatorField a α μa (eqE4 a₂ a₃ a₅) = 0 ∧
      hmfPreyPredatorField a α μa (eqE5 a₁ a₃ a₄) = 0 ∧
      hmfPreyPredatorField a α μa (eqE6 a₃ a₄ a₅) = 0 ∧
      hmfPreyPredatorField a α μa (eqE7 a₁ a₂ a₃ a₄ a₅) = 0 := by
  have hp : ∀ k, 0 < (a k).hmf α (μa k) := fun k ↦ (ha k).hmf_pos α (hμa k)
  rw [hmfPreyPredatorField_def]
  exact ⟨isPreyPredatorEquilibrium_eqE4 _ _ (hp 1) (hp 2) (hp 4),
    isPreyPredatorEquilibrium_eqE5 _ _ (hp 0) (hp 2) (hp 3),
    isPreyPredatorEquilibrium_eqE6 _ _ _ _ (hp 2),
    isPreyPredatorEquilibrium_eqE7 _ (hp 0) (hp 1) (hp 3) (hp 4)⟩

/-! ### Definitions 4.2–4.4 and Theorem 4.1: Fuzzy stability and HMF equivalence -/

/-- Entrywise HMF evaluation of an $m \times m$ fuzzy matrix at `(α, μ)`. -/
def hmfMatrix {m : ℕ} (M : Matrix (Fin m) (Fin m) FuzzyNumber) (α μ : ℝ) :
    Matrix (Fin m) (Fin m) ℝ :=
  M.map fun e ↦ e.hmf α μ

theorem hmfMatrix_def {m : ℕ} (M : Matrix (Fin m) (Fin m) FuzzyNumber) (α μ : ℝ) :
    hmfMatrix M α μ = M.map fun e ↦ e.hmf α μ := by rfl

@[simp, grind =]
theorem hmfMatrix_apply {m : ℕ} (M : Matrix (Fin m) (Fin m) FuzzyNumber) (α μ : ℝ)
    (i j : Fin m) :
    hmfMatrix M α μ i j = (M i j).hmf α μ := by rfl

/-- Strict granular negativity (`((-1 : ℝ) • σ).IsPositive`) of a fuzzy number `σ` is equivalent
to strict negativity `σ.hmf α μ < 0` across all `(α, μ) ∈ [0, 1]²` (Definition 4.2,
`abb.tex:460-462, 478`). -/
theorem isPositive_neg_one_smul_iff_hmf_neg (σ : FuzzyNumber) :
    ((-1 : ℝ) • σ).IsPositive ↔
      ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ μ ∈ Set.Icc (0 : ℝ) 1, σ.hmf α μ < 0 := by
  constructor
  · intro hpos α hα μ hμ
    have h1μ : 1 - μ ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hμ.2, sub_le_self 1 hμ.1⟩
    have hp := hpos.hmf_pos α h1μ
    rw [FuzzyNumber.hmf_smul_of_neg neg_one_lt_zero, sub_sub_cancel] at hp
    linarith
  · intro hneg
    have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have hu := hneg 0 h0 1 h1
    rw [FuzzyNumber.hmf_one_right] at hu
    rw [FuzzyNumber.isPositive_iff, FuzzyNumber.smul_lower_of_neg neg_one_lt_zero]
    linarith

/-- Definition 4.2 (stability half, `abb.tex:460-462`): a linear fuzzy system matrix `M` is
fuzzy Hurwitz stable when every HMF specialization `(α, μ) ∈ [0, 1]²` is Hurwitz stable. -/
def IsFuzzyMatrixStable {m : ℕ} (M : Matrix (Fin m) (Fin m) FuzzyNumber) : Prop :=
  ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ μ ∈ Set.Icc (0 : ℝ) 1, (hmfMatrix M α μ).IsHurwitzStable

theorem isFuzzyMatrixStable_def {m : ℕ} (M : Matrix (Fin m) (Fin m) FuzzyNumber) :
    IsFuzzyMatrixStable M ↔
      ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ μ ∈ Set.Icc (0 : ℝ) 1, (hmfMatrix M α μ).IsHurwitzStable :=
  Iff.rfl

theorem isFuzzyMatrixStable_iff_re_neg {m : ℕ} (M : Matrix (Fin m) (Fin m) FuzzyNumber) :
    IsFuzzyMatrixStable M ↔
      ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ μ ∈ Set.Icc (0 : ℝ) 1,
        ∀ z : ℂ, Polynomial.aeval z (hmfMatrix M α μ).charpoly = 0 → z.re < 0 := by
  simp [IsFuzzyMatrixStable, Matrix.isHurwitzStable_iff]

/-- Concrete non-crisp $3 \times 3$ diagonal fuzzy matrix with entries
`-(1, 2, 3) = (-3, -2, -1)`. -/
noncomputable def noncrispStableFuzzyMatrix : Matrix (Fin 3) (Fin 3) FuzzyNumber :=
  Matrix.diagonal fun _ ↦ (-1 : ℝ) • FuzzyNumber.triangular 1 2 3 (by norm_num) (by norm_num)

/-- Non-vacuity witness for `IsFuzzyMatrixStable`: `noncrispStableFuzzyMatrix` has strictly
non-crisp diagonal entries (`-3 < -1`) and satisfies `IsFuzzyMatrixStable`. -/
theorem noncrispStableFuzzyMatrix_isFuzzyMatrixStable :
    (noncrispStableFuzzyMatrix 0 0).lower 0 < (noncrispStableFuzzyMatrix 0 0).upper 0 ∧
      IsFuzzyMatrixStable noncrispStableFuzzyMatrix := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  set σ : FuzzyNumber := (-1 : ℝ) • FuzzyNumber.triangular 1 2 3 (by norm_num) (by norm_num)
  have hwidth : σ.lower 0 < σ.upper 0 := by
    dsimp only [σ]
    rw [FuzzyNumber.smul_lower_of_neg neg_one_lt_zero,
      FuzzyNumber.smul_upper_of_neg neg_one_lt_zero,
      FuzzyNumber.triangular_upper_of_mem_Icc _ _ h0,
      FuzzyNumber.triangular_lower_of_mem_Icc _ _ h0]
    norm_num
  refine ⟨by simp only [noncrispStableFuzzyMatrix, Matrix.diagonal_apply_eq]; exact hwidth,
    fun α hα μ hμ ↦ ?_⟩
  have hdiag : hmfMatrix noncrispStableFuzzyMatrix α μ = Matrix.diagonal fun _ ↦ σ.hmf α μ := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [noncrispStableFuzzyMatrix, σ]
    · simp [noncrispStableFuzzyMatrix, hij]
  rw [hdiag, Matrix.isHurwitzStable_diagonal_iff]
  intro _
  have hpos : ((-1 : ℝ) • σ).IsPositive := by
    dsimp only [σ]
    rw [smul_smul, show (-1 : ℝ) * (-1 : ℝ) = 1 by norm_num, one_smul]
    exact (FuzzyNumber.isPositive_triangular_iff _ _).mpr zero_lt_one
  exact (isPositive_neg_one_smul_iff_hmf_neg σ).mp hpos α hα μ hμ

/-- Equivalence between the linear granular differential system
`D^{gr} p(u) = M p(u)` (`abb.tex:460-478`) and its parameterized HMF linear ODE family on
`[a₁, a₂]` (`a₁ < a₂`). -/
theorem grLinearSystem_iff_hmfLinearSystem {m : ℕ} (M : Matrix (Fin m) (Fin m) FuzzyNumber)
    {p dp : Fin m → ℝ → FuzzyNumber} {a₁ a₂ : ℝ} (hab : a₁ < a₂)
    (hgr : ∀ u ∈ Set.Icc a₁ a₂, ∀ i : Fin m, HasGrDerivWithinAt (p i) (dp i u) (Set.Icc a₁ a₂) u) :
    (∀ u ∈ Set.Icc a₁ a₂, ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ μ ∈ Set.Icc (0 : ℝ) 1, ∀ i : Fin m,
      (dp i u).hmf α μ = (hmfMatrix M α μ).mulVec (fun j ↦ (p j u).hmf α μ) i) ↔
    (∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ μ ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc a₁ a₂, ∀ i : Fin m,
      HasDerivWithinAt (fun t ↦ (p i t).hmf α μ)
        ((hmfMatrix M α μ).mulVec (fun j ↦ (p j u).hmf α μ) i) (Set.Icc a₁ a₂) u) := by
  constructor
  · intro heq α hα μ hμ u hu i
    rw [← heq u hu α hα μ hμ i]
    exact hasDerivWithinAt_hmf_of_hasGrDerivWithinAt (hgr u hu i) hα hμ
  · intro hode u hu α hα μ hμ i
    have huniq := uniqueDiffOn_Icc hab u hu
    have hd₁ := (hasDerivWithinAt_hmf_of_hasGrDerivWithinAt (hgr u hu i) hα hμ).derivWithin huniq
    have hd₂ := (hode α hα μ hμ u hu i).derivWithin huniq
    linarith

/-- Crisp dynamical local asymptotic (Lyapunov + attractive) ODE stability of an equilibrium `x₀`
for `f : (Fin 3 → ℝ) → (Fin 3 → ℝ)` on `[0, ∞)` (Theorem 4.1, `abb.tex:475-479`). -/
def IsDynamicallyLocallyAsymptoticallyStable (f : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (x₀ : Fin 3 → ℝ) : Prop :=
  f x₀ = 0 ∧
    (∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ),
      ∀ x : ℝ → Fin 3 → ℝ, ContinuousOn x (Set.Ici 0) →
        (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (f (x t)) (Set.Ici 0) t) →
        ‖x 0 - x₀‖ < δ → ∀ t ≥ (0 : ℝ), ‖x t - x₀‖ < ε) ∧
    (∃ δ₀ > (0 : ℝ),
      ∀ x : ℝ → Fin 3 → ℝ, ContinuousOn x (Set.Ici 0) →
        (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (f (x t)) (Set.Ici 0) t) →
        ‖x 0 - x₀‖ < δ₀ → Filter.Tendsto x Filter.atTop (nhds x₀))

theorem isDynamicallyLocallyAsymptoticallyStable_def (f : (Fin 3 → ℝ) → (Fin 3 → ℝ))
    (x₀ : Fin 3 → ℝ) :
    IsDynamicallyLocallyAsymptoticallyStable f x₀ ↔
      f x₀ = 0 ∧
        (∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ),
          ∀ x : ℝ → Fin 3 → ℝ, ContinuousOn x (Set.Ici 0) →
            (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (f (x t)) (Set.Ici 0) t) →
            ‖x 0 - x₀‖ < δ → ∀ t ≥ (0 : ℝ), ‖x t - x₀‖ < ε) ∧
        (∃ δ₀ > (0 : ℝ),
          ∀ x : ℝ → Fin 3 → ℝ, ContinuousOn x (Set.Ici 0) →
            (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (f (x t)) (Set.Ici 0) t) →
            ‖x 0 - x₀‖ < δ₀ → Filter.Tendsto x Filter.atTop (nhds x₀)) :=
  Iff.rfl

/-- Pointwise crisp local Hurwitz stability predicate at state `x` for scalar parameters
`(a₁, a₂, a₃, a₄, a₅)`: `x` is an equilibrium and `preyPredatorJacobian` at `x` is Hurwitz
stable. -/
def IsPointwiseHurwitzStableAt (a₁ a₂ a₃ a₄ a₅ : ℝ) (x : Fin 3 → ℝ) : Prop :=
  IsPreyPredatorEquilibrium a₁ a₂ a₃ a₄ a₅ x ∧
    (preyPredatorJacobian a₁ a₂ a₃ a₄ a₅ x).IsHurwitzStable

theorem isPointwiseHurwitzStableAt_def (a₁ a₂ a₃ a₄ a₅ : ℝ) (x : Fin 3 → ℝ) :
    IsPointwiseHurwitzStableAt a₁ a₂ a₃ a₄ a₅ x ↔
      IsPreyPredatorEquilibrium a₁ a₂ a₃ a₄ a₅ x ∧
        (preyPredatorJacobian a₁ a₂ a₃ a₄ a₅ x).IsHurwitzStable := by rfl

/-- Definition 4.3 (`abb.tex:463-465`): an HMF family of states
`xe : ℝ → ℝ → Fin 3 → ℝ` is locally asymptotically fuzzy stable for fuzzy parameters `a` when
at every `(α, μ) ∈ [0, 1]²`, `xe α μ` is an HMF equilibrium whose variational matrix
`hmfPreyPredatorJacobian` is Hurwitz stable. -/
def IsLocallyAsymptoticallyFuzzyStable (a : Fin 5 → FuzzyNumber)
    (xe : ℝ → ℝ → Fin 3 → ℝ) : Prop :=
  ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ μ ∈ Set.Icc (0 : ℝ) 1,
    hmfPreyPredatorField a α (fun _ ↦ μ) (xe α μ) = 0 ∧
      (hmfPreyPredatorJacobian a α (fun _ ↦ μ) (xe α μ)).IsHurwitzStable

theorem isLocallyAsymptoticallyFuzzyStable_def (a : Fin 5 → FuzzyNumber)
    (xe : ℝ → ℝ → Fin 3 → ℝ) :
    IsLocallyAsymptoticallyFuzzyStable a xe ↔
      ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ μ ∈ Set.Icc (0 : ℝ) 1,
        hmfPreyPredatorField a α (fun _ ↦ μ) (xe α μ) = 0 ∧
          (hmfPreyPredatorJacobian a α (fun _ ↦ μ) (xe α μ)).IsHurwitzStable := by rfl

/-- Coordinatewise bridge between `IsLocallyAsymptoticallyFuzzyStable` and
`IsPointwiseHurwitzStableAt` across `(α, μ) ∈ [0, 1]²`. -/
theorem isLocallyAsymptoticallyFuzzyStable_iff
    (a : Fin 5 → FuzzyNumber) (xe : ℝ → ℝ → Fin 3 → ℝ) :
    IsLocallyAsymptoticallyFuzzyStable a xe ↔
      ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ μ ∈ Set.Icc (0 : ℝ) 1,
        IsPointwiseHurwitzStableAt
          ((a 0).hmf α μ) ((a 1).hmf α μ) ((a 2).hmf α μ) ((a 3).hmf α μ) ((a 4).hmf α μ)
          (xe α μ) := by
  simp only [isLocallyAsymptoticallyFuzzyStable_def, isPointwiseHurwitzStableAt_def,
    isPreyPredatorEquilibrium_def, hmfPreyPredatorField_def, hmfPreyPredatorJacobian_def]

/-- Characteristic-root characterization of `IsLocallyAsymptoticallyFuzzyStable` across
`(α, μ) ∈ [0, 1]²`. -/
theorem isLocallyAsymptoticallyFuzzyStable_iff_charpoly_re_neg
    (a : Fin 5 → FuzzyNumber) (xe : ℝ → ℝ → Fin 3 → ℝ) :
    IsLocallyAsymptoticallyFuzzyStable a xe ↔
      ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ μ ∈ Set.Icc (0 : ℝ) 1,
        hmfPreyPredatorField a α (fun _ ↦ μ) (xe α μ) = 0 ∧
          ∀ z : ℂ, Polynomial.aeval z
            (hmfPreyPredatorJacobian a α (fun _ ↦ μ) (xe α μ)).charpoly = 0 → z.re < 0 := by
  simp [IsLocallyAsymptoticallyFuzzyStable, Matrix.isHurwitzStable_iff]

/-- Fuzzy variational instability (Definition 4.2, `abb.tex:460-462, 507-514`): there exists
some `(α, μ) ∈ [0, 1]²` at which `hmfPreyPredatorJacobian` has a characteristic root `z : ℂ` with
`0 < z.re`. -/
def IsFuzzyUnstable (a : Fin 5 → FuzzyNumber) (xe : ℝ → ℝ → Fin 3 → ℝ) : Prop :=
  ∃ α ∈ Set.Icc (0 : ℝ) 1, ∃ μ ∈ Set.Icc (0 : ℝ) 1, ∃ z : ℂ,
    Polynomial.aeval z (hmfPreyPredatorJacobian a α (fun _ ↦ μ) (xe α μ)).charpoly = 0 ∧
      0 < z.re

theorem isFuzzyUnstable_def (a : Fin 5 → FuzzyNumber) (xe : ℝ → ℝ → Fin 3 → ℝ) :
    IsFuzzyUnstable a xe ↔
      ∃ α ∈ Set.Icc (0 : ℝ) 1, ∃ μ ∈ Set.Icc (0 : ℝ) 1, ∃ z : ℂ,
        Polynomial.aeval z (hmfPreyPredatorJacobian a α (fun _ ↦ μ) (xe α μ)).charpoly = 0 ∧
          0 < z.re := by rfl

/-- Mutual exclusion of fuzzy variational instability and local asymptotic fuzzy stability. -/
theorem not_isLocallyAsymptoticallyFuzzyStable_of_isFuzzyUnstable
    {a : Fin 5 → FuzzyNumber} {xe : ℝ → ℝ → Fin 3 → ℝ} (hu : IsFuzzyUnstable a xe) :
    ¬ IsLocallyAsymptoticallyFuzzyStable a xe := by
  rintro hstab
  obtain ⟨α, hα, μ, hμ, z, hz_root, hz_pos⟩ := hu
  have hz_neg := Matrix.isHurwitzStable_iff.mp (hstab α hα μ hμ).2 z hz_root
  linarith

/-- Crisp radially unbounded Lyapunov function predicate on domain `D` around equilibrium `x₀`
for vector field `f : (Fin 3 → ℝ) → (Fin 3 → ℝ)` (`abb.tex:466-481`):
(i) `V x₀ = 0`, (ii) `V x > 0` on `D \ {x₀}`, (iii) `V` is radially unbounded on `D`, and
(iv) `V` is Fréchet differentiable on `D` with strictly negative directional derivative along `f`
on `D \ {x₀}`. -/
def IsLyapunovFunctionOn (f : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (D : Set (Fin 3 → ℝ))
    (x₀ : Fin 3 → ℝ) (V : (Fin 3 → ℝ) → ℝ) : Prop :=
  x₀ ∈ D ∧ f x₀ = 0 ∧ V x₀ = 0 ∧
    (∀ x ∈ D, x ≠ x₀ → 0 < V x) ∧
    (∀ B : ℝ, ∃ R > (0 : ℝ), ∀ x ∈ D, R ≤ ‖x - x₀‖ → B ≤ V x) ∧
    (∀ x ∈ D, DifferentiableAt ℝ V x) ∧
    (∀ x ∈ D, x ≠ x₀ → fderiv ℝ V x (f x) < 0)

theorem isLyapunovFunctionOn_def (f : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (D : Set (Fin 3 → ℝ))
    (x₀ : Fin 3 → ℝ) (V : (Fin 3 → ℝ) → ℝ) :
    IsLyapunovFunctionOn f D x₀ V ↔
      x₀ ∈ D ∧ f x₀ = 0 ∧ V x₀ = 0 ∧
        (∀ x ∈ D, x ≠ x₀ → 0 < V x) ∧
        (∀ B : ℝ, ∃ R > (0 : ℝ), ∀ x ∈ D, R ≤ ‖x - x₀‖ → B ≤ V x) ∧
        (∀ x ∈ D, DifferentiableAt ℝ V x) ∧
        (∀ x ∈ D, x ≠ x₀ → fderiv ℝ V x (f x) < 0) := by rfl

/-- Along any solution `γ` in `D` at `γ t ≠ x₀`, a Lyapunov function `V` strictly decreases. -/
theorem hasDerivAt_neg_of_isLyapunovFunctionOn
    {f : (Fin 3 → ℝ) → (Fin 3 → ℝ)} {D : Set (Fin 3 → ℝ)} {x₀ : Fin 3 → ℝ}
    {V : (Fin 3 → ℝ) → ℝ} (hV : IsLyapunovFunctionOn f D x₀ V)
    {γ : ℝ → Fin 3 → ℝ} {t : ℝ} (hmem : γ t ∈ D) (hne : γ t ≠ x₀)
    (hγ : HasDerivAt γ (f (γ t)) t) :
    ∃ v' : ℝ, HasDerivAt (fun τ ↦ V (γ τ)) v' t ∧ v' < 0 :=
  ⟨fderiv ℝ V (γ t) (f (γ t)),
    (hV.2.2.2.2.2.1 (γ t) hmem).hasFDerivAt.comp_hasDerivAt t hγ,
    hV.2.2.2.2.2.2 (γ t) hmem hne⟩

/-- Definition 4.4 (`abb.tex:466-474`): a `FuzzyNumber`-valued mapping
`U : (Fin 3 → FuzzyNumber) → FuzzyNumber` is a fuzzy Lyapunov function on `D_f ⊆ E³` around fuzzy
equilibrium `pe` with HMF Lyapunov slices `V` on `D` when `pe ∈ D_f`, `U pe = 0`,
`(U p).IsPositive` on `D_f \ {pe}`, `(U p).hmf α μ = V α μ (fun c ↦ (p c).hmf α μ)` on `[0, 1]²`,
and each `V α μ` is a crisp radially unbounded Lyapunov function on `D α μ`. -/
def IsFuzzyLyapunovFunctionOn (a : Fin 5 → FuzzyNumber)
    (D_f : Set (Fin 3 → FuzzyNumber)) (D : ℝ → ℝ → Set (Fin 3 → ℝ))
    (pe : Fin 3 → FuzzyNumber) (U : (Fin 3 → FuzzyNumber) → FuzzyNumber)
    (V : ℝ → ℝ → (Fin 3 → ℝ) → ℝ) : Prop :=
  pe ∈ D_f ∧ U pe = 0 ∧
    (∀ p ∈ D_f, p ≠ pe → (U p).IsPositive) ∧
    (∀ p ∈ D_f, ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ μ ∈ Set.Icc (0 : ℝ) 1,
      (U p).hmf α μ = V α μ (fun c ↦ (p c).hmf α μ)) ∧
    (∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ μ ∈ Set.Icc (0 : ℝ) 1,
      IsLyapunovFunctionOn (hmfPreyPredatorField a α (fun _ ↦ μ)) (D α μ)
        (fun c ↦ (pe c).hmf α μ) (V α μ))

/-- Repaired parameterized HMF Lyapunov stability of an equilibrium family `xe` on domain family
`D` via a coordinated family `V : ℝ → ℝ → (Fin 3 → ℝ) → ℝ` (Definition 4.4,
`abb.tex:466-481`). -/
def IsParameterizedLyapunovStableOn (a : Fin 5 → FuzzyNumber)
    (D : ℝ → ℝ → Set (Fin 3 → ℝ)) (xe : ℝ → ℝ → Fin 3 → ℝ) : Prop :=
  ∃ V : ℝ → ℝ → (Fin 3 → ℝ) → ℝ,
    ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ μ ∈ Set.Icc (0 : ℝ) 1,
      IsLyapunovFunctionOn (hmfPreyPredatorField a α (fun _ ↦ μ)) (D α μ) (xe α μ) (V α μ)

theorem isParameterizedLyapunovStableOn_def (a : Fin 5 → FuzzyNumber)
    (D : ℝ → ℝ → Set (Fin 3 → ℝ)) (xe : ℝ → ℝ → Fin 3 → ℝ) :
    IsParameterizedLyapunovStableOn a D xe ↔
      ∃ V : ℝ → ℝ → (Fin 3 → ℝ) → ℝ,
        ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ μ ∈ Set.Icc (0 : ℝ) 1,
          IsLyapunovFunctionOn (hmfPreyPredatorField a α (fun _ ↦ μ))
            (D α μ) (xe α μ) (V α μ) := by rfl

/-- Forward Lyapunov direction of Theorem 4.1 (`abb.tex:475-481`): any
`FuzzyNumber`-valued Lyapunov function `U` (`IsFuzzyLyapunovFunctionOn`) induces parameterized HMF
Lyapunov stability (`IsParameterizedLyapunovStableOn`) with strict orbital decrease along every
non-equilibrium HMF trajectory. -/
theorem IsFuzzyLyapunovFunctionOn.isParameterizedLyapunovStableOn
    {a : Fin 5 → FuzzyNumber} {D_f : Set (Fin 3 → FuzzyNumber)}
    {D : ℝ → ℝ → Set (Fin 3 → ℝ)} {pe : Fin 3 → FuzzyNumber}
    {U : (Fin 3 → FuzzyNumber) → FuzzyNumber} {V : ℝ → ℝ → (Fin 3 → ℝ) → ℝ}
    (hU : IsFuzzyLyapunovFunctionOn a D_f D pe U V) :
    IsParameterizedLyapunovStableOn a D (fun α μ c ↦ (pe c).hmf α μ) ∧
      ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ μ ∈ Set.Icc (0 : ℝ) 1,
        ∀ (γ : ℝ → Fin 3 → ℝ) (t : ℝ),
          γ t ∈ D α μ → γ t ≠ (fun c ↦ (pe c).hmf α μ) →
          HasDerivAt γ (hmfPreyPredatorField a α (fun _ ↦ μ) (γ t)) t →
          ∃ v' : ℝ, HasDerivAt (fun τ ↦ V α μ (γ τ)) v' t ∧ v' < 0 :=
  ⟨⟨V, hU.2.2.2.2⟩, fun α hα μ hμ _ _ hmem hne hγ ↦
    hasDerivAt_neg_of_isLyapunovFunctionOn (hU.2.2.2.2 α hα μ hμ) hmem hne hγ⟩

/-- Counterexample to the literal Remark 2.1 converse lift in Theorem 4.1 (`abb.tex:480`): for any
equilibrium `xe : Fin 3 → ℝ` and any positive-definite crisp Lyapunov function `V` (`V xe = 0` and
`0 < V x` for `x ≠ xe`, e.g. `V x = ∑ c, (x c - xe c)²`), on the symmetric non-crisp fuzzy state
`p c = (xe c - 1, xe c, xe c + 1)`, no `u : FuzzyNumber` satisfies
`u.hmf α μ = V (fun c ↦ (p c).hmf α μ)` on `[0, 1]²` (`u.hmf 0 (1/2) > 0` vs `V xe = 0`). -/
theorem erratum_thm4_1_fuzzyLyapunov_converse_false (xe : Fin 3 → ℝ) :
    let p : Fin 3 → FuzzyNumber :=
      fun c ↦ FuzzyNumber.triangular (xe c - 1) (xe c) (xe c + 1) (by linarith) (by linarith)
    (p 0).lower 0 < (p 0).upper 0 ∧
      p ≠ (fun c ↦ FuzzyNumber.ofReal (xe c)) ∧
      (∀ {V : (Fin 3 → ℝ) → ℝ}, V xe = 0 → (∀ x, x ≠ xe → 0 < V x) →
        ¬ ∃ u : FuzzyNumber, ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ μ ∈ Set.Icc (0 : ℝ) 1,
          u.hmf α μ = V (fun c ↦ (p c).hmf α μ)) ∧
      IsLyapunovFunctionOn (fun x ↦ -(x - xe)) Set.univ xe
        (fun x ↦ ∑ c : Fin 3, (x c - xe c) ^ 2) := by
  intro p
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hhalf : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have hwidth : (p 0).lower 0 < (p 0).upper 0 := by
    dsimp only [p]
    rw [FuzzyNumber.triangular_lower_of_mem_Icc _ _ h0,
      FuzzyNumber.triangular_upper_of_mem_Icc _ _ h0]
    linarith
  have hp_ne : p ≠ fun c ↦ FuzzyNumber.ofReal (xe c) := fun h ↦ by
    have hlo := congrArg (fun q : Fin 3 → FuzzyNumber ↦ (q 0).lower 0) h
    have hhi := congrArg (fun q : Fin 3 → FuzzyNumber ↦ (q 0).upper 0) h
    simp only [FuzzyNumber.ofReal_lower, FuzzyNumber.ofReal_upper] at hlo hhi
    linarith
  refine ⟨hwidth, hp_ne, fun {V} hV0 hVpos ⟨u, hu⟩ ↦ ?_, ?_⟩
  · have hne0 : (fun c ↦ (p c).hmf 0 0) ≠ xe := fun h ↦ by
      have hc := congr_fun h 0
      dsimp only [p] at hc
      rw [FuzzyNumber.hmf_triangular_of_mem_Icc _ _ h0] at hc
      linarith
    have hne1 : (fun c ↦ (p c).hmf 0 1) ≠ xe := fun h ↦ by
      have hc := congr_fun h 0
      dsimp only [p] at hc
      rw [FuzzyNumber.hmf_triangular_of_mem_Icc _ _ h0] at hc
      linarith
    have heq_half : (fun c ↦ (p c).hmf 0 (1 / 2)) = xe := by
      ext c; dsimp only [p]
      rw [FuzzyNumber.hmf_triangular_of_mem_Icc _ _ h0]; ring
    have hu0 := hu 0 h0 0 h0
    have hu1 := hu 0 h0 1 h1
    have huh := hu 0 h0 (1 / 2) hhalf
    rw [FuzzyNumber.hmf_zero_right] at hu0
    rw [FuzzyNumber.hmf_one_right] at hu1
    rw [FuzzyNumber.hmf_def, heq_half, hV0] at huh
    linarith [hVpos _ hne0, hVpos _ hne1]
  · rw [isLyapunovFunctionOn_def]
    have hderiv : ∀ x : Fin 3 → ℝ, HasFDerivAt (fun y : Fin 3 → ℝ ↦ ∑ c : Fin 3, (y c - xe c) ^ 2)
        (∑ c : Fin 3, (2 * (x c - xe c)) •
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) c)) x := fun x ↦ by
      refine (HasFDerivAt.sum fun c _ ↦ ?_).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦
          (Finset.sum_apply y Finset.univ (fun c y' ↦ (y' c - xe c) ^ 2)).symm)
      have hc : HasFDerivAt (fun y : Fin 3 → ℝ ↦ y c - xe c)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) c) x :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) c).hasFDerivAt.sub_const (xe c)
      exact (hc.mul hc).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ sq (y c - xe c))
        |>.congr_fderiv (ContinuousLinearMap.ext fun v ↦ by simp [smul_eq_mul]; ring)
    refine ⟨trivial, by simp, by simp, fun x _ hne ↦ ?_, fun B ↦ ?_,
      fun x _ ↦ (hderiv x).differentiableAt, fun x _ hne ↦ ?_⟩
    · obtain ⟨c₀, hc₀⟩ := Function.ne_iff.mp hne
      exact Finset.sum_pos' (fun c _ ↦ sq_nonneg _)
        ⟨c₀, Finset.mem_univ c₀, sq_pos_of_ne_zero (sub_ne_zero.mpr hc₀)⟩
    · set R : ℝ := max 1 (Real.sqrt (max 0 B))
      refine ⟨R, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun x _ hR ↦ ?_⟩
      have hnorm_le : ‖x - xe‖ ≤ Real.sqrt (∑ c : Fin 3, (x c - xe c) ^ 2) := by
        rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
        intro c
        rw [Pi.sub_apply, Real.norm_eq_abs]
        refine Real.le_sqrt_of_sq_le ?_
        rw [sq_abs]
        exact Finset.single_le_sum (f := fun i : Fin 3 ↦ (x i - xe i) ^ 2)
          (fun i _ ↦ sq_nonneg _) (Finset.mem_univ c)
      have hsqB : B ≤ R ^ 2 := by
        have h := pow_le_pow_left₀ (Real.sqrt_nonneg (max 0 B))
          (le_max_right 1 (Real.sqrt (max 0 B))) 2
        rw [Real.sq_sqrt (le_max_left 0 B)] at h
        linarith [le_max_right 0 B]
      have hRsq : R ^ 2 ≤ ∑ c : Fin 3, (x c - xe c) ^ 2 := by
        have h := pow_le_pow_left₀ (by positivity) (hR.trans hnorm_le) 2
        rwa [Real.sq_sqrt (Finset.sum_nonneg fun c _ ↦ sq_nonneg _)] at h
      exact hsqB.trans hRsq
    · rw [(hderiv x).fderiv]
      obtain ⟨c₀, hc₀⟩ := Function.ne_iff.mp hne
      have hsum : (∑ c : Fin 3, (2 * (x c - xe c)) •
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) c)) (-(x - xe)) =
          ∑ c : Fin 3, -(2 * (x c - xe c) ^ 2) := by
        simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, Pi.neg_apply,
          Pi.sub_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun c _ ↦ by ring
      rw [hsum, Finset.sum_neg_distrib]
      exact neg_lt_zero.mpr
        (Finset.sum_pos' (fun c _ ↦ by positivity)
          ⟨c₀, Finset.mem_univ c₀, mul_pos zero_lt_two (sq_pos_of_ne_zero (sub_ne_zero.mpr hc₀))⟩)

/-! ### Decoupled-RDM fuzzy matrix, local stability, instability, and Lyapunov predicates -/

/-- Decoupled entrywise HMF evaluation of an $m \times m$ fuzzy matrix `M` at level `α` and
independent per-entry RDM matrix `μM : Fin m → Fin m → ℝ`. -/
def hmfMatrixDecoupled {m : ℕ} (M : Matrix (Fin m) (Fin m) FuzzyNumber) (α : ℝ)
    (μM : Fin m → Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ (M i j).hmf α (μM i j)

theorem hmfMatrixDecoupled_def {m : ℕ} (M : Matrix (Fin m) (Fin m) FuzzyNumber) (α : ℝ)
    (μM : Fin m → Fin m → ℝ) :
    hmfMatrixDecoupled M α μM = Matrix.of fun i j ↦ (M i j).hmf α (μM i j) := by rfl

@[simp, grind =]
theorem hmfMatrixDecoupled_apply {m : ℕ} (M : Matrix (Fin m) (Fin m) FuzzyNumber) (α : ℝ)
    (μM : Fin m → Fin m → ℝ) (i j : Fin m) :
    hmfMatrixDecoupled M α μM i j = (M i j).hmf α (μM i j) := by rfl

@[simp]
theorem hmfMatrixDecoupled_const {m : ℕ} (M : Matrix (Fin m) (Fin m) FuzzyNumber) (α μ : ℝ) :
    hmfMatrixDecoupled M α (fun _ _ ↦ μ) = hmfMatrix M α μ := by
  ext i j; rfl

/-- Decoupled-RDM Definition 4.2 (stability half, `abb.tex:460-462`): a linear fuzzy system
matrix `M` is decoupled fuzzy Hurwitz stable when `hmfMatrixDecoupled M α μM` is Hurwitz stable
for every `α ∈ [0, 1]` and every independent entrywise RDM matrix `μM : Fin m → Fin m → [0, 1]`. -/
def IsDecoupledFuzzyMatrixStable {m : ℕ} (M : Matrix (Fin m) (Fin m) FuzzyNumber) : Prop :=
  ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ μM : Fin m → Fin m → ℝ,
    (∀ i j, μM i j ∈ Set.Icc (0 : ℝ) 1) → (hmfMatrixDecoupled M α μM).IsHurwitzStable

theorem isDecoupledFuzzyMatrixStable_def {m : ℕ} (M : Matrix (Fin m) (Fin m) FuzzyNumber) :
    IsDecoupledFuzzyMatrixStable M ↔
      ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ μM : Fin m → Fin m → ℝ,
        (∀ i j, μM i j ∈ Set.Icc (0 : ℝ) 1) → (hmfMatrixDecoupled M α μM).IsHurwitzStable :=
  Iff.rfl

theorem isDecoupledFuzzyMatrixStable_iff_re_neg {m : ℕ} (M : Matrix (Fin m) (Fin m) FuzzyNumber) :
    IsDecoupledFuzzyMatrixStable M ↔
      ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ μM : Fin m → Fin m → ℝ,
        (∀ i j, μM i j ∈ Set.Icc (0 : ℝ) 1) →
          ∀ z : ℂ, Polynomial.aeval z (hmfMatrixDecoupled M α μM).charpoly = 0 → z.re < 0 := by
  simp [IsDecoupledFuzzyMatrixStable, Matrix.isHurwitzStable_iff]

/-- Every decoupled fuzzy Hurwitz-stable matrix is also coupled fuzzy Hurwitz-stable. -/
theorem IsDecoupledFuzzyMatrixStable.isFuzzyMatrixStable {m : ℕ}
    {M : Matrix (Fin m) (Fin m) FuzzyNumber} (h : IsDecoupledFuzzyMatrixStable M) :
    IsFuzzyMatrixStable M := fun α hα μ hμ ↦ by
  simpa using h α hα (fun _ _ ↦ μ) (fun _ _ ↦ hμ)

/-- Non-vacuity witness for `IsDecoupledFuzzyMatrixStable`: `noncrispStableFuzzyMatrix` has
strictly non-crisp diagonal entries (`-3 < -1`) and is Hurwitz stable across all independent
entrywise RDM matrices `μM : Fin 3 → Fin 3 → [0, 1]`. -/
theorem noncrispStableFuzzyMatrix_isDecoupledFuzzyMatrixStable :
    (noncrispStableFuzzyMatrix 0 0).lower 0 < (noncrispStableFuzzyMatrix 0 0).upper 0 ∧
      IsDecoupledFuzzyMatrixStable noncrispStableFuzzyMatrix := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  set σ : FuzzyNumber := (-1 : ℝ) • FuzzyNumber.triangular 1 2 3 (by norm_num) (by norm_num)
  have hwidth : σ.lower 0 < σ.upper 0 := by
    dsimp only [σ]
    rw [FuzzyNumber.smul_lower_of_neg neg_one_lt_zero,
      FuzzyNumber.smul_upper_of_neg neg_one_lt_zero,
      FuzzyNumber.triangular_upper_of_mem_Icc _ _ h0,
      FuzzyNumber.triangular_lower_of_mem_Icc _ _ h0]
    norm_num
  refine ⟨by simp only [noncrispStableFuzzyMatrix, Matrix.diagonal_apply_eq]; exact hwidth,
    fun α hα μM hμM ↦ ?_⟩
  have hdiag : hmfMatrixDecoupled noncrispStableFuzzyMatrix α μM =
      Matrix.diagonal fun i ↦ σ.hmf α (μM i i) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [noncrispStableFuzzyMatrix, σ]
    · simp [noncrispStableFuzzyMatrix, hij]
  rw [hdiag, Matrix.isHurwitzStable_diagonal_iff]
  intro i
  have hpos : ((-1 : ℝ) • σ).IsPositive := by
    dsimp only [σ]
    rw [smul_smul, show (-1 : ℝ) * (-1 : ℝ) = 1 by norm_num, one_smul]
    exact (FuzzyNumber.isPositive_triangular_iff _ _).mpr zero_lt_one
  exact (isPositive_neg_one_smul_iff_hmf_neg σ).mp hpos α hα (μM i i) (hμM i i)

/-- Symmetric $2 \times 2$ triangular fuzzy matrix separating coupled from decoupled fuzzy matrix
stability. -/
noncomputable def coupledVsDecoupledStableMatrix : Matrix (Fin 2) (Fin 2) FuzzyNumber :=
  let d := FuzzyNumber.triangular (-4) (-3) (-1) (by norm_num) (by norm_num)
  let o := FuzzyNumber.triangular (-2) (-1) 0 (by norm_num) (by norm_num)
  ![![d, o], ![o, d]]

/-- `coupledVsDecoupledStableMatrix` is coupled fuzzy Hurwitz stable (`IsFuzzyMatrixStable`) yet
fails decoupled fuzzy Hurwitz stability (`¬ IsDecoupledFuzzyMatrixStable`) at `α = 0` with
off-diagonal RDM `0` and diagonal RDM `1` (where `det = -3 < 0`). -/
theorem coupledVsDecoupledStableMatrix_separates :
    IsFuzzyMatrixStable coupledVsDecoupledStableMatrix ∧
      ¬ IsDecoupledFuzzyMatrixStable coupledVsDecoupledStableMatrix := by
  constructor
  · intro α hα μ hμ
    rw [Matrix.isHurwitzStable_fin_two_iff]
    set a := (FuzzyNumber.triangular (-4) (-3) (-1) (by norm_num) (by norm_num)).hmf α μ
    set b := (FuzzyNumber.triangular (-2) (-1) 0 (by norm_num) (by norm_num)).hmf α μ
    have ha_eq : a = -4 + α + (3 - 3 * α) * μ := by
      dsimp only [a]; rw [FuzzyNumber.hmf_triangular_of_mem_Icc _ _ hα]; ring
    have hb_eq : b = -2 + α + (2 - 2 * α) * μ := by
      dsimp only [b]; rw [FuzzyNumber.hmf_triangular_of_mem_Icc _ _ hα]; ring
    have ha_le : a ≤ -1 := by
      rw [ha_eq]
      have h1 : (3 - 3 * α) * μ ≤ (3 - 3 * α) * 1 :=
        mul_le_mul_of_nonneg_left hμ.2 (by linarith [hα.2])
      linarith [hα.1]
    have hab_neg : a + b < 0 := by
      rw [ha_eq, hb_eq]
      have h1 : (5 - 5 * α) * μ ≤ (5 - 5 * α) * 1 :=
        mul_le_mul_of_nonneg_left hμ.2 (by linarith [hα.2])
      linarith [hα.1]
    have hsub_neg : a - b < 0 := by
      rw [ha_eq, hb_eq]
      have h1 : (1 - α) * μ ≤ (1 - α) * 1 :=
        mul_le_mul_of_nonneg_left hμ.2 (by linarith [hα.2])
      linarith [hα.1]
    have htr : (hmfMatrix coupledVsDecoupledStableMatrix α μ).trace = 2 * a := by
      simp only [Matrix.trace_fin_two, hmfMatrix_apply]
      dsimp [coupledVsDecoupledStableMatrix, a]; ring
    have hdet : (hmfMatrix coupledVsDecoupledStableMatrix α μ).det = (a + b) * (a - b) := by
      simp only [Matrix.det_fin_two, hmfMatrix_apply]
      dsimp [coupledVsDecoupledStableMatrix, a, b]; ring
    rw [htr, hdet]
    exact ⟨by linarith, mul_pos_of_neg_of_neg hab_neg hsub_neg⟩
  · intro hdec
    have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    let μM : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![0, 1]]
    have hμM : ∀ i j, μM i j ∈ Set.Icc (0 : ℝ) 1 := fun i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [μM, h0, h1]
    have hhurw := (Matrix.isHurwitzStable_fin_two_iff _).mp (hdec 0 h0 μM hμM)
    have hdet : (hmfMatrixDecoupled coupledVsDecoupledStableMatrix 0 μM).det = -3 := by
      simp only [Matrix.det_fin_two, hmfMatrixDecoupled_apply]
      dsimp [coupledVsDecoupledStableMatrix, μM]
      simp only [FuzzyNumber.hmf_zero_right, FuzzyNumber.hmf_one_right,
        FuzzyNumber.triangular_lower_of_mem_Icc _ _ h0,
        FuzzyNumber.triangular_upper_of_mem_Icc _ _ h0]
      norm_num
    linarith [hhurw.2]

/-- Decoupled-RDM equivalence between the linear granular differential system `D^{gr} p(u) = M p(u)`
and its parameterized HMF linear ODE family across independent `μM : Fin m → Fin m → [0, 1]` and
`μp : Fin m → [0, 1]` on `[a₁, a₂]` (`a₁ < a₂`). -/
theorem grLinearSystem_iff_hmfLinearSystem_decoupled {m : ℕ}
    (M : Matrix (Fin m) (Fin m) FuzzyNumber)
    {p dp : Fin m → ℝ → FuzzyNumber} {a₁ a₂ : ℝ} (hab : a₁ < a₂)
    (hgr : ∀ u ∈ Set.Icc a₁ a₂, ∀ i : Fin m, HasGrDerivWithinAt (p i) (dp i u) (Set.Icc a₁ a₂) u) :
    (∀ u ∈ Set.Icc a₁ a₂, ∀ α ∈ Set.Icc (0 : ℝ) 1,
      ∀ μM : Fin m → Fin m → ℝ, (∀ i j, μM i j ∈ Set.Icc (0 : ℝ) 1) →
      ∀ μp : Fin m → ℝ, (∀ i, μp i ∈ Set.Icc (0 : ℝ) 1) → ∀ i : Fin m,
        (dp i u).hmf α (μp i) =
          (hmfMatrixDecoupled M α μM).mulVec (fun j ↦ (p j u).hmf α (μp j)) i) ↔
    (∀ α ∈ Set.Icc (0 : ℝ) 1,
      ∀ μM : Fin m → Fin m → ℝ, (∀ i j, μM i j ∈ Set.Icc (0 : ℝ) 1) →
      ∀ μp : Fin m → ℝ, (∀ i, μp i ∈ Set.Icc (0 : ℝ) 1) →
      ∀ u ∈ Set.Icc a₁ a₂, ∀ i : Fin m,
        HasDerivWithinAt (fun t ↦ (p i t).hmf α (μp i))
          ((hmfMatrixDecoupled M α μM).mulVec (fun j ↦ (p j u).hmf α (μp j)) i)
          (Set.Icc a₁ a₂) u) := by
  constructor
  · intro heq α hα μM hμM μp hμp u hu i
    rw [← heq u hu α hα μM hμM μp hμp i]
    exact hasDerivWithinAt_hmf_of_hasGrDerivWithinAt (hgr u hu i) hα (hμp i)
  · intro hode u hu α hα μM hμM μp hμp i
    have huniq := uniqueDiffOn_Icc hab u hu
    have hd₁ :=
      (hasDerivWithinAt_hmf_of_hasGrDerivWithinAt (hgr u hu i) hα (hμp i)).derivWithin huniq
    have hd₂ := (hode α hα μM hμM μp hμp u hu i).derivWithin huniq
    linarith

/-- Decoupled-RDM Definition 4.3 (`abb.tex:379-386, 463-465`): an HMF family of
states `xe : ℝ → (Fin 5 → ℝ) → Fin 3 → ℝ` is decoupled locally asymptotically fuzzy stable for
fuzzy parameters `a` when at every `α ∈ [0, 1]` and independent `μa : Fin 5 → [0, 1]`, `xe α μa`
is an HMF equilibrium whose variational matrix `hmfPreyPredatorJacobian a α μa (xe α μa)` is
Hurwitz stable. -/
def IsDecoupledLocallyAsymptoticallyFuzzyStable (a : Fin 5 → FuzzyNumber)
    (xe : ℝ → (Fin 5 → ℝ) → Fin 3 → ℝ) : Prop :=
  ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ μa : Fin 5 → ℝ, (∀ k, μa k ∈ Set.Icc (0 : ℝ) 1) →
    hmfPreyPredatorField a α μa (xe α μa) = 0 ∧
      (hmfPreyPredatorJacobian a α μa (xe α μa)).IsHurwitzStable

theorem isDecoupledLocallyAsymptoticallyFuzzyStable_def (a : Fin 5 → FuzzyNumber)
    (xe : ℝ → (Fin 5 → ℝ) → Fin 3 → ℝ) :
    IsDecoupledLocallyAsymptoticallyFuzzyStable a xe ↔
      ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ μa : Fin 5 → ℝ, (∀ k, μa k ∈ Set.Icc (0 : ℝ) 1) →
        hmfPreyPredatorField a α μa (xe α μa) = 0 ∧
          (hmfPreyPredatorJacobian a α μa (xe α μa)).IsHurwitzStable := by rfl

/-- Coordinatewise bridge between `IsDecoupledLocallyAsymptoticallyFuzzyStable` and
`IsPointwiseHurwitzStableAt`. -/
theorem isDecoupledLocallyAsymptoticallyFuzzyStable_iff
    (a : Fin 5 → FuzzyNumber) (xe : ℝ → (Fin 5 → ℝ) → Fin 3 → ℝ) :
    IsDecoupledLocallyAsymptoticallyFuzzyStable a xe ↔
      ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ μa : Fin 5 → ℝ, (∀ k, μa k ∈ Set.Icc (0 : ℝ) 1) →
        IsPointwiseHurwitzStableAt
          ((a 0).hmf α (μa 0)) ((a 1).hmf α (μa 1)) ((a 2).hmf α (μa 2))
          ((a 3).hmf α (μa 3)) ((a 4).hmf α (μa 4)) (xe α μa) := by
  simp only [isDecoupledLocallyAsymptoticallyFuzzyStable_def, isPointwiseHurwitzStableAt_def,
    isPreyPredatorEquilibrium_def, hmfPreyPredatorField_def, hmfPreyPredatorJacobian_def]

/-- Characteristic-root characterization of `IsDecoupledLocallyAsymptoticallyFuzzyStable`. -/
theorem isDecoupledLocallyAsymptoticallyFuzzyStable_iff_charpoly_re_neg
    (a : Fin 5 → FuzzyNumber) (xe : ℝ → (Fin 5 → ℝ) → Fin 3 → ℝ) :
    IsDecoupledLocallyAsymptoticallyFuzzyStable a xe ↔
      ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ μa : Fin 5 → ℝ, (∀ k, μa k ∈ Set.Icc (0 : ℝ) 1) →
        hmfPreyPredatorField a α μa (xe α μa) = 0 ∧
          ∀ z : ℂ, Polynomial.aeval z
            (hmfPreyPredatorJacobian a α μa (xe α μa)).charpoly = 0 → z.re < 0 := by
  simp [IsDecoupledLocallyAsymptoticallyFuzzyStable, Matrix.isHurwitzStable_iff]

/-- Every decoupled locally asymptotically fuzzy-stable equilibrium family specializes on the
coupled RDM diagonal `μa = fun _ ↦ μ` to `IsLocallyAsymptoticallyFuzzyStable`. -/
theorem IsDecoupledLocallyAsymptoticallyFuzzyStable.isLocallyAsymptoticallyFuzzyStable
    {a : Fin 5 → FuzzyNumber} {xe : ℝ → (Fin 5 → ℝ) → Fin 3 → ℝ}
    (h : IsDecoupledLocallyAsymptoticallyFuzzyStable a xe) :
    IsLocallyAsymptoticallyFuzzyStable a (fun α μ ↦ xe α (fun _ ↦ μ)) :=
  fun α hα μ hμ ↦ h α hα (fun _ ↦ μ) (fun _ ↦ hμ)

/-- Decoupled-RDM fuzzy variational instability: there exist `α ∈ [0, 1]` and an independent
parameter RDM vector `μa : Fin 5 → [0, 1]` at which `hmfPreyPredatorJacobian` has a characteristic
root `z : ℂ` with `0 < z.re`. -/
def IsDecoupledFuzzyUnstable (a : Fin 5 → FuzzyNumber)
    (xe : ℝ → (Fin 5 → ℝ) → Fin 3 → ℝ) : Prop :=
  ∃ α ∈ Set.Icc (0 : ℝ) 1, ∃ μa : Fin 5 → ℝ, (∀ k, μa k ∈ Set.Icc (0 : ℝ) 1) ∧ ∃ z : ℂ,
    Polynomial.aeval z (hmfPreyPredatorJacobian a α μa (xe α μa)).charpoly = 0 ∧ 0 < z.re

theorem isDecoupledFuzzyUnstable_def (a : Fin 5 → FuzzyNumber)
    (xe : ℝ → (Fin 5 → ℝ) → Fin 3 → ℝ) :
    IsDecoupledFuzzyUnstable a xe ↔
      ∃ α ∈ Set.Icc (0 : ℝ) 1, ∃ μa : Fin 5 → ℝ, (∀ k, μa k ∈ Set.Icc (0 : ℝ) 1) ∧ ∃ z : ℂ,
        Polynomial.aeval z (hmfPreyPredatorJacobian a α μa (xe α μa)).charpoly = 0 ∧
          0 < z.re := by rfl

/-- Mutual exclusion of decoupled fuzzy variational instability and decoupled local asymptotic
fuzzy stability. -/
theorem not_isDecoupledLocallyAsymptoticallyFuzzyStable_of_isDecoupledFuzzyUnstable
    {a : Fin 5 → FuzzyNumber} {xe : ℝ → (Fin 5 → ℝ) → Fin 3 → ℝ}
    (hu : IsDecoupledFuzzyUnstable a xe) :
    ¬ IsDecoupledLocallyAsymptoticallyFuzzyStable a xe := by
  rintro hstab
  obtain ⟨α, hα, μa, hμa, z, hz_root, hz_pos⟩ := hu
  have hz_neg := Matrix.isHurwitzStable_iff.mp (hstab α hα μa hμa).2 z hz_root
  linarith

/-- Coupled fuzzy instability at `(fun α μ ↦ xe α (fun _ ↦ μ))` implies decoupled fuzzy
instability. -/
theorem IsFuzzyUnstable.isDecoupledFuzzyUnstable
    {a : Fin 5 → FuzzyNumber} {xe : ℝ → (Fin 5 → ℝ) → Fin 3 → ℝ}
    (hu : IsFuzzyUnstable a (fun α μ ↦ xe α (fun _ ↦ μ))) :
    IsDecoupledFuzzyUnstable a xe := by
  obtain ⟨α, hα, μ, hμ, z, hz_root, hz_pos⟩ := hu
  exact ⟨α, hα, fun _ ↦ μ, fun _ ↦ hμ, z, hz_root, hz_pos⟩

/-- Decoupled-RDM parameterized HMF Lyapunov stability of an equilibrium family `xe` on domain
family `D` across independent `α ∈ [0, 1]` and `μa : Fin 5 → [0, 1]` (Equation (3), Definition 4.4,
`abb.tex:379-386, 466-481`). -/
def IsDecoupledParameterizedLyapunovStableOn (a : Fin 5 → FuzzyNumber)
    (D : ℝ → (Fin 5 → ℝ) → Set (Fin 3 → ℝ)) (xe : ℝ → (Fin 5 → ℝ) → Fin 3 → ℝ) : Prop :=
  ∃ V : ℝ → (Fin 5 → ℝ) → (Fin 3 → ℝ) → ℝ,
    ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ μa : Fin 5 → ℝ, (∀ k, μa k ∈ Set.Icc (0 : ℝ) 1) →
      IsLyapunovFunctionOn (hmfPreyPredatorField a α μa) (D α μa) (xe α μa) (V α μa)

theorem isDecoupledParameterizedLyapunovStableOn_def (a : Fin 5 → FuzzyNumber)
    (D : ℝ → (Fin 5 → ℝ) → Set (Fin 3 → ℝ)) (xe : ℝ → (Fin 5 → ℝ) → Fin 3 → ℝ) :
    IsDecoupledParameterizedLyapunovStableOn a D xe ↔
      ∃ V : ℝ → (Fin 5 → ℝ) → (Fin 3 → ℝ) → ℝ,
        ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ μa : Fin 5 → ℝ, (∀ k, μa k ∈ Set.Icc (0 : ℝ) 1) →
          IsLyapunovFunctionOn (hmfPreyPredatorField a α μa) (D α μa) (xe α μa) (V α μa) := by
  rfl

/-- Every decoupled parameterized Lyapunov-stable family specializes on the coupled RDM diagonal to
`IsParameterizedLyapunovStableOn`. -/
theorem IsDecoupledParameterizedLyapunovStableOn.isParameterizedLyapunovStableOn
    {a : Fin 5 → FuzzyNumber} {D : ℝ → (Fin 5 → ℝ) → Set (Fin 3 → ℝ)}
    {xe : ℝ → (Fin 5 → ℝ) → Fin 3 → ℝ}
    (h : IsDecoupledParameterizedLyapunovStableOn a D xe) :
    IsParameterizedLyapunovStableOn a (fun α μ ↦ D α (fun _ ↦ μ))
      (fun α μ ↦ xe α (fun _ ↦ μ)) := by
  obtain ⟨V, hV⟩ := h
  exact ⟨fun α μ ↦ V α (fun _ ↦ μ), fun α hα μ hμ ↦ hV α hα (fun _ ↦ μ) (fun _ ↦ hμ)⟩

end Papers.arxiv_2211_09700
