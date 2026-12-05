module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Álvaro Porras, Concepción Domínguez, Juan
   M. Morales, Salvador Pineda, "Tight and Compact Sample Average Approximation for Joint
   Chance-constrained Problems with Applications to Optimal Power Flow", arXiv:2205.03370,
   https://arxiv.org/abs/2205.03370. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2205_03370.Defs

import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.Compact

/-!
# Iterative Coefficient Strengthening and Constraint Screening

This module formalizes Subsection 2.1 of Porras, Domínguez, Morales, and Pineda
(`arXiv:2205.03370`), covering the linear-programming relaxation `\eqref{RelMIP}`, Iterative
Coefficient Strengthening (Algorithm 1), Big-$M$ and relaxation monotonicity, exactness of
Tightening `T(κ)`, unconditional exactness of `TS(1)` under weak nonpositivity screening,
exactness of `TS(κ)` and accelerated Iterative Coefficient Strengthening for all `κ ≥ 1` under
strict negativity screening on convex domains, and a concrete counterexample showing that weak
`M^κ ≤ 0` screening at `κ = 2` deletes active constraints and strictly enlarges the MIP feasible
region.

## Source correspondence

- Linear relaxation `\eqref{RelMIP}` with optional valid-cut set `V` (`arXiv.tex`, lines 210–218,
  248): `SAAMIPProblem.IsRelMIPFeasibleWithCuts`, `SAAMIPProblem.IsRelMIPFeasible`,
  `SAAMIPProblem.relMIPSetWithCuts`, `SAAMIPProblem.relMIPSet`.
- Iterative Coefficient Strengthening (`\ref{alg:IterativeCoefStreng}`, `arXiv.tex`, lines
  196–226): `SAAMIPProblem.tightenStepWithCuts`, `SAAMIPProblem.tightenStep`,
  `SAAMIPProblem.iteratedBigMWithCuts`, `SAAMIPProblem.iteratedBigM`,
  `SAAMIPProblem.tunedBigMWithCuts`, `SAAMIPProblem.tunedBigM`, and monotonicity theorems
  `SAAMIPProblem.iteratedBigMWithCuts_antitone_step` and
  `SAAMIPProblem.relMIPSetWithCuts_iteratedBigMWithCuts_subset_step`.
- Exactness of Tightening `T(κ)` (`arXiv.tex`, line 226):
  `SAAMIPProblem.IsMIPFeasible.mem_relMIPSetWithCuts_iteratedBigMWithCuts`,
  `SAAMIPProblem.IsMIPFeasible.tunedBigMWithCuts`,
  `SAAMIPProblem.mipProjX_tunedBigMWithCuts_eq_feasibleRegion`,
  `SAAMIPProblem.sInf_image_mipProjX_tunedBigMWithCuts`.
- Constraint screening `TS(κ)` and accelerated Iterative Coefficient Strengthening (`arXiv.tex`,
  lines 228–233): `SAAMIPProblem.IsScreenedMIPFeasibleWithCuts`,
  `SAAMIPProblem.IsScreenedMIPFeasible`, `SAAMIPProblem.screenedMIPProjXWithCuts`,
  `SAAMIPProblem.screenedMIPProjX`, weak-threshold `κ = 1` exactness
  `SAAMIPProblem.screenedMIPProjX_weak_one_eq_feasibleRegion`, strict-threshold `κ ≥ 1` exactness
  `SAAMIPProblem.screenedMIPProjXWithCuts_strict_eq_feasibleRegion`, and accelerated-LP exactness
  `SAAMIPProblem.accelIteratedBigMWithCuts_eq_iteratedBigMWithCuts`.
- The concrete `κ = 2` counterexample for weak `M^κ ≤ 0` screening (`weakScreeningCounterexample`)
  lives in `Papers.arxiv_2205_03370.WeakScreeningCounterexample`.

All results in this module rely only on the standard Lean axioms.
-/

public section

namespace Papers.arxiv_2205_03370

/-! ### Private continuity and boundedness helpers -/

private lemma continuous_dotProduct_const_left' {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    Continuous (fun x : ι → ℝ ↦ v ⬝ᵥ x) := by
  simp only [dotProduct]; fun_prop

namespace SAAMIPProblem

section LPRelaxation
variable {ι J S : Type*} [Fintype ι] [Fintype S]

/-- Feasibility of `(x, y)` for the LP relaxation `\eqref{RelMIP}` augmented with an optional
valid-cut set `V` (`V = Set.univ` recovers `\eqref{RelMIP}`) and extended Big-$M$ coefficients
`M : J → S → WithTop ℝ`, where `⊤` represents `M^0_{js} = ∞` (imposing no constraint). -/
def IsRelMIPFeasibleWithCuts (P : SAAMIPProblem ι J S) (V : Set (ι → ℝ))
    (M : J → S → WithTop ℝ) (x : ι → ℝ) (y : S → ℝ) : Prop :=
  x ∈ P.X ∧ x ∈ V ∧
    (∀ j s, ∀ m : ℝ, M j s = (m : WithTop ℝ) → P.a j s ⬝ᵥ x - P.b j s ≤ m * y s) ∧
    (∑ s : S, y s ≤ (P.p : ℝ)) ∧ (∀ s : S, y s ∈ Set.Icc (0 : ℝ) 1)

theorem isRelMIPFeasibleWithCuts_def (P : SAAMIPProblem ι J S) (V : Set (ι → ℝ))
    (M : J → S → WithTop ℝ) :
    P.IsRelMIPFeasibleWithCuts V M = fun x y ↦
      x ∈ P.X ∧ x ∈ V ∧
        (∀ j s, ∀ m : ℝ, M j s = (m : WithTop ℝ) → P.a j s ⬝ᵥ x - P.b j s ≤ m * y s) ∧
        (∑ s : S, y s ≤ (P.p : ℝ)) ∧ (∀ s : S, y s ∈ Set.Icc (0 : ℝ) 1) := by rfl

@[simp, grind =]
theorem isRelMIPFeasibleWithCuts_iff (P : SAAMIPProblem ι J S) (V : Set (ι → ℝ))
    (M : J → S → WithTop ℝ) (x : ι → ℝ) (y : S → ℝ) :
    P.IsRelMIPFeasibleWithCuts V M x y ↔
      x ∈ P.X ∧ x ∈ V ∧
        (∀ j s, ∀ m : ℝ, M j s = (m : WithTop ℝ) → P.a j s ⬝ᵥ x - P.b j s ≤ m * y s) ∧
        (∑ s : S, y s ≤ (P.p : ℝ)) ∧ (∀ s : S, y s ∈ Set.Icc (0 : ℝ) 1) := by rfl

/-- Feasibility of `(x, y)` for the LP relaxation `\eqref{RelMIP}` without external cuts. -/
def IsRelMIPFeasible (P : SAAMIPProblem ι J S) (M : J → S → WithTop ℝ)
    (x : ι → ℝ) (y : S → ℝ) : Prop :=
  x ∈ P.X ∧
    (∀ j s, ∀ m : ℝ, M j s = (m : WithTop ℝ) → P.a j s ⬝ᵥ x - P.b j s ≤ m * y s) ∧
    (∑ s : S, y s ≤ (P.p : ℝ)) ∧ (∀ s : S, y s ∈ Set.Icc (0 : ℝ) 1)

theorem isRelMIPFeasible_def (P : SAAMIPProblem ι J S) (M : J → S → WithTop ℝ) :
    P.IsRelMIPFeasible M = fun x y ↦
      x ∈ P.X ∧
        (∀ j s, ∀ m : ℝ, M j s = (m : WithTop ℝ) → P.a j s ⬝ᵥ x - P.b j s ≤ m * y s) ∧
        (∑ s : S, y s ≤ (P.p : ℝ)) ∧ (∀ s : S, y s ∈ Set.Icc (0 : ℝ) 1) := by rfl

@[simp, grind =]
theorem isRelMIPFeasible_iff (P : SAAMIPProblem ι J S) (M : J → S → WithTop ℝ)
    (x : ι → ℝ) (y : S → ℝ) :
    P.IsRelMIPFeasible M x y ↔
      x ∈ P.X ∧
        (∀ j s, ∀ m : ℝ, M j s = (m : WithTop ℝ) → P.a j s ⬝ᵥ x - P.b j s ≤ m * y s) ∧
        (∑ s : S, y s ≤ (P.p : ℝ)) ∧ (∀ s : S, y s ∈ Set.Icc (0 : ℝ) 1) := by rfl

theorem isRelMIPFeasibleWithCuts_univ (P : SAAMIPProblem ι J S) (M : J → S → WithTop ℝ)
    (x : ι → ℝ) (y : S → ℝ) :
    P.IsRelMIPFeasibleWithCuts Set.univ M x y ↔ P.IsRelMIPFeasible M x y := by
  simp [IsRelMIPFeasibleWithCuts, IsRelMIPFeasible]

/-- Feasible region in `(x, y)`-space of the cut-strengthened LP relaxation `\eqref{RelMIP}`. -/
def relMIPSetWithCuts (P : SAAMIPProblem ι J S) (V : Set (ι → ℝ))
    (M : J → S → WithTop ℝ) : Set ((ι → ℝ) × (S → ℝ)) :=
  {xy | P.IsRelMIPFeasibleWithCuts V M xy.1 xy.2}

theorem relMIPSetWithCuts_def (P : SAAMIPProblem ι J S) (V : Set (ι → ℝ)) :
    P.relMIPSetWithCuts V = fun M ↦ {xy | P.IsRelMIPFeasibleWithCuts V M xy.1 xy.2} := by rfl

@[simp, grind =]
theorem mem_relMIPSetWithCuts_iff (P : SAAMIPProblem ι J S) (V : Set (ι → ℝ))
    (M : J → S → WithTop ℝ) (xy : (ι → ℝ) × (S → ℝ)) :
    xy ∈ P.relMIPSetWithCuts V M ↔ P.IsRelMIPFeasibleWithCuts V M xy.1 xy.2 := by rfl

/-- Feasible region in `(x, y)`-space of the LP relaxation `\eqref{RelMIP}` without external cuts.
-/
def relMIPSet (P : SAAMIPProblem ι J S) (M : J → S → WithTop ℝ) : Set ((ι → ℝ) × (S → ℝ)) :=
  {xy | P.IsRelMIPFeasible M xy.1 xy.2}

theorem relMIPSet_def (P : SAAMIPProblem ι J S) :
    P.relMIPSet = fun M ↦ {xy | P.IsRelMIPFeasible M xy.1 xy.2} := by rfl

@[simp, grind =]
theorem mem_relMIPSet_iff (P : SAAMIPProblem ι J S) (M : J → S → WithTop ℝ)
    (xy : (ι → ℝ) × (S → ℝ)) :
    xy ∈ P.relMIPSet M ↔ P.IsRelMIPFeasible M xy.1 xy.2 := by rfl

theorem relMIPSetWithCuts_univ (P : SAAMIPProblem ι J S) (M : J → S → WithTop ℝ) :
    P.relMIPSetWithCuts Set.univ M = P.relMIPSet M := by
  ext ⟨x, y⟩
  exact P.isRelMIPFeasibleWithCuts_univ M x y

/-- Monotonicity of `relMIPSetWithCuts` in the cut set `V` and in nonnegative Big-$M$ bounds. -/
theorem relMIPSetWithCuts_mono_cuts (P : SAAMIPProblem ι J S) {V₁ V₂ : Set (ι → ℝ)}
    (hV : V₁ ⊆ V₂) (M : J → S → WithTop ℝ) :
    P.relMIPSetWithCuts V₁ M ⊆ P.relMIPSetWithCuts V₂ M := by
  rintro ⟨x, y⟩ hxy
  rw [mem_relMIPSetWithCuts_iff, isRelMIPFeasibleWithCuts_iff] at hxy ⊢
  exact ⟨hxy.1, hV hxy.2.1, hxy.2.2⟩

/-- Convexity of the LP relaxation feasible set `relMIPSetWithCuts` when `P.X` and `V` are convex.
-/
theorem convex_relMIPSetWithCuts (P : SAAMIPProblem ι J S) {V : Set (ι → ℝ)}
    (hX : Convex ℝ P.X) (hV : Convex ℝ V) (M : J → S → WithTop ℝ) :
    Convex ℝ (P.relMIPSetWithCuts V M) := by
  rintro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ u v hu hv huv
  rw [mem_relMIPSetWithCuts_iff, isRelMIPFeasibleWithCuts_iff] at h₁ h₂ ⊢
  rcases h₁ with ⟨hx₁, hv₁, hM₁, hsum₁, hy₁⟩
  rcases h₂ with ⟨hx₂, hv₂, hM₂, hsum₂, hy₂⟩
  refine ⟨hX hx₁ hx₂ hu hv huv, hV hv₁ hv₂ hu hv huv, ?_, ?_, ?_⟩
  · intro j s m hm
    have hc₁ := hM₁ j s m hm
    have hc₂ := hM₂ j s m hm
    have hdot : P.a j s ⬝ᵥ (u • x₁ + v • x₂) = u * (P.a j s ⬝ᵥ x₁) + v * (P.a j s ⬝ᵥ x₂) := by
      rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    change P.a j s ⬝ᵥ (u • x₁ + v • x₂) - P.b j s ≤ m * (u * y₁ s + v * y₂ s)
    rw [hdot]
    have hb : (u + v) * P.b j s = P.b j s := by rw [huv, one_mul]
    nlinarith [mul_le_mul_of_nonneg_left hc₁ hu, mul_le_mul_of_nonneg_left hc₂ hv]
  · change ∑ s : S, (u * y₁ s + v * y₂ s) ≤ (P.p : ℝ)
    have hlin : (∑ s : S, (u * y₁ s + v * y₂ s)) = u * (∑ s : S, y₁ s) + v * (∑ s : S, y₂ s) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [hlin]
    have hp : (u + v) * (P.p : ℝ) = (P.p : ℝ) := by rw [huv, one_mul]
    nlinarith [mul_le_mul_of_nonneg_left hsum₁ hu, mul_le_mul_of_nonneg_left hsum₂ hv]
  · intro s
    exact convex_Icc (0 : ℝ) 1 (hy₁ s) (hy₂ s) hu hv huv

/-- Compactness of `relMIPSetWithCuts` when `P.X` is compact and `V` is closed. -/
theorem isCompact_relMIPSetWithCuts (P : SAAMIPProblem ι J S) {V : Set (ι → ℝ)}
    (hX : IsCompact P.X) (hV : IsClosed V) (M : J → S → WithTop ℝ) :
    IsCompact (P.relMIPSetWithCuts V M) := by
  let K : Set ((ι → ℝ) × (S → ℝ)) := P.X ×ˢ Set.pi Set.univ (fun _ : S ↦ Set.Icc (0 : ℝ) 1)
  have hK : IsCompact K := hX.prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  refine hK.of_isClosed_subset ?_ ?_
  · have hEq : P.relMIPSetWithCuts V M =
        {xy : (ι → ℝ) × (S → ℝ) | xy.1 ∈ P.X} ∩
        {xy | xy.1 ∈ V} ∩
        (⋂ (j : J) (s : S) (m : ℝ) (_ : M j s = (m : WithTop ℝ)),
          {xy | P.a j s ⬝ᵥ xy.1 - P.b j s ≤ m * xy.2 s}) ∩
        {xy | ∑ s : S, xy.2 s ≤ (P.p : ℝ)} ∩
        (⋂ s : S, {xy | xy.2 s ∈ Set.Icc (0 : ℝ) 1}) := by
      ext ⟨x, y⟩
      simp [mem_relMIPSetWithCuts_iff, isRelMIPFeasibleWithCuts_iff, and_assoc]
    rw [hEq]
    refine (((((hX.isClosed.preimage continuous_fst).inter (hV.preimage continuous_fst)).inter
      ?_).inter ?_).inter ?_)
    · refine isClosed_iInter fun j ↦ isClosed_iInter fun s ↦ isClosed_iInter fun m ↦
        isClosed_iInter fun _ ↦ isClosed_le ?_ ?_
      · exact ((continuous_dotProduct_const_left' (P.a j s)).comp continuous_fst).sub
          continuous_const
      · exact continuous_const.mul ((continuous_apply s).comp continuous_snd)
    · refine isClosed_le ?_ continuous_const; fun_prop
    · exact isClosed_iInter fun s ↦
        isClosed_Icc.preimage ((continuous_apply s).comp continuous_snd)
  · rintro ⟨x, y⟩ hxy
    rw [mem_relMIPSetWithCuts_iff, isRelMIPFeasibleWithCuts_iff] at hxy
    exact ⟨hxy.1, fun s _ ↦ hxy.2.2.2.2 s⟩

private lemma bddAbove_rowObjective_image (P : SAAMIPProblem ι J S) (hX : IsCompact P.X)
    (V : Set (ι → ℝ)) (M : J → S → WithTop ℝ) (j : J) (s : S) :
    BddAbove ((fun xy : (ι → ℝ) × (S → ℝ) ↦ P.a j s ⬝ᵥ xy.1 - P.b j s) ''
      P.relMIPSetWithCuts V M) := by
  have hsub : ((fun xy : (ι → ℝ) × (S → ℝ) ↦ P.a j s ⬝ᵥ xy.1 - P.b j s) ''
      P.relMIPSetWithCuts V M) ⊆ (fun x : ι → ℝ ↦ P.a j s ⬝ᵥ x - P.b j s) '' P.X := by
    rintro _ ⟨⟨x, y⟩, hxy, rfl⟩
    exact ⟨x, ((mem_relMIPSetWithCuts_iff P V M (x, y)).mp hxy).1, rfl⟩
  have hcont : Continuous (fun x : ι → ℝ ↦ P.a j s ⬝ᵥ x - P.b j s) :=
    (continuous_dotProduct_const_left' (P.a j s)).sub continuous_const
  exact (hX.image hcont).bddAbove.mono hsub

/-- Every MIP-feasible pair `(x, y)` for real Big-$M$ constants `M₀` belongs to the LP relaxation
with lifted constants `fun j s ↦ (M₀ j s : WithTop ℝ)` whenever `x ∈ V`. -/
theorem IsMIPFeasible.mem_relMIPSetWithCuts_coe {P : SAAMIPProblem ι J S} {M₀ : J → S → ℝ}
    {x : ι → ℝ} {y : S → ℝ} (h : P.IsMIPFeasible M₀ x y) {V : Set (ι → ℝ)} (hxV : x ∈ V) :
    (x, y) ∈ P.relMIPSetWithCuts V (fun j s ↦ (M₀ j s : WithTop ℝ)) := by
  rw [isMIPFeasible_iff] at h
  rcases h with ⟨hx, hM₀, hsum, hbin⟩
  rw [mem_relMIPSetWithCuts_iff, isRelMIPFeasibleWithCuts_iff]
  refine ⟨hx, hxV, ?_, hsum, fun s ↦ (hbin s).mem_Icc⟩
  intro j s m hm
  dsimp only
  have hm_eq : M₀ j s = m := WithTop.coe_inj.mp hm
  subst hm_eq
  have hineq := hM₀ j s
  linarith

end LPRelaxation

/-! ### Algorithm 1: Iterative Coefficient Strengthening and Monotonicity -/

section IterativeStrengthening
variable {ι J S : Type*} [Fintype ι] [Fintype S]

/-- Single-step LP maximization value `\eqref{RelMIP}` for row `j` and scenario `s` over
`P.relMIPSetWithCuts V M`. -/
noncomputable def tightenStepWithCuts (P : SAAMIPProblem ι J S) (V : Set (ι → ℝ))
    (M : J → S → WithTop ℝ) (j : J) (s : S) : ℝ :=
  sSup ((fun xy : (ι → ℝ) × (S → ℝ) ↦ P.a j s ⬝ᵥ xy.1 - P.b j s) '' P.relMIPSetWithCuts V M)

theorem tightenStepWithCuts_def (P : SAAMIPProblem ι J S) (V : Set (ι → ℝ)) :
    P.tightenStepWithCuts V = fun M j s ↦
      sSup ((fun xy : (ι → ℝ) × (S → ℝ) ↦ P.a j s ⬝ᵥ xy.1 - P.b j s) ''
        P.relMIPSetWithCuts V M) := by rfl

theorem tightenStepWithCuts_apply (P : SAAMIPProblem ι J S) (V : Set (ι → ℝ))
    (M : J → S → WithTop ℝ) (j : J) (s : S) :
    P.tightenStepWithCuts V M j s =
      sSup ((fun xy : (ι → ℝ) × (S → ℝ) ↦ P.a j s ⬝ᵥ xy.1 - P.b j s) ''
        P.relMIPSetWithCuts V M) := by rfl

/-- Single-step LP maximization value `\eqref{RelMIP}` without external cuts. -/
noncomputable def tightenStep (P : SAAMIPProblem ι J S) (M : J → S → WithTop ℝ)
    (j : J) (s : S) : ℝ :=
  sSup ((fun xy : (ι → ℝ) × (S → ℝ) ↦ P.a j s ⬝ᵥ xy.1 - P.b j s) '' P.relMIPSet M)

theorem tightenStep_def (P : SAAMIPProblem ι J S) :
    P.tightenStep = fun M j s ↦
      sSup ((fun xy : (ι → ℝ) × (S → ℝ) ↦ P.a j s ⬝ᵥ xy.1 - P.b j s) ''
        P.relMIPSet M) := by rfl

theorem tightenStep_apply (P : SAAMIPProblem ι J S) (M : J → S → WithTop ℝ) (j : J) (s : S) :
    P.tightenStep M j s =
      sSup ((fun xy : (ι → ℝ) × (S → ℝ) ↦ P.a j s ⬝ᵥ xy.1 - P.b j s) ''
        P.relMIPSet M) := by rfl

theorem tightenStepWithCuts_univ (P : SAAMIPProblem ι J S) (M : J → S → WithTop ℝ)
    (j : J) (s : S) :
    P.tightenStepWithCuts Set.univ M j s = P.tightenStep M j s := by
  rw [tightenStepWithCuts_apply, tightenStep_apply, P.relMIPSetWithCuts_univ M]

theorem le_tightenStepWithCuts (P : SAAMIPProblem ι J S) (hX : IsCompact P.X)
    {V : Set (ι → ℝ)} {M : J → S → WithTop ℝ} {xy : (ι → ℝ) × (S → ℝ)}
    (hxy : xy ∈ P.relMIPSetWithCuts V M) (j : J) (s : S) :
    P.a j s ⬝ᵥ xy.1 - P.b j s ≤ P.tightenStepWithCuts V M j s :=
  le_csSup (P.bddAbove_rowObjective_image hX V M j s) ⟨xy, hxy, rfl⟩

/-- Attainment of the Step-2 maximum `\eqref{RelMIP}` when `P.X` is compact, `V` is closed, and
`P.relMIPSetWithCuts V M` is nonempty. -/
theorem exists_mem_eq_tightenStepWithCuts (P : SAAMIPProblem ι J S) (hX : IsCompact P.X)
    {V : Set (ι → ℝ)} (hV : IsClosed V) {M : J → S → WithTop ℝ}
    (hne : (P.relMIPSetWithCuts V M).Nonempty) (j : J) (s : S) :
    ∃ xy ∈ P.relMIPSetWithCuts V M,
      P.a j s ⬝ᵥ xy.1 - P.b j s = P.tightenStepWithCuts V M j s := by
  rw [tightenStepWithCuts_apply]
  have hcont : Continuous (fun xy : (ι → ℝ) × (S → ℝ) ↦ P.a j s ⬝ᵥ xy.1 - P.b j s) :=
    ((continuous_dotProduct_const_left' (P.a j s)).comp continuous_fst).sub continuous_const
  exact ((P.isCompact_relMIPSetWithCuts hX hV M).image hcont).sSup_mem (hne.image _)

/-- Iterated extended Big-$M$ sequence `M^k_{js}` generated by Algorithm 1 with cut set `V`:
`M^0_{js} = ⊤`, and at step `k + 1`, negative values `M^k_{js} < 0` are frozen while nonnegative
or infinite values are updated via `tightenStepWithCuts`. -/
noncomputable def iteratedBigMWithCuts (P : SAAMIPProblem ι J S) (V : Set (ι → ℝ)) :
    ℕ → J → S → WithTop ℝ
  | 0 => fun _ _ ↦ ⊤
  | k + 1 => fun j s ↦
      WithTop.recTopCoe (P.tightenStepWithCuts V (P.iteratedBigMWithCuts V k) j s : WithTop ℝ)
        (fun m : ℝ ↦ if m < 0 then (m : WithTop ℝ)
          else (P.tightenStepWithCuts V (P.iteratedBigMWithCuts V k) j s : WithTop ℝ))
        (P.iteratedBigMWithCuts V k j s)

@[simp, grind =]
theorem iteratedBigMWithCuts_zero (P : SAAMIPProblem ι J S) (V : Set (ι → ℝ)) :
    P.iteratedBigMWithCuts V 0 = fun _ _ ↦ (⊤ : WithTop ℝ) := by rfl

theorem iteratedBigMWithCuts_succ (P : SAAMIPProblem ι J S) (V : Set (ι → ℝ))
    (k : ℕ) (j : J) (s : S) :
    P.iteratedBigMWithCuts V (k + 1) j s =
      WithTop.recTopCoe (P.tightenStepWithCuts V (P.iteratedBigMWithCuts V k) j s : WithTop ℝ)
        (fun m : ℝ ↦ if m < 0 then (m : WithTop ℝ)
          else (P.tightenStepWithCuts V (P.iteratedBigMWithCuts V k) j s : WithTop ℝ))
        (P.iteratedBigMWithCuts V k j s) := by rfl

theorem iteratedBigMWithCuts_succ_of_eq_top (P : SAAMIPProblem ι J S) (V : Set (ι → ℝ))
    {k : ℕ} {j : J} {s : S} (h : P.iteratedBigMWithCuts V k j s = ⊤) :
    P.iteratedBigMWithCuts V (k + 1) j s =
      (P.tightenStepWithCuts V (P.iteratedBigMWithCuts V k) j s : WithTop ℝ) := by
  rw [iteratedBigMWithCuts_succ, h, WithTop.recTopCoe_top]

theorem iteratedBigMWithCuts_succ_of_eq_coe (P : SAAMIPProblem ι J S) (V : Set (ι → ℝ))
    {k : ℕ} {j : J} {s : S} {m : ℝ} (h : P.iteratedBigMWithCuts V k j s = (m : WithTop ℝ)) :
    P.iteratedBigMWithCuts V (k + 1) j s =
      if m < 0 then (m : WithTop ℝ)
      else (P.tightenStepWithCuts V (P.iteratedBigMWithCuts V k) j s : WithTop ℝ) := by
  rw [iteratedBigMWithCuts_succ, h, WithTop.recTopCoe_coe]

/-- Iterated extended Big-$M$ sequence `M^k_{js}` of Algorithm 1
(`Iterative Coefficient Strengthening`, `\ref{alg:IterativeCoefStreng}`): `M^0_{js} = ∞`,
and at step `k + 1`, negative values `M^k_{js} < 0` are frozen while nonnegative or infinite
values are updated via `tightenStep`. -/
noncomputable def iteratedBigM (P : SAAMIPProblem ι J S) : ℕ → J → S → WithTop ℝ
  | 0 => fun _ _ ↦ ⊤
  | k + 1 => fun j s ↦
      WithTop.recTopCoe (P.tightenStep (P.iteratedBigM k) j s : WithTop ℝ)
        (fun m : ℝ ↦ if m < 0 then (m : WithTop ℝ)
          else (P.tightenStep (P.iteratedBigM k) j s : WithTop ℝ))
        (P.iteratedBigM k j s)

@[simp, grind =]
theorem iteratedBigM_zero (P : SAAMIPProblem ι J S) :
    P.iteratedBigM 0 = fun _ _ ↦ (⊤ : WithTop ℝ) := by rfl

theorem iteratedBigM_succ (P : SAAMIPProblem ι J S) (k : ℕ) (j : J) (s : S) :
    P.iteratedBigM (k + 1) j s =
      WithTop.recTopCoe (P.tightenStep (P.iteratedBigM k) j s : WithTop ℝ)
        (fun m : ℝ ↦ if m < 0 then (m : WithTop ℝ)
          else (P.tightenStep (P.iteratedBigM k) j s : WithTop ℝ))
        (P.iteratedBigM k j s) := by rfl

theorem iteratedBigMWithCuts_univ (P : SAAMIPProblem ι J S) (k : ℕ) :
    P.iteratedBigMWithCuts Set.univ k = P.iteratedBigM k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      ext j s
      rw [iteratedBigMWithCuts_succ, iteratedBigM_succ, ih,
        P.tightenStepWithCuts_univ (P.iteratedBigM k) j s]

/-- Real-valued tuned Big-$M$ output `M^κ_{js}` of Algorithm 1 after `κ ≥ 1` iterations with cut
set `V` (defaulting to `0` at `κ = 0`). -/
noncomputable def tunedBigMWithCuts (P : SAAMIPProblem ι J S) (V : Set (ι → ℝ))
    (κ : ℕ) (j : J) (s : S) : ℝ := (P.iteratedBigMWithCuts V κ j s).untopD 0

theorem tunedBigMWithCuts_def (P : SAAMIPProblem ι J S) (V : Set (ι → ℝ)) :
    P.tunedBigMWithCuts V = fun κ j s ↦ (P.iteratedBigMWithCuts V κ j s).untopD 0 := by rfl

theorem tunedBigMWithCuts_apply (P : SAAMIPProblem ι J S) (V : Set (ι → ℝ))
    (κ : ℕ) (j : J) (s : S) :
    P.tunedBigMWithCuts V κ j s = (P.iteratedBigMWithCuts V κ j s).untopD 0 := by rfl

/-- Real-valued tuned Big-$M$ output `M^κ_{js}` of Algorithm 1 after `κ ≥ 1` iterations without
external cuts (defaulting to `0` at `κ = 0`). -/
noncomputable def tunedBigM (P : SAAMIPProblem ι J S) (κ : ℕ) (j : J) (s : S) : ℝ :=
  (P.iteratedBigM κ j s).untopD 0

theorem tunedBigM_def (P : SAAMIPProblem ι J S) :
    P.tunedBigM = fun κ j s ↦ (P.iteratedBigM κ j s).untopD 0 := by rfl

theorem tunedBigM_apply (P : SAAMIPProblem ι J S) (κ : ℕ) (j : J) (s : S) :
    P.tunedBigM κ j s = (P.iteratedBigM κ j s).untopD 0 := by rfl

theorem tunedBigMWithCuts_univ (P : SAAMIPProblem ι J S) (κ : ℕ) (j : J) (s : S) :
    P.tunedBigMWithCuts Set.univ κ j s = P.tunedBigM κ j s := by
  rw [tunedBigMWithCuts_apply, tunedBigM_apply, P.iteratedBigMWithCuts_univ κ]

theorem iteratedBigMWithCuts_ne_top (P : SAAMIPProblem ι J S) (V : Set (ι → ℝ))
    {κ : ℕ} (hκ : 1 ≤ κ) (j : J) (s : S) :
    P.iteratedBigMWithCuts V κ j s ≠ ⊤ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hκ
  cases hm : P.iteratedBigMWithCuts V k j s with
  | top => rw [P.iteratedBigMWithCuts_succ_of_eq_top V hm]; exact WithTop.coe_ne_top
  | coe m =>
      rw [P.iteratedBigMWithCuts_succ_of_eq_coe V hm]; split_ifs <;> exact WithTop.coe_ne_top

@[simp]
theorem coe_tunedBigMWithCuts (P : SAAMIPProblem ι J S) (V : Set (ι → ℝ))
    {κ : ℕ} (hκ : 1 ≤ κ) (j : J) (s : S) :
    (P.tunedBigMWithCuts V κ j s : WithTop ℝ) = P.iteratedBigMWithCuts V κ j s := by
  rw [tunedBigMWithCuts_apply]
  cases hm : P.iteratedBigMWithCuts V κ j s with
  | top => exact absurd hm (P.iteratedBigMWithCuts_ne_top V hκ j s)
  | coe _ => rfl

@[simp]
theorem coe_tunedBigM (P : SAAMIPProblem ι J S) {κ : ℕ} (hκ : 1 ≤ κ) (j : J) (s : S) :
    (P.tunedBigM κ j s : WithTop ℝ) = P.iteratedBigM κ j s := by
  rw [← P.tunedBigMWithCuts_univ κ j s, ← P.iteratedBigMWithCuts_univ κ]
  exact P.coe_tunedBigMWithCuts Set.univ hκ j s

@[simp]
theorem tunedBigMWithCuts_one (P : SAAMIPProblem ι J S) (V : Set (ι → ℝ)) (j : J) (s : S) :
    P.tunedBigMWithCuts V 1 j s = P.tightenStepWithCuts V (fun _ _ ↦ ⊤) j s := by
  rw [tunedBigMWithCuts_apply, P.iteratedBigMWithCuts_succ_of_eq_top V (by simp)]; rfl

@[simp]
theorem tunedBigM_one (P : SAAMIPProblem ι J S) (j : J) (s : S) :
    P.tunedBigM 1 j s = P.tightenStep (fun _ _ ↦ ⊤) j s := by
  rw [← P.tunedBigMWithCuts_univ, P.tunedBigMWithCuts_one, P.tightenStepWithCuts_univ]

theorem tunedBigMWithCuts_succ (P : SAAMIPProblem ι J S) (V : Set (ι → ℝ))
    {k : ℕ} (hk : 1 ≤ k) (j : J) (s : S) :
    P.tunedBigMWithCuts V (k + 1) j s =
      if P.tunedBigMWithCuts V k j s < 0 then P.tunedBigMWithCuts V k j s
      else P.tightenStepWithCuts V (P.iteratedBigMWithCuts V k) j s := by
  have hcoe := (P.coe_tunedBigMWithCuts V hk j s).symm
  rw [tunedBigMWithCuts_apply, P.iteratedBigMWithCuts_succ_of_eq_coe V hcoe]
  split_ifs <;> rfl

theorem tunedBigM_succ (P : SAAMIPProblem ι J S) {k : ℕ} (hk : 1 ≤ k) (j : J) (s : S) :
    P.tunedBigM (k + 1) j s =
      if P.tunedBigM k j s < 0 then P.tunedBigM k j s
      else P.tightenStep (P.iteratedBigM k) j s := by
  rw [← P.tunedBigMWithCuts_univ, P.tunedBigMWithCuts_succ Set.univ hk j s,
    P.tunedBigMWithCuts_univ, P.iteratedBigMWithCuts_univ, P.tightenStepWithCuts_univ]

private lemma exists_lt_tunedBigMWithCuts_eq_tightenStepWithCuts (P : SAAMIPProblem ι J S)
    (V : Set (ι → ℝ)) {κ : ℕ} (hκ : 1 ≤ κ) (j : J) (s : S) :
    ∃ k₀ < κ, P.tunedBigMWithCuts V κ j s =
      P.tightenStepWithCuts V (P.iteratedBigMWithCuts V k₀) j s := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hκ
  induction d with
  | zero => exact ⟨0, Nat.zero_lt_one, P.tunedBigMWithCuts_one V j s⟩
  | succ d ih =>
      have hk : 1 ≤ 1 + d := Nat.le_add_right 1 d
      rw [show 1 + (d + 1) = (1 + d) + 1 by omega, P.tunedBigMWithCuts_succ V hk j s]
      split_ifs with hneg
      · obtain ⟨k₀, hk₀, heq⟩ := ih hk
        exact ⟨k₀, by omega, heq⟩
      · exact ⟨1 + d, by omega, rfl⟩

/-- Stepwise monotonicity of Algorithm 1 (`arXiv.tex`, line 226): at iteration `k`, every Big-$M$
coefficient decreases or remains equal when `P.relMIPSetWithCuts V (P.iteratedBigMWithCuts V k)`
is nonempty. -/
theorem iteratedBigMWithCuts_antitone_step (P : SAAMIPProblem ι J S) (V : Set (ι → ℝ))
    {k : ℕ} (hne : (P.relMIPSetWithCuts V (P.iteratedBigMWithCuts V k)).Nonempty)
    (j : J) (s : S) :
    P.iteratedBigMWithCuts V (k + 1) j s ≤ P.iteratedBigMWithCuts V k j s := by
  cases hm : P.iteratedBigMWithCuts V k j s with
  | top => exact le_top
  | coe m =>
      rw [P.iteratedBigMWithCuts_succ_of_eq_coe V hm]
      split_ifs with hneg
      · exact le_rfl
      · rw [WithTop.coe_le_coe, tightenStepWithCuts_apply]
        have hm0 : 0 ≤ m := not_lt.mp hneg
        refine csSup_le (hne.image _) ?_
        rintro _ ⟨⟨x, y⟩, hxy, rfl⟩
        rw [mem_relMIPSetWithCuts_iff, isRelMIPFeasibleWithCuts_iff] at hxy
        have hc := hxy.2.2.1 j s m hm
        have hy1 : y s ≤ 1 := (hxy.2.2.2.2 s).2
        dsimp only at hc ⊢; nlinarith

/-- Stepwise tightening of the LP relaxation feasible sets (`arXiv.tex`, line 226): the relaxation
feasible set at step `k + 1` is always contained in that at step `k`. -/
theorem relMIPSetWithCuts_iteratedBigMWithCuts_subset_step (P : SAAMIPProblem ι J S)
    (V : Set (ι → ℝ)) (k : ℕ) :
    P.relMIPSetWithCuts V (P.iteratedBigMWithCuts V (k + 1)) ⊆
      P.relMIPSetWithCuts V (P.iteratedBigMWithCuts V k) := by
  rintro ⟨x, y⟩ hxy
  rw [mem_relMIPSetWithCuts_iff, isRelMIPFeasibleWithCuts_iff] at hxy ⊢
  rcases hxy with ⟨hx, hxV, hM, hsum, hy⟩
  refine ⟨hx, hxV, ?_, hsum, hy⟩
  intro j s m hm
  have hstep := P.iteratedBigMWithCuts_succ_of_eq_coe V hm
  split_ifs at hstep with hneg
  · exact hM j s m hstep
  · set m' := P.tightenStepWithCuts V (P.iteratedBigMWithCuts V k) j s
    have hc' : P.a j s ⬝ᵥ x - P.b j s ≤ m' * y s := hM j s m' hstep
    have hm'_le_m : m' ≤ m := by
      rcases (P.relMIPSetWithCuts V (P.iteratedBigMWithCuts V k)).eq_empty_or_nonempty
        with hemp | hne
      · have h0 : m' = 0 := by
          dsimp [m']; rw [tightenStepWithCuts_apply, hemp, Set.image_empty, Real.sSup_empty]
        linarith [not_lt.mp hneg]
      · have hle := P.iteratedBigMWithCuts_antitone_step V hne j s
        rw [hstep, hm, WithTop.coe_le_coe] at hle; exact hle
    exact hc'.trans (mul_le_mul_of_nonneg_right hm'_le_m (hy s).1)

/-- The LP relaxation feasible sets `k ↦ P.relMIPSetWithCuts V (P.iteratedBigMWithCuts V k)` are
antitone across all iterations `k : ℕ`. -/
theorem relMIPSetWithCuts_iteratedBigMWithCuts_antitone (P : SAAMIPProblem ι J S)
    (V : Set (ι → ℝ)) :
    Antitone (fun k ↦ P.relMIPSetWithCuts V (P.iteratedBigMWithCuts V k)) :=
  antitone_nat_of_succ_le (P.relMIPSetWithCuts_iteratedBigMWithCuts_subset_step V)

theorem relMIPSet_iteratedBigM_antitone (P : SAAMIPProblem ι J S) :
    Antitone (fun k ↦ P.relMIPSet (P.iteratedBigM k)) := by
  have h := P.relMIPSetWithCuts_iteratedBigMWithCuts_antitone Set.univ
  have heq : (fun k ↦ P.relMIPSetWithCuts Set.univ (P.iteratedBigMWithCuts Set.univ k)) =
      (fun k ↦ P.relMIPSet (P.iteratedBigM k)) := by
    funext k
    rw [P.iteratedBigMWithCuts_univ k, P.relMIPSetWithCuts_univ]
  exact heq ▸ h

/-- Multi-step monotonicity of `iteratedBigMWithCuts` for `k₁ ≤ k₂` when the step-`(k₂ - 1)` LP
relaxation is nonempty. -/
theorem iteratedBigMWithCuts_le_of_le (P : SAAMIPProblem ι J S) (V : Set (ι → ℝ))
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (hne : (P.relMIPSetWithCuts V (P.iteratedBigMWithCuts V (k₂ - 1))).Nonempty)
    (j : J) (s : S) :
    P.iteratedBigMWithCuts V k₂ j s ≤ P.iteratedBigMWithCuts V k₁ j s := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
      have hne_step : (P.relMIPSetWithCuts V (P.iteratedBigMWithCuts V (k₁ + d))).Nonempty := by
        refine hne.mono (P.relMIPSetWithCuts_iteratedBigMWithCuts_antitone V ?_)
        omega
      have hne_prev :
          (P.relMIPSetWithCuts V (P.iteratedBigMWithCuts V (k₁ + d - 1))).Nonempty := by
        refine hne.mono (P.relMIPSetWithCuts_iteratedBigMWithCuts_antitone V ?_)
        omega
      calc
        P.iteratedBigMWithCuts V (k₁ + (d + 1)) j s
          = P.iteratedBigMWithCuts V ((k₁ + d) + 1) j s := by rw [Nat.add_assoc]
        _ ≤ P.iteratedBigMWithCuts V (k₁ + d) j s :=
            P.iteratedBigMWithCuts_antitone_step V hne_step j s
        _ ≤ P.iteratedBigMWithCuts V k₁ j s := ih (Nat.le_add_right k₁ d) hne_prev

theorem tunedBigMWithCuts_le_of_le (P : SAAMIPProblem ι J S) (V : Set (ι → ℝ))
    {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk : k₁ ≤ k₂)
    (hne : (P.relMIPSetWithCuts V (P.iteratedBigMWithCuts V (k₂ - 1))).Nonempty)
    (j : J) (s : S) :
    P.tunedBigMWithCuts V k₂ j s ≤ P.tunedBigMWithCuts V k₁ j s := by
  rw [← WithTop.coe_le_coe, P.coe_tunedBigMWithCuts V (hk₁.trans hk),
    P.coe_tunedBigMWithCuts V hk₁]
  exact P.iteratedBigMWithCuts_le_of_le V hk hne j s

private lemma rowObjective_le_tunedBigMWithCuts (P : SAAMIPProblem ι J S) (hX : IsCompact P.X)
    {V : Set (ι → ℝ)} {κ : ℕ} (hκ : 1 ≤ κ) {xy : (ι → ℝ) × (S → ℝ)}
    (hxy : xy ∈ P.relMIPSetWithCuts V (P.iteratedBigMWithCuts V (κ - 1)))
    (j : J) (s : S) :
    P.a j s ⬝ᵥ xy.1 - P.b j s ≤ P.tunedBigMWithCuts V κ j s := by
  obtain ⟨k₀, hk₀, heq⟩ := P.exists_lt_tunedBigMWithCuts_eq_tightenStepWithCuts V hκ j s
  rw [heq]
  have hxy₀ : xy ∈ P.relMIPSetWithCuts V (P.iteratedBigMWithCuts V k₀) :=
    P.relMIPSetWithCuts_iteratedBigMWithCuts_antitone V (by omega) hxy
  exact P.le_tightenStepWithCuts hX hxy₀ j s

end IterativeStrengthening

/-! ### Exactness of Tightening `T(κ)` -/

section TighteningExactness
variable {ι J S : Type*} [Fintype ι] [Fintype S]

/-- Every MIP-feasible pair `(x, y)` (under any real Big-$M$ matrix `M₀`) remains feasible in the
cut-strengthened LP relaxation `relMIPSetWithCuts` at every iteration `k : ℕ`, provided `P.X` is
compact and `V` is valid for `P.feasibleRegion`. -/
theorem IsMIPFeasible.mem_relMIPSetWithCuts_iteratedBigMWithCuts {P : SAAMIPProblem ι J S}
    {M₀ : J → S → ℝ} {x : ι → ℝ} {y : S → ℝ} (h : P.IsMIPFeasible M₀ x y)
    (hX : IsCompact P.X) {V : Set (ι → ℝ)} (hV : ∀ z ∈ P.feasibleRegion, z ∈ V) (k : ℕ) :
    (x, y) ∈ P.relMIPSetWithCuts V (P.iteratedBigMWithCuts V k) := by
  have hxF : x ∈ P.feasibleRegion :=
    P.mipProjX_subset_feasibleRegion M₀ ((P.mem_mipProjX_iff M₀ x).mpr ⟨y, h⟩)
  have hxV : x ∈ V := hV x hxF
  rcases (P.isMIPFeasible_iff M₀ x y).mp h with ⟨hxX, hM₀, hsum, hbin⟩
  induction k with
  | zero =>
      rw [mem_relMIPSetWithCuts_iff, isRelMIPFeasibleWithCuts_iff]
      refine ⟨hxX, hxV, ?_, hsum, fun s ↦ (hbin s).mem_Icc⟩
      intro j s m hm
      simp at hm
  | succ k ih =>
      rw [mem_relMIPSetWithCuts_iff, isRelMIPFeasibleWithCuts_iff]
      refine ⟨hxX, hxV, ?_, hsum, fun s ↦ (hbin s).mem_Icc⟩
      intro j s m hm
      dsimp only
      rcases (Optimization.isBinary_iff (y s)).mp (hbin s) with hy0 | hy1
      · have h0 := hM₀ j s
        rw [hy0, mul_zero, add_zero] at h0
        rw [hy0, mul_zero]
        linarith
      · rw [hy1, mul_one]
        cases hprev : P.iteratedBigMWithCuts V k j s with
        | top =>
            rw [P.iteratedBigMWithCuts_succ_of_eq_top V hprev, WithTop.coe_inj] at hm
            rw [← hm]
            exact P.le_tightenStepWithCuts hX ih j s
        | coe m_prev =>
            rw [P.iteratedBigMWithCuts_succ_of_eq_coe V hprev] at hm
            split_ifs at hm with hneg
            · rw [WithTop.coe_inj] at hm
              subst hm
              have hprev_ineq := ((P.mem_relMIPSetWithCuts_iff V _ (x, y)).mp ih).2.2.1 j s
                m_prev hprev
              dsimp only at hprev_ineq
              rw [hy1, mul_one] at hprev_ineq
              exact hprev_ineq
            · rw [WithTop.coe_inj] at hm
              rw [← hm]
              exact P.le_tightenStepWithCuts hX ih j s

/-- Every MIP-feasible pair `(x, y)` (under any `M₀`) remains MIP-feasible under the tuned Big-$M$
coefficients `P.tunedBigMWithCuts V κ` for all `κ ≥ 1` (even when `tunedBigMWithCuts ≤ 0`). -/
theorem IsMIPFeasible.tunedBigMWithCuts {P : SAAMIPProblem ι J S}
    {M₀ : J → S → ℝ} {x : ι → ℝ} {y : S → ℝ} (h : P.IsMIPFeasible M₀ x y)
    (hX : IsCompact P.X) {V : Set (ι → ℝ)} (hV : ∀ z ∈ P.feasibleRegion, z ∈ V)
    {κ : ℕ} (hκ : 1 ≤ κ) :
    P.IsMIPFeasible (P.tunedBigMWithCuts V κ) x y := by
  have hrel := h.mem_relMIPSetWithCuts_iteratedBigMWithCuts hX hV κ
  rw [mem_relMIPSetWithCuts_iff, isRelMIPFeasibleWithCuts_iff] at hrel
  rcases (P.isMIPFeasible_iff M₀ x y).mp h with ⟨hxX, _, hsum, hbin⟩
  rw [isMIPFeasible_iff]
  refine ⟨hxX, ?_, hsum, hbin⟩
  intro j s
  have hc := hrel.2.2.1 j s (P.tunedBigMWithCuts V κ j s)
    (P.coe_tunedBigMWithCuts V hκ j s).symm
  dsimp only at hc
  linarith

omit [Fintype S] in
private lemma exists_validBigM_of_isCompact (P : SAAMIPProblem ι J S) (hX : IsCompact P.X) :
    ∃ M₀ : J → S → ℝ, P.IsValidBigM M₀ := by
  refine ⟨fun j s ↦ sSup ((fun x : ι → ℝ ↦ P.a j s ⬝ᵥ x - P.b j s) '' P.X), ?_⟩
  rw [isValidBigM_iff]
  intro x hx j s
  exact le_csSup
    (hX.image ((continuous_dotProduct_const_left' (P.a j s)).sub continuous_const)).bddAbove
    ⟨x, hx, rfl⟩

/-- Exactness of Tightening `T(κ)` with valid cuts (`arXiv.tex`, line 226): for every `κ ≥ 1`,
solving the Big-$M$ MIP with `P.tunedBigMWithCuts V κ` recovers the exact `x`-feasible region
`P.feasibleRegion` (even when some tuned Big-$M$ coefficients are zero or negative). -/
theorem mipProjX_tunedBigMWithCuts_eq_feasibleRegion (P : SAAMIPProblem ι J S)
    (hX : IsCompact P.X) {V : Set (ι → ℝ)} (hV : ∀ x ∈ P.feasibleRegion, x ∈ V)
    {κ : ℕ} (hκ : 1 ≤ κ) :
    P.mipProjX (P.tunedBigMWithCuts V κ) = P.feasibleRegion := by
  apply Set.Subset.antisymm (P.mipProjX_subset_feasibleRegion _)
  intro x hxF
  obtain ⟨M₀, hM₀⟩ := P.exists_validBigM_of_isCompact hX
  have hxM₀ : x ∈ P.mipProjX M₀ := by
    rw [P.mipProjX_eq_feasibleRegion hM₀]
    exact hxF
  rcases (P.mem_mipProjX_iff M₀ x).mp hxM₀ with ⟨y, hy⟩
  exact (P.mem_mipProjX_iff _ x).mpr ⟨y, hy.tunedBigMWithCuts hX hV hκ⟩

/-- Exactness of Tightening `T(κ)` (`arXiv.tex`, line 226): without external cuts, for `κ ≥ 1`,
`P.mipProjX (P.tunedBigM κ) = P.feasibleRegion`. -/
theorem mipProjX_tunedBigM_eq_feasibleRegion (P : SAAMIPProblem ι J S)
    (hX : IsCompact P.X) {κ : ℕ} (hκ : 1 ≤ κ) :
    P.mipProjX (P.tunedBigM κ) = P.feasibleRegion := by
  have heq : P.tunedBigMWithCuts Set.univ κ = P.tunedBigM κ := by
    funext j s
    exact P.tunedBigMWithCuts_univ κ j s
  rw [← heq]
  exact P.mipProjX_tunedBigMWithCuts_eq_feasibleRegion hX (fun _ _ ↦ Set.mem_univ _) hκ

/-- Optimal objective preservation under Tightening `T(κ)` with valid cuts. -/
theorem sInf_image_mipProjX_tunedBigMWithCuts (P : SAAMIPProblem ι J S)
    (hX : IsCompact P.X) {V : Set (ι → ℝ)} (hV : ∀ x ∈ P.feasibleRegion, x ∈ V)
    {κ : ℕ} (hκ : 1 ≤ κ) :
    sInf (P.f '' P.mipProjX (P.tunedBigMWithCuts V κ)) = sInf (P.f '' P.feasibleRegion) := by
  rw [P.mipProjX_tunedBigMWithCuts_eq_feasibleRegion hX hV hκ]

/-- Optimal objective preservation under Tightening `T(κ)` without external cuts. -/
theorem sInf_image_mipProjX_tunedBigM (P : SAAMIPProblem ι J S)
    (hX : IsCompact P.X) {κ : ℕ} (hκ : 1 ≤ κ) :
    sInf (P.f '' P.mipProjX (P.tunedBigM κ)) = sInf (P.f '' P.feasibleRegion) := by
  rw [P.mipProjX_tunedBigM_eq_feasibleRegion hX hκ]

end TighteningExactness

/-! ### Screening `TS(κ)` and Accelerated Iterative Coefficient Strengthening -/

section ScreeningAndAcceleration
variable {ι J S : Type*} [Fintype ι] [Fintype S]

/-- Screened MIP feasibility with valid-cut set `V` and active constraint set `active ⊆ J × S`,
enforcing `a_{js} ⬝ᵥ x ≤ b_{js} + M_{js} y_s` only for `(j, s) ∈ active`. -/
def IsScreenedMIPFeasibleWithCuts (P : SAAMIPProblem ι J S) (V : Set (ι → ℝ))
    (M : J → S → ℝ) (active : Set (J × S)) (x : ι → ℝ) (y : S → ℝ) : Prop :=
  x ∈ P.X ∧ x ∈ V ∧
    (∀ j s, (j, s) ∈ active → P.a j s ⬝ᵥ x ≤ P.b j s + M j s * y s) ∧
    (∑ s : S, y s ≤ (P.p : ℝ)) ∧ (∀ s : S, Optimization.IsBinary (y s))

theorem isScreenedMIPFeasibleWithCuts_def (P : SAAMIPProblem ι J S) (V : Set (ι → ℝ))
    (M : J → S → ℝ) (active : Set (J × S)) :
    P.IsScreenedMIPFeasibleWithCuts V M active = fun x y ↦
      x ∈ P.X ∧ x ∈ V ∧
        (∀ j s, (j, s) ∈ active → P.a j s ⬝ᵥ x ≤ P.b j s + M j s * y s) ∧
        (∑ s : S, y s ≤ (P.p : ℝ)) ∧ (∀ s : S, Optimization.IsBinary (y s)) := by rfl

@[simp, grind =]
theorem isScreenedMIPFeasibleWithCuts_iff (P : SAAMIPProblem ι J S) (V : Set (ι → ℝ))
    (M : J → S → ℝ) (active : Set (J × S)) (x : ι → ℝ) (y : S → ℝ) :
    P.IsScreenedMIPFeasibleWithCuts V M active x y ↔
      x ∈ P.X ∧ x ∈ V ∧
        (∀ j s, (j, s) ∈ active → P.a j s ⬝ᵥ x ≤ P.b j s + M j s * y s) ∧
        (∑ s : S, y s ≤ (P.p : ℝ)) ∧ (∀ s : S, Optimization.IsBinary (y s)) := by rfl

/-- Screened MIP feasibility without external cuts. -/
def IsScreenedMIPFeasible (P : SAAMIPProblem ι J S) (M : J → S → ℝ)
    (active : Set (J × S)) (x : ι → ℝ) (y : S → ℝ) : Prop :=
  x ∈ P.X ∧
    (∀ j s, (j, s) ∈ active → P.a j s ⬝ᵥ x ≤ P.b j s + M j s * y s) ∧
    (∑ s : S, y s ≤ (P.p : ℝ)) ∧ (∀ s : S, Optimization.IsBinary (y s))

theorem isScreenedMIPFeasible_def (P : SAAMIPProblem ι J S) (M : J → S → ℝ)
    (active : Set (J × S)) :
    P.IsScreenedMIPFeasible M active = fun x y ↦
      x ∈ P.X ∧
        (∀ j s, (j, s) ∈ active → P.a j s ⬝ᵥ x ≤ P.b j s + M j s * y s) ∧
        (∑ s : S, y s ≤ (P.p : ℝ)) ∧ (∀ s : S, Optimization.IsBinary (y s)) := by rfl

@[simp, grind =]
theorem isScreenedMIPFeasible_iff (P : SAAMIPProblem ι J S) (M : J → S → ℝ)
    (active : Set (J × S)) (x : ι → ℝ) (y : S → ℝ) :
    P.IsScreenedMIPFeasible M active x y ↔
      x ∈ P.X ∧
        (∀ j s, (j, s) ∈ active → P.a j s ⬝ᵥ x ≤ P.b j s + M j s * y s) ∧
        (∑ s : S, y s ≤ (P.p : ℝ)) ∧ (∀ s : S, Optimization.IsBinary (y s)) := by rfl

theorem isScreenedMIPFeasibleWithCuts_univ (P : SAAMIPProblem ι J S) (M : J → S → ℝ)
    (active : Set (J × S)) (x : ι → ℝ) (y : S → ℝ) :
    P.IsScreenedMIPFeasibleWithCuts Set.univ M active x y ↔
      P.IsScreenedMIPFeasible M active x y := by
  simp [IsScreenedMIPFeasibleWithCuts, IsScreenedMIPFeasible]

/-- Projection onto `x` of the cut-strengthened screened MIP feasible set. -/
def screenedMIPProjXWithCuts (P : SAAMIPProblem ι J S) (V : Set (ι → ℝ))
    (M : J → S → ℝ) (active : Set (J × S)) : Set (ι → ℝ) :=
  {x : ι → ℝ | ∃ y : S → ℝ, P.IsScreenedMIPFeasibleWithCuts V M active x y}

theorem screenedMIPProjXWithCuts_def (P : SAAMIPProblem ι J S) (V : Set (ι → ℝ)) :
    P.screenedMIPProjXWithCuts V = fun M active ↦
      {x : ι → ℝ | ∃ y : S → ℝ, P.IsScreenedMIPFeasibleWithCuts V M active x y} := by rfl

@[simp, grind =]
theorem mem_screenedMIPProjXWithCuts_iff (P : SAAMIPProblem ι J S) (V : Set (ι → ℝ))
    (M : J → S → ℝ) (active : Set (J × S)) (x : ι → ℝ) :
    x ∈ P.screenedMIPProjXWithCuts V M active ↔
      ∃ y : S → ℝ, P.IsScreenedMIPFeasibleWithCuts V M active x y := by rfl

/-- Projection onto `x` of the screened MIP feasible set without external cuts. -/
def screenedMIPProjX (P : SAAMIPProblem ι J S) (M : J → S → ℝ)
    (active : Set (J × S)) : Set (ι → ℝ) :=
  {x : ι → ℝ | ∃ y : S → ℝ, P.IsScreenedMIPFeasible M active x y}

theorem screenedMIPProjX_def (P : SAAMIPProblem ι J S) :
    P.screenedMIPProjX = fun M active ↦
      {x : ι → ℝ | ∃ y : S → ℝ, P.IsScreenedMIPFeasible M active x y} := by rfl

@[simp, grind =]
theorem mem_screenedMIPProjX_iff (P : SAAMIPProblem ι J S) (M : J → S → ℝ)
    (active : Set (J × S)) (x : ι → ℝ) :
    x ∈ P.screenedMIPProjX M active ↔ ∃ y : S → ℝ, P.IsScreenedMIPFeasible M active x y := by
  rfl

theorem screenedMIPProjXWithCuts_univ (P : SAAMIPProblem ι J S) (M : J → S → ℝ)
    (active : Set (J × S)) :
    P.screenedMIPProjXWithCuts Set.univ M active = P.screenedMIPProjX M active := by
  ext x
  simp [mem_screenedMIPProjXWithCuts_iff, mem_screenedMIPProjX_iff]

theorem IsMIPFeasible.isScreenedMIPFeasibleWithCuts {P : SAAMIPProblem ι J S}
    {M : J → S → ℝ} {x : ι → ℝ} {y : S → ℝ} (h : P.IsMIPFeasible M x y)
    {V : Set (ι → ℝ)} (hxV : x ∈ V) (active : Set (J × S)) :
    P.IsScreenedMIPFeasibleWithCuts V M active x y := by
  rcases (P.isMIPFeasible_iff M x y).mp h with ⟨hx, hM, hsum, hbin⟩
  exact (P.isScreenedMIPFeasibleWithCuts_iff V M active x y).mpr
    ⟨hx, hxV, fun j s _ ↦ hM j s, hsum, hbin⟩

/-- Unconditional exactness of `TS(1)` under the weak screening rule `M^1_{js} ≤ 0`
(`active = {p | 0 < M^1_{p.1, p.2}}`, `arXiv.tex`, lines 228–229): at the first iteration `κ = 1`,
every `(x, 0)` with `x ∈ P.X ∩ V` lies in the initial `M^0 = ∞` relaxation, so `M^1_{js} ≤ 0`
genuinely implies `a_{js} ⬝ᵥ x ≤ b_{js}` across all `x ∈ P.X ∩ V`. -/
theorem screenedMIPProjXWithCuts_weak_one_eq_feasibleRegion (P : SAAMIPProblem ι J S)
    (hX : IsCompact P.X) {V : Set (ι → ℝ)} (hV : ∀ x ∈ P.feasibleRegion, x ∈ V) :
    P.screenedMIPProjXWithCuts V (P.tunedBigMWithCuts V 1)
        {p : J × S | 0 < P.tunedBigMWithCuts V 1 p.1 p.2} =
      P.feasibleRegion := by
  apply Set.Subset.antisymm
  · intro x hxS
    rcases (P.mem_screenedMIPProjXWithCuts_iff _ _ _ x).mp hxS with ⟨y, hyS⟩
    rcases (P.isScreenedMIPFeasibleWithCuts_iff _ _ _ x y).mp hyS with
      ⟨hxX, hxV, hact, hsum, hbin⟩
    have hx0_mem : (x, fun _ : S ↦ (0 : ℝ)) ∈
        P.relMIPSetWithCuts V (P.iteratedBigMWithCuts V 0) := by
      rw [mem_relMIPSetWithCuts_iff, isRelMIPFeasibleWithCuts_iff]
      refine ⟨hxX, hxV, ?_, by simp, fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩
      intro j s m hm
      simp at hm
    suffices hfull : P.IsMIPFeasible (P.tunedBigMWithCuts V 1) x y from
      P.mipProjX_subset_feasibleRegion _ ((P.mem_mipProjX_iff _ x).mpr ⟨y, hfull⟩)
    rw [isMIPFeasible_iff]
    refine ⟨hxX, ?_, hsum, hbin⟩
    intro j s
    rcases lt_or_ge 0 (P.tunedBigMWithCuts V 1 j s) with hpos | hle0
    · exact hact j s hpos
    · have hbound : P.a j s ⬝ᵥ x - P.b j s ≤ P.tunedBigMWithCuts V 1 j s := by
        rw [tunedBigMWithCuts_one]
        exact P.le_tightenStepWithCuts hX hx0_mem j s
      rcases (Optimization.isBinary_iff (y s)).mp (hbin s) with hy0 | hy1
      · rw [hy0, mul_zero]
        linarith
      · rw [hy1, mul_one]
        linarith
  · intro x hxF
    have hxM : x ∈ P.mipProjX (P.tunedBigMWithCuts V 1) := by
      rw [P.mipProjX_tunedBigMWithCuts_eq_feasibleRegion hX hV le_rfl]
      exact hxF
    rcases (P.mem_mipProjX_iff _ x).mp hxM with ⟨y, hy⟩
    exact (P.mem_screenedMIPProjXWithCuts_iff _ _ _ x).mpr
      ⟨y, hy.isScreenedMIPFeasibleWithCuts (hV x hxF) _⟩

/-- Unconditional exactness of `TS(1)` without external cuts under weak screening `M^1_{js} ≤ 0`. -/
theorem screenedMIPProjX_weak_one_eq_feasibleRegion (P : SAAMIPProblem ι J S)
    (hX : IsCompact P.X) :
    P.screenedMIPProjX (P.tunedBigM 1) {p : J × S | 0 < P.tunedBigM 1 p.1 p.2} =
      P.feasibleRegion := by
  have heq : P.tunedBigMWithCuts Set.univ 1 = P.tunedBigM 1 := by
    funext j s
    exact P.tunedBigMWithCuts_univ 1 j s
  rw [← P.screenedMIPProjXWithCuts_univ, ← heq]
  exact P.screenedMIPProjXWithCuts_weak_one_eq_feasibleRegion hX (fun _ _ ↦ Set.mem_univ _)

private lemma mem_relMIPSetWithCuts_of_nonneg_constraints_and_nonpos_neg (P : SAAMIPProblem ι J S)
    (hX : IsCompact P.X) {V : Set (ι → ℝ)} (κ : ℕ)
    {x : ι → ℝ} {y : S → ℝ} (hxX : x ∈ P.X) (hxV : x ∈ V)
    (hsum : ∑ s : S, y s ≤ (P.p : ℝ)) (hy : ∀ s : S, y s ∈ Set.Icc (0 : ℝ) 1)
    (hnonneg_step : ∀ k < κ, ∀ j s, 0 ≤ P.tunedBigMWithCuts V κ j s →
      ∀ m : ℝ, P.iteratedBigMWithCuts V k j s = (m : WithTop ℝ) →
        P.a j s ⬝ᵥ x - P.b j s ≤ m * y s)
    (hneg_le_zero : ∀ j s, P.tunedBigMWithCuts V κ j s < 0 → P.a j s ⬝ᵥ x - P.b j s ≤ 0) :
    ∀ k < κ, (x, y) ∈ P.relMIPSetWithCuts V (P.iteratedBigMWithCuts V k) := by
  intro k hk
  induction k with
  | zero =>
      rw [mem_relMIPSetWithCuts_iff, isRelMIPFeasibleWithCuts_iff]
      refine ⟨hxX, hxV, ?_, hsum, hy⟩
      intro j s m hm
      simp at hm
  | succ k ih =>
      have ihk : (x, y) ∈ P.relMIPSetWithCuts V (P.iteratedBigMWithCuts V k) :=
        ih (Nat.lt_of_succ_lt hk)
      rw [mem_relMIPSetWithCuts_iff, isRelMIPFeasibleWithCuts_iff]
      refine ⟨hxX, hxV, ?_, hsum, hy⟩
      intro j s m hm
      dsimp only
      rcases le_or_gt 0 (P.tunedBigMWithCuts V κ j s) with hκ_nonneg | hκ_neg
      · exact hnonneg_step (k + 1) hk j s hκ_nonneg m hm
      · rcases le_or_gt 0 m with hm_nonneg | hm_neg
        · have h0 := hneg_le_zero j s hκ_neg
          have hy0 : 0 ≤ y s := (hy s).1
          nlinarith
        · cases hprev : P.iteratedBigMWithCuts V k j s with
          | top =>
              rw [P.iteratedBigMWithCuts_succ_of_eq_top V hprev, WithTop.coe_inj] at hm
              have hle : P.a j s ⬝ᵥ x - P.b j s ≤ m := by
                rw [← hm]
                exact P.le_tightenStepWithCuts hX ihk j s
              have hy1 : y s ≤ 1 := (hy s).2
              nlinarith
          | coe m₀ =>
              rw [P.iteratedBigMWithCuts_succ_of_eq_coe V hprev] at hm
              split_ifs at hm with hm₀_neg
              · rw [WithTop.coe_inj] at hm
                subst hm
                have hc := ((P.mem_relMIPSetWithCuts_iff V _ (x, y)).mp ihk).2.2.1 j s m₀ hprev
                exact hc
              · rw [WithTop.coe_inj] at hm
                have hle : P.a j s ⬝ᵥ x - P.b j s ≤ m := by
                  rw [← hm]
                  exact P.le_tightenStepWithCuts hX ihk j s
                have hy1 : y s ≤ 1 := (hy s).2
                nlinarith

/-- Core convex-segment exactness theorem for strict screening `M^κ_{js} < 0`: when `J` is finite,
`P.X` is compact and convex, `V` is convex, and the step-`(κ - 1)` LP relaxation is nonempty,
any continuous pair `(x₁, y₁)` satisfying all nonnegative `0 ≤ M^κ_{js}` constraints automatically
satisfies `a_{js} ⬝ᵥ x₁ - b_{js} ≤ M^κ_{js}` (hence `≤ M^κ_{js} * y₁ s`) for all `M^κ_{js} < 0`,
so `(x₁, y₁)` belongs to the full unscreened LP relaxation at step `κ`. -/
theorem mem_relMIPSetWithCuts_of_strict_screened [Finite J] (P : SAAMIPProblem ι J S)
    (hX : IsCompact P.X) (hXconv : Convex ℝ P.X) {V : Set (ι → ℝ)} (hVconv : Convex ℝ V)
    {κ : ℕ} (hκ : 1 ≤ κ)
    (hne : (P.relMIPSetWithCuts V (P.iteratedBigMWithCuts V (κ - 1))).Nonempty)
    {x₁ : ι → ℝ} {y₁ : S → ℝ} (hx₁ : x₁ ∈ P.X) (hx₁V : x₁ ∈ V)
    (hnonneg : ∀ j s, 0 ≤ P.tunedBigMWithCuts V κ j s →
      P.a j s ⬝ᵥ x₁ - P.b j s ≤ P.tunedBigMWithCuts V κ j s * y₁ s)
    (hsum₁ : ∑ s : S, y₁ s ≤ (P.p : ℝ)) (hy₁ : ∀ s : S, y₁ s ∈ Set.Icc (0 : ℝ) 1) :
    (x₁, y₁) ∈ P.relMIPSetWithCuts V (P.iteratedBigMWithCuts V κ) ∧
      (∀ j s, P.tunedBigMWithCuts V κ j s < 0 →
        P.a j s ⬝ᵥ x₁ - P.b j s ≤ P.tunedBigMWithCuts V κ j s) := by
  have ⟨⟨x₀, y₀⟩, hxy₀⟩ := hne
  rcases (P.isRelMIPFeasibleWithCuts_iff V _ x₀ y₀).mp
    ((P.mem_relMIPSetWithCuts_iff V _ (x₀, y₀)).mp hxy₀) with ⟨hx₀, hx₀V, _, hsum₀, hy₀⟩
  let xSeg : ℝ → (ι → ℝ) := fun t ↦ (1 - t) • x₀ + t • x₁
  let ySeg : ℝ → (S → ℝ) := fun t ↦ (1 - t) • y₀ + t • y₁
  let T : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 |
    ∀ j s, P.tunedBigMWithCuts V κ j s < 0 → P.a j s ⬝ᵥ xSeg t - P.b j s ≤ 0}
  have h0_mem : (0 : ℝ) ∈ T := by
    refine ⟨⟨le_rfl, zero_le_one⟩, fun j s hneg ↦ ?_⟩
    have hx0_eq : xSeg 0 = x₀ := by simp [xSeg]
    rw [hx0_eq]
    exact (P.rowObjective_le_tunedBigMWithCuts hX hκ hxy₀ j s).trans hneg.le
  have hT_closed : IsClosed T := by
    have hEq : T = Set.Icc (0 : ℝ) 1 ∩
        ⋂ (j : J) (s : S) (_ : P.tunedBigMWithCuts V κ j s < 0),
          {t : ℝ | P.a j s ⬝ᵥ xSeg t - P.b j s ≤ 0} := by
      ext t
      simp [T]
    rw [hEq]
    refine isClosed_Icc.inter (isClosed_iInter fun j ↦ isClosed_iInter fun s ↦
      isClosed_iInter fun _ ↦ isClosed_le ?_ continuous_const)
    have hxSeg_cont : Continuous xSeg := by
      dsimp [xSeg]
      fun_prop
    exact ((continuous_dotProduct_const_left' (P.a j s)).comp hxSeg_cont).sub continuous_const
  have hT_comp : IsCompact T := isCompact_Icc.of_isClosed_subset hT_closed fun _ ht ↦ ht.1
  have ht_star_mem : sSup T ∈ T := hT_comp.sSup_mem ⟨0, h0_mem⟩
  have hseg_rel : ∀ t ∈ T,
      (xSeg t, ySeg t) ∈ P.relMIPSetWithCuts V (P.iteratedBigMWithCuts V (κ - 1)) := by
    intro t ht
    have ht0 : 0 ≤ t := ht.1.1
    have ht1 : t ≤ 1 := ht.1.2
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    have hsum_t : (1 - t) + t = 1 := sub_add_cancel 1 t
    have hx_t : xSeg t ∈ P.X := hXconv hx₀ hx₁ h1t ht0 hsum_t
    have hxV_t : xSeg t ∈ V := hVconv hx₀V hx₁V h1t ht0 hsum_t
    have hy_t : ∀ s : S, ySeg t s ∈ Set.Icc (0 : ℝ) 1 := fun s ↦
      convex_Icc (0 : ℝ) 1 (hy₀ s) (hy₁ s) h1t ht0 hsum_t
    have hsum_yt : ∑ s : S, ySeg t s ≤ (P.p : ℝ) := by
      change ∑ s : S, ((1 - t) * y₀ s + t * y₁ s) ≤ (P.p : ℝ)
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      nlinarith [mul_le_mul_of_nonneg_left hsum₀ h1t, mul_le_mul_of_nonneg_left hsum₁ ht0]
    have hall := P.mem_relMIPSetWithCuts_of_nonneg_constraints_and_nonpos_neg hX κ
      hx_t hxV_t hsum_yt hy_t ?_ ht.2
    · exact hall (κ - 1) (by omega)
    · intro k hk j s hκ_nn m hm
      have hxy₀_k : (x₀, y₀) ∈ P.relMIPSetWithCuts V (P.iteratedBigMWithCuts V k) :=
        P.relMIPSetWithCuts_iteratedBigMWithCuts_antitone V (by omega) hxy₀
      have hc₀ := ((P.mem_relMIPSetWithCuts_iff V _ (x₀, y₀)).mp hxy₀_k).2.2.1 j s m hm
      dsimp only at hc₀
      have hm_ge : P.tunedBigMWithCuts V κ j s ≤ m := by
        have hle := P.iteratedBigMWithCuts_le_of_le V (Nat.le_of_lt hk) hne j s
        rw [← P.coe_tunedBigMWithCuts V hκ j s, hm, WithTop.coe_le_coe] at hle
        exact hle
      have hc₁ : P.a j s ⬝ᵥ x₁ - P.b j s ≤ m * y₁ s :=
        (hnonneg j s hκ_nn).trans (mul_le_mul_of_nonneg_right hm_ge (hy₁ s).1)
      have hdot : P.a j s ⬝ᵥ xSeg t =
          (1 - t) * (P.a j s ⬝ᵥ x₀) + t * (P.a j s ⬝ᵥ x₁) := by
        dsimp [xSeg]
        rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      change P.a j s ⬝ᵥ xSeg t - P.b j s ≤ m * ((1 - t) * y₀ s + t * y₁ s)
      rw [hdot]
      nlinarith [mul_le_mul_of_nonneg_left hc₀ h1t, mul_le_mul_of_nonneg_left hc₁ ht0]
  have ht_star_eq_one : sSup T = 1 := by
    by_contra hne1
    have hlt1 : sSup T < 1 := lt_of_le_of_ne ht_star_mem.1.2 hne1
    let U : Set ℝ :=
      ⋂ (j : J) (s : S),
        {t : ℝ | P.tunedBigMWithCuts V κ j s < 0 → P.a j s ⬝ᵥ xSeg t - P.b j s < 0}
    have hU_open : IsOpen U := by
      refine isOpen_iInter_of_finite fun j ↦ isOpen_iInter_of_finite fun s ↦ ?_
      by_cases hneg : P.tunedBigMWithCuts V κ j s < 0
      · simp only [hneg, true_implies]
        have hxSeg_cont : Continuous xSeg := by dsimp [xSeg]; fun_prop
        exact isOpen_lt
          (((continuous_dotProduct_const_left' (P.a j s)).comp hxSeg_cont).sub continuous_const)
          continuous_const
      · simp [hneg]
    have ht_star_U : sSup T ∈ U := by
      rw [Set.mem_iInter]
      intro j
      rw [Set.mem_iInter]
      intro s hneg
      have hrel_star := hseg_rel (sSup T) ht_star_mem
      exact (P.rowObjective_le_tunedBigMWithCuts hX hκ hrel_star j s).trans_lt hneg
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU_open (sSup T) ht_star_U
    let δ : ℝ := min (1 - sSup T) (ε / 2)
    have hδ_pos : 0 < δ := lt_min (sub_pos.mpr hlt1) (half_pos hε)
    have hnext_mem_U : sSup T + δ ∈ U := by
      apply hball
      rw [Metric.mem_ball, Real.dist_eq]
      have hδ_le : δ ≤ ε / 2 := min_le_right _ _
      rw [add_sub_cancel_left, abs_of_pos hδ_pos]
      linarith
    have hnext_mem_T : sSup T + δ ∈ T := by
      refine ⟨⟨by linarith [ht_star_mem.1.1], ?_⟩, fun j s hneg ↦ ?_⟩
      · have hδ_le : δ ≤ 1 - sSup T := min_le_left _ _
        linarith
      · have hlt0 : P.a j s ⬝ᵥ xSeg (sSup T + δ) - P.b j s < 0 := by
          have hj := Set.mem_iInter.mp hnext_mem_U j
          exact Set.mem_iInter.mp hj s hneg
        exact hlt0.le
    have hle := le_csSup hT_comp.bddAbove hnext_mem_T
    linarith
  have h1_mem_T : (1 : ℝ) ∈ T := ht_star_eq_one ▸ ht_star_mem
  have h1_rel : (x₁, y₁) ∈ P.relMIPSetWithCuts V (P.iteratedBigMWithCuts V (κ - 1)) := by
    have hseg1 := hseg_rel 1 h1_mem_T
    simpa [xSeg, ySeg] using hseg1
  have hneg_bound : ∀ j s, P.tunedBigMWithCuts V κ j s < 0 →
      P.a j s ⬝ᵥ x₁ - P.b j s ≤ P.tunedBigMWithCuts V κ j s :=
    fun j s _ ↦ P.rowObjective_le_tunedBigMWithCuts hX hκ h1_rel j s
  refine ⟨?_, hneg_bound⟩
  rw [mem_relMIPSetWithCuts_iff, isRelMIPFeasibleWithCuts_iff]
  refine ⟨hx₁, hx₁V, ?_, hsum₁, hy₁⟩
  intro j s m hm
  have hm_eq : P.tunedBigMWithCuts V κ j s = m := by
    rw [← P.coe_tunedBigMWithCuts V hκ j s, WithTop.coe_inj] at hm
    exact hm
  subst hm_eq
  dsimp only
  rcases le_or_gt 0 (P.tunedBigMWithCuts V κ j s) with hnn | hneg
  · exact hnonneg j s hnn
  · have hb := hneg_bound j s hneg
    have hy1_le : y₁ s ≤ 1 := (hy₁ s).2
    nlinarith

/-- Repaired exactness of `TS(κ)` with valid cuts for all `κ ≥ 1`: deleting strictly negative
constraints `M^κ_{js} < 0` (`active = {p | 0 ≤ M^κ_{p.1, p.2}}`) preserves the exact feasible
region `P.feasibleRegion` whenever `J` is finite, `P.X` is compact and convex, `V` is convex and
valid for `P.feasibleRegion`, and the step-`(κ - 1)` LP relaxation is nonempty. -/
theorem screenedMIPProjXWithCuts_strict_eq_feasibleRegion [Finite J] (P : SAAMIPProblem ι J S)
    (hX : IsCompact P.X) (hXconv : Convex ℝ P.X)
    {V : Set (ι → ℝ)} (hVconv : Convex ℝ V) (hV : ∀ x ∈ P.feasibleRegion, x ∈ V)
    {κ : ℕ} (hκ : 1 ≤ κ)
    (hne : (P.relMIPSetWithCuts V (P.iteratedBigMWithCuts V (κ - 1))).Nonempty) :
    P.screenedMIPProjXWithCuts V (P.tunedBigMWithCuts V κ)
        {p : J × S | 0 ≤ P.tunedBigMWithCuts V κ p.1 p.2} =
      P.feasibleRegion := by
  apply Set.Subset.antisymm
  · intro x hxS
    rcases (P.mem_screenedMIPProjXWithCuts_iff _ _ _ x).mp hxS with ⟨y, hyS⟩
    rcases (P.isScreenedMIPFeasibleWithCuts_iff _ _ _ x y).mp hyS with
      ⟨hxX, hxV, hact, hsum, hbin⟩
    have hrel := (P.mem_relMIPSetWithCuts_of_strict_screened hX hXconv hVconv hκ hne hxX hxV
      (fun j s hnn ↦ by linarith [hact j s hnn]) hsum (fun s ↦ (hbin s).mem_Icc)).1
    rw [mem_relMIPSetWithCuts_iff, isRelMIPFeasibleWithCuts_iff] at hrel
    have hmip : P.IsMIPFeasible (P.tunedBigMWithCuts V κ) x y := by
      rw [isMIPFeasible_iff]
      refine ⟨hxX, ?_, hsum, hbin⟩
      intro j s
      have hc := hrel.2.2.1 j s (P.tunedBigMWithCuts V κ j s)
        (P.coe_tunedBigMWithCuts V hκ j s).symm
      dsimp only at hc
      linarith
    exact P.mipProjX_subset_feasibleRegion _ ((P.mem_mipProjX_iff _ x).mpr ⟨y, hmip⟩)
  · intro x hxF
    have hxM : x ∈ P.mipProjX (P.tunedBigMWithCuts V κ) := by
      rw [P.mipProjX_tunedBigMWithCuts_eq_feasibleRegion hX hV hκ]
      exact hxF
    rcases (P.mem_mipProjX_iff _ x).mp hxM with ⟨y, hy⟩
    exact (P.mem_screenedMIPProjXWithCuts_iff _ _ _ x).mpr
      ⟨y, hy.isScreenedMIPFeasibleWithCuts (hV x hxF) _⟩

/-- Repaired exactness of `TS(κ)` without external cuts for all `κ ≥ 1` under strict screening
`M^κ_{js} < 0`. -/
theorem screenedMIPProjX_strict_eq_feasibleRegion [Finite J] (P : SAAMIPProblem ι J S)
    (hX : IsCompact P.X) (hXconv : Convex ℝ P.X) {κ : ℕ} (hκ : 1 ≤ κ)
    (hne : (P.relMIPSet (P.iteratedBigM (κ - 1))).Nonempty) :
    P.screenedMIPProjX (P.tunedBigM κ) {p : J × S | 0 ≤ P.tunedBigM κ p.1 p.2} =
      P.feasibleRegion := by
  have heq : P.tunedBigMWithCuts Set.univ κ = P.tunedBigM κ := by
    funext j s
    exact P.tunedBigMWithCuts_univ κ j s
  have hne' :
      (P.relMIPSetWithCuts Set.univ (P.iteratedBigMWithCuts Set.univ (κ - 1))).Nonempty := by
    rwa [P.iteratedBigMWithCuts_univ (κ - 1), P.relMIPSetWithCuts_univ]
  rw [← P.screenedMIPProjXWithCuts_univ, ← heq]
  exact P.screenedMIPProjXWithCuts_strict_eq_feasibleRegion hX hXconv convex_univ
    (fun _ _ ↦ Set.mem_univ _) hκ hne'

/-- Optimal objective value preservation for strict `TS(κ)` with valid cuts. -/
theorem sInf_image_screenedMIPProjXWithCuts_strict [Finite J] (P : SAAMIPProblem ι J S)
    (hX : IsCompact P.X) (hXconv : Convex ℝ P.X)
    {V : Set (ι → ℝ)} (hVconv : Convex ℝ V) (hV : ∀ x ∈ P.feasibleRegion, x ∈ V)
    {κ : ℕ} (hκ : 1 ≤ κ)
    (hne : (P.relMIPSetWithCuts V (P.iteratedBigMWithCuts V (κ - 1))).Nonempty) :
    sInf (P.f '' P.screenedMIPProjXWithCuts V (P.tunedBigMWithCuts V κ)
        {p : J × S | 0 ≤ P.tunedBigMWithCuts V κ p.1 p.2}) =
      sInf (P.f '' P.feasibleRegion) := by
  rw [P.screenedMIPProjXWithCuts_strict_eq_feasibleRegion hX hXconv hVconv hV hκ hne]

/-- Accelerated LP relaxation feasible set (`arXiv.tex`, line 233, repaired with strict threshold
`0 ≤ m`): drops constraints `(j, s)` whose current Big-$M$ coefficient `M j s = (m : ℝ)` is
strictly negative (`m < 0`). -/
def accelRelMIPSetWithCuts (P : SAAMIPProblem ι J S) (V : Set (ι → ℝ))
    (M : J → S → WithTop ℝ) : Set ((ι → ℝ) × (S → ℝ)) :=
  {xy | xy.1 ∈ P.X ∧ xy.1 ∈ V ∧
    (∀ j s, ∀ m : ℝ, M j s = (m : WithTop ℝ) → 0 ≤ m →
      P.a j s ⬝ᵥ xy.1 - P.b j s ≤ m * xy.2 s) ∧
    (∑ s : S, xy.2 s ≤ (P.p : ℝ)) ∧ (∀ s : S, xy.2 s ∈ Set.Icc (0 : ℝ) 1)}

theorem accelRelMIPSetWithCuts_def (P : SAAMIPProblem ι J S) (V : Set (ι → ℝ)) :
    P.accelRelMIPSetWithCuts V = fun M ↦
      {xy | xy.1 ∈ P.X ∧ xy.1 ∈ V ∧
        (∀ j s, ∀ m : ℝ, M j s = (m : WithTop ℝ) → 0 ≤ m →
          P.a j s ⬝ᵥ xy.1 - P.b j s ≤ m * xy.2 s) ∧
        (∑ s : S, xy.2 s ≤ (P.p : ℝ)) ∧ (∀ s : S, xy.2 s ∈ Set.Icc (0 : ℝ) 1)} := by rfl

@[simp, grind =]
theorem mem_accelRelMIPSetWithCuts_iff (P : SAAMIPProblem ι J S) (V : Set (ι → ℝ))
    (M : J → S → WithTop ℝ) (xy : (ι → ℝ) × (S → ℝ)) :
    xy ∈ P.accelRelMIPSetWithCuts V M ↔
      xy.1 ∈ P.X ∧ xy.1 ∈ V ∧
        (∀ j s, ∀ m : ℝ, M j s = (m : WithTop ℝ) → 0 ≤ m →
          P.a j s ⬝ᵥ xy.1 - P.b j s ≤ m * xy.2 s) ∧
        (∑ s : S, xy.2 s ≤ (P.p : ℝ)) ∧ (∀ s : S, xy.2 s ∈ Set.Icc (0 : ℝ) 1) := by rfl

/-- Single-step LP maximization over the accelerated relaxation `accelRelMIPSetWithCuts`. -/
noncomputable def accelTightenStepWithCuts (P : SAAMIPProblem ι J S) (V : Set (ι → ℝ))
    (M : J → S → WithTop ℝ) (j : J) (s : S) : ℝ :=
  sSup ((fun xy : (ι → ℝ) × (S → ℝ) ↦ P.a j s ⬝ᵥ xy.1 - P.b j s) ''
    P.accelRelMIPSetWithCuts V M)

theorem accelTightenStepWithCuts_def (P : SAAMIPProblem ι J S) (V : Set (ι → ℝ)) :
    P.accelTightenStepWithCuts V = fun M j s ↦
      sSup ((fun xy : (ι → ℝ) × (S → ℝ) ↦ P.a j s ⬝ᵥ xy.1 - P.b j s) ''
        P.accelRelMIPSetWithCuts V M) := by rfl

theorem accelTightenStepWithCuts_apply (P : SAAMIPProblem ι J S) (V : Set (ι → ℝ))
    (M : J → S → WithTop ℝ) (j : J) (s : S) :
    P.accelTightenStepWithCuts V M j s =
      sSup ((fun xy : (ι → ℝ) × (S → ℝ) ↦ P.a j s ⬝ᵥ xy.1 - P.b j s) ''
        P.accelRelMIPSetWithCuts V M) := by rfl

/-- Iterated Big-$M$ sequence generated by the accelerated variant of Algorithm 1 (`arXiv.tex`,
line 233, dropping strictly negative `M^k_{js} < 0` from Step-2 LP constraints). -/
noncomputable def accelIteratedBigMWithCuts (P : SAAMIPProblem ι J S) (V : Set (ι → ℝ)) :
    ℕ → J → S → WithTop ℝ
  | 0 => fun _ _ ↦ ⊤
  | k + 1 => fun j s ↦
      WithTop.recTopCoe
        (P.accelTightenStepWithCuts V (P.accelIteratedBigMWithCuts V k) j s : WithTop ℝ)
        (fun m : ℝ ↦
          if m < 0 then (m : WithTop ℝ)
          else (P.accelTightenStepWithCuts V (P.accelIteratedBigMWithCuts V k) j s : WithTop ℝ))
        (P.accelIteratedBigMWithCuts V k j s)

@[simp, grind =]
theorem accelIteratedBigMWithCuts_zero (P : SAAMIPProblem ι J S) (V : Set (ι → ℝ)) :
    P.accelIteratedBigMWithCuts V 0 = fun _ _ ↦ (⊤ : WithTop ℝ) := by rfl

theorem accelIteratedBigMWithCuts_succ (P : SAAMIPProblem ι J S) (V : Set (ι → ℝ))
    (k : ℕ) (j : J) (s : S) :
    P.accelIteratedBigMWithCuts V (k + 1) j s =
      WithTop.recTopCoe
        (P.accelTightenStepWithCuts V (P.accelIteratedBigMWithCuts V k) j s : WithTop ℝ)
        (fun m : ℝ ↦
          if m < 0 then (m : WithTop ℝ)
          else (P.accelTightenStepWithCuts V (P.accelIteratedBigMWithCuts V k) j s : WithTop ℝ))
        (P.accelIteratedBigMWithCuts V k j s) := by rfl

/-- Exactness of accelerated Iterative Coefficient Strengthening (`arXiv.tex`, line 233, under
strict screening `M^k_{js} < 0`): at any step `k`, dropping strictly negative constraints from the
LP relaxation leaves the LP feasible set unchanged. -/
theorem accelRelMIPSetWithCuts_eq_relMIPSetWithCuts [Finite J] (P : SAAMIPProblem ι J S)
    (hX : IsCompact P.X) (hXconv : Convex ℝ P.X) {V : Set (ι → ℝ)} (hVconv : Convex ℝ V)
    (k : ℕ) (hne : (P.relMIPSetWithCuts V (P.iteratedBigMWithCuts V (k - 1))).Nonempty) :
    P.accelRelMIPSetWithCuts V (P.iteratedBigMWithCuts V k) =
      P.relMIPSetWithCuts V (P.iteratedBigMWithCuts V k) := by
  rcases eq_or_ne k 0 with rfl | hk0
  · ext ⟨x, y⟩
    simp [mem_accelRelMIPSetWithCuts_iff, mem_relMIPSetWithCuts_iff,
      isRelMIPFeasibleWithCuts_iff]
  · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
    apply Set.Subset.antisymm
    · rintro ⟨x, y⟩ hxy
      rw [mem_accelRelMIPSetWithCuts_iff] at hxy
      rcases hxy with ⟨hx, hxV, hM, hsum, hy⟩
      refine (P.mem_relMIPSetWithCuts_of_strict_screened hX hXconv hVconv hk1 hne
        hx hxV ?_ hsum hy).1
      intro j s hnn
      exact hM j s (P.tunedBigMWithCuts V k j s)
        (P.coe_tunedBigMWithCuts V hk1 j s).symm hnn
    · rintro ⟨x, y⟩ hxy
      rw [mem_relMIPSetWithCuts_iff, isRelMIPFeasibleWithCuts_iff] at hxy
      rw [mem_accelRelMIPSetWithCuts_iff]
      exact ⟨hxy.1, hxy.2.1, fun j s m hm _ ↦ hxy.2.2.1 j s m hm, hxy.2.2.2.1, hxy.2.2.2.2⟩

/-- Exact equivalence of the Big-$M$ sequences produced by accelerated Iterative Coefficient
Strengthening (`accelIteratedBigMWithCuts`) and standard Algorithm 1 (`iteratedBigMWithCuts`)
across all iterations `k ≤ κ`. -/
theorem accelIteratedBigMWithCuts_eq_iteratedBigMWithCuts [Finite J] (P : SAAMIPProblem ι J S)
    (hX : IsCompact P.X) (hXconv : Convex ℝ P.X) {V : Set (ι → ℝ)} (hVconv : Convex ℝ V)
    {κ : ℕ} (hne : (P.relMIPSetWithCuts V (P.iteratedBigMWithCuts V (κ - 1))).Nonempty) :
    ∀ k ≤ κ, P.accelIteratedBigMWithCuts V k = P.iteratedBigMWithCuts V k := by
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
      have hk_le : k ≤ κ := Nat.le_of_succ_le hk
      have ihk : P.accelIteratedBigMWithCuts V k = P.iteratedBigMWithCuts V k := ih hk_le
      have hne_prev : (P.relMIPSetWithCuts V (P.iteratedBigMWithCuts V (k - 1))).Nonempty := by
        refine hne.mono (P.relMIPSetWithCuts_iteratedBigMWithCuts_antitone V ?_)
        omega
      have hset_eq := P.accelRelMIPSetWithCuts_eq_relMIPSetWithCuts hX hXconv hVconv k hne_prev
      have hstep_eq :
          P.accelTightenStepWithCuts V (P.iteratedBigMWithCuts V k) =
            P.tightenStepWithCuts V (P.iteratedBigMWithCuts V k) := by
        ext j s
        rw [accelTightenStepWithCuts_apply, tightenStepWithCuts_apply, hset_eq]
      ext j s
      rw [accelIteratedBigMWithCuts_succ, iteratedBigMWithCuts_succ, ihk, hstep_eq]

end ScreeningAndAcceleration

end SAAMIPProblem

end Papers.arxiv_2205_03370
