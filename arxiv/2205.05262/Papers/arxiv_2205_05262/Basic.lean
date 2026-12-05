/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroki Tanabe, Ellen H. Fukuda, Nobuo
   Yamashita, "A globally convergent fast iterative shrinkage-thresholding algorithm with a new
   momentum factor for single and multi-objective convex optimization", arXiv:2205.05262 (v1),
   https://arxiv.org/abs/2205.05262. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.Multiobjective.LocalCriticality
public import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus
public import Mathlib.Analysis.InnerProductSpace.Basic

import Mathlib.Topology.Order.LowerUpperTopology
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Data.EReal.Operations

/-!
# Convex-Composite Multi-Objective Optimization, Merit Function, and Proximal Subproblem

Formulation of convex-composite single- and multi-objective optimization problems
`F_i(x) = f_i(x) + g_i(x)` on a real Hilbert space `E` with finite nonempty objective index `ι`,
the weak Pareto optimal set `weakParetoOpt`, the multi-objective merit function `meritFn` (`u_0`),
the accelerated proximal-gradient subproblem `accSubprobObj` (`φ^acc_ℓ`), its unique minimizer
`accProxOp` (`p^acc_ℓ`), the weak Pareto optimality fixed-point characterization, and the bounded
level-set radius assumption.

## Main declarations

* `Papers.arxiv_2205_05262.objective`, `Papers.arxiv_2205_05262.effDomain`,
  `Papers.arxiv_2205_05262.levelSet`, `Papers.arxiv_2205_05262.weakParetoOpt`:
  extended-real composite objective vector, effective domain, sublevel set, and weak Pareto set.
* `Papers.arxiv_2205_05262.meritFn`, `Papers.arxiv_2205_05262.meritFn_nonneg`,
  `Papers.arxiv_2205_05262.meritFn_eq_zero_iff_mem_weakParetoOpt`,
  `Papers.arxiv_2205_05262.meritFn_unique`: multi-objective merit function `u_0`, its
  nonnegativity and zero-locus equivalence with weak Pareto optimality, and its single-objective
  reduction `u_0(x) = F_1(x) - F_1^*`.
* `Papers.arxiv_2205_05262.subprobPotential`, `Papers.arxiv_2205_05262.accSubprobObj`,
  `Papers.arxiv_2205_05262.accProxOp`, `Papers.arxiv_2205_05262.isMinOn_accSubprobObj_iff`,
  `Papers.arxiv_2205_05262.isMinOn_accSubprobObj_accProxOp`,
  `Papers.arxiv_2205_05262.existsUnique_isMinOn_accSubprobObj`,
  `Papers.arxiv_2205_05262.mem_weakParetoOpt_iff_exists_accProxOp_eq`,
  `Papers.arxiv_2205_05262.mem_weakParetoOpt_inter_effDomain_iff_exists_accProxOp_eq`:
  accelerated proximal-gradient subproblem, unique proximal mapping `p^acc_ℓ`, and fixed-point
  characterization of weak Pareto optimality.
* `Papers.arxiv_2205_05262.levelRadius`, `Papers.arxiv_2205_05262.HasBoundedLevelRadius`:
  level-set Pareto domination and finite level-set radius bound.

## Source correspondence

Read against `sections/preliminaries.tex` (`arXiv:2205.05262v1`,
compiled `jmlr2e` numbering):

* `\label{eq:MOP}`, `\label{eq:weak Pareto}`, `\label{eq:level set}`:
  `objective`, `effDomain`, `levelSet`, `weakParetoOpt`.
* `\label{eq:u_0}`, Theorem 1 (`\label{thm:merit Pareto}`), single-objective remark (`m = 1`):
  `meritFn`, `meritFn_nonneg`, `meritFn_eq_zero_iff_mem_weakParetoOpt`, `meritFn_unique`.
* `\label{eq:L}`, `\label{eq:acc prox subprob}`, `\label{eq:varphi acc}`, `\label{eq:p theta acc}`,
  Proposition 2 (`\label{thm:acc prox termination}`, restricted to `y ∈ dom F` and `x ∈ dom F`;
  see `README.md#formalization-notes` and `Examples.lean`):
  `maxLipschitz`, `subprobPotential`, `accSubprobObj`, `accProxOp`,
  `isMinOn_accSubprobObj_iff`, `isMinOn_accSubprobObj_accProxOp`,
  `existsUnique_isMinOn_accSubprobObj`, `mem_weakParetoOpt_iff_exists_accProxOp_eq`,
  `mem_weakParetoOpt_inter_effDomain_iff_exists_accProxOp_eq`.
* Assumption 2.1 (`\label{asm:bound}`), `\label{eq:R}`:
  `levelRadius`, `HasBoundedLevelRadius`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2205_05262

/-! ### Composite objective, effective domain, level sets, and weak Pareto optimality -/

section ObjectiveDefs

variable {E ι : Type*}

/-- Componentwise extended-real convex-composite objective `F_i(x) = (f_i(x) : EReal) + g_i(x)`. -/
def objective (f : ι → E → ℝ) (g : ι → E → EReal) (x : E) (i : ι) : EReal :=
  TauCeti.erealCompositeObj (f i) (g i) x

/-- Defining formula for `objective`. -/
theorem objective_def (f : ι → E → ℝ) (g : ι → E → EReal) (x : E) (i : ι) :
    objective f g x i = (f i x : EReal) + g i x := rfl

/-- When `g i x ≠ ⊥`, `objective f g x i` never takes the value `⊥`. -/
theorem objective_ne_bot {f : ι → E → ℝ} {g : ι → E → EReal}
    (hbot : ∀ i z, g i z ≠ ⊥) (x : E) (i : ι) : objective f g x i ≠ ⊥ :=
  TauCeti.erealCompositeObj_ne_bot (hbot i) x

/-- Effective domain `dom F = {x | ∀ i, g_i(x) ≠ ⊤}` of the composite objective `F`. -/
def effDomain (g : ι → E → EReal) : Set E :=
  {x | ∀ i, g i x ≠ ⊤}

/-- Defining formula for `effDomain`. -/
theorem effDomain_def (g : ι → E → EReal) :
    effDomain g = {x | ∀ i, g i x ≠ ⊤} := rfl

/-- Membership characterization for `effDomain`. -/
@[simp, grind =]
theorem mem_effDomain_iff {g : ι → E → EReal} {x : E} :
    x ∈ effDomain g ↔ ∀ i, g i x ≠ ⊤ := Iff.rfl

/-- On `effDomain g` (with `g i x ≠ ⊥`), `objective f g x i` equals the finite real value
`f i x + (g i x).toReal`. -/
theorem objective_eq_coe_of_mem_effDomain {f : ι → E → ℝ} {g : ι → E → EReal}
    (hbot : ∀ i z, g i z ≠ ⊥) {x : E} (hx : x ∈ effDomain g) (i : ι) :
    objective f g x i = ((f i x + (g i x).toReal : ℝ) : EReal) := by
  conv_lhs => rw [objective_def, ← EReal.coe_toReal (hx i) (hbot i x), ← EReal.coe_add]

/-- Sublevel set `L_F(c) = {x | ∀ i, F_i(x) ≤ c_i}` of the composite objective `F`. -/
def levelSet (f : ι → E → ℝ) (g : ι → E → EReal) (c : ι → EReal) : Set E :=
  {x | ∀ i, objective f g x i ≤ c i}

/-- Defining formula for `levelSet`. -/
theorem levelSet_def (f : ι → E → ℝ) (g : ι → E → EReal) (c : ι → EReal) :
    levelSet f g c = {x | ∀ i, objective f g x i ≤ c i} := rfl

/-- Membership characterization for `levelSet`. -/
@[simp, grind =]
theorem mem_levelSet_iff {f : ι → E → ℝ} {g : ι → E → EReal} {c : ι → EReal} {x : E} :
    x ∈ levelSet f g c ↔ ∀ i, objective f g x i ≤ c i := Iff.rfl

/-- Any point in `levelSet f g (objective f g x₀)` for `x₀ ∈ effDomain g` lies in `effDomain g`. -/
theorem mem_effDomain_of_mem_levelSet {f : ι → E → ℝ} {g : ι → E → EReal}
    {x₀ x : E} (hx₀ : x₀ ∈ effDomain g) (hx : x ∈ levelSet f g (objective f g x₀)) :
    x ∈ effDomain g := fun i ↦ by
  have hle := hx i
  rw [objective_def, objective_def] at hle
  intro htop
  rw [htop, EReal.coe_add_top, top_le_iff] at hle
  exact EReal.add_ne_top (EReal.coe_ne_top _) (hx₀ i) hle

/-- The set `X*` of weakly Pareto optimal solutions for `F = f + g` over all of `E`. -/
def weakParetoOpt (f : ι → E → ℝ) (g : ι → E → EReal) : Set E :=
  Multiobjective.weakParetoSet Set.univ (objective f g)

/-- Defining formula for `weakParetoOpt`. -/
theorem weakParetoOpt_def (f : ι → E → ℝ) (g : ι → E → EReal) :
    weakParetoOpt f g = Multiobjective.weakParetoSet Set.univ (objective f g) := rfl

/-- Membership characterization for `weakParetoOpt`. -/
@[simp, grind =]
theorem mem_weakParetoOpt_iff {f : ι → E → ℝ} {g : ι → E → EReal} {xStar : E} :
    xStar ∈ weakParetoOpt f g ↔ ∀ x, ¬ ∀ i, objective f g x i < objective f g xStar i := by
  simp [weakParetoOpt_def, Multiobjective.stronglyDominates_iff]

end ObjectiveDefs

/-! ### Multi-objective merit function `u_0` -/

section MeritFunction

variable {E ι : Type*} [Fintype ι] [Nonempty ι]

/-- Extended-real difference agreeing with `a - b` whenever `a ≠ ⊤` and returning `0` on
`(⊤, ⊤)`. -/
def erealDiff (a b : EReal) : EReal :=
  if a = ⊤ ∧ b = ⊤ then 0 else a - b

/-- When `a ≠ ⊤`, `erealDiff a b` equals `a - b`. -/
@[simp]
theorem erealDiff_of_ne_top {a : EReal} (ha : a ≠ ⊤) (b : EReal) :
    erealDiff a b = a - b := by
  simp [erealDiff, ha]

/-- For `a ≠ ⊥`, `erealDiff a a = 0`. -/
@[simp]
theorem erealDiff_self {a : EReal} (ha : a ≠ ⊥) : erealDiff a a = 0 := by
  rcases eq_or_ne a ⊤ with rfl | htop
  · simp [erealDiff]
  · rw [erealDiff_of_ne_top htop, ← EReal.coe_toReal htop ha, ← EReal.coe_sub, sub_self,
      EReal.coe_zero]

/-- Multi-objective merit function `u_0(x) = sup_{z ∈ E} min_{i ∈ ι} (F_i(x) - F_i(z))`. -/
def meritFn (f : ι → E → ℝ) (g : ι → E → EReal) (x : E) : EReal :=
  ⨆ z : E, Finset.univ.inf' Finset.univ_nonempty fun i ↦
    erealDiff (objective f g x i) (objective f g z i)

/-- Defining formula for `meritFn`. -/
theorem meritFn_def (f : ι → E → ℝ) (g : ι → E → EReal) (x : E) :
    meritFn f g x = ⨆ z : E, Finset.univ.inf' Finset.univ_nonempty fun i ↦
      erealDiff (objective f g x i) (objective f g z i) := rfl

/-- On `effDomain g`, `meritFn f g x` uses plain `EReal` subtraction `F_i(x) - F_i(z)`. -/
theorem meritFn_eq_of_mem_effDomain {f : ι → E → ℝ} {g : ι → E → EReal}
    {x : E} (hx : x ∈ effDomain g) :
    meritFn f g x = ⨆ z : E, Finset.univ.inf' Finset.univ_nonempty fun i ↦
      objective f g x i - objective f g z i := by
  refine iSup_congr fun z ↦ ?_
  congr 1 with i
  have hne : objective f g x i ≠ ⊤ := by
    rw [objective_def]; exact EReal.add_ne_top (EReal.coe_ne_top _) (hx i)
  exact erealDiff_of_ne_top hne _

/-- Every lower bound on `min_i (F_i(x) - F_i(z))` transfers to `meritFn f g x`. -/
theorem le_meritFn {f : ι → E → ℝ} {g : ι → E → EReal} (x z : E) :
    (Finset.univ.inf' Finset.univ_nonempty fun i ↦
      erealDiff (objective f g x i) (objective f g z i)) ≤ meritFn f g x :=
  le_iSup (fun w : E ↦ Finset.univ.inf' Finset.univ_nonempty fun i ↦
    erealDiff (objective f g x i) (objective f g w i)) z

/-- Nonnegativity `0 ≤ meritFn f g x` for every `x ∈ E` when `g` never takes `⊥`. -/
theorem meritFn_nonneg {f : ι → E → ℝ} {g : ι → E → EReal}
    (hbot : ∀ i z, g i z ≠ ⊥) (x : E) : (0 : EReal) ≤ meritFn f g x := by
  calc
    (0 : EReal) = Finset.univ.inf' Finset.univ_nonempty fun i ↦
        erealDiff (objective f g x i) (objective f g x i) := by
      simp [erealDiff_self (objective_ne_bot hbot x _)]
    _ ≤ meritFn f g x := le_meritFn x x

/-- Characterization of weak Pareto optimality via vanishing of the merit function:
`meritFn f g x = 0 ↔ x ∈ weakParetoOpt f g`. -/
theorem meritFn_eq_zero_iff_mem_weakParetoOpt {f : ι → E → ℝ} {g : ι → E → EReal}
    (hbot : ∀ i z, g i z ≠ ⊥) (x : E) :
    meritFn f g x = 0 ↔ x ∈ weakParetoOpt f g := by
  rw [mem_weakParetoOpt_iff]
  constructor
  · intro h0 z hlt
    have hpos : (0 : EReal) < Finset.univ.inf' Finset.univ_nonempty fun i ↦
        erealDiff (objective f g x i) (objective f g z i) := by
      rw [Finset.lt_inf'_iff]
      intro i _
      have hi := hlt i
      have hz_top : objective f g z i ≠ ⊤ := ne_top_of_lt hi
      have hz_bot : objective f g z i ≠ ⊥ := objective_ne_bot hbot z i
      rcases eq_or_ne (objective f g x i) ⊤ with hx_top | hx_top
      · simp [erealDiff, hx_top, hz_top]
      · rw [erealDiff_of_ne_top hx_top, ← EReal.coe_toReal hx_top (objective_ne_bot hbot x i),
          ← EReal.coe_toReal hz_top hz_bot, ← EReal.coe_sub, EReal.coe_pos, sub_pos]
        rw [← EReal.coe_toReal hx_top (objective_ne_bot hbot x i),
          ← EReal.coe_toReal hz_top hz_bot, EReal.coe_lt_coe_iff] at hi
        exact hi
    exact not_lt_of_ge (h0 ▸ le_meritFn x z) hpos
  · intro hweak
    refine le_antisymm ?_ (meritFn_nonneg hbot x)
    rw [meritFn_def, iSup_le_iff]
    intro z
    by_contra! hgt
    rw [Finset.lt_inf'_iff] at hgt
    refine hweak z fun i ↦ ?_
    have hi := hgt i (Finset.mem_univ i)
    by_cases hboth : objective f g x i = ⊤ ∧ objective f g z i = ⊤
    · simp [erealDiff, hboth] at hi
    · rw [erealDiff, ite_eq_right_iff.2 fun h ↦ absurd h hboth] at hi
      rcases eq_or_ne (objective f g x i) ⊤ with hx_top | hx_top
      · have hz_top : objective f g z i ≠ ⊤ := fun hzt ↦ hboth ⟨hx_top, hzt⟩
        rw [hx_top, ← EReal.coe_toReal hz_top (objective_ne_bot hbot z i)]
        exact EReal.coe_lt_top _
      · have hz_bot : objective f g z i ≠ ⊥ := objective_ne_bot hbot z i
        have hz_top : objective f g z i ≠ ⊤ := by
          intro hzt
          rw [hzt, ← EReal.coe_toReal hx_top (objective_ne_bot hbot x i)] at hi
          simp at hi
        rw [← EReal.coe_toReal hx_top (objective_ne_bot hbot x i),
          ← EReal.coe_toReal hz_top hz_bot, ← EReal.coe_sub, EReal.coe_pos, sub_pos] at hi
        rw [← EReal.coe_toReal hx_top (objective_ne_bot hbot x i),
          ← EReal.coe_toReal hz_top hz_bot, EReal.coe_lt_coe_iff]
        exact hi

end MeritFunction

/-- In the single-objective case (`Unique ι`), the merit function reduces on `effDomain g` to the
optimality gap `F_1(x) - inf_z F_1(z)`. -/
theorem meritFn_unique {E ι : Type*} [Fintype ι] [Unique ι]
    {f : ι → E → ℝ} {g : ι → E → EReal}
    (hbot : ∀ i z, g i z ≠ ⊥) {x : E} (hx : x ∈ effDomain g) :
    meritFn f g x = objective f g x default - ⨅ z : E, objective f g z default := by
  rw [meritFn_eq_of_mem_effDomain hx]
  have hinf_eq : ∀ z : E,
      (Finset.univ.inf' Finset.univ_nonempty fun i ↦
        objective f g x i - objective f g z i) =
      objective f g x default - objective f g z default := by
    intro z
    refine le_antisymm (Finset.inf'_le _ (Finset.mem_univ default)) ?_
    refine Finset.le_inf' _ _ fun i _ ↦ ?_
    rw [Unique.eq_default i]
  simp_rw [hinf_eq]
  set a : ℝ := f default x + (g default x).toReal
  have ha : objective f g x default = (a : EReal) :=
    objective_eq_coe_of_mem_effDomain hbot hx default
  rw [ha]
  set b : E → EReal := fun z ↦ objective f g z default
  change (⨆ z : E, ((a : EReal) - b z)) = (a : EReal) - ⨅ z : E, b z
  have hb_ne_bot : ∀ z : E, b z ≠ ⊥ := fun z ↦ objective_ne_bot hbot z default
  have hs_nonneg : (0 : EReal) ≤ ⨆ z : E, ((a : EReal) - b z) := by
    calc
      (0 : EReal) = (a : EReal) - (a : EReal) := by
        rw [← EReal.coe_sub, sub_self, EReal.coe_zero]
      _ = (a : EReal) - b x := by rw [show b x = (a : EReal) from ha]
      _ ≤ ⨆ z : E, ((a : EReal) - b z) := le_iSup (fun z ↦ (a : EReal) - b z) x
  have hm_ne_top : (⨅ z : E, b z) ≠ ⊤ := by
    intro htop
    have hle : (⨅ z : E, b z) ≤ (a : EReal) := ha ▸ iInf_le b x
    rw [htop, top_le_iff] at hle
    exact EReal.coe_ne_top a hle
  rcases eq_or_ne (⨅ z : E, b z) ⊥ with hm_bot | hm_ne_bot
  · rw [hm_bot]
    have hrhs : (a : EReal) - ⊥ = ⊤ := by
      change (a : EReal) + -(⊥ : EReal) = ⊤
      simp
    rw [hrhs]
    by_contra hs_ne_top
    have hs_ne_bot : (⨆ z : E, ((a : EReal) - b z)) ≠ ⊥ := by
      intro hbot_s
      rw [hbot_s] at hs_nonneg
      exact not_lt_of_ge hs_nonneg (EReal.bot_lt_coe 0)
    set s : ℝ := (⨆ z : E, ((a : EReal) - b z)).toReal
    have hs_eq : (⨆ z : E, ((a : EReal) - b z)) = (s : EReal) :=
      (EReal.coe_toReal hs_ne_top hs_ne_bot).symm
    have hlt_inf : (⨅ z : E, b z) < ((a - (s + 1) : ℝ) : EReal) := by
      rw [hm_bot]; exact EReal.bot_lt_coe _
    obtain ⟨z, hz⟩ := iInf_lt_iff.1 hlt_inf
    have hbz_ne_top : b z ≠ ⊤ := ne_top_of_lt hz
    rw [← EReal.coe_toReal hbz_ne_top (hb_ne_bot z), EReal.coe_lt_coe_iff] at hz
    have hle_s : (a : EReal) - b z ≤ (s : EReal) :=
      hs_eq ▸ le_iSup (fun w ↦ (a : EReal) - b w) z
    rw [← EReal.coe_toReal hbz_ne_top (hb_ne_bot z), ← EReal.coe_sub,
      EReal.coe_le_coe_iff] at hle_s
    linarith
  · set m : ℝ := (⨅ z : E, b z).toReal
    have hm_eq : (⨅ z : E, b z) = (m : EReal) :=
      (EReal.coe_toReal hm_ne_top hm_ne_bot).symm
    rw [hm_eq, ← EReal.coe_sub]
    refine le_antisymm ?_ ?_
    · refine iSup_le fun z ↦ ?_
      rcases eq_or_ne (b z) ⊤ with hbz_top | hbz_ne_top
      · rw [hbz_top]
        have hbot_sub : (a : EReal) - ⊤ = ⊥ := by
          change (a : EReal) + -(⊤ : EReal) = ⊥
          simp
        rw [hbot_sub]
        exact bot_le
      · have hmz : (m : EReal) ≤ b z := hm_eq ▸ iInf_le b z
        rw [← EReal.coe_toReal hbz_ne_top (hb_ne_bot z), EReal.coe_le_coe_iff] at hmz
        rw [← EReal.coe_toReal hbz_ne_top (hb_ne_bot z), ← EReal.coe_sub, EReal.coe_le_coe_iff]
        linarith
    · by_contra! hlt
      have hs_ne_top : (⨆ z : E, ((a : EReal) - b z)) ≠ ⊤ := ne_top_of_lt hlt
      have hs_ne_bot : (⨆ z : E, ((a : EReal) - b z)) ≠ ⊥ := by
        intro hbot_s
        rw [hbot_s] at hs_nonneg
        exact not_lt_of_ge hs_nonneg (EReal.bot_lt_coe 0)
      set s : ℝ := (⨆ z : E, ((a : EReal) - b z)).toReal
      have hs_eq : (⨆ z : E, ((a : EReal) - b z)) = (s : EReal) :=
        (EReal.coe_toReal hs_ne_top hs_ne_bot).symm
      rw [hs_eq, EReal.coe_lt_coe_iff] at hlt
      have hlt_inf : (⨅ z : E, b z) < ((a - s : ℝ) : EReal) := by
        rw [hm_eq, EReal.coe_lt_coe_iff]; linarith
      obtain ⟨z, hz⟩ := iInf_lt_iff.1 hlt_inf
      have hbz_ne_top : b z ≠ ⊤ := ne_top_of_lt hz
      rw [← EReal.coe_toReal hbz_ne_top (hb_ne_bot z), EReal.coe_lt_coe_iff] at hz
      have hle_s : (a : EReal) - b z ≤ (s : EReal) :=
        hs_eq ▸ le_iSup (fun w ↦ (a : EReal) - b w) z
      rw [← EReal.coe_toReal hbz_ne_top (hb_ne_bot z), ← EReal.coe_sub,
        EReal.coe_le_coe_iff] at hle_s
      linarith

/-! ### Accelerated proximal-gradient subproblem and operator `p^acc_ℓ` -/

section Subproblem

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype ι] [Nonempty ι]

/-- Maximum componentwise Lipschitz constant `L = max_{i ∈ ι} L_i`. -/
def maxLipschitz (L : ι → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty L

/-- Defining formula for `maxLipschitz`. -/
theorem maxLipschitz_def (L : ι → ℝ) :
    maxLipschitz L = Finset.univ.sup' Finset.univ_nonempty L := rfl

/-- Each component Lipschitz constant satisfies `L i ≤ maxLipschitz L`. -/
theorem le_maxLipschitz (L : ι → ℝ) (i : ι) : L i ≤ maxLipschitz L :=
  Finset.le_sup' L (Finset.mem_univ i)

/-- If every `L i > 0`, then `0 < maxLipschitz L`. -/
theorem maxLipschitz_pos {L : ι → ℝ} (hL : ∀ i, 0 < L i) : 0 < maxLipschitz L := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact (hL i).trans_le (le_maxLipschitz L i)

/-- Linearized-plus-nonsmooth subproblem potential
`ψ_{x, y}(z) = max_{i ∈ ι} [⟪gradF_i(y), z - y⟫ + g_i(z) + f_i(y) - F_i(x)]`. -/
def subprobPotential (f : ι → E → ℝ) (gradF : ι → E → E) (g : ι → E → EReal)
    (x y z : E) : EReal :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦
    ((inner ℝ (gradF i y) (z - y) + f i y - (objective f g x i).toReal : ℝ) : EReal) + g i z

/-- Defining formula for `subprobPotential`. -/
theorem subprobPotential_def (f : ι → E → ℝ) (gradF : ι → E → E) (g : ι → E → EReal)
    (x y z : E) :
    subprobPotential f gradF g x y z = Finset.univ.sup' Finset.univ_nonempty fun i ↦
      ((inner ℝ (gradF i y) (z - y) + f i y - (objective f g x i).toReal : ℝ) : EReal) +
        g i z := rfl

/-- Regularized subproblem objective
`φ^acc_ℓ(z; x, y) = subprobPotential f gradF g x y z + (ℓ / 2) * ‖z - y‖ ^ 2`. -/
def accSubprobObj (f : ι → E → ℝ) (gradF : ι → E → E) (g : ι → E → EReal)
    (ℓ : ℝ) (x y z : E) : EReal :=
  subprobPotential f gradF g x y z + ((ℓ / 2 * ‖z - y‖ ^ 2 : ℝ) : EReal)

/-- Defining formula for `accSubprobObj`. -/
theorem accSubprobObj_def (f : ι → E → ℝ) (gradF : ι → E → E) (g : ι → E → EReal)
    (ℓ : ℝ) (x y z : E) :
    accSubprobObj f gradF g ℓ x y z =
      subprobPotential f gradF g x y z + ((ℓ / 2 * ‖z - y‖ ^ 2 : ℝ) : EReal) := rfl

/-- Nonnegative step size `τ = 1 / max 0 ℓ` associated with regularization parameter `ℓ`. -/
def invStepNNReal (ℓ : ℝ) : ℝ≥0 :=
  ⟨(max 0 ℓ)⁻¹, inv_nonneg.2 (le_max_left 0 ℓ)⟩

/-- For `0 < ℓ`, `invStepNNReal ℓ` equals `⟨ℓ⁻¹, inv_nonneg.2 hℓ.le⟩`. -/
theorem invStepNNReal_of_pos {ℓ : ℝ} (hℓ : 0 < ℓ) :
    invStepNNReal ℓ = ⟨ℓ⁻¹, inv_nonneg.2 hℓ.le⟩ := by
  ext
  simp [invStepNNReal, max_eq_right hℓ.le]

/-- Accelerated proximal-gradient mapping `p^acc_ℓ(x, y) = argmin_z φ^acc_ℓ(z; x, y)`, realized via
the Moreau–Yosida proximal operator of `subprobPotential f gradF g x y` with step `τ = 1 / ℓ`. -/
def accProxOp (f : ι → E → ℝ) (gradF : ι → E → E) (g : ι → E → EReal)
    (ℓ : ℝ) (x y : E) : E :=
  VariationalAnalysis.proximalOp (subprobPotential f gradF g x y) (invStepNNReal ℓ) y

/-- When `g i z ≠ ⊥` for all `i`, `subprobPotential f gradF g x y z ≠ ⊥`. -/
theorem subprobPotential_ne_bot {f : ι → E → ℝ} {gradF : ι → E → E} {g : ι → E → EReal}
    (hbot : ∀ i z, g i z ≠ ⊥) (x y z : E) :
    subprobPotential f gradF g x y z ≠ ⊥ := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hle : ((inner ℝ (gradF i y) (z - y) + f i y - (objective f g x i).toReal : ℝ) : EReal) +
      g i z ≤ subprobPotential f gradF g x y z :=
    Finset.le_sup' (f := fun j ↦
      ((inner ℝ (gradF j y) (z - y) + f j y - (objective f g x j).toReal : ℝ) : EReal) + g j z)
      (Finset.mem_univ i)
  intro hb
  rw [hb, le_bot_iff, EReal.add_eq_bot_iff] at hle
  exact hle.elim (EReal.coe_ne_bot _) (hbot i z)

/-- When `z ∈ effDomain g`, `subprobPotential f gradF g x y z ≠ ⊤`. -/
theorem subprobPotential_ne_top_of_mem_effDomain
    {f : ι → E → ℝ} {gradF : ι → E → E} {g : ι → E → EReal}
    {x z : E} (hz : z ∈ effDomain g) (y : E) :
    subprobPotential f gradF g x y z ≠ ⊤ := by
  intro htop
  have hlt : subprobPotential f gradF g x y z < ⊤ := by
    rw [subprobPotential_def, Finset.sup'_lt_iff]
    intro i _
    exact EReal.add_lt_top (EReal.coe_ne_top _) (hz i)
  exact lt_irrefl _ (htop ▸ hlt)

private lemma isProperPotential_subprobPotential
    {f : ι → E → ℝ} {gradF : ι → E → E} {g : ι → E → EReal}
    (hbot : ∀ i z, g i z ≠ ⊥) {x : E} (hx : x ∈ effDomain g) (y : E) :
    VariationalAnalysis.IsProperPotential (subprobPotential f gradF g x y) :=
  ⟨subprobPotential_ne_bot hbot x y, x, subprobPotential_ne_top_of_mem_effDomain hx y⟩

private lemma convex_epigraph_subprobPotential
    {f : ι → E → ℝ} {gradF : ι → E → E} {g : ι → E → EReal}
    (hbot : ∀ i z, g i z ≠ ⊥)
    (hconv : ∀ i, Convex ℝ {q : E × ℝ | g i q.1 ≤ q.2}) (x y : E) :
    Convex ℝ {q : E × ℝ | subprobPotential f gradF g x y q.1 ≤ q.2} := by
  intro p hp q hq a b ha hb hab
  simp only [mem_ofPred_eq, subprobPotential_def, Finset.sup'_le_iff, Finset.mem_univ,
    forall_true_left] at hp hq ⊢
  intro i
  set c : ℝ := f i y - (objective f g x i).toReal - inner ℝ (gradF i y) y
  have hlin (z : E) : inner ℝ (gradF i y) (z - y) + f i y - (objective f g x i).toReal =
      inner ℝ (gradF i y) z + c := by
    rw [inner_sub_right]; dsimp only [c]; ring
  have hpi : g i p.1 ≤ ((p.2 - (inner ℝ (gradF i y) p.1 + c) : ℝ) : EReal) := by
    have h1 := hp i
    rw [hlin p.1] at h1
    have htop_pi : g i p.1 ≠ ⊤ := fun hgt ↦ by
      rw [hgt, EReal.coe_add_top, top_le_iff] at h1
      exact EReal.coe_ne_top _ h1
    rw [← EReal.coe_toReal htop_pi (hbot i p.1), ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
    rw [← EReal.coe_toReal htop_pi (hbot i p.1), EReal.coe_le_coe_iff]
    linarith
  have hqi : g i q.1 ≤ ((q.2 - (inner ℝ (gradF i y) q.1 + c) : ℝ) : EReal) := by
    have h1 := hq i
    rw [hlin q.1] at h1
    have htop_qi : g i q.1 ≠ ⊤ := fun hgt ↦ by
      rw [hgt, EReal.coe_add_top, top_le_iff] at h1
      exact EReal.coe_ne_top _ h1
    rw [← EReal.coe_toReal htop_qi (hbot i q.1), ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
    rw [← EReal.coe_toReal htop_qi (hbot i q.1), EReal.coe_le_coe_iff]
    linarith
  have hcomb := hconv i (x := (p.1, p.2 - (inner ℝ (gradF i y) p.1 + c)))
    (y := (q.1, q.2 - (inner ℝ (gradF i y) q.1 + c))) hpi hqi ha hb hab
  simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Prod.fst_add,
    Prod.smul_fst, Prod.snd_add, Prod.smul_snd] at hcomb ⊢
  have htop_comb : g i (a • p.1 + b • q.1) ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top _) hcomb
  rw [← EReal.coe_toReal htop_comb (hbot i _), EReal.coe_le_coe_iff] at hcomb
  rw [hlin (a • p.1 + b • q.1), ← EReal.coe_toReal htop_comb (hbot i _), ← EReal.coe_add,
    EReal.coe_le_coe_iff]
  rw [inner_add_right, inner_smul_right, inner_smul_right]
  have habc : (a + b) * c = c := by rw [hab, one_mul]
  linarith

private lemma lowerSemicontinuous_subprobPotential
    {f : ι → E → ℝ} {gradF : ι → E → E} {g : ι → E → EReal}
    (hlsc : ∀ i, LowerSemicontinuous (g i)) (x y : E) :
    LowerSemicontinuous (subprobPotential f gradF g x y) := by
  intro z r hr
  change r < subprobPotential f gradF g x y z at hr
  rw [subprobPotential_def, Finset.lt_sup'_iff] at hr
  obtain ⟨i, _, hi⟩ := hr
  let φi : E → EReal := fun w ↦
    ((inner ℝ (gradF i y) (w - y) + f i y - (objective f g x i).toReal : ℝ) : EReal) + g i w
  have hcont_lin : Continuous fun w : E ↦
      inner ℝ (gradF i y) (w - y) + f i y - (objective f g x i).toReal := by
    fun_prop
  have hlsc_i : LowerSemicontinuous φi := by
    intro w s hs
    change s < φi w at hs
    dsimp only [φi] at hs
    rcases eq_or_ne s ⊤ with rfl | hs_top
    · exact absurd hs (not_lt_of_ge le_top)
    · rcases eq_or_ne s ⊥ with rfl | hs_bot
      · have hgi_ne_bot : g i w ≠ ⊥ := fun hgb ↦ by
          rw [hgb, EReal.add_bot] at hs
          exact lt_irrefl _ hs
        have hlt_w : (((g i w).toReal - 1 : ℝ) : EReal) < g i w := by
          rcases eq_or_ne (g i w) ⊤ with hgt | hgt
          · rw [hgt]; exact EReal.coe_lt_top _
          · conv_rhs => rw [← EReal.coe_toReal hgt hgi_ne_bot]
            rw [EReal.coe_lt_coe_iff]; linarith
        filter_upwards [hlsc i w ((g i w).toReal - 1)
          (by simpa only [EReal.coe_sub, EReal.coe_one] using hlt_w)] with u hu
        change ⊥ < φi u
        dsimp only [φi]
        exact bot_lt_iff_ne_bot.2 fun hb ↦ by
          rcases EReal.add_eq_bot_iff.1 hb with h1 | h2
          · exact EReal.coe_ne_bot _ h1
          · rw [h2] at hu; exact not_lt_of_ge bot_le hu
      · set sr : ℝ := s.toReal
        have hsr : (sr : EReal) = s := EReal.coe_toReal hs_top hs_bot
        rw [← hsr] at hs ⊢
        set c : ℝ := inner ℝ (gradF i y) (w - y) + f i y - (objective f g x i).toReal
        have hex_t : ∃ t : ℝ, sr - c < t ∧ (t : EReal) < g i w := by
          rcases eq_or_ne (g i w) ⊤ with hgt | hgt
          · exact ⟨sr - c + 1, by linarith, hgt ▸ EReal.coe_lt_top _⟩
          · have hgi_ne_bot : g i w ≠ ⊥ := fun hgb ↦ by
              rw [hgb, EReal.add_bot] at hs
              exact not_lt_of_ge bot_le hs
            rw [← EReal.coe_toReal hgt hgi_ne_bot, ← EReal.coe_add, EReal.coe_lt_coe_iff] at hs
            refine ⟨(sr - c + (g i w).toReal) / 2, by linarith, ?_⟩
            conv_rhs => rw [← EReal.coe_toReal hgt hgi_ne_bot]
            rw [EReal.coe_lt_coe_iff]; linarith
        obtain ⟨t, ht1, ht2⟩ := hex_t
        have hδ_pos : 0 < t - (sr - c) := sub_pos.2 ht1
        have hcont_ev : ∀ᶠ u in 𝓝 w,
            |(inner ℝ (gradF i y) (u - y) + f i y - (objective f g x i).toReal) - c| <
              t - (sr - c) :=
          Metric.eventually_nhds_iff.2 <|
            Metric.continuousAt_iff.1 hcont_lin.continuousAt (t - (sr - c)) hδ_pos
        filter_upwards [hlsc i w t ht2, hcont_ev] with u hu1 hu2
        change ((sr : ℝ) : EReal) < φi u
        dsimp only [φi]
        have habs := (abs_lt.1 hu2).1
        dsimp only [c] at habs
        have h1 : ((sr : ℝ) : EReal) < ((inner ℝ (gradF i y) (u - y) + f i y -
            (objective f g x i).toReal + t : ℝ) : EReal) := by
          rw [EReal.coe_lt_coe_iff]; linarith
        rw [EReal.coe_add] at h1
        exact h1.trans_le (add_le_add_right hu1.le _)
  filter_upwards [hlsc_i z r hi] with u hu
  exact hu.trans_le (Finset.le_sup' (f := fun j ↦
    ((inner ℝ (gradF j y) (u - y) + f j y - (objective f g x j).toReal : ℝ) : EReal) + g j u)
    (Finset.mem_univ i))

section HilbertSubproblem

variable [CompleteSpace E]

private lemma invStepNNReal_pos {ℓ : ℝ} (hℓ : 0 < ℓ) : 0 < invStepNNReal ℓ := by
  rw [invStepNNReal_of_pos hℓ]
  exact inv_pos.2 hℓ

/-- Global minimizers of `accSubprobObj f gradF g ℓ x y` are characterized uniquely by equality
with `accProxOp f gradF g ℓ x y` for `ℓ > 0` and `x ∈ effDomain g`. -/
theorem isMinOn_accSubprobObj_iff
    {f : ι → E → ℝ} {gradF : ι → E → E} {g : ι → E → EReal}
    (hbot : ∀ i z, g i z ≠ ⊥)
    (hconv : ∀ i, Convex ℝ {q : E × ℝ | g i q.1 ≤ q.2})
    (hlsc : ∀ i, LowerSemicontinuous (g i))
    {ℓ : ℝ} (hℓ : 0 < ℓ) {x : E} (hx : x ∈ effDomain g) (y p : E) :
    IsMinOn (accSubprobObj f gradF g ℓ x y) Set.univ p ↔
      p = accProxOp f gradF g ℓ x y := by
  have hτ := invStepNNReal_pos hℓ
  have hprop := isProperPotential_subprobPotential (f := f) (gradF := gradF) hbot hx y
  have hcv := convex_epigraph_subprobPotential (f := f) (gradF := gradF) hbot hconv x y
  have hl := lowerSemicontinuous_subprobPotential (f := f) (gradF := gradF) hlsc x y
  have hobj_eq : ∀ z : E, accSubprobObj f gradF g ℓ x y z =
      subprobPotential f gradF g x y z +
        ((edist y z ^ 2 / (2 * invStepNNReal ℓ) : ℝ≥0∞) : EReal) := by
    intro z
    rw [accSubprobObj_def, TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ y z, dist_eq_norm,
      norm_sub_rev]
    congr 2
    rw [invStepNNReal_of_pos hℓ]
    change ℓ / 2 * ‖y - z‖ ^ 2 = ‖y - z‖ ^ 2 / (2 * ℓ⁻¹)
    field_simp [hℓ.ne']
  have hmin_iff : IsMinOn (accSubprobObj f gradF g ℓ x y) Set.univ p ↔
      p ∈ TauCeti.moreauYosidaResolvent (subprobPotential f gradF g x y)
        (invStepNNReal ℓ) y := by
    rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn]
    simp only [isMinOn_univ_iff, hobj_eq]
  rw [hmin_iff, VariationalAnalysis.moreauYosidaResolvent_eq_singleton_proximalOp hprop hcv hl hτ y,
    Set.mem_singleton_iff]
  rfl

/-- `accProxOp f gradF g ℓ x y` is a global minimizer of `accSubprobObj f gradF g ℓ x y`
for `ℓ > 0` and `x ∈ effDomain g`. -/
theorem isMinOn_accSubprobObj_accProxOp
    {f : ι → E → ℝ} {gradF : ι → E → E} {g : ι → E → EReal}
    (hbot : ∀ i z, g i z ≠ ⊥)
    (hconv : ∀ i, Convex ℝ {q : E × ℝ | g i q.1 ≤ q.2})
    (hlsc : ∀ i, LowerSemicontinuous (g i))
    {ℓ : ℝ} (hℓ : 0 < ℓ) {x : E} (hx : x ∈ effDomain g) (y : E) :
    IsMinOn (accSubprobObj f gradF g ℓ x y) Set.univ (accProxOp f gradF g ℓ x y) :=
  (isMinOn_accSubprobObj_iff hbot hconv hlsc hℓ hx y (accProxOp f gradF g ℓ x y)).2 rfl

/-- Existence and uniqueness of a global minimizer of `accSubprobObj f gradF g ℓ x y`
for `ℓ > 0` and `x ∈ effDomain g`. -/
theorem existsUnique_isMinOn_accSubprobObj
    {f : ι → E → ℝ} {gradF : ι → E → E} {g : ι → E → EReal}
    (hbot : ∀ i z, g i z ≠ ⊥)
    (hconv : ∀ i, Convex ℝ {q : E × ℝ | g i q.1 ≤ q.2})
    (hlsc : ∀ i, LowerSemicontinuous (g i))
    {ℓ : ℝ} (hℓ : 0 < ℓ) {x : E} (hx : x ∈ effDomain g) (y : E) :
    ∃! p : E, IsMinOn (accSubprobObj f gradF g ℓ x y) Set.univ p :=
  ⟨accProxOp f gradF g ℓ x y,
    isMinOn_accSubprobObj_accProxOp hbot hconv hlsc hℓ hx y,
    fun p hp ↦ (isMinOn_accSubprobObj_iff hbot hconv hlsc hℓ hx y p).1 hp⟩

/-- The accelerated proximal point `accProxOp f gradF g ℓ x y` lies in `effDomain g`. -/
theorem accProxOp_mem_effDomain
    {f : ι → E → ℝ} {gradF : ι → E → E} {g : ι → E → EReal}
    (hbot : ∀ i z, g i z ≠ ⊥)
    (hconv : ∀ i, Convex ℝ {q : E × ℝ | g i q.1 ≤ q.2})
    (hlsc : ∀ i, LowerSemicontinuous (g i))
    {ℓ : ℝ} (hℓ : 0 < ℓ) {x : E} (hx : x ∈ effDomain g) (y : E) :
    accProxOp f gradF g ℓ x y ∈ effDomain g := by
  have hτ := invStepNNReal_pos hℓ
  have hprop := isProperPotential_subprobPotential (f := f) (gradF := gradF) hbot hx y
  have hcv := convex_epigraph_subprobPotential (f := f) (gradF := gradF) hbot hconv x y
  have hl := lowerSemicontinuous_subprobPotential (f := f) (gradF := gradF) hlsc x y
  have htop := VariationalAnalysis.apply_proximalOp_ne_top hprop hcv hl hτ y
  intro i hgi
  apply htop
  rw [subprobPotential_def, eq_top_iff]
  calc
    (⊤ : EReal) = ((inner ℝ (gradF i y) (accProxOp f gradF g ℓ x y - y) + f i y -
        (objective f g x i).toReal : ℝ) : EReal) + g i (accProxOp f gradF g ℓ x y) := by
      rw [hgi, EReal.coe_add_top]
    _ ≤ Finset.univ.sup' Finset.univ_nonempty fun j ↦
        ((inner ℝ (gradF j y) (accProxOp f gradF g ℓ x y - y) + f j y -
          (objective f g x j).toReal : ℝ) : EReal) + g j (accProxOp f gradF g ℓ x y) :=
      Finset.le_sup' (f := fun j ↦
        ((inner ℝ (gradF j y) (accProxOp f gradF g ℓ x y - y) + f j y -
          (objective f g x j).toReal : ℝ) : EReal) + g j (accProxOp f gradF g ℓ x y))
        (Finset.mem_univ i)

/-- Variational subgradient inequality for `p = accProxOp f gradF g ℓ x y`: for every
`z ∈ effDomain g`,
`(subprobPotential f gradF g x y p).toReal + ℓ * ⟪z - p, y - p⟫ ≤
  (subprobPotential f gradF g x y z).toReal`. -/
theorem subprobPotential_add_inner_le
    {f : ι → E → ℝ} {gradF : ι → E → E} {g : ι → E → EReal}
    (hbot : ∀ i z, g i z ≠ ⊥)
    (hconv : ∀ i, Convex ℝ {q : E × ℝ | g i q.1 ≤ q.2})
    (hlsc : ∀ i, LowerSemicontinuous (g i))
    {ℓ : ℝ} (hℓ : 0 < ℓ) {x : E} (hx : x ∈ effDomain g) (y : E)
    {z : E} (hz : z ∈ effDomain g) :
    (subprobPotential f gradF g x y (accProxOp f gradF g ℓ x y)).toReal +
      ℓ * inner ℝ (z - accProxOp f gradF g ℓ x y) (y - accProxOp f gradF g ℓ x y) ≤
    (subprobPotential f gradF g x y z).toReal := by
  have hτ := invStepNNReal_pos hℓ
  have hprop := isProperPotential_subprobPotential (f := f) (gradF := gradF) hbot hx y
  have hcv := convex_epigraph_subprobPotential (f := f) (gradF := gradF) hbot hconv x y
  have hl := lowerSemicontinuous_subprobPotential (f := f) (gradF := gradF) hlsc x y
  have hsub := VariationalAnalysis.smul_sub_proximalOp_mem_subdifferential hprop hcv hl hτ y
  have hp_mem := accProxOp_mem_effDomain (f := f) (gradF := gradF) hbot hconv hlsc hℓ hx y
  have hp_top :=
    subprobPotential_ne_top_of_mem_effDomain (f := f) (gradF := gradF) (x := x) hp_mem y
  have hz_top := subprobPotential_ne_top_of_mem_effDomain (f := f) (gradF := gradF) (x := x) hz y
  have hineq := (TauCeti.mem_subdifferential_iff_forall_toReal_add_le
    _ hprop.ne_bot hp_top).1 hsub z hz_top
  change (subprobPotential f gradF g x y (accProxOp f gradF g ℓ x y)).toReal +
      inner ℝ (z - accProxOp f gradF g ℓ x y)
        (((invStepNNReal ℓ : ℝ))⁻¹ • (y - accProxOp f gradF g ℓ x y)) ≤
    (subprobPotential f gradF g x y z).toReal at hineq
  rw [real_inner_smul_right] at hineq
  have hτinv : ((invStepNNReal ℓ : ℝ))⁻¹ = ℓ := by
    rw [invStepNNReal_of_pos hℓ]
    exact inv_inv ℓ
  rwa [hτinv] at hineq

/-- Fixed-point characterization of weak Pareto optimality on `effDomain g`:
`y ∈ weakParetoOpt f g ↔ ∃ x ∈ effDomain g, accProxOp f gradF g ℓ x y = y`. -/
theorem mem_weakParetoOpt_iff_exists_accProxOp_eq
    {f : ι → E → ℝ} {gradF : ι → E → E} {g : ι → E → EReal} {L : ι → ℝ}
    (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hf_lip : ∀ i, TauCeti.HasLipschitzGrad (L i) (f i) (gradF i))
    (hbot : ∀ i z, g i z ≠ ⊥)
    (hconv : ∀ i, Convex ℝ {q : E × ℝ | g i q.1 ≤ q.2})
    (hlsc : ∀ i, LowerSemicontinuous (g i))
    {ℓ : ℝ} (hℓ : 0 < ℓ) {y : E} (hy : y ∈ effDomain g) :
    y ∈ weakParetoOpt f g ↔ ∃ x ∈ effDomain g, accProxOp f gradF g ℓ x y = y := by
  have hτ := invStepNNReal_pos hℓ
  constructor
  · intro hy_opt
    refine ⟨y, hy, ?_⟩
    have hprop := isProperPotential_subprobPotential (f := f) (gradF := gradF) hbot hy y
    have hcv := convex_epigraph_subprobPotential (f := f) (gradF := gradF) hbot hconv y y
    have hl := lowerSemicontinuous_subprobPotential (f := f) (gradF := gradF) hlsc y y
    change VariationalAnalysis.proximalOp (subprobPotential f gradF g y y)
      (invStepNNReal ℓ) y = y
    rw [VariationalAnalysis.proximalOp_eq_self_iff_isMinOn hprop hcv hl hτ, isMinOn_univ_iff]
    intro z
    have hpsi_y : subprobPotential f gradF g y y y = 0 := by
      rw [subprobPotential_def]
      refine le_antisymm ?_ ?_
      · rw [Finset.sup'_le_iff]
        intro i _
        conv_lhs => rw [← EReal.coe_toReal (hy i) (hbot i y)]
        rw [sub_self, inner_zero_right, zero_add,
          objective_eq_coe_of_mem_effDomain hbot hy i, EReal.toReal_coe, ← EReal.coe_add,
          ← EReal.coe_zero, EReal.coe_le_coe_iff]
        linarith
      · obtain ⟨i⟩ := ‹Nonempty ι›
        refine le_trans ?_ (Finset.le_sup' (f := fun j ↦
          ((inner ℝ (gradF j y) (y - y) + f j y - (objective f g y j).toReal : ℝ) : EReal) + g j y)
          (Finset.mem_univ i))
        conv_rhs => rw [← EReal.coe_toReal (hy i) (hbot i y)]
        rw [sub_self, inner_zero_right, zero_add,
          objective_eq_coe_of_mem_effDomain hbot hy i, EReal.toReal_coe, ← EReal.coe_add,
          ← EReal.coe_zero, EReal.coe_le_coe_iff]
        linarith
    rw [hpsi_y]
    by_contra! hlt
    rcases eq_or_ne (subprobPotential f gradF g y y z) ⊤ with hzt | hzt
    · rw [hzt] at hlt; exact not_lt_of_ge le_top hlt
    · have hz : z ∈ effDomain g := fun i hgi ↦ hzt <| by
        rw [subprobPotential_def, eq_top_iff]
        calc
          (⊤ : EReal) = ((inner ℝ (gradF i y) (z - y) + f i y -
              (objective f g y i).toReal : ℝ) : EReal) + g i z := by
            rw [hgi, EReal.coe_add_top]
          _ ≤ Finset.univ.sup' Finset.univ_nonempty fun j ↦
              ((inner ℝ (gradF j y) (z - y) + f j y -
                (objective f g y j).toReal : ℝ) : EReal) + g j z :=
            Finset.le_sup' (f := fun j ↦
              ((inner ℝ (gradF j y) (z - y) + f j y -
                (objective f g y j).toReal : ℝ) : EReal) + g j z)
              (Finset.mem_univ i)
      rw [subprobPotential_def, Finset.sup'_lt_iff] at hlt
      have hneg_i : ∀ i : ι,
          inner ℝ (gradF i y) (z - y) + (g i z).toReal - (g i y).toReal < 0 := by
        intro i
        have hi := hlt i (Finset.mem_univ i)
        rw [objective_eq_coe_of_mem_effDomain hbot hy i, EReal.toReal_coe,
          ← EReal.coe_toReal (hz i) (hbot i z), ← EReal.coe_add, ← EReal.coe_zero,
          EReal.coe_lt_coe_iff] at hi
        linarith
      let δ : ℝ := -(Finset.univ.sup' Finset.univ_nonempty fun i ↦
        inner ℝ (gradF i y) (z - y) + (g i z).toReal - (g i y).toReal)
      have hδ_pos : 0 < δ := by
        dsimp only [δ]
        rw [neg_pos, Finset.sup'_lt_iff]
        intro i _
        exact hneg_i i
      let Lmax : ℝ := maxLipschitz L
      have hLmax_nonneg : 0 ≤ Lmax := by
        obtain ⟨i⟩ := ‹Nonempty ι›
        exact (hf_lip i).nonneg.trans (le_maxLipschitz L i)
      let t : ℝ := min (1 / 2) (δ / ((Lmax + 1) * ‖z - y‖ ^ 2 + 1))
      have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hδ_pos (by positivity))
      have ht_lt_one : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
      let w : E := (1 - t) • y + t • z
      have hw_sub : w - y = t • (z - y) := by dsimp only [w]; module
      have hw_mem : w ∈ effDomain g := by
        intro i
        have hcomb := TauCeti.le_coe_of_convex_epigraph (hconv i) (hy i) (hz i)
          (sub_nonneg.2 ht_lt_one.le) ht_pos.le (sub_add_cancel 1 t)
        exact ne_top_of_le_ne_top (EReal.coe_ne_top _) hcomb
      refine mem_weakParetoOpt_iff.1 hy_opt w fun i ↦ ?_
      rw [objective_eq_coe_of_mem_effDomain hbot hw_mem i,
        objective_eq_coe_of_mem_effDomain hbot hy i, EReal.coe_lt_coe_iff]
      have hcomb := TauCeti.le_coe_of_convex_epigraph (hconv i) (hy i) (hz i)
        (sub_nonneg.2 ht_lt_one.le) ht_pos.le (sub_add_cancel 1 t)
      rw [← EReal.coe_toReal (hw_mem i) (hbot i w), EReal.coe_le_coe_iff] at hcomb
      have hdesc := (hf_lip i).apply_le_add_inner_add_div_norm_sq y w
      rw [hw_sub, real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht_pos.le, mul_pow] at hdesc
      have hLi : L i ≤ Lmax := le_maxLipschitz L i
      have hquad : L i / 2 * (t ^ 2 * ‖z - y‖ ^ 2) ≤ (Lmax + 1) * ‖z - y‖ ^ 2 * t ^ 2 := by
        have h1 : L i / 2 ≤ Lmax + 1 := by linarith
        have h2 : 0 ≤ t ^ 2 * ‖z - y‖ ^ 2 := by positivity
        nlinarith
      have hneg_bound : inner ℝ (gradF i y) (z - y) + (g i z).toReal - (g i y).toReal ≤ -δ := by
        dsimp only [δ]
        linarith [Finset.le_sup' (f := fun j ↦
          inner ℝ (gradF j y) (z - y) + (g j z).toReal - (g j y).toReal) (Finset.mem_univ i)]
      have ht_bound : t * ((Lmax + 1) * ‖z - y‖ ^ 2 + 1) ≤ δ :=
        (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
      have ht_quad : (Lmax + 1) * ‖z - y‖ ^ 2 * t ^ 2 < t * δ := by
        have h1 : (Lmax + 1) * ‖z - y‖ ^ 2 * t < δ := by nlinarith
        nlinarith
      nlinarith
  · rintro ⟨x, hx, hfix⟩
    have hprop := isProperPotential_subprobPotential (f := f) (gradF := gradF) hbot hx y
    have hcv := convex_epigraph_subprobPotential (f := f) (gradF := gradF) hbot hconv x y
    have hl := lowerSemicontinuous_subprobPotential (f := f) (gradF := gradF) hlsc x y
    change VariationalAnalysis.proximalOp (subprobPotential f gradF g x y)
      (invStepNNReal ℓ) y = y at hfix
    have hmin := (VariationalAnalysis.proximalOp_eq_self_iff_isMinOn hprop hcv hl hτ).1 hfix
    rw [isMinOn_univ_iff] at hmin
    rw [mem_weakParetoOpt_iff]
    intro z hlt
    have hz : z ∈ effDomain g := fun i hgi ↦ by
      have hi := hlt i
      rw [objective_def, hgi, EReal.coe_add_top] at hi
      exact not_lt_of_ge le_top hi
    have hlt_psi : subprobPotential f gradF g x y z < subprobPotential f gradF g x y y := by
      have hy_top :=
        subprobPotential_ne_top_of_mem_effDomain (f := f) (gradF := gradF) (x := x) hy y
      have hy_bot := hprop.ne_bot y
      rw [← EReal.coe_toReal hy_top hy_bot, subprobPotential_def, Finset.sup'_lt_iff]
      intro i _
      have hi := hlt i
      rw [objective_eq_coe_of_mem_effDomain hbot hz i,
        objective_eq_coe_of_mem_effDomain hbot hy i, EReal.coe_lt_coe_iff] at hi
      have hconv_i := (hf_conv i).add_inner_le_of_hasFDerivAt ((hf_lip i).hasFDerivAt y) z
      have hle_yi :
          ((inner ℝ (gradF i y) (y - y) + f i y - (objective f g x i).toReal : ℝ) : EReal) +
            g i y ≤ subprobPotential f gradF g x y y :=
        Finset.le_sup' (f := fun j ↦
          ((inner ℝ (gradF j y) (y - y) + f j y - (objective f g x j).toReal : ℝ) : EReal) + g j y)
          (Finset.mem_univ i)
      rw [sub_self, inner_zero_right, zero_add, ← EReal.coe_toReal (hy i) (hbot i y),
        ← EReal.coe_add, ← EReal.coe_toReal hy_top hy_bot, EReal.coe_le_coe_iff] at hle_yi
      rw [← EReal.coe_toReal (hz i) (hbot i z), ← EReal.coe_add, EReal.coe_lt_coe_iff]
      linarith
    exact not_lt_of_ge (hmin z) hlt_psi

/-- Global fixed-point characterization of weak Pareto optimal points in `effDomain g`:
`y ∈ weakParetoOpt f g ∩ effDomain g ↔ ∃ x ∈ effDomain g, accProxOp f gradF g ℓ x y = y`. -/
theorem mem_weakParetoOpt_inter_effDomain_iff_exists_accProxOp_eq
    {f : ι → E → ℝ} {gradF : ι → E → E} {g : ι → E → EReal} {L : ι → ℝ}
    (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i))
    (hf_lip : ∀ i, TauCeti.HasLipschitzGrad (L i) (f i) (gradF i))
    (hbot : ∀ i z, g i z ≠ ⊥)
    (hconv : ∀ i, Convex ℝ {q : E × ℝ | g i q.1 ≤ q.2})
    (hlsc : ∀ i, LowerSemicontinuous (g i))
    {ℓ : ℝ} (hℓ : 0 < ℓ) (y : E) :
    y ∈ weakParetoOpt f g ∩ effDomain g ↔ ∃ x ∈ effDomain g, accProxOp f gradF g ℓ x y = y := by
  constructor
  · intro hy
    exact (mem_weakParetoOpt_iff_exists_accProxOp_eq hf_conv hf_lip hbot hconv hlsc hℓ hy.2).1 hy.1
  · rintro ⟨x, hx, hfix⟩
    have hy : y ∈ effDomain g :=
      hfix ▸ accProxOp_mem_effDomain (f := f) (gradF := gradF) hbot hconv hlsc hℓ hx y
    exact ⟨(mem_weakParetoOpt_iff_exists_accProxOp_eq hf_conv hf_lip hbot hconv hlsc hℓ hy).2
      ⟨x, hx, hfix⟩, hy⟩

end HilbertSubproblem

end Subproblem

/-! ### Bounded level-set radius assumption -/

section BoundedLevelRadius

variable {E ι : Type*} [NormedAddCommGroup E]

/-- Level-set radius `R = sup_{F* ∈ F(X* ∩ L_F(F(x⁰)))} inf_{z ∈ F⁻¹({F*})} ‖z - x⁰‖²`. -/
def levelRadius (f : ι → E → ℝ) (g : ι → E → EReal) (x₀ : E) : ℝ :=
  sSup {r : ℝ | ∃ FStar ∈ objective f g '' (weakParetoOpt f g ∩ levelSet f g (objective f g x₀)),
    r = sInf {d : ℝ | ∃ z : E, objective f g z = FStar ∧ d = ‖z - x₀‖ ^ 2}}

/-- Bounded level-set radius condition: every `x ∈ L_F(F(x⁰))` is dominated by some `x* ∈ X*`,
and the set of squared-distance fiber infima over `F(X* ∩ L_F(F(x⁰)))` is bounded above. -/
def HasBoundedLevelRadius (f : ι → E → ℝ) (g : ι → E → EReal) (x₀ : E) : Prop :=
  (∀ x ∈ levelSet f g (objective f g x₀),
    ∃ xStar ∈ weakParetoOpt f g, ∀ i, objective f g xStar i ≤ objective f g x i) ∧
  BddAbove {r : ℝ |
    ∃ FStar ∈ objective f g '' (weakParetoOpt f g ∩ levelSet f g (objective f g x₀)),
    r = sInf {d : ℝ | ∃ z : E, objective f g z = FStar ∧ d = ‖z - x₀‖ ^ 2}}

/-- Defining equivalence for `HasBoundedLevelRadius`. -/
theorem hasBoundedLevelRadius_iff (f : ι → E → ℝ) (g : ι → E → EReal) (x₀ : E) :
    HasBoundedLevelRadius f g x₀ ↔
      (∀ x ∈ levelSet f g (objective f g x₀),
        ∃ xStar ∈ weakParetoOpt f g, ∀ i, objective f g xStar i ≤ objective f g x i) ∧
      BddAbove {r : ℝ |
        ∃ FStar ∈ objective f g '' (weakParetoOpt f g ∩ levelSet f g (objective f g x₀)),
        r = sInf {d : ℝ | ∃ z : E, objective f g z = FStar ∧ d = ‖z - x₀‖ ^ 2}} := Iff.rfl

/-- Under `HasBoundedLevelRadius f g x₀`, `0 ≤ levelRadius f g x₀`. -/
theorem levelRadius_nonneg {f : ι → E → ℝ} {g : ι → E → EReal} {x₀ : E}
    (hb : HasBoundedLevelRadius f g x₀) : 0 ≤ levelRadius f g x₀ := by
  have hx₀_mem : x₀ ∈ levelSet f g (objective f g x₀) := fun _ ↦ le_rfl
  obtain ⟨xStar, hxStar_opt, hxStar_le⟩ := hb.1 x₀ hx₀_mem
  have hxStar_lvl : xStar ∈ levelSet f g (objective f g x₀) := hxStar_le
  set r₀ : ℝ :=
    sInf {d : ℝ | ∃ z : E, objective f g z = objective f g xStar ∧ d = ‖z - x₀‖ ^ 2}
  have hr₀_mem : r₀ ∈ {r : ℝ |
      ∃ FStar ∈ objective f g '' (weakParetoOpt f g ∩ levelSet f g (objective f g x₀)),
      r = sInf {d : ℝ | ∃ z : E, objective f g z = FStar ∧ d = ‖z - x₀‖ ^ 2}} :=
    ⟨objective f g xStar, ⟨xStar, ⟨hxStar_opt, hxStar_lvl⟩, rfl⟩, rfl⟩
  have hr₀_nonneg : 0 ≤ r₀ := by
    refine Real.sInf_nonneg ?_
    rintro d ⟨z, _, rfl⟩
    exact sq_nonneg _
  exact hr₀_nonneg.trans (le_csSup hb.2 hr₀_mem)

end BoundedLevelRadius

end Papers.arxiv_2205_05262
