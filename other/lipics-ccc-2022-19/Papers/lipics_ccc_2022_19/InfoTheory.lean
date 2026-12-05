/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Lecomte, Prasanna Ramakrishnan, and
   Li-Yang Tan, "The Composition Complexity of Majority", lipics-ccc-2022-19, DOI:
   https://doi.org/10.4230/LIPIcs.CCC.2022.19. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_ccc_2022_19.Defs
import CslibFrontier.Probability.Divergence
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.StatisticalDistance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Information Theory Foundations for "The Composition Complexity of Majority"

This module formalizes the information-theoretic toolkit of Section 2.3 and Section 5.2 of
Lecomte, Ramakrishnan, and Tan (CCC 2022).

## Main results

- Binary entropy (`binEntropy`) API and the Pinsker quadratic upper bound
  `binEntropy_le_one_sub_two_sq`: `H_2(p) ≤ 1 - 2(1/2 - p)^2`.
- Fact 16 (`entropy_bounds_fact16`, `entropy_eq_log_card_iff`): entropy bounds and uniformity
  tightness.
- Fact 17 (`entropy_pair_le_add`, `entropy_pair_eq_add_iff`, `conditionalEntropy_pair_le_add`,
  `entropy_pi_le_sum`, `conditionalEntropy_pi_le_sum`): pair and product subadditivity with
  equality iff independence.
- Fact 18 (`conditionalEntropy_map_eq_zero`, `conditionalEntropy_le_of_comp`): deterministic
  dependence and data-processing monotonicity for conditional entropy.
- Definition 19 and Fact 20 (`mutualInfo_eq_entropy_sub_cond`, `mutualInfo_eq_snd_sub_cond`,
  `mutualInfo_symm`, `mutualInfo_nonneg`): mutual information identities, symmetry, and
  nonnegativity.
- Auxiliary uniform-distribution and mutual-information helpers (`entropy_uniformOfFinset`,
  `entropy_uniform_coord`, `mutualInfo_map_bits_le`, `mutualInfo_map_ge_entropy_sub_sum`,
  `mutualInfo_uniform_coord_eq_one_sub`) used in Sections 3, 4, and 5.

All proofs use standard Lean axioms via `Cslib.Probability.PMF` and Mathlib.
-/

public section

namespace Papers.lipics_ccc_2022_19

open Cslib.Probability.PMF
open scoped ENNReal

/-! ### Binary entropy API and quadratic upper bound -/

/-- Binary entropy vanishes at `0`. -/
@[simp]
theorem binEntropy_zero : binEntropy 0 = 0 := by
  simp [binEntropy_eq]

/-- Binary entropy vanishes at `1`. -/
@[simp]
theorem binEntropy_one : binEntropy 1 = 0 := by
  simp [binEntropy_eq]

/-- Binary entropy equals `1` at `1 / 2`. -/
theorem binEntropy_half : binEntropy (1 / 2) = 1 := by
  rw [binEntropy_eq]
  have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [hhalf, one_div, Real.logb_inv, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  ring

/-- Binary entropy is symmetric under `p ↦ 1 - p`. -/
theorem binEntropy_symm (p : ℝ) : binEntropy (1 - p) = binEntropy p := by
  simp only [binEntropy_eq, sub_sub_cancel]
  ring

/-- The Shannon entropy of any `PMF Bool` equals the binary entropy of its `true` probability. -/
theorem entropy_bool_eq_binEntropy (p : PMF Bool) : entropy p = binEntropy (p true).toReal := by
  have hsum : (p true).toReal + (p false).toReal = 1 := by
    have h := sum_toReal p
    simpa [Fintype.sum_bool] using h
  have hfalse : (p false).toReal = 1 - (p true).toReal := by linarith
  rw [entropy_eq_sum_surprisal, Fintype.sum_bool, binEntropy_eq]
  simp only [surprisal, hfalse]
  ring

/-- Construct a Bernoulli `PMF Bool` with `true` probability `p ∈ [0, 1]`. -/
private noncomputable def bernoulliPMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF Bool :=
  ⟨fun b => if b then ENNReal.ofReal p else ENNReal.ofReal (1 - p), by
    convert hasSum_fintype
      (fun b : Bool => if b then ENNReal.ofReal p else ENNReal.ofReal (1 - p))
    rw [Fintype.sum_bool]
    simp [← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1)]⟩

private theorem bernoulliPMF_true_toReal {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliPMF p hp0 hp1 true).toReal = p := by
  change (ENNReal.ofReal p).toReal = p
  exact ENNReal.toReal_ofReal hp0

/-- Binary entropy is nonnegative on `[0, 1]`. -/
theorem binEntropy_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ binEntropy p := by
  rw [← bernoulliPMF_true_toReal hp0 hp1, ← entropy_bool_eq_binEntropy]
  exact entropy_nonneg _

/-- Quadratic upper bound `H_2(p) ≤ 1 - 2(1/2 - p)^2` on `[0, 1]`, derived from Pinsker's
inequality and `log 2 ≤ 1`. -/
theorem binEntropy_le_one_sub_two_sq {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binEntropy p ≤ 1 - 2 * (1 / 2 - p) ^ 2 := by
  let P : PMF Bool := bernoulliPMF p hp0 hp1
  let : MeasurableSpace Bool := ⊤
  have hP : entropy P = binEntropy p := by
    rw [entropy_bool_eq_binEntropy, bernoulliPMF_true_toReal hp0 hp1]
  have hent := entropy_eq_logb_card_sub_klDiv P
  have hcard : Real.logb 2 (Fintype.card Bool : ℝ) = 1 := by simp
  have hsup : P.support ⊆ (uniformOfFintype Bool).support := fun _ _ => by simp
  have hpinsker : 2 * dist P (uniformOfFintype Bool) ^ 2 ≤
      (InformationTheory.klDiv P.toMeasure (uniformOfFintype Bool).toMeasure).toReal := by
    rw [toReal_klDiv_toMeasure hsup]
    exact two_mul_dist_sq_le_sum_mul_log_div hsup
  have hdist : dist P (uniformOfFintype Bool) ^ 2 = (1 / 2 - p) ^ 2 := by
    rw [dist_uniformOfFintype_bool, bernoulliPMF_true_toReal hp0 hp1, sq_abs]
    ring
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hkl_nonneg : 0 ≤
      (InformationTheory.klDiv P.toMeasure (uniformOfFintype Bool).toMeasure).toReal :=
    ENNReal.toReal_nonneg
  have hdiv :
      (InformationTheory.klDiv P.toMeasure (uniformOfFintype Bool).toMeasure).toReal ≤
      (InformationTheory.klDiv P.toMeasure (uniformOfFintype Bool).toMeasure).toReal /
        Real.log 2 := by
    rw [le_div_iff₀ hlog2_pos]
    exact mul_le_of_le_one_right hkl_nonneg hlog2_le
  rw [hP, hcard] at hent
  rw [hdist] at hpinsker
  linarith

/-- Binary entropy is at most `1` on `[0, 1]`. -/
theorem binEntropy_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : binEntropy p ≤ 1 := by
  linarith [binEntropy_le_one_sub_two_sq hp0 hp1, sq_nonneg (1 / 2 - p)]

/-! ### Section 2.3: Facts 16, 17, 18, and 20 -/

/-- Basic entropy bounds: `0 ≤ H[X | Y] ≤ H[X] ≤ log₂ |α|` (Fact 16). -/
theorem entropy_bounds_fact16 {α β : Type*} [Fintype α] [Finite β] (joint : PMF (β × α)) :
    0 ≤ conditionalEntropy joint ∧
      conditionalEntropy joint ≤ entropy (joint.map Prod.snd) ∧
      entropy (joint.map Prod.snd) ≤ Real.logb 2 (Fintype.card α) :=
  ⟨conditionalEntropy_nonneg joint, conditionalEntropy_le_entropy_map_snd joint,
    entropy_le_log_card _⟩

/-- Entropy reaches `log₂ |α|` if and only if the distribution is uniform on `α` (Fact 16). -/
theorem entropy_eq_log_card_iff {α : Type*} [Fintype α] [Nonempty α] (p : PMF α) :
    entropy p = Real.logb 2 (Fintype.card α) ↔ p = uniformOfFintype α := by
  let : MeasurableSpace α := ⊤
  have hsup : p.support ⊆ (uniformOfFintype α).support := fun _ _ => by simp
  rw [entropy_eq_logb_card_sub_klDiv p, sub_eq_self, div_eq_zero_iff,
    or_iff_left (Real.log_pos (by norm_num)).ne', ENNReal.toReal_eq_zero_iff,
    or_iff_left (klDiv_toMeasure_ne_top_iff.mpr hsup), InformationTheory.klDiv_eq_zero_iff]
  exact PMF.toMeasure_injective.eq_iff

/-- Subadditivity of entropy for a pair of finite random variables (Fact 17). -/
theorem entropy_pair_le_add {α β : Type*} [Finite α] [Finite β] (joint : PMF (α × β)) :
    entropy joint ≤ entropy (joint.map Prod.fst) + entropy (joint.map Prod.snd) :=
  entropy_le_entropy_map_fst_add_entropy_map_snd joint

/-- Pairwise entropy subadditivity holds with equality if and only if the two components are
independent (Fact 17). -/
theorem entropy_pair_eq_add_iff {α β : Type*} [Finite α] [Finite β] (joint : PMF (α × β)) :
    entropy joint = entropy (joint.map Prod.fst) + entropy (joint.map Prod.snd) ↔
      ∀ a b, joint (a, b) = joint.map Prod.fst a * joint.map Prod.snd b := by
  rw [entropy_eq_entropy_map_fst_add_entropy_map_snd_iff joint, PMF.ext_iff, Prod.forall]
  simp only [bind_map_prodMk_apply]

/-- Conditional subadditivity of entropy for a pair conditioned on a third variable (Fact 17). -/
theorem conditionalEntropy_pair_le_add {α β γ : Type*} [Finite α] [Finite β] [Finite γ]
    (joint : PMF (γ × (α × β))) :
    conditionalEntropy joint ≤
      conditionalEntropy (joint.map fun x => (x.1, x.2.1)) +
        conditionalEntropy (joint.map fun x => (x.1, x.2.2)) := by
  let reassoc : γ × (α × β) → (γ × α) × β := fun x => ((x.1, x.2.1), x.2.2)
  have hinj : Function.Injective reassoc := fun x y h => by
    rcases x with ⟨c₁, a₁, b₁⟩
    rcases y with ⟨c₂, a₂, b₂⟩
    simp only [reassoc, Prod.mk.injEq] at h
    exact Prod.ext h.1.1 (Prod.ext h.1.2 h.2)
  have h1 : entropy (joint.map reassoc) = entropy joint := entropy_map_of_injective joint hinj
  have h2 : conditionalEntropy (joint.map reassoc) ≤
      conditionalEntropy ((joint.map reassoc).map fun pair => (pair.1.1, pair.2)) :=
    conditionalEntropy_map_fst_ge (joint.map reassoc) Prod.fst
  have hfst : (joint.map reassoc).map Prod.fst = joint.map fun x => (x.1, x.2.1) := by
    rw [PMF.map_comp]; rfl
  have hmap : (joint.map reassoc).map (fun pair => (pair.1.1, pair.2)) =
      joint.map fun x => (x.1, x.2.2) := by
    rw [PMF.map_comp]; rfl
  have hfst' : (joint.map fun x => (x.1, x.2.1)).map Prod.fst = joint.map Prod.fst := by
    rw [PMF.map_comp]; rfl
  rw [conditionalEntropy, h1, hfst, hmap] at h2
  rw [conditionalEntropy, conditionalEntropy, hfst']
  linarith

/-- Subadditivity of entropy for an `m`-tuple of finite random variables (Fact 17). -/
theorem entropy_pi_le_sum {m : ℕ} {β : Type*} [Finite β] (p : PMF (Fin m → β)) :
    entropy p ≤ ∑ j : Fin m, entropy (p.map fun v => v j) := by
  induction m with
  | zero =>
    have hsub : p.support.Subsingleton := fun _ _ _ _ => Subsingleton.elim _ _
    simp [entropy_eq_zero_of_subsingleton_support p hsub]
  | succ m ih =>
    let split : (Fin (m + 1) → β) → β × (Fin m → β) := fun v => (v 0, fun j => v j.succ)
    have hinj : Function.Injective split := fun u v h => by
      funext i
      refine Fin.cases ?_ ?_ i
      · exact congrArg Prod.fst h
      · intro j
        exact congrFun (congrArg Prod.snd h) j
    have hpair := entropy_pair_le_add (p.map split)
    rw [entropy_map_of_injective p hinj, PMF.map_comp, PMF.map_comp] at hpair
    simp only [Function.comp_def, split] at hpair
    have htail := ih (p.map fun v j => v j.succ)
    simp only [PMF.map_comp, Function.comp_def] at htail
    rw [Fin.sum_univ_succ]
    linarith

/-- Conditional subadditivity of entropy for an `m`-tuple of finite random variables (Fact 17). -/
theorem conditionalEntropy_pi_le_sum {m : ℕ} {α β : Type*} [Finite α] [Finite β]
    (joint : PMF (α × (Fin m → β))) :
    conditionalEntropy joint ≤
      ∑ j : Fin m, conditionalEntropy (joint.map fun pair => (pair.1, pair.2 j)) := by
  induction m with
  | zero =>
    have hinj : Function.Injective (Prod.fst : α × (Fin 0 → β) → α) := fun x y h =>
      Prod.ext h (Subsingleton.elim _ _)
    simp [conditionalEntropy, entropy_map_of_injective joint hinj]
  | succ m ih =>
    let split : α × (Fin (m + 1) → β) → α × (β × (Fin m → β)) :=
      fun pair => (pair.1, (pair.2 0, fun j => pair.2 j.succ))
    have hinj : Function.Injective split := fun x y h => by
      rcases x with ⟨a₁, u⟩
      rcases y with ⟨a₂, v⟩
      simp only [split, Prod.mk.injEq] at h
      refine Prod.ext h.1 ?_
      funext i
      refine Fin.cases h.2.1 (fun j => congrFun h.2.2 j) i
    have hcond : conditionalEntropy (joint.map split) = conditionalEntropy joint := by
      have hfst : (joint.map split).map Prod.fst = joint.map Prod.fst := by
        rw [PMF.map_comp]; rfl
      rw [conditionalEntropy, conditionalEntropy, entropy_map_of_injective joint hinj, hfst]
    have hpair := conditionalEntropy_pair_le_add (joint.map split)
    rw [hcond, PMF.map_comp, PMF.map_comp] at hpair
    simp only [Function.comp_def, split] at hpair
    have htail := ih (joint.map fun pair => (pair.1, fun j => pair.2 j.succ))
    simp only [PMF.map_comp, Function.comp_def] at htail
    rw [Fin.sum_univ_succ]
    linarith

/-- A deterministic function of `X` has zero conditional entropy given `X` (Fact 18). -/
theorem conditionalEntropy_map_eq_zero {α β : Type*} [Finite α] [Finite β]
    (p : PMF α) (f : α → β) :
    conditionalEntropy (p.map fun a => (a, f a)) = 0 := by
  have hinj : Function.Injective (fun a => (a, f a)) := fun _ _ h => congrArg Prod.fst h
  have hfst : (p.map fun a => (a, f a)).map Prod.fst = p := by
    rw [PMF.map_comp]
    exact PMF.map_id p
  rw [conditionalEntropy, entropy_map_of_injective p hinj, hfst, sub_self]

/-- Conditioning on a function `f(X)` leaves at least as much entropy as conditioning on `X`
(Fact 18). -/
theorem conditionalEntropy_le_of_comp {α β γ : Type*} [Finite α] [Finite β] [Finite γ]
    (p : PMF (α × γ)) (f : α → β) :
    conditionalEntropy p ≤ conditionalEntropy (p.map fun pair => (f pair.1, pair.2)) :=
  conditionalEntropy_map_fst_ge p f

/-- Mutual information equals `H[X] - H[X | Y]` (Definition 19 / Fact 20). -/
theorem mutualInfo_eq_entropy_sub_cond {α β : Type*} [Finite α] [Finite β]
    (joint : PMF (α × β)) :
    mutualInfo joint =
      entropy (joint.map Prod.fst) - conditionalEntropy (joint.map Prod.swap) := by
  have hswap : entropy (joint.map Prod.swap) = entropy joint :=
    entropy_map_of_injective joint Prod.swap_injective
  have hfst : (joint.map Prod.swap).map Prod.fst = joint.map Prod.snd := by
    rw [PMF.map_comp]; rfl
  rw [mutualInfo_eq, conditionalEntropy, hswap, hfst]
  ring

/-- Mutual information equals `H[Y] - H[Y | X]` (Definition 19 / Fact 20). -/
theorem mutualInfo_eq_snd_sub_cond {α β : Type*} [Finite α] [Finite β] (joint : PMF (α × β)) :
    mutualInfo joint = entropy (joint.map Prod.snd) - conditionalEntropy joint := by
  rw [mutualInfo_eq, conditionalEntropy]
  ring

/-- Mutual information is symmetric in its two arguments (Fact 20). -/
theorem mutualInfo_symm {α β : Type*} [Finite α] [Finite β] (joint : PMF (α × β)) :
    mutualInfo (joint.map Prod.swap) = mutualInfo joint := by
  have hswap : entropy (joint.map Prod.swap) = entropy joint :=
    entropy_map_of_injective joint Prod.swap_injective
  have hfst : (joint.map Prod.swap).map Prod.fst = joint.map Prod.snd := by
    rw [PMF.map_comp]; rfl
  have hsnd : (joint.map Prod.swap).map Prod.snd = joint.map Prod.fst := by
    rw [PMF.map_comp]; rfl
  rw [mutualInfo_eq, mutualInfo_eq, hswap, hfst, hsnd]
  ring

/-- Mutual information is nonnegative (Fact 20). -/
theorem mutualInfo_nonneg {α β : Type*} [Finite α] [Finite β] (joint : PMF (α × β)) :
    0 ≤ mutualInfo joint := by
  rw [mutualInfo_eq_snd_sub_cond]
  linarith [conditionalEntropy_le_entropy_map_snd joint]

/-! ### Auxiliary uniform-distribution and mutual-information lemmas -/

/-- The entropy of the uniform distribution on a nonempty finite set `D` is `log₂ |D|`. -/
theorem entropy_uniformOfFinset {α : Type*} [Finite α] (D : Finset α) (hD : D.Nonempty) :
    entropy (uniformOfFinset D hD) = Real.logb 2 D.card :=
  Cslib.Probability.PMF.entropy_uniformOfFinset D hD

/-- Any single coordinate of a uniform `n`-bit string is a uniform bit with entropy `1`. -/
theorem entropy_uniform_coord {n : ℕ} (i : Fin n) :
    entropy ((uniformOfFintype (Fin n → Bool)).map fun x => x i) = 1 := by
  have hmarg : (uniformOfFintype (Fin n → Bool)).map (fun x => x i) =
      uniformOfFintype Bool := by
    ext b
    rw [PMF.map_apply, uniformOfFintype_apply, tsum_fintype]
    simp only [uniformOfFintype_apply]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hbij :
        (Finset.univ.filter fun x : Fin n → Bool => b = x i).card =
        (Finset.univ.filter fun x : Fin n → Bool => (!b) = x i).card := by
      refine Finset.card_bij (fun x _ => flipBit x i) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        simp [flipBit_self, hx]
      · intro x₁ _ x₂ _ h
        exact flipBit_injective i h
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        refine ⟨flipBit y i, ?_, flipBit_flipBit y i⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, flipBit_self, ← hy, Bool.not_not]
    have hunion :
        (Finset.univ.filter fun x : Fin n → Bool => b = x i) ∪
        (Finset.univ.filter fun x : Fin n → Bool => (!b) = x i) = Finset.univ := by
      ext x
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      cases b <;> cases x i <;> simp
    have hdisj : Disjoint
        (Finset.univ.filter fun x : Fin n → Bool => b = x i)
        (Finset.univ.filter fun x : Fin n → Bool => (!b) = x i) := by
      refine Finset.disjoint_left.mpr fun x h1 h2 => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      cases b <;> simp_all
    have hcard_eq : 2 * (Finset.univ.filter fun x : Fin n → Bool => b = x i).card =
        Fintype.card (Fin n → Bool) := by
      have hu := congrArg Finset.card hunion
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_univ, ← hbij] at hu
      omega
    have hcard_pos : (Fintype.card (Fin n → Bool) : ℝ≥0∞) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    have hcard_top : (Fintype.card (Fin n → Bool) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    have hcast : (2 : ℝ≥0∞) * ((Finset.univ.filter fun x : Fin n → Bool => b = x i).card : ℝ≥0∞) =
        (Fintype.card (Fin n → Bool) : ℝ≥0∞) := by
      exact_mod_cast hcard_eq
    have h2ne0 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
    have h2top : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
    rw [Fintype.card_bool, Nat.cast_ofNat]
    apply (ENNReal.mul_right_inj h2ne0 h2top).mp
    rw [← mul_assoc, hcast, ENNReal.mul_inv_cancel hcard_pos hcard_top,
      ENNReal.mul_inv_cancel h2ne0 h2top]
  rw [hmarg, entropy_uniform, Fintype.card_bool, Nat.cast_ofNat,
    Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]

/-- A deterministic `m`-bit function reveals at most `m` bits of mutual information about its
input. -/
theorem mutualInfo_map_bits_le {α : Type*} [Finite α] {m : ℕ} (p : PMF α)
    (g : α → Fin m → Bool) :
    mutualInfo (p.map fun x => (x, g x)) ≤ m := by
  rw [mutualInfo_eq_snd_sub_cond, conditionalEntropy_map_eq_zero, sub_zero]
  have hsnd : (p.map fun x => (x, g x)).map Prod.snd = p.map g := by
    rw [PMF.map_comp]; rfl
  rw [hsnd]
  calc
    entropy (p.map g) ≤ Real.logb 2 (Fintype.card (Fin m → Bool)) := entropy_le_log_card _
    _ = Real.logb 2 ((2 : ℝ) ^ m) := by simp
    _ = m := by rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]

/-- Lower bound on `I[X : g(X)]` from coordinatewise conditional entropies `H[X_i | g(X)]`. -/
theorem mutualInfo_map_ge_entropy_sub_sum {n : ℕ} {β : Type*} [Finite β]
    (p : PMF (Fin n → Bool)) (g : (Fin n → Bool) → β) :
    entropy p - ∑ i : Fin n, conditionalEntropy (p.map fun x => (g x, x i)) ≤
      mutualInfo (p.map fun x => (x, g x)) := by
  rw [mutualInfo_eq_entropy_sub_cond]
  have hfst : (p.map fun x => (x, g x)).map Prod.fst = p := by
    rw [PMF.map_comp]
    exact PMF.map_id p
  have hswap : (p.map fun x => (x, g x)).map Prod.swap = p.map fun x => (g x, x) := by
    rw [PMF.map_comp]; rfl
  rw [hfst, hswap]
  have hsub := conditionalEntropy_pi_le_sum (p.map fun x => (g x, x))
  simp only [PMF.map_comp, Function.comp_def] at hsub
  linarith

/-- For a uniform `n`-bit input `X`, `I[X_i : g(X)] = 1 - H[X_i | g(X)]`. -/
theorem mutualInfo_uniform_coord_eq_one_sub {n : ℕ} {β : Type*} [Finite β]
    (g : (Fin n → Bool) → β) (i : Fin n) :
    mutualInfo ((uniformOfFintype (Fin n → Bool)).map fun x => (x i, g x)) =
      1 - conditionalEntropy ((uniformOfFintype (Fin n → Bool)).map fun x => (g x, x i)) := by
  rw [mutualInfo_eq_entropy_sub_cond]
  have hfst : ((uniformOfFintype (Fin n → Bool)).map fun x => (x i, g x)).map Prod.fst =
      (uniformOfFintype (Fin n → Bool)).map fun x => x i := by
    rw [PMF.map_comp]; rfl
  have hswap : ((uniformOfFintype (Fin n → Bool)).map fun x => (x i, g x)).map Prod.swap =
      (uniformOfFintype (Fin n → Bool)).map fun x => (g x, x i) := by
    rw [PMF.map_comp]; rfl
  rw [hfst, hswap, entropy_uniform_coord i]

end Papers.lipics_ccc_2022_19
