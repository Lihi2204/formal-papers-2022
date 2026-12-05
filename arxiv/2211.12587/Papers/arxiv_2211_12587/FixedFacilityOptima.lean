module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Kaan Kurbanzade, Julia Gaudio, "Joint
   Facility and Demand Location Problem", arXiv:2211.12587, https://arxiv.org/abs/2211.12587.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_12587.FixedFacilityFlow
public import Papers.arxiv_2211_12587.FormulationExistence

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Set.Finite.Range
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Fixed-Facility LP-Exactness, Guarded Optima, and Figure 2 Integrality Regimes

Lean 4 formalization of integrality and LP-exactness for Algorithms 2 and 3 (via minimum-cost
integer network flows), guarded `WithTop ℝ` fixed-facility optima, and the four-regime Figure 2
comparison (Figures 2(a)–(d)) from Ali Kaan Kurbanzade and Julia Gaudio, *Joint Facility and Demand
Location Problem* (`arXiv:2211.12587`, 2022-11-22).

## Main declarations

- **Integrality & LP-exactness**:
  `Papers.arxiv_2211_12587.fixedFacConstrainedLP_exists_binary_optimal`,
  `Papers.arxiv_2211_12587.alg2_lp_exact_eq_ip`,
  `Papers.arxiv_2211_12587.alg2_exists_binary_optimal`,
  `Papers.arxiv_2211_12587.exists_isFixedFacMedianLPFeasible_iff`,
  `Papers.arxiv_2211_12587.exists_isFixedFacMedianIPFeasible_iff`,
  `Papers.arxiv_2211_12587.exists_isFixedFacMedianLPFeasible_nonColocated_iff_card`,
  `Papers.arxiv_2211_12587.exists_isFixedFacMedianLPFeasible_nonColocated_iff`,
  `Papers.arxiv_2211_12587.exists_isFixedFacMedianIPFeasible_nonColocated_iff`,
  `Papers.arxiv_2211_12587.alg2_nonColocated_lp_exact_eq_ip`,
  `Papers.arxiv_2211_12587.alg2_nonColocated_exists_binary_optimal`,
  `Papers.arxiv_2211_12587.alg3_constrained_threshold_lp_exists_binary_optimal`,
  `Papers.arxiv_2211_12587.alg3_constrained_threshold_lp_feasible_iff_ip`,
  `Papers.arxiv_2211_12587.alg3_threshold_lp_exists_binary_optimal`,
  `Papers.arxiv_2211_12587.alg3_threshold_lp_feasible_iff_ip`,
  `Papers.arxiv_2211_12587.alg3_nonColocated_threshold_lp_feasible_iff_ip`,
  `Papers.arxiv_2211_12587.fig2a_fixed_demand_fixed_fac_integrality`.
- **Guarded optima**: `Papers.arxiv_2211_12587.guardedObjectiveVal`,
  `Papers.arxiv_2211_12587.guardedObjectiveVal_eq_top_iff`,
  `Papers.arxiv_2211_12587.guardedObjectiveVal_eq_coe_iff`,
  `Papers.arxiv_2211_12587.fixedFacMedianOpt`,
  `Papers.arxiv_2211_12587.fixedFacMedianOpt_eq_coe_iff`,
  `Papers.arxiv_2211_12587.fixedFacMedianOpt_coe_le_of_lpFeasible`,
  `Papers.arxiv_2211_12587.fixedFacMedianOptNonColoc`,
  `Papers.arxiv_2211_12587.fixedFacMedianOptNonColoc_eq_coe_iff`,
  `Papers.arxiv_2211_12587.fixedFacMedianOptNonColoc_coe_le_of_lpFeasible`.
- **Figure 2 integrality gaps**:
  `Papers.arxiv_2211_12587.fig2b_fixed_demand_strict_integrality_gap`,
  `Papers.arxiv_2211_12587.full_jfdlp_strict_integrality_gap`.

## Source correspondence
Anchored to `main.tex` (`arXiv:2211.12587`, 2022-11-22):
Section 1 & Figure 2(a)–(d) (, lines 127, 226–234); Algorithm 2
(, lines 262–288); Algorithm 3 LP subproblem (,
, lines 307–320).
## Formalization Notes
None.
-/
@[expose] public section
namespace Papers.arxiv_2211_12587
open Finset
/-! ### Integrality and LP-exactness theorems -/
section IntegralityTheorems
private lemma nat_cast_mem_zmultiples_one (n : ℕ) : (n : ℝ) ∈ AddSubgroup.zmultiples (1 : ℝ) :=
  AddSubgroup.mem_zmultiples_iff.mpr ⟨(n : ℤ), by simp⟩
private lemma isBinary_mem_zmultiples_one {a : ℝ} (ha : Optimization.IsBinary a) :
    a ∈ AddSubgroup.zmultiples (1 : ℝ) := by
  rcases (Optimization.isBinary_iff a).mp ha with rfl | rfl <;>
    [exact zero_mem _; exact AddSubgroup.mem_zmultiples (1 : ℝ)]
/-- Main constrained fixed-facility integrality and LP-exactness theorem: for arbitrary pairwise
disjoint regions `R : Q → Finset I` (not necessarily covering `I`) and `{0, 1}` site/edge
capacities `allowed`, `edgeCap`, whenever the constrained fixed-facility LP is nonempty, there
exists a binary `{0, 1}` feasible solution `(x_star, z_star)` minimizing `medianObj c` over all
continuous LP-feasible solutions. -/
theorem fixedFacConstrainedLP_exists_binary_optimal {I J Q : Type*}
    [Fintype I] [Fintype J] [Finite Q]
    (c : I → J → ℝ) {d C : ℕ} {F : Finset J} {R : Q → Finset I} {lb ub : Q → ℕ}
    {allowed : I → ℝ} {edgeCap : I → J → ℝ}
    (hallowed : ∀ i, Optimization.IsBinary (allowed i))
    (hedgeCap : ∀ i j, Optimization.IsBinary (edgeCap i j))
    (hdisj : (Set.univ : Set Q).PairwiseDisjoint R)
    (hne : ∃ (x : I → J → ℝ) (z : I → ℝ),
      IsFixedFacConstrainedLPFeasible d C F R lb ub allowed edgeCap x z) :
    ∃ x_star z_star,
      IsFixedFacConstrainedIPFeasible d C F R lb ub allowed edgeCap x_star z_star ∧
      ∀ x z, IsFixedFacConstrainedLPFeasible d C F R lb ub allowed edgeCap x z →
        medianObj c x_star ≤ medianObj c x := by
  classical
  have : Fintype Q := Fintype.ofFinite Q
  let R' : Option Q → Finset I := fun q' ↦ match q' with
    | some q => R q | none => Finset.univ \ Finset.univ.biUnion R
  let lb' : Option Q → ℕ := fun q' ↦ match q' with | some q => lb q | none => 0
  let ub' : Option Q → ℕ := fun q' ↦ match q' with | some q => ub q | none => d
  have hdisj' : (Set.univ : Set (Option Q)).PairwiseDisjoint R' := by
    rintro (_ | q₁) - (_ | q₂) - hneQ
    · exact absurd rfl hneQ
    · exact Finset.disjoint_left.mpr fun i hi1 hi2 ↦ (Finset.mem_sdiff.mp hi1).2
        (Finset.mem_biUnion.mpr ⟨q₂, Finset.mem_univ q₂, hi2⟩)
    · exact Finset.disjoint_left.mpr fun i hi1 hi2 ↦ (Finset.mem_sdiff.mp hi2).2
        (Finset.mem_biUnion.mpr ⟨q₁, Finset.mem_univ q₁, hi1⟩)
    · exact hdisj (Set.mem_univ q₁) (Set.mem_univ q₂) (fun h ↦ hneQ (congrArg some h))
  have hcov' : ∀ i, ∃ q', i ∈ R' q' := fun i ↦ by
    by_cases hex : ∃ q, i ∈ R q
    · exact ⟨some hex.choose, hex.choose_spec⟩
    · exact ⟨none, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, fun hmem ↦
        let ⟨q, _, hq⟩ := Finset.mem_biUnion.mp hmem; hex ⟨q, hq⟩⟩⟩
  have hlift : ∀ x z, IsFixedFacConstrainedLPFeasible d C F R lb ub allowed edgeCap x z ↔
      IsFixedFacConstrainedLPFeasible d C F R' lb' ub' allowed edgeCap x z := by
    intro x z; simp only [isFixedFacConstrainedLPFeasible_iff, satisfiesRegionalBounds_iff]
    refine ⟨fun ⟨hLP, hal, hed, hreg⟩ ↦ ⟨hLP, hal, hed, fun q' ↦ ?_⟩,
      fun ⟨hLP, hal, hed, hreg⟩ ↦ ⟨hLP, hal, hed, fun q ↦ hreg (some q)⟩⟩
    cases q' with
    | some q => exact hreg q
    | none =>
      have hzU := Optimization.isUnitIntervalVec_iff.mp hLP.2.1
      exact ⟨by simpa [lb'] using Finset.sum_nonneg fun i _ ↦ (hzU i).1,
        (Finset.sum_le_univ_sum_of_nonneg fun i ↦ (hzU i).1).trans_eq hLP.2.2.2.2.2⟩
  obtain ⟨x₀, z₀, h₀⟩ := hne
  obtain ⟨f₀, -, -⟩ := constrainedLP_to_excessFlow c hdisj' hcov' ((hlift x₀ z₀).mp h₀)
  have hlo : ∀ ⦃u v : FixedFacVertex (Option Q) I J⦄ (e : FixedFacHom (Option Q) I J u v),
      (0 : TauCeti.Assignment (FixedFacHom (Option Q) I J) ℝ) e ∈
        AddSubgroup.zmultiples (1 : ℝ) := fun _ _ _ ↦ zero_mem _
  have hhi : ∀ ⦃u v : FixedFacVertex (Option Q) I J⦄ (e : FixedFacHom (Option Q) I J u v),
      fixedFacCap d C F R' lb' ub' allowed edgeCap e ∈ AddSubgroup.zmultiples (1 : ℝ) := by
    intro _ _ e; cases e with
    | srcToReg q' => exact nat_cast_mem_zmultiples_one (lb' q')
    | srcToDummy =>
      rw [fixedFacCap_srcToDummy]
      exact sub_mem (nat_cast_mem_zmultiples_one d)
        (sum_mem fun q' _ ↦ nat_cast_mem_zmultiples_one (lb' q'))
    | dummyToReg q' =>
      rw [fixedFacCap_dummyToReg]
      exact sub_mem (nat_cast_mem_zmultiples_one (ub' q')) (nat_cast_mem_zmultiples_one (lb' q'))
    | regToDem q' i =>
      rw [fixedFacCap_regToDem]
      split_ifs <;> [exact isBinary_mem_zmultiples_one (hallowed i); exact zero_mem _]
    | demToFac i j =>
      rw [fixedFacCap_demToFac]
      split_ifs <;> [exact isBinary_mem_zmultiples_one (hedgeCap i j); exact zero_mem _]
    | facToSnk j =>
      rw [fixedFacCap_facToSnk]
      split_ifs <;> [exact nat_cast_mem_zmultiples_one C; exact zero_mem _]
  have hb : ∀ v : FixedFacVertex (Option Q) I J,
      fixedFacExcess d v ∈ AddSubgroup.zmultiples (1 : ℝ) := fun v ↦ by
    cases v with
    | src => rw [fixedFacExcess_src]; exact neg_mem (nat_cast_mem_zmultiples_one d)
    | snk => rw [fixedFacExcess_snk]; exact nat_cast_mem_zmultiples_one d
    | _ => exact zero_mem _
  obtain ⟨f_star, hf_int, hf_min⟩ :=
    TauCeti.ExcessFlow.exists_isMinCost_mem_zmultiples (fixedFacCost c) (zero_lt_one : (0 : ℝ) < 1)
      hlo hhi hb ⟨f₀⟩
  obtain ⟨_, hCost, hIP_of_int⟩ :=
    excessFlow_to_constrainedLP c hdisj' hcov' (fun i ↦ (hallowed i).le_one)
      (fun i j ↦ (hedgeCap i j).nonneg) (fun i j ↦ (hedgeCap i j).le_one) f_star
  have hIP' := hIP_of_int hf_int
  refine ⟨fun i j ↦ f_star.val (.demToFac i j), fun i ↦ ∑ j : J, f_star.val (.demToFac i j),
    ⟨(hlift _ _).mpr hIP'.1, hIP'.2⟩, fun x z hx ↦ ?_⟩
  obtain ⟨g, -, hgCost⟩ := constrainedLP_to_excessFlow c hdisj' hcov' ((hlift x z).mp hx)
  linarith [(TauCeti.ExcessFlow.isMinCost_iff.mp hf_min) g, hCost, hgCost]
private lemma unit_pairwiseDisjoint {I : Type*} [Fintype I] :
    (Set.univ : Set Unit).PairwiseDisjoint (fun _ ↦ (Finset.univ : Finset I)) :=
  fun q₁ _ q₂ _ h ↦ absurd (Subsingleton.elim q₁ q₂) h
private lemma unit_regBounds {I : Type*} [Fintype I] {d : ℕ} {z : I → ℝ}
    (hz : ∑ i : I, z i = (d : ℝ)) :
    SatisfiesRegionalBounds (fun _ : Unit ↦ Finset.univ) (fun _ ↦ 0) (fun _ ↦ d) z :=
  (satisfiesRegionalBounds_iff _ _ _ _).mpr fun _ ↦ by rw [hz]; exact ⟨by simp, le_rfl⟩
private lemma unit_constrained_optimal {I J : Type*} [Fintype I] [Fintype J]
    (c : I → J → ℝ) {d C : ℕ} {F : Finset J} {allowed : I → ℝ} {edgeCap : I → J → ℝ}
    (hallowed : ∀ i, Optimization.IsBinary (allowed i))
    (hedgeCap : ∀ i j, Optimization.IsBinary (edgeCap i j))
    (hne : ∃ (x : I → J → ℝ) (z : I → ℝ), IsFixedFacMedianLPFeasible d C F x z ∧
      (∀ i, z i ≤ allowed i) ∧ (∀ i j, x i j ≤ edgeCap i j)) :
    ∃ x_star z_star, IsFixedFacMedianIPFeasible d C F x_star z_star ∧
      (∀ i, z_star i ≤ allowed i) ∧ (∀ i j, x_star i j ≤ edgeCap i j) ∧
      ∀ x z, IsFixedFacMedianLPFeasible d C F x z → (∀ i, z i ≤ allowed i) →
        (∀ i j, x i j ≤ edgeCap i j) → medianObj c x_star ≤ medianObj c x := by
  let R : Unit → Finset I := fun _ ↦ Finset.univ
  have heq : ∀ x z, (IsFixedFacMedianLPFeasible d C F x z ∧ (∀ i, z i ≤ allowed i) ∧
      (∀ i j, x i j ≤ edgeCap i j)) ↔
      IsFixedFacConstrainedLPFeasible d C F R (fun _ ↦ 0) (fun _ ↦ d) allowed edgeCap x z :=
    fun x z ↦ ⟨fun ⟨hLP, hal, hed⟩ ↦ ⟨hLP, hal, hed, unit_regBounds hLP.2.2.2.2.2⟩,
      fun ⟨hLP, hal, hed, _⟩ ↦ ⟨hLP, hal, hed⟩⟩
  obtain ⟨x₀, z₀, h₀⟩ := hne
  obtain ⟨x_star, z_star, hIP, hMin⟩ := fixedFacConstrainedLP_exists_binary_optimal c hallowed
    hedgeCap unit_pairwiseDisjoint ⟨x₀, z₀, (heq x₀ z₀).mp h₀⟩
  have hS := (heq x_star z_star).mpr hIP.1
  exact ⟨x_star, z_star, hIP.isFixedFacMedianIPFeasible, hS.2.1, hS.2.2,
    fun x z hLP hal hed ↦ hMin x z ((heq x z).mp ⟨hLP, hal, hed⟩)⟩
private lemma nonColoc_allowed_iff {J : Type*} [DecidableEq J] (F : Finset J)
    {z : J → ℝ} (hz : Optimization.IsUnitIntervalVec z) :
    (∀ j ∈ F, z j = 0) ↔ ∀ j, z j ≤ if j ∈ F then (0 : ℝ) else 1 := by
  have hzU := Optimization.isUnitIntervalVec_iff.mp hz
  refine ⟨fun hnc j ↦ ?_, fun hal j hj ↦ ?_⟩
  · split_ifs with hj <;> [rw [hnc j hj]; exact (hzU j).2]
  · have hle := hal j; simp only [hj, ↓reduceIte] at hle; exact le_antisymm hle (hzU j).1
private lemma nonColoc_allowed_isBinary {J : Type*} [DecidableEq J] (F : Finset J) (j : J) :
    Optimization.IsBinary (if j ∈ F then (0 : ℝ) else 1) := by
  split_ifs <;> [exact Optimization.isBinary_zero; exact Optimization.isBinary_one]
/-- LP-exactness of Algorithm 2: whenever `IsFixedFacMedianLPFeasible d C F` is nonempty, there
exists a binary `{0, 1}` solution `(x_star, z_star)` minimizing `medianObj c` over all continuous
LP-feasible solutions. -/
theorem alg2_lp_exact_eq_ip {I J : Type*} [Fintype I] [Fintype J]
    (c : I → J → ℝ) {d C : ℕ} {F : Finset J}
    (hne : ∃ (x : I → J → ℝ) (z : I → ℝ), IsFixedFacMedianLPFeasible d C F x z) :
    ∃ x_star z_star, IsFixedFacMedianIPFeasible d C F x_star z_star ∧
      ∀ x z, IsFixedFacMedianLPFeasible d C F x z → medianObj c x_star ≤ medianObj c x := by
  obtain ⟨x₀, z₀, h₀⟩ := hne
  obtain ⟨x_star, z_star, hIP, _, _, hMin⟩ := unit_constrained_optimal c
    (fun _ ↦ Optimization.isBinary_one) (fun _ _ ↦ Optimization.isBinary_one)
    ⟨x₀, z₀, h₀, fun i ↦ (Optimization.isUnitIntervalVec_iff.mp h₀.2.1 i).2, fun i j ↦ (h₀.1 i j).2⟩
  exact ⟨x_star, z_star, hIP, fun x z hLP ↦ hMin x z hLP
    (fun i ↦ (Optimization.isUnitIntervalVec_iff.mp hLP.2.1 i).2) (fun i j ↦ (hLP.1 i j).2)⟩
private lemma exists_lpFeasible_of_subset_and_cap {I J : Type*} [Fintype I] [Fintype J]
    {d C : ℕ} {F : Finset J} {D : Finset I} (hD : D.card = d) (hCap : d ≤ C * F.card) :
    ∃ x z, IsFixedFacMedianLPFeasible d C F x z ∧
      ∀ i, z i = @ite ℝ (i ∈ D) (Classical.propDecidable _) 1 0 := by
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hdPos
  · rw [Finset.card_eq_zero.mp hD]
    exact ⟨0, 0, ⟨fun _ _ ↦ ⟨le_rfl, zero_le_one⟩, Optimization.isBinaryVec_zero.isUnitIntervalVec,
      fun _ ↦ by simp, fun j _ ↦ by simp, fun j _ ↦ by simp, by simp⟩, fun i ↦ by simp⟩
  · have hFPos : 0 < F.card := Nat.pos_of_mul_pos_left (lt_of_lt_of_le hdPos hCap)
    have hFPosR : (0 : ℝ) < (F.card : ℝ) := by exact_mod_cast hFPos
    let z : I → ℝ := fun i ↦ if i ∈ D then 1 else 0
    let x : I → J → ℝ := fun i j ↦ if i ∈ D ∧ j ∈ F then (1 : ℝ) / (F.card : ℝ) else 0
    refine ⟨x, z, ⟨fun i j ↦ ?_, Optimization.isUnitIntervalVec_iff.mpr fun i ↦ ?_,
      fun i ↦ ?_, fun j hj ↦ ?_, fun j hj ↦ ?_, ?_⟩, fun i ↦ by simp [z]⟩
    · dsimp only [x]; split_ifs <;>
        [exact ⟨by positivity, (div_le_one hFPosR).mpr (by exact_mod_cast hFPos)⟩;
         exact ⟨le_rfl, zero_le_one⟩]
    · dsimp only [z]; split_ifs <;> norm_num
    · dsimp only [x, z]; by_cases hi : i ∈ D
      · simp only [hi, true_and, ↓reduceIte, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
          Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel hFPosR.ne']
      · simp only [hi, false_and, ↓reduceIte, Finset.sum_const_zero]
    · dsimp only [x]; simp only [hj, and_true]
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
        nsmul_eq_mul, hD, ← div_eq_mul_one_div, div_le_iff₀ hFPosR]; exact_mod_cast hCap
    · dsimp only [x]; exact Finset.sum_eq_zero fun i _ ↦ by simp [hj]
    · dsimp only [z]; rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.sum_const, nsmul_eq_mul, mul_one, hD]

/-- Exact feasibility threshold for Algorithm 2's fixed-facility LP (`d ≤ |I| ∧ d ≤ C * |F|`). -/
theorem exists_isFixedFacMedianLPFeasible_iff {I J : Type*} [Fintype I] [Fintype J]
    (d C : ℕ) (F : Finset J) :
    (∃ (x : I → J → ℝ) (z : I → ℝ), IsFixedFacMedianLPFeasible d C F x z) ↔
      d ≤ Fintype.card I ∧ d ≤ C * F.card :=
  ⟨fun ⟨x, z, h⟩ ↦
    let hB := ((isFixedFacMedianLPFeasible_iff_isJfdlpLPFeasible d C F x z).mp h).bounds
    ⟨hB.1, hB.2.2⟩,
   fun ⟨hd, hCap⟩ ↦
    let ⟨_, _, hD⟩ := Finset.exists_subset_card_eq (by simpa using hd : d ≤ Finset.univ.card)
    let ⟨x, z, hLP, _⟩ := exists_lpFeasible_of_subset_and_cap hD hCap; ⟨x, z, hLP⟩⟩

/-- Exact feasibility threshold for Algorithm 2's fixed-facility IP (`d ≤ |I| ∧ d ≤ C * |F|`). -/
theorem exists_isFixedFacMedianIPFeasible_iff {I J : Type*} [Fintype I] [Fintype J]
    (d C : ℕ) (F : Finset J) :
    (∃ (x : I → J → ℝ) (z : I → ℝ), IsFixedFacMedianIPFeasible d C F x z) ↔
      d ≤ Fintype.card I ∧ d ≤ C * F.card := by
  refine ⟨fun ⟨x, z, h⟩ ↦ (exists_isFixedFacMedianLPFeasible_iff (I := I) (J := J) d C F).mp
    ⟨x, z, h.1⟩, fun h ↦ ?_⟩
  obtain ⟨x, z, hIP, -⟩ := alg2_lp_exact_eq_ip (fun _ _ ↦ (0 : ℝ))
    ((exists_isFixedFacMedianLPFeasible_iff (I := I) (J := J) d C F).mpr h); exact ⟨x, z, hIP⟩

/-- Algorithm 2 optimality and integrality: whenever `d ≤ |I|` and `d ≤ C * |F|`, there exists a
binary feasible solution `(x_star, z_star)` minimizing `medianObj c` over all LP solutions. -/
theorem alg2_exists_binary_optimal {I J : Type*} [Fintype I] [Fintype J]
    (c : I → J → ℝ) {d C : ℕ} {F : Finset J} (hd : d ≤ Fintype.card I) (hCap : d ≤ C * F.card) :
    ∃ x_star z_star, IsFixedFacMedianIPFeasible d C F x_star z_star ∧
      ∀ x z, IsFixedFacMedianLPFeasible d C F x z → medianObj c x_star ≤ medianObj c x :=
  alg2_lp_exact_eq_ip c
    ((exists_isFixedFacMedianLPFeasible_iff (I := I) (J := J) d C F).mpr ⟨hd, hCap⟩)

/-- Exact feasibility threshold for non-colocated Algorithm 2 (`d + |F| ≤ |J| ∧ d ≤ C * |F|`). -/
theorem exists_isFixedFacMedianLPFeasible_nonColocated_iff_card {J : Type*} [Fintype J]
    (d C : ℕ) (F : Finset J) :
    (∃ (x : J → J → ℝ) (z : J → ℝ), IsFixedFacMedianLPFeasible d C F x z ∧ ∀ j ∈ F, z j = 0) ↔
      d + F.card ≤ Fintype.card J ∧ d ≤ C * F.card := by
  classical
  refine ⟨fun ⟨x, z, hLP, hnc⟩ ↦
    ((isFixedFacMedianLPFeasible_iff_isJfdlpLPFeasible d C F x z).mp hLP).nonColocated_bounds
      ((isNonColocated_combToBinaryY_iff_eq_zero F hLP.2.1).mpr hnc), fun ⟨hdk, hCap⟩ ↦ ?_⟩
  have hdRem : d ≤ (Finset.univ \ F).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]; omega
  obtain ⟨D, hDsub, hD⟩ := Finset.exists_subset_card_eq hdRem
  obtain ⟨x, z, hLP, hz⟩ := exists_lpFeasible_of_subset_and_cap hD hCap
  exact ⟨x, z, hLP, fun j hj ↦ by
    have hjD : j ∉ D := fun hmem ↦ (Finset.mem_sdiff.mp (hDsub hmem)).2 hj
    simp [hz j, hjD]⟩

/-- Exact feasibility threshold for non-colocated Algorithm 2 (`d ≤ |univ \ F| ∧ d ≤ C * |F|`). -/
theorem exists_isFixedFacMedianLPFeasible_nonColocated_iff {J : Type*} [Fintype J] [DecidableEq J]
    (d C : ℕ) (F : Finset J) :
    (∃ (x : J → J → ℝ) (z : J → ℝ), IsFixedFacMedianLPFeasible d C F x z ∧ ∀ j ∈ F, z j = 0) ↔
      d ≤ (Finset.univ \ F).card ∧ d ≤ C * F.card := by
  rw [exists_isFixedFacMedianLPFeasible_nonColocated_iff_card, Finset.card_sdiff,
    Finset.inter_univ, Finset.card_univ]
  have hle : F.card ≤ Fintype.card J := Finset.card_le_univ F
  omega

/-- LP-exactness of non-colocated Algorithm 2 (`I = J`, `∀ j ∈ F, z j = 0`): whenever feasible,
a non-colocated binary IP solution minimizes `medianObj c` over all non-colocated LP solutions. -/
theorem alg2_nonColocated_lp_exact_eq_ip {J : Type*} [Fintype J]
    (c : J → J → ℝ) {d C : ℕ} {F : Finset J}
    (hne : ∃ (x : J → J → ℝ) (z : J → ℝ), IsFixedFacMedianLPFeasible d C F x z ∧ ∀ j ∈ F, z j = 0) :
    ∃ x_star z_star, IsFixedFacMedianIPFeasible d C F x_star z_star ∧ (∀ j ∈ F, z_star j = 0) ∧
      ∀ x z, IsFixedFacMedianLPFeasible d C F x z → (∀ j ∈ F, z j = 0) →
        medianObj c x_star ≤ medianObj c x := by
  classical
  obtain ⟨x₀, z₀, hLP₀, hnc₀⟩ := hne
  obtain ⟨x_star, z_star, hIP, hal_star, _, hMin⟩ := unit_constrained_optimal c
    (nonColoc_allowed_isBinary F) (fun _ _ ↦ Optimization.isBinary_one)
    ⟨x₀, z₀, hLP₀, (nonColoc_allowed_iff F hLP₀.2.1).mp hnc₀, fun i j ↦ (hLP₀.1 i j).2⟩
  exact ⟨x_star, z_star, hIP, (nonColoc_allowed_iff F hIP.1.2.1).mpr hal_star, fun x z hLP hnc ↦
    hMin x z hLP ((nonColoc_allowed_iff F hLP.2.1).mp hnc) (fun i j ↦ (hLP.1 i j).2)⟩

/-- Exact binary IP feasibility threshold for non-colocated Algorithm 2 (`I = J`). -/
theorem exists_isFixedFacMedianIPFeasible_nonColocated_iff {J : Type*} [Fintype J] [DecidableEq J]
    (d C : ℕ) (F : Finset J) :
    (∃ (x : J → J → ℝ) (z : J → ℝ), IsFixedFacMedianIPFeasible d C F x z ∧ ∀ j ∈ F, z j = 0) ↔
      d ≤ (Finset.univ \ F).card ∧ d ≤ C * F.card := by
  rw [← exists_isFixedFacMedianLPFeasible_nonColocated_iff]
  exact ⟨fun ⟨x, z, hIP, hnc⟩ ↦ ⟨x, z, hIP.1, hnc⟩, fun hne ↦
    let ⟨x_star, z_star, hIP, hnc, _⟩ := alg2_nonColocated_lp_exact_eq_ip (fun _ _ ↦ (0 : ℝ)) hne
    ⟨x_star, z_star, hIP, hnc⟩⟩

/-- Non-colocated Algorithm 2 optimality and integrality (`I = J`, `∀ j ∈ F, z j = 0`) whenever
`d ≤ |univ \ F|` and `d ≤ C * |F|`. -/
theorem alg2_nonColocated_exists_binary_optimal {J : Type*} [Fintype J] [DecidableEq J]
    (c : J → J → ℝ) {d C : ℕ} {F : Finset J}
    (hd : d ≤ (Finset.univ \ F).card) (hCap : d ≤ C * F.card) :
    ∃ x_star z_star, IsFixedFacMedianIPFeasible d C F x_star z_star ∧ (∀ j ∈ F, z_star j = 0) ∧
      ∀ x z, IsFixedFacMedianLPFeasible d C F x z → (∀ j ∈ F, z j = 0) →
        medianObj c x_star ≤ medianObj c x :=
  alg2_nonColocated_lp_exact_eq_ip c
    ((exists_isFixedFacMedianLPFeasible_nonColocated_iff d C F).mpr ⟨hd, hCap⟩)

/-- Constrained Algorithm 3 threshold optimality and integrality under pairwise disjoint regions `R`
and `{0, 1}` site availability `allowed`. -/
theorem alg3_constrained_threshold_lp_exists_binary_optimal {I J Q : Type*}
    [Fintype I] [Fintype J] [Finite Q]
    (c : I → J → ℝ) {d C : ℕ} {F : Finset J} {cTemp : ℝ} {R : Q → Finset I} {lb ub : Q → ℕ}
    {allowed : I → ℝ} (hallowed : ∀ i, Optimization.IsBinary (allowed i))
    (hdisj : (Set.univ : Set Q).PairwiseDisjoint R)
    (hne : ∃ (x : I → J → ℝ) (z : I → ℝ), IsFixedFacCenterLPFeasible c d C F cTemp x z ∧
      (∀ i, z i ≤ allowed i) ∧ SatisfiesRegionalBounds R lb ub z) :
    ∃ x_star z_star, IsFixedFacCenterIPFeasible c d C F cTemp x_star z_star ∧
      (∀ i, z_star i ≤ allowed i) ∧ SatisfiesRegionalBounds R lb ub z_star ∧
      ∀ x z, IsFixedFacCenterLPFeasible c d C F cTemp x z → (∀ i, z i ≤ allowed i) →
        SatisfiesRegionalBounds R lb ub z → medianObj c x_star ≤ medianObj c x := by
  classical
  obtain ⟨x₀, z₀, h₀⟩ := hne
  obtain ⟨x_star, z_star, hIP, hMin⟩ := fixedFacConstrainedLP_exists_binary_optimal c hallowed
    (fun i j ↦ @Optimization.isBinary_ite (c i j ≤ cTemp) (Classical.propDecidable _)) hdisj
    ⟨x₀, z₀, (center_cutoff_equiv_constrained c d C F cTemp R lb ub allowed x₀ z₀).mp h₀⟩
  have hback :=
    (center_cutoff_equiv_constrained c d C F cTemp R lb ub allowed x_star z_star).mpr hIP.1
  exact ⟨x_star, z_star, ⟨hback.1, hIP.2⟩, hback.2.1, hback.2.2, fun x z hC hal hreg ↦
    hMin x z ((center_cutoff_equiv_constrained c d C F cTemp R lb ub allowed x z).mp
      ⟨hC, hal, hreg⟩)⟩

/-- Constrained Algorithm 3 threshold integrality equivalence under pairwise disjoint regions `R`
and `{0, 1}` site availability `allowed`. -/
theorem alg3_constrained_threshold_lp_feasible_iff_ip {I J Q : Type*}
    [Fintype I] [Fintype J] [Finite Q]
    (c : I → J → ℝ) (d C : ℕ) (F : Finset J) (cTemp : ℝ) (R : Q → Finset I) (lb ub : Q → ℕ)
    (allowed : I → ℝ) (hallowed : ∀ i, Optimization.IsBinary (allowed i))
    (hdisj : (Set.univ : Set Q).PairwiseDisjoint R) :
    (∃ x z, IsFixedFacCenterLPFeasible c d C F cTemp x z ∧
      (∀ i, z i ≤ allowed i) ∧ SatisfiesRegionalBounds R lb ub z) ↔
      ∃ x_star z_star, IsFixedFacCenterIPFeasible c d C F cTemp x_star z_star ∧
        (∀ i, z_star i ≤ allowed i) ∧ SatisfiesRegionalBounds R lb ub z_star :=
  ⟨fun hne ↦ let ⟨x, z, hIP, hal, hreg, _⟩ :=
      alg3_constrained_threshold_lp_exists_binary_optimal c hallowed hdisj hne
    ⟨x, z, hIP, hal, hreg⟩, fun ⟨x, z, hIP, hal, hreg⟩ ↦ ⟨x, z, hIP.1, hal, hreg⟩⟩

/-- Algorithm 3 threshold LP optimality: whenever the cutoff LP at `cTemp` is nonempty, a binary
solution satisfies the cutoff and minimizes `medianObj c` over all cutoff LP solutions. -/
theorem alg3_threshold_lp_exists_binary_optimal {I J : Type*} [Fintype I] [Fintype J]
    (c : I → J → ℝ) {d C : ℕ} {F : Finset J} {cTemp : ℝ}
    (hne : ∃ (x : I → J → ℝ) (z : I → ℝ), IsFixedFacCenterLPFeasible c d C F cTemp x z) :
    ∃ x_star z_star, IsFixedFacCenterIPFeasible c d C F cTemp x_star z_star ∧
      ∀ x z, IsFixedFacCenterLPFeasible c d C F cTemp x z →
        medianObj c x_star ≤ medianObj c x := by
  obtain ⟨x₀, z₀, h₀⟩ := hne
  obtain ⟨x_star, z_star, hIP, _, _, hMin⟩ :=
    alg3_constrained_threshold_lp_exists_binary_optimal c (fun _ ↦ Optimization.isBinary_one)
      (unit_pairwiseDisjoint (I := I)) ⟨x₀, z₀, h₀,
        fun i ↦ (Optimization.isUnitIntervalVec_iff.mp h₀.1.2.1 i).2, unit_regBounds h₀.1.2.2.2.2.2⟩
  exact ⟨x_star, z_star, hIP, fun x z hC ↦ hMin x z hC
    (fun i ↦ (Optimization.isUnitIntervalVec_iff.mp hC.1.2.1 i).2) (unit_regBounds hC.1.2.2.2.2.2)⟩

/-- Algorithm 3 threshold LP integrality: the cutoff LP at `cTemp` is feasible over `ℝ` iff a
binary `{0, 1}` solution with open facilities `F` and cutoff `cTemp` exists. -/
theorem alg3_threshold_lp_feasible_iff_ip {I J : Type*} [Fintype I] [Fintype J]
    (c : I → J → ℝ) (d C : ℕ) (F : Finset J) (cTemp : ℝ) :
    (∃ (x : I → J → ℝ) (z : I → ℝ), IsFixedFacCenterLPFeasible c d C F cTemp x z) ↔
      ∃ (x_star : I → J → ℝ) (z_star : I → ℝ),
        IsFixedFacCenterIPFeasible c d C F cTemp x_star z_star :=
  ⟨fun hne ↦ let ⟨x, z, hIP, _⟩ := alg3_threshold_lp_exists_binary_optimal c hne; ⟨x, z, hIP⟩,
    fun ⟨x, z, hIP⟩ ↦ ⟨x, z, hIP.1⟩⟩

/-- Non-colocated Algorithm 3 threshold LP integrality (`I = J`, `∀ j ∈ F, z j = 0`). -/
theorem alg3_nonColocated_threshold_lp_feasible_iff_ip {J : Type*} [Fintype J]
    (c : J → J → ℝ) (d C : ℕ) (F : Finset J) (cTemp : ℝ) :
    (∃ x z, IsFixedFacCenterLPFeasible c d C F cTemp x z ∧ ∀ j ∈ F, z j = 0) ↔
      ∃ x_star z_star,
        IsFixedFacCenterIPFeasible c d C F cTemp x_star z_star ∧ ∀ j ∈ F, z_star j = 0 := by
  classical
  refine ⟨fun ⟨x, z, hC, hnc⟩ ↦ ?_, fun ⟨x, z, hIP, hnc⟩ ↦ ⟨x, z, hIP.1, hnc⟩⟩
  obtain ⟨x_star, z_star, hIP, hal, _⟩ :=
    (alg3_constrained_threshold_lp_feasible_iff_ip c d C F cTemp (fun _ ↦ Finset.univ)
      (fun _ ↦ 0) (fun _ ↦ d) (fun j ↦ if j ∈ F then 0 else 1) (nonColoc_allowed_isBinary F)
      (unit_pairwiseDisjoint (I := J))).mp
        ⟨x, z, hC, (nonColoc_allowed_iff F hC.1.2.1).mp hnc, unit_regBounds hC.1.2.2.2.2.2⟩
  exact ⟨x_star, z_star, hIP, (nonColoc_allowed_iff F hIP.1.1.2.1).mpr hal⟩

/-- Figure 2(a) fixed-demand and fixed-facility assignment integrality (`z = combToBinaryZ D`). -/
theorem fig2a_fixed_demand_fixed_fac_integrality {I J : Type*} [Fintype I] [Fintype J]
    (c : I → J → ℝ) {d C : ℕ} {F : Finset J} {D : Finset I}
    (hne : ∃ x : I → J → ℝ, IsFixedFacMedianLPFeasible d C F x (combToBinaryZ D)) :
    ∃ x_star : I → J → ℝ, IsFixedFacMedianIPFeasible d C F x_star (combToBinaryZ D) ∧
      ∀ x, IsFixedFacMedianLPFeasible d C F x (combToBinaryZ D) →
        medianObj c x_star ≤ medianObj c x := by
  classical
  obtain ⟨x₀, hx₀⟩ := hne
  have hDcard : (D.card : ℝ) = (d : ℝ) := by rw [← sum_combToBinaryZ D, hx₀.2.2.2.2.2]
  have hz_uniq : ∀ (x : I → J → ℝ) (z : I → ℝ), IsFixedFacMedianLPFeasible d C F x z →
      (∀ i, z i ≤ combToBinaryZ D i) → z = combToBinaryZ D := by
    intro x z hLP hal; have hzU := Optimization.isUnitIntervalVec_iff.mp hLP.2.1
    have hzero_out : ∀ i ∉ D, z i = 0 := fun i hi ↦
      le_antisymm (combToBinaryZ_eq_zero_iff.mpr hi ▸ hal i) (hzU i).1
    have hsumD : ∑ i ∈ D, (1 - z i) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
        Finset.sum_subset (Finset.subset_univ D) fun i _ hi ↦ hzero_out i hi,
        hLP.2.2.2.2.2, hDcard, sub_self]
    ext i; by_cases hi : i ∈ D
    · have hmem := (Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦
        sub_nonneg.mpr (hzU i').2).mp hsumD i hi
      rw [show z i = 1 by linarith, combToBinaryZ_eq_one_iff.mpr hi]
    · rw [hzero_out i hi, combToBinaryZ_eq_zero_iff.mpr hi]
  obtain ⟨x_star, z_star, hIP, hal_star, _, hMin⟩ := unit_constrained_optimal c
    (fun i ↦ Optimization.isBinaryVec_iff.mp (isBinaryVec_combToBinaryZ D) i)
    (fun _ _ ↦ Optimization.isBinary_one)
    ⟨x₀, combToBinaryZ D, hx₀, fun _ ↦ le_rfl, fun i j ↦ (hx₀.1 i j).2⟩
  rw [hz_uniq x_star z_star hIP.1 hal_star] at hIP
  exact ⟨x_star, hIP, fun x hx ↦
    hMin x (combToBinaryZ D) hx (fun _ ↦ le_rfl) (fun i j ↦ (hx.1 i j).2)⟩
end IntegralityTheorems

/-! ### Guarded optimal objective evaluation -/
section GuardedObjective
/-- Finiteness of the set of binary fixed-facility IP solutions `(x, z)`. -/
theorem isFixedFacMedianIPFeasible_set_finite {I J : Type*} [Fintype I] [Fintype J]
    (d C : ℕ) (F : Finset J) :
    {p : (I → J → ℝ) × (I → ℝ) | IsFixedFacMedianIPFeasible d C F p.1 p.2}.Finite := by
  classical
  let toReal : (I → J → Bool) × (I → Bool) → (I → J → ℝ) × (I → ℝ) :=
    fun b ↦ (fun i j ↦ cond (b.1 i j) 1 0, fun i ↦ cond (b.2 i) 1 0)
  refine (Set.finite_range toReal).subset ?_
  rintro ⟨x, z⟩ h; have h' : IsFixedFacMedianIPFeasible d C F x z := h
  refine ⟨(fun i j ↦ decide (x i j = 1), fun i ↦ decide (z i = 1)), ?_⟩
  dsimp only [toReal]; ext i j
  · dsimp only; rcases (Optimization.isBinary_iff (x i j)).mp (h'.2.1 i j) with hx0 | hx1 <;>
      [simp [hx0]; simp [hx1]]
  · dsimp only; rcases (Optimization.isBinaryVec_iff.mp h'.2.2) i with hz0 | hz1 <;>
      [simp [hz0]; simp [hz1]]

/-- Minimum value of `obj` over a finite feasible set `{p | P p}`, returning `⊤` if empty. -/
noncomputable def guardedObjectiveVal {α : Type*} (P : α → Prop)
    (hFin : {p | P p}.Finite) (obj : α → ℝ) : WithTop ℝ :=
  @dite (WithTop ℝ) (∃ p, P p) (Classical.propDecidable _)
    (fun hne ↦ let S := hFin.toFinset
      have hSne : S.Nonempty := ⟨hne.choose, hFin.mem_toFinset.mpr hne.choose_spec⟩
      ((S.image obj).min' (hSne.image obj) : WithTop ℝ))
    (fun _ ↦ ⊤)

/-- `guardedObjectiveVal P hFin obj = ⊤` if and only if no `p` satisfies `P p`. -/
theorem guardedObjectiveVal_eq_top_iff {α : Type*} (P : α → Prop)
    (hFin : {p | P p}.Finite) (obj : α → ℝ) : guardedObjectiveVal P hFin obj = ⊤ ↔ ¬ ∃ p, P p := by
  classical
  simp [guardedObjectiveVal]

/-- `guardedObjectiveVal P hFin obj = (v : WithTop ℝ)` iff `v` is attained on `P` and bounds `obj`
below. -/
theorem guardedObjectiveVal_eq_coe_iff {α : Type*} (P : α → Prop)
    (hFin : {p | P p}.Finite) (obj : α → ℝ) (v : ℝ) :
    guardedObjectiveVal P hFin obj = (v : WithTop ℝ) ↔
      (∃ p, P p ∧ obj p = v) ∧ ∀ p, P p → v ≤ obj p := by
  classical
  dsimp only [guardedObjectiveVal]; split_ifs with hne
  · let S := hFin.toFinset
    have hSne : S.Nonempty := ⟨hne.choose, hFin.mem_toFinset.mpr hne.choose_spec⟩
    let vals := S.image obj; have hVne : vals.Nonempty := hSne.image obj
    change (vals.min' hVne : WithTop ℝ) = (v : WithTop ℝ) ↔ _; rw [WithTop.coe_inj]
    refine ⟨fun hv ↦ ?_, fun ⟨⟨p, hp, hobj⟩, hmin⟩ ↦ le_antisymm
      (Finset.min'_le vals v (Finset.mem_image.mpr ⟨p, hFin.mem_toFinset.mpr hp, hobj⟩))
      (Finset.le_min' vals hVne v fun y hy ↦ by
        obtain ⟨p', hpMem, rfl⟩ := Finset.mem_image.mp hy
        exact hmin p' (hFin.mem_toFinset.mp hpMem))⟩
    have hmem : vals.min' hVne ∈ vals := Finset.min'_mem vals hVne; rw [hv] at hmem
    obtain ⟨p, hpMem, hobj⟩ := Finset.mem_image.mp hmem
    exact ⟨⟨p, hFin.mem_toFinset.mp hpMem, hobj⟩, fun p' hp' ↦ hv ▸
      Finset.min'_le vals (obj p') (Finset.mem_image.mpr ⟨p', hFin.mem_toFinset.mpr hp', rfl⟩)⟩
  · exact ⟨fun h ↦ absurd h.symm WithTop.coe_ne_top, fun ⟨⟨p, hp, _⟩, _⟩ ↦ absurd ⟨p, hp⟩ hne⟩

/-- Guarded optimal value of Algorithm 2's fixed-facility $k$-median problem (`⊤` if infeasible). -/
noncomputable def fixedFacMedianOpt {I J : Type*} [Fintype I] [Fintype J]
    (c : I → J → ℝ) (d C : ℕ) (F : Finset J) : WithTop ℝ :=
  guardedObjectiveVal (fun p : (I → J → ℝ) × (I → ℝ) ↦ IsFixedFacMedianIPFeasible d C F p.1 p.2)
    (isFixedFacMedianIPFeasible_set_finite d C F) (fun p ↦ medianObj c p.1)

/-- `fixedFacMedianOpt c d C F = ⊤` iff no binary IP-feasible solution exists. -/
theorem fixedFacMedianOpt_eq_top_iff {I J : Type*} [Fintype I] [Fintype J]
    (c : I → J → ℝ) (d C : ℕ) (F : Finset J) :
    fixedFacMedianOpt c d C F = ⊤ ↔
      ¬ ∃ (x : I → J → ℝ) (z : I → ℝ), IsFixedFacMedianIPFeasible d C F x z := by
  simpa [fixedFacMedianOpt, Prod.exists] using guardedObjectiveVal_eq_top_iff
    (fun p : (I → J → ℝ) × (I → ℝ) ↦ IsFixedFacMedianIPFeasible d C F p.1 p.2)
    (isFixedFacMedianIPFeasible_set_finite d C F) (fun p ↦ medianObj c p.1)

/-- `fixedFacMedianOpt c d C F ≠ ⊤` iff `d ≤ |I|` and `d ≤ C * |F|`. -/
theorem fixedFacMedianOpt_ne_top_iff {I J : Type*} [Fintype I] [Fintype J]
    (c : I → J → ℝ) (d C : ℕ) (F : Finset J) :
    fixedFacMedianOpt c d C F ≠ ⊤ ↔ d ≤ Fintype.card I ∧ d ≤ C * F.card := by
  rw [ne_eq, fixedFacMedianOpt_eq_top_iff, not_not, exists_isFixedFacMedianIPFeasible_iff]

/-- Exact characterization of `fixedFacMedianOpt c d C F = (v : WithTop ℝ)`. -/
theorem fixedFacMedianOpt_eq_coe_iff {I J : Type*} [Fintype I] [Fintype J]
    (c : I → J → ℝ) (d C : ℕ) (F : Finset J) (v : ℝ) :
    fixedFacMedianOpt c d C F = (v : WithTop ℝ) ↔
      (∃ (x : I → J → ℝ) (z : I → ℝ), IsFixedFacMedianIPFeasible d C F x z ∧ medianObj c x = v) ∧
      ∀ (x : I → J → ℝ) (z : I → ℝ), IsFixedFacMedianIPFeasible d C F x z → v ≤ medianObj c x := by
  simpa [fixedFacMedianOpt, Prod.exists] using guardedObjectiveVal_eq_coe_iff
    (fun p : (I → J → ℝ) × (I → ℝ) ↦ IsFixedFacMedianIPFeasible d C F p.1 p.2)
    (isFixedFacMedianIPFeasible_set_finite d C F) (fun p ↦ medianObj c p.1) v

/-- Every continuous Algorithm 2 LP-feasible `(x, z)` has objective at least `fixedFacMedianOpt`. -/
theorem fixedFacMedianOpt_le_of_lpFeasible {I J : Type*} [Fintype I] [Fintype J]
    (c : I → J → ℝ) {d C : ℕ} {F : Finset J} {x : I → J → ℝ} {z : I → ℝ}
    (hlp : IsFixedFacMedianLPFeasible d C F x z) :
    fixedFacMedianOpt c d C F ≤ (medianObj c x : WithTop ℝ) := by
  obtain ⟨x_star, z_star, hIP, hMin⟩ := alg2_lp_exact_eq_ip c ⟨x, z, hlp⟩
  obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.mp <| (fixedFacMedianOpt_ne_top_iff c d C F).mpr
    ((exists_isFixedFacMedianLPFeasible_iff (I := I) (J := J) d C F).mp ⟨x, z, hlp⟩)
  rw [← hv, WithTop.coe_le_coe]
  exact (((fixedFacMedianOpt_eq_coe_iff c d C F v).mp hv.symm).2 x_star z_star hIP).trans
    (hMin x z hlp)

/-- If `fixedFacMedianOpt c d C F = (v : WithTop ℝ)`, then `v ≤ medianObj c x` for every LP
solution `(x, z)`. -/
theorem fixedFacMedianOpt_coe_le_of_lpFeasible {I J : Type*} [Fintype I] [Fintype J]
    {c : I → J → ℝ} {d C : ℕ} {F : Finset J} {v : ℝ}
    (hopt : fixedFacMedianOpt c d C F = (v : WithTop ℝ))
    {x : I → J → ℝ} {z : I → ℝ} (hlp : IsFixedFacMedianLPFeasible d C F x z) :
    v ≤ medianObj c x :=
  WithTop.coe_le_coe.mp (hopt ▸ fixedFacMedianOpt_le_of_lpFeasible c hlp)

/-- If `(x_star, z_star)` is IP-feasible and minimizes `medianObj c` over all LP solutions, then
`fixedFacMedianOpt c d C F = (medianObj c x_star : WithTop ℝ)`. -/
theorem fixedFacMedianOpt_eq_coe_of_lpMin {I J : Type*} [Fintype I] [Fintype J]
    (c : I → J → ℝ) {d C : ℕ} {F : Finset J} {x_star : I → J → ℝ} {z_star : I → ℝ}
    (hIP : IsFixedFacMedianIPFeasible d C F x_star z_star)
    (hMin : ∀ x z, IsFixedFacMedianLPFeasible d C F x z → medianObj c x_star ≤ medianObj c x) :
    fixedFacMedianOpt c d C F = (medianObj c x_star : WithTop ℝ) :=
  (fixedFacMedianOpt_eq_coe_iff c d C F (medianObj c x_star)).mpr
    ⟨⟨x_star, z_star, hIP, rfl⟩, fun x z hx ↦ hMin x z hx.1⟩

/-- Whenever `d ≤ |I|` and `d ≤ C * |F|`, a binary IP solution attains `fixedFacMedianOpt`. -/
theorem fixedFacMedianOpt_exists_attaining {I J : Type*} [Fintype I] [Fintype J]
    (c : I → J → ℝ) {d C : ℕ} {F : Finset J} (hd : d ≤ Fintype.card I) (hCap : d ≤ C * F.card) :
    ∃ x_star z_star, IsFixedFacMedianIPFeasible d C F x_star z_star ∧
      fixedFacMedianOpt c d C F = (medianObj c x_star : WithTop ℝ) :=
  let ⟨x_star, z_star, hIP, hMin⟩ := alg2_exists_binary_optimal c hd hCap
  ⟨x_star, z_star, hIP, fixedFacMedianOpt_eq_coe_of_lpMin c hIP hMin⟩

/-- Guarded optimal value of non-colocated Algorithm 2 (`I = J`, `∀ j ∈ F, z j = 0`). -/
noncomputable def fixedFacMedianOptNonColoc {J : Type*} [Fintype J]
    (c : J → J → ℝ) (d C : ℕ) (F : Finset J) : WithTop ℝ :=
  guardedObjectiveVal
    (fun p : (J → J → ℝ) × (J → ℝ) ↦ IsFixedFacMedianIPFeasible d C F p.1 p.2 ∧ ∀ j ∈ F, p.2 j = 0)
    ((isFixedFacMedianIPFeasible_set_finite (I := J) (J := J) d C F).subset fun _ hp ↦ hp.1)
    (fun p ↦ medianObj c p.1)

/-- `fixedFacMedianOptNonColoc c d C F = ⊤` iff no non-colocated binary IP solution exists. -/
theorem fixedFacMedianOptNonColoc_eq_top_iff {J : Type*} [Fintype J]
    (c : J → J → ℝ) (d C : ℕ) (F : Finset J) :
    fixedFacMedianOptNonColoc c d C F = ⊤ ↔
      ¬ ∃ (x : J → J → ℝ) (z : J → ℝ), IsFixedFacMedianIPFeasible d C F x z ∧ ∀ j ∈ F, z j = 0 := by
  simpa [fixedFacMedianOptNonColoc, Prod.exists] using guardedObjectiveVal_eq_top_iff
    (fun p : (J → J → ℝ) × (J → ℝ) ↦ IsFixedFacMedianIPFeasible d C F p.1 p.2 ∧ ∀ j ∈ F, p.2 j = 0)
    ((isFixedFacMedianIPFeasible_set_finite (I := J) (J := J) d C F).subset fun _ hp ↦ hp.1)
    (fun p ↦ medianObj c p.1)

/-- `fixedFacMedianOptNonColoc c d C F ≠ ⊤` iff `d + |F| ≤ |J|` and `d ≤ C * |F|`. -/
theorem fixedFacMedianOptNonColoc_ne_top_iff {J : Type*} [Fintype J]
    (c : J → J → ℝ) (d C : ℕ) (F : Finset J) :
    fixedFacMedianOptNonColoc c d C F ≠ ⊤ ↔ d + F.card ≤ Fintype.card J ∧ d ≤ C * F.card := by
  rw [ne_eq, fixedFacMedianOptNonColoc_eq_top_iff, not_not,
    ← exists_isFixedFacMedianLPFeasible_nonColocated_iff_card]
  exact ⟨fun ⟨x, z, hIP, hnc⟩ ↦ ⟨x, z, hIP.1, hnc⟩, fun hne ↦
    let ⟨x_star, z_star, hIP, hnc, _⟩ := alg2_nonColocated_lp_exact_eq_ip (fun _ _ ↦ (0 : ℝ)) hne
    ⟨x_star, z_star, hIP, hnc⟩⟩

/-- Exact characterization of `fixedFacMedianOptNonColoc c d C F = (v : WithTop ℝ)`. -/
theorem fixedFacMedianOptNonColoc_eq_coe_iff {J : Type*} [Fintype J]
    (c : J → J → ℝ) (d C : ℕ) (F : Finset J) (v : ℝ) :
    fixedFacMedianOptNonColoc c d C F = (v : WithTop ℝ) ↔
      (∃ (x : J → J → ℝ) (z : J → ℝ),
        IsFixedFacMedianIPFeasible d C F x z ∧ (∀ j ∈ F, z j = 0) ∧ medianObj c x = v) ∧
      ∀ (x : J → J → ℝ) (z : J → ℝ),
        IsFixedFacMedianIPFeasible d C F x z → (∀ j ∈ F, z j = 0) → v ≤ medianObj c x := by
  simpa [fixedFacMedianOptNonColoc, Prod.exists, and_assoc] using guardedObjectiveVal_eq_coe_iff
    (fun p : (J → J → ℝ) × (J → ℝ) ↦ IsFixedFacMedianIPFeasible d C F p.1 p.2 ∧ ∀ j ∈ F, p.2 j = 0)
    ((isFixedFacMedianIPFeasible_set_finite (I := J) (J := J) d C F).subset fun _ hp ↦ hp.1)
    (fun p ↦ medianObj c p.1) v

/-- Every non-colocated LP-feasible `(x, z)` has objective at least `fixedFacMedianOptNonColoc`. -/
theorem fixedFacMedianOptNonColoc_le_of_lpFeasible {J : Type*} [Fintype J]
    (c : J → J → ℝ) {d C : ℕ} {F : Finset J} {x : J → J → ℝ} {z : J → ℝ}
    (hlp : IsFixedFacMedianLPFeasible d C F x z) (hnc : ∀ j ∈ F, z j = 0) :
    fixedFacMedianOptNonColoc c d C F ≤ (medianObj c x : WithTop ℝ) := by
  obtain ⟨x_star, z_star, hIP, hnc_star, hMin⟩ :=
    alg2_nonColocated_lp_exact_eq_ip c ⟨x, z, hlp, hnc⟩
  obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.mp <|
    (fixedFacMedianOptNonColoc_ne_top_iff c d C F).mpr
      ((exists_isFixedFacMedianLPFeasible_nonColocated_iff_card d C F).mp ⟨x, z, hlp, hnc⟩)
  rw [← hv, WithTop.coe_le_coe]
  exact (((fixedFacMedianOptNonColoc_eq_coe_iff c d C F v).mp hv.symm).2
    x_star z_star hIP hnc_star).trans (hMin x z hlp hnc)

/-- If `fixedFacMedianOptNonColoc c d C F = (v : WithTop ℝ)`, then `v ≤ medianObj c x` for every
continuous non-colocated LP-feasible `(x, z)`. -/
theorem fixedFacMedianOptNonColoc_coe_le_of_lpFeasible {J : Type*} [Fintype J]
    {c : J → J → ℝ} {d C : ℕ} {F : Finset J} {v : ℝ}
    (hopt : fixedFacMedianOptNonColoc c d C F = (v : WithTop ℝ))
    {x : J → J → ℝ} {z : J → ℝ} (hlp : IsFixedFacMedianLPFeasible d C F x z)
    (hnc : ∀ j ∈ F, z j = 0) : v ≤ medianObj c x :=
  WithTop.coe_le_coe.mp (hopt ▸ fixedFacMedianOptNonColoc_le_of_lpFeasible c hlp hnc)

/-- If `(x_star, z_star)` is non-colocated IP-feasible and minimizes `medianObj c` over
non-colocated LP solutions, then `fixedFacMedianOptNonColoc` attains `medianObj c x_star`. -/
theorem fixedFacMedianOptNonColoc_eq_coe_of_lpMin {J : Type*} [Fintype J]
    (c : J → J → ℝ) {d C : ℕ} {F : Finset J} {x_star : J → J → ℝ} {z_star : J → ℝ}
    (hIP : IsFixedFacMedianIPFeasible d C F x_star z_star) (hnc : ∀ j ∈ F, z_star j = 0)
    (hMin : ∀ x z, IsFixedFacMedianLPFeasible d C F x z → (∀ j ∈ F, z j = 0) →
      medianObj c x_star ≤ medianObj c x) :
    fixedFacMedianOptNonColoc c d C F = (medianObj c x_star : WithTop ℝ) :=
  (fixedFacMedianOptNonColoc_eq_coe_iff c d C F (medianObj c x_star)).mpr
    ⟨⟨x_star, z_star, hIP, hnc, rfl⟩, fun x z hx hnc' ↦ hMin x z hx.1 hnc'⟩

/-- Whenever `d + |F| ≤ |J|` and `d ≤ C * |F|`, a binary solution attains
`fixedFacMedianOptNonColoc`. -/
theorem fixedFacMedianOptNonColoc_exists_attaining {J : Type*} [Fintype J]
    (c : J → J → ℝ) {d C : ℕ} {F : Finset J}
    (hdk : d + F.card ≤ Fintype.card J) (hCap : d ≤ C * F.card) :
    ∃ x_star z_star, IsFixedFacMedianIPFeasible d C F x_star z_star ∧ (∀ j ∈ F, z_star j = 0) ∧
      fixedFacMedianOptNonColoc c d C F = (medianObj c x_star : WithTop ℝ) :=
  let ⟨x_star, z_star, hIP, hnc, hMin⟩ := alg2_nonColocated_lp_exact_eq_ip c
    ((exists_isFixedFacMedianLPFeasible_nonColocated_iff_card d C F).mpr ⟨hdk, hCap⟩)
  ⟨x_star, z_star, hIP, hnc, fixedFacMedianOptNonColoc_eq_coe_of_lpMin c hIP hnc hMin⟩

/-- The unconstrained fixed-facility optimum is at most the non-colocated optimum. -/
theorem fixedFacMedianOpt_le_fixedFacMedianOptNonColoc {J : Type*} [Fintype J]
    (c : J → J → ℝ) (d C : ℕ) (F : Finset J) :
    fixedFacMedianOpt c d C F ≤ fixedFacMedianOptNonColoc c d C F := by
  by_cases htop : fixedFacMedianOptNonColoc c d C F = ⊤
  · rw [htop]; exact le_top
  · obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.mp htop
    obtain ⟨x, z, hIP, -, hobj⟩ := ((fixedFacMedianOptNonColoc_eq_coe_iff c d C F v).mp hv.symm).1
    rw [← hv, ← hobj]; exact fixedFacMedianOpt_le_of_lpFeasible c hIP.1
end GuardedObjective

/-! ### Figure 2(d) full-JFDLP integrality gap witness -/
section IntegralityGapWitness
/-- Concrete Figure 2(d) sharpness witness showing that the full JFDLP LP relaxation (where facility
locations `y` are variable) is strictly non-integral: on `I = Fin 3`, `J = Fin 3`, `d = 3`,
`k = 2`, `C = 2`, and `c i j = if i = j then 0 else 1`, the fractional solution
`y = 2/3, z = 1, x = I_3` achieves `medianObj = 0`, whereas every binary solution
`IsJfdlpFeasible 3 2 2 x y z` has `1 ≤ medianObj c x` (and `1` is attained). -/
theorem full_jfdlp_strict_integrality_gap :
    let c : Fin 3 → Fin 3 → ℝ := fun i j ↦ if i = j then 0 else 1
    let xLP : Fin 3 → Fin 3 → ℝ := fun i j ↦ if i = j then 1 else 0
    let yLP : Fin 3 → ℝ := fun _ ↦ 2 / 3
    let zLP : Fin 3 → ℝ := fun _ ↦ 1
    IsJfdlpLPFeasible 3 2 2 xLP yLP zLP ∧ medianObj c xLP = 0 ∧
      (∀ x y z, IsJfdlpFeasible 3 2 2 x y z → 1 ≤ medianObj c x) ∧
      ∃ xIP yIP zIP, IsJfdlpFeasible 3 2 2 xIP yIP zIP ∧ medianObj c xIP = 1 := by
  intro c xLP yLP zLP
  have hLP : IsJfdlpLPFeasible 3 2 2 xLP yLP zLP := by
    rw [isJfdlpLPFeasible_iff, Optimization.isUnitIntervalVec_iff,
      Optimization.isUnitIntervalVec_iff]
    refine ⟨fun i j ↦ ?_, fun _ ↦ by dsimp only [yLP]; norm_num,
      fun _ ↦ by dsimp only [zLP]; norm_num, fun i ↦ by fin_cases i <;> simp [xLP, zLP],
      by rw [Fin.sum_univ_three]; dsimp only [yLP]; norm_num,
      fun j ↦ by fin_cases j <;> (rw [Fin.sum_univ_three]; simp [xLP, yLP]; norm_num),
      by rw [Fin.sum_univ_three]; dsimp only [zLP]; norm_num⟩
    fin_cases i <;> fin_cases j <;> simp [xLP]
  have hObjLP : medianObj c xLP = 0 := by rw [medianObj_apply]; simp [c, xLP]
  have hGap : ∀ x y z, IsJfdlpFeasible 3 2 2 x y z → 1 ≤ medianObj c x := by
    intro x y z hFeas
    rw [isJfdlpFeasible_iff, Optimization.isBinaryVec_iff, Optimization.isBinaryVec_iff] at hFeas
    rcases hFeas with ⟨hxB, hyB, hzB, hrow, hySum, hcap, hzSum⟩
    have hz_all : ∀ i : Fin 3, z i = 1 := fun i ↦ by
      by_contra hne
      have h0 : z i = 0 := (hzB i).eq_zero_of_ne_one hne
      have hzle : ∀ k : Fin 3, z k ≤ 1 := fun k ↦ (hzB k).le_one
      have h3 : z 0 + z 1 + z 2 = 3 := by rw [← Fin.sum_univ_three]; simpa using hzSum
      fin_cases i <;> (dsimp at h0; linarith [h0, hzle 0, hzle 1, hzle 2, h3])
    have hy_zero : ∃ j₀ : Fin 3, y j₀ = 0 := by
      by_contra hno; push Not at hno
      have hy_all : ∀ j : Fin 3, y j = 1 := fun j ↦ (hyB j).eq_one_of_ne_zero (hno j)
      have h3 : ∑ j : Fin 3, y j = 3 := by rw [Fin.sum_univ_three]; simp only [hy_all]; norm_num
      have h2 : ∑ j : Fin 3, y j = 2 := by simpa using hySum
      linarith
    obtain ⟨j₀, hj₀⟩ := hy_zero
    have hcap0 := hcap j₀; rw [hj₀, mul_zero] at hcap0
    have hx_nonneg : ∀ i j, 0 ≤ x i j := fun i j ↦ (hxB i j).nonneg
    have hxj₀ : x j₀ j₀ = 0 := le_antisymm
      ((Finset.single_le_sum (fun i _ ↦ hx_nonneg i j₀) (Finset.mem_univ j₀)).trans hcap0)
      (hx_nonneg j₀ j₀)
    have hrow_eq : ∑ j : Fin 3, c j₀ j * x j₀ j = ∑ j : Fin 3, x j₀ j := Finset.sum_congr rfl
      fun j _ ↦ by
        by_cases hj : j = j₀ <;> [subst hj; skip]
        · rw [hxj₀, mul_zero]
        · dsimp only [c]; simp only [Ne.symm hj, ↓reduceIte, one_mul]
    have hterm_nonneg : ∀ i : Fin 3, 0 ≤ ∑ j : Fin 3, c i j * x i j := fun i ↦
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (by dsimp only [c]; split_ifs <;> norm_num)
        (hx_nonneg i j)
    rw [medianObj_apply]
    exact (hz_all j₀).symm.trans_le <| (hrow j₀).symm.trans_le <| hrow_eq.symm.trans_le <|
      Finset.single_le_sum (fun i _ ↦ hterm_nonneg i) (Finset.mem_univ j₀)
  let xIP : Fin 3 → Fin 3 → ℝ := fun i j ↦ if j = (if i = 2 then 0 else i) then 1 else 0
  let yIP : Fin 3 → ℝ := fun j ↦ if j = 2 then 0 else 1
  let zIP : Fin 3 → ℝ := fun _ ↦ 1
  have hIP : IsJfdlpFeasible 3 2 2 xIP yIP zIP := by
    rw [isJfdlpFeasible_iff, Optimization.isBinaryVec_iff, Optimization.isBinaryVec_iff]
    refine ⟨fun i j ↦ Optimization.isBinary_ite _,
      fun j ↦ by simpa [yIP] using nonColoc_allowed_isBinary {2} j,
      fun _ ↦ Optimization.isBinary_one, fun i ↦ by fin_cases i <;> simp [xIP, zIP],
      by rw [Fin.sum_univ_three]; simp [yIP]; norm_num, fun j ↦ ?_,
      by rw [Fin.sum_univ_three]; simp [zIP]; norm_num⟩
    (fin_cases j <;> rw [Fin.sum_univ_three] <;> simp [xIP, yIP]); norm_num
  exact ⟨hLP, hObjLP, hGap, xIP, yIP, zIP, hIP,
    by rw [medianObj_apply, Fin.sum_univ_three]; simp [c, xIP]⟩

/-- Concrete Figure 2(b) sharpness witness showing that the fixed-demand variable-facility
$k$-median LP relaxation (`z` fixed to `1` and facility locations `y` variable) is strictly
non-integral: on `I = Fin 3`, `J = Fin 3`, `d = 3`, `k = 2`, `C = 2`, and
`c i j = if i = j then 0 else 1`, the fractional solution `x = I_3, y = 2/3` achieves
`medianObj = 0`, whereas every binary solution `IsJfdlpFeasible 3 2 2 x y (fun _ ↦ 1)` has
`1 ≤ medianObj c x` (and `1` is attained). -/
theorem fig2b_fixed_demand_strict_integrality_gap :
    let c : Fin 3 → Fin 3 → ℝ := fun i j ↦ if i = j then 0 else 1
    let xLP : Fin 3 → Fin 3 → ℝ := fun i j ↦ if i = j then 1 else 0
    let yLP : Fin 3 → ℝ := fun _ ↦ 2 / 3
    let zFixed : Fin 3 → ℝ := fun _ ↦ 1
    IsJfdlpLPFeasible 3 2 2 xLP yLP zFixed ∧ medianObj c xLP = 0 ∧
      (∀ x y, IsJfdlpFeasible 3 2 2 x y zFixed → 1 ≤ medianObj c x) ∧
      ∃ xIP yIP, IsJfdlpFeasible 3 2 2 xIP yIP zFixed ∧ medianObj c xIP = 1 := by
  intro c xLP yLP zFixed
  obtain ⟨hLP, hObjLP, hGap, -, -, -, -, -⟩ := full_jfdlp_strict_integrality_gap
  let xIP : Fin 3 → Fin 3 → ℝ := fun i j ↦ if j = (if i = 2 then 0 else i) then 1 else 0
  let yIP : Fin 3 → ℝ := fun j ↦ if j = 2 then 0 else 1
  have hIP : IsJfdlpFeasible 3 2 2 xIP yIP zFixed := by
    rw [isJfdlpFeasible_iff, Optimization.isBinaryVec_iff, Optimization.isBinaryVec_iff]
    refine ⟨fun i j ↦ Optimization.isBinary_ite _,
      fun j ↦ by simpa [yIP] using nonColoc_allowed_isBinary {2} j,
      fun _ ↦ Optimization.isBinary_one, fun i ↦ by fin_cases i <;> simp [xIP, zFixed],
      by rw [Fin.sum_univ_three]; simp [yIP]; norm_num, fun j ↦ ?_,
      by rw [Fin.sum_univ_three]; simp [zFixed]; norm_num⟩
    (fin_cases j <;> rw [Fin.sum_univ_three] <;> simp [xIP, yIP]); norm_num
  exact ⟨hLP, hObjLP, fun x y h ↦ hGap x y zFixed h, xIP, yIP, hIP,
    by rw [medianObj_apply, Fin.sum_univ_three]; simp [c, xIP]⟩

end IntegralityGapWitness

end Papers.arxiv_2211_12587
