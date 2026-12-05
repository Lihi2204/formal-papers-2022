module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoze Wu, Aleksandar Zeljić, Guy Katz,
   Clark Barrett, "Efficient Neural Network Analysis with Sum-of-Infeasibilities",
   arXiv:2203.11201 (v1), https://arxiv.org/abs/2203.11201. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_11201.Network
public import Mathlib.Algebra.Module.LinearMap.Defs

/-!
# Planet Relaxation, Sum-of-Infeasibilities, Condition 1, and Theorem 1

Formalizes the Planet linear relaxation of ReLU neural-network verification queries, the ReLU error
`reluError` and Sum-of-Infeasibilities function `soiFun`, Condition 1 (`SoICondition`), Theorem 1
(`soi_satisfies_condition_one`), linear phase-pattern cost functions `phaseCostFun`, and the
Eq. (5) minimization rearrangement (`sInf_soiFun_eq_sInf_costOf`).

## Main declarations

- `reluTriangle`, `planetNeuronRel`, `planetNeuronRel_of_relu`: Planet triangle relaxation on
  crossing ReLUs (`l < 0 < u`) and exact linear constraints on fixed ReLUs (`0 ≤ l` or `u ≤ 0`).
- `NeuronBounds`, `SoundBounds`, `PlanetReluHolds`, `PlanetModels`, `PlanetSat`, `PlanetUnsat`:
  variable bounds and the Planet convex relaxation `\rlx{φ}` of a `VerificationQuery`.
- `planetRelaxation_sound_unsat`, `planetModels_iff_models_of_all_fixed`: soundness of the Planet
  relaxation and exactness once every ReLU is fixed.
- `reluError`, `soiFun`: ReLU infeasibility `E(n) = min (n^a - n^b) n^a` and global SoI
  `f_soi = ∑ n ∈ R(N), E(n)`.
- `SoICondition`, `soi_satisfies_condition_one`: Condition 1 and Theorem 1 proving that `soiFun`
  satisfies Condition 1 with respect to `PlanetModels`.
- `phaseTerm`, `phaseCostFun`, `phaseCostLinearMap`, `phasePatternSet`,
  `phaseCostFun_injective`, `soiFun_eq_phaseCostFun_of_matchesPattern`,
  `soiFun_eq_sInf_phaseCostFun`: decomposition of `soiFun` into `2 ^ |R(N)|` linear phase patterns.
- `costOf`, `sInf_soiFun_eq_sInf_costOf`, `exists_costOf_eq_zero_of_isSat`,
  `isSat_of_attained_costOf_eq_zero`: Eq. (5) global minimization rearrangement and zero-cost
  characterization of satisfiability.

## Source correspondence

From `arXiv:2203.11201v1`, Sections 3 and 4 (`30background.tex`, `31soi.tex`):
- `30background.tex:62-84`, `plots/relu.tex`: `reluTriangle`,
  `planetNeuronRel`, `NeuronBounds`, `PlanetModels`, `planetRelaxation_sound_unsat`.
- `31soi.tex:52-56` (, Condition 1): `SoICondition`.
- `31soi.tex:70-98` (, Eq. (3); , Eq. (4)): `reluError`, `soiFun`.
- `31soi.tex:99-114` (Theorem 1): `soi_satisfies_condition_one`.
- `31soi.tex:129-179` (, Eq. (5)): `phaseTerm`, `phaseCostFun`,
  `phaseCostLinearMap`, `phasePatternSet`, `soiFun_eq_phaseCostFun_of_matchesPattern`,
  `soiFun_eq_sInf_phaseCostFun`, `costOf`, `sInf_soiFun_eq_sInf_costOf`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2203_11201

open scoped BigOperators
open VerificationQuery

/-! ### 1. Planet Relaxation of Single ReLU Constraints -/

section PlanetNeuron

/-- The three Planet triangle inequalities on `(b, a)` with lower bound `l` and upper bound `u`:
`a ≥ 0`, `a ≥ b`, and `a ≤ (u / (u - l)) * b - (u * l) / (u - l)`. Intended for crossing ReLUs
(`l < 0 < u`); see `planetNeuronRel` for the full piecewise Planet relaxation. -/
def reluTriangle (l u b a : ℝ) : Prop :=
  0 ≤ a ∧ b ≤ a ∧ a ≤ (u / (u - l)) * b - (u * l) / (u - l)

lemma reluTriangle_def (l u b a : ℝ) :
    reluTriangle l u b a = (0 ≤ a ∧ b ≤ a ∧ a ≤ (u / (u - l)) * b - (u * l) / (u - l)) :=
  rfl

@[simp, grind =]
lemma reluTriangle_iff (l u b a : ℝ) :
    reluTriangle l u b a ↔ 0 ≤ a ∧ b ≤ a ∧ a ≤ (u / (u - l)) * b - (u * l) / (u - l) :=
  Iff.rfl

/-- On any crossing interval `[l, u]` with `l ≤ 0 ≤ u` and `l < u`, `a = Real.relu b` satisfies the
three Planet triangle constraints. -/
theorem reluTriangle_of_relu {l u b : ℝ} (hl : l ≤ 0) (hu : 0 ≤ u) (hlt : l < u)
    (hlb : l ≤ b) (hbu : b ≤ u) : reluTriangle l u b (Real.relu b) := by
  refine ⟨Real.relu_nonneg b, Real.le_relu b, ?_⟩
  have hudiff : 0 < u - l := sub_pos.mpr hlt
  rw [← sub_nonneg]
  rcases le_total b 0 with hb | hb
  · rw [Real.relu_of_nonpos hb, sub_zero]
    have hnum : 0 ≤ u * (b - l) := mul_nonneg hu (sub_nonneg.mpr hlb)
    have hid : (u / (u - l)) * b - (u * l) / (u - l) = u * (b - l) / (u - l) := by
      field_simp [hudiff.ne']
    rw [hid]
    exact div_nonneg hnum hudiff.le
  · rw [Real.relu_of_nonneg hb]
    have hnum : 0 ≤ (-l) * (u - b) := mul_nonneg (neg_nonneg.mpr hl) (sub_nonneg.mpr hbu)
    have hid : (u / (u - l)) * b - (u * l) / (u - l) - b = (-l) * (u - b) / (u - l) := by
      field_simp [hudiff.ne']
      ring
    rw [hid]
    exact div_nonneg hnum hudiff.le

/-- Full piecewise Planet relaxation of `a = ReLU(b)` given pre-activation interval `[l, u]`:
- if `0 ≤ l`, the ReLU is fixed active (`a = b`);
- else if `u ≤ 0`, the ReLU is fixed inactive (`a = 0`);
- else (`l < 0 < u`), the ReLU is unfixed and constrained by `reluTriangle l u b a`. -/
def planetNeuronRel (l u b a : ℝ) : Prop :=
  l ≤ b ∧ b ≤ u ∧
    if 0 ≤ l then a = b
    else if u ≤ 0 then a = 0
    else reluTriangle l u b a

lemma planetNeuronRel_def (l u b a : ℝ) :
    planetNeuronRel l u b a =
      (l ≤ b ∧ b ≤ u ∧
        if 0 ≤ l then a = b
        else if u ≤ 0 then a = 0
        else reluTriangle l u b a) :=
  rfl

/-- Soundness of the Planet neuron relaxation: if `b ∈ [l, u]`, then `(b, Real.relu b)` satisfies
`planetNeuronRel l u`. -/
theorem planetNeuronRel_of_relu {l u b : ℝ} (hlb : l ≤ b) (hbu : b ≤ u) :
    planetNeuronRel l u b (Real.relu b) := by
  refine ⟨hlb, hbu, ?_⟩
  split_ifs with hl hu
  · exact Real.relu_of_nonneg (hl.trans hlb)
  · exact Real.relu_of_nonpos (hbu.trans hu)
  · exact reluTriangle_of_relu (le_of_not_ge hl) (le_of_not_ge hu)
      (lt_of_not_ge hl |>.trans (lt_of_not_ge hu)) hlb hbu

/-- Any pair `(b, a)` satisfying `planetNeuronRel l u` satisfies `0 ≤ a`. -/
theorem planetNeuronRel.nonneg {l u b a : ℝ} (h : planetNeuronRel l u b a) : 0 ≤ a := by
  rcases h with ⟨hlb, _, hif⟩
  split_ifs at hif with hl hu
  · exact hif ▸ hl.trans hlb
  · exact hif ▸ le_rfl
  · exact hif.1

/-- Any pair `(b, a)` satisfying `planetNeuronRel l u` satisfies `b ≤ a`. -/
theorem planetNeuronRel.le_post {l u b a : ℝ} (h : planetNeuronRel l u b a) : b ≤ a := by
  rcases h with ⟨_, hbu, hif⟩
  split_ifs at hif with hl hu
  · exact hif ▸ le_rfl
  · exact hif ▸ hbu.trans hu
  · exact hif.2.1

/-- If `0 ≤ l` (fixed active), `planetNeuronRel l u b a` forces `a = Real.relu b`. -/
theorem planetNeuronRel.eq_relu_of_nonneg {l u b a : ℝ} (h : planetNeuronRel l u b a)
    (hl : 0 ≤ l) : a = Real.relu b := by
  rcases h with ⟨hlb, _, hif⟩
  rw [ite_eq_left hl] at hif
  rw [hif, Real.relu_of_nonneg (hl.trans hlb)]

/-- If `u ≤ 0` (fixed inactive), `planetNeuronRel l u b a` forces `a = Real.relu b`. -/
theorem planetNeuronRel.eq_relu_of_nonpos {l u b a : ℝ} (h : planetNeuronRel l u b a)
    (hu : u ≤ 0) : a = Real.relu b := by
  rcases h with ⟨hlb, hbu, hif⟩
  split_ifs at hif with hl
  · have hb0 : b = 0 := le_antisymm (hbu.trans hu) (hl.trans hlb)
    rw [hif, hb0, Real.relu_zero]
  · rw [hif, Real.relu_of_nonpos (hbu.trans hu)]

end PlanetNeuron

/-! ### 2. Network Bounds and Planet Query Relaxation -/

/-- Validated pre-activation lower and upper bounds `(l, u)` on every intermediate ReLU neuron of a
layered ReLU network. -/
@[ext]
structure NeuronBounds {N : Type*} (net : ReluNetwork N) : Type _ where
  /-- Lower bound `l(r)` on pre-activation variable `r^b`. -/
  lower : net.ReluNeuron → ℝ
  /-- Upper bound `u(r)` on pre-activation variable `r^b`. -/
  upper : net.ReluNeuron → ℝ
  /-- Consistency of interval endpoints `l(r) ≤ u(r)`. -/
  lower_le_upper : ∀ r : net.ReluNeuron, lower r ≤ upper r

namespace NeuronBounds

variable {N : Type*} {net : ReluNetwork N}

/-- A ReLU neuron is fixed under bounds `b` if its phase is uniquely determined (`0 ≤ l` or
`u ≤ 0`). -/
def IsFixed (b : NeuronBounds net) (r : net.ReluNeuron) : Prop :=
  0 ≤ b.lower r ∨ b.upper r ≤ 0

lemma isFixed_def (b : NeuronBounds net) (r : net.ReluNeuron) :
    b.IsFixed r = (0 ≤ b.lower r ∨ b.upper r ≤ 0) :=
  rfl

/-- A ReLU neuron is unfixed (crossing) under bounds `b` if `l < 0 < u`. -/
def IsUnfixed (b : NeuronBounds net) (r : net.ReluNeuron) : Prop :=
  b.lower r < 0 ∧ 0 < b.upper r

lemma isUnfixed_def (b : NeuronBounds net) (r : net.ReluNeuron) :
    b.IsUnfixed r = (b.lower r < 0 ∧ 0 < b.upper r) :=
  rfl

lemma isFixed_iff_not_isUnfixed (b : NeuronBounds net) (r : net.ReluNeuron) :
    b.IsFixed r ↔ ¬ b.IsUnfixed r := by
  simp only [IsFixed, IsUnfixed]
  constructor
  · rintro (h | h) ⟨h1, h2⟩ <;> linarith
  · intro h
    by_cases hl : 0 ≤ b.lower r
    · exact Or.inl hl
    · by_cases hu : b.upper r ≤ 0
      · exact Or.inr hu
      · exact absurd ⟨lt_of_not_ge hl, lt_of_not_ge hu⟩ h

lemma isUnfixed_iff_not_isFixed (b : NeuronBounds net) (r : net.ReluNeuron) :
    b.IsUnfixed r ↔ ¬ b.IsFixed r := by
  rw [isFixed_iff_not_isUnfixed, not_not]

end NeuronBounds

section PlanetRelaxation

variable {N : Type*} {net : ReluNetwork N}

/-- Soundness of pre-activation bounds `b` for a query `q`: every exact satisfying assignment of
`q` respects `[b.lower r, b.upper r]` at every ReLU neuron `r`. -/
def SoundBounds [Fintype N] (q : VerificationQuery net) (b : NeuronBounds net) : Prop :=
  ∀ α : Assignment net, q.Models α →
    ∀ r : net.ReluNeuron,
      b.lower r ≤ preVal net α r.1 r.2.not_isInput ∧
        preVal net α r.1 r.2.not_isInput ≤ b.upper r

lemma soundBounds_def [Fintype N] (q : VerificationQuery net) (b : NeuronBounds net) :
    SoundBounds q b =
      (∀ α : Assignment net, q.Models α →
        ∀ r : net.ReluNeuron,
          b.lower r ≤ preVal net α r.1 r.2.not_isInput ∧
            preVal net α r.1 r.2.not_isInput ≤ b.upper r) :=
  rfl

/-- Relaxed Planet constraints for all intermediate ReLU neurons under bounds `b`. -/
def PlanetReluHolds (net : ReluNetwork N) (b : NeuronBounds net) (α : Assignment net) : Prop :=
  ∀ r : net.ReluNeuron,
    planetNeuronRel (b.lower r) (b.upper r)
      (preVal net α r.1 r.2.not_isInput) (postVal net α r.1)

lemma planetReluHolds_def (net : ReluNetwork N) (b : NeuronBounds net) (α : Assignment net) :
    PlanetReluHolds net b α =
      (∀ r : net.ReluNeuron,
        planetNeuronRel (b.lower r) (b.upper r)
          (preVal net α r.1 r.2.not_isInput) (postVal net α r.1)) :=
  rfl

/-- Satisfaction of the Planet convex relaxation under bounds `b`: affine neuron equations,
Planet ReLU constraints, and `P_in ∧ ¬ P_out`. -/
def PlanetModels [Fintype N] (q : VerificationQuery net) (b : NeuronBounds net)
    (α : Assignment net) : Prop :=
  AffineHolds net α ∧ PlanetReluHolds net b α ∧ NegPropHolds q α

lemma planetModels_def [Fintype N] (q : VerificationQuery net) (b : NeuronBounds net)
    (α : Assignment net) :
    PlanetModels q b α = (AffineHolds net α ∧ PlanetReluHolds net b α ∧ NegPropHolds q α) :=
  rfl

@[simp, grind =]
lemma planetModels_iff [Fintype N] (q : VerificationQuery net) (b : NeuronBounds net)
    (α : Assignment net) :
    PlanetModels q b α ↔ AffineHolds net α ∧ PlanetReluHolds net b α ∧ NegPropHolds q α :=
  Iff.rfl

/-- Satisfiability of the Planet convex relaxation `PlanetModels q b`. -/
def PlanetSat [Fintype N] (q : VerificationQuery net) (b : NeuronBounds net) : Prop :=
  ∃ α : Assignment net, PlanetModels q b α

/-- Unsatisfiability of the Planet convex relaxation `PlanetModels q b`. -/
def PlanetUnsat [Fintype N] (q : VerificationQuery net) (b : NeuronBounds net) : Prop :=
  ¬ PlanetSat q b

variable [Fintype N]

/-- Over-approximation: under sound bounds `b`, every exact solution of `q` satisfies the Planet
convex relaxation `PlanetModels q b`. -/
theorem planetModels_of_models {q : VerificationQuery net} {b : NeuronBounds net}
    (hb : SoundBounds q b) {α : Assignment net} (hα : q.Models α) :
    PlanetModels q b α := by
  refine ⟨hα.1, fun r ↦ ?_, hα.2.2⟩
  have hbd := hb α hα r
  rw [hα.2.1 r]
  exact planetNeuronRel_of_relu hbd.1 hbd.2

/-- Soundness for unsatisfiability: if the Planet relaxation is unsatisfiable under sound bounds
`b`, then `q` is unsatisfiable and `q.prop` holds. -/
theorem planetRelaxation_sound_unsat {q : VerificationQuery net} {b : NeuronBounds net}
    (hb : SoundBounds q b) (hunsat : PlanetUnsat q b) :
    q.IsUnsat ∧ q.prop.Holds := by
  have hq : q.IsUnsat := fun ⟨α, hα⟩ ↦ hunsat ⟨α, planetModels_of_models hb hα⟩
  exact ⟨hq, (isUnsat_iff_holds q).mp hq⟩

/-- Exactness from a relaxed witness: if `α` satisfies both the Planet relaxation and exact ReLU
constraints, then `α` solves `q` and `q.prop` fails to hold. -/
theorem models_of_planetModels_of_reluHolds {q : VerificationQuery net} {b : NeuronBounds net}
    {α : Assignment net} (hp : PlanetModels q b α) (hrelu : ReluHolds net α) :
    q.Models α ∧ ¬ q.prop.Holds := by
  have hm : q.Models α := ⟨hp.1, hrelu, hp.2.2⟩
  exact ⟨hm, (isSat_iff_not_holds q).mp ⟨α, hm⟩⟩

/-- When every ReLU neuron is fixed (`0 ≤ l` or `u ≤ 0`) under sound bounds `b`, the Planet
relaxation is exact (`PlanetModels q b α ↔ q.Models α`). -/
theorem planetModels_iff_models_of_all_fixed {q : VerificationQuery net} {b : NeuronBounds net}
    (hb : SoundBounds q b) (hfixed : ∀ r : net.ReluNeuron, b.IsFixed r) (α : Assignment net) :
    PlanetModels q b α ↔ q.Models α := by
  refine ⟨fun hp ↦ ⟨hp.1, fun r ↦ ?_, hp.2.2⟩, planetModels_of_models hb⟩
  rcases hfixed r with hl | hu
  · exact (hp.2.1 r).eq_relu_of_nonneg hl
  · exact (hp.2.1 r).eq_relu_of_nonpos hu

end PlanetRelaxation

/-! ### 3. Sum-of-Infeasibilities Function, Condition 1, and Theorem 1 -/

section SumOfInfeasibilities

variable {N : Type*} (net : ReluNetwork N)

/-- ReLU infeasibility error `E(r) = min(r^a - r^b, r^a)` measuring deviation from `r^a = ReLU(r^b)`
on a single ReLU neuron `r`. -/
def reluError (α : Assignment net) (r : net.ReluNeuron) : ℝ :=
  min (postVal net α r.1 - preVal net α r.1 r.2.not_isInput) (postVal net α r.1)

lemma reluError_def (α : Assignment net) (r : net.ReluNeuron) :
    reluError net α r =
      min (postVal net α r.1 - preVal net α r.1 r.2.not_isInput) (postVal net α r.1) :=
  rfl

@[simp, grind =]
lemma reluError_apply (α : Assignment net) (r : net.ReluNeuron) :
    reluError net α r =
      min (postVal net α r.1 - preVal net α r.1 r.2.not_isInput) (postVal net α r.1) :=
  rfl

/-- Under `0 ≤ a` and `b ≤ a`, the ReLU error `min (a - b) a` is nonnegative. -/
theorem reluError_nonneg {α : Assignment net} {r : net.ReluNeuron}
    (ha : 0 ≤ postVal net α r.1) (hba : preVal net α r.1 r.2.not_isInput ≤ postVal net α r.1) :
    0 ≤ reluError net α r :=
  le_min (sub_nonneg.mpr hba) ha

/-- Every assignment satisfying the Planet ReLU constraints has nonnegative ReLU error at every ReLU
neuron. -/
theorem reluError_nonneg_of_planetReluHolds {b : NeuronBounds net} {α : Assignment net}
    (hp : PlanetReluHolds net b α) (r : net.ReluNeuron) : 0 ≤ reluError net α r :=
  reluError_nonneg net (hp r).nonneg (hp r).le_post

/-- Exact ReLU characterization: `reluError net α r = 0` if and only if
`postVal net α r.1 = Real.relu (preVal net α r.1 _)`. -/
theorem reluError_eq_zero_iff (α : Assignment net) (r : net.ReluNeuron) :
    reluError net α r = 0 ↔
      postVal net α r.1 = Real.relu (preVal net α r.1 r.2.not_isInput) := by
  rw [reluError_apply, Real.relu_def]
  rcases min_cases (postVal net α r.1 - preVal net α r.1 r.2.not_isInput)
      (postVal net α r.1) with ⟨hmin, hle⟩ | ⟨hmin, hlt⟩
  · rw [hmin, max_eq_right (by linarith)]
    exact sub_eq_zero
  · rw [hmin, max_eq_left (by linarith)]

/-- Sum-of-Infeasibilities objective function `f_soi(α) = ∑ r ∈ R(N), E(r)`. -/
noncomputable def soiFun [Fintype N] (α : Assignment net) : ℝ :=
  ∑ r : net.ReluNeuron, reluError net α r

lemma soiFun_def [Fintype N] (α : Assignment net) :
    soiFun net α = ∑ r : net.ReluNeuron, reluError net α r :=
  rfl

/-- Subject to Planet ReLU constraints, `soiFun` is nonnegative. -/
theorem soiFun_nonneg_of_planetReluHolds [Fintype N] {b : NeuronBounds net} {α : Assignment net}
    (hp : PlanetReluHolds net b α) : 0 ≤ soiFun net α :=
  Finset.sum_nonneg fun r _ ↦ reluError_nonneg_of_planetReluHolds net hp r

/-- If `α` satisfies all exact ReLU constraints, then `soiFun net α = 0`. -/
theorem soiFun_eq_zero_of_reluHolds [Fintype N] {α : Assignment net} (hrelu : ReluHolds net α) :
    soiFun net α = 0 :=
  Finset.sum_eq_zero fun r _ ↦ (reluError_eq_zero_iff net α r).mpr (hrelu r)

/-- If `α` satisfies the Planet ReLU constraints and `soiFun net α ≤ 0`, then `α` satisfies every
exact ReLU constraint. -/
theorem reluHolds_of_planetReluHolds_of_soiFun_le_zero [Fintype N] {b : NeuronBounds net}
    {α : Assignment net} (hp : PlanetReluHolds net b α) (hsoi : soiFun net α ≤ 0) :
    ReluHolds net α := by
  have hnonneg : ∀ r ∈ (Finset.univ : Finset net.ReluNeuron), 0 ≤ reluError net α r :=
    fun r _ ↦ reluError_nonneg_of_planetReluHolds net hp r
  have hzero : soiFun net α = 0 :=
    le_antisymm hsoi (Finset.sum_nonneg hnonneg)
  intro r
  rw [← reluError_eq_zero_iff net α r]
  exact (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hzero r (Finset.mem_univ r)

end SumOfInfeasibilities

section ConditionOne

variable {N : Type*} {net : ReluNetwork N}

/-- Exactness-at-nonpositivity condition: a cost function `f` characterizes exact query
satisfaction `q.Models` within a convex relaxation predicate `rlxPred` if
`q.Models α ↔ rlxPred α ∧ f α ≤ 0`. -/
def SoICondition [Fintype N] (q : VerificationQuery net)
    (rlxPred : Assignment net → Prop) (f : Assignment net → ℝ) : Prop :=
  ∀ α : Assignment net, q.Models α ↔ rlxPred α ∧ f α ≤ 0

lemma soiCondition_def [Fintype N] (q : VerificationQuery net)
    (rlxPred : Assignment net → Prop) (f : Assignment net → ℝ) :
    SoICondition q rlxPred f = (∀ α : Assignment net, q.Models α ↔ rlxPred α ∧ f α ≤ 0) :=
  rfl

@[simp, grind =]
lemma soiCondition_iff [Fintype N] (q : VerificationQuery net)
    (rlxPred : Assignment net → Prop) (f : Assignment net → ℝ) :
    SoICondition q rlxPred f ↔ ∀ α : Assignment net, q.Models α ↔ rlxPred α ∧ f α ≤ 0 :=
  Iff.rfl

/-- For any verification query `q` on a layered ReLU network and its Planet relaxation
`PlanetModels q b` under sound bounds `b`, the Sum-of-Infeasibilities function `soiFun net`
satisfies `SoICondition`. -/
theorem soi_satisfies_condition_one [Fintype N]
    (q : VerificationQuery net) (b : NeuronBounds net) (hb : SoundBounds q b) :
    SoICondition q (PlanetModels q b) (soiFun net) := by
  intro α
  constructor
  · intro hα
    exact ⟨planetModels_of_models hb hα, (soiFun_eq_zero_of_reluHolds net hα.2.1).le⟩
  · rintro ⟨hp, hle⟩
    exact ⟨hp.1, reluHolds_of_planetReluHolds_of_soiFun_le_zero net hp.2.1 hle, hp.2.2⟩

/-- Reduction of query satisfiability to existence of a Planet-feasible assignment with
`soiFun net α ≤ 0`. -/
theorem isSat_iff_exists_planetModels_soiFun_le_zero [Fintype N]
    (q : VerificationQuery net) (b : NeuronBounds net) (hb : SoundBounds q b) :
    q.IsSat ↔ ∃ α : Assignment net, PlanetModels q b α ∧ soiFun net α ≤ 0 :=
  exists_congr fun α ↦ soi_satisfies_condition_one q b hb α

/-- Zero-minimum characterization of query satisfiability over the Planet relaxation. -/
theorem isSat_iff_exists_planetModels_soiFun_eq_zero [Fintype N]
    (q : VerificationQuery net) (b : NeuronBounds net) (hb : SoundBounds q b) :
    q.IsSat ↔ ∃ α : Assignment net, PlanetModels q b α ∧ soiFun net α = 0 := by
  rw [isSat_iff_exists_planetModels_soiFun_le_zero q b hb]
  refine exists_congr fun α ↦ ?_
  constructor
  · rintro ⟨hp, hle⟩
    exact ⟨hp, le_antisymm hle (soiFun_nonneg_of_planetReluHolds net hp.2.1)⟩
  · rintro ⟨hp, heq⟩
    exact ⟨hp, heq.le⟩

end ConditionOne

/-! ### 4. Linear Phase Patterns and Minimization Rearrangement -/

section PhasePatterns

variable {N : Type*} (net : ReluNetwork N)

/-- Linear error term `t_r` of ReLU `r` prescribed by activation pattern `π`: `r^a - r^b` when
`π r = .active` and `r^a` when `π r = .inactive`. -/
def phaseTerm (π : ActivationPattern net) (r : net.ReluNeuron) (α : Assignment net) : ℝ :=
  match π r with
  | .active => postVal net α r.1 - preVal net α r.1 r.2.not_isInput
  | .inactive => postVal net α r.1

@[simp, grind =]
lemma phaseTerm_active (π : ActivationPattern net) (r : net.ReluNeuron) (α : Assignment net)
    (h : π r = .active) :
    phaseTerm net π r α = postVal net α r.1 - preVal net α r.1 r.2.not_isInput := by
  simp [phaseTerm, h]

@[simp, grind =]
lemma phaseTerm_inactive (π : ActivationPattern net) (r : net.ReluNeuron) (α : Assignment net)
    (h : π r = .inactive) :
    phaseTerm net π r α = postVal net α r.1 := by
  simp [phaseTerm, h]

theorem phaseTerm_add (π : ActivationPattern net) (r : net.ReluNeuron) (α₁ α₂ : Assignment net) :
    phaseTerm net π r (α₁ + α₂) = phaseTerm net π r α₁ + phaseTerm net π r α₂ := by
  cases hp : π r <;> simp [phaseTerm, hp, postVal_add, preVal_add]; ring

theorem phaseTerm_smul (π : ActivationPattern net) (r : net.ReluNeuron) (c : ℝ)
    (α : Assignment net) :
    phaseTerm net π r (c • α) = c * phaseTerm net π r α := by
  cases hp : π r <;> simp [phaseTerm, hp, postVal_smul, preVal_smul]; ring

theorem reluError_le_phaseTerm (π : ActivationPattern net) (r : net.ReluNeuron)
    (α : Assignment net) : reluError net α r ≤ phaseTerm net π r α := by
  cases hp : π r with
  | active =>
    rw [phaseTerm_active net π r α hp, reluError_apply]
    exact min_le_left _ _
  | inactive =>
    rw [phaseTerm_inactive net π r α hp, reluError_apply]
    exact min_le_right _ _

theorem phaseTerm_nonneg_of_planetReluHolds {b : NeuronBounds net} {α : Assignment net}
    (hp : PlanetReluHolds net b α) (π : ActivationPattern net) (r : net.ReluNeuron) :
    0 ≤ phaseTerm net π r α :=
  (reluError_nonneg_of_planetReluHolds net hp r).trans (reluError_le_phaseTerm net π r α)

/-- Linear phase-pattern cost function `f_π(α) = ∑ r ∈ R(N), phaseTerm net π r α`. -/
def phaseCostFun [Fintype N] (π : ActivationPattern net) (α : Assignment net) : ℝ :=
  ∑ r : net.ReluNeuron, phaseTerm net π r α

lemma phaseCostFun_def [Fintype N] (π : ActivationPattern net) (α : Assignment net) :
    phaseCostFun net π α = ∑ r : net.ReluNeuron, phaseTerm net π r α :=
  rfl

/-- Additivity of `α ↦ phaseCostFun net π α`. -/
theorem phaseCostFun_add [Fintype N] (π : ActivationPattern net) (α₁ α₂ : Assignment net) :
    phaseCostFun net π (α₁ + α₂) = phaseCostFun net π α₁ + phaseCostFun net π α₂ := by
  simp only [phaseCostFun_def, phaseTerm_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `α ↦ phaseCostFun net π α`. -/
theorem phaseCostFun_smul [Fintype N] (π : ActivationPattern net) (c : ℝ) (α : Assignment net) :
    phaseCostFun net π (c • α) = c * phaseCostFun net π α := by
  simp only [phaseCostFun_def, phaseTerm_smul, ← Finset.mul_sum]

/-- `phaseCostFun net π` bundled as an explicit `ℝ`-linear functional `Assignment net →ₗ[ℝ] ℝ`. -/
def phaseCostLinearMap [Fintype N] (π : ActivationPattern net) : Assignment net →ₗ[ℝ] ℝ where
  toFun := phaseCostFun net π
  map_add' := phaseCostFun_add net π
  map_smul' c α := phaseCostFun_smul net π c α

@[simp, grind =]
lemma phaseCostLinearMap_apply [Fintype N] (π : ActivationPattern net) (α : Assignment net) :
    phaseCostLinearMap net π α = phaseCostFun net π α :=
  rfl

/-- The set `S_soi` of all phase-pattern linear cost functions associated with `net`. -/
def phasePatternSet [Fintype N] : Set (Assignment net → ℝ) :=
  Set.range (phaseCostFun net)

lemma mem_phasePatternSet_iff [Fintype N] (f : Assignment net → ℝ) :
    f ∈ phasePatternSet net ↔ ∃ π : ActivationPattern net, phaseCostFun net π = f :=
  Iff.rfl

/-- Distinct activation patterns induce distinct linear cost functions `phaseCostFun net π`. -/
theorem phaseCostFun_injective [Fintype N] : Function.Injective (phaseCostFun net) := by
  classical
  intro π₁ π₂ heq
  funext r₀
  let α : Assignment net := fun v ↦
    match v with
    | .post _ _ => 0
    | .pre n _ => if n = r₀.1 then 1 else 0
  have hval := congrFun heq α
  have hdiff : ∀ (π : ActivationPattern net),
      phaseCostFun net π α = if π r₀ = .active then -1 else 0 := by
    intro π
    rw [phaseCostFun_def, Finset.sum_eq_single r₀]
    · cases hp : π r₀ with
      | active =>
        rw [phaseTerm_active net π r₀ α hp, postVal_of_not_isOutput net α r₀.2.not_isOutput]
        simp [α, preVal_apply]
      | inactive =>
        rw [phaseTerm_inactive net π r₀ α hp, postVal_of_not_isOutput net α r₀.2.not_isOutput]
        change (0 : ℝ) = if ReluPhase.inactive = .active then -1 else 0
        simp
    · intro r _ hrne
      have hne : r.1 ≠ r₀.1 := fun h ↦ hrne (Subtype.ext h)
      cases hp : π r with
      | active =>
        rw [phaseTerm_active net π r α hp, postVal_of_not_isOutput net α r.2.not_isOutput]
        simp [α, preVal_apply, hne]
      | inactive =>
        rw [phaseTerm_inactive net π r α hp, postVal_of_not_isOutput net α r.2.not_isOutput]
    · exact fun hr0 ↦ absurd (Finset.mem_univ r₀) hr0
  rw [hdiff π₁, hdiff π₂] at hval
  cases hp1 : π₁ r₀ <;> cases hp2 : π₂ r₀ <;> simp_all

/-- Canonical bijection between activation patterns `ActivationPattern net` and the phase-pattern
function set `phasePatternSet net` (`S_soi`). -/
noncomputable def phasePatternEquiv [Fintype N] :
    ActivationPattern net ≃ phasePatternSet net where
  toFun π := ⟨phaseCostFun net π, π, rfl⟩
  invFun f := f.2.choose
  left_inv π :=
    phaseCostFun_injective net ((⟨phaseCostFun net π, π, rfl⟩ : phasePatternSet net).2.choose_spec)
  right_inv f := Subtype.ext f.2.choose_spec

/-- Upper bound: for every activation pattern `π`, `soiFun net α ≤ phaseCostFun net π α`. -/
theorem soiFun_le_phaseCostFun [Fintype N] (π : ActivationPattern net) (α : Assignment net) :
    soiFun net α ≤ phaseCostFun net π α :=
  Finset.sum_le_sum fun r _ ↦ reluError_le_phaseTerm net π r α

/-- On the sign region of an activation pattern `π`, `soiFun` collapses identically to the linear
function `phaseCostFun net π`. -/
theorem soiFun_eq_phaseCostFun_of_matchesPattern [Fintype N] {α : Assignment net}
    {π : ActivationPattern net} (h : MatchesPattern net α π) :
    soiFun net α = phaseCostFun net π α := by
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hr := h r
  cases hp : π r with
  | active =>
    rw [hp, ReluPhase.matches_active] at hr
    rw [phaseTerm_active net π r α hp, reluError_apply]
    exact min_eq_left (by linarith)
  | inactive =>
    rw [hp, ReluPhase.matches_inactive] at hr
    rw [phaseTerm_inactive net π r α hp, reluError_apply]
    exact min_eq_right (by linarith)

/-- Every assignment attains `soiFun` at its induced activation pattern `activationPatternOf net α`.
-/
theorem soiFun_eq_phaseCostFun_activationPatternOf [Fintype N] (α : Assignment net) :
    soiFun net α = phaseCostFun net (activationPatternOf net α) α :=
  soiFun_eq_phaseCostFun_of_matchesPattern net (matchesPattern_activationPatternOf net α)

/-- Pointwise phase-pattern decomposition: `soiFun net α` equals the infimum of
`phaseCostFun net π α` over all activation patterns `π`. -/
theorem soiFun_eq_sInf_phaseCostFun [Fintype N] (α : Assignment net) :
    soiFun net α = sInf ((fun π : ActivationPattern net ↦ phaseCostFun net π α) '' Set.univ) := by
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨phaseCostFun net (activationPatternOf net α) α,
      Set.mem_image_of_mem _ (Set.mem_univ _)⟩ ?_
    rintro _ ⟨π, -, rfl⟩
    exact soiFun_le_phaseCostFun net π α
  · refine csInf_le ⟨soiFun net α, fun y hy ↦ ?_⟩ ?_
    · rcases hy with ⟨π, -, rfl⟩
      exact soiFun_le_phaseCostFun net π α
    · exact ⟨activationPatternOf net α, Set.mem_univ _,
        (soiFun_eq_phaseCostFun_activationPatternOf net α).symm⟩

/-- Pointwise phase-pattern decomposition over `phasePatternSet net` (`S_soi`). -/
theorem soiFun_eq_sInf_phasePatternSet [Fintype N] (α : Assignment net) :
    soiFun net α = sInf ((fun f : Assignment net → ℝ ↦ f α) '' phasePatternSet net) := by
  rw [soiFun_eq_sInf_phaseCostFun net α, phasePatternSet, Set.image_univ, ← Set.range_comp]
  rfl

/-- Minimum cost `cost(f, S) = inf_{α ∈ S} f(α)` of an objective function `f` over a feasible set
`S : Set (Assignment net)`. -/
noncomputable def costOf (f : Assignment net → ℝ) (S : Set (Assignment net)) : ℝ :=
  sInf (f '' S)

lemma costOf_def (f : Assignment net → ℝ) (S : Set (Assignment net)) :
    costOf net f S = sInf (f '' S) :=
  rfl

/-- Lower boundedness of `soiFun` on the Planet feasible set `{α | PlanetModels q b α}`. -/
theorem bddBelow_soiFun_on_planetModels [Fintype N] (q : VerificationQuery net)
    (b : NeuronBounds net) :
    BddBelow (soiFun net '' {α : Assignment net | PlanetModels q b α}) :=
  ⟨0, fun _ ⟨_, hα, heq⟩ ↦ heq ▸ soiFun_nonneg_of_planetReluHolds net hα.2.1⟩

/-- Lower boundedness of every `phaseCostFun net π` on the Planet feasible set. -/
theorem bddBelow_phaseCostFun_on_planetModels [Fintype N] (q : VerificationQuery net)
    (b : NeuronBounds net) (π : ActivationPattern net) :
    BddBelow (phaseCostFun net π '' {α : Assignment net | PlanetModels q b α}) :=
  ⟨0, fun _ ⟨α, hα, heq⟩ ↦ heq ▸ (soiFun_nonneg_of_planetReluHolds net hα.2.1).trans
    (soiFun_le_phaseCostFun net π α)⟩

/-- Nonnegativity of `costOf (phaseCostFun net π)` whenever the Planet feasible set is nonempty. -/
theorem costOf_nonneg_of_planet [Fintype N] {q : VerificationQuery net} {b : NeuronBounds net}
    (hfeas : {α : Assignment net | PlanetModels q b α}.Nonempty) (π : ActivationPattern net) :
    0 ≤ costOf net (phaseCostFun net π) {α : Assignment net | PlanetModels q b α} := by
  obtain ⟨α₀, hα₀⟩ := hfeas
  refine le_csInf ⟨phaseCostFun net π α₀, Set.mem_image_of_mem _ hα₀⟩ ?_
  rintro _ ⟨α, hα, rfl⟩
  exact (soiFun_nonneg_of_planetReluHolds net hα.2.1).trans (soiFun_le_phaseCostFun net π α)

/-- Global minimization rearrangement: when the Planet feasible region `{α | PlanetModels q b α}`
is nonempty, minimizing `soiFun` over the Planet relaxation equals minimizing
`costOf (phaseCostFun net π)` over all activation patterns `π`. -/
theorem sInf_soiFun_eq_sInf_costOf [Fintype N] {q : VerificationQuery net} {b : NeuronBounds net}
    (hfeas : {α : Assignment net | PlanetModels q b α}.Nonempty) :
    sInf (soiFun net '' {α : Assignment net | PlanetModels q b α}) =
      sInf ((fun π : ActivationPattern net ↦ costOf net (phaseCostFun net π)
        {α : Assignment net | PlanetModels q b α}) '' Set.univ) := by
  obtain ⟨α₀, hα₀⟩ := hfeas
  have hfeas' : {α : Assignment net | PlanetModels q b α}.Nonempty := ⟨α₀, hα₀⟩
  have hS_soi_bdd : BddBelow (soiFun net '' {α : Assignment net | PlanetModels q b α}) :=
    bddBelow_soiFun_on_planetModels net q b
  have h_cost_ne : ((fun π : ActivationPattern net ↦
      costOf net (phaseCostFun net π) {α : Assignment net | PlanetModels q b α}) ''
        Set.univ).Nonempty :=
    ⟨_, Set.mem_image_of_mem _ (Set.mem_univ (activationPatternOf net α₀))⟩
  have h_cost_bdd : BddBelow ((fun π : ActivationPattern net ↦
      costOf net (phaseCostFun net π) {α : Assignment net | PlanetModels q b α}) '' Set.univ) :=
    ⟨0, fun _ ⟨π, _, heq⟩ ↦ heq ▸ costOf_nonneg_of_planet net hfeas' π⟩
  refine le_antisymm ?_ ?_
  · refine le_csInf h_cost_ne ?_
    rintro _ ⟨π, -, rfl⟩
    refine le_csInf ⟨phaseCostFun net π α₀, Set.mem_image_of_mem _ hα₀⟩ ?_
    rintro _ ⟨α, hα, rfl⟩
    exact (csInf_le hS_soi_bdd (Set.mem_image_of_mem _ hα)).trans (soiFun_le_phaseCostFun net π α)
  · refine le_csInf ⟨soiFun net α₀, Set.mem_image_of_mem _ hα₀⟩ ?_
    rintro _ ⟨α, hα, rfl⟩
    let π := activationPatternOf net α
    have h1 : sInf ((fun π : ActivationPattern net ↦
        costOf net (phaseCostFun net π) {α : Assignment net | PlanetModels q b α}) '' Set.univ) ≤
          costOf net (phaseCostFun net π) {α : Assignment net | PlanetModels q b α} :=
      csInf_le h_cost_bdd (Set.mem_image_of_mem _ (Set.mem_univ π))
    have h2 : costOf net (phaseCostFun net π) {α : Assignment net | PlanetModels q b α} ≤
        phaseCostFun net π α :=
      csInf_le (bddBelow_phaseCostFun_on_planetModels net q b π) (Set.mem_image_of_mem _ hα)
    exact (h1.trans h2).trans_eq (soiFun_eq_phaseCostFun_activationPatternOf net α).symm

/-- Global minimization rearrangement expressed directly over `phasePatternSet net` (`S_soi`). -/
theorem sInf_soiFun_eq_sInf_costOf_phasePatternSet [Fintype N] {q : VerificationQuery net}
    {b : NeuronBounds net} (hfeas : {α : Assignment net | PlanetModels q b α}.Nonempty) :
    sInf (soiFun net '' {α : Assignment net | PlanetModels q b α}) =
      sInf ((fun f : Assignment net → ℝ ↦
        costOf net f {α : Assignment net | PlanetModels q b α}) '' phasePatternSet net) := by
  rw [sInf_soiFun_eq_sInf_costOf net hfeas, phasePatternSet, Set.image_univ, ← Set.range_comp]
  rfl

/-- A verification query `q` is satisfiable under sound bounds `b` if and only if some
Planet-feasible assignment has zero cost for some activation pattern `π`. -/
theorem isSat_iff_exists_phaseCostFun_eq_zero [Fintype N] {q : VerificationQuery net}
    {b : NeuronBounds net} (hb : SoundBounds q b) :
    q.IsSat ↔ ∃ α : Assignment net, PlanetModels q b α ∧
      ∃ π : ActivationPattern net, phaseCostFun net π α = 0 := by
  rw [isSat_iff_exists_planetModels_soiFun_eq_zero q b hb]
  constructor
  · rintro ⟨α, hp, hsoi⟩
    refine ⟨α, hp, activationPatternOf net α, ?_⟩
    rw [← soiFun_eq_phaseCostFun_activationPatternOf net α, hsoi]
  · rintro ⟨α, hp, π, hcost⟩
    refine ⟨α, hp, le_antisymm ?_ (soiFun_nonneg_of_planetReluHolds net hp.2.1)⟩
    exact (soiFun_le_phaseCostFun net π α).trans_eq hcost

/-- If `q` is satisfiable under sound bounds `b`, then at least one activation pattern has zero
minimum cost `costOf net (phaseCostFun net π) {α | PlanetModels q b α} = 0`. -/
theorem exists_costOf_eq_zero_of_isSat [Fintype N] {q : VerificationQuery net}
    {b : NeuronBounds net} (hb : SoundBounds q b) (hsat : q.IsSat) :
    ∃ π : ActivationPattern net,
      costOf net (phaseCostFun net π) {α : Assignment net | PlanetModels q b α} = 0 := by
  obtain ⟨α, hp, π, hcost⟩ := (isSat_iff_exists_phaseCostFun_eq_zero net hb).mp hsat
  refine ⟨π, le_antisymm ?_ (costOf_nonneg_of_planet net ⟨α, hp⟩ π)⟩
  calc costOf net (phaseCostFun net π) {α | PlanetModels q b α}
      ≤ phaseCostFun net π α :=
        csInf_le (bddBelow_phaseCostFun_on_planetModels net q b π) (Set.mem_image_of_mem _ hp)
    _ = 0 := hcost

/-- Conversely, any Planet-feasible assignment attaining zero phase-pattern cost witnesses exact
satisfiability of `q` (and falsifies `q.prop`). -/
theorem isSat_of_attained_costOf_eq_zero [Fintype N] {q : VerificationQuery net}
    {b : NeuronBounds net} {π : ActivationPattern net} {α : Assignment net}
    (hp : PlanetModels q b α)
    (hatt : phaseCostFun net π α =
      costOf net (phaseCostFun net π) {α' : Assignment net | PlanetModels q b α'})
    (hzero : costOf net (phaseCostFun net π) {α' : Assignment net | PlanetModels q b α'} = 0) :
    q.Models α ∧ q.IsSat ∧ ¬ q.prop.Holds := by
  have hsoi_le : soiFun net α ≤ 0 :=
    (soiFun_le_phaseCostFun net π α).trans_eq (hatt.trans hzero)
  have hm : q.Models α := ⟨hp.1, reluHolds_of_planetReluHolds_of_soiFun_le_zero net hp.2.1 hsoi_le,
    hp.2.2⟩
  exact ⟨hm, ⟨α, hm⟩, (isSat_iff_not_holds q).mp ⟨α, hm⟩⟩

end PhasePatterns

end Papers.arxiv_2203_11201
