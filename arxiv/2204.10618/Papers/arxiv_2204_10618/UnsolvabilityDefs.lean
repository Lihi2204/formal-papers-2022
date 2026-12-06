module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cassius Manuel, "An Upper Bound of the
   Information Flow From Children to Parent Node on Trees", arXiv:2204.10618 (v1),
   https://arxiv.org/abs/2204.10618. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_10618.Defs
public import PaperLib.Probability.MarkovChain.ReversibleBernstein
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic

import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Definitions of Unsolvability and Norm/TV Equivalence

Formalizes Section 7 of Cassius Manuel's *"An Upper Bound of the Information Flow From Children to
Parent Node on Trees"* (`arXiv:2204.10618v1`): patternwise uninformative/informative patterns,
patternwise unsolvability, expected-norm unsolvability, total-variation (TV) unsolvability,
finite-dimensional equivalence of positive-definite seminorms, and the three-way equivalence
between unsolvability in expectation (for arbitrary positive priors), unsolvability in expectation
under the stationary prior, and TV-unsolvability.

## Main declarations

* `IsUninformative`, `IsInformative`, `isUninformative_iff_normLikelihood_eq_one`,
  `tendsto_posteriorDist_and_sup_of_isUnsolvableSeq`: uninformative and informative patterns,
  characterization via `normLikelihood π ρ = 1`, and asymptotic posterior/MAP convergence under
  patternwise unsolvability.
* `IsUnsolvableSeq`, `IsUnsolvable`, `isUnsolvableSeq_iff_seminorm`: patternwise unsolvability
  (sequence and homogeneous-channel forms) and equivalence across arbitrary positive-definite
  seminorms on `S → ℝ`.
* `expectedMemDist`, `IsUnsolvableInExpectationSeq`, `IsUnsolvableInExpectation`,
  `IsTVUnsolvableSeq`, `IsTVUnsolvable`: expected-norm and total-variation unsolvability notions.
* `exists_pos_mul_le_of_posDef_seminorms`, `expectedMemDist_seminorm_equiv`,
  `isUnsolvableInExpectationSeq_iff_seminorm`, `isUnsolvableInExpectationSeq_iff_forall_seminorm`,
  `tfae_isUnsolvableInExpectationSeq`, `tfae_isUnsolvableInExpectation`,
  `isUnsolvableInExpectation_iff_stationary`, `isUnsolvableInExpectation_iff_isTVUnsolvable`:
  finite-dimensional seminorm equivalence, invariance of expected-norm unsolvability across
  positive-definite seminorms, and three-way equivalence of expected and TV unsolvability.

## Source correspondence

* `aap-template.tex` (`arXiv:2204.10618v1`), Section 7:
  * Subsection 7.1:
    * Definition 7.1 (`aap-template.tex:603-605`): `IsUninformative`, `IsInformative`,
      `isUninformative_iff_normLikelihood_eq_one`.
    * Definition 7.2 (`aap-template.tex:608-617`): `IsUnsolvableSeq`,
      `IsUnsolvable`, `isUnsolvableSeq_iff_seminorm`,
      `tendsto_posteriorDist_and_sup_of_isUnsolvableSeq`.
  * Subsection 7.2:
    * Definition 7.3 (`aap-template.tex:626-632`):
      `expectedMemDist`, `IsUnsolvableInExpectationSeq`, `IsUnsolvableInExpectation`,
      `expectedMemDist_seminorm_equiv`, `isUnsolvableInExpectationSeq_iff_seminorm`,
      `isUnsolvableInExpectationSeq_iff_forall_seminorm`.
    * Definition 7.4 (`aap-template.tex:636-638`): `IsTVUnsolvableSeq`,
      `IsTVUnsolvable`.
    * Proposition 7.5 (`aap-template.tex:643-687`):
      `exists_pos_mul_le_of_posDef_seminorms`, `tfae_isUnsolvableInExpectationSeq`,
      `tfae_isUnsolvableInExpectation`, `isUnsolvableInExpectation_iff_stationary`,
      `isUnsolvableInExpectation_iff_isTVUnsolvable`.

## Formalization notes

None in this section; `0 < likelihood T pat ⬝ᵥ π` guards observable leaf patterns in
`IsUnsolvableSeq` and `expectedMemDist` so `normLikelihood` is never evaluated on zero-probability
patterns.
-/

public section

namespace Papers.arxiv_2204_10618

open scoped BigOperators Matrix Topology
open Filter Finset ProbabilityTheory

/-! ### 1. Positive-Definite Seminorms on Finite State Spaces -/

section SeminormHelpers

variable {S : Type*} [Fintype S]

private noncomputable def l1Seminorm : Seminorm ℝ (S → ℝ) where
  toFun x := ∑ i : S, |x i|
  map_zero' := by simp
  add_le' x y := by rw [← sum_add_distrib]; exact sum_le_sum fun i _ ↦ abs_add_le (x i) (y i)
  neg' x := sum_congr rfl fun i _ ↦ abs_neg (x i)
  smul' r x := by simp only [Pi.smul_apply, smul_eq_mul, abs_mul, ← mul_sum, Real.norm_eq_abs]

private lemma l1Seminorm_posDef : ∀ x : S → ℝ, l1Seminorm x = 0 → x = 0 := fun x hx ↦ by
  have h0 := (sum_eq_zero_iff_of_nonneg fun i _ ↦ abs_nonneg (x i)).mp hx
  ext i; exact abs_eq_zero.mp (h0 i (mem_univ i))

/-- The `L²(π)` norm packaged as an `ℝ`-seminorm on `S → ℝ`. -/
@[expose] noncomputable def weightedL2Seminorm {π : S → ℝ} (hπ : ∀ i, 0 ≤ π i) :
    Seminorm ℝ (S → ℝ) where
  toFun x := weightedL2Norm π x
  map_zero' := weightedL2Norm_zero π
  add_le' x y := by
    refine le_of_sq_le_sq ?_ (add_nonneg (weightedL2Norm_nonneg π x) (weightedL2Norm_nonneg π y))
    rw [weightedL2Norm_sq hπ, add_sq, weightedL2Norm_sq hπ, weightedL2Norm_sq hπ]
    have hexp : ∑ i : S, π i * (x i + y i) ^ 2 =
        (∑ i : S, π i * (x i) ^ 2) + 2 * weightedL2Inner π x y + ∑ i : S, π i * (y i) ^ 2 := by
      rw [weightedL2Inner_def, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun _ _ ↦ by ring
    have hcs := (le_abs_self _).trans (abs_weightedL2Inner_le hπ x y)
    simp only [Pi.add_apply]; linarith
  neg' x := weightedL2Norm_neg π x
  smul' r x := by rw [weightedL2Norm_smul, Real.norm_eq_abs]

/-- Definitional evaluation of `weightedL2Seminorm`. -/
@[simp, grind =]
lemma weightedL2Seminorm_apply {π : S → ℝ} (hπ : ∀ i, 0 ≤ π i) (x : S → ℝ) :
    weightedL2Seminorm hπ x = weightedL2Norm π x := by rfl

/-- When `π` is strictly positive, `weightedL2Seminorm` is positive definite. -/
theorem weightedL2Seminorm_posDef {π : S → ℝ} (hπ : ∀ i, 0 < π i) :
    ∀ x : S → ℝ, weightedL2Seminorm (fun i ↦ (hπ i).le) x = 0 → x = 0 := fun x hx ↦ by
  have hsq : ∑ i : S, π i * (x i) ^ 2 = 0 := by
    rw [← weightedL2Norm_sq (fun i ↦ (hπ i).le)]
    change (weightedL2Seminorm (fun i ↦ (hπ i).le) x) ^ 2 = 0; rw [hx, zero_pow two_ne_zero]
  have hterm := (sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_nonneg (hπ i).le (sq_nonneg (x i))).mp hsq
  ext i; exact sq_eq_zero_iff.mp ((mul_eq_zero.mp (hterm i (mem_univ i))).resolve_left (hπ i).ne')

private lemma isPosDef_seminorm_bounds_l1 {N : Seminorm ℝ (S → ℝ)}
    (hN : ∀ x, N x = 0 → x = 0) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ x : S → ℝ, c₁ * l1Seminorm x ≤ N x ∧ N x ≤ c₂ * l1Seminorm x := by
  classical
  have hN_sum : ∀ (s : Finset S) (f : S → S → ℝ),
      N (∑ i ∈ s, f i) ≤ ∑ i ∈ s, N (f i) := fun s f ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [sum_insert ha, sum_insert ha]; exact (map_add_le_add N _ _).trans (by linarith)
  let M : ℝ := 1 + ∑ i : S, N (Pi.single i (1 : ℝ))
  have hM_pos : 0 < M := by
    linarith [sum_nonneg (s := (univ : Finset S)) fun i _ ↦ apply_nonneg N (Pi.single i (1 : ℝ))]
  have hC : ∀ x : S → ℝ, N x ≤ M * l1Seminorm x := fun x ↦ by
    have hx_eq : x = ∑ i : S, x i • Pi.single i (1 : ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    have hle1 : N x ≤ ∑ i : S, |x i| * N (Pi.single i (1 : ℝ)) := by
      conv_lhs => rw [hx_eq]
      exact (hN_sum univ _).trans_eq
        (sum_congr rfl fun i _ ↦ by rw [map_smul_eq_mul, Real.norm_eq_abs])
    refine hle1.trans ?_
    change ∑ i : S, |x i| * N (Pi.single i (1 : ℝ)) ≤ M * ∑ i : S, |x i|
    rw [mul_sum]
    refine sum_le_sum fun i _ ↦ ?_
    have hsingle := single_le_sum (f := fun j : S ↦ N (Pi.single j (1 : ℝ)))
      (fun j _ ↦ apply_nonneg N _) (mem_univ i)
    rw [mul_comm M |x i|]
    exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  by_cases hE : IsEmpty S
  · refine ⟨1, zero_lt_one, M, hM_pos, fun x ↦ ?_⟩
    have hx0 : x = 0 := funext fun i ↦ (hE.false i).elim
    subst hx0; simp [l1Seminorm]
  · rw [not_isEmpty_iff] at hE
    have hcard_pos : (0 : ℝ) < Fintype.card S := by exact_mod_cast Fintype.card_pos_iff.mpr hE
    have hcont : Continuous N := Metric.continuous_iff.mpr fun x ε hε ↦ by
      refine ⟨ε / (M * Fintype.card S), by positivity, fun y hy ↦ ?_⟩; rw [Real.dist_eq]
      have h1 : N y - N x ≤ N (y - x) := by
        have := map_add_le_add N (y - x) x; rw [sub_add_cancel] at this; linarith
      have h2 : N x - N y ≤ N (y - x) := by
        have := map_add_le_add N (x - y) y
        rw [sub_add_cancel, ← neg_sub y x, map_neg_eq_map] at this; linarith
      have hl1 : l1Seminorm (y - x) ≤ (Fintype.card S : ℝ) * dist y x :=
        (sum_le_sum fun i _ ↦ by
          simpa [Real.dist_eq] using dist_le_pi_dist y x i).trans_eq (by simp)
      have hNle := (hC (y - x)).trans (mul_le_mul_of_nonneg_left hl1 hM_pos.le)
      have hlt := mul_lt_mul_of_pos_left hy (mul_pos hM_pos hcard_pos)
      rw [mul_div_cancel₀ _ (mul_pos hM_pos hcard_pos).ne', mul_assoc] at hlt
      exact (abs_le.mpr ⟨by linarith, h1⟩).trans_lt (hNle.trans_lt hlt)
    have hsphere_ne : (Metric.sphere (0 : S → ℝ) 1).Nonempty := by
      obtain ⟨i₀⟩ := hE; refine ⟨Pi.single i₀ (1 : ℝ), ?_⟩
      rw [Metric.mem_sphere, dist_zero_right, Pi.norm_def]
      have hsup : univ.sup (fun j : S ↦ ‖(Pi.single i₀ (1 : ℝ) : S → ℝ) j‖₊) = 1 :=
        le_antisymm (Finset.sup_le fun j _ ↦ by
            by_cases hj : j = i₀ <;> [subst hj; skip] <;> simp [Pi.single_eq_of_ne, *])
          (le_trans (by simp : (1 : NNReal) ≤ ‖(Pi.single i₀ (1 : ℝ) : S → ℝ) i₀‖₊)
            (Finset.le_sup (f := fun j : S ↦ ‖(Pi.single i₀ (1 : ℝ) : S → ℝ) j‖₊) (mem_univ i₀)))
      simp [hsup]
    obtain ⟨x₀, hx₀_mem, hx₀_min⟩ :=
      (isCompact_sphere (0 : S → ℝ) 1).exists_isMinOn hsphere_ne hcont.continuousOn
    have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ by
      rw [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at hx₀_mem; norm_num at hx₀_mem
    have hm_pos : 0 < N x₀ := lt_of_le_of_ne (apply_nonneg N x₀) (fun h ↦ hx₀_ne (hN x₀ h.symm))
    refine ⟨N x₀ / Fintype.card S, div_pos hm_pos hcard_pos, M, hM_pos, fun x ↦ ⟨?_, hC x⟩⟩
    by_cases hx0 : x = 0
    · subst hx0; simp [l1Seminorm]
    · have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hmin : N x₀ ≤ ‖x‖⁻¹ * N x := by
        have hmem : (‖x‖⁻¹ • x) ∈ Metric.sphere (0 : S → ℝ) 1 := by
          rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
            inv_mul_cancel₀ hnorm_pos.ne']
        simpa [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm_pos)] using
          hx₀_min hmem
      have hN_ge : N x₀ * ‖x‖ ≤ N x := by
        have := mul_le_mul_of_nonneg_right hmin hnorm_pos.le
        rwa [mul_right_comm, inv_mul_cancel₀ hnorm_pos.ne', one_mul] at this
      have hl1_le : l1Seminorm x ≤ (Fintype.card S : ℝ) * ‖x‖ :=
        (sum_le_sum fun i _ ↦ norm_le_pi_norm x i).trans_eq (by simp)
      calc (N x₀ / Fintype.card S) * l1Seminorm x
          ≤ (N x₀ / Fintype.card S) * ((Fintype.card S : ℝ) * ‖x‖) :=
            mul_le_mul_of_nonneg_left hl1_le (div_nonneg hm_pos.le hcard_pos.le)
        _ = N x₀ * ‖x‖ := by field_simp [hcard_pos.ne']
        _ ≤ N x := hN_ge

end SeminormHelpers

/-! ### 2. Definitions of Unsolvability -/

section UnsolvabilityDefs

variable {S : Type*} [Fintype S]

/-- Uninformative pattern: observing likelihood vector `ρ` leaves the posterior equal to the prior
(`posteriorDist μ ρ = μ`). -/
def IsUninformative (μ ρ : S → ℝ) : Prop := posteriorDist μ ρ = μ

lemma isUninformative_def (μ ρ : S → ℝ) : IsUninformative μ ρ = (posteriorDist μ ρ = μ) := by rfl

@[simp, grind =] lemma isUninformative_iff (μ ρ : S → ℝ) :
    IsUninformative μ ρ ↔ posteriorDist μ ρ = μ := by exact Iff.rfl

/-- Informative pattern: observing likelihood vector `ρ` changes the posterior distribution
(`posteriorDist μ ρ ≠ μ`). -/
def IsInformative (μ ρ : S → ℝ) : Prop := posteriorDist μ ρ ≠ μ

lemma isInformative_def (μ ρ : S → ℝ) : IsInformative μ ρ = (posteriorDist μ ρ ≠ μ) := by rfl

@[simp, grind =] lemma isInformative_iff (μ ρ : S → ℝ) :
    IsInformative μ ρ ↔ posteriorDist μ ρ ≠ μ := by exact Iff.rfl

/-- Under a strictly positive prior distribution `μ` and strictly positive equilibrium distribution
`π`, a nonnegative observable likelihood vector `ρ` (`0 < ρ ⬝ᵥ μ`) is uninformative if and only if
`normLikelihood π ρ = 1`. -/
theorem isUninformative_iff_normLikelihood_eq_one {μ π ρ : S → ℝ}
    (hμ_prob : IsProbDist μ) (hμ_pos : ∀ i, 0 < μ i) (hρ_nonneg : ∀ i, 0 ≤ ρ i)
    (hρ_pos : 0 < ρ ⬝ᵥ μ) (hπ_prob : IsProbDist π) (hπ_pos : ∀ i, 0 < π i) :
    IsUninformative μ ρ ↔ normLikelihood π ρ = 1 := by
  have hρ_pi_pos : 0 < ρ ⬝ᵥ π := by
    have hex : ∃ i : S, 0 < ρ i := by
      by_contra hall; push Not at hall
      exact hρ_pos.ne' (sum_eq_zero fun i _ ↦ by simp [le_antisymm (hall i) (hρ_nonneg i)])
    obtain ⟨i₀, hi₀⟩ := hex
    exact lt_of_lt_of_le (mul_pos hi₀ (hπ_pos i₀))
      (single_le_sum (fun j _ ↦ mul_nonneg (hρ_nonneg j) (hπ_pos j).le) (mem_univ i₀))
  rw [isUninformative_iff]; constructor
  · intro hpost
    have hconst : ∀ i : S, ρ i = ρ ⬝ᵥ μ := fun i ↦ by
      have hi := congrFun hpost i; rw [posteriorDist_apply] at hi
      have h := congrArg ((ρ ⬝ᵥ μ) * ·) hi; rw [mul_inv_cancel_left₀ hρ_pos.ne'] at h
      exact mul_right_cancel₀ (hμ_pos i).ne' h
    have hdot_pi : ρ ⬝ᵥ π = ρ ⬝ᵥ μ := by
      simp only [dotProduct]
      calc ∑ i : S, ρ i * π i = ∑ i : S, (ρ ⬝ᵥ μ) * π i := sum_congr rfl fun i _ ↦ by rw [hconst i]
        _ = (ρ ⬝ᵥ μ) * ∑ i : S, π i := (mul_sum ..).symm
        _ = ρ ⬝ᵥ μ := by rw [hπ_prob.sum_eq_one, mul_one]
    ext i; rw [normLikelihood_apply, Pi.one_apply, hdot_pi, hconst i, inv_mul_cancel₀ hρ_pos.ne']
  · intro hnorm
    have hconst : ∀ i : S, ρ i = ρ ⬝ᵥ π := fun i ↦ by
      have hi := congrFun hnorm i; rw [normLikelihood_apply, Pi.one_apply] at hi
      have h := congrArg ((ρ ⬝ᵥ π) * ·) hi; rwa [mul_inv_cancel_left₀ hρ_pi_pos.ne', mul_one] at h
    have hdot_mu : ρ ⬝ᵥ μ = ρ ⬝ᵥ π := by
      simp only [dotProduct]
      calc ∑ i : S, ρ i * μ i = ∑ i : S, (ρ ⬝ᵥ π) * μ i := sum_congr rfl fun i _ ↦ by rw [hconst i]
        _ = (ρ ⬝ᵥ π) * ∑ i : S, μ i := (mul_sum ..).symm
        _ = ρ ⬝ᵥ π := by rw [hμ_prob.sum_eq_one, mul_one]
    ext i; rw [posteriorDist_apply, hdot_mu, hconst i, ← mul_assoc,
      inv_mul_cancel₀ hρ_pi_pos.ne', one_mul]

variable [DecidableEq S]

/-- Patternwise unsolvability on a sequence of `d`-ary trees `T g` of depth `g`: the worst-case
`L²(π)` norm of the memory vector over all observable patterns converges to `0` as `g → ∞`. -/
@[expose] def IsUnsolvableSeq (d : ℕ) (π : S → ℝ)
    (T : (g : ℕ) → {t : ChannelTree S // t.IsDaryDepth d g ∧ t.AllStochastic ∧ t.AllStationary π}) :
    Prop :=
  ∀ ε > 0, ∃ G : ℕ, ∀ g ≥ G, ∀ pat : Pattern S (T g).1,
    0 < likelihood (T g).1 pat ⬝ᵥ π →
      weightedL2Norm π (normLikelihood π (likelihood (T g).1 pat) - 1) < ε

lemma isUnsolvableSeq_def (d : ℕ) (π : S → ℝ)
    (T : (g : ℕ) → {t : ChannelTree S // t.IsDaryDepth d g ∧ t.AllStochastic ∧ t.AllStationary π}) :
    IsUnsolvableSeq d π T =
      (∀ ε > 0, ∃ G : ℕ, ∀ g ≥ G, ∀ pat : Pattern S (T g).1,
        0 < likelihood (T g).1 pat ⬝ᵥ π →
          weightedL2Norm π (normLikelihood π (likelihood (T g).1 pat) - 1) < ε) := by rfl

/-- Patternwise unsolvability for a homogeneous Markov channel `P`: `IsUnsolvableSeq d π T` holds
for every uniform-depth `d`-ary tree sequence `T` whose edge channels all equal `P`. -/
@[expose] def IsUnsolvable (d : ℕ) (P : Matrix S S ℝ) (π : S → ℝ) : Prop :=
  ∀ T : (g : ℕ) → {t : ChannelTree S // t.IsDaryDepth d g ∧ t.AllStochastic ∧ t.AllStationary π},
    (∀ g, (T g).1.AllEqual P) → IsUnsolvableSeq d π T

lemma isUnsolvable_def (d : ℕ) (P : Matrix S S ℝ) (π : S → ℝ) :
    IsUnsolvable d P π =
      (∀ T : (g : ℕ) → {t : ChannelTree S // t.IsDaryDepth d g ∧ t.AllStochastic ∧
        t.AllStationary π}, (∀ g, (T g).1.AllEqual P) → IsUnsolvableSeq d π T) := by rfl

/-- Expected memory-vector distance `𝔼_∂[N(\tilde{ρ}_∂ - 1)]` under root prior `μ`, equilibrium
normalization `π`, and functional `N`. -/
@[expose] noncomputable def expectedMemDist (μ π : S → ℝ) (N : (S → ℝ) → ℝ) (T : ChannelTree S) :
    ℝ :=
  ∑ pat : Pattern S T,
    if 0 < likelihood T pat ⬝ᵥ π then
      patternProb μ T pat * N (normLikelihood π (likelihood T pat) - 1)
    else 0

lemma expectedMemDist_def (μ π : S → ℝ) (N : (S → ℝ) → ℝ) (T : ChannelTree S) :
    expectedMemDist μ π N T =
      ∑ pat : Pattern S T,
        if 0 < likelihood T pat ⬝ᵥ π then
          patternProb μ T pat * N (normLikelihood π (likelihood T pat) - 1)
        else 0 := by rfl

lemma expectedMemDist_nonneg {μ π : S → ℝ} (hμ : ∀ i, 0 ≤ μ i)
    {N : Seminorm ℝ (S → ℝ)} {T : ChannelTree S} (hT : T.AllStochastic) :
    0 ≤ expectedMemDist μ π N T :=
  sum_nonneg fun pat _ ↦ by
    split_ifs
    · exact mul_nonneg (patternProb_nonneg hμ hT pat) (apply_nonneg N _)
    · exact le_rfl

/-- Unsolvability in expectation on a sequence of `d`-ary trees `T g`: existence of a
positive-definite seminorm `N` on `S → ℝ` such that `𝔼_∂[N(\tilde{ρ}_∂ - 1)] → 0` as `g → ∞`. -/
@[expose] def IsUnsolvableInExpectationSeq (d : ℕ) (μ π : S → ℝ)
    (T : (g : ℕ) → {t : ChannelTree S // t.IsDaryDepth d g ∧ t.AllStochastic ∧ t.AllStationary π}) :
    Prop :=
  ∃ N : Seminorm ℝ (S → ℝ), (∀ x, N x = 0 → x = 0) ∧
    Tendsto (fun g ↦ expectedMemDist μ π N (T g).1) atTop (𝓝 0)

lemma isUnsolvableInExpectationSeq_def (d : ℕ) (μ π : S → ℝ)
    (T : (g : ℕ) → {t : ChannelTree S // t.IsDaryDepth d g ∧ t.AllStochastic ∧ t.AllStationary π}) :
    IsUnsolvableInExpectationSeq d μ π T =
      (∃ N : Seminorm ℝ (S → ℝ), (∀ x, N x = 0 → x = 0) ∧
        Tendsto (fun g ↦ expectedMemDist μ π N (T g).1) atTop (𝓝 0)) := by rfl

/-- Unsolvability in expectation for a homogeneous Markov channel `P`: holds on every uniform-depth
`d`-ary tree sequence `T` whose edge channels all equal `P`. -/
@[expose] def IsUnsolvableInExpectation (d : ℕ) (P : Matrix S S ℝ) (μ π : S → ℝ) : Prop :=
  ∀ T : (g : ℕ) → {t : ChannelTree S // t.IsDaryDepth d g ∧ t.AllStochastic ∧ t.AllStationary π},
    (∀ g, (T g).1.AllEqual P) → IsUnsolvableInExpectationSeq d μ π T

lemma isUnsolvableInExpectation_def (d : ℕ) (P : Matrix S S ℝ) (μ π : S → ℝ) :
    IsUnsolvableInExpectation d P μ π =
      (∀ T : (g : ℕ) → {t : ChannelTree S // t.IsDaryDepth d g ∧ t.AllStochastic ∧
        t.AllStationary π}, (∀ g, (T g).1.AllEqual P) →
        IsUnsolvableInExpectationSeq d μ π T) := by
  rfl

/-- Total-variation (TV) unsolvability on a sequence of `d`-ary trees `T g`: for all distinct states
`i ≠ j`, `∑_∂ |ρ_∂(i) - ρ_∂(j)| → 0` as `g → ∞`. -/
@[expose] def IsTVUnsolvableSeq (d : ℕ) (π : S → ℝ)
    (T : (g : ℕ) → {t : ChannelTree S // t.IsDaryDepth d g ∧ t.AllStochastic ∧ t.AllStationary π}) :
    Prop :=
  ∀ i j : S, i ≠ j →
    Tendsto (fun g ↦
      ∑ pat : Pattern S (T g).1, |likelihood (T g).1 pat i - likelihood (T g).1 pat j|)
      atTop (𝓝 0)

lemma isTVUnsolvableSeq_def (d : ℕ) (π : S → ℝ)
    (T : (g : ℕ) → {t : ChannelTree S // t.IsDaryDepth d g ∧ t.AllStochastic ∧ t.AllStationary π}) :
    IsTVUnsolvableSeq d π T =
      (∀ i j : S, i ≠ j →
        Tendsto (fun g ↦ ∑ pat : Pattern S (T g).1,
          |likelihood (T g).1 pat i - likelihood (T g).1 pat j|) atTop (𝓝 0)) := by rfl

/-- Total-variation unsolvability for a homogeneous Markov channel `P`: holds on every uniform-depth
`d`-ary tree sequence `T` whose edge channels all equal `P`. -/
@[expose] def IsTVUnsolvable (d : ℕ) (P : Matrix S S ℝ) (π : S → ℝ) : Prop :=
  ∀ T : (g : ℕ) → {t : ChannelTree S // t.IsDaryDepth d g ∧ t.AllStochastic ∧ t.AllStationary π},
    (∀ g, (T g).1.AllEqual P) → IsTVUnsolvableSeq d π T

lemma isTVUnsolvable_def (d : ℕ) (P : Matrix S S ℝ) (π : S → ℝ) :
    IsTVUnsolvable d P π =
      (∀ T : (g : ℕ) → {t : ChannelTree S // t.IsDaryDepth d g ∧ t.AllStochastic ∧
        t.AllStationary π}, (∀ g, (T g).1.AllEqual P) → IsTVUnsolvableSeq d π T) := by rfl

end UnsolvabilityDefs

/-! ### 3. Norm Equivalence and Equivalence of Unsolvability Definitions -/

section EquivalenceOfDefs

variable {S : Type*}

/-- Finite-dimensional equivalence of positive-definite seminorms on `S → ℝ`: any two
positive-definite seminorms `N₁`, `N₂` bound each other up to positive constants. -/
theorem exists_pos_mul_le_of_posDef_seminorms [Finite S] (N₁ N₂ : Seminorm ℝ (S → ℝ))
    (hN₁ : ∀ x, N₁ x = 0 → x = 0) (hN₂ : ∀ x, N₂ x = 0 → x = 0) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ x : S → ℝ, c₁ * N₁ x ≤ N₂ x ∧ N₂ x ≤ c₂ * N₁ x := by
  have := Fintype.ofFinite S
  obtain ⟨a₁, ha₁, b₁, hb₁, h1⟩ := isPosDef_seminorm_bounds_l1 hN₁
  obtain ⟨a₂, ha₂, b₂, hb₂, h2⟩ := isPosDef_seminorm_bounds_l1 hN₂
  refine ⟨a₂ / b₁, div_pos ha₂ hb₁, b₂ / a₁, div_pos hb₂ ha₁, fun x ↦ ⟨?_, ?_⟩⟩
  · calc (a₂ / b₁) * N₁ x ≤ (a₂ / b₁) * (b₁ * l1Seminorm x) :=
          mul_le_mul_of_nonneg_left (h1 x).2 (div_nonneg ha₂.le hb₁.le)
      _ = a₂ * l1Seminorm x := by field_simp [hb₁.ne']
      _ ≤ N₂ x := (h2 x).1
  · calc N₂ x ≤ b₂ * l1Seminorm x := (h2 x).2
      _ = (b₂ / a₁) * (a₁ * l1Seminorm x) := by field_simp [ha₁.ne']
      _ ≤ (b₂ / a₁) * N₁ x := mul_le_mul_of_nonneg_left (h1 x).1 (div_nonneg hb₂.le ha₁.le)

variable [Fintype S] [DecidableEq S]

/-- Patternwise unsolvability (`IsUnsolvableSeq`) is independent of the choice of positive-definite
seminorm `N` on `S → ℝ` when `π` is strictly positive. -/
theorem isUnsolvableSeq_iff_seminorm {d : ℕ} {π : S → ℝ} (hπ_pos : ∀ i, 0 < π i)
    {N : Seminorm ℝ (S → ℝ)} (hN : ∀ x, N x = 0 → x = 0)
    (T : (g : ℕ) → {t : ChannelTree S // t.IsDaryDepth d g ∧ t.AllStochastic ∧ t.AllStationary π}) :
    IsUnsolvableSeq d π T ↔
      ∀ ε > 0, ∃ G : ℕ, ∀ g ≥ G, ∀ pat : Pattern S (T g).1,
        0 < likelihood (T g).1 pat ⬝ᵥ π →
          N (normLikelihood π (likelihood (T g).1 pat) - 1) < ε := by
  obtain ⟨c₁, hc₁, c₂, hc₂, heq⟩ := exists_pos_mul_le_of_posDef_seminorms
    (weightedL2Seminorm fun i ↦ (hπ_pos i).le) N (weightedL2Seminorm_posDef hπ_pos) hN
  constructor
  · intro h ε hε
    obtain ⟨G, hG⟩ := h (ε / c₂) (div_pos hε hc₂)
    refine ⟨G, fun g hg pat hpos ↦ ?_⟩
    have hlt := mul_lt_mul_of_pos_left (hG g hg pat hpos) hc₂
    rw [mul_div_cancel₀ _ hc₂.ne'] at hlt
    exact ((heq _).2).trans_lt hlt
  · intro h ε hε
    obtain ⟨G, hG⟩ := h (c₁ * ε) (mul_pos hc₁ hε)
    refine ⟨G, fun g hg pat hpos ↦ ?_⟩
    have hlt := ((heq _).1).trans_lt (hG g hg pat hpos)
    exact lt_of_mul_lt_mul_left hlt hc₁.le

/-- When a tree sequence is patternwise unsolvable (`IsUnsolvableSeq`), the posterior distribution
`posteriorDist μ (likelihood (T g).1 pat)` converges uniformly across all observable patterns to the
prior `μ`, and the MAP reconstruction probability `max_i r_i` converges to `max_i μ_i`. -/
theorem tendsto_posteriorDist_and_sup_of_isUnsolvableSeq [Nonempty S] {d : ℕ} {μ π : S → ℝ}
    (hμ_prob : IsProbDist μ) (hμ_pos : ∀ i, 0 < μ i) (hπ_pos : ∀ i, 0 < π i)
    {T : (g : ℕ) → {t : ChannelTree S // t.IsDaryDepth d g ∧ t.AllStochastic ∧ t.AllStationary π}}
    (hUnsol : IsUnsolvableSeq d π T) :
    ∀ ε > 0, ∃ G : ℕ, ∀ g ≥ G, ∀ pat : Pattern S (T g).1,
      0 < likelihood (T g).1 pat ⬝ᵥ π →
        (∀ i : S, |posteriorDist μ (likelihood (T g).1 pat) i - μ i| < ε) ∧
          |univ.sup' univ_nonempty (posteriorDist μ (likelihood (T g).1 pat)) -
            univ.sup' univ_nonempty μ| < ε := by
  let infSeminorm : Seminorm ℝ (S → ℝ) :=
    { toFun := fun x ↦ ‖x‖
      map_zero' := norm_zero
      add_le' := norm_add_le
      neg' := norm_neg
      smul' := fun r x ↦ by rw [norm_smul, Real.norm_eq_abs] }
  have hinf_posDef : ∀ x : S → ℝ, infSeminorm x = 0 → x = 0 := fun x hx ↦ norm_eq_zero.mp hx
  have hnorm_lim := (isUnsolvableSeq_iff_seminorm hπ_pos hinf_posDef T).mp hUnsol
  intro ε hε
  set δ : ℝ := min (1 / 2 : ℝ) (ε / 4)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  obtain ⟨G, hG⟩ := hnorm_lim δ hδ_pos
  refine ⟨G, fun g hg pat hpos ↦ ?_⟩
  set ρ := likelihood (T g).1 pat
  set v := normLikelihood π ρ
  have hv_dist : ∀ i : S, |v i - 1| < δ := fun i ↦ by
    have h1 := hG g hg pat hpos
    exact (norm_le_pi_norm (v - 1) i).trans_lt h1
  have hv_dot_bounds : 1 - δ < v ⬝ᵥ μ ∧ v ⬝ᵥ μ < 1 + δ := by
    have hsub : |v ⬝ᵥ μ - 1| < δ := by
      have hid : v ⬝ᵥ μ - 1 = ∑ i : S, μ i * (v i - 1) := by
        simp only [dotProduct, mul_sub, mul_one, sum_sub_distrib, hμ_prob.sum_eq_one]
        congr 1; exact sum_congr rfl fun _ _ ↦ mul_comm _ _
      rw [hid]
      calc |∑ i : S, μ i * (v i - 1)|
          ≤ ∑ i : S, |μ i * (v i - 1)| := abs_sum_le_sum_abs _ _
        _ = ∑ i : S, μ i * |v i - 1| :=
            sum_congr rfl fun i _ ↦ by rw [abs_mul, abs_of_pos (hμ_pos i)]
        _ < ∑ i : S, μ i * δ :=
            sum_lt_sum_of_nonempty univ_nonempty fun i _ ↦
              mul_lt_mul_of_pos_left (hv_dist i) (hμ_pos i)
        _ = δ := by rw [← sum_mul, hμ_prob.sum_eq_one, one_mul]
    exact ⟨by linarith [(abs_lt.mp hsub).1], by linarith [(abs_lt.mp hsub).2]⟩
  have hv_dot_pos : 0 < v ⬝ᵥ μ := by
    have : δ ≤ 1 / 2 := min_le_left _ _
    linarith [hv_dot_bounds.1]
  have hρ_eq : ∀ j : S, ρ j = (ρ ⬝ᵥ π) * v j := fun j ↦ by
    simp only [v, normLikelihood_apply]
    rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
  have hpost_eq : ∀ i : S, posteriorDist μ ρ i = (v ⬝ᵥ μ)⁻¹ * (v i * μ i) := fun i ↦ by
    have hρ_mu : ρ ⬝ᵥ μ = (ρ ⬝ᵥ π) * (v ⬝ᵥ μ) := by
      simp only [dotProduct]
      calc ∑ j : S, ρ j * μ j
          = ∑ j : S, ((ρ ⬝ᵥ π) * v j) * μ j := sum_congr rfl fun j _ ↦ by rw [hρ_eq j]
        _ = (ρ ⬝ᵥ π) * ∑ j : S, v j * μ j := by
            rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
    rw [posteriorDist_apply, hρ_mu, hρ_eq i]
    field_simp [hpos.ne', hv_dot_pos.ne']
  have hcoord : ∀ i : S, |posteriorDist μ ρ i - μ i| < ε := fun i ↦ by
    rw [hpost_eq i]
    have hrew : (v ⬝ᵥ μ)⁻¹ * (v i * μ i) - μ i =
        μ i * ((v i - v ⬝ᵥ μ) / (v ⬝ᵥ μ)) := by
      field_simp [hv_dot_pos.ne']
    rw [hrew, abs_mul, abs_of_pos (hμ_pos i), abs_div, abs_of_pos hv_dot_pos]
    have hnum : |v i - v ⬝ᵥ μ| < 2 * δ := by
      have h1 := abs_lt.mp (hv_dist i)
      refine abs_lt.mpr ⟨by linarith [hv_dot_bounds.2, h1.1],
        by linarith [hv_dot_bounds.1, h1.2]⟩
    have hden : 1 / 2 ≤ v ⬝ᵥ μ := by
      have : δ ≤ 1 / 2 := min_le_left _ _
      linarith [hv_dot_bounds.1]
    have hquot : |v i - v ⬝ᵥ μ| / (v ⬝ᵥ μ) < 4 * δ := by
      rw [div_lt_iff₀ hv_dot_pos]
      nlinarith
    have hμ_le1 : μ i ≤ 1 := hμ_prob.le_one i
    have hδ_ε : 4 * δ ≤ ε := by
      have : δ ≤ ε / 4 := min_le_right _ _
      linarith
    calc μ i * (|v i - v ⬝ᵥ μ| / (v ⬝ᵥ μ))
        < μ i * (4 * δ) := mul_lt_mul_of_pos_left hquot (hμ_pos i)
      _ ≤ 1 * (4 * δ) := mul_le_mul_of_nonneg_right hμ_le1 (by positivity)
      _ ≤ ε := by linarith
  refine ⟨hcoord, ?_⟩
  refine abs_lt.mpr ⟨?_, ?_⟩
  · obtain ⟨i₀, _, hi₀⟩ := exists_mem_eq_sup' univ_nonempty μ
    have h1 := (abs_lt.mp (hcoord i₀)).1
    have hle := le_sup' (posteriorDist μ ρ) (mem_univ i₀)
    linarith
  · obtain ⟨i₀, _, hi₀⟩ := exists_mem_eq_sup' univ_nonempty (posteriorDist μ ρ)
    have h1 := (abs_lt.mp (hcoord i₀)).2
    have hle := le_sup' μ (mem_univ i₀)
    linarith

/-- For any nonnegative prior `μ`, convergence to `0` of the expected memory-vector distance
`expectedMemDist μ π N (T g).1` is invariant across all positive-definite seminorms `N` on
`S → ℝ`. -/
theorem expectedMemDist_seminorm_equiv {μ π : S → ℝ} (hμ : ∀ i, 0 ≤ μ i)
    {N₁ N₂ : Seminorm ℝ (S → ℝ)} (hN₁ : ∀ x, N₁ x = 0 → x = 0) (hN₂ : ∀ x, N₂ x = 0 → x = 0)
    {d : ℕ} (T : (g : ℕ) →
      {t : ChannelTree S // t.IsDaryDepth d g ∧ t.AllStochastic ∧ t.AllStationary π}) :
    Tendsto (fun g ↦ expectedMemDist μ π N₁ (T g).1) atTop (𝓝 0) ↔
      Tendsto (fun g ↦ expectedMemDist μ π N₂ (T g).1) atTop (𝓝 0) := by
  obtain ⟨c₁, hc₁, c₂, hc₂, heq⟩ := exists_pos_mul_le_of_posDef_seminorms N₁ N₂ hN₁ hN₂
  have hle : ∀ g, expectedMemDist μ π N₂ (T g).1 ≤ c₂ * expectedMemDist μ π N₁ (T g).1 := fun g ↦ by
    rw [expectedMemDist_def, expectedMemDist_def, mul_sum]; refine sum_le_sum fun pat _ ↦ ?_
    split_ifs
    · linarith [mul_le_mul_of_nonneg_left (heq (normLikelihood π (likelihood (T g).1 pat) - 1)).2
        (patternProb_nonneg hμ (T g).2.2.1 pat)]
    · simp
  have hge : ∀ g, c₁ * expectedMemDist μ π N₁ (T g).1 ≤ expectedMemDist μ π N₂ (T g).1 := fun g ↦ by
    rw [expectedMemDist_def, expectedMemDist_def, mul_sum]; refine sum_le_sum fun pat _ ↦ ?_
    split_ifs
    · linarith [mul_le_mul_of_nonneg_left (heq (normLikelihood π (likelihood (T g).1 pat) - 1)).1
        (patternProb_nonneg hμ (T g).2.2.1 pat)]
    · simp
  exact ⟨fun h1 ↦ squeeze_zero (fun g ↦ expectedMemDist_nonneg hμ (T g).2.2.1) hle
      (by simpa only [mul_zero] using (tendsto_const_nhds (x := c₂)).mul h1),
    fun h2 ↦ squeeze_zero (fun g ↦ expectedMemDist_nonneg hμ (T g).2.2.1)
      (fun g ↦ (le_div_iff₀' hc₁).mpr (hge g))
      (by simpa only [zero_div] using h2.div_const c₁)⟩

/-- Unsolvability in expectation (`IsUnsolvableInExpectationSeq`) is independent of the choice
of positive-definite seminorm `N` on `S → ℝ` for any nonnegative prior `μ`. -/
theorem isUnsolvableInExpectationSeq_iff_seminorm {d : ℕ} {μ π : S → ℝ} (hμ : ∀ i, 0 ≤ μ i)
    {N : Seminorm ℝ (S → ℝ)} (hN : ∀ x, N x = 0 → x = 0) (T : (g : ℕ) →
      {t : ChannelTree S // t.IsDaryDepth d g ∧ t.AllStochastic ∧ t.AllStationary π}) :
    IsUnsolvableInExpectationSeq d μ π T ↔
      Tendsto (fun g ↦ expectedMemDist μ π N (T g).1) atTop (𝓝 0) :=
  ⟨fun ⟨_, hN₀, hlim⟩ ↦ (expectedMemDist_seminorm_equiv hμ hN₀ hN T).mp hlim,
    fun hlim ↦ ⟨N, hN, hlim⟩⟩

/-- A tree sequence is unsolvable in expectation (`IsUnsolvableInExpectationSeq`) if and only
if the expected memory-vector distance converges to `0` for every positive-definite seminorm `N`
on `S → ℝ`. -/
theorem isUnsolvableInExpectationSeq_iff_forall_seminorm {d : ℕ} {μ π : S → ℝ}
    (hμ : ∀ i, 0 ≤ μ i) (T : (g : ℕ) →
      {t : ChannelTree S // t.IsDaryDepth d g ∧ t.AllStochastic ∧ t.AllStationary π}) :
    IsUnsolvableInExpectationSeq d μ π T ↔
      ∀ N : Seminorm ℝ (S → ℝ), (∀ x, N x = 0 → x = 0) →
        Tendsto (fun g ↦ expectedMemDist μ π N (T g).1) atTop (𝓝 0) :=
  ⟨fun h _ hN ↦ (isUnsolvableInExpectationSeq_iff_seminorm hμ hN T).mp h,
    fun h ↦ ⟨l1Seminorm, l1Seminorm_posDef, h l1Seminorm l1Seminorm_posDef⟩⟩

/-- Three-way equivalence of expected and TV unsolvability on any sequence of `d`-ary trees: for any
strictly positive prior `μ` and strictly positive stationary distribution `π`, unsolvability in
expectation under `μ`, unsolvability in expectation under `π`, and TV-unsolvability are equivalent.
-/
theorem tfae_isUnsolvableInExpectationSeq {d : ℕ} {μ π : S → ℝ}
    (hμ_prob : IsProbDist μ) (hμ_pos : ∀ i, 0 < μ i)
    (hπ_prob : IsProbDist π) (hπ_pos : ∀ i, 0 < π i)
    (T : (g : ℕ) → {t : ChannelTree S // t.IsDaryDepth d g ∧ t.AllStochastic ∧ t.AllStationary π}) :
    List.TFAE [
      IsUnsolvableInExpectationSeq d μ π T,
      IsUnsolvableInExpectationSeq d π π T,
      IsTVUnsolvableSeq d π T
    ] := by
  have : Nonempty S := hπ_prob.nonempty
  set mmin : ℝ := univ.inf' univ_nonempty μ; set pmin : ℝ := univ.inf' univ_nonempty π
  have hmmin_pos : 0 < mmin := (lt_inf'_iff univ_nonempty).mpr fun i _ ↦ hμ_pos i
  have hpmin_pos : 0 < pmin := (lt_inf'_iff univ_nonempty).mpr fun i _ ↦ hπ_pos i
  have hprob_bounds : ∀ (g : ℕ) (pat : Pattern S (T g).1),
      patternProb μ (T g).1 pat * pmin ≤ patternProb π (T g).1 pat ∧
        patternProb π (T g).1 pat ≤ patternProb μ (T g).1 pat / mmin := fun g pat ↦ by
    rw [patternProb_eq_dotProduct, patternProb_eq_dotProduct]
    have hnn := likelihood_nonneg (T g).2.2.1 pat
    constructor
    · calc (μ ⬝ᵥ likelihood (T g).1 pat) * pmin
          = ∑ i : S, μ i * likelihood (T g).1 pat i * pmin := sum_mul ..
        _ ≤ ∑ i : S, 1 * likelihood (T g).1 pat i * π i := sum_le_sum fun i _ ↦
            mul_le_mul (mul_le_mul_of_nonneg_right (hμ_prob.le_one i) (hnn i))
              (inf'_le π (mem_univ i)) hpmin_pos.le (by linarith [hnn i])
        _ = π ⬝ᵥ likelihood (T g).1 pat := sum_congr rfl fun _ _ ↦ by ring
    · rw [le_div_iff₀ hmmin_pos]
      calc (π ⬝ᵥ likelihood (T g).1 pat) * mmin
          = ∑ i : S, π i * likelihood (T g).1 pat i * mmin := sum_mul ..
        _ ≤ ∑ i : S, 1 * likelihood (T g).1 pat i * μ i := sum_le_sum fun i _ ↦
            mul_le_mul (mul_le_mul_of_nonneg_right (hπ_prob.le_one i) (hnn i))
              (inf'_le μ (mem_univ i)) hmmin_pos.le (by linarith [hnn i])
        _ = μ ⬝ᵥ likelihood (T g).1 pat := sum_congr rfl fun _ _ ↦ by ring
  tfae_have 1 ↔ 2 := by
    have hE_bounds : ∀ (N : Seminorm ℝ (S → ℝ)) (g : ℕ),
        expectedMemDist μ π N (T g).1 * pmin ≤ expectedMemDist π π N (T g).1 ∧
          expectedMemDist π π N (T g).1 ≤ expectedMemDist μ π N (T g).1 / mmin := fun N g ↦ by
      rw [expectedMemDist_def, expectedMemDist_def, sum_mul, sum_div]
      refine ⟨sum_le_sum fun pat _ ↦ ?_, sum_le_sum fun pat _ ↦ ?_⟩
      · split_ifs
        · have hNn := apply_nonneg N (normLikelihood π (likelihood (T g).1 pat) - 1)
          linarith [mul_le_mul_of_nonneg_right (hprob_bounds g pat).1 hNn]
        · simp
      · split_ifs
        · have hNn := apply_nonneg N (normLikelihood π (likelihood (T g).1 pat) - 1)
          have hmul := mul_le_mul_of_nonneg_right (hprob_bounds g pat).2 hNn
          rwa [div_mul_eq_mul_div] at hmul
        · simp
    exact ⟨fun ⟨N, hN, hlim⟩ ↦ ⟨N, hN, squeeze_zero
        (fun g ↦ expectedMemDist_nonneg hπ_prob.nonneg (T g).2.2.1) (fun g ↦ (hE_bounds N g).2)
        (by simpa only [zero_div] using hlim.div_const mmin)⟩,
      fun ⟨N, hN, hlim⟩ ↦ ⟨N, hN, squeeze_zero
        (fun g ↦ expectedMemDist_nonneg hμ_prob.nonneg (T g).2.2.1)
        (fun g ↦ (le_div_iff₀ hpmin_pos).mpr (hE_bounds N g).1)
        (by simpa only [zero_div] using hlim.div_const pmin)⟩⟩
  tfae_have 2 ↔ 3 := by
    have htv_eq : ∀ (g : ℕ) (i j : S),
        ∑ pat : Pattern S (T g).1, |likelihood (T g).1 pat i - likelihood (T g).1 pat j| =
          ∑ pat : Pattern S (T g).1,
            if 0 < likelihood (T g).1 pat ⬝ᵥ π then
              patternProb π (T g).1 pat *
                |normLikelihood π (likelihood (T g).1 pat) i -
                  normLikelihood π (likelihood (T g).1 pat) j|
            else 0 := fun g i j ↦ sum_congr rfl fun pat _ ↦ by
      have hnn := likelihood_nonneg (T g).2.2.1 pat
      by_cases hpos : 0 < likelihood (T g).1 pat ⬝ᵥ π
      · simp only [hpos, ↓reduceIte, patternProb_eq_dotProduct, dotProduct_comm π,
          normLikelihood_apply]
        rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hpos), ← mul_assoc,
          mul_inv_cancel₀ hpos.ne', one_mul]
      · simp only [hpos, ↓reduceIte]
        have hdot0 : likelihood (T g).1 pat ⬝ᵥ π = 0 :=
          le_antisymm (not_lt.mp hpos) (sum_nonneg fun k _ ↦ mul_nonneg (hnn k) (hπ_pos k).le)
        have hzero := (sum_eq_zero_iff_of_nonneg fun k _ ↦
          mul_nonneg (hnn k) (hπ_pos k).le).mp hdot0
        have hi0 : likelihood (T g).1 pat i = 0 :=
          (mul_eq_zero.mp (hzero i (mem_univ i))).resolve_right (hπ_pos i).ne'
        have hj0 : likelihood (T g).1 pat j = 0 :=
          (mul_eq_zero.mp (hzero j (mem_univ j))).resolve_right (hπ_pos j).ne'
        simp [hi0, hj0]
    constructor
    · rintro ⟨N, hN, hlim⟩
      have hl1_lim := (expectedMemDist_seminorm_equiv hπ_prob.nonneg hN l1Seminorm_posDef T).mp hlim
      intro i j hij
      refine squeeze_zero (fun g ↦ sum_nonneg fun _ _ ↦ abs_nonneg _) (fun g ↦ ?_) hl1_lim
      rw [htv_eq g i j, expectedMemDist_def]
      refine sum_le_sum fun pat _ ↦ ?_
      split_ifs with hpos
      · refine mul_le_mul_of_nonneg_left ?_ (patternProb_nonneg hπ_prob.nonneg (T g).2.2.1 pat)
        have htri : |normLikelihood π (likelihood (T g).1 pat) i -
            normLikelihood π (likelihood (T g).1 pat) j| ≤
            |normLikelihood π (likelihood (T g).1 pat) i - 1| +
            |normLikelihood π (likelihood (T g).1 pat) j - 1| := by
          have := abs_sub_le (normLikelihood π (likelihood (T g).1 pat) i) 1
            (normLikelihood π (likelihood (T g).1 pat) j)
          rwa [abs_sub_comm 1 _] at this
        have hpair : ∑ k ∈ ({i, j} : Finset S),
            |(normLikelihood π (likelihood (T g).1 pat) - 1) k| ≤
            ∑ k : S, |(normLikelihood π (likelihood (T g).1 pat) - 1) k| :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ abs_nonneg _
        rw [sum_pair hij] at hpair; exact htri.trans hpair
      · exact le_rfl
    · intro htv
      refine ⟨l1Seminorm, l1Seminorm_posDef, ?_⟩
      have hbound : ∀ g, expectedMemDist π π l1Seminorm (T g).1 ≤
          ∑ i : S, ∑ j ∈ univ.erase i,
            π j * ∑ pat : Pattern S (T g).1,
              |likelihood (T g).1 pat i - likelihood (T g).1 pat j| := fun g ↦ by
        let F : S → S → Pattern S (T g).1 → ℝ := fun i j pat ↦
          if 0 < likelihood (T g).1 pat ⬝ᵥ π then
            patternProb π (T g).1 pat * (π j *
              |normLikelihood π (likelihood (T g).1 pat) i -
                normLikelihood π (likelihood (T g).1 pat) j|)
          else 0
        have hrhs_eq : (∑ i : S, ∑ j ∈ univ.erase i,
            π j * ∑ pat : Pattern S (T g).1,
              |likelihood (T g).1 pat i - likelihood (T g).1 pat j|) =
            ∑ pat : Pattern S (T g).1, ∑ i : S, ∑ j ∈ univ.erase i, F i j pat := by
          calc ∑ i : S, ∑ j ∈ univ.erase i,
                π j * ∑ pat : Pattern S (T g).1,
                  |likelihood (T g).1 pat i - likelihood (T g).1 pat j|
              = ∑ i : S, ∑ j ∈ univ.erase i, ∑ pat : Pattern S (T g).1, F i j pat :=
                sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by
                  rw [htv_eq g i j, mul_sum]; exact sum_congr rfl fun pat _ ↦ by
                    dsimp only [F]; split_ifs <;> ring
            _ = ∑ i : S, ∑ pat : Pattern S (T g).1, ∑ j ∈ univ.erase i, F i j pat :=
                sum_congr rfl fun i _ ↦ sum_comm
            _ = ∑ pat : Pattern S (T g).1, ∑ i : S, ∑ j ∈ univ.erase i, F i j pat := sum_comm
        rw [hrhs_eq, expectedMemDist_def]
        refine sum_le_sum fun pat _ ↦ ?_
        by_cases hpos : 0 < likelihood (T g).1 pat ⬝ᵥ π
        · simp only [hpos, ↓reduceIte, F]
          rw [show (∑ i : S, ∑ j ∈ univ.erase i,
              patternProb π (T g).1 pat * (π j *
                |normLikelihood π (likelihood (T g).1 pat) i -
                  normLikelihood π (likelihood (T g).1 pat) j|)) =
              patternProb π (T g).1 pat * ∑ i : S, ∑ j ∈ univ.erase i,
                π j * |normLikelihood π (likelihood (T g).1 pat) i -
                  normLikelihood π (likelihood (T g).1 pat) j| by
            rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ (mul_sum ..).symm]
          refine mul_le_mul_of_nonneg_left ?_ (patternProb_nonneg hπ_prob.nonneg (T g).2.2.1 pat)
          change ∑ i : S, |normLikelihood π (likelihood (T g).1 pat) i - 1| ≤ _
          refine sum_le_sum fun i _ ↦ ?_
          have hnorm := isNormalizedLikelihood_normLikelihood
            (likelihood_nonneg (T g).2.2.1 pat) hpos
          have hid : normLikelihood π (likelihood (T g).1 pat) i - 1 =
              ∑ j ∈ univ.erase i, π j * (normLikelihood π (likelihood (T g).1 pat) i -
                normLikelihood π (likelihood (T g).1 pat) j) := by
            have hall : ∑ j : S, π j * (normLikelihood π (likelihood (T g).1 pat) i -
                normLikelihood π (likelihood (T g).1 pat) j) =
                normLikelihood π (likelihood (T g).1 pat) i - 1 := by
              simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, hπ_prob.sum_eq_one, one_mul]
              rw [show ∑ j : S, π j * normLikelihood π (likelihood (T g).1 pat) j =
                  normLikelihood π (likelihood (T g).1 pat) ⬝ᵥ π from
                sum_congr rfl fun _ _ ↦ mul_comm _ _, hnorm.2]
            rw [← hall, ← add_sum_erase univ _ (mem_univ i), sub_self, mul_zero, zero_add]
          rw [hid]
          exact (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun j _ ↦ by
            rw [abs_mul, abs_of_pos (hπ_pos j)])
        · simp [F, hpos]
      refine squeeze_zero (fun g ↦ expectedMemDist_nonneg hπ_prob.nonneg (T g).2.2.1) hbound ?_
      have hzero : (0 : ℝ) = ∑ i : S, ∑ j ∈ univ.erase i, π j * (0 : ℝ) := by simp
      rw [hzero]
      exact tendsto_finsetSum univ fun i _ ↦ tendsto_finsetSum (univ.erase i) fun j hj ↦
        (tendsto_const_nhds (x := π j)).mul (htv i j (mem_erase.mp hj).1.symm)
  tfae_finish

/-- Homogeneous-channel form of the three-way equivalence of expected unsolvability under `μ`,
expected unsolvability under `π`, and TV-unsolvability. -/
theorem tfae_isUnsolvableInExpectation {d : ℕ} {P : Matrix S S ℝ} {μ π : S → ℝ}
    (hμ_prob : IsProbDist μ) (hμ_pos : ∀ i, 0 < μ i)
    (hπ_prob : IsProbDist π) (hπ_pos : ∀ i, 0 < π i) :
    List.TFAE [
      IsUnsolvableInExpectation d P μ π,
      IsUnsolvableInExpectation d P π π,
      IsTVUnsolvable d P π
    ] := by
  tfae_have 1 ↔ 2 := forall₂_congr fun T _ ↦
    (tfae_isUnsolvableInExpectationSeq hμ_prob hμ_pos hπ_prob hπ_pos T).out 1 2
  tfae_have 2 ↔ 3 := forall₂_congr fun T _ ↦
    (tfae_isUnsolvableInExpectationSeq hμ_prob hμ_pos hπ_prob hπ_pos T).out 2 3
  tfae_finish

/-- Equivalence of expected unsolvability under an arbitrary positive prior `μ` and under the
stationary prior `π`. -/
theorem isUnsolvableInExpectation_iff_stationary {d : ℕ} {P : Matrix S S ℝ} {μ π : S → ℝ}
    (hμ_prob : IsProbDist μ) (hμ_pos : ∀ i, 0 < μ i)
    (hπ_prob : IsProbDist π) (hπ_pos : ∀ i, 0 < π i) :
    IsUnsolvableInExpectation d P μ π ↔ IsUnsolvableInExpectation d P π π :=
  (tfae_isUnsolvableInExpectation hμ_prob hμ_pos hπ_prob hπ_pos).out 1 2

/-- Equivalence of expected unsolvability under an arbitrary positive prior `μ` and
TV-unsolvability. -/
theorem isUnsolvableInExpectation_iff_isTVUnsolvable {d : ℕ} {P : Matrix S S ℝ} {μ π : S → ℝ}
    (hμ_prob : IsProbDist μ) (hμ_pos : ∀ i, 0 < μ i)
    (hπ_prob : IsProbDist π) (hπ_pos : ∀ i, 0 < π i) :
    IsUnsolvableInExpectation d P μ π ↔ IsTVUnsolvable d P π :=
  (tfae_isUnsolvableInExpectation hμ_prob hμ_pos hπ_prob hπ_pos).out 1 3

/-- Patternwise unsolvability (`IsUnsolvableSeq`) implies unsolvability in expectation
(`IsUnsolvableInExpectationSeq`) for every probability prior `μ`. -/
theorem IsUnsolvableSeq.isUnsolvableInExpectationSeq {d : ℕ} {μ π : S → ℝ}
    (hμ_prob : IsProbDist μ) (hπ_pos : ∀ i, 0 < π i)
    {T : (g : ℕ) → {t : ChannelTree S // t.IsDaryDepth d g ∧ t.AllStochastic ∧ t.AllStationary π}}
    (hUnsol : IsUnsolvableSeq d π T) :
    IsUnsolvableInExpectationSeq d μ π T := by
  refine ⟨weightedL2Seminorm fun i ↦ (hπ_pos i).le, weightedL2Seminorm_posDef hπ_pos,
    Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨G, hG⟩ := hUnsol (ε / 2) (half_pos hε)
  refine ⟨G, fun g hg ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (expectedMemDist_nonneg (N := weightedL2Seminorm fun i ↦ (hπ_pos i).le)
      hμ_prob.nonneg (T g).2.2.1)]
  have hle : expectedMemDist μ π (weightedL2Seminorm fun i ↦ (hπ_pos i).le) (T g).1 ≤ ε / 2 := by
    rw [expectedMemDist_def]
    calc ∑ pat : Pattern S (T g).1,
          (if 0 < likelihood (T g).1 pat ⬝ᵥ π then
            patternProb μ (T g).1 pat *
              weightedL2Seminorm (fun i ↦ (hπ_pos i).le)
                (normLikelihood π (likelihood (T g).1 pat) - 1)
          else 0)
        ≤ ∑ pat : Pattern S (T g).1, patternProb μ (T g).1 pat * (ε / 2) := by
          refine sum_le_sum fun pat _ ↦ ?_
          split_ifs with hpos
          · exact mul_le_mul_of_nonneg_left (hG g hg pat hpos).le
              (patternProb_nonneg hμ_prob.nonneg (T g).2.2.1 pat)
          · exact mul_nonneg (patternProb_nonneg hμ_prob.nonneg (T g).2.2.1 pat)
              (half_pos hε).le
      _ = (∑ pat : Pattern S (T g).1, patternProb μ (T g).1 pat) * (ε / 2) := (sum_mul ..).symm
      _ = ε / 2 := by rw [sum_patternProb_eq_one hμ_prob (T g).2.2.1, one_mul]
  linarith

/-- Patternwise unsolvability (`IsUnsolvable`) implies unsolvability in expectation
(`IsUnsolvableInExpectation`) for every probability prior `μ`. -/
theorem IsUnsolvable.isUnsolvableInExpectation {d : ℕ} {P : Matrix S S ℝ} {μ π : S → ℝ}
    (hμ_prob : IsProbDist μ) (hπ_pos : ∀ i, 0 < π i) (hUnsol : IsUnsolvable d P π) :
    IsUnsolvableInExpectation d P μ π :=
  fun T hEq ↦ (hUnsol T hEq).isUnsolvableInExpectationSeq hμ_prob hπ_pos

end EquivalenceOfDefs

end Papers.arxiv_2204_10618
