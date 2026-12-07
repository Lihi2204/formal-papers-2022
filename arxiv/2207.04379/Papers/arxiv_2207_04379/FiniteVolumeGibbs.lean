module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: U. A. Rozikov, I. A. Sattarov, and
   A. M. Tukhtabaev, "Periodic points of a p-adic operator and their p-adic Gibbs measures",
   arXiv:2207.04379 (v1), https://arxiv.org/abs/2207.04379. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors or copyright holders is implied. See README.md. -/

public import Papers.arxiv_2207_04379.CayleyTree
public import Papers.arxiv_2207_04379.OperatorEquations

import Mathlib.Data.Fintype.Pi
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import Mathlib.Topology.Algebra.InfiniteSum.Ring
/-!
# Countable-Spin Hard-Core Model & Finite-Volume Compatibility (§4.1)

This module formalizes countable-spin Hard-Core configurations, finite-volume $p$-adic Gibbs
distributions, and the marginal consistency equivalence (eq. (4.1) ↔ eq. (4.3)) on
Cayley trees `IsCayleyTree` ($\Gamma^k = (V, L)$, $k \ge 1$) from §4.1 of `arXiv:2207.04379v1`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2207_04379.IsAdmissibleConfig`,
  `Papers.arxiv_2207_04379.isAdmissibleConfig_single`,
  `Papers.arxiv_2207_04379.IsAdmissibleBallConfig`,
  `Papers.arxiv_2207_04379.AdmissibleBallConfig`,
  `Papers.arxiv_2207_04379.restrictBallConfig`,
  `Papers.arxiv_2207_04379.IsPadicProbMeasure`,
  `Papers.arxiv_2207_04379.isPadicProbMeasure_geometric`,
  `Papers.arxiv_2207_04379.extendBallConfig`,
  `Papers.arxiv_2207_04379.finiteVolumeGibbsWeight`,
  `Papers.arxiv_2207_04379.summable_finiteVolumeGibbsWeight`,
  `Papers.arxiv_2207_04379.summable_finiteVolumeGibbsWeight_of_isPadicProbMeasure`,
  `Papers.arxiv_2207_04379.summable_finiteVolumeGibbsWeight_of_c0`,
  `Papers.arxiv_2207_04379.finiteVolumePartitionFunction`,
  `Papers.arxiv_2207_04379.finiteVolumeGibbsDist`,
  `Papers.arxiv_2207_04379.summable_finiteVolumeGibbsDist`,
  `Papers.arxiv_2207_04379.tsum_finiteVolumeGibbsDist_eq_one`,
  `Papers.arxiv_2207_04379.IsConsistentGibbsFamily`,
  `Papers.arxiv_2207_04379.effectiveActivity`,
  `Papers.arxiv_2207_04379.effectiveBoundaryField`,
  `Papers.arxiv_2207_04379.IsCompatibleBoundaryField`,
  `Papers.arxiv_2207_04379.isConsistentGibbsFamily_iff_isCompatibleBoundaryField`,
  `Papers.arxiv_2207_04379.finiteVolumeGibbsDist_ratio_eq_effectiveBoundaryField`,
  `Papers.arxiv_2207_04379.effectiveBoundaryField_eq_of_finiteVolumeGibbsDist_eq`,
  `Papers.arxiv_2207_04379.exists_consistent_finiteVolumeGibbs_involutionCayleyTree_two`.

## Source correspondence

- `main.tex` (`arXiv:2207.04379v1`, §4.1, lines 530–568):
  `IsAdmissibleConfig`, `IsAdmissibleBallConfig`, `AdmissibleBallConfig`, `restrictBallConfig`,
  `IsPadicProbMeasure`, `extendBallConfig`, `finiteVolumeGibbsWeight`,
  `summable_finiteVolumeGibbsWeight`, `finiteVolumePartitionFunction`, `finiteVolumeGibbsDist`,
  `summable_finiteVolumeGibbsDist`, `tsum_finiteVolumeGibbsDist_eq_one`, `IsConsistentGibbsFamily`,
  `effectiveActivity`, `effectiveBoundaryField`, `IsCompatibleBoundaryField`,
  `isConsistentGibbsFamily_iff_isCompatibleBoundaryField`.

## Source formalization notes

None.
-/


public section

namespace Papers.arxiv_2207_04379

open Filter Topology
open scoped ZeroAtInfty

/-! ### Countable-spin Hard-Core model, finite-volume distributions, & compatibility -/

section HardCoreModel

/-- Admissibility of a spin configuration $\sigma : V \to \mathbb{N}$ in the Hard-Core model:
adjacent vertices never both carry positive spins ($\sigma(x)\sigma(y) = 0$). -/
def IsAdmissibleConfig {V : Type*} (G : SimpleGraph V) (σ : V → ℕ) : Prop :=
  ∀ ⦃x y⦄, G.Adj x y → σ x * σ y = 0

/-- Definitional unfolding of `IsAdmissibleConfig`. -/
theorem isAdmissibleConfig_def {V : Type*} (G : SimpleGraph V) (σ : V → ℕ) :
    IsAdmissibleConfig G σ ↔ ∀ ⦃x y⦄, G.Adj x y → σ x * σ y = 0 := by rfl

@[grind =]
theorem isAdmissibleConfig_iff {V : Type*} {G : SimpleGraph V} {σ : V → ℕ} :
    IsAdmissibleConfig G σ ↔ ∀ ⦃x y⦄, G.Adj x y → σ x * σ y = 0 := by rfl

/-- Non-vacuity witness for `IsAdmissibleConfig`: on any graph with an edge `G.Adj x y`, placing
spin $1$ at $x$ and $0$ everywhere else gives an admissible configuration with distinct values at
$x$ and $y$. -/
theorem isAdmissibleConfig_single {V : Type*} [DecidableEq V] {G : SimpleGraph V} {x y : V}
    (hxy : G.Adj x y) :
    IsAdmissibleConfig G (fun v ↦ if v = x then 1 else 0) ∧
      (fun v : V ↦ if v = x then 1 else 0) x = 1 ∧
      (fun v : V ↦ if v = x then 1 else 0) y = 0 := by
  refine ⟨fun u v huv ↦ ?_, by simp, by simp [hxy.ne.symm]⟩
  by_cases hu : u = x
  · subst hu
    simp [huv.ne.symm]
  · simp [hu]

/-- Admissibility of a finite-volume spin configuration on the ball $V_n$. -/
def IsAdmissibleBallConfig {V : Type*} (G : SimpleGraph V) (x₀ : V) (n : ℕ)
    (σ : cayleyBall G x₀ n → ℕ) : Prop :=
  ∀ ⦃x y : cayleyBall G x₀ n⦄, G.Adj x.1 y.1 → σ x * σ y = 0

/-- Definitional unfolding of `IsAdmissibleBallConfig`. -/
theorem isAdmissibleBallConfig_def {V : Type*} (G : SimpleGraph V) (x₀ : V) (n : ℕ)
    (σ : cayleyBall G x₀ n → ℕ) :
    IsAdmissibleBallConfig G x₀ n σ ↔
      ∀ ⦃x y : cayleyBall G x₀ n⦄, G.Adj x.1 y.1 → σ x * σ y = 0 := by rfl

@[grind =]
theorem isAdmissibleBallConfig_iff {V : Type*} {G : SimpleGraph V} {x₀ : V} {n : ℕ}
    {σ : cayleyBall G x₀ n → ℕ} :
    IsAdmissibleBallConfig G x₀ n σ ↔
      ∀ ⦃x y : cayleyBall G x₀ n⦄, G.Adj x.1 y.1 → σ x * σ y = 0 := by rfl

/-- The type of admissible finite-volume countable-spin configurations on the ball $V_n$. -/
abbrev AdmissibleBallConfig {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {k : ℕ}
    (hG : IsCayleyTree G k) (x₀ : V) (n : ℕ) : Type _ :=
  {σ : cayleyBallFinset hG x₀ n → ℕ //
    IsAdmissibleBallConfig G x₀ n
      (fun x ↦ σ ⟨x.1, mem_cayleyBallFinset_iff.mpr (mem_cayleyBall_iff.mp x.2)⟩)}

/-- Restriction of an admissible configuration on $V_{n+1}$ to the smaller ball $V_n$. -/
def restrictBallConfig {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {k : ℕ}
    (hG : IsCayleyTree G k) (x₀ : V) (n : ℕ) (σ : AdmissibleBallConfig hG x₀ (n + 1)) :
    AdmissibleBallConfig hG x₀ n :=
  ⟨fun x ↦ σ.1 ⟨x.1, mem_cayleyBallFinset_iff.mpr
      ((mem_cayleyBallFinset_iff.mp x.2).trans (Nat.le_succ n))⟩,
    fun x y hadj ↦
      @σ.2 ⟨x.1, mem_cayleyBall_iff.mpr ((mem_cayleyBall_iff.mp x.2).trans (Nat.le_succ n))⟩
        ⟨y.1, mem_cayleyBall_iff.mpr ((mem_cayleyBall_iff.mp y.2).trans (Nat.le_succ n))⟩ hadj⟩

@[simp]
theorem restrictBallConfig_apply {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {k : ℕ}
    (hG : IsCayleyTree G k) (x₀ : V) (n : ℕ) (σ : AdmissibleBallConfig hG x₀ (n + 1))
    (x : cayleyBallFinset hG x₀ n) :
    (restrictBallConfig hG x₀ n σ).1 x =
      σ.1 ⟨x.1, mem_cayleyBallFinset_iff.mpr
        ((mem_cayleyBallFinset_iff.mp x.2).trans (Nat.le_succ n))⟩ := by rfl

/-- Zero-extension of a finite-volume countable-spin configuration
$\sigma : V_n \to \mathbb{N}$ to all of $V$. -/
noncomputable def extendBallConfig {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {k : ℕ}
    (hG : IsCayleyTree G k) (x₀ : V) (n : ℕ) (σ : cayleyBallFinset hG x₀ n → ℕ) (x : V) : ℕ :=
  @dite ℕ (x ∈ cayleyBallFinset hG x₀ n) (Classical.propDecidable _)
    (fun hx ↦ σ ⟨x, hx⟩) (fun _ ↦ 0)

/-- Zero-extension of a finite-volume configuration on $V_n$ preserves Hard-Core
admissibility. -/
theorem isAdmissibleConfig_extendBallConfig_iff {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {k : ℕ} (hG : IsCayleyTree G k) (x₀ : V) (n : ℕ)
    {σ : cayleyBallFinset hG x₀ n → ℕ} :
    IsAdmissibleConfig G (extendBallConfig hG x₀ n σ) ↔
      IsAdmissibleBallConfig G x₀ n
        (fun x ↦ σ ⟨x.1, mem_cayleyBallFinset_iff.mpr (mem_cayleyBall_iff.mp x.2)⟩) := by
  classical
  refine ⟨fun h x y hadj ↦ ?_, fun h x y hadj ↦ ?_⟩
  · have hxy := h hadj
    simpa [extendBallConfig, mem_cayleyBallFinset_iff.mpr (mem_cayleyBall_iff.mp x.2),
      mem_cayleyBallFinset_iff.mpr (mem_cayleyBall_iff.mp y.2)] using hxy
  · by_cases hx : x ∈ cayleyBallFinset hG x₀ n
    · by_cases hy : y ∈ cayleyBallFinset hG x₀ n
      · simp only [extendBallConfig, hx, hy, ↓reduceDIte]
        exact @h ⟨x, mem_cayleyBall_iff.mpr (mem_cayleyBallFinset_iff.mp hx)⟩
          ⟨y, mem_cayleyBall_iff.mpr (mem_cayleyBallFinset_iff.mp hy)⟩ hadj
      · simp only [extendBallConfig, hx, hy, ↓reduceDIte, mul_zero]
    · simp only [extendBallConfig, hx, ↓reduceDIte, zero_mul]

/-- A sequence $\nu : \mathbb{N} \to \mathbb{Q}_p$ defines a discrete $p$-adic probability
measure on $\mathbb{N}$ when $\nu$ is unconditionally summable with total mass
$\sum_{i=0}^\infty \nu(i) = 1$. -/
def IsPadicProbMeasure {p : ℕ} [Fact p.Prime] (nu : ℕ → ℚ_[p]) : Prop :=
  Summable nu ∧ (∑' i : ℕ, nu i) = 1

/-- Definitional unfolding of `IsPadicProbMeasure`. -/
theorem isPadicProbMeasure_def {p : ℕ} [Fact p.Prime] (nu : ℕ → ℚ_[p]) :
    IsPadicProbMeasure nu ↔ Summable nu ∧ (∑' i : ℕ, nu i) = 1 := by rfl

@[grind =]
theorem isPadicProbMeasure_iff {p : ℕ} [Fact p.Prime] {nu : ℕ → ℚ_[p]} :
    IsPadicProbMeasure nu ↔ Summable nu ∧ (∑' i : ℕ, nu i) = 1 := by rfl

/-- Non-vacuity witness for `IsPadicProbMeasure`: the geometric $p$-adic distribution
$\nu(i) = (1 - p) p^i$ is unconditionally summable in $\mathbb{Q}_p$ with total mass $1$. -/
theorem isPadicProbMeasure_geometric (p : ℕ) [hp : Fact p.Prime] :
    IsPadicProbMeasure (fun i : ℕ ↦ (1 - (p : ℚ_[p])) * (p : ℚ_[p]) ^ i) := by
  have hp_lt : ‖(p : ℚ_[p])‖ < 1 := by
    rw [Padic.norm_p]
    have hp_gt : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
    exact inv_lt_one_of_one_lt₀ hp_gt
  have hgeom : HasSum (fun i : ℕ ↦ (p : ℚ_[p]) ^ i) (1 - (p : ℚ_[p]))⁻¹ :=
    hasSum_geometric_of_norm_lt_one hp_lt
  have hmul := hgeom.mul_left (1 - (p : ℚ_[p]))
  have hne : 1 - (p : ℚ_[p]) ≠ 0 := by
    intro h
    have hpeq : (p : ℚ_[p]) = 1 := (sub_eq_zero.mp h).symm
    have hnorm : ‖(p : ℚ_[p])‖ = 1 := by rw [hpeq, norm_one]
    linarith
  refine ⟨hmul.summable, ?_⟩
  rw [hmul.tsum_eq, mul_inv_cancel₀ hne]

private lemma bddAbove_norm_of_tendsto_cofinite_zero {α : Type*} {p : ℕ} [Fact p.Prime]
    {f : α → ℚ_[p]} (hf : Tendsto f cofinite (𝓝 0)) :
    BddAbove (Set.range fun a ↦ ‖f a‖) := by
  classical
  have hfin : {a : α | 1 ≤ ‖f a‖}.Finite := by
    have hlim := Metric.tendsto_nhds.mp hf 1 zero_lt_one
    rw [Filter.eventually_cofinite] at hlim
    refine hlim.subset fun a ha ↦ ?_
    simpa [dist_zero_right, not_lt] using ha
  refine ⟨max 1 ((hfin.toFinset.sup (fun a ↦ ‖f a‖₊) : NNReal) : ℝ), ?_⟩
  rintro _ ⟨a, rfl⟩
  by_cases ha : 1 ≤ ‖f a‖
  · exact le_trans (NNReal.coe_le_coe.mpr
      (Finset.le_sup (f := fun b ↦ ‖f b‖₊) (hfin.mem_toFinset.mpr ha))) (le_max_right _ _)
  · exact le_trans (not_le.mp ha).le (le_max_left _ _)

/-- Every discrete $p$-adic probability measure has uniformly bounded $p$-adic norms. -/
theorem IsPadicProbMeasure.bddAbove_norm {p : ℕ} [Fact p.Prime] {nu : ℕ → ℚ_[p]}
    (hnu : IsPadicProbMeasure nu) :
    BddAbove (Set.range fun i ↦ ‖nu i‖) :=
  bddAbove_norm_of_tendsto_cofinite_zero
    ((NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero nu).mp hnu.1)

/-- Unnormalized finite-volume Hard-Core Gibbs weight
$\prod_{x \in V_n} \lambda_{\sigma(x)} \nu(\sigma(x)) \prod_{x \in W_n} z_{\sigma(x), x}$
for a countable-spin configuration $\sigma : V_n \to \mathbb{N}$ on the ball $V_n$ and boundary
sphere $W_n$. -/
noncomputable def finiteVolumeGibbsWeight {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {k : ℕ} (hG : IsCayleyTree G k) (x₀ : V) (n : ℕ) {p : ℕ} [Fact p.Prime]
    (lam : ℕ → ℚ_[p]) (nu : ℕ → ℚ_[p]) (z : V → ℕ → ℚ_[p])
    (σ : cayleyBallFinset hG x₀ n → ℕ) : ℚ_[p] :=
  (∏ x : cayleyBallFinset hG x₀ n, lam (σ x) * nu (σ x)) *
    (∏ x : cayleySphereFinset hG x₀ n,
      z x.1 (σ ⟨x.1, cayleySphereFinset_subset_cayleyBallFinset hG x₀ n x.2⟩))

/-- Definitional unfolding of `finiteVolumeGibbsWeight`. -/
theorem finiteVolumeGibbsWeight_def {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {k : ℕ} (hG : IsCayleyTree G k) (x₀ : V) (n : ℕ) {p : ℕ} [Fact p.Prime]
    (lam : ℕ → ℚ_[p]) (nu : ℕ → ℚ_[p]) (z : V → ℕ → ℚ_[p])
    (σ : cayleyBallFinset hG x₀ n → ℕ) :
    finiteVolumeGibbsWeight hG x₀ n lam nu z σ =
      (∏ x : cayleyBallFinset hG x₀ n, lam (σ x) * nu (σ x)) *
        (∏ x : cayleySphereFinset hG x₀ n,
          z x.1 (σ ⟨x.1, cayleySphereFinset_subset_cayleyBallFinset hG x₀ n x.2⟩)) := by rfl

private lemma tendsto_mul_bounded_cofinite_zero {α : Type*} {p : ℕ} [Fact p.Prime]
    {f g : α → ℚ_[p]} (hf : Tendsto f cofinite (𝓝 0)) (hg : BddAbove (Set.range fun a ↦ ‖g a‖)) :
    Tendsto (fun a ↦ f a * g a) cofinite (𝓝 0) := by
  obtain ⟨M, hM⟩ := hg
  let B : ℝ := max 1 M
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hg_le : ∀ a, ‖g a‖ ≤ B := fun a ↦ le_trans (hM ⟨a, rfl⟩) (le_max_right _ _)
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hf (ε / B) (div_pos hε hB_pos)] with a ha
  rw [dist_zero_right, norm_mul]
  rw [dist_zero_right] at ha
  exact (mul_le_mul_of_nonneg_left (hg_le a) (norm_nonneg _)).trans_lt
    ((mul_lt_mul_of_pos_right ha hB_pos).trans_eq (div_mul_cancel₀ ε hB_pos.ne'))

private lemma tendsto_prod_cofinite_zero {α : Type*} [Fintype α]
    {p : ℕ} [Fact p.Prime] (f : ℕ → ℚ_[p]) (hf : Tendsto f cofinite (𝓝 0)) :
    Tendsto (fun σ : α → ℕ ↦ ∏ a : α, f (σ a)) cofinite (𝓝 0) := by
  classical
  obtain ⟨M, hM⟩ := bddAbove_norm_of_tendsto_cofinite_zero hf
  let B : ℝ := max 1 M
  have hB_ge : 1 ≤ B := le_max_left _ _
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB_ge
  have hf_le : ∀ i : ℕ, ‖f i‖ ≤ B := fun i ↦ le_trans (hM ⟨i, rfl⟩) (le_max_right _ _)
  let d : ℕ := Fintype.card α
  have hBd_pos : 0 < B ^ d := pow_pos hB_pos d
  rw [Metric.tendsto_nhds]; intro ε hε; rw [Filter.eventually_cofinite]
  let δ : ℝ := ε / B ^ d
  let S : Set ℕ := {i : ℕ | δ ≤ ‖f i‖}
  have hS : S.Finite := (Filter.eventually_cofinite.mp
    (Metric.tendsto_nhds.mp hf δ (div_pos hε hBd_pos))).subset fun i hi ↦ by
      simpa [S, dist_zero_right, not_lt] using hi
  refine (Set.Finite.pi' (fun _ : α ↦ hS)).subset fun σ hσ a ↦ ?_
  by_contra ha_not
  have hcard_le : (Finset.univ.erase a).card ≤ d :=
    (Finset.card_erase_lt_of_mem (Finset.mem_univ a)).le
  have hrest_le : (∏ b ∈ Finset.univ.erase a, ‖f (σ b)‖) ≤ B ^ d :=
    (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun b _ ↦ hf_le (σ b))).trans
      (by rw [Finset.prod_const]; exact pow_le_pow_right₀ hB_ge hcard_le)
  have hprod_lt : ‖∏ b : α, f (σ b)‖ < ε := by
    rw [norm_prod, ← Finset.mul_prod_erase Finset.univ (fun b ↦ ‖f (σ b)‖) (Finset.mem_univ a)]
    exact (mul_le_mul_of_nonneg_left hrest_le (norm_nonneg _)).trans_lt
      ((mul_lt_mul_of_pos_right (not_le.mp ha_not) hBd_pos).trans_eq
        (div_mul_cancel₀ ε hBd_pos.ne'))
  simp only [Set.mem_ofPred_eq, dist_zero_right, not_lt] at hσ
  linarith

/-- On any Cayley tree ball $V_n$, whenever $\lambda_i \nu(i) \to 0$ and each boundary sequence
$z_x$ is $p$-adically bounded, `finiteVolumeGibbsWeight` is unconditionally summable over all
countable admissible configurations $\sigma : V_n \to \mathbb{N}$. -/
theorem summable_finiteVolumeGibbsWeight {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {k : ℕ} (hG : IsCayleyTree G k) (x₀ : V) (n : ℕ) {p : ℕ} [Fact p.Prime]
    {lam nu : ℕ → ℚ_[p]} (htend : Tendsto (fun i ↦ lam i * nu i) cofinite (𝓝 0))
    {z : V → ℕ → ℚ_[p]} (hz : ∀ x, BddAbove (Set.range fun i ↦ ‖z x i‖)) :
    Summable (fun σ : AdmissibleBallConfig hG x₀ n ↦
      finiteVolumeGibbsWeight hG x₀ n lam nu z σ.1) := by
  classical
  have hball : Tendsto
      (fun σ : cayleyBallFinset hG x₀ n → ℕ ↦ ∏ x : cayleyBallFinset hG x₀ n, lam (σ x) * nu (σ x))
      cofinite (𝓝 0) :=
    tendsto_prod_cofinite_zero (fun i ↦ lam i * nu i) htend
  let M : V → ℝ := fun x ↦ max 0 (Classical.choose (hz x))
  have hM : ∀ x i, ‖z x i‖ ≤ M x := fun x i ↦
    le_trans ((Classical.choose_spec (hz x)) ⟨i, rfl⟩) (le_max_right _ _)
  have hsphere_bdd : BddAbove (Set.range fun σ : cayleyBallFinset hG x₀ n → ℕ ↦
      ‖∏ x : cayleySphereFinset hG x₀ n,
        z x.1 (σ ⟨x.1, cayleySphereFinset_subset_cayleyBallFinset hG x₀ n x.2⟩)‖) := by
    refine ⟨∏ x : cayleySphereFinset hG x₀ n, M x.1, ?_⟩
    rintro _ ⟨σ, rfl⟩
    dsimp only
    rw [norm_prod]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun x _ ↦ hM x.1 _)
  have hfull : Tendsto
      (fun σ : cayleyBallFinset hG x₀ n → ℕ ↦ finiteVolumeGibbsWeight hG x₀ n lam nu z σ)
      cofinite (𝓝 0) := by
    simpa [finiteVolumeGibbsWeight] using tendsto_mul_bounded_cofinite_zero hball hsphere_bdd
  exact NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    (hfull.comp Subtype.coe_injective.tendsto_cofinite)

/-- Summability of `finiteVolumeGibbsWeight` when $\lambda$ and $z_x$ are $p$-adically bounded and
$\nu$ is a discrete $p$-adic probability measure. -/
theorem summable_finiteVolumeGibbsWeight_of_isPadicProbMeasure
    {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {k : ℕ} (hG : IsCayleyTree G k) (x₀ : V) (n : ℕ) {p : ℕ} [Fact p.Prime]
    {lam : ℕ → ℚ_[p]} (hlam : BddAbove (Set.range fun i ↦ ‖lam i‖))
    {nu : ℕ → ℚ_[p]} (hnu : IsPadicProbMeasure nu)
    {z : V → ℕ → ℚ_[p]} (hz : ∀ x, BddAbove (Set.range fun i ↦ ‖z x i‖)) :
    Summable (fun σ : AdmissibleBallConfig hG x₀ n ↦
      finiteVolumeGibbsWeight hG x₀ n lam nu z σ.1) := by
  have hnu_tend : Tendsto nu cofinite (𝓝 0) :=
    (NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero nu).mp hnu.1
  have htend : Tendsto (fun i ↦ lam i * nu i) cofinite (𝓝 0) := by
    simpa [mul_comm] using tendsto_mul_bounded_cofinite_zero hnu_tend hlam
  exact summable_finiteVolumeGibbsWeight hG x₀ n htend hz

/-- Summability of `finiteVolumeGibbsWeight` when $\lambda \in C_0(\mathbb{N}, \mathbb{Q}_p)$,
$\nu$ is $p$-adically bounded, and $z : V \to C_0(\mathbb{N}, \mathbb{Q}_p)$. -/
theorem summable_finiteVolumeGibbsWeight_of_c0
    {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {k : ℕ} (hG : IsCayleyTree G k) (x₀ : V) (n : ℕ) {p : ℕ} [Fact p.Prime]
    (lam : C₀(ℕ, ℚ_[p])) {nu : ℕ → ℚ_[p]} (hnu : BddAbove (Set.range fun i ↦ ‖nu i‖))
    (z : V → C₀(ℕ, ℚ_[p])) :
    Summable (fun σ : AdmissibleBallConfig hG x₀ n ↦
      finiteVolumeGibbsWeight hG x₀ n lam nu (fun x ↦ z x) σ.1) := by
  have htend : Tendsto (fun i ↦ lam i * nu i) cofinite (𝓝 0) :=
    tendsto_mul_bounded_cofinite_zero lam.tendsto_cofinite hnu
  have hz : ∀ x : V, BddAbove (Set.range fun i ↦ ‖z x i‖) := fun x ↦
    ⟨‖z x‖, by rintro _ ⟨i, rfl⟩; exact ZeroAtInftyContinuousMap.norm_coe_le_norm (z x) i⟩
  exact summable_finiteVolumeGibbsWeight hG x₀ n htend hz

/-- Finite-volume Hard-Core partition function
$Z_n = \sum_{\sigma_n} \prod_{x \in V_n} \lambda_{\sigma_n(x)} \nu(\sigma_n(x))
\prod_{x \in W_n} z_{\sigma_n(x), x}$ summed unconditionally over all countable admissible
configurations $\sigma_n : V_n \to \mathbb{N}$ on the ball $V_n$. -/
noncomputable def finiteVolumePartitionFunction {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {k : ℕ} (hG : IsCayleyTree G k) (x₀ : V) (n : ℕ) {p : ℕ} [Fact p.Prime]
    (lam : ℕ → ℚ_[p]) (nu : ℕ → ℚ_[p]) (z : V → ℕ → ℚ_[p]) : ℚ_[p] :=
  ∑' σ : AdmissibleBallConfig hG x₀ n, finiteVolumeGibbsWeight hG x₀ n lam nu z σ.1

/-- Definitional unfolding of `finiteVolumePartitionFunction`. -/
theorem finiteVolumePartitionFunction_def {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {k : ℕ} (hG : IsCayleyTree G k) (x₀ : V) (n : ℕ) {p : ℕ} [Fact p.Prime]
    (lam : ℕ → ℚ_[p]) (nu : ℕ → ℚ_[p]) (z : V → ℕ → ℚ_[p]) :
    finiteVolumePartitionFunction hG x₀ n lam nu z =
      ∑' σ : AdmissibleBallConfig hG x₀ n, finiteVolumeGibbsWeight hG x₀ n lam nu z σ.1 := by
  rfl

/-- Finite-volume generalized Gibbs distribution $\mu^{(n)}(\sigma_n) = W(\sigma_n) / Z_n$ on
countable admissible configurations $\sigma_n : V_n \to \mathbb{N}$. -/
noncomputable def finiteVolumeGibbsDist {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {k : ℕ} (hG : IsCayleyTree G k) (x₀ : V) (n : ℕ) {p : ℕ} [Fact p.Prime]
    (lam : ℕ → ℚ_[p]) (nu : ℕ → ℚ_[p]) (z : V → ℕ → ℚ_[p])
    (σ : cayleyBallFinset hG x₀ n → ℕ) : ℚ_[p] :=
  finiteVolumeGibbsWeight hG x₀ n lam nu z σ /
    finiteVolumePartitionFunction hG x₀ n lam nu z

/-- Definitional unfolding of `finiteVolumeGibbsDist`. -/
theorem finiteVolumeGibbsDist_def {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {k : ℕ} (hG : IsCayleyTree G k) (x₀ : V) (n : ℕ) {p : ℕ} [Fact p.Prime]
    (lam : ℕ → ℚ_[p]) (nu : ℕ → ℚ_[p]) (z : V → ℕ → ℚ_[p])
    (σ : cayleyBallFinset hG x₀ n → ℕ) :
    finiteVolumeGibbsDist hG x₀ n lam nu z σ =
      finiteVolumeGibbsWeight hG x₀ n lam nu z σ /
        finiteVolumePartitionFunction hG x₀ n lam nu z := by rfl

/-- Whenever $\lambda_i \nu(i) \to 0$ and $z_x$ is $p$-adically bounded, the finite-volume Gibbs
distribution $\mu^{(n)}(\sigma_n)$ is unconditionally summable over all countable admissible ball
configurations $\sigma_n : V_n \to \mathbb{N}$. -/
theorem summable_finiteVolumeGibbsDist {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {k : ℕ} (hG : IsCayleyTree G k) (x₀ : V) (n : ℕ) {p : ℕ} [Fact p.Prime]
    {lam nu : ℕ → ℚ_[p]} (htend : Tendsto (fun i ↦ lam i * nu i) cofinite (𝓝 0))
    {z : V → ℕ → ℚ_[p]} (hz : ∀ x, BddAbove (Set.range fun i ↦ ‖z x i‖)) :
    Summable (fun σ : AdmissibleBallConfig hG x₀ n ↦
      finiteVolumeGibbsDist hG x₀ n lam nu z σ.1) :=
  (summable_finiteVolumeGibbsWeight hG x₀ n htend hz).div_const _

/-- Whenever $\lambda_i \nu(i) \to 0$, $z_x$ is $p$-adically bounded, and the partition function
$Z_n$ is nonzero, the finite-volume Gibbs weights normalized by $Z_n$ sum unconditionally to $1$
over all countable admissible ball configurations $\sigma_n : V_n \to \mathbb{N}$. -/
theorem tsum_finiteVolumeGibbsDist_eq_one {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {k : ℕ} (hG : IsCayleyTree G k) (x₀ : V) (n : ℕ) {p : ℕ} [Fact p.Prime]
    {lam nu : ℕ → ℚ_[p]} (htend : Tendsto (fun i ↦ lam i * nu i) cofinite (𝓝 0))
    {z : V → ℕ → ℚ_[p]} (hz : ∀ x, BddAbove (Set.range fun i ↦ ‖z x i‖))
    (hZ : finiteVolumePartitionFunction hG x₀ n lam nu z ≠ 0) :
    (∑' σ : AdmissibleBallConfig hG x₀ n,
      finiteVolumeGibbsDist hG x₀ n lam nu z σ.1) = 1 := by
  have hsum := (summable_finiteVolumeGibbsWeight hG x₀ n htend hz).hasSum.div_const
    (finiteVolumePartitionFunction hG x₀ n lam nu z)
  simp only [finiteVolumeGibbsDist]
  rw [hsum.tsum_eq, ← finiteVolumePartitionFunction_def]
  exact div_self hZ

/-- Marginal consistency of the family of finite-volume distributions $(\mu^{(n)})_{n \ge 1}$:
every $Z_n \neq 0$, and summing $\mu^{(n+1)}(\sigma)$ over all admissible extensions $\sigma$ of
$\sigma_0$ on $V_{n+1}$ recovers $\mu^{(n)}(\sigma_0)$. -/
def IsConsistentGibbsFamily {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {k : ℕ}
    (hG : IsCayleyTree G k) (x₀ : V) {p : ℕ} [Fact p.Prime]
    (lam nu : ℕ → ℚ_[p]) (z : V → ℕ → ℚ_[p]) : Prop :=
  (∀ n, 1 ≤ n → finiteVolumePartitionFunction hG x₀ n lam nu z ≠ 0) ∧
    (∀ n, 1 ≤ n → ∀ σ₀ : AdmissibleBallConfig hG x₀ n,
      (∑' σ : {σ : AdmissibleBallConfig hG x₀ (n + 1) // restrictBallConfig hG x₀ n σ = σ₀},
        finiteVolumeGibbsDist hG x₀ (n + 1) lam nu z σ.1.1) =
      finiteVolumeGibbsDist hG x₀ n lam nu z σ₀.1)

/-- Definitional unfolding of `IsConsistentGibbsFamily`. -/
theorem isConsistentGibbsFamily_def {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {k : ℕ}
    (hG : IsCayleyTree G k) (x₀ : V) {p : ℕ} [Fact p.Prime]
    (lam nu : ℕ → ℚ_[p]) (z : V → ℕ → ℚ_[p]) :
    IsConsistentGibbsFamily hG x₀ lam nu z ↔
      (∀ n, 1 ≤ n → finiteVolumePartitionFunction hG x₀ n lam nu z ≠ 0) ∧
        (∀ n, 1 ≤ n → ∀ σ₀ : AdmissibleBallConfig hG x₀ n,
          (∑' σ : {σ : AdmissibleBallConfig hG x₀ (n + 1) // restrictBallConfig hG x₀ n σ = σ₀},
            finiteVolumeGibbsDist hG x₀ (n + 1) lam nu z σ.1.1) =
          finiteVolumeGibbsDist hG x₀ n lam nu z σ₀.1) := by rfl

@[grind =]
theorem isConsistentGibbsFamily_iff {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {k : ℕ}
    {hG : IsCayleyTree G k} {x₀ : V} {p : ℕ} [Fact p.Prime]
    {lam nu : ℕ → ℚ_[p]} {z : V → ℕ → ℚ_[p]} :
    IsConsistentGibbsFamily hG x₀ lam nu z ↔
      (∀ n, 1 ≤ n → finiteVolumePartitionFunction hG x₀ n lam nu z ≠ 0) ∧
        (∀ n, 1 ≤ n → ∀ σ₀ : AdmissibleBallConfig hG x₀ n,
          (∑' σ : {σ : AdmissibleBallConfig hG x₀ (n + 1) // restrictBallConfig hG x₀ n σ = σ₀},
            finiteVolumeGibbsDist hG x₀ (n + 1) lam nu z σ.1.1) =
          finiteVolumeGibbsDist hG x₀ n lam nu z σ₀.1) := by rfl

/-- Shifted effective activity sequence $i \mapsto \lambda_{i+1} \nu(i+1)$ in
$C_0(\mathbb{N}, \mathbb{Q}_p)$. -/
noncomputable def effectiveActivity {p : ℕ} [Fact p.Prime] (lam nu : ℕ → ℚ_[p])
    (htend : Tendsto (fun i ↦ lam i * nu i) cofinite (𝓝 0)) : C₀(ℕ, ℚ_[p]) :=
  ZeroAtInftyContinuousMap.mkOfDiscrete (fun i ↦ lam (i + 1) * nu (i + 1))
    (htend.comp Nat.succ_injective.tendsto_cofinite)

@[simp]
theorem effectiveActivity_apply {p : ℕ} [Fact p.Prime] (lam nu : ℕ → ℚ_[p])
    (htend : Tendsto (fun i ↦ lam i * nu i) cofinite (𝓝 0)) (i : ℕ) :
    effectiveActivity lam nu htend i = lam (i + 1) * nu (i + 1) :=
  congrFun (ZeroAtInftyContinuousMap.coe_mkOfDiscrete _ _) i

/-- Shifted effective boundary field $x \mapsto (i \mapsto \lambda_{i+1} \nu(i+1) z_{i+1, x})$ in
$V \to C_0(\mathbb{N}, \mathbb{Q}_p)$. -/
noncomputable def effectiveBoundaryField {V : Type*} {p : ℕ} [Fact p.Prime]
    (lam nu : ℕ → ℚ_[p]) (z : V → ℕ → ℚ_[p])
    (htend : Tendsto (fun i ↦ lam i * nu i) cofinite (𝓝 0))
    (hz : ∀ x, BddAbove (Set.range fun i ↦ ‖z x i‖)) (x : V) : C₀(ℕ, ℚ_[p]) :=
  ZeroAtInftyContinuousMap.mkOfDiscrete (fun i ↦ lam (i + 1) * nu (i + 1) * z x (i + 1))
    (tendsto_mul_bounded_cofinite_zero (htend.comp Nat.succ_injective.tendsto_cofinite)
      (by
        obtain ⟨B, hB⟩ := hz x
        exact ⟨B, by rintro _ ⟨i, rfl⟩; exact hB ⟨i + 1, rfl⟩⟩))

@[simp]
theorem effectiveBoundaryField_apply {V : Type*} {p : ℕ} [Fact p.Prime]
    (lam nu : ℕ → ℚ_[p]) (z : V → ℕ → ℚ_[p])
    (htend : Tendsto (fun i ↦ lam i * nu i) cofinite (𝓝 0))
    (hz : ∀ x, BddAbove (Set.range fun i ↦ ‖z x i‖)) (x : V) (i : ℕ) :
    effectiveBoundaryField lam nu z htend hz x i = lam (i + 1) * nu (i + 1) * z x (i + 1) :=
  congrFun (ZeroAtInftyContinuousMap.coe_mkOfDiscrete _ _) i

/-- Compatibility condition on boundary fields $z : V \to C_0(\mathbb{N}, \mathbb{Q}_p)$ for the
Hard-Core model: for every $x \neq x_0$, every $y \in S(x)$ satisfies $1 + \sum_j z_{j, y} \neq 0$,
and $z_x = \left(\prod_{y \in S(x)} (1 + \sum_j z_{j, y})^{-1}\right) \lambda$. -/
def IsCompatibleBoundaryField {V : Type*} (G : SimpleGraph V) (x₀ : V) {p : ℕ} [Fact p.Prime]
    (lam : C₀(ℕ, ℚ_[p])) (z : V → C₀(ℕ, ℚ_[p])) : Prop :=
  ∀ x : V, x ≠ x₀ →
    (∀ y ∈ directSuccessors G x₀ x, 1 + hcSum (z y) ≠ 0) ∧
      z x = (∏ᶠ y ∈ directSuccessors G x₀ x, (1 + hcSum (z y))⁻¹) • lam

/-- Definitional unfolding of `IsCompatibleBoundaryField`. -/
theorem isCompatibleBoundaryField_def {V : Type*} (G : SimpleGraph V) (x₀ : V) {p : ℕ}
    [Fact p.Prime] (lam : C₀(ℕ, ℚ_[p])) (z : V → C₀(ℕ, ℚ_[p])) :
    IsCompatibleBoundaryField G x₀ lam z ↔
      ∀ x : V, x ≠ x₀ →
        (∀ y ∈ directSuccessors G x₀ x, 1 + hcSum (z y) ≠ 0) ∧
          z x = (∏ᶠ y ∈ directSuccessors G x₀ x, (1 + hcSum (z y))⁻¹) • lam := by rfl

@[grind =]
theorem isCompatibleBoundaryField_iff {V : Type*} {G : SimpleGraph V} {x₀ : V} {p : ℕ}
    [Fact p.Prime] {lam : C₀(ℕ, ℚ_[p])} {z : V → C₀(ℕ, ℚ_[p])} :
    IsCompatibleBoundaryField G x₀ lam z ↔
      ∀ x : V, x ≠ x₀ →
        (∀ y ∈ directSuccessors G x₀ x, 1 + hcSum (z y) ≠ 0) ∧
          z x = (∏ᶠ y ∈ directSuccessors G x₀ x, (1 + hcSum (z y))⁻¹) • lam := by rfl

private lemma tendsto_prod_mul_cofinite_zero {A B : Type*} {p : ℕ} [Fact p.Prime]
    {u : A → ℚ_[p]} {v : B → ℚ_[p]}
    (hu : Tendsto u cofinite (𝓝 0)) (hv : Tendsto v cofinite (𝓝 0)) :
    Tendsto (fun q : A × B ↦ u q.1 * v q.2) cofinite (𝓝 0) := by
  obtain ⟨Mu, hMu⟩ := bddAbove_norm_of_tendsto_cofinite_zero hu
  obtain ⟨Mv, hMv⟩ := bddAbove_norm_of_tendsto_cofinite_zero hv
  let Bu : ℝ := max 1 Mu
  let Bv : ℝ := max 1 Mv
  have hBu : 0 < Bu := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hBv : 0 < Bv := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  rw [Metric.tendsto_nhds]
  intro ε hε
  rw [Filter.eventually_cofinite]
  let Su : Set A := {a : A | ε / Bv ≤ ‖u a‖}
  let Sv : Set B := {b : B | ε / Bu ≤ ‖v b‖}
  have hSu : Su.Finite := by
    have hlim := Filter.eventually_cofinite.mp (Metric.tendsto_nhds.mp hu (ε / Bv) (div_pos hε hBv))
    exact hlim.subset fun a ha ↦ by simpa [Su, dist_zero_right, not_lt] using ha
  have hSv : Sv.Finite := by
    have hlim := Filter.eventually_cofinite.mp (Metric.tendsto_nhds.mp hv (ε / Bu) (div_pos hε hBu))
    exact hlim.subset fun b hb ↦ by simpa [Sv, dist_zero_right, not_lt] using hb
  refine (hSu.prod hSv).subset fun ⟨a, b⟩ hab ↦ ?_
  simp only [Set.mem_ofPred_eq, dist_zero_right, not_lt, norm_mul] at hab
  refine ⟨?_, ?_⟩ <;> by_contra hnot
  · have hua : ‖u a‖ < ε / Bv := not_le.mp hnot
    have hvb : ‖v b‖ ≤ Bv := le_trans (hMv ⟨b, rfl⟩) (le_max_right _ _)
    have hlt : ‖u a‖ * ‖v b‖ < ε :=
      (mul_le_mul_of_nonneg_left hvb (norm_nonneg _)).trans_lt
        ((mul_lt_mul_of_pos_right hua hBv).trans_eq (div_mul_cancel₀ ε hBv.ne'))
    linarith
  · have hvb : ‖v b‖ < ε / Bu := not_le.mp hnot
    have hua : ‖u a‖ ≤ Bu := le_trans (hMu ⟨a, rfl⟩) (le_max_right _ _)
    have hlt : ‖u a‖ * ‖v b‖ < ε :=
      (mul_le_mul_of_nonneg_right hua (norm_nonneg _)).trans_lt
        ((mul_lt_mul_of_pos_left hvb hBu).trans_eq (mul_div_cancel₀ ε hBu.ne'))
    linarith

private lemma tendsto_pi_finset_prod_cofinite_zero {ι : Type*}
    (s : Finset ι) {p : ℕ} [Fact p.Prime] (f : ι → ℕ → ℚ_[p])
    (hf : ∀ i ∈ s, Tendsto (f i) cofinite (𝓝 0)) :
    Tendsto (fun g : s → ℕ ↦ ∏ i : s, f i.1 (g i)) cofinite (𝓝 0) ∧
      (∑' g : s → ℕ, ∏ i : s, f i.1 (g i)) = ∏ i ∈ s, ∑' j : ℕ, f i j := by
  classical
  induction s using Finset.induction with
  | empty =>
    refine ⟨by rw [Filter.cofinite_eq_bot]; exact tendsto_bot, ?_⟩
    have he : ((∅ : Finset ι) → ℕ) ≃ Unit :=
      ⟨fun _ ↦ (), fun _ i ↦ False.elim (Finset.notMem_empty i.1 i.2),
        fun _ ↦ funext fun i ↦ False.elim (Finset.notMem_empty i.1 i.2), fun _ ↦ rfl⟩
    rw [← he.symm.tsum_eq]; simp
  | @insert a s ha ih =>
    have ha_tend : Tendsto (f a) cofinite (𝓝 0) := hf a (Finset.mem_insert_self a s)
    obtain ⟨ih_tend, ih_tsum⟩ := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    let e : (↥(insert a s) → ℕ) ≃ ℕ × (s → ℕ) :=
      { toFun := fun g ↦ (g ⟨a, Finset.mem_insert_self a s⟩,
          fun i ↦ g ⟨i.1, Finset.mem_insert_of_mem i.2⟩)
        invFun := fun q i ↦
          if h : i.1 = a then q.1 else q.2 ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left h⟩
        left_inv := fun g ↦ funext fun ⟨x, hx⟩ ↦ by
          by_cases hxa : x = a
          · subst hxa; simp
          · simp [hxa]
        right_inv := fun ⟨j, g⟩ ↦ Prod.ext (by simp) (funext fun ⟨x, hx⟩ ↦ by
          have hxa : x ≠ a := fun h ↦ ha (h ▸ hx)
          simp [hxa]) }
    have hprod_eq : ∀ g : ↥(insert a s) → ℕ,
        (∏ i : ↥(insert a s), f i.1 (g i)) = f a (e g).1 * ∏ i : s, f i.1 ((e g).2 i) := by
      intro g
      let g' : ι → ℕ := fun x ↦ if hx : x ∈ insert a s then g ⟨x, hx⟩ else 0
      have h1 : (∏ i : ↥(insert a s), f i.1 (g i)) = ∏ x ∈ insert a s, f x (g' x) := by
        rw [← Finset.prod_coe_sort (insert a s) (fun x ↦ f x (g' x))]
        exact Finset.prod_congr rfl fun i _ ↦ by
          dsimp only [g']; rw [dite_eq_left_of_eq_true (eq_true i.2)]
      have h2 : (∏ i : s, f i.1 ((e g).2 i)) = ∏ x ∈ s, f x (g' x) := by
        rw [← Finset.prod_coe_sort s (fun x ↦ f x (g' x))]
        exact Finset.prod_congr rfl fun i _ ↦ by simp [e, g']
      rw [h1, h2, Finset.prod_insert ha]; simp [e, g']
    have htend_prod : Tendsto (fun g : ↥(insert a s) → ℕ ↦ ∏ i : ↥(insert a s), f i.1 (g i))
        cofinite (𝓝 0) := by
      simp_rw [hprod_eq]
      exact (tendsto_prod_mul_cofinite_zero ha_tend ih_tend).comp e.injective.tendsto_cofinite
    refine ⟨htend_prod, ?_⟩
    have hsum_a := NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ha_tend
    have hsum_s := NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ih_tend
    have hsum_pair := NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
      (tendsto_prod_mul_cofinite_zero ha_tend ih_tend)
    have htsum_eq :
        (∑' g : ↥(insert a s) → ℕ, ∏ i : ↥(insert a s), f i.1 (g i)) =
          ∑' q : ℕ × (s → ℕ), f a q.1 * ∏ i : s, f i.1 (q.2 i) := by
      simp_rw [hprod_eq]; exact e.tsum_eq (fun q ↦ f a q.1 * ∏ i : s, f i.1 (q.2 i))
    rw [htsum_eq, ← hsum_a.tsum_mul_tsum hsum_s hsum_pair, ih_tsum, Finset.prod_insert ha]

private lemma cayleyBallFinset_succ {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [G.LocallyFinite] {k : ℕ} (hG : IsCayleyTree G k) (x₀ : V) (n : ℕ) :
    cayleyBallFinset hG x₀ (n + 1) =
      cayleyBallFinset hG x₀ n ∪ cayleySphereFinset hG x₀ (n + 1) := by
  ext v
  simp only [Finset.mem_union, mem_cayleyBallFinset_iff, mem_cayleySphereFinset_iff]
  omega

private lemma disjoint_cayleyBallFinset_cayleySphereFinset_succ {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] {k : ℕ} (hG : IsCayleyTree G k) (x₀ : V) (n : ℕ) :
    Disjoint (cayleyBallFinset hG x₀ n) (cayleySphereFinset hG x₀ (n + 1)) := by
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  rw [mem_cayleyBallFinset_iff] at hv1
  rw [mem_cayleySphereFinset_iff] at hv2
  omega

private lemma prod_cayleyBallFinset_succ {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] {k : ℕ} (hG : IsCayleyTree G k) (x₀ : V) (n : ℕ) {M : Type*}
    [CommMonoid M] (f : V → M) :
    (∏ v : cayleyBallFinset hG x₀ (n + 1), f v.1) =
      (∏ v : cayleyBallFinset hG x₀ n, f v.1) *
        ∏ y : cayleySphereFinset hG x₀ (n + 1), f y.1 := by
  classical
  simp only [Finset.prod_coe_sort]
  rw [cayleyBallFinset_succ,
    Finset.prod_union (disjoint_cayleyBallFinset_cayleySphereFinset_succ hG x₀ n)]

private lemma prod_cayleyBallFinset_sdiff_sphere {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [G.LocallyFinite] {k : ℕ} (hG : IsCayleyTree G k) (x₀ : V) (n : ℕ) {M : Type*}
    [CommMonoid M] (f : V → M) :
    (∏ v : cayleyBallFinset hG x₀ n, f v.1) =
      (∏ v ∈ cayleyBallFinset hG x₀ n \ cayleySphereFinset hG x₀ n, f v) *
        ∏ x : cayleySphereFinset hG x₀ n, f x.1 := by
  simp only [Finset.prod_coe_sort]
  rw [← Finset.prod_sdiff (cayleySphereFinset_subset_cayleyBallFinset hG x₀ n), mul_comm]

private lemma cayleySphereFinset_succ_eq_biUnion {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] {k : ℕ} (hG : IsCayleyTree G k) (x₀ : V) (n : ℕ) :
    cayleySphereFinset hG x₀ (n + 1) =
      @Finset.biUnion _ _ (Classical.decEq V) (cayleySphereFinset hG x₀ n)
        (directSuccessorsFinset G x₀) := by
  classical
  ext y
  simp only [mem_cayleySphereFinset_iff, Finset.mem_biUnion, mem_directSuccessorsFinset_iff]
  constructor
  · intro hy
    obtain ⟨x, ⟨hx, hxy⟩, _⟩ := existsUnique_parent_of_dist_eq_succ hG x₀ hy
    exact ⟨x, hx, mem_directSuccessors_iff.mp hxy⟩
  · rintro ⟨x, hx, _, hdist⟩
    omega

private lemma pairwiseDisjoint_directSuccessorsFinset {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] {k : ℕ} (hG : IsCayleyTree G k) (x₀ : V) (n : ℕ) :
    (cayleySphereFinset hG x₀ n : Set V).PairwiseDisjoint (directSuccessorsFinset G x₀) := by
  intro x₁ hx₁ x₂ hx₂ hne
  rw [Finset.mem_coe, mem_cayleySphereFinset_iff] at hx₁ hx₂
  rw [Function.onFun, Finset.disjoint_left]
  intro y hy₁ hy₂
  rw [mem_directSuccessorsFinset_iff] at hy₁ hy₂
  obtain ⟨_, _, hp_uniq⟩ :=
    existsUnique_parent_of_dist_eq_succ hG x₀ (by omega : G.dist x₀ y = n + 1)
  exact hne ((hp_uniq x₁ ⟨hx₁, mem_directSuccessors_iff.mpr hy₁⟩).trans
    (hp_uniq x₂ ⟨hx₂, mem_directSuccessors_iff.mpr hy₂⟩).symm)

private lemma treeParent_mem_cayleySphereFinset {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] {k : ℕ} (hG : IsCayleyTree G k) {x₀ y : V} {n : ℕ}
    (hy : y ∈ cayleySphereFinset hG x₀ (n + 1)) :
    (isCayleyTree_iff.mp hG).2.1.treeParent x₀ y ∈ cayleySphereFinset hG x₀ n ∧
      y ∈ directSuccessorsFinset G x₀ ((isCayleyTree_iff.mp hG).2.1.treeParent x₀ y) := by
  rw [mem_cayleySphereFinset_iff] at hy
  have hy_ne : y ≠ x₀ := by rintro rfl; simp at hy
  have hTree := (isCayleyTree_iff.mp hG).2.1
  obtain ⟨hadj, hdist⟩ := hTree.isChild_iff_adj_and_dist_eq.mp (hTree.isChild_treeParent hy_ne)
  rw [mem_cayleySphereFinset_iff, mem_directSuccessorsFinset_iff]
  exact ⟨by omega, hadj, hdist⟩

private noncomputable def ballFiberEquivBoundaryFiber {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] {k : ℕ} (hG : IsCayleyTree G k) (x₀ : V) (n : ℕ)
    (σ₀ : AdmissibleBallConfig hG x₀ n) :
    {σ : AdmissibleBallConfig hG x₀ (n + 1) // restrictBallConfig hG x₀ n σ = σ₀} ≃
      {τ : cayleySphereFinset hG x₀ (n + 1) → ℕ //
        ∀ y : cayleySphereFinset hG x₀ (n + 1),
          σ₀.1 ⟨(isCayleyTree_iff.mp hG).2.1.treeParent x₀ y.1,
            cayleySphereFinset_subset_cayleyBallFinset hG x₀ n
              (treeParent_mem_cayleySphereFinset hG y.2).1⟩ * τ y = 0} := by
  classical
  have hTree := (isCayleyTree_iff.mp hG).2.1
  refine
    { toFun := fun σ ↦
        ⟨fun y ↦ σ.1.1 ⟨y.1, cayleySphereFinset_subset_cayleyBallFinset hG x₀ (n + 1) y.2⟩,
          fun y ↦ ?_⟩
      invFun := fun τ ↦
        ⟨⟨fun v ↦ if hv : v.1 ∈ cayleyBallFinset hG x₀ n then σ₀.1 ⟨v.1, hv⟩
            else τ.1 ⟨v.1, mem_cayleySphereFinset_iff.mpr (by
              have := mem_cayleyBallFinset_iff.mp v.2
              have hnot : ¬(G.dist x₀ v.1 ≤ n) := fun h ↦ hv (mem_cayleyBallFinset_iff.mpr h)
              omega)⟩,
          fun u v hadj ↦ ?_⟩,
          Subtype.ext (funext fun x ↦ by
            rw [restrictBallConfig_apply]; dsimp only
            split_ifs with h
            · rfl
            · exact absurd x.2 h)⟩
      left_inv := fun σ ↦ Subtype.ext (Subtype.ext (funext fun v ↦ by
        by_cases hv : v.1 ∈ cayleyBallFinset hG x₀ n
        · simp only [hv, ↓reduceDIte, ← σ.2]; rfl
        · simp only [hv, ↓reduceDIte]))
      right_inv := fun τ ↦ Subtype.ext (funext fun y ↦ by
        have hnot : y.1 ∉ cayleyBallFinset hG x₀ n :=
          Finset.disjoint_right.mp (disjoint_cayleyBallFinset_cayleySphereFinset_succ hG x₀ n) y.2
        simp [hnot]) }
  · have hp := treeParent_mem_cayleySphereFinset hG y.2
    have hadj : G.Adj (hTree.treeParent x₀ y.1) y.1 := (mem_directSuccessorsFinset_iff.mp hp.2).1
    have hp_ball : hTree.treeParent x₀ y.1 ∈ cayleyBall G x₀ (n + 1) :=
      mem_cayleyBall_iff.mpr
        ((mem_cayleyBallFinset_iff.mp
          (cayleySphereFinset_subset_cayleyBallFinset hG x₀ n hp.1)).trans (Nat.le_succ n))
    have hy_ball : y.1 ∈ cayleyBall G x₀ (n + 1) :=
      mem_cayleyBall_iff.mpr
        (mem_cayleyBallFinset_iff.mp (cayleySphereFinset_subset_cayleyBallFinset hG x₀ (n + 1) y.2))
    have hmul := @σ.1.2 ⟨hTree.treeParent x₀ y.1, hp_ball⟩ ⟨y.1, hy_ball⟩ hadj
    have hrest :
        σ.1.1 ⟨hTree.treeParent x₀ y.1,
          mem_cayleyBallFinset_iff.mpr (mem_cayleyBall_iff.mp hp_ball)⟩ =
          σ₀.1 ⟨hTree.treeParent x₀ y.1,
            cayleySphereFinset_subset_cayleyBallFinset hG x₀ n hp.1⟩ :=
      congrFun (congrArg Subtype.val σ.2) ⟨hTree.treeParent x₀ y.1,
        cayleySphereFinset_subset_cayleyBallFinset hG x₀ n hp.1⟩
    simpa [hrest] using hmul
  · have hu_dist := mem_cayleyBall_iff.mp u.2
    have hv_dist := mem_cayleyBall_iff.mp v.2
    by_cases hu : u.1 ∈ cayleyBallFinset hG x₀ n <;> by_cases hv : v.1 ∈ cayleyBallFinset hG x₀ n
    · simp only [hu, hv, ↓reduceDIte]
      exact @σ₀.2 ⟨u.1, mem_cayleyBall_iff.mpr (mem_cayleyBallFinset_iff.mp hu)⟩
        ⟨v.1, mem_cayleyBall_iff.mpr (mem_cayleyBallFinset_iff.mp hv)⟩ hadj
    · have hv_n : ¬(G.dist x₀ v.1 ≤ n) := fun h ↦ hv (mem_cayleyBallFinset_iff.mpr h)
      have hv_eq : G.dist x₀ v.1 = n + 1 := by omega
      have hstep : G.dist x₀ v.1 = G.dist x₀ u.1 + 1 := by
        rcases hTree.dist_eq_dist_add_one_of_adj x₀ hadj with h1 | h2 <;> omega
      have hpar : hTree.treeParent x₀ v.1 = u.1 :=
        hTree.isAncestor_treeParent_of_isChild (hTree.isChild_iff_adj_and_dist_eq.mpr ⟨hadj, hstep⟩)
      simp only [hu, hv, ↓reduceDIte]
      simpa [hpar] using τ.2 ⟨v.1, mem_cayleySphereFinset_iff.mpr hv_eq⟩
    · have hu_n : ¬(G.dist x₀ u.1 ≤ n) := fun h ↦ hu (mem_cayleyBallFinset_iff.mpr h)
      have hu_eq : G.dist x₀ u.1 = n + 1 := by omega
      have hstep : G.dist x₀ u.1 = G.dist x₀ v.1 + 1 := by
        rcases hTree.dist_eq_dist_add_one_of_adj x₀ hadj with h1 | h2 <;> omega
      have hpar : hTree.treeParent x₀ u.1 = v.1 :=
        hTree.isAncestor_treeParent_of_isChild
          (hTree.isChild_iff_adj_and_dist_eq.mpr ⟨hadj.symm, hstep⟩)
      simp only [hu, hv, ↓reduceDIte]
      rw [mul_comm]
      simpa [hpar] using τ.2 ⟨u.1, mem_cayleySphereFinset_iff.mpr hu_eq⟩
    · have hu_n : ¬(G.dist x₀ u.1 ≤ n) := fun h ↦ hu (mem_cayleyBallFinset_iff.mpr h)
      have hv_n : ¬(G.dist x₀ v.1 ≤ n) := fun h ↦ hv (mem_cayleyBallFinset_iff.mpr h)
      rcases hTree.dist_eq_dist_add_one_of_adj x₀ hadj with h1 | h2 <;> omega

private lemma one_add_hcSum_effectiveBoundaryField_eq {V : Type*} {p : ℕ} [Fact p.Prime]
    (lam nu : ℕ → ℚ_[p]) (z : V → ℕ → ℚ_[p])
    (htend : Tendsto (fun i ↦ lam i * nu i) cofinite (𝓝 0))
    (hz : ∀ x, BddAbove (Set.range fun i ↦ ‖z x i‖))
    (h0 : lam 0 * nu 0 = 1) (hz0 : ∀ x, z x 0 = 1) (y : V) :
    (∑' j : ℕ, lam j * nu j * z y j) =
      1 + hcSum (effectiveBoundaryField lam nu z htend hz y) := by
  have hsum : Summable (fun j : ℕ ↦ lam j * nu j * z y j) :=
    NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
      (tendsto_mul_bounded_cofinite_zero htend (hz y))
  rw [hsum.tsum_eq_zero_add, h0, hz0 y, mul_one, hcSum_def]
  congr 1
  exact tsum_congr fun j ↦ (effectiveBoundaryField_apply lam nu z htend hz y j).symm

/-- Fiberwise unconditional sum of finite-volume Hard-Core Gibbs weights over single-step
ball extensions $V_{n+1} \to V_n$. -/
theorem fiber_tsum_finiteVolumeGibbsWeight {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {k : ℕ} (hG : IsCayleyTree G k) (x₀ : V) (n : ℕ) {p : ℕ} [Fact p.Prime]
    (lam nu : ℕ → ℚ_[p]) (z : V → ℕ → ℚ_[p])
    (htend : Tendsto (fun i ↦ lam i * nu i) cofinite (𝓝 0))
    (hz : ∀ x, BddAbove (Set.range fun i ↦ ‖z x i‖))
    (h0 : lam 0 * nu 0 = 1) (hz0 : ∀ x, z x 0 = 1) (σ₀ : AdmissibleBallConfig hG x₀ n) :
    (∑' σ : {σ : AdmissibleBallConfig hG x₀ (n + 1) // restrictBallConfig hG x₀ n σ = σ₀},
        finiteVolumeGibbsWeight hG x₀ (n + 1) lam nu z σ.1.1) =
      (∏ v : cayleyBallFinset hG x₀ n, lam (σ₀.1 v) * nu (σ₀.1 v)) *
        ∏ x : cayleySphereFinset hG x₀ n,
          (if σ₀.1 ⟨x.1, cayleySphereFinset_subset_cayleyBallFinset hG x₀ n x.2⟩ = 0 then
            ∏ y ∈ directSuccessorsFinset G x₀ x.1,
              (1 + hcSum (effectiveBoundaryField lam nu z htend hz y))
          else 1) := by
  classical
  let e := ballFiberEquivBoundaryFiber hG x₀ n σ₀
  let S : Set (cayleySphereFinset hG x₀ (n + 1) → ℕ) :=
    {τ | ∀ y : cayleySphereFinset hG x₀ (n + 1),
      σ₀.1 ⟨(isCayleyTree_iff.mp hG).2.1.treeParent x₀ y.1,
        cayleySphereFinset_subset_cayleyBallFinset hG x₀ n
          (treeParent_mem_cayleySphereFinset hG y.2).1⟩ * τ y = 0}
  have hweight : ∀ τ : ↥S, finiteVolumeGibbsWeight hG x₀ (n + 1) lam nu z (e.symm τ).1.1 =
      (∏ v : cayleyBallFinset hG x₀ n, lam (σ₀.1 v) * nu (σ₀.1 v)) *
        ∏ y : cayleySphereFinset hG x₀ (n + 1), (lam (τ.1 y) * nu (τ.1 y) * z y.1 (τ.1 y)) := by
    intro τ
    rw [finiteVolumeGibbsWeight_def]
    let w : V → ℚ_[p] := fun v ↦
      if hv : v ∈ cayleyBallFinset hG x₀ n then lam (σ₀.1 ⟨v, hv⟩) * nu (σ₀.1 ⟨v, hv⟩)
      else if hy : v ∈ cayleySphereFinset hG x₀ (n + 1) then lam (τ.1 ⟨v, hy⟩) * nu (τ.1 ⟨v, hy⟩)
      else 1
    have hball_eq : (∏ v : cayleyBallFinset hG x₀ (n + 1),
          lam ((e.symm τ).1.1 v) * nu ((e.symm τ).1.1 v)) =
        (∏ v : cayleyBallFinset hG x₀ n, lam (σ₀.1 v) * nu (σ₀.1 v)) *
          (∏ y : cayleySphereFinset hG x₀ (n + 1), lam (τ.1 y) * nu (τ.1 y)) := by
      have hL : (∏ v : cayleyBallFinset hG x₀ (n + 1),
            lam ((e.symm τ).1.1 v) * nu ((e.symm τ).1.1 v)) =
          ∏ v : cayleyBallFinset hG x₀ (n + 1), w v.1 := by
        refine Finset.prod_congr rfl fun v _ ↦ ?_
        by_cases hv : v.1 ∈ cayleyBallFinset hG x₀ n
        · have hval : (e.symm τ).1.1 v = σ₀.1 ⟨v.1, hv⟩ := by
            change (if hv' : v.1 ∈ cayleyBallFinset hG x₀ n then σ₀.1 ⟨v.1, hv'⟩ else _) = _
            simp only [hv, ↓reduceDIte]
          simp only [w, hv, ↓reduceDIte, hval]
        · have hy : v.1 ∈ cayleySphereFinset hG x₀ (n + 1) := by
            have := mem_cayleyBallFinset_iff.mp v.2
            have hnot : ¬(G.dist x₀ v.1 ≤ n) := fun h ↦ hv (mem_cayleyBallFinset_iff.mpr h)
            exact mem_cayleySphereFinset_iff.mpr (by omega)
          have hval : (e.symm τ).1.1 v = τ.1 ⟨v.1, hy⟩ := by
            change (if hv' : v.1 ∈ cayleyBallFinset hG x₀ n then _ else τ.1 ⟨v.1, _⟩) = _
            simp only [hv, ↓reduceDIte]
          simp only [w, hv, hy, ↓reduceDIte, hval]
      have hR1 : (∏ v : cayleyBallFinset hG x₀ n, lam (σ₀.1 v) * nu (σ₀.1 v)) =
          ∏ v : cayleyBallFinset hG x₀ n, w v.1 :=
        Finset.prod_congr rfl fun v _ ↦ by dsimp only [w]; simp only [v.2, ↓reduceDIte]
      have hR2 : (∏ y : cayleySphereFinset hG x₀ (n + 1), lam (τ.1 y) * nu (τ.1 y)) =
          ∏ y : cayleySphereFinset hG x₀ (n + 1), w y.1 := by
        refine Finset.prod_congr rfl fun y _ ↦ ?_
        have hnot : y.1 ∉ cayleyBallFinset hG x₀ n :=
          Finset.disjoint_right.mp (disjoint_cayleyBallFinset_cayleySphereFinset_succ hG x₀ n) y.2
        dsimp only [w]; simp only [hnot, y.2, ↓reduceDIte]
      rw [hL, hR1, hR2, prod_cayleyBallFinset_succ hG x₀ n w]
    have hsphere_eq : (∏ y : cayleySphereFinset hG x₀ (n + 1), z y.1 ((e.symm τ).1.1 ⟨y.1,
          cayleySphereFinset_subset_cayleyBallFinset hG x₀ (n + 1) y.2⟩)) =
        ∏ y : cayleySphereFinset hG x₀ (n + 1), z y.1 (τ.1 y) := by
      refine Finset.prod_congr rfl fun y _ ↦ ?_
      have hnot : y.1 ∉ cayleyBallFinset hG x₀ n :=
        Finset.disjoint_right.mp (disjoint_cayleyBallFinset_cayleySphereFinset_succ hG x₀ n) y.2
      change z y.1 (if hv : y.1 ∈ cayleyBallFinset hG x₀ n then _ else τ.1 ⟨y.1, _⟩) = _
      simp only [hnot, ↓reduceDIte]
    rw [hball_eq, hsphere_eq, mul_assoc, ← Finset.prod_mul_distrib]
  rw [← e.symm.tsum_eq]
  simp_rw [hweight]
  let f : V → ℕ → ℚ_[p] := fun y j ↦
    if hy : y ∈ cayleySphereFinset hG x₀ (n + 1) then
      if σ₀.1 ⟨(isCayleyTree_iff.mp hG).2.1.treeParent x₀ y,
          cayleySphereFinset_subset_cayleyBallFinset hG x₀ n
            (treeParent_mem_cayleySphereFinset hG hy).1⟩ * j = 0 then
        lam j * nu j * z y j
      else 0
    else 0
  have hf_tend : ∀ y ∈ cayleySphereFinset hG x₀ (n + 1), Tendsto (f y) cofinite (𝓝 0) := by
    intro y hy
    have hbase := Metric.tendsto_nhds.mp (tendsto_mul_bounded_cofinite_zero htend (hz y))
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hbase ε hε] with j hj
    dsimp only [f]; simp only [hy, ↓reduceDIte]
    split_ifs
    · exact hj
    · simpa [dist_zero_right] using hε
  obtain ⟨htend_prod, hprod_tsum⟩ :=
    tendsto_pi_finset_prod_cofinite_zero (cayleySphereFinset hG x₀ (n + 1)) f hf_tend
  have h1_fun : ∀ τ : ↥S,
      (∏ y : cayleySphereFinset hG x₀ (n + 1), lam (τ.1 y) * nu (τ.1 y) * z y.1 (τ.1 y)) =
      ∏ y : cayleySphereFinset hG x₀ (n + 1), f y.1 (τ.1 y) := fun τ ↦
    Finset.prod_congr rfl fun y _ ↦ by
      dsimp only [f]; simp only [y.2, τ.2 y, ↓reduceDIte, ↓reduceIte]
  have hsub_tsum :
      (∑' τ : ↥S, ∏ y : cayleySphereFinset hG x₀ (n + 1),
        lam (τ.1 y) * nu (τ.1 y) * z y.1 (τ.1 y)) =
      ∑' τ : cayleySphereFinset hG x₀ (n + 1) → ℕ,
        ∏ y : cayleySphereFinset hG x₀ (n + 1), f y.1 (τ y) := by
    rw [tsum_congr h1_fun]
    exact tsum_subtype_eq_of_support_subset (s := S)
      (f := fun τ : cayleySphereFinset hG x₀ (n + 1) → ℕ ↦
        ∏ y : cayleySphereFinset hG x₀ (n + 1), f y.1 (τ y)) fun τ hτ ↦ by
      by_contra hnot
      simp only [S, Set.mem_ofPred_eq, not_forall] at hnot
      obtain ⟨y, hy⟩ := hnot
      exact hτ (Finset.prod_eq_zero (Finset.mem_univ y) (by
        dsimp only [f]; simp only [y.2, hy, ↓reduceDIte, ↓reduceIte]))
  have hsum_f : Summable (fun τ : ↥S ↦ ∏ y : cayleySphereFinset hG x₀ (n + 1),
      lam (τ.1 y) * nu (τ.1 y) * z y.1 (τ.1 y)) := by
    have hsum_full := (NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
      htend_prod).comp_injective (Subtype.coe_injective (p := (· ∈ S)))
    exact hsum_full.congr fun τ ↦ (h1_fun τ).symm
  have hmul_left := hsum_f.tsum_mul_left
    (∏ v : cayleyBallFinset hG x₀ n, lam (σ₀.1 v) * nu (σ₀.1 v))
  erw [hmul_left, hsub_tsum, hprod_tsum]
  congr 1
  have hR : (∏ x : cayleySphereFinset hG x₀ n,
        (if σ₀.1 ⟨x.1, cayleySphereFinset_subset_cayleyBallFinset hG x₀ n x.2⟩ = 0 then
          ∏ y ∈ directSuccessorsFinset G x₀ x.1,
            (1 + hcSum (effectiveBoundaryField lam nu z htend hz y))
        else 1)) =
      ∏ x ∈ cayleySphereFinset hG x₀ n, ∏ y ∈ directSuccessorsFinset G x₀ x, ∑' j, f y j := by
    rw [← Finset.prod_coe_sort (cayleySphereFinset hG x₀ n)
      (fun x ↦ ∏ y ∈ directSuccessorsFinset G x₀ x, ∑' j, f y j)]
    refine Finset.prod_congr rfl fun x _ ↦ ?_
    have hy_in : ∀ y ∈ directSuccessorsFinset G x₀ x.1,
        y ∈ cayleySphereFinset hG x₀ (n + 1) ∧
          (isCayleyTree_iff.mp hG).2.1.treeParent x₀ y = x.1 := by
      intro y hy
      rw [mem_directSuccessorsFinset_iff] at hy
      have hx_dist := mem_cayleySphereFinset_iff.mp x.2
      have hTree := (isCayleyTree_iff.mp hG).2.1
      exact ⟨mem_cayleySphereFinset_iff.mpr (by omega),
        hTree.isAncestor_treeParent_of_isChild (hTree.isChild_iff_adj_and_dist_eq.mpr hy)⟩
    by_cases hzero : σ₀.1 ⟨x.1, cayleySphereFinset_subset_cayleyBallFinset hG x₀ n x.2⟩ = 0
    · simp only [hzero, ↓reduceIte]
      refine (Finset.prod_congr rfl fun y hy ↦ ?_).symm
      obtain ⟨hy_sp, hpar⟩ := hy_in y hy
      have hfeq : (fun j ↦ f y j) = fun j ↦ lam j * nu j * z y j := by
        ext j; dsimp only [f]
        simp only [hy_sp, hpar, hzero, zero_mul, ↓reduceDIte, ↓reduceIte]
      rw [hfeq]
      exact one_add_hcSum_effectiveBoundaryField_eq lam nu z htend hz h0 hz0 y
    · simp only [hzero, ↓reduceIte]
      symm
      refine Finset.prod_eq_one fun y hy ↦ ?_
      obtain ⟨hy_sp, hpar⟩ := hy_in y hy
      have hite : (fun j ↦ f y j) = fun j ↦ if j = 0 then (1 : ℚ_[p]) else 0 := by
        ext j; dsimp only [f]; simp only [hy_sp, ↓reduceDIte]
        by_cases hj : j = 0
        · subst hj; simp [h0, hz0 y]
        · have hne : σ₀.1 ⟨(isCayleyTree_iff.mp hG).2.1.treeParent x₀ y,
              cayleySphereFinset_subset_cayleyBallFinset hG x₀ n
                (treeParent_mem_cayleySphereFinset hG hy_sp).1⟩ * j ≠ 0 := by
            simpa [hpar] using mul_ne_zero hzero hj
          simp [hj, hne]
      rw [hite, tsum_ite_eq]
  rw [hR, cayleySphereFinset_succ_eq_biUnion,
    Finset.prod_biUnion (pairwiseDisjoint_directSuccessorsFinset hG x₀ n)]

private lemma finprod_inv_one_add_hcSum {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {p : ℕ} [Fact p.Prime] (x₀ x : V) (f : V → C₀(ℕ, ℚ_[p])) :
    (∏ᶠ y ∈ directSuccessors G x₀ x, (1 + hcSum (f y))⁻¹) =
      (∏ y ∈ directSuccessorsFinset G x₀ x, (1 + hcSum (f y)))⁻¹ := by
  have hfin := finite_directSuccessors G x₀ x
  rw [finprod_mem_eq_finite_toFinset_prod _ hfin]
  have hto : hfin.toFinset = directSuccessorsFinset G x₀ x := by
    ext y
    rw [hfin.mem_toFinset, mem_directSuccessors_iff, mem_directSuccessorsFinset_iff]
  rw [hto, Finset.prod_inv_distrib]

private lemma partitionFunction_succ_of_compatible {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {k : ℕ} (hG : IsCayleyTree G k) (x₀ : V) (n : ℕ) (hn : 1 ≤ n) {p : ℕ} [Fact p.Prime]
    (lam nu : ℕ → ℚ_[p]) (z : V → ℕ → ℚ_[p])
    (htend : Tendsto (fun i ↦ lam i * nu i) cofinite (𝓝 0))
    (hz : ∀ x, BddAbove (Set.range fun i ↦ ‖z x i‖))
    (h0 : lam 0 * nu 0 = 1) (hz0 : ∀ x, z x 0 = 1)
    (hcomp : IsCompatibleBoundaryField G x₀ (effectiveActivity lam nu htend)
      (effectiveBoundaryField lam nu z htend hz)) :
    (∀ σ₀ : AdmissibleBallConfig hG x₀ n,
      (∑' σ : {σ : AdmissibleBallConfig hG x₀ (n + 1) // restrictBallConfig hG x₀ n σ = σ₀},
          finiteVolumeGibbsWeight hG x₀ (n + 1) lam nu z σ.1.1) =
        (∏ x : cayleySphereFinset hG x₀ n,
          ∏ y ∈ directSuccessorsFinset G x₀ x.1,
            (1 + hcSum (effectiveBoundaryField lam nu z htend hz y))) *
          finiteVolumeGibbsWeight hG x₀ n lam nu z σ₀.1) ∧
    finiteVolumePartitionFunction hG x₀ (n + 1) lam nu z =
      (∏ x : cayleySphereFinset hG x₀ n,
        ∏ y ∈ directSuccessorsFinset G x₀ x.1,
          (1 + hcSum (effectiveBoundaryField lam nu z htend hz y))) *
        finiteVolumePartitionFunction hG x₀ n lam nu z := by
  classical
  let P : V → ℚ_[p] := fun x ↦
    ∏ y ∈ directSuccessorsFinset G x₀ x, (1 + hcSum (effectiveBoundaryField lam nu z htend hz y))
  have hfib : ∀ σ₀ : AdmissibleBallConfig hG x₀ n,
      (∑' σ : {σ : AdmissibleBallConfig hG x₀ (n + 1) // restrictBallConfig hG x₀ n σ = σ₀},
          finiteVolumeGibbsWeight hG x₀ (n + 1) lam nu z σ.1.1) =
        (∏ x : cayleySphereFinset hG x₀ n, P x.1) *
          finiteVolumeGibbsWeight hG x₀ n lam nu z σ₀.1 := by
    intro σ₀
    rw [fiber_tsum_finiteVolumeGibbsWeight hG x₀ n lam nu z htend hz h0 hz0 σ₀,
      finiteVolumeGibbsWeight_def]
    let a_ext : V → ℚ_[p] := fun v ↦
      if hv : v ∈ cayleyBallFinset hG x₀ n then lam (σ₀.1 ⟨v, hv⟩) * nu (σ₀.1 ⟨v, hv⟩) else 1
    have hball_coe : (∏ v : cayleyBallFinset hG x₀ n, lam (σ₀.1 v) * nu (σ₀.1 v)) =
        ∏ v : cayleyBallFinset hG x₀ n, a_ext v.1 :=
      Finset.prod_congr rfl fun v _ ↦ by
        dsimp only [a_ext]; simp only [v.2, ↓reduceDIte]
    have hsphere_coe : (∏ x : cayleySphereFinset hG x₀ n,
          a_ext x.1 * (if σ₀.1 ⟨x.1, cayleySphereFinset_subset_cayleyBallFinset hG x₀ n x.2⟩ = 0
            then P x.1 else 1)) =
        ∏ x : cayleySphereFinset hG x₀ n,
          P x.1 * (a_ext x.1 *
            z x.1 (σ₀.1 ⟨x.1, cayleySphereFinset_subset_cayleyBallFinset hG x₀ n x.2⟩)) := by
      refine Finset.prod_congr rfl fun x _ ↦ ?_
      have hx_mem := cayleySphereFinset_subset_cayleyBallFinset hG x₀ n x.2
      have ha_eq : a_ext x.1 = lam (σ₀.1 ⟨x.1, hx_mem⟩) * nu (σ₀.1 ⟨x.1, hx_mem⟩) := by
        dsimp only [a_ext]; simp only [hx_mem, ↓reduceDIte]
      rw [ha_eq]
      set s := σ₀.1 ⟨x.1, hx_mem⟩
      rcases Nat.eq_zero_or_pos s with hs0 | hs_pos
      · simp [hs0, h0, hz0 x.1]
      · obtain ⟨i, hi⟩ : ∃ i, s = i + 1 := ⟨s - 1, (Nat.sub_add_cancel hs_pos).symm⟩
        rw [hi]
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, mul_one]
        have hx_ne : x.1 ≠ x₀ := fun heq ↦ by
          have hd := mem_cayleySphereFinset_iff.mp x.2
          rw [heq, SimpleGraph.dist_self] at hd; omega
        have hcoord := congrFun (congrArg DFunLike.coe (hcomp x.1 hx_ne).2) i
        simp only [effectiveBoundaryField_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
          effectiveActivity_apply, finprod_inv_one_add_hcSum] at hcoord
        have hP_ne : P x.1 ≠ 0 := Finset.prod_ne_zero_iff.mpr fun y hy ↦
          (hcomp x.1 hx_ne).1 y
            (mem_directSuccessors_iff.mpr (mem_directSuccessorsFinset_iff.mp hy))
        calc lam (i + 1) * nu (i + 1) = P x.1 * ((P x.1)⁻¹ * (lam (i + 1) * nu (i + 1))) := by
              rw [← mul_assoc, mul_inv_cancel₀ hP_ne, one_mul]
          _ = P x.1 * (lam (i + 1) * nu (i + 1) * z x.1 (i + 1)) := by rw [← hcoord]
    have hsdiff :
        (∏ v ∈ cayleyBallFinset hG x₀ n \ cayleySphereFinset hG x₀ n, a_ext v) *
          (∏ x : cayleySphereFinset hG x₀ n, a_ext x.1) =
        ∏ v : cayleyBallFinset hG x₀ n, lam (σ₀.1 v) * nu (σ₀.1 v) := by
      rw [← prod_cayleyBallFinset_sdiff_sphere hG x₀ n a_ext, ← hball_coe]
    rw [hball_coe, prod_cayleyBallFinset_sdiff_sphere hG x₀ n a_ext, mul_assoc,
      ← Finset.prod_mul_distrib, hsphere_coe, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    calc _ = (∏ x : cayleySphereFinset hG x₀ n, P x.1) *
            (((∏ v ∈ cayleyBallFinset hG x₀ n \ cayleySphereFinset hG x₀ n, a_ext v) *
                ∏ x : cayleySphereFinset hG x₀ n, a_ext x.1) *
              ∏ x : cayleySphereFinset hG x₀ n,
                z x.1 (σ₀.1 ⟨x.1, cayleySphereFinset_subset_cayleyBallFinset hG x₀ n x.2⟩)) := by
          ring
      _ = _ := by rw [hsdiff]
  refine ⟨hfib, ?_⟩
  have hsum_succ := summable_finiteVolumeGibbsWeight hG x₀ (n + 1) htend hz
  have hZ_eq : finiteVolumePartitionFunction hG x₀ (n + 1) lam nu z =
      ∑' σ₀ : AdmissibleBallConfig hG x₀ n,
        ∑' σ : {σ : AdmissibleBallConfig hG x₀ (n + 1) // restrictBallConfig hG x₀ n σ = σ₀},
          finiteVolumeGibbsWeight hG x₀ (n + 1) lam nu z σ.1.1 := by
    rw [finiteVolumePartitionFunction_def,
      ← (Equiv.sigmaFiberEquiv (restrictBallConfig hG x₀ n)).tsum_eq
        (fun σ ↦ finiteVolumeGibbsWeight hG x₀ (n + 1) lam nu z σ.1)]
    simp only [Equiv.sigmaFiberEquiv_apply]
    exact (hsum_succ.comp_injective
      (Equiv.sigmaFiberEquiv (restrictBallConfig hG x₀ n)).injective).tsum_sigma'
      (fun _ ↦ hsum_succ.comp_injective Subtype.coe_injective)
  rw [hZ_eq]
  simp_rw [hfib]
  rw [(summable_finiteVolumeGibbsWeight hG x₀ n htend hz).tsum_mul_left,
    ← finiteVolumePartitionFunction_def]

private noncomputable def singleSphereBallConfig {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {k : ℕ} (hG : IsCayleyTree G k) (x₀ : V) (n : ℕ) (x : V) (val : ℕ) :
    AdmissibleBallConfig hG x₀ n :=
  ⟨fun v ↦ @ite ℕ (v.1 = x) (Classical.propDecidable _) val 0, fun u v hadj ↦ by
    classical
    by_cases hu : u.1 = x
    · have hv : v.1 ≠ x := fun h ↦ hadj.ne (hu.trans h.symm)
      simp [hu, hv]
    · simp [hu]⟩

private lemma finiteVolumeGibbsWeight_single_sphere {V : Type*} {G : SimpleGraph V}
    [G.LocallyFinite] {k : ℕ} (hG : IsCayleyTree G k) (x₀ : V) (n : ℕ) {p : ℕ} [Fact p.Prime]
    (lam nu : ℕ → ℚ_[p]) (z : V → ℕ → ℚ_[p]) (h0 : lam 0 * nu 0 = 1) (hz0 : ∀ x, z x 0 = 1)
    {x : V} (hx : x ∈ cayleySphereFinset hG x₀ n) (i : ℕ) :
    (∏ v : cayleyBallFinset hG x₀ n,
        lam ((singleSphereBallConfig hG x₀ n x (i + 1)).1 v) *
          nu ((singleSphereBallConfig hG x₀ n x (i + 1)).1 v)) =
      lam (i + 1) * nu (i + 1) ∧
    finiteVolumeGibbsWeight hG x₀ n lam nu z (singleSphereBallConfig hG x₀ n x (i + 1)).1 =
      (lam (i + 1) * nu (i + 1)) * z x (i + 1) := by
  have hx_ball := cayleySphereFinset_subset_cayleyBallFinset hG x₀ n hx
  have hball : (∏ v : cayleyBallFinset hG x₀ n,
        lam ((singleSphereBallConfig hG x₀ n x (i + 1)).1 v) *
          nu ((singleSphereBallConfig hG x₀ n x (i + 1)).1 v)) = lam (i + 1) * nu (i + 1) := by
    rw [Finset.prod_eq_single ⟨x, hx_ball⟩]
    · simp [singleSphereBallConfig]
    · intro v _ hv
      have hvx : v.1 ≠ x := fun h ↦ hv (Subtype.ext h)
      simp [singleSphereBallConfig, hvx, h0]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  have hsphere : (∏ w : cayleySphereFinset hG x₀ n,
      z w.1 ((singleSphereBallConfig hG x₀ n x (i + 1)).1
        ⟨w.1, cayleySphereFinset_subset_cayleyBallFinset hG x₀ n w.2⟩)) = z x (i + 1) := by
    rw [Finset.prod_eq_single ⟨x, hx⟩]
    · simp [singleSphereBallConfig]
    · intro w _ hw
      have hwx : w.1 ≠ x := fun h ↦ hw (Subtype.ext h)
      simp [singleSphereBallConfig, hwx, hz0 w.1]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  exact ⟨hball, by rw [finiteVolumeGibbsWeight_def, hball, hsphere]⟩

/-- Marginal consistency equivalence (eq. (4.1) ↔ eq. (4.3)): under the vacuum
normalization $\lambda_0 \nu(0) = 1$, $z_{0, x} = 1$, and $Z_1 \neq 0$, the finite-volume Hard-Core
Gibbs distributions $(\mu^{(n)})_{n \ge 1}$ are marginally consistent if and only if the shifted
effective boundary field satisfies the tree-compatibility equation `IsCompatibleBoundaryField`. -/
theorem isConsistentGibbsFamily_iff_isCompatibleBoundaryField
    {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {k : ℕ}
    (hG : IsCayleyTree G k) (x₀ : V) {p : ℕ} [Fact p.Prime]
    (lam nu : ℕ → ℚ_[p]) (z : V → ℕ → ℚ_[p])
    (htend : Tendsto (fun i ↦ lam i * nu i) cofinite (𝓝 0))
    (hz : ∀ x, BddAbove (Set.range fun i ↦ ‖z x i‖))
    (h0 : lam 0 * nu 0 = 1) (hz0 : ∀ x, z x 0 = 1)
    (hZ1 : finiteVolumePartitionFunction hG x₀ 1 lam nu z ≠ 0) :
    IsConsistentGibbsFamily hG x₀ lam nu z ↔
      IsCompatibleBoundaryField G x₀ (effectiveActivity lam nu htend)
        (effectiveBoundaryField lam nu z htend hz) := by
  classical
  let P : V → ℚ_[p] := fun x ↦
    ∏ y ∈ directSuccessorsFinset G x₀ x,
      (1 + hcSum (effectiveBoundaryField lam nu z htend hz y))
  have hsp_ne : ∀ {n : ℕ}, 1 ≤ n → ∀ x ∈ cayleySphereFinset hG x₀ n, x ≠ x₀ := by
    intro n hn x hx heq
    have hd := mem_cayleySphereFinset_iff.mp hx
    rw [heq, SimpleGraph.dist_self] at hd; omega
  constructor
  · rintro ⟨hZn, hcons⟩ x hx
    let n : ℕ := G.dist x₀ x
    have hn : 1 ≤ n := by
      by_contra hlt
      exact hx ((isCayleyTree_iff.mp hG).2.1.connected.dist_eq_zero_iff.mp (by omega)).symm
    have hZ_n := hZn n hn
    have hZ_succ := hZn (n + 1) (by omega)
    let σ_zero : AdmissibleBallConfig hG x₀ n := ⟨fun _ ↦ 0, fun _ _ _ ↦ by simp⟩
    have hcons_zero := hcons n hn σ_zero
    simp only [finiteVolumeGibbsDist, tsum_div_const] at hcons_zero
    have hfib_zero := fiber_tsum_finiteVolumeGibbsWeight hG x₀ n lam nu z htend hz h0 hz0 σ_zero
    have hw_zero : finiteVolumeGibbsWeight hG x₀ n lam nu z σ_zero.1 = 1 := by
      simp [finiteVolumeGibbsWeight, σ_zero, h0, hz0]
    have hball_zero :
        (∏ v : cayleyBallFinset hG x₀ n, lam (σ_zero.1 v) * nu (σ_zero.1 v)) = 1 := by
      simp [σ_zero, h0]
    have hsphere_zero : (∏ w : cayleySphereFinset hG x₀ n,
        (if σ_zero.1 ⟨w.1, cayleySphereFinset_subset_cayleyBallFinset hG x₀ n w.2⟩ = 0 then P w.1
         else 1)) = ∏ w : cayleySphereFinset hG x₀ n, P w.1 :=
      Finset.prod_congr rfl fun w _ ↦ by simp [σ_zero]
    rw [hball_zero, one_mul] at hfib_zero
    change _ = ∏ w : cayleySphereFinset hG x₀ n, _ at hfib_zero
    rw [hsphere_zero] at hfib_zero
    rw [hfib_zero, hw_zero, one_div, div_eq_iff hZ_succ] at hcons_zero
    have hx_mem_sp : x ∈ cayleySphereFinset hG x₀ n := mem_cayleySphereFinset_iff.mpr rfl
    have hprod_P_ne : (∏ w : cayleySphereFinset hG x₀ n, P w.1) ≠ 0 :=
      hcons_zero ▸ mul_ne_zero (inv_ne_zero hZ_n) hZ_succ
    have hprod_split : (∏ w : cayleySphereFinset hG x₀ n, P w.1) =
        P x * ∏ w ∈ (cayleySphereFinset hG x₀ n).erase x, P w := by
      rw [Finset.prod_coe_sort (cayleySphereFinset hG x₀ n) P]
      exact (Finset.mul_prod_erase (cayleySphereFinset hG x₀ n) P hx_mem_sp).symm
    have hPx_ne : P x ≠ 0 := left_ne_zero_of_mul (hprod_split ▸ hprod_P_ne)
    have herase_ne : (∏ w ∈ (cayleySphereFinset hG x₀ n).erase x, P w) ≠ 0 :=
      right_ne_zero_of_mul (hprod_split ▸ hprod_P_ne)
    refine ⟨fun y hy ↦ (Finset.prod_ne_zero_iff.mp hPx_ne) y
      (mem_directSuccessorsFinset_iff.mpr (mem_directSuccessors_iff.mp hy)), ?_⟩
    ext i
    simp only [effectiveBoundaryField_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      effectiveActivity_apply, finprod_inv_one_add_hcSum]
    let σ_i := singleSphereBallConfig hG x₀ n x (i + 1)
    have hcons_i := hcons n hn σ_i
    simp only [finiteVolumeGibbsDist, tsum_div_const] at hcons_i
    rw [div_eq_div_iff hZ_succ hZ_n] at hcons_i
    obtain ⟨hball_i, hR_i⟩ :=
      finiteVolumeGibbsWeight_single_sphere hG x₀ n lam nu z h0 hz0 hx_mem_sp i
    have hsphere_i :
        (∏ w : cayleySphereFinset hG x₀ n,
          if σ_i.1 ⟨w.1, cayleySphereFinset_subset_cayleyBallFinset hG x₀ n w.2⟩ = 0 then P w.1
          else 1) = ∏ w ∈ (cayleySphereFinset hG x₀ n).erase x, P w := by
      have hcoe_eq :
          (∏ w : cayleySphereFinset hG x₀ n,
            if σ_i.1 ⟨w.1, cayleySphereFinset_subset_cayleyBallFinset hG x₀ n w.2⟩ = 0 then P w.1
            else 1) = ∏ w ∈ cayleySphereFinset hG x₀ n, if w = x then 1 else P w := by
        rw [← Finset.prod_coe_sort (cayleySphereFinset hG x₀ n) (fun w ↦ if w = x then 1 else P w)]
        exact Finset.prod_congr rfl fun w _ ↦ by
          by_cases hwx : w.1 = x <;> simp [σ_i, singleSphereBallConfig, hwx]
      rw [hcoe_eq, ← Finset.mul_prod_erase (cayleySphereFinset hG x₀ n) _ hx_mem_sp]
      simp only [↓reduceIte, one_mul]
      exact Finset.prod_congr rfl fun w hw ↦ by simp [(Finset.mem_erase.mp hw).1]
    have hL_i :
        (∑' σ : {σ : AdmissibleBallConfig hG x₀ (n + 1) // restrictBallConfig hG x₀ n σ = σ_i},
          finiteVolumeGibbsWeight hG x₀ (n + 1) lam nu z σ.1.1) =
        (lam (i + 1) * nu (i + 1)) * ∏ w ∈ (cayleySphereFinset hG x₀ n).erase x, P w := by
      rw [fiber_tsum_finiteVolumeGibbsWeight hG x₀ n lam nu z htend hz h0 hz0 σ_i,
        hball_i, hsphere_i]
    have hZ_succ_eq : finiteVolumePartitionFunction hG x₀ (n + 1) lam nu z =
        finiteVolumePartitionFunction hG x₀ n lam nu z *
          ∏ w : cayleySphereFinset hG x₀ n, P w.1 := by
      rw [hcons_zero, ← mul_assoc, mul_inv_cancel₀ hZ_n, one_mul]
    rw [hL_i, hR_i, hZ_succ_eq] at hcons_i
    have hZ_cancel :
        lam (i + 1) * nu (i + 1) * ∏ w ∈ (cayleySphereFinset hG x₀ n).erase x, P w =
        lam (i + 1) * nu (i + 1) * z x (i + 1) * ∏ w : cayleySphereFinset hG x₀ n, P w.1 :=
      mul_right_cancel₀ hZ_n (by rw [hcons_i]; ring)
    rw [hprod_split] at hZ_cancel
    have hkey : lam (i + 1) * nu (i + 1) = P x * (lam (i + 1) * nu (i + 1) * z x (i + 1)) :=
      mul_right_cancel₀ herase_ne (by rw [hZ_cancel]; ring)
    calc lam (i + 1) * nu (i + 1) * z x (i + 1)
        = (P x)⁻¹ * (P x * (lam (i + 1) * nu (i + 1) * z x (i + 1))) := by
          rw [← mul_assoc, inv_mul_cancel₀ hPx_ne, one_mul]
      _ = (P x)⁻¹ * (lam (i + 1) * nu (i + 1)) := by rw [← hkey]
  · intro hcomp
    have hP_ne : ∀ x ≠ x₀, P x ≠ 0 := fun x hx ↦
      Finset.prod_ne_zero_iff.mpr fun y hy ↦
        (hcomp x hx).1 y (mem_directSuccessors_iff.mpr (mem_directSuccessorsFinset_iff.mp hy))
    have hZn : ∀ n, 1 ≤ n → finiteVolumePartitionFunction hG x₀ n lam nu z ≠ 0 := by
      intro n hn
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel hn).symm⟩
      induction m with
      | zero => exact hZ1
      | succ m ih =>
        rw [(partitionFunction_succ_of_compatible hG x₀ (m + 1) (by omega) lam nu z
          htend hz h0 hz0 hcomp).2]
        exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun w _ ↦
          hP_ne w.1 (hsp_ne (by omega) w.1 w.2)) (ih (by omega))
    refine ⟨hZn, fun n hn σ₀ ↦ ?_⟩
    obtain ⟨hfib, hZ_step⟩ :=
      partitionFunction_succ_of_compatible hG x₀ n hn lam nu z htend hz h0 hz0 hcomp
    have hprod_ne : (∏ x : cayleySphereFinset hG x₀ n, P x.1) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun w _ ↦ hP_ne w.1 (hsp_ne hn w.1 w.2)
    simp only [finiteVolumeGibbsDist, tsum_div_const]
    rw [hfib σ₀, hZ_step]
    exact mul_div_mul_left _ _ hprod_ne

/-- Recovering the effective boundary field from finite-volume Gibbs ratios: for any $x \in V$
at distance $n = d(x_0, x)$ with $Z_n \neq 0$, the ratio of $\mu^{(n)}$ at the single-site
excitation $\sigma(v) = (i+1)\mathbf{1}_{v=x}$ to the vacuum configuration $\sigma \equiv 0$
equals `effectiveBoundaryField lam nu z htend hz x i`. -/
theorem finiteVolumeGibbsDist_ratio_eq_effectiveBoundaryField
    {V : Type*} [DecidableEq V] {G : SimpleGraph V} [G.LocallyFinite] {k : ℕ}
    (hG : IsCayleyTree G k) (x₀ : V) {p : ℕ} [Fact p.Prime]
    (lam nu : ℕ → ℚ_[p]) (z : V → ℕ → ℚ_[p])
    (htend : Tendsto (fun i ↦ lam i * nu i) cofinite (𝓝 0))
    (hz : ∀ x, BddAbove (Set.range fun i ↦ ‖z x i‖))
    (h0 : lam 0 * nu 0 = 1) (hz0 : ∀ x, z x 0 = 1)
    {x : V} (i : ℕ)
    (hZn : finiteVolumePartitionFunction hG x₀ (G.dist x₀ x) lam nu z ≠ 0) :
    finiteVolumeGibbsDist hG x₀ (G.dist x₀ x) lam nu z
        (fun v : cayleyBallFinset hG x₀ (G.dist x₀ x) ↦ if v.1 = x then i + 1 else 0) /
      finiteVolumeGibbsDist hG x₀ (G.dist x₀ x) lam nu z (fun _ ↦ 0) =
      effectiveBoundaryField lam nu z htend hz x i := by
  let n : ℕ := G.dist x₀ x
  have hx_sp : x ∈ cayleySphereFinset hG x₀ n := mem_cayleySphereFinset_iff.mpr rfl
  have hsingle := (finiteVolumeGibbsWeight_single_sphere hG x₀ n lam nu z h0 hz0 hx_sp i).2
  have hsingle_eq : (singleSphereBallConfig hG x₀ n x (i + 1)).1 =
      fun v : cayleyBallFinset hG x₀ n ↦ if v.1 = x then i + 1 else 0 := by
    ext v
    by_cases hv : v.1 = x <;> simp [singleSphereBallConfig, hv]
  have hw0 : finiteVolumeGibbsWeight hG x₀ n lam nu z (fun _ ↦ 0) = 1 := by
    simp [finiteVolumeGibbsWeight_def, h0, hz0]
  rw [finiteVolumeGibbsDist, finiteVolumeGibbsDist, ← hsingle_eq, hsingle, hw0,
    effectiveBoundaryField_apply]
  field_simp [hZn]

/-- Injectivity of finite-volume Gibbs distributions onto the effective boundary field: if two
boundary fields $z_1, z_2$ share vacuum normalization $z_{0, x} = 1$, non-vanishing partition
functions $Z_n \neq 0$ for $n \ge 1$, and identical finite-volume Gibbs distributions $\mu^{(n)}$
for all $n \ge 1$, then their shifted effective boundary fields agree on $V \setminus \{x_0\}$. -/
theorem effectiveBoundaryField_eq_of_finiteVolumeGibbsDist_eq
    {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] {k : ℕ}
    (hG : IsCayleyTree G k) (x₀ : V) {p : ℕ} [Fact p.Prime]
    (lam nu : ℕ → ℚ_[p]) (z₁ z₂ : V → ℕ → ℚ_[p])
    (htend : Tendsto (fun i ↦ lam i * nu i) cofinite (𝓝 0))
    (hz₁ : ∀ x, BddAbove (Set.range fun i ↦ ‖z₁ x i‖))
    (hz₂ : ∀ x, BddAbove (Set.range fun i ↦ ‖z₂ x i‖))
    (h0 : lam 0 * nu 0 = 1) (hz0₁ : ∀ x, z₁ x 0 = 1) (hz0₂ : ∀ x, z₂ x 0 = 1)
    (hZn₁ : ∀ n, 1 ≤ n → finiteVolumePartitionFunction hG x₀ n lam nu z₁ ≠ 0)
    (hZn₂ : ∀ n, 1 ≤ n → finiteVolumePartitionFunction hG x₀ n lam nu z₂ ≠ 0)
    (hdist : ∀ n, 1 ≤ n → ∀ σ : AdmissibleBallConfig hG x₀ n,
      finiteVolumeGibbsDist hG x₀ n lam nu z₁ σ.1 =
        finiteVolumeGibbsDist hG x₀ n lam nu z₂ σ.1) :
    ∀ x ≠ x₀,
      effectiveBoundaryField lam nu z₁ htend hz₁ x =
        effectiveBoundaryField lam nu z₂ htend hz₂ x := by
  classical
  intro x hx
  let n : ℕ := G.dist x₀ x
  have hn : 1 ≤ n := by
    by_contra hlt
    exact hx ((isCayleyTree_iff.mp hG).2.1.connected.dist_eq_zero_iff.mp (by omega)).symm
  ext i
  let σ₀ : AdmissibleBallConfig hG x₀ n := ⟨fun _ ↦ 0, fun _ _ _ ↦ by simp⟩
  let σᵢ : AdmissibleBallConfig hG x₀ n :=
    ⟨fun v ↦ if v.1 = x then i + 1 else 0, fun u v hadj ↦ by
      by_cases hu : u.1 = x
      · have hv_ne : v.1 ≠ x := fun h ↦ hadj.ne (hu.trans h.symm)
        simp [hu, hv_ne]
      · simp [hu]⟩
  rw [← finiteVolumeGibbsDist_ratio_eq_effectiveBoundaryField hG x₀ lam nu z₁ htend hz₁ h0 hz0₁
      i (hZn₁ n hn),
    ← finiteVolumeGibbsDist_ratio_eq_effectiveBoundaryField hG x₀ lam nu z₂ htend hz₂ h0 hz0₂
      i (hZn₂ n hn)]
  exact congrArg₂ (· / ·) (hdist n hn σᵢ) (hdist n hn σ₀)

/-- Non-vacuity witness for `IsConsistentGibbsFamily` and `IsCompatibleBoundaryField` on the
Cayley tree of order $2$ (`SimpleGraph.involutionCayleyTree (Fin 3)`, root `1`) for any prime
$p$: using the geometric $p$-adic probability measure $\nu(i) = (1 - p) p^i$, there exist
non-zero $\lambda$ and translation-invariant boundary field $z$ with $\lambda_0 \nu(0) = 1$,
$z_{0, x} = 1$, non-zero effective activity and boundary field, non-zero partition function
$Z_1 = (1 + p)^2 (1 + 2p)$, `IsCompatibleBoundaryField`, and `IsConsistentGibbsFamily`. -/
theorem exists_consistent_finiteVolumeGibbs_involutionCayleyTree_two (p : ℕ) [hp : Fact p.Prime] :
    ∃ (lam : ℕ → ℚ_[p]) (z : Group.InvolutionFreeProduct (Fin 3) → ℕ → ℚ_[p]),
      let nu : ℕ → ℚ_[p] := fun i ↦ (1 - (p : ℚ_[p])) * (p : ℚ_[p]) ^ i
      IsPadicProbMeasure nu ∧
      (∃ htend : Tendsto (fun i ↦ lam i * nu i) cofinite (𝓝 0),
        ∃ hz : ∀ x, BddAbove (Set.range fun i ↦ ‖z x i‖),
          lam 0 * nu 0 = 1 ∧ (∀ x, z x 0 = 1) ∧
          effectiveActivity lam nu htend ≠ 0 ∧
          (∀ x, effectiveBoundaryField lam nu z htend hz x ≠ 0) ∧
          finiteVolumePartitionFunction (isCayleyTree_involutionCayleyTree (k := 2) (by decide))
            1 1 lam nu z ≠ 0 ∧
          IsCompatibleBoundaryField (SimpleGraph.involutionCayleyTree (Fin 3)) 1
            (effectiveActivity lam nu htend) (effectiveBoundaryField lam nu z htend hz) ∧
          IsConsistentGibbsFamily (isCayleyTree_involutionCayleyTree (k := 2) (by decide)) 1
            lam nu z) := by
  let G := SimpleGraph.involutionCayleyTree (Fin 3)
  have hG : IsCayleyTree G 2 := isCayleyTree_involutionCayleyTree (k := 2) (by decide)
  have hTree := (isCayleyTree_iff.mp hG).2.1
  let x₀ : Group.InvolutionFreeProduct (Fin 3) := 1
  let nu : ℕ → ℚ_[p] := fun i ↦ (1 - (p : ℚ_[p])) * (p : ℚ_[p]) ^ i
  have hp_lt : ‖(p : ℚ_[p])‖ < 1 := by
    rw [Padic.norm_p]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
  have hp_ne : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have h1mp_ne : 1 - (p : ℚ_[p]) ≠ 0 := fun h ↦ by
    have : ‖(p : ℚ_[p])‖ = 1 := by rw [(sub_eq_zero.mp h).symm, norm_one]
    linarith
  have h1pp_ne : 1 + (p : ℚ_[p]) ≠ 0 := fun h ↦ by
    have : ‖(p : ℚ_[p])‖ = 1 := by rw [eq_neg_of_add_eq_zero_right h, norm_neg, norm_one]
    linarith
  have h1p2p_ne : 1 + 2 * (p : ℚ_[p]) ≠ 0 := fun h ↦ by
    have h2 : ‖(2 : ℚ_[p])‖ ≤ 1 := by
      have hle := IsUltrametricDist.norm_add_le_max (1 : ℚ_[p]) 1; norm_num at hle; exact hle
    have hlt : ‖2 * (p : ℚ_[p])‖ < 1 := by
      rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) h2).trans_lt hp_lt
    rw [eq_neg_of_add_eq_zero_right h, norm_neg, norm_one] at hlt; exact lt_irrefl 1 hlt
  let lam : ℕ → ℚ_[p]
    | 0 => (1 - (p : ℚ_[p]))⁻¹
    | 1 => (1 + (p : ℚ_[p])) ^ 2 / (1 - (p : ℚ_[p]))
    | _ + 2 => 0
  let z : Group.InvolutionFreeProduct (Fin 3) → ℕ → ℚ_[p] := fun _ ↦ fun
    | 0 => 1 | 1 => ((1 + (p : ℚ_[p])) ^ 2)⁻¹ | _ + 2 => 0
  have h0 : lam 0 * nu 0 = 1 := by simp [lam, nu, inv_mul_cancel₀ h1mp_ne]
  have h1 : lam 1 * nu 1 = (p : ℚ_[p]) * (1 + (p : ℚ_[p])) ^ 2 := by
    simp only [lam, nu, pow_one]; field_simp [h1mp_ne]
  have hge2 : ∀ m : ℕ, lam (m + 2) * nu (m + 2) = 0 := fun m ↦ by simp [lam]
  have htend : Tendsto (fun i ↦ lam i * nu i) cofinite (𝓝 0) :=
    (tendsto_const_nhds (x := (0 : ℚ_[p]))).congr' (Filter.eventually_cofinite.mpr
      (((Set.finite_singleton 0).union (Set.finite_singleton 1)).subset fun i hi ↦ by
        rcases i with _ | _ | m <;> simp [lam] at hi ⊢))
  have hz : ∀ x, BddAbove (Set.range fun i ↦ ‖z x i‖) := fun x ↦
    ⟨max 1 ‖((1 + (p : ℚ_[p])) ^ 2)⁻¹‖, by rintro _ ⟨i, rfl⟩; rcases i with _ | _ | m <;> simp [z]⟩
  have hz0 : ∀ x, z x 0 = 1 := fun _ ↦ rfl
  have heffAct : effectiveActivity lam nu htend =
      ZeroAtInftyContinuousMap.single 0 ((p : ℚ_[p]) * (1 + (p : ℚ_[p])) ^ 2) := by
    ext i; rcases i with _ | m <;> simp [h1, hge2]
  have heffAct_ne : effectiveActivity lam nu htend ≠ 0 := by
    rw [heffAct, ne_eq, ZeroAtInftyContinuousMap.single_eq_zero_iff]
    exact mul_ne_zero hp_ne (pow_ne_zero 2 h1pp_ne)
  have heffZ : ∀ x, effectiveBoundaryField lam nu z htend hz x =
      ZeroAtInftyContinuousMap.single 0 (p : ℚ_[p]) := fun x ↦ by
    ext i; rcases i with _ | m
    · simp only [effectiveBoundaryField_apply, zero_add, h1,
      ZeroAtInftyContinuousMap.single_eq_same]
      dsimp only [z]; field_simp [h1pp_ne]
    · simp [effectiveBoundaryField_apply, hge2 m]
  have heffZ_ne : ∀ x, effectiveBoundaryField lam nu z htend hz x ≠ 0 := fun x ↦ by
    rw [heffZ x, ne_eq, ZeroAtInftyContinuousMap.single_eq_zero_iff]; exact hp_ne
  have hcomp : IsCompatibleBoundaryField G x₀ (effectiveActivity lam nu htend)
      (effectiveBoundaryField lam nu z htend hz) := fun x hx ↦ by
    refine ⟨fun y _ ↦ by simpa [heffZ y] using h1pp_ne, ?_⟩
    have hprod : (∏ᶠ y ∈ directSuccessors G x₀ x,
        (1 + hcSum (effectiveBoundaryField lam nu z htend hz y))⁻¹) =
        ((1 + (p : ℚ_[p])) ^ 2)⁻¹ := by
      rw [finprod_directSuccessors_const hG hx (c := (1 + (p : ℚ_[p]))⁻¹)
        (fun y _ ↦ by simp [heffZ y]), inv_pow]
    rw [hprod]; ext i; rcases i with _ | m
    · simp only [heffZ x, ZeroAtInftyContinuousMap.single_eq_same, FunLike.coe_smul,
        Pi.smul_apply, smul_eq_mul, heffAct]; field_simp [h1pp_ne]
    · simp [heffZ x, heffAct]
  have hsum1 := summable_finiteVolumeGibbsWeight hG x₀ 1 htend hz
  have hZ1_eq : finiteVolumePartitionFunction hG x₀ 1 lam nu z =
      ∑' σ₀ : AdmissibleBallConfig hG x₀ 0,
        ∑' σ : {σ : AdmissibleBallConfig hG x₀ 1 // restrictBallConfig hG x₀ 0 σ = σ₀},
          finiteVolumeGibbsWeight hG x₀ 1 lam nu z σ.1.1 := by
    rw [finiteVolumePartitionFunction_def, ← (Equiv.sigmaFiberEquiv
      (restrictBallConfig hG x₀ 0)).tsum_eq (fun σ ↦ finiteVolumeGibbsWeight hG x₀ 1 lam nu z σ.1)]
    simp only [Equiv.sigmaFiberEquiv_apply]
    exact (hsum1.comp_injective
      (Equiv.sigmaFiberEquiv (restrictBallConfig hG x₀ 0)).injective).tsum_sigma'
      (fun _ ↦ hsum1.comp_injective Subtype.coe_injective)
  have hball0 : cayleyBallFinset hG x₀ 0 = {x₀} := by
    ext v; rw [mem_cayleyBallFinset_iff, Finset.mem_singleton, Nat.le_zero,
      hTree.connected.dist_eq_zero_iff, eq_comm]
  have hsphere0 : cayleySphereFinset hG x₀ 0 = {x₀} := by
    ext v; rw [mem_cayleySphereFinset_iff, Finset.mem_singleton,
      hTree.connected.dist_eq_zero_iff, eq_comm]
  let e0 : ℕ ≃ AdmissibleBallConfig hG x₀ 0 :=
    { toFun := fun j ↦ ⟨fun _ ↦ j, fun u v hadj ↦ by
        have hu : u.1 = x₀ := (hTree.connected.dist_eq_zero_iff.mp
          (Nat.le_zero.mp (mem_cayleyBall_iff.mp u.2))).symm
        have hv : v.1 = x₀ := (hTree.connected.dist_eq_zero_iff.mp
          (Nat.le_zero.mp (mem_cayleyBall_iff.mp v.2))).symm
        exact absurd (hu.trans hv.symm) hadj.ne⟩
      invFun := fun σ₀ ↦ σ₀.1 ⟨x₀, mem_cayleyBallFinset_iff.mpr (by simp)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun σ₀ ↦ Subtype.ext (funext fun v ↦ congrArg σ₀.1 (Subtype.ext
        (hTree.connected.dist_eq_zero_iff.mp
          (Nat.le_zero.mp (mem_cayleyBallFinset_iff.mp v.2))))) }
  have hcard_root : (directSuccessorsFinset G x₀ x₀).card = 3 := by
    rw [← Set.ncard_coe_finset, coe_directSuccessorsFinset, ncard_directSuccessors_root hG x₀]
  have hterm : ∀ j : ℕ,
      (∑' σ : {σ : AdmissibleBallConfig hG x₀ 1 // restrictBallConfig hG x₀ 0 σ = e0 j},
        finiteVolumeGibbsWeight hG x₀ 1 lam nu z σ.1.1) =
      if j = 0 then (1 + (p : ℚ_[p])) ^ 3
      else if j = 1 then (p : ℚ_[p]) * (1 + (p : ℚ_[p])) ^ 2 else 0 := fun j ↦ by
    rw [fiber_tsum_finiteVolumeGibbsWeight hG x₀ 0 lam nu z htend hz h0 hz0 (e0 j)]
    have he0_val : ∀ v, (e0 j).1 v = j := fun _ ↦ rfl
    have hball_j : (∏ v : cayleyBallFinset hG x₀ 0, lam ((e0 j).1 v) * nu ((e0 j).1 v)) =
        lam j * nu j := by
      simp_rw [he0_val]
      rw [Finset.prod_coe_sort (cayleyBallFinset hG x₀ 0) (fun _ ↦ lam j * nu j),
        hball0, Finset.prod_singleton]
    have hsphere_j : (∏ x : cayleySphereFinset hG x₀ 0,
        if (e0 j).1 ⟨x.1, cayleySphereFinset_subset_cayleyBallFinset hG x₀ 0 x.2⟩ = 0 then
          ∏ y ∈ directSuccessorsFinset G x₀ x.1,
            (1 + hcSum (effectiveBoundaryField lam nu z htend hz y))
        else 1) = if j = 0 then (1 + (p : ℚ_[p])) ^ 3 else 1 := by
      have hsub : ∀ x : Group.InvolutionFreeProduct (Fin 3),
          (∏ y ∈ directSuccessorsFinset G x₀ x,
            (1 + hcSum (effectiveBoundaryField lam nu z htend hz y))) =
          (1 + (p : ℚ_[p])) ^ (directSuccessorsFinset G x₀ x).card := fun x ↦
        (Finset.prod_congr rfl fun y _ ↦ by simp [heffZ y]).trans (Finset.prod_const _)
      simp_rw [he0_val, hsub]
      rw [Finset.prod_coe_sort (cayleySphereFinset hG x₀ 0)
        (fun x ↦ if j = 0 then (1 + (p : ℚ_[p])) ^ (directSuccessorsFinset G x₀ x).card else 1),
        hsphere0, Finset.prod_singleton, hcard_root]
    rw [hball_j, hsphere_j]
    rcases j with _ | _ | m <;> simp [h0, h1, hge2]
  have hZ1_val : finiteVolumePartitionFunction hG x₀ 1 lam nu z =
      (1 + (p : ℚ_[p])) ^ 2 * (1 + 2 * (p : ℚ_[p])) := by
    rw [hZ1_eq, ← e0.tsum_eq]; simp_rw [hterm]
    rw [tsum_eq_sum (s := ({0, 1} : Finset ℕ)) fun j hj ↦ by rcases j with _ | _ | m <;> simp_all]
    simp only [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1), ↓reduceIte, one_ne_zero]; ring
  have hZ1 : finiteVolumePartitionFunction hG x₀ 1 lam nu z ≠ 0 := by
    rw [hZ1_val]; exact mul_ne_zero (pow_ne_zero 2 h1pp_ne) h1p2p_ne
  exact ⟨lam, z, isPadicProbMeasure_geometric p, htend, hz, h0, hz0, heffAct_ne, heffZ_ne, hZ1,
    hcomp, (isConsistentGibbsFamily_iff_isCompatibleBoundaryField hG x₀ lam nu z htend hz h0 hz0
      hZ1).mpr hcomp⟩

end HardCoreModel

end Papers.arxiv_2207_04379
