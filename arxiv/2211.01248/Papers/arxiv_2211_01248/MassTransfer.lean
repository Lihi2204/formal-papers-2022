module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonardo Nagami Coregliano, Fernando Granha
   Jeronimo, Chris Jones, "Exact Completeness of LP Hierarchies for Linear Codes",
   arXiv:2211.01248 (v1), https://arxiv.org/abs/2211.01248. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_01248.Hierarchies

import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.Data.Fintype.BigOperators
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Mass-Transfer Completeness Engine for Krawtchouk Pseudoprobabilities

This module formalizes the subspace mass-transfer construction, double-induction objective upper
bounds, point-mass feasibility witnesses, and optimal pseudoprobability characterizations used in
Leonardo Nagami Coregliano, Fernando Granha Jeronimo, and Chris Jones,
*Exact Completeness of LP Hierarchies for Linear Codes* (`arXiv:2211.01248v1`), under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2211_01248.coveringSubspaces`, `Papers.arxiv_2211_01248.massTransferStep`:
  covering subspaces $\mathcal{S} = \{S \ge S_0 \mid \dim_F S = \dim_F S_0 + 1\}$ and the single
  mass-transfer step $\widetilde{\mathbb{P}}_+$ redistributing pseudoprobability mass uniformly
  from $S_0$ to $\mathcal{S}$.
- `Papers.arxiv_2211_01248.isKrawtchoukPseudoprobDimFeasible_massTransferStep`,
  `Papers.arxiv_2211_01248.krawtchoukPseudoprobObj_massTransferStep`,
  `Papers.arxiv_2211_01248.partialKrawtchoukPseudoprobObj_massTransferStep`: feasibility
  preservation and exact objective increments under mass transfer for $\ell \ge n$.
- `Papers.arxiv_2211_01248.krawtchoukPseudoprobObj_le_of_dimFeasible`,
  `Papers.arxiv_2211_01248.partialKrawtchoukPseudoprobObj_le_of_dimFeasible`: tight upper
  bounds $A_q^{\mathrm{Lin}}(n,d)^\ell$ and $A_q^{\mathrm{Lin}}(n,d)$ via combinatorial double
  induction on minimum support dimension and multiplicity.
- `Papers.arxiv_2211_01248.subspacePointMass`,
  `Papers.arxiv_2211_01248.krawtchoukPseudoprobDimVal_eq`,
  `Papers.arxiv_2211_01248.krawtchoukPseudoprobOrigVal_eq`,
  `Papers.arxiv_2211_01248.fullKrawtchoukPseudoprobDimVal_eq`: point-mass witnesses and exact
  optimal values of the pseudoprobability linear programs for $\ell \ge n$.
- `Papers.arxiv_2211_01248.isSubspaceProbDist_of_krawtchoukPseudoprobDimOptimal`,
  `Papers.arxiv_2211_01248.isSubspaceProbDist_of_krawtchoukPseudoprobOrigOptimal`,
  `Papers.arxiv_2211_01248.isSubspaceProbDist_of_fullKrawtchoukPseudoprobDimOptimal`: every
  optimal pseudoprobability solution at level $\ell \ge n$ is a probability distribution supported
  exclusively on subspaces of maximum dimension $k_0$.

## Source correspondence

- `kraw_completeness.tex` lines 355–429 (`\label{thm:completeness}` in `arXiv:2211.01248v1`):
  covering subspaces, mass-transfer step $\widetilde{\mathbb{P}}_+$, preservation of constraints,
  strict objective gain, and nonnegativity of optimal pseudoprobabilities.
- `partial_completeness.tex` lines 277–293 (`arXiv:2211.01248v1`): mass-transfer objective gain
  and nonnegativity of optimal solutions for the partial Krawtchouk pseudoprobability program.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_01248

open TauCeti

/-! ### 1. Covering Subspaces and Single Mass-Transfer Step -/

section MassTransferStep

private theorem finrank_lt_of_lt {F : Type*} [Field F] {n : ℕ}
    {T S : LinearCode F (Fin n)} (hlt : T < S) :
    Module.finrank F T < Module.finrank F S :=
  lt_of_le_of_ne (Submodule.finrank_mono hlt.le) fun heq ↦
    hlt.ne (Submodule.eq_of_le_of_finrank_eq hlt.le heq)

/-- Finite set $\mathcal{S} = \{S \le F^n \mid S_0 \le S \text{ and } \dim_F S = \dim_F S_0 + 1\}$
of subspaces covering $S_0$ in the subspace lattice of $F^n$. -/
noncomputable def coveringSubspaces {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (S₀ : LinearCode F (Fin n)) : Finset (LinearCode F (Fin n)) := by
  classical
  exact Finset.univ.filter (fun S ↦ S₀ ≤ S ∧ Module.finrank F S = Module.finrank F S₀ + 1)

theorem coveringSubspaces_def {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (S₀ : LinearCode F (Fin n)) :
    coveringSubspaces S₀ =
      (by
        classical
        exact Finset.univ.filter
          (fun S ↦ S₀ ≤ S ∧ Module.finrank F S = Module.finrank F S₀ + 1)) := by
  rfl

@[simp]
theorem mem_coveringSubspaces {F : Type*} [Field F] [Fintype F] {n : ℕ}
    {S₀ S : LinearCode F (Fin n)} :
    S ∈ coveringSubspaces S₀ ↔ S₀ ≤ S ∧ Module.finrank F S = Module.finrank F S₀ + 1 := by
  classical simp [coveringSubspaces]

/-- Every covering subspace of $S_0$ strictly contains $S_0$. -/
theorem lt_of_mem_coveringSubspaces {F : Type*} [Field F] [Fintype F] {n : ℕ}
    {S₀ S : LinearCode F (Fin n)} (hS : S ∈ coveringSubspaces S₀) :
    S₀ < S := by
  rcases mem_coveringSubspaces.mp hS with ⟨hle, hdim⟩
  exact lt_of_le_of_ne hle (by rintro rfl; omega)

/-- Whenever $\dim_F S_0 < n$, there exists at least one subspace covering $S_0$ in $F^n$. -/
theorem coveringSubspaces_nonempty {F : Type*} [Field F] [Fintype F] {n : ℕ}
    {S₀ : LinearCode F (Fin n)} (hS₀ : Module.finrank F S₀ < n) :
    (coveringSubspaces S₀).Nonempty := by
  have hne_top : S₀ ≠ ⊤ := by
    rintro rfl
    have htop : Module.finrank F (⊤ : LinearCode F (Fin n)) = n := by
      rw [finrank_top, Module.finrank_fin_fun]
    omega
  obtain ⟨v, -, hv⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr hne_top)
  exact ⟨S₀ ⊔ Submodule.span F {v},
    mem_coveringSubspaces.mpr ⟨le_sup_left, Submodule.finrank_sup_span_singleton hv⟩⟩

/-- Whenever $S_0 < U$ inside $F^n$, some covering subspace $S$ of $S_0$ satisfies $S \le U$. -/
theorem exists_mem_coveringSubspaces_le {F : Type*} [Field F] [Fintype F] {n : ℕ}
    {S₀ U : LinearCode F (Fin n)} (hlt : S₀ < U) :
    ∃ S ∈ coveringSubspaces S₀, S ≤ U := by
  obtain ⟨v, hvU, hvS₀⟩ := IsConcreteLE.exists_of_lt hlt
  exact ⟨S₀ ⊔ Submodule.span F {v},
    mem_coveringSubspaces.mpr ⟨le_sup_left, Submodule.finrank_sup_span_singleton hvS₀⟩,
    sup_le hlt.le (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvU))⟩

/-- The number of subspaces covering $S_0$ in $F^n$ is at most $|F|^n$. -/
theorem card_coveringSubspaces_le_pow {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (S₀ : LinearCode F (Fin n)) :
    (coveringSubspaces S₀).card ≤ Fintype.card F ^ n := by
  classical
  have hsub : coveringSubspaces S₀ ⊆
      Finset.univ.image (fun v : Fin n → F ↦ S₀ ⊔ Submodule.span F {v}) := fun S hS ↦ by
    have hlt := lt_of_mem_coveringSubspaces hS
    obtain ⟨v, hvS, hvS₀⟩ := IsConcreteLE.exists_of_lt hlt
    exact Finset.mem_image.mpr ⟨v, Finset.mem_univ v,
      Submodule.sup_span_singleton_eq_of_le_of_finrank_eq hlt.le hvS hvS₀
        (mem_coveringSubspaces.mp hS).2⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

/-- Every covering subspace $S$ of $S_0$ has cardinality $|F| \cdot |S_0|$. -/
theorem natCard_of_mem_coveringSubspaces {F : Type*} [Field F] [Fintype F] {n : ℕ}
    {S₀ S : LinearCode F (Fin n)} (hS : S ∈ coveringSubspaces S₀) :
    Nat.card S = Fintype.card F * Nat.card S₀ := by
  rw [natCard_linearCode S, natCard_linearCode S₀, (mem_coveringSubspaces.mp hS).2, pow_succ']

/-- Single mass-transfer step $\widetilde{\mathbb{P}}_+$ redistributing the pseudoprobability mass
$p(S_0)$ equally among all covering subspaces $S \in \mathrm{coveringSubspaces}(S_0)$. -/
noncomputable def massTransferStep {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (p : LinearCode F (Fin n) → ℝ) (S₀ : LinearCode F (Fin n)) (S : LinearCode F (Fin n)) :
    ℝ := by
  classical
  exact if S = S₀ then 0
    else if S ∈ coveringSubspaces S₀ then p S + p S₀ / (coveringSubspaces S₀).card
    else p S

theorem massTransferStep_def {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (p : LinearCode F (Fin n) → ℝ) (S₀ S : LinearCode F (Fin n)) :
    massTransferStep p S₀ S =
      (by
        classical
        exact if S = S₀ then 0
          else if S ∈ coveringSubspaces S₀ then p S + p S₀ / (coveringSubspaces S₀).card
          else p S) := by
  rfl

@[simp]
theorem massTransferStep_self {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (p : LinearCode F (Fin n) → ℝ) (S₀ : LinearCode F (Fin n)) :
    massTransferStep p S₀ S₀ = 0 := by
  classical simp [massTransferStep]

@[simp]
theorem massTransferStep_of_mem_coveringSubspaces {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (p : LinearCode F (Fin n) → ℝ) {S₀ S : LinearCode F (Fin n)}
    (hS : S ∈ coveringSubspaces S₀) :
    massTransferStep p S₀ S = p S + p S₀ / (coveringSubspaces S₀).card := by
  have hne : S ≠ S₀ := (lt_of_mem_coveringSubspaces hS).ne'
  classical simp [massTransferStep, hne, hS]

@[simp]
theorem massTransferStep_of_ne_of_notMem {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (p : LinearCode F (Fin n) → ℝ) {S₀ S : LinearCode F (Fin n)} (hne : S ≠ S₀)
    (hS : S ∉ coveringSubspaces S₀) :
    massTransferStep p S₀ S = p S := by
  classical simp [massTransferStep, hne, hS]

private theorem sum_mul_massTransferStep_of_mem {F : Type*} [Field F] [Fintype F] {n : ℕ}
    {A : Finset (LinearCode F (Fin n))} (w p : LinearCode F (Fin n) → ℝ)
    {S₀ : LinearCode F (Fin n)} (hS₀ : S₀ ∈ A) :
    ∑ S ∈ A, w S * massTransferStep p S₀ S =
      (∑ S ∈ A, w S * p S) - w S₀ * p S₀ +
        ∑ S ∈ (coveringSubspaces S₀).filter (· ∈ A),
          w S * (p S₀ / (coveringSubspaces S₀).card) := by
  classical
  have hnot : S₀ ∉ coveringSubspaces S₀ := fun h ↦ (lt_of_mem_coveringSubspaces h).ne rfl
  have hterm : ∀ S ∈ A, w S * massTransferStep p S₀ S =
      w S * p S - (if S = S₀ then w S₀ * p S₀ else 0) +
        (if S ∈ coveringSubspaces S₀
          then w S * (p S₀ / (coveringSubspaces S₀).card) else 0) := by
    intro S _
    by_cases h0 : S = S₀
    · subst h0; simp [hnot]
    · by_cases hcov : S ∈ coveringSubspaces S₀
      · simp [h0, hcov]; ring
      · simp [h0, hcov]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  congr 1
  · congr 1; simp [Finset.sum_ite_eq', hS₀]
  · rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext S; simp [and_comm]

private theorem sum_mul_massTransferStep_of_notMem {F : Type*} [Field F] [Fintype F] {n : ℕ}
    {A : Finset (LinearCode F (Fin n))} (w p : LinearCode F (Fin n) → ℝ)
    {S₀ : LinearCode F (Fin n)} (hS₀ : S₀ ∉ A) :
    ∑ S ∈ A, w S * massTransferStep p S₀ S =
      (∑ S ∈ A, w S * p S) +
        ∑ S ∈ (coveringSubspaces S₀).filter (· ∈ A),
          w S * (p S₀ / (coveringSubspaces S₀).card) := by
  classical
  have hterm : ∀ S ∈ A, w S * massTransferStep p S₀ S = w S * p S +
      (if S ∈ coveringSubspaces S₀
        then w S * (p S₀ / (coveringSubspaces S₀).card) else 0) := by
    intro S hSA
    have h0 : S ≠ S₀ := fun h ↦ hS₀ (h ▸ hSA)
    by_cases hcov : S ∈ coveringSubspaces S₀
    · simp [hcov]; ring
    · simp [h0, hcov]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  congr 1
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext S; simp [and_comm]

/-- If $p$ is feasible for the dimension-weakened Krawtchouk pseudoprobability program and vanishes
strictly below $S_0$, then $p(S_0) \ge 0$. -/
theorem nonneg_of_lt_eq_zero {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n d ℓ : ℕ}
    {p : LinearCode F (Fin n) → ℝ} (hp : IsKrawtchoukPseudoprobDimFeasible d ℓ p)
    {S₀ : LinearCode F (Fin n)} (hbelow : ∀ T : LinearCode F (Fin n), T < S₀ → p T = 0) :
    0 ≤ p S₀ := by
  rw [isKrawtchoukPseudoprobDimFeasible_def] at hp
  have hfour := hp.2.2.1 S₀
  have hsum :
      ∑ S ∈ subspacesLe S₀, (Nat.card S : ℝ) ^ ℓ * p S = (Nat.card S₀ : ℝ) ^ ℓ * p S₀ := by
    refine Finset.sum_eq_single S₀ (fun T hT hne ↦ ?_)
      (fun hnot ↦ absurd (mem_subspacesLe.mpr le_rfl) hnot)
    rw [hbelow T (lt_of_le_of_ne (mem_subspacesLe.mp hT) hne), mul_zero]
  rw [hsum] at hfour
  have h1 : 0 < Nat.card S₀ := by rw [natCard_linearCode]; exact pow_pos Fintype.card_pos _
  exact nonneg_of_mul_nonneg_right hfour (by positivity)

/-- Any subspace $S_0$ of minimum dimension in the support of a feasible pseudoprobability $p$ has
strictly positive weight $p(S_0) > 0$. -/
theorem pos_of_min_finrank {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n d ℓ : ℕ}
    {p : LinearCode F (Fin n) → ℝ} (hp : IsKrawtchoukPseudoprobDimFeasible d ℓ p)
    {S₀ : LinearCode F (Fin n)} (hpS₀ : p S₀ ≠ 0)
    (hmin : ∀ T : LinearCode F (Fin n), p T ≠ 0 → Module.finrank F S₀ ≤ Module.finrank F T) :
    0 < p S₀ := by
  refine lt_of_le_of_ne (nonneg_of_lt_eq_zero hp fun T hlt ↦ ?_) hpS₀.symm
  by_contra hpT
  exact absurd (hmin T hpT) (not_le_of_gt (finrank_lt_of_lt hlt))

/-- Exact objective formula for `krawtchoukPseudoprobObj` after a single mass-transfer step from a
subspace $S_0$ of dimension strictly less than $n$. -/
theorem krawtchoukPseudoprobObj_massTransferStep {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (ℓ : ℕ) (p : LinearCode F (Fin n) → ℝ) {S₀ : LinearCode F (Fin n)}
    (hS₀ : Module.finrank F S₀ < n) :
    krawtchoukPseudoprobObj ℓ (massTransferStep p S₀) =
      krawtchoukPseudoprobObj ℓ p +
        (Nat.card S₀ : ℝ) ^ ℓ * ((Fintype.card F : ℝ) ^ ℓ - 1) * p S₀ := by
  rw [krawtchoukPseudoprobObj_def, krawtchoukPseudoprobObj_def,
    sum_mul_massTransferStep_of_mem (fun S ↦ (Nat.card S : ℝ) ^ ℓ) p (Finset.mem_univ S₀)]
  have hm_ne : ((coveringSubspaces S₀).card : ℝ) ≠ 0 := by
    exact_mod_cast (coveringSubspaces_nonempty hS₀).card_pos.ne'
  rw [Finset.filter_true_of_mem (fun _ _ ↦ Finset.mem_univ _)]
  have hcongr : ∀ S ∈ coveringSubspaces S₀,
      (Nat.card S : ℝ) ^ ℓ * (p S₀ / (coveringSubspaces S₀).card) =
        (Fintype.card F : ℝ) ^ ℓ * (Nat.card S₀ : ℝ) ^ ℓ *
          (p S₀ / (coveringSubspaces S₀).card) := fun S hS ↦ by
    rw [natCard_of_mem_coveringSubspaces hS, Nat.cast_mul, mul_pow]
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
  field_simp [hm_ne]
  ring

/-- Exact objective formula for `partialKrawtchoukPseudoprobObj` after a single mass-transfer step
from a subspace $S_0$ of dimension strictly less than $n$. -/
theorem partialKrawtchoukPseudoprobObj_massTransferStep {F : Type*} [Field F] [Fintype F]
    {n : ℕ} (p : LinearCode F (Fin n) → ℝ) {S₀ : LinearCode F (Fin n)}
    (hS₀ : Module.finrank F S₀ < n) :
    partialKrawtchoukPseudoprobObj (massTransferStep p S₀) =
      partialKrawtchoukPseudoprobObj p +
        (Nat.card S₀ : ℝ) * ((Fintype.card F : ℝ) - 1) * p S₀ := by
  have h1 := krawtchoukPseudoprobObj_massTransferStep 1 p hS₀
  rw [krawtchoukPseudoprobObj_def, krawtchoukPseudoprobObj_def] at h1
  rw [partialKrawtchoukPseudoprobObj_def, partialKrawtchoukPseudoprobObj_def]
  simpa [pow_one] using h1

/-- A single mass-transfer step from a minimum-dimension support subspace $S_0$ with
$\dim_F S_0 < k_0$ preserves feasibility for the dimension-weakened Krawtchouk pseudoprobability
program whenever $\ell \ge n$. -/
theorem isKrawtchoukPseudoprobDimFeasible_massTransferStep {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {n d ℓ : ℕ} {p : LinearCode F (Fin n) → ℝ}
    (hp : IsKrawtchoukPseudoprobDimFeasible d ℓ p) (hℓ : n ≤ ℓ)
    {S₀ : LinearCode F (Fin n)}
    (hmin : ∀ T : LinearCode F (Fin n), p T ≠ 0 → Module.finrank F S₀ ≤ Module.finrank F T)
    (hdim : Module.finrank F S₀ < maxLinearCodeDim F n d) :
    IsKrawtchoukPseudoprobDimFeasible d ℓ (massTransferStep p S₀) := by
  have hS₀_lt_n : Module.finrank F S₀ < n := lt_of_lt_of_le hdim (maxLinearCodeDim_le F n d)
  have hm_pos : (0 : ℝ) < (coveringSubspaces S₀).card := by
    exact_mod_cast (coveringSubspaces_nonempty hS₀_lt_n).card_pos
  have hm_ne : ((coveringSubspaces S₀).card : ℝ) ≠ 0 := hm_pos.ne'
  have hbelow : ∀ T : LinearCode F (Fin n), T < S₀ → p T = 0 := fun T hlt ↦ by
    by_contra hpT
    exact absurd (hmin T hpT) (not_le_of_gt (finrank_lt_of_lt hlt))
  have hpS₀_nn : 0 ≤ p S₀ := nonneg_of_lt_eq_zero hp hbelow
  rw [isKrawtchoukPseudoprobDimFeasible_def] at hp ⊢
  rcases hp with ⟨hsum_one, hdim_zero, hfour, hupper⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := sum_mul_massTransferStep_of_mem (fun _ ↦ (1 : ℝ)) p (Finset.mem_univ S₀)
    rw [Finset.filter_true_of_mem (fun _ _ ↦ Finset.mem_univ _)] at h
    simp only [one_mul, Finset.sum_const, nsmul_eq_mul] at h
    rw [h, hsum_one]; field_simp [hm_ne]; ring
  · intro S hS_gt
    by_cases h0 : S = S₀
    · subst h0; exact massTransferStep_self p S
    · by_cases hcov : S ∈ coveringSubspaces S₀
      · have := (mem_coveringSubspaces.mp hcov).2; omega
      · rw [massTransferStep_of_ne_of_notMem p h0 hcov]; exact hdim_zero S hS_gt
  · intro U
    by_cases hle : S₀ ≤ U
    · rw [sum_mul_massTransferStep_of_mem (fun S ↦ (Nat.card S : ℝ) ^ ℓ) p
        (mem_subspacesLe.mpr hle)]
      rcases eq_or_lt_of_le hle with rfl | hlt
      · have hemp : (coveringSubspaces S₀).filter (· ∈ subspacesLe S₀) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro S hS
          rw [Finset.mem_filter, mem_coveringSubspaces, mem_subspacesLe] at hS
          have := Submodule.finrank_mono hS.2; omega
        have hold : ∑ S ∈ subspacesLe S₀, (Nat.card S : ℝ) ^ ℓ * p S =
            (Nat.card S₀ : ℝ) ^ ℓ * p S₀ :=
          Finset.sum_eq_single S₀
            (fun T hT hne ↦ by rw [hbelow T (lt_of_le_of_ne (mem_subspacesLe.mp hT) hne), mul_zero])
            (fun hnot ↦ absurd (mem_subspacesLe.mpr le_rfl) hnot)
        rw [hemp, Finset.sum_empty, hold]; linarith
      · obtain ⟨S₁, hS₁_cov, hS₁_le⟩ := exists_mem_coveringSubspaces_le hlt
        have hS₁_mem : S₁ ∈ (coveringSubspaces S₀).filter (· ∈ subspacesLe U) :=
          Finset.mem_filter.mpr ⟨hS₁_cov, mem_subspacesLe.mpr hS₁_le⟩
        have hsingle := Finset.single_le_sum
          (f := fun S : LinearCode F (Fin n) ↦
            (Nat.card S : ℝ) ^ ℓ * (p S₀ / (coveringSubspaces S₀).card))
          (fun S _ ↦ by positivity) hS₁_mem
        have hm_le_q : ((coveringSubspaces S₀).card : ℝ) ≤ (Fintype.card F : ℝ) ^ ℓ := by
          exact_mod_cast (card_coveringSubspaces_le_pow S₀).trans
            (Nat.pow_le_pow_right Fintype.card_pos hℓ)
        have hgain : (Nat.card S₀ : ℝ) ^ ℓ * p S₀ ≤
            (Nat.card S₁ : ℝ) ^ ℓ * (p S₀ / (coveringSubspaces S₀).card) := by
          rw [natCard_of_mem_coveringSubspaces hS₁_cov, Nat.cast_mul, mul_pow, mul_div_assoc',
            le_div_iff₀ hm_pos]
          calc
            (Nat.card S₀ : ℝ) ^ ℓ * p S₀ * (coveringSubspaces S₀).card
              ≤ (Nat.card S₀ : ℝ) ^ ℓ * p S₀ * (Fintype.card F : ℝ) ^ ℓ :=
                mul_le_mul_of_nonneg_left hm_le_q (by positivity)
            _ = (Fintype.card F : ℝ) ^ ℓ * (Nat.card S₀ : ℝ) ^ ℓ * p S₀ := by ring
        linarith [hfour U]
    · have hnot : S₀ ∉ subspacesLe U := by simpa using hle
      rw [sum_mul_massTransferStep_of_notMem (fun S ↦ (Nat.card S : ℝ) ^ ℓ) p hnot]
      have hemp : (coveringSubspaces S₀).filter (· ∈ subspacesLe U) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro S hS
        rw [Finset.mem_filter, mem_coveringSubspaces, mem_subspacesLe] at hS
        exact hle (hS.1.1.trans hS.2)
      rw [hemp, Finset.sum_empty]; linarith [hfour U]
  · intro U
    by_cases hle : U ≤ S₀
    · have h := sum_mul_massTransferStep_of_mem (fun _ ↦ (1 : ℝ)) p (mem_subspacesGe.mpr hle)
      simp only [one_mul] at h
      have hfilt : (coveringSubspaces S₀).filter (· ∈ subspacesGe U) = coveringSubspaces S₀ := by
        ext S
        simp only [Finset.mem_filter, mem_coveringSubspaces, mem_subspacesGe, and_iff_left_iff_imp]
        exact fun hS ↦ hle.trans hS.1
      rw [h, hfilt, Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hm_ne]
      linarith [hupper U]
    · have hnot : S₀ ∉ subspacesGe U := by simpa using hle
      have h := sum_mul_massTransferStep_of_notMem (fun _ ↦ (1 : ℝ)) p hnot
      simp only [one_mul] at h
      have hcov_nn : 0 ≤ ∑ S ∈ (coveringSubspaces S₀).filter (· ∈ subspacesGe U),
          p S₀ / (coveringSubspaces S₀).card :=
        Finset.sum_nonneg fun _ _ ↦ div_nonneg hpS₀_nn hm_pos.le
      rw [h]; linarith [hupper U]

/-- A single mass-transfer step strictly increases `krawtchoukPseudoprobObj ℓ` whenever $\ell \ge n$
and $S_0$ has minimum support dimension strictly below $k_0$. -/
theorem krawtchoukPseudoprobObj_lt_massTransferStep {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {n d ℓ : ℕ} {p : LinearCode F (Fin n) → ℝ}
    (hp : IsKrawtchoukPseudoprobDimFeasible d ℓ p) (hℓ : n ≤ ℓ)
    {S₀ : LinearCode F (Fin n)} (hpS₀ : p S₀ ≠ 0)
    (hmin : ∀ T : LinearCode F (Fin n), p T ≠ 0 → Module.finrank F S₀ ≤ Module.finrank F T)
    (hdim : Module.finrank F S₀ < maxLinearCodeDim F n d) :
    krawtchoukPseudoprobObj ℓ p < krawtchoukPseudoprobObj ℓ (massTransferStep p S₀) := by
  have hS₀_lt_n : Module.finrank F S₀ < n := lt_of_lt_of_le hdim (maxLinearCodeDim_le F n d)
  have hpS₀_pos : 0 < p S₀ := pos_of_min_finrank hp hpS₀ hmin
  have h1 : 0 < Nat.card S₀ := by rw [natCard_linearCode]; exact pow_pos Fintype.card_pos _
  have hcard_pos : (0 : ℝ) < (Nat.card S₀ : ℝ) ^ ℓ := by positivity
  have hq_gt_one : (1 : ℝ) < (Fintype.card F : ℝ) ^ ℓ := by
    exact_mod_cast Nat.one_lt_pow (by omega) Fintype.one_lt_card
  rw [krawtchoukPseudoprobObj_massTransferStep ℓ p hS₀_lt_n]
  linarith [mul_pos (mul_pos hcard_pos (sub_pos.mpr hq_gt_one)) hpS₀_pos]

/-- A single mass-transfer step strictly increases `partialKrawtchoukPseudoprobObj` whenever $S_0$
has minimum support dimension strictly below $k_0$. -/
theorem partialKrawtchoukPseudoprobObj_lt_massTransferStep {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {n d ℓ : ℕ} {p : LinearCode F (Fin n) → ℝ}
    (hp : IsKrawtchoukPseudoprobDimFeasible d ℓ p)
    {S₀ : LinearCode F (Fin n)} (hpS₀ : p S₀ ≠ 0)
    (hmin : ∀ T : LinearCode F (Fin n), p T ≠ 0 → Module.finrank F S₀ ≤ Module.finrank F T)
    (hdim : Module.finrank F S₀ < maxLinearCodeDim F n d) :
    partialKrawtchoukPseudoprobObj p <
      partialKrawtchoukPseudoprobObj (massTransferStep p S₀) := by
  have hS₀_lt_n : Module.finrank F S₀ < n := lt_of_lt_of_le hdim (maxLinearCodeDim_le F n d)
  have hpS₀_pos : 0 < p S₀ := pos_of_min_finrank hp hpS₀ hmin
  have h1 : 0 < Nat.card S₀ := by rw [natCard_linearCode]; exact pow_pos Fintype.card_pos _
  have hcard_pos : (0 : ℝ) < Nat.card S₀ := by exact_mod_cast h1
  have hq_gt_one : (1 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card
  rw [partialKrawtchoukPseudoprobObj_massTransferStep p hS₀_lt_n]
  linarith [mul_pos (mul_pos hcard_pos (sub_pos.mpr hq_gt_one)) hpS₀_pos]

end MassTransferStep

/-! ### 2. Double Induction, Point-Mass Witness, and Optimal Solution Characterization -/

section CompletenessBounds

/-- Any feasible pseudoprobability supported exclusively on subspaces of maximum dimension $k_0$ is
a true probability distribution. -/
theorem isSubspaceProbDist_of_supp_finrank_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n d ℓ : ℕ} {p : LinearCode F (Fin n) → ℝ}
    (hp : IsKrawtchoukPseudoprobDimFeasible d ℓ p)
    (hsupp : ∀ S : LinearCode F (Fin n), p S ≠ 0 → Module.finrank F S = maxLinearCodeDim F n d) :
    IsSubspaceProbDist p := by
  have hsum : ∑ S : LinearCode F (Fin n), p S = 1 := by
    rw [isKrawtchoukPseudoprobDimFeasible_def] at hp; exact hp.1
  rw [isSubspaceProbDist_iff]
  refine ⟨fun S ↦ ?_, hsum⟩
  by_cases hpS : p S = 0
  · simp [hpS]
  · refine nonneg_of_lt_eq_zero hp fun T hlt ↦ ?_
    by_contra hpT
    have hlt_dim := finrank_lt_of_lt hlt
    rw [hsupp T hpT, hsupp S hpS] at hlt_dim
    exact lt_irrefl _ hlt_dim

/-- Any feasible pseudoprobability supported exclusively on subspaces of dimension $k_0$ has
`krawtchoukPseudoprobObj ℓ` equal to $A_q^{\mathrm{Lin}}(n, d)^\ell$. -/
theorem krawtchoukPseudoprobObj_eq_of_supp_finrank_eq {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {n d ℓ : ℕ} {p : LinearCode F (Fin n) → ℝ}
    (hp : IsKrawtchoukPseudoprobDimFeasible d ℓ p)
    (hsupp : ∀ S : LinearCode F (Fin n), p S ≠ 0 → Module.finrank F S = maxLinearCodeDim F n d) :
    krawtchoukPseudoprobObj ℓ p = (maxLinearCodeSize F n d : ℝ) ^ ℓ := by
  rw [isKrawtchoukPseudoprobDimFeasible_def] at hp
  rw [krawtchoukPseudoprobObj_def]
  have hterm : ∀ S : LinearCode F (Fin n),
      (Nat.card S : ℝ) ^ ℓ * p S = (maxLinearCodeSize F n d : ℝ) ^ ℓ * p S := fun S ↦ by
    by_cases hpS : p S = 0
    · simp [hpS]
    · rw [natCard_linearCode S, hsupp S hpS, ← maxLinearCodeSize_eq_pow_maxLinearCodeDim]
  simp_rw [hterm, ← Finset.mul_sum, hp.1, mul_one]

/-- Any feasible pseudoprobability supported exclusively on subspaces of dimension $k_0$ has
`partialKrawtchoukPseudoprobObj` equal to $A_q^{\mathrm{Lin}}(n, d)$. -/
theorem partialKrawtchoukPseudoprobObj_eq_of_supp_finrank_eq {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {n d ℓ : ℕ} {p : LinearCode F (Fin n) → ℝ}
    (hp : IsKrawtchoukPseudoprobDimFeasible d ℓ p)
    (hsupp : ∀ S : LinearCode F (Fin n), p S ≠ 0 → Module.finrank F S = maxLinearCodeDim F n d) :
    partialKrawtchoukPseudoprobObj p = maxLinearCodeSize F n d := by
  rw [isKrawtchoukPseudoprobDimFeasible_def] at hp
  rw [partialKrawtchoukPseudoprobObj_def]
  have hterm : ∀ S : LinearCode F (Fin n),
      (Nat.card S : ℝ) * p S = (maxLinearCodeSize F n d : ℝ) * p S := fun S ↦ by
    by_cases hpS : p S = 0
    · simp [hpS]
    · rw [natCard_linearCode S, hsupp S hpS, ← maxLinearCodeSize_eq_pow_maxLinearCodeDim]
  simp_rw [hterm, ← Finset.mul_sum, hp.1, mul_one]

private noncomputable def suppFinset {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (p : LinearCode F (Fin n) → ℝ) : Finset (LinearCode F (Fin n)) := by
  classical exact Finset.univ.filter (fun S ↦ p S ≠ 0)

private theorem suppFinset_nonempty {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n d ℓ : ℕ} {p : LinearCode F (Fin n) → ℝ}
    (hp : IsKrawtchoukPseudoprobDimFeasible d ℓ p) :
    (suppFinset p).Nonempty := by
  classical
  rw [isKrawtchoukPseudoprobDimFeasible_def] at hp
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hall : ∀ S : LinearCode F (Fin n), p S = 0 := fun S ↦ by
    by_contra hpS
    have hmem : S ∈ suppFinset p := by simp [suppFinset, hpS]
    exact Finset.notMem_empty S (hemp ▸ hmem)
  have hzero : ∑ S : LinearCode F (Fin n), p S = 0 := by simp [hall]
  linarith [hp.1]

private noncomputable def minSuppDim {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (d : ℕ) (p : LinearCode F (Fin n) → ℝ) : ℕ := by
  classical
  exact if h : (suppFinset p).Nonempty
    then (suppFinset p).inf' h (fun S : LinearCode F (Fin n) ↦ Module.finrank F S)
    else maxLinearCodeDim F n d

private noncomputable def minDimFinset {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (d : ℕ) (p : LinearCode F (Fin n) → ℝ) : Finset (LinearCode F (Fin n)) := by
  classical
  exact (suppFinset p).filter
    (fun S : LinearCode F (Fin n) ↦ Module.finrank F S = minSuppDim d p)

private theorem minSuppDim_le_of_ne_zero {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n d : ℕ} {p : LinearCode F (Fin n) → ℝ} {S : LinearCode F (Fin n)} (hpS : p S ≠ 0) :
    minSuppDim d p ≤ Module.finrank F S := by
  classical
  have hmem : S ∈ suppFinset p := by simp [suppFinset, hpS]
  have hne : (suppFinset p).Nonempty := ⟨S, hmem⟩
  simp only [minSuppDim, hne, ↓reduceDIte]
  exact Finset.inf'_le _ hmem

private theorem finrank_le_maxLinearCodeDim_of_dimFeasible {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {n d ℓ : ℕ} {p : LinearCode F (Fin n) → ℝ}
    (hp : IsKrawtchoukPseudoprobDimFeasible d ℓ p) {S : LinearCode F (Fin n)} (hpS : p S ≠ 0) :
    Module.finrank F S ≤ maxLinearCodeDim F n d := by
  rw [isKrawtchoukPseudoprobDimFeasible_def] at hp
  by_contra hgt
  exact hpS (hp.2.1 S (by omega))

private theorem minSuppDim_le_maxLinearCodeDim {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n d ℓ : ℕ} {p : LinearCode F (Fin n) → ℝ}
    (hp : IsKrawtchoukPseudoprobDimFeasible d ℓ p) :
    minSuppDim d p ≤ maxLinearCodeDim F n d := by
  obtain ⟨S, hS⟩ := suppFinset_nonempty hp
  have hpS : p S ≠ 0 := by classical simpa [suppFinset] using hS
  exact (minSuppDim_le_of_ne_zero hpS).trans (finrank_le_maxLinearCodeDim_of_dimFeasible hp hpS)

private theorem exists_mem_minSuppDim {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n d ℓ : ℕ} {p : LinearCode F (Fin n) → ℝ}
    (hp : IsKrawtchoukPseudoprobDimFeasible d ℓ p) :
    ∃ S₀ : LinearCode F (Fin n), p S₀ ≠ 0 ∧ Module.finrank F S₀ = minSuppDim d p := by
  classical
  have hne := suppFinset_nonempty hp
  obtain ⟨S₀, hS₀_mem, hS₀_eq⟩ :=
    Finset.exists_mem_eq_inf' hne (fun S : LinearCode F (Fin n) ↦ Module.finrank F S)
  exact ⟨S₀, by simpa [suppFinset] using hS₀_mem, by simp [minSuppDim, hne, hS₀_eq]⟩

private theorem dimFeasible_bounds_aux {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n d ℓ : ℕ} (hℓ : n ≤ ℓ) :
    ∀ (gap cnt : ℕ), ∀ {p : LinearCode F (Fin n) → ℝ},
      IsKrawtchoukPseudoprobDimFeasible d ℓ p →
      maxLinearCodeDim F n d - minSuppDim d p = gap →
      (minDimFinset d p).card = cnt →
      krawtchoukPseudoprobObj ℓ p ≤ (maxLinearCodeSize F n d : ℝ) ^ ℓ ∧
        partialKrawtchoukPseudoprobObj p ≤ maxLinearCodeSize F n d ∧
        ((∃ S : LinearCode F (Fin n), p S ≠ 0 ∧ Module.finrank F S ≠ maxLinearCodeDim F n d) →
          krawtchoukPseudoprobObj ℓ p < (maxLinearCodeSize F n d : ℝ) ^ ℓ ∧
            partialKrawtchoukPseudoprobObj p < maxLinearCodeSize F n d) := by
  intro gap
  induction gap using Nat.strong_induction_on with
  | ind gap ih_gap =>
    intro cnt
    induction cnt using Nat.strong_induction_on with
    | ind cnt ih_cnt =>
      intro p hp hgap hcnt
      have hmin_le := minSuppDim_le_maxLinearCodeDim hp
      rcases eq_or_ne gap 0 with rfl | hgap_pos
      · have hmin_eq : minSuppDim d p = maxLinearCodeDim F n d := by omega
        have hsupp : ∀ S : LinearCode F (Fin n), p S ≠ 0 →
            Module.finrank F S = maxLinearCodeDim F n d := fun S hpS ↦
          le_antisymm (finrank_le_maxLinearCodeDim_of_dimFeasible hp hpS)
            (hmin_eq ▸ minSuppDim_le_of_ne_zero hpS)
        refine ⟨(krawtchoukPseudoprobObj_eq_of_supp_finrank_eq hp hsupp).le,
          (partialKrawtchoukPseudoprobObj_eq_of_supp_finrank_eq hp hsupp).le, ?_⟩
        rintro ⟨S, hpS, hne⟩
        exact absurd (hsupp S hpS) hne
      · obtain ⟨S₀, hpS₀, hS₀_dim⟩ := exists_mem_minSuppDim hp
        have hmin : ∀ T, p T ≠ 0 → Module.finrank F S₀ ≤ Module.finrank F T := fun _ hpT ↦
          hS₀_dim ▸ minSuppDim_le_of_ne_zero hpT
        have hdim : Module.finrank F S₀ < maxLinearCodeDim F n d := by omega
        have hp' : IsKrawtchoukPseudoprobDimFeasible d ℓ (massTransferStep p S₀) :=
          isKrawtchoukPseudoprobDimFeasible_massTransferStep hp hℓ hmin hdim
        have hmin_le' : minSuppDim d p ≤ minSuppDim d (massTransferStep p S₀) := by
          obtain ⟨T, hp'T, hT_dim⟩ := exists_mem_minSuppDim hp'
          rw [← hT_dim]
          by_cases h0 : T = S₀
          · subst h0; exact absurd (massTransferStep_self p T) hp'T
          · by_cases hcov : T ∈ coveringSubspaces S₀
            · have := (mem_coveringSubspaces.mp hcov).2; omega
            · rw [massTransferStep_of_ne_of_notMem p h0 hcov] at hp'T
              exact minSuppDim_le_of_ne_zero hp'T
        have hmin'_le_k := minSuppDim_le_maxLinearCodeDim hp'
        have hp'_bounds :
            krawtchoukPseudoprobObj ℓ (massTransferStep p S₀) ≤
                (maxLinearCodeSize F n d : ℝ) ^ ℓ ∧
              partialKrawtchoukPseudoprobObj (massTransferStep p S₀) ≤
                maxLinearCodeSize F n d := by
          rcases lt_or_eq_of_le hmin_le' with hlt_min | heq_min
          · have hres := ih_gap _ (by omega) (minDimFinset d (massTransferStep p S₀)).card
              hp' rfl rfl
            exact ⟨hres.1, hres.2.1⟩
          · have hcnt'_lt : (minDimFinset d (massTransferStep p S₀)).card < cnt := by
              classical
              rw [← hcnt]
              have hS₀_in : S₀ ∈ minDimFinset d p := by
                simp [minDimFinset, suppFinset, hpS₀, hS₀_dim]
              have hsub : minDimFinset d (massTransferStep p S₀) ⊆
                  (minDimFinset d p).erase S₀ := fun T hT ↦ by
                simp only [minDimFinset, Finset.mem_filter, suppFinset, Finset.mem_univ,
                  true_and, ← heq_min] at hT
                have hne0 : T ≠ S₀ := by rintro rfl; exact hT.1 (massTransferStep_self p T)
                have hnot_cov : T ∉ coveringSubspaces S₀ := fun hcov ↦ by
                  have := (mem_coveringSubspaces.mp hcov).2; omega
                have hpT : p T ≠ 0 := by
                  have h1 := hT.1
                  rwa [massTransferStep_of_ne_of_notMem p hne0 hnot_cov] at h1
                simp [minDimFinset, Finset.mem_erase, hne0, suppFinset, hpT, hT.2]
              exact (Finset.card_le_card hsub).trans_lt (Finset.card_erase_lt_of_mem hS₀_in)
            have hres := ih_cnt _ hcnt'_lt hp' (by omega) rfl
            exact ⟨hres.1, hres.2.1⟩
        have hlt1 :=
          (krawtchoukPseudoprobObj_lt_massTransferStep hp hℓ hpS₀ hmin hdim).trans_le hp'_bounds.1
        have hlt2 :=
          (partialKrawtchoukPseudoprobObj_lt_massTransferStep hp hpS₀ hmin hdim).trans_le
            hp'_bounds.2
        exact ⟨hlt1.le, hlt2.le, fun _ ↦ ⟨hlt1, hlt2⟩⟩

/-- For $\ell \ge n$, every feasible solution $p$ of the dimension-weakened Krawtchouk
pseudoprobability program satisfies
$\sum_{S \le F^n} |S|^\ell p(S) \le A_q^{\mathrm{Lin}}(n, d)^\ell$. -/
theorem krawtchoukPseudoprobObj_le_of_dimFeasible {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {n d ℓ : ℕ} {p : LinearCode F (Fin n) → ℝ} (hℓ : n ≤ ℓ)
    (hp : IsKrawtchoukPseudoprobDimFeasible d ℓ p) :
    krawtchoukPseudoprobObj ℓ p ≤ (maxLinearCodeSize F n d : ℝ) ^ ℓ :=
  (dimFeasible_bounds_aux hℓ _ _ hp rfl rfl).1

/-- For $\ell \ge n$, every feasible solution $p$ of the dimension-weakened Krawtchouk
pseudoprobability program satisfies
$\sum_{S \le F^n} |S|\,p(S) \le A_q^{\mathrm{Lin}}(n, d)$. -/
theorem partialKrawtchoukPseudoprobObj_le_of_dimFeasible {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {n d ℓ : ℕ} {p : LinearCode F (Fin n) → ℝ} (hℓ : n ≤ ℓ)
    (hp : IsKrawtchoukPseudoprobDimFeasible d ℓ p) :
    partialKrawtchoukPseudoprobObj p ≤ maxLinearCodeSize F n d :=
  (dimFeasible_bounds_aux hℓ _ _ hp rfl rfl).2.1

/-- For $\ell \ge n$, any feasible pseudoprobability $p$ whose support is not contained in the
maximum-dimension layer $\dim_F S = k_0$ has objective strictly below both
$A_q^{\mathrm{Lin}}(n, d)^\ell$ and $A_q^{\mathrm{Lin}}(n, d)$. -/
theorem obj_lt_of_dimFeasible_of_exists_finrank_ne {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {n d ℓ : ℕ} {p : LinearCode F (Fin n) → ℝ} (hℓ : n ≤ ℓ)
    (hp : IsKrawtchoukPseudoprobDimFeasible d ℓ p)
    (hex : ∃ S : LinearCode F (Fin n), p S ≠ 0 ∧ Module.finrank F S ≠ maxLinearCodeDim F n d) :
    krawtchoukPseudoprobObj ℓ p < (maxLinearCodeSize F n d : ℝ) ^ ℓ ∧
      partialKrawtchoukPseudoprobObj p < maxLinearCodeSize F n d :=
  (dimFeasible_bounds_aux hℓ _ _ hp rfl rfl).2.2 hex

/-- Point-mass probability distribution $\mathbf{1}[S = C]$ supported on a single linear code
$C \le F^n$. -/
noncomputable def subspacePointMass {F : Type*} [Field F] {n : ℕ}
    (C S : LinearCode F (Fin n)) : ℝ := by
  classical exact if S = C then 1 else 0

theorem subspacePointMass_def {F : Type*} [Field F] {n : ℕ}
    (C S : LinearCode F (Fin n)) :
    subspacePointMass C S = (by classical exact if S = C then 1 else 0) := by
  rfl

@[simp]
theorem subspacePointMass_self {F : Type*} [Field F] {n : ℕ}
    (C : LinearCode F (Fin n)) :
    subspacePointMass C C = 1 := by
  classical simp [subspacePointMass]

@[simp]
theorem subspacePointMass_of_ne {F : Type*} [Field F] {n : ℕ}
    {C S : LinearCode F (Fin n)} (h : S ≠ C) :
    subspacePointMass C S = 0 := by
  classical simp [subspacePointMass, h]

private theorem subspacePointMass_nonneg {F : Type*} [Field F] {n : ℕ}
    (C S : LinearCode F (Fin n)) :
    0 ≤ subspacePointMass C S := by
  by_cases h : S = C <;> simp [h]

@[simp]
theorem sum_subspacePointMass {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (C : LinearCode F (Fin n)) :
    ∑ S : LinearCode F (Fin n), subspacePointMass C S = 1 := by
  refine (Finset.sum_eq_single C (fun _ _ hne ↦ subspacePointMass_of_ne hne)
    (fun hnot ↦ absurd (Finset.mem_univ C) hnot)).trans (subspacePointMass_self C)

/-- Point-mass indicator `subspacePointMass C` is a probability distribution on subspaces. -/
theorem isSubspaceProbDist_pointMass {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (C : LinearCode F (Fin n)) :
    IsSubspaceProbDist (subspacePointMass C) :=
  isSubspaceProbDist_iff.mpr ⟨subspacePointMass_nonneg C, sum_subspacePointMass C⟩

@[simp]
theorem krawtchoukPseudoprobObj_pointMass {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (ℓ : ℕ) (C : LinearCode F (Fin n)) :
    krawtchoukPseudoprobObj ℓ (subspacePointMass C) = (Nat.card C : ℝ) ^ ℓ := by
  rw [krawtchoukPseudoprobObj_def]
  exact (Finset.sum_eq_single C (fun _ _ hne ↦ by simp [hne])
    (fun hnot ↦ absurd (Finset.mem_univ C) hnot)).trans (by simp)

@[simp]
theorem partialKrawtchoukPseudoprobObj_pointMass {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (C : LinearCode F (Fin n)) :
    partialKrawtchoukPseudoprobObj (subspacePointMass C) = Nat.card C := by
  rw [partialKrawtchoukPseudoprobObj_def]
  exact (Finset.sum_eq_single C (fun _ _ hne ↦ by simp [hne])
    (fun hnot ↦ absurd (Finset.mem_univ C) hnot)).trans (by simp)

/-- For any linear code $C \le F^n$ of minimum distance at least $d$, the point-mass distribution
on $C$ is feasible for the distance-constrained Krawtchouk pseudoprobability program. -/
theorem HasMinDistAtLeast.isKrawtchoukPseudoprobOrigFeasible_pointMass
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n d ℓ : ℕ}
    {C : LinearCode F (Fin n)} (hC : HasMinDistAtLeast d C) :
    IsKrawtchoukPseudoprobOrigFeasible d ℓ (subspacePointMass C) := by
  rw [isKrawtchoukPseudoprobOrigFeasible_def]
  refine ⟨sum_subspacePointMass C, fun S hex ↦ ?_,
    fun _ ↦ Finset.sum_nonneg fun S _ ↦ mul_nonneg (by positivity) (subspacePointMass_nonneg C S),
    fun _ ↦ Finset.sum_nonneg fun S _ ↦ subspacePointMass_nonneg C S⟩
  by_cases hSC : S = C
  · subst hSC; exact absurd hC (not_hasMinDistAtLeast_iff.mpr hex)
  · exact subspacePointMass_of_ne hSC

/-- For any subspace $C \le F^n$ with $\dim_F C \le k_0$, the point-mass distribution on $C$ is
feasible for the dimension-weakened Krawtchouk pseudoprobability program. -/
theorem isKrawtchoukPseudoprobDimFeasible_pointMass
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n d ℓ : ℕ}
    {C : LinearCode F (Fin n)} (hC : Module.finrank F C ≤ maxLinearCodeDim F n d) :
    IsKrawtchoukPseudoprobDimFeasible d ℓ (subspacePointMass C) := by
  rw [isKrawtchoukPseudoprobDimFeasible_def]
  refine ⟨sum_subspacePointMass C, fun S hgt ↦ subspacePointMass_of_ne (by rintro rfl; omega),
    fun _ ↦ Finset.sum_nonneg fun S _ ↦ mul_nonneg (by positivity) (subspacePointMass_nonneg C S),
    fun _ ↦ Finset.sum_nonneg fun S _ ↦ subspacePointMass_nonneg C S⟩

/-- For any linear code $C \le F^n$ of minimum distance at least $d$, the point-mass distribution
on $C$ is feasible for the distance-constrained partial Krawtchouk pseudoprobability program. -/
theorem HasMinDistAtLeast.isPartialKrawtchoukPseudoprobOrigFeasible_pointMass
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n d ℓ : ℕ}
    {C : LinearCode F (Fin n)} (hC : HasMinDistAtLeast d C) :
    IsPartialKrawtchoukPseudoprobOrigFeasible d ℓ (subspacePointMass C) := by
  rw [isPartialKrawtchoukPseudoprobOrigFeasible_def]
  refine ⟨sum_subspacePointMass C, fun S hex ↦ ?_,
    fun _ _ _ _ _ _ _ ↦
      Finset.sum_nonneg fun S _ ↦ mul_nonneg (by positivity) (subspacePointMass_nonneg C S),
    fun _ ↦ Finset.sum_nonneg fun S _ ↦ subspacePointMass_nonneg C S⟩
  by_cases hSC : S = C
  · subst hSC; exact absurd hC (not_hasMinDistAtLeast_iff.mpr hex)
  · exact subspacePointMass_of_ne hSC

/-- Every feasible solution of the distance-constrained Krawtchouk pseudoprobability program has
support contained in codes of minimum distance at least $d$. -/
theorem IsKrawtchoukPseudoprobOrigFeasible.hasMinDistAtLeast_of_ne_zero
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n d ℓ : ℕ}
    {p : LinearCode F (Fin n) → ℝ} (hp : IsKrawtchoukPseudoprobOrigFeasible d ℓ p)
    {S : LinearCode F (Fin n)} (hpS : p S ≠ 0) :
    HasMinDistAtLeast d S := by
  rw [isKrawtchoukPseudoprobOrigFeasible_def] at hp
  by_contra hnot
  exact hpS (hp.2.1 S (not_hasMinDistAtLeast_iff.mp hnot))

private theorem origFeasible_to_dimFeasible
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n d ℓ : ℕ}
    {p : LinearCode F (Fin n) → ℝ} (hp : IsKrawtchoukPseudoprobOrigFeasible d ℓ p) :
    IsKrawtchoukPseudoprobDimFeasible d ℓ p := by
  have hdist : ∀ S, p S ≠ 0 → HasMinDistAtLeast d S := fun _ ↦ hp.hasMinDistAtLeast_of_ne_zero
  rw [isKrawtchoukPseudoprobOrigFeasible_def] at hp
  rw [isKrawtchoukPseudoprobDimFeasible_def]
  refine ⟨hp.1, fun S hgt ↦ ?_, hp.2.2.1, hp.2.2.2⟩
  by_contra hpS
  exact absurd (hdist S hpS).finrank_le_maxLinearCodeDim (by omega)

/-- For $\ell \ge n$, every feasible solution of the distance-constrained partial Krawtchouk
pseudoprobability program is feasible for the distance-constrained Krawtchouk pseudoprobability
program. -/
theorem IsPartialKrawtchoukPseudoprobOrigFeasible.to_origFeasible
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n d ℓ : ℕ}
    {p : LinearCode F (Fin n) → ℝ} (hℓ : n ≤ ℓ)
    (hp : IsPartialKrawtchoukPseudoprobOrigFeasible d ℓ p) :
    IsKrawtchoukPseudoprobOrigFeasible d ℓ p := by
  rw [isPartialKrawtchoukPseudoprobOrigFeasible_def] at hp
  rw [isKrawtchoukPseudoprobOrigFeasible_def]
  refine ⟨hp.1, hp.2.1, fun U ↦ ?_, hp.2.2.2⟩
  have hIcc : subspacesIcc (⊥ : LinearCode F (Fin n)) U = subspacesLe U := by ext; simp
  rw [← hIcc]
  exact hp.2.2.1 ⊥ U ℓ bot_le (by omega) le_rfl (by simp)

private theorem exists_code_maxSize (F : Type*) [Field F] [Finite F] [DecidableEq F] (n d : ℕ) :
    ∃ C : LinearCode F (Fin n), HasMinDistAtLeast d C ∧
      Module.finrank F C = maxLinearCodeDim F n d ∧ Nat.card C = maxLinearCodeSize F n d := by
  let _ : Fintype F := Fintype.ofFinite F
  obtain ⟨C, hC_dist, hC_dim⟩ := exists_linearCode_finrank_eq_maxLinearCodeDim F n d
  refine ⟨C, hC_dist, hC_dim, ?_⟩
  rw [natCard_linearCode, hC_dim, maxLinearCodeSize_eq_pow_maxLinearCodeDim]

private theorem csSup_eq_of_mem_of_le {S : Set ℝ} {M : ℝ} (hmem : M ∈ S)
    (hub : ∀ v ∈ S, v ≤ M) : sSup S = M :=
  le_antisymm (csSup_le ⟨M, hmem⟩ hub) (le_csSup ⟨M, hub⟩ hmem)

/-- For $\ell \ge n$, the optimal value of the dimension-weakened Krawtchouk pseudoprobability
program equals $A_q^{\mathrm{Lin}}(n, d)^\ell$. -/
theorem krawtchoukPseudoprobDimVal_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n d ℓ : ℕ} (hℓ : n ≤ ℓ) :
    krawtchoukPseudoprobDimVal F n d ℓ = (maxLinearCodeSize F n d : ℝ) ^ ℓ := by
  rw [krawtchoukPseudoprobDimVal_def]
  obtain ⟨C, -, hC_dim, hC_card⟩ := exists_code_maxSize F n d
  refine csSup_eq_of_mem_of_le
    ⟨subspacePointMass C, isKrawtchoukPseudoprobDimFeasible_pointMass hC_dim.le,
      by simp [hC_card]⟩ ?_
  rintro v ⟨p, hp, rfl⟩
  exact krawtchoukPseudoprobObj_le_of_dimFeasible hℓ hp

/-- For $\ell \ge n$, the optimal value of the distance-constrained Krawtchouk pseudoprobability
program equals $A_q^{\mathrm{Lin}}(n, d)^\ell$. -/
theorem krawtchoukPseudoprobOrigVal_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n d ℓ : ℕ} (hℓ : n ≤ ℓ) :
    krawtchoukPseudoprobOrigVal F n d ℓ = (maxLinearCodeSize F n d : ℝ) ^ ℓ := by
  rw [krawtchoukPseudoprobOrigVal_def]
  obtain ⟨C, hC_dist, -, hC_card⟩ := exists_code_maxSize F n d
  refine csSup_eq_of_mem_of_le
    ⟨subspacePointMass C, hC_dist.isKrawtchoukPseudoprobOrigFeasible_pointMass,
      by simp [hC_card]⟩ ?_
  rintro v ⟨p, hp, rfl⟩
  exact krawtchoukPseudoprobObj_le_of_dimFeasible hℓ (origFeasible_to_dimFeasible hp)

/-- For $\ell \ge n$, the optimal value of the dimension-weakened full-Fourier partial Krawtchouk
pseudoprobability program equals $A_q^{\mathrm{Lin}}(n, d)$. -/
theorem fullKrawtchoukPseudoprobDimVal_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n d ℓ : ℕ} (hℓ : n ≤ ℓ) :
    fullKrawtchoukPseudoprobDimVal F n d ℓ = maxLinearCodeSize F n d := by
  rw [fullKrawtchoukPseudoprobDimVal_def]
  obtain ⟨C, -, hC_dim, hC_card⟩ := exists_code_maxSize F n d
  have hpm : IsFullKrawtchoukPseudoprobDimFeasible d ℓ (subspacePointMass C) := by
    rw [isFullKrawtchoukPseudoprobDimFeasible_def]
    exact isKrawtchoukPseudoprobDimFeasible_pointMass hC_dim.le
  refine csSup_eq_of_mem_of_le ⟨subspacePointMass C, hpm, by simp [hC_card]⟩ ?_
  rintro v ⟨p, hp, rfl⟩
  rw [isFullKrawtchoukPseudoprobDimFeasible_def] at hp
  exact partialKrawtchoukPseudoprobObj_le_of_dimFeasible hℓ hp

/-- For $\ell \ge n$, the optimal value of the distance-constrained partial Krawtchouk
pseudoprobability program equals $A_q^{\mathrm{Lin}}(n, d)$. -/
theorem partialKrawtchoukPseudoprobOrigVal_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n d ℓ : ℕ} (hℓ : n ≤ ℓ) :
    partialKrawtchoukPseudoprobOrigVal F n d ℓ = maxLinearCodeSize F n d := by
  rw [partialKrawtchoukPseudoprobOrigVal_def]
  obtain ⟨C, hC_dist, -, hC_card⟩ := exists_code_maxSize F n d
  refine csSup_eq_of_mem_of_le
    ⟨subspacePointMass C, hC_dist.isPartialKrawtchoukPseudoprobOrigFeasible_pointMass,
      by simp [hC_card]⟩ ?_
  rintro v ⟨p, hp, rfl⟩
  exact partialKrawtchoukPseudoprobObj_le_of_dimFeasible hℓ
    (origFeasible_to_dimFeasible (hp.to_origFeasible hℓ))

/-- For $\ell \ge n$, every optimal solution of the dimension-weakened Krawtchouk
pseudoprobability program is a probability distribution supported exclusively on subspaces of
dimension $k_0$. -/
theorem isSubspaceProbDist_of_krawtchoukPseudoprobDimOptimal
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n d ℓ : ℕ}
    {p : LinearCode F (Fin n) → ℝ} (hℓ : n ≤ ℓ)
    (hp : IsKrawtchoukPseudoprobDimOptimal d ℓ p) :
    IsSubspaceProbDist p ∧
      ∀ S : LinearCode F (Fin n), p S ≠ 0 → Module.finrank F S = maxLinearCodeDim F n d := by
  rw [isKrawtchoukPseudoprobDimOptimal_def] at hp
  rcases hp with ⟨hp_feas, hp_opt⟩
  obtain ⟨C, -, hC_dim, hC_card⟩ := exists_code_maxSize F n d
  have hge : (maxLinearCodeSize F n d : ℝ) ^ ℓ ≤ krawtchoukPseudoprobObj ℓ p := by
    simpa [hC_card] using
      hp_opt (subspacePointMass C) (isKrawtchoukPseudoprobDimFeasible_pointMass hC_dim.le)
  have hsupp : ∀ S, p S ≠ 0 → Module.finrank F S = maxLinearCodeDim F n d := fun S hpS ↦ by
    by_contra hne
    linarith [(obj_lt_of_dimFeasible_of_exists_finrank_ne hℓ hp_feas ⟨S, hpS, hne⟩).1]
  exact ⟨isSubspaceProbDist_of_supp_finrank_eq hp_feas hsupp, hsupp⟩

/-- For $\ell \ge n$, every optimal solution of the distance-constrained Krawtchouk
pseudoprobability program is also optimal for the dimension-weakened program. -/
theorem IsKrawtchoukPseudoprobOrigOptimal.to_dimOptimal
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n d ℓ : ℕ}
    {p : LinearCode F (Fin n) → ℝ} (hℓ : n ≤ ℓ)
    (hp : IsKrawtchoukPseudoprobOrigOptimal d ℓ p) :
    IsKrawtchoukPseudoprobDimOptimal d ℓ p := by
  rw [isKrawtchoukPseudoprobOrigOptimal_def] at hp
  rcases hp with ⟨hp_feas, hp_opt⟩
  rw [isKrawtchoukPseudoprobDimOptimal_def]
  refine ⟨origFeasible_to_dimFeasible hp_feas, fun q hq ↦ ?_⟩
  obtain ⟨C, hC_dist, -, hC_card⟩ := exists_code_maxSize F n d
  have hge : (maxLinearCodeSize F n d : ℝ) ^ ℓ ≤ krawtchoukPseudoprobObj ℓ p := by
    simpa [hC_card] using
      hp_opt (subspacePointMass C) hC_dist.isKrawtchoukPseudoprobOrigFeasible_pointMass
  exact (krawtchoukPseudoprobObj_le_of_dimFeasible hℓ hq).trans hge

/-- For $\ell \ge n$, every optimal solution of the distance-constrained Krawtchouk
pseudoprobability program is a probability distribution supported exclusively on subspaces of
dimension $k_0$. -/
theorem isSubspaceProbDist_of_krawtchoukPseudoprobOrigOptimal
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n d ℓ : ℕ}
    {p : LinearCode F (Fin n) → ℝ} (hℓ : n ≤ ℓ)
    (hp : IsKrawtchoukPseudoprobOrigOptimal d ℓ p) :
    IsSubspaceProbDist p ∧
      ∀ S : LinearCode F (Fin n), p S ≠ 0 → Module.finrank F S = maxLinearCodeDim F n d :=
  isSubspaceProbDist_of_krawtchoukPseudoprobDimOptimal hℓ (hp.to_dimOptimal hℓ)

/-- For $\ell \ge n$, every optimal solution of the dimension-weakened full-Fourier partial
Krawtchouk pseudoprobability program is a probability distribution supported exclusively on
subspaces of dimension $k_0$. -/
theorem isSubspaceProbDist_of_fullKrawtchoukPseudoprobDimOptimal
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n d ℓ : ℕ}
    {p : LinearCode F (Fin n) → ℝ} (hℓ : n ≤ ℓ)
    (hp : IsFullKrawtchoukPseudoprobDimOptimal d ℓ p) :
    IsSubspaceProbDist p ∧
      ∀ S : LinearCode F (Fin n), p S ≠ 0 → Module.finrank F S = maxLinearCodeDim F n d := by
  rw [isFullKrawtchoukPseudoprobDimOptimal_def, isFullKrawtchoukPseudoprobDimFeasible_def] at hp
  rcases hp with ⟨hp_feas, hp_opt⟩
  obtain ⟨C, -, hC_dim, hC_card⟩ := exists_code_maxSize F n d
  have hpm : IsFullKrawtchoukPseudoprobDimFeasible d ℓ (subspacePointMass C) := by
    rw [isFullKrawtchoukPseudoprobDimFeasible_def]
    exact isKrawtchoukPseudoprobDimFeasible_pointMass hC_dim.le
  have hge : (maxLinearCodeSize F n d : ℝ) ≤ partialKrawtchoukPseudoprobObj p := by
    simpa [hC_card] using hp_opt (subspacePointMass C) hpm
  have hsupp : ∀ S, p S ≠ 0 → Module.finrank F S = maxLinearCodeDim F n d := fun S hpS ↦ by
    by_contra hne
    linarith [(obj_lt_of_dimFeasible_of_exists_finrank_ne hℓ hp_feas ⟨S, hpS, hne⟩).2]
  exact ⟨isSubspaceProbDist_of_supp_finrank_eq hp_feas hsupp, hsupp⟩

end CompletenessBounds

end Papers.arxiv_2211_01248
