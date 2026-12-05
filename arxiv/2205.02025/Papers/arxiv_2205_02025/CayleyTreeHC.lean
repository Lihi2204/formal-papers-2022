module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. M. Khakimov, M. T. Makhammadaliev, U. A.
   Rozikov, "Gibbs measures for HC-model with a countable set of spin values on a Cayley tree",
   arXiv:2205.02025 (v1), https://arxiv.org/abs/2205.02025v1, DOI:
   https://doi.org/10.1007/s11040-023-09453-w. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import PaperLib.GroupTheory.GeometricGroupTheory.InvolutionCayleyTree
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Topology.Algebra.InfiniteSum.Constructions

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Cayley Trees, Group Representation $G_k$, Countable-Spin Hard-Core Model, and Boundary Laws

Foundational objects and boundary-law equations from Section 2 (`lines 229–407`) and Section 4
(`lines 563–589`) of R. M. Khakimov, M. T. Makhammadaliev, and U. A. Rozikov, *Gibbs measures for
HC-model with a countable set of spin values on a Cayley tree* (`arXiv:2205.02025v1`), proved under
standard Lean axioms.

## Main declarations

* **Spin space $\mathbb{Z}$ and $\mathbb{Z}_0$**: `SpinNonzero`, `spinEquivOption`, `posSpin`,
  `negSpin`, `spinNonzeroEquivSum`, `summable_int_iff_summable_spinNonzero`,
  `tsum_int_eq_zero_add_spinNonzero`, `summable_spinNonzero_iff`, `tsum_spinNonzero_eq_add`.
* **Constraint graph $G$ (`Fig. 1`) & admissibility**: `hcAdj`, `hcAdjMatrix`, `IsHCAdmissible`,
  `IsHCAdmissibleOn`, `IsPositiveActivity`, `IsNormalizedActivity`, `hcFiniteVolumeHamiltonian`.
* **Cayley trees $\Gamma^k$ & group $G_k$**: `IsCayleyTree`, `cayleyShell`, `cayleyBall`,
  `cayleySuccessors`, `card_cayleySuccessors_root`, `card_cayleySuccessors_of_ne`,
  `card_neighborFinset_erase`, `CayleyGroup`, `cayleyGen`, `cayleyWordLength`, `evenWordSubgroup`,
  `cayleyGroupGraph`, `cayleyGen_mul_self`, `cayleyGen_injective`, `cayleyWordLength_one`,
  `cayleyWordLength_gen`, `mem_evenWordSubgroup_iff`, `cayleyGroupGraph_adj_iff`,
  `cayleyGroupGraph_adj_parity_iff`, `isRegularOfDegree_cayleyGroupGraph`,
  `isCayleyTree_cayleyGroupGraph`.
* **Boundary laws (`Definition 1`, `Definition 2`, `Remark 2(b)`, `Remark 3`)**: `IsBoundaryLaw`,
  `IsNormalisableBoundaryLaw`, `IsNormalizedBoundaryLaw`, `IsHeightPeriodicBoundaryLaw`,
  `IsTranslationInvariantBoundaryLaw`, `IsSubgroupPeriodicBoundaryLaw`, `normalizeBoundaryLaw`,
  `isNormalizedBoundaryLaw_normalizeBoundaryLaw`, `isBoundaryLaw_normalizeBoundaryLaw`,
  `isNormalisableBoundaryLaw_normalizeBoundaryLaw`,
  `isTranslationInvariantBoundaryLaw_normalizeBoundaryLaw`,
  `isSubgroupPeriodicBoundaryLaw_normalizeBoundaryLaw`, `isBoundaryLaw_hc_iff`,
  `summable_rpow_of_summable_nonneg`, `isNormalisableBoundaryLaw_of_summable_activity`,
  `summable_activity_of_isNormalisableBoundaryLaw`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set SimpleGraph
open scoped BigOperators Topology

namespace Papers.arxiv_2205_02025

/-! ### Nonzero spin index set $\mathbb{Z}_0 = \mathbb{Z} \setminus \{0\}$ -/

/-- The countable set $\mathbb{Z}_0 = \mathbb{Z} \setminus \{0\}$ of occupied spin values. -/
abbrev SpinNonzero : Type := {i : ℤ // i ≠ 0}

/-- Canonical equivalence `ℤ ≃ Option SpinNonzero` separating the vacant spin `0` from
occupied spins `ℤ₀`. -/
def spinEquivOption : ℤ ≃ Option SpinNonzero where
  toFun i := if hi : i = 0 then none else some ⟨i, hi⟩
  invFun
    | none => 0
    | some j => j.1
  left_inv i := by by_cases hi : i = 0 <;> simp [hi]
  right_inv
    | none => rfl
    | some j => by simp [j.2]

/-- Positive occupied spin `n + 1 ∈ ℤ₀` (`n : ℕ`). -/
def posSpin (n : ℕ) : SpinNonzero := ⟨(n + 1 : ℤ), by omega⟩

/-- Negative occupied spin `-(n + 1) ∈ ℤ₀` (`n : ℕ`). -/
def negSpin (n : ℕ) : SpinNonzero := ⟨-((n + 1 : ℤ)), by omega⟩

@[simp, grind =] theorem posSpin_val (n : ℕ) : (posSpin n).1 = (n + 1 : ℤ) := rfl
@[simp, grind =] theorem negSpin_val (n : ℕ) : (negSpin n).1 = -((n + 1 : ℤ)) := rfl

/-- Canonical equivalence `SpinNonzero ≃ ℕ ⊕ ℕ` splitting $\mathbb{Z}_0$ into positive spins
`1, 2, …` and negative spins `-1, -2, …`. -/
def spinNonzeroEquivSum : SpinNonzero ≃ ℕ ⊕ ℕ where
  toFun j :=
    if 0 < j.1 then Sum.inl (j.1 - 1).toNat
    else Sum.inr (-j.1 - 1).toNat
  invFun
    | Sum.inl n => posSpin n
    | Sum.inr n => negSpin n
  left_inv j := by
    ext
    rcases j with ⟨i, hi⟩
    dsimp only
    split_ifs <;> simp <;> omega
  right_inv
    | Sum.inl n => by
      have hp : 0 < (n : ℤ) + 1 := by omega
      simp [posSpin, hp]
    | Sum.inr n => by simp [negSpin]

@[simp, grind =] theorem spinNonzeroEquivSum_symm_inl (n : ℕ) :
    spinNonzeroEquivSum.symm (Sum.inl n) = posSpin n := rfl
@[simp, grind =] theorem spinNonzeroEquivSum_symm_inr (n : ℕ) :
    spinNonzeroEquivSum.symm (Sum.inr n) = negSpin n := rfl

theorem summable_int_iff_summable_spinNonzero {f : ℤ → ℝ} :
    Summable f ↔ Summable (fun j : SpinNonzero ↦ f j.1) := by
  have hfin : ({i : ℤ | i ≠ 0}ᶜ).Finite :=
    (Set.finite_singleton (0 : ℤ)).subset fun x hx ↦ by simp_all
  exact ⟨fun h ↦ ((summable_subtype_and_compl (s := {i : ℤ | i ≠ 0})).mpr h).1,
    fun h ↦ (summable_subtype_and_compl (s := {i : ℤ | i ≠ 0})).mp ⟨h, hfin.summable f⟩⟩

theorem tsum_int_eq_zero_add_spinNonzero {f : ℤ → ℝ}
    (hf : Summable (fun j : SpinNonzero ↦ f j.1)) :
    ∑' i : ℤ, f i = f 0 + ∑' j : SpinNonzero, f j.1 := by
  have hfin : ({i : ℤ | i ≠ 0}ᶜ).Finite :=
    (Set.finite_singleton (0 : ℤ)).subset fun x hx ↦ by simp_all
  have h : ∑' j : SpinNonzero, f j.1 + ∑' x : ({i : ℤ | i ≠ 0}ᶜ : Set ℤ), f x.1 = ∑' i : ℤ, f i :=
    hf.tsum_add_tsum_compl (hfin.summable f)
  have h0 : ∑' x : ({i : ℤ | i ≠ 0}ᶜ : Set ℤ), f x.1 = f 0 := by
    rw [tsum_eq_single (⟨0, by simp⟩ : ({i : ℤ | i ≠ 0}ᶜ : Set ℤ))]
    rintro ⟨x, hx⟩ hne
    exact absurd (Subtype.ext (by simpa using hx)) hne
  linarith

theorem summable_spinNonzero_iff {f : SpinNonzero → ℝ} :
    Summable f ↔
      Summable (fun n : ℕ ↦ f (posSpin n)) ∧ Summable (fun n : ℕ ↦ f (negSpin n)) := by
  rw [← spinNonzeroEquivSum.symm.summable_iff]
  exact ⟨fun h ↦ ⟨h.comp_injective Sum.inl_injective, h.comp_injective Sum.inr_injective⟩,
    fun ⟨h1, h2⟩ ↦ Summable.sum _ h1 h2⟩

theorem tsum_spinNonzero_eq_add {f : SpinNonzero → ℝ}
    (hpos : Summable (fun n : ℕ ↦ f (posSpin n)))
    (hneg : Summable (fun n : ℕ ↦ f (negSpin n))) :
    ∑' j : SpinNonzero, f j = (∑' n : ℕ, f (posSpin n)) + (∑' n : ℕ, f (negSpin n)) := by
  rw [← spinNonzeroEquivSum.symm.tsum_eq]
  exact hpos.tsum_sum hneg

/-! ### Hard-core constraint graph $G$ (`Fig. 1`) and $G$-admissible configurations -/

/-- Adjacency relation of the countable star-with-loop hard-core graph $G$ on $\mathbb{Z}$
(`Fig. 1`, `graf.eps`): $0$ has a self-loop and is adjacent to every $i \in \mathbb{Z}$, while no
two nonzero spins $i, j \in \mathbb{Z}_0$ are adjacent. -/
def hcAdj (i j : ℤ) : Prop := i = 0 ∨ j = 0

instance instDecidableRelHcAdj : DecidableRel hcAdj :=
  fun i j ↦ inferInstanceAs (Decidable (i = 0 ∨ j = 0))

theorem hcAdj_def (i j : ℤ) : hcAdj i j = (i = 0 ∨ j = 0) := rfl
@[simp] theorem hcAdj_iff {i j : ℤ} : hcAdj i j ↔ i = 0 ∨ j = 0 := Iff.rfl
theorem hcAdj_comm {i j : ℤ} : hcAdj i j ↔ hcAdj j i := or_comm
theorem hcAdj_zero_left (j : ℤ) : hcAdj 0 j := Or.inl rfl
theorem hcAdj_zero_right (i : ℤ) : hcAdj i 0 := Or.inr rfl
theorem hcAdj_iff_mul_eq_zero {i j : ℤ} : hcAdj i j ↔ i * j = 0 := by
  rw [hcAdj_iff, mul_eq_zero]

/-- Real-valued adjacency indicator $a^G_{ij} \in \{0, 1\}$ of the constraint graph $G$. -/
def hcAdjMatrix (i j : ℤ) : ℝ := if hcAdj i j then 1 else 0

theorem hcAdjMatrix_def (i j : ℤ) : hcAdjMatrix i j = if hcAdj i j then 1 else 0 := rfl
theorem hcAdjMatrix_apply (i j : ℤ) : hcAdjMatrix i j = if hcAdj i j then 1 else 0 := rfl
@[simp, grind =] theorem hcAdjMatrix_zero_left (j : ℤ) : hcAdjMatrix 0 j = 1 := by
  simp [hcAdjMatrix]
@[simp, grind =] theorem hcAdjMatrix_zero_right (i : ℤ) : hcAdjMatrix i 0 = 1 := by
  simp [hcAdjMatrix]
@[simp, grind =] theorem hcAdjMatrix_of_ne {i j : ℤ} (hi : i ≠ 0) (hj : j ≠ 0) :
    hcAdjMatrix i j = 0 := by simp [hcAdjMatrix, hcAdj, hi, hj]

/-- A spin configuration $\sigma : V \to \mathbb{Z}$ is **$G$-admissible** ($\sigma \in \Omega^G$)
if $\{\sigma(x), \sigma(y)\}$ is an edge of $G$ for every nearest-neighbor pair in $\Gamma$. -/
def IsHCAdmissible {V : Type*} (Γ : SimpleGraph V) (σ : V → ℤ) : Prop :=
  ∀ x y : V, Γ.Adj x y → hcAdj (σ x) (σ y)

/-- Finite-volume $G$-admissibility ($\sigma \in \Omega^G_\Lambda$) on $\Lambda \subseteq V$. -/
def IsHCAdmissibleOn {V : Type*} (Γ : SimpleGraph V) (Λ : Set V) (σ : V → ℤ) : Prop :=
  ∀ x ∈ Λ, ∀ y ∈ Λ, Γ.Adj x y → hcAdj (σ x) (σ y)

/-- Positivity of vertex activities $\lambda : \mathbb{Z} \to (0, \infty)$. -/
def IsPositiveActivity (lam : ℤ → ℝ) : Prop := ∀ i : ℤ, 0 < lam i

/-- Positive activity normalized at the vacant spin by $\lambda_0 = 1$. -/
def IsNormalizedActivity (lam : ℤ → ℝ) : Prop := IsPositiveActivity lam ∧ lam 0 = 1

/-- Finite-volume Hamiltonian $H^\lambda_{G, \Lambda}(\sigma)$ (`(2.1)`) on a finite
vertex set $\Lambda$: `J * ∑ x ∈ Λ, Real.log (lam (σ x))` if $\sigma \in \Omega^G_\Lambda$, and
`⊤` (`+∞`) otherwise. -/
noncomputable def hcFiniteVolumeHamiltonian {V : Type*} (Γ : SimpleGraph V) (lam : ℤ → ℝ)
    (J : ℝ) (Λ : Finset V) (σ : V → ℤ) : EReal := by
  classical
  exact if IsHCAdmissibleOn Γ (Λ : Set V) σ then
    ((J * ∑ x ∈ Λ, Real.log (lam (σ x)) : ℝ) : EReal)
  else ⊤

/-! ### Cayley trees $\Gamma^k$ of order $k \ge 1$ -/

/-- A simple graph $\Gamma$ on $V$ is a **Cayley tree of order $k$** ($\Gamma^k$) if it is a
$(k + 1)$-regular tree. -/
def IsCayleyTree (k : ℕ) {V : Type*} (Γ : SimpleGraph V) [Γ.LocallyFinite] : Prop :=
  Γ.IsTree ∧ Γ.IsRegularOfDegree (k + 1)

/-- Sphere $W_n = \{x \in V \mid d(x, x^0) = n\}$ at distance $n$ from root $x^0$. -/
def cayleyShell {V : Type*} (Γ : SimpleGraph V) (x₀ : V) (n : ℕ) : Set V :=
  {x : V | Γ.dist x₀ x = n}

/-- Closed ball $V_n = \{x \in V \mid d(x, x^0) \le n\}$ of radius $n$ centered at root $x^0$. -/
def cayleyBall {V : Type*} (Γ : SimpleGraph V) (x₀ : V) (n : ℕ) : Set V :=
  {x : V | Γ.dist x₀ x ≤ n}

/-- Direct successors $S(x)$ of a vertex $x$ in a rooted tree $(\Gamma, x^0)$. -/
noncomputable def cayleySuccessors {V : Type*} {Γ : SimpleGraph V} (hTree : Γ.IsTree)
    [Γ.LocallyFinite] (x₀ x : V) : Finset V :=
  hTree.childrenFinset x₀ x

/-- At the root $x^0$ of a Cayley tree $\Gamma^k$, $|S(x^0)| = k + 1$. -/
theorem card_cayleySuccessors_root {V : Type*} {Γ : SimpleGraph V} [Γ.LocallyFinite]
    {k : ℕ} (hΓ : IsCayleyTree k Γ) (x₀ : V) :
    (cayleySuccessors hΓ.1 x₀ x₀).card = k + 1 := by
  have hch_eq : cayleySuccessors hΓ.1 x₀ x₀ = Γ.neighborFinset x₀ := by
    ext w
    simp [cayleySuccessors, hΓ.1.mem_childrenFinset_iff, hΓ.1.isChild_iff_adj_and_dist_eq]
  rw [hch_eq, Γ.card_neighborFinset_eq_degree, hΓ.2 x₀]

/-- At any non-root vertex $x \ne x^0$ of a Cayley tree $\Gamma^k$, $|S(x)| = k$. -/
theorem card_cayleySuccessors_of_ne {V : Type*} {Γ : SimpleGraph V} [Γ.LocallyFinite]
    {k : ℕ} (hΓ : IsCayleyTree k Γ) {x₀ x : V} (hx : x ≠ x₀) :
    (cayleySuccessors hΓ.1 x₀ x).card = k := by
  classical
  have hdeg : (Γ.neighborFinset x).card = k + 1 :=
    (Γ.card_neighborFinset_eq_degree x).trans (hΓ.2 x)
  have hpar_not : hΓ.1.treeParent x₀ x ∉ cayleySuccessors hΓ.1 x₀ x := fun hc ↦
    (hΓ.1.isChild_treeParent hx).ne <| hΓ.1.isAncestor_antisymm
      (hΓ.1.isChild_treeParent hx).isAncestor
      (hΓ.1.mem_childrenFinset_iff.mp hc).isAncestor
  have hunion : Γ.neighborFinset x =
      insert (hΓ.1.treeParent x₀ x) (cayleySuccessors hΓ.1 x₀ x) := by
    ext w
    simp only [mem_neighborFinset, Finset.mem_insert, cayleySuccessors,
      hΓ.1.mem_childrenFinset_iff]
    exact ⟨fun hadj ↦ ((hΓ.1.adj_iff_isChild_or_isChild (o := x₀)).mp hadj).elim Or.inr
      fun hp ↦ Or.inl (hΓ.1.isAncestor_treeParent_of_isChild hp).symm,
      fun h ↦ h.elim (fun h' ↦ h' ▸ (hΓ.1.adj_treeParent hx).symm) IsTree.IsChild.adj⟩
  rw [hunion, Finset.card_insert_of_notMem hpar_not] at hdeg
  omega

/-- On a Cayley tree $\Gamma^k$, removing any neighbor $y$ from $\partial x$ leaves $k$ neighbors:
$|\partial x \setminus \{y\}| = k$. -/
theorem card_neighborFinset_erase {V : Type*} [DecidableEq V] {Γ : SimpleGraph V}
    [Γ.LocallyFinite] {k : ℕ} (hΓ : IsCayleyTree k Γ) {x y : V}
    (hxy : Γ.Adj x y) : ((Γ.neighborFinset x).erase y).card = k := by
  have hy_mem : y ∈ Γ.neighborFinset x := (mem_neighborFinset Γ x y).mpr hxy
  rw [Finset.card_erase_of_mem hy_mem, Γ.card_neighborFinset_eq_degree, hΓ.2 x]
  omega

/-- Every Cayley tree of order `k ≥ 1` on a nonempty vertex set is infinite (`lines 231–233`). -/
theorem IsCayleyTree.infinite {V : Type*} [Nonempty V] {Γ : SimpleGraph V}
    [Γ.LocallyFinite] {k : ℕ} (hk : 1 ≤ k) (hΓ : IsCayleyTree k Γ) :
    Infinite V := by
  obtain ⟨x₀⟩ := ‹Nonempty V›
  have hdeg : (Γ.neighborFinset x₀).card = k + 1 :=
    (Γ.card_neighborFinset_eq_degree x₀).trans (hΓ.2 x₀)
  obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp (by omega : 0 < (Γ.neighborFinset x₀).card)
  have hne : x₀ ≠ y₀ := ((mem_neighborFinset Γ x₀ y₀).mp hy₀).ne
  have _ : Nontrivial V := ⟨⟨x₀, y₀, hne⟩⟩
  refine hΓ.1.infinite_of_hasNoTerminalVertices fun v hv ↦ ?_
  obtain ⟨u, _, huniq⟩ := hv
  have hsub : Γ.neighborFinset v ⊆ {u} := fun w hw ↦
    Finset.mem_singleton.mpr (huniq w ((mem_neighborFinset Γ v w).mp hw))
  have hcard_le : (Γ.neighborFinset v).card ≤ 1 :=
    (Finset.card_le_card hsub).trans (by simp)
  have hdeg_v : (Γ.neighborFinset v).card = k + 1 :=
    (Γ.card_neighborFinset_eq_degree v).trans (hΓ.2 v)
  omega

/-! ### Free-product group representation $G_k = (*_{i=1}^{k+1} \mathbb{Z}/2\mathbb{Z})$ -/

/-- The group $G_k = (*_{i=1}^{k+1} \mathbb{Z}/2\mathbb{Z})$ realized as the free product of
$k + 1$ copies of $\mathbb{Z}/2\mathbb{Z}$. -/
abbrev CayleyGroup (k : ℕ) : Type := Group.InvolutionFreeProduct (Fin (k + 1))

/-- Scoped classical decidable equality on `CayleyGroup k`. -/
noncomputable scoped instance instDecidableEqCayleyGroup (k : ℕ) : DecidableEq (CayleyGroup k) :=
  Classical.decEq _

/-- Canonical generator $a_i \in G_k$ ($i \in \mathrm{Fin}\,(k + 1)$). -/
abbrev cayleyGen (k : ℕ) (i : Fin (k + 1)) : CayleyGroup k := Group.involutionGen i

/-- Word length $|x|$ of $x \in G_k$. -/
noncomputable abbrev cayleyWordLength {k : ℕ} (x : CayleyGroup k) : ℕ :=
  Monoid.CoprodI.wordLen x

/-- The normal subgroup $G_k^{(2)} \trianglelefteq G_k$ of words of even length (`line 580`). -/
noncomputable abbrev evenWordSubgroup (k : ℕ) : Subgroup (CayleyGroup k) :=
  Group.evenParitySubgroup (Fin (k + 1))

/-- Right-Cayley graph of $G_k$ with respect to the generators $a_1, \dots, a_{k+1}$. -/
abbrev cayleyGroupGraph (k : ℕ) : SimpleGraph (CayleyGroup k) :=
  SimpleGraph.involutionCayleyTree (Fin (k + 1))

theorem cayleyGen_mul_self (k : ℕ) (i : Fin (k + 1)) :
    cayleyGen k i * cayleyGen k i = 1 := Group.involutionGen_sq i
theorem cayleyGen_injective (k : ℕ) :
    Function.Injective (cayleyGen k) := Group.involutionGen_injective
theorem cayleyWordLength_one (k : ℕ) :
    cayleyWordLength (1 : CayleyGroup k) = 0 := Monoid.CoprodI.wordLen_one
theorem cayleyWordLength_gen (k : ℕ) (i : Fin (k + 1)) :
    cayleyWordLength (cayleyGen k i) = 1 := Group.wordLen_involutionGen i
theorem mem_evenWordSubgroup_iff {k : ℕ} {x : CayleyGroup k} :
    x ∈ evenWordSubgroup k ↔ Even (cayleyWordLength x) :=
  Group.mem_evenParitySubgroup_iff_even_wordLen
theorem cayleyGroupGraph_adj_iff {k : ℕ} {x y : CayleyGroup k} :
    (cayleyGroupGraph k).Adj x y ↔ ∃ i : Fin (k + 1), y = x * cayleyGen k i :=
  SimpleGraph.involutionCayleyTree_adj

theorem cayleyGroupGraph_adj_parity_iff {k : ℕ} {x w : CayleyGroup k}
    (hxw : (cayleyGroupGraph k).Adj x w) :
    Even (cayleyWordLength w) ↔ ¬ Even (cayleyWordLength x) := by
  obtain ⟨i, rfl⟩ := cayleyGroupGraph_adj_iff.mp hxw
  rw [← Group.mem_evenParitySubgroup_iff_even_wordLen,
    ← Group.mem_evenParitySubgroup_iff_even_wordLen]
  exact Group.not_mem_evenParitySubgroup_mul_involutionGen_iff x i

theorem isRegularOfDegree_cayleyGroupGraph (k : ℕ) :
    (cayleyGroupGraph k).IsRegularOfDegree (k + 1) := by
  simpa only [Fintype.card_fin] using
    (SimpleGraph.isRegularOfDegree_involutionCayleyTree (α := Fin (k + 1)))

/-- The right-Cayley graph of $G_k$ with respect to $a_1, \dots, a_{k+1}$ is a Cayley tree
$\Gamma^k$ of order $k$. -/
theorem isCayleyTree_cayleyGroupGraph (k : ℕ) :
    IsCayleyTree k (cayleyGroupGraph k) :=
  ⟨SimpleGraph.isTree_involutionCayleyTree (Fin (k + 1)), isRegularOfDegree_cayleyGroupGraph k⟩

/-! ### Boundary laws, normalisability, and periodicity (`Definition 1` & `Definition 2`) -/

/-- A positive edge-indexed family $l_{xy} : \mathbb{Z} \to (0, \infty)$ (`Γ.Adj x y`) is a
**boundary law** for the countable-spin HC model (`Definition 1(1)`, `(2.3)` `\label{eq:bl}`) if
for every oriented edge $\langle x, y \rangle$, there exists $c_{xy} > 0$ such that for all
$i \in \mathbb{Z}$,
$$l_{xy}(i) = c_{xy}\lambda_i \prod_{z \in \partial x \setminus \{y\}}
\sum_{j \in \mathbb{Z}} a^G_{ij} l_{zx}(j).$$ -/
def IsBoundaryLaw {V : Type*} [DecidableEq V] (Γ : SimpleGraph V) [Γ.LocallyFinite]
    (lam : ℤ → ℝ) (l : V → V → ℤ → ℝ) : Prop :=
  (∀ x y : V, Γ.Adj x y → ∀ i : ℤ, 0 < l x y i) ∧
    ∀ x y : V, Γ.Adj x y → ∃ c > 0, ∀ i : ℤ,
      (∀ z ∈ (Γ.neighborFinset x).erase y, Summable (fun j : ℤ ↦ hcAdjMatrix i j * l z x j)) ∧
      l x y i = c * lam i *
        ∏ z ∈ (Γ.neighborFinset x).erase y, ∑' j : ℤ, hcAdjMatrix i j * l z x j

/-- A boundary law $l$ is **normalisable** (`Definition 1(2)`, `(2.4)` `\label{Norm}`) if at
every vertex $x \in V$, every inner sum $\sum_{j \in \mathbb{Z}} a^G_{ij} l_{zx}(j)$ converges
and
$$\sum_{i \in \mathbb{Z}} \lambda_i \prod_{z \in \partial x} \sum_{j \in \mathbb{Z}}
a^G_{ij} l_{zx}(j) < \infty.$$ -/
def IsNormalisableBoundaryLaw {V : Type*} (Γ : SimpleGraph V) [Γ.LocallyFinite]
    (lam : ℤ → ℝ) (l : V → V → ℤ → ℝ) : Prop :=
  (∀ x : V, ∀ z ∈ Γ.neighborFinset x, ∀ i : ℤ,
    Summable (fun j : ℤ ↦ hcAdjMatrix i j * l z x j)) ∧
  ∀ x : V, Summable (fun i : ℤ ↦
    lam i * ∏ z ∈ Γ.neighborFinset x, ∑' j : ℤ, hcAdjMatrix i j * l z x j)

/-- Normalization at $0$: $l_{xy}(0) = 1$ for every oriented edge $\langle x, y \rangle$. -/
def IsNormalizedBoundaryLaw {V : Type*} (Γ : SimpleGraph V) (l : V → V → ℤ → ℝ) : Prop :=
  ∀ x y : V, Γ.Adj x y → l x y 0 = 1

/-- $q$-height-periodicity of a boundary law (`Definition 1(3)`): $l_{xy}(i + q) = l_{xy}(i)$. -/
def IsHeightPeriodicBoundaryLaw {V : Type*} (Γ : SimpleGraph V) (q : ℤ)
    (l : V → V → ℤ → ℝ) : Prop :=
  ∀ x y : V, Γ.Adj x y → ∀ i : ℤ, l x y (i + q) = l x y i

/-- Translation invariance (`Definition 1(4)`): $l_{xy}(i)$ does not depend on the edge. -/
def IsTranslationInvariantBoundaryLaw {V : Type*} (Γ : SimpleGraph V)
    (l : V → V → ℤ → ℝ) : Prop :=
  ∀ x y x' y' : V, Γ.Adj x y → Γ.Adj x' y' → ∀ i : ℤ, l x y i = l x' y' i

/-- $\widehat{G}_k$-periodicity on $G_k$ (`Definition 2`): left translation by $y \in \widehat{G}_k$
preserves $l_{xu}(i)$. -/
def IsSubgroupPeriodicBoundaryLaw {k : ℕ} (N : Subgroup (CayleyGroup k))
    (l : CayleyGroup k → CayleyGroup k → ℤ → ℝ) : Prop :=
  ∀ y ∈ N, ∀ x u : CayleyGroup k, (cayleyGroupGraph k).Adj x u → ∀ i : ℤ,
    l (y * x) (y * u) i = l x u i

/-- Rescaling a boundary law at $0$ via $l'_{xy}(i) = l_{xy}(i) / l_{xy}(0)$. -/
noncomputable def normalizeBoundaryLaw {V : Type*} (l : V → V → ℤ → ℝ) (x y : V) (i : ℤ) : ℝ :=
  l x y i / l x y 0

theorem normalizeBoundaryLaw_def {V : Type*} (l : V → V → ℤ → ℝ) (x y : V) (i : ℤ) :
    normalizeBoundaryLaw l x y i = l x y i / l x y 0 := rfl

private lemma tsum_hcAdjMatrix_div (i : ℤ) (f : ℤ → ℝ) (c : ℝ) :
    ∑' j : ℤ, hcAdjMatrix i j * (f j / c) = (∑' j : ℤ, hcAdjMatrix i j * f j) / c := by
  simp_rw [← mul_div_assoc, div_eq_mul_inv]
  exact tsum_mul_right (a := c⁻¹)

/-- Normalizing a boundary law positive at spin `0` yields a normalized boundary law. -/
theorem isNormalizedBoundaryLaw_normalizeBoundaryLaw {V : Type*} {Γ : SimpleGraph V}
    {l : V → V → ℤ → ℝ} (hl0 : ∀ x y : V, Γ.Adj x y → 0 < l x y 0) :
    IsNormalizedBoundaryLaw Γ (normalizeBoundaryLaw l) :=
  fun x y hxy ↦ div_self (hl0 x y hxy).ne'

/-- Rescaling a boundary law at spin `0` preserves `IsBoundaryLaw` (`Definition 1(1)`). -/
theorem isBoundaryLaw_normalizeBoundaryLaw {V : Type*} [DecidableEq V] {Γ : SimpleGraph V}
    [Γ.LocallyFinite] {lam : ℤ → ℝ} {l : V → V → ℤ → ℝ} (hBL : IsBoundaryLaw Γ lam l) :
    IsBoundaryLaw Γ lam (normalizeBoundaryLaw l) := by
  rcases hBL with ⟨hpos, heq⟩
  refine ⟨fun x y hxy i ↦ div_pos (hpos x y hxy i) (hpos x y hxy 0), fun x y hxy ↦ ?_⟩
  obtain ⟨c, hc_pos, hspec⟩ := heq x y hxy
  have hprod_pos : 0 < ∏ z ∈ (Γ.neighborFinset x).erase y, l z x 0 :=
    Finset.prod_pos fun z hz ↦
      hpos z x ((mem_neighborFinset Γ x z).mp (Finset.mem_of_mem_erase hz)).symm 0
  refine ⟨c * (∏ z ∈ (Γ.neighborFinset x).erase y, l z x 0) / l x y 0,
    div_pos (mul_pos hc_pos hprod_pos) (hpos x y hxy 0), fun i ↦ ?_⟩
  obtain ⟨hsum_i, heq_i⟩ := hspec i
  refine ⟨fun z hz ↦ ?_, ?_⟩
  · simpa only [normalizeBoundaryLaw_def, mul_div_assoc] using (hsum_i z hz).div_const (l z x 0)
  · simp only [normalizeBoundaryLaw_def, tsum_hcAdjMatrix_div, Finset.prod_div_distrib]
    rw [heq_i]
    have hprod_ne : (∏ z ∈ (Γ.neighborFinset x).erase y, l z x 0) ≠ 0 := hprod_pos.ne'
    have hlxy0_ne : l x y 0 ≠ 0 := (hpos x y hxy 0).ne'
    field_simp

/-- Rescaling a boundary law at spin `0` preserves normalisability (`Definition 1(2)`). -/
theorem isNormalisableBoundaryLaw_normalizeBoundaryLaw {V : Type*} [DecidableEq V]
    {Γ : SimpleGraph V} [Γ.LocallyFinite] {lam : ℤ → ℝ} {l : V → V → ℤ → ℝ}
    (hBL : IsBoundaryLaw Γ lam l) (hnorm_bl : IsNormalisableBoundaryLaw Γ lam l) :
    IsNormalisableBoundaryLaw Γ lam (normalizeBoundaryLaw l) := by
  refine ⟨fun x z hz i ↦ ?_, fun x ↦ ?_⟩
  · simpa only [normalizeBoundaryLaw_def, mul_div_assoc] using
      (hnorm_bl.1 x z hz i).div_const (l z x 0)
  · have hprod_ne : (∏ z ∈ Γ.neighborFinset x, l z x 0) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun z hz ↦
        (hBL.1 z x ((mem_neighborFinset Γ x z).mp hz).symm 0).ne'
    have hfun : (fun i : ℤ ↦ lam i * ∏ z ∈ Γ.neighborFinset x,
          ∑' j : ℤ, hcAdjMatrix i j * normalizeBoundaryLaw l z x j) =
        fun i : ℤ ↦ (lam i * ∏ z ∈ Γ.neighborFinset x,
          ∑' j : ℤ, hcAdjMatrix i j * l z x j) * (∏ z ∈ Γ.neighborFinset x, l z x 0)⁻¹ := by
      ext i
      simp only [normalizeBoundaryLaw_def, tsum_hcAdjMatrix_div, Finset.prod_div_distrib]
      rw [div_eq_mul_inv, mul_assoc]
    rw [hfun]
    exact (summable_mul_right_iff (inv_ne_zero hprod_ne)).mpr (hnorm_bl.2 x)

/-- Rescaling a translation-invariant boundary law at spin `0` preserves translation invariance. -/
theorem isTranslationInvariantBoundaryLaw_normalizeBoundaryLaw {V : Type*}
    {Γ : SimpleGraph V} {l : V → V → ℤ → ℝ} (hTI : IsTranslationInvariantBoundaryLaw Γ l) :
    IsTranslationInvariantBoundaryLaw Γ (normalizeBoundaryLaw l) := fun x y x' y' hxy hx'y' i ↦ by
  simp only [normalizeBoundaryLaw_def, hTI x y x' y' hxy hx'y' i, hTI x y x' y' hxy hx'y' 0]

/-- Rescaling a subgroup-periodic boundary law at spin `0` preserves subgroup periodicity. -/
theorem isSubgroupPeriodicBoundaryLaw_normalizeBoundaryLaw {k : ℕ}
    {N : Subgroup (CayleyGroup k)} {l : CayleyGroup k → CayleyGroup k → ℤ → ℝ}
    (hper : IsSubgroupPeriodicBoundaryLaw N l) :
    IsSubgroupPeriodicBoundaryLaw N (normalizeBoundaryLaw l) := fun y hy x u hxu i ↦ by
  simp only [normalizeBoundaryLaw_def, hper y hy x u hxu i, hper y hy x u hxu 0]

private lemma hcAdjMatrix_nonzero_eq_single {i : ℤ} (hi : i ≠ 0) (f : ℤ → ℝ) :
    (fun j : ℤ ↦ hcAdjMatrix i j * f j) = Pi.single 0 (f 0) := by
  ext j
  by_cases hj0 : j = 0
  · subst hj0; simp [hcAdjMatrix_zero_right]
  · simp [hcAdjMatrix_of_ne hi hj0, hj0]

private lemma summable_hcAdjMatrix_nonzero {i : ℤ} (hi : i ≠ 0) (f : ℤ → ℝ) :
    Summable (fun j : ℤ ↦ hcAdjMatrix i j * f j) := by
  rw [hcAdjMatrix_nonzero_eq_single hi f]
  exact (hasSum_single 0 fun j hj ↦ by simp [hj]).summable

private lemma tsum_hcAdjMatrix_nonzero {V : Type*} {Γ : SimpleGraph V} {l : V → V → ℤ → ℝ}
    (hnorm : IsNormalizedBoundaryLaw Γ l) (i : SpinNonzero) {z x : V} (hzx : Γ.Adj z x) :
    ∑' j : ℤ, hcAdjMatrix i.1 j * l z x j = 1 := by
  rw [hcAdjMatrix_nonzero_eq_single i.2 (l z x), tsum_pi_single, hnorm z x hzx]

/-- Characterization of normalized boundary laws for the hard-core graph $G$ (`(2.5)`–`(2.6)`):
$l_{xy}(0) = 1$, $\sum_{j \in \mathbb{Z}_0} l_{zx}(j)$ converges, and for every
$i \in \mathbb{Z}_0$,
$$l_{xy}(i) = \frac{\lambda_i}{\lambda_0} \prod_{z \in \partial x \setminus \{y\}}
\frac{1}{1 + \sum_{j \in \mathbb{Z}_0} l_{zx}(j)}.$$ -/
theorem isBoundaryLaw_hc_iff {V : Type*} [DecidableEq V] (Γ : SimpleGraph V) [Γ.LocallyFinite]
    {lam : ℤ → ℝ} (hlam : IsPositiveActivity lam) {l : V → V → ℤ → ℝ}
    (hnorm : IsNormalizedBoundaryLaw Γ l) :
    IsBoundaryLaw Γ lam l ↔
      (∀ x y : V, Γ.Adj x y → ∀ i : ℤ, 0 < l x y i) ∧
      (∀ x y : V, Γ.Adj x y →
        (∀ z ∈ (Γ.neighborFinset x).erase y,
          Summable (fun j : SpinNonzero ↦ l z x j.1)) ∧
        ∀ i : SpinNonzero,
          l x y i.1 = (lam i.1 / lam 0) *
            ∏ z ∈ (Γ.neighborFinset x).erase y,
              (1 + ∑' j : SpinNonzero, l z x j.1)⁻¹) := by
  have hadj_er : ∀ x y z : V, z ∈ (Γ.neighborFinset x).erase y → Γ.Adj z x := fun x y z hz ↦
    ((mem_neighborFinset Γ x z).mp (Finset.mem_of_mem_erase hz)).symm
  have hsum_zero : ∀ z x : V,
      Summable (fun j : ℤ ↦ hcAdjMatrix 0 j * l z x j) ↔
        Summable (fun j : SpinNonzero ↦ l z x j.1) := fun z x ↦ by
    simp [hcAdjMatrix_zero_left, summable_int_iff_summable_spinNonzero]
  have htsum_zero : ∀ z x : V, Γ.Adj z x →
      Summable (fun j : SpinNonzero ↦ l z x j.1) →
      ∑' j : ℤ, hcAdjMatrix 0 j * l z x j = 1 + ∑' j : SpinNonzero, l z x j.1 :=
    fun z x hzx hs ↦ by
      rw [tsum_int_eq_zero_add_spinNonzero (by simpa using hs)]
      simp [hcAdjMatrix_zero_left, hnorm z x hzx]
  have hbranch_pos : (∀ x y : V, Γ.Adj x y → ∀ i : ℤ, 0 < l x y i) →
      ∀ x y z : V, z ∈ (Γ.neighborFinset x).erase y →
        0 < 1 + ∑' j : SpinNonzero, l z x j.1 := fun hpos x y z hz ↦ by
    have hnn : 0 ≤ ∑' j : SpinNonzero, l z x j.1 :=
      tsum_nonneg fun j ↦ (hpos z x (hadj_er x y z hz) j.1).le
    linarith
  refine ⟨fun ⟨hpos, heq⟩ ↦ ⟨hpos, fun x y hxy ↦ ?_⟩, fun ⟨hpos, heq⟩ ↦ ⟨hpos, fun x y hxy ↦ ?_⟩⟩
  · obtain ⟨c, _, hspec⟩ := heq x y hxy
    have hsum_branch : ∀ z ∈ (Γ.neighborFinset x).erase y,
        Summable (fun j : SpinNonzero ↦ l z x j.1) := fun z hz ↦
      (hsum_zero z x).mp ((hspec 0).1 z hz)
    refine ⟨hsum_branch, fun i ↦ ?_⟩
    have h0_eq : 1 = c * lam 0 * ∏ z ∈ (Γ.neighborFinset x).erase y,
        (1 + ∑' j : SpinNonzero, l z x j.1) := by
      conv_lhs => rw [← hnorm x y hxy, (hspec 0).2]
      congr 1
      exact Finset.prod_congr rfl fun z hz ↦
        htsum_zero z x (hadj_er x y z hz) (hsum_branch z hz)
    have hprod_ne : (∏ z ∈ (Γ.neighborFinset x).erase y,
        (1 + ∑' j : SpinNonzero, l z x j.1)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun z hz ↦ (hbranch_pos hpos x y z hz).ne'
    have hmul : c * (lam 0 * ∏ z ∈ (Γ.neighborFinset x).erase y,
        (1 + ∑' j : SpinNonzero, l z x j.1)) = 1 := by linarith [h0_eq]
    have hc_eq : c = (lam 0)⁻¹ * ∏ z ∈ (Γ.neighborFinset x).erase y,
        (1 + ∑' j : SpinNonzero, l z x j.1)⁻¹ := by
      rw [eq_inv_of_mul_eq_one_left hmul, mul_inv, Finset.prod_inv_distrib]
    have hprod1 : (∏ z ∈ (Γ.neighborFinset x).erase y,
        ∑' j : ℤ, hcAdjMatrix i.1 j * l z x j) = 1 :=
      Finset.prod_eq_one fun z hz ↦ tsum_hcAdjMatrix_nonzero hnorm i (hadj_er x y z hz)
    rw [(hspec i.1).2, hprod1, mul_one, hc_eq]
    ring
  · obtain ⟨hsum_branch, hformula⟩ := heq x y hxy
    have hprod_pos : 0 < ∏ z ∈ (Γ.neighborFinset x).erase y,
        (1 + ∑' j : SpinNonzero, l z x j.1) :=
      Finset.prod_pos fun z hz ↦ hbranch_pos hpos x y z hz
    refine ⟨(lam 0)⁻¹ * ∏ z ∈ (Γ.neighborFinset x).erase y,
        (1 + ∑' j : SpinNonzero, l z x j.1)⁻¹,
      mul_pos (inv_pos.mpr (hlam 0))
        (Finset.prod_pos fun z hz ↦ inv_pos.mpr (hbranch_pos hpos x y z hz)), fun i ↦ ?_⟩
    by_cases hi0 : i = 0
    · subst hi0
      refine ⟨fun z hz ↦ (hsum_zero z x).mpr (hsum_branch z hz), ?_⟩
      have hprod_eq : (∏ z ∈ (Γ.neighborFinset x).erase y,
          ∑' j : ℤ, hcAdjMatrix 0 j * l z x j) =
          ∏ z ∈ (Γ.neighborFinset x).erase y, (1 + ∑' j : SpinNonzero, l z x j.1) :=
        Finset.prod_congr rfl fun z hz ↦ htsum_zero z x (hadj_er x y z hz) (hsum_branch z hz)
      rw [hnorm x y hxy, hprod_eq, Finset.prod_inv_distrib]
      have hlam0_ne : lam 0 ≠ 0 := (hlam 0).ne'
      have hprod_ne : (∏ z ∈ (Γ.neighborFinset x).erase y,
          (1 + ∑' j : SpinNonzero, l z x j.1)) ≠ 0 := hprod_pos.ne'
      field_simp
    · refine ⟨fun z _ ↦ summable_hcAdjMatrix_nonzero hi0 (l z x), ?_⟩
      have hprod1 : (∏ z ∈ (Γ.neighborFinset x).erase y,
          ∑' j : ℤ, hcAdjMatrix i j * l z x j) = 1 :=
        Finset.prod_eq_one fun z hz ↦
          tsum_hcAdjMatrix_nonzero hnorm ⟨i, hi0⟩ (hadj_er x y z hz)
      rw [hprod1, mul_one, hformula ⟨i, hi0⟩]
      ring

/-- Normalized boundary-law equation `(2.5)` (`\label{ma}`, `lines 367–370`) written explicitly
in terms of the adjacency matrix $a^G_{ij}$ and $\mathbb{Z}_0$-sums. -/
theorem isBoundaryLaw_normalized_eq {V : Type*} [DecidableEq V] (Γ : SimpleGraph V)
    [Γ.LocallyFinite] {lam : ℤ → ℝ} (hlam : IsPositiveActivity lam) {l : V → V → ℤ → ℝ}
    (hBL : IsBoundaryLaw Γ lam l) (hnorm : IsNormalizedBoundaryLaw Γ l)
    {x y : V} (hxy : Γ.Adj x y) (i : ℤ) :
    l x y i = (lam i / lam 0) *
      ∏ z ∈ (Γ.neighborFinset x).erase y,
        (hcAdjMatrix i 0 + ∑' j : SpinNonzero, hcAdjMatrix i j.1 * l z x j.1) /
          (hcAdjMatrix 0 0 + ∑' j : SpinNonzero, hcAdjMatrix 0 j.1 * l z x j.1) := by
  obtain ⟨_, heq⟩ := (isBoundaryLaw_hc_iff Γ hlam hnorm).mp hBL
  obtain ⟨_, hformula⟩ := heq x y hxy
  have hden_eq : ∀ z ∈ (Γ.neighborFinset x).erase y,
      hcAdjMatrix 0 0 + ∑' j : SpinNonzero, hcAdjMatrix 0 j.1 * l z x j.1 =
        1 + ∑' j : SpinNonzero, l z x j.1 := fun z _ ↦ by
    simp [hcAdjMatrix_zero_left]
  by_cases hi : i = 0
  · subst hi
    rw [hnorm x y hxy, div_self (hlam 0).ne', one_mul]
    symm
    refine Finset.prod_eq_one fun z hz ↦ ?_
    rw [hden_eq z hz, div_self]
    have hzx : Γ.Adj z x := ((mem_neighborFinset Γ x z).mp (Finset.mem_of_mem_erase hz)).symm
    have hnn : 0 ≤ ∑' j : SpinNonzero, l z x j.1 :=
      tsum_nonneg fun j ↦ (hBL.1 z x hzx j.1).le
    linarith
  · rw [hformula ⟨i, hi⟩]
    congr 1
    refine Finset.prod_congr rfl fun z hz ↦ ?_
    rw [hden_eq z hz, hcAdjMatrix_zero_right]
    have h0 : (fun j : SpinNonzero ↦ hcAdjMatrix i j.1 * l z x j.1) = fun _ ↦ 0 := by
      ext j
      simp [hcAdjMatrix_of_ne hi j.2]
    rw [h0, tsum_zero, add_zero, one_div]

/-! ### Normalisability from $\ell^1$ / $\ell^{(k+1)/k}$ convergence
(`Remark 2(b)`, `Remark 3`, `Remark 6`) -/

/-- If `z : α → ℝ` is nonnegative and `Summable z`, then for every `p ≥ 1`, `fun j ↦ (z j) ^ p` is
summable (`Remark 2(b)` with `p = (k + 1) / k`). -/
theorem summable_rpow_of_summable_nonneg {α : Type*} {z : α → ℝ} (hz : ∀ j, 0 ≤ z j)
    (hsum : Summable z) {p : ℝ} (hp : 1 ≤ p) :
    Summable (fun j ↦ (z j) ^ p) := by
  have hev : ∀ᶠ j in cofinite, z j ≤ 1 :=
    hsum.tendsto_cofinite_zero.eventually (Iic_mem_nhds zero_lt_one)
  refine hsum.of_norm_bounded_eventually ?_
  filter_upwards [hev] with j hj1
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (hz j) p)]
  exact Real.rpow_le_self_of_le_one (hz j) hj1 hp

/-- Any normalized edge-indexed family on $\Gamma$ with summable edge entries and summable activity
$\lambda$ is normalisable (`Remark 3`, `Remark 6`). -/
theorem isNormalisableBoundaryLaw_of_summable_activity {V : Type*} (Γ : SimpleGraph V)
    [Γ.LocallyFinite] {lam : ℤ → ℝ}
    (hsum_lam : Summable (fun j : SpinNonzero ↦ lam j.1))
    {l : V → V → ℤ → ℝ} (hnorm : IsNormalizedBoundaryLaw Γ l)
    (hsum_l : ∀ x y : V, Γ.Adj x y → Summable (fun j : SpinNonzero ↦ l x y j.1)) :
    IsNormalisableBoundaryLaw Γ lam l := by
  refine ⟨fun x z hz i ↦ ?_, fun x ↦ ?_⟩
  · by_cases hi : i = 0
    · subst hi
      simpa [hcAdjMatrix_zero_left, summable_int_iff_summable_spinNonzero] using
        hsum_l z x ((mem_neighborFinset Γ x z).mp hz).symm
    · exact summable_hcAdjMatrix_nonzero hi (l z x)
  · rw [summable_int_iff_summable_spinNonzero]
    refine hsum_lam.congr fun j ↦ ?_
    rw [Finset.prod_eq_one fun z hz ↦
      tsum_hcAdjMatrix_nonzero hnorm j ((mem_neighborFinset Γ x z).mp hz).symm, mul_one]

private lemma remark2b_summable_activity_aux {V : Type*} [DecidableEq V]
    {Γ : SimpleGraph V} [Γ.LocallyFinite] {lam : ℤ → ℝ} (hlam0 : 0 < lam 0)
    (hlam_nn : ∀ j : SpinNonzero, 0 ≤ lam j.1) {l : V → V → ℤ → ℝ}
    (x₀ y₀ : V) (hsum_0 : Summable (fun j : SpinNonzero ↦ l x₀ y₀ j.1))
    (hP_pos : 0 < ∏ z ∈ (Γ.neighborFinset x₀).erase y₀,
      (1 + ∑' j : SpinNonzero, l z x₀ j.1)⁻¹)
    (hform : ∀ i : SpinNonzero,
      l x₀ y₀ i.1 = (lam i.1 / lam 0) *
        ∏ z ∈ (Γ.neighborFinset x₀).erase y₀, (1 + ∑' j : SpinNonzero, l z x₀ j.1)⁻¹) :
    Summable (fun j : SpinNonzero ↦ lam j.1) := by
  set P := ∏ z ∈ (Γ.neighborFinset x₀).erase y₀, (1 + ∑' j : SpinNonzero, l z x₀ j.1)⁻¹
  refine Summable.of_nonneg_of_le hlam_nn (fun j ↦ ?_) ((hsum_0.mul_right (lam 0)).div_const P)
  rw [le_div_iff₀ hP_pos]
  exact (div_le_iff₀ hlam0).mp (by simpa only [div_mul_eq_mul_div] using (hform j).ge)

/-- **`Remark 2(b)` (`line 377`).** Any normalized translation-invariant boundary law on a
Cayley tree $\Gamma^k$ ($k \ge 1$) has $z \in \ell^{(k+1)/k}$ and is normalisable. -/
theorem remark2b_ti_normalisable {V : Type*} [DecidableEq V] [Nonempty V]
    {Γ : SimpleGraph V} [Γ.LocallyFinite] {k : ℕ} (hk : 1 ≤ k) (hΓ : IsCayleyTree k Γ)
    {lam : ℤ → ℝ} (hlam : IsPositiveActivity lam) {l : V → V → ℤ → ℝ}
    (hBL : IsBoundaryLaw Γ lam l) (hnorm : IsNormalizedBoundaryLaw Γ l)
    (hTI : IsTranslationInvariantBoundaryLaw Γ l) :
    (∀ x y : V, Γ.Adj x y →
      Summable (fun j : SpinNonzero ↦ (l x y j.1) ^ (((k : ℝ) + 1) / (k : ℝ)))) ∧
      IsNormalisableBoundaryLaw Γ lam l := by
  obtain ⟨x₀⟩ := ‹Nonempty V›
  have hdeg : (Γ.neighborFinset x₀).card = k + 1 :=
    (Γ.card_neighborFinset_eq_degree x₀).trans (hΓ.2 x₀)
  obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp (by omega : 0 < (Γ.neighborFinset x₀).card)
  have hx₀y₀ : Γ.Adj x₀ y₀ := (mem_neighborFinset Γ x₀ y₀).mp hy₀
  obtain ⟨hpos, heq⟩ := (isBoundaryLaw_hc_iff Γ hlam hnorm).mp hBL
  obtain ⟨hsum_er, hform⟩ := heq x₀ y₀ hx₀y₀
  have hcard_er : ((Γ.neighborFinset x₀).erase y₀).card = k := card_neighborFinset_erase hΓ hx₀y₀
  obtain ⟨z₀, hz₀⟩ := Finset.card_pos.mp (by omega : 0 < ((Γ.neighborFinset x₀).erase y₀).card)
  have hz₀x₀ : Γ.Adj z₀ x₀ := ((mem_neighborFinset Γ x₀ z₀).mp (Finset.mem_of_mem_erase hz₀)).symm
  have hsum_0 : Summable (fun j : SpinNonzero ↦ l x₀ y₀ j.1) :=
    (hsum_er z₀ hz₀).congr fun j ↦ hTI z₀ x₀ x₀ y₀ hz₀x₀ hx₀y₀ j.1
  have hsum_edge : ∀ x y : V, Γ.Adj x y → Summable (fun j : SpinNonzero ↦ l x y j.1) :=
    fun x y hxy ↦ hsum_0.congr fun j ↦ hTI x₀ y₀ x y hx₀y₀ hxy j.1
  have hP_pos : 0 < ∏ z ∈ (Γ.neighborFinset x₀).erase y₀,
      (1 + ∑' j : SpinNonzero, l z x₀ j.1)⁻¹ :=
    Finset.prod_pos fun z hz ↦ inv_pos.mpr <| add_pos_of_pos_of_nonneg zero_lt_one <|
      tsum_nonneg fun j ↦ (hpos z x₀
        ((mem_neighborFinset Γ x₀ z).mp (Finset.mem_of_mem_erase hz)).symm j.1).le
  have hsum_lam : Summable (fun j : SpinNonzero ↦ lam j.1) :=
    remark2b_summable_activity_aux (hlam 0) (fun j ↦ (hlam j.1).le) x₀ y₀ hsum_0 hP_pos hform
  have hp : (1 : ℝ) ≤ ((k : ℝ) + 1) / (k : ℝ) :=
    (one_le_div (Nat.cast_pos.mpr (by omega : 0 < k))).mpr (le_add_of_nonneg_right zero_le_one)
  refine ⟨fun x y hxy ↦ ?_, isNormalisableBoundaryLaw_of_summable_activity Γ hsum_lam hnorm
    hsum_edge⟩
  exact summable_rpow_of_summable_nonneg (z := fun j : SpinNonzero ↦ l x y j.1)
    (p := ((k : ℝ) + 1) / (k : ℝ)) (fun j ↦ (hpos x y hxy j.1).le) (hsum_edge x y hxy) hp

/-- Any normalized normalisable boundary law on a nonempty locally finite graph forces
$\sum_{j \in \mathbb{Z}_0} \lambda_j < \infty$ (`Remark 3`). -/
theorem summable_activity_of_isNormalisableBoundaryLaw {V : Type*} [Nonempty V]
    {Γ : SimpleGraph V} [Γ.LocallyFinite] {lam : ℤ → ℝ} {l : V → V → ℤ → ℝ}
    (hnorm_bl : IsNormalisableBoundaryLaw Γ lam l) (hnorm : IsNormalizedBoundaryLaw Γ l) :
    Summable (fun j : SpinNonzero ↦ lam j.1) := by
  obtain ⟨x⟩ := ‹Nonempty V›
  refine (summable_int_iff_summable_spinNonzero.mp (hnorm_bl.2 x)).congr fun i ↦ ?_
  rw [Finset.prod_eq_one fun z hz ↦
    tsum_hcAdjMatrix_nonzero hnorm i ((mem_neighborFinset Γ x z).mp hz).symm, mul_one]

/-- Any normalized normalisable boundary law on a nonempty locally finite graph forces
$\sum_{j \in \mathbb{Z}} \lambda_j < \infty$ (`Remark 3`). -/
theorem summable_int_activity_of_isNormalisableBoundaryLaw {V : Type*} [Nonempty V]
    {Γ : SimpleGraph V} [Γ.LocallyFinite] {lam : ℤ → ℝ} {l : V → V → ℤ → ℝ}
    (hnorm_bl : IsNormalisableBoundaryLaw Γ lam l) (hnorm : IsNormalizedBoundaryLaw Γ l) :
    Summable lam :=
  summable_int_iff_summable_spinNonzero.mpr
    (summable_activity_of_isNormalisableBoundaryLaw hnorm_bl hnorm)

end Papers.arxiv_2205_02025
