module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrien Vandenbroucque, Ezequiel Ignacio
   Rodríguez Chiacchio, Ewan Munro, "The Houdayer Algorithm: Overview, Extensions, and
   Applications", arXiv:2211.11556 (v1), https://arxiv.org/abs/2211.11556. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Qubo.Basic
public import PaperLib.Probability.StatisticalMechanics.IsingModel
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.InformationTheory.Hamming

import Mathlib.Tactic.FinCases

/-!
# Ising Hamiltonians, Affine Alphabet Encodings, and Hamming Distance

Formalization of the finite-graph Ising model setup, ground-state manifold, affine binary-alphabet
equivalence, and Hamming metric on spin configurations from `arXiv:2211.11556v1`, proved in Lean
under standard Lean axioms.

## Main declarations
- **Graph Ising Hamiltonian and coupling bridge**: `edgeSpinProd`, `graphHamiltonianQuad`,
  `graphHamiltonianLin`, `graphHamiltonian`, `spinReal`, `adjCouplingMatrix`,
  `adjCouplingMatrix_isSymm`, `graphHamiltonian_spinReal_eq_isingHamiltonian`.
- **Ground state energy and manifold**: `groundEnergy`, `groundStates`, `groundEnergy_le`,
  `exists_groundState`, `groundStates_nonempty`, `mem_groundStates_iff`.
- **Binary alphabets and affine Ising equivalence**: `IsAlphabetConfig`,
  `isAlphabetConfig_one_neg_one_iff`, `erratum_remark_2_1_counterexample`, `alphabetToSpin`,
  `spinToAlphabet`, `alphabetSpinEquiv`, `spinVecToAlphabetVec`, `boolAlphabetEquiv`,
  `configAlphabetEquiv`, `alphabetCoupling`, `alphabetField`, `alphabetConstShift`,
  `graphHamiltonian_spinToAlphabet`, `graphHamiltonian_spinToAlphabet_neg_self_zero`.
- **Hamming distance**: `hammingDistance`, `hammingDistance_cast_eq_sum`,
  `hammingDistance_eq_hammingDist`, `hammingDistToSet`, `hammingDistToSet_le_of_mem`,
  `exists_mem_hammingDistToSet_eq`, `hammingDistToSet_eq_zero_iff`.
- **Non-vacuity witness**: `witnessGraph`, `witnessJ`, `witnessH`, `witnessConfig`,
  `witness_fin_three_properties`.

## Source correspondence
In `background/background.tex` (Section 2, `arXiv:2211.11556v1`):
- `\label{equation:problem_statement}`: `edgeSpinProd`, `graphHamiltonianQuad`,
  `graphHamiltonianLin`, `graphHamiltonian`, `spinReal`, `adjCouplingMatrix`,
  `graphHamiltonian_spinReal_eq_isingHamiltonian`.
- Ground-state energy $\mathcal{H}_0$ and set $\mathcal{X}_0$: `groundEnergy`, `groundStates`,
  `groundEnergy_le`, `exists_groundState`, `groundStates_nonempty`, `mem_groundStates_iff`,
  `mem_groundStates_iff_forall_le`.
- `\label{remark:ising_one_to_one_mapping}`: `IsAlphabetConfig`,
  `erratum_remark_2_1_counterexample`, `alphabetToSpin`, `spinToAlphabet`, `alphabetSpinEquiv`,
  `spinVecToAlphabetVec`, `boolAlphabetEquiv`, `configAlphabetEquiv`, `alphabetCoupling`,
  `alphabetField`, `alphabetConstShift`, `graphHamiltonian_spinToAlphabet`,
  `graphHamiltonian_spinVecToAlphabetVec_min_iff`.
- `\label{equation:hamming_distance}` and set distance $d_H(\boldsymbol{\sigma}, T)$:
  `hammingDistance`, `hammingDistance_cast_eq_sum`, `hammingDistance_eq_hammingDist`,
  `hammingDistToSet`, `hammingDistToSet_le_of_mem`, `exists_mem_hammingDistToSet_eq`,
  `hammingDistToSet_eq_zero_iff`.

In `houdayer_moves/houdayer_move.tex`:
- `\label{remark:houdayer_quadratic_only}`: `alphabetField_neg_self_zero`,
  `alphabetConstShift_neg_self_zero`, `graphHamiltonian_spinToAlphabet_neg_self_zero`.

The affine bijection $\{a, b\} \simeq \{-1, 1\}$ is formalized via
`alphabetToSpin a b x = (2 * x - (b + a)) / (b - a)` and
`spinToAlphabet a b s = ((b - a) * s + (b + a)) / 2` (`alphabetSpinEquiv`), with
`erratum_remark_2_1_counterexample` recording the $a = 1, b = 3$ check; see
`README.md ## Formalization Notes`.
-/

@[expose] public section

namespace Papers.arxiv_2211_11556

open Finset SimpleGraph

/-! ### Graph Ising Hamiltonian and coupling-matrix bridge -/

section GraphHamiltonian

/-- Product of spins $\sigma_i \sigma_j$ evaluated on an unordered vertex pair `Sym2 V`. -/
def edgeSpinProd {V : Type*} (σ : V → ℝ) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun i j ↦ σ i * σ j, fun _ _ ↦ mul_comm _ _⟩
/-- Definitional unfolding of `edgeSpinProd`. -/
theorem edgeSpinProd_def {V : Type*} (σ : V → ℝ) :
    edgeSpinProd σ = Sym2.lift ⟨fun i j ↦ σ i * σ j, fun _ _ ↦ mul_comm _ _⟩ := rfl
@[simp, grind =] theorem edgeSpinProd_mk {V : Type*} (σ : V → ℝ) (i j : V) :
    edgeSpinProd σ s(i, j) = σ i * σ j := rfl
@[simp, grind =] theorem edgeSpinProd_neg {V : Type*} (σ : V → ℝ) (e : Sym2 V) :
    edgeSpinProd (-σ) e = edgeSpinProd σ e := by
  induction e using Sym2.ind with | _ i j => simp [edgeSpinProd_mk]
@[simp, grind =] theorem edgeSpinProd_zero {V : Type*} (e : Sym2 V) :
    edgeSpinProd (0 : V → ℝ) e = 0 := by
  induction e using Sym2.ind with | _ i j => simp [edgeSpinProd_mk]

/-- Quadratic interaction energy $-\sum_{e \in E(G)} J_e \sigma_i \sigma_j$ of a real-valued
spin configuration $\sigma : V \to \mathbb{R}$ on a finite simple graph $G$. -/
noncomputable def graphHamiltonianQuad {V : Type*} [Fintype V]
    (G : SimpleGraph V) (J : Sym2 V → ℝ) (σ : V → ℝ) : ℝ :=
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj;
  -∑ e ∈ G.edgeFinset, J e * edgeSpinProd σ e
/-- Definitional unfolding of `graphHamiltonianQuad` for an arbitrary `Fintype G.edgeSet` instance.
-/
theorem graphHamiltonianQuad_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (J : Sym2 V → ℝ) (σ : V → ℝ) :
    graphHamiltonianQuad G J σ = -∑ e ∈ G.edgeFinset, J e * edgeSpinProd σ e := by
  classical
  dsimp only [graphHamiltonianQuad]
  congr 2
  exact congrArg (@SimpleGraph.edgeFinset V G) (Subsingleton.elim _ _)
@[simp, grind =] theorem graphHamiltonianQuad_bot {V : Type*} [Fintype V]
    (J : Sym2 V → ℝ) (σ : V → ℝ) : graphHamiltonianQuad (⊥ : SimpleGraph V) J σ = 0 := by
  rw [graphHamiltonianQuad_def]; simp
@[simp, grind =] theorem graphHamiltonianQuad_zero_coupling {V : Type*} [Fintype V]
    (G : SimpleGraph V) (σ : V → ℝ) : graphHamiltonianQuad G 0 σ = 0 := by
  classical
  rw [graphHamiltonianQuad_def]; simp
@[simp, grind =] theorem graphHamiltonianQuad_neg_spin {V : Type*} [Fintype V]
    (G : SimpleGraph V) (J : Sym2 V → ℝ) (σ : V → ℝ) :
    graphHamiltonianQuad G J (-σ) = graphHamiltonianQuad G J σ := by
  classical
  simp only [graphHamiltonianQuad_def, edgeSpinProd_neg]

/-- Scaling the edge couplings multiplies `graphHamiltonianQuad` by the scalar factor. -/
theorem graphHamiltonianQuad_smul {V : Type*} [Fintype V] (G : SimpleGraph V)
    (c : ℝ) (J : Sym2 V → ℝ) (σ : V → ℝ) :
    graphHamiltonianQuad G (c • J) σ = c * graphHamiltonianQuad G J σ := by
  classical
  simp only [graphHamiltonianQuad_def, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  ring

/-- Linear external-field energy $-\sum_{i \in V} h_i \sigma_i$ on a finite vertex set $V$. -/
def graphHamiltonianLin {V : Type*} [Fintype V] (h : V → ℝ) (σ : V → ℝ) : ℝ :=
  -∑ i : V, h i * σ i
/-- Definitional unfolding of `graphHamiltonianLin`. -/
theorem graphHamiltonianLin_def {V : Type*} [Fintype V] (h : V → ℝ) (σ : V → ℝ) :
    graphHamiltonianLin h σ = -∑ i : V, h i * σ i := rfl
@[simp, grind =] theorem graphHamiltonianLin_zero_field {V : Type*} [Fintype V] (σ : V → ℝ) :
    graphHamiltonianLin (0 : V → ℝ) σ = 0 := by simp [graphHamiltonianLin_def]
@[simp, grind =] theorem graphHamiltonianLin_zero_spin {V : Type*} [Fintype V] (h : V → ℝ) :
    graphHamiltonianLin h (0 : V → ℝ) = 0 := by simp [graphHamiltonianLin_def]
@[simp, grind =] theorem graphHamiltonianLin_neg_spin {V : Type*} [Fintype V] (h : V → ℝ)
    (σ : V → ℝ) : graphHamiltonianLin h (-σ) = -graphHamiltonianLin h σ := by
  simp [graphHamiltonianLin_def, neg_neg]

/-- Graph Ising Hamiltonian
$\mathcal{H}(\sigma) = -\sum_{e \in E(G)} J_e \sigma_i \sigma_j - \sum_{i \in V} h_i \sigma_i$. -/
noncomputable def graphHamiltonian {V : Type*} [Fintype V]
    (G : SimpleGraph V) (J : Sym2 V → ℝ) (h : V → ℝ) (σ : V → ℝ) : ℝ :=
  graphHamiltonianQuad G J σ + graphHamiltonianLin h σ
/-- Definitional unfolding of `graphHamiltonian` into quadratic and linear parts. -/
theorem graphHamiltonian_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    (J : Sym2 V → ℝ) (h : V → ℝ) (σ : V → ℝ) :
    graphHamiltonian G J h σ = graphHamiltonianQuad G J σ + graphHamiltonianLin h σ := rfl
@[simp, grind =] theorem graphHamiltonian_bot {V : Type*} [Fintype V]
    (J : Sym2 V → ℝ) (h : V → ℝ) (σ : V → ℝ) :
    graphHamiltonian (⊥ : SimpleGraph V) J h σ = graphHamiltonianLin h σ := by
  simp [graphHamiltonian_def]

/-- Global spin-flip invariance of `graphHamiltonian` at zero external field $h = 0$. -/
theorem graphHamiltonian_zero_field_neg {V : Type*} [Fintype V]
    (G : SimpleGraph V) (J : Sym2 V → ℝ) (σ : V → ℝ) :
    graphHamiltonian G J 0 (-σ) = graphHamiltonian G J 0 σ := by simp [graphHamiltonian_def]

/-- Real-valued Ising spin vector $\{-1, +1\}^V$ associated with a Boolean configuration
$\omega : V \to \mathrm{Bool}$. -/
def spinReal {V : Type*} (ω : V → Bool) (i : V) : ℝ := ProbabilityTheory.isingSpin (ω i)
/-- Definitional unfolding of `spinReal`. -/
theorem spinReal_def {V : Type*} (ω : V → Bool) :
    spinReal ω = fun i ↦ ProbabilityTheory.isingSpin (ω i) := rfl
@[simp, grind =] theorem spinReal_apply {V : Type*} (ω : V → Bool) (i : V) :
    spinReal ω i = ProbabilityTheory.isingSpin (ω i) := rfl

/-- Every `spinReal ω` is an Ising spin vector in `{-1, 1}^V`. -/
theorem isIsingSpinVec_spinReal {V : Type*} (ω : V → Bool) :
    Optimization.Qubo.IsIsingSpinVec (spinReal ω) := fun i ↦ by cases h : ω i <;> simp [h]

/-- Symmetric adjacency-coupling matrix $A_{ij} = \mathbf{1}_{G.\mathrm{Adj}\ i\ j} J(s(i, j))$
associated with a graph $G$ and edge weights $J : \mathrm{Sym2}\ V \to \mathbb{R}$. -/
noncomputable def adjCouplingMatrix {V : Type*} (G : SimpleGraph V)
    (J : Sym2 V → ℝ) : Matrix V V ℝ :=
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj;
  Matrix.of (fun i j ↦ if G.Adj i j then J s(i, j) else 0)

/-- The adjacency-coupling matrix `adjCouplingMatrix G J` is symmetric. -/
theorem adjCouplingMatrix_isSymm {V : Type*} (G : SimpleGraph V) (J : Sym2 V → ℝ) :
    (adjCouplingMatrix G J).IsSymm := by
  classical
  ext i j; dsimp only [Matrix.transpose_apply, adjCouplingMatrix, Matrix.of_apply]
  by_cases hij : G.Adj i j
  · have hji : G.Adj j i := hij.symm; simp only [hij, hji, ↓reduceIte, Sym2.eq_swap]
  · have hji : ¬ G.Adj j i := fun h ↦ hij h.symm; simp only [hij, hji, ↓reduceIte]

@[simp, grind =] theorem adjCouplingMatrix_apply {V : Type*} (G : SimpleGraph V)
    (J : Sym2 V → ℝ) (i j : V) [Decidable (G.Adj i j)] :
    adjCouplingMatrix G J i j = if G.Adj i j then J s(i, j) else 0 := by
  dsimp only [adjCouplingMatrix, Matrix.of_apply]
  exact congrArg (fun inst ↦ @ite ℝ (G.Adj i j) inst (J s(i, j)) 0) (Subsingleton.elim _ _)

/-- Value of `adjCouplingMatrix G J i j` when `G.Adj i j` holds. -/
theorem adjCouplingMatrix_apply_of_adj {V : Type*} (G : SimpleGraph V) (J : Sym2 V → ℝ)
    {i j : V} (hij : G.Adj i j) : adjCouplingMatrix G J i j = J s(i, j) := by
  classical
  simp [adjCouplingMatrix_apply, hij]

/-- Value of `adjCouplingMatrix G J i j` when `¬ G.Adj i j`. -/
theorem adjCouplingMatrix_apply_of_not_adj {V : Type*} (G : SimpleGraph V) (J : Sym2 V → ℝ)
    {i j : V} (hij : ¬ G.Adj i j) : adjCouplingMatrix G J i j = 0 := by
  classical
  simp [adjCouplingMatrix_apply, hij]

private lemma two_mul_sum_edgeFinset {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (f : V → V → ℝ) (hf : ∀ i j, f i j = f j i) :
    2 * ∑ e ∈ G.edgeFinset, Sym2.lift ⟨f, hf⟩ e =
      ∑ i : V, ∑ j ∈ Finset.univ.filter (G.Adj i), f i j := by
  classical
  let S : Finset (V × V) := Finset.univ.filter (fun p : V × V ↦ G.Adj p.1 p.2)
  have hmaps : ∀ p ∈ S, s(p.1, p.2) ∈ G.edgeFinset := fun p hp ↦
    G.mem_edgeFinset.mpr (Finset.mem_filter.mp hp).2
  have hfib := Finset.sum_fiberwise_of_maps_to (s := S) (t := G.edgeFinset)
    (g := fun p : V × V ↦ s(p.1, p.2)) hmaps (fun p ↦ f p.1 p.2)
  have hS_eq : ∑ p ∈ S, f p.1 p.2 = ∑ i : V, ∑ j ∈ Finset.univ.filter (G.Adj i), f i j := by
    simp only [S, Finset.sum_filter, Fintype.sum_prod_type]
  have hedge : ∑ e ∈ G.edgeFinset, ∑ p ∈ S with s(p.1, p.2) = e, f p.1 p.2 =
      2 * ∑ e ∈ G.edgeFinset, Sym2.lift ⟨f, hf⟩ e := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    induction e using Sym2.ind with
    | _ u v =>
      have huv_adj : G.Adj u v := G.mem_edgeFinset.mp he
      have hpair : S.filter (fun p : V × V ↦ s(p.1, p.2) = s(u, v)) = {(u, v), (v, u)} := by
        ext ⟨x, y⟩
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq, Sym2.eq_iff]
        constructor
        · rintro ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> [exact Or.inl ⟨rfl, rfl⟩; exact Or.inr ⟨rfl, rfl⟩]
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨huv_adj, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨huv_adj.symm, Or.inr ⟨rfl, rfl⟩⟩
      have hne : (u, v) ∉ ({(v, u)} : Finset (V × V)) := by simp [G.ne_of_adj huv_adj]
      rw [hpair, Finset.sum_insert hne, Finset.sum_singleton, Sym2.lift_mk, ← hf u v, two_mul]
  rw [← hS_eq, ← hfib, hedge]

/-- Exact bridge between the undirected graph Ising Hamiltonian `graphHamiltonian` and
`ProbabilityTheory.isingHamiltonian` evaluated at `adjCouplingMatrix G J`. -/
theorem graphHamiltonian_spinReal_eq_isingHamiltonian {V : Type*} [Fintype V]
    (G : SimpleGraph V) (J : Sym2 V → ℝ) (h : V → ℝ) (ω : V → Bool) :
    graphHamiltonian G J h (spinReal ω) =
      ProbabilityTheory.isingHamiltonian (adjCouplingMatrix G J) h ω := by
  classical
  have hsymm : ∀ i j : V, J s(i, j) * (spinReal ω i * spinReal ω j) =
      J s(j, i) * (spinReal ω j * spinReal ω i) := fun i j ↦ by
    rw [Sym2.eq_swap, mul_comm (spinReal ω i)]
  have hquad_two := two_mul_sum_edgeFinset G _ hsymm
  have hedge_eq :
      ∑ e ∈ G.edgeFinset,
          Sym2.lift ⟨fun i j ↦ J s(i, j) * (spinReal ω i * spinReal ω j), hsymm⟩ e =
        ∑ e ∈ G.edgeFinset, J e * edgeSpinProd (spinReal ω) e :=
    Finset.sum_congr rfl fun e _ ↦ by
      induction e using Sym2.ind with | _ i j => simp [edgeSpinProd_mk]
  have hmat_eq :
      (∑ i : V, ∑ j ∈ Finset.univ.filter (G.Adj i), J s(i, j) * (spinReal ω i * spinReal ω j)) =
        ∑ i : V, ∑ j : V,
          adjCouplingMatrix G J i j * ProbabilityTheory.isingSpin (ω i) *
            ProbabilityTheory.isingSpin (ω j) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : G.Adj i j
    · simp [adjCouplingMatrix_apply, hij, spinReal_apply, mul_assoc]
    · simp [adjCouplingMatrix_apply, hij]
  rw [hedge_eq, hmat_eq] at hquad_two
  rw [graphHamiltonian_def, graphHamiltonianQuad_def, graphHamiltonianLin_def,
    ProbabilityTheory.isingHamiltonian_def]
  simp only [spinReal_apply]; linarith

end GraphHamiltonian

/-! ### Ground state energy and manifold -/

section GroundStates

/-- Ground-state energy $\mathcal{H}_0 = \min_{\omega \in \{0,1\}^V} \mathcal{H}(\sigma(\omega))$
of the graph Ising Hamiltonian over all Boolean spin assignments on `V`. -/
noncomputable def groundEnergy {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (J : Sym2 V → ℝ) (h : V → ℝ) : ℝ :=
  ((Finset.univ : Finset (V → Bool)).image
    (fun ω ↦ graphHamiltonian G J h (spinReal ω))).min' (Finset.univ_nonempty.image _)
/-- Definitional unfolding of `groundEnergy`. -/
theorem groundEnergy_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (J : Sym2 V → ℝ) (h : V → ℝ) :
    groundEnergy G J h = ((Finset.univ : Finset (V → Bool)).image
      (fun ω ↦ graphHamiltonian G J h (spinReal ω))).min' (Finset.univ_nonempty.image _) := rfl

/-- The ground-state energy is a lower bound on the energy of every Boolean configuration. -/
theorem groundEnergy_le {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (J : Sym2 V → ℝ) (h : V → ℝ) (ω : V → Bool) :
    groundEnergy G J h ≤ graphHamiltonian G J h (spinReal ω) :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ ω))

/-- Every graph Ising Hamiltonian attains its ground-state energy at some Boolean configuration. -/
theorem exists_groundState {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (J : Sym2 V → ℝ) (h : V → ℝ) :
    ∃ ω : V → Bool, graphHamiltonian G J h (spinReal ω) = groundEnergy G J h := by
  have hmem := Finset.min'_mem
    ((Finset.univ : Finset (V → Bool)).image (fun ω ↦ graphHamiltonian G J h (spinReal ω)))
    (Finset.univ_nonempty.image _)
  rcases Finset.mem_image.mp hmem with ⟨ω, _, hω⟩; exact ⟨ω, hω⟩

/-- Ground-state manifold $\mathcal{X}_0 = \{\omega \in \{0,1\}^V : \mathcal{H}(\sigma(\omega)) =
\mathcal{H}_0\}$. -/
noncomputable def groundStates {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (J : Sym2 V → ℝ) (h : V → ℝ) : Finset (V → Bool) :=
  let _ : DecidableEq ℝ := Classical.decEq ℝ
  Finset.univ.filter (fun ω ↦ graphHamiltonian G J h (spinReal ω) = groundEnergy G J h)

/-- Membership in `groundStates G J h` holds iff $\omega$ attains `groundEnergy G J h`. -/
@[simp, grind =] theorem mem_groundStates_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (J : Sym2 V → ℝ) (h : V → ℝ) (ω : V → Bool) :
    ω ∈ groundStates G J h ↔ graphHamiltonian G J h (spinReal ω) = groundEnergy G J h := by
  classical
  dsimp only [groundStates]; rw [Finset.mem_filter]; simp only [Finset.mem_univ, true_and]

/-- The ground-state manifold `groundStates G J h` is always nonempty. -/
theorem groundStates_nonempty {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (J : Sym2 V → ℝ) (h : V → ℝ) : (groundStates G J h).Nonempty := by
  obtain ⟨ω, hω⟩ := exists_groundState G J h
  exact ⟨ω, (mem_groundStates_iff G J h ω).mpr hω⟩

/-- Characterization of ground states as global energy minimizers over `V → Bool`. -/
theorem mem_groundStates_iff_forall_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (J : Sym2 V → ℝ) (h : V → ℝ) (ω : V → Bool) :
    ω ∈ groundStates G J h ↔
      ∀ η : V → Bool, graphHamiltonian G J h (spinReal ω) ≤ graphHamiltonian G J h (spinReal η) :=
  by
  rw [mem_groundStates_iff]
  refine ⟨fun hω η ↦ hω ▸ groundEnergy_le G J h η, fun hle ↦ ?_⟩
  obtain ⟨η, hη⟩ := exists_groundState G J h
  exact le_antisymm (hη ▸ hle η) (groundEnergy_le G J h ω)

end GroundStates

/-! ### Binary alphabets `{a, b}` and affine Ising conversion -/

section BinaryAlphabet

/-- Predicate asserting that every coordinate of $\sigma : V \to \mathbb{R}$ takes values in
$\{a, b\}$. -/
def IsAlphabetConfig {V : Type*} (a b : ℝ) (σ : V → ℝ) : Prop := ∀ i, σ i = a ∨ σ i = b
/-- Definitional unfolding of `IsAlphabetConfig`. -/
theorem isAlphabetConfig_def {V : Type*} (a b : ℝ) (σ : V → ℝ) :
    IsAlphabetConfig a b σ = (∀ i, σ i = a ∨ σ i = b) := rfl
@[simp, grind =] theorem isAlphabetConfig_iff {V : Type*} (a b : ℝ) (σ : V → ℝ) :
    IsAlphabetConfig a b σ ↔ ∀ i, σ i = a ∨ σ i = b := Iff.rfl

/-- Configurations taking values in `{1, -1}` are precisely Ising spin vectors. -/
theorem isAlphabetConfig_one_neg_one_iff {V : Type*} (σ : V → ℝ) :
    IsAlphabetConfig 1 (-1) σ ↔ Optimization.Qubo.IsIsingSpinVec σ := Iff.rfl

/-- Configurations taking values in `{0, 1}` are precisely roots of `x * (x - 1) = 0`. -/
theorem isAlphabetConfig_zero_one_iff {V : Type*} (σ : V → ℝ) :
    IsAlphabetConfig 0 1 σ ↔ ∀ i, σ i * (σ i - 1) = 0 := by
  simp only [isAlphabetConfig_iff, mul_eq_zero, sub_eq_zero]

/-- Counterexample to the literal affine formula $x \mapsto \frac{2}{b-a} x - (b+a)$: at $a = 1,
b = 3$ ($a \neq b$), evaluating at $x = a$ yields $-3 \notin \{-1, 1\}$. -/
theorem erratum_remark_2_1_counterexample :
    (1 : ℝ) ≠ 3 ∧ (2 : ℝ) / (3 - 1) * 1 - (3 + 1) = -3 ∧
      (2 : ℝ) / (3 - 1) * 1 - (3 + 1) ≠ 1 ∧ (2 : ℝ) / (3 - 1) * 1 - (3 + 1) ≠ -1 := by
  norm_num

/-- Repaired affine map $x \mapsto \frac{2x - (b + a)}{b - a}$ sending $\{a, b\}$ to $\{-1, 1\}$
when $a \neq b$. -/
noncomputable def alphabetToSpin (a b x : ℝ) : ℝ := (2 * x - (b + a)) / (b - a)
/-- Definitional unfolding of `alphabetToSpin`. -/
theorem alphabetToSpin_def (a b x : ℝ) :
    alphabetToSpin a b x = (2 * x - (b + a)) / (b - a) := rfl
/-- Evaluating `alphabetToSpin a b` at $a$ gives $-1$ whenever $a \neq b$. -/
theorem alphabetToSpin_left {a b : ℝ} (hab : a ≠ b) : alphabetToSpin a b a = -1 := by
  rw [alphabetToSpin_def]; have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm; field_simp [hba]; ring
/-- Evaluating `alphabetToSpin a b` at $b$ gives $+1$ whenever $a \neq b$. -/
theorem alphabetToSpin_right {a b : ℝ} (hab : a ≠ b) : alphabetToSpin a b b = 1 := by
  rw [alphabetToSpin_def]; have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm; field_simp [hba]; ring

/-- Inverse affine map $s \mapsto \frac{(b - a) s + (b + a)}{2}$ sending $\{-1, 1\}$ to
$\{a, b\}$. -/
noncomputable def spinToAlphabet (a b s : ℝ) : ℝ := ((b - a) * s + (b + a)) / 2
/-- Definitional unfolding of `spinToAlphabet`. -/
theorem spinToAlphabet_def (a b s : ℝ) :
    spinToAlphabet a b s = ((b - a) * s + (b + a)) / 2 := rfl
@[simp, grind =] theorem spinToAlphabet_one (a b : ℝ) : spinToAlphabet a b 1 = b := by
  rw [spinToAlphabet_def]; ring
@[simp, grind =] theorem spinToAlphabet_neg_one (a b : ℝ) : spinToAlphabet a b (-1) = a := by
  rw [spinToAlphabet_def]; ring

/-- Left-inverse identity for `spinToAlphabet` and `alphabetToSpin` when $a \neq b$. -/
theorem spinToAlphabet_alphabetToSpin {a b : ℝ} (hab : a ≠ b) (x : ℝ) :
    spinToAlphabet a b (alphabetToSpin a b x) = x := by
  rw [spinToAlphabet_def, alphabetToSpin_def]
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm; field_simp [hba]; ring

/-- Right-inverse identity for `alphabetToSpin` and `spinToAlphabet` when $a \neq b$. -/
theorem alphabetToSpin_spinToAlphabet {a b : ℝ} (hab : a ≠ b) (s : ℝ) :
    alphabetToSpin a b (spinToAlphabet a b s) = s := by
  rw [alphabetToSpin_def, spinToAlphabet_def]
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm; field_simp [hba]; ring

/-- Bundled affine bijection $\{a, b\} \simeq \{1, -1\}$ whenever $a \neq b$. -/
noncomputable def alphabetSpinEquiv {a b : ℝ} (hab : a ≠ b) :
    {x : ℝ // x = a ∨ x = b} ≃ {s : ℝ // s = 1 ∨ s = -1} where
  toFun x := ⟨alphabetToSpin a b x.1, by
    rcases x.2 with hx | hx
    · exact Or.inr (by rw [hx, alphabetToSpin_left hab])
    · exact Or.inl (by rw [hx, alphabetToSpin_right hab])⟩
  invFun s := ⟨spinToAlphabet a b s.1, by
    rcases s.2 with hs | hs
    · exact Or.inr (by rw [hs, spinToAlphabet_one])
    · exact Or.inl (by rw [hs, spinToAlphabet_neg_one])⟩
  left_inv x := Subtype.ext (spinToAlphabet_alphabetToSpin hab x.1)
  right_inv s := Subtype.ext (alphabetToSpin_spinToAlphabet hab s.1)

@[simp, grind =] theorem alphabetSpinEquiv_apply_coe {a b : ℝ} (hab : a ≠ b)
    (x : {x : ℝ // x = a ∨ x = b}) :
    ((alphabetSpinEquiv hab x : {s : ℝ // s = 1 ∨ s = -1}) : ℝ) = alphabetToSpin a b x.1 := rfl
@[simp, grind =] theorem alphabetSpinEquiv_symm_apply_coe {a b : ℝ} (hab : a ≠ b)
    (s : {s : ℝ // s = 1 ∨ s = -1}) :
    (((alphabetSpinEquiv hab).symm s : {x : ℝ // x = a ∨ x = b}) : ℝ) = spinToAlphabet a b s.1 :=
  rfl

/-- Map a Boolean configuration $\omega : V \to \mathrm{Bool}$ to an $\{a, b\}^V$ configuration
via `spinToAlphabet a b (spinReal ω i)`. -/
noncomputable def spinVecToAlphabetVec {V : Type*} (a b : ℝ) (ω : V → Bool) (i : V) : ℝ :=
  spinToAlphabet a b (spinReal ω i)
/-- Definitional unfolding of `spinVecToAlphabetVec`. -/
theorem spinVecToAlphabetVec_def {V : Type*} (a b : ℝ) (ω : V → Bool) :
    spinVecToAlphabetVec a b ω = fun i ↦ spinToAlphabet a b (spinReal ω i) := rfl
@[simp, grind =] theorem spinVecToAlphabetVec_apply {V : Type*} (a b : ℝ) (ω : V → Bool)
    (i : V) : spinVecToAlphabetVec a b ω i = spinToAlphabet a b (spinReal ω i) := rfl

/-- Every image of `spinVecToAlphabetVec a b` takes values in `{a, b}`. -/
theorem isAlphabetConfig_spinVecToAlphabetVec {V : Type*} (a b : ℝ) (ω : V → Bool) :
    IsAlphabetConfig a b (spinVecToAlphabetVec a b ω) := fun i ↦ by
  cases h : ω i <;> [exact Or.inl (by simp [h]); exact Or.inr (by simp [h])]

/-- Explicit bijection `Bool ≃ {x : ℝ // x = a ∨ x = b}` sending `false ↦ a` and `true ↦ b`
whenever $a \neq b$. -/
noncomputable def boolAlphabetEquiv {a b : ℝ} (hab : a ≠ b) :
    Bool ≃ {x : ℝ // x = a ∨ x = b} where
  toFun q := ⟨spinToAlphabet a b (ProbabilityTheory.isingSpin q), by
    cases q <;> [exact Or.inl (by simp); exact Or.inr (by simp)]⟩
  invFun x :=
    let _ : DecidableEq ℝ := Classical.decEq ℝ
    if x.1 = b then true else false
  left_inv q := by
    classical
    cases q <;> simp [hab]
  right_inv x := by
    classical
    apply Subtype.ext
    rcases x.2 with hx | hx <;> simp [hx, hab]

@[simp, grind =] theorem boolAlphabetEquiv_apply_coe {a b : ℝ} (hab : a ≠ b) (q : Bool) :
    ((boolAlphabetEquiv hab q : {x : ℝ // x = a ∨ x = b}) : ℝ) =
      spinToAlphabet a b (ProbabilityTheory.isingSpin q) := rfl
@[simp, grind =] theorem boolAlphabetEquiv_symm_left {a b : ℝ} (hab : a ≠ b) :
    (boolAlphabetEquiv hab).symm ⟨a, Or.inl rfl⟩ = false := by
  classical
  dsimp only [boolAlphabetEquiv, Equiv.coe_fn_symm_mk]; simp [hab]
@[simp, grind =] theorem boolAlphabetEquiv_symm_right {a b : ℝ} (hab : a ≠ b) :
    (boolAlphabetEquiv hab).symm ⟨b, Or.inr rfl⟩ = true := by
  classical
  dsimp only [boolAlphabetEquiv, Equiv.coe_fn_symm_mk]; simp

/-- Vector-level bijection `(V → Bool) ≃ {σ : V → ℝ // IsAlphabetConfig a b σ}` whenever $a \neq b$.
-/
noncomputable def configAlphabetEquiv {V : Type*} {a b : ℝ} (hab : a ≠ b) :
    (V → Bool) ≃ {σ : V → ℝ // IsAlphabetConfig a b σ} where
  toFun ω := ⟨spinVecToAlphabetVec a b ω, isAlphabetConfig_spinVecToAlphabetVec a b ω⟩
  invFun σ i := (boolAlphabetEquiv hab).symm ⟨σ.1 i, σ.2 i⟩
  left_inv ω := by ext i; exact (boolAlphabetEquiv hab).left_inv (ω i)
  right_inv σ := by
    ext i; simp only [spinVecToAlphabetVec_apply, spinReal_apply]
    rw [← boolAlphabetEquiv_apply_coe hab]
    exact congrArg Subtype.val ((boolAlphabetEquiv hab).right_inv ⟨σ.1 i, σ.2 i⟩)

@[simp, grind =] theorem configAlphabetEquiv_apply_coe {V : Type*} {a b : ℝ} (hab : a ≠ b)
    (ω : V → Bool) :
    ((configAlphabetEquiv hab ω : {σ : V → ℝ // IsAlphabetConfig a b σ}) : V → ℝ) =
      spinVecToAlphabetVec a b ω := rfl

/-- Bridge from `alphabetToSpin 0 1` to `Optimization.Qubo.binaryToIsing` (with negated spin
convention $x \in \{0,1\} \mapsto 2x - 1 = -(1 - 2x)$). -/
theorem alphabetToSpin_zero_one_eq_neg_binaryToIsing {V : Type*} (x : V → ℝ) :
    (fun i ↦ alphabetToSpin 0 1 (x i)) = -Optimization.Qubo.binaryToIsing x := by
  ext i; simp only [Pi.neg_apply, Optimization.Qubo.binaryToIsing_apply, alphabetToSpin_def]; ring

/-- Bridge from `spinToAlphabet 0 1` to `Optimization.Qubo.isingToBinary` (with negated spin
convention $s \mapsto \frac{1 + s}{2} = \frac{1 - (-s)}{2}$). -/
theorem spinToAlphabet_zero_one_eq_isingToBinary_neg {V : Type*} (z : V → ℝ) :
    (fun i ↦ spinToAlphabet 0 1 (z i)) = Optimization.Qubo.isingToBinary (-z) := by
  ext i; simp only [Optimization.Qubo.isingToBinary_apply, Pi.neg_apply, spinToAlphabet_def]; ring

/-- Exact match between `alphabetToSpin 1 0` and `Optimization.Qubo.binaryToIsing`. -/
theorem alphabetToSpin_one_zero_eq_binaryToIsing {V : Type*} (x : V → ℝ) :
    (fun i ↦ alphabetToSpin 1 0 (x i)) = Optimization.Qubo.binaryToIsing x := by
  ext i; simp only [Optimization.Qubo.binaryToIsing_apply, alphabetToSpin_def]; ring

/-- Exact match between `spinToAlphabet 1 0` and `Optimization.Qubo.isingToBinary`. -/
theorem spinToAlphabet_one_zero_eq_isingToBinary {V : Type*} (z : V → ℝ) :
    (fun i ↦ spinToAlphabet 1 0 (z i)) = Optimization.Qubo.isingToBinary z := by
  ext i; simp only [Optimization.Qubo.isingToBinary_apply, spinToAlphabet_def]; ring

/-- Transformed pairwise couplings $J' = \left(\frac{b - a}{2}\right)^2 J$ under `spinToAlphabet`.
-/
noncomputable def alphabetCoupling {V : Type*} (a b : ℝ) (J : Sym2 V → ℝ) : Sym2 V → ℝ :=
  ((b - a) / 2) ^ 2 • J
/-- Definitional unfolding of `alphabetCoupling`. -/
theorem alphabetCoupling_def {V : Type*} (a b : ℝ) (J : Sym2 V → ℝ) :
    alphabetCoupling a b J = ((b - a) / 2) ^ 2 • J := rfl
@[simp, grind =] theorem alphabetCoupling_apply {V : Type*} (a b : ℝ) (J : Sym2 V → ℝ)
    (e : Sym2 V) : alphabetCoupling a b J e = ((b - a) / 2) ^ 2 * J e := rfl

/-- Transformed external field
$h'_i = \frac{b - a}{2} \left(h_i + \frac{b + a}{2} \sum_{j : \mathrm{Adj}\, i\, j}
J(s(i, j))\right)$ under `spinToAlphabet a b`. -/
noncomputable def alphabetField {V : Type*} [Fintype V] (G : SimpleGraph V) (J : Sym2 V → ℝ)
    (h : V → ℝ) (a b : ℝ) (i : V) : ℝ :=
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  ((b - a) / 2) * (h i + ((b + a) / 2) * ∑ j ∈ Finset.univ.filter (G.Adj i), J s(i, j))

/-- Unfolding of `alphabetField` for an arbitrary `DecidableRel G.Adj` instance. -/
theorem alphabetField_apply {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (J : Sym2 V → ℝ) (h : V → ℝ) (a b : ℝ) (i : V) :
    alphabetField G J h a b i =
      ((b - a) / 2) * (h i + ((b + a) / 2) * ∑ j ∈ Finset.univ.filter (G.Adj i), J s(i, j)) :=
  by
  classical
  dsimp only [alphabetField]; congr 4
  exact congrArg (fun inst ↦ @Finset.filter V (G.Adj i) inst Finset.univ) (Subsingleton.elim _ _)

/-- Constant energy offset $-\left(\frac{b + a}{2}\right)^2 \sum_{e \in E(G)} J_e -
\frac{b + a}{2} \sum_{i \in V} h_i$ induced by `spinToAlphabet a b`. -/
noncomputable def alphabetConstShift {V : Type*} [Fintype V] (G : SimpleGraph V)
    (J : Sym2 V → ℝ) (h : V → ℝ) (a b : ℝ) : ℝ :=
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj;
  -((b + a) / 2) ^ 2 * (∑ e ∈ G.edgeFinset, J e) - ((b + a) / 2) * ∑ i : V, h i

/-- Unfolding of `alphabetConstShift` for an arbitrary `Fintype G.edgeSet` instance. -/
theorem alphabetConstShift_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (J : Sym2 V → ℝ) (h : V → ℝ) (a b : ℝ) :
    alphabetConstShift G J h a b =
      -((b + a) / 2) ^ 2 * (∑ e ∈ G.edgeFinset, J e) - ((b + a) / 2) * ∑ i : V, h i := by
  classical
  dsimp only [alphabetConstShift]; congr 3
  exact congrArg (@SimpleGraph.edgeFinset V G) (Subsingleton.elim _ _)

/-- **Affine Ising conversion identity**: substituting $\sigma_i = \frac{b-a}{2} s_i +
\frac{b+a}{2}$ into `graphHamiltonian G J h` produces an equivalent graph Ising Hamiltonian with
couplings `alphabetCoupling a b J`, external field `alphabetField G J h a b`, and constant offset
`alphabetConstShift G J h a b`. -/
theorem graphHamiltonian_spinToAlphabet {V : Type*} [Fintype V]
    (G : SimpleGraph V) (J : Sym2 V → ℝ) (h : V → ℝ) (a b : ℝ) (s : V → ℝ) :
    graphHamiltonian G J h (fun i ↦ spinToAlphabet a b (s i)) =
      graphHamiltonian G (alphabetCoupling a b J) (alphabetField G J h a b) s +
        alphabetConstShift G J h a b := by
  classical
  set α : ℝ := (b - a) / 2; set β : ℝ := (b + a) / 2
  have hspin (i : V) : spinToAlphabet a b (s i) = α * s i + β := by
    rw [spinToAlphabet_def]; simp only [α, β]; ring
  have hsymm_lin : ∀ i j : V, J s(i, j) * (s i + s j) = J s(j, i) * (s j + s i) := fun i j ↦ by
    rw [Sym2.eq_swap, add_comm]
  have htwo := two_mul_sum_edgeFinset G (fun i j ↦ J s(i, j) * (s i + s j)) hsymm_lin
  have hswap : (∑ i : V, ∑ j ∈ Finset.univ.filter (G.Adj i), J s(i, j) * s j) =
      ∑ i : V, ∑ j ∈ Finset.univ.filter (G.Adj i), J s(i, j) * s i := by
    simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hij : G.Adj i j
    · simp [hij, hij.symm, Sym2.eq_swap]
    · have hji : ¬ G.Adj j i := fun h1 ↦ hij h1.symm; simp [hij, hji]
  have hcross : ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun i j ↦ J s(i, j) * (s i + s j), hsymm_lin⟩ e =
      ∑ i : V, (∑ j ∈ Finset.univ.filter (G.Adj i), J s(i, j)) * s i := by
    have hsplit : (∑ i : V, ∑ j ∈ Finset.univ.filter (G.Adj i), J s(i, j) * (s i + s j)) =
        (∑ i : V, ∑ j ∈ Finset.univ.filter (G.Adj i), J s(i, j) * s i) +
          (∑ i : V, ∑ j ∈ Finset.univ.filter (G.Adj i), J s(i, j) * s j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hrhs : (∑ i : V, ∑ j ∈ Finset.univ.filter (G.Adj i), J s(i, j) * (s i + s j)) =
        2 * ∑ i : V, (∑ j ∈ Finset.univ.filter (G.Adj i), J s(i, j)) * s i := by
      rw [hsplit, hswap, ← two_mul]
      exact congrArg (2 * ·) (Finset.sum_congr rfl fun i _ ↦ (Finset.sum_mul _ _ _).symm)
    linarith
  have hquad_edge : ∑ e ∈ G.edgeFinset, J e * edgeSpinProd (fun i ↦ spinToAlphabet a b (s i)) e =
      α ^ 2 * ∑ e ∈ G.edgeFinset, J e * edgeSpinProd s e +
        α * β * ∑ e ∈ G.edgeFinset,
          Sym2.lift ⟨fun i j ↦ J s(i, j) * (s i + s j), hsymm_lin⟩ e +
        β ^ 2 * ∑ e ∈ G.edgeFinset, J e := by
    have hterm : ∀ e ∈ G.edgeFinset, J e * edgeSpinProd (fun i ↦ spinToAlphabet a b (s i)) e =
        α ^ 2 * (J e * edgeSpinProd s e) +
          α * β * Sym2.lift ⟨fun i j ↦ J s(i, j) * (s i + s j), hsymm_lin⟩ e + β ^ 2 * J e := by
      intro e _
      induction e using Sym2.ind with
      | _ i j => simp only [edgeSpinProd_mk, hspin, Sym2.lift_mk]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
  have hquad_rhs : graphHamiltonianQuad G (alphabetCoupling a b J) s =
      -(α ^ 2 * ∑ e ∈ G.edgeFinset, J e * edgeSpinProd s e) := by
    rw [graphHamiltonianQuad_def]; simp only [alphabetCoupling_apply, α, mul_assoc]
    rw [← Finset.mul_sum]
  have hlin_lhs : graphHamiltonianLin h (fun i ↦ spinToAlphabet a b (s i)) =
      -(α * ∑ i : V, h i * s i) - β * ∑ i : V, h i := by
    rw [graphHamiltonianLin_def]
    have h1 : ∑ i : V, h i * spinToAlphabet a b (s i) =
        α * ∑ i : V, h i * s i + β * ∑ i : V, h i := by
      calc ∑ i : V, h i * spinToAlphabet a b (s i)
          = ∑ i : V, (α * (h i * s i) + β * h i) :=
              Finset.sum_congr rfl fun i _ ↦ by rw [hspin]; ring
        _ = α * ∑ i : V, h i * s i + β * ∑ i : V, h i := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    linarith
  have hlin_rhs : graphHamiltonianLin (alphabetField G J h a b) s =
      -(α * ∑ i : V, h i * s i +
        α * β * ∑ i : V, (∑ j ∈ Finset.univ.filter (G.Adj i), J s(i, j)) * s i) := by
    rw [graphHamiltonianLin_def]; congr 1
    calc ∑ i : V, alphabetField G J h a b i * s i
        = ∑ i : V, (α * (h i * s i) +
            α * β * ((∑ j ∈ Finset.univ.filter (G.Adj i), J s(i, j)) * s i)) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [alphabetField_apply]; simp only [α, β]; ring
      _ = α * ∑ i : V, h i * s i +
            α * β * ∑ i : V, (∑ j ∈ Finset.univ.filter (G.Adj i), J s(i, j)) * s i := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [graphHamiltonian_def, graphHamiltonianQuad_def, hquad_edge, hcross, hlin_lhs,
    graphHamiltonian_def, hquad_rhs, hlin_rhs, alphabetConstShift_def]
  simp only [α, β]; ring

/-- On a symmetric alphabet `{-a, a}` (`a + b = 0`) with zero external field `h = 0`, the
induced Ising external field `alphabetField` vanishes identically. -/
theorem alphabetField_zero_of_add_eq_zero {V : Type*} [Fintype V] (G : SimpleGraph V)
    (J : Sym2 V → ℝ) {a b : ℝ} (hab : a + b = 0) : alphabetField G J 0 a b = 0 := by
  classical
  ext i; rw [alphabetField_apply]
  have hba : (b + a) / 2 = 0 := by linarith
  simp [hba]

/-- Specialization of `alphabetField_zero_of_add_eq_zero` to `b = -a`. -/
@[simp, grind =] theorem alphabetField_neg_self_zero {V : Type*} [Fintype V] (G : SimpleGraph V)
    (J : Sym2 V → ℝ) (a : ℝ) : alphabetField G J 0 a (-a) = 0 :=
  alphabetField_zero_of_add_eq_zero G J (add_neg_cancel a)

/-- When `a + b = 0`, the constant energy shift `alphabetConstShift` vanishes identically. -/
theorem alphabetConstShift_eq_zero_of_add_eq_zero {V : Type*} [Fintype V]
    (G : SimpleGraph V) (J : Sym2 V → ℝ) (h : V → ℝ) {a b : ℝ} (hab : a + b = 0) :
    alphabetConstShift G J h a b = 0 := by
  classical
  rw [alphabetConstShift_def]
  have hba : (b + a) / 2 = 0 := by linarith
  simp [hba]

/-- Specialization of `alphabetConstShift_eq_zero_of_add_eq_zero` to `b = -a` and `h = 0`. -/
@[simp, grind =] theorem alphabetConstShift_neg_self_zero {V : Type*} [Fintype V]
    (G : SimpleGraph V) (J : Sym2 V → ℝ) (a : ℝ) :
    alphabetConstShift G J 0 a (-a) = 0 :=
  alphabetConstShift_eq_zero_of_add_eq_zero G J 0 (add_neg_cancel a)

/-- On a symmetric alphabet `{-a, a}` with zero external field ($h = 0$), the affine conversion
creates no linear terms and no constant energy offset. -/
theorem graphHamiltonian_spinToAlphabet_neg_self_zero {V : Type*} [Fintype V]
    (G : SimpleGraph V) (J : Sym2 V → ℝ) (a : ℝ) (s : V → ℝ) :
    graphHamiltonian G J 0 (fun i ↦ spinToAlphabet a (-a) (s i)) =
      graphHamiltonian G (alphabetCoupling a (-a) J) 0 s := by
  rw [graphHamiltonian_spinToAlphabet, alphabetField_neg_self_zero,
    alphabetConstShift_neg_self_zero, add_zero]

/-- Global minimization over `{a, b}^V` of `graphHamiltonian G J h` is equivalent, via
`spinVecToAlphabetVec a b`, to membership in `groundStates` of the converted Ising Hamiltonian. -/
theorem graphHamiltonian_spinVecToAlphabetVec_min_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (J : Sym2 V → ℝ) (h : V → ℝ) {a b : ℝ} (hab : a ≠ b) (ω : V → Bool) :
    (∀ σ : V → ℝ, IsAlphabetConfig a b σ →
        graphHamiltonian G J h (spinVecToAlphabetVec a b ω) ≤ graphHamiltonian G J h σ) ↔
      ω ∈ groundStates G (alphabetCoupling a b J) (alphabetField G J h a b) := by
  rw [mem_groundStates_iff_forall_le]
  constructor
  · intro hmin η
    have hle := hmin (spinVecToAlphabetVec a b η) (isAlphabetConfig_spinVecToAlphabetVec a b η)
    simp only [spinVecToAlphabetVec_def] at hle
    rw [graphHamiltonian_spinToAlphabet, graphHamiltonian_spinToAlphabet] at hle; linarith
  · intro hmin σ hσ
    let η : V → Bool := (configAlphabetEquiv hab).symm ⟨σ, hσ⟩
    have hη_eq : spinVecToAlphabetVec a b η = σ := by
      rw [← configAlphabetEquiv_apply_coe hab]
      exact congrArg Subtype.val ((configAlphabetEquiv hab).apply_symm_apply ⟨σ, hσ⟩)
    rw [← hη_eq]; simp only [spinVecToAlphabetVec_def]
    rw [graphHamiltonian_spinToAlphabet, graphHamiltonian_spinToAlphabet]; linarith [hmin η]

end BinaryAlphabet

/-! ### Hamming distance -/

section HammingDistance

/-- Hamming distance $d_H(\sigma, \tau) = |\{i \in V : \sigma_i \neq \tau_i\}|$ between two
configurations on a finite vertex set $V$. -/
def hammingDistance {V α : Type*} [Fintype V] [DecidableEq α] (σ τ : V → α) : ℕ :=
  (Finset.univ.filter (fun i : V ↦ σ i ≠ τ i)).card
/-- Definitional unfolding of `hammingDistance`. -/
theorem hammingDistance_def {V α : Type*} [Fintype V] [DecidableEq α] (σ τ : V → α) :
    hammingDistance σ τ = (Finset.univ.filter (fun i : V ↦ σ i ≠ τ i)).card := rfl
@[simp, grind =] theorem hammingDistance_self {V α : Type*} [Fintype V] [DecidableEq α]
    (σ : V → α) : hammingDistance σ σ = 0 := by simp [hammingDistance_def]

/-- Symmetry of the Hamming distance. -/
theorem hammingDistance_comm {V α : Type*} [Fintype V] [DecidableEq α] (σ τ : V → α) :
    hammingDistance σ τ = hammingDistance τ σ := by simp only [hammingDistance_def, ne_comm]

/-- Triangle inequality for the Hamming distance. -/
theorem hammingDistance_triangle {V α : Type*} [Fintype V] [DecidableEq α] (σ τ ρ : V → α) :
    hammingDistance σ ρ ≤ hammingDistance σ τ + hammingDistance τ ρ := by
  classical
  rw [hammingDistance_def, hammingDistance_def, hammingDistance_def]
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hi ⊢
  by_cases hστ : σ i = τ i
  · exact Or.inr (fun hτρ ↦ hi (hστ.trans hτρ))
  · exact Or.inl hστ

@[simp, grind =] theorem hammingDistance_eq_zero_iff {V α : Type*} [Fintype V] [DecidableEq α]
    (σ τ : V → α) : hammingDistance σ τ = 0 ↔ σ = τ := by
  rw [hammingDistance_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff, funext_iff]; simp

/-- The Hamming distance between any two configurations on `V` is bounded by `Fintype.card V`. -/
theorem hammingDistance_le_card {V α : Type*} [Fintype V] [DecidableEq α] (σ τ : V → α) :
    hammingDistance σ τ ≤ Fintype.card V := Finset.card_filter_le _ _

/-- Kronecker-delta sum formula for the Hamming distance:
$d_H(\sigma, \tau) = \sum_{i \in V} (1 - \delta_{\sigma_i \tau_i})$. -/
theorem hammingDistance_cast_eq_sum {V α : Type*} [Fintype V] [DecidableEq α] (σ τ : V → α) :
    (hammingDistance σ τ : ℝ) = ∑ i : V, (1 - if σ i = τ i then (1 : ℝ) else 0) := by
  rw [hammingDistance_def, Finset.card_filter]; push_cast
  refine Finset.sum_congr rfl fun i _ ↦ ?_; by_cases h : σ i = τ i <;> simp [h]

/-- Exact agreement between `hammingDistance` and Mathlib's `hammingDist` (including on
`V → Bool`). -/
theorem hammingDistance_eq_hammingDist {V α : Type*} [Fintype V] [DecidableEq α] (σ τ : V → α) :
    hammingDistance σ τ = hammingDist σ τ := rfl

/-- Hamming distance from a configuration $\sigma$ to a nonempty finite set of configurations
$T$, defined as $\min_{\tau \in T} d_H(\sigma, \tau)$. -/
def hammingDistToSet {V α : Type*} [Fintype V] [DecidableEq α] (σ : V → α)
    {T : Finset (V → α)} (hT : T.Nonempty) : ℕ :=
  (T.image (hammingDistance σ)).min' (hT.image _)
/-- Definitional unfolding of `hammingDistToSet`. -/
theorem hammingDistToSet_def {V α : Type*} [Fintype V] [DecidableEq α] (σ : V → α)
    {T : Finset (V → α)} (hT : T.Nonempty) :
    hammingDistToSet σ hT = (T.image (hammingDistance σ)).min' (hT.image _) := rfl

/-- `hammingDistToSet σ hT` is at most the distance to any member of `T`. -/
theorem hammingDistToSet_le_of_mem {V α : Type*} [Fintype V] [DecidableEq α] (σ : V → α)
    {T : Finset (V → α)} (hT : T.Nonempty) {τ : V → α} (hτ : τ ∈ T) :
    hammingDistToSet σ hT ≤ hammingDistance σ τ :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem _ hτ)

/-- There exists a witness $\tau \in T$ realizing `hammingDistToSet σ hT`. -/
theorem exists_mem_hammingDistToSet_eq {V α : Type*} [Fintype V] [DecidableEq α] (σ : V → α)
    {T : Finset (V → α)} (hT : T.Nonempty) :
    ∃ τ ∈ T, hammingDistToSet σ hT = hammingDistance σ τ := by
  have hmem := Finset.min'_mem (T.image (hammingDistance σ)) (hT.image _)
  rcases Finset.mem_image.mp hmem with ⟨τ, hτT, hτ⟩; exact ⟨τ, hτT, hτ.symm⟩

/-- Distance from $\sigma$ to $T$ is zero if and only if $\sigma \in T$. -/
@[simp, grind =] theorem hammingDistToSet_eq_zero_iff {V α : Type*} [Fintype V] [DecidableEq α]
    (σ : V → α) {T : Finset (V → α)} (hT : T.Nonempty) :
    hammingDistToSet σ hT = 0 ↔ σ ∈ T := by
  constructor
  · intro hzero; rcases exists_mem_hammingDistToSet_eq σ hT with ⟨τ, hτT, hdist⟩
    rw [hzero, eq_comm, hammingDistance_eq_zero_iff] at hdist; rwa [hdist]
  · intro hσ
    exact Nat.le_zero.mp ((hammingDistToSet_le_of_mem σ hT hσ).trans_eq (hammingDistance_self σ))

end HammingDistance

/-! ### Non-vacuity witness on `completeGraph (Fin 3)` -/

section Witness

/-- Complete graph on three vertices used for the non-vacuity witness. -/
def witnessGraph : SimpleGraph (Fin 3) := completeGraph (Fin 3)
/-- Uniformly nonzero antiferromagnetic coupling $J \equiv -1$ on `witnessGraph`. -/
def witnessJ : Sym2 (Fin 3) → ℝ := fun _ ↦ -1
/-- Uniformly nonzero external magnetic field $h \equiv 1$ on `Fin 3`. -/
def witnessH : Fin 3 → ℝ := fun _ ↦ 1
/-- Boolean ground-state configuration `![true, true, false]` on `Fin 3`. -/
def witnessConfig : Fin 3 → Bool := ![true, true, false]

private lemma witness_hamiltonian_eval (ω : Fin 3 → Bool) :
    graphHamiltonian witnessGraph witnessJ witnessH (spinReal ω) =
      (ProbabilityTheory.isingSpin (ω 0) * ProbabilityTheory.isingSpin (ω 1) +
        ProbabilityTheory.isingSpin (ω 0) * ProbabilityTheory.isingSpin (ω 2) +
        ProbabilityTheory.isingSpin (ω 1) * ProbabilityTheory.isingSpin (ω 2)) -
      (ProbabilityTheory.isingSpin (ω 0) + ProbabilityTheory.isingSpin (ω 1) +
        ProbabilityTheory.isingSpin (ω 2)) := by
  classical
  rw [graphHamiltonian_spinReal_eq_isingHamiltonian, ProbabilityTheory.isingHamiltonian_def]
  simp only [Fin.sum_univ_three, adjCouplingMatrix_apply, witnessGraph, completeGraph, top_adj,
    ne_eq, witnessJ, witnessH]
  norm_num [Fin.ext_iff]; ring

private lemma witness_hamiltonian_witnessConfig :
    graphHamiltonian witnessGraph witnessJ witnessH (spinReal witnessConfig) = -2 := by
  rw [witness_hamiltonian_eval]; simp [witnessConfig]; norm_num

/-- Non-vacuity witness on `completeGraph (Fin 3)` with nonzero `witnessJ`, nonzero `witnessH`,
exact ground energy `-2`, degenerate ground state `witnessConfig`, `{a = 2, b = 5}` affine
Ising conversion, and Hamming distance checks. -/
theorem witness_fin_three_properties :
    (∀ e, witnessJ e ≠ 0) ∧ (∀ i, witnessH i ≠ 0) ∧
    groundEnergy witnessGraph witnessJ witnessH = -2 ∧
    witnessConfig ∈ groundStates witnessGraph witnessJ witnessH ∧
    IsAlphabetConfig 2 5 (spinVecToAlphabetVec 2 5 witnessConfig) ∧
    graphHamiltonian witnessGraph witnessJ witnessH (spinVecToAlphabetVec 2 5 witnessConfig) =
      33 ∧
    graphHamiltonian witnessGraph (alphabetCoupling 2 5 witnessJ)
      (alphabetField witnessGraph witnessJ witnessH 2 5) (spinReal witnessConfig) +
      alphabetConstShift witnessGraph witnessJ witnessH 2 5 = 33 ∧
    hammingDistance witnessConfig ![true, false, true] = 2 ∧
    hammingDistToSet ![true, true, true]
      (groundStates_nonempty witnessGraph witnessJ witnessH) = 1 := by
  classical
  have hground : groundEnergy witnessGraph witnessJ witnessH = -2 := by
    refine le_antisymm (witness_hamiltonian_witnessConfig ▸
      groundEnergy_le witnessGraph witnessJ witnessH witnessConfig) ?_
    obtain ⟨ω, hω⟩ := exists_groundState witnessGraph witnessJ witnessH
    rw [← hω, witness_hamiltonian_eval]
    cases h0 : ω 0 <;> cases h1 : ω 1 <;> cases h2 : ω 2 <;> norm_num
  have hmem : witnessConfig ∈ groundStates witnessGraph witnessJ witnessH :=
    (mem_groundStates_iff _ _ _ _).mpr (witness_hamiltonian_witnessConfig.trans hground.symm)
  have hconst : alphabetConstShift witnessGraph witnessJ witnessH 2 5 = 105 / 4 := by
    rw [alphabetConstShift_def]
    have hcard : witnessGraph.edgeFinset.card = 3 := by
      have hfin : witnessGraph.edgeFinset = (⊤ : SimpleGraph (Fin 3)).edgeFinset :=
        congrArg (@SimpleGraph.edgeFinset (Fin 3) ⊤) (Subsingleton.elim _ _)
      rw [hfin, SimpleGraph.card_edgeFinset_top_eq_card_choose_two]; decide
    have hedge : ∑ e ∈ witnessGraph.edgeFinset, witnessJ e = -3 := by
      simp only [witnessJ, Finset.sum_const, nsmul_eq_mul, hcard]; norm_num
    rw [hedge, show ∑ i : Fin 3, witnessH i = 3 by simp [witnessH]]; norm_num
  have hfield : ∀ i : Fin 3, alphabetField witnessGraph witnessJ witnessH 2 5 i = -9 := by
    intro i; rw [alphabetField_apply]
    have hcard_nbr : (Finset.univ.filter (witnessGraph.Adj i)).card = 2 := by
      have hflt : Finset.univ.filter (witnessGraph.Adj i) =
          Finset.univ.filter (fun j : Fin 3 ↦ i ≠ j) := by
        ext j; rw [Finset.mem_filter, Finset.mem_filter]; simp [witnessGraph]
      rw [hflt]; fin_cases i <;> decide
    have hadj : ∑ j ∈ Finset.univ.filter (witnessGraph.Adj i), witnessJ s(i, j) = -2 := by
      simp only [witnessJ, Finset.sum_const, nsmul_eq_mul, hcard_nbr]; norm_num
    simp only [witnessH, hadj]; norm_num
  have hq : graphHamiltonianQuad witnessGraph witnessJ (spinReal witnessConfig) = -1 := by
    have hlin_w : graphHamiltonianLin witnessH (spinReal witnessConfig) = -1 := by
      rw [graphHamiltonianLin_def]
      simp only [Fin.sum_univ_three, witnessH, spinReal_apply, witnessConfig]; norm_num
    linarith [witness_hamiltonian_witnessConfig,
      graphHamiltonian_def witnessGraph witnessJ witnessH (spinReal witnessConfig)]
  have hrhs : graphHamiltonian witnessGraph (alphabetCoupling 2 5 witnessJ)
      (alphabetField witnessGraph witnessJ witnessH 2 5) (spinReal witnessConfig) +
      alphabetConstShift witnessGraph witnessJ witnessH 2 5 = 33 := by
    have hquad : graphHamiltonianQuad witnessGraph (alphabetCoupling 2 5 witnessJ)
        (spinReal witnessConfig) = -(9 / 4) := by
      rw [alphabetCoupling, graphHamiltonianQuad_smul, hq]; norm_num
    have hlin : graphHamiltonianLin (alphabetField witnessGraph witnessJ witnessH 2 5)
        (spinReal witnessConfig) = 9 := by
      rw [graphHamiltonianLin_def]
      simp only [Fin.sum_univ_three, hfield, spinReal_apply, witnessConfig]; norm_num
    rw [graphHamiltonian_def, hquad, hlin, hconst]; norm_num
  have hlhs : graphHamiltonian witnessGraph witnessJ witnessH
      (spinVecToAlphabetVec 2 5 witnessConfig) = 33 := by
    simp only [spinVecToAlphabetVec_def]; rw [graphHamiltonian_spinToAlphabet]; exact hrhs
  have hset : hammingDistToSet ![true, true, true]
      (groundStates_nonempty witnessGraph witnessJ witnessH) = 1 := by
    refine le_antisymm
      ((hammingDistToSet_le_of_mem _ _ hmem).trans_eq (by rw [hammingDistance_def]; decide)) ?_
    obtain ⟨τ, hτmem, hτeq⟩ := exists_mem_hammingDistToSet_eq ![true, true, true]
      (groundStates_nonempty witnessGraph witnessJ witnessH)
    rw [hτeq]; by_contra hlt
    have hzero : hammingDistance ![true, true, true] τ = 0 := by omega
    rw [hammingDistance_eq_zero_iff] at hzero; subst hzero
    have hval := (mem_groundStates_iff _ _ _ _).mp hτmem
    rw [hground, witness_hamiltonian_eval] at hval; norm_num at hval
  refine ⟨fun _ ↦ by norm_num [witnessJ], fun _ ↦ by norm_num [witnessH], hground, hmem,
    isAlphabetConfig_spinVecToAlphabetVec 2 5 witnessConfig, hlhs, hrhs,
    by rw [hammingDistance_def]; decide, hset⟩

end Witness

end Papers.arxiv_2211_11556
