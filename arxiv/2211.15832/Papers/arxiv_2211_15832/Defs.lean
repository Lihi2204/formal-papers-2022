module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eunok Bae, Soojoon Lee, "Recursive QAOA
   outperforms the original QAOA for the MAX-CUT problem on complete graphs", arXiv:2211.15832,
   https://arxiv.org/abs/2211.15832, DOI: https://doi.org/10.1007/s11128-024-04286-0. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.BitString.Sign
public import CslibFrontier.Foundations.Quantum.Measurement
public import CslibFrontier.Foundations.Quantum.PauliTwirl
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Fin.VecNotation

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for QAOA and RQAOA on MAX-CUT and Ising Hamiltonians

This module formalizes the mathematical setup of Sections 2 and 3 of Eunok Bae and Soojoon Lee,
"Recursive QAOA outperforms the original QAOA for the MAX-CUT problem on complete graphs"
(`arXiv:2211.15832`, `main.tex`, Sections 2 and 3):

- Classical MAX-CUT cost function `maxCutCost` and optimum `maxCutOpt` on a finite simple graph
  `G : SimpleGraph V`.
- General weighted Ising Hamiltonians `IsingHamiltonian V` (`H = c I + ∑_{i < j} J_{ij} Z_i Z_j`)
  and their MAX-CUT specialization `IsingHamiltonian.maxCut G`.
- Multi-qubit Pauli operators `pauliXSite`, `pauliZSite` built on `Cslib.Quantum.pauliXPow` and
  `Cslib.Quantum.pauliZPow`, the initial uniform superposition state `ketPlus`, the mixing
  Hamiltonian `mixerMatrix`, and the level-`p` QAOA variational wave function `qaoaState`
  (Algorithm 1, `main.tex:112-129`) via `NormedSpace.exp`.
- Quantum expectation values `expectMatrix`, `qaoaExpect`, `qaoa1Expect`, edge correlations
  `qaoa1EdgeCorr`, optimal level-1 QAOA value `qaoa1OptValue`, and approximation ratio
  `qaoa1ApproxRatio`.
- Variable elimination `IsingHamiltonian.eliminate`, solution reconstruction `reconstructAssign`,
  and the exact nondeterministic execution relation `IsRQAOA1Output` for level-1 RQAOA
  (`main.tex:139-177`).
-/

public section

namespace Papers.arxiv_2211_15832

open Matrix Finset Cslib.BitString Cslib.Quantum
open scoped Matrix InnerProductSpace

/-! ### Weighted Ising Hamiltonians and Classical MAX-CUT -/

/-- A real symmetric zero-diagonal Ising Hamiltonian `H = offset · I + ∑_{i < j} J_{ij} Z_i Z_j`
on a vertex type `V` (`main.tex:140`, including constant shifts arising during RQAOA elimination,
`main.tex:224-233`). -/
@[ext]
structure IsingHamiltonian (V : Type*) where
  /-- Symmetric pairwise coupling weights `J_{ij}`. -/
  coupling : V → V → ℝ
  /-- Symmetry of pairwise couplings: `J_{ij} = J_{ji}`. -/
  coupling_symm : ∀ i j, coupling i j = coupling j i
  /-- Absence of self-couplings: `J_{ii} = 0`. -/
  coupling_diag : ∀ i, coupling i i = 0
  /-- Constant energy offset `c` (corresponding to `c · I`). -/
  offset : ℝ

section Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Classical energy `⟨b| H |b⟩ = offset + (1/2) ∑_{i,j} J_{ij} x_i x_j` of a spin assignment
`b : V → Bool` (where `x_i = signVal (b i) ∈ {+1, -1}`). -/
noncomputable def IsingHamiltonian.classicalEnergy (H : IsingHamiltonian V)
    (b : V → Bool) : ℝ :=
  H.offset + (1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
    H.coupling i j * signVal (b i) * signVal (b j)

/-- The classical MAX-CUT cost function `C(x) = (1/2) ∑_{(i,j) ∈ E} (1 - x_i x_j)` on a finite
simple graph `G : SimpleGraph V` (`main.tex:100-104`). -/
noncomputable def maxCutCost (G : SimpleGraph V) [DecidableRel G.Adj] (b : V → Bool) : ℝ :=
  (1 / 2 : ℝ) * ∑ e ∈ G.edgeFinset,
    Sym2.lift ⟨fun u v ↦ 1 - signVal (b u) * signVal (b v),
      fun u v ↦ by ring⟩ e

/-- The maximum classical MAX-CUT value `C_max = max_{x ∈ {-1, 1}^V} C(x)` (`main.tex:132`). -/
noncomputable def maxCutOpt (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  Finset.univ.sup' ⟨fun _ ↦ false, Finset.mem_univ _⟩ (maxCutCost G)

/-- Every spin assignment has MAX-CUT cost at most `maxCutOpt G`. -/
theorem maxCutCost_le_maxCutOpt (G : SimpleGraph V) [DecidableRel G.Adj] (b : V → Bool) :
    maxCutCost G b ≤ maxCutOpt G :=
  Finset.le_sup' (maxCutCost G) (Finset.mem_univ b)

/-- There exists a spin assignment attaining `maxCutOpt G`. -/
theorem exists_maxCutCost_eq_maxCutOpt (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ b : V → Bool, maxCutCost G b = maxCutOpt G := by
  obtain ⟨b, _, hb⟩ := Finset.exists_mem_eq_sup' ⟨fun _ ↦ false, Finset.mem_univ _⟩ (maxCutCost G)
  exact ⟨b, hb.symm⟩

/-- The MAX-CUT problem Hamiltonian `H_C = (1/2) ∑_{(i,j) ∈ E} (I - Z_i Z_j)` represented as an
`IsingHamiltonian V` (`main.tex:108`, `main.tex:187`). -/
noncomputable def IsingHamiltonian.maxCut (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsingHamiltonian V where
  coupling i j := if G.Adj i j then -(1 / 2 : ℝ) else 0
  coupling_symm i j := by
    by_cases h : G.Adj i j
    · simp [h, h.symm]
    · have h' : ¬ G.Adj j i := fun hji ↦ h hji.symm
      simp [h, h']
  coupling_diag i := by simp
  offset := (G.edgeFinset.card : ℝ) / 2

omit [DecidableEq V] in
/-- Coupling projection for `IsingHamiltonian.maxCut`. -/
@[simp]
theorem IsingHamiltonian.maxCut_coupling (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) :
    (IsingHamiltonian.maxCut G).coupling i j = if G.Adj i j then -(1 / 2 : ℝ) else 0 := by
  rfl

omit [DecidableEq V] in
/-- Offset projection for `IsingHamiltonian.maxCut`. -/
@[simp]
theorem IsingHamiltonian.maxCut_offset (G : SimpleGraph V) [DecidableRel G.Adj] :
    (IsingHamiltonian.maxCut G).offset = (G.edgeFinset.card : ℝ) / 2 := by
  rfl

/-- A clique-supported Ising Hamiltonian with coupling `-1/2` on all distinct pairs in `A` and
`0` elsewhere, plus constant shift `offset`. This family is closed under RQAOA elimination on
complete graphs. -/
noncomputable def IsingHamiltonian.cliqueOn (A : Finset V) (offset : ℝ) :
    IsingHamiltonian V where
  coupling i j := if i ∈ A ∧ j ∈ A ∧ i ≠ j then -(1 / 2 : ℝ) else 0
  coupling_symm i j := by
    by_cases h : i ∈ A ∧ j ∈ A ∧ i ≠ j
    · have h' : j ∈ A ∧ i ∈ A ∧ j ≠ i := ⟨h.2.1, h.1, h.2.2.symm⟩
      simp [h, h']
    · have h' : ¬ (j ∈ A ∧ i ∈ A ∧ j ≠ i) := fun h' ↦ h ⟨h'.2.1, h'.1, h'.2.2.symm⟩
      simp [h, h']
  coupling_diag i := by simp
  offset := offset

omit [Fintype V] in
/-- Coupling projection for `IsingHamiltonian.cliqueOn`. -/
@[simp]
theorem IsingHamiltonian.cliqueOn_coupling (A : Finset V) (offset : ℝ) (i j : V) :
    (IsingHamiltonian.cliqueOn A offset).coupling i j =
      if i ∈ A ∧ j ∈ A ∧ i ≠ j then -(1 / 2 : ℝ) else 0 := by
  rfl

omit [Fintype V] in
/-- Offset projection for `IsingHamiltonian.cliqueOn`. -/
@[simp]
theorem IsingHamiltonian.cliqueOn_offset (A : Finset V) (offset : ℝ) :
    (IsingHamiltonian.cliqueOn A offset).offset = offset := by
  rfl

/-- Classical energy on a clique-supported Hamiltonian `cliqueOn A offset`, restricted to ordered
distinct pairs in `A`. -/
theorem classicalEnergy_cliqueOn_eq (A : Finset V) (offset : ℝ) (y : V → Bool) :
    (IsingHamiltonian.cliqueOn A offset).classicalEnergy y =
      offset - (1 / 4 : ℝ) * ∑ u ∈ A, ∑ v ∈ A.erase u, signVal (y u) * signVal (y v) := by
  unfold IsingHamiltonian.classicalEnergy IsingHamiltonian.cliqueOn
  have houter : (∑ u : V, ∑ v : V,
      (if u ∈ A ∧ v ∈ A ∧ u ≠ v then -(1 / 2 : ℝ) else 0) * signVal (y u) * signVal (y v)) =
      -(1 / 2 : ℝ) * ∑ u ∈ A, ∑ v ∈ A.erase u, signVal (y u) * signVal (y v) := by
    rw [Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ A)]
    · refine Finset.sum_congr rfl fun u hu ↦ ?_
      rw [Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ (A.erase u))]
      · refine Finset.sum_congr rfl fun v hv ↦ ?_
        have hvu : v ≠ u := (Finset.mem_erase.mp hv).1
        have hvA : v ∈ A := (Finset.mem_erase.mp hv).2
        simp only [hu, hvA, hvu.symm, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
        ring
      · intro v _ hv
        have hnot : ¬ (u ∈ A ∧ v ∈ A ∧ u ≠ v) := fun h ↦
          hv (Finset.mem_erase.mpr ⟨h.2.2.symm, h.2.1⟩)
        simp [hnot]
    · intro u _ hu
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      simp [hu]
  rw [houter]
  ring

omit [DecidableEq V] in
private lemma sum_edgeFinset_sym2_eq_half_sum_adj (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V → V → ℝ) (hf : ∀ u v, f u v = f v u) :
    ∑ e ∈ G.edgeFinset, Sym2.lift ⟨f, hf⟩ e =
      (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, if G.Adj u v then f u v else 0 := by
  classical
  have h1 : (2 : ℝ) * ∑ e ∈ G.edgeFinset, Sym2.lift ⟨f, hf⟩ e =
      ∑ u : V, ∑ v : V, if G.Adj u v then f u v else 0 := by
    have hdart : ∑ d : G.Dart, f d.fst d.snd =
        ∑ u : V, ∑ v : V, if G.Adj u v then f u v else 0 := by
      rw [← Fintype.sum_prod_type']
      have heq : (∑ d : G.Dart, f d.fst d.snd) =
          ∑ p ∈ Finset.univ.filter (fun p : V × V ↦ G.Adj p.1 p.2), f p.1 p.2 := by
        refine Finset.sum_nbij (fun d : G.Dart ↦ d.toProd)
          (fun d _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, d.adj⟩)
          (fun d₁ _ d₂ _ h ↦ SimpleGraph.Dart.ext _ _ h) ?_ (fun _ _ ↦ rfl)
        intro p hp
        exact ⟨⟨p, (Finset.mem_filter.mp hp).2⟩, Finset.mem_univ _, rfl⟩
      rw [heq, Finset.sum_filter]
    rw [← hdart]
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset G.Dart)) (t := G.edgeFinset) (g := SimpleGraph.Dart.edge)
      (fun d _ ↦ G.mem_edgeFinset.mpr d.edge_mem) (f := fun d ↦ f d.fst d.snd)
    rw [← hfib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    induction e using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := G.mem_edgeFinset.mp he
      have hne : u ≠ v := huv.ne
      let d₁ : G.Dart := ⟨(u, v), huv⟩
      let d₂ : G.Dart := ⟨(v, u), huv.symm⟩
      have hdne : d₁ ≠ d₂ := by
        intro h
        have := congrArg (fun d : G.Dart ↦ d.fst) h
        exact hne this
      have hfilt : Finset.univ.filter (fun d : G.Dart ↦ d.edge = s(u, v)) = {d₁, d₂} := by
        ext d
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, SimpleGraph.Dart.edge, Sym2.eq, Sym2.rel_iff']
        constructor
        · rintro (h | h)
          · left; exact SimpleGraph.Dart.ext _ _ h
          · right; exact SimpleGraph.Dart.ext _ _ h
        · rintro (rfl | rfl)
          · left; rfl
          · right; rfl
      rw [hfilt, Finset.sum_pair hdne]
      simp only [d₁, d₂, Sym2.lift_mk]
      rw [hf v u]
      ring
  linarith

omit [Fintype V] [DecidableEq V] in
private lemma sym2_lift_const_one (e : Sym2 V) :
    Sym2.lift ⟨fun _ _ ↦ (1 : ℝ), fun _ _ ↦ rfl⟩ e = 1 := by
  induction e using Sym2.ind with
  | _ u v => rfl

omit [DecidableEq V] in
/-- The MAX-CUT cost function coincides with the classical energy of `IsingHamiltonian.maxCut G`. -/
theorem maxCutCost_eq_classicalEnergy (G : SimpleGraph V) [DecidableRel G.Adj] (b : V → Bool) :
    maxCutCost G b = (IsingHamiltonian.maxCut G).classicalEnergy b := by
  classical
  unfold maxCutCost IsingHamiltonian.classicalEnergy IsingHamiltonian.maxCut
  have h := sum_edgeFinset_sym2_eq_half_sum_adj G
    (fun u v ↦ 1 - signVal (b u) * signVal (b v)) (fun u v ↦ by ring)
  rw [h]
  have hcard : (G.edgeFinset.card : ℝ) =
      (1 / 2 : ℝ) * ∑ u : V, ∑ v : V, if G.Adj u v then (1 : ℝ) else 0 := by
    have h1 := sum_edgeFinset_sym2_eq_half_sum_adj G (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ rfl)
    simp_rw [sym2_lift_const_one] at h1
    simpa [Finset.sum_const, nsmul_eq_mul] using h1
  rw [hcard]
  have hsplit : (∑ u : V, ∑ v : V, if G.Adj u v then 1 - signVal (b u) * signVal (b v) else 0) =
      (∑ u : V, ∑ v : V, if G.Adj u v then (1 : ℝ) else 0) +
      (2 : ℝ) * (∑ u : V, ∑ v : V,
        (if G.Adj u v then -(1 / 2 : ℝ) else 0) * signVal (b u) * signVal (b v)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    split_ifs <;> ring
  rw [hsplit]
  ring

/-- The MAX-CUT Hamiltonian of the complete graph `⊤` on `V` is `cliqueOn univ (card E / 2)`. -/
theorem maxCut_top_eq_cliqueOn :
    IsingHamiltonian.maxCut (⊤ : SimpleGraph V) =
      IsingHamiltonian.cliqueOn Finset.univ (((⊤ : SimpleGraph V).edgeFinset.card : ℝ) / 2) := by
  ext i j
  · simp [IsingHamiltonian.maxCut, IsingHamiltonian.cliqueOn]
  · rfl

/-- The number of edges of the complete graph `⊤` on `V` is `|V| * (|V| - 1) / 2`. -/
theorem card_edgeFinset_top :
    (((⊤ : SimpleGraph V).edgeFinset.card : ℝ)) =
      (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) / 2 := by
  have h := sum_edgeFinset_sym2_eq_half_sum_adj (⊤ : SimpleGraph V) (fun _ _ ↦ (1 : ℝ))
    (fun _ _ ↦ rfl)
  simp_rw [sym2_lift_const_one] at h
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, SimpleGraph.top_adj] at h
  rw [h]
  have hinner : ∀ u : V,
      (∑ v : V, if u ≠ v then (1 : ℝ) else 0) = (Fintype.card V : ℝ) - 1 := by
    intro u
    have heq : (∑ v : V, if u ≠ v then (1 : ℝ) else 0) =
        ∑ v ∈ Finset.univ.erase u, if u ≠ v then (1 : ℝ) else 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
      simp
    rw [heq]
    have h1 : ∑ v ∈ Finset.univ.erase u, (if u ≠ v then (1 : ℝ) else 0) =
        ∑ v ∈ Finset.univ.erase u, (1 : ℝ) :=
      Finset.sum_congr rfl fun v hv ↦ by simp [(Finset.mem_erase.mp hv).1.symm]
    rw [h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ u),
      Finset.card_univ, nsmul_eq_mul, mul_one]
    have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
    rw [Nat.cast_sub hpos, Nat.cast_one]
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-! ### Multi-Qubit Pauli Operators, Hamiltonians, and QAOA -/

/-- Single-site Pauli `X_i` on the `V`-qubit computational basis `V → Bool`, built on
`Cslib.Quantum.pauliXPow`. -/
def pauliXSite (i : V) : Matrix (V → Bool) (V → Bool) ℂ :=
  pauliXPow (Pi.single i true)

/-- Single-site Pauli `Z_i` on the `V`-qubit computational basis `V → Bool`, built on
`Cslib.Quantum.pauliZPow`. -/
noncomputable def pauliZSite (i : V) : Matrix (V → Bool) (V → Bool) ℂ :=
  pauliZPow (Pi.single i true)

/-- The matrix representation of an Ising Hamiltonian
`H = offset · I + (1/2) ∑_{i, j} J_{ij} Z_i Z_j` on `ℂ^{{0,1}^V}`. -/
noncomputable def IsingHamiltonian.problemMatrix (H : IsingHamiltonian V) :
    Matrix (V → Bool) (V → Bool) ℂ :=
  (H.offset : ℂ) • (1 : Matrix (V → Bool) (V → Bool) ℂ) +
    ((1 / 2 : ℝ) : ℂ) • ∑ i : V, ∑ j : V,
      (H.coupling i j : ℂ) • (pauliZSite i * pauliZSite j)

end Classical

/-- The mixing Hamiltonian `H_B = ∑_{i ∈ V} X_i` (`main.tex:121`). -/
def mixerMatrix (V : Type*) [Fintype V] [DecidableEq V] : Matrix (V → Bool) (V → Bool) ℂ :=
  ∑ i : V, pauliXSite i

/-- The initial uniform superposition state `|+⟩^{⊗ V} = 2^{-|V|/2} ∑_b |b⟩`
(`main.tex:115`). -/
noncomputable def ketPlus (V : Type*) [Fintype V] : EuclideanSpace ℂ (V → Bool) :=
  WithLp.toLp 2 fun _ ↦ (((Real.sqrt (2 ^ Fintype.card V))⁻¹ : ℝ) : ℂ)

section QuantumDefs

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
/-- Entrywise value of `ketPlus V`. -/
theorem ketPlus_ofLp (b : V → Bool) :
    (ketPlus V).ofLp b = (((Real.sqrt (2 ^ Fintype.card V))⁻¹ : ℝ) : ℂ) := by
  rfl

/-- `ketPlus V` is a unit vector in `EuclideanSpace ℂ (V → Bool)`. -/
theorem norm_ketPlus : ‖ketPlus V‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [EuclideanSpace.norm_sq_eq, one_pow]
  simp only [ketPlus_ofLp, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
    Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 ^ Fintype.card V), Finset.sum_const,
    Finset.card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul]
  norm_cast
  field_simp

/-- The phase-separation unitary `e^{-i γ H}` of an Ising Hamiltonian `H`. -/
noncomputable def phaseUnitary (H : IsingHamiltonian V) (γ : ℝ) :
    Matrix (V → Bool) (V → Bool) ℂ :=
  NormedSpace.exp ((-Complex.I * (γ : ℂ)) • H.problemMatrix)

end QuantumDefs

/-- The mixing unitary `e^{-i β H_B}` (`main.tex:118`). -/
noncomputable def mixerUnitary (V : Type*) [Fintype V] [DecidableEq V] (β : ℝ) :
    Matrix (V → Bool) (V → Bool) ℂ :=
  NormedSpace.exp ((-Complex.I * (β : ℂ)) • mixerMatrix V)

section QuantumAPI

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma dotProduct_single_single (i j : V) :
    (Pi.single i true : V → Bool) ⬝ᵥ (Pi.single j true : V → Bool) = decide (i = j) := by
  rw [dotProduct, Finset.sum_eq_single i]
  · by_cases hij : i = j
    · subst hij
      simp only [Pi.single_eq_same, decide_true]
      rfl
    · simp only [Pi.single_eq_same, Pi.single_eq_of_ne hij, decide_eq_false hij]
      rfl
  · intro k _ hki
    simp [Pi.single_eq_of_ne hki]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Single-site Pauli `X_i` is an involution. -/
theorem pauliXSite_mul_self (i : V) : pauliXSite i * pauliXSite i = 1 :=
  pauliXPow_mul_self (Pi.single i true)

/-- Single-site Pauli `Z_i` is an involution. -/
theorem pauliZSite_mul_self (i : V) : pauliZSite i * pauliZSite i = 1 :=
  pauliZPow_mul_self (Pi.single i true)

/-- Single-site Pauli `X` operators commute across sites. -/
theorem pauliXSite_comm (i j : V) :
    pauliXSite i * pauliXSite j = pauliXSite j * pauliXSite i := by
  simp only [pauliXSite, pauliXPow_mul, add_comm]

/-- Single-site Pauli `Z` operators commute across sites. -/
theorem pauliZSite_comm (i j : V) :
    pauliZSite i * pauliZSite j = pauliZSite j * pauliZSite i := by
  simp only [pauliZSite, pauliZPow_mul, add_comm]

/-- Single-site `Z_i` and `X_i` anticommute on the same site. -/
theorem pauliZSite_mul_pauliXSite_self (i : V) :
    pauliZSite i * pauliXSite i = -(pauliXSite i * pauliZSite i) := by
  unfold pauliZSite pauliXSite
  rw [pauliZPow_mul_pauliXPow, dotProduct_single_single]
  simp

/-- Single-site `Z_i` and `X_j` commute on distinct sites `i ≠ j`. -/
theorem pauliZSite_mul_pauliXSite_of_ne {i j : V} (hij : i ≠ j) :
    pauliZSite i * pauliXSite j = pauliXSite j * pauliZSite i := by
  unfold pauliZSite pauliXSite
  rw [pauliZPow_mul_pauliXPow, dotProduct_single_single]
  simp [hij.symm]

/-- `pauliXSite i` is Hermitian. -/
theorem pauliXSite_isHermitian (i : V) : (pauliXSite i).IsHermitian :=
  pauliXPow_isHermitian (Pi.single i true)

/-- `pauliZSite i` is Hermitian. -/
theorem pauliZSite_isHermitian (i : V) : (pauliZSite i).IsHermitian :=
  pauliZPow_isHermitian (Pi.single i true)

/-- `Z_i Z_j` expressed as a `Cslib.Quantum.pauliString`. -/
theorem pauliZSite_mul_eq_pauliString (i j : V) :
    pauliZSite i * pauliZSite j = pauliString 0 (Pi.single i true + Pi.single j true) := by
  unfold pauliZSite pauliString
  rw [pauliXPow_zero, Matrix.one_mul, pauliZPow_mul]

/-- `X_i Z_i Z_j` expressed as a `Cslib.Quantum.pauliString`. -/
theorem pauliXSite_mul_pauliZSite_mul_eq_pauliString (i j : V) :
    pauliXSite i * pauliZSite i * pauliZSite j =
      pauliString (Pi.single i true) (Pi.single i true + Pi.single j true) := by
  unfold pauliXSite pauliZSite pauliString
  rw [Matrix.mul_assoc, pauliZPow_mul]

/-- `(X_i X_j)(Z_i Z_j)` expressed as a `Cslib.Quantum.pauliString`. -/
theorem pauliXSite_mul_pauliXSite_mul_pauliZSite_eq_pauliString (i j : V) :
    (pauliXSite i * pauliXSite j) * (pauliZSite i * pauliZSite j) =
      pauliString (Pi.single i true + Pi.single j true) (Pi.single i true + Pi.single j true) := by
  unfold pauliXSite pauliZSite pauliString
  rw [pauliXPow_mul, pauliZPow_mul]

/-- `mixerMatrix V` is Hermitian. -/
theorem mixerMatrix_isHermitian : (mixerMatrix V).IsHermitian := by
  unfold mixerMatrix
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun i _ ↦ pauliXSite_isHermitian i

/-- Conjugate transpose of `mixerUnitary V β` is `mixerUnitary V (-β)`. -/
theorem mixerUnitary_conjTranspose (β : ℝ) :
    (mixerUnitary V β)ᴴ = mixerUnitary V (-β) := by
  unfold mixerUnitary
  rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, mixerMatrix_isHermitian.eq]
  congr 1
  simp [Complex.conj_ofReal]

/-- `mixerUnitary V β` is unitary: `U_B(β)ᴴ * U_B(β) = 1`. -/
theorem mixerUnitary_conjTranspose_mul (β : ℝ) :
    (mixerUnitary V β)ᴴ * mixerUnitary V β = 1 := by
  rw [mixerUnitary_conjTranspose]
  unfold mixerUnitary
  rw [← Matrix.exp_add_of_commute]
  · have h0 : (-Complex.I * ((-β : ℝ) : ℂ)) • mixerMatrix V +
        (-Complex.I * (β : ℂ)) • mixerMatrix V = 0 := by
      rw [← add_smul]
      simp
    rw [h0, NormedSpace.exp_zero]
  · exact ((Commute.refl _).smul_left _).smul_right _

/-- `mixerUnitary V β` is unitary: `U_B(β) * U_B(β)ᴴ = 1`. -/
theorem mixerUnitary_mul_conjTranspose (β : ℝ) :
    mixerUnitary V β * (mixerUnitary V β)ᴴ = 1 := by
  rw [mixerUnitary_conjTranspose]
  unfold mixerUnitary
  rw [← Matrix.exp_add_of_commute]
  · have h0 : (-Complex.I * (β : ℂ)) • mixerMatrix V +
        (-Complex.I * ((-β : ℝ) : ℂ)) • mixerMatrix V = 0 := by
      rw [← add_smul]
      simp
    rw [h0, NormedSpace.exp_zero]
  · exact ((Commute.refl _).smul_left _).smul_right _

/-- Splitting `mixerUnitary V β` into qubit `i` and the remaining qubits `V \ {i}`. -/
theorem mixerUnitary_split (i : V) (β : ℝ) :
    mixerUnitary V β =
      NormedSpace.exp ((-Complex.I * (β : ℂ)) • pauliXSite i) *
      NormedSpace.exp ((-Complex.I * (β : ℂ)) • ∑ v ∈ Finset.univ.erase i, pauliXSite v) := by
  unfold mixerUnitary mixerMatrix
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), smul_add]
  refine Matrix.exp_add_of_commute _ _ ?_
  rw [Commute, SemiconjBy, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
    smul_smul, smul_smul]
  congr 1
  rw [Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun v _ ↦ pauliXSite_comm i v

/-- One QAOA layer `e^{-i β H_B} e^{-i γ H}` acting as a matrix on `ℂ^{{0,1}^V}`. -/
noncomputable def qaoaLayerMatrix (H : IsingHamiltonian V) (γ β : ℝ) :
    Matrix (V → Bool) (V → Bool) ℂ :=
  mixerUnitary V β * phaseUnitary H γ

/-- The total level-`p` QAOA circuit matrix
`e^{-i β_p H_B} e^{-i γ_p H} ⋯ e^{-i β_1 H_B} e^{-i γ_1 H}` (`main.tex:117-120`). -/
noncomputable def qaoaCircuitMatrix (H : IsingHamiltonian V) :
    ∀ {p : ℕ}, (Fin p → ℝ) → (Fin p → ℝ) → Matrix (V → Bool) (V → Bool) ℂ
  | 0, _, _ => 1
  | _ + 1, γ, β =>
      qaoaLayerMatrix H (γ (Fin.last _)) (β (Fin.last _)) *
        qaoaCircuitMatrix H (Fin.init γ) (Fin.init β)

/-- The level-`p` QAOA variational wave function
`|ψ_p(γ, β)⟩ = e^{-i β_p H_B} e^{-i γ_p H} ⋯ e^{-i β_1 H_B} e^{-i γ_1 H} |+⟩^{⊗ V}`
(Algorithm 1, `main.tex:112-129`). -/
noncomputable def qaoaState (H : IsingHamiltonian V) {p : ℕ} (γ β : Fin p → ℝ) :
    EuclideanSpace ℂ (V → Bool) :=
  Matrix.toEuclideanCLM (n := V → Bool) (𝕜 := ℂ) (qaoaCircuitMatrix H γ β) (ketPlus V)

/-- The level-1 QAOA variational wave function
`|ψ_1(γ, β)⟩ = e^{-i β H_B} e^{-i γ H} |+⟩^{⊗ V}`. -/
noncomputable def qaoa1State (H : IsingHamiltonian V) (γ β : ℝ) :
    EuclideanSpace ℂ (V → Bool) :=
  qaoaState H ![γ] ![β]

/-- For level `p = 1`, `qaoaCircuitMatrix H ![γ] ![β]` equals `qaoaLayerMatrix H γ β`. -/
theorem qaoaCircuitMatrix_one (H : IsingHamiltonian V) (γ β : ℝ) :
    qaoaCircuitMatrix H ![γ] ![β] = qaoaLayerMatrix H γ β := by
  calc qaoaCircuitMatrix H ![γ] ![β]
      = qaoaLayerMatrix H γ β * 1 := by simp [qaoaCircuitMatrix]
    _ = qaoaLayerMatrix H γ β := mul_one _

/-- Explicit action of `qaoa1State H γ β` as `U_B(β) U_C(γ) |+⟩^{⊗ V}`. -/
theorem qaoa1State_eq (H : IsingHamiltonian V) (γ β : ℝ) :
    qaoa1State H γ β =
      Matrix.toEuclideanCLM (n := V → Bool) (𝕜 := ℂ)
        (mixerUnitary V β * phaseUnitary H γ) (ketPlus V) := by
  unfold qaoa1State qaoaState
  rw [qaoaCircuitMatrix_one]
  rfl

/-- Real expectation value `Re ⟨ψ| M |ψ⟩` of an observable matrix `M` in a state `ψ`. -/
noncomputable def expectMatrix (ψ : EuclideanSpace ℂ (V → Bool))
    (M : Matrix (V → Bool) (V → Bool) ℂ) : ℝ :=
  (⟪ψ, Matrix.toEuclideanCLM (n := V → Bool) (𝕜 := ℂ) M ψ⟫_ℂ).re

/-- The level-`p` QAOA expectation value `F_p(γ, β) = ⟨ψ_p(γ, β)| H |ψ_p(γ, β)⟩`
(`main.tex:123`). -/
noncomputable def qaoaExpect (H : IsingHamiltonian V) {p : ℕ} (γ β : Fin p → ℝ) : ℝ :=
  expectMatrix (qaoaState H γ β) H.problemMatrix

/-- The level-1 QAOA expectation value `F_1(γ, β) = ⟨ψ_1(γ, β)| H |ψ_1(γ, β)⟩`. -/
noncomputable def qaoa1Expect (H : IsingHamiltonian V) (γ β : ℝ) : ℝ :=
  qaoaExpect H ![γ] ![β]

/-- The level-1 QAOA two-qubit correlation `M_{ij} = ⟨ψ_1(γ, β)| Z_i Z_j |ψ_1(γ, β)⟩`
(`main.tex:145`, `main.tex:210`). -/
noncomputable def qaoa1EdgeCorr (H : IsingHamiltonian V) (γ β : ℝ) (i j : V) : ℝ :=
  expectMatrix (qaoa1State H γ β) (pauliZSite i * pauliZSite j)

/-- Express `qaoa1EdgeCorr` directly as an inner product in `qaoa1State`. -/
theorem qaoa1EdgeCorr_eq_inner (H : IsingHamiltonian V) (γ β : ℝ) (i j : V) :
    qaoa1EdgeCorr H γ β i j =
      (⟪qaoa1State H γ β,
        Matrix.toEuclideanCLM (n := V → Bool) (𝕜 := ℂ)
          (pauliZSite i * pauliZSite j) (qaoa1State H γ β)⟫_ℂ).re := by
  rfl

/-- Linearity of `qaoa1Expect` over the offset and pairwise `Z_i Z_j` correlations, given
`‖qaoa1State H γ β‖ = 1`. -/
theorem qaoa1Expect_eq_offset_add_sum_of_norm (H : IsingHamiltonian V) (γ β : ℝ)
    (hnorm : ‖qaoa1State H γ β‖ = 1) :
    qaoa1Expect H γ β =
      H.offset + (1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
        H.coupling i j * qaoa1EdgeCorr H γ β i j := by
  unfold qaoa1Expect qaoaExpect expectMatrix qaoa1EdgeCorr
  set ψ := qaoa1State H γ β
  change (⟪ψ, Matrix.toEuclideanCLM (n := V → Bool) (𝕜 := ℂ) H.problemMatrix ψ⟫_ℂ).re =
    H.offset + (1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
      H.coupling i j * (⟪ψ, Matrix.toEuclideanCLM (n := V → Bool) (𝕜 := ℂ)
        (pauliZSite i * pauliZSite j) ψ⟫_ℂ).re
  unfold IsingHamiltonian.problemMatrix
  simp only [map_add, map_smul, map_sum, map_one, add_apply, smul_apply, sum_apply,
    one_apply_eq_self, inner_add_right, inner_smul_right, inner_sum, Complex.add_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]
  have hre : (⟪ψ, ψ⟫_ℂ).re = ‖ψ‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  have hψ : ‖ψ‖ = 1 := hnorm
  rw [hre, hψ, one_pow, mul_one]

/-- Optimality of level-1 QAOA parameters `(γ, β)` maximizing `F_1` (`main.tex:124`,
`main.tex:144`). -/
def IsQAOA1Optimal (H : IsingHamiltonian V) (γ β : ℝ) : Prop :=
  ∀ γ' β' : ℝ, qaoa1Expect H γ' β' ≤ qaoa1Expect H γ β

/-- Characterization of `IsQAOA1Optimal`. -/
theorem isQAOA1Optimal_iff {H : IsingHamiltonian V} {γ β : ℝ} :
    IsQAOA1Optimal H γ β ↔ ∀ γ' β' : ℝ, qaoa1Expect H γ' β' ≤ qaoa1Expect H γ β :=
  Iff.rfl

/-- Applying an `IsQAOA1Optimal` witness to any candidate parameters `(γ', β')`. -/
theorem IsQAOA1Optimal.le {H : IsingHamiltonian V} {γ β : ℝ} (h : IsQAOA1Optimal H γ β)
    (γ' β' : ℝ) :
    qaoa1Expect H γ' β' ≤ qaoa1Expect H γ β :=
  h γ' β'

/-- Optimal level-1 QAOA expectation value `F_1^* = sup_{γ, β} F_1(γ, β)`. -/
noncomputable def qaoa1OptValue (H : IsingHamiltonian V) : ℝ :=
  sSup (Set.range fun p : ℝ × ℝ ↦ qaoa1Expect H p.1 p.2)

/-- The approximation ratio `F_1^* / C_max` of level-1 QAOA for MAX-CUT on `G`
(`main.tex:131`). -/
noncomputable def qaoa1ApproxRatio (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  qaoa1OptValue (IsingHamiltonian.maxCut G) / maxCutOpt G

/-- Formula for `qaoa1ApproxRatio G` as the ratio of optimal QAOA₁ expectation to `maxCutOpt G`. -/
theorem qaoa1ApproxRatio_eq_div (G : SimpleGraph V) [DecidableRel G.Adj] :
    qaoa1ApproxRatio G = qaoa1OptValue (IsingHamiltonian.maxCut G) / maxCutOpt G := by
  rfl

/-- If `(γ, β)` is optimal for `qaoa1Expect H`, then `qaoa1OptValue H = qaoa1Expect H γ β`. -/
theorem qaoa1OptValue_eq_of_isQAOA1Optimal {H : IsingHamiltonian V} {γ β : ℝ}
    (hopt : IsQAOA1Optimal H γ β) :
    qaoa1OptValue H = qaoa1Expect H γ β := by
  unfold qaoa1OptValue
  apply le_antisymm
  · refine csSup_le ⟨qaoa1Expect H γ β, ⟨(γ, β), rfl⟩⟩ ?_
    rintro _ ⟨⟨γ', β'⟩, rfl⟩
    exact hopt γ' β'
  · refine le_csSup ?_ ⟨(γ, β), rfl⟩
    refine ⟨qaoa1Expect H γ β, ?_⟩
    rintro _ ⟨⟨γ', β'⟩, rfl⟩
    exact hopt γ' β'

/-- `pauliZSite i` acts diagonally with eigenvalue `signVal (b i)` on computational basis states. -/
theorem pauliZSite_eq_diagonal (i : V) :
    pauliZSite i = Matrix.diagonal (fun b : V → Bool ↦ (signVal (b i) : ℂ)) := by
  ext b c
  simp only [pauliZSite, pauliZPow_apply, Matrix.diagonal_apply]
  split_ifs with h
  · subst h
    have hdot : Pi.single i true ⬝ᵥ b = b i := by
      rw [dotProduct, Finset.sum_eq_single i]
      · simp only [Pi.single_eq_same]
        cases b i <;> rfl
      · intro j _ hji
        simp [Pi.single_eq_of_ne hji]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    rw [hdot]
  · rfl

/-- `pauliZSite i * pauliZSite j` is diagonal with eigenvalue `signVal (b i) * signVal (b j)`. -/
theorem pauliZSite_mul_eq_diagonal (i j : V) :
    pauliZSite i * pauliZSite j =
      Matrix.diagonal (fun b : V → Bool ↦ (signVal (b i) : ℂ) * (signVal (b j) : ℂ)) := by
  rw [pauliZSite_eq_diagonal i, pauliZSite_eq_diagonal j, Matrix.diagonal_mul_diagonal]

/-- `H.problemMatrix` is diagonal in the computational basis with diagonal entries
`H.classicalEnergy b`. -/
theorem IsingHamiltonian.problemMatrix_eq_diagonal (H : IsingHamiltonian V) :
    H.problemMatrix = Matrix.diagonal (fun b : V → Bool ↦ (H.classicalEnergy b : ℂ)) := by
  ext b c
  rw [show H.problemMatrix =
      (H.offset : ℂ) • (1 : Matrix (V → Bool) (V → Bool) ℂ) +
        ((1 / 2 : ℝ) : ℂ) • ∑ i : V, ∑ j : V,
          (H.coupling i j : ℂ) • (pauliZSite i * pauliZSite j) from rfl]
  unfold IsingHamiltonian.classicalEnergy
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.one_apply,
    pauliZSite_mul_eq_diagonal, Matrix.diagonal_apply, smul_eq_mul]
  split_ifs with h
  · subst h
    push_cast
    simp only [mul_one, mul_assoc]
  · simp

/-- `H.problemMatrix` is Hermitian. -/
theorem IsingHamiltonian.problemMatrix_isHermitian (H : IsingHamiltonian V) :
    H.problemMatrix.IsHermitian := by
  rw [H.problemMatrix_eq_diagonal]
  exact isHermitian_diagonal_of_self_adjoint _ (funext fun b ↦ by simp [Complex.conj_ofReal])

/-- `phaseUnitary H γ` is diagonal with entries `exp (-i γ H.classicalEnergy b)`. -/
theorem phaseUnitary_eq_diagonal (H : IsingHamiltonian V) (γ : ℝ) :
    phaseUnitary H γ =
      Matrix.diagonal (fun b : V → Bool ↦
        Complex.exp (-Complex.I * (γ : ℂ) * (H.classicalEnergy b : ℂ))) := by
  unfold phaseUnitary
  rw [H.problemMatrix_eq_diagonal, ← Matrix.diagonal_smul, Matrix.exp_diagonal]
  congr 1
  ext b
  rw [Pi.coe_exp, Complex.exp_eq_exp_ℂ]
  simp [smul_eq_mul]

/-- The MAX-CUT problem matrix agrees verbatim with `(1/2) ∑_{e ∈ E} (I - Z_u Z_v)`
(`main.tex:108`, `main.tex:187`). -/
theorem IsingHamiltonian.problemMatrix_maxCut_eq_edgeSum (G : SimpleGraph V) [DecidableRel G.Adj] :
    (IsingHamiltonian.maxCut G).problemMatrix =
      ((1 / 2 : ℝ) : ℂ) • ∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun u v ↦ (1 : Matrix (V → Bool) (V → Bool) ℂ) - pauliZSite u * pauliZSite v,
          fun u v ↦ by
            dsimp only
            rw [pauliZSite_mul_eq_diagonal u v, pauliZSite_mul_eq_diagonal v u]
            congr 2; ext b; ring⟩ e := by
  ext b c
  rw [(IsingHamiltonian.maxCut G).problemMatrix_eq_diagonal, Matrix.diagonal_apply,
    ← maxCutCost_eq_classicalEnergy G b]
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, maxCutCost]
  split_ifs with h
  · subst h
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    induction e using Sym2.ind with
    | _ u v =>
      simp [pauliZSite_mul_eq_diagonal]
  · rw [Finset.sum_eq_zero, mul_zero]
    intro e _
    induction e using Sym2.ind with
    | _ u v =>
      simp [pauliZSite_mul_eq_diagonal, h]

/-! ### RQAOA Variable Elimination and Level-1 Execution Semantics -/

/-- Eliminate vertex `k` from an Ising Hamiltonian `H` by imposing the constraint
`Z_k = signVal flip · Z_l` (`flip = true` imposes `Z_k = -Z_l`, `flip = false` imposes
`Z_k = +Z_l`), summing any overlapping couplings at `l` (`main.tex:147-174`, `main.tex:224-233`). -/
noncomputable def IsingHamiltonian.eliminate (H : IsingHamiltonian V) (k l : V) (_hkl : k ≠ l)
    (flip : Bool) : IsingHamiltonian {v : V // v ≠ k} where
  coupling u v :=
    if u = v then 0
    else if u.1 = l then H.coupling l v.1 + signVal flip * H.coupling k v.1
    else if v.1 = l then H.coupling u.1 l + signVal flip * H.coupling u.1 k
    else H.coupling u.1 v.1
  coupling_symm u v := by
    by_cases huv : u = v
    · simp [huv]
    · have hvu : v ≠ u := Ne.symm huv
      by_cases hul : u.1 = l
      · have hvl : v.1 ≠ l := fun h ↦ huv (Subtype.ext (hul.trans h.symm))
        simp only [huv, hvu, hul, hvl, ↓reduceIte]
        rw [H.coupling_symm l v.1, H.coupling_symm k v.1]
      · by_cases hvl : v.1 = l
        · simp only [huv, hvu, hul, hvl, ↓reduceIte]
          rw [H.coupling_symm u.1 l, H.coupling_symm u.1 k]
        · simp only [huv, hvu, hul, hvl, ↓reduceIte]
          exact H.coupling_symm u.1 v.1
  coupling_diag u := by simp
  offset := H.offset + signVal flip * H.coupling k l

omit [Fintype V] in
/-- Coupling projection for `IsingHamiltonian.eliminate`. -/
@[simp]
theorem IsingHamiltonian.eliminate_coupling (H : IsingHamiltonian V) (k l : V) (hkl : k ≠ l)
    (flip : Bool) (u v : {v : V // v ≠ k}) :
    (H.eliminate k l hkl flip).coupling u v =
      if u = v then 0
      else if u.1 = l then H.coupling l v.1 + signVal flip * H.coupling k v.1
      else if v.1 = l then H.coupling u.1 l + signVal flip * H.coupling u.1 k
      else H.coupling u.1 v.1 := by rfl

omit [Fintype V] in
/-- Offset projection for `IsingHamiltonian.eliminate`. -/
@[simp]
theorem IsingHamiltonian.eliminate_offset (H : IsingHamiltonian V) (k l : V) (hkl : k ≠ l)
    (flip : Bool) :
    (H.eliminate k l hkl flip).offset = H.offset + signVal flip * H.coupling k l := by rfl

/-- Reconstruct a spin assignment on `V` from one on `{v : V // v ≠ k}` under the constraint
`Z_k = signVal flip · Z_l` (`main.tex:176`). -/
def reconstructAssign (k l : V) (hkl : k ≠ l) (flip : Bool)
    (b' : {v : V // v ≠ k} → Bool) : V → Bool :=
  fun v ↦ if hv : v = k then xor flip (b' ⟨l, hkl.symm⟩) else b' ⟨v, hv⟩

omit [Fintype V] in
/-- On any vertex `v ≠ k`, `reconstructAssign` agrees with `b'`. -/
@[simp]
theorem reconstructAssign_of_ne (k l : V) (hkl : k ≠ l) (flip : Bool)
    (b' : {v : V // v ≠ k} → Bool) {v : V} (hv : v ≠ k) :
    reconstructAssign k l hkl flip b' v = b' ⟨v, hv⟩ := by
  simp [reconstructAssign, hv]

omit [Fintype V] in
/-- At the eliminated vertex `k`, `reconstructAssign` enforces `x_k = signVal flip · x_l`. -/
@[simp]
theorem signVal_reconstructAssign_self (k l : V) (hkl : k ≠ l) (flip : Bool)
    (b' : {v : V // v ≠ k} → Bool) :
    signVal (reconstructAssign k l hkl flip b' k) =
      signVal flip * signVal (b' ⟨l, hkl.symm⟩) := by
  simp [reconstructAssign]

private lemma sum_univ_eq_add_sum_subtype_ne {α : Type*} [AddCommMonoid α]
    (k : V) (f : V → α) :
    ∑ v : V, f v = f k + ∑ v : {v : V // v ≠ k}, f v.1 := by
  rw [← Finset.add_sum_erase _ f (Finset.mem_univ k)]
  congr 1
  symm
  refine Finset.sum_nbij (fun u : {v : V // v ≠ k} ↦ u.1)
    (fun u _ ↦ Finset.mem_erase.mpr ⟨u.2, Finset.mem_univ _⟩)
    (fun u₁ _ u₂ _ h ↦ Subtype.ext h) ?_ (fun _ _ ↦ rfl)
  intro v hv
  exact ⟨⟨v, (Finset.mem_erase.mp hv).1⟩, Finset.mem_univ _, rfl⟩

/-- Exact energy preservation under RQAOA variable elimination: evaluating `H` on the
reconstructed assignment equals evaluating `H.eliminate k l hkl flip` on `b'`. -/
theorem IsingHamiltonian.classicalEnergy_reconstructAssign (H : IsingHamiltonian V)
    (k l : V) (hkl : k ≠ l) (flip : Bool) (b' : {v : V // v ≠ k} → Bool) :
    H.classicalEnergy (reconstructAssign k l hkl flip b') =
      (H.eliminate k l hkl flip).classicalEnergy b' := by
  let b := reconstructAssign k l hkl flip b'
  let l' : {v : V // v ≠ k} := ⟨l, hkl.symm⟩
  have hbk : signVal (b k) = signVal flip * signVal (b' l') :=
    signVal_reconstructAssign_self k l hkl flip b'
  have hbv : ∀ v : {v : V // v ≠ k}, signVal (b v.1) = signVal (b' v) := fun v ↦ by
    simp [b, v.2]
  unfold IsingHamiltonian.classicalEnergy
  rw [sum_univ_eq_add_sum_subtype_ne k]
  simp_rw [sum_univ_eq_add_sum_subtype_ne k]
  simp only [H.coupling_diag k, zero_mul, zero_add]
  have hrow : ∑ v : {v : V // v ≠ k}, H.coupling k v.1 * signVal (b k) * signVal (b v.1) =
      signVal flip * H.coupling k l +
      ∑ v ∈ Finset.univ.erase l',
        signVal flip * H.coupling k v.1 * signVal (b' l') * signVal (b' v) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l')]
    congr 1
    · rw [hbk, hbv l']
      have hsq : signVal (b' l') * signVal (b' l') = 1 := signVal_mul_self _
      calc H.coupling k l * (signVal flip * signVal (b' l')) * signVal (b' l')
          = signVal flip * H.coupling k l * (signVal (b' l') * signVal (b' l')) := by ring
        _ = signVal flip * H.coupling k l := by rw [hsq, mul_one]
    · refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [hbk, hbv v]
      ring
  have hcol : ∑ u : {v : V // v ≠ k}, H.coupling u.1 k * signVal (b u.1) * signVal (b k) =
      signVal flip * H.coupling k l +
      ∑ u ∈ Finset.univ.erase l',
        signVal flip * H.coupling u.1 k * signVal (b' u) * signVal (b' l') := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l')]
    congr 1
    · rw [hbk, hbv l', H.coupling_symm l k]
      have hsq : signVal (b' l') * signVal (b' l') = 1 := signVal_mul_self _
      calc H.coupling k l * signVal (b' l') * (signVal flip * signVal (b' l'))
          = signVal flip * H.coupling k l * (signVal (b' l') * signVal (b' l')) := by ring
        _ = signVal flip * H.coupling k l := by rw [hsq, mul_one]
    · refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [hbk, hbv u]
      ring
  rw [Finset.sum_add_distrib, hrow, hcol]
  have hmain : ∑ u : {v : V // v ≠ k}, ∑ v : {v : V // v ≠ k},
      (H.eliminate k l hkl flip).coupling u v * signVal (b' u) * signVal (b' v) =
      (∑ u : {v : V // v ≠ k}, ∑ v : {v : V // v ≠ k},
        H.coupling u.1 v.1 * signVal (b u.1) * signVal (b v.1)) +
      (∑ v ∈ Finset.univ.erase l',
        signVal flip * H.coupling k v.1 * signVal (b' l') * signVal (b' v)) +
      (∑ u ∈ Finset.univ.erase l',
        signVal flip * H.coupling u.1 k * signVal (b' u) * signVal (b' l')) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l')]
    have hlval : l'.1 = l := rfl
    have hlrow : ∑ v : {v : V // v ≠ k},
        (H.eliminate k l hkl flip).coupling l' v * signVal (b' l') * signVal (b' v) =
        (∑ v : {v : V // v ≠ k}, H.coupling l' v.1 * signVal (b l') * signVal (b v.1)) +
        ∑ v ∈ Finset.univ.erase l',
          signVal flip * H.coupling k v.1 * signVal (b' l') * signVal (b' v) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l'),
        ← Finset.add_sum_erase _ (fun v : {v : V // v ≠ k} ↦
          H.coupling l' v.1 * signVal (b l') * signVal (b v.1)) (Finset.mem_univ l')]
      simp only [IsingHamiltonian.eliminate, ↓reduceIte, hlval, H.coupling_diag l, zero_mul,
        zero_add]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hne : l' ≠ v := (Finset.mem_erase.mp hv).1.symm
      have hbl : signVal (b l) = signVal (b' l') := hbv l'
      simp only [hne, ↓reduceIte, hbl, hbv v]
      ring
    have hother : ∑ u ∈ Finset.univ.erase l', ∑ v : {v : V // v ≠ k},
        (H.eliminate k l hkl flip).coupling u v * signVal (b' u) * signVal (b' v) =
        (∑ u ∈ Finset.univ.erase l', ∑ v : {v : V // v ≠ k},
          H.coupling u.1 v.1 * signVal (b u.1) * signVal (b v.1)) +
        ∑ u ∈ Finset.univ.erase l',
          signVal flip * H.coupling u.1 k * signVal (b' u) * signVal (b' l') := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      have hul : u ≠ l' := (Finset.mem_erase.mp hu).1
      have hul1 : u.1 ≠ l := fun h ↦ hul (Subtype.ext h)
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l'),
        ← Finset.add_sum_erase _ (fun v : {v : V // v ≠ k} ↦
          H.coupling u.1 v.1 * signVal (b u.1) * signVal (b v.1)) (Finset.mem_univ l')]
      have hbl : signVal (b l) = signVal (b' l') := hbv l'
      have hterm : (H.eliminate k l hkl flip).coupling u l' * signVal (b' u) * signVal (b' l') =
          H.coupling u.1 l * signVal (b u.1) * signVal (b l) +
          signVal flip * H.coupling u.1 k * signVal (b' u) * signVal (b' l') := by
        simp only [IsingHamiltonian.eliminate, hul, hul1, hlval, ↓reduceIte, hbv u, hbl]
        ring
      have hrest : ∑ v ∈ Finset.univ.erase l',
          (H.eliminate k l hkl flip).coupling u v * signVal (b' u) * signVal (b' v) =
          ∑ v ∈ Finset.univ.erase l',
            H.coupling u.1 v.1 * signVal (b u.1) * signVal (b v.1) := by
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        have hvl1 : v.1 ≠ l := fun h ↦ (Finset.mem_erase.mp hv).1 (Subtype.ext h)
        by_cases huv : u = v
        · subst huv
          simp [IsingHamiltonian.eliminate, H.coupling_diag u.1]
        · simp [IsingHamiltonian.eliminate, huv, hul1, hvl1, hbv u, hbv v]
      rw [hterm, hrest]
      ring
    rw [hlrow, hother]
    have hsplit : ∑ u : {v : V // v ≠ k}, ∑ v : {v : V // v ≠ k},
        H.coupling u.1 v.1 * signVal (b u.1) * signVal (b v.1) =
        (∑ v : {v : V // v ≠ k}, H.coupling l' v.1 * signVal (b l') * signVal (b v.1)) +
        ∑ u ∈ Finset.univ.erase l', ∑ v : {v : V // v ≠ k},
          H.coupling u.1 v.1 * signVal (b u.1) * signVal (b v.1) :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ l')).symm
    rw [hsplit]
    ring
  rw [hmain]
  simp only [IsingHamiltonian.eliminate]
  ring

end QuantumAPI

/-! ### Level-1 RQAOA Execution Semantics -/

/-- Exact nondeterministic execution semantics of level-1 RQAOA (`main.tex:139-177`) with stopping
threshold `nc : ℕ` on an Ising Hamiltonian `H : IsingHamiltonian V`.

- `base`: when the remaining variable count is at most `nc` or no nonzero couplings remain,
  solve the reduced Hamiltonian exactly by choosing any classical maximizer `b`.
- `step`: when `nc < |V|` and active edges exist, select any QAOA₁ maximizer `(γ, β)`, select any
  active edge `(k, l)` maximizing `|M_{ij}|` with `M_{kl} ≠ 0`, impose `Z_k = sgn(M_{kl}) Z_l`
  to eliminate `k`, recurse on `H.eliminate k l hkl flip`, and reconstruct `b` via
  `reconstructAssign`. -/
inductive IsRQAOA1Output.{u} :
    ∀ {V : Type u} [Fintype V] [DecidableEq V],
      IsingHamiltonian V → ℕ → (V → Bool) → Prop
  | base {V : Type u} [Fintype V] [DecidableEq V] {H : IsingHamiltonian V} {nc : ℕ}
      (hstop : Fintype.card V ≤ nc ∨ ∀ i j : V, H.coupling i j = 0)
      {b : V → Bool} (hmax : ∀ b' : V → Bool, H.classicalEnergy b' ≤ H.classicalEnergy b) :
      IsRQAOA1Output H nc b
  | step {V : Type u} [Fintype V] [DecidableEq V] {H : IsingHamiltonian V} {nc : ℕ}
      (hgt : nc < Fintype.card V)
      (γ β : ℝ) (hopt : IsQAOA1Optimal H γ β)
      (k l : V) (hkl : k ≠ l) (hact : H.coupling k l ≠ 0)
      (hmaxCorr : ∀ i j : V, H.coupling i j ≠ 0 →
        |qaoa1EdgeCorr H γ β i j| ≤ |qaoa1EdgeCorr H γ β k l|)
      (hcorrNe : qaoa1EdgeCorr H γ β k l ≠ 0)
      {b' : {v : V // v ≠ k} → Bool}
      (hrec : IsRQAOA1Output
        (H.eliminate k l hkl (decide (qaoa1EdgeCorr H γ β k l < 0))) nc b') :
      IsRQAOA1Output H nc
        (reconstructAssign k l hkl (decide (qaoa1EdgeCorr H γ β k l < 0)) b')

end Papers.arxiv_2211_15832
