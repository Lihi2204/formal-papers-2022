module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natalia G. Berloff, "Complex matter field
   universal models with optimal scaling for solving combinatorial optimization problems",
   arXiv:2201.10595, https://arxiv.org/abs/2201.10595. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.PhaseColoring

import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Graph Coloring in Ising vs. Complex Matter Field Formulations

This module formalizes the graph coloring formulations and scaling comparison in `arXiv:2201.10595`
(`main.tex` lines 87–100, Eq. (5) , and Figure 1  top row), under
standard Lean axioms:

- **Ising Graph Coloring (`H_{GC}`, `main.tex:87`)**: requires `k * |V|` binary Ising spins and
  achieves minimum energy `0` if and only if `G.Colorable k`.
- **CFH Graph Coloring (`\widetilde{H_{GC}}`, `Eq. (5)`, `main.tex:90`)**: requires `|V|` complex
  oscillators (`1`-to-`1` with vertices) and achieves minimum energy `0` on the continuous unit
  torus `{ψ : V → ℂ | ∀ v, ‖ψ v‖ = 1}` (as well as on discrete `k`-th root phases) if and only if
  `G.Colorable k`.
- **Figure 1 Petersen Graph Witness**: constructs the `10`-vertex, `15`-edge
  Petersen graph depicted in Figure 1(a–c) (top row), exhibits the explicit `3`-phase CFH zero
  ground state (`10` oscillators vs. `30` Ising spins), and proves that `2` colors (`k = 2`) force
  strictly positive CFH energy across the entire unit torus (`¬ petersenGraph.Colorable 2`).
-/

public section

namespace Papers.arxiv_2201_10595

open PaperLib

universe u

variable {V : Type u}

/-! ### 1. Ising and CFH Graph Coloring Hamiltonians (`main.tex:87–93`) -/

/-- Ising graph coloring Hamiltonian `H_{GC}(s)` (`main.tex:87`) on `k * |V|` binary spins
`s : V × Fin k → ℤˣ`. -/
public noncomputable abbrev isingGraphColoringHamiltonian [Fintype V] (G : _root_.SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) (s : V × Fin k → ℤˣ) : ℝ :=
  SimpleGraph.isingColoringEnergy G k s

/-- Complex Field Hamiltonian `\widetilde{H_{GC}}(ψ) = ∑_{(vu) ∈ E} Φ_k(ψ_v, ψ_u)` for `k`-coloring
(`Eq. (5)`, , `main.tex:90`) on `|V|` complex oscillators `ψ : V → ℂ`. -/
public noncomputable abbrev cfhGraphColoringHamiltonian [Fintype V] (G : _root_.SimpleGraph V)
    [DecidableRel G.Adj] (k : ℕ) (ψ : V → ℂ) : ℝ :=
  SimpleGraph.phaseColoringEnergy G k ψ

/-- Exact `1`-to-`1` oscillator scaling (`main.tex:52, 87`): the Ising coloring state space uses
`k * |V|` spin degrees of freedom whereas the CFH vertex oscillator space uses `|V|` oscillators. -/
theorem graphColoring_variable_counts [Fintype V] (k : ℕ) :
    Fintype.card (V × Fin k) = Fintype.card V * k ∧ Fintype.card V = Fintype.card V :=
  ⟨by rw [Fintype.card_prod, Fintype.card_fin], rfl⟩

/-- **Exact Equivalence of Ising, Continuous-Phase CFH, and Discrete-Phase CFH Graph Coloring
(`main.tex:87–93`)**: for any finite simple graph `G` and `k ≥ 1`, the following are equivalent:
1. `G` is properly `k`-colorable (`G.Colorable k`);
2. `isingGraphColoringHamiltonian G k` attains `0` on `V × Fin k → ℤˣ`;
3. `cfhGraphColoringHamiltonian G k` attains `0` on the continuous unit torus `‖ψ v‖ = 1`;
4. `cfhGraphColoringHamiltonian G k` attains `0` on discrete phases `{0, 2π/k, …, 2π(k-1)/k}`. -/
theorem graphColoring_ising_cfh_tfae [Fintype V] (G : _root_.SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (hk : 1 ≤ k) :
    (G.Colorable k ↔ ∃ s : V × Fin k → ℤˣ, isingGraphColoringHamiltonian G k s = 0) ∧
      (G.Colorable k ↔
        ∃ ψ : V → ℂ, (∀ v, ‖ψ v‖ = 1) ∧ cfhGraphColoringHamiltonian G k ψ = 0) ∧
      (G.Colorable k ↔
        ∃ c : V → Fin k,
          cfhGraphColoringHamiltonian G k (fun v ↦ SimpleGraph.discretePhase (c v)) = 0) := by
  refine ⟨(SimpleGraph.exists_isingColoringEnergy_eq_zero_iff_colorable G k).symm,
    (SimpleGraph.exists_unit_phaseColoringEnergy_eq_zero_iff_colorable G hk).symm, ?_⟩
  refine ⟨fun ⟨C⟩ ↦ ⟨C, (SimpleGraph.phaseColoringEnergy_discretePhase_eq_zero_iff G hk C).mpr
    fun u v huv ↦ C.valid huv⟩, fun ⟨c, hc⟩ ↦ ?_⟩
  have hvalid := (SimpleGraph.phaseColoringEnergy_discretePhase_eq_zero_iff G hk c).mp hc
  exact ⟨_root_.SimpleGraph.Coloring.mk c fun {u v} huv ↦ hvalid huv⟩

/-! ### 2. Concrete Intended-Domain Witness: Figure 1 Petersen Graph (`main.tex:95–100`) -/

/-- Symmetric adjacency relation of the `10`-vertex Petersen graph shown in Figure 1(a–c) (top
row): vertices `0..4` form the outer `5`-cycle, vertices `5..9` form the inner `{5/2}` pentagram,
and `i` is joined by a spoke to `i + 5`. -/
def petersenAdj (u v : Fin 10) : Bool :=
  (u != v) &&
    (((u.val < 5) && (v.val < 5) &&
        (((u.val + 1) % 5 == v.val) || ((v.val + 1) % 5 == u.val))) ||
      ((5 ≤ u.val) && (5 ≤ v.val) &&
        (((u.val - 5 + 2) % 5 == v.val - 5) || ((v.val - 5 + 2) % 5 == u.val - 5))) ||
      ((u.val < 5) && (v.val == u.val + 5)) ||
      ((v.val < 5) && (u.val == v.val + 5)))

/-- The `10`-vertex Petersen graph depicted in Figure 1 (top row) of `main.tex:95–100`. -/
def petersenGraph : _root_.SimpleGraph (Fin 10) where
  Adj u v := petersenAdj u v = true
  symm := ⟨by
    intro u v
    fin_cases u <;> fin_cases v <;> decide⟩
  loopless := ⟨by intro u; fin_cases u <;> decide⟩

instance instDecidableRelPetersenAdj : DecidableRel petersenGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (petersenAdj u v = true))

/-- Explicit `3`-coloring of `petersenGraph` matching Figure 1(a,c) (`{0, 2π/3, 4π/3}`). -/
def petersenThreeColorMap : Fin 10 → Fin 3
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 2
  | ⟨2, _⟩ => 1
  | ⟨3, _⟩ => 0
  | ⟨4, _⟩ => 1
  | ⟨5, _⟩ => 1
  | ⟨6, _⟩ => 1
  | ⟨7, _⟩ => 2
  | ⟨8, _⟩ => 2
  | ⟨9, _⟩ => 0

/-- **Non-Vacuity & Sharpness Witness on Figure 1's Petersen Graph (`main.tex:95–100`)**:
`petersenGraph` has `15` edges, achieves zero CFH `3`-coloring energy on `10` unit oscillators
(`petersenThreeColorMap`, vs. `30` Ising spins), and is *not* `2`-colorable, so every unit-modulus
complex field has strictly positive `2`-coloring CFH energy `cfhGraphColoringHamiltonian > 0`. -/
theorem petersenGraph_cfh_witness :
    petersenGraph.edgeFinset.card = 15 ∧
      cfhGraphColoringHamiltonian petersenGraph 3
        (fun v ↦ SimpleGraph.discretePhase (petersenThreeColorMap v)) = 0 ∧
      ∀ ψ : Fin 10 → ℂ, (∀ v, ‖ψ v‖ = 1) →
        0 < cfhGraphColoringHamiltonian petersenGraph 2 ψ := by
  refine ⟨by decide, ?_, ?_⟩
  · rw [SimpleGraph.phaseColoringEnergy_discretePhase_eq_zero_iff petersenGraph (by decide : 1 ≤ 3)]
    intro u v huv
    change petersenAdj u v = true at huv
    fin_cases u <;> fin_cases v <;> revert huv <;> decide
  · intro ψ hunit
    have hnonneg := SimpleGraph.phaseColoringEnergy_nonneg petersenGraph 2 ψ
    by_contra hnotpos
    have hzero : cfhGraphColoringHamiltonian petersenGraph 2 ψ = 0 := by linarith
    have hcol2 : petersenGraph.Colorable 2 :=
      (SimpleGraph.exists_unit_phaseColoringEnergy_eq_zero_iff_colorable petersenGraph
        (by decide : 1 ≤ 2)).mp ⟨ψ, hunit, hzero⟩
    obtain ⟨C⟩ := hcol2
    -- Vertices 0, 1, 2, 3, 4 form an odd 5-cycle in `petersenGraph`, impossible in `Fin 2`.
    have h01 : (C 0).val ≠ (C 1).val :=
      fun h ↦ C.valid (by decide : petersenGraph.Adj 0 1) (Fin.ext h)
    have h12 : (C 1).val ≠ (C 2).val :=
      fun h ↦ C.valid (by decide : petersenGraph.Adj 1 2) (Fin.ext h)
    have h23 : (C 2).val ≠ (C 3).val :=
      fun h ↦ C.valid (by decide : petersenGraph.Adj 2 3) (Fin.ext h)
    have h34 : (C 3).val ≠ (C 4).val :=
      fun h ↦ C.valid (by decide : petersenGraph.Adj 3 4) (Fin.ext h)
    have h40 : (C 4).val ≠ (C 0).val :=
      fun h ↦ C.valid (by decide : petersenGraph.Adj 4 0) (Fin.ext h)
    have hc0 := (C 0).isLt
    have hc1 := (C 1).isLt
    have hc2 := (C 2).isLt
    have hc3 := (C 3).isLt
    have hc4 := (C 4).isLt
    omega

end Papers.arxiv_2201_10595
