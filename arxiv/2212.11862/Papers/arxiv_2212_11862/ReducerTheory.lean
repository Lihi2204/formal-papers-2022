module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrián Pérez-Salinas, Radoica Draškić,
   Jordi Tura, Vedran Dunjko, "Reduce&chop: Shallow circuits for deeper problems",
   arXiv:2212.11862, https://arxiv.org/abs/2212.11862, DOI:
   https://doi.org/10.1103/PhysRevA.108.062423. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_11862.ApproxCBRank
public import Mathlib.Data.ENat.Lattice
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Circuit Distance, Shallow Reducers, State Sets, and Variational Loss (`arXiv:2212.11862`)

This module formalizes Section 4 (`sec.theory`, `main.tex:280-372`), Section 5's loss function
(`eq.loss_function`, `main.tex:394`), and Section 7.3's constrained VQA bound (`main.tex:594-597`)
of *"Reduce&chop: Shallow circuits for deeper problems"* (`arXiv:2212.11862`).

## Main definitions

* `Papers.arxiv_2212_11862.circuitDepth`, `Papers.arxiv_2212_11862.circuitInv`:
  parallel circuit depth (minimum number of conflict-free layers) and inverse circuit `C†`.
* `Papers.arxiv_2212_11862.hadamardLayer`: single parallel layer `H^{⊗ n}` of Hadamard gates.
* `Papers.arxiv_2212_11862.circuitDist`, `Papers.arxiv_2212_11862.circuitDistSet`:
  circuit distance `D_c(|ψ⟩, |φ⟩)` and state-to-set distance `D_c(|ψ⟩, S)` in `ℕ∞`
  (`main.tex:310, 315`).
* `Papers.arxiv_2212_11862.stateSetU`, `Papers.arxiv_2212_11862.epsCloseSet`,
  `Papers.arxiv_2212_11862.reducibleSetCB`, `Papers.arxiv_2212_11862.fidelityBall`,
  `Papers.arxiv_2212_11862.reachableSet`, `Papers.arxiv_2212_11862.reachableEpsSet`:
  the state sets `U`, `U_ε`, `CB_K`, `B_ε`, `R_{θ,|ψ⟩}`, `R_{θ,|ψ⟩,ε}` (`main.tex:338-369`).
* `Papers.arxiv_2212_11862.variationalLoss`: loss function `L(K, p) = K - log(1 - p)`
  (`eq.loss_function`, `main.tex:394`).

## Main results

* `Papers.arxiv_2212_11862.circuitDepth_append_le`, `Papers.arxiv_2212_11862.circuitDepth_inv`:
  subadditivity and exact inverse-invariance of parallel circuit depth.
* `Papers.arxiv_2212_11862.circuitDist_triangle`, `Papers.arxiv_2212_11862.circuitDist_symm`:
  metric-like triangle inequality and symmetry over inverse-closed gate sets.
* `Papers.arxiv_2212_11862.circuitDist_cbRankSet_le_zeroKet`:
  `D_c(U |0^n⟩, K_K) ≤ D_c(U |0^n⟩, |0^n⟩)` (`main.tex:323`).
* `Papers.arxiv_2212_11862.circuitDist_apply_lower_and_upper`: Footnote 3 (`main.tex:324`)
  quantitative lower and upper bounds for `Q |ψ⟩` when `|ψ⟩ ∈ K_K`.
* `Papers.arxiv_2212_11862.hadamardLayer_eval_zeroKet`,
  `Papers.arxiv_2212_11862.cbRank_zero_hadamardLayer_ghz`: concrete depth-1 circuits producing
  exponential `CB_0`-rank states (`2^n` from `|0^n⟩` and `2^{n-1}` from `|GHZ_n⟩ ∈ K_2`).
* `Papers.arxiv_2212_11862.stateSet_inter_literal_ne`: counterexample to literal Eq. (12)
  (`main.tex:363-365`), where `U_ε ∩ CB_K` and `{ψ ∈ U | ∃ R, CB_ε(R ψ) ≤ K}` are disjoint.
* `Papers.arxiv_2212_11862.mem_inter_epsClose_reducible_iff`,
  `Papers.arxiv_2212_11862.inter_nonempty_iff_exists_reducible`,
  `Papers.arxiv_2212_11862.reachableEpsSet_inter_cbRankSet_nonempty_iff`:
  repaired Eq. (12) and reachability characterization (`main.tex:363-369`).
* `Papers.arxiv_2212_11862.variationalLoss_ge_rank`,
  `Papers.arxiv_2212_11862.variationalLoss_strictMono_prob`,
  `Papers.arxiv_2212_11862.constrained_vqa_sInf_ge`: Section 5 and Section 7.3 properties.
-/

public section

namespace Papers.arxiv_2212_11862

open Cslib.Quantum Finset Matrix
open scoped ComplexInnerProductSpace

section ParallelDepthAndInverse

variable {n : ℕ}

/-- Two placed gates share a qubit wire if their wire embeddings have a common target qubit. -/
def sharesWire (g₁ g₂ : PlacedGate n) : Prop :=
  ∃ (i : Fin g₁.arity) (j : Fin g₂.arity), g₁.wires i = g₂.wires j

/-- Symmetry of `sharesWire`. -/
theorem sharesWire_symm {g₁ g₂ : PlacedGate n} (h : sharesWire g₁ g₂) :
    sharesWire g₂ g₁ :=
  let ⟨i, j, hij⟩ := h
  ⟨j, i, hij.symm⟩

/-- Existence of a valid parallel layering of depth `D` for circuit `C`: every gate is
assigned a time layer `< D`, and any two gates sharing a qubit wire appear in strictly
increasing layers. -/
def HasCircuitDepthAtMost (C : Circuit n) (D : ℕ) : Prop :=
  ∃ s : Fin C.length → ℕ,
    (∀ i, s i < D) ∧
    (∀ i j : Fin C.length, i < j → sharesWire C[i] C[j] → s i < s j)

/-- Monotonicity of `HasCircuitDepthAtMost` in `D`. -/
theorem HasCircuitDepthAtMost.mono {C : Circuit n} {D₁ D₂ : ℕ} (hD : D₁ ≤ D₂)
    (h : HasCircuitDepthAtMost C D₁) : HasCircuitDepthAtMost C D₂ :=
  let ⟨s, hlt, hord⟩ := h
  ⟨s, fun i ↦ lt_of_lt_of_le (hlt i) hD, hord⟩

/-- Every circuit `C` has depth at most its gate count `C.length`. -/
theorem hasCircuitDepthAtMost_length (C : Circuit n) : HasCircuitDepthAtMost C C.length :=
  ⟨fun i ↦ i.val, fun i ↦ i.isLt, fun _ _ hij _ ↦ hij⟩

/-- Parallel circuit depth `d(C)` (`main.tex:110, 310`): minimum number of parallel layers in
which the gates of `C` can be scheduled respecting wire-dependency order. -/
noncomputable def circuitDepth (C : Circuit n) : ℕ :=
  sInf {D : ℕ | HasCircuitDepthAtMost C D}

/-- Characterization of `circuitDepth C ≤ D`. -/
theorem circuitDepth_le_iff (C : Circuit n) (D : ℕ) :
    circuitDepth C ≤ D ↔ HasCircuitDepthAtMost C D := by
  have hne : {d : ℕ | HasCircuitDepthAtMost C d}.Nonempty :=
    ⟨C.length, hasCircuitDepthAtMost_length C⟩
  constructor
  · intro hle
    exact (Nat.sInf_mem hne).mono hle
  · intro hD
    exact Nat.sInf_le hD

/-- The empty circuit has depth `0`. -/
@[simp] theorem circuitDepth_nil : circuitDepth ([] : Circuit n) = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [circuitDepth_le_iff]
  exact ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩

/-- Any nonempty circuit has depth at least `1`. -/
theorem one_le_circuitDepth_of_ne_nil {C : Circuit n} (hC : C ≠ []) : 1 ≤ circuitDepth C := by
  have hne : 0 < C.length := List.length_pos_of_ne_nil hC
  obtain ⟨s, hlt, _⟩ := (circuitDepth_le_iff C (circuitDepth C)).mp le_rfl
  exact Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) (hlt ⟨0, hne⟩))

/-- Parallel circuit depth is subadditive under sequential composition `C₁ ++ C₂`
(`main.tex:110, 324`). -/
theorem circuitDepth_append_le (C₁ C₂ : Circuit n) :
    circuitDepth (C₁ ++ C₂) ≤ circuitDepth C₁ + circuitDepth C₂ := by
  obtain ⟨s₁, hlt₁, hord₁⟩ := (circuitDepth_le_iff C₁ (circuitDepth C₁)).mp le_rfl
  obtain ⟨s₂, hlt₂, hord₂⟩ := (circuitDepth_le_iff C₂ (circuitDepth C₂)).mp le_rfl
  rw [circuitDepth_le_iff]
  let D₁ := circuitDepth C₁
  let D₂ := circuitDepth C₂
  let s : Fin (C₁ ++ C₂).length → ℕ := fun i ↦
    if h : i.val < C₁.length then s₁ ⟨i.val, h⟩
    else D₁ + s₂ ⟨i.val - C₁.length, by
      have hi : i.val < C₁.length + C₂.length := by simpa [List.length_append] using i.isLt
      omega⟩
  refine ⟨s, ?_, ?_⟩
  · intro i
    dsimp only [s]
    split_ifs with h
    · exact lt_of_lt_of_le (hlt₁ ⟨i.val, h⟩) (Nat.le_add_right D₁ D₂)
    · exact Nat.add_lt_add_left (hlt₂ _) D₁
  · intro i j hij hsh
    dsimp only [s]
    split_ifs with hi hj hj
    · have hsh' : sharesWire C₁[i.val] C₁[j.val] := by
        have h1 : (C₁ ++ C₂)[i] = C₁[i.val] := List.getElem_append_left hi
        have h2 : (C₁ ++ C₂)[j] = C₁[j.val] := List.getElem_append_left hj
        rwa [h1, h2] at hsh
      exact hord₁ ⟨i.val, hi⟩ ⟨j.val, hj⟩ hij hsh'
    · exact lt_of_lt_of_le (hlt₁ ⟨i.val, hi⟩) (Nat.le_add_right D₁ _)
    · exfalso
      have : i.val < j.val := hij
      omega
    · have hi' : C₁.length ≤ i.val := not_lt.mp hi
      have hj' : C₁.length ≤ j.val := not_lt.mp hj
      have hi2 : i.val - C₁.length < C₂.length := by
        have hlt : i.val < C₁.length + C₂.length := by simpa [List.length_append] using i.isLt
        omega
      have hj2 : j.val - C₁.length < C₂.length := by
        have hlt : j.val < C₁.length + C₂.length := by simpa [List.length_append] using j.isLt
        omega
      have hsh' : sharesWire C₂[i.val - C₁.length] C₂[j.val - C₁.length] := by
        have h1 : (C₁ ++ C₂)[i] = C₂[i.val - C₁.length] := List.getElem_append_right hi'
        have h2 : (C₁ ++ C₂)[j] = C₂[j.val - C₁.length] := List.getElem_append_right hj'
        rwa [h1, h2] at hsh
      have hlt_sub : (⟨i.val - C₁.length, hi2⟩ : Fin C₂.length) < ⟨j.val - C₁.length, hj2⟩ := by
        change i.val - C₁.length < j.val - C₁.length
        have : i.val < j.val := hij
        omega
      exact Nat.add_lt_add_left (hord₂ ⟨i.val - C₁.length, hi2⟩ ⟨j.val - C₁.length, hj2⟩
        hlt_sub hsh') D₁

/-- Inverse `g†` of a placed gate: replaces `g.gate` with `star g.gate` on the same wires. -/
noncomputable def placedGateInv (g : PlacedGate n) : PlacedGate n :=
  ⟨g.arity, star g.gate, g.wires⟩

/-- Unitary matrix of `placedGateInv g` is `star g.matrix`. -/
theorem placedGateInv_matrix (g : PlacedGate n) :
    (placedGateInv g).matrix = star g.matrix := by
  apply Subtype.ext
  ext y x
  rw [PlacedGate.matrix_apply, Unitary.coe_star, Matrix.star_apply, PlacedGate.matrix_apply]
  change (if ∀ j, (¬∃ i, g.wires i = j) → y j = x j then
      ((star g.gate : unitaryGroup (Fin g.arity → Bool) ℂ) : Matrix _ _ ℂ)
        (y ∘ g.wires) (x ∘ g.wires) else 0) =
    star (if ∀ j, (¬∃ i, g.wires i = j) → x j = y j then
      (g.gate : Matrix _ _ ℂ) (x ∘ g.wires) (y ∘ g.wires) else 0)
  by_cases h : ∀ j, (¬∃ i, g.wires i = j) → y j = x j
  · have h' : ∀ j, (¬∃ i, g.wires i = j) → x j = y j := fun j hj ↦ (h j hj).symm
    rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h hn), ite_eq_left_iff.mpr (fun hn ↦ absurd h' hn),
      Unitary.coe_star, Matrix.star_apply]
  · have h' : ¬∀ j, (¬∃ i, g.wires i = j) → x j = y j := fun hx ↦
      h fun j hj ↦ (hx j hj).symm
    rw [ite_eq_right_iff.mpr (fun hc ↦ absurd hc h),
      ite_eq_right_iff.mpr (fun hc ↦ absurd hc h'), star_zero]

/-- Inverse circuit `C†` obtained by reversing `C` and inverting every gate
(`main.tex:300, 324`). -/
noncomputable def circuitInv (C : Circuit n) : Circuit n :=
  (C.map placedGateInv).reverse

/-- The unitary of `circuitInv C` is `star C.matrix`. -/
theorem circuitInv_matrix (C : Circuit n) : (circuitInv C).matrix = star C.matrix := by
  induction C with
  | nil => simp [circuitInv]
  | cons g C ih =>
      simp only [circuitInv, List.map_cons, List.reverse_cons, Circuit.matrix_append,
        Circuit.matrix_cons, Circuit.matrix_nil, one_mul, star_mul]
      rw [← circuitInv, ih, placedGateInv_matrix]

/-- Applying `circuitInv C` after `C` is the identity on `Qubits n`. -/
theorem circuitInv_eval_eval (C : Circuit n) (ψ : Qubits n) :
    (circuitInv C).eval (C.eval ψ) = ψ := by
  have hinv : star C.matrix * C.matrix = 1 := Subtype.ext (Unitary.coe_star_mul_self C.matrix)
  rw [← Circuit.eval_append, Circuit.eval, Circuit.matrix_append, circuitInv_matrix,
    hinv, unitaryEquiv_one]

/-- Applying `C` after `circuitInv C` is the identity on `Qubits n`. -/
theorem eval_circuitInv_eval (C : Circuit n) (ψ : Qubits n) :
    C.eval ((circuitInv C).eval ψ) = ψ := by
  have hinv : C.matrix * star C.matrix = 1 := Subtype.ext (Unitary.coe_mul_star_self C.matrix)
  rw [← Circuit.eval_append, Circuit.eval, Circuit.matrix_append, circuitInv_matrix,
    hinv, unitaryEquiv_one]

/-- An inverse-closed gate set (`∀ g ∈ B, g† ∈ B`). -/
def IsInverseClosed (B : Set (Σ k, Gate k)) : Prop :=
  ∀ ⦃k : ℕ⦄ ⦃g : Gate k⦄, ⟨k, g⟩ ∈ B → ⟨k, star g⟩ ∈ B

/-- Over an inverse-closed gate set `B`, `C.IsOver B` implies `(circuitInv C).IsOver B`. -/
theorem circuitInv_isOver {B : Set (Σ k, Gate k)} (hB : IsInverseClosed B)
    {C : Circuit n} (hC : C.IsOver B) :
    (circuitInv C).IsOver B := by
  intro g hg
  rw [circuitInv, List.mem_reverse, List.mem_map] at hg
  obtain ⟨g₀, hg₀, rfl⟩ := hg
  exact hB (hC g₀ hg₀)

private theorem hasCircuitDepthAtMost_reverse {C : Circuit n} {D : ℕ}
    (h : HasCircuitDepthAtMost C D) : HasCircuitDepthAtMost C.reverse D := by
  obtain ⟨s, hlt, hord⟩ := h
  let revIdx : Fin C.reverse.length → Fin C.length := fun i ↦
    ⟨C.length - 1 - i.val, by
      have hi : i.val < C.length := by simpa [List.length_reverse] using i.isLt
      omega⟩
  refine ⟨fun i ↦ D - 1 - s (revIdx i), ?_, ?_⟩
  · intro i
    change D - 1 - s (revIdx i) < D
    have hsi := hlt (revIdx i)
    omega
  · intro i j hij hsh
    change D - 1 - s (revIdx i) < D - 1 - s (revIdx j)
    have hi : i.val < C.length := by simpa [List.length_reverse] using i.isLt
    have hj : j.val < C.length := by simpa [List.length_reverse] using j.isLt
    have hrev_lt : revIdx j < revIdx i := by
      change C.length - 1 - j.val < C.length - 1 - i.val
      have : i.val < j.val := hij
      omega
    have hsh_rev : sharesWire C[revIdx j] C[revIdx i] := by
      have h1 : C.reverse[i.val] = C[revIdx i] := List.getElem_reverse i.isLt
      have h2 : C.reverse[j.val] = C[revIdx j] := List.getElem_reverse j.isLt
      change sharesWire C.reverse[i.val] C.reverse[j.val] at hsh
      rw [h1, h2] at hsh
      exact sharesWire_symm hsh
    have hs_lt := hord (revIdx j) (revIdx i) hrev_lt hsh_rev
    have hsi_lt := hlt (revIdx i)
    omega

private theorem hasCircuitDepthAtMost_map_inv_iff (C : Circuit n) (D : ℕ) :
    HasCircuitDepthAtMost (C.map placedGateInv) D ↔ HasCircuitDepthAtMost C D := by
  constructor
  · rintro ⟨s, hlt, hord⟩
    refine ⟨fun i ↦ s ⟨i.val, by simp⟩, fun i ↦ hlt _, fun i j hij hsh ↦ ?_⟩
    have hsh' : sharesWire (C.map placedGateInv)[i.val] (C.map placedGateInv)[j.val] := by
      rw [List.getElem_map, List.getElem_map]
      exact hsh
    exact hord ⟨i.val, by simp⟩ ⟨j.val, by simp⟩ hij hsh'
  · rintro ⟨s, hlt, hord⟩
    refine ⟨fun i ↦ s ⟨i.val, by simpa using i.isLt⟩, fun i ↦ hlt _, fun i j hij hsh ↦ ?_⟩
    have hsh' : sharesWire C[i.val] C[j.val] := by
      have h1 : (C.map placedGateInv)[i.val] = placedGateInv C[i.val] :=
        List.getElem_map (f := placedGateInv)
      have h2 : (C.map placedGateInv)[j.val] = placedGateInv C[j.val] :=
        List.getElem_map (f := placedGateInv)
      change sharesWire (C.map placedGateInv)[i.val] (C.map placedGateInv)[j.val] at hsh
      rw [h1, h2] at hsh
      exact hsh
    exact hord ⟨i.val, by simpa using i.isLt⟩ ⟨j.val, by simpa using j.isLt⟩ hij hsh'

/-- Reversing and inverting every gate preserves parallel circuit depth exactly:
`circuitDepth (circuitInv C) = circuitDepth C` (`main.tex:300, 324`). -/
theorem circuitDepth_inv (C : Circuit n) : circuitDepth (circuitInv C) = circuitDepth C := by
  apply le_antisymm
  · rw [circuitDepth_le_iff, circuitInv]
    exact hasCircuitDepthAtMost_reverse
      ((hasCircuitDepthAtMost_map_inv_iff C _).mpr ((circuitDepth_le_iff C _).mp le_rfl))
  · rw [circuitDepth_le_iff]
    have hrev := hasCircuitDepthAtMost_reverse
      ((circuitDepth_le_iff (circuitInv C) _).mp le_rfl)
    rw [circuitInv, List.reverse_reverse] at hrev
    exact (hasCircuitDepthAtMost_map_inv_iff C _).mp hrev

end ParallelDepthAndInverse

section CircuitDistance

variable {n : ℕ}

/-- Circuit distance `D_c(|ψ⟩, |φ⟩)` over a gate set `B` (`main.tex:310`): minimum parallel
depth in `ℕ∞` of a circuit `W` over `B` mapping `|φ⟩` to `|ψ⟩` (`⊤` if unreachable). -/
noncomputable def circuitDist (B : Set (Σ k, Gate k)) (ψ φ : Qubits n) : ℕ∞ :=
  ⨅ (W : Circuit n) (_ : W.IsOver B) (_ : W.eval φ = ψ), (circuitDepth W : ℕ∞)

/-- Circuit distance `D_c(|ψ⟩, S)` from a state `|ψ⟩` to a set of states `S` (`main.tex:315`). -/
noncomputable def circuitDistSet (B : Set (Σ k, Gate k)) (ψ : Qubits n)
    (S : Set (Qubits n)) : ℕ∞ :=
  ⨅ φ ∈ S, circuitDist B ψ φ

/-- Any circuit `W` over `B` taking `φ` to `ψ` upper-bounds `circuitDist B ψ φ`. -/
theorem circuitDist_le_of_eval {B : Set (Σ k, Gate k)} {W : Circuit n} (hW : W.IsOver B)
    {ψ φ : Qubits n} (heval : W.eval φ = ψ) :
    circuitDist B ψ φ ≤ (circuitDepth W : ℕ∞) :=
  iInf₂_le_of_le W hW (iInf_le _ heval)

/-- Every state has zero circuit distance to itself (`D_c(|ψ⟩, |ψ⟩) = 0`). -/
@[simp] theorem circuitDist_self (B : Set (Σ k, Gate k)) (ψ : Qubits n) :
    circuitDist B ψ ψ = 0 := by
  apply le_antisymm _ zero_le
  have hnil : Circuit.IsOver B ([] : Circuit n) := fun _ h ↦ absurd h List.not_mem_nil
  have hle := circuitDist_le_of_eval hnil (Circuit.eval_nil ψ)
  simpa only [circuitDepth_nil, Nat.cast_zero] using hle

/-- Triangle inequality for circuit distance:
`D_c(|ψ⟩, |χ⟩) ≤ D_c(|ψ⟩, |φ⟩) + D_c(|φ⟩, |χ⟩)`. -/
theorem circuitDist_triangle (B : Set (Σ k, Gate k)) (ψ φ χ : Qubits n) :
    circuitDist B ψ χ ≤ circuitDist B ψ φ + circuitDist B φ χ := by
  conv_rhs => rw [circuitDist]
  rw [ENat.iInf_add]
  refine le_iInf fun W₂ ↦ ?_
  rw [ENat.iInf_add]
  refine le_iInf fun hW₂ ↦ ?_
  rw [ENat.iInf_add]
  refine le_iInf fun he₂ ↦ ?_
  conv_rhs => rw [circuitDist]
  rw [ENat.add_iInf]
  refine le_iInf fun W₁ ↦ ?_
  rw [ENat.add_iInf]
  refine le_iInf fun hW₁ ↦ ?_
  rw [ENat.add_iInf]
  refine le_iInf fun he₁ ↦ ?_
  have happ : (W₁ ++ W₂).IsOver B := fun g hg ↦ by
    rcases List.mem_append.mp hg with h1 | h2
    · exact hW₁ g h1
    · exact hW₂ g h2
  have heval : (W₁ ++ W₂).eval χ = ψ := by
    rw [Circuit.eval_append, he₁, he₂]
  calc circuitDist B ψ χ
      ≤ (circuitDepth (W₁ ++ W₂) : ℕ∞) := circuitDist_le_of_eval happ heval
    _ ≤ ((circuitDepth W₁ + circuitDepth W₂ : ℕ) : ℕ∞) :=
        Nat.cast_le.mpr (circuitDepth_append_le W₁ W₂)
    _ = (circuitDepth W₂ : ℕ∞) + (circuitDepth W₁ : ℕ∞) := by
        rw [Nat.cast_add, add_comm]

/-- Symmetry of circuit distance over an inverse-closed gate set `B`. -/
theorem circuitDist_symm {B : Set (Σ k, Gate k)} (hB : IsInverseClosed B)
    (ψ φ : Qubits n) :
    circuitDist B ψ φ = circuitDist B φ ψ := by
  have hle : ∀ a b : Qubits n, circuitDist B a b ≤ circuitDist B b a := fun a b ↦ by
    refine le_iInf fun W ↦ le_iInf fun hW ↦ le_iInf fun heval ↦ ?_
    have hinv_over := circuitInv_isOver hB hW
    have hinv_eval : (circuitInv W).eval b = a := by
      rw [← heval, circuitInv_eval_eval]
    calc circuitDist B a b ≤ (circuitDepth (circuitInv W) : ℕ∞) :=
          circuitDist_le_of_eval hinv_over hinv_eval
      _ = (circuitDepth W : ℕ∞) := by rw [circuitDepth_inv]
  exact le_antisymm (hle ψ φ) (hle φ ψ)

/-- Distance to a set `S` is at most the distance to any member `φ ∈ S`. -/
theorem circuitDistSet_le_of_mem (B : Set (Σ k, Gate k)) (ψ : Qubits n)
    {S : Set (Qubits n)} {φ : Qubits n} (hφ : φ ∈ S) :
    circuitDistSet B ψ S ≤ circuitDist B ψ φ :=
  iInf₂_le φ hφ

/-- Monotonicity (antitonicity) of `circuitDistSet` in the target set `S`
(Observation (3), `main.tex:302`). -/
theorem circuitDistSet_anti (B : Set (Σ k, Gate k)) (ψ : Qubits n)
    {S₁ S₂ : Set (Qubits n)} (hsub : S₁ ⊆ S₂) :
    circuitDistSet B ψ S₂ ≤ circuitDistSet B ψ S₁ :=
  le_iInf₂ fun _ hφ ↦ circuitDistSet_le_of_mem B ψ (hsub hφ)

/-- If `ψ ∈ S`, then `D_c(|ψ⟩, S) = 0` (`main.tex:323`). -/
theorem circuitDistSet_zero_of_mem (B : Set (Σ k, Gate k)) {ψ : Qubits n}
    {S : Set (Qubits n)} (hψ : ψ ∈ S) :
    circuitDistSet B ψ S = 0 := by
  apply le_antisymm _ zero_le
  calc circuitDistSet B ψ S ≤ circuitDist B ψ ψ := circuitDistSet_le_of_mem B ψ hψ
    _ = 0 := circuitDist_self B ψ

/-- **Section 4.2, Observation (1) (`main.tex:300`)**: `R = U₁†` exactly reduces `U₁ |0^n⟩`
to `CB_0`-rank `1` with depth equal to `d(U₁)`. -/
theorem observation_one_inverse_reducer (U₁ : Circuit n) :
    cbRank 0 ((circuitInv U₁).eval (U₁.eval (zeroKet n))) = 1 ∧
      circuitDepth (circuitInv U₁) = circuitDepth U₁ := by
  rw [circuitInv_eval_eval, cbRank_zeroKet n le_rfl, circuitDepth_inv]
  exact ⟨rfl, rfl⟩

/-- **Section 4.2, Observation (2) (`main.tex:301`)**: any unitary `R` satisfying
`R (U₁ |0^n⟩) = |0^n⟩` yields exact `CB_0`-rank `1`. -/
theorem observation_two_zero_inversion (U₁ R : Circuit n)
    (h : R.eval (U₁.eval (zeroKet n)) = zeroKet n) :
    cbRank 0 (R.eval (U₁.eval (zeroKet n))) = 1 := by
  rw [h, cbRank_zeroKet n le_rfl]

/-- **Section 4.2 (`main.tex:323`)**: for `K ≥ 1`, since `|0^n⟩ ∈ K_K`,
`D_c(U |0^n⟩, K_K) ≤ D_c(U |0^n⟩, |0^n⟩)`. -/
theorem circuitDist_cbRankSet_le_zeroKet (B : Set (Σ k, Gate k)) (U : Circuit n)
    {K : ℕ} (hK : 1 ≤ K) :
    circuitDistSet B (U.eval (zeroKet n)) (cbRankSet K) ≤
      circuitDist B (U.eval (zeroKet n)) (zeroKet n) :=
  circuitDistSet_le_of_mem B (U.eval (zeroKet n))
    ((mem_cbRankSet_iff K (zeroKet n)).mpr (by rw [zeroKet_eq]; exact hasCBRankAtMost_ket _ hK))

/-- **Section 4.2, Footnote 3 (`main.tex:324`)**: if `B` is inverse-closed, `|ψ⟩ ∈ K_K`, and
`Q` is a circuit over `B`, then `Q |ψ⟩` lies at circuit distance at most `d(Q)` from `K_K`,
while `D_c(|ψ⟩, |0^n⟩) ≤ D_c(Q |ψ⟩, |0^n⟩) + d(Q)` (so preparing `Q |ψ⟩` from `|0^n⟩`
remains nearly as deep as preparing `|ψ⟩`). -/
theorem circuitDist_apply_lower_and_upper {B : Set (Σ k, Gate k)} (hB : IsInverseClosed B)
    {K : ℕ} {ψ : Qubits n} (hψ : ψ ∈ cbRankSet K) {Q : Circuit n} (hQ : Q.IsOver B) :
    circuitDistSet B (Q.eval ψ) (cbRankSet K) ≤ (circuitDepth Q : ℕ∞) ∧
      circuitDist B ψ (zeroKet n) ≤
        circuitDist B (Q.eval ψ) (zeroKet n) + (circuitDepth Q : ℕ∞) := by
  constructor
  · calc circuitDistSet B (Q.eval ψ) (cbRankSet K)
        ≤ circuitDist B (Q.eval ψ) ψ := circuitDistSet_le_of_mem B (Q.eval ψ) hψ
      _ ≤ (circuitDepth Q : ℕ∞) := circuitDist_le_of_eval hQ rfl
  · have hstep : circuitDist B ψ (Q.eval ψ) ≤ (circuitDepth Q : ℕ∞) := by
      rw [circuitDist_symm hB]
      exact circuitDist_le_of_eval hQ rfl
    calc circuitDist B ψ (zeroKet n)
        ≤ circuitDist B ψ (Q.eval ψ) + circuitDist B (Q.eval ψ) (zeroKet n) :=
          circuitDist_triangle B ψ (Q.eval ψ) (zeroKet n)
      _ = circuitDist B (Q.eval ψ) (zeroKet n) + circuitDist B ψ (Q.eval ψ) := add_comm _ _
      _ ≤ circuitDist B (Q.eval ψ) (zeroKet n) + (circuitDepth Q : ℕ∞) :=
          add_le_add le_rfl hstep

end CircuitDistance

section HadamardLayerSeparation

/-- A single-qubit Hadamard gate placed on wire `k` of an `n`-qubit register. -/
noncomputable def hadamardPlaced {n : ℕ} (k : Fin n) : PlacedGate n :=
  ⟨1, Gate.hadamard, ⟨fun _ ↦ k, fun _ _ _ ↦ Subsingleton.elim _ _⟩⟩

/-- Parallel layer `H^{⊗ n}` applying a Hadamard gate to each qubit `0, …, n - 1`
(`main.tex:136, 180`). -/
noncomputable def hadamardLayer (n : ℕ) : Circuit n :=
  (List.finRange n).map hadamardPlaced

/-- For `n ≥ 1`, `hadamardLayer n` has exact parallel depth `1` (all `n` gates act on
distinct qubit wires). -/
theorem circuitDepth_hadamardLayer {n : ℕ} (hn : 1 ≤ n) :
    circuitDepth (hadamardLayer n) = 1 := by
  apply le_antisymm
  · rw [circuitDepth_le_iff]
    refine ⟨fun _ ↦ 0, fun _ ↦ Nat.zero_lt_one, fun i j hij hsh ↦ ?_⟩
    exfalso
    have hi : i.val < n := by simpa [hadamardLayer] using i.isLt
    have hj : j.val < n := by simpa [hadamardLayer] using j.isLt
    have hgi : (hadamardLayer n)[i.val] = hadamardPlaced ⟨i.val, hi⟩ := by
      simp [hadamardLayer]
    have hgj : (hadamardLayer n)[j.val] = hadamardPlaced ⟨j.val, hj⟩ := by
      simp [hadamardLayer]
    change sharesWire (hadamardLayer n)[i.val] (hadamardLayer n)[j.val] at hsh
    rw [hgi, hgj] at hsh
    obtain ⟨a, b, hab⟩ := hsh
    change (⟨i.val, hi⟩ : Fin n) = ⟨j.val, hj⟩ at hab
    have heq : i.val = j.val := Fin.mk.inj hab
    have hlt : i.val < j.val := hij
    omega
  · apply one_le_circuitDepth_of_ne_nil
    simp only [hadamardLayer, ne_eq, List.map_eq_nil_iff, List.finRange_eq_nil_iff]
    omega

/-- `hadamardLayer n` uses only the single-qubit Hadamard gate. -/
theorem hadamardLayer_isOver {n : ℕ} {B : Set (Σ k, Gate k)} (hH : ⟨1, Gate.hadamard⟩ ∈ B) :
    (hadamardLayer n).IsOver B := by
  intro g hg
  rw [hadamardLayer, List.mem_map] at hg
  obtain ⟨k, _, rfl⟩ := hg
  exact hH

private theorem hadamardPlaced_eval_apply {n : ℕ} (k : Fin n) (ψ : Qubits n) (y : Fin n → Bool) :
    ((hadamardPlaced k).eval ψ).ofLp y =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        (ψ.ofLp (Function.update y k false) +
          (if y k then (-1 : ℂ) else 1) * ψ.ofLp (Function.update y k true)) := by
  rw [PlacedGate.eval, unitaryEquiv_apply, Matrix.mulVec, dotProduct]
  let yf : Fin n → Bool := Function.update y k false
  let yt : Fin n → Bool := Function.update y k true
  have hne : yf ≠ yt := fun h ↦ by
    have hk := congrFun h k
    simp [yf, yt] at hk
  have hzero : ∀ x : Fin n → Bool, x ∉ ({yf, yt} : Finset (Fin n → Bool)) →
      ((hadamardPlaced k).matrix : Matrix _ _ ℂ) y x * ψ.ofLp x = 0 := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    have hdiff : ∃ j : Fin n, j ≠ k ∧ y j ≠ x j := by
      by_contra hall
      push Not at hall
      cases hxk : x k
      · apply hx.1
        funext j
        by_cases hjk : j = k
        · subst hjk; simp [yf, hxk]
        · simp [yf, hjk, hall j hjk]
      · apply hx.2
        funext j
        by_cases hjk : j = k
        · subst hjk; simp [yt, hxk]
        · simp [yt, hjk, hall j hjk]
    obtain ⟨j, hjk, hjne⟩ := hdiff
    have hnot : ¬∀ j', (¬∃ i : Fin (hadamardPlaced k).arity,
        (hadamardPlaced k).wires i = j') → y j' = x j' := fun hcond ↦
      hjne (hcond j (by rintro ⟨i, hi⟩; exact hjk hi.symm))
    rw [PlacedGate.matrix_apply, ite_eq_right_iff.mpr (fun hc ↦ absurd hc hnot), zero_mul]
  rw [← Finset.sum_subset (Finset.subset_univ {yf, yt}) (fun x _ hx ↦ hzero x hx),
    Finset.sum_pair hne]
  have hmat_f : ((hadamardPlaced k).matrix : Matrix _ _ ℂ) y yf =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    have hf_agree : ∀ j, (¬∃ i : Fin (hadamardPlaced k).arity,
        (hadamardPlaced k).wires i = j) → y j = yf j := by
      intro j hj
      have hjk : j ≠ k := fun h ↦ hj ⟨⟨0, Nat.zero_lt_one⟩, h.symm⟩
      simp [yf, hjk]
    rw [PlacedGate.matrix_apply, ite_eq_left_iff.mpr (fun hn ↦ absurd hf_agree hn)]
    change (Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
      (fun _ ↦ y k) (fun _ ↦ yf k) = _
    simp [Gate.hadamard_apply, yf]
  have hmat_t : ((hadamardPlaced k).matrix : Matrix _ _ ℂ) y yt =
      (if y k then (-1 : ℂ) else 1) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    have ht_agree : ∀ j, (¬∃ i : Fin (hadamardPlaced k).arity,
        (hadamardPlaced k).wires i = j) → y j = yt j := by
      intro j hj
      have hjk : j ≠ k := fun h ↦ hj ⟨⟨0, Nat.zero_lt_one⟩, h.symm⟩
      simp [yt, hjk]
    rw [PlacedGate.matrix_apply, ite_eq_left_iff.mpr (fun hn ↦ absurd ht_agree hn)]
    change (Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
      (fun _ ↦ y k) (fun _ ↦ yt k) = _
    simp [Gate.hadamard_apply, yt]
  rw [hmat_f, hmat_t]
  ring

private theorem hadamardList_eval_ket {n : ℕ} (L : List (Fin n)) (hnodup : L.Nodup)
    (x : Fin n → Bool) :
    ∀ y : Fin n → Bool,
      (Circuit.eval (L.map hadamardPlaced) (ket x)).ofLp y =
        if ∀ j, j ∉ L → y j = x j then
          (((Real.sqrt ((2 : ℝ) ^ L.length))⁻¹ : ℝ) : ℂ) *
            ∏ j ∈ L.toFinset, (if y j && x j then (-1 : ℂ) else 1)
        else 0 := by
  induction L using List.reverseRecOn with
  | nil =>
      intro y
      simp only [List.map_nil, Circuit.eval_nil, ket_apply, List.not_mem_nil, not_false_eq_true,
        forall_const, List.length_nil, pow_zero, Real.sqrt_one, inv_one, Complex.ofReal_one,
        List.toFinset_nil, Finset.prod_empty, mul_one]
      have hiff : (y = x) ↔ (∀ j, y j = x j) := funext_iff
      simp only [hiff]
  | append_singleton L k ih =>
      rw [List.nodup_append] at hnodup
      have hkn : k ∉ L := fun h ↦ hnodup.2.2 k h k (List.mem_singleton_self k) rfl
      have hih := ih hnodup.1
      intro y
      rw [List.map_append, List.map_singleton, Circuit.eval_append, Circuit.eval_cons,
        Circuit.eval_nil, hadamardPlaced_eval_apply, hih, hih]
      have hcond_f : (∀ j, j ∉ L → Function.update y k false j = x j) ↔
          (x k = false ∧ ∀ j, j ∉ L ++ [k] → y j = x j) := by
        constructor
        · intro h
          refine ⟨(h k hkn).symm.trans (Function.update_self k false y), fun j hj ↦ ?_⟩
          rw [List.mem_append, List.mem_singleton, not_or] at hj
          simpa [Function.update_of_ne hj.2] using h j hj.1
        · rintro ⟨hxk, h⟩ j hj
          by_cases hjk : j = k
          · subst hjk; simp [hxk]
          · rw [Function.update_of_ne hjk]
            exact h j (by simp [hj, hjk])
      have hcond_t : (∀ j, j ∉ L → Function.update y k true j = x j) ↔
          (x k = true ∧ ∀ j, j ∉ L ++ [k] → y j = x j) := by
        constructor
        · intro h
          refine ⟨(h k hkn).symm.trans (Function.update_self k true y), fun j hj ↦ ?_⟩
          rw [List.mem_append, List.mem_singleton, not_or] at hj
          simpa [Function.update_of_ne hj.2] using h j hj.1
        · rintro ⟨hxk, h⟩ j hj
          by_cases hjk : j = k
          · subst hjk; simp [hxk]
          · rw [Function.update_of_ne hjk]
            exact h j (by simp [hj, hjk])
      have hprod_upd : ∀ (b : Bool),
          ∏ j ∈ L.toFinset, (if Function.update y k b j && x j then (-1 : ℂ) else 1) =
            ∏ j ∈ L.toFinset, (if y j && x j then (-1 : ℂ) else 1) := by
        intro b
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hjk : j ≠ k := fun h ↦ hkn (h ▸ List.mem_toFinset.mp hj)
        rw [Function.update_of_ne hjk]
      have htoFinset : (L ++ [k]).toFinset = insert k L.toFinset := by
        ext j
        simp
      have hk_notMem : k ∉ L.toFinset := by simp [hkn]
      have hsqrt : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
          (((Real.sqrt ((2 : ℝ) ^ L.length))⁻¹ : ℝ) : ℂ) =
          (((Real.sqrt ((2 : ℝ) ^ (L ++ [k]).length))⁻¹ : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← mul_inv, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
          List.length_append, List.length_singleton, pow_succ']
      by_cases hall : ∀ j, j ∉ L ++ [k] → y j = x j
      · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hall hn)]
        cases hxk : x k
        · have hf : ∀ j, j ∉ L → Function.update y k false j = x j := hcond_f.mpr ⟨hxk, hall⟩
          have ht : ¬∀ j, j ∉ L → Function.update y k true j = x j := fun h ↦
            Bool.false_ne_true (hxk.symm.trans (hcond_t.mp h).1)
          rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hf hn),
            ite_eq_right_iff.mpr (fun h ↦ absurd h ht), mul_zero, add_zero,
            hprod_upd false, ← mul_assoc, hsqrt, htoFinset,
            Finset.prod_insert hk_notMem, hxk]
          simp
        · have hf : ¬∀ j, j ∉ L → Function.update y k false j = x j := fun h ↦
            Bool.false_ne_true ((hcond_f.mp h).1.symm.trans hxk)
          have ht : ∀ j, j ∉ L → Function.update y k true j = x j := hcond_t.mpr ⟨hxk, hall⟩
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hf),
            ite_eq_left_iff.mpr (fun hn ↦ absurd ht hn), zero_add,
            hprod_upd true, htoFinset, Finset.prod_insert hk_notMem, hxk]
          simp only [Bool.and_true]
          calc (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
                ((if y k = true then (-1 : ℂ) else 1) *
                  ((((Real.sqrt ((2 : ℝ) ^ L.length))⁻¹ : ℝ) : ℂ) *
                    ∏ j ∈ L.toFinset, (if y j && x j then (-1 : ℂ) else 1)))
              = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
                  (((Real.sqrt ((2 : ℝ) ^ L.length))⁻¹ : ℝ) : ℂ)) *
                  ((if y k = true then (-1 : ℂ) else 1) *
                    ∏ j ∈ L.toFinset, (if y j && x j then (-1 : ℂ) else 1)) := by ring
            _ = (((Real.sqrt ((2 : ℝ) ^ (L ++ [k]).length))⁻¹ : ℝ) : ℂ) *
                  ((if y k = true then (-1 : ℂ) else 1) *
                    ∏ j ∈ L.toFinset, (if y j && x j then (-1 : ℂ) else 1)) := by rw [hsqrt]
      · have hf : ¬∀ j, j ∉ L → Function.update y k false j = x j := fun h ↦
          hall (hcond_f.mp h).2
        have ht : ¬∀ j, j ∉ L → Function.update y k true j = x j := fun h ↦
          hall (hcond_t.mp h).2
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hall),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hf),
          ite_eq_right_iff.mpr (fun h ↦ absurd h ht)]
        simp

/-- Exact evaluation of `hadamardLayer n` on any computational basis state `|x⟩`:
`(H^{⊗ n} |x⟩)_y = 2^{-n/2} ∏_j (-1)^{y_j ∧ x_j}`. -/
theorem hadamardLayer_eval_ket_apply (n : ℕ) (x y : Fin n → Bool) :
    ((hadamardLayer n).eval (ket x)).ofLp y =
      (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ) *
        ∏ j : Fin n, (if y j && x j then (-1 : ℂ) else 1) := by
  have h := hadamardList_eval_ket (List.finRange n) (List.nodup_finRange n) x y
  rw [hadamardLayer, h]
  have hall : ∀ j : Fin n, j ∉ List.finRange n → y j = x j := fun j hj ↦
    absurd (List.mem_finRange j) hj
  rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hall hn), List.length_finRange]
  congr 2
  ext j
  simp

/-- Applying the depth-1 Hadamard layer `H^{⊗ n}` to `|0^n⟩` produces `hadamardAllState n`
(`main.tex:136, 180`), which has exact `CB_0`-rank `2^n`. -/
theorem hadamardLayer_eval_zeroKet (n : ℕ) :
    (hadamardLayer n).eval (zeroKet n) = hadamardAllState n := by
  ext y
  rw [zeroKet_eq, hadamardLayer_eval_ket_apply, hadamardAllState_apply]
  simp

/-- **Concrete Footnote 3 separation (`main.tex:324`)**: applying the depth-1 Hadamard layer
`H^{⊗ n}` to the `CB_0`-rank-2 state `|GHZ_n⟩` (`n ≥ 1`) yields a state supported on all
`2^{n-1}` even-parity bitstrings (exact `CB_0`-rank `2^{n-1}`), while remaining at circuit
distance at most `1` from `cbRankSet 2`. -/
theorem cbRank_zero_hadamardLayer_ghz {n : ℕ} (hn : 1 ≤ n) :
    cbRank 0 ((hadamardLayer n).eval (ghzState n)) = 2 ^ (n - 1) := by
  have hnorm : ‖(hadamardLayer n).eval (ghzState n)‖ = 1 := by
    rw [Circuit.norm_eval, norm_ghzState hn]
  rw [cbRank_zero_eq_support_card hnorm]
  have hcoord : ∀ y : Fin n → Bool,
      ((hadamardLayer n).eval (ghzState n)).ofLp y =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ) *
          (1 + ∏ j : Fin n, (if y j then (-1 : ℂ) else 1)) := by
    intro y
    rw [ghzState_eq, map_smul, map_add, WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply,
      Pi.add_apply, smul_eq_mul, hadamardLayer_eval_ket_apply, hadamardLayer_eval_ket_apply]
    simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, Finset.prod_const_one, mul_one,
      Bool.and_true]
    ring
  let evenSet : Finset (Fin n → Bool) :=
    Finset.univ.filter fun y : Fin n → Bool ↦ Even (Finset.univ.filter fun j ↦ y j = true).card
  have hprod : ∀ y : Fin n → Bool,
      (∏ j : Fin n, (if y j then (-1 : ℂ) else 1)) =
        (-1 : ℂ) ^ (Finset.univ.filter fun j ↦ y j = true).card := by
    intro y
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  have hsupp : cbSupport ((hadamardLayer n).eval (ghzState n)) = evenSet := by
    ext y
    rw [mem_cbSupport_iff, hcoord y, hprod y]
    simp only [evenSet, Finset.mem_filter, Finset.mem_univ, true_and]
    have hc1 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (inv_ne_zero (ne_of_gt (Real.sqrt_pos.mpr (by norm_num))))
    have hc2 : (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (inv_ne_zero (ne_of_gt (Real.sqrt_pos.mpr (by positivity))))
    rw [mul_ne_zero_iff, and_iff_right (mul_ne_zero hc1 hc2)]
    rcases Nat.even_or_odd (Finset.univ.filter fun j ↦ y j = true).card with hev | hodd
    · simp only [hev.neg_one_pow, iff_true, hev]
      norm_num
    · have hnot : ¬Even (Finset.univ.filter fun j ↦ y j = true).card :=
        Nat.not_even_iff_odd.mpr hodd
      simp [hodd.neg_one_pow, hnot]
  rw [hsupp]
  -- Bijection between `evenSet` and `Fin (n - 1) → Bool` by flipping coordinate `⟨0, _⟩`.
  let j0 : Fin n := ⟨0, by omega⟩
  let oddSet : Finset (Fin n → Bool) :=
    Finset.univ.filter fun y : Fin n → Bool ↦ ¬Even (Finset.univ.filter fun j ↦ y j = true).card
  have hflip : ∀ y : Fin n → Bool,
      Even (Finset.univ.filter fun j ↦ Function.update y j0 (!y j0) j = true).card ↔
        ¬Even (Finset.univ.filter fun j ↦ y j = true).card := by
    intro y
    let S := Finset.univ.filter fun j : Fin n ↦ y j = true
    let S' := Finset.univ.filter fun j : Fin n ↦ Function.update y j0 (!y j0) j = true
    by_cases hy0 : y j0 = true
    · have hS' : S' = S.erase j0 := by
        ext j
        by_cases hj : j = j0
        · subst hj; simp [S', S, hy0]
        · simp [S', S, hj]
      have hmem : j0 ∈ S := by simp [S, hy0]
      have hcard : S'.card + 1 = S.card := by
        rw [hS', Finset.card_erase_add_one hmem]
      change Even S'.card ↔ ¬Even S.card
      rw [← hcard, Nat.even_add_one, not_not]
    · have hy0f : y j0 = false := Bool.eq_false_iff.mpr hy0
      have hS' : S' = insert j0 S := by
        ext j
        by_cases hj : j = j0
        · subst hj; simp [S', S, hy0f]
        · simp [S', S, hj]
      have hnot : j0 ∉ S := by simp [S, hy0f]
      have hcard : S'.card = S.card + 1 := by
        rw [hS', Finset.card_insert_of_notMem hnot]
      change Even S'.card ↔ ¬Even S.card
      rw [hcard, Nat.even_add_one]
  have hcard_eq : evenSet.card = oddSet.card := by
    refine Finset.card_bij (fun y _ ↦ Function.update y j0 (!y j0)) ?_ ?_ ?_
    · intro y hy
      simp only [evenSet, oddSet, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      exact (hflip y).not.mpr (not_not.mpr hy)
    · intro y₁ _ y₂ _ h
      funext j
      by_cases hj : j = j0
      · subst hj
        have hk := congrFun h j0
        simp only [Function.update_self] at hk
        cases h1 : y₁ j0 <;> cases h2 : y₂ j0 <;> simp_all
      · have hk := congrFun h j
        simpa only [Function.update_of_ne hj] using hk
    · intro y hy
      simp only [oddSet, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      refine ⟨Function.update y j0 (!y j0), ?_, ?_⟩
      · simp only [evenSet, Finset.mem_filter, Finset.mem_univ, true_and]
        exact (hflip y).mpr hy
      · funext j
        by_cases hj : j = j0
        · subst hj; simp
        · simp [hj]
  have hsum : evenSet.card + oddSet.card = 2 ^ n := by
    have hpart := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n → Bool)))
      (p := fun y ↦ Even (Finset.univ.filter fun j ↦ y j = true).card)
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hpart
    exact hpart
  have hpow : 2 * 2 ^ (n - 1) = 2 ^ n := by
    rw [← pow_succ', Nat.sub_add_cancel hn]
  omega

end HadamardLayerSeparation

section FindingReducersStateSets

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Set `U = {U₁ |z⟩ | U₁ ∈ Uset}` of states prepared by circuits in `Uset` (`main.tex:338`). -/
noncomputable def stateSetU (Uset : Set (unitaryGroup ι ℂ)) (z : ι) : Set (EuclideanSpace ℂ ι) :=
  {ψ | ∃ U₁ ∈ Uset, ψ = unitaryEquiv U₁ (ket z)}

/-- Set `S_ε = {φ | ‖φ‖ = 1 ∧ ∃ ψ ∈ S, |⟨φ|ψ⟩|² ≥ 1 - ε}` of unit states `ε`-close in fidelity
to a set `S` (`main.tex:342`). -/
noncomputable def epsCloseSet (ε : ℝ) (S : Set (EuclideanSpace ℂ ι)) : Set (EuclideanSpace ℂ ι) :=
  {φ | ‖φ‖ = 1 ∧ ∃ ψ ∈ S, 1 - ε ≤ fidelity φ ψ}

/-- Set `CB_K = {R† |k⟩ | R ∈ Rset, |k⟩ ∈ K_K}` of states reducible to `CB_0`-rank `≤ K`
by some reducer `R ∈ Rset` (`main.tex:346`). -/
noncomputable def reducibleSetCB (Rset : Set (unitaryGroup ι ℂ)) (K : ℕ) :
    Set (EuclideanSpace ℂ ι) :=
  {ψ | ∃ R ∈ Rset, ∃ φ ∈ cbRankSet K, ψ = unitaryEquiv (star R) φ}

/-- Fidelity ball `B_ε(|φ⟩) = {χ | ‖χ‖ = 1 ∧ |⟨χ|φ⟩|² ≥ 1 - ε}` (`main.tex:368`). -/
noncomputable def fidelityBall (ε : ℝ) (φ : EuclideanSpace ℂ ι) : Set (EuclideanSpace ℂ ι) :=
  {χ | ‖χ‖ = 1 ∧ 1 - ε ≤ fidelity χ φ}

/-- Set `R_{θ,|ψ⟩} = {R |ψ⟩ | R ∈ Rset}` reachable from `|ψ⟩` by the reducer family
(`main.tex:368`). -/
noncomputable def reachableSet (Rset : Set (unitaryGroup ι ℂ)) (ψ : EuclideanSpace ℂ ι) :
    Set (EuclideanSpace ℂ ι) :=
  {φ | ∃ R ∈ Rset, φ = unitaryEquiv R ψ}

/-- Extended set `R_{θ,|ψ⟩,ε} = ⋃_{R ∈ Rset} B_ε(R |ψ⟩)` (`main.tex:368`). -/
noncomputable def reachableEpsSet (Rset : Set (unitaryGroup ι ℂ)) (ψ : EuclideanSpace ℂ ι)
    (ε : ℝ) : Set (EuclideanSpace ℂ ι) :=
  ⋃ R ∈ Rset, fidelityBall ε (unitaryEquiv R ψ)

/-- Monotonicity of `reachableEpsSet` in `ε` (`main.tex:368`): enlarging `ε` grows
`R_{θ,|ψ⟩,ε}` monotonically. -/
theorem reachableEpsSet_mono (Rset : Set (unitaryGroup ι ℂ)) (ψ : EuclideanSpace ℂ ι)
    {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    reachableEpsSet Rset ψ ε₁ ⊆ reachableEpsSet Rset ψ ε₂ := by
  intro χ hχ
  simp only [reachableEpsSet, fidelityBall, Set.mem_iUnion, Set.mem_ofPred_eq] at hχ ⊢
  obtain ⟨R, hR, hnorm, hfid⟩ := hχ
  exact ⟨R, hR, hnorm, by linarith⟩

/-- **Section 4.3 reachability equivalence (`main.tex:368-369`)**: for a unit state `ψ` and
`ε ≥ 0`, `R_{θ,|ψ⟩,ε} ∩ K_K` is nonempty iff some `R ∈ Rset` achieves `CB_ε(R |ψ⟩) ≤ K`. -/
theorem reachableEpsSet_inter_cbRankSet_nonempty_iff (Rset : Set (unitaryGroup ι ℂ))
    {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) {ε : ℝ} (hε : 0 ≤ ε) (K : ℕ) :
    (reachableEpsSet Rset ψ ε ∩ cbRankSet K).Nonempty ↔
      ∃ R ∈ Rset, cbRank ε (unitaryEquiv R ψ) ≤ K := by
  constructor
  · rintro ⟨φ, hreach, hcb⟩
    simp only [reachableEpsSet, fidelityBall, Set.mem_iUnion, Set.mem_ofPred_eq] at hreach
    obtain ⟨R, hR, _, hfid⟩ := hreach
    refine ⟨R, hR, (cbRank_le_iff hε (by rw [LinearIsometryEquiv.norm_map, hψ])).mpr
      ((hasApproxCBRankAtMost_iff ε K _).mpr ⟨φ, (mem_cbRankSet_iff K φ).mp hcb, ?_⟩)⟩
    rwa [fidelity_symm]
  · rintro ⟨R, hR, hrank⟩
    have hnormR : ‖unitaryEquiv R ψ‖ = 1 := by rw [LinearIsometryEquiv.norm_map, hψ]
    obtain ⟨φ, hφ, hfid⟩ := (hasApproxCBRankAtMost_iff ε K _).mp
      ((cbRank_le_iff hε hnormR).mp hrank)
    refine ⟨φ, ?_, (mem_cbRankSet_iff K φ).mpr hφ⟩
    simp only [reachableEpsSet, fidelityBall, Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨R, hR, hφ.norm_eq_one, by rwa [fidelity_symm]⟩

/-- **Repaired Eq. (12) (`main.tex:363-365`, membership form)**: the set of circuits in
`U = stateSetU Uset z` reducible to `CB_ε`-rank `≤ K` by some `R ∈ Rset` is
`U ∩ (CB_K)_ε` (rather than `U_ε ∩ CB_K`). -/
theorem mem_inter_epsClose_reducible_iff (Uset Rset : Set (unitaryGroup ι ℂ)) (z : ι)
    {ε : ℝ} (hε : 0 ≤ ε) (K : ℕ) (ψ : EuclideanSpace ℂ ι) :
    ψ ∈ stateSetU Uset z ∩ epsCloseSet ε (reducibleSetCB Rset K) ↔
      ψ ∈ stateSetU Uset z ∧ ∃ R ∈ Rset, cbRank ε (unitaryEquiv R ψ) ≤ K := by
  constructor
  · rintro ⟨hψU, hnorm, φ, ⟨R, hR, χ, hχ, rfl⟩, hfid⟩
    have hnormR : ‖unitaryEquiv R ψ‖ = 1 := by rw [LinearIsometryEquiv.norm_map, hnorm]
    refine ⟨hψU, R, hR, (cbRank_le_iff hε hnormR).mpr
      ((hasApproxCBRankAtMost_iff ε K _).mpr ⟨χ, (mem_cbRankSet_iff K χ).mp hχ, ?_⟩)⟩
    have hinv : unitaryEquiv R (unitaryEquiv (star R) χ) = χ := by
      have hRinv : R * star R = 1 := Subtype.ext (Unitary.coe_mul_star_self R)
      rw [← unitaryEquiv_mul, hRinv, unitaryEquiv_one]
    have heq := fidelity_unitaryEquiv R ψ (unitaryEquiv (star R) χ)
    rw [hinv] at heq
    linarith
  · rintro ⟨hψU, R, hR, hrank⟩
    obtain ⟨U₁, hU₁, rfl⟩ := hψU
    have hnorm : ‖unitaryEquiv U₁ (ket z)‖ = 1 := by rw [LinearIsometryEquiv.norm_map, norm_ket]
    have hnormR : ‖unitaryEquiv R (unitaryEquiv U₁ (ket z))‖ = 1 := by
      rw [LinearIsometryEquiv.norm_map, hnorm]
    obtain ⟨χ, hχ, hfid⟩ := (hasApproxCBRankAtMost_iff ε K _).mp
      ((cbRank_le_iff hε hnormR).mp hrank)
    refine ⟨⟨U₁, hU₁, rfl⟩, hnorm, unitaryEquiv (star R) χ,
      ⟨R, hR, χ, (mem_cbRankSet_iff K χ).mpr hχ, rfl⟩, ?_⟩
    have hinv : unitaryEquiv R (unitaryEquiv (star R) χ) = χ := by
      have hRinv : R * star R = 1 := Subtype.ext (Unitary.coe_mul_star_self R)
      rw [← unitaryEquiv_mul, hRinv, unitaryEquiv_one]
    have heq := fidelity_unitaryEquiv R (unitaryEquiv U₁ (ket z)) (unitaryEquiv (star R) χ)
    rw [hinv] at heq
    linarith

/-- **Repaired Eq. (12) (`main.tex:363-365`, nonemptiness equivalence)**: `U_ε ∩ CB_K` is
nonempty iff `U ∩ (CB_K)_ε` is nonempty iff some `|ψ⟩ ∈ U` admits `R ∈ Rset` with
`CB_ε(R |ψ⟩) ≤ K`. -/
theorem inter_nonempty_iff_exists_reducible (Uset Rset : Set (unitaryGroup ι ℂ)) (z : ι)
    {ε : ℝ} (hε : 0 ≤ ε) (K : ℕ) :
    (epsCloseSet ε (stateSetU Uset z) ∩ reducibleSetCB Rset K).Nonempty ↔
      ∃ ψ ∈ stateSetU Uset z, ∃ R ∈ Rset, cbRank ε (unitaryEquiv R ψ) ≤ K := by
  constructor
  · rintro ⟨φ, ⟨_, ψ, hψU, hfid⟩, hφCB⟩
    have hnormψ : ‖ψ‖ = 1 := by
      obtain ⟨U₁, _, rfl⟩ := hψU
      rw [LinearIsometryEquiv.norm_map, norm_ket]
    have hmem : ψ ∈ stateSetU Uset z ∩ epsCloseSet ε (reducibleSetCB Rset K) :=
      ⟨hψU, hnormψ, φ, hφCB, by rwa [fidelity_symm]⟩
    exact ⟨ψ, ((mem_inter_epsClose_reducible_iff Uset Rset z hε K ψ).mp hmem)⟩
  · rintro ⟨ψ, hψU, R, hR, hrank⟩
    have hmem := (mem_inter_epsClose_reducible_iff Uset Rset z hε K ψ).mpr ⟨hψU, R, hR, hrank⟩
    obtain ⟨_, _, φ, hφCB, hfid⟩ := hmem
    have hnormφ : ‖φ‖ = 1 := by
      obtain ⟨R', _, χ, hχ, rfl⟩ := hφCB
      rw [LinearIsometryEquiv.norm_map, ((mem_cbRankSet_iff K χ).mp hχ).norm_eq_one]
    exact ⟨φ, ⟨hnormφ, ψ, hψU, by rwa [fidelity_symm]⟩, hφCB⟩

/-- **Counterexample to literal Eq. (12) (`main.tex:363-365`)**: on 1 qubit with `Uset = {H}`,
`Rset = {I}`, `K = 1`, `ε = 1/2`, the state `|0⟩` belongs to `U_ε ∩ CB_1` (since
`|⟨0|+⟩|² = 1/2 = 1 - ε`) but NOT to `{ψ ∈ U | ∃ R ∈ Rset, CB_ε(R ψ) ≤ 1}` (since
`|0⟩ ≠ |+⟩`), so `U_ε ∩ CB_1 ≠ {ψ ∈ U | ∃ R ∈ Rset, CB_ε(R ψ) ≤ 1}`. -/
theorem stateSet_inter_literal_ne :
    let Uset : Set (unitaryGroup (Fin 1 → Bool) ℂ) := {Gate.hadamard}
    let Rset : Set (unitaryGroup (Fin 1 → Bool) ℂ) := {1}
    epsCloseSet (1 / 2 : ℝ) (stateSetU Uset (fun _ ↦ false)) ∩ reducibleSetCB Rset 1 ≠
      {ψ | ψ ∈ stateSetU Uset (fun _ ↦ false) ∧
        ∃ R ∈ Rset, cbRank (1 / 2 : ℝ) (unitaryEquiv R ψ) ≤ 1} := by
  intro Uset Rset heq
  have hH_eval : unitaryEquiv Gate.hadamard (ket (fun _ : Fin 1 ↦ false)) = hadamardAllState 1 := by
    have h1 := hadamardLayer_eval_zeroKet 1
    have hmat : (hadamardLayer 1).matrix = Gate.hadamard := by
      apply Subtype.ext
      ext y x
      have hlayer : hadamardLayer 1 = [hadamardPlaced (0 : Fin 1)] := by
        simp [hadamardLayer, List.finRange_succ, List.finRange_zero]
      rw [hlayer, Circuit.matrix_cons, Circuit.matrix_nil, one_mul, PlacedGate.matrix_apply]
      have hvac : ∀ j : Fin 1, (¬∃ i : Fin (hadamardPlaced (0 : Fin 1)).arity,
          (hadamardPlaced (0 : Fin 1)).wires i = j) → y j = x j := fun j hj ↦ by
        exfalso
        exact hj ⟨⟨0, Nat.zero_lt_one⟩, (Fin.eq_zero j).symm⟩
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hvac hn)]
      change (Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
        (fun _ ↦ y 0) (fun _ ↦ x 0) =
        (Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x
      have hy : (fun _ : Fin 1 ↦ y 0) = y := funext fun i ↦ by rw [Fin.eq_zero i]
      have hx : (fun _ : Fin 1 ↦ x 0) = x := funext fun i ↦ by rw [Fin.eq_zero i]
      rw [hy, hx]
    rw [← h1, Circuit.eval, hmat, zeroKet_eq]
  have hmemL : ket (fun _ : Fin 1 ↦ false) ∈
      epsCloseSet (1 / 2 : ℝ) (stateSetU Uset (fun _ ↦ false)) ∩ reducibleSetCB Rset 1 := by
    refine ⟨⟨norm_ket _, hadamardAllState 1, ⟨Gate.hadamard, Set.mem_singleton _, hH_eval.symm⟩,
      ?_⟩, ⟨1, Set.mem_singleton _, ket (fun _ ↦ false),
      (mem_cbRankSet_iff 1 _).mpr (hasCBRankAtMost_ket _ le_rfl), by simp⟩⟩
    rw [fidelity_ket_left, hadamardAllState_apply]
    simp only [pow_one, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [heq] at hmemL
  obtain ⟨⟨U₁, hU₁, hket_eq⟩, _⟩ := hmemL
  rw [Set.mem_singleton_iff] at hU₁
  subst hU₁
  rw [hH_eval] at hket_eq
  have hcoord := congrArg (fun v : Qubits 1 ↦ v.ofLp (fun _ ↦ true)) hket_eq
  simp only [ket_apply, hadamardAllState_apply, pow_one] at hcoord
  have hne : (fun _ : Fin 1 ↦ true) ≠ (fun _ : Fin 1 ↦ false) := fun h ↦
    Bool.false_ne_true (congrFun h 0).symm
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)] at hcoord
  have hpos : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (inv_ne_zero (ne_of_gt (Real.sqrt_pos.mpr (by norm_num))))
  exact hpos hcoord.symm

end FindingReducersStateSets

section LossFunctionAndVQA

/-- Variational loss function `L(K, p) = K - log(1 - p)` (`eq.loss_function`, `main.tex:394`). -/
noncomputable def variationalLoss (K : ℕ) (p : ℝ) : ℝ :=
  (K : ℝ) - Real.log (1 - p)

/-- For `p ∈ [0, 1)`, the failure-probability penalty `-log(1 - p)` is non-negative, so
`L(K, p) ≥ K` (`main.tex:394-396`). -/
theorem variationalLoss_ge_rank (K : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p < 1) :
    (K : ℝ) ≤ variationalLoss K p := by
  have hlog : Real.log (1 - p) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
  unfold variationalLoss
  linarith

/-- For fixed `K`, `variationalLoss K p` is strictly increasing on `p ∈ (-∞, 1)`
(`main.tex:396`). -/
theorem variationalLoss_strictMono_prob (K : ℕ) {p₁ p₂ : ℝ} (hp : p₁ < p₂) (hp₂ : p₂ < 1) :
    variationalLoss K p₁ < variationalLoss K p₂ := by
  have hlog : Real.log (1 - p₂) < Real.log (1 - p₁) :=
    Real.log_lt_log (by linarith) (by linarith)
  unfold variationalLoss
  linarith

/-- `variationalLoss K p` diverges to `+∞` as `p → 1⁻` (`main.tex:396`). -/
theorem tendsto_variationalLoss_atTop (K : ℕ) :
    Filter.Tendsto (variationalLoss K) (nhdsWithin 1 (Set.Iio 1)) Filter.atTop := by
  have hsub : Filter.Tendsto (fun p : ℝ ↦ 1 - p) (nhdsWithin 1 (Set.Iio 1))
      (nhdsWithin 0 (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : Filter.Tendsto (fun p : ℝ ↦ 1 - p) (nhds (1 : ℝ)) (nhds (1 - 1)) :=
        (continuous_const.sub continuous_id).continuousAt.tendsto
      rw [sub_self] at hc
      exact hc.mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall fun p hp ↦ by
        simp only [Set.mem_Iio] at hp
        simpa only [Set.mem_Ioi] using sub_pos.mpr hp
  have hlog := Real.tendsto_log_nhdsGT_zero.comp hsub
  have hneg : Filter.Tendsto (fun p : ℝ ↦ -Real.log (1 - p)) (nhdsWithin 1 (Set.Iio 1))
      Filter.atTop := Filter.tendsto_neg_atBot_atTop.comp hlog
  have heq : variationalLoss K = fun p : ℝ ↦ (K : ℝ) + (-Real.log (1 - p)) := by
    funext p
    simp [variationalLoss, sub_eq_add_neg]
  rw [heq]
  exact Filter.tendsto_atTop_add_const_left _ (K : ℝ) hneg

/-- **Section 7.3 constrained VQA optimum bound (`main.tex:594-597`)**: adding a low-`CB_ε`-rank
constraint restricts the feasible set `S ⊆ T`, so the constrained global minimum is at least
the unconstrained global minimum. -/
theorem constrained_vqa_sInf_ge {Θ : Type*} (cost : Θ → ℝ) {S T : Set Θ}
    (hST : S ⊆ T) (hS : S.Nonempty) (hbdd : BddBelow (cost '' T)) :
    sInf (cost '' T) ≤ sInf (cost '' S) :=
  csInf_le_csInf hbdd (hS.image cost) (Set.image_mono hST)

end LossFunctionAndVQA

section NonVacuityWitnesses

/-- The singleton Hadamard gate set `{H}` is inverse-closed because `H† = H`. -/
theorem isInverseClosed_singleton_hadamard :
    IsInverseClosed ({⟨1, Gate.hadamard⟩} : Set (Σ k, Gate k)) := by
  intro k g hg
  simp only [Set.mem_singleton_iff] at hg
  cases hg
  have hHstar : star Gate.hadamard = Gate.hadamard := by
    apply Subtype.ext
    ext y x
    simp only [Unitary.coe_star, Matrix.star_apply, Gate.hadamard_apply]
    rw [Bool.and_comm]
    split_ifs <;> simp
  simpa using hHstar

/-- **Unconditional non-degenerate joint-hypothesis witness**: on `n = 2` qubits with the
inverse-closed gate set `{H}`, the `CB_0`-rank-2 state `|GHZ_2⟩` and the depth-1 Hadamard
layer `H^{⊗ 2}` jointly satisfy all hypotheses of `circuitDist_apply_lower_and_upper`,
`cbRank_zero_hadamardLayer_ghz`, and `isGreatest_overlap_cbRankAtMost`. -/
theorem nonvacuity_witness_reducer_and_cbRank :
    let B : Set (Σ k, Gate k) := {⟨1, Gate.hadamard⟩}
    let Q : Circuit 2 := hadamardLayer 2
    let ψ : Qubits 2 := ghzState 2
    IsInverseClosed B ∧ ψ ∈ cbRankSet 2 ∧ Q.IsOver B ∧
      circuitDepth Q = 1 ∧ cbRank 0 (Q.eval ψ) = 2 ∧
      circuitDistSet B (Q.eval ψ) (cbRankSet 2) ≤ 1 := by
  intro B Q ψ
  have hinv : IsInverseClosed B := isInverseClosed_singleton_hadamard
  have hψmem : ψ ∈ cbRankSet 2 := by
    rw [mem_cbRankSet_iff]
    refine (hasCBRankAtMost_iff 2 ψ).mpr ⟨norm_ghzState (by norm_num), ?_⟩
    rw [← cbRank_zero_eq_support_card (norm_ghzState (by norm_num)),
      cbRank_zero_ghzState (by norm_num)]
  have hQover : Q.IsOver B := hadamardLayer_isOver (Set.mem_singleton _)
  have hdepth : circuitDepth Q = 1 := circuitDepth_hadamardLayer (by norm_num)
  have hcb : cbRank 0 (Q.eval ψ) = 2 := by
    simpa using cbRank_zero_hadamardLayer_ghz (n := 2) (by norm_num)
  have hdist : circuitDistSet B (Q.eval ψ) (cbRankSet 2) ≤ 1 := by
    have h := (circuitDist_apply_lower_and_upper hinv hψmem hQover).1
    rwa [hdepth, Nat.cast_one] at h
  exact ⟨hinv, hψmem, hQover, hdepth, hcb, hdist⟩

end NonVacuityWitnesses

end Papers.arxiv_2212_11862
