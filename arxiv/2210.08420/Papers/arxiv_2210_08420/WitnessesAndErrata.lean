module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ayaka Ishikawa, Sho Kubota, and Etsuo Segawa, "A convergence time of Grover walk on regular graph
to stationary state", arXiv:2210.08420 (v1, 2022), https://arxiv.org/abs/2210.08420.
Original paper copyright (c) 2022 Ayaka Ishikawa, Sho Kubota, and Etsuo Segawa, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors or copyright holders is implied. See README.md. -/

public import Papers.arxiv_2210_08420.CirculantAsymptotics

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Intended-Domain Witnesses and Source Discrepancy Counterexamples

This module establishes concrete non-degenerate witnesses and compiling counterexamples for
Ishikawa, Kubota, and Segawa (`arXiv:2210.08420v1`):
1. Intended-domain witnesses showing joint satisfiability of the hypotheses of `main_theorem` and
   `main_theorem_ofSimpleGraph` on non-degenerate finite connected `\kappa`-regular graphs:
   - the triangle graph `C_3` (`SimpleGraph.cycleGraph 3`, `N = 3, \kappa = 2`) with exact
     convergence times `t_*(0) = 3` and `t_*(1) = 4`,
   - the circulant graph `\Gamma^2(7)` (`circulantGraph 7 2`, `N = 7, \kappa = 4`), and
   - the two-petal bouquet multigraph `TauCeti.SerreGraph.rose Bool` (`N = 1, \kappa = 4`),
     demonstrating non-trivial self-loop multigraph coverage on `TauCeti.SerreGraph`.
2. Compiling counterexamples on genuine regular graphs for the three statement discrepancies in
   `arXiv:2210.08420v1` documented in `README.md#formalization-notes`:
   - `erratum_main_upper_bound_counterexample`: refuting the unceiled upper bound at `\theta = 0`
     and the `\theta`-independent ceiled upper bound at `\theta = 1` on `C_3`,
   - `erratum_shiftMatrix_entry_counterexample`: refuting the
     `(S)_{a,b} = \mathbf{1}_{t(b) = o(a)}` matrix entry condition (line 348) on `C_3`, and
   - `erratum_completeGraph_regularity_counterexample`: refuting the `N(N - 1)/2`-regularity degree
     statement for `K_N` in Remark 1 (line 408) on `K_4`.

## Main declarations

- `Papers.arxiv_2210_08420.witness_cycle3_convergenceTime_zero`,
  `Papers.arxiv_2210_08420.witness_cycle3_convergenceTime_one`,
  `Papers.arxiv_2210_08420.witness_circulant7_2_main_theorem`,
  `Papers.arxiv_2210_08420.witness_rose_two_petals_main_theorem`: intended-domain witnesses.
- `Papers.arxiv_2210_08420.erratum_main_upper_bound_counterexample`,
  `Papers.arxiv_2210_08420.erratum_shiftMatrix_entry_counterexample`,
  `Papers.arxiv_2210_08420.erratum_completeGraph_regularity_counterexample`: compiling
  counterexamples for Errata 1–3.
-/

@[expose] public section

namespace Papers.arxiv_2210_08420

/-- Scoped `Fintype` instance on vertices of `TauCeti.SerreGraph.rose α`. -/
scoped instance instFintypeRoseV (α : Type*) : Fintype (TauCeti.SerreGraph.rose α).V :=
  inferInstanceAs (Fintype PUnit)

/-- Scoped `Fintype` instance on darts of `TauCeti.SerreGraph.rose α`. -/
scoped instance instFintypeRoseE (α : Type*) [Fintype α] :
    Fintype (TauCeti.SerreGraph.rose α).E :=
  inferInstanceAs (Fintype (α × Bool))

section Witnesses

private lemma cycle3_isRegular : IsRegular (SimpleGraph.cycleGraph 3).toSerreGraph 2 :=
  (isRegular_toSerreGraph_iff (SimpleGraph.cycleGraph 3) 2).mpr
    (fun _ ↦ SimpleGraph.cycleGraph_degree_three_le (n := 0))

private lemma cycle3_isConnected : (SimpleGraph.cycleGraph 3).toSerreGraph.Connected :=
  (connected_toSerreGraph_iff (SimpleGraph.cycleGraph 3)).mpr
    (SimpleGraph.connected_cycleGraph_add_one (n := 2))

private lemma cycle3_totalVarDist (t : ℕ) :
    totalVarDist (SimpleGraph.cycleGraph 3).toSerreGraph t =
      ((1 : ℝ) / 3) ^ t * (2 - ((1 : ℝ) / 3) ^ t) * 6 := by
  rw [totalVarDist_eq (SimpleGraph.cycleGraph 3).toSerreGraph cycle3_isRegular t]
  have hcard : Fintype.card (SimpleGraph.cycleGraph 3).toSerreGraph.V = 3 := Fintype.card_fin 3
  rw [hcard]
  norm_num
  ring

/-- Intended-domain witness 1: the triangle graph `C_3` (`SimpleGraph.cycleGraph 3`, `N = 3`,
`\kappa = 2`) satisfies all hypotheses of `main_theorem` and has `t_*(0) = 3`. -/
theorem witness_cycle3_convergenceTime_zero :
    convergenceTime (SimpleGraph.cycleGraph 3).toSerreGraph 0 = 3 := by
  have hlt3 : totalVarDist (SimpleGraph.cycleGraph 3).toSerreGraph 3 < Real.exp (-0) := by
    rw [cycle3_totalVarDist 3]
    norm_num
  have hle3 : convergenceTime (SimpleGraph.cycleGraph 3).toSerreGraph 0 ≤ 3 :=
    convergenceTime_le_of_totalVarDist_lt _ hlt3
  have hge3 : 3 ≤ convergenceTime (SimpleGraph.cycleGraph 3).toSerreGraph 0 := by
    by_contra! hlt
    have hdt := totalVarDist_convergenceTime_lt (SimpleGraph.cycleGraph 3).toSerreGraph
      cycle3_isRegular cycle3_isConnected (by omega) 0
    interval_cases t : convergenceTime (SimpleGraph.cycleGraph 3).toSerreGraph 0
    · rw [cycle3_totalVarDist 0] at hdt; norm_num at hdt
    · rw [cycle3_totalVarDist 1] at hdt; norm_num at hdt
    · rw [cycle3_totalVarDist 2] at hdt; norm_num at hdt
  omega

/-- Intended-domain witness 2: `C_3` at `\theta = 1` has `t_*(1) = 4`. -/
theorem witness_cycle3_convergenceTime_one :
    convergenceTime (SimpleGraph.cycleGraph 3).toSerreGraph 1 = 4 := by
  have hexp_inv_gt : (3 : ℝ)⁻¹ < Real.exp (-1) := by
    rw [Real.exp_neg, inv_lt_inv₀ (by positivity) (Real.exp_pos 1)]
    linarith [Real.exp_one_lt_d9]
  have hexp_inv_lt : Real.exp (-1) < (106 : ℝ) / 243 := by
    rw [Real.exp_neg]
    have hpos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
    rw [inv_lt_iff_one_lt_mul₀ hpos]
    have hgt : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
    nlinarith
  have hlt4 : totalVarDist (SimpleGraph.cycleGraph 3).toSerreGraph 4 < Real.exp (-1) := by
    rw [cycle3_totalVarDist 4]
    have hnum : ((1 : ℝ) / 3) ^ 4 * (2 - ((1 : ℝ) / 3) ^ 4) * 6 < (3 : ℝ)⁻¹ := by norm_num
    linarith
  have hle4 : convergenceTime (SimpleGraph.cycleGraph 3).toSerreGraph 1 ≤ 4 :=
    convergenceTime_le_of_totalVarDist_lt _ hlt4
  have hge4 : 4 ≤ convergenceTime (SimpleGraph.cycleGraph 3).toSerreGraph 1 := by
    by_contra! hlt
    have hdt := totalVarDist_convergenceTime_lt (SimpleGraph.cycleGraph 3).toSerreGraph
      cycle3_isRegular cycle3_isConnected (by omega) 1
    interval_cases t : convergenceTime (SimpleGraph.cycleGraph 3).toSerreGraph 1
    · rw [cycle3_totalVarDist 0] at hdt; norm_num at hdt; linarith
    · rw [cycle3_totalVarDist 1] at hdt; norm_num at hdt; linarith
    · rw [cycle3_totalVarDist 2] at hdt; norm_num at hdt; linarith
    · rw [cycle3_totalVarDist 3] at hdt; norm_num at hdt; linarith
  omega

/-- Intended-domain witness 3: non-trivial circulant graph `\Gamma^2(7)` (`N = 7`, `\kappa = 4`)
with `t_*(1)` satisfying the two-sided bounds of `main_theorem_ofSimpleGraph`. -/
theorem witness_circulant7_2_main_theorem :
    let H := circulantGraph 7 2
    convergenceLowerBound 4 7 1 ≤ (convergenceTime H.toSerreGraph 1 : ℝ) ∧
      convergenceTime H.toSerreGraph 1 ≤ Nat.ceil (convergenceUpperReal 4 7 1) := by
  intro H
  have hreg : H.IsRegularOfDegree 4 := circulantGraph_isRegularOfDegree (N := 7) (k := 2) (by omega)
  have hconn : H.Connected := circulantGraph_connected (N := 7) (by omega)
  have hmain := main_theorem_ofSimpleGraph H hreg hconn (by omega) (by norm_num : (0 : ℝ) ≤ 1)
  simpa [H, Fintype.card_fin] using hmain

/-- Intended-domain witness 4: two-petal bouquet multigraph `TauCeti.SerreGraph.rose Bool` (`N = 1`
vertex, `\kappa = 4` directed loop arcs), satisfying all hypotheses of `main_theorem` on a genuine
non-simple `TauCeti.SerreGraph`. -/
theorem witness_rose_two_petals_main_theorem :
    let Γ := TauCeti.SerreGraph.rose Bool
    IsRegular Γ 4 ∧ Γ.Connected ∧
      (convergenceLowerBound 4 1 0 ≤ (convergenceTime Γ 0 : ℝ) ∧
        convergenceTime Γ 0 ≤ Nat.ceil (convergenceUpperReal 4 1 0)) := by
  intro Γ
  have hreg : IsRegular Γ 4 := fun u ↦ by
    cases u
    decide
  have hconn : Γ.Connected := TauCeti.SerreGraph.rose_connected Bool
  have hmain := main_theorem Γ hreg hconn (by omega) (le_refl (0 : ℝ))
  have hcard : Fintype.card Γ.V = 1 := Fintype.card_punit
  rw [hcard] at hmain
  exact ⟨hreg, hconn, hmain⟩

end Witnesses

section ErrataCounterexamples

/-- **Erratum 1 Counterexample** (`arXiv:2210.08420v1`, Section 3 Theorem `\ref{thm:main}` &
Section 4 line 404): the paper's unceiled upper bound without `\theta`,
`\frac{\log(2\kappa N)}{\log\frac{\kappa + 1}{\kappa - 1}}`, fails on `C_3` (`\kappa = 2, N = 3`)
even at `\theta = 0` (`t_*(0) = 3 > \frac{\log 12}{\log 3}`), and even with ceiling
`\lceil \log(2\kappa N) / \log((\kappa + 1) / (\kappa - 1)) \rceil = 3 < 4 = t_*(1)`
at `\theta = 1`, whereas the repaired ceiling bound
`\left\lceil \frac{\log(2\kappa N) + \theta}{\log\frac{\kappa + 1}{\kappa - 1}} \right\rceil`
holds (`3 \le 3` and `4 \le 4`). -/
theorem erratum_main_upper_bound_counterexample :
    (Real.log (2 * 2 * 3) / Real.log ((2 + 1 : ℝ) / (2 - 1)) <
        (convergenceTime (SimpleGraph.cycleGraph 3).toSerreGraph 0 : ℝ) ∧
      convergenceTime (SimpleGraph.cycleGraph 3).toSerreGraph 0 ≤
        Nat.ceil (convergenceUpperReal 2 3 0)) ∧
    (Nat.ceil (Real.log (2 * 2 * 3) / Real.log ((2 + 1 : ℝ) / (2 - 1))) <
        convergenceTime (SimpleGraph.cycleGraph 3).toSerreGraph 1 ∧
      convergenceTime (SimpleGraph.cycleGraph 3).toSerreGraph 1 ≤
        Nat.ceil (convergenceUpperReal 2 3 1)) := by
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog12_lt : Real.log (2 * 2 * 3) / Real.log ((2 + 1 : ℝ) / (2 - 1)) < 3 := by
    have hnorm : ((2 + 1 : ℝ) / (2 - 1)) = 3 := by norm_num
    have h12 : (2 * 2 * 3 : ℝ) < 3 ^ 3 := by norm_num
    have hlog : Real.log (2 * 2 * 3) < 3 * Real.log 3 := by
      simpa [Real.log_pow] using Real.log_lt_log (by norm_num) h12
    rw [hnorm, div_lt_iff₀ hlog3_pos]
    linarith
  have hceil_le : Nat.ceil (Real.log (2 * 2 * 3) / Real.log ((2 + 1 : ℝ) / (2 - 1))) ≤ 3 :=
    Nat.ceil_le.mpr hlog12_lt.le
  have ht0 : convergenceTime (SimpleGraph.cycleGraph 3).toSerreGraph 0 = 3 :=
    witness_cycle3_convergenceTime_zero
  have ht1 : convergenceTime (SimpleGraph.cycleGraph 3).toSerreGraph 1 = 4 :=
    witness_cycle3_convergenceTime_one
  have hceil0 := (main_theorem_ofSimpleGraph (SimpleGraph.cycleGraph 3)
    (fun _ ↦ SimpleGraph.cycleGraph_degree_three_le (n := 0))
    (SimpleGraph.connected_cycleGraph_add_one (n := 2)) le_rfl le_rfl).2
  have hceil1 := (main_theorem_ofSimpleGraph (SimpleGraph.cycleGraph 3)
    (fun _ ↦ SimpleGraph.cycleGraph_degree_three_le (n := 0))
    (SimpleGraph.connected_cycleGraph_add_one (n := 2)) le_rfl (by norm_num : (0 : ℝ) ≤ 1)).2
  simp only [Fintype.card_fin] at hceil0 hceil1
  refine ⟨⟨?_, hceil0⟩, ⟨?_, hceil1⟩⟩
  · rw [ht0]
    exact hlog12_lt
  · omega

/-- **Erratum 2 Counterexample** (`arXiv:2210.08420v1`, Section 4 line 348):
defining the shift matrix `S` by `(S)_{a,b} = 1` iff `t(b) = o(a)` fails on `C_3` (`\kappa = 2`):
for `a = (0 \to 1)`, `b = (2 \to 0)`, and `c = (1 \to 2)`, we have `t(b) = 0 = o(a)` yet
`b \ne \bar{a}`, so `(S)_{a,b} = 0 \ne 1` and the `t(b) = o(a)` matrix `S'` fails `(S')^2 = I_A`
(`a \ne c` yet `(S'^2)_{a,c} = 1`). -/
theorem erratum_shiftMatrix_entry_counterexample :
    let G := (SimpleGraph.cycleGraph 3).toSerreGraph
    let a : G.E := (⟨(0, 1), by decide⟩ : (SimpleGraph.cycleGraph 3).Dart)
    let b : G.E := (⟨(2, 0), by decide⟩ : (SimpleGraph.cycleGraph 3).Dart)
    let c : G.E := (⟨(1, 2), by decide⟩ : (SimpleGraph.cycleGraph 3).Dart)
    let S' : Matrix G.E G.E ℤ := Matrix.of fun x y ↦ if G.tgt y = G.src x then 1 else 0
    (G.tgt b = G.src a ∧ shiftMatrix G a b = 0 ∧ S' a b = 1) ∧
      (a ≠ c ∧ (S' * S') a c = 1) := by
  intro G a b c S'
  have h1 : G.tgt b = G.src a := by decide
  have hinv : G.rev a ≠ b := fun h ↦
    absurd (congrArg (fun d : (SimpleGraph.cycleGraph 3).Dart ↦ d.fst) h) (by decide)
  have h2 : shiftMatrix G a b = 0 := by
    simp [shiftMatrix_apply, hinv]
  have h3 : S' a b = 1 := by decide
  have hne : a ≠ c := fun h ↦
    absurd (congrArg (fun d : (SimpleGraph.cycleGraph 3).Dart ↦ d.fst) h) (by decide)
  have h4 : (S' * S') a c = 1 := by decide
  exact ⟨⟨h1, h2, h3⟩, ⟨hne, h4⟩⟩

/-- **Erratum 3 Counterexample** (`arXiv:2210.08420v1`, Section 5 Remark 1 line 408):
the complete graph `K_N` (`N \ge 3`, e.g. `N = 4`) is `(N - 1)`-regular, not
`N(N - 1) / 2`-regular (`3 \ne 6`). -/
theorem erratum_completeGraph_regularity_counterexample :
    (⊤ : SimpleGraph (Fin 4)).IsRegularOfDegree 3 ∧
      ¬ (⊤ : SimpleGraph (Fin 4)).IsRegularOfDegree (4 * 3 / 2) := by
  refine ⟨fun v ↦ by simp [SimpleGraph.degree, SimpleGraph.neighborFinset, Finset.card_compl],
    fun h ↦ ?_⟩
  have h0 := h 0
  simp [SimpleGraph.degree, SimpleGraph.neighborFinset, Finset.card_compl] at h0

end ErrataCounterexamples

end Papers.arxiv_2210_08420
