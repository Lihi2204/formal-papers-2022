module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eunou Lee, "Optimizing quantum circuit
   parameters via SDP", arXiv:2209.00789, https://arxiv.org/abs/2209.00789. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_00789.CircuitGates

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Finset.NoncommProd
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Edge Energy Formula, Repaired Lemma 6, and Sharpness Counterexample

This module formalizes Lemma 6 (`lem:energy_on_edge`) of Eunou Lee,
*"Optimizing quantum circuit parameters via SDP"* (`arXiv:2209.00789`,
`main.tex:455-478`, Appendix A.3 `main.tex:649-723`), together with a sharpness counterexample for
the unguarded hypothesis `θ_{ij} ≥ 0`:

* Exact edge-energy identity (`energy_on_edge_exact`, Appendix A.3, `main.tex:654-661`) for
  arbitrary `θ : Sym2 V → ℝ` when `z_i ≠ z_j`, expressed without dividing by `cos(2 θ_{ik})`.
* Sharp repaired Lemma 6 (`energy_on_edge_ge`): under `0 ≤ θ_e ≤ π / 4` for all edges `e ∈ E`
  (which holds automatically for Algorithm 1's parameters `θ_e = f(γ_e)`),
  `⟨φ(θ) | 4 H_{ij} | φ(θ)⟩ ≥ 1 + sin(2 θ_{ij}) (A_{ij} + B_{ij}) + A_{ij} B_{ij}` when `z_i ≠ z_j`,
  and `≥ 0` when `z_i = z_j`.
* Counterexample (`energy_on_edge_counterexample_without_upper_bound`): on the 4-vertex diamond
  graph (`Fin 4`), the literal statement with only `θ_e ≥ 0` fails (`0 < 1`).

## Main definitions

* `Papers.arxiv_2209_00789.edgeCosProd`: neighborhood cosine product `A_{ij}`.
* `Papers.arxiv_2209_00789.diamondGraph`: 4-vertex diamond graph witnessing the upper-bound
  requirement `θ_e ≤ π / 4` in Lemma 6.

## Main results

* `Papers.arxiv_2209_00789.energy_on_edge_exact`: exact energy formula for `z_i ≠ z_j`.
* `Papers.arxiv_2209_00789.energy_on_edge_ge`: repaired Lemma 6 (`0 ≤ θ_e ≤ π / 4`).
* `Papers.arxiv_2209_00789.energy_on_edge_counterexample_without_upper_bound`: counterexample
  showing `θ_e ≥ 0` alone is insufficient.
-/

public section

namespace Papers.arxiv_2209_00789

open Complex Matrix
open scoped InnerProductSpace

section EdgeEnergy

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Neighborhood cosine product `A_{ij} := ∏_{k ∈ N(i) \ {j}} cos(2 θ_{ik})`
(Lemma 6, `main.tex:469-470`). -/
noncomputable def edgeCosProd (G : SimpleGraph V) [DecidableRel G.Adj]
    (θ : Sym2 V → ℝ) (i j : V) : ℝ :=
  ∏ k ∈ (G.neighborFinset i).erase j, Real.cos (2 * θ s(i, k))

/-- Substitution rule for `edgeCosProd`: if `cos(2 θ_{ik}) = g k` for all `k ∈ N(i) \ {j}`,
then `A_{ij} = ∏_{k ∈ N(i) \ {j}} g k`. -/
theorem edgeCosProd_eq_prod_of_cos (G : SimpleGraph V) [DecidableRel G.Adj]
    (θ : Sym2 V → ℝ) (i j : V) (g : V → ℝ)
    (hg : ∀ k ∈ (G.neighborFinset i).erase j, Real.cos (2 * θ s(i, k)) = g k) :
    edgeCosProd G θ i j = ∏ k ∈ (G.neighborFinset i).erase j, g k := by
  unfold edgeCosProd
  exact Finset.prod_congr rfl hg

/-- At zero parameters `θ = 0`, every neighborhood cosine product equals `1`. -/
@[simp]
theorem edgeCosProd_zero (G : SimpleGraph V) [DecidableRel G.Adj] (i j : V) :
    edgeCosProd G (fun _ ↦ 0) i j = 1 := by
  unfold edgeCosProd
  simp

/-- Helper: an invertible involutive observable cannot both commute and anticommute with an
involutive edge generator. -/
private theorem not_comm_and_anticomm {A B : Matrix (V → Bool) (V → Bool) ℂ}
    (hA2 : A * A = 1) (hB2 : B * B = 1) (hcomm : B * A = A * B) (hanti : B * A = -(A * B))
    (z : V → Bool) : False := by
  have hzero : A * B = 0 := by
    have h2 : (2 : ℂ) • (A * B) = 0 := by
      rw [two_smul]
      exact add_eq_zero_iff_eq_neg.mpr (hcomm.symm.trans hanti)
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  have h10 : (1 : Matrix (V → Bool) (V → Bool) ℂ) = 0 := by
    calc (1 : Matrix (V → Bool) (V → Bool) ℂ)
        = A * (A * B) * B := by rw [← mul_assoc, hA2, one_mul, hB2]
      _ = 0 := by rw [hzero, Matrix.mul_zero, Matrix.zero_mul]
  have h10_entry := congrArg (fun M : Matrix _ _ ℂ ↦ M z z) h10
  simp at h10_entry

/-- Helper: a two-site Pauli pair `P_i P_j` (`i ≠ j`) cannot both commute and anticommute with
a graph edge generator `edgeGenSym2 z e` (`e ∈ G.edgeFinset`). -/
private theorem not_comm_and_anticomm_pauliPair_edge (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V → Bool) {i j : V} (hij : i ≠ j) (P : PauliType) {e : Sym2 V} (he : e ∈ G.edgeFinset)
    (hcomm : edgeGenSym2 z e * (pauliAt i P * pauliAt j P) =
      (pauliAt i P * pauliAt j P) * edgeGenSym2 z e)
    (hanti : edgeGenSym2 z e * (pauliAt i P * pauliAt j P) =
      -((pauliAt i P * pauliAt j P) * edgeGenSym2 z e)) : False := by
  have hQ2 : (pauliAt i P * pauliAt j P) * (pauliAt i P * pauliAt j P) = 1 := by
    rw [mul_assoc, ← mul_assoc (pauliAt j P), (pauliAt_commute_of_ne hij.symm P P).eq,
        mul_assoc, pauliAt_mul_self, mul_one, pauliAt_mul_self]
  have hG2 : edgeGenSym2 z e * edgeGenSym2 z e = 1 := by
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := G.ne_of_adj (G.mem_edgeFinset.mp he)
      rw [edgeGenSym2_mk z huv, edgeGen_mul_self z huv]
  exact not_comm_and_anticomm hQ2 hG2 hcomm hanti z

/-- Helper: characterize the set of edges in `G` whose generator anticommutes with `X_i X_j`
when `z_i = false, z_j = true` (`P(i) = Y, P(j) = X`). -/
private theorem filter_anti_XX (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V → Bool) {i j : V} (hij : i ≠ j) (hzi : z i = false) (hzj : z j = true) :
    let Q := pauliAt i .X * pauliAt j .X
    (∀ e ∈ G.edgeFinset,
      edgeGenSym2 z e * Q = Q * edgeGenSym2 z e ∨
      edgeGenSym2 z e * Q = -(Q * edgeGenSym2 z e)) ∧
    G.edgeFinset.filter (fun e ↦ edgeGenSym2 z e * Q = -(Q * edgeGenSym2 z e)) =
      (G.neighborFinset i).image (fun k ↦ s(i, k)) := by
  intro Q
  have hedge_rel : ∀ e ∈ G.edgeFinset,
      (i ∈ e → edgeGenSym2 z e * Q = -(Q * edgeGenSym2 z e)) ∧
      (i ∉ e → edgeGenSym2 z e * Q = Q * edgeGenSym2 z e) := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := G.ne_of_adj (G.mem_edgeFinset.mp he)
      rw [edgeGenSym2_mk z huv]
      exact edgeGen_rel_XX z hij huv hzi hzj
  refine ⟨fun e he ↦ ?_, ?_⟩
  · by_cases hi : i ∈ e
    · exact Or.inr ((hedge_rel e he).1 hi)
    · exact Or.inl ((hedge_rel e he).2 hi)
  · ext e
    simp only [Finset.mem_filter, Finset.mem_image, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨he, hanti⟩
      by_cases hi : i ∈ e
      · induction e using Sym2.ind with
        | _ u v =>
          have hadj : G.Adj u v := G.mem_edgeFinset.mp he
          rcases Sym2.mem_iff.mp hi with rfl | rfl
          · exact ⟨v, hadj, rfl⟩
          · exact ⟨u, hadj.symm, Sym2.eq_swap⟩
      · exact False.elim
          (not_comm_and_anticomm_pauliPair_edge G z hij .X he ((hedge_rel e he).2 hi) hanti)
    · rintro ⟨k, hadj, rfl⟩
      have he : s(i, k) ∈ G.edgeFinset := G.mem_edgeFinset.mpr hadj
      exact ⟨he, (hedge_rel s(i, k) he).1 (by simp)⟩

/-- Helper: `⟨φ(θ) | X_i X_j | φ(θ)⟩ = -sin(2 θ_{ij}) * A_{ij}` when `z_i = 0, z_j = 1`
(`main.tex:668-680`). -/
private theorem expect_XX_of_zero_one (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V → Bool) (θ : Sym2 V → ℝ) {i j : V} (hadj : G.Adj i j)
    (hzi : z i = false) (hzj : z j = true) :
    ⟪circuitState G z θ,
      Matrix.toEuclideanLin (pauliAt i .X * pauliAt j .X) (circuitState G z θ)⟫_ℂ =
      ((-Real.sin (2 * θ s(i, j)) * edgeCosProd G θ i j : ℝ) : ℂ) := by
  have hij : i ≠ j := G.ne_of_adj hadj
  set Q := pauliAt i .X * pauliAt j .X
  obtain ⟨hdich, hfilt⟩ := filter_anti_XX G z hij hzi hzj
  rw [inner_circuitState_toEuclideanLin,
      prodEdgeGates_conjugate z θ G.edgeFinset Q
        (fun e he ↦ G.not_isDiag_of_mem_edgeFinset he) hdich,
      hfilt]
  have hj_mem : j ∈ G.neighborFinset i := (G.mem_neighborFinset i j).mpr hadj
  have hsplit : G.neighborFinset i = insert j ((G.neighborFinset i).erase j) :=
    (Finset.insert_erase hj_mem).symm
  have hnot : s(i, j) ∉ ((G.neighborFinset i).erase j).image (fun k ↦ s(i, k)) := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨k, hk, heq⟩
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    have hki : k ≠ i :=
      (G.ne_of_adj ((G.mem_neighborFinset i k).mp (Finset.mem_erase.mp hk).2)).symm
    rcases Sym2.eq_iff.mp heq with ⟨_, hkj'⟩ | ⟨_, hki'⟩
    · exact hkj hkj'
    · exact hki hki'
  rw [hsplit, Finset.image_insert, prodEdgeGates_insert z (fun e ↦ -2 * θ e) hnot,
      ← (prodEdgeGates_commute_gate z (fun e ↦ -2 * θ e) _ (-2 * θ s(i, j)) s(i, j)).eq,
      mul_assoc]
  have hi_not : i ∉ (G.neighborFinset i).erase j := fun h ↦
    G.loopless.irrefl i ((G.mem_neighborFinset i i).mp (Finset.mem_erase.mp h).2)
  have hpres : ∀ k ∈ (G.neighborFinset i).erase j,
      PreservesSite k (edgeGateSym2 z (-2 * θ s(i, j)) s(i, j) * Q) := fun k hk ↦ by
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    have hki : k ≠ i :=
      (G.ne_of_adj ((G.mem_neighborFinset i k).mp (Finset.mem_erase.mp hk).2)).symm
    refine preservesSite_mul (preservesSite_edgeGateSym2 z _ (by simp [hki, hkj])) ?_
    exact preservesSite_mul (preservesSite_pauliAt_of_ne hki .X)
      (preservesSite_pauliAt_of_ne hkj .X)
  rw [prodEdgeGates_star_mul_apply_diag z (fun e ↦ -2 * θ e) i ((G.neighborFinset i).erase j)
        hi_not hpres]
  have hcos_neg :
      ∏ k ∈ (G.neighborFinset i).erase j, (Real.cos (-2 * θ s(i, k)) : ℂ) =
        (edgeCosProd G θ i j : ℂ) := by
    unfold edgeCosProd
    rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [show -2 * θ s(i, k) = -(2 * θ s(i, k)) by ring, Real.cos_neg]
  rw [hcos_neg]
  have hcore : (edgeGateSym2 z (-2 * θ s(i, j)) s(i, j) * Q) z z =
      (-Real.sin (2 * θ s(i, j)) : ℂ) := by
    have hnd : ¬ (s(i, j) : Sym2 V).IsDiag := by simpa [Sym2.mk_isDiag_iff] using hij
    rw [edgeGateSym2_eq_cos_add_I_sin z (-2 * θ s(i, j)) hnd, edgeGenSym2_mk z hij,
        Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul,
        Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
    have hQzz : Q z z = 0 := by
      dsimp [Q]
      rw [pauliAt_mul_pauliAt_of_ne hij, pauliStringOp_apply]
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp
    have hGQ : edgeGen z i j * Q = (-Complex.I) • pauliAt i .Z :=
      edgeGen_mul_XX z hij hzi hzj
    have hZzz : pauliAt i .Z z z = 1 := by
      rw [pauliAt_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      have hrest :
          ∏ k ∈ Finset.univ.erase i,
            Function.update (fun _ : V ↦ (1 : Matrix Bool Bool ℂ)) i (pauliMatrix .Z) k (z k)
              (z k) = 1 := by
        refine Finset.prod_eq_one fun k hk ↦ ?_
        have hki : k ≠ i := (Finset.mem_erase.mp hk).1
        simp [hki]
      rw [hrest, mul_one]
      simp [hzi]
    rw [hQzz, mul_zero, zero_add, hGQ, Matrix.smul_apply, smul_eq_mul, hZzz, mul_one,
        show -2 * θ s(i, j) = -(2 * θ s(i, j)) by ring, Real.sin_neg, Complex.ofReal_neg]
    ring_nf
    simp [Complex.I_sq]
  rw [hcore]
  push_cast
  ring

/-- Helper: characterize the anticommuting edges for `Y_i Y_j` when `z_i = false, z_j = true`. -/
private theorem filter_anti_YY (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V → Bool) {i j : V} (hij : i ≠ j) (hzi : z i = false) (hzj : z j = true) :
    let Q := pauliAt i .Y * pauliAt j .Y
    (∀ e ∈ G.edgeFinset,
      edgeGenSym2 z e * Q = Q * edgeGenSym2 z e ∨
      edgeGenSym2 z e * Q = -(Q * edgeGenSym2 z e)) ∧
    G.edgeFinset.filter (fun e ↦ edgeGenSym2 z e * Q = -(Q * edgeGenSym2 z e)) =
      (G.neighborFinset j).image (fun k ↦ s(j, k)) := by
  intro Q
  have hedge_rel : ∀ e ∈ G.edgeFinset,
      (j ∈ e → edgeGenSym2 z e * Q = -(Q * edgeGenSym2 z e)) ∧
      (j ∉ e → edgeGenSym2 z e * Q = Q * edgeGenSym2 z e) := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := G.ne_of_adj (G.mem_edgeFinset.mp he)
      rw [edgeGenSym2_mk z huv]
      exact edgeGen_rel_YY z hij huv hzi hzj
  refine ⟨fun e he ↦ ?_, ?_⟩
  · by_cases hj : j ∈ e
    · exact Or.inr ((hedge_rel e he).1 hj)
    · exact Or.inl ((hedge_rel e he).2 hj)
  · ext e
    simp only [Finset.mem_filter, Finset.mem_image, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨he, hanti⟩
      by_cases hj : j ∈ e
      · induction e using Sym2.ind with
        | _ u v =>
          have hadj : G.Adj u v := G.mem_edgeFinset.mp he
          rcases Sym2.mem_iff.mp hj with rfl | rfl
          · exact ⟨v, hadj, rfl⟩
          · exact ⟨u, hadj.symm, Sym2.eq_swap⟩
      · exact False.elim
          (not_comm_and_anticomm_pauliPair_edge G z hij .Y he ((hedge_rel e he).2 hj) hanti)
    · rintro ⟨k, hadj, rfl⟩
      have he : s(j, k) ∈ G.edgeFinset := G.mem_edgeFinset.mpr hadj
      exact ⟨he, (hedge_rel s(j, k) he).1 (by simp)⟩

/-- Helper: `⟨φ(θ) | Y_i Y_j | φ(θ)⟩ = -sin(2 θ_{ij}) * B_{ij}` when `z_i = 0, z_j = 1`
(`main.tex:685`). -/
private theorem expect_YY_of_zero_one (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V → Bool) (θ : Sym2 V → ℝ) {i j : V} (hadj : G.Adj i j)
    (hzi : z i = false) (hzj : z j = true) :
    ⟪circuitState G z θ,
      Matrix.toEuclideanLin (pauliAt i .Y * pauliAt j .Y) (circuitState G z θ)⟫_ℂ =
      ((-Real.sin (2 * θ s(i, j)) * edgeCosProd G θ j i : ℝ) : ℂ) := by
  have hij : i ≠ j := G.ne_of_adj hadj
  set Q := pauliAt i .Y * pauliAt j .Y
  obtain ⟨hdich, hfilt⟩ := filter_anti_YY G z hij hzi hzj
  rw [inner_circuitState_toEuclideanLin,
      prodEdgeGates_conjugate z θ G.edgeFinset Q
        (fun e he ↦ G.not_isDiag_of_mem_edgeFinset he) hdich,
      hfilt]
  have hi_mem : i ∈ G.neighborFinset j := (G.mem_neighborFinset j i).mpr hadj.symm
  have hsplit : G.neighborFinset j = insert i ((G.neighborFinset j).erase i) :=
    (Finset.insert_erase hi_mem).symm
  have hnot : s(j, i) ∉ ((G.neighborFinset j).erase i).image (fun k ↦ s(j, k)) := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨k, hk, heq⟩
    have hki : k ≠ i := (Finset.mem_erase.mp hk).1
    have hkj : k ≠ j :=
      (G.ne_of_adj ((G.mem_neighborFinset j k).mp (Finset.mem_erase.mp hk).2)).symm
    rcases Sym2.eq_iff.mp heq with ⟨_, hki'⟩ | ⟨_, hkj'⟩
    · exact hki hki'
    · exact hkj hkj'
  rw [hsplit, Finset.image_insert, prodEdgeGates_insert z (fun e ↦ -2 * θ e) hnot,
      ← (prodEdgeGates_commute_gate z (fun e ↦ -2 * θ e) _ (-2 * θ s(j, i)) s(j, i)).eq,
      mul_assoc]
  have hj_not : j ∉ (G.neighborFinset j).erase i := fun h ↦
    G.loopless.irrefl j ((G.mem_neighborFinset j j).mp (Finset.mem_erase.mp h).2)
  have hpres : ∀ k ∈ (G.neighborFinset j).erase i,
      PreservesSite k (edgeGateSym2 z (-2 * θ s(j, i)) s(j, i) * Q) := fun k hk ↦ by
    have hki : k ≠ i := (Finset.mem_erase.mp hk).1
    have hkj : k ≠ j :=
      (G.ne_of_adj ((G.mem_neighborFinset j k).mp (Finset.mem_erase.mp hk).2)).symm
    refine preservesSite_mul (preservesSite_edgeGateSym2 z _ (by simp [hkj, hki])) ?_
    exact preservesSite_mul (preservesSite_pauliAt_of_ne hki .Y)
      (preservesSite_pauliAt_of_ne hkj .Y)
  rw [prodEdgeGates_star_mul_apply_diag z (fun e ↦ -2 * θ e) j ((G.neighborFinset j).erase i)
        hj_not hpres]
  have hcos_neg :
      ∏ k ∈ (G.neighborFinset j).erase i, (Real.cos (-2 * θ s(j, k)) : ℂ) =
        (edgeCosProd G θ j i : ℂ) := by
    unfold edgeCosProd
    rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [show -2 * θ s(j, k) = -(2 * θ s(j, k)) by ring, Real.cos_neg]
  rw [hcos_neg]
  have hcore : (edgeGateSym2 z (-2 * θ s(j, i)) s(j, i) * Q) z z =
      (-Real.sin (2 * θ s(i, j)) : ℂ) := by
    have hnd : ¬ (s(j, i) : Sym2 V).IsDiag := by simpa [Sym2.mk_isDiag_iff] using hij.symm
    rw [edgeGateSym2_eq_cos_add_I_sin z (-2 * θ s(j, i)) hnd, edgeGenSym2_mk z hij.symm,
        edgeGen_symm z hij.symm, show (s(j, i) : Sym2 V) = s(i, j) from Sym2.eq_swap,
        Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul,
        Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
    have hQzz : Q z z = 0 := by
      dsimp [Q]
      rw [pauliAt_mul_pauliAt_of_ne hij, pauliStringOp_apply]
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp
    have hGQ : edgeGen z i j * Q = Complex.I • pauliAt j .Z :=
      edgeGen_mul_YY z hij hzi hzj
    have hZzz : pauliAt j .Z z z = -1 := by
      rw [pauliAt_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
      have hrest :
          ∏ k ∈ Finset.univ.erase j,
            Function.update (fun _ : V ↦ (1 : Matrix Bool Bool ℂ)) j (pauliMatrix .Z) k (z k)
              (z k) = 1 := by
        refine Finset.prod_eq_one fun k hk ↦ ?_
        have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
        simp [hkj]
      rw [hrest, mul_one]
      simp [hzj]
    rw [hQzz, mul_zero, zero_add, hGQ, Matrix.smul_apply, smul_eq_mul, hZzz, mul_neg_one,
        show -2 * θ s(i, j) = -(2 * θ s(i, j)) by ring, Real.sin_neg, Complex.ofReal_neg]
    ring_nf
    simp [Complex.I_sq]
  rw [hcore]
  push_cast
  ring

/-- Helper: characterize the anticommuting edges for `Z_i Z_j`. -/
private theorem filter_anti_ZZ (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V → Bool) {i j : V} (hij : i ≠ j) :
    let Q := pauliAt i .Z * pauliAt j .Z
    (∀ e ∈ G.edgeFinset,
      edgeGenSym2 z e * Q = Q * edgeGenSym2 z e ∨
      edgeGenSym2 z e * Q = -(Q * edgeGenSym2 z e)) ∧
    G.edgeFinset.filter (fun e ↦ edgeGenSym2 z e * Q = -(Q * edgeGenSym2 z e)) =
      ((G.neighborFinset i).erase j).image (fun k ↦ s(i, k)) ∪
      ((G.neighborFinset j).erase i).image (fun k ↦ s(j, k)) := by
  intro Q
  have hedge_rel : ∀ e ∈ G.edgeFinset,
      (((i ∈ e ∧ j ∉ e) ∨ (j ∈ e ∧ i ∉ e)) → edgeGenSym2 z e * Q = -(Q * edgeGenSym2 z e)) ∧
      (¬ ((i ∈ e ∧ j ∉ e) ∨ (j ∈ e ∧ i ∉ e)) → edgeGenSym2 z e * Q = Q * edgeGenSym2 z e) := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := G.ne_of_adj (G.mem_edgeFinset.mp he)
      rw [edgeGenSym2_mk z huv]
      exact edgeGen_rel_ZZ z hij huv
  refine ⟨fun e he ↦ ?_, ?_⟩
  · by_cases hxor : (i ∈ e ∧ j ∉ e) ∨ (j ∈ e ∧ i ∉ e)
    · exact Or.inr ((hedge_rel e he).1 hxor)
    · exact Or.inl ((hedge_rel e he).2 hxor)
  · ext e
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_erase,
      SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨he, hanti⟩
      by_cases hxor : (i ∈ e ∧ j ∉ e) ∨ (j ∈ e ∧ i ∉ e)
      · induction e using Sym2.ind with
        | _ u v =>
          have hadj : G.Adj u v := G.mem_edgeFinset.mp he
          rcases hxor with ⟨himem, hjnot⟩ | ⟨hjmem, hinot⟩
          · left
            rcases Sym2.mem_iff.mp himem with rfl | rfl
            · exact ⟨v, ⟨fun h ↦ hjnot (by simp [h]), hadj⟩, rfl⟩
            · exact ⟨u, ⟨fun h ↦ hjnot (by simp [h]), hadj.symm⟩, Sym2.eq_swap⟩
          · right
            rcases Sym2.mem_iff.mp hjmem with rfl | rfl
            · exact ⟨v, ⟨fun h ↦ hinot (by simp [h]), hadj⟩, rfl⟩
            · exact ⟨u, ⟨fun h ↦ hinot (by simp [h]), hadj.symm⟩, Sym2.eq_swap⟩
      · exact False.elim
          (not_comm_and_anticomm_pauliPair_edge G z hij .Z he ((hedge_rel e he).2 hxor) hanti)
    · rintro (⟨k, ⟨hkj, hadj⟩, rfl⟩ | ⟨k, ⟨hki, hadj⟩, rfl⟩)
      · have he : s(i, k) ∈ G.edgeFinset := G.mem_edgeFinset.mpr hadj
        exact ⟨he, (hedge_rel s(i, k) he).1 (Or.inl ⟨by simp, by simp [hij.symm, hkj.symm]⟩)⟩
      · have he : s(j, k) ∈ G.edgeFinset := G.mem_edgeFinset.mpr hadj
        exact ⟨he, (hedge_rel s(j, k) he).1 (Or.inr ⟨by simp, by simp [hij, hki.symm]⟩)⟩

/-- Helper: commuting product `∏_{k ∈ S} (a_k • 1 + b_k • G)`. -/
private noncomputable def prodLinearInv {W : Type*} {α : Type*} [Fintype α] [DecidableEq α]
    (G : Matrix α α ℂ) (S : Finset W) (a b : W → ℂ) : Matrix α α ℂ :=
  S.noncommProd (fun k ↦ a k • (1 : Matrix α α ℂ) + b k • G) fun _ _ _ _ _ ↦
    commute_linear_comb (Commute.refl G) _ _ _ _

private theorem prodLinearInv_empty {W : Type*} {α : Type*} [Fintype α] [DecidableEq α]
    (G : Matrix α α ℂ) (a b : W → ℂ) :
    prodLinearInv G (∅ : Finset W) a b = 1 :=
  Finset.noncommProd_empty _ _

private theorem prodLinearInv_insert {W : Type*} [DecidableEq W] {α : Type*} [Fintype α]
    [DecidableEq α] (G : Matrix α α ℂ) (a b : W → ℂ) {x : W} {s : Finset W} (hx : x ∉ s) :
    prodLinearInv G (insert x s) a b = (a x • 1 + b x • G) * prodLinearInv G s a b :=
  Finset.noncommProd_insert_of_notMem s x _ _ hx

private theorem prodLinearInv_commute {W : Type*} {α : Type*} [Fintype α]
    [DecidableEq α] (G : Matrix α α ℂ) (s : Finset W) (a b : W → ℂ) (c d : ℂ) :
    Commute (c • (1 : Matrix α α ℂ) + d • G) (prodLinearInv G s a b) := by
  classical
  induction s using Finset.induction with
  | empty => rw [prodLinearInv_empty]; exact Commute.one_right _
  | insert x s' hx ih =>
    rw [prodLinearInv_insert G a b hx]
    exact (commute_linear_comb (Commute.refl G) c d (a x) (b x)).mul_right ih

/-- Helper: product of `a_k • 1 + b_k • G` for a single involution `G` (`G * G = 1`) splits into
even-cardinality and odd-cardinality subset sums. -/
private theorem prod_linear_involution {W : Type*} [DecidableEq W] {α : Type*} [Fintype α]
    [DecidableEq α] {G : Matrix α α ℂ} (hG : G * G = 1) (S : Finset W) (a b : W → ℂ) :
    prodLinearInv G S a b =
      (∑ T ∈ S.powerset.filter (fun T ↦ Even T.card),
        (∏ k ∈ T, b k) * (∏ k ∈ S \ T, a k)) • (1 : Matrix α α ℂ) +
      (∑ T ∈ S.powerset.filter (fun T ↦ Odd T.card),
        (∏ k ∈ T, b k) * (∏ k ∈ S \ T, a k)) • G := by
  induction S using Finset.induction with
  | empty =>
    rw [prodLinearInv_empty]
    simp [Finset.powerset_empty, Finset.filter_singleton]
  | insert x s hx ih =>
    rw [prodLinearInv_insert G a b hx, ih]
    set E := ∑ T ∈ s.powerset.filter (fun T ↦ Even T.card), (∏ k ∈ T, b k) * (∏ k ∈ s \ T, a k)
    set O := ∑ T ∈ s.powerset.filter (fun T ↦ Odd T.card), (∏ k ∈ T, b k) * (∏ k ∈ s \ T, a k)
    have hmul :
        (a x • (1 : Matrix α α ℂ) + b x • G) * (E • 1 + O • G) =
          (a x * E + b x * O) • 1 + (a x * O + b x * E) • G := by
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        mul_one, one_mul, hG]
      ext p q
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hmul]
    have hpow : (insert x s).powerset = s.powerset ∪ s.powerset.image (insert x) :=
      Finset.powerset_insert s x
    have hdisj_pow : Disjoint s.powerset (s.powerset.image (insert x)) := by
      rw [Finset.disjoint_left]
      intro T hT1 hT2
      rcases Finset.mem_image.mp hT2 with ⟨U, -, rfl⟩
      exact hx (Finset.mem_powerset.mp hT1 (Finset.mem_insert_self x U))
    have hEven :
        ∑ T ∈ (insert x s).powerset.filter (fun T ↦ Even T.card),
          (∏ k ∈ T, b k) * (∏ k ∈ insert x s \ T, a k) = a x * E + b x * O := by
      rw [hpow, Finset.filter_union,
          Finset.sum_union (Finset.disjoint_filter_filter hdisj_pow)]
      congr 1
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun T hT ↦ ?_
        have hTs : T ⊆ s := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
        have hxT : x ∉ T := fun h ↦ hx (hTs h)
        have hsdiff : insert x s \ T = insert x (s \ T) := Finset.insert_sdiff_of_notMem s hxT
        rw [hsdiff, Finset.prod_insert (by simp [hx])]
        ring
      · have hfilt_img :
            (s.powerset.image (insert x)).filter (fun T ↦ Even T.card) =
              (s.powerset.filter (fun U ↦ Odd U.card)).image (insert x) := by
          ext T
          simp only [Finset.mem_filter, Finset.mem_image]
          constructor
          · rintro ⟨⟨U, hU, rfl⟩, hEv⟩
            have hxU : x ∉ U := fun h ↦ hx (Finset.mem_powerset.mp hU h)
            refine ⟨U, ⟨hU, ?_⟩, rfl⟩
            rw [Finset.card_insert_of_notMem hxU, Nat.even_add_one, Nat.not_even_iff_odd] at hEv
            exact hEv
          · rintro ⟨U, ⟨hU, hOdd⟩, rfl⟩
            have hxU : x ∉ U := fun h ↦ hx (Finset.mem_powerset.mp hU h)
            refine ⟨⟨U, hU, rfl⟩, ?_⟩
            rw [Finset.card_insert_of_notMem hxU, Nat.even_add_one, Nat.not_even_iff_odd]
            exact hOdd
        rw [hfilt_img, Finset.sum_image, Finset.mul_sum]
        · refine Finset.sum_congr rfl fun U hU ↦ ?_
          have hUs : U ⊆ s := Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1
          have hxU : x ∉ U := fun h ↦ hx (hUs h)
          have hsdiff : insert x s \ insert x U = s \ U := by
            ext y; simp only [Finset.mem_sdiff, Finset.mem_insert]; constructor
            · rintro ⟨rfl | hy, hnot⟩
              · exact absurd (Or.inl rfl) hnot
              · exact ⟨hy, fun h ↦ hnot (Or.inr h)⟩
            · rintro ⟨hy, hnot⟩
              exact ⟨Or.inr hy, fun h ↦ h.elim (fun h' ↦ hx (h' ▸ hy)) hnot⟩
          rw [hsdiff, Finset.prod_insert hxU]
          ring
        · intro U₁ hU₁ U₂ hU₂ heq
          have hx1 : x ∉ U₁ := fun h ↦ hx (Finset.mem_powerset.mp (Finset.mem_filter.mp hU₁).1 h)
          have hx2 : x ∉ U₂ := fun h ↦ hx (Finset.mem_powerset.mp (Finset.mem_filter.mp hU₂).1 h)
          have h1 := congrArg (fun A ↦ Finset.erase A x) heq
          simpa [Finset.erase_insert hx1, Finset.erase_insert hx2] using h1
    have hOdd :
        ∑ T ∈ (insert x s).powerset.filter (fun T ↦ Odd T.card),
          (∏ k ∈ T, b k) * (∏ k ∈ insert x s \ T, a k) = a x * O + b x * E := by
      rw [hpow, Finset.filter_union,
          Finset.sum_union (Finset.disjoint_filter_filter hdisj_pow)]
      congr 1
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun T hT ↦ ?_
        have hTs : T ⊆ s := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
        have hxT : x ∉ T := fun h ↦ hx (hTs h)
        have hsdiff : insert x s \ T = insert x (s \ T) := Finset.insert_sdiff_of_notMem s hxT
        rw [hsdiff, Finset.prod_insert (by simp [hx])]
        ring
      · have hfilt_img :
            (s.powerset.image (insert x)).filter (fun T ↦ Odd T.card) =
              (s.powerset.filter (fun U ↦ Even U.card)).image (insert x) := by
          ext T
          simp only [Finset.mem_filter, Finset.mem_image]
          constructor
          · rintro ⟨⟨U, hU, rfl⟩, hOd⟩
            have hxU : x ∉ U := fun h ↦ hx (Finset.mem_powerset.mp hU h)
            refine ⟨U, ⟨hU, ?_⟩, rfl⟩
            rw [Finset.card_insert_of_notMem hxU, Nat.odd_add_one, Nat.not_odd_iff_even] at hOd
            exact hOd
          · rintro ⟨U, ⟨hU, hEv⟩, rfl⟩
            have hxU : x ∉ U := fun h ↦ hx (Finset.mem_powerset.mp hU h)
            refine ⟨⟨U, hU, rfl⟩, ?_⟩
            rw [Finset.card_insert_of_notMem hxU, Nat.odd_add_one, Nat.not_odd_iff_even]
            exact hEv
        rw [hfilt_img, Finset.sum_image, Finset.mul_sum]
        · refine Finset.sum_congr rfl fun U hU ↦ ?_
          have hUs : U ⊆ s := Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1
          have hxU : x ∉ U := fun h ↦ hx (hUs h)
          have hsdiff : insert x s \ insert x U = s \ U := by
            ext y; simp only [Finset.mem_sdiff, Finset.mem_insert]; constructor
            · rintro ⟨rfl | hy, hnot⟩
              · exact absurd (Or.inl rfl) hnot
              · exact ⟨hy, fun h ↦ hnot (Or.inr h)⟩
            · rintro ⟨hy, hnot⟩
              exact ⟨Or.inr hy, fun h ↦ h.elim (fun h' ↦ hx (h' ▸ hy)) hnot⟩
          rw [hsdiff, Finset.prod_insert hxU]
          ring
        · intro U₁ hU₁ U₂ hU₂ heq
          have hx1 : x ∉ U₁ := fun h ↦ hx (Finset.mem_powerset.mp (Finset.mem_filter.mp hU₁).1 h)
          have hx2 : x ∉ U₂ := fun h ↦ hx (Finset.mem_powerset.mp (Finset.mem_filter.mp hU₂).1 h)
          have h1 := congrArg (fun A ↦ Finset.erase A x) heq
          simpa [Finset.erase_insert hx1, Finset.erase_insert hx2] using h1
    rw [hEven, hOdd]

/-- Helper: site peeling of paired common-neighbor gates
`exp(-2i θ_{ik} P_i P_k) * exp(-2i θ_{kj} P_k P_j)` over `k ∈ Δ`, reducing on diagonal `(z, z)`
to the product of `cos(2θ_{ik}) cos(2θ_{kj}) • 1 - sin(2θ_{ik}) sin(2θ_{kj}) • P_i P_j`. -/
private theorem prod_common_neighbors_diag (z : V → Bool) (θ : Sym2 V → ℝ)
    {i j : V} (hij : i ≠ j) (Δ : Finset V) (hi : i ∉ Δ) (hj : j ∉ Δ)
    {M : Matrix (V → Bool) (V → Bool) ℂ} (hM : ∀ k ∈ Δ, PreservesSite k M) :
    (prodEdgeGates z (fun e ↦ -2 * θ e) (Δ.image (fun k ↦ s(i, k))) *
      prodEdgeGates z (fun e ↦ -2 * θ e) (Δ.image (fun k ↦ s(j, k))) * M) z z =
    (prodLinearInv (edgeGen z i j) Δ
      (fun k ↦ ((Real.cos (2 * θ s(i, k)) * Real.cos (2 * θ s(j, k)) : ℝ) : ℂ))
      (fun k ↦ ((-Real.sin (2 * θ s(i, k)) * Real.sin (2 * θ s(j, k)) : ℝ) : ℂ)) * M) z z := by
  induction Δ using Finset.induction generalizing M with
  | empty => simp [prodEdgeGates_empty, prodLinearInv_empty]
  | insert k s hk ih =>
    have hki : i ≠ k := fun h ↦ hi (h ▸ Finset.mem_insert_self k s)
    have hkj : j ≠ k := fun h ↦ hj (h ▸ Finset.mem_insert_self k s)
    have his : i ∉ s := fun h ↦ hi (Finset.mem_insert_of_mem h)
    have hjs : j ∉ s := fun h ↦ hj (Finset.mem_insert_of_mem h)
    have hnot_i : s(i, k) ∉ s.image (fun m ↦ s(i, m)) := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨m, hm, heq⟩
      rcases Sym2.eq_iff.mp heq with ⟨_, hmk⟩ | ⟨_, hmi⟩
      · exact hk (hmk ▸ hm)
      · exact his (hmi ▸ hm)
    have hnot_j : s(j, k) ∉ s.image (fun m ↦ s(j, m)) := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨m, hm, heq⟩
      rcases Sym2.eq_iff.mp heq with ⟨_, hmk⟩ | ⟨_, hmj⟩
      · exact hk (hmk ▸ hm)
      · exact hjs (hmj ▸ hm)
    set F_k : Matrix (V → Bool) (V → Bool) ℂ :=
      ((Real.cos (2 * θ s(i, k)) * Real.cos (2 * θ s(j, k)) : ℝ) : ℂ) • 1 +
      ((-Real.sin (2 * θ s(i, k)) * Real.sin (2 * θ s(j, k)) : ℝ) : ℂ) • edgeGen z i j
    have hpair_exp :
        edgeGateSym2 z (-2 * θ s(i, k)) s(i, k) * edgeGateSym2 z (-2 * θ s(j, k)) s(j, k) =
          F_k +
          ((-Complex.I * (Real.cos (2 * θ s(i, k)) * Real.sin (2 * θ s(j, k)) : ℂ)) •
              edgeGen z j k +
           (-Complex.I * (Real.sin (2 * θ s(i, k)) * Real.cos (2 * θ s(j, k)) : ℂ)) •
              edgeGen z i k) := by
      have hndi : ¬ (s(i, k) : Sym2 V).IsDiag := by simpa [Sym2.mk_isDiag_iff] using hki
      have hndj : ¬ (s(j, k) : Sym2 V).IsDiag := by simpa [Sym2.mk_isDiag_iff] using hkj
      rw [edgeGateSym2_eq_cos_add_I_sin z (-2 * θ s(i, k)) hndi,
          edgeGateSym2_eq_cos_add_I_sin z (-2 * θ s(j, k)) hndj,
          edgeGenSym2_mk z hki, edgeGenSym2_mk z hkj,
          show -2 * θ s(i, k) = -(2 * θ s(i, k)) by ring,
          show -2 * θ s(j, k) = -(2 * θ s(j, k)) by ring,
          Real.cos_neg, Real.cos_neg, Real.sin_neg, Real.sin_neg]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        mul_one, one_mul, edgeGen_mul_edgeGen_common z hkj]
      ext x y
      simp only [F_k, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_neg,
        Complex.ofReal_mul]
      ring_nf
      simp only [Complex.I_sq]
      ring
    rw [Finset.image_insert, Finset.image_insert,
        prodEdgeGates_insert z (fun e ↦ -2 * θ e) hnot_i,
        prodEdgeGates_insert z (fun e ↦ -2 * θ e) hnot_j]
    set P_i := prodEdgeGates z (fun e ↦ -2 * θ e) (s.image fun m ↦ s(i, m))
    set P_j := prodEdgeGates z (fun e ↦ -2 * θ e) (s.image fun m ↦ s(j, m))
    have hreord :
        edgeGateSym2 z (-2 * θ s(i, k)) s(i, k) * P_i *
            (edgeGateSym2 z (-2 * θ s(j, k)) s(j, k) * P_j) * M =
        (edgeGateSym2 z (-2 * θ s(i, k)) s(i, k) * edgeGateSym2 z (-2 * θ s(j, k)) s(j, k)) *
            (P_i * P_j * M) := by
      have hc := (prodEdgeGates_commute_gate z (fun e ↦ -2 * θ e)
        (s.image fun m ↦ s(i, m)) (-2 * θ s(j, k)) s(j, k)).eq
      calc edgeGateSym2 z (-2 * θ s(i, k)) s(i, k) * P_i *
              (edgeGateSym2 z (-2 * θ s(j, k)) s(j, k) * P_j) * M
          = edgeGateSym2 z (-2 * θ s(i, k)) s(i, k) *
              (P_i * edgeGateSym2 z (-2 * θ s(j, k)) s(j, k)) * P_j * M := by simp [mul_assoc]
        _ = edgeGateSym2 z (-2 * θ s(i, k)) s(i, k) *
              (edgeGateSym2 z (-2 * θ s(j, k)) s(j, k) * P_i) * P_j * M := by rw [hc]
        _ = (edgeGateSym2 z (-2 * θ s(i, k)) s(i, k) * edgeGateSym2 z (-2 * θ s(j, k)) s(j, k)) *
              (P_i * P_j * M) := by simp [mul_assoc]
    have hpres_rest_k : PreservesSite k (P_i * P_j * M) := by
      refine preservesSite_mul (preservesSite_mul ?_ ?_) (hM k (Finset.mem_insert_self k s))
      · refine preservesSite_prodEdgeGates z _ _ fun e he ↦ ?_
        rcases Finset.mem_image.mp he with ⟨m, hm, rfl⟩
        simp only [Sym2.mem_iff, not_or]
        exact ⟨hki.symm, fun h ↦ hk (h ▸ hm)⟩
      · refine preservesSite_prodEdgeGates z _ _ fun e he ↦ ?_
        rcases Finset.mem_image.mp he with ⟨m, hm, rfl⟩
        simp only [Sym2.mem_iff, not_or]
        exact ⟨hkj.symm, fun h ↦ hk (h ▸ hm)⟩
    have hdrop :
        ((F_k +
          ((-Complex.I * (Real.cos (2 * θ s(i, k)) * Real.sin (2 * θ s(j, k)) : ℂ)) •
              edgeGen z j k +
           (-Complex.I * (Real.sin (2 * θ s(i, k)) * Real.cos (2 * θ s(j, k)) : ℂ)) •
              edgeGen z i k)) * (P_i * P_j * M)) z z =
        (F_k * (P_i * P_j * M)) z z := by
      set C_k : Matrix (V → Bool) (V → Bool) ℂ :=
        (-Complex.I * (Real.cos (2 * θ s(i, k)) * Real.sin (2 * θ s(j, k)) : ℂ)) •
          edgeGen z j k +
        (-Complex.I * (Real.sin (2 * θ s(i, k)) * Real.cos (2 * θ s(j, k)) : ℂ)) •
          edgeGen z i k
      have hC_zero : (C_k * (P_i * P_j * M)) z z = 0 := by
        dsimp [C_k]
        rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul]
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
          edgeGen_mul_apply_diag_eq_zero hkj z hpres_rest_k,
          edgeGen_mul_apply_diag_eq_zero hki z hpres_rest_k, mul_zero, add_zero]
      change ((F_k + C_k) * (P_i * P_j * M)) z z = (F_k * (P_i * P_j * M)) z z
      rw [Matrix.add_mul F_k C_k, Matrix.add_apply, hC_zero, add_zero]
    rw [hreord, hpair_exp, hdrop]
    have hFk_comm (S_any : Finset (Sym2 V)) :
        Commute F_k (prodEdgeGates z (fun e ↦ -2 * θ e) S_any) := by
      have hGen_comm : Commute (edgeGen z i j) (prodEdgeGates z (fun e ↦ -2 * θ e) S_any) := by
        induction S_any using Finset.induction with
        | empty => rw [prodEdgeGates_empty]; exact Commute.one_right _
        | insert e S' he' ihS =>
          rw [prodEdgeGates_insert z _ he']
          refine Commute.mul_right ?_ ihS
          by_cases hed : e.IsDiag
          · induction e using Sym2.ind with
            | _ u v =>
              have huv : u = v := by simpa [Sym2.mk_isDiag_iff] using hed
              subst huv
              rw [edgeGateSym2_diag]
              exact Commute.one_right _
          · rw [edgeGateSym2_eq_cos_add_I_sin z _ hed]
            refine Commute.add_right ((Commute.one_right _).smul_right _) ?_
            have hcg := edgeGenSym2_commute z s(i, j) e
            rw [edgeGenSym2_mk z hij] at hcg
            exact hcg.smul_right _
      exact ((Commute.one_left _).smul_left _).add_left (hGen_comm.smul_left _)
    have hmove : F_k * (P_i * P_j * M) = P_i * P_j * (F_k * M) := by
      calc F_k * (P_i * P_j * M)
          = (F_k * P_i) * P_j * M := by simp [mul_assoc]
        _ = (P_i * F_k) * P_j * M := by rw [(hFk_comm _).eq]
        _ = P_i * (F_k * P_j) * M := by simp [mul_assoc]
        _ = P_i * (P_j * F_k) * M := by rw [(hFk_comm _).eq]
        _ = P_i * P_j * (F_k * M) := by simp [mul_assoc]
    have hpres_FkM : ∀ m ∈ s, PreservesSite m (F_k * M) := fun m hm ↦ by
      have hmi : m ≠ i := fun h ↦ his (h ▸ hm)
      have hmj : m ≠ j := fun h ↦ hjs (h ▸ hm)
      refine preservesSite_mul ?_ (hM m (Finset.mem_insert_of_mem hm))
      exact preservesSite_add (preservesSite_smul _ (preservesSite_one m))
        (preservesSite_smul _ (preservesSite_edgeGen z hmi hmj))
    rw [hmove, ih his hjs hpres_FkM, prodLinearInv_insert _ _ _ hk]
    have hFk_comm_prod :
        Commute F_k (prodLinearInv (edgeGen z i j) s
          (fun m ↦ ((Real.cos (2 * θ s(i, m)) * Real.cos (2 * θ s(j, m)) : ℝ) : ℂ))
          (fun m ↦ ((-Real.sin (2 * θ s(i, m)) * Real.sin (2 * θ s(j, m)) : ℝ) : ℂ))) :=
      prodLinearInv_commute (edgeGen z i j) s _ _ _ _
    rw [← mul_assoc, ← hFk_comm_prod.eq, mul_assoc]

/-- Exact formula for `⟨φ(θ) | Z_i Z_j | φ(θ)⟩` when `z_i ≠ z_j` (Appendix A.3, `main.tex:689-713`),
expressed without dividing by `cos(2 θ)`. -/
private theorem expect_ZZ_of_ne (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V → Bool) (θ : Sym2 V → ℝ) {i j : V} (hij : i ≠ j) (hzn : z i ≠ z j) :
    let Δ := G.neighborFinset i ∩ G.neighborFinset j
    ⟪circuitState G z θ,
      Matrix.toEuclideanLin (pauliAt i .Z * pauliAt j .Z) (circuitState G z θ)⟫_ℂ =
    -(((∑ T ∈ Δ.powerset.filter (fun T ↦ Even T.card),
        (∏ k ∈ T, Real.sin (2 * θ s(i, k)) * Real.sin (2 * θ s(j, k))) *
        (∏ k ∈ ((G.neighborFinset i).erase j) \ T, Real.cos (2 * θ s(i, k))) *
        (∏ k ∈ ((G.neighborFinset j).erase i) \ T, Real.cos (2 * θ s(j, k))) : ℝ) : ℂ)) := by
  intro Δ
  set Q := pauliAt i .Z * pauliAt j .Z
  obtain ⟨hdich, hfilt⟩ := filter_anti_ZZ G z hij
  rw [inner_circuitState_toEuclideanLin,
      prodEdgeGates_conjugate z θ G.edgeFinset Q
        (fun e he ↦ G.not_isDiag_of_mem_edgeFinset he) hdich,
      hfilt]
  set Ni := (G.neighborFinset i).erase j
  set Nj := (G.neighborFinset j).erase i
  have hΔ_sub_Ni : Δ ⊆ Ni := fun k hk ↦ by
    have ⟨hki, hkj⟩ := Finset.mem_inter.mp hk
    exact Finset.mem_erase.mpr ⟨G.ne_of_adj ((G.mem_neighborFinset j k).mp hkj) |>.symm, hki⟩
  have hΔ_sub_Nj : Δ ⊆ Nj := fun k hk ↦ by
    have ⟨hki, hkj⟩ := Finset.mem_inter.mp hk
    exact Finset.mem_erase.mpr ⟨G.ne_of_adj ((G.mem_neighborFinset i k).mp hki) |>.symm, hkj⟩
  have hi_not_Ni : i ∉ Ni := fun h ↦
    G.loopless.irrefl i ((G.mem_neighborFinset i i).mp (Finset.mem_erase.mp h).2)
  have hj_not_Nj : j ∉ Nj := fun h ↦
    G.loopless.irrefl j ((G.mem_neighborFinset j j).mp (Finset.mem_erase.mp h).2)
  have hi_not_Δ : i ∉ Δ := fun h ↦ hi_not_Ni (hΔ_sub_Ni h)
  have hj_not_Δ : j ∉ Δ := fun h ↦ hj_not_Nj (hΔ_sub_Nj h)
  have hdisj_ij : Disjoint (Ni.image (fun k ↦ s(i, k))) (Nj.image (fun k ↦ s(j, k))) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    rcases Finset.mem_image.mp he1 with ⟨k1, hk1, rfl⟩
    rcases Finset.mem_image.mp he2 with ⟨k2, hk2, heq⟩
    rcases Sym2.eq_iff.mp heq with ⟨hji, _⟩ | ⟨hk1j, _⟩
    · exact hij hji.symm
    · exact (Finset.mem_erase.mp hk1).1 hk1j.symm
  rw [prodEdgeGates_union z (fun e ↦ -2 * θ e) hdisj_ij]
  have hNi_split : Ni = (Ni \ Δ) ∪ Δ := (Finset.sdiff_union_of_subset hΔ_sub_Ni).symm
  have hNj_split : Nj = (Nj \ Δ) ∪ Δ := (Finset.sdiff_union_of_subset hΔ_sub_Nj).symm
  have hdisj_Ni : Disjoint ((Ni \ Δ).image fun k ↦ s(i, k)) (Δ.image fun k ↦ s(i, k)) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    rcases Finset.mem_image.mp he1 with ⟨k1, hk1, rfl⟩
    rcases Finset.mem_image.mp he2 with ⟨k2, hk2, heq⟩
    rcases Sym2.eq_iff.mp heq with ⟨_, hk⟩ | ⟨_, hk2i⟩
    · exact (Finset.mem_sdiff.mp hk1).2 (hk ▸ hk2)
    · exact hi_not_Δ (hk2i ▸ hk2)
  have hdisj_Nj : Disjoint ((Nj \ Δ).image fun k ↦ s(j, k)) (Δ.image fun k ↦ s(j, k)) := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    rcases Finset.mem_image.mp he1 with ⟨k1, hk1, rfl⟩
    rcases Finset.mem_image.mp he2 with ⟨k2, hk2, heq⟩
    rcases Sym2.eq_iff.mp heq with ⟨_, hk⟩ | ⟨_, hk2j⟩
    · exact (Finset.mem_sdiff.mp hk1).2 (hk ▸ hk2)
    · exact hj_not_Δ (hk2j ▸ hk2)
  rw [hNi_split, hNj_split, Finset.image_union, Finset.image_union,
      prodEdgeGates_union z (fun e ↦ -2 * θ e) hdisj_Ni,
      prodEdgeGates_union z (fun e ↦ -2 * θ e) hdisj_Nj]
  set P_i_only := prodEdgeGates z (fun e ↦ -2 * θ e) ((Ni \ Δ).image fun k ↦ s(i, k))
  set P_i_Δ := prodEdgeGates z (fun e ↦ -2 * θ e) (Δ.image fun k ↦ s(i, k))
  set P_j_only := prodEdgeGates z (fun e ↦ -2 * θ e) ((Nj \ Δ).image fun k ↦ s(j, k))
  set P_j_Δ := prodEdgeGates z (fun e ↦ -2 * θ e) (Δ.image fun k ↦ s(j, k))
  have hcomm_mid : Commute P_i_Δ P_j_only := prodEdgeGates_commute z _ _ _ _
  have hreord :
      P_i_only * P_i_Δ * (P_j_only * P_j_Δ) * Q =
        P_i_only * (P_j_only * (P_i_Δ * P_j_Δ * Q)) := by
    calc P_i_only * P_i_Δ * (P_j_only * P_j_Δ) * Q
        = P_i_only * (P_i_Δ * P_j_only) * P_j_Δ * Q := by simp [mul_assoc]
      _ = P_i_only * (P_j_only * P_i_Δ) * P_j_Δ * Q := by rw [hcomm_mid.eq]
      _ = P_i_only * (P_j_only * (P_i_Δ * P_j_Δ * Q)) := by simp [mul_assoc]
  rw [hreord]
  have hpres_Q (k : V) : PreservesSite k Q :=
    preservesSite_mul (preservesSite_pauliAt_Z k i) (preservesSite_pauliAt_Z k j)
  have hpres_for_Ni :
      ∀ k ∈ Ni \ Δ, PreservesSite k (P_j_only * (P_i_Δ * P_j_Δ * Q)) := fun k hk ↦ by
    have ⟨hkNi, hkΔ⟩ := Finset.mem_sdiff.mp hk
    have hkj : k ≠ j := (Finset.mem_erase.mp hkNi).1
    have hki : k ≠ i :=
      (G.ne_of_adj ((G.mem_neighborFinset i k).mp (Finset.mem_erase.mp hkNi).2)).symm
    have hk_not_Nj : k ∉ Nj := fun h ↦ hkΔ (Finset.mem_inter.mpr
      ⟨(Finset.mem_erase.mp hkNi).2, (Finset.mem_erase.mp h).2⟩)
    refine preservesSite_mul ?_ (preservesSite_mul (preservesSite_mul ?_ ?_) (hpres_Q k))
    · refine preservesSite_prodEdgeGates z _ _ fun e he ↦ ?_
      rcases Finset.mem_image.mp he with ⟨m, hm, rfl⟩
      simp only [Sym2.mem_iff, not_or]
      exact ⟨hkj, fun h ↦ hk_not_Nj (h ▸ (Finset.mem_sdiff.mp hm).1)⟩
    · refine preservesSite_prodEdgeGates z _ _ fun e he ↦ ?_
      rcases Finset.mem_image.mp he with ⟨m, hm, rfl⟩
      simp only [Sym2.mem_iff, not_or]
      exact ⟨hki, fun h ↦ hkΔ (h ▸ hm)⟩
    · refine preservesSite_prodEdgeGates z _ _ fun e he ↦ ?_
      rcases Finset.mem_image.mp he with ⟨m, hm, rfl⟩
      simp only [Sym2.mem_iff, not_or]
      exact ⟨hkj, fun h ↦ hkΔ (h ▸ hm)⟩
  rw [prodEdgeGates_star_mul_apply_diag z (fun e ↦ -2 * θ e) i (Ni \ Δ)
        (fun h ↦ hi_not_Ni (Finset.mem_sdiff.mp h).1) hpres_for_Ni]
  have hpres_for_Nj : ∀ k ∈ Nj \ Δ, PreservesSite k (P_i_Δ * P_j_Δ * Q) := fun k hk ↦ by
    have ⟨hkNj, hkΔ⟩ := Finset.mem_sdiff.mp hk
    have hki : k ≠ i := (Finset.mem_erase.mp hkNj).1
    have hkj : k ≠ j :=
      (G.ne_of_adj ((G.mem_neighborFinset j k).mp (Finset.mem_erase.mp hkNj).2)).symm
    refine preservesSite_mul (preservesSite_mul ?_ ?_) (hpres_Q k)
    · refine preservesSite_prodEdgeGates z _ _ fun e he ↦ ?_
      rcases Finset.mem_image.mp he with ⟨m, hm, rfl⟩
      simp only [Sym2.mem_iff, not_or]
      exact ⟨hki, fun h ↦ hkΔ (h ▸ hm)⟩
    · refine preservesSite_prodEdgeGates z _ _ fun e he ↦ ?_
      rcases Finset.mem_image.mp he with ⟨m, hm, rfl⟩
      simp only [Sym2.mem_iff, not_or]
      exact ⟨hkj, fun h ↦ hkΔ (h ▸ hm)⟩
  rw [prodEdgeGates_star_mul_apply_diag z (fun e ↦ -2 * θ e) j (Nj \ Δ)
        (fun h ↦ hj_not_Nj (Finset.mem_sdiff.mp h).1) hpres_for_Nj]
  rw [prod_common_neighbors_diag z θ hij Δ hi_not_Δ hj_not_Δ (fun k _ ↦ hpres_Q k),
      prod_linear_involution (edgeGen_mul_self z hij) Δ]
  rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul,
      Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
  have hGQ_zz : (edgeGen z i j * Q) z z = 0 :=
    edgeGen_mul_apply_diag_eq_zero hij z (hpres_Q j)
  have hQ_zz : Q z z = -1 := by
    dsimp [Q]
    rw [pauliAt_mul_pauliAt_of_ne hij, pauliStringOp_apply,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [← Finset.mul_prod_erase (Finset.univ.erase i) _ hj_mem]
    have hrest :
        ∏ k ∈ (Finset.univ.erase i).erase j,
          pauliMatrix (Function.update (Function.update (fun _ : V ↦ PauliType.I) j .Z) i .Z k)
            (z k) (z k) = 1 := by
      refine Finset.prod_eq_one fun k hk ↦ ?_
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      simp [hki, hkj]
    rw [hrest, mul_one]
    simp only [Function.update_self, Function.update_of_ne hij.symm, pauliMatrix_Z,
      Cslib.Quantum.pauliZ_apply, ite_true]
    cases hzi : z i <;> cases hzj : z j
    · exact absurd (hzi.trans hzj.symm) hzn
    · norm_num
    · norm_num
    · exact absurd (hzi.trans hzj.symm) hzn
  rw [hGQ_zz, mul_zero, add_zero, hQ_zz, mul_neg_one]
  have hci :
      ∏ k ∈ Ni \ Δ, (Real.cos (-2 * θ s(i, k)) : ℂ) =
        ((∏ k ∈ Ni \ Δ, Real.cos (2 * θ s(i, k)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [show -2 * θ s(i, k) = -(2 * θ s(i, k)) by ring, Real.cos_neg]
  have hcj :
      ∏ k ∈ Nj \ Δ, (Real.cos (-2 * θ s(j, k)) : ℂ) =
        ((∏ k ∈ Nj \ Δ, Real.cos (2 * θ s(j, k)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [show -2 * θ s(j, k) = -(2 * θ s(j, k)) by ring, Real.cos_neg]
  rw [hci, hcj]
  have hterm :
      ∀ T ∈ Δ.powerset.filter (fun T ↦ Even T.card),
        ((∏ k ∈ Ni \ Δ, Real.cos (2 * θ s(i, k)) : ℝ) : ℂ) *
          (((∏ k ∈ Nj \ Δ, Real.cos (2 * θ s(j, k)) : ℝ) : ℂ) *
            ((∏ k ∈ T, ((-Real.sin (2 * θ s(i, k)) * Real.sin (2 * θ s(j, k)) : ℝ) : ℂ)) *
              (∏ k ∈ Δ \ T, ((Real.cos (2 * θ s(i, k)) * Real.cos (2 * θ s(j, k)) : ℝ) : ℂ)))) =
        (((∏ k ∈ T, Real.sin (2 * θ s(i, k)) * Real.sin (2 * θ s(j, k))) *
          (∏ k ∈ Ni \ T, Real.cos (2 * θ s(i, k))) *
          (∏ k ∈ Nj \ T, Real.cos (2 * θ s(j, k))) : ℝ) : ℂ) := by
    intro T hT
    have hTsub : T ⊆ Δ := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
    have hTeven : Even T.card := (Finset.mem_filter.mp hT).2
    have hsin_even :
        ∏ k ∈ T, (-Real.sin (2 * θ s(i, k)) * Real.sin (2 * θ s(j, k))) =
          ∏ k ∈ T, (Real.sin (2 * θ s(i, k)) * Real.sin (2 * θ s(j, k))) := by
      have hneg :
          (fun k ↦ -Real.sin (2 * θ s(i, k)) * Real.sin (2 * θ s(j, k))) =
            fun k ↦ (-1 : ℝ) * (Real.sin (2 * θ s(i, k)) * Real.sin (2 * θ s(j, k))) := by
        ext k; ring
      rw [hneg, Finset.prod_mul_distrib, Finset.prod_const, hTeven.neg_one_pow, one_mul]
    have hNi_T : Ni \ T = (Ni \ Δ) ∪ (Δ \ T) := by
      ext k
      simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨hk1, hk2⟩
        by_cases hkΔ : k ∈ Δ
        · exact Or.inr ⟨hkΔ, hk2⟩
        · exact Or.inl ⟨hk1, hkΔ⟩
      · rintro (⟨hk1, hk2⟩ | ⟨hk1, hk2⟩)
        · exact ⟨hk1, fun h ↦ hk2 (hTsub h)⟩
        · exact ⟨hΔ_sub_Ni hk1, hk2⟩
    have hNj_T : Nj \ T = (Nj \ Δ) ∪ (Δ \ T) := by
      ext k
      simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨hk1, hk2⟩
        by_cases hkΔ : k ∈ Δ
        · exact Or.inr ⟨hkΔ, hk2⟩
        · exact Or.inl ⟨hk1, hkΔ⟩
      · rintro (⟨hk1, hk2⟩ | ⟨hk1, hk2⟩)
        · exact ⟨hk1, fun h ↦ hk2 (hTsub h)⟩
        · exact ⟨hΔ_sub_Nj hk1, hk2⟩
    have hdisj1 : Disjoint (Ni \ Δ) (Δ \ T) :=
      Finset.disjoint_left.mpr fun k h1 h2 ↦ (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
    have hdisj2 : Disjoint (Nj \ Δ) (Δ \ T) :=
      Finset.disjoint_left.mpr fun k h1 h2 ↦ (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
    have hcos_split :
        ∏ k ∈ Δ \ T, (Real.cos (2 * θ s(i, k)) * Real.cos (2 * θ s(j, k))) =
          (∏ k ∈ Δ \ T, Real.cos (2 * θ s(i, k))) * (∏ k ∈ Δ \ T, Real.cos (2 * θ s(j, k))) :=
      Finset.prod_mul_distrib
    have hreal :
        (∏ k ∈ Ni \ Δ, Real.cos (2 * θ s(i, k))) *
          ((∏ k ∈ Nj \ Δ, Real.cos (2 * θ s(j, k))) *
            ((∏ k ∈ T, (-Real.sin (2 * θ s(i, k)) * Real.sin (2 * θ s(j, k)))) *
              (∏ k ∈ Δ \ T, (Real.cos (2 * θ s(i, k)) * Real.cos (2 * θ s(j, k)))))) =
        (∏ k ∈ T, Real.sin (2 * θ s(i, k)) * Real.sin (2 * θ s(j, k))) *
          (∏ k ∈ Ni \ T, Real.cos (2 * θ s(i, k))) *
          (∏ k ∈ Nj \ T, Real.cos (2 * θ s(j, k))) := by
      rw [hsin_even, hcos_split, hNi_T, hNj_T,
          Finset.prod_union hdisj1, Finset.prod_union hdisj2]
      ring
    have hcast := congrArg (fun r : ℝ ↦ (r : ℂ)) hreal
    simpa [Complex.ofReal_mul, Complex.ofReal_prod] using hcast
  rw [mul_neg, mul_neg, Finset.mul_sum, Finset.mul_sum]
  congr 1
  rw [← hNi_split, ← hNj_split, Complex.ofReal_sum]
  exact Finset.sum_congr rfl hterm

/-! ### Exact Edge Energy Identity and Repaired Lemma 6 (`lem:energy_on_edge`) -/

/-- **Exact energy contribution on a cut edge** (Appendix A.3, `main.tex:654-661`):
for any weighted graph `G`, bit string `z`, arbitrary real circuit parameters `θ : Sym2 V → ℝ`,
and adjacent vertices `i, j` with `z i ≠ z j`,
`⟨φ(θ) | 4 H_{ij} | φ(θ)⟩ = 1 + sin(2 θ_{ij}) (A_{ij} + B_{ij}) + ∑_{|Δ'| even} ...`. -/
theorem energy_on_edge_exact (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V → Bool) (θ : Sym2 V → ℝ) {i j : V} (hadj : G.Adj i j) (hzn : z i ≠ z j) :
    let Δ := G.neighborFinset i ∩ G.neighborFinset j
    4 * stateEnergy (qmcEdgeTerm i j) (circuitState G z θ) =
      1 + Real.sin (2 * θ s(i, j)) * (edgeCosProd G θ i j + edgeCosProd G θ j i) +
      ∑ T ∈ Δ.powerset.filter (fun T ↦ Even T.card),
        (∏ k ∈ T, Real.sin (2 * θ s(i, k)) * Real.sin (2 * θ s(j, k))) *
        (∏ k ∈ ((G.neighborFinset i).erase j) \ T, Real.cos (2 * θ s(i, k))) *
        (∏ k ∈ ((G.neighborFinset j).erase i) \ T, Real.cos (2 * θ s(j, k))) := by
  intro Δ
  have hij : i ≠ j := G.ne_of_adj hadj
  have hone_val :
      Complex.re ⟪circuitState G z θ,
        Matrix.toEuclideanLin (1 : Matrix (V → Bool) (V → Bool) ℂ) (circuitState G z θ)⟫_ℂ = 1 := by
    have hone (x : EuclideanSpace ℂ (V → Bool)) :
        Matrix.toEuclideanLin (1 : Matrix (V → Bool) (V → Bool) ℂ) x = x := by
      ext y
      rw [← Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply_apply]
      simp [Matrix.one_apply]
    rw [hone, inner_self_eq_norm_sq_to_K, norm_circuitState]
    norm_num
  have hcases : (z i = false ∧ z j = true) ∨ (z i = true ∧ z j = false) := by
    cases h1 : z i <;> cases h2 : z j <;> simp_all
  have hXY_sum :
      Complex.re ⟪circuitState G z θ,
        Matrix.toEuclideanLin (pauliAt i .X * pauliAt j .X) (circuitState G z θ)⟫_ℂ +
      Complex.re ⟪circuitState G z θ,
        Matrix.toEuclideanLin (pauliAt i .Y * pauliAt j .Y) (circuitState G z θ)⟫_ℂ =
      -(Real.sin (2 * θ s(i, j)) * (edgeCosProd G θ i j + edgeCosProd G θ j i)) := by
    rcases hcases with ⟨hzi, hzj⟩ | ⟨hzi, hzj⟩
    · rw [expect_XX_of_zero_one G z θ hadj hzi hzj,
          expect_YY_of_zero_one G z θ hadj hzi hzj,
          Complex.ofReal_re, Complex.ofReal_re]
      ring
    · rw [(pauliAt_commute_of_ne hij .X .X).eq, (pauliAt_commute_of_ne hij .Y .Y).eq,
          expect_XX_of_zero_one G z θ hadj.symm hzj hzi,
          expect_YY_of_zero_one G z θ hadj.symm hzj hzi,
          Complex.ofReal_re, Complex.ofReal_re,
          show (s(j, i) : Sym2 V) = s(i, j) from Sym2.eq_swap]
      ring
  have hZZ := expect_ZZ_of_ne G z θ hij hzn
  have hZZ_re :
      Complex.re ⟪circuitState G z θ,
        Matrix.toEuclideanLin (pauliAt i .Z * pauliAt j .Z) (circuitState G z θ)⟫_ℂ =
      -(∑ T ∈ Δ.powerset.filter (fun T ↦ Even T.card),
        (∏ k ∈ T, Real.sin (2 * θ s(i, k)) * Real.sin (2 * θ s(j, k))) *
        (∏ k ∈ ((G.neighborFinset i).erase j) \ T, Real.cos (2 * θ s(i, k))) *
        (∏ k ∈ ((G.neighborFinset j).erase i) \ T, Real.cos (2 * θ s(j, k)))) := by
    rw [hZZ, Complex.neg_re, Complex.ofReal_re]
  rw [stateEnergy_qmcEdgeTerm, hone_val, hZZ_re]
  linarith

/-- **Lemma 6 (Energy contribution from `(i, j)`)** (`lem:energy_on_edge`, `eq:energy_ij`,
`main.tex:455-474`, repaired with sharp upper bound `θ_e ≤ π / 4`):
if `0 ≤ θ_e ≤ π / 4` for every edge `e ∈ E`, then on every edge `(i, j) ∈ E`:
* if `z_i ≠ z_j`, `⟨φ(θ) | 4 H_{ij} | φ(θ)⟩ ≥ 1 + sin(2 θ_{ij}) (A_{ij} + B_{ij}) + A_{ij} B_{ij}`;
* if `z_i = z_j`, `⟨φ(θ) | 4 H_{ij} | φ(θ)⟩ ≥ 0`. -/
theorem energy_on_edge_ge (G : SimpleGraph V) [DecidableRel G.Adj]
    (z : V → Bool) (θ : Sym2 V → ℝ)
    (hθ : ∀ e ∈ G.edgeFinset, 0 ≤ θ e ∧ θ e ≤ Real.pi / 4)
    {i j : V} (hadj : G.Adj i j) :
    (if z i ≠ z j then
      1 + Real.sin (2 * θ s(i, j)) * (edgeCosProd G θ i j + edgeCosProd G θ j i) +
        edgeCosProd G θ i j * edgeCosProd G θ j i
    else 0) ≤
      4 * stateEnergy (qmcEdgeTerm i j) (circuitState G z θ) := by
  by_cases hzn : z i ≠ z j
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hzn h), energy_on_edge_exact G z θ hadj hzn]
    set Δ := G.neighborFinset i ∩ G.neighborFinset j
    have hempty_mem : (∅ : Finset V) ∈ Δ.powerset.filter (fun T ↦ Even T.card) := by
      simp
    have hnonneg : ∀ T ∈ Δ.powerset.filter (fun T ↦ Even T.card),
        0 ≤ (∏ k ∈ T, Real.sin (2 * θ s(i, k)) * Real.sin (2 * θ s(j, k))) *
            (∏ k ∈ ((G.neighborFinset i).erase j) \ T, Real.cos (2 * θ s(i, k))) *
            (∏ k ∈ ((G.neighborFinset j).erase i) \ T, Real.cos (2 * θ s(j, k))) := by
      intro T hT
      have hTsub : T ⊆ Δ := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
      refine mul_nonneg (mul_nonneg ?_ ?_) ?_
      · refine Finset.prod_nonneg fun k hk ↦ mul_nonneg ?_ ?_
        · have he : s(i, k) ∈ G.edgeFinset :=
            G.mem_edgeFinset.mpr ((G.mem_neighborFinset i k).mp (Finset.mem_inter.mp (hTsub hk)).1)
          obtain ⟨h0, h4⟩ := hθ s(i, k) he
          exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
        · have he : s(j, k) ∈ G.edgeFinset :=
            G.mem_edgeFinset.mpr ((G.mem_neighborFinset j k).mp (Finset.mem_inter.mp (hTsub hk)).2)
          obtain ⟨h0, h4⟩ := hθ s(j, k) he
          exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      · refine Finset.prod_nonneg fun k hk ↦ ?_
        have he : s(i, k) ∈ G.edgeFinset :=
          G.mem_edgeFinset.mpr
            ((G.mem_neighborFinset i k).mp (Finset.mem_erase.mp (Finset.mem_sdiff.mp hk).1).2)
        obtain ⟨h0, h4⟩ := hθ s(i, k) he
        exact Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
      · refine Finset.prod_nonneg fun k hk ↦ ?_
        have he : s(j, k) ∈ G.edgeFinset :=
          G.mem_edgeFinset.mpr
            ((G.mem_neighborFinset j k).mp (Finset.mem_erase.mp (Finset.mem_sdiff.mp hk).1).2)
        obtain ⟨h0, h4⟩ := hθ s(j, k) he
        exact Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
    have hge_empty := Finset.single_le_sum hnonneg hempty_mem
    simp only [Finset.prod_empty, one_mul, Finset.sdiff_empty] at hge_empty
    have hAB : edgeCosProd G θ i j * edgeCosProd G θ j i =
        (∏ k ∈ (G.neighborFinset i).erase j, Real.cos (2 * θ s(i, k))) *
          (∏ k ∈ (G.neighborFinset j).erase i, Real.cos (2 * θ s(j, k))) := rfl
    linarith
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hzn)]
    exact mul_nonneg (by norm_num)
      (stateEnergy_nonneg_of_posSemidef (qmcEdgeTerm_posSemidef (G.ne_of_adj hadj)) _)

end EdgeEnergy

/-! ### Counterexample to Unguarded `θ_{ij} ≥ 0` in Lemma 6 -/

/-- The 4-vertex diamond graph on `Fin 4` (complete graph `K₄` minus the edge `{2, 3}`),
used to witness the necessity of the upper bound `θ_e ≤ π / 4` in Lemma 6. -/
def diamondGraph : SimpleGraph (Fin 4) where
  Adj u v := u ≠ v ∧ ¬ ((u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by tauto⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `diamondGraph`. -/
theorem diamondGraph_adj_iff (u v : Fin 4) :
    diamondGraph.Adj u v ↔ u ≠ v ∧ ¬ ((u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)) := by
  rfl

instance instDecidableRel_diamondGraph : DecidableRel diamondGraph.Adj := fun u v ↦
  decidable_of_iff (u ≠ v ∧ ¬ ((u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2))) (diamondGraph_adj_iff u v).symm

/-- **Sharpness counterexample for Lemma 6** (`main.tex:455-474`, `## Formalization Notes`):
without the upper bound `θ_e ≤ π / 4`, the literal hypothesis `θ_e ≥ 0` on all edges fails on
the 4-vertex diamond graph (`0 < 1`). -/
theorem energy_on_edge_counterexample_without_upper_bound :
    ∃ (θ : Sym2 (Fin 4) → ℝ) (z : Fin 4 → Bool),
      (∀ e ∈ diamondGraph.edgeFinset, 0 ≤ θ e) ∧
      diamondGraph.Adj 0 1 ∧
      z 0 ≠ z 1 ∧
      4 * stateEnergy (qmcEdgeTerm 0 1) (circuitState diamondGraph z θ) <
        1 + Real.sin (2 * θ s(0, 1)) *
            (edgeCosProd diamondGraph θ 0 1 + edgeCosProd diamondGraph θ 1 0) +
          edgeCosProd diamondGraph θ 0 1 * edgeCosProd diamondGraph θ 1 0 := by
  let θ : Sym2 (Fin 4) → ℝ := fun e ↦
    if e = s(0, 1) then 0
    else if e = s(1, 3) then 3 * Real.pi / 4
    else Real.pi / 4
  let z : Fin 4 → Bool := fun v ↦ decide (v = 1)
  have hθ_nn : ∀ e ∈ diamondGraph.edgeFinset, 0 ≤ θ e := fun e _ ↦ by
    dsimp [θ]
    split_ifs <;> positivity
  have hadj : diamondGraph.Adj 0 1 := by
    rw [diamondGraph_adj_iff]
    decide
  have hzn : z 0 ≠ z 1 := by decide
  refine ⟨θ, z, hθ_nn, hadj, hzn, ?_⟩
  rw [energy_on_edge_exact diamondGraph z θ hadj hzn]
  have hN0 : (diamondGraph.neighborFinset 0).erase 1 = {2, 3} := by
    ext x
    simp only [Finset.mem_erase, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
      Finset.mem_singleton, diamondGraph_adj_iff]
    fin_cases x <;> decide
  have hN1 : (diamondGraph.neighborFinset 1).erase 0 = {2, 3} := by
    ext x
    simp only [Finset.mem_erase, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
      Finset.mem_singleton, diamondGraph_adj_iff]
    fin_cases x <;> decide
  have hΔ : diamondGraph.neighborFinset 0 ∩ diamondGraph.neighborFinset 1 = {2, 3} := by
    ext x
    simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
      Finset.mem_singleton, diamondGraph_adj_iff]
    fin_cases x <;> decide
  have hθ01 : θ s(0, 1) = 0 := by simp [θ]
  have hθ02 : θ s(0, 2) = Real.pi / 4 := by
    have h1 : (s(0, 2) : Sym2 (Fin 4)) ≠ s(0, 1) := by decide
    have h2 : (s(0, 2) : Sym2 (Fin 4)) ≠ s(1, 3) := by decide
    simp [θ, h1, h2]
  have hθ03 : θ s(0, 3) = Real.pi / 4 := by
    have h1 : (s(0, 3) : Sym2 (Fin 4)) ≠ s(0, 1) := by decide
    have h2 : (s(0, 3) : Sym2 (Fin 4)) ≠ s(1, 3) := by decide
    simp [θ, h1, h2]
  have hθ12 : θ s(1, 2) = Real.pi / 4 := by
    have h1 : (s(1, 2) : Sym2 (Fin 4)) ≠ s(0, 1) := by decide
    have h2 : (s(1, 2) : Sym2 (Fin 4)) ≠ s(1, 3) := by decide
    simp [θ, h1, h2]
  have hθ13 : θ s(1, 3) = 3 * Real.pi / 4 := by
    have h1 : (s(1, 3) : Sym2 (Fin 4)) ≠ s(0, 1) := by decide
    simp [θ, h1]
  have hcos_half : Real.cos (2 * (Real.pi / 4)) = 0 := by
    rw [show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.cos_pi_div_two]
  have hcos_3half : Real.cos (2 * (3 * Real.pi / 4)) = 0 := by
    rw [show 2 * (3 * Real.pi / 4) = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
        Real.cos_pi_div_two, neg_zero]
  have hsin_half : Real.sin (2 * (Real.pi / 4)) = 1 := by
    rw [show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  have hsin_3half : Real.sin (2 * (3 * Real.pi / 4)) = -1 := by
    rw [show 2 * (3 * Real.pi / 4) = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
        Real.sin_pi_div_two]
  have hA : edgeCosProd diamondGraph θ 0 1 = 0 := by
    unfold edgeCosProd
    rw [hN0, Finset.prod_pair (by decide : (2 : Fin 4) ≠ 3), hθ02, hθ03, hcos_half, mul_zero]
  have hB : edgeCosProd diamondGraph θ 1 0 = 0 := by
    unfold edgeCosProd
    rw [hN1, Finset.prod_pair (by decide : (2 : Fin 4) ≠ 3), hθ12, hθ13, hcos_half, zero_mul]
  have hpow_even :
      (({2, 3} : Finset (Fin 4)).powerset.filter fun T ↦ Even T.card) = {∅, {2, 3}} := by
    decide
  rw [hΔ, hN0, hN1, hpow_even,
      Finset.sum_pair (by decide : (∅ : Finset (Fin 4)) ≠ {2, 3})]
  simp only [Finset.prod_empty, Finset.sdiff_empty, Finset.sdiff_self,
    Finset.prod_pair (by decide : (2 : Fin 4) ≠ 3),
    hθ01, hθ02, hθ03, hθ12, hθ13, hcos_half, hcos_3half, hsin_half, hsin_3half, hA, hB]
  norm_num

end Papers.arxiv_2209_00789
