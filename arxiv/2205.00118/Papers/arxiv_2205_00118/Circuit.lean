module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyuan Liu, Ruslan Shaydulin, Ilya Safro,
   "Quantum Approximate Optimization Algorithm with Sparsified Phase Operator",
   arXiv:2205.00118, https://arxiv.org/abs/2205.00118, DOI:
   https://doi.org/10.1109/QCE53715.2022.00032. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_00118.Gates

import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Full QAOA & Cut QAOA Circuits, Gate Counts, and Reparameterization (`arXiv:2205.00118`)

This module builds the complete `p`-level MaxCut QAOA, Sparse QAOA, and Cut QAOA circuits in
`Cslib.Quantum.Circuit n` over `qaoaBasisGateSet = {R_x, R_y, R_z, CNOT, H}` (`main.tex:83-99`,
`main.tex:147, 194, 202, 217, 242-252`):

* `maxCutPhaseCircuit`, `maxCutQAOACircuit`: exact total gate count `n + p (3 |E(G)| + n)`,
  exact CNOT count `2 p |E(G)|`, basis-gate membership, and exact expectation preservation.
* `maxCutQAOACircuit_length_sparsified`, `cnotCount_sparsified`, and
  `cnotCount_depth_scaling_two_thirds`: exact gate and CNOT reductions under graph sparsification
  and depth-scaling comparison at `2/3` edge retention (`main.tex:194, 202, 217`).
* `cutQAOACircuit`: exact circuit implementation of Algorithm 3 (`alg:cut_qaoa`) proving
  identical total gate count and CNOT count to standard QAOA (`main.tex:242`).
* `optQAOAExpectation_zz_eq_maxCut`: reparameterization invariance between the
  `exp(-i θ σ_i^z σ_j^z)` (`main.tex:143`) and `exp(-i γ (I - σ_i^z σ_j^z)/2)` (`main.tex:87`)
  phase-operator conventions.
-/

public section

namespace Papers.arxiv_2205_00118

open Matrix Finset Cslib.Quantum Cslib.BitString

section FullCircuits

/-- Canonical list of oriented edges `(i, j)` with `i < j` of a graph on `Fin n`. -/
def canonicalEdgeList {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun i ↦
    (List.finRange n).filterMap fun j ↦
      if i < j ∧ G.Adj i j then some (i, j) else none

theorem mem_canonicalEdgeList_iff {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (p : Fin n × Fin n) : p ∈ canonicalEdgeList G ↔ p.1 < p.2 ∧ G.Adj p.1 p.2 := by
  rcases p with ⟨i, j⟩
  simp only [canonicalEdgeList, List.mem_flatMap, List.mem_finRange, true_and,
    List.mem_filterMap]
  constructor
  · rintro ⟨a, b, h⟩
    split_ifs at h with hab
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact hab
  · intro hij
    exact ⟨i, j, by simp [hij]⟩

theorem nodup_canonicalEdgeList {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (canonicalEdgeList G).Nodup := by
  rw [canonicalEdgeList, List.nodup_flatMap]
  refine ⟨fun i _ ↦ ?_, ?_⟩
  · refine List.Nodup.filterMap ?_ (List.nodup_finRange n)
    intro a b c ha hb
    split_ifs at ha with h1
    · split_ifs at hb with h2
      · rw [Option.mem_some_iff] at ha hb
        exact (Prod.mk.inj (ha.trans hb.symm)).2
      · simp at hb
    · simp at ha
  · refine (List.nodup_finRange n).imp ?_
    intro i j hij
    change List.Disjoint _ _
    rw [List.disjoint_left]
    intro p hpi hpj
    simp only [List.mem_filterMap, List.mem_finRange, true_and] at hpi hpj
    obtain ⟨b₁, hb₁⟩ := hpi
    obtain ⟨b₂, hb₂⟩ := hpj
    split_ifs at hb₁ with h1
    split_ifs at hb₂ with h2
    simp only [Option.some.injEq] at hb₁ hb₂
    exact hij (congr_arg Prod.fst (hb₁.trans hb₂.symm))

theorem map_sym2_canonicalEdgeList_nodup {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    ((canonicalEdgeList G).map fun p ↦ s(p.1, p.2)).Nodup := by
  rw [List.nodup_map_iff_inj_on (nodup_canonicalEdgeList G)]
  intro p hp q hq hpq
  rw [mem_canonicalEdgeList_iff] at hp hq
  rw [Sym2.eq_iff] at hpq
  rcases hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Prod.ext h1 h2
  · exfalso
    have hlt1 : p.1 < p.2 := hp.1
    have hlt2 : q.1 < q.2 := hq.1
    rw [h1, h2] at hlt1
    exact lt_asymm hlt1 hlt2

theorem map_sym2_canonicalEdgeList_toFinset {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    ((canonicalEdgeList G).map fun p ↦ s(p.1, p.2)).toFinset = G.edgeFinset := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    rw [List.mem_toFinset, List.mem_map, SimpleGraph.mem_edgeFinset]
    constructor
    · rintro ⟨p, hp, hpq⟩
      rw [mem_canonicalEdgeList_iff] at hp
      rw [Sym2.eq_iff] at hpq
      rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hp.2
      · exact G.symm.symm _ _ hp.2
    · intro huv
      rcases lt_trichotomy u v with hlt | heq | hgt
      · exact ⟨(u, v), (mem_canonicalEdgeList_iff G (u, v)).mpr ⟨hlt, huv⟩, rfl⟩
      · exact absurd heq (G.ne_of_adj huv)
      · exact ⟨(v, u), (mem_canonicalEdgeList_iff G (v, u)).mpr ⟨hgt, G.symm.symm _ _ huv⟩,
          Sym2.eq_swap⟩

theorem length_canonicalEdgeList {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (canonicalEdgeList G).length = G.edgeFinset.card := by
  rw [← map_sym2_canonicalEdgeList_toFinset G,
    List.toFinset_card_of_nodup (map_sym2_canonicalEdgeList_nodup G), List.length_map]

/-- Single-layer MaxCut phase-operator circuit for graph `G` at angle `γ` (`main.tex:86-99`),
built by placing one `edgePhaseCircuit (-γ)` gadget per edge in `canonicalEdgeList G`. -/
noncomputable def maxCutPhaseCircuit {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (γ : ℝ) : Circuit n :=
  (canonicalEdgeList G).attach.flatMap fun p ↦
    edgePhaseCircuit (ne_of_lt ((mem_canonicalEdgeList_iff G p.1).mp p.2).1) (-γ)

theorem maxCutPhaseCircuit_length {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (γ : ℝ) : (maxCutPhaseCircuit G γ).length = 3 * G.edgeFinset.card := by
  rw [maxCutPhaseCircuit, List.length_flatMap]
  have hmap : ∀ l : List { p // p ∈ canonicalEdgeList G },
      (l.map fun p ↦
        (edgePhaseCircuit (ne_of_lt ((mem_canonicalEdgeList_iff G p.1).mp p.2).1) (-γ)).length).sum
        = 3 * l.length := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih =>
      rw [List.map_cons, List.sum_cons, edgePhaseCircuit_length, ih, List.length_cons]
      omega
  rw [hmap, List.length_attach, length_canonicalEdgeList]

theorem cnotCount_maxCutPhaseCircuit {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (γ : ℝ) : cnotCount (maxCutPhaseCircuit G γ) = 2 * G.edgeFinset.card := by
  rw [maxCutPhaseCircuit]
  have hcount : ∀ l : List { p // p ∈ canonicalEdgeList G },
      cnotCount (l.flatMap fun p ↦
        edgePhaseCircuit (ne_of_lt ((mem_canonicalEdgeList_iff G p.1).mp p.2).1) (-γ)) =
        2 * l.length := by
    intro l
    induction l with
    | nil => simp
    | cons a t ih =>
      rw [List.flatMap_cons, cnotCount_append, cnotCount_edgePhaseCircuit, ih, List.length_cons]
      omega
  rw [hcount, List.length_attach, length_canonicalEdgeList]

theorem maxCutPhaseCircuit_isOver {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (γ : ℝ) : (maxCutPhaseCircuit G γ).IsOver qaoaBasisGateSet := by
  intro g hg
  simp only [maxCutPhaseCircuit, List.mem_flatMap, List.mem_attach, true_and] at hg
  obtain ⟨p, hp⟩ := hg
  exact edgePhaseCircuit_isOver _ (-γ) g hp

private theorem list_prod_smul {α ι : Type*} [Fintype ι] [DecidableEq ι] (l : List α)
    (c : ℂ) (f : α → Matrix ι ι ℂ) :
    (l.map fun a ↦ c • f a).prod = (c ^ l.length) • (l.map f).prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, List.length_cons,
      pow_succ', Matrix.smul_mul, Matrix.mul_smul, smul_smul]

/-- Exact unitary semantics of `maxCutPhaseCircuit G γ`: equals `U(H_G, γ)` up to the global
phase `exp(-i γ |E(G)| / 2)` (`main.tex:86-99`). -/
theorem maxCutPhaseCircuit_matrix {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (γ : ℝ) :
    phaseOp (maxCutHamiltonian G) γ =
      Complex.exp (-Complex.I * (γ : ℂ) * (G.edgeFinset.card : ℂ) / 2) •
        ((maxCutPhaseCircuit G γ).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
  rw [phaseOp_maxCut_eq_noncommProd]
  have hcomm_term : ∀ e₁ e₂ : Sym2 (Fin n),
      Commute (phaseOp (edgeCutTerm e₁) γ) (phaseOp (edgeCutTerm e₂) γ) := fun e₁ e₂ ↦
    commute_phaseOp (commute_edgeCutTerm e₁ e₂) γ γ
  conv_lhs =>
    rw [← map_sym2_canonicalEdgeList_toFinset G,
      noncommProd_toFinset_eq_list_prod _ (map_sym2_canonicalEdgeList_nodup G) _ hcomm_term,
      List.map_map]
  have hcomm_circ : ∀ a b : { p // p ∈ canonicalEdgeList G },
      Commute
        ((edgePhaseCircuit (ne_of_lt ((mem_canonicalEdgeList_iff G a.1).mp a.2).1) (-γ)).matrix :
          Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
        ((edgePhaseCircuit (ne_of_lt ((mem_canonicalEdgeList_iff G b.1).mp b.2).1) (-γ)).matrix :
          Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
    intro a b
    rw [edgePhaseCircuit_matrix, edgePhaseCircuit_matrix]
    have hzz_comm : Commute (edgeZZ s(a.1.1, a.1.2)) (edgeZZ s(b.1.1, b.1.2)) := by
      rw [edgeZZ_mk, edgeZZ_mk]
      exact ((commute_sigmaZ _ _).mul_right (commute_sigmaZ _ _)).mul_left
        ((commute_sigmaZ _ _).mul_right (commute_sigmaZ _ _))
    exact commute_unitaryExp hzz_comm _ _
  rw [maxCutPhaseCircuit, circuit_matrix_flatMap_commute _ _ hcomm_circ]
  have hattach :
      ((canonicalEdgeList G).map
          ((fun e ↦ phaseOp (edgeCutTerm e) γ) ∘ fun p ↦ s(p.1, p.2))) =
        (canonicalEdgeList G).attach.map fun p ↦
          Complex.exp (-Complex.I * (γ : ℂ) / 2) •
            ((edgePhaseCircuit
                (ne_of_lt ((mem_canonicalEdgeList_iff G p.1).mp p.2).1) (-γ)).matrix :
              Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
    rw [← List.attach_map_val]
    refine List.map_congr_left fun p _ ↦ ?_
    exact edgePhaseOp_eq_globalPhase_mul_circuit
      (ne_of_lt ((mem_canonicalEdgeList_iff G p.1).mp p.2).1) γ
  rw [hattach, list_prod_smul, List.length_attach, length_canonicalEdgeList]
  congr 1
  rw [← Complex.exp_nat_mul]
  congr 1
  ring

/-- Helper building the `p` alternating phase-and-mixer layers of MaxCut QAOA (`main.tex:62, 85`).
-/
noncomputable def maxCutQAOALayers {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    {p : ℕ} → (Fin p → ℝ) → (Fin p → ℝ) → Circuit n
  | 0, _, _ => []
  | p + 1, γ, β =>
      maxCutQAOALayers G (Fin.init γ) (Fin.init β) ++
        maxCutPhaseCircuit G (γ (Fin.last p)) ++ mixerLayer n (2 * β (Fin.last p))

/-- Full `p`-level MaxCut QAOA circuit over `{H, CNOT, R_z, R_x}` (`main.tex:62, 83-99`). -/
noncomputable def maxCutQAOACircuit {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {p : ℕ} (γ β : Fin p → ℝ) : Circuit n :=
  hadamardLayer n ++ maxCutQAOALayers G γ β

theorem maxCutQAOALayers_length {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ∀ {p : ℕ} (γ β : Fin p → ℝ),
      (maxCutQAOALayers G γ β).length = p * (3 * G.edgeFinset.card + n)
  | 0, _, _ => by simp [maxCutQAOALayers]
  | p + 1, γ, β => by
    simp only [maxCutQAOALayers, List.length_append, maxCutQAOALayers_length,
      maxCutPhaseCircuit_length, mixerLayer_length]
    ring

theorem maxCutQAOACircuit_length {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {p : ℕ} (γ β : Fin p → ℝ) :
    (maxCutQAOACircuit G γ β).length = n + p * (3 * G.edgeFinset.card + n) := by
  simp [maxCutQAOACircuit, hadamardLayer_length, maxCutQAOALayers_length]

theorem cnotCount_maxCutQAOALayers {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ∀ {p : ℕ} (γ β : Fin p → ℝ),
      cnotCount (maxCutQAOALayers G γ β) = p * (2 * G.edgeFinset.card)
  | 0, _, _ => by simp [maxCutQAOALayers]
  | p + 1, γ, β => by
    simp only [maxCutQAOALayers, cnotCount_append, cnotCount_maxCutQAOALayers,
      cnotCount_maxCutPhaseCircuit, cnotCount_mixerLayer, add_zero]
    ring

theorem cnotCount_maxCutQAOACircuit {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {p : ℕ} (γ β : Fin p → ℝ) :
    cnotCount (maxCutQAOACircuit G γ β) = p * (2 * G.edgeFinset.card) := by
  simp [maxCutQAOACircuit, cnotCount_hadamardLayer, cnotCount_maxCutQAOALayers]

theorem maxCutQAOALayers_isOver {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ∀ {p : ℕ} (γ β : Fin p → ℝ), (maxCutQAOALayers G γ β).IsOver qaoaBasisGateSet
  | 0, _, _ => fun _ hg ↦ nomatch hg
  | p + 1, γ, β => by
    intro g hg
    simp only [maxCutQAOALayers, List.mem_append] at hg
    rcases hg with (hg | hg) | hg
    · exact maxCutQAOALayers_isOver G (Fin.init γ) (Fin.init β) g hg
    · exact maxCutPhaseCircuit_isOver G _ g hg
    · exact mixerLayer_isOver n _ g hg

theorem maxCutQAOACircuit_isOver {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {p : ℕ} (γ β : Fin p → ℝ) : (maxCutQAOACircuit G γ β).IsOver qaoaBasisGateSet := by
  intro g hg
  simp only [maxCutQAOACircuit, List.mem_append] at hg
  rcases hg with hg | hg
  · exact hadamardLayer_isOver n g hg
  · exact maxCutQAOALayers_isOver G γ β g hg

private theorem circuit_eval_eq_toEuclideanCLM {n : ℕ} (C : Circuit n) (ψ : Qubits n) :
    C.eval ψ = Matrix.toEuclideanCLM (𝕜 := ℂ) (C.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
      ψ := by
  ext y
  change (unitaryEquiv C.matrix ψ).ofLp y = _
  rw [unitaryEquiv_apply, Matrix.ofLp_toEuclideanCLM]

private theorem clm_mul_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f g : E →L[ℂ] E) (x : E) : (f * g) x = f (g x) :=
  rfl

theorem maxCutQAOALayers_eval {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ∀ {p : ℕ} (γ β : Fin p → ℝ),
      ∃ φ : ℝ,
        qaoaTrialState (maxCutHamiltonian G) γ β =
          Complex.exp (Complex.I * (φ : ℂ)) • (maxCutQAOALayers G γ β).eval (plusState (Fin n))
  | 0, _, _ => ⟨0, by simp [maxCutQAOALayers, Circuit.eval_nil]⟩
  | p + 1, γ, β => by
    obtain ⟨φ, hφ⟩ := maxCutQAOALayers_eval G (Fin.init γ) (Fin.init β)
    refine ⟨φ - γ (Fin.last p) * (G.edgeFinset.card : ℝ) / 2, ?_⟩
    rw [qaoaTrialState_succ, hφ, maxCutQAOALayers, Circuit.eval_append, Circuit.eval_append,
      circuit_eval_eq_toEuclideanCLM (mixerLayer n _),
      circuit_eval_eq_toEuclideanCLM (maxCutPhaseCircuit G _),
      mixerLayer_matrix, maxCutPhaseCircuit_matrix,
      Matrix.mul_smul, map_smul, map_smul, map_mul, smul_apply, clm_mul_apply,
      smul_smul, ← Complex.exp_add]
    congr 2
    push_cast
    ring

/-- Running `maxCutQAOACircuit G γ β` on `|0⟩^{⊗ n}` prepares `qaoaTrialState (H_G) γ β` up to
an explicit global phase (`main.tex:83-99`). -/
theorem maxCutQAOACircuit_run {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {p : ℕ} (γ β : Fin p → ℝ) :
    ∃ φ : ℝ,
      qaoaTrialState (maxCutHamiltonian G) γ β =
        Complex.exp (Complex.I * (φ : ℂ)) • (maxCutQAOACircuit G γ β).run (fun _ ↦ false) := by
  obtain ⟨φ, hφ⟩ := maxCutQAOALayers_eval G γ β
  refine ⟨φ, ?_⟩
  rw [hφ, maxCutQAOACircuit]
  change _ = Complex.exp (Complex.I * (φ : ℂ)) •
    (hadamardLayer n ++ maxCutQAOALayers G γ β).eval (ket (fun _ ↦ false))
  rw [Circuit.eval_append]
  have hrun : (hadamardLayer n).eval (ket (fun _ ↦ false)) = plusState (Fin n) :=
    hadamardLayer_eval_zero n
  rw [hrun]

/-- Exact objective expectation preservation for the circuit implementation (covering both Standard
QAOA `Gphase = Gobj` and Sparse QAOA `Gphase = G'`): `⟨H_{Gobj}⟩` of `maxCutQAOACircuit Gphase`
equals `⟨H_{Gobj}⟩` of `qaoaTrialState (H_{Gphase})` (`main.tex:83-99, 166-167`). -/
theorem maxCutQAOACircuit_expectation {n : ℕ} (Gobj Gphase : SimpleGraph (Fin n))
    [DecidableRel Gobj.Adj] [DecidableRel Gphase.Adj] {p : ℕ} (γ β : Fin p → ℝ) :
    expectation (maxCutHamiltonian Gobj) ((maxCutQAOACircuit Gphase γ β).run (fun _ ↦ false)) =
      expectation (maxCutHamiltonian Gobj) (qaoaTrialState (maxCutHamiltonian Gphase) γ β) := by
  obtain ⟨φ, hφ⟩ := maxCutQAOACircuit_run Gphase γ β
  rw [hφ]
  have hnorm : ‖Complex.exp (Complex.I * (φ : ℂ))‖ = 1 := by
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  exact (expectation_maxCut_smul_unit Gobj hnorm _).symm

/-- Exact total gate-count reduction when sparsifying `G` to a spanning subgraph `G' ≤ G`
(`main.tex:147, 202`): removing `k = |E(G)| - |E(G')|` edges removes `3 p k` gates. -/
theorem maxCutQAOACircuit_length_sparsified {n : ℕ} {G G' : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] [DecidableRel G'.Adj] (hle : G' ≤ G) {p : ℕ} (γ β : Fin p → ℝ) :
    (maxCutQAOACircuit G' γ β).length + 3 * p * (G.edgeFinset.card - G'.edgeFinset.card) =
      (maxCutQAOACircuit G γ β).length := by
  have hcard : G'.edgeFinset.card ≤ G.edgeFinset.card :=
    Finset.card_le_card (SimpleGraph.edgeFinset_mono hle)
  set d := G.edgeFinset.card - G'.edgeFinset.card
  have hadd : G'.edgeFinset.card + d = G.edgeFinset.card := Nat.add_sub_of_le hcard
  rw [maxCutQAOACircuit_length, maxCutQAOACircuit_length, ← hadd]
  ring

/-- Exact CNOT-count reduction when sparsifying `G` to `G' ≤ G` (`main.tex:147, 202`): removing
`k = |E(G)| - |E(G')|` edges saves `2 p k` CNOT gates. -/
theorem cnotCount_sparsified {n : ℕ} {G G' : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] [DecidableRel G'.Adj] (hle : G' ≤ G) {p : ℕ} (γ β : Fin p → ℝ) :
    cnotCount (maxCutQAOACircuit G' γ β) + 2 * p * (G.edgeFinset.card - G'.edgeFinset.card) =
      cnotCount (maxCutQAOACircuit G γ β) := by
  have hcard : G'.edgeFinset.card ≤ G.edgeFinset.card :=
    Finset.card_le_card (SimpleGraph.edgeFinset_mono hle)
  set d := G.edgeFinset.card - G'.edgeFinset.card
  have hadd : G'.edgeFinset.card + d = G.edgeFinset.card := Nat.add_sub_of_le hcard
  rw [cnotCount_maxCutQAOACircuit, cnotCount_maxCutQAOACircuit, ← hadd]
  ring

/-- Depth-scaling CNOT equivalence (`main.tex:194, 217`): when a sparsified graph `G'` keeps at
most `2/3` of the edges of `G`, depth `3k` on `G'` uses at most as many CNOTs (and phase gates)
as depth `2k` on `G`. -/
theorem cnotCount_depth_scaling_two_thirds {n : ℕ} {G G' : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] [DecidableRel G'.Adj]
    (hfrac : 3 * G'.edgeFinset.card ≤ 2 * G.edgeFinset.card) (k : ℕ)
    (γ' β' : Fin (3 * k) → ℝ) (γ β : Fin (2 * k) → ℝ) :
    cnotCount (maxCutQAOACircuit G' γ' β') ≤ cnotCount (maxCutQAOACircuit G γ β) := by
  rw [cnotCount_maxCutQAOACircuit, cnotCount_maxCutQAOACircuit]
  have hmul : 2 * k * (3 * G'.edgeFinset.card) ≤ 2 * k * (2 * G.edgeFinset.card) :=
    Nat.mul_le_mul_left (2 * k) hfrac
  linarith

/-- Alternating layers for Algorithm 3 (Cut QAOA, `alg:cut_qaoa`, `main.tex:242-252`). -/
noncomputable def cutQAOALayers {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (x₀ : Fin n → Bool) :
    {p : ℕ} → (Fin p → ℝ) → (Fin p → ℝ) → (Fin p → ℝ) → Circuit n
  | 0, _, _, _ => []
  | p + 1, γ₁, γ₂, β =>
      cutQAOALayers G x₀ (Fin.init γ₁) (Fin.init γ₂) (Fin.init β) ++
        maxCutPhaseCircuit (cutSubgraph G x₀) (γ₁ (Fin.last p)) ++
        maxCutPhaseCircuit (nonCutSubgraph G x₀) (γ₂ (Fin.last p)) ++
        mixerLayer n (2 * β (Fin.last p))

/-- Full `p`-level Cut QAOA circuit (`alg:cut_qaoa`, `main.tex:242-252`). -/
noncomputable def cutQAOACircuit {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (x₀ : Fin n → Bool) {p : ℕ} (γ₁ γ₂ β : Fin p → ℝ) : Circuit n :=
  hadamardLayer n ++ cutQAOALayers G x₀ γ₁ γ₂ β

private theorem card_edgeFinset_cut_add_nonCut {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x₀ : V → Bool) :
    (cutSubgraph G x₀).edgeFinset.card + (nonCutSubgraph G x₀).edgeFinset.card =
      G.edgeFinset.card := by
  classical
  have hunion : (cutSubgraph G x₀).edgeFinset ∪ (nonCutSubgraph G x₀).edgeFinset =
      G.edgeFinset := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      rw [Finset.mem_union, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeFinset,
        SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.mem_edgeSet,
        SimpleGraph.mem_edgeSet, cutSubgraph_adj, nonCutSubgraph_adj]
      by_cases h : x₀ u = x₀ v <;> simp [h]
  have hdisj : Disjoint (cutSubgraph G x₀).edgeFinset (nonCutSubgraph G x₀).edgeFinset := by
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    induction e using Sym2.ind with
    | _ u v =>
      have h1 := (cutSubgraph_adj G x₀ u v).mp (SimpleGraph.mem_edgeFinset.mp he₁)
      have h2 := (nonCutSubgraph_adj G x₀ u v).mp (SimpleGraph.mem_edgeFinset.mp he₂)
      exact h1.2 h2.2
  rw [← hunion, Finset.card_union_of_disjoint hdisj]

theorem cutQAOALayers_length {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (x₀ : Fin n → Bool) :
    ∀ {p : ℕ} (γ₁ γ₂ β : Fin p → ℝ),
      (cutQAOALayers G x₀ γ₁ γ₂ β).length = p * (3 * G.edgeFinset.card + n)
  | 0, _, _, _ => by simp [cutQAOALayers]
  | p + 1, γ₁, γ₂, β => by
    have hsum := card_edgeFinset_cut_add_nonCut G x₀
    simp only [cutQAOALayers, List.length_append, cutQAOALayers_length,
      maxCutPhaseCircuit_length, mixerLayer_length]
    rw [← hsum]
    ring

/-- Cut QAOA uses the exact same total gate count as standard QAOA (`main.tex:242`). -/
theorem cutQAOACircuit_length_eq_standard {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (x₀ : Fin n → Bool) {p : ℕ} (γ₁ γ₂ β : Fin p → ℝ) :
    (cutQAOACircuit G x₀ γ₁ γ₂ β).length = (maxCutQAOACircuit G γ₁ β).length := by
  simp [cutQAOACircuit, maxCutQAOACircuit, hadamardLayer_length, cutQAOALayers_length,
    maxCutQAOALayers_length]

theorem cnotCount_cutQAOALayers {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (x₀ : Fin n → Bool) :
    ∀ {p : ℕ} (γ₁ γ₂ β : Fin p → ℝ),
      cnotCount (cutQAOALayers G x₀ γ₁ γ₂ β) = p * (2 * G.edgeFinset.card)
  | 0, _, _, _ => by simp [cutQAOALayers]
  | p + 1, γ₁, γ₂, β => by
    have hsum := card_edgeFinset_cut_add_nonCut G x₀
    simp only [cutQAOALayers, cnotCount_append, cnotCount_cutQAOALayers,
      cnotCount_maxCutPhaseCircuit, cnotCount_mixerLayer, add_zero]
    rw [← hsum]
    ring

/-- Cut QAOA uses the exact same CNOT count as standard QAOA (`main.tex:242`). -/
theorem cnotCount_cutQAOACircuit_eq_standard {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (x₀ : Fin n → Bool) {p : ℕ} (γ₁ γ₂ β : Fin p → ℝ) :
    cnotCount (cutQAOACircuit G x₀ γ₁ γ₂ β) = cnotCount (maxCutQAOACircuit G γ₁ β) := by
  simp [cutQAOACircuit, maxCutQAOACircuit, cnotCount_hadamardLayer, cnotCount_cutQAOALayers,
    cnotCount_maxCutQAOALayers]

theorem cutQAOALayers_isOver {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (x₀ : Fin n → Bool) :
    ∀ {p : ℕ} (γ₁ γ₂ β : Fin p → ℝ), (cutQAOALayers G x₀ γ₁ γ₂ β).IsOver qaoaBasisGateSet
  | 0, _, _, _ => fun _ hg ↦ nomatch hg
  | p + 1, γ₁, γ₂, β => by
    intro g hg
    simp only [cutQAOALayers, List.mem_append] at hg
    rcases hg with ((hg | hg) | hg) | hg
    · exact cutQAOALayers_isOver G x₀ (Fin.init γ₁) (Fin.init γ₂) (Fin.init β) g hg
    · exact maxCutPhaseCircuit_isOver (cutSubgraph G x₀) _ g hg
    · exact maxCutPhaseCircuit_isOver (nonCutSubgraph G x₀) _ g hg
    · exact mixerLayer_isOver n _ g hg

theorem cutQAOACircuit_isOver {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (x₀ : Fin n → Bool) {p : ℕ} (γ₁ γ₂ β : Fin p → ℝ) :
    (cutQAOACircuit G x₀ γ₁ γ₂ β).IsOver qaoaBasisGateSet := by
  intro g hg
  simp only [cutQAOACircuit, List.mem_append] at hg
  rcases hg with hg | hg
  · exact hadamardLayer_isOver n g hg
  · exact cutQAOALayers_isOver G x₀ γ₁ γ₂ β g hg

theorem cutQAOALayers_eval {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (x₀ : Fin n → Bool) :
    ∀ {p : ℕ} (γ₁ γ₂ β : Fin p → ℝ),
      ∃ φ : ℝ,
        cutQAOAState G x₀ γ₁ γ₂ β =
          Complex.exp (Complex.I * (φ : ℂ)) •
            (cutQAOALayers G x₀ γ₁ γ₂ β).eval (plusState (Fin n))
  | 0, _, _, _ => ⟨0, by simp [cutQAOALayers, Circuit.eval_nil]⟩
  | p + 1, γ₁, γ₂, β => by
    obtain ⟨φ, hφ⟩ := cutQAOALayers_eval G x₀ (Fin.init γ₁) (Fin.init γ₂) (Fin.init β)
    refine ⟨φ - γ₁ (Fin.last p) * ((cutSubgraph G x₀).edgeFinset.card : ℝ) / 2 -
      γ₂ (Fin.last p) * ((nonCutSubgraph G x₀).edgeFinset.card : ℝ) / 2, ?_⟩
    rw [cutQAOAState_succ, hφ,
      twoParamPhaseOp_eq_mul_of_commute (commute_maxCutHamiltonian _ _),
      maxCutPhaseCircuit_matrix (cutSubgraph G x₀),
      maxCutPhaseCircuit_matrix (nonCutSubgraph G x₀),
      cutQAOALayers, Circuit.eval_append, Circuit.eval_append, Circuit.eval_append,
      circuit_eval_eq_toEuclideanCLM (mixerLayer n _),
      circuit_eval_eq_toEuclideanCLM (maxCutPhaseCircuit (nonCutSubgraph G x₀) _),
      circuit_eval_eq_toEuclideanCLM (maxCutPhaseCircuit (cutSubgraph G x₀) _),
      mixerLayer_matrix]
    have hcomm_c :
        ((maxCutPhaseCircuit (cutSubgraph G x₀) (γ₁ (Fin.last p))).matrix :
            Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
          ((maxCutPhaseCircuit (nonCutSubgraph G x₀) (γ₂ (Fin.last p))).matrix :
            Matrix (Fin n → Bool) (Fin n → Bool) ℂ) =
        ((maxCutPhaseCircuit (nonCutSubgraph G x₀) (γ₂ (Fin.last p))).matrix :
            Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
          ((maxCutPhaseCircuit (cutSubgraph G x₀) (γ₁ (Fin.last p))).matrix :
            Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
      have h1 := maxCutPhaseCircuit_matrix (cutSubgraph G x₀) (γ₁ (Fin.last p))
      have h2 := maxCutPhaseCircuit_matrix (nonCutSubgraph G x₀) (γ₂ (Fin.last p))
      set c₁ := Complex.exp
        (-Complex.I * (γ₁ (Fin.last p) : ℂ) * ((cutSubgraph G x₀).edgeFinset.card : ℂ) / 2)
      set c₂ := Complex.exp
        (-Complex.I * (γ₂ (Fin.last p) : ℂ) * ((nonCutSubgraph G x₀).edgeFinset.card : ℂ) / 2)
      have hc₁ : c₁ ≠ 0 := Complex.exp_ne_zero _
      have hc₂ : c₂ ≠ 0 := Complex.exp_ne_zero _
      have hph : Commute (phaseOp (maxCutHamiltonian (cutSubgraph G x₀)) (γ₁ (Fin.last p)))
          (phaseOp (maxCutHamiltonian (nonCutSubgraph G x₀)) (γ₂ (Fin.last p))) :=
        commute_phaseOp (commute_maxCutHamiltonian _ _) _ _
      have hprod : (c₁ * c₂) •
          (((maxCutPhaseCircuit (cutSubgraph G x₀) (γ₁ (Fin.last p))).matrix :
              Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
            ((maxCutPhaseCircuit (nonCutSubgraph G x₀) (γ₂ (Fin.last p))).matrix :
              Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) =
          (c₁ * c₂) •
          (((maxCutPhaseCircuit (nonCutSubgraph G x₀) (γ₂ (Fin.last p))).matrix :
              Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *
            ((maxCutPhaseCircuit (cutSubgraph G x₀) (γ₁ (Fin.last p))).matrix :
              Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) := by
        calc
          _ = (c₁ • ((maxCutPhaseCircuit (cutSubgraph G x₀) (γ₁ (Fin.last p))).matrix :
                Matrix _ _ ℂ)) *
              (c₂ • ((maxCutPhaseCircuit (nonCutSubgraph G x₀) (γ₂ (Fin.last p))).matrix :
                Matrix _ _ ℂ)) := by
            rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
          _ = phaseOp (maxCutHamiltonian (cutSubgraph G x₀)) (γ₁ (Fin.last p)) *
              phaseOp (maxCutHamiltonian (nonCutSubgraph G x₀)) (γ₂ (Fin.last p)) := by
            rw [← h1, ← h2]
          _ = phaseOp (maxCutHamiltonian (nonCutSubgraph G x₀)) (γ₂ (Fin.last p)) *
              phaseOp (maxCutHamiltonian (cutSubgraph G x₀)) (γ₁ (Fin.last p)) := hph
          _ = (c₂ • ((maxCutPhaseCircuit (nonCutSubgraph G x₀) (γ₂ (Fin.last p))).matrix :
                Matrix _ _ ℂ)) *
              (c₁ • ((maxCutPhaseCircuit (cutSubgraph G x₀) (γ₁ (Fin.last p))).matrix :
                Matrix _ _ ℂ)) := by
            rw [h1, h2]
          _ = _ := by
            rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm c₂ c₁]
      exact smul_right_injective _ (mul_ne_zero hc₁ hc₂) hprod
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul, hcomm_c,
      map_smul, map_smul, map_smul, map_mul, map_mul, smul_apply, smul_apply,
      clm_mul_apply, clm_mul_apply,
      smul_smul, smul_smul, ← Complex.exp_add, ← Complex.exp_add]
    congr 2
    push_cast
    ring

/-- Running `cutQAOACircuit G x₀ γ₁ γ₂ β` on `|0⟩^{⊗ n}` reproduces the exact Cut QAOA objective
expectation (`alg:cut_qaoa`, `main.tex:244-252`). -/
theorem cutQAOACircuit_expectation {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (x₀ : Fin n → Bool) {p : ℕ} (γ₁ γ₂ β : Fin p → ℝ) :
    expectation (maxCutHamiltonian G) ((cutQAOACircuit G x₀ γ₁ γ₂ β).run (fun _ ↦ false)) =
      expectation (maxCutHamiltonian G) (cutQAOAState G x₀ γ₁ γ₂ β) := by
  obtain ⟨φ, hφ⟩ := cutQAOALayers_eval G x₀ γ₁ γ₂ β
  have hrun : (cutQAOACircuit G x₀ γ₁ γ₂ β).run (fun _ ↦ false) =
      (cutQAOALayers G x₀ γ₁ γ₂ β).eval (plusState (Fin n)) := by
    rw [cutQAOACircuit]
    change (hadamardLayer n ++ cutQAOALayers G x₀ γ₁ γ₂ β).eval (ket (fun _ ↦ false)) = _
    rw [Circuit.eval_append]
    have hH : (hadamardLayer n).eval (ket (fun _ ↦ false)) = plusState (Fin n) :=
      hadamardLayer_eval_zero n
    rw [hH]
  rw [hrun, hφ]
  have hnorm : ‖Complex.exp (Complex.I * (φ : ℂ))‖ = 1 := by
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  exact (expectation_maxCut_smul_unit G hnorm _).symm

end FullCircuits

section Reparameterization

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem phaseOp_maxCut_eq_globalPhase_zz (G : SimpleGraph V) [DecidableRel G.Adj] (γ : ℝ) :
    phaseOp (maxCutHamiltonian G) γ =
      Complex.exp (-Complex.I * (γ : ℂ) * ((G.edgeFinset.card : ℝ) / 2 : ℂ)) •
        phaseOp (zzHamiltonian G) (-γ / 2) := by
  rw [maxCutHamiltonian_eq_const_sub_half_zz, phaseOp_add_scalar,
    phaseOp_eq_unitaryExp, phaseOp_eq_unitaryExp, unitaryExp_smul]
  congr 2
  · push_cast; ring
  · ring

theorem qaoaTrialState_maxCut_eq_globalPhase_zz (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∀ {p : ℕ} (γ β : Fin p → ℝ),
      ∃ φ : ℝ,
        qaoaTrialState (maxCutHamiltonian G) γ β =
          Complex.exp (Complex.I * (φ : ℂ)) •
            qaoaTrialState (zzHamiltonian G) (fun l ↦ -(γ l) / 2) β
  | 0, _, _ => ⟨0, by simp⟩
  | p + 1, γ, β => by
    obtain ⟨φ, hφ⟩ := qaoaTrialState_maxCut_eq_globalPhase_zz G (Fin.init γ) (Fin.init β)
    refine ⟨φ - γ (Fin.last p) * ((G.edgeFinset.card : ℝ) / 2), ?_⟩
    rw [qaoaTrialState_succ, qaoaTrialState_succ, hφ, phaseOp_maxCut_eq_globalPhase_zz]
    have hinit : Fin.init (fun l ↦ -(γ l) / 2) = fun l ↦ -(Fin.init γ l) / 2 := rfl
    rw [hinit, Matrix.mul_smul, map_smul, map_smul, smul_apply, smul_smul, ← Complex.exp_add]
    congr 2
    push_cast
    ring

/-- Reparameterization invariance (`main.tex:87-99, 143`): using `exp(-i θ σ_i^z σ_j^z)`
(`zzHamiltonian`) vs `exp(-i γ (I - σ_i^z σ_j^z)/2)` (`maxCutHamiltonian`) yields the exact same
optimal `p`-level QAOA expectation value. -/
theorem optQAOAExpectation_zz_eq_maxCut (Gobj Gphase : SimpleGraph V) [DecidableRel Gobj.Adj]
    [DecidableRel Gphase.Adj] (p : ℕ) :
    optQAOAExpectation (maxCutHamiltonian Gobj) (zzHamiltonian Gphase) p =
      optQAOAExpectation (maxCutHamiltonian Gobj) (maxCutHamiltonian Gphase) p := by
  apply le_antisymm
  · refine optQAOAExpectation_le_of_forall Gobj (zzHamiltonian Gphase) p fun θ β ↦ ?_
    obtain ⟨φ, hφ⟩ := qaoaTrialState_maxCut_eq_globalPhase_zz Gphase (fun l ↦ -2 * θ l) β
    have harg : (fun l ↦ -(-2 * θ l) / 2) = θ := by ext l; ring
    rw [harg] at hφ
    have hnorm : ‖Complex.exp (Complex.I * (φ : ℂ))‖ = 1 := by
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    have heq : expectation (maxCutHamiltonian Gobj)
        (qaoaTrialState (zzHamiltonian Gphase) θ β) =
        expectation (maxCutHamiltonian Gobj)
          (qaoaTrialState (maxCutHamiltonian Gphase) (fun l ↦ -2 * θ l) β) := by
      rw [hφ, expectation_maxCut_smul_unit Gobj hnorm]
    rw [heq]
    exact expectation_le_optQAOAExpectation Gobj (maxCutHamiltonian_isHermitian Gphase) _ _
  · refine optQAOAExpectation_le_of_forall Gobj (maxCutHamiltonian Gphase) p fun γ β ↦ ?_
    obtain ⟨φ, hφ⟩ := qaoaTrialState_maxCut_eq_globalPhase_zz Gphase γ β
    have hnorm : ‖Complex.exp (Complex.I * (φ : ℂ))‖ = 1 := by
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    rw [hφ, expectation_maxCut_smul_unit Gobj hnorm]
    exact expectation_le_optQAOAExpectation Gobj (zzHamiltonian_isHermitian Gphase) _ _

end Reparameterization

end Papers.arxiv_2205_00118
