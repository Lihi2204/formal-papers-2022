module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robbie King, "An Improved Approximation
   Algorithm for Quantum Max-Cut", arXiv:2209.02589, https://arxiv.org/abs/2209.02589, DOI:
   https://doi.org/10.22331/q-2023-11-09-1180. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_02589.ProductStateGaussian
public import Papers.arxiv_2209_02589.Starbound
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import CslibFrontier.Foundations.Probability.Gaussian.Correlated
import CslibFrontier.Foundations.Probability.Gaussian.Multivariate
import TauCeti.Analysis.Matrix.GramFactorization
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Gharibian–Parekh Product-State Rounding (`arXiv:2209.02589`, Sections 2 & 5)

This module formalizes Section 5 (Gharibian–Parekh rounding on `Lasserre_2(H)`) and the single-edge
`1 / 2` product-state barrier from Section 2 (`main.tex:87, 366`) of Robbie King, *An Improved
Approximation Algorithm for Quantum Max-Cut* (`arXiv:2209.02589`):

- Single-edge instance `singleEdgeGraph`: `‖qmcHamiltonian singleEdgeGraph‖ = 2` and
  `‖eprHamiltonian singleEdgeGraph‖ = 2`, while every product state achieves energy at most `1`
  (`single_edge_product_state_energy_le_one`, `single_edge_epr_product_state_energy_le_one`).
- The repaired product-state lower-bound function `gpLowerBound` (`f(x)` with squared fourth
  argument `(-(1 + 2x)/3)^2` inside `₂F₁(1/2, 1/2; 5/2; ·)`), together with the compiling
  counterexample `eq_prod_missing_square_counterexample` showing that the literal unsquared formula
  in `main.tex:355` violates `f(1) = 1` and gives ratio `< 0.498` at `x = 1`.
- GP correlation matrix `gpCorrMatrix`, Gram vectors `gpGramVec`, standard 3D Gaussian measure
  `gpGaussianMeasure`, unit Bloch vectors `gpBlochVec`, and **Lemma `eq_prod`**
  (`main.tex:353-362`): `gp_rounding_expected_edge_energy_eq` /
  `gp_rounding_expected_edge_energy_ge`.
-/

public section

open Matrix Complex Finset MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace Matrix.Norms.L2Operator ComplexOrder

namespace Papers.arxiv_2209_02589

/-! ### Single-edge `1 / 2` product-state barrier (`main.tex:87, 366`) -/

/-- The single isolated edge graph on `Fin 2` with weight `1` on `s(0, 1)` (`main.tex:87`). -/
noncomputable def singleEdgeGraph : WeightedGraph (Fin 2) where
  graph := ⊤
  weight e := if e = s((0 : Fin 2), 1) then 1 else 0
  weight_nonneg e := by split_ifs <;> norm_num
  weight_eq_zero_of_not_mem e he := by
    have hne : e ≠ s((0 : Fin 2), 1) := by
      intro h
      subst h
      exact he (by simp)
    simp [hne]

theorem singleEdgeGraph_totalWeight : singleEdgeGraph.totalWeight = 1 := by
  classical
  rw [singleEdgeGraph.totalWeight_eq_sum_edgeFinset]
  have hedge : singleEdgeGraph.graph.edgeFinset = {s((0 : Fin 2), 1)} := by
    ext e
    rw [SimpleGraph.mem_edgeFinset, Finset.mem_singleton]
    induction e using Sym2.ind with
    | _ a b =>
      rw [SimpleGraph.mem_edgeSet]
      fin_cases a <;> fin_cases b <;> simp [singleEdgeGraph, Sym2.eq_swap]
  rw [hedge, Finset.sum_singleton]
  simp [singleEdgeGraph]

theorem qmcHamiltonian_singleEdgeGraph :
    qmcHamiltonian singleEdgeGraph = qmcTerm (0 : Fin 2) 1 := by
  rw [qmcHamiltonian_eq_sum]
  have hsub : ∑ e : Sym2 (Fin 2), (singleEdgeGraph.weight e : ℂ) • qmcEdgeOp e =
      (singleEdgeGraph.weight s((0 : Fin 2), 1) : ℂ) • qmcEdgeOp s((0 : Fin 2), 1) := by
    refine Finset.sum_eq_single s((0 : Fin 2), 1) (fun e _ he ↦ ?_)
      (fun h ↦ absurd (Finset.mem_univ _) h)
    simp [singleEdgeGraph, he]
  rw [hsub]
  have hw : (singleEdgeGraph.weight s((0 : Fin 2), 1) : ℂ) = 1 := by simp [singleEdgeGraph]
  rw [hw, one_smul, qmcEdgeOp_mk (by decide)]

theorem eprHamiltonian_singleEdgeGraph :
    eprHamiltonian singleEdgeGraph = eprTerm (0 : Fin 2) 1 := by
  rw [eprHamiltonian_eq_sum]
  have hsub : ∑ e : Sym2 (Fin 2), (singleEdgeGraph.weight e : ℂ) • eprEdgeOp e =
      (singleEdgeGraph.weight s((0 : Fin 2), 1) : ℂ) • eprEdgeOp s((0 : Fin 2), 1) := by
    refine Finset.sum_eq_single s((0 : Fin 2), 1) (fun e _ he ↦ ?_)
      (fun h ↦ absurd (Finset.mem_univ _) h)
    simp [singleEdgeGraph, he]
  rw [hsub]
  have hw : (singleEdgeGraph.weight s((0 : Fin 2), 1) : ℂ) = 1 := by simp [singleEdgeGraph]
  rw [hw, one_smul, eprEdgeOp_mk (by decide)]

private def fin2PairEquiv : (Fin 2 → Fin 2) ≃ Fin 2 × Fin 2 where
  toFun b := (b 0, b 1)
  invFun p := ![p.1, p.2]
  left_inv b := by ext k; fin_cases k <;> rfl
  right_inv p := by rfl

private theorem fin2PairEquiv_symm_apply (p : Fin 2 × Fin 2) :
    fin2PairEquiv.symm p = ![p.1, p.2] := by
  rfl

private theorem twoQubitOp_fin2_apply (A B : Matrix (Fin 2) (Fin 2) ℂ) (b c : Fin 2 → Fin 2) :
    twoQubitOp (0 : Fin 2) 1 A B b c = A (b 0) (c 0) * B (b 1) (c 1) := by
  rw [twoQubitOp_eq_mul, singleQubitOp_eq_kronFamily, singleQubitOp_eq_kronFamily, kronFamily_mul,
    kronFamily_apply, Fin.prod_univ_two]
  simp only [Function.update_self, Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide),
    Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide), Matrix.mul_one, Matrix.one_mul]

private theorem stateEnergy_two_pureState {ι : Type*} [Fintype ι]
    (φ ψ : EuclideanSpace ℂ ι) :
    stateEnergy ((2 : ℂ) • Cslib.Quantum.pureState φ) ψ = 2 * ‖inner ℂ φ ψ‖ ^ 2 := by
  have hmul : (((2 : ℂ) • Cslib.Quantum.pureState φ) *ᵥ ψ.ofLp) =
      (2 * inner ℂ φ ψ) • φ.ofLp := by
    ext i
    simp only [mulVec, dotProduct, Matrix.smul_apply, Cslib.Quantum.pureState_apply,
      Pi.smul_apply, Pi.star_apply, smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hquad : star ψ.ofLp ⬝ᵥ (((2 : ℂ) • Cslib.Quantum.pureState φ) *ᵥ ψ.ofLp) =
      ((2 * ‖inner ℂ φ ψ‖ ^ 2 : ℝ) : ℂ) := by
    rw [hmul, dotProduct_smul, smul_eq_mul]
    have hconj : star ψ.ofLp ⬝ᵥ φ.ofLp = star (inner ℂ φ ψ) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_dotProduct, dotProduct_comm]
    rw [hconj]
    have hnorm : inner ℂ φ ψ * star (inner ℂ φ ψ) = ((‖inner ℂ φ ψ‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    calc
      2 * inner ℂ φ ψ * star (inner ℂ φ ψ) = 2 * (inner ℂ φ ψ * star (inner ℂ φ ψ)) := by ring
      _ = 2 * ((‖inner ℂ φ ψ‖ ^ 2 : ℝ) : ℂ) := by rw [hnorm]
      _ = ((2 * ‖inner ℂ φ ψ‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [stateEnergy_eq_re, hquad, Complex.ofReal_re]

/-- On the single isolated edge, `‖H‖ = 2` (attained by the singlet state, `main.tex:87`). -/
theorem single_edge_qmc_norm : ‖qmcHamiltonian singleEdgeGraph‖ = 2 := by
  let ψS : EuclideanSpace ℂ (Fin 2 → Fin 2) :=
    WithLp.toLp 2 fun b ↦ singletKet.ofLp (b 0, b 1)
  have hnorm_ψS : ‖ψS‖ = 1 := by
    have hsq : ‖ψS‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have heq : ∑ b : Fin 2 → Fin 2, ‖ψS.ofLp b‖ ^ 2 =
          ∑ p : Fin 2 × Fin 2, ‖singletKet.ofLp p‖ ^ 2 :=
        Fintype.sum_equiv fin2PairEquiv _ _ fun _ ↦ rfl
      rw [heq, ← EuclideanSpace.norm_sq_eq, norm_singletKet, one_pow]
    nlinarith [norm_nonneg ψS]
  have hH : qmcHamiltonian singleEdgeGraph = (2 : ℂ) • Cslib.Quantum.pureState ψS := by
    rw [qmcHamiltonian_singleEdgeGraph, qmcTerm_eq_pauli_comb]
    have h2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 2⁻¹ := by
      rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
      push_cast; rfl
    have hp : (2⁻¹ : ℂ) * (1 + 1) = 1 := by norm_num
    have hm : (2⁻¹ : ℂ) * (-1 - 1) = -1 := by norm_num
    ext b c
    obtain ⟨⟨b0, b1⟩, rfl⟩ := fin2PairEquiv.symm.surjective b
    obtain ⟨⟨c0, c1⟩, rfl⟩ := fin2PairEquiv.symm.surjective c
    simp only [fin2PairEquiv_symm_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
      twoQubitOp_fin2_apply, Cslib.Quantum.pureState_apply, smul_eq_mul, ψS, singletKet_apply]
    fin_cases b0 <;> fin_cases b1 <;> fin_cases c0 <;> fin_cases c1 <;>
      simp [pauliX_apply, pauliY_apply, pauliZ_apply, h2, hp, hm]
  have hge : 2 ≤ ‖qmcHamiltonian singleEdgeGraph‖ := by
    calc
      (2 : ℝ) = stateEnergy ((2 : ℂ) • Cslib.Quantum.pureState ψS) ψS := by
        rw [stateEnergy_two_pureState, inner_self_eq_norm_sq_to_K, hnorm_ψS]; simp
      _ = stateEnergy (qmcHamiltonian singleEdgeGraph) ψS := by rw [hH]
      _ ≤ ‖qmcHamiltonian singleEdgeGraph‖ := stateEnergy_le_norm _ hnorm_ψS
  have hle : ‖qmcHamiltonian singleEdgeGraph‖ ≤ 2 := by
    obtain ⟨ψ, hψ, heq⟩ :=
      exists_unit_stateEnergy_eq_norm (qmcHamiltonian_posSemidef singleEdgeGraph)
    rw [← heq, hH, stateEnergy_two_pureState]
    have hcs : ‖inner ℂ ψS ψ‖ ≤ 1 := by
      calc
        ‖inner ℂ ψS ψ‖ ≤ ‖ψS‖ * ‖ψ‖ := norm_inner_le_norm ψS ψ
        _ = 1 := by rw [hnorm_ψS, hψ, mul_one]
    nlinarith [norm_nonneg (inner ℂ ψS ψ)]
  exact le_antisymm hle hge

/-- Every product state on the single isolated edge has QMC energy at most `1 = (1 / 2) ‖H‖`
(`main.tex:87, 366`). -/
theorem single_edge_product_state_energy_le_one
    {u : Fin 2 → EuclideanSpace ℂ (Fin 2)} (hu : ∀ k, ‖u k‖ = 1) :
    stateEnergy (qmcHamiltonian singleEdgeGraph) (productKet u) ≤ 1 := by
  rw [qmcHamiltonian_singleEdgeGraph, stateEnergy_qmcTerm_productKet hu (by decide)]
  have h0 : blochVec (u 0) ⬝ᵥ blochVec (u 0) = 1 := blochVec_dotProduct_self (hu 0)
  have h1 : blochVec (u 1) ⬝ᵥ blochVec (u 1) = 1 := blochVec_dotProduct_self (hu 1)
  have hcs : -1 ≤ blochVec (u 0) ⬝ᵥ blochVec (u 1) := by
    simp only [dotProduct, Fin.sum_univ_three] at h0 h1 ⊢
    nlinarith [sq_nonneg (blochVec (u 0) 0 + blochVec (u 1) 0),
      sq_nonneg (blochVec (u 0) 1 + blochVec (u 1) 1),
      sq_nonneg (blochVec (u 0) 2 + blochVec (u 1) 2)]
  linarith

/-- On the single isolated edge, `‖G‖ = 2` (attained by the EPR pair, `main.tex:87`). -/
theorem single_edge_epr_norm : ‖eprHamiltonian singleEdgeGraph‖ = 2 := by
  let ψE : EuclideanSpace ℂ (Fin 2 → Fin 2) :=
    WithLp.toLp 2 fun b ↦ eprKet.ofLp (b 0, b 1)
  have hnorm_ψE : ‖ψE‖ = 1 := by
    have hsq : ‖ψE‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have heq : ∑ b : Fin 2 → Fin 2, ‖ψE.ofLp b‖ ^ 2 =
          ∑ p : Fin 2 × Fin 2, ‖eprKet.ofLp p‖ ^ 2 :=
        Fintype.sum_equiv fin2PairEquiv _ _ fun _ ↦ rfl
      rw [heq, ← EuclideanSpace.norm_sq_eq, norm_eprKet, one_pow]
    nlinarith [norm_nonneg ψE]
  have hG : eprHamiltonian singleEdgeGraph = (2 : ℂ) • Cslib.Quantum.pureState ψE := by
    rw [eprHamiltonian_singleEdgeGraph, eprTerm_eq_pauli_comb]
    have h2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 2⁻¹ := by
      rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
      push_cast; rfl
    have hp : (2⁻¹ : ℂ) * (1 + 1) = 1 := by norm_num
    ext b c
    obtain ⟨⟨b0, b1⟩, rfl⟩ := fin2PairEquiv.symm.surjective b
    obtain ⟨⟨c0, c1⟩, rfl⟩ := fin2PairEquiv.symm.surjective c
    simp only [fin2PairEquiv_symm_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
      Matrix.one_apply, twoQubitOp_fin2_apply, Cslib.Quantum.pureState_apply, smul_eq_mul,
      ψE, eprKet_apply]
    fin_cases b0 <;> fin_cases b1 <;> fin_cases c0 <;> fin_cases c1 <;>
      simp [pauliX_apply, pauliY_apply, pauliZ_apply, h2, hp]
  have hge : 2 ≤ ‖eprHamiltonian singleEdgeGraph‖ := by
    calc
      (2 : ℝ) = stateEnergy ((2 : ℂ) • Cslib.Quantum.pureState ψE) ψE := by
        rw [stateEnergy_two_pureState, inner_self_eq_norm_sq_to_K, hnorm_ψE]; simp
      _ = stateEnergy (eprHamiltonian singleEdgeGraph) ψE := by rw [hG]
      _ ≤ ‖eprHamiltonian singleEdgeGraph‖ := stateEnergy_le_norm _ hnorm_ψE
  have hle : ‖eprHamiltonian singleEdgeGraph‖ ≤ 2 := by
    obtain ⟨ψ, hψ, heq⟩ :=
      exists_unit_stateEnergy_eq_norm (eprHamiltonian_posSemidef singleEdgeGraph)
    rw [← heq, hG, stateEnergy_two_pureState]
    have hcs : ‖inner ℂ ψE ψ‖ ≤ 1 := by
      calc
        ‖inner ℂ ψE ψ‖ ≤ ‖ψE‖ * ‖ψ‖ := norm_inner_le_norm ψE ψ
        _ = 1 := by rw [hnorm_ψE, hψ, mul_one]
    nlinarith [norm_nonneg (inner ℂ ψE ψ)]
  exact le_antisymm hle hge

/-- Every product state on the single isolated edge has EPR energy at most `1 = (1 / 2) ‖G‖`
(`main.tex:87`). -/
theorem single_edge_epr_product_state_energy_le_one
    {u : Fin 2 → EuclideanSpace ℂ (Fin 2)} (hu : ∀ k, ‖u k‖ = 1) :
    stateEnergy (eprHamiltonian singleEdgeGraph) (productKet u) ≤ 1 := by
  let side : Fin 2 → Bool := fun k ↦ decide (k = 0)
  have hbip : ∀ i j : Fin 2, singleEdgeGraph.graph.Adj i j → side i ≠ side j := by
    intro i j hadj
    fin_cases i <;> fin_cases j <;> simp_all [singleEdgeGraph, side]
  obtain ⟨_, hconj⟩ := bipartite_eprHamiltonian_conj_eq_qmcHamiltonian singleEdgeGraph side hbip
  let U := kronFamily fun k : Fin 2 ↦ if side k then pauliY else 1
  have hconj' : U * eprHamiltonian singleEdgeGraph * U = qmcHamiltonian singleEdgeGraph := hconj
  have hU_herm : U.IsHermitian := by
    change (kronFamily fun k : Fin 2 ↦ if side k then pauliY else 1)ᴴ = _
    rw [kronFamily_conjTranspose]
    congr 1; funext k
    split_ifs
    · exact pauliY_isHermitian.eq
    · exact conjTranspose_one
  have hU_sq : U * U = 1 := by
    change (kronFamily fun k : Fin 2 ↦ if side k then pauliY else 1) *
      (kronFamily fun k : Fin 2 ↦ if side k then pauliY else 1) = 1
    rw [kronFamily_mul]
    have : (fun k : Fin 2 ↦ (if side k then pauliY else 1) * (if side k then pauliY else 1)) =
        fun _ ↦ 1 := by
      funext k; split_ifs <;> simp [pauliY_mul_self]
    rw [this, kronFamily_one]
  let u' : Fin 2 → EuclideanSpace ℂ (Fin 2) := fun k ↦
    if side k then WithLp.toLp 2 (pauliY *ᵥ (u k).ofLp) else u k
  have hu' : ∀ k, ‖u' k‖ = 1 := by
    intro k
    dsimp only [u']
    split_ifs
    · have hsq : ‖WithLp.toLp 2 (pauliY *ᵥ (u k).ofLp)‖ ^ 2 = 1 := by
        have hc : ((‖WithLp.toLp 2 (pauliY *ᵥ (u k).ofLp)‖ ^ 2 : ℝ) : ℂ) = 1 := by
          rw [← star_dotProduct_self_eq_norm_sq, WithLp.ofLp_toLp, star_mulVec,
            pauliY_isHermitian.eq, dotProduct_mulVec, vecMul_vecMul, pauliY_mul_self,
            vecMul_one, star_dotProduct_self_eq_norm_sq, hu k]
          norm_num
        exact_mod_cast hc
      nlinarith [norm_nonneg (WithLp.toLp 2 (pauliY *ᵥ (u k).ofLp))]
    · exact hu k
  have hact : WithLp.toLp 2 (U *ᵥ (productKet u).ofLp) = productKet u' := by
    ext b
    simp only [U, kronFamily_mulVec_productKet, productKet_apply]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    dsimp only [u']
    split_ifs <;> simp
  have heq : stateEnergy (eprHamiltonian singleEdgeGraph) (productKet u) =
      stateEnergy (qmcHamiltonian singleEdgeGraph) (productKet u') := by
    have hinv : Uᴴ * qmcHamiltonian singleEdgeGraph * U = eprHamiltonian singleEdgeGraph := by
      rw [hU_herm.eq, ← hconj', Matrix.mul_assoc, Matrix.mul_assoc, hU_sq, Matrix.mul_one,
        ← Matrix.mul_assoc, hU_sq, Matrix.one_mul]
    rw [← hact, stateEnergy_unitary_conj, hinv]
  rw [heq]
  exact single_edge_product_state_energy_le_one hu'

/-! ### GP rounding function `f(x)` and missing-square counterexample (`main.tex:355-366`) -/

/-- Repaired GP rounding lower-bound function `f(x)` from Eq. (`eq_prod`, `main.tex:355`):
```
f(x) = 1/2 - (4 / (3 π)) * (-(1 + 2x) / 3) * ₂F₁(1/2, 1/2; 5/2; (-(1 + 2x) / 3)²).
```
Note the squared fourth argument `(-(1 + 2x)/3)^2` from BOV12 Lemma 2.1 (`main.tex:355` omits
the square). -/
noncomputable def gpLowerBound (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) - (4 / (3 * Real.pi)) * (-(1 + 2 * x) / 3) *
    hyp2F1 (1 / 2) (1 / 2) (5 / 2) ((-(1 + 2 * x) / 3) ^ 2)

theorem gpLowerBound_eq (x : ℝ) :
    gpLowerBound x =
      (1 / 2 : ℝ) + (4 / (3 * Real.pi)) * ((1 + 2 * x) / 3) *
        hyp2F1 (1 / 2) (1 / 2) (5 / 2) (((1 + 2 * x) / 3) ^ 2) := by
  unfold gpLowerBound
  have hsq : (-(1 + 2 * x) / 3) ^ 2 = ((1 + 2 * x) / 3) ^ 2 := by ring
  rw [hsq]
  ring

theorem gpLowerBound_one : gpLowerBound 1 = 1 := by
  rw [gpLowerBound_eq]
  have h1 : (1 + 2 * (1 : ℝ)) / 3 = 1 := by norm_num
  rw [h1, one_pow, hyp2F1_half_one]
  field_simp [ne_of_gt Real.pi_pos]
  ring

theorem gpLowerBound_neg_half : gpLowerBound (-(1 / 2)) = 1 / 2 := by
  rw [gpLowerBound_eq]
  norm_num

theorem gpLowerBound_nonneg {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    0 ≤ gpLowerBound x := by
  rw [gpLowerBound_eq]
  have hr_abs : |(1 + 2 * x) / 3| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
  have hz0 : 0 ≤ ((1 + 2 * x) / 3) ^ 2 := sq_nonneg _
  have hz1 : ((1 + 2 * x) / 3) ^ 2 ≤ 1 := by
    have := abs_le.mp hr_abs; nlinarith
  by_cases hpos : 0 ≤ (1 + 2 * x) / 3
  · have hF_ge : 1 ≤ hyp2F1 (1 / 2) (1 / 2) (5 / 2) (((1 + 2 * x) / 3) ^ 2) := by
      have h := hyp2F1_half_ge_sum_range hz0 hz1 1
      simpa [hyp2F1HalfCoeff_zero] using h
    have hterm : 0 ≤ (4 / (3 * Real.pi)) * ((1 + 2 * x) / 3) *
        hyp2F1 (1 / 2) (1 / 2) (5 / 2) (((1 + 2 * x) / 3) ^ 2) := by
      have hpi := Real.pi_pos
      positivity
    linarith
  · push Not at hpos
    have hF_le : hyp2F1 (1 / 2) (1 / 2) (5 / 2) (((1 + 2 * x) / 3) ^ 2) ≤ 3 * Real.pi / 8 := by
      have h := hyp2F1_half_le_sum_range_add_tail hz0 hz1 0
      simpa using h
    have hneg_r : 0 ≤ -((1 + 2 * x) / 3) := by linarith
    have hr_le : -((1 + 2 * x) / 3) ≤ 1 / 3 := by linarith [hx.1]
    have hpi : 0 < Real.pi := Real.pi_pos
    have hprod : (4 / (3 * Real.pi)) * (-((1 + 2 * x) / 3)) *
        hyp2F1 (1 / 2) (1 / 2) (5 / 2) (((1 + 2 * x) / 3) ^ 2) ≤ 1 / 6 := by
      calc
        (4 / (3 * Real.pi)) * (-((1 + 2 * x) / 3)) *
            hyp2F1 (1 / 2) (1 / 2) (5 / 2) (((1 + 2 * x) / 3) ^ 2) ≤
          (4 / (3 * Real.pi)) * (1 / 3) * (3 * Real.pi / 8) := by
            have h1 : (4 / (3 * Real.pi)) * (-((1 + 2 * x) / 3)) ≤ (4 / (3 * Real.pi)) * (1 / 3) :=
              mul_le_mul_of_nonneg_left hr_le (by positivity)
            exact mul_le_mul h1 hF_le (by
              have h := hyp2F1_half_ge_sum_range hz0 hz1 1
              simp only [Finset.sum_range_one, pow_zero, mul_one, hyp2F1HalfCoeff_zero] at h
              linarith) (by positivity)
        _ = 1 / 6 := by field_simp [ne_of_gt hpi]; ring
    linarith

/-- Literal formula printed in Eq. (`eq_prod`, `main.tex:355`), which omits the square on the
fourth argument of `₂F₁(1/2, 1/2; 5/2; ·)`. -/
noncomputable def gpLiteralFormula (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) - (4 / (3 * Real.pi)) * (-(1 + 2 * x) / 3) *
    hyp2F1 (1 / 2) (1 / 2) (5 / 2) (-(1 + 2 * x) / 3)

/-- **Counterexample to the literal unsquared formula in Eq. (`eq_prod`, `main.tex:355`)**:
at `x = 1`, the repaired formula gives `gpLowerBound 1 = 1` (matching `E_{ij} = 1` for a singlet
and ratio `1/2`), whereas the literal unsquared formula satisfies `gpLiteralFormula 1 < 9 / 10`
and gives ratio `gpLiteralFormula 1 / (1 + 1) < 0.498`, contradicting the `0.498` minimum ratio
claim at `main.tex:366`. -/
theorem eq_prod_missing_square_counterexample :
    gpLowerBound 1 = 1 ∧
      gpLiteralFormula 1 < 9 / 10 ∧
      gpLiteralFormula 1 / (1 + 1) < 498 / 1000 := by
  refine ⟨gpLowerBound_one, ?_, ?_⟩
  · have hF := hyp2F1_half_neg_one_le
    have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
    have heq : gpLiteralFormula 1 =
        1 / 2 + (4 / (3 * Real.pi)) * hyp2F1 (1 / 2) (1 / 2) (5 / 2) (-1) := by
      unfold gpLiteralFormula
      have harg : -((1 + 2 * (1 : ℝ)) / 3) = -1 := by norm_num
      have harg' : -(1 + 2 * (1 : ℝ)) / 3 = -1 := by norm_num
      rw [harg']
      ring
    rw [heq]
    have hdiv : 4 / (3 * Real.pi) < 4 / (3 * (3.1415 : ℝ)) := by
      exact div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith)
    have hF_nn : 0 ≤ hyp2F1 (1 / 2) (1 / 2) (5 / 2) (-1) ∨
        hyp2F1 (1 / 2) (1 / 2) (5 / 2) (-1) < 0 := le_or_gt 0 _
    rcases hF_nn with hnn | hneg
    · have hmul : (4 / (3 * Real.pi)) * hyp2F1 (1 / 2) (1 / 2) (5 / 2) (-1) ≤
          (4 / (3 * (3.1415 : ℝ))) * (261 / 280) := by
        exact mul_le_mul (le_of_lt hdiv) hF hnn (by positivity)
      linarith
    · have h4pos : 0 < 4 / (3 * Real.pi) := by positivity
      have : (4 / (3 * Real.pi)) * hyp2F1 (1 / 2) (1 / 2) (5 / 2) (-1) < 0 :=
        mul_neg_of_pos_of_neg h4pos hneg
      linarith
  · have hF := hyp2F1_half_neg_one_le
    have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
    have heq : gpLiteralFormula 1 =
        1 / 2 + (4 / (3 * Real.pi)) * hyp2F1 (1 / 2) (1 / 2) (5 / 2) (-1) := by
      unfold gpLiteralFormula
      have harg' : -(1 + 2 * (1 : ℝ)) / 3 = -1 := by norm_num
      rw [harg']
      ring
    rw [heq]
    have hdiv : 4 / (3 * Real.pi) < 4 / (3 * (3.1415 : ℝ)) :=
      div_lt_div_of_pos_left (by norm_num) (by positivity) (by linarith)
    rcases le_or_gt 0 (hyp2F1 (1 / 2) (1 / 2) (5 / 2) (-1)) with hnn | hneg
    · have hmul : (4 / (3 * Real.pi)) * hyp2F1 (1 / 2) (1 / 2) (5 / 2) (-1) ≤
          (4 / (3 * (3.1415 : ℝ))) * (261 / 280) :=
        mul_le_mul (le_of_lt hdiv) hF hnn (by positivity)
      linarith
    · have h4pos : 0 < 4 / (3 * Real.pi) := by positivity
      have : (4 / (3 * Real.pi)) * hyp2F1 (1 / 2) (1 / 2) (5 / 2) (-1) < 0 :=
        mul_neg_of_pos_of_neg h4pos hneg
      linarith

/-! ### GP rounding from `Lasserre_d` and Lemma `eq_prod` (`main.tex:335-362`) -/

/-- Probability distribution of the `3` i.i.d. standard Gaussian vectors `g_0, g_1, g_2 ∈ ℝ^V`
used in Gharibian–Parekh product-state rounding. -/
noncomputable def gpGaussianMeasure (V : Type*) [Fintype V] :
    Measure (Fin 3 → EuclideanSpace ℝ V) :=
  Measure.pi fun _ : Fin 3 ↦ ProbabilityTheory.stdGaussian (EuclideanSpace ℝ V)

instance isProbabilityMeasure_gpGaussianMeasure (V : Type*) [Fintype V] :
    IsProbabilityMeasure (gpGaussianMeasure V) := by
  unfold gpGaussianMeasure
  infer_instance

section GPRounding

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The `|V| × |V|` correlation matrix extracted from the level-1 Pauli block of a Lasserre SDP
solution `M`: `C_{ij} = (M(X_i, X_j) + M(Y_i, Y_j) + M(Z_i, Z_j)) / 3`. -/
noncomputable def gpCorrMatrix {d : ℕ} (hd : 1 ≤ d)
    (M : Matrix (PauliBasis V d) (PauliBasis V d) ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j ↦
    (M (pauliSingle i .X hd) (pauliSingle j .X hd) +
      M (pauliSingle i .Y hd) (pauliSingle j .Y hd) +
      M (pauliSingle i .Z hd) (pauliSingle j .Z hd)) / 3

theorem gpCorrMatrix_posSemidef {d : ℕ} (hd : 1 ≤ d)
    {M : Matrix (PauliBasis V d) (PauliBasis V d) ℝ} (hM : LasserreFeasible d M) :
    (gpCorrMatrix hd M).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun c ↦ ?_⟩
  · ext i j
    simp only [conjTranspose_apply, star_trivial, gpCorrMatrix, Matrix.of_apply, hM.symm]
  · have hblock (l : PauliLabel) :
        0 ≤ ∑ i : V, ∑ j : V, c i * M (pauliSingle i l hd) (pauliSingle j l hd) * c j := by
      let v : PauliBasis V d → ℝ := fun A ↦
        ∑ i : V, if A = pauliSingle i l hd then c i else 0
      have hq := hM.quadForm_nonneg v
      have hexp : dotProduct v (M *ᵥ v) =
          ∑ i : V, ∑ j : V, c i * M (pauliSingle i l hd) (pauliSingle j l hd) * c j := by
        simp only [dotProduct, mulVec, v, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hinner (A : PauliBasis V d) :
            (if A = pauliSingle i l hd then c i else 0) *
                ∑ x : PauliBasis V d, M A x *
                  ∑ j : V, (if x = pauliSingle j l hd then c j else 0) =
            if A = pauliSingle i l hd then
              ∑ j : V, c i * M (pauliSingle i l hd) (pauliSingle j l hd) * c j
            else 0 := by
          by_cases hAi : A = pauliSingle i l hd
          · subst hAi
            simp only [ite_true]
            rw [Finset.mul_sum]
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_eq_single (pauliSingle j l hd)]
            · simp [mul_assoc]
            · intro x _ hx; simp [hx]
            · intro h; exact absurd (Finset.mem_univ _) h
          · simp [hAi]
        simp_rw [hinner]
        rw [Finset.sum_eq_single (pauliSingle i l hd)]
        · simp
        · intro A _ hA; simp [hA]
        · intro h; exact absurd (Finset.mem_univ _) h
      linarith
    have hX := hblock .X
    have hY := hblock .Y
    have hZ := hblock .Z
    have hgoal : star c ⬝ᵥ (gpCorrMatrix hd M *ᵥ c) =
        ((∑ i : V, ∑ j : V, c i * M (pauliSingle i .X hd) (pauliSingle j .X hd) * c j) +
         (∑ i : V, ∑ j : V, c i * M (pauliSingle i .Y hd) (pauliSingle j .Y hd) * c j) +
         (∑ i : V, ∑ j : V, c i * M (pauliSingle i .Z hd) (pauliSingle j .Z hd) * c j)) / 3 := by
      simp only [star_trivial, dotProduct, mulVec, gpCorrMatrix, Matrix.of_apply,
        Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hgoal]
    linarith

theorem gpCorrMatrix_diag {d : ℕ} (hd : 1 ≤ d)
    {M : Matrix (PauliBasis V d) (PauliBasis V d) ℝ} (hM : LasserreFeasible d M) (i : V) :
    gpCorrMatrix hd M i i = 1 := by
  simp only [gpCorrMatrix, Matrix.of_apply, hM.diag_one]
  norm_num

theorem gpCorrMatrix_apply_eq_xVal {d : ℕ} (hd : 2 ≤ d)
    {M : Matrix (PauliBasis V d) (PauliBasis V d) ℝ} (hM : LasserreFeasible d M)
    {i j : V} (hij : i ≠ j) :
    gpCorrMatrix (le_trans (by decide) hd) M i j = -(1 + 2 * xVal hd M i j) / 3 := by
  simp only [gpCorrMatrix, Matrix.of_apply, ← hM.apply_id_pauliPair_eq_single hd hij]
  linarith [one_add_xVal hd M i j]

/-- Gram square-root matrix `A` satisfying `gpCorrMatrix hd M = Aᵀ * A`. -/
noncomputable def gpGramMatrix {d : ℕ} (hd : 1 ≤ d)
    {M : Matrix (PauliBasis V d) (PauliBasis V d) ℝ} (hM : LasserreFeasible d M) :
    Matrix V V ℝ :=
  (Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp (gpCorrMatrix_posSemidef hd hM)).choose

theorem gpGramMatrix_mul {d : ℕ} (hd : 1 ≤ d)
    {M : Matrix (PauliBasis V d) (PauliBasis V d) ℝ} (hM : LasserreFeasible d M) :
    gpCorrMatrix hd M = (gpGramMatrix hd hM)ᴴ * gpGramMatrix hd hM :=
  (Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp (gpCorrMatrix_posSemidef hd hM)).choose_spec

/-- Unit Gram vector `u_i ∈ ℝ^V` assigned to vertex `i` by GP rounding (`⟪u_i, u_j⟫ = C_{ij}`). -/
noncomputable def gpGramVec {d : ℕ} (hd : 1 ≤ d)
    {M : Matrix (PauliBasis V d) (PauliBasis V d) ℝ} (hM : LasserreFeasible d M) (i : V) :
    EuclideanSpace ℝ V :=
  WithLp.toLp 2 fun k ↦ gpGramMatrix hd hM k i

theorem inner_gpGramVec {d : ℕ} (hd : 1 ≤ d)
    {M : Matrix (PauliBasis V d) (PauliBasis V d) ℝ} (hM : LasserreFeasible d M) (i j : V) :
    inner ℝ (gpGramVec hd hM i) (gpGramVec hd hM j) = gpCorrMatrix hd M i j := by
  rw [gpGramMatrix_mul hd hM, Matrix.mul_apply, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, gpGramVec, WithLp.ofLp_toLp, conjTranspose_apply]
  refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

theorem norm_gpGramVec {d : ℕ} (hd : 1 ≤ d)
    {M : Matrix (PauliBasis V d) (PauliBasis V d) ℝ} (hM : LasserreFeasible d M) (i : V) :
    ‖gpGramVec hd hM i‖ = 1 := by
  have hsq : ‖gpGramVec hd hM i‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_gpGramVec, gpCorrMatrix_diag hd hM i]
  nlinarith [norm_nonneg (gpGramVec hd hM i)]

/-- Unit Bloch vector `v_i(g) ∈ S² ⊂ ℝ³` produced by GP rounding from the 3 Gaussian draws
`g : Fin 3 → ℝ^V` (defaulting to `(0, 0, 1)` on the measure-zero event `Z_i = 0`). -/
noncomputable def gpBlochVec {d : ℕ} (hd : 1 ≤ d)
    {M : Matrix (PauliBasis V d) (PauliBasis V d) ℝ} (hM : LasserreFeasible d M)
    (g : Fin 3 → EuclideanSpace ℝ V) (i : V) : Fin 3 → ℝ :=
  let z : Fin 3 → ℝ := fun a ↦ inner ℝ (gpGramVec hd hM i) (g a)
  if z ⬝ᵥ z = 0 then ![0, 0, 1] else fun a ↦ z a / Real.sqrt (z ⬝ᵥ z)

theorem gpBlochVec_dotProduct_self {d : ℕ} (hd : 1 ≤ d)
    {M : Matrix (PauliBasis V d) (PauliBasis V d) ℝ} (hM : LasserreFeasible d M)
    (g : Fin 3 → EuclideanSpace ℝ V) (i : V) :
    gpBlochVec hd hM g i ⬝ᵥ gpBlochVec hd hM g i = 1 := by
  unfold gpBlochVec
  dsimp only
  set z : Fin 3 → ℝ := fun a ↦ inner ℝ (gpGramVec hd hM i) (g a)
  split_ifs with h0
  · simp [dotProduct, Fin.sum_univ_three]
  · have hpos : 0 < z ⬝ᵥ z := by
      have hnn : 0 ≤ z ⬝ᵥ z := by
        simp only [dotProduct, Fin.sum_univ_three]
        nlinarith [sq_nonneg (z 0), sq_nonneg (z 1), sq_nonneg (z 2)]
      exact lt_of_le_of_ne hnn (Ne.symm h0)
    simp only [dotProduct, Fin.sum_univ_three, ← sq] at hpos ⊢
    have hsq : Real.sqrt (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) ^ 2 =
        z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 := Real.sq_sqrt (le_of_lt hpos)
    rw [div_pow, div_pow, div_pow, ← add_div, ← add_div, hsq, div_self (ne_of_gt hpos)]

theorem measurable_gpBlochVec {d : ℕ} (hd : 1 ≤ d)
    {M : Matrix (PauliBasis V d) (PauliBasis V d) ℝ} (hM : LasserreFeasible d M) (i : V) :
    Measurable fun g : Fin 3 → EuclideanSpace ℝ V ↦ gpBlochVec hd hM g i := by
  have hz_coord (a : Fin 3) :
      Measurable fun g : Fin 3 → EuclideanSpace ℝ V ↦ inner ℝ (gpGramVec hd hM i) (g a) :=
    ((continuous_const.inner continuous_id).measurable).comp (measurable_pi_apply a)
  have hz_dot : Measurable fun g : Fin 3 → EuclideanSpace ℝ V ↦
      (fun a ↦ inner ℝ (gpGramVec hd hM i) (g a)) ⬝ᵥ
        (fun a ↦ inner ℝ (gpGramVec hd hM i) (g a)) := by
    simp only [dotProduct, Fin.sum_univ_three]
    exact (((hz_coord 0).mul (hz_coord 0)).add ((hz_coord 1).mul (hz_coord 1))).add
      ((hz_coord 2).mul (hz_coord 2))
  refine Measurable.ite (measurableSet_eq_fun hz_dot measurable_const) measurable_const ?_
  exact measurable_pi_iff.mpr fun a ↦ (hz_coord a).div (Real.continuous_sqrt.measurable.comp hz_dot)

private theorem gp_pair_map_eq_correlatedGaussianPi {d : ℕ} (hd : 1 ≤ d)
    {M : Matrix (PauliBasis V d) (PauliBasis V d) ℝ} (hM : LasserreFeasible d M) (i j : V) :
    (gpGaussianMeasure V).map (fun g : Fin 3 → EuclideanSpace ℝ V ↦
        (fun a : Fin 3 ↦ inner ℝ (gpGramVec hd hM i) (g a),
         fun a : Fin 3 ↦ inner ℝ (gpGramVec hd hM j) (g a))) =
      correlatedGaussianPi (Fin 3) (gpCorrMatrix hd M i j) := by
  let ui := gpGramVec hd hM i
  let uj := gpGramVec hd hM j
  have h1d : (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ V)).map
      (fun x ↦ (inner ℝ ui x, inner ℝ uj x)) =
      correlatedGaussian (gpCorrMatrix hd M i j) := by
    rw [← inner_gpGramVec hd hM i j]
    exact ProbabilityTheory.stdGaussian_map_inner_prod_eq_correlatedGaussian
      (norm_gpGramVec hd hM i) (norm_gpGramVec hd hM j)
  have hcoord_meas : Measurable (fun x : EuclideanSpace ℝ V ↦ (inner ℝ ui x, inner ℝ uj x)) :=
    (continuous_const.inner continuous_id).measurable.prodMk
      (continuous_const.inner continuous_id).measurable
  have hpi_map : (gpGaussianMeasure V).map
      (fun g : Fin 3 → EuclideanSpace ℝ V ↦ fun a : Fin 3 ↦ (inner ℝ ui (g a), inner ℝ uj (g a))) =
      Measure.pi fun _ : Fin 3 ↦ correlatedGaussian (gpCorrMatrix hd M i j) := by
    unfold gpGaussianMeasure
    have h := Measure.pi_map_pi
      (μ := fun _ : Fin 3 ↦ ProbabilityTheory.stdGaussian (EuclideanSpace ℝ V))
      (f := fun (_ : Fin 3) (x : EuclideanSpace ℝ V) ↦ (inner ℝ ui x, inner ℝ uj x))
      (fun _ ↦ hcoord_meas.aemeasurable)
    rw [h]
    congr 1; funext a
    exact h1d
  have hunzip_meas : Measurable (fun p : Fin 3 → ℝ × ℝ ↦
      (fun a : Fin 3 ↦ (p a).1, fun a : Fin 3 ↦ (p a).2)) :=
    (measurable_pi_iff.mpr fun a ↦ measurable_fst.comp (measurable_pi_apply a)).prodMk
      (measurable_pi_iff.mpr fun a ↦ measurable_snd.comp (measurable_pi_apply a))
  have hpair_meas : Measurable (fun g : Fin 3 → EuclideanSpace ℝ V ↦
      fun a : Fin 3 ↦ (inner ℝ ui (g a), inner ℝ uj (g a))) :=
    measurable_pi_iff.mpr fun a ↦ hcoord_meas.comp (measurable_pi_apply a)
  rw [correlatedGaussianPi_eq_map_pi, ← hpi_map, Measure.map_map hunzip_meas hpair_meas]
  rfl

/-- **Lemma `eq_prod` (exact equality form, `main.tex:353-362`)**: for any feasible `Lasserre_d`
matrix (`d ≥ 2`) and distinct vertices `i ≠ j`, the expected QMC edge energy of the Gharibian–Parekh
rounded product state equals `gpLowerBound (xVal hd M i j)`. -/
theorem gp_rounding_expected_edge_energy_eq {d : ℕ} (hd : 2 ≤ d)
    {M : Matrix (PauliBasis V d) (PauliBasis V d) ℝ} (hM : LasserreFeasible d M)
    {i j : V} (hij : i ≠ j) :
    ∫ g : Fin 3 → EuclideanSpace ℝ V,
        stateEnergy (qmcTerm i j)
          (productKet fun k ↦ ketOfBloch (gpBlochVec (le_trans (by decide) hd) hM g k))
        ∂gpGaussianMeasure V =
      gpLowerBound (xVal hd M i j) := by
  have hd1 : 1 ≤ d := le_trans (by decide) hd
  have hpoint (g : Fin 3 → EuclideanSpace ℝ V) :
      stateEnergy (qmcTerm i j)
        (productKet fun k ↦ ketOfBloch (gpBlochVec hd1 hM g k)) =
      (1 - gpBlochVec hd1 hM g i ⬝ᵥ gpBlochVec hd1 hM g j) / 2 := by
    rw [stateEnergy_qmcTerm_productKet
      (fun k ↦ norm_ketOfBloch (gpBlochVec_dotProduct_self hd1 hM g k)) hij,
      blochVec_ketOfBloch (gpBlochVec_dotProduct_self hd1 hM g i),
      blochVec_ketOfBloch (gpBlochVec_dotProduct_self hd1 hM g j)]
  simp_rw [hpoint]
  let ρ : ℝ := gpCorrMatrix hd1 M i j
  have hρ_abs : |ρ| ≤ 1 := by
    dsimp only [ρ]
    rw [← inner_gpGramVec hd1 hM i j]
    calc
      |inner ℝ (gpGramVec hd1 hM i) (gpGramVec hd1 hM j)| ≤
          ‖gpGramVec hd1 hM i‖ * ‖gpGramVec hd1 hM j‖ := abs_real_inner_le_norm _ _
      _ = 1 := by rw [norm_gpGramVec, norm_gpGramVec, mul_one]
  let Φ : (Fin 3 → EuclideanSpace ℝ V) → (Fin 3 → ℝ) × (Fin 3 → ℝ) := fun g ↦
    (fun a : Fin 3 ↦ inner ℝ (gpGramVec hd1 hM i) (g a),
     fun a : Fin 3 ↦ inner ℝ (gpGramVec hd1 hM j) (g a))
  have hΦ_meas : Measurable Φ :=
    (measurable_pi_iff.mpr fun a ↦
      ((continuous_const.inner continuous_id).measurable).comp (measurable_pi_apply a)).prodMk
      (measurable_pi_iff.mpr fun a ↦
        ((continuous_const.inner continuous_id).measurable).comp (measurable_pi_apply a))
  have hmap : (gpGaussianMeasure V).map Φ = correlatedGaussianPi (Fin 3) ρ :=
    gp_pair_map_eq_correlatedGaussianPi hd1 hM i j
  let normDot : (Fin 3 → ℝ) × (Fin 3 → ℝ) → ℝ := fun p ↦
    (p.1 ⬝ᵥ p.2) / (Real.sqrt (p.1 ⬝ᵥ p.1) * Real.sqrt (p.2 ⬝ᵥ p.2))
  have hnormDot_meas : Measurable normDot := by
    have hdot (f g : (Fin 3 → ℝ) × (Fin 3 → ℝ) → Fin 3 → ℝ) (hf : Measurable f)
        (hg : Measurable g) : Measurable fun p ↦ f p ⬝ᵥ g p := by
      simp only [dotProduct, Fin.sum_univ_three]
      exact ((((measurable_pi_apply (0 : Fin 3)).comp hf).mul
        ((measurable_pi_apply (0 : Fin 3)).comp hg)).add
        (((measurable_pi_apply (1 : Fin 3)).comp hf).mul
          ((measurable_pi_apply (1 : Fin 3)).comp hg))).add
        (((measurable_pi_apply (2 : Fin 3)).comp hf).mul
          ((measurable_pi_apply (2 : Fin 3)).comp hg))
    exact (hdot Prod.fst Prod.snd measurable_fst measurable_snd).div
      ((Real.continuous_sqrt.measurable.comp
          (hdot Prod.fst Prod.fst measurable_fst measurable_fst)).mul
       (Real.continuous_sqrt.measurable.comp
          (hdot Prod.snd Prod.snd measurable_snd measurable_snd)))
  have hae_pos : ∀ᵐ g ∂gpGaussianMeasure V,
      (Φ g).1 ⬝ᵥ (Φ g).1 ≠ 0 ∧ (Φ g).2 ⬝ᵥ (Φ g).2 ≠ 0 := by
    have h0_g : gaussianReal 0 1 ({(0 : ℝ)} : Set ℝ) = 0 :=
      (ProbabilityTheory.gaussianReal_absolutelyContinuous 0 one_ne_zero) Real.volume_singleton
    have hnu_pos : ∀ᵐ z : Fin 3 → ℝ ∂(Measure.pi fun _ : Fin 3 ↦ gaussianReal 0 1), z ⬝ᵥ z ≠ 0 := by
      have hz0 : ∀ᵐ z : Fin 3 → ℝ ∂(Measure.pi fun _ : Fin 3 ↦ gaussianReal 0 1), z 0 ≠ 0 := by
        rw [ae_iff]
        have hset : {z : Fin 3 → ℝ | ¬ z 0 ≠ 0} = (fun z : Fin 3 → ℝ ↦ z 0) ⁻¹' {0} := by
          ext z; simp
        rw [hset, ← Measure.map_apply (measurable_pi_apply (0 : Fin 3))
          (measurableSet_singleton 0), Measure.pi_map_eval]
        simp [h0_g]
      filter_upwards [hz0] with z hz
      simp only [dotProduct, Fin.sum_univ_three]
      have : 0 < z 0 * z 0 + z 1 * z 1 + z 2 * z 2 := by
        nlinarith [sq_pos_of_ne_zero hz, sq_nonneg (z 1), sq_nonneg (z 2)]
      exact ne_of_gt this
    have h1 : ∀ᵐ p ∂correlatedGaussianPi (Fin 3) ρ, p.1 ⬝ᵥ p.1 ≠ 0 :=
      (ProbabilityTheory.measurePreserving_fst_correlatedGaussianPi (ι := Fin 3) ρ
        ).quasiMeasurePreserving.ae hnu_pos
    have h2 : ∀ᵐ p ∂correlatedGaussianPi (Fin 3) ρ, p.2 ⬝ᵥ p.2 ≠ 0 :=
      (ProbabilityTheory.measurePreserving_snd_correlatedGaussianPi (ι := Fin 3) hρ_abs
        ).quasiMeasurePreserving.ae hnu_pos
    have hmpΦ : MeasurePreserving Φ (gpGaussianMeasure V) (correlatedGaussianPi (Fin 3) ρ) :=
      ⟨hΦ_meas, hmap⟩
    exact hmpΦ.quasiMeasurePreserving.ae (h1.and h2)
  have hcongr_dot :
      ∫ g, gpBlochVec hd1 hM g i ⬝ᵥ gpBlochVec hd1 hM g j ∂gpGaussianMeasure V =
      ∫ g, normDot (Φ g) ∂gpGaussianMeasure V := by
    refine integral_congr_ae ?_
    filter_upwards [hae_pos] with g ⟨h1, h2⟩
    unfold gpBlochVec
    dsimp only [Φ, normDot] at h1 h2 ⊢
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1), ite_eq_right_iff.mpr (fun h ↦ absurd h h2)]
    simp only [dotProduct, Fin.sum_univ_three]
    ring
  have hint_dot : Integrable (fun g ↦ gpBlochVec hd1 hM g i ⬝ᵥ gpBlochVec hd1 hM g j)
      (gpGaussianMeasure V) := by
    have hmeas : Measurable fun g ↦ gpBlochVec hd1 hM g i ⬝ᵥ gpBlochVec hd1 hM g j := by
      simp only [dotProduct, Fin.sum_univ_three]
      have hmi := measurable_gpBlochVec hd1 hM i
      have hmj := measurable_gpBlochVec hd1 hM j
      exact ((((measurable_pi_apply (0 : Fin 3)).comp hmi).mul
        ((measurable_pi_apply (0 : Fin 3)).comp hmj)).add
        (((measurable_pi_apply (1 : Fin 3)).comp hmi).mul
          ((measurable_pi_apply (1 : Fin 3)).comp hmj))).add
        (((measurable_pi_apply (2 : Fin 3)).comp hmi).mul
          ((measurable_pi_apply (2 : Fin 3)).comp hmj))
    refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun g ↦ ?_)
    rw [Real.norm_eq_abs, abs_le]
    have hi := gpBlochVec_dotProduct_self hd1 hM g i
    have hj := gpBlochVec_dotProduct_self hd1 hM g j
    simp only [dotProduct, Fin.sum_univ_three] at hi hj ⊢
    constructor
    · nlinarith [sq_nonneg (gpBlochVec hd1 hM g i 0 + gpBlochVec hd1 hM g j 0),
        sq_nonneg (gpBlochVec hd1 hM g i 1 + gpBlochVec hd1 hM g j 1),
        sq_nonneg (gpBlochVec hd1 hM g i 2 + gpBlochVec hd1 hM g j 2)]
    · nlinarith [sq_nonneg (gpBlochVec hd1 hM g i 0 - gpBlochVec hd1 hM g j 0),
        sq_nonneg (gpBlochVec hd1 hM g i 1 - gpBlochVec hd1 hM g j 1),
        sq_nonneg (gpBlochVec hd1 hM g i 2 - gpBlochVec hd1 hM g j 2)]
  have hval_dot : ∫ g, gpBlochVec hd1 hM g i ⬝ᵥ gpBlochVec hd1 hM g j ∂gpGaussianMeasure V =
      (8 / (3 * Real.pi)) * ρ * hyp2F1 (1 / 2) (1 / 2) (5 / 2) (ρ ^ 2) := by
    rw [hcongr_dot,
      ← MeasureTheory.integral_map hΦ_meas.aemeasurable hnormDot_meas.aestronglyMeasurable,
      hmap]
    exact integral_correlatedGaussianPi_fin3_unit_inner hρ_abs
  have hsplit : ∫ g, (1 - gpBlochVec hd1 hM g i ⬝ᵥ gpBlochVec hd1 hM g j) / 2 ∂gpGaussianMeasure V =
      (1 - ∫ g, gpBlochVec hd1 hM g i ⬝ᵥ gpBlochVec hd1 hM g j ∂gpGaussianMeasure V) / 2 := by
    rw [integral_div, integral_sub (integrable_const 1) hint_dot, integral_const,
      probReal_univ, one_smul]
  rw [hsplit, hval_dot]
  have hρ_eq : ρ = -(1 + 2 * xVal hd M i j) / 3 := gpCorrMatrix_apply_eq_xVal hd hM hij
  rw [hρ_eq]
  unfold gpLowerBound
  ring

/-- **Lemma `eq_prod` (`main.tex:353-362`, inequality form)**: the expected QMC edge energy of the
GP-rounded product state is at least `gpLowerBound (xVal hd M i j)`. -/
theorem gp_rounding_expected_edge_energy_ge {d : ℕ} (hd : 2 ≤ d)
    {M : Matrix (PauliBasis V d) (PauliBasis V d) ℝ} (hM : LasserreFeasible d M)
    {i j : V} (hij : i ≠ j) :
    gpLowerBound (xVal hd M i j) ≤
      ∫ g : Fin 3 → EuclideanSpace ℝ V,
          stateEnergy (qmcTerm i j)
            (productKet fun k ↦ ketOfBloch (gpBlochVec (le_trans (by decide) hd) hM g k))
          ∂gpGaussianMeasure V :=
  le_of_eq (gp_rounding_expected_edge_energy_eq hd hM hij).symm

/-- Integrability of the GP Bloch-vector edge energy `(1 - v_i(g) · v_j(g)) / 2` under
`gpGaussianMeasure V`. -/
theorem integrable_gp_edge_energy {d : ℕ} (hd : 1 ≤ d)
    {M : Matrix (PauliBasis V d) (PauliBasis V d) ℝ} (hM : LasserreFeasible d M) (i j : V) :
    Integrable (fun g : Fin 3 → EuclideanSpace ℝ V ↦
        (1 - gpBlochVec hd hM g i ⬝ᵥ gpBlochVec hd hM g j) / 2)
      (gpGaussianMeasure V) := by
  have hmeas : Measurable fun g ↦ (1 - gpBlochVec hd hM g i ⬝ᵥ gpBlochVec hd hM g j) / 2 := by
    have hmi := measurable_gpBlochVec hd hM i
    have hmj := measurable_gpBlochVec hd hM j
    have hdot : Measurable fun g ↦ gpBlochVec hd hM g i ⬝ᵥ gpBlochVec hd hM g j := by
      simp only [dotProduct, Fin.sum_univ_three]
      exact ((((measurable_pi_apply (0 : Fin 3)).comp hmi).mul
        ((measurable_pi_apply (0 : Fin 3)).comp hmj)).add
        (((measurable_pi_apply (1 : Fin 3)).comp hmi).mul
          ((measurable_pi_apply (1 : Fin 3)).comp hmj))).add
        (((measurable_pi_apply (2 : Fin 3)).comp hmi).mul
          ((measurable_pi_apply (2 : Fin 3)).comp hmj))
    exact (measurable_const.sub hdot).div_const 2
  refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun g ↦ ?_)
  rw [Real.norm_eq_abs, abs_le]
  have hi := gpBlochVec_dotProduct_self hd hM g i
  have hj := gpBlochVec_dotProduct_self hd hM g j
  simp only [dotProduct, Fin.sum_univ_three] at hi hj ⊢
  constructor
  · nlinarith [sq_nonneg (gpBlochVec hd hM g i 0 - gpBlochVec hd hM g j 0),
      sq_nonneg (gpBlochVec hd hM g i 1 - gpBlochVec hd hM g j 1),
      sq_nonneg (gpBlochVec hd hM g i 2 - gpBlochVec hd hM g j 2)]
  · nlinarith [sq_nonneg (gpBlochVec hd hM g i 0 + gpBlochVec hd hM g j 0),
      sq_nonneg (gpBlochVec hd hM g i 1 + gpBlochVec hd hM g j 1),
      sq_nonneg (gpBlochVec hd hM g i 2 + gpBlochVec hd hM g j 2)]

/-- Expected Bloch-vector edge energy `𝔼_g[(1 - v_i(g) · v_j(g)) / 2] = gpLowerBound x_{ij}`. -/
theorem gp_rounding_expected_bloch_edge_eq {d : ℕ} (hd : 2 ≤ d)
    {M : Matrix (PauliBasis V d) (PauliBasis V d) ℝ} (hM : LasserreFeasible d M)
    {i j : V} (hij : i ≠ j) :
    ∫ g : Fin 3 → EuclideanSpace ℝ V,
        (1 - gpBlochVec (le_trans (by decide) hd) hM g i ⬝ᵥ
          gpBlochVec (le_trans (by decide) hd) hM g j) / 2
        ∂gpGaussianMeasure V =
      gpLowerBound (xVal hd M i j) := by
  have hd1 : 1 ≤ d := le_trans (by decide) hd
  rw [← gp_rounding_expected_edge_energy_eq hd hM hij]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
  dsimp only
  rw [stateEnergy_qmcTerm_productKet
    (fun k ↦ norm_ketOfBloch (gpBlochVec_dotProduct_self hd1 hM g k)) hij,
    blochVec_ketOfBloch (gpBlochVec_dotProduct_self hd1 hM g i),
    blochVec_ketOfBloch (gpBlochVec_dotProduct_self hd1 hM g j)]

end GPRounding

end Papers.arxiv_2209_02589
