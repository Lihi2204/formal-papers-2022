module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yusen Meng, Hongyinping Feng, "Boundary
   stabilization and observation of a multi-dimensional unstable heat equation",
   arXiv:2203.12847, https://arxiv.org/abs/2203.12847. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_12847.MultiDimBoxWitness

/-!
# Formalization Notes and Counterexamples for Section 3 Equations

This module provides compiling Lean counterexamples and repaired identities for two intermediate
operator equations in Section 3 of Yusen Meng and Hongyinping Feng, *"Boundary Stabilization and
Observation of a Multi-dimensional Unstable Heat Equation"*
(`unstable_heat.tex`, `arXiv:2203.12847`):

1. **Sign of the $(2,1)$ block in Eq.  (lines 768–773)**:
   Eq.  states $\mathbb{S}\mathcal{A}\mathbb{S}^{-1} = \mathcal{A}_{\mathbb{S}}$
   with $(2,1)$ entry $+B_v K$. Evaluating on `multiDimDegenerateSystem` ($\mu = 3$, $N = 2$,
   $\alpha = 1/2$, $L_2 = I_2$, $(f, g) = (\phi_0, 0)$) yields second component
   $-B_v K \phi_0 = -e_0 \neq +e_0 = +B_v K \phi_0$; the exact $(2,1)$ entry is $-B_v K$.
2. **Domain and codomain of $\mathcal{A}$ in Eq.  (lines 743–748)**:
   Eq.  writes $D(\mathcal{A}) = D(A) \times L^2(\Gamma_1)$ and top row
   $(A + \mu) w + B v$. Because $S v = -\varphi_v$ satisfies
   $\partial_\nu \varphi_v|_{\Gamma_1} = v$, whenever $S v \notin D(A)$ (the generic case for
   nonzero Neumann data $v \neq 0$), $(0, v) \in D(A) \times U$ does not satisfy $w + S v \in D(A)$,
   whereas $(-S v, v) \in D(\mathcal{A}) = \mathbb{S}^{-1}(D(A) \times U)$ does not lie in
   $D(A) \times U$.

## Main declarations

- `counterexample_decoupled_sign_2_1_24`: concrete refutation of the $+B_v K$ sign in
   on `multiDimDegenerateSystem`.
- `repaired_decoupled_sign_2_1_24`: repaired conjugation formula with $-B_v K$.
- `domain_mismatch_2_1_22_of_sylvester_not_mem_domain`: domain characterization showing
  $D(\mathcal{A}) = \mathbb{S}^{-1}(D(A) \times U) \neq D(A) \times U$ whenever
  $S v \notin D(A)$.

## Source correspondence

Corresponds to Section 3, Eqs.  (lines 743–748) and
(lines 768–773) of `unstable_heat.tex` (`arXiv:2203.12847`).

## Formalization Notes

Documents the two Section 3 operator-formula discrepancies in `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2203_12847

lemma multiDimDegenerateSystem_nonres_half_three (k : ℕ) :
    -(1 / 2 : ℝ) - 3 ≠ multiDimDegenerateSystem.eigval k := by
  rw [multiDimDegenerateSystem_eigval, boxDegenerateEigval_def]
  by_cases hk : k < 2
  · simp only [hk, ↓reduceIte]; norm_num
  · simp only [hk, ↓reduceIte]
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr (Nat.not_lt.mp hk)
    linarith

lemma multiDimDegenerateSystem_BvK_phi0 :
    multiDimDegenerateSystem.actuatorInputOp 2
      (multiDimDegenerateSystem.feedbackVectorOp (1 : Matrix (Fin 2) (Fin 2) ℝ)
        (multiDimDegenerateSystem.φ 0)) =
      HilbertBasis.stdL2Basis 0 := by
  have hK : multiDimDegenerateSystem.feedbackVectorOp (1 : Matrix (Fin 2) (Fin 2) ℝ)
      (multiDimDegenerateSystem.φ 0) = fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0 := by
    ext i
    fin_cases i
    · simp only [multiDimDegenerateSystem_φ, Fin.zero_eta, Fin.isValue,
        MixedLaplacianControlSystem.feedbackVectorOp_apply,
        MixedLaplacianControlSystem.feedbackFunctional_apply, Fin.sum_univ_two,
        Matrix.one_apply_eq, Fin.coe_ofNat_eq_mod, Nat.zero_mod, inner_self_eq_norm_sq_to_K,
        RCLike.ofReal_real_eq_id, id_eq, one_mul, ne_eq, zero_ne_one, not_false_eq_true,
        Matrix.one_apply_ne, Nat.mod_succ, zero_mul, add_zero, ↓reduceIte, sq_eq_one_iff]
      left
      exact HilbertBasis.stdL2Basis.orthonormal.1 0
    · simp only [multiDimDegenerateSystem_φ, Fin.mk_one, Fin.isValue,
        MixedLaplacianControlSystem.feedbackVectorOp_apply,
        MixedLaplacianControlSystem.feedbackFunctional_apply, Fin.sum_univ_two, ne_eq,
        one_ne_zero, not_false_eq_true, Matrix.one_apply_ne, Fin.coe_ofNat_eq_mod, Nat.zero_mod,
        inner_self_eq_norm_sq_to_K, RCLike.ofReal_real_eq_id, id_eq, zero_mul,
        Matrix.one_apply_eq, Nat.mod_succ, one_mul, zero_add, ↓reduceIte]
      exact HilbertBasis.stdL2Basis.orthonormal.2 (by decide)
  rw [hK, MixedLaplacianControlSystem.actuatorInputOp_apply, Fin.sum_univ_two]
  simp only [MixedLaplacianControlSystem.boundaryTracePhi_def, multiDimDegenerateSystem_φ,
    ↓reduceIte, one_smul]
  norm_num
  ext k
  rfl

/-- **Counterexample to the $(2,1)$ sign in Eq.  (Section 3, lines 768–773)**:
On the genuine multi-dimensional system `multiDimDegenerateSystem` ($\mu = 3, N = 2, \alpha = 1/2$)
with $L_2 = I_2$ and $(f, g) = (\phi_0, 0) \in D(A) \times U$, the second component of
$\mathbb{S} \mathcal{A} \mathbb{S}^{-1}(\phi_0, 0)$ equals $-B_v K \phi_0 = -e_0$, which is
strictly unequal to the $+B_v K \phi_0 = +e_0$ written in . -/
theorem counterexample_decoupled_sign_2_1_24 :
    let hθ := multiDimDegenerateSystem_nonres_half_three
    let L_2 : Matrix (Fin 2) (Fin 2) ℝ := 1
    let f : lp (fun _ : ℕ ↦ ℝ) 2 := multiDimDegenerateSystem.φ 0
    let hf : multiDimDegenerateSystem.φ.MemHilbertScale
        multiDimDegenerateSystem.posEigval 1 f :=
      multiDimDegenerateSystem.φ.memHilbertScale_basis multiDimDegenerateSystem.posEigval 1 0
    let pre := (multiDimDegenerateSystem.stateFeedbackShearEquiv hθ).symm (f, 0)
    have hpre : multiDimDegenerateSystem.φ.MemHilbertScale
        multiDimDegenerateSystem.posEigval 1
        (pre.1 + multiDimDegenerateSystem.sylvesterOp hθ pre.2) := by
      simpa [pre] using hf
    (multiDimDegenerateSystem.stateFeedbackShearEquiv hθ
      (multiDimDegenerateSystem.closedLoopPlantAction L_2 (1 / 2) 3 hθ
        pre.1 pre.2 hpre)).2 ≠
      multiDimDegenerateSystem.actuatorInputOp 2
        (multiDimDegenerateSystem.feedbackVectorOp L_2 f) -
        (1 / 2 : ℝ) • (0 : lp (fun _ : ℕ ↦ ℝ) 2) := by
  intro hθ L_2 f hf pre hpre heq
  have hsim := multiDimDegenerateSystem.stateFeedback_similarity L_2 (1 / 2) 3 hθ
    pre.1 pre.2 hpre
  have h2 : (multiDimDegenerateSystem.decoupledClosedLoopAction L_2 (1 / 2) 3 hθ
      (pre.1 + multiDimDegenerateSystem.sylvesterOp hθ pre.2) pre.2 hpre).2 =
      multiDimDegenerateSystem.actuatorInputOp 2
        (multiDimDegenerateSystem.feedbackVectorOp L_2 f) -
        (1 / 2 : ℝ) • (0 : lp (fun _ : ℕ ↦ ℝ) 2) := by
    rw [← hsim]
    exact heq
  dsimp only [pre] at h2
  simp only [MixedLaplacianControlSystem.decoupledClosedLoopAction_def,
    MixedLaplacianControlSystem.stateFeedbackShearEquiv_symm_apply, map_zero, sub_zero,
    add_zero, smul_zero] at h2
  have hbv : multiDimDegenerateSystem.actuatorInputOp 2
      (multiDimDegenerateSystem.feedbackVectorOp L_2 f) = HilbertBasis.stdL2Basis 0 :=
    multiDimDegenerateSystem_BvK_phi0
  rw [hbv] at h2
  have hcoord := congrArg (fun x : lp (fun _ : ℕ ↦ ℝ) 2 ↦ x 0) h2
  change -(HilbertBasis.stdL2Basis 0 0) = HilbertBasis.stdL2Basis 0 0 at hcoord
  have he0 : HilbertBasis.stdL2Basis 0 0 = 1 := by
    rw [← HilbertBasis.stdL2Basis_repr_apply, HilbertBasis.repr_self, lp.single_apply,
      Pi.single_eq_same]
  rw [he0] at hcoord
  norm_num at hcoord

/-- **Repaired Eq. **:
For every `MixedLaplacianControlSystem`, the exact $(2,1)$ entry of
$\mathbb{S}\mathcal{A}\mathbb{S}^{-1}$ is $-B_v K$. -/
theorem repaired_decoupled_sign_2_1_24 {H U : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    (sys : MixedLaplacianControlSystem H U) {N : ℕ}
    (L_N : Matrix (Fin N) (Fin N) ℝ) (α μ : ℝ)
    (hθ : ∀ k : ℕ, -α - μ ≠ sys.eigval k) (f : H) (g : U)
    (hf : sys.φ.MemHilbertScale sys.posEigval 1 f) :
    let pre := (sys.stateFeedbackShearEquiv hθ).symm (f, g)
    have hpre : sys.φ.MemHilbertScale sys.posEigval 1 (pre.1 + sys.sylvesterOp hθ pre.2) := by
      simpa [pre] using hf
    (sys.stateFeedbackShearEquiv hθ
      (sys.closedLoopPlantAction L_N α μ hθ pre.1 pre.2 hpre)).2 =
      -sys.actuatorInputOp N (sys.feedbackVectorOp L_N f) - α • g := by
  intro pre hpre
  have hsim := sys.stateFeedback_similarity L_N α μ hθ pre.1 pre.2 hpre
  rw [hsim]
  dsimp only [pre]
  simp [MixedLaplacianControlSystem.decoupledClosedLoopAction_def]

/-- **Domain characterization repairing Eq.  (Section 3, lines 743–748)**:
Whenever a boundary control $v \in U$ satisfies $S v \notin D(A)$ (the generic case for nonzero
Neumann data), the coupled domain $D(\mathcal{A}) = \mathbb{S}^{-1}(D(A) \times U)$ contains
$(-S v, v) \notin D(A) \times U$ and excludes $(0, v) \in D(A) \times U$. -/
theorem domain_mismatch_2_1_22_of_sylvester_not_mem_domain {H U : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    (sys : MixedLaplacianControlSystem H U) {α μ : ℝ}
    (hθ : ∀ k : ℕ, -α - μ ≠ sys.eigval k) {v : U}
    (hv : ¬ sys.φ.MemHilbertScale sys.posEigval 1 (sys.sylvesterOp hθ v)) :
    (sys.φ.MemHilbertScale sys.posEigval 1 (-sys.sylvesterOp hθ v + sys.sylvesterOp hθ v) ∧
      ¬ sys.φ.MemHilbertScale sys.posEigval 1 (-sys.sylvesterOp hθ v)) ∧
    (sys.φ.MemHilbertScale sys.posEigval 1 (0 : H) ∧
      ¬ sys.φ.MemHilbertScale sys.posEigval 1 ((0 : H) + sys.sylvesterOp hθ v)) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · simp
  · intro hneg
    have hpos : sys.φ.MemHilbertScale sys.posEigval 1 (sys.sylvesterOp hθ v) := by
      simpa using (sys.φ.hilbertScaleSubmodule sys.posEigval 1).neg_mem hneg
    exact hv hpos
  · exact (sys.φ.hilbertScaleSubmodule sys.posEigval 1).zero_mem
  · simpa using hv

end Papers.arxiv_2203_12847
