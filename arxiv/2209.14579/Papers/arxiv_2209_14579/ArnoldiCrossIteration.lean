module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vance Faber, Jörg Liesen, Petr Tichý, "On
   the Forsythe conjecture", arXiv:2209.14579, https://arxiv.org/abs/2209.14579, DOI:
   https://doi.org/10.1007/s10543-023-00991-x. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.ArnoldiProjection
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Arnoldi Cross Iteration, Worst-Case Arnoldi Value, and Limit Sets

Formalization of Section 3 (, `arXiv:2209.14579v1`) on the $s$-step Arnoldi
projection, monic Arnoldi polynomials, the worst-case Arnoldi value $\Phi_s(A)$, the two-sided
Arnoldi cross iteration $\mathrm{ACI}(s)$ alternating between $A$ and $A^T$, monotone
interlacing of residual norms, vanishing step differences, the $\mathrm{ACI}(s)$ conjecture, and
connectedness and $T_{A^T} \circ T_A$-invariance of the limit set $\Sigma_*^A$. All proofs run
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2209_14579.monicPolys`, `Papers.arxiv_2209_14579.arnoldiPoly`: monic
  polynomials $\mathcal{M}_s$ of degree $s$ and the monic Arnoldi polynomial $P_s(z; v)$.
- `Papers.arxiv_2209_14579.arnoldi_proj_min_norm`,
  `Papers.arxiv_2209_14579.arnoldi_proj_eq_zero_iff`,
  `Papers.arxiv_2209_14579.arnoldi_proj_unique_poly`: minimal-norm, vanishing, and unique
  polynomial characterizations of the Arnoldi projection.
- `Papers.arxiv_2209_14579.worstCaseArnoldiValue`,
  `Papers.arxiv_2209_14579.continuous_norm_arnoldiProj`,
  `Papers.arxiv_2209_14579.exists_worstCaseArnoldi`,
  `Papers.arxiv_2209_14579.worstCaseArnoldiValue_le_idealArnoldi`: worst-case Arnoldi value
  $\Phi_s(A)$, continuity of $v \mapsto \|P_s(A; v) v\|$, attainment on the unit sphere, and the
  ideal Arnoldi upper bound.
- `Papers.arxiv_2209_14579.aciV`, `Papers.arxiv_2209_14579.aciWTilde`,
  `Papers.arxiv_2209_14579.aciW`, `Papers.arxiv_2209_14579.aciVTilde`: iterates of the
  $\mathrm{ACI}(s)$ algorithm.
- `Papers.arxiv_2209_14579.aci_wellDefined`,
  `Papers.arxiv_2209_14579.aci_monotone_interlace`,
  `Papers.arxiv_2209_14579.worstCaseArnoldiValue_transpose`,
  `Papers.arxiv_2209_14579.norm_aciWTilde_eq_norm_aciVTilde_succ_iff`,
  `Papers.arxiv_2209_14579.norm_aciVTilde_succ_eq_norm_aciWTilde_succ_iff`: well-definedness,
  monotone interlacing, transpose invariance $\Phi_s(A^T) = \Phi_s(A)$, and collinearity equality
  conditions.
- `Papers.arxiv_2209_14579.aciLimitNorm`,
  `Papers.arxiv_2209_14579.tendsto_norm_aciWTilde`,
  `Papers.arxiv_2209_14579.tendsto_norm_aciVTilde_succ`,
  `Papers.arxiv_2209_14579.tendsto_norm_aciW_sub_succ`,
  `Papers.arxiv_2209_14579.tendsto_norm_aciV_sub_succ`: common limit norm $\tau$ and vanishing
  consecutive differences.
- `Papers.arxiv_2209_14579.ACIConjectureFor`, `Papers.arxiv_2209_14579.ACIConjecture`,
  `Papers.arxiv_2209_14579.aciDomain`, `Papers.arxiv_2209_14579.arnoldiNormalizedMap`,
  `Papers.arxiv_2209_14579.aciLimitSet`, `Papers.arxiv_2209_14579.isClosed_aciLimitSet`,
  `Papers.arxiv_2209_14579.isConnected_aciLimitSet`,
  `Papers.arxiv_2209_14579.aciLimitSet_subset_aciDomain`,
  `Papers.arxiv_2209_14579.arnoldiNormalizedMap_comp_eq_self_of_mem_aciLimitSet`: the
  $\mathrm{ACI}(s)$ conjecture, domain $\Sigma^A$, normalized map $T_A$, and closedness,
  connectedness, and fixed-point invariance of the limit set $\Sigma_*^A$.

## Source correspondence

- `FabLieTic22_arXiv.tex` (`arXiv:2209.14579v1`), Section
  :
  - `\eqref{eqn:arnoldi}` and $\mathcal{M}_s$: `monicPolys`, `arnoldiPoly`.
  - Lemma : `arnoldi_proj_min_norm`, `arnoldi_proj_eq_zero_iff`,
    `arnoldi_proj_unique_poly`.
  - `\eqref{eqn:twk}`–`\eqref{eqn:vkp1}`: `aciWTilde`, `aciW`, `aciVTilde`, `aciV`.
  - Definition `\eqref{eq:wcArnoldi}` and `\eqref{eqn:idealArnoldi}`: `worstCaseArnoldiValue`,
    `continuous_norm_arnoldiProj`, `exists_worstCaseArnoldi`,
    `worstCaseArnoldiValue_le_idealArnoldi`.
  - Theorem  and `\eqref{eqn:interlace}`: `aci_wellDefined`,
    `aci_monotone_interlace`, `worstCaseArnoldiValue_transpose`,
    `norm_aciWTilde_eq_norm_aciVTilde_succ_iff`,
    `norm_aciVTilde_succ_eq_norm_aciWTilde_succ_iff`.
  - `\eqref{eqn:same-limit}` and Theorem : `aciLimitNorm`,
    `aciLimitNorm_pos`, `aciLimitNorm_le_worstCaseArnoldiValue`, `tendsto_norm_aciWTilde`,
    `tendsto_norm_aciVTilde_succ`, `tendsto_norm_aciW_sub_succ`, `tendsto_norm_aciV_sub_succ`.
  - $\mathrm{ACI}(s)$ conjecture (line 362): `ACIConjectureFor`, `ACIConjecture`.
  - $\Sigma^A$, $T_A$, and Theorem : `aciDomain`, `arnoldiNormalizedMap`,
    `continuousOn_arnoldiNormalizedMap`, `aciV_succ_eq`, `aciLimitSet`,
    `isClosed_aciLimitSet`, `isConnected_aciLimitSet`, `aciLimitSet_subset_aciDomain`,
    `arnoldiNormalizedMap_comp_eq_self_of_mem_aciLimitSet`.

## Formalization Notes

None.
-/

public section

open Polynomial Matrix
open scoped InnerProductSpace Topology Filter

namespace Papers.arxiv_2209_14579

section MonicPolys

/-- The set $\mathcal{M}_s$ of monic polynomials of degree $s$ over a semiring $\mathbb{k}$. -/
def monicPolys (𝕜 : Type*) [Semiring 𝕜] (s : ℕ) : Set 𝕜[X] :=
  {p : 𝕜[X] | p.Monic ∧ p.natDegree = s}

/-- Definitional expansion of `monicPolys`. -/
theorem monicPolys_def (𝕜 : Type*) [Semiring 𝕜] (s : ℕ) :
    monicPolys 𝕜 s = {p : 𝕜[X] | p.Monic ∧ p.natDegree = s} := by rfl

/-- Membership characterization for `monicPolys`. -/
@[simp, grind =] theorem mem_monicPolys_iff {𝕜 : Type*} [Semiring 𝕜] {s : ℕ} {p : 𝕜[X]} :
    p ∈ monicPolys 𝕜 s ↔ p.Monic ∧ p.natDegree = s := by rfl

/-- Over a nontrivial semiring, $X^s$ belongs to $\mathcal{M}_s$. -/
theorem X_pow_mem_monicPolys (𝕜 : Type*) [Semiring 𝕜] [Nontrivial 𝕜] (s : ℕ) :
    (X ^ s : 𝕜[X]) ∈ monicPolys 𝕜 s :=
  ⟨monic_X_pow s, natDegree_X_pow s⟩

end MonicPolys

section ArnoldiPolyAndBasic

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The $s$-th monic Arnoldi polynomial $P_s(z; v) \in \mathcal{M}_s$, chosen as the unique monic
polynomial of degree $s$ satisfying $P_s(A; v)v = w$ when $s \le d(A, v)$, and $X^s$ otherwise. -/
noncomputable def arnoldiPoly (A : Matrix I I ℝ) (s : ℕ) (v : EuclideanSpace ℝ I) : ℝ[X] := by
  classical
  exact if hs : s ≤ Module.End.krylovGrade
      (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) v then
    (A.existsUnique_monic_aeval_eq_arnoldiProj v hs).choose
  else
    X ^ s

/-- The Arnoldi polynomial $P_s(z; v)$ is monic. -/
theorem arnoldiPoly_monic (A : Matrix I I ℝ) (s : ℕ) (v : EuclideanSpace ℝ I) :
    (arnoldiPoly A s v).Monic := by
  classical
  unfold arnoldiPoly
  split_ifs with hs
  · exact (A.existsUnique_monic_aeval_eq_arnoldiProj v hs).choose_spec.1.1
  · exact monic_X_pow s

/-- The Arnoldi polynomial $P_s(z; v)$ has degree $s$. -/
theorem arnoldiPoly_natDegree (A : Matrix I I ℝ) (s : ℕ) (v : EuclideanSpace ℝ I) :
    (arnoldiPoly A s v).natDegree = s := by
  classical
  unfold arnoldiPoly
  split_ifs with hs
  · exact (A.existsUnique_monic_aeval_eq_arnoldiProj v hs).choose_spec.1.2.1
  · exact natDegree_X_pow s

/-- The Arnoldi polynomial $P_s(z; v)$ lies in $\mathcal{M}_s$. -/
theorem arnoldiPoly_mem_monicPolys (A : Matrix I I ℝ) (s : ℕ) (v : EuclideanSpace ℝ I) :
    arnoldiPoly A s v ∈ monicPolys ℝ s :=
  ⟨arnoldiPoly_monic A s v, arnoldiPoly_natDegree A s v⟩

/-- When $s \le d(A, v)$, evaluating $P_s(z; v)$ at $A$ on $v$ produces the $s$-step Arnoldi
projection $w$. -/
theorem aeval_arnoldiPoly_eq_arnoldiProj (A : Matrix I I ℝ) (s : ℕ) (v : EuclideanSpace ℝ I)
    (hs : s ≤ Module.End.krylovGrade
      (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) v) :
    (aeval (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) (arnoldiPoly A s v)) v =
      A.arnoldiProj s v := by
  classical
  unfold arnoldiPoly
  split_ifs with h'
  · exact (A.existsUnique_monic_aeval_eq_arnoldiProj v h').choose_spec.1.2.2
  · exact absurd hs h'

/-- Uniqueness of $P_s(z; v)$: when $s \le d(A, v)$, any $p \in \mathcal{M}_s$ with
$p(A)v = w$ equals $P_s(z; v)$. -/
theorem eq_arnoldiPoly_of_aeval_eq (A : Matrix I I ℝ) (s : ℕ) (v : EuclideanSpace ℝ I)
    (hs : s ≤ Module.End.krylovGrade
      (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) v)
    {p : ℝ[X]} (hp : p ∈ monicPolys ℝ s)
    (heq : (aeval (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) p) v =
      A.arnoldiProj s v) :
    p = arnoldiPoly A s v :=
  (A.existsUnique_monic_aeval_eq_arnoldiProj v hs).unique ⟨hp.1, hp.2, heq⟩
    ⟨arnoldiPoly_monic A s v, arnoldiPoly_natDegree A s v,
      aeval_arnoldiPoly_eq_arnoldiProj A s v hs⟩

/-- Minimal-norm characterization of the $s$-step Arnoldi projection over both
$A^s v + \mathcal{K}_s(A, v)$ and $\{q(A)v \mid q \in \mathcal{M}_s\}$. -/
theorem arnoldi_proj_min_norm (A : Matrix I I ℝ) (s : ℕ) (v : EuclideanSpace ℝ I) :
    ‖A.arnoldiProj s v‖ =
      sInf ((fun z : EuclideanSpace ℝ I ↦
        ‖((A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) ^ s) v + z‖) ''
          (Module.End.krylovSubspace A.toEuclideanLin v s : Set (EuclideanSpace ℝ I))) ∧
    ‖A.arnoldiProj s v‖ =
      sInf ((fun q : ℝ[X] ↦
        ‖(aeval (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) q) v‖) ''
          monicPolys ℝ s) := by
  refine ⟨?_, A.norm_arnoldiProj_eq_sInf_monic s v⟩
  set u := A.arnoldiProj s v - ((A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) ^ s) v
  have hu_mem : u ∈ (Module.End.krylovSubspace A.toEuclideanLin v s : Set (EuclideanSpace ℝ I)) :=
    A.arnoldiProj_sub_pow_mem_krylovSubspace s v
  have hu_eq : ((A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) ^ s) v + u =
      A.arnoldiProj s v := add_sub_cancel _ _
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨‖A.arnoldiProj s v‖, ⟨u, hu_mem, by dsimp only; rw [hu_eq]⟩⟩ ?_
    rintro _ ⟨z, hz, rfl⟩
    have hpyth := A.norm_arnoldiProj_sq_add_sq_eq s v hz
    have hsq : ‖A.arnoldiProj s v‖ ^ 2 ≤
        ‖((A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) ^ s) v + z‖ ^ 2 := by
      linarith [sq_nonneg
        ‖((A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) ^ s) v + z - A.arnoldiProj s v‖]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  · exact csInf_le ⟨0, by rintro _ ⟨z, _, rfl⟩; exact norm_nonneg _⟩
      ⟨u, hu_mem, by dsimp only; rw [hu_eq]⟩

/-- Vanishing characterization of the $s$-step Arnoldi projection: $w = 0 \iff d(A, v) \le s$. -/
theorem arnoldi_proj_eq_zero_iff (A : Matrix I I ℝ) (s : ℕ) (v : EuclideanSpace ℝ I) :
    A.arnoldiProj s v = 0 ↔
      Module.End.krylovGrade (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) v ≤ s :=
  A.arnoldiProj_eq_zero_iff s v

/-- When $s \le d(A, v)$, there exists a unique monic polynomial $p \in \mathcal{M}_s$ such that
$p(A)v$ equals the $s$-step Arnoldi projection. -/
theorem arnoldi_proj_unique_poly (A : Matrix I I ℝ) (s : ℕ) (v : EuclideanSpace ℝ I)
    (hs : s ≤ Module.End.krylovGrade
      (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) v) :
    ∃! p ∈ monicPolys ℝ s,
      (aeval (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) p) v = A.arnoldiProj s v := by
  rcases A.existsUnique_monic_aeval_eq_arnoldiProj v hs with ⟨p₀, hp₀, hunique⟩
  refine ⟨p₀, ⟨⟨hp₀.1, hp₀.2.1⟩, hp₀.2.2⟩, fun p ⟨hp_mon, hp_eq⟩ ↦ ?_⟩
  exact hunique p ⟨hp_mon.1, hp_mon.2, hp_eq⟩

end ArnoldiPolyAndBasic

section WorstCaseArnoldi

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The worst-case Arnoldi value $\Phi_s(A) = \max_{\|v\|=1} \|P_s(A; v)v\|$ for a real matrix $A$
and step count $s$. -/
noncomputable def worstCaseArnoldiValue (A : Matrix I I ℝ) (s : ℕ) : ℝ :=
  sSup ((fun v : EuclideanSpace ℝ I ↦ ‖A.arnoldiProj s v‖) ''
    Metric.sphere (0 : EuclideanSpace ℝ I) 1)

/-- Definitional expansion of `worstCaseArnoldiValue`. -/
theorem worstCaseArnoldiValue_def (A : Matrix I I ℝ) (s : ℕ) :
    worstCaseArnoldiValue A s =
      sSup ((fun v : EuclideanSpace ℝ I ↦ ‖A.arnoldiProj s v‖) ''
        Metric.sphere (0 : EuclideanSpace ℝ I) 1) := by rfl

private noncomputable def krylovCols (A : Matrix I I ℝ) (s : ℕ)
    (v : EuclideanSpace ℝ I) (j : Fin s) : EuclideanSpace ℝ I :=
  ((A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) ^ (j : ℕ)) v

private noncomputable def krylovGram (A : Matrix I I ℝ) (s : ℕ)
    (v : EuclideanSpace ℝ I) : Matrix (Fin s) (Fin s) ℝ :=
  Matrix.gram ℝ (krylovCols A s v)

private noncomputable def krylovProjFormula (A : Matrix I I ℝ) (s : ℕ)
    (v : EuclideanSpace ℝ I) : EuclideanSpace ℝ I :=
  let G := krylovGram A s v
  let rhs : Fin s → ℝ := fun i ↦
    ⟪krylovCols A s v i, ((A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) ^ s) v⟫_ℝ
  let c : Fin s → ℝ := (G.det)⁻¹ • (G.adjugate *ᵥ rhs)
  ((A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) ^ s) v -
    ∑ j : Fin s, c j • krylovCols A s v j

private lemma continuous_krylovCols (A : Matrix I I ℝ) (s : ℕ) (j : Fin s) :
    Continuous (fun v : EuclideanSpace ℝ I ↦ krylovCols A s v j) :=
  LinearMap.continuous_of_finiteDimensional _

private lemma continuous_krylovGram (A : Matrix I I ℝ) (s : ℕ) : Continuous (krylovGram A s) :=
  continuous_matrix fun i j ↦ (continuous_krylovCols A s i).inner (continuous_krylovCols A s j)

private lemma arnoldiProj_eq_krylovProjFormula (A : Matrix I I ℝ) (s : ℕ)
    {v : EuclideanSpace ℝ I} (hdet : (krylovGram A s v).det ≠ 0) :
    A.arnoldiProj s v = krylovProjFormula A s v := by
  symm
  rw [A.eq_arnoldiProj_iff]
  set G := krylovGram A s v
  set y := ((A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) ^ s) v
  set rhs : Fin s → ℝ := fun i ↦ ⟪krylovCols A s v i, y⟫_ℝ
  set c : Fin s → ℝ := (G.det)⁻¹ • (G.adjugate *ᵥ rhs)
  have hGc : G *ᵥ c = rhs := by
    change G *ᵥ ((G.det)⁻¹ • (G.adjugate *ᵥ rhs)) = rhs
    rw [mulVec_smul, mulVec_mulVec, Matrix.mul_adjugate, smul_mulVec, one_mulVec, smul_smul,
      inv_mul_cancel₀ hdet, one_smul]
  refine ⟨?_, ?_⟩
  · change (y - ∑ j : Fin s, c j • krylovCols A s v j) - y ∈ _
    rw [sub_sub_cancel_left]
    exact Submodule.neg_mem _ (Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Module.End.pow_apply_mem_krylovSubspace _ v j.2))
  · intro u hu
    rw [Module.End.krylovSubspace_def] at hu
    refine Submodule.span_induction (fun x hx ↦ ?_) (inner_zero_right _)
      (fun x₁ x₂ _ _ hx₁ hx₂ ↦ by rw [inner_add_right, hx₁, hx₂, add_zero])
      (fun r x _ hx ↦ by rw [inner_smul_right, hx, mul_zero]) hu
    rcases hx with ⟨j, hj, rfl⟩
    let j' : Fin s := ⟨j, hj⟩
    have horth_j : ⟪krylovCols A s v j', y - ∑ k : Fin s, c k • krylovCols A s v k⟫_ℝ = 0 := by
      rw [inner_sub_right, inner_sum]
      have hsum : ∑ k : Fin s, ⟪krylovCols A s v j', c k • krylovCols A s v k⟫_ℝ = (G *ᵥ c) j' := by
        simp only [inner_smul_right, mulVec, dotProduct, G, krylovGram, Matrix.gram_apply, mul_comm]
      rw [hsum, hGc]
      simp [rhs]
    change ⟪y - ∑ k : Fin s, c k • krylovCols A s v k, krylovCols A s v j'⟫_ℝ = 0
    rwa [real_inner_comm]

private lemma continuous_sum_fin {α E : Type*} {s : ℕ} [TopologicalSpace α] [NormedAddCommGroup E]
    (S : Finset (Fin s)) (f : Fin s → α → E)
    (hf : ∀ i ∈ S, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ S, f i x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a S)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousOn_sum_fin {α E : Type*} {s : ℕ} [TopologicalSpace α]
    [NormedAddCommGroup E] {U : Set α} (S : Finset (Fin s)) (f : Fin s → α → E)
    (hf : ∀ i ∈ S, ContinuousOn (f i) U) : ContinuousOn (fun x ↦ ∑ i ∈ S, f i x) U := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a S ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a S)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousAt_arnoldiProj_of_lt_krylovGrade (A : Matrix I I ℝ) (s : ℕ)
    {v₀ : EuclideanSpace ℝ I}
    (hv₀ : s < Module.End.krylovGrade
      (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) v₀) :
    ContinuousAt (A.arnoldiProj s) v₀ := by
  let U : Set (EuclideanSpace ℝ I) := {v | (krylovGram A s v).det ≠ 0}
  have hU_open : IsOpen U := isOpen_ne.preimage (continuous_krylovGram A s).matrix_det
  have hv₀_mem : v₀ ∈ U := Matrix.det_gram_ne_zero_iff_linearIndependent.mpr
    (Module.End.linearIndependent_pow_apply_of_le_krylovGrade _ v₀ hv₀.le)
  have hcont_rhs : Continuous (fun v : EuclideanSpace ℝ I ↦ fun i : Fin s ↦
      ⟪krylovCols A s v i, ((A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) ^ s) v⟫_ℝ) :=
    continuous_pi fun i ↦
      (continuous_krylovCols A s i).inner (LinearMap.continuous_of_finiteDimensional _)
  have hcont_adj_rhs : Continuous (fun v : EuclideanSpace ℝ I ↦
      (krylovGram A s v).adjugate *ᵥ (fun i : Fin s ↦
        ⟪krylovCols A s v i, ((A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) ^ s) v⟫_ℝ)) :=
    continuous_pi fun j ↦ continuous_sum_fin Finset.univ _ fun i _ ↦
      ((continuous_apply i).comp ((continuous_apply j).comp
        (continuous_krylovGram A s).matrix_adjugate)).mul ((continuous_apply i).comp hcont_rhs)
  have hcontOn_formula : ContinuousOn (krylovProjFormula A s) U := by
    refine (LinearMap.continuous_of_finiteDimensional _).continuousOn.sub
      (continuousOn_sum_fin Finset.univ _ fun j _ ↦ ?_)
    refine ContinuousOn.smul (f := fun v ↦
        (((krylovGram A s v).det)⁻¹ • ((krylovGram A s v).adjugate *ᵥ fun i : Fin s ↦
          ⟪krylovCols A s v i, ((A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) ^ s) v⟫_ℝ))
          j)
      ?_ (continuous_krylovCols A s j).continuousOn
    exact ((continuous_krylovGram A s).matrix_det.continuousOn.inv₀ fun _ hv ↦ hv).mul
      ((continuous_apply j).comp hcont_adj_rhs).continuousOn
  exact (hcontOn_formula.congr fun _ hv ↦ arnoldiProj_eq_krylovProjFormula A s hv).continuousAt
    (hU_open.mem_nhds hv₀_mem)

/-- The map $v \mapsto \|P_s(A; v)v\|$ is continuous on $\mathbb{R}^I$. -/
theorem continuous_norm_arnoldiProj (A : Matrix I I ℝ) (s : ℕ) :
    Continuous (fun v : EuclideanSpace ℝ I ↦ ‖A.arnoldiProj s v‖) := by
  rw [continuous_iff_continuousAt]
  intro v₀
  by_cases hle : Module.End.krylovGrade
      (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) v₀ ≤ s
  · have h0 : A.arnoldiProj s v₀ = 0 := (A.arnoldiProj_eq_zero_iff s v₀).mpr hle
    rcases (Module.End.exists_monic_aeval_eq_zero_iff_krylovGrade_le
      (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) v₀ s).mpr hle with
      ⟨p₀, hp₀_mon, hp₀_deg, hp₀_eq⟩
    have hat := (LinearMap.continuous_of_finiteDimensional
      (aeval (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) p₀)).norm.continuousAt
      (x := v₀)
    rw [ContinuousAt, hp₀_eq, norm_zero] at hat
    rw [ContinuousAt, h0, norm_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hat
      (fun _ ↦ norm_nonneg _)
      (fun v ↦ A.norm_arnoldiProj_le_norm_aeval_monic v hp₀_mon hp₀_deg)
  · push Not at hle
    exact (continuousAt_arnoldiProj_of_lt_krylovGrade A s hle).norm

private lemma nonempty_of_lt_natDegree_minpoly (A : Matrix I I ℝ) {s : ℕ}
    (hs : s < (minpoly ℝ A).natDegree) : Nonempty I := by
  by_contra hI
  rw [not_nonempty_iff] at hI
  have hsub : Subsingleton (Matrix I I ℝ) := inferInstance
  have hdvd : minpoly ℝ A ∣ (1 : ℝ[X]) :=
    minpoly.dvd ℝ A (by simp [Subsingleton.elim (1 : Matrix I I ℝ) 0])
  have hdeg : (minpoly ℝ A).natDegree ≤ 0 := by
    simpa using Polynomial.natDegree_le_of_dvd hdvd one_ne_zero
  omega

private lemma nonempty_unit_sphere (A : Matrix I I ℝ) {s : ℕ}
    (hs : s < (minpoly ℝ A).natDegree) :
    (Metric.sphere (0 : EuclideanSpace ℝ I) 1).Nonempty := by
  have : Nonempty I := nonempty_of_lt_natDegree_minpoly A hs
  exact ⟨EuclideanSpace.single (Classical.arbitrary I) 1, by simp⟩

/-- Existence of a worst-case Arnoldi vector: for $1 \le s < d(A)$, there exists a unit vector
$v \in \mathbb{R}^I$ attaining $\|P_s(A; v)v\| = \Phi_s(A)$. -/
theorem exists_worstCaseArnoldi (A : Matrix I I ℝ) {s : ℕ}
    (hs : 1 ≤ s) (hsd : s < (minpoly ℝ A).natDegree) :
    ∃ v ∈ Metric.sphere (0 : EuclideanSpace ℝ I) 1,
      ‖A.arnoldiProj s v‖ = worstCaseArnoldiValue A s := by
  let _ := hs
  rcases (isCompact_sphere (0 : EuclideanSpace ℝ I) 1).exists_isMaxOn
    (nonempty_unit_sphere A hsd) (continuous_norm_arnoldiProj A s).continuousOn with
    ⟨v, hv_mem, hv_max⟩
  refine ⟨v, hv_mem, le_antisymm ?_ ?_⟩
  · exact le_csSup ((isCompact_sphere (0 : EuclideanSpace ℝ I) 1).image
      (continuous_norm_arnoldiProj A s)).bddAbove ⟨v, hv_mem, rfl⟩
  · refine csSup_le ((nonempty_unit_sphere A hsd).image _) ?_
    rintro _ ⟨u, hu_mem, rfl⟩
    exact hv_max hu_mem

/-- Upper bound by the ideal Arnoldi problem: for $1 \le s < d(A)$ and every $p \in \mathcal{M}_s$,
$\Phi_s(A) \le \|p(A)\|$. -/
theorem worstCaseArnoldiValue_le_idealArnoldi (A : Matrix I I ℝ) {s : ℕ}
    (hs : 1 ≤ s) (hsd : s < (minpoly ℝ A).natDegree) {p : ℝ[X]} (hp : p ∈ monicPolys ℝ s) :
    worstCaseArnoldiValue A s ≤
      ‖(aeval (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I))
        p).toContinuousLinearMap‖ := by
  rcases exists_worstCaseArnoldi A hs hsd with ⟨v, hv_mem, hv_eq⟩
  have hv_norm : ‖v‖ = 1 := by simpa using hv_mem
  rw [← hv_eq]
  calc
    ‖A.arnoldiProj s v‖
      ≤ ‖(aeval (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) p) v‖ :=
        A.norm_arnoldiProj_le_norm_aeval_monic v hp.1 hp.2
    _ ≤ ‖(aeval (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I))
          p).toContinuousLinearMap‖ * ‖v‖ :=
        ContinuousLinearMap.le_opNorm
          ((aeval (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I))
            p).toContinuousLinearMap) v
    _ = ‖(aeval (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I))
          p).toContinuousLinearMap‖ := by rw [hv_norm, mul_one]

end WorstCaseArnoldi

section ACISequence

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Normalized iterate $v_k$ of the $\mathrm{ACI}(s)$ algorithm. -/
noncomputable def aciV (A : Matrix I I ℝ) (s : ℕ) (v₀ : EuclideanSpace ℝ I) :
    ℕ → EuclideanSpace ℝ I
  | 0 => v₀
  | k + 1 =>
    let w := ‖A.arnoldiProj s (aciV A s v₀ k)‖⁻¹ • A.arnoldiProj s (aciV A s v₀ k)
    let vt := Aᵀ.arnoldiProj s w
    ‖vt‖⁻¹ • vt

/-- Unnormalized $A$-Arnoldi projection $\widetilde{w}_k = P_s(A; v_k) v_k$ of $\mathrm{ACI}(s)$. -/
noncomputable def aciWTilde (A : Matrix I I ℝ) (s : ℕ) (v₀ : EuclideanSpace ℝ I) (k : ℕ) :
    EuclideanSpace ℝ I :=
  A.arnoldiProj s (aciV A s v₀ k)

/-- Normalized vector $w_k = \widetilde{w}_k / \|\widetilde{w}_k\|$ of $\mathrm{ACI}(s)$. -/
noncomputable def aciW (A : Matrix I I ℝ) (s : ℕ) (v₀ : EuclideanSpace ℝ I) (k : ℕ) :
    EuclideanSpace ℝ I :=
  ‖aciWTilde A s v₀ k‖⁻¹ • aciWTilde A s v₀ k

/-- Unnormalized $A^T$-Arnoldi projection $\widetilde{v}_k$ of $\mathrm{ACI}(s)$, equal to
$P_s(A^T; w_{k-1}) w_{k-1}$ for $k \ge 1$ and $v_0$ at $k = 0$. -/
noncomputable def aciVTilde (A : Matrix I I ℝ) (s : ℕ) (v₀ : EuclideanSpace ℝ I) :
    ℕ → EuclideanSpace ℝ I
  | 0 => v₀
  | k + 1 => Aᵀ.arnoldiProj s (aciW A s v₀ k)

/-- Initial iterate $v_0$ of `aciV`. -/
@[simp, grind =] theorem aciV_zero (A : Matrix I I ℝ) (s : ℕ) (v₀ : EuclideanSpace ℝ I) :
    aciV A s v₀ 0 = v₀ := by rfl

/-- Definitional expansion of `aciWTilde`. -/
theorem aciWTilde_def (A : Matrix I I ℝ) (s : ℕ) (v₀ : EuclideanSpace ℝ I) (k : ℕ) :
    aciWTilde A s v₀ k = A.arnoldiProj s (aciV A s v₀ k) := by rfl

/-- Definitional expansion of `aciW`. -/
theorem aciW_def (A : Matrix I I ℝ) (s : ℕ) (v₀ : EuclideanSpace ℝ I) (k : ℕ) :
    aciW A s v₀ k = ‖aciWTilde A s v₀ k‖⁻¹ • aciWTilde A s v₀ k := by rfl

/-- Successor step of `aciVTilde`. -/
@[simp, grind =] theorem aciVTilde_succ (A : Matrix I I ℝ) (s : ℕ)
    (v₀ : EuclideanSpace ℝ I) (k : ℕ) :
    aciVTilde A s v₀ (k + 1) = Aᵀ.arnoldiProj s (aciW A s v₀ k) := by rfl

/-- Successor step of `aciV`. -/
@[simp, grind =] theorem aciV_succ (A : Matrix I I ℝ) (s : ℕ)
    (v₀ : EuclideanSpace ℝ I) (k : ℕ) :
    aciV A s v₀ (k + 1) = ‖aciVTilde A s v₀ (k + 1)‖⁻¹ • aciVTilde A s v₀ (k + 1) := by rfl

private lemma inner_toEuclideanLin_eq_transpose (A : Matrix I I ℝ)
    (x y : EuclideanSpace ℝ I) :
    ⟪(A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) x, y⟫_ℝ =
      ⟪x, (Aᵀ.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) y⟫_ℝ := by
  have hconj : A.conjTranspose = Aᵀ := by ext i j; simp
  have hadj : Aᵀ.toEuclideanLin = LinearMap.adjoint A.toEuclideanLin := by
    rw [← hconj, Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  change ⟪A.toEuclideanLin x, y⟫_ℝ = ⟪x, Aᵀ.toEuclideanLin y⟫_ℝ
  rw [hadj, LinearMap.adjoint_inner_right]

private lemma inner_pow_toEuclideanLin_eq_transpose (A : Matrix I I ℝ) (m : ℕ)
    (x y : EuclideanSpace ℝ I) :
    ⟪((A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) ^ m) x, y⟫_ℝ =
      ⟪x, ((Aᵀ.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) ^ m) y⟫_ℝ := by
  induction m generalizing x y with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', pow_succ]
    change ⟪(A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I))
        (((A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) ^ m) x), y⟫_ℝ =
      ⟪x, ((Aᵀ.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) ^ m)
        ((Aᵀ.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) y)⟫_ℝ
    rw [inner_toEuclideanLin_eq_transpose, ih]

private lemma inner_aeval_toEuclideanLin_eq_transpose (A : Matrix I I ℝ) (q : ℝ[X])
    (x y : EuclideanSpace ℝ I) :
    ⟪(aeval (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) q) x, y⟫_ℝ =
      ⟪x, (aeval (Aᵀ.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) q) y⟫_ℝ := by
  induction q using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [map_add, LinearMap.add_apply, inner_add_left, inner_add_right, ihp, ihq]
  | monomial n a =>
    simp only [aeval_monomial]
    change ⟪a • (((A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) ^ n) x), y⟫_ℝ =
      ⟪x, a • (((Aᵀ.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) ^ n) y)⟫_ℝ
    rw [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
      inner_pow_toEuclideanLin_eq_transpose]

private lemma inner_arnoldiProj_eq_inner_aeval_monic (B : Matrix I I ℝ) (s : ℕ)
    (u : EuclideanSpace ℝ I) {q : ℝ[X]} (hq : q ∈ monicPolys ℝ s) :
    ⟪B.arnoldiProj s u,
      (aeval (B.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) q) u⟫_ℝ =
        ‖B.arnoldiProj s u‖ ^ 2 := by
  rcases exists_monic_aeval_eq_arnoldiProj B s u with ⟨p₀, hp₀_mon, hp₀_deg, hp₀_eq⟩
  have hdiff : (aeval (B.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) q) u -
      B.arnoldiProj s u ∈ Module.End.krylovSubspace B.toEuclideanLin u s := by
    rw [← hp₀_eq, ← LinearMap.sub_apply, ← map_sub,
      Module.End.mem_krylovSubspace_iff_exists_degreeLT]
    refine ⟨q - p₀, Polynomial.mem_degreeLT.mpr ?_, rfl⟩
    have h1 : q.degree = (s : WithBot ℕ) := by rw [degree_eq_natDegree hq.1.ne_zero, hq.2]
    have h2 : p₀.degree = (s : WithBot ℕ) := by rw [degree_eq_natDegree hp₀_mon.ne_zero, hp₀_deg]
    rw [← h1]
    refine degree_sub_lt_left (by rw [h1, h2]) hq.1.ne_zero ?_
    rw [hq.1.leadingCoeff, hp₀_mon.leadingCoeff]
  have horth := B.arnoldiProj_orthog_krylovSubspace s u hdiff
  rw [inner_sub_right, sub_eq_zero] at horth
  rw [horth, real_inner_self_eq_norm_sq]

private lemma half_step_properties (B : Matrix I I ℝ) (s : ℕ) (u : EuclideanSpace ℝ I)
    (hu_norm : ‖u‖ = 1)
    (hu_grade : s + 1 ≤ Module.End.krylovGrade
      (B.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) u) :
    let wt := B.arnoldiProj s u
    let w := ‖wt‖⁻¹ • wt
    let vt := Bᵀ.arnoldiProj s w
    let u' := ‖vt‖⁻¹ • vt
    wt ≠ 0 ∧ ‖w‖ = 1 ∧
      s + 1 ≤ Module.End.krylovGrade
        (Bᵀ.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) w ∧
      vt ≠ 0 ∧ ‖u'‖ = 1 ∧
      ‖wt‖ = ⟪u, vt⟫_ℝ ∧ ‖wt‖ ≤ ‖vt‖ ∧
      (‖wt‖ = ‖vt‖ ↔ ∃ α : ℝ, α ≠ 0 ∧ u = α • u') ∧
      ‖u' - u‖ ^ 2 = 2 * (1 - ‖wt‖ / ‖vt‖) := by
  intro wt w vt u'
  have hwt_ne : wt ≠ 0 := fun h0 ↦ by
    have := (B.arnoldiProj_eq_zero_iff s u).mp h0; omega
  have hwt_pos : 0 < ‖wt‖ := norm_pos_iff.mpr hwt_ne
  have hw_norm : ‖w‖ = 1 := norm_smul_inv_norm hwt_ne
  have hinner_q : ∀ q ∈ monicPolys ℝ s,
      ‖wt‖ = ⟪u, (aeval (Bᵀ.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) q) w⟫_ℝ := by
    intro q hq
    have h1 := inner_arnoldiProj_eq_inner_aeval_monic B s u hq
    rw [real_inner_comm] at h1
    rw [inner_aeval_toEuclideanLin_eq_transpose B] at h1
    have h2 : (aeval (Bᵀ.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) q) w =
        ‖wt‖⁻¹ • (aeval (Bᵀ.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) q) wt := by
      simp [w, map_smul]
    rw [h2, inner_smul_right, h1, sq, ← mul_assoc, inv_mul_cancel₀ hwt_pos.ne', one_mul]
  have hw_grade : s + 1 ≤ Module.End.krylovGrade
      (Bᵀ.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) w := by
    by_contra hlt
    push Not at hlt
    rcases (Module.End.exists_monic_aeval_eq_zero_iff_krylovGrade_le
      (Bᵀ.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) w s).mpr (Nat.le_of_lt_succ hlt) with
      ⟨q₀, hq₀_mon, hq₀_deg, hq₀_eq⟩
    have h0 := hinner_q q₀ ⟨hq₀_mon, hq₀_deg⟩
    rw [hq₀_eq, inner_zero_right] at h0
    linarith
  have hvt_ne : vt ≠ 0 := fun h0 ↦ by
    have := (Bᵀ.arnoldiProj_eq_zero_iff s w).mp h0; omega
  have hvt_pos : 0 < ‖vt‖ := norm_pos_iff.mpr hvt_ne
  have hu'_norm : ‖u'‖ = 1 := norm_smul_inv_norm hvt_ne
  have hinner_vt : ‖wt‖ = ⟪u, vt⟫_ℝ := by
    have hq := hinner_q (arnoldiPoly Bᵀ s w) (arnoldiPoly_mem_monicPolys Bᵀ s w)
    rwa [aeval_arnoldiPoly_eq_arnoldiProj Bᵀ s w (Nat.le_of_succ_le hw_grade)] at hq
  have hle : ‖wt‖ ≤ ‖vt‖ := by
    calc ‖wt‖ = ⟪u, vt⟫_ℝ := hinner_vt
      _ ≤ ‖u‖ * ‖vt‖ := real_inner_le_norm u vt
      _ = ‖vt‖ := by rw [hu_norm, one_mul]
  have hvt_eq : vt = ‖vt‖ • u' := by simp [u', smul_smul, mul_inv_cancel₀ hvt_pos.ne']
  have heq_iff : ‖wt‖ = ‖vt‖ ↔ ∃ α : ℝ, α ≠ 0 ∧ u = α • u' := by
    constructor
    · intro heq
      have hcol := (inner_eq_norm_mul_iff_real).mp
        (by rw [← hinner_vt, heq, hu_norm, one_mul] : ⟪u, vt⟫_ℝ = ‖u‖ * ‖vt‖)
      have hcol' : ‖vt‖ • u = ‖vt‖ • u' := by
        calc ‖vt‖ • u = ‖u‖ • vt := hcol
          _ = vt := by rw [hu_norm, one_smul]
          _ = ‖vt‖ • u' := hvt_eq
      refine ⟨1, one_ne_zero, ?_⟩
      calc u = (‖vt‖⁻¹ * ‖vt‖) • u := by rw [inv_mul_cancel₀ hvt_pos.ne', one_smul]
        _ = ‖vt‖⁻¹ • (‖vt‖ • u) := mul_smul _ _ _
        _ = ‖vt‖⁻¹ • (‖vt‖ • u') := by rw [hcol']
        _ = (‖vt‖⁻¹ * ‖vt‖) • u' := (mul_smul _ _ _).symm
        _ = (1 : ℝ) • u' := by rw [inv_mul_cancel₀ hvt_pos.ne']
    · rintro ⟨α, _, hα_eq⟩
      have habs : |α| = 1 := by
        have h1 : ‖α • u'‖ = 1 := hα_eq ▸ hu_norm
        rwa [norm_smul, Real.norm_eq_abs, hu'_norm, mul_one] at h1
      rcases (abs_eq zero_le_one).mp habs with rfl | rfl
      · rw [one_smul] at hα_eq
        rw [hinner_vt, hα_eq]
        conv_lhs => rw [hvt_eq]
        rw [inner_smul_right, real_inner_self_eq_norm_sq, hu'_norm, one_pow, mul_one]
      · exfalso
        rw [neg_one_smul] at hα_eq
        rw [hinner_vt, hα_eq] at hwt_pos
        conv_rhs at hwt_pos => rw [hvt_eq]
        rw [inner_neg_left, inner_smul_right, real_inner_self_eq_norm_sq, hu'_norm,
          one_pow, mul_one] at hwt_pos
        linarith
  have hdist_sq : ‖u' - u‖ ^ 2 = 2 * (1 - ‖wt‖ / ‖vt‖) := by
    rw [norm_sub_sq_real, hu'_norm, hu_norm, real_inner_comm]
    have hu'_inner : ⟪u, u'⟫_ℝ = ‖wt‖ / ‖vt‖ := by
      simp [u', inner_smul_right, ← hinner_vt, div_eq_inv_mul]
    rw [hu'_inner]
    ring
  exact ⟨hwt_ne, hw_norm, hw_grade, hvt_ne, hu'_norm, hinner_vt, hle, heq_iff, hdist_sq⟩

private lemma aciV_invariant (A : Matrix I I ℝ) {s : ℕ} {v₀ : EuclideanSpace ℝ I}
    (hv₀_norm : ‖v₀‖ = 1)
    (hv₀_grade : s + 1 ≤ Module.End.krylovGrade
      (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) v₀) (k : ℕ) :
    ‖aciV A s v₀ k‖ = 1 ∧
      s + 1 ≤ Module.End.krylovGrade
        (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) (aciV A s v₀ k) := by
  induction k with
  | zero => exact ⟨hv₀_norm, hv₀_grade⟩
  | succ k ih =>
    have h1 := half_step_properties A s (aciV A s v₀ k) ih.1 ih.2
    have h2 := half_step_properties Aᵀ s (aciW A s v₀ k) h1.2.1 h1.2.2.1
    rw [Matrix.transpose_transpose] at h2
    exact ⟨h1.2.2.2.2.1, h2.2.2.1⟩

/-- Well-definedness of all iterates of the $\mathrm{ACI}(s)$ algorithm: every residual vector
$\widetilde{w}_k, \widetilde{v}_{k+1}$ is nonzero and has Krylov grade at least $s + 1$, and every
normalized iterate $w_k, v_{k+1}$ has unit Euclidean norm. -/
theorem aci_wellDefined (A : Matrix I I ℝ) {s : ℕ} (hs : 1 ≤ s)
    (hsd : s < (minpoly ℝ A).natDegree) {v₀ : EuclideanSpace ℝ I}
    (hv₀_norm : ‖v₀‖ = 1)
    (hv₀_grade : s + 1 ≤ Module.End.krylovGrade
      (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) v₀) :
    (∀ k, aciWTilde A s v₀ k ≠ 0) ∧
    (∀ k, ‖aciW A s v₀ k‖ = 1) ∧
    (∀ k, s + 1 ≤ Module.End.krylovGrade
      (Aᵀ.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) (aciW A s v₀ k)) ∧
    (∀ k, aciVTilde A s v₀ (k + 1) ≠ 0) ∧
    (∀ k, ‖aciV A s v₀ (k + 1)‖ = 1) ∧
    (∀ k, s + 1 ≤ Module.End.krylovGrade
      (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) (aciV A s v₀ (k + 1))) := by
  let _ := hs; let _ := hsd
  have hinv := aciV_invariant A hv₀_norm hv₀_grade
  exact ⟨fun k ↦ (half_step_properties A s (aciV A s v₀ k) (hinv k).1 (hinv k).2).1,
    fun k ↦ (half_step_properties A s (aciV A s v₀ k) (hinv k).1 (hinv k).2).2.1,
    fun k ↦ (half_step_properties A s (aciV A s v₀ k) (hinv k).1 (hinv k).2).2.2.1,
    fun k ↦ (half_step_properties A s (aciV A s v₀ k) (hinv k).1 (hinv k).2).2.2.2.1,
    fun k ↦ (hinv (k + 1)).1, fun k ↦ (hinv (k + 1)).2⟩

private lemma worstCaseArnoldiValue_le_transpose [Nonempty I] (A : Matrix I I ℝ) (s : ℕ) :
    worstCaseArnoldiValue A s ≤ worstCaseArnoldiValue Aᵀ s := by
  have hne : (Metric.sphere (0 : EuclideanSpace ℝ I) 1).Nonempty :=
    ⟨EuclideanSpace.single (Classical.arbitrary I) 1, by simp⟩
  rcases (isCompact_sphere (0 : EuclideanSpace ℝ I) 1).exists_isMaxOn hne
    (continuous_norm_arnoldiProj A s).continuousOn with ⟨v, hv_mem, hv_max⟩
  have hphi_eq : worstCaseArnoldiValue A s = ‖A.arnoldiProj s v‖ := by
    refine le_antisymm (csSup_le (hne.image _) fun _ ⟨u, hu, heq⟩ ↦ heq ▸ hv_max hu)
      (le_csSup ((isCompact_sphere (0 : EuclideanSpace ℝ I) 1).image
        (continuous_norm_arnoldiProj A s)).bddAbove ⟨v, hv_mem, rfl⟩)
  rw [hphi_eq]
  rcases le_or_gt ‖A.arnoldiProj s v‖ 0 with hle0 | hpos
  · rcases hne with ⟨u, hu_mem⟩
    exact hle0.trans ((norm_nonneg _).trans (le_csSup
      ((isCompact_sphere (0 : EuclideanSpace ℝ I) 1).image
        (continuous_norm_arnoldiProj Aᵀ s)).bddAbove ⟨u, hu_mem, rfl⟩))
  · set wt := A.arnoldiProj s v
    set w := ‖wt‖⁻¹ • wt
    have hwt_ne : wt ≠ 0 := norm_pos_iff.mp hpos
    have hw_mem : w ∈ Metric.sphere (0 : EuclideanSpace ℝ I) 1 := by
      rw [mem_sphere_zero_iff_norm]; exact norm_smul_inv_norm hwt_ne
    have hv_norm : ‖v‖ = 1 := by simpa using hv_mem
    have hinner_q : ∀ q ∈ monicPolys ℝ s,
        ‖wt‖ = ⟪v, (aeval (Aᵀ.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) q) w⟫_ℝ := by
      intro q hq
      have h1 := inner_arnoldiProj_eq_inner_aeval_monic A s v hq
      rw [real_inner_comm] at h1; rw [inner_aeval_toEuclideanLin_eq_transpose A] at h1
      have h2 : (aeval (Aᵀ.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) q) w =
          ‖wt‖⁻¹ • (aeval (Aᵀ.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) q) wt := by
        simp [w, map_smul]
      rw [h2, inner_smul_right, h1, sq, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
    have hle_aeval : ‖wt‖ ≤
        ‖(aeval (Aᵀ.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I))
          (arnoldiPoly Aᵀ s w)) w‖ := by
      calc ‖wt‖ = ⟪v, (aeval (Aᵀ.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I))
            (arnoldiPoly Aᵀ s w)) w⟫_ℝ := hinner_q _ (arnoldiPoly_mem_monicPolys Aᵀ s w)
        _ ≤ ‖v‖ * ‖(aeval (Aᵀ.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I))
            (arnoldiPoly Aᵀ s w)) w‖ := real_inner_le_norm _ _
        _ = ‖(aeval (Aᵀ.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I))
            (arnoldiPoly Aᵀ s w)) w‖ := by rw [hv_norm, one_mul]
    have hle_proj : ‖wt‖ ≤ ‖Aᵀ.arnoldiProj s w‖ := by
      by_cases hgw : s ≤ Module.End.krylovGrade
          (Aᵀ.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) w
      · rwa [aeval_arnoldiPoly_eq_arnoldiProj Aᵀ s w hgw] at hle_aeval
      · push Not at hgw; exfalso
        rcases (Module.End.exists_monic_aeval_eq_zero_iff_krylovGrade_le
          (Aᵀ.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) w s).mpr hgw.le with
          ⟨q₀, hq₀_mon, hq₀_deg, hq₀_eq⟩
        have h0' := hinner_q q₀ ⟨hq₀_mon, hq₀_deg⟩
        rw [hq₀_eq, inner_zero_right] at h0'; linarith
    exact hle_proj.trans (le_csSup ((isCompact_sphere (0 : EuclideanSpace ℝ I) 1).image
      (continuous_norm_arnoldiProj Aᵀ s)).bddAbove ⟨w, hw_mem, rfl⟩)

/-- Transpose symmetry of the worst-case Arnoldi value: $\Phi_s(A^T) = \Phi_s(A)$ for
$1 \le s < d(A)$. -/
theorem worstCaseArnoldiValue_transpose (A : Matrix I I ℝ) {s : ℕ}
    (hs : 1 ≤ s) (hsd : s < (minpoly ℝ A).natDegree) :
    worstCaseArnoldiValue Aᵀ s = worstCaseArnoldiValue A s := by
  let _ := hs
  have : Nonempty I := nonempty_of_lt_natDegree_minpoly A hsd
  refine le_antisymm ?_ (worstCaseArnoldiValue_le_transpose A s)
  have h := worstCaseArnoldiValue_le_transpose Aᵀ s
  rwa [Matrix.transpose_transpose] at h

/-- Monotone interlacing of the $\mathrm{ACI}(s)$ residual norms:
$\|\widetilde{w}_k\| \le \|\widetilde{v}_{k+1}\| \le \|\widetilde{w}_{k+1}\|$ and upper bounds by
$\Phi_s(A)$ and $\Phi_s(A^T)$. -/
theorem aci_monotone_interlace (A : Matrix I I ℝ) {s : ℕ} (hs : 1 ≤ s)
    (hsd : s < (minpoly ℝ A).natDegree) {v₀ : EuclideanSpace ℝ I}
    (hv₀_norm : ‖v₀‖ = 1)
    (hv₀_grade : s + 1 ≤ Module.End.krylovGrade
      (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) v₀) :
    (∀ k, ‖aciWTilde A s v₀ k‖ ≤ ‖aciVTilde A s v₀ (k + 1)‖) ∧
    (∀ k, ‖aciVTilde A s v₀ (k + 1)‖ ≤ ‖aciWTilde A s v₀ (k + 1)‖) ∧
    (∀ k, ‖aciWTilde A s v₀ k‖ ≤ worstCaseArnoldiValue A s) ∧
    (∀ k, ‖aciVTilde A s v₀ (k + 1)‖ ≤ worstCaseArnoldiValue Aᵀ s) := by
  have hwd := aci_wellDefined A hs hsd hv₀_norm hv₀_grade
  have hinv := aciV_invariant A hv₀_norm hv₀_grade
  refine ⟨fun k ↦ (half_step_properties A s (aciV A s v₀ k) (hinv k).1 (hinv k).2).2.2.2.2.2.2.1,
    fun k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩
  · have h2 := half_step_properties Aᵀ s (aciW A s v₀ k) (hwd.2.1 k) (hwd.2.2.1 k)
    rw [Matrix.transpose_transpose] at h2
    exact h2.2.2.2.2.2.2.1
  · exact le_csSup ((isCompact_sphere (0 : EuclideanSpace ℝ I) 1).image
      (continuous_norm_arnoldiProj A s)).bddAbove ⟨aciV A s v₀ k, by simp [(hinv k).1], rfl⟩
  · exact le_csSup ((isCompact_sphere (0 : EuclideanSpace ℝ I) 1).image
      (continuous_norm_arnoldiProj Aᵀ s)).bddAbove ⟨aciW A s v₀ k, by simp [hwd.2.1 k], rfl⟩

/-- Equality characterization $\|\widetilde{w}_k\| = \|\widetilde{v}_{k+1}\| \iff
\exists \alpha \ne 0,\, v_k = \alpha v_{k+1}$. -/
theorem norm_aciWTilde_eq_norm_aciVTilde_succ_iff (A : Matrix I I ℝ) {s : ℕ} (hs : 1 ≤ s)
    (hsd : s < (minpoly ℝ A).natDegree) {v₀ : EuclideanSpace ℝ I}
    (hv₀_norm : ‖v₀‖ = 1)
    (hv₀_grade : s + 1 ≤ Module.End.krylovGrade
      (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) v₀) (k : ℕ) :
    ‖aciWTilde A s v₀ k‖ = ‖aciVTilde A s v₀ (k + 1)‖ ↔
      ∃ α : ℝ, α ≠ 0 ∧ aciV A s v₀ k = α • aciV A s v₀ (k + 1) := by
  let _ := hs; let _ := hsd
  have hinv := aciV_invariant A hv₀_norm hv₀_grade
  exact (half_step_properties A s (aciV A s v₀ k) (hinv k).1 (hinv k).2).2.2.2.2.2.2.2.1

/-- Equality characterization $\|\widetilde{v}_{k+1}\| = \|\widetilde{w}_{k+1}\| \iff
\exists \beta \ne 0,\, w_k = \beta w_{k+1}$. -/
theorem norm_aciVTilde_succ_eq_norm_aciWTilde_succ_iff (A : Matrix I I ℝ) {s : ℕ} (hs : 1 ≤ s)
    (hsd : s < (minpoly ℝ A).natDegree) {v₀ : EuclideanSpace ℝ I}
    (hv₀_norm : ‖v₀‖ = 1)
    (hv₀_grade : s + 1 ≤ Module.End.krylovGrade
      (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) v₀) (k : ℕ) :
    ‖aciVTilde A s v₀ (k + 1)‖ = ‖aciWTilde A s v₀ (k + 1)‖ ↔
      ∃ β : ℝ, β ≠ 0 ∧ aciW A s v₀ k = β • aciW A s v₀ (k + 1) := by
  have hwd := aci_wellDefined A hs hsd hv₀_norm hv₀_grade
  have h2 := half_step_properties Aᵀ s (aciW A s v₀ k) (hwd.2.1 k) (hwd.2.2.1 k)
  rw [Matrix.transpose_transpose] at h2
  exact h2.2.2.2.2.2.2.2.1

/-- Common asymptotic residual norm $\tau = \sup_{k \ge 0} \|\widetilde{w}_k\|$ of the
$\mathrm{ACI}(s)$ iteration. -/
noncomputable def aciLimitNorm (A : Matrix I I ℝ) (s : ℕ) (v₀ : EuclideanSpace ℝ I) : ℝ :=
  sSup (Set.range fun k ↦ ‖aciWTilde A s v₀ k‖)

/-- Definitional expansion of `aciLimitNorm`. -/
theorem aciLimitNorm_def (A : Matrix I I ℝ) (s : ℕ) (v₀ : EuclideanSpace ℝ I) :
    aciLimitNorm A s v₀ = sSup (Set.range fun k ↦ ‖aciWTilde A s v₀ k‖) := by rfl

private lemma bddAbove_range_norm_aciWTilde (A : Matrix I I ℝ) {s : ℕ} (hs : 1 ≤ s)
    (hsd : s < (minpoly ℝ A).natDegree) {v₀ : EuclideanSpace ℝ I}
    (hv₀_norm : ‖v₀‖ = 1)
    (hv₀_grade : s + 1 ≤ Module.End.krylovGrade
      (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) v₀) :
    BddAbove (Set.range fun k ↦ ‖aciWTilde A s v₀ k‖) :=
  ⟨worstCaseArnoldiValue A s, fun _ ⟨k, heq⟩ ↦
    heq ▸ (aci_monotone_interlace A hs hsd hv₀_norm hv₀_grade).2.2.1 k⟩

/-- Positivity of the $\mathrm{ACI}(s)$ limit norm $\tau > 0$. -/
theorem aciLimitNorm_pos (A : Matrix I I ℝ) {s : ℕ} (hs : 1 ≤ s)
    (hsd : s < (minpoly ℝ A).natDegree) {v₀ : EuclideanSpace ℝ I}
    (hv₀_norm : ‖v₀‖ = 1)
    (hv₀_grade : s + 1 ≤ Module.End.krylovGrade
      (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) v₀) :
    0 < aciLimitNorm A s v₀ :=
  (norm_pos_iff.mpr ((aci_wellDefined A hs hsd hv₀_norm hv₀_grade).1 0)).trans_le
    (le_csSup (bddAbove_range_norm_aciWTilde A hs hsd hv₀_norm hv₀_grade) ⟨0, rfl⟩)

/-- Upper bound $\tau \le \Phi_s(A)$ on the $\mathrm{ACI}(s)$ limit norm. -/
theorem aciLimitNorm_le_worstCaseArnoldiValue (A : Matrix I I ℝ) {s : ℕ} (hs : 1 ≤ s)
    (hsd : s < (minpoly ℝ A).natDegree) {v₀ : EuclideanSpace ℝ I}
    (hv₀_norm : ‖v₀‖ = 1)
    (hv₀_grade : s + 1 ≤ Module.End.krylovGrade
      (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) v₀) :
    aciLimitNorm A s v₀ ≤ worstCaseArnoldiValue A s :=
  csSup_le (Set.range_nonempty _) fun _ ⟨k, heq⟩ ↦
    heq ▸ (aci_monotone_interlace A hs hsd hv₀_norm hv₀_grade).2.2.1 k

/-- Convergence $\|\widetilde{w}_k\| \to \tau$ as $k \to \infty$. -/
theorem tendsto_norm_aciWTilde (A : Matrix I I ℝ) {s : ℕ} (hs : 1 ≤ s)
    (hsd : s < (minpoly ℝ A).natDegree) {v₀ : EuclideanSpace ℝ I}
    (hv₀_norm : ‖v₀‖ = 1)
    (hv₀_grade : s + 1 ≤ Module.End.krylovGrade
      (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) v₀) :
    Filter.Tendsto (fun k ↦ ‖aciWTilde A s v₀ k‖) Filter.atTop
      (𝓝 (aciLimitNorm A s v₀)) := by
  have hint := aci_monotone_interlace A hs hsd hv₀_norm hv₀_grade
  have hmono : Monotone (fun k ↦ ‖aciWTilde A s v₀ k‖) :=
    monotone_nat_of_le_succ fun k ↦ (hint.1 k).trans (hint.2.1 k)
  simpa [aciLimitNorm_def, iSup] using
    tendsto_atTop_ciSup hmono (bddAbove_range_norm_aciWTilde A hs hsd hv₀_norm hv₀_grade)

/-- Convergence $\|\widetilde{v}_{k+1}\| \to \tau$ as $k \to \infty$. -/
theorem tendsto_norm_aciVTilde_succ (A : Matrix I I ℝ) {s : ℕ} (hs : 1 ≤ s)
    (hsd : s < (minpoly ℝ A).natDegree) {v₀ : EuclideanSpace ℝ I}
    (hv₀_norm : ‖v₀‖ = 1)
    (hv₀_grade : s + 1 ≤ Module.End.krylovGrade
      (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) v₀) :
    Filter.Tendsto (fun k ↦ ‖aciVTilde A s v₀ (k + 1)‖) Filter.atTop
      (𝓝 (aciLimitNorm A s v₀)) := by
  have hint := aci_monotone_interlace A hs hsd hv₀_norm hv₀_grade
  have ht := tendsto_norm_aciWTilde A hs hsd hv₀_norm hv₀_grade
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le ht (ht.comp (Filter.tendsto_add_atTop_nat 1))
    hint.1 hint.2.1

/-- Asymptotic vanishing of consecutive $w$-differences: $\|w_{k+1} - w_k\| \to 0$. -/
theorem tendsto_norm_aciW_sub_succ (A : Matrix I I ℝ) {s : ℕ} (hs : 1 ≤ s)
    (hsd : s < (minpoly ℝ A).natDegree) {v₀ : EuclideanSpace ℝ I}
    (hv₀_norm : ‖v₀‖ = 1)
    (hv₀_grade : s + 1 ≤ Module.End.krylovGrade
      (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) v₀) :
    Filter.Tendsto (fun k ↦ ‖aciW A s v₀ (k + 1) - aciW A s v₀ k‖) Filter.atTop (𝓝 0) := by
  have hwd := aci_wellDefined A hs hsd hv₀_norm hv₀_grade
  have hτ_pos := aciLimitNorm_pos A hs hsd hv₀_norm hv₀_grade
  have hdiv := (tendsto_norm_aciVTilde_succ A hs hsd hv₀_norm hv₀_grade).div
    ((tendsto_norm_aciWTilde A hs hsd hv₀_norm hv₀_grade).comp (Filter.tendsto_add_atTop_nat 1))
    hτ_pos.ne'
  rw [div_self hτ_pos.ne'] at hdiv
  have heq : (fun k ↦ ‖aciW A s v₀ (k + 1) - aciW A s v₀ k‖ ^ 2) =
      (fun k ↦ 2 * (1 - ‖aciVTilde A s v₀ (k + 1)‖ / ‖aciWTilde A s v₀ (k + 1)‖)) := by
    ext k
    have h2 := half_step_properties Aᵀ s (aciW A s v₀ k) (hwd.2.1 k) (hwd.2.2.1 k)
    rw [Matrix.transpose_transpose] at h2; exact h2.2.2.2.2.2.2.2.2
  have hlim : Filter.Tendsto
      (fun k ↦ 2 * (1 - ‖aciVTilde A s v₀ (k + 1)‖ / ‖aciWTilde A s v₀ (k + 1)‖))
      Filter.atTop (𝓝 (2 * (1 - 1))) := (tendsto_const_nhds.sub hdiv).const_mul 2
  rw [sub_self, mul_zero, ← heq] at hlim
  simpa [Real.sqrt_sq (norm_nonneg _)] using hlim.sqrt

/-- Asymptotic vanishing of consecutive $v$-differences: $\|v_{k+1} - v_k\| \to 0$. -/
theorem tendsto_norm_aciV_sub_succ (A : Matrix I I ℝ) {s : ℕ} (hs : 1 ≤ s)
    (hsd : s < (minpoly ℝ A).natDegree) {v₀ : EuclideanSpace ℝ I}
    (hv₀_norm : ‖v₀‖ = 1)
    (hv₀_grade : s + 1 ≤ Module.End.krylovGrade
      (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) v₀) :
    Filter.Tendsto (fun k ↦ ‖aciV A s v₀ (k + 1) - aciV A s v₀ k‖) Filter.atTop (𝓝 0) := by
  have hinv := aciV_invariant A hv₀_norm hv₀_grade
  have hτ_pos := aciLimitNorm_pos A hs hsd hv₀_norm hv₀_grade
  have hdiv := (tendsto_norm_aciWTilde A hs hsd hv₀_norm hv₀_grade).div
    (tendsto_norm_aciVTilde_succ A hs hsd hv₀_norm hv₀_grade) hτ_pos.ne'
  rw [div_self hτ_pos.ne'] at hdiv
  have heq : (fun k ↦ ‖aciV A s v₀ (k + 1) - aciV A s v₀ k‖ ^ 2) =
      (fun k ↦ 2 * (1 - ‖aciWTilde A s v₀ k‖ / ‖aciVTilde A s v₀ (k + 1)‖)) := by
    ext k
    exact (half_step_properties A s (aciV A s v₀ k) (hinv k).1 (hinv k).2).2.2.2.2.2.2.2.2
  have hlim : Filter.Tendsto
      (fun k ↦ 2 * (1 - ‖aciWTilde A s v₀ k‖ / ‖aciVTilde A s v₀ (k + 1)‖))
      Filter.atTop (𝓝 (2 * (1 - 1))) := (tendsto_const_nhds.sub hdiv).const_mul 2
  rw [sub_self, mul_zero, ← heq] at hlim
  simpa [Real.sqrt_sq (norm_nonneg _)] using hlim.sqrt

end ACISequence

section ConjectureAndLimitSet

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Convergence of the $\mathrm{ACI}(s)$ sequence $\{v_k\}$ for a specific matrix $A$, restart
length $s$, and initial vector $v_0$. -/
def ACIConjectureFor (A : Matrix I I ℝ) (s : ℕ) (v₀ : EuclideanSpace ℝ I) : Prop :=
  ∃ v_star : EuclideanSpace ℝ I, Filter.Tendsto (aciV A s v₀) Filter.atTop (𝓝 v_star)

/-- Unfolding characterization of `ACIConjectureFor`. -/
@[simp, grind =] theorem aciConjectureFor_iff (A : Matrix I I ℝ) (s : ℕ)
    (v₀ : EuclideanSpace ℝ I) :
    ACIConjectureFor A s v₀ ↔
      ∃ v_star : EuclideanSpace ℝ I, Filter.Tendsto (aciV A s v₀) Filter.atTop (𝓝 v_star) := by
  rfl

/-- The general $\mathrm{ACI}(s)$ conjecture: for every real matrix $A$, every integer
$1 \le s < d(A)$, and every unit vector $v_0$ with $d(A, v_0) \ge s + 1$, the sequence $\{v_k\}$
generated by $\mathrm{ACI}(s)$ converges to a single limit vector. -/
def ACIConjecture : Prop :=
  ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (s : ℕ) (v₀ : EuclideanSpace ℝ (Fin n)),
    1 ≤ s → s < (minpoly ℝ A).natDegree → ‖v₀‖ = 1 →
    s + 1 ≤ Module.End.krylovGrade
      (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ (Fin n))) v₀ →
    ACIConjectureFor A s v₀

/-- Unfolding characterization of `ACIConjecture`. -/
@[simp, grind =] theorem aciConjecture_iff :
    ACIConjecture ↔
      ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (s : ℕ) (v₀ : EuclideanSpace ℝ (Fin n)),
        1 ≤ s → s < (minpoly ℝ A).natDegree → ‖v₀‖ = 1 →
        s + 1 ≤ Module.End.krylovGrade
          (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ (Fin n))) v₀ →
        ACIConjectureFor A s v₀ := by rfl

/-- The domain $\Sigma^A = \{v \in \mathbb{R}^I \mid \|v\| = 1 \text{ and } d(A, v) \ge s + 1\}$
of unit vectors with Krylov grade at least $s + 1$. -/
def aciDomain (A : Matrix I I ℝ) (s : ℕ) : Set (EuclideanSpace ℝ I) :=
  {v : EuclideanSpace ℝ I | ‖v‖ = 1 ∧
    s + 1 ≤ Module.End.krylovGrade
      (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) v}

/-- Definitional expansion of `aciDomain`. -/
theorem aciDomain_def (A : Matrix I I ℝ) (s : ℕ) :
    aciDomain A s = {v : EuclideanSpace ℝ I | ‖v‖ = 1 ∧
      s + 1 ≤ Module.End.krylovGrade
        (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) v} := by rfl

/-- Membership characterization for `aciDomain`. -/
@[simp, grind =] theorem mem_aciDomain_iff (A : Matrix I I ℝ) (s : ℕ)
    (v : EuclideanSpace ℝ I) :
    v ∈ aciDomain A s ↔ ‖v‖ = 1 ∧
      s + 1 ≤ Module.End.krylovGrade
        (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) v := by rfl

/-- The normalized $s$-step Arnoldi transformation $T_A(v) = (P_s(A; v)v) / \|P_s(A; v)v\|$. -/
noncomputable def arnoldiNormalizedMap (A : Matrix I I ℝ) (s : ℕ)
    (v : EuclideanSpace ℝ I) : EuclideanSpace ℝ I :=
  ‖A.arnoldiProj s v‖⁻¹ • A.arnoldiProj s v

/-- Definitional expansion of `arnoldiNormalizedMap`. -/
theorem arnoldiNormalizedMap_def (A : Matrix I I ℝ) (s : ℕ) (v : EuclideanSpace ℝ I) :
    arnoldiNormalizedMap A s v = ‖A.arnoldiProj s v‖⁻¹ • A.arnoldiProj s v := by rfl

private lemma continuousAt_arnoldiNormalizedMap_of_lt_krylovGrade (A : Matrix I I ℝ) (s : ℕ)
    {v : EuclideanSpace ℝ I}
    (hv : s < Module.End.krylovGrade
      (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) v) :
    ContinuousAt (arnoldiNormalizedMap A s) v := by
  have hproj_ne : A.arnoldiProj s v ≠ 0 := fun h0 ↦ by
    have := (A.arnoldiProj_eq_zero_iff s v).mp h0; omega
  have hcont_proj := continuousAt_arnoldiProj_of_lt_krylovGrade A s hv
  exact (hcont_proj.norm.inv₀ (norm_ne_zero_iff.mpr hproj_ne)).smul hcont_proj

/-- Continuity of $T_A$ on its domain $\Sigma^A$. -/
theorem continuousOn_arnoldiNormalizedMap (A : Matrix I I ℝ) (s : ℕ) :
    ContinuousOn (arnoldiNormalizedMap A s) (aciDomain A s) := fun _ hv ↦
  (continuousAt_arnoldiNormalizedMap_of_lt_krylovGrade A s
    (Nat.lt_of_succ_le hv.2)).continuousWithinAt

/-- Step recurrence $v_{k+1} = T_{A^T}(T_A(v_k))$ for the $\mathrm{ACI}(s)$ iteration. -/
theorem aciV_succ_eq (A : Matrix I I ℝ) (s : ℕ) (v₀ : EuclideanSpace ℝ I) (k : ℕ) :
    aciV A s v₀ (k + 1) =
      arnoldiNormalizedMap Aᵀ s (arnoldiNormalizedMap A s (aciV A s v₀ k)) := by rfl

/-- The set $\Sigma_*^A$ of accumulation (cluster) points of the $\mathrm{ACI}(s)$ sequence
$\{v_k\}$. -/
def aciLimitSet (A : Matrix I I ℝ) (s : ℕ) (v₀ : EuclideanSpace ℝ I) :
    Set (EuclideanSpace ℝ I) :=
  {v_star : EuclideanSpace ℝ I | MapClusterPt v_star Filter.atTop (aciV A s v₀)}

/-- Definitional expansion of `aciLimitSet`. -/
theorem aciLimitSet_def (A : Matrix I I ℝ) (s : ℕ) (v₀ : EuclideanSpace ℝ I) :
    aciLimitSet A s v₀ =
      {v_star : EuclideanSpace ℝ I | MapClusterPt v_star Filter.atTop (aciV A s v₀)} := by rfl

/-- Membership characterization for `aciLimitSet`. -/
@[simp, grind =] theorem mem_aciLimitSet_iff (A : Matrix I I ℝ) (s : ℕ)
    (v₀ v_star : EuclideanSpace ℝ I) :
    v_star ∈ aciLimitSet A s v₀ ↔ MapClusterPt v_star Filter.atTop (aciV A s v₀) := by rfl

private lemma mapClusterPt_of_tendsto_subseq {α : Type*} [TopologicalSpace α]
    {u : ℕ → α} {φ : ℕ → ℕ} {x : α} (hφ : StrictMono φ)
    (hlim : Filter.Tendsto (u ∘ φ) Filter.atTop (𝓝 x)) :
    MapClusterPt x Filter.atTop u :=
  mapClusterPt_def.mpr
    ((mapClusterPt_def.mp (mapClusterPt_comp.mp hlim.mapClusterPt)).mono
      (Filter.map_mono hφ.tendsto_atTop))

/-- The $\mathrm{ACI}(s)$ limit set $\Sigma_*^A$ is closed in $\mathbb{R}^I$. -/
theorem isClosed_aciLimitSet (A : Matrix I I ℝ) (s : ℕ) (v₀ : EuclideanSpace ℝ I) :
    IsClosed (aciLimitSet A s v₀) := by
  have heq : aciLimitSet A s v₀ =
      ⋂ S ∈ (Filter.atTop : Filter ℕ), closure (aciV A s v₀ '' S) := by
    ext x
    simp only [mem_aciLimitSet_iff, mapClusterPt_def, clusterPt_iff_nonempty,
      Set.mem_iInter, mem_closure_iff_nhds, Filter.mem_map]
    refine ⟨fun hx S hS V hV ↦ ?_, fun hx V hV U hU ↦ ?_⟩
    · obtain ⟨y, hyV, hyS⟩ := hx hV (Filter.mem_of_superset hS (Set.subset_preimage_image _ _))
      exact ⟨y, hyV, hyS⟩
    · obtain ⟨y, hyV, ⟨k, hk, rfl⟩⟩ := hx (aciV A s v₀ ⁻¹' U) hU V hV
      exact ⟨aciV A s v₀ k, hyV, hk⟩
  rw [heq]
  exact isClosed_biInter fun _ _ ↦ isClosed_closure

private lemma aciLimitSet_subset_sphere (A : Matrix I I ℝ) (s : ℕ)
    {v₀ : EuclideanSpace ℝ I} (hv₀_norm : ‖v₀‖ = 1)
    (hv₀_grade : s + 1 ≤ Module.End.krylovGrade
      (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) v₀) :
    aciLimitSet A s v₀ ⊆ Metric.sphere (0 : EuclideanSpace ℝ I) 1 := by
  have hinv := aciV_invariant A hv₀_norm hv₀_grade
  intro v_star hv_star
  rcases hv_star.tendsto_subseq with ⟨φ, -, hφ_lim⟩
  have hconst : Filter.Tendsto (fun i ↦ ‖aciV A s v₀ (φ i)‖) Filter.atTop (𝓝 1) := by
    simp only [fun i ↦ (hinv (φ i)).1, tendsto_const_nhds]
  simpa using tendsto_nhds_unique hφ_lim.norm hconst

end ConjectureAndLimitSet

section MetricHelpers

variable {I : Type*} [Fintype I]

private lemma exists_pos_sep_compact {K₁ K₂ : Set (EuclideanSpace ℝ I)}
    (hK₁_comp : IsCompact K₁) (hK₂_comp : IsCompact K₂)
    (hK₁_ne : K₁.Nonempty) (hK₂_ne : K₂.Nonempty) (hdisj : Disjoint K₁ K₂) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ Metric.thickening δ K₁, ∀ y ∈ Metric.thickening δ K₂, δ < dist x y := by
  have : CompactSpace K₁ := isCompact_iff_compactSpace.mp hK₁_comp
  have : CompactSpace K₂ := isCompact_iff_compactSpace.mp hK₂_comp
  have : Nonempty K₁ := hK₁_ne.to_subtype
  have : Nonempty K₂ := hK₂_ne.to_subtype
  have hcont : Continuous (fun p : K₁ × K₂ ↦ dist p.1.1 p.2.1) :=
    (continuous_subtype_val.comp continuous_fst).dist
      (continuous_subtype_val.comp continuous_snd)
  rcases isCompact_univ.exists_isMinOn Set.univ_nonempty hcont.continuousOn with
    ⟨⟨x₀, y₀⟩, -, hmin⟩
  have hd₀_pos : 0 < dist x₀.1 y₀.1 :=
    dist_pos.mpr fun h ↦ Set.disjoint_left.mp hdisj x₀.2 (h ▸ y₀.2)
  refine ⟨dist x₀.1 y₀.1 / 3, by linarith, fun x hx y hy ↦ ?_⟩
  rcases Metric.mem_thickening_iff.mp hx with ⟨z₁, hz₁, hxz₁⟩
  rcases Metric.mem_thickening_iff.mp hy with ⟨z₂, hz₂, hyz₂⟩
  have hle_d₀ : dist x₀.1 y₀.1 ≤ dist z₁ z₂ := hmin (a := (⟨z₁, hz₁⟩, ⟨z₂, hz₂⟩)) (Set.mem_univ _)
  have htri : dist z₁ z₂ ≤ dist z₁ x + dist x y + dist y z₂ := dist_triangle4 z₁ x y z₂
  rw [dist_comm z₁ x] at htri
  linarith

private lemma not_clusterPt_of_trapped {u : ℕ → EuclideanSpace ℝ I}
    {W₁ W₂ : Set (EuclideanSpace ℝ I)}
    {δ : ℝ} {N : ℕ} (hW₂_open : IsOpen W₂) (hsep : ∀ x ∈ W₁, ∀ y ∈ W₂, δ < dist x y)
    (h_in : ∀ k ≥ N, u k ∈ W₁ ∪ W₂) (hstep : ∀ k ≥ N, dist (u (k + 1)) (u k) < δ)
    (hN : u N ∈ W₁) {y : EuclideanSpace ℝ I} (hyW₂ : y ∈ W₂) :
    ¬ MapClusterPt y Filter.atTop u := by
  have hall : ∀ m : ℕ, u (N + m) ∈ W₁ := by
    intro m
    induction m with
    | zero => simpa using hN
    | succ m ih =>
      rcases h_in (N + m + 1) (by omega) with h1 | h2
      · simpa [Nat.add_assoc] using h1
      · exfalso
        have hlt := hstep (N + m) (by omega)
        rw [dist_comm] at hlt
        have hgt := hsep _ ih _ h2
        linarith
  intro hcl
  have hfreq : ∃ᶠ k in Filter.atTop, u k ∈ W₂ :=
    (Filter.HasBasis.mapClusterPt_iff_frequently (nhds_basis_opens y)).mp hcl W₂ ⟨hyW₂, hW₂_open⟩
  rcases (Filter.frequently_atTop.mp hfreq) N with ⟨k, hkN, hkW₂⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hkN
  have hgt := hsep _ (hall m) _ hkW₂
  rw [dist_self] at hgt
  have hδ_pos : 0 < δ := (dist_nonneg (x := u (N + 1)) (y := u N)).trans_lt (hstep N le_rfl)
  linarith

end MetricHelpers

section LimitSetTheorems

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The $\mathrm{ACI}(s)$ limit set $\Sigma_*^A$ is connected in $\mathbb{R}^I$. -/
theorem isConnected_aciLimitSet (A : Matrix I I ℝ) {s : ℕ} (hs : 1 ≤ s)
    (hsd : s < (minpoly ℝ A).natDegree) {v₀ : EuclideanSpace ℝ I}
    (hv₀_norm : ‖v₀‖ = 1)
    (hv₀_grade : s + 1 ≤ Module.End.krylovGrade
      (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) v₀) :
    IsConnected (aciLimitSet A s v₀) := by
  have hinv := aciV_invariant A hv₀_norm hv₀_grade
  have hsphere : ∀ k, aciV A s v₀ k ∈ Metric.sphere (0 : EuclideanSpace ℝ I) 1 := fun k ↦ by
    simp [(hinv k).1]
  refine ⟨?_, ?_⟩
  · rcases (isCompact_sphere (0 : EuclideanSpace ℝ I) 1).tendsto_subseq hsphere with
      ⟨v_star, -, φ, hφ_mono, hφ_lim⟩
    exact ⟨v_star, mapClusterPt_of_tendsto_subseq hφ_mono hφ_lim⟩
  · intro U V hU_open hV_open hsub ⟨u₁, hu₁_mem, hu₁_U⟩ ⟨u₂, hu₂_mem, hu₂_V⟩
    by_contra hUV_empty
    rw [Set.not_nonempty_iff_eq_empty] at hUV_empty
    let K₁ : Set (EuclideanSpace ℝ I) := aciLimitSet A s v₀ \ V
    let K₂ : Set (EuclideanSpace ℝ I) := aciLimitSet A s v₀ \ U
    have hK₁_comp : IsCompact K₁ :=
      (isCompact_sphere (0 : EuclideanSpace ℝ I) 1).of_isClosed_subset
        ((isClosed_aciLimitSet A s v₀).sdiff hV_open)
        (Set.sdiff_subset.trans (aciLimitSet_subset_sphere A s hv₀_norm hv₀_grade))
    have hK₂_comp : IsCompact K₂ :=
      (isCompact_sphere (0 : EuclideanSpace ℝ I) 1).of_isClosed_subset
        ((isClosed_aciLimitSet A s v₀).sdiff hU_open)
        (Set.sdiff_subset.trans (aciLimitSet_subset_sphere A s hv₀_norm hv₀_grade))
    have hu₁_K₁ : u₁ ∈ K₁ := ⟨hu₁_mem, fun hu₁_V ↦ by
      have : u₁ ∈ aciLimitSet A s v₀ ∩ (U ∩ V) := ⟨hu₁_mem, hu₁_U, hu₁_V⟩
      rw [hUV_empty] at this; exact this⟩
    have hu₂_K₂ : u₂ ∈ K₂ := ⟨hu₂_mem, fun hu₂_U ↦ by
      have : u₂ ∈ aciLimitSet A s v₀ ∩ (U ∩ V) := ⟨hu₂_mem, hu₂_U, hu₂_V⟩
      rw [hUV_empty] at this; exact this⟩
    have hdisj : Disjoint K₁ K₂ := Set.disjoint_left.mpr fun x hx₁ hx₂ ↦
      (hsub hx₁.1).elim hx₂.2 hx₁.2
    rcases exists_pos_sep_compact hK₁_comp hK₂_comp ⟨u₁, hu₁_K₁⟩ ⟨u₂, hu₂_K₂⟩ hdisj with
      ⟨δ, hδ_pos, hsep⟩
    let W₁ := Metric.thickening δ K₁
    let W₂ := Metric.thickening δ K₂
    have hK₁_W₁ : K₁ ⊆ W₁ := fun x hx ↦ Metric.mem_thickening_iff.mpr ⟨x, hx, by simp [hδ_pos]⟩
    have hK₂_W₂ : K₂ ⊆ W₂ := fun x hx ↦ Metric.mem_thickening_iff.mpr ⟨x, hx, by simp [hδ_pos]⟩
    have hsub_W : aciLimitSet A s v₀ ⊆ W₁ ∪ W₂ := by
      intro x hx
      by_cases hxV : x ∈ V
      · exact Or.inr (hK₂_W₂ ⟨hx, fun hxU ↦ by
          have : x ∈ aciLimitSet A s v₀ ∩ (U ∩ V) := ⟨hx, hxU, hxV⟩
          rw [hUV_empty] at this; exact this⟩)
      · exact Or.inl (hK₁_W₁ ⟨hx, hxV⟩)
    have hnot_freq : ¬ (∃ᶠ k in Filter.atTop,
        aciV A s v₀ k ∈ Metric.sphere (0 : EuclideanSpace ℝ I) 1 \ (W₁ ∪ W₂)) := by
      intro hfreq
      rcases ((isCompact_sphere (0 : EuclideanSpace ℝ I) 1).diff
        (Metric.isOpen_thickening.union Metric.isOpen_thickening)).tendsto_subseq' hfreq with
        ⟨v_star, hv_rem, φ, hφ_mono, hφ_lim⟩
      exact hv_rem.2 (hsub_W (mapClusterPt_of_tendsto_subseq hφ_mono hφ_lim))
    rw [Filter.not_frequently] at hnot_freq
    rcases Filter.eventually_atTop.mp hnot_freq with ⟨N₁, hN₁⟩
    rcases Metric.tendsto_atTop.mp (tendsto_norm_aciV_sub_succ A hs hsd hv₀_norm hv₀_grade)
      δ hδ_pos with ⟨N₂, hN₂⟩
    let N := max N₁ N₂
    have h_in_W : ∀ k ≥ N, aciV A s v₀ k ∈ W₁ ∪ W₂ := fun k hk ↦ by
      by_contra hnotW; exact hN₁ k (le_trans (le_max_left _ _) hk) ⟨hsphere k, hnotW⟩
    have hstep_small : ∀ k ≥ N, dist (aciV A s v₀ (k + 1)) (aciV A s v₀ k) < δ := fun k hk ↦ by
      have h := hN₂ k (le_trans (le_max_right _ _) hk)
      simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _), dist_eq_norm] using h
    rcases h_in_W N le_rfl with hN_W₁ | hN_W₂
    · exact not_clusterPt_of_trapped Metric.isOpen_thickening hsep h_in_W hstep_small hN_W₁
        (hK₂_W₂ hu₂_K₂) hu₂_mem
    · exact not_clusterPt_of_trapped Metric.isOpen_thickening
        (fun x hx y hy ↦ by rw [dist_comm]; exact hsep y hy x hx)
        (fun k hk ↦ (h_in_W k hk).symm) hstep_small hN_W₂ (hK₁_W₁ hu₁_K₁) hu₁_mem

/-- Every accumulation point $v_* \in \Sigma_*^A$ belongs to $\Sigma^A$. -/
theorem aciLimitSet_subset_aciDomain (A : Matrix I I ℝ) {s : ℕ} (hs : 1 ≤ s)
    (hsd : s < (minpoly ℝ A).natDegree) {v₀ : EuclideanSpace ℝ I}
    (hv₀_norm : ‖v₀‖ = 1)
    (hv₀_grade : s + 1 ≤ Module.End.krylovGrade
      (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) v₀) :
    aciLimitSet A s v₀ ⊆ aciDomain A s := by
  intro v_star hv_star
  refine ⟨by simpa using aciLimitSet_subset_sphere A s hv₀_norm hv₀_grade hv_star, ?_⟩
  rcases hv_star.tendsto_subseq with ⟨φ, hφ_mono, hφ_lim⟩
  have heq_τ : ‖A.arnoldiProj s v_star‖ = aciLimitNorm A s v₀ :=
    tendsto_nhds_unique ((continuous_norm_arnoldiProj A s).continuousAt.tendsto.comp hφ_lim)
      ((tendsto_norm_aciWTilde A hs hsd hv₀_norm hv₀_grade).comp hφ_mono.tendsto_atTop)
  have hne : A.arnoldiProj s v_star ≠ 0 := norm_pos_iff.mp
    (heq_τ ▸ aciLimitNorm_pos A hs hsd hv₀_norm hv₀_grade)
  by_contra hlt
  push Not at hlt
  exact hne ((A.arnoldiProj_eq_zero_iff s v_star).mpr (Nat.le_of_lt_succ hlt))

/-- Fixed-point invariance on the limit set: every $v_* \in \Sigma_*^A$ satisfies
$T_{A^T}(T_A(v_*)) = v_*$. -/
theorem arnoldiNormalizedMap_comp_eq_self_of_mem_aciLimitSet (A : Matrix I I ℝ) {s : ℕ}
    (hs : 1 ≤ s) (hsd : s < (minpoly ℝ A).natDegree) {v₀ : EuclideanSpace ℝ I}
    (hv₀_norm : ‖v₀‖ = 1)
    (hv₀_grade : s + 1 ≤ Module.End.krylovGrade
      (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ I)) v₀)
    {v_star : EuclideanSpace ℝ I} (hv_star : v_star ∈ aciLimitSet A s v₀) :
    arnoldiNormalizedMap Aᵀ s (arnoldiNormalizedMap A s v_star) = v_star := by
  rcases hv_star.tendsto_subseq with ⟨φ, hφ_mono, hφ_lim⟩
  have hv_dom : v_star ∈ aciDomain A s :=
    aciLimitSet_subset_aciDomain A hs hsd hv₀_norm hv₀_grade hv_star
  have hTA_cont := continuousAt_arnoldiNormalizedMap_of_lt_krylovGrade A s
    (Nat.lt_of_succ_le hv_dom.2)
  have h1 := half_step_properties A s v_star hv_dom.1 hv_dom.2
  have hTAT_cont := continuousAt_arnoldiNormalizedMap_of_lt_krylovGrade Aᵀ s
    (Nat.lt_of_succ_le h1.2.2.1)
  have hcomp_lim : Filter.Tendsto (fun i ↦ aciV A s v₀ (φ i + 1)) Filter.atTop
      (𝓝 (arnoldiNormalizedMap Aᵀ s (arnoldiNormalizedMap A s v_star))) := by
    have hcomp : Filter.Tendsto
        (fun i ↦ arnoldiNormalizedMap Aᵀ s (arnoldiNormalizedMap A s (aciV A s v₀ (φ i))))
        Filter.atTop (𝓝 (arnoldiNormalizedMap Aᵀ s (arnoldiNormalizedMap A s v_star))) :=
      hTAT_cont.tendsto.comp (hTA_cont.tendsto.comp hφ_lim)
    simpa only [aciV_succ_eq] using hcomp
  have hsub_zero : Filter.Tendsto (fun i ↦ aciV A s v₀ (φ i + 1) - aciV A s v₀ (φ i))
      Filter.atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact (tendsto_norm_aciV_sub_succ A hs hsd hv₀_norm hv₀_grade).comp hφ_mono.tendsto_atTop
  have hsucc_lim : Filter.Tendsto (fun i ↦ aciV A s v₀ (φ i + 1)) Filter.atTop (𝓝 v_star) := by
    simpa using hsub_zero.add hφ_lim
  exact tendsto_nhds_unique hcomp_lim hsucc_lim

end LimitSetTheorems

end Papers.arxiv_2209_14579
