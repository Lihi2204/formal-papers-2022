module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandru Doicu, Lei Zhao, Adrian Doicu, "A
   numerical analysis of planar central and balanced configurations in the (n+1)-body problem
   with a small mass", arXiv:2207.04413 (v1), https://arxiv.org/abs/2207.04413. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_04413.Hessian

import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Analytic.Inverse

/-!
# Analytic Continuation from the Restricted $(n+1)$-Body Problem

Formalization of Section 3 of `arXiv:2207.04413v1`: $(n+1)$-body embeddings with a small or zero
$(n+1)$-th mass, decomposition of the normalized relative equilibrium system and potential,
zero-mass identities, real-analytic continuation of non-degenerate normalized balanced and central
configurations (`prop4_analyticContinuation`), local uniqueness on the full space / rotational
slice (`prop4_analyticContinuation_unique`), and `Algorithm 2` box
bounds and batch continuation.

## Main declarations

- **$(n+1)$-body embeddings**: `appendMass`, `appendConfig`, `appendConfigCLM`,
  `appendPotential`, `newtonianPotential_append`, `extPrimary`, `extLast`,
  `relEqVec_append_castSucc`, `relEqVec_append_last`, `extPrimary_zero_mass`,
  `extLast_zero_mass`, `analyticAt_appendPotential`, `analyticAt_extPrimary`,
  `analyticAt_extLast`.
- **Automatic normalization & continuation (`Proposition 4`)**:
  `isNormalizedBalancedConfig_append_of_relEq_eq_zero`,
  `prop4_analyticContinuation_unique`, `prop4_analyticContinuation`.
- **Continuation algorithm (`Algorithm 2`)**: `restrictedCoordBoundX`,
  `restrictedCoordBoundY`, `relBoxNeighborhood`, `absBoxNeighborhood`, `alg1_solution_count`,
  `alg1_batch_continuation`, `alg1_mem_absBoxNeighborhood_eventually`,
  `alg1_mem_relBoxNeighborhood_eventually`, `alg1_tendsto_zero`.

## Source correspondence

From `AlgorithmNmasZeroFinal.tex` (Section 3):
- Eqs. (3.2)–(3.11): `appendMass`, `appendConfig`, `appendPotential`, `newtonianPotential_append`,
  `extPrimary`, `extLast`, `relEqVec_append_castSucc`, `relEqVec_append_last`,
  `extPrimary_zero_mass`, `extLast_zero_mass`.
- `Proposition 4` (compiled counter Proposition 6): `prop4_analyticContinuation`,
  `prop4_analyticContinuation_unique`.
- `Algorithm 2` (lines 788–816): `restrictedCoordBoundX`, `restrictedCoordBoundY`,
  `relBoxNeighborhood`, `absBoxNeighborhood`, `alg1_batch_continuation`,
  `alg1_mem_absBoxNeighborhood_eventually`, `alg1_mem_relBoxNeighborhood_eventually`,
  `alg1_tendsto_zero`.

## Formalization Notes

Step 3 of `Algorithm 2` defines the coordinate box $B_\delta(q_0^{(k,l)})$ using
relative tolerances $|x_i - x_{0i}| \le \delta |x_{0i}|$, $|y_i - y_{0i}| \le \delta |y_{0i}|$
(`relBoxNeighborhood`), which shrinks to $\{0\}$ along any coordinate where $q_{0i}$ lies on a
coordinate axis; `absBoxNeighborhood` formalizes the repaired absolute coordinate box (while
`alg1_mem_relBoxNeighborhood_eventually` verifies the relative box when all initial coordinates
are nonzero). Proof-step discrepancies in `Proposition 4` (holding $\lambda = U_n$ fixed during
renormalization, zero-mass scaling in Eq. (3.16), and mass weights in Eqs. (3.18)–(3.19)) are
avoided by normalizing via Euler homogeneity and applying the analytic implicit function theorem
directly; explicit counterexamples appear in `ErrataCounterexamples.lean` and
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2207_04413

open Filter
open scoped InnerProductSpace RealInnerProductSpace Matrix Topology

/-! ### $(n+1)$-body embeddings and relative equilibrium decomposition -/

section AppendEmbeddings

/-- Mass vector $(m_1, \dots, m_n, m_{n+1})$ appending `mNext` to `m`. -/
def appendMass {n : ℕ} (m : Fin n → ℝ) (mNext : ℝ) : Fin (n + 1) → ℝ :=
  Fin.snoc m mNext

lemma appendMass_def {n : ℕ} (m : Fin n → ℝ) (mNext : ℝ) :
    appendMass m mNext = Fin.snoc m mNext := by rfl

@[simp, grind =] lemma appendMass_castSucc {n : ℕ} (m : Fin n → ℝ) (mNext : ℝ) (i : Fin n) :
    appendMass m mNext i.castSucc = m i := by simp [appendMass_def]

@[simp, grind =] lemma appendMass_last {n : ℕ} (m : Fin n → ℝ) (mNext : ℝ) :
    appendMass m mNext (Fin.last n) = mNext := by simp [appendMass_def]

lemma appendMass_pos_iff {n : ℕ} {m : Fin n → ℝ} {mNext : ℝ} :
    (∀ k, 0 < appendMass m mNext k) ↔ (∀ i, 0 < m i) ∧ 0 < mNext := by
  rw [Fin.forall_fin_succ']
  simp

@[simp, grind =] lemma totalMass_appendMass {n : ℕ} (m : Fin n → ℝ) (mNext : ℝ) :
    Dynamics.totalMass (appendMass m mNext) = Dynamics.totalMass m + mNext := by
  simp [Dynamics.totalMass_def, Fin.sum_univ_castSucc]

/-- Configuration $(q_1, \dots, q_n, q_{n+1})$ appending `qNext` to `q`. -/
def appendConfig {n : ℕ} (q : PlanarConfig n) (qNext : PlanarVec) : PlanarConfig (n + 1) :=
  Fin.snoc q qNext

lemma appendConfig_def {n : ℕ} (q : PlanarConfig n) (qNext : PlanarVec) :
    appendConfig q qNext = Fin.snoc q qNext := by rfl

@[simp, grind =] lemma appendConfig_castSucc {n : ℕ} (q : PlanarConfig n) (qNext : PlanarVec)
    (i : Fin n) : appendConfig q qNext i.castSucc = q i := by simp [appendConfig_def]

@[simp, grind =] lemma appendConfig_last {n : ℕ} (q : PlanarConfig n) (qNext : PlanarVec) :
    appendConfig q qNext (Fin.last n) = qNext := by simp [appendConfig_def]

/-- Continuous linear map `(q, qNext) ↦ appendConfig q qNext`. -/
noncomputable def appendConfigCLM (n : ℕ) :
    PlanarConfig n × PlanarVec →L[ℝ] PlanarConfig (n + 1) :=
  ContinuousLinearMap.pi fun k ↦ k.lastCases
    (ContinuousLinearMap.snd ℝ (PlanarConfig n) PlanarVec)
    (fun i ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ PlanarVec) i).comp
      (ContinuousLinearMap.fst ℝ (PlanarConfig n) PlanarVec))

@[simp, grind =] lemma appendConfigCLM_apply {n : ℕ} (p : PlanarConfig n × PlanarVec) :
    appendConfigCLM n p = appendConfig p.1 p.2 := by
  ext k c
  cases k using Fin.lastCases with
  | last => simp [appendConfigCLM]
  | cast i => simp [appendConfigCLM]

lemma isCollisionFree_appendConfig_iff {n : ℕ} {q : PlanarConfig n} {qNext : PlanarVec} :
    Dynamics.IsCollisionFree (appendConfig q qNext) ↔
      Dynamics.IsCollisionFree q ∧ ∀ j, q j ≠ qNext := by
  simp only [Dynamics.isCollisionFree_iff, Fin.forall_fin_succ', appendConfig_castSucc,
    appendConfig_last]
  constructor
  · rintro ⟨h1, _⟩
    exact ⟨fun i j hij ↦ (h1 i).1 j ((Fin.castSucc_injective n).ne hij),
      fun j ↦ (h1 j).2 (Fin.castSucc_lt_last j).ne⟩
  · rintro ⟨hq, hsep⟩
    refine ⟨fun i ↦ ⟨fun j hij ↦ hq i j ((Fin.castSucc_injective n).ne_iff.mp hij),
      fun _ ↦ hsep i⟩, fun j _ ↦ (hsep j).symm, fun h ↦ absurd rfl h⟩

/-- Potential $U_{n+1}(m, m_{n+1}, q, q_{n+1}) =
U_n(m, q) + m_{n+1} \sum_j m_j / \|q_{n+1} - q_j\|$. -/
noncomputable def appendPotential {n : ℕ} (m : Fin n → ℝ) (mNext : ℝ) (q : PlanarConfig n)
    (qNext : PlanarVec) : ℝ :=
  Dynamics.newtonianPotential m q + mNext * ∑ j : Fin n, m j / ‖qNext - q j‖

lemma appendPotential_def {n : ℕ} (m : Fin n → ℝ) (mNext : ℝ) (q : PlanarConfig n)
    (qNext : PlanarVec) :
    appendPotential m mNext q qNext =
      Dynamics.newtonianPotential m q + mNext * ∑ j : Fin n, m j / ‖qNext - q j‖ := by rfl

@[simp, grind =] lemma appendPotential_zero_mass {n : ℕ} (m : Fin n → ℝ) (q : PlanarConfig n)
    (qNext : PlanarVec) :
    appendPotential m 0 q qNext = Dynamics.newtonianPotential m q := by
  simp [appendPotential_def]

/-- Exact potential decomposition $U_{n+1}(m, m_{n+1}, q, q_{n+1})$ for $(n+1)$ bodies. -/
theorem newtonianPotential_append {n : ℕ} (m : Fin n → ℝ) (mNext : ℝ) (q : PlanarConfig n)
    (qNext : PlanarVec) :
    Dynamics.newtonianPotential (appendMass m mNext) (appendConfig q qNext) =
      appendPotential m mNext q qNext := by
  let f : Fin (n + 1) → Fin (n + 1) → ℝ := fun i j ↦
    if i < j then
      appendMass m mNext i * appendMass m mNext j /
        ‖appendConfig q qNext i - appendConfig q qNext j‖
    else 0
  have hsum : Dynamics.newtonianPotential (appendMass m mNext) (appendConfig q qNext) =
      ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), f i j := by
    rw [Dynamics.newtonianPotential_def, Finset.sum_filter, Fintype.sum_prod_type]
  rw [hsum, Fin.sum_univ_castSucc]
  have hlast : ∑ j : Fin (n + 1), f (Fin.last n) j = 0 :=
    Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr (Fin.le_last j))
  rw [hlast, add_zero]
  simp_rw [Fin.sum_univ_castSucc (n := n)]
  rw [Finset.sum_add_distrib, appendPotential_def, Dynamics.newtonianPotential_def,
    Finset.sum_filter, Fintype.sum_prod_type, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp [f, Fin.castSucc_lt_castSucc_iff]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [f, Fin.castSucc_lt_last, ↓reduceIte, appendMass_castSucc, appendMass_last,
      appendConfig_castSucc, appendConfig_last, norm_sub_rev (q i) qNext]
    ring

/-- First $n$ components $\mathbf{f}_1^{(n+1)}, \dots, \mathbf{f}_n^{(n+1)}$ of the $(n+1)$-body
relative equilibrium map as a function of `(mNext, (q, qNext))`. -/
noncomputable def extPrimary {n : ℕ} (S : Matrix (Fin 2) (Fin 2) ℝ) (m : Fin n → ℝ)
    (p : ℝ × (PlanarConfig n × PlanarVec)) : PlanarConfig n :=
  fun i ↦
    (p.1 / ‖p.2.2 - p.2.1 i‖ ^ 3) • (p.2.2 - p.2.1 i) +
      (∑ j ∈ Finset.univ.erase i, (m j / ‖p.2.1 j - p.2.1 i‖ ^ 3) • (p.2.1 j - p.2.1 i)) +
      appendPotential m p.1 p.2.1 p.2.2 • S.toEuclideanLin (p.2.1 i)

/-- Last component $\mathbf{f}_{n+1}^{(n+1)}$ of the $(n+1)$-body relative equilibrium map as a
function of `(mNext, (q, qNext))`. -/
noncomputable def extLast {n : ℕ} (S : Matrix (Fin 2) (Fin 2) ℝ) (m : Fin n → ℝ)
    (p : ℝ × (PlanarConfig n × PlanarVec)) : PlanarVec :=
  (∑ j : Fin n, (m j / ‖p.2.1 j - p.2.2‖ ^ 3) • (p.2.1 j - p.2.2)) +
    appendPotential m p.1 p.2.1 p.2.2 • S.toEuclideanLin p.2.2

lemma extPrimary_def {n : ℕ} (S : Matrix (Fin 2) (Fin 2) ℝ) (m : Fin n → ℝ)
    (p : ℝ × (PlanarConfig n × PlanarVec)) :
    extPrimary S m p = fun i ↦
      (p.1 / ‖p.2.2 - p.2.1 i‖ ^ 3) • (p.2.2 - p.2.1 i) +
        (∑ j ∈ Finset.univ.erase i, (m j / ‖p.2.1 j - p.2.1 i‖ ^ 3) • (p.2.1 j - p.2.1 i)) +
        appendPotential m p.1 p.2.1 p.2.2 • S.toEuclideanLin (p.2.1 i) := by rfl

lemma extLast_def {n : ℕ} (S : Matrix (Fin 2) (Fin 2) ℝ) (m : Fin n → ℝ)
    (p : ℝ × (PlanarConfig n × PlanarVec)) :
    extLast S m p =
      (∑ j : Fin n, (m j / ‖p.2.1 j - p.2.2‖ ^ 3) • (p.2.1 j - p.2.2)) +
        appendPotential m p.1 p.2.1 p.2.2 • S.toEuclideanLin p.2.2 := by rfl

/-- Matching the first $n$ components of `relEqVec` on `(appendMass m mNext, appendConfig q qNext)`
with `extPrimary`. -/
theorem relEqVec_append_castSucc {n : ℕ} (S : Matrix (Fin 2) (Fin 2) ℝ) (m : Fin n → ℝ)
    (mNext : ℝ) (q : PlanarConfig n) (qNext : PlanarVec) (i : Fin n) :
    relEqVec S (appendMass m mNext) (appendConfig q qNext) i.castSucc =
      extPrimary S m (mNext, (q, qNext)) i := by
  classical
  rw [relEqVec_def, extPrimary_def, newtonianPotential_append, appendConfig_castSucc]
  congr 1
  rw [← Finset.filter_ne' Finset.univ i.castSucc, Finset.sum_filter, Fin.sum_univ_castSucc]
  simp only [(Fin.castSucc_ne_last i).symm, ne_eq, not_false_eq_true, ↓reduceIte,
    appendMass_last, appendConfig_last, appendMass_castSucc, appendConfig_castSucc]
  rw [add_comm]
  congr 1
  rw [← Finset.filter_ne' Finset.univ i, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : j = i
  · simp [hj]
  · have hjc : j.castSucc ≠ i.castSucc := (Fin.castSucc_injective n).ne hj
    simp [hj, hjc]

/-- Matching the $(n+1)$-th component of `relEqVec` on `(appendMass m mNext, appendConfig q qNext)`
with `extLast`. -/
theorem relEqVec_append_last {n : ℕ} (S : Matrix (Fin 2) (Fin 2) ℝ) (m : Fin n → ℝ)
    (mNext : ℝ) (q : PlanarConfig n) (qNext : PlanarVec) :
    relEqVec S (appendMass m mNext) (appendConfig q qNext) (Fin.last n) =
      extLast S m (mNext, (q, qNext)) := by
  classical
  rw [relEqVec_def, extLast_def, newtonianPotential_append, appendConfig_last]
  congr 1
  rw [← Finset.filter_ne' Finset.univ (Fin.last n), Finset.sum_filter, Fin.sum_univ_castSucc]
  simp only [ne_eq, not_true_eq_false, ↓reduceIte, add_zero]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [(Fin.castSucc_ne_last j)]

/-- Characterization of all $(n+1)$-body relative equilibrium equations vanishing at an appended
configuration in terms of `extPrimary` and `extLast`. -/
theorem relEqVec_append_eq_zero_iff {n : ℕ} (S : Matrix (Fin 2) (Fin 2) ℝ) (m : Fin n → ℝ)
    (mNext : ℝ) (q : PlanarConfig n) (qNext : PlanarVec) :
    (∀ k : Fin (n + 1), relEqVec S (appendMass m mNext) (appendConfig q qNext) k = 0) ↔
      extPrimary S m (mNext, (q, qNext)) = 0 ∧ extLast S m (mNext, (q, qNext)) = 0 := by
  rw [Fin.forall_fin_succ']
  simp_rw [relEqVec_append_castSucc, relEqVec_append_last, funext_iff, Pi.zero_apply]

/-- Zero-mass reduction of the primary relative equilibrium equations to `relEqMap`. -/
@[simp, grind =] theorem extPrimary_zero_mass {n : ℕ} (S : Matrix (Fin 2) (Fin 2) ℝ)
    (m : Fin n → ℝ) (q : PlanarConfig n) (qNext : PlanarVec) :
    extPrimary S m (0, (q, qNext)) = relEqMap S m q := by
  ext i c
  simp [extPrimary_def, relEqMap_apply, relEqVec_def]

/-- Zero-mass reduction of the $(n+1)$-th relative equilibrium equation to `restrictedGrad`. -/
@[simp, grind =] theorem extLast_zero_mass {n : ℕ} (S : Matrix (Fin 2) (Fin 2) ℝ)
    (m : Fin n → ℝ) (q : PlanarConfig n) (qNext : PlanarVec) :
    extLast S m (0, (q, qNext)) = restrictedGrad S m q qNext := by
  simp [extLast_def, restrictedGrad_def]

/-! #### Joint real-analyticity in `(mNext, (q, qNext))` -/

private lemma analyticAt_diff_pos {n : ℕ} (j : Fin n)
    (p₀ : ℝ × (PlanarConfig n × PlanarVec)) :
    AnalyticAt ℝ (fun p : ℝ × (PlanarConfig n × PlanarVec) ↦ p.2.2 - p.2.1 j) p₀ :=
  ((ContinuousLinearMap.snd ℝ (PlanarConfig n) PlanarVec).comp
    (ContinuousLinearMap.snd ℝ ℝ (PlanarConfig n × PlanarVec)) -
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ PlanarVec) j).comp
      (ContinuousLinearMap.fst ℝ (PlanarConfig n) PlanarVec)).comp
      (ContinuousLinearMap.snd ℝ ℝ (PlanarConfig n × PlanarVec))).analyticAt p₀

private lemma analyticAt_diff_pair {n : ℕ} (i j : Fin n)
    (p₀ : ℝ × (PlanarConfig n × PlanarVec)) :
    AnalyticAt ℝ (fun p : ℝ × (PlanarConfig n × PlanarVec) ↦ p.2.1 j - p.2.1 i) p₀ :=
  (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ PlanarVec) j -
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ PlanarVec) i).comp
      (ContinuousLinearMap.fst ℝ (PlanarConfig n) PlanarVec)).comp
    (ContinuousLinearMap.snd ℝ ℝ (PlanarConfig n × PlanarVec))).analyticAt p₀

/-- Joint real-analyticity of `appendPotential` at `(mNext₀, (q₀, q₀Next))`. -/
theorem analyticAt_appendPotential {n : ℕ} (m : Fin n → ℝ) (mNext₀ : ℝ)
    {q₀ : PlanarConfig n} (hq₀ : Dynamics.IsCollisionFree q₀) {q₀Next : PlanarVec}
    (hsep : ∀ j, q₀ j ≠ q₀Next) :
    AnalyticAt ℝ (fun p : ℝ × (PlanarConfig n × PlanarVec) ↦ appendPotential m p.1 p.2.1 p.2.2)
      (mNext₀, (q₀, q₀Next)) := by
  have hfun : (fun p : ℝ × (PlanarConfig n × PlanarVec) ↦ appendPotential m p.1 p.2.1 p.2.2) =
      fun p ↦ Dynamics.newtonianPotential m p.2.1 +
        p.1 * ∑ j : Fin n, m j * ‖p.2.2 - p.2.1 j‖⁻¹ := by
    funext p
    simp only [appendPotential_def, div_eq_mul_inv]
  rw [hfun]
  have hU : AnalyticAt ℝ (fun p : ℝ × (PlanarConfig n × PlanarVec) ↦
      Dynamics.newtonianPotential m p.2.1) (mNext₀, (q₀, q₀Next)) :=
    (analyticAt_newtonianPotential m hq₀).comp_of_eq (analyticAt_fst.comp analyticAt_snd) rfl
  refine hU.add (analyticAt_fst.mul (Finset.analyticAt_fun_sum _ fun j _ ↦ ?_))
  have hne : q₀Next - q₀ j ≠ 0 := sub_ne_zero.mpr (hsep j).symm
  exact analyticAt_const.mul
    ((analyticAt_inv_norm hne).comp_of_eq (analyticAt_diff_pos j (mNext₀, (q₀, q₀Next))) rfl)

/-- Joint real-analyticity of `extPrimary S m` at `(mNext₀, (q₀, q₀Next))`. -/
theorem analyticAt_extPrimary {n : ℕ} (S : Matrix (Fin 2) (Fin 2) ℝ) (m : Fin n → ℝ)
    (mNext₀ : ℝ) {q₀ : PlanarConfig n} (hq₀ : Dynamics.IsCollisionFree q₀)
    {q₀Next : PlanarVec} (hsep : ∀ j, q₀ j ≠ q₀Next) :
    AnalyticAt ℝ (extPrimary S m) (mNext₀, (q₀, q₀Next)) := by
  have hfun : extPrimary S m = fun p : ℝ × (PlanarConfig n × PlanarVec) ↦ fun i ↦
      p.1 • ((‖p.2.2 - p.2.1 i‖ ^ 3)⁻¹ • (p.2.2 - p.2.1 i)) +
        (∑ j ∈ Finset.univ.erase i,
          m j • ((‖p.2.1 j - p.2.1 i‖ ^ 3)⁻¹ • (p.2.1 j - p.2.1 i))) +
        appendPotential m p.1 p.2.1 p.2.2 • S.toEuclideanLin (p.2.1 i) := by
    funext p i
    simp only [extPrimary_def, div_eq_mul_inv, smul_smul]
  rw [hfun]
  refine AnalyticAt.pi fun i ↦ (AnalyticAt.add ?_ ?_).add ?_
  · have hne : q₀Next - q₀ i ≠ 0 := sub_ne_zero.mpr (hsep i).symm
    exact analyticAt_fst.smul ((analyticAt_inv_cube_smul hne).comp_of_eq
      (analyticAt_diff_pos i (mNext₀, (q₀, q₀Next))) rfl)
  · refine Finset.analyticAt_fun_sum _ fun j hj ↦ ?_
    have hne : q₀ j - q₀ i ≠ 0 := hq₀.sub_ne_zero (Finset.ne_of_mem_erase hj)
    exact ((analyticAt_inv_cube_smul hne).comp_of_eq
      (analyticAt_diff_pair i j (mNext₀, (q₀, q₀Next))) rfl).const_smul (c := m j)
  · have hS_an : AnalyticAt ℝ (fun p : ℝ × (PlanarConfig n × PlanarVec) ↦
        S.toEuclideanLin (p.2.1 i)) (mNext₀, (q₀, q₀Next)) :=
      (((LinearMap.toContinuousLinearMap S.toEuclideanLin).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ PlanarVec) i)).comp
        ((ContinuousLinearMap.fst ℝ (PlanarConfig n) PlanarVec).comp
          (ContinuousLinearMap.snd ℝ ℝ (PlanarConfig n × PlanarVec)))).analyticAt _
    exact (analyticAt_appendPotential m mNext₀ hq₀ hsep).smul hS_an

/-- Joint real-analyticity of `extLast S m` at `(mNext₀, (q₀, q₀Next))`. -/
theorem analyticAt_extLast {n : ℕ} (S : Matrix (Fin 2) (Fin 2) ℝ) (m : Fin n → ℝ)
    (mNext₀ : ℝ) {q₀ : PlanarConfig n} (hq₀ : Dynamics.IsCollisionFree q₀)
    {q₀Next : PlanarVec} (hsep : ∀ j, q₀ j ≠ q₀Next) :
    AnalyticAt ℝ (extLast S m) (mNext₀, (q₀, q₀Next)) := by
  have hfun : extLast S m = fun p : ℝ × (PlanarConfig n × PlanarVec) ↦
      (∑ j : Fin n, m j • ((‖p.2.1 j - p.2.2‖ ^ 3)⁻¹ • (p.2.1 j - p.2.2))) +
        appendPotential m p.1 p.2.1 p.2.2 • S.toEuclideanLin p.2.2 := by
    funext p
    simp only [extLast_def, div_eq_mul_inv, smul_smul]
  rw [hfun]
  refine AnalyticAt.add (Finset.analyticAt_fun_sum _ fun j _ ↦ ?_) ?_
  · have hne : q₀ j - q₀Next ≠ 0 := sub_ne_zero.mpr (hsep j)
    have hdiff : AnalyticAt ℝ (fun p : ℝ × (PlanarConfig n × PlanarVec) ↦ p.2.1 j - p.2.2)
        (mNext₀, (q₀, q₀Next)) :=
      (analyticAt_diff_pos j (mNext₀, (q₀, q₀Next))).neg.congr
        (.of_forall fun p ↦ by simp only [Pi.neg_apply, neg_sub])
    exact ((analyticAt_inv_cube_smul hne).comp_of_eq hdiff rfl).const_smul (c := m j)
  · have hS_an : AnalyticAt ℝ (fun p : ℝ × (PlanarConfig n × PlanarVec) ↦
        S.toEuclideanLin p.2.2) (mNext₀, (q₀, q₀Next)) :=
      (((LinearMap.toContinuousLinearMap S.toEuclideanLin).comp
        (ContinuousLinearMap.snd ℝ (PlanarConfig n) PlanarVec)).comp
        (ContinuousLinearMap.snd ℝ ℝ (PlanarConfig n × PlanarVec))).analyticAt _
    exact (analyticAt_appendPotential m mNext₀ hq₀ hsep).smul hS_an

end AppendEmbeddings

/-! ### Normalization bridge and analytic continuation (`Proposition 4`) -/

section Proposition4

/-- Lower-triangular block invertibility `(u, v) ↦ (A u, C u + B v)`. -/
private lemma isInvertible_lowerTriangular {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {L : E₁ × E₂ →L[ℝ] E₁ × E₂} {A : E₁ →L[ℝ] E₁} {B : E₂ →L[ℝ] E₂} {C : E₁ →L[ℝ] E₂}
    (hL : ∀ u v, L (u, v) = (A u, C u + B v)) (hA : A.IsInvertible) (hB : B.IsInvertible) :
    L.IsInvertible := by
  let G₁ : E₁ × E₂ →L[ℝ] E₁ := A.inverse.comp (ContinuousLinearMap.fst ℝ E₁ E₂)
  let G₂ : E₁ × E₂ →L[ℝ] E₂ :=
    B.inverse.comp (ContinuousLinearMap.snd ℝ E₁ E₂ - C.comp G₁)
  refine ContinuousLinearMap.IsInvertible.of_inverse (f := L) (g := G₁.prod G₂) ?_ ?_
  · apply ContinuousLinearMap.ext; rintro ⟨y₁, y₂⟩
    simp [G₁, G₂, hL, hA, hB]
  · apply ContinuousLinearMap.ext; rintro ⟨u, v⟩
    simp [G₁, G₂, hL, hA, hB]

private lemma totalMass_pos_of_normalized {n : ℕ} {S : Matrix (Fin 2) (Fin 2) ℝ}
    {m : Fin n → ℝ} (hm : ∀ i, 0 < m i) {q₀ : PlanarConfig n}
    (hq₀ : q₀ ∈ normalizedConfigSet m S) : 0 < Dynamics.totalMass m :=
  Dynamics.totalMass_pos (by have := two_le_of_mem_normalizedConfigSet hm hq₀; omega) hm

/-- Automatic normalization and balance for any collision-free $(n+1)$-body zero of `relEqVec`. -/
theorem isNormalizedBalancedConfig_append_of_relEq_eq_zero {n : ℕ}
    {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosDef) (m : Fin n → ℝ) (mNext : ℝ)
    {q : PlanarConfig n} {qNext : PlanarVec}
    (hcf : Dynamics.IsCollisionFree (appendConfig q qNext))
    (hU : 0 < Dynamics.newtonianPotential (appendMass m mNext) (appendConfig q qNext))
    (hrel : ∀ k : Fin (n + 1),
      relEqVec S (appendMass m mNext) (appendConfig q qNext) k = 0) :
    IsNormalizedBalancedConfig S (appendMass m mNext) (appendConfig q qNext) := by
  let m' := appendMass m mNext
  let Q := appendConfig q qNext
  have hgrad : ∀ k, Dynamics.newtonianGrad m' Q k +
      Dynamics.newtonianPotential m' Q • S.toEuclideanLin (Q k) = 0 := fun k ↦ by
    rw [← relEqVec_eq_newtonianGrad_add]; exact hrel k
  have hsum_rel : ∑ k, m' k • (Dynamics.newtonianGrad m' Q k +
      Dynamics.newtonianPotential m' Q • S.toEuclideanLin (Q k)) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by rw [hgrad k, smul_zero]
  have hsum_lin : (∑ k, m' k • S.toEuclideanLin (Q k)) = S.toEuclideanLin (∑ k, m' k • Q k) := by
    simp only [map_sum, map_smul]
  simp only [smul_add, Finset.sum_add_distrib, Dynamics.sum_smul_newtonianGrad, zero_add,
    smul_comm (m' _) (Dynamics.newtonianPotential m' Q), ← Finset.smul_sum, hsum_lin] at hsum_rel
  have hSlin : S.toEuclideanLin (∑ k, m' k • Q k) = 0 :=
    (smul_eq_zero.mp hsum_rel).resolve_left hU.ne'
  have hsum_Q : ∑ k, m' k • Q k = 0 := by
    by_contra hnz
    have hpos : 0 < ⟪∑ k, m' k • Q k, S.toEuclideanLin (∑ k, m' k • Q k)⟫_ℝ := by
      simpa [Dynamics.matNormSq_def, Dynamics.matInner_def] using Dynamics.matNormSq_pos hS hnz
    rw [hSlin, inner_zero_right] at hpos
    exact hpos.ne' rfl
  have hbary : Dynamics.barycenter m' Q = 0 := by
    rw [Dynamics.barycenter_def, hsum_Q, smul_zero]
  have hinner0 : ∑ k, m' k * ⟪Q k, relEqVec S m' Q k⟫_ℝ = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by rw [hrel k, inner_zero_right, mul_zero]
  have hexp : ∑ k, m' k * ⟪Q k, relEqVec S m' Q k⟫_ℝ =
      Dynamics.massInner m' (Dynamics.newtonianGrad m' Q) Q +
        Dynamics.newtonianPotential m' Q * matInertiaOrigin S m' Q := by
    simp only [relEqVec_eq_newtonianGrad_add, inner_add_right, real_inner_smul_right, mul_add,
      Finset.sum_add_distrib, Dynamics.massInner_def, matInertiaOrigin_def, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun k _ ↦ by rw [real_inner_comm]
    · exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hexp, Dynamics.massInner_newtonianGrad_self m' hcf] at hinner0
  have hI : matInertiaOrigin S m' Q = 1 :=
    sub_eq_zero.mp ((mul_eq_zero.mp (by linarith :
      Dynamics.newtonianPotential m' Q * (matInertiaOrigin S m' Q - 1) = 0)).resolve_left hU.ne')
  rw [isNormalizedBalancedConfig_iff, isBalancedConfig_iff]
  refine ⟨⟨hcf, Dynamics.newtonianPotential m' Q, hU.ne', fun k ↦ ?_⟩, hbary, hI⟩
  rw [hbary, sub_zero, newtonianPartialGrad_def, ← smul_smul, ← smul_add, hgrad k, smul_zero]

private lemma slice_relEq_zero_of_proj_eq_zero {n : ℕ} {σ : ℝ}
    {m : Fin n → ℝ} {q₀ q : PlanarConfig n} (hq_inner : Dynamics.massInner m q₀ q ≠ 0)
    (hm_rot : Dynamics.massNormSq m (rotConfig q₀) ≠ 0)
    {mNext : ℝ} {qNext : PlanarVec}
    (hproj : rotSliceProj m q₀ (extPrimary (diagMat2 σ σ) m (mNext, (q, qNext))) = 0)
    (hlast : extLast (diagMat2 σ σ) m (mNext, (q, qNext)) = 0) :
    extPrimary (diagMat2 σ σ) m (mNext, (q, qNext)) = 0 := by
  let S := diagMat2 σ σ
  let m' := appendMass m mNext
  let Q := appendConfig q qNext
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
    ((rotSliceProj_eq_zero_iff hm_rot _).mp hproj)
  have hc_rot : extPrimary S m (mNext, (q, qNext)) = c • rotConfig q₀ := hc.symm
  have hnoether : ∑ k : Fin (n + 1),
      m' k * ⟪relEqVec S m' Q k, rot90 (Q k)⟫_ℝ = 0 := by
    have hrew : ∀ k, relEqVec S m' Q k =
        Dynamics.newtonianGrad m' Q k + (Dynamics.newtonianPotential m' Q * σ) • Q k := fun k ↦ by
      rw [relEqVec_eq_newtonianGrad_add]
      congr 1
      ext j
      fin_cases j <;> simp [S, mul_assoc]
    simp_rw [hrew, inner_add_left, real_inner_smul_left, inner_self_rot90, mul_zero, add_zero,
      sum_mass_inner_newtonianGrad_rot90]
  rw [Fin.sum_univ_castSucc] at hnoether
  have hlast_term : m' (Fin.last n) * ⟪relEqVec S m' Q (Fin.last n), rot90 (Q (Fin.last n))⟫_ℝ =
      0 := by
    rw [relEqVec_append_last, hlast, inner_zero_left, mul_zero]
  rw [hlast_term, add_zero] at hnoether
  have hsum_cast : (∑ i : Fin n,
      m' i.castSucc * ⟪relEqVec S m' Q i.castSucc, rot90 (Q i.castSucc)⟫_ℝ) =
      c * Dynamics.massInner m q₀ q := by
    rw [Dynamics.massInner_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [m', Q]
    rw [appendMass_castSucc, appendConfig_castSucc, relEqVec_append_castSucc, hc_rot,
      Pi.smul_apply, rotConfig_apply, real_inner_smul_left, rot90.inner_map_map]
    ring
  rw [hsum_cast] at hnoether
  have hc0 : c = 0 := (mul_eq_zero.mp hnoether).resolve_right hq_inner
  rw [hc_rot, hc0, zero_smul]

private lemma append_good_nhds {n : ℕ} {S : Matrix (Fin 2) (Fin 2) ℝ}
    {m : Fin n → ℝ} (hm : ∀ i, 0 < m i) {q₀ : PlanarConfig n}
    (hq₀ : IsNormalizedBalancedConfig S m q₀) {q₀Next : PlanarVec}
    (hsep : ∀ j, q₀ j ≠ q₀Next) :
    ∀ᶠ p : ℝ × (PlanarConfig n × PlanarVec) in nhds (0, (q₀, q₀Next)),
      Dynamics.totalMass (appendMass m p.1) ≠ 0 ∧
      Dynamics.IsCollisionFree (appendConfig p.2.1 p.2.2) ∧
      0 < Dynamics.newtonianPotential (appendMass m p.1) (appendConfig p.2.1 p.2.2) := by
  have hM : 0 < Dynamics.totalMass m := totalMass_pos_of_normalized hm hq₀.mem_normalizedConfigSet
  have htot : ∀ᶠ p : ℝ × (PlanarConfig n × PlanarVec) in nhds (0, (q₀, q₀Next)),
      Dynamics.totalMass (appendMass m p.1) ≠ 0 := by
    have hcont : Continuous (fun p : ℝ × (PlanarConfig n × PlanarVec) ↦
        Dynamics.totalMass (appendMass m p.1)) := by
      simp_rw [totalMass_appendMass]
      exact continuous_const.add continuous_fst
    exact hcont.continuousAt.eventually (isOpen_ne.mem_nhds (by simpa using hM.ne'))
  have hcf0 : Dynamics.IsCollisionFree (appendConfig q₀ q₀Next) :=
    isCollisionFree_appendConfig_iff.mpr ⟨hq₀.isCollisionFree, hsep⟩
  have hcf : ∀ᶠ p : ℝ × (PlanarConfig n × PlanarVec) in nhds (0, (q₀, q₀Next)),
      Dynamics.IsCollisionFree (appendConfig p.2.1 p.2.2) := by
    have hcont : Continuous (fun p : ℝ × (PlanarConfig n × PlanarVec) ↦
        appendConfig p.2.1 p.2.2) := by
      simp_rw [← appendConfigCLM_apply]
      exact (appendConfigCLM n).continuous.comp continuous_snd
    exact hcont.continuousAt.eventually (isOpen_isCollisionFree.mem_nhds hcf0)
  have hU0 : 0 < appendPotential m 0 q₀ q₀Next := by
    rw [appendPotential_zero_mass]
    exact Dynamics.newtonianPotential_pos hm
      (two_le_of_mem_normalizedConfigSet hm hq₀.mem_normalizedConfigSet) hq₀.isCollisionFree
  have hU : ∀ᶠ p : ℝ × (PlanarConfig n × PlanarVec) in nhds (0, (q₀, q₀Next)),
      0 < Dynamics.newtonianPotential (appendMass m p.1) (appendConfig p.2.1 p.2.2) := by
    simp_rw [newtonianPotential_append]
    exact (analyticAt_appendPotential m 0 hq₀.isCollisionFree hsep).continuousAt.eventually
      (isOpen_Ioi.mem_nhds hU0)
  exact htot.and (hcf.and hU)

private lemma prop4_aniso_case {n : ℕ} {σx σy : ℝ} (hσx : 0 < σx) (hσy : 0 < σy)
    (hne : σx ≠ σy) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i) {q₀ : PlanarConfig n}
    (hq₀ : IsNondegenerateNormalizedBC σx σy m q₀) {q₀Next : PlanarVec}
    (hq₀Next : IsNondegenerateRestrictedBC (diagMat2 σx σy) m q₀ q₀Next) :
    ∃ (q : ℝ → PlanarConfig n) (qNext : ℝ → PlanarVec),
      AnalyticAt ℝ q 0 ∧ AnalyticAt ℝ qNext 0 ∧ q 0 = q₀ ∧ qNext 0 = q₀Next ∧
      (∀ᶠ mNext in nhds (0 : ℝ),
        IsNormalizedBalancedConfig (diagMat2 σx σy) (appendMass m mNext)
          (appendConfig (q mNext) (qNext mNext)) ∧
        0 < Dynamics.newtonianPotential (appendMass m mNext)
          (appendConfig (q mNext) (qNext mNext))) ∧
      (∀ᶠ p : ℝ × (PlanarConfig n × PlanarVec) in nhds (0, (q₀, q₀Next)),
        (∀ k : Fin (n + 1), relEqVec (diagMat2 σx σy) (appendMass m p.1)
          (appendConfig p.2.1 p.2.2) k = 0) → p.2.1 = q p.1 ∧ p.2.2 = qNext p.1) := by
  let S := diagMat2 σx σy
  have hS : S.PosDef := (diagMat2_posDef_iff σx σy).mpr ⟨hσx, hσy⟩
  have hq₀_bal := (isNondegenerateNormalizedBC_iff.mp hq₀).1
  have hq₀Next_res := (isNondegenerateRestrictedBC_iff.mp hq₀Next).1
  let F : ℝ × (PlanarConfig n × PlanarVec) → PlanarConfig n × PlanarVec :=
    fun p ↦ (extPrimary S m p, extLast S m p)
  have hF0 : F (0, (q₀, q₀Next)) = 0 := by
    refine Prod.ext ?_ ?_
    · ext i c
      simp [F, relEqMap_apply, (isNormalizedBalancedConfig_iff_relEqVec hS hm
        (two_le_of_mem_normalizedConfigSet hm hq₀_bal.mem_normalizedConfigSet) q₀).mp hq₀_bal]
    · change extLast S m (0, (q₀, q₀Next)) = 0
      rw [extLast_zero_mass, hq₀Next_res.restrictedGrad_eq_zero]
  have hF_an : AnalyticAt ℝ F (0, (q₀, q₀Next)) :=
    (analyticAt_extPrimary S m 0 hq₀_bal.isCollisionFree hq₀Next_res.sep).prod
      (analyticAt_extLast S m 0 hq₀_bal.isCollisionFree hq₀Next_res.sep)
  have dF := hF_an.hasStrictFDerivAt
  let f' := fderiv ℝ F (0, (q₀, q₀Next))
  have hslice_an : AnalyticAt ℝ (fun x : PlanarConfig n × PlanarVec ↦ F (0, x)) (q₀, q₀Next) :=
    hF_an.comp (analyticAt_const.prod analyticAt_id)
  have hF_inl : HasFDerivAt (fun x : PlanarConfig n × PlanarVec ↦ F (0, x))
      (f' ∘L ContinuousLinearMap.inr ℝ ℝ (PlanarConfig n × PlanarVec)) (q₀, q₀Next) :=
    hF_an.differentiableAt.hasFDerivAt.comp (q₀, q₀Next) (hasFDerivAt_prodMk_right 0 (q₀, q₀Next))
  have h_fst_comp : HasFDerivAt (fun x : PlanarConfig n × PlanarVec ↦ extPrimary S m (0, x))
      ((relEqMapFDeriv S m q₀).comp (ContinuousLinearMap.fst ℝ (PlanarConfig n) PlanarVec))
      (q₀, q₀Next) := by
    have heq : (fun x : PlanarConfig n × PlanarVec ↦ extPrimary S m (0, x)) =
        fun x ↦ relEqMap S m x.1 := by funext x; exact extPrimary_zero_mass S m x.1 x.2
    rw [heq]
    exact (hasFDerivAt_relEqMap S m hq₀_bal.isCollisionFree).comp (q₀, q₀Next) hasFDerivAt_fst
  have h_snd_diff : DifferentiableAt ℝ (fun x : PlanarConfig n × PlanarVec ↦ extLast S m (0, x))
      (q₀, q₀Next) :=
    (hslice_an.differentiableAt).snd
  have h_snd_right : HasFDerivAt (fun z : PlanarVec ↦ extLast S m (0, (q₀, z)))
      (restrictedHessianLin S m q₀ q₀Next) q₀Next := by
    have heq : (fun z : PlanarVec ↦ extLast S m (0, (q₀, z))) = restrictedGrad S m q₀ := by
      funext z; exact extLast_zero_mass S m q₀ z
    rw [heq]; exact hasFDerivAt_restrictedGrad S m q₀ hq₀Next_res.sep
  have h_snd_inr : (fderiv ℝ (fun x : PlanarConfig n × PlanarVec ↦ extLast S m (0, x))
      (q₀, q₀Next)).comp (ContinuousLinearMap.inr ℝ (PlanarConfig n) PlanarVec) =
      restrictedHessianLin S m q₀ q₀Next :=
    ((h_snd_diff.hasFDerivAt.comp q₀Next (hasFDerivAt_prodMk_right q₀ q₀Next)).unique
      h_snd_right)
  let C_aniso : PlanarConfig n →L[ℝ] PlanarVec :=
    (fderiv ℝ (fun x : PlanarConfig n × PlanarVec ↦ extLast S m (0, x)) (q₀, q₀Next)).comp
      (ContinuousLinearMap.inl ℝ (PlanarConfig n) PlanarVec)
  have hblock : ∀ u v, (f' ∘L ContinuousLinearMap.inr ℝ ℝ (PlanarConfig n × PlanarVec)) (u, v) =
      (relEqMapFDeriv S m q₀ u, C_aniso u + restrictedHessianLin S m q₀ q₀Next v) := by
    intro u v
    have hprod := h_fst_comp.prodMk h_snd_diff.hasFDerivAt
    have heq : f' ∘L ContinuousLinearMap.inr ℝ ℝ (PlanarConfig n × PlanarVec) = _ :=
      hF_inl.unique hprod
    rw [heq, ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply]
    refine Prod.ext rfl ?_
    dsimp only
    have hsplit : (u, v) = ContinuousLinearMap.inl ℝ (PlanarConfig n) PlanarVec u +
        ContinuousLinearMap.inr ℝ (PlanarConfig n) PlanarVec v := by ext <;> simp
    nth_rw 1 [hsplit]
    rw [map_add, ← ContinuousLinearMap.comp_apply _ (ContinuousLinearMap.inr _ _ _), h_snd_inr]
    rfl
  have hinv_inr : (f' ∘L ContinuousLinearMap.inr ℝ ℝ (PlanarConfig n × PlanarVec)).IsInvertible :=
    isInvertible_lowerTriangular (A := relEqMapFDeriv S m q₀) (C := C_aniso) hblock
      (relEqMapFDeriv_isInvertible_of_nondegenerate hσx hσy hne hm hq₀)
      ((isNondegenerateRestrictedBC_iff_isInvertible S m q₀ q₀Next).mp hq₀Next).2
  let ψ := dF.implicitFunctionOfProdDomain hinv_inr
  let q : ℝ → PlanarConfig n := fun mNext ↦ (ψ mNext).1
  let qNext : ℝ → PlanarVec := fun mNext ↦ (ψ mNext).2
  have hψ_an := dF.analyticAt_implicitFunctionOfProdDomain hinv_inr hF_an
  have hψ_tend := dF.tendsto_implicitFunctionOfProdDomain hinv_inr
  have hψ_eq0 : ψ 0 = (q₀, q₀Next) := eq_of_tendsto_nhds hψ_tend
  have hψ_sol := dF.eventually_apply_implicitFunctionOfProdDomain hinv_inr
  have hψ_uniq := dF.eventually_apply_eq_iff_implicitFunctionOfProdDomain hinv_inr
  have hgood_tend : Tendsto (fun mNext ↦ (mNext, ψ mNext)) (nhds (0 : ℝ))
      (nhds (0, (q₀, q₀Next))) := by
    simpa [nhds_prod_eq] using tendsto_id.prodMk hψ_tend
  have hgood := hgood_tend.eventually (append_good_nhds hm hq₀_bal hq₀Next_res.sep)
  refine ⟨q, qNext, analyticAt_fst.comp hψ_an, analyticAt_snd.comp hψ_an,
    congrArg Prod.fst hψ_eq0, congrArg Prod.snd hψ_eq0, ?_, ?_⟩
  · filter_upwards [hψ_sol, hgood] with mNext hFm ⟨_, hcf', hU'⟩
    rw [hF0] at hFm
    have hrel' : ∀ k : Fin (n + 1), relEqVec S (appendMass m mNext)
        (appendConfig (q mNext) (qNext mNext)) k = 0 :=
      (relEqVec_append_eq_zero_iff S m mNext (q mNext) (qNext mNext)).mpr
        ⟨congrArg Prod.fst hFm, congrArg Prod.snd hFm⟩
    exact ⟨isNormalizedBalancedConfig_append_of_relEq_eq_zero hS m mNext hcf' hU' hrel', hU'⟩
  · filter_upwards [hψ_uniq] with p hp hrel'
    have hFp : F p = 0 := by
      have ⟨h1, h2⟩ := (relEqVec_append_eq_zero_iff S m p.1 p.2.1 p.2.2).mp hrel'
      exact Prod.ext h1 h2
    have hiff := hp.mp (hFp.trans hF0.symm)
    exact ⟨(congrArg Prod.fst hiff).symm, (congrArg Prod.snd hiff).symm⟩

private lemma prop4_iso_case {n : ℕ} {σ : ℝ} (hσ : 0 < σ) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    {q₀ : PlanarConfig n} (hq₀ : IsNondegenerateNormalizedBC σ σ m q₀) {q₀Next : PlanarVec}
    (hq₀Next : IsNondegenerateRestrictedBC (diagMat2 σ σ) m q₀ q₀Next) :
    ∃ (q : ℝ → PlanarConfig n) (qNext : ℝ → PlanarVec),
      AnalyticAt ℝ q 0 ∧ AnalyticAt ℝ qNext 0 ∧ q 0 = q₀ ∧ qNext 0 = q₀Next ∧
      (∀ᶠ mNext in nhds (0 : ℝ), q mNext - q₀ ∈ rotSliceSubmodule m q₀) ∧
      (∀ᶠ mNext in nhds (0 : ℝ),
        IsNormalizedBalancedConfig (diagMat2 σ σ) (appendMass m mNext)
          (appendConfig (q mNext) (qNext mNext)) ∧
        0 < Dynamics.newtonianPotential (appendMass m mNext)
          (appendConfig (q mNext) (qNext mNext))) ∧
      (∀ᶠ p : ℝ × (PlanarConfig n × PlanarVec) in nhds (0, (q₀, q₀Next)),
        p.2.1 - q₀ ∈ rotSliceSubmodule m q₀ →
        (∀ k : Fin (n + 1), relEqVec (diagMat2 σ σ) (appendMass m p.1)
          (appendConfig p.2.1 p.2.2) k = 0) → p.2.1 = q p.1 ∧ p.2.2 = qNext p.1) := by
  let S := diagMat2 σ σ
  let W := rotSliceSubmodule m q₀
  have : CompleteSpace W := FiniteDimensional.completeSpace ℝ W
  have hS : S.PosDef := (diagMat2_posDef_iff σ σ).mpr ⟨hσ, hσ⟩
  have hq₀_bal := (isNondegenerateNormalizedBC_iff.mp hq₀).1
  have hq₀Next_res := (isNondegenerateRestrictedBC_iff.mp hq₀Next).1
  have hrot_pos := massNormSq_rotConfig_pos hm hq₀_bal.mem_normalizedConfigSet
  let inc : ℝ × (W × PlanarVec) → ℝ × (PlanarConfig n × PlanarVec) :=
    fun r ↦ (r.1, (q₀ + r.2.1.1, r.2.2))
  let subLin : ℝ × (W × PlanarVec) →L[ℝ] PlanarConfig n :=
    (W.subtypeL.comp (ContinuousLinearMap.fst ℝ W PlanarVec)).comp
      (ContinuousLinearMap.snd ℝ ℝ (W × PlanarVec))
  have hinc_an : AnalyticAt ℝ inc (0, (0, q₀Next)) :=
    analyticAt_fst.prod ((AnalyticAt.add analyticAt_const
      (subLin.analyticAt (0, (0, q₀Next)))).prod (analyticAt_snd.comp analyticAt_snd))
  have hinc0 : inc (0, (0, q₀Next)) = (0, (q₀, q₀Next)) := by simp [inc]
  let Φ₁ : ℝ × (W × PlanarVec) → W := fun r ↦ rotSliceProj m q₀ (extPrimary S m (inc r))
  let Φ₂ : ℝ × (W × PlanarVec) → PlanarVec := fun r ↦ extLast S m (inc r)
  let Φ : ℝ × (W × PlanarVec) → W × PlanarVec := fun r ↦ (Φ₁ r, Φ₂ r)
  have hΦ₁_an : AnalyticAt ℝ Φ₁ (0, (0, q₀Next)) :=
    ((rotSliceProj m q₀).analyticAt _).comp
      ((analyticAt_extPrimary S m 0 hq₀_bal.isCollisionFree hq₀Next_res.sep).comp_of_eq
        hinc_an hinc0)
  have hΦ₂_an : AnalyticAt ℝ Φ₂ (0, (0, q₀Next)) :=
    (analyticAt_extLast S m 0 hq₀_bal.isCollisionFree hq₀Next_res.sep).comp_of_eq hinc_an hinc0
  have hΦ_an : AnalyticAt ℝ Φ (0, (0, q₀Next)) := hΦ₁_an.prod hΦ₂_an
  have hΦ0 : Φ (0, (0, q₀Next)) = 0 := by
    have hrel0 : relEqMap S m q₀ = 0 := funext fun i ↦ (relEqMap_apply S m q₀ i).trans
      (((isNormalizedBalancedConfig_iff_relEqVec hS hm
        (two_le_of_mem_normalizedConfigSet hm hq₀_bal.mem_normalizedConfigSet) q₀).mp
          hq₀_bal).2.2 i)
    refine Prod.ext ?_ ?_
    · dsimp only [Φ, Φ₁]
      rw [hinc0, extPrimary_zero_mass, hrel0, map_zero]
      rfl
    · dsimp only [Φ, Φ₂]
      rw [hinc0, extLast_zero_mass, hq₀Next_res.restrictedGrad_eq_zero]
      rfl
  have dΦ := hΦ_an.hasStrictFDerivAt
  let φ' := fderiv ℝ Φ (0, (0, q₀Next))
  have hslice_an : AnalyticAt ℝ (fun x : W × PlanarVec ↦ Φ (0, x)) (0, q₀Next) :=
    hΦ_an.comp (analyticAt_const.prod analyticAt_id)
  have hΦ_inl : HasFDerivAt (fun x : W × PlanarVec ↦ Φ (0, x))
      (φ' ∘L ContinuousLinearMap.inr ℝ ℝ (W × PlanarVec)) (0, q₀Next) :=
    hΦ_an.differentiableAt.hasFDerivAt.comp (0, q₀Next) (hasFDerivAt_prodMk_right 0 (0, q₀Next))
  let A_slice : W →L[ℝ] W :=
    (rotSliceProj m q₀).comp ((relEqMapFDeriv S m q₀).comp W.subtypeL)
  have h_fst_comp : HasFDerivAt (fun x : W × PlanarVec ↦ Φ₁ (0, x))
      (A_slice.comp (ContinuousLinearMap.fst ℝ W PlanarVec)) (0, q₀Next) := by
    have heq : (fun x : W × PlanarVec ↦ Φ₁ (0, x)) =
        fun x ↦ rotSliceProj m q₀ (relEqMap S m (q₀ + x.1.1)) := by
      funext x; simp [Φ₁, inc]
    rw [heq]
    have hq_shift : HasFDerivAt (fun x : W × PlanarVec ↦ q₀ + x.1.1)
        (W.subtypeL.comp (ContinuousLinearMap.fst ℝ W PlanarVec)) (0, q₀Next) := by
      have heq2 : (fun x : W × PlanarVec ↦ q₀ + x.1.1) =
          fun x ↦ q₀ + W.subtypeL (ContinuousLinearMap.fst ℝ W PlanarVec x) := rfl
      rw [heq2]
      exact (W.subtypeL.comp (ContinuousLinearMap.fst ℝ W PlanarVec)).hasFDerivAt.const_add q₀
    have hrel_d : HasFDerivAt (relEqMap S m) (relEqMapFDeriv S m q₀) (q₀ + (0 : W).1) := by
      simpa using hasFDerivAt_relEqMap S m hq₀_bal.isCollisionFree
    exact (rotSliceProj m q₀).hasFDerivAt.comp _ (hrel_d.comp (0, q₀Next) hq_shift)
  have h_snd_diff : DifferentiableAt ℝ (fun x : W × PlanarVec ↦ Φ₂ (0, x)) (0, q₀Next) :=
    (hslice_an.differentiableAt).snd
  have h_snd_right : HasFDerivAt (fun z : PlanarVec ↦ Φ₂ (0, (0, z)))
      (restrictedHessianLin S m q₀ q₀Next) q₀Next := by
    have heq : (fun z : PlanarVec ↦ Φ₂ (0, (0, z))) = restrictedGrad S m q₀ := by
      funext z; simp [Φ₂, inc]
    rw [heq]; exact hasFDerivAt_restrictedGrad S m q₀ hq₀Next_res.sep
  have h_snd_inr : (fderiv ℝ (fun x : W × PlanarVec ↦ Φ₂ (0, x)) (0, q₀Next)).comp
      (ContinuousLinearMap.inr ℝ W PlanarVec) = restrictedHessianLin S m q₀ q₀Next :=
    ((h_snd_diff.hasFDerivAt.comp q₀Next (hasFDerivAt_prodMk_right 0 q₀Next)).unique h_snd_right)
  let C_slice : W →L[ℝ] PlanarVec :=
    (fderiv ℝ (fun x : W × PlanarVec ↦ Φ₂ (0, x)) (0, q₀Next)).comp
      (ContinuousLinearMap.inl ℝ W PlanarVec)
  have hblock : ∀ u v, (φ' ∘L ContinuousLinearMap.inr ℝ ℝ (W × PlanarVec)) (u, v) =
      (A_slice u, C_slice u + restrictedHessianLin S m q₀ q₀Next v) := by
    intro u v
    have hprod := h_fst_comp.prodMk h_snd_diff.hasFDerivAt
    have heq : φ' ∘L ContinuousLinearMap.inr ℝ ℝ (W × PlanarVec) = _ := hΦ_inl.unique hprod
    rw [heq, ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply]
    refine Prod.ext rfl ?_
    dsimp only
    have hsplit : (u, v) = ContinuousLinearMap.inl ℝ W PlanarVec u +
        ContinuousLinearMap.inr ℝ W PlanarVec v := by ext <;> simp
    nth_rw 1 [hsplit]
    rw [map_add, ← ContinuousLinearMap.comp_apply _ (ContinuousLinearMap.inr _ _ _), h_snd_inr]
    rfl
  have hinv_inr : (φ' ∘L ContinuousLinearMap.inr ℝ ℝ (W × PlanarVec)).IsInvertible :=
    isInvertible_lowerTriangular (A := A_slice) (C := C_slice) hblock
      (rotSliceProj_relEqMapFDeriv_isInvertible_of_nondegenerate hσ hm hq₀_bal hq₀)
      ((isNondegenerateRestrictedBC_iff_isInvertible S m q₀ q₀Next).mp hq₀Next).2
  let ψ := dΦ.implicitFunctionOfProdDomain hinv_inr
  let q : ℝ → PlanarConfig n := fun mNext ↦ q₀ + (ψ mNext).1.1
  let qNext : ℝ → PlanarVec := fun mNext ↦ (ψ mNext).2
  have hψ_an := dΦ.analyticAt_implicitFunctionOfProdDomain hinv_inr hΦ_an
  have hψ_tend := dΦ.tendsto_implicitFunctionOfProdDomain hinv_inr
  have hψ_eq0 : ψ 0 = (0, q₀Next) := eq_of_tendsto_nhds hψ_tend
  have hψ_sol := dΦ.eventually_apply_implicitFunctionOfProdDomain hinv_inr
  have hψ_uniq := dΦ.eventually_apply_eq_iff_implicitFunctionOfProdDomain hinv_inr
  have hq_an : AnalyticAt ℝ q 0 :=
    analyticAt_const.add
      (((W.subtypeL.comp (ContinuousLinearMap.fst ℝ W PlanarVec)).analyticAt
        (0, q₀Next)).comp_of_eq hψ_an hψ_eq0)
  have hqNext_an : AnalyticAt ℝ qNext 0 := analyticAt_snd.comp hψ_an
  have hq0_eq : q 0 = q₀ := by simp [q, hψ_eq0]
  have hqNext0_eq : qNext 0 = q₀Next := by simp [qNext, hψ_eq0]
  have hgood_tend : Tendsto (fun mNext ↦ (mNext, (q mNext, qNext mNext))) (nhds (0 : ℝ))
      (nhds (0, (q₀, q₀Next))) := by
    have hq_tend : Tendsto q (nhds (0 : ℝ)) (nhds q₀) := by
      simpa [hq0_eq] using hq_an.continuousAt.tendsto
    have hqN_tend : Tendsto qNext (nhds (0 : ℝ)) (nhds q₀Next) := by
      simpa [hqNext0_eq] using hqNext_an.continuousAt.tendsto
    simpa [nhds_prod_eq] using tendsto_id.prodMk (hq_tend.prodMk hqN_tend)
  have hgood := hgood_tend.eventually (append_good_nhds hm hq₀_bal hq₀Next_res.sep)
  have hinner0 : Dynamics.massInner m q₀ q₀ ≠ 0 := by
    rw [← Dynamics.massNormSq_def]
    exact ((Dynamics.massNormSq_pos_iff hm).mpr fun h0 ↦
      rotConfig_ne_zero_of_normalized hq₀_bal.mem_normalizedConfigSet
        (by rw [h0]; ext i c; simp [rotConfig_apply])).ne'
  have hinner_ne : ∀ᶠ mNext in nhds (0 : ℝ), Dynamics.massInner m q₀ (q mNext) ≠ 0 := by
    simp_rw [← Dynamics.massInnerSL_apply]
    exact ((Dynamics.massInnerSL m q₀).continuous.continuousAt.comp
      hq_an.continuousAt).eventually
      ((isOpen_ne (x := (0 : ℝ))).mem_nhds (by simpa [hq0_eq] using hinner0))
  let g : ℝ × (PlanarConfig n × PlanarVec) → ℝ × (W × PlanarVec) :=
    fun p ↦ (p.1, (rotSliceProj m q₀ (p.2.1 - q₀), p.2.2))
  have hg_cont : Continuous g := continuous_fst.prodMk
    (((rotSliceProj m q₀).continuous.comp (continuous_fst.comp continuous_snd |>.sub
      continuous_const)).prodMk (continuous_snd.comp continuous_snd))
  have hg_tend : Tendsto g (nhds (0, (q₀, q₀Next))) (nhds (0, (0, q₀Next))) := by
    have h0 : g (0, (q₀, q₀Next)) = (0, (0, q₀Next)) := by simp [g]
    exact h0 ▸ hg_cont.continuousAt.tendsto
  refine ⟨q, qNext, hq_an, hqNext_an, hq0_eq, hqNext0_eq,
    .of_forall fun mNext ↦ by simp [q], ?_, ?_⟩
  · filter_upwards [hψ_sol, hgood, hinner_ne] with mNext hΦm ⟨_, hcf', hU'⟩ hin
    rw [hΦ0] at hΦm
    have hlast : extLast S m (mNext, (q mNext, qNext mNext)) = 0 := congrArg Prod.snd hΦm
    have hprim : extPrimary S m (mNext, (q mNext, qNext mNext)) = 0 :=
      slice_relEq_zero_of_proj_eq_zero hin hrot_pos.ne' (congrArg Prod.fst hΦm) hlast
    have hrel' := (relEqVec_append_eq_zero_iff S m mNext (q mNext) (qNext mNext)).mpr
      ⟨hprim, hlast⟩
    exact ⟨isNormalizedBalancedConfig_append_of_relEq_eq_zero hS m mNext hcf' hU' hrel', hU'⟩
  · filter_upwards [hg_tend.eventually hψ_uniq] with p hp hslice hrel'
    have ⟨hprim, hlast⟩ := (relEqVec_append_eq_zero_iff S m p.1 p.2.1 p.2.2).mp hrel'
    have hgp_eq : inc (g p) = p := by
      rcases p with ⟨m', ⟨q', qNext'⟩⟩
      dsimp only [inc, g]
      rw [rotSliceProj_apply_self_mem hrot_pos.ne' hslice]
      simp [add_sub_cancel]
    have hΦp : Φ (g p) = 0 := by
      refine Prod.ext ?_ ?_
      · change rotSliceProj m q₀ (extPrimary S m (inc (g p))) = 0
        rw [hgp_eq, hprim, map_zero]
      · change extLast S m (inc (g p)) = 0
        rw [hgp_eq, hlast]
    have hiff := hp.mp (hΦp.trans hΦ0.symm)
    refine ⟨?_, (congrArg Prod.snd hiff).symm⟩
    have h1 := congrArg (fun u : W ↦ q₀ + u.1) (congrArg Prod.fst hiff)
    have hcoe : (rotSliceProj m q₀ (p.2.1 - q₀)).1 = p.2.1 - q₀ := by
      rw [rotSliceProj_apply_self_mem hrot_pos.ne' hslice]
    dsimp only [g] at h1
    rw [hcoe, add_sub_cancel] at h1
    exact h1.symm

/-- **Analytic continuation with local uniqueness**: extends both non-degenerate normalized
balanced configurations ($\sigma_x \ne \sigma_y$, unique in full space) and central configurations
($\sigma_x = \sigma_y$, unique in the $(J q_0)^{\perp_M}$ slice) from a non-degenerate restricted
equilibrium to normalized $(n+1)$-body balanced configurations for $m_{n+1}$ near $0$. -/
theorem prop4_analyticContinuation_unique {n : ℕ} {σx σy : ℝ} (hσx : 0 < σx) (hσy : 0 < σy)
    {m : Fin n → ℝ} (hm : ∀ i, 0 < m i) {q₀ : PlanarConfig n}
    (hq₀ : IsNondegenerateNormalizedBC σx σy m q₀) {q₀Next : PlanarVec}
    (hq₀Next : IsNondegenerateRestrictedBC (diagMat2 σx σy) m q₀ q₀Next) :
    ∃ (q : ℝ → PlanarConfig n) (qNext : ℝ → PlanarVec),
      AnalyticAt ℝ q 0 ∧ AnalyticAt ℝ qNext 0 ∧ q 0 = q₀ ∧ qNext 0 = q₀Next ∧
      (σx = σy → ∀ᶠ mNext in nhds (0 : ℝ), q mNext - q₀ ∈ rotSliceSubmodule m q₀) ∧
      (∀ᶠ mNext in nhds (0 : ℝ),
        IsNormalizedBalancedConfig (diagMat2 σx σy) (appendMass m mNext)
          (appendConfig (q mNext) (qNext mNext)) ∧
        0 < Dynamics.newtonianPotential (appendMass m mNext)
          (appendConfig (q mNext) (qNext mNext))) ∧
      (∀ᶠ p : ℝ × (PlanarConfig n × PlanarVec) in nhds (0, (q₀, q₀Next)),
        (σx = σy → p.2.1 - q₀ ∈ rotSliceSubmodule m q₀) →
        (∀ k : Fin (n + 1), relEqVec (diagMat2 σx σy) (appendMass m p.1)
          (appendConfig p.2.1 p.2.2) k = 0) → p.2.1 = q p.1 ∧ p.2.2 = qNext p.1) := by
  by_cases heq : σx = σy
  · subst heq
    obtain ⟨q, qNext, hqa, hqNa, hq0, hqN0, hslice, hbal, huniq⟩ :=
      prop4_iso_case hσx hm hq₀ hq₀Next
    exact ⟨q, qNext, hqa, hqNa, hq0, hqN0, fun _ ↦ hslice, hbal,
      huniq.mono fun p hp hs hrel ↦ hp (hs rfl) hrel⟩
  · obtain ⟨q, qNext, hqa, hqNa, hq0, hqN0, hbal, huniq⟩ :=
      prop4_aniso_case hσx hσy heq hm hq₀ hq₀Next
    exact ⟨q, qNext, hqa, hqNa, hq0, hqN0, fun h ↦ absurd h heq, hbal,
      huniq.mono fun p hp _ hrel ↦ hp hrel⟩

/-- **Analytic continuation**: a non-degenerate normalized
$\mathrm{BC}(\mathrm{diag}(\sigma_x, \sigma_y))$ of $n$ bodies combined with a non-degenerate
restricted $(n+1)$-body equilibrium continues real-analytically for $m_{n+1}$ in an open
neighborhood of $0$ to normalized $\mathrm{BC}(\mathrm{diag}(\sigma_x, \sigma_y))$ of $n+1$ bodies.
-/
theorem prop4_analyticContinuation {n : ℕ} {σx σy : ℝ} (hσx : 0 < σx) (hσy : 0 < σy)
    {m : Fin n → ℝ} (hm : ∀ i, 0 < m i) {q₀ : PlanarConfig n}
    (hq₀ : IsNondegenerateNormalizedBC σx σy m q₀) {q₀Next : PlanarVec}
    (hq₀Next : IsNondegenerateRestrictedBC (diagMat2 σx σy) m q₀ q₀Next) :
    ∃ (q : ℝ → PlanarConfig n) (qNext : ℝ → PlanarVec),
      AnalyticAt ℝ q 0 ∧ AnalyticAt ℝ qNext 0 ∧ q 0 = q₀ ∧ qNext 0 = q₀Next ∧
      ∀ᶠ mNext in nhds (0 : ℝ),
        IsNormalizedBalancedConfig (diagMat2 σx σy) (appendMass m mNext)
          (appendConfig (q mNext) (qNext mNext)) := by
  obtain ⟨q, qNext, hqa, hqNa, hq0, hqN0, _, hbal, _⟩ :=
    prop4_analyticContinuation_unique hσx hσy hm hq₀ hq₀Next
  exact ⟨q, qNext, hqa, hqNa, hq0, hqN0, hbal.mono fun _ h ↦ h.1⟩

end Proposition4

/-! ### Algorithm 1: restricted bounds, neighborhood boxes, and batch continuation -/

section Algorithm1

/-- Restricted $(n+1)$-body $x$-coordinate box half-width $2 \max_{i=1,\dots,n} l_{xi}$. -/
noncomputable def restrictedCoordBoundX {n : ℕ} (hn : 0 < n) (m : Fin n → ℝ) (σx : ℝ) : ℝ :=
  2 * Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ coordBoundX m σx i)

/-- Restricted $(n+1)$-body $y$-coordinate box half-width $2 \max_{i=1,\dots,n} l_{yi}$. -/
noncomputable def restrictedCoordBoundY {n : ℕ} (hn : 0 < n) (m : Fin n → ℝ) (σy : ℝ) : ℝ :=
  2 * Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun i ↦ coordBoundY m σy i)

lemma coordBoundX_le_half_restrictedCoordBoundX {n : ℕ} (hn : 0 < n) (m : Fin n → ℝ) (σx : ℝ)
    (i : Fin n) : coordBoundX m σx i ≤ (1 / 2 : ℝ) * restrictedCoordBoundX hn m σx := by
  rw [restrictedCoordBoundX]
  have hle : coordBoundX m σx i ≤
      Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun j ↦ coordBoundX m σx j) :=
    Finset.le_sup' (fun j ↦ coordBoundX m σx j) (Finset.mem_univ i)
  linarith

lemma coordBoundY_le_half_restrictedCoordBoundY {n : ℕ} (hn : 0 < n) (m : Fin n → ℝ) (σy : ℝ)
    (i : Fin n) : coordBoundY m σy i ≤ (1 / 2 : ℝ) * restrictedCoordBoundY hn m σy := by
  rw [restrictedCoordBoundY]
  have hle : coordBoundY m σy i ≤
      Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ (fun j ↦ coordBoundY m σy j) :=
    Finset.le_sup' (fun j ↦ coordBoundY m σy j) (Finset.mem_univ i)
  linarith

/-- Divergence of the full-problem box bound $l_{x, n+1} = 1 / \sqrt{m_{n+1} \sigma_x}$ as
$m_{n+1} \to 0^+$, motivating the bounded restricted box width `restrictedCoordBoundX`. -/
theorem tendsto_coordBoundX_append_last {n : ℕ} {σx : ℝ} (hσx : 0 < σx) (m : Fin n → ℝ) :
    Tendsto (fun mNext : ℝ ↦ coordBoundX (appendMass m mNext) σx (Fin.last n))
      (nhdsWithin 0 (Set.Ioi 0)) atTop := by
  have heq : (fun mNext : ℝ ↦ coordBoundX (appendMass m mNext) σx (Fin.last n)) =
      fun mNext ↦ (Real.sqrt (mNext * σx))⁻¹ := by
    funext mNext
    have hcb : coordBoundX (appendMass m mNext) σx (Fin.last n) =
        (Real.sqrt (appendMass m mNext (Fin.last n) * σx))⁻¹ :=
      coordBoundX_def (appendMass m mNext) σx (Fin.last n)
    rw [hcb, appendMass_last]
  rw [heq]
  refine Tendsto.inv_tendsto_nhdsGT_zero ?_
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, eventually_nhdsWithin_of_forall fun mNext hmNext ↦
    Real.sqrt_pos.mpr (mul_pos hmNext hσx)⟩
  have hcont : Continuous (fun mNext : ℝ ↦ Real.sqrt (mNext * σx)) :=
    Real.continuous_sqrt.comp (continuous_id.mul continuous_const)
  have h0 : Real.sqrt (0 * σx) = 0 := by simp
  exact (h0 ▸ hcont.continuousAt.tendsto).mono_left nhdsWithin_le_nhds

/-- Componentwise relative coordinate box $B_\delta(q_0, q_{0,n+1})$ around `(q₀, q₀Next)`. -/
def relBoxNeighborhood {n : ℕ} (δ : ℝ) (q₀ : PlanarConfig n) (q₀Next : PlanarVec) :
    Set (PlanarConfig n × PlanarVec) :=
  {p | (∀ i, |p.1 i 0 - q₀ i 0| ≤ δ * |q₀ i 0| ∧ |p.1 i 1 - q₀ i 1| ≤ δ * |q₀ i 1|) ∧
    |p.2 0 - q₀Next 0| ≤ δ * |q₀Next 0| ∧ |p.2 1 - q₀Next 1| ≤ δ * |q₀Next 1|}

/-- Repaired absolute coordinate box around `(q₀, q₀Next)` of half-width `δ`. -/
def absBoxNeighborhood {n : ℕ} (δ : ℝ) (q₀ : PlanarConfig n) (q₀Next : PlanarVec) :
    Set (PlanarConfig n × PlanarVec) :=
  {p | (∀ i, |p.1 i 0 - q₀ i 0| ≤ δ ∧ |p.1 i 1 - q₀ i 1| ≤ δ) ∧
    |p.2 0 - q₀Next 0| ≤ δ ∧ |p.2 1 - q₀Next 1| ≤ δ}

lemma mem_relBoxNeighborhood_iff {n : ℕ} {δ : ℝ} {q₀ : PlanarConfig n} {q₀Next : PlanarVec}
    {p : PlanarConfig n × PlanarVec} : p ∈ relBoxNeighborhood δ q₀ q₀Next ↔
      (∀ i, |p.1 i 0 - q₀ i 0| ≤ δ * |q₀ i 0| ∧ |p.1 i 1 - q₀ i 1| ≤ δ * |q₀ i 1|) ∧
      |p.2 0 - q₀Next 0| ≤ δ * |q₀Next 0| ∧ |p.2 1 - q₀Next 1| ≤ δ * |q₀Next 1| := Iff.rfl

lemma mem_absBoxNeighborhood_iff {n : ℕ} {δ : ℝ} {q₀ : PlanarConfig n} {q₀Next : PlanarVec}
    {p : PlanarConfig n × PlanarVec} : p ∈ absBoxNeighborhood δ q₀ q₀Next ↔
      (∀ i, |p.1 i 0 - q₀ i 0| ≤ δ ∧ |p.1 i 1 - q₀ i 1| ≤ δ) ∧
      |p.2 0 - q₀Next 0| ≤ δ ∧ |p.2 1 - q₀Next 1| ≤ δ := Iff.rfl

/-- Total solution count formula $N_{\mathrm{sol}}(n+1) = \sum_k N_{\mathrm{sol}}(k, n)$ for a
finite list of primary configurations paired with their restricted solutions. -/
theorem alg1_solution_count {α β : Type*} (primary : List α) (restricted : α → List β) :
    ((primary.flatMap fun a ↦ (restricted a).map (a, ·))).length =
      (primary.map fun a ↦ (restricted a).length).sum := by
  induction primary with
  | nil => simp
  | cons a rest ih => simp [ih]

/-- Dimension decomposition between consecutive $(n\text{-body}, \text{restricted})$ subproblems
($2n$ and $2$) and the combined $(n+1)$-body problem ($2(n+1)$). -/
theorem alg1_dimension_split (n : ℕ) :
    Module.finrank ℝ (PlanarConfig n) = 2 * n ∧
    Module.finrank ℝ PlanarVec = 2 ∧
    Module.finrank ℝ (PlanarConfig (n + 1)) = 2 * (n + 1) := by
  refine ⟨finrank_planarConfig, finrank_euclideanSpace_fin, finrank_planarConfig⟩

/-- Simultaneous batch analytic continuation over any finite list of non-degenerate
$(n\text{-body}, \text{restricted})$ solution pairs, yielding a uniform mass neighborhood. -/
theorem alg1_batch_continuation {n : ℕ} {σx σy : ℝ} (hσx : 0 < σx) (hσy : 0 < σy)
    {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    (pairs : List (PlanarConfig n × PlanarVec))
    (hpairs : ∀ p ∈ pairs,
      IsNondegenerateNormalizedBC σx σy m p.1 ∧
      IsNondegenerateRestrictedBC (diagMat2 σx σy) m p.1 p.2) :
    ∃ ε > 0, ∀ p ∈ pairs,
      ∃ (q : ℝ → PlanarConfig n) (qNext : ℝ → PlanarVec),
        AnalyticAt ℝ q 0 ∧ AnalyticAt ℝ qNext 0 ∧ q 0 = p.1 ∧ qNext 0 = p.2 ∧
        ∀ mNext ∈ Set.Ioo (-ε) ε,
          IsNormalizedBalancedConfig (diagMat2 σx σy) (appendMass m mNext)
            (appendConfig (q mNext) (qNext mNext)) := by
  induction pairs with
  | nil => exact ⟨1, zero_lt_one, fun _ h ↦ by simp at h⟩
  | cons p rest ih =>
      obtain ⟨hq, hqNext⟩ := hpairs p List.mem_cons_self
      obtain ⟨q, qNext, hqa, hqNa, hq0, hqN0, hbal⟩ :=
        prop4_analyticContinuation hσx hσy hm hq hqNext
      obtain ⟨ε₁, hε₁_pos, hε₁⟩ := Metric.eventually_nhds_iff.mp hbal
      obtain ⟨ε₂, hε₂_pos, hrest⟩ :=
        ih fun r hr ↦ hpairs r (List.mem_cons_of_mem p hr)
      refine ⟨min ε₁ ε₂, lt_min hε₁_pos hε₂_pos, fun r hr ↦ ?_⟩
      rcases List.mem_cons.mp hr with rfl | hmem
      · refine ⟨q, qNext, hqa, hqNa, hq0, hqN0, fun mNext hmNext ↦ hε₁ ?_⟩
        rw [Real.dist_eq, sub_zero, abs_lt]
        exact ⟨lt_of_le_of_lt (le_trans (neg_le_neg (min_le_left ε₁ ε₂)) (le_refl _)) hmNext.1,
          lt_of_lt_of_le hmNext.2 (min_le_left ε₁ ε₂)⟩
      · obtain ⟨qr, qrN, hqra, hqrNa, hqr0, hqrN0, hbalr⟩ := hrest r hmem
        exact ⟨qr, qrN, hqra, hqrNa, hqr0, hqrN0, fun mNext hmNext ↦
          hbalr mNext ⟨lt_of_le_of_lt (neg_le_neg (min_le_right ε₁ ε₂)) hmNext.1,
            lt_of_lt_of_le hmNext.2 (min_le_right ε₁ ε₂)⟩⟩

/-- Eventual containment of any continuous `(q, qNext)` branch inside `absBoxNeighborhood δ q₀
q₀Next` near `mNext = 0`. -/
theorem alg1_mem_absBoxNeighborhood_eventually {n : ℕ} {q : ℝ → PlanarConfig n}
    {qNext : ℝ → PlanarVec} {q₀ : PlanarConfig n} {q₀Next : PlanarVec}
    (hq_cont : ContinuousAt q 0) (hqN_cont : ContinuousAt qNext 0)
    (hq0 : q 0 = q₀) (hqN0 : qNext 0 = q₀Next) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ mNext in nhds (0 : ℝ),
      (q mNext, qNext mNext) ∈ absBoxNeighborhood δ q₀ q₀Next := by
  have h1 : ∀ i : Fin n, ∀ᶠ mNext in nhds (0 : ℝ),
      |q mNext i 0 - q₀ i 0| ≤ δ ∧ |q mNext i 1 - q₀ i 1| ≤ δ := fun i ↦ by
    have ht : Tendsto (fun mNext ↦ dist (q mNext) q₀) (nhds 0) (nhds 0) := by
      simpa [hq0, dist_self] using hq_cont.tendsto.dist (tendsto_const_nhds (x := q₀))
    filter_upwards [ht.eventually (Metric.ball_mem_nhds 0 hδ)] with mNext hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hm
    have hi_le : ‖q mNext i - q₀ i‖ ≤ dist (q mNext) q₀ :=
      (norm_le_pi_norm (q mNext - q₀) i).trans_eq (dist_eq_norm _ _).symm
    have h0 : |q mNext i 0 - q₀ i 0| ≤ dist (q mNext) q₀ :=
      (PiLp.norm_apply_le (q mNext i - q₀ i) 0).trans hi_le
    have h1' : |q mNext i 1 - q₀ i 1| ≤ dist (q mNext) q₀ :=
      (PiLp.norm_apply_le (q mNext i - q₀ i) 1).trans hi_le
    exact ⟨h0.trans hm.le, h1'.trans hm.le⟩
  have h2 : ∀ᶠ mNext in nhds (0 : ℝ),
      |qNext mNext 0 - q₀Next 0| ≤ δ ∧ |qNext mNext 1 - q₀Next 1| ≤ δ := by
    have ht : Tendsto (fun mNext ↦ dist (qNext mNext) q₀Next) (nhds 0) (nhds 0) := by
      simpa [hqN0, dist_self] using hqN_cont.tendsto.dist (tendsto_const_nhds (x := q₀Next))
    filter_upwards [ht.eventually (Metric.ball_mem_nhds 0 hδ)] with mNext hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hm
    have h0 : |qNext mNext 0 - q₀Next 0| ≤ dist (qNext mNext) q₀Next :=
      (PiLp.norm_apply_le (qNext mNext - q₀Next) 0).trans_eq (dist_eq_norm _ _).symm
    have h1' : |qNext mNext 1 - q₀Next 1| ≤ dist (qNext mNext) q₀Next :=
      (PiLp.norm_apply_le (qNext mNext - q₀Next) 1).trans_eq (dist_eq_norm _ _).symm
    exact ⟨h0.trans hm.le, h1'.trans hm.le⟩
  filter_upwards [eventually_all.mpr h1, h2] with mNext hm1 hm2
  exact ⟨hm1, hm2⟩

/-- Eventual containment of a continuous `(q, qNext)` branch inside the literal relative box
`relBoxNeighborhood δ q₀ q₀Next` whenever all initial coordinates of `q₀` and `q₀Next` are
nonzero. -/
theorem alg1_mem_relBoxNeighborhood_eventually {n : ℕ} {q : ℝ → PlanarConfig n}
    {qNext : ℝ → PlanarVec} {q₀ : PlanarConfig n} {q₀Next : PlanarVec}
    (hq_cont : ContinuousAt q 0) (hqN_cont : ContinuousAt qNext 0)
    (hq0 : q 0 = q₀) (hqN0 : qNext 0 = q₀Next)
    (hq₀_nz : ∀ i, q₀ i 0 ≠ 0 ∧ q₀ i 1 ≠ 0) (hq₀N_nz : q₀Next 0 ≠ 0 ∧ q₀Next 1 ≠ 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ mNext in nhds (0 : ℝ),
      (q mNext, qNext mNext) ∈ relBoxNeighborhood δ q₀ q₀Next := by
  have h1 : ∀ i : Fin n, ∀ᶠ mNext in nhds (0 : ℝ),
      |q mNext i 0 - q₀ i 0| ≤ δ * |q₀ i 0| ∧ |q mNext i 1 - q₀ i 1| ≤ δ * |q₀ i 1| := fun i ↦ by
    have hx : 0 < δ * |q₀ i 0| := mul_pos hδ (abs_pos.mpr (hq₀_nz i).1)
    have hy : 0 < δ * |q₀ i 1| := mul_pos hδ (abs_pos.mpr (hq₀_nz i).2)
    have ht : Tendsto (fun mNext ↦ dist (q mNext) q₀) (nhds 0) (nhds 0) := by
      simpa [hq0, dist_self] using hq_cont.tendsto.dist (tendsto_const_nhds (x := q₀))
    filter_upwards [ht.eventually (Metric.ball_mem_nhds 0 (lt_min hx hy))] with mNext hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hm
    have hi_le : ‖q mNext i - q₀ i‖ ≤ dist (q mNext) q₀ :=
      (norm_le_pi_norm (q mNext - q₀) i).trans_eq (dist_eq_norm _ _).symm
    exact ⟨((PiLp.norm_apply_le (q mNext i - q₀ i) 0).trans hi_le).trans
        (hm.le.trans (min_le_left _ _)),
      ((PiLp.norm_apply_le (q mNext i - q₀ i) 1).trans hi_le).trans
        (hm.le.trans (min_le_right _ _))⟩
  have h2 : ∀ᶠ mNext in nhds (0 : ℝ),
      |qNext mNext 0 - q₀Next 0| ≤ δ * |q₀Next 0| ∧
      |qNext mNext 1 - q₀Next 1| ≤ δ * |q₀Next 1| := by
    have hx : 0 < δ * |q₀Next 0| := mul_pos hδ (abs_pos.mpr hq₀N_nz.1)
    have hy : 0 < δ * |q₀Next 1| := mul_pos hδ (abs_pos.mpr hq₀N_nz.2)
    have ht : Tendsto (fun mNext ↦ dist (qNext mNext) q₀Next) (nhds 0) (nhds 0) := by
      simpa [hqN0, dist_self] using hqN_cont.tendsto.dist (tendsto_const_nhds (x := q₀Next))
    filter_upwards [ht.eventually (Metric.ball_mem_nhds 0 (lt_min hx hy))] with mNext hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hm
    exact ⟨((PiLp.norm_apply_le (qNext mNext - q₀Next) 0).trans_eq
        (dist_eq_norm _ _).symm).trans (hm.le.trans (min_le_left _ _)),
      ((PiLp.norm_apply_le (qNext mNext - q₀Next) 1).trans_eq
        (dist_eq_norm _ _).symm).trans (hm.le.trans (min_le_right _ _))⟩
  filter_upwards [eventually_all.mpr h1, h2] with mNext hm1 hm2
  exact ⟨hm1, hm2⟩

/-- Norm convergence $\|q^{(k,l)}(m_{n+1}) - q_0^{(k,l)}\| \to 0$ as $m_{n+1} \to 0$ along any
continuous branch. -/
theorem alg1_tendsto_zero {n : ℕ} {q : ℝ → PlanarConfig n} {qNext : ℝ → PlanarVec}
    {q₀ : PlanarConfig n} {q₀Next : PlanarVec}
    (hq_cont : ContinuousAt q 0) (hqN_cont : ContinuousAt qNext 0)
    (hq0 : q 0 = q₀) (hqN0 : qNext 0 = q₀Next) :
    Tendsto (fun mNext ↦ ‖appendConfig (q mNext) (qNext mNext) - appendConfig q₀ q₀Next‖)
      (nhds 0) (nhds 0) := by
  have hcont : ContinuousAt (fun mNext ↦ appendConfig (q mNext) (qNext mNext)) 0 := by
    have heq : (fun mNext ↦ appendConfig (q mNext) (qNext mNext)) =
        fun mNext ↦ appendConfigCLM n (q mNext, qNext mNext) := by
      funext mNext; exact (appendConfigCLM_apply (q mNext, qNext mNext)).symm
    rw [heq]
    exact (appendConfigCLM n).continuous.continuousAt.comp (hq_cont.prodMk hqN_cont)
  simpa [hq0, hqN0, sub_self, norm_zero] using
    (hcont.tendsto.sub (tendsto_const_nhds (x := appendConfig q₀ q₀Next))).norm

end Algorithm1

end Papers.arxiv_2207_04413
