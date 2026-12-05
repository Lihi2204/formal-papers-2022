module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgeny Yu. Panov, "On the structure of weak
   solutions to the Riemann problem for degenerate nonlinear diffusion equation",
   arXiv:2210.16546v1, https://arxiv.org/abs/2210.16546. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_16546.DegenerateEntropy

/-!
# First-Order Optimality and Stefan Jump System for Degenerate Phase Entropy

This module establishes the Fréchet and constrained directional derivatives of the general discrete
entropy function `degenerateEntropy`, characterizes its global minimizers on the
merged coordinate domain `degeneratePhaseDomain` via vanishing on the constrained tangent subspace,
and proves existence and uniqueness of the solution to both the boundary-degenerate system and the
full $(n - l)$-equation degenerate Stefan / flux-balance system from Evgeny Yu. Panov,
*On the structure of weak solutions to the Riemann problem for degenerate nonlinear diffusion
equation* (`arXiv:2210.16546v1`).

## Main declarations

* `Papers.arxiv_2210_16546.degenerateTermFDeriv`,
  `Papers.arxiv_2210_16546.hasFDerivAt_degenerateEntropy`,
  `Papers.arxiv_2210_16546.hasFDerivAt_degenerateEntropy_of_inner_pos`,
  `Papers.arxiv_2210_16546.fderiv_degenerateEntropy_eq_zero_iff`, and
  `Papers.arxiv_2210_16546.hasDerivAt_degenerateEntropy_mergedCoordDir`: Fréchet derivative of
  `degenerateEntropy` and directional derivative along merged inner coordinates (`main.tex`,
  lines 134–158).
* `Papers.arxiv_2210_16546.degenerateTangentSubspace` and
  `Papers.arxiv_2210_16546.isMinOn_degenerateEntropy_iff_tangent_zero`: constrained tangent
  subspace of `degeneratePhaseDomain a` and exact first-order optimality characterization of global
  minimizers on `degeneratePhaseDomain a`.
* `Papers.arxiv_2210_16546.isMinOn_degenerateEntropy_iff_partials_zero_of_inner_pos` and
  `Papers.arxiv_2210_16546.existsUnique_degenerateEntropyPartial_zero_of_inner_pos`: existence and
  uniqueness for the boundary-degenerate system (`main.tex`, lines 134–145).
* `Papers.arxiv_2210_16546.degenerateStefanSystem`,
  `Papers.arxiv_2210_16546.isMinOn_degenerateEntropy_iff_degenerateStefanSystem`, and
  `Papers.arxiv_2210_16546.existsUnique_degenerateStefanSystem`: equivalence of global entropy
  minimization with the full $(n - l)$-equation degenerate Stefan and flux-balance system, and
  unique existence of its solution (`main.tex`, lines 146–160).
* `Papers.arxiv_2210_16546.threePhaseInnerDegenerate_existsUnique_solution`: concrete 3-phase
  inner-degenerate non-vacuity benchmark ($a = (1, 0, 1)$, $u = (0, 1, 2, 3)$).

## Source correspondence

* `main.tex`, lines 134–160: boundary and inner degeneration,
  reduction of boundary and merged inner Stefan relations to constrained critical points of
  `\label{ent}`, and unique solvability of the $(n - l)$-equation system.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2210_16546

open MeasureTheory Filter Set Real TauCeti.Real
open scoped Topology BigOperators

/-! ### Fréchet and directional derivatives of degenerate entropy (`main.tex`, lines 134–158) -/

/-- The coordinate functional $\bar\xi \mapsto \xi_k$ associated with phase interval
$k \in \{0, \dots, m + 1\}$ as a continuous linear map. -/
def degenerateCoordCLM {m : ℕ} (k : Fin (m + 2)) : (Fin (m + 1) → ℝ) →L[ℝ] ℝ :=
  Fin.cases (coordProj 0) (fun i => coordProj i) k

@[simp]
theorem degenerateCoordCLM_apply {m : ℕ} (k : Fin (m + 2)) (ξ : Fin (m + 1) → ℝ) :
    degenerateCoordCLM k ξ = degeneratePhaseCoord ξ k := by
  induction k using Fin.cases with
  | zero => simp [degenerateCoordCLM]
  | succ i => simp [degenerateCoordCLM]

@[simp]
theorem degenerateCoordCLM_zero_left {m : ℕ} :
    degenerateCoordCLM (0 : Fin (m + 2)) = coordProj (0 : Fin (m + 1)) := by
  simp [degenerateCoordCLM]

@[simp]
theorem degenerateCoordCLM_succ {m : ℕ} (i : Fin (m + 1)) :
    degenerateCoordCLM i.succ = coordProj i := by
  simp [degenerateCoordCLM]

/-- Fréchet derivative of a degenerate quadratic entropy summand
$\bar\xi \mapsto (u_{k+1} - u_k) \xi_k^2 / 4$ when $a_k = 0$. -/
theorem hasFDerivAt_degenerateEntropyTerm_of_eq_zero {m : ℕ} (u : Fin (m + 3) → ℝ)
    (a : Fin (m + 2) → ℝ) (ξ : Fin (m + 1) → ℝ) {k : Fin (m + 2)} (hk0 : a k = 0) :
    HasFDerivAt (fun η : Fin (m + 1) → ℝ => degenerateEntropyTerm u a η k)
      (((u k.succ - u k.castSucc) * degeneratePhaseCoord ξ k / 2) • degenerateCoordCLM k) ξ := by
  have h1 :
      HasDerivAt (fun s : ℝ => (u k.succ - u k.castSucc) * s ^ 2 / 4)
        ((u k.succ - u k.castSucc) * degeneratePhaseCoord ξ k / 2)
        (degeneratePhaseCoord ξ k) := by
    have hpow :=
      (((hasDerivAt_pow 2 (degeneratePhaseCoord ξ k)).const_mul
        (u k.succ - u k.castSucc)).div_const (4 : ℝ))
    refine hpow.congr_deriv ?_
    ring
  have h2 : HasFDerivAt (fun η : Fin (m + 1) → ℝ => degeneratePhaseCoord η k)
      (degenerateCoordCLM k) ξ := by
    have hclm := (degenerateCoordCLM k).hasFDerivAt (x := ξ)
    convert hclm using 1
    ext η; exact (degenerateCoordCLM_apply k η).symm
  have hcomp := h1.comp_hasFDerivAt ξ h2
  have heq :
      (fun η : Fin (m + 1) → ℝ => degenerateEntropyTerm u a η k) =
        fun η : Fin (m + 1) → ℝ =>
          (u k.succ - u k.castSucc) * (degeneratePhaseCoord η k) ^ 2 / 4 := by
    ext η; exact degenerateEntropyTerm_of_eq_zero u a η hk0
  rw [heq]
  exact hcomp

/-- The Fréchet derivative of the $k$-th summand `degenerateEntropyTerm u a · k` at $\bar\xi$. -/
def degenerateTermFDeriv {m : ℕ} (u : Fin (m + 3) → ℝ) (a : Fin (m + 2) → ℝ)
    (ξ : Fin (m + 1) → ℝ) (k : Fin (m + 2)) : (Fin (m + 1) → ℝ) →L[ℝ] ℝ :=
  if a k = 0 then
    ((u k.succ - u k.castSucc) * degeneratePhaseCoord ξ k / 2) • degenerateCoordCLM k
  else
    (-(a k) ^ 2 * (u k.succ - u k.castSucc) /
        (rightPhaseErf a ξ k - leftPhaseErf a ξ k)) •
      (rightPhaseFDeriv a ξ k - leftPhaseFDeriv a ξ k)

/-- Fréchet differentiability of `degenerateEntropyTerm u a · k` at any
$\bar\xi \in \mathrm{degeneratePhaseDomain}\,a$. -/
theorem hasFDerivAt_degenerateEntropyTerm {m : ℕ} (u : Fin (m + 3) → ℝ)
    {a : Fin (m + 2) → ℝ} (ha : ∀ k, 0 ≤ a k)
    {ξ : Fin (m + 1) → ℝ} (hξ : ξ ∈ degeneratePhaseDomain a) (k : Fin (m + 2)) :
    HasFDerivAt (fun η : Fin (m + 1) → ℝ => degenerateEntropyTerm u a η k)
      (degenerateTermFDeriv u a ξ k) ξ := by
  dsimp only [degenerateTermFDeriv]
  split_ifs with hk0
  · exact hasFDerivAt_degenerateEntropyTerm_of_eq_zero u a ξ hk0
  · have hdiff : HasFDerivAt (fun η : Fin (m + 1) → ℝ => rightPhaseErf a η k - leftPhaseErf a η k)
        (rightPhaseFDeriv a ξ k - leftPhaseFDeriv a ξ k) ξ :=
      (hasFDerivAt_rightPhaseErf a ξ k).sub (hasFDerivAt_leftPhaseErf a ξ k)
    have hpos := phaseErfDiff_pos_of_mem_degeneratePhaseDomain ha hξ hk0
    have hlog := hdiff.log hpos.ne'
    have heq : (fun η : Fin (m + 1) → ℝ => degenerateEntropyTerm u a η k) =
        fun η => (-(a k) ^ 2 * (u k.succ - u k.castSucc)) *
          Real.log (rightPhaseErf a η k - leftPhaseErf a η k) := by
      ext η; rw [degenerateEntropyTerm_of_ne_zero u a η hk0, phaseEntropyTerm_def]
    rw [heq]
    refine (hlog.const_mul (-(a k) ^ 2 * (u k.succ - u k.castSucc))).congr_fderiv ?_
    ext v
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    ring

/-- Fréchet differentiability of `degenerateEntropy u a` at any
$\bar\xi \in \mathrm{degeneratePhaseDomain}\,a$. -/
theorem hasFDerivAt_degenerateEntropy {m : ℕ} (u : Fin (m + 3) → ℝ)
    {a : Fin (m + 2) → ℝ} (ha : ∀ k, 0 ≤ a k)
    {ξ : Fin (m + 1) → ℝ} (hξ : ξ ∈ degeneratePhaseDomain a) :
    HasFDerivAt (degenerateEntropy u a)
      (∑ k : Fin (m + 2), degenerateTermFDeriv u a ξ k) ξ := by
  have hsum := HasFDerivAt.sum (u := (Finset.univ : Finset (Fin (m + 2))))
    fun k _ => hasFDerivAt_degenerateEntropyTerm u ha hξ k
  convert hsum using 1
  ext η
  simp [degenerateEntropy_def]

/-- When all inner intervals have positive diffusion ($a_k > 0$ for $0 < k < n$, allowing boundary
degeneration $a_0 = 0$ or $a_n = 0$, `main.tex`, lines 134–145), the Fréchet derivative of
`degenerateEntropy u a` at $\bar\xi \in \Omega$ has components
`degenerateEntropyPartial u a ξ i`. -/
theorem hasFDerivAt_degenerateEntropy_of_inner_pos {m : ℕ} (u : Fin (m + 3) → ℝ)
    {a : Fin (m + 2) → ℝ} (ha : ∀ k, 0 ≤ a k)
    (hinner : ∀ j : Fin m, 0 < a j.castSucc.succ)
    {ξ : Fin (m + 1) → ℝ} (hξ : ξ ∈ orderedPhaseDomain (m + 1)) :
    HasFDerivAt (degenerateEntropy u a)
      (∑ i : Fin (m + 1), degenerateEntropyPartial u a ξ i • coordProj i) ξ := by
  have hξ' : ξ ∈ degeneratePhaseDomain a := by
    rwa [degeneratePhaseDomain_eq_orderedPhaseDomain_of_inner_pos hinner]
  refine (hasFDerivAt_degenerateEntropy u ha hξ').congr_fderiv ?_
  ext v
  simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  let R : Fin (m + 1) → ℝ := fun i =>
    (if a i.castSucc = 0 then (u i.castSucc.succ - u i.castSucc.castSucc) * ξ i / 2
     else -(a i.castSucc * (u i.castSucc.succ - u i.castSucc.castSucc) *
       deriv heatError (ξ i / a i.castSucc) /
       (rightPhaseErf a ξ i.castSucc - leftPhaseErf a ξ i.castSucc))) * v i
  let L : Fin (m + 1) → ℝ := fun i =>
    (if a i.succ = 0 then (u i.succ.succ - u i.succ.castSucc) * ξ i / 2
     else a i.succ * (u i.succ.succ - u i.succ.castSucc) *
       deriv heatError (ξ i / a i.succ) /
       (rightPhaseErf a ξ i.succ - leftPhaseErf a ξ i.succ)) * v i
  have hterm : ∀ k : Fin (m + 2),
      degenerateTermFDeriv u a ξ k v =
        Fin.lastCases (0 : ℝ) R k + Fin.cases (0 : ℝ) L k := by
    intro k
    dsimp only [degenerateTermFDeriv]
    by_cases hk0 : a k = 0
    · simp only [hk0, ↓reduceIte, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      induction k using Fin.cases with
      | zero =>
        have h0 : Fin.lastCases (0 : ℝ) R 0 = R 0 :=
          Fin.lastCases_castSucc (0 : Fin (m + 1))
        rw [Fin.cases_zero, add_zero, h0]
        dsimp only [R]
        change ((u (0 : Fin (m + 2)).succ - u (0 : Fin (m + 2)).castSucc) *
            degeneratePhaseCoord ξ 0 / 2) * degenerateCoordCLM 0 v =
          (if a 0 = 0 then (u (0 : Fin (m + 2)).succ - u (0 : Fin (m + 2)).castSucc) * ξ 0 / 2
           else -(a 0 * (u (0 : Fin (m + 2)).succ - u (0 : Fin (m + 2)).castSucc) *
             deriv heatError (ξ 0 / a 0) /
             (rightPhaseErf a ξ 0 - leftPhaseErf a ξ 0))) * v 0
        simp only [hk0, ↓reduceIte, degenerateCoordCLM_zero_left,
          ContinuousLinearMap.proj_apply, degeneratePhaseCoord_zero_left]
      | succ i =>
        rw [Fin.cases_succ]
        induction i using Fin.lastCases with
        | last =>
          have hlast : Fin.lastCases (0 : ℝ) R (Fin.last m).succ = (0 : ℝ) := by
            have hEq : (Fin.last m).succ = Fin.last (m + 1) := by ext; simp
            rw [hEq, Fin.lastCases_last]
          rw [hlast, zero_add]
          dsimp only [L]
          simp only [hk0, ↓reduceIte, degenerateCoordCLM_succ,
            ContinuousLinearMap.proj_apply, degeneratePhaseCoord_succ]
        | cast j =>
          exact absurd hk0 (hinner j).ne'
    · simp only [hk0, ↓reduceIte, FunLike.coe_smul, FunLike.coe_sub,
        Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      have hR_k : (-(a k) ^ 2 * (u k.succ - u k.castSucc) /
          (rightPhaseErf a ξ k - leftPhaseErf a ξ k)) * rightPhaseFDeriv a ξ k v =
          Fin.lastCases (0 : ℝ) R k := by
        induction k using Fin.lastCases with
        | last => simp [rightPhaseFDeriv_last]
        | cast i =>
          rw [Fin.lastCases_castSucc, rightPhaseFDeriv_castSucc]
          simp only [R, hk0, ↓reduceIte, FunLike.coe_smul, Pi.smul_apply,
            ContinuousLinearMap.proj_apply, smul_eq_mul]
          field_simp [hk0]
      have hL_k : (-(a k) ^ 2 * (u k.succ - u k.castSucc) /
          (rightPhaseErf a ξ k - leftPhaseErf a ξ k)) * (-leftPhaseFDeriv a ξ k v) =
          Fin.cases (0 : ℝ) L k := by
        induction k using Fin.cases with
        | zero => simp [leftPhaseFDeriv_zero]
        | succ i =>
          rw [Fin.cases_succ, leftPhaseFDeriv_succ]
          simp only [L, hk0, ↓reduceIte, FunLike.coe_smul, Pi.smul_apply,
            ContinuousLinearMap.proj_apply, smul_eq_mul]
          field_simp [hk0]
      linarith
  have hsumR : (∑ k : Fin (m + 2), Fin.lastCases (0 : ℝ) R k) = ∑ i : Fin (m + 1), R i := by
    rw [Fin.sum_univ_castSucc, Fin.lastCases_last, add_zero]
    exact Finset.sum_congr rfl fun i _ => Fin.lastCases_castSucc i
  have hsumL : (∑ k : Fin (m + 2), Fin.cases (0 : ℝ) L k) = ∑ i : Fin (m + 1), L i := by
    rw [Fin.sum_univ_succ, Fin.cases_zero, zero_add]
    exact Finset.sum_congr rfl fun i _ => Fin.cases_succ i
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, hsumR, hsumL, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only [R, L]
  rw [degenerateEntropyPartial_def]
  split_ifs <;> ring

/-- When all inner intervals are nondegenerate ($a_k > 0$ for $0 < k < n$), vanishing of the
Fréchet derivative $\nabla E(\bar\xi) = 0$ on $\Omega$ is equivalent to
`∀ i, degenerateEntropyPartial u a ξ i = 0` (`main.tex`, line 144). -/
theorem fderiv_degenerateEntropy_eq_zero_iff {m : ℕ} (u : Fin (m + 3) → ℝ)
    {a : Fin (m + 2) → ℝ} (ha : ∀ k, 0 ≤ a k)
    (hinner : ∀ j : Fin m, 0 < a j.castSucc.succ)
    {ξ : Fin (m + 1) → ℝ} (hξ : ξ ∈ orderedPhaseDomain (m + 1)) :
    fderiv ℝ (degenerateEntropy u a) ξ = 0 ↔
      ∀ i : Fin (m + 1), degenerateEntropyPartial u a ξ i = 0 := by
  rw [(hasFDerivAt_degenerateEntropy_of_inner_pos u ha hinner hξ).fderiv]
  constructor
  · intro h i
    have hi := ContinuousLinearMap.ext_iff.1 h (Pi.single i 1)
    simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, zero_apply] at hi
    rw [Finset.sum_eq_single i] at hi
    · simpa using hi
    · intro j _ hji
      simp [Pi.single_eq_of_ne hji]
    · intro hi_abs
      exact absurd (Finset.mem_univ i) hi_abs
  · intro h
    ext v
    simp [h]

/-- The merged perturbation direction $e_{j.\mathrm{castSucc}} + e_{j.\mathrm{succ}}$ moving
adjacent identified coordinates $\xi_k = \xi_{k+1}$ together across an inner degenerate interval
$k = j + 1$ (`main.tex`, lines 147–158). -/
def mergedCoordDir {m : ℕ} (j : Fin m) (i : Fin (m + 1)) : ℝ :=
  if i = j.castSucc ∨ i = j.succ then 1 else 0

@[simp]
theorem mergedCoordDir_castSucc {m : ℕ} (j : Fin m) :
    mergedCoordDir j j.castSucc = 1 := by
  simp [mergedCoordDir]

@[simp]
theorem mergedCoordDir_succ {m : ℕ} (j : Fin m) :
    mergedCoordDir j j.succ = 1 := by
  simp [mergedCoordDir]

theorem mergedCoordDir_of_ne {m : ℕ} (j : Fin m) {i : Fin (m + 1)}
    (h1 : i ≠ j.castSucc) (h2 : i ≠ j.succ) :
    mergedCoordDir j i = 0 := by
  simp [mergedCoordDir, h1, h2]

/-- Evaluating the Fréchet derivative of `degenerateEntropy u a` along `mergedCoordDir j` for an
inner degenerate interval $a_{j+1} = 0$ with positive adjacent diffusions $a_j > 0$ and
$a_{j+2} > 0$ yields `mergedInnerEntropyPartial u a ξ j`. -/
theorem degenerateEntropyFDeriv_mergedCoordDir {m : ℕ} (u : Fin (m + 3) → ℝ)
    {a : Fin (m + 2) → ℝ} (ξ : Fin (m + 1) → ℝ)
    (j : Fin m) (hk0 : a j.castSucc.succ = 0)
    (hk_prev : 0 < a j.castSucc.castSucc) (hk_next : 0 < a j.succ.succ) :
    (∑ k : Fin (m + 2), degenerateTermFDeriv u a ξ k) (mergedCoordDir j) =
      mergedInnerEntropyPartial u a ξ j := by
  simp only [FunLike.coe_sum, Finset.sum_apply]
  let R' : Fin (m + 1) → ℝ := fun i =>
    (if a i.castSucc = 0 then 0
     else -(a i.castSucc * (u i.castSucc.succ - u i.castSucc.castSucc) *
       deriv heatError (ξ i / a i.castSucc) /
       (rightPhaseErf a ξ i.castSucc - leftPhaseErf a ξ i.castSucc))) * mergedCoordDir j i
  let L' : Fin (m + 1) → ℝ := fun i =>
    (if a i.succ = 0 then (u i.succ.succ - u i.succ.castSucc) * ξ i / 2
     else a i.succ * (u i.succ.succ - u i.succ.castSucc) *
       deriv heatError (ξ i / a i.succ) /
       (rightPhaseErf a ξ i.succ - leftPhaseErf a ξ i.succ)) * mergedCoordDir j i
  have hterm : ∀ k : Fin (m + 2),
      degenerateTermFDeriv u a ξ k (mergedCoordDir j) =
        Fin.lastCases (0 : ℝ) R' k + Fin.cases (0 : ℝ) L' k := by
    intro k
    dsimp only [degenerateTermFDeriv]
    by_cases hka : a k = 0
    · simp only [hka, ↓reduceIte, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      have hR'_zero : Fin.lastCases (0 : ℝ) R' k = (0 : ℝ) := by
        induction k using Fin.lastCases with
        | last => exact Fin.lastCases_last
        | cast i =>
          rw [Fin.lastCases_castSucc]
          simp [R', hka]
      rw [hR'_zero, zero_add]
      induction k using Fin.cases with
      | zero =>
        rw [Fin.cases_zero, degenerateCoordCLM_zero_left, ContinuousLinearMap.proj_apply]
        have h0_ne_cast : (0 : Fin (m + 1)) ≠ j.castSucc := by
          intro hEq
          have h0_cast : (0 : Fin (m + 2)) = j.castSucc.castSucc := by
            ext; simpa [Fin.ext_iff] using hEq
          rw [h0_cast] at hka
          exact hk_prev.ne' hka
        have h0_ne_succ : (0 : Fin (m + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
        rw [mergedCoordDir_of_ne j h0_ne_cast h0_ne_succ, mul_zero]
      | succ i =>
        rw [Fin.cases_succ, degenerateCoordCLM_succ, ContinuousLinearMap.proj_apply,
          degeneratePhaseCoord_succ]
        simp [L', hka]
    · simp only [hka, ↓reduceIte, FunLike.coe_smul, FunLike.coe_sub,
        Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      have hR_k : (-(a k) ^ 2 * (u k.succ - u k.castSucc) /
          (rightPhaseErf a ξ k - leftPhaseErf a ξ k)) *
          rightPhaseFDeriv a ξ k (mergedCoordDir j) = Fin.lastCases (0 : ℝ) R' k := by
        induction k using Fin.lastCases with
        | last => simp [rightPhaseFDeriv_last]
        | cast i =>
          rw [Fin.lastCases_castSucc, rightPhaseFDeriv_castSucc]
          simp only [R', hka, ↓reduceIte, FunLike.coe_smul, Pi.smul_apply,
            ContinuousLinearMap.proj_apply, smul_eq_mul]
          field_simp [hka]
      have hL_k : (-(a k) ^ 2 * (u k.succ - u k.castSucc) /
          (rightPhaseErf a ξ k - leftPhaseErf a ξ k)) *
          (-leftPhaseFDeriv a ξ k (mergedCoordDir j)) = Fin.cases (0 : ℝ) L' k := by
        induction k using Fin.cases with
        | zero => simp [leftPhaseFDeriv_zero]
        | succ i =>
          rw [Fin.cases_succ, leftPhaseFDeriv_succ]
          simp only [L', hka, ↓reduceIte, FunLike.coe_smul, Pi.smul_apply,
            ContinuousLinearMap.proj_apply, smul_eq_mul]
          field_simp [hka]
      linarith
  have hsumR' : (∑ k : Fin (m + 2), Fin.lastCases (0 : ℝ) R' k) = ∑ i : Fin (m + 1), R' i := by
    rw [Fin.sum_univ_castSucc, Fin.lastCases_last, add_zero]
    exact Finset.sum_congr rfl fun i _ => Fin.lastCases_castSucc i
  have hsumL' : (∑ k : Fin (m + 2), Fin.cases (0 : ℝ) L' k) = ∑ i : Fin (m + 1), L' i := by
    rw [Fin.sum_univ_succ, Fin.cases_zero, zero_add]
    exact Finset.sum_congr rfl fun i _ => Fin.cases_succ i
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, hsumR', hsumL', ← Finset.sum_add_distrib]
  have hne_pair : j.castSucc ≠ j.succ := by
    intro hEq
    have hval := congrArg Fin.val hEq
    dsimp at hval
    omega
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j.castSucc)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hne_pair.symm, Finset.mem_univ j.succ⟩)]
  have hrest : ∑ i ∈ (Finset.univ.erase j.castSucc).erase j.succ, (R' i + L' i) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi1 : i ≠ j.succ := (Finset.mem_erase.1 hi).1
    have hi2 : i ≠ j.castSucc := (Finset.mem_erase.1 (Finset.mem_erase.1 hi).2).1
    dsimp only [R', L']
    rw [mergedCoordDir_of_ne j hi2 hi1]
    ring
  rw [hrest, add_zero]
  have hcast_eq : j.succ.castSucc = j.castSucc.succ := by ext; simp
  dsimp only [R', L']
  rw [mergedCoordDir_castSucc, mergedCoordDir_succ, hcast_eq, mergedInnerEntropyPartial_def]
  simp only [hk_prev.ne', hk0, hk_next.ne', ↓reduceIte]
  ring

/-- For an inner degenerate interval $a_{j+1} = 0$ with positive adjacent diffusion coefficients
$a_j > 0$ and $a_{j+2} > 0$, the directional derivative of `degenerateEntropy u a` at
$\bar\xi \in \mathrm{degeneratePhaseDomain}\,a$ along the merged variation
$t \mapsto \bar\xi + t\,(e_{j.\mathrm{castSucc}} + e_{j.\mathrm{succ}})$ equals
`mergedInnerEntropyPartial u a ξ j` (`main.tex`, lines 147–158). -/
theorem hasDerivAt_degenerateEntropy_mergedCoordDir {m : ℕ} (u : Fin (m + 3) → ℝ)
    {a : Fin (m + 2) → ℝ} (ha : ∀ k, 0 ≤ a k)
    {ξ : Fin (m + 1) → ℝ} (hξ : ξ ∈ degeneratePhaseDomain a)
    (j : Fin m) (hk0 : a j.castSucc.succ = 0)
    (hk_prev : 0 < a j.castSucc.castSucc) (hk_next : 0 < a j.succ.succ) :
    HasDerivAt (fun t : ℝ => degenerateEntropy u a (ξ + t • mergedCoordDir j))
      (mergedInnerEntropyPartial u a ξ j) 0 := by
  have hline : HasDerivAt (fun t : ℝ => ξ + t • mergedCoordDir j) (mergedCoordDir j) 0 := by
    have h1 := ((hasDerivAt_id (0 : ℝ)).smul_const (mergedCoordDir j)).const_add ξ
    simpa using h1
  have hpt : ξ + (0 : ℝ) • mergedCoordDir j = ξ := by simp
  have hf : HasFDerivAt (degenerateEntropy u a)
      (∑ k : Fin (m + 2), degenerateTermFDeriv u a ξ k) (ξ + (0 : ℝ) • mergedCoordDir j) := by
    rw [hpt]
    exact hasFDerivAt_degenerateEntropy u ha hξ
  refine (hf.comp_hasDerivAt 0 hline).congr_deriv ?_
  exact degenerateEntropyFDeriv_mergedCoordDir u ξ j hk0 hk_prev hk_next

/-! ### Constrained tangent subspace and first-order optimality (`main.tex`, lines 134–160) -/

/-- The constrained tangent subspace of `degeneratePhaseDomain a`: perturbation directions
$v \in \mathbb{R}^{m+1}$ preserving every inner merged-coordinate equality
$v_j = v_{j+1}$ whenever $a_{j+1} = 0$ (`main.tex`, lines 153–158). -/
def degenerateTangentSubspace {m : ℕ} (a : Fin (m + 2) → ℝ) : Set (Fin (m + 1) → ℝ) :=
  {v : Fin (m + 1) → ℝ | ∀ j : Fin m, a j.castSucc.succ = 0 → v j.castSucc = v j.succ}

theorem degenerateTangentSubspace_def {m : ℕ} (a : Fin (m + 2) → ℝ) :
    degenerateTangentSubspace a =
      {v : Fin (m + 1) → ℝ | ∀ j : Fin m, a j.castSucc.succ = 0 → v j.castSucc = v j.succ} := by
  rfl

@[simp]
theorem mem_degenerateTangentSubspace_iff {m : ℕ} {a : Fin (m + 2) → ℝ}
    {v : Fin (m + 1) → ℝ} :
    v ∈ degenerateTangentSubspace a ↔
      ∀ j : Fin m, a j.castSucc.succ = 0 → v j.castSucc = v j.succ :=
  Iff.rfl

/-- Differences of any two points in `degeneratePhaseDomain a` lie in
`degenerateTangentSubspace a`. -/
theorem sub_mem_degenerateTangentSubspace {m : ℕ} {a : Fin (m + 2) → ℝ}
    {ξ η : Fin (m + 1) → ℝ} (hξ : ξ ∈ degeneratePhaseDomain a)
    (hη : η ∈ degeneratePhaseDomain a) :
    η - ξ ∈ degenerateTangentSubspace a := by
  intro j hk0
  have h1 := (mem_degeneratePhaseDomain_iff.1 hη) j
  have h2 := (mem_degeneratePhaseDomain_iff.1 hξ) j
  simp only [hk0, ↓reduceIte] at h1 h2
  simp only [Pi.sub_apply, h1, h2]

/-- Every tangent direction $v \in \mathrm{degenerateTangentSubspace}\,a$ from
$\bar\xi \in \mathrm{degeneratePhaseDomain}\,a$ stays inside `degeneratePhaseDomain a` for
sufficiently small $|t| < \varepsilon$. -/
theorem exists_add_smul_mem_degeneratePhaseDomain {m : ℕ} {a : Fin (m + 2) → ℝ}
    {ξ : Fin (m + 1) → ℝ} (hξ : ξ ∈ degeneratePhaseDomain a)
    {v : Fin (m + 1) → ℝ} (hv : v ∈ degenerateTangentSubspace a) :
    ∃ ε > 0, ∀ t : ℝ, |t| < ε → ξ + t • v ∈ degeneratePhaseDomain a := by
  let gap : Fin m → ℝ := fun j =>
    if a j.castSucc.succ = 0 then 1
    else (ξ j.succ - ξ j.castSucc) / (|v j.castSucc - v j.succ| + 1)
  have hgap_pos : ∀ j : Fin m, 0 < gap j := by
    intro j
    dsimp only [gap]
    split_ifs with hk0
    · exact zero_lt_one
    · have hj := (mem_degeneratePhaseDomain_iff.1 hξ) j
      simp only [hk0, ↓reduceIte] at hj
      exact div_pos (sub_pos.2 hj) (by positivity)
  let S : Finset ℝ := insert (1 : ℝ) (Finset.univ.image gap)
  have hS_ne : S.Nonempty := Finset.insert_nonempty _ _
  let ε : ℝ := S.min' hS_ne
  have hε_pos : 0 < ε := by
    rw [Finset.lt_min'_iff]
    intro y hy
    rcases Finset.mem_insert.1 hy with rfl | hy'
    · exact zero_lt_one
    · rcases Finset.mem_image.1 hy' with ⟨j, _, rfl⟩
      exact hgap_pos j
  refine ⟨ε, hε_pos, fun t ht => mem_degeneratePhaseDomain_iff.2 fun j => ?_⟩
  have hε_le : ε ≤ gap j :=
    Finset.min'_le S (gap j)
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
  split_ifs with hk0
  · have hξj := (mem_degeneratePhaseDomain_iff.1 hξ) j
    simp only [hk0, ↓reduceIte] at hξj
    have hvj := hv j hk0
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hξj, hvj]
  · have hξj := (mem_degeneratePhaseDomain_iff.1 hξ) j
    simp only [hk0, ↓reduceIte] at hξj
    have hgap_j : gap j = (ξ j.succ - ξ j.castSucc) / (|v j.castSucc - v j.succ| + 1) := by
      simp [gap, hk0]
    have ht_lt : |t| < (ξ j.succ - ξ j.castSucc) / (|v j.castSucc - v j.succ| + 1) := by
      rw [← hgap_j]
      exact ht.trans_le hε_le
    have hdenom_pos : 0 < |v j.castSucc - v j.succ| + 1 := by positivity
    have hmul : |t| * (|v j.castSucc - v j.succ| + 1) < ξ j.succ - ξ j.castSucc :=
      (lt_div_iff₀ hdenom_pos).1 ht_lt
    have habs_le : t * (v j.castSucc - v j.succ) ≤ |t| * |v j.castSucc - v j.succ| := by
      calc
        t * (v j.castSucc - v j.succ) ≤ |t * (v j.castSucc - v j.succ)| := le_abs_self _
        _ = |t| * |v j.castSucc - v j.succ| := abs_mul _ _
    have hstrict : t * (v j.castSucc - v j.succ) < ξ j.succ - ξ j.castSucc := by
      nlinarith [abs_nonneg t]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith

/-- Exact first-order optimality characterization of global minimizers of `degenerateEntropy u a`
on `degeneratePhaseDomain a` (`main.tex`, lines 144 and 153–159): $\bar\xi$ minimizes $E$ on
`degeneratePhaseDomain a` if and only if its Fréchet derivative vanishes on every feasible tangent
direction $v \in \mathrm{degenerateTangentSubspace}\,a$. -/
theorem isMinOn_degenerateEntropy_iff_tangent_zero {m : ℕ} {u : Fin (m + 3) → ℝ}
    (hu : StrictMono u) {a : Fin (m + 2) → ℝ} (ha : ∀ k, 0 ≤ a k)
    {ξ : Fin (m + 1) → ℝ} (hξ : ξ ∈ degeneratePhaseDomain a) :
    IsMinOn (degenerateEntropy u a) (degeneratePhaseDomain a) ξ ↔
      ∀ v ∈ degenerateTangentSubspace a,
        (∑ k : Fin (m + 2), degenerateTermFDeriv u a ξ k) v = 0 := by
  constructor
  · intro hmin v hv
    obtain ⟨ε, hε, hmem⟩ := exists_add_smul_mem_degeneratePhaseDomain hξ hv
    have hloc : IsLocalMin (fun t : ℝ => degenerateEntropy u a (ξ + t • v)) 0 := by
      rw [IsLocalMin, IsMinFilter]
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with t ht
      have ht_abs : |t| < ε := by simpa [Real.dist_eq] using ht
      have h0 : ξ + (0 : ℝ) • v = ξ := by simp
      rw [h0]
      exact hmin (hmem t ht_abs)
    have hline : HasDerivAt (fun t : ℝ => ξ + t • v) v (0 : ℝ) := by
      have h1 := ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add ξ
      simpa using h1
    have hpt : ξ + (0 : ℝ) • v = ξ := by simp
    have hf : HasFDerivAt (degenerateEntropy u a)
        (∑ k : Fin (m + 2), degenerateTermFDeriv u a ξ k) (ξ + (0 : ℝ) • v) := by
      rw [hpt]
      exact hasFDerivAt_degenerateEntropy u ha hξ
    have hcomp := hf.comp_hasDerivAt (0 : ℝ) hline
    rw [← hcomp.deriv]
    exact hloc.deriv_eq_zero
  · intro hcrit η hη
    change degenerateEntropy u a ξ ≤ degenerateEntropy u a η
    have hv : η - ξ ∈ degenerateTangentSubspace a := sub_mem_degenerateTangentSubspace hξ hη
    have hzero : (∑ k : Fin (m + 2), degenerateTermFDeriv u a ξ k) (η - ξ) = 0 :=
      hcrit (η - ξ) hv
    have hline : HasDerivAt (fun t : ℝ => ξ + t • (η - ξ)) (η - ξ) (0 : ℝ) := by
      have h1 := ((hasDerivAt_id (0 : ℝ)).smul_const (η - ξ)).const_add ξ
      simpa using h1
    have hpt : ξ + (0 : ℝ) • (η - ξ) = ξ := by simp
    have hf : HasFDerivAt (degenerateEntropy u a)
        (∑ k : Fin (m + 2), degenerateTermFDeriv u a ξ k) (ξ + (0 : ℝ) • (η - ξ)) := by
      rw [hpt]
      exact hasFDerivAt_degenerateEntropy u ha hξ
    have hdir : HasDerivAt (fun t : ℝ => degenerateEntropy u a (ξ + t • (η - ξ))) 0 0 :=
      (hf.comp_hasDerivAt (0 : ℝ) hline).congr_deriv hzero
    have hconv := (strictConvexOn_degenerateEntropy hu ha).convexOn
    have hslope : ∀ t ∈ Ioo (0 : ℝ) 1,
        (degenerateEntropy u a (ξ + t • (η - ξ)) - degenerateEntropy u a ξ) / t ≤
          degenerateEntropy u a η - degenerateEntropy u a ξ := by
      intro t ht
      have hcomb : (1 - t) • ξ + t • η = ξ + t • (η - ξ) := by
        ext j
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
      have hineq := hconv.2 hξ hη (sub_nonneg.2 ht.2.le) ht.1.le (sub_add_cancel 1 t)
      rw [hcomb] at hineq
      simp only [smul_eq_mul] at hineq
      rw [div_le_iff₀ ht.1]
      linarith
    have hlim : Tendsto
        (fun t : ℝ => (degenerateEntropy u a (ξ + t • (η - ξ)) - degenerateEntropy u a ξ) / t)
        (𝓝[>] 0) (𝓝 0) := by
      have h := hdir.tendsto_slope_zero_right
      simpa [smul_eq_mul, div_eq_inv_mul] using h
    have hle : 0 ≤ degenerateEntropy u a η - degenerateEntropy u a ξ := by
      refine le_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      exact hslope t ht
    linarith

/-- Any constrained critical point of `degenerateEntropy u a` on `degeneratePhaseDomain a`
(where the Fréchet derivative vanishes on `degenerateTangentSubspace a`) is a global minimizer
(`main.tex`, lines 144 and 159). -/
theorem isMinOn_degenerateEntropy_of_critical_point {m : ℕ} {u : Fin (m + 3) → ℝ}
    (hu : StrictMono u) {a : Fin (m + 2) → ℝ} (ha : ∀ k, 0 ≤ a k)
    {ξ : Fin (m + 1) → ℝ} (hξ : ξ ∈ degeneratePhaseDomain a)
    (hcrit : ∀ v ∈ degenerateTangentSubspace a,
      (∑ k : Fin (m + 2), degenerateTermFDeriv u a ξ k) v = 0) :
    IsMinOn (degenerateEntropy u a) (degeneratePhaseDomain a) ξ :=
  (isMinOn_degenerateEntropy_iff_tangent_zero hu ha hξ).2 hcrit

/-! ### Boundary-degenerate optimality and unique solvability (`main.tex`, lines 134–145) -/

/-- When all inner intervals are nondegenerate ($a_k > 0$ for $0 < k < n$, permitting boundary
degeneration $a_0 = 0$ or $a_n = 0$), global minimization of `degenerateEntropy u a` on $\Omega$ is
equivalent to $\nabla E(\bar\xi) = 0$ (`main.tex`, line 144). -/
theorem isMinOn_degenerateEntropy_iff_fderiv_zero_of_inner_pos {m : ℕ} {u : Fin (m + 3) → ℝ}
    (hu : StrictMono u) {a : Fin (m + 2) → ℝ} (ha : ∀ k, 0 ≤ a k)
    (hinner : ∀ j : Fin m, 0 < a j.castSucc.succ)
    {ξ : Fin (m + 1) → ℝ} (hξ : ξ ∈ orderedPhaseDomain (m + 1)) :
    IsMinOn (degenerateEntropy u a) (orderedPhaseDomain (m + 1)) ξ ↔
      fderiv ℝ (degenerateEntropy u a) ξ = 0 := by
  have hdom := degeneratePhaseDomain_eq_orderedPhaseDomain_of_inner_pos hinner
  have hξ' : ξ ∈ degeneratePhaseDomain a := by rwa [hdom]
  rw [← hdom, isMinOn_degenerateEntropy_iff_tangent_zero hu ha hξ',
    (hasFDerivAt_degenerateEntropy u ha hξ').fderiv]
  constructor
  · intro h
    ext v
    exact h v (fun j hj => absurd hj (hinner j).ne')
  · intro h v _
    simp [h]

/-- When all inner intervals are nondegenerate ($a_k > 0$ for $0 < k < n$), global minimization of
`degenerateEntropy u a` on $\Omega$ is equivalent to vanishing of every partial derivative
`degenerateEntropyPartial u a ξ i = 0` (`main.tex`, line 144). -/
theorem isMinOn_degenerateEntropy_iff_partials_zero_of_inner_pos {m : ℕ} {u : Fin (m + 3) → ℝ}
    (hu : StrictMono u) {a : Fin (m + 2) → ℝ} (ha : ∀ k, 0 ≤ a k)
    (hinner : ∀ j : Fin m, 0 < a j.castSucc.succ)
    {ξ : Fin (m + 1) → ℝ} (hξ : ξ ∈ orderedPhaseDomain (m + 1)) :
    IsMinOn (degenerateEntropy u a) (orderedPhaseDomain (m + 1)) ξ ↔
      ∀ i : Fin (m + 1), degenerateEntropyPartial u a ξ i = 0 := by
  rw [isMinOn_degenerateEntropy_iff_fderiv_zero_of_inner_pos hu ha hinner hξ,
    fderiv_degenerateEntropy_eq_zero_iff u ha hinner hξ]

/-- Existence and uniqueness of the solution to the boundary-degenerate system
`∀ i, degenerateEntropyPartial u a ξ₀ i = 0` on $\Omega$ when all inner intervals are
nondegenerate (`main.tex`, lines 134–145). -/
theorem existsUnique_degenerateEntropyPartial_zero_of_inner_pos {m : ℕ} {u : Fin (m + 3) → ℝ}
    (hu : StrictMono u) {a : Fin (m + 2) → ℝ} (ha : ∀ k, 0 ≤ a k)
    (hinner : ∀ j : Fin m, 0 < a j.castSucc.succ) :
    ∃! ξ₀, ξ₀ ∈ orderedPhaseDomain (m + 1) ∧
      ∀ i : Fin (m + 1), degenerateEntropyPartial u a ξ₀ i = 0 := by
  have hdom := degeneratePhaseDomain_eq_orderedPhaseDomain_of_inner_pos hinner
  obtain ⟨ξ₀, ⟨hξ₀, hmin₀⟩, hunique⟩ := existsUnique_isMinOn_degenerateEntropy hu ha
  rw [hdom] at hξ₀ hmin₀
  refine ⟨ξ₀, ⟨hξ₀, (isMinOn_degenerateEntropy_iff_partials_zero_of_inner_pos hu ha hinner hξ₀).1
    hmin₀⟩, fun ξ ⟨hξ, hpart⟩ => ?_⟩
  have hmin : IsMinOn (degenerateEntropy u a) (degeneratePhaseDomain a) ξ := by
    rw [hdom]
    exact (isMinOn_degenerateEntropy_iff_partials_zero_of_inner_pos hu ha hinner hξ).2 hpart
  exact hunique ξ ⟨by rwa [hdom], hmin⟩

/-! ### Full $(n - l)$-equation degenerate Stefan and flux-balance system (`main.tex`,
lines 146–160) -/

/-- Predicate indicating that transition coordinate $i \in \{0, \dots, m\}$ does not belong to any
merged inner degenerate pair ($a_{j+1} = 0$). -/
def isUnmergedCoord {m : ℕ} (a : Fin (m + 2) → ℝ) (i : Fin (m + 1)) : Prop :=
  ∀ j : Fin m, a j.castSucc.succ = 0 → i ≠ j.castSucc ∧ i ≠ j.succ

/-- The complete $(n - l)$-equation degenerate Stefan / flux-balance system on
`degeneratePhaseDomain a` (`main.tex`, lines 134–160):
* at every inner degenerate interval $a_{j+1} = 0$, the merged strong discontinuity satisfies
  `innerDegenerateStefanJump u a ξ j`;
* at every unmerged transition coordinate $i$, `degenerateEntropyPartial u a ξ i = 0` (which
  reduces to `leftBoundaryStefanJump` when $i = 0, a_0 = 0$, to `rightBoundaryStefanJump` when
  $i = m, a_{m+1} = 0$, and to the flux-balance equation `\label{4}` when $a_i, a_{i+1} > 0$). -/
def degenerateStefanSystem {m : ℕ} (u : Fin (m + 3) → ℝ) (a : Fin (m + 2) → ℝ)
    (ξ : Fin (m + 1) → ℝ) : Prop :=
  (∀ j : Fin m, a j.castSucc.succ = 0 → innerDegenerateStefanJump u a ξ j) ∧
    (∀ i : Fin (m + 1), isUnmergedCoord a i → degenerateEntropyPartial u a ξ i = 0)

theorem degenerateStefanSystem_def {m : ℕ} (u : Fin (m + 3) → ℝ) (a : Fin (m + 2) → ℝ)
    (ξ : Fin (m + 1) → ℝ) :
    degenerateStefanSystem u a ξ ↔
      (∀ j : Fin m, a j.castSucc.succ = 0 → innerDegenerateStefanJump u a ξ j) ∧
        (∀ i : Fin (m + 1), isUnmergedCoord a i → degenerateEntropyPartial u a ξ i = 0) :=
  Iff.rfl

/-- Under adjacent distinctness $a_{k+1} \neq a_k$ (`main.tex`, line 52), an inner degenerate
interval $a_{j+1} = 0$ has strictly positive adjacent diffusion coefficients $a_j > 0$ and
$a_{j+2} > 0$. -/
private theorem inner_adjacent_pos_of_adj_ne {m : ℕ} {a : Fin (m + 2) → ℝ}
    (ha : ∀ k, 0 ≤ a k) (hadj : ∀ k : Fin (m + 1), a k.castSucc ≠ a k.succ)
    {j : Fin m} (hk0 : a j.castSucc.succ = 0) :
    0 < a j.castSucc.castSucc ∧ 0 < a j.succ.succ := by
  have hprev_ne : a j.castSucc.castSucc ≠ 0 := by
    intro h0
    have h := hadj j.castSucc
    rw [h0, hk0] at h
    exact h rfl
  have hnext_ne : a j.succ.succ ≠ 0 := by
    intro h0
    have h := hadj j.succ
    have hcast : j.succ.castSucc = j.castSucc.succ := by ext; simp
    rw [hcast, hk0, h0] at h
    exact h rfl
  exact ⟨lt_of_le_of_ne (ha _) (Ne.symm hprev_ne), lt_of_le_of_ne (ha _) (Ne.symm hnext_ne)⟩

/-- Under adjacent distinctness, `mergedCoordDir j` belongs to `degenerateTangentSubspace a`
whenever $a_{j+1} = 0$. -/
theorem mergedCoordDir_mem_degenerateTangentSubspace {m : ℕ} {a : Fin (m + 2) → ℝ}
    (hadj : ∀ k : Fin (m + 1), a k.castSucc ≠ a k.succ)
    {j : Fin m} (hk0 : a j.castSucc.succ = 0) :
    mergedCoordDir j ∈ degenerateTangentSubspace a := by
  intro j' hj'
  by_cases hEq : j' = j
  · subst hEq
    rw [mergedCoordDir_castSucc, mergedCoordDir_succ]
  · have h1 : j'.castSucc ≠ j.castSucc := fun h => hEq (Fin.ext (by simpa [Fin.ext_iff] using h))
    have h2 : j'.succ ≠ j.succ := fun h => hEq (Fin.ext (by simpa [Fin.ext_iff] using h))
    have h3 : j'.castSucc ≠ j.succ := by
      intro h
      have hcast : j.succ.castSucc = j.castSucc.succ := by ext; simp
      have hne := hadj j.succ
      have hEq_a : a j.succ.succ = a j'.castSucc.succ := by
        congr 1
        ext
        have hv := congrArg Fin.val h
        simp only [Fin.val_castSucc, Fin.val_succ] at hv ⊢
        omega
      rw [hcast, hk0, hEq_a, hj'] at hne
      exact hne rfl
    have h4 : j'.succ ≠ j.castSucc := by
      intro h
      have hne := hadj j'.succ
      have hcast : j'.succ.castSucc = j'.castSucc.succ := by ext; simp
      have hEq_a : a j'.succ.succ = a j.castSucc.succ := by
        congr 1
        ext
        have hv := congrArg Fin.val h
        simp only [Fin.val_castSucc, Fin.val_succ] at hv ⊢
        omega
      rw [hcast, hj', hEq_a, hk0] at hne
      exact hne rfl
    rw [mergedCoordDir_of_ne j h1 h3, mergedCoordDir_of_ne j h4 h2]

/-- For an unmerged coordinate $i$, the basis vector `Pi.single i 1` belongs to
`degenerateTangentSubspace a`. -/
theorem single_mem_degenerateTangentSubspace {m : ℕ} {a : Fin (m + 2) → ℝ}
    {i : Fin (m + 1)} (hi : isUnmergedCoord a i) :
    Pi.single i (1 : ℝ) ∈ degenerateTangentSubspace a := by
  intro j hj
  rcases hi j hj with ⟨h1, h2⟩
  rw [Pi.single_eq_of_ne h1.symm, Pi.single_eq_of_ne h2.symm]

/-- Evaluating the Fréchet derivative of `degenerateEntropy u a` at `Pi.single i 1` for an unmerged
coordinate $i$ yields `degenerateEntropyPartial u a ξ i`. -/
theorem degenerateEntropyFDeriv_single_eq_partial {m : ℕ} (u : Fin (m + 3) → ℝ)
    {a : Fin (m + 2) → ℝ} (ξ : Fin (m + 1) → ℝ) {i : Fin (m + 1)} (hi : isUnmergedCoord a i) :
    (∑ k : Fin (m + 2), degenerateTermFDeriv u a ξ k) (Pi.single i (1 : ℝ)) =
      degenerateEntropyPartial u a ξ i := by
  simp only [FunLike.coe_sum, Finset.sum_apply]
  have hne_cs : i.castSucc ≠ i.succ := by
    intro hEq
    have hv := congrArg Fin.val hEq
    dsimp at hv
    omega
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i.castSucc)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hne_cs.symm, Finset.mem_univ i.succ⟩)]
  have hrest :
      ∑ k ∈ (Finset.univ.erase i.castSucc).erase i.succ,
        degenerateTermFDeriv u a ξ k (Pi.single i (1 : ℝ)) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    have hk_ne_succ : k ≠ i.succ := (Finset.mem_erase.1 hk).1
    have hk_ne_cast : k ≠ i.castSucc := (Finset.mem_erase.1 (Finset.mem_erase.1 hk).2).1
    dsimp only [degenerateTermFDeriv]
    split_ifs with hk0
    · simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      induction k using Fin.cases with
      | zero =>
        rw [degenerateCoordCLM_zero_left, ContinuousLinearMap.proj_apply]
        have hi_ne0 : (0 : Fin (m + 1)) ≠ i := fun h =>
          hk_ne_cast (by ext; simpa [Fin.ext_iff] using h)
        rw [Pi.single_eq_of_ne hi_ne0, mul_zero]
      | succ r =>
        rw [degenerateCoordCLM_succ, ContinuousLinearMap.proj_apply]
        have hr_ne : r ≠ i := fun h => hk_ne_succ (congrArg Fin.succ h)
        rw [Pi.single_eq_of_ne hr_ne, mul_zero]
    · simp only [FunLike.coe_smul, FunLike.coe_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      have hR0 : rightPhaseFDeriv a ξ k (Pi.single i (1 : ℝ)) = 0 := by
        induction k using Fin.lastCases with
        | last => simp [rightPhaseFDeriv_last]
        | cast r =>
          rw [rightPhaseFDeriv_castSucc]
          have hr_ne : r ≠ i := fun h => hk_ne_cast (congrArg Fin.castSucc h)
          simp [Pi.single_eq_of_ne hr_ne]
      have hL0 : leftPhaseFDeriv a ξ k (Pi.single i (1 : ℝ)) = 0 := by
        induction k using Fin.cases with
        | zero => simp [leftPhaseFDeriv_zero]
        | succ r =>
          rw [leftPhaseFDeriv_succ]
          have hr_ne : r ≠ i := fun h => hk_ne_succ (congrArg Fin.succ h)
          simp [Pi.single_eq_of_ne hr_ne]
      rw [hR0, hL0, sub_self, mul_zero]
  rw [hrest, add_zero]
  have hterm_cast :
      degenerateTermFDeriv u a ξ i.castSucc (Pi.single i (1 : ℝ)) =
        -(if a i.castSucc = 0 then
          -((u i.castSucc.succ - u i.castSucc.castSucc) * ξ i / 2)
        else
          a i.castSucc * (u i.castSucc.succ - u i.castSucc.castSucc) *
            deriv heatError (ξ i / a i.castSucc) /
            (rightPhaseErf a ξ i.castSucc - leftPhaseErf a ξ i.castSucc)) := by
    dsimp only [degenerateTermFDeriv]
    split_ifs with h0
    · simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      induction i using Fin.cases with
      | zero =>
        have h0c : (0 : Fin (m + 1)).castSucc = (0 : Fin (m + 2)) := rfl
        rw [h0c, degenerateCoordCLM_zero_left, ContinuousLinearMap.proj_apply,
          degeneratePhaseCoord_zero_left, Pi.single_eq_same]
        ring
      | succ j =>
        have hj_eq : j.succ.castSucc = j.castSucc.succ := by ext; simp
        rw [hj_eq] at h0
        exact absurd rfl (hi j h0).2
    · simp only [FunLike.coe_smul, FunLike.coe_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
        rightPhaseFDeriv_castSucc, ContinuousLinearMap.proj_apply, Pi.single_eq_same]
      have hL0 : leftPhaseFDeriv a ξ i.castSucc (Pi.single i (1 : ℝ)) = 0 := by
        induction i using Fin.cases with
        | zero =>
          have h0c : (0 : Fin (m + 1)).castSucc = (0 : Fin (m + 2)) := rfl
          rw [h0c, leftPhaseFDeriv_zero]
          rfl
        | succ j =>
          have hj_eq : j.succ.castSucc = j.castSucc.succ := by ext; simp
          rw [hj_eq, leftPhaseFDeriv_succ]
          have hne_j : j.castSucc ≠ j.succ := by
            intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
          simp [Pi.single_eq_of_ne hne_j]
      rw [hL0, sub_zero]
      field_simp [h0]
  have hterm_succ :
      degenerateTermFDeriv u a ξ i.succ (Pi.single i (1 : ℝ)) =
        if a i.succ = 0 then
          (u i.succ.succ - u i.succ.castSucc) * ξ i / 2
        else
          a i.succ * (u i.succ.succ - u i.succ.castSucc) *
            deriv heatError (ξ i / a i.succ) /
            (rightPhaseErf a ξ i.succ - leftPhaseErf a ξ i.succ) := by
    dsimp only [degenerateTermFDeriv]
    split_ifs with h0
    · simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, degenerateCoordCLM_succ,
        ContinuousLinearMap.proj_apply, degeneratePhaseCoord_succ, Pi.single_eq_same, mul_one]
    · simp only [FunLike.coe_smul, FunLike.coe_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
        leftPhaseFDeriv_succ, ContinuousLinearMap.proj_apply, Pi.single_eq_same]
      have hR0 : rightPhaseFDeriv a ξ i.succ (Pi.single i (1 : ℝ)) = 0 := by
        induction i using Fin.lastCases with
        | last =>
          have hlast : (Fin.last m).succ = Fin.last (m + 1) := by ext; simp
          rw [hlast, rightPhaseFDeriv_last]
          rfl
        | cast j =>
          have hj_eq : j.castSucc.succ = j.succ.castSucc := by ext; simp
          rw [hj_eq, rightPhaseFDeriv_castSucc]
          have hne_j : j.succ ≠ j.castSucc := by
            intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
          simp [Pi.single_eq_of_ne hne_j]
      rw [hR0, zero_sub]
      field_simp [h0]
  rw [hterm_cast, hterm_succ, degenerateEntropyPartial_def]
  ring

/-- Basis decomposition of every tangent vector $v \in \mathrm{degenerateTangentSubspace}\,a$
into merged inner directions `mergedCoordDir j` ($a_{j+1} = 0$) and unmerged coordinate directions
`Pi.single i 1` (`main.tex`, lines 153–158). -/
theorem degenerateTangentSubspace_decomp {m : ℕ} {a : Fin (m + 2) → ℝ}
    (hadj : ∀ k : Fin (m + 1), a k.castSucc ≠ a k.succ)
    {v : Fin (m + 1) → ℝ} (hv : v ∈ degenerateTangentSubspace a) :
    v =
      (∑ j ∈ Finset.univ.filter (fun j : Fin m => a j.castSucc.succ = 0),
          v j.castSucc • mergedCoordDir j) +
      (∑ i ∈ Finset.univ.filter
          (fun i : Fin (m + 1) => ∀ j : Fin m, a j.castSucc.succ = 0 →
            i ≠ j.castSucc ∧ i ≠ j.succ),
          v i • Pi.single i (1 : ℝ)) := by
  ext r
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hr : ∀ j : Fin m, a j.castSucc.succ = 0 → r ≠ j.castSucc ∧ r ≠ j.succ
  · have hsum1 :
        ∑ j ∈ Finset.univ.filter (fun j : Fin m => a j.castSucc.succ = 0),
          v j.castSucc * mergedCoordDir j r = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hj0 : a j.castSucc.succ = 0 := (Finset.mem_filter.1 hj).2
      rcases hr j hj0 with ⟨h1, h2⟩
      rw [mergedCoordDir_of_ne j h1 h2, mul_zero]
    have hsum2 :
        ∑ i ∈ Finset.univ.filter
            (fun i : Fin (m + 1) => ∀ j : Fin m, a j.castSucc.succ = 0 →
              i ≠ j.castSucc ∧ i ≠ j.succ),
          v i * (Pi.single i (1 : ℝ) : Fin (m + 1) → ℝ) r = v r := by
      rw [Finset.sum_eq_single r]
      · simp
      · intro i _ hir
        simp [Pi.single_eq_of_ne hir.symm]
      · intro hnot
        exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ r, hr⟩) hnot
    rw [hsum1, hsum2, zero_add]
  · have hex : ∃ j : Fin m, a j.castSucc.succ = 0 ∧ (r = j.castSucc ∨ r = j.succ) := by
      push Not at hr
      rcases hr with ⟨j, hj0, h⟩
      refine ⟨j, hj0, ?_⟩
      by_cases h1 : r = j.castSucc
      · exact Or.inl h1
      · exact Or.inr (h h1)
    rcases hex with ⟨j₀, hj₀, hr_eq⟩
    have hsum2 :
        ∑ i ∈ Finset.univ.filter
            (fun i : Fin (m + 1) => ∀ j : Fin m, a j.castSucc.succ = 0 →
              i ≠ j.castSucc ∧ i ≠ j.succ),
          v i * (Pi.single i (1 : ℝ) : Fin (m + 1) → ℝ) r = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hir : r ≠ i := fun hEq => by
        subst hEq
        exact hr (Finset.mem_filter.1 hi).2
      rw [Pi.single_eq_of_ne hir, mul_zero]
    have hsum1 :
        ∑ j ∈ Finset.univ.filter (fun j : Fin m => a j.castSucc.succ = 0),
          v j.castSucc * mergedCoordDir j r = v r := by
      rw [Finset.sum_eq_single j₀]
      · rcases hr_eq with rfl | rfl
        · rw [mergedCoordDir_castSucc, mul_one]
        · rw [mergedCoordDir_succ, mul_one, hv j₀ hj₀]
      · intro j hj hjj₀
        have hj0 : a j.castSucc.succ = 0 := (Finset.mem_filter.1 hj).2
        have hne_c : r ≠ j.castSucc := by
          intro hEq
          rcases hr_eq with rfl | rfl
          · exact hjj₀ (Fin.ext (by simpa [Fin.ext_iff] using hEq.symm))
          · have hne := hadj j₀.succ
            have hcast : j₀.succ.castSucc = j₀.castSucc.succ := by ext; simp
            have hEq_a : a j₀.succ.succ = a j.castSucc.succ := by
              congr 1
              ext
              have hv' := congrArg Fin.val hEq
              simp only [Fin.val_castSucc, Fin.val_succ] at hv' ⊢
              omega
            rw [hcast, hj₀, hEq_a, hj0] at hne
            exact hne rfl
        have hne_s : r ≠ j.succ := by
          intro hEq
          rcases hr_eq with rfl | rfl
          · have hne := hadj j.succ
            have hcast : j.succ.castSucc = j.castSucc.succ := by ext; simp
            have hEq_a : a j.succ.succ = a j₀.castSucc.succ := by
              congr 1
              ext
              have hv' := congrArg Fin.val hEq
              simp only [Fin.val_castSucc, Fin.val_succ] at hv' ⊢
              omega
            rw [hcast, hj0, hEq_a, hj₀] at hne
            exact hne rfl
          · exact hjj₀ (Fin.ext (by simpa [Fin.ext_iff] using hEq.symm))
        rw [mergedCoordDir_of_ne j hne_c hne_s, mul_zero]
      · intro hnot
        exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ j₀, hj₀⟩) hnot
    rw [hsum1, hsum2, add_zero]

/-- **Main degenerate equivalence** (`main.tex`, lines 134–160): under adjacent distinctness
$a_{k+1} \neq a_k$ (`main.tex`, line 52), a point $\bar\xi \in \mathrm{degeneratePhaseDomain}\,a$
is a global minimizer of `degenerateEntropy u a` if and only if it solves the full
$(n - l)$-equation degenerate Stefan and flux-balance system `degenerateStefanSystem u a ξ`. -/
theorem isMinOn_degenerateEntropy_iff_degenerateStefanSystem {m : ℕ} {u : Fin (m + 3) → ℝ}
    (hu : StrictMono u) {a : Fin (m + 2) → ℝ} (ha : ∀ k, 0 ≤ a k)
    (hadj : ∀ k : Fin (m + 1), a k.castSucc ≠ a k.succ)
    {ξ : Fin (m + 1) → ℝ} (hξ : ξ ∈ degeneratePhaseDomain a) :
    IsMinOn (degenerateEntropy u a) (degeneratePhaseDomain a) ξ ↔
      degenerateStefanSystem u a ξ := by
  rw [isMinOn_degenerateEntropy_iff_tangent_zero hu ha hξ, degenerateStefanSystem_def]
  constructor
  · intro htan
    refine ⟨fun j hj0 => ?_, fun i hi => ?_⟩
    · rcases inner_adjacent_pos_of_adj_ne ha hadj hj0 with ⟨hprev, hnext⟩
      rw [← mergedInnerEntropyPartial_eq_zero_iff_innerDegenerateStefanJump,
        ← degenerateEntropyFDeriv_mergedCoordDir u ξ j hj0 hprev hnext]
      exact htan _ (mergedCoordDir_mem_degenerateTangentSubspace hadj hj0)
    · rw [← degenerateEntropyFDeriv_single_eq_partial u ξ hi]
      exact htan _ (single_mem_degenerateTangentSubspace hi)
  · rintro ⟨hinner_sys, hunmerged_sys⟩ v hv
    let L := ∑ k : Fin (m + 2), degenerateTermFDeriv u a ξ k
    change L v = 0
    rw [degenerateTangentSubspace_decomp hadj hv, map_add, map_sum, map_sum]
    have hsum1 :
        ∑ j ∈ Finset.univ.filter (fun j : Fin m => a j.castSucc.succ = 0),
          L (v j.castSucc • mergedCoordDir j) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hj0 : a j.castSucc.succ = 0 := (Finset.mem_filter.1 hj).2
      rcases inner_adjacent_pos_of_adj_ne ha hadj hj0 with ⟨hprev, hnext⟩
      rw [map_smul, smul_eq_mul]
      have hL_j : L (mergedCoordDir j) = 0 := by
        dsimp only [L]
        rw [degenerateEntropyFDeriv_mergedCoordDir u ξ j hj0 hprev hnext,
          mergedInnerEntropyPartial_eq_zero_iff_innerDegenerateStefanJump]
        exact hinner_sys j hj0
      rw [hL_j, mul_zero]
    have hsum2 :
        ∑ i ∈ Finset.univ.filter
            (fun i : Fin (m + 1) => ∀ j : Fin m, a j.castSucc.succ = 0 →
              i ≠ j.castSucc ∧ i ≠ j.succ),
          L (v i • Pi.single i (1 : ℝ)) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hi' : isUnmergedCoord a i := (Finset.mem_filter.1 hi).2
      rw [map_smul, smul_eq_mul]
      have hL_i : L (Pi.single i (1 : ℝ)) = 0 := by
        dsimp only [L]
        rw [degenerateEntropyFDeriv_single_eq_partial u ξ hi']
        exact hunmerged_sys i hi'
      rw [hL_i, mul_zero]
    rw [hsum1, hsum2, add_zero]

/-- **Existence and uniqueness for the general degenerate system** (`main.tex`, lines 153–160):
for strictly increasing $u_0 < \dots < u_{n+1}$ and nonnegative $a_k \ge 0$ with
$a_{k+1} \neq a_k$, there exists a unique $\bar\xi_0 \in \mathrm{degeneratePhaseDomain}\,a$
solving the $(n - l)$-equation degenerate Stefan / flux-balance system
`degenerateStefanSystem u a ξ₀`. -/
theorem existsUnique_degenerateStefanSystem {m : ℕ} {u : Fin (m + 3) → ℝ} (hu : StrictMono u)
    {a : Fin (m + 2) → ℝ} (ha : ∀ k, 0 ≤ a k)
    (hadj : ∀ k : Fin (m + 1), a k.castSucc ≠ a k.succ) :
    ∃! ξ₀, ξ₀ ∈ degeneratePhaseDomain a ∧ degenerateStefanSystem u a ξ₀ := by
  obtain ⟨ξ₀, ⟨hξ₀, hmin₀⟩, hunique⟩ := existsUnique_isMinOn_degenerateEntropy hu ha
  refine ⟨ξ₀, ⟨hξ₀, (isMinOn_degenerateEntropy_iff_degenerateStefanSystem hu ha hadj hξ₀).1 hmin₀⟩,
    fun ξ ⟨hξ, hsys⟩ =>
      hunique ξ ⟨hξ,
        (isMinOn_degenerateEntropy_iff_degenerateStefanSystem hu ha hadj hξ).2 hsys⟩⟩

/-- Every solution of `degenerateStefanSystem u a ξ` satisfies `leftBoundaryStefanJump u a ξ`
whenever $a_0 = 0$ and $a_{k+1} \neq a_k$ (`main.tex`, lines 134–136). -/
theorem leftBoundaryStefanJump_of_degenerateStefanSystem {m : ℕ} {u : Fin (m + 3) → ℝ}
    {a : Fin (m + 2) → ℝ} (hadj : ∀ k : Fin (m + 1), a k.castSucc ≠ a k.succ)
    (ha0 : a 0 = 0) {ξ : Fin (m + 1) → ℝ} (hsys : degenerateStefanSystem u a ξ) :
    leftBoundaryStefanJump u a ξ := by
  have ha1 : a 1 ≠ 0 := by
    intro h1
    have h := hadj 0
    have h0c : (0 : Fin (m + 1)).castSucc = (0 : Fin (m + 2)) := rfl
    have h0s : (0 : Fin (m + 1)).succ = (1 : Fin (m + 2)) := rfl
    rw [h0c, h0s, ha0, h1] at h
    exact h rfl
  have hunm : isUnmergedCoord a 0 := by
    intro j hj0
    refine ⟨?_, (Fin.succ_ne_zero j).symm⟩
    intro h0
    have h1 : j.castSucc.succ = (1 : Fin (m + 2)) := by
      ext
      have hv := congrArg Fin.val h0
      simp only [Fin.val_zero, Fin.val_castSucc, Fin.val_succ, Fin.val_one'] at hv ⊢
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    rw [h1] at hj0
    exact ha1 hj0
  exact (degenerateEntropyPartial_zero_eq_zero_iff_leftBoundaryStefanJump u ha0 ha1 ξ).1
    (hsys.2 0 hunm)

/-- Every solution of `degenerateStefanSystem u a ξ` satisfies `rightBoundaryStefanJump u a ξ`
whenever $a_{m+1} = 0$ and $a_{k+1} \neq a_k$ (`main.tex`, lines 138–140). -/
theorem rightBoundaryStefanJump_of_degenerateStefanSystem {m : ℕ} {u : Fin (m + 3) → ℝ}
    {a : Fin (m + 2) → ℝ} (hadj : ∀ k : Fin (m + 1), a k.castSucc ≠ a k.succ)
    (han : a (Fin.last (m + 1)) = 0) {ξ : Fin (m + 1) → ℝ} (hsys : degenerateStefanSystem u a ξ) :
    rightBoundaryStefanJump u a ξ := by
  have han1 : a (Fin.last m).castSucc ≠ 0 := by
    intro h1
    have h := hadj (Fin.last m)
    have hlast : (Fin.last m).succ = Fin.last (m + 1) := by ext; simp
    rw [hlast, h1, han] at h
    exact h rfl
  have hunm : isUnmergedCoord a (Fin.last m) := by
    intro j hj0
    refine ⟨?_, ?_⟩
    · intro hEq
      have hv := congrArg Fin.val hEq
      simp only [Fin.val_last, Fin.val_castSucc] at hv
      omega
    · intro hEq
      have hidx : j.castSucc.succ = (Fin.last m).castSucc := by
        ext
        have hv := congrArg Fin.val hEq
        simp only [Fin.val_last, Fin.val_castSucc, Fin.val_succ] at hv ⊢
        omega
      rw [hidx] at hj0
      exact han1 hj0
  exact (degenerateEntropyPartial_last_eq_zero_iff_rightBoundaryStefanJump u han han1 ξ).1
    (hsys.2 (Fin.last m) hunm)

/-- At any transition coordinate $i$ flanked by positive diffusions $a_i > 0$ and $a_{i+1} > 0$,
`degenerateStefanSystem u a ξ` reduces to the nondegenerate flux-balance equation `\label{4}` at
$i$. -/
theorem flux_balance_of_degenerateStefanSystem {m : ℕ} {u : Fin (m + 3) → ℝ}
    {a : Fin (m + 2) → ℝ} {ξ : Fin (m + 1) → ℝ} (hsys : degenerateStefanSystem u a ξ)
    {i : Fin (m + 1)} (hleft : a i.castSucc ≠ 0) (hright : a i.succ ≠ 0) :
    a i.succ * (u i.succ.succ - u i.succ.castSucc) *
        deriv heatError (ξ i / a i.succ) /
        (rightPhaseErf a ξ i.succ - leftPhaseErf a ξ i.succ) =
      a i.castSucc * (u i.castSucc.succ - u i.castSucc.castSucc) *
        deriv heatError (ξ i / a i.castSucc) /
        (rightPhaseErf a ξ i.castSucc - leftPhaseErf a ξ i.castSucc) := by
  have hunm : isUnmergedCoord a i := by
    intro j hj0
    refine ⟨?_, ?_⟩
    · intro hEq
      rw [hEq] at hright
      exact hright hj0
    · intro hEq
      have hcast : j.succ.castSucc = j.castSucc.succ := by ext; simp
      rw [hEq, hcast] at hleft
      exact hleft hj0
  have hp := hsys.2 i hunm
  rw [degenerateEntropyPartial_def] at hp
  simp only [hright, hleft, ↓reduceIte] at hp
  linarith

/-! ### Concrete inner-degenerate intended-domain benchmark -/

/-- Inner-degenerate diffusion coefficients $a_0 = 1, a_1 = 0, a_2 = 1$ for a 3-phase Riemann
problem with one merged inner strong discontinuity $\xi_1 = \xi_2$ (`main.tex`, lines 146–160). -/
def threePhaseInnerDegenerateDiffusions : Fin 3 → ℝ :=
  ![1, 0, 1]

theorem threePhaseInnerDegenerateDiffusions_nonneg (k : Fin 3) :
    0 ≤ threePhaseInnerDegenerateDiffusions k := by
  fin_cases k <;> (dsimp [threePhaseInnerDegenerateDiffusions]; norm_num)

theorem threePhaseInnerDegenerateDiffusions_adj_ne (k : Fin 2) :
    threePhaseInnerDegenerateDiffusions k.castSucc ≠
      threePhaseInnerDegenerateDiffusions k.succ := by
  fin_cases k <;> (dsimp [threePhaseInnerDegenerateDiffusions]; norm_num)

/-- Joint non-vacuity of the inner-degenerate theory on the 3-phase problem
$u = (0, 1, 2, 3)$, $a = (1, 0, 1)$: there exists a unique solution
$\bar\xi_0 \in \mathrm{degeneratePhaseDomain}\,a$ to `degenerateStefanSystem`, and this unique
solution satisfies the merged-coordinate condition $\xi_0(0) = \xi_0(1)$ and the inner Stefan
jump relation `innerDegenerateStefanJump`. -/
theorem threePhaseInnerDegenerate_existsUnique_solution :
    let u : Fin 4 → ℝ := ![0, 1, 2, 3]
    let a : Fin 3 → ℝ := threePhaseInnerDegenerateDiffusions
    (∃! ξ₀ : Fin 2 → ℝ, ξ₀ ∈ degeneratePhaseDomain a ∧ degenerateStefanSystem u a ξ₀) ∧
      ∃ ξ₀ : Fin 2 → ℝ, ξ₀ ∈ degeneratePhaseDomain a ∧ ξ₀ 0 = ξ₀ 1 ∧
        innerDegenerateStefanJump u a ξ₀ 0 := by
  intro u a
  have hu : StrictMono u := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd hij (by decide)
      | (dsimp [u]; norm_num)
  have hex := existsUnique_degenerateStefanSystem hu
    threePhaseInnerDegenerateDiffusions_nonneg
    threePhaseInnerDegenerateDiffusions_adj_ne
  refine ⟨hex, ?_⟩
  rcases hex with ⟨ξ₀, ⟨hξ₀, hsys⟩, _⟩
  have ha1 : a (0 : Fin 1).castSucc.succ = 0 := by
    dsimp [a, threePhaseInnerDegenerateDiffusions]
  have hmerge : ξ₀ 0 = ξ₀ 1 := by
    have hj := (mem_degeneratePhaseDomain_iff.1 hξ₀) 0
    rwa [ite_eq_left ha1] at hj
  exact ⟨ξ₀, hξ₀, hmerge, hsys.1 0 ha1⟩

end Papers.arxiv_2210_16546

end
