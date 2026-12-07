module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Audrey Renson, Michael Hudgens, Alexander
   Keil, Paul Zivich, Allison Aiello, "Identifying and estimating effects of sustained
   interventions under parallel trends assumptions", arXiv:2206.05788 (v2),
   https://arxiv.org/abs/2206.05788, DOI: https://doi.org/10.1111/biom.13862. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_05788.Defs
public import Papers.arxiv_2206_05788.Identification
public import PaperLib.Statistics.Asymptotic.MEstimator

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Estimators for the Parallel Trends $g$-Formula

Formalization of Sections 4.1–4.3 of Renson et al. (`arXiv:2206.05788v2`),
constructing consistent and asymptotically normal (CAN) estimators of $\psi_t$:
1. Telescoping decomposition $\psi_t = \phi_{0,0} + \sum_{k=1}^t (\phi_{k,k} - \phi_{k-1,k})$ and
   stacked estimating equation  (`ptGFormulaParam_eq_sum_gFormulaParam`,
   `psiEstFn`, `stackedPsiEstFn`, `stacked_ptGFormula_consistent`, `stacked_ptGFormula_can`).
2. Unstabilized and stabilized IPTW identification and Robins (2000) Lemma 1.1
   (`cumTreatmentProb`, `stabilizedIPTW`, `ipw_gFormulaParam_eq`,
   `robins_lemma_1_1_stabilized_iptw`, `iptwPtGFormula`).
3. Iterated conditional expectation (ICE) backward regression  and score
   unbiasedness (`iceIterRegression`, `gFormulaParam_eq_integral_ice`, `ice_stacked_ee_unbiased`).

Doubly robust TMLE via the efficient influence curve  (Section 4.4) is formalized
in `Papers.arxiv_2206_05788.DoubleRobustness`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2206.05788v2`), Sections 4.1–4.3.

## Formalization Notes

None.
-/

open Filter MeasureTheory ProbabilityTheory Set Finset WithLp
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2206_05788

public section

section TelescopingDecomposition

variable {Ω 𝒲 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒲]

/-- Under a staggered discontinuation design $\Pr(A_0 = a_0^*) = 1$, $\phi_{0,0} = \mathbb{E}(Y_0)$.
-/
theorem gFormulaParam_zero_zero_eq_integral {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℕ → Ω → 𝒲} (hW : ∀ t, Measurable (W t)) {A : ℕ → Ω → 𝒜} {a : ℕ → 𝒜}
    (hE0 : MeasurableSet (staticRegimeEvent A a 0))
    (hstag : IsStaggeredDiscontinuation P A a) (Y : ℕ → Ω → ℝ) :
    gFormulaParam P W A a 0 0 Y = ∫ ω, Y 0 ω ∂P :=
  seqGFormulaTerm_static_zero_eq_integral hW hE0 hstag

/-- For $1 \le k \le t$, under sequential positivity and stagewise integrability,
$\mathcal{G}_k(Y_k - Y_{k-1}) = \phi_{k,k} - \phi_{k-1,k}$. -/
theorem seqGFormulaTerm_sub_eq_gFormulaParam_sub {P : Measure Ω}
    {W : ℕ → Ω → 𝒲} {hW : ∀ t, Measurable (W t)}
    {A : ℕ → Ω → 𝒜} {a : ℕ → 𝒜} {Y : ℕ → Ω → ℝ} {t k : ℕ}
    (_hk1 : 1 ≤ k) (hkt : k ≤ t) (hpos : HasSequentialPositivity P W hW A a t)
    (hint_k : IsIterIntegrable P W A (staticRegime (𝒲 := 𝒲) a) k (Y k))
    (hint_prev : IsIterIntegrable P W A (staticRegime (𝒲 := 𝒲) a) k (Y (k - 1))) :
    seqGFormulaTerm P W A (staticRegime (𝒲 := 𝒲) a) k (fun ω ↦ Y k ω - Y (k - 1) ω) =
      gFormulaParam P W A a k k Y - gFormulaParam P W A a (k - 1) k Y :=
  seqGFormulaTerm_sub hkt hpos hint_k hint_prev

/-- **Telescoping decomposition of $\psi_t$** (Section 4.1):
$$\psi_t = \phi_{0,0} + \sum_{k=1}^t (\phi_{k,k} - \phi_{k-1,k}).$$ -/
theorem ptGFormulaParam_eq_sum_gFormulaParam {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℕ → Ω → 𝒲} {hW : ∀ t, Measurable (W t)} {A : ℕ → Ω → 𝒜} {a : ℕ → 𝒜}
    (hE0 : MeasurableSet (staticRegimeEvent A a 0))
    (hstag : IsStaggeredDiscontinuation P A a) {Y : ℕ → Ω → ℝ} {t : ℕ}
    (hpos : HasSequentialPositivity P W hW A a t)
    (hint : ∀ k ≤ t, ∀ j ≤ k, IsIterIntegrable P W A (staticRegime (𝒲 := 𝒲) a) k (Y j)) :
    ptGFormulaParam P W A a t Y =
      gFormulaParam P W A a 0 0 Y +
        ∑ k ∈ Finset.Icc 1 t,
          (gFormulaParam P W A a k k Y - gFormulaParam P W A a (k - 1) k Y) := by
  rw [ptGFormulaParam_def, ptGFormulaParamDyn_def,
    ← gFormulaParam_zero_zero_eq_integral hW hE0 hstag Y]
  congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_; rw [Finset.mem_Icc] at hk
  exact seqGFormulaTerm_sub_eq_gFormulaParam_sub hk.1 hk.2 hpos
    (hint k hk.2 k le_rfl) (hint k hk.2 (k - 1) (Nat.sub_le k 1))

end TelescopingDecomposition

section StackedEstimatingEquation

/-- Target estimating function $d_{\psi_t}(O; \boldsymbol{\phi}, \psi_t)$:
$$d_{\psi_t}(O; \boldsymbol{\phi}, \psi_t) =
\phi_{0,0} + \sum_{k=1}^t (\phi_{k,k} - \phi_{k-1,k}) - \psi_t.$$ -/
def psiEstFn (t : ℕ) (φ : ℕ × ℕ → ℝ) (ψ : ℝ) : ℝ :=
  φ (0, 0) + ∑ k ∈ Finset.Icc 1 t, (φ (k, k) - φ (k - 1, k)) - ψ

/-- Definitional equation for `psiEstFn`. -/
theorem psiEstFn_def (t : ℕ) (φ : ℕ × ℕ → ℝ) (ψ : ℝ) :
    psiEstFn t φ ψ = φ (0, 0) + ∑ k ∈ Finset.Icc 1 t, (φ (k, k) - φ (k - 1, k)) - ψ := by
  unfold psiEstFn; rfl

/-- Evaluation of `psiEstFn`. -/
@[simp] theorem psiEstFn_apply (t : ℕ) (φ : ℕ × ℕ → ℝ) (ψ : ℝ) :
    psiEstFn t φ ψ = φ (0, 0) + ∑ k ∈ Finset.Icc 1 t, (φ (k, k) - φ (k - 1, k)) - ψ := by
  unfold psiEstFn; rfl

/-- Zero characterization for `psiEstFn`. -/
theorem psiEstFn_eq_zero_iff (t : ℕ) (φ : ℕ × ℕ → ℝ) (ψ : ℝ) :
    psiEstFn t φ ψ = 0 ↔ ψ = φ (0, 0) + ∑ k ∈ Finset.Icc 1 t, (φ (k, k) - φ (k - 1, k)) := by
  rw [psiEstFn_def, sub_eq_zero, eq_comm]

/-- Population unbiasedness of $d_{\psi_t}$ at the true parameters $(\boldsymbol{\phi}, \psi_t)$:
$\mathbb{E}[d_{\psi_t}(O; \boldsymbol{\phi}, \psi_t)] = 0$. -/
theorem psiEstFn_ptGFormulaParam_eq_zero
    {Ω 𝒲 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒲]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℕ → Ω → 𝒲} {hW : ∀ t, Measurable (W t)} {A : ℕ → Ω → 𝒜} {a : ℕ → 𝒜}
    (hE0 : MeasurableSet (staticRegimeEvent A a 0))
    (hstag : IsStaggeredDiscontinuation P A a) {Y : ℕ → Ω → ℝ} {t : ℕ}
    (hpos : HasSequentialPositivity P W hW A a t)
    (hint : ∀ k ≤ t, ∀ j ≤ k, IsIterIntegrable P W A (staticRegime (𝒲 := 𝒲) a) k (Y j)) :
    psiEstFn t (fun p ↦ gFormulaParam P W A a p.1 p.2 Y) (ptGFormulaParam P W A a t Y) = 0 := by
  rw [psiEstFn_eq_zero_iff]; exact ptGFormulaParam_eq_sum_gFormulaParam hE0 hstag hpos hint

/-- Continuous linear projection extracting the $(2t + 1)$-dimensional nuisance vector
$\boldsymbol{\phi} = (\phi_{0,0}, \phi_{0,1}, \phi_{1,1}, \dots, \phi_{t-1,t}, \phi_{t,t})$ from
$\theta = (\boldsymbol{\phi}, \psi_t)$. -/
noncomputable def nuisanceProj (t : ℕ) :
    EuclideanSpace ℝ (Fin (2 * t + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (2 * t + 1)) :=
  (WithLp.linearEquiv 2 ℝ (Fin (2 * t + 1) → ℝ)).symm.toLinearMap.comp
    (LinearMap.pi fun j : Fin (2 * t + 1) ↦
      (PiLp.proj (2 : ℝ≥0∞) (fun _ : Fin (2 * t + 2) ↦ ℝ) (Fin.castSucc j)).toLinearMap)
    |>.toContinuousLinearMap

/-- Definitional equation for `nuisanceProj`. -/
theorem nuisanceProj_def (t : ℕ) (θ : EuclideanSpace ℝ (Fin (2 * t + 2))) (j : Fin (2 * t + 1)) :
    nuisanceProj t θ j = θ (Fin.castSucc j) := by unfold nuisanceProj; rfl

/-- Pointwise coordinate evaluation of `nuisanceProj`. -/
@[simp] theorem nuisanceProj_apply (t : ℕ) (θ : EuclideanSpace ℝ (Fin (2 * t + 2)))
    (j : Fin (2 * t + 1)) : nuisanceProj t θ j = θ (Fin.castSucc j) := by unfold nuisanceProj; rfl

/-- Embed a $(2t + 1)$-dimensional nuisance vector $\boldsymbol{\phi}$ into a map
$\mathbb{N} \times \mathbb{N} \to \mathbb{R}$ indexed by $(j, k)$. -/
def nuisanceToGrid (t : ℕ) (φVec : EuclideanSpace ℝ (Fin (2 * t + 1))) (p : ℕ × ℕ) : ℝ :=
  if p.1 = 0 ∧ p.2 = 0 then φVec 0
  else if h : 1 ≤ p.2 ∧ p.2 ≤ t then
    if p.1 = p.2 - 1 then φVec ⟨2 * (p.2 - 1) + 1, by omega⟩
    else if p.1 = p.2 then φVec ⟨2 * (p.2 - 1) + 2, by omega⟩
    else 0
  else 0

/-- Definitional equation for `nuisanceToGrid`. -/
theorem nuisanceToGrid_def (t : ℕ) (φVec : EuclideanSpace ℝ (Fin (2 * t + 1))) (p : ℕ × ℕ) :
    nuisanceToGrid t φVec p =
      if p.1 = 0 ∧ p.2 = 0 then φVec 0
      else if h : 1 ≤ p.2 ∧ p.2 ≤ t then
        if p.1 = p.2 - 1 then φVec ⟨2 * (p.2 - 1) + 1, by omega⟩
        else if p.1 = p.2 then φVec ⟨2 * (p.2 - 1) + 2, by omega⟩
        else 0
      else 0 := by unfold nuisanceToGrid; rfl

/-- Evaluation of `nuisanceToGrid` at $(0, 0)$. -/
@[simp] theorem nuisanceToGrid_zero_zero (t : ℕ) (φVec : EuclideanSpace ℝ (Fin (2 * t + 1))) :
    nuisanceToGrid t φVec (0, 0) = φVec 0 := by rw [nuisanceToGrid_def]; simp

/-- Evaluation of `nuisanceToGrid` at $(k - 1, k)$ for $1 \le k \le t$. -/
@[simp] theorem nuisanceToGrid_sub_one (t : ℕ) (φVec : EuclideanSpace ℝ (Fin (2 * t + 1)))
    {k : ℕ} (hk1 : 1 ≤ k) (hkt : k ≤ t) :
    nuisanceToGrid t φVec (k - 1, k) = φVec ⟨2 * (k - 1) + 1, by omega⟩ := by
  have hk0 : k ≠ 0 := by omega
  rw [nuisanceToGrid_def]; simp [hk0, hk1, hkt]

/-- Evaluation of `nuisanceToGrid` at $(k, k)$ for $1 \le k \le t$. -/
@[simp] theorem nuisanceToGrid_self (t : ℕ) (φVec : EuclideanSpace ℝ (Fin (2 * t + 1)))
    {k : ℕ} (hk1 : 1 ≤ k) (hkt : k ≤ t) :
    nuisanceToGrid t φVec (k, k) = φVec ⟨2 * (k - 1) + 2, by omega⟩ := by
  have hk0 : k ≠ 0 := by omega
  have hne : k ≠ k - 1 := by omega
  rw [nuisanceToGrid_def]; simp [hk0, hk1, hkt, hne]

/-- Stacked $(2t + 2)$-dimensional estimating function coupling `dPhi` with `psiEstFn` in the
final coordinate. -/
noncomputable def stackedPsiEstFn (t : ℕ)
    (dPhi : EuclideanSpace ℝ (Fin (2 * t + 1)) → EuclideanSpace ℝ (Fin (2 * t + 1)))
    (θ : EuclideanSpace ℝ (Fin (2 * t + 2))) : EuclideanSpace ℝ (Fin (2 * t + 2)) :=
  WithLp.toLp 2 fun i : Fin (2 * t + 2) ↦
    if hi : i.1 < 2 * t + 1 then dPhi (nuisanceProj t θ) ⟨i.1, hi⟩
    else psiEstFn t (nuisanceToGrid t (nuisanceProj t θ)) (θ (Fin.last (2 * t + 1)))

/-- Definitional equation for `stackedPsiEstFn`. -/
theorem stackedPsiEstFn_def (t : ℕ)
    (dPhi : EuclideanSpace ℝ (Fin (2 * t + 1)) → EuclideanSpace ℝ (Fin (2 * t + 1)))
    (θ : EuclideanSpace ℝ (Fin (2 * t + 2))) (i : Fin (2 * t + 2)) :
    stackedPsiEstFn t dPhi θ i =
      if hi : i.1 < 2 * t + 1 then dPhi (nuisanceProj t θ) ⟨i.1, hi⟩
      else psiEstFn t (nuisanceToGrid t (nuisanceProj t θ)) (θ (Fin.last (2 * t + 1))) := by
  unfold stackedPsiEstFn; rfl

/-- Evaluation of `stackedPsiEstFn` on nuisance coordinates $i < 2t + 1$. -/
@[simp] theorem stackedPsiEstFn_apply_castSucc (t : ℕ)
    (dPhi : EuclideanSpace ℝ (Fin (2 * t + 1)) → EuclideanSpace ℝ (Fin (2 * t + 1)))
    (θ : EuclideanSpace ℝ (Fin (2 * t + 2))) (j : Fin (2 * t + 1)) :
    stackedPsiEstFn t dPhi θ (Fin.castSucc j) = dPhi (nuisanceProj t θ) j := by
  rw [stackedPsiEstFn_def]; simp [j.2]

/-- Evaluation of `stackedPsiEstFn` on the final target coordinate $2t + 1$. -/
@[simp] theorem stackedPsiEstFn_apply_last (t : ℕ)
    (dPhi : EuclideanSpace ℝ (Fin (2 * t + 1)) → EuclideanSpace ℝ (Fin (2 * t + 1)))
    (θ : EuclideanSpace ℝ (Fin (2 * t + 2))) :
    stackedPsiEstFn t dPhi θ (Fin.last (2 * t + 1)) =
      psiEstFn t (nuisanceToGrid t (nuisanceProj t θ)) (θ (Fin.last (2 * t + 1))) := by
  rw [stackedPsiEstFn_def]; simp

/-- Characterization of zeros of `stackedPsiEstFn`. -/
theorem stackedPsiEstFn_eq_zero_iff (t : ℕ)
    (dPhi : EuclideanSpace ℝ (Fin (2 * t + 1)) → EuclideanSpace ℝ (Fin (2 * t + 1)))
    (θ : EuclideanSpace ℝ (Fin (2 * t + 2))) :
    stackedPsiEstFn t dPhi θ = 0 ↔
      dPhi (nuisanceProj t θ) = 0 ∧
        θ (Fin.last (2 * t + 1)) =
          nuisanceToGrid t (nuisanceProj t θ) (0, 0) +
            ∑ k ∈ Finset.Icc 1 t,
              (nuisanceToGrid t (nuisanceProj t θ) (k, k) -
                nuisanceToGrid t (nuisanceProj t θ) (k - 1, k)) := by
  constructor
  · intro h0; refine ⟨?_, ?_⟩
    · ext j; simpa using congrArg (fun v : EuclideanSpace ℝ (Fin (2 * t + 2)) ↦ v j.castSucc) h0
    · have hlast := congrArg (fun v : EuclideanSpace ℝ (Fin (2 * t + 2)) ↦ v (.last _)) h0
      simp only [stackedPsiEstFn_apply_last, WithLp.ofLp_zero, Pi.zero_apply] at hlast
      exact (psiEstFn_eq_zero_iff t _ _).mp hlast
  · rintro ⟨hd, hψ⟩; ext ⟨i, hi⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · change stackedPsiEstFn t dPhi θ (Fin.castSucc ⟨i, hlt⟩) = 0
      rw [stackedPsiEstFn_apply_castSucc, hd]; rfl
    · change stackedPsiEstFn t dPhi θ (Fin.last (2 * t + 1)) = 0
      rw [stackedPsiEstFn_apply_last, (psiEstFn_eq_zero_iff t _ _).mpr hψ]

/-- Continuous linear functional corresponding to `psiEstFn` evaluated on `θ`. -/
noncomputable def psiEstLastCLM (t : ℕ) : EuclideanSpace ℝ (Fin (2 * t + 2)) →L[ℝ] ℝ :=
  PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (2 * t + 2) ↦ ℝ) 0 +
    (∑ k ∈ (Finset.Icc 1 t).attach,
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (2 * t + 2) ↦ ℝ)
          ⟨2 * (k.1 - 1) + 2, by have := Finset.mem_Icc.mp k.2; omega⟩ -
        PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (2 * t + 2) ↦ ℝ)
          ⟨2 * (k.1 - 1) + 1, by have := Finset.mem_Icc.mp k.2; omega⟩)) -
    PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (2 * t + 2) ↦ ℝ) (Fin.last (2 * t + 1))

/-- Evaluation of `psiEstLastCLM` in terms of `psiEstFn`. -/
theorem psiEstLastCLM_apply (t : ℕ) (θ : EuclideanSpace ℝ (Fin (2 * t + 2))) :
    psiEstLastCLM t θ =
      psiEstFn t (nuisanceToGrid t (nuisanceProj t θ)) (θ (Fin.last (2 * t + 1))) := by
  have hL : psiEstLastCLM t θ = θ 0 +
      (∑ k ∈ (Finset.Icc 1 t).attach,
        (θ ⟨2 * (k.1 - 1) + 2, by have := Finset.mem_Icc.mp k.2; omega⟩ -
          θ ⟨2 * (k.1 - 1) + 1, by have := Finset.mem_Icc.mp k.2; omega⟩)) -
      θ (Fin.last (2 * t + 1)) := by simp [psiEstLastCLM]
  rw [hL, psiEstFn_def, nuisanceToGrid_zero_zero, nuisanceProj_apply]
  change θ 0 + _ - _ = θ 0 + _ - _
  congr 1; congr 1
  rw [← Finset.sum_attach (s := Finset.Icc 1 t) (f := fun k ↦
    nuisanceToGrid t (nuisanceProj t θ) (k, k) -
      nuisanceToGrid t (nuisanceProj t θ) (k - 1, k))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk := Finset.mem_Icc.mp k.2
  rw [nuisanceToGrid_self t _ hk.1 hk.2, nuisanceToGrid_sub_one t _ hk.1 hk.2]; rfl

/-- Definitional equation for `psiEstLastCLM`. -/
theorem psiEstLastCLM_def (t : ℕ) (θ : EuclideanSpace ℝ (Fin (2 * t + 2))) :
    psiEstLastCLM t θ =
      psiEstFn t (nuisanceToGrid t (nuisanceProj t θ)) (θ (Fin.last (2 * t + 1))) :=
  psiEstLastCLM_apply t θ

/-- Block lower-triangular Jacobian matrix of `stackedPsiEstFn t dPhi` when `dPhi` has Jacobian
`V_φ`. -/
noncomputable def stackedJacobian (t : ℕ) (V_φ : Matrix (Fin (2 * t + 1)) (Fin (2 * t + 1)) ℝ) :
    Matrix (Fin (2 * t + 2)) (Fin (2 * t + 2)) ℝ :=
  Matrix.of fun i j : Fin (2 * t + 2) ↦
    if hi : i.1 < 2 * t + 1 then
      if hj : j.1 < 2 * t + 1 then V_φ ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
    else psiEstLastCLM t (WithLp.toLp 2 (Pi.single j 1))

/-- Definitional equation for `stackedJacobian`. -/
theorem stackedJacobian_def (t : ℕ)
    (V_φ : Matrix (Fin (2 * t + 1)) (Fin (2 * t + 1)) ℝ) (i j : Fin (2 * t + 2)) :
    stackedJacobian t V_φ i j =
      if hi : i.1 < 2 * t + 1 then
        if hj : j.1 < 2 * t + 1 then V_φ ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
      else psiEstLastCLM t (WithLp.toLp 2 (Pi.single j 1)) := by unfold stackedJacobian; rfl

/-- Nonsingularity of `V_φ` propagates to `stackedJacobian t V_φ`. -/
theorem isUnit_det_stackedJacobian (t : ℕ)
    {V_φ : Matrix (Fin (2 * t + 1)) (Fin (2 * t + 1)) ℝ} (hV : IsUnit V_φ.det) :
    IsUnit (stackedJacobian t V_φ).det := by
  have hlast_entry :
      stackedJacobian t V_φ (Fin.last (2 * t + 1)) (Fin.last (2 * t + 1)) = -1 := by
    have hnot : ¬ (2 * t + 1 < 2 * t + 1) := lt_irrefl _
    rw [stackedJacobian_def]; simp only [Fin.val_last, hnot, ↓reduceDIte, psiEstLastCLM_apply]
    let eLast : EuclideanSpace ℝ (Fin (2 * t + 2)) :=
      WithLp.toLp 2 (Pi.single (Fin.last (2 * t + 1)) (1 : ℝ))
    change psiEstFn t (nuisanceToGrid t (nuisanceProj t eLast)) (eLast (Fin.last (2 * t + 1))) = -1
    have h0 : eLast (Fin.castSucc (0 : Fin (2 * t + 1))) = 0 := by simp [eLast]
    have hlast : eLast (Fin.last (2 * t + 1)) = 1 := by simp [eLast]
    have hsum0 : ∑ k ∈ Finset.Icc 1 t,
        (nuisanceToGrid t (nuisanceProj t eLast) (k, k) -
          nuisanceToGrid t (nuisanceProj t eLast) (k - 1, k)) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      obtain ⟨hk1, hkt⟩ := Finset.mem_Icc.mp hk
      rw [nuisanceToGrid_self t _ hk1 hkt, nuisanceToGrid_sub_one t _ hk1 hkt,
        nuisanceProj_apply, nuisanceProj_apply]
      change Pi.single (M := fun _ ↦ ℝ) (Fin.last (2 * t + 1)) 1
          (Fin.castSucc ⟨2 * (k - 1) + 2, by omega⟩) -
        Pi.single (M := fun _ ↦ ℝ) (Fin.last (2 * t + 1)) 1
          (Fin.castSucc ⟨2 * (k - 1) + 1, by omega⟩) = 0
      rw [Pi.single_eq_of_ne (Fin.castSucc_ne_last _),
        Pi.single_eq_of_ne (Fin.castSucc_ne_last _), sub_self]
    rw [psiEstFn_def, nuisanceToGrid_zero_zero, nuisanceProj_apply, h0, hsum0, hlast]; norm_num
  have hsub : (stackedJacobian t V_φ).submatrix
      (Fin.last (2 * t + 1)).succAbove (Fin.last (2 * t + 1)).succAbove = V_φ := by
    ext i j; simp [Matrix.submatrix_apply, Fin.succAbove_last, stackedJacobian_def, i.2, j.2]
  have hdet : (stackedJacobian t V_φ).det = -V_φ.det := by
    rw [Matrix.det_succ_column (stackedJacobian t V_φ) (Fin.last (2 * t + 1)),
      Finset.sum_eq_single (Fin.last (2 * t + 1))]
    · rw [hlast_entry, hsub, (show Even ((Fin.last (2 * t + 1)).1 + (Fin.last (2 * t + 1)).1)
        from ⟨_, rfl⟩).neg_one_pow]; ring
    · intro i _ hi
      have hlt : i.1 < 2 * t + 1 :=
        Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.2) (fun h ↦ hi (Fin.ext h))
      simp [stackedJacobian_def, hlt]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  rw [hdet]; exact hV.neg

/-- Fréchet differentiability of `stackedPsiEstFn t dPhi` at $\theta_0$ with Jacobian
`stackedJacobian t V_φ`. -/
theorem hasFDerivAt_stackedPsiEstFn (t : ℕ)
    {dPhi : EuclideanSpace ℝ (Fin (2 * t + 1)) → EuclideanSpace ℝ (Fin (2 * t + 1))}
    {V_φ : Matrix (Fin (2 * t + 1)) (Fin (2 * t + 1)) ℝ}
    {θ₀ : EuclideanSpace ℝ (Fin (2 * t + 2))}
    (hdPhi : HasFDerivAt dPhi (Matrix.toEuclideanCLM (𝕜 := ℝ) V_φ) (nuisanceProj t θ₀)) :
    HasFDerivAt (stackedPsiEstFn t dPhi)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (stackedJacobian t V_φ)) θ₀ := by
  let L_phi := (Matrix.toEuclideanCLM (𝕜 := ℝ) V_φ).comp (nuisanceProj t)
  let L_coord : Fin (2 * t + 2) → EuclideanSpace ℝ (Fin (2 * t + 2)) →L[ℝ] ℝ := fun i ↦
    if hi : i.1 < 2 * t + 1 then
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (2 * t + 1) ↦ ℝ) ⟨i.1, hi⟩).comp L_phi
    else psiEstLastCLM t
  let e_symm : (Fin (2 * t + 2) → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (2 * t + 2)) :=
    (WithLp.linearEquiv 2 ℝ (Fin (2 * t + 2) → ℝ)).symm.toContinuousLinearEquiv
  let L := e_symm.toContinuousLinearMap.comp (ContinuousLinearMap.pi L_coord)
  have hL_eq : L = Matrix.toEuclideanCLM (𝕜 := ℝ) (stackedJacobian t V_φ) := by
    ext v i; change L_coord i v = _; rw [Matrix.toEuclideanCLM_apply_apply]
    rcases Nat.lt_succ_iff_lt_or_eq.mp i.2 with hi | hlast_val
    · simp only [L_coord, hi, ↓reduceDIte, ContinuousLinearMap.coe_comp, Function.comp_apply,
        PiLp.proj_apply, L_phi, Matrix.toEuclideanCLM_apply_apply, nuisanceProj_apply,
        stackedJacobian_def]
      symm
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, zero_mul, add_zero,
        Fin.val_castSucc, Fin.is_lt, Fin.eta]
    · have hi_eq : i = Fin.last (2 * t + 1) := Fin.ext hlast_val
      have hnot : ¬ (2 * t + 1 < 2 * t + 1) := lt_irrefl _
      rw [hi_eq]; simp only [L_coord, Fin.val_last, hnot, ↓reduceDIte, stackedJacobian_def]
      have hv : v = ∑ j : Fin (2 * t + 2), v j • WithLp.toLp 2 (Pi.single j 1) := by
        ext k; simp [Pi.single_apply]
      conv_lhs => rw [hv]
      rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, smul_eq_mul, mul_comm]
  rw [← hL_eq]; refine e_symm.hasFDerivAt.comp θ₀ (hasFDerivAt_pi.mpr fun i ↦ ?_)
  rcases Nat.lt_succ_iff_lt_or_eq.mp i.2 with hi | hlast_val
  · have hcoord :
        (fun θ ↦ if hi : i.1 < 2 * t + 1 then (dPhi (nuisanceProj t θ)).ofLp ⟨i.1, hi⟩
          else psiEstFn t (nuisanceToGrid t (nuisanceProj t θ))
            (θ.ofLp (Fin.last (2 * t + 1)))) =
        fun θ ↦ (dPhi (nuisanceProj t θ)) ⟨i.1, hi⟩ := by
      ext θ; simp only [hi, ↓reduceDIte]
    have hLc : L_coord i =
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (2 * t + 1) ↦ ℝ) ⟨i.1, hi⟩).comp L_phi := by
      simp only [L_coord, hi, ↓reduceDIte]
    rw [hcoord, hLc]
    exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (2 * t + 1) ↦ ℝ) ⟨i.1, hi⟩).hasFDerivAt.comp θ₀
      (hdPhi.comp θ₀ (nuisanceProj t).hasFDerivAt)
  · have hi_eq : i = Fin.last (2 * t + 1) := Fin.ext hlast_val
    have hcoord :
        (fun θ ↦ if hi : i.1 < 2 * t + 1 then (dPhi (nuisanceProj t θ)).ofLp ⟨i.1, hi⟩
          else psiEstFn t (nuisanceToGrid t (nuisanceProj t θ))
            (θ.ofLp (Fin.last (2 * t + 1)))) =
        psiEstLastCLM t := by
      ext θ
      have hnot : ¬ (i.1 < 2 * t + 1) := by omega
      simp only [hnot, ↓reduceDIte, ← psiEstLastCLM_apply]
    have hLc : L_coord i = psiEstLastCLM t := by simp [L_coord, hi_eq]
    rw [hcoord, hLc]; exact (psiEstLastCLM t).hasFDerivAt

/-- **Consistency of the stacked parallel trends $g$-formula estimator** (Section 4.1). -/
theorem stacked_ptGFormula_consistent {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsFiniteMeasure (P i)] {l : Filter ι} {t : ℕ}
    {dPhi : EuclideanSpace ℝ (Fin (2 * t + 1)) → EuclideanSpace ℝ (Fin (2 * t + 1))}
    {Ψ_est : (i : ι) → Ω i → EuclideanSpace ℝ (Fin (2 * t + 2)) →
      EuclideanSpace ℝ (Fin (2 * t + 2))}
    {θ₀ : EuclideanSpace ℝ (Fin (2 * t + 2))}
    {θ_hat : (i : ι) → Ω i → EuclideanSpace ℝ (Fin (2 * t + 2))} {U : (i : ι) → Ω i → ℝ}
    (hid : HasIdentifiableZero (stackedPsiEstFn t dPhi) θ₀)
    (hZ : IsApproxZEstimator l P Ψ_est θ_hat)
    (hU_bound : ∀ i ω θ, ‖Ψ_est i ω θ - stackedPsiEstFn t dPhi θ‖ ≤ U i ω)
    (hU_tend : ∀ c : ℝ, 0 < c → Tendsto (fun i ↦ (P i).real {ω | c ≤ U i ω}) l (𝓝 0)) :
    (∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real {ω | ε ≤ dist (θ_hat i ω) θ₀}) l (𝓝 0)) ∧
      (∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real
        {ω | ε ≤ |θ_hat i ω (Fin.last (2 * t + 1)) - θ₀ (Fin.last (2 * t + 1))|}) l (𝓝 0)) := by
  have hcons : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i ↦ (P i).real {ω | ε ≤ dist (θ_hat i ω) θ₀}) l (𝓝 0) :=
    fun ε hε ↦ tendsto_measureReal_dist_ge_of_isApproxZEstimator hid hZ hU_bound hU_tend hε
  refine ⟨hcons, fun ε hε ↦ squeeze_zero (fun _ ↦ measureReal_nonneg) (fun i ↦ ?_) (hcons ε hε)⟩
  refine measureReal_mono fun ω (hω : ε ≤ |θ_hat i ω (Fin.last (2 * t + 1)) -
      θ₀ (Fin.last (2 * t + 1))|) ↦ le_trans hω ?_
  rw [dist_eq_norm, ← PiLp.sub_apply]
  exact PiLp.norm_apply_le (θ_hat i ω - θ₀) (Fin.last (2 * t + 1))

/-- **Asymptotic normality (CAN) of the stacked parallel trends $g$-formula estimator**
(Section 4.1). -/
theorem stacked_ptGFormula_can {ι Ω' Ω'' : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {l : Filter ι} [l.IsCountablyGenerated] {r : ι → ℝ} {t : ℕ}
    {dPhi : EuclideanSpace ℝ (Fin (2 * t + 1)) → EuclideanSpace ℝ (Fin (2 * t + 1))}
    {V_φ : Matrix (Fin (2 * t + 1)) (Fin (2 * t + 1)) ℝ}
    {S : Matrix (Fin (2 * t + 2)) (Fin (2 * t + 2)) ℝ}
    {θ₀ : EuclideanSpace ℝ (Fin (2 * t + 2))}
    {Ψ_est : (i : ι) → Ω i → EuclideanSpace ℝ (Fin (2 * t + 2)) →
      EuclideanSpace ℝ (Fin (2 * t + 2))}
    {θ_hat : (i : ι) → Ω i → EuclideanSpace ℝ (Fin (2 * t + 2))}
    {Z : Ω' → EuclideanSpace ℝ (Fin (2 * t + 2))}
    {W : Ω'' → EuclideanSpace ℝ (Fin (2 * t + 2))}
    (hV_φ : IsUnit V_φ.det) (hS : S.PosSemidef) (hr : Tendsto r l atTop)
    (hΨ0 : stackedPsiEstFn t dPhi θ₀ = 0)
    (hdPhi : HasFDerivAt dPhi (Matrix.toEuclideanCLM (𝕜 := ℝ) V_φ) (nuisanceProj t θ₀))
    (hθ_meas : ∀ i, AEMeasurable (θ_hat i) (P i))
    (hθ_cons : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real {ω | ε ≤ ‖θ_hat i ω - θ₀‖}) l (𝓝 0))
    (hZ_approx : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i ↦ (P i).real {ω | ε ≤ ‖r i • Ψ_est i ω (θ_hat i ω)‖}) l (𝓝 0))
    (hequicont : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real
      {ω | ε * ((r i)⁻¹ + ‖θ_hat i ω - θ₀‖) ≤
        ‖(Ψ_est i ω (θ_hat i ω) - stackedPsiEstFn t dPhi (θ_hat i ω)) -
          (Ψ_est i ω θ₀ - stackedPsiEstFn t dPhi θ₀)‖}) l (𝓝 0))
    (hCLT : TendstoInDistribution (fun i ω ↦ r i • Ψ_est i ω θ₀) l Z P P')
    (hZ : HasLaw Z (multivariateGaussian 0 S) P')
    (hW : HasLaw W (multivariateGaussian 0
      ((stackedJacobian t V_φ)⁻¹ * S * (stackedJacobian t V_φ)⁻¹.transpose)) P'') :
    TendstoInDistribution (fun i ω ↦ r i • (θ_hat i ω - θ₀)) l W P P'' ∧
      TendstoInDistribution
        (fun i ω ↦ r i * (θ_hat i ω (Fin.last (2 * t + 1)) - θ₀ (Fin.last (2 * t + 1)))) l
        (fun ω'' ↦ W ω'' (Fin.last (2 * t + 1))) P P'' := by
  have hjoint := tendstoInDistribution_huber_sandwich_multivariateGaussian
    (isUnit_det_stackedJacobian t hV_φ) hS hr hΨ0 (hasFDerivAt_stackedPsiEstFn t hdPhi)
    hθ_meas hθ_cons hZ_approx hequicont hCLT hZ hW
  refine ⟨hjoint, ?_⟩
  have hcoord :
      Continuous (fun v : EuclideanSpace ℝ (Fin (2 * t + 2)) ↦ v (Fin.last (2 * t + 1))) :=
    PiLp.continuous_apply (2 : ℝ≥0∞) (fun _ : Fin (2 * t + 2) ↦ ℝ) (Fin.last (2 * t + 1))
  simpa only [Function.comp_def, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] using
    hjoint.continuous_comp hcoord

end StackedEstimatingEquation

/-- Relate an indicator integral over `E` under `μ` to the conditional expectation under `μ[|E]`.
-/
theorem integral_indicator_cond_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {E : Set Ω} (hE : MeasurableSet E) (hE0 : μ E ≠ 0) (f : Ω → ℝ) :
    ∫ ω, E.indicator f ω ∂μ = (μ E).toReal * ∫ ω, f ω ∂(μ[|E]) := by
  rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ (ENNReal.toReal_ne_zero.mpr ⟨hE0, measure_ne_top μ E⟩),
    one_mul, ← integral_indicator hE]

private theorem integrable_cond_iff_indicator {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {E : Set Ω} (hE : MeasurableSet E) (hE0 : μ E ≠ 0) (f : Ω → ℝ) :
    Integrable f (μ[|E]) ↔ Integrable (E.indicator f) μ := by
  rw [ProbabilityTheory.cond, integrable_smul_measure
    (ENNReal.inv_ne_zero.mpr (measure_ne_top μ E)) (ENNReal.inv_ne_top.mpr hE0),
    integrable_indicator_iff hE]
  exact Iff.rfl

private theorem condExp_pullout_step {Ω : Type*} (m₀ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hm_le : m₀ ≤ mΩ)
    {E : Set Ω} (hE : MeasurableSet E) (hE0 : μ E ≠ 0) {p_step h Z : Ω → ℝ}
    (hp_sm : StronglyMeasurable[m₀] p_step) (hh_sm : StronglyMeasurable[m₀] h)
    (hp_pos : ∀ᵐ ω ∂μ, 0 < p_step ω)
    (hp_eq : μ[E.indicator (fun _ ↦ (1 : ℝ)) | m₀] =ᵐ[μ] p_step)
    (hZ_int : Integrable Z (μ[|E]))
    (h_int_weighted : Integrable (fun ω ↦ E.indicator (fun _ ↦ (1 : ℝ)) ω *
      (h ω / p_step ω * Z ω)) μ) :
    ∫ ω, E.indicator (fun _ ↦ (1 : ℝ)) ω * (h ω / p_step ω * Z ω) ∂μ =
      ∫ ω, h ω * ((μ[|E])[Z | m₀]) ω ∂μ := by
  have h_quot_sm : StronglyMeasurable[m₀] (fun ω ↦ h ω / p_step ω) := hh_sm.div hp_sm
  have h_ind1 : (fun ω ↦ E.indicator (fun _ ↦ (1 : ℝ)) ω * (h ω / p_step ω * Z ω)) =
      E.indicator (fun ω ↦ h ω / p_step ω * Z ω) := by ext ω; by_cases hω : ω ∈ E <;> simp [hω]
  have h_quot_int : Integrable (fun ω ↦ h ω / p_step ω * Z ω) (μ[|E]) :=
    (integrable_cond_iff_indicator hE hE0 _).mpr (h_ind1 ▸ h_int_weighted)
  have h_pull_cond : (μ[|E])[fun ω ↦ h ω / p_step ω * Z ω | m₀] =ᵐ[μ[|E]]
      fun ω ↦ h ω / p_step ω * ((μ[|E])[Z | m₀]) ω :=
    condExp_mul_of_stronglyMeasurable_left h_quot_sm h_quot_int hZ_int
  have h_ind2 : (fun ω ↦ E.indicator (fun _ ↦ (1 : ℝ)) ω *
      (h ω / p_step ω * ((μ[|E])[Z | m₀]) ω)) =
      E.indicator (fun ω ↦ h ω / p_step ω * ((μ[|E])[Z | m₀]) ω) := by
    ext ω; by_cases hω : ω ∈ E <;> simp [hω]
  have h_int_ind_G : Integrable (fun ω ↦ E.indicator (fun _ ↦ (1 : ℝ)) ω *
      (h ω / p_step ω * ((μ[|E])[Z | m₀]) ω)) μ := by
    rw [h_ind2, ← integrable_cond_iff_indicator hE hE0]
    exact (integrable_condExp (μ := μ[|E]) (m := m₀)).congr h_pull_cond
  have h_pull_right :
      μ[fun ω ↦ E.indicator (fun _ ↦ (1 : ℝ)) ω * (h ω / p_step ω * ((μ[|E])[Z | m₀]) ω) | m₀]
        =ᵐ[μ]
      fun ω ↦ μ[E.indicator (fun _ ↦ (1 : ℝ)) | m₀] ω *
        (h ω / p_step ω * ((μ[|E])[Z | m₀]) ω) :=
    condExp_mul_of_stronglyMeasurable_right
      (h_quot_sm.mul stronglyMeasurable_condExp) h_int_ind_G
      ((integrable_const (1 : ℝ)).indicator hE)
  have h_ae_cancel : (fun ω ↦ p_step ω * (h ω / p_step ω * ((μ[|E])[Z | m₀]) ω)) =ᵐ[μ]
      fun ω ↦ h ω * ((μ[|E])[Z | m₀]) ω := by
    filter_upwards [hp_pos] with ω hpos; field_simp [hpos.ne']
  rw [h_ind1]
  change ∫ ω, E.indicator (fun ω ↦ h ω / p_step ω * Z ω) ω ∂μ = _
  rw [integral_indicator_cond_eq hE hE0, ← integral_condExp (μ := μ[|E]) hm_le,
    integral_congr_ae h_pull_cond, ← integral_indicator_cond_eq hE hE0, ← h_ind2,
    ← integral_condExp hm_le (μ := μ), integral_congr_ae h_pull_right]
  refine integral_congr_ae ?_
  filter_upwards [hp_eq, h_ae_cancel] with ω hp1 hp2; rw [hp1]; exact hp2

section IPTWEstimator

variable {Ω 𝒲 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒲]

/-- Cumulative treatment propensity product
$g_{0,k}(\overline{a}_k^*, \overline{W}_k) =
\prod_{m=0}^k f(a_m^* \mid \overline{a}_{m-1}^*, \overline{W}_m)$. -/
def cumTreatmentProb (p : (m : ℕ) → (Fin (m + 1) → 𝒲) → 𝒜 → ℝ) (a : ℕ → 𝒜)
    (W : ℕ → Ω → 𝒲) (k : ℕ) (ω : Ω) : ℝ :=
  ∏ m ∈ Finset.range (k + 1), p m (hist W m ω) (a m)

omit [MeasurableSpace Ω] [MeasurableSpace 𝒲] in
/-- Definitional equation for `cumTreatmentProb`. -/
theorem cumTreatmentProb_def (p : (m : ℕ) → (Fin (m + 1) → 𝒲) → 𝒜 → ℝ) (a : ℕ → 𝒜)
    (W : ℕ → Ω → 𝒲) (k : ℕ) (ω : Ω) :
    cumTreatmentProb p a W k ω = ∏ m ∈ Finset.range (k + 1), p m (hist W m ω) (a m) := by
  unfold cumTreatmentProb; rfl

omit [MeasurableSpace Ω] [MeasurableSpace 𝒲] in
/-- Evaluation of `cumTreatmentProb`. -/
@[simp] theorem cumTreatmentProb_apply (p : (m : ℕ) → (Fin (m + 1) → 𝒲) → 𝒜 → ℝ) (a : ℕ → 𝒜)
    (W : ℕ → Ω → 𝒲) (k : ℕ) (ω : Ω) :
    cumTreatmentProb p a W k ω = ∏ m ∈ Finset.range (k + 1), p m (hist W m ω) (a m) := by
  unfold cumTreatmentProb; rfl

omit [MeasurableSpace Ω] [MeasurableSpace 𝒲] in
/-- Stage-wise recurrence for `cumTreatmentProb`. -/
theorem cumTreatmentProb_succ (p : (m : ℕ) → (Fin (m + 1) → 𝒲) → 𝒜 → ℝ) (a : ℕ → 𝒜)
    (W : ℕ → Ω → 𝒲) (m : ℕ) (ω : Ω) :
    cumTreatmentProb p a W (m + 1) ω =
      cumTreatmentProb p a W m ω * p (m + 1) (hist W (m + 1) ω) (a (m + 1)) := by
  simp [Finset.prod_range_succ]

/-- Stabilized inverse probability of treatment weight (Section 4.2):
$\pi_k(\overline{A}_k; \overline{W}_k) =
\prod_{m=1}^k f(A_m \mid \overline{A}_{m-1}) /
\prod_{m=1}^k f(A_m \mid \overline{A}_{m-1}, \overline{W}_m)$. -/
noncomputable def stabilizedIPTW (pMarg : (m : ℕ) → (Fin (m + 1) → 𝒜) → ℝ)
    (pCond : (m : ℕ) → (Fin (m + 1) → 𝒲) → (Fin (m + 1) → 𝒜) → ℝ)
    (A : ℕ → Ω → 𝒜) (W : ℕ → Ω → 𝒲) (k : ℕ) (ω : Ω) : ℝ :=
  (∏ m ∈ Finset.Icc 1 k, pMarg m (hist A m ω)) /
    (∏ m ∈ Finset.Icc 1 k, pCond m (hist W m ω) (hist A m ω))

omit [MeasurableSpace Ω] [MeasurableSpace 𝒲] in
/-- Definitional equation for `stabilizedIPTW`. -/
theorem stabilizedIPTW_def (pMarg : (m : ℕ) → (Fin (m + 1) → 𝒜) → ℝ)
    (pCond : (m : ℕ) → (Fin (m + 1) → 𝒲) → (Fin (m + 1) → 𝒜) → ℝ)
    (A : ℕ → Ω → 𝒜) (W : ℕ → Ω → 𝒲) (k : ℕ) (ω : Ω) :
    stabilizedIPTW pMarg pCond A W k ω =
      (∏ m ∈ Finset.Icc 1 k, pMarg m (hist A m ω)) /
        (∏ m ∈ Finset.Icc 1 k, pCond m (hist W m ω) (hist A m ω)) := by unfold stabilizedIPTW; rfl

omit [MeasurableSpace Ω] [MeasurableSpace 𝒲] in
/-- Evaluation of `stabilizedIPTW`. -/
@[simp] theorem stabilizedIPTW_apply (pMarg : (m : ℕ) → (Fin (m + 1) → 𝒜) → ℝ)
    (pCond : (m : ℕ) → (Fin (m + 1) → 𝒲) → (Fin (m + 1) → 𝒜) → ℝ)
    (A : ℕ → Ω → 𝒜) (W : ℕ → Ω → 𝒲) (k : ℕ) (ω : Ω) :
    stabilizedIPTW pMarg pCond A W k ω =
      (∏ m ∈ Finset.Icc 1 k, pMarg m (hist A m ω)) /
        (∏ m ∈ Finset.Icc 1 k, pCond m (hist W m ω) (hist A m ω)) := by unfold stabilizedIPTW; rfl

/-- Deterministic static treatment plan prefix $\overline{a}_k^* = (a_0^*, \dots, a_k^*)$. -/
def planHist (a : ℕ → 𝒜) (k : ℕ) : Fin (k + 1) → 𝒜 := fun i ↦ a i.1

omit [MeasurableSpace Ω] [MeasurableSpace 𝒲] in
/-- Definitional equation for `planHist`. -/
theorem planHist_def (a : ℕ → 𝒜) (k : ℕ) : planHist a k = fun i ↦ a i.1 := by unfold planHist; rfl

omit [MeasurableSpace Ω] [MeasurableSpace 𝒲] in
/-- Coordinate evaluation of `planHist`. -/
@[simp] theorem planHist_apply (a : ℕ → 𝒜) (k : ℕ) (i : Fin (k + 1)) :
    planHist a k i = a i.1 := by unfold planHist; rfl

/-- Correctness of sequential treatment propensity models $p_m(\overline{w}_m, a_m^*)$
up to horizon $k$. -/
def IsCorrectTreatmentPropensity (P : Measure Ω) (W : ℕ → Ω → 𝒲) (A : ℕ → Ω → 𝒜)
    (a : ℕ → 𝒜) (p : (m : ℕ) → (Fin (m + 1) → 𝒲) → 𝒜 → ℝ) (k : ℕ) : Prop :=
  (∀ m ≤ k, Measurable (fun w ↦ p m w (a m))) ∧
  (∀ m ≤ k, ∀ᵐ ω ∂(P[|staticRegimeEvent A a (m - 1)]), 0 < p m (hist W m ω) (a m)) ∧
  (P[(staticRegimeEvent A a 0).indicator (fun _ ↦ (1 : ℝ)) | histSigma W 0]
    =ᵐ[P] fun ω ↦ p 0 (hist W 0 ω) (a 0)) ∧
  (∀ m, 1 ≤ m → m ≤ k →
    (P[|staticRegimeEvent A a (m - 1)])[
      {ω | A m ω = a m}.indicator (fun _ ↦ (1 : ℝ)) | histSigma W m]
      =ᵐ[P[|staticRegimeEvent A a (m - 1)]] fun ω ↦ p m (hist W m ω) (a m))

/-- Definitional equation for `IsCorrectTreatmentPropensity`. -/
theorem isCorrectTreatmentPropensity_def (P : Measure Ω) (W : ℕ → Ω → 𝒲) (A : ℕ → Ω → 𝒜)
    (a : ℕ → 𝒜) (p : (m : ℕ) → (Fin (m + 1) → 𝒲) → 𝒜 → ℝ) (k : ℕ) :
    IsCorrectTreatmentPropensity P W A a p k =
      ((∀ m ≤ k, Measurable (fun w ↦ p m w (a m))) ∧
       (∀ m ≤ k, ∀ᵐ ω ∂(P[|staticRegimeEvent A a (m - 1)]), 0 < p m (hist W m ω) (a m)) ∧
       (P[(staticRegimeEvent A a 0).indicator (fun _ ↦ (1 : ℝ)) | histSigma W 0]
         =ᵐ[P] fun ω ↦ p 0 (hist W 0 ω) (a 0)) ∧
       (∀ m, 1 ≤ m → m ≤ k →
         (P[|staticRegimeEvent A a (m - 1)])[
           {ω | A m ω = a m}.indicator (fun _ ↦ (1 : ℝ)) | histSigma W m]
           =ᵐ[P[|staticRegimeEvent A a (m - 1)]] fun ω ↦ p m (hist W m ω) (a m))) := by
  unfold IsCorrectTreatmentPropensity; rfl

omit [MeasurableSpace Ω] in
private theorem sm_cumTreatmentProb {W : ℕ → Ω → 𝒲}
    {p : (m : ℕ) → (Fin (m + 1) → 𝒲) → 𝒜 → ℝ} {a : ℕ → 𝒜} {k : ℕ}
    (hp_meas : ∀ m ≤ k, Measurable (fun w ↦ p m w (a m))) {m : ℕ} (hmk : m ≤ k) :
    StronglyMeasurable[histSigma W m] (cumTreatmentProb p a W m) := by
  refine Finset.stronglyMeasurable_fun_prod (m := histSigma W m) _ fun s hs ↦ ?_
  rw [Finset.mem_range] at hs
  exact (((hp_meas s (by omega)).comp (measurable_hist_histSigma W s)).stronglyMeasurable).mono
    (histSigma_mono W (by omega))

/-- One-step IPW peeling lemma reducing horizon `m + 1` to `m` via conditional expectation. -/
theorem integral_regime_cumProb_step
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℕ → Ω → 𝒲} {hW : ∀ t, Measurable (W t)}
    {A : ℕ → Ω → 𝒜} {a : ℕ → 𝒜} {p : (m : ℕ) → (Fin (m + 1) → 𝒲) → 𝒜 → ℝ}
    {Z : Ω → ℝ} {m k : ℕ}
    (hEm : MeasurableSet (staticRegimeEvent A a m))
    (hA_eq_succ : MeasurableSet {ω | A (m + 1) ω = a (m + 1)})
    (hpos : HasSequentialPositivity P W hW A a k) (hp : IsCorrectTreatmentPropensity P W A a p k)
    (hm1_le : m + 1 ≤ k) (hZ_int : Integrable Z (P[|staticRegimeEvent A a (m + 1)]))
    (h_int_weighted : Integrable (fun ω ↦
      (staticRegimeEvent A a (m + 1)).indicator (fun _ ↦ (1 : ℝ)) ω /
        cumTreatmentProb p a W (m + 1) ω * Z ω) P) :
    ∫ ω, (staticRegimeEvent A a (m + 1)).indicator (fun _ ↦ (1 : ℝ)) ω /
      cumTreatmentProb p a W (m + 1) ω * Z ω ∂P =
    ∫ ω, (staticRegimeEvent A a m).indicator (fun _ ↦ (1 : ℝ)) ω /
      cumTreatmentProb p a W m ω *
        (P[|staticRegimeEvent A a (m + 1)])[Z | histSigma W (m + 1)] ω ∂P := by
  have hmk : m ≤ k := Nat.le_of_succ_le hm1_le
  have hEm_ne : P (staticRegimeEvent A a m) ≠ 0 := by
    simpa only [regimeEvent_staticRegime] using hpos.event_ne_zero hmk
  have hProb_m : IsProbabilityMeasure (P[|staticRegimeEvent A a m]) :=
    cond_isProbabilityMeasure hEm_ne
  have hE_decomp : staticRegimeEvent A a (m + 1) =
      staticRegimeEvent A a m ∩ {ω | A (m + 1) ω = a (m + 1)} := by
    simpa only [regimeEvent_staticRegime, staticRegime_apply] using
      regimeEvent_succ_eq_inter W A (staticRegime (𝒲 := 𝒲) a) m
  have h_lhs_rw : (fun ω ↦ (staticRegimeEvent A a (m + 1)).indicator (fun _ ↦ (1 : ℝ)) ω /
      cumTreatmentProb p a W (m + 1) ω * Z ω) =
      (staticRegimeEvent A a m).indicator (fun ω ↦
        {ω' | A (m + 1) ω' = a (m + 1)}.indicator (fun _ ↦ (1 : ℝ)) ω *
          ((cumTreatmentProb p a W m ω)⁻¹ /
            p (m + 1) (hist W (m + 1) ω) (a (m + 1)) * Z ω)) := by
    ext ω; rw [hE_decomp, cumTreatmentProb_succ]
    by_cases h1 : ω ∈ staticRegimeEvent A a m <;>
      by_cases h2 : ω ∈ {ω' | A (m + 1) ω' = a (m + 1)} <;>
      simp [h1, h2, div_eq_mul_inv, mul_left_comm, mul_comm]
  have h_rhs_rw : (fun ω ↦ (staticRegimeEvent A a m).indicator (fun _ ↦ (1 : ℝ)) ω /
      cumTreatmentProb p a W m ω *
        (P[|staticRegimeEvent A a (m + 1)])[Z | histSigma W (m + 1)] ω) =
      (staticRegimeEvent A a m).indicator (fun ω ↦ (cumTreatmentProb p a W m ω)⁻¹ *
        (P[|staticRegimeEvent A a (m + 1)])[Z | histSigma W (m + 1)] ω) := by
    ext ω; by_cases h1 : ω ∈ staticRegimeEvent A a m <;> simp [h1, div_eq_mul_inv]
  have hcond_eq : (P[|staticRegimeEvent A a m])[|{ω | A (m + 1) ω = a (m + 1)}] =
      P[|staticRegimeEvent A a (m + 1)] := by
    rw [hE_decomp, cond_cond_eq_cond_inter hEm hA_eq_succ]
  have hA1_ne : (P[|staticRegimeEvent A a m]) {ω' | A (m + 1) ω' = a (m + 1)} ≠ 0 := by
    rw [ProbabilityTheory.cond_apply hEm, ← hE_decomp]
    exact mul_ne_zero (ENNReal.inv_ne_zero.mpr (measure_ne_top P _))
      (by simpa only [regimeEvent_staticRegime] using hpos.event_ne_zero hm1_le)
  have hp_sm : StronglyMeasurable[histSigma W (m + 1)]
      (fun ω ↦ p (m + 1) (hist W (m + 1) ω) (a (m + 1))) :=
    ((hp.1 (m + 1) hm1_le).comp (measurable_hist_histSigma W (m + 1))).stronglyMeasurable
  have hh_sm : StronglyMeasurable[histSigma W (m + 1)] (fun ω ↦ (cumTreatmentProb p a W m ω)⁻¹) :=
    ((sm_cumTreatmentProb hp.1 hmk).mono
      (histSigma_mono W (Nat.le_succ m))).measurable.inv.stronglyMeasurable
  have h_pull := condExp_pullout_step (histSigma W (m + 1)) (histSigma_le hW (m + 1))
    hA_eq_succ hA1_ne hp_sm hh_sm
    (by simpa only [Nat.add_sub_cancel] using hp.2.1 (m + 1) hm1_le)
    (by simpa only [Nat.add_sub_cancel] using hp.2.2.2 (m + 1) (by omega) hm1_le)
    (by rwa [hcond_eq])
    ((integrable_cond_iff_indicator hEm hEm_ne _).mpr (h_lhs_rw ▸ h_int_weighted))
  rw [h_lhs_rw, h_rhs_rw, integral_indicator_cond_eq hEm hEm_ne,
    integral_indicator_cond_eq hEm hEm_ne, h_pull, hcond_eq]

/-- Base-stage (`m = 0`) IPW identity under staggered discontinuation. -/
theorem integral_regime_cumProb_base
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℕ → Ω → 𝒲} (hW : ∀ t, Measurable (W t))
    {A : ℕ → Ω → 𝒜} {a : ℕ → 𝒜} {p : (m : ℕ) → (Fin (m + 1) → 𝒲) → 𝒜 → ℝ}
    {Z : Ω → ℝ} {k : ℕ} (hE0 : MeasurableSet (staticRegimeEvent A a 0))
    (hstag : IsStaggeredDiscontinuation P A a) (hp : IsCorrectTreatmentPropensity P W A a p k)
    (hZ_int : Integrable Z (P[|staticRegimeEvent A a 0]))
    (h_int_weighted : Integrable (fun ω ↦
      (staticRegimeEvent A a 0).indicator (fun _ ↦ (1 : ℝ)) ω /
        cumTreatmentProb p a W 0 ω * Z ω) P) :
    ∫ ω, (staticRegimeEvent A a 0).indicator (fun _ ↦ (1 : ℝ)) ω /
      cumTreatmentProb p a W 0 ω * Z ω ∂P =
    ∫ ω, (P[|staticRegimeEvent A a 0])[Z | histSigma W 0] ω ∂P := by
  have h_lhs0 : (fun ω ↦ (staticRegimeEvent A a 0).indicator (fun _ ↦ (1 : ℝ)) ω /
      cumTreatmentProb p a W 0 ω * Z ω) =
      fun ω ↦ (staticRegimeEvent A a 0).indicator (fun _ ↦ (1 : ℝ)) ω *
        ((1 : ℝ) / p 0 (hist W 0 ω) (a 0) * Z ω) := by ext ω; simp [div_eq_mul_inv, mul_assoc]
  have hp0_pos : ∀ᵐ ω ∂P, 0 < p 0 (hist W 0 ω) (a 0) := by
    have hp0' := hp.2.1 0 (Nat.zero_le k)
    rwa [Nat.zero_sub, ← regimeEvent_staticRegime (W := W),
      cond_regimeEvent_zero_eq_self (W := W) (regimeEvent_staticRegime W A a 0 ▸ hE0)
        ((isStaggeredDiscontinuation_iff_dyn P W A a).mp hstag)] at hp0'
  have hp0_sm : StronglyMeasurable[histSigma W 0] (fun ω ↦ p 0 (hist W 0 ω) (a 0)) :=
    ((hp.1 0 (Nat.zero_le k)).comp (measurable_hist_histSigma W 0)).stronglyMeasurable
  have h_pull0 :
      ∫ ω, (staticRegimeEvent A a 0).indicator (fun _ ↦ (1 : ℝ)) ω *
        ((1 : ℝ) / p 0 (hist W 0 ω) (a 0) * Z ω) ∂P =
      ∫ ω, (1 : ℝ) * (P[|staticRegimeEvent A a 0])[Z | histSigma W 0] ω ∂P :=
    condExp_pullout_step (histSigma W 0) (histSigma_le hW 0) hE0
      (by rw [hstag]; exact one_ne_zero)
      hp0_sm stronglyMeasurable_const hp0_pos hp.2.2.1 hZ_int (h_lhs0 ▸ h_int_weighted)
  rw [h_lhs0, h_pull0]; simp only [one_mul]

/-- **Unstabilized IPW identification of $\phi_{j,k}$** (Section 4.2):
$$\mathbb{E}\left[\frac{\mathbf{1}_{\{\overline{A}_k = \overline{a}_k^*\}}}
{g_{0,k}(\overline{a}_k^*, \overline{W}_k)} Y_j\right] = \phi_{j,k}.$$ -/
theorem ipw_gFormulaParam_eq
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℕ → Ω → 𝒲} {hW : ∀ t, Measurable (W t)}
    {A : ℕ → Ω → 𝒜} {a : ℕ → 𝒜} {p : (m : ℕ) → (Fin (m + 1) → 𝒲) → 𝒜 → ℝ}
    {Y : ℕ → Ω → ℝ} {j k : ℕ}
    (hE : ∀ m ≤ k, MeasurableSet (staticRegimeEvent A a m))
    (hA_eq : ∀ m ≤ k, MeasurableSet {ω | A m ω = a m})
    (hstag : IsStaggeredDiscontinuation P A a) (hpos : HasSequentialPositivity P W hW A a k)
    (hp : IsCorrectTreatmentPropensity P W A a p k)
    (hint : ∀ m ≤ k, Integrable (fun ω ↦
      (staticRegimeEvent A a m).indicator (fun _ ↦ (1 : ℝ)) ω / cumTreatmentProb p a W m ω *
        iterCondExp P W A (staticRegime (𝒲 := 𝒲) a) k (m + 1) (Y j) ω) P)
    (hint_Q : IsIterIntegrable P W A (staticRegime (𝒲 := 𝒲) a) k (Y j)) :
    ∫ ω, (staticRegimeEvent A a k).indicator (fun _ ↦ (1 : ℝ)) ω /
      cumTreatmentProb p a W k ω * Y j ω ∂P = gFormulaParam P W A a j k Y := by
  let g : DynamicRegime 𝒲 𝒜 := staticRegime (𝒲 := 𝒲) a
  have h_down : ∀ d ≤ k,
      ∫ ω, (staticRegimeEvent A a (k - d)).indicator (fun _ ↦ (1 : ℝ)) ω /
        cumTreatmentProb p a W (k - d) ω * iterCondExp P W A g k (k - d + 1) (Y j) ω ∂P =
      ∫ ω, (staticRegimeEvent A a k).indicator (fun _ ↦ (1 : ℝ)) ω /
        cumTreatmentProb p a W k ω * Y j ω ∂P := by
    intro d hd; induction d with
    | zero => simp [g]
    | succ d ih =>
        have hd_le : d ≤ k := Nat.le_of_succ_le hd; rw [← ih hd_le]
        let m : ℕ := k - (d + 1)
        have hmsucc : k - d = m + 1 := by omega
        have hmk : m ≤ k := by omega
        have hm1_le : m + 1 ≤ k := by omega
        have hstep := integral_regime_cumProb_step (hE m hmk) (hA_eq (m + 1) hm1_le) hpos hp hm1_le
          (by simpa only [regimeEvent_staticRegime] using hint_Q (m + 1) hm1_le)
          (hint (m + 1) hm1_le)
        rw [← regimeEvent_staticRegime (W := W) (A := A) (a := a) (m + 1),
          ← iterCondExp_eq_condExp P W A (staticRegime (𝒲 := 𝒲) a) hm1_le (Y j)] at hstep
        simpa only [g, hmsucc, regimeEvent_staticRegime] using hstep.symm
  have h0 := h_down k le_rfl; rw [Nat.sub_self] at h0
  rw [← h0, integral_regime_cumProb_base hW (hE 0 (Nat.zero_le k)) hstag hp
    (by simpa only [regimeEvent_staticRegime] using hint_Q 0 (Nat.zero_le k))
    (hint 0 (Nat.zero_le k)),
    ← regimeEvent_staticRegime (W := W) (A := A) (a := a) 0,
    ← iterCondExp_eq_condExp P W A (staticRegime (𝒲 := 𝒲) a) (Nat.zero_le k) (Y j),
    gFormulaParam_def, gFormulaParamDyn_def, seqGFormulaTerm_def,
    cond_regimeEvent_zero_eq_self (W := W) (regimeEvent_staticRegime W A a 0 ▸ hE 0 (Nat.zero_le k))
      ((isStaggeredDiscontinuation_iff_dyn P W A a).mp hstag)]

private theorem gFormulaParam_const_one
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℕ → Ω → 𝒲} {hW : ∀ t, Measurable (W t)}
    {A : ℕ → Ω → 𝒜} {a : ℕ → 𝒜} (j : ℕ) {k : ℕ}
    (hE0 : MeasurableSet (staticRegimeEvent A a 0))
    (hstag : IsStaggeredDiscontinuation P A a) (hpos : HasSequentialPositivity P W hW A a k) :
    gFormulaParam P W A a j k (fun _ _ ↦ (1 : ℝ)) = 1 := by
  have h_const : ∀ d ≤ k,
      iterCondExp P W A (staticRegime (𝒲 := 𝒲) a) k (k - d) (fun _ ↦ (1 : ℝ))
        =ᵐ[P[|staticRegimeEvent A a (k - d)]] fun _ ↦ (1 : ℝ) := by
    intro d hd; induction d with
    | zero =>
        simp only [Nat.sub_zero]
        rw [iterCondExp_eq_condExp P W A (staticRegime a) le_rfl,
          iterCondExp_succ_self, regimeEvent_staticRegime]
        have hProb_k : IsProbabilityMeasure (P[|staticRegimeEvent A a k]) := by
          simpa only [regimeEvent_staticRegime] using hpos.isProbabilityMeasure_cond le_rfl
        exact Filter.EventuallyEq.of_eq (condExp_of_stronglyMeasurable (histSigma_le hW k)
          stronglyMeasurable_const (integrable_const (1 : ℝ)))
    | succ d ih =>
        have hd_le : d ≤ k := Nat.le_of_succ_le hd; let m : ℕ := k - (d + 1)
        have hmsucc : k - d = m + 1 := by omega
        have hmk : m ≤ k := by omega
        have hm1_le : m + 1 ≤ k := by omega
        have hProb_m : IsProbabilityMeasure (P[|staticRegimeEvent A a m]) := by
          simpa only [regimeEvent_staticRegime] using hpos.isProbabilityMeasure_cond hmk
        have hpos_dyn : HasSequentialPositivityDyn P W hW A (staticRegime a) k := hpos
        have hae_m : iterCondExp P W A (staticRegime a) k (m + 1) (fun _ ↦ (1 : ℝ))
            =ᵐ[P[|staticRegimeEvent A a m]] fun _ ↦ (1 : ℝ) := by
          simpa only [regimeEvent_staticRegime] using hpos_dyn.ae_prev_of_ae_succ hm1_le
            (stronglyMeasurable_iterCondExp P W A (staticRegime a) hm1_le _)
            stronglyMeasurable_const
            (by simpa only [regimeEvent_staticRegime, hmsucc] using ih hd_le)
        change iterCondExp P W A (staticRegime a) k m (fun _ ↦ (1 : ℝ))
          =ᵐ[P[|staticRegimeEvent A a m]] fun _ ↦ (1 : ℝ)
        rw [iterCondExp_eq_condExp P W A (staticRegime a) hmk, regimeEvent_staticRegime]
        exact (condExp_congr_ae hae_m).trans (Filter.EventuallyEq.of_eq
          (condExp_of_stronglyMeasurable (histSigma_le hW m)
            stronglyMeasurable_const (integrable_const (1 : ℝ))))
  have h_ae0 := h_const k le_rfl; rw [Nat.sub_self] at h_ae0
  rw [gFormulaParam_def, gFormulaParamDyn_def, seqGFormulaTerm_def, regimeEvent_staticRegime,
    integral_congr_ae h_ae0, ← regimeEvent_staticRegime (W := W),
    cond_regimeEvent_zero_eq_self (W := W) (regimeEvent_staticRegime W A a 0 ▸ hE0)
      ((isStaggeredDiscontinuation_iff_dyn P W A a).mp hstag),
    integral_const, probReal_univ, one_smul]

/-- **Robins (2000) Lemma 1.1 for stabilized IPTW marginal structural models** (Section 4.2):
if $\mathbb{E}[q(\overline{A}_k) \{Y_j - c(\overline{A}_k)\} \pi_k(\overline{A}_k;
\overline{W}_k)] = 0$ for every bounded measurable $q$, then $c(\overline{a}_k^*) = \phi_{j,k}$.
-/
theorem robins_lemma_1_1_stabilized_iptw
    [MeasurableSpace 𝒜] [MeasurableSingletonClass 𝒜]
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℕ → Ω → 𝒲} {hW : ∀ t, Measurable (W t)}
    {A : ℕ → Ω → 𝒜} (hA : ∀ t, Measurable (A t)) {a : ℕ → 𝒜}
    {pMarg : (m : ℕ) → (Fin (m + 1) → 𝒜) → ℝ}
    {pCond : (m : ℕ) → (Fin (m + 1) → 𝒲) → (Fin (m + 1) → 𝒜) → ℝ}
    {Y : ℕ → Ω → ℝ} {j k : ℕ} {c : (Fin (k + 1) → 𝒜) → ℝ}
    (hstag : IsStaggeredDiscontinuation P A a) (hpos : HasSequentialPositivity P W hW A a k)
    (hpCond : IsCorrectTreatmentPropensity P W A a
      (fun m w a_m ↦ pCond m w (Function.update (planHist a m) ⟨m, Nat.lt_succ_self m⟩ a_m)) k)
    (hpMarg_pos : ∀ m ∈ Finset.Icc 1 k, 0 < pMarg m (planHist a m))
    (hp0_one : ∀ ω, pCond 0 (hist W 0 ω) (planHist a 0) = 1)
    (hint_Y : ∀ m ≤ k, Integrable (fun ω ↦
      (staticRegimeEvent A a m).indicator (fun _ ↦ (1 : ℝ)) ω /
        cumTreatmentProb
          (fun s w a_s ↦ pCond s w (Function.update (planHist a s) ⟨s, Nat.lt_succ_self s⟩ a_s))
          a W m ω * iterCondExp P W A (staticRegime (𝒲 := 𝒲) a) k (m + 1) (Y j) ω) P)
    (hint_one : ∀ m ≤ k, Integrable (fun ω ↦
      (staticRegimeEvent A a m).indicator (fun _ ↦ (1 : ℝ)) ω /
        cumTreatmentProb
          (fun s w a_s ↦ pCond s w (Function.update (planHist a s) ⟨s, Nat.lt_succ_self s⟩ a_s))
          a W m ω *
          iterCondExp P W A (staticRegime (𝒲 := 𝒲) a) k (m + 1) (fun _ ↦ (1 : ℝ)) ω) P)
    (hint_QY : IsIterIntegrable P W A (staticRegime (𝒲 := 𝒲) a) k (Y j))
    (hint_Qone : IsIterIntegrable P W A (staticRegime (𝒲 := 𝒲) a) k (fun _ ↦ (1 : ℝ)))
    (hmsm : ∀ q : (Fin (k + 1) → 𝒜) → ℝ, Measurable q → (∃ B, ∀ x, |q x| ≤ B) →
      ∫ ω, q (hist A k ω) * (Y j ω - c (hist A k ω)) *
        stabilizedIPTW pMarg pCond A W k ω ∂P = 0) :
    c (planHist a k) = gFormulaParam P W A a j k Y := by
  let pEff : (m : ℕ) → (Fin (m + 1) → 𝒲) → 𝒜 → ℝ :=
    fun m w a_m ↦ pCond m w (Function.update (planHist a m) ⟨m, Nat.lt_succ_self m⟩ a_m)
  have hpEff_apply (m : ℕ) (w : Fin (m + 1) → 𝒲) : pEff m w (a m) = pCond m w (planHist a m) := by
    dsimp [pEff]; congr 1; exact Function.update_eq_self_iff.mpr rfl
  have hE : ∀ m ≤ k, MeasurableSet (staticRegimeEvent A a m) :=
    fun m _ ↦ measurableSet_staticRegimeEvent hA a m
  have hA_eq : ∀ m ≤ k, MeasurableSet {ω | A m ω = a m} :=
    fun m _ ↦ (hA m) (measurableSet_singleton (a m))
  let q₀ : (Fin (k + 1) → 𝒜) → ℝ :=
    ({planHist a k} : Set (Fin (k + 1) → 𝒜)).indicator (fun _ ↦ 1)
  have hq₀_event (ω : Ω) : q₀ (hist A k ω) =
      (staticRegimeEvent A a k).indicator (fun _ ↦ (1 : ℝ)) ω := by
    have hmem : hist A k ω = planHist a k ↔ ω ∈ staticRegimeEvent A a k :=
      ⟨fun h i ↦ congrFun h i, fun h ↦ funext fun i ↦ h i⟩
    by_cases hω : ω ∈ staticRegimeEvent A a k
    · simp [q₀, hmem.mpr hω, hω]
    · have h1 : hist A k ω ≠ planHist a k := fun heq ↦ hω (hmem.mp heq); simp [q₀, h1, hω]
  let C_marg : ℝ := ∏ m ∈ Finset.Icc 1 k, pMarg m (planHist a m)
  have h_hist_m (ω : Ω) (hω : ω ∈ staticRegimeEvent A a k) (m : ℕ) (hmk : m ≤ k) :
      hist A m ω = planHist a m := by
    ext ⟨s, hs⟩; exact hω ⟨s, Nat.lt_succ_of_le (Nat.le_trans (Nat.lt_succ_iff.mp hs) hmk)⟩
  have h_prod_eq (ω : Ω) (hω : ω ∈ staticRegimeEvent A a k) :
      cumTreatmentProb pEff a W k ω = ∏ m ∈ Finset.Icc 1 k, pCond m (hist W m ω) (hist A m ω) := by
    rw [cumTreatmentProb_def, Finset.prod_range_succ', hpEff_apply, hp0_one ω, mul_one]
    refine Finset.prod_bij (fun m _ ↦ m + 1)
      (fun m hm ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hm; omega⟩)
      (fun _ _ _ _ h ↦ Nat.succ.inj h)
      (fun s hs ↦ ⟨s - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hs; omega),
        by have := Finset.mem_Icc.mp hs; omega⟩) fun m hm ↦ ?_
    have hm1 : m + 1 ≤ k := by have := Finset.mem_range.mp hm; omega
    rw [hpEff_apply, h_hist_m ω hω (m + 1) hm1]
  have h_integrand (ω : Ω) :
      q₀ (hist A k ω) * (Y j ω - c (hist A k ω)) * stabilizedIPTW pMarg pCond A W k ω =
        C_marg * ((staticRegimeEvent A a k).indicator (fun _ ↦ (1 : ℝ)) ω /
          cumTreatmentProb pEff a W k ω * Y j ω -
          c (planHist a k) * ((staticRegimeEvent A a k).indicator (fun _ ↦ (1 : ℝ)) ω /
            cumTreatmentProb pEff a W k ω * (1 : ℝ))) := by
    rw [hq₀_event ω]
    by_cases hω : ω ∈ staticRegimeEvent A a k
    · simp only [hω, Set.indicator_of_mem, one_mul, h_hist_m ω hω k le_rfl,
        stabilizedIPTW_def, h_prod_eq ω hω]
      have h_num : (∏ m ∈ Finset.Icc 1 k, pMarg m (hist A m ω)) = C_marg :=
        Finset.prod_congr rfl fun m hm ↦ by rw [h_hist_m ω hω m (Finset.mem_Icc.mp hm).2]
      rw [h_num]; ring
    · simp [hω]
  have h0 := hmsm q₀ (measurable_const.indicator (measurableSet_singleton (planHist a k)))
    ⟨1, fun x ↦ by by_cases hx : x = planHist a k <;> simp [q₀, hx]⟩
  simp_rw [h_integrand] at h0
  rw [integral_const_mul,
    integral_sub (by simpa only [iterCondExp_succ_self] using hint_Y k le_rfl)
      (Integrable.const_mul (by simpa only [iterCondExp_succ_self] using hint_one k le_rfl) _),
    integral_const_mul] at h0
  have hipw_Y := ipw_gFormulaParam_eq hE hA_eq hstag hpos hpCond hint_Y hint_QY
  have hipw_1 := @ipw_gFormulaParam_eq Ω 𝒲 𝒜 _ _ P _ W hW A a pEff (fun _ _ ↦ (1 : ℝ)) j k
    hE hA_eq hstag hpos hpCond hint_one hint_Qone
  change ∫ ω, (staticRegimeEvent A a k).indicator (fun _ ↦ (1 : ℝ)) ω /
    cumTreatmentProb pEff a W k ω * Y j ω ∂P = gFormulaParam P W A a j k Y at hipw_Y
  change ∫ ω, (staticRegimeEvent A a k).indicator (fun _ ↦ (1 : ℝ)) ω /
    cumTreatmentProb pEff a W k ω * (1 : ℝ) ∂P =
    gFormulaParam P W A a j k (fun _ _ ↦ (1 : ℝ)) at hipw_1
  rw [hipw_Y, hipw_1, gFormulaParam_const_one j (hE 0 (Nat.zero_le k)) hstag hpos, mul_one] at h0
  linarith [(mul_eq_zero.mp h0).resolve_left (Finset.prod_pos hpMarg_pos).ne']

/-- IPTW estimator functional assembling component estimates $\widehat{\phi}_{j,k}^{\mathrm{IPTW}}$
into an estimate of $\psi_t$. -/
def iptwPtGFormula (φHat : ℕ × ℕ → ℝ) (t : ℕ) : ℝ :=
  φHat (0, 0) + ∑ k ∈ Finset.Icc 1 t, (φHat (k, k) - φHat (k - 1, k))

/-- Definitional equation for `iptwPtGFormula`. -/
theorem iptwPtGFormula_def (φHat : ℕ × ℕ → ℝ) (t : ℕ) :
    iptwPtGFormula φHat t =
      φHat (0, 0) + ∑ k ∈ Finset.Icc 1 t, (φHat (k, k) - φHat (k - 1, k)) := by
  unfold iptwPtGFormula; rfl

/-- Evaluation of `iptwPtGFormula`. -/
@[simp] theorem iptwPtGFormula_apply (φHat : ℕ × ℕ → ℝ) (t : ℕ) :
    iptwPtGFormula φHat t =
      φHat (0, 0) + ∑ k ∈ Finset.Icc 1 t, (φHat (k, k) - φHat (k - 1, k)) := by
  unfold iptwPtGFormula; rfl

/-- Exact identification of $\psi_t$ by `iptwPtGFormula` when each component MSM functional
$c_{j,k}(\overline{a}_k^*)$ equals $\phi_{j,k}$. -/
theorem iptwPtGFormula_eq_ptGFormulaParam
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℕ → Ω → 𝒲} {hW : ∀ t, Measurable (W t)}
    {A : ℕ → Ω → 𝒜} {a : ℕ → 𝒜} (hE0 : MeasurableSet (staticRegimeEvent A a 0))
    (hstag : IsStaggeredDiscontinuation P A a) {Y : ℕ → Ω → ℝ} {t : ℕ}
    (hpos : HasSequentialPositivity P W hW A a t)
    (hint : ∀ k ≤ t, ∀ j ≤ k, IsIterIntegrable P W A (staticRegime (𝒲 := 𝒲) a) k (Y j))
    {φHat : ℕ × ℕ → ℝ} (h00 : φHat (0, 0) = gFormulaParam P W A a 0 0 Y)
    (hstep : ∀ k ∈ Finset.Icc 1 t,
      φHat (k, k) = gFormulaParam P W A a k k Y ∧
        φHat (k - 1, k) = gFormulaParam P W A a (k - 1) k Y) :
    iptwPtGFormula φHat t = ptGFormulaParam P W A a t Y := by
  rw [iptwPtGFormula_def, ptGFormulaParam_eq_sum_gFormulaParam hE0 hstag hpos hint, h00]
  congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_; rw [(hstep k hk).1, (hstep k hk).2]

end IPTWEstimator

section ICEEstimator

variable {Ω 𝒲 𝒜 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒲]

/-- Iterated conditional expectation regression $Q_0^{j,k,m}(\overline{a}^*)$. -/
noncomputable def iceIterRegression (P : Measure Ω) (W : ℕ → Ω → 𝒲) (A : ℕ → Ω → 𝒜)
    (a : ℕ → 𝒜) (Y : ℕ → Ω → ℝ) (j k m : ℕ) : Ω → ℝ :=
  iterCondExp P W A (staticRegime (𝒲 := 𝒲) a) k m (Y j)

/-- Definitional equation for `iceIterRegression`. -/
theorem iceIterRegression_def (P : Measure Ω) (W : ℕ → Ω → 𝒲) (A : ℕ → Ω → 𝒜)
    (a : ℕ → 𝒜) (Y : ℕ → Ω → ℝ) (j k m : ℕ) :
    iceIterRegression P W A a Y j k m =
      iterCondExp P W A (staticRegime (𝒲 := 𝒲) a) k m (Y j) := by
  unfold iceIterRegression; rfl

/-- Terminal boundary condition $Q_0^{j,k,k+1}(\overline{a}^*) = Y_j$. -/
@[simp] theorem iceIterRegression_succ_self (P : Measure Ω) (W : ℕ → Ω → 𝒲) (A : ℕ → Ω → 𝒜)
    (a : ℕ → 𝒜) (Y : ℕ → Ω → ℝ) (j k : ℕ) :
    iceIterRegression P W A a Y j k (k + 1) = Y j :=
  iterCondExp_succ_self P W A (staticRegime (𝒲 := 𝒲) a) k (Y j)

/-- Backward conditional expectation step for `iceIterRegression` ($m \le k$). -/
theorem iceIterRegression_eq_condExp (P : Measure Ω) (W : ℕ → Ω → 𝒲) (A : ℕ → Ω → 𝒜)
    (a : ℕ → 𝒜) (Y : ℕ → Ω → ℝ) {j k m : ℕ} (hmk : m ≤ k) :
    iceIterRegression P W A a Y j k m =
      (P[|staticRegimeEvent A a m])[iceIterRegression P W A a Y j k (m + 1) | histSigma W m] := by
  rw [iceIterRegression_def, iceIterRegression_def,
    iterCondExp_eq_condExp P W A (staticRegime (𝒲 := 𝒲) a) hmk (Y j), regimeEvent_staticRegime]

/-- **Iterated conditional expectation representation of $\phi_{j,k}$**:
$\phi_{j,k} = \mathbb{E}\{Q_0^{j,k,0}(\overline{a}^*)\}$. -/
theorem gFormulaParam_eq_integral_ice
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℕ → Ω → 𝒲} {A : ℕ → Ω → 𝒜} {a : ℕ → 𝒜}
    (hE0 : MeasurableSet (staticRegimeEvent A a 0))
    (hstag : IsStaggeredDiscontinuation P A a) (Y : ℕ → Ω → ℝ) (j k : ℕ) :
    gFormulaParam P W A a j k Y = ∫ ω, iceIterRegression P W A a Y j k 0 ω ∂P := by
  rw [gFormulaParam_def, gFormulaParamDyn_def, seqGFormulaTerm_def, iceIterRegression_def,
    cond_regimeEvent_zero_eq_self (W := W) (regimeEvent_staticRegime W A a 0 ▸ hE0)
      ((isStaggeredDiscontinuation_iff_dyn P W A a).mp hstag)]

/-- Stacked ICE estimating function $d_{j,k}(O; \phi_{j,k}) \in \mathbb{R}^{k+2}$ (Section 4.3). -/
def iceEstimatingFn (k : ℕ) (dStage : (m : ℕ) → (Ω → ℝ) → Ω → ℝ)
    (QModel : (m : ℕ) → Ω → ℝ) (φ : ℝ) (ω : Ω) : Fin (k + 2) → ℝ :=
  fun i ↦ if i.1 ≤ k then dStage (k - i.1) (QModel (k - i.1 + 1)) ω else QModel 0 ω - φ

omit [MeasurableSpace Ω] in
/-- Definitional equation for `iceEstimatingFn`. -/
theorem iceEstimatingFn_def (k : ℕ) (dStage : (m : ℕ) → (Ω → ℝ) → Ω → ℝ)
    (QModel : (m : ℕ) → Ω → ℝ) (φ : ℝ) (ω : Ω) (i : Fin (k + 2)) :
    iceEstimatingFn k dStage QModel φ ω i =
      if i.1 ≤ k then dStage (k - i.1) (QModel (k - i.1 + 1)) ω else QModel 0 ω - φ := by
  unfold iceEstimatingFn; rfl

omit [MeasurableSpace Ω] in
/-- Evaluation of `iceEstimatingFn` on regression score coordinates $i \le k$. -/
@[simp] theorem iceEstimatingFn_apply_le (k : ℕ) (dStage : (m : ℕ) → (Ω → ℝ) → Ω → ℝ)
    (QModel : (m : ℕ) → Ω → ℝ) (φ : ℝ) (ω : Ω) {i : Fin (k + 2)} (hi : i.1 ≤ k) :
    iceEstimatingFn k dStage QModel φ ω i = dStage (k - i.1) (QModel (k - i.1 + 1)) ω := by
  rw [iceEstimatingFn_def]; simp [hi]

omit [MeasurableSpace Ω] in
/-- Evaluation of `iceEstimatingFn` on the final coordinate $k + 1$. -/
@[simp] theorem iceEstimatingFn_apply_last (k : ℕ) (dStage : (m : ℕ) → (Ω → ℝ) → Ω → ℝ)
    (QModel : (m : ℕ) → Ω → ℝ) (φ : ℝ) (ω : Ω) :
    iceEstimatingFn k dStage QModel φ ω (Fin.last (k + 1)) = QModel 0 ω - φ := by
  rw [iceEstimatingFn_def]; simp

/-- Sequential conditional-expectation unbiasedness of any $\sigma(\overline{W}_m)$-weighted
ICE regression residual on $\{\overline{A}_m = \overline{a}_m^*\}$. -/
theorem ice_regression_step_unbiased
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℕ → Ω → 𝒲} {hW : ∀ t, Measurable (W t)}
    {A : ℕ → Ω → 𝒜} {a : ℕ → 𝒜} {Y : ℕ → Ω → ℝ} {j k m : ℕ}
    (hEm : MeasurableSet (staticRegimeEvent A a m)) (hpos : HasSequentialPositivity P W hW A a k)
    (hmk : m ≤ k) (hint_Q : IsIterIntegrable P W A (staticRegime (𝒲 := 𝒲) a) k (Y j))
    {Q_next Q_curr h : Ω → ℝ} (hh_sm : StronglyMeasurable[histSigma W m] h)
    (hQ_next_ae : Q_next =ᵐ[P[|staticRegimeEvent A a m]] iceIterRegression P W A a Y j k (m + 1))
    (hQ_curr_ae : Q_curr =ᵐ[P[|staticRegimeEvent A a m]] iceIterRegression P W A a Y j k m)
    (hint_next : Integrable (fun ω ↦ h ω * iceIterRegression P W A a Y j k (m + 1) ω)
      (P[|staticRegimeEvent A a m]))
    (hint_curr : Integrable (fun ω ↦ h ω * iceIterRegression P W A a Y j k m ω)
      (P[|staticRegimeEvent A a m])) :
    ∫ ω, (staticRegimeEvent A a m).indicator (fun _ ↦ (1 : ℝ)) ω *
      (h ω * (Q_next ω - Q_curr ω)) ∂P = 0 := by
  have hEm_ne : P (staticRegimeEvent A a m) ≠ 0 := by
    simpa only [regimeEvent_staticRegime] using hpos.event_ne_zero hmk
  have hProb_m : IsProbabilityMeasure (P[|staticRegimeEvent A a m]) :=
    cond_isProbabilityMeasure hEm_ne
  have h_ind : (fun ω ↦ (staticRegimeEvent A a m).indicator (fun _ ↦ (1 : ℝ)) ω *
      (h ω * (Q_next ω - Q_curr ω))) =
      (staticRegimeEvent A a m).indicator (fun ω ↦ h ω * (Q_next ω - Q_curr ω)) := by
    ext ω; by_cases hω : ω ∈ staticRegimeEvent A a m <;> simp [hω]
  rw [h_ind, integral_indicator_cond_eq hEm hEm_ne]
  have hae_diff : (fun ω ↦ h ω * (Q_next ω - Q_curr ω)) =ᵐ[P[|staticRegimeEvent A a m]]
      fun ω ↦ h ω * iceIterRegression P W A a Y j k (m + 1) ω -
        h ω * iceIterRegression P W A a Y j k m ω := by
    filter_upwards [hQ_next_ae, hQ_curr_ae] with ω h1 h2; rw [h1, h2, mul_sub]
  rw [integral_congr_ae hae_diff, integral_sub hint_next hint_curr]
  have hZ_int : Integrable (iceIterRegression P W A a Y j k (m + 1))
      (P[|staticRegimeEvent A a m]) := by
    simpa only [iceIterRegression_def, regimeEvent_staticRegime] using hint_Q m hmk
  have hpull := condExp_mul_of_stronglyMeasurable_left hh_sm hint_next hZ_int
  have h_int_eq :
      ∫ ω, h ω * iceIterRegression P W A a Y j k (m + 1) ω ∂(P[|staticRegimeEvent A a m]) =
        ∫ ω, h ω * iceIterRegression P W A a Y j k m ω ∂(P[|staticRegimeEvent A a m]) := by
    rw [← integral_condExp (histSigma_le hW m)
        (f := fun ω ↦ h ω * iceIterRegression P W A a Y j k (m + 1) ω)]
    change ∫ ω, P[|staticRegimeEvent A a m][h * iceIterRegression P W A a Y j k (m + 1) |
        histSigma W m] ω ∂(P[|staticRegimeEvent A a m]) = _
    rw [integral_congr_ae hpull]
    simp only [Pi.mul_apply, iceIterRegression_eq_condExp P W A a Y hmk]
  rw [h_int_eq, sub_self, mul_zero]

/-- **Unbiasedness of the stacked ICE estimating equation** (Section 4.3):
$\mathbb{E}[d_{j,k}(O; \phi_{j,k})] = \mathbf{0}$. -/
theorem ice_stacked_ee_unbiased
    {P : Measure Ω} [IsProbabilityMeasure P] {W : ℕ → Ω → 𝒲} {A : ℕ → Ω → 𝒜} {a : ℕ → 𝒜}
    (hE0 : MeasurableSet (staticRegimeEvent A a 0))
    (hstag : IsStaggeredDiscontinuation P A a) {Y : ℕ → Ω → ℝ} {j k : ℕ}
    {dStage : (m : ℕ) → (Ω → ℝ) → Ω → ℝ} {QModel : (m : ℕ) → Ω → ℝ}
    (hQ0_ae : QModel 0 =ᵐ[P] iceIterRegression P W A a Y j k 0)
    (hQ0_int : Integrable (QModel 0) P)
    (hd_unbiased : ∀ m ≤ k, ∫ ω, dStage m (QModel (m + 1)) ω ∂P = 0) :
    ∀ i : Fin (k + 2),
      ∫ ω, iceEstimatingFn k dStage QModel (gFormulaParam P W A a j k Y) ω i ∂P = 0 := by
  intro i
  rcases le_or_gt i.1 k with hi | hi
  · simp_rw [iceEstimatingFn_apply_le k dStage QModel _ _ hi]
    exact hd_unbiased (k - i.1) (Nat.sub_le k i.1)
  · have hlast : i = Fin.last (k + 1) := by ext; have := i.2; simp only [Fin.val_last]; omega
    rw [hlast]; simp_rw [iceEstimatingFn_apply_last]
    rw [integral_sub hQ0_int (integrable_const _), integral_const, probReal_univ, one_smul,
      integral_congr_ae hQ0_ae, ← gFormulaParam_eq_integral_ice hE0 hstag Y j k, sub_self]

end ICEEstimator

end

end Papers.arxiv_2206_05788
