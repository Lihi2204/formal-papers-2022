module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Dinesh Krishnamoorthy and Francis J. Doyle III,
"Personalized Dose Guidance using Safe Bayesian Optimization", arXiv:2210.16944 (v1),
https://arxiv.org/abs/2210.16944. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Barrier-Guided Safe Bayesian Dose Optimization (`arXiv:2210.16944v1`, Section 2)

Formalization of the contextual constrained dose-guidance problem, Gaussian process lower
confidence safe sets, interior-point logarithmic barrier acquisition subproblem, safe fallback
selection rule, central-path asymptotics, and deterministic safety guarantees from Section 2 of
Dinesh Krishnamoorthy and Francis J. Doyle III, *Personalized Dose Guidance using Safe Bayesian
Optimization* (`arXiv:2210.16944v1`).

## Main declarations

* **Constrained dose optimization**: `Papers.arxiv_2210_16944.feasibleSet`,
  `Papers.arxiv_2210_16944.feasibleSet_def`, `Papers.arxiv_2210_16944.mem_feasibleSet_iff`,
  `Papers.arxiv_2210_16944.feasibleSet_subset`, `Papers.arxiv_2210_16944.IsOptimalDose`,
  `Papers.arxiv_2210_16944.isOptimalDose_def`, `Papers.arxiv_2210_16944.isOptimalDose_iff`,
  `Papers.arxiv_2210_16944.exists_isOptimalDose_of_isCompact`.
* **GP lower confidence bounds, revealed safe sets, and log-barriers**:
  `Papers.arxiv_2210_16944.gpLowerConfidence`, `Papers.arxiv_2210_16944.gpLowerConfidence_def`,
  `Papers.arxiv_2210_16944.gpLowerConfidence_one`,
  `Papers.arxiv_2210_16944.gpLowerConfidence_zero`,
  `Papers.arxiv_2210_16944.continuousOn_gpLowerConfidence`,
  `Papers.arxiv_2210_16944.gpLowerConfidence_le_of_abs_sub_le`,
  `Papers.arxiv_2210_16944.unscaledRevealedSafeSet`,
  `Papers.arxiv_2210_16944.unscaledRevealedSafeSet_def`,
  `Papers.arxiv_2210_16944.mem_unscaledRevealedSafeSet_iff`,
  `Papers.arxiv_2210_16944.revealedSafeSet`,
  `Papers.arxiv_2210_16944.revealedSafeSet_def`,
  `Papers.arxiv_2210_16944.mem_revealedSafeSet_iff`,
  `Papers.arxiv_2210_16944.revealedSafeSet_subset`,
  `Papers.arxiv_2210_16944.revealedSafeSet_const_one`,
  `Papers.arxiv_2210_16944.revealedSafeSet_antitone_beta`,
  `Papers.arxiv_2210_16944.revealedSafeSet_subset_feasibleSet`,
  `Papers.arxiv_2210_16944.strictRevealedSafeSet`,
  `Papers.arxiv_2210_16944.strictRevealedSafeSet_def`,
  `Papers.arxiv_2210_16944.mem_strictRevealedSafeSet_iff`,
  `Papers.arxiv_2210_16944.strictRevealedSafeSet_subset`,
  `Papers.arxiv_2210_16944.strictRevealedSafeSet_subset_revealedSafeSet`,
  `Papers.arxiv_2210_16944.strictRevealedSafeSet_subset_feasibleSet`,
  `Papers.arxiv_2210_16944.constraint_pos_of_mem_strictRevealedSafeSet`,
  `Papers.arxiv_2210_16944.unscaledLogBarrierTerm`,
  `Papers.arxiv_2210_16944.unscaledLogBarrierTerm_def`,
  `Papers.arxiv_2210_16944.logBarrierTerm`, `Papers.arxiv_2210_16944.logBarrierTerm_def`,
  `Papers.arxiv_2210_16944.logBarrierTerm_one`.
* **Interior-point acquisition subproblem**: `Papers.arxiv_2210_16944.printedBarrierAcqObjective`,
  `Papers.arxiv_2210_16944.printedBarrierAcqObjective_def`,
  `Papers.arxiv_2210_16944.tendsto_printedBarrierAcqObjective_atTop_of_boundary_zero`,
  `Papers.arxiv_2210_16944.not_exists_isMaxOn_printedBarrierAcqObjective`,
  `Papers.arxiv_2210_16944.erratum1_printed_minus_barrier_no_maximizer`,
  `Papers.arxiv_2210_16944.barrierAcqObjective`,
  `Papers.arxiv_2210_16944.barrierAcqObjective_def`,
  `Papers.arxiv_2210_16944.barrierAcqObjective_eq_neg_minBarrier`,
  `Papers.arxiv_2210_16944.isMaxOn_barrierAcqObjective_iff_isMinOn`,
  `Papers.arxiv_2210_16944.exists_isMaxOn_barrierAcqObjective`,
  `Papers.arxiv_2210_16944.le_acq_of_isMaxOn_barrierAcqObjective`,
  `Papers.arxiv_2210_16944.le_acq_of_isMaxOn_barrierAcqObjective_of_le`,
  `Papers.arxiv_2210_16944.tendsto_acq_sSup_of_isMaxOn_barrierAcqObjective`.
* **Safe fallback selection and safety guarantee**:
  `Papers.arxiv_2210_16944.IsSafeBarrierSelection`,
  `Papers.arxiv_2210_16944.isSafeBarrierSelection_def`,
  `Papers.arxiv_2210_16944.isSafeBarrierSelection_iff`,
  `Papers.arxiv_2210_16944.eq_of_isSafeBarrierSelection_of_revealedSafeSet_eq_empty`,
  `Papers.arxiv_2210_16944.exists_isSafeBarrierSelection`,
  `Papers.arxiv_2210_16944.selectSafeBarrierDose`,
  `Papers.arxiv_2210_16944.selectSafeBarrierDose_def`,
  `Papers.arxiv_2210_16944.isSafeBarrierSelection_selectSafeBarrierDose`,
  `Papers.arxiv_2210_16944.selectSafeBarrierDose_of_revealedSafeSet_eq_empty`,
  `Papers.arxiv_2210_16944.feasible_of_isSafeBarrierSelection`,
  `Papers.arxiv_2210_16944.constraint_pos_of_isSafeBarrierSelection`,
  `Papers.arxiv_2210_16944.repaired_barrier_positive_witness`.

## Source correspondence

Corresponds to `pmlr-sample.tex`, Section 2
(`\section{Technical details}`, lines 158–210, `arXiv:2210.16944v1`):

* Eq. (1): `Papers.arxiv_2210_16944.feasibleSet`,
  `Papers.arxiv_2210_16944.IsOptimalDose`,
  `Papers.arxiv_2210_16944.exists_isOptimalDose_of_isCompact`.
* Unscaled safe region and log-barrier: `Papers.arxiv_2210_16944.unscaledRevealedSafeSet`,
  `Papers.arxiv_2210_16944.unscaledLogBarrierTerm`,
  `Papers.arxiv_2210_16944.revealedSafeSet_const_one`,
  `Papers.arxiv_2210_16944.logBarrierTerm_one`.
* Eq. (2): `Papers.arxiv_2210_16944.printedBarrierAcqObjective` (printed sign),
  `Papers.arxiv_2210_16944.barrierAcqObjective` (repaired sign),
  `Papers.arxiv_2210_16944.exists_isMaxOn_barrierAcqObjective`,
  `Papers.arxiv_2210_16944.le_acq_of_isMaxOn_barrierAcqObjective`,
  `Papers.arxiv_2210_16944.tendsto_acq_sSup_of_isMaxOn_barrierAcqObjective`.
* Known safe fallback rule: `Papers.arxiv_2210_16944.IsSafeBarrierSelection`,
  `Papers.arxiv_2210_16944.eq_of_isSafeBarrierSelection_of_revealedSafeSet_eq_empty`,
  `Papers.arxiv_2210_16944.exists_isSafeBarrierSelection`,
  `Papers.arxiv_2210_16944.selectSafeBarrierDose`.
* Assumption 1 and Theorem 1 (Eq. (3), Eq. (4)):
  `Papers.arxiv_2210_16944.gpLowerConfidence_le_of_abs_sub_le`,
  `Papers.arxiv_2210_16944.revealedSafeSet_subset_feasibleSet`,
  `Papers.arxiv_2210_16944.strictRevealedSafeSet_subset_feasibleSet`,
  `Papers.arxiv_2210_16944.constraint_pos_of_mem_strictRevealedSafeSet`,
  `Papers.arxiv_2210_16944.feasible_of_isSafeBarrierSelection`,
  `Papers.arxiv_2210_16944.constraint_pos_of_isSafeBarrierSelection`.

## Formalization notes

* **Eq. (2) (barrier sign discrepancy, `arXiv:2210.16944v1`)**: Eq. (2)
  prints the interior-point acquisition subproblem as maximizing
  $\mathcal{A}(x, d^k) - \tau \sum_{i=1}^m \mathcal{B}_i(x, d^k)$ with
  $\mathcal{B}_i(x, d) = \ln[\mu_i^{k-1}(x, d) - \sigma_i^{k-1}(x, d)]$ and $\tau > 0$. Because
  $\ln u \to -\infty$ as $u \to 0^+$, subtracting $\tau \sum_i \mathcal{B}_i$ drives the
  objective to $+\infty$ at boundary points where a GP lower confidence bound vanishes
  (`tendsto_printedBarrierAcqObjective_atTop_of_boundary_zero`), so no maximizer exists on the
  strict revealed safe set (`not_exists_isMaxOn_printedBarrierAcqObjective`,
  `erratum1_printed_minus_barrier_no_maximizer`). Replacing $-\tau$ by $+\tau$ yields
  `Papers.arxiv_2210_16944.barrierAcqObjective`, which corresponds to minimizing
  $-\mathcal{A} - \tau \sum_i \mathcal{B}_i$ (`barrierAcqObjective_eq_neg_minBarrier`), attains a
  global maximizer on every compact domain whose strict revealed safe set is nonempty
  (`exists_isMaxOn_barrierAcqObjective`), and recovers the supremum of $\mathcal{A}$ over the
  strict revealed safe set as $\tau \to 0^+$ (`tendsto_acq_sSup_of_isMaxOn_barrierAcqObjective`).
* **Confidence-scaling convention in Eq. (2) vs. Eq. (4)**: the safe set and
  log-barrier definitions in Section 2 are written unscaled ($\beta = 1$), whereas Eq. (4)
  in the proof of Theorem 1 states strict positivity of
  $\mu_i^{k-1} - \sqrt{\beta_i^k}\,\sigma_i^{k-1}$. The definitions `gpLowerConfidence`,
  `revealedSafeSet`, `strictRevealedSafeSet`, and `logBarrierTerm` carry explicit $\beta_i$ and
  specialize to the unscaled expressions at $\beta_i = 1$.
-/

@[expose] public section

open Filter Set Topology

namespace Papers.arxiv_2210_16944

/-! ### 1. Contextual constrained dose guidance problem -/

section Problem

variable {X : Type*} {m n_d : ℕ}

/-- Exact feasible dose set `{x ∈ S | ∀ i, 0 ≤ f i (x, d)}` at context `d`. -/
def feasibleSet (S : Set X) (f : Fin m → X × EuclideanSpace ℝ (Fin n_d) → ℝ)
    (d : EuclideanSpace ℝ (Fin n_d)) : Set X := {x ∈ S | ∀ i, 0 ≤ f i (x, d)}

/-- Definitional formula for `Papers.arxiv_2210_16944.feasibleSet`. -/
theorem feasibleSet_def (S : Set X) (f : Fin m → X × EuclideanSpace ℝ (Fin n_d) → ℝ)
    (d : EuclideanSpace ℝ (Fin n_d)) :
    feasibleSet S f d = {x ∈ S | ∀ i, 0 ≤ f i (x, d)} := rfl

/-- Membership characterization for `Papers.arxiv_2210_16944.feasibleSet`. -/
@[simp, grind =]
theorem mem_feasibleSet_iff {S : Set X} {f : Fin m → X × EuclideanSpace ℝ (Fin n_d) → ℝ}
    {d : EuclideanSpace ℝ (Fin n_d)} {x : X} :
    x ∈ feasibleSet S f d ↔ x ∈ S ∧ ∀ i, 0 ≤ f i (x, d) := Iff.rfl

/-- Every feasible dose belongs to the admissible dose set `S`. -/
theorem feasibleSet_subset {S : Set X} {f : Fin m → X × EuclideanSpace ℝ (Fin n_d) → ℝ}
    {d : EuclideanSpace ℝ (Fin n_d)} : feasibleSet S f d ⊆ S := fun _ hx ↦ hx.1

/-- Optimal dose predicate: `xStar` is feasible at context `d` and maximizes `f₀ (·, d)` over
`feasibleSet S f d`. -/
def IsOptimalDose (S : Set X) (f₀ : X × EuclideanSpace ℝ (Fin n_d) → ℝ)
    (f : Fin m → X × EuclideanSpace ℝ (Fin n_d) → ℝ)
    (d : EuclideanSpace ℝ (Fin n_d)) (xStar : X) : Prop :=
  xStar ∈ feasibleSet S f d ∧ IsMaxOn (fun x ↦ f₀ (x, d)) (feasibleSet S f d) xStar

/-- Definitional characterization of `Papers.arxiv_2210_16944.IsOptimalDose`. -/
theorem isOptimalDose_def (S : Set X) (f₀ : X × EuclideanSpace ℝ (Fin n_d) → ℝ)
    (f : Fin m → X × EuclideanSpace ℝ (Fin n_d) → ℝ)
    (d : EuclideanSpace ℝ (Fin n_d)) (xStar : X) :
    IsOptimalDose S f₀ f d xStar ↔
      xStar ∈ feasibleSet S f d ∧ IsMaxOn (fun x ↦ f₀ (x, d)) (feasibleSet S f d) xStar := Iff.rfl

/-- Expansion lemma for `Papers.arxiv_2210_16944.IsOptimalDose`. -/
@[simp, grind =]
theorem isOptimalDose_iff {S : Set X} {f₀ : X × EuclideanSpace ℝ (Fin n_d) → ℝ}
    {f : Fin m → X × EuclideanSpace ℝ (Fin n_d) → ℝ}
    {d : EuclideanSpace ℝ (Fin n_d)} {xStar : X} :
    IsOptimalDose S f₀ f d xStar ↔
      xStar ∈ feasibleSet S f d ∧ IsMaxOn (fun x ↦ f₀ (x, d)) (feasibleSet S f d) xStar := Iff.rfl

private lemma isCompact_sep_of_continuousOn [TopologicalSpace X] {S : Set X} (hS : IsCompact S)
    {ι : Type*} (g : ι → X → ℝ) (hg : ∀ i, ContinuousOn (g i) S) (c : ℝ) :
    IsCompact {x ∈ S | ∀ i, c ≤ g i x} := by
  let K : Set S := ⋂ i : ι, (fun x : S ↦ g i x.1) ⁻¹' Set.Ici c
  have hK_closed : IsClosed K := isClosed_iInter fun i ↦
    isClosed_Ici.preimage (continuousOn_iff_continuous_domRestrict.mp (hg i))
  have hK_compact : IsCompact K :=
    (isCompact_iff_isCompact_univ.mp hS).of_isClosed_subset hK_closed (Set.subset_univ K)
  have himg : Subtype.val '' K = {x ∈ S | ∀ i, c ≤ g i x} := by
    ext x
    simp only [K, Set.mem_image, Set.mem_iInter, Set.mem_preimage, Set.mem_Ici, Subtype.exists,
      exists_and_right, exists_eq_right, Set.mem_ofPred_eq, exists_prop]
  rw [← himg]
  exact hK_compact.image continuous_subtype_val

/-- **Weierstrass existence theorem for constrained dose guidance**: on any topological space `X`,
if `S` is compact, `feasibleSet S f d` is nonempty, and `f₀ (·, d)` and every `f i (·, d)` are
continuous on `S`, then an optimal dose exists. -/
theorem exists_isOptimalDose_of_isCompact [TopologicalSpace X]
    {S : Set X} {f₀ : X × EuclideanSpace ℝ (Fin n_d) → ℝ}
    {f : Fin m → X × EuclideanSpace ℝ (Fin n_d) → ℝ} {d : EuclideanSpace ℝ (Fin n_d)}
    (hS : IsCompact S) (hne : (feasibleSet S f d).Nonempty)
    (hf₀ : ContinuousOn (fun x ↦ f₀ (x, d)) S)
    (hf : ∀ i, ContinuousOn (fun x ↦ f i (x, d)) S) :
    ∃ xStar, IsOptimalDose S f₀ f d xStar := by
  have hK : IsCompact (feasibleSet S f d) :=
    isCompact_sep_of_continuousOn hS (fun i x ↦ f i (x, d)) hf 0
  exact hK.exists_isMaxOn hne (hf₀.mono feasibleSet_subset)

end Problem

/-! ### 2. Gaussian process lower confidence bounds, revealed safe sets, and log-barriers -/

section ConfidenceAndSafeSets

variable {X : Type*} {m n_d : ℕ}

/-- Gaussian process lower confidence bound `μ (x, d) - Real.sqrt β * σ (x, d)`. -/
noncomputable def gpLowerConfidence (μ σ : X × EuclideanSpace ℝ (Fin n_d) → ℝ) (β : ℝ)
    (x : X) (d : EuclideanSpace ℝ (Fin n_d)) : ℝ := μ (x, d) - Real.sqrt β * σ (x, d)

/-- Definitional formula for `Papers.arxiv_2210_16944.gpLowerConfidence`. -/
theorem gpLowerConfidence_def (μ σ : X × EuclideanSpace ℝ (Fin n_d) → ℝ) (β : ℝ)
    (x : X) (d : EuclideanSpace ℝ (Fin n_d)) :
    gpLowerConfidence μ σ β x d = μ (x, d) - Real.sqrt β * σ (x, d) := rfl

/-- Unscaled (`β = 1`) specialization of `Papers.arxiv_2210_16944.gpLowerConfidence`. -/
@[simp, grind =]
theorem gpLowerConfidence_one (μ σ : X × EuclideanSpace ℝ (Fin n_d) → ℝ)
    (x : X) (d : EuclideanSpace ℝ (Fin n_d)) :
    gpLowerConfidence μ σ 1 x d = μ (x, d) - σ (x, d) := by simp [gpLowerConfidence_def]

/-- Zero-confidence (`β = 0`) specialization of `Papers.arxiv_2210_16944.gpLowerConfidence`. -/
@[simp, grind =]
theorem gpLowerConfidence_zero (μ σ : X × EuclideanSpace ℝ (Fin n_d) → ℝ)
    (x : X) (d : EuclideanSpace ℝ (Fin n_d)) :
    gpLowerConfidence μ σ 0 x d = μ (x, d) := by simp [gpLowerConfidence_def]

/-- Continuity of `gpLowerConfidence μ σ β · d` on `S` from continuity of `μ (·, d)` and
`σ (·, d)` on `S`. -/
theorem continuousOn_gpLowerConfidence [TopologicalSpace X] {S : Set X}
    {μ σ : X × EuclideanSpace ℝ (Fin n_d) → ℝ} {β : ℝ} {d : EuclideanSpace ℝ (Fin n_d)}
    (hμ : ContinuousOn (fun x ↦ μ (x, d)) S) (hσ : ContinuousOn (fun x ↦ σ (x, d)) S) :
    ContinuousOn (fun x ↦ gpLowerConfidence μ σ β x d) S :=
  (hμ.sub ((continuousOn_const : ContinuousOn (fun _ : X ↦ Real.sqrt β) S).mul hσ)).congr
    fun _ _ ↦ by simp only [gpLowerConfidence_def, Pi.sub_apply, Pi.mul_apply]

/-- Deterministic confidence-interval lower bound: if `0 ≤ β` and
`|fVal - μ (x, d)| ≤ Real.sqrt β * σ (x, d)`, then `gpLowerConfidence μ σ β x d ≤ fVal`. -/
theorem gpLowerConfidence_le_of_abs_sub_le {μ σ : X × EuclideanSpace ℝ (Fin n_d) → ℝ}
    {β fVal : ℝ} {x : X} {d : EuclideanSpace ℝ (Fin n_d)} (_hβ : 0 ≤ β)
    (hbound : |fVal - μ (x, d)| ≤ Real.sqrt β * σ (x, d)) :
    gpLowerConfidence μ σ β x d ≤ fVal := by
  rw [gpLowerConfidence_def]
  linarith [(abs_sub_le_iff.mp hbound).2]

/-- Unscaled partially revealed safe region `{x ∈ S | ∀ i, 0 ≤ μ i (x, d) - σ i (x, d)}`. -/
def unscaledRevealedSafeSet (S : Set X) (μ σ : Fin m → X × EuclideanSpace ℝ (Fin n_d) → ℝ)
    (d : EuclideanSpace ℝ (Fin n_d)) : Set X := {x ∈ S | ∀ i, 0 ≤ μ i (x, d) - σ i (x, d)}

/-- Definitional formula for `Papers.arxiv_2210_16944.unscaledRevealedSafeSet`. -/
theorem unscaledRevealedSafeSet_def (S : Set X)
    (μ σ : Fin m → X × EuclideanSpace ℝ (Fin n_d) → ℝ) (d : EuclideanSpace ℝ (Fin n_d)) :
    unscaledRevealedSafeSet S μ σ d = {x ∈ S | ∀ i, 0 ≤ μ i (x, d) - σ i (x, d)} := rfl

/-- Membership characterization for `Papers.arxiv_2210_16944.unscaledRevealedSafeSet`. -/
@[simp, grind =]
theorem mem_unscaledRevealedSafeSet_iff {S : Set X}
    {μ σ : Fin m → X × EuclideanSpace ℝ (Fin n_d) → ℝ} {d : EuclideanSpace ℝ (Fin n_d)}
    {x : X} :
    x ∈ unscaledRevealedSafeSet S μ σ d ↔ x ∈ S ∧ ∀ i, 0 ≤ μ i (x, d) - σ i (x, d) := Iff.rfl

/-- Confidence-scaled partially revealed safe region
`{x ∈ S | ∀ i, 0 ≤ gpLowerConfidence (μ i) (σ i) (β i) x d}`. -/
def revealedSafeSet (S : Set X) (μ σ : Fin m → X × EuclideanSpace ℝ (Fin n_d) → ℝ)
    (β : Fin m → ℝ) (d : EuclideanSpace ℝ (Fin n_d)) : Set X :=
  {x ∈ S | ∀ i, 0 ≤ gpLowerConfidence (μ i) (σ i) (β i) x d}

/-- Definitional formula for `Papers.arxiv_2210_16944.revealedSafeSet`. -/
theorem revealedSafeSet_def (S : Set X) (μ σ : Fin m → X × EuclideanSpace ℝ (Fin n_d) → ℝ)
    (β : Fin m → ℝ) (d : EuclideanSpace ℝ (Fin n_d)) :
    revealedSafeSet S μ σ β d =
      {x ∈ S | ∀ i, 0 ≤ gpLowerConfidence (μ i) (σ i) (β i) x d} := rfl

/-- Membership characterization for `Papers.arxiv_2210_16944.revealedSafeSet`. -/
@[simp, grind =]
theorem mem_revealedSafeSet_iff {S : Set X} {μ σ : Fin m → X × EuclideanSpace ℝ (Fin n_d) → ℝ}
    {β : Fin m → ℝ} {d : EuclideanSpace ℝ (Fin n_d)} {x : X} :
    x ∈ revealedSafeSet S μ σ β d ↔
      x ∈ S ∧ ∀ i, 0 ≤ gpLowerConfidence (μ i) (σ i) (β i) x d := Iff.rfl

/-- Every point of `revealedSafeSet S μ σ β d` lies in `S`. -/
theorem revealedSafeSet_subset {S : Set X} {μ σ : Fin m → X × EuclideanSpace ℝ (Fin n_d) → ℝ}
    {β : Fin m → ℝ} {d : EuclideanSpace ℝ (Fin n_d)} :
    revealedSafeSet S μ σ β d ⊆ S := fun _ hx ↦ hx.1

/-- At unit confidence `β = fun _ ↦ 1`, `revealedSafeSet` equals `unscaledRevealedSafeSet`. -/
theorem revealedSafeSet_const_one (S : Set X) (μ σ : Fin m → X × EuclideanSpace ℝ (Fin n_d) → ℝ)
    (d : EuclideanSpace ℝ (Fin n_d)) :
    revealedSafeSet S μ σ (fun _ ↦ 1) d = unscaledRevealedSafeSet S μ σ d := by
  ext x
  simp

/-- Antitonicity of `revealedSafeSet` in `β`: when `0 ≤ σ i (x, d)` on `S` and
`∀ i, β₁ i ≤ β₂ i`, `revealedSafeSet S μ σ β₂ d ⊆ revealedSafeSet S μ σ β₁ d`. -/
theorem revealedSafeSet_antitone_beta {S : Set X}
    {μ σ : Fin m → X × EuclideanSpace ℝ (Fin n_d) → ℝ}
    {β₁ β₂ : Fin m → ℝ} {d : EuclideanSpace ℝ (Fin n_d)}
    (hσ : ∀ x ∈ S, ∀ i, 0 ≤ σ i (x, d)) (hβ : ∀ i, β₁ i ≤ β₂ i) :
    revealedSafeSet S μ σ β₂ d ⊆ revealedSafeSet S μ σ β₁ d := by
  intro x hx
  refine ⟨hx.1, fun i ↦ (hx.2 i).trans ?_⟩
  simp only [gpLowerConfidence_def]
  exact sub_le_sub_left
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hβ i)) (hσ x hx.1 i)) _

/-- If `∀ i, 0 ≤ β i` and every constraint lies in its GP lower confidence band on `S`, then
`revealedSafeSet S μ σ β d ⊆ feasibleSet S f d`. -/
theorem revealedSafeSet_subset_feasibleSet {S : Set X}
    {f μ σ : Fin m → X × EuclideanSpace ℝ (Fin n_d) → ℝ}
    {β : Fin m → ℝ} {d : EuclideanSpace ℝ (Fin n_d)} (hβ : ∀ i, 0 ≤ β i)
    (hbound : ∀ x ∈ S, ∀ i, |f i (x, d) - μ i (x, d)| ≤ Real.sqrt (β i) * σ i (x, d)) :
    revealedSafeSet S μ σ β d ⊆ feasibleSet S f d :=
  fun x hx ↦ ⟨hx.1, fun i ↦
    (hx.2 i).trans (gpLowerConfidence_le_of_abs_sub_le (hβ i) (hbound x hx.1 i))⟩

/-- Strict interior of the confidence-scaled revealed safe region, where every GP lower
confidence bound is strictly positive. -/
def strictRevealedSafeSet (S : Set X) (μ σ : Fin m → X × EuclideanSpace ℝ (Fin n_d) → ℝ)
    (β : Fin m → ℝ) (d : EuclideanSpace ℝ (Fin n_d)) : Set X :=
  {x ∈ S | ∀ i, 0 < gpLowerConfidence (μ i) (σ i) (β i) x d}

/-- Definitional formula for `Papers.arxiv_2210_16944.strictRevealedSafeSet`. -/
theorem strictRevealedSafeSet_def (S : Set X)
    (μ σ : Fin m → X × EuclideanSpace ℝ (Fin n_d) → ℝ)
    (β : Fin m → ℝ) (d : EuclideanSpace ℝ (Fin n_d)) :
    strictRevealedSafeSet S μ σ β d =
      {x ∈ S | ∀ i, 0 < gpLowerConfidence (μ i) (σ i) (β i) x d} := rfl

/-- Membership characterization for `Papers.arxiv_2210_16944.strictRevealedSafeSet`. -/
@[simp, grind =]
theorem mem_strictRevealedSafeSet_iff {S : Set X}
    {μ σ : Fin m → X × EuclideanSpace ℝ (Fin n_d) → ℝ}
    {β : Fin m → ℝ} {d : EuclideanSpace ℝ (Fin n_d)} {x : X} :
    x ∈ strictRevealedSafeSet S μ σ β d ↔
      x ∈ S ∧ ∀ i, 0 < gpLowerConfidence (μ i) (σ i) (β i) x d := Iff.rfl

/-- Every point of `strictRevealedSafeSet S μ σ β d` lies in `S`. -/
theorem strictRevealedSafeSet_subset {S : Set X}
    {μ σ : Fin m → X × EuclideanSpace ℝ (Fin n_d) → ℝ}
    {β : Fin m → ℝ} {d : EuclideanSpace ℝ (Fin n_d)} :
    strictRevealedSafeSet S μ σ β d ⊆ S := fun _ hx ↦ hx.1

/-- `strictRevealedSafeSet S μ σ β d ⊆ revealedSafeSet S μ σ β d`. -/
theorem strictRevealedSafeSet_subset_revealedSafeSet {S : Set X}
    {μ σ : Fin m → X × EuclideanSpace ℝ (Fin n_d) → ℝ}
    {β : Fin m → ℝ} {d : EuclideanSpace ℝ (Fin n_d)} :
    strictRevealedSafeSet S μ σ β d ⊆ revealedSafeSet S μ σ β d :=
  fun _ hx ↦ ⟨hx.1, fun i ↦ (hx.2 i).le⟩

/-- Under uniform GP calibration on `S` with `∀ i, 0 ≤ β i`,
`strictRevealedSafeSet S μ σ β d ⊆ feasibleSet S f d`. -/
theorem strictRevealedSafeSet_subset_feasibleSet {S : Set X}
    {f μ σ : Fin m → X × EuclideanSpace ℝ (Fin n_d) → ℝ}
    {β : Fin m → ℝ} {d : EuclideanSpace ℝ (Fin n_d)} (hβ : ∀ i, 0 ≤ β i)
    (hbound : ∀ x ∈ S, ∀ i, |f i (x, d) - μ i (x, d)| ≤ Real.sqrt (β i) * σ i (x, d)) :
    strictRevealedSafeSet S μ σ β d ⊆ feasibleSet S f d :=
  strictRevealedSafeSet_subset_revealedSafeSet.trans (revealedSafeSet_subset_feasibleSet hβ hbound)

/-- Under uniform GP calibration on `S` with `∀ i, 0 ≤ β i`, every constraint is strictly
positive on `strictRevealedSafeSet S μ σ β d`. -/
theorem constraint_pos_of_mem_strictRevealedSafeSet {S : Set X}
    {f μ σ : Fin m → X × EuclideanSpace ℝ (Fin n_d) → ℝ}
    {β : Fin m → ℝ} {d : EuclideanSpace ℝ (Fin n_d)} {x : X}
    (hβ : ∀ i, 0 ≤ β i)
    (hbound : ∀ y ∈ S, ∀ i, |f i (y, d) - μ i (y, d)| ≤ Real.sqrt (β i) * σ i (y, d))
    (hx : x ∈ strictRevealedSafeSet S μ σ β d) (i : Fin m) : 0 < f i (x, d) :=
  (hx.2 i).trans_le (gpLowerConfidence_le_of_abs_sub_le (hβ i) (hbound x hx.1 i))

/-- Unscaled log-barrier term `Real.log (μ (x, d) - σ (x, d))`. -/
noncomputable def unscaledLogBarrierTerm (μ σ : X × EuclideanSpace ℝ (Fin n_d) → ℝ)
    (x : X) (d : EuclideanSpace ℝ (Fin n_d)) : ℝ := Real.log (μ (x, d) - σ (x, d))

/-- Definitional formula for `Papers.arxiv_2210_16944.unscaledLogBarrierTerm`. -/
theorem unscaledLogBarrierTerm_def (μ σ : X × EuclideanSpace ℝ (Fin n_d) → ℝ)
    (x : X) (d : EuclideanSpace ℝ (Fin n_d)) :
    unscaledLogBarrierTerm μ σ x d = Real.log (μ (x, d) - σ (x, d)) := rfl

/-- Confidence-scaled log-barrier term `Real.log (gpLowerConfidence μ σ β x d)`. -/
noncomputable def logBarrierTerm (μ σ : X × EuclideanSpace ℝ (Fin n_d) → ℝ) (β : ℝ)
    (x : X) (d : EuclideanSpace ℝ (Fin n_d)) : ℝ := Real.log (gpLowerConfidence μ σ β x d)

/-- Definitional formula for `Papers.arxiv_2210_16944.logBarrierTerm`. -/
theorem logBarrierTerm_def (μ σ : X × EuclideanSpace ℝ (Fin n_d) → ℝ) (β : ℝ)
    (x : X) (d : EuclideanSpace ℝ (Fin n_d)) :
    logBarrierTerm μ σ β x d = Real.log (gpLowerConfidence μ σ β x d) := rfl

/-- At `β = 1`, `logBarrierTerm` reduces to `unscaledLogBarrierTerm`. -/
@[simp, grind =]
theorem logBarrierTerm_one (μ σ : X × EuclideanSpace ℝ (Fin n_d) → ℝ)
    (x : X) (d : EuclideanSpace ℝ (Fin n_d)) :
    logBarrierTerm μ σ 1 x d = unscaledLogBarrierTerm μ σ x d := by
  simp [logBarrierTerm_def, unscaledLogBarrierTerm_def]

end ConfidenceAndSafeSets

/-! ### 3. Interior-point acquisition subproblem: barrier sign analysis and repaired theory -/

section BarrierSubproblem

variable {X : Type*} {m n_d : ℕ}

/-- Printed minus-sign barrier acquisition objective
`A (x, d) - τ * ∑ i : Fin m, logBarrierTerm (μ i) (σ i) (β i) x d` from Eq. (2). -/
noncomputable def printedBarrierAcqObjective (A : X × EuclideanSpace ℝ (Fin n_d) → ℝ)
    (μ σ : Fin m → X × EuclideanSpace ℝ (Fin n_d) → ℝ) (β : Fin m → ℝ) (τ : ℝ)
    (x : X) (d : EuclideanSpace ℝ (Fin n_d)) : ℝ :=
  A (x, d) - τ * ∑ i : Fin m, logBarrierTerm (μ i) (σ i) (β i) x d

/-- Definitional formula for `Papers.arxiv_2210_16944.printedBarrierAcqObjective`. -/
theorem printedBarrierAcqObjective_def (A : X × EuclideanSpace ℝ (Fin n_d) → ℝ)
    (μ σ : Fin m → X × EuclideanSpace ℝ (Fin n_d) → ℝ) (β : Fin m → ℝ) (τ : ℝ)
    (x : X) (d : EuclideanSpace ℝ (Fin n_d)) :
    printedBarrierAcqObjective A μ σ β τ x d =
      A (x, d) - τ * ∑ i : Fin m, logBarrierTerm (μ i) (σ i) (β i) x d :=
  rfl

/-- **Boundary divergence of the printed minus-sign objective**: on `S = Set.Icc a b` with
`a < xCrit ≤ b`, `0 < τ`, continuous `A, μ, σ` on `S`, `Set.Ico a xCrit ⊆ strictRevealedSafeSet`,
`gpLowerConfidence (μ i₀) (σ i₀) (β i₀) xCrit d = 0`, and all other lower confidence bounds
strictly positive at `xCrit`, the printed objective tends to `+∞` as `x → xCrit⁻`. -/
theorem tendsto_printedBarrierAcqObjective_atTop_of_boundary_zero {a xCrit b : ℝ}
    (hax : a < xCrit) (hxb : xCrit ≤ b)
    {A : ℝ × EuclideanSpace ℝ (Fin n_d) → ℝ}
    {μ σ : Fin m → ℝ × EuclideanSpace ℝ (Fin n_d) → ℝ}
    {β : Fin m → ℝ} {τ : ℝ} {d : EuclideanSpace ℝ (Fin n_d)} (hτ : 0 < τ)
    (hA : ContinuousOn (fun x ↦ A (x, d)) (Set.Icc a b))
    (hμ : ∀ i, ContinuousOn (fun x ↦ μ i (x, d)) (Set.Icc a b))
    (hσ : ∀ i, ContinuousOn (fun x ↦ σ i (x, d)) (Set.Icc a b))
    (hsub : Set.Ico a xCrit ⊆ strictRevealedSafeSet (Set.Icc a b) μ σ β d)
    {i₀ : Fin m} (hi₀_zero : gpLowerConfidence (μ i₀) (σ i₀) (β i₀) xCrit d = 0)
    (hi_pos : ∀ i ≠ i₀, 0 < gpLowerConfidence (μ i) (σ i) (β i) xCrit d) :
    Tendsto (fun x ↦ printedBarrierAcqObjective A μ σ β τ x d) (𝓝[<] xCrit) atTop := by
  have hxCrit_mem : xCrit ∈ Set.Icc a b := ⟨hax.le, hxb⟩
  have hIco_mem : Set.Ico a xCrit ∈ 𝓝[<] xCrit :=
    Filter.inter_mem (nhdsWithin_le_nhds (Ici_mem_nhds hax)) self_mem_nhdsWithin
  have hle_filter : 𝓝[<] xCrit ≤ 𝓝[Set.Icc a b] xCrit :=
    nhdsWithin_le_iff.mpr (Filter.mem_of_superset hIco_mem fun _ hx ↦ ⟨hx.1, hx.2.le.trans hxb⟩)
  have hA_lim : Tendsto (fun x ↦ A (x, d)) (𝓝[<] xCrit) (𝓝 (A (xCrit, d))) :=
    (hA xCrit hxCrit_mem).mono_left hle_filter
  have hg_lim : ∀ i, Tendsto (fun x ↦ gpLowerConfidence (μ i) (σ i) (β i) x d) (𝓝[<] xCrit)
      (𝓝 (gpLowerConfidence (μ i) (σ i) (β i) xCrit d)) :=
    fun i ↦ ((continuousOn_gpLowerConfidence (hμ i) (hσ i)) xCrit hxCrit_mem).mono_left hle_filter
  have hi₀_gt : Tendsto (fun x ↦ gpLowerConfidence (μ i₀) (σ i₀) (β i₀) x d)
      (𝓝[<] xCrit) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa [hi₀_zero] using hg_lim i₀, ?_⟩
    filter_upwards [hIco_mem] with x hx
    exact (mem_strictRevealedSafeSet_iff.mp (hsub hx)).2 i₀
  have hlog_i₀ : Tendsto (fun x ↦ logBarrierTerm (μ i₀) (σ i₀) (β i₀) x d) (𝓝[<] xCrit) atBot :=
    (by simpa only [logBarrierTerm_def, Function.comp_def] using
      Real.tendsto_log_nhdsGT_zero.comp hi₀_gt)
  have hrest : Tendsto
      (fun x ↦ ∑ i ∈ Finset.univ.erase i₀, logBarrierTerm (μ i) (σ i) (β i) x d) (𝓝[<] xCrit)
      (𝓝 (∑ i ∈ Finset.univ.erase i₀, logBarrierTerm (μ i) (σ i) (β i) xCrit d)) :=
    tendsto_finsetSum _ fun i hi ↦
      (Real.continuousAt_log (hi_pos i (Finset.ne_of_mem_erase hi)).ne').tendsto.comp (hg_lim i)
  have hsum_bot : Tendsto (fun x ↦ ∑ i : Fin m, logBarrierTerm (μ i) (σ i) (β i) x d)
      (𝓝[<] xCrit) atBot := by
    rw [show (fun x ↦ ∑ i : Fin m, logBarrierTerm (μ i) (σ i) (β i) x d) =
        fun x ↦ logBarrierTerm (μ i₀) (σ i₀) (β i₀) x d +
          ∑ i ∈ Finset.univ.erase i₀, logBarrierTerm (μ i) (σ i) (β i) x d from
      funext fun x ↦ (Finset.add_sum_erase _ _ (Finset.mem_univ i₀)).symm]
    exact hlog_i₀.atBot_add hrest
  have hneg_top : Tendsto (fun x ↦ -(τ * ∑ i : Fin m, logBarrierTerm (μ i) (σ i) (β i) x d))
      (𝓝[<] xCrit) atTop :=
    tendsto_neg_atBot_atTop.comp (hsum_bot.const_mul_atBot hτ)
  simpa only [printedBarrierAcqObjective_def, sub_eq_add_neg] using hA_lim.add_atTop hneg_top

/-- **General non-existence of maximizers for the printed minus-sign objective**: under the
boundary-zero hypotheses of `tendsto_printedBarrierAcqObjective_atTop_of_boundary_zero`,
`printedBarrierAcqObjective` admits no maximizer on
`strictRevealedSafeSet (Set.Icc a b) μ σ β d`. -/
theorem not_exists_isMaxOn_printedBarrierAcqObjective {a xCrit b : ℝ}
    (hax : a < xCrit) (hxb : xCrit ≤ b) {A : ℝ × EuclideanSpace ℝ (Fin n_d) → ℝ}
    {μ σ : Fin m → ℝ × EuclideanSpace ℝ (Fin n_d) → ℝ} {β : Fin m → ℝ} {τ : ℝ}
    {d : EuclideanSpace ℝ (Fin n_d)} (hτ : 0 < τ)
    (hA : ContinuousOn (fun x ↦ A (x, d)) (Set.Icc a b))
    (hμ : ∀ i, ContinuousOn (fun x ↦ μ i (x, d)) (Set.Icc a b))
    (hσ : ∀ i, ContinuousOn (fun x ↦ σ i (x, d)) (Set.Icc a b))
    (hsub : Set.Ico a xCrit ⊆ strictRevealedSafeSet (Set.Icc a b) μ σ β d)
    {i₀ : Fin m} (hi₀_zero : gpLowerConfidence (μ i₀) (σ i₀) (β i₀) xCrit d = 0)
    (hi_pos : ∀ i ≠ i₀, 0 < gpLowerConfidence (μ i) (σ i) (β i) xCrit d) :
    ¬ ∃ xStar ∈ strictRevealedSafeSet (Set.Icc a b) μ σ β d,
      IsMaxOn (fun x ↦ printedBarrierAcqObjective A μ σ β τ x d)
        (strictRevealedSafeSet (Set.Icc a b) μ σ β d) xStar := by
  rintro ⟨xStar, _, hxStar_max⟩
  have hlim := tendsto_printedBarrierAcqObjective_atTop_of_boundary_zero hax hxb hτ hA hμ hσ hsub
    hi₀_zero hi_pos
  have hIco_mem : Set.Ico a xCrit ∈ 𝓝[<] xCrit :=
    Filter.inter_mem (nhdsWithin_le_nhds (Ici_mem_nhds hax)) self_mem_nhdsWithin
  have : (𝓝[<] xCrit).NeBot := nhdsLT_neBot_of_exists_lt ⟨a, hax⟩
  obtain ⟨x, hx_Ico, hx_gt⟩ :=
    ((Filter.eventually_iff.mpr hIco_mem).and (hlim.eventually_ge_atTop
      (printedBarrierAcqObjective A μ σ β τ xStar d + 1))).exists
  have hle : printedBarrierAcqObjective A μ σ β τ x d ≤
      printedBarrierAcqObjective A μ σ β τ xStar d := hxStar_max (hsub hx_Ico)
  linarith

private lemma witness_strictRevealedSafeSet (d : EuclideanSpace ℝ (Fin 1)) :
    strictRevealedSafeSet (Set.Icc (0 : ℝ) 1)
      (fun (_ : Fin 1) (p : ℝ × EuclideanSpace ℝ (Fin 1)) ↦ 3 / 4 - p.1)
      (fun _ _ ↦ 1 / 4) (fun _ ↦ 1) d = Set.Ico 0 (1 / 2) := by
  ext x
  simp only [mem_strictRevealedSafeSet_iff, gpLowerConfidence_one, Set.mem_Icc, Set.mem_Ico,
    Fin.forall_fin_one]
  exact ⟨fun ⟨⟨hx0, _⟩, h⟩ ↦ ⟨hx0, by linarith⟩, fun ⟨hx0, h⟩ ↦ ⟨⟨hx0, by linarith⟩, by linarith⟩⟩

/-- **Concrete unscaled (`β = 1`) witness refuting maximization of the printed minus-sign
objective (Eq. (2))**: on `S = Set.Icc (0 : ℝ) 1`, `n_d = 1`, `m = 1`, for every
`0 < τ` and context `d`, with safe baseline `x₀ = 0 ∈ feasibleSet S f d`, affine constraint
`f 0 (x, d) = 1 / 2 - x`, GP posterior `μ 0 (x, d) = 3 / 4 - x`, `σ 0 (x, d) = 1 / 4`, and
acquisition `A (x, d) = x`, the calibration bound `|f - μ| ≤ σ` holds everywhere,
`strictRevealedSafeSet S μ σ (fun _ ↦ 1) d = Set.Ico 0 (1 / 2)` is nonempty, and
`printedBarrierAcqObjective` has no maximizer on `strictRevealedSafeSet`. -/
theorem erratum1_printed_minus_barrier_no_maximizer (d : EuclideanSpace ℝ (Fin 1))
    {τ : ℝ} (hτ : 0 < τ) :
    let S : Set ℝ := Set.Icc 0 1
    let f : Fin 1 → ℝ × EuclideanSpace ℝ (Fin 1) → ℝ := fun _ p ↦ 1 / 2 - p.1
    let μ : Fin 1 → ℝ × EuclideanSpace ℝ (Fin 1) → ℝ := fun _ p ↦ 3 / 4 - p.1
    let σ : Fin 1 → ℝ × EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ ↦ 1 / 4
    let A : ℝ × EuclideanSpace ℝ (Fin 1) → ℝ := fun p ↦ p.1
    (0 : ℝ) ∈ feasibleSet S f d ∧
      (∀ x i, |f i (x, d) - μ i (x, d)| ≤ Real.sqrt 1 * σ i (x, d)) ∧
      strictRevealedSafeSet S μ σ (fun _ ↦ 1) d = Set.Ico 0 (1 / 2) ∧
      (strictRevealedSafeSet S μ σ (fun _ ↦ 1) d).Nonempty ∧
      ¬ ∃ xStar ∈ strictRevealedSafeSet S μ σ (fun _ ↦ 1) d,
        IsMaxOn (fun x ↦ printedBarrierAcqObjective A μ σ (fun _ ↦ 1) τ x d)
          (strictRevealedSafeSet S μ σ (fun _ ↦ 1) d) xStar := by
  let S : Set ℝ := Set.Icc 0 1
  let f : Fin 1 → ℝ × EuclideanSpace ℝ (Fin 1) → ℝ := fun _ p ↦ 1 / 2 - p.1
  let μ : Fin 1 → ℝ × EuclideanSpace ℝ (Fin 1) → ℝ := fun _ p ↦ 3 / 4 - p.1
  let σ : Fin 1 → ℝ × EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ ↦ 1 / 4
  let A : ℝ × EuclideanSpace ℝ (Fin 1) → ℝ := fun p ↦ p.1
  change (0 : ℝ) ∈ feasibleSet S f d ∧
      (∀ x i, |f i (x, d) - μ i (x, d)| ≤ Real.sqrt 1 * σ i (x, d)) ∧
      strictRevealedSafeSet S μ σ (fun _ ↦ 1) d = Set.Ico 0 (1 / 2) ∧
      (strictRevealedSafeSet S μ σ (fun _ ↦ 1) d).Nonempty ∧
      ¬ ∃ xStar ∈ strictRevealedSafeSet S μ σ (fun _ ↦ 1) d,
        IsMaxOn (fun x ↦ printedBarrierAcqObjective A μ σ (fun _ ↦ 1) τ x d)
          (strictRevealedSafeSet S μ σ (fun _ ↦ 1) d) xStar
  have hstrict : strictRevealedSafeSet S μ σ (fun _ ↦ 1) d = Set.Ico 0 (1 / 2) :=
    witness_strictRevealedSafeSet d
  have hcal : ∀ x i, |f i (x, d) - μ i (x, d)| ≤ Real.sqrt 1 * σ i (x, d) := by
    intro x _
    simp [f, μ, σ]
    norm_num
  have h0_mem : (0 : ℝ) ∈ strictRevealedSafeSet S μ σ (fun _ ↦ 1) d := by
    rw [hstrict]
    norm_num
  refine ⟨by simp [feasibleSet_def, S, f], hcal, hstrict, ⟨0, h0_mem⟩, ?_⟩
  refine not_exists_isMaxOn_printedBarrierAcqObjective (a := 0) (xCrit := 1 / 2) (b := 1)
    (by norm_num) (by norm_num) hτ (by fun_prop) (fun _ ↦ by fun_prop) (fun _ ↦ by fun_prop)
    (by rw [hstrict]) (i₀ := 0) ?_ fun i hi ↦ absurd (Subsingleton.elim i 0) hi
  simp only [gpLowerConfidence_one, μ, σ]
  norm_num

/-- Repaired interior-point barrier acquisition objective
`A (x, d) + τ * ∑ i : Fin m, logBarrierTerm (μ i) (σ i) (β i) x d`. -/
noncomputable def barrierAcqObjective (A : X × EuclideanSpace ℝ (Fin n_d) → ℝ)
    (μ σ : Fin m → X × EuclideanSpace ℝ (Fin n_d) → ℝ) (β : Fin m → ℝ) (τ : ℝ)
    (x : X) (d : EuclideanSpace ℝ (Fin n_d)) : ℝ :=
  A (x, d) + τ * ∑ i : Fin m, logBarrierTerm (μ i) (σ i) (β i) x d

/-- Definitional formula for `Papers.arxiv_2210_16944.barrierAcqObjective`. -/
theorem barrierAcqObjective_def (A : X × EuclideanSpace ℝ (Fin n_d) → ℝ)
    (μ σ : Fin m → X × EuclideanSpace ℝ (Fin n_d) → ℝ) (β : Fin m → ℝ) (τ : ℝ)
    (x : X) (d : EuclideanSpace ℝ (Fin n_d)) :
    barrierAcqObjective A μ σ β τ x d =
      A (x, d) + τ * ∑ i : Fin m, logBarrierTerm (μ i) (σ i) (β i) x d := rfl

/-- Minimization-duality identity: maximizing `barrierAcqObjective` equals minimizing the negated
acquisition plus standard minimization log-barrier `-A (x, d) - τ * ∑ i, logBarrierTerm ...`. -/
theorem barrierAcqObjective_eq_neg_minBarrier (A : X × EuclideanSpace ℝ (Fin n_d) → ℝ)
    (μ σ : Fin m → X × EuclideanSpace ℝ (Fin n_d) → ℝ) (β : Fin m → ℝ) (τ : ℝ)
    (x : X) (d : EuclideanSpace ℝ (Fin n_d)) :
    barrierAcqObjective A μ σ β τ x d =
      -((-A (x, d)) - τ * ∑ i : Fin m, logBarrierTerm (μ i) (σ i) (β i) x d) := by
  rw [barrierAcqObjective_def]
  ring

/-- Equivalence between maximizing `barrierAcqObjective` and minimizing
`-A (·, d) - τ * ∑ i, logBarrierTerm ...` on any set `T`. -/
theorem isMaxOn_barrierAcqObjective_iff_isMinOn {T : Set X} {A : X × EuclideanSpace ℝ (Fin n_d) → ℝ}
    {μ σ : Fin m → X × EuclideanSpace ℝ (Fin n_d) → ℝ} {β : Fin m → ℝ} {τ : ℝ}
    {d : EuclideanSpace ℝ (Fin n_d)} {xStar : X} :
    IsMaxOn (fun x ↦ barrierAcqObjective A μ σ β τ x d) T xStar ↔
      IsMinOn
        (fun x ↦ -A (x, d) - τ * ∑ i : Fin m, logBarrierTerm (μ i) (σ i) (β i) x d) T xStar := by
  simp only [isMaxOn_iff, isMinOn_iff, barrierAcqObjective_eq_neg_minBarrier]
  refine ⟨fun h y hy ↦ ?_, fun h y hy ↦ ?_⟩
  · linarith [h y hy]
  · linarith [h y hy]

private lemma exists_upper_bound_gpLowerConfidence [TopologicalSpace X] {S : Set X}
    (hS : IsCompact S) (hne : S.Nonempty) (d : EuclideanSpace ℝ (Fin n_d))
    {μ σ : Fin m → X × EuclideanSpace ℝ (Fin n_d) → ℝ}
    (hμ : ∀ i, ContinuousOn (fun x ↦ μ i (x, d)) S)
    (hσ : ∀ i, ContinuousOn (fun x ↦ σ i (x, d)) S) (β : Fin m → ℝ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ x ∈ S, ∀ i : Fin m, gpLowerConfidence (μ i) (σ i) (β i) x d ≤ M := by
  choose xG _ hxG using fun i : Fin m ↦
    hS.exists_isMaxOn hne (continuousOn_gpLowerConfidence (hμ i) (hσ i))
  refine ⟨1 + ∑ i : Fin m, max (gpLowerConfidence (μ i) (σ i) (β i) (xG i) d) 0,
    le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ le_max_right _ _), fun x hx i ↦ ?_⟩
  have hxi : gpLowerConfidence (μ i) (σ i) (β i) x d ≤
      max (gpLowerConfidence (μ i) (σ i) (β i) (xG i) d) 0 := (hxG i hx).trans (le_max_left _ _)
  have hsum : max (gpLowerConfidence (μ i) (σ i) (β i) (xG i) d) 0 ≤
      ∑ j : Fin m, max (gpLowerConfidence (μ j) (σ j) (β j) (xG j) d) 0 :=
    Finset.single_le_sum (f := fun j ↦ max (gpLowerConfidence (μ j) (σ j) (β j) (xG j) d) 0)
      (fun j _ ↦ le_max_right _ _) (Finset.mem_univ i)
  linarith

private lemma continuousOn_barrierAcqObjective [TopologicalSpace X] {S K : Set X} (hKS : K ⊆ S)
    {A : X × EuclideanSpace ℝ (Fin n_d) → ℝ}
    {μ σ : Fin m → X × EuclideanSpace ℝ (Fin n_d) → ℝ} {β : Fin m → ℝ} {τ : ℝ}
    {d : EuclideanSpace ℝ (Fin n_d)} (hA : ContinuousOn (fun x ↦ A (x, d)) S)
    (hμ : ∀ i, ContinuousOn (fun x ↦ μ i (x, d)) S)
    (hσ : ∀ i, ContinuousOn (fun x ↦ σ i (x, d)) S)
    (hpos : ∀ x ∈ K, ∀ i, 0 < gpLowerConfidence (μ i) (σ i) (β i) x d) :
    ContinuousOn (fun x ↦ barrierAcqObjective A μ σ β τ x d) K := by
  simp only [barrierAcqObjective_def, logBarrierTerm_def]
  refine (hA.mono hKS).add (continuousOn_const.mul (continuousOn_finsetSum _ fun i _ ↦ ?_))
  exact Real.continuousOn_log.comp ((continuousOn_gpLowerConfidence (hμ i) (hσ i)).mono hKS)
    fun x hx ↦ (hpos x hx i).ne'

/-- **Weierstrass–Barrier global attainment theorem**: on any topological space `X`, if `S` is
compact, `0 < τ`, `A, μ, σ` are continuous on `S`, and `strictRevealedSafeSet S μ σ β d` is
nonempty, then `barrierAcqObjective` attains a global maximum on `strictRevealedSafeSet`. -/
theorem exists_isMaxOn_barrierAcqObjective [TopologicalSpace X] {S : Set X}
    {A : X × EuclideanSpace ℝ (Fin n_d) → ℝ}
    {μ σ : Fin m → X × EuclideanSpace ℝ (Fin n_d) → ℝ} {β : Fin m → ℝ} {τ : ℝ}
    {d : EuclideanSpace ℝ (Fin n_d)} (hS : IsCompact S) (hτ : 0 < τ)
    (hA : ContinuousOn (fun x ↦ A (x, d)) S) (hμ : ∀ i, ContinuousOn (fun x ↦ μ i (x, d)) S)
    (hσ : ∀ i, ContinuousOn (fun x ↦ σ i (x, d)) S)
    (hne : (strictRevealedSafeSet S μ σ β d).Nonempty) :
    ∃ xStar ∈ strictRevealedSafeSet S μ σ β d,
      IsMaxOn (fun x ↦ barrierAcqObjective A μ σ β τ x d)
        (strictRevealedSafeSet S μ σ β d) xStar := by
  obtain ⟨x₀, hx₀⟩ := hne
  let g : Fin m → X → ℝ := fun i x ↦ gpLowerConfidence (μ i) (σ i) (β i) x d
  obtain ⟨xA, _, hxA_max⟩ := hS.exists_isMaxOn ⟨x₀, hx₀.1⟩ hA
  let MA : ℝ := A (xA, d)
  obtain ⟨M, hM_one, hM_le⟩ := exists_upper_bound_gpLowerConfidence hS ⟨x₀, hx₀.1⟩ d hμ hσ β
  let M_log : ℝ := ∑ j : Fin m, Real.log M
  let V₀ : ℝ := barrierAcqObjective A μ σ β τ x₀ d
  let c : ℝ := Real.exp ((V₀ - MA - τ * M_log) / τ)
  have hc_pos : 0 < c := Real.exp_pos _
  have hbound : ∀ x ∈ strictRevealedSafeSet S μ σ β d,
      V₀ ≤ barrierAcqObjective A μ σ β τ x d → ∀ i : Fin m, c ≤ g i x := by
    intro x hxT hVx i
    have hlog_nonneg : 0 ≤ Real.log M := Real.log_nonneg hM_one
    have hsum_erase : ∑ j ∈ Finset.univ.erase i, Real.log (g j x) ≤ M_log := calc
      ∑ j ∈ Finset.univ.erase i, Real.log (g j x)
        ≤ ∑ _j ∈ Finset.univ.erase i, Real.log M :=
          Finset.sum_le_sum fun j _ ↦ Real.log_le_log (hxT.2 j) (hM_le x hxT.1 j)
      _ ≤ ∑ _j : Fin m, Real.log M := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ hlog_nonneg
    have hsum_split : ∑ j : Fin m, Real.log (g j x) =
        Real.log (g i x) + ∑ j ∈ Finset.univ.erase i, Real.log (g j x) :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
    have hlog_ge : (V₀ - MA - τ * M_log) / τ ≤ Real.log (g i x) := by
      rw [div_le_iff₀ hτ]
      have hAx : A (x, d) ≤ MA := hxA_max hxT.1
      have htau_sum : τ * ∑ j : Fin m, Real.log (g j x) ≤ τ * Real.log (g i x) + τ * M_log := by
        rw [hsum_split, mul_add]
        exact add_le_add_right (mul_le_mul_of_nonneg_left hsum_erase hτ.le) _
      rw [barrierAcqObjective_def] at hVx
      simp only [logBarrierTerm_def] at hVx
      linarith
    have hpos : 0 < g i x := hxT.2 i
    rw [← Real.exp_log hpos]
    exact Real.exp_le_exp.mpr hlog_ge
  let K : Set X := {x ∈ S | ∀ i : Fin m, c ≤ g i x}
  have hK_compact : IsCompact K :=
    isCompact_sep_of_continuousOn hS g (fun i ↦ continuousOn_gpLowerConfidence (hμ i) (hσ i)) c
  have hx₀_K : x₀ ∈ K := ⟨hx₀.1, hbound x₀ hx₀ le_rfl⟩
  have hK_sub : K ⊆ S := fun _ hx ↦ hx.1
  have hobj_cont : ContinuousOn (fun x ↦ barrierAcqObjective A μ σ β τ x d) K :=
    continuousOn_barrierAcqObjective hK_sub hA hμ hσ fun x hx i ↦ hc_pos.trans_le (hx.2 i)
  obtain ⟨xStar, hxStar_K, hxStar_max⟩ := hK_compact.exists_isMaxOn ⟨x₀, hx₀_K⟩ hobj_cont
  refine ⟨xStar, ⟨hxStar_K.1, fun i ↦ hc_pos.trans_le (hxStar_K.2 i)⟩, fun y hyT ↦ ?_⟩
  by_cases hyK : y ∈ K
  · exact hxStar_max hyK
  · have hnot : ¬ V₀ ≤ barrierAcqObjective A μ σ β τ y d :=
      fun hVy ↦ hyK ⟨hyT.1, hbound y hyT hVy⟩
    exact (lt_of_not_ge hnot).le.trans (hxStar_max hx₀_K)

/-- **Central-path suboptimality bound (pointwise form)**: if `xStar` maximizes
`barrierAcqObjective` on `strictRevealedSafeSet`, then for every strictly safe comparison point
`y ∈ strictRevealedSafeSet`,
`A (y, d) - τ * ∑ i, (logBarrierTerm ... xStar d - logBarrierTerm ... y d) ≤ A (xStar, d)`. -/
theorem le_acq_of_isMaxOn_barrierAcqObjective {S : Set X}
    {A : X × EuclideanSpace ℝ (Fin n_d) → ℝ}
    {μ σ : Fin m → X × EuclideanSpace ℝ (Fin n_d) → ℝ} {β : Fin m → ℝ} {τ : ℝ}
    {d : EuclideanSpace ℝ (Fin n_d)} {xStar y : X}
    (hy : y ∈ strictRevealedSafeSet S μ σ β d)
    (hmax : IsMaxOn (fun x ↦ barrierAcqObjective A μ σ β τ x d)
      (strictRevealedSafeSet S μ σ β d) xStar) :
    A (y, d) - τ * ∑ i : Fin m,
        (logBarrierTerm (μ i) (σ i) (β i) xStar d - logBarrierTerm (μ i) (σ i) (β i) y d) ≤
      A (xStar, d) := by
  have hle : barrierAcqObjective A μ σ β τ y d ≤ barrierAcqObjective A μ σ β τ xStar d := hmax hy
  simp only [barrierAcqObjective_def] at hle
  rw [Finset.sum_sub_distrib]
  linarith

/-- **Central-path suboptimality bound (uniform-cap form)**: under `0 ≤ τ` and a positive upper
bound `M` on `gpLowerConfidence (μ i) (σ i) (β i) xStar d`, every `y ∈ strictRevealedSafeSet`
satisfies `A (y, d) - τ * ∑ i, (Real.log M - logBarrierTerm ... y d) ≤ A (xStar, d)`. -/
theorem le_acq_of_isMaxOn_barrierAcqObjective_of_le {S : Set X}
    {A : X × EuclideanSpace ℝ (Fin n_d) → ℝ}
    {μ σ : Fin m → X × EuclideanSpace ℝ (Fin n_d) → ℝ} {β : Fin m → ℝ} {τ M : ℝ}
    {d : EuclideanSpace ℝ (Fin n_d)} {xStar y : X} (hτ : 0 ≤ τ)
    (hx : xStar ∈ strictRevealedSafeSet S μ σ β d) (hy : y ∈ strictRevealedSafeSet S μ σ β d)
    (hM : ∀ i : Fin m, gpLowerConfidence (μ i) (σ i) (β i) xStar d ≤ M)
    (hmax : IsMaxOn (fun x ↦ barrierAcqObjective A μ σ β τ x d)
      (strictRevealedSafeSet S μ σ β d) xStar) :
    A (y, d) - τ * ∑ i : Fin m, (Real.log M - logBarrierTerm (μ i) (σ i) (β i) y d) ≤
      A (xStar, d) := by
  have hbase := le_acq_of_isMaxOn_barrierAcqObjective hy hmax
  have hsum : ∑ i : Fin m,
      (logBarrierTerm (μ i) (σ i) (β i) xStar d - logBarrierTerm (μ i) (σ i) (β i) y d) ≤
      ∑ i : Fin m, (Real.log M - logBarrierTerm (μ i) (σ i) (β i) y d) :=
    Finset.sum_le_sum fun i _ ↦ sub_le_sub_right (Real.log_le_log (hx.2 i) (hM i)) _
  linarith [mul_le_mul_of_nonneg_left hsum hτ]

/-- **Central-path convergence as `τ → 0⁺`**: on any compact set `S` with continuous `A, μ, σ`,
any family `xTau` maximizing `barrierAcqObjective` on `strictRevealedSafeSet S μ σ β d` for `τ > 0`
satisfies `A (xTau τ, d) → sSup ((fun y ↦ A (y, d)) '' strictRevealedSafeSet S μ σ β d)` along
`𝓝[>] 0`. -/
theorem tendsto_acq_sSup_of_isMaxOn_barrierAcqObjective [TopologicalSpace X] {S : Set X}
    {A : X × EuclideanSpace ℝ (Fin n_d) → ℝ}
    {μ σ : Fin m → X × EuclideanSpace ℝ (Fin n_d) → ℝ} {β : Fin m → ℝ}
    {d : EuclideanSpace ℝ (Fin n_d)} (hS : IsCompact S)
    (hA : ContinuousOn (fun x ↦ A (x, d)) S) (hμ : ∀ i, ContinuousOn (fun x ↦ μ i (x, d)) S)
    (hσ : ∀ i, ContinuousOn (fun x ↦ σ i (x, d)) S) {xTau : ℝ → X}
    (hmax : ∀ τ, 0 < τ → xTau τ ∈ strictRevealedSafeSet S μ σ β d ∧
      IsMaxOn (fun x ↦ barrierAcqObjective A μ σ β τ x d)
        (strictRevealedSafeSet S μ σ β d) (xTau τ)) :
    Tendsto (fun τ ↦ A (xTau τ, d)) (𝓝[>] 0)
      (𝓝 (sSup ((fun y ↦ A (y, d)) '' strictRevealedSafeSet S μ σ β d))) := by
  let T : Set X := strictRevealedSafeSet S μ σ β d
  let aSup : ℝ := sSup ((fun y ↦ A (y, d)) '' T)
  have hx1 := hmax 1 zero_lt_one
  have hBdd : BddAbove ((fun y ↦ A (y, d)) '' T) :=
    (hS.image_of_continuousOn hA).bddAbove.mono (Set.image_mono strictRevealedSafeSet_subset)
  obtain ⟨M, _, hM_le⟩ := exists_upper_bound_gpLowerConfidence hS ⟨xTau 1, hx1.1.1⟩ d hμ hσ β
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨_, ⟨y, hyT, rfl⟩, hy_gt⟩ := exists_lt_of_lt_csSup
    (Set.Nonempty.image (fun y ↦ A (y, d)) ⟨xTau 1, hx1.1⟩) (sub_lt_self aSup (half_pos hε))
  let By : ℝ := ∑ i : Fin m, (Real.log M - logBarrierTerm (μ i) (σ i) (β i) y d)
  have hBy_nn : 0 ≤ By := Finset.sum_nonneg fun i _ ↦
    sub_nonneg.mpr (Real.log_le_log (hyT.2 i) (hM_le y hyT.1 i))
  let δ : ℝ := ε / (2 * (By + 1))
  have hδ : 0 < δ := by positivity
  filter_upwards [Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hδ))]
    with τ hτ
  have hxτ := hmax τ hτ.1
  have hle_sup : A (xTau τ, d) ≤ aSup := le_csSup hBdd ⟨xTau τ, hxτ.1, rfl⟩
  have hsub_le : A (y, d) - τ * By ≤ A (xTau τ, d) := le_acq_of_isMaxOn_barrierAcqObjective_of_le
    hτ.1.le hxτ.1 hyT (fun i ↦ hM_le (xTau τ) hxτ.1.1 i) hxτ.2
  have hτBy_lt : τ * By < ε / 2 := calc
    τ * By ≤ τ * (By + 1) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hτ.1.le
    _ < δ * (By + 1) := mul_lt_mul_of_pos_right hτ.2 (by positivity)
    _ = ε / 2 := by
      simp only [δ]
      field_simp
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

end BarrierSubproblem

/-! ### 4. Safe fallback selection rule and deterministic safety guarantee -/

section SafeSelection

variable {X : Type*} {m n_d : ℕ}

/-- Safe barrier selection rule with known safe fallback `x₀`:
if `strictRevealedSafeSet S μ σ β d` is nonempty, `xNext` maximizes `barrierAcqObjective` on
`strictRevealedSafeSet S μ σ β d`; if `strictRevealedSafeSet S μ σ β d = ∅`, `xNext = x₀`. -/
def IsSafeBarrierSelection (S : Set X) (A : X × EuclideanSpace ℝ (Fin n_d) → ℝ)
    (μ σ : Fin m → X × EuclideanSpace ℝ (Fin n_d) → ℝ) (β : Fin m → ℝ) (τ : ℝ) (x₀ : X)
    (d : EuclideanSpace ℝ (Fin n_d)) (xNext : X) : Prop :=
  ((strictRevealedSafeSet S μ σ β d).Nonempty → xNext ∈ strictRevealedSafeSet S μ σ β d ∧
      IsMaxOn (fun x ↦ barrierAcqObjective A μ σ β τ x d)
        (strictRevealedSafeSet S μ σ β d) xNext) ∧
    (strictRevealedSafeSet S μ σ β d = ∅ → xNext = x₀)

/-- Definitional characterization of `Papers.arxiv_2210_16944.IsSafeBarrierSelection`. -/
theorem isSafeBarrierSelection_def (S : Set X) (A : X × EuclideanSpace ℝ (Fin n_d) → ℝ)
    (μ σ : Fin m → X × EuclideanSpace ℝ (Fin n_d) → ℝ) (β : Fin m → ℝ) (τ : ℝ) (x₀ : X)
    (d : EuclideanSpace ℝ (Fin n_d)) (xNext : X) :
    IsSafeBarrierSelection S A μ σ β τ x₀ d xNext ↔
      ((strictRevealedSafeSet S μ σ β d).Nonempty → xNext ∈ strictRevealedSafeSet S μ σ β d ∧
          IsMaxOn (fun x ↦ barrierAcqObjective A μ σ β τ x d)
            (strictRevealedSafeSet S μ σ β d) xNext) ∧
        (strictRevealedSafeSet S μ σ β d = ∅ → xNext = x₀) := Iff.rfl

/-- Unfolding lemma for `Papers.arxiv_2210_16944.IsSafeBarrierSelection`. -/
@[simp, grind =]
theorem isSafeBarrierSelection_iff {S : Set X} {A : X × EuclideanSpace ℝ (Fin n_d) → ℝ}
    {μ σ : Fin m → X × EuclideanSpace ℝ (Fin n_d) → ℝ} {β : Fin m → ℝ} {τ : ℝ} {x₀ : X}
    {d : EuclideanSpace ℝ (Fin n_d)} {xNext : X} :
    IsSafeBarrierSelection S A μ σ β τ x₀ d xNext ↔
      ((strictRevealedSafeSet S μ σ β d).Nonempty → xNext ∈ strictRevealedSafeSet S μ σ β d ∧
          IsMaxOn (fun x ↦ barrierAcqObjective A μ σ β τ x d)
            (strictRevealedSafeSet S μ σ β d) xNext) ∧
        (strictRevealedSafeSet S μ σ β d = ∅ → xNext = x₀) := Iff.rfl

/-- When `revealedSafeSet S μ σ β d = ∅`, every `IsSafeBarrierSelection` selects `x₀`. -/
theorem eq_of_isSafeBarrierSelection_of_revealedSafeSet_eq_empty {S : Set X}
    {A : X × EuclideanSpace ℝ (Fin n_d) → ℝ}
    {μ σ : Fin m → X × EuclideanSpace ℝ (Fin n_d) → ℝ} {β : Fin m → ℝ} {τ : ℝ} {x₀ : X}
    {d : EuclideanSpace ℝ (Fin n_d)} {xNext : X}
    (hsel : IsSafeBarrierSelection S A μ σ β τ x₀ d xNext)
    (hemp : revealedSafeSet S μ σ β d = ∅) : xNext = x₀ :=
  hsel.2 (Set.eq_empty_of_subset strictRevealedSafeSet_subset_revealedSafeSet hemp)

/-- Unconditional existence of a safe barrier selection on any compact set `S` when `0 < τ` and
`A, μ, σ` are continuous on `S`. -/
theorem exists_isSafeBarrierSelection [TopologicalSpace X] {S : Set X}
    {A : X × EuclideanSpace ℝ (Fin n_d) → ℝ}
    {μ σ : Fin m → X × EuclideanSpace ℝ (Fin n_d) → ℝ} {β : Fin m → ℝ} {τ : ℝ} (x₀ : X)
    {d : EuclideanSpace ℝ (Fin n_d)} (hS : IsCompact S) (hτ : 0 < τ)
    (hA : ContinuousOn (fun x ↦ A (x, d)) S) (hμ : ∀ i, ContinuousOn (fun x ↦ μ i (x, d)) S)
    (hσ : ∀ i, ContinuousOn (fun x ↦ σ i (x, d)) S) :
    ∃ xNext, IsSafeBarrierSelection S A μ σ β τ x₀ d xNext := by
  by_cases hne : (strictRevealedSafeSet S μ σ β d).Nonempty
  · obtain ⟨xStar, hxStar, hmax⟩ := exists_isMaxOn_barrierAcqObjective hS hτ hA hμ hσ hne
    exact ⟨xStar, fun _ ↦ ⟨hxStar, hmax⟩, fun hemp ↦ absurd hemp hne.ne_empty⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    exact ⟨x₀, fun h ↦ absurd hne h.ne_empty, fun _ ↦ rfl⟩

/-- Canonical dose selector returning a global maximizer of `barrierAcqObjective` on
`strictRevealedSafeSet S μ σ β d` when one exists, and the fallback dose `x₀` otherwise. -/
noncomputable def selectSafeBarrierDose (S : Set X) (A : X × EuclideanSpace ℝ (Fin n_d) → ℝ)
    (μ σ : Fin m → X × EuclideanSpace ℝ (Fin n_d) → ℝ) (β : Fin m → ℝ) (τ : ℝ) (x₀ : X)
    (d : EuclideanSpace ℝ (Fin n_d)) : X := by
  classical
  exact if h : ∃ xStar : X, xStar ∈ strictRevealedSafeSet S μ σ β d ∧
      IsMaxOn (fun x ↦ barrierAcqObjective A μ σ β τ x d) (strictRevealedSafeSet S μ σ β d) xStar
    then h.choose else x₀

/-- Definitional formula for `Papers.arxiv_2210_16944.selectSafeBarrierDose`. -/
theorem selectSafeBarrierDose_def (S : Set X) (A : X × EuclideanSpace ℝ (Fin n_d) → ℝ)
    (μ σ : Fin m → X × EuclideanSpace ℝ (Fin n_d) → ℝ) (β : Fin m → ℝ) (τ : ℝ) (x₀ : X)
    (d : EuclideanSpace ℝ (Fin n_d)) :
    selectSafeBarrierDose S A μ σ β τ x₀ d = by
      classical
      exact if h : ∃ xStar : X, xStar ∈ strictRevealedSafeSet S μ σ β d ∧
          IsMaxOn (fun x ↦ barrierAcqObjective A μ σ β τ x d)
            (strictRevealedSafeSet S μ σ β d) xStar
        then h.choose else x₀ := rfl

/-- `selectSafeBarrierDose` satisfies `IsSafeBarrierSelection` whenever `S` is compact, `0 < τ`,
and `A, μ, σ` are continuous on `S`. -/
theorem isSafeBarrierSelection_selectSafeBarrierDose [TopologicalSpace X] {S : Set X}
    {A : X × EuclideanSpace ℝ (Fin n_d) → ℝ}
    {μ σ : Fin m → X × EuclideanSpace ℝ (Fin n_d) → ℝ} {β : Fin m → ℝ} {τ : ℝ} (x₀ : X)
    {d : EuclideanSpace ℝ (Fin n_d)} (hS : IsCompact S) (hτ : 0 < τ)
    (hA : ContinuousOn (fun x ↦ A (x, d)) S) (hμ : ∀ i, ContinuousOn (fun x ↦ μ i (x, d)) S)
    (hσ : ∀ i, ContinuousOn (fun x ↦ σ i (x, d)) S) :
    IsSafeBarrierSelection S A μ σ β τ x₀ d (selectSafeBarrierDose S A μ σ β τ x₀ d) := by
  classical
  refine ⟨fun hne ↦ ?_, fun hemp ↦ ?_⟩
  · have hex := exists_isMaxOn_barrierAcqObjective hS hτ hA hμ hσ hne
    rw [selectSafeBarrierDose_def, dite_eq_left hex]
    exact hex.choose_spec
  · have hno : ¬ ∃ xStar ∈ strictRevealedSafeSet S μ σ β d,
        IsMaxOn (fun x ↦ barrierAcqObjective A μ σ β τ x d)
          (strictRevealedSafeSet S μ σ β d) xStar := by
      rintro ⟨xStar, hxStar, _⟩
      rw [hemp] at hxStar
      exact hxStar
    rw [selectSafeBarrierDose_def, dite_eq_right hno]

/-- When `revealedSafeSet S μ σ β d = ∅`, `selectSafeBarrierDose` returns the fallback `x₀`
without topological assumptions. -/
theorem selectSafeBarrierDose_of_revealedSafeSet_eq_empty {S : Set X}
    {A : X × EuclideanSpace ℝ (Fin n_d) → ℝ}
    {μ σ : Fin m → X × EuclideanSpace ℝ (Fin n_d) → ℝ} {β : Fin m → ℝ} {τ : ℝ} (x₀ : X)
    {d : EuclideanSpace ℝ (Fin n_d)} (hemp : revealedSafeSet S μ σ β d = ∅) :
    selectSafeBarrierDose S A μ σ β τ x₀ d = x₀ := by
  classical
  have hno : ¬ ∃ xStar ∈ strictRevealedSafeSet S μ σ β d,
      IsMaxOn (fun x ↦ barrierAcqObjective A μ σ β τ x d)
        (strictRevealedSafeSet S μ σ β d) xStar := by
    rintro ⟨xStar, hxStar, _⟩
    have hmem := strictRevealedSafeSet_subset_revealedSafeSet hxStar
    rw [hemp] at hmem
    exact hmem
  rw [selectSafeBarrierDose_def, dite_eq_right hno]

/-- **Deterministic safety guarantee**: if `x₀ ∈ feasibleSet S f d`, `∀ i, 0 ≤ β i`, and the GP
lower confidence calibration holds uniformly on `S`, then any `xNext` satisfying
`IsSafeBarrierSelection S A μ σ β τ x₀ d xNext` belongs to `feasibleSet S f d`. -/
theorem feasible_of_isSafeBarrierSelection {S : Set X} {A : X × EuclideanSpace ℝ (Fin n_d) → ℝ}
    {f μ σ : Fin m → X × EuclideanSpace ℝ (Fin n_d) → ℝ} {β : Fin m → ℝ} {τ : ℝ} {x₀ : X}
    {d : EuclideanSpace ℝ (Fin n_d)} {xNext : X}
    (hx₀ : x₀ ∈ feasibleSet S f d) (hβ : ∀ i, 0 ≤ β i)
    (hbound : ∀ x ∈ S, ∀ i, |f i (x, d) - μ i (x, d)| ≤ Real.sqrt (β i) * σ i (x, d))
    (hsel : IsSafeBarrierSelection S A μ σ β τ x₀ d xNext) : xNext ∈ feasibleSet S f d := by
  by_cases hne : (strictRevealedSafeSet S μ σ β d).Nonempty
  · exact strictRevealedSafeSet_subset_feasibleSet hβ hbound (hsel.1 hne).1
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    rwa [hsel.2 hne]

/-- **Strict interior safety guarantee**: when `strictRevealedSafeSet S μ σ β d` is nonempty,
under `∀ i, 0 ≤ β i` and uniform GP calibration on `S`, any `xNext` satisfying
`IsSafeBarrierSelection S A μ σ β τ x₀ d xNext` satisfies `0 < f i (xNext, d)` for all `i`. -/
theorem constraint_pos_of_isSafeBarrierSelection {S : Set X}
    {A : X × EuclideanSpace ℝ (Fin n_d) → ℝ}
    {f μ σ : Fin m → X × EuclideanSpace ℝ (Fin n_d) → ℝ} {β : Fin m → ℝ} {τ : ℝ} {x₀ : X}
    {d : EuclideanSpace ℝ (Fin n_d)} {xNext : X} (hβ : ∀ i, 0 ≤ β i)
    (hbound : ∀ x ∈ S, ∀ i, |f i (x, d) - μ i (x, d)| ≤ Real.sqrt (β i) * σ i (x, d))
    (hne : (strictRevealedSafeSet S μ σ β d).Nonempty)
    (hsel : IsSafeBarrierSelection S A μ σ β τ x₀ d xNext) (i : Fin m) : 0 < f i (xNext, d) :=
  constraint_pos_of_mem_strictRevealedSafeSet hβ hbound (hsel.1 hne).1 i

/-- **Joint positive non-vacuity witness for the repaired barrier method**: on the concrete
instance from `erratum1_printed_minus_barrier_no_maximizer` with `f₀ = A`, the closed-form
family `xTau τ := max 0 (1 / 2 - τ)` satisfies `IsSafeBarrierSelection` for all `τ > 0`, is
strictly safe (`0 < f 0 (xTau τ, d)` and `xTau τ ∈ feasibleSet S f d`), and converges as
`τ → 0⁺` to `1 / 2 = sSup ((fun y ↦ A (y, d)) '' strictRevealedSafeSet S μ σ (fun _ ↦ 1) d)`,
which is an optimal dose (`IsOptimalDose S A f d (1 / 2)`). -/
theorem repaired_barrier_positive_witness (d : EuclideanSpace ℝ (Fin 1)) :
    let S : Set ℝ := Set.Icc 0 1
    let f : Fin 1 → ℝ × EuclideanSpace ℝ (Fin 1) → ℝ := fun _ p ↦ 1 / 2 - p.1
    let μ : Fin 1 → ℝ × EuclideanSpace ℝ (Fin 1) → ℝ := fun _ p ↦ 3 / 4 - p.1
    let σ : Fin 1 → ℝ × EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ ↦ 1 / 4
    let A : ℝ × EuclideanSpace ℝ (Fin 1) → ℝ := fun p ↦ p.1
    let xTau : ℝ → ℝ := fun τ ↦ max 0 (1 / 2 - τ)
    IsOptimalDose S A f d (1 / 2) ∧
      (∀ τ, 0 < τ → IsSafeBarrierSelection S A μ σ (fun _ ↦ 1) τ 0 d (xTau τ) ∧
        xTau τ ∈ feasibleSet S f d ∧ 0 < f 0 (xTau τ, d)) ∧
      sSup ((fun y ↦ A (y, d)) '' strictRevealedSafeSet S μ σ (fun _ ↦ 1) d) = 1 / 2 ∧
      Tendsto (fun τ ↦ A (xTau τ, d)) (𝓝[>] 0)
        (𝓝 (sSup ((fun y ↦ A (y, d)) '' strictRevealedSafeSet S μ σ (fun _ ↦ 1) d))) := by
  let S : Set ℝ := Set.Icc 0 1
  let f : Fin 1 → ℝ × EuclideanSpace ℝ (Fin 1) → ℝ := fun _ p ↦ 1 / 2 - p.1
  let μ : Fin 1 → ℝ × EuclideanSpace ℝ (Fin 1) → ℝ := fun _ p ↦ 3 / 4 - p.1
  let σ : Fin 1 → ℝ × EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ ↦ 1 / 4
  let A : ℝ × EuclideanSpace ℝ (Fin 1) → ℝ := fun p ↦ p.1
  let xTau : ℝ → ℝ := fun τ ↦ max 0 (1 / 2 - τ)
  change IsOptimalDose S A f d (1 / 2) ∧
      (∀ τ, 0 < τ → IsSafeBarrierSelection S A μ σ (fun _ ↦ 1) τ 0 d (xTau τ) ∧
        xTau τ ∈ feasibleSet S f d ∧ 0 < f 0 (xTau τ, d)) ∧
      sSup ((fun y ↦ A (y, d)) '' strictRevealedSafeSet S μ σ (fun _ ↦ 1) d) = 1 / 2 ∧
      Tendsto (fun τ ↦ A (xTau τ, d)) (𝓝[>] 0)
        (𝓝 (sSup ((fun y ↦ A (y, d)) '' strictRevealedSafeSet S μ σ (fun _ ↦ 1) d)))
  have hx₀ : (0 : ℝ) ∈ feasibleSet S f d := by simp [feasibleSet_def, S, f]
  have hβ : ∀ _ : Fin 1, (0 : ℝ) ≤ 1 := fun _ ↦ zero_le_one
  have hbound : ∀ x ∈ S, ∀ i : Fin 1, |f i (x, d) - μ i (x, d)| ≤ Real.sqrt 1 * σ i (x, d) := by
    intro x _ _
    simp [f, μ, σ]
    norm_num
  have hstrict : strictRevealedSafeSet S μ σ (fun _ ↦ 1) d = Set.Ico 0 (1 / 2) :=
    witness_strictRevealedSafeSet d
  have hne : (strictRevealedSafeSet S μ σ (fun _ ↦ 1) d).Nonempty := by
    refine ⟨0, ?_⟩
    rw [hstrict]
    norm_num
  have hsel_all : ∀ τ, 0 < τ → IsSafeBarrierSelection S A μ σ (fun _ ↦ 1) τ 0 d (xTau τ) := by
    intro τ hτ
    refine ⟨fun _ ↦ ⟨?_, ?_⟩, fun hemp ↦ absurd hemp hne.ne_empty⟩
    · rw [hstrict]
      exact ⟨le_max_left _ _, max_lt (by norm_num) (by linarith)⟩
    · rw [isMaxOn_iff]
      intro y hy
      rw [hstrict] at hy
      simp only [barrierAcqObjective_def, logBarrierTerm_one, unscaledLogBarrierTerm_def,
        Fin.sum_univ_one, A, μ, σ]
      have hy_pos : 0 < 1 / 2 - y := by linarith [hy.2]
      by_cases hτ_half : τ < 1 / 2
      · rw [show xTau τ = 1 / 2 - τ from max_eq_right (by linarith)]
        have hlog := Real.log_le_sub_one_of_pos (div_pos hy_pos hτ)
        have hlog_eq : Real.log (3 / 4 - y - 1 / 4) -
            Real.log (3 / 4 - (1 / 2 - τ) - 1 / 4) = Real.log ((1 / 2 - y) / τ) := by
          rw [show (3 / 4 : ℝ) - y - 1 / 4 = 1 / 2 - y by ring,
            show (3 / 4 : ℝ) - (1 / 2 - τ) - 1 / 4 = τ by ring, ← Real.log_div hy_pos.ne' hτ.ne']
        have hmul := mul_le_mul_of_nonneg_left hlog hτ.le
        rw [show τ * ((1 / 2 - y) / τ - 1) = (1 / 2 - y) - τ by field_simp] at hmul
        have hdiff : y + τ * Real.log (3 / 4 - y - 1 / 4) -
            (1 / 2 - τ + τ * Real.log (3 / 4 - (1 / 2 - τ) - 1 / 4)) =
            (y - (1 / 2 - τ)) +
              τ * (Real.log (3 / 4 - y - 1 / 4) - Real.log (3 / 4 - (1 / 2 - τ) - 1 / 4)) := by
          ring
        rw [hlog_eq] at hdiff
        linarith [hdiff, hmul]
      · rw [show xTau τ = 0 from max_eq_left (by linarith)]
        have hlog := Real.log_le_sub_one_of_pos (by linarith : 0 < 2 * (1 / 2 - y))
        have hlog_eq : Real.log (3 / 4 - y - 1 / 4) - Real.log (3 / 4 - 0 - 1 / 4) =
            Real.log (2 * (1 / 2 - y)) := by
          rw [show (3 / 4 : ℝ) - y - 1 / 4 = 1 / 2 - y by ring,
            show (3 / 4 : ℝ) - 0 - 1 / 4 = 1 / 2 by ring, ← Real.log_div hy_pos.ne' (by norm_num)]
          ring_nf
        have hmul := mul_le_mul_of_nonneg_left hlog hτ.le
        rw [show τ * (2 * (1 / 2 - y) - 1) = -2 * (τ * y) by ring] at hmul
        have hneg : y - 2 * (τ * y) ≤ 0 := by
          have := mul_nonpos_of_nonneg_of_nonpos hy.1 (by linarith : 1 - 2 * τ ≤ 0)
          linarith
        have hdiff : y + τ * Real.log (3 / 4 - y - 1 / 4) -
            (0 + τ * Real.log (3 / 4 - 0 - 1 / 4)) =
            y + τ * (Real.log (3 / 4 - y - 1 / 4) - Real.log (3 / 4 - 0 - 1 / 4)) := by ring
        rw [hlog_eq] at hdiff
        linarith [hdiff, hmul, hneg]
  have hsSup : sSup ((fun y ↦ A (y, d)) '' strictRevealedSafeSet S μ σ (fun _ ↦ 1) d) = 1 / 2 := by
    rw [hstrict, show (fun y ↦ A (y, d)) '' Set.Ico (0 : ℝ) (1 / 2) = Set.Ico (0 : ℝ) (1 / 2) by
      simp [A]]
    exact csSup_Ico (by norm_num)
  have hhalf_feas : (1 / 2 : ℝ) ∈ feasibleSet S f d := by
    simp only [mem_feasibleSet_iff, S, f, Set.mem_Icc, Fin.forall_fin_one]
    norm_num
  refine ⟨⟨hhalf_feas, ?_⟩, ?_, hsSup, ?_⟩
  · rw [isMaxOn_iff]
    intro y hy
    simp only [mem_feasibleSet_iff, S, f, Set.mem_Icc, Fin.forall_fin_one] at hy
    dsimp only [A]
    linarith
  · intro τ hτ
    have hs := hsel_all τ hτ
    exact ⟨hs, feasible_of_isSafeBarrierSelection hx₀ hβ hbound hs,
      constraint_pos_of_isSafeBarrierSelection hβ hbound hne hs 0⟩
  · rw [hsSup]
    exact tendsto_acq_sSup_of_isMaxOn_barrierAcqObjective (S := S) (A := A) (μ := μ) (σ := σ)
      (β := fun _ ↦ 1) (d := d) isCompact_Icc (by fun_prop) (fun _ ↦ by fun_prop)
      (fun _ ↦ by fun_prop) (fun τ hτ ↦ (hsel_all τ hτ).1 hne) |>.trans (by rw [hsSup])

end SafeSelection

end Papers.arxiv_2210_16944
