module

/- Source paper attribution (adapted work):
   Adapted from: Kehan Long, Yinzhuang Yi, Jorge Cortés, and Nikolay Atanasov,
   "Safe and Stable Control Synthesis for Uncertain System Models via Distributionally Robust
   Optimization", arXiv:2210.01341 (v1), https://arxiv.org/abs/2210.01341v1.
   Copyright (c) 2022 Kehan Long, Yinzhuang Yi, Jorge Cortés, and Nikolay Atanasov, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5
   of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from the source
   preprint; no endorsement by the original authors is implied.
-/

public import PaperLib.Optimization.DistributionallyRobust.WassersteinTailRisk

/-!
# Chance-Constrained and Distributionally Robust Chance-Constrained Preliminaries

Formalization of Section II-B (`tex/Background.tex`, lines 126–292) of Kehan Long, Yinzhuang Yi,
Jorge Cortés, and Nikolay
Atanasov, *Safe and Stable Control Synthesis for Uncertain System Models via Distributionally
Robust Optimization* (`arXiv:2210.01341v1`):

1. **Chance-constrained program (CCP) and CVaR approximation**:
   `Papers.arxiv_2210_01341.IsCCPFeasible`, `Papers.arxiv_2210_01341.IsCCPOptimal`,
   `Papers.arxiv_2210_01341.IsCVaRCCPFeasible`, `Papers.arxiv_2210_01341.IsCVaRCCPOptimal`,
   Expected Shortfall and Rockafellar–Uryasev `EReal` infimum characterizations, the
   Nemirovski–Shapiro conservative feasible-set inclusion
   `Papers.arxiv_2210_01341.cvarCCPFeasibleSet_subset_ccpFeasibleSet`, and the `EReal`
   optimal-value inequality `Papers.arxiv_2210_01341.iInf_ccpObj_le_iInf_cvarObj`.
2. **Wasserstein distributionally robust chance-constrained program (DRCCP)**:
   `Papers.arxiv_2210_01341.IsDRCCPProgramFeasible`, `Papers.arxiv_2210_01341.IsDRCCPOptimal`,
   `EReal` and `sInf` worst-case probability equivalences, and strict vs. non-strict complement
   violation characterizations.
3. **CVaR approximation of DRCCP**:
   `Papers.arxiv_2210_01341.IsDRCCPCVaRProgramFeasible`,
   `Papers.arxiv_2210_01341.IsDRCCPCVaROptimal`, worst-case Expected Shortfall and minimax `EReal`
   characterizations, conservative feasible-set inclusion
   `Papers.arxiv_2210_01341.drccpCVaRProgramFeasibleSet_subset_drccpProgramFeasibleSet`, and the
   `EReal` optimal-value inequality `Papers.arxiv_2210_01341.iInf_drccpObj_le_iInf_drccpCVaRObj`.

## Formalization Notes

- **Complement violation boundary in `tex/Background.tex` (lines 281–282, `arXiv:2210.01341v1`)**:
  The prose states that
  $\inf_{\mathbb{P} \in \mathcal{M}_N^r} \mathbb{P}(G(z, \xi) \le 0) \ge 1 - \varepsilon$ is
  equivalent to
  $\sup_{\mathbb{P} \in \mathcal{M}_N^r} \mathbb{P}(G(z, \xi) \ge 0) \le \varepsilon$. Because the
  boundary $\{ \xi \mid G(z, \xi) = 0 \}$ belongs to both events, exact equivalence holds with the
  strict violation event $\{ \xi \mid G(z, \xi) > 0 \}$
  (`forall_mem_empiricalWassersteinBall_le_measureReal_iff_strict_violation` in
  `Papers.arxiv_2210_01341`), whereas the non-strict bound
  $\mathbb{P}(G(z, \xi) \ge 0) \le \varepsilon$ is a conservative sufficient condition
  (`forall_mem_empiricalWassersteinBall_le_measureReal_of_nonstrict_violation` in
  `Papers.arxiv_2210_01341`) whose converse fails whenever a distribution in $\mathcal{M}_N^r$
  assigns sufficient mass to $\{ \xi \mid G(z, \xi) = 0 \}$, including under closed convex
  $\mathcal{Z}$, compact polyhedral $\Xi$ with nonempty interior, strictly positive radius $r > 0$,
  $\varepsilon \in (0, 1)$, and a non-constant affine constraint $G$
  (`Papers.arxiv_2210_01341.not_forall_nonstrict_violation_polyhedron_pos_radius`; see also the
  zero-radius Dirac witness
  `Papers.arxiv_2210_01341.not_forall_nonstrict_violation_of_dirac_zero`).
-/

public section

namespace Papers.arxiv_2210_01341

open Filter MeasureTheory Metric ProbabilityTheory Set ChanceConstrained
open scoped ENNReal Matrix NNReal Topology

/-! ## 1. CCP, CVaR-CCP, DRCCP, and CVaR-DRCCP Preliminaries -/

section DRCCPPreliminaries

/-- Feasibility predicate for a chance-constrained program (CCP): the decision `z` lies in `Z` and
satisfies `1 - ε ≤ P.real {ξ | G z ξ ≤ 0}`. -/
@[expose]
def IsCCPFeasible {ZType Ξ : Type*} [MeasurableSpace Ξ] (Z : Set ZType) (P : Measure Ξ)
    (G : ZType → Ξ → ℝ) (ε : ℝ) (z : ZType) : Prop :=
  z ∈ Z ∧ 1 - ε ≤ P.real {ξ | G z ξ ≤ 0}

theorem isCCPFeasible_def {ZType Ξ : Type*} [MeasurableSpace Ξ] (Z : Set ZType) (P : Measure Ξ)
    (G : ZType → Ξ → ℝ) (ε : ℝ) (z : ZType) :
    IsCCPFeasible Z P G ε z ↔ z ∈ Z ∧ 1 - ε ≤ P.real {ξ | G z ξ ≤ 0} :=
  Iff.rfl

@[simp, grind =]
theorem isCCPFeasible_iff {ZType Ξ : Type*} [MeasurableSpace Ξ] {Z : Set ZType} {P : Measure Ξ}
    {G : ZType → Ξ → ℝ} {ε : ℝ} {z : ZType} :
    IsCCPFeasible Z P G ε z ↔ z ∈ Z ∧ 1 - ε ≤ P.real {ξ | G z ξ ≤ 0} :=
  Iff.rfl

/-- Single-constraint bridge from `Papers.arxiv_2210_01341.IsCCPFeasible` to
`ChanceConstrained.IsMeasureJCCFeasible` over `Fin 1`. -/
theorem isCCPFeasible_iff_measureJCC {ZType Ξ : Type*} [MeasurableSpace Ξ] (Z : Set ZType)
    (P : Measure Ξ) (G : ZType → Ξ → ℝ) (ε : ℝ) (z : ZType) :
    IsCCPFeasible Z P G ε z ↔ z ∈ Z ∧ IsMeasureJCCFeasible P (fun _ : Fin 1 ↦ G) ε z := by
  rw [isCCPFeasible_iff, isMeasureJCCFeasible_fin_one_iff]

/-- Global optimality predicate for a chance-constrained program (CCP): `z` is
`Papers.arxiv_2210_01341.IsCCPFeasible` and minimizes `obj` across all CCP-feasible decisions. -/
@[expose]
def IsCCPOptimal {ZType Ξ : Type*} [MeasurableSpace Ξ] (Z : Set ZType) (obj : ZType → ℝ)
    (P : Measure Ξ) (G : ZType → Ξ → ℝ) (ε : ℝ) (z : ZType) : Prop :=
  IsCCPFeasible Z P G ε z ∧ ∀ z', IsCCPFeasible Z P G ε z' → obj z ≤ obj z'

theorem isCCPOptimal_def {ZType Ξ : Type*} [MeasurableSpace Ξ] (Z : Set ZType) (obj : ZType → ℝ)
    (P : Measure Ξ) (G : ZType → Ξ → ℝ) (ε : ℝ) (z : ZType) :
    IsCCPOptimal Z obj P G ε z ↔
      IsCCPFeasible Z P G ε z ∧ ∀ z', IsCCPFeasible Z P G ε z' → obj z ≤ obj z' :=
  Iff.rfl

@[simp, grind =]
theorem isCCPOptimal_iff {ZType Ξ : Type*} [MeasurableSpace Ξ] {Z : Set ZType} {obj : ZType → ℝ}
    {P : Measure Ξ} {G : ZType → Ξ → ℝ} {ε : ℝ} {z : ZType} :
    IsCCPOptimal Z obj P G ε z ↔
      IsCCPFeasible Z P G ε z ∧ ∀ z', IsCCPFeasible Z P G ε z' → obj z ≤ obj z' :=
  Iff.rfl

/-- Feasibility predicate for the Conditional Value-at-Risk approximation of a chance-constrained
program (CVaR-CCP): `z ∈ Z` and `IsMeasureCVaRFeasible P (G z) ε`. -/
@[expose]
def IsCVaRCCPFeasible {ZType Ξ : Type*} [MeasurableSpace Ξ] (Z : Set ZType) (P : Measure Ξ)
    (G : ZType → Ξ → ℝ) (ε : ℝ) (z : ZType) : Prop :=
  z ∈ Z ∧ IsMeasureCVaRFeasible P (G z) ε

theorem isCVaRCCPFeasible_def {ZType Ξ : Type*} [MeasurableSpace Ξ] (Z : Set ZType) (P : Measure Ξ)
    (G : ZType → Ξ → ℝ) (ε : ℝ) (z : ZType) :
    IsCVaRCCPFeasible Z P G ε z ↔ z ∈ Z ∧ IsMeasureCVaRFeasible P (G z) ε :=
  Iff.rfl

@[simp, grind =]
theorem isCVaRCCPFeasible_iff {ZType Ξ : Type*} [MeasurableSpace Ξ] {Z : Set ZType}
    {P : Measure Ξ} {G : ZType → Ξ → ℝ} {ε : ℝ} {z : ZType} :
    IsCVaRCCPFeasible Z P G ε z ↔ z ∈ Z ∧ IsMeasureCVaRFeasible P (G z) ε :=
  Iff.rfl

/-- Expected Shortfall characterization of `Papers.arxiv_2210_01341.IsCVaRCCPFeasible` for
probability measures and `ε ∈ Set.Ioo 0 1`. -/
theorem isCVaRCCPFeasible_iff_rvExpectedShortfall_le_zero {ZType Ξ : Type*} [MeasurableSpace Ξ]
    (Z : Set ZType) (P : Measure Ξ) [IsProbabilityMeasure P] (G : ZType → Ξ → ℝ) {ε : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (z : ZType) :
    IsCVaRCCPFeasible Z P G ε z ↔
      z ∈ Z ∧ Integrable (G z) P ∧ ProbabilityTheory.rvExpectedShortfall P (1 - ε) (G z) ≤ 0 := by
  rw [isCVaRCCPFeasible_iff, isMeasureCVaRFeasible_iff_rvExpectedShortfall_le_zero hε]

/-- Rockafellar–Uryasev `EReal` infimum characterization of
`Papers.arxiv_2210_01341.IsCVaRCCPFeasible` for probability measures and `ε ∈ Set.Ioo 0 1`. -/
theorem isCVaRCCPFeasible_iff_iInf_ereal_le_zero {ZType Ξ : Type*} [MeasurableSpace Ξ]
    (Z : Set ZType) (P : Measure Ξ) [IsProbabilityMeasure P] (G : ZType → Ξ → ℝ) {ε : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (z : ZType) :
    IsCVaRCCPFeasible Z P G ε z ↔
      z ∈ Z ∧ Integrable (G z) P ∧ (⨅ t : ℝ, (cvarShiftObj P (G z) ε t : EReal)) ≤ 0 := by
  rw [isCVaRCCPFeasible_iff, isMeasureCVaRFeasible_iff_iInf_ereal_le_zero hε]

/-- **Nemirovski–Shapiro conservative approximation for CCP**: under `[IsProbabilityMeasure P]` and
`ε ∈ Set.Ioo 0 1`, every `IsCVaRCCPFeasible` decision is `IsCCPFeasible`. -/
theorem isCCPFeasible_of_isCVaRCCPFeasible {ZType Ξ : Type*} [MeasurableSpace Ξ] {Z : Set ZType}
    {P : Measure Ξ} [IsProbabilityMeasure P] {G : ZType → Ξ → ℝ} {ε : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) {z : ZType} (h : IsCVaRCCPFeasible Z P G ε z) :
    IsCCPFeasible Z P G ε z := by
  rw [isCVaRCCPFeasible_iff] at h
  exact ⟨h.1, measureJCC_real_of_isMeasureCVaRFeasible hε h.2⟩

/-- Set-inclusion form of the conservative CVaR-CCP approximation: for a probability measure `P`
and `ε ∈ Set.Ioo 0 1`, the feasible set of CVaR-CCP is a subset of the feasible set of CCP. -/
theorem cvarCCPFeasibleSet_subset_ccpFeasibleSet {ZType Ξ : Type*} [MeasurableSpace Ξ]
    (Z : Set ZType) (P : Measure Ξ) [IsProbabilityMeasure P] (G : ZType → Ξ → ℝ) {ε : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    {z | IsCVaRCCPFeasible Z P G ε z} ⊆ {z | IsCCPFeasible Z P G ε z} :=
  fun _ hz ↦ isCCPFeasible_of_isCVaRCCPFeasible hε hz

/-- Global optimality predicate for the CVaR-approximated chance-constrained program (CVaR-CCP):
`z` is `Papers.arxiv_2210_01341.IsCVaRCCPFeasible` and minimizes `obj` across all
CVaR-CCP-feasible decisions. -/
@[expose]
def IsCVaRCCPOptimal {ZType Ξ : Type*} [MeasurableSpace Ξ] (Z : Set ZType) (obj : ZType → ℝ)
    (P : Measure Ξ) (G : ZType → Ξ → ℝ) (ε : ℝ) (z : ZType) : Prop :=
  IsCVaRCCPFeasible Z P G ε z ∧ ∀ z', IsCVaRCCPFeasible Z P G ε z' → obj z ≤ obj z'

theorem isCVaRCCPOptimal_def {ZType Ξ : Type*} [MeasurableSpace Ξ] (Z : Set ZType)
    (obj : ZType → ℝ) (P : Measure Ξ) (G : ZType → Ξ → ℝ) (ε : ℝ) (z : ZType) :
    IsCVaRCCPOptimal Z obj P G ε z ↔
      IsCVaRCCPFeasible Z P G ε z ∧ ∀ z', IsCVaRCCPFeasible Z P G ε z' → obj z ≤ obj z' :=
  Iff.rfl

@[simp, grind =]
theorem isCVaRCCPOptimal_iff {ZType Ξ : Type*} [MeasurableSpace Ξ] {Z : Set ZType} {obj : ZType → ℝ}
    {P : Measure Ξ} {G : ZType → Ξ → ℝ} {ε : ℝ} {z : ZType} :
    IsCVaRCCPOptimal Z obj P G ε z ↔
      IsCVaRCCPFeasible Z P G ε z ∧ ∀ z', IsCVaRCCPFeasible Z P G ε z' → obj z ≤ obj z' :=
  Iff.rfl

/-- Conservative `EReal` optimal-value inequality for CVaR-CCP: under `[IsProbabilityMeasure P]` and
`ε ∈ Set.Ioo 0 1`, the `EReal` infimum of `obj` over `IsCCPFeasible Z P G ε` is at most that over
`IsCVaRCCPFeasible Z P G ε`. -/
theorem iInf_ccpObj_le_iInf_cvarObj {ZType Ξ : Type*} [MeasurableSpace Ξ]
    (Z : Set ZType) (obj : ZType → ℝ) (P : Measure Ξ) [IsProbabilityMeasure P]
    (G : ZType → Ξ → ℝ) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    (⨅ (z : ZType) (_ : IsCCPFeasible Z P G ε z), (obj z : EReal)) ≤
      ⨅ (z : ZType) (_ : IsCVaRCCPFeasible Z P G ε z), (obj z : EReal) :=
  le_iInf fun z ↦ le_iInf fun hz ↦ iInf₂_le z (isCCPFeasible_of_isCVaRCCPFeasible hε hz)

/-- Feasibility predicate for a Wasserstein distributionally robust chance-constrained program
(DRCCP): `z ∈ Z` and `1 - ε ≤ P.real {ζ | G z ζ ≤ 0}` for every measure `P` in
`empiricalWassersteinBall p S ξ r`. -/
@[expose]
def IsDRCCPProgramFeasible {ZType Ξ : Type*} [PseudoMetricSpace Ξ] [MeasurableSpace Ξ] {N : ℕ}
    (Z : Set ZType) (p : ℝ≥0∞) (S : Set Ξ) (ξ : Fin N → Ξ) (r : ℝ)
    (G : ZType → Ξ → ℝ) (ε : ℝ) (z : ZType) : Prop :=
  z ∈ Z ∧ ∀ P ∈ empiricalWassersteinBall p S ξ r, 1 - ε ≤ P.real {ζ | G z ζ ≤ 0}

theorem isDRCCPProgramFeasible_def {ZType Ξ : Type*} [PseudoMetricSpace Ξ] [MeasurableSpace Ξ]
    {N : ℕ} (Z : Set ZType) (p : ℝ≥0∞) (S : Set Ξ) (ξ : Fin N → Ξ) (r : ℝ)
    (G : ZType → Ξ → ℝ) (ε : ℝ) (z : ZType) :
    IsDRCCPProgramFeasible Z p S ξ r G ε z ↔
      z ∈ Z ∧ ∀ P ∈ empiricalWassersteinBall p S ξ r, 1 - ε ≤ P.real {ζ | G z ζ ≤ 0} :=
  Iff.rfl

@[simp, grind =]
theorem isDRCCPProgramFeasible_iff {ZType Ξ : Type*} [PseudoMetricSpace Ξ] [MeasurableSpace Ξ]
    {N : ℕ} {Z : Set ZType} {p : ℝ≥0∞} {S : Set Ξ} {ξ : Fin N → Ξ} {r : ℝ}
    {G : ZType → Ξ → ℝ} {ε : ℝ} {z : ZType} :
    IsDRCCPProgramFeasible Z p S ξ r G ε z ↔
      z ∈ Z ∧ ∀ P ∈ empiricalWassersteinBall p S ξ r, 1 - ε ≤ P.real {ζ | G z ζ ≤ 0} :=
  Iff.rfl

/-- `EReal` infimum equivalence for worst-case probability satisfaction over
`empiricalWassersteinBall p S ξ r`. -/
theorem forall_mem_empiricalWassersteinBall_le_measureReal_iff_le_iInf {ZType Ξ : Type*}
    [PseudoMetricSpace Ξ] [MeasurableSpace Ξ] {N : ℕ} (p : ℝ≥0∞) (S : Set Ξ) (ξ : Fin N → Ξ)
    (r : ℝ) (G : ZType → Ξ → ℝ) (ε : ℝ) (z : ZType) :
    (∀ P ∈ empiricalWassersteinBall p S ξ r, 1 - ε ≤ P.real {ζ | G z ζ ≤ 0}) ↔
      ((1 - ε : ℝ) : EReal) ≤
        ⨅ P ∈ empiricalWassersteinBall p S ξ r, (P.real {ζ | G z ζ ≤ 0} : EReal) := by
  rw [le_iInf₂_iff]
  simp only [EReal.coe_le_coe_iff]

/-- When `empiricalWassersteinBall p S ξ r` is nonempty, the `EReal` worst-case probability infimum
coincides with the real-valued `sInf` over the ambiguity ball. -/
theorem iInf_measureReal_empiricalWassersteinBall_eq_sInf {Ξ : Type*} [PseudoMetricSpace Ξ]
    [MeasurableSpace Ξ] {N : ℕ} {p : ℝ≥0∞} {S : Set Ξ} {ξ : Fin N → Ξ} {r : ℝ}
    (hne : (empiricalWassersteinBall p S ξ r).Nonempty) (A : Set Ξ) :
    (⨅ P ∈ empiricalWassersteinBall p S ξ r, (P.real A : EReal)) =
      ((sInf ((fun P : Measure Ξ ↦ P.real A) '' empiricalWassersteinBall p S ξ r) : ℝ) :
        EReal) := by
  have hbdd : BddBelow ((fun P : Measure Ξ ↦ P.real A) '' empiricalWassersteinBall p S ξ r) :=
    ⟨0, by rintro _ ⟨P, _, rfl⟩; exact measureReal_nonneg⟩
  refine le_antisymm ?_ ?_
  · refine le_of_forall_gt_imp_ge_of_dense fun y hy ↦ ?_
    induction y with
    | bot => exact (not_lt_bot hy).elim
    | top => exact le_top
    | coe c =>
      rw [EReal.coe_lt_coe_iff] at hy
      obtain ⟨_, ⟨P, hP, rfl⟩, hPc⟩ := exists_lt_of_csInf_lt (hne.image _) hy
      exact (iInf₂_le P hP).trans (EReal.coe_le_coe_iff.mpr hPc.le)
  · refine le_iInf₂ fun P hP ↦ EReal.coe_le_coe_iff.mpr ?_
    exact csInf_le hbdd ⟨P, hP, rfl⟩

/-- Real-valued `sInf` equivalence for worst-case probability satisfaction when
`empiricalWassersteinBall p S ξ r` is nonempty. -/
theorem forall_mem_empiricalWassersteinBall_le_measureReal_iff_le_sInf {ZType Ξ : Type*}
    [PseudoMetricSpace Ξ] [MeasurableSpace Ξ] {N : ℕ} {p : ℝ≥0∞} {S : Set Ξ} {ξ : Fin N → Ξ}
    {r : ℝ} (hne : (empiricalWassersteinBall p S ξ r).Nonempty) (G : ZType → Ξ → ℝ) (ε : ℝ)
    (z : ZType) :
    (∀ P ∈ empiricalWassersteinBall p S ξ r, 1 - ε ≤ P.real {ζ | G z ζ ≤ 0}) ↔
      1 - ε ≤ sInf ((fun P : Measure Ξ ↦ P.real {ζ | G z ζ ≤ 0}) ''
        empiricalWassersteinBall p S ξ r) := by
  rw [forall_mem_empiricalWassersteinBall_le_measureReal_iff_le_iInf,
    iInf_measureReal_empiricalWassersteinBall_eq_sInf hne, EReal.coe_le_coe_iff]

/-- `EReal` infimum characterization of `Papers.arxiv_2210_01341.IsDRCCPProgramFeasible`. -/
theorem isDRCCPProgramFeasible_iff_le_iInf {ZType Ξ : Type*} [PseudoMetricSpace Ξ]
    [MeasurableSpace Ξ] {N : ℕ} (Z : Set ZType) (p : ℝ≥0∞) (S : Set Ξ) (ξ : Fin N → Ξ) (r : ℝ)
    (G : ZType → Ξ → ℝ) (ε : ℝ) (z : ZType) :
    IsDRCCPProgramFeasible Z p S ξ r G ε z ↔
      z ∈ Z ∧ ((1 - ε : ℝ) : EReal) ≤
        ⨅ P ∈ empiricalWassersteinBall p S ξ r, (P.real {ζ | G z ζ ≤ 0} : EReal) := by
  rw [isDRCCPProgramFeasible_iff,
    forall_mem_empiricalWassersteinBall_le_measureReal_iff_le_iInf]

/-- **Exact strict-violation complement equivalence for DRCCP**: when `G z` is measurable,
worst-case satisfaction `1 - ε ≤ P.real {ζ | G z ζ ≤ 0}` over `empiricalWassersteinBall p S ξ r` is
equivalent to the strict-violation bound `P.real {ζ | 0 < G z ζ} ≤ ε`. -/
theorem forall_mem_empiricalWassersteinBall_le_measureReal_iff_strict_violation {ZType Ξ : Type*}
    [PseudoMetricSpace Ξ] [MeasurableSpace Ξ] {N : ℕ} (p : ℝ≥0∞) (S : Set Ξ) (ξ : Fin N → Ξ)
    (r : ℝ) {G : ZType → Ξ → ℝ} (ε : ℝ) {z : ZType} (hG : Measurable (G z)) :
    (∀ P ∈ empiricalWassersteinBall p S ξ r, 1 - ε ≤ P.real {ζ | G z ζ ≤ 0}) ↔
      ∀ P ∈ empiricalWassersteinBall p S ξ r, P.real {ζ | 0 < G z ζ} ≤ ε := by
  have hm : MeasurableSet {ζ | G z ζ ≤ 0} := measurableSet_le hG measurable_const
  have hcompl : {ζ | G z ζ ≤ 0}ᶜ = {ζ | 0 < G z ζ} := by ext ζ; simp
  refine forall₂_congr fun P hP ↦ ?_
  have : IsProbabilityMeasure P := (mem_empiricalWassersteinBall_iff.mp hP).1
  have hprob : P.real {ζ | 0 < G z ζ} = 1 - P.real {ζ | G z ζ ≤ 0} := by
    rw [← hcompl, probReal_compl_eq_one_sub hm]
  rw [hprob]
  constructor <;> intro h <;> linarith

/-- **Conservative non-strict violation implication for DRCCP**: when `G z` is measurable, bounding
the non-strict event `P.real {ζ | 0 ≤ G z ζ} ≤ ε` over `empiricalWassersteinBall p S ξ r` implies
worst-case chance-constraint satisfaction `1 - ε ≤ P.real {ζ | G z ζ ≤ 0}`. -/
theorem forall_mem_empiricalWassersteinBall_le_measureReal_of_nonstrict_violation {ZType Ξ : Type*}
    [PseudoMetricSpace Ξ] [MeasurableSpace Ξ] {N : ℕ} (p : ℝ≥0∞) (S : Set Ξ) (ξ : Fin N → Ξ)
    (r : ℝ) {G : ZType → Ξ → ℝ} (ε : ℝ) {z : ZType} (hG : Measurable (G z))
    (hviol : ∀ P ∈ empiricalWassersteinBall p S ξ r, P.real {ζ | 0 ≤ G z ζ} ≤ ε) :
    ∀ P ∈ empiricalWassersteinBall p S ξ r, 1 - ε ≤ P.real {ζ | G z ζ ≤ 0} := by
  rw [forall_mem_empiricalWassersteinBall_le_measureReal_iff_strict_violation p S ξ r ε hG]
  intro P hP
  have : IsProbabilityMeasure P := (mem_empiricalWassersteinBall_iff.mp hP).1
  have hsub : {ζ | 0 < G z ζ} ⊆ {ζ | 0 ≤ G z ζ} := fun _ hζ ↦
    Set.mem_ofPred_eq.mpr (le_of_lt (Set.mem_ofPred_eq.mp hζ))
  exact (measureReal_mono hsub).trans (hviol P hP)

/-- Boundary sharpness witness on `ℝ`: for the identically zero constraint `G = 0`, single sample
`ξ 0 = 0`, radius `r = 0`, and risk tolerance `ε = 1 / 2`, every measure in the empirical
1-Wasserstein ball satisfies `1 - ε ≤ P.real {ζ | G () ζ ≤ 0}`, yet the non-strict upper bound
`P.real {ζ | 0 ≤ G () ζ} ≤ ε` fails at the empirical Dirac measure. -/
theorem not_forall_nonstrict_violation_of_dirac_zero :
    let ξ : Fin 1 → ℝ := fun _ ↦ 0
    let G : Unit → ℝ → ℝ := fun _ _ ↦ 0
    (∀ P ∈ empiricalWassersteinBall 1 (Set.univ : Set ℝ) ξ 0,
      1 - (1 / 2 : ℝ) ≤ P.real {ζ : ℝ | G () ζ ≤ 0}) ∧
      ¬ (∀ P ∈ empiricalWassersteinBall 1 (Set.univ : Set ℝ) ξ 0,
        P.real {ζ : ℝ | 0 ≤ G () ζ} ≤ (1 / 2 : ℝ)) := by
  intro ξ G
  have hset : {ζ : ℝ | G () ζ ≤ 0} = Set.univ := by ext ζ; simp [G]
  have hset' : {ζ : ℝ | 0 ≤ G () ζ} = Set.univ := by ext ζ; simp [G]
  refine ⟨fun P hP ↦ ?_, fun hall ↦ ?_⟩
  · have : IsProbabilityMeasure P := (mem_empiricalWassersteinBall_iff.mp hP).1
    rw [hset, probReal_univ]
    norm_num
  · have hemp : (TauCeti.Probability.empiricalFiniteMeasure ξ : Measure ℝ) ∈
        empiricalWassersteinBall 1 (Set.univ : Set ℝ) ξ 0 :=
      empiricalMeasure_mem_empiricalWassersteinBall 1 Set.univ ξ 0 Nat.one_pos fun _ ↦ trivial
    have : IsProbabilityMeasure (TauCeti.Probability.empiricalFiniteMeasure ξ : Measure ℝ) :=
      (mem_empiricalWassersteinBall_iff.mp hemp).1
    have hle := hall _ hemp
    rw [hset', probReal_univ] at hle
    norm_num at hle

/-- Non-degenerate polyhedral counterexample to the converse of
`forall_mem_empiricalWassersteinBall_le_measureReal_of_nonstrict_violation` in
`Papers.arxiv_2210_01341`: on `EuclideanSpace ℝ (Fin 1)` with closed convex decision set
`Z = Set.univ`, compact polyhedral support `Ξ = [-1, 0]` of nonempty interior, sample `ξ 0 = 0 ∈ Ξ`,
positive 1-Wasserstein radius `r = 1 / 2`, risk tolerance `ε = 1 / 4 ∈ Set.Ioo 0 1`, and
non-constant affine constraint `G z ζ = z 0 + ζ 0`, the decision `0` satisfies
`IsDRCCPProgramFeasible Z 1 Ξ ξ r G ε 0`, whereas the non-strict violation bound
`P.real {ζ | 0 ≤ G 0 ζ} ≤ ε` fails over `empiricalWassersteinBall 1 Ξ ξ r`. -/
theorem not_forall_nonstrict_violation_polyhedron_pos_radius :
    let Z : Set (EuclideanSpace ℝ (Fin 1)) := Set.univ
    let Ξ : Set (EuclideanSpace ℝ (Fin 1)) :=
      {ζ | Matrix.of ![![(1 : ℝ)], ![-1]] *ᵥ WithLp.ofLp ζ ≤ ![0, 1]}
    let ξ : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let r : ℝ := 1 / 2
    let ε : ℝ := 1 / 4
    let G : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ := fun z ζ ↦ z 0 + ζ 0
    IsClosed Z ∧ Convex ℝ Z ∧ IsCompact Ξ ∧ (interior Ξ).Nonempty ∧
      (∀ i, Matrix.of ![![(1 : ℝ)], ![-1]] *ᵥ WithLp.ofLp (ξ i) ≤ ![0, 1]) ∧
      0 < r ∧ ε ∈ Set.Ioo (0 : ℝ) 1 ∧ IsDRCCPProgramFeasible Z 1 Ξ ξ r G ε 0 ∧
      ¬ (∀ P ∈ empiricalWassersteinBall 1 Ξ ξ r, P.real {ζ | 0 ≤ G 0 ζ} ≤ ε) := by
  intro Z Ξ ξ r ε G
  let c : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-1 / 2]
  have hΞ_eq : Ξ = Metric.closedBall c (1 / 2) := by
    ext ζ
    have hnorm : ‖ζ - c‖ = |ζ 0 + 1 / 2| := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_one,
        Real.norm_eq_abs]
      have hsub : (ζ - c) 0 = ζ 0 + 1 / 2 := by
        change ζ 0 - (-1 / 2 : ℝ) = ζ 0 + 1 / 2
        ring
      rw [hsub]
    rw [Set.mem_ofPred_eq, Metric.mem_closedBall, dist_eq_norm, hnorm, abs_le, Pi.le_def,
      Fin.forall_fin_two]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, neg_mul]
    exact ⟨fun ⟨h0, h1⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨hlow, hhigh⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hcomp : IsCompact Ξ := hΞ_eq ▸ isCompact_closedBall c (1 / 2)
  have hint : (interior Ξ).Nonempty :=
    hΞ_eq ▸ ⟨c, Metric.ball_subset_interior_closedBall (Metric.mem_ball_self (by norm_num))⟩
  have hξ : ∀ i, Matrix.of ![![(1 : ℝ)], ![-1]] *ᵥ WithLp.ofLp (ξ i) ≤ ![0, 1] := fun i ↦ by
    change ξ i ∈ Ξ
    rw [hΞ_eq, Metric.mem_closedBall, dist_eq_norm]
    have hnorm0 : ‖ξ i - c‖ = 1 / 2 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.norm_sq_eq, Fin.sum_univ_one,
        Real.norm_eq_abs, sq_abs]
      change ((0 : ℝ) - (-1 / 2 : ℝ)) ^ 2 = (1 / 2 : ℝ) ^ 2
      norm_num
    linarith
  have hG0 : ∀ ζ : EuclideanSpace ℝ (Fin 1), G 0 ζ = ζ 0 := fun ζ ↦ by simp [G]
  have hmeas : Measurable (G 0) :=
    (funext hG0) ▸ ((continuous_apply (0 : Fin 1)).comp (PiLp.continuous_ofLp 2 _)).measurable
  have hm_le : MeasurableSet {ζ : EuclideanSpace ℝ (Fin 1) | G 0 ζ ≤ 0} :=
    measurableSet_le hmeas measurable_const
  have hm_ge : MeasurableSet {ζ : EuclideanSpace ℝ (Fin 1) | 0 ≤ G 0 ζ} :=
    measurableSet_le measurable_const hmeas
  refine ⟨isClosed_univ, convex_univ, hcomp, hint, hξ, by norm_num [r],
    ⟨by norm_num [ε], by norm_num [ε]⟩, ?_, ?_⟩
  · rw [isDRCCPProgramFeasible_iff]
    refine ⟨trivial, fun P hP ↦ ?_⟩
    obtain ⟨hprob, hsupp, _⟩ := mem_empiricalWassersteinBall_iff.mp hP
    have : IsProbabilityMeasure P := hprob
    have hsub : Ξ ⊆ {ζ | G 0 ζ ≤ 0} := fun ζ hζ ↦ by
      have h0 := hζ 0
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply,
        Matrix.cons_val_zero, one_mul] at h0
      rw [Set.mem_ofPred_eq, hG0 ζ]
      exact h0
    have hnull : P {ζ | G 0 ζ ≤ 0}ᶜ = 0 :=
      measure_mono_null (Set.compl_subset_compl.mpr hsub) hsupp
    have hcompl := probReal_compl_eq_one_sub (μ := P) hm_le
    have hreal_zero : P.real {ζ | G 0 ζ ≤ 0}ᶜ = 0 := by simp [Measure.real, hnull]
    dsimp only [ε]
    linarith
  · intro hall
    have hemp :
        (TauCeti.Probability.empiricalFiniteMeasure ξ : Measure (EuclideanSpace ℝ (Fin 1))) ∈
          empiricalWassersteinBall 1 Ξ ξ r :=
      empiricalMeasure_mem_empiricalWassersteinBall 1 Ξ ξ r Nat.one_pos hξ
    have hle := hall _ hemp
    have hmeas_one :
        (TauCeti.Probability.empiricalFiniteMeasure ξ : Measure (EuclideanSpace ℝ (Fin 1)))
          {ζ | 0 ≤ G 0 ζ} = 1 := by
      rw [TauCeti.Probability.empiricalFiniteMeasure_apply hm_ge, Fintype.card_fin,
        Fin.sum_univ_one]
      have hmem0 : ξ 0 ∈ {ζ : EuclideanSpace ℝ (Fin 1) | 0 ≤ G 0 ζ} := by simp [ξ, G]
      simp [hmem0]
    have hreal_one :
        (TauCeti.Probability.empiricalFiniteMeasure ξ :
          Measure (EuclideanSpace ℝ (Fin 1))).real {ζ | 0 ≤ G 0 ζ} = 1 := by
      rw [Measure.real, hmeas_one, ENNReal.toReal_one]
    rw [hreal_one] at hle
    dsimp only [ε] at hle
    norm_num at hle

/-- Global optimality predicate for a Wasserstein distributionally robust chance-constrained
program (DRCCP): `z` is `Papers.arxiv_2210_01341.IsDRCCPProgramFeasible` and minimizes `obj`
across all DRCCP-feasible decisions. -/
@[expose]
def IsDRCCPOptimal {ZType Ξ : Type*} [PseudoMetricSpace Ξ] [MeasurableSpace Ξ] {N : ℕ}
    (Z : Set ZType) (obj : ZType → ℝ) (p : ℝ≥0∞) (S : Set Ξ) (ξ : Fin N → Ξ) (r : ℝ)
    (G : ZType → Ξ → ℝ) (ε : ℝ) (z : ZType) : Prop :=
  IsDRCCPProgramFeasible Z p S ξ r G ε z ∧
    ∀ z', IsDRCCPProgramFeasible Z p S ξ r G ε z' → obj z ≤ obj z'

theorem isDRCCPOptimal_def {ZType Ξ : Type*} [PseudoMetricSpace Ξ] [MeasurableSpace Ξ] {N : ℕ}
    (Z : Set ZType) (obj : ZType → ℝ) (p : ℝ≥0∞) (S : Set Ξ) (ξ : Fin N → Ξ) (r : ℝ)
    (G : ZType → Ξ → ℝ) (ε : ℝ) (z : ZType) :
    IsDRCCPOptimal Z obj p S ξ r G ε z ↔
      IsDRCCPProgramFeasible Z p S ξ r G ε z ∧
        ∀ z', IsDRCCPProgramFeasible Z p S ξ r G ε z' → obj z ≤ obj z' :=
  Iff.rfl

@[simp, grind =]
theorem isDRCCPOptimal_iff {ZType Ξ : Type*} [PseudoMetricSpace Ξ] [MeasurableSpace Ξ] {N : ℕ}
    {Z : Set ZType} {obj : ZType → ℝ} {p : ℝ≥0∞} {S : Set Ξ} {ξ : Fin N → Ξ} {r : ℝ}
    {G : ZType → Ξ → ℝ} {ε : ℝ} {z : ZType} :
    IsDRCCPOptimal Z obj p S ξ r G ε z ↔
      IsDRCCPProgramFeasible Z p S ξ r G ε z ∧
        ∀ z', IsDRCCPProgramFeasible Z p S ξ r G ε z' → obj z ≤ obj z' :=
  Iff.rfl

/-- Feasibility predicate for the CVaR-approximated Wasserstein distributionally robust
chance-constrained program (CVaR-DRCCP): `z ∈ Z` and
`IsDRCVaRFeasible (empiricalWassersteinBall p S ξ r) (G z) ε`. -/
@[expose]
def IsDRCCPCVaRProgramFeasible {ZType Ξ : Type*} [PseudoMetricSpace Ξ] [MeasurableSpace Ξ]
    {N : ℕ} (Z : Set ZType) (p : ℝ≥0∞) (S : Set Ξ) (ξ : Fin N → Ξ) (r : ℝ)
    (G : ZType → Ξ → ℝ) (ε : ℝ) (z : ZType) : Prop :=
  z ∈ Z ∧ IsDRCVaRFeasible (empiricalWassersteinBall p S ξ r) (G z) ε

theorem isDRCCPCVaRProgramFeasible_def {ZType Ξ : Type*} [PseudoMetricSpace Ξ] [MeasurableSpace Ξ]
    {N : ℕ} (Z : Set ZType) (p : ℝ≥0∞) (S : Set Ξ) (ξ : Fin N → Ξ) (r : ℝ)
    (G : ZType → Ξ → ℝ) (ε : ℝ) (z : ZType) :
    IsDRCCPCVaRProgramFeasible Z p S ξ r G ε z ↔
      z ∈ Z ∧ IsDRCVaRFeasible (empiricalWassersteinBall p S ξ r) (G z) ε :=
  Iff.rfl

@[simp, grind =]
theorem isDRCCPCVaRProgramFeasible_iff {ZType Ξ : Type*} [PseudoMetricSpace Ξ] [MeasurableSpace Ξ]
    {N : ℕ} {Z : Set ZType} {p : ℝ≥0∞} {S : Set Ξ} {ξ : Fin N → Ξ} {r : ℝ}
    {G : ZType → Ξ → ℝ} {ε : ℝ} {z : ZType} :
    IsDRCCPCVaRProgramFeasible Z p S ξ r G ε z ↔
      z ∈ Z ∧ IsDRCVaRFeasible (empiricalWassersteinBall p S ξ r) (G z) ε :=
  Iff.rfl

/-- Worst-case Expected Shortfall supremum characterization of
`Papers.arxiv_2210_01341.IsDRCCPCVaRProgramFeasible` for `ε ∈ Set.Ioo 0 1`. -/
theorem isDRCCPCVaRProgramFeasible_iff_iSup_rvExpectedShortfall_le_zero {ZType Ξ : Type*}
    [PseudoMetricSpace Ξ] [MeasurableSpace Ξ] {N : ℕ} (Z : Set ZType) (p : ℝ≥0∞) (S : Set Ξ)
    (ξ : Fin N → Ξ) (r : ℝ) (G : ZType → Ξ → ℝ) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (z : ZType) :
    IsDRCCPCVaRProgramFeasible Z p S ξ r G ε z ↔
      z ∈ Z ∧ (∀ P ∈ empiricalWassersteinBall p S ξ r, Integrable (G z) P) ∧
        (⨆ P ∈ empiricalWassersteinBall p S ξ r,
          (ProbabilityTheory.rvExpectedShortfall P (1 - ε) (G z) : EReal)) ≤ 0 := by
  rw [isDRCCPCVaRProgramFeasible_iff, isDRCVaRFeasible_iff_iSup_rvExpectedShortfall_le_zero
    (fun _ hP ↦ (mem_empiricalWassersteinBall_iff.mp hP).1) hε]

/-- Minimax Rockafellar–Uryasev `EReal` characterization of
`Papers.arxiv_2210_01341.IsDRCCPCVaRProgramFeasible` for `ε ∈ Set.Ioo 0 1`. -/
theorem isDRCCPCVaRProgramFeasible_iff_iSup_iInf_ereal_le_zero {ZType Ξ : Type*}
    [PseudoMetricSpace Ξ] [MeasurableSpace Ξ] {N : ℕ} (Z : Set ZType) (p : ℝ≥0∞) (S : Set Ξ)
    (ξ : Fin N → Ξ) (r : ℝ) (G : ZType → Ξ → ℝ) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (z : ZType) :
    IsDRCCPCVaRProgramFeasible Z p S ξ r G ε z ↔
      z ∈ Z ∧ (∀ P ∈ empiricalWassersteinBall p S ξ r, Integrable (G z) P) ∧
        (⨆ P ∈ empiricalWassersteinBall p S ξ r,
          ⨅ t : ℝ, (cvarShiftObj P (G z) ε t : EReal)) ≤ 0 := by
  rw [isDRCCPCVaRProgramFeasible_iff, isDRCVaRFeasible_iff_iSup_iInf_ereal_le_zero
    (fun _ hP ↦ (mem_empiricalWassersteinBall_iff.mp hP).1) hε]

/-- **Nemirovski–Shapiro conservative approximation for DRCCP**: for `ε ∈ Set.Ioo 0 1`, every
`IsDRCCPCVaRProgramFeasible` decision is `IsDRCCPProgramFeasible`. -/
theorem isDRCCPProgramFeasible_of_isDRCCPCVaRProgramFeasible {ZType Ξ : Type*}
    [PseudoMetricSpace Ξ] [MeasurableSpace Ξ] {N : ℕ} {Z : Set ZType} {p : ℝ≥0∞} {S : Set Ξ}
    {ξ : Fin N → Ξ} {r : ℝ} {G : ZType → Ξ → ℝ} {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) {z : ZType}
    (h : IsDRCCPCVaRProgramFeasible Z p S ξ r G ε z) :
    IsDRCCPProgramFeasible Z p S ξ r G ε z := by
  rw [isDRCCPCVaRProgramFeasible_iff] at h
  exact ⟨h.1, drjcc_real_of_isDRCVaRFeasible
    (fun _ hP ↦ (mem_empiricalWassersteinBall_iff.mp hP).1) hε h.2⟩

/-- Set-inclusion form of the conservative CVaR-DRCCP approximation for `ε ∈ Set.Ioo 0 1`. -/
theorem drccpCVaRProgramFeasibleSet_subset_drccpProgramFeasibleSet {ZType Ξ : Type*}
    [PseudoMetricSpace Ξ] [MeasurableSpace Ξ] {N : ℕ} (Z : Set ZType) (p : ℝ≥0∞) (S : Set Ξ)
    (ξ : Fin N → Ξ) (r : ℝ) (G : ZType → Ξ → ℝ) {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    {z | IsDRCCPCVaRProgramFeasible Z p S ξ r G ε z} ⊆
      {z | IsDRCCPProgramFeasible Z p S ξ r G ε z} :=
  fun _ hz ↦ isDRCCPProgramFeasible_of_isDRCCPCVaRProgramFeasible hε hz

/-- Global optimality predicate for the CVaR-approximated Wasserstein distributionally robust
chance-constrained program (CVaR-DRCCP): `z` is
`Papers.arxiv_2210_01341.IsDRCCPCVaRProgramFeasible` and minimizes `obj` across all
CVaR-DRCCP-feasible decisions. -/
@[expose]
def IsDRCCPCVaROptimal {ZType Ξ : Type*} [PseudoMetricSpace Ξ] [MeasurableSpace Ξ] {N : ℕ}
    (Z : Set ZType) (obj : ZType → ℝ) (p : ℝ≥0∞) (S : Set Ξ) (ξ : Fin N → Ξ) (r : ℝ)
    (G : ZType → Ξ → ℝ) (ε : ℝ) (z : ZType) : Prop :=
  IsDRCCPCVaRProgramFeasible Z p S ξ r G ε z ∧
    ∀ z', IsDRCCPCVaRProgramFeasible Z p S ξ r G ε z' → obj z ≤ obj z'

theorem isDRCCPCVaROptimal_def {ZType Ξ : Type*} [PseudoMetricSpace Ξ] [MeasurableSpace Ξ]
    {N : ℕ} (Z : Set ZType) (obj : ZType → ℝ) (p : ℝ≥0∞) (S : Set Ξ) (ξ : Fin N → Ξ) (r : ℝ)
    (G : ZType → Ξ → ℝ) (ε : ℝ) (z : ZType) :
    IsDRCCPCVaROptimal Z obj p S ξ r G ε z ↔
      IsDRCCPCVaRProgramFeasible Z p S ξ r G ε z ∧
        ∀ z', IsDRCCPCVaRProgramFeasible Z p S ξ r G ε z' → obj z ≤ obj z' :=
  Iff.rfl

@[simp, grind =]
theorem isDRCCPCVaROptimal_iff {ZType Ξ : Type*} [PseudoMetricSpace Ξ] [MeasurableSpace Ξ]
    {N : ℕ} {Z : Set ZType} {obj : ZType → ℝ} {p : ℝ≥0∞} {S : Set Ξ} {ξ : Fin N → Ξ} {r : ℝ}
    {G : ZType → Ξ → ℝ} {ε : ℝ} {z : ZType} :
    IsDRCCPCVaROptimal Z obj p S ξ r G ε z ↔
      IsDRCCPCVaRProgramFeasible Z p S ξ r G ε z ∧
        ∀ z', IsDRCCPCVaRProgramFeasible Z p S ξ r G ε z' → obj z ≤ obj z' :=
  Iff.rfl

/-- Conservative `EReal` optimal-value inequality for CVaR-DRCCP: for `ε ∈ Set.Ioo 0 1`, the
`EReal` infimum of `obj` over `IsDRCCPProgramFeasible Z p S ξ r G ε` is at most that over
`IsDRCCPCVaRProgramFeasible Z p S ξ r G ε`. -/
theorem iInf_drccpObj_le_iInf_drccpCVaRObj {ZType Ξ : Type*}
    [PseudoMetricSpace Ξ] [MeasurableSpace Ξ] {N : ℕ} (Z : Set ZType) (obj : ZType → ℝ)
    (p : ℝ≥0∞) (S : Set Ξ) (ξ : Fin N → Ξ) (r : ℝ) (G : ZType → Ξ → ℝ) {ε : ℝ}
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    (⨅ (z : ZType) (_ : IsDRCCPProgramFeasible Z p S ξ r G ε z), (obj z : EReal)) ≤
      ⨅ (z : ZType) (_ : IsDRCCPCVaRProgramFeasible Z p S ξ r G ε z), (obj z : EReal) :=
  le_iInf fun z ↦ le_iInf fun hz ↦
    iInf₂_le z (isDRCCPProgramFeasible_of_isDRCCPCVaRProgramFeasible hε hz)

end DRCCPPreliminaries

end Papers.arxiv_2210_01341
