module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kees van Berkel, Tim S. Lyon, Matteo
   Pascucci, "A logical analysis of instrumentality judgments: means-end relations in the
   context of experience and expectations", arXiv:2209.02287 (v2),
   https://arxiv.org/abs/2209.02287.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_02287.SyntacticInstrumentality
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Comparative Instrumentality Judgments and Witness/Ratio Thresholds

Formalizes comparative instrumentality relations, witness-count thresholds, and success-ratio
goodness and poorness thresholds over $\mathcal{L}_{\mathsf{TLAE}}$-models from
`arXiv:2209.02287v2` under standard Lean axioms.

## Main declarations

- `QuasiModel.availCandInstr`, `QuasiModel.availExCandInstr`, `QuasiModel.betterCandInstr`,
  `QuasiModel.betterCandInstrList`: available and excellent candidate instrument sets and
  multi-alternative candidate comparisons by past success ratio.
- `QuasiModel.candInstrCooccurThreshold`, `QuasiModel.candInstrRatioThreshold`,
  `QuasiModel.candInstrDoubleThreshold`: candidate-instrument co-occurrence, success-ratio, and
  combined double-threshold sets.
- `QuasiModel.betterInstr`, `QuasiModel.strictBetterInstr`, `QuasiModel.betterInstrList`,
  `QuasiModel.naiveBestInstr`, `QuasiModel.naiveWorstInstr`,
  `QuasiModel.IsTLAEModel.exists_naiveBestInstr_and_naiveWorstInstr`: naive weak and strict
  betterness orderings over available proper instruments, naive best and worst sets, and finite
  existence of upper and lower bounds.
- `QuasiModel.availInstrThreshold`, `QuasiModel.betterInstrThreshold`,
  `QuasiModel.strictBetterInstrThreshold`, `QuasiModel.bestInstr`, `QuasiModel.worstInstr`,
  `QuasiModel.IsTLAEModel.exists_bestInstr_and_worstInstr`: witness-count threshold sets,
  threshold betterness, invariance under provable action equivalence `ActEquiv`, and finite
  existence of best and worst threshold instruments.
- `QuasiModel.goodInstr`, `QuasiModel.poorInstr`, `QuasiModel.goodInstrThreshold`,
  `QuasiModel.poorInstrThreshold`: success-ratio and double thresholds for good and poor
  instruments, disjointness for $r_{\mathrm{poor}} < r_{\mathrm{good}}$, and strict-interval
  characterization of instruments that are neither good nor poor.

## Source correspondence

- `Resubmission2022.tex` Section 2.3 and Section 2.4
  (, items 1 and 2(i)–(iii)): `QuasiModel.availCandInstr`,
  `QuasiModel.availExCandInstr`, `QuasiModel.betterCandInstr`,
  `QuasiModel.betterCandInstrList`, `QuasiModel.candInstrCooccurThreshold`,
  `QuasiModel.candInstrRatioThreshold`, `QuasiModel.candInstrDoubleThreshold`.
- `Resubmission2022.tex` Section 5.2.1 (, `d23`–`d27`,
  , , ,
  , ): `QuasiModel.betterInstr` through
  `QuasiModel.IsTLAEModel.exists_bestInstr_and_worstInstr`.
- `Resubmission2022.tex` Section 5.2.2 (, `d28`–`d30`,
  , ,
  ): `QuasiModel.goodInstr` through
  `QuasiModel.mem_availInstr_diff_goodInstr_union_poorInstr_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_02287

universe u v w

/-! ## Candidate Instruments, Threshold Clauses, and Multi-Alternative Comparisons -/

section CandidateComparisons

variable {Act : Type u} {Agent : Type v} {W : Type w}

/-- Set of candidate $\phi$-instruments for agent $\alpha$ at $w$ evaluated over the entire
past. -/
def QuasiModel.availCandInstr (M : QuasiModel Act Agent W) (w : W) (α : Agent)
    (φ : Formula Act Agent) : Set (ActionType Act) :=
  {Δ | M.SatisfiesCandInstrAllPast w α Δ φ}

/-- Unfolding equation for `QuasiModel.availCandInstr`. -/
theorem QuasiModel.availCandInstr_def (M : QuasiModel Act Agent W) (w : W) (α : Agent)
    (φ : Formula Act Agent) :
    M.availCandInstr w α φ = {Δ | M.SatisfiesCandInstrAllPast w α Δ φ} :=
  QuasiModel.availCandInstr.eq_1 M w α φ

/-- Membership in `QuasiModel.availCandInstr` holds iff entire-past candidate instrumentality
is satisfied. -/
@[simp] theorem QuasiModel.mem_availCandInstr_iff (M : QuasiModel Act Agent W) (w : W)
    (α : Agent) (φ : Formula Act Agent) (Δ : ActionType Act) :
    Δ ∈ M.availCandInstr w α φ ↔ M.SatisfiesCandInstrAllPast w α Δ φ := by
  rw [availCandInstr_def, Set.mem_ofPred_eq]

/-- Set of excellent candidate $\phi$-instruments for agent $\alpha$ at $w$ over the entire
past. -/
def QuasiModel.availExCandInstr (M : QuasiModel Act Agent W) (w : W) (α : Agent)
    (φ : Formula Act Agent) : Set (ActionType Act) :=
  {Δ | M.SatisfiesCandInstrAllPast w α Δ φ ∧
    ∀ k : ℕ, 1 ≤ k → M.Satisfies w (.pastBoxIter k (.would α Δ φ))}

/-- Unfolding equation for `QuasiModel.availExCandInstr`. -/
theorem QuasiModel.availExCandInstr_def (M : QuasiModel Act Agent W) (w : W) (α : Agent)
    (φ : Formula Act Agent) :
    M.availExCandInstr w α φ = {Δ | M.SatisfiesCandInstrAllPast w α Δ φ ∧
      ∀ k : ℕ, 1 ≤ k → M.Satisfies w (.pastBoxIter k (.would α Δ φ))} :=
  QuasiModel.availExCandInstr.eq_1 M w α φ

/-- Membership in `QuasiModel.availExCandInstr` holds iff entire-past candidate instrumentality
holds and every positive past step satisfies `Formula.would`. -/
@[simp] theorem QuasiModel.mem_availExCandInstr_iff (M : QuasiModel Act Agent W) (w : W)
    (α : Agent) (φ : Formula Act Agent) (Δ : ActionType Act) :
    Δ ∈ M.availExCandInstr w α φ ↔ M.SatisfiesCandInstrAllPast w α Δ φ ∧
      ∀ k : ℕ, 1 ≤ k → M.Satisfies w (.pastBoxIter k (.would α Δ φ)) := by
  rw [availExCandInstr_def, Set.mem_ofPred_eq]

/-- Every available proper $\phi$-instrument is a candidate $\phi$-instrument. -/
theorem QuasiModel.availInstr_subset_availCandInstr (M : QuasiModel Act Agent W) (w : W)
    (α : Agent) (φ : Formula Act Agent) : M.availInstr w α φ ⊆ M.availCandInstr w α φ :=
  fun _ hΔ ↦ ((M.satisfiesInstrAllPast_iff w α _ φ).mp ((M.mem_availInstr_iff w α φ _).mp hΔ)).1

/-- Every excellent candidate $\phi$-instrument is a candidate $\phi$-instrument. -/
theorem QuasiModel.availExCandInstr_subset_availCandInstr (M : QuasiModel Act Agent W) (w : W)
    (α : Agent) (φ : Formula Act Agent) : M.availExCandInstr w α φ ⊆ M.availCandInstr w α φ :=
  fun _ hΔ ↦ ((M.mem_availExCandInstr_iff w α φ _).mp hΔ).1

/-- Once the horizon $n$ reaches the past depth of $w$ in an $\mathcal{L}_{\mathsf{TLAE}}$-model,
syntactic excellent candidate instrumentality coincides with `QuasiModel.availExCandInstr`. -/
theorem QuasiModel.IsTLAEModel.satisfies_exCandInstr_iff_mem_availExCandInstr
    {M : QuasiModel Act Agent W} (hM : M.IsTLAEModel) {w : W} {n : ℕ}
    (hn : hM.pastDepth w ≤ n) (α : Agent) (Δ : ActionType Act) (φ : Formula Act Agent) :
    M.Satisfies w (.exCandInstr α Δ n φ) ↔ Δ ∈ M.availExCandInstr w α φ := by
  rw [M.satisfies_exCandInstr_iff, M.mem_availExCandInstr_iff,
    hM.satisfies_candInstr_iff_allPast hn]
  refine and_congr_right fun _ ↦ ⟨fun h k hk1 ↦ ?_, fun h k hk1 _ ↦ h k hk1⟩
  by_cases hkn : k ≤ n
  · exact h k hk1 hkn
  · exact hM.satisfies_pastBoxIter_of_pastDepth_lt (by omega) _

/-- Every candidate $\phi$-instrument in an $\mathcal{L}_{\mathsf{TLAE}}$-model has at least one
past achievement witness. -/
theorem QuasiModel.IsTLAEModel.ncard_achievSet_pos_of_mem_availCandInstr
    {M : QuasiModel Act Agent W} (hM : M.IsTLAEModel) {w : W} {α : Agent}
    {φ : Formula Act Agent} {Δ : ActionType Act} (hΔ : Δ ∈ M.availCandInstr w α φ) :
    0 < (M.achievSet w α φ Δ).ncard := by
  rw [Set.ncard_pos (hM.achievSet_finite w α φ Δ)]
  rcases (M.satisfiesCandInstrAllPast_iff w α Δ φ).mp
      ((M.mem_availCandInstr_iff w α φ Δ).mp hΔ) with ⟨i, hi⟩
  exact ⟨_, (M.mem_achievSet_iff w α φ Δ _).mpr ⟨i, rfl, hi⟩⟩

/-- Every candidate $\phi$-instrument in an $\mathcal{L}_{\mathsf{TLAE}}$-model has a positive
total count of past achievement and failure witnesses. -/
theorem QuasiModel.IsTLAEModel.ncard_achievSet_union_failSet_pos_of_mem_availCandInstr
    {M : QuasiModel Act Agent W} (hM : M.IsTLAEModel) {w : W} {α : Agent}
    {φ : Formula Act Agent} {Δ : ActionType Act} (hΔ : Δ ∈ M.availCandInstr w α φ) :
    0 < (M.achievSet w α φ Δ ∪ M.failSet w α φ Δ).ncard := by
  have hpos := hM.ncard_achievSet_pos_of_mem_availCandInstr hΔ
  rw [hM.ncard_achievSet_union_failSet]; omega

/-- Strict pairwise comparison of candidate $\phi$-instruments by past success ratio. -/
def QuasiModel.betterCandInstr (M : QuasiModel Act Agent W) (w : W) (α : Agent)
    (φ : Formula Act Agent) (Δ Γ : ActionType Act) : Prop :=
  Δ ∈ M.availCandInstr w α φ ∧ Γ ∈ M.availCandInstr w α φ ∧
    M.successRatio w α φ Γ < M.successRatio w α φ Δ

/-- Unfolding equation for `QuasiModel.betterCandInstr`. -/
theorem QuasiModel.betterCandInstr_def (M : QuasiModel Act Agent W) (w : W) (α : Agent)
    (φ : Formula Act Agent) (Δ Γ : ActionType Act) :
    M.betterCandInstr w α φ Δ Γ = (Δ ∈ M.availCandInstr w α φ ∧ Γ ∈ M.availCandInstr w α φ ∧
      M.successRatio w α φ Γ < M.successRatio w α φ Δ) :=
  QuasiModel.betterCandInstr.eq_1 M w α φ Δ Γ

/-- Characterization of strict pairwise comparison `QuasiModel.betterCandInstr`. -/
@[simp] theorem QuasiModel.betterCandInstr_iff (M : QuasiModel Act Agent W) (w : W) (α : Agent)
    (φ : Formula Act Agent) (Δ Γ : ActionType Act) :
    M.betterCandInstr w α φ Δ Γ ↔ Δ ∈ M.availCandInstr w α φ ∧ Γ ∈ M.availCandInstr w α φ ∧
      M.successRatio w α φ Γ < M.successRatio w α φ Δ := by rw [betterCandInstr_def]

/-- Strict comparison of a candidate $\phi$-instrument $\Delta$ against a finite list of
alternative candidate $\phi$-instruments $\Gamma_1, \dots, \Gamma_n$. -/
def QuasiModel.betterCandInstrList (M : QuasiModel Act Agent W) (w : W) (α : Agent)
    (φ : Formula Act Agent) (Δ : ActionType Act) (Γs : List (ActionType Act)) : Prop :=
  Δ ∈ M.availCandInstr w α φ ∧
    ∀ Γ ∈ Γs, Γ ∈ M.availCandInstr w α φ ∧ M.successRatio w α φ Γ < M.successRatio w α φ Δ

/-- Unfolding equation for `QuasiModel.betterCandInstrList`. -/
theorem QuasiModel.betterCandInstrList_def (M : QuasiModel Act Agent W) (w : W) (α : Agent)
    (φ : Formula Act Agent) (Δ : ActionType Act) (Γs : List (ActionType Act)) :
    M.betterCandInstrList w α φ Δ Γs = (Δ ∈ M.availCandInstr w α φ ∧
      ∀ Γ ∈ Γs, Γ ∈ M.availCandInstr w α φ ∧ M.successRatio w α φ Γ < M.successRatio w α φ Δ) :=
  QuasiModel.betterCandInstrList.eq_1 M w α φ Δ Γs

/-- Characterization of multi-alternative candidate comparison
`QuasiModel.betterCandInstrList`. -/
@[simp] theorem QuasiModel.betterCandInstrList_iff (M : QuasiModel Act Agent W) (w : W)
    (α : Agent) (φ : Formula Act Agent) (Δ : ActionType Act) (Γs : List (ActionType Act)) :
    M.betterCandInstrList w α φ Δ Γs ↔ Δ ∈ M.availCandInstr w α φ ∧
      ∀ Γ ∈ Γs, Γ ∈ M.availCandInstr w α φ ∧ M.successRatio w α φ Γ < M.successRatio w α φ Δ := by
  rw [betterCandInstrList_def]

/-- Comparing a candidate instrument against a singleton list reduces to
`QuasiModel.betterCandInstr`. -/
theorem QuasiModel.betterCandInstrList_singleton (M : QuasiModel Act Agent W) (w : W)
    (α : Agent) (φ : Formula Act Agent) (Δ Γ : ActionType Act) :
    M.betterCandInstrList w α φ Δ [Γ] ↔ M.betterCandInstr w α φ Δ Γ := by simp

/-- Candidate $\phi$-instruments meeting a lower bound $n$ on past achievement witnesses
(co-occurrences of $\Delta$ securing $\phi$). -/
def QuasiModel.candInstrCooccurThreshold (M : QuasiModel Act Agent W) (w : W) (α : Agent)
    (φ : Formula Act Agent) (n : ℕ) : Set (ActionType Act) :=
  {Δ | Δ ∈ M.availCandInstr w α φ ∧ n ≤ (M.achievSet w α φ Δ).ncard}

/-- Unfolding equation for `QuasiModel.candInstrCooccurThreshold`. -/
theorem QuasiModel.candInstrCooccurThreshold_def (M : QuasiModel Act Agent W) (w : W)
    (α : Agent) (φ : Formula Act Agent) (n : ℕ) :
    M.candInstrCooccurThreshold w α φ n =
      {Δ | Δ ∈ M.availCandInstr w α φ ∧ n ≤ (M.achievSet w α φ Δ).ncard} :=
  QuasiModel.candInstrCooccurThreshold.eq_1 M w α φ n

/-- Membership in `QuasiModel.candInstrCooccurThreshold` holds iff $\Delta$ is a candidate
$\phi$-instrument with at least $n$ past achievement witnesses. -/
@[simp] theorem QuasiModel.mem_candInstrCooccurThreshold_iff (M : QuasiModel Act Agent W)
    (w : W) (α : Agent) (φ : Formula Act Agent) (n : ℕ) (Δ : ActionType Act) :
    Δ ∈ M.candInstrCooccurThreshold w α φ n ↔
      Δ ∈ M.availCandInstr w α φ ∧ n ≤ (M.achievSet w α φ Δ).ncard := by
  rw [candInstrCooccurThreshold_def, Set.mem_ofPred_eq]

/-- Candidate $\phi$-instruments meeting a lower bound $r$ on their past success ratio. -/
def QuasiModel.candInstrRatioThreshold (M : QuasiModel Act Agent W) (w : W) (α : Agent)
    (φ : Formula Act Agent) (r : ℝ) : Set (ActionType Act) :=
  {Δ | Δ ∈ M.availCandInstr w α φ ∧ r ≤ M.successRatio w α φ Δ}

/-- Unfolding equation for `QuasiModel.candInstrRatioThreshold`. -/
theorem QuasiModel.candInstrRatioThreshold_def (M : QuasiModel Act Agent W) (w : W) (α : Agent)
    (φ : Formula Act Agent) (r : ℝ) :
    M.candInstrRatioThreshold w α φ r =
      {Δ | Δ ∈ M.availCandInstr w α φ ∧ r ≤ M.successRatio w α φ Δ} :=
  QuasiModel.candInstrRatioThreshold.eq_1 M w α φ r

/-- Membership in `QuasiModel.candInstrRatioThreshold` holds iff $\Delta$ is a candidate
$\phi$-instrument whose success ratio is at least $r$. -/
@[simp] theorem QuasiModel.mem_candInstrRatioThreshold_iff (M : QuasiModel Act Agent W) (w : W)
    (α : Agent) (φ : Formula Act Agent) (r : ℝ) (Δ : ActionType Act) :
    Δ ∈ M.candInstrRatioThreshold w α φ r ↔
      Δ ∈ M.availCandInstr w α φ ∧ r ≤ M.successRatio w α φ Δ := by
  rw [candInstrRatioThreshold_def, Set.mem_ofPred_eq]

/-- Candidate $\phi$-instruments simultaneously meeting both a past co-occurrence lower bound $n$
and a success-ratio lower bound $r$, defined as
`candInstrCooccurThreshold ∩ candInstrRatioThreshold`. -/
def QuasiModel.candInstrDoubleThreshold (M : QuasiModel Act Agent W) (w : W) (α : Agent)
    (φ : Formula Act Agent) (n : ℕ) (r : ℝ) : Set (ActionType Act) :=
  M.candInstrCooccurThreshold w α φ n ∩ M.candInstrRatioThreshold w α φ r

/-- Unfolding equation showing `candInstrDoubleThreshold = candInstrCooccurThreshold ∩
candInstrRatioThreshold`. -/
theorem QuasiModel.candInstrDoubleThreshold_def (M : QuasiModel Act Agent W) (w : W) (α : Agent)
    (φ : Formula Act Agent) (n : ℕ) (r : ℝ) :
    M.candInstrDoubleThreshold w α φ n r =
      M.candInstrCooccurThreshold w α φ n ∩ M.candInstrRatioThreshold w α φ r :=
  QuasiModel.candInstrDoubleThreshold.eq_1 M w α φ n r

/-- Membership in `QuasiModel.candInstrDoubleThreshold` holds iff $\Delta$ belongs to both
`QuasiModel.candInstrCooccurThreshold` and `QuasiModel.candInstrRatioThreshold`. -/
@[simp] theorem QuasiModel.mem_candInstrDoubleThreshold_iff (M : QuasiModel Act Agent W) (w : W)
    (α : Agent) (φ : Formula Act Agent) (n : ℕ) (r : ℝ) (Δ : ActionType Act) :
    Δ ∈ M.candInstrDoubleThreshold w α φ n r ↔
      Δ ∈ M.candInstrCooccurThreshold w α φ n ∧ Δ ∈ M.candInstrRatioThreshold w α φ r := by
  rw [candInstrDoubleThreshold_def, Set.mem_inter_iff]

end CandidateComparisons

/-! ## Naive Betterness Ordering, Best Instruments, and Worst Instruments -/

section NaiveBetterness

variable {Act : Type u} {Agent : Type v} {W : Type w}

/-- Weak betterness $\Delta^{\alpha} \succeq^{w}_{\phi} \Gamma^{\alpha}$ over available
$\phi$-instruments at $w$. -/
def QuasiModel.betterInstr (M : QuasiModel Act Agent W) (w : W) (α : Agent)
    (φ : Formula Act Agent) (Δ Γ : ActionType Act) : Prop :=
  Δ ∈ M.availInstr w α φ ∧ Γ ∈ M.availInstr w α φ ∧
    M.successRatio w α φ Γ ≤ M.successRatio w α φ Δ

/-- Unfolding equation for `QuasiModel.betterInstr`. -/
theorem QuasiModel.betterInstr_def (M : QuasiModel Act Agent W) (w : W) (α : Agent)
    (φ : Formula Act Agent) (Δ Γ : ActionType Act) :
    M.betterInstr w α φ Δ Γ = (Δ ∈ M.availInstr w α φ ∧ Γ ∈ M.availInstr w α φ ∧
      M.successRatio w α φ Γ ≤ M.successRatio w α φ Δ) :=
  QuasiModel.betterInstr.eq_1 M w α φ Δ Γ

/-- Characterization of weak betterness `QuasiModel.betterInstr`. -/
@[simp] theorem QuasiModel.betterInstr_iff (M : QuasiModel Act Agent W) (w : W) (α : Agent)
    (φ : Formula Act Agent) (Δ Γ : ActionType Act) :
    M.betterInstr w α φ Δ Γ ↔ Δ ∈ M.availInstr w α φ ∧ Γ ∈ M.availInstr w α φ ∧
      M.successRatio w α φ Γ ≤ M.successRatio w α φ Δ := by rw [betterInstr_def]

/-- Reflexivity of `QuasiModel.betterInstr` on available $\phi$-instruments. -/
theorem QuasiModel.betterInstr_refl (M : QuasiModel Act Agent W) {w : W} {α : Agent}
    {φ : Formula Act Agent} {Δ : ActionType Act} (hΔ : Δ ∈ M.availInstr w α φ) :
    M.betterInstr w α φ Δ Δ :=
  (M.betterInstr_iff w α φ Δ Δ).mpr ⟨hΔ, hΔ, le_rfl⟩

/-- Transitivity of `QuasiModel.betterInstr` on available $\phi$-instruments. -/
theorem QuasiModel.betterInstr_trans (M : QuasiModel Act Agent W) {w : W} {α : Agent}
    {φ : Formula Act Agent} {Δ Γ Θ : ActionType Act}
    (h₁ : M.betterInstr w α φ Δ Γ) (h₂ : M.betterInstr w α φ Γ Θ) :
    M.betterInstr w α φ Δ Θ := by
  rcases (M.betterInstr_iff w α φ Δ Γ).mp h₁ with ⟨hΔ, _, hΓΔ⟩
  rcases (M.betterInstr_iff w α φ Γ Θ).mp h₂ with ⟨_, hΘ, hΘΓ⟩
  exact (M.betterInstr_iff w α φ Δ Θ).mpr ⟨hΔ, hΘ, hΘΓ.trans hΓΔ⟩

/-- Totality of `QuasiModel.betterInstr` across any pair of available $\phi$-instruments. -/
theorem QuasiModel.betterInstr_total (M : QuasiModel Act Agent W) {w : W} {α : Agent}
    {φ : Formula Act Agent} {Δ Γ : ActionType Act}
    (hΔ : Δ ∈ M.availInstr w α φ) (hΓ : Γ ∈ M.availInstr w α φ) :
    M.betterInstr w α φ Δ Γ ∨ M.betterInstr w α φ Γ Δ :=
  (le_total (M.successRatio w α φ Γ) (M.successRatio w α φ Δ)).imp
    (fun h ↦ (M.betterInstr_iff w α φ Δ Γ).mpr ⟨hΔ, hΓ, h⟩)
    (fun h ↦ (M.betterInstr_iff w α φ Γ Δ).mpr ⟨hΓ, hΔ, h⟩)

/-- Strict betterness $\Delta^{\alpha} \succ^{w}_{\phi} \Gamma^{\alpha}$ defined as
$\Delta^{\alpha} \succeq^{w}_{\phi} \Gamma^{\alpha}$ and
$\neg (\Gamma^{\alpha} \succeq^{w}_{\phi} \Delta^{\alpha})$. -/
def QuasiModel.strictBetterInstr (M : QuasiModel Act Agent W) (w : W) (α : Agent)
    (φ : Formula Act Agent) (Δ Γ : ActionType Act) : Prop :=
  M.betterInstr w α φ Δ Γ ∧ ¬ M.betterInstr w α φ Γ Δ

/-- Unfolding equation for `QuasiModel.strictBetterInstr`. -/
theorem QuasiModel.strictBetterInstr_def (M : QuasiModel Act Agent W) (w : W) (α : Agent)
    (φ : Formula Act Agent) (Δ Γ : ActionType Act) :
    M.strictBetterInstr w α φ Δ Γ = (M.betterInstr w α φ Δ Γ ∧ ¬ M.betterInstr w α φ Γ Δ) :=
  QuasiModel.strictBetterInstr.eq_1 M w α φ Δ Γ

/-- Strict betterness holds iff both actions are available $\phi$-instruments and $\Delta$ has a
strictly higher success ratio than $\Gamma$. -/
@[simp] theorem QuasiModel.strictBetterInstr_iff (M : QuasiModel Act Agent W) (w : W) (α : Agent)
    (φ : Formula Act Agent) (Δ Γ : ActionType Act) :
    M.strictBetterInstr w α φ Δ Γ ↔ Δ ∈ M.availInstr w α φ ∧ Γ ∈ M.availInstr w α φ ∧
      M.successRatio w α φ Γ < M.successRatio w α φ Δ := by
  rw [strictBetterInstr_def, betterInstr_iff, betterInstr_iff]
  exact ⟨fun ⟨⟨hΔ, hΓ, hle⟩, hnot⟩ ↦ ⟨hΔ, hΓ, lt_of_le_not_ge hle fun hge ↦ hnot ⟨hΓ, hΔ, hge⟩⟩,
    fun ⟨hΔ, hΓ, hlt⟩ ↦ ⟨⟨hΔ, hΓ, hlt.le⟩, fun ⟨_, _, hge⟩ ↦ not_le_of_gt hlt hge⟩⟩

/-- Strict comparison of a proper $\phi$-instrument $\Delta$ against a finite list of available
$\phi$-instruments $\Gamma_1, \dots, \Gamma_n$. -/
def QuasiModel.betterInstrList (M : QuasiModel Act Agent W) (w : W) (α : Agent)
    (φ : Formula Act Agent) (Δ : ActionType Act) (Γs : List (ActionType Act)) : Prop :=
  Δ ∈ M.availInstr w α φ ∧ ∀ Γ ∈ Γs, M.strictBetterInstr w α φ Δ Γ

/-- Unfolding equation for `QuasiModel.betterInstrList`. -/
theorem QuasiModel.betterInstrList_def (M : QuasiModel Act Agent W) (w : W) (α : Agent)
    (φ : Formula Act Agent) (Δ : ActionType Act) (Γs : List (ActionType Act)) :
    M.betterInstrList w α φ Δ Γs =
      (Δ ∈ M.availInstr w α φ ∧ ∀ Γ ∈ Γs, M.strictBetterInstr w α φ Δ Γ) :=
  QuasiModel.betterInstrList.eq_1 M w α φ Δ Γs

/-- Characterization of multi-alternative proper instrument comparison
`QuasiModel.betterInstrList`. -/
@[simp] theorem QuasiModel.betterInstrList_iff (M : QuasiModel Act Agent W) (w : W) (α : Agent)
    (φ : Formula Act Agent) (Δ : ActionType Act) (Γs : List (ActionType Act)) :
    M.betterInstrList w α φ Δ Γs ↔
      Δ ∈ M.availInstr w α φ ∧ ∀ Γ ∈ Γs, M.strictBetterInstr w α φ Δ Γ := by
  rw [betterInstrList_def]

/-- Comparing a proper instrument against a singleton list reduces to
`QuasiModel.strictBetterInstr`. -/
theorem QuasiModel.betterInstrList_singleton (M : QuasiModel Act Agent W) (w : W)
    (α : Agent) (φ : Formula Act Agent) (Δ Γ : ActionType Act) :
    M.betterInstrList w α φ Δ [Γ] ↔ M.strictBetterInstr w α φ Δ Γ := by
  simp only [betterInstrList_iff, List.mem_singleton, forall_eq, strictBetterInstr_iff]; tauto

/-- Set of naive best $\phi$-instruments (upper bounds of $\succeq^{w}_{\phi}$ on
$\mathit{Instr}^{w}_{\alpha}(\phi)$). -/
def QuasiModel.naiveBestInstr (M : QuasiModel Act Agent W) (w : W) (α : Agent)
    (φ : Formula Act Agent) : Set (ActionType Act) :=
  {Δ | Δ ∈ M.availInstr w α φ ∧ ∀ Γ ∈ M.availInstr w α φ, M.betterInstr w α φ Δ Γ}

/-- Unfolding equation for `QuasiModel.naiveBestInstr`. -/
theorem QuasiModel.naiveBestInstr_def (M : QuasiModel Act Agent W) (w : W) (α : Agent)
    (φ : Formula Act Agent) : M.naiveBestInstr w α φ =
      {Δ | Δ ∈ M.availInstr w α φ ∧ ∀ Γ ∈ M.availInstr w α φ, M.betterInstr w α φ Δ Γ} :=
  QuasiModel.naiveBestInstr.eq_1 M w α φ

/-- Membership in `QuasiModel.naiveBestInstr` holds iff $\Delta$ is an available $\phi$-instrument
weakly better than every available $\phi$-instrument. -/
@[simp] theorem QuasiModel.mem_naiveBestInstr_iff (M : QuasiModel Act Agent W) (w : W)
    (α : Agent) (φ : Formula Act Agent) (Δ : ActionType Act) :
    Δ ∈ M.naiveBestInstr w α φ ↔
      Δ ∈ M.availInstr w α φ ∧ ∀ Γ ∈ M.availInstr w α φ, M.betterInstr w α φ Δ Γ := by
  rw [naiveBestInstr_def, Set.mem_ofPred_eq]

/-- Equivalent strict-betterness characterization of `QuasiModel.naiveBestInstr`: no available
$\phi$-instrument is strictly better than $\Delta$. -/
theorem QuasiModel.mem_naiveBestInstr_iff_not_strictBetterInstr (M : QuasiModel Act Agent W)
    (w : W) (α : Agent) (φ : Formula Act Agent) (Δ : ActionType Act) :
    Δ ∈ M.naiveBestInstr w α φ ↔
      Δ ∈ M.availInstr w α φ ∧ ∀ Θ ∈ M.availInstr w α φ, ¬ M.strictBetterInstr w α φ Θ Δ := by
  simp only [mem_naiveBestInstr_iff, betterInstr_iff, strictBetterInstr_iff]
  refine and_congr_right fun hΔ ↦ forall_congr' fun Θ ↦ imp_congr_right fun hΘ ↦ ?_
  exact ⟨fun ⟨_, _, hle⟩ ⟨_, _, hlt⟩ ↦ not_lt_of_ge hle hlt,
    fun hnot ↦ ⟨hΔ, hΘ, le_of_not_gt fun hgt ↦ hnot ⟨hΘ, hΔ, hgt⟩⟩⟩

/-- Set of naive worst $\phi$-instruments (lower bounds of $\succeq^{w}_{\phi}$ on
$\mathit{Instr}^{w}_{\alpha}(\phi)$). -/
def QuasiModel.naiveWorstInstr (M : QuasiModel Act Agent W) (w : W) (α : Agent)
    (φ : Formula Act Agent) : Set (ActionType Act) :=
  {Γ | Γ ∈ M.availInstr w α φ ∧ ∀ Δ ∈ M.availInstr w α φ, M.betterInstr w α φ Δ Γ}

/-- Unfolding equation for `QuasiModel.naiveWorstInstr`. -/
theorem QuasiModel.naiveWorstInstr_def (M : QuasiModel Act Agent W) (w : W) (α : Agent)
    (φ : Formula Act Agent) : M.naiveWorstInstr w α φ =
      {Γ | Γ ∈ M.availInstr w α φ ∧ ∀ Δ ∈ M.availInstr w α φ, M.betterInstr w α φ Δ Γ} :=
  QuasiModel.naiveWorstInstr.eq_1 M w α φ

/-- Membership in `QuasiModel.naiveWorstInstr` holds iff $\Gamma$ is an available
$\phi$-instrument and every available $\phi$-instrument is weakly better than $\Gamma$. -/
@[simp] theorem QuasiModel.mem_naiveWorstInstr_iff (M : QuasiModel Act Agent W) (w : W)
    (α : Agent) (φ : Formula Act Agent) (Γ : ActionType Act) :
    Γ ∈ M.naiveWorstInstr w α φ ↔
      Γ ∈ M.availInstr w α φ ∧ ∀ Δ ∈ M.availInstr w α φ, M.betterInstr w α φ Δ Γ := by
  rw [naiveWorstInstr_def, Set.mem_ofPred_eq]

/-- Equivalent strict-betterness characterization of `QuasiModel.naiveWorstInstr`: $\Gamma$ is
strictly better than no available $\phi$-instrument. -/
theorem QuasiModel.mem_naiveWorstInstr_iff_not_strictBetterInstr (M : QuasiModel Act Agent W)
    (w : W) (α : Agent) (φ : Formula Act Agent) (Γ : ActionType Act) :
    Γ ∈ M.naiveWorstInstr w α φ ↔
      Γ ∈ M.availInstr w α φ ∧ ∀ Θ ∈ M.availInstr w α φ, ¬ M.strictBetterInstr w α φ Γ Θ := by
  simp only [mem_naiveWorstInstr_iff, betterInstr_iff, strictBetterInstr_iff]
  refine and_congr_right fun hΓ ↦ forall_congr' fun Θ ↦ imp_congr_right fun hΘ ↦ ?_
  exact ⟨fun ⟨_, _, hle⟩ ⟨_, _, hlt⟩ ↦ not_lt_of_ge hle hlt,
    fun hnot ↦ ⟨hΘ, hΓ, le_of_not_gt fun hgt ↦ hnot ⟨hΓ, hΘ, hgt⟩⟩⟩

private theorem exists_max_and_min_successRatio_on [Finite Act] {M : QuasiModel Act Agent W}
    (hM : M.IsTLAEModel) (w : W) (α : Agent) (φ : Formula Act Agent)
    {S : Set (ActionType Act)} (hne : S.Nonempty) :
    (∃ Δ ∈ S, ∀ Γ ∈ S, M.successRatio w α φ Γ ≤ M.successRatio w α φ Δ) ∧
      (∃ Γ ∈ S, ∀ Δ ∈ S, M.successRatio w α φ Γ ≤ M.successRatio w α φ Δ) := by
  have hfin : (M.successRatio w α φ '' S).Finite := hM.image_successRatio_finite w α φ S
  have hne_fin : hfin.toFinset.Nonempty := hfin.toFinset_nonempty.mpr (hne.image _)
  obtain ⟨Δ, hΔ, hmax⟩ := hfin.mem_toFinset.mp (Finset.max'_mem hfin.toFinset hne_fin)
  obtain ⟨Γ, hΓ, hmin⟩ := hfin.mem_toFinset.mp (Finset.min'_mem hfin.toFinset hne_fin)
  refine ⟨⟨Δ, hΔ, fun Θ hΘ ↦ ?_⟩, ⟨Γ, hΓ, fun Θ hΘ ↦ ?_⟩⟩
  · rw [hmax]; exact Finset.le_max' hfin.toFinset _ (hfin.mem_toFinset.mpr ⟨Θ, hΘ, rfl⟩)
  · rw [hmin]; exact Finset.min'_le hfin.toFinset _ (hfin.mem_toFinset.mpr ⟨Θ, hΘ, rfl⟩)

/-- Over finitely many atomic actions, any nonempty set of available instruments in an
$\mathcal{L}_{\mathsf{TLAE}}$-model admits both a naive best and a naive worst instrument. -/
theorem QuasiModel.IsTLAEModel.exists_naiveBestInstr_and_naiveWorstInstr [Finite Act]
    {M : QuasiModel Act Agent W} (hM : M.IsTLAEModel) {w : W} {α : Agent}
    {φ : Formula Act Agent} (hne : (M.availInstr w α φ).Nonempty) :
    (M.naiveBestInstr w α φ).Nonempty ∧ (M.naiveWorstInstr w α φ).Nonempty := by
  obtain ⟨⟨Δ, hΔ, hmax⟩, ⟨Γ, hΓ, hmin⟩⟩ := exists_max_and_min_successRatio_on hM w α φ hne
  exact ⟨⟨Δ, (M.mem_naiveBestInstr_iff w α φ Δ).mpr
      ⟨hΔ, fun Θ hΘ ↦ (M.betterInstr_iff w α φ Δ Θ).mpr ⟨hΔ, hΘ, hmax Θ hΘ⟩⟩⟩,
    ⟨Γ, (M.mem_naiveWorstInstr_iff w α φ Γ).mpr
      ⟨hΓ, fun Θ hΘ ↦ (M.betterInstr_iff w α φ Θ Γ).mpr ⟨hΘ, hΓ, hmin Θ hΘ⟩⟩⟩⟩

end NaiveBetterness

/-! ## Witness-Count Thresholds for Available, Better, Best, and Worst Instruments -/

section WitnessThresholds

variable {Act : Type u} {Agent : Type v} {W : Type w}

/-- Available $\phi$-instruments $\mathit{Instr}^{w}_{\alpha}(\phi, n)$ meeting a minimum witness
count $n$ of past achievements and failures. -/
def QuasiModel.availInstrThreshold (M : QuasiModel Act Agent W) (w : W) (α : Agent)
    (φ : Formula Act Agent) (n : ℕ) : Set (ActionType Act) :=
  {Δ | Δ ∈ M.availInstr w α φ ∧ n ≤ (M.achievSet w α φ Δ ∪ M.failSet w α φ Δ).ncard}

/-- Unfolding equation for `QuasiModel.availInstrThreshold`. -/
theorem QuasiModel.availInstrThreshold_def (M : QuasiModel Act Agent W) (w : W) (α : Agent)
    (φ : Formula Act Agent) (n : ℕ) : M.availInstrThreshold w α φ n =
      {Δ | Δ ∈ M.availInstr w α φ ∧ n ≤ (M.achievSet w α φ Δ ∪ M.failSet w α φ Δ).ncard} :=
  QuasiModel.availInstrThreshold.eq_1 M w α φ n

/-- Membership in `QuasiModel.availInstrThreshold` holds iff $\Delta$ is an available
$\phi$-instrument with at least $n$ total past witnesses. -/
@[simp] theorem QuasiModel.mem_availInstrThreshold_iff (M : QuasiModel Act Agent W) (w : W)
    (α : Agent) (φ : Formula Act Agent) (n : ℕ) (Δ : ActionType Act) :
    Δ ∈ M.availInstrThreshold w α φ n ↔
      Δ ∈ M.availInstr w α φ ∧ n ≤ (M.achievSet w α φ Δ ∪ M.failSet w α φ Δ).ncard := by
  rw [availInstrThreshold_def, Set.mem_ofPred_eq]

/-- At witness threshold $0$, `QuasiModel.availInstrThreshold` coincides with
`QuasiModel.availInstr`. -/
@[simp] theorem QuasiModel.availInstrThreshold_zero (M : QuasiModel Act Agent W) (w : W)
    (α : Agent) (φ : Formula Act Agent) : M.availInstrThreshold w α φ 0 = M.availInstr w α φ := by
  ext Δ; simp

/-- At witness threshold $1$ in an $\mathcal{L}_{\mathsf{TLAE}}$-model,
`QuasiModel.availInstrThreshold` coincides with `QuasiModel.availInstr`. -/
theorem QuasiModel.IsTLAEModel.availInstrThreshold_one {M : QuasiModel Act Agent W}
    (hM : M.IsTLAEModel) (w : W) (α : Agent) (φ : Formula Act Agent) :
    M.availInstrThreshold w α φ 1 = M.availInstr w α φ := by
  ext Δ; simp only [M.mem_availInstrThreshold_iff, and_iff_left_iff_imp]
  exact fun hΔ ↦ hM.ncard_achievSet_union_failSet_pos hΔ

/-- Every threshold-$n$ available $\phi$-instrument is an available $\phi$-instrument. -/
theorem QuasiModel.availInstrThreshold_subset_availInstr (M : QuasiModel Act Agent W) (w : W)
    (α : Agent) (φ : Formula Act Agent) (n : ℕ) :
    M.availInstrThreshold w α φ n ⊆ M.availInstr w α φ :=
  fun _ h ↦ ((M.mem_availInstrThreshold_iff w α φ n _).mp h).1

/-- Antitonicity of `QuasiModel.availInstrThreshold` in the witness-count bound. -/
theorem QuasiModel.availInstrThreshold_anti (M : QuasiModel Act Agent W) (w : W) (α : Agent)
    (φ : Formula Act Agent) {m n : ℕ} (hmn : m ≤ n) :
    M.availInstrThreshold w α φ n ⊆ M.availInstrThreshold w α φ m := fun Δ hΔ ↦
  let ⟨hav, hn⟩ := (M.mem_availInstrThreshold_iff w α φ n Δ).mp hΔ
  (M.mem_availInstrThreshold_iff w α φ m Δ).mpr ⟨hav, hmn.trans hn⟩

/-- Index-cardinality reformulation of `QuasiModel.availInstrThreshold` in an
$\mathcal{L}_{\mathsf{TLAE}}$-model. -/
theorem QuasiModel.IsTLAEModel.mem_availInstrThreshold_iff_indices {M : QuasiModel Act Agent W}
    (hM : M.IsTLAEModel) (w : W) (α : Agent) (φ : Formula Act Agent) (n : ℕ)
    (Δ : ActionType Act) : Δ ∈ M.availInstrThreshold w α φ n ↔ Δ ∈ M.availInstr w α φ ∧
      n ≤ (M.achievIndices w α φ Δ).ncard + (M.failIndices w α φ Δ).ncard := by
  rw [M.mem_availInstrThreshold_iff, hM.ncard_achievSet_union_failSet,
    M.ncard_achievSet, M.ncard_failSet]

/-- Weak betterness $\Delta^{\alpha} \succeq^{w}_{\phi, n} \Gamma^{\alpha}$ relative to witness
threshold $n$. -/
def QuasiModel.betterInstrThreshold (M : QuasiModel Act Agent W) (w : W) (α : Agent)
    (φ : Formula Act Agent) (n : ℕ) (Δ Γ : ActionType Act) : Prop :=
  Δ ∈ M.availInstrThreshold w α φ n ∧ Γ ∈ M.availInstrThreshold w α φ n ∧
    M.successRatio w α φ Γ ≤ M.successRatio w α φ Δ

/-- Unfolding equation for `QuasiModel.betterInstrThreshold`. -/
theorem QuasiModel.betterInstrThreshold_def (M : QuasiModel Act Agent W) (w : W) (α : Agent)
    (φ : Formula Act Agent) (n : ℕ) (Δ Γ : ActionType Act) :
    M.betterInstrThreshold w α φ n Δ Γ =
      (Δ ∈ M.availInstrThreshold w α φ n ∧ Γ ∈ M.availInstrThreshold w α φ n ∧
        M.successRatio w α φ Γ ≤ M.successRatio w α φ Δ) :=
  QuasiModel.betterInstrThreshold.eq_1 M w α φ n Δ Γ

/-- Characterization of weak threshold betterness `QuasiModel.betterInstrThreshold`. -/
@[simp] theorem QuasiModel.betterInstrThreshold_iff (M : QuasiModel Act Agent W) (w : W)
    (α : Agent) (φ : Formula Act Agent) (n : ℕ) (Δ Γ : ActionType Act) :
    M.betterInstrThreshold w α φ n Δ Γ ↔
      Δ ∈ M.availInstrThreshold w α φ n ∧ Γ ∈ M.availInstrThreshold w α φ n ∧
        M.successRatio w α φ Γ ≤ M.successRatio w α φ Δ := by rw [betterInstrThreshold_def]

/-- At witness threshold $0$, `QuasiModel.betterInstrThreshold` reduces to
`QuasiModel.betterInstr`. -/
theorem QuasiModel.betterInstrThreshold_zero (M : QuasiModel Act Agent W) (w : W)
    (α : Agent) (φ : Formula Act Agent) (Δ Γ : ActionType Act) :
    M.betterInstrThreshold w α φ 0 Δ Γ ↔ M.betterInstr w α φ Δ Γ := by simp

/-- Strict betterness relative to witness threshold $n$. -/
def QuasiModel.strictBetterInstrThreshold (M : QuasiModel Act Agent W) (w : W) (α : Agent)
    (φ : Formula Act Agent) (n : ℕ) (Δ Γ : ActionType Act) : Prop :=
  M.betterInstrThreshold w α φ n Δ Γ ∧ ¬ M.betterInstrThreshold w α φ n Γ Δ

/-- Unfolding equation for `QuasiModel.strictBetterInstrThreshold`. -/
theorem QuasiModel.strictBetterInstrThreshold_def (M : QuasiModel Act Agent W) (w : W)
    (α : Agent) (φ : Formula Act Agent) (n : ℕ) (Δ Γ : ActionType Act) :
    M.strictBetterInstrThreshold w α φ n Δ Γ =
      (M.betterInstrThreshold w α φ n Δ Γ ∧ ¬ M.betterInstrThreshold w α φ n Γ Δ) :=
  QuasiModel.strictBetterInstrThreshold.eq_1 M w α φ n Δ Γ

/-- Strict threshold betterness holds iff both actions meet threshold $n$ and $\Delta$ has a
strictly higher success ratio than $\Gamma$. -/
@[simp] theorem QuasiModel.strictBetterInstrThreshold_iff (M : QuasiModel Act Agent W) (w : W)
    (α : Agent) (φ : Formula Act Agent) (n : ℕ) (Δ Γ : ActionType Act) :
    M.strictBetterInstrThreshold w α φ n Δ Γ ↔
      Δ ∈ M.availInstrThreshold w α φ n ∧ Γ ∈ M.availInstrThreshold w α φ n ∧
        M.successRatio w α φ Γ < M.successRatio w α φ Δ := by
  rw [strictBetterInstrThreshold_def, betterInstrThreshold_iff, betterInstrThreshold_iff]
  exact ⟨fun ⟨⟨hΔ, hΓ, hle⟩, hnot⟩ ↦ ⟨hΔ, hΓ, lt_of_le_not_ge hle fun hge ↦ hnot ⟨hΓ, hΔ, hge⟩⟩,
    fun ⟨hΔ, hΓ, hlt⟩ ↦ ⟨⟨hΔ, hΓ, hlt.le⟩, fun ⟨_, _, hge⟩ ↦ not_le_of_gt hlt hge⟩⟩

/-- Set $\mathit{Best}^{w}_{\alpha}(\phi, n)$ of best $\phi$-instruments relative to witness
threshold $n$. -/
def QuasiModel.bestInstr (M : QuasiModel Act Agent W) (w : W) (α : Agent)
    (φ : Formula Act Agent) (n : ℕ) : Set (ActionType Act) :=
  {Δ | Δ ∈ M.availInstrThreshold w α φ n ∧
    ∀ Γ ∈ M.availInstrThreshold w α φ n, M.betterInstrThreshold w α φ n Δ Γ}

/-- Unfolding equation for `QuasiModel.bestInstr`. -/
theorem QuasiModel.bestInstr_def (M : QuasiModel Act Agent W) (w : W) (α : Agent)
    (φ : Formula Act Agent) (n : ℕ) :
    M.bestInstr w α φ n = {Δ | Δ ∈ M.availInstrThreshold w α φ n ∧
      ∀ Γ ∈ M.availInstrThreshold w α φ n, M.betterInstrThreshold w α φ n Δ Γ} :=
  QuasiModel.bestInstr.eq_1 M w α φ n

/-- Membership in `QuasiModel.bestInstr` holds iff $\Delta$ meets threshold $n$ and is weakly
better than every threshold-$n$ available $\phi$-instrument. -/
@[simp] theorem QuasiModel.mem_bestInstr_iff (M : QuasiModel Act Agent W) (w : W) (α : Agent)
    (φ : Formula Act Agent) (n : ℕ) (Δ : ActionType Act) :
    Δ ∈ M.bestInstr w α φ n ↔ Δ ∈ M.availInstrThreshold w α φ n ∧
      ∀ Γ ∈ M.availInstrThreshold w α φ n, M.betterInstrThreshold w α φ n Δ Γ := by
  rw [bestInstr_def, Set.mem_ofPred_eq]

/-- Set $\mathit{Worst}^{w}_{\alpha}(\phi, n)$ of worst $\phi$-instruments relative to witness
threshold $n$. -/
def QuasiModel.worstInstr (M : QuasiModel Act Agent W) (w : W) (α : Agent)
    (φ : Formula Act Agent) (n : ℕ) : Set (ActionType Act) :=
  {Δ | Δ ∈ M.availInstrThreshold w α φ n ∧
    ∀ Γ ∈ M.availInstrThreshold w α φ n, M.betterInstrThreshold w α φ n Γ Δ}

/-- Unfolding equation for `QuasiModel.worstInstr`. -/
theorem QuasiModel.worstInstr_def (M : QuasiModel Act Agent W) (w : W) (α : Agent)
    (φ : Formula Act Agent) (n : ℕ) :
    M.worstInstr w α φ n = {Δ | Δ ∈ M.availInstrThreshold w α φ n ∧
      ∀ Γ ∈ M.availInstrThreshold w α φ n, M.betterInstrThreshold w α φ n Γ Δ} :=
  QuasiModel.worstInstr.eq_1 M w α φ n

/-- Membership in `QuasiModel.worstInstr` holds iff $\Delta$ meets threshold $n$ and every
threshold-$n$ available $\phi$-instrument is weakly better than $\Delta$. -/
@[simp] theorem QuasiModel.mem_worstInstr_iff (M : QuasiModel Act Agent W) (w : W) (α : Agent)
    (φ : Formula Act Agent) (n : ℕ) (Δ : ActionType Act) :
    Δ ∈ M.worstInstr w α φ n ↔ Δ ∈ M.availInstrThreshold w α φ n ∧
      ∀ Γ ∈ M.availInstrThreshold w α φ n, M.betterInstrThreshold w α φ n Γ Δ := by
  rw [worstInstr_def, Set.mem_ofPred_eq]

/-- At witness threshold $0$, `QuasiModel.bestInstr` coincides with
`QuasiModel.naiveBestInstr`. -/
theorem QuasiModel.bestInstr_zero_eq_naiveBestInstr (M : QuasiModel Act Agent W) (w : W)
    (α : Agent) (φ : Formula Act Agent) : M.bestInstr w α φ 0 = M.naiveBestInstr w α φ := by
  ext Δ; simp

/-- At witness threshold $1$ in an $\mathcal{L}_{\mathsf{TLAE}}$-model, `QuasiModel.bestInstr`
coincides with `QuasiModel.naiveBestInstr`. -/
theorem QuasiModel.IsTLAEModel.bestInstr_one_eq_naiveBestInstr {M : QuasiModel Act Agent W}
    (hM : M.IsTLAEModel) (w : W) (α : Agent) (φ : Formula Act Agent) :
    M.bestInstr w α φ 1 = M.naiveBestInstr w α φ := by
  ext Δ; simp only [M.mem_bestInstr_iff, M.betterInstrThreshold_iff, hM.availInstrThreshold_one,
    M.mem_naiveBestInstr_iff, M.betterInstr_iff]

/-- At witness threshold $0$, `QuasiModel.worstInstr` coincides with
`QuasiModel.naiveWorstInstr`. -/
theorem QuasiModel.worstInstr_zero_eq_naiveWorstInstr (M : QuasiModel Act Agent W) (w : W)
    (α : Agent) (φ : Formula Act Agent) : M.worstInstr w α φ 0 = M.naiveWorstInstr w α φ := by
  ext Δ; simp

/-- At witness threshold $1$ in an $\mathcal{L}_{\mathsf{TLAE}}$-model, `QuasiModel.worstInstr`
coincides with `QuasiModel.naiveWorstInstr`. -/
theorem QuasiModel.IsTLAEModel.worstInstr_one_eq_naiveWorstInstr {M : QuasiModel Act Agent W}
    (hM : M.IsTLAEModel) (w : W) (α : Agent) (φ : Formula Act Agent) :
    M.worstInstr w α φ 1 = M.naiveWorstInstr w α φ := by
  ext Δ; simp only [M.mem_worstInstr_iff, M.betterInstrThreshold_iff, hM.availInstrThreshold_one,
    M.mem_naiveWorstInstr_iff, M.betterInstr_iff]

/-- Any best $\phi$-instrument at threshold $m$ that remains available at a higher threshold
$n \ge m$ stays a best $\phi$-instrument at threshold $n$. -/
theorem QuasiModel.mem_bestInstr_of_le (M : QuasiModel Act Agent W) {w : W} {α : Agent}
    {φ : Formula Act Agent} {m n : ℕ} {Δ : ActionType Act} (hmn : m ≤ n)
    (hΔn : Δ ∈ M.availInstrThreshold w α φ n) (hbest : Δ ∈ M.bestInstr w α φ m) :
    Δ ∈ M.bestInstr w α φ n := by
  rw [M.mem_bestInstr_iff] at hbest ⊢
  refine ⟨hΔn, fun Γ hΓn ↦ (M.betterInstrThreshold_iff w α φ n Δ Γ).mpr ⟨hΔn, hΓn, ?_⟩⟩
  exact ((M.betterInstrThreshold_iff w α φ m Δ Γ).mp
    (hbest.2 Γ (M.availInstrThreshold_anti w α φ hmn hΓn))).2.2

/-- Any worst $\phi$-instrument at threshold $m$ that remains available at a higher threshold
$n \ge m$ stays a worst $\phi$-instrument at threshold $n$. -/
theorem QuasiModel.mem_worstInstr_of_le (M : QuasiModel Act Agent W) {w : W} {α : Agent}
    {φ : Formula Act Agent} {m n : ℕ} {Δ : ActionType Act} (hmn : m ≤ n)
    (hΔn : Δ ∈ M.availInstrThreshold w α φ n) (hworst : Δ ∈ M.worstInstr w α φ m) :
    Δ ∈ M.worstInstr w α φ n := by
  rw [M.mem_worstInstr_iff] at hworst ⊢
  refine ⟨hΔn, fun Γ hΓn ↦ (M.betterInstrThreshold_iff w α φ n Γ Δ).mpr ⟨hΓn, hΔn, ?_⟩⟩
  exact ((M.betterInstrThreshold_iff w α φ m Γ Δ).mp
    (hworst.2 Γ (M.availInstrThreshold_anti w α φ hmn hΓn))).2.2

/-- Invariance of `QuasiModel.availInstrThreshold` under provable equivalence of action types. -/
theorem QuasiModel.IsTLAEModel.mem_availInstrThreshold_iff_of_actEquiv
    {M : QuasiModel Act Agent W} (hM : M.IsTLAEModel) (w : W) {α : Agent}
    (φ : Formula Act Agent) (n : ℕ) {Δ Γ : ActionType Act} (h : ActEquiv Agent α Δ Γ) :
    Δ ∈ M.availInstrThreshold w α φ n ↔ Γ ∈ M.availInstrThreshold w α φ n := by
  rw [hM.mem_availInstrThreshold_iff_indices, hM.mem_availInstrThreshold_iff_indices,
    hM.mem_availInstr_iff_of_actEquiv w φ h, hM.achievIndices_eq_of_actEquiv w φ h,
    hM.failIndices_eq_of_actEquiv w φ h]

/-- Congruence of `QuasiModel.betterInstrThreshold` under provable equivalence of action
types. -/
theorem QuasiModel.IsTLAEModel.betterInstrThreshold_congr_of_actEquiv
    {M : QuasiModel Act Agent W} (hM : M.IsTLAEModel) (w : W) {α : Agent}
    (φ : Formula Act Agent) (n : ℕ) {Δ₁ Δ₂ Γ₁ Γ₂ : ActionType Act}
    (hΔ : ActEquiv Agent α Δ₁ Δ₂) (hΓ : ActEquiv Agent α Γ₁ Γ₂) :
    M.betterInstrThreshold w α φ n Δ₁ Γ₁ ↔ M.betterInstrThreshold w α φ n Δ₂ Γ₂ := by
  rw [M.betterInstrThreshold_iff, M.betterInstrThreshold_iff,
    hM.mem_availInstrThreshold_iff_of_actEquiv w φ n hΔ,
    hM.mem_availInstrThreshold_iff_of_actEquiv w φ n hΓ,
    hM.successRatio_eq_of_actEquiv w φ hΔ, hM.successRatio_eq_of_actEquiv w φ hΓ]

/-- Invariance of `QuasiModel.bestInstr` under provable equivalence of action types. -/
theorem QuasiModel.IsTLAEModel.mem_bestInstr_iff_of_actEquiv {M : QuasiModel Act Agent W}
    (hM : M.IsTLAEModel) (w : W) {α : Agent} (φ : Formula Act Agent) (n : ℕ)
    {Δ Γ : ActionType Act} (h : ActEquiv Agent α Δ Γ) :
    Δ ∈ M.bestInstr w α φ n ↔ Γ ∈ M.bestInstr w α φ n := by
  rw [M.mem_bestInstr_iff, M.mem_bestInstr_iff,
    hM.mem_availInstrThreshold_iff_of_actEquiv w φ n h]
  exact and_congr_right fun _ ↦ forall_congr' fun Θ ↦ imp_congr_right fun _ ↦
    hM.betterInstrThreshold_congr_of_actEquiv w φ n h (actEquiv_refl Agent α Θ)

/-- Invariance of `QuasiModel.worstInstr` under provable equivalence of action types. -/
theorem QuasiModel.IsTLAEModel.mem_worstInstr_iff_of_actEquiv {M : QuasiModel Act Agent W}
    (hM : M.IsTLAEModel) (w : W) {α : Agent} (φ : Formula Act Agent) (n : ℕ)
    {Δ Γ : ActionType Act} (h : ActEquiv Agent α Δ Γ) :
    Δ ∈ M.worstInstr w α φ n ↔ Γ ∈ M.worstInstr w α φ n := by
  rw [M.mem_worstInstr_iff, M.mem_worstInstr_iff,
    hM.mem_availInstrThreshold_iff_of_actEquiv w φ n h]
  exact and_congr_right fun _ ↦ forall_congr' fun Θ ↦ imp_congr_right fun _ ↦
    hM.betterInstrThreshold_congr_of_actEquiv w φ n (actEquiv_refl Agent α Θ) h

/-- Over finitely many atomic actions, any nonempty set of threshold-$n$ available instruments
in an $\mathcal{L}_{\mathsf{TLAE}}$-model admits both a best and a worst instrument. -/
theorem QuasiModel.IsTLAEModel.exists_bestInstr_and_worstInstr [Finite Act]
    {M : QuasiModel Act Agent W} (hM : M.IsTLAEModel) {w : W} {α : Agent}
    {φ : Formula Act Agent} {n : ℕ} (hne : (M.availInstrThreshold w α φ n).Nonempty) :
    (M.bestInstr w α φ n).Nonempty ∧ (M.worstInstr w α φ n).Nonempty := by
  obtain ⟨⟨Δ, hΔ, hmax⟩, ⟨Γ, hΓ, hmin⟩⟩ := exists_max_and_min_successRatio_on hM w α φ hne
  exact ⟨⟨Δ, (M.mem_bestInstr_iff w α φ n Δ).mpr
      ⟨hΔ, fun Θ hΘ ↦ (M.betterInstrThreshold_iff w α φ n Δ Θ).mpr ⟨hΔ, hΘ, hmax Θ hΘ⟩⟩⟩,
    ⟨Γ, (M.mem_worstInstr_iff w α φ n Γ).mpr
      ⟨hΓ, fun Θ hΘ ↦ (M.betterInstrThreshold_iff w α φ n Θ Γ).mpr ⟨hΘ, hΓ, hmin Θ hΘ⟩⟩⟩⟩

end WitnessThresholds

/-! ## Success-Ratio and Double Thresholds for Good and Poor Instruments -/

section GoodAndPoorInstruments

variable {Act : Type u} {Agent : Type v} {W : Type w}

/-- Set $\mathit{Good}^{w}_{\alpha}(\phi, r)$ of available $\phi$-instruments whose success ratio
is at least $r$. -/
def QuasiModel.goodInstr (M : QuasiModel Act Agent W) (w : W) (α : Agent)
    (φ : Formula Act Agent) (r : ℝ) : Set (ActionType Act) :=
  {Δ | Δ ∈ M.availInstr w α φ ∧ r ≤ M.successRatio w α φ Δ}

/-- Unfolding equation for `QuasiModel.goodInstr`. -/
theorem QuasiModel.goodInstr_def (M : QuasiModel Act Agent W) (w : W) (α : Agent)
    (φ : Formula Act Agent) (r : ℝ) :
    M.goodInstr w α φ r = {Δ | Δ ∈ M.availInstr w α φ ∧ r ≤ M.successRatio w α φ Δ} :=
  QuasiModel.goodInstr.eq_1 M w α φ r

/-- Membership in `QuasiModel.goodInstr` holds iff $\Delta$ is an available $\phi$-instrument
with success ratio at least $r$. -/
@[simp] theorem QuasiModel.mem_goodInstr_iff (M : QuasiModel Act Agent W) (w : W) (α : Agent)
    (φ : Formula Act Agent) (r : ℝ) (Δ : ActionType Act) :
    Δ ∈ M.goodInstr w α φ r ↔ Δ ∈ M.availInstr w α φ ∧ r ≤ M.successRatio w α φ Δ := by
  rw [goodInstr_def, Set.mem_ofPred_eq]

/-- Antitonicity of `QuasiModel.goodInstr` in the required success-ratio threshold. -/
theorem QuasiModel.goodInstr_anti (M : QuasiModel Act Agent W) (w : W) (α : Agent)
    (φ : Formula Act Agent) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    M.goodInstr w α φ r₂ ⊆ M.goodInstr w α φ r₁ :=
  fun Δ h ↦ ⟨((M.mem_goodInstr_iff w α φ r₂ Δ).mp h).1,
    hr.trans ((M.mem_goodInstr_iff w α φ r₂ Δ).mp h).2⟩

/-- Set $\mathit{Poor}^{w}_{\alpha}(\phi, r)$ of available $\phi$-instruments whose success ratio
is at most $r$. -/
def QuasiModel.poorInstr (M : QuasiModel Act Agent W) (w : W) (α : Agent)
    (φ : Formula Act Agent) (r : ℝ) : Set (ActionType Act) :=
  {Δ | Δ ∈ M.availInstr w α φ ∧ M.successRatio w α φ Δ ≤ r}

/-- Unfolding equation for `QuasiModel.poorInstr`. -/
theorem QuasiModel.poorInstr_def (M : QuasiModel Act Agent W) (w : W) (α : Agent)
    (φ : Formula Act Agent) (r : ℝ) :
    M.poorInstr w α φ r = {Δ | Δ ∈ M.availInstr w α φ ∧ M.successRatio w α φ Δ ≤ r} :=
  QuasiModel.poorInstr.eq_1 M w α φ r

/-- Membership in `QuasiModel.poorInstr` holds iff $\Delta$ is an available $\phi$-instrument
with success ratio at most $r$. -/
@[simp] theorem QuasiModel.mem_poorInstr_iff (M : QuasiModel Act Agent W) (w : W) (α : Agent)
    (φ : Formula Act Agent) (r : ℝ) (Δ : ActionType Act) :
    Δ ∈ M.poorInstr w α φ r ↔ Δ ∈ M.availInstr w α φ ∧ M.successRatio w α φ Δ ≤ r := by
  rw [poorInstr_def, Set.mem_ofPred_eq]

/-- Monotonicity of `QuasiModel.poorInstr` in the poorness ratio bound. -/
theorem QuasiModel.poorInstr_mono (M : QuasiModel Act Agent W) (w : W) (α : Agent)
    (φ : Formula Act Agent) {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    M.poorInstr w α φ r₁ ⊆ M.poorInstr w α φ r₂ :=
  fun Δ h ↦ ⟨((M.mem_poorInstr_iff w α φ r₁ Δ).mp h).1,
    ((M.mem_poorInstr_iff w α φ r₁ Δ).mp h).2.trans hr⟩

/-- Double-threshold good instruments $\mathit{Good}^{w}_{\alpha}(\phi, r, m)$ combining success
ratio $r$ and witness threshold $m$. -/
def QuasiModel.goodInstrThreshold (M : QuasiModel Act Agent W) (w : W) (α : Agent)
    (φ : Formula Act Agent) (r : ℝ) (m : ℕ) : Set (ActionType Act) :=
  {Δ | Δ ∈ M.availInstrThreshold w α φ m ∧ r ≤ M.successRatio w α φ Δ}

/-- Unfolding equation for `QuasiModel.goodInstrThreshold`. -/
theorem QuasiModel.goodInstrThreshold_def (M : QuasiModel Act Agent W) (w : W) (α : Agent)
    (φ : Formula Act Agent) (r : ℝ) (m : ℕ) : M.goodInstrThreshold w α φ r m =
      {Δ | Δ ∈ M.availInstrThreshold w α φ m ∧ r ≤ M.successRatio w α φ Δ} :=
  QuasiModel.goodInstrThreshold.eq_1 M w α φ r m

/-- Membership in `QuasiModel.goodInstrThreshold` holds iff $\Delta$ meets witness threshold $m$
and has success ratio at least $r$. -/
@[simp] theorem QuasiModel.mem_goodInstrThreshold_iff (M : QuasiModel Act Agent W) (w : W)
    (α : Agent) (φ : Formula Act Agent) (r : ℝ) (m : ℕ) (Δ : ActionType Act) :
    Δ ∈ M.goodInstrThreshold w α φ r m ↔
      Δ ∈ M.availInstrThreshold w α φ m ∧ r ≤ M.successRatio w α φ Δ := by
  rw [goodInstrThreshold_def, Set.mem_ofPred_eq]

/-- At witness threshold $0$, `QuasiModel.goodInstrThreshold` reduces to
`QuasiModel.goodInstr`. -/
@[simp] theorem QuasiModel.goodInstrThreshold_zero_right (M : QuasiModel Act Agent W) (w : W)
    (α : Agent) (φ : Formula Act Agent) (r : ℝ) :
    M.goodInstrThreshold w α φ r 0 = M.goodInstr w α φ r := by ext Δ; simp

/-- At witness threshold $1$ in an $\mathcal{L}_{\mathsf{TLAE}}$-model,
`QuasiModel.goodInstrThreshold` reduces to `QuasiModel.goodInstr`. -/
theorem QuasiModel.IsTLAEModel.goodInstrThreshold_one_right {M : QuasiModel Act Agent W}
    (hM : M.IsTLAEModel) (w : W) (α : Agent) (φ : Formula Act Agent) (r : ℝ) :
    M.goodInstrThreshold w α φ r 1 = M.goodInstr w α φ r := by
  ext Δ; simp only [M.mem_goodInstrThreshold_iff, hM.availInstrThreshold_one, M.mem_goodInstr_iff]

/-- Double-threshold poor instruments $\mathit{Poor}^{w}_{\alpha}(\phi, r, m)$ combining poorness
ratio bound $r$ and witness threshold $m$. -/
def QuasiModel.poorInstrThreshold (M : QuasiModel Act Agent W) (w : W) (α : Agent)
    (φ : Formula Act Agent) (r : ℝ) (m : ℕ) : Set (ActionType Act) :=
  {Δ | Δ ∈ M.availInstrThreshold w α φ m ∧ M.successRatio w α φ Δ ≤ r}

/-- Unfolding equation for `QuasiModel.poorInstrThreshold`. -/
theorem QuasiModel.poorInstrThreshold_def (M : QuasiModel Act Agent W) (w : W) (α : Agent)
    (φ : Formula Act Agent) (r : ℝ) (m : ℕ) : M.poorInstrThreshold w α φ r m =
      {Δ | Δ ∈ M.availInstrThreshold w α φ m ∧ M.successRatio w α φ Δ ≤ r} :=
  QuasiModel.poorInstrThreshold.eq_1 M w α φ r m

/-- Membership in `QuasiModel.poorInstrThreshold` holds iff $\Delta$ meets witness threshold $m$
and has success ratio at most $r$. -/
@[simp] theorem QuasiModel.mem_poorInstrThreshold_iff (M : QuasiModel Act Agent W) (w : W)
    (α : Agent) (φ : Formula Act Agent) (r : ℝ) (m : ℕ) (Δ : ActionType Act) :
    Δ ∈ M.poorInstrThreshold w α φ r m ↔
      Δ ∈ M.availInstrThreshold w α φ m ∧ M.successRatio w α φ Δ ≤ r := by
  rw [poorInstrThreshold_def, Set.mem_ofPred_eq]

/-- At witness threshold $0$, `QuasiModel.poorInstrThreshold` reduces to
`QuasiModel.poorInstr`. -/
@[simp] theorem QuasiModel.poorInstrThreshold_zero_right (M : QuasiModel Act Agent W) (w : W)
    (α : Agent) (φ : Formula Act Agent) (r : ℝ) :
    M.poorInstrThreshold w α φ r 0 = M.poorInstr w α φ r := by ext Δ; simp

/-- At witness threshold $1$ in an $\mathcal{L}_{\mathsf{TLAE}}$-model,
`QuasiModel.poorInstrThreshold` reduces to `QuasiModel.poorInstr`. -/
theorem QuasiModel.IsTLAEModel.poorInstrThreshold_one_right {M : QuasiModel Act Agent W}
    (hM : M.IsTLAEModel) (w : W) (α : Agent) (φ : Formula Act Agent) (r : ℝ) :
    M.poorInstrThreshold w α φ r 1 = M.poorInstr w α φ r := by
  ext Δ; simp only [M.mem_poorInstrThreshold_iff, hM.availInstrThreshold_one, M.mem_poorInstr_iff]

/-- Good and poor instrument sets are disjoint whenever
$r_{\mathrm{poor}} < r_{\mathrm{good}}$. -/
theorem QuasiModel.disjoint_goodInstr_poorInstr_of_lt (M : QuasiModel Act Agent W) (w : W)
    (α : Agent) (φ : Formula Act Agent) {r_poor r_good : ℝ} (hlt : r_poor < r_good) :
    Disjoint (M.goodInstr w α φ r_good) (M.poorInstr w α φ r_poor) := by
  rw [Set.disjoint_left]; intro Δ hgood hpoor
  have hg := ((M.mem_goodInstr_iff w α φ r_good Δ).mp hgood).2
  have hp := ((M.mem_poorInstr_iff w α φ r_poor Δ).mp hpoor).2
  linarith

/-- An available $\phi$-instrument is neither good nor poor iff its success ratio lies strictly
between $r_{\mathrm{poor}}$ and $r_{\mathrm{good}}$. -/
theorem QuasiModel.mem_availInstr_diff_goodInstr_union_poorInstr_iff
    (M : QuasiModel Act Agent W) (w : W) (α : Agent) (φ : Formula Act Agent)
    (r_poor r_good : ℝ) (Δ : ActionType Act) :
    Δ ∈ M.availInstr w α φ \ (M.goodInstr w α φ r_good ∪ M.poorInstr w α φ r_poor) ↔
      Δ ∈ M.availInstr w α φ ∧
        r_poor < M.successRatio w α φ Δ ∧ M.successRatio w α φ Δ < r_good := by
  simp only [Set.mem_sdiff, Set.mem_union, mem_goodInstr_iff, mem_poorInstr_iff]
  refine ⟨fun ⟨hΔ, hnot⟩ ↦ ⟨hΔ, lt_of_not_ge fun hle ↦ hnot (Or.inr ⟨hΔ, hle⟩),
      lt_of_not_ge fun hge ↦ hnot (Or.inl ⟨hΔ, hge⟩)⟩,
    fun ⟨hΔ, _, _⟩ ↦ ⟨hΔ, by rintro (⟨_, _⟩ | ⟨_, _⟩) <;> linarith⟩⟩

end GoodAndPoorInstruments

end Papers.arxiv_2209_02287
