module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto De Marchi, "Proximal gradient
   methods beyond monotony", arXiv:2211.04827, https://arxiv.org/abs/2211.04827, DOI:
   https://doi.org/10.46298/jnsao-2023-10290. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_04827.Preliminaries

/-!
# Adaptive Nonmonotone Proximal Gradient Method and Descent Behavior

Defines the parameter specification, backtracking step acceptance certificate, and infinite iterate
traces of De Marchi's adaptive nonmonotone proximal gradient (`NMPG`) algorithm, and establishes the
residual stationarity bound, averaging merit inequality, sufficient decrease, and sublevel
containment.

## Main declarations

* `Papers.arxiv_2211_04827.NMPGParams`: algorithm hyperparameters (`γMin`, `γMax`, `αMin`, `αMax`,
  `βMin`, `βMax`, `pMin`).
* `Papers.arxiv_2211_04827.nmpgResidual`,
  `Papers.arxiv_2211_04827.nmpgBacktrackGamma`,
  `Papers.arxiv_2211_04827.nmpgDelta`:
  termination residual norm, backtracking stepsize schedule, and quadratic descent increment.
* `Papers.arxiv_2211_04827.NMPGBacktrackAccept`,
  `Papers.arxiv_2211_04827.NMPGTrace`:
  backtracking linesearch certificate and infinite `NMPG` iterate sequence (together with recursive
  builder `NMPGTrace.ofStepFn`).
* `Papers.arxiv_2211_04827.nmpgResidual_bound_infDist`,
  `Papers.arxiv_2211_04827.NMPGTrace.compositeObj_le_Φ`,
  `Papers.arxiv_2211_04827.NMPGTrace.descent_behavior`:
  subdifferential distance bound, merit majorization, monotonicity and lower bound of `Φ`,
  averaging sufficient decrease, and sublevel invariance inside `effDom g`.

## Source correspondence

Read against `TeX/Alg/NMPG.tex`,
`TeX/Text/Methods.tex`, and
`TeX/Text/NmConvergence.tex`:

* Algorithm `alg:NMPG`: `NMPGParams`, `nmpgBacktrackGamma`, `nmpgResidual`, `NMPGBacktrackAccept`,
  `NMPGTrace`.
* Equation `eq:boundDistanceSubdifferential`: `nmpgResidual_bound_infDist`,
  `NMPGTrace.isEpsMStationary_of_residual_le`.
* Equation `eq:phi_leq_Phi`: `NMPGTrace.compositeObj_le_Φ`.
* Lemma `thm:NMPG:descent` (`thm:descent:descent`, `thm:descent:sublevel`, `eq:SD`):
  `NMPGTrace.Φ_antitone`, `NMPGTrace.iInf_toReal_le_Φ`, `NMPGTrace.sufficient_decrease`,
  `sublevel_subset_effDom`, `NMPGTrace.mem_sublevel_and_effDom`, `NMPGTrace.descent_behavior`.

## Formalization Notes

None directly in `thm:NMPG:descent`. Note that well-definedness of arbitrary proximal evaluations
in `alg:NMPG` up to `γMax` requires `ENNReal.ofReal params.γMax < highOrderProxThreshold g 2`,
addressed in `WellDefinedness.lean` and `ErrataCounterexamples.lean`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2211_04827

/-! ### Algorithm Parameters, Residual, and Backtracking Schedule -/

/-- Parameter configuration for the adaptive nonmonotone proximal gradient (`NMPG`) algorithm:
`0 < γMin ≤ γMax`, `0 < αMin ≤ αMax < 1`, `0 < βMin ≤ βMax < 1`, and `0 < pMin ≤ 1`. -/
@[ext]
structure NMPGParams where
  /-- Minimum initial proximal stepsize. -/
  γMin : ℝ
  /-- Maximum initial proximal stepsize. -/
  γMax : ℝ
  /-- Lower bound on linesearch parameter `α_k`. -/
  αMin : ℝ
  /-- Upper bound on linesearch parameter `α_k`. -/
  αMax : ℝ
  /-- Lower bound on backtracking factor `β_k`. -/
  βMin : ℝ
  /-- Upper bound on backtracking factor `β_k`. -/
  βMax : ℝ
  /-- Lower bound on averaging weight `p_k`. -/
  pMin : ℝ
  γMin_pos : 0 < γMin
  γMin_le_γMax : γMin ≤ γMax
  αMin_pos : 0 < αMin
  αMin_le_αMax : αMin ≤ αMax
  αMax_lt_one : αMax < 1
  βMin_pos : 0 < βMin
  βMin_le_βMax : βMin ≤ βMax
  βMax_lt_one : βMax < 1
  pMin_pos : 0 < pMin
  pMin_le_one : pMin ≤ 1

namespace NMPGParams

/-- Positivity of `params.γMax`. -/
theorem γMax_pos (params : NMPGParams) : 0 < params.γMax :=
  params.γMin_pos.trans_le params.γMin_le_γMax

/-- Positivity of `params.αMax`. -/
theorem αMax_pos (params : NMPGParams) : 0 < params.αMax :=
  params.αMin_pos.trans_le params.αMin_le_αMax

/-- Strict bound `params.αMin < 1`. -/
theorem αMin_lt_one (params : NMPGParams) : params.αMin < 1 :=
  params.αMin_le_αMax.trans_lt params.αMax_lt_one

/-- Positivity of `1 - params.αMax`. -/
theorem one_sub_αMax_pos (params : NMPGParams) : 0 < 1 - params.αMax :=
  sub_pos.2 params.αMax_lt_one

/-- Positivity of `1 - params.αMin`. -/
theorem one_sub_αMin_pos (params : NMPGParams) : 0 < 1 - params.αMin :=
  sub_pos.2 params.αMin_lt_one

/-- Positivity of `params.βMax`. -/
theorem βMax_pos (params : NMPGParams) : 0 < params.βMax :=
  params.βMin_pos.trans_le params.βMin_le_βMax

/-- Strict bound `params.βMin < 1`. -/
theorem βMin_lt_one (params : NMPGParams) : params.βMin < 1 :=
  params.βMin_le_βMax.trans_lt params.βMax_lt_one

end NMPGParams

section BacktrackGamma

/-- Backtracking stepsize schedule `γ_0, β_0 γ_0, β_1 β_0 γ_0, ...`. -/
def nmpgBacktrackGamma (γ0 : ℝ) (β : ℕ → ℝ) : ℕ → ℝ
  | 0 => γ0
  | j + 1 => β j * nmpgBacktrackGamma γ0 β j

/-- Base stepsize at backtracking depth `0`. -/
@[simp, grind =]
theorem nmpgBacktrackGamma_zero (γ0 : ℝ) (β : ℕ → ℝ) :
    nmpgBacktrackGamma γ0 β 0 = γ0 := rfl

/-- Recursive stepsize shrinkage at depth `j + 1`. -/
@[simp, grind =]
theorem nmpgBacktrackGamma_succ (γ0 : ℝ) (β : ℕ → ℝ) (j : ℕ) :
    nmpgBacktrackGamma γ0 β (j + 1) = β j * nmpgBacktrackGamma γ0 β j := rfl

/-- Positivity of `nmpgBacktrackGamma` along positive `γ0` and `β`. -/
theorem nmpgBacktrackGamma_pos {γ0 : ℝ} {β : ℕ → ℝ} (hγ0 : 0 < γ0) (hβ : ∀ j, 0 < β j) (j : ℕ) :
    0 < nmpgBacktrackGamma γ0 β j := by
  induction j with
  | zero => exact hγ0
  | succ j ih => exact mul_pos (hβ j) ih

/-- Geometric upper bound `nmpgBacktrackGamma γ0 β j ≤ γ0 * b ^ j` when `∀ i, β i ≤ b`. -/
theorem nmpgBacktrackGamma_le_mul_pow {γ0 b : ℝ} {β : ℕ → ℝ} (hγ0 : 0 ≤ γ0)
    (hβ_pos : ∀ i, 0 ≤ β i) (hβ_le : ∀ i, β i ≤ b) (j : ℕ) :
    nmpgBacktrackGamma γ0 β j ≤ γ0 * b ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hnonneg : 0 ≤ nmpgBacktrackGamma γ0 β j := by
      clear ih
      induction j with
      | zero => exact hγ0
      | succ j ih2 => exact mul_nonneg (hβ_pos j) ih2
    calc nmpgBacktrackGamma γ0 β (j + 1)
        = β j * nmpgBacktrackGamma γ0 β j := rfl
      _ ≤ b * nmpgBacktrackGamma γ0 β j := mul_le_mul_of_nonneg_right (hβ_le j) hnonneg
      _ ≤ b * (γ0 * b ^ j) := mul_le_mul_of_nonneg_left ih ((hβ_pos j).trans (hβ_le j))
      _ = γ0 * b ^ (j + 1) := by ring

/-- When `γ0 ≥ 0` and `0 ≤ β i ≤ b < 1`, `nmpgBacktrackGamma γ0 β j → 0`. -/
theorem nmpgBacktrackGamma_tendsto_zero {γ0 b : ℝ} {β : ℕ → ℝ} (hγ0 : 0 ≤ γ0)
    (hβ_pos : ∀ i, 0 ≤ β i) (hβ_le : ∀ i, β i ≤ b) (hb_lt : b < 1) :
    Tendsto (nmpgBacktrackGamma γ0 β) atTop (𝓝 0) := by
  have hb_nonneg : 0 ≤ b := (hβ_pos 0).trans (hβ_le 0)
  have hlim : Tendsto (fun j : ℕ ↦ γ0 * b ^ j) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hb_nonneg hb_lt).const_mul γ0
  refine squeeze_zero (fun j ↦ ?_) (nmpgBacktrackGamma_le_mul_pow hγ0 hβ_pos hβ_le) hlim
  induction j with
  | zero => exact hγ0
  | succ j ih => exact mul_nonneg (hβ_pos j) ih

/-- Monotonicity bound `nmpgBacktrackGamma γ0 β j ≤ γ0` when `0 ≤ β i ≤ 1`. -/
theorem nmpgBacktrackGamma_le_init {γ0 : ℝ} {β : ℕ → ℝ} (hγ0 : 0 ≤ γ0)
    (hβ_pos : ∀ i, 0 ≤ β i) (hβ_le : ∀ i, β i ≤ 1) (j : ℕ) :
    nmpgBacktrackGamma γ0 β j ≤ γ0 := by
  simpa only [one_pow, mul_one] using nmpgBacktrackGamma_le_mul_pow hγ0 hβ_pos hβ_le j

end BacktrackGamma

section Delta

variable {X : Type*} [NormedAddCommGroup X]

/-- Quadratic sufficient-decrease increment `((1 - α) / (2 * γ)) * ‖xCurr - xPrev‖ ^ 2`. -/
def nmpgDelta (α γ : ℝ) (xPrev xCurr : X) : ℝ :=
  (1 - α) / (2 * γ) * ‖xCurr - xPrev‖ ^ 2

/-- Definitional unfolding of `nmpgDelta`. -/
theorem nmpgDelta_def (α γ : ℝ) (xPrev xCurr : X) :
    nmpgDelta α γ xPrev xCurr = (1 - α) / (2 * γ) * ‖xCurr - xPrev‖ ^ 2 := rfl

/-- Nonnegativity of `nmpgDelta` when `α ≤ 1` and `0 < γ`. -/
theorem nmpgDelta_nonneg {α γ : ℝ} (hα : α ≤ 1) (hγ : 0 < γ) (xPrev xCurr : X) :
    0 ≤ nmpgDelta α γ xPrev xCurr := by
  rw [nmpgDelta_def]
  have h1 : 0 ≤ 1 - α := sub_nonneg.2 hα
  positivity

/-- Lower bound `((1 - αMax) / (2 * γ)) * ‖xCurr - xPrev‖ ^ 2 ≤ nmpgDelta α γ xPrev xCurr`
for `α ≤ αMax` and `0 < γ`. -/
theorem nmpgDelta_ge_of_le {α αMax γ : ℝ} (hα : α ≤ αMax) (hγ : 0 < γ) (xPrev xCurr : X) :
    (1 - αMax) / (2 * γ) * ‖xCurr - xPrev‖ ^ 2 ≤ nmpgDelta α γ xPrev xCurr := by
  rw [nmpgDelta_def]
  have h1 : 1 - αMax ≤ 1 - α := by linarith
  have hdiv : (1 - αMax) / (2 * γ) ≤ (1 - α) / (2 * γ) :=
    div_le_div_of_nonneg_right h1 (by positivity)
  exact mul_le_mul_of_nonneg_right hdiv (sq_nonneg _)

/-- Upper bound `nmpgDelta α γ xPrev xCurr ≤ ((1 - αMin) / (2 * γ)) * ‖xCurr - xPrev‖ ^ 2`
for `αMin ≤ α` and `0 < γ`. -/
theorem nmpgDelta_le_of_ge {α αMin γ : ℝ} (hα : αMin ≤ α) (hγ : 0 < γ) (xPrev xCurr : X) :
    nmpgDelta α γ xPrev xCurr ≤ (1 - αMin) / (2 * γ) * ‖xCurr - xPrev‖ ^ 2 := by
  rw [nmpgDelta_def]
  have h1 : 1 - α ≤ 1 - αMin := by linarith
  have hdiv : (1 - α) / (2 * γ) ≤ (1 - αMin) / (2 * γ) :=
    div_le_div_of_nonneg_right h1 (by positivity)
  exact mul_le_mul_of_nonneg_right hdiv (sq_nonneg _)

end Delta

section Helpers

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- Proximal-gradient stopping residual
`‖(1 / γ) • (xCurr - xPrev) - gradient f xCurr + gradient f xPrev‖`. -/
def nmpgResidual (f : X → ℝ) (xPrev : X) (γ : ℝ) (xCurr : X) : ℝ :=
  ‖(1 / γ) • (xCurr - xPrev) - gradient f xCurr + gradient f xPrev‖

/-- Definitional unfolding of `nmpgResidual`. -/
theorem nmpgResidual_def (f : X → ℝ) (xPrev : X) (γ : ℝ) (xCurr : X) :
    nmpgResidual f xPrev γ xCurr =
      ‖(1 / γ) • (xCurr - xPrev) - gradient f xCurr + gradient f xPrev‖ := rfl

/-- Nonnegativity of `nmpgResidual`. -/
theorem nmpgResidual_nonneg (f : X → ℝ) (xPrev : X) (γ : ℝ) (xCurr : X) :
    0 ≤ nmpgResidual f xPrev γ xCurr := norm_nonneg _

/-- Sign-reversed norm equivalence for `nmpgResidual`. -/
theorem nmpgResidual_eq_norm_neg (f : X → ℝ) (xPrev : X) (γ : ℝ) (xCurr : X) :
    nmpgResidual f xPrev γ xCurr =
      ‖(1 / γ) • (xPrev - xCurr) - gradient f xPrev + gradient f xCurr‖ := by
  rw [nmpgResidual_def, ← norm_neg]
  congr 1
  rw [smul_sub, smul_sub]
  abel

/-- Subdifferential distance bound for any proximal-gradient step: if `0 < γ`, `f` is
differentiable at `xCurr`, and `xCurr ∈ highOrderProxOp g 2 γ (xPrev - γ • gradient f xPrev)`,
then `dist 0 (innerLimitingSubdiff (erealCompositeObj f g) xCurr) ≤ nmpgResidual f xPrev γ xCurr`
and `innerLimitingSubdiff` is nonempty. -/
theorem nmpgResidual_bound_infDist {f : X → ℝ} {g : X → EReal} {γ : ℝ}
    (hγ : 0 < γ) {xPrev xCurr : X} (hf_diff : DifferentiableAt ℝ f xCurr)
    (hxCurr : xCurr ∈ VariationalAnalysis.highOrderProxOp g 2 γ (xPrev - γ • gradient f xPrev)) :
    (VariationalAnalysis.innerLimitingSubdiff (TauCeti.erealCompositeObj f g) xCurr).Nonempty ∧
      Metric.infDist (0 : X)
        (VariationalAnalysis.innerLimitingSubdiff (TauCeti.erealCompositeObj f g) xCurr) ≤
          nmpgResidual f xPrev γ xCurr := by
  have hst := isEpsMStationary_of_mem_proxOp hγ hf_diff hxCurr
    (le_refl (nmpgResidual f xPrev γ xCurr))
  exact hst

end Helpers

/-! ### Backtracking Certificate and Infinite `NMPG` Traces -/

/-- Single accepted outer iteration of `alg:NMPG` transitioning from `(xPrev, ΦPrev)`: records the
initial stepsize `γ0 ∈ [γMin, γMax]`, linesearch tolerances `αTrial`, shrinkage factors `βTrial`,
trial proximal points `xTrial` up to acceptance depth `backtrackCount`, strict failure of the
nonmonotone acceptance check at all depths `< backtrackCount`, acceptance at `backtrackCount`, and
averaging weight `p ∈ [pMin, 1]`. -/
@[ext]
structure NMPGBacktrackAccept {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] (params : NMPGParams) (f : X → ℝ) (g : X → EReal) (xPrev : X)
    (ΦPrev : ℝ) where
  /-- Number of backtracking reductions before acceptance (`0` if accepted immediately). -/
  backtrackCount : ℕ
  /-- Initial trial stepsize chosen in `[params.γMin, params.γMax]`. -/
  γ0 : ℝ
  γ0_ge : params.γMin ≤ γ0
  γ0_le : γ0 ≤ params.γMax
  /-- Trial acceptance parameters `α_{k,j} ∈ [params.αMin, params.αMax]`. -/
  αTrial : ℕ → ℝ
  αTrial_ge : ∀ j, params.αMin ≤ αTrial j
  αTrial_le : ∀ j, αTrial j ≤ params.αMax
  /-- Trial backtracking factors `β_{k,j} ∈ [params.βMin, params.βMax]`. -/
  βTrial : ℕ → ℝ
  βTrial_ge : ∀ j, params.βMin ≤ βTrial j
  βTrial_le : ∀ j, βTrial j ≤ params.βMax
  /-- Proximal trial iterates `x_{k,j} ∈ prox_{γ_{k,j} g}(xPrev - γ_{k,j} ∇f(xPrev))`. -/
  xTrial : ℕ → X
  xTrial_mem : ∀ j ≤ backtrackCount,
    xTrial j ∈ VariationalAnalysis.highOrderProxOp g 2 (nmpgBacktrackGamma γ0 βTrial j)
      (xPrev - nmpgBacktrackGamma γ0 βTrial j • gradient f xPrev)
  /-- Line-search failure at every depth strictly preceding acceptance. -/
  ls_rejected : ∀ j < backtrackCount,
    ΦPrev - nmpgDelta (αTrial j) (nmpgBacktrackGamma γ0 βTrial j) xPrev (xTrial j) <
      TauCeti.compositeObj f g (xTrial j)
  /-- Line-search acceptance inequality at `backtrackCount`. -/
  ls_accepted :
    TauCeti.compositeObj f g (xTrial backtrackCount) ≤
      ΦPrev - nmpgDelta (αTrial backtrackCount)
        (nmpgBacktrackGamma γ0 βTrial backtrackCount) xPrev (xTrial backtrackCount)
  /-- Nonmonotone averaging weight `p_k ∈ [params.pMin, 1]`. -/
  p : ℝ
  p_ge : params.pMin ≤ p
  p_le : p ≤ 1

namespace NMPGBacktrackAccept

section BasicProps

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
variable {params : NMPGParams} {f : X → ℝ} {g : X → EReal} {xPrev : X} {ΦPrev : ℝ}

/-- Accepted stepsize `γ_k` for step `s`. -/
def γ (s : NMPGBacktrackAccept params f g xPrev ΦPrev) : ℝ :=
  nmpgBacktrackGamma s.γ0 s.βTrial s.backtrackCount

/-- Accepted iterate `x^k` for step `s`. -/
def xNext (s : NMPGBacktrackAccept params f g xPrev ΦPrev) : X :=
  s.xTrial s.backtrackCount

/-- Accepted linesearch parameter `α_k` for step `s`. -/
def α (s : NMPGBacktrackAccept params f g xPrev ΦPrev) : ℝ :=
  s.αTrial s.backtrackCount

/-- Updated averaging merit `Φ_k = (1 - p_k) Φ_{k-1} + p_k φ(x^k)`. -/
def ΦNext (s : NMPGBacktrackAccept params f g xPrev ΦPrev) : ℝ :=
  (1 - s.p) * ΦPrev + s.p * TauCeti.compositeObj f g s.xNext

/-- Sufficient-decrease increment `δ_k = ((1 - α_k) / (2 γ_k)) ‖x^k - x^{k-1}‖²`. -/
def δ (s : NMPGBacktrackAccept params f g xPrev ΦPrev) : ℝ :=
  nmpgDelta s.α s.γ xPrev s.xNext

/-- Positivity of every trial stepsize in `s`. -/
theorem γSeq_pos (s : NMPGBacktrackAccept params f g xPrev ΦPrev) (j : ℕ) :
    0 < nmpgBacktrackGamma s.γ0 s.βTrial j :=
  nmpgBacktrackGamma_pos (params.γMin_pos.trans_le s.γ0_ge)
    (fun i ↦ params.βMin_pos.trans_le (s.βTrial_ge i)) j

/-- Positivity and upper bound `0 < s.γ ≤ params.γMax`. -/
theorem γ_pos (s : NMPGBacktrackAccept params f g xPrev ΦPrev) : 0 < s.γ :=
  s.γSeq_pos s.backtrackCount

/-- Upper bound `s.γ ≤ params.γMax`. -/
theorem γ_le_γMax (s : NMPGBacktrackAccept params f g xPrev ΦPrev) : s.γ ≤ params.γMax := by
  have h1 : s.γ ≤ s.γ0 :=
    nmpgBacktrackGamma_le_init (params.γMin_pos.trans_le s.γ0_ge).le
      (fun i ↦ (params.βMin_pos.trans_le (s.βTrial_ge i)).le)
      (fun i ↦ (s.βTrial_le i).trans params.βMax_lt_one.le) s.backtrackCount
  exact h1.trans s.γ0_le

/-- Proximal optimality inclusion of the accepted iterate `s.xNext`. -/
theorem xNext_mem (s : NMPGBacktrackAccept params f g xPrev ΦPrev) :
    s.xNext ∈ VariationalAnalysis.highOrderProxOp g 2 s.γ (xPrev - s.γ • gradient f xPrev) :=
  s.xTrial_mem s.backtrackCount le_rfl

/-- Effective-domain membership and finiteness of `g` at `s.xNext`. -/
theorem xNext_mem_effDom (s : NMPGBacktrackAccept params f g xPrev ΦPrev) :
    s.xNext ∈ effDom g ∧ g s.xNext ≠ ⊥ :=
  ⟨VariationalAnalysis.apply_ne_top_of_mem_highOrderProxOp s.xNext_mem,
   VariationalAnalysis.apply_ne_bot_of_mem_highOrderProxOp s.xNext_mem⟩

/-- Parameter bounds `params.αMin ≤ s.α ≤ params.αMax`. -/
theorem α_bounds (s : NMPGBacktrackAccept params f g xPrev ΦPrev) :
    params.αMin ≤ s.α ∧ s.α ≤ params.αMax :=
  ⟨s.αTrial_ge s.backtrackCount, s.αTrial_le s.backtrackCount⟩

/-- Nonnegativity of `s.δ`. -/
theorem δ_nonneg (s : NMPGBacktrackAccept params f g xPrev ΦPrev) : 0 ≤ s.δ :=
  nmpgDelta_nonneg (s.α_bounds.2.trans params.αMax_lt_one.le) s.γ_pos xPrev s.xNext

/-- Whenever `s.γ < params.γMin`, at least one backtracking reduction occurred. -/
theorem backtrackCount_pos_of_γ_lt (s : NMPGBacktrackAccept params f g xPrev ΦPrev)
    (hγ : s.γ < params.γMin) : 0 < s.backtrackCount := by
  by_contra h0
  have heq : s.backtrackCount = 0 := Nat.eq_zero_of_not_pos h0
  have hge : params.γMin ≤ s.γ := by
    simpa only [γ, heq, nmpgBacktrackGamma_zero] using s.γ0_ge
  linarith

/-- Preceding trial stepsize `γ̂` when `s.γ < params.γMin`. -/
def γHat (s : NMPGBacktrackAccept params f g xPrev ΦPrev) : ℝ :=
  nmpgBacktrackGamma s.γ0 s.βTrial (s.backtrackCount - 1)

/-- Preceding rejected trial point `x̂` when `s.γ < params.γMin`. -/
def xHat (s : NMPGBacktrackAccept params f g xPrev ΦPrev) : X :=
  s.xTrial (s.backtrackCount - 1)

/-- Preceding linesearch parameter `α̂` when `s.γ < params.γMin`. -/
def αHat (s : NMPGBacktrackAccept params f g xPrev ΦPrev) : ℝ :=
  s.αTrial (s.backtrackCount - 1)

/-- Preceding backtracking factor `β̂` when `s.γ < params.γMin`. -/
def βHat (s : NMPGBacktrackAccept params f g xPrev ΦPrev) : ℝ :=
  s.βTrial (s.backtrackCount - 1)

/-- Properties of the rejected predecessor `(γ̂, x̂, α̂, β̂)` whenever `0 < s.backtrackCount`:
`γ = β̂ * γ̂`, `γ / βMax ≤ γ̂ ≤ γ / βMin`, proximal optimality of `x̂`, and line-search failure
`ΦPrev - nmpgDelta α̂ γ̂ xPrev x̂ < φ(x̂)`. -/
theorem predecessor_spec (s : NMPGBacktrackAccept params f g xPrev ΦPrev)
    (hm : 0 < s.backtrackCount) :
    0 < s.γHat ∧
    s.γ = s.βHat * s.γHat ∧
    s.γ / params.βMax ≤ s.γHat ∧
    s.γHat ≤ s.γ / params.βMin ∧
    params.αMin ≤ s.αHat ∧ s.αHat ≤ params.αMax ∧
    params.βMin ≤ s.βHat ∧ s.βHat ≤ params.βMax ∧
    s.xHat ∈ VariationalAnalysis.highOrderProxOp g 2 s.γHat (xPrev - s.γHat • gradient f xPrev) ∧
    ΦPrev - nmpgDelta s.αHat s.γHat xPrev s.xHat < TauCeti.compositeObj f g s.xHat := by
  have hpred_lt : s.backtrackCount - 1 < s.backtrackCount := Nat.sub_lt hm one_pos
  have hγ_eq : s.γ = s.βHat * s.γHat := by
    change nmpgBacktrackGamma s.γ0 s.βTrial s.backtrackCount =
      s.βTrial (s.backtrackCount - 1) * nmpgBacktrackGamma s.γ0 s.βTrial (s.backtrackCount - 1)
    conv_lhs => rw [← Nat.sub_add_cancel hm, nmpgBacktrackGamma_succ]
  have hγHat_pos : 0 < s.γHat := s.γSeq_pos (s.backtrackCount - 1)
  have hβMin_le : params.βMin ≤ s.βHat := s.βTrial_ge (s.backtrackCount - 1)
  have hβMax_ge : s.βHat ≤ params.βMax := s.βTrial_le (s.backtrackCount - 1)
  have hlow : s.γ / params.βMax ≤ s.γHat := by
    rw [div_le_iff₀ params.βMax_pos, hγ_eq, mul_comm]
    exact mul_le_mul_of_nonneg_left hβMax_ge hγHat_pos.le
  have hhigh : s.γHat ≤ s.γ / params.βMin := by
    rw [le_div_iff₀ params.βMin_pos, hγ_eq, mul_comm s.γHat params.βMin]
    exact mul_le_mul_of_nonneg_right hβMin_le hγHat_pos.le
  exact ⟨hγHat_pos, hγ_eq, hlow, hhigh,
    s.αTrial_ge (s.backtrackCount - 1), s.αTrial_le (s.backtrackCount - 1),
    hβMin_le, hβMax_ge,
    s.xTrial_mem (s.backtrackCount - 1) hpred_lt.le,
    s.ls_rejected (s.backtrackCount - 1) hpred_lt⟩

end BasicProps

end NMPGBacktrackAccept

/-- Infinite iterate sequence `{x^k}_{k ∈ ℕ}` and averaging merit sequence `{Φ_k}_{k ∈ ℕ}`
generated by `alg:NMPG` starting from `x0 ∈ effDom g`. -/
structure NMPGTrace {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    (params : NMPGParams) (f : X → ℝ) (g : X → EReal) (x0 : X) where
  /-- Iterate sequence `{x^k}_{k ∈ ℕ}`. -/
  x : ℕ → X
  /-- Nonmonotone averaging merit sequence `{Φ_k}_{k ∈ ℕ}`. -/
  Φ : ℕ → ℝ
  /-- Accepted backtracking certificate at iteration `k + 1`. -/
  step : ∀ k : ℕ, NMPGBacktrackAccept params f g (x k) (Φ k)
  x0_mem : x0 ∈ effDom g
  x_zero : x 0 = x0
  Φ_zero : Φ 0 = TauCeti.compositeObj f g x0
  x_succ : ∀ k : ℕ, x (k + 1) = (step k).xNext
  Φ_succ : ∀ k : ℕ, Φ (k + 1) = (step k).ΦNext

namespace NMPGTrace

section RecursiveBuilder

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- Builds an `NMPGTrace` from any valid step-acceptance rule `nextStep`. -/
def ofStepFn {params : NMPGParams} {f : X → ℝ} {g : X → EReal}
    {x0 : X} (hx0 : x0 ∈ effDom g)
    (nextStep : ∀ xPrev : X, ∀ ΦPrev : ℝ, NMPGBacktrackAccept params f g xPrev ΦPrev) :
    NMPGTrace params f g x0 :=
  let build : ℕ → Σ p : X × ℝ, NMPGBacktrackAccept params f g p.1 p.2 :=
    Nat.rec
      ⟨(x0, TauCeti.compositeObj f g x0), nextStep x0 (TauCeti.compositeObj f g x0)⟩
      (fun _ cur ↦ ⟨(cur.2.xNext, cur.2.ΦNext), nextStep cur.2.xNext cur.2.ΦNext⟩)
  { x := fun k ↦ (build k).1.1
    Φ := fun k ↦ (build k).1.2
    step := fun k ↦ (build k).2
    x0_mem := hx0
    x_zero := rfl
    Φ_zero := rfl
    x_succ := fun _ ↦ rfl
    Φ_succ := fun _ ↦ rfl }

end RecursiveBuilder

section ConvergencePrelims

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
variable {params : NMPGParams} {f : X → ℝ} {g : X → EReal} {x0 : X}

/-- Accepted proximal stepsize `γ_k` (`γ_0 := params.γMin`, and `(step (k - 1)).γ` for `k ≥ 1`). -/
def γ (trace : NMPGTrace params f g x0) : ℕ → ℝ
  | 0 => params.γMin
  | k + 1 => (trace.step k).γ

/-- Accepted linesearch parameter `α_k` for `k ≥ 1` (and `params.αMin` at `k = 0`). -/
def α (trace : NMPGTrace params f g x0) : ℕ → ℝ
  | 0 => params.αMin
  | k + 1 => (trace.step k).α

/-- Averaging parameter `p_k` for `k ≥ 1` (and `params.pMin` at `k = 0`). -/
def p (trace : NMPGTrace params f g x0) : ℕ → ℝ
  | 0 => params.pMin
  | k + 1 => (trace.step k).p

/-- Sufficient-decrease increment `δ_k` for `k ≥ 1` (and `0` at `k = 0`). -/
def δ (trace : NMPGTrace params f g x0) : ℕ → ℝ
  | 0 => 0
  | k + 1 => (trace.step k).δ

/-- Every stepsize `trace.γ k` is strictly positive. -/
theorem γ_pos (trace : NMPGTrace params f g x0) (k : ℕ) : 0 < trace.γ k := by
  cases k with
  | zero => exact params.γMin_pos
  | succ k => exact (trace.step k).γ_pos

/-- Every stepsize `trace.γ k` satisfies `trace.γ k ≤ params.γMax`. -/
theorem γ_le_γMax (trace : NMPGTrace params f g x0) (k : ℕ) : trace.γ k ≤ params.γMax := by
  cases k with
  | zero => exact params.γMin_le_γMax
  | succ k => exact (trace.step k).γ_le_γMax

/-- Parameter bounds `params.αMin ≤ trace.α k ≤ params.αMax`. -/
theorem α_bounds (trace : NMPGTrace params f g x0) (k : ℕ) :
    params.αMin ≤ trace.α k ∧ trace.α k ≤ params.αMax := by
  cases k with
  | zero => exact ⟨le_rfl, params.αMin_le_αMax⟩
  | succ k => exact (trace.step k).α_bounds

/-- Parameter bounds `params.pMin ≤ trace.p k ≤ 1`. -/
theorem p_bounds (trace : NMPGTrace params f g x0) (k : ℕ) :
    params.pMin ≤ trace.p k ∧ trace.p k ≤ 1 := by
  cases k with
  | zero => exact ⟨le_rfl, params.pMin_le_one⟩
  | succ k => exact ⟨(trace.step k).p_ge, (trace.step k).p_le⟩

/-- Formula
`trace.δ (k + 1) = nmpgDelta (trace.α (k + 1)) (trace.γ (k + 1)) (trace.x k) (trace.x (k + 1))`. -/
theorem δ_succ (trace : NMPGTrace params f g x0) (k : ℕ) :
    trace.δ (k + 1) =
      nmpgDelta (trace.α (k + 1)) (trace.γ (k + 1)) (trace.x k) (trace.x (k + 1)) := by
  rw [δ, NMPGBacktrackAccept.δ, α, γ, trace.x_succ k]

/-- Nonnegativity `0 ≤ trace.δ k`. -/
theorem δ_nonneg (trace : NMPGTrace params f g x0) (k : ℕ) : 0 ≤ trace.δ k := by
  cases k with
  | zero => exact le_rfl
  | succ k => exact (trace.step k).δ_nonneg

/-- Proximal inclusion at step `k + 1`. -/
theorem x_succ_mem_proxOp (trace : NMPGTrace params f g x0) (k : ℕ) :
    trace.x (k + 1) ∈ VariationalAnalysis.highOrderProxOp g 2 (trace.γ (k + 1))
      (trace.x k - trace.γ (k + 1) • gradient f (trace.x k)) := by
  rw [trace.x_succ k, γ]
  exact (trace.step k).xNext_mem

/-- Every iterate `trace.x k` lies in `effDom g` and satisfies `g (trace.x k) ≠ ⊥`. -/
theorem x_mem_effDom (trace : NMPGTrace params f g x0)
    (hg_prop : VariationalAnalysis.IsProperPotential g) (k : ℕ) :
    trace.x k ∈ effDom g ∧ g (trace.x k) ≠ ⊥ := by
  cases k with
  | zero =>
    rw [trace.x_zero]
    exact ⟨trace.x0_mem, hg_prop.ne_bot x0⟩
  | succ k =>
    rw [trace.x_succ k]
    exact (trace.step k).xNext_mem_effDom

/-- Stationarity certification along `trace`: if `k ≥ 1`, `f` is differentiable at `trace.x k`,
and `nmpgResidual f (trace.x (k - 1)) (trace.γ k) (trace.x k) ≤ ε`, then `trace.x k` is
`ε`-M-stationary for `f + g`. -/
theorem isEpsMStationary_of_residual_le (trace : NMPGTrace params f g x0)
    {k : ℕ} (hk : 1 ≤ k) (hf_diff : DifferentiableAt ℝ f (trace.x k)) {ε : ℝ}
    (hres : nmpgResidual f (trace.x (k - 1)) (trace.γ k) (trace.x k) ≤ ε) :
    IsEpsMStationary (TauCeti.erealCompositeObj f g) (trace.x k) ε := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simpa only [Nat.add_sub_cancel] using
    isEpsMStationary_of_mem_proxOp (trace.γ_pos (m + 1)) hf_diff (trace.x_succ_mem_proxOp m) hres

/-- Merit update identity `Φ_{k+1} = (1 - p_{k+1}) Φ_k + p_{k+1} φ(x^{k+1})`. -/
theorem Φ_succ_eq (trace : NMPGTrace params f g x0) (k : ℕ) :
    trace.Φ (k + 1) =
      (1 - trace.p (k + 1)) * trace.Φ k +
        trace.p (k + 1) * TauCeti.compositeObj f g (trace.x (k + 1)) := by
  rw [trace.Φ_succ k, NMPGBacktrackAccept.ΦNext, trace.x_succ k, p]

/-- Linesearch acceptance inequality at step `k + 1`. -/
theorem compositeObj_succ_le (trace : NMPGTrace params f g x0) (k : ℕ) :
    TauCeti.compositeObj f g (trace.x (k + 1)) ≤ trace.Φ k - trace.δ (k + 1) := by
  rw [trace.x_succ k]
  exact (trace.step k).ls_accepted

/-- Exact sufficient decrease identity and merit majorization: for `k ≥ 1`,
`φ(x^k) + (1 - p_k) δ_k ≤ Φ_k ≤ Φ_{k-1} - p_k δ_k`. -/
theorem sufficient_decrease (trace : NMPGTrace params f g x0) {k : ℕ} (hk : 1 ≤ k) :
    TauCeti.compositeObj f g (trace.x k) + (1 - trace.p k) * trace.δ k ≤ trace.Φ k ∧
      trace.Φ k ≤ trace.Φ (k - 1) - trace.p k * trace.δ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [Nat.add_sub_cancel]
  have hΦ := trace.Φ_succ_eq m
  have hacc := trace.compositeObj_succ_le m
  have hp := trace.p_bounds (m + 1)
  have hp_nonneg : 0 ≤ trace.p (m + 1) := params.pMin_pos.le.trans hp.1
  have h1p_nonneg : 0 ≤ 1 - trace.p (m + 1) := sub_nonneg.2 hp.2
  refine ⟨?_, ?_⟩
  · nlinarith
  · nlinarith

/-- Majorization of the objective by the monitoring sequence: `φ(x^k) ≤ Φ_k` for all `k`. -/
theorem compositeObj_le_Φ (trace : NMPGTrace params f g x0) (k : ℕ) :
    TauCeti.compositeObj f g (trace.x k) ≤ trace.Φ k := by
  cases k with
  | zero => rw [trace.x_zero, trace.Φ_zero]
  | succ m =>
    have hsd := (trace.sufficient_decrease (Nat.succ_pos m)).1
    have h1p : 0 ≤ 1 - trace.p (m + 1) := sub_nonneg.2 (trace.p_bounds (m + 1)).2
    have hδ := trace.δ_nonneg (m + 1)
    nlinarith

/-- Monotonicity of the merit sequence `{Φ_k}` (`Antitone`). -/
theorem Φ_antitone (trace : NMPGTrace params f g x0) : Antitone trace.Φ := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  have hsd := (trace.sufficient_decrease (Nat.succ_pos k)).2
  have hp_nonneg : 0 ≤ trace.p (k + 1) := params.pMin_pos.le.trans (trace.p_bounds (k + 1)).1
  have hδ := trace.δ_nonneg (k + 1)
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at hsd
  nlinarith

/-- Uniform lower bound on `{Φ_k}` by `inf φ`. -/
theorem iInf_toReal_le_Φ (trace : NMPGTrace params f g x0)
    (hg_prop : VariationalAnalysis.IsProperPotential g)
    (hφ_inf : (⊥ : EReal) < ⨅ x : X, TauCeti.erealCompositeObj f g x) (k : ℕ) :
    (⨅ x : X, TauCeti.erealCompositeObj f g x).toReal ≤ trace.Φ k := by
  obtain ⟨hxk_dom, _⟩ := trace.x_mem_effDom hg_prop k
  have hle_ereal := iInf_ereal_toReal_le hφ_inf
    ((TauCeti.erealCompositeObj_eq_top_iff (f := f) (ψ := g)).not.2 trace.x0_mem) (trace.x k)
  rw [erealCompositeObj_eq_coe_of_mem_effDom hg_prop.ne_bot hxk_dom,
    EReal.coe_le_coe_iff] at hle_ereal
  exact hle_ereal.trans (trace.compositeObj_le_Φ k)

omit [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X] in
/-- Sublevel set `{x | φ(x) ≤ φ(x0)}` stays inside `effDom g` whenever `x0 ∈ effDom g`. -/
theorem sublevel_subset_effDom {f : X → ℝ} {g : X → EReal} {x0 : X} (hx0 : x0 ∈ effDom g) :
    {x : X | TauCeti.erealCompositeObj f g x ≤ TauCeti.erealCompositeObj f g x0} ⊆ effDom g := by
  intro x hx
  have htop0 : TauCeti.erealCompositeObj f g x0 ≠ ⊤ :=
    (TauCeti.erealCompositeObj_eq_top_iff (f := f) (ψ := g)).not.2 hx0
  exact (TauCeti.erealCompositeObj_eq_top_iff (f := f) (ψ := g)).not.1
    (ne_top_of_le_ne_top htop0 hx)

/-- Every iterate belongs to the initial sublevel set `{x | φ(x) ≤ φ(x0)} ⊆ effDom g`. -/
theorem mem_sublevel_and_effDom (trace : NMPGTrace params f g x0)
    (hg_prop : VariationalAnalysis.IsProperPotential g) (k : ℕ) :
    trace.x k ∈ effDom g ∧ g (trace.x k) ≠ ⊥ ∧
      TauCeti.compositeObj f g (trace.x k) ≤ TauCeti.compositeObj f g x0 ∧
      TauCeti.erealCompositeObj f g (trace.x k) ≤ TauCeti.erealCompositeObj f g x0 := by
  obtain ⟨hdom, hbot⟩ := trace.x_mem_effDom hg_prop k
  have hle : TauCeti.compositeObj f g (trace.x k) ≤ TauCeti.compositeObj f g x0 := by
    calc TauCeti.compositeObj f g (trace.x k)
        ≤ trace.Φ k := trace.compositeObj_le_Φ k
      _ ≤ trace.Φ 0 := trace.Φ_antitone (Nat.zero_le k)
      _ = TauCeti.compositeObj f g x0 := trace.Φ_zero
  refine ⟨hdom, hbot, hle, ?_⟩
  rw [erealCompositeObj_eq_coe_of_mem_effDom hg_prop.ne_bot hdom,
    erealCompositeObj_eq_coe_of_mem_effDom hg_prop.ne_bot trace.x0_mem,
    EReal.coe_le_coe_iff]
  exact hle

/-- Combined descent behavior statement for `NMPGTrace`: monotonicity and lower boundedness of
`{Φ_k}`, sufficient decrease, and sublevel containment inside `effDom g`. -/
theorem descent_behavior (trace : NMPGTrace params f g x0)
    (hg_prop : VariationalAnalysis.IsProperPotential g)
    (hφ_inf : (⊥ : EReal) < ⨅ x : X, TauCeti.erealCompositeObj f g x) :
    Antitone trace.Φ ∧
    (∀ k : ℕ, (⨅ x : X, TauCeti.erealCompositeObj f g x).toReal ≤ trace.Φ k) ∧
    (∀ k : ℕ, 1 ≤ k →
      TauCeti.compositeObj f g (trace.x k) + (1 - trace.p k) * trace.δ k ≤ trace.Φ k ∧
        trace.Φ k ≤ trace.Φ (k - 1) - trace.p k * trace.δ k) ∧
    (∀ k : ℕ, trace.x k ∈ effDom g ∧
      TauCeti.compositeObj f g (trace.x k) ≤ TauCeti.compositeObj f g x0) :=
  ⟨trace.Φ_antitone,
   trace.iInf_toReal_le_Φ hg_prop hφ_inf,
   fun _ hk ↦ trace.sufficient_decrease hk,
   fun k ↦ let h := trace.mem_sublevel_and_effDom hg_prop k; ⟨h.1, h.2.2.1⟩⟩

end ConvergencePrelims

end NMPGTrace

end Papers.arxiv_2211_04827
end
