module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryotaro Mitsuboshi, Kohei Hatano, Eiji
   Takimoto, "Boosting as Frank-Wolfe", arXiv:2209.10831 (v2), https://arxiv.org/abs/2209.10831.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.ConditionalGradient
public import PaperLib.Optimization.FrankWolfe.LineSearch
public import Papers.arxiv_2209_10831.FenchelDuality
public import Papers.arxiv_2209_10831.SmoothedConjugate
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Generic Frank-Wolfe Boosting Scheme and Convergence Guarantees

This module formalizes Section 4.2 (`contribution.tex:116-465`) and Appendix A.2
(`appendix/technical_lemma.tex:167-212`) of Mitsuboshi, Hatano, and Takimoto,
*Boosting as Frank-Wolfe* (`arXiv:2209.10831v2`).

## Main declarations

- `HasBoundedEntries`, `FWRule`, `SecondaryRule`, `classicStepSize`, `shortStepSize`,
  `shortStepFWRule`, `IsLineSearchFWUpdate`, `IsLPBoostSecondaryOutput`,
  `IsERLPBoostSecondaryOutput`, `activeIndices`, `optimalityGap`, and `IsBoostingTrace`:
  formal specifications of Algorithms 1–3 (`alg:our_scheme`, `alg:lpb_subroutine`, `alg:ss_rule`),
  the ERLPBoost secondary rule (`eq:erlpb_weight`), and the exact line-search variant
  (`contribution.tex:457-464`), together with `IsBoostingTrace.mem_probSimplex`.
- `stopping_criterion_softMargin` and `stopping_criterion_real_margin`: **Lemma 2**
  (`lem:stopping_criterion`, `contribution.tex:308-324`), showing that for `η = 2 ln(m / ν) / ε`,
  `ε_t ≤ ε / 2` implies `-f⋆(-A w_t) ≥ g - ε` (and `dᵀ A w_t ≥ g - ε` for all `d ∈ 𝒫^m_ν`).
- `optimalityGap_le_two`, `optimalityGap_sub_ge_universal`, `optimalityGap_le_dotProduct_basis_sub`,
  and `optimalityGap_one_le_half_eta`: universal one-step progress bounds and the initial
  gap bound `ε_1 ≤ η / 2` for all `η > 0`.
- `mlpboost_convergence_classic`, `mlpboost_convergence_shortStep`, and
  `mlpboost_convergence_lineSearch`: **Theorem 3** (`thm:mlpboost_convergence_guarantee`,
  `contribution.tex:328-464` and `appendix/technical_lemma.tex:167-212`), proving the
  `O((1 / ε^2) ln(m / ν))` iteration bound `ε_t ≤ 8 η / (t + 2)` and `-f⋆(-A w_T) ≥ g - ε` for
  classic step `2 / (t + 2)`, short-step (Algorithm 3), and exact line search, for any secondary
  algorithm `ℬ` and all `ε > 0`.
- `cerlpb_convergence_guarantee`, `erlpb_convergence_guarantee`, `erlpb_pure_convergence_guarantee`,
  and `mlpboost_lpboost_convergence_guarantee`: explicit instantiations of Theorem 3 for
  C-ERLPBoost, ERLPBoost, and LPBoost-accelerated MLPBoost (`contribution.tex:271-289, 326-327`).
-/

namespace Papers.arxiv_2209_10831

open scoped Matrix

public section

/-! ### Bounded-entry matrices and Algorithms 1–3 (`alg:our_scheme`–`alg:ss_rule`) -/

/-- Hypothesis-example payoff matrix `A ∈ [-1, +1]^{m × n}` (`preliminary.tex:12`,
`contribution.tex:132`). -/
@[expose] def HasBoundedEntries {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∀ i j, |A i j| ≤ 1

private lemma hasBoundedEntries_mem_Icc {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : HasBoundedEntries A) (i : Fin m) (j : Fin n) : A i j ∈ Set.Icc (-1 : ℝ) 1 :=
  abs_le.mp (hA i j)

/-- Primary Frank-Wolfe update rule `ℱ(A, w_t, e_{j_{t+1}}, ℰ_t, d_t)` (`contribution.tex:128`,
`contribution.tex:176-184`). -/
abbrev FWRule (m n : ℕ) :=
  Matrix (Fin m) (Fin n) ℝ → (Fin n → ℝ) → (Fin n → ℝ) → Finset (Fin n) →
    (Fin m → ℝ) → Fin n → ℝ

/-- Secondary heuristic update rule `ℬ(A, ℰ_{t+1})` (`contribution.tex:129`,
`contribution.tex:188`). -/
abbrev SecondaryRule (m n : ℕ) :=
  Matrix (Fin m) (Fin n) ℝ → Finset (Fin n) → Fin n → ℝ

/-- Classic Frank-Wolfe step size `λ_t = 2 / (t + 2)` (`preliminary.tex:232`,
`contribution.tex:335`), defined via `TauCeti.frankWolfeStepSize`. -/
@[expose] noncomputable def classicStepSize (t : ℕ) : ℝ :=
  TauCeti.frankWolfeStepSize t

theorem classicStepSize_def (t : ℕ) : classicStepSize t = TauCeti.frankWolfeStepSize t :=
  rfl

@[simp]
theorem classicStepSize_apply (t : ℕ) : classicStepSize t = 2 / ((t : ℝ) + 2) :=
  TauCeti.frankWolfeStepSize_def t

theorem classicStepSize_mem_Icc (t : ℕ) : classicStepSize t ∈ Set.Icc (0 : ℝ) 1 :=
  TauCeti.frankWolfeStepSize_mem_Icc t

/-- Short-step size `λ_t = clip_{[0, 1]} ((d_tᵀ A (e_{j+1} - w_t)) /
(η ‖A (e_{j+1} - w_t)‖_∞^2))` from Algorithm 3 (`alg:ss_rule`, `contribution.tex:238-244`). -/
@[expose] noncomputable def shortStepSize {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (η : ℝ)
    (w_t e_next : Fin n → ℝ) (d_t : Fin m → ℝ) : ℝ :=
  clipUnit
    ((d_t ⬝ᵥ A.mulVec (e_next - w_t)) / (η * linfNorm (A.mulVec (e_next - w_t)) ^ 2))

theorem shortStepSize_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (η : ℝ)
    (w_t e_next : Fin n → ℝ) (d_t : Fin m → ℝ) :
    shortStepSize A η w_t e_next d_t =
      clipUnit
        ((d_t ⬝ᵥ A.mulVec (e_next - w_t)) / (η * linfNorm (A.mulVec (e_next - w_t)) ^ 2)) :=
  rfl

theorem shortStepSize_mem_Icc {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (η : ℝ)
    (w_t e_next : Fin n → ℝ) (d_t : Fin m → ℝ) :
    shortStepSize A η w_t e_next d_t ∈ Set.Icc (0 : ℝ) 1 :=
  clipUnit_mem_Icc _

/-- Short-step FW rule from Algorithm 3 (`alg:ss_rule`, `contribution.tex:230-258`). -/
@[expose] noncomputable def shortStepFWRule {m n : ℕ} (η : ℝ) : FWRule m n :=
  fun A w_t e_next _ d_t ↦
    w_t + shortStepSize A η w_t e_next d_t • (e_next - w_t)

@[simp]
theorem shortStepFWRule_apply {m n : ℕ} (η : ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (w_t e_next : Fin n → ℝ) (J_t : Finset (Fin n)) (d_t : Fin m → ℝ) :
    shortStepFWRule η A w_t e_next J_t d_t =
      w_t + shortStepSize A η w_t e_next d_t • (e_next - w_t) :=
  rfl

/-- Exact line-search FW step (`contribution.tex:457-464`):
`w_{t+1}^{(1)} = w_t + λ_t (e_{j+1} - w_t)` where `λ_t ∈ [0, 1]` minimizes
`λ ↦ f̃⋆(-A (w_t + λ (e_{j+1} - w_t)))` over `[0, 1]`. -/
@[expose] def IsLineSearchFWUpdate {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ν η : ℝ)
    (w_t e_next w_fw : Fin n → ℝ) : Prop :=
  ∃ lam ∈ Set.Icc (0 : ℝ) 1,
    w_fw = w_t + lam • (e_next - w_t) ∧
    ∀ lam' ∈ Set.Icc (0 : ℝ) 1,
      smoothedConjReal ν η (-(A.mulVec w_fw)) ≤
        smoothedConjReal ν η (-(A.mulVec (w_t + lam' • (e_next - w_t))))

theorem isLineSearchFWUpdate_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ν η : ℝ)
    (w_t e_next w_fw : Fin n → ℝ) :
    IsLineSearchFWUpdate A ν η w_t e_next w_fw =
      (∃ lam ∈ Set.Icc (0 : ℝ) 1,
        w_fw = w_t + lam • (e_next - w_t) ∧
        ∀ lam' ∈ Set.Icc (0 : ℝ) 1,
          smoothedConjReal ν η (-(A.mulVec w_fw)) ≤
            smoothedConjReal ν η (-(A.mulVec (w_t + lam' • (e_next - w_t))))) :=
  rfl

/-- LPBoost secondary rule from Algorithm 2 (`alg:lpb_subroutine`, `contribution.tex:205-226`):
`w ∈ arg max_{w ∈ CH(ℰ_{t+1})} min_{d ∈ 𝒫^m_ν} dᵀ A w`. -/
@[expose] def IsLPBoostSecondaryOutput {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ν : ℝ)
    (J_next : Finset (Fin n)) (w_sec : Fin n → ℝ) : Prop :=
  w_sec ∈ convexHull ℝ (activeBasisSet J_next) ∧
    ∀ w ∈ convexHull ℝ (activeBasisSet J_next),
      -fenchelConj (indicatorCappedSimplex m ν) (-(A.mulVec w)) ≤
        -fenchelConj (indicatorCappedSimplex m ν) (-(A.mulVec w_sec))

theorem isLPBoostSecondaryOutput_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ν : ℝ)
    (J_next : Finset (Fin n)) (w_sec : Fin n → ℝ) :
    IsLPBoostSecondaryOutput A ν J_next w_sec =
      (w_sec ∈ convexHull ℝ (activeBasisSet J_next) ∧
        ∀ w ∈ convexHull ℝ (activeBasisSet J_next),
          -fenchelConj (indicatorCappedSimplex m ν) (-(A.mulVec w)) ≤
            -fenchelConj (indicatorCappedSimplex m ν) (-(A.mulVec w_sec))) :=
  rfl

/-- ERLPBoost secondary rule (`eq:erlpb_weight`, `contribution.tex:89-93, 271-278`):
`w ∈ arg max_{w ∈ CH(ℰ_{t+1})} -f̃⋆(-A w)`, i.e., `w ∈ CH(ℰ_{t+1})` minimizes `f̃⋆(-A w)`. -/
@[expose] def IsERLPBoostSecondaryOutput {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ν η : ℝ)
    (J_next : Finset (Fin n)) (w_sec : Fin n → ℝ) : Prop :=
  w_sec ∈ convexHull ℝ (activeBasisSet J_next) ∧
    ∀ w ∈ convexHull ℝ (activeBasisSet J_next),
      smoothedConjReal ν η (-(A.mulVec w_sec)) ≤ smoothedConjReal ν η (-(A.mulVec w))

theorem isERLPBoostSecondaryOutput_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ν η : ℝ)
    (J_next : Finset (Fin n)) (w_sec : Fin n → ℝ) :
    IsERLPBoostSecondaryOutput A ν η J_next w_sec =
      (w_sec ∈ convexHull ℝ (activeBasisSet J_next) ∧
        ∀ w ∈ convexHull ℝ (activeBasisSet J_next),
          smoothedConjReal ν η (-(A.mulVec w_sec)) ≤
            smoothedConjReal ν η (-(A.mulVec w))) :=
  rfl

/-- Active index set `J_t = {j_0, ..., j_{t-1}}` corresponding to `ℰ_t = {e_{j_1}, ..., e_{j_t}}`
(`contribution.tex:165`). -/
@[expose] def activeIndices {n : ℕ} (j : ℕ → Fin n) (t : ℕ) : Finset (Fin n) :=
  (Finset.Iio t).image j

theorem activeIndices_def {n : ℕ} (j : ℕ → Fin n) (t : ℕ) :
    activeIndices j t = (Finset.Iio t).image j :=
  rfl

/-- Optimality gap `ε_t := min_{0 ≤ τ ≤ t} (d_τᵀ A)_{j_{τ+1}} + f̃⋆(-A w_t)`
(`contribution.tex:160-164`, `contribution.tex:312-314`). -/
@[expose] noncomputable def optimalityGap {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ν η : ℝ)
    (w : ℕ → Fin n → ℝ) (d : ℕ → Fin m → ℝ) (j : ℕ → Fin n) (t : ℕ) : ℝ :=
  ((Finset.Iic t).image (fun τ ↦ (A.transpose.mulVec (d τ)) (j τ))).min'
      (Finset.image_nonempty.mpr ⟨0, Finset.mem_Iic.mpr (Nat.zero_le t)⟩) +
    smoothedConjReal ν η (-(A.mulVec (w t)))

theorem optimalityGap_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ν η : ℝ)
    (w : ℕ → Fin n → ℝ) (d : ℕ → Fin m → ℝ) (j : ℕ → Fin n) (t : ℕ) :
    optimalityGap A ν η w d j t =
      ((Finset.Iic t).image (fun τ ↦ (A.transpose.mulVec (d τ)) (j τ))).min'
          (Finset.image_nonempty.mpr ⟨0, Finset.mem_Iic.mpr (Nat.zero_le t)⟩) +
        smoothedConjReal ν η (-(A.mulVec (w t))) :=
  rfl

/-- Trace of Algorithm 1 (`alg:our_scheme`, `contribution.tex:117-203`) starting at `d_0 = (1/m) 1`
and `w_1 = e_{j_1}`, parameterized by primary FW updates `w_fw` and secondary rule `secRule`
(with valid simplex outputs). -/
@[expose] def IsBoostingTrace {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ν η : ℝ)
    (w_fw : ℕ → Fin n → ℝ) (secRule : SecondaryRule m n)
    (w : ℕ → Fin n → ℝ) (d : ℕ → Fin m → ℝ) (j : ℕ → Fin n) : Prop :=
  d 0 = uniformDist m ∧
    w 1 = stdBasis n (j 0) ∧
    (∀ t ≥ 1, d t = smoothedConjGrad ν η (-(A.mulVec (w t)))) ∧
    (∀ t ≥ 1, secRule A (activeIndices j (t + 1)) ∈ probSimplex n) ∧
    (∀ t ≥ 1,
      let w1 := w_fw t
      let w2 := secRule A (activeIndices j (t + 1))
      w (t + 1) =
        if smoothedConjReal ν η (-(A.mulVec w1)) ≤ smoothedConjReal ν η (-(A.mulVec w2))
        then w1 else w2)

theorem isBoostingTrace_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (ν η : ℝ)
    (w_fw : ℕ → Fin n → ℝ) (secRule : SecondaryRule m n)
    (w : ℕ → Fin n → ℝ) (d : ℕ → Fin m → ℝ) (j : ℕ → Fin n) :
    IsBoostingTrace A ν η w_fw secRule w d j =
      (d 0 = uniformDist m ∧
        w 1 = stdBasis n (j 0) ∧
        (∀ t ≥ 1, d t = smoothedConjGrad ν η (-(A.mulVec (w t)))) ∧
        (∀ t ≥ 1, secRule A (activeIndices j (t + 1)) ∈ probSimplex n) ∧
        (∀ t ≥ 1,
          let w1 := w_fw t
          let w2 := secRule A (activeIndices j (t + 1))
          w (t + 1) =
            if smoothedConjReal ν η (-(A.mulVec w1)) ≤ smoothedConjReal ν η (-(A.mulVec w2))
            then w1 else w2)) :=
  rfl

private lemma convexStep_mem_probSimplex {n : ℕ} {w e : Fin n → ℝ} {lam : ℝ}
    (hw : w ∈ probSimplex n) (he : e ∈ probSimplex n) (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    w + lam • (e - w) ∈ probSimplex n := by
  have heq : w + lam • (e - w) = (1 - lam) • w + lam • e := by module
  rw [heq]
  exact convex_probSimplex n hw he (sub_nonneg.mpr hlam.2) hlam.1 (sub_add_cancel 1 lam)

private lemma isBoostingTrace_mem_probSimplex_of_step {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {ν η : ℝ}
    {w_fw : ℕ → Fin n → ℝ} {secRule : SecondaryRule m n}
    {w : ℕ → Fin n → ℝ} {d : ℕ → Fin m → ℝ} {j : ℕ → Fin n}
    (htrace : IsBoostingTrace A ν η w_fw secRule w d j)
    (hw_step : ∀ t ≥ 1, w t ∈ probSimplex n → w_fw t ∈ probSimplex n) :
    ∀ t ≥ 1, w t ∈ probSimplex n := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base =>
    rw [htrace.2.1]
    exact stdBasis_mem_probSimplex n (j 0)
  | succ k hk ih =>
    have hstep := htrace.2.2.2.2 k hk
    dsimp only at hstep
    rw [hstep]
    split_ifs
    · exact hw_step k hk ih
    · exact htrace.2.2.2.1 k hk

/-- Every iterate `w t` (`t ≥ 1`) of Algorithm 1 (`IsBoostingTrace`) remains in the probability
simplex `𝒫^n` whenever all primary FW proposals `w_fw t` (`t ≥ 1`) lie in `𝒫^n`. -/
theorem IsBoostingTrace.mem_probSimplex {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {ν η : ℝ}
    {w_fw : ℕ → Fin n → ℝ} {secRule : SecondaryRule m n}
    {w : ℕ → Fin n → ℝ} {d : ℕ → Fin m → ℝ} {j : ℕ → Fin n}
    (htrace : IsBoostingTrace A ν η w_fw secRule w d j)
    (hw_fw : ∀ t ≥ 1, w_fw t ∈ probSimplex n) :
    ∀ t ≥ 1, w t ∈ probSimplex n :=
  isBoostingTrace_mem_probSimplex_of_step htrace fun t ht _ ↦ hw_fw t ht

private lemma min'_image_anti (s₁ s₂ : Finset ℕ) (hs₁ : s₁.Nonempty)
    (hsub : s₁ ⊆ s₂) (f : ℕ → ℝ) :
    (s₂.image f).min' (Finset.image_nonempty.mpr (hs₁.mono hsub)) ≤
      (s₁.image f).min' (Finset.image_nonempty.mpr hs₁) := by
  rw [Finset.le_min'_iff]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem f (hsub hx))

private lemma clipUnit_eq_max_min (x : ℝ) : clipUnit x = max 0 (min 1 x) := rfl

/-! ### Stopping criterion (`lem:stopping_criterion`, `contribution.tex:308-324`) -/

/-- **Lemma 2 (`lem:stopping_criterion`, `contribution.tex:308-324`)**:
Let `η = 2 ln(m / ν) / ε`. If the weak learner returns hypotheses with edge at least `g` on
`d_0, ..., d_t`, then `ε_t ≤ ε / 2` implies `-f⋆(-A w_t) ≥ g - ε`. -/
theorem stopping_criterion_softMargin {m n : ℕ} {ν ε g : ℝ}
    (hν_pos : 0 < ν) (hν_le : ν ≤ m) (hε : 0 < ε)
    (A : Matrix (Fin m) (Fin n) ℝ)
    (w : ℕ → Fin n → ℝ) (d : ℕ → Fin m → ℝ) (j : ℕ → Fin n) (t : ℕ)
    (hwl : ∀ τ ≤ t, g ≤ (A.transpose.mulVec (d τ)) (j τ))
    (hgap : optimalityGap A ν ((2 * Real.log ((m : ℝ) / ν)) / ε) w d j t ≤ ε / 2) :
    ((g - ε : ℝ) : EReal) ≤
      -fenchelConj (indicatorCappedSimplex m ν) (-(A.mulVec (w t))) := by
  let η : ℝ := (2 * Real.log ((m : ℝ) / ν)) / ε
  have hdiv_ge_one : 1 ≤ (m : ℝ) / ν := (one_le_div hν_pos).mpr hν_le
  have hlog_nonneg : 0 ≤ Real.log ((m : ℝ) / ν) := Real.log_nonneg hdiv_ge_one
  have hη_nonneg : 0 ≤ η := by positivity
  have hmin_ge : g ≤
      ((Finset.Iic t).image (fun τ ↦ (A.transpose.mulVec (d τ)) (j τ))).min'
        (Finset.image_nonempty.mpr ⟨0, Finset.mem_Iic.mpr (Nat.zero_le t)⟩) := by
    rw [Finset.le_min'_iff]
    intro y hy
    obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.mp hy
    exact hwl τ (Finset.mem_Iic.mp hτ)
  have h_gap_lower : g + smoothedConjReal ν η (-(A.mulVec (w t))) ≤ ε / 2 := by
    dsimp [optimalityGap] at hgap
    linarith
  have h_ent_bound : ∀ d' : Fin m → ℝ,
      indicatorCappedSimplex m ν d' ≤ regularizedSimplexObj m ν η d' ∧
        regularizedSimplexObj m ν η d' ≤
          indicatorCappedSimplex m ν d' + ((ε / 2 : ℝ) : EReal) := by
    intro d'
    classical
    simp only [indicatorCappedSimplex_def, regularizedSimplexObj_def]
    split_ifs with hd'
    · rw [zero_add, ← EReal.coe_zero, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
      refine ⟨mul_nonneg (one_div_nonneg.mpr hη_nonneg)
        (uniformRelEntropy_nonneg (cappedSimplex_subset_probSimplex m ν hd')), ?_⟩
      by_cases hlog0 : Real.log ((m : ℝ) / ν) = 0
      · have hη0 : η = 0 := by simp [η, hlog0]
        simp [hη0]; linarith
      · have hlog_pos : 0 < Real.log ((m : ℝ) / ν) := lt_of_le_of_ne hlog_nonneg (Ne.symm hlog0)
        have hη_pos : 0 < η := by positivity
        have hle := uniformRelEntropy_le_log_div hν_pos hd'
        calc (1 / η) * uniformRelEntropy d'
            ≤ (1 / η) * Real.log ((m : ℝ) / ν) :=
              mul_le_mul_of_nonneg_left hle (one_div_nonneg.mpr hη_pos.le)
          _ = ε / 2 := by
              dsimp [η]
              field_simp [hlog_pos.ne', hε.ne']
    · simp
  have h_conj := (fenchelConj_sub_le_and_le_of_le_add h_ent_bound (-(A.mulVec (w t)))).1
  have h_smoothed_le : fenchelConj (regularizedSimplexObj m ν η) (-(A.mulVec (w t))) ≤
      ((smoothedConjReal ν η (-(A.mulVec (w t))) : ℝ) : EReal) := by
    by_cases hlog0 : Real.log ((m : ℝ) / ν) = 0
    · have hη0 : η = 0 := by simp [η, hlog0]
      have h_eq_ind : regularizedSimplexObj m ν η = indicatorCappedSimplex m ν := by
        ext x
        classical
        simp [regularizedSimplexObj_def, indicatorCappedSimplex_def, hη0]
      rw [h_eq_ind, fenchelConj_apply]
      refine iSup_le fun d' ↦ ?_
      classical
      simp only [indicatorCappedSimplex_def]
      split_ifs with hd'
      · rw [sub_zero, EReal.coe_le_coe_iff]
        have h_real_eq : smoothedConjReal ν η (-(A.mulVec (w t))) =
            uniformDist m ⬝ᵥ (-(A.mulVec (w t))) := by
          change (if h : 0 < ν ∧ ν ≤ m ∧ 0 < η then _ else uniformDist m) ⬝ᵥ _ -
            (1 / η) * _ = _
          simp [hη0]
        rw [h_real_eq]
        have h_uniq : d' = uniformDist m := by
          have hm_pos : (0 : ℝ) < m := lt_of_lt_of_le hν_pos hν_le
          have hdiv1 : (m : ℝ) / ν = 1 :=
            le_antisymm (by
              have hlog_le : Real.log ((m : ℝ) / ν) ≤ 0 := hlog0.le
              have : (m : ℝ) / ν ≤ 1 := by
                by_contra hgt
                push Not at hgt
                linarith [Real.log_pos hgt]
              exact this) hdiv_ge_one
          have hν_eq_m : ν = m := ((div_eq_one_iff_eq hν_pos.ne').mp hdiv1).symm
          ext i
          have hi_le : d' i ≤ 1 / (m : ℝ) := by
            have := (hd'.1 i).2
            rwa [hν_eq_m] at this
          have h_sum_eq : ∑ r : Fin m, (1 / (m : ℝ) - d' r) = 0 := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, mul_one_div_cancel hm_pos.ne', hd'.2, sub_self]
          have h_term0 : 1 / (m : ℝ) - d' i = 0 :=
            Finset.sum_eq_zero_iff_of_nonneg (fun r _ ↦ by
              have := (hd'.1 r).2; rw [hν_eq_m] at this; linarith) |>.mp h_sum_eq i
              (Finset.mem_univ i)
          rw [uniformDist_def]
          dsimp
          linarith
        rw [h_uniq]
      · rw [EReal.sub_top]; exact bot_le
    · have hlog_pos : 0 < Real.log ((m : ℝ) / ν) := lt_of_le_of_ne hlog_nonneg (Ne.symm hlog0)
      have hη_pos : 0 < η := by positivity
      rw [fenchelConj_regularizedSimplexObj_eq hν_pos hν_le hη_pos]
  have h_conj_le : fenchelConj (indicatorCappedSimplex m ν) (-(A.mulVec (w t))) ≤
      ((smoothedConjReal ν η (-(A.mulVec (w t))) + ε / 2 : ℝ) : EReal) := by
    have h1 := h_conj.trans h_smoothed_le
    rw [EReal.coe_add]
    exact (EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot _))
      (Or.inl (EReal.coe_ne_top _))).mp h1
  rw [← neg_neg (((g - ε : ℝ) : EReal)), EReal.neg_le_neg_iff]
  refine h_conj_le.trans ?_
  rw [← EReal.coe_neg, EReal.coe_le_coe_iff]
  linarith

/-- Real-valued corollary of Lemma 2 (`eq:boosting_goal`): `g - ε ≤ d'ᵀ A w_t` for every
`d' ∈ 𝒫^m_ν`. -/
theorem stopping_criterion_real_margin {m n : ℕ} {ν ε g : ℝ}
    (hν_pos : 0 < ν) (hν_le : ν ≤ m) (hε : 0 < ε)
    (A : Matrix (Fin m) (Fin n) ℝ)
    (w : ℕ → Fin n → ℝ) (d : ℕ → Fin m → ℝ) (j : ℕ → Fin n) (t : ℕ)
    (hwl : ∀ τ ≤ t, g ≤ (A.transpose.mulVec (d τ)) (j τ))
    (hgap : optimalityGap A ν ((2 * Real.log ((m : ℝ) / ν)) / ε) w d j t ≤ ε / 2)
    {d' : Fin m → ℝ} (hd' : d' ∈ cappedSimplex m ν) :
    g - ε ≤ d' ⬝ᵥ (A.mulVec (w t)) := by
  have h := stopping_criterion_softMargin hν_pos hν_le hε A w d j t hwl hgap
  rw [neg_fenchelConj_indicatorCappedSimplex] at h
  have hle := h.trans (iInf₂_le d' hd')
  exact EReal.coe_le_coe_iff.mp hle

/-! ### Universal one-step progress and Theorem 3 (`thm:mlpboost_convergence_guarantee`) -/

/-- Upper bound `(Aᵀ d_t)_{j_{next}} + f̃⋆(-A w_t) ≤ 2` for bounded-entry matrices
`A ∈ [-1, 1]^{m×n}`, `d_t ∈ 𝒫^m_ν`, and `w_t ∈ 𝒫^n` (`appendix/technical_lemma.tex:176-183`). -/
theorem optimalityGap_le_two {m n : ℕ} {ν η : ℝ}
    (hν_pos : 0 < ν) (hν_le : ν ≤ m) (hη : 0 < η)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : HasBoundedEntries A)
    {d_t : Fin m → ℝ} (hd_t : d_t ∈ cappedSimplex m ν)
    {w_t : Fin n → ℝ} (hw_t : w_t ∈ probSimplex n)
    (j_next : Fin n) :
    (A.transpose.mulVec d_t) j_next + smoothedConjReal ν η (-(A.mulVec w_t)) ≤ 2 := by
  have hd_prob := cappedSimplex_subset_probSimplex m ν hd_t
  have h_edge_le : (A.transpose.mulVec d_t) j_next ≤ 1 := by
    simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct]
    calc ∑ i : Fin m, A i j_next * d_t i
        ≤ ∑ i : Fin m, 1 * d_t i :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_right (abs_le.mp (hA i j_next)).2 (hd_prob.1 i)
      _ = ∑ i : Fin m, d_t i := by simp
      _ = 1 := hd_prob.2
  have h_conj_le : smoothedConjReal ν η (-(A.mulVec w_t)) ≤ 1 := by
    let dStar := smoothedConjGrad ν η (-(A.mulVec w_t))
    have hdStar_prob := cappedSimplex_subset_probSimplex m ν
      (smoothedConjGrad_mem_cappedSimplex hν_pos hν_le hη (-(A.mulVec w_t)))
    have h_ent := uniformRelEntropy_nonneg hdStar_prob
    have h_dot : dStar ⬝ᵥ (-(A.mulVec w_t)) ≤ 1 := by
      rw [dotProduct_neg, ← transpose_mulVec_dotProduct_eq]
      have h_linf : linfNorm (A.transpose.mulVec dStar) ≤ 1 := by
        rw [linfNorm_le_iff zero_le_one]
        intro j
        simp only [Matrix.mulVec, Matrix.transpose_apply, dotProduct]
        calc |∑ i : Fin m, A i j * dStar i|
            ≤ ∑ i : Fin m, |A i j * dStar i| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ i : Fin m, |A i j| * dStar i := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [abs_mul, abs_of_nonneg (hdStar_prob.1 i)]
          _ ≤ ∑ i : Fin m, 1 * dStar i :=
              Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hA i j) (hdStar_prob.1 i)
          _ = 1 := by simp only [one_mul]; exact hdStar_prob.2
      have habs := abs_dotProduct_le_l1Norm_mul_linfNorm w_t (A.transpose.mulVec dStar)
      rw [dotProduct_comm, l1Norm_eq_one_of_mem_probSimplex hw_t, one_mul] at habs
      linarith [(abs_le.mp habs).1]
    change dStar ⬝ᵥ (-(A.mulVec w_t)) - (1 / η) * uniformRelEntropy dStar ≤ 1
    have : 0 ≤ (1 / η) * uniformRelEntropy dStar :=
      mul_nonneg (one_div_nonneg.mpr hη.le) h_ent
    linarith
  linarith

/-- Universal one-step progress bound (`contribution.tex:345-393` & `430-445`):
If `w_{t+1}` improves on `w_fw = w_t + lam • (e_dir - w_t)` with `lam ∈ [0, 1]`, `w_t, e_dir ∈ 𝒫^n`,
`d_t = ∇f̃⋆(-A w_t)`, and `d_t ⬝ᵥ A (e_dir - w_t) ≥ ε_t`, then
`ε_t - ε_{t+1} ≥ lam * (d_t ⬝ᵥ A (e_dir - w_t)) - (η / 2) * lam^2 * ‖A (e_dir - w_t)‖_∞^2
≥ lam * ε_t - 2 η lam^2`. -/
theorem optimalityGap_sub_ge_universal {m n : ℕ} {ν η : ℝ}
    (hν_pos : 0 < ν) (hν_le : ν ≤ m) (hη : 0 < η)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : HasBoundedEntries A)
    (w : ℕ → Fin n → ℝ) (d : ℕ → Fin m → ℝ) (j : ℕ → Fin n) (t : ℕ)
    (hd_t : d t = smoothedConjGrad ν η (-(A.mulVec (w t))))
    {w_fw e_dir : Fin n → ℝ} {lam : ℝ}
    (hw_t : w t ∈ probSimplex n) (he_dir : e_dir ∈ probSimplex n)
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1)
    (hw_fw : w_fw = w t + lam • (e_dir - w t))
    (hw_succ : smoothedConjReal ν η (-(A.mulVec (w (t + 1)))) ≤
      smoothedConjReal ν η (-(A.mulVec w_fw)))
    (hdir : optimalityGap A ν η w d j t ≤ d t ⬝ᵥ A.mulVec (e_dir - w t)) :
    optimalityGap A ν η w d j t - optimalityGap A ν η w d j (t + 1) ≥
      lam * (d t ⬝ᵥ A.mulVec (e_dir - w t)) -
        (η / 2) * lam ^ 2 * linfNorm (A.mulVec (e_dir - w t)) ^ 2 ∧
    optimalityGap A ν η w d j (t + 1) ≤
      (1 - lam) * optimalityGap A ν η w d j t + 2 * η * lam ^ 2 := by
  have hmin_anti := min'_image_anti (Finset.Iic t) (Finset.Iic (t + 1))
    ⟨0, Finset.mem_Iic.mpr (Nat.zero_le t)⟩ (Finset.Iic_subset_Iic.mpr (Nat.le_succ t))
    (fun τ ↦ (A.transpose.mulVec (d τ)) (j τ))
  have hgap_diff_ge :
      optimalityGap A ν η w d j t - optimalityGap A ν η w d j (t + 1) ≥
        smoothedConjReal ν η (-(A.mulVec (w t))) - smoothedConjReal ν η (-(A.mulVec w_fw)) := by
    dsimp [optimalityGap]
    linarith
  let θ_t := -(A.mulVec (w t))
  let θ_fw := -(A.mulVec w_fw)
  have h_smooth := (smoothedConjReal_isSmoothWithGradOn_linf m hν_pos hν_le hη).2.2
    θ_t (Set.mem_univ θ_t) θ_fw (Set.mem_univ θ_fw)
  have h_theta_diff : θ_fw - θ_t = -(lam • A.mulVec (e_dir - w t)) := by
    dsimp [θ_fw, θ_t]
    rw [hw_fw, Matrix.mulVec_add, Matrix.mulVec_smul]
    ext i
    simp [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
  have h_dot_eq : (θ_fw - θ_t) ⬝ᵥ smoothedConjGrad ν η θ_t =
      -(lam * (d t ⬝ᵥ A.mulVec (e_dir - w t))) := by
    rw [h_theta_diff, ← hd_t, neg_dotProduct, smul_dotProduct, dotProduct_comm, smul_eq_mul]
  have h_linf_eq : linfNorm (θ_fw - θ_t) = lam * linfNorm (A.mulVec (e_dir - w t)) := by
    rw [h_theta_diff, linfNorm_def, linfNorm_def, norm_neg, norm_smul, Real.norm_of_nonneg hlam.1]
  have h_quad_progress :
      optimalityGap A ν η w d j t - optimalityGap A ν η w d j (t + 1) ≥
        lam * (d t ⬝ᵥ A.mulVec (e_dir - w t)) -
          (η / 2) * lam ^ 2 * linfNorm (A.mulVec (e_dir - w t)) ^ 2 := by
    rw [h_dot_eq, h_linf_eq] at h_smooth
    have h_sq : (η / 2) * (lam * linfNorm (A.mulVec (e_dir - w t))) ^ 2 =
        (η / 2) * lam ^ 2 * linfNorm (A.mulVec (e_dir - w t)) ^ 2 := by ring
    dsimp [θ_fw, θ_t] at h_smooth
    linarith
  have h_linf_le_two : linfNorm (A.mulVec (e_dir - w t)) ≤ 2 :=
    linfNorm_mulVec_sub_le_two (hasBoundedEntries_mem_Icc hA) he_dir hw_t
  have h_linf_sq_le :
      (η / 2) * lam ^ 2 * linfNorm (A.mulVec (e_dir - w t)) ^ 2 ≤ 2 * η * lam ^ 2 := by
    have hsq : linfNorm (A.mulVec (e_dir - w t)) ^ 2 ≤ 4 := by
      have := linfNorm_nonneg (A.mulVec (e_dir - w t))
      nlinarith
    have hnonneg : 0 ≤ (η / 2) * lam ^ 2 := by positivity
    nlinarith
  have h_lam_dir : lam * optimalityGap A ν η w d j t ≤
      lam * (d t ⬝ᵥ A.mulVec (e_dir - w t)) :=
    mul_le_mul_of_nonneg_left hdir hlam.1
  refine ⟨h_quad_progress, ?_⟩
  linarith

/-- Standard edge-gap lower bound for `e_dir = stdBasis n (j t)`:
`ε_t ≤ d_t ⬝ᵥ A (e_{j_{t+1}} - w_t)` (`contribution.tex:374-390`). -/
theorem optimalityGap_le_dotProduct_basis_sub {m n : ℕ} {ν η : ℝ}
    (hν_pos : 0 < ν) (hν_le : ν ≤ m) (hη : 0 < η)
    (A : Matrix (Fin m) (Fin n) ℝ)
    (w : ℕ → Fin n → ℝ) (d : ℕ → Fin m → ℝ) (j : ℕ → Fin n) (t : ℕ)
    (hd_t : d t = smoothedConjGrad ν η (-(A.mulVec (w t)))) :
    optimalityGap A ν η w d j t ≤ d t ⬝ᵥ A.mulVec (stdBasis n (j t) - w t) := by
  have h_edge_ge :
      ((Finset.Iic t).image (fun τ ↦ (A.transpose.mulVec (d τ)) (j τ))).min'
        (Finset.image_nonempty.mpr ⟨0, Finset.mem_Iic.mpr (Nat.zero_le t)⟩) ≤
      (A.transpose.mulVec (d t)) (j t) :=
    Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_Iic.mpr le_rfl))
  have h_edge_eq : (A.transpose.mulVec (d t)) (j t) = d t ⬝ᵥ A.mulVec (stdBasis n (j t)) := by
    rw [← transpose_mulVec_dotProduct_eq, stdBasis_def]
    simp [dotProduct, Pi.single_apply]
  have h_conj_le : smoothedConjReal ν η (-(A.mulVec (w t))) ≤ -(d t ⬝ᵥ A.mulVec (w t)) := by
    rw [hd_t]
    change (smoothedConjGrad ν η (-(A.mulVec (w t)))) ⬝ᵥ (-(A.mulVec (w t))) -
      (1 / η) * uniformRelEntropy (smoothedConjGrad ν η (-(A.mulVec (w t)))) ≤ _
    rw [dotProduct_neg]
    have h_ent : 0 ≤ (1 / η) * uniformRelEntropy (smoothedConjGrad ν η (-(A.mulVec (w t)))) :=
      mul_nonneg (one_div_nonneg.mpr hη.le)
        (uniformRelEntropy_nonneg (cappedSimplex_subset_probSimplex m ν
          (smoothedConjGrad_mem_cappedSimplex hν_pos hν_le hη _)))
    linarith
  have h_sub : d t ⬝ᵥ A.mulVec (stdBasis n (j t) - w t) =
      d t ⬝ᵥ A.mulVec (stdBasis n (j t)) - d t ⬝ᵥ A.mulVec (w t) := by
    rw [Matrix.mulVec_sub, dotProduct_sub]
  dsimp [optimalityGap]
  linarith

/-- Initial optimality gap bound at `t = 1`: `ε_1 ≤ η / 2` (and hence `≤ 8 η / 3`) for **every**
`η > 0`, by `η`-smoothness of `f̃⋆` at `0` (`f̃⋆(0) = 0`, `∇f̃⋆(0) = (1/m) 1`) and
`‖A e_{j_1}‖_∞ ≤ 1`. -/
theorem optimalityGap_one_le_half_eta {m n : ℕ} {ν η : ℝ}
    (hν_pos : 0 < ν) (hν_le : ν ≤ m) (hη : 0 < η)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : HasBoundedEntries A)
    (w : ℕ → Fin n → ℝ) (d : ℕ → Fin m → ℝ) (j : ℕ → Fin n)
    (hd0 : d 0 = uniformDist m) (hw1 : w 1 = stdBasis n (j 0)) :
    optimalityGap A ν η w d j 1 ≤ η / 2 := by
  have hmin_le :
      ((Finset.Iic 1).image (fun τ ↦ (A.transpose.mulVec (d τ)) (j τ))).min'
        (Finset.image_nonempty.mpr ⟨0, Finset.mem_Iic.mpr (Nat.zero_le 1)⟩) ≤
      (A.transpose.mulVec (d 0)) (j 0) :=
    Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_Iic.mpr (Nat.zero_le 1)))
  have h_edge_eq : (A.transpose.mulVec (d 0)) (j 0) =
      uniformDist m ⬝ᵥ A.mulVec (stdBasis n (j 0)) := by
    rw [hd0, ← transpose_mulVec_dotProduct_eq, stdBasis_def]
    simp [dotProduct, Pi.single_apply]
  let θ₁ := -(A.mulVec (stdBasis n (j 0)))
  have h_smooth := (smoothedConjReal_isSmoothWithGradOn_linf m hν_pos hν_le hη).2.2
    0 (Set.mem_univ 0) θ₁ (Set.mem_univ θ₁)
  rw [smoothedConjReal_zero hν_pos hν_le hη, smoothedConjGrad_zero hν_pos hν_le hη,
    sub_zero, zero_add] at h_smooth
  have h_dot : θ₁ ⬝ᵥ uniformDist m = -(uniformDist m ⬝ᵥ A.mulVec (stdBasis n (j 0))) := by
    dsimp [θ₁]
    rw [neg_dotProduct, dotProduct_comm]
  have h_linf_le : linfNorm θ₁ ≤ 1 := by
    dsimp [θ₁]
    rw [linfNorm_def, norm_neg, ← linfNorm_def]
    exact linfNorm_mulVec_stdBasis_le_one hA (j 0)
  have h_sq_le : linfNorm θ₁ ^ 2 ≤ 1 := by
    have hnonneg := linfNorm_nonneg θ₁
    nlinarith
  have h_quad_le : (η / 2) * linfNorm θ₁ ^ 2 ≤ η / 2 := by
    nlinarith
  have h_conj_le : smoothedConjReal ν η (-(A.mulVec (w 1))) ≤
      -(uniformDist m ⬝ᵥ A.mulVec (stdBasis n (j 0))) + η / 2 := by
    rw [hw1]
    change smoothedConjReal ν η θ₁ ≤ _
    linarith
  dsimp [optimalityGap]
  linarith

/-- Helper: monotone decrease `ε_{t+1} ≤ ε_t` and quadratic decrease
`ε_t - ε_{t+1} ≥ ε_t^2 / (8 η)` (when `0 < ε_t` and `ε_t ≤ 4 η`) whenever `w (t + 1)` has
smoothed objective no larger than the short-step iterate (`contribution.tex:430-452`). -/
private lemma quadratic_decrease_of_le_shortStep {m n : ℕ} {ν η : ℝ}
    (hν_pos : 0 < ν) (hν_le : ν ≤ m) (hη : 0 < η)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : HasBoundedEntries A)
    (w : ℕ → Fin n → ℝ) (d : ℕ → Fin m → ℝ) (j : ℕ → Fin n) (t : ℕ)
    (hd_t : d t = smoothedConjGrad ν η (-(A.mulVec (w t))))
    (hw_t : w t ∈ probSimplex n)
    (h_eps_le_4η : optimalityGap A ν η w d j t ≤ 4 * η)
    (hw_succ : smoothedConjReal ν η (-(A.mulVec (w (t + 1)))) ≤
      smoothedConjReal ν η
        (-(A.mulVec (shortStepFWRule η A (w t) (stdBasis n (j t)) (activeIndices j t) (d t))))) :
    optimalityGap A ν η w d j (t + 1) ≤ optimalityGap A ν η w d j t ∧
      (0 < optimalityGap A ν η w d j t →
        optimalityGap A ν η w d j t - optimalityGap A ν η w d j (t + 1) ≥
          optimalityGap A ν η w d j t ^ 2 / (8 * η)) := by
  let e_dir := stdBasis n (j t)
  let Δ : ℝ := d t ⬝ᵥ A.mulVec (e_dir - w t)
  let D : ℝ := linfNorm (A.mulVec (e_dir - w t))
  let lam := shortStepSize A η (w t) e_dir (d t)
  have hlam_mem : lam ∈ Set.Icc (0 : ℝ) 1 := clipUnit_mem_Icc _
  have huniv := optimalityGap_sub_ge_universal hν_pos hν_le hη hA w d j t hd_t hw_t
    (stdBasis_mem_probSimplex n (j t)) hlam_mem rfl hw_succ
    (optimalityGap_le_dotProduct_basis_sub hν_pos hν_le hη A w d j t hd_t)
  have hdir : optimalityGap A ν η w d j t ≤ Δ :=
    optimalityGap_le_dotProduct_basis_sub hν_pos hν_le hη A w d j t hd_t
  have hD_nonneg : 0 ≤ D := linfNorm_nonneg _
  have hD_le_two : D ≤ 2 :=
    linfNorm_mulVec_sub_le_two (hasBoundedEntries_mem_Icc hA)
      (stdBasis_mem_probSimplex n (j t)) hw_t
  have hD_zero_imp : D = 0 → Δ = 0 := by
    intro hD0
    have hvec0 : A.mulVec (e_dir - w t) = 0 := by
      ext i
      have hi : |A.mulVec (e_dir - w t) i| ≤ 0 := by
        rw [← hD0]; exact abs_apply_le_linfNorm _ i
      exact abs_eq_zero.mp (le_antisymm hi (abs_nonneg _))
    dsimp [Δ]; rw [hvec0, dotProduct_zero]
  have h_quad_nonneg : 0 ≤ lam * Δ - (η / 2) * lam ^ 2 * D ^ 2 := by
    by_cases hΔ_nonpos : Δ ≤ 0
    · have hquot_nonpos : Δ / (η * D ^ 2) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hΔ_nonpos (by positivity)
      have hlam0 : lam = 0 := by
        dsimp [lam, shortStepSize]
        rw [clipUnit_eq_max_min, min_eq_right (hquot_nonpos.trans zero_le_one),
          max_eq_left hquot_nonpos]
      rw [hlam0]; ring_nf; exact le_rfl
    · push Not at hΔ_nonpos
      have hD_pos : 0 < D := lt_of_le_of_ne hD_nonneg fun h0 ↦ by
        have := hD_zero_imp h0.symm; linarith
      let r : ℝ := Δ / (η * D ^ 2)
      have hr_pos : 0 < r := by dsimp [r]; positivity
      have hlam_eq : lam = min 1 r := by
        dsimp [lam, shortStepSize, r]
        rw [clipUnit_eq_max_min]
        exact max_eq_right (le_min zero_le_one hr_pos.le)
      have hlam_le_r : lam ≤ r := hlam_eq ▸ min_le_right 1 r
      have hmul : lam * (η * D ^ 2) ≤ Δ := (le_div_iff₀ (by positivity)).mp hlam_le_r
      have h_id : lam * Δ - (η / 2) * lam ^ 2 * D ^ 2 =
          lam * (Δ - (1 / 2) * (lam * (η * D ^ 2))) := by ring
      rw [h_id]
      exact mul_nonneg hlam_mem.1 (by linarith)
  have h_mono : optimalityGap A ν η w d j (t + 1) ≤ optimalityGap A ν η w d j t := by
    have h1 := huniv.1
    change optimalityGap A ν η w d j t - optimalityGap A ν η w d j (t + 1) ≥
      lam * Δ - (η / 2) * lam ^ 2 * D ^ 2 at h1
    linarith
  refine ⟨h_mono, fun heps_pos ↦ ?_⟩
  have hΔ_pos : 0 < Δ := lt_of_lt_of_le heps_pos hdir
  have hD_pos : 0 < D := lt_of_le_of_ne hD_nonneg fun h0 ↦ by
    have := hD_zero_imp h0.symm; linarith
  let r : ℝ := Δ / (η * D ^ 2)
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have hlam_eq : lam = min 1 r := by
    dsimp [lam, shortStepSize, r]
    rw [clipUnit_eq_max_min]
    exact max_eq_right (le_min zero_le_one hr_pos.le)
  have h1 := huniv.1
  change optimalityGap A ν η w d j t - optimalityGap A ν η w d j (t + 1) ≥
    lam * Δ - (η / 2) * lam ^ 2 * D ^ 2 at h1
  by_cases hr_le_one : r ≤ 1
  · have hlam_r : lam = r := hlam_eq.trans (min_eq_right hr_le_one)
    have h_exact : lam * Δ - (η / 2) * lam ^ 2 * D ^ 2 = Δ ^ 2 / (2 * η * D ^ 2) := by
      rw [hlam_r]; dsimp [r]
      field_simp [hη.ne', hD_pos.ne']
      ring
    have h_denom : 2 * η * D ^ 2 ≤ 8 * η := by
      have : D ^ 2 ≤ 4 := by nlinarith
      nlinarith
    have h_num : optimalityGap A ν η w d j t ^ 2 ≤ Δ ^ 2 := by nlinarith
    have h_quot : optimalityGap A ν η w d j t ^ 2 / (8 * η) ≤ Δ ^ 2 / (2 * η * D ^ 2) :=
      div_le_div₀ (sq_nonneg _) h_num (by positivity) h_denom
    linarith
  · push Not at hr_le_one
    have hlam_one : lam = 1 := hlam_eq.trans (min_eq_left hr_le_one.le)
    have h_lt_Δ : η * D ^ 2 < Δ := (one_lt_div (by positivity)).mp hr_le_one
    have h_half : optimalityGap A ν η w d j t / 2 ≤ lam * Δ - (η / 2) * lam ^ 2 * D ^ 2 := by
      rw [hlam_one]; linarith
    have h_sq_le : optimalityGap A ν η w d j t ^ 2 / (8 * η) ≤ optimalityGap A ν η w d j t / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

private lemma shortStep_rate_of_bound {m n : ℕ} {ν η : ℝ}
    (hν_pos : 0 < ν) (hν_le : ν ≤ m) (hη_pos : 0 < η)
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : HasBoundedEntries A)
    {w : ℕ → Fin n → ℝ} {d : ℕ → Fin m → ℝ} {j : ℕ → Fin n}
    (hd0 : d 0 = uniformDist m)
    (hw1 : w 1 = stdBasis n (j 0))
    (hd_step : ∀ t ≥ 1, d t = smoothedConjGrad ν η (-(A.mulVec (w t))))
    (hw_mem : ∀ t ≥ 1, w t ∈ probSimplex n)
    (hw_le_ss : ∀ k ≥ 1, smoothedConjReal ν η (-(A.mulVec (w (k + 1)))) ≤
      smoothedConjReal ν η
        (-(A.mulVec (shortStepFWRule η A (w k) (stdBasis n (j k)) (activeIndices j k) (d k))))) :
    ∀ t ≥ 1, optimalityGap A ν η w d j t ≤ 8 * η / ((t : ℝ) + 2) := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base =>
    have h1 := optimalityGap_one_le_half_eta hν_pos hν_le hη_pos hA w d j hd0 hw1
    norm_num
    linarith
  | succ k hk ih =>
    have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hk_ge_one : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
    let B : ℝ := 8 * η / ((k : ℝ) + 2)
    have hB_le_4η : B ≤ 4 * η := by
      dsimp [B]; rw [div_le_iff₀ (by positivity)]; nlinarith
    have h_eps_le_4η : optimalityGap A ν η w d j k ≤ 4 * η := ih.trans hB_le_4η
    obtain ⟨h_mono, h_quad⟩ := quadratic_decrease_of_le_shortStep hν_pos hν_le hη_pos
      hA w d j k (hd_step k hk) (hw_mem k hk) h_eps_le_4η (hw_le_ss k hk)
    by_cases h_nonpos : optimalityGap A ν η w d j k ≤ 0
    · have h_pos_rhs : 0 ≤ 8 * η / (((k + 1 : ℕ) : ℝ) + 2) := by positivity
      linarith
    · push Not at h_nonpos
      have hstep := h_quad h_nonpos
      have h_mono_quad : optimalityGap A ν η w d j k -
          optimalityGap A ν η w d j k ^ 2 / (8 * η) ≤ B - B ^ 2 / (8 * η) := by
        have h_diff : (B - B ^ 2 / (8 * η)) -
            (optimalityGap A ν η w d j k - optimalityGap A ν η w d j k ^ 2 / (8 * η)) =
            (B - optimalityGap A ν η w d j k) *
              (8 * η - (B + optimalityGap A ν η w d j k)) / (8 * η) := by
          field_simp [hη_pos.ne']
          ring
        have h_num_nonneg : 0 ≤ (B - optimalityGap A ν η w d j k) *
            (8 * η - (B + optimalityGap A ν η w d j k)) :=
          mul_nonneg (by linarith) (by linarith)
        have h_quot_nonneg : 0 ≤ (B - optimalityGap A ν η w d j k) *
            (8 * η - (B + optimalityGap A ν η w d j k)) / (8 * η) :=
          div_nonneg h_num_nonneg (by positivity)
        linarith
      have h_alg : B - B ^ 2 / (8 * η) ≤ 8 * η / (((k + 1 : ℕ) : ℝ) + 2) := by
        dsimp [B]; push_cast; rw [le_div_iff₀ (by positivity)]
        have h_id : (8 * η / ((k : ℝ) + 2) - (8 * η / ((k : ℝ) + 2)) ^ 2 / (8 * η)) *
            ((k : ℝ) + 1 + 2) =
            8 * η * (((k : ℝ) + 2) ^ 2 - 1) / ((k : ℝ) + 2) ^ 2 := by
          field_simp [hη_pos.ne', (show (k : ℝ) + 2 ≠ 0 by positivity)]
          ring
        rw [h_id, div_le_iff₀ (by positivity)]
        nlinarith
      linarith

private lemma iteration_bound_of_rate {m n : ℕ} {ν ε g : ℝ}
    (hν_pos : 0 < ν) (hν_le : ν ≤ m) (hε : 0 < ε)
    {A : Matrix (Fin m) (Fin n) ℝ}
    {w : ℕ → Fin n → ℝ} {d : ℕ → Fin m → ℝ} {j : ℕ → Fin n}
    (hwl : ∀ t : ℕ, g ≤ (A.transpose.mulVec (d t)) (j t))
    (h_rate : ∀ t ≥ 1,
      optimalityGap A ν ((2 * Real.log ((m : ℝ) / ν)) / ε) w d j t ≤
        8 * ((2 * Real.log ((m : ℝ) / ν)) / ε) / ((t : ℝ) + 2))
    {T : ℕ} (hT1 : 1 ≤ T)
    (hT_bound : (32 / ε ^ 2) * Real.log ((m : ℝ) / ν) - 2 ≤ (T : ℝ)) :
    ((g - ε : ℝ) : EReal) ≤
      -fenchelConj (indicatorCappedSimplex m ν) (-(A.mulVec (w T))) := by
  refine stopping_criterion_softMargin hν_pos hν_le hε A w d j T (fun τ _ ↦ hwl τ) ?_
  have h1 := h_rate T hT1
  have hT_pos : (0 : ℝ) < (T : ℝ) + 2 := by positivity
  have h2 : 8 * ((2 * Real.log ((m : ℝ) / ν)) / ε) / ((T : ℝ) + 2) ≤ ε / 2 := by
    rw [div_le_iff₀ hT_pos]
    have h_mul : (32 / ε ^ 2) * Real.log ((m : ℝ) / ν) ≤ (T : ℝ) + 2 := by linarith
    have h_mul2 := mul_le_mul_of_nonneg_left h_mul (by positivity : (0 : ℝ) ≤ ε / 2)
    have h_eq : (ε / 2) * ((32 / ε ^ 2) * Real.log ((m : ℝ) / ν)) =
        8 * ((2 * Real.log ((m : ℝ) / ν)) / ε) := by
      field_simp [hε.ne']
      ring
    linarith
  exact h1.trans h2

private lemma eta_pos_of_lt {m : ℕ} {ν ε : ℝ} (hν_pos : 0 < ν) (hν_lt : ν < m) (hε : 0 < ε) :
    0 < (2 * Real.log ((m : ℝ) / ν)) / ε := by
  have hlog_pos : 0 < Real.log ((m : ℝ) / ν) := Real.log_pos ((one_lt_div hν_pos).mpr hν_lt)
  positivity

/-- Combined convergence rate `ε_t ≤ 8 η / (t + 2)` (`t ≥ 1`) and `O((1 / ε^2) ln(m / ν))`
iteration complexity `-f⋆(-A w_T) ≥ g - ε` from Theorem 3 (`thm:mlpboost_convergence_guarantee`). -/
@[expose] noncomputable def ConvergenceGuarantee {m n : ℕ} (ν ε g : ℝ)
    (A : Matrix (Fin m) (Fin n) ℝ) (w : ℕ → Fin n → ℝ) (d : ℕ → Fin m → ℝ)
    (j : ℕ → Fin n) : Prop :=
  let η := (2 * Real.log ((m : ℝ) / ν)) / ε
  (∀ t ≥ 1, optimalityGap A ν η w d j t ≤ 8 * η / ((t : ℝ) + 2)) ∧
    ∀ (T : ℕ), 1 ≤ T → (32 / ε ^ 2) * Real.log ((m : ℝ) / ν) - 2 ≤ (T : ℝ) →
      ((g - ε : ℝ) : EReal) ≤
        -fenchelConj (indicatorCappedSimplex m ν) (-(A.mulVec (w T)))

/-- **Theorem 3 (Classic step, `contribution.tex:328-425`)**:
With classic FW step `λ_t = 2 / (t + 2)` (`TauCeti.frankWolfeStepSize t`) and `η = 2 ln(m / ν) / ε`
(`0 < ν < m`, `0 < ε`), for any secondary algorithm `ℬ`, Algorithm 1 satisfies
`ε_t ≤ 8 η / (t + 2)` for all `t ≥ 1` and achieves `-f⋆(-A w_T) ≥ g - ε` whenever `T ≥ 1` and
`(32 / ε^2) ln(m / ν) - 2 ≤ T`. -/
theorem mlpboost_convergence_classic {m n : ℕ} {ν ε g : ℝ}
    (hν_pos : 0 < ν) (hν_lt : ν < m) (hε : 0 < ε)
    (A : Matrix (Fin m) (Fin n) ℝ) (hA : HasBoundedEntries A)
    (secRule : SecondaryRule m n)
    (w : ℕ → Fin n → ℝ) (d : ℕ → Fin m → ℝ) (j : ℕ → Fin n)
    (htrace : IsBoostingTrace A ν ((2 * Real.log ((m : ℝ) / ν)) / ε)
      (fun t ↦ w t + classicStepSize t • (stdBasis n (j t) - w t)) secRule w d j)
    (hwl : ∀ t : ℕ, g ≤ (A.transpose.mulVec (d t)) (j t)) :
    ConvergenceGuarantee ν ε g A w d j := by
  dsimp only [ConvergenceGuarantee]
  set η := (2 * Real.log ((m : ℝ) / ν)) / ε
  have hη_pos : 0 < η := eta_pos_of_lt hν_pos hν_lt hε
  have hw_mem : ∀ t ≥ 1, w t ∈ probSimplex n :=
    isBoostingTrace_mem_probSimplex_of_step htrace fun t _ hwt ↦
      convexStep_mem_probSimplex hwt (stdBasis_mem_probSimplex n (j t)) (classicStepSize_mem_Icc t)
  have h_rate : ∀ t ≥ 1, optimalityGap A ν η w d j t ≤ 8 * η / ((t : ℝ) + 2) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      have h1 := optimalityGap_one_le_half_eta hν_pos hν_lt.le hη_pos hA w d j
        htrace.1 htrace.2.1
      norm_num
      linarith
    | succ k hk ih =>
      have hk_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hw_succ : smoothedConjReal ν η (-(A.mulVec (w (k + 1)))) ≤
          smoothedConjReal ν η
            (-(A.mulVec (w k + classicStepSize k • (stdBasis n (j k) - w k)))) := by
        have hstep := htrace.2.2.2.2 k hk
        dsimp only at hstep
        rw [hstep]
        split_ifs with hcmp
        · exact le_rfl
        · exact (not_le.mp hcmp).le
      have hstep := (optimalityGap_sub_ge_universal hν_pos hν_lt.le hη_pos hA w d j k
        (htrace.2.2.1 k hk) (hw_mem k hk) (stdBasis_mem_probSimplex n (j k))
        (classicStepSize_mem_Icc k) rfl hw_succ
        (optimalityGap_le_dotProduct_basis_sub hν_pos hν_lt.le hη_pos A w d j k
          (htrace.2.2.1 k hk))).2
      have h_one_sub : 0 ≤ 1 - classicStepSize k := by
        have := (classicStepSize_mem_Icc k).2; linarith
      have h1 := mul_le_mul_of_nonneg_left ih h_one_sub
      have h_alg : (1 - classicStepSize k) * (8 * η / ((k : ℝ) + 2)) +
          2 * η * classicStepSize k ^ 2 ≤ 8 * η / (((k + 1 : ℕ) : ℝ) + 2) := by
        simp only [classicStepSize_apply]
        push_cast
        rw [le_div_iff₀ (by positivity)]
        have h_id : ((1 - 2 / ((k : ℝ) + 2)) * (8 * η / ((k : ℝ) + 2)) +
            2 * η * (2 / ((k : ℝ) + 2)) ^ 2) * ((k : ℝ) + 1 + 2) =
            8 * η * (((k : ℝ) + 2) ^ 2 - 1) / ((k : ℝ) + 2) ^ 2 := by
          field_simp [hk_pos.ne']
          ring
        rw [h_id, div_le_iff₀ (by positivity)]
        nlinarith
      linarith
  exact ⟨h_rate, fun _ hT1 hT_bound ↦
    iteration_bound_of_rate hν_pos hν_lt.le hε hwl h_rate hT1 hT_bound⟩

/-- **Theorem 3 (Short-step, Algorithm 3, `contribution.tex:427-452`,
`appendix/technical_lemma.tex:167-212`)**:
With short-step FW rule (`alg:ss_rule`) and `η = 2 ln(m / ν) / ε` (`0 < ν < m`, `0 < ε`),
for any secondary algorithm `ℬ`, Algorithm 1 satisfies `ε_t ≤ 8 η / (t + 2)` for all `t ≥ 1`
and achieves `-f⋆(-A w_T) ≥ g - ε` whenever `T ≥ 1` and `(32 / ε^2) ln(m / ν) - 2 ≤ T`. -/
theorem mlpboost_convergence_shortStep {m n : ℕ} {ν ε g : ℝ}
    (hν_pos : 0 < ν) (hν_lt : ν < m) (hε : 0 < ε)
    (A : Matrix (Fin m) (Fin n) ℝ) (hA : HasBoundedEntries A)
    (secRule : SecondaryRule m n)
    (w : ℕ → Fin n → ℝ) (d : ℕ → Fin m → ℝ) (j : ℕ → Fin n)
    (htrace : IsBoostingTrace A ν ((2 * Real.log ((m : ℝ) / ν)) / ε)
      (fun t ↦ shortStepFWRule ((2 * Real.log ((m : ℝ) / ν)) / ε)
        A (w t) (stdBasis n (j t)) (activeIndices j t) (d t))
      secRule w d j)
    (hwl : ∀ t : ℕ, g ≤ (A.transpose.mulVec (d t)) (j t)) :
    ConvergenceGuarantee ν ε g A w d j := by
  dsimp only [ConvergenceGuarantee]
  set η := (2 * Real.log ((m : ℝ) / ν)) / ε
  have hη_pos : 0 < η := eta_pos_of_lt hν_pos hν_lt hε
  have hw_mem : ∀ t ≥ 1, w t ∈ probSimplex n :=
    isBoostingTrace_mem_probSimplex_of_step htrace fun t _ hwt ↦
      convexStep_mem_probSimplex hwt (stdBasis_mem_probSimplex n (j t)) (shortStepSize_mem_Icc ..)
  have h_rate := shortStep_rate_of_bound hν_pos hν_lt.le hη_pos hA htrace.1 htrace.2.1
    htrace.2.2.1 hw_mem fun k hk ↦ by
      have hstep := htrace.2.2.2.2 k hk
      dsimp only at hstep
      rw [hstep]
      split_ifs with hcmp
      · exact le_rfl
      · exact (not_le.mp hcmp).le
  exact ⟨h_rate, fun _ hT1 hT_bound ↦
    iteration_bound_of_rate hν_pos hν_lt.le hε hwl h_rate hT1 hT_bound⟩

/-- **Theorem 3 (Line-search step, `contribution.tex:457-464`)**:
With exact line search `λ_t ∈ arg min_{λ ∈ [0, 1]} f̃⋆(-A (w_t + λ (e_{j_{t+1}} - w_t)))`,
progress is at least as good as the short-step rule (`contribution.tex:463`), so the exact same
`ε_t ≤ 8 η / (t + 2)` and `O((1 / ε^2) ln(m / ν))` iteration bound holds for all `ε > 0`. -/
theorem mlpboost_convergence_lineSearch {m n : ℕ} {ν ε g : ℝ}
    (hν_pos : 0 < ν) (hν_lt : ν < m) (hε : 0 < ε)
    (A : Matrix (Fin m) (Fin n) ℝ) (hA : HasBoundedEntries A)
    (w_fw : ℕ → Fin n → ℝ) (secRule : SecondaryRule m n)
    (w : ℕ → Fin n → ℝ) (d : ℕ → Fin m → ℝ) (j : ℕ → Fin n)
    (hls : ∀ t ≥ 1, IsLineSearchFWUpdate A ν ((2 * Real.log ((m : ℝ) / ν)) / ε)
      (w t) (stdBasis n (j t)) (w_fw t))
    (htrace : IsBoostingTrace A ν ((2 * Real.log ((m : ℝ) / ν)) / ε) w_fw secRule w d j)
    (hwl : ∀ t : ℕ, g ≤ (A.transpose.mulVec (d t)) (j t)) :
    ConvergenceGuarantee ν ε g A w d j := by
  dsimp only [ConvergenceGuarantee]
  set η := (2 * Real.log ((m : ℝ) / ν)) / ε
  have hη_pos : 0 < η := eta_pos_of_lt hν_pos hν_lt hε
  have hw_mem : ∀ t ≥ 1, w t ∈ probSimplex n :=
    isBoostingTrace_mem_probSimplex_of_step htrace fun t ht hwt ↦ by
      obtain ⟨lam, hlam_mem, hw_fw_eq, _⟩ := hls t ht
      rw [hw_fw_eq]
      exact convexStep_mem_probSimplex hwt (stdBasis_mem_probSimplex n (j t)) hlam_mem
  have h_rate := shortStep_rate_of_bound hν_pos hν_lt.le hη_pos hA htrace.1 htrace.2.1
    htrace.2.2.1 hw_mem fun k hk ↦ by
      obtain ⟨_, _, _, hls_min⟩ := hls k hk
      have h_ls_le_ss : smoothedConjReal ν η (-(A.mulVec (w_fw k))) ≤
          smoothedConjReal ν η
            (-(A.mulVec (shortStepFWRule η A (w k) (stdBasis n (j k))
              (activeIndices j k) (d k)))) :=
        hls_min _ (clipUnit_mem_Icc _)
      dsimp only [η] at h_ls_le_ss ⊢
      have hstep := htrace.2.2.2.2 k hk
      dsimp only at hstep
      rw [hstep]
      split_ifs with hcmp
      · exact h_ls_le_ss
      · exact (not_le.mp hcmp).le.trans h_ls_le_ss
  exact ⟨h_rate, fun _ hT1 hT_bound ↦
    iteration_bound_of_rate hν_pos hν_lt.le hε hwl h_rate hT1 hT_bound⟩

/-! ### Instantiations for C-ERLPBoost, ERLPBoost, and LPBoost (`contribution.tex:271-289,
  326-327`) -/

/-- **Theorem 3 instantiation for C-ERLPBoost (`contribution.tex:41-68, 326-327`)**:
When `w_{t+1}` follows the short-step Frank-Wolfe update `shortStepFWRule` directly (equivalently
Algorithm 1 with `w_{t+1}^{(2)} = w_{t+1}^{(1)}`), C-ERLPBoost satisfies `ε_t ≤ 8 η / (t + 2)`
and achieves `-f⋆(-A w_T) ≥ g - ε` in `O((1 / ε^2) ln(m / ν))` iterations. -/
theorem cerlpb_convergence_guarantee {m n : ℕ} {ν ε g : ℝ}
    (hν_pos : 0 < ν) (hν_lt : ν < m) (hε : 0 < ε)
    (A : Matrix (Fin m) (Fin n) ℝ) (hA : HasBoundedEntries A)
    (w : ℕ → Fin n → ℝ) (d : ℕ → Fin m → ℝ) (j : ℕ → Fin n)
    (hd0 : d 0 = uniformDist m)
    (hw1 : w 1 = stdBasis n (j 0))
    (hd_step : ∀ t ≥ 1,
      d t = smoothedConjGrad ν ((2 * Real.log ((m : ℝ) / ν)) / ε) (-(A.mulVec (w t))))
    (hw_step : ∀ t ≥ 1,
      w (t + 1) = shortStepFWRule ((2 * Real.log ((m : ℝ) / ν)) / ε)
        A (w t) (stdBasis n (j t)) (activeIndices j t) (d t))
    (hwl : ∀ t : ℕ, g ≤ (A.transpose.mulVec (d t)) (j t)) :
    ConvergenceGuarantee ν ε g A w d j := by
  dsimp only [ConvergenceGuarantee]
  set η := (2 * Real.log ((m : ℝ) / ν)) / ε
  have hη_pos : 0 < η := eta_pos_of_lt hν_pos hν_lt hε
  have hw_mem : ∀ t ≥ 1, w t ∈ probSimplex n := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => rw [hw1]; exact stdBasis_mem_probSimplex n (j 0)
    | succ k hk ih =>
      rw [hw_step k hk, shortStepFWRule_apply]
      exact convexStep_mem_probSimplex ih (stdBasis_mem_probSimplex n (j k))
        (shortStepSize_mem_Icc ..)
  have h_rate := shortStep_rate_of_bound hν_pos hν_lt.le hη_pos hA hd0 hw1 hd_step hw_mem
    fun k hk ↦ by rw [hw_step k hk]
  exact ⟨h_rate, fun _ hT1 hT_bound ↦
    iteration_bound_of_rate hν_pos hν_lt.le hε hwl h_rate hT1 hT_bound⟩

/-- **Theorem 3 instantiation for ERLPBoost (`contribution.tex:89-93, 271-278, 326-327`)**:
When Algorithm 1 uses the short-step FW rule and the ERLPBoost secondary rule
`w_{t+1}^{(2)} ∈ arg max_{w ∈ CH(ℰ_{t+1})} -f̃⋆(-A w)` (`IsERLPBoostSecondaryOutput`), it
achieves `ε_t ≤ 8 η / (t + 2)` and `-f⋆(-A w_T) ≥ g - ε` in `O((1 / ε^2) ln(m / ν))` iterations. -/
theorem erlpb_convergence_guarantee {m n : ℕ} {ν ε g : ℝ}
    (hν_pos : 0 < ν) (hν_lt : ν < m) (hε : 0 < ε)
    (A : Matrix (Fin m) (Fin n) ℝ) (hA : HasBoundedEntries A)
    (secRule : SecondaryRule m n)
    (w : ℕ → Fin n → ℝ) (d : ℕ → Fin m → ℝ) (j : ℕ → Fin n)
    (hd0 : d 0 = uniformDist m)
    (hw1 : w 1 = stdBasis n (j 0))
    (hd_step : ∀ t ≥ 1,
      d t = smoothedConjGrad ν ((2 * Real.log ((m : ℝ) / ν)) / ε) (-(A.mulVec (w t))))
    (herlpb : ∀ t ≥ 1, IsERLPBoostSecondaryOutput A ν ((2 * Real.log ((m : ℝ) / ν)) / ε)
      (activeIndices j (t + 1)) (secRule A (activeIndices j (t + 1))))
    (hw_step : ∀ t ≥ 1,
      let η := (2 * Real.log ((m : ℝ) / ν)) / ε
      let w1 := shortStepFWRule η A (w t) (stdBasis n (j t)) (activeIndices j t) (d t)
      let w2 := secRule A (activeIndices j (t + 1))
      w (t + 1) =
        if smoothedConjReal ν η (-(A.mulVec w1)) ≤ smoothedConjReal ν η (-(A.mulVec w2))
        then w1 else w2)
    (hwl : ∀ t : ℕ, g ≤ (A.transpose.mulVec (d t)) (j t)) :
    ConvergenceGuarantee ν ε g A w d j :=
  mlpboost_convergence_shortStep hν_pos hν_lt hε A hA secRule w d j
    ⟨hd0, hw1, hd_step,
      fun t ht ↦ convexHull_activeBasisSet_subset_probSimplex _ (herlpb t ht).1, hw_step⟩
    hwl

/-- **Theorem 3 instantiation for pure ERLPBoost (`contribution.tex:273-278`)**:
Because `w_t ∈ CH(ℰ_t) ⊆ CH(ℰ_{t+1})` and `e_{j_{t+1}} ∈ CH(ℰ_{t+1})`, the short-step iterate
`w_{t+1}^{(1)}` always lies in `CH(ℰ_{t+1})`, so setting `w_{t+1} = w_{t+1}^{(2)}` directly via
`IsERLPBoostSecondaryOutput` satisfies `f̃⋆(-A w_{t+1}) ≤ f̃⋆(-A w_{t+1}^{(1)})` and hence enjoys
the exact same `ε_t ≤ 8 η / (t + 2)` and `O((1 / ε^2) ln(m / ν))` convergence guarantee. -/
theorem erlpb_pure_convergence_guarantee {m n : ℕ} {ν ε g : ℝ}
    (hν_pos : 0 < ν) (hν_lt : ν < m) (hε : 0 < ε)
    (A : Matrix (Fin m) (Fin n) ℝ) (hA : HasBoundedEntries A)
    (secRule : SecondaryRule m n)
    (w : ℕ → Fin n → ℝ) (d : ℕ → Fin m → ℝ) (j : ℕ → Fin n)
    (hd0 : d 0 = uniformDist m)
    (hw1 : w 1 = stdBasis n (j 0))
    (hd_step : ∀ t ≥ 1,
      d t = smoothedConjGrad ν ((2 * Real.log ((m : ℝ) / ν)) / ε) (-(A.mulVec (w t))))
    (herlpb : ∀ t ≥ 1, IsERLPBoostSecondaryOutput A ν ((2 * Real.log ((m : ℝ) / ν)) / ε)
      (activeIndices j (t + 1)) (secRule A (activeIndices j (t + 1))))
    (hw_step : ∀ t ≥ 1, w (t + 1) = secRule A (activeIndices j (t + 1)))
    (hwl : ∀ t : ℕ, g ≤ (A.transpose.mulVec (d t)) (j t)) :
    ConvergenceGuarantee ν ε g A w d j := by
  dsimp only [ConvergenceGuarantee]
  set η := (2 * Real.log ((m : ℝ) / ν)) / ε
  have hη_pos : 0 < η := eta_pos_of_lt hν_pos hν_lt hε
  have hw_hull : ∀ t ≥ 1, w t ∈ convexHull ℝ (activeBasisSet (activeIndices j t)) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      rw [hw1]
      refine subset_convexHull ℝ _ ⟨j 0, ?_, rfl⟩
      exact Finset.mem_image.mpr ⟨0, Finset.mem_Iio.mpr zero_lt_one, rfl⟩
    | succ k hk _ =>
      rw [hw_step k hk]
      exact (herlpb k hk).1
  have hw_mem : ∀ t ≥ 1, w t ∈ probSimplex n :=
    fun t ht ↦ convexHull_activeBasisSet_subset_probSimplex _ (hw_hull t ht)
  have h_rate := shortStep_rate_of_bound hν_pos hν_lt.le hη_pos hA hd0 hw1 hd_step hw_mem
    fun k hk ↦ by
      have hsub_idx : activeIndices j k ⊆ activeIndices j (k + 1) :=
        Finset.image_subset_image (Finset.Iio_subset_Iio (Nat.le_succ k))
      have hsub_basis : activeBasisSet (activeIndices j k) ⊆
          activeBasisSet (activeIndices j (k + 1)) :=
        Set.image_mono (Finset.coe_subset.mpr hsub_idx)
      have hwk_hull : w k ∈ convexHull ℝ (activeBasisSet (activeIndices j (k + 1))) :=
        convexHull_mono hsub_basis (hw_hull k hk)
      have hejk_hull : stdBasis n (j k) ∈
          convexHull ℝ (activeBasisSet (activeIndices j (k + 1))) := by
        refine subset_convexHull ℝ _ ⟨j k, ?_, rfl⟩
        exact Finset.mem_image.mpr ⟨k, Finset.mem_Iio.mpr (Nat.lt_succ_self k), rfl⟩
      have hss_hull :
          shortStepFWRule η A (w k) (stdBasis n (j k)) (activeIndices j k) (d k) ∈
            convexHull ℝ (activeBasisSet (activeIndices j (k + 1))) := by
        rw [shortStepFWRule_apply]
        have hlam := shortStepSize_mem_Icc A η (w k) (stdBasis n (j k)) (d k)
        have heq : w k + shortStepSize A η (w k) (stdBasis n (j k)) (d k) •
            (stdBasis n (j k) - w k) =
            (1 - shortStepSize A η (w k) (stdBasis n (j k)) (d k)) • w k +
              shortStepSize A η (w k) (stdBasis n (j k)) (d k) • stdBasis n (j k) := by
          module
        rw [heq]
        exact (convex_convexHull ℝ _) hwk_hull hejk_hull
          (sub_nonneg.mpr hlam.2) hlam.1 (sub_add_cancel 1 _)
      rw [hw_step k hk]
      exact (herlpb k hk).2 _ hss_hull
  exact ⟨h_rate, fun _ hT1 hT_bound ↦
    iteration_bound_of_rate hν_pos hν_lt.le hε hwl h_rate hT1 hT_bound⟩

/-- **Theorem 3 instantiation for Algorithm 1 with LPBoost secondary rule
(`alg:lpb_subroutine`, `contribution.tex:205-226, 280-289`)**:
Using the short-step FW rule as primary safeguard and `alg:lpb_subroutine`
(`IsLPBoostSecondaryOutput`) as secondary rule `ℬ` guarantees `ε_t ≤ 8 η / (t + 2)` and
`-f⋆(-A w_T) ≥ g - ε` in `O((1 / ε^2) ln(m / ν))` iterations. -/
theorem mlpboost_lpboost_convergence_guarantee {m n : ℕ} {ν ε g : ℝ}
    (hν_pos : 0 < ν) (hν_lt : ν < m) (hε : 0 < ε)
    (A : Matrix (Fin m) (Fin n) ℝ) (hA : HasBoundedEntries A)
    (secRule : SecondaryRule m n)
    (w : ℕ → Fin n → ℝ) (d : ℕ → Fin m → ℝ) (j : ℕ → Fin n)
    (hd0 : d 0 = uniformDist m)
    (hw1 : w 1 = stdBasis n (j 0))
    (hd_step : ∀ t ≥ 1,
      d t = smoothedConjGrad ν ((2 * Real.log ((m : ℝ) / ν)) / ε) (-(A.mulVec (w t))))
    (hlpb : ∀ t ≥ 1, IsLPBoostSecondaryOutput A ν
      (activeIndices j (t + 1)) (secRule A (activeIndices j (t + 1))))
    (hw_step : ∀ t ≥ 1,
      let η := (2 * Real.log ((m : ℝ) / ν)) / ε
      let w1 := shortStepFWRule η A (w t) (stdBasis n (j t)) (activeIndices j t) (d t)
      let w2 := secRule A (activeIndices j (t + 1))
      w (t + 1) =
        if smoothedConjReal ν η (-(A.mulVec w1)) ≤ smoothedConjReal ν η (-(A.mulVec w2))
        then w1 else w2)
    (hwl : ∀ t : ℕ, g ≤ (A.transpose.mulVec (d t)) (j t)) :
    ConvergenceGuarantee ν ε g A w d j :=
  mlpboost_convergence_shortStep hν_pos hν_lt hε A hA secRule w d j
    ⟨hd0, hw1, hd_step,
      fun t ht ↦ convexHull_activeBasisSet_subset_probSimplex _ (hlpb t ht).1, hw_step⟩
    hwl

end

end Papers.arxiv_2209_10831
