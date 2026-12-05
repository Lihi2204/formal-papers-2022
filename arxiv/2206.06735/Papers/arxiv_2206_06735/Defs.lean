module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Urs Frauenfelder, "V-shaped action
   functional with delay", arXiv:2206.06735v1, https://arxiv.org/abs/2206.06735, DOI:
   https://doi.org/10.1134/s1560354723510020. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Contact.Symplectization
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.AddCircle
public import TauCeti.Geometry.Manifold.VectorField.AddCircle

/-!
# V-Shaped Function, Loop Spaces, and Action Functionals

Foundational definitions and basic identities for Urs Frauenfelder's *V-shaped action functional
with delay* (`arXiv:2206.06735v1`, Section 1, lines 57–85, 134–149, 183–185) on the
symplectization $\mathbb{R} \times M$ of a contact manifold $(M, \alpha)$:

1. **The V-shaped potential $h : (0, \infty) \to [0, \infty)$**:
   `vShapedFunction ρ = ρ * (Real.log ρ - 1) + 1`, its derivative `Real.log ρ`, nonnegativity,
   unique zero at `1`, and strict monotonicity/antitonicity on `(0, 1]` and `[1, ∞)`.
2. **Free and constrained loop spaces**:
   `SymplectizationLoop I M`, `loopR`, `loopX`, `loopLift`, `loopExpMean`, `IsNormalizedLoop`,
   `NormalizedLoop`, `translateLoop`, `loopProj` ($\Pi$), and `tauTheta`.
3. **Symplectization area integral and action functionals**:
   `symplectizationAreaIntegral`, its identification with `TauCeti.pathIntegral` and the
   explicit interval integral, its $\mathbb{R}$-translation scaling law, the interpolating
   family `actionTheta` ($\mathcal{A}_\theta$), `actionZero` ($\mathcal{A}_0$), `actionOne`
   ($\mathcal{A}_1$), the Rabinowitz functionals `actionTwo` ($\mathcal{A}_2$) and `actionThree`
   ($\mathcal{A}_3$), and the identity relating $\mathcal{A}_1$ to $\mathcal{A}_3 \circ \Pi$.

## Main declarations

- `Papers.arxiv_2206_06735.vShapedFunction`,
  `Papers.arxiv_2206_06735.hasDerivAt_vShapedFunction`,
  `Papers.arxiv_2206_06735.vShapedFunction_nonneg`,
  `Papers.arxiv_2206_06735.vShapedFunction_eq_zero_iff`.
- `Papers.arxiv_2206_06735.SymplectizationLoop`, `Papers.arxiv_2206_06735.loopExpMean`,
  `Papers.arxiv_2206_06735.IsNormalizedLoop`, `Papers.arxiv_2206_06735.NormalizedLoop`,
  `Papers.arxiv_2206_06735.translateLoop`, `Papers.arxiv_2206_06735.loopProj`,
  `Papers.arxiv_2206_06735.tauTheta`.
- `Papers.arxiv_2206_06735.symplectizationAreaIntegral`,
  `Papers.arxiv_2206_06735.symplectizationAreaIntegral_eq_pathIntegral`,
  `Papers.arxiv_2206_06735.symplectizationAreaIntegral_eq_integral`,
  `Papers.arxiv_2206_06735.symplectizationAreaIntegral_translate`,
  `Papers.arxiv_2206_06735.actionTheta`, `Papers.arxiv_2206_06735.actionZero`,
  `Papers.arxiv_2206_06735.actionOne`, `Papers.arxiv_2206_06735.actionTwo`,
  `Papers.arxiv_2206_06735.actionThree`,
  `Papers.arxiv_2206_06735.actionOne_eq_expMean_mul_actionThree`.

## Source correspondence

- `main.tex` (`arXiv:2206.06735v1`, Section 1):
  - Lines 59–60: `vShapedFunction`, `hasDerivAt_vShapedFunction`, `vShapedFunction_nonneg`.
  - Lines 62–80, 134–149, 183–185: `SymplectizationLoop`, `IsNormalizedLoop`, `loopProj`,
    `symplectizationAreaIntegral`, `actionZero`, `actionOne`, `actionTheta`, `actionTwo`,
    `actionThree`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace Papers.arxiv_2206_06735

/-! ### 1. The V-Shaped Function `h` -/

section VShapedFunction

/-- The V-shaped potential $h : (0, \infty) \to [0, \infty)$ defined by
$h(\rho) = \rho (\ln \rho - 1) + 1$. -/
def vShapedFunction (ρ : ℝ) : ℝ :=
  ρ * (Real.log ρ - 1) + 1

theorem vShapedFunction_def (ρ : ℝ) : vShapedFunction ρ = ρ * (Real.log ρ - 1) + 1 := (rfl)

@[simp, grind =]
theorem vShapedFunction_one : vShapedFunction 1 = 0 := by simp [vShapedFunction_def]

@[simp, grind =]
theorem vShapedFunction_exp (r : ℝ) : vShapedFunction (Real.exp r) = Real.exp r * (r - 1) + 1 := by
  simp [vShapedFunction_def]

/-- For $\rho > 0$, the derivative of `vShapedFunction` at $\rho$ is $\ln \rho$. -/
theorem hasDerivAt_vShapedFunction {ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt vShapedFunction (Real.log ρ) ρ := by
  have hlog : HasDerivAt (fun x ↦ Real.log x - 1) ρ⁻¹ ρ :=
    (Real.hasDerivAt_log hρ.ne').sub_const 1
  have hmul : HasDerivAt (fun x ↦ x * (Real.log x - 1) + 1)
      (1 * (Real.log ρ - 1) + ρ * ρ⁻¹) ρ :=
    ((hasDerivAt_id ρ).mul hlog).add_const 1
  have hval : 1 * (Real.log ρ - 1) + ρ * ρ⁻¹ = Real.log ρ := by
    rw [one_mul, mul_inv_cancel₀ hρ.ne', sub_add_cancel]
  rw [hval] at hmul
  exact hmul

/-- `vShapedFunction` is continuous at every positive real number. -/
theorem continuousAt_vShapedFunction {ρ : ℝ} (hρ : 0 < ρ) : ContinuousAt vShapedFunction ρ :=
  (hasDerivAt_vShapedFunction hρ).continuousAt

/-- `vShapedFunction` is $C^n$ at every positive real number. -/
theorem contDiffAt_vShapedFunction {n : WithTop ℕ∞} {ρ : ℝ} (hρ : 0 < ρ) :
    ContDiffAt ℝ n vShapedFunction ρ :=
  (contDiffAt_id.mul ((Real.contDiffAt_log.mpr hρ.ne').sub contDiffAt_const)).add contDiffAt_const

/-- The exponential composition $r \mapsto h(e^r)$ is $C^n$ on all of $\mathbb{R}$. -/
theorem contDiff_vShapedFunction_exp {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun r ↦ vShapedFunction (Real.exp r)) := by
  have hfun : (fun r ↦ vShapedFunction (Real.exp r)) = fun r ↦ Real.exp r * (r - 1) + 1 :=
    funext vShapedFunction_exp
  rw [hfun]
  exact (Real.contDiff_exp.mul (contDiff_id.sub contDiff_const)).add contDiff_const

/-- `vShapedFunction` is strictly decreasing on $(0, 1]$. -/
theorem strictAntiOn_vShapedFunction : StrictAntiOn vShapedFunction (Set.Ioc 0 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 1)
    (fun ρ hρ ↦ (continuousAt_vShapedFunction hρ.1).continuousWithinAt) fun ρ hρ ↦ ?_
  rw [interior_Ioc] at hρ
  rw [(hasDerivAt_vShapedFunction hρ.1).deriv]
  exact Real.log_neg hρ.1 hρ.2

/-- `vShapedFunction` is strictly increasing on $[1, \infty)$. -/
theorem strictMonoOn_vShapedFunction : StrictMonoOn vShapedFunction (Set.Ici 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 1)
    (fun ρ hρ ↦ (continuousAt_vShapedFunction (lt_of_lt_of_le zero_lt_one hρ)).continuousWithinAt)
    fun ρ hρ ↦ ?_
  rw [interior_Ici] at hρ
  rw [(hasDerivAt_vShapedFunction (lt_trans zero_lt_one hρ)).deriv]
  exact Real.log_pos hρ

/-- For $\rho > 0$, `vShapedFunction ρ` is strictly positive away from $1$. -/
theorem vShapedFunction_pos {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≠ 1) : 0 < vShapedFunction ρ := by
  rcases lt_trichotomy ρ 1 with hlt | rfl | hgt
  · rw [← vShapedFunction_one]
    exact strictAntiOn_vShapedFunction ⟨hρ, hlt.le⟩ ⟨zero_lt_one, le_rfl⟩ hlt
  · exact absurd rfl hρ1
  · rw [← vShapedFunction_one]
    exact strictMonoOn_vShapedFunction (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hgt.le) hgt

/-- For every $\rho > 0$, $h(\rho) \ge 0$. -/
theorem vShapedFunction_nonneg {ρ : ℝ} (hρ : 0 < ρ) : 0 ≤ vShapedFunction ρ := by
  by_cases hρ1 : ρ = 1
  · rw [hρ1, vShapedFunction_one]
  · exact (vShapedFunction_pos hρ hρ1).le

/-- For $\rho > 0$, $h(\rho) = 0$ if and only if $\rho = 1$. -/
theorem vShapedFunction_eq_zero_iff {ρ : ℝ} (hρ : 0 < ρ) : vShapedFunction ρ = 0 ↔ ρ = 1 :=
  ⟨fun h ↦ by_contra fun hne ↦ (vShapedFunction_pos hρ hne).ne' h,
    fun h ↦ by rw [h, vShapedFunction_one]⟩

/-- For $\rho > 0$, `deriv vShapedFunction ρ = Real.log ρ`. -/
theorem deriv_vShapedFunction {ρ : ℝ} (hρ : 0 < ρ) : deriv vShapedFunction ρ = Real.log ρ :=
  (hasDerivAt_vShapedFunction hρ).deriv

/-- The slope `deriv vShapedFunction` is strictly increasing on $(0, \infty)$. -/
theorem strictMonoOn_deriv_vShapedFunction : StrictMonoOn (deriv vShapedFunction) (Set.Ioi 0) :=
  fun _ h₁ _ h₂ hlt ↦ by
    rw [deriv_vShapedFunction h₁, deriv_vShapedFunction h₂]
    exact Real.log_lt_log h₁ hlt

/-- The V-shaped function attains every real slope $m \in \mathbb{R}$ at a unique
$\rho \in (0, \infty)$, namely $\rho = e^m$. -/
theorem existsUnique_deriv_vShapedFunction_eq (m : ℝ) :
    ∃! ρ : ℝ, 0 < ρ ∧ deriv vShapedFunction ρ = m := by
  refine ⟨Real.exp m,
    ⟨Real.exp_pos m, by rw [deriv_vShapedFunction (Real.exp_pos m), Real.log_exp]⟩,
    fun ρ ⟨hρ, hm⟩ ↦ ?_⟩
  rw [deriv_vShapedFunction hρ] at hm
  rw [← hm, Real.exp_log hρ]

end VShapedFunction

/-! ### 2. Free Loop Space `L`, Constrained Loop Space `L̄`, and Projection `Π` -/

section LoopSpace

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]

/-- The free loop space $\mathcal{L} = C^\infty(S^1, \mathbb{R} \times M)$ of the symplectization,
with $S^1 = \mathbb{R} / \mathbb{Z}$ modeled by `AddCircle (1 : ℝ)`. -/
abbrev SymplectizationLoop (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] :=
  C^∞⟮𝓘(ℝ), AddCircle (1 : ℝ); 𝓘(ℝ).prod I, ℝ × M⟯

section LoopAPI

variable {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The $\mathbb{R}$-coordinate function $r : S^1 \to \mathbb{R}$ of a symplectization loop. -/
def loopR (v : SymplectizationLoop I M) : AddCircle (1 : ℝ) → ℝ := fun t ↦ (v t).1

theorem loopR_def (v : SymplectizationLoop I M) : loopR v = fun t ↦ (v t).1 := (rfl)

@[simp, grind =]
theorem loopR_apply (v : SymplectizationLoop I M) (t : AddCircle (1 : ℝ)) : loopR v t = (v t).1 :=
  (rfl)

/-- The $M$-coordinate map $x : S^1 \to M$ of a symplectization loop. -/
def loopX (v : SymplectizationLoop I M) : AddCircle (1 : ℝ) → M := fun t ↦ (v t).2

theorem loopX_def (v : SymplectizationLoop I M) : loopX v = fun t ↦ (v t).2 := (rfl)

@[simp, grind =]
theorem loopX_apply (v : SymplectizationLoop I M) (t : AddCircle (1 : ℝ)) : loopX v t = (v t).2 :=
  (rfl)

/-- The $1$-periodic lift $t \mapsto v([t])$ of a symplectization loop to $\mathbb{R}$. -/
def loopLift (v : SymplectizationLoop I M) (t : ℝ) : ℝ × M := v (t : AddCircle (1 : ℝ))

theorem loopLift_def (v : SymplectizationLoop I M) :
    loopLift v = fun t : ℝ ↦ v (t : AddCircle (1 : ℝ)) := (rfl)

@[simp, grind =]
theorem loopLift_apply (v : SymplectizationLoop I M) (t : ℝ) :
    loopLift v t = v (t : AddCircle (1 : ℝ)) := (rfl)

/-- The $\mathbb{R}$-component `loopR v` is smooth on $S^1$. -/
theorem contMDiff_loopR (v : SymplectizationLoop I M) : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (loopR v) :=
  v.contMDiff.fst

/-- The $M$-component `loopX v` is smooth on $S^1$. -/
theorem contMDiff_loopX (v : SymplectizationLoop I M) : ContMDiff 𝓘(ℝ) I ∞ (loopX v) :=
  v.contMDiff.snd

/-- The periodic lift `loopLift v` is smooth on $\mathbb{R}$. -/
theorem contMDiff_loopLift (v : SymplectizationLoop I M) :
    ContMDiff 𝓘(ℝ) (𝓘(ℝ).prod I) ∞ (loopLift v) := by
  have hv : ContMDiff 𝓘(ℝ) (𝓘(ℝ).prod I) ∞ (v : AddCircle (1 : ℝ) → ℝ × M) := v.contMDiff
  exact hv.comp (AddCircle.contMDiff_coe (1 : ℝ) ∞)

/-- The lift `loopLift v` is $1$-periodic. -/
theorem periodic_loopLift (v : SymplectizationLoop I M) : Function.Periodic (loopLift v) 1 :=
  fun t ↦ by simp only [loopLift_apply, AddCircle.coe_add_period]

/-- The map $t \mapsto e^{r(t)}$ on $S^1$ is continuous. -/
theorem continuous_exp_loopR (v : SymplectizationLoop I M) :
    Continuous fun t : AddCircle (1 : ℝ) ↦ Real.exp (loopR v t) :=
  Real.continuous_exp.comp (contMDiff_loopR v).continuous

/-- The lifted map $t \mapsto e^{r([t])}$ on $\mathbb{R}$ is continuous. -/
theorem continuous_exp_loopR_lift (v : SymplectizationLoop I M) :
    Continuous fun t : ℝ ↦ Real.exp (v (t : AddCircle (1 : ℝ))).1 :=
  (continuous_exp_loopR v).comp (AddCircle.contMDiff_coe (1 : ℝ) 0).continuous

/-- The exponential mean $\int_0^1 e^{r(t)}\,dt$ of a symplectization loop $v = (r, x)$. -/
def loopExpMean (v : SymplectizationLoop I M) : ℝ :=
  ∫ t in (0 : ℝ)..1, Real.exp (v (t : AddCircle (1 : ℝ))).1

theorem loopExpMean_def (v : SymplectizationLoop I M) :
    loopExpMean v = ∫ t in (0 : ℝ)..1, Real.exp (v (t : AddCircle (1 : ℝ))).1 := (rfl)

/-- Every symplectization loop has strictly positive exponential mean. -/
theorem loopExpMean_pos (v : SymplectizationLoop I M) : 0 < loopExpMean v :=
  intervalIntegral.integral_pos zero_lt_one (continuous_exp_loopR_lift v).continuousOn
    (fun _ _ ↦ (Real.exp_pos _).le) ⟨0, ⟨le_rfl, zero_le_one⟩, Real.exp_pos _⟩

/-- Membership predicate for the constrained loop space
$\overline{\mathcal{L}} = \{v = (r, x) \in \mathcal{L} : \int_0^1 e^{r(t)}\,dt = 1\}$. -/
def IsNormalizedLoop (v : SymplectizationLoop I M) : Prop := loopExpMean v = 1

@[simp, grind =]
theorem isNormalizedLoop_iff (v : SymplectizationLoop I M) :
    IsNormalizedLoop v ↔ loopExpMean v = 1 := Iff.rfl

end LoopAPI

/-- The constrained loop space $\overline{\mathcal{L}}$ as a subtype of `SymplectizationLoop`. -/
abbrev NormalizedLoop (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] :=
  {v : SymplectizationLoop I M // IsNormalizedLoop v}

section LoopProjAPI

variable {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Constant vertical translation $(r, x) \mapsto (r + c, x)$ of a symplectization loop. -/
def translateLoop (v : SymplectizationLoop I M) (c : ℝ) : SymplectizationLoop I M :=
  ⟨fun t ↦ ((v t).1 + c, (v t).2), (v.contMDiff.fst.add contMDiff_const).prodMk v.contMDiff.snd⟩

theorem translateLoop_def (v : SymplectizationLoop I M) (c : ℝ) :
    (translateLoop v c : AddCircle (1 : ℝ) → ℝ × M) = fun t ↦ ((v t).1 + c, (v t).2) := (rfl)

@[simp, grind =]
theorem translateLoop_apply (v : SymplectizationLoop I M) (c : ℝ) (t : AddCircle (1 : ℝ)) :
    translateLoop v c t = ((v t).1 + c, (v t).2) := (rfl)

@[simp, grind =]
theorem loopExpMean_translateLoop (v : SymplectizationLoop I M) (c : ℝ) :
    loopExpMean (translateLoop v c) = Real.exp c * loopExpMean v := by
  simp only [loopExpMean_def, translateLoop_apply]
  have hcongr : (fun t : ℝ ↦ Real.exp ((v (t : AddCircle (1 : ℝ))).1 + c)) =
      fun t : ℝ ↦ Real.exp c * Real.exp (v (t : AddCircle (1 : ℝ))).1 :=
    funext fun t ↦ by rw [Real.exp_add, mul_comm]
  rw [hcongr, intervalIntegral.integral_const_mul]

/-- The natural projection $\Pi : \mathcal{L} \to \overline{\mathcal{L}}$ given by
$(r, x) \mapsto (r - \ln \int_0^1 e^r\,dt, x)$. -/
def loopProj (v : SymplectizationLoop I M) : SymplectizationLoop I M :=
  ⟨fun t ↦ ((v t).1 - Real.log (loopExpMean v), (v t).2),
    (v.contMDiff.fst.sub contMDiff_const).prodMk v.contMDiff.snd⟩

theorem loopProj_def (v : SymplectizationLoop I M) :
    (loopProj v : AddCircle (1 : ℝ) → ℝ × M) =
      fun t ↦ ((v t).1 - Real.log (loopExpMean v), (v t).2) := (rfl)

@[simp, grind =]
theorem loopProj_apply (v : SymplectizationLoop I M) (t : AddCircle (1 : ℝ)) :
    loopProj v t = ((v t).1 - Real.log (loopExpMean v), (v t).2) := (rfl)

/-- `loopProj v` is the vertical translation of `v` by $-\ln(\text{loopExpMean } v)$. -/
theorem loopProj_eq_translateLoop (v : SymplectizationLoop I M) :
    loopProj v = translateLoop v (-Real.log (loopExpMean v)) := by
  ext t <;> simp [sub_eq_add_neg]

/-- The projection `loopProj v` has exponential mean $1$. -/
theorem loopExpMean_loopProj (v : SymplectizationLoop I M) : loopExpMean (loopProj v) = 1 := by
  rw [loopProj_eq_translateLoop, loopExpMean_translateLoop, Real.exp_neg,
    Real.exp_log (loopExpMean_pos v), inv_mul_cancel₀ (loopExpMean_pos v).ne']

/-- Every projected loop `loopProj v` lies in the constrained loop space $\overline{\mathcal{L}}$.
-/
theorem isNormalizedLoop_loopProj (v : SymplectizationLoop I M) : IsNormalizedLoop (loopProj v) :=
  loopExpMean_loopProj v

/-- The projection `loopProj` restricts to the identity on $\overline{\mathcal{L}}$. -/
theorem loopProj_eq_self_of_isNormalizedLoop {v : SymplectizationLoop I M}
    (hv : IsNormalizedLoop v) : loopProj v = v := by
  ext t
  · simp [(isNormalizedLoop_iff v).mp hv]
  · simp

@[simp, grind =]
theorem loopProj_loopProj (v : SymplectizationLoop I M) : loopProj (loopProj v) = loopProj v :=
  loopProj_eq_self_of_isNormalizedLoop (isNormalizedLoop_loopProj v)

/-- The $\theta$-interpolated Reeb coefficient
$\tau_\theta(v, t) = \theta \ln \!\left(\int_0^1 e^{r}\,dt'\right) + (1 - \theta) r(t)$. -/
def tauTheta (θ : ℝ) (v : SymplectizationLoop I M) (t : AddCircle (1 : ℝ)) : ℝ :=
  θ * Real.log (loopExpMean v) + (1 - θ) * (v t).1

theorem tauTheta_def (θ : ℝ) (v : SymplectizationLoop I M) (t : AddCircle (1 : ℝ)) :
    tauTheta θ v t = θ * Real.log (loopExpMean v) + (1 - θ) * (v t).1 := (rfl)

@[simp, grind =]
theorem tauTheta_zero (v : SymplectizationLoop I M) (t : AddCircle (1 : ℝ)) :
    tauTheta 0 v t = (v t).1 := by simp [tauTheta_def]

@[simp, grind =]
theorem tauTheta_one (v : SymplectizationLoop I M) (t : AddCircle (1 : ℝ)) :
    tauTheta 1 v t = Real.log (loopExpMean v) := by simp [tauTheta_def]

/-- For fixed $\theta$ and $v$, $t \mapsto \tau_\theta(v, t)$ is smooth on $S^1$. -/
theorem contMDiff_tauTheta (θ : ℝ) (v : SymplectizationLoop I M) :
    ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (tauTheta θ v) := by
  have hlin : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ (fun r : ℝ ↦ θ * Real.log (loopExpMean v) + (1 - θ) * r) :=
    (contDiff_const.add (contDiff_const.mul contDiff_id)).contMDiff
  exact hlin.comp (contMDiff_loopR v)

end LoopProjAPI

end LoopSpace

/-! ### 3. Symplectization Area Integral and Action Functionals -/

section ActionFunctionals

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The symplectization area integral $\int_{S^1} v^* \lambda$ of a loop
$v \in \mathcal{L}$ against $\lambda = e^r \alpha$. -/
def symplectizationAreaIntegral (α : SmoothForm I M ℝ 1) (v : SymplectizationLoop I M) : ℝ :=
  TauCeti.integralTopForm (AddCircle.orientation (1 : ℝ))
    (SmoothForm.mpullback v v.contMDiff α.symplectization).1

theorem symplectizationAreaIntegral_def (α : SmoothForm I M ℝ 1) (v : SymplectizationLoop I M) :
    symplectizationAreaIntegral α v =
      TauCeti.integralTopForm (AddCircle.orientation (1 : ℝ))
        (SmoothForm.mpullback v v.contMDiff α.symplectization).1 := (rfl)

/-- The symplectization area integral equals the line integral of $e^r \alpha$ along the
periodic lift `loopLift v` over $[0, 1]$. -/
theorem symplectizationAreaIntegral_eq_pathIntegral (α : SmoothForm I M ℝ 1)
    (v : SymplectizationLoop I M) :
    symplectizationAreaIntegral α v =
      TauCeti.pathIntegral α.symplectization.1 (loopLift v) 0 1 := by
  let φ := SmoothForm.mpullback v v.contMDiff α.symplectization
  have hφ : IntegrableTopForm φ.1 :=
    φ.isSmoothForm.integrableTopForm (isClosed_tsupport _).isCompact
      (Module.Basis.singleton (Fin 1) ℝ)
  rw [symplectizationAreaIntegral_def, AddCircle.integralTopForm_eq_setIntegral (1 : ℝ) hφ 0,
    zero_add, MeasureTheory.integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (zero_le_one' ℝ), TauCeti.pathIntegral_def]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have hmp : φ.1 (t : AddCircle (1 : ℝ)) (fun _ ↦ (1 : ℝ)) =
      α.symplectization.1 (v (t : AddCircle (1 : ℝ)))
        (fun _ ↦ mfderiv 𝓘(ℝ) (𝓘(ℝ).prod I) v (t : AddCircle (1 : ℝ)) (1 : ℝ)) :=
    SmoothForm.mpullback_apply v v.contMDiff α.symplectization (t : AddCircle (1 : ℝ))
      (fun _ ↦ (1 : ℝ))
  have hvel : mfderiv 𝓘(ℝ) (𝓘(ℝ).prod I) v (t : AddCircle (1 : ℝ)) (1 : ℝ) =
      Manifold.curveVelocity (𝓘(ℝ).prod I) (loopLift v) t := by
    rw [Manifold.curveVelocity_apply, ← AddCircle.mfderiv_comp_coe (p := (1 : ℝ))]
    rfl
  rw [hmp, hvel]
  rfl

/-- Explicit integral formula
$\int_{S^1} v^*\lambda = \int_0^1 e^{r(t)} \alpha_{x(t)}(\partial_t x(t))\,dt$. -/
theorem symplectizationAreaIntegral_eq_integral (α : SmoothForm I M ℝ 1)
    (v : SymplectizationLoop I M) :
    symplectizationAreaIntegral α v =
      ∫ t in (0 : ℝ)..1,
        Real.exp (v (t : AddCircle (1 : ℝ))).1 *
          α.1 (v (t : AddCircle (1 : ℝ))).2
            ![Manifold.curveVelocity I (fun u ↦ (v (u : AddCircle (1 : ℝ))).2) t] := by
  rw [symplectizationAreaIntegral_eq_pathIntegral, TauCeti.pathIntegral_def]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have hvec : (fun _ : Fin 1 ↦ Manifold.curveVelocity (𝓘(ℝ).prod I) (loopLift v) t) =
      ![Manifold.curveVelocity (𝓘(ℝ).prod I) (loopLift v) t] :=
    (Matrix.vec_single_eq_const _).symm
  rw [hvec, SmoothForm.symplectization_apply]
  have hsnd : (Manifold.tangentSpaceProdEquiv (loopLift v t)
      (Manifold.curveVelocity (𝓘(ℝ).prod I) (loopLift v) t)).2 =
      Manifold.curveVelocity I (fun u ↦ (v (u : AddCircle (1 : ℝ))).2) t := by
    have hdiff : MDifferentiableAt 𝓘(ℝ) (𝓘(ℝ).prod I) (loopLift v) t :=
      ((contMDiff_loopLift v) t).mdifferentiableAt (by simp)
    rw [Manifold.tangentSpaceProdEquiv_apply, Manifold.curveVelocity_apply,
      Manifold.curveVelocity_apply, ← hdiff.mfderiv_snd_apply (1 : ℝ)]
    rfl
  rw [hsnd]
  rfl

/-- Constant translation $(r, x) \mapsto (r + c, x)$ scales the symplectization area integral by
$e^c$. -/
theorem symplectizationAreaIntegral_translate (α : SmoothForm I M ℝ 1)
    (v : SymplectizationLoop I M) (c : ℝ) :
    symplectizationAreaIntegral α (translateLoop v c) =
      Real.exp c * symplectizationAreaIntegral α v := by
  rw [symplectizationAreaIntegral_eq_integral, symplectizationAreaIntegral_eq_integral,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  have hsnd : (fun u : ℝ ↦ ((translateLoop v c) (u : AddCircle (1 : ℝ))).2) =
      fun u : ℝ ↦ (v (u : AddCircle (1 : ℝ))).2 := rfl
  have hpt : ((translateLoop v c) (t : AddCircle (1 : ℝ))).2 =
      (v (t : AddCircle (1 : ℝ))).2 := rfl
  rw [hsnd, hpt]
  simp only [translateLoop_apply, Real.exp_add]
  ring

/-- The symplectization area integral of the normalized projection `loopProj v`. -/
theorem symplectizationAreaIntegral_loopProj (α : SmoothForm I M ℝ 1)
    (v : SymplectizationLoop I M) :
    symplectizationAreaIntegral α (loopProj v) =
      (loopExpMean v)⁻¹ * symplectizationAreaIntegral α v := by
  rw [loopProj_eq_translateLoop, symplectizationAreaIntegral_translate, Real.exp_neg,
    Real.exp_log (loopExpMean_pos v)]

/-- The interpolating action functional $\mathcal{A}_\theta$. -/
def actionTheta (α : SmoothForm I M ℝ 1) (θ : ℝ) (v : SymplectizationLoop I M) : ℝ :=
  -symplectizationAreaIntegral α v + θ * vShapedFunction (loopExpMean v) +
    (1 - θ) * ∫ t in (0 : ℝ)..1, vShapedFunction (Real.exp (v (t : AddCircle (1 : ℝ))).1)

theorem actionTheta_def (α : SmoothForm I M ℝ 1) (θ : ℝ) (v : SymplectizationLoop I M) :
    actionTheta α θ v =
      -symplectizationAreaIntegral α v + θ * vShapedFunction (loopExpMean v) +
        (1 - θ) * ∫ t in (0 : ℝ)..1, vShapedFunction (Real.exp (v (t : AddCircle (1 : ℝ))).1) :=
  (rfl)

/-- The V-shaped action functional $\mathcal{A}_0 = \mathcal{A}_{\theta = 0}$. -/
def actionZero (α : SmoothForm I M ℝ 1) (v : SymplectizationLoop I M) : ℝ := actionTheta α 0 v

/-- Explicit formula for `actionZero`. -/
theorem actionZero_eq (α : SmoothForm I M ℝ 1) (v : SymplectizationLoop I M) :
    actionZero α v =
      -symplectizationAreaIntegral α v +
        ∫ t in (0 : ℝ)..1, vShapedFunction (Real.exp (v (t : AddCircle (1 : ℝ))).1) := by
  simp [actionZero, actionTheta_def]

/-- The V-shaped action functional with delay $\mathcal{A}_1 = \mathcal{A}_{\theta = 1}$. -/
def actionOne (α : SmoothForm I M ℝ 1) (v : SymplectizationLoop I M) : ℝ := actionTheta α 1 v

/-- Explicit formula for `actionOne`. -/
theorem actionOne_eq (α : SmoothForm I M ℝ 1) (v : SymplectizationLoop I M) :
    actionOne α v = -symplectizationAreaIntegral α v + vShapedFunction (loopExpMean v) := by
  simp [actionOne, actionTheta_def]

/-- The Rabinowitz action functional on $\mathcal{L} \times \mathbb{R}$:
$\mathcal{A}_2(v, \tau) = -\int_{S^1} v^*\lambda + \tau \int_0^1 e^r\,dt - \tau$. -/
def actionTwo (α : SmoothForm I M ℝ 1) (v : SymplectizationLoop I M) (τ : ℝ) : ℝ :=
  -symplectizationAreaIntegral α v + τ * loopExpMean v - τ

theorem actionTwo_def (α : SmoothForm I M ℝ 1) (v : SymplectizationLoop I M) (τ : ℝ) :
    actionTwo α v τ = -symplectizationAreaIntegral α v + τ * loopExpMean v - τ := (rfl)

/-- The constrained Rabinowitz action functional $\mathcal{A}_3(v) = -\int_{S^1} v^*\lambda$. -/
def actionThree (α : SmoothForm I M ℝ 1) (v : SymplectizationLoop I M) : ℝ :=
  -symplectizationAreaIntegral α v

theorem actionThree_def (α : SmoothForm I M ℝ 1) (v : SymplectizationLoop I M) :
    actionThree α v = -symplectizationAreaIntegral α v := (rfl)

/-- Scaling identity relating $\mathcal{A}_1$ to $\mathcal{A}_3 \circ \Pi$:
$\mathcal{A}_1(v) = \left(\int_0^1 e^r\,dt\right) \mathcal{A}_3(\Pi(v)) +
h\!\left(\int_0^1 e^r\,dt\right)$. -/
theorem actionOne_eq_expMean_mul_actionThree (α : SmoothForm I M ℝ 1)
    (v : SymplectizationLoop I M) :
    actionOne α v =
      loopExpMean v * actionThree α (loopProj v) + vShapedFunction (loopExpMean v) := by
  rw [actionOne_eq, actionThree_def, symplectizationAreaIntegral_loopProj]
  have hne : loopExpMean v ≠ 0 := (loopExpMean_pos v).ne'
  field_simp

end ActionFunctionals

end Papers.arxiv_2206_06735
