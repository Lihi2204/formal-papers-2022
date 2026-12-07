module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Wachsmuth, "A topological
   derivative-based algorithm to solve optimal control problems with $L^0(\Omega)$ control
   cost", arXiv:2211.12246 (v7), https://arxiv.org/abs/2211.12246, DOI:
   https://doi.org/10.46298/jnsao-2024-12366. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Measure.MeasureAlgebra
public import Papers.arxiv_2211_12246.ValueFunction

import PaperLib.Analysis.Variational.Ekeland
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Topological Derivatives, Necessary Optimality, Ekeland Principle & Error Estimate

Section 4 of `arXiv:2211.12246v7`: topological perturbation quotients and derivatives of the value
function $J(B)$, almost-everywhere existence and explicit formula via `thm_exp_valuef` and the
Lebesgue differentiation theorem (`thm_top_der`), first-order necessary optimality conditions
(`thm_opt_con`), Ekeland's variational principle on the complete metric space of measurable subsets
(Remark 4.4, Eqs. (4.2)–(4.3)), and the optimality-defect error estimate (Corollary 4.5).

## Main declarations

- `Papers.arxiv_2211_12246.topSign`, `Papers.arxiv_2211_12246.topPerturb`,
  `Papers.arxiv_2211_12246.topDerivQuotient`, `Papers.arxiv_2211_12246.HasTopDerivAt`,
  `Papers.arxiv_2211_12246.topDeriv`: topological sign $\sigma(B, x)$, ball inclusion/exclusion
  perturbations $B \cup B_r(x)$ / $B \setminus B_r(x)$, difference quotients, convergence
  predicate, and `limUnder` topological derivative $DJ(B)(x)$.
- `Papers.arxiv_2211_12246.hasTopDerivAt_of_valueFunc_expansion`,
  `Papers.arxiv_2211_12246.thm_top_der` (`thm_top_der`),
  `Papers.arxiv_2211_12246.topDeriv_ae_eq`: abstract expansion-to-topological-derivative bridge
  and almost-everywhere existence and formula $DJ(B)(x) = \sigma(B, x)(\beta(x) + \bar{H}(p_B(x)))$
  under `(A1)`–`(A6)` for $d \ge 1$.
- `Papers.arxiv_2211_12246.IsShapeOptimal` (Eq. (1.6)),
  `Papers.arxiv_2211_12246.isShapeOptimal_iff_forall_subset`,
  `Papers.arxiv_2211_12246.nonneg_of_isShapeOptimal_of_hasTopDerivAt`,
  `Papers.arxiv_2211_12246.thm_opt_con` (`thm_opt_con`): shape optimality, equivalence with
  minimization over Borel subsets $A \subseteq \Omega$, and necessary optimality condition
  $DJ(B)(x) \ge 0$ a.e. on $\Omega$.
- `Papers.arxiv_2211_12246.valueFuncOnAlg`,
  `Papers.arxiv_2211_12246.lowerSemicontinuous_valueFuncOnAlg_of_expJ`,
  `Papers.arxiv_2211_12246.lowerSemicontinuous_valueFuncOnAlg_of_isStronglyConvexCost`,
  `Papers.arxiv_2211_12246.continuous_valueFuncOnAlg_of_expansion`,
  `Papers.arxiv_2211_12246.exists_ekeland_approx_solution` (Eqs. (4.2)–(4.3)),
  `Papers.arxiv_2211_12246.exists_ekeland_approx_topDeriv`: quotient lift of $J$ to
  `MeasureAlgebra (volume.restrict Ω)` and Ekeland $\varepsilon$-minimizers satisfying
  $DJ(B_\varepsilon)(x) \ge -\varepsilon$ a.e.
- `Papers.arxiv_2211_12246.defectDelta`,
  `Papers.arxiv_2211_12246.lem_error_est_general`,
  `Papers.arxiv_2211_12246.lem_error_est` (`lem_error_est`): optimality defect $\delta_A$ and
  quantitative suboptimality / state-control error bounds.

## Source correspondence

Corresponds to `top.tex` (`arXiv:2211.12246v7`), Section 4:
- Definition 4.1 (`top.tex:818–829`): `topSign`, `topPerturb`, `topDerivQuotient`,
  `HasTopDerivAt`, `topDeriv`
- Theorem 4.2 (`top.tex:833–849`): `thm_top_der`, `topDeriv_ae_eq`
- Theorem 4.3 (`top.tex:882–896`): `thm_opt_con`
- Remark 4.4, Eqs. (4.2)–(4.3) (`top.tex:902–933`): `exists_ekeland_approx_solution`,
  `exists_ekeland_approx_topDeriv`
- Corollary 4.5 (`top.tex:937–954`): `defectDelta`, `lem_error_est_general`, `lem_error_est`

## Formalization notes

- In Corollary 4.5 (`top.tex:937–954`), the header lists only `(A1)`–`(A3)` and `(A6)`
  while omitting `(A4)`/`(A4')` and `(A5)`/`(A5')`, and line 943 writes $-\int_\Omega (DJ(B))^-$
  instead of $-\int_\Omega (DJ(A))^-$. Without `(A4)` or `(A4')`, $\bar{H}(p_A)$ can equal $-\infty$
  a.e. on $\Omega$ and $DJ(A)$ need not exist anywhere (compiled counterexample
  `lem_error_est_counterexample` in `BinaryAndExamples.lean`); `lem_error_est` includes `(A4)` and
  `(A5)` (and `lem_error_est_nsc` in `NonStronglyConvex.lean` covers `(A4')` and `(A5')`),
  documented under `## Formalization Notes` in `README.md`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal symmDiff InnerProductSpace

namespace Papers.arxiv_2211_12246

section PerturbationAndQuotient

/-- Topological sign $\sigma(B, x)$ (`top.tex:843–847`): $1 - 2 \chi_B(x)$, equal to $-1$ if
$x \in B$ and $+1$ if $x \notin B$. -/
def topSign {E : Type*} (B : Set E) (x : E) : ℝ :=
  1 - 2 * charFun B x

/-- Definitional unfolding of `topSign`. -/
theorem topSign_def {E : Type*} (B : Set E) (x : E) :
    topSign B x = 1 - 2 * charFun B x := by rfl

/-- `topSign B x = -1` when `x ∈ B`. -/
@[simp, grind =]
theorem topSign_of_mem {E : Type*} {B : Set E} {x : E} (hx : x ∈ B) :
    topSign B x = -1 := by
  rw [topSign_def, charFun_of_mem hx]; ring

/-- `topSign B x = 1` when `x ∉ B`. -/
@[simp, grind =]
theorem topSign_of_notMem {E : Type*} {B : Set E} {x : E} (hx : x ∉ B) :
    topSign B x = 1 := by
  rw [topSign_def, charFun_of_notMem hx]; ring

/-- `|topSign B x| = 1` for all `x`. -/
@[simp]
theorem abs_topSign {E : Type*} (B : Set E) (x : E) : |topSign B x| = 1 := by
  by_cases hx : x ∈ B <;> simp [hx]

/-- `(topSign B x)^2 = 1` for all `x`. -/
@[simp]
theorem topSign_sq {E : Type*} (B : Set E) (x : E) : topSign B x ^ 2 = 1 := by
  by_cases hx : x ∈ B <;> simp [hx]

/-- `(topSign B x) * (topSign B x) = 1` for all `x`. -/
theorem topSign_mul_self {E : Type*} (B : Set E) (x : E) :
    topSign B x * topSign B x = 1 := by
  by_cases hx : x ∈ B <;> simp [hx]

/-- Signed-to-absolute characteristic identity (`top.tex:1294`):
`(charFun A x - charFun B x) * topSign B x = |charFun A x - charFun B x|`. -/
theorem charFun_sub_mul_topSign_eq_abs {E : Type*} (A B : Set E) (x : E) :
    (charFun A x - charFun B x) * topSign B x = |charFun A x - charFun B x| := by
  by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;> simp [hxA, hxB]

/-- Elementary topological perturbation $A(x, r)$ (`top.tex:820–827`, `851`, `872`):
$B \setminus B_r(x)$ if $x \in B$, and $B \cup B_r(x)$ if $x \notin B$. -/
def topPerturb {d : ℕ} (B : Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  (B \ Metric.ball x r) ∪ {y ∈ Metric.ball x r | x ∉ B}

/-- Definitional unfolding of `topPerturb`. -/
theorem topPerturb_def {d : ℕ} (B : Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    topPerturb B x r = (B \ Metric.ball x r) ∪ {y ∈ Metric.ball x r | x ∉ B} := by rfl

/-- `topPerturb B x r = B \ ball x r` when `x ∈ B`. -/
theorem topPerturb_of_mem {d : ℕ} {B : Set (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ B) (r : ℝ) :
    topPerturb B x r = B \ Metric.ball x r := by
  ext y; simp [topPerturb_def, hx]

/-- `topPerturb B x r = B ∪ ball x r` when `x ∉ B`. -/
theorem topPerturb_of_notMem {d : ℕ} {B : Set (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ B) (r : ℝ) :
    topPerturb B x r = B ∪ Metric.ball x r := by
  ext y
  simp only [topPerturb_def, Set.mem_union, Set.mem_sdiff, mem_ofPred_eq, hx,
    not_false_eq_true, and_true]
  tauto

/-- Null-measurability of `topPerturb B x r` whenever `B` is null-measurable on `μ`. -/
theorem nullMeasurableSet_topPerturb {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))}
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : NullMeasurableSet B μ)
    (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    NullMeasurableSet (topPerturb B x r) μ := by
  by_cases hx : x ∈ B
  · rw [topPerturb_of_mem hx]
    exact hB.diff measurableSet_ball.nullMeasurableSet
  · rw [topPerturb_of_notMem hx]
    exact hB.union measurableSet_ball.nullMeasurableSet

/-- Pointwise formula for `charFun (topPerturb B x r) y - charFun B y` when `x ∈ B`. -/
theorem charFun_topPerturb_sub_of_mem {d : ℕ} {B : Set (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ B) (r : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    charFun (topPerturb B x r) y - charFun B y =
      -(B ∩ Metric.ball x r).indicator (fun _ ↦ (1 : ℝ)) y := by
  rw [topPerturb_of_mem hx]
  by_cases hyB : y ∈ B <;> by_cases hyr : y ∈ Metric.ball x r <;> simp [hyB, hyr]

/-- Pointwise formula for `charFun (topPerturb B x r) y - charFun B y` when `x ∉ B`. -/
theorem charFun_topPerturb_sub_of_notMem {d : ℕ} {B : Set (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ B) (r : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    charFun (topPerturb B x r) y - charFun B y =
      (Bᶜ ∩ Metric.ball x r).indicator (fun _ ↦ (1 : ℝ)) y := by
  rw [topPerturb_of_notMem hx]
  by_cases hyB : y ∈ B <;> by_cases hyr : y ∈ Metric.ball x r <;> simp [hyB, hyr]

/-- The symmetric difference `topPerturb B x r ∆ B` is always contained in `ball x r`. -/
theorem topPerturb_symmDiff_subset_ball {d : ℕ} (B : Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    topPerturb B x r ∆ B ⊆ Metric.ball x r := by
  intro y hy
  by_cases hx : x ∈ B
  · rw [topPerturb_of_mem hx] at hy
    rcases hy with ⟨⟨hyB, _⟩, hnotB⟩ | ⟨hyB, hnot⟩
    · exact (hnotB hyB).elim
    · by_contra hnr
      exact hnot ⟨hyB, hnr⟩
  · rw [topPerturb_of_notMem hx] at hy
    rcases hy with ⟨hyB | hyr, hnotB⟩ | ⟨hyB, hnot⟩
    · exact (hnotB hyB).elim
    · exact hyr
    · exact (hnot (Or.inl hyB)).elim

/-- Measure bound `(volume.restrict Ω).real (topPerturb B x r ∆ B) ≤ volume.real (ball x r)`. -/
theorem measureReal_topPerturb_symmDiff_le_ball {d : ℕ}
    (Ω B : Set (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    (volume.restrict Ω).real (topPerturb B x r ∆ B) ≤ volume.real (Metric.ball x r) := by
  have hle1 : (volume.restrict Ω) (topPerturb B x r ∆ B) ≤
      (volume.restrict Ω) (Metric.ball x r) :=
    measure_mono (topPerturb_symmDiff_subset_ball B x r)
  have hle2 : (volume.restrict Ω) (Metric.ball x r) ≤ volume (Metric.ball x r) :=
    Measure.restrict_apply_le Ω (Metric.ball x r)
  exact ENNReal.toReal_mono measure_ball_lt_top.ne (hle1.trans hle2)

/-- Topological difference quotient `(J(topPerturb B x r) - J(B)) / |B_r(x)|`
(`top.tex:821–827`). -/
def topDerivQuotient {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y) (yd : Y)
    (g : ℝ → EReal) (β : EuclideanSpace ℝ (Fin d) → ℝ)
    (B : Set (EuclideanSpace ℝ (Fin d))) (hB : NullMeasurableSet B (volume.restrict Ω))
    (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) : ℝ :=
  (valueFunc Ω S yd g β (topPerturb B x r) (nullMeasurableSet_topPerturb hB x r) -
    valueFunc Ω S yd g β B hB) / volume.real (Metric.ball x r)

/-- Definitional unfolding of `topDerivQuotient`. -/
theorem topDerivQuotient_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y) (yd : Y)
    (g : ℝ → EReal) (β : EuclideanSpace ℝ (Fin d) → ℝ)
    (B : Set (EuclideanSpace ℝ (Fin d))) (hB : NullMeasurableSet B (volume.restrict Ω))
    (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    topDerivQuotient Ω S yd g β B hB x r =
      (valueFunc Ω S yd g β (topPerturb B x r) (nullMeasurableSet_topPerturb hB x r) -
        valueFunc Ω S yd g β B hB) / volume.real (Metric.ball x r) := by rfl

/-- Predicate stating that $J$ has topological derivative `v` at `(B, x)` (`top.tex:818–829`), i.e.,
`topDerivQuotient ... r → v` as `r ↘ 0`. -/
def HasTopDerivAt {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y) (yd : Y)
    (g : ℝ → EReal) (β : EuclideanSpace ℝ (Fin d) → ℝ)
    (B : Set (EuclideanSpace ℝ (Fin d))) (hB : NullMeasurableSet B (volume.restrict Ω))
    (x : EuclideanSpace ℝ (Fin d)) (v : ℝ) : Prop :=
  Tendsto (topDerivQuotient Ω S yd g β B hB x) (𝓝[>] 0) (𝓝 v)

/-- Definitional characterization of `HasTopDerivAt`. -/
@[simp, grind =]
theorem hasTopDerivAt_iff {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y} {yd : Y}
    {g : ℝ → EReal} {β : EuclideanSpace ℝ (Fin d) → ℝ}
    {B : Set (EuclideanSpace ℝ (Fin d))} {hB : NullMeasurableSet B (volume.restrict Ω)}
    {x : EuclideanSpace ℝ (Fin d)} {v : ℝ} :
    HasTopDerivAt Ω S yd g β B hB x v ↔
      Tendsto (topDerivQuotient Ω S yd g β B hB x) (𝓝[>] 0) (𝓝 v) := Iff.rfl

/-- Value of the topological derivative $DJ(B)(x)$ (`top.tex:821`), defined via `limUnder (𝓝[>] 0)`.
Equals `v` whenever `HasTopDerivAt Ω S yd g β B hB x v` holds. -/
def topDeriv {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y) (yd : Y)
    (g : ℝ → EReal) (β : EuclideanSpace ℝ (Fin d) → ℝ)
    (B : Set (EuclideanSpace ℝ (Fin d))) (hB : NullMeasurableSet B (volume.restrict Ω))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  limUnder (𝓝[>] (0 : ℝ)) (topDerivQuotient Ω S yd g β B hB x)

/-- Definitional unfolding of `topDeriv`. -/
theorem topDeriv_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y) (yd : Y)
    (g : ℝ → EReal) (β : EuclideanSpace ℝ (Fin d) → ℝ)
    (B : Set (EuclideanSpace ℝ (Fin d))) (hB : NullMeasurableSet B (volume.restrict Ω))
    (x : EuclideanSpace ℝ (Fin d)) :
    topDeriv Ω S yd g β B hB x =
      limUnder (𝓝[>] (0 : ℝ)) (topDerivQuotient Ω S yd g β B hB x) := by rfl

/-- If `HasTopDerivAt` holds with value `v`, then `topDeriv` equals `v`. -/
theorem HasTopDerivAt.topDeriv_eq {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y} {yd : Y}
    {g : ℝ → EReal} {β : EuclideanSpace ℝ (Fin d) → ℝ}
    {B : Set (EuclideanSpace ℝ (Fin d))} {hB : NullMeasurableSet B (volume.restrict Ω)}
    {x : EuclideanSpace ℝ (Fin d)} {v : ℝ}
    (h : HasTopDerivAt Ω S yd g β B hB x v) :
    topDeriv Ω S yd g β B hB x = v :=
  h.limUnder_eq

end PerturbationAndQuotient

section ExistenceAndFormula

/-- For $d \ge 1$, `volume.real (ball x r) → 0` as `r ↘ 0`. -/
theorem tendsto_volume_real_ball_nhdsWithin_zero {d : ℕ} [NeZero d]
    (x : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun r : ℝ ↦ volume.real (Metric.ball x r)) (𝓝[>] 0) (𝓝 0) := by
  let _ : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (NeZero.pos d)
  let ωd : ℝ := Real.sqrt Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1)
  have hω_nn : 0 ≤ ωd := div_nonneg (pow_nonneg (Real.sqrt_nonneg _) _)
    (Real.Gamma_pos_of_pos (by positivity)).le
  have heq : ∀ᶠ r in 𝓝[>] (0 : ℝ), volume.real (Metric.ball x r) = r ^ d * ωd := by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    rw [measureReal_def, EuclideanSpace.volume_ball (Fin d) x r, Fintype.card_fin,
      ENNReal.toReal_mul, ← ENNReal.ofReal_pow hr.le, ENNReal.toReal_ofReal (pow_nonneg hr.le d),
      ENNReal.toReal_ofReal hω_nn]
  have hcont : Continuous (fun r : ℝ ↦ r ^ d * ωd) := (continuous_pow d).mul continuous_const
  have hlim0 : Tendsto (fun r : ℝ ↦ r ^ d * ωd) (𝓝[>] 0) (𝓝 0) := by
    have h0 : (0 : ℝ) ^ d * ωd = 0 := by rw [zero_pow (NeZero.ne d), zero_mul]
    simpa only [h0] using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  exact hlim0.congr' (heq.mono fun _ hr ↦ hr.symm)

private lemma integral_charFun_topPerturb_sub_mul_of_mem {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {B : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ B) (r : ℝ) :
    ∫ y, (charFun (topPerturb B x r) y - charFun B y) * f y ∂(volume.restrict Ω) =
      - ∫ y in Metric.ball x r ∩ Ω, B.indicator f y ∂volume := by
  have hball_m : MeasurableSet (Metric.ball x r) := measurableSet_ball
  have hcongr : (fun y ↦ (charFun (topPerturb B x r) y - charFun B y) * f y) =
      fun y ↦ -((Metric.ball x r).indicator (B.indicator f) y) := by
    ext y
    rw [charFun_topPerturb_sub_of_mem hx]
    by_cases hyB : y ∈ B <;> by_cases hyr : y ∈ Metric.ball x r <;> simp [hyB, hyr]
  rw [hcongr, integral_neg, integral_indicator hball_m, Measure.restrict_restrict hball_m]

private lemma integral_charFun_topPerturb_sub_mul_of_notMem {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {B : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∉ B) (r : ℝ) :
    ∫ y, (charFun (topPerturb B x r) y - charFun B y) * f y ∂(volume.restrict Ω) =
      ∫ y in Metric.ball x r ∩ Ω, Bᶜ.indicator f y ∂volume := by
  have hball_m : MeasurableSet (Metric.ball x r) := measurableSet_ball
  have hcongr : (fun y ↦ (charFun (topPerturb B x r) y - charFun B y) * f y) =
      fun y ↦ (Metric.ball x r).indicator (Bᶜ.indicator f) y := by
    ext y
    rw [charFun_topPerturb_sub_of_notMem hx]
    by_cases hyB : y ∈ B <;> by_cases hyr : y ∈ Metric.ball x r <;> simp [hyB, hyr]
  rw [hcongr, integral_indicator hball_m, Measure.restrict_restrict hball_m]

/-- **Reusable expansion-to-topological-derivative theorem**: if $J(A) - J(B)$ admits the
first-order integral expansion against $f \in L^1(\Omega)$ with remainder
$O(|A \triangle B|^{1 + \nu})$ for some $\nu > 0$, then for almost every $x \in \Omega$ ($d \ge 1$),
the topological derivative at $(B, x)$ exists and equals $\sigma(B, x) f(x)$. -/
theorem hasTopDerivAt_of_valueFunc_expansion {d : ℕ} [NeZero d]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsFiniteLebesgueSet Ω)
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y} {yd : Y}
    {g : ℝ → EReal} {β : EuclideanSpace ℝ (Fin d) → ℝ}
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : NullMeasurableSet B (volume.restrict Ω))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Integrable f (volume.restrict Ω))
    {C ν : ℝ} (hC : 0 ≤ C) (hν : 0 < ν)
    (hexp : ∀ (A : Set (EuclideanSpace ℝ (Fin d)))
      (hA : NullMeasurableSet A (volume.restrict Ω)),
      |valueFunc Ω S yd g β A hA - valueFunc Ω S yd g β B hB -
          ∫ y, (charFun A y - charFun B y) * f y ∂(volume.restrict Ω)| ≤
        C * ((volume.restrict Ω).real (A ∆ B)) ^ (1 + ν)) :
    ∀ᵐ x ∂(volume.restrict Ω), HasTopDerivAt Ω S yd g β B hB x (topSign B x * f x) := by
  let μ_vol := volume.restrict Ω
  have hfB : Integrable (B.indicator f) μ_vol := hf.indicator₀ hB
  have hfBc : Integrable (Bᶜ.indicator f) μ_vol := hf.indicator₀ hB.compl
  filter_upwards [ae_tendsto_average_ball_inter_domain hΩ hfB,
    ae_tendsto_average_ball_inter_domain hΩ hfBc] with x hlimB hlimBc
  rw [hasTopDerivAt_iff]
  let avg : ℝ → ℝ := fun r ↦
    (∫ y, (charFun (topPerturb B x r) y - charFun B y) * f y ∂μ_vol) /
      volume.real (Metric.ball x r)
  have havg_lim : Tendsto avg (𝓝[>] 0) (𝓝 (topSign B x * f x)) := by
    by_cases hx : x ∈ B
    · have htarget : topSign B x * f x = -(B.indicator f x) := by
        rw [topSign_of_mem hx, indicator_of_mem hx]; ring
      rw [htarget]
      refine (hlimB.neg).congr fun r ↦ ?_
      dsimp only [avg, μ_vol]
      rw [integral_charFun_topPerturb_sub_mul_of_mem hx r, neg_div]
    · have hxc : x ∈ Bᶜ := hx
      have htarget : topSign B x * f x = Bᶜ.indicator f x := by
        rw [topSign_of_notMem hx, indicator_of_mem hxc, one_mul]
      rw [htarget]
      refine hlimBc.congr fun r ↦ ?_
      dsimp only [avg, μ_vol]
      rw [integral_charFun_topPerturb_sub_mul_of_notMem hx r]
  have herr_lim : Tendsto (fun r : ℝ ↦ C * (volume.real (Metric.ball x r)) ^ ν)
      (𝓝[>] 0) (𝓝 0) := by
    have hpow := (tendsto_volume_real_ball_nhdsWithin_zero x).rpow_const (Or.inr hν.le)
    rw [Real.zero_rpow hν.ne'] at hpow
    simpa only [mul_zero] using hpow.const_mul C
  have hdiff_bound : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ‖topDerivQuotient Ω S yd g β B hB x r - avg r‖ ≤
        C * (volume.real (Metric.ball x r)) ^ ν := by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    have hvol_pos : 0 < volume.real (Metric.ball x r) :=
      ENNReal.toReal_pos (measure_ball_pos volume x hr).ne' measure_ball_lt_top.ne
    have hA_nm := nullMeasurableSet_topPerturb hB x r
    have hexp_r := hexp (topPerturb B x r) hA_nm
    have hm_le := measureReal_topPerturb_symmDiff_le_ball Ω B x r
    have hrpow_le : (μ_vol.real (topPerturb B x r ∆ B)) ^ (1 + ν) ≤
        (volume.real (Metric.ball x r)) ^ (1 + ν) :=
      Real.rpow_le_rpow measureReal_nonneg hm_le (by linarith)
    have hnum_le : |valueFunc Ω S yd g β (topPerturb B x r) hA_nm -
          valueFunc Ω S yd g β B hB -
          ∫ y, (charFun (topPerturb B x r) y - charFun B y) * f y ∂μ_vol| ≤
        C * (volume.real (Metric.ball x r)) ^ (1 + ν) :=
      hexp_r.trans (mul_le_mul_of_nonneg_left hrpow_le hC)
    have hquot_eq : topDerivQuotient Ω S yd g β B hB x r - avg r =
        (valueFunc Ω S yd g β (topPerturb B x r) hA_nm - valueFunc Ω S yd g β B hB -
          ∫ y, (charFun (topPerturb B x r) y - charFun B y) * f y ∂μ_vol) /
          volume.real (Metric.ball x r) := by
      dsimp only [topDerivQuotient, avg, μ_vol]
      ring
    rw [Real.norm_eq_abs, hquot_eq, abs_div, abs_of_pos hvol_pos, div_le_iff₀ hvol_pos]
    calc |valueFunc Ω S yd g β (topPerturb B x r) hA_nm - valueFunc Ω S yd g β B hB -
            ∫ y, (charFun (topPerturb B x r) y - charFun B y) * f y ∂μ_vol|
        ≤ C * (volume.real (Metric.ball x r)) ^ (1 + ν) := hnum_le
      _ = C * ((volume.real (Metric.ball x r)) ^ (1 : ℝ) *
            (volume.real (Metric.ball x r)) ^ ν) := by
          rw [Real.rpow_add hvol_pos]
      _ = C * (volume.real (Metric.ball x r)) ^ ν * volume.real (Metric.ball x r) := by
          rw [Real.rpow_one]; ring
  have hsub0 : Tendsto (fun r ↦ topDerivQuotient Ω S yd g β B hB x r - avg r)
      (𝓝[>] 0) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr <|
      squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hdiff_bound herr_lim
  simpa only [add_zero] using (havg_lim.add hsub0).congr fun r ↦ by ring

/-- **Existence and formula for the topological derivative** (Theorem 4.2, `top.tex:833–849`): under
`(A1)`–`(A6)` for $d \ge 1$, for any measurable $B \subset \Omega$ and solution $(u_B, y_B, p_B)$
of $(P_B)$, for almost every $x \in \Omega$ the topological derivative $DJ(B)(x)$ exists and is
given by $DJ(B)(x) = \sigma(B, x) (\beta(x) + \bar{H}(p_B(x)))$. -/
theorem thm_top_der {d : ℕ} [NeZero d] {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsFiniteLebesgueSet Ω)
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y} {yd : Y}
    {g : ℝ → EReal} (hg : IsAdmissibleCost g) {μ : ℝ} (hμ : IsStronglyConvexCost g μ)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hS : HasSmoothingOperator S yd q)
    {β : EuclideanSpace ℝ (Fin d) → ℝ} (hβ : Integrable β (volume.restrict Ω))
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : NullMeasurableSet B (volume.restrict Ω))
    {uB : Lp ℝ 2 (volume.restrict Ω)} (hminB : IsSubproblemMin Ω S yd g β B hB uB) :
    ∀ᵐ x ∂(volume.restrict Ω),
      HasTopDerivAt Ω S yd g β B hB x
        (topSign B x * (β x + (minHamiltonian g (adjointOf Ω S yd B hB uB x)).toReal)) := by
  have hbarH_int :=
    integrable_minHamiltonian_of_isStrongConvexCost hΩ (S := S) (yd := yd) hg hμ hB uB
  have hf_int : Integrable
      (fun y ↦ β y + (minHamiltonian g (adjointOf Ω S yd B hB uB y)).toReal)
      (volume.restrict Ω) :=
    hβ.add hbarH_int
  let ν : ℝ := (1 / 2 : ℝ) - 3 * (q⁻¹).toReal
  have hν_pos : 0 < ν := by
    dsimp only [ν]
    have hqinv : (q⁻¹).toReal < 1 / 6 := by
      rcases eq_or_ne q ⊤ with rfl | _
      · simp
      · have hlt : (6 : ℝ≥0∞) < q := hS.six_lt_q
        have h6 : ((6 : ℝ≥0∞)⁻¹).toReal = 1 / 6 := by simp [one_div]
        have hq0 : q ≠ 0 := (lt_trans (by norm_num) hlt).ne'
        rw [← h6, ENNReal.toReal_lt_toReal (ENNReal.inv_ne_top.mpr hq0) (by simp)]
        exact ENNReal.inv_lt_inv.mpr hlt
    linarith
  have hexp_eq : 1 + ν = 3 * ((1 / 2 : ℝ) - (q⁻¹).toReal) := by dsimp only [ν]; ring
  have hC_nn : 0 ≤ boundP hS μ * stabilityConstK hS μ :=
    mul_nonneg (boundP_pos hS μ).le (stabilityConstK_pos hS hμ.mu_pos).le
  refine hasTopDerivAt_of_valueFunc_expansion hΩ hB hf_int hC_nn hν_pos fun A hA ↦ ?_
  obtain ⟨uA, hminA, -⟩ := (existsUnique_subproblemMin hg hμ hA (S := S) (yd := yd) (β := β)).1
  have hexp := thm_exp_valuef hΩ hg hμ hS hβ hA hB hminA hminB
  have hnn1 : 0 ≤ (μ / 2 : ℝ) * (∫ y in A ∩ B, (uB y - uA y) ^ 2 ∂(volume.restrict Ω)) :=
    mul_nonneg (div_nonneg hμ.mu_pos.le zero_le_two) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hnn2 : 0 ≤ (1 / 2 : ℝ) * ‖stateOf Ω S B hB uB - stateOf Ω S A hA uA‖ ^ 2 :=
    mul_nonneg (by norm_num) (sq_nonneg _)
  rw [hexp_eq]
  linarith

/-- Almost-everywhere evaluation of `topDeriv` under `(A1)`–`(A6)` for $d \ge 1$. -/
theorem topDeriv_ae_eq {d : ℕ} [NeZero d] {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsFiniteLebesgueSet Ω)
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y} {yd : Y}
    {g : ℝ → EReal} (hg : IsAdmissibleCost g) {μ : ℝ} (hμ : IsStronglyConvexCost g μ)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hS : HasSmoothingOperator S yd q)
    {β : EuclideanSpace ℝ (Fin d) → ℝ} (hβ : Integrable β (volume.restrict Ω))
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : NullMeasurableSet B (volume.restrict Ω))
    {uB : Lp ℝ 2 (volume.restrict Ω)} (hminB : IsSubproblemMin Ω S yd g β B hB uB) :
    ∀ᵐ x ∂(volume.restrict Ω),
      topDeriv Ω S yd g β B hB x =
        topSign B x * (β x + (minHamiltonian g (adjointOf Ω S yd B hB uB x)).toReal) := by
  filter_upwards [thm_top_der hΩ hg hμ hS hβ hB hminB] with x hx
  exact hx.topDeriv_eq

end ExistenceAndFormula

section OptimalityAndEkeland

/-- Global shape optimality (1.6) (`top.tex:172–174`): $B$ minimizes `valueFunc` over all
Lebesgue-measurable subsets $A \subset \Omega$. -/
def IsShapeOptimal {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y) (yd : Y)
    (g : ℝ → EReal) (β : EuclideanSpace ℝ (Fin d) → ℝ)
    (B : Set (EuclideanSpace ℝ (Fin d))) (hB : NullMeasurableSet B (volume.restrict Ω)) : Prop :=
  ∀ (A : Set (EuclideanSpace ℝ (Fin d))) (hA : NullMeasurableSet A (volume.restrict Ω)),
    valueFunc Ω S yd g β B hB ≤ valueFunc Ω S yd g β A hA

/-- Definitional characterization of `IsShapeOptimal`. -/
@[simp, grind =]
theorem isShapeOptimal_iff {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y} {yd : Y}
    {g : ℝ → EReal} {β : EuclideanSpace ℝ (Fin d) → ℝ}
    {B : Set (EuclideanSpace ℝ (Fin d))} {hB : NullMeasurableSet B (volume.restrict Ω)} :
    IsShapeOptimal Ω S yd g β B hB ↔
      ∀ (A : Set (EuclideanSpace ℝ (Fin d))) (hA : NullMeasurableSet A (volume.restrict Ω)),
        valueFunc Ω S yd g β B hB ≤ valueFunc Ω S yd g β A hA := Iff.rfl

/-- Under `(A1)`, `IsShapeOptimal` is equivalent to minimizing `valueFunc` over all
Borel-measurable subsets `A ⊆ Ω` (`top.tex:172–173`, `301`). -/
theorem isShapeOptimal_iff_forall_subset {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsFiniteLebesgueSet Ω)
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y} {yd : Y}
    {g : ℝ → EReal} {β : EuclideanSpace ℝ (Fin d) → ℝ}
    {B : Set (EuclideanSpace ℝ (Fin d))} {hB : NullMeasurableSet B (volume.restrict Ω)} :
    IsShapeOptimal Ω S yd g β B hB ↔
      ∀ A ⊆ Ω, (hA : MeasurableSet A) →
        valueFunc Ω S yd g β B hB ≤ valueFunc Ω S yd g β A hA.nullMeasurableSet := by
  refine ⟨fun hopt A _ hA ↦ hopt A hA.nullMeasurableSet, fun hopt A hA ↦ ?_⟩
  obtain ⟨A₀, _, hA₀_meas, hA₀_ae⟩ := hA.exists_measurable_subset_ae_eq
  obtain ⟨Ω₀, hΩ₀_sub, hΩ₀_meas, hΩ₀_ae⟩ := hΩ.nullMeasurable.exists_measurable_subset_ae_eq
  let A' : Set (EuclideanSpace ℝ (Fin d)) := A₀ ∩ Ω₀
  have hA'_sub : A' ⊆ Ω := inter_subset_right.trans hΩ₀_sub
  have hA'_meas : MeasurableSet A' := hA₀_meas.inter hΩ₀_meas
  have hΩ₀_mem : ∀ᵐ x ∂(volume.restrict Ω), x ∈ Ω₀ := by
    rw [← Measure.restrict_congr_set hΩ₀_ae]
    exact ae_restrict_mem hΩ₀_meas
  have hA'_ae : A' =ᵐ[volume.restrict Ω] A := by
    filter_upwards [hA₀_ae.mem_iff, hΩ₀_mem] with x hxA hxΩ₀
    exact ⟨fun hx ↦ hxA.mp hx.1, fun hx ↦ ⟨hxA.mpr hx, hxΩ₀⟩⟩
  have hle := hopt A' hA'_sub hA'_meas
  rwa [valueFunc_congr_ae S yd g β hA'_meas.nullMeasurableSet hA hA'_ae] at hle

/-- Pointwise necessary optimality condition: if $B$ is shape-optimal and $J$ has topological
derivative $v$ at $(B, x)$, then $0 \le v$. -/
theorem nonneg_of_isShapeOptimal_of_hasTopDerivAt {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y} {yd : Y}
    {g : ℝ → EReal} {β : EuclideanSpace ℝ (Fin d) → ℝ}
    {B : Set (EuclideanSpace ℝ (Fin d))} {hB : NullMeasurableSet B (volume.restrict Ω)}
    (hopt : IsShapeOptimal Ω S yd g β B hB)
    {x : EuclideanSpace ℝ (Fin d)} {v : ℝ}
    (hderiv : HasTopDerivAt Ω S yd g β B hB x v) : 0 ≤ v := by
  refine ge_of_tendsto hderiv ?_
  filter_upwards [self_mem_nhdsWithin] with r (_ : 0 < r)
  rw [topDerivQuotient_def]
  have hnum : 0 ≤ valueFunc Ω S yd g β (topPerturb B x r)
      (nullMeasurableSet_topPerturb hB x r) - valueFunc Ω S yd g β B hB :=
    sub_nonneg.mpr (hopt (topPerturb B x r) (nullMeasurableSet_topPerturb hB x r))
  exact div_nonneg hnum ENNReal.toReal_nonneg

/-- **Necessary optimality condition** (Theorem 4.3, `top.tex:882–896`): under `(A1)`–`(A6)`
for $d \ge 1$, if $B \subset \Omega$ is a solution of Eq. (1.6) (`top.tex:172`), then
$DJ(B)(x) \ge 0$ for almost every $x \in \Omega$ (and equivalently
$\sigma(B, x)(\beta(x) + \bar{H}(p_B(x))) \ge 0$ a.e.). -/
theorem thm_opt_con {d : ℕ} [NeZero d] {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsFiniteLebesgueSet Ω)
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y} {yd : Y}
    {g : ℝ → EReal} (hg : IsAdmissibleCost g) {μ : ℝ} (hμ : IsStronglyConvexCost g μ)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hS : HasSmoothingOperator S yd q)
    {β : EuclideanSpace ℝ (Fin d) → ℝ} (hβ : Integrable β (volume.restrict Ω))
    {B : Set (EuclideanSpace ℝ (Fin d))} (hB : NullMeasurableSet B (volume.restrict Ω))
    (hopt : IsShapeOptimal Ω S yd g β B hB) :
    (∀ᵐ x ∂(volume.restrict Ω), 0 ≤ topDeriv Ω S yd g β B hB x) ∧
      ∀ {uB : Lp ℝ 2 (volume.restrict Ω)}, IsSubproblemMin Ω S yd g β B hB uB →
        ∀ᵐ x ∂(volume.restrict Ω),
          0 ≤ topSign B x *
            (β x + (minHamiltonian g (adjointOf Ω S yd B hB uB x)).toReal) := by
  obtain ⟨uB₀, hmin₀, -⟩ :=
    (existsUnique_subproblemMin hg hμ hB (S := S) (yd := yd) (β := β)).1
  refine ⟨?_, fun {uB} hminB ↦ ?_⟩
  · filter_upwards [thm_top_der hΩ hg hμ hS hβ hB hmin₀] with x hx
    rw [hx.topDeriv_eq]
    exact nonneg_of_isShapeOptimal_of_hasTopDerivAt hopt hx
  · filter_upwards [thm_top_der hΩ hg hμ hS hβ hB hminB] with x hx
    exact nonneg_of_isShapeOptimal_of_hasTopDerivAt hopt hx

/-- Lift of the value function $J$ to the complete metric space `MeasureAlgebra (volume.restrict Ω)`
of characteristic functions (`top.tex:906`). -/
def valueFuncOnAlg {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y) (yd : Y)
    (g : ℝ → EReal) (β : EuclideanSpace ℝ (Fin d) → ℝ) :
    MeasureAlgebra (volume.restrict Ω) → ℝ :=
  Quotient.lift (fun A ↦ valueFunc Ω S yd g β A.1 A.2.nullMeasurableSet)
    fun A B hAB ↦ valueFunc_congr_ae S yd g β A.2.nullMeasurableSet B.2.nullMeasurableSet
      (measure_symmDiff_eq_zero_iff.mp hAB)

/-- Definitional unfolding of `valueFuncOnAlg`. -/
theorem valueFuncOnAlg_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y) (yd : Y)
    (g : ℝ → EReal) (β : EuclideanSpace ℝ (Fin d) → ℝ) :
    valueFuncOnAlg Ω S yd g β =
      Quotient.lift (fun A ↦ valueFunc Ω S yd g β A.1 A.2.nullMeasurableSet)
        fun A B hAB ↦ valueFunc_congr_ae S yd g β A.2.nullMeasurableSet B.2.nullMeasurableSet
          (measure_symmDiff_eq_zero_iff.mp hAB) := by rfl

/-- Evaluating `valueFuncOnAlg` on `MeasureAlgebra.mk (volume.restrict Ω) A hA`. -/
@[simp, grind =]
theorem valueFuncOnAlg_mk {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y) (yd : Y)
    (g : ℝ → EReal) (β : EuclideanSpace ℝ (Fin d) → ℝ)
    (A : Set (EuclideanSpace ℝ (Fin d))) (hA : MeasurableSet A) :
    valueFuncOnAlg Ω S yd g β (MeasureAlgebra.mk (volume.restrict Ω) A hA) =
      valueFunc Ω S yd g β A hA.nullMeasurableSet := by rfl

/-- Evaluating `valueFuncOnAlg` via a measurable representative of any null-measurable set `A`. -/
theorem valueFuncOnAlg_eq_of_ae_eq {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y) (yd : Y)
    (g : ℝ → EReal) (β : EuclideanSpace ℝ (Fin d) → ℝ)
    {A A₀ : Set (EuclideanSpace ℝ (Fin d))}
    (hA : NullMeasurableSet A (volume.restrict Ω))
    (hA₀ : MeasurableSet A₀) (hae : A₀ =ᵐ[volume.restrict Ω] A) :
    valueFuncOnAlg Ω S yd g β (MeasureAlgebra.mk (volume.restrict Ω) A₀ hA₀) =
      valueFunc Ω S yd g β A hA :=
  valueFunc_congr_ae S yd g β hA₀.nullMeasurableSet hA hae

/-- Under `(A3)` and `(A6)`, `valueFuncOnAlg` is bounded below by `-∫_Ω |β|`, and its infimum over
`MeasureAlgebra (volume.restrict Ω)` equals the infimum of `valueFunc` over all null-measurable sets
`A ⊆ Ω`. -/
theorem bddBelow_and_iInf_valueFuncOnAlg {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y) (yd : Y)
    {g : ℝ → EReal} (hg : IsAdmissibleCost g)
    {β : EuclideanSpace ℝ (Fin d) → ℝ} (hβ : Integrable β (volume.restrict Ω)) :
    BddBelow (range (valueFuncOnAlg Ω S yd g β)) ∧
      BddBelow {r : ℝ | ∃ (A : Set (EuclideanSpace ℝ (Fin d)))
        (hA : NullMeasurableSet A (volume.restrict Ω)),
        r = valueFunc Ω S yd g β A hA} ∧
      (⨅ a : MeasureAlgebra (volume.restrict Ω), valueFuncOnAlg Ω S yd g β a) =
        sInf {r : ℝ | ∃ (A : Set (EuclideanSpace ℝ (Fin d)))
          (hA : NullMeasurableSet A (volume.restrict Ω)),
          r = valueFunc Ω S yd g β A hA} := by
  let μ_vol := volume.restrict Ω
  let S_nm : Set ℝ := {r : ℝ | ∃ (A : Set (EuclideanSpace ℝ (Fin d)))
    (hA : NullMeasurableSet A μ_vol), r = valueFunc Ω S yd g β A hA}
  have hrange_eq : range (valueFuncOnAlg Ω S yd g β) = S_nm := by
    ext r
    simp only [mem_range, S_nm, mem_ofPred_eq]
    refine ⟨?_, ?_⟩
    · rintro ⟨a, rfl⟩
      induction a using MeasureAlgebra.ind with | _ A hA =>
      exact ⟨A, hA.nullMeasurableSet, rfl⟩
    · rintro ⟨A, hA, rfl⟩
      obtain ⟨A₀, -, hA₀_m, hae⟩ := hA.exists_measurable_subset_ae_eq
      refine ⟨MeasureAlgebra.mk μ_vol A₀ hA₀_m, ?_⟩
      exact valueFuncOnAlg_eq_of_ae_eq Ω S yd g β hA hA₀_m hae
  have hbdd_nm : BddBelow S_nm := by
    refine ⟨- ∫ x, |β x| ∂μ_vol, ?_⟩
    rintro _ ⟨A, hA, rfl⟩
    exact neg_lintegral_abs_beta_le_valueFunc S yd hg hβ hA
  have hbdd_alg : BddBelow (range (valueFuncOnAlg Ω S yd g β)) := hrange_eq ▸ hbdd_nm
  exact ⟨hbdd_alg, hbdd_nm, by rw [iInf, hrange_eq]⟩

/-- Lower semicontinuity of `valueFuncOnAlg` on `MeasureAlgebra (volume.restrict Ω)` from the
one-sided expansion `lem_expJ`: holds whenever every measurable set $B$ admits a subproblem
minimizer $u_B$ with $\bar{H}(p_B)$ finite a.e. and integrable (hence under both `(A4)` and
`(A4')`, without requiring `(A5)` or `(A5')`). -/
theorem lowerSemicontinuous_valueFuncOnAlg_of_expJ {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsFiniteLebesgueSet Ω)
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y} {yd : Y}
    {g : ℝ → EReal} (hg : IsAdmissibleCost g)
    {μ : ℝ} (hμ : IsStrongConvexCost g μ) (hμ_nn : 0 ≤ μ)
    {β : EuclideanSpace ℝ (Fin d) → ℝ} (hβ : Integrable β (volume.restrict Ω))
    (hsol : ∀ (B : Set (EuclideanSpace ℝ (Fin d)))
      (hB : NullMeasurableSet B (volume.restrict Ω)),
      ∃ uB : Lp ℝ 2 (volume.restrict Ω), IsSubproblemMin Ω S yd g β B hB uB ∧
        (∀ᵐ x ∂(volume.restrict Ω), minHamiltonian g (adjointOf Ω S yd B hB uB x) ≠ ⊥) ∧
        Integrable (fun x ↦ (minHamiltonian g (adjointOf Ω S yd B hB uB x)).toReal)
          (volume.restrict Ω)) :
    LowerSemicontinuous (valueFuncOnAlg Ω S yd g β) := by
  let μ_vol := volume.restrict Ω
  let _ : IsFiniteMeasure μ_vol := hΩ.isFiniteMeasure_restrict
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro c
  refine IsSeqClosed.isClosed fun seq b hseq hlim ↦ ?_
  induction b using MeasureAlgebra.ind with | _ B hB =>
  obtain ⟨uB, hminB, hnbB, hintB⟩ := hsol B hB.nullMeasurableSet
  let F : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x ↦ |β x + (minHamiltonian g (adjointOf Ω S yd B hB.nullMeasurableSet uB x)).toReal|
  have hF_int : Integrable F μ_vol := (hβ.add hintB).abs
  let An : ℕ → Set (EuclideanSpace ℝ (Fin d)) := fun n ↦ (Quotient.out (seq n)).1
  have hAn_m : ∀ n, MeasurableSet (An n) := fun n ↦ (Quotient.out (seq n)).2
  have hmk_An : ∀ n, MeasureAlgebra.mk μ_vol (An n) (hAn_m n) = seq n :=
    fun n ↦ Quotient.out_eq (seq n)
  have hmeas_zero : Tendsto (μ_vol ∘ fun n ↦ B ∆ An n) atTop (𝓝 0) := by
    have hdist : Tendsto (fun n ↦ dist (seq n) (MeasureAlgebra.mk μ_vol B hB))
        atTop (𝓝 0) := tendsto_iff_dist_tendsto_zero.mp hlim
    have h1 : ∀ n, μ_vol.real (B ∆ An n) =
        dist (seq n) (MeasureAlgebra.mk μ_vol B hB) := fun n ↦ by
      rw [← hmk_An n, MeasureAlgebra.dist_mk_mk, symmDiff_comm]
    have hreal : Tendsto (fun n ↦ μ_vol.real (B ∆ An n)) atTop (𝓝 0) :=
      hdist.congr fun n ↦ (h1 n).symm
    have hofReal := ENNReal.tendsto_ofReal hreal
    rw [ENNReal.ofReal_zero] at hofReal
    refine hofReal.congr fun n ↦ ?_
    dsimp only [Function.comp_apply, measureReal_def]
    exact ENNReal.ofReal_toReal (measure_ne_top μ_vol _)
  have hint_zero : Tendsto (fun n ↦ ∫ x in B ∆ An n, F x ∂μ_vol) atTop (𝓝 0) :=
    hF_int.tendsto_setIntegral_nhds_zero hmeas_zero
  have hbound_n : ∀ n, valueFuncOnAlg Ω S yd g β (MeasureAlgebra.mk μ_vol B hB) ≤
      c + ∫ x in B ∆ An n, F x ∂μ_vol := fun n ↦ by
    obtain ⟨uAn, hminAn, -, -⟩ := hsol (An n) (hAn_m n).nullMeasurableSet
    have hexp := lem_expJ_of_integrable hΩ hg hμ hβ hB.nullMeasurableSet (hAn_m n).nullMeasurableSet
      hminB hminAn hnbB hintB
    have hQ1 : 0 ≤ (μ / 2 : ℝ) *
        (∫ x in B ∩ An n, (uAn x - uB x) ^ 2 ∂μ_vol) :=
      mul_nonneg (div_nonneg hμ_nn zero_le_two) (integral_nonneg fun _ ↦ sq_nonneg _)
    have hQ2 : 0 ≤ (1 / 2 : ℝ) *
        ‖stateOf Ω S (An n) (hAn_m n).nullMeasurableSet uAn -
          stateOf Ω S B hB.nullMeasurableSet uB‖ ^ 2 :=
      mul_nonneg (by norm_num) (sq_nonneg _)
    have hint_le : ∫ x, (charFun B x - charFun (An n) x) *
          (β x + (minHamiltonian g
            (adjointOf Ω S yd B hB.nullMeasurableSet uB x)).toReal) ∂μ_vol ≤
        ∫ x in B ∆ An n, F x ∂μ_vol := by
      have hi1 : Integrable (fun x ↦ (charFun B x - charFun (An n) x) *
          (β x + (minHamiltonian g
            (adjointOf Ω S yd B hB.nullMeasurableSet uB x)).toReal)) μ_vol := by
        refine (((hβ.add hintB).indicator₀ hB.nullMeasurableSet).sub
          ((hβ.add hintB).indicator₀ (hAn_m n).nullMeasurableSet)).congr
          (Eventually.of_forall fun x ↦ ?_)
        by_cases hxB : x ∈ B <;> by_cases hxA : x ∈ An n <;> simp [hxB, hxA, Pi.add_apply]
      rw [setIntegral_eq_integral_charFun_mul (hB.symmDiff (hAn_m n)).nullMeasurableSet]
      have hi2 : Integrable (fun x ↦ charFun (B ∆ An n) x * F x) μ_vol := by
        refine (hF_int.indicator₀ (hB.symmDiff (hAn_m n)).nullMeasurableSet).congr
          (Eventually.of_forall fun x ↦ ?_)
        by_cases hx : x ∈ B ∆ An n <;> simp [hx]
      refine integral_mono hi1 hi2 fun x ↦ ?_
      calc (charFun B x - charFun (An n) x) *
              (β x + (minHamiltonian g
                (adjointOf Ω S yd B hB.nullMeasurableSet uB x)).toReal)
          ≤ |(charFun B x - charFun (An n) x) *
              (β x + (minHamiltonian g
                (adjointOf Ω S yd B hB.nullMeasurableSet uB x)).toReal)| := le_abs_self _
        _ = |charFun B x - charFun (An n) x| * F x := abs_mul _ _
        _ = charFun (B ∆ An n) x * F x := by rw [abs_charFun_sub]
    have hAn_le_c : valueFunc Ω S yd g β (An n) (hAn_m n).nullMeasurableSet ≤ c := by
      have hm : seq n ∈ valueFuncOnAlg Ω S yd g β ⁻¹' Iic c := hseq n
      rw [mem_preimage, mem_Iic, ← hmk_An n, valueFuncOnAlg_mk] at hm
      exact hm
    rw [valueFuncOnAlg_mk]
    linarith
  have hlim_rhs : Tendsto (fun n ↦ c + ∫ x in B ∆ An n, F x ∂μ_vol) atTop (𝓝 c) := by
    simpa only [add_zero] using hint_zero.const_add c
  exact ge_of_tendsto hlim_rhs (Eventually.of_forall hbound_n)

/-- Under `(A1)`–`(A4)` and `(A6)` (without `(A5)`), `valueFuncOnAlg` is lower semicontinuous on
`MeasureAlgebra (volume.restrict Ω)`. -/
theorem lowerSemicontinuous_valueFuncOnAlg_of_isStronglyConvexCost {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsFiniteLebesgueSet Ω)
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y} {yd : Y}
    {g : ℝ → EReal} (hg : IsAdmissibleCost g) {μ : ℝ} (hμ : IsStronglyConvexCost g μ)
    {β : EuclideanSpace ℝ (Fin d) → ℝ} (hβ : Integrable β (volume.restrict Ω)) :
    LowerSemicontinuous (valueFuncOnAlg Ω S yd g β) := by
  refine lowerSemicontinuous_valueFuncOnAlg_of_expJ hΩ hg hμ.toIsStrongConvexCost
    hμ.mu_pos.le hβ fun B hB ↦ ?_
  obtain ⟨uB, hminB, -⟩ := (existsUnique_subproblemMin hg hμ hB (S := S) (yd := yd) (β := β)).1
  exact ⟨uB, hminB,
    Eventually.of_forall fun _ ↦ minHamiltonian_ne_bot_of_isStrongConvexCost hg hμ _,
    integrable_minHamiltonian_of_isStrongConvexCost hΩ (S := S) (yd := yd) hg hμ hB uB⟩

/-- Continuity of `valueFuncOnAlg` on `MeasureAlgebra (volume.restrict Ω)` from a two-sided
first-order expansion (valid under `(A1)`–`(A6)` as well as `(A1)`–`(A3), (A4'), (A5'), (A6)`). -/
theorem continuous_valueFuncOnAlg_of_expansion {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsFiniteLebesgueSet Ω)
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y} {yd : Y}
    {g : ℝ → EReal} {β : EuclideanSpace ℝ (Fin d) → ℝ}
    {C γ : ℝ} (hγ : 0 < γ)
    (hexp : ∀ (B : Set (EuclideanSpace ℝ (Fin d)))
      (hB : NullMeasurableSet B (volume.restrict Ω)),
      ∃ fB : EuclideanSpace ℝ (Fin d) → ℝ, Integrable fB (volume.restrict Ω) ∧
        ∀ (A : Set (EuclideanSpace ℝ (Fin d)))
          (hA : NullMeasurableSet A (volume.restrict Ω)),
          |valueFunc Ω S yd g β A hA - valueFunc Ω S yd g β B hB -
              ∫ x, (charFun A x - charFun B x) * fB x ∂(volume.restrict Ω)| ≤
            C * ((volume.restrict Ω).real (A ∆ B)) ^ γ) :
    Continuous (valueFuncOnAlg Ω S yd g β) := by
  let μ_vol := volume.restrict Ω
  let _ : IsFiniteMeasure μ_vol := hΩ.isFiniteMeasure_restrict
  rw [continuous_iff_continuousAt]
  intro b
  induction b using MeasureAlgebra.ind with | _ B hB =>
  obtain ⟨fB, hfB_int, hB_exp⟩ := hexp B hB.nullMeasurableSet
  rw [ContinuousAt]
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  let An : MeasureAlgebra μ_vol → Set (EuclideanSpace ℝ (Fin d)) :=
    fun a ↦ (Quotient.out a).1
  have hAn_m : ∀ a, MeasurableSet (An a) := fun a ↦ (Quotient.out a).2
  have hmk_An : ∀ a, MeasureAlgebra.mk μ_vol (An a) (hAn_m a) = a :=
    fun a ↦ Quotient.out_eq a
  have hdist_lim : Tendsto (fun a : MeasureAlgebra μ_vol ↦ μ_vol.real (An a ∆ B))
      (𝓝 (MeasureAlgebra.mk μ_vol B hB)) (𝓝 0) := by
    have hd : Tendsto (fun a ↦ dist a (MeasureAlgebra.mk μ_vol B hB))
        (𝓝 (MeasureAlgebra.mk μ_vol B hB)) (𝓝 0) :=
      (continuous_id.dist continuous_const).tendsto' _ _ (dist_self _)
    refine hd.congr fun a ↦ ?_
    rw [← MeasureAlgebra.dist_mk_mk (hAn_m a) hB, hmk_An a]
  have hmeas_lim : Tendsto (μ_vol ∘ fun a : MeasureAlgebra μ_vol ↦ An a ∆ B)
      (𝓝 (MeasureAlgebra.mk μ_vol B hB)) (𝓝 0) := by
    have hofReal := ENNReal.tendsto_ofReal hdist_lim
    rw [ENNReal.ofReal_zero] at hofReal
    refine hofReal.congr fun a ↦ ?_
    dsimp only [Function.comp_apply, measureReal_def]
    exact ENNReal.ofReal_toReal (measure_ne_top μ_vol _)
  have hint_lim : Tendsto (fun a : MeasureAlgebra μ_vol ↦ ∫ x in An a ∆ B, |fB x| ∂μ_vol)
      (𝓝 (MeasureAlgebra.mk μ_vol B hB)) (𝓝 0) :=
    hfB_int.abs.tendsto_setIntegral_nhds_zero hmeas_lim
  have hrpow_lim : Tendsto
      (fun a : MeasureAlgebra μ_vol ↦ C * (μ_vol.real (An a ∆ B)) ^ γ)
      (𝓝 (MeasureAlgebra.mk μ_vol B hB)) (𝓝 0) := by
    have hp := hdist_lim.rpow_const (Or.inr hγ.le)
    rw [Real.zero_rpow hγ.ne'] at hp
    simpa only [mul_zero] using hp.const_mul C
  have hsum_lim : Tendsto (fun a : MeasureAlgebra μ_vol ↦
      (∫ x in An a ∆ B, |fB x| ∂μ_vol) + C * (μ_vol.real (An a ∆ B)) ^ γ)
      (𝓝 (MeasureAlgebra.mk μ_vol B hB)) (𝓝 0) := by
    simpa only [add_zero] using hint_lim.add hrpow_lim
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun a ↦ ?_) hsum_lim
  have hval_a : valueFuncOnAlg Ω S yd g β a =
      valueFunc Ω S yd g β (An a) (hAn_m a).nullMeasurableSet := by
    have h1 := congrArg (valueFuncOnAlg Ω S yd g β) (hmk_An a).symm
    exact h1.trans (valueFuncOnAlg_mk Ω S yd g β (An a) (hAn_m a))
  have hval_B : valueFuncOnAlg Ω S yd g β (MeasureAlgebra.mk μ_vol B hB) =
      valueFunc Ω S yd g β B hB.nullMeasurableSet :=
    valueFuncOnAlg_mk Ω S yd g β B hB
  rw [Real.norm_eq_abs, hval_a, hval_B]
  have hexp_a := hB_exp (An a) (hAn_m a).nullMeasurableSet
  have hint_abs : |∫ x, (charFun (An a) x - charFun B x) * fB x ∂μ_vol| ≤
      ∫ x in An a ∆ B, |fB x| ∂μ_vol := by
    rw [setIntegral_eq_integral_charFun_mul ((hAn_m a).symmDiff hB).nullMeasurableSet]
    have hi1 : Integrable (fun x ↦ |(charFun (An a) x - charFun B x) * fB x|) μ_vol := by
      refine ((hfB_int.indicator₀ (hAn_m a).nullMeasurableSet).sub
        (hfB_int.indicator₀ hB.nullMeasurableSet)).abs.congr (Eventually.of_forall fun x ↦ ?_)
      by_cases hxA : x ∈ An a <;> by_cases hxB : x ∈ B <;> simp [hxA, hxB]
    have hi2 : Integrable (fun x ↦ charFun (An a ∆ B) x * |fB x|) μ_vol := by
      refine (hfB_int.abs.indicator₀ ((hAn_m a).symmDiff hB).nullMeasurableSet).congr
        (Eventually.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ An a ∆ B <;> simp [hx]
    refine abs_integral_le_integral_abs.trans (integral_mono hi1 hi2 fun x ↦ ?_)
    rw [abs_mul, abs_charFun_sub]
  let X : ℝ := valueFunc Ω S yd g β (An a) (hAn_m a).nullMeasurableSet -
    valueFunc Ω S yd g β B hB.nullMeasurableSet
  let I : ℝ := ∫ x, (charFun (An a) x - charFun B x) * fB x ∂μ_vol
  have htri : |X| ≤ |X - I| + |I| := by
    simpa only [sub_add_cancel] using abs_add_le (X - I) I
  linarith

/-- Under `(A1)`–`(A6)`, `valueFuncOnAlg` is continuous on the metric space
`MeasureAlgebra (volume.restrict Ω)`. -/
theorem continuous_valueFuncOnAlg {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsFiniteLebesgueSet Ω)
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y} {yd : Y}
    {g : ℝ → EReal} (hg : IsAdmissibleCost g) {μ : ℝ} (hμ : IsStronglyConvexCost g μ)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hS : HasSmoothingOperator S yd q)
    {β : EuclideanSpace ℝ (Fin d) → ℝ} (hβ : Integrable β (volume.restrict Ω)) :
    Continuous (valueFuncOnAlg Ω S yd g β) := by
  have hγ : 0 < 3 * ((1 / 2 : ℝ) - (q⁻¹).toReal) := by
    have hqinv : (q⁻¹).toReal < 1 / 6 := by
      rcases eq_or_ne q ⊤ with rfl | _
      · simp
      · have hlt : (6 : ℝ≥0∞) < q := hS.six_lt_q
        have h6 : ((6 : ℝ≥0∞)⁻¹).toReal = 1 / 6 := by simp [one_div]
        have hq0 : q ≠ 0 := (lt_trans (by norm_num) hlt).ne'
        rw [← h6, ENNReal.toReal_lt_toReal (ENNReal.inv_ne_top.mpr hq0) (by simp)]
        exact ENNReal.inv_lt_inv.mpr hlt
    linarith
  refine continuous_valueFuncOnAlg_of_expansion hΩ (C := boundP hS μ * stabilityConstK hS μ)
    hγ fun B hB ↦ ?_
  obtain ⟨uB, hminB, -⟩ := (existsUnique_subproblemMin hg hμ hB (S := S) (yd := yd) (β := β)).1
  have hbarH_int :=
    integrable_minHamiltonian_of_isStrongConvexCost hΩ (S := S) (yd := yd) hg hμ hB uB
  refine ⟨fun x ↦ β x + (minHamiltonian g (adjointOf Ω S yd B hB uB x)).toReal,
    hβ.add hbarH_int, fun A hA ↦ ?_⟩
  obtain ⟨uA, hminA, -⟩ := (existsUnique_subproblemMin hg hμ hA (S := S) (yd := yd) (β := β)).1
  have hexp := thm_exp_valuef hΩ hg hμ hS hβ hA hB hminA hminB
  have hnn1 : 0 ≤ (μ / 2 : ℝ) * (∫ x in A ∩ B, (uB x - uA x) ^ 2 ∂(volume.restrict Ω)) :=
    mul_nonneg (div_nonneg hμ.mu_pos.le zero_le_two) (integral_nonneg fun _ ↦ sq_nonneg _)
  have hnn2 : 0 ≤ (1 / 2 : ℝ) * ‖stateOf Ω S B hB uB - stateOf Ω S A hA uA‖ ^ 2 :=
    mul_nonneg (by norm_num) (sq_nonneg _)
  linarith

/-- **Ekeland variational principle for $\varepsilon$-solutions** (Remark 4.4, Eqs. `(4.2)`–`(4.3)`,
`top.tex:902–933`): whenever `valueFuncOnAlg` is lower semicontinuous (e.g. under `(A1)`–`(A4),
(A6)` or `(A1)`–`(A3), (A4'), (A6)`), for every $\varepsilon > 0$ there exists a measurable set
$B_\varepsilon \subseteq \Omega$ such that:
1. $J(B_\varepsilon) \le \inf_{B \subset \Omega} J(B) + \varepsilon$ (Eq. `(4.2)`),
2. $J(A) \ge J(B_\varepsilon) - \varepsilon \|\chi_A - \chi_{B_\varepsilon}\|_{L^1(\Omega)}$ for
   all measurable $A \subset \Omega$ (Eq. `(4.3)`),
3. whenever `HasTopDerivAt` holds at $(B_\varepsilon, x)$ with value $v$, $v \ge -\varepsilon$. -/
theorem exists_ekeland_approx_solution {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsFiniteLebesgueSet Ω)
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y} {yd : Y}
    {g : ℝ → EReal} (hg : IsAdmissibleCost g)
    {β : EuclideanSpace ℝ (Fin d) → ℝ} (hβ : Integrable β (volume.restrict Ω))
    (hlsc : LowerSemicontinuous (valueFuncOnAlg Ω S yd g β))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (Bε : Set (EuclideanSpace ℝ (Fin d))) (hBε : NullMeasurableSet Bε (volume.restrict Ω)),
      Bε ⊆ Ω ∧
      valueFunc Ω S yd g β Bε hBε ≤
        sInf {r : ℝ | ∃ (B : Set (EuclideanSpace ℝ (Fin d)))
          (hB : NullMeasurableSet B (volume.restrict Ω)),
          r = valueFunc Ω S yd g β B hB} + ε ∧
      (∀ (A : Set (EuclideanSpace ℝ (Fin d))) (hA : NullMeasurableSet A (volume.restrict Ω)),
        valueFunc Ω S yd g β Bε hBε -
          ε * (volume.restrict Ω).real (A ∆ Bε) ≤ valueFunc Ω S yd g β A hA) ∧
      (∀ (x : EuclideanSpace ℝ (Fin d)) (v : ℝ),
        HasTopDerivAt Ω S yd g β Bε hBε x v → -ε ≤ v) := by
  let μ_vol := volume.restrict Ω
  let _ : IsFiniteMeasure μ_vol := hΩ.isFiniteMeasure_restrict
  let φ := valueFuncOnAlg Ω S yd g β
  obtain ⟨hbdd_alg, -, hiInf_eq⟩ := bddBelow_and_iInf_valueFuncOnAlg S yd hg hβ
  have hne : (range φ).Nonempty := ⟨φ ⊥, mem_range_self ⊥⟩
  obtain ⟨r₀, ⟨x₀, rfl⟩, hx₀_lt⟩ := exists_lt_of_csInf_lt hne
    (lt_add_of_pos_right (sInf (range φ)) hε)
  have hx₀_min : φ x₀ ≤ (⨅ z, φ z) + ε := hx₀_lt.le
  obtain ⟨y, hy_le, -, hstrict⟩ :=
    TauCeti.ekeland_two_param hlsc hbdd_alg hε one_pos hx₀_min
  induction y using MeasureAlgebra.ind with | _ B₀ hB₀ =>
  obtain ⟨Ω₀, hΩ₀_sub, hΩ₀_m, hΩ₀_ae⟩ := hΩ.nullMeasurable.exists_measurable_subset_ae_eq
  let Bε := B₀ ∩ Ω₀
  have hBε_m : MeasurableSet Bε := hB₀.inter hΩ₀_m
  have hBε_sub : Bε ⊆ Ω := inter_subset_right.trans hΩ₀_sub
  have hBε_ae : (Bε : Set _) =ᵐ[μ_vol] B₀ := by
    filter_upwards [ae_restrict_of_ae hΩ₀_ae, ae_restrict_mem₀ hΩ.nullMeasurable] with x hx1 hx2
    have hxΩ₀ : x ∈ Ω₀ := by rw [hx1]; exact hx2
    simp [Bε, hxΩ₀]
  have hmk_eq : MeasureAlgebra.mk μ_vol Bε hBε_m = MeasureAlgebra.mk μ_vol B₀ hB₀ := by
    rw [MeasureAlgebra.mk_eq_mk_iff]
    exact measure_symmDiff_eq_zero_iff.mpr hBε_ae
  have hval_Bε : valueFuncOnAlg Ω S yd g β (MeasureAlgebra.mk μ_vol Bε hBε_m) =
      valueFunc Ω S yd g β Bε hBε_m.nullMeasurableSet :=
    valueFuncOnAlg_mk Ω S yd g β Bε hBε_m
  refine ⟨Bε, hBε_m.nullMeasurableSet, hBε_sub, ?_, ?_, ?_⟩
  · have hφ_le : φ (MeasureAlgebra.mk μ_vol Bε hBε_m) ≤ (⨅ z, φ z) + ε := by
      rw [hmk_eq]
      have hd_nn : 0 ≤ (ε / 1) * dist (MeasureAlgebra.mk μ_vol B₀ hB₀) x₀ :=
        mul_nonneg (by positivity) dist_nonneg
      linarith
    dsimp only [φ] at hφ_le
    rw [hval_Bε, hiInf_eq] at hφ_le
    exact hφ_le
  · intro A hA
    obtain ⟨A₀, -, hA₀_m, hA₀_ae⟩ := hA.exists_measurable_subset_ae_eq
    have hvalA : valueFuncOnAlg Ω S yd g β (MeasureAlgebra.mk μ_vol A₀ hA₀_m) =
        valueFunc Ω S yd g β A hA :=
      valueFuncOnAlg_eq_of_ae_eq Ω S yd g β hA hA₀_m hA₀_ae
    have hsymm_ae : (A₀ ∆ Bε : Set _) =ᵐ[μ_vol] (A ∆ Bε : Set _) :=
      hA₀_ae.symmDiff (ae_of_all _ fun _ ↦ Iff.rfl)
    have hdist_eq : dist (MeasureAlgebra.mk μ_vol A₀ hA₀_m)
        (MeasureAlgebra.mk μ_vol Bε hBε_m) = μ_vol.real (A ∆ Bε) := by
      rw [MeasureAlgebra.dist_mk_mk, measureReal_def, measure_congr hsymm_ae, ← measureReal_def]
    by_cases heq : MeasureAlgebra.mk μ_vol A₀ hA₀_m = MeasureAlgebra.mk μ_vol Bε hBε_m
    · have h0 : μ_vol.real (A ∆ Bε) = 0 := by
        rw [← hdist_eq, heq, dist_self]
      have hv_eq : valueFunc Ω S yd g β A hA =
          valueFunc Ω S yd g β Bε hBε_m.nullMeasurableSet := by
        rw [← hvalA, heq, hval_Bε]
      dsimp only [μ_vol] at h0
      rw [h0, mul_zero, sub_zero, hv_eq]
    · have hne' : MeasureAlgebra.mk μ_vol A₀ hA₀_m ≠ MeasureAlgebra.mk μ_vol B₀ hB₀ := by
        rwa [← hmk_eq]
      have hlt := hstrict (MeasureAlgebra.mk μ_vol A₀ hA₀_m) hne'
      change valueFuncOnAlg Ω S yd g β (MeasureAlgebra.mk μ_vol B₀ hB₀) <
        valueFuncOnAlg Ω S yd g β (MeasureAlgebra.mk μ_vol A₀ hA₀_m) +
          (ε / 1) * dist (MeasureAlgebra.mk μ_vol A₀ hA₀_m)
            (MeasureAlgebra.mk μ_vol B₀ hB₀) at hlt
      rw [← hmk_eq, div_one, hdist_eq, hvalA, hval_Bε] at hlt
      dsimp only [μ_vol] at hlt
      linarith
  · intro x v hderiv
    rw [hasTopDerivAt_iff] at hderiv
    refine ge_of_tendsto hderiv ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    have hvol_pos : 0 < volume.real (Metric.ball x r) :=
      ENNReal.toReal_pos (measure_ball_pos volume x hr).ne' measure_ball_lt_top.ne
    have hA_nm : NullMeasurableSet (topPerturb Bε x r) μ_vol :=
      nullMeasurableSet_topPerturb hBε_m.nullMeasurableSet x r
    obtain ⟨A₀, -, hA₀_m, hA₀_ae⟩ := hA_nm.exists_measurable_subset_ae_eq
    have hvalA : valueFuncOnAlg Ω S yd g β (MeasureAlgebra.mk μ_vol A₀ hA₀_m) =
        valueFunc Ω S yd g β (topPerturb Bε x r) hA_nm :=
      valueFuncOnAlg_eq_of_ae_eq Ω S yd g β hA_nm hA₀_m hA₀_ae
    have hsymm_ae : (A₀ ∆ Bε : Set _) =ᵐ[μ_vol] (topPerturb Bε x r ∆ Bε : Set _) :=
      hA₀_ae.symmDiff (ae_of_all _ fun _ ↦ Iff.rfl)
    have hdist_eq : dist (MeasureAlgebra.mk μ_vol A₀ hA₀_m)
        (MeasureAlgebra.mk μ_vol Bε hBε_m) = μ_vol.real (topPerturb Bε x r ∆ Bε) := by
      rw [MeasureAlgebra.dist_mk_mk, measureReal_def, measure_congr hsymm_ae, ← measureReal_def]
    have hineq : -ε * μ_vol.real (topPerturb Bε x r ∆ Bε) ≤
        valueFunc Ω S yd g β (topPerturb Bε x r) hA_nm -
          valueFunc Ω S yd g β Bε hBε_m.nullMeasurableSet := by
      by_cases heq : MeasureAlgebra.mk μ_vol A₀ hA₀_m = MeasureAlgebra.mk μ_vol Bε hBε_m
      · have h0 : μ_vol.real (topPerturb Bε x r ∆ Bε) = 0 := by
          rw [← hdist_eq, heq, dist_self]
        have hv_eq : valueFunc Ω S yd g β (topPerturb Bε x r) hA_nm =
            valueFunc Ω S yd g β Bε hBε_m.nullMeasurableSet := by
          rw [← hvalA, heq, hval_Bε]
        rw [h0, mul_zero, hv_eq, sub_self]
      · have hne' : MeasureAlgebra.mk μ_vol A₀ hA₀_m ≠ MeasureAlgebra.mk μ_vol B₀ hB₀ := by
          rwa [← hmk_eq]
        have hlt := hstrict (MeasureAlgebra.mk μ_vol A₀ hA₀_m) hne'
        change valueFuncOnAlg Ω S yd g β (MeasureAlgebra.mk μ_vol B₀ hB₀) <
          valueFuncOnAlg Ω S yd g β (MeasureAlgebra.mk μ_vol A₀ hA₀_m) +
            (ε / 1) * dist (MeasureAlgebra.mk μ_vol A₀ hA₀_m)
              (MeasureAlgebra.mk μ_vol B₀ hB₀) at hlt
        rw [← hmk_eq, div_one, hdist_eq, hvalA, hval_Bε] at hlt
        linarith
    have hm_le := measureReal_topPerturb_symmDiff_le_ball Ω Bε x r
    have hstep : -ε * volume.real (Metric.ball x r) ≤
        -ε * μ_vol.real (topPerturb Bε x r ∆ Bε) := by nlinarith [hε]
    rw [topDerivQuotient_def, le_div_iff₀ hvol_pos]
    exact hstep.trans hineq

/-- **Ekeland $\varepsilon$-optimality condition** (`top.tex:902–933`): under `(A1)`–`(A6)` for
$d \ge 1$, for every $\varepsilon > 0$ there exists a measurable $B_\varepsilon \subseteq \Omega$
satisfying Eqs. `(4.2)`–`(4.3)` and $DJ(B_\varepsilon)(x) \ge -\varepsilon$ for almost every
$x \in \Omega$. -/
theorem exists_ekeland_approx_topDeriv {d : ℕ} [NeZero d]
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsFiniteLebesgueSet Ω)
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y} {yd : Y}
    {g : ℝ → EReal} (hg : IsAdmissibleCost g) {μ : ℝ} (hμ : IsStronglyConvexCost g μ)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hS : HasSmoothingOperator S yd q)
    {β : EuclideanSpace ℝ (Fin d) → ℝ} (hβ : Integrable β (volume.restrict Ω))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (Bε : Set (EuclideanSpace ℝ (Fin d))) (hBε : NullMeasurableSet Bε (volume.restrict Ω)),
      Bε ⊆ Ω ∧
      valueFunc Ω S yd g β Bε hBε ≤
        sInf {r : ℝ | ∃ (B : Set (EuclideanSpace ℝ (Fin d)))
          (hB : NullMeasurableSet B (volume.restrict Ω)),
          r = valueFunc Ω S yd g β B hB} + ε ∧
      (∀ (A : Set (EuclideanSpace ℝ (Fin d))) (hA : NullMeasurableSet A (volume.restrict Ω)),
        valueFunc Ω S yd g β Bε hBε -
          ε * (volume.restrict Ω).real (A ∆ Bε) ≤ valueFunc Ω S yd g β A hA) ∧
      (∀ᵐ x ∂(volume.restrict Ω), -ε ≤ topDeriv Ω S yd g β Bε hBε x) := by
  have hlsc := (continuous_valueFuncOnAlg hΩ hg hμ hS hβ).lowerSemicontinuous
  obtain ⟨Bε, hBε, hsub, heq1, heq2, hpt⟩ :=
    exists_ekeland_approx_solution hΩ hg hβ hlsc hε
  obtain ⟨uBε, hminBε, -⟩ :=
    (existsUnique_subproblemMin hg hμ hBε (S := S) (yd := yd) (β := β)).1
  refine ⟨Bε, hBε, hsub, heq1, heq2, ?_⟩
  filter_upwards [thm_top_der hΩ hg hμ hS hβ hBε hminBε] with x hx
  rw [hx.topDeriv_eq]
  exact hpt x _ hx

end OptimalityAndEkeland

section ErrorEstimate

/-- Optimality defect $\delta_A$ (`top.tex:942`):
$\delta_A := \int_A (\beta + \bar{H}(p_A))^+ - \int_{\Omega \setminus A} (\beta + \bar{H}(p_A))^-$,
where $x^+ = \max(x, 0)$ and $x^- = \min(x, 0)$ (`top.tex:297`). -/
def defectDelta {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y) (yd : Y)
    (g : ℝ → EReal) (β : EuclideanSpace ℝ (Fin d) → ℝ)
    (A : Set (EuclideanSpace ℝ (Fin d))) (hA : NullMeasurableSet A (volume.restrict Ω))
    (uA : Lp ℝ 2 (volume.restrict Ω)) : ℝ :=
  (∫ x in A, max (β x + (minHamiltonian g (adjointOf Ω S yd A hA uA x)).toReal) 0
    ∂(volume.restrict Ω)) -
  (∫ x in Aᶜ, min (β x + (minHamiltonian g (adjointOf Ω S yd A hA uA x)).toReal) 0
    ∂(volume.restrict Ω))

/-- Definitional unfolding of `defectDelta`. -/
theorem defectDelta_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y) (yd : Y)
    (g : ℝ → EReal) (β : EuclideanSpace ℝ (Fin d) → ℝ)
    (A : Set (EuclideanSpace ℝ (Fin d))) (hA : NullMeasurableSet A (volume.restrict Ω))
    (uA : Lp ℝ 2 (volume.restrict Ω)) :
    defectDelta Ω S yd g β A hA uA =
      (∫ x in A, max (β x + (minHamiltonian g (adjointOf Ω S yd A hA uA x)).toReal) 0
        ∂(volume.restrict Ω)) -
      (∫ x in Aᶜ, min (β x + (minHamiltonian g (adjointOf Ω S yd A hA uA x)).toReal) 0
        ∂(volume.restrict Ω)) := by rfl

/-- Equivalent `Ω \ A` integral representation of `defectDelta` matching `top.tex:942` verbatim. -/
theorem defectDelta_eq_sdiff {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsFiniteLebesgueSet Ω)
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y) (yd : Y)
    (g : ℝ → EReal) (β : EuclideanSpace ℝ (Fin d) → ℝ)
    (A : Set (EuclideanSpace ℝ (Fin d))) (hA : NullMeasurableSet A (volume.restrict Ω))
    (uA : Lp ℝ 2 (volume.restrict Ω)) :
    defectDelta Ω S yd g β A hA uA =
      (∫ x in A, max (β x + (minHamiltonian g (adjointOf Ω S yd A hA uA x)).toReal) 0
        ∂(volume.restrict Ω)) -
      (∫ x in Ω \ A, min (β x + (minHamiltonian g (adjointOf Ω S yd A hA uA x)).toReal) 0
        ∂(volume.restrict Ω)) := by
  rw [defectDelta_def]
  congr 1
  refine setIntegral_congr_set ?_
  filter_upwards [ae_restrict_mem₀ hΩ.nullMeasurable] with x hxΩ
  simp [hxΩ]

/-- Pointwise identity
`-min (topSign A x * s) 0 = A.indicator (max · 0) x + Aᶜ.indicator (-min · 0) x`. -/
theorem neg_min_topSign_mul_zero {E : Type*} (A : Set E) (x : E) (s : ℝ) :
    -min (topSign A x * s) 0 =
      A.indicator (fun _ ↦ max s 0) x + Aᶜ.indicator (fun _ ↦ -min s 0) x := by
  by_cases hx : x ∈ A
  · have hnx : x ∉ Aᶜ := not_not.mpr hx
    rw [topSign_of_mem hx, indicator_of_mem hx, indicator_of_notMem hnx, add_zero]
    rcases le_total 0 s with hs | hs
    · rw [max_eq_left hs, min_eq_left (by linarith)]; ring
    · rw [max_eq_right hs, min_eq_right (by linarith)]; ring
  · have hxc : x ∈ Aᶜ := hx
    rw [topSign_of_notMem hx, one_mul, indicator_of_notMem hx, indicator_of_mem hxc, zero_add]

/-- Nonnegativity `0 ≤ defectDelta` for all `A` and `uA`. -/
theorem defectDelta_nonneg {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    (S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y) (yd : Y)
    (g : ℝ → EReal) (β : EuclideanSpace ℝ (Fin d) → ℝ)
    (A : Set (EuclideanSpace ℝ (Fin d))) (hA : NullMeasurableSet A (volume.restrict Ω))
    (uA : Lp ℝ 2 (volume.restrict Ω)) :
    0 ≤ defectDelta Ω S yd g β A hA uA := by
  rw [defectDelta_def]
  have h1 : 0 ≤ ∫ x in A,
      max (β x + (minHamiltonian g (adjointOf Ω S yd A hA uA x)).toReal) 0
      ∂(volume.restrict Ω) :=
    integral_nonneg fun _ ↦ le_max_right _ _
  have h2 : ∫ x in Aᶜ,
      min (β x + (minHamiltonian g (adjointOf Ω S yd A hA uA x)).toReal) 0
      ∂(volume.restrict Ω) ≤ 0 :=
    integral_nonpos fun _ ↦ min_le_right _ _
  linarith

/-- Whenever $DJ(A)(x) = \sigma(A, x)(\beta(x) + \bar{H}(p_A(x)))$ a.e. and
$\beta + \bar{H}(p_A) \in L^1(\Omega)$, the defect satisfies
$\delta_A = -\int_\Omega (DJ(A))^- \, dx = \int_\Omega |(DJ(A))^-| \, dx$ (`top.tex:942–943`,
with $DJ(A)$ in place of the typographical $DJ(B)$). -/
theorem defectDelta_eq_neg_integral_min_topDeriv {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y} {yd : Y}
    {g : ℝ → EReal} {β : EuclideanSpace ℝ (Fin d) → ℝ} (hβ : Integrable β (volume.restrict Ω))
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : NullMeasurableSet A (volume.restrict Ω))
    {uA : Lp ℝ 2 (volume.restrict Ω)}
    (hbarH_int : Integrable (fun x ↦ (minHamiltonian g (adjointOf Ω S yd A hA uA x)).toReal)
      (volume.restrict Ω))
    (htop_ae : ∀ᵐ x ∂(volume.restrict Ω),
      topDeriv Ω S yd g β A hA x =
        topSign A x * (β x + (minHamiltonian g (adjointOf Ω S yd A hA uA x)).toReal)) :
    defectDelta Ω S yd g β A hA uA =
      - ∫ x, min (topDeriv Ω S yd g β A hA x) 0 ∂(volume.restrict Ω) ∧
    defectDelta Ω S yd g β A hA uA =
      ∫ x, |min (topDeriv Ω S yd g β A hA x) 0| ∂(volume.restrict Ω) := by
  let μ_vol := volume.restrict Ω
  let s : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x ↦ β x + (minHamiltonian g (adjointOf Ω S yd A hA uA x)).toReal
  have hs_int : Integrable s μ_vol := hβ.add hbarH_int
  have hmax_int : Integrable (fun x ↦ max (s x) 0) μ_vol := hs_int.sup (integrable_zero _ _ _)
  have hmin_int : Integrable (fun x ↦ min (s x) 0) μ_vol := hs_int.inf (integrable_zero _ _ _)
  let F : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x ↦ -min (topSign A x * s x) 0
  have hF_eq : F = fun x ↦ A.indicator (fun y ↦ max (s y) 0) x -
      Aᶜ.indicator (fun y ↦ min (s y) 0) x := by
    ext x
    rw [show F x = -min (topSign A x * s x) 0 from rfl, neg_min_topSign_mul_zero A x (s x)]
    by_cases hx : x ∈ A
    · have hnx : x ∉ Aᶜ := not_not.mpr hx
      simp [hx, hnx]
    · have hxc : x ∈ Aᶜ := hx
      simp [hx, hxc, sub_eq_add_neg]
  have hint_F : ∫ x, F x ∂μ_vol = defectDelta Ω S yd g β A hA uA := by
    rw [hF_eq, integral_sub (hmax_int.indicator₀ hA) (hmin_int.indicator₀ hA.compl),
      integral_indicator₀ hA, integral_indicator₀ hA.compl, defectDelta_def]
  have hcongr1 : ∫ x, (-min (topDeriv Ω S yd g β A hA x) 0) ∂μ_vol = ∫ x, F x ∂μ_vol := by
    refine integral_congr_ae ?_
    filter_upwards [htop_ae] with x hx
    dsimp only [F, s]
    rw [hx]
  have hcongr2 : ∫ x, |min (topDeriv Ω S yd g β A hA x) 0| ∂μ_vol =
      ∫ x, (-min (topDeriv Ω S yd g β A hA x) 0) ∂μ_vol := by
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    exact abs_of_nonpos (min_le_right _ _)
  refine ⟨?_, ?_⟩
  · have hcongr1' : - ∫ x, min (topDeriv Ω S yd g β A hA x) 0 ∂μ_vol = ∫ x, F x ∂μ_vol := by
      rwa [integral_neg] at hcongr1
    exact hint_F.symm.trans hcongr1'.symm
  · rw [hcongr2, hcongr1, hint_F]

/-- **General optimality-defect error estimate** (Corollary 4.5 core, `top.tex:937–954`, valid for
$\mu \ge 0$): under `(A1)`–`(A3)`, `(A6)`, and $\mu$-strong convexity ($\mu \ge 0$), whenever
$u_A$ solves $(P_A)$ with $\bar{H}(p_A)$ finite a.e. and integrable on $\Omega$:
1. for every measurable $B \subset \Omega$ admitting a solution $u_B$ of $(P_B)$,
   $J(A) - J(B) + \frac{\mu}{2}\|u_B - u_A\|_{L^2(A \cap B)}^2 + \frac{1}{2}\|y_B - y_A\|_Y^2
   \le \delta_A$;
2. if every measurable $B \subset \Omega$ admits a solution of $(P_B)$, then
   $J(A) - \inf_{B \subset \Omega} J(B) \le \delta_A$. -/
theorem lem_error_est_general {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsFiniteLebesgueSet Ω)
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y} {yd : Y}
    {g : ℝ → EReal} (hg : IsAdmissibleCost g)
    {μ : ℝ} (hμ : IsStrongConvexCost g μ) (hμ_nn : 0 ≤ μ)
    {β : EuclideanSpace ℝ (Fin d) → ℝ} (hβ : Integrable β (volume.restrict Ω))
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : NullMeasurableSet A (volume.restrict Ω))
    {uA : Lp ℝ 2 (volume.restrict Ω)} (hminA : IsSubproblemMin Ω S yd g β A hA uA)
    (hbarH_nb : ∀ᵐ x ∂(volume.restrict Ω), minHamiltonian g (adjointOf Ω S yd A hA uA x) ≠ ⊥)
    (hbarH_int : Integrable (fun x ↦ (minHamiltonian g (adjointOf Ω S yd A hA uA x)).toReal)
      (volume.restrict Ω)) :
    (∀ {B : Set (EuclideanSpace ℝ (Fin d))} (hB : NullMeasurableSet B (volume.restrict Ω))
      {uB : Lp ℝ 2 (volume.restrict Ω)},
      IsSubproblemMin Ω S yd g β B hB uB →
        valueFunc Ω S yd g β A hA - valueFunc Ω S yd g β B hB +
          (μ / 2 : ℝ) * (∫ x in A ∩ B, (uB x - uA x) ^ 2 ∂(volume.restrict Ω)) +
          (1 / 2 : ℝ) * ‖stateOf Ω S B hB uB - stateOf Ω S A hA uA‖ ^ 2 ≤
          defectDelta Ω S yd g β A hA uA) ∧
    ((∀ (B : Set (EuclideanSpace ℝ (Fin d))) (hB : NullMeasurableSet B (volume.restrict Ω)),
        ∃ uB : Lp ℝ 2 (volume.restrict Ω), IsSubproblemMin Ω S yd g β B hB uB) →
      valueFunc Ω S yd g β A hA -
        sInf {r : ℝ | ∃ (B : Set (EuclideanSpace ℝ (Fin d)))
          (hB : NullMeasurableSet B (volume.restrict Ω)),
          r = valueFunc Ω S yd g β B hB} ≤
        defectDelta Ω S yd g β A hA uA) := by
  let μ_vol := volume.restrict Ω
  let s : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x ↦ β x + (minHamiltonian g (adjointOf Ω S yd A hA uA x)).toReal
  have hs_int : Integrable s μ_vol := hβ.add hbarH_int
  have hmax_int : Integrable (fun x ↦ max (s x) 0) μ_vol := hs_int.sup (integrable_zero _ _ _)
  have hmin_int : Integrable (fun x ↦ min (s x) 0) μ_vol := hs_int.inf (integrable_zero _ _ _)
  have hmain : ∀ {B : Set (EuclideanSpace ℝ (Fin d))}
      (hB : NullMeasurableSet B μ_vol) {uB : Lp ℝ 2 μ_vol},
      IsSubproblemMin Ω S yd g β B hB uB →
        valueFunc Ω S yd g β A hA - valueFunc Ω S yd g β B hB +
          (μ / 2 : ℝ) * (∫ x in A ∩ B, (uB x - uA x) ^ 2 ∂μ_vol) +
          (1 / 2 : ℝ) * ‖stateOf Ω S B hB uB - stateOf Ω S A hA uA‖ ^ 2 ≤
          defectDelta Ω S yd g β A hA uA := by
    intro B hB uB hminB
    have hexp := lem_expJ_of_integrable hΩ hg hμ hβ hA hB hminA hminB hbarH_nb hbarH_int
    have hi1 : Integrable (fun x ↦ (charFun A x - charFun B x) * s x) μ_vol := by
      refine ((hs_int.indicator₀ hA).sub (hs_int.indicator₀ hB)).congr
        (Eventually.of_forall fun x ↦ ?_)
      by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;> simp [hxA, hxB]
    let domFn : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun x ↦ A.indicator (fun y ↦ max (s y) 0) x - Aᶜ.indicator (fun y ↦ min (s y) 0) x
    have hi2 : Integrable domFn μ_vol :=
      (hmax_int.indicator₀ hA).sub (hmin_int.indicator₀ hA.compl)
    have hpt : ∀ x, (charFun A x - charFun B x) * s x ≤ domFn x := fun x ↦ by
      dsimp only [domFn]
      by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B
      · have hnxA : x ∉ Aᶜ := not_not.mpr hxA
        rw [charFun_of_mem hxA, charFun_of_mem hxB, sub_self, zero_mul,
          indicator_of_mem hxA, indicator_of_notMem hnxA, sub_zero]
        exact le_max_right _ _
      · have hnxA : x ∉ Aᶜ := not_not.mpr hxA
        rw [charFun_of_mem hxA, charFun_of_notMem hxB, sub_zero, one_mul,
          indicator_of_mem hxA, indicator_of_notMem hnxA, sub_zero]
        exact le_max_left _ _
      · have hxc : x ∈ Aᶜ := hxA
        rw [charFun_of_notMem hxA, charFun_of_mem hxB, zero_sub, neg_one_mul,
          indicator_of_notMem hxA, indicator_of_mem hxc, zero_sub]
        exact neg_le_neg (min_le_left _ _)
      · have hxc : x ∈ Aᶜ := hxA
        rw [charFun_of_notMem hxA, charFun_of_notMem hxB, sub_self, zero_mul,
          indicator_of_notMem hxA, indicator_of_mem hxc, zero_sub, Left.nonneg_neg_iff]
        exact min_le_right _ _
    have hint_le := integral_mono hi1 hi2 hpt
    have hdom_eq : ∫ x, domFn x ∂μ_vol = defectDelta Ω S yd g β A hA uA := by
      dsimp only [domFn]
      rw [integral_sub (hmax_int.indicator₀ hA) (hmin_int.indicator₀ hA.compl),
        integral_indicator₀ hA, integral_indicator₀ hA.compl, defectDelta_def]
    exact hexp.trans (hint_le.trans_eq hdom_eq)
  refine ⟨hmain, fun hsol ↦ ?_⟩
  have hle_inf : valueFunc Ω S yd g β A hA - defectDelta Ω S yd g β A hA uA ≤
      sInf {r : ℝ | ∃ (B : Set (EuclideanSpace ℝ (Fin d)))
        (hB : NullMeasurableSet B μ_vol), r = valueFunc Ω S yd g β B hB} := by
    refine le_csInf ⟨valueFunc Ω S yd g β ∅ nullMeasurableSet_empty,
      ∅, nullMeasurableSet_empty, rfl⟩ ?_
    rintro _ ⟨B, hB, rfl⟩
    obtain ⟨uB, hminB⟩ := hsol B hB
    have hb := hmain hB hminB
    have hq1 : 0 ≤ (μ / 2 : ℝ) * (∫ x in A ∩ B, (uB x - uA x) ^ 2 ∂μ_vol) :=
      mul_nonneg (div_nonneg hμ_nn zero_le_two) (integral_nonneg fun _ ↦ sq_nonneg _)
    have hq2 : 0 ≤ (1 / 2 : ℝ) * ‖stateOf Ω S B hB uB - stateOf Ω S A hA uA‖ ^ 2 :=
      mul_nonneg (by norm_num) (sq_nonneg _)
    linarith
  linarith

/-- **Optimality-defect error estimate** (Corollary 4.5, `top.tex:937–954`, with `(A4)`
and `(A5)` restored so $\bar{H}(p_A)$ is finite/integrable, $(P_B)$ is solvable, and $DJ(A)$
exists a.e. for $d \ge 1$):
1. $\delta_A = -\int_\Omega (DJ(A))^- \, dx = \int_\Omega |(DJ(A))^-| \, dx$;
2. $J(A) - \inf_{B \subset \Omega} J(B) \le \delta_A$ (so $A$ is a $\delta_A$-solution);
3. for every measurable $B \subset \Omega$ (in particular any optimal $B$ solving `(1.6)`) and its
   solution $(u_B, y_B, p_B)$,
   $J(A) - J(B) + \frac{1}{2}\|y_B - y_A\|_Y^2 + \frac{\mu}{2}\|u_B - u_A\|_{L^2(A \cap B)}^2
   \le \delta_A$. -/
theorem lem_error_est {d : ℕ} [NeZero d] {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsFiniteLebesgueSet Ω)
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    {S : Lp ℝ 2 (volume.restrict Ω) →L[ℝ] Y} {yd : Y}
    {g : ℝ → EReal} (hg : IsAdmissibleCost g) {μ : ℝ} (hμ : IsStronglyConvexCost g μ)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hS : HasSmoothingOperator S yd q)
    {β : EuclideanSpace ℝ (Fin d) → ℝ} (hβ : Integrable β (volume.restrict Ω))
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : NullMeasurableSet A (volume.restrict Ω))
    {uA : Lp ℝ 2 (volume.restrict Ω)} (hminA : IsSubproblemMin Ω S yd g β A hA uA) :
    defectDelta Ω S yd g β A hA uA =
        - ∫ x, min (topDeriv Ω S yd g β A hA x) 0 ∂(volume.restrict Ω) ∧
      valueFunc Ω S yd g β A hA -
        sInf {r : ℝ | ∃ (B : Set (EuclideanSpace ℝ (Fin d)))
          (hB : NullMeasurableSet B (volume.restrict Ω)),
          r = valueFunc Ω S yd g β B hB} ≤
        defectDelta Ω S yd g β A hA uA ∧
      ∀ {B : Set (EuclideanSpace ℝ (Fin d))} (hB : NullMeasurableSet B (volume.restrict Ω))
        {uB : Lp ℝ 2 (volume.restrict Ω)},
        IsSubproblemMin Ω S yd g β B hB uB →
          valueFunc Ω S yd g β A hA - valueFunc Ω S yd g β B hB +
            (1 / 2 : ℝ) * ‖stateOf Ω S B hB uB - stateOf Ω S A hA uA‖ ^ 2 +
            (μ / 2 : ℝ) * (∫ x in A ∩ B, (uB x - uA x) ^ 2 ∂(volume.restrict Ω)) ≤
            defectDelta Ω S yd g β A hA uA := by
  have hbarH_nb : ∀ᵐ x ∂(volume.restrict Ω),
      minHamiltonian g (adjointOf Ω S yd A hA uA x) ≠ ⊥ :=
    Eventually.of_forall fun x ↦
      minHamiltonian_ne_bot_of_isStrongConvexCost hg hμ (adjointOf Ω S yd A hA uA x)
  have hbarH_int :=
    integrable_minHamiltonian_of_isStrongConvexCost hΩ (S := S) (yd := yd) hg hμ hA uA
  have htop_ae := topDeriv_ae_eq hΩ hg hμ hS hβ hA hminA
  have hdef_eq := (defectDelta_eq_neg_integral_min_topDeriv hβ hA hbarH_int htop_ae).1
  obtain ⟨hB_est, hinf_est⟩ := lem_error_est_general hΩ hg hμ.toIsStrongConvexCost hμ.mu_pos.le
    hβ hA hminA hbarH_nb hbarH_int
  have hsol : ∀ (B : Set (EuclideanSpace ℝ (Fin d)))
      (hB : NullMeasurableSet B (volume.restrict Ω)),
      ∃ uB : Lp ℝ 2 (volume.restrict Ω), IsSubproblemMin Ω S yd g β B hB uB := fun B hB ↦ by
    obtain ⟨uB, hminB, -⟩ :=
      (existsUnique_subproblemMin hg hμ hB (S := S) (yd := yd) (β := β)).1
    exact ⟨uB, hminB⟩
  refine ⟨hdef_eq, hinf_est hsol, fun {B} hB {uB} hminB ↦ ?_⟩
  linarith [hB_est hB hminB]

end ErrorEstimate

end Papers.arxiv_2211_12246

end
