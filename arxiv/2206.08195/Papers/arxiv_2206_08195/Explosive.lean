module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Alexander N. Pchelintsev, "On a High-Precision Method for Studying Attractors of
Dynamical Systems and Systems of Explosive Type", arXiv:2206.08195 (v3),
https://arxiv.org/abs/2206.08195, https://doi.org/10.3390/math10081207.
Original paper copyright (c) 2022 Alexander N. Pchelintsev, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied.
See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Lp.WithLp
public import Papers.arxiv_2206_08195.Algorithm

import PaperLib.Analysis.Matrix.HermitianInverse
import PaperLib.Analysis.ODE.AnalyticSystem
import PaperLib.Analysis.ODE.AutonomousFlow
import PaperLib.Analysis.ODE.RiccatiBlowUp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Systems of Explosive Type, Vertical Asymptote Existence, and FGBFI Localization

Formalization of Section 4 in Alexander N. Pchelintsev, "On a High-Precision Method for Studying
Attractors of Dynamical Systems and Systems of Explosive Type" (`arXiv:2206.08195v3`):

1. **Population explosion model**: explicit finite-time blow-up solution `x₀ / (1 - k * x₀ * t)` for
   `x₁' = k x₁²` (`k > 0`, `x₀ > 0`) at `t_as = 1 / (k * x₀)`, uniqueness on `[0, T]`, and global
   boundedness when `k ≥ 0`, `x₀ ≤ 0`.
2. **Sequence and uniform limit separation**: strict limit inequality `r > w`
   from `r^{(m)} - w^{(m)} ≥ d > 0`, both for real sequences (`∀ m`, `∀ m ≥ 1`, `∀ᶠ m`) and for
   uniformly convergent sequences of functions on an interval (`TendstoUniformlyOn`, pointwise and
   compact-attainment forms).
3. **Coordinate decomposition**: orthogonal coordinate splitting `dropCoord` / `insertCoord`
   (paired with `Matrix.IsHermitian.minEigenvalue` coercivity from
   `PaperLib.Analysis.Matrix.HermitianInverse`).
4. **Repaired vertical-asymptote theorem and quadratic-growth remark**: under
   positive/negative definiteness of `Q̃_q` and the sign/initial-value condition removing the
   false `c_q = 0`, `x_q(0) < a_{q,q}` regime, both general `C¹` systems with quadratic growth and
   `QuadraticODE` systems admit a unique maximal forward solution on `[0, Tmax)` (`Tmax < ∞`)
   whose `q`-th coordinate has a vertical asymptote at `Tmax`.
5. **Repaired Gotthans–Petržela corollary**: vertical asymptote at `x₃` for
   `α > 0` when `0 < x₀ 2` or `x₀ 2 = 0 ∧ (x₀ 0 ≠ 0 ∨ x₀ 1 ≠ 0)`.
6. **General FGBFI asymptote localization**: for any `QuadraticODE` solution blowing up at
   `Tmax > 0`, every FGBFI step stays strictly before `Tmax` and the iterated step times converge to
   `Tmax` (with `2 * t_l → π` for `tanExplosionODE`).

## Main declarations

- `Papers.arxiv_2206_08195.populationExplosionSol`,
  `Papers.arxiv_2206_08195.hasVerticalAsymptoteAt_populationExplosionSol`,
  `Papers.arxiv_2206_08195.global_populationExplosionSol_of_nonpos`: population explosion model.
- `Papers.arxiv_2206_08195.lt_of_tendsto_sub_ge`,
  `Papers.arxiv_2206_08195.lt_of_tendsto_sub_ge_nat_pos`,
  `Papers.arxiv_2206_08195.lt_of_tendsto_sub_ge_eventually`,
  `Papers.arxiv_2206_08195.uniform_lt_of_tendstoUniformlyOn_sub_ge`,
  `Papers.arxiv_2206_08195.exists_lt_of_tendstoUniformlyOn_sub_ge`: Lemma 1.
- `Papers.arxiv_2206_08195.dropCoord`, `Papers.arxiv_2206_08195.insertCoord`: coordinate
  splitting.
- `Papers.arxiv_2206_08195.exists_hasVerticalAsymptoteAt_of_contDiffOn_quadGrowth`,
  `Papers.arxiv_2206_08195.exists_hasVerticalAsymptoteAt_of_quadraticODE_pos`,
  `Papers.arxiv_2206_08195.exists_hasVerticalAsymptoteAt_of_quadraticODE_neg`,
  `Papers.arxiv_2206_08195.exists_hasVerticalAsymptoteAt_of_quadraticODE_submatrix_pos`,
  `Papers.arxiv_2206_08195.exists_hasVerticalAsymptoteAt_of_quadraticODE_submatrix_neg`:
  repaired Theorem 1, principal-submatrix specializations, and quadratic-growth
  remark.
- `Papers.arxiv_2206_08195.gotthansPetrzelaODE_hasVerticalAsymptoteAt`: repaired Gotthans–Petržela
  corollary.
- `Papers.arxiv_2206_08195.t₀_add_fgbfiTau_lt_of_tendsto_norm_atTop`,
  `Papers.arxiv_2206_08195.t₀_add_fgbfiTau_lt_of_hasVerticalAsymptoteAt`,
  `Papers.arxiv_2206_08195.fgbfiAsymptoteTimes`,
  `Papers.arxiv_2206_08195.tendsto_fgbfiAsymptoteTimes`,
  `Papers.arxiv_2206_08195.tendsto_two_mul_fgbfiAsymptoteTimes_tanExplosionODE`,
  `Papers.arxiv_2206_08195.fgbfiSeriesOrbit`,
  `Papers.arxiv_2206_08195.fgbfiSeriesOrbit_eq_asymptoteTimes`,
  `Papers.arxiv_2206_08195.tendsto_fgbfiSeriesOrbit_fst`,
  `Papers.arxiv_2206_08195.tendsto_two_mul_fgbfiSeriesOrbit_tanExplosionODE`: general FGBFI
  asymptote localization.

## Source correspondence

- Section 4 (lines 319–323): `populationExplosionSol`,
  `hasVerticalAsymptoteAt_populationExplosionSol`, `global_populationExplosionSol_of_nonpos`.
- Section 4 (`\label{ineqseq1}`, lines 333–382, 502): `lt_of_tendsto_sub_ge`,
  `lt_of_tendsto_sub_ge_nat_pos`, `lt_of_tendsto_sub_ge_eventually`,
  `uniform_lt_of_tendstoUniformlyOn_sub_ge`, `exists_lt_of_tendstoUniformlyOn_sub_ge`.
- Section 4 (`\label{modifeq}`, lines 386–409, 560):
  `exists_hasVerticalAsymptoteAt_of_contDiffOn_quadGrowth`,
  `exists_hasVerticalAsymptoteAt_of_quadraticODE_pos`,
  `exists_hasVerticalAsymptoteAt_of_quadraticODE_neg`,
  `exists_hasVerticalAsymptoteAt_of_quadraticODE_submatrix_pos`,
  `exists_hasVerticalAsymptoteAt_of_quadraticODE_submatrix_neg`.
- Section 4 (`\label{newsys}`, line 556): `gotthansPetrzelaODE_hasVerticalAsymptoteAt`.
- Section 4 (lines 562–570): `t₀_add_fgbfiTau_lt_of_tendsto_norm_atTop`,
  `fgbfiAsymptoteTimes`, `tendsto_fgbfiAsymptoteTimes`,
  `tendsto_two_mul_fgbfiAsymptoteTimes_tanExplosionODE`, `fgbfiSeriesOrbit`,
  `fgbfiSeriesOrbit_eq_asymptoteTimes`, `tendsto_fgbfiSeriesOrbit_fst`,
  `tendsto_two_mul_fgbfiSeriesOrbit_tanExplosionODE`.

## Formalization Notes

Compiled Theorem 1 and Corollary omit the sign constraint
when `c_q = 0` (`a_{q,q} < x_q(0)` in `D^+`, `x_q(0) < a_{q,q}` in `D^-`, or `0 < x₃(0)` in
`\label{newsys}`), and the Remark (line 560) omits a growth hypothesis preventing earlier blow-up in
other coordinates. Here the sharp sufficient conditions are formalized; explicit counterexamples are
isolated in `Papers/arxiv_2206_08195/Errata.lean`.
-/

@[expose] public section

noncomputable section

open Filter Matrix Metric Real Set Topology
open scoped ContDiff InnerProductSpace

namespace Papers.arxiv_2206_08195

/-! ### 1. Population Explosion Model (`x₁' = k x₁²`) -/

section PopulationExplosion

/-- Explicit solution `x₀ / (1 - k * x₀ * t)` of the population explosion ODE `x₁' = k x₁²`. -/
def populationExplosionSol (k x₀ t : ℝ) : ℝ := x₀ / (1 - k * x₀ * t)

/-- Defining formula for `populationExplosionSol`. -/
theorem populationExplosionSol_def (k x₀ : ℝ) :
    populationExplosionSol k x₀ = fun t ↦ x₀ / (1 - k * x₀ * t) :=
  rfl

/-- Evaluation formula for `populationExplosionSol`. -/
theorem populationExplosionSol_apply (k x₀ t : ℝ) :
    populationExplosionSol k x₀ t = x₀ / (1 - k * x₀ * t) :=
  rfl

/-- Initial value of `populationExplosionSol k x₀` at `t = 0`. -/
@[simp]
theorem populationExplosionSol_zero (k x₀ : ℝ) : populationExplosionSol k x₀ 0 = x₀ := by
  simp [populationExplosionSol_apply]

private lemma hasDerivAt_populationExplosionSol_of_ne {k x₀ t : ℝ} (hden : 1 - k * x₀ * t ≠ 0) :
    HasDerivAt (populationExplosionSol k x₀) (k * (populationExplosionSol k x₀ t) ^ 2) t := by
  have hd : HasDerivAt (fun s : ℝ ↦ x₀ / (1 - k * x₀ * s))
      ((0 * (1 - k * x₀ * t) - x₀ * -(k * x₀)) / (1 - k * x₀ * t) ^ 2) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ 1 - k * x₀ * s) (-(k * x₀)) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ k * x₀ * s) (k * x₀) t := by
        simpa using (hasDerivAt_id' t).const_mul (k * x₀)
      exact h1.const_sub 1
    exact (hasDerivAt_const t x₀).div hlin hden
  have hval : (0 * (1 - k * x₀ * t) - x₀ * -(k * x₀)) / (1 - k * x₀ * t) ^ 2 =
      k * (x₀ / (1 - k * x₀ * t)) ^ 2 := by
    field_simp [hden]
    ring
  rw [hval] at hd
  simpa only [populationExplosionSol_def] using hd

private lemma hasDerivAt_vec1_of_hasDerivAt {f : ℝ → ℝ} {f' t : ℝ}
    (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ vec1 (f s)) (vec1 f') t := by
  let incl : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.pi fun _ : Fin 1 ↦ ContinuousLinearMap.id ℝ ℝ)
  have hincl : ∀ x : ℝ, incl x = vec1 x := fun x ↦ by
    ext i
    fin_cases i
    simp [incl, vec1_zero]
  simpa only [Function.comp_def, hincl] using incl.hasFDerivAt.comp_hasDerivAt t hf

/-- On `(-∞, 1 / (k * x₀))` (for `0 < k`, `0 < x₀`), `fun t ↦ vec1 (populationExplosionSol k x₀ t)`
solves `populationExplosionODE k`. -/
theorem isQuadraticODESolAt_populationExplosionSol {k x₀ : ℝ} (hk : 0 < k) (hx₀ : 0 < x₀) :
    IsQuadraticODESolAt (populationExplosionODE k)
      (fun t ↦ vec1 (populationExplosionSol k x₀ t)) (Iio (1 / (k * x₀))) := by
  rw [isQuadraticODESolAt_iff]
  intro t ht
  have hkx : 0 < k * x₀ := mul_pos hk hx₀
  have hden : 0 < 1 - k * x₀ * t := by
    have hmul := mul_lt_mul_of_pos_left ht hkx
    rw [mul_one_div_cancel hkx.ne'] at hmul
    linarith
  have hvec := hasDerivAt_vec1_of_hasDerivAt (hasDerivAt_populationExplosionSol_of_ne hden.ne')
  refine hvec.congr_deriv ?_
  ext i
  fin_cases i
  simp [populationExplosionODE_eval_zero, vec1_zero]

/-- Uniqueness of the explicit solution to `populationExplosionODE k` on `[0, T]` when
`0 ≤ T < 1 / (k * x₀)`. -/
theorem eqOn_populationExplosionSol_of_isQuadraticODESolOn {k x₀ T : ℝ}
    (hk : 0 < k) (hx₀ : 0 < x₀) (hT0 : 0 ≤ T) (hT : T < 1 / (k * x₀))
    {X : ℝ → EuclideanSpace ℝ (Fin 1)} (hX0 : X 0 = vec1 x₀)
    (hX : IsQuadraticODESolOn (populationExplosionODE k) X (Icc 0 T)) :
    EqOn X (fun t ↦ vec1 (populationExplosionSol k x₀ t)) (Icc 0 T) := by
  have hsol := isQuadraticODESolAt_populationExplosionSol hk hx₀
  refine ODE.eqOn_Icc_of_hasDerivWithinAt_autonomous_ode (left_mem_Icc.mpr hT0)
    (by simp [hX0])
    (fun t ht ↦ ((isQuadraticODESolOn_iff _ _ _).mp hX t ht).continuousWithinAt)
    (fun t ht ↦ (hsol t (ht.2.trans_lt hT)).continuousAt.continuousWithinAt)
    ((isQuadraticODESolOn_iff _ _ _).mp hX)
    (fun t ht ↦ (hsol t (ht.2.trans_lt hT)).hasDerivWithinAt)
    (fun t _ ↦ (populationExplosionODE k).analyticAt_eval _)

/-- Vertical asymptote and finite blow-up time at `1 / (k * x₀)` for `populationExplosionSol k x₀`
whenever `0 < k` and `0 < x₀`. -/
theorem hasVerticalAsymptoteAt_populationExplosionSol {k x₀ : ℝ} (hk : 0 < k) (hx₀ : 0 < x₀) :
    HasVerticalAsymptoteAt (populationExplosionSol k x₀) (1 / (k * x₀)) ∧
      HasFiniteBlowUpTime (populationExplosionSol k x₀) := by
  have hkx : 0 < k * x₀ := mul_pos hk hx₀
  have htAs_pos : 0 < 1 / (k * x₀) := div_pos zero_lt_one hkx
  have hcont : ContinuousOn (populationExplosionSol k x₀) (Ico 0 (1 / (k * x₀))) := by
    intro t ht
    have hden : 0 < 1 - k * x₀ * t := by
      have hmul := mul_lt_mul_of_pos_left ht.2 hkx
      rw [mul_one_div_cancel hkx.ne'] at hmul
      linarith
    exact (hasDerivAt_populationExplosionSol_of_ne hden.ne').continuousAt.continuousWithinAt
  have hden_tend : Tendsto (fun t ↦ 1 - k * x₀ * t) (𝓝[<] (1 / (k * x₀))) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont_den : Continuous (fun t ↦ 1 - k * x₀ * t) :=
        continuous_const.sub (continuous_const.mul continuous_id)
      have h0 : 1 - k * x₀ * (1 / (k * x₀)) = 0 := by field_simp [hkx.ne']; ring
      simpa only [h0] using (hcont_den.continuousAt (x := 1 / (k * x₀))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Iio (1 / (k * x₀))))
    · filter_upwards [self_mem_nhdsWithin] with t (ht : t < 1 / (k * x₀))
      have hmul := mul_lt_mul_of_pos_left ht hkx
      rw [mul_one_div_cancel hkx.ne'] at hmul
      change 0 < 1 - k * x₀ * t
      linarith
  have htop : Tendsto (populationExplosionSol k x₀) (𝓝[<] (1 / (k * x₀))) atTop := by
    have hmul := tendsto_const_nhds (x := x₀) |>.pos_mul_atTop hx₀
      (tendsto_inv_nhdsGT_zero.comp hden_tend)
    refine hmul.congr fun t ↦ ?_
    rw [Function.comp_apply, ← div_eq_mul_inv, populationExplosionSol_apply]
  have hva : HasVerticalAsymptoteAt (populationExplosionSol k x₀) (1 / (k * x₀)) :=
    (hasVerticalAsymptoteAt_iff _ _).mpr ⟨htAs_pos, hcont, Or.inl htop⟩
  exact ⟨hva, (hasFiniteBlowUpTime_iff _).mpr ⟨1 / (k * x₀), hva⟩⟩

/-- Global bounded forward solution of `populationExplosionODE k` on `[0, ∞)` when `k ≥ 0` and
`x₀ ≤ 0` (showing `x₀ > 0` is sharp for finite-time blow-up). -/
theorem global_populationExplosionSol_of_nonpos {k x₀ : ℝ} (hk : 0 ≤ k) (hx₀ : x₀ ≤ 0) :
    IsQuadraticODESolAt (populationExplosionODE k)
      (fun t ↦ vec1 (populationExplosionSol k x₀ t)) (Ici 0) ∧
      ∀ t ∈ Ici (0 : ℝ),
        x₀ ≤ populationExplosionSol k x₀ t ∧ populationExplosionSol k x₀ t ≤ 0 := by
  have hden : ∀ t ∈ Ici (0 : ℝ), 1 ≤ 1 - k * x₀ * t := fun t ht ↦ by
    have hkx : k * x₀ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hk hx₀
    have hkxt : k * x₀ * t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hkx ht
    linarith
  refine ⟨?_, fun t ht ↦ ?_⟩
  · rw [isQuadraticODESolAt_iff]
    intro t ht
    have hne : 1 - k * x₀ * t ≠ 0 := by linarith [hden t ht]
    refine (hasDerivAt_vec1_of_hasDerivAt (hasDerivAt_populationExplosionSol_of_ne hne)).congr_deriv
      ?_
    ext i
    fin_cases i
    simp [populationExplosionODE_eval_zero, vec1_zero]
  · rw [populationExplosionSol_apply]
    have h1 : 1 ≤ 1 - k * x₀ * t := hden t ht
    have hpos : 0 < 1 - k * x₀ * t := by linarith
    refine ⟨?_, div_nonpos_of_nonpos_of_nonneg hx₀ hpos.le⟩
    rw [le_div_iff₀ hpos]
    nlinarith

end PopulationExplosion

/-! ### 2. Sequence and Uniform Limit Separation (Lemma 1) -/

section Lemma1

/-- Strict limit separation: if `r → rLim`, `w → wLim`, `0 < d`, and eventually `d ≤ r m - w m`,
then `wLim < rLim`. -/
theorem lt_of_tendsto_sub_ge_eventually {r w : ℕ → ℝ} {rLim wLim d : ℝ}
    (hr : Tendsto r atTop (𝓝 rLim)) (hw : Tendsto w atTop (𝓝 wLim))
    (hd : 0 < d) (hdiff : ∀ᶠ m in atTop, d ≤ r m - w m) :
    wLim < rLim := by
  have hle : d ≤ rLim - wLim := ge_of_tendsto (hr.sub hw) hdiff
  linarith

/-- Strict limit separation for all indices: if `r → rLim`, `w → wLim`, `0 < d`, and
`d ≤ r m - w m` for all `m : ℕ`, then `wLim < rLim`. -/
theorem lt_of_tendsto_sub_ge {r w : ℕ → ℝ} {rLim wLim d : ℝ}
    (hr : Tendsto r atTop (𝓝 rLim)) (hw : Tendsto w atTop (𝓝 wLim))
    (hd : 0 < d) (hdiff : ∀ m : ℕ, d ≤ r m - w m) :
    wLim < rLim :=
  lt_of_tendsto_sub_ge_eventually hr hw hd (Eventually.of_forall hdiff)

/-- Strict limit separation from index `1`: if `r → rLim`, `w → wLim`, `0 < d`, and
`d ≤ r m - w m` for all `m ≥ 1`, then `wLim < rLim`. -/
theorem lt_of_tendsto_sub_ge_nat_pos {r w : ℕ → ℝ} {rLim wLim d : ℝ}
    (hr : Tendsto r atTop (𝓝 rLim)) (hw : Tendsto w atTop (𝓝 wLim))
    (hd : 0 < d) (hdiff : ∀ m : ℕ, 1 ≤ m → d ≤ r m - w m) :
    wLim < rLim :=
  lt_of_tendsto_sub_ge_eventually hr hw hd (eventually_atTop.mpr ⟨1, hdiff⟩)

/-- Pointwise strict limit separation under uniform convergence: if `r m → rLim` and `w m → wLim`
uniformly on `I`, `0 < d`, and eventually `∀ t ∈ I, d ≤ r m t - w m t`, then `wLim t < rLim t` for
every `t ∈ I`. -/
theorem uniform_lt_of_tendstoUniformlyOn_sub_ge {ι : Type*} {r w : ℕ → ι → ℝ}
    {rLim wLim : ι → ℝ} {I : Set ι} {d : ℝ}
    (hr : TendstoUniformlyOn r rLim atTop I) (hw : TendstoUniformlyOn w wLim atTop I)
    (hd : 0 < d) (hdiff : ∀ᶠ m in atTop, ∀ t ∈ I, d ≤ r m t - w m t) :
    ∀ t ∈ I, wLim t < rLim t := by
  intro t ht
  exact lt_of_tendsto_sub_ge_eventually (hr.tendsto_at ht) (hw.tendsto_at ht) hd
    (hdiff.mono fun _ hm ↦ hm t ht)

/-- Existential strict limit separation on a nonempty compact set `I`: if `r m → rLim` and
`w m → wLim` uniformly on `I` with continuous limits, `0 < d`, and eventually
`∃ t ∈ I, d ≤ r m t - w m t`, then `∃ t ∈ I, wLim t < rLim t`. -/
theorem exists_lt_of_tendstoUniformlyOn_sub_ge {ι : Type*} [TopologicalSpace ι]
    {r w : ℕ → ι → ℝ} {rLim wLim : ι → ℝ} {I : Set ι} {d : ℝ}
    (hIc : IsCompact I) (hIne : I.Nonempty)
    (hr_cont : ContinuousOn rLim I) (hw_cont : ContinuousOn wLim I)
    (hr : TendstoUniformlyOn r rLim atTop I) (hw : TendstoUniformlyOn w wLim atTop I)
    (hd : 0 < d) (hdiff : ∀ᶠ m in atTop, ∃ t ∈ I, d ≤ r m t - w m t) :
    ∃ t ∈ I, wLim t < rLim t := by
  obtain ⟨t₀, ht₀I, ht₀max⟩ :=
    hIc.exists_isMaxOn hIne (hr_cont.sub hw_cont)
  refine ⟨t₀, ht₀I, ?_⟩
  have hle : d ≤ rLim t₀ - wLim t₀ := by
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    have hr_ev := Metric.tendstoUniformlyOn_iff.mp hr (ε / 2) (half_pos hε)
    have hw_ev := Metric.tendstoUniformlyOn_iff.mp hw (ε / 2) (half_pos hε)
    obtain ⟨m, ⟨hm_r, hm_w⟩, ⟨t, htI, hmt⟩⟩ := ((hr_ev.and hw_ev).and hdiff).exists
    have hrm : r m t - rLim t < ε / 2 := by
      have h1 := hm_r t htI
      rw [Real.dist_eq, abs_sub_comm, abs_lt] at h1
      exact h1.2
    have hwm : wLim t - w m t < ε / 2 := by
      have h1 := hm_w t htI
      rw [Real.dist_eq, abs_lt] at h1
      exact h1.2
    have ht_le : rLim t - wLim t ≤ rLim t₀ - wLim t₀ := ht₀max htI
    linarith
  linarith

end Lemma1

/-! ### 3. Coordinate Splitting and Positive-Definite Matrix Coercivity -/

section MatrixAndCoords

/-- Projection dropping the `k`-th coordinate from `EuclideanSpace ℝ (Fin (m + 1))`. -/
def dropCoord {m : ℕ} (k : Fin (m + 1)) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun j ↦ x (k.succAbove j))

/-- Defining formula for `dropCoord`. -/
theorem dropCoord_def {m : ℕ} (k : Fin (m + 1)) :
    dropCoord k = fun x ↦ WithLp.toLp 2 (fun j ↦ x (k.succAbove j)) :=
  rfl

/-- Coordinate evaluation of `dropCoord`. -/
@[simp]
theorem dropCoord_apply {m : ℕ} (k : Fin (m + 1)) (x : EuclideanSpace ℝ (Fin (m + 1)))
    (j : Fin m) :
    dropCoord k x j = x (k.succAbove j) :=
  rfl

/-- Insertion placing scalar `a` at coordinate `k` and `y : EuclideanSpace ℝ (Fin m)` at the
remaining `k.succAbove j` coordinates. -/
def insertCoord {m : ℕ} (k : Fin (m + 1)) (a : ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin (m + 1)) :=
  WithLp.toLp 2 (Fin.insertNth (α := fun _ ↦ ℝ) k a (fun j ↦ y j))

/-- Defining formula for `insertCoord`. -/
theorem insertCoord_def {m : ℕ} (k : Fin (m + 1)) (a : ℝ) :
    insertCoord k a = fun y ↦ WithLp.toLp 2 (Fin.insertNth (α := fun _ ↦ ℝ) k a (fun j ↦ y j)) :=
  rfl

/-- Coordinate `k` of `insertCoord k a y` equals `a`. -/
@[simp]
theorem insertCoord_apply_same {m : ℕ} (k : Fin (m + 1)) (a : ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    insertCoord k a y k = a :=
  Fin.insertNth_apply_same (α := fun _ ↦ ℝ) k a (fun j ↦ y j)

/-- Off-`k` coordinate `k.succAbove j` of `insertCoord k a y` equals `y j`. -/
@[simp]
theorem insertCoord_apply_succAbove {m : ℕ} (k : Fin (m + 1)) (a : ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (j : Fin m) :
    insertCoord k a y (k.succAbove j) = y j :=
  Fin.insertNth_apply_succAbove (α := fun _ ↦ ℝ) k a (fun j ↦ y j) j

/-- Linearity of `dropCoord` with respect to negation. -/
@[simp]
theorem dropCoord_neg {m : ℕ} (k : Fin (m + 1)) (x : EuclideanSpace ℝ (Fin (m + 1))) :
    dropCoord k (-x) = -(dropCoord k x) := by
  ext j
  simp

/-- Squared Euclidean distance to `insertCoord k 0 y` decomposes orthogonally into `(x k)²` and
`‖dropCoord k x - y‖²`. -/
theorem norm_sq_sub_insertCoord_zero {m : ℕ} (k : Fin (m + 1))
    (x : EuclideanSpace ℝ (Fin (m + 1))) (y : EuclideanSpace ℝ (Fin m)) :
    ‖x - insertCoord k 0 y‖ ^ 2 = (x k) ^ 2 + ‖dropCoord k x - y‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succAbove _ k, EuclideanSpace.norm_sq_eq]
  congr 1
  · simp [Real.norm_eq_abs]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp

/-- Any off-`k` coordinate squared difference `(x q - y j₀)²` is bounded by
`‖dropCoord k x - y‖²`. -/
theorem sq_sub_le_norm_sq_dropCoord {m : ℕ} {k q : Fin (m + 1)} {j₀ : Fin m}
    (hj₀ : k.succAbove j₀ = q) (x : EuclideanSpace ℝ (Fin (m + 1)))
    (y : EuclideanSpace ℝ (Fin m)) :
    (x q - y j₀) ^ 2 ≤ ‖dropCoord k x - y‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  have hsingle : ‖(dropCoord k x - y) j₀‖ ^ 2 ≤
      ∑ j : Fin m, ‖(dropCoord k x - y) j‖ ^ 2 :=
    Finset.single_le_sum (f := fun j : Fin m ↦ ‖(dropCoord k x - y) j‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j₀)
  simpa [hj₀, Real.norm_eq_abs] using hsingle

end MatrixAndCoords

/-! ### 4. Vertical Asymptote Existence and Remark -/

section VerticalAsymptoteTheorem

private lemma bddAbove_of_c_pos_arctan {m : ℕ} {q : Fin (m + 1)}
    {v : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    {J : Set ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin (m + 1))}
    (hJ_ord : J.OrdConnected) (h0J : (0 : ℝ) ∈ J)
    (hγ_sol : ∀ t ∈ J, HasDerivAt γ (v (γ t)) t)
    {lmin c_q a_qq : ℝ} (hl : 0 < lmin) (hc : 0 < c_q)
    (hlb : ∀ x, c_q + lmin * (x q - a_qq) ^ 2 ≤ v x q) :
    BddAbove J := by
  by_contra hunb
  let a : ℝ := Real.sqrt (lmin / c_q)
  let b : ℝ := Real.sqrt (c_q * lmin)
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (div_pos hl hc)
  have hb_pos : 0 < b := Real.sqrt_pos.mpr (mul_pos hc hl)
  have ha_sq : a ^ 2 = lmin / c_q := Real.sq_sqrt (div_pos hl hc).le
  have hac : a * c_q = b := by
    have hsq : (a * c_q) ^ 2 = b ^ 2 := by
      rw [mul_pow, ha_sq, Real.sq_sqrt (mul_pos hc hl).le]
      field_simp [hc.ne']
    exact (sq_eq_sq₀ (mul_nonneg ha_pos.le hc.le) hb_pos.le).mp hsq
  let T : ℝ := π / b + 1
  have hT_pos : 0 < T := by positivity
  obtain ⟨s, hsJ, hTs⟩ := not_bddAbove_iff.mp hunb T
  have hIcc : Icc 0 T ⊆ J := fun t ht ↦ hJ_ord.out h0J hsJ ⟨ht.1, ht.2.trans hTs.le⟩
  let F : ℝ → ℝ := fun t ↦ Real.arctan (a * (γ t q - a_qq)) - b * t
  have hF_deriv : ∀ t ∈ Icc 0 T,
      HasDerivAt F (1 / (1 + (a * (γ t q - a_qq)) ^ 2) * (a * v (γ t) q) - b) t := by
    intro t ht
    have hq : HasDerivAt (fun r ↦ γ r q) (v (γ t) q) t := hasDerivAt_coord (hγ_sol t (hIcc ht)) q
    have hinner : HasDerivAt (fun r ↦ a * (γ r q - a_qq)) (a * v (γ t) q) t :=
      (hq.sub_const a_qq).const_mul a
    have harctan := hinner.arctan
    have hbt : HasDerivAt (fun r : ℝ ↦ b * r) b t := by simpa using (hasDerivAt_id' t).const_mul b
    exact harctan.sub hbt
  have hF_nonneg : ∀ t ∈ Icc 0 T,
      0 ≤ 1 / (1 + (a * (γ t q - a_qq)) ^ 2) * (a * v (γ t) q) - b := by
    intro t _
    have hden_pos : 0 < 1 + (a * (γ t q - a_qq)) ^ 2 := by positivity
    have hnum_ge : a * (c_q + lmin * (γ t q - a_qq) ^ 2) ≤ a * v (γ t) q :=
      mul_le_mul_of_nonneg_left (hlb (γ t)) ha_pos.le
    have hident :
        1 / (1 + (a * (γ t q - a_qq)) ^ 2) * (a * (c_q + lmin * (γ t q - a_qq) ^ 2)) = b := by
      have hsq_eq : 1 + (a * (γ t q - a_qq)) ^ 2 = (c_q + lmin * (γ t q - a_qq) ^ 2) / c_q := by
        rw [mul_pow, ha_sq]
        field_simp [hc.ne']
      rw [hsq_eq]
      have hc_add : c_q + lmin * (γ t q - a_qq) ^ 2 ≠ 0 := by positivity
      calc
        1 / ((c_q + lmin * (γ t q - a_qq) ^ 2) / c_q) *
            (a * (c_q + lmin * (γ t q - a_qq) ^ 2))
            = a * c_q := by field_simp [hc.ne', hc_add]
        _ = b := hac
    have h1 : b ≤ 1 / (1 + (a * (γ t q - a_qq)) ^ 2) * (a * v (γ t) q) := by
      rw [← hident]
      exact mul_le_mul_of_nonneg_left hnum_ge (one_div_nonneg.mpr hden_pos.le)
    linarith
  have hF_mono : MonotoneOn F (Icc 0 T) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T)
      (fun t ht ↦ (hF_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hF_deriv t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht ↦ hF_nonneg t (interior_subset ht))
  have hF_0_le_T : F 0 ≤ F T :=
    hF_mono (left_mem_Icc.mpr hT_pos.le) (right_mem_Icc.mpr hT_pos.le) hT_pos.le
  have hF0_gt : -(π / 2) < F 0 := by
    simp only [F, mul_zero, sub_zero]
    exact Real.neg_pi_div_two_lt_arctan _
  have hFT_lt : F T < -(π / 2) := by
    have harctan_lt : Real.arctan (a * (γ T q - a_qq)) < π / 2 := Real.arctan_lt_pi_div_two _
    have hbT : π < b * T := by
      dsimp only [T]
      rw [mul_add, mul_div_cancel₀ _ hb_pos.ne']
      linarith
    dsimp only [F]
    linarith
  linarith

private lemma bddAbove_of_gt_at_time {m : ℕ} {q : Fin (m + 1)}
    {v : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    {J : Set ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin (m + 1))}
    (hJ_ord : J.OrdConnected) (hγ_sol : ∀ t ∈ J, HasDerivAt γ (v (γ t)) t)
    {lmin a_qq t₁ : ℝ} (hl : 0 < lmin) (ht₁J : t₁ ∈ J)
    (hgt : a_qq < γ t₁ q)
    (hlb : ∀ x, lmin * (x q - a_qq) ^ 2 ≤ v x q) :
    BddAbove J := by
  by_contra hunb
  let T : ℝ := 1 / (lmin * (γ t₁ q - a_qq)) + 1
  have hT_pos : 0 < T := by
    have : 0 < γ t₁ q - a_qq := sub_pos.mpr hgt
    positivity
  obtain ⟨s, hsJ, hTs⟩ := not_bddAbove_iff.mp hunb (t₁ + T)
  have hsub : ∀ r ∈ Ico 0 T, t₁ + r ∈ J := fun r hr ↦
    hJ_ord.out ht₁J hsJ ⟨by linarith [hr.1], by linarith [hr.2, hTs]⟩
  let z : ℝ → ℝ := fun r ↦ γ (t₁ + r) q - a_qq
  let z' : ℝ → ℝ := fun r ↦ v (γ (t₁ + r)) q
  have hz_cont : ContinuousOn z (Ico 0 T) := fun r hr ↦
    (((hasDerivAt_coord (hγ_sol (t₁ + r) (hsub r hr)) q).comp_const_add t₁ r).sub_const a_qq
      |>.continuousAt).continuousWithinAt
  have hz_deriv : ∀ r ∈ Ioo 0 T, HasDerivAt z (z' r) r := fun r hr ↦ by
    simpa [z, z'] using
      ((hasDerivAt_coord (hγ_sol (t₁ + r) (hsub r (Ioo_subset_Ico_self hr))) q).comp_const_add
        t₁ r).sub_const a_qq
  have hz_ineq : ∀ r ∈ Ioo 0 T, lmin * (z r) ^ (2 : ℝ) ≤ z' r := fun r _ ↦ by
    simpa [z, z', Real.rpow_two] using hlb (γ (t₁ + r))
  have hz0_pos : 0 < z 0 := by simpa [z] using sub_pos.mpr hgt
  have hT_le := ODE.positive_power_lifespan_le (a := lmin) (p := 2) (T := T)
    hl one_lt_two hz_cont hz_deriv hz_ineq hz0_pos
  have hrpow : (z 0) ^ (1 - (2 : ℝ)) / (lmin * (2 - 1)) = 1 / (lmin * (γ t₁ q - a_qq)) := by
    have h12 : (1 - (2 : ℝ) : ℝ) = -1 := by norm_num
    rw [h12, Real.rpow_neg_one, show (2 : ℝ) - 1 = 1 by norm_num, mul_one]
    simp only [z, add_zero]
    rw [div_eq_mul_inv, one_div, _root_.mul_inv_rev]
  rw [hrpow] at hT_le
  dsimp only [T] at hT_le
  linarith

private lemma exists_pos_gt_of_deriv_pos {m : ℕ} {q : Fin (m + 1)}
    {v : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    {J : Set ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin (m + 1))}
    (hJ_open : IsOpen J) (h0J : (0 : ℝ) ∈ J)
    (hγ_sol : ∀ t ∈ J, HasDerivAt γ (v (γ t)) t)
    (hpos : 0 < v (γ 0) q) :
    ∃ t₁ ∈ J, 0 < t₁ ∧ γ 0 q < γ t₁ q := by
  have hd0 : HasDerivAt (fun r ↦ γ r q) (v (γ 0) q) 0 := hasDerivAt_coord (hγ_sol 0 h0J) q
  have hslope : Tendsto (slope (fun r ↦ γ r q) 0) (𝓝[>] 0) (𝓝 (v (γ 0) q)) :=
    (hasDerivAt_iff_tendsto_slope.mp hd0).mono_left
      (nhdsWithin_mono 0 fun _ hr ↦ ne_of_gt hr)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hJ_open 0 h0J
  obtain ⟨t₁, ht₁_Ioo, ht₁_slope⟩ :=
    (Filter.Eventually.and (Ioo_mem_nhdsGT hε)
      (hslope.eventually (Ioi_mem_nhds (half_lt_self hpos)))).exists
  have ht₁J : t₁ ∈ J := hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht₁_Ioo.1]
    exact ht₁_Ioo.2)
  have hslope_pos : 0 < slope (fun r ↦ γ r q) 0 t₁ := lt_trans (half_pos hpos) ht₁_slope
  rw [slope_def_field, sub_zero, lt_div_iff₀ ht₁_Ioo.1, zero_mul, sub_pos] at hslope_pos
  exact ⟨t₁, ht₁J, ht₁_Ioo.1, hslope_pos⟩

private lemma tendsto_atTop_of_monotoneOn_not_bddAbove {f : ℝ → ℝ} {Tmax : ℝ}
    (hmono : MonotoneOn f (Ico 0 Tmax)) (hunb : ¬ BddAbove (f '' Ico 0 Tmax)) :
    Tendsto f (𝓝[<] Tmax) atTop := by
  rw [Filter.tendsto_atTop]
  intro b
  obtain ⟨y, ⟨t₀, ht₀, rfl⟩, hby⟩ := not_bddAbove_iff.mp hunb b
  filter_upwards [Ioo_mem_nhdsLT ht₀.2] with t ht
  exact le_trans hby.le (hmono ht₀ ⟨ht₀.1.trans ht.1.le, ht.2⟩ ht.1.le)

/-- Finite-time vertical asymptote for any `C¹` system on `EuclideanSpace ℝ (Fin (m + 1))` with
quadratic growth `‖v x‖ ≤ M₀ * (1 + ‖x‖²)`: if coordinate `q` dominates
`c_q + ⟪Qtilde.toEuclideanLin (dropCoord k x - A_q), dropCoord k x - A_q⟫_ℝ + υ * (x k) ^ 2`
with `Qtilde.PosDef`, `0 < υ`, `0 ≤ c_q`, and
`0 < c_q ∨ A_q j₀ < x₀ q ∨ (x₀ q = A_q j₀ ∧ x₀ k ≠ 0)`, then the maximal forward solution has a
finite blow-up time `Tmax > 0` where `γ t q → +∞`. -/
theorem exists_hasVerticalAsymptoteAt_of_contDiffOn_quadGrowth {m : ℕ} {q k : Fin (m + 1)}
    {j₀ : Fin m} (hj₀ : k.succAbove j₀ = q)
    {v : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
    (hv : ContDiffOn ℝ 1 v univ) {M₀ : ℝ} (hgrowth : ∀ x, ‖v x‖ ≤ M₀ * (1 + ‖x‖ ^ 2))
    {c_q υ : ℝ} {Qtilde : Matrix (Fin m) (Fin m) ℝ} {A_q : EuclideanSpace ℝ (Fin m)}
    (hQ : Qtilde.PosDef) (hυ : 0 < υ) (hc : 0 ≤ c_q)
    (hrep : ∀ x,
      c_q + ⟪Qtilde.toEuclideanLin (dropCoord k x - A_q), dropCoord k x - A_q⟫_ℝ +
          υ * (x k) ^ 2 ≤ v x q)
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))}
    (hinit : 0 < c_q ∨ A_q j₀ < x₀ q ∨ (x₀ q = A_q j₀ ∧ x₀ k ≠ 0)) :
    ∃ Tmax : ℝ, 0 < Tmax ∧ ∃ γ : ℝ → EuclideanSpace ℝ (Fin (m + 1)),
      γ 0 = x₀ ∧
      (∀ t ∈ Ico 0 Tmax, HasDerivAt γ (v (γ t)) t) ∧
      HasVerticalAsymptoteAt (fun t ↦ γ t q) Tmax ∧
      Tendsto (fun t ↦ γ t q) (𝓝[<] Tmax) atTop ∧
      (∀ (T : ℝ) (δ : ℝ → EuclideanSpace ℝ (Fin (m + 1))), 0 < T → δ 0 = x₀ →
        (∀ t ∈ Ico 0 T, HasDerivWithinAt δ (v (δ t)) (Ici 0) t) →
        T ≤ Tmax ∧ EqOn δ γ (Ico 0 T)) := by
  have : Nonempty (Fin m) := ⟨j₀⟩
  let lmin : ℝ := hQ.isHermitian.minEigenvalue
  have hl_pos : 0 < lmin := hQ.minEigenvalue_pos
  have hcoer_Qtilde : ∀ z : EuclideanSpace ℝ (Fin m),
      lmin * ‖z‖ ^ 2 ≤ ⟪Qtilde.toEuclideanLin z, z⟫_ℝ := fun z ↦ by
    simpa only [RCLike.re_to_real, real_inner_comm] using
      hQ.isHermitian.minEigenvalue_mul_norm_sq_le_re_inner z
  have hlb : ∀ x, c_q + lmin * (x q - A_q j₀) ^ 2 ≤ v x q := fun x ↦ by
    have hspec := hcoer_Qtilde (dropCoord k x - A_q)
    have hcoord := sq_sub_le_norm_sq_dropCoord hj₀ x A_q
    have hυ_nn : 0 ≤ υ * (x k) ^ 2 := mul_nonneg hυ.le (sq_nonneg _)
    have hmul : lmin * (x q - A_q j₀) ^ 2 ≤ lmin * ‖dropCoord k x - A_q‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hcoord hl_pos.le
    linarith [hrep x]
  have hlb0 : ∀ x, lmin * (x q - A_q j₀) ^ 2 ≤ v x q := fun x ↦ by linarith [hlb x]
  have hvq_nn : ∀ x, 0 ≤ v x q := fun x ↦ by
    have := mul_nonneg hl_pos.le (sq_nonneg (x q - A_q j₀))
    linarith [hlb x]
  obtain ⟨J, γ, hJ_open, hJ_ord, h0J, hγ0, hγ_sol, -, huniq_Ico, hescape⟩ :=
    ODE.exists_maximalSolutionOn_open isOpen_univ hv (mem_univ x₀)
  have hγ_deriv : ∀ t ∈ J, HasDerivAt γ (v (γ t)) t := fun t ht ↦ (hγ_sol t ht).2
  have hbdd : BddAbove J := by
    rcases hinit with hc_pos | hgt | ⟨heq, hxk⟩
    · exact bddAbove_of_c_pos_arctan hJ_ord h0J hγ_deriv hl_pos hc_pos hlb
    · exact bddAbove_of_gt_at_time hJ_ord hγ_deriv hl_pos h0J (hγ0.symm ▸ hgt) hlb0
    · have hv0_pos : 0 < v (γ 0) q := by
        have hq_nn : 0 ≤ ⟪Qtilde.toEuclideanLin (dropCoord k (γ 0) - A_q),
            dropCoord k (γ 0) - A_q⟫_ℝ := by
          have := hcoer_Qtilde (dropCoord k (γ 0) - A_q)
          have : 0 ≤ lmin * ‖dropCoord k (γ 0) - A_q‖ ^ 2 := mul_nonneg hl_pos.le (sq_nonneg _)
          linarith
        have hxk_sq : 0 < υ * ((γ 0) k) ^ 2 := mul_pos hυ (sq_pos_of_ne_zero (hγ0.symm ▸ hxk))
        linarith [hrep (γ 0)]
      obtain ⟨t₁, ht₁J, -, hgt1⟩ := exists_pos_gt_of_deriv_pos hJ_open h0J hγ_deriv hv0_pos
      have h0q : γ 0 q = x₀ q := congrArg (fun u ↦ u q) hγ0
      exact bddAbove_of_gt_at_time hJ_ord hγ_deriv hl_pos ht₁J (by linarith) hlb0
  have hlub : IsLUB J (sSup J) := isLUB_csSup ⟨0, h0J⟩ hbdd
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hJ_open 0 h0J
  have hhalf : ε / 2 ∈ J := hball (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
    exact half_lt_self hε)
  have hTmax_pos : 0 < sSup J := lt_of_lt_of_le (half_pos hε) (hlub.1 hhalf)
  have hIco_sub : Ico 0 (sSup J) ⊆ J := fun t ht ↦ by
    obtain ⟨s, hs, hts, -⟩ := hlub.exists_between ht.2
    exact hJ_ord.out h0J hs ⟨ht.1, hts.le⟩
  have hcont_γ : ContinuousOn γ (Ico 0 (sSup J)) := fun t ht ↦
    (hγ_deriv t (hIco_sub ht)).continuousAt.continuousWithinAt
  have hcont_q : ContinuousOn (fun t ↦ γ t q) (Ico 0 (sSup J)) := fun t ht ↦
    (hasDerivAt_coord (hγ_deriv t (hIco_sub ht)) q).continuousAt.continuousWithinAt
  have hmono_q : MonotoneOn (fun t ↦ γ t q) (Ico 0 (sSup J)) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico 0 (sSup J)) hcont_q
      (fun t ht ↦ by
        rw [interior_Ico] at ht
        exact (hasDerivAt_coord
          (hγ_deriv t (hIco_sub (Ioo_subset_Ico_self ht))) q).hasDerivWithinAt)
      (fun t ht ↦ by
        rw [interior_Ico] at ht
        exact hvq_nn (γ t))
  have hunb_q : ¬ BddAbove ((fun t ↦ γ t q) '' Ico 0 (sSup J)) := by
    rintro ⟨B, hB⟩
    let κ : ℝ := min lmin υ
    have hκ_pos : 0 < κ := lt_min hl_pos hυ
    let y₀ : EuclideanSpace ℝ (Fin (m + 1)) := insertCoord k 0 A_q
    have hM0_nn : 0 ≤ M₀ := by
      have h0 := hgrowth 0
      have h0_nn : 0 ≤ ‖v 0‖ := norm_nonneg _
      have h1 : (1 + ‖(0 : EuclideanSpace ℝ (Fin (m + 1)))‖ ^ 2 : ℝ) = 1 := by simp
      rw [h1, mul_one] at h0
      linarith
    have hquad_x : ∀ x, 1 + ‖x‖ ^ 2 ≤ (1 + 2 * ‖y₀‖ ^ 2) + (2 / κ) * v x q := by
      intro x
      have hspec := hcoer_Qtilde (dropCoord k x - A_q)
      have hcoer : κ * ‖x - y₀‖ ^ 2 ≤ v x q := by
        have horth : ‖x - y₀‖ ^ 2 = (x k) ^ 2 + ‖dropCoord k x - A_q‖ ^ 2 :=
          norm_sq_sub_insertCoord_zero k x A_q
        have hκ1 : κ ≤ lmin := min_le_left _ _
        have hκ2 : κ ≤ υ := min_le_right _ _
        have h1 : κ * ‖dropCoord k x - A_q‖ ^ 2 ≤
            ⟪Qtilde.toEuclideanLin (dropCoord k x - A_q), dropCoord k x - A_q⟫_ℝ :=
          (mul_le_mul_of_nonneg_right hκ1 (sq_nonneg _)).trans hspec
        have h2 : κ * (x k) ^ 2 ≤ υ * (x k) ^ 2 :=
          mul_le_mul_of_nonneg_right hκ2 (sq_nonneg _)
        rw [horth, mul_add]
        linarith [hrep x]
      have htri : ‖x‖ ^ 2 ≤ 2 * ‖x - y₀‖ ^ 2 + 2 * ‖y₀‖ ^ 2 := by
        have h1 : ‖x‖ ≤ ‖x - y₀‖ + ‖y₀‖ := by
          simpa [sub_add_cancel] using norm_add_le (x - y₀) y₀
        nlinarith [norm_nonneg x, norm_nonneg (x - y₀), norm_nonneg y₀,
          sq_nonneg (‖x - y₀‖ - ‖y₀‖)]
      have hdiv : 2 * ‖x - y₀‖ ^ 2 ≤ (2 / κ) * v x q := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hκ_pos]
        linarith
      linarith
    let C₁ : ℝ := M₀ * (1 + 2 * ‖y₀‖ ^ 2)
    let C₂ : ℝ := M₀ * (2 / κ)
    have hC₁_nn : 0 ≤ C₁ := by dsimp only [C₁]; positivity
    have hC₂_nn : 0 ≤ C₂ := by dsimp only [C₂]; positivity
    let R : ℝ := ‖x₀‖ + C₁ * sSup J + C₂ * (B - x₀ q)
    have hK_trap :
        ∀ t ∈ Ico 0 (sSup J), γ t ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) R := by
      intro t ht
      have hsub_t : Icc 0 t ⊆ J := fun s hs ↦ hIco_sub ⟨hs.1, hs.2.trans_lt ht.2⟩
      have hcont_t : ContinuousOn γ (uIcc 0 t) :=
        hcont_γ.mono (by rw [uIcc_of_le ht.1]; exact fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩)
      have hv_cont_t : ContinuousOn (fun s ↦ v (γ s)) (uIcc 0 t) :=
        hv.continuousOn.comp hcont_t (fun _ _ ↦ mem_univ _)
      have hvq_cont_t : ContinuousOn (fun s ↦ v (γ s) q) (uIcc 0 t) :=
        (PiLp.continuous_apply 2 (fun _ ↦ ℝ) q).comp_continuousOn hv_cont_t
      have hftc : γ t - γ 0 = ∫ s in (0 : ℝ)..t, v (γ s) :=
        (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs ↦ by
          rw [uIcc_of_le ht.1] at hs
          exact hγ_deriv s (hsub_t hs)) hv_cont_t.intervalIntegrable).symm
      have hftc_q : γ t q - γ 0 q = ∫ s in (0 : ℝ)..t, v (γ s) q :=
        (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs ↦ by
          rw [uIcc_of_le ht.1] at hs
          exact hasDerivAt_coord (hγ_deriv s (hsub_t hs)) q)
          hvq_cont_t.intervalIntegrable).symm
      have hv_int1 : IntervalIntegrable (fun s ↦ ‖v (γ s)‖) MeasureTheory.volume 0 t :=
        hv_cont_t.norm.intervalIntegrable
      have hv_int2 : IntervalIntegrable (fun s ↦ C₁ + C₂ * v (γ s) q) MeasureTheory.volume 0 t :=
        (continuousOn_const.add (continuousOn_const.mul hvq_cont_t)).intervalIntegrable
      have hnorm_le : ‖γ t - γ 0‖ ≤ ∫ s in (0 : ℝ)..t, (C₁ + C₂ * v (γ s) q) := by
        rw [hftc]
        refine (intervalIntegral.norm_integral_le_integral_norm ht.1).trans ?_
        refine intervalIntegral.integral_mono_on ht.1 hv_int1 hv_int2 fun s _ ↦ ?_
        have hg := hgrowth (γ s)
        have hqx := hquad_x (γ s)
        dsimp only [C₁, C₂]
        nlinarith
      have hlin_int :
          ∫ s in (0 : ℝ)..t, (C₁ + C₂ * v (γ s) q) = C₁ * t + C₂ * (γ t q - γ 0 q) := by
        rw [intervalIntegral.integral_add intervalIntegrable_const
            (hvq_cont_t.intervalIntegrable.const_mul C₂),
          intervalIntegral.integral_const, smul_eq_mul, sub_zero,
          intervalIntegral.integral_const_mul, hftc_q]
        ring
      have hBt : γ t q ≤ B := hB ⟨t, ht, rfl⟩
      rw [mem_closedBall_zero_iff]
      have hnorm_t : ‖γ t‖ ≤ ‖γ t - γ 0‖ + ‖γ 0‖ := by
        simpa [sub_add_cancel] using norm_add_le (γ t - γ 0) (γ 0)
      rw [hγ0] at hnorm_t hnorm_le hlin_int
      dsimp only [R]
      nlinarith [ht.1, ht.2]
    obtain ⟨t, ht_Ioo, ht_notK⟩ :=
      (Filter.Eventually.and (Ioo_mem_nhdsLT hTmax_pos)
        (hescape hbdd (closedBall 0 R) (isCompact_closedBall 0 R) (subset_univ _))).exists
    exact ht_notK (hK_trap t ⟨ht_Ioo.1.le, ht_Ioo.2⟩)
  have htop : Tendsto (fun t ↦ γ t q) (𝓝[<] (sSup J)) atTop :=
    tendsto_atTop_of_monotoneOn_not_bddAbove hmono_q hunb_q
  refine ⟨sSup J, hTmax_pos, γ, hγ0, fun t ht ↦ hγ_deriv t (hIco_sub ht),
    (hasVerticalAsymptoteAt_iff _ _).mpr ⟨hTmax_pos, hcont_q, Or.inl htop⟩, htop, ?_⟩
  intro T δ hT0 hδ0 hδ
  obtain ⟨hTJ, hδ_eq⟩ :=
    huniq_Ico T δ hT0 hδ0 fun t ht ↦ ⟨mem_univ _, hδ t ht⟩
  have hT_le : T ≤ sSup J := by
    by_contra hlt
    push Not at hlt
    have hsJ : (sSup J + T) / 2 ∈ J :=
      hTJ ⟨by linarith [hTmax_pos], by linarith⟩
    linarith [hlub.1 hsJ]
  exact ⟨hT_le, hδ_eq⟩

private lemma hasDerivWithinAt_Ico_to_Ici {m : ℕ} {S : QuadraticODE m}
    {δ : ℝ → EuclideanSpace ℝ (Fin m)} {T : ℝ}
    (hδ : IsQuadraticODESolOn S δ (Ico 0 T)) :
    ∀ t ∈ Ico 0 T, HasDerivWithinAt δ (S.eval (δ t)) (Ici 0) t := fun t ht ↦
  ((isQuadraticODESolOn_iff _ _ _).mp hδ t ht).mono_of_mem_nhdsWithin
    (mem_of_superset (inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds ht.2)) fun _ hr ↦ ⟨hr.1, hr.2⟩)

/-- Finite-time vertical asymptote for `QuadraticODE` (`D^+` case): if equation `q` admits a
quadratic decomposition with `Qtilde.PosDef`, `0 < υ`, `0 ≤ c_q`, and
`0 < c_q ∨ A_q j₀ < x₀ q ∨ (x₀ q = A_q j₀ ∧ x₀ k ≠ 0)`, then the maximal forward solution has a
finite blow-up time `Tmax > 0` where `γ t q → +∞`. -/
theorem exists_hasVerticalAsymptoteAt_of_quadraticODE_pos {m : ℕ} (S : QuadraticODE (m + 1))
    {q k : Fin (m + 1)} {j₀ : Fin m} (hj₀ : k.succAbove j₀ = q)
    {c_q υ : ℝ} {Qtilde : Matrix (Fin m) (Fin m) ℝ} {A_q : EuclideanSpace ℝ (Fin m)}
    (hQ : Qtilde.PosDef) (hυ : 0 < υ) (hc : 0 ≤ c_q)
    (hrep : ∀ x,
      S.eval x q =
        c_q + ⟪Qtilde.toEuclideanLin (dropCoord k x - A_q), dropCoord k x - A_q⟫_ℝ +
          υ * (x k) ^ 2)
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))}
    (hinit : 0 < c_q ∨ A_q j₀ < x₀ q ∨ (x₀ q = A_q j₀ ∧ x₀ k ≠ 0)) :
    ∃ Tmax : ℝ, 0 < Tmax ∧ ∃ γ : ℝ → EuclideanSpace ℝ (Fin (m + 1)),
      γ 0 = x₀ ∧
      IsQuadraticODESolAt S γ (Ico 0 Tmax) ∧
      HasVerticalAsymptoteAt (fun t ↦ γ t q) Tmax ∧
      Tendsto (fun t ↦ γ t q) (𝓝[<] Tmax) atTop ∧
      (∀ (T : ℝ) (δ : ℝ → EuclideanSpace ℝ (Fin (m + 1))), 0 < T → δ 0 = x₀ →
        IsQuadraticODESolOn S δ (Ico 0 T) → T ≤ Tmax ∧ EqOn δ γ (Ico 0 T)) := by
  obtain ⟨Tmax, hTmax, γ, hγ0, hγ_sol, hva, htop, huniq⟩ :=
    exists_hasVerticalAsymptoteAt_of_contDiffOn_quadGrowth hj₀ S.contDiffOn_eval_univ
      S.norm_eval_le_one_add_sq hQ hυ hc (fun x ↦ (hrep x).ge) hinit
  refine ⟨Tmax, hTmax, γ, hγ0, (isQuadraticODESolAt_iff _ _ _).mpr hγ_sol, hva, htop, ?_⟩
  intro T δ hT0 hδ0 hδ
  exact huniq T δ hT0 hδ0 (hasDerivWithinAt_Ico_to_Ici hδ)

/-- Finite-time vertical asymptote for `QuadraticODE` (`D^-` case): if equation `q` admits a
quadratic decomposition with `(-Qtilde).PosDef`, `υ < 0`, `c_q ≤ 0`, and
`c_q < 0 ∨ x₀ q < A_q j₀ ∨ (x₀ q = A_q j₀ ∧ x₀ k ≠ 0)`, then the maximal forward solution has a
finite blow-up time `Tmax > 0` where `γ t q → -∞`. -/
theorem exists_hasVerticalAsymptoteAt_of_quadraticODE_neg {m : ℕ} (S : QuadraticODE (m + 1))
    {q k : Fin (m + 1)} {j₀ : Fin m} (hj₀ : k.succAbove j₀ = q)
    {c_q υ : ℝ} {Qtilde : Matrix (Fin m) (Fin m) ℝ} {A_q : EuclideanSpace ℝ (Fin m)}
    (hQ : (-Qtilde).PosDef) (hυ : υ < 0) (hc : c_q ≤ 0)
    (hrep : ∀ x,
      S.eval x q =
        c_q + ⟪Qtilde.toEuclideanLin (dropCoord k x - A_q), dropCoord k x - A_q⟫_ℝ +
          υ * (x k) ^ 2)
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))}
    (hinit : c_q < 0 ∨ x₀ q < A_q j₀ ∨ (x₀ q = A_q j₀ ∧ x₀ k ≠ 0)) :
    ∃ Tmax : ℝ, 0 < Tmax ∧ ∃ γ : ℝ → EuclideanSpace ℝ (Fin (m + 1)),
      γ 0 = x₀ ∧
      IsQuadraticODESolAt S γ (Ico 0 Tmax) ∧
      HasVerticalAsymptoteAt (fun t ↦ γ t q) Tmax ∧
      Tendsto (fun t ↦ γ t q) (𝓝[<] Tmax) atBot ∧
      (∀ (T : ℝ) (δ : ℝ → EuclideanSpace ℝ (Fin (m + 1))), 0 < T → δ 0 = x₀ →
        IsQuadraticODESolOn S δ (Ico 0 T) → T ≤ Tmax ∧ EqOn δ γ (Ico 0 T)) := by
  have hrep_refl : ∀ y,
      S.reflect.eval y q =
        (-c_q) + ⟪(-Qtilde).toEuclideanLin (dropCoord k y - (-A_q)), dropCoord k y - (-A_q)⟫_ℝ +
          (-υ) * (y k) ^ 2 := by
    intro y
    have hrefl_y : S.reflect.eval y = -(S.eval (-y)) := by
      simpa [neg_neg] using S.eval_reflect_neg (-y)
    rw [hrefl_y, PiLp.neg_apply, hrep (-y)]
    have hz : dropCoord k (-y) - A_q = -(dropCoord k y - (-A_q)) := by
      rw [dropCoord_neg]
      abel
    have hinner :
        ⟪Qtilde.toEuclideanLin (-(dropCoord k y - (-A_q))), -(dropCoord k y - (-A_q))⟫_ℝ =
          -⟪(-Qtilde).toEuclideanLin (dropCoord k y - (-A_q)), dropCoord k y - (-A_q)⟫_ℝ := by
      rw [map_neg Matrix.toEuclideanLin Qtilde, LinearMap.map_neg, LinearMap.neg_apply,
        inner_neg_right]
    rw [hz, hinner]
    simp only [PiLp.neg_apply, neg_sq]
    ring
  have hinit_refl :
      0 < -c_q ∨ (-A_q) j₀ < (-x₀) q ∨ ((-x₀) q = (-A_q) j₀ ∧ (-x₀) k ≠ 0) := by
    rcases hinit with hc_neg | hlt | ⟨heq, hxk⟩
    · exact Or.inl (neg_pos.mpr hc_neg)
    · exact Or.inr (Or.inl (by simp [hlt]))
    · exact Or.inr (Or.inr ⟨by simp [heq], by simp [hxk]⟩)
  obtain ⟨Tmax, hTmax, γp, hγp0, hγp_sol, -, htop_p, huniq_p⟩ :=
    exists_hasVerticalAsymptoteAt_of_quadraticODE_pos S.reflect hj₀ hQ (neg_pos.mpr hυ)
      (neg_nonneg.mpr hc) hrep_refl hinit_refl
  let γ : ℝ → EuclideanSpace ℝ (Fin (m + 1)) := fun t ↦ -(γp t)
  have hγ0 : γ 0 = x₀ := by simp [γ, hγp0]
  have hγ_sol : IsQuadraticODESolAt S γ (Ico 0 Tmax) := by
    rw [isQuadraticODESolAt_iff]
    intro t ht
    have hdp := ((isQuadraticODESolAt_iff _ _ _).mp hγp_sol t ht).neg
    refine hdp.congr_deriv ?_
    have hrefl : S.reflect.eval (γp t) = -(S.eval (γ t)) := by
      simpa [γ, neg_neg] using S.eval_reflect_neg (γ t)
    rw [hrefl, neg_neg]
  have hbot : Tendsto (fun t ↦ γ t q) (𝓝[<] Tmax) atBot := by
    simpa only [γ, PiLp.neg_apply, Function.comp_def] using tendsto_neg_atTop_atBot.comp htop_p
  have hcont_q : ContinuousOn (fun t ↦ γ t q) (Ico 0 Tmax) := fun t ht ↦
    (hasDerivAt_coord ((isQuadraticODESolAt_iff _ _ _).mp hγ_sol t ht)
      q).continuousAt.continuousWithinAt
  have hva : HasVerticalAsymptoteAt (fun t ↦ γ t q) Tmax :=
    (hasVerticalAsymptoteAt_iff _ _).mpr ⟨hTmax, hcont_q, Or.inr hbot⟩
  refine ⟨Tmax, hTmax, γ, hγ0, hγ_sol, hva, hbot, ?_⟩
  intro T δ hT0 hδ0 hδ
  have hneg_sol : IsQuadraticODESolOn S.reflect (fun t ↦ -(δ t)) (Ico 0 T) := by
    rw [isQuadraticODESolOn_iff]
    intro t ht
    have hd := ((isQuadraticODESolOn_iff _ _ _).mp hδ t ht).neg
    refine hd.congr_deriv ?_
    rw [S.eval_reflect_neg (δ t)]
  obtain ⟨hT_le, heq_neg⟩ := huniq_p T (fun t ↦ -(δ t)) hT0 (by simp [hδ0]) hneg_sol
  refine ⟨hT_le, fun t ht ↦ ?_⟩
  have := congrArg Neg.neg (heq_neg ht)
  simpa only [γ, neg_neg] using this

/-- Submatrix specialization of `exists_hasVerticalAsymptoteAt_of_quadraticODE_pos` (`D^+` case),
with `Qtilde = Matrix.submatrix (S.q q) (Fin.succAbove k) (Fin.succAbove k)` obtained by deleting
row `k` and column `k` from `S.q q`. -/
theorem exists_hasVerticalAsymptoteAt_of_quadraticODE_submatrix_pos {m : ℕ}
    (S : QuadraticODE (m + 1)) {q k : Fin (m + 1)} {j₀ : Fin m} (hj₀ : k.succAbove j₀ = q)
    {c_q υ : ℝ} {A_q : EuclideanSpace ℝ (Fin m)}
    (hQ : (Matrix.submatrix (S.q q) (Fin.succAbove k) (Fin.succAbove k)).PosDef)
    (hυ : 0 < υ) (hc : 0 ≤ c_q)
    (hrep : ∀ x,
      S.eval x q =
        c_q +
          ⟪(Matrix.submatrix (S.q q) (Fin.succAbove k) (Fin.succAbove k)).toEuclideanLin
              (dropCoord k x - A_q),
            dropCoord k x - A_q⟫_ℝ + υ * (x k) ^ 2)
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))}
    (hinit : 0 < c_q ∨ A_q j₀ < x₀ q ∨ (x₀ q = A_q j₀ ∧ x₀ k ≠ 0)) :
    ∃ Tmax : ℝ, 0 < Tmax ∧ ∃ γ : ℝ → EuclideanSpace ℝ (Fin (m + 1)),
      γ 0 = x₀ ∧
      IsQuadraticODESolAt S γ (Ico 0 Tmax) ∧
      HasVerticalAsymptoteAt (fun t ↦ γ t q) Tmax ∧
      Tendsto (fun t ↦ γ t q) (𝓝[<] Tmax) atTop ∧
      (∀ (T : ℝ) (δ : ℝ → EuclideanSpace ℝ (Fin (m + 1))), 0 < T → δ 0 = x₀ →
        IsQuadraticODESolOn S δ (Ico 0 T) → T ≤ Tmax ∧ EqOn δ γ (Ico 0 T)) :=
  exists_hasVerticalAsymptoteAt_of_quadraticODE_pos S hj₀ hQ hυ hc hrep hinit

/-- Submatrix specialization of `exists_hasVerticalAsymptoteAt_of_quadraticODE_neg` (`D^-` case),
with `Qtilde = Matrix.submatrix (S.q q) (Fin.succAbove k) (Fin.succAbove k)` obtained by deleting
row `k` and column `k` from `S.q q`. -/
theorem exists_hasVerticalAsymptoteAt_of_quadraticODE_submatrix_neg {m : ℕ}
    (S : QuadraticODE (m + 1)) {q k : Fin (m + 1)} {j₀ : Fin m} (hj₀ : k.succAbove j₀ = q)
    {c_q υ : ℝ} {A_q : EuclideanSpace ℝ (Fin m)}
    (hQ : (-(Matrix.submatrix (S.q q) (Fin.succAbove k) (Fin.succAbove k))).PosDef)
    (hυ : υ < 0) (hc : c_q ≤ 0)
    (hrep : ∀ x,
      S.eval x q =
        c_q +
          ⟪(Matrix.submatrix (S.q q) (Fin.succAbove k) (Fin.succAbove k)).toEuclideanLin
              (dropCoord k x - A_q),
            dropCoord k x - A_q⟫_ℝ + υ * (x k) ^ 2)
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))}
    (hinit : c_q < 0 ∨ x₀ q < A_q j₀ ∨ (x₀ q = A_q j₀ ∧ x₀ k ≠ 0)) :
    ∃ Tmax : ℝ, 0 < Tmax ∧ ∃ γ : ℝ → EuclideanSpace ℝ (Fin (m + 1)),
      γ 0 = x₀ ∧
      IsQuadraticODESolAt S γ (Ico 0 Tmax) ∧
      HasVerticalAsymptoteAt (fun t ↦ γ t q) Tmax ∧
      Tendsto (fun t ↦ γ t q) (𝓝[<] Tmax) atBot ∧
      (∀ (T : ℝ) (δ : ℝ → EuclideanSpace ℝ (Fin (m + 1))), 0 < T → δ 0 = x₀ →
        IsQuadraticODESolOn S δ (Ico 0 T) → T ≤ Tmax ∧ EqOn δ γ (Ico 0 T)) :=
  exists_hasVerticalAsymptoteAt_of_quadraticODE_neg S hj₀ hQ hυ hc hrep hinit

/-- Finite-time blow-up for `gotthansPetrzelaODE a b α`: when `0 < α` and
`0 < x₀ 2 ∨ (x₀ 2 = 0 ∧ (x₀ 0 ≠ 0 ∨ x₀ 1 ≠ 0))`, the third coordinate has a vertical asymptote at
finite time `Tmax > 0`. -/
theorem gotthansPetrzelaODE_hasVerticalAsymptoteAt {a b α : ℝ} (hα : 0 < α)
    {x₀ : EuclideanSpace ℝ (Fin 3)}
    (hinit : 0 < x₀ 2 ∨ (x₀ 2 = 0 ∧ (x₀ 0 ≠ 0 ∨ x₀ 1 ≠ 0))) :
    ∃ Tmax : ℝ, 0 < Tmax ∧ ∃ γ : ℝ → EuclideanSpace ℝ (Fin 3),
      γ 0 = x₀ ∧
      IsQuadraticODESolAt (gotthansPetrzelaODE a b α) γ (Ico 0 Tmax) ∧
      HasVerticalAsymptoteAt (fun t ↦ γ t 2) Tmax ∧
      HasFiniteBlowUpTime (fun t ↦ γ t 2) := by
  let Qtilde : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j : Fin 2 ↦ match i, j with | 0, 0 => 1 | 1, 1 => α | _, _ => 0
  have hQ : Qtilde.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Qtilde]
    · intro z hz
      have hquad : star z ⬝ᵥ Qtilde.mulVec z = (z 0) ^ 2 + α * (z 1) ^ 2 := by
        simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Qtilde, sq]
        ring
      rw [hquad]
      have hnz : z 0 ≠ 0 ∨ z 1 ≠ 0 := by
        by_contra hboth
        apply hz
        ext i
        fin_cases i
        · simp [not_ne_iff.mp (not_or.mp hboth).1]
        · simp [not_ne_iff.mp (not_or.mp hboth).2]
      rcases hnz with h0 | h1
      · have : 0 < (z 0) ^ 2 := sq_pos_of_ne_zero h0
        nlinarith [sq_nonneg (z 1)]
      · have : 0 < α * (z 1) ^ 2 := mul_pos hα (sq_pos_of_ne_zero h1)
        nlinarith [sq_nonneg (z 0)]
  have hcase : ∀ (k : Fin 3) (j₀ : Fin 2) (hj₀ : k.succAbove j₀ = 2)
      (hinner_eq : ∀ x : EuclideanSpace ℝ (Fin 3),
        (x 0) ^ 2 + (x 1) ^ 2 + α * (x 2) ^ 2 =
          0 + ⟪Qtilde.toEuclideanLin (dropCoord k x - 0), dropCoord k x - 0⟫_ℝ + 1 * (x k) ^ 2)
      (hi : 0 < x₀ 2 ∨ (x₀ 2 = 0 ∧ x₀ k ≠ 0)),
      ∃ Tmax : ℝ, 0 < Tmax ∧ ∃ γ : ℝ → EuclideanSpace ℝ (Fin 3),
        γ 0 = x₀ ∧
        IsQuadraticODESolAt (gotthansPetrzelaODE a b α) γ (Ico 0 Tmax) ∧
        HasVerticalAsymptoteAt (fun t ↦ γ t 2) Tmax ∧
        HasFiniteBlowUpTime (fun t ↦ γ t 2) := by
    intro k j₀ hj₀ hinner_eq hi
    have hinit' :
        (0 : ℝ) < 0 ∨ (0 : EuclideanSpace ℝ (Fin 2)) j₀ < x₀ 2 ∨
          (x₀ 2 = (0 : EuclideanSpace ℝ (Fin 2)) j₀ ∧ x₀ k ≠ 0) := by
      rcases hi with hpos | ⟨hz, hxk⟩
      · exact Or.inr (Or.inl (by simpa using hpos))
      · exact Or.inr (Or.inr ⟨by simpa using hz, hxk⟩)
    obtain ⟨Tmax, hTmax, γ, hγ0, hγ_sol, hva, -, -⟩ :=
      exists_hasVerticalAsymptoteAt_of_quadraticODE_pos (gotthansPetrzelaODE a b α) hj₀ hQ
        zero_lt_one le_rfl (fun x ↦ by simp [hinner_eq x]) hinit'
    exact ⟨Tmax, hTmax, γ, hγ0, hγ_sol, hva, (hasFiniteBlowUpTime_iff _).mpr ⟨Tmax, hva⟩⟩
  rcases hinit with hpos | ⟨hz, h0 | h1⟩
  · refine hcase 0 1 (by decide) (fun x ↦ ?_) (Or.inl hpos)
    rw [sub_zero, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [← Matrix.toEuclideanCLM_apply (𝕜 := ℝ), Matrix.toEuclideanCLM_apply_apply,
      dropCoord_apply, RCLike.inner_apply', conj_trivial, Qtilde, Matrix.of_apply,
      Fin.succAbove_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.sum_univ_two]
    ring
  · refine hcase 0 1 (by decide) (fun x ↦ ?_) (Or.inr ⟨hz, h0⟩)
    rw [sub_zero, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [← Matrix.toEuclideanCLM_apply (𝕜 := ℝ), Matrix.toEuclideanCLM_apply_apply,
      dropCoord_apply, RCLike.inner_apply', conj_trivial, Qtilde, Matrix.of_apply,
      Fin.succAbove_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.sum_univ_two]
    ring
  · refine hcase 1 1 (by decide) (fun x ↦ ?_) (Or.inr ⟨hz, h1⟩)
    rw [sub_zero, PiLp.inner_apply, Fin.sum_univ_two]
    have hs0 : (1 : Fin 3).succAbove 0 = 0 := by decide
    have hs1 : (1 : Fin 3).succAbove 1 = 2 := by decide
    simp only [← Matrix.toEuclideanCLM_apply (𝕜 := ℝ), Matrix.toEuclideanCLM_apply_apply,
      dropCoord_apply, RCLike.inner_apply', conj_trivial, Qtilde, Matrix.of_apply,
      hs0, hs1, Fin.sum_univ_two]
    ring

end VerticalAsymptoteTheorem

/-! ### 5. General FGBFI Asymptote Localization (Section 4, lines 562–570) -/

section FGBFIAsymptoteLocalization

/-- No-overshoot bound for explosive quadratic ODEs: if `γ` solves `S : QuadraticODE n` on
`[0, Tmax)` and `‖γ t‖ → ∞` as `t → Tmax⁻`, then from any `t₀ ∈ [0, Tmax)` and for any `δ > 0`,
the FGBFI step `fgbfiTau S (γ t₀) δ` satisfies `t₀ + fgbfiTau S (γ t₀) δ < Tmax`. -/
theorem t₀_add_fgbfiTau_lt_of_tendsto_norm_atTop {n : ℕ} (S : QuadraticODE n)
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} {Tmax : ℝ}
    (hsol : IsQuadraticODESolOn S γ (Ico 0 Tmax))
    (hblow : Tendsto (fun t ↦ ‖γ t‖) (𝓝[<] Tmax) atTop)
    {t₀ δ : ℝ} (ht₀ : t₀ ∈ Ico 0 Tmax) (hδ : 0 < δ) :
    t₀ + fgbfiTau S (γ t₀) δ < Tmax := by
  by_contra hge
  push Not at hge
  have heq : EqOn γ (fun t ↦ fgbfiSeries S (γ t₀) (t - t₀)) (Ico t₀ Tmax) := by
    intro t ht
    have hle : t₀ ≤ t := ht.1
    have hsub1 : Icc t₀ t ⊆ Ico 0 Tmax := fun s hs ↦
      ⟨ht₀.1.trans hs.1, hs.2.trans_lt ht.2⟩
    have hsub2 : Icc t₀ t ⊆ Icc (t₀ - fgbfiTau S (γ t₀) δ) (t₀ + fgbfiTau S (γ t₀) δ) :=
      fun s hs ↦ ⟨by linarith [hs.1, fgbfiTau_pos S (γ t₀) hδ], by linarith [hs.2, ht.2]⟩
    have hsol_sub : IsQuadraticODESolOn S γ (Icc t₀ t) := fun s hs ↦
      ((isQuadraticODESolOn_iff _ _ _).mp hsol s (hsub1 hs)).mono hsub1
    exact eq_fgbfiSeries_of_isQuadraticODESolOn S hδ ⟨le_rfl, hle⟩ hsub2 hsol_sub ⟨hle, le_rfl⟩
  have habs_le : |Tmax - t₀| ≤ fgbfiTau S (γ t₀) δ := by
    rw [abs_of_nonneg (sub_nonneg.mpr ht₀.2.le)]
    linarith
  have han : AnalyticAt ℝ (fgbfiSeries S (γ t₀)) (Tmax - t₀) :=
    analyticAt_fgbfiSeries_of_abs_le S (γ t₀) hδ habs_le
  have hsub_ca : ContinuousAt (fun t : ℝ ↦ t - t₀) Tmax :=
    continuousAt_id.sub continuousAt_const
  have hcont_norm : ContinuousAt (fun t ↦ ‖fgbfiSeries S (γ t₀) (t - t₀)‖) Tmax :=
    (han.continuousAt.comp (f := fun t : ℝ ↦ t - t₀) hsub_ca).norm
  have htend_norm : Tendsto (fun t ↦ ‖fgbfiSeries S (γ t₀) (t - t₀)‖) (𝓝[<] Tmax)
      (𝓝 ‖fgbfiSeries S (γ t₀) (Tmax - t₀)‖) :=
    hcont_norm.tendsto.mono_left nhdsWithin_le_nhds
  have hev : (fun t ↦ ‖γ t‖) =ᶠ[𝓝[<] Tmax] (fun t ↦ ‖fgbfiSeries S (γ t₀) (t - t₀)‖) := by
    filter_upwards [Ioo_mem_nhdsLT ht₀.2] with t ht
    rw [heq ⟨ht.1.le, ht.2⟩]
  exact not_tendsto_nhds_of_tendsto_atTop (hblow.congr' hev) _ htend_norm

/-- Coordinate-asymptote specialization of `t₀_add_fgbfiTau_lt_of_tendsto_norm_atTop` when a
single coordinate `q` has a vertical asymptote at `Tmax`. -/
theorem t₀_add_fgbfiTau_lt_of_hasVerticalAsymptoteAt {n : ℕ} (S : QuadraticODE n)
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} {q : Fin n} {Tmax : ℝ}
    (hsol : IsQuadraticODESolOn S γ (Ico 0 Tmax))
    (hva : HasVerticalAsymptoteAt (fun t ↦ γ t q) Tmax)
    {t₀ δ : ℝ} (ht₀ : t₀ ∈ Ico 0 Tmax) (hδ : 0 < δ) :
    t₀ + fgbfiTau S (γ t₀) δ < Tmax := by
  have hnorm_ge : ∀ t : ℝ, |γ t q| ≤ ‖γ t‖ := fun t ↦ by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (γ t) q
  have hblow : Tendsto (fun t ↦ ‖γ t‖) (𝓝[<] Tmax) atTop := by
    rcases (hasVerticalAsymptoteAt_iff _ _).mp hva with ⟨_, _, htop | hbot⟩
    · refine tendsto_atTop_mono (fun t ↦ (le_abs_self _).trans (hnorm_ge t)) htop
    · refine tendsto_atTop_mono (fun t ↦ (neg_le_abs _).trans (hnorm_ge t))
        (tendsto_neg_atBot_atTop.comp hbot)
  exact t₀_add_fgbfiTau_lt_of_tendsto_norm_atTop S hsol hblow ht₀ hδ

/-- Iterated FGBFI time sequence `t_l` starting at `t_0 = 0` and advancing by
`fgbfiTau S (γ t_l) δ`. -/
def fgbfiAsymptoteTimes {n : ℕ} (S : QuadraticODE n) (γ : ℝ → EuclideanSpace ℝ (Fin n))
    (δ : ℝ) : ℕ → ℝ
  | 0 => 0
  | l + 1 => fgbfiAsymptoteTimes S γ δ l + fgbfiTau S (γ (fgbfiAsymptoteTimes S γ δ l)) δ

/-- Initial time `fgbfiAsymptoteTimes S γ δ 0 = 0`. -/
@[simp]
theorem fgbfiAsymptoteTimes_zero {n : ℕ} (S : QuadraticODE n)
    (γ : ℝ → EuclideanSpace ℝ (Fin n)) (δ : ℝ) :
    fgbfiAsymptoteTimes S γ δ 0 = 0 :=
  rfl

/-- Recurrence step for `fgbfiAsymptoteTimes`. -/
theorem fgbfiAsymptoteTimes_succ {n : ℕ} (S : QuadraticODE n)
    (γ : ℝ → EuclideanSpace ℝ (Fin n)) (δ : ℝ) (l : ℕ) :
    fgbfiAsymptoteTimes S γ δ (l + 1) =
      fgbfiAsymptoteTimes S γ δ l + fgbfiTau S (γ (fgbfiAsymptoteTimes S γ δ l)) δ :=
  rfl

/-- Every iterated FGBFI time `t_l` remains strictly inside `[0, Tmax)`. -/
theorem fgbfiAsymptoteTimes_mem_Ico {n : ℕ} (S : QuadraticODE n)
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} {Tmax δ : ℝ} (hTmax : 0 < Tmax) (hδ : 0 < δ)
    (hsol : IsQuadraticODESolOn S γ (Ico 0 Tmax))
    (hblow : Tendsto (fun t ↦ ‖γ t‖) (𝓝[<] Tmax) atTop) (l : ℕ) :
    fgbfiAsymptoteTimes S γ δ l ∈ Ico 0 Tmax := by
  induction l with
  | zero => exact ⟨le_rfl, hTmax⟩
  | succ l ih =>
    rw [fgbfiAsymptoteTimes_succ]
    refine ⟨?_, t₀_add_fgbfiTau_lt_of_tendsto_norm_atTop S hsol hblow ih hδ⟩
    exact add_nonneg ih.1 (fgbfiTau_pos S _ hδ).le

/-- Strict monotonicity of the FGBFI localization times `t_l` when `0 < δ`. -/
theorem fgbfiAsymptoteTimes_strictMono {n : ℕ} (S : QuadraticODE n)
    (γ : ℝ → EuclideanSpace ℝ (Fin n)) {δ : ℝ} (hδ : 0 < δ) :
    StrictMono (fgbfiAsymptoteTimes S γ δ) :=
  strictMono_nat_of_lt_succ fun l ↦ by
    rw [fgbfiAsymptoteTimes_succ]
    linarith [fgbfiTau_pos S (γ (fgbfiAsymptoteTimes S γ δ l)) hδ]

/-- FGBFI asymptote localization: for any `QuadraticODE` solution `γ` on `[0, Tmax)` blowing up at
`Tmax > 0`, the iterated step times `fgbfiAsymptoteTimes S γ δ l` approach `Tmax` monotonically
from below without ever jumping over `Tmax`. -/
theorem tendsto_fgbfiAsymptoteTimes {n : ℕ} (S : QuadraticODE n)
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} {Tmax δ : ℝ} (hTmax : 0 < Tmax) (hδ : 0 < δ)
    (hsol : IsQuadraticODESolOn S γ (Ico 0 Tmax))
    (hblow : Tendsto (fun t ↦ ‖γ t‖) (𝓝[<] Tmax) atTop) :
    Tendsto (fgbfiAsymptoteTimes S γ δ) atTop (𝓝 Tmax) := by
  let t := fgbfiAsymptoteTimes S γ δ
  have hmem : ∀ l, t l ∈ Ico 0 Tmax :=
    fgbfiAsymptoteTimes_mem_Ico S hTmax hδ hsol hblow
  have hmono : Monotone t := (fgbfiAsymptoteTimes_strictMono S γ hδ).monotone
  have hbdd : BddAbove (range t) := ⟨Tmax, forall_mem_range.mpr fun l ↦ (hmem l).2.le⟩
  set L : ℝ := ⨆ l, t l
  have htendL : Tendsto t atTop (𝓝 L) := tendsto_atTop_ciSup hmono hbdd
  have hL_le : L ≤ Tmax := ciSup_le fun l ↦ (hmem l).2.le
  have h0_le_L : 0 ≤ L := le_ciSup_of_le hbdd 0 (by simp [t])
  by_contra hne
  have hL_lt : L < Tmax := lt_of_le_of_ne hL_le (by
    intro hEq
    rw [hEq] at htendL
    exact hne htendL)
  have hcont : ContinuousOn γ (Icc 0 L) := fun s hs ↦
    (((isQuadraticODESolOn_iff _ _ _).mp hsol s ⟨hs.1, hs.2.trans_lt hL_lt⟩).mono
      (Icc_subset_Ico_right hL_lt)).continuousWithinAt
  obtain ⟨R, hR⟩ := (isCompact_Icc.image_of_continuousOn hcont).isBounded.subset_closedBall 0
  let τmin : ℝ :=
    1 / (‖S.b0‖ + (‖Matrix.toEuclideanCLM (𝕜 := ℝ) S.b1‖ + 2 * S.mu) * max R 1 +
      S.mu * (max R 1) ^ 2 + δ)
  have hτmin_pos : 0 < τmin := by
    have hb0 : 0 ≤ ‖S.b0‖ := norm_nonneg _
    have hb1 : 0 ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) S.b1‖ := norm_nonneg _
    have hmu : 0 ≤ S.mu := S.mu_nonneg
    have hR1 : 0 ≤ max R 1 := zero_le_one.trans (le_max_right R 1)
    dsimp only [τmin]
    positivity
  have hdiff_ge : ∀ l, τmin ≤ t (l + 1) - t l := fun l ↦ by
    have ht_Icc : t l ∈ Icc 0 L := ⟨(hmem l).1, le_ciSup hbdd l⟩
    have hball : γ (t l) ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R :=
      hR ⟨t l, ht_Icc, rfl⟩
    have htau := fgbfiTau_ge_of_mem_closedBall S hδ hball
    change τmin ≤ fgbfiAsymptoteTimes S γ δ (l + 1) - fgbfiAsymptoteTimes S γ δ l
    rw [fgbfiAsymptoteTimes_succ, add_sub_cancel_left]
    exact htau
  have hdiff_tend : Tendsto (fun l ↦ t (l + 1) - t l) atTop (𝓝 (L - L)) :=
    (htendL.comp (tendsto_add_atTop_nat 1)).sub htendL
  rw [sub_self] at hdiff_tend
  have h0_ge := ge_of_tendsto hdiff_tend (Eventually.of_forall hdiff_ge)
  linarith

/-- Approximating `π` via `tanExplosionODE`: applying the FGBFI localization sequence to
`tanExplosionODE` along `t ↦ vec1 (Real.tan t)` produces a strictly increasing sequence of times
below `π / 2` whose doubles converge to `π`. -/
theorem tendsto_two_mul_fgbfiAsymptoteTimes_tanExplosionODE {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun l ↦ 2 * fgbfiAsymptoteTimes tanExplosionODE (fun t ↦ vec1 (Real.tan t)) δ l)
      atTop (𝓝 π) := by
  have hsol : IsQuadraticODESolOn tanExplosionODE (fun t ↦ vec1 (Real.tan t)) (Ico 0 (π / 2)) :=
    fun t ht ↦
      (isQuadraticODESolAt_tanExplosionODE_tan t
        ⟨lt_of_lt_of_le (neg_lt_zero.mpr Real.pi_div_two_pos) ht.1, ht.2⟩).hasDerivWithinAt
  have hnorm_tan : Tendsto (fun t ↦ ‖vec1 (Real.tan t)‖) (𝓝[<] (π / 2)) atTop := by
    have htan_top : Tendsto Real.tan (𝓝[<] (π / 2)) atTop := by
      have hva := hasVerticalAsymptoteAt_tan_pi_div_two
      rcases (hasVerticalAsymptoteAt_iff _ _).mp hva with ⟨_, _, htop | hbot⟩
      · exact htop
      · exfalso
        obtain ⟨t, ht_Ioo, ht_lt⟩ :=
          (Filter.Eventually.and (Ioo_mem_nhdsLT Real.pi_div_two_pos)
            (hbot.eventually (eventually_lt_atBot 0))).exists
        have hnn : 0 ≤ Real.tan t :=
          Real.tan_nonneg_of_nonneg_of_le_pi_div_two ht_Ioo.1.le ht_Ioo.2.le
        linarith
    refine htan_top.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT Real.pi_div_two_pos] with t ht
    rw [norm_vec1, abs_of_nonneg (Real.tan_nonneg_of_nonneg_of_le_pi_div_two ht.1.le ht.2.le)]
  have htend := tendsto_fgbfiAsymptoteTimes tanExplosionODE Real.pi_div_two_pos hδ hsol hnorm_tan
  simpa only [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using htend.const_mul (2 : ℝ)

/-- Purely recursive FGBFI power-series orbit `(t_l, X_l)` generated from `(S, x₀, δ)` without
evaluating the trajectory `γ` at intermediate steps. -/
def fgbfiSeriesOrbit {n : ℕ} (S : QuadraticODE n) (x₀ : EuclideanSpace ℝ (Fin n))
    (δ : ℝ) : ℕ → ℝ × EuclideanSpace ℝ (Fin n)
  | 0 => (0, x₀)
  | l + 1 =>
    let st := fgbfiSeriesOrbit S x₀ δ l
    let dt := fgbfiTau S st.2 δ
    (st.1 + dt, fgbfiSeries S st.2 dt)

/-- Initial state `fgbfiSeriesOrbit S x₀ δ 0 = (0, x₀)`. -/
@[simp]
theorem fgbfiSeriesOrbit_zero {n : ℕ} (S : QuadraticODE n)
    (x₀ : EuclideanSpace ℝ (Fin n)) (δ : ℝ) :
    fgbfiSeriesOrbit S x₀ δ 0 = (0, x₀) :=
  rfl

/-- Recurrence step for `fgbfiSeriesOrbit`. -/
theorem fgbfiSeriesOrbit_succ {n : ℕ} (S : QuadraticODE n)
    (x₀ : EuclideanSpace ℝ (Fin n)) (δ : ℝ) (l : ℕ) :
    fgbfiSeriesOrbit S x₀ δ (l + 1) =
      let st := fgbfiSeriesOrbit S x₀ δ l
      let dt := fgbfiTau S st.2 δ
      (st.1 + dt, fgbfiSeries S st.2 dt) :=
  rfl

/-- Exact agreement between the purely recursive FGBFI power-series orbit `fgbfiSeriesOrbit` and
the trajectory evaluation `(t_l, γ t_l)` along any explosive solution `γ` on `[0, Tmax)`. -/
theorem fgbfiSeriesOrbit_eq_asymptoteTimes {n : ℕ} (S : QuadraticODE n)
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} {Tmax δ : ℝ} (hTmax : 0 < Tmax) (hδ : 0 < δ)
    (hsol : IsQuadraticODESolOn S γ (Ico 0 Tmax))
    (hblow : Tendsto (fun t ↦ ‖γ t‖) (𝓝[<] Tmax) atTop) (l : ℕ) :
    (fgbfiSeriesOrbit S (γ 0) δ l).1 = fgbfiAsymptoteTimes S γ δ l ∧
      (fgbfiSeriesOrbit S (γ 0) δ l).2 = γ (fgbfiAsymptoteTimes S γ δ l) := by
  induction l with
  | zero => simp
  | succ l ih =>
    obtain ⟨ih1, ih2⟩ := ih
    let t_l := fgbfiAsymptoteTimes S γ δ l
    let dt := fgbfiTau S (γ t_l) δ
    have hdt_pos : 0 < dt := fgbfiTau_pos S (γ t_l) hδ
    have ht_mem : t_l ∈ Ico 0 Tmax := fgbfiAsymptoteTimes_mem_Ico S hTmax hδ hsol hblow l
    have ht_next_lt : t_l + dt < Tmax :=
      t₀_add_fgbfiTau_lt_of_tendsto_norm_atTop S hsol hblow ht_mem hδ
    have ht₀ : t_l ∈ Icc t_l (t_l + dt) := ⟨le_rfl, by linarith⟩
    have hsub_tau : Icc t_l (t_l + dt) ⊆ Icc (t_l - dt) (t_l + dt) :=
      fun s hs ↦ ⟨by linarith [hs.1], hs.2⟩
    have hsub_Ico : Icc t_l (t_l + dt) ⊆ Ico 0 Tmax :=
      fun s hs ↦ ⟨ht_mem.1.trans hs.1, hs.2.trans_lt ht_next_lt⟩
    have hsol_Icc : IsQuadraticODESolOn S γ (Icc t_l (t_l + dt)) := fun s hs ↦
      ((isQuadraticODESolOn_iff _ _ _).mp hsol s (hsub_Ico hs)).mono hsub_Ico
    have heq := eq_fgbfiSeries_of_isQuadraticODESolOn S hδ ht₀ hsub_tau hsol_Icc
    have hγ_next : γ (t_l + dt) = fgbfiSeries S (γ t_l) dt := by
      have h := heq (right_mem_Icc.mpr (by linarith : t_l ≤ t_l + dt))
      simpa only [add_sub_cancel_left] using h
    rw [fgbfiSeriesOrbit_succ, fgbfiAsymptoteTimes_succ]
    dsimp only
    rw [ih1, ih2]
    exact ⟨rfl, hγ_next.symm⟩

/-- Convergence of the recursive FGBFI orbit times `(fgbfiSeriesOrbit S (γ 0) δ l).1` to the
blow-up time `Tmax`. -/
theorem tendsto_fgbfiSeriesOrbit_fst {n : ℕ} (S : QuadraticODE n)
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} {Tmax δ : ℝ} (hTmax : 0 < Tmax) (hδ : 0 < δ)
    (hsol : IsQuadraticODESolOn S γ (Ico 0 Tmax))
    (hblow : Tendsto (fun t ↦ ‖γ t‖) (𝓝[<] Tmax) atTop) :
    Tendsto (fun l ↦ (fgbfiSeriesOrbit S (γ 0) δ l).1) atTop (𝓝 Tmax) := by
  refine (tendsto_fgbfiAsymptoteTimes S hTmax hδ hsol hblow).congr fun l ↦ ?_
  exact (fgbfiSeriesOrbit_eq_asymptoteTimes S hTmax hδ hsol hblow l).1.symm

/-- Recursive approximation of `π` via `fgbfiSeriesOrbit tanExplosionODE 0 δ`: doubling the
step times generated from `0` yields a sequence converging to `π`. -/
theorem tendsto_two_mul_fgbfiSeriesOrbit_tanExplosionODE {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun l ↦ 2 * (fgbfiSeriesOrbit tanExplosionODE 0 δ l).1) atTop (𝓝 π) := by
  have hsol : IsQuadraticODESolOn tanExplosionODE (fun t ↦ vec1 (Real.tan t)) (Ico 0 (π / 2)) :=
    fun t ht ↦
      (isQuadraticODESolAt_tanExplosionODE_tan t
        ⟨lt_of_lt_of_le (neg_lt_zero.mpr Real.pi_div_two_pos) ht.1, ht.2⟩).hasDerivWithinAt
  have hnorm_tan : Tendsto (fun t ↦ ‖vec1 (Real.tan t)‖) (𝓝[<] (π / 2)) atTop := by
    have htan_top : Tendsto Real.tan (𝓝[<] (π / 2)) atTop := by
      have hva := hasVerticalAsymptoteAt_tan_pi_div_two
      rcases (hasVerticalAsymptoteAt_iff _ _).mp hva with ⟨_, _, htop | hbot⟩
      · exact htop
      · exfalso
        obtain ⟨t, ht_Ioo, ht_lt⟩ :=
          (Filter.Eventually.and (Ioo_mem_nhdsLT Real.pi_div_two_pos)
            (hbot.eventually (eventually_lt_atBot 0))).exists
        have hnn : 0 ≤ Real.tan t :=
          Real.tan_nonneg_of_nonneg_of_le_pi_div_two ht_Ioo.1.le ht_Ioo.2.le
        linarith
    refine htan_top.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT Real.pi_div_two_pos] with t ht
    rw [norm_vec1, abs_of_nonneg (Real.tan_nonneg_of_nonneg_of_le_pi_div_two ht.1.le ht.2.le)]
  have h0 : vec1 (Real.tan 0) = 0 := by
    ext i
    fin_cases i
    simp
  have htend := tendsto_fgbfiSeriesOrbit_fst tanExplosionODE Real.pi_div_two_pos hδ hsol hnorm_tan
  rw [h0] at htend
  simpa only [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using htend.const_mul (2 : ℝ)

end FGBFIAsymptoteLocalization

end Papers.arxiv_2206_08195

end

