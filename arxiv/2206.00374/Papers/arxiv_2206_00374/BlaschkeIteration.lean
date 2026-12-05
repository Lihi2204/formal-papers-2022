module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gustavo R. Ferreira, "A note on forward
   iteration of inner functions", arXiv:2206.00374 (v1), https://arxiv.org/abs/2206.00374, DOI:
   https://doi.org/10.1112/blms.12779. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.BlaschkeRybkin
public import PaperLib.Analysis.Complex.InnerSubordination

import PaperLib.Analysis.CoronaCauchyBeltrami.BlaschkeFactor
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import TauCeti.Analysis.Complex.Conformal.Hurwitz
import TauCeti.Analysis.Complex.Herglotz
import TauCeti.Analysis.Complex.Poisson.Basic
import TauCeti.MeasureTheory.Integral.Circle.Haar

/-!
# Forward Iteration of Finite Blaschke Products and Boundary $L^1$ Convergence

Formalization of `\label{lem:zeros}`, and `\label{thm:boundary}` —
including the compiling counterexample to the unguarded statement of `\label{thm:boundary}` and its
sharp repaired form — from G. R. Ferreira, *A note on forward iteration of inner functions*
(`arXiv:2206.00374`).

## Main declarations

- `Papers.arxiv_2206_00374.blaschkeForwardIter`,
  `Papers.arxiv_2206_00374.blaschkeForwardIter_def`,
  `Papers.arxiv_2206_00374.blaschkeForwardIter_zero`,
  `Papers.arxiv_2206_00374.blaschkeForwardIter_succ`: recursive forward
  iteration $B_n = b_n \circ \cdots \circ b_0$ of a sequence of finite Blaschke products.
- `Papers.arxiv_2206_00374.zeroSet_blaschkeForwardIter_mono`,
  `Papers.arxiv_2206_00374.analyticOrderNatAt_blaschkeForwardIter_mono`,
  `Papers.arxiv_2206_00374.zeroSet_eq_iUnion_blaschkeForwardIter`,
  `Papers.arxiv_2206_00374.eventually_analyticOrderNatAt_blaschkeForwardIter_eq`,
  `Papers.arxiv_2206_00374.summable_one_sub_norm_zeroSet_blaschkeForwardIter`: zero-set and
  multiplicity
  monotonicity, stabilization to the zeros of a non-constant locally uniform limit $B$, and the
  Blaschke summability condition.
- `Papers.arxiv_2206_00374.blaschkeForwardIter_const_or_isBlaschkeElement`: any locally uniform
  limit $B$ on
  $B(0, 1)$ of forward iterates of origin-fixing finite Blaschke products is either identically
  $0$ on $B(0, 1)$ or a Blaschke element in $H^\infty_b(B(0, 1))$.
- `Papers.arxiv_2206_00374.exists_counterexample_ferreira_thm_boundary`: compiling counterexample
  disproving the
  unguarded Frostman boundary statement, where $b_n'(0) = 2^{-(n+1)} > 0$
  satisfies the Frostman condition yet $B_n \to 0$ locally uniformly on $B(0, 1)$ and the boundary
  extensions fail to converge in $L^1(\mathbb{T})$.
- `Papers.arxiv_2206_00374.blaschkeForwardIter_tendsto_L1_of_frostman`,
  `Papers.arxiv_2206_00374.blaschkeForwardIter_tendsto_L1_of_frostman_of_pos_inf`: sharp repaired
  Frostman $L^1$
  convergence — assuming `Summable (fun n ↦ 1 - (deriv (blaschkeProduct (u n) (A n)) 0).re)` (or a
  uniform lower bound `c ≤ (deriv (blaschkeProduct (u n) (A n)) 0).re`) alongside the Frostman
  condition and bounded degrees, the $L^1$ increments are summable, `blaschkeForwardIter u A`
  converges locally uniformly on $B(0, 1)$ to a Blaschke element $B$, and the boundary extensions
  converge to `radialBoundaryValue B` in $L^1(\mathbb{T})$.

## Source correspondence

- `main.tex`:
  - `\label{lem:zeros}` (lines 191–210):
    `Papers.arxiv_2206_00374.zeroSet_blaschkeForwardIter_mono`,
    `Papers.arxiv_2206_00374.analyticOrderNatAt_blaschkeForwardIter_mono`,
    `Papers.arxiv_2206_00374.zeroSet_eq_iUnion_blaschkeForwardIter`,
    `Papers.arxiv_2206_00374.eventually_analyticOrderNatAt_blaschkeForwardIter_eq`,
    `Papers.arxiv_2206_00374.summable_one_sub_norm_zeroSet_blaschkeForwardIter`.
  - `\label{thm:blaschke}` (lines 112–114, 213–221):
    `Papers.arxiv_2206_00374.blaschkeForwardIter_const_or_isBlaschkeElement`.
  - `\label{thm:boundary}` (lines 119–128, 244–276):
    `Papers.arxiv_2206_00374.exists_counterexample_ferreira_thm_boundary` (source erratum
    counterexample),
    `Papers.arxiv_2206_00374.blaschkeForwardIter_tendsto_L1_of_frostman` and
    `Papers.arxiv_2206_00374.blaschkeForwardIter_tendsto_L1_of_frostman_of_pos_inf` (repaired
    theorem).

## Formalization Notes

Item `\label{thm:boundary}` in `main.tex` (lines 119–125)
is false as stated: the Frostman sum $\sum_{n \ge 0} (1 - b_n'(0)) \log\frac{1}{1 - b_n'(0)}$
converges whenever $b_n'(0) \to 0$ fast enough (e.g., $b_n'(0) = 2^{-(n+1)}$), in which case
$\sum (1 - b_n'(0)) = +\infty$, $B_n \to 0$ locally uniformly on $B(0, 1)$ (not a Blaschke
product), and $\int_{\mathbb{T}} \|B_n(e^{2\pi i t}) - 0\|\,dt = 1 \not\to 0$. See
`Papers.arxiv_2206_00374.exists_counterexample_ferreira_thm_boundary` for the compiling
counterexample and
`Papers.arxiv_2206_00374.blaschkeForwardIter_tendsto_L1_of_frostman` /
`Papers.arxiv_2206_00374.blaschkeForwardIter_tendsto_L1_of_frostman_of_pos_inf` for the sharp
repaired theorem.
-/

@[expose] public section

open Complex Set Metric Filter MeasureTheory BoundedContinuousFunction
open scoped ComplexConjugate Topology

namespace Papers.arxiv_2206_00374

/-! ### Forward iteration of finite Blaschke products -/
section BlaschkeForwardIterDef
/-- Forward iteration of a sequence of finite Blaschke products `blaschkeProduct (u n) (A n)`:
`blaschkeForwardIter u A 0 = blaschkeProduct (u 0) (A 0)` and
`blaschkeForwardIter u A (n + 1) = blaschkeProduct (u (n + 1)) (A (n + 1)) ∘`
`blaschkeForwardIter u A n`. -/
noncomputable def blaschkeForwardIter (u : ℕ → Circle) (A : ℕ → Multiset ℂ) : ℕ → ℂ → ℂ
  | 0 => blaschkeProduct (u 0) (A 0)
  | n + 1 => blaschkeProduct (u (n + 1)) (A (n + 1)) ∘ blaschkeForwardIter u A n
/-- Definitional unfolding of `Papers.arxiv_2206_00374.blaschkeForwardIter`. -/
theorem blaschkeForwardIter_def (u : ℕ → Circle) (A : ℕ → Multiset ℂ) :
    blaschkeForwardIter u A =
      fun n ↦ Nat.rec (blaschkeProduct (u 0) (A 0))
        (fun k ih ↦ blaschkeProduct (u (k + 1)) (A (k + 1)) ∘ ih) n := by
  funext n; induction n with
  | zero => rfl
  | succ k ih => exact congrArg (blaschkeProduct (u (k + 1)) (A (k + 1)) ∘ ·) ih
@[simp]
theorem blaschkeForwardIter_zero (u : ℕ → Circle) (A : ℕ → Multiset ℂ) (z : ℂ) :
    blaschkeForwardIter u A 0 z = blaschkeProduct (u 0) (A 0) z := rfl
@[simp]
theorem blaschkeForwardIter_succ (u : ℕ → Circle) (A : ℕ → Multiset ℂ) (n : ℕ) (z : ℂ) :
    blaschkeForwardIter u A (n + 1) z =
      blaschkeProduct (u (n + 1)) (A (n + 1)) (blaschkeForwardIter u A n z) := rfl
end BlaschkeForwardIterDef

/-! ### Basic properties of forward iterates of finite Blaschke products -/
section PrivateProperties
private lemma continuous_toCircle_val :
    Continuous (fun t : UnitAddCircle ↦ (AddCircle.toCircle t : ℂ)) :=
  continuous_subtype_val.comp AddCircle.continuous_toCircle
private lemma exists_finiteBlaschke_eq_blaschkeForwardIter
    {u : ℕ → Circle} {A : ℕ → Multiset ℂ}
    (hA : ∀ n, IsUnitDiscBlaschkeZeros (A n)) (n : ℕ) :
    ∃ (v : Circle) (M : Multiset ℂ),
      IsUnitDiscBlaschkeZeros M ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, blaschkeForwardIter u A n z = blaschkeProduct v M z := by
  induction n with
  | zero => exact ⟨u 0, A 0, hA 0, fun _ _ ↦ rfl⟩
  | succ k ih =>
    rcases ih with ⟨v, M, hM, heq⟩
    obtain ⟨v', M', hM', _, hcomp⟩ := exists_blaschkeProduct_comp v (u (k + 1)) hM (hA (k + 1))
    exact ⟨v', M', hM', fun z hz ↦ by rw [blaschkeForwardIter_succ, heq z hz, hcomp z hz]⟩
private lemma analyticOnNhd_blaschkeForwardIter_closedBall
    {u : ℕ → Circle} {A : ℕ → Multiset ℂ}
    (hA : ∀ n, IsUnitDiscBlaschkeZeros (A n)) (n : ℕ) :
    AnalyticOnNhd ℂ (blaschkeForwardIter u A n) (closedBall (0 : ℂ) 1) := by
  induction n with
  | zero => exact analyticOnNhd_blaschkeProduct_closedBall (u 0) (hA 0)
  | succ k ih =>
    intro z hz
    obtain ⟨v, M, hM, heq⟩ := exists_finiteBlaschke_eq_blaschkeForwardIter hA k
    have hmem : blaschkeForwardIter u A k z ∈ closedBall (0 : ℂ) 1 := by
      rw [heq z hz]; rw [← ball_union_sphere] at hz
      rcases hz with hzb | hzs
      · exact mem_closedBall_zero_iff.mpr (norm_blaschkeProduct_le_one v hM hzb)
      · exact mem_closedBall_zero_iff.mpr (norm_blaschkeProduct_eq_one v hM hzs).le
    exact (analyticOnNhd_blaschkeProduct_closedBall (u (k + 1)) (hA (k + 1)) _ hmem).comp (ih z hz)
private lemma differentiableOn_blaschkeForwardIter_ball
    {u : ℕ → Circle} {A : ℕ → Multiset ℂ}
    (hA : ∀ n, IsUnitDiscBlaschkeZeros (A n)) (n : ℕ) :
    DifferentiableOn ℂ (blaschkeForwardIter u A n) (ball (0 : ℂ) 1) :=
  (analyticOnNhd_blaschkeForwardIter_closedBall hA n).differentiableOn.mono ball_subset_closedBall
private lemma norm_blaschkeForwardIter_le_one
    {u : ℕ → Circle} {A : ℕ → Multiset ℂ}
    (hA : ∀ n, IsUnitDiscBlaschkeZeros (A n)) (n : ℕ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖blaschkeForwardIter u A n z‖ ≤ 1 := by
  obtain ⟨v, M, hM, heq⟩ := exists_finiteBlaschke_eq_blaschkeForwardIter hA n
  rw [heq z (ball_subset_closedBall hz)]; exact norm_blaschkeProduct_le_one v hM hz
private lemma norm_blaschkeForwardIter_eq_one_sphere
    {u : ℕ → Circle} {A : ℕ → Multiset ℂ}
    (hA : ∀ n, IsUnitDiscBlaschkeZeros (A n)) (n : ℕ) {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) :
    ‖blaschkeForwardIter u A n z‖ = 1 := by
  obtain ⟨v, M, hM, heq⟩ := exists_finiteBlaschke_eq_blaschkeForwardIter hA n
  rw [heq z (sphere_subset_closedBall hz)]; exact norm_blaschkeProduct_eq_one v hM hz
private lemma blaschkeForwardIter_zero_apply
    {u : ℕ → Circle} {A : ℕ → Multiset ℂ}
    (h0 : ∀ n, blaschkeProduct (u n) (A n) 0 = 0) (n : ℕ) :
    blaschkeForwardIter u A n 0 = 0 := by
  induction n with
  | zero => exact h0 0
  | succ k ih => rw [blaschkeForwardIter_succ, ih, h0 (k + 1)]
private lemma isBoundedHolomorphicOn_of_tendstoLocallyUniformlyOn_blaschkeForwardIter
    {u : ℕ → Circle} {A : ℕ → Multiset ℂ} {B : ℂ → ℂ}
    (hA : ∀ n, IsUnitDiscBlaschkeZeros (A n))
    (hlim : TendstoLocallyUniformlyOn (blaschkeForwardIter u A) B atTop (ball (0 : ℂ) 1)) :
    IsBoundedHolomorphicOn (ball (0 : ℂ) 1) B := by
  refine ⟨hlim.differentiableOn
      (Eventually.of_forall fun n ↦ differentiableOn_blaschkeForwardIter_ball hA n) isOpen_ball,
    1, zero_le_one, fun z hz ↦ ?_⟩
  exact le_of_tendsto (continuous_norm.continuousAt.tendsto.comp (hlim.tendsto_at hz))
    (Eventually.of_forall fun n ↦ norm_blaschkeForwardIter_le_one hA n hz)
private lemma analyticOrderAt_blaschkeForwardIter_ne_top
    {u : ℕ → Circle} {A : ℕ → Multiset ℂ}
    (hA : ∀ n, IsUnitDiscBlaschkeZeros (A n)) (n : ℕ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    analyticOrderAt (blaschkeForwardIter u A n) z ≠ ⊤ := by
  obtain ⟨v, M, hM, heq⟩ := exists_finiteBlaschke_eq_blaschkeForwardIter hA n
  have hcongr : blaschkeForwardIter u A n =ᶠ[𝓝 z] blaschkeProduct v M :=
    Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)
      fun w hw ↦ heq w (ball_subset_closedBall hw)
  rw [analyticOrderAt_congr hcongr, analyticOrderAt_blaschkeProduct v hM hz]
  exact ENat.natCast_ne_top _
private lemma re_deriv_blaschkeProduct_zero_le_one {u : Circle} {A : Multiset ℂ}
    (hA : IsUnitDiscBlaschkeZeros A) (h0 : blaschkeProduct u A 0 = 0) :
    (deriv (blaschkeProduct u A) 0).re ≤ 1 := by
  have hmem : (0 : ℂ) ∈ A :=
    (blaschkeProduct_eq_zero_iff u hA (mem_ball_self zero_lt_one)).mp h0
  have hne : A ≠ 0 := fun h ↦ by rw [h] at hmem; exact Multiset.notMem_zero _ hmem
  exact (Complex.re_le_norm _).trans (PaperLib.Complex.norm_deriv_zero_le_one_of_mapsTo_ball
    (differentiableOn_blaschkeProduct_ball u hA) (mapsTo_blaschkeProduct_ball u hA hne) h0)
private lemma radialBoundaryValue_finiteBlaschke_eq {v : Circle} {N : Multiset ℂ}
    (hN : IsUnitDiscBlaschkeZeros N) (t : UnitAddCircle) :
    radialBoundaryValue (finiteBlaschkeHInfty v (isUnitDiscBlaschkeZeros_iff.mp hN)) t =
      blaschkeProduct v N (AddCircle.toCircle t : ℂ) := by
  have hmem : (AddCircle.toCircle t : ℂ) ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff, Circle.norm_coe]
  exact (hasRadialBoundaryLimitAt_toHInftyBanachAlg_of_continuousAt
    (isBoundedHolomorphicOn_blaschkeProduct v (isUnitDiscBlaschkeZeros_iff.mp hN))
    (analyticOnNhd_blaschkeProduct_closedBall v hN _ hmem).continuousAt).radialBoundaryValue_eq
private lemma analyticAt_normalizedBlaschkeFactor {a z : ℂ} (ha : a ∈ ball (0 : ℂ) 1)
    (hz : z ∈ ball (0 : ℂ) 1) :
    AnalyticAt ℂ (normalizedBlaschkeFactor a) z := by
  by_cases ha0 : a = 0
  · have heq : normalizedBlaschkeFactor a = id := by ext w; simp [ha0]
    rw [heq]; exact analyticAt_id
  · have heq : normalizedBlaschkeFactor a =
        fun w ↦ (starRingEnd ℂ a / (‖a‖ : ℂ)) * ((a - w) / (1 - starRingEnd ℂ a * w)) := by
      ext w; rw [normalizedBlaschkeFactor_def, ite_eq_right_iff.mpr fun h ↦ absurd h ha0]
    rw [heq]
    exact analyticAt_const.mul ((analyticAt_const.sub analyticAt_id).div
      (analyticAt_const.sub (analyticAt_const.mul analyticAt_id))
      (TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
        (mem_ball_zero_iff.mp hz).le (mem_ball_zero_iff.mp ha)))
end PrivateProperties

/-! ### Zeros and multiplicities of Blaschke forward iterates -/
section ZeroSetLemma
/-- Monotonicity of the unit-disc zero sets along forward iterates of origin-fixing finite Blaschke
products: $Z(B_n) \subseteq Z(B_{n+1})$. -/
theorem zeroSet_blaschkeForwardIter_mono {u : ℕ → Circle} {A : ℕ → Multiset ℂ}
    (h0 : ∀ n, blaschkeProduct (u n) (A n) 0 = 0) (n : ℕ) :
    {z ∈ ball (0 : ℂ) 1 | blaschkeForwardIter u A n z = 0} ⊆
      {z ∈ ball (0 : ℂ) 1 | blaschkeForwardIter u A (n + 1) z = 0} :=
  fun _ ⟨hz, hzn⟩ ↦ ⟨hz, by rw [blaschkeForwardIter_succ, hzn, h0 (n + 1)]⟩
/-- Monotonicity of analytic vanishing multiplicities along forward iterates of origin-fixing
finite Blaschke products: for every $z \in B(0, 1)$,
$\mathrm{ord}_z(B_n) \le \mathrm{ord}_z(B_{n+1})$. -/
theorem analyticOrderNatAt_blaschkeForwardIter_mono {u : ℕ → Circle} {A : ℕ → Multiset ℂ}
    (hA : ∀ n, IsUnitDiscBlaschkeZeros (A n))
    (h0 : ∀ n, blaschkeProduct (u n) (A n) 0 = 0) (n : ℕ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    analyticOrderNatAt (blaschkeForwardIter u A n) z ≤
      analyticOrderNatAt (blaschkeForwardIter u A (n + 1)) z := by
  by_cases hzn : blaschkeForwardIter u A n z = 0
  · have hg : AnalyticAt ℂ (blaschkeForwardIter u A n) z :=
      analyticOnNhd_blaschkeForwardIter_closedBall hA n z (ball_subset_closedBall hz)
    have hf : AnalyticAt ℂ (blaschkeProduct (u (n + 1)) (A (n + 1)))
        (blaschkeForwardIter u A n z) := by
      rw [hzn]
      exact analyticOnNhd_blaschkeProduct_closedBall (u (n + 1)) (hA (n + 1)) 0
        (mem_closedBall_self zero_le_one)
    have hcomp := hf.analyticOrderAt_comp hg
    have hsub : (fun w ↦ blaschkeForwardIter u A n w - blaschkeForwardIter u A n z) =
        blaschkeForwardIter u A n := by ext w; simp [hzn]
    rw [hsub, hzn] at hcomp
    have hord_f_pos : 1 ≤ analyticOrderNatAt (blaschkeProduct (u (n + 1)) (A (n + 1))) 0 := by
      rw [analyticOrderNatAt, analyticOrderAt_blaschkeProduct (u (n + 1)) (hA (n + 1))
        (mem_ball_self zero_lt_one), ENat.toNat_natCast]
      exact Multiset.count_pos.mpr
        ((blaschkeProduct_eq_zero_iff (u (n + 1)) (hA (n + 1))
          (mem_ball_self zero_lt_one)).mp (h0 (n + 1)))
    have hord_f_eq : analyticOrderAt (blaschkeProduct (u (n + 1)) (A (n + 1))) 0 =
        (analyticOrderNatAt (blaschkeProduct (u (n + 1)) (A (n + 1))) 0 : ℕ∞) := by
      rw [analyticOrderNatAt, ENat.natCast_toNat,
        analyticOrderAt_blaschkeProduct (u (n + 1)) (hA (n + 1)) (mem_ball_self zero_lt_one)]
      rw [analyticOrderAt_blaschkeProduct (u (n + 1)) (hA (n + 1)) (mem_ball_self zero_lt_one)]
      exact ENat.natCast_ne_top _
    have hord_g_eq : analyticOrderAt (blaschkeForwardIter u A n) z =
        (analyticOrderNatAt (blaschkeForwardIter u A n) z : ℕ∞) := by
      rw [analyticOrderNatAt,
        ENat.natCast_toNat (analyticOrderAt_blaschkeForwardIter_ne_top hA n hz)]
    have hmul : analyticOrderNatAt (blaschkeForwardIter u A (n + 1)) z =
        analyticOrderNatAt (blaschkeProduct (u (n + 1)) (A (n + 1))) 0 *
          analyticOrderNatAt (blaschkeForwardIter u A n) z := by
      change (analyticOrderAt (blaschkeProduct (u (n + 1)) (A (n + 1)) ∘
        blaschkeForwardIter u A n) z).toNat = _
      rw [hcomp, hord_f_eq, hord_g_eq, ← ENat.natCast_mul, ENat.toNat_natCast]
    rw [hmul]; exact Nat.le_mul_of_pos_left _ hord_f_pos
  · have hg : AnalyticAt ℂ (blaschkeForwardIter u A n) z :=
      analyticOnNhd_blaschkeForwardIter_closedBall hA n z (ball_subset_closedBall hz)
    rw [analyticOrderNatAt, hg.analyticOrderAt_eq_zero.mpr hzn, ENat.toNat_zero]
    exact Nat.zero_le _
private lemma zeroSet_blaschkeForwardIter_subset_of_le {u : ℕ → Circle} {A : ℕ → Multiset ℂ}
    (h0 : ∀ n, blaschkeProduct (u n) (A n) 0 = 0) {m n : ℕ} (hmn : m ≤ n) :
    {z ∈ ball (0 : ℂ) 1 | blaschkeForwardIter u A m z = 0} ⊆
      {z ∈ ball (0 : ℂ) 1 | blaschkeForwardIter u A n z = 0} := by
  induction hmn with
  | refl => exact Subset.rfl
  | step _ ih => exact ih.trans (zeroSet_blaschkeForwardIter_mono h0 _)
private lemma zeroSet_blaschkeForwardIter_subset_limit {u : ℕ → Circle} {A : ℕ → Multiset ℂ}
    {B : ℂ → ℂ} (h0 : ∀ n, blaschkeProduct (u n) (A n) 0 = 0)
    (hlim : TendstoLocallyUniformlyOn (blaschkeForwardIter u A) B atTop (ball (0 : ℂ) 1))
    (n : ℕ) :
    {z ∈ ball (0 : ℂ) 1 | blaschkeForwardIter u A n z = 0} ⊆
      {z ∈ ball (0 : ℂ) 1 | B z = 0} := by
  intro z ⟨hz, hzn⟩
  refine ⟨hz, tendsto_nhds_unique (hlim.tendsto_at hz) (tendsto_const_nhds.congr' ?_)⟩
  filter_upwards [eventually_ge_atTop n] with k hk
  exact ((zeroSet_blaschkeForwardIter_subset_of_le h0 hk ⟨hz, hzn⟩).2).symm
/-- Zero set stabilization for forward-iterated origin-fixing finite Blaschke products: if
$B_n \to B$ locally uniformly on $B(0, 1)$ and $B$ is not identically zero on $B(0, 1)$, then
$Z(B) = \bigcup_{n \in \mathbb{N}} Z(B_n)$. -/
theorem zeroSet_eq_iUnion_blaschkeForwardIter {u : ℕ → Circle} {A : ℕ → Multiset ℂ} {B : ℂ → ℂ}
    (hA : ∀ n, IsUnitDiscBlaschkeZeros (A n))
    (h0 : ∀ n, blaschkeProduct (u n) (A n) 0 = 0)
    (hlim : TendstoLocallyUniformlyOn (blaschkeForwardIter u A) B atTop (ball (0 : ℂ) 1))
    (hnc : ¬ ∀ z ∈ ball (0 : ℂ) 1, B z = 0) :
    {z ∈ ball (0 : ℂ) 1 | B z = 0} =
      ⋃ n : ℕ, {z ∈ ball (0 : ℂ) 1 | blaschkeForwardIter u A n z = 0} := by
  apply Subset.antisymm
  · intro z₀ ⟨hz₀, hBz₀⟩
    have hB_ana : AnalyticOnNhd ℂ B (ball (0 : ℂ) 1) :=
      (isBoundedHolomorphicOn_of_tendstoLocallyUniformlyOn_blaschkeForwardIter hA
        hlim).1.analyticOnNhd isOpen_ball
    have hpunct : ∀ᶠ z in 𝓝[≠] z₀, B z ≠ 0 := not_frequently.mp fun h ↦ hnc fun z hz ↦
      hB_ana.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const
        (convex_ball (0 : ℂ) 1).isPreconnected hz₀ h hz
    obtain ⟨r, hr_pos, hr_prop⟩ := nhds_basis_ball.eventually_iff.mp
      ((isOpen_ball.eventually_mem hz₀).and (eventually_nhdsWithin_iff.mp hpunct))
    obtain ⟨n, w, ⟨hw_ball, hw_near⟩, hBnw⟩ :=
      (TauCeti.hurwitz_eventually_exists_eq_zero isOpen_ball
        (convex_ball (0 : ℂ) 1).isPreconnected
        (Eventually.of_forall fun n ↦ differentiableOn_blaschkeForwardIter_ball hA n)
        hlim hz₀ hBz₀ hnc hr_pos).exists
    have hw_eq : w = z₀ := by
      by_contra hne
      exact (hr_prop hw_near).2 hne
        (zeroSet_blaschkeForwardIter_subset_limit h0 hlim n ⟨hw_ball, hBnw⟩).2
    subst hw_eq
    exact mem_iUnion.mpr ⟨n, hw_ball, hBnw⟩
  · exact iUnion_subset fun n ↦ zeroSet_blaschkeForwardIter_subset_limit h0 hlim n
/-- Multiplicity stabilization along forward-iterated origin-fixing finite Blaschke products: if
$B_n \to B$ locally uniformly on $B(0, 1)$ and $B$ is not identically zero on $B(0, 1)$, then for
every $z \in B(0, 1)$, $\mathrm{ord}_z(B_n) = \mathrm{ord}_z(B)$ for all sufficiently large $n$. -/
theorem eventually_analyticOrderNatAt_blaschkeForwardIter_eq
    {u : ℕ → Circle} {A : ℕ → Multiset ℂ} {B : ℂ → ℂ}
    (hA : ∀ n, IsUnitDiscBlaschkeZeros (A n))
    (h0 : ∀ n, blaschkeProduct (u n) (A n) 0 = 0)
    (hlim : TendstoLocallyUniformlyOn (blaschkeForwardIter u A) B atTop (ball (0 : ℂ) 1))
    (hnc : ¬ ∀ z ∈ ball (0 : ℂ) 1, B z = 0) :
    ∀ z ∈ ball (0 : ℂ) 1, ∀ᶠ n in atTop,
      analyticOrderNatAt (blaschkeForwardIter u A n) z = analyticOrderNatAt B z := by
  intro z₀ hz₀
  have hB_ana : AnalyticOnNhd ℂ B (ball (0 : ℂ) 1) :=
    (isBoundedHolomorphicOn_of_tendstoLocallyUniformlyOn_blaschkeForwardIter hA
      hlim).1.analyticOnNhd isOpen_ball
  have hpunct : ∀ᶠ z in 𝓝[≠] z₀, B z ≠ 0 := not_frequently.mp fun h ↦ hnc fun z hz ↦
    hB_ana.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const
      (convex_ball (0 : ℂ) 1).isPreconnected hz₀ h hz
  obtain ⟨r, hr_pos, hr_prop⟩ := nhds_basis_closedBall.eventually_iff.mp
    ((isOpen_ball.eventually_mem hz₀).and (eventually_nhdsWithin_iff.mp hpunct))
  have hsub : closedBall z₀ r ⊆ ball (0 : ℂ) 1 := fun z hz ↦ (hr_prop hz).1
  have hsph_ne : ∀ z ∈ sphere z₀ r, B z ≠ 0 := fun z hz ↦
    (hr_prop (sphere_subset_closedBall hz)).2 (ne_of_mem_sphere hz hr_pos.ne')
  have hconvS : TendstoUniformlyOn (blaschkeForwardIter u A) B atTop (sphere z₀ r) :=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact (isCompact_sphere z₀ r)).mp
      (hlim.mono (sphere_subset_closedBall.trans hsub))
  have hFA : ∀ᶠ n in atTop, AnalyticOnNhd ℂ (blaschkeForwardIter u A n) (closedBall z₀ r) :=
    Eventually.of_forall fun n ↦
      (analyticOnNhd_blaschkeForwardIter_closedBall hA n).mono (hsub.trans ball_subset_closedBall)
  have hcnt := TauCeti.eventually_finsum_analyticOrderNatAt_ball_eq
    (hB_ana.mono hsub) hFA hconvS hsph_ne
  have hsub1 : (({z₀} : Finset ℂ) : Set ℂ) ⊆ ball z₀ r := by
    rw [Finset.coe_singleton]; exact Set.singleton_subset_iff.mpr (mem_ball_self hr_pos)
  have hB_single : (∑ᶠ z ∈ ball z₀ r, analyticOrderNatAt B z) = analyticOrderNatAt B z₀ := by
    have hsupp : ball z₀ r ∩ Function.support (fun z ↦ analyticOrderNatAt B z) ⊆
        (({z₀} : Finset ℂ) : Set ℂ) := by
      intro z ⟨hzb, hzs⟩
      rw [Finset.coe_singleton, mem_singleton_iff]
      by_contra hne
      exact (hr_prop (ball_subset_closedBall hzb)).2 hne
        (apply_eq_zero_of_analyticOrderNatAt_ne_zero hzs)
    rw [finsum_mem_eq_sum_of_subset _ hsupp hsub1, Finset.sum_singleton]
  filter_upwards [hcnt] with n hn
  have hFn_single : (∑ᶠ z ∈ ball z₀ r, analyticOrderNatAt (blaschkeForwardIter u A n) z) =
      analyticOrderNatAt (blaschkeForwardIter u A n) z₀ := by
    have hsupp : ball z₀ r ∩
        Function.support (fun z ↦ analyticOrderNatAt (blaschkeForwardIter u A n) z) ⊆
        (({z₀} : Finset ℂ) : Set ℂ) := by
      intro z ⟨hzb, hzs⟩
      rw [Finset.coe_singleton, mem_singleton_iff]
      by_contra hne
      exact (hr_prop (ball_subset_closedBall hzb)).2 hne
        (zeroSet_blaschkeForwardIter_subset_limit h0 hlim n
          ⟨hsub (ball_subset_closedBall hzb), apply_eq_zero_of_analyticOrderNatAt_ne_zero hzs⟩).2
    rw [finsum_mem_eq_sum_of_subset _ hsupp hsub1, Finset.sum_singleton]
  rw [← hFn_single, hn, hB_single]
private lemma analyticOrderAt_normalizedBlaschkeFactor_self {a : ℂ} (ha : a ∈ ball (0 : ℂ) 1) :
    analyticOrderAt (normalizedBlaschkeFactor a) a = 1 := by
  by_cases ha0 : a = 0
  · subst ha0
    have h1 : normalizedBlaschkeFactor 0 = fun w : ℂ ↦ w - 0 := by ext w; simp
    rw [h1]; exact analyticOrderAt_id_sub_const_self
  · have heq : normalizedBlaschkeFactor a =
        (fun w ↦ w - a) *
          (fun w ↦ -(starRingEnd ℂ a / (‖a‖ : ℂ)) * (1 - starRingEnd ℂ a * w)⁻¹) := by
      ext w
      rw [normalizedBlaschkeFactor_def, ite_eq_right_iff.mpr fun h ↦ absurd h ha0]
      simp only [Pi.mul_apply]; ring
    have hden : 1 - starRingEnd ℂ a * a ≠ 0 :=
      TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
        (mem_ball_zero_iff.mp ha).le (mem_ball_zero_iff.mp ha)
    have h1 : AnalyticAt ℂ (fun w : ℂ ↦ w - a) a := analyticAt_id.sub analyticAt_const
    have h2 : AnalyticAt ℂ (fun w : ℂ ↦
        -(starRingEnd ℂ a / (‖a‖ : ℂ)) * (1 - starRingEnd ℂ a * w)⁻¹) a :=
      analyticAt_const.mul ((analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).inv hden)
    have h2ne : -(starRingEnd ℂ a / (‖a‖ : ℂ)) * (1 - starRingEnd ℂ a * a)⁻¹ ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr (div_ne_zero ((map_ne_zero (starRingEnd ℂ)).mpr ha0)
        (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ha0)))) (inv_ne_zero hden)
    rw [heq, analyticOrderAt_mul h1 h2, analyticOrderAt_id_sub_const_self,
      h2.analyticOrderAt_eq_zero.mpr h2ne, add_zero]
private lemma analyticOrderAt_finsetProd_normalizedBlaschkeFactor {ζ : ℕ → ℂ}
    (hball : ∀ k, ζ k ∈ ball (0 : ℂ) 1) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) (s : Finset ℕ) :
    AnalyticAt ℂ (fun w ↦ ∏ k ∈ s, normalizedBlaschkeFactor (ζ k) w) z ∧
    analyticOrderAt (fun w ↦ ∏ k ∈ s, normalizedBlaschkeFactor (ζ k) w) z =
      ∑ k ∈ s, analyticOrderAt (normalizedBlaschkeFactor (ζ k)) z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simpa using analyticAt_const, ?_⟩
    simp
  | insert a t ha ih =>
    have h1 := analyticAt_normalizedBlaschkeFactor (hball a) hz
    have hfun : (fun w ↦ ∏ k ∈ insert a t, normalizedBlaschkeFactor (ζ k) w) =
        normalizedBlaschkeFactor (ζ a) * fun w ↦ ∏ k ∈ t, normalizedBlaschkeFactor (ζ k) w := by
      ext w; simp [Finset.prod_insert ha]
    rw [hfun, Finset.sum_insert ha]
    exact ⟨h1.mul ih.1, by rw [analyticOrderAt_mul h1 ih.1, ih.2]⟩
private lemma analyticOrderNatAt_blaschkeSeqHInfty_eq_card
    (v : Circle) {ζ : ℕ → ℂ} (hζ : IsBlaschkeSeq ζ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ∃ s : Finset ℕ, (∀ k ∈ s, ζ k = z) ∧
      analyticOrderNatAt (bcfZeroExtend (blaschkeSeqHInfty v hζ).1) z = s.card := by
  classical
  have hfib_fin : ({k : ℕ | ζ k = z}).Finite := by
    have hco : ∀ᶠ k in cofinite, 1 - ‖ζ k‖ < 1 - ‖z‖ :=
      hζ.2.tendsto_cofinite_zero.eventually (gt_mem_nhds (sub_pos.mpr (mem_ball_zero_iff.mp hz)))
    rw [Filter.eventually_cofinite] at hco
    exact hco.subset fun k (hk : ζ k = z) ↦ by
      change ¬ 1 - ‖ζ k‖ < 1 - ‖z‖; rw [hk]; exact lt_irrefl _
  let s : Finset ℕ := hfib_fin.toFinset
  have hs_mem : ∀ k : ℕ, k ∈ s ↔ ζ k = z := fun k ↦ hfib_fin.mem_toFinset
  refine ⟨s, fun k hk ↦ (hs_mem k).mp hk, ?_⟩
  let S : Set ℕ := (s : Set ℕ)ᶜ
  have hrem_ne : bcfZeroExtend (blaschkeSubProd v hζ S).1 z ≠ 0 := by
    rw [bcfZeroExtend_of_mem _ hz]
    intro h0
    rw [blaschkeSubProd_def, coe_blaschkeSeqHInfty_eq_zero_iff] at h0
    rcases h0 with ⟨⟨k, hkS⟩, hkz⟩
    exact hkS ((hs_mem k).mpr hkz.symm)
  have hsplit : bcfZeroExtend (blaschkeSeqHInfty v hζ).1 =ᶠ[𝓝 z]
      fun w ↦ (∏ k ∈ s, normalizedBlaschkeFactor (ζ k) w) *
        bcfZeroExtend (blaschkeSubProd v hζ S).1 w := by
    have hcomp := blaschkeSubProd_compl (1 : Circle) hζ (s : Set ℕ)
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    rw [bcfZeroExtend_of_mem _ hw, bcfZeroExtend_of_mem _ hw, coe_blaschkeSeqHInfty_apply,
      blaschkeSubProd_def, coe_blaschkeSeqHInfty_apply, blaschkeSeqMap_def, blaschkeSeqMap_def]
    have h1 := congrArg (fun g : HInftyBanachAlg (ball (0 : ℂ) 1) ↦ g.1 ⟨w, hw⟩) hcomp
    change (blaschkeSeqHInfty 1 hζ).1 ⟨w, hw⟩ =
      (blaschkeSubProd 1 hζ (s : Set ℕ)).1 ⟨w, hw⟩ *
        (blaschkeSubProd 1 hζ S).1 ⟨w, hw⟩ at h1
    rw [coe_blaschkeSeqHInfty_apply, blaschkeSubProd_def, blaschkeSubProd_def,
      coe_blaschkeSeqHInfty_apply, coe_blaschkeSeqHInfty_apply, blaschkeSeqMap_def,
      blaschkeSeqMap_def, blaschkeSeqMap_def, Circle.coe_one, one_mul, one_mul, one_mul] at h1
    have hfin : (∏' k : (s : Set ℕ), normalizedBlaschkeFactor (ζ k.1) w) =
        ∏ k ∈ s, normalizedBlaschkeFactor (ζ k) w := by
      rw [tprod_fintype]
      exact Finset.prod_coe_sort s (fun k ↦ normalizedBlaschkeFactor (ζ k) w)
    rw [hfin] at h1; rw [h1]; ring
  obtain ⟨hprod_an, hsum_ord⟩ := analyticOrderAt_finsetProd_normalizedBlaschkeFactor hζ.1 hz s
  have hrem_an : AnalyticAt ℂ (bcfZeroExtend (blaschkeSubProd v hζ S).1) z :=
    (blaschkeSubProd v hζ S).2.analyticOnNhd isOpen_ball z hz
  rw [analyticOrderNatAt, analyticOrderAt_congr hsplit]
  change (analyticOrderAt ((fun w ↦ ∏ k ∈ s, normalizedBlaschkeFactor (ζ k) w) *
    bcfZeroExtend (blaschkeSubProd v hζ S).1) z).toNat = s.card
  rw [analyticOrderAt_mul hprod_an hrem_an,
    hrem_an.analyticOrderAt_eq_zero.mpr hrem_ne, add_zero, hsum_ord,
    Finset.sum_congr rfl fun k hk ↦ by
      rw [(hs_mem k).mp hk, analyticOrderAt_normalizedBlaschkeFactor_self hz],
    Finset.sum_const, nsmul_eq_mul, mul_one, ENat.toNat_natCast]
private lemma summable_analyticOrderNatAt_mul_one_sub_norm_of_hInfty
    {f : HInftyBanachAlg (ball (0 : ℂ) 1)} (hf : f ≠ 0) :
    Summable (fun z : {w : ℂ // w ∈ ball (0 : ℂ) 1 ∧ bcfZeroExtend f.1 w = 0} ↦
      (analyticOrderNatAt (bcfZeroExtend f.1) z.1 : ℝ) * (1 - ‖z.1‖)) := by
  classical
  obtain ⟨Bl, g, hBl, hmul, hg_ne, _, _⟩ := exists_blaschke_mul_nonvanishing hf
  have hBl_an : AnalyticOnNhd ℂ (bcfZeroExtend Bl.1) (ball (0 : ℂ) 1) :=
    Bl.2.analyticOnNhd isOpen_ball
  have hg_an : AnalyticOnNhd ℂ (bcfZeroExtend g.1) (ball (0 : ℂ) 1) :=
    g.2.analyticOnNhd isOpen_ball
  have hord_eq : ∀ z ∈ ball (0 : ℂ) 1,
      analyticOrderNatAt (bcfZeroExtend f.1) z = analyticOrderNatAt (bcfZeroExtend Bl.1) z := by
    intro z hz
    have hprod : bcfZeroExtend f.1 =ᶠ[𝓝 z] fun w ↦ bcfZeroExtend Bl.1 w * bcfZeroExtend g.1 w := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      rw [bcfZeroExtend_of_mem f.1 hw, bcfZeroExtend_of_mem Bl.1 hw, bcfZeroExtend_of_mem g.1 hw]
      exact congrArg (fun u : HInftyBanachAlg (ball (0 : ℂ) 1) ↦ u.1 ⟨w, hw⟩) hmul
    have hg0 : bcfZeroExtend g.1 z ≠ 0 := by
      rw [bcfZeroExtend_of_mem g.1 hz]; exact hg_ne ⟨z, hz⟩
    rw [analyticOrderNatAt, analyticOrderNatAt, analyticOrderAt_congr hprod]
    change (analyticOrderAt (bcfZeroExtend Bl.1 * bcfZeroExtend g.1) z).toNat = _
    rw [analyticOrderAt_mul (hBl_an z hz) (hg_an z hz),
      (hg_an z hz).analyticOrderAt_eq_zero.mpr hg0, add_zero]
  have hBl_zero_of_f_zero : ∀ z : {w : ℂ // w ∈ ball (0 : ℂ) 1 ∧ bcfZeroExtend f.1 w = 0},
      Bl.1 ⟨z.1, z.2.1⟩ = 0 := by
    intro z
    have h1 : f.1 ⟨z.1, z.2.1⟩ = 0 := by
      simpa [bcfZeroExtend_of_mem f.1 z.2.1] using z.2.2
    have hval := congrArg (fun u : HInftyBanachAlg (ball (0 : ℂ) 1) ↦ u.1 ⟨z.1, z.2.1⟩) hmul
    rw [h1] at hval
    exact (mul_eq_zero.mp hval.symm).resolve_right (hg_ne ⟨z.1, z.2.1⟩)
  rcases hBl with ⟨v, M, hM, rfl⟩ | ⟨v, ζ, hζ, rfl⟩
  · have hM' : IsUnitDiscBlaschkeZeros M := isUnitDiscBlaschkeZeros_iff.mp hM
    let emb : {w : ℂ // w ∈ ball (0 : ℂ) 1 ∧ bcfZeroExtend f.1 w = 0} → M.toFinset :=
      fun z ↦ ⟨z.1, Multiset.mem_toFinset.mpr ((blaschkeProduct_eq_zero_iff v hM' z.2.1).mp
        (by simpa [coe_finiteBlaschkeHInfty_apply] using hBl_zero_of_f_zero z))⟩
    have hinj : Function.Injective emb := fun _ _ h ↦
      Subtype.ext (congrArg (fun x : M.toFinset ↦ (x : ℂ)) h)
    have hfin : Finite {w : ℂ // w ∈ ball (0 : ℂ) 1 ∧ bcfZeroExtend f.1 w = 0} :=
      Finite.of_injective emb hinj
    exact Summable.of_finite
  · choose fib hfib_eq hfib_card using fun z : {w : ℂ // w ∈ ball (0 : ℂ) 1 ∧
        bcfZeroExtend f.1 w = 0} ↦ analyticOrderNatAt_blaschkeSeqHInfty_eq_card v hζ z.2.1
    refine summable_of_sum_le
      (fun z ↦ mul_nonneg (Nat.cast_nonneg _)
        (sub_nonneg.mpr (mem_ball_zero_iff.mp z.2.1).le))
      (c := ∑' k : ℕ, (1 - ‖ζ k‖)) fun T ↦ ?_
    have hdisj : (T : Set _).PairwiseDisjoint fib := by
      intro a _ b _ hab
      change Disjoint (fib a) (fib b)
      rw [Finset.disjoint_left]
      intro k hka hkb
      exact hab (Subtype.ext ((hfib_eq a k hka).symm.trans (hfib_eq b k hkb)))
    calc ∑ z ∈ T, (analyticOrderNatAt (bcfZeroExtend f.1) z.1 : ℝ) * (1 - ‖z.1‖)
        = ∑ z ∈ T, ∑ k ∈ fib z, (1 - ‖ζ k‖) := by
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          rw [hord_eq z.1 z.2.1, hfib_card z,
            Finset.sum_congr rfl fun k hk ↦ by rw [hfib_eq z k hk],
            Finset.sum_const, nsmul_eq_mul]
      _ = ∑ k ∈ T.biUnion fib, (1 - ‖ζ k‖) := (Finset.sum_biUnion hdisj).symm
      _ ≤ ∑' k : ℕ, (1 - ‖ζ k‖) :=
          hζ.2.sum_le_tsum (T.biUnion fib) fun k _ ↦
            sub_nonneg.mpr (mem_ball_zero_iff.mp (hζ.1 k)).le
/-- Blaschke summability condition for the zeros of a non-constant locally uniform limit $B$ of
forward-iterated origin-fixing finite Blaschke products, counted with multiplicity. -/
theorem summable_one_sub_norm_zeroSet_blaschkeForwardIter
    {u : ℕ → Circle} {A : ℕ → Multiset ℂ} {B : ℂ → ℂ}
    (hA : ∀ n, IsUnitDiscBlaschkeZeros (A n))
    (h0 : ∀ n, blaschkeProduct (u n) (A n) 0 = 0)
    (hlim : TendstoLocallyUniformlyOn (blaschkeForwardIter u A) B atTop (ball (0 : ℂ) 1))
    (hnc : ¬ ∀ z ∈ ball (0 : ℂ) 1, B z = 0) :
    Summable (fun z : {w : ℂ // w ∈ ball (0 : ℂ) 1 ∧ B w = 0} ↦
      (analyticOrderNatAt B z.1 : ℝ) * (1 - ‖z.1‖)) ∧
    Summable (fun z : {w : ℂ // w ∈ ⋃ n : ℕ, {ζ ∈ ball (0 : ℂ) 1 |
      blaschkeForwardIter u A n ζ = 0}} ↦ 1 - ‖z.1‖) := by
  have hB_bh := isBoundedHolomorphicOn_of_tendstoLocallyUniformlyOn_blaschkeForwardIter hA hlim
  let f : HInftyBanachAlg (ball (0 : ℂ) 1) := toHInftyBanachAlg hB_bh
  have hf_ne : f ≠ 0 := fun hf0 ↦ hnc fun z hz ↦ by
    simpa [f] using congrArg (fun u : HInftyBanachAlg (ball (0 : ℂ) 1) ↦ u.1 ⟨z, hz⟩) hf0
  have hf_ext : ∀ w ∈ ball (0 : ℂ) 1, bcfZeroExtend f.1 w = B w := fun w hw ↦ by
    rw [bcfZeroExtend_of_mem f.1 hw]; rfl
  have hsum_f := summable_analyticOrderNatAt_mul_one_sub_norm_of_hInfty hf_ne
  let e : {w : ℂ // w ∈ ball (0 : ℂ) 1 ∧ B w = 0} ≃
      {w : ℂ // w ∈ ball (0 : ℂ) 1 ∧ bcfZeroExtend f.1 w = 0} :=
    { toFun := fun z ↦ ⟨z.1, z.2.1, by rw [hf_ext z.1 z.2.1]; exact z.2.2⟩
      invFun := fun z ↦ ⟨z.1, z.2.1, by rw [← hf_ext z.1 z.2.1]; exact z.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hsum_B : Summable (fun z : {w : ℂ // w ∈ ball (0 : ℂ) 1 ∧ B w = 0} ↦
      (analyticOrderNatAt B z.1 : ℝ) * (1 - ‖z.1‖)) := by
    have h1 := hsum_f.comp_injective e.injective
    refine h1.congr fun z ↦ ?_
    change (analyticOrderNatAt (bcfZeroExtend f.1) z.1 : ℝ) * (1 - ‖z.1‖) = _
    have hcongr : bcfZeroExtend f.1 =ᶠ[𝓝 z.1] B :=
      Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds z.2.1) hf_ext
    rw [analyticOrderNatAt, analyticOrderNatAt, analyticOrderAt_congr hcongr]
  refine ⟨hsum_B, ?_⟩
  have hZeq := zeroSet_eq_iUnion_blaschkeForwardIter hA h0 hlim hnc
  let eZ : {w : ℂ // w ∈ ⋃ n : ℕ, {ζ ∈ ball (0 : ℂ) 1 | blaschkeForwardIter u A n ζ = 0}} ≃
      {w : ℂ // w ∈ ball (0 : ℂ) 1 ∧ B w = 0} :=
    { toFun := fun z ↦ ⟨z.1, (Set.ext_iff.mp hZeq z.1).mpr z.2⟩
      invFun := fun z ↦ ⟨z.1, (Set.ext_iff.mp hZeq z.1).mp z.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hB_an : AnalyticOnNhd ℂ B (ball (0 : ℂ) 1) := hB_bh.1.analyticOnNhd isOpen_ball
  have hsum1 : Summable (fun z : {w : ℂ // w ∈ ball (0 : ℂ) 1 ∧ B w = 0} ↦ 1 - ‖z.1‖) := by
    refine hsum_B.of_nonneg_of_le
      (fun z ↦ sub_nonneg.mpr (mem_ball_zero_iff.mp z.2.1).le) fun z ↦ ?_
    have hord_ne_top : analyticOrderAt B z.1 ≠ ⊤ := fun htop ↦ hnc fun w hw ↦
      hB_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball (0 : ℂ) 1).isPreconnected z.2.1 (analyticOrderAt_eq_top.mp htop) hw
    have hord_pos : 1 ≤ analyticOrderNatAt B z.1 := by
      have hne0 := (hB_an z.1 z.2.1).analyticOrderAt_ne_zero.mpr z.2.2
      rw [analyticOrderNatAt]
      have hnat : (analyticOrderAt B z.1).toNat ≠ 0 := fun h0' ↦
        hne0 (by rw [← ENat.natCast_toNat hord_ne_top, h0', Nat.cast_zero])
      omega
    have h1 : (1 : ℝ) ≤ (analyticOrderNatAt B z.1 : ℝ) := by exact_mod_cast hord_pos
    nlinarith [sub_nonneg.mpr (mem_ball_zero_iff.mp z.2.1).le]
  exact hsum1.comp_injective eZ.injective
end ZeroSetLemma

/-! ### Limit of forward iteration of finite Blaschke products -/
section LimitBlaschkeTheorem
private lemma finiteBlaschke_eq_phase_mul_normalizedProd (v : Circle) {M : Multiset ℂ} :
    ∃ α : Circle, ∀ z : ℂ,
      blaschkeProduct v M z = (α : ℂ) * (M.map fun a ↦ normalizedBlaschkeFactor a z).prod := by
  induction M using Multiset.induction_on with
  | empty => exact ⟨v, fun z ↦ by simp [blaschkeProduct_zero]⟩
  | cons a s ih =>
    obtain ⟨α, hα⟩ := ih
    by_cases ha0 : a = 0
    · exact ⟨α, fun z ↦ by
        rw [ha0, blaschkeProduct_cons, blaschkeFactor_zero, hα z, Multiset.map_cons,
          Multiset.prod_cons, normalizedBlaschkeFactor_zero]; ring⟩
    · have hapos : 0 < ‖a‖ := norm_pos_iff.mpr ha0
      let c : Circle := ⟨-(a / (‖a‖ : ℂ)), mem_sphere_zero_iff_norm.mpr (by
        rw [norm_neg, norm_div, Complex.norm_of_nonneg hapos.le, div_self hapos.ne'])⟩
      have hfac : ∀ z : ℂ, blaschkeFactor a z = (c : ℂ) * normalizedBlaschkeFactor a z := fun z ↦ by
        have hnorm : (‖a‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hapos.ne'
        change blaschkeFactor a z = -(a / (‖a‖ : ℂ)) * normalizedBlaschkeFactor a z
        rw [blaschkeFactor_def, normalizedBlaschkeFactor_eq_norm_div ha0]
        field_simp [ha0, hnorm]; ring
      exact ⟨c * α, fun z ↦ by
        rw [blaschkeProduct_cons, hfac z, hα z, Multiset.map_cons, Multiset.prod_cons,
          Circle.coe_mul]; ring⟩
private lemma tendsto_finsetProd_exhaustion {ι : Type*} {f : ι → ℂ} (hm : Multipliable f)
    {S : ℕ → Finset ι} (hmono : ∀ n, S n ⊆ S (n + 1)) (hexh : ∀ i : ι, ∃ n, i ∈ S n) :
    Tendsto (fun n ↦ ∏ i ∈ S n, f i) atTop (𝓝 (∏' i : ι, f i)) := by
  have hS_mono : Monotone S := monotone_nat_of_le_succ hmono
  have htend_atTop : Tendsto S atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro T
    choose N hN using fun i : T ↦ hexh i.1
    exact ⟨Finset.univ.sup N, fun n hn i hi ↦
      hS_mono ((Finset.le_sup (Finset.mem_univ ⟨i, hi⟩)).trans hn) (hN ⟨i, hi⟩)⟩
  exact hm.hasProd.comp htend_atTop
private lemma isBlaschkeSeq_limitZeroMultiset
    {B : ℂ → ℂ} (hB_bh : IsBoundedHolomorphicOn (ball (0 : ℂ) 1) B)
    (hconst : ¬ ∀ z ∈ ball (0 : ℂ) 1, B z = 0)
    (hsum_B : Summable (fun z : {w : ℂ // w ∈ ball (0 : ℂ) 1 ∧ B w = 0} ↦
      (analyticOrderNatAt B z.1 : ℝ) * (1 - ‖z.1‖))) :
    let Z := {w : ℂ // w ∈ ball (0 : ℂ) 1 ∧ B w = 0}
    let ι : Type := Σ z : Z, Fin (analyticOrderNatAt B z.1)
    Countable ι ∧ IsBlaschkeSeq (fun p : ι ↦ p.1.1) := by
  classical
  let Z := {w : ℂ // w ∈ ball (0 : ℂ) 1 ∧ B w = 0}
  let ι : Type := Σ z : Z, Fin (analyticOrderNatAt B z.1)
  let ζ : ι → ℂ := fun p ↦ p.1.1
  have hB_an : AnalyticOnNhd ℂ B (ball (0 : ℂ) 1) := hB_bh.1.analyticOnNhd isOpen_ball
  have hZ_count : Countable Z := by
    have hpos : ∀ z : Z, (0 : ℝ) < (analyticOrderNatAt B z.1 : ℝ) * (1 - ‖z.1‖) := by
      intro z
      have hord_ne_top : analyticOrderAt B z.1 ≠ ⊤ := fun htop ↦ hconst fun w hw ↦
        hB_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
          (convex_ball (0 : ℂ) 1).isPreconnected z.2.1 (analyticOrderAt_eq_top.mp htop) hw
      have hne0 := (hB_an z.1 z.2.1).analyticOrderAt_ne_zero.mpr z.2.2
      have hnat_pos : 0 < analyticOrderNatAt B z.1 := by
        rw [analyticOrderNatAt]; by_contra h0'
        exact hne0 (by
          rw [← ENat.natCast_toNat hord_ne_top, Nat.eq_zero_of_not_pos h0', Nat.cast_zero])
      exact mul_pos (Nat.cast_pos.mpr hnat_pos) (sub_pos.mpr (mem_ball_zero_iff.mp z.2.1))
    have hsupp : Function.support
        (fun z : Z ↦ (analyticOrderNatAt B z.1 : ℝ) * (1 - ‖z.1‖)) = Set.univ := by
      ext z; simp only [Function.mem_support, Set.mem_univ, iff_true]; exact (hpos z).ne'
    have hct := hsum_B.countable_support; rw [hsupp] at hct
    exact Set.countable_univ_iff.mp hct
  have hι_count : Countable ι :=
    @instCountableSigma Z (fun z ↦ Fin (analyticOrderNatAt B z.1)) hZ_count fun _ ↦ inferInstance
  refine ⟨hι_count, fun p ↦ p.1.2.1, summable_of_sum_le
    (fun p ↦ sub_nonneg.mpr (mem_ball_zero_iff.mp p.1.2.1).le)
    (c := ∑' z : Z, (analyticOrderNatAt B z.1 : ℝ) * (1 - ‖z.1‖)) fun T ↦ ?_⟩
  let base : Finset Z := T.image Sigma.fst
  calc ∑ p ∈ T, (1 - ‖ζ p‖)
      = ∑ z ∈ base, ∑ p ∈ T.filter (fun p ↦ p.1 = z), (1 - ‖ζ p‖) :=
        (Finset.sum_fiberwise_of_maps_to
          (fun p hp ↦ Finset.mem_image_of_mem Sigma.fst hp) (fun p ↦ 1 - ‖ζ p‖)).symm
    _ ≤ ∑ z ∈ base, (analyticOrderNatAt B z.1 : ℝ) * (1 - ‖z.1‖) := by
        refine Finset.sum_le_sum fun z _ ↦ ?_
        have hcongr : ∑ p ∈ T.filter (fun p ↦ p.1 = z), (1 - ‖ζ p‖) =
            ((T.filter (fun p ↦ p.1 = z)).card : ℝ) * (1 - ‖z.1‖) := by
          rw [Finset.sum_congr rfl fun p hp ↦ by
              change 1 - ‖p.1.1‖ = 1 - ‖z.1‖; rw [(Finset.mem_filter.mp hp).2],
            Finset.sum_const, nsmul_eq_mul]
        rw [hcongr]
        have hcard : (T.filter (fun p ↦ p.1 = z)).card ≤ analyticOrderNatAt B z.1 := by
          by_cases hpos : 0 < analyticOrderNatAt B z.1
          · have h1 : (T.filter (fun p ↦ p.1 = z)).card ≤
                (Finset.univ : Finset (Fin (analyticOrderNatAt B z.1))).card := by
              refine Finset.card_le_card_of_injOn
                (fun p ↦ if h : p.1 = z then (h ▸ p.2) else ⟨0, hpos⟩)
                (fun _ _ ↦ Finset.mem_univ _) fun p hp q hq heq ↦ ?_
              have hp1 : p.1 = z := (Finset.mem_filter.mp hp).2
              have hq1 : q.1 = z := (Finset.mem_filter.mp hq).2
              simp only [hp1, hq1, ↓reduceDIte] at heq
              rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
              dsimp only at hp1 hq1 heq; subst hp1; subst hq1; congr
            simpa using h1
          · have hemp : T.filter (fun p ↦ p.1 = z) = ∅ := by
              ext p; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
              rintro ⟨_, rfl⟩; exact Fin.elim0 ((Nat.eq_zero_of_not_pos hpos) ▸ p.2)
            rw [hemp]; simp
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard)
          (sub_nonneg.mpr (mem_ball_zero_iff.mp z.2.1).le)
    _ ≤ ∑' z : Z, (analyticOrderNatAt B z.1 : ℝ) * (1 - ‖z.1‖) :=
        hsum_B.sum_le_tsum base fun z _ ↦
          mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (mem_ball_zero_iff.mp z.2.1).le)
private lemma exists_exhaustion_blaschkeForwardIter
    {u : ℕ → Circle} {A : ℕ → Multiset ℂ} {B : ℂ → ℂ}
    (hA : ∀ n, IsUnitDiscBlaschkeZeros (A n)) (h0 : ∀ n, blaschkeProduct (u n) (A n) 0 = 0)
    (hlim : TendstoLocallyUniformlyOn (blaschkeForwardIter u A) B atTop (ball (0 : ℂ) 1))
    (hconst : ¬ ∀ z ∈ ball (0 : ℂ) 1, B z = 0) :
    let Z := {w : ℂ // w ∈ ball (0 : ℂ) 1 ∧ B w = 0}
    let ι : Type := Σ z : Z, Fin (analyticOrderNatAt B z.1)
    ∃ (α : ℕ → Circle) (S : ℕ → Finset ι),
      (∀ n, S n ⊆ S (n + 1)) ∧ (∀ p : ι, ∃ n, p ∈ S n) ∧
      (∀ n, ∀ z ∈ ball (0 : ℂ) 1,
        blaschkeForwardIter u A n z =
          (α n : ℂ) * ∏ p ∈ S n, normalizedBlaschkeFactor p.1.1 z) := by
  classical
  have hord_stab := eventually_analyticOrderNatAt_blaschkeForwardIter_eq hA h0 hlim hconst
  let Z := {w : ℂ // w ∈ ball (0 : ℂ) 1 ∧ B w = 0}
  let ι : Type := Σ z : Z, Fin (analyticOrderNatAt B z.1)
  let ζ : ι → ℂ := fun p ↦ p.1.1
  have hord_le_B : ∀ n, ∀ z ∈ ball (0 : ℂ) 1,
      analyticOrderNatAt (blaschkeForwardIter u A n) z ≤ analyticOrderNatAt B z := fun n z hz ↦ by
    have hmono := monotone_nat_of_le_succ fun k ↦
      analyticOrderNatAt_blaschkeForwardIter_mono hA h0 k hz
    obtain ⟨N, hN⟩ := (hord_stab z hz).exists_forall_of_atTop
    exact (hmono (le_max_left n N)).trans_eq (hN (max n N) (le_max_right n N))
  choose v M hM hBn_eq using fun n ↦ exists_finiteBlaschke_eq_blaschkeForwardIter hA n
  have hM_count : ∀ n, ∀ z ∈ ball (0 : ℂ) 1,
      (M n).count z = analyticOrderNatAt (blaschkeForwardIter u A n) z := fun n z hz ↦ by
    have hcongr : blaschkeForwardIter u A n =ᶠ[𝓝 z] blaschkeProduct (v n) (M n) :=
      Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)
        fun w hw ↦ hBn_eq n w (ball_subset_closedBall hw)
    rw [analyticOrderNatAt, analyticOrderAt_congr hcongr,
      analyticOrderAt_blaschkeProduct (v n) (hM n) hz, ENat.toNat_natCast]
  choose α hα_eq using fun n ↦ finiteBlaschke_eq_phase_mul_normalizedProd (v n) (M := M n)
  have hS_fin : ∀ n : ℕ,
      ({p : ι | p.2.1 < analyticOrderNatAt (blaschkeForwardIter u A n) p.1.1}).Finite := fun n ↦ by
    let T0 : Finset (ℂ × ℕ) := (M n).toFinset ×ˢ Finset.range ((M n).card)
    have hsub : {p : ι | p.2.1 < analyticOrderNatAt (blaschkeForwardIter u A n) p.1.1} ⊆
        (fun p : ι ↦ (p.1.1, p.2.1)) ⁻¹' (T0 : Set (ℂ × ℕ)) := fun p hp ↦ by
      rw [Set.mem_preimage, Finset.mem_coe, Finset.mem_product, Finset.mem_range]
      have hlt : p.2.1 < (M n).count p.1.1 := by rw [hM_count n p.1.1 p.1.2.1]; exact hp
      exact ⟨Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (Nat.zero_lt_of_lt hlt)),
        hlt.trans_le (Multiset.count_le_card _ _)⟩
    refine (T0.finite_toSet.preimage fun p _ q _ hpq ↦ ?_).subset hsub
    have h1 : p.1 = q.1 := Subtype.ext (Prod.mk.inj hpq).1
    rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩; dsimp only at h1 hpq; subst h1
    exact Sigma.ext rfl (heq_of_eq (Fin.ext (Prod.mk.inj hpq).2))
  let S : ℕ → Finset ι := fun n ↦ (hS_fin n).toFinset
  have hS_mem : ∀ n (p : ι),
      p ∈ S n ↔ p.2.1 < analyticOrderNatAt (blaschkeForwardIter u A n) p.1.1 :=
    fun n p ↦ (hS_fin n).mem_toFinset
  have hS_map : ∀ n, (S n).val.map ζ = M n := fun n ↦ by
    apply Multiset.ext.mpr; intro w
    by_cases hw : w ∈ ball (0 : ℂ) 1
    · by_cases hBw : B w = 0
      · let z : Z := ⟨w, hw, hBw⟩
        have hcnt : ((S n).val.map ζ).count w = ((S n).filter (fun p : ι ↦ p.1 = z)).card := by
          rw [Multiset.count_map]
          have hfilt : (S n).val.filter (fun p : ι ↦ w = ζ p) =
              ((S n).filter (fun p : ι ↦ p.1 = z)).val := by
            rw [Finset.filter_val]; congr 1; ext p
            exact ⟨fun h ↦ Subtype.ext h.symm, fun h ↦ (congrArg Subtype.val h).symm⟩
          rw [hfilt]; rfl
        rw [hcnt, hM_count n w hw]
        have hle := hord_le_B n w hw
        let f : Fin (analyticOrderNatAt (blaschkeForwardIter u A n) w) → ι :=
          fun j ↦ ⟨z, ⟨j.1, j.2.trans_le hle⟩⟩
        have heq : (S n).filter (fun p : ι ↦ p.1 = z) = Finset.univ.image f := by
          ext p; simp only [Finset.mem_filter, hS_mem, Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hp, hpz⟩; rcases p with ⟨p1, p2⟩; dsimp only at hp hpz; subst hpz
            exact ⟨⟨p2.1, hp⟩, rfl⟩
          · rintro ⟨j, rfl⟩; exact ⟨j.2, rfl⟩
        rw [heq, Finset.card_image_of_injective _ (fun j₁ j₂ h ↦ by
          have h' : (⟨j₁.1, j₁.2.trans_le hle⟩ : Fin (analyticOrderNatAt B w)) =
              ⟨j₂.1, j₂.2.trans_le hle⟩ := eq_of_heq (Sigma.mk.inj_iff.mp h).2
          exact Fin.ext (congrArg (fun x : Fin (analyticOrderNatAt B w) ↦ x.val) h')),
          Finset.card_fin]
      · have hBn_ne : blaschkeForwardIter u A n w ≠ 0 := fun h0' ↦
          hBw (zeroSet_blaschkeForwardIter_subset_limit h0 hlim n ⟨hw, h0'⟩).2
        have hM0 : (M n).count w = 0 := by
          rw [hM_count n w hw, analyticOrderNatAt,
            (analyticOnNhd_blaschkeForwardIter_closedBall hA n w
              (ball_subset_closedBall hw)).analyticOrderAt_eq_zero.mpr hBn_ne, ENat.toNat_zero]
        have hS0 : ((S n).val.map ζ).count w = 0 := Multiset.count_eq_zero.mpr fun hmem ↦ by
          rcases Multiset.mem_map.mp hmem with ⟨p, _, rfl⟩; exact hBw p.1.2.2
        rw [hS0, hM0]
    · have hM0 : (M n).count w = 0 := Multiset.count_eq_zero.mpr fun hmem ↦
        hw (mem_ball_zero_iff.mpr (hM n w hmem))
      have hS0 : ((S n).val.map ζ).count w = 0 := Multiset.count_eq_zero.mpr fun hmem ↦ by
        rcases Multiset.mem_map.mp hmem with ⟨p, _, rfl⟩; exact hw p.1.2.1
      rw [hS0, hM0]
  refine ⟨α, S,
    fun n p hp ↦ (hS_mem _ p).mpr
      (((hS_mem n p).mp hp).trans_le (analyticOrderNatAt_blaschkeForwardIter_mono hA h0 n p.1.2.1)),
    fun p ↦ let ⟨n, hn⟩ := (hord_stab p.1.1 p.1.2.1).exists
      ⟨n, (hS_mem n p).mpr (hn.symm ▸ p.2.2)⟩,
    fun n z hz ↦ by
      rw [hBn_eq n z (ball_subset_closedBall hz), hα_eq n z, ← hS_map n, Multiset.map_map]; rfl⟩
/-- **Limit of forward iteration of finite Blaschke products**: if $b_n = B_{u_n, A_n}$ are finite
Blaschke products fixing the origin and their forward iterates $B_n = b_n \circ \cdots \circ b_0$
converge locally uniformly on $B(0, 1)$ to $B$, then $B$ is bounded holomorphic on $B(0, 1)$, and
either $B \equiv 0$ on $B(0, 1)$ or the bundled element `toHInftyBanachAlg hB_bh` is a Blaschke
element (`Complex.IsBlaschkeElement`). -/
theorem blaschkeForwardIter_const_or_isBlaschkeElement
    {u : ℕ → Circle} {A : ℕ → Multiset ℂ} {B : ℂ → ℂ}
    (hA : ∀ n, IsUnitDiscBlaschkeZeros (A n))
    (h0 : ∀ n, blaschkeProduct (u n) (A n) 0 = 0)
    (hlim : TendstoLocallyUniformlyOn (blaschkeForwardIter u A) B atTop (ball (0 : ℂ) 1)) :
    ∃ hB_bh : IsBoundedHolomorphicOn (ball (0 : ℂ) 1) B,
      (∀ z ∈ ball (0 : ℂ) 1, B z = 0) ∨ IsBlaschkeElement (toHInftyBanachAlg hB_bh) := by
  classical
  have hB_bh := isBoundedHolomorphicOn_of_tendstoLocallyUniformlyOn_blaschkeForwardIter hA hlim
  refine ⟨hB_bh, ?_⟩
  by_cases hconst : ∀ z ∈ ball (0 : ℂ) 1, B z = 0
  · exact Or.inl hconst
  · right
    let Z := {w : ℂ // w ∈ ball (0 : ℂ) 1 ∧ B w = 0}
    let ι : Type := Σ z : Z, Fin (analyticOrderNatAt B z.1)
    let ζ : ι → ℂ := fun p ↦ p.1.1
    have hsum_B := (summable_one_sub_norm_zeroSet_blaschkeForwardIter hA h0 hlim hconst).1
    obtain ⟨hι_count, hζ_bl⟩ := isBlaschkeSeq_limitZeroMultiset hB_bh hconst hsum_B
    obtain ⟨α, S, hS_mono, hS_exh, hBn_prod⟩ :=
      exists_exhaustion_blaschkeForwardIter hA h0 hlim hconst
    have hprod_tendsto : ∀ z ∈ ball (0 : ℂ) 1,
        Tendsto (fun n ↦ ∏ p ∈ S n, normalizedBlaschkeFactor (ζ p) z) atTop
          (𝓝 (∏' p : ι, normalizedBlaschkeFactor (ζ p) z)) := fun z hz ↦
      tendsto_finsetProd_exhaustion (multipliable_normalizedBlaschkeFactor hζ_bl hz) hS_mono hS_exh
    obtain ⟨z₀, hz₀, hBz₀⟩ : ∃ z₀ ∈ ball (0 : ℂ) 1, B z₀ ≠ 0 := by push Not at hconst; exact hconst
    have hPz₀_ne : (∏' p : ι, normalizedBlaschkeFactor (ζ p) z₀) ≠ 0 := by
      have hne := (coe_blaschkeSeqHInfty_eq_zero_iff (1 : Circle) hζ_bl ⟨z₀, hz₀⟩).not.mpr
        (by rintro ⟨p, hp⟩; have hp' : z₀ = p.1.1 := hp; exact hBz₀ (by rw [hp']; exact p.1.2.2))
      simpa [coe_blaschkeSeqHInfty_apply, blaschkeSeqMap_def] using hne
    have hα_lim : Tendsto (fun n ↦ (α n : ℂ)) atTop
        (𝓝 (B z₀ / ∏' p : ι, normalizedBlaschkeFactor (ζ p) z₀)) := by
      refine ((hlim.tendsto_at hz₀).div (hprod_tendsto z₀ hz₀) hPz₀_ne).congr' ?_
      filter_upwards [(hprod_tendsto z₀ hz₀).eventually_ne hPz₀_ne] with n hn
      change blaschkeForwardIter u A n z₀ / (∏ p ∈ S n, normalizedBlaschkeFactor (ζ p) z₀) =
        (α n : ℂ)
      rw [hBn_prod n z₀ hz₀, mul_div_cancel_right₀ _ hn]
    set c : ℂ := B z₀ / ∏' p : ι, normalizedBlaschkeFactor (ζ p) z₀
    have hc_norm : ‖c‖ = 1 := by
      have hnorm_lim := continuous_norm.continuousAt.tendsto.comp hα_lim
      have hconst1 : (fun n ↦ ‖(α n : ℂ)‖) = fun _ ↦ (1 : ℝ) := funext fun n ↦ Circle.norm_coe _
      rw [Function.comp_def, hconst1] at hnorm_lim
      exact tendsto_nhds_unique hnorm_lim tendsto_const_nhds
    let u₀ : Circle := ⟨c, mem_sphere_zero_iff_norm.mpr hc_norm⟩
    have hB_eq_seq : toHInftyBanachAlg hB_bh = blaschkeSeqHInfty u₀ hζ_bl := by
      apply Subtype.ext; ext w
      change B w.1 = blaschkeSeqMap u₀ ζ w.1
      rw [blaschkeSeqMap_def]
      exact tendsto_nhds_unique (hlim.tendsto_at w.2)
        ((hα_lim.mul (hprod_tendsto w.1 w.2)).congr fun n ↦ (hBn_prod n w.1 w.2).symm)
    rw [hB_eq_seq]
    exact @isBlaschkeElement_blaschkeSeqHInfty ι hι_count u₀ ζ hζ_bl
end LimitBlaschkeTheorem

/-! ### Frostman boundary counterexample and repaired $L^1$ theorem -/
section BoundaryErratumCounterexample

theorem deriv_zero_normalizedPair {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    let A : Multiset ℂ := 0 ::ₘ {(r : ℂ)}
    IsUnitDiscBlaschkeZeros A ∧
    (∀ z : ℂ, blaschkeProduct (-1 : Circle) A z = z * normalizedBlaschkeFactor (r : ℂ) z) ∧
    deriv (blaschkeProduct (-1 : Circle) A) 0 = (r : ℂ) := by
  intro A
  have hA : IsUnitDiscBlaschkeZeros A := by
    rw [isUnitDiscBlaschkeZeros_cons, isUnitDiscBlaschkeZeros_singleton]
    exact ⟨by simp, by rw [Complex.norm_of_nonneg hr0.le]; exact hr1⟩
  have h2 : ∀ z : ℂ, blaschkeProduct (-1 : Circle) A z =
      z * normalizedBlaschkeFactor (r : ℂ) z := by
    intro z
    have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
    rw [show A = 0 ::ₘ {(r : ℂ)} from rfl, blaschkeProduct_cons, blaschkeFactor_zero,
      blaschkeProduct_singleton, normalizedBlaschkeFactor_eq_norm_div hr_ne,
      Complex.norm_of_nonneg hr0.le, div_self hr_ne, one_mul, blaschkeFactor_def]
    simp only [Circle.coe_neg, Circle.coe_one, Complex.conj_ofReal]; ring
  have hd : deriv (blaschkeProduct (-1 : Circle) A) 0 = (r : ℂ) := by
    have hdiff : DifferentiableAt ℂ (normalizedBlaschkeFactor (r : ℂ)) 0 :=
      (analyticAt_normalizedBlaschkeFactor
        (mem_ball_zero_iff.mpr (by rw [Complex.norm_of_nonneg hr0.le]; exact hr1))
        (mem_ball_self zero_lt_one)).differentiableAt
    have hhd : HasDerivAt (fun z ↦ z * normalizedBlaschkeFactor (r : ℂ) z)
        (1 * normalizedBlaschkeFactor (r : ℂ) 0 +
          0 * deriv (normalizedBlaschkeFactor (r : ℂ)) 0) 0 :=
      (hasDerivAt_id (0 : ℂ)).mul hdiff.hasDerivAt
    have hval : 1 * normalizedBlaschkeFactor (r : ℂ) 0 +
        0 * deriv (normalizedBlaschkeFactor (r : ℂ)) 0 = (r : ℂ) := by
      rw [one_mul, zero_mul, add_zero, normalizedBlaschkeFactor_apply_zero,
        Complex.norm_of_nonneg hr0.le]
    rw [hval] at hhd
    exact (hhd.congr_of_eventuallyEq (Eventually.of_forall h2)).deriv
  exact ⟨hA, h2, hd⟩
/-- Counterexample to the unguarded Frostman boundary convergence claim:
taking $b_n(z) = z \cdot \frac{2^{-(n+1)} - z}{1 - 2^{-(n+1)} z}$ gives finite Blaschke products of
degree $2$ ($d_n = 1 < 2$) with $b_n(0) = 0$, $b_n'(0) = 2^{-(n+1)} > 0$, and summable Frostman
series $\sum_{n \ge 0} (1 - b_n'(0)) \log\frac{1}{1 - b_n'(0)} < \infty$, yet
`blaschkeForwardIter u A` converges locally uniformly on $B(0, 1)$ to the constant function $0$
(which is not a Blaschke element) and satisfies
$\int_{\mathbb{T}} \|B_n(e^{2\pi i t}) - 0\|\,dt = 1$ for every $n$. -/
theorem exists_counterexample_ferreira_thm_boundary :
    ∃ (u : ℕ → Circle) (A : ℕ → Multiset ℂ) (M : ℕ),
      (∀ n, IsUnitDiscBlaschkeZeros (A n)) ∧
      (∀ n, blaschkeProduct (u n) (A n) 0 = 0) ∧
      (∀ n, (deriv (blaschkeProduct (u n) (A n)) 0).im = 0 ∧
        0 < (deriv (blaschkeProduct (u n) (A n)) 0).re) ∧
      (∀ n, (A n).card - 1 < M) ∧
      Summable (fun n ↦
        (1 - (deriv (blaschkeProduct (u n) (A n)) 0).re) *
          Real.log (1 / (1 - (deriv (blaschkeProduct (u n) (A n)) 0).re))) ∧
      TendstoLocallyUniformlyOn (blaschkeForwardIter u A) (fun _ ↦ (0 : ℂ)) atTop
        (ball (0 : ℂ) 1) ∧
      ¬ IsBlaschkeElement (0 : HInftyBanachAlg (ball (0 : ℂ) 1)) ∧
      (∀ n, ∫ t : UnitAddCircle,
        ‖blaschkeForwardIter u A n (AddCircle.toCircle t : ℂ) - 0‖ = 1) := by
  let r : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ (n + 1)
  have hr_pos : ∀ n, 0 < r n := fun n ↦ pow_pos (by norm_num) (n + 1)
  have hr_le_half : ∀ n, r n ≤ 1 / 2 := fun n ↦ by
    dsimp [r]; rw [pow_succ]
    exact (mul_le_mul_of_nonneg_right (pow_le_one₀ (by norm_num) (by norm_num))
      (by norm_num)).trans_eq (one_mul _)
  have hr_lt : ∀ n, r n < 1 := fun n ↦ by linarith [hr_le_half n]
  let u : ℕ → Circle := fun _ ↦ -1
  let A : ℕ → Multiset ℂ := fun n ↦ 0 ::ₘ {(r n : ℂ)}
  have hinfo := fun n ↦ deriv_zero_normalizedPair (hr_pos n) (hr_lt n)
  have hA : ∀ n, IsUnitDiscBlaschkeZeros (A n) := fun n ↦ (hinfo n).1
  have h0 : ∀ n, blaschkeProduct (u n) (A n) 0 = 0 := fun n ↦ by rw [(hinfo n).2.1 0, zero_mul]
  have hd : ∀ n, deriv (blaschkeProduct (u n) (A n)) 0 = (r n : ℂ) := fun n ↦ (hinfo n).2.2
  have hsum_frost : Summable (fun n ↦
      (1 - (deriv (blaschkeProduct (u n) (A n)) 0).re) *
        Real.log (1 / (1 - (deriv (blaschkeProduct (u n) (A n)) 0).re))) := by
    refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_)
      ((summable_nat_add_iff 1).mpr summable_geometric_two)
    · rw [hd n, Complex.ofReal_re]
      have hu_pos : 0 < 1 - r n := by linarith [hr_le_half n]
      exact mul_nonneg hu_pos.le
        (Real.log_nonneg ((one_le_div hu_pos).mpr (by linarith [hr_pos n])))
    · rw [hd n, Complex.ofReal_re]
      have hu_pos : 0 < 1 - r n := by linarith [hr_le_half n]
      calc (1 - r n) * Real.log (1 / (1 - r n))
          ≤ (1 - r n) * (1 / (1 - r n) - 1) :=
            mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (one_div_pos.mpr hu_pos))
              hu_pos.le
        _ = r n := by field_simp [hu_pos.ne']; ring
  have hstep_norm : ∀ n, ∀ z ∈ ball (0 : ℂ) 1,
      ‖blaschkeProduct (u n) (A n) z‖ ≤ ‖z‖ * (1 - ((1 - ‖z‖) / 2) * (1 / 2)) := by
    intro n z hz
    have hsp := PaperLib.Complex.norm_le_mul_one_sub_of_mapsTo_ball_zero
      (differentiableOn_blaschkeProduct_ball (u n) (hA n))
      (mapsTo_blaschkeProduct_ball (u n) (hA n) (by simp [A])) (h0 n) hz
    rw [hd n, Complex.norm_of_nonneg (hr_pos n).le] at hsp
    have h1 : (1 / 2 : ℝ) ≤ 1 - r n := by linarith [hr_le_half n]
    have h2 : 0 ≤ (1 - ‖z‖) / 2 := by linarith [mem_ball_zero_iff.mp hz]
    exact hsp.trans (mul_le_mul_of_nonneg_left (by nlinarith) (norm_nonneg z))
  have hloc : TendstoLocallyUniformlyOn (blaschkeForwardIter u A) (fun _ ↦ (0 : ℂ)) atTop
      (ball (0 : ℂ) 1) := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]; intro K hK_sub hK_comp
    by_cases hKe : K = ∅
    · rw [hKe]; exact tendstoUniformlyOn_empty
    · obtain ⟨z₀, hz₀, hmax⟩ :=
        hK_comp.exists_isMaxOn (Set.nonempty_iff_ne_empty.mpr hKe) continuous_norm.continuousOn
      set ρ : ℝ := ‖z₀‖; have hρ_lt : ρ < 1 := mem_ball_zero_iff.mp (hK_sub hz₀)
      set q : ℝ := 1 - (1 - ρ) / 4
      have hq_pos : 0 < q := by dsimp [q]; linarith [norm_nonneg z₀]
      have hq_lt : q < 1 := by dsimp [q]; linarith
      have hiter_le_norm : ∀ n, ∀ z ∈ K, ‖blaschkeForwardIter u A n z‖ ≤ ‖z‖ := fun n z hz ↦ by
        induction n with
        | zero =>
          have hlt : 1 - ((1 - ‖z‖) / 2) * (1 / 2) ≤ 1 := by
            linarith [mem_ball_zero_iff.mp (hK_sub hz)]
          exact (hstep_norm 0 z (hK_sub hz)).trans (by nlinarith [norm_nonneg z])
        | succ m ihm =>
          have hm_mem : blaschkeForwardIter u A m z ∈ ball (0 : ℂ) 1 :=
            mem_ball_zero_iff.mpr (ihm.trans_lt (mem_ball_zero_iff.mp (hK_sub hz)))
          have hlt : 1 - ((1 - ‖blaschkeForwardIter u A m z‖) / 2) * (1 / 2) ≤ 1 := by
            linarith [mem_ball_zero_iff.mp hm_mem]
          exact ((hstep_norm (m + 1) _ hm_mem).trans
            (by nlinarith [norm_nonneg (blaschkeForwardIter u A m z)])).trans ihm
      have hiter_le : ∀ n, ∀ z ∈ K, ‖blaschkeForwardIter u A n z‖ ≤ q ^ (n + 1) := fun n ↦ by
        induction n with
        | zero =>
          intro z hz
          have hq_ge : 1 - ((1 - ‖z‖) / 2) * (1 / 2) ≤ q := by
            have hz_le : ‖z‖ ≤ ρ := hmax hz; dsimp [q]; linarith
          calc ‖blaschkeForwardIter u A 0 z‖
              ≤ ‖z‖ * (1 - ((1 - ‖z‖) / 2) * (1 / 2)) := hstep_norm 0 z (hK_sub hz)
            _ ≤ 1 * q := mul_le_mul ((hmax hz).trans hρ_lt.le) hq_ge
                (by linarith [norm_nonneg z]) zero_le_one
            _ = q ^ (0 + 1) := by simp
        | succ k ih =>
          intro z hz
          have hwk_mem : blaschkeForwardIter u A k z ∈ ball (0 : ℂ) 1 :=
            mem_ball_zero_iff.mpr
              ((hiter_le_norm k z hz).trans_lt (mem_ball_zero_iff.mp (hK_sub hz)))
          have hq_ge : 1 - ((1 - ‖blaschkeForwardIter u A k z‖) / 2) * (1 / 2) ≤ q := by
            have hle : ‖blaschkeForwardIter u A k z‖ ≤ ρ :=
              (hiter_le_norm k z hz).trans (hmax hz)
            dsimp [q]; linarith
          calc ‖blaschkeForwardIter u A (k + 1) z‖
              ≤ ‖blaschkeForwardIter u A k z‖ *
                  (1 - ((1 - ‖blaschkeForwardIter u A k z‖) / 2) * (1 / 2)) :=
                hstep_norm (k + 1) _ hwk_mem
            _ ≤ q ^ (k + 1) * q := mul_le_mul (ih z hz) hq_ge
                (by linarith [norm_nonneg (blaschkeForwardIter u A k z)])
                (pow_nonneg hq_pos.le _)
            _ = q ^ (k + 2) := (pow_succ q (k + 1)).symm
      rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
      have hpow : Tendsto (fun n : ℕ ↦ q ^ (n + 1)) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one hq_pos.le hq_lt).comp (tendsto_add_atTop_nat 1)
      filter_upwards [hpow.eventually (gt_mem_nhds hε)] with n hn z hz
      rw [dist_zero_left]; exact (hiter_le n z hz).trans_lt hn
  refine ⟨u, A, 2, hA, h0, fun n ↦ ⟨(hd n).symm ▸ Complex.ofReal_im _, by
      simpa [hd n] using hr_pos n⟩, fun n ↦ by simp [A], hsum_frost, hloc,
    fun h0bl ↦ not_isInnerElement_zero h0bl.isInnerElement, fun n ↦ ?_⟩
  rw [show (fun t : UnitAddCircle ↦ ‖blaschkeForwardIter u A n (AddCircle.toCircle t : ℂ) - 0‖) =
      fun _ ↦ (1 : ℝ) from funext fun t ↦ by
    rw [sub_zero]; exact norm_blaschkeForwardIter_eq_one_sphere hA n (by simp [Circle.norm_coe])]
  simp [AddCircle.volume_eq_smul_haarAddCircle]
end BoundaryErratumCounterexample

/-! ### Sharp repaired $L^1$ boundary convergence under the Frostman condition -/
section RepairedBoundaryTheorem
private lemma poissonKernel_unit_le_of_norm_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    {z ζ : ℂ} (hz : ‖z‖ ≤ r) (hζ : ‖ζ‖ = 1) :
    poissonKernel 0 z ζ ≤ (1 + r) / (1 - r) := by
  rw [poissonKernel_def, sub_zero, sub_zero, hζ, one_pow]
  have h1mr_pos : 0 < 1 - r := sub_pos.mpr hr1
  have h1mz_le : 1 - ‖z‖ ≤ ‖ζ - z‖ := by
    have htri := norm_sub_norm_le ζ z; rw [hζ] at htri; linarith
  have hden_ge : 1 - r ≤ ‖ζ - z‖ := by linarith
  have hnum_le : 1 - ‖z‖ ^ 2 ≤ (1 + r) * (1 - ‖z‖) := by
    have : 1 - ‖z‖ ^ 2 = (1 + ‖z‖) * (1 - ‖z‖) := by ring
    rw [this]; exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  rw [div_le_div_iff₀ (sq_pos_of_pos (lt_of_lt_of_le h1mr_pos hden_ge)) h1mr_pos]
  calc (1 - ‖z‖ ^ 2) * (1 - r)
      ≤ ((1 + r) * (1 - ‖z‖)) * (1 - r) := mul_le_mul_of_nonneg_right hnum_le h1mr_pos.le
    _ = (1 + r) * ((1 - ‖z‖) * (1 - r)) := by ring
    _ ≤ (1 + r) * (‖ζ - z‖ * ‖ζ - z‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul h1mz_le hden_ge h1mr_pos.le (norm_nonneg _)) (by linarith)
    _ = (1 + r) * ‖ζ - z‖ ^ 2 := by rw [sq]
private lemma norm_sub_le_poisson_mul_L1_of_analyticOnNhd
    {f g : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (closedBall (0 : ℂ) 1))
    (hg : AnalyticOnNhd ℂ g (closedBall (0 : ℂ) 1))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) r) :
    ‖f z - g z‖ ≤ ((1 + r) / (1 - r)) *
      ∫ t : UnitAddCircle, ‖f (AddCircle.toCircle t : ℂ) - g (AddCircle.toCircle t : ℂ)‖ := by
  have hz_ball : z ∈ ball (0 : ℂ) 1 :=
    mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz).trans_lt hr1)
  have hdiff : DiffContOnCl ℂ (fun w ↦ f w - g w) (ball (0 : ℂ) 1) :=
    DifferentiableOn.diffContOnCl (by
      rw [closure_ball (0 : ℂ) one_ne_zero]; exact hf.differentiableOn.sub hg.differentiableOn)
  have hrepr : f z - g z =
      ∫ t : UnitAddCircle, poissonKernel 0 z (AddCircle.toCircle t : ℂ) •
        (f (AddCircle.toCircle t : ℂ) - g (AddCircle.toCircle t : ℂ)) := by
    simp only [show (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle by
      simp [AddCircle.volume_eq_smul_haarAddCircle]]
    have htr := AddCircle.integral_haarAddCircle_comp_toCircle (T := 1)
      (fun w ↦ poissonKernel 0 z w • (f w - g w)) 0 1
    simp only [Complex.ofReal_one, one_mul, add_zero] at htr
    rw [htr, ← hdiff.circleAverage_re_herglotzRieszKernel_smul hz_ball]
    exact (Real.circleAverage_congr_sphere fun w _ ↦ by
      simp [poissonKernel_eq_re_herglotzRieszKernel]).symm
  rw [hrepr]
  have hcont_sub : Continuous (fun t : UnitAddCircle ↦
      f (AddCircle.toCircle t : ℂ) - g (AddCircle.toCircle t : ℂ)) :=
    (hf.continuousOn.sub hg.continuousOn).comp_continuous continuous_toCircle_val
      fun t ↦ by rw [mem_closedBall_zero_iff, Circle.norm_coe]
  have hcont_K : Continuous (fun t : UnitAddCircle ↦
      poissonKernel 0 z (AddCircle.toCircle t : ℂ)) :=
    (TauCeti.continuousOn_poissonKernel (c := 0) (w := z) (s := sphere 0 1) fun h ↦
      (mem_ball_zero_iff.mp hz_ball).ne (mem_sphere_zero_iff_norm.mp h)).comp_continuous
      continuous_toCircle_val fun t ↦ by rw [mem_sphere_zero_iff_norm, Circle.norm_coe]
  calc ‖∫ t : UnitAddCircle, poissonKernel 0 z (AddCircle.toCircle t : ℂ) •
          (f (AddCircle.toCircle t : ℂ) - g (AddCircle.toCircle t : ℂ))‖
      ≤ ∫ t : UnitAddCircle, ‖poissonKernel 0 z (AddCircle.toCircle t : ℂ) •
          (f (AddCircle.toCircle t : ℂ) - g (AddCircle.toCircle t : ℂ))‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ t : UnitAddCircle, ((1 + r) / (1 - r)) *
          ‖f (AddCircle.toCircle t : ℂ) - g (AddCircle.toCircle t : ℂ)‖ := by
        refine integral_mono ((hcont_K.smul hcont_sub).norm.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
          ((hcont_sub.norm.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)).const_mul _) fun t ↦ ?_
        have hK_nn : 0 ≤ poissonKernel 0 z (AddCircle.toCircle t : ℂ) :=
          TauCeti.poissonKernel_nonneg (by
            simpa [Circle.norm_coe] using (mem_ball_zero_iff.mp hz_ball).le)
        rw [norm_smul, Real.norm_of_nonneg hK_nn]
        exact mul_le_mul_of_nonneg_right
          (poissonKernel_unit_le_of_norm_le hr0 hr1 (mem_closedBall_zero_iff.mp hz)
            (Circle.norm_coe _)) (norm_nonneg _)
    _ = ((1 + r) / (1 - r)) *
          ∫ t : UnitAddCircle, ‖f (AddCircle.toCircle t : ℂ) - g (AddCircle.toCircle t : ℂ)‖ :=
        integral_const_mul _ _
private lemma blaschkeForwardIter_deriv_zero_eq_prod
    {u : ℕ → Circle} {A : ℕ → Multiset ℂ}
    (hA : ∀ n, IsUnitDiscBlaschkeZeros (A n)) (h0 : ∀ n, blaschkeProduct (u n) (A n) 0 = 0)
    (n : ℕ) : deriv (blaschkeForwardIter u A n) 0 =
      ∏ k ∈ Finset.range (n + 1), deriv (blaschkeProduct (u k) (A k)) 0 := by
  induction n with
  | zero => simp [blaschkeForwardIter_def]
  | succ k ih =>
    have hf0 : HasDerivAt (blaschkeProduct (u (k + 1)) (A (k + 1)))
        (deriv (blaschkeProduct (u (k + 1)) (A (k + 1))) 0) (blaschkeForwardIter u A k 0) := by
      rw [blaschkeForwardIter_zero_apply h0 k]
      exact (differentiableAt_blaschkeProduct_of_mem_closedBall (u (k + 1)) (hA (k + 1))
        (mem_closedBall_self zero_le_one)).hasDerivAt
    have hg0 : HasDerivAt (blaschkeForwardIter u A k) (deriv (blaschkeForwardIter u A k) 0) 0 :=
      (analyticOnNhd_blaschkeForwardIter_closedBall hA k 0
        (mem_closedBall_self zero_le_one)).differentiableAt.hasDerivAt
    have hcomp : HasDerivAt (blaschkeForwardIter u A (k + 1))
        (deriv (blaschkeProduct (u (k + 1)) (A (k + 1))) 0 *
          deriv (blaschkeForwardIter u A k) 0) 0 := hf0.comp 0 hg0
    rw [hcomp.deriv, ih, mul_comm, ← Finset.prod_range_succ]
private lemma integral_norm_blaschkeForwardIter_succ_sub_le
    {u : ℕ → Circle} {A : ℕ → Multiset ℂ} {M : ℕ}
    (hA : ∀ n, IsUnitDiscBlaschkeZeros (A n)) (h0 : ∀ n, blaschkeProduct (u n) (A n) 0 = 0)
    (hderiv : ∀ n, (deriv (blaschkeProduct (u n) (A n)) 0).im = 0 ∧
      0 < (deriv (blaschkeProduct (u n) (A n)) 0).re)
    (hdeg : ∀ n, (A n).card - 1 < M) (n : ℕ) :
    ∫ t : UnitAddCircle, ‖blaschkeForwardIter u A (n + 1) (AddCircle.toCircle t : ℂ) -
        blaschkeForwardIter u A n (AddCircle.toCircle t : ℂ)‖ ≤
      (M : ℝ) * rybkinBound (1 - (deriv (blaschkeProduct (u (n + 1)) (A (n + 1))) 0).re) := by
  classical
  obtain ⟨v, N, hN, hBn_eq⟩ := exists_finiteBlaschke_eq_blaschkeForwardIter hA n
  let Fn : HInftyBanachAlg (ball (0 : ℂ) 1) :=
    finiteBlaschkeHInfty v (isUnitDiscBlaschkeZeros_iff.mp hN)
  have hFn_in : IsInnerElement Fn := isInnerElement_finiteBlaschkeHInfty v _
  have hFn0 : Fn.1 ⟨0, mem_ball_self zero_lt_one⟩ = 0 := by
    rw [coe_finiteBlaschkeHInfty_apply, ← hBn_eq 0 (mem_closedBall_self zero_le_one)]
    exact blaschkeForwardIter_zero_apply h0 n
  have hFn_rad : ∀ t : UnitAddCircle,
      radialBoundaryValue Fn t = blaschkeForwardIter u A n (AddCircle.toCircle t : ℂ) := fun t ↦
    (radialBoundaryValue_finiteBlaschke_eq hN t).trans
      (hBn_eq _ (by rw [mem_closedBall_zero_iff, Circle.norm_coe])).symm
  let φ : ℂ → ℝ := fun w ↦ ‖blaschkeProduct (u (n + 1)) (A (n + 1)) w - w‖
  have hφ_cont : ContinuousOn φ (closedBall (0 : ℂ) 1) :=
    ((analyticOnNhd_blaschkeProduct_closedBall (u (n + 1)) (hA (n + 1))).continuousOn.sub
      continuousOn_id).norm
  have hφ_meas : AEStronglyMeasurable φ
      (Measure.map (fun t : UnitAddCircle ↦ (AddCircle.toCircle t : ℂ))
        (volume : Measure UnitAddCircle)) := by
    have hsupp : ∀ᵐ z ∂Measure.map (fun t : UnitAddCircle ↦ (AddCircle.toCircle t : ℂ))
        (volume : Measure UnitAddCircle), z ∈ closedBall (0 : ℂ) 1 :=
      (ae_map_iff continuous_toCircle_val.aemeasurable isClosed_closedBall.measurableSet).mpr
        (Eventually.of_forall fun t ↦ by
          change (AddCircle.toCircle t : ℂ) ∈ closedBall (0 : ℂ) 1
          rw [mem_closedBall_zero_iff, Circle.norm_coe])
    exact (hφ_cont.measurable_piecewise (continuousOn_const (c := (0 : ℝ)))
      isClosed_closedBall.measurableSet).stronglyMeasurable.aestronglyMeasurable.congr
      (hsupp.mono fun z hz ↦ Set.piecewise_eq_of_mem _ _ _ hz)
  have hdm : ∫ t : UnitAddCircle,
      ‖blaschkeForwardIter u A (n + 1) (AddCircle.toCircle t : ℂ) -
        blaschkeForwardIter u A n (AddCircle.toCircle t : ℂ)‖ =
      ∫ t : UnitAddCircle, φ (AddCircle.toCircle t : ℂ) := by
    have h1 : (fun t : UnitAddCircle ↦
        ‖blaschkeForwardIter u A (n + 1) (AddCircle.toCircle t : ℂ) -
          blaschkeForwardIter u A n (AddCircle.toCircle t : ℂ)‖) =
        fun t ↦ φ (radialBoundaryValue Fn t) := by ext t; dsimp only [φ]; rw [hFn_rad t]; rfl
    rw [h1]; exact PaperLib.Complex.integral_comp_radialBoundaryValue_eq hFn_in hFn0 hφ_meas
  rw [hdm]
  obtain ⟨A', _, hA'_props, hA'_card, hbn_eq, _, hderiv_le⟩ :=
    exists_normalized_blaschkeProduct_of_deriv_zero_pos (u (n + 1)) (hA (n + 1)) (h0 (n + 1))
      (hderiv (n + 1)).1 (hderiv (n + 1)).2
  have hpt_le : ∀ t : UnitAddCircle, φ (AddCircle.toCircle t : ℂ) ≤
      (A'.map fun a ↦ ‖normalizedBlaschkeFactor a (AddCircle.toCircle t : ℂ) - 1‖).sum := fun t ↦ by
    set w : ℂ := (AddCircle.toCircle t : ℂ)
    have hw1 : ‖w‖ = 1 := Circle.norm_coe (AddCircle.toCircle t)
    dsimp only [φ]
    rw [hbn_eq w, show w * (A'.map fun a ↦ normalizedBlaschkeFactor a w).prod - w =
        w * ((A'.map fun a ↦ normalizedBlaschkeFactor a w).prod - 1) by ring,
      norm_mul, hw1, one_mul]
    have hmul_le := Multiset.norm_prod_sub_one_le
      (s := A'.map fun a ↦ normalizedBlaschkeFactor a w) fun ζ hζ ↦ by
        rcases Multiset.mem_map.mp hζ with ⟨a, ha, rfl⟩
        exact (norm_normalizedBlaschkeFactor_eq_one_of_norm_eq_one (hA'_props a ha).2 hw1).le
    rwa [Multiset.map_map] at hmul_le
  have hint_φ : Integrable (fun t : UnitAddCircle ↦ φ (AddCircle.toCircle t : ℂ)) volume :=
    (hφ_cont.comp_continuous continuous_toCircle_val fun t ↦ by
      rw [mem_closedBall_zero_iff, Circle.norm_coe]).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_sum : ∀ s : Multiset ℂ, (∀ a ∈ s, ‖a‖ < 1) →
      Integrable (fun t : UnitAddCircle ↦
        (s.map fun a ↦ ‖normalizedBlaschkeFactor a (AddCircle.toCircle t : ℂ) - 1‖).sum) volume ∧
      (∫ t : UnitAddCircle,
        (s.map fun a ↦ ‖normalizedBlaschkeFactor a (AddCircle.toCircle t : ℂ) - 1‖).sum) =
        (s.map fun a ↦ ∫ t : UnitAddCircle,
          ‖normalizedBlaschkeFactor a (AddCircle.toCircle t : ℂ) - 1‖).sum := fun s hs ↦ by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s' ih =>
      obtain ⟨hint', heq'⟩ := ih fun b hb ↦ hs b (Multiset.mem_cons_of_mem hb)
      have hint_a := integrable_norm_normalizedBlaschkeFactor_sub_one
        (hs a (Multiset.mem_cons_self _ _))
      simp only [Multiset.map_cons, Multiset.sum_cons]
      exact ⟨hint_a.add hint', by rw [integral_add hint_a hint', heq']⟩
  obtain ⟨hint_A', heq_A'⟩ := hint_sum A' fun a ha ↦ (hA'_props a ha).2
  set δ : ℝ := 1 - (deriv (blaschkeProduct (u (n + 1)) (A (n + 1))) 0).re
  have hδ_mem : δ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (re_deriv_blaschkeProduct_zero_le_one (hA (n + 1)) (h0 (n + 1))),
      by dsimp [δ]; linarith [(hderiv (n + 1)).2]⟩
  have hterm_le : ∀ a ∈ A',
      (∫ t : UnitAddCircle, ‖normalizedBlaschkeFactor a (AddCircle.toCircle t : ℂ) - 1‖) ≤
        rybkinBound δ := fun a ha ↦
    (integral_norm_normalizedBlaschkeFactor_sub_one_le (hA'_props a ha).1 (hA'_props a ha).2).trans
      (rybkinBound_mono ⟨sub_nonneg.mpr (hA'_props a ha).2.le, by linarith [norm_nonneg a]⟩
        hδ_mem (by dsimp [δ]; linarith [hderiv_le a ha]))
  have hsum_le_aux : ∀ s : Multiset ℂ,
      (∀ a ∈ s, (∫ t : UnitAddCircle,
        ‖normalizedBlaschkeFactor a (AddCircle.toCircle t : ℂ) - 1‖) ≤ rybkinBound δ) →
      (s.map fun a ↦ ∫ t : UnitAddCircle,
        ‖normalizedBlaschkeFactor a (AddCircle.toCircle t : ℂ) - 1‖).sum ≤
        (s.card : ℝ) * rybkinBound δ := fun s hs ↦ by
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s' ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add,
        Nat.cast_one, add_mul, one_mul]
      linarith [hs a (Multiset.mem_cons_self a s'),
        ih fun b hb ↦ hs b (Multiset.mem_cons_of_mem hb)]
  have hcard_le : (A'.card : ℝ) ≤ (M : ℝ) := by
    have h1 : A'.card < M := by have h2 := hdeg (n + 1); omega
    exact_mod_cast h1.le
  calc ∫ t : UnitAddCircle, φ (AddCircle.toCircle t : ℂ)
      ≤ ∫ t : UnitAddCircle,
          (A'.map fun a ↦ ‖normalizedBlaschkeFactor a (AddCircle.toCircle t : ℂ) - 1‖).sum :=
        integral_mono hint_φ hint_A' hpt_le
    _ = (A'.map fun a ↦ ∫ t : UnitAddCircle,
          ‖normalizedBlaschkeFactor a (AddCircle.toCircle t : ℂ) - 1‖).sum := heq_A'
    _ ≤ (A'.card : ℝ) * rybkinBound δ := hsum_le_aux A' hterm_le
    _ ≤ (M : ℝ) * rybkinBound δ := mul_le_mul_of_nonneg_right hcard_le (rybkinBound_nonneg hδ_mem)
private lemma uniformCauchySeqOn_of_summable_L1_diff
    {u : ℕ → Circle} {A : ℕ → Multiset ℂ} (hA : ∀ n, IsUnitDiscBlaschkeZeros (A n))
    (hsum_L1 : Summable (fun n ↦ ∫ t : UnitAddCircle,
      ‖blaschkeForwardIter u A (n + 1) (AddCircle.toCircle t : ℂ) -
        blaschkeForwardIter u A n (AddCircle.toCircle t : ℂ)‖))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    UniformCauchySeqOn (blaschkeForwardIter u A) atTop (closedBall (0 : ℂ) r) := by
  let d : ℕ → ℝ := fun n ↦ ∫ t : UnitAddCircle,
    ‖blaschkeForwardIter u A (n + 1) (AddCircle.toCircle t : ℂ) -
      blaschkeForwardIter u A n (AddCircle.toCircle t : ℂ)‖
  have hL1_le_sum : ∀ {m n : ℕ}, m ≤ n → ∫ t : UnitAddCircle,
      ‖blaschkeForwardIter u A n (AddCircle.toCircle t : ℂ) -
        blaschkeForwardIter u A m (AddCircle.toCircle t : ℂ)‖ ≤ ∑ k ∈ Finset.Ico m n, d k := by
    intro m n hmn; induction hmn with
    | refl => simp
    | @step n' hmn' ih =>
      rw [Finset.sum_Ico_succ_top hmn']
      have hint_sub : ∀ a b : ℕ, Integrable (fun t : UnitAddCircle ↦
          ‖blaschkeForwardIter u A a (AddCircle.toCircle t : ℂ) -
            blaschkeForwardIter u A b (AddCircle.toCircle t : ℂ)‖) volume := fun a b ↦
        (((analyticOnNhd_blaschkeForwardIter_closedBall hA a).continuousOn.sub
          (analyticOnNhd_blaschkeForwardIter_closedBall hA b).continuousOn).comp_continuous
          continuous_toCircle_val fun t ↦ by
            rw [mem_closedBall_zero_iff, Circle.norm_coe]).norm.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      calc ∫ t : UnitAddCircle, ‖blaschkeForwardIter u A (n' + 1) (AddCircle.toCircle t : ℂ) -
            blaschkeForwardIter u A m (AddCircle.toCircle t : ℂ)‖
          ≤ ∫ t : UnitAddCircle, (‖blaschkeForwardIter u A (n' + 1) (AddCircle.toCircle t : ℂ) -
              blaschkeForwardIter u A n' (AddCircle.toCircle t : ℂ)‖ +
              ‖blaschkeForwardIter u A n' (AddCircle.toCircle t : ℂ) -
                blaschkeForwardIter u A m (AddCircle.toCircle t : ℂ)‖) :=
            integral_mono (hint_sub (n' + 1) m) ((hint_sub (n' + 1) n').add (hint_sub n' m))
              fun t ↦ norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ = d n' + ∫ t : UnitAddCircle, ‖blaschkeForwardIter u A n' (AddCircle.toCircle t : ℂ) -
              blaschkeForwardIter u A m (AddCircle.toCircle t : ℂ)‖ :=
            integral_add (hint_sub (n' + 1) n') (hint_sub n' m)
        _ ≤ (∑ k ∈ Finset.Ico m n', d k) + d n' := by linarith
  rw [Metric.uniformCauchySeqOn_iff]; intro ε hε
  set C : ℝ := (1 + r) / (1 - r); have hC_pos : 0 < C := div_pos (by linarith) (sub_pos.mpr hr1)
  obtain ⟨N, hN⟩ := (Metric.cauchySeq_iff.mp hsum_L1.hasSum.tendsto_sum_nat.cauchySeq)
    (ε / C) (div_pos hε hC_pos)
  have hbound : ∀ {a b : ℕ}, N ≤ a → a ≤ b → ∀ z ∈ closedBall (0 : ℂ) r,
      dist (blaschkeForwardIter u A a z) (blaschkeForwardIter u A b z) < ε := by
    intro a b ha hab z hz; rw [dist_comm, dist_eq_norm]
    have hdist_lt : ∑ k ∈ Finset.Ico a b, d k < ε / C := by
      have hnn : 0 ≤ ∑ k ∈ Finset.Ico a b, d k :=
        Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ norm_nonneg _
      rw [Finset.sum_Ico_eq_sub _ hab] at hnn ⊢
      have hdlt := hN b (ha.trans hab) a ha
      rw [Real.dist_eq, abs_of_nonneg hnn] at hdlt; exact hdlt
    calc ‖blaschkeForwardIter u A b z - blaschkeForwardIter u A a z‖
        ≤ C * ∫ t : UnitAddCircle, ‖blaschkeForwardIter u A b (AddCircle.toCircle t : ℂ) -
            blaschkeForwardIter u A a (AddCircle.toCircle t : ℂ)‖ :=
          norm_sub_le_poisson_mul_L1_of_analyticOnNhd
            (analyticOnNhd_blaschkeForwardIter_closedBall hA b)
            (analyticOnNhd_blaschkeForwardIter_closedBall hA a) hr0 hr1 hz
      _ ≤ C * ∑ k ∈ Finset.Ico a b, d k := mul_le_mul_of_nonneg_left (hL1_le_sum hab) hC_pos.le
      _ < C * (ε / C) := mul_lt_mul_of_pos_left hdist_lt hC_pos
      _ = ε := mul_div_cancel₀ ε hC_pos.ne'
  exact ⟨N, fun m hm n hn z hz ↦ (le_total m n).elim (fun h ↦ hbound hm h z hz)
    fun h ↦ by rw [dist_comm]; exact hbound hn h z hz⟩

private lemma tendstoLocallyUniformlyOn_of_summable_L1_diff
    {u : ℕ → Circle} {A : ℕ → Multiset ℂ} (hA : ∀ n, IsUnitDiscBlaschkeZeros (A n))
    (hsum_L1 : Summable (fun n ↦ ∫ t : UnitAddCircle,
      ‖blaschkeForwardIter u A (n + 1) (AddCircle.toCircle t : ℂ) -
        blaschkeForwardIter u A n (AddCircle.toCircle t : ℂ)‖)) :
    ∃ Bfun : ℂ → ℂ,
      TendstoLocallyUniformlyOn (blaschkeForwardIter u A) Bfun atTop (ball (0 : ℂ) 1) := by
  classical
  have hex_pt : ∀ z ∈ ball (0 : ℂ) 1, ∃ L : ℂ,
      Tendsto (fun n ↦ blaschkeForwardIter u A n z) atTop (𝓝 L) := fun z hz ↦
    cauchySeq_tendsto_of_complete
      ((uniformCauchySeqOn_of_summable_L1_diff hA hsum_L1 (norm_nonneg z)
        (mem_ball_zero_iff.mp hz)).cauchySeq (mem_closedBall_zero_iff.mpr le_rfl))
  let Bfun : ℂ → ℂ := fun z ↦ if hz : z ∈ ball (0 : ℂ) 1 then (hex_pt z hz).choose else 0
  have hBfun_pt : ∀ z ∈ ball (0 : ℂ) 1,
      Tendsto (fun n ↦ blaschkeForwardIter u A n z) atTop (𝓝 (Bfun z)) := fun z hz ↦ by
    rw [show Bfun z = (hex_pt z hz).choose from dite_eq_left hz]; exact (hex_pt z hz).choose_spec
  refine ⟨Bfun, (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mpr ?_⟩
  intro K hK_sub hK_comp
  by_cases hKe : K = ∅
  · rw [hKe]; exact tendstoUniformlyOn_empty
  · obtain ⟨z₀, hz₀, hmax⟩ :=
      hK_comp.exists_isMaxOn (Set.nonempty_iff_ne_empty.mpr hKe) continuous_norm.continuousOn
    exact ((uniformCauchySeqOn_of_summable_L1_diff hA hsum_L1 (norm_nonneg z₀)
      (mem_ball_zero_iff.mp (hK_sub hz₀))).tendstoUniformlyOn_of_tendsto fun z hz ↦ hBfun_pt z
        (mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz).trans_lt
          (mem_ball_zero_iff.mp (hK_sub hz₀))))).mono
      fun z hz ↦ mem_closedBall_zero_iff.mpr (hmax hz)

private lemma deriv_limit_ne_zero_of_summable_one_sub
    {u : ℕ → Circle} {A : ℕ → Multiset ℂ} {Bfun : ℂ → ℂ}
    (hA : ∀ n, IsUnitDiscBlaschkeZeros (A n)) (h0 : ∀ n, blaschkeProduct (u n) (A n) 0 = 0)
    (hderiv : ∀ n, (deriv (blaschkeProduct (u n) (A n)) 0).im = 0 ∧
      0 < (deriv (blaschkeProduct (u n) (A n)) 0).re)
    (hsum_one_sub : Summable (fun n ↦ 1 - (deriv (blaschkeProduct (u n) (A n)) 0).re))
    (hloc : TendstoLocallyUniformlyOn (blaschkeForwardIter u A) Bfun atTop (ball (0 : ℂ) 1)) :
    deriv Bfun 0 ≠ 0 := by
  have hderiv_lim := (hloc.deriv (Eventually.of_forall fun n ↦
    differentiableOn_blaschkeForwardIter_ball hA n) isOpen_ball).tendsto_at
    (mem_ball_self zero_lt_one)
  have hreal : ∀ n, deriv (blaschkeProduct (u n) (A n)) 0 =
      ((deriv (blaschkeProduct (u n) (A n)) 0).re : ℂ) := fun n ↦
    Complex.ext rfl (by simp [(hderiv n).1])
  have hnorm_sum : Summable (fun k ↦ ‖deriv (blaschkeProduct (u k) (A k)) 0 - 1‖) := by
    refine hsum_one_sub.congr fun k ↦ ?_
    have heq1 : deriv (blaschkeProduct (u k) (A k)) 0 - 1 =
        (((deriv (blaschkeProduct (u k) (A k)) 0).re - 1 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sub, Complex.ofReal_one, ← hreal k]
    rw [heq1, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (re_deriv_blaschkeProduct_zero_le_one (hA k) (h0 k)))]
  have hne0 : ∀ k, (1 : ℂ) + (deriv (blaschkeProduct (u k) (A k)) 0 - 1) ≠ 0 := fun k ↦ by
    rw [add_sub_cancel, hreal k]; exact Complex.ofReal_ne_zero.mpr (hderiv k).2.ne'
  have hprod_ne : (∏' k : ℕ, (deriv (blaschkeProduct (u k) (A k)) 0)) ≠ 0 := by
    simpa only [add_sub_cancel] using tprod_one_add_ne_zero_of_summable hne0 hnorm_sum
  have hmul : Multipliable (fun k : ℕ ↦ deriv (blaschkeProduct (u k) (A k)) 0) := by
    simpa only [add_sub_cancel] using multipliable_one_add_of_summable hnorm_sum
  have hprod_lim : Tendsto (fun n ↦ deriv (blaschkeForwardIter u A n) 0) atTop
      (𝓝 (∏' k : ℕ, deriv (blaschkeProduct (u k) (A k)) 0)) := by
    simp_rw [blaschkeForwardIter_deriv_zero_eq_prod hA h0]
    exact hmul.hasProd.tendsto_prod_nat.comp (tendsto_add_atTop_nat 1)
  rw [tendsto_nhds_unique hderiv_lim hprod_lim]; exact hprod_ne

/-- Sharp Frostman $L^1$ boundary convergence for forward-iterated finite Blaschke products: let
$b_n = B_{u_n, A_n}$ be finite Blaschke products fixing $0$ with $b_n'(0) > 0$, uniformly bounded
degrees $|A_n| - 1 < M$, and both $\sum_n (1 - b_n'(0)) < \infty$ and
$\sum_n (1 - b_n'(0)) \log\frac{1}{1 - b_n'(0)} < \infty$. Then:
1. the boundary $L^1$ increments
   $\int_{\mathbb{T}} \|B_{n+1}(e^{2\pi i t}) - B_n(e^{2\pi i t})\|\,dt$ are summable;
2. there exists a Blaschke element $B \in H^\infty_b(B(0, 1))$ such that `blaschkeForwardIter u A`
   converges locally uniformly on $B(0, 1)$ to `bcfZeroExtend B.1`;
3. the boundary values $B_n(e^{2\pi i t})$ converge in $L^1(\mathbb{T})$ to
   `radialBoundaryValue B`. -/
theorem blaschkeForwardIter_tendsto_L1_of_frostman
    {u : ℕ → Circle} {A : ℕ → Multiset ℂ} {M : ℕ}
    (hA : ∀ n, IsUnitDiscBlaschkeZeros (A n)) (h0 : ∀ n, blaschkeProduct (u n) (A n) 0 = 0)
    (hderiv : ∀ n, (deriv (blaschkeProduct (u n) (A n)) 0).im = 0 ∧
      0 < (deriv (blaschkeProduct (u n) (A n)) 0).re)
    (hdeg : ∀ n, (A n).card - 1 < M)
    (hsum_one_sub : Summable (fun n ↦ 1 - (deriv (blaschkeProduct (u n) (A n)) 0).re))
    (hsum_frost : Summable (fun n ↦
      (1 - (deriv (blaschkeProduct (u n) (A n)) 0).re) *
        Real.log (1 / (1 - (deriv (blaschkeProduct (u n) (A n)) 0).re)))) :
    Summable (fun n ↦ ∫ t : UnitAddCircle,
      ‖blaschkeForwardIter u A (n + 1) (AddCircle.toCircle t : ℂ) -
        blaschkeForwardIter u A n (AddCircle.toCircle t : ℂ)‖) ∧
    ∃ B : HInftyBanachAlg (ball (0 : ℂ) 1), IsBlaschkeElement B ∧
      TendstoLocallyUniformlyOn (blaschkeForwardIter u A) (bcfZeroExtend B.1) atTop
        (ball (0 : ℂ) 1) ∧
      Tendsto (fun n ↦ ∫ t : UnitAddCircle,
        ‖blaschkeForwardIter u A n (AddCircle.toCircle t : ℂ) - radialBoundaryValue B t‖)
        atTop (𝓝 0) := by
  classical
  have hsum_ryb : Summable (fun n ↦
      (M : ℝ) * rybkinBound (1 - (deriv (blaschkeProduct (u (n + 1)) (A (n + 1))) 0).re)) := by
    have h0ryb : Summable (fun n ↦
        rybkinBound (1 - (deriv (blaschkeProduct (u n) (A n)) 0).re)) := by
      simpa [rybkinBound_def, mul_assoc] using
        (hsum_one_sub.mul_left (2 + Real.log (2 * Real.pi ^ 2))).add (hsum_frost.mul_left 2)
    exact ((summable_nat_add_iff 1).mpr h0ryb).mul_left (M : ℝ)
  have hsum_L1 : Summable (fun n ↦ ∫ t : UnitAddCircle,
      ‖blaschkeForwardIter u A (n + 1) (AddCircle.toCircle t : ℂ) -
        blaschkeForwardIter u A n (AddCircle.toCircle t : ℂ)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun n ↦ integral_norm_blaschkeForwardIter_succ_sub_le hA h0 hderiv hdeg n) hsum_ryb
  obtain ⟨Bfun, hloc⟩ := tendstoLocallyUniformlyOn_of_summable_L1_diff hA hsum_L1
  obtain ⟨hB_bh, hconst_or_bl⟩ := blaschkeForwardIter_const_or_isBlaschkeElement hA h0 hloc
  have hderiv_pos := deriv_limit_ne_zero_of_summable_one_sub hA h0 hderiv hsum_one_sub hloc
  have hB_bl : IsBlaschkeElement (toHInftyBanachAlg hB_bh) := hconst_or_bl.resolve_left fun hzero ↦
    hderiv_pos (by
      rw [(Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
        hzero).deriv_eq, deriv_const])
  let B : HInftyBanachAlg (ball (0 : ℂ) 1) := toHInftyBanachAlg hB_bh
  have hloc_B : TendstoLocallyUniformlyOn (blaschkeForwardIter u A) (bcfZeroExtend B.1) atTop
      (ball (0 : ℂ) 1) := hloc.congr_right fun z hz ↦ by rw [bcfZeroExtend_of_mem B.1 hz]; rfl
  choose v N hN hBn_eq using fun n ↦ exists_finiteBlaschke_eq_blaschkeForwardIter (u := u) hA n
  let F : ℕ → HInftyBanachAlg (ball (0 : ℂ) 1) :=
    fun n ↦ finiteBlaschkeHInfty (v n) (isUnitDiscBlaschkeZeros_iff.mp (hN n))
  have hF_loc : TendstoLocallyUniformlyOn (fun n z ↦ bcfZeroExtend (F n).1 z) (bcfZeroExtend B.1)
      atTop (ball (0 : ℂ) 1) := hloc_B.congr fun n z hz ↦ by
    rw [bcfZeroExtend_of_mem (F n).1 hz, coe_finiteBlaschkeHInfty_apply]
    exact hBn_eq n z (ball_subset_closedBall hz)
  have hL1_lim : Tendsto (fun n : ℕ ↦ ∫ t : UnitAddCircle,
      ‖radialBoundaryValue (F n) t - radialBoundaryValue B t‖) atTop (𝓝 0) :=
    PaperLib.Complex.tendsto_integral_norm_sub_of_tendstoLocallyUniformlyOn_isInnerElement
      (fun n ↦ isInnerElement_finiteBlaschkeHInfty (v n)
        (isUnitDiscBlaschkeZeros_iff.mp (hN n)))
      hB_bl.isInnerElement hF_loc
  have hL1_lim' : Tendsto (fun n ↦ ∫ t : UnitAddCircle,
      ‖blaschkeForwardIter u A n (AddCircle.toCircle t : ℂ) -
        radialBoundaryValue B t‖) atTop (𝓝 0) := by
    refine hL1_lim.congr fun n ↦ integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [(radialBoundaryValue_finiteBlaschke_eq (hN n) t).trans
      (hBn_eq n _ (by rw [mem_closedBall_zero_iff, Circle.norm_coe])).symm]
  exact ⟨hsum_L1, B, hB_bl, hloc_B, hL1_lim'⟩

/-- Frostman $L^1$ boundary convergence under a uniform positive derivative lower bound: replacing
explicit summability of $1 - b_n'(0)$ with $c \le b_n'(0)$ ($c > 0$, which together with the
Frostman condition implies $\sum_n (1 - b_n'(0)) < \infty$) yields the same $L^1$ summability,
Blaschke limit, and strong $L^1(\mathbb{T})$ boundary convergence. -/
theorem blaschkeForwardIter_tendsto_L1_of_frostman_of_pos_inf
    {u : ℕ → Circle} {A : ℕ → Multiset ℂ} {M : ℕ} {c : ℝ} (hc : 0 < c)
    (hA : ∀ n, IsUnitDiscBlaschkeZeros (A n)) (h0 : ∀ n, blaschkeProduct (u n) (A n) 0 = 0)
    (hderiv : ∀ n, (deriv (blaschkeProduct (u n) (A n)) 0).im = 0 ∧
      c ≤ (deriv (blaschkeProduct (u n) (A n)) 0).re)
    (hdeg : ∀ n, (A n).card - 1 < M)
    (hsum_frost : Summable (fun n ↦
      (1 - (deriv (blaschkeProduct (u n) (A n)) 0).re) *
        Real.log (1 / (1 - (deriv (blaschkeProduct (u n) (A n)) 0).re)))) :
    Summable (fun n ↦ ∫ t : UnitAddCircle,
      ‖blaschkeForwardIter u A (n + 1) (AddCircle.toCircle t : ℂ) -
        blaschkeForwardIter u A n (AddCircle.toCircle t : ℂ)‖) ∧
    ∃ B : HInftyBanachAlg (ball (0 : ℂ) 1), IsBlaschkeElement B ∧
      TendstoLocallyUniformlyOn (blaschkeForwardIter u A) (bcfZeroExtend B.1) atTop
        (ball (0 : ℂ) 1) ∧
      Tendsto (fun n ↦ ∫ t : UnitAddCircle,
        ‖blaschkeForwardIter u A n (AddCircle.toCircle t : ℂ) - radialBoundaryValue B t‖)
        atTop (𝓝 0) :=
  blaschkeForwardIter_tendsto_L1_of_frostman hA h0
    (fun n ↦ ⟨(hderiv n).1, lt_of_lt_of_le hc (hderiv n).2⟩) hdeg
    (summable_one_sub_of_summable_frostman hc
      (fun n ↦ ⟨(hderiv n).2, re_deriv_blaschkeProduct_zero_le_one (hA n) (h0 n)⟩) hsum_frost)
    hsum_frost
end RepairedBoundaryTheorem
end Papers.arxiv_2206_00374
