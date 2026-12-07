module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. Chaouchi, M. Kostić, D. Velinov,
   "Metrical almost periodicity: Levitan and Bebutov concepts", arXiv:2209.13576,
   https://arxiv.org/abs/2209.13576. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_13576.AitDadsExample
public import Papers.arxiv_2209_13576.Defs
public import Papers.arxiv_2209_13576.MultiDimLevitan
public import Papers.arxiv_2209_13576.StrongApproximation
public import Papers.arxiv_2209_13576.WaveEquations

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Pairing
import Papers.arxiv_2209_13576.MetricalProps

/-!
# Formalization Notes Counterexamples and Sharp Repairs for `arXiv:2209.13576v1`

Genuine-carrier counterexamples and sharp repairs for the five mathematical discrepancies
identified in B. Chaouchi, M. Kostić, and D. Velinov (`arXiv:2209.13576v1`):

1. **Proposition 2.6** (`main.tex:321-328`): under the literal
   `k`-independent witness quantifier of Definition 2.5(ii) (`main.tex:310`) and multivalued
   `ρ = Set.univ`, compact-restriction monotonicity holds with `c_K = 1` yet Bebutov uniform
   recurrence does not imply type-`1` Bebutov uniform recurrence. Both sharp repairs in
   `MetricalProps.lean` (`bebutovUniformlyRecurrentType1PerK_of_bebutovPerK` and
   `bebutovUniformlyRecurrentType1_of_isFunctionalRel`) are verified against this counterexample.
2. **Proposition 2.11** (`main.tex:435-489`): literal condition `(e)`
   (`main.tex:447-451`) fails on `C(K)` (even restricted to continuous functions `H`) and collapses
   every `P_K` to the zero pseudometric whenever `Λ'' ≠ {0}`; omitting `(e)` / uniform-shift
   approximation `Eq. (2.4)` refutes both Parts `(i)` and `(ii)` on `F(t) = t`; and even
   under `Eq. (2.4)` with zero error, Part `(ii)` fails for general nonempty `Λ' ⊆ Λ''`
   (e.g. `F(t) = exp(i t)` on `Λ' = π + 2πℤ`). All four branches are repaired non-vacuously in
   `StrongApproximation.lean`.
3. **Example 2.12** (`main.tex:535-538`): for `c ≠ 0` and a continuous
   `(φ(1), c)`-periodic `p : ℝ → ℂ`, `p ∘ φ` is uniformly Poisson `c`-stable and satisfies
   `(p ∘ φ)(· + 2 ^ (l + 1)) → c * (p ∘ φ)(·)` uniformly on compacts, rather than converging to
   `(p ∘ φ)(·)` unless `c = 1` (using `aitDadsVarphi` from `AitDadsExample.lean`).
4. **Example 2.16** (`main.tex:607-611`): the single-frequency (`k = 1`)
   hyperplane obstruction for `ℤ^n + closedBall 0 δ` (`n ≥ 2`, `0 < δ < 1 / 4`) does not refute
   multi-dimensional Bogolyubov property `(S)`, which holds with `k = n` coordinate frequencies.
5. **Subsection 3.3 2D Poisson formula** (`main.tex:841-845`): the literal 2D wave-equation
   formula `wavePoisson2D` in `WaveEquations.lean` omits the normalization factor `1 / (2 * π * d)`,
   yielding `wavePoisson2D 1 (fun _ ↦ 1) (fun _ ↦ 0) 0 x = 2π ≠ 1`, repaired by
   `wavePoisson2DNormalized`.

## Main declarations

- `prop26CounterexampleFun`, `prop26Counterexample_restriction_mono`,
  `prop26Counterexample_isBebutovUniformlyRecurrent`,
  `prop26Counterexample_isBebutovUniformlyRecurrentType1PerK`, `prop26Counterexample_not_type1`:
  Proposition 2.6 counterexample and verification of the per-index repair.
- `prop211_cond_e_false_continuous`, `prop211LinearFun`,
  `prop211LinearFun_isLevitanStronglyAlmostPeriodic`, `prop211LinearFun_not_isLevitanNormal`,
  `prop211LinearFun_not_isLevitanAlmostPeriodic`, `prop211ExpUnitFun`, `prop211OddPiSet`,
  `prop211ExpUnitFun_isTrigPoly`, `prop211ExpUnitFun_not_isLevitanAlmostPeriodic_oddPi`:
  Proposition 2.11 counterexamples refuting literal condition `(e)`, unshifted approximation, and
  arbitrary `Λ' ⊆ Λ''`.
- `expHalfPeriod`, `expHalfPeriod_period`,
  `expHalfPeriod_comp_aitDadsVarphi_isUniformlyPoissonCStable`,
  `expHalfPeriod_comp_aitDadsVarphi_not_tendsto_self`: Example 2.12 refutation (`c = -1`) and
  sharp uniform limit `c * (p ∘ φ)`.
- `intLatticeSet`, `isRelativelyDenseEuclid_intLatticeSet`, `intLatticeSet_satisfies_statementS`,
  `intLatticeSet_satisfies_statementS_of_bogolyubov`, `not_neg_bogolyubovStatementS`,
  `not_single_frequency_intLatticeSet`: Example 2.16 `k = n` verification and `k = 1` isolation.
- `wavePoisson2D_time_zero`, `wavePoisson2D_const_zero`, `wavePoisson2D_const_zero_ne`,
  `wavePoisson2DNormalized_const_zero`: Subsection 3.3 2D Poisson normalization counterexample and
  repair.

## Source correspondence

- `main.tex` lines 321–328 (Proposition 2.6).
- `main.tex` lines 435–489 (Proposition 2.11).
- `main.tex` lines 535–538 (Example 2.12).
- `main.tex` lines 607–611 (Example 2.16).
- `main.tex` lines 841–845 (Subsection 3.3 2D Poisson formula).
-/

public section

namespace Papers.arxiv_2209_13576

open Filter MeasureTheory Metric Set Topology
open scoped NNReal Pointwise

/-! ### 1. Erratum 1: Proposition 2.6 (`main.tex:321-328`) -/

section Erratum1Prop26

private def blockN (m : ℕ) : ℕ := (Nat.unpair m).1 + 1
private def blockK (m : ℕ) : ℕ := (Nat.unpair m).2 + 1

private def blockStart : ℕ → ℕ
  | 0 => 0
  | m + 1 => blockStart m + 2 * (blockN m + 1)

private def blockCenter (m : ℕ) : ℕ := blockStart m + blockN m + 1
private def blockEnd (m : ℕ) : ℕ := blockStart (m + 1)

private lemma blockN_pos (m : ℕ) : 1 ≤ blockN m := Nat.succ_pos _
private lemma blockK_pos (m : ℕ) : 1 ≤ blockK m := Nat.succ_pos _

private lemma blockEnd_eq (m : ℕ) : blockEnd m = blockCenter m + blockN m + 1 := by
  simp only [blockEnd, blockStart, blockCenter]; omega

private lemma blockStart_add_one_eq (m : ℕ) :
    (blockCenter m : ℝ) - (blockN m : ℝ) = (blockStart m : ℝ) + 1 := by
  have h : blockStart m + 1 + blockN m = blockCenter m := by simp only [blockCenter]; omega
  have hr : (blockStart m : ℝ) + 1 + (blockN m : ℝ) = (blockCenter m : ℝ) := by exact_mod_cast h
  linarith

private lemma blockCenter_add_N_add_one_eq (m : ℕ) :
    (blockCenter m : ℝ) + (blockN m : ℝ) + 1 = (blockEnd m : ℝ) := by
  exact_mod_cast (blockEnd_eq m).symm

private lemma four_mul_le_blockStart (m : ℕ) : 4 * m ≤ blockStart m := by
  induction m with
  | zero => simp [blockStart]
  | succ m ih =>
    have hN : 1 ≤ blockN m := blockN_pos m
    change 4 * (m + 1) ≤ blockStart m + 2 * (blockN m + 1); omega

private lemma blockStart_strictMono : StrictMono blockStart := by
  refine strictMono_nat_of_lt_succ fun m ↦ ?_
  have hN : 1 ≤ blockN m := blockN_pos m
  change blockStart m < blockStart m + 2 * (blockN m + 1); omega

private lemma blockEnd_le_blockStart_of_lt {i j : ℕ} (hij : i < j) : blockEnd i ≤ blockStart j :=
  blockStart_strictMono.monotone hij

private lemma exists_mem_block {s : ℝ} (hs : 0 ≤ s) :
    ∃ m : ℕ, (blockStart m : ℝ) ≤ s ∧ s ≤ (blockEnd m : ℝ) := by
  classical
  have hex : ∃ m : ℕ, s < (blockStart (m + 1) : ℝ) := by
    refine ⟨⌈s⌉₊, ?_⟩
    have h1 : s ≤ (⌈s⌉₊ : ℝ) := Nat.le_ceil s
    have h2 : (4 * (⌈s⌉₊ + 1) : ℝ) ≤ (blockStart (⌈s⌉₊ + 1) : ℝ) := by
      exact_mod_cast four_mul_le_blockStart (⌈s⌉₊ + 1)
    linarith
  have hm_lt : s < (blockEnd (Nat.find hex) : ℝ) := Nat.find_spec hex
  have hm_ge : (blockStart (Nat.find hex) : ℝ) ≤ s := by
    cases hfind : Nat.find hex with
    | zero => simpa [blockStart] using hs
    | succ k =>
      have hmin := Nat.find_min hex (by rw [hfind]; exact Nat.lt_succ_self k)
      exact not_lt.mp hmin
  exact ⟨Nat.find hex, hm_ge, hm_lt.le⟩

private noncomputable def pieceLocal (N k : ℕ) (u : ℝ) : ℝ :=
  if |u| ≤ (N : ℝ) then Real.sin (2 * Real.pi * (N : ℝ) * u)
  else if |u| ≤ (N : ℝ) + 1 then (k : ℝ) * Real.sin (2 * Real.pi * (k : ℝ) * (|u| - (N : ℝ)))
  else 0

private lemma continuous_pieceLocal (N k : ℕ) : Continuous (pieceLocal N k) := by
  let f₁ : ℝ → ℝ := fun u ↦ Real.sin (2 * Real.pi * (N : ℝ) * u)
  let f₂ : ℝ → ℝ := fun u ↦ (k : ℝ) * Real.sin (2 * Real.pi * (k : ℝ) * (|u| - (N : ℝ)))
  have hf₁ : Continuous f₁ := by fun_prop
  have hf₂ : Continuous f₂ := by fun_prop
  have h2 : Continuous (fun u ↦ if |u| ≤ (N : ℝ) + 1 then f₂ u else 0) := by
    refine Continuous.if_le hf₂ continuous_const continuous_abs continuous_const fun u hu ↦ ?_
    have harg : 2 * Real.pi * (k : ℝ) * (|u| - (N : ℝ)) = ((2 * k : ℕ) : ℝ) * Real.pi := by
      rw [show |u| - (N : ℝ) = 1 by linarith]; push_cast; ring
    dsimp [f₂]; rw [harg, Real.sin_nat_mul_pi, mul_zero]
  refine Continuous.if_le hf₁ h2 continuous_abs continuous_const fun u hu ↦ ?_
  rw [ite_eq_left_iff.mpr fun h ↦ absurd (by linarith : |u| ≤ (N : ℝ) + 1) h]
  have h2' : f₂ u = 0 := by simp [f₂, hu]
  have h1' : f₁ u = 0 := by
    rcases abs_eq (Nat.cast_nonneg N) |>.mp hu with rfl | hneg
    · have harg : 2 * Real.pi * (N : ℝ) * (N : ℝ) = ((2 * N * N : ℕ) : ℝ) * Real.pi := by
        push_cast; ring
      dsimp [f₁]; rw [harg, Real.sin_nat_mul_pi]
    · have harg : 2 * Real.pi * (N : ℝ) * u = -(((2 * N * N : ℕ) : ℝ) * Real.pi) := by
        rw [hneg]; push_cast; ring
      dsimp [f₁]; rw [harg, Real.sin_neg, Real.sin_nat_mul_pi, neg_zero]
  exact h1'.trans h2'.symm

private lemma pieceLocal_eq_zero_of_le {N k : ℕ} {u : ℝ} (hu : (N : ℝ) + 1 ≤ |u|) :
    pieceLocal N k u = 0 := by
  rcases lt_or_eq_of_le hu with hlt | heq
  · simp [pieceLocal, not_le.mpr (by linarith : (N : ℝ) < |u|), not_le.mpr hlt]
  · have harg : 2 * Real.pi * (k : ℝ) * (|u| - (N : ℝ)) = ((2 * k : ℕ) : ℝ) * Real.pi := by
      rw [show |u| - (N : ℝ) = 1 by linarith]; push_cast; ring
    rw [pieceLocal, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (by linarith)),
      ite_eq_left_iff.mpr fun h ↦ absurd heq.symm.le h, harg, Real.sin_nat_mul_pi, mul_zero]

private lemma pieceLocal_core {N k : ℕ} {u : ℝ} (hu : |u| ≤ (N : ℝ)) :
    pieceLocal N k u = Real.sin (2 * Real.pi * (N : ℝ) * u) := by
  simp [pieceLocal, hu]

private lemma pieceLocal_rightCollar {N k : ℕ} {u : ℝ} (h1 : (N : ℝ) < u) (h2 : u ≤ (N : ℝ) + 1) :
    pieceLocal N k u = (k : ℝ) * Real.sin (2 * Real.pi * (k : ℝ) * (u - (N : ℝ))) := by
  have hpos : 0 ≤ u := (Nat.cast_nonneg N).trans h1.le
  simp only [pieceLocal, abs_of_nonneg hpos, not_le.mpr h1, h2, ite_false, ite_true]

private noncomputable def blockPiece (m : ℕ) (t : ℝ) : ℝ :=
  pieceLocal (blockN m) (blockK m) (t - (blockCenter m : ℝ))

/-- Even real-valued oscillatory block series underlying `prop26CounterexampleFun`. -/
noncomputable def prop26Real (t : ℝ) : ℝ := ∑' m : ℕ, blockPiece m |t|

private lemma prop26Real_eq_sum {M : ℝ} {t : ℝ} (ht : |t| ≤ M) :
    prop26Real t = ∑ m ∈ Finset.range (Nat.ceil (max M 0) + 1), blockPiece m |t| := by
  refine tsum_eq_sum fun m hm ↦ ?_
  rw [Finset.mem_range, not_lt] at hm
  refine pieceLocal_eq_zero_of_le ?_
  have hceil : M ≤ (Nat.ceil (max M 0) : ℝ) := (le_max_left M 0).trans (Nat.le_ceil _)
  have hstart : 4 * m ≤ blockStart m := four_mul_le_blockStart m
  have h4 : (Nat.ceil (max M 0) : ℝ) < (blockStart m : ℝ) := by exact_mod_cast (by omega :
    Nat.ceil (max M 0) < blockStart m)
  have hlo : (blockCenter m : ℝ) - |t| ≥ (blockN m : ℝ) + 1 := by
    linarith [blockStart_add_one_eq m]
  exact hlo.trans (le_abs.mpr (Or.inr (by linarith)))

private lemma continuous_prop26Real : Continuous prop26Real := by
  rw [continuous_iff_continuousAt]; intro t₀
  let M : ℝ := |t₀| + 1
  have hev : prop26Real =ᶠ[𝓝 t₀]
      (fun t ↦ ∑ m ∈ Finset.range (Nat.ceil (max M 0) + 1), blockPiece m |t|) := by
    filter_upwards [Metric.ball_mem_nhds t₀ zero_lt_one] with t ht
    have hdist : |t - t₀| < 1 := by simpa [Real.dist_eq] using mem_ball.mp ht
    exact prop26Real_eq_sum (by linarith [(abs_sub_abs_le_abs_sub t t₀).trans hdist.le])
  have hcont : Continuous
      (fun t ↦ ∑ m ∈ Finset.range (Nat.ceil (max M 0) + 1), blockPiece m |t|) := by
    have hpiece : ∀ m, Continuous (fun t : ℝ ↦ blockPiece m |t|) := fun m ↦
      (continuous_pieceLocal (blockN m) (blockK m)).comp (continuous_abs.sub continuous_const)
    fun_prop
  exact hcont.continuousAt.congr hev.symm

private lemma prop26Real_neg (t : ℝ) : prop26Real (-t) = prop26Real t := by
  simp only [prop26Real, abs_neg]

private lemma prop26Real_eq_blockPiece {m : ℕ} {t : ℝ}
    (h1 : (blockStart m : ℝ) ≤ t) (h2 : t ≤ (blockEnd m : ℝ)) :
    prop26Real t = blockPiece m t := by
  rw [prop26Real, abs_of_nonneg ((Nat.cast_nonneg (blockStart m)).trans h1)]
  refine tsum_eq_single m fun j hj ↦ pieceLocal_eq_zero_of_le ?_
  rcases lt_or_gt_of_ne hj with hjm | hmj
  · have hle : (blockEnd j : ℝ) ≤ (blockStart m : ℝ) := by
      exact_mod_cast blockEnd_le_blockStart_of_lt hjm
    have : (blockN j : ℝ) + 1 ≤ t - (blockCenter j : ℝ) := by
      linarith [blockCenter_add_N_add_one_eq j]
    exact this.trans (le_abs_self _)
  · have hle : (blockEnd m : ℝ) ≤ (blockStart j : ℝ) := by
      exact_mod_cast blockEnd_le_blockStart_of_lt hmj
    have : (blockN j : ℝ) + 1 ≤ -(t - (blockCenter j : ℝ)) := by
      linarith [blockStart_add_one_eq j]
    exact this.trans (neg_le_abs _)

/-- Counterexample function for the literal formulation of Proposition 2.6 (`main.tex:321-328`)
under the multivalued relation `ρ = Set.univ`. -/
noncomputable def prop26CounterexampleFun (t : EuclideanSpace ℝ (Fin 1)) (_ : PUnit) : ℝ :=
  prop26Real (t 0)

/-- Functional definitional equality for `prop26CounterexampleFun`. -/
theorem prop26CounterexampleFun_def :
    prop26CounterexampleFun = fun t _ ↦ prop26Real (t 0) := by rfl

/-- Pointwise evaluation equality for `prop26CounterexampleFun`. -/
@[simp] theorem prop26CounterexampleFun_apply (t : EuclideanSpace ℝ (Fin 1)) (x : PUnit) :
    prop26CounterexampleFun t x = prop26Real (t 0) := by rfl

/-- Continuity of `prop26CounterexampleFun` on `ℝ^1`. -/
theorem prop26CounterexampleFun_continuous :
    Continuous (fun t : EuclideanSpace ℝ (Fin 1) ↦ prop26CounterexampleFun t PUnit.unit) :=
  continuous_prop26Real.comp (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0)

/-- Compact-restriction monotonicity (`Eq. (2.2)` of `main.tex:324-327`) holds for
`prop26CounterexampleFun` with constant `c_K = 1` for all compact `K ⊆ K'`. -/
theorem prop26Counterexample_restriction_mono_one
    {K K' : Set (EuclideanSpace ℝ (Fin 1))} (hsub : K ⊆ K') (x : PUnit)
    (τ : EuclideanSpace ℝ (Fin 1)) (yx : EuclideanSpace ℝ (Fin 1) → ℝ)
    (hm' : weightedPhiDiff id (fun _ : ↥(K' ∩ univ) ↦ (1 : ℝ≥0))
        (fun t ↦ prop26CounterexampleFun (t + τ) x) yx ∈
        (supContinuousPseudometric univ K').carrier) :
    ∃ hm : weightedPhiDiff id (fun _ : ↥(K ∩ univ) ↦ (1 : ℝ≥0))
        (fun t ↦ prop26CounterexampleFun (t + τ) x) yx ∈
        (supContinuousPseudometric univ K).carrier,
      pseudonorm (supContinuousPseudometric univ K) _ hm ≤
        pseudonorm (supContinuousPseudometric univ K') _ hm' := by
  rcases mem_supBoundedPseudometric_iff.mp hm' with ⟨hcont', C, hC⟩
  let ι : ↥(K ∩ univ) → ↥(K' ∩ univ) := fun t ↦ ⟨t.1, hsub t.2.1, trivial⟩
  have hι : Continuous ι := Continuous.subtype_mk continuous_subtype_val _
  have heq : weightedPhiDiff id (fun _ : ↥(K ∩ univ) ↦ (1 : ℝ≥0))
      (fun t ↦ prop26CounterexampleFun (t + τ) x) yx =
      (weightedPhiDiff id (fun _ : ↥(K' ∩ univ) ↦ (1 : ℝ≥0))
        (fun t ↦ prop26CounterexampleFun (t + τ) x) yx) ∘ ι := by ext t; simp [ι]
  have hm : weightedPhiDiff id (fun _ : ↥(K ∩ univ) ↦ (1 : ℝ≥0))
      (fun t ↦ prop26CounterexampleFun (t + τ) x) yx ∈
      (supContinuousPseudometric univ K).carrier := by
    rw [mem_supBoundedPseudometric_iff, heq]; exact ⟨hcont'.comp hι, C, fun t ↦ hC (ι t)⟩
  refine ⟨hm, ?_⟩
  have hp_nonneg : 0 ≤ pseudonorm (supContinuousPseudometric univ K') _ hm' :=
    pseudonorm_nonneg _ _ hm'
  rw [pseudonorm_supBoundedPseudometric_le_iff hm hp_nonneg]
  intro t
  have hle := (pseudonorm_supBoundedPseudometric_le_iff hm' hp_nonneg).mp le_rfl (ι t)
  simpa [ι] using hle

/-- Condition `Eq. (2.2)` in the exact existential hypothesis form of
`MetricalProps.bebutovUniformlyRecurrentType1PerK_of_bebutovPerK`. -/
theorem prop26Counterexample_restriction_mono :
    ∀ K (_hK : IsCompactInter (univ : Set (EuclideanSpace ℝ (Fin 1))) K),
      ∃ cK : ℝ, 0 < cK ∧
        ∀ K' (_hK' : IsCompactInter (univ : Set (EuclideanSpace ℝ (Fin 1))) K'), K ⊆ K' →
          ∀ (x : PUnit), ∀ τ ∈ (univ : Set (EuclideanSpace ℝ (Fin 1))),
            ∀ yx : EuclideanSpace ℝ (Fin 1) → ℝ,
              (∀ t ∈ (univ : Set (EuclideanSpace ℝ (Fin 1))),
                yx t ∈ relImage (Set.univ : Set (ℝ × ℝ)) (prop26CounterexampleFun t x)) →
              ∀ hm' : weightedPhiDiff id (fun _ ↦ 1)
                  (fun t ↦ prop26CounterexampleFun (t + τ) x) yx ∈
                  (supContinuousPseudometric univ K').carrier,
                ∃ hm : weightedPhiDiff id (fun _ ↦ 1)
                    (fun t ↦ prop26CounterexampleFun (t + τ) x) yx ∈
                    (supContinuousPseudometric univ K).carrier,
                  pseudonorm (supContinuousPseudometric univ K) _ hm ≤
                    cK * pseudonorm (supContinuousPseudometric univ K') _ hm' := by
  intro K _; refine ⟨1, zero_lt_one, fun K' _ hsub x τ _ yx _ hm' ↦ ?_⟩
  rcases prop26Counterexample_restriction_mono_one hsub x τ yx hm' with ⟨hm, hle⟩
  exact ⟨hm, by simpa only [one_mul] using hle⟩

private lemma euclidOne_norm_eq (s : ℝ) :
    ‖s • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = |s| := by
  rw [norm_smul, Real.norm_eq_abs,
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 1)).1 0, mul_one]

private lemma euclidOne_apply_zero (s : ℝ) :
    (s • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = s := by simp

private lemma euclid_fin_one_norm (τ : EuclideanSpace ℝ (Fin 1)) : ‖τ‖ = |τ 0| := by
  have h : τ = τ 0 • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
    ext j; rw [Subsingleton.elim j 0]; simp
  conv_lhs => rw [h]
  exact euclidOne_norm_eq (τ 0)

/-- `prop26CounterexampleFun` satisfies Definition 2.5(ii) (`IsBebutovUniformlyRecurrent`, with
`k`-independent witness `y_{t;x}`) under `ρ = Set.univ`. -/
theorem prop26Counterexample_isBebutovUniformlyRecurrent :
    IsBebutovUniformlyRecurrent univ univ id (fun _ _ _ ↦ 1) ({univ} : Set (Set PUnit))
      (Set.univ : Set (ℝ × ℝ)) (fun K _ ↦ supContinuousPseudometric univ K)
      prop26CounterexampleFun := by
  rw [isBebutovUniformlyRecurrent_iff]; intro B hB K hK; subst hB
  rcases hK.isCompact.isBounded.subset_closedBall 0 with ⟨R, hR⟩
  let N : ℕ := ⌈max R 0⌉₊ + 1
  let m : ℕ → ℕ := fun k ↦ Nat.pair (N - 1) k
  have hmN : ∀ k, blockN (m k) = N := fun k ↦ by simp only [blockN, m, Nat.unpair_pair]; omega
  let τ : ℕ → EuclideanSpace ℝ (Fin 1) :=
    fun k ↦ (blockCenter (m k) : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  have hτ_norm : Tendsto (fun k ↦ ‖τ k‖) atTop atTop := by
    refine tendsto_atTop_mono (fun k ↦ ?_) tendsto_natCast_atTop_atTop
    rw [euclidOne_norm_eq, abs_of_nonneg (Nat.cast_nonneg _)]
    have hk_le : k ≤ blockCenter (m k) := by
      have h1 : k ≤ m k := Nat.right_le_pair (N - 1) k
      have h2 : 4 * m k ≤ blockStart (m k) := four_mul_le_blockStart (m k)
      simp only [blockCenter]; omega
    exact_mod_cast hk_le
  let y : EuclideanSpace ℝ (Fin 1) → PUnit → ℝ :=
    fun t _ ↦ Real.sin (2 * Real.pi * (N : ℝ) * t 0)
  have hzero : ∀ k (t : ↥(K ∩ univ)),
      prop26Real ((t.1 + τ k) 0) = Real.sin (2 * Real.pi * (N : ℝ) * t.1 0) := fun k t ↦ by
    have ht0 : |t.1 0| ≤ (N : ℝ) := by
      rw [← euclid_fin_one_norm]
      have hnorm : ‖t.1‖ ≤ R := by simpa [mem_closedBall_zero_iff] using hR t.2.1
      have hceil : (⌈max R 0⌉₊ : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.le_succ ⌈max R 0⌉₊
      exact hnorm.trans ((le_max_left R 0).trans ((Nat.le_ceil _).trans hceil))
    have hlo : (blockCenter (m k) : ℝ) - (blockN (m k) : ℝ) ≤ t.1 0 + (blockCenter (m k) : ℝ) := by
      rw [hmN]; linarith [(abs_le.mp ht0).1]
    have hhi : t.1 0 + (blockCenter (m k) : ℝ) ≤ (blockCenter (m k) : ℝ) + (blockN (m k) : ℝ) := by
      rw [hmN]; linarith [(abs_le.mp ht0).2]
    have hs1 : (blockStart (m k) : ℝ) ≤ t.1 0 + (blockCenter (m k) : ℝ) := by
      linarith [blockStart_add_one_eq (m k)]
    have hs2 : t.1 0 + (blockCenter (m k) : ℝ) ≤ (blockEnd (m k) : ℝ) := by
      linarith [blockCenter_add_N_add_one_eq (m k)]
    rw [PiLp.add_apply, euclidOne_apply_zero, prop26Real_eq_blockPiece hs1 hs2, blockPiece,
      pieceLocal_core (abs_le.mpr ⟨by linarith, by linarith⟩), hmN]
    ring_nf
  refine ⟨τ, fun _ ↦ trivial, hτ_norm, y, bebutovConvergesOn_iff.mpr
    ⟨fun _ _ _ _ _ ↦ mem_relImage_iff.mpr trivial, ?_, ?_⟩⟩
  · intro k x _
    have heq : weightedPhiDiff id (fun _ : ↥(K ∩ univ) ↦ (1 : ℝ≥0))
        (fun t ↦ prop26CounterexampleFun (t + τ k) x) (y · x) = 0 := by
      ext t
      simp only [weightedPhiDiff_apply, Pi.zero_apply, id_eq, one_mul,
        prop26CounterexampleFun_apply, coe_nnNorm, NNReal.coe_zero, norm_eq_zero, sub_eq_zero]
      exact hzero k t
    rw [heq]; exact (supContinuousPseudometric univ K).zero_mem
  · refine tendsto_const_nhds.congr' (Eventually.of_forall fun k ↦ Eq.symm ?_)
    have hmem : ∀ x ∈ (univ : Set PUnit),
        weightedPhiDiff id (fun _ : ↥(K ∩ univ) ↦ (1 : ℝ≥0))
          (fun t ↦ prop26CounterexampleFun (t + τ k) x) (y · x) ∈
          (supContinuousPseudometric univ K).carrier := fun x _ ↦ by
      have heq : weightedPhiDiff id (fun _ : ↥(K ∩ univ) ↦ (1 : ℝ≥0))
          (fun t ↦ prop26CounterexampleFun (t + τ k) x) (y · x) = 0 := by
        ext t
        simp only [weightedPhiDiff_apply, Pi.zero_apply, id_eq, one_mul,
          prop26CounterexampleFun_apply, coe_nnNorm, NNReal.coe_zero, norm_eq_zero, sub_eq_zero]
        exact hzero k t
      rw [heq]; exact (supContinuousPseudometric univ K).zero_mem
    have hsup : supPseudonormOn (supContinuousPseudometric univ K) univ
        (fun x ↦ weightedPhiDiff id (fun _ ↦ (1 : ℝ≥0))
          (fun t ↦ prop26CounterexampleFun (t + τ k) x) (y · x)) hmem ≤ ENNReal.ofReal 0 := by
      rw [supPseudonormOn_le_ofReal_iff le_rfl]; intro x hx
      rw [pseudonorm_supBoundedPseudometric_le_iff (hmem x hx) le_rfl]; intro t
      simp only [weightedPhiDiff_apply, id_eq, one_mul, coe_nnNorm,
        prop26CounterexampleFun_apply, hzero k t]
      dsimp only [y]
      simp only [sub_self, norm_zero, le_rfl]
    rw [ENNReal.ofReal_zero] at hsup
    exact le_antisymm hsup zero_le

/-- Applying the sharp per-index repair
`MetricalProps.bebutovUniformlyRecurrentType1PerK_of_bebutovPerK` shows that
`prop26CounterexampleFun` IS type-`1` Bebutov uniformly recurrent in the per-index sense. -/
theorem prop26Counterexample_isBebutovUniformlyRecurrentType1PerK :
    IsBebutovUniformlyRecurrentType1PerK univ univ id (fun _ _ _ ↦ 1) ({univ} : Set (Set PUnit))
      (Set.univ : Set (ℝ × ℝ)) (fun K _ ↦ supContinuousPseudometric univ K)
      prop26CounterexampleFun := by
  refine bebutovUniformlyRecurrentType1PerK_of_bebutovPerK ⟨0, trivial⟩ ?_
    prop26Counterexample_restriction_mono ?_
  · intro B hB K hK τ _
    refine ⟨fun t x ↦ prop26CounterexampleFun (t + τ) x,
      fun _ _ _ _ ↦ mem_relImage_iff.mpr trivial, fun x _ ↦ ?_⟩
    have heq : weightedPhiDiff id (fun _ : ↥(K ∩ univ) ↦ (1 : ℝ≥0))
        (fun t ↦ prop26CounterexampleFun (t + τ) x)
        (fun t ↦ prop26CounterexampleFun (t + τ) x) = 0 := by
      ext t
      simp only [weightedPhiDiff_apply, Pi.zero_apply, id_eq, sub_self, nnNorm_zero, mul_zero]
    rw [heq]; exact (supContinuousPseudometric univ K).zero_mem
  · rw [isBebutovUniformlyRecurrentPerK_iff]; intro B hB K hK
    rcases (isBebutovUniformlyRecurrent_iff.mp
      prop26Counterexample_isBebutovUniformlyRecurrent) B hB K hK with ⟨τ, hτ, hnorm, y, hconv⟩
    exact ⟨τ, hτ, hnorm, fun _ ↦ y, hconv⟩

private lemma exists_sin_extrema_in_unit_interval (N : ℕ) (hN : 1 ≤ N) (u : ℝ) :
    ∃ s₁ ∈ Icc u (u + 1), ∃ s₂ ∈ Icc u (u + 1),
      |s₁ - s₂| = 1 / (2 * (N : ℝ)) ∧
        Real.sin (2 * Real.pi * (N : ℝ) * s₁) = 1 ∧
        Real.sin (2 * Real.pi * (N : ℝ) * s₂) = -1 := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  let α : ℝ := (N : ℝ) * u
  let q : ℤ := ⌊α⌋
  let f : ℝ := α - (q : ℝ)
  have hf_lo : 0 ≤ f := sub_nonneg.mpr (Int.floor_le α)
  have hf_lt : f < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one α)
  have hsin_q : ∀ (m : ℤ) (θ : ℝ),
      Real.sin (2 * Real.pi * ((m : ℝ) + θ)) = Real.sin (2 * Real.pi * θ) := fun m θ ↦ by
    rw [mul_add, add_comm]
    simpa [mul_assoc, mul_comm, mul_left_comm] using Real.sin_add_int_mul_two_pi (2 * Real.pi * θ) m
  have hsin34 : Real.sin (2 * Real.pi * (3 / 4 : ℝ)) = -1 := by
    rw [show (2 : ℝ) * Real.pi * (3 / 4) = Real.pi / 2 + Real.pi by ring,
      Real.sin_add_pi, Real.sin_pi_div_two]
  have pick : ∃ a b : ℝ, f ≤ a ∧ a ≤ f + 1 ∧ f ≤ b ∧ b ≤ f + 1 ∧ |a - b| = 1 / 2 ∧
      Real.sin (2 * Real.pi * ((q : ℝ) + a)) = 1 ∧
      Real.sin (2 * Real.pi * ((q : ℝ) + b)) = -1 := by
    by_cases h1 : f ≤ 1 / 4
    · exact ⟨1 / 4, 3 / 4, h1, by linarith, by linarith, by linarith, by norm_num,
        by rw [hsin_q]; norm_num [show (2 : ℝ) * Real.pi * (1 / 4) = Real.pi / 2 by ring],
        by rw [hsin_q, hsin34]⟩
    · by_cases h2 : f ≤ 3 / 4
      · exact ⟨5 / 4, 3 / 4, by linarith, by linarith, h2, by linarith, by norm_num,
          by rw [show (q : ℝ) + 5 / 4 = ((q + 1 : ℤ) : ℝ) + 1 / 4 by push_cast; ring, hsin_q]
             norm_num [show (2 : ℝ) * Real.pi * (1 / 4) = Real.pi / 2 by ring],
          by rw [hsin_q, hsin34]⟩
      · exact ⟨5 / 4, 7 / 4, by linarith, by linarith, by linarith, by linarith, by norm_num,
          by rw [show (q : ℝ) + 5 / 4 = ((q + 1 : ℤ) : ℝ) + 1 / 4 by push_cast; ring, hsin_q]
             norm_num [show (2 : ℝ) * Real.pi * (1 / 4) = Real.pi / 2 by ring],
          by rw [show (q : ℝ) + 7 / 4 = ((q + 1 : ℤ) : ℝ) + 3 / 4 by push_cast; ring, hsin_q,
               hsin34]⟩
  rcases pick with ⟨a, b, ha1, ha2, hb1, hb2, hab, hsin1, hsin2⟩
  refine ⟨((q : ℝ) + a) / N, ⟨(le_div_iff₀ hNpos).mpr ?_, (div_le_iff₀ hNpos).mpr ?_⟩,
    ((q : ℝ) + b) / N, ⟨(le_div_iff₀ hNpos).mpr ?_, (div_le_iff₀ hNpos).mpr ?_⟩, ?_, ?_, ?_⟩
  · dsimp [f, α] at ha1; linarith
  · dsimp [f, α] at ha2; nlinarith
  · dsimp [f, α] at hb1; linarith
  · dsimp [f, α] at hb2; nlinarith
  · rw [show ((q : ℝ) + a) / N - ((q : ℝ) + b) / N = (a - b) / N by ring,
      abs_div, abs_of_pos hNpos, hab]; ring
  · simpa [mul_assoc, mul_div_cancel₀ _ hNpos.ne'] using hsin1
  · simpa [mul_assoc, mul_div_cancel₀ _ hNpos.ne'] using hsin2

private lemma exists_core_extrema {m : ℕ} {σ : ℝ}
    (h1 : (blockStart m : ℝ) ≤ σ) (h2 : σ ≤ (blockEnd m : ℝ)) :
    ∃ s₁ ∈ Icc (σ - 2) (σ + 2), ∃ s₂ ∈ Icc (σ - 2) (σ + 2),
      |s₁ - s₂| = 1 / (2 * (blockN m : ℝ)) ∧ prop26Real s₁ = 1 ∧ prop26Real s₂ = -1 := by
  have hN : 1 ≤ blockN m := blockN_pos m
  have hNr : (1 : ℝ) ≤ (blockN m : ℝ) := by exact_mod_cast hN
  let c : ℝ := (blockCenter m : ℝ)
  let N : ℝ := (blockN m : ℝ)
  have hc_lo : (blockStart m : ℝ) ≤ c - N := by linarith [blockStart_add_one_eq m]
  have hc_hi : c + N ≤ (blockEnd m : ℝ) := by linarith [blockCenter_add_N_add_one_eq m]
  have hsub_core : ∃ u : ℝ, Icc u (u + 1) ⊆ Icc (c - N) (c + N) ∧
      Icc u (u + 1) ⊆ Icc (σ - 2) (σ + 2) := by
    by_cases hleft : σ ≤ c - N + 1
    · exact ⟨c - N, fun t ht ↦ ⟨ht.1, by linarith [ht.2]⟩,
        fun t ht ↦ ⟨by linarith [blockStart_add_one_eq m, ht.1, h1],
          by linarith [blockStart_add_one_eq m, ht.2, h1]⟩⟩
    · by_cases hmid : σ ≤ c + N
      · exact ⟨σ - 1, fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩,
          fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
      · exact ⟨c + N - 1, fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩,
          fun t ht ↦ ⟨by linarith [blockCenter_add_N_add_one_eq m, ht.1, h2],
            by linarith [ht.2]⟩⟩
  rcases hsub_core with ⟨u, hu_core, hu_win⟩
  rcases exists_sin_extrema_in_unit_interval (blockN m) hN (u - c) with
    ⟨x₁, hx₁, x₂, hx₂, hdist, hsin₁, hsin₂⟩
  have hm₁ : c + x₁ ∈ Icc u (u + 1) := ⟨by linarith [hx₁.1], by linarith [hx₁.2]⟩
  have hm₂ : c + x₂ ∈ Icc u (u + 1) := ⟨by linarith [hx₂.1], by linarith [hx₂.2]⟩
  have hc₁ := hu_core hm₁
  have hc₂ := hu_core hm₂
  refine ⟨c + x₁, hu_win hm₁, c + x₂, hu_win hm₂,
    by simpa [show c + x₁ - (c + x₂) = x₁ - x₂ by ring] using hdist, ?_, ?_⟩
  · rw [prop26Real_eq_blockPiece (hc_lo.trans hc₁.1) (hc₁.2.trans hc_hi), blockPiece,
      pieceLocal_core (abs_le.mpr ⟨by linarith [hc₁.1], by linarith [hc₁.2]⟩)]
    dsimp [c]; rw [add_sub_cancel_left]; exact hsin₁
  · rw [prop26Real_eq_blockPiece (hc_lo.trans hc₂.1) (hc₂.2.trans hc_hi), blockPiece,
      pieceLocal_core (abs_le.mpr ⟨by linarith [hc₂.1], by linarith [hc₂.2]⟩)]
    dsimp [c]; rw [add_sub_cancel_left]; exact hsin₂

/-- Under the literal `k`-independent witness quantifier of Definition 2.5(ii),
`prop26CounterexampleFun` is NOT type-`1` Bebutov uniformly recurrent, refuting Proposition 2.6
(`main.tex:321-328`) for multivalued `ρ = Set.univ`. -/
theorem prop26Counterexample_not_type1 :
    ¬ IsBebutovUniformlyRecurrentType1 univ univ id (fun _ _ _ ↦ 1)
      ({univ} : Set (Set PUnit)) (Set.univ : Set (ℝ × ℝ))
      (fun K _ ↦ supContinuousPseudometric univ K) prop26CounterexampleFun := by
  classical
  rw [isBebutovUniformlyRecurrentType1_iff]; rintro h
  rcases h univ rfl with ⟨τ, _, hτ_norm, hK⟩
  choose m hm_lo hm_hi using fun j : ℕ ↦ exists_mem_block (abs_nonneg (τ j 0))
  have hm_tendsto : Tendsto m atTop atTop := by
    rw [tendsto_atTop_atTop]; intro M
    rcases eventually_atTop.mp (hτ_norm.eventually_gt_atTop (blockEnd M : ℝ)) with ⟨j₀, hj₀⟩
    refine ⟨j₀, fun j hj ↦ ?_⟩; by_contra! hlt
    have hle' : (blockEnd (m j) : ℝ) ≤ (blockEnd M : ℝ) := by
      exact_mod_cast (blockEnd_le_blockStart_of_lt hlt).trans
        (blockStart_strictMono.monotone (Nat.le_succ M))
    have hnorm := hj₀ j hj; rw [euclid_fin_one_norm] at hnorm; linarith [hm_hi j]
  have heven_shift : ∀ j (t : ℝ), prop26Real (t + τ j 0) =
      prop26Real (|τ j 0| + (if 0 ≤ τ j 0 then 1 else -1) * t) := fun j t ↦ by
    split_ifs with h0
    · rw [abs_of_nonneg h0, one_mul, add_comm]
    · rw [abs_of_neg (not_le.mp h0), ← prop26Real_neg]; congr 1; ring
  have hunif_on_ball : ∀ R : ℝ, 0 ≤ R →
      ∃ y : EuclideanSpace ℝ (Fin 1) → ℝ, ContinuousOn y (closedBall 0 R) ∧
        ∀ ε : ℝ, 0 < ε → ∃ j₀ : ℕ,
          ∀ j ≥ j₀, ∀ t ∈ closedBall (0 : EuclideanSpace ℝ (Fin 1)) R,
            |prop26Real ((t + τ j) 0) - y t| ≤ ε := fun R hR ↦ by
    let K : Set (EuclideanSpace ℝ (Fin 1)) := closedBall 0 R
    have hcK : IsCompactInter univ K :=
      isCompactInter_univ_iff.mpr ⟨isCompact_closedBall 0 R, ⟨0, mem_closedBall_self hR⟩⟩
    rcases hK K hcK with ⟨yK, hconv⟩
    rcases bebutovConvergesOn_iff.mp hconv with ⟨_, hmem, htend⟩
    let x₀ : PUnit := PUnit.unit
    have hunif : TendstoUniformlyOn (fun j t ↦ prop26CounterexampleFun (t + τ j) x₀)
        (fun t ↦ yK t x₀) atTop K := by
      rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
      rcases (tendsto_supPseudonormOn_zero_iff.mp htend) (ε / 2) (half_pos hε) with ⟨j₀, hj₀⟩
      filter_upwards [Ici_mem_atTop j₀] with j hj t htK
      have hle := (pseudonorm_supBoundedPseudometric_le_iff (hmem j x₀ trivial)
        (half_pos hε).le).mp (hj₀ j hj x₀ trivial).le ⟨t, htK, trivial⟩
      rw [dist_comm, Real.dist_eq]
      have hle' : |prop26CounterexampleFun (t + τ j) x₀ - yK t x₀| ≤ ε / 2 := by simpa using hle
      exact hle'.trans_lt (half_lt_self hε)
    have hcontOn : ContinuousOn (fun t ↦ yK t x₀) K :=
      hunif.continuousOn ((Eventually.of_forall fun j ↦
        ((continuous_prop26Real.comp (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0)).comp
          (continuous_id.add continuous_const)).continuousOn).frequently)
    refine ⟨fun t ↦ yK t x₀, hcontOn, fun ε hε ↦ ?_⟩
    rcases (tendsto_supPseudonormOn_zero_iff.mp htend) ε hε with ⟨j₀, hj₀⟩
    refine ⟨j₀, fun j hj t htK ↦ ?_⟩
    have hle := (pseudonorm_supBoundedPseudometric_le_iff (hmem j x₀ trivial) hε.le).mp
      (hj₀ j hj x₀ trivial).le ⟨t, htK, trivial⟩
    simpa [prop26CounterexampleFun] using hle
  by_cases hbdd : ∃ N₀ : ℕ, ∀ j : ℕ, blockN (m j) ≤ N₀
  · rcases hbdd with ⟨N₀, hN₀⟩
    let R : ℝ := 2 * (N₀ : ℝ) + 3
    rcases hunif_on_ball R (by positivity) with ⟨y, hy_cont, hy_unif⟩
    rcases (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 1)) R).exists_bound_of_continuousOn
      hy_cont with ⟨M, hM⟩
    rcases hy_unif 1 zero_lt_one with ⟨j₁, hj₁⟩
    let K₀ : ℕ := ⌈max M 0⌉₊ + 2
    let P₀ : ℕ := (Finset.Iic N₀ ×ˢ Finset.Iic K₀).sup (fun p ↦ Nat.pair p.1 p.2)
    rcases eventually_atTop.mp (hm_tendsto.eventually_gt_atTop P₀) with ⟨j₂, hj₂⟩
    let j : ℕ := max j₁ j₂
    have hk_gt : K₀ ≤ blockK (m j) := by
      by_contra! hkle
      have hmemP : ((Nat.unpair (m j)).1, (Nat.unpair (m j)).2) ∈
          Finset.Iic N₀ ×ˢ Finset.Iic K₀ := Finset.mem_product.mpr
        ⟨Finset.mem_Iic.mpr (by have := hN₀ j; simp only [blockN] at this; omega),
         Finset.mem_Iic.mpr (by simp only [blockK] at hkle; omega)⟩
      have hm_le : m j ≤ P₀ :=
        (Nat.pair_unpair (m j)).symm ▸
          Finset.le_sup (f := fun p : ℕ × ℕ ↦ Nat.pair p.1 p.2) hmemP
      have := hj₂ j (le_max_right _ _)
      omega
    let kR : ℝ := (blockK (m j) : ℝ)
    have hk_pos : 0 < kR := Nat.cast_pos.mpr (blockK_pos (m j))
    let sPeak : ℝ := (blockCenter (m j) : ℝ) + (blockN (m j) : ℝ) + 1 / (4 * kR)
    have hval_peak : prop26Real sPeak = kR := by
      have hk1 : (1 : ℝ) ≤ kR := Nat.one_le_cast.mpr (blockK_pos (m j))
      have hfrac : 1 / (4 * kR) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      have hpos4 : (0 : ℝ) < 1 / (4 * kR) := by positivity
      have hs_start : (blockStart (m j) : ℝ) ≤ sPeak := by
        have hN1 : (1 : ℝ) ≤ (blockN (m j) : ℝ) := by exact_mod_cast blockN_pos (m j)
        dsimp [sPeak]; linarith [blockStart_add_one_eq (m j)]
      have hs_hi : sPeak ≤ (blockEnd (m j) : ℝ) := by
        dsimp [sPeak]; linarith [blockCenter_add_N_add_one_eq (m j)]
      rw [prop26Real_eq_blockPiece hs_start hs_hi, blockPiece,
        pieceLocal_rightCollar (by dsimp [sPeak]; linarith) (by dsimp [sPeak]; linarith)]
      have hsub : sPeak - (blockCenter (m j) : ℝ) - (blockN (m j) : ℝ) = 1 / (4 * kR) := by
        dsimp [sPeak]; ring
      rw [hsub, show 2 * Real.pi * kR * (1 / (4 * kR)) = Real.pi / 2 by
        field_simp [hk_pos.ne']; ring, Real.sin_pi_div_two, mul_one]
    let εs : ℝ := if 0 ≤ τ j 0 then 1 else -1
    have hεs_sq : εs * εs = 1 := by dsimp [εs]; split_ifs <;> norm_num
    have hεs_abs : |εs| = 1 := by dsimp [εs]; split_ifs <;> norm_num
    let t₀ : EuclideanSpace ℝ (Fin 1) :=
      (εs * (sPeak - |τ j 0|)) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
    have ht₀_mem : t₀ ∈ closedBall (0 : EuclideanSpace ℝ (Fin 1)) R := by
      rw [mem_closedBall_zero_iff, euclidOne_norm_eq, abs_mul, hεs_abs, one_mul, abs_le]
      have hlen_r : (blockEnd (m j) : ℝ) =
          (blockStart (m j) : ℝ) + 2 * ((blockN (m j) : ℝ) + 1) := by
        exact_mod_cast show blockEnd (m j) = blockStart (m j) + 2 * (blockN (m j) + 1) from rfl
      have hNj_r : (blockN (m j) : ℝ) ≤ (N₀ : ℝ) := Nat.cast_le.mpr (hN₀ j)
      have hpos4 : (0 : ℝ) < 1 / (4 * kR) := by positivity
      have hs_start : (blockStart (m j) : ℝ) ≤ sPeak := by
        have hN1 : (1 : ℝ) ≤ (blockN (m j) : ℝ) := by exact_mod_cast blockN_pos (m j)
        dsimp [sPeak]; linarith [blockStart_add_one_eq (m j)]
      have hs_hi : sPeak ≤ (blockEnd (m j) : ℝ) := by
        have hk1 : (1 : ℝ) ≤ kR := Nat.one_le_cast.mpr (blockK_pos (m j))
        have hfrac : 1 / (4 * kR) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
        dsimp [sPeak]; linarith [blockCenter_add_N_add_one_eq (m j)]
      exact ⟨by linarith [hm_hi j], by linarith [hm_lo j]⟩
    have hbound_val : prop26Real ((t₀ + τ j) 0) ≤ M + 1 := by
      have hy_b : |y t₀| ≤ M := by simpa [Real.norm_eq_abs] using hM t₀ ht₀_mem
      have hdiff := hj₁ j (le_max_left _ _) t₀ ht₀_mem
      linarith [(abs_le.mp hdiff).2, (abs_le.mp hy_b).2]
    have heq_peak : prop26Real ((t₀ + τ j) 0) = kR := by
      rw [PiLp.add_apply, euclidOne_apply_zero, heven_shift j]
      have harg : |τ j 0| + εs * (εs * (sPeak - |τ j 0|)) = sPeak := by
        rw [← mul_assoc, hεs_sq, one_mul]; ring
      dsimp [εs] at harg ⊢; rw [harg, hval_peak]
    have hk_gt_M : M + 1 < kR := by
      have hk_r : ((K₀ : ℕ) : ℝ) ≤ kR := Nat.cast_le.mpr hk_gt
      have hK₀ : ((⌈max M 0⌉₊ : ℝ) + 2) = (K₀ : ℝ) := by simp [K₀]
      linarith [le_max_left M 0, Nat.le_ceil (max M 0)]
    linarith
  · push Not at hbdd
    rcases hunif_on_ball 2 zero_le_two with ⟨y, hy_cont, hy_unif⟩
    have hy_uc : UniformContinuousOn y (closedBall 0 2) :=
      (isCompact_closedBall 0 2).uniformContinuousOn_of_continuous hy_cont
    rcases Metric.uniformContinuousOn_iff.mp hy_uc (1 / 2) (by norm_num) with ⟨δ, hδ_pos, huc⟩
    rcases hy_unif (1 / 2) (by norm_num) with ⟨j₀, hj₀⟩
    rcases hbdd (max (⌈1 / δ⌉₊ + 1) ((Finset.range j₀).sup (fun i ↦ blockN (m i)) + 1)) with
      ⟨j, hjN⟩
    have hj_ge : j₀ ≤ j := by
      by_contra! hlt
      have hle : blockN (m j) ≤ (Finset.range j₀).sup (fun i ↦ blockN (m i)) :=
        Finset.le_sup (f := fun i ↦ blockN (m i)) (Finset.mem_range.mpr hlt)
      omega
    rcases exists_core_extrema (hm_lo j) (hm_hi j) with
      ⟨s₁, hs₁, s₂, hs₂, hdist, hval₁, hval₂⟩
    let εs : ℝ := if 0 ≤ τ j 0 then 1 else -1
    have hεs_sq : εs * εs = 1 := by dsimp [εs]; split_ifs <;> norm_num
    have hεs_abs : |εs| = 1 := by dsimp [εs]; split_ifs <;> norm_num
    let t₁ : EuclideanSpace ℝ (Fin 1) :=
      (εs * (s₁ - |τ j 0|)) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
    let t₂ : EuclideanSpace ℝ (Fin 1) :=
      (εs * (s₂ - |τ j 0|)) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
    have ht₁_mem : t₁ ∈ closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2 := by
      rw [mem_closedBall_zero_iff, euclidOne_norm_eq, abs_mul, hεs_abs, one_mul, abs_le]
      exact ⟨by linarith [hs₁.1], by linarith [hs₁.2]⟩
    have ht₂_mem : t₂ ∈ closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2 := by
      rw [mem_closedBall_zero_iff, euclidOne_norm_eq, abs_mul, hεs_abs, one_mul, abs_le]
      exact ⟨by linarith [hs₂.1], by linarith [hs₂.2]⟩
    have hdist_t : dist t₁ t₂ < δ := by
      rw [dist_eq_norm, show t₁ - t₂ =
          (εs * (s₁ - s₂)) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) by
        dsimp [t₁, t₂]; rw [← sub_smul]; congr 1; ring]
      rw [euclidOne_norm_eq, abs_mul, hεs_abs, one_mul, hdist]
      have hN_gt : ⌈1 / δ⌉₊ + 1 < blockN (m j) := lt_of_le_of_lt (le_max_left _ _) hjN
      have hN_pos : (0 : ℝ) < (blockN (m j) : ℝ) := Nat.cast_pos.mpr (blockN_pos (m j))
      have h1_lt : 1 / δ < (blockN (m j) : ℝ) :=
        (Nat.le_ceil (1 / δ)).trans_lt (Nat.cast_lt.mpr (Nat.lt_of_succ_lt hN_gt))
      have hδ_inv : 1 / (blockN (m j) : ℝ) < δ :=
        (div_lt_iff₀ hN_pos).mpr (by rw [mul_comm]; exact (div_lt_iff₀ hδ_pos).mp h1_lt)
      have hhalf : 1 / (2 * (blockN (m j) : ℝ)) ≤ 1 / (blockN (m j) : ℝ) :=
        one_div_le_one_div_of_le hN_pos (by linarith)
      exact hhalf.trans_lt hδ_inv
    have hy_close : |y t₁ - y t₂| < 1 / 2 := by
      simpa [Real.dist_eq] using huc t₁ ht₁_mem t₂ ht₂_mem hdist_t
    have hF₁ : prop26Real ((t₁ + τ j) 0) = 1 := by
      rw [PiLp.add_apply, euclidOne_apply_zero, heven_shift j]
      have harg : |τ j 0| + εs * (εs * (s₁ - |τ j 0|)) = s₁ := by
        rw [← mul_assoc, hεs_sq, one_mul]; ring
      dsimp [εs] at harg ⊢; rw [harg, hval₁]
    have hF₂ : prop26Real ((t₂ + τ j) 0) = -1 := by
      rw [PiLp.add_apply, euclidOne_apply_zero, heven_shift j]
      have harg : |τ j 0| + εs * (εs * (s₂ - |τ j 0|)) = s₂ := by
        rw [← mul_assoc, hεs_sq, one_mul]; ring
      dsimp [εs] at harg ⊢; rw [harg, hval₂]
    have hd₁ := hj₀ j hj_ge t₁ ht₁_mem
    have hd₂ := hj₀ j hj_ge t₂ ht₂_mem
    rw [hF₁] at hd₁; rw [hF₂] at hd₂
    linarith [(abs_lt.mp hy_close).1, (abs_lt.mp hy_close).2,
      (abs_le.mp hd₁).1, (abs_le.mp hd₁).2, (abs_le.mp hd₂).1, (abs_le.mp hd₂).2]

end Erratum1Prop26

/-! ### 2. Erratum 2: Example 2.12 (`main.tex:535-538`) -/

section Erratum2Example212

/-- Complex half-period exponential `t ↦ exp(i π t / φ(1))` used to refute `main.tex:538`. -/
noncomputable def expHalfPeriod (t : ℝ) : ℂ :=
  Complex.exp (Complex.I * (Real.pi * t / aitDadsVarphi 1 : ℝ))

/-- Definitional equality for `expHalfPeriod`. -/
theorem expHalfPeriod_def :
    expHalfPeriod = fun t : ℝ ↦ Complex.exp (Complex.I * (Real.pi * t / aitDadsVarphi 1 : ℝ)) := by
  rfl

/-- Pointwise evaluation formula for `expHalfPeriod`. -/
@[simp] theorem expHalfPeriod_apply (t : ℝ) :
    expHalfPeriod t = Complex.exp (Complex.I * (Real.pi * t / aitDadsVarphi 1 : ℝ)) := by rfl

/-- `expHalfPeriod 0 = 1`. -/
theorem expHalfPeriod_zero : expHalfPeriod 0 = 1 := by simp [expHalfPeriod_apply]

/-- `expHalfPeriod` is continuous on `ℝ`. -/
theorem continuous_expHalfPeriod : Continuous expHalfPeriod := by
  rw [expHalfPeriod_def]; fun_prop

/-- `expHalfPeriod` is `(aitDadsVarphi 1, -1)`-periodic on `ℝ`. -/
theorem expHalfPeriod_period (t : ℝ) :
    expHalfPeriod (t + aitDadsVarphi 1) = (-1 : ℂ) * expHalfPeriod t := by
  have hne : aitDadsVarphi 1 ≠ 0 := aitDadsVarphi_one_pos.ne'
  have harg : Real.pi * (t + aitDadsVarphi 1) / aitDadsVarphi 1 =
      Real.pi * t / aitDadsVarphi 1 + Real.pi := by field_simp [hne]
  rw [expHalfPeriod_apply, expHalfPeriod_apply, harg, Complex.ofReal_add, mul_add, Complex.exp_add,
    mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I]
  ring

/-- `t ↦ expHalfPeriod (aitDadsVarphi (t 0))` is uniformly Poisson `(-1)`-stable on `ℝ^1`. -/
theorem expHalfPeriod_comp_aitDadsVarphi_isUniformlyPoissonCStable :
    IsUniformlyPoissonCStable univ (-1)
      (fun t : EuclideanSpace ℝ (Fin 1) ↦ expHalfPeriod (aitDadsVarphi (t 0))) :=
  (comp_aitDadsVarphi_isUniformlyPoissonCStable continuous_expHalfPeriod expHalfPeriod_period).2

/-- Refutation of `main.tex:538`: `(expHalfPeriod ∘ aitDadsVarphi)(0 + 2 ^ (l + 1))` converges to
`-1`, not to `expHalfPeriod (aitDadsVarphi 0) = 1`. -/
theorem expHalfPeriod_comp_aitDadsVarphi_not_tendsto_self :
    ¬ Tendsto (fun l : ℕ ↦ expHalfPeriod (aitDadsVarphi (0 + (2 : ℝ) ^ (l + 1))))
        atTop (𝓝 (expHalfPeriod (aitDadsVarphi 0))) := by
  have hunif := (comp_aitDadsVarphi_isUniformlyPoissonCStable
    continuous_expHalfPeriod expHalfPeriod_period).1 {(0 : ℝ)} isCompact_singleton
  have hlim : Tendsto (fun l : ℕ ↦ expHalfPeriod (aitDadsVarphi (0 + (2 : ℝ) ^ (l + 1))))
      atTop (𝓝 ((-1 : ℂ) * expHalfPeriod (aitDadsVarphi 0))) :=
    hunif.tendsto_at (mem_singleton 0)
  intro hself
  have heq := tendsto_nhds_unique hlim hself
  rw [aitDadsVarphi_zero, expHalfPeriod_zero, mul_one] at heq
  norm_num at heq

end Erratum2Example212

/-! ### 3. Erratum 3: Example 2.16 (`main.tex:607-611`) -/

section Erratum3Example216

/-- The integer lattice `ℤ^n ⊆ EuclideanSpace ℝ (Fin n)`. -/
def intLatticeSet (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) := {m | ∀ j, ∃ z : ℤ, m j = z}

/-- Definitional equality for `intLatticeSet`. -/
theorem intLatticeSet_def (n : ℕ) :
    intLatticeSet n = {m : EuclideanSpace ℝ (Fin n) | ∀ j, ∃ z : ℤ, m j = z} := by rfl

/-- Membership characterization for `intLatticeSet`. -/
@[simp] theorem mem_intLatticeSet_iff {n : ℕ} {m : EuclideanSpace ℝ (Fin n)} :
    m ∈ intLatticeSet n ↔ ∀ j, ∃ z : ℤ, m j = z := by rfl

/-- `ℤ^n - ℤ^n + ℤ^n - ℤ^n = ℤ^n` in `ℝ^n`. -/
theorem intLatticeSet_sub_add_sub_eq (n : ℕ) :
    intLatticeSet n - intLatticeSet n + intLatticeSet n - intLatticeSet n = intLatticeSet n := by
  ext τ; constructor
  · intro hτ j
    rcases Set.mem_sub.mp hτ with ⟨v, hv, a₄, ha₄, rfl⟩
    rcases Set.mem_add.mp hv with ⟨w, hw, a₃, ha₃, rfl⟩
    rcases Set.mem_sub.mp hw with ⟨a₁, ha₁, a₂, ha₂, rfl⟩
    rcases ha₁ j with ⟨z₁, hz₁⟩; rcases ha₂ j with ⟨z₂, hz₂⟩
    rcases ha₃ j with ⟨z₃, hz₃⟩; rcases ha₄ j with ⟨z₄, hz₄⟩
    exact ⟨z₁ - z₂ + z₃ - z₄, by simp [hz₁, hz₂, hz₃, hz₄]⟩
  · intro hτ
    have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ intLatticeSet n := fun _ ↦ ⟨0, by simp⟩
    simpa using Set.sub_mem_sub (Set.add_mem_add (Set.sub_mem_sub hτ h0) h0) h0

/-- `ℤ^n` is relatively dense in `EuclideanSpace ℝ (Fin n)`. -/
theorem isRelativelyDenseEuclid_intLatticeSet (n : ℕ) :
    AlmostPeriodic.IsRelativelyDenseEuclid (intLatticeSet n) := by
  rw [intLatticeSet_def]
  refine isRelativelyDenseEuclid_pi (E := fun _ : Fin n ↦ {t : ℝ | ∃ z : ℤ, t = z}) fun _ ↦ ?_
  simpa only [mul_one] using isRelativelyDense_zsmul zero_lt_one

/-- Elementary verification (without invoking `bogolyubov_euclidean`) that `A = ℤ^n` satisfies
Bogolyubov property `(S)` in every dimension `n` using the `k = n` coordinate frequencies
`ω_j = (2 * π) • e_j`. -/
theorem intLatticeSet_satisfies_statementS (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (η : ℝ) (Ω : Finset (EuclideanSpace ℝ (Fin n))), 0 < η ∧
      {τ : EuclideanSpace ℝ (Fin n) |
        ∀ ω ∈ Ω, ‖Complex.exp (Complex.I * (inner ℝ ω τ : ℂ)) - 1‖ < η} ⊆
        intLatticeSet n - intLatticeSet n + intLatticeSet n - intLatticeSet n +
          Metric.closedBall 0 δ := by
  let ωs : Fin n → EuclideanSpace ℝ (Fin n) :=
    fun j ↦ (2 * Real.pi) • EuclideanSpace.single j (1 : ℝ)
  let Ω : Finset (EuclideanSpace ℝ (Fin n)) := Finset.univ.image ωs
  let δ₀ : ℝ := 2 * Real.pi * δ / ((n : ℝ) + 1)
  have hδ₀ : 0 < δ₀ := div_pos (mul_pos (by positivity) hδ) (by positivity)
  rcases AlmostPeriodic.bohrNeighborhood_subset_bohrNeighborhoodModTwoPi Ω hδ₀ with ⟨η, hη, hsub⟩
  refine ⟨η, Ω, hη, fun τ hτ ↦ ?_⟩
  have hτ_mod := AlmostPeriodic.mem_bohrNeighborhoodModTwoPi_iff.mp
    (hsub (AlmostPeriodic.mem_bohrNeighborhood_iff.mpr hτ))
  have hcoord : ∀ j : Fin n, ∃ z : ℤ, |τ j - (z : ℝ)| ≤ δ / ((n : ℝ) + 1) := fun j ↦ by
    rcases hτ_mod (ωs j) (Finset.mem_image_of_mem _ (Finset.mem_univ j)) with ⟨z, hz⟩
    have hinner : inner ℝ (ωs j) τ = 2 * Real.pi * τ j := by
      simp [ωs, inner_smul_left, EuclideanSpace.inner_single_left]
    rw [hinner, ← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at hz
    refine ⟨z, (le_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)).mpr ?_⟩
    have hz' : 2 * Real.pi * (|τ j - (z : ℝ)| * ((n : ℝ) + 1)) ≤ 2 * Real.pi * δ := by
      calc
        2 * Real.pi * (|τ j - (z : ℝ)| * ((n : ℝ) + 1)) =
            (2 * Real.pi * |τ j - (z : ℝ)|) * ((n : ℝ) + 1) := by ring
        _ ≤ δ₀ * ((n : ℝ) + 1) := mul_le_mul_of_nonneg_right hz (by positivity)
        _ = 2 * Real.pi * δ := by dsimp [δ₀]; field_simp
    exact le_of_mul_le_mul_left hz' (by positivity)
  choose z hz using hcoord
  let m : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun j ↦ (z j : ℝ)
  let u : EuclideanSpace ℝ (Fin n) := τ - m
  have hu_mem : u ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) δ := by
    rw [mem_closedBall_zero_iff]
    have hsum : ‖u‖ ≤ ∑ j : Fin n, ‖u j‖ := by
      conv_lhs => rw [show u = ∑ j : Fin n, u j • EuclideanSpace.single j (1 : ℝ) by
        ext i; simp [Pi.single_apply]]
      refine (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      rw [norm_smul, (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin n)).1 j, mul_one]
    calc
      ‖u‖ ≤ ∑ j : Fin n, ‖u j‖ := hsum
      _ ≤ ∑ _ : Fin n, δ / ((n : ℝ) + 1) := Finset.sum_le_sum fun j _ ↦ by
          simpa [u, m, Real.norm_eq_abs] using hz j
      _ ≤ δ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            mul_div_assoc', div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
          nlinarith
  have hm4 : m ∈ intLatticeSet n - intLatticeSet n + intLatticeSet n - intLatticeSet n := by
    rw [intLatticeSet_sub_add_sub_eq]; exact fun j ↦ ⟨z j, rfl⟩
  exact (show τ = m + u by simp [u]) ▸ Set.add_mem_add hm4 hu_mem

/-- Derivation of Property `(S)` on `ℤ^n` from `bogolyubovStatementS_holds`. -/
theorem intLatticeSet_satisfies_statementS_of_bogolyubov (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (η : ℝ) (Ω : Finset (EuclideanSpace ℝ (Fin n))), 0 < η ∧
      {τ : EuclideanSpace ℝ (Fin n) |
        ∀ ω ∈ Ω, ‖Complex.exp (Complex.I * (inner ℝ ω τ : ℂ)) - 1‖ < η} ⊆
        intLatticeSet n - intLatticeSet n + intLatticeSet n - intLatticeSet n +
          Metric.closedBall 0 δ :=
  (bogolyubovStatementS_iff.mp (bogolyubovStatementS_holds n))
    (intLatticeSet n) (isRelativelyDenseEuclid_intLatticeSet n) δ hδ

/-- Direct refutation of the claim at `main.tex:607` that `BogolyubovStatementS n` fails for
`n ≥ 2`. -/
theorem not_neg_bogolyubovStatementS (n : ℕ) : ¬ ¬ BogolyubovStatementS n :=
  not_not.mpr (bogolyubovStatementS_holds n)

/-- Isolation of the error in Example 2.16 (`main.tex:609-611`): for `n ≥ 2` and `δ < 1 / 4`,
the single-frequency (`k = 1`) restriction of Property `(S)` fails for `A = ℤ^n`, even though
`k = n` coordinate frequencies suffice (`intLatticeSet_satisfies_statementS`). -/
theorem not_single_frequency_intLatticeSet {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ : δ < 1 / 4) :
    ¬ ∃ (η : ℝ) (ω : EuclideanSpace ℝ (Fin n)), 0 < η ∧
      {τ : EuclideanSpace ℝ (Fin n) |
        ‖Complex.exp (Complex.I * (inner ℝ ω τ : ℂ)) - 1‖ < η} ⊆
        intLatticeSet n - intLatticeSet n + intLatticeSet n - intLatticeSet n +
          Metric.closedBall 0 δ := by
  rintro ⟨η, ω, hη, hsub⟩
  rw [intLatticeSet_sub_add_sub_eq, intLatticeSet_def] at hsub
  exact no_single_frequency_bohr_subset_intLattice_nhd hn hδ ω hη hsub

end Erratum3Example216

/-! ### 4. Erratum 4: 2D Wave Equation Poisson Formula (`main.tex:841-845`) -/

section Erratum4Wave2D

/-- On arbitrary initial data `g, h` and wave speed `d`, the literal 2D Poisson formula printed at
`main.tex:842-843` evaluates at `t = 0` to `2 * Real.pi * d * g x` instead of `g x`. -/
theorem wavePoisson2D_time_zero (d : ℝ) (g h : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    wavePoisson2D d g h 0 x = 2 * Real.pi * d * g x := by
  rw [wavePoisson2D_eq_two_pi_mul_normalized, wavePoisson2DNormalized_time_zero]

/-- On constant initial data `g = fun _ ↦ 1`, `h = fun _ ↦ 0` with `d = 1`, the literal 2D
Poisson formula at `t = 0` evaluates to `2 * Real.pi` (`≠ g x = 1`). -/
theorem wavePoisson2D_const_zero (x : EuclideanSpace ℝ (Fin 2)) :
    wavePoisson2D 1 (fun _ ↦ (1 : ℝ)) (fun _ ↦ (0 : ℝ)) 0 x = 2 * Real.pi := by
  rw [wavePoisson2D_time_zero]; ring

/-- Refutation of `main.tex:842-845`: `wavePoisson2D 1 (fun _ ↦ 1) (fun _ ↦ 0) 0 x > 1`, hence
`≠ 1 = g x`. -/
theorem wavePoisson2D_const_zero_ne (x : EuclideanSpace ℝ (Fin 2)) :
    1 < wavePoisson2D 1 (fun _ ↦ (1 : ℝ)) (fun _ ↦ (0 : ℝ)) 0 x ∧
      wavePoisson2D 1 (fun _ ↦ (1 : ℝ)) (fun _ ↦ (0 : ℝ)) 0 x ≠ (1 : ℝ) := by
  rw [wavePoisson2D_const_zero]
  have hgt : (1 : ℝ) < 2 * Real.pi := by linarith [Real.two_le_pi]
  exact ⟨hgt, hgt.ne'⟩

/-- Sharp repair of `main.tex:842-843`: dividing by `2 * Real.pi * d` yields
`wavePoisson2DNormalized d (fun _ ↦ 1) (fun _ ↦ 0) 0 x = 1`. -/
theorem wavePoisson2DNormalized_const_zero (d : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    wavePoisson2DNormalized d (fun _ ↦ (1 : ℝ)) (fun _ ↦ (0 : ℝ)) 0 x = (1 : ℝ) :=
  wavePoisson2DNormalized_time_zero d (fun _ ↦ (1 : ℝ)) (fun _ ↦ (0 : ℝ)) x

end Erratum4Wave2D

/-! ### 5. Erratum 5: Proposition 2.11 (`main.tex:435-489`) -/

section Erratum5Prop211

/-- Refutation of literal condition `(e)` in Proposition 2.11 (`main.tex:447-451`) on `ℝ^{n+1}`
with `P_K = C(K)`, `𝔽_K = 1`, `φ = id`, and `K = closedBall 0 1`, even when restricted to
continuous functions `H`. -/
theorem prop211_cond_e_false_continuous (n : ℕ) :
    let K : Set (EuclideanSpace ℝ (Fin (n + 1))) := Metric.closedBall 0 1
    ¬ ∃ hKc : ℝ, 0 < hKc ∧ ∀ (x : PUnit),
      ∀ τ ∈ lambdaShift (univ : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      ∀ H : EuclideanSpace ℝ (Fin (n + 1)) → PUnit → ℝ, Continuous (fun t ↦ H t x) →
        ∀ hm : weightedPhiDiff id (fun _ : ↥(K ∩ univ) ↦ (1 : ℝ≥0)) (H · x) 0 ∈
            (supContinuousPseudometric univ K).carrier,
          ∃ hmτ : weightedPhiDiff id (fun _ : ↥(K ∩ univ) ↦ (1 : ℝ≥0))
              (fun t ↦ H (t + τ) x) 0 ∈ (supContinuousPseudometric univ K).carrier,
            pseudonorm (supContinuousPseudometric univ K)
                (weightedPhiDiff id (fun _ : ↥(K ∩ univ) ↦ (1 : ℝ≥0))
                  (fun t ↦ H (t + τ) x) 0) hmτ ≤
              hKc * pseudonorm (supContinuousPseudometric univ K)
                (weightedPhiDiff id (fun _ : ↥(K ∩ univ) ↦ (1 : ℝ≥0)) (H · x) 0) hm := by
  intro K
  rintro ⟨hKc, _, he⟩
  have hK_compact : IsCompact K := isCompact_closedBall 0 1
  have _ : CompactSpace ↥(K ∩ univ) :=
    isCompact_iff_compactSpace.mp (hK_compact.inter_right isClosed_univ)
  let H : EuclideanSpace ℝ (Fin (n + 1)) → PUnit → ℝ := fun t _ ↦ max (‖t‖ - 1) 0
  have hH_cont : Continuous (fun t ↦ H t PUnit.unit) :=
    (continuous_norm.sub continuous_const).max continuous_const
  let τ : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single 0 (3 : ℝ)
  have hτ_mem : τ ∈ lambdaShift (univ : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
    simp [lambdaShift_def]
  have hmH : weightedPhiDiff id (fun _ : ↥(K ∩ univ) ↦ (1 : ℝ≥0)) (H · PUnit.unit) 0 ∈
      (supContinuousPseudometric univ K).carrier := by
    rw [mem_supContinuousPseudometric_of_compact]
    have heq : weightedPhiDiff id (fun _ : ↥(K ∩ univ) ↦ (1 : ℝ≥0)) (H · PUnit.unit) 0 =
        fun t ↦ ‖H t.1 PUnit.unit‖₊ := by ext t; simp
    rw [heq]; exact continuous_nnNorm.comp (hH_cont.comp continuous_subtype_val)
  rcases he PUnit.unit τ hτ_mem H hH_cont hmH with ⟨hmτ, hle⟩
  have hp0 : pseudonorm (supContinuousPseudometric univ K)
      (weightedPhiDiff id (fun _ : ↥(K ∩ univ) ↦ (1 : ℝ≥0)) (H · PUnit.unit) 0) hmH = 0 := by
    refine le_antisymm ?_ (pseudonorm_nonneg _ _ _)
    refine (pseudonorm_supBoundedPseudometric_le_iff hmH le_rfl).mpr fun t ↦ ?_
    have ht_le : ‖t.1‖ ≤ 1 := mem_closedBall_zero_iff.mp t.2.1
    have hHt : H t.1 PUnit.unit = 0 := max_eq_right (by linarith)
    simp [weightedPhiDiff_apply, hHt]
  have h0_mem : (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ K ∩ univ :=
    ⟨mem_closedBall_self zero_le_one, mem_univ _⟩
  have hτ_norm : ‖(0 : EuclideanSpace ℝ (Fin (n + 1))) + τ‖ = 3 := by
    rw [zero_add, show τ = (3 : ℝ) • EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ) by
      ext i; simp [τ]]
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3),
      (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin (n + 1))).1 0, mul_one]
  have hge2 : (2 : ℝ) ≤ pseudonorm (supContinuousPseudometric univ K)
      (weightedPhiDiff id (fun _ : ↥(K ∩ univ) ↦ (1 : ℝ≥0)) (fun t ↦ H (t + τ) PUnit.unit) 0)
      hmτ := by
    have hpt := (pseudonorm_supBoundedPseudometric_le_iff hmτ (pseudonorm_nonneg _ _ _)).mp
      le_rfl ⟨0, h0_mem⟩
    have hval : ((weightedPhiDiff id (fun _ : ↥(K ∩ univ) ↦ (1 : ℝ≥0))
        (fun t ↦ H (t + τ) PUnit.unit) 0 ⟨0, h0_mem⟩ : ℝ≥0) : ℝ) = 2 := by
      simp only [weightedPhiDiff_apply, id_eq, one_mul, coe_nnNorm, H, hτ_norm]
      norm_num
    linarith
  rw [hp0, mul_zero] at hle
  linarith

/-- The unbounded linear test function `F(t; _) = t₀` on `ℝ^1 × PUnit → ℂ` used to show that
Proposition 2.11(i)–(ii) fail when condition `(e)` / uniform-shift approximation `Eq. (2.4)`
is dropped. -/
def prop211LinearFun (t : EuclideanSpace ℝ (Fin 1)) (_ : PUnit) : ℂ := (t 0 : ℂ)

/-- Evaluation formula for `prop211LinearFun`. -/
@[simp] theorem prop211LinearFun_apply (t : EuclideanSpace ℝ (Fin 1)) (x : PUnit) :
    prop211LinearFun t x = (t 0 : ℂ) := by rfl

/-- `prop211LinearFun` is Levitan strongly `(id, 1, {univ}, C(K))`-almost periodic via the 2-term
trigonometric polynomials `(i δ_k)⁻¹ (exp(i δ_k t) - 1)` as `δ_k → 0⁺`. -/
theorem prop211LinearFun_isLevitanStronglyAlmostPeriodic :
    IsLevitanStronglyAlmostPeriodic (univ : Set (EuclideanSpace ℝ (Fin 1))) id
      (fun _ _ _ ↦ 1) ({univ} : Set (Set PUnit)) (fun K _ ↦ supContinuousPseudometric univ K)
      prop211LinearFun := by
  refine isLevitanStronglyAlmostPeriodic_iff.mpr fun B hB K hK ↦ ?_
  rw [Set.mem_singleton_iff] at hB; subst hB
  rcases hK.isCompact.isBounded.subset_closedBall 0 with ⟨R₀, hKR₀⟩
  let R : ℝ := max R₀ 0 + 1
  have hR_pos : 0 < R := by positivity
  have hKR : ∀ t ∈ K, |t 0| ≤ R := fun t ht ↦ by
    have hnorm : ‖t‖ ≤ R₀ := mem_closedBall_zero_iff.mp (hKR₀ ht)
    have hcoord : |t 0| ≤ ‖t‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le t (0 : Fin 1)
    linarith [le_max_left R₀ 0]
  let δ : ℕ → ℝ := fun k ↦ 1 / (R * ((k : ℝ) + 1))
  have hδ_pos : ∀ k, 0 < δ k := fun k ↦ by positivity
  let seq : ℕ → EuclideanSpace ℝ (Fin 1) → PUnit → ℂ := fun k t _ ↦
    (Complex.I * (δ k : ℂ))⁻¹ * (Complex.exp (Complex.I * ((δ k * t 0 : ℝ) : ℂ)) - 1)
  have hseq_trig : ∀ k, IsTrigPoly univ (seq k) := fun k ↦ by
    refine isTrigPoly_iff.mpr ⟨2, ![EuclideanSpace.single (0 : Fin 1) (δ k), 0],
      ![ContinuousMap.const PUnit (Complex.I * (δ k : ℂ))⁻¹,
        ContinuousMap.const PUnit (-(Complex.I * (δ k : ℂ))⁻¹)], fun t _ _ ↦ ?_⟩
    have h0 : inner ℝ (EuclideanSpace.single (0 : Fin 1) (δ k)) t = δ k * t 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct]
      ring
    simp only [seq, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      ContinuousMap.const_apply, smul_eq_mul, inner_zero_left, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, one_mul, h0]
    ring
  have _ : CompactSpace ↥(K ∩ univ) :=
    isCompact_iff_compactSpace.mp (hK.isCompact.inter_right isClosed_univ)
  refine ⟨seq, hseq_trig, approximatesOnCompact_iff.mpr ⟨fun k x ↦ ?_, ?_⟩⟩
  · rw [mem_supContinuousPseudometric_of_compact]
    have heq : weightedPhiDiff id (fun _ : ↥(K ∩ univ) ↦ (1 : ℝ≥0))
        (seq k · x) (prop211LinearFun · x) = fun t ↦
        ‖seq k t.1 x - prop211LinearFun t.1 x‖₊ := by ext t; simp
    rw [heq]
    have hcont : Continuous (fun t : EuclideanSpace ℝ (Fin 1) ↦
        seq k t x - prop211LinearFun t x) := by
      have h0 : Continuous (fun t : EuclideanSpace ℝ (Fin 1) ↦ t 0) :=
        PiLp.continuous_apply 2 _ (0 : Fin 1)
      have h1 : Continuous (fun t : EuclideanSpace ℝ (Fin 1) ↦ seq k t x) :=
        continuous_const.mul ((Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul h0)))).sub
            continuous_const)
      exact h1.sub (Complex.continuous_ofReal.comp h0)
    exact continuous_nnNorm.comp (hcont.comp continuous_subtype_val)
  · rw [tendsto_supPseudonormOn_zero_iff]; intro ε hε
    obtain ⟨k₀, hk₀⟩ := exists_nat_gt (R / ε)
    refine ⟨k₀, fun k hk x _ ↦ ?_⟩
    refine lt_of_le_of_lt (b := R / ((k : ℝ) + 1)) ?_ ?_
    · refine (pseudonorm_supBoundedPseudometric_le_iff _ (by positivity)).mpr fun t ↦ ?_
      rw [weightedPhiDiff_apply, id_eq, one_mul, coe_nnNorm]
      let z : ℂ := Complex.I * ((δ k * t.1 0 : ℝ) : ℂ)
      have hz_norm : ‖z‖ ≤ 1 := by
        have hnz : ‖z‖ = δ k * |t.1 0| := by
          simp only [z, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (hδ_pos k)]
        rw [hnz, show δ k * |t.1 0| = |t.1 0| / (R * ((k : ℝ) + 1)) by simp only [δ]; ring]
        rw [div_le_one (by positivity)]
        have htR : |t.1 0| ≤ R := hKR t.1 t.2.1
        have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith
        nlinarith
      have hexp := Complex.exp_bound hz_norm (by norm_num : (0 : ℕ) < 2)
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, Nat.factorial_one, pow_one,
        Nat.factorial_two, Nat.cast_ofNat] at hexp
      have hfactor : seq k t.1 x - prop211LinearFun t.1 x =
          (Complex.I * (δ k : ℂ))⁻¹ * (Complex.exp z - (1 + z)) := by
        have hδc : (δ k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hδ_pos k).ne'
        simp only [seq, prop211LinearFun, z]
        push_cast
        field_simp [Complex.I_ne_zero, hδc]
        ring
      rw [hfactor, norm_mul, norm_inv, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (hδ_pos k)]
      have hnz : ‖z‖ = δ k * |t.1 0| := by
        simp only [z, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (hδ_pos k)]
      have hexp' : ‖Complex.exp z - (1 + z)‖ ≤ ‖z‖ ^ 2 :=
        hexp.trans (mul_le_of_le_one_right (sq_nonneg _) (by norm_num))
      have h1 : (δ k)⁻¹ * ‖Complex.exp z - (1 + z)‖ ≤ δ k * |t.1 0| ^ 2 := by
        calc
          (δ k)⁻¹ * ‖Complex.exp z - (1 + z)‖ ≤ (δ k)⁻¹ * ‖z‖ ^ 2 :=
            mul_le_mul_of_nonneg_left hexp' (inv_nonneg.mpr (hδ_pos k).le)
          _ = (δ k)⁻¹ * (δ k * |t.1 0|) ^ 2 := by rw [hnz]
          _ = δ k * |t.1 0| ^ 2 := by field_simp [(hδ_pos k).ne']
      refine h1.trans ?_
      have htR : |t.1 0| ^ 2 ≤ R ^ 2 :=
        sq_le_sq.mpr (by rw [abs_abs, abs_of_pos hR_pos]; exact hKR t.1 t.2.1)
      calc
        δ k * |t.1 0| ^ 2 ≤ δ k * R ^ 2 := mul_le_mul_of_nonneg_left htR (hδ_pos k).le
        _ = R / ((k : ℝ) + 1) := by simp only [δ]; field_simp [hR_pos.ne']
    · rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
      have hk0' : R < (k₀ : ℝ) * ε := (div_lt_iff₀ hε).mp hk₀
      have hk_le : (k₀ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
      nlinarith

/-- Refutation of Proposition 2.11(i) (`main.tex:454-455`) without condition `(e)` / uniform-shift
approximation `Eq. (2.4)`: `prop211LinearFun` is Levitan strongly almost periodic on `C(K)`
yet fails Levitan normality for the integer shift sequence `k ↦ EuclideanSpace.single 0 (k : ℝ)`.
-/
theorem prop211LinearFun_not_isLevitanNormal :
    ¬ IsLevitanNormal (univ : Set (EuclideanSpace ℝ (Fin 1))) id
        {fun k : ℕ ↦ EuclideanSpace.single (0 : Fin 1) (k : ℝ)} ({univ} : Set (Set PUnit))
        (fun _ _ _ ↦ 1) (fun K _ ↦ supContinuousPseudometric univ K) prop211LinearFun := by
  intro hnorm
  have hK0 : IsCompactInter (univ : Set (EuclideanSpace ℝ (Fin 1))) {0} :=
    isCompactInter_univ_iff.mpr ⟨isCompact_singleton, ⟨0, rfl⟩⟩
  rcases isLevitanNormal_iff.mp hnorm univ rfl {0} hK0
      (fun k : ℕ ↦ EuclideanSpace.single (0 : Fin 1) (k : ℝ)) rfl
    with ⟨sub, hsub, hcauchy⟩
  rcases hcauchy (1 / 2) (by norm_num) with ⟨m₀, hm₀⟩
  rcases hm₀ m₀ le_rfl (m₀ + 1) (Nat.le_succ m₀) with ⟨hmem, hlt⟩
  have hpt := le_of_supPseudonormOn_lt_ofReal hlt (mem_univ PUnit.unit)
  have hle := (pseudonorm_supBoundedPseudometric_le_iff (hmem PUnit.unit)
    (pseudonorm_nonneg _ _ _)).mp le_rfl ⟨0, ⟨rfl, mem_univ _⟩⟩
  have hsing : ∀ r : ℝ, (EuclideanSpace.single (0 : Fin 1) r) (0 : Fin 1) = r := fun r ↦ by simp
  have hge1 : (1 : ℝ) ≤ ((weightedPhiDiff id (fun _ : ↥({0} ∩ univ) ↦ (1 : ℝ≥0))
      (fun t ↦ prop211LinearFun (t + EuclideanSpace.single (0 : Fin 1) (sub m₀ : ℝ)) PUnit.unit)
      (fun t ↦
        prop211LinearFun (t + EuclideanSpace.single (0 : Fin 1) (sub (m₀ + 1) : ℝ)) PUnit.unit)
      ⟨0, ⟨rfl, mem_univ _⟩⟩ : ℝ≥0) : ℝ) := by
    simp only [weightedPhiDiff_apply, id_eq, one_mul, coe_nnNorm, prop211LinearFun_apply,
      zero_add, hsing, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hlt_nat : sub m₀ + 1 ≤ sub (m₀ + 1) := Nat.succ_le_of_lt (hsub (Nat.lt_succ_self m₀))
    have hlt_real : (sub m₀ : ℝ) + 1 ≤ (sub (m₀ + 1) : ℝ) := by exact_mod_cast hlt_nat
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
  linarith

/-- Refutation of Proposition 2.11(ii) (`main.tex:456-457`) without condition `(e)` / uniform-shift
approximation `Eq. (2.4)`: `prop211LinearFun` is Levitan strongly almost periodic on `C(K)`
yet fails Levitan almost periodicity on `Λ = Λ' = ℝ`. -/
theorem prop211LinearFun_not_isLevitanAlmostPeriodic :
    ¬ IsLevitanAlmostPeriodic (univ : Set (EuclideanSpace ℝ (Fin 1))) univ id (fun _ _ _ ↦ 1)
        ({univ} : Set (Set PUnit)) (idRel ℂ) (fun K _ ↦ supContinuousPseudometric univ K)
        prop211LinearFun := by
  intro hap
  have hK0 : IsCompactInter (univ : Set (EuclideanSpace ℝ (Fin 1))) {0} :=
    isCompactInter_univ_iff.mpr ⟨isCompact_singleton, ⟨0, rfl⟩⟩
  rcases isLevitanAlmostPeriodic_iff.mp hap univ rfl (1 / 2) (by norm_num) {0} hK0
    with ⟨l, hl, hdense⟩
  rcases hdense (EuclideanSpace.single (0 : Fin 1) (l + 1)) (mem_univ _)
    with ⟨τ, ⟨hτ_ball, _⟩, y, hy, hmem, hle⟩
  have hy0 : y 0 PUnit.unit = 0 := by
    have h := hy 0 (mem_univ _) PUnit.unit (mem_univ _); simpa [relImage_def, idRel_def] using h
  have hpt : pseudonorm (supContinuousPseudometric univ {0}) _ (hmem PUnit.unit (mem_univ _)) ≤
      1 / 2 := (supPseudonormOn_le_ofReal_iff (by norm_num)).mp hle PUnit.unit (mem_univ _)
  have hval := (pseudonorm_supBoundedPseudometric_le_iff (hmem PUnit.unit (mem_univ _))
    (by norm_num : (0 : ℝ) ≤ 1 / 2)).mp hpt ⟨0, ⟨rfl, mem_univ _⟩⟩
  have hτ_ge : 1 ≤ τ 0 := by
    rw [Metric.mem_closedBall, dist_eq_norm] at hτ_ball
    have hcoord : |τ 0 - (l + 1)| ≤ ‖τ - EuclideanSpace.single (0 : Fin 1) (l + 1)‖ := by
      have hsub : (τ - EuclideanSpace.single (0 : Fin 1) (l + 1)) (0 : Fin 1) = τ 0 - (l + 1) := by
        simp
      rw [← hsub]
      simpa [Real.norm_eq_abs] using
        PiLp.norm_apply_le (τ - EuclideanSpace.single (0 : Fin 1) (l + 1)) (0 : Fin 1)
    linarith [(abs_le.mp (hcoord.trans hτ_ball)).1]
  simp only [weightedPhiDiff_apply, id_eq, one_mul, coe_nnNorm, prop211LinearFun_apply,
    zero_add, hy0, sub_zero, Complex.norm_real, Real.norm_eq_abs] at hval
  rw [abs_of_nonneg (by linarith)] at hval
  linarith

/-- The 1-term trigonometric polynomial `F(t; _) = exp(i t₀)` on `ℝ^1 × PUnit → ℂ`. -/
noncomputable def prop211ExpUnitFun (t : EuclideanSpace ℝ (Fin 1)) (_ : PUnit) : ℂ :=
  Complex.exp (Complex.I * (t 0 : ℂ))

/-- Evaluation formula for `prop211ExpUnitFun`. -/
@[simp] theorem prop211ExpUnitFun_apply (t : EuclideanSpace ℝ (Fin 1)) (x : PUnit) :
    prop211ExpUnitFun t x = Complex.exp (Complex.I * (t 0 : ℂ)) := by rfl

/-- The unbounded, relatively dense shift set `Λ' = π + 2πℤ ⊆ ℝ` on which `prop211ExpUnitFun`
satisfies `|F(t + τ) - F(t)| = 2` identically. -/
def prop211OddPiSet : Set (EuclideanSpace ℝ (Fin 1)) :=
  {τ | ∃ k : ℤ, τ 0 = Real.pi + 2 * Real.pi * (k : ℝ)}

/-- Definitional unfolding of `prop211OddPiSet`. -/
theorem prop211OddPiSet_def :
    prop211OddPiSet = {τ : EuclideanSpace ℝ (Fin 1) |
      ∃ k : ℤ, τ 0 = Real.pi + 2 * Real.pi * (k : ℝ)} := by rfl

/-- Membership characterization for `prop211OddPiSet`. -/
@[simp] theorem mem_prop211OddPiSet_iff {τ : EuclideanSpace ℝ (Fin 1)} :
    τ ∈ prop211OddPiSet ↔ ∃ k : ℤ, τ 0 = Real.pi + 2 * Real.pi * (k : ℝ) := by rfl

/-- `prop211OddPiSet` is nonempty (`EuclideanSpace.single 0 π ∈ prop211OddPiSet`) and contained in
`lambdaShift univ`. -/
theorem prop211OddPiSet_nonempty_and_subset :
    prop211OddPiSet.Nonempty ∧
      prop211OddPiSet ⊆ lambdaShift (univ : Set (EuclideanSpace ℝ (Fin 1))) :=
  ⟨⟨EuclideanSpace.single (0 : Fin 1) Real.pi, ⟨0, by simp⟩⟩,
    fun _ _ ↦ by simp [lambdaShift_def]⟩

/-- `prop211ExpUnitFun` is a trigonometric polynomial (hence satisfies both
`IsLevitanStronglyAlmostPeriodic` and uniform-shift approximation `Eq. (2.4)` with zero
error). -/
theorem prop211ExpUnitFun_isTrigPoly :
    IsTrigPoly (univ : Set (EuclideanSpace ℝ (Fin 1))) prop211ExpUnitFun := by
  refine isTrigPoly_iff.mpr
    ⟨1, ![EuclideanSpace.single (0 : Fin 1) (1 : ℝ)],
      ![ContinuousMap.const PUnit (1 : ℂ)], fun t _ _ ↦ ?_⟩
  have h0 : inner ℝ (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) t = t 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct]
  simp [prop211ExpUnitFun_apply, h0]

/-- Refutation of Proposition 2.11(ii) (`main.tex:456-457`) for general nonempty `Λ' ⊆ Λ''`: even
though `prop211ExpUnitFun` is a trigonometric polynomial (satisfying `Eq. (2.4)` identically
with zero error), it is not Levitan `(id, 1, {univ}, π + 2πℤ, I, C(K))`-almost periodic. -/
theorem prop211ExpUnitFun_not_isLevitanAlmostPeriodic_oddPi :
    ¬ IsLevitanAlmostPeriodic (univ : Set (EuclideanSpace ℝ (Fin 1))) prop211OddPiSet id
        (fun _ _ _ ↦ 1) ({univ} : Set (Set PUnit)) (idRel ℂ)
        (fun K _ ↦ supContinuousPseudometric univ K) prop211ExpUnitFun := by
  intro hap
  have hK0 : IsCompactInter (univ : Set (EuclideanSpace ℝ (Fin 1))) {0} :=
    isCompactInter_univ_iff.mpr ⟨isCompact_singleton, ⟨0, rfl⟩⟩
  rcases isLevitanAlmostPeriodic_iff.mp hap univ rfl 1 zero_lt_one {0} hK0 with ⟨l, _, hdense⟩
  rcases hdense (EuclideanSpace.single (0 : Fin 1) Real.pi) ⟨0, by simp⟩
    with ⟨τ, ⟨_, hτ_odd⟩, y, hy, hmem, hle⟩
  rcases hτ_odd with ⟨k, hk⟩
  have hy0 : y 0 PUnit.unit = 1 := by
    have h := hy 0 (mem_univ _) PUnit.unit (mem_univ _)
    simpa [relImage_def, idRel_def, prop211ExpUnitFun_apply] using h
  have hpt : pseudonorm (supContinuousPseudometric univ {0}) _ (hmem PUnit.unit (mem_univ _)) ≤ 1 :=
    (supPseudonormOn_le_ofReal_iff zero_le_one).mp hle PUnit.unit (mem_univ _)
  have hval := (pseudonorm_supBoundedPseudometric_le_iff (hmem PUnit.unit (mem_univ _))
    zero_le_one).mp hpt ⟨0, ⟨rfl, mem_univ _⟩⟩
  have hexp : prop211ExpUnitFun (0 + τ) PUnit.unit = -1 := by
    simp only [prop211ExpUnitFun_apply, zero_add, hk]
    push_cast
    rw [mul_add, Complex.exp_add, show Complex.I * (Real.pi : ℂ) = Real.pi * Complex.I by ring,
      Complex.exp_pi_mul_I]
    have h2pi : Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (k : ℂ))) = 1 := by
      have harg : Complex.I * (2 * (Real.pi : ℂ) * (k : ℂ)) =
          (k : ℂ) * (2 * Real.pi * Complex.I) := by ring
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    rw [h2pi, mul_one]
  simp only [weightedPhiDiff_apply, id_eq, one_mul, coe_nnNorm, hy0] at hval
  rw [hexp] at hval
  have h2 : ‖(-1 : ℂ) - 1‖ = 2 := by
    rw [show (-1 : ℂ) - 1 = ((-2 : ℝ) : ℂ) by norm_num, Complex.norm_real, Real.norm_eq_abs]
    norm_num
  linarith

end Erratum5Prop211

end Papers.arxiv_2209_13576
