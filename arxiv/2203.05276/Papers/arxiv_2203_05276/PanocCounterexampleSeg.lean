module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto De Marchi, Xiaoxi Jia, Christian
   Kanzow, Patrick Mehlitz, "Constrained composite optimization and augmented Lagrangian
   methods", arXiv:2203.05276 (v1), https://arxiv.org/abs/2203.05276, DOI:
   https://doi.org/10.1007/s10107-022-01922-4. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2203_05276.Defs
public import Papers.arxiv_2203_05276.PANOC
public import Papers.arxiv_2203_05276.PanocCounterexampleFn
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Instances.EReal.Lemmas
import TauCeti.Analysis.Calculus.Gradient

/-!
# Segment Builders, Stepsize-Halving Mechanism, and Lane Orbits for `prop:PANOC`

Establishes the nonsmooth potential properties of `panocCEPsi` (lower bound, properness,
quadratic prox-boundedness, self-proximal fixed points on the positive `x`-half-space), defines
the dyadic grid sequences (`panocCEXOut`, `panocCEXIn`, `panocCEGammaSeq`), proves the universal
planar step lemma `panocCEValidStep_plane` and stepsize-halving trial construction
`panocCE_halving_trial`, and builds the horizontal/vertical orbit segments
(`panocCE_outward_lane_seg`, `panocCE_halving_step_seg`, `panocCE_return_lane_seg`). All proofs
use only standard Lean axioms.

## Main declarations

- `panocCEPsi_ge_neg_one`, `isProperPotential_panocCEPsi`,
  `highOrderProxThreshold_panocCEPsi`, `mem_highOrderProxOp_panocCEPsi_self`.
- `panocCEQ0`, `panocCEQ0_pos`, `panocCE_sin_cos_add_five_fourths`,
  `panocCE_sin_cos_add_seven_fourths`, `panocCEQ_add_five_fourths`, `panocCEQ_add_seven_fourths`.
- `panocCEGamma0`, `panocCEXOut`, `panocCEXIn`, `panocCEGammaSeq`,
  `four_mul_panocCEGammaSeq_lt_sq`.
- `PanocCEValidStep`, `PanocCEValidSeg`, `panocCEConcatSeg`, `panocCEValidSeg_concat`,
  `panocCEValidStep_plane`, `panocCE_halving_trial`, `panocCEStep_no_overshoot`,
  `panocCE_outward_lane_seg`, `panocCE_halving_step_seg`, `panocCE_return_lane_seg`.

## Source correspondence

Anchored to `arXiv:2203.05276v1`:

- `ass:PANOC`, `alg:PANOC+` (`TeX/Text/FB/PANOC.tex:5-60`, `TeX/Alg/PANOC+.tex:1-45`):
  standing potential properties and reusable `PANOC+` segment invariants.

## Formalization Notes

Part 2 of the Errata Counterexample 2 construction for `prop:PANOC` in `arXiv:2203.05276v1`;
see `README.md#formalization-notes`.
-/

public section

open Filter Set VariationalAnalysis
open scoped Topology ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2203_05276

/-! ### 1. Potential Bounds, Properness, and Proximal Fixed Points of `panocCEPsi` -/

section PsiProperties

private abbrev mkZ (a b c : ℝ) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![a, b, c]

private lemma abs_coord_le_norm (u : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) : |u i| ≤ ‖u‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le u i

/-- Uniform lower bound `-1 ≤ panocCEPsi z` (`ass:psi`). -/
theorem panocCEPsi_ge_neg_one (z : EuclideanSpace ℝ (Fin 3)) :
    ((-1 : ℝ) : EReal) ≤ panocCEPsi z := by
  rw [panocCEPsi_apply]
  split_ifs with h1 h2
  · exact le_top
  · exact EReal.coe_le_coe_iff.mpr (le_of_not_gt h1)
  · exact EReal.coe_le_coe_iff.mpr (by norm_num)

/-- `panocCEPsi` is a proper extended-real potential (`ass:psi`). -/
theorem isProperPotential_panocCEPsi : IsProperPotential panocCEPsi := by
  rw [isProperPotential_iff]
  refine ⟨fun z hbot ↦ ?_, ⟨0, by simp [panocCEPsi_apply]⟩⟩
  have hge := panocCEPsi_ge_neg_one z; rw [hbot] at hge
  exact absurd (le_bot_iff.mp hge) (EReal.coe_ne_bot _)

/-- The quadratic prox-boundedness threshold of `panocCEPsi` is `⊤`. -/
theorem highOrderProxThreshold_panocCEPsi : highOrderProxThreshold panocCEPsi 2 = ⊤ :=
  highOrderProxThreshold_eq_top_of_bddBelow two_pos panocCEPsi_ge_neg_one

/-- When `w 0 > 0` and `4 * γ < (w 0) ^ 2`, `w` is a fixed point of the proximal operator of
`panocCEPsi` at stepsize `γ`. -/
theorem mem_highOrderProxOp_panocCEPsi_self {γ : ℝ} (hγ : 0 < γ)
    {w : EuclideanSpace ℝ (Fin 3)} (hw0 : 0 < w 0) (hwsq : 4 * γ < (w 0) ^ 2) :
    w ∈ highOrderProxOp panocCEPsi 2 γ w := by
  have hww : highOrderProxObj panocCEPsi 2 γ w w = ((1 : ℝ) : EReal) := by
    rw [highOrderProxObj_apply, panocCEPsi_apply, ite_eq_right (by linarith),
      ite_eq_right (not_le.mpr hw0), sub_self, norm_zero, Real.zero_rpow two_ne_zero, zero_div]
    simp
  refine mem_highOrderProxOp_of_isMinOn (hww ▸ EReal.coe_ne_bot _) (hww ▸ EReal.coe_ne_top _) ?_
  rw [isMinOn_univ_iff]; intro p
  rw [hww, highOrderProxObj_apply, Real.rpow_two, panocCEPsi_apply]
  split_ifs with hp1 hp2
  · rw [EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]; exact le_top
  · rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    have hnorm : w 0 ≤ ‖w - p‖ := by
      have hc : |w 0 - p 0| ≤ ‖w - p‖ := abs_coord_le_norm (w - p) 0
      linarith [le_abs_self (w 0 - p 0)]
    have hdiv : 2 < ‖w - p‖ ^ 2 / (2 * γ) := by rw [lt_div_iff₀ (by positivity)]; nlinarith
    linarith
  · rw [show (1 : EReal) = ((1 : ℝ) : EReal) from rfl, ← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith [show 0 ≤ ‖w - p‖ ^ 2 / (2 * γ) by positivity]

end PsiProperties

/-! ### 2. Trigonometric Lane Values and Dyadic Grid Sequences -/

section GridAndTrig

/-- Positive constant `Q₀ = Q(m + 5/4) = -Q(m + 7/4) > 0` controlling horizontal drift. -/
noncomputable def panocCEQ0 : ℝ :=
  (3 * Real.pi / 2) * (1 / (1 + 4 * Real.pi ^ 2) - 1 / (1 + 36 * Real.pi ^ 2))

/-- Definitional unfolding of `panocCEQ0`. -/
theorem panocCEQ0_def :
    panocCEQ0 = (3 * Real.pi / 2) * (1 / (1 + 4 * Real.pi ^ 2) - 1 / (1 + 36 * Real.pi ^ 2)) :=
  by rfl

/-- Positivity `0 < panocCEQ0`. -/
theorem panocCEQ0_pos : 0 < panocCEQ0 := by
  have hpi := Real.pi_pos
  rw [panocCEQ0_def]
  exact mul_pos (by positivity)
    (sub_pos.mpr (one_div_lt_one_div_of_lt (by positivity) (by nlinarith)))

/-- Trigonometric values of `sin`/`cos` at `2π(m + 5/4)` and `6π(m + 5/4)`. -/
theorem panocCE_sin_cos_add_five_fourths (m : ℕ) :
    Real.sin (2 * Real.pi * ((m : ℝ) + 5 / 4)) = 1 ∧
      Real.cos (2 * Real.pi * ((m : ℝ) + 5 / 4)) = 0 ∧
      Real.sin (6 * Real.pi * ((m : ℝ) + 5 / 4)) = -1 ∧
      Real.cos (6 * Real.pi * ((m : ℝ) + 5 / 4)) = 0 := by
  rw [show 2 * Real.pi * ((m : ℝ) + 5 / 4) =
        Real.pi / 2 + ((m + 1 : ℕ) : ℝ) * (2 * Real.pi) by push_cast; ring,
    show 6 * Real.pi * ((m : ℝ) + 5 / 4) =
        Real.pi / 2 + Real.pi + ((3 * m + 3 : ℕ) : ℝ) * (2 * Real.pi) by push_cast; ring,
    Real.sin_add_nat_mul_two_pi, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi,
    Real.cos_add_nat_mul_two_pi, Real.sin_add_pi, Real.cos_add_pi,
    Real.sin_pi_div_two, Real.cos_pi_div_two]
  norm_num

/-- Trigonometric values of `sin`/`cos` at `2π(m + 7/4)` and `6π(m + 7/4)`. -/
theorem panocCE_sin_cos_add_seven_fourths (m : ℕ) :
    Real.sin (2 * Real.pi * ((m : ℝ) + 7 / 4)) = -1 ∧
      Real.cos (2 * Real.pi * ((m : ℝ) + 7 / 4)) = 0 ∧
      Real.sin (6 * Real.pi * ((m : ℝ) + 7 / 4)) = 1 ∧
      Real.cos (6 * Real.pi * ((m : ℝ) + 7 / 4)) = 0 := by
  rw [show 2 * Real.pi * ((m : ℝ) + 7 / 4) =
        Real.pi / 2 + Real.pi + ((m + 1 : ℕ) : ℝ) * (2 * Real.pi) by push_cast; ring,
    show 6 * Real.pi * ((m : ℝ) + 7 / 4) =
        Real.pi / 2 + ((3 * m + 5 : ℕ) : ℝ) * (2 * Real.pi) by push_cast; ring,
    Real.sin_add_nat_mul_two_pi, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi,
    Real.cos_add_nat_mul_two_pi, Real.sin_add_pi, Real.cos_add_pi,
    Real.sin_pi_div_two, Real.cos_pi_div_two]
  norm_num

/-- Exact evaluation `panocCEQ (m + 5/4) = panocCEQ0`. -/
theorem panocCEQ_add_five_fourths (m : ℕ) : panocCEQ ((m : ℝ) + 5 / 4) = panocCEQ0 := by
  rcases panocCE_sin_cos_add_five_fourths m with ⟨hs2, hc2, hs6, hc6⟩
  rw [panocCEQ_apply, panocCEQ0_def, hs2, hc2, hs6, hc6]; ring

/-- Exact evaluation `panocCEQ (m + 7/4) = -panocCEQ0`. -/
theorem panocCEQ_add_seven_fourths (m : ℕ) : panocCEQ ((m : ℝ) + 7 / 4) = -panocCEQ0 := by
  rcases panocCE_sin_cos_add_seven_fourths m with ⟨hs2, hc2, hs6, hc6⟩
  rw [panocCEQ_apply, panocCEQ0_def, hs2, hc2, hs6, hc6]; ring

/-- Initial proximal stepsize `γ₀ = 1 / 24000` of the counterexample `PANOC+` trajectory. -/
noncomputable def panocCEGamma0 : ℝ := 1 / 24000

/-- Definitional unfolding of `panocCEGamma0`. -/
theorem panocCEGamma0_def : panocCEGamma0 = (1 / 24000 : ℝ) := by rfl

/-- Positivity `0 < panocCEGamma0`. -/
theorem panocCEGamma0_pos : 0 < panocCEGamma0 := by rw [panocCEGamma0_def]; norm_num

/-- Outward-lane `x`-coordinate `1 / (m + 5/4)` at round `m`. -/
noncomputable def panocCEXOut (m : ℕ) : ℝ := 1 / ((m : ℝ) + 5 / 4)

/-- Definitional unfolding of `panocCEXOut`. -/
theorem panocCEXOut_def : panocCEXOut = fun m : ℕ ↦ 1 / ((m : ℝ) + 5 / 4) := by rfl

/-- Pointwise evaluation of `panocCEXOut`. -/
@[simp]
theorem panocCEXOut_apply (m : ℕ) : panocCEXOut m = 1 / ((m : ℝ) + 5 / 4) := by rfl

/-- Positivity `0 < panocCEXOut m`. -/
theorem panocCEXOut_pos (m : ℕ) : 0 < panocCEXOut m := by rw [panocCEXOut_apply]; positivity

/-- Return-lane `x`-coordinate `1 / (m + 7/4)` at round `m`. -/
noncomputable def panocCEXIn (m : ℕ) : ℝ := 1 / ((m : ℝ) + 7 / 4)

/-- Definitional unfolding of `panocCEXIn`. -/
theorem panocCEXIn_def : panocCEXIn = fun m : ℕ ↦ 1 / ((m : ℝ) + 7 / 4) := by rfl

/-- Pointwise evaluation of `panocCEXIn`. -/
@[simp]
theorem panocCEXIn_apply (m : ℕ) : panocCEXIn m = 1 / ((m : ℝ) + 7 / 4) := by rfl

/-- Positivity `0 < panocCEXIn m`. -/
theorem panocCEXIn_pos (m : ℕ) : 0 < panocCEXIn m := by rw [panocCEXIn_apply]; positivity

/-- Dyadic proximal stepsize `γ₀ / 2^m` at round `m`. -/
noncomputable def panocCEGammaSeq (m : ℕ) : ℝ := panocCEGamma0 / (2 : ℝ) ^ m

/-- Definitional unfolding of `panocCEGammaSeq`. -/
theorem panocCEGammaSeq_def :
    panocCEGammaSeq = fun m : ℕ ↦ panocCEGamma0 / (2 : ℝ) ^ m := by rfl

/-- Pointwise evaluation of `panocCEGammaSeq`. -/
@[simp]
theorem panocCEGammaSeq_apply (m : ℕ) :
    panocCEGammaSeq m = panocCEGamma0 / (2 : ℝ) ^ m := by rfl

/-- Positivity `0 < panocCEGammaSeq m`. -/
theorem panocCEGammaSeq_pos (m : ℕ) : 0 < panocCEGammaSeq m := by
  rw [panocCEGammaSeq_apply, panocCEGamma0_def]; positivity

/-- Monotonicity bound `panocCEGammaSeq m ≤ panocCEGamma0`. -/
theorem panocCEGammaSeq_le_gamma0 (m : ℕ) : panocCEGammaSeq m ≤ panocCEGamma0 := by
  rw [panocCEGammaSeq_apply]
  exact div_le_self panocCEGamma0_pos.le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))

/-- Dyadic halving identity `panocCEGammaSeq (m + 1) = panocCEGammaSeq m / 2`. -/
theorem panocCEGammaSeq_succ (m : ℕ) :
    panocCEGammaSeq (m + 1) = panocCEGammaSeq m / 2 := by
  rw [panocCEGammaSeq_apply, panocCEGammaSeq_apply, pow_succ]; ring

/-- Ordering `panocCEXIn m < panocCEXOut m`. -/
theorem panocCEXIn_lt_panocCEXOut (m : ℕ) : panocCEXIn m < panocCEXOut m := by
  rw [panocCEXIn_apply, panocCEXOut_apply]
  exact one_div_lt_one_div_of_lt (by positivity) (by linarith)

/-- Ordering `panocCEXOut (m + 1) < panocCEXIn m`. -/
theorem panocCEXOut_succ_lt_panocCEXIn (m : ℕ) : panocCEXOut (m + 1) < panocCEXIn m := by
  rw [panocCEXOut_apply, panocCEXIn_apply]; push_cast
  exact one_div_lt_one_div_of_lt (by positivity) (by linarith)

/-- Stepsize-threshold inequality `4 * γ_m < ((7 / 8) * xOut(m + 1)) ^ 2` ensuring proximal
fixed points stay on the active positive `x`-branch throughout round `m`. -/
theorem four_mul_panocCEGammaSeq_lt_sq (m : ℕ) :
    4 * panocCEGammaSeq m < ((7 / 8 : ℝ) * panocCEXOut (m + 1)) ^ 2 := by
  have hpow : ((m : ℝ) + 3) ^ 2 ≤ 9 * (2 : ℝ) ^ m := by
    induction m with
    | zero => norm_num
    | succ k ih =>
      push_cast; rw [pow_succ (2 : ℝ) k]
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hsq : ((k : ℝ) + 1 + 3) ^ 2 ≤ 2 * ((k : ℝ) + 3) ^ 2 := by nlinarith
      linarith
  have hden : ((m : ℝ) + 1 + 5 / 4) ^ 2 ≤ 9 * (2 : ℝ) ^ m := by
    have h2 : (0 : ℝ) ≤ (m : ℝ) + 1 + 5 / 4 := by positivity
    nlinarith
  rw [panocCEGammaSeq_apply, panocCEGamma0_def, panocCEXOut_apply]; push_cast
  rw [mul_pow, one_div_pow, mul_one_div,
    show 4 * (1 / 24000 / (2 : ℝ) ^ m) = (1 / 6000) / (2 : ℝ) ^ m by ring,
    div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

end GridAndTrig

/-! ### 3. Step Invariant, Segment Concatenation, Planar Steps, and Halving Trial -/

section StepAndHalving

/-- One-step invariant capturing all `PANOC+` algorithm conditions (`IsPanocPlusSeq`) on
`(panocCEPhi, panocCEPsi)` with `Δ = 2`, `α = 1/4`, `β = 1/4`. -/
def PanocCEValidStep (z : EuclideanSpace ℝ (Fin 3)) (γ : ℝ)
    (z' : EuclideanSpace ℝ (Fin 3)) (γ' : ℝ) : Prop :=
  0 < γ ∧ 0 < γ' ∧
  let zBar := z - γ • gradient panocCEPhi z
  zBar ∈ proxGradMap panocCEPhi panocCEPsi γ z ∧
  panocGammaDescent panocCEPhi (1 / 4) γ z zBar ∧
  ‖z' - z‖ ≤ 2 * ‖zBar - z‖ ∧
  (forwardBackwardEnvelope panocCEPhi panocCEPsi γ' z').toReal ≤
    (forwardBackwardEnvelope panocCEPhi panocCEPsi γ z).toReal -
      (1 / 4 : ℝ) * ((1 - 1 / 4) / (2 * γ)) * ‖zBar - z‖ ^ 2 ∧
  (γ' = γ ∨ (γ' = γ / 2 ∧
    ∃ (dTrial : EuclideanSpace ℝ (Fin 3)) (τTrial : ℝ) (zBarTrial : EuclideanSpace ℝ (Fin 3)),
      ‖dTrial‖ ≤ 2 * ‖zBar - z‖ ∧ τTrial ∈ Set.Ioc (0 : ℝ) 1 ∧
      let zTrial := (1 - τTrial) • zBar + τTrial • (z + dTrial)
      zBarTrial ∈ proxGradMap panocCEPhi panocCEPsi γ zTrial ∧
        ¬ panocGammaDescent panocCEPhi (1 / 4) γ zTrial zBarTrial))

/-- Characterization equivalence for `PanocCEValidStep`. -/
theorem panocCEValidStep_iff {z z' : EuclideanSpace ℝ (Fin 3)} {γ γ' : ℝ} :
    PanocCEValidStep z γ z' γ' ↔
      0 < γ ∧ 0 < γ' ∧
      let zBar := z - γ • gradient panocCEPhi z
      zBar ∈ proxGradMap panocCEPhi panocCEPsi γ z ∧
      panocGammaDescent panocCEPhi (1 / 4) γ z zBar ∧
      ‖z' - z‖ ≤ 2 * ‖zBar - z‖ ∧
      (forwardBackwardEnvelope panocCEPhi panocCEPsi γ' z').toReal ≤
        (forwardBackwardEnvelope panocCEPhi panocCEPsi γ z).toReal -
          (1 / 4 : ℝ) * ((1 - 1 / 4) / (2 * γ)) * ‖zBar - z‖ ^ 2 ∧
      (γ' = γ ∨ (γ' = γ / 2 ∧
        ∃ (dTrial : EuclideanSpace ℝ (Fin 3)) (τTrial : ℝ) (zBarTrial : EuclideanSpace ℝ (Fin 3)),
          ‖dTrial‖ ≤ 2 * ‖zBar - z‖ ∧ τTrial ∈ Set.Ioc (0 : ℝ) 1 ∧
          let zTrial := (1 - τTrial) • zBar + τTrial • (z + dTrial)
          zBarTrial ∈ proxGradMap panocCEPhi panocCEPsi γ zTrial ∧
            ¬ panocGammaDescent panocCEPhi (1 / 4) γ zTrial zBarTrial)) := by rfl

/-- Finite segment predicate: indices `0..N` satisfy `PanocCEValidStep` at consecutive steps. -/
def PanocCEValidSeg (N : ℕ) (pts : ℕ → EuclideanSpace ℝ (Fin 3) × ℝ) : Prop :=
  ∀ i < N, PanocCEValidStep (pts i).1 (pts i).2 (pts (i + 1)).1 (pts (i + 1)).2

/-- Characterization equivalence for `PanocCEValidSeg`. -/
theorem panocCEValidSeg_iff {N : ℕ} {pts : ℕ → EuclideanSpace ℝ (Fin 3) × ℝ} :
    PanocCEValidSeg N pts ↔
      ∀ i < N, PanocCEValidStep (pts i).1 (pts i).2 (pts (i + 1)).1 (pts (i + 1)).2 := by rfl

/-- Concatenate two iterate-stepsize segments at index `N₁`. -/
def panocCEConcatSeg (N₁ : ℕ) (p₁ p₂ : ℕ → EuclideanSpace ℝ (Fin 3) × ℝ) :
    ℕ → EuclideanSpace ℝ (Fin 3) × ℝ :=
  fun i ↦ if i ≤ N₁ then p₁ i else p₂ (i - N₁)

/-- Definitional unfolding of `panocCEConcatSeg`. -/
theorem panocCEConcatSeg_def (N₁ : ℕ) (p₁ p₂ : ℕ → EuclideanSpace ℝ (Fin 3) × ℝ) :
    panocCEConcatSeg N₁ p₁ p₂ = fun i ↦ if i ≤ N₁ then p₁ i else p₂ (i - N₁) := by rfl

/-- Pointwise evaluation of `panocCEConcatSeg`. -/
@[simp]
theorem panocCEConcatSeg_apply (N₁ : ℕ) (p₁ p₂ : ℕ → EuclideanSpace ℝ (Fin 3) × ℝ) (i : ℕ) :
    panocCEConcatSeg N₁ p₁ p₂ i = if i ≤ N₁ then p₁ i else p₂ (i - N₁) := by rfl

/-- Concatenation of two matching valid segments yields a valid segment of length `N₁ + N₂`. -/
theorem panocCEValidSeg_concat {N₁ N₂ : ℕ} {p₁ p₂ : ℕ → EuclideanSpace ℝ (Fin 3) × ℝ}
    (h₁ : PanocCEValidSeg N₁ p₁) (h₂ : PanocCEValidSeg N₂ p₂) (hjoin : p₁ N₁ = p₂ 0) :
    PanocCEValidSeg (N₁ + N₂) (panocCEConcatSeg N₁ p₁ p₂) ∧
      panocCEConcatSeg N₁ p₁ p₂ 0 = p₁ 0 ∧ panocCEConcatSeg N₁ p₁ p₂ (N₁ + N₂) = p₂ N₂ := by
  rw [panocCEValidSeg_iff] at h₁ h₂ ⊢
  refine ⟨fun i hi ↦ ?_, by simp [panocCEConcatSeg_apply], ?_⟩
  · simp only [panocCEConcatSeg_apply]
    by_cases hlt : i < N₁
    · rw [ite_eq_left hlt.le, ite_eq_left (Nat.succ_le_of_lt hlt)]; exact h₁ i hlt
    · by_cases heq : i = N₁
      · subst heq
        rw [ite_eq_left le_rfl, ite_eq_right (by omega), Nat.add_sub_cancel_left, hjoin]
        exact h₂ 0 (by omega)
      · rw [ite_eq_right (by omega), ite_eq_right (by omega),
          show i + 1 - N₁ = (i - N₁) + 1 by omega]
        exact h₂ (i - N₁) (by omega)
  · simp only [panocCEConcatSeg_apply]
    by_cases hN2 : N₂ = 0
    · subst hN2; simp [hjoin]
    · rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]

/-- Universal planar step verification on `z 2 = 0`, allowing a snapping perturbation `-δ e₀`. -/
theorem panocCEValidStep_plane {x y γ γ' δ : ℝ}
    (hγ : 0 < γ) (hγ0 : γ ≤ panocCEGamma0) (hγ' : 0 < γ')
    (hx : 0 < x) (hsq : 4 * γ < ((7 / 8 : ℝ) * x) ^ 2) (hδ0 : 0 ≤ δ)
    (hδle : δ ≤ ‖(WithLp.toLp 2 ![x, y, 0] -
        γ • gradient panocCEPhi (WithLp.toLp 2 ![x, y, 0])) - WithLp.toLp 2 ![x, y, 0]‖)
    (hnext0 : 0 < x - γ * panocCEHx x y - δ)
    (hhalve : γ' = γ ∨ (γ' = γ / 2 ∧
      let z := WithLp.toLp 2 ![x, y, 0]; let zBar := z - γ • gradient panocCEPhi z
      ∃ (dTrial : EuclideanSpace ℝ (Fin 3)) (τTrial : ℝ) (zBarTrial : EuclideanSpace ℝ (Fin 3)),
        ‖dTrial‖ ≤ 2 * ‖zBar - z‖ ∧ τTrial ∈ Set.Ioc (0 : ℝ) 1 ∧
        let zTrial := (1 - τTrial) • zBar + τTrial • (z + dTrial)
        zBarTrial ∈ proxGradMap panocCEPhi panocCEPsi γ zTrial ∧
          ¬ panocGammaDescent panocCEPhi (1 / 4) γ zTrial zBarTrial)) :
    PanocCEValidStep (WithLp.toLp 2 ![x, y, 0]) γ
      (WithLp.toLp 2 ![x - γ * panocCEHx x y - δ, y - γ * panocCEHy x y, 0]) γ' := by
  rw [panocCEValidStep_iff]
  set z := mkZ x y 0
  set zBar := z - γ • gradient panocCEPhi z
  set zNext := mkZ (x - γ * panocCEHx x y - δ) (y - γ * panocCEHy x y) 0
  have hzBar_eq : zBar = mkZ (x - γ * panocCEHx x y) (y - γ * panocCEHy x y) 0 := by
    ext i; dsimp only [zBar]; rw [gradient_panocCEPhi_eq]
    fin_cases i <;> simp [z, panocCEGrad_apply]
  have hzNext_sub : zNext - z = (zBar - z) - δ • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
    ext i; rw [hzBar_eq]; fin_cases i
    · simp [zNext, z, EuclideanSpace.single]; ring
    · simp [zNext, z, EuclideanSpace.single]
    · simp [zNext, z, EuclideanSpace.single]
  have hHx_le : panocCEHx x y ≤ 1500 * x := by
    have h1 := panocCEHx_lip_x y x 0
    rw [show panocCEHx 0 y = 0 by simp [panocCEHx_apply], sub_zero, sub_zero,
      abs_of_nonneg (panocCEHx_nonneg _ _), abs_of_pos hx] at h1
    exact h1
  have hzBar0_ge : (7 / 8 : ℝ) * x ≤ zBar 0 := by
    rw [hzBar_eq]; change (7 / 8 : ℝ) * x ≤ x - γ * panocCEHx x y
    rw [panocCEGamma0_def] at hγ0; nlinarith
  have hzBar0_pos : 0 < zBar 0 := lt_of_lt_of_le (by positivity) hzBar0_ge
  have hzBar_prox : zBar ∈ proxGradMap panocCEPhi panocCEPsi γ z := by
    rw [mem_proxGradMap_iff]
    exact mem_highOrderProxOp_panocCEPsi_self hγ hzBar0_pos (by nlinarith)
  have hγdesc : panocGammaDescent panocCEPhi (1 / 4) γ z zBar := by
    rw [panocGammaDescent_iff]
    have h1 := panocCEPhi_plane_descent (z := z) (w := zBar) rfl (by rw [hzBar_eq]; rfl)
    have hc : (1500 : ℝ) ≤ (1 / 4 : ℝ) / (2 * γ) := by
      rw [le_div_iff₀ (by positivity), panocCEGamma0_def] at *; linarith
    nlinarith [sq_nonneg ‖zBar - z‖]
  have he0_norm : ‖EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).1 0
  have hnorm_next : ‖zNext - z‖ ≤ 2 * ‖zBar - z‖ := by
    rw [hzNext_sub]
    calc ‖(zBar - z) - δ • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖
        ≤ ‖zBar - z‖ + ‖δ • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ := norm_sub_le _ _
      _ = ‖zBar - z‖ + δ := by rw [norm_smul, Real.norm_of_nonneg hδ0, he0_norm, mul_one]
      _ ≤ 2 * ‖zBar - z‖ := by linarith
  have hfbe : (forwardBackwardEnvelope panocCEPhi panocCEPsi γ' zNext).toReal ≤
      (forwardBackwardEnvelope panocCEPhi panocCEPsi γ z).toReal -
        (1 / 4 : ℝ) * ((1 - 1 / 4) / (2 * γ)) * ‖zBar - z‖ ^ 2 := by
    have hnext_le : (forwardBackwardEnvelope panocCEPhi panocCEPsi γ' zNext).toReal ≤
        panocCEPhi zNext + 1 := by
      have h1 := forwardBackwardEnvelope_le panocCEPhi panocCEPsi γ' zNext zNext
      have hpsi : panocCEPsi zNext = ((1 : ℝ) : EReal) := by
        rw [panocCEPsi_apply]; change (if x - γ * panocCEHx x y - δ < -1 then ⊤
          else if x - γ * panocCEHx x y - δ ≤ 0 then _ else (1 : EReal)) = ((1 : ℝ) : EReal)
        rw [ite_eq_right (by linarith), ite_eq_right (not_le.mpr hnext0)]; rfl
      rw [sub_self, inner_zero_right, norm_zero, zero_pow two_ne_zero, zero_div, add_zero,
        add_zero, hpsi, ← EReal.coe_add] at h1
      have hne_bot : forwardBackwardEnvelope panocCEPhi panocCEPsi γ' zNext ≠ ⊥ := by
        rw [forwardBackwardEnvelope_eq_add_highOrderMoreauEnv _ _ hγ'.ne']
        exact EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, highOrderMoreauEnv_two_ne_bot
          isProperPotential_panocCEPsi hγ'
          (by rw [highOrderProxThreshold_panocCEPsi]; exact ENNReal.ofReal_lt_top) _⟩
      exact (EReal.toReal_le_toReal h1 hne_bot (EReal.coe_ne_top _)).trans_eq (EReal.toReal_coe _)
    have hpsi_bar : (panocCEPsi zBar).toReal = 1 := by
      rw [panocCEPsi_apply, ite_eq_right (by linarith), ite_eq_right (not_le.mpr hzBar0_pos)]
      norm_num
    have hfbe_z := toReal_forwardBackwardEnvelope_eq_of_mem_proxGradMap hγ hzBar_prox
    have hsub_bar : zBar - z = -(γ • gradient panocCEPhi z) := by dsimp only [zBar]; abel
    have hnorm_bar : ‖zBar - z‖ = γ * ‖gradient panocCEPhi z‖ := by
      rw [hsub_bar, norm_neg, norm_smul, Real.norm_of_nonneg hγ.le]
    have hinner_bar : ⟪gradient panocCEPhi z, zBar - z⟫ = -γ * ‖gradient panocCEPhi z‖ ^ 2 := by
      rw [hsub_bar, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq]; ring
    have hinner_next : ⟪gradient panocCEPhi z, zNext - z⟫ ≤ -γ * ‖gradient panocCEPhi z‖ ^ 2 := by
      rw [hzNext_sub, inner_sub_right, hinner_bar, inner_smul_right,
        EuclideanSpace.inner_single_right, one_mul, conj_trivial]
      have h0 : 0 ≤ (gradient panocCEPhi z) 0 := by
        rw [gradient_panocCEPhi_eq, panocCEGrad_apply]
        change 0 ≤ panocCEHx (z 0) (z 1)
        exact panocCEHx_nonneg _ _
      nlinarith
    have hphi_next := panocCEPhi_plane_descent (z := z) (w := zNext) rfl rfl
    have hquad_next :
        1500 * ‖zNext - z‖ ^ 2 ≤ (1 / 4 : ℝ) * γ * ‖gradient panocCEPhi z‖ ^ 2 := by
      have hnsq : ‖zNext - z‖ ^ 2 ≤ 4 * ‖zBar - z‖ ^ 2 := by
        nlinarith [norm_nonneg (zNext - z), norm_nonneg (zBar - z)]
      rw [hnorm_bar, mul_pow] at hnsq
      rw [panocCEGamma0_def] at hγ0; nlinarith [sq_nonneg ‖gradient panocCEPhi z‖]
    rw [hfbe_z, hpsi_bar, hinner_bar, hnorm_bar,
      show (1 / (2 * γ)) * (γ * ‖gradient panocCEPhi z‖) ^ 2 =
        (1 / 2 : ℝ) * γ * ‖gradient panocCEPhi z‖ ^ 2 by field_simp [hγ.ne'],
      show (1 / 4 : ℝ) * ((1 - 1 / 4) / (2 * γ)) * (γ * ‖gradient panocCEPhi z‖) ^ 2 =
        (3 / 32 : ℝ) * γ * ‖gradient panocCEPhi z‖ ^ 2 by field_simp [hγ.ne']; ring]
    nlinarith [sq_nonneg ‖gradient panocCEPhi z‖]
  exact ⟨hγ, hγ', hzBar_prox, hγdesc, hnorm_next, hfbe, hhalve⟩

private lemma arctan_sub_le_of_nonneg {y y' : ℝ} (hy : 0 ≤ y) (hle : y ≤ y') :
    Real.arctan y' - Real.arctan y ≤ (1 / (1 + y ^ 2)) * (y' - y) := by
  have hmv := (convex_Ici y).norm_image_sub_le_of_norm_deriv_le (C := 1 / (1 + y ^ 2))
    (fun t _ ↦ (Real.hasDerivAt_arctan t).differentiableAt)
    (fun t ht ↦ by
      rw [(Real.hasDerivAt_arctan t).deriv, Real.norm_eq_abs, abs_of_pos (by positivity)]
      have ht' : y ≤ t := ht
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith))
    (Set.mem_Ici.mpr le_rfl) hle
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle)] at hmv
  exact (le_abs_self _).trans hmv

private lemma halving_quad_gain {γ y u y' u' : ℝ} (hγ : 0 < γ) (hu : 0 < u) (hy4 : 4 ≤ y)
    (hyγ : 10 / γ ≤ y) (hγuy : γ * u * y < 1) (hy' : y' = y + u - γ * u ^ 2 * y)
    (hu' : u' = u * (1 - γ * y ^ 2)) :
    u ^ 2 / γ + (1 / 2 : ℝ) * u ^ 2 * y ^ 2 < (1 / 2 : ℝ) * u' ^ 2 * y' ^ 2 ∧ y < y' := by
  have hy_lt : y < y' := by
    have hpos : 0 < u * (1 - γ * u * y) := mul_pos hu (sub_pos.mpr hγuy)
    linarith [show y' = y + u * (1 - γ * u * y) by rw [hy']; ring]
  have hy'sq : y ^ 2 ≤ y' ^ 2 := by nlinarith
  have h10 : 10 ≤ γ * y := by rwa [div_le_iff₀ hγ, mul_comm] at hyγ
  have hA : 40 ≤ γ * y ^ 2 := by nlinarith
  have hu'sq : (1 / 4 : ℝ) * u ^ 2 * γ ^ 2 * y ^ 4 ≤ u' ^ 2 := by
    have hsq1 : ((1 / 2 : ℝ) * (γ * y ^ 2)) ^ 2 ≤ (1 - γ * y ^ 2) ^ 2 := by nlinarith
    calc (1 / 4 : ℝ) * u ^ 2 * γ ^ 2 * y ^ 4
        = u ^ 2 * ((1 / 2 : ℝ) * (γ * y ^ 2)) ^ 2 := by ring
      _ ≤ u ^ 2 * (1 - γ * y ^ 2) ^ 2 := mul_le_mul_of_nonneg_left hsq1 (sq_nonneg u)
      _ = u' ^ 2 := by rw [hu']; ring
  have hpoly : (1 / 8 : ℝ) * u ^ 2 * γ ^ 2 * y ^ 6 ≤ (1 / 2 : ℝ) * u' ^ 2 * y' ^ 2 := by
    have h1 := mul_le_mul hu'sq hy'sq (sq_nonneg y) (sq_nonneg u')
    linarith
  have hpos_br : (1 / 2 : ℝ) * y ^ 2 + 1 / γ < (1 / 8 : ℝ) * γ ^ 2 * y ^ 6 := by
    set A := γ * y ^ 2
    have hA3 : 4 * A + 8 < A ^ 3 := by nlinarith [sq_nonneg A]
    have hmul := (div_lt_div_iff_of_pos_right (show 0 < 8 * γ by positivity)).mpr hA3
    have hl : (4 * A + 8) / (8 * γ) = (1 / 2 : ℝ) * y ^ 2 + 1 / γ := by
      dsimp [A]; field_simp [hγ.ne']; ring
    have hr : A ^ 3 / (8 * γ) = (1 / 8 : ℝ) * γ ^ 2 * y ^ 6 := by
      dsimp [A]; field_simp [hγ.ne']
    linarith
  have hstrict : u ^ 2 * ((1 / 2 : ℝ) * y ^ 2 + 1 / γ) <
      u ^ 2 * ((1 / 8 : ℝ) * γ ^ 2 * y ^ 6) :=
    mul_lt_mul_of_pos_left hpos_br (sq_pos_of_pos hu)
  have hlhs : u ^ 2 * ((1 / 2 : ℝ) * y ^ 2 + 1 / γ) = u ^ 2 / γ + (1 / 2 : ℝ) * u ^ 2 * y ^ 2 := by
    ring
  have hrhs : u ^ 2 * ((1 / 8 : ℝ) * γ ^ 2 * y ^ 6) = (1 / 8 : ℝ) * u ^ 2 * γ ^ 2 * y ^ 6 := by
    ring
  exact ⟨by linarith, hy_lt⟩

/-- Out-of-plane trial point triggering `γ`-halving at `xOut m` once `y ≥ max 4 (10 / γ)`. -/
theorem panocCE_halving_trial {m : ℕ} {y γ : ℝ} (hγ : 0 < γ) (hγ0 : γ ≤ panocCEGamma0)
    (hsq : 4 * γ < (panocCEXOut m) ^ 2) (hy4 : 4 ≤ y) (hyγ : 10 / γ ≤ y) :
    let z := WithLp.toLp 2 ![panocCEXOut m, y, (0 : ℝ)]
    let zBar := z - γ • gradient panocCEPhi z
    ∃ (dTrial : EuclideanSpace ℝ (Fin 3)) (τTrial : ℝ) (zBarTrial : EuclideanSpace ℝ (Fin 3)),
      ‖dTrial‖ ≤ 2 * ‖zBar - z‖ ∧ τTrial ∈ Set.Ioc (0 : ℝ) 1 ∧
      let zTrial := (1 - τTrial) • zBar + τTrial • (z + dTrial)
      zBarTrial ∈ proxGradMap panocCEPhi panocCEPsi γ zTrial ∧
        ¬ panocGammaDescent panocCEPhi (1 / 4) γ zTrial zBarTrial := by
  intro z zBar
  set x : ℝ := panocCEXOut m
  have hx : 0 < x := panocCEXOut_pos m
  have hxinv : x⁻¹ = (m : ℝ) + 5 / 4 := by dsimp [x]; rw [panocCEXOut_apply, one_div, inv_inv]
  have hHx : ∀ t : ℝ, panocCEHx x t = 0 := fun t ↦ by
    rw [panocCEHx_apply, ite_eq_right (not_le.mpr hx), hxinv,
      (panocCE_sin_cos_add_five_fourths m).2.1]
    ring
  have hHy : panocCEHy x y = -(1 / 2 : ℝ) * Real.exp (-x⁻¹) * panocCEQ0 / (1 + y ^ 2) := by
    rw [panocCEHy_apply, ite_eq_right (not_le.mpr hx), hxinv, panocCEQ_add_five_fourths]
  have hHy_neg : panocCEHy x y < 0 := by
    rw [hHy]; have := panocCEQ0_pos; have := Real.exp_pos (-x⁻¹)
    exact div_neg_of_neg_of_pos (by nlinarith) (by positivity)
  have hz0 : z 0 = x := rfl
  have hz1 : z 1 = y := rfl
  have hz2 : z 2 = 0 := rfl
  set u : ℝ := ‖zBar - z‖
  have hu_eq : u = -(γ * panocCEHy x y) := by
    have hsub : zBar - z = -(γ • gradient panocCEPhi z) := by dsimp only [zBar]; abel
    have hg0 : (panocCEGrad z) 0 = 0 := by
      rw [panocCEGrad_apply]; change panocCEHx (z 0) (z 1) = 0; rw [hz0, hz1, hHx y]
    have hg1 : (panocCEGrad z) 1 = panocCEHy x y := by
      rw [panocCEGrad_apply]; change panocCEHy (z 0) (z 1) + (z 2) ^ 2 * z 1 = _
      rw [hz0, hz1, hz2]; ring
    have hg2 : (panocCEGrad z) 2 = 0 := by
      rw [panocCEGrad_apply]; change z 2 * (z 1) ^ 2 = 0; rw [hz2]; ring
    have hsq_u : u ^ 2 = (-(γ * panocCEHy x y)) ^ 2 := by
      dsimp only [u]; rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg hγ.le, mul_pow,
        PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three, gradient_panocCEPhi_eq]
      change γ ^ 2 * (|panocCEGrad z 0| ^ 2 + |panocCEGrad z 1| ^ 2 + |panocCEGrad z 2| ^ 2) = _
      rw [hg0, hg1, hg2, abs_zero, zero_pow two_ne_zero, zero_add, add_zero, sq_abs]; ring
    have hu_nn : 0 ≤ u := norm_nonneg _
    have hr_nn : 0 ≤ -(γ * panocCEHy x y) := by nlinarith
    nlinarith
  have hu_pos : 0 < u := by rw [hu_eq]; nlinarith
  have hu_le : u ≤ γ / (8 * y ^ 2) := by
    have h1 := abs_panocCEHy_le_div x y
    rw [abs_of_neg hHy_neg] at h1
    have h2 : (1 / 8 : ℝ) / (1 + y ^ 2) ≤ 1 / (8 * y ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    calc u = γ * (-panocCEHy x y) := by linarith [hu_eq]
      _ ≤ γ * (1 / (8 * y ^ 2)) := mul_le_mul_of_nonneg_left (h1.trans h2) hγ.le
      _ = γ / (8 * y ^ 2) := by ring
  let dTrial : EuclideanSpace ℝ (Fin 3) := u • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  let zTrial : EuclideanSpace ℝ (Fin 3) := (1 - (1 : ℝ)) • zBar + (1 : ℝ) • (z + dTrial)
  let zBarTrial : EuclideanSpace ℝ (Fin 3) := zTrial - γ • gradient panocCEPhi zTrial
  have hzT : zTrial = mkZ x y u := by
    ext i; dsimp only [zTrial, z, dTrial]; fin_cases i <;> simp [x, EuclideanSpace.single]
  have hzT0 : zTrial 0 = x := by rw [hzT]; rfl
  have hzT1 : zTrial 1 = y := by rw [hzT]; rfl
  have hzT2 : zTrial 2 = u := by rw [hzT]; rfl
  refine ⟨dTrial, 1, zBarTrial, ?_, ⟨zero_lt_one, le_rfl⟩, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg hu_pos.le,
      (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).1 2, mul_one]
    linarith [norm_nonneg (zBar - z)]
  · have hzBT0 : zBarTrial 0 = x := by
      dsimp only [zBarTrial]; rw [gradient_panocCEPhi_eq, panocCEGrad_apply]
      change zTrial 0 - γ * panocCEHx (zTrial 0) (zTrial 1) = x
      rw [hzT0, hzT1, hHx y]; ring
    change zBarTrial ∈ proxGradMap panocCEPhi panocCEPsi γ zTrial
    rw [mem_proxGradMap_iff]
    exact mem_highOrderProxOp_panocCEPsi_self hγ (hzBT0.symm ▸ hx) (hzBT0.symm ▸ hsq)
  · set y' : ℝ := y + u - γ * u ^ 2 * y
    set u' : ℝ := u * (1 - γ * y ^ 2)
    have hzBT : zBarTrial = mkZ x y' u' := by
      ext i; dsimp only [zBarTrial]; rw [gradient_panocCEPhi_eq, panocCEGrad_apply]
      fin_cases i
      · change zTrial 0 - γ * panocCEHx (zTrial 0) (zTrial 1) = x
        rw [hzT0, hzT1, hHx y]; ring
      · change zTrial 1 - γ * (panocCEHy (zTrial 0) (zTrial 1) + (zTrial 2) ^ 2 * zTrial 1) = y'
        rw [hzT0, hzT1, hzT2]; dsimp only [y']; linarith [hu_eq]
      · change zTrial 2 - γ * (zTrial 2 * (zTrial 1) ^ 2) = u'
        rw [hzT1, hzT2]; dsimp only [u']; ring
    have hγuy : γ * u * y < 1 := by
      have h1 : γ * u * y ≤ γ ^ 2 / (8 * y) := by
        calc γ * u * y ≤ γ * (γ / (8 * y ^ 2)) * y :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu_le hγ.le) (by linarith)
          _ = γ ^ 2 / (8 * y) := by field_simp [show y ≠ 0 by linarith]
      have h2 : γ ^ 2 / (8 * y) < 1 := by
        rw [div_lt_one (by linarith), panocCEGamma0_def] at *; nlinarith
      linarith
    obtain ⟨hpoly_gain, hy_lt⟩ :=
      halving_quad_gain hγ hu_pos hy4 hyγ hγuy rfl rfl
    have hy'_sub : y' - y ≤ u := by
      have hnn : 0 ≤ γ * u ^ 2 * y := by positivity
      dsimp only [y']; linarith
    have hH_diff : panocCEH x y' - panocCEH x y ≥ -u ^ 2 / γ := by
      rw [panocCEH_apply, panocCEH_apply, ite_eq_right (not_le.mpr hx),
        ite_eq_right (not_le.mpr hx),
        show Real.exp (-x⁻¹) * (panocCEF0 x⁻¹ - (1 / 2 : ℝ) * panocCEQ x⁻¹ * Real.arctan y') -
          Real.exp (-x⁻¹) * (panocCEF0 x⁻¹ - (1 / 2 : ℝ) * panocCEQ x⁻¹ * Real.arctan y) =
          -((1 / 2 : ℝ) * Real.exp (-x⁻¹) * panocCEQ0) * (Real.arctan y' - Real.arctan y) by
            rw [hxinv, panocCEQ_add_five_fourths]; ring]
      have harc := arctan_sub_le_of_nonneg (by linarith) hy_lt.le
      have hcoeff : 0 < (1 / 2 : ℝ) * Real.exp (-x⁻¹) * panocCEQ0 :=
        mul_pos (mul_pos (by norm_num) (Real.exp_pos _)) panocCEQ0_pos
      have h1 : -((1 / 2 : ℝ) * Real.exp (-x⁻¹) * panocCEQ0) * (Real.arctan y' - Real.arctan y) ≥
          panocCEHy x y * (y' - y) := by
        rw [hHy]; have := mul_le_mul_of_nonneg_left harc hcoeff.le
        have : (1 / 2 : ℝ) * Real.exp (-x⁻¹) * panocCEQ0 * ((1 / (1 + y ^ 2)) * (y' - y)) =
            -((-(1 / 2 : ℝ) * Real.exp (-x⁻¹) * panocCEQ0 / (1 + y ^ 2)) * (y' - y)) := by ring
        linarith
      have h2 := mul_le_mul_of_nonpos_left hy'_sub hHy_neg.le
      have h3 : panocCEHy x y * u = -u ^ 2 / γ := by
        rw [show panocCEHy x y = -u / γ by rw [eq_div_iff hγ.ne']; linarith [hu_eq]]; ring
      linarith
    have hphi_gt : panocCEPhi zTrial < panocCEPhi zBarTrial := by
      rw [panocCEPhi_apply, panocCEPhi_apply, hzT, hzBT]
      change panocCEH x y + (1 / 2 : ℝ) * u ^ 2 * y ^ 2 <
        panocCEH x y' + (1 / 2 : ℝ) * u' ^ 2 * y' ^ 2
      linarith [hH_diff, hpoly_gain, show -u ^ 2 / γ = -(u ^ 2 / γ) by ring]
    change ¬ panocGammaDescent panocCEPhi (1 / 4) γ zTrial zBarTrial
    rw [panocGammaDescent_iff, not_le]
    have hsub_t : zBarTrial - zTrial = -(γ • gradient panocCEPhi zTrial) := by
      dsimp only [zBarTrial]; abel
    have hrhs : ⟪gradient panocCEPhi zTrial, zBarTrial - zTrial⟫ +
        ((1 / 4 : ℝ) / (2 * γ)) * ‖zBarTrial - zTrial‖ ^ 2 ≤ 0 := by
      rw [hsub_t, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq, norm_neg,
        norm_smul, Real.norm_of_nonneg hγ.le]
      set gnorm := ‖gradient panocCEPhi zTrial‖
      have hrew : ((1 / 4 : ℝ) / (2 * γ)) * (γ * gnorm) ^ 2 = (1 / 8 : ℝ) * γ * gnorm ^ 2 := by
        field_simp [hγ.ne']; ring
      rw [hrew]
      have hnn : 0 ≤ γ * gnorm ^ 2 := mul_nonneg hγ.le (sq_nonneg gnorm)
      linarith
    linarith [hphi_gt, hrhs]

/-- No-overshoot lemma across zero-drift `x`-lanes: if `panocCEHx xTarget y = 0` and
`xTarget < x`, then `xTarget < x - γ * panocCEHx x y`. -/
theorem panocCEStep_no_overshoot {xTarget x y γ : ℝ} (hγ : 0 < γ) (hγ0 : γ ≤ panocCEGamma0)
    (h0 : panocCEHx xTarget y = 0) (hlt : xTarget < x) :
    xTarget < x - γ * panocCEHx x y := by
  have hlip := panocCEHx_lip_x y x xTarget
  rw [h0, sub_zero, abs_of_nonneg (panocCEHx_nonneg _ _), abs_of_pos (sub_pos.mpr hlt)] at hlip
  rw [panocCEGamma0_def] at hγ0; nlinarith

end StepAndHalving

/-! ### 4. Outward-Lane, Halving-Step, and Return-Lane Orbit Segments -/

section LaneSegments

/-- Outward lane on `x = panocCEXOut m`: reaches `yA ≥ max 4 (10 / γ_m)` with constant
stepsize `γ_m`. -/
theorem panocCE_outward_lane_seg (m : ℕ) (y₀ : ℝ) :
    ∃ (N : ℕ) (pts : ℕ → EuclideanSpace ℝ (Fin 3) × ℝ) (yA : ℝ),
      pts 0 = (WithLp.toLp 2 ![panocCEXOut m, y₀, 0], panocCEGammaSeq m) ∧
      pts N = (WithLp.toLp 2 ![panocCEXOut m, yA, 0], panocCEGammaSeq m) ∧
      PanocCEValidSeg N pts ∧
      (∀ i ≤ N, (pts i).2 = panocCEGammaSeq m) ∧
      max 4 (10 / panocCEGammaSeq m) ≤ yA := by
  set γ := panocCEGammaSeq m; set x := panocCEXOut m; set R := max 4 (10 / γ)
  have hγ : 0 < γ := panocCEGammaSeq_pos m; have hx : 0 < x := panocCEXOut_pos m
  have hxinv : x⁻¹ = (m : ℝ) + 5 / 4 := by dsimp [x]; rw [panocCEXOut_apply, one_div, inv_inv]
  have hHx : ∀ y, panocCEHx x y = 0 := fun y ↦ by
    rw [panocCEHx_apply, ite_eq_right (not_le.mpr hx), hxinv,
      (panocCE_sin_cos_add_five_fourths m).2.1]
    ring
  have hHy : ∀ y, -panocCEHy x y = (1 / 2 : ℝ) * Real.exp (-x⁻¹) * panocCEQ0 / (1 + y ^ 2) :=
    fun y ↦ by rw [panocCEHy_apply, ite_eq_right (not_le.mpr hx), hxinv, panocCEQ_add_five_fourths]
               ring
  let yOrb : ℕ → ℝ := fun k ↦ Nat.rec y₀ (fun _ y ↦ y - γ * panocCEHy x y) k
  have hy_step : ∀ k, yOrb (k + 1) = yOrb k + γ * (-panocCEHy x (yOrb k)) := fun k ↦ by
    change yOrb k - γ * panocCEHy x (yOrb k) = _; ring
  have hy_mono : ∀ k, y₀ ≤ yOrb k := fun k ↦ by
    induction k with
    | zero => exact le_rfl
    | succ n ih =>
      rw [hy_step, hHy]
      have : 0 < γ * ((1 / 2 : ℝ) * Real.exp (-x⁻¹) * panocCEQ0 / (1 + (yOrb n) ^ 2)) :=
        mul_pos hγ (div_pos (mul_pos (mul_pos (by norm_num) (Real.exp_pos _)) panocCEQ0_pos)
          (by positivity))
      linarith
  have hex : ∃ N, R ≤ yOrb N := by
    classical
    by_contra hall; push Not at hall
    set M := max |y₀| R
    set c := γ * ((1 / 2 : ℝ) * Real.exp (-x⁻¹) * panocCEQ0 / (1 + M ^ 2))
    have hc : 0 < c := mul_pos hγ (div_pos
      (mul_pos (mul_pos (by norm_num) (Real.exp_pos _)) panocCEQ0_pos) (by positivity))
    have hlb : ∀ k : ℕ, y₀ + (k : ℝ) * c ≤ yOrb k := fun k ↦ by
      induction k with
      | zero => simp [yOrb]
      | succ n ih =>
        push_cast; rw [hy_step, hHy]
        have habs : |yOrb n| ≤ M := abs_le.mpr
          ⟨by linarith [hy_mono n, neg_le_abs y₀, le_max_left |y₀| R],
            by linarith [hall n, le_max_right |y₀| R]⟩
        have hsq : (yOrb n) ^ 2 ≤ M ^ 2 := by
          rw [← sq_abs (yOrb n)]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
        have hge : c ≤ γ * ((1 / 2 : ℝ) * Real.exp (-x⁻¹) * panocCEQ0 / (1 + (yOrb n) ^ 2)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left
            (mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le) panocCEQ0_pos.le)
            (by positivity) (by linarith)) hγ.le
        linarith
    obtain ⟨K, hK⟩ := exists_nat_gt ((R - y₀) / c)
    linarith [(div_lt_iff₀ hc).mp hK, hlb K, hall K]
  obtain ⟨N, hN⟩ := hex
  refine ⟨N, fun k ↦ (WithLp.toLp 2 ![x, yOrb k, 0], γ), yOrb N, rfl, rfl, ?_, fun _ _ ↦ rfl, hN⟩
  rw [panocCEValidSeg_iff]; intro i _
  have hsq : 4 * γ < ((7 / 8 : ℝ) * x) ^ 2 := (four_mul_panocCEGammaSeq_lt_sq m).trans (by
    have := (panocCEXOut_succ_lt_panocCEXIn m).trans (panocCEXIn_lt_panocCEXOut m)
    have := panocCEXOut_pos (m + 1); nlinarith)
  have hst := panocCEValidStep_plane (x := x) (y := yOrb i) (γ := γ) (γ' := γ) (δ := 0)
    hγ (panocCEGammaSeq_le_gamma0 m) hγ hx hsq le_rfl (norm_nonneg _)
    (by rw [hHx, mul_zero, sub_zero, sub_zero]; exact hx) (Or.inl rfl)
  simpa only [hHx, mul_zero, sub_zero] using hst

/-- Single halving step on `x = panocCEXOut m` starting at `yA ≥ max 4 (10 / γ_m)`: halves
stepsize from `γ_m` to `γ_{m+1}` with positive `yB`. -/
theorem panocCE_halving_step_seg (m : ℕ) {yA : ℝ}
    (hR : max 4 (10 / panocCEGammaSeq m) ≤ yA) :
    ∃ (pts : ℕ → EuclideanSpace ℝ (Fin 3) × ℝ) (yB : ℝ),
      pts 0 = (WithLp.toLp 2 ![panocCEXOut m, yA, 0], panocCEGammaSeq m) ∧
      pts 1 = (WithLp.toLp 2 ![panocCEXOut m, yB, 0], panocCEGammaSeq (m + 1)) ∧
      PanocCEValidSeg 1 pts ∧
      (∀ i ≤ 1, (pts i).2 = panocCEGammaSeq m ∨ (pts i).2 = panocCEGammaSeq (m + 1)) ∧
      0 < yB := by
  set γ := panocCEGammaSeq m; set γ' := panocCEGammaSeq (m + 1); set x := panocCEXOut m
  have hγ : 0 < γ := panocCEGammaSeq_pos m; have hγ' : 0 < γ' := panocCEGammaSeq_pos (m + 1)
  have hx : 0 < x := panocCEXOut_pos m
  have hxinv : x⁻¹ = (m : ℝ) + 5 / 4 := by dsimp [x]; rw [panocCEXOut_apply, one_div, inv_inv]
  have hHx : panocCEHx x yA = 0 := by
    rw [panocCEHx_apply, ite_eq_right (not_le.mpr hx), hxinv,
      (panocCE_sin_cos_add_five_fourths m).2.1]
    ring
  have hHy_neg : panocCEHy x yA < 0 := by
    rw [panocCEHy_apply, ite_eq_right (not_le.mpr hx), hxinv, panocCEQ_add_five_fourths]
    have := panocCEQ0_pos; have := Real.exp_pos (-((m : ℝ) + 5 / 4))
    exact div_neg_of_neg_of_pos (by nlinarith) (by positivity)
  set yB := yA - γ * panocCEHy x yA
  refine ⟨fun i ↦ if i = 0 then (WithLp.toLp 2 ![x, yA, 0], γ)
      else (WithLp.toLp 2 ![x, yB, 0], γ'),
    yB, rfl, rfl, ?_, fun i _ ↦ by by_cases h : i = 0 <;> simp [h],
    by nlinarith [le_max_left 4 (10 / γ)]⟩
  rw [panocCEValidSeg_iff]; intro i hi
  have hi0 : i = 0 := by omega
  subst hi0
  have hsq : 4 * γ < ((7 / 8 : ℝ) * x) ^ 2 := (four_mul_panocCEGammaSeq_lt_sq m).trans (by
    have := (panocCEXOut_succ_lt_panocCEXIn m).trans (panocCEXIn_lt_panocCEXOut m)
    have := panocCEXOut_pos (m + 1); nlinarith)
  have hht := panocCE_halving_trial (m := m) (y := yA) (γ := γ) hγ
    (panocCEGammaSeq_le_gamma0 m) (by nlinarith) ((le_max_left _ _).trans hR)
    ((le_max_right _ _).trans hR)
  have hst := panocCEValidStep_plane (x := x) (y := yA) (γ := γ) (γ' := γ') (δ := 0)
    hγ (panocCEGammaSeq_le_gamma0 m) hγ' hx hsq le_rfl (norm_nonneg _)
    (by rw [hHx, mul_zero, sub_zero, sub_zero]; exact hx)
    (Or.inr ⟨panocCEGammaSeq_succ m, hht⟩)
  dsimp only; rw [ite_eq_left (rfl : (0 : ℕ) = 0), ite_eq_right (Nat.succ_ne_zero 0)]
  simpa only [hHx, mul_zero, sub_zero] using hst

/-- Return lane on `x = panocCEXIn m` with constant stepsize `γ_{m+1}`: descends monotonically
in `y` until reaching `yEnd ≤ 0` in bounded vertical steps `|Δy| ≤ γ_{m+1}`. -/
theorem panocCE_return_lane_seg (m : ℕ) (y₀ : ℝ) :
    ∃ (N : ℕ) (pts : ℕ → EuclideanSpace ℝ (Fin 3) × ℝ) (yEnd : ℝ),
      pts 0 = (WithLp.toLp 2 ![panocCEXIn m, y₀, 0], panocCEGammaSeq (m + 1)) ∧
      pts N = (WithLp.toLp 2 ![panocCEXIn m, yEnd, 0], panocCEGammaSeq (m + 1)) ∧
      PanocCEValidSeg N pts ∧
      (∀ i ≤ N, (pts i).2 = panocCEGammaSeq (m + 1) ∧
        (pts i).1 0 = panocCEXIn m ∧ (pts i).1 2 = 0) ∧
      (∀ i < N, |(pts (i + 1)).1 1 - (pts i).1 1| ≤ panocCEGammaSeq (m + 1)) ∧
      yEnd ≤ 0 := by
  set γ := panocCEGammaSeq (m + 1); set x := panocCEXIn m
  have hγ : 0 < γ := panocCEGammaSeq_pos (m + 1); have hx : 0 < x := panocCEXIn_pos m
  have hxinv : x⁻¹ = (m : ℝ) + 7 / 4 := by dsimp [x]; rw [panocCEXIn_apply, one_div, inv_inv]
  have hHx : ∀ y, panocCEHx x y = 0 := fun y ↦ by
    rw [panocCEHx_apply, ite_eq_right (not_le.mpr hx), hxinv,
      (panocCE_sin_cos_add_seven_fourths m).2.1]
    ring
  have hHy : ∀ y, panocCEHy x y = (1 / 2 : ℝ) * Real.exp (-x⁻¹) * panocCEQ0 / (1 + y ^ 2) :=
    fun y ↦ by
      rw [panocCEHy_apply, ite_eq_right (not_le.mpr hx), hxinv, panocCEQ_add_seven_fourths]; ring
  let yOrb : ℕ → ℝ := fun k ↦ Nat.rec y₀ (fun _ y ↦ y - γ * panocCEHy x y) k
  have hy_anti : ∀ k, yOrb k ≤ y₀ := fun k ↦ by
    induction k with
    | zero => exact le_rfl
    | succ n ih =>
      change yOrb n - γ * panocCEHy x (yOrb n) ≤ y₀; rw [hHy]
      have : 0 < γ * ((1 / 2 : ℝ) * Real.exp (-x⁻¹) * panocCEQ0 / (1 + (yOrb n) ^ 2)) :=
        mul_pos hγ (div_pos (mul_pos (mul_pos (by norm_num) (Real.exp_pos _)) panocCEQ0_pos)
          (by positivity))
      linarith
  have hex : ∃ N, yOrb N ≤ 0 := by
    classical
    by_contra hall; push Not at hall
    set M := max y₀ 0
    set c := γ * ((1 / 2 : ℝ) * Real.exp (-x⁻¹) * panocCEQ0 / (1 + M ^ 2))
    have hc : 0 < c := mul_pos hγ (div_pos
      (mul_pos (mul_pos (by norm_num) (Real.exp_pos _)) panocCEQ0_pos) (by positivity))
    have hub : ∀ k : ℕ, yOrb k ≤ y₀ - (k : ℝ) * c := fun k ↦ by
      induction k with
      | zero => simp [yOrb]
      | succ n ih =>
        push_cast; change yOrb n - γ * panocCEHy x (yOrb n) ≤ _; rw [hHy]
        have hsq : (yOrb n) ^ 2 ≤ M ^ 2 :=
          pow_le_pow_left₀ (hall n).le ((hy_anti n).trans (le_max_left _ _)) 2
        have hge : c ≤ γ * ((1 / 2 : ℝ) * Real.exp (-x⁻¹) * panocCEQ0 / (1 + (yOrb n) ^ 2)) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left
            (mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le) panocCEQ0_pos.le)
            (by positivity) (by linarith)) hγ.le
        linarith
    obtain ⟨K, hK⟩ := exists_nat_gt (y₀ / c)
    linarith [(div_lt_iff₀ hc).mp hK, hub K, hall K]
  obtain ⟨N, hN⟩ := hex
  refine ⟨N, fun k ↦ (WithLp.toLp 2 ![x, yOrb k, 0], γ), yOrb N, rfl, rfl, ?_,
    fun _ _ ↦ ⟨rfl, rfl, rfl⟩, fun i _ ↦ ?_, hN⟩
  · rw [panocCEValidSeg_iff]; intro i _
    have hsq : 4 * γ < ((7 / 8 : ℝ) * x) ^ 2 := by
      have h1 := four_mul_panocCEGammaSeq_lt_sq m
      have h2 : γ < panocCEGammaSeq m := by
        dsimp [γ]; rw [panocCEGammaSeq_succ]; linarith [panocCEGammaSeq_pos m]
      have := panocCEXOut_succ_lt_panocCEXIn m; have := panocCEXOut_pos (m + 1); nlinarith
    have hst := panocCEValidStep_plane (x := x) (y := yOrb i) (γ := γ) (γ' := γ) (δ := 0)
      hγ (panocCEGammaSeq_le_gamma0 (m + 1)) hγ hx hsq le_rfl (norm_nonneg _)
      (by rw [hHx, mul_zero, sub_zero, sub_zero]; exact hx) (Or.inl rfl)
    simpa only [hHx, mul_zero, sub_zero] using hst
  · change |yOrb i - γ * panocCEHy x (yOrb i) - yOrb i| ≤ γ
    rw [show yOrb i - γ * panocCEHy x (yOrb i) - yOrb i = -(γ * panocCEHy x (yOrb i)) by ring,
      abs_neg, abs_mul, abs_of_pos hγ]
    nlinarith [abs_panocCEHy_le_one_div_eight x (yOrb i)]

end LaneSegments

end Papers.arxiv_2203_05276
