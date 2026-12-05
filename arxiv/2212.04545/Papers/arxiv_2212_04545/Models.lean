module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F Rousse, M Carlsson, M Ogren, B Kalischer
   Wellander, "The role of super-spreaders in modeling of SARS-CoV-2", arXiv:2212.04545 (v1),
   https://arxiv.org/abs/2212.04545, DOI: https://doi.org/10.1016/j.idm.2022.10.003. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fintype.Perm
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Deterministic SEIR, Hypergeometric Sampling, and Agent-Based Epidemic Models

Formalizes the deterministic continuous and discrete-time SEIR equations, the geometric infectious
duration identity, the exact hypergeometric sampling distribution and its first two moments, and
Agent-Based Models 1 and 2 from F. Rousse, M. Carlsson, M. Ögren, and B. Kalischer Wellander,
*The role of super-spreaders in modeling of SARS-CoV-2* (`arXiv:2212.04545v1`).

## Main declarations

- `Papers.arxiv_2212_04545.Compartment`: SEIR compartment states `S`, `E`, `I`, `R`.
- `Papers.arxiv_2212_04545.discreteSEIR`, `sDet`, `eDet`, `iDet`, `rDet`: discrete-time
  deterministic SEIR system and conservation/invariant-region theorems.
- `Papers.arxiv_2212_04545.IsContinuousSEIR`: continuous-time deterministic SEIR ODE system.
- `Papers.arxiv_2212_04545.infectiousDurationPMF`, `expected_infectiousDuration`,
  `expected_secondary_contacts`: geometric infectious period and total contact expectation.
- `Papers.arxiv_2212_04545.hypergeomPMF`, `hypergeom_mean`, `hypergeom_variance`: exact
  hypergeometric distribution and its mean and variance.
- `Papers.arxiv_2212_04545.abmState`, `sFrac`, `eFrac`, `iFrac`, `rFrac`, `pIntensity`,
  `nContactsFrac`: Agent-Based Model 1 dynamics and compartment balance identities.
- `Papers.arxiv_2212_04545.RenewalState`, `abm2Step`: Agent-Based Model 2 (renewal /
  age-of-infection model) and total population conservation.

## Source correspondence

- `Stochastic_SEIR_IDM_final.tex` (`arXiv:2212.04545v1`):
  - Section 2.2, `\eqref{eq:seir}`: `IsContinuousSEIR`,
    `isContinuousSEIR_deriv_sum_eq_zero`.
  - Section 2.2, `\eqref{andorra}` & Appendix A.2:
    `infectiousDurationPMF`, `expected_infectiousDuration`, `expected_secondary_contacts`.
  - Appendix A.3: `RenewalState`, `abm2Step`, `abm2Count_sum_eq_N`.
  - Appendix A.4, `\eqref{eq:seir2}`: `discreteSEIR`, `sDet`, `eDet`,
    `iDet`, `rDet`, `discreteSEIR_sum_eq_one`, `discreteSEIR_mem_Icc`.
  - Appendix A.4, `\eqref{i9}`, `\eqref{santamarta}`, `\eqref{pdef}`,
    `\eqref{pdeff}`: `abmState`, `pIntensity`, `nContactsFrac`, `hypergeomPMF`,
    `hypergeom_mean`, `hypergeom_variance`.

## Formalization Notes

None for the definitions and identities in this module.
-/

@[expose] public section

open Finset BigOperators

namespace Papers.arxiv_2212_04545

/-! ### Compartment States and Deterministic SEIR Models -/

/-- Epidemic compartment states in the SEIR model: Susceptible (`S`), Exposed (`E`),
Infective (`I`), and Recovered (`R`). -/
inductive Compartment : Type
  | S
  | E
  | I
  | R
  deriving DecidableEq, Repr

instance : Fintype Compartment where
  elems := {.S, .E, .I, .R}
  complete := fun x ↦ by cases x <;> simp

instance : MeasurableSpace Compartment := ⊤

instance : MeasurableSingletonClass Compartment := ⟨fun _ ↦ trivial⟩

/-- Continuous-time deterministic SEIR ordinary differential equation system (`\eqref{eq:seir}`):
`\dot s = -\alpha s i`, `\dot e = \alpha s i - \sigma e`, `\dot i = \sigma e - \gamma i`,
`\dot r = \gamma i`. -/
def IsContinuousSEIR (α σ γ : ℝ) (s e i r : ℝ → ℝ) : Prop :=
  ∀ t : ℝ,
    HasDerivAt s (-α * s t * i t) t ∧
    HasDerivAt e (α * s t * i t - σ * e t) t ∧
    HasDerivAt i (σ * e t - γ * i t) t ∧
    HasDerivAt r (γ * i t) t

/-- The sum `s(t) + e(t) + i(t) + r(t)` has zero derivative along any continuous SEIR solution. -/
theorem isContinuousSEIR_hasDerivAt_sum {α σ γ : ℝ} {s e i r : ℝ → ℝ}
    (h : IsContinuousSEIR α σ γ s e i r) (t : ℝ) :
    HasDerivAt (fun u ↦ s u + e u + i u + r u) 0 t := by
  rcases h t with ⟨hs, he, hi, hr⟩
  convert ((hs.add he).add hi).add hr using 1
  ring

/-- Discrete-time deterministic SEIR trajectory (`\eqref{eq:seir2}`) with step size 1 day,
initialized at `(1 - ε, 0, ε, 0)`. -/
def discreteSEIR (α σ γ ε : ℝ) : ℕ → ℝ × ℝ × ℝ × ℝ
  | 0 => (1 - ε, 0, ε, 0)
  | t + 1 =>
    let (s, e, i, r) := discreteSEIR α σ γ ε t
    (s - α * s * i, e + α * s * i - σ * e, i + σ * e - γ * i, r + γ * i)

/-- Susceptible fraction `s_d(t)` in the discrete deterministic SEIR model. -/
def sDet (α σ γ ε : ℝ) (t : ℕ) : ℝ := (discreteSEIR α σ γ ε t).1

/-- Exposed fraction `e_d(t)` in the discrete deterministic SEIR model. -/
def eDet (α σ γ ε : ℝ) (t : ℕ) : ℝ := (discreteSEIR α σ γ ε t).2.1

/-- Infective fraction `i_d(t)` in the discrete deterministic SEIR model. -/
def iDet (α σ γ ε : ℝ) (t : ℕ) : ℝ := (discreteSEIR α σ γ ε t).2.2.1

/-- Recovered fraction `r_d(t)` in the discrete deterministic SEIR model. -/
def rDet (α σ γ ε : ℝ) (t : ℕ) : ℝ := (discreteSEIR α σ γ ε t).2.2.2

@[simp] lemma sDet_zero (α σ γ ε : ℝ) : sDet α σ γ ε 0 = 1 - ε := rfl
@[simp] lemma eDet_zero (α σ γ ε : ℝ) : eDet α σ γ ε 0 = 0 := rfl
@[simp] lemma iDet_zero (α σ γ ε : ℝ) : iDet α σ γ ε 0 = ε := rfl
@[simp] lemma rDet_zero (α σ γ ε : ℝ) : rDet α σ γ ε 0 = 0 := rfl

@[simp] lemma sDet_succ (α σ γ ε : ℝ) (t : ℕ) :
    sDet α σ γ ε (t + 1) = sDet α σ γ ε t - α * sDet α σ γ ε t * iDet α σ γ ε t := rfl

@[simp] lemma eDet_succ (α σ γ ε : ℝ) (t : ℕ) :
    eDet α σ γ ε (t + 1) =
      eDet α σ γ ε t + α * sDet α σ γ ε t * iDet α σ γ ε t - σ * eDet α σ γ ε t := rfl

@[simp] lemma iDet_succ (α σ γ ε : ℝ) (t : ℕ) :
    iDet α σ γ ε (t + 1) = iDet α σ γ ε t + σ * eDet α σ γ ε t - γ * iDet α σ γ ε t := rfl

@[simp] lemma rDet_succ (α σ γ ε : ℝ) (t : ℕ) :
    rDet α σ γ ε (t + 1) = rDet α σ γ ε t + γ * iDet α σ γ ε t := rfl

/-- Total population fraction is conserved (`s_d(t) + e_d(t) + i_d(t) + r_d(t) = 1`) at all
days `t` in the discrete deterministic SEIR model. -/
theorem discreteSEIR_sum_eq_one (α σ γ ε : ℝ) (t : ℕ) :
    sDet α σ γ ε t + eDet α σ γ ε t + iDet α σ γ ε t + rDet α σ γ ε t = 1 := by
  induction t with
  | zero => simp
  | succ t ih =>
    simp only [sDet_succ, eDet_succ, iDet_succ, rDet_succ]
    linarith

/-- Under standard parameter bounds `0 ≤ α`, `0 ≤ σ ≤ 1`, `0 ≤ γ ≤ 1`, `0 ≤ ε ≤ 1` and the
step-size stability condition `α * i_d(k) ≤ 1` for `k < t`, all four compartments remain in
`[0, 1]` at day `t`. -/
theorem discreteSEIR_mem_Icc {α σ γ ε : ℝ} (hα : 0 ≤ α) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (t : ℕ)
    (hi : ∀ k < t, α * iDet α σ γ ε k ≤ 1) :
    sDet α σ γ ε t ∈ Set.Icc 0 1 ∧ eDet α σ γ ε t ∈ Set.Icc 0 1 ∧
    iDet α σ γ ε t ∈ Set.Icc 0 1 ∧ rDet α σ γ ε t ∈ Set.Icc 0 1 := by
  have hnonneg : ∀ m ≤ t,
      0 ≤ sDet α σ γ ε m ∧ 0 ≤ eDet α σ γ ε m ∧ 0 ≤ iDet α σ γ ε m ∧ 0 ≤ rDet α σ γ ε m := by
    intro m hm
    induction m with
    | zero =>
      simp only [sDet_zero, eDet_zero, iDet_zero, rDet_zero]
      exact ⟨by linarith, le_rfl, hε0, le_rfl⟩
    | succ m ih =>
      obtain ⟨hs, he, hi_m, hr⟩ := ih (Nat.le_of_succ_le hm)
      have hαi : α * iDet α σ γ ε m ≤ 1 := hi m (Nat.lt_of_succ_le hm)
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [sDet_succ]
        have : α * sDet α σ γ ε m * iDet α σ γ ε m = (α * iDet α σ γ ε m) * sDet α σ γ ε m := by
          ring
        rw [this]
        nlinarith
      · simp only [eDet_succ]
        have : 0 ≤ α * sDet α σ γ ε m * iDet α σ γ ε m := by positivity
        nlinarith
      · simp only [iDet_succ]
        have : 0 ≤ σ * eDet α σ γ ε m := by positivity
        nlinarith
      · simp only [rDet_succ]
        have : 0 ≤ γ * iDet α σ γ ε m := by positivity
        nlinarith
  obtain ⟨hs, he, hi_t, hr⟩ := hnonneg t le_rfl
  have hsum := discreteSEIR_sum_eq_one α σ γ ε t
  exact ⟨⟨hs, by linarith⟩, ⟨he, by linarith⟩, ⟨hi_t, by linarith⟩, ⟨hr, by linarith⟩⟩

/-! ### Geometric Infectious Duration (Appendix A.2 and Equation (2)) -/

/-- Shifted geometric probability mass function on `ℕ` for the infectious duration `T ≥ 1` in
AB-model 1 (`Appendix A.2`): `P(T = 0) = 0` and `P(T = t) = γ (1 - γ)^{t - 1}` for `t ≥ 1`. -/
noncomputable def infectiousDurationPMF (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) : PMF ℕ :=
  ⟨fun t ↦ if t = 0 then 0 else ENNReal.ofReal (γ * (1 - γ) ^ (t - 1)), by
    have hlt : 1 - γ < 1 := by linarith
    have hnn : 0 ≤ 1 - γ := by linarith
    have hs : HasSum (fun n : ℕ ↦ γ * (1 - γ) ^ n) 1 := by
      have h0 := (hasSum_geometric_of_lt_one hnn hlt).mul_left γ
      have hval : γ * (1 - (1 - γ))⁻¹ = 1 := by
        have : 1 - (1 - γ) = γ := by ring
        rw [this, mul_inv_cancel₀ hγ0.ne']
      rwa [hval] at h0
    have hs_shift : HasSum (fun t : ℕ ↦ if t = 0 then (0 : ℝ) else γ * (1 - γ) ^ (t - 1)) 1 := by
      have hzero : (∑ i ∈ Finset.range 1,
          (if i = 0 then (0 : ℝ) else γ * (1 - γ) ^ (i - 1))) = 0 := by simp
      rw [← hasSum_nat_add_iff' 1, hzero, sub_zero]
      simpa using hs
    rw [ENNReal.hasSum_iff_tendsto_nat]
    have ht := ENNReal.tendsto_ofReal hs_shift.tendsto_sum_nat
    rw [ENNReal.ofReal_one] at ht
    refine ht.congr fun N ↦ ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by split_ifs <;> positivity)]
    apply Finset.sum_congr rfl
    intro t _
    split_ifs <;> simp⟩

/-- Expected infectious duration `𝔼[T] = γ⁻¹ = T_infective` (`Appendix A.2`, line 697). -/
theorem expected_infectiousDuration {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    ∑' t : ℕ, (t : ℝ) * (infectiousDurationPMF γ hγ0 hγ1 t).toReal = γ⁻¹ := by
  have hlt : 1 - γ < 1 := by linarith
  have hnn : 0 ≤ 1 - γ := by linarith
  have hnorm : ‖1 - γ‖ < 1 := by rwa [Real.norm_of_nonneg hnn]
  have hgeom0 : HasSum (fun n : ℕ ↦ (n : ℝ) * (1 - γ) ^ n) ((1 - γ) / (1 - (1 - γ)) ^ 2) :=
    hasSum_coe_mul_geometric_of_norm_lt_one hnorm
  have hgeom1 : HasSum (fun n : ℕ ↦ (1 - γ) ^ n) (1 - (1 - γ))⁻¹ :=
    hasSum_geometric_of_lt_one hnn hlt
  have hgeom : HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * (1 - γ) ^ n)
      ((1 - γ) / (1 - (1 - γ)) ^ 2 + (1 - (1 - γ))⁻¹) := by
    convert hgeom0.add hgeom1 using 1
    ext n; push_cast; ring
  have hmul : HasSum (fun n : ℕ ↦ γ * (((n + 1 : ℕ) : ℝ) * (1 - γ) ^ n)) γ⁻¹ := by
    have h0 := hgeom.mul_left γ
    have hval : γ * ((1 - γ) / (1 - (1 - γ)) ^ 2 + (1 - (1 - γ))⁻¹) = γ⁻¹ := by
      have h1 : 1 - (1 - γ) = γ := by ring
      rw [h1]
      field_simp [hγ0.ne']
      ring
    rwa [hval] at h0
  have heq :
      (fun t : ℕ ↦ (t : ℝ) * (infectiousDurationPMF γ hγ0 hγ1 t).toReal) =
      (fun t : ℕ ↦ if t = 0 then (0 : ℝ) else (t : ℝ) * (γ * (1 - γ) ^ (t - 1))) := by
    ext t
    change (t : ℝ) * (if t = 0 then (0 : ENNReal) else
      ENNReal.ofReal (γ * (1 - γ) ^ (t - 1))).toReal = _
    by_cases ht : t = 0
    · simp [ht]
    · simp [ht, ENNReal.toReal_ofReal (by positivity : 0 ≤ γ * (1 - γ) ^ (t - 1))]
  rw [heq]
  have hzero :
      (∑ i ∈ Finset.range 1,
        (if i = 0 then (0 : ℝ) else (i : ℝ) * (γ * (1 - γ) ^ (i - 1)))) = 0 := by simp
  have hshift2 :
      HasSum (fun t : ℕ ↦ if t = 0 then (0 : ℝ) else (t : ℝ) * (γ * (1 - γ) ^ (t - 1))) γ⁻¹ := by
    rw [← hasSum_nat_add_iff'
      (f := fun t : ℕ ↦ if t = 0 then (0 : ℝ) else (t : ℝ) * (γ * (1 - γ) ^ (t - 1))) 1,
      hzero, sub_zero]
    convert hmul using 1
    ext n
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    ring
  exact hshift2.tsum_eq

/-- Expected total secondary contacts `𝔼[γ T X] = γ 𝔼[T] 𝔼[X] = R₀` (`\eqref{andorra}`). -/
theorem expected_secondary_contacts {γ R₀ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    γ * (∑' t : ℕ, (t : ℝ) * (infectiousDurationPMF γ hγ0 hγ1 t).toReal) * R₀ = R₀ := by
  rw [expected_infectiousDuration hγ0 hγ1, mul_inv_cancel₀ hγ0.ne', one_mul]

/-! ### Hypergeometric Distribution and Moments (Equations (8) and (9)) -/

/-- Exact hypergeometric probability mass function on `ℕ` for drawing `K` items without
replacement from a population of size `N` containing `S` marked items (`\eqref{pdef}`). -/
noncomputable def hypergeomPMF (N S K : ℕ) (hS : S ≤ N) (hK : K ≤ N) : PMF ℕ :=
  ⟨fun m ↦ if m ≤ K then ENNReal.ofReal
      (((S.choose m * (N - S).choose (K - m) : ℕ) : ℝ) / (N.choose K : ℝ)) else 0, by
    have hchoose_pos : (0 : ℝ) < (N.choose K : ℝ) := by
      exact_mod_cast Nat.choose_pos hK
    have hvand :
        ∑ m ∈ Finset.range (K + 1), S.choose m * (N - S).choose (K - m) = N.choose K := by
      have h := Nat.add_choose_eq S (N - S) K
      rw [Nat.add_sub_of_le hS] at h
      rw [h, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j ↦ S.choose i * (N - S).choose j)]
    have hsumR : HasSum (fun m : ℕ ↦
        if m ≤ K then
          (((S.choose m * (N - S).choose (K - m) : ℕ) : ℝ) / (N.choose K : ℝ))
        else 0) 1 := by
      rw [hasSum_iff_tendsto_nat_of_nonneg (fun _ ↦ by split_ifs <;> positivity)]
      refine tendsto_nhds_of_eventually_eq ?_
      filter_upwards [Filter.eventually_ge_atTop (K + 1)] with n hn
      have hsplit : ∑ i ∈ Finset.range n,
          (if i ≤ K then
            (((S.choose i * (N - S).choose (K - i) : ℕ) : ℝ) / (N.choose K : ℝ))
          else 0) =
          ∑ i ∈ Finset.range (K + 1),
          (((S.choose i * (N - S).choose (K - i) : ℕ) : ℝ) / (N.choose K : ℝ)) := by
        rw [← Finset.sum_subset (Finset.range_mono hn)]
        · apply Finset.sum_congr rfl
          intro i hi
          rw [Finset.mem_range] at hi
          rw [ite_eq_left (Nat.lt_succ_iff.mp hi)]
        · intro i _ hi
          rw [Finset.mem_range, not_lt] at hi
          rw [ite_eq_right (not_le.mpr (Nat.lt_of_succ_le hi))]
      rw [hsplit, ← Finset.sum_div]
      have hvandR : (∑ m ∈ Finset.range (K + 1),
          ((S.choose m * (N - S).choose (K - m) : ℕ) : ℝ)) = (N.choose K : ℝ) := by
        exact_mod_cast hvand
      rw [hvandR, div_self hchoose_pos.ne']
    rw [ENNReal.hasSum_iff_tendsto_nat]
    have ht := ENNReal.tendsto_ofReal hsumR.tendsto_sum_nat
    rw [ENNReal.ofReal_one] at ht
    refine ht.congr fun n ↦ ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by split_ifs <;> positivity)]
    apply Finset.sum_congr rfl
    intro m _
    split_ifs <;> simp⟩

lemma hypergeomPMF_toReal_of_le {N S K m : ℕ} (hS : S ≤ N) (hK : K ≤ N) (hm : m ≤ K) :
    (hypergeomPMF N S K hS hK m).toReal =
      ((S.choose m * (N - S).choose (K - m) : ℕ) : ℝ) / (N.choose K : ℝ) := by
  change (if m ≤ K then ENNReal.ofReal
    (((S.choose m * (N - S).choose (K - m) : ℕ) : ℝ) / (N.choose K : ℝ)) else 0).toReal = _
  rw [ite_eq_left hm]
  exact ENNReal.toReal_ofReal (by positivity)

lemma hypergeomPMF_toReal_of_gt {N S K m : ℕ} (hS : S ≤ N) (hK : K ≤ N) (hm : K < m) :
    (hypergeomPMF N S K hS hK m).toReal = 0 := by
  change (if m ≤ K then ENNReal.ofReal
    (((S.choose m * (N - S).choose (K - m) : ℕ) : ℝ) / (N.choose K : ℝ)) else 0).toReal = 0
  rw [ite_eq_right (not_le.mpr hm), ENNReal.toReal_zero]

/-- Mean of the hypergeometric distribution: for `1 ≤ N`,
`𝔼[Hypergeom(N, S, K)] = K * (S / N)`. -/
theorem hypergeom_mean {N S K : ℕ} (hN : 1 ≤ N) (hS : S ≤ N) (hK : K ≤ N) :
    ∑ m ∈ Finset.range (K + 1), (m : ℝ) * (hypergeomPMF N S K hS hK m).toReal =
      (K : ℝ) * ((S : ℝ) / (N : ℝ)) := by
  cases K with
  | zero => simp [hypergeomPMF_toReal_of_le]
  | succ K =>
    cases S with
    | zero =>
      simp only [Nat.cast_zero, zero_div, mul_zero]
      apply Finset.sum_eq_zero
      intro m hm
      rw [Finset.mem_range] at hm
      rcases m with _ | m
      · simp
      · simp [hypergeomPMF_toReal_of_le hS hK (Nat.lt_succ_iff.mp hm)]
    | succ S =>
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN
      have hchoose_pos : (0 : ℝ) < (N.choose (K + 1) : ℝ) := by
        exact_mod_cast Nat.choose_pos hK
      have hvand :
          ∑ m ∈ Finset.range (K + 1), S.choose m * ((N - 1) - S).choose (K - m) =
            (N - 1).choose K := by
        have h := Nat.add_choose_eq S ((N - 1) - S) K
        have hS1 : S ≤ N - 1 := Nat.le_pred_of_lt (Nat.lt_of_succ_le hS)
        rw [Nat.add_sub_of_le hS1] at h
        rw [h, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j ↦ S.choose i * ((N - 1) - S).choose j)]
      have hcongr :
          ∑ m ∈ Finset.range (K + 2), (m : ℝ) * (hypergeomPMF N (S + 1) (K + 1) hS hK m).toReal =
          (∑ m ∈ Finset.range (K + 2),
            (m : ℝ) * ((S + 1).choose m * (N - (S + 1)).choose (K + 1 - m) : ℕ)) /
            (N.choose (K + 1) : ℝ) := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro m hm
        rw [Finset.mem_range] at hm
        rw [hypergeomPMF_toReal_of_le hS hK (Nat.lt_succ_iff.mp hm)]
        ring
      have hshift :
          ∑ m ∈ Finset.range (K + 2),
            (m : ℝ) * ((S + 1).choose m * (N - (S + 1)).choose (K + 1 - m) : ℕ) =
          ((S + 1 : ℕ) : ℝ) *
            ∑ m ∈ Finset.range (K + 1),
              ((S.choose m * ((N - 1) - S).choose (K - m) : ℕ) : ℝ) := by
        rw [Finset.sum_range_succ', Finset.mul_sum]
        simp only [Nat.cast_zero, zero_mul, add_zero]
        apply Finset.sum_congr rfl
        intro m _
        have habs : (m + 1) * (S + 1).choose (m + 1) = (S + 1) * S.choose m :=
          (mul_comm _ _).trans (Nat.add_one_mul_choose_eq (n := S) (k := m)).symm
        have hsub : N - (S + 1) = (N - 1) - S := by omega
        have hksub : K + 1 - (m + 1) = K - m := by omega
        rw [hsub, hksub]
        have habsN :
            (m + 1) * ((S + 1).choose (m + 1) * ((N - 1) - S).choose (K - m)) =
              (S + 1) * (S.choose m * ((N - 1) - S).choose (K - m)) := by
          calc
            (m + 1) * ((S + 1).choose (m + 1) * ((N - 1) - S).choose (K - m))
              = ((m + 1) * (S + 1).choose (m + 1)) * ((N - 1) - S).choose (K - m) := by ring
            _ = ((S + 1) * S.choose m) * ((N - 1) - S).choose (K - m) := by rw [habs]
            _ = (S + 1) * (S.choose m * ((N - 1) - S).choose (K - m)) := by ring
        exact_mod_cast habsN
      rw [hcongr, hshift]
      have hvandR : (∑ m ∈ Finset.range (K + 1),
          ((S.choose m * ((N - 1) - S).choose (K - m) : ℕ) : ℝ)) =
            ((N - 1).choose K : ℝ) := by exact_mod_cast hvand
      rw [hvandR]
      have hNchoose : N * (N - 1).choose K = (K + 1) * N.choose (K + 1) := by
        obtain ⟨N', rfl⟩ := Nat.exists_eq_succ_of_ne_zero
          (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hN))
        simp only [Nat.succ_sub_one]
        exact (Nat.add_one_mul_choose_eq (n := N') (k := K)).trans (mul_comm _ _)
      have hNchooseR : (N : ℝ) * ((N - 1).choose K : ℝ) =
          ((K + 1 : ℕ) : ℝ) * (N.choose (K + 1) : ℝ) := by exact_mod_cast hNchoose
      rw [div_eq_iff hchoose_pos.ne']
      calc
        ((S + 1 : ℕ) : ℝ) * ((N - 1).choose K : ℝ)
          = ((S + 1 : ℕ) : ℝ) * ((N : ℝ) * ((N - 1).choose K : ℝ)) / (N : ℝ) := by
              field_simp [hNpos.ne']
        _ = ((S + 1 : ℕ) : ℝ) * (((K + 1 : ℕ) : ℝ) * (N.choose (K + 1) : ℝ)) / (N : ℝ) := by
              rw [hNchooseR]
        _ = ((K + 1 : ℕ) : ℝ) * (((S + 1 : ℕ) : ℝ) / (N : ℝ)) * (N.choose (K + 1) : ℝ) := by
              ring

/-- Second falling factorial moment of the hypergeometric distribution: for `2 ≤ N`,
`𝔼[M(M - 1)] = K(K - 1) S(S - 1) / (N(N - 1))`. -/
theorem hypergeom_second_falling_moment {N S K : ℕ} (hN : 2 ≤ N) (hS : S ≤ N) (hK : K ≤ N) :
    ∑ m ∈ Finset.range (K + 1), (m : ℝ) * ((m : ℝ) - 1) * (hypergeomPMF N S K hS hK m).toReal =
      ((K : ℝ) * ((K : ℝ) - 1) * ((S : ℝ) * ((S : ℝ) - 1))) / ((N : ℝ) * ((N : ℝ) - 1)) := by
  cases K with
  | zero => simp [hypergeomPMF_toReal_of_le]
  | succ K =>
    cases K with
    | zero =>
      have hlhs : ((0 + 1 : ℕ) : ℝ) * (((0 + 1 : ℕ) : ℝ) - 1) *
          (((S : ℝ) * ((S : ℝ) - 1))) / ((N : ℝ) * ((N : ℝ) - 1)) = 0 := by push_cast; ring
      rw [hlhs]
      apply Finset.sum_eq_zero
      intro m hm
      rw [Finset.mem_range] at hm
      interval_cases m <;> simp
    | succ K =>
      cases S with
      | zero =>
        simp only [Nat.cast_zero, zero_sub, zero_mul, mul_zero, zero_div]
        apply Finset.sum_eq_zero
        intro m hm
        rw [Finset.mem_range] at hm
        rcases m with _ | m
        · simp
        · simp [hypergeomPMF_toReal_of_le hS hK (Nat.lt_succ_iff.mp hm)]
      | succ S =>
        cases S with
        | zero =>
          have hlhs : ((K + 1 + 1 : ℕ) : ℝ) * (((K + 1 + 1 : ℕ) : ℝ) - 1) *
              (((0 + 1 : ℕ) : ℝ) * (((0 + 1 : ℕ) : ℝ) - 1)) /
              ((N : ℝ) * ((N : ℝ) - 1)) = 0 := by push_cast; ring
          rw [hlhs]
          apply Finset.sum_eq_zero
          intro m hm
          rw [Finset.mem_range] at hm
          rcases m with _ | _ | m
          · simp
          · simp
          · have hch : (1 : ℕ).choose (m + 2) = 0 := Nat.choose_eq_zero_of_lt (by omega)
            simp [hypergeomPMF_toReal_of_le hS hK (Nat.lt_succ_iff.mp hm), hch]
        | succ S =>
          have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
          have hN1pos : (0 : ℝ) < (N : ℝ) - 1 := by
            have : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
            linarith
          have hchoose_pos : (0 : ℝ) < (N.choose (K + 2) : ℝ) := by
            exact_mod_cast Nat.choose_pos hK
          have hvand :
              ∑ m ∈ Finset.range (K + 1), S.choose m * ((N - 2) - S).choose (K - m) =
                (N - 2).choose K := by
            have h := Nat.add_choose_eq S ((N - 2) - S) K
            have hS2 : S ≤ N - 2 := by omega
            rw [Nat.add_sub_of_le hS2] at h
            rw [h, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
              (fun i j ↦ S.choose i * ((N - 2) - S).choose j)]
          have hcongr :
              ∑ m ∈ Finset.range (K + 3),
                (m : ℝ) * ((m : ℝ) - 1) * (hypergeomPMF N (S + 2) (K + 2) hS hK m).toReal =
              (∑ m ∈ Finset.range (K + 3),
                (m : ℝ) * ((m : ℝ) - 1) *
                  ((S + 2).choose m * (N - (S + 2)).choose (K + 2 - m) : ℕ)) /
                (N.choose (K + 2) : ℝ) := by
            rw [Finset.sum_div]
            apply Finset.sum_congr rfl
            intro m hm
            rw [Finset.mem_range] at hm
            rw [hypergeomPMF_toReal_of_le hS hK (Nat.lt_succ_iff.mp hm)]
            ring
          have hshift :
              ∑ m ∈ Finset.range (K + 3),
                (m : ℝ) * ((m : ℝ) - 1) *
                  ((S + 2).choose m * (N - (S + 2)).choose (K + 2 - m) : ℕ) =
              ((S + 2 : ℕ) : ℝ) * ((S + 1 : ℕ) : ℝ) *
                ∑ m ∈ Finset.range (K + 1),
                  ((S.choose m * ((N - 2) - S).choose (K - m) : ℕ) : ℝ) := by
            rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.mul_sum]
            simp only [Nat.cast_zero, zero_mul, add_zero]
            have hterm1 :
                ((0 + 1 : ℕ) : ℝ) * (((0 + 1 : ℕ) : ℝ) - 1) *
                  (((S + 2).choose (0 + 1) * (N - (S + 2)).choose (K + 2 - (0 + 1)) : ℕ) : ℝ) =
                  0 := by
              push_cast; ring
            rw [hterm1, add_zero]
            apply Finset.sum_congr rfl
            intro m _
            have h1 : (m + 2) * (S + 2).choose (m + 2) = (S + 2) * (S + 1).choose (m + 1) :=
              (mul_comm _ _).trans
                (Nat.add_one_mul_choose_eq (n := S + 1) (k := m + 1)).symm
            have h2 : (m + 1) * (S + 1).choose (m + 1) = (S + 1) * S.choose m :=
              (mul_comm _ _).trans (Nat.add_one_mul_choose_eq (n := S) (k := m)).symm
            have habs :
                (m + 2) * (m + 1) * (S + 2).choose (m + 2) =
                  (S + 2) * (S + 1) * S.choose m := by
              calc
                (m + 2) * (m + 1) * (S + 2).choose (m + 2)
                  = (m + 1) * ((m + 2) * (S + 2).choose (m + 2)) := by ring
                _ = (S + 2) * ((m + 1) * (S + 1).choose (m + 1)) := by rw [h1]; ring
                _ = (S + 2) * (S + 1) * S.choose m := by rw [h2]; ring
            have hsub : N - (S + 2) = (N - 2) - S := by omega
            have hksub : K + 2 - (m + 2) = K - m := by omega
            rw [hsub, hksub]
            have habsN :
                (m + 2) * (m + 1) * ((S + 2).choose (m + 2) * ((N - 2) - S).choose (K - m)) =
                  (S + 2) * (S + 1) * (S.choose m * ((N - 2) - S).choose (K - m)) := by
              calc
                (m + 2) * (m + 1) * ((S + 2).choose (m + 2) * ((N - 2) - S).choose (K - m))
                  = ((m + 2) * (m + 1) * (S + 2).choose (m + 2)) *
                      ((N - 2) - S).choose (K - m) := by ring
                _ = ((S + 2) * (S + 1) * S.choose m) * ((N - 2) - S).choose (K - m) := by
                      rw [habs]
                _ = (S + 2) * (S + 1) * (S.choose m * ((N - 2) - S).choose (K - m)) := by ring
            have habsR :
                ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) *
                  (((S + 2).choose (m + 2) * ((N - 2) - S).choose (K - m) : ℕ) : ℝ) =
                ((S + 2 : ℕ) : ℝ) * ((S + 1 : ℕ) : ℝ) *
                  ((S.choose m * ((N - 2) - S).choose (K - m) : ℕ) : ℝ) := by
              exact_mod_cast habsN
            convert habsR using 2
            push_cast; ring
          rw [hcongr, hshift]
          have hvandR : (∑ m ∈ Finset.range (K + 1),
              ((S.choose m * ((N - 2) - S).choose (K - m) : ℕ) : ℝ)) =
                ((N - 2).choose K : ℝ) := by exact_mod_cast hvand
          rw [hvandR]
          have hNchoose :
              N * (N - 1) * (N - 2).choose K = (K + 2) * (K + 1) * N.choose (K + 2) := by
            obtain ⟨N', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
            obtain ⟨N'', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N' ≠ 0)
            simp only [Nat.succ_sub_one]
            have c1 : (N'' + 1) * N''.choose K = (K + 1) * (N'' + 1).choose (K + 1) :=
              (Nat.add_one_mul_choose_eq (n := N'') (k := K)).trans (mul_comm _ _)
            have c2 :
                (N'' + 2) * (N'' + 1).choose (K + 1) = (K + 2) * (N'' + 2).choose (K + 2) :=
              (Nat.add_one_mul_choose_eq (n := N'' + 1) (k := K + 1)).trans (mul_comm _ _)
            calc
              (N'' + 2) * (N'' + 1) * N''.choose K
                = (N'' + 2) * ((N'' + 1) * N''.choose K) := by ring
              _ = (K + 1) * ((N'' + 2) * (N'' + 1).choose (K + 1)) := by rw [c1]; ring
              _ = (K + 2) * (K + 1) * (N'' + 2).choose (K + 2) := by rw [c2]; ring
          have hNchooseR :
              (N : ℝ) * ((N : ℝ) - 1) * ((N - 2).choose K : ℝ) =
                ((K + 2 : ℕ) : ℝ) * (((K + 2 : ℕ) : ℝ) - 1) * (N.choose (K + 2) : ℝ) := by
            have hcast :
                (N : ℝ) * ((N - 1 : ℕ) : ℝ) * ((N - 2).choose K : ℝ) =
                  ((K + 2 : ℕ) : ℝ) * ((K + 1 : ℕ) : ℝ) * (N.choose (K + 2) : ℝ) := by
              exact_mod_cast hNchoose
            have hNsub : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
              rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
            rw [hNsub] at hcast
            convert hcast using 2
            push_cast; ring
          have hSsub : (((S + 2 : ℕ) : ℝ) - 1) = ((S + 1 : ℕ) : ℝ) := by push_cast; ring
          rw [hSsub, div_eq_iff hchoose_pos.ne']
          calc
            ((S + 2 : ℕ) : ℝ) * ((S + 1 : ℕ) : ℝ) * ((N - 2).choose K : ℝ)
              = ((S + 2 : ℕ) : ℝ) * ((S + 1 : ℕ) : ℝ) *
                  ((N : ℝ) * ((N : ℝ) - 1) * ((N - 2).choose K : ℝ)) /
                  ((N : ℝ) * ((N : ℝ) - 1)) := by
                  field_simp [hNpos.ne', hN1pos.ne']
            _ = ((S + 2 : ℕ) : ℝ) * ((S + 1 : ℕ) : ℝ) *
                  (((K + 2 : ℕ) : ℝ) * (((K + 2 : ℕ) : ℝ) - 1) * (N.choose (K + 2) : ℝ)) /
                  ((N : ℝ) * ((N : ℝ) - 1)) := by
                  rw [hNchooseR]
            _ = ((K + 2 : ℕ) : ℝ) * (((K + 2 : ℕ) : ℝ) - 1) *
                  (((S + 2 : ℕ) : ℝ) * ((S + 1 : ℕ) : ℝ)) /
                  ((N : ℝ) * ((N : ℝ) - 1)) * (N.choose (K + 2) : ℝ) := by
                  ring

/-- Variance of the hypergeometric distribution: for `2 ≤ N`,
`Var(Hypergeom(N, S, K)) = K * (S / N) * ((N - S) / N) * ((N - K) / (N - 1))`. -/
theorem hypergeom_variance {N S K : ℕ} (hN : 2 ≤ N) (hS : S ≤ N) (hK : K ≤ N) :
    ∑ m ∈ Finset.range (K + 1),
        ((m : ℝ) - (K : ℝ) * ((S : ℝ) / (N : ℝ))) ^ 2 * (hypergeomPMF N S K hS hK m).toReal =
      (K : ℝ) * ((S : ℝ) / (N : ℝ)) * (((N : ℝ) - (S : ℝ)) / (N : ℝ)) *
        (((N : ℝ) - (K : ℝ)) / ((N : ℝ) - 1)) := by
  have h1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN1pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
    linarith
  have hsum1 : ∑ m ∈ Finset.range (K + 1), (hypergeomPMF N S K hS hK m).toReal = 1 := by
    have ht := (hypergeomPMF N S K hS hK).tsum_coe
    have hfin : ∑' m : ℕ, (hypergeomPMF N S K hS hK m).toReal =
        ∑ m ∈ Finset.range (K + 1), (hypergeomPMF N S K hS hK m).toReal := by
      apply tsum_eq_sum
      intro m hm
      rw [Finset.mem_range, not_lt] at hm
      exact hypergeomPMF_toReal_of_gt hS hK (Nat.lt_of_succ_le hm)
    rw [← hfin, ← ENNReal.tsum_toReal_eq (fun _ ↦ PMF.apply_ne_top _ _), ht, ENNReal.toReal_one]
  set μ := (K : ℝ) * ((S : ℝ) / (N : ℝ))
  have hmean := hypergeom_mean h1 hS hK
  have hfall := hypergeom_second_falling_moment hN hS hK
  have hexpand :
      ∑ m ∈ Finset.range (K + 1), ((m : ℝ) - μ) ^ 2 * (hypergeomPMF N S K hS hK m).toReal =
      (∑ m ∈ Finset.range (K + 1), (m : ℝ) * ((m : ℝ) - 1) * (hypergeomPMF N S K hS hK m).toReal) +
      (1 - 2 * μ) * (∑ m ∈ Finset.range (K + 1), (m : ℝ) * (hypergeomPMF N S K hS hK m).toReal) +
      μ ^ 2 * (∑ m ∈ Finset.range (K + 1), (hypergeomPMF N S K hS hK m).toReal) := by
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro m _
    ring
  rw [hexpand, hfall, hmean, hsum1]
  dsimp only [μ]
  field_simp [hNpos.ne', hN1pos.ne']
  ring

/-! ### Agent-Based Model 1 -/

/-- One day of auxiliary randomness for an `N`-agent population in Agent-Based Model 1: a uniform
permutation of `Fin N` (for sampling `N(t)` individuals without replacement), `E → I` transition
coin flips, and `I → R` transition coin flips. -/
abbrev StepData (N : ℕ) : Type :=
  Equiv.Perm (Fin N) × (Fin N → Bool) × (Fin N → Bool)

/-- Initial agent configuration at `t = 0`: `⌊ε N⌋` infectives and `N - ⌊ε N⌋` susceptibles. -/
noncomputable def abmInitState (N : ℕ) (ε : ℝ) : Fin N → Compartment :=
  fun k ↦ if (k.val : ℤ) < ⌊ε * (N : ℝ)⌋ then Compartment.I else Compartment.S

@[simp] lemma abmInitState_apply (N : ℕ) (ε : ℝ) (k : Fin N) :
    abmInitState N ε k = if (k.val : ℤ) < ⌊ε * (N : ℝ)⌋ then Compartment.I else Compartment.S := rfl

/-- Normalized infectious contact intensity `(γ / N) ∑_{k=1}^N X_k 1_{z_k = I}` for a given
compartment configuration `z`. -/
noncomputable def pIntensityStep (N : ℕ) (γ : ℝ) (x : Fin N → ℕ) (z : Fin N → Compartment) : ℝ :=
  (γ / (N : ℝ)) * ∑ k : Fin N, if z k = Compartment.I then (x k : ℝ) else 0

lemma pIntensityStep_def (N : ℕ) (γ : ℝ) (x : Fin N → ℕ) (z : Fin N → Compartment) :
    pIntensityStep N γ x z =
      (γ / (N : ℝ)) * ∑ k : Fin N, if z k = Compartment.I then (x k : ℝ) else 0 := rfl

/-- Capped daily contact pool size `min(⌊γ ∑_{k=1}^N X_k 1_{z_k = I}⌋₊, N)` for a given
compartment configuration `z`. -/
noncomputable def nContactsStep (N : ℕ) (γ : ℝ) (x : Fin N → ℕ) (z : Fin N → Compartment) : ℕ :=
  min (Int.toNat ⌊γ * ∑ k : Fin N, if z k = Compartment.I then (x k : ℝ) else 0⌋) N

lemma nContactsStep_def (N : ℕ) (γ : ℝ) (x : Fin N → ℕ) (z : Fin N → Compartment) :
    nContactsStep N γ x z =
      min (Int.toNat ⌊γ * ∑ k : Fin N, if z k = Compartment.I then (x k : ℝ) else 0⌋) N := rfl

/-- Single-day Markov update rule of Agent-Based Model 1. -/
noncomputable def abmStep (N : ℕ) (γ : ℝ) (x : Fin N → ℕ) (step : StepData N)
    (z : Fin N → Compartment) : Fin N → Compartment :=
  let nt := nContactsStep N γ x z
  fun k ↦
    match z k with
    | .S => if (step.1.symm k).val < nt then .E else .S
    | .E => if step.2.1 k then .I else .E
    | .I => if step.2.2 k then .R else .I
    | .R => .R

lemma abmStep_apply (N : ℕ) (γ : ℝ) (x : Fin N → ℕ) (step : StepData N)
    (z : Fin N → Compartment) (k : Fin N) :
    abmStep N γ x step z k =
      match z k with
      | .S => if (step.1.symm k).val < nContactsStep N γ x z then .E else .S
      | .E => if step.2.1 k then .I else .E
      | .I => if step.2.2 k then .R else .I
      | .R => .R := rfl

/-- Trajectory `z_{k,t}` of Agent-Based Model 1 at day `t` given offspring capacities `x` and daily
randomness `steps`. -/
noncomputable def abmState (N : ℕ) (γ ε : ℝ) (x : Fin N → ℕ) (steps : ℕ → StepData N) :
    ℕ → Fin N → Compartment
  | 0 => abmInitState N ε
  | t + 1 => abmStep N γ x (steps t) (abmState N γ ε x steps t)

@[simp] lemma abmState_zero (N : ℕ) (γ ε : ℝ) (x : Fin N → ℕ) (steps : ℕ → StepData N) :
    abmState N γ ε x steps 0 = abmInitState N ε := rfl

@[simp] lemma abmState_succ (N : ℕ) (γ ε : ℝ) (x : Fin N → ℕ) (steps : ℕ → StepData N) (t : ℕ) :
    abmState N γ ε x steps (t + 1) = abmStep N γ x (steps t) (abmState N γ ε x steps t) := rfl

/-- Number of susceptible agents `S(t)` at day `t`. -/
noncomputable def sCount (N : ℕ) (γ ε : ℝ) (x : Fin N → ℕ) (steps : ℕ → StepData N) (t : ℕ) : ℕ :=
  (Finset.univ.filter fun k ↦ abmState N γ ε x steps t k = .S).card

/-- Number of exposed agents `E(t)` at day `t`. -/
noncomputable def eCount (N : ℕ) (γ ε : ℝ) (x : Fin N → ℕ) (steps : ℕ → StepData N) (t : ℕ) : ℕ :=
  (Finset.univ.filter fun k ↦ abmState N γ ε x steps t k = .E).card

/-- Number of infective agents `I(t)` at day `t`. -/
noncomputable def iCount (N : ℕ) (γ ε : ℝ) (x : Fin N → ℕ) (steps : ℕ → StepData N) (t : ℕ) : ℕ :=
  (Finset.univ.filter fun k ↦ abmState N γ ε x steps t k = .I).card

/-- Number of recovered agents `R(t)` at day `t`. -/
noncomputable def rCount (N : ℕ) (γ ε : ℝ) (x : Fin N → ℕ) (steps : ℕ → StepData N) (t : ℕ) : ℕ :=
  (Finset.univ.filter fun k ↦ abmState N γ ε x steps t k = .R).card

lemma sCount_def (N : ℕ) (γ ε : ℝ) (x : Fin N → ℕ) (steps : ℕ → StepData N) (t : ℕ) :
    sCount N γ ε x steps t =
      (Finset.univ.filter fun k ↦ abmState N γ ε x steps t k = .S).card := rfl

lemma eCount_def (N : ℕ) (γ ε : ℝ) (x : Fin N → ℕ) (steps : ℕ → StepData N) (t : ℕ) :
    eCount N γ ε x steps t =
      (Finset.univ.filter fun k ↦ abmState N γ ε x steps t k = .E).card := rfl

lemma iCount_def (N : ℕ) (γ ε : ℝ) (x : Fin N → ℕ) (steps : ℕ → StepData N) (t : ℕ) :
    iCount N γ ε x steps t =
      (Finset.univ.filter fun k ↦ abmState N γ ε x steps t k = .I).card := rfl

lemma rCount_def (N : ℕ) (γ ε : ℝ) (x : Fin N → ℕ) (steps : ℕ → StepData N) (t : ℕ) :
    rCount N γ ε x steps t =
      (Finset.univ.filter fun k ↦ abmState N γ ε x steps t k = .R).card := rfl

/-- Normalized susceptible fraction `s(t) = S(t) / N`. -/
noncomputable def sFrac (N : ℕ) (γ ε : ℝ) (x : Fin N → ℕ) (steps : ℕ → StepData N) (t : ℕ) : ℝ :=
  (sCount N γ ε x steps t : ℝ) / (N : ℝ)

/-- Normalized exposed fraction `e(t) = E(t) / N`. -/
noncomputable def eFrac (N : ℕ) (γ ε : ℝ) (x : Fin N → ℕ) (steps : ℕ → StepData N) (t : ℕ) : ℝ :=
  (eCount N γ ε x steps t : ℝ) / (N : ℝ)

/-- Normalized infective fraction `i(t) = I(t) / N`. -/
noncomputable def iFrac (N : ℕ) (γ ε : ℝ) (x : Fin N → ℕ) (steps : ℕ → StepData N) (t : ℕ) : ℝ :=
  (iCount N γ ε x steps t : ℝ) / (N : ℝ)

/-- Normalized recovered fraction `r(t) = R(t) / N`. -/
noncomputable def rFrac (N : ℕ) (γ ε : ℝ) (x : Fin N → ℕ) (steps : ℕ → StepData N) (t : ℕ) : ℝ :=
  (rCount N γ ε x steps t : ℝ) / (N : ℝ)

lemma sFrac_def (N : ℕ) (γ ε : ℝ) (x : Fin N → ℕ) (steps : ℕ → StepData N) (t : ℕ) :
    sFrac N γ ε x steps t = (sCount N γ ε x steps t : ℝ) / (N : ℝ) := rfl

lemma eFrac_def (N : ℕ) (γ ε : ℝ) (x : Fin N → ℕ) (steps : ℕ → StepData N) (t : ℕ) :
    eFrac N γ ε x steps t = (eCount N γ ε x steps t : ℝ) / (N : ℝ) := rfl

lemma iFrac_def (N : ℕ) (γ ε : ℝ) (x : Fin N → ℕ) (steps : ℕ → StepData N) (t : ℕ) :
    iFrac N γ ε x steps t = (iCount N γ ε x steps t : ℝ) / (N : ℝ) := rfl

lemma rFrac_def (N : ℕ) (γ ε : ℝ) (x : Fin N → ℕ) (steps : ℕ → StepData N) (t : ℕ) :
    rFrac N γ ε x steps t = (rCount N γ ε x steps t : ℝ) / (N : ℝ) := rfl

/-- Daily `S → E` transition count `M_{se}(t + 1)` on day `t`. -/
noncomputable def mSE (N : ℕ) (γ ε : ℝ) (x : Fin N → ℕ) (steps : ℕ → StepData N) (t : ℕ) : ℕ :=
  (Finset.univ.filter fun k ↦
    abmState N γ ε x steps t k = .S ∧ abmState N γ ε x steps (t + 1) k = .E).card

/-- Daily `E → I` transition count `M_{ei}(t + 1)` on day `t`. -/
noncomputable def mEI (N : ℕ) (γ ε : ℝ) (x : Fin N → ℕ) (steps : ℕ → StepData N) (t : ℕ) : ℕ :=
  (Finset.univ.filter fun k ↦
    abmState N γ ε x steps t k = .E ∧ abmState N γ ε x steps (t + 1) k = .I).card

/-- Daily `I → R` transition count `M_{ir}(t + 1)` on day `t`. -/
noncomputable def mIR (N : ℕ) (γ ε : ℝ) (x : Fin N → ℕ) (steps : ℕ → StepData N) (t : ℕ) : ℕ :=
  (Finset.univ.filter fun k ↦
    abmState N γ ε x steps t k = .I ∧ abmState N γ ε x steps (t + 1) k = .R).card

lemma mSE_def (N : ℕ) (γ ε : ℝ) (x : Fin N → ℕ) (steps : ℕ → StepData N) (t : ℕ) :
    mSE N γ ε x steps t =
      (Finset.univ.filter fun k ↦
        abmState N γ ε x steps t k = .S ∧ abmState N γ ε x steps (t + 1) k = .E).card := rfl

lemma mEI_def (N : ℕ) (γ ε : ℝ) (x : Fin N → ℕ) (steps : ℕ → StepData N) (t : ℕ) :
    mEI N γ ε x steps t =
      (Finset.univ.filter fun k ↦
        abmState N γ ε x steps t k = .E ∧ abmState N γ ε x steps (t + 1) k = .I).card := rfl

lemma mIR_def (N : ℕ) (γ ε : ℝ) (x : Fin N → ℕ) (steps : ℕ → StepData N) (t : ℕ) :
    mIR N γ ε x steps t =
      (Finset.univ.filter fun k ↦
        abmState N γ ε x steps t k = .I ∧ abmState N γ ε x steps (t + 1) k = .R).card := rfl

/-- Normalized daily `S → E` transition fraction `m_{se}(t + 1) = M_{se}(t + 1) / N`. -/
noncomputable def mSEFrac (N : ℕ) (γ ε : ℝ) (x : Fin N → ℕ) (steps : ℕ → StepData N) (t : ℕ) : ℝ :=
  (mSE N γ ε x steps t : ℝ) / (N : ℝ)

/-- Normalized daily `E → I` transition fraction `m_{ei}(t + 1) = M_{ei}(t + 1) / N`. -/
noncomputable def mEIFrac (N : ℕ) (γ ε : ℝ) (x : Fin N → ℕ) (steps : ℕ → StepData N) (t : ℕ) : ℝ :=
  (mEI N γ ε x steps t : ℝ) / (N : ℝ)

/-- Normalized daily `I → R` transition fraction `m_{ir}(t + 1) = M_{ir}(t + 1) / N`. -/
noncomputable def mIRFrac (N : ℕ) (γ ε : ℝ) (x : Fin N → ℕ) (steps : ℕ → StepData N) (t : ℕ) : ℝ :=
  (mIR N γ ε x steps t : ℝ) / (N : ℝ)

lemma mSEFrac_def (N : ℕ) (γ ε : ℝ) (x : Fin N → ℕ) (steps : ℕ → StepData N) (t : ℕ) :
    mSEFrac N γ ε x steps t = (mSE N γ ε x steps t : ℝ) / (N : ℝ) := rfl

lemma mEIFrac_def (N : ℕ) (γ ε : ℝ) (x : Fin N → ℕ) (steps : ℕ → StepData N) (t : ℕ) :
    mEIFrac N γ ε x steps t = (mEI N γ ε x steps t : ℝ) / (N : ℝ) := rfl

lemma mIRFrac_def (N : ℕ) (γ ε : ℝ) (x : Fin N → ℕ) (steps : ℕ → StepData N) (t : ℕ) :
    mIRFrac N γ ε x steps t = (mIR N γ ε x steps t : ℝ) / (N : ℝ) := rfl

/-- Contact intensity `p(t)` along the Agent-Based Model 1 trajectory. -/
noncomputable def pIntensity (N : ℕ) (γ ε : ℝ) (x : Fin N → ℕ) (steps : ℕ → StepData N)
    (t : ℕ) : ℝ :=
  pIntensityStep N γ x (abmState N γ ε x steps t)

lemma pIntensity_def (N : ℕ) (γ ε : ℝ) (x : Fin N → ℕ) (steps : ℕ → StepData N) (t : ℕ) :
    pIntensity N γ ε x steps t = pIntensityStep N γ x (abmState N γ ε x steps t) := rfl

/-- Normalized daily contact pool `n(t) = N(t) / N`. -/
noncomputable def nContactsFrac (N : ℕ) (γ ε : ℝ) (x : Fin N → ℕ) (steps : ℕ → StepData N)
    (t : ℕ) : ℝ :=
  (nContactsStep N γ x (abmState N γ ε x steps t) : ℝ) / (N : ℝ)

lemma nContactsFrac_def (N : ℕ) (γ ε : ℝ) (x : Fin N → ℕ) (steps : ℕ → StepData N) (t : ℕ) :
    nContactsFrac N γ ε x steps t =
      (nContactsStep N γ x (abmState N γ ε x steps t) : ℝ) / (N : ℝ) := rfl

/-- Total agent count is conserved (`S(t) + E(t) + I(t) + R(t) = N`) at every day `t`. -/
theorem abmCount_sum_eq_N (N : ℕ) (γ ε : ℝ) (x : Fin N → ℕ) (steps : ℕ → StepData N) (t : ℕ) :
    sCount N γ ε x steps t + eCount N γ ε x steps t +
      iCount N γ ε x steps t + rCount N γ ε x steps t = N := by
  unfold sCount eCount iCount rCount
  have h1 :
      (Finset.univ.filter fun k ↦ abmState N γ ε x steps t k = .S).card +
      (Finset.univ.filter fun k ↦ abmState N γ ε x steps t k = .E).card =
      (Finset.univ.filter fun k ↦
        abmState N γ ε x steps t k = .S ∨ abmState N γ ε x steps t k = .E).card := by
    rw [← Finset.card_union_of_disjoint, Finset.filter_or]
    rw [Finset.disjoint_filter]
    intro k _ hS hE; rw [hS] at hE; cases hE
  have h2 :
      (Finset.univ.filter fun k ↦ abmState N γ ε x steps t k = .I).card +
      (Finset.univ.filter fun k ↦ abmState N γ ε x steps t k = .R).card =
      (Finset.univ.filter fun k ↦
        abmState N γ ε x steps t k = .I ∨ abmState N γ ε x steps t k = .R).card := by
    rw [← Finset.card_union_of_disjoint, Finset.filter_or]
    rw [Finset.disjoint_filter]
    intro k _ hI hR; rw [hI] at hR; cases hR
  rw [add_assoc, h1, h2, ← Finset.card_union_of_disjoint]
  · have huniv :
        (Finset.univ.filter fun k ↦
          abmState N γ ε x steps t k = .S ∨ abmState N γ ε x steps t k = .E) ∪
        (Finset.univ.filter fun k ↦
          abmState N γ ε x steps t k = .I ∨ abmState N γ ε x steps t k = .R) = Finset.univ := by
      ext k
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      cases abmState N γ ε x steps t k <;> simp
    rw [huniv, Finset.card_univ, Fintype.card_fin]
  · rw [Finset.disjoint_filter]
    intro k _ hSE hIR
    rcases hSE with hS | hE <;> rcases hIR with hI | hR <;> simp_all

/-- Exact daily compartment count balance equations for Agent-Based Model 1:
`S(t + 1) + M_{se}(t + 1) = S(t)`, `E(t + 1) + M_{ei}(t + 1) = E(t) + M_{se}(t + 1)`,
`I(t + 1) + M_{ir}(t + 1) = I(t) + M_{ei}(t + 1)`, and `R(t + 1) = R(t) + M_{ir}(t + 1)`. -/
theorem abmCount_balance (N : ℕ) (γ ε : ℝ) (x : Fin N → ℕ) (steps : ℕ → StepData N) (t : ℕ) :
    sCount N γ ε x steps (t + 1) + mSE N γ ε x steps t = sCount N γ ε x steps t ∧
    eCount N γ ε x steps (t + 1) + mEI N γ ε x steps t =
      eCount N γ ε x steps t + mSE N γ ε x steps t ∧
    iCount N γ ε x steps (t + 1) + mIR N γ ε x steps t =
      iCount N γ ε x steps t + mEI N γ ε x steps t ∧
    rCount N γ ε x steps (t + 1) = rCount N γ ε x steps t + mIR N γ ε x steps t := by
  have hstep : ∀ k : Fin N, abmState N γ ε x steps (t + 1) k =
      abmStep N γ x (steps t) (abmState N γ ε x steps t) k := fun _ ↦ rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold sCount mSE
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext k
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      have hk := hstep k
      unfold abmStep at hk
      cases hzk : abmState N γ ε x steps t k <;> rw [hzk] at hk <;> dsimp only at hk
      · by_cases hlt : ((steps t).1.symm k).val <
            nContactsStep N γ x (abmState N γ ε x steps t) <;> simp [hk, hlt]
      · by_cases h : (steps t).2.1 k <;> simp [hk, h]
      · by_cases h : (steps t).2.2 k <;> simp [hk, h]
      · simp [hk]
    · rw [Finset.disjoint_filter]
      intro k _ hS1 hSE
      rw [hSE.2] at hS1; cases hS1
  · unfold eCount mEI mSE
    have hL :
        (Finset.univ.filter fun k ↦ abmState N γ ε x steps (t + 1) k = .E).card +
        (Finset.univ.filter fun k ↦
          abmState N γ ε x steps t k = .E ∧ abmState N γ ε x steps (t + 1) k = .I).card =
        ((Finset.univ.filter fun k ↦ abmState N γ ε x steps (t + 1) k = .E) ∪
         (Finset.univ.filter fun k ↦
           abmState N γ ε x steps t k = .E ∧ abmState N γ ε x steps (t + 1) k = .I)).card := by
      rw [Finset.card_union_of_disjoint]
      rw [Finset.disjoint_filter]; intro k _ h1 h2; rw [h2.2] at h1; cases h1
    have hR :
        (Finset.univ.filter fun k ↦ abmState N γ ε x steps t k = .E).card +
        (Finset.univ.filter fun k ↦
          abmState N γ ε x steps t k = .S ∧ abmState N γ ε x steps (t + 1) k = .E).card =
        ((Finset.univ.filter fun k ↦ abmState N γ ε x steps t k = .E) ∪
         (Finset.univ.filter fun k ↦
           abmState N γ ε x steps t k = .S ∧ abmState N γ ε x steps (t + 1) k = .E)).card := by
      rw [Finset.card_union_of_disjoint]
      rw [Finset.disjoint_filter]; intro k _ h1 h2; rw [h2.1] at h1; cases h1
    rw [hL, hR]; congr 1; ext k
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    have hk := hstep k
    unfold abmStep at hk
    cases hzk : abmState N γ ε x steps t k <;> rw [hzk] at hk <;> dsimp only at hk
    · by_cases hlt : ((steps t).1.symm k).val <
          nContactsStep N γ x (abmState N γ ε x steps t) <;> simp [hk, hlt]
    · by_cases h : (steps t).2.1 k <;> simp [hk, h]
    · by_cases h : (steps t).2.2 k <;> simp [hk, h]
    · simp [hk]
  · unfold iCount mIR mEI
    have hL :
        (Finset.univ.filter fun k ↦ abmState N γ ε x steps (t + 1) k = .I).card +
        (Finset.univ.filter fun k ↦
          abmState N γ ε x steps t k = .I ∧ abmState N γ ε x steps (t + 1) k = .R).card =
        ((Finset.univ.filter fun k ↦ abmState N γ ε x steps (t + 1) k = .I) ∪
         (Finset.univ.filter fun k ↦
           abmState N γ ε x steps t k = .I ∧ abmState N γ ε x steps (t + 1) k = .R)).card := by
      rw [Finset.card_union_of_disjoint]
      rw [Finset.disjoint_filter]; intro k _ h1 h2; rw [h2.2] at h1; cases h1
    have hR :
        (Finset.univ.filter fun k ↦ abmState N γ ε x steps t k = .I).card +
        (Finset.univ.filter fun k ↦
          abmState N γ ε x steps t k = .E ∧ abmState N γ ε x steps (t + 1) k = .I).card =
        ((Finset.univ.filter fun k ↦ abmState N γ ε x steps t k = .I) ∪
         (Finset.univ.filter fun k ↦
           abmState N γ ε x steps t k = .E ∧ abmState N γ ε x steps (t + 1) k = .I)).card := by
      rw [Finset.card_union_of_disjoint]
      rw [Finset.disjoint_filter]; intro k _ h1 h2; rw [h2.1] at h1; cases h1
    rw [hL, hR]; congr 1; ext k
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    have hk := hstep k
    unfold abmStep at hk
    cases hzk : abmState N γ ε x steps t k <;> rw [hzk] at hk <;> dsimp only at hk
    · by_cases hlt : ((steps t).1.symm k).val <
          nContactsStep N γ x (abmState N γ ε x steps t) <;> simp [hk, hlt]
    · by_cases h : (steps t).2.1 k <;> simp [hk, h]
    · by_cases h : (steps t).2.2 k <;> simp [hk, h]
    · simp [hk]
  · unfold rCount mIR
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext k
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      have hk := hstep k
      unfold abmStep at hk
      cases hzk : abmState N γ ε x steps t k <;> rw [hzk] at hk <;> dsimp only at hk
      · by_cases hlt : ((steps t).1.symm k).val <
            nContactsStep N γ x (abmState N γ ε x steps t) <;> simp [hk, hlt]
      · by_cases h : (steps t).2.1 k <;> simp [hk, h]
      · by_cases h : (steps t).2.2 k <;> simp [hk, h]
      · simp [hk]
    · rw [Finset.disjoint_filter]
      intro k _ h1 h2; rw [h2.1] at h1; cases h1

/-- Normalized daily compartment fraction balance equations for Agent-Based Model 1 (`1 ≤ N`). -/
theorem abmFrac_balance {N : ℕ} (hN : 1 ≤ N) (γ ε : ℝ) (x : Fin N → ℕ)
    (steps : ℕ → StepData N) (t : ℕ) :
    sFrac N γ ε x steps (t + 1) = sFrac N γ ε x steps t - mSEFrac N γ ε x steps t ∧
    eFrac N γ ε x steps (t + 1) =
      eFrac N γ ε x steps t + mSEFrac N γ ε x steps t - mEIFrac N γ ε x steps t ∧
    iFrac N γ ε x steps (t + 1) =
      iFrac N γ ε x steps t + mEIFrac N γ ε x steps t - mIRFrac N γ ε x steps t ∧
    rFrac N γ ε x steps (t + 1) = rFrac N γ ε x steps t + mIRFrac N γ ε x steps t := by
  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  obtain ⟨hS, hE, hI, hR⟩ := abmCount_balance N γ ε x steps t
  have hSR : (sCount N γ ε x steps (t + 1) : ℝ) + (mSE N γ ε x steps t : ℝ) =
      (sCount N γ ε x steps t : ℝ) := by exact_mod_cast hS
  have hER : (eCount N γ ε x steps (t + 1) : ℝ) + (mEI N γ ε x steps t : ℝ) =
      (eCount N γ ε x steps t : ℝ) + (mSE N γ ε x steps t : ℝ) := by exact_mod_cast hE
  have hIR : (iCount N γ ε x steps (t + 1) : ℝ) + (mIR N γ ε x steps t : ℝ) =
      (iCount N γ ε x steps t : ℝ) + (mEI N γ ε x steps t : ℝ) := by exact_mod_cast hI
  have hRR : (rCount N γ ε x steps (t + 1) : ℝ) =
      (rCount N γ ε x steps t : ℝ) + (mIR N γ ε x steps t : ℝ) := by exact_mod_cast hR
  unfold sFrac eFrac iFrac rFrac mSEFrac mEIFrac mIRFrac
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp [hNne] <;> linarith

/-! ### Agent-Based Model 2 (Renewal / Age-of-Infection Model) -/

/-- Compartment states in Agent-Based Model 2: Susceptible (`S`), newly infected (`nu`, lasting
one day), and Removed (`R`). -/
inductive RenewalState : Type
  | S
  | nu
  | R
  deriving DecidableEq, Repr

/-- Finite enumeration of the three renewal compartment states. -/
instance instFintypeRenewalState : Fintype RenewalState where
  elems := {.S, .nu, .R}
  complete := fun x ↦ by cases x <;> simp

/-- Single-day state and future contact schedule update in Agent-Based Model 2. -/
def abm2Step (N : ℕ) (x : Fin N → ℕ) (tau : Fin N → ℕ → ℕ) (perm : Equiv.Perm (Fin N))
    (t : ℕ) (state : (Fin N → RenewalState) × (ℕ → ℕ)) :
    (Fin N → RenewalState) × (ℕ → ℕ) :=
  let z := state.1
  let sched := state.2
  let sched' : ℕ → ℕ := fun τ ↦
    sched τ + ∑ k : Fin N, if z k = .nu then
      (Finset.range (x k)).filter (fun j ↦ tau k j + t = τ) |>.card else 0
  let z' : Fin N → RenewalState := fun k ↦
    match z k with
    | .nu => .R
    | .R => .R
    | .S => if (perm.symm k).val < min (sched t) N then .nu else .S
  (z', sched')

/-- Total population size `S_2(t) + ν_2(t) + R_2(t) = N` is preserved by every step of
Agent-Based Model 2. -/
theorem abm2Step_count_sum_eq_N (N : ℕ) (x : Fin N → ℕ) (tau : Fin N → ℕ → ℕ)
    (perm : Equiv.Perm (Fin N)) (t : ℕ) (state : (Fin N → RenewalState) × (ℕ → ℕ)) :
    let z' := (abm2Step N x tau perm t state).1
    (Finset.univ.filter fun k ↦ z' k = .S).card +
    (Finset.univ.filter fun k ↦ z' k = .nu).card +
    (Finset.univ.filter fun k ↦ z' k = .R).card = N := by
  dsimp only
  set z' := (abm2Step N x tau perm t state).1
  have h1 :
      (Finset.univ.filter fun k ↦ z' k = .S).card +
      (Finset.univ.filter fun k ↦ z' k = .nu).card =
      (Finset.univ.filter fun k ↦ z' k = .S ∨ z' k = .nu).card := by
    rw [← Finset.card_union_of_disjoint, Finset.filter_or]
    rw [Finset.disjoint_filter]; intro k _ hS hnu; rw [hS] at hnu; cases hnu
  rw [h1, ← Finset.card_union_of_disjoint]
  · have huniv :
        (Finset.univ.filter fun k ↦ z' k = .S ∨ z' k = .nu) ∪
        (Finset.univ.filter fun k ↦ z' k = .R) = Finset.univ := by
      ext k
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      cases z' k <;> simp
    rw [huniv, Finset.card_univ, Fintype.card_fin]
  · rw [Finset.disjoint_filter]
    intro k _ hSnu hR
    rcases hSnu with hS | hnu <;> simp_all

end Papers.arxiv_2212_04545

end
