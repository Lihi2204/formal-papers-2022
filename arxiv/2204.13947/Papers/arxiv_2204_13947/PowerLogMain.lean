module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kaito Kawaai, Yugo Maruyama, and Fumihiko Nakano, "Limiting distribution of extremal eigenvalues of
d-dimensional random Schrödinger operator", arXiv:2204.13947, https://arxiv.org/abs/2204.13947
(published in Rev. Math. Phys. 35(2), 2023, 2250041, DOI: 10.1142/S0129055X22500416). Original
paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2204_13947.Defs
public import Papers.arxiv_2204_13947.LatticeSumAsymptotics
public import Papers.arxiv_2204_13947.PoissonPointProcess
public import Papers.arxiv_2204_13947.PowerLogTail

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Probability.Independence.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Extremal Eigenvalue Scaling for Power-Log Tail Potentials

Proof of Lemma 3, Lemma 4, and Theorem 3(1)–(2) of Kawaai, Maruyama, and Nakano
(`arXiv:2204.13947`, Sections 1 and 4) for the power-log tail family
$f_{p, k}(x) = x^p (\log x)^{-k}$ ($p > 0$, $k \in \mathbb{N} \cup \{0\}$).

## Main declarations

* Subcritical scaling constants and functions (`α * p < d`): `subcriticalGammaCubeConst`,
  `subcriticalGammaCube`, `subcriticalGammaSphereConst`, `subcriticalGammaSphere`,
  `subcriticalGammaCubeConst_one_eq_sphere`, and `subcriticalGammaSphereConst_lt_cubeConst`.
* Subcritical regime results: `lemma3_subcritical_cube`, `theorem3_part1_cube`,
  `theorem3_part1_cube_of_eventuallyEq`, `theorem3_part1_one_dim`, `lemma3_subcritical_ball`,
  `theorem3_part1_hamiltonianPointProcess_tendsto_poisson`,
  `not_assumption2_subcriticalGammaSphere_of_two_le`, and
  `not_assumption2_subcriticalGammaSphere_of_eventuallyEq`.
* Critical scaling constants and functions (`α * p = d`): `criticalGammaConst`, `criticalGamma`,
  `criticalGammaRepConst`, and `criticalGammaRep`.
* Critical regime results: `lemma4_critical`, `theorem3_part2`, `theorem3_part2_of_eventuallyEq`,
  `theorem3_part2_paper_const`, `theorem3_part2_hamiltonianPointProcess_tendsto_poisson`,
  `not_assumption2_criticalGamma_of_ne_one`, and `not_assumption2_criticalGamma_of_eventuallyEq`.
* Concrete existence and inhabited counterexample witnesses: `exists_iid_fPowerLogTail`,
  `exists_iid_subcritical_poisson_and_not_sphere`, and
  `exists_iid_critical_poisson_and_not_paper_const`.

## Source correspondence

* Section 1 (`main.tex` lines 588–736): power-log family $f_{p, k}$ and Theorem 3(1)–(2).
* Section 4 (`main.tex` lines 2495–3155): proof of Theorem 3 via Lemma 3 (subcritical case
  $\alpha p < d$) and Lemma 4 (critical case $\alpha p = d$).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2204_13947

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Topology

/-! ### 1. Subcritical scaling constants (`α * p < d`) -/

/-- Corrected subcritical scaling prefactor on the lattice cube `[-L, L]^d`:
`(∫_{[-1, 1]^d} |y|^{-α p} dy) * (d / (d - α p))^k`. -/
def subcriticalGammaCubeConst (d : ℕ) (α p : ℝ) (k : ℕ) : ℝ :=
  cubeRpowIntegral d (α * p) * ((d : ℝ) / ((d : ℝ) - α * p)) ^ k

/-- Definitional expansion of `subcriticalGammaCubeConst`. -/
theorem subcriticalGammaCubeConst_def (d : ℕ) (α p : ℝ) (k : ℕ) :
    subcriticalGammaCubeConst d α p k =
      cubeRpowIntegral d (α * p) * ((d : ℝ) / ((d : ℝ) - α * p)) ^ k :=
  rfl

/-- Corrected subcritical scaling sequence `Γ_L = subcriticalGammaCubeConst d α p k * L^{d - α p}`
on `box d L`. -/
def subcriticalGammaCube (d : ℕ) (α p : ℝ) (k L : ℕ) : ℝ :=
  subcriticalGammaCubeConst d α p k * (L : ℝ) ^ ((d : ℝ) - α * p)

/-- Definitional expansion of `subcriticalGammaCube`. -/
theorem subcriticalGammaCube_def (d : ℕ) (α p : ℝ) (k L : ℕ) :
    subcriticalGammaCube d α p k L =
      subcriticalGammaCubeConst d α p k * (L : ℝ) ^ ((d : ℝ) - α * p) :=
  rfl

/-- Paper's spherical subcritical scaling prefactor:
`(|S^{d-1}| / (d - α p)) * (d / (d - α p))^k`. -/
def subcriticalGammaSphereConst (d : ℕ) (α p : ℝ) (k : ℕ) : ℝ :=
  (unitSphereArea d / ((d : ℝ) - α * p)) * ((d : ℝ) / ((d : ℝ) - α * p)) ^ k

/-- Definitional expansion of `subcriticalGammaSphereConst`. -/
theorem subcriticalGammaSphereConst_def (d : ℕ) (α p : ℝ) (k : ℕ) :
    subcriticalGammaSphereConst d α p k =
      (unitSphereArea d / ((d : ℝ) - α * p)) * ((d : ℝ) / ((d : ℝ) - α * p)) ^ k :=
  rfl

/-- Paper's spherical subcritical scaling sequence
`Γ_L = subcriticalGammaSphereConst d α p k * L^{d - α p}`. -/
def subcriticalGammaSphere (d : ℕ) (α p : ℝ) (k L : ℕ) : ℝ :=
  subcriticalGammaSphereConst d α p k * (L : ℝ) ^ ((d : ℝ) - α * p)

/-- Definitional expansion of `subcriticalGammaSphere`. -/
theorem subcriticalGammaSphere_def (d : ℕ) (α p : ℝ) (k L : ℕ) :
    subcriticalGammaSphere d α p k L =
      subcriticalGammaSphereConst d α p k * (L : ℝ) ^ ((d : ℝ) - α * p) :=
  rfl

private lemma subcriticalGammaCubeConst_pos {d : ℕ} (hd : 1 ≤ d) {α p : ℝ} (hlt : α * p < d)
    (k : ℕ) : 0 < subcriticalGammaCubeConst d α p k := by
  rw [subcriticalGammaCubeConst_def]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  exact mul_pos (cubeRpowIntegral_pos hd hlt)
    (pow_pos (div_pos hd_pos (sub_pos.mpr hlt)) k)

private lemma subcriticalGammaSphereConst_pos {d : ℕ} (hd : 1 ≤ d) {α p : ℝ} (hlt : α * p < d)
    (k : ℕ) : 0 < subcriticalGammaSphereConst d α p k := by
  rw [subcriticalGammaSphereConst_def]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  exact mul_pos (div_pos (unitSphereArea_pos hd) (sub_pos.mpr hlt))
    (pow_pos (div_pos hd_pos (sub_pos.mpr hlt)) k)

private lemma tendsto_subcritical_mul_rpow {d : ℕ} {α p γ : ℝ} (hγ : 0 < γ) (hlt : α * p < d) :
    Filter.Tendsto (fun L : ℕ ↦ γ * (L : ℝ) ^ ((d : ℝ) - α * p)) Filter.atTop Filter.atTop :=
  Filter.Tendsto.const_mul_atTop hγ
    ((tendsto_rpow_atTop (sub_pos.mpr hlt)).comp tendsto_natCast_atTop_atTop)

/-- In dimension `d = 1`, the cube and spherical subcritical constants coincide. -/
theorem subcriticalGammaCubeConst_one_eq_sphere {α p : ℝ} (hlt : α * p < 1) (k : ℕ) :
    subcriticalGammaCubeConst 1 α p k = subcriticalGammaSphereConst 1 α p k := by
  simp only [subcriticalGammaCubeConst_def, subcriticalGammaSphereConst_def,
    cubeRpowIntegral_one hlt, unitSphereArea_one, Nat.cast_one]

/-- In dimensions `d ≥ 2` with `α * p < d`, the spherical subcritical constant is strictly
smaller than the lattice-cube constant. -/
theorem subcriticalGammaSphereConst_lt_cubeConst {d : ℕ} (hd : 2 ≤ d) {α p : ℝ}
    (hlt : α * p < d) (k : ℕ) :
    subcriticalGammaSphereConst d α p k < subcriticalGammaCubeConst d α p k := by
  rw [subcriticalGammaSphereConst_def, subcriticalGammaCubeConst_def]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  exact mul_lt_mul_of_pos_right (unitSphereArea_div_lt_cubeRpowIntegral hd hlt)
    (pow_pos (div_pos hd_pos (sub_pos.mpr hlt)) k)

/-! ### 2. Right inverse of `fPowerLog` and binomial site-exceedance expansion -/

private def fPowerLogInv (p : ℝ) (k : ℕ) (z : ℝ) : ℝ :=
  Function.invFunOn (fPowerLog p k) (Set.Ici (fPowerLogThreshold p k + 1)) z

private lemma one_lt_fPowerLog_threshold_add_one {p : ℝ} (hp : 0 < p) (k : ℕ) :
    1 < fPowerLog p k (fPowerLogThreshold p k + 1) := by
  have hle := exp_div_add_one_le_fPowerLogThreshold (p := p) k
  exact (one_lt_fPowerLog_fPowerLogThreshold hp k).trans
    ((strictMonoOn_fPowerLog hp k) hle (hle.trans (by linarith)) (by linarith))

private lemma surjOn_fPowerLog_Ici {p : ℝ} (hp : 0 < p) (k : ℕ) :
    Set.SurjOn (fPowerLog p k) (Set.Ici (fPowerLogThreshold p k + 1))
      (Set.Ici (fPowerLog p k (fPowerLogThreshold p k + 1))) := by
  have hsub : Set.Ici (fPowerLogThreshold p k + 1) ⊆ Set.Ioi 1 := fun x hx ↦ by
    have h1 := one_lt_fPowerLogThreshold p k
    have h2 : fPowerLogThreshold p k + 1 ≤ x := Set.mem_Ici.mp hx
    exact Set.mem_Ioi.mpr (by linarith)
  exact intermediate_value_Ici ((contDiffOn_fPowerLog p k (n := 1)).continuousOn.mono hsub)
    (tendsto_fPowerLog_atTop hp k)

private lemma fPowerLogThreshold_add_one_le_fPowerLogInv {p : ℝ} (hp : 0 < p) (k : ℕ) {z : ℝ}
    (hz : fPowerLog p k (fPowerLogThreshold p k + 1) ≤ z) :
    fPowerLogThreshold p k + 1 ≤ fPowerLogInv p k z :=
  Function.invFunOn_mem (surjOn_fPowerLog_Ici hp k hz)

private lemma fPowerLog_fPowerLogInv {p : ℝ} (hp : 0 < p) (k : ℕ) {z : ℝ}
    (hz : fPowerLog p k (fPowerLogThreshold p k + 1) ≤ z) :
    fPowerLog p k (fPowerLogInv p k z) = z :=
  Function.invFunOn_eq (surjOn_fPowerLog_Ici hp k hz)

private lemma tendsto_log_fPowerLogInv_div_log_comp {p : ℝ} (hp : 0 < p) (k : ℕ)
    {u : ℕ → ℝ} (hu : Filter.Tendsto u Filter.atTop Filter.atTop) :
    Filter.Tendsto (fun L : ℕ ↦ Real.log (fPowerLogInv p k (u L)) / Real.log (u L))
      Filter.atTop (𝓝 (1 / p)) := by
  refine (tendsto_log_fPowerLogInv_div_log hp (k := k)
    (R := fPowerLogThreshold p k + 1) (by linarith [one_lt_fPowerLogThreshold p k]) ?_).comp hu
  filter_upwards [eventually_ge_atTop (fPowerLog p k (fPowerLogThreshold p k + 1))] with z hz
  exact ⟨fPowerLogThreshold_add_one_le_fPowerLogInv hp k hz, fPowerLog_fPowerLogInv hp k hz⟩

private lemma tendsto_finset_sum_atTop {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℝ) (a : ι → ℝ)
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (𝓝 (a i))) :
    Filter.Tendsto (fun n ↦ ∑ i ∈ s, f i n) Filter.atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma fPowerLogTail_iff_fPowerLogInv_le {p : ℝ} (hp : 0 < p) (k : ℕ) {z t : ℝ}
    (hz : fPowerLog p k (fPowerLogThreshold p k + 1) ≤ z) :
    (0 < t ∧ z ≤ fPowerLogTail p k t) ↔ fPowerLogInv p k z ≤ t := by
  set y := fPowerLogInv p k z
  have hy_mem := fPowerLogThreshold_add_one_le_fPowerLogInv hp k hz
  have hy_eq := fPowerLog_fPowerLogInv hp k hz
  have hz_gt1 : 1 < z := (one_lt_fPowerLog_threshold_add_one hp k).trans_le hz
  have hbase : Real.exp ((k : ℝ) / p + 1) ≤ fPowerLogThreshold p k :=
    exp_div_add_one_le_fPowerLogThreshold k
  constructor
  · rintro ⟨_, hle⟩
    by_contra hlt; push Not at hlt
    rcases le_or_gt t (fPowerLogThreshold p k) with ht_th | ht_gt
    · rw [fPowerLogTail_eq_one_of_le p k ht_th] at hle; linarith
    · have ht1 : ¬ t ≤ 1 := by linarith [one_lt_fPowerLogThreshold p k]
      have hf_ge1 : 0 ≤ fPowerLog p k t - 1 := by
        have hm := (strictMonoOn_fPowerLog hp k).monotoneOn hbase (hbase.trans ht_gt.le) ht_gt.le
        linarith [one_lt_fPowerLog_fPowerLogThreshold hp k]
      have hsm_le1 : Real.smoothTransition (t - fPowerLogThreshold p k) ≤ 1 :=
        Real.smoothTransition.le_one _
      have htail_le : fPowerLogTail p k t ≤ fPowerLog p k t := by
        rw [fPowerLogTail_def, ite_eq_right ht1]; nlinarith
      have hf_lt : fPowerLog p k t < fPowerLog p k y :=
        strictMonoOn_fPowerLog hp k (hbase.trans ht_gt.le) (hbase.trans (by linarith)) hlt
      linarith
  · intro hyt
    have ht_th1 : fPowerLogThreshold p k + 1 ≤ t := hy_mem.trans hyt
    refine ⟨by linarith [one_lt_fPowerLogThreshold p k], ?_⟩
    rw [fPowerLogTail_eq_fPowerLog_of_le p k ht_th1, ← hy_eq]
    exact (strictMonoOn_fPowerLog hp k).monotoneOn
      (hbase.trans (by linarith)) (hbase.trans (by linarith)) hyt

private lemma siteExceedProb_fPowerLogTail_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {α p : ℝ} (hα : 0 ≤ α) (hp : 0 < p) (k : ℕ)
    {X : (Fin d → ℤ) → Ω → ℝ}
    (hIdent : ∀ n, ProbabilityTheory.IdentDistrib (X n) (X 0) P P)
    (hTail : HasTailInv (P.map (X 0)) (fPowerLogTail p k))
    {Γ : ℕ → ℝ} {L : ℕ} (hΓL : 0 < Γ L) {x : ℝ}
    (hΓx : fPowerLog p k (fPowerLogThreshold p k + 1) ≤ Γ L * x) (n : Fin d → ℤ) :
    siteExceedProb P α X (fPowerLogTail p k) Γ L n x =
      (1 / (Γ L * x)) * (1 / (bracket n) ^ (α * p)) *
        (1 + α * Real.log (bracket n) / Real.log (fPowerLogInv p k (Γ L * x))) ^ k := by
  set z := Γ L * x
  set y := fPowerLogInv p k z
  have hy_mem := fPowerLogThreshold_add_one_le_fPowerLogInv hp k hΓx
  have hy_eq := fPowerLog_fPowerLogInv hp k hΓx
  have hy1 : 1 < y := by linarith [one_lt_fPowerLogThreshold p k]
  have hy0 : 0 < y := zero_lt_one.trans hy1
  have hlog_y_pos : 0 < Real.log y := Real.log_pos hy1
  have hb_pos : 0 < bracket n := bracket_pos n
  have hba_ge1 : 1 ≤ (bracket n) ^ α := Real.one_le_rpow (one_le_bracket n) hα
  have hba_pos : 0 < (bracket n) ^ α := Real.rpow_pos_of_pos hb_pos α
  have hset : {ω | 0 < potentialVal α (fun m ↦ X m ω) n ∧
      x ≤ fPowerLogTail p k (potentialVal α (fun m ↦ X m ω) n) / Γ L} =
      X n ⁻¹' Set.Ici ((bracket n) ^ α * y) := by
    ext ω
    simp only [potentialVal_def, le_div_iff₀ hΓL, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ici]
    rw [mul_comm x (Γ L), fPowerLogTail_iff_fPowerLogInv_le hp k hΓx]
    exact le_div_iff₀' hba_pos
  rw [siteExceedProb_def, hset, Measure.real,
    ← Measure.map_apply_of_aemeasurable (hIdent n).aemeasurable_fst measurableSet_Ici,
    (hIdent n).map_eq, ← Measure.real,
    (hasTailInv_def _ _).mp hTail _ (mul_pos hba_pos hy0),
    fPowerLogTail_eq_fPowerLog_of_le p k
      (hy_mem.trans (le_mul_of_one_le_left hy0.le hba_ge1)), fPowerLog_def]
  have hlog_prod : Real.log ((bracket n) ^ α * y) =
      Real.log y * (1 + α * Real.log (bracket n) / Real.log y) := by
    rw [Real.log_mul hba_pos.ne' hy0.ne', Real.log_rpow hb_pos]
    field_simp [hlog_y_pos.ne']; ring
  have hrpow_prod : ((bracket n) ^ α * y) ^ p = (bracket n) ^ (α * p) * y ^ p := by
    rw [Real.mul_rpow hba_pos.le hy0.le, ← Real.rpow_mul hb_pos.le]
  have hy_id : (Real.log y) ^ k / y ^ p = 1 / z := by
    have hfy := hy_eq; rw [fPowerLog_def] at hfy; rw [← hfy, one_div, inv_div]
  rw [hlog_prod, hrpow_prod, mul_pow, ← hy_id]
  field_simp [(Real.rpow_pos_of_pos hb_pos (α * p)).ne', (Real.rpow_pos_of_pos hy0 p).ne']

private lemma sum_siteExceedProb_eq_binomial {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {α p : ℝ} (hα : 0 ≤ α) (hp : 0 < p) (k : ℕ)
    {X : (Fin d → ℤ) → Ω → ℝ}
    (hIdent : ∀ n, ProbabilityTheory.IdentDistrib (X n) (X 0) P P)
    (hTail : HasTailInv (P.map (X 0)) (fPowerLogTail p k))
    {Γ : ℕ → ℝ} {L : ℕ} (hΓL : 0 < Γ L) {x : ℝ}
    (hΓx : fPowerLog p k (fPowerLogThreshold p k + 1) ≤ Γ L * x)
    (S : Finset (Fin d → ℤ)) :
    ∑ n ∈ S, siteExceedProb P α X (fPowerLogTail p k) Γ L n x =
      ∑ l ∈ Finset.range (k + 1),
        (1 / (Γ L * x)) * (k.choose l : ℝ) *
          (α / Real.log (fPowerLogInv p k (Γ L * x))) ^ l *
          ∑ n ∈ S, (Real.log (bracket n)) ^ l / (bracket n) ^ (α * p) := by
  set y := fPowerLogInv p k (Γ L * x)
  have hterm : ∀ n ∈ S, siteExceedProb P α X (fPowerLogTail p k) Γ L n x =
      ∑ l ∈ Finset.range (k + 1),
        (1 / (Γ L * x)) * (k.choose l : ℝ) * (α / Real.log y) ^ l *
          ((Real.log (bracket n)) ^ l / (bracket n) ^ (α * p)) := by
    intro n _
    rw [siteExceedProb_fPowerLogTail_eq hα hp k hIdent hTail hΓL hΓx n,
      add_comm 1, add_pow]
    simp only [one_pow, mul_one, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [mul_div_right_comm, mul_pow]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [Finset.mul_sum]

/-! ### 3. Lemma 3 and Theorem 3(1): Subcritical regime (`α * p < d`) -/

private lemma tendsto_sum_subcritical_gen {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {α p : ℝ} (hα : 0 ≤ α) (hp : 0 < p) (hlt : α * p < d) (k : ℕ)
    {X : (Fin d → ℤ) → Ω → ℝ}
    (hIdent : ∀ n, ProbabilityTheory.IdentDistrib (X n) (X 0) P P)
    (hTail : HasTailInv (P.map (X 0)) (fPowerLogTail p k))
    {γ I : ℝ} (hγ : 0 < γ)
    {S : ℕ → Finset (Fin d → ℤ)}
    (hS : ∀ l : ℕ, Filter.Tendsto (fun L : ℕ ↦
      (∑ n ∈ S L, (Real.log (bracket n)) ^ l / (bracket n) ^ (α * p)) /
        ((L : ℝ) ^ ((d : ℝ) - α * p) * (Real.log (L : ℝ)) ^ l)) Filter.atTop (𝓝 I))
    {x : ℝ} (hx : 0 < x) :
    Filter.Tendsto (fun L : ℕ ↦
      ∑ n ∈ S L, siteExceedProb P α X (fPowerLogTail p k)
        (fun M ↦ γ * (M : ℝ) ^ ((d : ℝ) - α * p)) L n x)
      Filter.atTop (𝓝 ((I / γ) * ((d : ℝ) / ((d : ℝ) - α * p)) ^ k * (1 / x))) := by
  let Γ : ℕ → ℝ := fun L ↦ γ * (L : ℝ) ^ ((d : ℝ) - α * p)
  have hΓ_top := tendsto_subcritical_mul_rpow (d := d) hγ hlt
  have hΓx_top := Filter.Tendsto.atTop_mul_const hx hΓ_top
  have hlogL_top : Filter.Tendsto (fun L : ℕ ↦ Real.log (L : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hinv_ratio := tendsto_log_fPowerLogInv_div_log_comp hp k hΓx_top
  have hlog_Γx_div_L : Filter.Tendsto
      (fun L : ℕ ↦ Real.log (Γ L * x) / Real.log (L : ℝ))
      Filter.atTop (𝓝 ((d : ℝ) - α * p)) := by
    have h0 := tendsto_const_nhds (x := Real.log (γ * x)).div_atTop hlogL_top
    refine (by simpa using h0.add tendsto_const_nhds :
      Filter.Tendsto (fun L : ℕ ↦ Real.log (γ * x) / Real.log (L : ℝ) + ((d : ℝ) - α * p))
        Filter.atTop (𝓝 ((d : ℝ) - α * p))).congr' ?_
    filter_upwards [eventually_gt_atTop 1] with L hL
    have hL1 : (1 : ℝ) < L := by exact_mod_cast hL
    have hL_pos : (0 : ℝ) < L := zero_lt_one.trans hL1
    have hΓx_eq : Γ L * x = (γ * x) * (L : ℝ) ^ ((d : ℝ) - α * p) := by dsimp [Γ]; ring
    rw [hΓx_eq, Real.log_mul (mul_pos hγ hx).ne' (Real.rpow_pos_of_pos hL_pos _).ne',
      Real.log_rpow hL_pos, add_div, mul_div_cancel_right₀ _ (Real.log_pos hL1).ne']
  have hlog_y_div_L : Filter.Tendsto
      (fun L : ℕ ↦ Real.log (fPowerLogInv p k (Γ L * x)) / Real.log (L : ℝ))
      Filter.atTop (𝓝 (((d : ℝ) - α * p) / p)) := by
    have hmul := hinv_ratio.mul hlog_Γx_div_L
    have hlim_eq : (1 / p) * ((d : ℝ) - α * p) = ((d : ℝ) - α * p) / p := by ring
    rw [hlim_eq] at hmul
    refine hmul.congr' ?_
    filter_upwards [hΓx_top.eventually_gt_atTop 1] with L hΓx1
    exact div_mul_div_cancel₀ (Real.log_pos hΓx1).ne'
  have hlog_L_div_y : Filter.Tendsto
      (fun L : ℕ ↦ Real.log (L : ℝ) / Real.log (fPowerLogInv p k (Γ L * x)))
      Filter.atTop (𝓝 (p / ((d : ℝ) - α * p))) := by
    have hinv := hlog_y_div_L.inv₀ (div_ne_zero (sub_pos.mpr hlt).ne' hp.ne')
    rw [inv_div] at hinv
    exact hinv.congr fun _ ↦ inv_div _ _
  have hterm_lim : ∀ l ∈ Finset.range (k + 1), Filter.Tendsto (fun L : ℕ ↦
      (1 / (Γ L * x)) * (k.choose l : ℝ) *
        (α / Real.log (fPowerLogInv p k (Γ L * x))) ^ l *
        ∑ n ∈ S L, (Real.log (bracket n)) ^ l / (bracket n) ^ (α * p))
      Filter.atTop
      (𝓝 ((1 / γ) * (1 / x) * ((k.choose l : ℝ) * (α * p / ((d : ℝ) - α * p)) ^ l) * I)) := by
    intro l _
    have hα_lim : Filter.Tendsto
        (fun L : ℕ ↦ (α * (Real.log (L : ℝ) / Real.log (fPowerLogInv p k (Γ L * x)))) ^ l)
        Filter.atTop (𝓝 ((α * p / ((d : ℝ) - α * p)) ^ l)) := by
      have h1 := (hlog_L_div_y.const_mul α).pow l
      have h2 : α * (p / ((d : ℝ) - α * p)) = α * p / ((d : ℝ) - α * p) := by ring
      rwa [h2] at h1
    refine (((hα_lim.const_mul (k.choose l : ℝ)).const_mul ((1 / γ) * (1 / x))).mul
      (hS l)).congr' ?_
    filter_upwards [eventually_gt_atTop 1] with L hL
    have hL1 : (1 : ℝ) < L := by exact_mod_cast hL
    have hLrpow_ne : (L : ℝ) ^ ((d : ℝ) - α * p) ≠ 0 :=
      (Real.rpow_pos_of_pos (zero_lt_one.trans hL1) _).ne'
    have hlogL_pow_ne : (Real.log (L : ℝ)) ^ l ≠ 0 := pow_ne_zero l (Real.log_pos hL1).ne'
    dsimp [Γ]
    rw [← mul_div_assoc, mul_div_right_comm, mul_pow]
    field_simp [hγ.ne', hx.ne', hLrpow_ne, hlogL_pow_ne]
    simp only [div_pow]; ring
  have hsum_lim := tendsto_finset_sum_atTop (Finset.range (k + 1)) _ _ hterm_lim
  have hbinom : (∑ l ∈ Finset.range (k + 1),
      (1 / γ) * (1 / x) * ((k.choose l : ℝ) * (α * p / ((d : ℝ) - α * p)) ^ l) * I) =
      (I / γ) * ((d : ℝ) / ((d : ℝ) - α * p)) ^ k * (1 / x) := by
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    have h1 : (∑ l ∈ Finset.range (k + 1),
        (k.choose l : ℝ) * (α * p / ((d : ℝ) - α * p)) ^ l) =
        ((α * p / ((d : ℝ) - α * p)) + 1) ^ k := by
      rw [add_pow]
      exact Finset.sum_congr rfl fun l _ ↦ by simp only [one_pow, mul_one, mul_comm]
    have h2 : α * p / ((d : ℝ) - α * p) + 1 = (d : ℝ) / ((d : ℝ) - α * p) := by
      have hsub_ne : (d : ℝ) - α * p ≠ 0 := (sub_pos.mpr hlt).ne'
      field_simp [hsub_ne]; ring
    rw [h1, h2]; ring
  rw [hbinom] at hsum_lim
  refine hsum_lim.congr' ?_
  filter_upwards [eventually_gt_atTop 0,
    hΓx_top.eventually_ge_atTop (fPowerLog p k (fPowerLogThreshold p k + 1))] with L hL hΓx
  have hΓL : 0 < Γ L := mul_pos hγ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hL) _)
  exact (sum_siteExceedProb_eq_binomial hα hp k hIdent hTail hΓL hΓx (S L)).symm

/-- **Lemma 3 (cube scaling)**: in the subcritical regime `0 ≤ α`, `0 < p`, `α * p < d`,
`(fPowerLogTail p k, subcriticalGammaCube d α p k)` satisfies `Assumption2` on `box d L`. -/
theorem lemma3_subcritical_cube {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} (hd : 1 ≤ d) {α p : ℝ} (hα : 0 ≤ α) (hp : 0 < p) (hlt : α * p < d) (k : ℕ)
    {X : (Fin d → ℤ) → Ω → ℝ}
    (hIdent : ∀ n, ProbabilityTheory.IdentDistrib (X n) (X 0) P P)
    (hTail : HasTailInv (P.map (X 0)) (fPowerLogTail p k)) :
    Assumption2 P α X (fPowerLogTail p k) (subcriticalGammaCube d α p k) := by
  rw [assumption2_def]
  intro x hx
  have hγ := subcriticalGammaCubeConst_pos hd hlt k
  have hlim := tendsto_sum_subcritical_gen hα hp hlt k hIdent hTail hγ
    (tendsto_sum_cube_log_pow_div_rpow hd (mul_nonneg hα hp.le) hlt) hx
  have hconst : (cubeRpowIntegral d (α * p) / subcriticalGammaCubeConst d α p k) *
      ((d : ℝ) / ((d : ℝ) - α * p)) ^ k * (1 / x) = 1 / x := by
    rw [subcriticalGammaCubeConst_def]
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
    have hc_ne : cubeRpowIntegral d (α * p) ≠ 0 := (cubeRpowIntegral_pos hd hlt).ne'
    have hf_ne : ((d : ℝ) / ((d : ℝ) - α * p)) ^ k ≠ 0 :=
      (pow_pos (div_pos hd_pos (sub_pos.mpr hlt)) k).ne'
    field_simp [hc_ne, hf_ne]
  rw [hconst] at hlim
  exact hlim

/-- **Theorem 3(1) (cube scaling)**: in the subcritical regime `0 ≤ α`, `0 < p`, `α * p < d`,
`(fPowerLogTail p k, subcriticalGammaCube d α p k)` satisfies both `Assumption1` and
`Assumption2`. -/
theorem theorem3_part1_cube {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} (hd : 1 ≤ d) {α p : ℝ} (hα : 0 ≤ α) (hp : 0 < p) (hlt : α * p < d) (k : ℕ)
    {X : (Fin d → ℤ) → Ω → ℝ}
    (hIdent : ∀ n, ProbabilityTheory.IdentDistrib (X n) (X 0) P P)
    (hTail : HasTailInv (P.map (X 0)) (fPowerLogTail p k)) :
    Assumption1 d (fPowerLogTail p k) (subcriticalGammaCube d α p k) ∧
      Assumption2 P α X (fPowerLogTail p k) (subcriticalGammaCube d α p k) := by
  refine ⟨assumption1_fPowerLogTail hp k ?_, lemma3_subcritical_cube hd hα hp hlt k hIdent hTail⟩
  exact (tendsto_subcritical_mul_rpow (subcriticalGammaCubeConst_pos hd hlt k) hlt).congr
    fun L ↦ (subcriticalGammaCube_def d α p k L).symm

/-- **Theorem 3(1) in dimension `d = 1`**: the paper's spherical scaling constant
`subcriticalGammaSphere 1 α p k` agrees with the cube scaling and satisfies both `Assumption1`
and `Assumption2` on `box 1 L`. -/
theorem theorem3_part1_one_dim {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {α p : ℝ} (hα : 0 ≤ α) (hp : 0 < p) (hlt : α * p < 1) (k : ℕ)
    {X : (Fin 1 → ℤ) → Ω → ℝ}
    (hIdent : ∀ n, ProbabilityTheory.IdentDistrib (X n) (X 0) P P)
    (hTail : HasTailInv (P.map (X 0)) (fPowerLogTail p k)) :
    Assumption1 1 (fPowerLogTail p k) (subcriticalGammaSphere 1 α p k) ∧
      Assumption2 P α X (fPowerLogTail p k) (subcriticalGammaSphere 1 α p k) := by
  have heq : subcriticalGammaSphere 1 α p k = subcriticalGammaCube 1 α p k := by
    funext L
    rw [subcriticalGammaSphere_def, subcriticalGammaCube_def,
      subcriticalGammaCubeConst_one_eq_sphere hlt k]
  rw [heq]
  exact theorem3_part1_cube le_rfl hα hp (by simpa using hlt) k hIdent hTail

/-- **Lemma 3 on the Euclidean lattice ball**: for every `d ≥ 1`, `0 ≤ α`, `0 < p`, `α * p < d`,
and `x > 0`, summing over `euclidBallBox d L` with `subcriticalGammaSphere d α p k` converges to
`1 / x`. -/
theorem lemma3_subcritical_ball {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} (hd : 1 ≤ d) {α p : ℝ} (hα : 0 ≤ α) (hp : 0 < p) (hlt : α * p < d) (k : ℕ)
    {X : (Fin d → ℤ) → Ω → ℝ}
    (hIdent : ∀ n, ProbabilityTheory.IdentDistrib (X n) (X 0) P P)
    (hTail : HasTailInv (P.map (X 0)) (fPowerLogTail p k)) :
    ∀ x > 0, Filter.Tendsto
      (fun L ↦ ∑ n ∈ euclidBallBox d L,
        siteExceedProb P α X (fPowerLogTail p k) (subcriticalGammaSphere d α p k) L n x)
      Filter.atTop (𝓝 (1 / x)) := by
  intro x hx
  have hγ := subcriticalGammaSphereConst_pos hd hlt k
  have hlim := tendsto_sum_subcritical_gen hα hp hlt k hIdent hTail hγ
    (tendsto_sum_ball_log_pow_div_rpow hd (mul_nonneg hα hp.le) hlt) hx
  have hconst : ((unitSphereArea d / ((d : ℝ) - α * p)) /
      subcriticalGammaSphereConst d α p k) *
      ((d : ℝ) / ((d : ℝ) - α * p)) ^ k * (1 / x) = 1 / x := by
    rw [subcriticalGammaSphereConst_def]
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
    have hs_ne : unitSphereArea d / ((d : ℝ) - α * p) ≠ 0 :=
      (div_pos (unitSphereArea_pos hd) (sub_pos.mpr hlt)).ne'
    have hf_ne : ((d : ℝ) / ((d : ℝ) - α * p)) ^ k ≠ 0 :=
      (pow_pos (div_pos hd_pos (sub_pos.mpr hlt)) k).ne'
    field_simp [hs_ne, hf_ne, (unitSphereArea_pos hd).ne']
  rw [hconst] at hlim
  exact hlim

/-- **Erratum counterexample for `d ≥ 2` subcritical spherical constant**: on the lattice cube
`box d L` for `2 ≤ d` and `α * p < d`, the paper's spherical scaling
`subcriticalGammaSphere d α p k` fails `Assumption2` because the cube sum limit exceeds `1 / x`
by the corner ratio `subcriticalGammaCubeConst d α p k / subcriticalGammaSphereConst d α p k > 1`.
-/
theorem not_assumption2_subcriticalGammaSphere_of_two_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ} (hd : 2 ≤ d) {α p : ℝ} (hα : 0 ≤ α) (hp : 0 < p)
    (hlt : α * p < d) (k : ℕ) {X : (Fin d → ℤ) → Ω → ℝ}
    (hIdent : ∀ n, ProbabilityTheory.IdentDistrib (X n) (X 0) P P)
    (hTail : HasTailInv (P.map (X 0)) (fPowerLogTail p k)) :
    ¬ Assumption2 P α X (fPowerLogTail p k) (subcriticalGammaSphere d α p k) := by
  intro hass
  rw [assumption2_def] at hass
  have h1 := hass 1 zero_lt_one
  have hd1 : 1 ≤ d := by omega
  have hγ := subcriticalGammaSphereConst_pos hd1 hlt k
  have hlim := tendsto_sum_subcritical_gen hα hp hlt k hIdent hTail hγ
    (tendsto_sum_cube_log_pow_div_rpow hd1 (mul_nonneg hα hp.le) hlt) zero_lt_one
  have heq_lim := tendsto_nhds_unique h1 hlim
  have hlt_const := subcriticalGammaSphereConst_lt_cubeConst hd hlt k
  rw [subcriticalGammaCubeConst_def] at hlt_const
  have hgt_one : 1 < (cubeRpowIntegral d (α * p) / subcriticalGammaSphereConst d α p k) *
      ((d : ℝ) / ((d : ℝ) - α * p)) ^ k * (1 / 1) := by
    rw [div_mul_eq_mul_div, one_div_one, mul_one, one_lt_div hγ]
    exact hlt_const
  linarith

/-! ### 4. Critical scaling constants, Lemma 4, and Theorem 3(2) (`α * p = d`) -/

/-- Paper's critical scaling prefactor: `(|S^{d-1}| / (k + 1)) * p^k`. -/
def criticalGammaConst (d : ℕ) (p : ℝ) (k : ℕ) : ℝ :=
  (unitSphereArea d / ((k : ℝ) + 1)) * p ^ k

/-- Definitional expansion of `criticalGammaConst`. -/
theorem criticalGammaConst_def (d : ℕ) (p : ℝ) (k : ℕ) :
    criticalGammaConst d p k = (unitSphereArea d / ((k : ℝ) + 1)) * p ^ k :=
  rfl

/-- Paper's critical scaling sequence
`Γ_L = h_k^{-1}(criticalGammaConst d p k * (log L)^{k + 1})`. -/
def criticalGamma (d : ℕ) (p : ℝ) (k L : ℕ) : ℝ :=
  hLogPowInv k (criticalGammaConst d p k * (Real.log (L : ℝ)) ^ (k + 1))

/-- Definitional expansion of `criticalGamma`. -/
theorem criticalGamma_def (d : ℕ) (p : ℝ) (k L : ℕ) :
    criticalGamma d p k L =
      hLogPowInv k (criticalGammaConst d p k * (Real.log (L : ℝ)) ^ (k + 1)) :=
  rfl

/-- Repaired critical scaling prefactor incorporating the `(α * p)^k = d^k` factor from
`(\log ⟨n⟩^α)^k`: `(|S^{d-1}| / (k + 1)) * d^k`. -/
def criticalGammaRepConst (d : ℕ) (k : ℕ) : ℝ :=
  (unitSphereArea d / ((k : ℝ) + 1)) * (d : ℝ) ^ k

/-- Definitional expansion of `criticalGammaRepConst`. -/
theorem criticalGammaRepConst_def (d : ℕ) (k : ℕ) :
    criticalGammaRepConst d k = (unitSphereArea d / ((k : ℝ) + 1)) * (d : ℝ) ^ k :=
  rfl

/-- Repaired critical scaling sequence
`Γ_L = h_k^{-1}(criticalGammaRepConst d k * (log L)^{k + 1})`. -/
def criticalGammaRep (d : ℕ) (k L : ℕ) : ℝ :=
  hLogPowInv k (criticalGammaRepConst d k * (Real.log (L : ℝ)) ^ (k + 1))

/-- Definitional expansion of `criticalGammaRep`. -/
theorem criticalGammaRep_def (d : ℕ) (k L : ℕ) :
    criticalGammaRep d k L =
      hLogPowInv k (criticalGammaRepConst d k * (Real.log (L : ℝ)) ^ (k + 1)) :=
  rfl

private lemma tendsto_hLogPowInv_log_atTop {γ : ℝ} (hγ : 0 < γ) (k : ℕ) :
    Filter.Tendsto (fun L : ℕ ↦ hLogPowInv k (γ * (Real.log (L : ℝ)) ^ (k + 1)))
      Filter.atTop Filter.atTop := by
  have hlogL : Filter.Tendsto (fun L : ℕ ↦ Real.log (L : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hy_top : Filter.Tendsto (fun L : ℕ ↦ γ * (Real.log (L : ℝ)) ^ (k + 1))
      Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hγ ((tendsto_pow_atTop (Nat.succ_ne_zero k)).comp hlogL)
  exact (tendsto_hLogPowInv_atTop k).comp hy_top

private lemma tendsto_sum_critical_gen {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} (hd : 1 ≤ d) {α p : ℝ} (hα : 0 < α) (hp : 0 < p) (heq : α * p = d) (k : ℕ)
    {X : (Fin d → ℤ) → Ω → ℝ}
    (hIdent : ∀ n, ProbabilityTheory.IdentDistrib (X n) (X 0) P P)
    (hTail : HasTailInv (P.map (X 0)) (fPowerLogTail p k))
    {γ : ℝ} (hγ : 0 < γ) {x : ℝ} (hx : 0 < x) :
    Filter.Tendsto (fun L : ℕ ↦
      ∑ n ∈ box d L, siteExceedProb P α X (fPowerLogTail p k)
        (fun M ↦ hLogPowInv k (γ * (Real.log (M : ℝ)) ^ (k + 1))) L n x)
      Filter.atTop
      (𝓝 (((unitSphereArea d / ((k : ℝ) + 1)) * (d : ℝ) ^ k / γ) * (1 / x))) := by
  let Γ : ℕ → ℝ := fun L ↦ hLogPowInv k (γ * (Real.log (L : ℝ)) ^ (k + 1))
  have hlogL_top : Filter.Tendsto (fun L : ℕ ↦ Real.log (L : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hy_top : Filter.Tendsto (fun L : ℕ ↦ γ * (Real.log (L : ℝ)) ^ (k + 1))
      Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hγ ((tendsto_pow_atTop (Nat.succ_ne_zero k)).comp hlogL_top)
  have hΓ_top : Filter.Tendsto Γ Filter.atTop Filter.atTop := tendsto_hLogPowInv_log_atTop hγ k
  have hΓx_top : Filter.Tendsto (fun L ↦ Γ L * x) Filter.atTop Filter.atTop :=
    Filter.Tendsto.atTop_mul_const hx hΓ_top
  have hlogΓ_top : Filter.Tendsto (fun L ↦ Real.log (Γ L)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp hΓ_top
  have hinv_ratio := tendsto_log_fPowerLogInv_div_log_comp hp k hΓx_top
  have hlog_Γx_div_Γ : Filter.Tendsto
      (fun L : ℕ ↦ Real.log (Γ L * x) / Real.log (Γ L)) Filter.atTop (𝓝 1) := by
    have h0 : Filter.Tendsto (fun L : ℕ ↦ Real.log x / Real.log (Γ L)) Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hlogΓ_top
    refine (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).add h0 :
      Filter.Tendsto (fun L : ℕ ↦ 1 + Real.log x / Real.log (Γ L)) Filter.atTop (𝓝 1)).congr' ?_
    filter_upwards [hΓ_top.eventually_gt_atTop 1] with L hΓ1
    have hΓ0 : 0 < Γ L := zero_lt_one.trans hΓ1
    have hlog0 : 0 < Real.log (Γ L) := Real.log_pos hΓ1
    rw [Real.log_mul hΓ0.ne' hx.ne', add_div, div_self hlog0.ne']
  have hlog_Γ_div_y : Filter.Tendsto
      (fun L : ℕ ↦ Real.log (Γ L) / Real.log (fPowerLogInv p k (Γ L * x)))
      Filter.atTop (𝓝 p) := by
    have hprod := hinv_ratio.mul hlog_Γx_div_Γ
    rw [mul_one] at hprod
    have hinv := hprod.inv₀ (one_div_pos.mpr hp).ne'
    rw [one_div, inv_inv] at hinv
    refine hinv.congr' ?_
    filter_upwards [hΓx_top.eventually_gt_atTop 1] with L hΓx1
    have hlog_Γx_ne : Real.log (Γ L * x) ≠ 0 := (Real.log_pos hΓx1).ne'
    rw [div_mul_div_cancel₀ hlog_Γx_ne, inv_div]
  have hlog_Γ_div_L := tendsto_log_hLogPowInv_div_log_atTop k hγ
  have hterm_lim : ∀ l ∈ Finset.range (k + 1), Filter.Tendsto (fun L : ℕ ↦
      (1 / (Γ L * x)) * (k.choose l : ℝ) *
        (α / Real.log (fPowerLogInv p k (Γ L * x))) ^ l *
        ∑ n ∈ box d L, (Real.log (bracket n)) ^ l / (bracket n) ^ (α * p))
      Filter.atTop
      (𝓝 (if l = k then ((unitSphereArea d / ((k : ℝ) + 1)) * (d : ℝ) ^ k / γ) * (1 / x)
        else 0)) := by
    intro l hl
    have hl_le : l ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have h_ratio_lim : Filter.Tendsto
        (fun L : ℕ ↦ (Real.log (Γ L) / Real.log (L : ℝ)) ^ (k - l))
        Filter.atTop (𝓝 (if l = k then (1 : ℝ) else 0)) := by
      split_ifs with hlk
      · subst hlk; simp
      · have hpos : k - l ≠ 0 := by omega
        simpa [zero_pow hpos] using hlog_Γ_div_L.pow (k - l)
    have h_base := ((hlog_Γ_div_y.const_mul α).pow l).mul
      (h_ratio_lim.mul (tendsto_sum_cube_log_pow_div_log_atTop hd l))
    have h_scaled := h_base.const_mul ((1 / (γ * x)) * (k.choose l : ℝ))
    have h_target : (1 / (γ * x)) * (k.choose l : ℝ) *
        ((α * p) ^ l * ((if l = k then (1 : ℝ) else 0) * (unitSphereArea d / ((l : ℝ) + 1)))) =
        if l = k then ((unitSphereArea d / ((k : ℝ) + 1)) * (d : ℝ) ^ k / γ) * (1 / x)
        else 0 := by
      split_ifs with hlk
      · subst hlk
        simp only [Nat.choose_self, Nat.cast_one, mul_one, one_mul, heq]
        ring
      · simp
    rw [h_target] at h_scaled
    refine h_scaled.congr' ?_
    filter_upwards [eventually_gt_atTop 1, hy_top.eventually_ge_atTop (Real.exp 1)] with L hL hLy
    have hL1 : (1 : ℝ) < L := by exact_mod_cast hL
    have hlogL_pos : 0 < Real.log (L : ℝ) := Real.log_pos hL1
    have hΓ_ge_e : Real.exp 1 ≤ Γ L := exp_one_le_hLogPowInv hLy
    have hΓ_pos : 0 < Γ L := (Real.exp_pos 1).trans_le hΓ_ge_e
    have hΓ_eq : Γ L * (Real.log (Γ L)) ^ k = γ * (Real.log (L : ℝ)) ^ (k + 1) := by
      have h1 := hLogPow_hLogPowInv (k := k) hLy
      rw [hLogPow_def] at h1
      exact h1
    have hpow_split : (Real.log (Γ L)) ^ k =
        (Real.log (Γ L)) ^ l * (Real.log (Γ L)) ^ (k - l) := by
      rw [← pow_add, Nat.add_sub_of_le hl_le]
    have hlogL_split : (Real.log (L : ℝ)) ^ (k + 1) =
        (Real.log (L : ℝ)) ^ (l + 1) * (Real.log (L : ℝ)) ^ (k - l) := by
      rw [← pow_add]; congr 1; omega
    rw [heq]
    have h1 : α * (Real.log (Γ L) / Real.log (fPowerLogInv p k (Γ L * x))) =
        (α / Real.log (fPowerLogInv p k (Γ L * x))) * Real.log (Γ L) := by ring
    rw [h1, mul_pow]
    have h_id : (Real.log (Γ L)) ^ l * ((Real.log (Γ L) / Real.log (L : ℝ)) ^ (k - l)) /
        (Real.log (L : ℝ)) ^ (l + 1) / γ = 1 / Γ L := by
      rw [div_pow]
      have hne1 : (Real.log (L : ℝ)) ^ (k - l) ≠ 0 := pow_ne_zero _ hlogL_pos.ne'
      have hne2 : (Real.log (L : ℝ)) ^ (l + 1) ≠ 0 := pow_ne_zero _ hlogL_pos.ne'
      have h_cross : Γ L * ((Real.log (Γ L)) ^ l * (Real.log (Γ L)) ^ (k - l)) =
          γ * ((Real.log (L : ℝ)) ^ (l + 1) * (Real.log (L : ℝ)) ^ (k - l)) := by
        rw [← hpow_split, ← hlogL_split, hΓ_eq]
      field_simp [hne1, hne2, hγ.ne', hΓ_pos.ne']
      linarith
    calc
      (1 / (γ * x)) * (k.choose l : ℝ) *
          ((α / Real.log (fPowerLogInv p k (Γ L * x))) ^ l * (Real.log (Γ L)) ^ l *
            ((Real.log (Γ L) / Real.log (L : ℝ)) ^ (k - l) *
              ((∑ n ∈ box d L, (Real.log (bracket n)) ^ l / (bracket n) ^ (d : ℝ)) /
                (Real.log (L : ℝ)) ^ (l + 1))))
        = ((Real.log (Γ L)) ^ l * ((Real.log (Γ L) / Real.log (L : ℝ)) ^ (k - l)) /
            (Real.log (L : ℝ)) ^ (l + 1) / γ) *
            ((1 / x) * (k.choose l : ℝ) * (α / Real.log (fPowerLogInv p k (Γ L * x))) ^ l *
              ∑ n ∈ box d L, (Real.log (bracket n)) ^ l / (bracket n) ^ (d : ℝ)) := by ring
      _ = (1 / Γ L) * ((1 / x) * (k.choose l : ℝ) *
            (α / Real.log (fPowerLogInv p k (Γ L * x))) ^ l *
            ∑ n ∈ box d L, (Real.log (bracket n)) ^ l / (bracket n) ^ (d : ℝ)) := by rw [h_id]
      _ = (1 / (Γ L * x)) * (k.choose l : ℝ) *
            (α / Real.log (fPowerLogInv p k (Γ L * x))) ^ l *
            ∑ n ∈ box d L, (Real.log (bracket n)) ^ l / (bracket n) ^ (d : ℝ) := by ring
  have hsum_lim := tendsto_finset_sum_atTop (Finset.range (k + 1)) _ _ hterm_lim
  simp only [Finset.sum_ite_eq', Finset.mem_range, Nat.lt_succ_self, ↓reduceIte] at hsum_lim
  refine hsum_lim.congr' ?_
  filter_upwards [hΓ_top.eventually_gt_atTop 0,
    hΓx_top.eventually_ge_atTop (fPowerLog p k (fPowerLogThreshold p k + 1))] with L hΓL hΓx
  exact (sum_siteExceedProb_eq_binomial hα.le hp k hIdent hTail hΓL hΓx (box d L)).symm

/-- **Lemma 4 (repaired critical scaling)**: in the critical regime `1 ≤ d`, `0 < p`, `α * p = d`
(so `0 < α`), `(fPowerLogTail p k, criticalGammaRep d k)` satisfies `Assumption2` on `box d L`. -/
theorem lemma4_critical {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} (hd : 1 ≤ d) {α p : ℝ} (hp : 0 < p) (heq : α * p = d) (k : ℕ)
    {X : (Fin d → ℤ) → Ω → ℝ}
    (hIdent : ∀ n, ProbabilityTheory.IdentDistrib (X n) (X 0) P P)
    (hTail : HasTailInv (P.map (X 0)) (fPowerLogTail p k)) :
    Assumption2 P α X (fPowerLogTail p k) (criticalGammaRep d k) := by
  rw [assumption2_def]
  intro x hx
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hα : 0 < α := pos_of_mul_pos_left (heq.symm ▸ hd_pos) hp.le
  have hγ : 0 < criticalGammaRepConst d k := by
    rw [criticalGammaRepConst_def]
    exact mul_pos (div_pos (unitSphereArea_pos hd) (by positivity)) (pow_pos hd_pos k)
  have hlim := tendsto_sum_critical_gen hd hα hp heq k hIdent hTail hγ hx
  have hconst : ((unitSphereArea d / ((k : ℝ) + 1)) * (d : ℝ) ^ k /
      criticalGammaRepConst d k) * (1 / x) = 1 / x := by
    change (criticalGammaRepConst d k / criticalGammaRepConst d k) * (1 / x) = 1 / x
    rw [div_self hγ.ne', one_mul]
  rwa [hconst] at hlim

/-- **Theorem 3(2) (repaired critical scaling)**: in the critical regime `1 ≤ d`, `0 < p`,
`α * p = d` (so `0 < α`), `(fPowerLogTail p k, criticalGammaRep d k)` satisfies both `Assumption1`
and `Assumption2`. -/
theorem theorem3_part2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} (hd : 1 ≤ d) {α p : ℝ} (hp : 0 < p) (heq : α * p = d) (k : ℕ)
    {X : (Fin d → ℤ) → Ω → ℝ}
    (hIdent : ∀ n, ProbabilityTheory.IdentDistrib (X n) (X 0) P P)
    (hTail : HasTailInv (P.map (X 0)) (fPowerLogTail p k)) :
    Assumption1 d (fPowerLogTail p k) (criticalGammaRep d k) ∧
      Assumption2 P α X (fPowerLogTail p k) (criticalGammaRep d k) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hγ : 0 < criticalGammaRepConst d k := by
    rw [criticalGammaRepConst_def]
    exact mul_pos (div_pos (unitSphereArea_pos hd) (by positivity)) (pow_pos hd_pos k)
  refine ⟨assumption1_fPowerLogTail hp k ?_, lemma4_critical hd hp heq k hIdent hTail⟩
  exact (tendsto_hLogPowInv_log_atTop hγ k).congr fun L ↦ (criticalGammaRep_def d k L).symm

/-- **Theorem 3(2) with the paper's verbatim constant when `k = 0` or `α = 1`**: when `k = 0` or
`α = 1` (so `p = d`), `criticalGamma d p k` coincides with `criticalGammaRep d k` and satisfies
both `Assumption1` and `Assumption2`. -/
theorem theorem3_part2_paper_const {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} (hd : 1 ≤ d) {α p : ℝ} (hp : 0 < p) (heq : α * p = d) (k : ℕ)
    (hcase : k = 0 ∨ α = 1)
    {X : (Fin d → ℤ) → Ω → ℝ}
    (hIdent : ∀ n, ProbabilityTheory.IdentDistrib (X n) (X 0) P P)
    (hTail : HasTailInv (P.map (X 0)) (fPowerLogTail p k)) :
    Assumption1 d (fPowerLogTail p k) (criticalGamma d p k) ∧
      Assumption2 P α X (fPowerLogTail p k) (criticalGamma d p k) := by
  have hconst_eq : criticalGammaConst d p k = criticalGammaRepConst d k := by
    rw [criticalGammaConst_def, criticalGammaRepConst_def]
    rcases hcase with rfl | rfl
    · simp
    · rw [one_mul] at heq; rw [heq]
  have hΓ_eq : criticalGamma d p k = criticalGammaRep d k := by
    funext L; rw [criticalGamma_def, criticalGammaRep_def, hconst_eq]
  rw [hΓ_eq]; exact theorem3_part2 hd hp heq k hIdent hTail

/-- **Erratum counterexample for the critical constant when `k ≥ 1` and `α ≠ 1`**: for `d ≥ 1`,
`1 ≤ k`, `0 < p`, `α * p = d`, and `α ≠ 1`, the paper's critical scaling `criticalGamma d p k`
fails `Assumption2` because the lattice sum converges to `α^k / x ≠ 1 / x`. -/
theorem not_assumption2_criticalGamma_of_ne_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ} (hd : 1 ≤ d) {α p : ℝ} (hp : 0 < p)
    (heq : α * p = d) {k : ℕ} (hk : 1 ≤ k) (hα_ne : α ≠ 1)
    {X : (Fin d → ℤ) → Ω → ℝ}
    (hIdent : ∀ n, ProbabilityTheory.IdentDistrib (X n) (X 0) P P)
    (hTail : HasTailInv (P.map (X 0)) (fPowerLogTail p k)) :
    ¬ Assumption2 P α X (fPowerLogTail p k) (criticalGamma d p k) := by
  intro hass
  rw [assumption2_def] at hass
  have h1 := hass 1 zero_lt_one
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hα : 0 < α := pos_of_mul_pos_left (heq.symm ▸ hd_pos) hp.le
  have hγ : 0 < criticalGammaConst d p k := by
    rw [criticalGammaConst_def]
    exact mul_pos (div_pos (unitSphereArea_pos hd) (by positivity)) (pow_pos hp k)
  have hlim := tendsto_sum_critical_gen hd hα hp heq k hIdent hTail hγ zero_lt_one
  have heq_lim := tendsto_nhds_unique h1 hlim
  have hval : ((unitSphereArea d / ((k : ℝ) + 1)) * (d : ℝ) ^ k /
      criticalGammaConst d p k) * (1 / 1) = α ^ k := by
    rw [criticalGammaConst_def, ← heq, mul_pow]
    have hs_ne : unitSphereArea d / ((k : ℝ) + 1) ≠ 0 :=
      (div_pos (unitSphereArea_pos hd) (by positivity)).ne'
    have hp_ne : p ^ k ≠ 0 := (pow_pos hp k).ne'
    field_simp [hs_ne, hp_ne, (unitSphereArea_pos hd).ne']
  rw [hval] at heq_lim
  have hpow_ne : α ^ k ≠ 1 := fun hpow ↦
    hα_ne ((pow_eq_one_iff_of_nonneg hα.le (by omega)).mp hpow)
  exact hpow_ne (heq_lim.symm.trans (by norm_num))

/-! ### 5. Concrete existence witness -/

/-- Existence of an i.i.d. real-valued random field `{X n}` on `ℤ^d` whose marginal law satisfies
`HasTailInv (P.map (X 0)) (fPowerLogTail p k)` for any `p > 0` and `k : ℕ`. -/
theorem exists_iid_fPowerLogTail (d : ℕ) {p : ℝ} (hp : 0 < p) (k : ℕ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : (Fin d → ℤ) → Ω → ℝ),
      (∀ n, Measurable (X n)) ∧ ProbabilityTheory.iIndepFun X P ∧
      (∀ n, ProbabilityTheory.IdentDistrib (X n) (X 0) P P) ∧
      HasTailInv (P.map (X 0)) (fPowerLogTail p k) :=
  exists_iid_of_tailInv d (fun x _ ↦ fPowerLogTail_pos hp k x)
    ((monotone_fPowerLogTail hp k).monotoneOn _)
    (contDiff_fPowerLogTail p k (n := 0)).continuous.continuousOn
    (fPowerLogTail_zero p k) (tendsto_fPowerLogTail_atTop hp k)

/-! ### 6. General asymptotic-tail versions (`f =ᶠ[atTop] fPowerLog p k`) and Poisson corollaries -/

private lemma eventually_forall_siteExceedProb_eq_inv_fPowerLog {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ} {α p : ℝ} (hα : 0 ≤ α) (hp : 0 < p) (k : ℕ)
    {X : (Fin d → ℤ) → Ω → ℝ} {f : ℝ → ℝ}
    (hf_pos : ∀ x > 0, 0 < f x) (hf_eq : f =ᶠ[atTop] fPowerLog p k)
    (hIdent : ∀ n, ProbabilityTheory.IdentDistrib (X n) (X 0) P P)
    (hTail : HasTailInv (P.map (X 0)) f)
    {Γ : ℕ → ℝ} (hΓ : Filter.Tendsto Γ Filter.atTop Filter.atTop) {x : ℝ} (hx : 0 < x) :
    ∀ᶠ L in Filter.atTop, ∀ n : Fin d → ℤ,
      siteExceedProb P α X f Γ L n x =
        1 / fPowerLog p k (fPowerLogInv p k (Γ L * x) * (bracket n) ^ α) := by
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp hf_eq
  let M : ℝ := max M₀ (fPowerLogThreshold p k + 1)
  have hM_th : fPowerLogThreshold p k + 1 ≤ M := le_max_right _ _
  have hM_base : Real.exp ((k : ℝ) / p + 1) ≤ M :=
    (exp_div_add_one_le_fPowerLogThreshold (p := p) k).trans (by linarith)
  have hM_pos : 0 < M := by linarith [one_lt_fPowerLogThreshold p k]
  have hfM_eq : f M = fPowerLog p k M := hM₀ M (le_max_left _ _)
  have hf_th_le_M : fPowerLog p k (fPowerLogThreshold p k + 1) ≤ f M := by
    rw [hfM_eq]
    exact (strictMonoOn_fPowerLog hp k).monotoneOn
      ((exp_div_add_one_le_fPowerLogThreshold (p := p) k).trans (by linarith)) hM_base hM_th
  have hf_mono := monotoneOn_Ioi_of_hasTailInv hTail hf_pos
  filter_upwards [hΓ.eventually (eventually_gt_atTop 0),
    (Filter.Tendsto.atTop_mul_const hx hΓ).eventually (eventually_gt_atTop (f M))] with
    L hΓL hz_gt n
  set z := Γ L * x
  have hz_th : fPowerLog p k (fPowerLogThreshold p k + 1) ≤ z := hf_th_le_M.trans hz_gt.le
  set y := fPowerLogInv p k z
  have hy_th : fPowerLogThreshold p k + 1 ≤ y :=
    fPowerLogThreshold_add_one_le_fPowerLogInv hp k hz_th
  have hy_eq : fPowerLog p k y = z := fPowerLog_fPowerLogInv hp k hz_th
  have hy_base : Real.exp ((k : ℝ) / p + 1) ≤ y :=
    (exp_div_add_one_le_fPowerLogThreshold (p := p) k).trans (by linarith)
  have hM_lt_y : M < y := by
    by_contra hle
    push Not at hle
    have hle_f := (strictMonoOn_fPowerLog hp k).monotoneOn hy_base hM_base hle
    linarith [hy_eq, hfM_eq, hz_gt]
  have hiff (t : ℝ) : (0 < t ∧ z ≤ f t) ↔ y ≤ t := by
    constructor
    · rintro ⟨ht0, hzt⟩
      by_contra hlt
      push Not at hlt
      rcases le_or_gt t M with htM | htM
      · linarith [hf_mono ht0 hM_pos htM, hz_gt]
      · have ht_eq : f t = fPowerLog p k t := hM₀ t ((le_max_left _ _).trans htM.le)
        have hlt_f := strictMonoOn_fPowerLog hp k (hM_base.trans htM.le) hy_base hlt
        linarith
    · intro hyt
      have htM : M < t := hM_lt_y.trans_le hyt
      refine ⟨hM_pos.trans htM, ?_⟩
      rw [hM₀ t ((le_max_left _ _).trans htM.le), ← hy_eq]
      exact (strictMonoOn_fPowerLog hp k).monotoneOn hy_base (hy_base.trans hyt) hyt
  have hbr_ge1 : 1 ≤ (bracket n) ^ α := Real.one_le_rpow (one_le_bracket n) hα
  have hbr_pos : 0 < (bracket n) ^ α := zero_lt_one.trans_le hbr_ge1
  have hset : {ω | 0 < potentialVal α (fun m ↦ X m ω) n ∧
      x ≤ f (potentialVal α (fun m ↦ X m ω) n) / Γ L} =
      X n ⁻¹' Set.Ici (y * (bracket n) ^ α) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Ici, le_div_iff₀ hΓL,
      mul_comm x (Γ L), potentialVal_def]
    exact (hiff (X n ω / (bracket n) ^ α)).trans (le_div_iff₀ hbr_pos)
  have hyb_gt_M : M < y * (bracket n) ^ α :=
    hM_lt_y.trans_le (le_mul_of_one_le_right (hM_pos.trans hM_lt_y).le hbr_ge1)
  rw [siteExceedProb_def, hset, Measure.real,
    ← Measure.map_apply_of_aemeasurable (hIdent n).aemeasurable_fst measurableSet_Ici,
    (hIdent n).map_eq, ← Measure.real, (hasTailInv_def _ _).mp hTail _ (hM_pos.trans hyb_gt_M),
    hM₀ _ ((le_max_left _ _).trans hyb_gt_M.le)]

private lemma assumption2_iff_of_eventuallyEq_fPowerLog {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {d : ℕ} {α p : ℝ} (hα : 0 ≤ α) (hp : 0 < p) (k : ℕ)
    {X₁ : (Fin d → ℤ) → Ω₁ → ℝ} {X₂ : (Fin d → ℤ) → Ω₂ → ℝ}
    {f : ℝ → ℝ} (hf_pos : ∀ x > 0, 0 < f x) (hf_eq : f =ᶠ[atTop] fPowerLog p k)
    (hIdent₁ : ∀ n, ProbabilityTheory.IdentDistrib (X₁ n) (X₁ 0) P₁ P₁)
    (hTail₁ : HasTailInv (P₁.map (X₁ 0)) f)
    (hIdent₂ : ∀ n, ProbabilityTheory.IdentDistrib (X₂ n) (X₂ 0) P₂ P₂)
    (hTail₂ : HasTailInv (P₂.map (X₂ 0)) (fPowerLogTail p k))
    {Γ : ℕ → ℝ} (hΓ : Filter.Tendsto Γ Filter.atTop Filter.atTop) :
    Assumption2 P₁ α X₁ f Γ ↔ Assumption2 P₂ α X₂ (fPowerLogTail p k) Γ := by
  have hf_tail_eq : fPowerLogTail p k =ᶠ[atTop] fPowerLog p k := by
    filter_upwards [eventually_ge_atTop (fPowerLogThreshold p k + 1)] with x hx
    exact fPowerLogTail_eq_fPowerLog_of_le p k hx
  simp only [assumption2_def]
  refine forall_congr' fun x ↦ imp_congr_right fun hx ↦ Filter.tendsto_congr' ?_
  filter_upwards [eventually_forall_siteExceedProb_eq_inv_fPowerLog hα hp k hf_pos hf_eq
      hIdent₁ hTail₁ hΓ hx,
    eventually_forall_siteExceedProb_eq_inv_fPowerLog hα hp k
      (fun t _ ↦ fPowerLogTail_pos hp k t) hf_tail_eq hIdent₂ hTail₂ hΓ hx] with L h₁ h₂
  exact Finset.sum_congr rfl fun n _ ↦ (h₁ n).trans (h₂ n).symm

/-- **General Theorem 3(1) (repaired subcritical scaling for `f =ᶠ[atTop] fPowerLog p k`)**:
for any positive `C^1((0, ∞))` function `f` agreeing eventually with `fPowerLog p k` and i.i.d.
field `{X n}` with `HasTailInv (P.map (X 0)) f` in the subcritical regime `α * p < d`,
`(f, subcriticalGammaCube d α p k)` satisfies both `Assumption1` and `Assumption2`. -/
theorem theorem3_part1_cube_of_eventuallyEq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} (hd : 1 ≤ d) {α p : ℝ} (hα : 0 ≤ α) (hp : 0 < p) (hlt : α * p < d) (k : ℕ)
    {f : ℝ → ℝ} (hf_pos : ∀ x > 0, 0 < f x) (hf_c1 : ContDiffOn ℝ 1 f (Set.Ioi 0))
    (hf_eq : f =ᶠ[atTop] fPowerLog p k)
    {X : (Fin d → ℤ) → Ω → ℝ}
    (hIdent : ∀ n, ProbabilityTheory.IdentDistrib (X n) (X 0) P P)
    (hTail : HasTailInv (P.map (X 0)) f) :
    Assumption1 d f (subcriticalGammaCube d α p k) ∧
      Assumption2 P α X f (subcriticalGammaCube d α p k) := by
  have hΓ : Filter.Tendsto (subcriticalGammaCube d α p k) Filter.atTop Filter.atTop :=
    tendsto_subcritical_mul_rpow (subcriticalGammaCubeConst_pos hd hlt k) hlt
  obtain ⟨Ω₀, mΩ₀, P₀, _, X₀, _, _, hIdent₀, hTail₀⟩ := exists_iid_fPowerLogTail d hp k
  refine ⟨assumption1_of_eventuallyEq_fPowerLog hp k hf_pos hf_c1 hf_eq hΓ, ?_⟩
  exact (assumption2_iff_of_eventuallyEq_fPowerLog hα hp k hf_pos hf_eq hIdent hTail
    hIdent₀ hTail₀ hΓ).mpr (lemma3_subcritical_cube hd hα hp hlt k hIdent₀ hTail₀)

/-- **General Theorem 3(2) (repaired critical scaling for `f =ᶠ[atTop] fPowerLog p k`)**:
for any positive `C^1((0, ∞))` function `f` agreeing eventually with `fPowerLog p k` and i.i.d.
field `{X n}` with `HasTailInv (P.map (X 0)) f` in the critical regime `α * p = d`,
`(f, criticalGammaRep d k)` satisfies both `Assumption1` and `Assumption2`. -/
theorem theorem3_part2_of_eventuallyEq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} (hd : 1 ≤ d) {α p : ℝ} (hp : 0 < p) (heq : α * p = d) (k : ℕ)
    {f : ℝ → ℝ} (hf_pos : ∀ x > 0, 0 < f x) (hf_c1 : ContDiffOn ℝ 1 f (Set.Ioi 0))
    (hf_eq : f =ᶠ[atTop] fPowerLog p k)
    {X : (Fin d → ℤ) → Ω → ℝ}
    (hIdent : ∀ n, ProbabilityTheory.IdentDistrib (X n) (X 0) P P)
    (hTail : HasTailInv (P.map (X 0)) f) :
    Assumption1 d f (criticalGammaRep d k) ∧
      Assumption2 P α X f (criticalGammaRep d k) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hα : 0 < α := pos_of_mul_pos_left (heq.symm ▸ hd_pos) hp.le
  have hγ : 0 < criticalGammaRepConst d k := by
    rw [criticalGammaRepConst_def]
    exact mul_pos (div_pos (unitSphereArea_pos hd) (by positivity)) (pow_pos hd_pos k)
  have hΓ : Filter.Tendsto (criticalGammaRep d k) Filter.atTop Filter.atTop :=
    (tendsto_hLogPowInv_log_atTop hγ k).congr fun L ↦ (criticalGammaRep_def d k L).symm
  obtain ⟨Ω₀, mΩ₀, P₀, _, X₀, _, _, hIdent₀, hTail₀⟩ := exists_iid_fPowerLogTail d hp k
  refine ⟨assumption1_of_eventuallyEq_fPowerLog hp k hf_pos hf_c1 hf_eq hΓ, ?_⟩
  exact (assumption2_iff_of_eventuallyEq_fPowerLog hα.le hp k hf_pos hf_eq hIdent hTail
    hIdent₀ hTail₀ hΓ).mpr (lemma4_critical hd hp heq k hIdent₀ hTail₀)

/-- **General erratum counterexample for `d ≥ 2` subcritical spherical constant**: for ANY
positive function `f =ᶠ[atTop] fPowerLog p k`, on the lattice cube `box d L` with `2 ≤ d` and
`α * p < d`, the paper's spherical scaling `subcriticalGammaSphere d α p k` fails `Assumption2`. -/
theorem not_assumption2_subcriticalGammaSphere_of_eventuallyEq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ} (hd : 2 ≤ d) {α p : ℝ} (hα : 0 ≤ α) (hp : 0 < p)
    (hlt : α * p < d) (k : ℕ) {f : ℝ → ℝ} (hf_pos : ∀ x > 0, 0 < f x)
    (hf_eq : f =ᶠ[atTop] fPowerLog p k) {X : (Fin d → ℤ) → Ω → ℝ}
    (hIdent : ∀ n, ProbabilityTheory.IdentDistrib (X n) (X 0) P P)
    (hTail : HasTailInv (P.map (X 0)) f) :
    ¬ Assumption2 P α X f (subcriticalGammaSphere d α p k) := by
  have hd1 : 1 ≤ d := by omega
  have hΓ : Filter.Tendsto (subcriticalGammaSphere d α p k) Filter.atTop Filter.atTop :=
    (tendsto_subcritical_mul_rpow (subcriticalGammaSphereConst_pos hd1 hlt k) hlt).congr
      fun L ↦ (subcriticalGammaSphere_def d α p k L).symm
  obtain ⟨Ω₀, mΩ₀, P₀, _, X₀, _, _, hIdent₀, hTail₀⟩ := exists_iid_fPowerLogTail d hp k
  intro hA2
  exact not_assumption2_subcriticalGammaSphere_of_two_le hd hα hp hlt k hIdent₀ hTail₀
    ((assumption2_iff_of_eventuallyEq_fPowerLog hα hp k hf_pos hf_eq hIdent hTail
      hIdent₀ hTail₀ hΓ).mp hA2)

/-- **General erratum counterexample for critical constant (`k ≥ 1`, `α ≠ 1`)**: for ANY positive
function `f =ᶠ[atTop] fPowerLog p k`, in the critical regime `1 ≤ d`, `1 ≤ k`, `0 < p`,
`α * p = d`, `α ≠ 1`, the paper's critical scaling `criticalGamma d p k` fails `Assumption2`. -/
theorem not_assumption2_criticalGamma_of_eventuallyEq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ} (hd : 1 ≤ d) {α p : ℝ} (hp : 0 < p) (heq : α * p = d)
    {k : ℕ} (hk : 1 ≤ k) (hα_ne : α ≠ 1) {f : ℝ → ℝ} (hf_pos : ∀ x > 0, 0 < f x)
    (hf_eq : f =ᶠ[atTop] fPowerLog p k) {X : (Fin d → ℤ) → Ω → ℝ}
    (hIdent : ∀ n, ProbabilityTheory.IdentDistrib (X n) (X 0) P P)
    (hTail : HasTailInv (P.map (X 0)) f) :
    ¬ Assumption2 P α X f (criticalGamma d p k) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hα : 0 < α := pos_of_mul_pos_left (heq.symm ▸ hd_pos) hp.le
  have hγ : 0 < criticalGammaConst d p k := by
    rw [criticalGammaConst_def]
    exact mul_pos (div_pos (unitSphereArea_pos hd) (by positivity)) (pow_pos hp k)
  have hΓ : Filter.Tendsto (criticalGamma d p k) Filter.atTop Filter.atTop :=
    (tendsto_hLogPowInv_log_atTop hγ k).congr fun L ↦ (criticalGamma_def d p k L).symm
  obtain ⟨Ω₀, mΩ₀, P₀, _, X₀, _, _, hIdent₀, hTail₀⟩ := exists_iid_fPowerLogTail d hp k
  intro hA2
  exact not_assumption2_criticalGamma_of_ne_one hd hp heq hk hα_ne hIdent₀ hTail₀
    ((assumption2_iff_of_eventuallyEq_fPowerLog hα.le hp k hf_pos hf_eq hIdent hTail
      hIdent₀ hTail₀ hΓ).mp hA2)

/-- **Theorem 3(1) + Theorem 2**: in the subcritical regime `α * p < d`, for any positive
`C^1((0, ∞))` function `f =ᶠ[atTop] fPowerLog p k` and i.i.d. field `{X n}` with tail inverse `f`,
the rescaled Hamiltonian extremal eigenvalue point process with scaling
`subcriticalGammaCube d α p k` converges in distribution to `poissonPointProcessNu`. -/
theorem theorem3_part1_hamiltonianPointProcess_tendsto_poisson {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} (hd : 1 ≤ d) {α p : ℝ} (hα : 0 ≤ α)
    (hp : 0 < p) (hlt : α * p < d) (k : ℕ)
    {f : ℝ → ℝ} (hf_pos : ∀ x > 0, 0 < f x) (hf_c1 : ContDiffOn ℝ 1 f (Set.Ioi 0))
    (hf_eq : f =ᶠ[atTop] fPowerLog p k)
    {X : (Fin d → ℤ) → Ω → ℝ} (hX : ∀ n, Measurable (X n))
    (hIndep : ProbabilityTheory.iIndepFun X P)
    (hIdent : ∀ n, ProbabilityTheory.IdentDistrib (X n) (X 0) P P)
    (hTail : HasTailInv (P.map (X 0)) f) :
    Filter.Tendsto (fun L ↦ (ProbabilityMeasure.map ⟨P, inferInstance⟩
        (fun ω ↦ hamiltonianPointProcess d L α f (subcriticalGammaCube d α p k)
          (fun m ↦ X m ω)) :
          ProbabilityMeasure (LocallyFiniteMeasure (Set.Ioi (0 : ℝ)))))
      Filter.atTop (𝓝 poissonPointProcessNu) := by
  obtain ⟨hA1, hA2⟩ :=
    theorem3_part1_cube_of_eventuallyEq hd hα hp hlt k hf_pos hf_c1 hf_eq hIdent hTail
  exact theorem2_hamiltonianPointProcess_tendsto_poisson hα hX hIndep hIdent hTail hA1 hA2

/-- **Theorem 3(2) + Theorem 2**: in the critical regime `α * p = d`, for any positive
`C^1((0, ∞))` function `f =ᶠ[atTop] fPowerLog p k` and i.i.d. field `{X n}` with tail inverse `f`,
the rescaled Hamiltonian extremal eigenvalue point process with scaling
`criticalGammaRep d k` converges in distribution to `poissonPointProcessNu`. -/
theorem theorem3_part2_hamiltonianPointProcess_tendsto_poisson {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} (hd : 1 ≤ d) {α p : ℝ}
    (hp : 0 < p) (heq : α * p = d) (k : ℕ)
    {f : ℝ → ℝ} (hf_pos : ∀ x > 0, 0 < f x) (hf_c1 : ContDiffOn ℝ 1 f (Set.Ioi 0))
    (hf_eq : f =ᶠ[atTop] fPowerLog p k)
    {X : (Fin d → ℤ) → Ω → ℝ} (hX : ∀ n, Measurable (X n))
    (hIndep : ProbabilityTheory.iIndepFun X P)
    (hIdent : ∀ n, ProbabilityTheory.IdentDistrib (X n) (X 0) P P)
    (hTail : HasTailInv (P.map (X 0)) f) :
    Filter.Tendsto (fun L ↦ (ProbabilityMeasure.map ⟨P, inferInstance⟩
        (fun ω ↦ hamiltonianPointProcess d L α f (criticalGammaRep d k)
          (fun m ↦ X m ω)) :
          ProbabilityMeasure (LocallyFiniteMeasure (Set.Ioi (0 : ℝ)))))
      Filter.atTop (𝓝 poissonPointProcessNu) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hα : 0 < α := pos_of_mul_pos_left (heq.symm ▸ hd_pos) hp.le
  obtain ⟨hA1, hA2⟩ :=
    theorem3_part2_of_eventuallyEq hd hp heq k hf_pos hf_c1 hf_eq hIdent hTail
  exact theorem2_hamiltonianPointProcess_tendsto_poisson hα.le hX hIndep hIdent hTail hA1 hA2

/-- **Concrete inhabited witness & disproof (subcritical `d ≥ 2`)**: for every `d ≥ 2`, `α ≥ 0`,
`p > 0` with `α * p < d`, and `k : ℕ`, there exist a probability space `(Ω, P)` and an i.i.d.
random field `{X n}` satisfying `HasTailInv (P.map (X 0)) (fPowerLogTail p k)` on which the
repaired cube scaling `subcriticalGammaCube d α p k` yields Poisson point process convergence of
`hamiltonianPointProcess`, while the verbatim spherical sequence `subcriticalGammaSphere d α p k`
fails `Assumption2`. -/
theorem exists_iid_subcritical_poisson_and_not_sphere {d : ℕ} (hd : 2 ≤ d) {α p : ℝ}
    (hα : 0 ≤ α) (hp : 0 < p) (hlt : α * p < d) (k : ℕ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : (Fin d → ℤ) → Ω → ℝ),
      (∀ n, Measurable (X n)) ∧ ProbabilityTheory.iIndepFun X P ∧
      (∀ n, ProbabilityTheory.IdentDistrib (X n) (X 0) P P) ∧
      HasTailInv (P.map (X 0)) (fPowerLogTail p k) ∧
      Filter.Tendsto (fun L ↦ (ProbabilityMeasure.map ⟨P, inferInstance⟩
          (fun ω ↦ hamiltonianPointProcess d L α (fPowerLogTail p k)
            (subcriticalGammaCube d α p k) (fun m ↦ X m ω)) :
            ProbabilityMeasure (LocallyFiniteMeasure (Set.Ioi (0 : ℝ)))))
        Filter.atTop (𝓝 poissonPointProcessNu) ∧
      ¬ Assumption2 P α X (fPowerLogTail p k) (subcriticalGammaSphere d α p k) := by
  obtain ⟨Ω, mΩ, P, hP, X, hX, hIndep, hIdent, hTail⟩ := exists_iid_fPowerLogTail d hp k
  have hd1 : 1 ≤ d := by omega
  obtain ⟨hA1, hA2⟩ := theorem3_part1_cube hd1 hα hp hlt k hIdent hTail
  exact ⟨Ω, mΩ, P, hP, X, hX, hIndep, hIdent, hTail,
    theorem2_hamiltonianPointProcess_tendsto_poisson hα hX hIndep hIdent hTail hA1 hA2,
    not_assumption2_subcriticalGammaSphere_of_two_le hd hα hp hlt k hIdent hTail⟩

/-- **Concrete inhabited witness & disproof (critical `k ≥ 1`, `α ≠ 1`)**: for every `d ≥ 1`,
`k ≥ 1`, `p > 0`, `α * p = d`, and `α ≠ 1`, there exist a probability space `(Ω, P)` and an i.i.d.
random field `{X n}` satisfying `HasTailInv (P.map (X 0)) (fPowerLogTail p k)` on which the
repaired critical scaling `criticalGammaRep d k` yields Poisson point process convergence of
`hamiltonianPointProcess`, while the verbatim sequence `criticalGamma d p k` fails `Assumption2`. -/
theorem exists_iid_critical_poisson_and_not_paper_const {d : ℕ} (hd : 1 ≤ d) {α p : ℝ}
    (hp : 0 < p) (heq : α * p = d) {k : ℕ} (hk : 1 ≤ k) (hα_ne : α ≠ 1) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : (Fin d → ℤ) → Ω → ℝ),
      (∀ n, Measurable (X n)) ∧ ProbabilityTheory.iIndepFun X P ∧
      (∀ n, ProbabilityTheory.IdentDistrib (X n) (X 0) P P) ∧
      HasTailInv (P.map (X 0)) (fPowerLogTail p k) ∧
      Filter.Tendsto (fun L ↦ (ProbabilityMeasure.map ⟨P, inferInstance⟩
          (fun ω ↦ hamiltonianPointProcess d L α (fPowerLogTail p k)
            (criticalGammaRep d k) (fun m ↦ X m ω)) :
            ProbabilityMeasure (LocallyFiniteMeasure (Set.Ioi (0 : ℝ)))))
        Filter.atTop (𝓝 poissonPointProcessNu) ∧
      ¬ Assumption2 P α X (fPowerLogTail p k) (criticalGamma d p k) := by
  obtain ⟨Ω, mΩ, P, hP, X, hX, hIndep, hIdent, hTail⟩ := exists_iid_fPowerLogTail d hp k
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hα : 0 < α := pos_of_mul_pos_left (heq.symm ▸ hd_pos) hp.le
  obtain ⟨hA1, hA2⟩ := theorem3_part2 hd hp heq k hIdent hTail
  exact ⟨Ω, mΩ, P, hP, X, hX, hIndep, hIdent, hTail,
    theorem2_hamiltonianPointProcess_tendsto_poisson hα.le hX hIndep hIdent hTail hA1 hA2,
    not_assumption2_criticalGamma_of_ne_one hd hp heq hk hα_ne hIdent hTail⟩

end Papers.arxiv_2204_13947
