module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Heidari, Achilleas Anastasopoulos,
   S. Sandeep Pradhan, "Upper Bounds on the Feedback Error Exponent of Channels With States and
   Memory", arXiv:2202.09933 (v1), https://arxiv.org/abs/2202.09933. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_09933.SoundLemmas
public import Mathlib.Probability.Martingale.OptionalStopping

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Probability.Process.HittingTime
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Supermartingale Maximal Inequality, Auxiliary Exponential, and Non-Vacuity (`arXiv:2202.09933v1`)

Sound maximal-inequality, auxiliary exponential, and joint non-vacuity theorems for
`arXiv:2202.09933v1`:

- Maximal inequality for discrete nonnegative supermartingales (`lem:super martingale`,
  `proof_lem_S.tex:33-38`): `supermartingale_maximal_le_of_le` and `supermartingale_maximal_le`.
- Auxiliary exponential inequality (`eq:fy 1`, `proof_lem_submartingle.tex:31-33`):
  `drift_auxiliary_ineq`.
- Non-vacuity witness: `exists_valid_stochastic_state_vlc_system`.

## Formalization notes

See `Papers/arxiv_2202_09933/README.md` (`## Formalization Notes` and `## Refuted Key Results`)
for the refuted claims of `arXiv:2202.09933v1`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Filter MeasureTheory ProbabilityTheory InformationTheory Set

namespace Papers.arxiv_2202_09933

/-! ### Supermartingale maximal inequality (`lem:super martingale`, `proof_lem_S.tex`) -/

section MaximalInequality

/-- Finite-horizon maximal inequality for a discrete nonnegative supermartingale `M` after a
bounded stopping time `τ ≤ N` (`proof_lem_S.tex:40-52`). -/
theorem supermartingale_maximal_le_of_le {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ m₀}
    {M : ℕ → Ω → ℝ} (hM : Supermartingale M ℱ μ) (hM_nn : ∀ t ω, 0 ≤ M t ω)
    {τ : Ω → ℕ∞} (hτ : IsStoppingTime ℱ τ) {N : ℕ} (hτ_le : ∀ ω, τ ω ≤ N)
    {c : ℝ} (hc : 0 < c) (n : ℕ) :
    μ.real {ω | ∃ t ≤ n, τ ω ≤ (t : ℕ∞) ∧ c < M t ω} ≤
      (∫ ω, stoppedValue M τ ω ∂μ) / c := by
  classical
  let π : Ω → ℕ∞ := fun ω ↦
    if τ ω ≤ (n : ℕ∞) then ((hittingBtwn M (Set.Ioi c) (τ ω).toNat n ω : ℕ) : ℕ∞) else τ ω
  have hτ_le_π : τ ≤ π := fun ω ↦ by
    dsimp only [π]
    split_ifs with h
    · have hne : τ ω ≠ ⊤ := fun htop ↦ by simp [htop] at h
      have htoNat : (τ ω).toNat ≤ n := ENat.toNat_le_of_le_natCast h
      have hhit := le_hittingBtwn (u := M) (s := Set.Ioi c) htoNat ω
      have hcoe : ((τ ω).toNat : ℕ∞) = τ ω := ENat.natCast_toNat hne
      rw [← hcoe]
      exact Nat.cast_le.mpr hhit
    · exact le_rfl
  have hπ_bdd : ∀ ω, π ω ≤ (max N n : ℕ∞) := fun ω ↦ by
    dsimp only [π]
    split_ifs with h
    · exact Nat.cast_le.mpr ((hittingBtwn_le ω).trans (le_max_right N n))
    · exact (hτ_le ω).trans (Nat.cast_le.mpr (le_max_left N n))
  have hπ_stop : IsStoppingTime ℱ π := fun k ↦ by
    change MeasurableSet[ℱ k] {ω | π ω ≤ (k : ℕ∞)}
    rcases le_or_gt n k with hnk | hkn
    · have hset : {ω | π ω ≤ (k : ℕ∞)} = {ω | τ ω ≤ (k : ℕ∞)} := by
        ext ω
        simp only [Set.mem_ofPred_eq, π]
        split_ifs with h
        · have hle : ((hittingBtwn M (Set.Ioi c) (τ ω).toNat n ω : ℕ) : ℕ∞) ≤ (k : ℕ∞) :=
            Nat.cast_le.mpr ((hittingBtwn_le ω).trans hnk)
          exact iff_of_true hle (h.trans (Nat.cast_le.mpr hnk))
        · rfl
      rw [hset]
      exact hτ k
    · have hset : {ω | π ω ≤ (k : ℕ∞)} =
          ⋃ (i : ℕ) (_ : i ≤ k),
            ({ω | τ ω = (i : ℕ∞)} ∩ {ω | hittingBtwn M (Set.Ioi c) i n ω ≤ k}) := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, exists_prop, π]
        constructor
        · intro hle
          split_ifs at hle with hτn
          · have hne : τ ω ≠ ⊤ := fun htop ↦ by simp [htop] at hτn
            have htoNat : (τ ω).toNat ≤ n := ENat.toNat_le_of_le_natCast hτn
            have hhit := le_hittingBtwn (u := M) (s := Set.Ioi c) htoNat ω
            have hle' : hittingBtwn M (Set.Ioi c) (τ ω).toNat n ω ≤ k :=
              Nat.cast_le.mp hle
            exact ⟨(τ ω).toNat, hhit.trans hle', (ENat.natCast_toNat hne).symm, hle'⟩
          · have hlt : (k : ℕ∞) < τ ω :=
              lt_of_lt_of_le (Nat.cast_lt.mpr hkn) (not_le.mp hτn).le
            exact absurd (hle.trans_lt hlt) (lt_irrefl _)
        · rintro ⟨i, hik, hτi, hhit⟩
          have hτn : τ ω ≤ (n : ℕ∞) := hτi ▸ Nat.cast_le.mpr (hik.trans hkn.le)
          simp only [hτn, ↓reduceIte]
          have htoNat : (τ ω).toNat = i := by
            rw [hτi, ENat.toNat_natCast]
          rw [htoNat]
          exact Nat.cast_le.mpr hhit
      rw [hset]
      refine MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun hik ↦ ?_
      have hτ_eq : MeasurableSet[ℱ k] {ω | τ ω = (i : ℕ∞)} :=
        ℱ.mono hik _ (hτ.measurableSet_eq_of_countable i)
      have hhit_meas : MeasurableSet[ℱ k] {ω | hittingBtwn M (Set.Ioi c) i n ω ≤ k} := by
        have h := hM.stronglyAdapted.adapted.isStoppingTime_hittingBtwn
          (s := Set.Ioi c) (n := i) (n' := n) (measurableSet_Ioi (a := c)) k
        simpa only [WithTop.coe_le_coe] using h
      exact hτ_eq.inter hhit_meas
  let E : Set Ω := {ω | ∃ t ≤ n, τ ω ≤ (t : ℕ∞) ∧ c < M t ω}
  have hE_meas : MeasurableSet E := by
    have hE_eq : E = ⋃ (t : ℕ) (_ : t ≤ n), ({ω | τ ω ≤ (t : ℕ∞)} ∩ {ω | c < M t ω}) := by
      ext ω
      simp only [E, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, exists_prop]
    rw [hE_eq]
    refine MeasurableSet.iUnion fun t ↦ MeasurableSet.iUnion fun _ ↦ ?_
    exact (ℱ.le t _ (hτ t)).inter
      (((hM.stronglyMeasurable t).measurable.mono (ℱ.le t) le_rfl) measurableSet_Ioi)
  have hc_le_E : ∀ ω ∈ E, c ≤ stoppedValue M π ω := by
    rintro ω ⟨t, htn, hτt, hct⟩
    have hτn : τ ω ≤ (n : ℕ∞) := hτt.trans (Nat.cast_le.mpr htn)
    have hπ_eq : π ω = ((hittingBtwn M (Set.Ioi c) (τ ω).toNat n ω : ℕ) : ℕ∞) := by
      simp only [π, hτn, ↓reduceIte]
    have hmem : stoppedValue M
        (fun ω' ↦ ((hittingBtwn M (Set.Ioi c) (τ ω).toNat n ω' : ℕ) : WithTop ℕ)) ω ∈
        Set.Ioi c :=
      stoppedValue_hittingBtwn_mem ⟨t, ⟨ENat.toNat_le_of_le_natCast hτt, htn⟩, hct⟩
    have h_cast : π ω = WithTop.some (hittingBtwn M (Set.Ioi c) (τ ω).toNat n ω) :=
      hπ_eq.trans (congrFun ENat.some_eq_natCast _).symm
    have hsv_eq : stoppedValue M π ω =
        stoppedValue M
          (fun ω' ↦ ((hittingBtwn M (Set.Ioi c) (τ ω).toNat n ω' : ℕ) : WithTop ℕ)) ω := by
      simp only [stoppedValue, h_cast]
      rfl
    rw [hsv_eq]
    exact le_of_lt hmem
  have hπ_int : Integrable (stoppedValue M π) μ := by
    have hneg := hM.neg.integrable_stoppedValue hπ_stop hπ_bdd
    have h_eq : stoppedValue (-M) π = -stoppedValue M π := by ext ω; rfl
    rw [h_eq] at hneg
    simpa only [neg_neg] using hneg.neg
  have host : ∫ ω, stoppedValue M π ω ∂μ ≤ ∫ ω, stoppedValue M τ ω ∂μ := by
    have hsub := hM.neg.expected_stoppedValue_mono hτ hπ_stop hτ_le_π hπ_bdd
    change ∫ ω, -stoppedValue M τ ω ∂μ ≤ ∫ ω, -stoppedValue M π ω ∂μ at hsub
    rw [integral_neg, integral_neg, neg_le_neg_iff] at hsub
    exact hsub
  have hc_mul : c * μ.real E ≤ ∫ ω, stoppedValue M τ ω ∂μ := by
    calc
      c * μ.real E = ∫ _ in E, c ∂μ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ ω in E, stoppedValue M π ω ∂μ :=
        setIntegral_mono_on (integrableOn_const (hs := measure_ne_top μ E))
          hπ_int.integrableOn hE_meas hc_le_E
      _ ≤ ∫ ω, stoppedValue M π ω ∂μ :=
        setIntegral_le_integral hπ_int (Filter.Eventually.of_forall fun ω ↦ hM_nn _ _)
      _ ≤ ∫ ω, stoppedValue M τ ω ∂μ := host
  exact (le_div_iff₀ hc).mpr (by linarith)

/-- **Maximal inequality for supermartingales** (`lem:super martingale`, `proof_lem_S.tex:33-38`):
for a discrete nonnegative supermartingale `M`, bounded stopping time `τ ≤ N`, and `c > 0`,
`μ.real {ω | ∃ t : ℕ, τ ω ≤ t ∧ c < M t ω} ≤ (∫ ω, stoppedValue M τ ω ∂μ) / c`. -/
theorem supermartingale_maximal_le {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ m₀}
    {M : ℕ → Ω → ℝ} (hM : Supermartingale M ℱ μ) (hM_nn : ∀ t ω, 0 ≤ M t ω)
    {τ : Ω → ℕ∞} (hτ : IsStoppingTime ℱ τ) {N : ℕ} (hτ_le : ∀ ω, τ ω ≤ N)
    {c : ℝ} (hc : 0 < c) :
    μ.real {ω | ∃ t : ℕ, τ ω ≤ (t : ℕ∞) ∧ c < M t ω} ≤
      (∫ ω, stoppedValue M τ ω ∂μ) / c := by
  let A : ℕ → Set Ω := fun n ↦ {ω | ∃ t ≤ n, τ ω ≤ (t : ℕ∞) ∧ c < M t ω}
  have hmono : Monotone A := fun m n hmn ω ⟨t, htm, hτt, hct⟩ ↦ ⟨t, htm.trans hmn, hτt, hct⟩
  have hUnion : {ω | ∃ t : ℕ, τ ω ≤ (t : ℕ∞) ∧ c < M t ω} = ⋃ n : ℕ, A n := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, A]
    exact ⟨fun ⟨t, hτt, hct⟩ ↦ ⟨t, t, le_rfl, hτt, hct⟩, fun ⟨_, t, _, hτt, hct⟩ ↦ ⟨t, hτt, hct⟩⟩
  have htend : Tendsto (fun n ↦ μ.real (A n)) atTop (nhds (μ.real (⋃ n : ℕ, A n))) :=
    ((ENNReal.continuousAt_toReal (measure_ne_top μ _)).tendsto).comp
      (tendsto_measure_iUnion_atTop hmono)
  rw [hUnion]
  exact le_of_tendsto htend (Filter.Eventually.of_forall fun n ↦
    supermartingale_maximal_le_of_le hM hM_nn hτ hτ_le hc n)

end MaximalInequality

/-! ### Auxiliary exponential inequality (`eq:fy 1`, `proof_lem_submartingle.tex:31-33`) -/

section AuxiliaryExponential

/-- **Auxiliary exponential inequality** (`eq:fy 1`, `proof_lem_submartingle.tex:31-33`):
for `0 < ε`, `0 < I ≤ D`, and `0 < k₃`, there exists `lam₀ > 0` such that for all `lam ∈ (0, lam₀)`
and `y ∈ (-k₃, 0)`, `(ε / I) * (Real.exp y - 1) - y / D < (1 - Real.exp (lam * y)) / (lam * D)`. -/
theorem drift_auxiliary_ineq {ε I D k₃ : ℝ} (hε : 0 < ε) (hI : 0 < I) (hID : I ≤ D)
    (hk₃ : 0 < k₃) :
    ∃ lam₀ > 0, ∀ lam ∈ Set.Ioo 0 lam₀, ∀ y ∈ Set.Ioo (-k₃) 0,
      (ε / I) * (Real.exp y - 1) - y / D < (1 - Real.exp (lam * y)) / (lam * D) := by
  have hD : 0 < D := lt_of_lt_of_le hI hID
  have hexp_lt : Real.exp (-k₃) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hk₃)
  let c₀ : ℝ := (ε / I) * ((1 - Real.exp (-k₃)) / k₃)
  have hc₀ : 0 < c₀ := mul_pos (div_pos hε hI) (div_pos (sub_pos.mpr hexp_lt) hk₃)
  refine ⟨2 * D * c₀ / k₃, div_pos (mul_pos (mul_pos two_pos hD) hc₀) hk₃, fun lam hlam y hy ↦ ?_⟩
  have hlam_pos : 0 < lam := hlam.1
  have hlam_lt : lam < 2 * D * c₀ / k₃ := hlam.2
  have hy_gt : -k₃ < y := hy.1
  have hy_lt : y < 0 := hy.2
  let g : ℝ → ℝ := fun u ↦ 1 - u + u ^ 2 / 2 - Real.exp (-u)
  let g' : ℝ → ℝ := fun u ↦ -1 + u + Real.exp (-u)
  have hg' : ∀ u : ℝ, HasDerivAt g (g' u) u := fun u ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x + x ^ 2 / 2) (-1 + u) u := by
      have ha : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) u := by
        simpa using (hasDerivAt_id u).const_sub 1
      have hb : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) u u := by
        simpa using ((hasDerivAt_pow 2 u).div_const 2)
      exact ha.fun_add hb
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-u)) u := by
      simpa using (hasDerivAt_neg u).exp
    have h3 := h1.fun_sub h2
    have heq : (-1 + u) - (-Real.exp (-u)) = g' u := by dsimp [g']; ring
    exact heq ▸ h3
  have hexp_bound : Real.exp (lam * y) ≤ 1 + lam * y + (lam * y) ^ 2 / 2 := by
    let u := -lam * y
    have hu_pos : 0 < u := (mul_pos hlam_pos (neg_pos.mpr hy_lt)).trans_eq (by ring)
    obtain ⟨c, _, hc_slope⟩ := exists_hasDerivAt_eq_slope g g' hu_pos
      (fun x _ ↦ (hg' x).continuousAt.continuousWithinAt) (fun x _ ↦ hg' x)
    have hgc_nn : 0 ≤ g' c := by linarith [Real.add_one_le_exp (-c)]
    have hgu_nn : 0 ≤ g u := by
      have hdiv : 0 ≤ (g u - g 0) / (u - 0) := hc_slope ▸ hgc_nn
      have hsub : 0 ≤ g u - g 0 := (div_nonneg_iff.mp hdiv).elim (fun h ↦ h.1)
        (fun h ↦ by linarith)
      simpa [g] using hsub
    have hu_sq : u ^ 2 = (lam * y) ^ 2 := by dsimp [u]; ring
    dsimp [g] at hgu_nn
    rw [hu_sq] at hgu_nn
    have hneg_u : -u = lam * y := by dsimp [u]; ring
    rw [hneg_u] at hgu_nn
    linarith
  have hconvex_y : Real.exp y - 1 ≤ -((-y) / k₃) * (1 - Real.exp (-k₃)) := by
    let t := -y / k₃
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hk₃.le
    have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ((div_le_one hk₃).mpr (by linarith))
    have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-k₃)) ht1 ht0 (by ring)
    have hy_comb : (1 - t) • (0 : ℝ) + t • (-k₃) = y := by
      dsimp [t]; field_simp; ring
    rw [hy_comb, smul_eq_mul, smul_eq_mul, Real.exp_zero, mul_one] at hconv
    linarith
  have hLHS : (ε / I) * (Real.exp y - 1) ≤ -(c₀ * (-y)) := by
    have h1 := mul_le_mul_of_nonneg_left hconvex_y (div_pos hε hI).le
    have heq : (ε / I) * (-((-y) / k₃) * (1 - Real.exp (-k₃))) = -(c₀ * (-y)) := by
      dsimp [c₀]; ring
    exact h1.trans_eq heq
  have hRHS : -y / D - lam * y ^ 2 / (2 * D) ≤ (1 - Real.exp (lam * y)) / (lam * D) := by
    have hnum : -lam * y - (lam * y) ^ 2 / 2 ≤ 1 - Real.exp (lam * y) := by linarith
    have hdiv := div_le_div_of_nonneg_right hnum (mul_pos hlam_pos hD).le
    have hsimp : (-lam * y - (lam * y) ^ 2 / 2) / (lam * D) = -y / D - lam * y ^ 2 / (2 * D) := by
      field_simp
    exact hsimp ▸ hdiv
  have hgap : lam * y ^ 2 / (2 * D) < c₀ * (-y) := by
    have hneg_y : 0 < -y := neg_pos.mpr hy_lt
    have hy_sq : y ^ 2 < (-y) * k₃ := by
      have : (-y) * (-y) < (-y) * k₃ := mul_lt_mul_of_pos_left (by linarith) hneg_y
      linarith [show y ^ 2 = (-y) * (-y) by ring]
    have h1 : lam * y ^ 2 / (2 * D) < lam * ((-y) * k₃) / (2 * D) :=
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hy_sq hlam_pos) (mul_pos two_pos hD)
    have h2 : lam * k₃ / (2 * D) < c₀ := by
      rw [div_lt_iff₀ (mul_pos two_pos hD)]
      have h3 := (lt_div_iff₀ hk₃).mp hlam_lt
      linarith
    have h4 : lam * ((-y) * k₃) / (2 * D) = (lam * k₃ / (2 * D)) * (-y) := by ring
    exact h1.trans_le (h4 ▸ mul_le_mul_of_nonneg_right h2.le hneg_y.le)
  rw [neg_div] at hRHS
  linarith

end AuxiliaryExponential

/-! ### Joint non-vacuity witness (`exists_valid_stochastic_state_vlc_system`) -/

section NonVacuity

private def witnessStateKernel : StateKernel Bool Bool :=
  fun t sPrev xPrev ↦ match t with
    | 0 => PMF.uniformFintype Bool
    | k + 1 =>
      let prev := xor (sPrev ⟨k, Nat.lt_succ_self k⟩) (xPrev ⟨k, Nat.lt_succ_self k⟩)
      binarySymmetricChannel (1 / 4) (by norm_num) (by norm_num) prev

private def witnessQ : Bool → DiscreteChannel Bool Bool
  | false => binarySymmetricChannel (1 / 8) (by norm_num) (by norm_num)
  | true => binarySymmetricChannel (1 / 4) (by norm_num) (by norm_num)

private def witnessVLC : VLC Bool Bool 2 2 where
  encoder _ w _ := decide (w.1 = 1)
  decoder t y :=
    if ht : 1 ≤ t.1 then
      if y ⟨0, by omega⟩ && y ⟨1, by omega⟩ then 1 else 0
    else 0
  stopTime _ := 2
  stopTime_pos _ := by omega
  stopTime_le _ := by omega
  stopTime_causal _ _ _ _ _ := Iff.rfl

/-- Concrete non-vacuity witness for the stochastic-state VLC framework: binary alphabets with
nontrivial state-dependent channel `witnessQ`, genuine input/state-dependent Markov memory
`witnessStateKernel`, and `(2, 2)`-VLC `witnessVLC` with `0 < E[T]` and `P_e < 1 / 2`. -/
theorem exists_valid_stochastic_state_vlc_system :
    ∃ (X Y S : Type) (_ : Fintype X) (_ : Fintype Y) (_ : Fintype S)
      (_ : Nonempty X) (_ : Nonempty Y) (_ : Nonempty S)
      (M N : ℕ) (_ : NeZero M) (Q : S → DiscreteChannel X Y) (stateKernel : StateKernel X S)
      (vlc : VLC X Y M N),
      2 ≤ M ∧ 2 ≤ N ∧ (∀ s x y, 0 < Q s x y) ∧
        (∃ s₁ s₂ x y, Q s₁ x y ≠ Q s₂ x y) ∧
        (∃ t sPrev₁ sPrev₂ xPrev, stateKernel t sPrev₁ xPrev ≠ stateKernel t sPrev₂ xPrev) ∧
        0 < vlc.expectedStopTime Q stateKernel ∧
        vlc.errorProb Q stateKernel < 1 / 2 := by
  refine ⟨Bool, Bool, Bool, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, 2, 2, inferInstance,
    witnessQ, witnessStateKernel, witnessVLC, by omega, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · intro s x y
    cases s <;> cases x <;> cases y <;>
      simp [witnessQ, binarySymmetricChannel_apply, ENNReal.ofReal_pos] <;> norm_num
  · refine ⟨false, true, false, false, ?_⟩
    intro heq
    have := congrArg ENNReal.toReal heq
    simp [witnessQ] at this
    norm_num at this
  · refine ⟨1, fun _ ↦ false, fun _ ↦ true, fun _ ↦ false, ?_⟩
    intro heq
    have h0 := PMF.ext_iff.mp heq false
    have h0' := congrArg ENNReal.toReal h0
    simp [witnessStateKernel] at h0'
    norm_num at h0'
  · exact lt_of_lt_of_le (by norm_num)
      (witnessVLC.one_le_expectedStopTime witnessQ witnessStateKernel)
  · have hQ_le : ∀ s x y : Bool,
        (witnessQ s x y).toReal ≤ if y = x then (7 / 8 : ℝ) else (1 / 4 : ℝ) := fun s x y ↦ by
      cases s <;> cases x <;> cases y <;> simp [witnessQ] <;> norm_num
    let b : Fin 2 → Bool := fun w ↦ decide (w.1 = 1)
    let c : Bool → Bool → ℝ := fun x y ↦ if y = x then 7 / 8 else 1 / 4
    have hpath : ∀ (w : Fin 2) (y₀ y₁ : Bool),
        (∑ s₀ : Bool, ∑ s₁ : Bool,
          (witnessStateKernel 0 Fin.elim0 Fin.elim0 s₀).toReal *
            (witnessQ s₀ (b w) y₀).toReal *
            (witnessStateKernel 1 (fun _ ↦ s₀) (fun _ ↦ b w) s₁).toReal *
            (witnessQ s₁ (b w) y₁).toReal) ≤ c (b w) y₀ * c (b w) y₁ := fun w y₀ y₁ ↦ by
      have hstep1 : ∀ s₀ : Bool,
          (∑ s₁ : Bool, (witnessStateKernel 1 (fun _ ↦ s₀) (fun _ ↦ b w) s₁).toReal *
            (witnessQ s₁ (b w) y₁).toReal) ≤ c (b w) y₁ := fun s₀ ↦ by
        calc _ ≤ ∑ s₁ : Bool, (witnessStateKernel 1 (fun _ ↦ s₀) (fun _ ↦ b w) s₁).toReal *
                c (b w) y₁ :=
            Finset.sum_le_sum fun s₁ _ ↦ mul_le_mul_of_nonneg_left (hQ_le s₁ (b w) y₁)
              ENNReal.toReal_nonneg
          _ = c (b w) y₁ := by rw [← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
      calc
        ∑ s₀ : Bool, ∑ s₁ : Bool,
            (witnessStateKernel 0 Fin.elim0 Fin.elim0 s₀).toReal *
              (witnessQ s₀ (b w) y₀).toReal *
              (witnessStateKernel 1 (fun _ ↦ s₀) (fun _ ↦ b w) s₁).toReal *
              (witnessQ s₁ (b w) y₁).toReal
            = ∑ s₀ : Bool,
                ((witnessStateKernel 0 Fin.elim0 Fin.elim0 s₀).toReal *
                  (witnessQ s₀ (b w) y₀).toReal) *
                ∑ s₁ : Bool, (witnessStateKernel 1 (fun _ ↦ s₀) (fun _ ↦ b w) s₁).toReal *
                  (witnessQ s₁ (b w) y₁).toReal := by
          refine Finset.sum_congr rfl fun s₀ _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s₁ _ ↦ by ring
        _ ≤ ∑ s₀ : Bool,
              ((witnessStateKernel 0 Fin.elim0 Fin.elim0 s₀).toReal * c (b w) y₀) *
                c (b w) y₁ := by
          refine Finset.sum_le_sum fun s₀ _ ↦ mul_le_mul ?_ (hstep1 s₀)
            (Finset.sum_nonneg fun s₁ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) ?_
          · exact mul_le_mul_of_nonneg_left (hQ_le s₀ (b w) y₀) ENNReal.toReal_nonneg
          · exact mul_nonneg ENNReal.toReal_nonneg (by dsimp [c]; split_ifs <;> norm_num)
        _ = c (b w) y₀ * c (b w) y₁ := by
          simp_rw [mul_assoc, ← Finset.sum_mul, PMF.sum_toReal_eq_one, one_mul]
    have hcond_err : ∀ w : Fin 2,
        (∑ z : Fin 2 → Bool × Bool × Bool,
          if witnessVLC.decode (fun i ↦ (z i).2.2) ≠ w then
            (vlcConditionalPathPMF witnessQ witnessStateKernel witnessVLC w 2 le_rfl z).toReal
          else 0) ≤
      ∑ y₀ : Bool, ∑ y₁ : Bool,
            if (if y₀ && y₁ then (1 : Fin 2) else 0) ≠ w then
              c (b w) y₀ * c (b w) y₁
            else 0 := fun w ↦ by
      let e : (Fin 2 → Bool × Bool × Bool) ≃
          (Bool × Bool) × (Bool × Bool) × (Bool × Bool) :=
        { toFun := fun z ↦ (((z 0).1, (z 1).1), ((z 0).2.2, (z 1).2.2), ((z 0).2.1, (z 1).2.1))
          invFun := fun p i ↦ if i.1 = 0 then (p.1.1, p.2.2.1, p.2.1.1)
            else (p.1.2, p.2.2.2, p.2.1.2)
          left_inv := fun z ↦ funext fun i ↦ by fin_cases i <;> rfl
          right_inv := fun p ↦ by rcases p with ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩; rfl }
      have he_sum : (∑ z : Fin 2 → Bool × Bool × Bool,
          if witnessVLC.decode (fun i ↦ (z i).2.2) ≠ w then
            (vlcConditionalPathPMF witnessQ witnessStateKernel witnessVLC w 2 le_rfl z).toReal
          else 0) =
          ∑ p : (Bool × Bool) × (Bool × Bool) × (Bool × Bool),
            if (if p.2.1.1 && p.2.1.2 then (1 : Fin 2) else 0) ≠ w then
              (vlcConditionalPathPMF witnessQ witnessStateKernel witnessVLC w 2 le_rfl
                (e.symm p)).toReal
            else 0 := by
        refine Fintype.sum_equiv e _ _ fun z ↦ ?_
        have hdec : witnessVLC.decode (fun i ↦ (z i).2.2) =
            if (z 0).2.2 && (z 1).2.2 then (1 : Fin 2) else 0 := by
          rw [VLC.decode_def]; rfl
        rw [hdec, e.symm_apply_apply]; rfl
      rw [he_sum, Fintype.sum_prod_type, Finset.sum_eq_single (b w, b w)]
      · rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
        refine Finset.sum_le_sum fun y₀ _ ↦ Finset.sum_le_sum fun y₁ _ ↦ ?_
        change (∑ spair : Bool × Bool,
            if (if (y₀ && y₁) = true then (1 : Fin 2) else 0) ≠ w then
              (vlcConditionalPathPMF witnessQ witnessStateKernel witnessVLC w 2 le_rfl
                (e.symm ((b w, b w), (y₀, y₁), spair))).toReal
            else 0) ≤
          if (if (y₀ && y₁) = true then (1 : Fin 2) else 0) ≠ w then
            c (b w) y₀ * c (b w) y₁
          else 0
        by_cases hcond : (if (y₀ && y₁) = true then (1 : Fin 2) else 0) ≠ w
        · simp_rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond h)]
          rw [Fintype.sum_prod_type]
          have hpath_eq : (∑ s₀ : Bool, ∑ s₁ : Bool,
              (vlcConditionalPathPMF witnessQ witnessStateKernel witnessVLC w 2 le_rfl
                (e.symm ((b w, b w), (y₀, y₁), (s₀, s₁)))).toReal) =
              ∑ s₀ : Bool, ∑ s₁ : Bool,
                (witnessStateKernel 0 Fin.elim0 Fin.elim0 s₀).toReal *
                  (witnessQ s₀ (b w) y₀).toReal *
                  (witnessStateKernel 1 (fun _ ↦ s₀) (fun _ ↦ b w) s₁).toReal *
                  (witnessQ s₁ (b w) y₁).toReal := by
            refine Finset.sum_congr rfl fun s₀ _ ↦ Finset.sum_congr rfl fun s₁ _ ↦ ?_
            have heval : vlcConditionalPathPMF witnessQ witnessStateKernel witnessVLC w 2 le_rfl
                (e.symm ((b w, b w), (y₀, y₁), (s₀, s₁))) =
                witnessStateKernel 0 Fin.elim0 Fin.elim0 s₀ *
                  witnessQ s₀ (b w) y₀ *
                  witnessStateKernel 1 (fun _ ↦ s₀) (fun _ ↦ b w) s₁ *
                  witnessQ s₁ (b w) y₁ := by
              let z0 : Fin 0 → Bool × Bool × Bool := Fin.elim0
              let z1 : Fin 1 → Bool × Bool × Bool := Fin.snoc z0 (b w, s₀, y₀)
              have hz_eq : e.symm ((b w, b w), (y₀, y₁), (s₀, s₁)) =
                  Fin.snoc (α := fun _ ↦ Bool × Bool × Bool) z1 (b w, s₁, y₁) := by
                funext i; fin_cases i <;> rfl
              have he1 : b w = witnessVLC.encoder ⟨1, by omega⟩ w (fun i ↦ (z1 i).2.2) := rfl
              have he0 : b w = witnessVLC.encoder ⟨0, by omega⟩ w (fun i ↦ (z0 i).2.2) := rfl
              have hz0 : z0 = Fin.elim0 := rfl
              have hs0 : (fun i : Fin 0 ↦ (z0 i).2.1) = Fin.elim0 := Subsingleton.elim _ _
              have hx0 : (fun i : Fin 0 ↦ (z0 i).1) = Fin.elim0 := Subsingleton.elim _ _
              have hs1 : (fun i : Fin 1 ↦ (z1 i).2.1) = fun _ ↦ s₀ :=
                funext fun i ↦ by fin_cases i; rfl
              have hx1 : (fun i : Fin 1 ↦ (z1 i).1) = fun _ ↦ b w :=
                funext fun i ↦ by fin_cases i; rfl
              rw [hz_eq, vlcConditionalPathPMF_snoc, ite_eq_left_iff.mpr fun h ↦ absurd he1 h]
              rw [show z1 = Fin.snoc (α := fun _ ↦ Bool × Bool × Bool) z0 (b w, s₀, y₀) from rfl,
                vlcConditionalPathPMF_snoc, ite_eq_left_iff.mpr fun h ↦ absurd he0 h,
                vlcConditionalPathPMF_zero, hz0, PMF.pure_apply_self, one_mul, hs0, hx0, hs1, hx1]
            rw [heval, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul]
          rw [hpath_eq]
          exact hpath w y₀ y₁
        · simp_rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcond)]
          exact Finset.sum_nonpos fun _ _ ↦ le_rfl
      · intro xpair _ hxpair
        rw [Fintype.sum_prod_type]
        refine Finset.sum_eq_zero fun ypair _ ↦ Finset.sum_eq_zero fun spair _ ↦ ?_
        have hzero : vlcConditionalPathPMF witnessQ witnessStateKernel witnessVLC w 2 le_rfl
            (e.symm (xpair, ypair, spair)) = 0 := by
          let z0 : Fin 0 → Bool × Bool × Bool := Fin.elim0
          let z1 : Fin 1 → Bool × Bool × Bool := Fin.snoc z0 (xpair.1, spair.1, ypair.1)
          have hz_eq : e.symm (xpair, ypair, spair) =
              Fin.snoc (α := fun _ ↦ Bool × Bool × Bool) z1 (xpair.2, spair.2, ypair.2) := by
            funext i; fin_cases i <;> rfl
          rw [hz_eq, vlcConditionalPathPMF_snoc]
          by_cases hx2 : xpair.2 = witnessVLC.encoder ⟨1, by omega⟩ w (fun i ↦ (z1 i).2.2)
          · have hx1 : xpair.1 ≠ witnessVLC.encoder ⟨0, by omega⟩ w (fun i ↦ (z0 i).2.2) := by
              intro h1
              apply hxpair
              exact Prod.ext h1 hx2
            rw [ite_eq_left_iff.mpr fun h ↦ absurd hx2 h]
            rw [show z1 = Fin.snoc (α := fun _ ↦ Bool × Bool × Bool) z0
                (xpair.1, spair.1, ypair.1) from rfl,
              vlcConditionalPathPMF_snoc, ite_eq_right_iff.mpr fun h ↦ absurd h hx1,
              zero_mul, zero_mul]
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx2]
        simp [hzero]
      · intro h; exact absurd (Finset.mem_univ (b w, b w)) h
    rw [VLC.errorProb_def, Fintype.sum_prod_type]
    have hsplit : ∀ w : Fin 2,
        (∑ z : Fin 2 → Bool × Bool × Bool,
          if witnessVLC.decode (fun i ↦ (z i).2.2) ≠ w then
            (vlcJointPMF witnessQ witnessStateKernel witnessVLC (w, z)).toReal
          else 0) =
        (1 / 2 : ℝ) * ∑ z : Fin 2 → Bool × Bool × Bool,
          if witnessVLC.decode (fun i ↦ (z i).2.2) ≠ w then
            (vlcConditionalPathPMF witnessQ witnessStateKernel witnessVLC w 2 le_rfl z).toReal
          else 0 := fun w ↦ by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      split_ifs with hne
      · rw [vlcJointPMF_apply, ENNReal.toReal_mul]; simp
      · simp
    simp_rw [hsplit, ← Finset.mul_sum]
    have h0_bound : (∑ y₀ : Bool, ∑ y₁ : Bool,
        if (if y₀ && y₁ then (1 : Fin 2) else 0) ≠ (0 : Fin 2) then
          c (b 0) y₀ * c (b 0) y₁
        else 0) = 1 / 16 := by
      simp [b, c]; norm_num
    have h1_bound : (∑ y₀ : Bool, ∑ y₁ : Bool,
        if (if y₀ && y₁ then (1 : Fin 2) else 0) ≠ (1 : Fin 2) then
          c (b 1) y₀ * c (b 1) y₁
        else 0) = 1 / 2 := by
      simp [b, c]; norm_num
    have htot := Fin.sum_univ_two (fun w : Fin 2 ↦ ∑ z : Fin 2 → Bool × Bool × Bool,
      if witnessVLC.decode (fun i ↦ (z i).2.2) ≠ w then
        (vlcConditionalPathPMF witnessQ witnessStateKernel witnessVLC w 2 le_rfl z).toReal
      else 0)
    linarith [hcond_err 0, hcond_err 1]

end NonVacuity

end Papers.arxiv_2202_09933

end
