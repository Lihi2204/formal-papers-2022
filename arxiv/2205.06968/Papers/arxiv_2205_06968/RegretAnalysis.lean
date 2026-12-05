module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenting Liu, Jinlong Lei, Peng Yi, Yiguang
   Hong, "No-regret learning for repeated non-cooperative games with lossy bandits",
   arXiv:2205.06968 (v1), https://arxiv.org/abs/2205.06968. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_06968.DriftInequality
public import Papers.arxiv_2205_06968.SequenceRates

import PaperLib.Probability.StochasticApproximation.MartingaleDifference
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Metrizable.Basic
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.Probability.Independence.CondExp

/-!
# Expected Regret Bound (Theorem 1) and No-Regret Corollary (Corollary 1)

Measurability and Bochner integrability of `cumRegret`, Theorem 1 (`theorem1_pseudoRegret_bound`
and `theorem1_expected_cumRegret_bound`) via `DriftInequality` and Hilbert-space martingale
difference `L²` orthogonality (`MartingaleDifference`), and Corollary 1 polynomial-schedule regret
bounds and no-regret guarantees under standard Lean axioms (`Papers/arxiv_2205_06968/README.md`).
-/

public section
namespace Papers.arxiv_2205_06968
open Filter MeasureTheory GameTheory Optimization
open ProbabilityTheory (Indep indep_of_indep_of_le_right)
open scoped Topology InnerProductSpace Asymptotics

/-! ### 1. Utility, Measurability, Telescoping, and Moment Helpers -/

section PureHelpers
private lemma abs_utility_diff_traj_le {N : ℕ} {d : Fin N → ℕ} {A : ActionSets d}
    {c : ∀ i, ActionSpace d i} {r L : Fin N → ℝ} {u : UtilityFn d}
    (hgame : IsConcaveLipschitzGame A c r L u) {a : ProfileSpace d} (ha : a ∈ piLpStrategySet A)
    {i : Fin N} {a' : ActionSpace d i} (ha' : a' ∈ A i) :
    |u i (Function.update a.ofLp i a') - u i a.ofLp| ≤ 2 * utilityBound A u i := by
  have hm : a.ofLp ∈ Set.pi Set.univ A := fun j _ ↦ (mem_piLpStrategySet_iff.mp ha) j
  have hu : Function.update a.ofLp i a' ∈ Set.pi Set.univ A := fun j _ ↦ by
    rcases eq_or_ne j i with rfl | hne <;> simp [*, hm j trivial]
  have hd : (1 : ℝ) ≤ (d i : ℝ) := by exact_mod_cast hgame.dim_pos i
  have hle {x} (hx : x ∈ Set.pi Set.univ A) : |u i x| ≤ utilityBound A u i :=
    (le_mul_of_one_le_left (abs_nonneg _) hd).trans (by
      rw [← Nat.abs_cast (d i), ← abs_mul]
      exact hgame.abs_dim_mul_utility_le_utilityBound i hx)
  exact (abs_sub _ _).trans (by linarith [hle hu, hle hm])

private lemma measurable_ciSup_real {Ω : Type*} [MeasurableSpace Ω] {g : ℕ → Ω → ℝ}
    (hg : ∀ n, Measurable (g n)) (hbdd : ∀ ω, BddAbove (Set.range fun n ↦ g n ω)) :
    Measurable (fun ω ↦ ⨆ n : ℕ, g n ω) :=
  measurable_of_Ioi fun c ↦ (show (fun ω ↦ ⨆ n : ℕ, g n ω) ⁻¹' Set.Ioi c =
    ⋃ n, (g n) ⁻¹' Set.Ioi c by ext ω; simp [lt_ciSup_iff (hbdd ω)]) ▸
    MeasurableSet.iUnion fun n ↦ (hg n) measurableSet_Ioi

private lemma continuousOn_finset_sum_real {α ι : Type*} [TopologicalSpace α] {s : Finset ι}
    {f : ι → α → ℝ} {t : Set α} (hf : ∀ k ∈ s, ContinuousOn (f k) t) :
    ContinuousOn (fun x ↦ ∑ k ∈ s, f k x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | @insert k s hk ih =>
    simp only [Finset.sum_insert hk]; exact (hf k (Finset.mem_insert_self k s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma measurable_pi_of_eval {Ω ι : Type*} {β : ι → Type*} [∀ j, MeasurableSpace (β j)]
    (m : MeasurableSpace Ω) {g : Ω → ∀ j, β j} (hg : ∀ j, Measurable[m] (fun ω ↦ g ω j)) :
    Measurable[m] g := by let _ : MeasurableSpace Ω := m; exact Measurable.of_eval hg

private lemma measurable_spsaGradEst_comp {Ω : Type*} {N : ℕ} {d : Fin N → ℕ} {A : ActionSets d}
    {c : ∀ i, ActionSpace d i} {r L : Fin N → ℝ} {u : UtilityFn d}
    (hgame : IsConcaveLipschitzGame A c r L u) {m : MeasurableSpace Ω} {δ : ℝ} (hδ0 : 0 < δ)
    (hδr : ∀ j, δ < r j) {a : Ω → ProfileSpace d} (ha : Measurable[m] a)
    (ha_mem : ∀ ω, a ω ∈ piLpStrategySet A) {lam : ∀ j, Ω → UnitSphere d j}
    (hlam : ∀ j, Measurable[m] (lam j)) (i : Fin N) :
    Measurable[m] (fun ω ↦ spsaGradEst c r u δ (a ω) (fun j ↦ lam j ω) i) := by
  have ha_c (j) := (PiLp.continuous_apply 2 (ActionSpace d) j).measurable.comp ha
  have happ_c : ∀ j, Measurable[m] (fun ω ↦ appliedAction c r δ (a ω) (fun j' ↦ lam j' ω) j) :=
    fun j ↦ by
      simp only [appliedAction_apply, perturbDir_apply]
      exact (ha_c j).add (((measurable_subtype_coe.comp (hlam j)).sub
        (((ha_c j).sub measurable_const).const_smul (r j)⁻¹)).const_smul δ)
  have hu_m := (hgame.continuousOn i).domRestrict.measurable.comp ((measurable_pi_of_eval m
    happ_c).subtype_mk (h := fun ω j _ ↦ (mem_piLpStrategySet_iff.mp
      (hgame.appliedAction_mem_piLpStrategySet (ha_mem ω) hδ0 hδr _)) j))
  simp only [spsaGradEst_def]
  exact (hu_m.const_mul ((d i : ℝ) / δ)).smul (measurable_subtype_coe.comp (hlam i))

private lemma delta_lt_radius_of_antitone {N : ℕ} {r : Fin N → ℝ} {δ_seq : ℕ → ℝ}
    (hδ_anti : AntitoneOn δ_seq (Set.Ici 1)) (hδr : ∀ j, δ_seq 1 < r j) {s : ℕ} (hs : 1 ≤ s)
    (j : Fin N) : δ_seq s < r j :=
  lt_of_le_of_lt (hδ_anti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hs) hs) (hδr j)

private lemma sum_Icc_telescoping_playerSqDist {N : ℕ} {d : Fin N → ℕ} {A : ActionSets d}
    {p : Fin N → ℝ} {γ_base : ℕ → ℝ} {w : ℝ} {i : Fin N} {K : ℕ} (hK : 1 ≤ K) (hp : 0 < p i)
    (hγ_pos : ∀ k ≥ 1, 0 < γ_base k) (hγ_anti : AntitoneOn γ_base (Set.Ici 1)) (D : ℕ → ℝ)
    (hD_nn : 0 ≤ D (K + 1))
    (hD_le : ∀ k ∈ Finset.Icc 1 K, D k ≤ (1 / 2 : ℝ) * (actionDiam A i) ^ 2) :
    ∑ k ∈ Finset.Icc 1 K, ((p i) ^ (w - 1) / γ_base k) * (D k - D (k + 1)) ≤
      (p i) ^ (w - 1) * (actionDiam A i) ^ 2 / (2 * γ_base K) := by
  let c : ℕ → ℝ := fun k ↦ (p i) ^ (w - 1) / γ_base k
  have hpw := Real.rpow_pos_of_pos hp (w - 1)
  have hind : ∀ m, 1 ≤ m → m ≤ K → ∑ k ∈ Finset.Icc 1 m, c k * (D k - D (k + 1)) ≤
      c m * ((1 / 2 : ℝ) * (actionDiam A i) ^ 2 - D (m + 1)) := fun m hm1 hmK ↦ by
    induction m, hm1 using Nat.le_induction with
    | base => simpa using mul_le_mul_of_nonneg_left (sub_le_sub_right
        (hD_le 1 (Finset.mem_Icc.mpr ⟨le_rfl, hK⟩)) _) (div_pos hpw (hγ_pos 1 le_rfl)).le
    | succ m hm ih =>
      rw [Finset.sum_Icc_succ_top (by omega)]
      have hc := div_le_div_of_nonneg_left hpw.le (hγ_pos _ (by omega))
        (hγ_anti (Set.mem_Ici.mpr hm) (Set.mem_Ici.mpr (by omega)) (Nat.le_succ m))
      have := mul_le_mul_of_nonneg_right hc
        (sub_nonneg.mpr (hD_le (m + 1) (Finset.mem_Icc.mpr ⟨by omega, hmK⟩)))
      linarith [ih (Nat.le_of_succ_le hmK)]
  have := mul_nonneg (div_pos hpw (hγ_pos K hK)).le hD_nn
  exact (hind K hK le_rfl).trans ((by linarith : c K * ((1 / 2 : ℝ) * (actionDiam A i) ^ 2 -
    D (K + 1)) ≤ c K * ((1 / 2 : ℝ) * (actionDiam A i) ^ 2)).trans_eq (by dsimp [c]; ring))

private lemma sum_Icc_succ_eq_sum_range {E : Type*} [AddCommMonoid E] (f : ℕ → E) (K : ℕ) :
    ∑ k ∈ Finset.Icc 1 K, f k = ∑ n ∈ Finset.range K, f (n + 1) := by
  induction K with | zero => simp | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ, ih]

private lemma sq_integral_norm_le_integral_norm_sq {Ω E : Type*} [MeasurableSpace Ω]
    {ℙ : Measure Ω} [IsProbabilityMeasure ℙ] [NormedAddCommGroup E] {S : Ω → E}
    (hS : MemLp S 2 ℙ) : (∫ ω, ‖S ω‖ ∂ℙ) ^ 2 ≤ ∫ ω, ‖S ω‖ ^ 2 ∂ℙ := by
  let m : ℝ := ∫ ω, ‖S ω‖ ∂ℙ
  have h1 := (hS.integrable one_le_two).norm; have h2 := hS.integrable_norm_pow two_ne_zero
  have h12 : Integrable (fun ω ↦ ‖S ω‖ ^ 2 - 2 * m * ‖S ω‖) ℙ := h2.sub (h1.const_mul (2 * m))
  have h0 : 0 ≤ ∫ ω, (‖S ω‖ - m) ^ 2 ∂ℙ := integral_nonneg fun _ ↦ sq_nonneg _
  rw [show (fun ω ↦ (‖S ω‖ - m) ^ 2) = fun ω ↦ (‖S ω‖ ^ 2 - 2 * m * ‖S ω‖) + m ^ 2 from
    funext fun _ ↦ by ring, integral_add h12 (integrable_const _), integral_sub h2
    (h1.const_mul _), integral_const_mul, integral_const, probReal_univ, one_smul] at h0
  change 0 ≤ ∫ ω, ‖S ω‖ ^ 2 ∂ℙ - 2 * m * m + m ^ 2 at h0; linarith

private lemma sSup_const_zero {α : Type*} {s : Set α} (hs : s.Nonempty) :
    sSup ((fun _ : α ↦ (0 : ℝ)) '' s) = 0 := by rw [hs.image_const, csSup_singleton]

private lemma sqrt_sum_Icc_delta_inv_sq_le {c δ₁ : ℝ} (hc0 : 0 < c) (hδ₁ : 0 < δ₁)
    {δ_seq : ℕ → ℝ} (hδ : ∀ k, δ_seq k = δ₁ * (k : ℝ) ^ (-c)) {K : ℕ} (hK : 1 ≤ K) :
    Real.sqrt (∑ k ∈ Finset.Icc 1 K, (δ_seq k) ^ (-2 : ℝ)) ≤
      (1 / δ₁) * (K : ℝ) ^ (1 / 2 + c) := by
  have hK_pos : 0 < (K : ℝ) := by positivity
  have hsum : ∑ k ∈ Finset.Icc 1 K, (δ_seq k) ^ (-2 : ℝ) ≤
      (1 / δ₁) ^ 2 * ((K : ℝ) ^ (1 / 2 + c)) ^ 2 := by
    refine (Finset.sum_le_sum (g := fun _ ↦ (1 / δ₁ ^ 2) * (K : ℝ) ^ (2 * c))
      fun k hk ↦ ?_).trans_eq ?_
    · have hk_pos : 0 < (k : ℝ) := by have := (Finset.mem_Icc.mp hk).1; positivity
      rw [hδ k, Real.mul_rpow hδ₁.le (Real.rpow_nonneg hk_pos.le (-c)), ← Real.rpow_mul hk_pos.le,
        show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hδ₁.le, Real.rpow_natCast,
        one_div, show -c * -((2 : ℕ) : ℝ) = 2 * c by ring]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hk_pos.le
        (Nat.cast_le.mpr (Finset.mem_Icc.mp hk).2) (by positivity)) (by positivity)
    · rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
        show (1 / δ₁ ^ 2) = (1 / δ₁) ^ 2 by ring, ← Real.rpow_natCast ((K : ℝ) ^ (1 / 2 + c)) 2,
        ← Real.rpow_mul hK_pos.le, show (1 / 2 + c) * (2 : ℕ) = 1 + 2 * c by norm_num; ring,
        Real.rpow_add hK_pos, Real.rpow_one]; ring
  exact (Real.sqrt_le_sqrt hsum).trans_eq (by rw [Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (one_div_nonneg.mpr hδ₁.le), Real.sqrt_sq (Real.rpow_nonneg hK_pos.le _)])
end PureHelpers

/-! ### 2. Measurability and Bochner Integrability of `cumRegret` -/

section CumRegretAndTheorem1
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {ℙ : Measure Ω} {N : ℕ} {d : Fin N → ℕ}
  {A : ActionSets d} {c : ∀ i, ActionSpace d i} {r L p : Fin N → ℝ} {u : UtilityFn d}
  {γ_seq : Fin N → ℕ → Ω → ℝ} {δ_seq : ℕ → ℝ} {a₁ : Ω → ProfileSpace d}
  {lam_seq : ∀ i, ℕ → Ω → UnitSphere d i} {I_seq : Fin N → ℕ → Ω → ℝ}

private lemma abs_I_seq_le_one (hnoise : IsLossyBanditNoise ℙ A p a₁ lam_seq I_seq) (i : Fin N)
    {k : ℕ} (hk : 1 ≤ k) (ω : Ω) : |I_seq i k ω| ≤ 1 := by
  rcases hnoise.I_eq_zero_or_one i hk ω with h | h <;> simp [h]

private lemma integrable_I_seq (hnoise : IsLossyBanditNoise ℙ A p a₁ lam_seq I_seq) (i : Fin N)
    {k : ℕ} (hk : 1 ≤ k) : Integrable (I_seq i k) ℙ :=
  have := hnoise.isProbabilityMeasure
  Integrable.of_bound (hnoise.measurable_I i hk).aestronglyMeasurable 1
    (.of_forall (abs_I_seq_le_one hnoise i hk))

private lemma measurable_utility_diff_traj (hgame : IsConcaveLipschitzGame A c r L u)
    (hnoise : IsLossyBanditNoise ℙ A p a₁ lam_seq I_seq)
    (hadapt : IsChannelAdaptedStep a₁ lam_seq I_seq ℙ γ_seq) {k : ℕ}
    (hk0 : ∀ s, 1 ≤ s → s < k → 0 < δ_seq s) (hkr : ∀ s, 1 ≤ s → s < k → ∀ j, δ_seq s < r j)
    (i : Fin N) (a' : ActionSpace d i) (ha' : a' ∈ A i) :
    Measurable (fun ω ↦ u i (Function.update
      (WithLp.ofLp (ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq k ω)) i a') -
      u i (WithLp.ofLp (ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq k ω))) := by
  let traj := ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq k
  have htraj_m : Measurable traj := (stronglyMeasurable_ogdLbTrajectory hgame hnoise hadapt hk0
    hkr).measurable.mono ((ogdLbFiltration a₁ lam_seq I_seq).le k) le_rfl
  have hmem : ∀ ω, (traj ω).ofLp ∈ Set.pi Set.univ A := fun ω j _ ↦ (mem_piLpStrategySet_iff.mp
    (ogdLbTrajectory_mem_piLpStrategySet hgame γ_seq δ_seq hnoise.a₁_mem lam_seq I_seq k ω)) j
  have hupd_mem : ∀ ω, Function.update (traj ω).ofLp i a' ∈ Set.pi Set.univ A := fun ω j _ ↦ by
    rcases eq_or_ne j i with rfl | hne <;> simp [*, hmem ω j trivial]
  have hupd_m : Measurable (fun ω ↦ Function.update (traj ω).ofLp i a') :=
    measurable_pi_iff.mpr fun j ↦ by
      rcases eq_or_ne j i with rfl | hne
      · simp
      · rw [show (fun ω ↦ Function.update (WithLp.ofLp (traj ω)) i a' j) = fun ω ↦ traj ω j from
          funext fun ω ↦ Function.update_of_ne hne _ _]
        exact (PiLp.continuous_apply 2 (ActionSpace d) j).measurable.comp htraj_m
  have hm := (hgame.continuousOn i).domRestrict.measurable
  exact (hm.comp (hupd_m.subtype_mk (h := hupd_mem))).sub (hm.comp ((measurable_pi_iff.mpr fun j ↦
    (PiLp.continuous_apply 2 (ActionSpace d) j).measurable.comp htraj_m).subtype_mk (h := hmem)))

/-- Under the standing concave-Lipschitz game, lossy-bandit noise, and channel-adapted step
hypotheses (with `0 < δ_seq s < r j` on stages `1 ≤ s < K`), the cumulative regret
`ω ↦ cumRegret A u (fun k ↦ ogdLbTrajectory ... k ω) i K` is Bochner integrable. -/
theorem integrable_cumRegret (hgame : IsConcaveLipschitzGame A c r L u)
    (hnoise : IsLossyBanditNoise ℙ A p a₁ lam_seq I_seq)
    (hadapt : IsChannelAdaptedStep a₁ lam_seq I_seq ℙ γ_seq) (i : Fin N) (K : ℕ)
    (hδ0 : ∀ s, 1 ≤ s → s < K → 0 < δ_seq s) (hδr : ∀ s, 1 ≤ s → s < K → ∀ j, δ_seq s < r j) :
    Integrable (fun ω ↦ cumRegret A u
      (fun k ↦ ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq k ω) i K) ℙ := by
  have := hnoise.isProbabilityMeasure
  let traj := ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq
  obtain ⟨T, hTA, hT_count, hAT⟩ := (hgame.isCompact i).exists_countable_dense_subset
  have hT_ne : T.Nonempty := Set.nonempty_iff_ne_empty.mpr fun h ↦ by
    obtain ⟨a₀, ha₀⟩ := hgame.nonempty i; simpa [h] using hAT ha₀
  let _ := hT_count.to_subtype; let _ := hT_ne.to_subtype
  obtain ⟨f, hf⟩ := exists_surjective_nat T; let t : ℕ → ActionSpace d i := fun n ↦ (f n).1
  have htA (n) : t n ∈ A i := hTA (f n).2
  let F : Ω → ActionSpace d i → ℝ := fun ω a' ↦ ∑ k ∈ Finset.Icc 1 K,
    (u i (Function.update (traj k ω).ofLp i a') - u i (traj k ω).ofLp)
  have hF_cont (ω) : ContinuousOn (F ω) (A i) := continuousOn_finset_sum_real fun k _ ↦
    ContinuousOn.sub ((hgame.continuousOn i).comp (continuous_pi fun j ↦ by
      rcases eq_or_ne j i with rfl | hne
      · simpa only [Function.update_self] using continuous_id'
      · simpa only [Function.update_of_ne hne] using continuous_const).continuousOn
      fun a' ha' j _ ↦ by
        rcases eq_or_ne j i with rfl | hne
        · simpa using ha'
        · simpa [hne] using (mem_piLpStrategySet_iff.mp (ogdLbTrajectory_mem_piLpStrategySet hgame
            γ_seq δ_seq hnoise.a₁_mem lam_seq I_seq k ω)) j) continuousOn_const
  have hsup_eq (ω) : cumRegret A u (fun k ↦ traj k ω) i K = ⨆ n : ℕ, F ω (t n) := by
    rw [cumRegret_apply]; obtain ⟨a₀, ha₀⟩ := hgame.nonempty i
    have hbdd_A := ((hgame.isCompact i).image_of_continuousOn (hF_cont ω)).bddAbove
    have hbdd_t : BddAbove (Set.range fun n ↦ F ω (t n)) :=
      hbdd_A.mono (by rintro _ ⟨n, rfl⟩; exact ⟨t n, htA n, rfl⟩)
    refine le_antisymm (csSup_le ⟨F ω a₀, a₀, ha₀, rfl⟩ ?_)
      (ciSup_le fun n ↦ le_csSup hbdd_A ⟨t n, htA n, rfl⟩)
    rintro _ ⟨a', ha', rfl⟩; obtain ⟨s, hs_m, hs_l⟩ := mem_closure_iff_seq_limit.mp (hAT ha')
    refine le_of_tendsto ((hF_cont ω a' ha').tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hs_l
        (.of_forall fun m ↦ hTA (hs_m m)))) (.of_forall fun m ↦ ?_)
    obtain ⟨n, hn⟩ := hf ⟨s m, hs_m m⟩; dsimp only [Function.comp_def]
    rw [← show t n = s m from congrArg Subtype.val hn]; exact le_ciSup hbdd_t n
  let B : ℝ := (K : ℝ) * (2 * utilityBound A u i)
  have hB_F (ω) : ∀ a' ∈ A i, |F ω a'| ≤ B := fun a' ha' ↦
    (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun k _ ↦
      abs_utility_diff_traj_le hgame (ogdLbTrajectory_mem_piLpStrategySet hgame γ_seq δ_seq
        hnoise.a₁_mem lam_seq I_seq k ω) ha').trans_eq (by simp [B, Nat.card_Icc])
  have hmeas_sup : Measurable (fun ω ↦ ⨆ n : ℕ, F ω (t n)) := measurable_ciSup_real
    (fun n ↦ Finset.measurable_sum _ fun k hk ↦ measurable_utility_diff_traj hgame hnoise hadapt
      (fun s hs hsk ↦ hδ0 s hs (lt_of_lt_of_le hsk (Finset.mem_Icc.mp hk).2))
      (fun s hs hsk ↦ hδr s hs (lt_of_lt_of_le hsk (Finset.mem_Icc.mp hk).2)) i (t n) (htA n))
    fun ω ↦ ⟨B, Set.forall_mem_range.mpr fun n ↦ (le_abs_self _).trans (hB_F ω (t n) (htA n))⟩
  refine Integrable.of_bound ((show (fun ω ↦ cumRegret A u (fun k ↦ traj k ω) i K) =
      fun ω ↦ ⨆ n : ℕ, F ω (t n) from funext hsup_eq) ▸ hmeas_sup.aestronglyMeasurable)
    B (.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_le, cumRegret_apply]; obtain ⟨a₀, ha₀⟩ := hgame.nonempty i
  have hbdd_A := ((hgame.isCompact i).image_of_continuousOn (hF_cont ω)).bddAbove
  exact ⟨(neg_le_of_abs_le (hB_F ω a₀ ha₀)).trans (le_csSup hbdd_A ⟨a₀, ha₀, rfl⟩),
    csSup_le ⟨F ω a₀, a₀, ha₀, rfl⟩ fun _ ⟨a', ha', h⟩ ↦
      h ▸ (le_abs_self _).trans (hB_F ω a' ha')⟩

/-! ### 3. Expected Regret Bounds (Theorem 1) -/

private noncomputable def stageEta (A : ActionSets d) (c : ∀ i, ActionSpace d i)
    (r p : Fin N → ℝ) (u : UtilityFn d) (γ_seq : Fin N → ℕ → Ω → ℝ) (δ_seq : ℕ → ℝ)
    (a₁ : Ω → ProfileSpace d) (lam_seq : ∀ i, ℕ → Ω → UnitSphere d i)
    (I_seq : Fin N → ℕ → Ω → ℝ) (ℙ : Measure Ω) (i : Fin N) (k : ℕ) (ω : Ω) :
    ActionSpace d i :=
  (I_seq i k ω / p i) • spsaGradEst c r u (δ_seq k) (ogdLbTrajectory A c r u γ_seq δ_seq a₁
    lam_seq I_seq k ω) (lam_seq · k ω) i - ℙ[fun ω' ↦ spsaGradEst c r u (δ_seq k)
    (ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq k ω') (lam_seq · k ω') i |
    ogdLbFiltration a₁ lam_seq I_seq k] ω

private lemma stageEta_eq (A : ActionSets d) (c : ∀ i, ActionSpace d i)
    (r p : Fin N → ℝ) (u : UtilityFn d) (γ_seq : Fin N → ℕ → Ω → ℝ) (δ_seq : ℕ → ℝ)
    (a₁ : Ω → ProfileSpace d) (lam_seq : ∀ i, ℕ → Ω → UnitSphere d i)
    (I_seq : Fin N → ℕ → Ω → ℝ) (ℙ : Measure Ω) (i : Fin N) (k : ℕ) :
    stageEta A c r p u γ_seq δ_seq a₁ lam_seq I_seq ℙ i k = (fun ω ↦ (I_seq i k ω / p i) •
      spsaGradEst c r u (δ_seq k) (ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq k ω)
        (lam_seq · k ω) i) - ℙ[fun ω' ↦ spsaGradEst c r u (δ_seq k)
      (ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq k ω') (lam_seq · k ω') i |
      ogdLbFiltration a₁ lam_seq I_seq k] := rfl

private noncomputable def stageEtaMd (A : ActionSets d) (c : ∀ i, ActionSpace d i)
    (r p : Fin N → ℝ) (u : UtilityFn d) (γ_seq : Fin N → ℕ → Ω → ℝ) (δ_seq : ℕ → ℝ)
    (a₁ : Ω → ProfileSpace d) (lam_seq : ∀ i, ℕ → Ω → UnitSphere d i)
    (I_seq : Fin N → ℕ → Ω → ℝ) (ℙ : Measure Ω) (K : ℕ) (i : Fin N) (n : ℕ) :
    Ω → ActionSpace d i :=
  if n < K then stageEta A c r p u γ_seq δ_seq a₁ lam_seq I_seq ℙ i (n + 1) else 0

private lemma deterministic_isChannelAdapted {γ_base : ℕ → ℝ} {w : ℝ}
    (hnoise : IsLossyBanditNoise ℙ A p a₁ lam_seq I_seq)
    (hstep : ∀ i k ω, γ_seq i k ω = γ_base k * (p i) ^ (-w)) :
    IsChannelAdaptedStep a₁ lam_seq I_seq ℙ γ_seq :=
  have := hnoise.isProbabilityMeasure
  (show (fun j k _ ↦ γ_base k * (p j) ^ (-w)) = γ_seq from funext fun j ↦ funext fun k ↦
    funext fun ω ↦ (hstep j k ω).symm) ▸
    isChannelAdaptedStep_of_deterministic a₁ lam_seq I_seq ℙ (fun j k ↦ γ_base k * (p j) ^ (-w))

private lemma integrable_utility_diff_traj (hgame : IsConcaveLipschitzGame A c r L u)
    (hnoise : IsLossyBanditNoise ℙ A p a₁ lam_seq I_seq)
    (hadapt : IsChannelAdaptedStep a₁ lam_seq I_seq ℙ γ_seq) {k : ℕ}
    (hk0 : ∀ s, 1 ≤ s → s < k → 0 < δ_seq s) (hkr : ∀ s, 1 ≤ s → s < k → ∀ j, δ_seq s < r j)
    (i : Fin N) (a' : ActionSpace d i) (ha' : a' ∈ A i) :
    Integrable (fun ω ↦ u i (Function.update
      (WithLp.ofLp (ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq k ω)) i a') -
      u i (WithLp.ofLp (ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq k ω))) ℙ :=
  have := hnoise.isProbabilityMeasure
  Integrable.of_bound (measurable_utility_diff_traj hgame hnoise hadapt hk0 hkr i a'
    ha').aestronglyMeasurable (2 * utilityBound A u i) (.of_forall fun ω ↦
      (Real.norm_eq_abs _).trans_le (abs_utility_diff_traj_le hgame
        (ogdLbTrajectory_mem_piLpStrategySet hgame γ_seq δ_seq hnoise.a₁_mem lam_seq I_seq k ω)
        ha'))

section StageEtaL2
variable (hgame : IsConcaveLipschitzGame A c r L u)
  (hnoise : IsLossyBanditNoise ℙ A p a₁ lam_seq I_seq)
  (hadapt : IsChannelAdaptedStep a₁ lam_seq I_seq ℙ γ_seq) {k : ℕ} (hk : 1 ≤ k)
  (hδ0 : ∀ s, 1 ≤ s → s ≤ k → 0 < δ_seq s) (hδr : ∀ s, 1 ≤ s → s ≤ k → ∀ j, δ_seq s < r j)
  (i : Fin N)
include hgame hnoise hadapt hk hδ0 hδr i

private lemma memLp_weighted_spsaGradEst :
    MemLp (fun ω ↦ (I_seq i k ω / p i) • spsaGradEst c r u (δ_seq k)
      (ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq k ω) (lam_seq · k ω) i) 2 ℙ := by
  have := hnoise.isProbabilityMeasure; refine MemLp.of_bound
    (((hnoise.measurable_I i hk).div_const (p i)).smul (stronglyMeasurable_spsaGradEst hgame
      hnoise hadapt hk hδ0 hδr i).measurable |>.aestronglyMeasurable)
    ((1 / p i) * (utilityBound A u i / δ_seq k)) (.of_forall fun ω ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (hnoise.p_pos i)]
  exact mul_le_mul (div_le_div_of_nonneg_right (abs_I_seq_le_one hnoise i hk ω)
    (hnoise.p_pos i).le) (norm_spsaGradEst_le hgame (hδ0 k hk le_rfl) (hδr k hk le_rfl)
      (ogdLbTrajectory_mem_piLpStrategySet hgame γ_seq δ_seq hnoise.a₁_mem lam_seq I_seq k ω) _ i)
    (norm_nonneg _) (one_div_nonneg.mpr (hnoise.p_pos i).le)

private lemma condExp_weighted_spsaGradEst_ae_eq :
    ℙ[fun ω ↦ (I_seq i k ω / p i) • spsaGradEst c r u (δ_seq k)
        (ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq k ω) (lam_seq · k ω) i |
      ogdLbFiltration a₁ lam_seq I_seq k] =ᵐ[ℙ]
    ℙ[fun ω ↦ spsaGradEst c r u (δ_seq k)
        (ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq k ω) (lam_seq · k ω) i |
      ogdLbFiltration a₁ lam_seq I_seq k] := by
  have := hnoise.isProbabilityMeasure; let ℱ := ogdLbFiltration a₁ lam_seq I_seq
  let ghat : Ω → ActionSpace d i := fun ω ↦ spsaGradEst c r u (δ_seq k)
    (ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq k ω) (lam_seq · k ω) i
  have hmI_le : ℱ k ⊔ MeasurableSpace.comap (I_seq i k) inferInstance ≤ mΩ :=
    sup_le (ℱ.le k) (hnoise.measurable_I i hk).comap_le
  have hghat_int := integrable_spsaGradEst hgame hnoise hadapt hk hδ0 hδr i
  have hI_int := (integrable_I_seq hnoise i hk).div_const (p i)
  have hI_sm : StronglyMeasurable[ℱ k ⊔ MeasurableSpace.comap (I_seq i k) inferInstance]
      (fun ω ↦ I_seq i k ω / p i) := (((comap_measurable (I_seq i k)).mono (le_sup_right
    (a := ℱ k) (b := MeasurableSpace.comap (I_seq i k) inferInstance)) le_rfl).div_const
    (p i)).stronglyMeasurable
  have hind : Indep (MeasurableSpace.comap (fun ω j ↦ lam_seq j k ω) inferInstance)
      (ℱ k ⊔ MeasurableSpace.comap (I_seq i k) inferInstance) ℙ :=
    indep_of_indep_of_le_right (hnoise.indep_lam_filtration_sup_I hk) (sup_le_sup_left
      ((measurable_pi_apply i).comp (comap_measurable (fun ω j ↦ I_seq j k ω))).comap_le (ℱ k))
  have hlam_sm : StronglyMeasurable[ℱ k ⊔
      MeasurableSpace.comap (fun ω j ↦ lam_seq j k ω) inferInstance] ghat :=
    (measurable_spsaGradEst_comp hgame (hδ0 k hk le_rfl) (hδr k hk le_rfl)
      ((stronglyMeasurable_ogdLbTrajectory hgame hnoise hadapt (fun s hs h ↦ hδ0 s hs h.le)
        (fun s hs h ↦ hδr s hs h.le)).measurable.mono (le_sup_left (a := ℱ k)
          (b := MeasurableSpace.comap (fun ω j ↦ lam_seq j k ω) inferInstance)) le_rfl)
      (ogdLbTrajectory_mem_piLpStrategySet hgame γ_seq δ_seq hnoise.a₁_mem lam_seq I_seq k)
      (fun j ↦ ((measurable_pi_apply j).comp (comap_measurable (fun ω j' ↦ lam_seq j' k ω))).mono
        (le_sup_right (a := ℱ k) (b := MeasurableSpace.comap (fun ω j' ↦ lam_seq j' k ω)
          inferInstance)) le_rfl) i).stronglyMeasurable
  have h_mI_eq : ℙ[fun ω ↦ (I_seq i k ω / p i) • ghat ω |
      ℱ k ⊔ MeasurableSpace.comap (I_seq i k) inferInstance] =ᵐ[ℙ]
      fun ω ↦ (I_seq i k ω / p i) • ℙ[ghat | ℱ k] ω := by
    filter_upwards [condExp_smul_of_aestronglyMeasurable_left (m := ℱ k ⊔
        MeasurableSpace.comap (I_seq i k) inferInstance) hI_sm.aestronglyMeasurable
        ((memLp_weighted_spsaGradEst hgame hnoise hadapt hk hδ0 hδr i).integrable one_le_two)
        hghat_int, hind.symm.condExp_eq_of_le_of_stronglyMeasurable_sup (le_sup_left (a := ℱ k))
        hmI_le ((measurable_pi_iff.mpr fun j ↦ hnoise.measurable_lam j hk).comap_le) hlam_sm
        hghat_int] with ω hp hm
    change (ℙ[fun ω' ↦ (I_seq i k ω' / p i) • ghat ω' | _]) ω = _ at hp; rw [hp, Pi.smul_apply', hm]
  have h_prod_int : Integrable (fun ω ↦ (I_seq i k ω / p i) • ℙ[ghat | ℱ k] ω) ℙ :=
    Integrable.mono' ((integrable_condExp (μ := ℙ) (m := ℱ k) (f := ghat)).norm.const_mul
      (1 / p i)) ((hI_sm.aestronglyMeasurable.mono hmI_le).smul (stronglyMeasurable_condExp.mono
        (ℱ.le k)).aestronglyMeasurable) (.of_forall fun ω ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (hnoise.p_pos i)]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (abs_I_seq_le_one hnoise i hk ω) (hnoise.p_pos i).le) (norm_nonneg _))
  have h_ce_I : ℙ[fun ω ↦ I_seq i k ω / p i | ℱ k] =ᵐ[ℙ] fun _ ↦ (1 : ℝ) := by
    rw [show (fun ω ↦ I_seq i k ω / p i) = (p i)⁻¹ • I_seq i k from
      funext fun ω ↦ by rw [Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]]
    filter_upwards [condExp_smul (p i)⁻¹ (I_seq i k) (ℱ k), condExp_I_seq_ae_eq hnoise i hk] with
      ω hsm hI; rw [hsm, Pi.smul_apply, smul_eq_mul, hI, inv_mul_cancel₀ (hnoise.p_pos i).ne']
  let lsm := ContinuousLinearMap.lsmul ℝ ℝ (E := ActionSpace d i)
  filter_upwards [condExp_condExp_of_le (μ := ℙ) (f := fun ω ↦ (I_seq i k ω / p i) • ghat ω)
      (le_sup_left (a := ℱ k) (b := MeasurableSpace.comap (I_seq i k) inferInstance)) hmI_le,
    condExp_congr_ae h_mI_eq, condExp_bilin_of_stronglyMeasurable_right (B := lsm) (μ := ℙ)
      (m := ℱ k) (stronglyMeasurable_condExp (μ := ℙ) (f := ghat)) h_prod_int hI_int, h_ce_I]
    with ω ht hc hp h1; rw [← ht, hc]
  change ℙ[fun ω' ↦ lsm (I_seq i k ω' / p i) (ℙ[ghat | ℱ k] ω') | ℱ k] ω = _
  rw [hp]; dsimp [lsm]; rw [h1, one_smul]

private lemma integral_norm_eta_sq_le :
    ∫ ω, ‖stageEta A c r p u γ_seq δ_seq a₁ lam_seq I_seq ℙ i k ω‖ ^ 2 ∂ℙ ≤
      (utilityBound A u i) ^ 2 / (p i * (δ_seq k) ^ 2) := by
  have := hnoise.isProbabilityMeasure; let ℱ := ogdLbFiltration a₁ lam_seq I_seq
  let ghat : Ω → ActionSpace d i := fun ω ↦ spsaGradEst c r u (δ_seq k)
    (ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq k ω) (lam_seq · k ω) i
  let Y : Ω → ActionSpace d i := fun ω ↦ (I_seq i k ω / p i) • ghat ω; let E := ℙ[ghat | ℱ k]
  have hY_L2 := memLp_weighted_spsaGradEst hgame hnoise hadapt hk hδ0 hδr i
  have hE_L2 := (memLp_spsaGradEst hgame hnoise hadapt hk hδ0 hδr i).condExp (m := ℱ k) one_le_two
  have hY_sq := hY_L2.integrable_norm_pow two_ne_zero
  have hE_sq := hE_L2.integrable_norm_pow two_ne_zero
  have hYE_in := hY_L2.integrable_inner (𝕜 := ℝ) hE_L2
  have hsub : Integrable (fun ω ↦ ‖Y ω‖ ^ 2 - 2 * ⟪Y ω, E ω⟫_ℝ) ℙ := hY_sq.sub (hYE_in.const_mul 2)
  have hcross : ∫ ω, ⟪Y ω, E ω⟫_ℝ ∂ℙ = ∫ ω, ‖E ω‖ ^ 2 ∂ℙ := by
    rw [← integral_condExp (ℱ.le k)]; refine integral_congr_ae ?_
    filter_upwards [condExp_bilin_of_stronglyMeasurable_right (B := innerSL ℝ) (μ := ℙ)
      (m := ℱ k) stronglyMeasurable_condExp hYE_in (hY_L2.integrable one_le_two),
      condExp_weighted_spsaGradEst_ae_eq hgame hnoise hadapt hk hδ0 hδr i] with ω hp hce
    change ℙ[fun ω' ↦ ⟪Y ω', E ω'⟫_ℝ | ℱ k] ω = _ at hp
    rw [hp]; exact (congrArg (⟪·, E ω⟫_ℝ) hce).trans (real_inner_self_eq_norm_sq _)
  have h_le_Y : ∫ ω, ‖stageEta A c r p u γ_seq δ_seq a₁ lam_seq I_seq ℙ i k ω‖ ^ 2 ∂ℙ ≤
      ∫ ω, ‖Y ω‖ ^ 2 ∂ℙ := by
    simp_rw [stageEta, norm_sub_sq_real]; rw [integral_add hsub hE_sq,
      integral_sub hY_sq (hYE_in.const_mul 2), integral_const_mul, hcross]
    linarith [integral_nonneg (μ := ℙ) fun ω ↦ sq_nonneg ‖E ω‖]
  let C : ℝ := ((utilityBound A u i) ^ 2 / (δ_seq k) ^ 2) / (p i) ^ 2
  refine h_le_Y.trans ((integral_mono_ae hY_sq ((integrable_I_seq hnoise i hk).const_mul C)
    (.of_forall fun ω ↦ ?_)).trans_eq (by
      rw [integral_const_mul, hnoise.integral_I i hk]; dsimp [C]
      field_simp [(hnoise.p_pos i).ne']))
  dsimp only [Y]; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, div_pow]
  have hI2 : (I_seq i k ω) ^ 2 = I_seq i k ω := by
    rcases hnoise.I_eq_zero_or_one i hk ω with h | h <;> simp [h]
  have hInn : 0 ≤ I_seq i k ω := by rcases hnoise.I_eq_zero_or_one i hk ω with h | h <;> linarith
  rw [hI2]; exact (mul_le_mul_of_nonneg_left (norm_spsaGradEst_sq_le hgame (hδ0 k hk le_rfl)
    (hδr k hk le_rfl) (ogdLbTrajectory_mem_piLpStrategySet hgame γ_seq δ_seq hnoise.a₁_mem
      lam_seq I_seq k ω) (lam_seq · k ω) i) (div_nonneg hInn (sq_nonneg _))).trans_eq (by ring)
end StageEtaL2

omit mΩ in
private lemma playerSqDist_step_bound_exact (hgame : IsConcaveLipschitzGame A c r L u)
    (ha₁ : ∀ ω, a₁ ω ∈ piLpStrategySet A) {γ_base : ℕ → ℝ} {w : ℝ}
    (hstep : ∀ i k ω, γ_seq i k ω = γ_base k * (p i) ^ (-w)) {k : ℕ} (hk : 1 ≤ k)
    (hγ_pos : 0 < γ_base k) (hδ0 : 0 < δ_seq k) (hδr : ∀ j, δ_seq k < r j) {i : Fin N}
    (hp : 0 < p i) (ω : Ω) (hind : I_seq i k ω = 0 ∨ I_seq i k ω = 1)
    {a' : ProfileSpace d} (ha' : a' ∈ piLpStrategySet A) :
    ⟪(I_seq i k ω / p i) • spsaGradEst c r u (δ_seq k)
          (ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq k ω) (lam_seq · k ω) i,
        a' i - ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq k ω i⟫_ℝ ≤
      ((p i) ^ (w - 1) / γ_base k) *
        (playerSqDist (ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq k ω) a' i -
          playerSqDist (ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq (k + 1) ω) a' i) +
        ((p i) ^ (w - 1) / (2 * γ_base k)) *
          ((utilityBound A u i) ^ 2 / (δ_seq k) ^ 2) * (γ_seq i k ω) ^ 2 := by
  let traj := ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq
  let ghat := spsaGradEst c r u (δ_seq k) (traj k ω) (lam_seq · k ω) i
  rcases hind with hi | hi
  · rw [playerSqDist_apply, playerSqDist_apply, ogdLbTrajectory_succ_of_pos A c r u γ_seq δ_seq a₁
      lam_seq I_seq hk, ogdLbStep_apply, hi]
    simp only [zero_div, zero_smul, inner_zero_left, zero_ne_one, ↓reduceIte, sub_self, mul_zero,
      zero_add]
    have := utilityBound_nonneg A u i; positivity
  · have hnonexp : ‖traj (k + 1) ω i - a' i‖ ≤ ‖(traj k ω i - a' i) + γ_seq i k ω • ghat‖ := by
      dsimp only [traj]; rw [ogdLbTrajectory_succ_of_pos A c r u γ_seq δ_seq a₁ lam_seq I_seq hk,
        ogdLbStep_apply, ite_eq_left_iff.mpr fun h ↦ absurd hi h, projActionSet_eq_hilbertProjection
          (hgame.nonempty i) (hgame.isComplete i) (hgame.convex i)]
      have hdist := (lipschitzWith_one_hilbertProjection (A i) (hgame.nonempty i)
        (hgame.isComplete i) (hgame.convex i)).dist_le_mul (traj k ω i + γ_seq i k ω • ghat) (a' i)
      rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul, hilbertProjection_eq_self
        (hgame.nonempty i) (hgame.isComplete i) (hgame.convex i)
        ((mem_piLpStrategySet_iff.mp ha') i)] at hdist; exact hdist.trans_eq (by congr 1; abel)
    have hpow := pow_le_pow_left₀ (norm_nonneg _) hnonexp 2
    rw [norm_add_sq_real, real_inner_smul_right, real_inner_comm ghat (traj k ω i - a' i),
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hpow
    have hquad : (1 / 2 : ℝ) * ‖ghat‖ ^ 2 * (γ_seq i k ω) ^ 2 ≤
        (1 / 2 : ℝ) * ((utilityBound A u i) ^ 2 / (δ_seq k) ^ 2) * (γ_seq i k ω) ^ 2 := by
      have := norm_spsaGradEst_sq_le hgame hδ0 hδr (ogdLbTrajectory_mem_piLpStrategySet hgame
        γ_seq δ_seq ha₁ lam_seq I_seq k ω) (lam_seq · k ω) i; gcongr
    have hinner : γ_seq i k ω * ⟪ghat, a' i - traj k ω i⟫_ℝ ≤ (playerSqDist (traj k ω) a' i -
        playerSqDist (traj (k + 1) ω) a' i) + (1 / 2 : ℝ) *
        ((utilityBound A u i) ^ 2 / (δ_seq k) ^ 2) * (γ_seq i k ω) ^ 2 := by
      simp only [playerSqDist_apply]
      rw [show a' i - traj k ω i = -(traj k ω i - a' i) by abel, inner_neg_right]; linarith
    have hcoeff : ((p i) ^ (w - 1) / γ_base k) * γ_seq i k ω = 1 / p i := by
      rw [hstep i k ω, show ((p i) ^ (w - 1) / γ_base k) * (γ_base k * (p i) ^ (-w)) =
        (p i) ^ (w - 1) * (p i) ^ (-w) by field_simp [hγ_pos.ne'], ← Real.rpow_add hp,
        show w - 1 + -w = (-1 : ℝ) by ring, Real.rpow_neg_one, one_div]
    calc ⟪(I_seq i k ω / p i) • ghat, a' i - traj k ω i⟫_ℝ
        = ((p i) ^ (w - 1) / γ_base k) * (γ_seq i k ω * ⟪ghat, a' i - traj k ω i⟫_ℝ) := by
          rw [hi, real_inner_smul_left, ← mul_assoc, hcoeff]
      _ ≤ _ := (mul_le_mul_of_nonneg_left hinner
          (div_pos (Real.rpow_pos_of_pos hp _) hγ_pos).le).trans_eq (by ring)

private lemma sum_utility_diff_le_pathwise (hgame : IsConcaveLipschitzGame A c r L u)
    (hnoise : IsLossyBanditNoise ℙ A p a₁ lam_seq I_seq) {γ_base : ℕ → ℝ} {w : ℝ}
    (hstep : ∀ i k ω, γ_seq i k ω = γ_base k * (p i) ^ (-w))
    (hγ_pos : ∀ k ≥ 1, 0 < γ_base k) (hγ_anti : AntitoneOn γ_base (Set.Ici 1))
    (hδ_pos : ∀ k ≥ 1, 0 < δ_seq k) (hδ_anti : AntitoneOn δ_seq (Set.Ici 1))
    (hδr : ∀ j, δ_seq 1 < r j) {i : Fin N} {a'i : ActionSpace d i} (ha'i : a'i ∈ A i)
    {K : ℕ} (hK : 1 ≤ K) (ω : Ω)
    (hbias : ∀ k, 1 ≤ k → ‖spsaBias A c r u γ_seq δ_seq a₁ lam_seq I_seq ℙ i k ω‖ ≤
      L i * pivotLipFactor A r * δ_seq k) :
    let traj := ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq
    let eta := stageEta A c r p u γ_seq δ_seq a₁ lam_seq I_seq ℙ i
    ∑ k ∈ Finset.Icc 1 K,
        (u i (Function.update (WithLp.ofLp (traj k ω)) i a'i) - u i (WithLp.ofLp (traj k ω))) ≤
      (p i) ^ (w - 1) * (actionDiam A i) ^ 2 / (2 * γ_base K) +
        ∑ k ∈ Finset.Icc 1 K, actionDiam A i * L i * pivotLipFactor A r * δ_seq k +
        ∑ k ∈ Finset.Icc 1 K, ((p i) ^ (w - 1) / (2 * γ_base k)) *
          ((utilityBound A u i) ^ 2 / (δ_seq k) ^ 2) * ∫ ω', (γ_seq i k ω') ^ 2 ∂ℙ +
        (-∑ k ∈ Finset.Icc 1 K, ⟪eta k ω, a'i - c i⟫_ℝ +
          ∑ k ∈ Finset.Icc 1 K, ⟪eta k ω, traj k ω i - c i⟫_ℝ) := by
  have := hnoise.isProbabilityMeasure; intro traj eta
  let a' : ProfileSpace d := WithLp.toLp 2 (Function.update c i a'i)
  have ha' : a' ∈ piLpStrategySet A := mem_piLpStrategySet_iff.mpr fun j ↦ by
    rcases eq_or_ne j i with rfl | hne <;> simp [a', *, hgame.center_mem j]
  have ha'i_eq : a' i = a'i := by simp [a']
  have h_stage : ∀ k ∈ Finset.Icc 1 K,
      u i (Function.update (traj k ω).ofLp i a'i) - u i (traj k ω).ofLp ≤
        ((p i) ^ (w - 1) / γ_base k) * (playerSqDist (traj k ω) a' i -
          playerSqDist (traj (k + 1) ω) a' i) + actionDiam A i * L i * pivotLipFactor A r *
          δ_seq k + ((p i) ^ (w - 1) / (2 * γ_base k)) *
          ((utilityBound A u i) ^ 2 / (δ_seq k) ^ 2) * ∫ ω', (γ_seq i k ω') ^ 2 ∂ℙ -
        ⟪eta k ω, a'i - c i⟫_ℝ + ⟪eta k ω, traj k ω i - c i⟫_ℝ := fun k hk_mem ↦ by
    have hk := (Finset.mem_Icc.mp hk_mem).1
    have ha_mem := ogdLbTrajectory_mem_piLpStrategySet hgame γ_seq δ_seq hnoise.a₁_mem lam_seq
      I_seq k ω
    have hconc := hgame.utility_sub_le_inner_partialGrad ha_mem ha'i
    have hv : partialGrad u i (traj k ω) = (I_seq i k ω / p i) • spsaGradEst c r u (δ_seq k)
        (traj k ω) (lam_seq · k ω) i - spsaBias A c r u γ_seq δ_seq a₁ lam_seq I_seq ℙ i k ω -
        eta k ω := by rw [spsaBias_apply]; dsimp only [eta, stageEta]; abel
    have heta_split : ⟪eta k ω, a'i - traj k ω i⟫_ℝ =
        ⟪eta k ω, a'i - c i⟫_ℝ - ⟪eta k ω, traj k ω i - c i⟫_ℝ := by
      rw [show a'i - traj k ω i = (a'i - c i) - (traj k ω i - c i) by abel, inner_sub_right]
    have hdecomp : ⟪partialGrad u i (traj k ω), a'i - traj k ω i⟫_ℝ =
        ⟪(I_seq i k ω / p i) • spsaGradEst c r u (δ_seq k) (traj k ω) (lam_seq · k ω) i,
          a' i - traj k ω i⟫_ℝ - ⟪spsaBias A c r u γ_seq δ_seq a₁ lam_seq I_seq ℙ i k ω,
          a'i - traj k ω i⟫_ℝ - ⟪eta k ω, a'i - c i⟫_ℝ + ⟪eta k ω, traj k ω i - c i⟫_ℝ := by
      conv_lhs => rw [hv, inner_sub_left, inner_sub_left, heta_split]
      rw [ha'i_eq]; ring
    have hstep_bd := playerSqDist_step_bound_exact (lam_seq := lam_seq) hgame hnoise.a₁_mem hstep
      hk (hγ_pos k hk) (hδ_pos k hk) (fun j ↦ delta_lt_radius_of_antitone hδ_anti hδr hk j)
      (hnoise.p_pos i) ω (hnoise.I_eq_zero_or_one i hk ω) ha'
    have hγ_int : (γ_seq i k ω) ^ 2 = ∫ ω', (γ_seq i k ω') ^ 2 ∂ℙ := by
      simp_rw [fun ω' ↦ hstep i k ω', integral_const, probReal_univ, one_smul]
    have hbias_in : -⟪spsaBias A c r u γ_seq δ_seq a₁ lam_seq I_seq ℙ i k ω, a'i - traj k ω i⟫_ℝ ≤
        actionDiam A i * L i * pivotLipFactor A r * δ_seq k := by
      have hns := hgame.norm_sub_le_actionDiam ha'i ((mem_piLpStrategySet_iff.mp ha_mem) i)
      have := hgame.lipschitz_nonneg i; have := pivotLipFactor_nonneg A r; have := (hδ_pos k hk).le
      exact (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans ((mul_le_mul (hbias k hk) hns
        (norm_nonneg _) (by positivity)).trans_eq (by ring)))
    rw [hγ_int] at hstep_bd; dsimp only [traj] at *; linarith
  have htel := sum_Icc_telescoping_playerSqDist (w := w) hK (hnoise.p_pos i) hγ_pos hγ_anti
    (fun k ↦ playerSqDist (traj k ω) a' i) (playerSqDist_nonneg _ _ _) fun k _ ↦ by
      rw [playerSqDist_apply]; have hns := hgame.norm_sub_le_actionDiam ((mem_piLpStrategySet_iff.mp
        (ogdLbTrajectory_mem_piLpStrategySet hgame γ_seq δ_seq hnoise.a₁_mem lam_seq
          I_seq k ω)) i) ha'i; rw [ha'i_eq]; gcongr
  refine (Finset.sum_le_sum h_stage).trans ?_
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  dsimp only [traj, eta] at htel ⊢; linarith

private lemma eta_inner_sum_eq_zero [IsProbabilityMeasure ℙ] {i : Fin N}
    {d_md : ℕ → Ω → ActionSpace d i} {ℱ_shift : Filtration ℕ mΩ}
    (hmd : IsMartingaleDifference d_md ℱ_shift ℙ) (hd_L2 : ∀ n, MemLp (d_md n) 2 ℙ)
    {eta : ℕ → Ω → ActionSpace d i} (K : ℕ) (hd_eq : ∀ n < K, d_md n = eta (n + 1))
    {v : ℕ → Ω → ActionSpace d i} (hv_sm : ∀ n < K, StronglyMeasurable[ℱ_shift n] (v (n + 1)))
    (hv_L2 : ∀ n < K, MemLp (v (n + 1)) 2 ℙ) :
    (∀ k ∈ Finset.Icc 1 K, Integrable (fun ω ↦ ⟪eta k ω, v k ω⟫_ℝ) ℙ) ∧
      (∫ ω, ∑ k ∈ Finset.Icc 1 K, ⟪eta k ω, v k ω⟫_ℝ ∂ℙ = 0) := by
  have hint : ∀ k ∈ Finset.Icc 1 K, Integrable (fun ω ↦ ⟪eta k ω, v k ω⟫_ℝ) ℙ := fun k hk ↦ by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Finset.mem_Icc.mp hk).1)
    have hn : n < K := Nat.lt_of_succ_le (Finset.mem_Icc.mp hk).2
    rw [Nat.succ_eq_add_one, ← hd_eq n hn]
    exact hmd.integrable_inner_right (hd_L2 n) (hv_L2 n hn)
  refine ⟨hint, ?_⟩; rw [integral_finsetSum _ hint]; refine Finset.sum_eq_zero fun k hk ↦ ?_
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Finset.mem_Icc.mp hk).1)
  have hn : n < K := Nat.lt_of_succ_le (Finset.mem_Icc.mp hk).2
  rw [Nat.succ_eq_add_one, ← hd_eq n hn]
  exact hmd.integral_inner_right_eq_zero (hv_sm n hn) (hd_L2 n) (hv_L2 n hn)

private lemma theorem1_eta_setup (hgame : IsConcaveLipschitzGame A c r L u)
    (hnoise : IsLossyBanditNoise ℙ A p a₁ lam_seq I_seq) {γ_base : ℕ → ℝ} {w : ℝ}
    (hstep : ∀ i k ω, γ_seq i k ω = γ_base k * (p i) ^ (-w))
    (hδ_pos : ∀ k ≥ 1, 0 < δ_seq k) (hδ_anti : AntitoneOn δ_seq (Set.Ici 1))
    (hδr : ∀ i, δ_seq 1 < r i) (K : ℕ) (i : Fin N) :
    let ℱ := ogdLbFiltration a₁ lam_seq I_seq
    let traj := ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq
    let ℱ_shift : Filtration ℕ mΩ :=
      ⟨fun n ↦ ℱ (n + 1), fun _ _ h ↦ ℱ.mono (Nat.add_le_add_right h 1), fun n ↦ ℱ.le (n + 1)⟩
    let d_md := stageEtaMd A c r p u γ_seq δ_seq a₁ lam_seq I_seq ℙ K i
    IsMartingaleDifference d_md ℱ_shift ℙ ∧ (∀ n, MemLp (d_md n) 2 ℙ) ∧
    (∀ n < K, d_md n = stageEta A c r p u γ_seq δ_seq a₁ lam_seq I_seq ℙ i (n + 1)) ∧
    (∀ᵐ ω ∂ℙ, ∀ k, 1 ≤ k → ‖spsaBias A c r u γ_seq δ_seq a₁ lam_seq I_seq ℙ i k ω‖ ≤
      L i * pivotLipFactor A r * δ_seq k) ∧
    (∀ k ∈ Finset.Icc 1 K, Integrable (fun ω ↦
      ⟪stageEta A c r p u γ_seq δ_seq a₁ lam_seq I_seq ℙ i k ω, traj k ω i - c i⟫_ℝ) ℙ) ∧
    (∫ ω, ∑ k ∈ Finset.Icc 1 K,
      ⟪stageEta A c r p u γ_seq δ_seq a₁ lam_seq I_seq ℙ i k ω, traj k ω i - c i⟫_ℝ ∂ℙ = 0) := by
  have := hnoise.isProbabilityMeasure; have hadapt := deterministic_isChannelAdapted hnoise hstep
  have hδ_lt : ∀ s, 1 ≤ s → ∀ j, δ_seq s < r j := fun s hs j ↦
    delta_lt_radius_of_antitone hδ_anti hδr hs j
  intro ℱ traj ℱ_shift d_md
  have hd_eq : ∀ n < K, d_md n = stageEta A c r p u γ_seq δ_seq a₁ lam_seq I_seq ℙ i (n + 1) :=
    fun n hn ↦ by dsimp only [d_md, stageEtaMd]; split_ifs; rfl
  have hd_zero : ∀ n, ¬ n < K → d_md n = 0 := fun n hn ↦ by
    dsimp only [d_md, stageEtaMd]; split_ifs; rfl
  have hd_L2 : ∀ n, MemLp (d_md n) 2 ℙ := fun n ↦ by
    by_cases hn : n < K
    · rw [hd_eq n hn, stageEta_eq]
      exact (memLp_weighted_spsaGradEst hgame hnoise hadapt (Nat.succ_pos n)
        (fun s hs _ ↦ hδ_pos s hs) (fun s hs _ j ↦ hδ_lt s hs j) i).sub ((memLp_spsaGradEst
        hgame hnoise hadapt (Nat.succ_pos n) (fun s hs _ ↦ hδ_pos s hs)
        (fun s hs _ j ↦ hδ_lt s hs j) i).condExp one_le_two)
    · rw [hd_zero n hn]; exact MemLp.zero
  have hmd : IsMartingaleDifference d_md ℱ_shift ℙ := by
    refine isMartingaleDifference_iff.mpr ⟨fun n ↦ ?_, fun n ↦ (hd_L2 n).integrable one_le_two,
      fun n ↦ ?_⟩
    · by_cases hn : n < K
      · rw [hd_eq n hn, stageEta_eq]; have hk : 1 ≤ n + 1 := Nat.succ_pos n
        exact (((measurable_I_seq_ogdLbFiltration a₁ lam_seq (hnoise.measurable_I i hk) hk
          (Nat.lt_succ_self (n + 1))).div_const (p i)).stronglyMeasurable.smul
          (measurable_spsaGradEst_comp hgame (hδ_pos (n + 1) hk) (hδ_lt (n + 1) hk)
            ((stronglyMeasurable_ogdLbTrajectory hgame hnoise hadapt (fun s hs _ ↦ hδ_pos s hs)
              (fun s hs _ j ↦ hδ_lt s hs j)).measurable.mono (ℱ.mono (Nat.le_succ (n + 1)))
              le_rfl) (ogdLbTrajectory_mem_piLpStrategySet hgame γ_seq δ_seq hnoise.a₁_mem
              lam_seq I_seq (n + 1)) (fun j ↦ measurable_lam_seq_ogdLbFiltration a₁ I_seq
              (hnoise.measurable_lam j hk) hk (Nat.lt_succ_self (n + 1))) i).stronglyMeasurable
          ).sub (stronglyMeasurable_condExp.mono (ℱ.mono (Nat.le_succ (n + 1))))
      · rw [hd_zero n hn]; exact stronglyMeasurable_zero
    · by_cases hn : n < K
      · have hk : 1 ≤ n + 1 := Nat.succ_pos n; rw [hd_eq n hn, stageEta_eq]
        have hY_int := (memLp_weighted_spsaGradEst hgame hnoise hadapt hk
          (fun s hs _ ↦ hδ_pos s hs) (fun s hs _ j ↦ hδ_lt s hs j) i).integrable one_le_two
        filter_upwards [condExp_sub hY_int integrable_condExp (ℱ (n + 1)),
          condExp_weighted_spsaGradEst_ae_eq hgame hnoise hadapt hk (fun s hs _ ↦ hδ_pos s hs)
          (fun s hs _ j ↦ hδ_lt s hs j) i] with ω hsub hw
        change _ = (0 : ActionSpace d i)
        rw [hsub, Pi.sub_apply, hw, condExp_of_stronglyMeasurable (ℱ.le (n + 1))
          stronglyMeasurable_condExp integrable_condExp, sub_self]
      · rw [hd_zero n hn, condExp_zero]
  have hbias_ae : ∀ᵐ ω ∂ℙ, ∀ k, 1 ≤ k → ‖spsaBias A c r u γ_seq δ_seq a₁ lam_seq I_seq ℙ i k ω‖ ≤
      L i * pivotLipFactor A r * δ_seq k := by
    rw [ae_all_iff]; intro k; by_cases hk : 1 ≤ k
    · exact (norm_spsaBias_le hgame hnoise hadapt hk (fun s hs _ ↦ hδ_pos s hs)
        (fun s hs _ j ↦ hδ_lt s hs j) i).mono fun ω h _ ↦ h
    · exact .of_forall fun _ h ↦ absurd h hk
  have hX_sm : ∀ k, StronglyMeasurable[ℱ k] (fun ω ↦ traj k ω i - c i) := fun k ↦
    ((PiLp.continuous_apply 2 (ActionSpace d) i).comp_stronglyMeasurable
      (stronglyMeasurable_ogdLbTrajectory hgame hnoise hadapt (fun s hs _ ↦ hδ_pos s hs)
        (fun s hs _ j ↦ hδ_lt s hs j))).sub stronglyMeasurable_const
  have hX_L2 : ∀ k, MemLp (fun ω ↦ traj k ω i - c i) 2 ℙ := fun k ↦ MemLp.of_bound
    ((hX_sm k).mono (ℱ.le k)).aestronglyMeasurable (actionDiam A i) (.of_forall fun ω ↦
      hgame.norm_sub_le_actionDiam ((mem_piLpStrategySet_iff.mp (ogdLbTrajectory_mem_piLpStrategySet
        hgame γ_seq δ_seq hnoise.a₁_mem lam_seq I_seq k ω)) i) (hgame.center_mem i))
  obtain ⟨hX_int, h_sum_zero⟩ := eta_inner_sum_eq_zero hmd hd_L2 K hd_eq
    (v := fun k ω ↦ traj k ω i - c i) (fun n _ ↦ hX_sm (n + 1)) (fun n _ ↦ hX_L2 (n + 1))
  exact ⟨hmd, hd_L2, hd_eq, hbias_ae, hX_int, h_sum_zero⟩

/-- **Theorem 1 (pseudo-regret bound)**: under deterministic inverse-probability-weighted
step sizes `γ_seq i k ω = γ_base k * (p i) ^ (-w)` (for any `w : ℝ`, generalizing the source
paper's `w > 0`) and non-increasing positive sequences `γ_base`, `δ_seq` with `δ_seq 1 < r i`,
for `1 ≤ K` and every player `i : Fin N`, `pseudoRegret` satisfies the shifted-pivot bound of
Theorem 1. -/
theorem theorem1_pseudoRegret_bound (hgame : IsConcaveLipschitzGame A c r L u)
    (hnoise : IsLossyBanditNoise ℙ A p a₁ lam_seq I_seq) {γ_base : ℕ → ℝ} {w : ℝ}
    (hstep : ∀ i k ω, γ_seq i k ω = γ_base k * (p i) ^ (-w))
    (hγ_pos : ∀ k ≥ 1, 0 < γ_base k) (hγ_anti : AntitoneOn γ_base (Set.Ici 1))
    (hδ_pos : ∀ k ≥ 1, 0 < δ_seq k) (hδ_anti : AntitoneOn δ_seq (Set.Ici 1))
    (hδr : ∀ i, δ_seq 1 < r i) {K : ℕ} (hK : 1 ≤ K) (i : Fin N) :
    pseudoRegret A u ℙ (ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq) i K ≤
      (p i) ^ (w - 1) * (actionDiam A i) ^ 2 / (2 * γ_base K) +
        ∑ k ∈ Finset.Icc 1 K, actionDiam A i * L i * pivotLipFactor A r * δ_seq k +
        ∑ k ∈ Finset.Icc 1 K, ((p i) ^ (w - 1) / (2 * γ_base k)) *
          ((utilityBound A u i) ^ 2 / (δ_seq k) ^ 2) * ∫ ω, (γ_seq i k ω) ^ 2 ∂ℙ := by
  have := hnoise.isProbabilityMeasure; have hadapt := deterministic_isChannelAdapted hnoise hstep
  let traj := ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq
  let eta := stageEta A c r p u γ_seq δ_seq a₁ lam_seq I_seq ℙ i
  obtain ⟨hmd, hd_L2, hd_eq, hbias_ae, hX_int, h_sum_zero⟩ :=
    theorem1_eta_setup hgame hnoise hstep hδ_pos hδ_anti hδr K i
  rw [pseudoRegret_apply]; obtain ⟨a₀, ha₀⟩ := hgame.nonempty i
  refine csSup_le ⟨_, a₀, ha₀, rfl⟩ ?_; rintro _ ⟨a'i, ha'i, rfl⟩
  have hI_lhs : ∀ k ∈ Finset.Icc 1 K, Integrable (fun ω ↦ u i (Function.update
      (traj k ω).ofLp i a'i) - u i (traj k ω).ofLp) ℙ := fun k _ ↦
    integrable_utility_diff_traj hgame hnoise hadapt (fun s hs _ ↦ hδ_pos s hs)
      (fun s hs _ j ↦ delta_lt_radius_of_antitone hδ_anti hδr hs j) i a'i ha'i
  obtain ⟨hI_c, h_c_zero⟩ := eta_inner_sum_eq_zero hmd hd_L2 K hd_eq
    (v := fun _ _ ↦ -(a'i - c i)) (fun _ _ ↦ stronglyMeasurable_const) (fun _ _ ↦ memLp_const _)
  simp_rw [inner_neg_right] at hI_c h_c_zero
  have h_c_int : Integrable (fun ω ↦ -∑ k ∈ Finset.Icc 1 K, ⟪eta k ω, a'i - c i⟫_ℝ) ℙ := by
    simp_rw [← Finset.sum_neg_distrib]; exact integrable_finsetSum _ hI_c
  have h_eta_int : Integrable (fun ω ↦ -∑ k ∈ Finset.Icc 1 K, ⟪eta k ω, a'i - c i⟫_ℝ +
      ∑ k ∈ Finset.Icc 1 K, ⟪eta k ω, traj k ω i - c i⟫_ℝ) ℙ :=
    h_c_int.add (integrable_finsetSum _ hX_int)
  have h_zero : ∫ ω, (-∑ k ∈ Finset.Icc 1 K, ⟪eta k ω, a'i - c i⟫_ℝ +
      ∑ k ∈ Finset.Icc 1 K, ⟪eta k ω, traj k ω i - c i⟫_ℝ) ∂ℙ = 0 := by
    rw [integral_add h_c_int (integrable_finsetSum _ hX_int),
      show ∫ ω, -∑ k ∈ Finset.Icc 1 K, ⟪eta k ω, a'i - c i⟫_ℝ ∂ℙ =
        ∫ ω, ∑ k ∈ Finset.Icc 1 K, -⟪eta k ω, a'i - c i⟫_ℝ ∂ℙ by simp, h_c_zero, h_sum_zero,
      add_zero]
  have h_mono := integral_mono_ae (integrable_finsetSum _ hI_lhs)
    ((integrable_const _).add h_eta_int) (hbias_ae.mono fun ω hω ↦ sum_utility_diff_le_pathwise
      hgame hnoise hstep hγ_pos hγ_anti hδ_pos hδ_anti hδr ha'i hK ω hω)
  dsimp only [Pi.add_apply] at h_mono
  rw [integral_finsetSum _ hI_lhs, integral_add (integrable_const _) h_eta_int, integral_const,
    probReal_univ, one_smul, h_zero, add_zero] at h_mono; exact h_mono

/-- **Theorem 1 (expected cumulative regret bound)**: under the hypotheses of Theorem 1 (for any
`w : ℝ`, generalizing the source paper's `w > 0`), for `1 ≤ K` and every player `i : Fin N`, the
expected hindsight regret satisfies the shifted-pivot bound plus the martingale-difference
fluctuation term. -/
theorem theorem1_expected_cumRegret_bound (hgame : IsConcaveLipschitzGame A c r L u)
    (hnoise : IsLossyBanditNoise ℙ A p a₁ lam_seq I_seq) {γ_base : ℕ → ℝ} {w : ℝ}
    (hstep : ∀ i k ω, γ_seq i k ω = γ_base k * (p i) ^ (-w))
    (hγ_pos : ∀ k ≥ 1, 0 < γ_base k) (hγ_anti : AntitoneOn γ_base (Set.Ici 1))
    (hδ_pos : ∀ k ≥ 1, 0 < δ_seq k) (hδ_anti : AntitoneOn δ_seq (Set.Ici 1))
    (hδr : ∀ i, δ_seq 1 < r i) {K : ℕ} (hK : 1 ≤ K) (i : Fin N) :
    ∫ ω, cumRegret A u
        (fun k ↦ ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq k ω) i K ∂ℙ ≤
      (p i) ^ (w - 1) * (actionDiam A i) ^ 2 / (2 * γ_base K) +
        ∑ k ∈ Finset.Icc 1 K, actionDiam A i * L i * pivotLipFactor A r * δ_seq k +
        ∑ k ∈ Finset.Icc 1 K, ((p i) ^ (w - 1) / (2 * γ_base k)) *
          ((utilityBound A u i) ^ 2 / (δ_seq k) ^ 2) * ∫ ω, (γ_seq i k ω) ^ 2 ∂ℙ +
        actionDiam A i * (utilityBound A u i / Real.sqrt (p i)) *
          Real.sqrt (∑ k ∈ Finset.Icc 1 K, (δ_seq k) ^ (-2 : ℝ)) := by
  have := hnoise.isProbabilityMeasure; have hadapt := deterministic_isChannelAdapted hnoise hstep
  let traj := ogdLbTrajectory A c r u γ_seq δ_seq a₁ lam_seq I_seq
  let eta := stageEta A c r p u γ_seq δ_seq a₁ lam_seq I_seq ℙ i
  let d_md := stageEtaMd A c r p u γ_seq δ_seq a₁ lam_seq I_seq ℙ K i
  obtain ⟨hmd, hd_L2, hd_eq, hbias_ae, hX_int, h_sum_zero⟩ :=
    theorem1_eta_setup hgame hnoise hstep hδ_pos hδ_anti hδr K i
  have hS_eq (ω) : martingaleSum d_md K ω = ∑ k ∈ Finset.Icc 1 K, eta k ω := by
    rw [martingaleSum_def, sum_Icc_succ_eq_sum_range]
    exact Finset.sum_congr rfl fun n hn ↦ congr_fun (hd_eq n (Finset.mem_range.mp hn)) ω
  have hS_L2 : MemLp (fun ω ↦ ∑ k ∈ Finset.Icc 1 K, eta k ω) 2 ℙ :=
    (show (fun ω ↦ ∑ k ∈ Finset.Icc 1 K, eta k ω) = fun ω ↦ ∑ n ∈ Finset.range K, d_md n ω from
      funext fun ω ↦ by rw [← hS_eq ω, martingaleSum_def]) ▸ memLp_finsetSum _ fun n _ ↦ hd_L2 n
  let C_det : ℝ := (p i) ^ (w - 1) * (actionDiam A i) ^ 2 / (2 * γ_base K) +
    ∑ k ∈ Finset.Icc 1 K, actionDiam A i * L i * pivotLipFactor A r * δ_seq k +
    ∑ k ∈ Finset.Icc 1 K, ((p i) ^ (w - 1) / (2 * γ_base k)) *
      ((utilityBound A u i) ^ 2 / (δ_seq k) ^ 2) * ∫ ω', (γ_seq i k ω') ^ 2 ∂ℙ
  have h_pw_ae : ∀ᵐ ω ∂ℙ, cumRegret A u (fun k ↦ traj k ω) i K ≤ C_det +
      actionDiam A i * ‖∑ k ∈ Finset.Icc 1 K, eta k ω‖ +
      ∑ k ∈ Finset.Icc 1 K, ⟪eta k ω, traj k ω i - c i⟫_ℝ := by
    filter_upwards [hbias_ae] with ω hbias_ω
    rw [cumRegret_apply]; obtain ⟨a₀, ha₀⟩ := hgame.nonempty i
    refine csSup_le ⟨_, a₀, ha₀, rfl⟩ ?_; rintro _ ⟨a'i, ha'i, rfl⟩
    have hsum := sum_utility_diff_le_pathwise hgame hnoise hstep hγ_pos hγ_anti hδ_pos hδ_anti hδr
      ha'i hK ω hbias_ω
    have heta_in : -∑ k ∈ Finset.Icc 1 K, ⟪eta k ω, a'i - c i⟫_ℝ ≤
        actionDiam A i * ‖∑ k ∈ Finset.Icc 1 K, eta k ω‖ := by
      rw [← sum_inner]; exact (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_left (hgame.norm_sub_le_actionDiam ha'i (hgame.center_mem i))
          (norm_nonneg _)).trans_eq (mul_comm _ _)))
    dsimp only [C_det, traj, eta] at hsum heta_in ⊢; linarith
  have h_int_S := (hS_L2.integrable one_le_two).norm.const_mul (actionDiam A i)
  have h_int12 : Integrable (fun ω ↦ C_det + actionDiam A i * ‖∑ k ∈ Finset.Icc 1 K, eta k ω‖)
      ℙ := (integrable_const C_det).add h_int_S
  have h_mono := integral_mono_ae (integrable_cumRegret hgame hnoise hadapt i K
    (fun s hs _ ↦ hδ_pos s hs) (fun s hs _ j ↦ delta_lt_radius_of_antitone hδ_anti hδr hs j))
    (h_int12.add (integrable_finsetSum _ hX_int)) h_pw_ae
  dsimp only [Pi.add_apply] at h_mono
  rw [integral_add h_int12 (integrable_finsetSum _ hX_int),
    integral_add (integrable_const C_det) h_int_S, integral_const, integral_const_mul,
    probReal_univ, one_smul, h_sum_zero, add_zero] at h_mono
  have h_sq_S : (∫ ω, ‖∑ k ∈ Finset.Icc 1 K, eta k ω‖ ∂ℙ) ^ 2 ≤
      ((utilityBound A u i / Real.sqrt (p i)) *
        Real.sqrt (∑ k ∈ Finset.Icc 1 K, (δ_seq k) ^ (-2 : ℝ))) ^ 2 := by
    refine (sq_integral_norm_le_integral_norm_sq hS_L2).trans ?_
    rw [show (fun ω ↦ ‖∑ k ∈ Finset.Icc 1 K, eta k ω‖ ^ 2) = fun ω ↦ ‖martingaleSum d_md K ω‖ ^ 2
        from funext fun ω ↦ by rw [hS_eq ω], hmd.integral_norm_martingaleSum_sq_eq hd_L2 K,
      show ∑ n ∈ Finset.range K, ∫ ω, ‖d_md n ω‖ ^ 2 ∂ℙ = ∑ k ∈ Finset.Icc 1 K,
        ∫ ω, ‖eta k ω‖ ^ 2 ∂ℙ from (by
          rw [sum_Icc_succ_eq_sum_range]; exact Finset.sum_congr rfl fun n hn ↦ by
            rw [show d_md n = eta (n + 1) from hd_eq n (Finset.mem_range.mp hn)])]
    calc ∑ k ∈ Finset.Icc 1 K, ∫ ω, ‖eta k ω‖ ^ 2 ∂ℙ
        ≤ ∑ k ∈ Finset.Icc 1 K, (utilityBound A u i) ^ 2 / (p i * (δ_seq k) ^ 2) :=
          Finset.sum_le_sum fun k hk ↦ integral_norm_eta_sq_le hgame hnoise hadapt
            (Finset.mem_Icc.mp hk).1 (fun s hs _ ↦ hδ_pos s hs)
            (fun s hs _ j ↦ delta_lt_radius_of_antitone hδ_anti hδr hs j) i
      _ = ((utilityBound A u i) ^ 2 / p i) * ∑ k ∈ Finset.Icc 1 K, (δ_seq k) ^ (-2 : ℝ) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k hk ↦ by
            rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
              Real.rpow_neg (hδ_pos k (Finset.mem_Icc.mp hk).1).le, Real.rpow_natCast]; ring
      _ = _ := by rw [mul_pow, div_pow, Real.sq_sqrt (hnoise.p_pos i).le,
          Real.sq_sqrt (Finset.sum_nonneg fun k hk ↦
            Real.rpow_nonneg (hδ_pos k (Finset.mem_Icc.mp hk).1).le _)]
  have hS_bd := le_of_sq_le_sq h_sq_S (mul_nonneg (div_nonneg (utilityBound_nonneg A u i)
    (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  dsimp only [C_det] at h_mono; nlinarith [actionDiam_nonneg A i]

end CumRegretAndTheorem1

/-! ### 4. Polynomial-Schedule Bounds and No-Regret Corollary (Corollary 1) -/

section Corollary1
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {ℙ : Measure Ω} {N : ℕ} {d : Fin N → ℕ}
  {A : ActionSets d} {c₀ : ∀ i, ActionSpace d i} {r L p : Fin N → ℝ} {u : UtilityFn d}
  {γ_seq : Fin N → ℕ → Ω → ℝ} {δ_seq : ℕ → ℝ} {a₁ : Ω → ProfileSpace d}
  {lam_seq : ∀ i, ℕ → Ω → UnitSphere d i} {I_seq : Fin N → ℕ → Ω → ℝ}

private lemma corollary1_poly_setup (hnoise : IsLossyBanditNoise ℙ A p a₁ lam_seq I_seq)
    {b c δ₁ : ℝ} (hb0 : 0 < b) (hc0 : 0 < c) (hδ1_pos : 0 < δ₁) (hδ1_lt : ∀ j, δ₁ < r j)
    (hγ : ∀ i k ω, γ_seq i k ω = 1 / ((k : ℝ) ^ b * p i))
    (hδ : ∀ k, δ_seq k = δ₁ * (k : ℝ) ^ (-c)) :
    (∀ i k ω, γ_seq i k ω = ((k : ℝ) ^ (-b)) * (p i) ^ (-(1 : ℝ))) ∧
    (∀ k : ℕ, 1 ≤ k → 0 < (k : ℝ) ^ (-b)) ∧ AntitoneOn (fun k : ℕ ↦ (k : ℝ) ^ (-b)) (Set.Ici 1) ∧
    (∀ k : ℕ, 1 ≤ k → 0 < δ_seq k) ∧ AntitoneOn δ_seq (Set.Ici 1) ∧ (∀ j, δ_seq 1 < r j) := by
  refine ⟨fun j k ω ↦ ?_, fun k hk ↦ Real.rpow_pos_of_pos (by positivity) _,
    fun x hx y _ hxy ↦ Real.rpow_le_rpow_of_nonpos (by have : 1 ≤ x := hx; positivity)
      (Nat.cast_le.mpr hxy) (neg_nonpos.mpr hb0.le),
    fun k hk ↦ by rw [hδ k]; exact mul_pos hδ1_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hk) _),
    fun x hx y _ hxy ↦ (by
      have : 1 ≤ x := hx; rw [hδ x, hδ y]; exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (by positivity) (Nat.cast_le.mpr hxy) (neg_nonpos.mpr hc0.le))
        hδ1_pos.le), fun j ↦ by simpa [hδ 1] using hδ1_lt j⟩
  rw [hγ j k ω, Real.rpow_neg (hnoise.p_pos j).le, Real.rpow_one]
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [Real.zero_rpow hb0.ne', Real.zero_rpow (neg_ne_zero.mpr hb0.ne')]
  · rw [Real.rpow_neg (by positivity : (0 : ℝ) ≤ k), one_div, mul_inv]

private lemma corollary1_poly_rhs_le (hgame : IsConcaveLipschitzGame A c₀ r L u)
    (hnoise : IsLossyBanditNoise ℙ A p a₁ lam_seq I_seq) {b c δ₁ : ℝ} (hb1 : b < 1) (hc0 : 0 < c)
    (hcb : c < b / 2) (hδ1_pos : 0 < δ₁) (hγ : ∀ i k ω, γ_seq i k ω = 1 / ((k : ℝ) ^ b * p i))
    (hδ : ∀ k, δ_seq k = δ₁ * (k : ℝ) ^ (-c)) (i : Fin N) {K : ℕ} (hK : 1 ≤ K) :
    (p i) ^ ((1 : ℝ) - 1) * (actionDiam A i) ^ 2 / (2 * (K : ℝ) ^ (-b)) +
        ∑ k ∈ Finset.Icc 1 K, actionDiam A i * L i * pivotLipFactor A r * δ_seq k +
        ∑ k ∈ Finset.Icc 1 K, ((p i) ^ ((1 : ℝ) - 1) / (2 * (k : ℝ) ^ (-b))) *
          ((utilityBound A u i) ^ 2 / (δ_seq k) ^ 2) * ∫ ω, (γ_seq i k ω) ^ 2 ∂ℙ ≤
      (actionDiam A i) ^ 2 / 2 * (K : ℝ) ^ b +
        actionDiam A i * L i * pivotLipFactor A r * δ₁ / (1 - c) * (K : ℝ) ^ (1 - c) +
        (utilityBound A u i) ^ 2 / (2 * (p i) ^ 2 * δ₁ ^ 2 * (1 - b + 2 * c)) *
          (K : ℝ) ^ (1 - b + 2 * c) +
        actionDiam A i * L i * pivotLipFactor A r * δ₁ +
        (utilityBound A u i) ^ 2 / (2 * (p i) ^ 2 * δ₁ ^ 2) := by
  have := hnoise.isProbabilityMeasure; have hK_pos : 0 < (K : ℝ) := by positivity
  have h_init : (p i) ^ ((1 : ℝ) - 1) * (actionDiam A i) ^ 2 / (2 * (K : ℝ) ^ (-b)) =
      (actionDiam A i) ^ 2 / 2 * (K : ℝ) ^ b := by
    rw [sub_self, Real.rpow_zero, one_mul, Real.rpow_neg hK_pos.le, div_eq_mul_inv, mul_inv,
      inv_inv]; ring
  have h_bias : ∑ k ∈ Finset.Icc 1 K, actionDiam A i * L i * pivotLipFactor A r * δ_seq k ≤
      actionDiam A i * L i * pivotLipFactor A r * δ₁ + actionDiam A i * L i * pivotLipFactor A r *
        δ₁ / (1 - c) * (K : ℝ) ^ (1 - c) :=
    (show ∑ k ∈ Finset.Icc 1 K, actionDiam A i * L i * pivotLipFactor A r * δ_seq k =
      actionDiam A i * L i * pivotLipFactor A r * ∑ k ∈ Finset.Icc 1 K, δ₁ * (k : ℝ) ^ (-c) by
      simp_rw [hδ, ← Finset.mul_sum]) ▸ (mul_le_mul_of_nonneg_left (sum_Icc_mul_rpow_neg_le hc0
        (by linarith) hδ1_pos.le hK) (mul_nonneg (mul_nonneg (actionDiam_nonneg A i)
        (hgame.lipschitz_nonneg i)) (pivotLipFactor_nonneg A r))).trans_eq (by ring)
  have h_eq : ∑ k ∈ Finset.Icc 1 K, ((p i) ^ ((1 : ℝ) - 1) / (2 * (k : ℝ) ^ (-b))) *
        ((utilityBound A u i) ^ 2 / (δ_seq k) ^ 2) * ∫ ω, (γ_seq i k ω) ^ 2 ∂ℙ =
      ((utilityBound A u i) ^ 2 / (2 * (p i) ^ 2)) *
        ∑ k ∈ Finset.Icc 1 K, (k : ℝ) ^ (-b) / (δ₁ * (k : ℝ) ^ (-c)) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_pos : 0 < (k : ℝ) := by have := (Finset.mem_Icc.mp hk).1; positivity
    simp_rw [fun ω ↦ hγ i k ω, integral_const, probReal_univ, one_smul, hδ k]
    rw [sub_self, Real.rpow_zero, Real.rpow_neg hk_pos.le]
    field_simp [(hnoise.p_pos i).ne', (Real.rpow_pos_of_pos hk_pos b).ne']
  have h_var : ∑ k ∈ Finset.Icc 1 K, ((p i) ^ ((1 : ℝ) - 1) / (2 * (k : ℝ) ^ (-b))) *
        ((utilityBound A u i) ^ 2 / (δ_seq k) ^ 2) * ∫ ω, (γ_seq i k ω) ^ 2 ∂ℙ ≤
      (utilityBound A u i) ^ 2 / (2 * (p i) ^ 2 * δ₁ ^ 2) + (utilityBound A u i) ^ 2 /
        (2 * (p i) ^ 2 * δ₁ ^ 2 * (1 - b + 2 * c)) * (K : ℝ) ^ (1 - b + 2 * c) :=
    (h_eq ▸ mul_le_mul_of_nonneg_left (sum_Icc_rpow_neg_div_sq_le hb1 hc0 hcb hδ1_pos hK)
      (by positivity)).trans_eq (by field_simp [(hnoise.p_pos i).ne', hδ1_pos.ne',
        (show (1 - b + 2 * c) ≠ 0 by linarith)])
  linarith

section Corollary1Poly
variable (hgame : IsConcaveLipschitzGame A c₀ r L u)
  (hnoise : IsLossyBanditNoise ℙ A p a₁ lam_seq I_seq) {b c δ₁ : ℝ} (hb0 : 0 < b) (hb1 : b < 1)
  (hc0 : 0 < c) (hcb : c < b / 2) (hδ1_pos : 0 < δ₁) (hδ1_lt : ∀ j, δ₁ < r j)
  (hγ : ∀ i k ω, γ_seq i k ω = 1 / ((k : ℝ) ^ b * p i))
  (hδ : ∀ k, δ_seq k = δ₁ * (k : ℝ) ^ (-c))
include hgame hnoise hb0 hb1 hc0 hcb hδ1_pos hδ1_lt hγ hδ

/-- **Corollary 1 (pseudo-regret bound)**: for `γ_seq i k ω = 1 / (k ^ b * p i)` and
`δ_seq k = δ₁ * k ^ (-c)` with `0 < b < 1`, `0 < c < b / 2`, `0 < δ₁ < r j`, `pseudoRegret`
satisfies the explicit polynomial upper bound for every `K : ℕ` (fixing `k ^ b → K ^ b` and
`√N → pivotLipFactor A r`). -/
theorem corollary1_pseudoRegret_bound (i : Fin N) (K : ℕ) :
    pseudoRegret A u ℙ (ogdLbTrajectory A c₀ r u γ_seq δ_seq a₁ lam_seq I_seq) i K ≤
      (actionDiam A i) ^ 2 / 2 * (K : ℝ) ^ b +
        actionDiam A i * L i * pivotLipFactor A r * δ₁ / (1 - c) * (K : ℝ) ^ (1 - c) +
        (utilityBound A u i) ^ 2 / (2 * (p i) ^ 2 * δ₁ ^ 2 * (1 - b + 2 * c)) *
          (K : ℝ) ^ (1 - b + 2 * c) +
        actionDiam A i * L i * pivotLipFactor A r * δ₁ +
        (utilityBound A u i) ^ 2 / (2 * (p i) ^ 2 * δ₁ ^ 2) := by
  have := hnoise.isProbabilityMeasure
  by_cases hK : 1 ≤ K
  · obtain ⟨hstep, hγp, hγa, hδp, hδa, hδr⟩ :=
      corollary1_poly_setup hnoise hb0 hc0 hδ1_pos hδ1_lt hγ hδ
    exact (theorem1_pseudoRegret_bound hgame hnoise hstep hγp hγa hδp hδa hδr hK
      i).trans (corollary1_poly_rhs_le hgame hnoise hb1 hc0 hcb hδ1_pos hγ hδ i hK)
  · obtain rfl : K = 0 := by omega
    simp_rw [pseudoRegret_apply, Finset.Icc_eq_empty_of_lt (by omega : 0 < 1), Finset.sum_empty,
      sSup_const_zero (hgame.nonempty i), Nat.cast_zero, Real.zero_rpow hb0.ne',
      Real.zero_rpow (by linarith : 1 - c ≠ 0), Real.zero_rpow (by linarith : 1 - b + 2 * c ≠ 0),
      mul_zero, zero_add]
    have := actionDiam_nonneg A i; have := hgame.lipschitz_nonneg i
    have := pivotLipFactor_nonneg A r; have := utilityBound_nonneg A u i; positivity

/-- **Corollary 1 (expected cumulative regret bound)**: for the polynomial schedules of
Corollary 1, the expected hindsight regret satisfies the explicit polynomial bound including
the martingale fluctuation term `O(K ^ (1 / 2 + c))` for every `K : ℕ`. -/
theorem corollary1_expected_cumRegret_bound (i : Fin N) (K : ℕ) :
    ∫ ω, cumRegret A u
        (fun k ↦ ogdLbTrajectory A c₀ r u γ_seq δ_seq a₁ lam_seq I_seq k ω) i K ∂ℙ ≤
      (actionDiam A i) ^ 2 / 2 * (K : ℝ) ^ b +
        actionDiam A i * L i * pivotLipFactor A r * δ₁ / (1 - c) * (K : ℝ) ^ (1 - c) +
        (utilityBound A u i) ^ 2 / (2 * (p i) ^ 2 * δ₁ ^ 2 * (1 - b + 2 * c)) *
          (K : ℝ) ^ (1 - b + 2 * c) +
        actionDiam A i * L i * pivotLipFactor A r * δ₁ +
        (utilityBound A u i) ^ 2 / (2 * (p i) ^ 2 * δ₁ ^ 2) +
        actionDiam A i * (utilityBound A u i / (Real.sqrt (p i) * δ₁)) *
          (K : ℝ) ^ (1 / 2 + c) := by
  have := hnoise.isProbabilityMeasure
  by_cases hK : 1 ≤ K
  · obtain ⟨hstep, hγp, hγa, hδp, hδa, hδr⟩ :=
      corollary1_poly_setup hnoise hb0 hc0 hδ1_pos hδ1_lt hγ hδ
    have h1 := theorem1_expected_cumRegret_bound hgame hnoise hstep hγp hγa hδp hδa
      hδr hK i
    have h_rhs := corollary1_poly_rhs_le hgame hnoise hb1 hc0 hcb hδ1_pos hγ hδ i hK
    have h_mart : actionDiam A i * (utilityBound A u i / Real.sqrt (p i)) *
          Real.sqrt (∑ k ∈ Finset.Icc 1 K, (δ_seq k) ^ (-2 : ℝ)) ≤
        actionDiam A i * (utilityBound A u i / (Real.sqrt (p i) * δ₁)) * (K : ℝ) ^ (1 / 2 + c) :=
      (mul_le_mul_of_nonneg_left (sqrt_sum_Icc_delta_inv_sq_le hc0 hδ1_pos hδ hK) (mul_nonneg
        (actionDiam_nonneg A i) (div_nonneg (utilityBound_nonneg A u i) (Real.sqrt_nonneg _)))
      ).trans_eq (by ring)
    linarith
  · obtain rfl : K = 0 := by omega
    simp_rw [cumRegret_apply, Finset.Icc_eq_empty_of_lt (by omega : 0 < 1), Finset.sum_empty,
      sSup_const_zero (hgame.nonempty i), integral_zero, Nat.cast_zero, Real.zero_rpow hb0.ne',
      Real.zero_rpow (by linarith : 1 - c ≠ 0), Real.zero_rpow (by linarith : 1 - b + 2 * c ≠ 0),
      Real.zero_rpow (by linarith : (1 / 2 + c) ≠ 0), mul_zero, zero_add]
    have := actionDiam_nonneg A i; have := hgame.lipschitz_nonneg i
    have := pivotLipFactor_nonneg A r; have := utilityBound_nonneg A u i; positivity

/-- One-sided polynomial eventual upper bound for Corollary 1 (Remark 1 exponent):
`∫ ω, cumRegret ... i K ∂ℙ ≤ C * (K : ℝ) ^ max {b, 1 - c, 1 - b + 2c}` for all `K ≥ 1`
(since `2 * (1 / 2 + c) = b + (1 - b + 2 * c) ≤ 2 * max b (1 - b + 2 * c)`).
(Two-sided `=O[atTop]` can fail in non-monotone multi-player games when
`cumRegret` is `-Ω(K)`.) -/
theorem corollary1_expected_cumRegret_eventually_le (i : Fin N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ K : ℕ in atTop,
      ∫ ω, cumRegret A u
          (fun k ↦ ogdLbTrajectory A c₀ r u γ_seq δ_seq a₁ lam_seq I_seq k ω) i K ∂ℙ ≤
        C * (K : ℝ) ^ (max b (max (1 - c) (1 - b + 2 * c))) := by
  let α : ℝ := max b (max (1 - c) (1 - b + 2 * c))
  have := actionDiam_nonneg A i; have := hgame.lipschitz_nonneg i
  have := pivotLipFactor_nonneg A r; have := utilityBound_nonneg A u i; have := (hnoise.p_pos i).le
  have h1c : 0 < 1 - c := by linarith
  have h1b2c : 0 < 1 - b + 2 * c := by linarith
  let C : ℝ := (actionDiam A i) ^ 2 / 2 +
    actionDiam A i * L i * pivotLipFactor A r * δ₁ / (1 - c) +
    (utilityBound A u i) ^ 2 / (2 * (p i) ^ 2 * δ₁ ^ 2 * (1 - b + 2 * c)) +
    actionDiam A i * L i * pivotLipFactor A r * δ₁ +
    (utilityBound A u i) ^ 2 / (2 * (p i) ^ 2 * δ₁ ^ 2) +
    actionDiam A i * (utilityBound A u i / (Real.sqrt (p i) * δ₁))
  refine ⟨C, by positivity, ?_⟩; filter_upwards [eventually_ge_atTop 1] with K hK
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hle {x y : ℝ} (hx : 0 ≤ x) (hxy : y ≤ α) : x * (K : ℝ) ^ y ≤ x * (K : ℝ) ^ α :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hK1 hxy) hx
  have h5 : (1 : ℝ) ≤ (K : ℝ) ^ α := Real.one_le_rpow hK1 (hb0.le.trans (le_max_left _ _))
  have hb_le : b ≤ α := le_max_left _ _
  have h1b2c_le : 1 - b + 2 * c ≤ α := (le_max_right _ _).trans (le_max_right b _)
  have h_half_c : 1 / 2 + c ≤ α := by linarith
  have hbd := corollary1_expected_cumRegret_bound hgame hnoise hb0 hb1 hc0 hcb hδ1_pos hδ1_lt
    hγ hδ i K
  change _ ≤ C * (K : ℝ) ^ α; dsimp only [C]
  linarith [hle (show 0 ≤ (actionDiam A i) ^ 2 / 2 by positivity) hb_le,
    hle (show 0 ≤ actionDiam A i * L i * pivotLipFactor A r * δ₁ / (1 - c) by positivity)
      ((le_max_left _ _).trans (le_max_right b _)),
    hle (show 0 ≤ (utilityBound A u i) ^ 2 / (2 * (p i) ^ 2 * δ₁ ^ 2 * (1 - b + 2 * c)) by
      positivity) h1b2c_le,
    hle (show 0 ≤ actionDiam A i * (utilityBound A u i / (Real.sqrt (p i) * δ₁)) by positivity)
      h_half_c,
    le_mul_of_one_le_right (show 0 ≤ actionDiam A i * L i * pivotLipFactor A r * δ₁ by
      positivity) h5, le_mul_of_one_le_right (show 0 ≤ (utilityBound A u i) ^ 2 /
      (2 * (p i) ^ 2 * δ₁ ^ 2) by positivity) h5]

/-- Positive-part `=O[atTop]` asymptotic rate for Corollary 1 (Remark 1 exponent). -/
theorem corollary1_expected_cumRegret_posPart_isBigO (i : Fin N) :
    (fun K : ℕ ↦ max 0 (∫ ω, cumRegret A u
      (fun k ↦ ogdLbTrajectory A c₀ r u γ_seq δ_seq a₁ lam_seq I_seq k ω) i K ∂ℙ))
      =O[atTop] (fun K : ℕ ↦ (K : ℝ) ^ (max b (max (1 - c) (1 - b + 2 * c)))) := by
  obtain ⟨C, hC0, hev⟩ := corollary1_expected_cumRegret_eventually_le hgame hnoise hb0 hb1 hc0 hcb
    hδ1_pos hδ1_lt hγ hδ i
  refine Asymptotics.IsBigO.of_bound C ?_; filter_upwards [hev, eventually_ge_atTop 1] with K hK _
  have hnn : 0 ≤ (K : ℝ) ^ (max b (max (1 - c) (1 - b + 2 * c))) :=
    Real.rpow_nonneg (Nat.cast_nonneg _) _
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _), Real.norm_eq_abs, abs_of_nonneg hnn]
  exact max_le (mul_nonneg hC0 hnn) hK

/-- Expected no-regret upper limit (positive part): `max 0 (𝔼[Reg^{(i)}(K)] / K) → 0`. -/
theorem corollary1_expected_no_regret_posPart (i : Fin N) :
    Tendsto (fun K : ℕ ↦ max 0 ((∫ ω, cumRegret A u
      (fun k ↦ ogdLbTrajectory A c₀ r u γ_seq δ_seq a₁ lam_seq I_seq k ω) i K ∂ℙ) / (K : ℝ)))
      atTop (𝓝 0) := by
  obtain ⟨C, _, hev⟩ := corollary1_expected_cumRegret_eventually_le hgame hnoise hb0 hb1 hc0 hcb
    hδ1_pos hδ1_lt hγ hδ i
  let α : ℝ := max b (max (1 - c) (1 - b + 2 * c))
  have hα_lt : α < 1 := by
    dsimp [α]; simp only [max_lt_iff]; exact ⟨hb1, by linarith, by linarith⟩
  have hlim : Tendsto (fun K : ℕ ↦ C * (K : ℝ) ^ (-(1 - α))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using ((tendsto_rpow_neg_atTop
      (show 0 < 1 - α by linarith)).comp tendsto_natCast_atTop_atTop).const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (.of_forall fun _ ↦ le_max_left _ _) ?_
  filter_upwards [hev, eventually_ge_atTop 1] with K hK hK1
  have hK_pos : 0 < (K : ℝ) := by positivity
  rw [max_le_iff]; refine ⟨by positivity, (div_le_iff₀ hK_pos).mpr (hK.trans_eq ?_)⟩
  conv_rhs => rhs; rw [← Real.rpow_one (K : ℝ)]
  rw [mul_assoc, ← Real.rpow_add hK_pos, show -(1 - α) + 1 = α by ring]

/-- Expected no-regret `limsup ≤ 0` bound: for every `ε > 0`,
eventually `𝔼[Reg^{(i)}(K)] / K ≤ ε`. -/
theorem corollary1_expected_no_regret_eventually_le (i : Fin N) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ K : ℕ in atTop, (∫ ω, cumRegret A u
      (fun k ↦ ogdLbTrajectory A c₀ r u γ_seq δ_seq a₁ lam_seq I_seq k ω) i K ∂ℙ) / (K : ℝ) ≤ ε :=
  (corollary1_expected_no_regret_posPart hgame hnoise hb0 hb1 hc0 hcb hδ1_pos hδ1_lt hγ hδ
    i).eventually (gt_mem_nhds hε) |>.mono fun _ hK ↦ (le_max_right 0 _).trans hK.le

/-- Whenever expected hindsight regret is eventually nonnegative (e.g., for single-player games or
Nash-convergent monotone games), Corollary 1 implies the two-sided `IsExpectedNoRegret` limit. -/
theorem corollary1_expected_no_regret_of_nonneg
    (hnn : ∀ i, ∀ᶠ K : ℕ in atTop, 0 ≤ ∫ ω, cumRegret A u
      (fun k ↦ ogdLbTrajectory A c₀ r u γ_seq δ_seq a₁ lam_seq I_seq k ω) i K ∂ℙ) :
    IsExpectedNoRegret A u ℙ (ogdLbTrajectory A c₀ r u γ_seq δ_seq a₁ lam_seq I_seq) := by
  rw [isExpectedNoRegret_iff]; intro i
  refine (corollary1_expected_no_regret_posPart hgame hnoise hb0 hb1 hc0 hcb hδ1_pos hδ1_lt hγ hδ
    i).congr' ?_
  filter_upwards [hnn i] with K hK using max_eq_right (div_nonneg hK (Nat.cast_nonneg K))

/-- Whenever the `OGD-lb` trajectory converges almost surely to a strategy profile
`aStar ∈ piLpStrategySet A` (as in strictly/strongly monotone games), Corollary 1 yields the
exact two-sided `IsExpectedNoRegret` limit `𝔼[Reg^{(i)}(K)] / K → 0`. -/
theorem corollary1_expected_no_regret_of_tendsto_profile {aStar : ProfileSpace d}
    (haStar : aStar ∈ piLpStrategySet A) (htend : ∀ᵐ ω ∂ℙ, Tendsto
      (fun k ↦ ogdLbTrajectory A c₀ r u γ_seq δ_seq a₁ lam_seq I_seq k ω) atTop (𝓝 aStar)) :
    IsExpectedNoRegret A u ℙ (ogdLbTrajectory A c₀ r u γ_seq δ_seq a₁ lam_seq I_seq) := by
  have := hnoise.isProbabilityMeasure
  obtain ⟨hstep, _, _, hδp, hδa, hδr1⟩ :=
    corollary1_poly_setup hnoise hb0 hc0 hδ1_pos hδ1_lt hγ hδ
  have hadapt := deterministic_isChannelAdapted hnoise hstep
  have hδr : ∀ k ≥ 1, ∀ j, δ_seq k < r j := fun k hk j ↦ delta_lt_radius_of_antitone hδa hδr1 hk j
  let traj := ogdLbTrajectory A c₀ r u γ_seq δ_seq a₁ lam_seq I_seq
  rw [isExpectedNoRegret_iff]; intro i; rw [Metric.tendsto_atTop]; intro ε hε
  let g : ProfileSpace d → ℝ := fun x ↦
    u i (Function.update (WithLp.ofLp x) i (aStar i)) - u i (WithLp.ofLp x)
  have hg_cont : ContinuousOn g (piLpStrategySet A) := ContinuousOn.sub
    ((hgame.continuousOn i).comp (continuous_pi fun j ↦ by
      rcases eq_or_ne j i with rfl | hne
      · simpa using continuous_const
      · simpa only [Function.update_of_ne hne] using
          PiLp.continuous_apply 2 (ActionSpace d) j).continuousOn fun x hx j _ ↦ by
        rcases eq_or_ne j i with rfl | hne <;> simp [*, (mem_piLpStrategySet_iff.mp haStar) j,
          (mem_piLpStrategySet_iff.mp hx) j])
    ((hgame.continuousOn i).comp (continuous_pi fun j ↦ PiLp.continuous_apply 2 (ActionSpace d)
      j).continuousOn fun x hx j _ ↦ (mem_piLpStrategySet_iff.mp hx) j)
  have hg_ae : ∀ᵐ ω ∂ℙ, Tendsto (fun k ↦ g (traj k ω)) atTop (𝓝 0) :=
    htend.mono fun ω hω ↦ (show g aStar = 0 by dsimp [g]; rw [Function.update_eq_self_iff.mpr rfl,
      sub_self]) ▸ (hg_cont aStar haStar).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hω (.of_forall fun k ↦
          ogdLbTrajectory_mem_piLpStrategySet hgame γ_seq δ_seq hnoise.a₁_mem lam_seq I_seq k ω))
  have hg_int : ∀ k, Integrable (fun ω ↦ g (traj k ω)) ℙ := fun k ↦
    integrable_utility_diff_traj hgame hnoise hadapt (fun s hs _ ↦ hδp s hs)
      (fun s hs _ j ↦ hδr s hs j) i (aStar i) ((mem_piLpStrategySet_iff.mp haStar) i)
  have hlim_int : Tendsto (fun k ↦ ∫ ω, g (traj k ω) ∂ℙ) atTop (𝓝 0) := by
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
      (fun _ ↦ 2 * utilityBound A u i) (fun k ↦ (hg_int k).aestronglyMeasurable)
      (integrable_const _) (fun k ↦ .of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]; exact abs_utility_diff_traj_le hgame
          (ogdLbTrajectory_mem_piLpStrategySet hgame γ_seq δ_seq hnoise.a₁_mem lam_seq I_seq k ω)
          ((mem_piLpStrategySet_iff.mp haStar) i)) hg_ae
  obtain ⟨K₀, hK₀⟩ := Metric.tendsto_atTop.mp hlim_int (ε / 2) (half_pos hε)
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp (corollary1_expected_no_regret_eventually_le hgame
    hnoise hb0 hb1 hc0 hcb hδ1_pos hδ1_lt hγ hδ i (half_pos hε))
  let C₀ : ℝ := ∑ k ∈ Finset.Icc 1 K₀, |∫ ω, g (traj k ω) ∂ℙ|
  obtain ⟨K₂, hK₂⟩ := exists_nat_gt (2 * C₀ / ε)
  refine ⟨max 1 (max K₀ (max K₁ K₂)), fun K hK ↦ ?_⟩
  have hK1 : 1 ≤ K := le_trans (le_max_left _ _) hK; have hK_pos : 0 < (K : ℝ) := by positivity
  have h_le_cum : ∑ k ∈ Finset.Icc 1 K, ∫ ω, g (traj k ω) ∂ℙ ≤
      ∫ ω, cumRegret A u (fun k ↦ traj k ω) i K ∂ℙ := by
    rw [← integral_finsetSum _ fun k _ ↦ hg_int k]
    refine integral_mono (integrable_finsetSum _ fun k _ ↦ hg_int k) (integrable_cumRegret
      hgame hnoise hadapt i K (fun s hs _ ↦ hδp s hs) (fun s hs _ j ↦ hδr s hs j)) fun ω ↦ ?_
    rw [cumRegret_apply]; refine le_csSup ⟨(K : ℝ) * (2 * utilityBound A u i),
      fun _ ⟨a', ha', h⟩ ↦ h ▸ (Finset.sum_le_sum fun k _ ↦ (le_abs_self _).trans
        (abs_utility_diff_traj_le hgame (ogdLbTrajectory_mem_piLpStrategySet hgame γ_seq δ_seq
          hnoise.a₁_mem lam_seq I_seq k ω) ha')).trans_eq (by simp [Nat.card_Icc])⟩
      ⟨aStar i, (mem_piLpStrategySet_iff.mp haStar) i, rfl⟩
  have hsplit : ∑ k ∈ Finset.Icc 1 K, ∫ ω, g (traj k ω) ∂ℙ = ∑ k ∈ Finset.Icc 1 K₀,
      ∫ ω, g (traj k ω) ∂ℙ + ∑ k ∈ Finset.Icc (K₀ + 1) K, ∫ ω, g (traj k ω) ∂ℙ := by
    rw [← Finset.sum_union (Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
      have := (Finset.mem_Icc.mp hx1).2; have := (Finset.mem_Icc.mp hx2).1; omega)]
    congr 1; ext k; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have h_head : -C₀ ≤ ∑ k ∈ Finset.Icc 1 K₀, ∫ ω, g (traj k ω) ∂ℙ := by
    dsimp [C₀]; rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun _ _ ↦ neg_le_of_abs_le le_rfl
  have h_tail : -(K : ℝ) * (ε / 2) ≤ ∑ k ∈ Finset.Icc (K₀ + 1) K, ∫ ω, g (traj k ω) ∂ℙ := by
    have hcard : ((Finset.Icc (K₀ + 1) K).card : ℝ) ≤ (K : ℝ) := by
      simp only [Nat.card_Icc]; exact_mod_cast (by omega : K + 1 - (K₀ + 1) ≤ K)
    calc -(K : ℝ) * (ε / 2) ≤ ((Finset.Icc (K₀ + 1) K).card : ℝ) * (-(ε / 2)) := by nlinarith
      _ = ∑ _k ∈ Finset.Icc (K₀ + 1) K, -(ε / 2) := by simp
      _ ≤ ∑ k ∈ Finset.Icc (K₀ + 1) K, ∫ ω, g (traj k ω) ∂ℙ := Finset.sum_le_sum fun k hk ↦ by
          have hdk := hK₀ k (by have := (Finset.mem_Icc.mp hk).1; omega)
          rw [Real.dist_eq, sub_zero, abs_lt] at hdk; exact hdk.1.le
  have hC₀_lt : C₀ < (K : ℝ) * (ε / 2) := by
    have : 2 * C₀ / ε < (K : ℝ) := hK₂.trans_le (Nat.cast_le.mpr (by omega))
    rw [div_lt_iff₀ hε] at this; linarith
  have h_low : -ε < (∫ ω, cumRegret A u (fun k ↦ traj k ω) i K ∂ℙ) / (K : ℝ) :=
    (lt_div_iff₀ hK_pos).mpr (by linarith)
  rw [Real.dist_eq, sub_zero, abs_lt]; exact ⟨h_low, (hK₁ K (by omega)).trans_lt (half_lt_self hε)⟩

end Corollary1Poly

/-- Remark 1 (`b = 3 / 4`, `c = 1 / 4`) eventual upper bound:
`∫ ω, cumRegret ... i K ∂ℙ ≤ C * (K : ℝ) ^ (3 / 4 : ℝ)`. -/
theorem corollary1_expected_cumRegret_three_quarters_eventually_le
    (hgame : IsConcaveLipschitzGame A c₀ r L u)
    (hnoise : IsLossyBanditNoise ℙ A p a₁ lam_seq I_seq) {δ₁ : ℝ} (hδ1_pos : 0 < δ₁)
    (hδ1_lt : ∀ j, δ₁ < r j) (hγ : ∀ i k ω, γ_seq i k ω = 1 / ((k : ℝ) ^ (3 / 4 : ℝ) * p i))
    (hδ : ∀ k, δ_seq k = δ₁ * (k : ℝ) ^ (-(1 / 4 : ℝ))) (i : Fin N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ K : ℕ in atTop, ∫ ω, cumRegret A u
        (fun k ↦ ogdLbTrajectory A c₀ r u γ_seq δ_seq a₁ lam_seq I_seq k ω) i K ∂ℙ ≤
      C * (K : ℝ) ^ (3 / 4 : ℝ) := by
  have h := corollary1_expected_cumRegret_eventually_le hgame hnoise (b := 3 / 4) (c := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hδ1_pos hδ1_lt hγ hδ i
  rwa [show max (3 / 4 : ℝ) (max (1 - 1 / 4) (1 - 3 / 4 + 2 * (1 / 4))) =
    (3 / 4 : ℝ) by norm_num] at h

/-- Remark 1 (`b = 3 / 4`, `c = 1 / 4`) positive-part `=O[atTop]` bound:
`max 0 (𝔼[Reg^{(i)}(K)]) = O(K ^ (3 / 4))`. -/
theorem corollary1_expected_cumRegret_posPart_three_quarters
    (hgame : IsConcaveLipschitzGame A c₀ r L u)
    (hnoise : IsLossyBanditNoise ℙ A p a₁ lam_seq I_seq) {δ₁ : ℝ} (hδ1_pos : 0 < δ₁)
    (hδ1_lt : ∀ j, δ₁ < r j) (hγ : ∀ i k ω, γ_seq i k ω = 1 / ((k : ℝ) ^ (3 / 4 : ℝ) * p i))
    (hδ : ∀ k, δ_seq k = δ₁ * (k : ℝ) ^ (-(1 / 4 : ℝ))) (i : Fin N) :
    (fun K : ℕ ↦ max 0 (∫ ω, cumRegret A u
      (fun k ↦ ogdLbTrajectory A c₀ r u γ_seq δ_seq a₁ lam_seq I_seq k ω) i K ∂ℙ))
      =O[atTop] (fun K : ℕ ↦ (K : ℝ) ^ (3 / 4 : ℝ)) := by
  have h := corollary1_expected_cumRegret_posPart_isBigO hgame hnoise (b := 3 / 4) (c := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hδ1_pos hδ1_lt hγ hδ i
  rwa [show max (3 / 4 : ℝ) (max (1 - 1 / 4) (1 - 3 / 4 + 2 * (1 / 4))) =
    (3 / 4 : ℝ) by norm_num] at h

end Corollary1

end Papers.arxiv_2205_06968
