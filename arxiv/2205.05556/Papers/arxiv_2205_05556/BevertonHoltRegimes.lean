module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huy Huy, Peter E. Kloeden, Christian
   Pötzsche, "Forward and Pullback Dynamics of Nonautonomous Integrodifference Equations: Basic
   Constructions", arXiv:2205.05556 (v1), https://arxiv.org/abs/2205.05556, DOI:
   https://doi.org/10.1007/s10884-020-09887-8. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_05556.BevertonHoltStep

/-!
# Two-Regime Nonautonomous Beverton–Holt Equation: Pullback vs. Forward Regimes

Pullback core fibres, pullback attractor verification, star limit set
$\omega_{\mathcal{A}}^\star$, forward attractor dichotomy across all five parameter regimes, and
discrepancy counterexamples for the two-regime Beverton–Holt equation of `arXiv:2205.05556v1`
under standard Lean axioms.

## Main declarations

* **Pullback Attractor, Envelope Monotonicity & $\omega_{\mathcal{A}}^\star$**:
  `pullbackCoreFibre_stepBevertonHolt_of_le_one`, `pullbackCoreFibre_stepBevertonHolt_of_one_lt`,
  `strictAnti_upper_stepBevertonHolt_pba3`, `strictMono_upper_stepBevertonHolt_pba4`,
  `antitone_upper_stepBevertonHolt_pba5`, `isPullbackAttractor_stepBevertonHolt`,
  `forwardStarOmega_stepBevertonHolt_of_le_one`, `forwardStarOmega_stepBevertonHolt_of_one_lt`.
* **Five Parameter Regimes & Refutations**:
  `isForwardAttractor_pullbackCore_stepBevertonHolt_iff`,
  `stepBevertonHolt_regime_le_one_le_one`, `stepBevertonHolt_regime_le_one_lt_one`,
  `stepBevertonHolt_regime_gt_one_le_one`, `stepBevertonHolt_regime_gt_one_lt`,
  `stepBevertonHolt_regime_gt_one_ge`, `stepBevertonHolt_omegaMinus_ne_zero_of_le_one_lt`,
  `stepBevertonHolt_omegaMinus_ne_Icc_alphaMinus_of_lt`,
  `stepBevertonHolt_fibreLimitSet_ne_at_zero_image`,
  `stepBevertonHolt_fibreLimitSet_ne_Icc_alphaPlus_add_one`.

## Source correspondence

* `ForwardPullbackDynamics.tex` (Section 4.2, L1122–1146):
  Example 4.20, figures `pba1.pdf`, `pba3.pdf`, `pba4.pdf`,
  `pba5.pdf`, and the five-regime parameter table.

## Formalization Notes

* **Example 4.20 table & prose (L1126, L1128, L1138, L1143)**: Since every forward trajectory from
  $\tau \in \mathbb{Z}$ enters the autonomous $\alpha_+$-regime at time $0$,
  $\Omega_{\mathcal{A}}(\tau) = \omega_{\mathcal{A}}^- = \omega_{\mathcal{A}}^+ =
  [0, \max\{0, \alpha_+ - 1\}]$ across all $0 < \alpha_-, \alpha_+$; the source's alternative
  expressions for $\Omega_{\mathcal{A}}(\tau)$ (`L1126`, `L1128`) and $\omega_{\mathcal{A}}^-$
  (`L1138`, `L1143`) are refuted in `stepBevertonHolt_fibreLimitSet_ne_at_zero_image`,
  `stepBevertonHolt_fibreLimitSet_ne_Icc_alphaPlus_add_one`,
  `stepBevertonHolt_omegaMinus_ne_zero_of_le_one_lt`, and
  `stepBevertonHolt_omegaMinus_ne_Icc_alphaMinus_of_lt`.
-/

public section

namespace Papers.arxiv_2205_05556

open Set Filter Topology Bornology
open scoped NNReal ENNReal

/-! ### Pullback core, figures `pba1`/`pba3`/`pba4`/`pba5`, and star limit set -/

section PullbackAndStarOmega

private lemma iInter_Icc_of_antitone_tendsto {b : ℕ → ℝ} {L : ℝ} (hanti : Antitone b)
    (hL : Tendsto b atTop (𝓝 L)) :
    (⋂ s : ℕ, Set.Icc 0 (b s)) = Set.Icc 0 L := by
  ext x; simp only [mem_iInter, mem_Icc]
  exact ⟨fun hx ↦ ⟨(hx 0).1, ge_of_tendsto' hL fun s ↦ (hx s).2⟩,
    fun ⟨hx0, hxL⟩ s ↦ ⟨hx0, hxL.trans (hanti.le_of_tendsto hL s)⟩⟩

private lemma hausdorffESemidist_subset_Icc_le {D : Set ℝ} {b c : ℝ} (hc : 0 ≤ c)
    (hD : D ⊆ Set.Icc 0 b) :
    Metric.hausdorffESemidist D (Set.Icc 0 c) ≤ ENNReal.ofReal |b - c| := by
  refine Metric.hausdorffESemidist_le_iff.mpr fun x hx ↦ ?_
  obtain ⟨hx0, hxb⟩ := hD hx
  have hmem : min x c ∈ Set.Icc 0 c := ⟨le_min hx0 hc, min_le_right _ _⟩
  refine (Metric.infEDist_le_edist_of_mem hmem).trans ?_
  rw [edist_dist, Real.dist_eq]; refine ENNReal.ofReal_le_ofReal ?_
  rcases le_or_gt x c with hxc | hcx
  · rw [min_eq_left hxc, sub_self, abs_zero]; exact abs_nonneg _
  · rw [min_eq_right hcx.le, abs_of_pos (sub_pos.mpr hcx)]
    exact (sub_le_sub_right hxb c).trans (le_abs_self _)

private noncomputable def coreEndpoint (αMinus αPlus : ℝ) (t : ℤ) : ℝ :=
  if αMinus ≤ 1 then 0
  else if t ≤ 0 then αMinus - 1
  else genSol (stepBevertonHoltRhs αMinus αPlus) t 0 (αMinus - 1)

private lemma coreEndpoint_nonneg {αMinus αPlus : ℝ} (hMinus : 0 < αMinus) (hPlus : 0 < αPlus)
    (t : ℤ) : 0 ≤ coreEndpoint αMinus αPlus t := by
  dsimp [coreEndpoint]; split_ifs
  · exact le_rfl
  · linarith
  · exact genSol_stepBevertonHoltRhs_nonneg hMinus hPlus (by omega) (by linarith)

private lemma tendsto_pullback_endpoint {αMinus αPlus : ℝ} (hMinus : 0 < αMinus)
    (hPlus : 0 < αPlus) (τ : ℤ) :
    Tendsto (fun s : ℕ ↦
      genSol (stepBevertonHoltRhs αMinus αPlus) τ (τ - s) (max αMinus αPlus + 1)) atTop
      (𝓝 (coreEndpoint αMinus αPlus τ)) := by
  let M := max αMinus αPlus + 1
  have hM : 0 < M := by dsimp [M]; linarith [le_max_left αMinus αPlus]
  by_cases hτ : τ ≤ 0
  · have htarget : coreEndpoint αMinus αPlus τ = max 0 (αMinus - 1) := by
      dsimp [coreEndpoint]; split_ifs
      · exact (max_eq_left (by linarith)).symm
      · exact (max_eq_right (by linarith)).symm
    rw [htarget]
    exact tendsto_genSol_stepBevertonHoltRhs_pullback_nonpos hMinus hτ hM
  · have hτ_pos : 0 < τ := not_le.mp hτ
    let s₀ : ℕ := τ.toNat
    rw [← tendsto_add_atTop_iff_nat s₀]
    have hcont : ContinuousOn (genSol (stepBevertonHoltRhs αMinus αPlus) τ 0) (Set.Ici 0) :=
      continuousOn_genSol isDiscreteInterval_univ (U := fun _ ↦ Set.Ici (0 : ℝ))
        (fun t _ ↦ by
          have hEq : stepBevertonHoltRhs αMinus αPlus t =
              fun v ↦ stepBevertonHoltCoeff αMinus αPlus t * v / (1 + v) := by ext; simp
          rw [hEq]
          exact (continuousOn_const.mul continuousOn_id).div
            (continuousOn_const.add continuousOn_id) fun x hx ↦ by
              dsimp; linarith [mem_Ici.mp hx])
        (fun t _ _ hx ↦ (stepBevertonHolt_one_step_mem hMinus hPlus t hx).1)
        trivial trivial hτ_pos.le
    have hlim0 : Tendsto (fun k : ℕ ↦ genSol (stepBevertonHoltRhs αMinus αPlus) 0 (-(k : ℤ)) M)
        atTop (𝓝 (max 0 (αMinus - 1))) :=
      (tendsto_genSol_stepBevertonHoltRhs_pullback_nonpos (αPlus := αPlus) hMinus le_rfl hM).congr
        fun k ↦ by simp
    have hcomp := (hcont.continuousWithinAt (le_max_left 0 (αMinus - 1))).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim0
        (Eventually.of_forall fun k ↦
          genSol_stepBevertonHoltRhs_nonneg hMinus hPlus (by omega) hM.le))
    have htarget : genSol (stepBevertonHoltRhs αMinus αPlus) τ 0 (max 0 (αMinus - 1)) =
        coreEndpoint αMinus αPlus τ := by
      dsimp [coreEndpoint]; split_ifs with h1
      · rw [max_eq_left (by linarith), genSol_stepBevertonHoltRhs_zero]
      · rw [max_eq_right (by linarith)]
    rw [← htarget]; refine hcomp.congr fun k ↦ ?_
    change genSol (stepBevertonHoltRhs αMinus αPlus) τ 0
        (genSol (stepBevertonHoltRhs αMinus αPlus) 0 (-(k : ℤ)) M) =
      genSol (stepBevertonHoltRhs αMinus αPlus) τ (τ - ((k + s₀ : ℕ) : ℤ)) M
    have hsub : τ - ((k + s₀ : ℕ) : ℤ) = -(k : ℤ) := by dsimp [s₀]; omega
    rw [hsub]
    exact genSol_process (stepBevertonHoltRhs αMinus αPlus) (by omega) hτ_pos.le M

private lemma pullbackCoreFibre_eq_Icc_coreEndpoint {αMinus αPlus : ℝ} (hMinus : 0 < αMinus)
    (hPlus : 0 < αPlus) (τ : ℤ) :
    pullbackCoreFibre (stepBevertonHoltRhs αMinus αPlus)
      (stepBevertonHoltAbsorbing αMinus αPlus) τ = Set.Icc 0 (coreEndpoint αMinus αPlus τ) := by
  let M : ℝ := max αMinus αPlus + 1
  have hM : 0 < M := by dsimp [M]; linarith [le_max_left αMinus αPlus]
  rw [pullbackCoreFibre_def]
  have hEq : ∀ s : ℕ, genSol (stepBevertonHoltRhs αMinus αPlus) τ (τ - s) ''
      nonautFibre (stepBevertonHoltAbsorbing αMinus αPlus) (τ - s) =
      Set.Icc 0 (genSol (stepBevertonHoltRhs αMinus αPlus) τ (τ - s) M) := fun s ↦ by
    rw [nonautFibre_stepBevertonHoltAbsorbing]
    exact image_genSol_stepBevertonHoltRhs_Icc hMinus hPlus (by omega) hM.le
  simp_rw [hEq]
  refine iInter_Icc_of_antitone_tendsto (antitone_nat_of_succ_le fun s ↦ ?_)
    (tendsto_pullback_endpoint hMinus hPlus τ)
  have hmem : genSol (stepBevertonHoltRhs αMinus αPlus) τ (τ - ((s + 1 : ℕ) : ℤ)) M ∈
      Set.Icc 0 (genSol (stepBevertonHoltRhs αMinus αPlus) τ (τ - s) M) := by
    rw [← hEq s, ← genSol_process (stepBevertonHoltRhs αMinus αPlus)
      (τ := τ - ((s + 1 : ℕ) : ℤ)) (s := τ - s) (t := τ) (by omega) (by omega) M]
    refine ⟨_, ?_, rfl⟩
    rw [show τ - (s : ℤ) = (τ - ((s + 1 : ℕ) : ℤ)) + 1 by omega,
      genSol_succ_of_le _ (by omega), genSol_self, nonautFibre_stepBevertonHoltAbsorbing]
    exact stepBevertonHolt_one_step_mem hMinus hPlus _ hM.le
  exact hmem.2

/-- Pullback core fibre $\mathcal{A}^\star(t) = \{0\}$ for all $t \in \mathbb{Z}$ when
$\alpha_- \le 1$. -/
theorem pullbackCoreFibre_stepBevertonHolt_of_le_one {αMinus αPlus : ℝ} (hMinus : 0 < αMinus)
    (hPlus : 0 < αPlus) (hMinus_le : αMinus ≤ 1) (t : ℤ) :
    pullbackCoreFibre (stepBevertonHoltRhs αMinus αPlus)
      (stepBevertonHoltAbsorbing αMinus αPlus) t = {0} := by
  rw [pullbackCoreFibre_eq_Icc_coreEndpoint hMinus hPlus t]; simp [coreEndpoint, hMinus_le]

/-- Pullback core fibre $\mathcal{A}^\star(t)$ when $1 < \alpha_-$: $[0, \alpha_- - 1]$ for
$t \le 0$ and $[0, \varphi(t; 0, \alpha_- - 1)]$ for $0 < t$. -/
theorem pullbackCoreFibre_stepBevertonHolt_of_one_lt {αMinus αPlus : ℝ} (hMinus : 1 < αMinus)
    (hPlus : 0 < αPlus) (t : ℤ) :
    pullbackCoreFibre (stepBevertonHoltRhs αMinus αPlus)
      (stepBevertonHoltAbsorbing αMinus αPlus) t =
      if t ≤ 0 then Set.Icc 0 (αMinus - 1)
      else Set.Icc 0 (genSol (stepBevertonHoltRhs αMinus αPlus) t 0 (αMinus - 1)) := by
  rw [pullbackCoreFibre_eq_Icc_coreEndpoint (zero_lt_one.trans hMinus) hPlus t]
  simp only [coreEndpoint, not_le.mpr hMinus, ↓reduceIte]
  split_ifs <;> rfl

/-- Strict decay of the positive-time upper envelope $n \mapsto \varphi(n; 0, \alpha_- - 1)$ when
$\alpha_+ \le 1 < \alpha_-$. -/
theorem strictAnti_upper_stepBevertonHolt_pba3 {αMinus αPlus : ℝ} (hMinus : 1 < αMinus)
    (hPlus : 0 < αPlus) (hPlus_le : αPlus ≤ 1) :
    StrictAnti (fun n : ℕ ↦ genSol (stepBevertonHoltRhs αMinus αPlus) n 0 (αMinus - 1)) := by
  refine strictAnti_nat_of_succ_lt fun n ↦ ?_
  let v := genSol (stepBevertonHoltRhs αMinus αPlus) n 0 (αMinus - 1)
  have hv : 0 < v := genSol_stepBevertonHoltRhs_pos (zero_lt_one.trans hMinus) hPlus
    (Nat.cast_nonneg n) (by linarith)
  rw [Nat.cast_succ, genSol_succ_of_le _ (Nat.cast_nonneg n), stepBevertonHoltRhs_apply,
    stepBevertonHoltCoeff_of_nonneg _ _ (Nat.cast_nonneg n)]
  change αPlus * v / (1 + v) < v; rw [div_lt_iff₀ (by linarith)]; nlinarith

/-- Strict growth of the positive-time upper envelope $n \mapsto \varphi(n; 0, \alpha_- - 1)$ when
$1 < \alpha_- < \alpha_+$. -/
theorem strictMono_upper_stepBevertonHolt_pba4 {αMinus αPlus : ℝ} (hMinus : 1 < αMinus)
    (hLt : αMinus < αPlus) :
    StrictMono (fun n : ℕ ↦ genSol (stepBevertonHoltRhs αMinus αPlus) n 0 (αMinus - 1)) := by
  have hPlus : 0 < αPlus := by linarith
  have hbound : ∀ n : ℕ,
      genSol (stepBevertonHoltRhs αMinus αPlus) n 0 (αMinus - 1) < αPlus - 1 := fun n ↦ by
    induction n with
    | zero => simpa using sub_lt_sub_right hLt 1
    | succ n ih =>
      let v := genSol (stepBevertonHoltRhs αMinus αPlus) n 0 (αMinus - 1)
      have hv : 0 ≤ v := genSol_stepBevertonHoltRhs_nonneg (zero_lt_one.trans hMinus) hPlus
        (Nat.cast_nonneg n) (by linarith)
      rw [Nat.cast_succ, genSol_succ_of_le _ (Nat.cast_nonneg n), stepBevertonHoltRhs_apply,
        stepBevertonHoltCoeff_of_nonneg _ _ (Nat.cast_nonneg n)]
      change αPlus * v / (1 + v) < αPlus - 1; rw [div_lt_iff₀ (by linarith)]; nlinarith
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  let v := genSol (stepBevertonHoltRhs αMinus αPlus) n 0 (αMinus - 1)
  have hv : 0 < v := genSol_stepBevertonHoltRhs_pos (zero_lt_one.trans hMinus) hPlus
    (Nat.cast_nonneg n) (by linarith)
  have := hbound n
  rw [Nat.cast_succ, genSol_succ_of_le _ (Nat.cast_nonneg n), stepBevertonHoltRhs_apply,
    stepBevertonHoltCoeff_of_nonneg _ _ (Nat.cast_nonneg n)]
  change v < αPlus * v / (1 + v); rw [lt_div_iff₀ (by linarith)]; nlinarith

/-- Nonincreasing positive-time upper envelope $n \mapsto \varphi(n; 0, \alpha_- - 1)$ when
$1 < \alpha_+ \le \alpha_-$. -/
theorem antitone_upper_stepBevertonHolt_pba5 {αMinus αPlus : ℝ} (hPlus : 1 < αPlus)
    (hLe : αPlus ≤ αMinus) :
    Antitone (fun n : ℕ ↦ genSol (stepBevertonHoltRhs αMinus αPlus) n 0 (αMinus - 1)) := by
  have hlow : ∀ n : ℕ,
      αPlus - 1 ≤ genSol (stepBevertonHoltRhs αMinus αPlus) n 0 (αMinus - 1) := fun n ↦ by
    induction n with
    | zero => simpa using sub_le_sub_right hLe 1
    | succ n ih =>
      let v := genSol (stepBevertonHoltRhs αMinus αPlus) n 0 (αMinus - 1)
      have : 0 ≤ v := by linarith
      rw [Nat.cast_succ, genSol_succ_of_le _ (Nat.cast_nonneg n), stepBevertonHoltRhs_apply,
        stepBevertonHoltCoeff_of_nonneg _ _ (Nat.cast_nonneg n)]
      change αPlus - 1 ≤ αPlus * v / (1 + v); rw [le_div_iff₀ (by linarith)]; nlinarith
  refine antitone_nat_of_succ_le fun n ↦ ?_
  let v := genSol (stepBevertonHoltRhs αMinus αPlus) n 0 (αMinus - 1)
  have := hlow n
  rw [Nat.cast_succ, genSol_succ_of_le _ (Nat.cast_nonneg n), stepBevertonHoltRhs_apply,
    stepBevertonHoltCoeff_of_nonneg _ _ (Nat.cast_nonneg n)]
  change αPlus * v / (1 + v) ≤ v; rw [div_le_iff₀ (by linarith)]; nlinarith

private lemma coreEndpoint_succ {αMinus αPlus : ℝ} (hMinus : 0 < αMinus) (t : ℤ) :
    stepBevertonHoltRhs αMinus αPlus t (coreEndpoint αMinus αPlus t) =
      coreEndpoint αMinus αPlus (t + 1) := by
  dsimp [coreEndpoint]
  split_ifs with h1 h2 h3
  · simp
  · rw [stepBevertonHoltRhs_apply, stepBevertonHoltCoeff_of_lt _ _ (by omega)]
    rw [show 1 + (αMinus - 1) = αMinus by ring, mul_div_cancel_left₀ _ hMinus.ne']
  · have ht0 : t = 0 := by omega
    subst ht0
    rw [genSol_succ_of_le (stepBevertonHoltRhs αMinus αPlus) le_rfl, genSol_self]
  · omega
  · exact (genSol_succ_of_le (stepBevertonHoltRhs αMinus αPlus) (by omega) _).symm

private lemma isInvariant_pullbackCore_stepBevertonHolt {αMinus αPlus : ℝ} (hMinus : 0 < αMinus)
    (hPlus : 0 < αPlus) :
    IsInvariant Set.univ (stepBevertonHoltRhs αMinus αPlus)
      (pullbackCore Set.univ (stepBevertonHoltRhs αMinus αPlus)
        (stepBevertonHoltAbsorbing αMinus αPlus)) := by
  rw [isInvariant_iff]; intro t _
  rw [nonautFibre_pullbackCore trivial, nonautFibre_pullbackCore trivial,
    pullbackCoreFibre_eq_Icc_coreEndpoint hMinus hPlus t,
    pullbackCoreFibre_eq_Icc_coreEndpoint hMinus hPlus (t + 1),
    image_stepBevertonHoltRhs_Icc hMinus hPlus t (coreEndpoint_nonneg hMinus hPlus t),
    coreEndpoint_succ hMinus t]

/-- For all $0 < \alpha_-, \alpha_+$, the pullback core $\mathcal{A}^\star$ is the pullback
attractor on $\mathbb{Z} \times \mathbb{R}_+$. -/
theorem isPullbackAttractor_stepBevertonHolt {αMinus αPlus : ℝ} (hMinus : 0 < αMinus)
    (hPlus : 0 < αPlus) :
    IsPullbackAttractor Set.univ (fun _ ↦ Set.Ici 0) (stepBevertonHoltRhs αMinus αPlus)
      (pullbackCore Set.univ (stepBevertonHoltRhs αMinus αPlus)
        (stepBevertonHoltAbsorbing αMinus αPlus)) := by
  let F := stepBevertonHoltRhs αMinus αPlus
  let M := max αMinus αPlus + 1
  have hM0 : 0 ≤ M := by dsimp [M]; linarith [le_max_left αMinus αPlus]
  rw [isPullbackAttractor_iff]
  refine ⟨subset_extDomain_iff.mpr ⟨fun _ _ ↦ trivial, fun t _ _ hx ↦ ?_⟩, ?_, ?_,
    isInvariant_pullbackCore_stepBevertonHolt hMinus hPlus, ?_⟩
  · rw [nonautFibre_pullbackCore trivial, pullbackCoreFibre_eq_Icc_coreEndpoint hMinus hPlus t]
      at hx
    exact hx.1
  · rw [isFibreNonempty_iff]; intro t _
    rw [nonautFibre_pullbackCore trivial, pullbackCoreFibre_eq_Icc_coreEndpoint hMinus hPlus t]
    exact ⟨0, le_rfl, coreEndpoint_nonneg hMinus hPlus t⟩
  · rw [isFibreCompact_iff]; intro t _
    rw [nonautFibre_pullbackCore trivial, pullbackCoreFibre_eq_Icc_coreEndpoint hMinus hPlus t]
    exact isCompact_Icc
  · intro ℬ hℬ _; rw [pullbackAttracts_iff]; intro τ _
    rw [nonautFibre_pullbackCore trivial, pullbackCoreFibre_eq_Icc_coreEndpoint hMinus hPlus τ,
      ← tendsto_add_atTop_iff_nat 1]
    have hlim : Tendsto (fun k : ℕ ↦ ENNReal.ofReal
        |genSol F τ (τ - k) M - coreEndpoint αMinus αPlus τ|) atTop (𝓝 0) := by
      have h0 : Tendsto (fun k : ℕ ↦ |genSol F τ (τ - k) M - coreEndpoint αMinus αPlus τ|)
          atTop (𝓝 0) := by
        simpa only [Real.norm_eq_abs] using tendsto_zero_iff_norm_tendsto_zero.mp
          (tendsto_sub_nhds_zero_iff.mpr (tendsto_pullback_endpoint hMinus hPlus τ))
      have h1 := (ENNReal.continuous_ofReal.tendsto 0).comp h0
      rwa [ENNReal.ofReal_zero] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ ↦ bot_le) (Eventually.of_forall fun k ↦ ?_)
    refine hausdorffESemidist_subset_Icc_le (coreEndpoint_nonneg hMinus hPlus τ) ?_
    rintro _ ⟨v, hv, rfl⟩
    have hv0 : 0 ≤ v := (mem_extDomain_iff.mp (hℬ (mem_nonautFibre_iff.mp hv))).2
    have hstep : genSol F (τ - k) (τ - ((k + 1 : ℕ) : ℤ)) v ∈ Set.Icc 0 M := by
      rw [show τ - (k : ℤ) = (τ - ((k + 1 : ℕ) : ℤ)) + 1 by push_cast; ring,
        genSol_succ_of_le _ (by omega), genSol_self]
      exact stepBevertonHolt_one_step_mem hMinus hPlus _ hv0
    rw [← genSol_process F (τ := τ - ((k + 1 : ℕ) : ℤ)) (s := τ - k) (t := τ)
      (by omega) (by omega) v, ← image_genSol_stepBevertonHoltRhs_Icc hMinus hPlus (by omega) hM0]
    exact ⟨_, hstep, rfl⟩

/-- When $\alpha_- \le 1$, $\omega_{\mathcal{A}}^\star = \{0\}$. -/
theorem forwardStarOmega_stepBevertonHolt_of_le_one {αMinus αPlus : ℝ} (hMinus : 0 < αMinus)
    (hPlus : 0 < αPlus) (hMinus_le : αMinus ≤ 1) :
    forwardStarOmega (stepBevertonHoltRhs αMinus αPlus)
      (stepBevertonHoltAbsorbing αMinus αPlus) = {0} := by
  rw [forwardStarOmega_def]
  have hfib : ∀ τ : ℤ, closure (⋃ s : ℕ,
      genSol (stepBevertonHoltRhs αMinus αPlus) (τ + s) τ ''
        pullbackCoreFibre (stepBevertonHoltRhs αMinus αPlus)
          (stepBevertonHoltAbsorbing αMinus αPlus) τ) = {0} := fun τ ↦ by
    rw [pullbackCoreFibre_stepBevertonHolt_of_le_one hMinus hPlus hMinus_le τ]
    have hU : (⋃ s : ℕ, genSol (stepBevertonHoltRhs αMinus αPlus) (τ + s) τ '' ({0} : Set ℝ)) =
        {0} := by
      ext x
      simp only [mem_iUnion, image_singleton, genSol_stepBevertonHoltRhs_zero, mem_singleton_iff,
        exists_const]
    rw [hU, closure_singleton]
  simp_rw [hfib, iInter_const]

/-- When $1 < \alpha_-$, $\omega_{\mathcal{A}}^\star = [0, \max\{0, \alpha_+ - 1\}]$. -/
theorem forwardStarOmega_stepBevertonHolt_of_one_lt {αMinus αPlus : ℝ} (hMinus : 1 < αMinus)
    (hPlus : 0 < αPlus) :
    forwardStarOmega (stepBevertonHoltRhs αMinus αPlus)
      (stepBevertonHoltAbsorbing αMinus αPlus) = Set.Icc 0 (max 0 (αPlus - 1)) := by
  have hMinus0 : 0 < αMinus := zero_lt_one.trans hMinus
  have hinv := isInvariant_pullbackCore_stepBevertonHolt hMinus0 hPlus
  have hEndLim : Tendsto (fun n : ℕ ↦ coreEndpoint αMinus αPlus n) atTop
      (𝓝 (max 0 (αPlus - 1))) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    refine (tendsto_genSol_stepBevertonHoltRhs_atTop hMinus0 hPlus 0
      (show 0 < αMinus - 1 by linarith) |>.comp (tendsto_add_atTop_nat 1)).congr fun k ↦ ?_
    change genSol (stepBevertonHoltRhs αMinus αPlus) (0 + ((k + 1 : ℕ) : ℤ)) 0 (αMinus - 1) =
      coreEndpoint αMinus αPlus ((k + 1 : ℕ) : ℤ)
    dsimp [coreEndpoint]; split_ifs <;> [linarith; omega; simp]
  rw [forwardStarOmega_def]
  have hstep : ∀ τ : ℤ, ∀ s : ℕ,
      genSol (stepBevertonHoltRhs αMinus αPlus) (τ + s) τ ''
        pullbackCoreFibre (stepBevertonHoltRhs αMinus αPlus)
          (stepBevertonHoltAbsorbing αMinus αPlus) τ =
        Set.Icc 0 (coreEndpoint αMinus αPlus (τ + s)) := fun τ s ↦ by
    rw [← nonautFibre_pullbackCore (I := Set.univ) trivial,
      hinv.image_genSol_eq isDiscreteInterval_univ trivial trivial (by omega),
      nonautFibre_pullbackCore trivial,
      pullbackCoreFibre_eq_Icc_coreEndpoint hMinus0 hPlus (τ + s)]
  simp_rw [hstep]; ext x; simp only [mem_iInter, mem_Icc]; constructor
  · intro hx
    have hx0 : 0 ≤ x := isClosed_Ici.closure_subset_iff.mpr
      (iUnion_subset fun s y (hy : y ∈ Set.Icc 0 _) ↦ hy.1) (hx 0)
    refine ⟨hx0, le_of_forall_pos_lt_add fun ε hε ↦ ?_⟩
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hEndLim (ε / 2) (half_pos hε)
    have hsub : closure (⋃ s : ℕ, Set.Icc 0 (coreEndpoint αMinus αPlus ((N : ℤ) + s))) ⊆
        Set.Icc 0 (max 0 (αPlus - 1) + ε / 2) :=
      closure_minimal (iUnion_subset fun s y (hy : y ∈ Set.Icc 0 _) ↦ by
        have h1 := (abs_lt.mp (hN (N + s) (Nat.le_add_right N s))).2
        rw [Nat.cast_add] at h1
        exact ⟨hy.1, hy.2.trans (by linarith)⟩) isClosed_Icc
    linarith [(hsub (hx N)).2]
  · rintro ⟨hx0, hxL⟩ τ
    let s₀ : ℕ := (-τ).toNat
    have h1 : Tendsto (fun k : ℕ ↦ coreEndpoint αMinus αPlus (τ + ((k + s₀ : ℕ) : ℤ)))
        atTop (𝓝 (max 0 (αPlus - 1))) :=
      (hEndLim.comp (tendsto_add_atTop_nat (τ + s₀).toNat)).congr fun k ↦ by
        dsimp [Function.comp]; congr 1; dsimp [s₀]; omega
    have hlim_min : Tendsto (fun k : ℕ ↦
        min x (coreEndpoint αMinus αPlus (τ + ((k + s₀ : ℕ) : ℤ)))) atTop (𝓝 x) := by
      have h2 := (tendsto_const_nhds (x := x)).min h1
      rwa [min_eq_left hxL] at h2
    refine mem_closure_of_tendsto hlim_min (Eventually.of_forall fun k ↦ ?_)
    exact mem_iUnion.mpr ⟨k + s₀, le_min hx0 (coreEndpoint_nonneg hMinus0 hPlus _),
      min_le_right _ _⟩

end PullbackAndStarOmega

/-! ### Forward attractor dichotomy, all five regimes, and discrepancy counterexamples -/

section RegimesAndCounterexamples

/-- When $0 < \alpha_-, \alpha_+$ and $\neg (\alpha_- \le 1 \wedge 1 < \alpha_+)$, the pullback
attractor $\mathcal{A}^\star$ is also the forward attractor. -/
theorem isForwardAttractor_pullbackCore_stepBevertonHolt_of_not_split {αMinus αPlus : ℝ}
    (hMinus : 0 < αMinus) (hPlus : 0 < αPlus) (hReg : ¬ (αMinus ≤ 1 ∧ 1 < αPlus)) :
    IsForwardAttractor Set.univ (Set.Ici 0) (stepBevertonHoltRhs αMinus αPlus)
      (pullbackCore Set.univ (stepBevertonHoltRhs αMinus αPlus)
        (stepBevertonHoltAbsorbing αMinus αPlus)) := by
  let F := stepBevertonHoltRhs αMinus αPlus
  let M := max αMinus αPlus + 1
  have hM : 0 < M := by dsimp [M]; linarith [le_max_left αMinus αPlus]
  have hpba := isPullbackAttractor_iff.mp (isPullbackAttractor_stepBevertonHolt hMinus hPlus)
  rw [isForwardAttractor_iff]
  refine ⟨fun p hp ↦ ⟨trivial, (mem_extDomain_iff.mp (hpba.1 hp)).2⟩, hpba.2.1, hpba.2.2.1,
    hpba.2.2.2.1, fun ℬ hℬ _ ↦ ?_⟩
  rw [forwardAttractsNonaut_iff]; intro τ _
  have hEndLim : Tendsto (fun k : ℕ ↦ coreEndpoint αMinus αPlus (τ + ((k + 1 : ℕ) : ℤ)))
      atTop (𝓝 (max 0 (αPlus - 1))) := by
    by_cases h1 : αMinus ≤ 1
    · have hPlus1 : αPlus ≤ 1 := not_lt.mp fun h ↦ hReg ⟨h1, h⟩
      rw [max_eq_left (by linarith)]
      have h0 : (fun k : ℕ ↦ coreEndpoint αMinus αPlus (τ + ((k + 1 : ℕ) : ℤ))) = fun _ ↦ 0 := by
        ext k; simp [coreEndpoint, h1]
      rw [h0]; exact tendsto_const_nhds
    · have h1' : 1 < αMinus := not_le.mp h1
      let K₀ : ℕ := (-τ).toNat + 1
      rw [← tendsto_add_atTop_iff_nat K₀]
      refine (tendsto_genSol_stepBevertonHoltRhs_atTop hMinus hPlus 0
        (show 0 < αMinus - 1 by linarith) |>.comp
        (tendsto_add_atTop_nat (τ + K₀ + 1).toNat)).congr fun m ↦ ?_
      change genSol F (0 + ((m + (τ + K₀ + 1).toNat : ℕ) : ℤ)) 0 (αMinus - 1) =
        coreEndpoint αMinus αPlus (τ + (((m + K₀) + 1 : ℕ) : ℤ))
      dsimp [coreEndpoint]; split_ifs with ha
      · dsimp [K₀] at ha; omega
      · rw [zero_add]; congr 1; dsimp [K₀]; omega
  rw [← tendsto_add_atTop_iff_nat 1]
  have hDiff : Tendsto (fun k : ℕ ↦ ENNReal.ofReal
      |genSol F ((τ + 1) + k) (τ + 1) M - coreEndpoint αMinus αPlus (τ + ((k + 1 : ℕ) : ℤ))|)
      atTop (𝓝 0) := by
    have hsub := (tendsto_genSol_stepBevertonHoltRhs_atTop hMinus hPlus (τ + 1) hM).sub hEndLim
    rw [sub_self] at hsub
    have h0 : Tendsto (fun k : ℕ ↦
        |genSol F ((τ + 1) + k) (τ + 1) M - coreEndpoint αMinus αPlus (τ + ((k + 1 : ℕ) : ℤ))|)
        atTop (𝓝 0) := by
      simpa only [Real.norm_eq_abs] using tendsto_zero_iff_norm_tendsto_zero.mp hsub
    have h1 := (ENNReal.continuous_ofReal.tendsto 0).comp h0
    rwa [ENNReal.ofReal_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hDiff
    (Eventually.of_forall fun _ ↦ bot_le) (Eventually.of_forall fun k ↦ ?_)
  rw [nonautFibre_pullbackCore trivial, pullbackCoreFibre_eq_Icc_coreEndpoint hMinus hPlus _]
  refine hausdorffESemidist_subset_Icc_le (coreEndpoint_nonneg hMinus hPlus _) ?_
  rintro _ ⟨v, hv, rfl⟩
  have hv0 : 0 ≤ v := (hℬ (mem_nonautFibre_iff.mp hv)).2
  have hstep : genSol F (τ + 1) τ v ∈ Set.Icc 0 M := by
    rw [genSol_succ_of_le _ le_rfl, genSol_self]
    exact stepBevertonHolt_one_step_mem hMinus hPlus τ hv0
  rw [show τ + ((k + 1 : ℕ) : ℤ) = (τ + 1) + k by push_cast; ring,
    ← genSol_process F (τ := τ) (s := τ + 1) (t := (τ + 1) + k) (by omega) (by omega) v,
    ← image_genSol_stepBevertonHoltRhs_Icc hMinus hPlus (by omega) hM.le]
  exact ⟨_, hstep, rfl⟩

/-- When $0 < \alpha_- \le 1 < \alpha_+$, the pullback attractor $\mathcal{A}^\star \equiv
\mathbb{Z} \times \{0\}$ fails to be a forward attractor. -/
theorem not_isForwardAttractor_pullbackCore_stepBevertonHolt_of_le_one_lt {αMinus αPlus : ℝ}
    (hMinus : 0 < αMinus) (hMinus_le : αMinus ≤ 1) (hPlus : 1 < αPlus) :
    ¬ IsForwardAttractor Set.univ (Set.Ici 0) (stepBevertonHoltRhs αMinus αPlus)
      (pullbackCore Set.univ (stepBevertonHoltRhs αMinus αPlus)
        (stepBevertonHoltAbsorbing αMinus αPlus)) := by
  intro hFA
  let F := stepBevertonHoltRhs αMinus αPlus
  let 𝒜 := stepBevertonHoltAbsorbing αMinus αPlus
  have hAttr := (isForwardAttractor_iff.mp hFA).2.2.2.2 𝒜
    (isForwardAbsorbing_iff.mp
      (isForwardAbsorbing_stepBevertonHoltAbsorbing hMinus (zero_lt_one.trans hPlus))).1
    (isBoundedNonaut_stepBevertonHoltAbsorbing hMinus)
  have h0 := (forwardAttractsNonaut_iff.mp hAttr) 0 trivial
  have hfib : ∀ t : ℤ, nonautFibre (pullbackCore Set.univ F 𝒜) t = {0} := fun t ↦ by
    rw [nonautFibre_pullbackCore trivial,
      pullbackCoreFibre_stepBevertonHolt_of_le_one hMinus (zero_lt_one.trans hPlus) hMinus_le t]
  let p : ℝ := αPlus - 1
  have hp_pos : 0 < p := by dsimp [p]; linarith
  have hp_mem : p ∈ nonautFibre 𝒜 0 := by
    rw [nonautFibre_stepBevertonHoltAbsorbing]
    exact ⟨hp_pos.le, by linarith [le_max_right αMinus αPlus]⟩
  have hp_fix : ∀ s : ℕ, genSol F ((0 : ℤ) + s) 0 p = p := fun s ↦ by
    induction s with
    | zero => simp
    | succ s ih =>
      rw [zero_add] at ih ⊢
      rw [Nat.cast_succ, genSol_succ_of_le _ (Nat.cast_nonneg s), ih]
      dsimp only [F]
      rw [stepBevertonHoltRhs_apply, stepBevertonHoltCoeff_of_nonneg _ _ (Nat.cast_nonneg s),
        show 1 + p = αPlus by dsimp [p]; ring,
        mul_div_cancel_left₀ _ (zero_lt_one.trans hPlus).ne']
  have hge : ∀ s : ℕ, ENNReal.ofReal p ≤
      Metric.hausdorffESemidist (genSol F ((0 : ℤ) + s) 0 '' nonautFibre 𝒜 0)
        (nonautFibre (pullbackCore Set.univ F 𝒜) ((0 : ℤ) + s)) := fun s ↦ by
    rw [hfib]
    have hmem : p ∈ genSol F ((0 : ℤ) + s) 0 '' nonautFibre 𝒜 0 := ⟨p, hp_mem, hp_fix s⟩
    have h1 := Metric.infEDist_le_hausdorffESemidist hmem (t := ({0} : Set ℝ))
    simpa [Metric.infEDist_singleton, edist_dist, Real.dist_eq, abs_of_pos hp_pos] using h1
  obtain ⟨N, hN⟩ := ENNReal.tendsto_atTop_zero.mp h0 (ENNReal.ofReal (p / 2))
    (ENNReal.ofReal_pos.mpr (half_pos hp_pos))
  have hle := (hge N).trans (hN N le_rfl)
  rw [ENNReal.ofReal_le_ofReal_iff (half_pos hp_pos).le] at hle; linarith

/-- Necessary and sufficient parameter condition for $\mathcal{A}^\star$ to be the forward
attractor of the two-regime Beverton–Holt equation. -/
theorem isForwardAttractor_pullbackCore_stepBevertonHolt_iff {αMinus αPlus : ℝ}
    (hMinus : 0 < αMinus) (hPlus : 0 < αPlus) :
    IsForwardAttractor Set.univ (Set.Ici 0) (stepBevertonHoltRhs αMinus αPlus)
      (pullbackCore Set.univ (stepBevertonHoltRhs αMinus αPlus)
        (stepBevertonHoltAbsorbing αMinus αPlus)) ↔ ¬ (αMinus ≤ 1 ∧ 1 < αPlus) :=
  ⟨fun h ⟨h1, h2⟩ ↦ not_isForwardAttractor_pullbackCore_stepBevertonHolt_of_le_one_lt hMinus h1 h2
    h, isForwardAttractor_pullbackCore_stepBevertonHolt_of_not_split hMinus hPlus⟩

/-- For $0 < \alpha_-, \alpha_+ \le 1$, $\omega_{\mathcal{A}}^\star =
\omega_{\mathcal{A}}^- = \omega_{\mathcal{A}}^+ = \{0\}$ and $\mathcal{A}^\star$ is the forward
attractor. -/
theorem stepBevertonHolt_regime_le_one_le_one {αMinus αPlus : ℝ} (hMinus : 0 < αMinus)
    (hPlus : 0 < αPlus) (hMinus_le : αMinus ≤ 1) (hPlus_le : αPlus ≤ 1) :
    let F := stepBevertonHoltRhs αMinus αPlus
    let 𝒜 := stepBevertonHoltAbsorbing αMinus αPlus
    forwardStarOmega F 𝒜 = {0} ∧ forwardOmegaMinus Set.univ F 𝒜 = {0} ∧
      forwardOmegaPlus Set.univ F 𝒜 = {0} ∧
      IsForwardAttractor Set.univ (Set.Ici 0) F (pullbackCore Set.univ F 𝒜) := by
  intro F 𝒜; have hmax : max 0 (αPlus - 1) = 0 := max_eq_left (by linarith)
  exact ⟨forwardStarOmega_stepBevertonHolt_of_le_one hMinus hPlus hMinus_le,
    by simp [F, 𝒜, forwardOmegaMinus_stepBevertonHolt hMinus hPlus, hmax],
    by simp [F, 𝒜, forwardOmegaPlus_stepBevertonHolt hMinus hPlus, hmax],
    isForwardAttractor_pullbackCore_stepBevertonHolt_of_not_split hMinus hPlus
      fun ⟨_, h⟩ ↦ not_lt_of_ge hPlus_le h⟩

/-- For $0 < \alpha_- \le 1 < \alpha_+$, $\omega_{\mathcal{A}}^\star = \{0\}$,
$\omega_{\mathcal{A}}^- = \omega_{\mathcal{A}}^+ = [0, \alpha_+ - 1]$, and $\mathcal{A}^\star$ is
not a forward attractor. -/
theorem stepBevertonHolt_regime_le_one_lt_one {αMinus αPlus : ℝ} (hMinus : 0 < αMinus)
    (hMinus_le : αMinus ≤ 1) (hPlus : 1 < αPlus) :
    let F := stepBevertonHoltRhs αMinus αPlus
    let 𝒜 := stepBevertonHoltAbsorbing αMinus αPlus
    forwardStarOmega F 𝒜 = {0} ∧
      forwardOmegaMinus Set.univ F 𝒜 = Set.Icc 0 (αPlus - 1) ∧
      forwardOmegaPlus Set.univ F 𝒜 = Set.Icc 0 (αPlus - 1) ∧
      ¬ IsForwardAttractor Set.univ (Set.Ici 0) F (pullbackCore Set.univ F 𝒜) := by
  intro F 𝒜; have hPlus0 := zero_lt_one.trans hPlus
  have hmax : max 0 (αPlus - 1) = αPlus - 1 := max_eq_right (by linarith)
  exact ⟨forwardStarOmega_stepBevertonHolt_of_le_one hMinus hPlus0 hMinus_le,
    by rw [forwardOmegaMinus_stepBevertonHolt hMinus hPlus0, hmax],
    by rw [forwardOmegaPlus_stepBevertonHolt hMinus hPlus0, hmax],
    not_isForwardAttractor_pullbackCore_stepBevertonHolt_of_le_one_lt hMinus hMinus_le hPlus⟩

/-- For $0 < \alpha_+ \le 1 < \alpha_-$, $\omega_{\mathcal{A}}^\star =
\omega_{\mathcal{A}}^- = \omega_{\mathcal{A}}^+ = \{0\}$ and $\mathcal{A}^\star$ is the forward
attractor. -/
theorem stepBevertonHolt_regime_gt_one_le_one {αMinus αPlus : ℝ} (hMinus : 1 < αMinus)
    (hPlus : 0 < αPlus) (hPlus_le : αPlus ≤ 1) :
    let F := stepBevertonHoltRhs αMinus αPlus
    let 𝒜 := stepBevertonHoltAbsorbing αMinus αPlus
    forwardStarOmega F 𝒜 = {0} ∧ forwardOmegaMinus Set.univ F 𝒜 = {0} ∧
      forwardOmegaPlus Set.univ F 𝒜 = {0} ∧
      IsForwardAttractor Set.univ (Set.Ici 0) F (pullbackCore Set.univ F 𝒜) := by
  intro F 𝒜; have hMinus0 := zero_lt_one.trans hMinus
  have hmax : max 0 (αPlus - 1) = 0 := max_eq_left (by linarith)
  exact ⟨by simp [F, 𝒜, forwardStarOmega_stepBevertonHolt_of_one_lt hMinus hPlus, hmax],
    by simp [F, 𝒜, forwardOmegaMinus_stepBevertonHolt hMinus0 hPlus, hmax],
    by simp [F, 𝒜, forwardOmegaPlus_stepBevertonHolt hMinus0 hPlus, hmax],
    isForwardAttractor_pullbackCore_stepBevertonHolt_of_not_split hMinus0 hPlus
      fun ⟨h, _⟩ ↦ not_lt_of_ge h hMinus⟩

/-- For $1 < \alpha_- < \alpha_+$, $\omega_{\mathcal{A}}^\star = \omega_{\mathcal{A}}^- =
\omega_{\mathcal{A}}^+ = [0, \alpha_+ - 1]$ and $\mathcal{A}^\star$ is the forward attractor. -/
theorem stepBevertonHolt_regime_gt_one_lt {αMinus αPlus : ℝ} (hMinus : 1 < αMinus)
    (hLt : αMinus < αPlus) :
    let F := stepBevertonHoltRhs αMinus αPlus
    let 𝒜 := stepBevertonHoltAbsorbing αMinus αPlus
    forwardStarOmega F 𝒜 = Set.Icc 0 (αPlus - 1) ∧
      forwardOmegaMinus Set.univ F 𝒜 = Set.Icc 0 (αPlus - 1) ∧
      forwardOmegaPlus Set.univ F 𝒜 = Set.Icc 0 (αPlus - 1) ∧
      IsForwardAttractor Set.univ (Set.Ici 0) F (pullbackCore Set.univ F 𝒜) := by
  intro F 𝒜; have hMinus0 := zero_lt_one.trans hMinus; have hPlus0 := hMinus0.trans hLt
  have hmax : max 0 (αPlus - 1) = αPlus - 1 := max_eq_right (by linarith)
  exact ⟨by rw [forwardStarOmega_stepBevertonHolt_of_one_lt hMinus hPlus0, hmax],
    by rw [forwardOmegaMinus_stepBevertonHolt hMinus0 hPlus0, hmax],
    by rw [forwardOmegaPlus_stepBevertonHolt hMinus0 hPlus0, hmax],
    isForwardAttractor_pullbackCore_stepBevertonHolt_of_not_split hMinus0 hPlus0
      fun ⟨h, _⟩ ↦ not_lt_of_ge h hMinus⟩

/-- For $1 < \alpha_+ \le \alpha_-$, $\omega_{\mathcal{A}}^\star = \omega_{\mathcal{A}}^- =
\omega_{\mathcal{A}}^+ = [0, \alpha_+ - 1]$ and $\mathcal{A}^\star$ is the forward attractor. -/
theorem stepBevertonHolt_regime_gt_one_ge {αMinus αPlus : ℝ} (hPlus : 1 < αPlus)
    (hLe : αPlus ≤ αMinus) :
    let F := stepBevertonHoltRhs αMinus αPlus
    let 𝒜 := stepBevertonHoltAbsorbing αMinus αPlus
    forwardStarOmega F 𝒜 = Set.Icc 0 (αPlus - 1) ∧
      forwardOmegaMinus Set.univ F 𝒜 = Set.Icc 0 (αPlus - 1) ∧
      forwardOmegaPlus Set.univ F 𝒜 = Set.Icc 0 (αPlus - 1) ∧
      IsForwardAttractor Set.univ (Set.Ici 0) F (pullbackCore Set.univ F 𝒜) := by
  intro F 𝒜; have hPlus0 := zero_lt_one.trans hPlus; have hMinus0 := hPlus0.trans_le hLe
  have hMinus1 := hPlus.trans_le hLe
  have hmax : max 0 (αPlus - 1) = αPlus - 1 := max_eq_right (by linarith)
  exact ⟨by rw [forwardStarOmega_stepBevertonHolt_of_one_lt hMinus1 hPlus0, hmax],
    by rw [forwardOmegaMinus_stepBevertonHolt hMinus0 hPlus0, hmax],
    by rw [forwardOmegaPlus_stepBevertonHolt hMinus0 hPlus0, hmax],
    isForwardAttractor_pullbackCore_stepBevertonHolt_of_not_split hMinus0 hPlus0
      fun ⟨h, _⟩ ↦ not_lt_of_ge h hMinus1⟩

/-- Whenever $0 < \alpha_-$ and $1 < \alpha_+$, $\omega_{\mathcal{A}}^- \ne \{0\}$. -/
theorem stepBevertonHolt_omegaMinus_ne_zero_of_le_one_lt {αMinus αPlus : ℝ} (hMinus : 0 < αMinus)
    (hPlus : 1 < αPlus) :
    forwardOmegaMinus Set.univ (stepBevertonHoltRhs αMinus αPlus)
      (stepBevertonHoltAbsorbing αMinus αPlus) ≠ {0} := by
  rw [forwardOmegaMinus_stepBevertonHolt hMinus (zero_lt_one.trans hPlus),
    max_eq_right (by linarith)]
  intro hEq
  have hmem : αPlus - 1 ∈ ({0} : Set ℝ) :=
    hEq ▸ (show αPlus - 1 ∈ Set.Icc 0 (αPlus - 1) from ⟨by linarith, le_rfl⟩)
  linarith [mem_singleton_iff.mp hmem]

/-- Whenever $1 < \alpha_- < \alpha_+$, $\omega_{\mathcal{A}}^- \ne [0, \alpha_- - 1]$. -/
theorem stepBevertonHolt_omegaMinus_ne_Icc_alphaMinus_of_lt {αMinus αPlus : ℝ}
    (hMinus : 1 < αMinus) (hLt : αMinus < αPlus) :
    forwardOmegaMinus Set.univ (stepBevertonHoltRhs αMinus αPlus)
      (stepBevertonHoltAbsorbing αMinus αPlus) ≠ Set.Icc 0 (αMinus - 1) := by
  rw [forwardOmegaMinus_stepBevertonHolt (zero_lt_one.trans hMinus)
    ((zero_lt_one.trans hMinus).trans hLt), max_eq_right (by linarith)]
  intro hEq
  have hmem : αPlus - 1 ∈ Set.Icc 0 (αMinus - 1) := hEq ▸ ⟨by linarith, le_rfl⟩
  linarith [hmem.2]

/-- Whenever $1 \le \alpha_- < \alpha_+$,
$\Omega_{\mathcal{A}}(\tau) \ne [0, \varphi(0; \tau, \alpha_+ + 1)]$ for all sufficiently negative
$\tau < 0$. -/
theorem stepBevertonHolt_fibreLimitSet_ne_at_zero_image {αMinus αPlus : ℝ}
    (hMinus : 1 ≤ αMinus) (hLt : αMinus < αPlus) :
    ∃ N : ℤ, N < 0 ∧ ∀ τ ≤ N,
      forwardFibreLimitSet (stepBevertonHoltRhs αMinus αPlus)
        (stepBevertonHoltAbsorbing αMinus αPlus) τ ≠
        Set.Icc 0 (genSol (stepBevertonHoltRhs αMinus αPlus) 0 τ (αPlus + 1)) := by
  have hMinus0 : 0 < αMinus := by linarith
  have hPlus0 : 0 < αPlus := by linarith
  have hlim : Tendsto (fun k : ℕ ↦
      genSol (stepBevertonHoltRhs αMinus αPlus) 0 (-(k : ℤ)) (αPlus + 1)) atTop
      (𝓝 (αMinus - 1)) := by
    have h1 := tendsto_genSol_stepBevertonHoltRhs_pullback_nonpos (αPlus := αPlus) hMinus0 le_rfl
      (c := αPlus + 1) (by linarith)
    rw [max_eq_right (by linarith)] at h1
    exact h1.congr fun k ↦ by simp
  let ε : ℝ := (αPlus - αMinus) / 2
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hlim ε (by dsimp [ε]; linarith)
  refine ⟨-(max 1 K : ℤ), by omega, fun τ hτ hEq ↦ ?_⟩
  let k : ℕ := (-τ).toNat
  have hkK : K ≤ k := by have := le_max_right 1 K; dsimp [k]; omega
  have hτ_eq : τ = -(k : ℤ) := by dsimp [k]; omega
  rw [forwardFibreLimitSet_stepBevertonHolt hMinus0 hPlus0 τ,
    max_eq_right (by linarith), hτ_eq] at hEq
  have h1 := (abs_lt.mp (hK k hkK)).2; dsimp [ε] at h1
  have hmem : αPlus - 1 ∈
      Set.Icc 0 (genSol (stepBevertonHoltRhs αMinus αPlus) 0 (-(k : ℤ)) (αPlus + 1)) :=
    hEq ▸ ⟨by linarith, le_rfl⟩
  linarith [hmem.2]

/-- For all $0 < \alpha_-, \alpha_+$ and $\tau \in \mathbb{Z}$,
$\Omega_{\mathcal{A}}(\tau) \ne [0, \alpha_+ + 1]$. -/
theorem stepBevertonHolt_fibreLimitSet_ne_Icc_alphaPlus_add_one {αMinus αPlus : ℝ}
    (hMinus : 0 < αMinus) (hPlus : 0 < αPlus) (τ : ℤ) :
    forwardFibreLimitSet (stepBevertonHoltRhs αMinus αPlus)
      (stepBevertonHoltAbsorbing αMinus αPlus) τ ≠ Set.Icc 0 (αPlus + 1) := by
  rw [forwardFibreLimitSet_stepBevertonHolt hMinus hPlus τ]
  intro hEq
  have hmem : αPlus + 1 ∈ Set.Icc 0 (max 0 (αPlus - 1)) := hEq.symm ▸ ⟨by linarith, le_rfl⟩
  rcases le_max_iff.mp hmem.2 with h | h <;> linarith

end RegimesAndCounterexamples

end Papers.arxiv_2205_05556

end
