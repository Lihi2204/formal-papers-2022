module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Owen Shen, "Online Regenerative Learning", arXiv:2209.08657 (v1), https://arxiv.org/abs/2209.08657.
Original paper copyright (c) 2022 Owen Shen, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2209_08657.DiscreteRegenerative
public import Papers.arxiv_2209_08657.OLPLocalConvexity

/-!
# Offline Optimal Revenue, Dual-Based Policies, and Regret Definitions

Core definitions and measurability API for Section 4 of Owen Shen,
*Online Regenerative Learning* (`arXiv:2209.08657v1`), under standard Lean axioms:

- Offline optimal revenue `offlineOptRev`, weak/strong duality, and Borel measurability
  (`measurable_offlineOptRev`).
- Dual-based online policies `DualBasedPolicy` (Definition 4.2), trajectory execution
  (`dualPolicyAction`, `dualPolicyPrice`, `dualPolicyLeftover`, `dualPolicyRev`), resource
  depletion stopping time `depletionTime` (`\tau_s`), and expected regret `regret`
  (Definition 4.1).

## Source correspondence
- `main.tex` (`arXiv:2209.08657v1`):
  - Defs. 4.1–4.2 (`\label{6.1}`, L591–636): `offlineOptRev`, `DualBasedPolicy`,
    `dualPolicyAction`, `dualPolicyPrice`, `dualPolicyLeftover`, `dualPolicyRev`,
    `depletionTime`, `regret`.
-/

public section

noncomputable section

namespace Papers.arxiv_2209_08657

open Finset Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator

private lemma abs_apply_le_norm_rd {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    |x i| ≤ ‖x‖ :=
  le_of_sq_le_sq (by
    rw [sq_abs, EuclideanSpace.real_norm_sq_eq]
    exact single_le_sum (fun j _ ↦ sq_nonneg _) (mem_univ i)) (norm_nonneg x)

private lemma piLp_sum_apply_rd {m : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    (∑ j ∈ s, f j) i = ∑ j ∈ s, f j i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, PiLp.add_apply, ih]

/-! ### 1. Offline Revenue, Dual-Based Policy, Depletion Time, and Regret -/

section RegretAndPolicy

variable {m n : ℕ}

/-- Offline optimal revenue `R_n^* = sup { ∑ j, r_j x_j | x primal feasible for b = n • d }`. -/
def offlineOptRev (a : Fin n → EuclideanSpace ℝ (Fin m)) (r : Fin n → ℝ)
    (d : EuclideanSpace ℝ (Fin m)) : ℝ :=
  sSup (olpPrimalObj r '' {x : Fin n → ℝ | olpPrimalFeasible a ((n : ℝ) • d) x})

theorem offlineOptRev_def (a : Fin n → EuclideanSpace ℝ (Fin m)) (r : Fin n → ℝ)
    (d : EuclideanSpace ℝ (Fin m)) :
    offlineOptRev a r d =
      sSup (olpPrimalObj r '' {x : Fin n → ℝ | olpPrimalFeasible a ((n : ℝ) • d) x}) := by rfl

private lemma olpPrimalObj_le_sum_abs {a : Fin n → EuclideanSpace ℝ (Fin m)} {r : Fin n → ℝ}
    {d : EuclideanSpace ℝ (Fin m)} {x : Fin n → ℝ}
    (hx : olpPrimalFeasible a ((n : ℝ) • d) x) : olpPrimalObj r x ≤ ∑ j : Fin n, |r j| := by
  rw [olpPrimalFeasible_iff] at hx; rw [olpPrimalObj_def]
  refine (le_abs_self _).trans ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ ↦ ?_))
  rw [abs_mul, abs_of_nonneg (hx.2 j).1]; exact mul_le_of_le_one_right (abs_nonneg _) (hx.2 j).2

private lemma zero_olpPrimalFeasible (a : Fin n → EuclideanSpace ℝ (Fin m))
    {d : EuclideanSpace ℝ (Fin m)} (hd : ∀ i, 0 ≤ d i) :
    olpPrimalFeasible a ((n : ℝ) • d) (0 : Fin n → ℝ) :=
  olpPrimalFeasible_iff.mpr ⟨fun i ↦ by
    simpa [PiLp.smul_apply, smul_eq_mul] using mul_nonneg (Nat.cast_nonneg n) (hd i),
    fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩

/-- Every primal feasible allocation `x` achieves `olpPrimalObj r x ≤ offlineOptRev a r d`. -/
theorem olpPrimalObj_le_offlineOptRev {a : Fin n → EuclideanSpace ℝ (Fin m)} {r : Fin n → ℝ}
    {d : EuclideanSpace ℝ (Fin m)} {x : Fin n → ℝ}
    (hx : olpPrimalFeasible a ((n : ℝ) • d) x) : olpPrimalObj r x ≤ offlineOptRev a r d :=
  le_csSup ⟨∑ j : Fin n, |r j|, by rintro _ ⟨y, hy, rfl⟩; exact olpPrimalObj_le_sum_abs hy⟩
    ⟨x, hx, rfl⟩

/-- Nonnegativity of `offlineOptRev` when `∀ i, 0 ≤ d i`. -/
theorem offlineOptRev_nonneg (a : Fin n → EuclideanSpace ℝ (Fin m)) (r : Fin n → ℝ)
    {d : EuclideanSpace ℝ (Fin m)} (hd : ∀ i, 0 ≤ d i) : 0 ≤ offlineOptRev a r d := by
  simpa [olpPrimalObj_def] using olpPrimalObj_le_offlineOptRev (zero_olpPrimalFeasible a hd)

/-- Upper bound `offlineOptRev a r d ≤ ∑ j, |r j|` when `∀ i, 0 ≤ d i`. -/
theorem offlineOptRev_le_sum_abs (a : Fin n → EuclideanSpace ℝ (Fin m)) (r : Fin n → ℝ)
    {d : EuclideanSpace ℝ (Fin m)} (hd : ∀ i, 0 ≤ d i) :
    offlineOptRev a r d ≤ ∑ j : Fin n, |r j| :=
  csSup_le ⟨0, 0, zero_olpPrimalFeasible a hd, by simp [olpPrimalObj_def]⟩
    fun _ ⟨_, hx, hy⟩ ↦ hy ▸ olpPrimalObj_le_sum_abs hx

/-- Weak duality upper bound `offlineOptRev a r d ≤ n * olpDualObj d a r p` for `p ≥ 0`. -/
theorem offlineOptRev_le_mul_olpDualObj (hn : 1 ≤ n)
    {a : Fin n → EuclideanSpace ℝ (Fin m)} {r : Fin n → ℝ}
    {d p : EuclideanSpace ℝ (Fin m)} (hd : ∀ i, 0 ≤ d i) (hp : ∀ i, 0 ≤ p i) :
    offlineOptRev a r d ≤ (n : ℝ) * olpDualObj d a r p :=
  csSup_le ⟨0, 0, zero_olpPrimalFeasible a hd, by simp [olpPrimalObj_def]⟩
    fun _ ⟨_, hx, hy⟩ ↦ hy ▸ olp_weak_duality hn hx hp

/-- Strong duality representation
`offlineOptRev a r d = n * olpDualObj d a r (olpDualOptSelector ...)`
under `1 ≤ n`, `0 < d_under ≤ d i`, and `|r j| ≤ rbar`. -/
theorem offlineOptRev_eq_mul_olpDualObj (hn : 1 ≤ n)
    {a : Fin n → EuclideanSpace ℝ (Fin m)} {r : Fin n → ℝ}
    {d : EuclideanSpace ℝ (Fin m)} {d_under rbar : ℝ}
    (hd_pos : 0 < d_under) (hd : ∀ i, d_under ≤ d i) (hrbar : 0 ≤ rbar)
    (hr : ∀ j, |r j| ≤ rbar) :
    offlineOptRev a r d =
      (n : ℝ) * olpDualObj d a r (olpDualOptSelector d d_under rbar a r) := by
  obtain ⟨xStar, pStar, hxStar, hxStar_opt, hpStar, hpStar_min, heq⟩ :=
    olp_strong_duality hn (fun i ↦ lt_of_lt_of_le hd_pos (hd i)) a r
  have hprim : offlineOptRev a r d = olpPrimalObj r xStar := IsGreatest.csSup_eq
    ⟨⟨xStar, hxStar, rfl⟩, fun _ ⟨x, hx, hy⟩ ↦ hy ▸ hxStar_opt x hx⟩
  have hdual : olpDualObj d a r pStar =
      olpDualObj d a r (olpDualOptSelector d d_under rbar a r) :=
    le_antisymm (hpStar_min _ (mem_omegaP_iff.mp
      (olpDualOptSelector_mem_omegaP d hd_pos hrbar a r)).1)
      (olpDualOptSelector_isGlobalMin hd_pos hrbar hd hr hpStar)
  rw [hprim, heq, hdual]

/-- Borel measurability of `(a, r) ↦ offlineOptRev a r d` whenever `∀ i, 0 < d i`. -/
theorem measurable_offlineOptRev {d : EuclideanSpace ℝ (Fin m)} (hd : ∀ i, 0 < d i) :
    Measurable (fun z : (Fin n → EuclideanSpace ℝ (Fin m)) × (Fin n → ℝ) ↦
      offlineOptRev z.1 z.2 d) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [show (fun z : (Fin 0 → EuclideanSpace ℝ (Fin m)) × (Fin 0 → ℝ) ↦
        offlineOptRev z.1 z.2 d) = fun _ ↦ 0 from funext fun z ↦ le_antisymm (by
      simpa using offlineOptRev_le_sum_abs z.1 z.2 fun i ↦ (hd i).le)
      (offlineOptRev_nonneg z.1 z.2 fun i ↦ (hd i).le)]
    exact measurable_const
  · let Z := (Fin n → EuclideanSpace ℝ (Fin m)) × (Fin n → ℝ)
    obtain ⟨d_under, hd_pos, hd_le⟩ :
        ∃ d_under : ℝ, 0 < d_under ∧ ∀ i : Fin m, d_under ≤ d i := by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · exact ⟨1, one_pos, fun i ↦ Fin.elim0 i⟩
      · exact ⟨Finset.univ.inf' ⟨⟨0, hm⟩, mem_univ _⟩ (fun i ↦ d i),
          (Finset.lt_inf'_iff (⟨⟨0, hm⟩, mem_univ _⟩ :
            (Finset.univ : Finset (Fin m)).Nonempty)).mpr fun i _ ↦ hd i,
          fun i ↦ Finset.inf'_le _ (mem_univ i)⟩
    let S : ℕ → Set Z := fun R ↦ {z : Z | ∀ j : Fin n, |z.2 j| ≤ (R : ℝ)}
    let f : ℕ → Z → ℝ := fun R z ↦
      (n : ℝ) * olpDualObj d z.1 z.2 (olpDualOptSelector d d_under (R : ℝ) z.1 z.2)
    have hS_meas (R : ℕ) : MeasurableSet (S R) := by
      rw [show S R = ⋂ j : Fin n, {z : Z | |z.2 j| ≤ (R : ℝ)} by ext z; simp [S]]
      exact MeasurableSet.iInter fun j ↦ measurableSet_le
        (continuous_abs.measurable.comp ((measurable_pi_apply j).comp measurable_snd))
        measurable_const
    have hf_meas (R : ℕ) : Measurable (f R) := by
      have hsel := measurable_olpDualOptSelector (n := n) d d_under (R : ℝ)
      simp_rw [f, olpDualObj_def]
      exact measurable_const.mul ((continuous_inner.measurable.comp
        (measurable_const.prodMk hsel)).add (measurable_const.mul
        (Finset.measurable_sum Finset.univ fun j _ ↦
          (((measurable_pi_apply j).comp measurable_snd).sub
            (continuous_inner.measurable.comp (((measurable_pi_apply j).comp
              measurable_fst).prodMk hsel))).max measurable_const)))
    intro A hA
    rw [show (fun z : Z ↦ offlineOptRev z.1 z.2 d) ⁻¹' A = ⋃ R : ℕ, S R ∩ (f R ⁻¹' A) by
      ext z; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff]
      refine ⟨fun hz ↦ ?_, fun ⟨R, hzS, hzA⟩ ↦ ?_⟩
      · let R := Nat.ceil (∑ j : Fin n, |z.2 j|)
        have hR : z ∈ S R := fun j ↦
          (single_le_sum (fun k _ ↦ abs_nonneg (z.2 k)) (mem_univ j)).trans (Nat.le_ceil _)
        refine ⟨R, hR, ?_⟩; dsimp only [f]
        rwa [← offlineOptRev_eq_mul_olpDualObj hn hd_pos hd_le (Nat.cast_nonneg R) hR]
      · dsimp only [f] at hzA
        rwa [offlineOptRev_eq_mul_olpDualObj hn hd_pos hd_le (Nat.cast_nonneg R) hzS]]
    exact MeasurableSet.iUnion fun R ↦ (hS_meas R).inter (hf_meas R hA)

/-- A dual-based online policy (`Def. 4.2`): a sequence of Borel-measurable price maps
`p_t = priceRule t {(a_j, r_j, x_j)}_{j < t}`. -/
structure DualBasedPolicy (m : ℕ) where
  /-- Online dual price rule mapping `t`-step history to `p_t ∈ ℝ^m`. -/
  priceRule : (t : ℕ) → (Fin t → (EuclideanSpace ℝ (Fin m) × ℝ) × ℝ) → EuclideanSpace ℝ (Fin m)
  /-- Borel measurability of the dual price rule at each step `t`. -/
  measurable_priceRule : ∀ t, Measurable (priceRule t)

private def dualPolicyActionNat (a : Fin n → EuclideanSpace ℝ (Fin m)) (r : Fin n → ℝ)
    (d : EuclideanSpace ℝ (Fin m)) (π : DualBasedPolicy m) (t : ℕ) : ℝ :=
  if ht : t < n then
    let p := π.priceRule t fun j : Fin t ↦
      ((a ⟨j.1, j.2.trans ht⟩, r ⟨j.1, j.2.trans ht⟩), dualPolicyActionNat a r d π j.1)
    let xTilde : ℝ := if ⟪a ⟨t, ht⟩, p⟫_ℝ < r ⟨t, ht⟩ then 1 else 0
    if ∀ i : Fin m, (∑ j : Fin t, a ⟨j.1, j.2.trans ht⟩ i * dualPolicyActionNat a r d π j.1) +
        a ⟨t, ht⟩ i * xTilde ≤ (n : ℝ) * d i then xTilde else 0
  else 0
termination_by t
decreasing_by all_goals exact Fin.isLt _

/-- Executed online decision `x_t ∈ {0, 1}` of `π` at step `t : Fin n`. -/
def dualPolicyAction (a : Fin n → EuclideanSpace ℝ (Fin m)) (r : Fin n → ℝ)
    (d : EuclideanSpace ℝ (Fin m)) (π : DualBasedPolicy m) (t : Fin n) : ℝ :=
  dualPolicyActionNat a r d π t.1

/-- Dual price `p_t` selected by `π` before observing `(a_t, r_t)` at step `t : Fin n`. -/
def dualPolicyPrice (a : Fin n → EuclideanSpace ℝ (Fin m)) (r : Fin n → ℝ)
    (d : EuclideanSpace ℝ (Fin m)) (π : DualBasedPolicy m) (t : Fin n) :
    EuclideanSpace ℝ (Fin m) :=
  π.priceRule t.1 fun j : Fin t.1 ↦
    ((a ⟨j.1, j.2.trans t.2⟩, r ⟨j.1, j.2.trans t.2⟩),
      dualPolicyAction a r d π ⟨j.1, j.2.trans t.2⟩)

/-- Leftover resource vector `b_t = n • d - ∑_{j < t} x_j • a_j` after `t` steps (`b_0 = n • d`). -/
def dualPolicyLeftover (a : Fin n → EuclideanSpace ℝ (Fin m)) (r : Fin n → ℝ)
    (d : EuclideanSpace ℝ (Fin m)) (π : DualBasedPolicy m) (t : ℕ) :
    EuclideanSpace ℝ (Fin m) :=
  (n : ℝ) • d - ∑ j : Fin n, if j.1 < t then (dualPolicyAction a r d π j) • (a j) else 0

/-- Total online revenue `R_n(π) = ∑ t : Fin n, r_t * x_t`. -/
def dualPolicyRev (a : Fin n → EuclideanSpace ℝ (Fin m)) (r : Fin n → ℝ)
    (d : EuclideanSpace ℝ (Fin m)) (π : DualBasedPolicy m) : ℝ :=
  ∑ t : Fin n, r t * dualPolicyAction a r d π t

/-- Depletion stopping time `τ_s`: first step `t < n` at which the entering leftover budget has
some coordinate `< s` (or `n` if all steps `t < n` start with all coordinates `≥ s`). -/
def depletionTime (a : Fin n → EuclideanSpace ℝ (Fin m)) (r : Fin n → ℝ)
    (d : EuclideanSpace ℝ (Fin m)) (π : DualBasedPolicy m) (s : ℝ) : ℕ :=
  (insert n ((Finset.range n).filter fun t ↦
    ∃ i : Fin m, dualPolicyLeftover a r d π t i < s)).min' (insert_nonempty _ _)

/-- Expected regret `Δ_n(π) = E[R_n^* - R_n(π)]` on a discrete regenerative process `P`. -/
def regret {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {T : ℕ}
    (P : DiscreteRegenerativeProcess Ω μ (EuclideanSpace ℝ (Fin m) × ℝ) T)
    (d : EuclideanSpace ℝ (Fin m)) (π : DualBasedPolicy m) (n : ℕ) : ℝ :=
  ∫ ω, (offlineOptRev (fun j : Fin n ↦ (P.value j.1 ω).1) (fun j : Fin n ↦ (P.value j.1 ω).2) d -
    dualPolicyRev (fun j : Fin n ↦ (P.value j.1 ω).1) (fun j : Fin n ↦ (P.value j.1 ω).2) d π) ∂μ

theorem dualPolicyPrice_def (a : Fin n → EuclideanSpace ℝ (Fin m)) (r : Fin n → ℝ)
    (d : EuclideanSpace ℝ (Fin m)) (π : DualBasedPolicy m) (t : Fin n) :
    dualPolicyPrice a r d π t = π.priceRule t.1 fun j : Fin t.1 ↦
      ((a ⟨j.1, j.2.trans t.2⟩, r ⟨j.1, j.2.trans t.2⟩),
        dualPolicyAction a r d π ⟨j.1, j.2.trans t.2⟩) := by rfl

theorem dualPolicyLeftover_def (a : Fin n → EuclideanSpace ℝ (Fin m)) (r : Fin n → ℝ)
    (d : EuclideanSpace ℝ (Fin m)) (π : DualBasedPolicy m) (t : ℕ) :
    dualPolicyLeftover a r d π t =
      (n : ℝ) • d - ∑ j : Fin n, if j.1 < t then (dualPolicyAction a r d π j) • (a j) else 0 := by
  rfl

theorem dualPolicyRev_def (a : Fin n → EuclideanSpace ℝ (Fin m)) (r : Fin n → ℝ)
    (d : EuclideanSpace ℝ (Fin m)) (π : DualBasedPolicy m) :
    dualPolicyRev a r d π = ∑ t : Fin n, r t * dualPolicyAction a r d π t := by rfl

theorem depletionTime_def (a : Fin n → EuclideanSpace ℝ (Fin m)) (r : Fin n → ℝ)
    (d : EuclideanSpace ℝ (Fin m)) (π : DualBasedPolicy m) (s : ℝ) :
    depletionTime a r d π s = (insert n ((Finset.range n).filter fun t ↦
      ∃ i : Fin m, dualPolicyLeftover a r d π t i < s)).min' (insert_nonempty _ _) := by rfl

theorem regret_def {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {T : ℕ}
    (P : DiscreteRegenerativeProcess Ω μ (EuclideanSpace ℝ (Fin m) × ℝ) T)
    (d : EuclideanSpace ℝ (Fin m)) (π : DualBasedPolicy m) (n : ℕ) :
    regret P d π n = ∫ ω, (offlineOptRev (fun j : Fin n ↦ (P.value j.1 ω).1)
      (fun j : Fin n ↦ (P.value j.1 ω).2) d -
      dualPolicyRev (fun j : Fin n ↦ (P.value j.1 ω).1)
        (fun j : Fin n ↦ (P.value j.1 ω).2) d π) ∂μ := by rfl

private lemma dualPolicyActionNat_eq_ite (a : Fin n → EuclideanSpace ℝ (Fin m)) (r : Fin n → ℝ)
    (d : EuclideanSpace ℝ (Fin m)) (π : DualBasedPolicy m) (t : Fin n) :
    dualPolicyAction a r d π t =
      if ∀ i : Fin m,
        (∑ j : Fin t.1, a ⟨j.1, j.2.trans t.2⟩ i * dualPolicyAction a r d π ⟨j.1, j.2.trans t.2⟩) +
          a t i * (if ⟪a t, dualPolicyPrice a r d π t⟫_ℝ < r t then (1 : ℝ) else 0) ≤
          (n : ℝ) * d i then
        if ⟪a t, dualPolicyPrice a r d π t⟫_ℝ < r t then (1 : ℝ) else 0
      else 0 := by
  rw [dualPolicyAction]; conv_lhs => rw [dualPolicyActionNat]
  simp only [t.2, ↓reduceDIte, dualPolicyPrice_def, dualPolicyAction]

private lemma dualPolicyLeftover_apply (a : Fin n → EuclideanSpace ℝ (Fin m)) (r : Fin n → ℝ)
    (d : EuclideanSpace ℝ (Fin m)) (π : DualBasedPolicy m) (t : ℕ) (i : Fin m) :
    dualPolicyLeftover a r d π t i =
      (n : ℝ) * d i - ∑ j : Fin n, if j.1 < t then dualPolicyAction a r d π j * a j i else 0 := by
  rw [dualPolicyLeftover_def]
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, piLp_sum_apply_rd]
  congr 1; exact sum_congr rfl fun j _ ↦ by split_ifs <;> simp

private lemma dualPolicyLeftover_eq_sub_sum_fin (a : Fin n → EuclideanSpace ℝ (Fin m))
    (r : Fin n → ℝ) (d : EuclideanSpace ℝ (Fin m)) (π : DualBasedPolicy m)
    (t : Fin n) (i : Fin m) :
    dualPolicyLeftover a r d π t.1 i =
      (n : ℝ) * d i - ∑ j : Fin t.1, a ⟨j.1, j.2.trans t.2⟩ i *
        dualPolicyAction a r d π ⟨j.1, j.2.trans t.2⟩ := by
  rw [dualPolicyLeftover_apply]; congr 1; rw [← sum_filter]
  exact sum_bij (fun (j : Fin n) hj ↦ ⟨j.1, (mem_filter.mp hj).2⟩) (fun _ _ ↦ mem_univ _)
    (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun j _ ↦ ⟨⟨j.1, j.2.trans t.2⟩, mem_filter.mpr ⟨mem_univ _, j.2⟩, Fin.ext rfl⟩)
    (fun j _ ↦ by simp [mul_comm])

/-- Every online action `dualPolicyAction a r d π t` lies in `{0, 1}`. -/
theorem dualPolicyAction_zero_or_one (a : Fin n → EuclideanSpace ℝ (Fin m)) (r : Fin n → ℝ)
    (d : EuclideanSpace ℝ (Fin m)) (π : DualBasedPolicy m) (t : Fin n) :
    dualPolicyAction a r d π t = 0 ∨ dualPolicyAction a r d π t = 1 := by
  rw [dualPolicyActionNat_eq_ite]; split_ifs <;> simp

theorem dualPolicyAction_nonneg (a : Fin n → EuclideanSpace ℝ (Fin m)) (r : Fin n → ℝ)
    (d : EuclideanSpace ℝ (Fin m)) (π : DualBasedPolicy m) (t : Fin n) :
    0 ≤ dualPolicyAction a r d π t := by
  rcases dualPolicyAction_zero_or_one a r d π t with h | h <;> linarith

theorem dualPolicyAction_le_one (a : Fin n → EuclideanSpace ℝ (Fin m)) (r : Fin n → ℝ)
    (d : EuclideanSpace ℝ (Fin m)) (π : DualBasedPolicy m) (t : Fin n) :
    dualPolicyAction a r d π t ≤ 1 := by
  rcases dualPolicyAction_zero_or_one a r d π t with h | h <;> linarith

@[simp]
theorem dualPolicyLeftover_zero (a : Fin n → EuclideanSpace ℝ (Fin m)) (r : Fin n → ℝ)
    (d : EuclideanSpace ℝ (Fin m)) (π : DualBasedPolicy m) :
    dualPolicyLeftover a r d π 0 = (n : ℝ) • d := by
  simp [dualPolicyLeftover_def]

theorem dualPolicyLeftover_succ (a : Fin n → EuclideanSpace ℝ (Fin m)) (r : Fin n → ℝ)
    (d : EuclideanSpace ℝ (Fin m)) (π : DualBasedPolicy m) {t : ℕ} (ht : t < n) :
    dualPolicyLeftover a r d π (t + 1) =
      dualPolicyLeftover a r d π t - (dualPolicyAction a r d π ⟨t, ht⟩) • (a ⟨t, ht⟩) := by
  ext i; simp only [dualPolicyLeftover_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  have hsplit : ∑ j : Fin n, (if j.1 < t + 1 then dualPolicyAction a r d π j * a j i else 0) =
      (∑ j : Fin n, if j.1 < t then dualPolicyAction a r d π j * a j i else 0) +
        dualPolicyAction a r d π ⟨t, ht⟩ * a ⟨t, ht⟩ i := by
    rw [← Finset.add_sum_erase Finset.univ (fun j : Fin n ↦
        if j.1 < t + 1 then dualPolicyAction a r d π j * a j i else 0) (mem_univ ⟨t, ht⟩),
      ← Finset.add_sum_erase Finset.univ (fun j : Fin n ↦
        if j.1 < t then dualPolicyAction a r d π j * a j i else 0) (mem_univ ⟨t, ht⟩)]
    simp only [Nat.lt_succ_self, ↓reduceIte, lt_irrefl, zero_add]
    have hcongr : ∑ j ∈ Finset.univ.erase ⟨t, ht⟩,
        (if j.1 < t + 1 then dualPolicyAction a r d π j * a j i else 0) =
        ∑ j ∈ Finset.univ.erase ⟨t, ht⟩,
          (if j.1 < t then dualPolicyAction a r d π j * a j i else 0) :=
      sum_congr rfl fun j hj ↦ by
        have hne : j.1 ≠ t := fun h ↦ (mem_erase.mp hj).1 (Fin.ext h)
        simp [show j.1 < t + 1 ↔ j.1 < t by omega]
    rw [hcongr]; ring
  linarith

theorem dualPolicyAction_eq_ite_leftover (a : Fin n → EuclideanSpace ℝ (Fin m)) (r : Fin n → ℝ)
    (d : EuclideanSpace ℝ (Fin m)) (π : DualBasedPolicy m) (t : Fin n) :
    let xTilde : ℝ := if ⟪a t, dualPolicyPrice a r d π t⟫_ℝ < r t then 1 else 0
    dualPolicyAction a r d π t =
      if ∀ i : Fin m, a t i * xTilde ≤ dualPolicyLeftover a r d π t.1 i then xTilde else 0 := by
  rw [dualPolicyActionNat_eq_ite]
  have heq : (∀ i : Fin m,
      (∑ j : Fin t.1, a ⟨j.1, j.2.trans t.2⟩ i * dualPolicyAction a r d π ⟨j.1, j.2.trans t.2⟩) +
        a t i * (if ⟪a t, dualPolicyPrice a r d π t⟫_ℝ < r t then (1 : ℝ) else 0) ≤
        (n : ℝ) * d i) ↔
      (∀ i : Fin m, a t i * (if ⟪a t, dualPolicyPrice a r d π t⟫_ℝ < r t then (1 : ℝ) else 0) ≤
        dualPolicyLeftover a r d π t.1 i) :=
    forall_congr' fun i ↦ by
      rw [dualPolicyLeftover_eq_sub_sum_fin]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  simp only [heq]

/-- Every prefix leftover `dualPolicyLeftover a r d π t` is coordinatewise nonnegative when
`∀ i, 0 ≤ d i`. -/
theorem dualPolicyLeftover_nonneg (a : Fin n → EuclideanSpace ℝ (Fin m)) (r : Fin n → ℝ)
    {d : EuclideanSpace ℝ (Fin m)} (hd : ∀ i, 0 ≤ d i) (π : DualBasedPolicy m) (t : ℕ)
    (i : Fin m) : 0 ≤ dualPolicyLeftover a r d π t i := by
  induction t with
  | zero => simpa [PiLp.smul_apply, smul_eq_mul] using mul_nonneg (Nat.cast_nonneg n) (hd i)
  | succ k ih =>
    by_cases hk : k < n
    · rw [dualPolicyLeftover_succ a r d π hk, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        dualPolicyAction_eq_ite_leftover]
      by_cases hcond : ∀ j : Fin m, a ⟨k, hk⟩ j *
          (if ⟪a ⟨k, hk⟩, dualPolicyPrice a r d π ⟨k, hk⟩⟫_ℝ < r ⟨k, hk⟩ then 1 else 0) ≤
          dualPolicyLeftover a r d π k j
      · rw [ite_eq_left_iff.mpr fun hc ↦ absurd hcond hc]; linarith [hcond i]
      · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hcond]; simpa using ih
    · rw [show dualPolicyLeftover a r d π (k + 1) i = dualPolicyLeftover a r d π k i by
        simp only [dualPolicyLeftover_apply]; congr 1
        exact sum_congr rfl fun j _ ↦ by simp [show j.1 < k + 1 ↔ j.1 < k by omega]]
      exact ih

/-- Any `DualBasedPolicy` produces a primal-feasible allocation for `(n : ℝ) • d` whenever
`∀ i, 0 ≤ d i`. -/
theorem dualPolicyAction_feasible (a : Fin n → EuclideanSpace ℝ (Fin m)) (r : Fin n → ℝ)
    {d : EuclideanSpace ℝ (Fin m)} (hd : ∀ i, 0 ≤ d i) (π : DualBasedPolicy m) :
    olpPrimalFeasible a ((n : ℝ) • d) (dualPolicyAction a r d π) := by
  rw [olpPrimalFeasible_iff]
  refine ⟨fun i ↦ ?_,
    fun j ↦ ⟨dualPolicyAction_nonneg a r d π j, dualPolicyAction_le_one a r d π j⟩⟩
  have hnn := dualPolicyLeftover_nonneg a r hd π n i
  rw [dualPolicyLeftover_apply] at hnn; rw [PiLp.smul_apply, smul_eq_mul]
  rw [show ∑ j : Fin n, a j i * dualPolicyAction a r d π j =
    ∑ j : Fin n, if j.1 < n then dualPolicyAction a r d π j * a j i else 0 from
    sum_congr rfl fun j _ ↦ by simp [j.2, mul_comm]]
  linarith

theorem dualPolicyRev_le_offlineOptRev (a : Fin n → EuclideanSpace ℝ (Fin m)) (r : Fin n → ℝ)
    {d : EuclideanSpace ℝ (Fin m)} (hd : ∀ i, 0 ≤ d i) (π : DualBasedPolicy m) :
    dualPolicyRev a r d π ≤ offlineOptRev a r d := by
  rw [dualPolicyRev_def, ← olpPrimalObj_def]
  exact olpPrimalObj_le_offlineOptRev (dualPolicyAction_feasible a r hd π)

theorem depletionTime_le (a : Fin n → EuclideanSpace ℝ (Fin m)) (r : Fin n → ℝ)
    (d : EuclideanSpace ℝ (Fin m)) (π : DualBasedPolicy m) (s : ℝ) :
    depletionTime a r d π s ≤ n :=
  min'_le _ _ (mem_insert_self _ _)

theorem le_dualPolicyLeftover_of_lt_depletionTime {a : Fin n → EuclideanSpace ℝ (Fin m)}
    {r : Fin n → ℝ} {d : EuclideanSpace ℝ (Fin m)} {π : DualBasedPolicy m} {s : ℝ} {t : ℕ}
    (ht : t < depletionTime a r d π s) (i : Fin m) :
    s ≤ dualPolicyLeftover a r d π t i := by
  have htn : t < n := lt_of_lt_of_le ht (depletionTime_le a r d π s)
  by_contra! hlt
  exact absurd (min'_le _ _ (mem_insert_of_mem (mem_filter.mpr ⟨mem_range.mpr htn, i, hlt⟩)))
    (not_le.mpr ht)

theorem dualPolicyAction_eq_candidate_of_lt_depletionTime
    {a : Fin n → EuclideanSpace ℝ (Fin m)} {r : Fin n → ℝ} {d : EuclideanSpace ℝ (Fin m)}
    {π : DualBasedPolicy m} {s : ℝ} {t : Fin n} (ht : t.1 < depletionTime a r d π s)
    (ha : ‖a t‖ ≤ s) :
    dualPolicyAction a r d π t =
      if ⟪a t, dualPolicyPrice a r d π t⟫_ℝ < r t then (1 : ℝ) else 0 := by
  rw [dualPolicyAction_eq_ite_leftover]
  refine ite_eq_left_iff.mpr fun hnot ↦ absurd (fun i ↦ ?_) hnot
  have hcomp : |a t i| ≤ ‖a t‖ := abs_apply_le_norm_rd (a t) i
  have hmul : a t i * (if ⟪a t, dualPolicyPrice a r d π t⟫_ℝ < r t then (1 : ℝ) else 0) ≤ s := by
    split_ifs <;> nlinarith [(le_abs_self (a t i)).trans (hcomp.trans ha), norm_nonneg (a t)]
  exact hmul.trans (le_dualPolicyLeftover_of_lt_depletionTime ht i)

private lemma measurable_dualPolicyActionNat (d : EuclideanSpace ℝ (Fin m))
    (π : DualBasedPolicy m) (t : ℕ) :
    Measurable (fun z : (Fin n → EuclideanSpace ℝ (Fin m)) × (Fin n → ℝ) ↦
      dualPolicyActionNat z.1 z.2 d π t) := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    by_cases ht : t < n
    · let Z := (Fin n → EuclideanSpace ℝ (Fin m)) × (Fin n → ℝ)
      let pFn : Z → EuclideanSpace ℝ (Fin m) := fun z ↦ π.priceRule t fun j : Fin t ↦
        ((z.1 ⟨j.1, j.2.trans ht⟩, z.2 ⟨j.1, j.2.trans ht⟩), dualPolicyActionNat z.1 z.2 d π j.1)
      have hp : Measurable pFn := (π.measurable_priceRule t).comp (measurable_pi_iff.mpr fun j ↦
        (((measurable_pi_apply _).comp measurable_fst).prodMk
          ((measurable_pi_apply _).comp measurable_snd)).prodMk (ih j.1 j.2))
      have hxT : Measurable (fun z : Z ↦
          if ⟪z.1 ⟨t, ht⟩, pFn z⟫_ℝ < z.2 ⟨t, ht⟩ then (1 : ℝ) else 0) :=
        Measurable.ite (measurableSet_lt (continuous_inner.measurable.comp
          (((measurable_pi_apply _).comp measurable_fst).prodMk hp))
          ((measurable_pi_apply _).comp measurable_snd)) measurable_const measurable_const
      have hset : MeasurableSet {z : Z | ∀ i : Fin m,
          (∑ j : Fin t, z.1 ⟨j.1, j.2.trans ht⟩ i * dualPolicyActionNat z.1 z.2 d π j.1) +
            z.1 ⟨t, ht⟩ i * (if ⟪z.1 ⟨t, ht⟩, pFn z⟫_ℝ < z.2 ⟨t, ht⟩ then 1 else 0) ≤
            (n : ℝ) * d i} := by
        rw [show {z : Z | ∀ i : Fin m,
            (∑ j : Fin t, z.1 ⟨j.1, j.2.trans ht⟩ i * dualPolicyActionNat z.1 z.2 d π j.1) +
              z.1 ⟨t, ht⟩ i * (if ⟪z.1 ⟨t, ht⟩, pFn z⟫_ℝ < z.2 ⟨t, ht⟩ then 1 else 0) ≤
              (n : ℝ) * d i} = ⋂ i : Fin m, {z : Z |
            (∑ j : Fin t, z.1 ⟨j.1, j.2.trans ht⟩ i * dualPolicyActionNat z.1 z.2 d π j.1) +
              z.1 ⟨t, ht⟩ i * (if ⟪z.1 ⟨t, ht⟩, pFn z⟫_ℝ < z.2 ⟨t, ht⟩ then 1 else 0) ≤
              (n : ℝ) * d i} by ext z; simp]
        exact MeasurableSet.iInter fun i ↦ measurableSet_le
          ((Finset.measurable_sum Finset.univ fun j _ ↦
            ((PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i).measurable.comp
              ((measurable_pi_apply _).comp measurable_fst)).mul (ih j.1 j.2)).add
            (((PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i).measurable.comp
              ((measurable_pi_apply _).comp measurable_fst)).mul hxT)) measurable_const
      rw [show (fun z : Z ↦ dualPolicyActionNat z.1 z.2 d π t) = fun z ↦
          if ∀ i : Fin m,
            (∑ j : Fin t, z.1 ⟨j.1, j.2.trans ht⟩ i * dualPolicyActionNat z.1 z.2 d π j.1) +
              z.1 ⟨t, ht⟩ i * (if ⟪z.1 ⟨t, ht⟩, pFn z⟫_ℝ < z.2 ⟨t, ht⟩ then 1 else 0) ≤
              (n : ℝ) * d i then
            (if ⟪z.1 ⟨t, ht⟩, pFn z⟫_ℝ < z.2 ⟨t, ht⟩ then 1 else 0)
          else 0 from funext fun z ↦ by
            conv_lhs => rw [dualPolicyActionNat]
            simp only [ht, ↓reduceDIte]; rfl]
      exact Measurable.ite hset hxT measurable_const
    · rw [show (fun z : (Fin n → EuclideanSpace ℝ (Fin m)) × (Fin n → ℝ) ↦
          dualPolicyActionNat z.1 z.2 d π t) = fun _ ↦ 0 from
        funext fun z ↦ by conv_lhs => rw [dualPolicyActionNat]; simp [ht]]
      exact measurable_const

theorem measurable_dualPolicyAction (d : EuclideanSpace ℝ (Fin m))
    (π : DualBasedPolicy m) (t : Fin n) :
    Measurable (fun z : (Fin n → EuclideanSpace ℝ (Fin m)) × (Fin n → ℝ) ↦
      dualPolicyAction z.1 z.2 d π t) :=
  measurable_dualPolicyActionNat d π t.1

theorem measurable_dualPolicyPrice (d : EuclideanSpace ℝ (Fin m))
    (π : DualBasedPolicy m) (t : Fin n) :
    Measurable (fun z : (Fin n → EuclideanSpace ℝ (Fin m)) × (Fin n → ℝ) ↦
      dualPolicyPrice z.1 z.2 d π t) :=
  (π.measurable_priceRule t.1).comp (measurable_pi_iff.mpr fun j ↦
    (((measurable_pi_apply _).comp measurable_fst).prodMk
      ((measurable_pi_apply _).comp measurable_snd)).prodMk
      (measurable_dualPolicyAction d π ⟨j.1, j.2.trans t.2⟩))

theorem measurable_dualPolicyLeftover (d : EuclideanSpace ℝ (Fin m))
    (π : DualBasedPolicy m) (t : ℕ) :
    Measurable (fun z : (Fin n → EuclideanSpace ℝ (Fin m)) × (Fin n → ℝ) ↦
      dualPolicyLeftover z.1 z.2 d π t) := by
  simp_rw [dualPolicyLeftover_def]
  refine measurable_const.sub (Finset.measurable_sum Finset.univ fun j _ ↦ ?_)
  by_cases hj : j.1 < t
  · simp only [hj, ↓reduceIte]
    exact (measurable_dualPolicyAction d π j).smul ((measurable_pi_apply j).comp measurable_fst)
  · simp only [hj, ↓reduceIte]; exact measurable_const

theorem measurable_dualPolicyLeftover_coord (d : EuclideanSpace ℝ (Fin m))
    (π : DualBasedPolicy m) (t : ℕ) (i : Fin m) :
    Measurable (fun z : (Fin n → EuclideanSpace ℝ (Fin m)) × (Fin n → ℝ) ↦
      dualPolicyLeftover z.1 z.2 d π t i) :=
  (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i).measurable.comp
    (measurable_dualPolicyLeftover d π t)

theorem measurable_dualPolicyRev (d : EuclideanSpace ℝ (Fin m)) (π : DualBasedPolicy m) :
    Measurable (fun z : (Fin n → EuclideanSpace ℝ (Fin m)) × (Fin n → ℝ) ↦
      dualPolicyRev z.1 z.2 d π) := by
  simp_rw [dualPolicyRev_def]
  exact Finset.measurable_sum Finset.univ fun t _ ↦
    ((measurable_pi_apply t).comp measurable_snd).mul (measurable_dualPolicyAction d π t)

theorem measurable_depletionTime (d : EuclideanSpace ℝ (Fin m))
    (π : DualBasedPolicy m) (s : ℝ) :
    Measurable (fun z : (Fin n → EuclideanSpace ℝ (Fin m)) × (Fin n → ℝ) ↦
      depletionTime z.1 z.2 d π s) := by
  let Z := (Fin n → EuclideanSpace ℝ (Fin m)) × (Fin n → ℝ)
  have hIic (k : ℕ) : MeasurableSet {z : Z | depletionTime z.1 z.2 d π s ≤ k} := by
    rw [show {z : Z | depletionTime z.1 z.2 d π s ≤ k} =
        {z | n ≤ k} ∪ ⋃ t ∈ (Finset.range n).filter (· ≤ k), ⋃ i : Fin m,
          {z | dualPolicyLeftover z.1 z.2 d π t i < s} by
      ext z; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion, Finset.mem_filter,
        Finset.mem_range, depletionTime_def]
      let S := (Finset.range n).filter fun t ↦
        ∃ i : Fin m, dualPolicyLeftover z.1 z.2 d π t i < s
      refine ⟨fun hk ↦ ?_, ?_⟩
      · rcases le_or_gt n k with hnk | hkn
        · exact .inl hnk
        · right
          rcases mem_insert.mp (Finset.min'_mem (insert n S) (insert_nonempty _ _)) with
            htop | hfilt
          · rw [htop] at hk; omega
          · obtain ⟨htn, i, hi⟩ := mem_filter.mp hfilt; exact ⟨_, ⟨mem_range.mp htn, hk⟩, i, hi⟩
      · rintro (hnk | ⟨t, ⟨htn, htk⟩, i, hi⟩)
        · exact (min'_le _ _ (mem_insert_self _ _)).trans hnk
        · exact (min'_le _ _ (mem_insert_of_mem
            (mem_filter.mpr ⟨mem_range.mpr htn, i, hi⟩))).trans htk]
    exact MeasurableSet.union (if h : n ≤ k then by simp [h] else by simp [h])
      (MeasurableSet.biUnion ((Finset.range n).filter (· ≤ k)).countable_toSet fun t _ ↦
        MeasurableSet.iUnion fun i ↦ measurableSet_lt
          (measurable_dualPolicyLeftover_coord d π t i) measurable_const)
  intro A _; rw [← Set.biUnion_of_singleton A, Set.preimage_iUnion₂]
  refine MeasurableSet.biUnion (Set.to_countable A) fun k _ ↦ ?_
  cases k with
  | zero =>
    rw [show (fun z : Z ↦ depletionTime z.1 z.2 d π s) ⁻¹' {0} =
      {z : Z | depletionTime z.1 z.2 d π s ≤ 0} by ext z; simp]; exact hIic 0
  | succ k =>
    rw [show (fun z : Z ↦ depletionTime z.1 z.2 d π s) ⁻¹' {k + 1} =
      {z : Z | depletionTime z.1 z.2 d π s ≤ k + 1} \
        {z : Z | depletionTime z.1 z.2 d π s ≤ k} by
      ext z; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_ofPred_eq]
      omega]
    exact (hIic (k + 1)).diff (hIic k)

theorem measurable_procPair {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {T : ℕ}
    (P : DiscreteRegenerativeProcess Ω μ (EuclideanSpace ℝ (Fin m) × ℝ) T) (n : ℕ) :
    Measurable (fun ω ↦
      ((fun j : Fin n ↦ (P.value j.1 ω).1), (fun j : Fin n ↦ (P.value j.1 ω).2))) :=
  (measurable_pi_iff.mpr fun j : Fin n ↦ measurable_fst.comp (P.measurable_value j.1)).prodMk
    (measurable_pi_iff.mpr fun j : Fin n ↦ measurable_snd.comp (P.measurable_value j.1))

end RegretAndPolicy

end Papers.arxiv_2209_08657

end
end
