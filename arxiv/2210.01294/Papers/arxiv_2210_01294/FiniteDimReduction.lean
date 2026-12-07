module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas Hall, Sean B. Andersson, Christos G.
   Cassandras, "Optimal Persistent Monitoring of Mobile Targets in One Dimension",
   arXiv:2210.01294, https://arxiv.org/abs/2210.01294. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_01294.SingleTargetControl
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Constructions

/-!
# Finite-Dimensional Compact Reduction and Optimal Control Existence

Formalizes the sensing-phase bound, single-target trajectory partition, compact parameter space,
`L¹`-continuity of `H`, continuity of the cost under `H`, and existence of an optimal control
(Lemma 2, Lemma 3, Eqs. (8)–(10), and Theorem 1) of `arXiv:2210.01294v1`.

## Main declarations
- `Papers.arxiv_2210_01294.maxSensingBlocks`: sharp upper bound `⌈2 * T / Δmin⌉ + 1` on distinct
  target-sensing phases per agent under `StandingAssumptions`.
- `Papers.arxiv_2210_01294.sensing_switch_time_bound`: minimum elapsed time `Δmin / 2` between
  sensing two distinct targets.
- `Papers.arxiv_2210_01294.exists_singleTarget_partition`: partition of `[0, T]` into at most
  `maxSensingBlocks T Δmin` single-target sensing intervals per agent.
- `Papers.arxiv_2210_01294.AgentParam` and `Papers.arxiv_2210_01294.ParamSpace`:
  finite-dimensional compact parameter space encoding target indices, discrete velocity signs, and
  switching times.
- `Papers.arxiv_2210_01294.paramToControl` and `Papers.arxiv_2210_01294.controlToParam`:
  parameterization maps `H` (Eq. (9)) and `T_map` (Eq. (8)).
- `Papers.arxiv_2210_01294.lem_finite_parameters`: cost non-increase `J(H(T_map(u))) ≤ J(u)`.
- `Papers.arxiv_2210_01294.paramToControl_continuous_L1`: `L¹`-continuity of `H` on
  `ParamSpace N M T Δmin` (Eq. (10)).
- `Papers.arxiv_2210_01294.lem_compact_parameter_space`: continuity of `y ↦ J(H(y))` on the
  compact parameter space together with `J(H(T_map(u))) ≤ J(u)`.
- `Papers.arxiv_2210_01294.exists_optimal_control`: existence of an optimal parameter `π*` and
  optimal control `u* = H(π*)`.

## Source correspondence
- Lemma 2 (`sections/optimal_control_characterization.tex:57-59`), Lemma 3
  (`sections/optimal_control_characterization.tex:81-87`), Eqs. (8)–(10)
  (`sections/optimal_control_characterization.tex:83-111`), and Theorem 1
  (`sections/optimal_control_characterization.tex:117-119`).
-/

public section

namespace Papers.arxiv_2210_01294

open MeasureTheory Set

/-! ### Sensing-Phase Separation and Partition (Lemma 2) -/

/-- Upper bound `⌈2 * T / Δmin⌉ + 1` on the number of distinct target-sensing phases of a single
agent on `[0, T]` under `StandingAssumptions`. -/
@[expose] noncomputable def maxSensingBlocks (T Δmin : ℝ) : ℕ :=
  Nat.ceil (2 * T / Δmin) + 1

lemma maxSensingBlocks_def (T Δmin : ℝ) :
    maxSensingBlocks T Δmin = Nat.ceil (2 * T / Δmin) + 1 :=
  rfl

lemma maxSensingBlocks_pos (T Δmin : ℝ) : 0 < maxSensingBlocks T Δmin :=
  Nat.succ_pos _

instance instNeZeroMaxSensingBlocks (T Δmin : ℝ) : NeZero (maxSensingBlocks T Δmin) :=
  ⟨Nat.succ_ne_zero _⟩

private lemma target_continuous' {N M : ℕ} {T : ℝ} {r : Fin N → ℝ} {dϑ ϑ : Fin M → ℝ → ℝ}
    {Δmin : ℝ} (hSA : StandingAssumptions T r dϑ ϑ Δmin) (i : Fin M) :
    Continuous (ϑ i) :=
  continuous_iff_continuousAt.2 fun t ↦ (hSA.target_hasDerivAt i t).continuousAt

private lemma target_abs_sub_le' {N M : ℕ} {T : ℝ} {r : Fin N → ℝ} {dϑ ϑ : Fin M → ℝ → ℝ}
    {Δmin : ℝ} (hSA : StandingAssumptions T r dϑ ϑ Δmin) (i : Fin M) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) T) (hb : b ∈ Icc (0 : ℝ) T) :
    |ϑ i b - ϑ i a| ≤ |b - a| := by
  have hbnd : ∀ x ∈ uIcc a b, ‖dϑ i x‖ ≤ (1 : ℝ) := fun x hx ↦ by
    rw [Real.norm_eq_abs]; exact hSA.target_vel_bound x (uIcc_subset_Icc ha hb hx) i
  have h := (convex_uIcc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ ↦ (hSA.target_hasDerivAt i x).hasDerivWithinAt) hbnd left_mem_uIcc right_mem_uIcc
  simpa [Real.norm_eq_abs] using h

/-- Minimum elapsed time `Δmin / 2` required for an agent with speed `≤ 1` to switch from
sensing target `i₁` to sensing a distinct target `i₂` whose speeds are bounded by `1`. -/
theorem sensing_switch_time_bound {N M : ℕ} {T : ℝ} {r : Fin N → ℝ} {dϑ ϑ : Fin M → ℝ → ℝ}
    {Δmin : ℝ} (hSA : StandingAssumptions T r dϑ ϑ Δmin) (s₀ : Fin N → ℝ)
    {u : Fin N → ℝ → ℝ} {j : Fin N} (hu : u j ∈ AdmissibleControl T)
    {i₁ i₂ : Fin M} (hne : i₁ ≠ i₂) {t_a t_b : ℝ}
    (hta : t_a ∈ Icc (0 : ℝ) T) (htb : t_b ∈ Icc (0 : ℝ) T) (hab : t_a ≤ t_b)
    (hs1 : |ϑ i₁ t_a - agentTraj s₀ u j t_a| ≤ r j)
    (hs2 : |ϑ i₂ t_b - agentTraj s₀ u j t_b| ≤ r j) :
    Δmin / 2 ≤ t_b - t_a := by
  have hsep := hSA.target_sep t_a hta i₁ i₂ hne j
  have hs_diff : |agentTraj s₀ u j t_b - agentTraj s₀ u j t_a| ≤ t_b - t_a := by
    simpa [abs_of_nonneg (sub_nonneg.2 hab)] using agentTraj_abs_sub_le s₀ hu hta htb
  have hϑ_diff : |ϑ i₂ t_b - ϑ i₂ t_a| ≤ t_b - t_a := by
    simpa [abs_of_nonneg (sub_nonneg.2 hab)] using target_abs_sub_le' hSA i₂ hta htb
  have hdecomp : ϑ i₁ t_a - ϑ i₂ t_a =
      (ϑ i₁ t_a - agentTraj s₀ u j t_a) - (agentTraj s₀ u j t_b - agentTraj s₀ u j t_a) -
        (ϑ i₂ t_b - agentTraj s₀ u j t_b) + (ϑ i₂ t_b - ϑ i₂ t_a) := by
    ring
  have htri : |ϑ i₁ t_a - ϑ i₂ t_a| ≤
      |ϑ i₁ t_a - agentTraj s₀ u j t_a| + |agentTraj s₀ u j t_b - agentTraj s₀ u j t_a| +
        |ϑ i₂ t_b - agentTraj s₀ u j t_b| + |ϑ i₂ t_b - ϑ i₂ t_a| := by
    rw [hdecomp]
    calc |(ϑ i₁ t_a - agentTraj s₀ u j t_a) - (agentTraj s₀ u j t_b - agentTraj s₀ u j t_a) -
            (ϑ i₂ t_b - agentTraj s₀ u j t_b) + (ϑ i₂ t_b - ϑ i₂ t_a)|
        ≤ |(ϑ i₁ t_a - agentTraj s₀ u j t_a) - (agentTraj s₀ u j t_b - agentTraj s₀ u j t_a) -
            (ϑ i₂ t_b - agentTraj s₀ u j t_b)| + |ϑ i₂ t_b - ϑ i₂ t_a| := abs_add_le _ _
      _ ≤ |(ϑ i₁ t_a - agentTraj s₀ u j t_a) - (agentTraj s₀ u j t_b - agentTraj s₀ u j t_a)| +
            |ϑ i₂ t_b - agentTraj s₀ u j t_b| + |ϑ i₂ t_b - ϑ i₂ t_a| := by
          linarith [abs_sub ((ϑ i₁ t_a - agentTraj s₀ u j t_a) -
            (agentTraj s₀ u j t_b - agentTraj s₀ u j t_a)) (ϑ i₂ t_b - agentTraj s₀ u j t_b)]
      _ ≤ |ϑ i₁ t_a - agentTraj s₀ u j t_a| + |agentTraj s₀ u j t_b - agentTraj s₀ u j t_a| +
            |ϑ i₂ t_b - agentTraj s₀ u j t_b| + |ϑ i₂ t_b - ϑ i₂ t_a| := by
          linarith [abs_sub (ϑ i₁ t_a - agentTraj s₀ u j t_a)
            (agentTraj s₀ u j t_b - agentTraj s₀ u j t_a)]
  linarith

private lemma isCompact_sensingSet {N M : ℕ} {T : ℝ} {r : Fin N → ℝ} {dϑ ϑ : Fin M → ℝ → ℝ}
    {Δmin : ℝ} (hSA : StandingAssumptions T r dϑ ϑ Δmin) (s₀ : Fin N → ℝ)
    {u : Fin N → ℝ → ℝ} {j : Fin N} (hu : u j ∈ AdmissibleControl T)
    (i : Fin M) {a : ℝ} (ha0 : 0 ≤ a) :
    IsCompact { t ∈ Icc a T | |ϑ i t - agentTraj s₀ u j t| ≤ r j } := by
  have hsub : Icc a T ⊆ Icc (0 : ℝ) T := Icc_subset_Icc_left ha0
  have hcont : ContinuousOn (fun t ↦ |ϑ i t - agentTraj s₀ u j t|) (Icc a T) :=
    (((target_continuous' hSA i).continuousOn.mono hsub).sub
      ((agentTraj_continuousOn s₀ hu).mono hsub)).abs
  have heq : { t ∈ Icc a T | |ϑ i t - agentTraj s₀ u j t| ≤ r j } =
      Icc a T ∩ (Icc a T ∩ (fun t ↦ |ϑ i t - agentTraj s₀ u j t|) ⁻¹' Iic (r j)) := by
    ext t; simp
  rw [heq]
  exact isCompact_Icc.inter_right (hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)

private lemma singleTarget_one_step {N M : ℕ} {T : ℝ} {r : Fin N → ℝ} {dϑ ϑ : Fin M → ℝ → ℝ}
    {Δmin : ℝ} (hSA : StandingAssumptions T r dϑ ϑ Δmin) [NeZero M] (s₀ : Fin N → ℝ)
    {u : Fin N → ℝ → ℝ} {j : Fin N} (hu : u j ∈ AdmissibleControl T)
    {a : ℝ} (ha : a ∈ Icc (0 : ℝ) T) :
    ∃ b ∈ Icc a T, ∃ i : Fin M,
      (∀ t ∈ Ioo a b, ∀ i' ≠ i, r j ≤ |ϑ i' t - agentTraj s₀ u j t|) ∧
      (b = T ∨ Δmin / 2 ≤ b - a) := by
  classical
  let E : Set ℝ := ⋃ i : Fin M, { t ∈ Icc a T | |ϑ i t - agentTraj s₀ u j t| ≤ r j }
  have hE_comp : IsCompact E := isCompact_iUnion fun i ↦ isCompact_sensingSet hSA s₀ hu i ha.1
  by_cases hE : E.Nonempty
  · obtain ⟨t₁, ht₁E, ht₁_le⟩ := hE_comp.exists_isLeast hE
    rw [mem_iUnion] at ht₁E
    rcases ht₁E with ⟨i₁, ht₁Icc, hs₁⟩
    let F : Set ℝ := ⋃ i' ∈ ({i' : Fin M | i' ≠ i₁} : Set (Fin M)),
      { t ∈ Icc t₁ T | |ϑ i' t - agentTraj s₀ u j t| ≤ r j }
    have hF_comp : IsCompact F :=
      (Set.toFinite _).isCompact_biUnion fun i' _ ↦
        isCompact_sensingSet hSA s₀ hu i' (le_trans ha.1 ht₁Icc.1)
    by_cases hF : F.Nonempty
    · obtain ⟨b, hbF, hb_le⟩ := hF_comp.exists_isLeast hF
      rw [mem_iUnion₂] at hbF
      rcases hbF with ⟨i₂, hne₂, hbIcc, hs₂⟩
      refine ⟨b, ⟨le_trans ht₁Icc.1 hbIcc.1, hbIcc.2⟩, i₁, ?_, Or.inr ?_⟩
      · intro t ht i' hi'
        by_cases hlt : t < t₁
        · by_contra hlt_r
          push Not at hlt_r
          have htE : t ∈ E := mem_iUnion.2 ⟨i', ⟨ht.1.le, le_trans ht.2.le hbIcc.2⟩, hlt_r.le⟩
          exact not_lt_of_ge (ht₁_le htE) hlt
        · push Not at hlt
          by_contra hlt_r
          push Not at hlt_r
          have htF : t ∈ F :=
            mem_iUnion₂.2 ⟨i', hi', ⟨hlt, le_trans ht.2.le hbIcc.2⟩, hlt_r.le⟩
          exact not_lt_of_ge (hb_le htF) ht.2
      · have hstep := sensing_switch_time_bound hSA s₀ hu (Ne.symm hne₂)
          ⟨le_trans ha.1 ht₁Icc.1, ht₁Icc.2⟩ ⟨le_trans ha.1 (le_trans ht₁Icc.1 hbIcc.1), hbIcc.2⟩
          hbIcc.1 hs₁ hs₂
        linarith [ht₁Icc.1]
    · refine ⟨T, right_mem_Icc.2 ha.2, i₁, ?_, Or.inl rfl⟩
      intro t ht i' hi'
      by_cases hlt : t < t₁
      · by_contra hlt_r
        push Not at hlt_r
        have htE : t ∈ E := mem_iUnion.2 ⟨i', ⟨ht.1.le, ht.2.le⟩, hlt_r.le⟩
        exact not_lt_of_ge (ht₁_le htE) hlt
      · push Not at hlt
        by_contra hlt_r
        push Not at hlt_r
        exact hF ⟨t, mem_iUnion₂.2 ⟨i', hi', ⟨hlt, ht.2.le⟩, hlt_r.le⟩⟩
  · refine ⟨T, right_mem_Icc.2 ha.2, 0, ?_, Or.inl rfl⟩
    intro t ht i' _
    by_contra hlt_r
    push Not at hlt_r
    exact hE ⟨t, mem_iUnion.2 ⟨i', ⟨ht.1.le, ht.2.le⟩, hlt_r.le⟩⟩

/-- Existence of a partition of `[0, T]` into at most `maxSensingBlocks T Δmin` intervals on each
of which agent `j` senses at most one target (Lemma 2,
`sections/optimal_control_characterization.tex:57-59`). -/
theorem exists_singleTarget_partition {N M : ℕ} {T : ℝ} {r : Fin N → ℝ}
    {dϑ ϑ : Fin M → ℝ → ℝ} {Δmin : ℝ} (hSA : StandingAssumptions T r dϑ ϑ Δmin) [NeZero M]
    (s₀ : Fin N → ℝ) {u : Fin N → ℝ → ℝ} {j : Fin N} (hu : u j ∈ AdmissibleControl T) :
    ∃ (tBar : Fin (maxSensingBlocks T Δmin + 1) → ℝ)
      (idx : Fin (maxSensingBlocks T Δmin) → Fin M),
      tBar 0 = 0 ∧
      tBar (Fin.last (maxSensingBlocks T Δmin)) = T ∧
      (∀ ℓ : Fin (maxSensingBlocks T Δmin), tBar ℓ.castSucc ≤ tBar ℓ.succ) ∧
      (∀ ℓ : Fin (maxSensingBlocks T Δmin),
        ∀ t ∈ Ioo (tBar ℓ.castSucc) (tBar ℓ.succ),
          ∀ i' ≠ idx ℓ, r j ≤ |ϑ i' t - agentTraj s₀ u j t|) := by
  classical
  have hStep : ∀ a : { x : ℝ // x ∈ Icc (0 : ℝ) T },
      ∃ (b : { x : ℝ // x ∈ Icc (0 : ℝ) T }) (i : Fin M),
        a.1 ≤ b.1 ∧
        (∀ t ∈ Ioo a.1 b.1, ∀ i' ≠ i, r j ≤ |ϑ i' t - agentTraj s₀ u j t|) ∧
        (b.1 = T ∨ Δmin / 2 ≤ b.1 - a.1) := by
    intro a
    obtain ⟨b, hb, i, hsingle, hprog⟩ := singleTarget_one_step hSA s₀ hu a.2
    exact ⟨⟨b, ⟨le_trans a.2.1 hb.1, hb.2⟩⟩, i, hb.1, hsingle, hprog⟩
  let nextPt : { x : ℝ // x ∈ Icc (0 : ℝ) T } → { x : ℝ // x ∈ Icc (0 : ℝ) T } :=
    fun a ↦ (hStep a).choose
  let nextIdx : { x : ℝ // x ∈ Icc (0 : ℝ) T } → Fin M :=
    fun a ↦ (hStep a).choose_spec.choose
  have hNextSpec : ∀ a,
      a.1 ≤ (nextPt a).1 ∧
      (∀ t ∈ Ioo a.1 (nextPt a).1, ∀ i' ≠ nextIdx a, r j ≤ |ϑ i' t - agentTraj s₀ u j t|) ∧
      ((nextPt a).1 = T ∨ Δmin / 2 ≤ (nextPt a).1 - a.1) :=
    fun a ↦ (hStep a).choose_spec.choose_spec
  let seq : ℕ → { x : ℝ // x ∈ Icc (0 : ℝ) T } :=
    Nat.rec ⟨0, left_mem_Icc.2 hSA.pos_T.le⟩ fun _ a ↦ nextPt a
  have hseq_mono : ∀ k₁ k₂ : ℕ, k₁ ≤ k₂ → (seq k₁).1 ≤ (seq k₂).1 := by
    intro k₁ k₂ hle
    induction hle with
    | refl => exact le_rfl
    | @step m _ ih => exact le_trans ih (hNextSpec (seq m)).1
  set n := maxSensingBlocks T Δmin
  have hseq_end : (seq n).1 = T := by
    by_contra hneT
    have hltT : (seq n).1 < T := lt_of_le_of_ne (seq n).2.2 hneT
    have hsum : ∀ k ≤ n, (k : ℝ) * (Δmin / 2) ≤ (seq k).1 := by
      intro k hk
      induction k with
      | zero => simp [seq]
      | succ k ih =>
        have hk_le : k ≤ n := Nat.le_of_succ_le hk
        have hstep_ne : (seq (k + 1)).1 ≠ T :=
          ne_of_lt (lt_of_le_of_lt (hseq_mono (k + 1) n hk) hltT)
        have hinc : Δmin / 2 ≤ (seq (k + 1)).1 - (seq k).1 := by
          rcases (hNextSpec (seq k)).2.2 with hT | hΔ
          · exact absurd hT hstep_ne
          · exact hΔ
        have ih' := ih hk_le
        push_cast
        linarith
    have hceil : 2 * T / Δmin ≤ (Nat.ceil (2 * T / Δmin) : ℝ) := Nat.le_ceil _
    have hmul : 2 * T ≤ (Nat.ceil (2 * T / Δmin) : ℝ) * Δmin :=
      (div_le_iff₀ hSA.pos_Δmin).1 hceil
    have hn_ge : (n : ℝ) * (Δmin / 2) ≤ (seq n).1 := hsum n le_rfl
    have hn_eq : (n : ℝ) = (Nat.ceil (2 * T / Δmin) : ℝ) + 1 := by
      dsimp [n, maxSensingBlocks]; push_cast; ring
    have hΔpos : 0 < Δmin / 2 := half_pos hSA.pos_Δmin
    nlinarith
  refine ⟨fun k ↦ (seq k.val).1, fun ℓ ↦ nextIdx (seq ℓ.val), rfl, hseq_end,
    fun ℓ ↦ (hNextSpec (seq ℓ.val)).1,
    fun ℓ t ht i' hi' ↦ (hNextSpec (seq ℓ.val)).2.1 t ht i' hi'⟩

/-! ### Compact Finite-Dimensional Parameter Space (Lemma 3) -/

/-- Discrete sign flag decoder mapping `0 ↦ -1`, `1 ↦ 0`, and `2 ↦ 1`. -/
def signFlagToReal (c : Fin 3) : ℝ :=
  if c = 0 then -1 else if c = 1 then 0 else 1

/-- Discrete sign flag encoder mapping `x < 0 ↦ 0`, `x = 0 ↦ 1`, and `x > 0 ↦ 2`. -/
noncomputable def realToSignFlag (x : ℝ) : Fin 3 :=
  if x < 0 then 0 else if x = 0 then 1 else 2

@[simp]
lemma signFlagToReal_zero : signFlagToReal 0 = -1 := by
  simp [signFlagToReal]

@[simp]
lemma signFlagToReal_one : signFlagToReal 1 = 0 := by
  simp [signFlagToReal]

@[simp]
lemma signFlagToReal_two : signFlagToReal 2 = 1 := by
  simp [signFlagToReal]

@[simp]
lemma signFlagToReal_realToSignFlag (x : ℝ) :
    signFlagToReal (realToSignFlag x) = Real.sign x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simp [realToSignFlag, hx, Real.sign_of_neg hx]
  · simp [realToSignFlag, Real.sign_zero]
  · have hnot1 : ¬ x < 0 := not_lt_of_gt hx
    have hnot2 : x ≠ 0 := ne_of_gt hx
    simp [realToSignFlag, hnot1, hnot2, Real.sign_of_pos hx]

lemma signFlagToReal_mem_Icc (c : Fin 3) : signFlagToReal c ∈ Icc (-1 : ℝ) 1 := by
  fin_cases c <;> simp

/-- Finite-dimensional bang-track-bang parameter tuple for a single agent over `n` phases. -/
@[ext] structure AgentParam (M n : ℕ) (T : ℝ) where
  /-- Target index `i_ℓ` tracked during phase `ℓ`. -/
  targetIdx : Fin n → Fin M
  /-- Initial bang-control sign flag `γ_{1,ℓ} ∈ {-1, 0, 1}` on `[t̄_{ℓ-1}, ť_ℓ)`. -/
  sign1 : Fin n → Fin 3
  /-- Terminal bang-control sign flag `γ_{2,ℓ} ∈ {-1, 0, 1}` on `[t̂_ℓ, t̄_ℓ)`. -/
  sign2 : Fin n → Fin 3
  /-- Phase boundary times `0 = t̄_0 ≤ t̄_1 ≤ ⋯ ≤ t̄_n = T`. -/
  tBar : Fin (n + 1) → ℝ
  /-- Tracking start times `ť_ℓ` within phase `ℓ`. -/
  tCheck : Fin n → ℝ
  /-- Tracking end times `t̂_ℓ` within phase `ℓ`. -/
  tHat : Fin n → ℝ
  tBar_zero : tBar 0 = 0
  tBar_last : tBar (Fin.last n) = T
  ordered : ∀ ℓ : Fin n,
    tBar ℓ.castSucc ≤ tCheck ℓ ∧ tCheck ℓ ≤ tHat ℓ ∧ tHat ℓ ≤ tBar ℓ.succ

/-- Full `N`-agent compact parameter space `Y` (Lemma 3,
`sections/optimal_control_characterization.tex:81-87`). -/
@[expose] noncomputable def ParamSpace (N M : ℕ) (T Δmin : ℝ) :=
  Fin N → AgentParam M (maxSensingBlocks T Δmin) T

/-- Embedding of `AgentParam M n T` into its ambient finite-dimensional product space. -/
def agentParamEmbed (M n : ℕ) (T : ℝ) (p : AgentParam M n T) :
    (Fin n → Fin M) × (Fin n → Fin 3) × (Fin n → Fin 3) ×
      (Fin (n + 1) → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) :=
  (p.targetIdx, p.sign1, p.sign2, p.tBar, p.tCheck, p.tHat)

lemma agentParamEmbed_injective (M n : ℕ) (T : ℝ) : Function.Injective (agentParamEmbed M n T) := by
  intro p₁ p₂ h
  simp only [agentParamEmbed, Prod.mk.injEq] at h
  rcases h with ⟨h1, h2, h3, h4, h5, h6⟩
  exact AgentParam.ext h1 h2 h3 h4 h5 h6

instance instTopologicalSpaceAgentParam (M n : ℕ) (T : ℝ) :
    TopologicalSpace (AgentParam M n T) :=
  let _ : TopologicalSpace (Fin M) := ⊥
  let _ : TopologicalSpace (Fin 3) := ⊥
  TopologicalSpace.induced (agentParamEmbed M n T) inferInstance

noncomputable instance instTopologicalSpaceParamSpace (N M : ℕ) (T Δmin : ℝ) :
    TopologicalSpace (ParamSpace N M T Δmin) :=
  Pi.topologicalSpace

lemma agentParam_nonempty {M n : ℕ} [NeZero M] [NeZero n] {T : ℝ} (hT : 0 ≤ T) :
    Nonempty (AgentParam M n T) := by
  have hlast : Fin.last n ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_last, Fin.val_zero] at hv
    exact NeZero.ne n hv
  refine ⟨⟨fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ 1, fun k ↦ if k = 0 then 0 else T,
    fun _ ↦ T, fun _ ↦ T, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
    ite_eq_right_iff.mpr fun h ↦ absurd h hlast, fun ℓ ↦ ?_⟩⟩
  have hsucc : ℓ.succ ≠ 0 := Fin.succ_ne_zero ℓ
  by_cases hcast : ℓ.castSucc = 0
  · simp [hcast, hsucc, hT]
  · simp [hcast, hsucc]

/-- Nonemptiness of `ParamSpace N M T Δmin` when `M ≥ 1` and `0 ≤ T`. -/
theorem paramSpace_nonempty {N M : ℕ} [NeZero M] {T Δmin : ℝ} (hT : 0 ≤ T) :
    Nonempty (ParamSpace N M T Δmin) :=
  ⟨fun _ ↦ Classical.choice (agentParam_nonempty hT)⟩

private lemma agentParam_tBar_mono {M n : ℕ} {T : ℝ} (p : AgentParam M n T)
    {a b : Fin (n + 1)} (hab : a ≤ b) : p.tBar a ≤ p.tBar b := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, b.val = a.val + m := Nat.exists_eq_add_of_le hab
  induction m generalizing b with
  | zero =>
    have : a = b := Fin.ext (by omega)
    subst this; exact le_rfl
  | succ m ih =>
    have hlt : a.val + m < n := by omega
    let ℓ : Fin n := ⟨a.val + m, hlt⟩
    have h1 : p.tBar a ≤ p.tBar ℓ.castSucc := ih (Nat.le_add_right _ _) rfl
    have h2 : p.tBar ℓ.castSucc ≤ p.tBar ℓ.succ :=
      le_trans (p.ordered ℓ).1 (le_trans (p.ordered ℓ).2.1 (p.ordered ℓ).2.2)
    have hsucc_eq : ℓ.succ = b := Fin.ext (by dsimp [ℓ]; omega)
    rw [← hsucc_eq]
    exact le_trans h1 h2

private lemma agentParam_times_mem_Icc {M n : ℕ} {T : ℝ} (p : AgentParam M n T) :
    (∀ k : Fin (n + 1), p.tBar k ∈ Icc (0 : ℝ) T) ∧
    (∀ ℓ : Fin n, p.tCheck ℓ ∈ Icc (0 : ℝ) T) ∧
    (∀ ℓ : Fin n, p.tHat ℓ ∈ Icc (0 : ℝ) T) := by
  have htBar : ∀ k : Fin (n + 1), p.tBar k ∈ Icc (0 : ℝ) T := by
    intro k
    refine ⟨?_, ?_⟩
    · calc (0 : ℝ) = p.tBar 0 := p.tBar_zero.symm
        _ ≤ p.tBar k := agentParam_tBar_mono p (Fin.zero_le k)
    · calc p.tBar k ≤ p.tBar (Fin.last n) := agentParam_tBar_mono p (Fin.le_last k)
        _ = T := p.tBar_last
  refine ⟨htBar, fun ℓ ↦ ?_, fun ℓ ↦ ?_⟩
  · exact ⟨le_trans (htBar ℓ.castSucc).1 (p.ordered ℓ).1,
      le_trans (le_trans (p.ordered ℓ).2.1 (p.ordered ℓ).2.2) (htBar ℓ.succ).2⟩
  · exact ⟨le_trans (htBar ℓ.castSucc).1 (le_trans (p.ordered ℓ).1 (p.ordered ℓ).2.1),
      le_trans (p.ordered ℓ).2.2 (htBar ℓ.succ).2⟩

private lemma agentParam_isCompact (M n : ℕ) (T : ℝ) :
    IsCompact (Set.univ : Set (AgentParam M n T)) := by
  let _ : TopologicalSpace (Fin M) := ⊥
  let _ : TopologicalSpace (Fin 3) := ⊥
  have : DiscreteTopology (Fin M) := ⟨rfl⟩
  have : DiscreteTopology (Fin 3) := ⟨rfl⟩
  by_cases hT : 0 ≤ T
  · let K1 : Set (Fin (n + 1) → ℝ) := Set.pi univ fun _ ↦ Icc (0 : ℝ) T
    let K2 : Set (Fin n → ℝ) := Set.pi univ fun _ ↦ Icc (0 : ℝ) T
    let K : Set ((Fin n → Fin M) × (Fin n → Fin 3) × (Fin n → Fin 3) ×
        (Fin (n + 1) → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)) :=
      univ ×ˢ univ ×ˢ univ ×ˢ K1 ×ˢ K2 ×ˢ K2
    have hK1 : IsCompact K1 := isCompact_univ_pi fun _ ↦ isCompact_Icc
    have hK2 : IsCompact K2 := isCompact_univ_pi fun _ ↦ isCompact_Icc
    have hK : IsCompact K :=
      isCompact_univ.prod (isCompact_univ.prod (isCompact_univ.prod
        (hK1.prod (hK2.prod hK2))))
    let htb : (Fin n → Fin M) × (Fin n → Fin 3) × (Fin n → Fin 3) ×
        (Fin (n + 1) → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) → Fin (n + 1) → ℝ :=
      fun y ↦ y.2.2.2.1
    let htc : (Fin n → Fin M) × (Fin n → Fin 3) × (Fin n → Fin 3) ×
        (Fin (n + 1) → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) → Fin n → ℝ :=
      fun y ↦ y.2.2.2.2.1
    let hth : (Fin n → Fin M) × (Fin n → Fin 3) × (Fin n → Fin 3) ×
        (Fin (n + 1) → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) → Fin n → ℝ :=
      fun y ↦ y.2.2.2.2.2
    have htb_cont : Continuous htb :=
      continuous_fst.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
    have htc_cont : Continuous htc :=
      continuous_fst.comp (continuous_snd.comp (continuous_snd.comp
        (continuous_snd.comp continuous_snd)))
    have hth_cont : Continuous hth :=
      continuous_snd.comp (continuous_snd.comp (continuous_snd.comp
        (continuous_snd.comp continuous_snd)))
    have hrange_eq : Set.range (agentParamEmbed M n T) =
        { y | htb y 0 = 0 } ∩ ({ y | htb y (Fin.last n) = T } ∩
          ⋂ ℓ : Fin n,
            ({ y | htb y ℓ.castSucc ≤ htc y ℓ } ∩
              ({ y | htc y ℓ ≤ hth y ℓ } ∩ { y | hth y ℓ ≤ htb y ℓ.succ }))) := by
      ext ⟨idx, s1, s2, tb, tc, th⟩
      simp only [agentParamEmbed, htb, htc, hth, mem_range, Prod.mk.injEq, mem_inter_iff,
        mem_iInter, mem_ofPred_eq]
      constructor
      · rintro ⟨p, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact ⟨p.tBar_zero, p.tBar_last, p.ordered⟩
      · rintro ⟨h0, hlast, hord⟩
        exact ⟨⟨idx, s1, s2, tb, tc, th, h0, hlast, hord⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hclosed : IsClosed (Set.range (agentParamEmbed M n T)) := by
      rw [hrange_eq]
      refine (isClosed_eq (continuous_pi_iff.1 htb_cont 0)
          (continuous_const (y := (0 : ℝ)))).inter
        ((isClosed_eq (continuous_pi_iff.1 htb_cont (Fin.last n))
          (continuous_const (y := (T : ℝ)))).inter
          (isClosed_iInter fun ℓ ↦ ?_))
      exact (isClosed_le (continuous_pi_iff.1 htb_cont ℓ.castSucc)
          (continuous_pi_iff.1 htc_cont ℓ)).inter
        ((isClosed_le (continuous_pi_iff.1 htc_cont ℓ)
            (continuous_pi_iff.1 hth_cont ℓ)).inter
          (isClosed_le (continuous_pi_iff.1 hth_cont ℓ)
            (continuous_pi_iff.1 htb_cont ℓ.succ)))
    have hsub : Set.range (agentParamEmbed M n T) ⊆ K := by
      rintro _ ⟨p, rfl⟩
      obtain ⟨h1, h2, h3⟩ := agentParam_times_mem_Icc p
      exact ⟨trivial, trivial, trivial, fun k _ ↦ h1 k, fun ℓ _ ↦ h2 ℓ, fun ℓ _ ↦ h3 ℓ⟩
    have hind : Topology.IsInducing (agentParamEmbed M n T) := ⟨rfl⟩
    rw [hind.isCompact_iff, Set.image_univ]
    exact hK.of_isClosed_subset hclosed hsub
  · push Not at hT
    have hemp : (Set.univ : Set (AgentParam M n T)) = ∅ := by
      ext p
      simp only [mem_univ, mem_empty_iff_false, iff_false]
      obtain ⟨h1, _, _⟩ := agentParam_times_mem_Icc p
      linarith [(h1 0).1, (h1 0).2]
    rw [hemp]
    exact isCompact_empty

/-- Compactness of the finite-dimensional parameter space `ParamSpace N M T Δmin`
(Lemma 3, `sections/optimal_control_characterization.tex:81-87`). -/
theorem paramSpace_isCompact (N M : ℕ) (T Δmin : ℝ) :
    IsCompact (Set.univ : Set (ParamSpace N M T Δmin)) := by
  dsimp only [ParamSpace]
  have huniv : (Set.univ : Set (Fin N → AgentParam M (maxSensingBlocks T Δmin) T)) =
      Set.pi univ fun _ ↦ (Set.univ : Set (AgentParam M (maxSensingBlocks T Δmin) T)) := by
    ext x; simp
  rw [huniv]
  exact isCompact_univ_pi fun _ ↦ agentParam_isCompact M (maxSensingBlocks T Δmin) T

/-! ### Parameterization Maps `H` and `T_map` (Lemma 2, Eqs. (8)–(9)) -/

/-- Single-agent piecewise bang-track-bang control induced by `p : AgentParam M n T` (Eq. (9)). -/
noncomputable def agentParamToControl {M n : ℕ} {T : ℝ}
    (dϑ : Fin M → ℝ → ℝ) (p : AgentParam M n T) (t : ℝ) : ℝ :=
  ∑ ℓ : Fin n,
    ((Ico (p.tBar ℓ.castSucc) (p.tCheck ℓ)).indicator (fun _ ↦ signFlagToReal (p.sign1 ℓ)) t +
      (Ico (p.tCheck ℓ) (p.tHat ℓ)).indicator (dϑ (p.targetIdx ℓ)) t +
      (Ico (p.tHat ℓ) (p.tBar ℓ.succ)).indicator (fun _ ↦ signFlagToReal (p.sign2 ℓ)) t)

lemma agentParamToControl_def {M n : ℕ} {T : ℝ}
    (dϑ : Fin M → ℝ → ℝ) (p : AgentParam M n T) (t : ℝ) :
    agentParamToControl dϑ p t =
      ∑ ℓ : Fin n,
        ((Ico (p.tBar ℓ.castSucc) (p.tCheck ℓ)).indicator (fun _ ↦ signFlagToReal (p.sign1 ℓ)) t +
          (Ico (p.tCheck ℓ) (p.tHat ℓ)).indicator (dϑ (p.targetIdx ℓ)) t +
          (Ico (p.tHat ℓ) (p.tBar ℓ.succ)).indicator (fun _ ↦ signFlagToReal (p.sign2 ℓ)) t) := by
  exact agentParamToControl.eq_1 dϑ p t

/-- Parameter-to-control map `H : ParamSpace N M T Δmin → (Fin N → ℝ → ℝ)` (Eq. (9)). -/
noncomputable def paramToControl {N M : ℕ} {T Δmin : ℝ}
    (dϑ : Fin M → ℝ → ℝ) (π : ParamSpace N M T Δmin) : Fin N → ℝ → ℝ :=
  fun j ↦ agentParamToControl dϑ (π j)

lemma paramToControl_def {N M : ℕ} {T Δmin : ℝ}
    (dϑ : Fin M → ℝ → ℝ) (π : ParamSpace N M T Δmin) (j : Fin N) :
    paramToControl dϑ π j = agentParamToControl dϑ (π j) := by
  simp only [paramToControl]

private lemma agentParam_blocks_disjoint {M n : ℕ} {T : ℝ} (p : AgentParam M n T)
    {ℓ₁ ℓ₂ : Fin n} (hne : ℓ₁ ≠ ℓ₂) :
    Disjoint (Ico (p.tBar ℓ₁.castSucc) (p.tBar ℓ₁.succ))
      (Ico (p.tBar ℓ₂.castSucc) (p.tBar ℓ₂.succ)) := by
  rw [Set.disjoint_left]
  intro t ht1 ht2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : p.tBar ℓ₁.succ ≤ p.tBar ℓ₂.castSucc :=
      agentParam_tBar_mono p (Nat.succ_le_of_lt hlt)
    linarith [ht1.2, ht2.1]
  · have hle : p.tBar ℓ₂.succ ≤ p.tBar ℓ₁.castSucc :=
      agentParam_tBar_mono p (Nat.succ_le_of_lt hgt)
    linarith [ht2.2, ht1.1]

private lemma agentParamToControl_eq_on_block {M n : ℕ} {T : ℝ}
    (dϑ : Fin M → ℝ → ℝ) (p : AgentParam M n T) (ℓ : Fin n) {t : ℝ}
    (ht : t ∈ Ico (p.tBar ℓ.castSucc) (p.tBar ℓ.succ)) :
    agentParamToControl dϑ p t =
      (Ico (p.tBar ℓ.castSucc) (p.tCheck ℓ)).indicator (fun _ ↦ signFlagToReal (p.sign1 ℓ)) t +
      (Ico (p.tCheck ℓ) (p.tHat ℓ)).indicator (dϑ (p.targetIdx ℓ)) t +
      (Ico (p.tHat ℓ) (p.tBar ℓ.succ)).indicator (fun _ ↦ signFlagToReal (p.sign2 ℓ)) t := by
  rw [agentParamToControl, Finset.sum_eq_single ℓ]
  · intro ℓ' _ hne
    have hdisj : Disjoint (Ico (p.tBar ℓ.castSucc) (p.tBar ℓ.succ))
        (Ico (p.tBar ℓ'.castSucc) (p.tBar ℓ'.succ)) :=
      agentParam_blocks_disjoint p (Ne.symm hne)
    have hnot : t ∉ Ico (p.tBar ℓ'.castSucc) (p.tBar ℓ'.succ) :=
      Set.disjoint_left.1 hdisj ht
    have h1 : t ∉ Ico (p.tBar ℓ'.castSucc) (p.tCheck ℓ') := fun h ↦
      hnot ⟨h.1, lt_of_lt_of_le h.2 (le_trans (p.ordered ℓ').2.1 (p.ordered ℓ').2.2)⟩
    have h2 : t ∉ Ico (p.tCheck ℓ') (p.tHat ℓ') := fun h ↦
      hnot ⟨le_trans (p.ordered ℓ').1 h.1, lt_of_lt_of_le h.2 (p.ordered ℓ').2.2⟩
    have h3 : t ∉ Ico (p.tHat ℓ') (p.tBar ℓ'.succ) := fun h ↦
      hnot ⟨le_trans (p.ordered ℓ').1 (le_trans (p.ordered ℓ').2.1 h.1), h.2⟩
    simp [h1, h2, h3]
  · intro hmem; exact absurd (Finset.mem_univ ℓ) hmem

private lemma agentParamToControl_mem_admissibleControl {M n : ℕ} {T : ℝ}
    {dϑ : Fin M → ℝ → ℝ} (hdϑ_meas : ∀ i, Measurable (dϑ i))
    (hdϑ_bnd : ∀ t ∈ Icc (0 : ℝ) T, ∀ i, |dϑ i t| ≤ 1)
    (p : AgentParam M n T) :
    agentParamToControl dϑ p ∈ AdmissibleControl T := by
  refine ⟨?_, ?_⟩
  · refine Finset.measurable_sum Finset.univ fun ℓ _ ↦ ?_
    exact ((measurable_const.indicator measurableSet_Ico).add
      ((hdϑ_meas (p.targetIdx ℓ)).indicator measurableSet_Ico)).add
      (measurable_const.indicator measurableSet_Ico)
  · intro t ht
    by_cases hex : ∃ ℓ : Fin n, t ∈ Ico (p.tBar ℓ.castSucc) (p.tBar ℓ.succ)
    · rcases hex with ⟨ℓ, htℓ⟩
      rw [agentParamToControl_eq_on_block dϑ p ℓ htℓ]
      by_cases h1 : t ∈ Ico (p.tBar ℓ.castSucc) (p.tCheck ℓ)
      · have h2 : t ∉ Ico (p.tCheck ℓ) (p.tHat ℓ) := fun h ↦ not_lt_of_ge h.1 h1.2
        have h3 : t ∉ Ico (p.tHat ℓ) (p.tBar ℓ.succ) := fun h ↦
          not_lt_of_ge (le_trans (p.ordered ℓ).2.1 h.1) h1.2
        simp only [indicator_of_mem h1, indicator_of_notMem h2, indicator_of_notMem h3, add_zero]
        exact signFlagToReal_mem_Icc _
      · by_cases h2 : t ∈ Ico (p.tCheck ℓ) (p.tHat ℓ)
        · have h3 : t ∉ Ico (p.tHat ℓ) (p.tBar ℓ.succ) := fun h ↦ not_lt_of_ge h.1 h2.2
          simp only [indicator_of_notMem h1, indicator_of_mem h2, indicator_of_notMem h3,
            zero_add, add_zero]
          exact abs_le.1 (hdϑ_bnd t ht (p.targetIdx ℓ))
        · have h3 : t ∈ Ico (p.tHat ℓ) (p.tBar ℓ.succ) := by
            refine ⟨?_, htℓ.2⟩
            by_contra hlt_hat
            push Not at hlt_hat
            by_cases hlt_chk : t < p.tCheck ℓ
            · exact h1 ⟨htℓ.1, hlt_chk⟩
            · push Not at hlt_chk
              exact h2 ⟨hlt_chk, hlt_hat⟩
          simp only [indicator_of_notMem h1, indicator_of_notMem h2, indicator_of_mem h3, zero_add]
          exact signFlagToReal_mem_Icc _
    · push Not at hex
      have hzero : agentParamToControl dϑ p t = 0 := by
        rw [agentParamToControl]
        refine Finset.sum_eq_zero fun ℓ _ ↦ ?_
        have hnot := hex ℓ
        have h1 : t ∉ Ico (p.tBar ℓ.castSucc) (p.tCheck ℓ) := fun h ↦
          hnot ⟨h.1, lt_of_lt_of_le h.2 (le_trans (p.ordered ℓ).2.1 (p.ordered ℓ).2.2)⟩
        have h2 : t ∉ Ico (p.tCheck ℓ) (p.tHat ℓ) := fun h ↦
          hnot ⟨le_trans (p.ordered ℓ).1 h.1, lt_of_lt_of_le h.2 (p.ordered ℓ).2.2⟩
        have h3 : t ∉ Ico (p.tHat ℓ) (p.tBar ℓ.succ) := fun h ↦
          hnot ⟨le_trans (p.ordered ℓ).1 (le_trans (p.ordered ℓ).2.1 h.1), h.2⟩
        simp [h1, h2, h3]
      rw [hzero]
      norm_num

/-- Admissibility of `paramToControl dϑ π` for every parameter tuple `π`
(Lemma 3, `sections/optimal_control_characterization.tex:81-87`). -/
theorem paramToControl_mem_admissibleControl {N M : ℕ} {T Δmin : ℝ}
    {dϑ : Fin M → ℝ → ℝ} (hdϑ_meas : ∀ i, Measurable (dϑ i))
    (hdϑ_bnd : ∀ t ∈ Icc (0 : ℝ) T, ∀ i, |dϑ i t| ≤ 1)
    (π : ParamSpace N M T Δmin) (j : Fin N) :
    paramToControl dϑ π j ∈ AdmissibleControl T :=
  agentParamToControl_mem_admissibleControl hdϑ_meas hdϑ_bnd (π j)

/-- Control-to-parameter map `T_map : (Fin N → ℝ → ℝ) → ParamSpace N M T Δmin` constructing
single-target bang-track-bang parameters from any admissible control (Lemma 2, Eq. (8)). -/
noncomputable def controlToParam {N M : ℕ} {T Δmin : ℝ}
    {r : Fin N → ℝ} {dϑ ϑ : Fin M → ℝ → ℝ}
    (hSA : StandingAssumptions T r dϑ ϑ Δmin) [NeZero M]
    (s₀ : Fin N → ℝ) (u : Fin N → ℝ → ℝ) :
    ParamSpace N M T Δmin := by
  classical
  intro j
  by_cases hu : u j ∈ AdmissibleControl T
  · have hpart := exists_singleTarget_partition hSA s₀ hu
    let tBar := hpart.choose
    let idx := hpart.choose_spec.choose
    have hspec := hpart.choose_spec.choose_spec
    let sw : Fin (maxSensingBlocks T Δmin) → ℝ × ℝ := fun ℓ ↦
      singleTargetSwitchingTimes u j (idx ℓ) ϑ s₀ (tBar ℓ.castSucc) (tBar ℓ.succ)
    have hsw_ord : ∀ ℓ : Fin (maxSensingBlocks T Δmin),
        tBar ℓ.castSucc ≤ (sw ℓ).1 ∧ (sw ℓ).1 ≤ (sw ℓ).2 ∧ (sw ℓ).2 ≤ tBar ℓ.succ := by
      intro ℓ
      have hm_le : ∀ a b : Fin (maxSensingBlocks T Δmin + 1), a ≤ b → tBar a ≤ tBar b := by
        intro a b hab
        obtain ⟨m, hm⟩ : ∃ m : ℕ, b.val = a.val + m := Nat.exists_eq_add_of_le hab
        induction m generalizing b with
        | zero =>
          have : a = b := Fin.ext (by omega)
          subst this; exact le_rfl
        | succ m ih =>
          have hlt : a.val + m < maxSensingBlocks T Δmin := by omega
          let ℓ' : Fin (maxSensingBlocks T Δmin) := ⟨a.val + m, hlt⟩
          have hprev : tBar a ≤ tBar ℓ'.castSucc := ih ℓ'.castSucc (Nat.le_add_right _ _) rfl
          have hsucc_eq : ℓ'.succ = b := Fin.ext (by dsimp [ℓ']; omega)
          rw [← hsucc_eq]
          exact le_trans hprev (hspec.2.2.1 ℓ')
      have h0 : 0 ≤ tBar ℓ.castSucc :=
        le_trans (le_of_eq hspec.1.symm) (hm_le 0 ℓ.castSucc (Fin.zero_le _))
      have hT : tBar ℓ.succ ≤ T :=
        le_trans (hm_le ℓ.succ (Fin.last _) (Fin.le_last _)) (le_of_eq hspec.2.1)
      obtain ⟨h1, h2, h12, _, _, _⟩ := singleTargetSwitchingTimes_props hSA s₀ hu
        (i := idx ℓ) h0 (hspec.2.2.1 ℓ) hT
      exact ⟨h1.1, h12, h2.2⟩
    exact
      { targetIdx := idx
        sign1 := fun ℓ ↦
          realToSignFlag (ϑ (idx ℓ) (tBar ℓ.castSucc) - agentTraj s₀ u j (tBar ℓ.castSucc))
        sign2 := fun ℓ ↦
          realToSignFlag (agentTraj s₀ u j (tBar ℓ.succ) - ϑ (idx ℓ) (tBar ℓ.succ))
        tBar := tBar
        tCheck := fun ℓ ↦ (sw ℓ).1
        tHat := fun ℓ ↦ (sw ℓ).2
        tBar_zero := hspec.1
        tBar_last := hspec.2.1
        ordered := hsw_ord }
  · exact Classical.choice (agentParam_nonempty hSA.pos_T.le)

/-- Lemma 2 (`sections/optimal_control_characterization.tex:57-59`): for every admissible
control `u`, the finite-dimensional parameterized control `H(T_map(u))` achieves no higher cost
than `u`. -/
theorem lem_finite_parameters {N M : ℕ} {T Δmin : ℝ} {A B : Fin M → ℝ} {r : Fin N → ℝ}
    {dϑ ϑ : Fin M → ℝ → ℝ} (hSA : StandingAssumptions T r dϑ ϑ Δmin) [NeZero M]
    (hA : ∀ i, 0 < A i) (hAB : ∀ i, A i < B i) (R₀ : Fin M → ℝ) (s₀ : Fin N → ℝ)
    {u : Fin N → ℝ → ℝ} (hu : ∀ j, u j ∈ AdmissibleControl T) :
    cost T A B r R₀ ϑ s₀ (paramToControl dϑ (controlToParam hSA s₀ u)) ≤
      cost T A B r R₀ ϑ s₀ u := by
  classical
  have hdϑ := hSA.measurable_dϑ
  set π := controlToParam hSA s₀ u
  set u' := paramToControl dϑ π
  have hu' : ∀ j, u' j ∈ AdmissibleControl T :=
    paramToControl_mem_admissibleControl hdϑ (fun t ht i ↦ hSA.target_vel_bound t ht i) π
  refine cost_mono_of_jointMonitoring_le hSA.pos_T hSA.pos_r hA hAB R₀
    (fun i ↦ (target_continuous' hSA i).continuousOn) s₀ hu hu' fun i' t ht ↦ ?_
  refine jointMonitoring_mono hSA.pos_r fun j ↦ ?_
  set p := π j
  have hp_spec : ∀ ℓ : Fin (maxSensingBlocks T Δmin),
      ∀ τ ∈ Ioo (p.tBar ℓ.castSucc) (p.tBar ℓ.succ),
        ∀ i'' ≠ p.targetIdx ℓ, r j ≤ |ϑ i'' τ - agentTraj s₀ u j τ| := by
    simp only [p, π, controlToParam, hu j, ↓reduceDIte]
    exact (exists_singleTarget_partition hSA s₀ (hu j)).choose_spec.choose_spec.2.2.2
  have hp_sw : ∀ ℓ : Fin (maxSensingBlocks T Δmin),
      (p.tCheck ℓ, p.tHat ℓ) =
        singleTargetSwitchingTimes u j (p.targetIdx ℓ) ϑ s₀
          (p.tBar ℓ.castSucc) (p.tBar ℓ.succ) := by
    intro ℓ
    simp only [p, π, controlToParam, hu j, ↓reduceDIte]
  have hp_s1 : ∀ ℓ : Fin (maxSensingBlocks T Δmin),
      signFlagToReal (p.sign1 ℓ) =
        Real.sign (ϑ (p.targetIdx ℓ) (p.tBar ℓ.castSucc) -
          agentTraj s₀ u j (p.tBar ℓ.castSucc)) := by
    intro ℓ
    simp only [p, π, controlToParam, hu j, ↓reduceDIte, signFlagToReal_realToSignFlag]
  have hp_s2 : ∀ ℓ : Fin (maxSensingBlocks T Δmin),
      signFlagToReal (p.sign2 ℓ) =
        Real.sign (agentTraj s₀ u j (p.tBar ℓ.succ) -
          ϑ (p.targetIdx ℓ) (p.tBar ℓ.succ)) := by
    intro ℓ
    simp only [p, π, controlToParam, hu j, ↓reduceDIte, signFlagToReal_realToSignFlag]
  obtain ⟨htBar_Icc, _, _⟩ := agentParam_times_mem_Icc p
  have hae_block : ∀ ℓ : Fin (maxSensingBlocks T Δmin),
      ∀ τ ∈ Ioo (p.tBar ℓ.castSucc) (p.tBar ℓ.succ),
        τ ≠ p.tCheck ℓ → τ ≠ p.tHat ℓ →
          u' j τ = singleTargetBangTrackBangControl u j (p.targetIdx ℓ) dϑ ϑ s₀
            (p.tBar ℓ.castSucc) (p.tBar ℓ.succ) (p.tCheck ℓ) (p.tHat ℓ) j τ := by
    intro ℓ τ hτ hne1 hne2
    change agentParamToControl dϑ p τ = _
    rw [agentParamToControl_eq_on_block dϑ p ℓ ⟨hτ.1.le, hτ.2⟩]
    by_cases hleft : τ < p.tCheck ℓ
    · have h1 : τ ∈ Ico (p.tBar ℓ.castSucc) (p.tCheck ℓ) := ⟨hτ.1.le, hleft⟩
      have h2 : τ ∉ Ico (p.tCheck ℓ) (p.tHat ℓ) := fun h ↦ not_lt_of_ge h.1 hleft
      have h3 : τ ∉ Ico (p.tHat ℓ) (p.tBar ℓ.succ) := fun h ↦
        not_lt_of_ge (le_trans (p.ordered ℓ).2.1 h.1) hleft
      simp only [indicator_of_mem h1, indicator_of_notMem h2, indicator_of_notMem h3,
        add_zero, hp_s1 ℓ]
      symm
      exact singleTargetBangTrackBangControl_of_mem_Ioo_left _ _ _ _ _ _
        (p.ordered ℓ).2.2 (p.ordered ℓ).2.1 ⟨hτ.1, hleft⟩
    · push Not at hleft
      by_cases hmid : τ < p.tHat ℓ
      · have h1 : τ ∉ Ico (p.tBar ℓ.castSucc) (p.tCheck ℓ) := fun h ↦ not_lt_of_ge hleft h.2
        have h2 : τ ∈ Ico (p.tCheck ℓ) (p.tHat ℓ) := ⟨hleft, hmid⟩
        have h3 : τ ∉ Ico (p.tHat ℓ) (p.tBar ℓ.succ) := fun h ↦ not_lt_of_ge h.1 hmid
        simp only [indicator_of_notMem h1, indicator_of_mem h2, indicator_of_notMem h3,
          zero_add, add_zero]
        symm
        exact singleTargetBangTrackBangControl_of_mem_Icc_mid _ _ _ _ _ _
          ⟨⟨hleft, hmid.le⟩, hτ⟩
      · push Not at hmid
        have hgt2 : p.tHat ℓ < τ := lt_of_le_of_ne hmid (Ne.symm hne2)
        have h1 : τ ∉ Ico (p.tBar ℓ.castSucc) (p.tCheck ℓ) := fun h ↦ not_lt_of_ge hleft h.2
        have h2 : τ ∉ Ico (p.tCheck ℓ) (p.tHat ℓ) := fun h ↦ not_lt_of_ge hmid h.2
        have h3 : τ ∈ Ico (p.tHat ℓ) (p.tBar ℓ.succ) := ⟨hmid, hτ.2⟩
        simp only [indicator_of_notMem h1, indicator_of_notMem h2, indicator_of_mem h3,
          zero_add, hp_s2 ℓ]
        symm
        exact singleTargetBangTrackBangControl_of_mem_Ioo_right _ _ _ _ _ _
          (p.ordered ℓ).1 (p.ordered ℓ).2.1 ⟨hgt2, hτ.2⟩
  have htraj_sub_block : ∀ ℓ : Fin (maxSensingBlocks T Δmin),
      agentTraj s₀ u' j (p.tBar ℓ.castSucc) = agentTraj s₀ u j (p.tBar ℓ.castSucc) →
      ∀ τ ∈ Icc (p.tBar ℓ.castSucc) (p.tBar ℓ.succ),
        agentTraj s₀ u' j τ =
          agentTraj s₀ (singleTargetBangTrackBangControl u j (p.targetIdx ℓ) dϑ ϑ s₀
            (p.tBar ℓ.castSucc) (p.tBar ℓ.succ) (p.tCheck ℓ) (p.tHat ℓ)) j τ := by
    intro ℓ hstart τ hτ
    set w := singleTargetBangTrackBangControl u j (p.targetIdx ℓ) dϑ ϑ s₀
      (p.tBar ℓ.castSucc) (p.tBar ℓ.succ) (p.tCheck ℓ) (p.tHat ℓ)
    have hw_adm : w j ∈ AdmissibleControl T :=
      singleTargetBangTrackBangControl_mem_admissibleControl (hu j) (hdϑ (p.targetIdx ℓ))
        (fun x hx ↦ hSA.target_vel_bound x hx (p.targetIdx ℓ)) ϑ s₀
    have htCheck_eq : p.tCheck ℓ =
        (singleTargetSwitchingTimes u j (p.targetIdx ℓ) ϑ s₀
          (p.tBar ℓ.castSucc) (p.tBar ℓ.succ)).1 := congrArg Prod.fst (hp_sw ℓ)
    have htHat_eq : p.tHat ℓ =
        (singleTargetSwitchingTimes u j (p.targetIdx ℓ) ϑ s₀
          (p.tBar ℓ.castSucc) (p.tBar ℓ.succ)).2 := congrArg Prod.snd (hp_sw ℓ)
    have hprops := singleTargetSwitchingTimes_props hSA s₀ (hu j) (i := p.targetIdx ℓ)
      (htBar_Icc ℓ.castSucc).1
      (le_trans (p.ordered ℓ).1 (le_trans (p.ordered ℓ).2.1 (p.ordered ℓ).2.2))
      (htBar_Icc ℓ.succ).2
    have hw_start : agentTraj s₀ w j (p.tBar ℓ.castSucc) =
        agentTraj s₀ u j (p.tBar ℓ.castSucc) := by
      have hnot_in : p.tBar ℓ.castSucc ∉ Ioo (p.tBar ℓ.castSucc) (p.tBar ℓ.succ) := fun h ↦
        lt_irrefl _ h.1
      have h := hprops.2.2.2.2.1 (p.tBar ℓ.castSucc) (htBar_Icc ℓ.castSucc) hnot_in
      dsimp only [w]
      rw [htCheck_eq, htHat_eq]
      exact h
    have hτ_Icc : τ ∈ Icc (0 : ℝ) T :=
      ⟨le_trans (htBar_Icc ℓ.castSucc).1 hτ.1, le_trans hτ.2 (htBar_Icc ℓ.succ).2⟩
    have hsub1 := agentTraj_sub s₀ (hu' j) (htBar_Icc ℓ.castSucc) hτ_Icc
    have hsub2 := agentTraj_sub s₀ hw_adm (htBar_Icc ℓ.castSucc) hτ_Icc
    have hint : ∫ σ in (p.tBar ℓ.castSucc)..τ, u' j σ = ∫ σ in (p.tBar ℓ.castSucc)..τ, w j σ := by
      refine intervalIntegral.integral_congr_ae ?_
      rw [uIoc_of_le hτ.1]
      have hnull : volume ({p.tCheck ℓ, p.tHat ℓ, τ} : Set ℝ) = 0 :=
        (Set.Finite.measure_zero (by simp) volume)
      have hae_not : ∀ᵐ σ : ℝ, σ ∉ ({p.tCheck ℓ, p.tHat ℓ, τ} : Set ℝ) := by
        rw [ae_iff]
        simp only [Classical.not_not]
        exact hnull
      filter_upwards [hae_not] with σ hσ_ne hσ
      simp only [mem_insert_iff, mem_singleton_iff, not_or] at hσ_ne
      exact hae_block ℓ σ ⟨hσ.1, lt_of_lt_of_le (lt_of_le_of_ne hσ.2 hσ_ne.2.2) hτ.2⟩
        hσ_ne.1 hσ_ne.2.1
    linarith
  have htraj_node : ∀ k : Fin (maxSensingBlocks T Δmin + 1),
      agentTraj s₀ u' j (p.tBar k) = agentTraj s₀ u j (p.tBar k) := by
    intro k
    obtain ⟨m, hm⟩ : ∃ m : ℕ, k.val = m := ⟨k.val, rfl⟩
    induction m generalizing k with
    | zero =>
      have hk0 : k = 0 := Fin.ext hm
      subst hk0
      rw [p.tBar_zero, agentTraj_zero, agentTraj_zero]
    | succ m ih =>
      have hlt : m < maxSensingBlocks T Δmin := by omega
      let ℓ : Fin (maxSensingBlocks T Δmin) := ⟨m, hlt⟩
      have hprev := ih ℓ.castSucc rfl
      have hsucc_eq : ℓ.succ = k := Fin.ext (by dsimp [ℓ]; omega)
      rw [← hsucc_eq]
      have hend := htraj_sub_block ℓ hprev (p.tBar ℓ.succ)
        (right_mem_Icc.2 (le_trans (p.ordered ℓ).1 (le_trans (p.ordered ℓ).2.1 (p.ordered ℓ).2.2)))
      rw [hend]
      have htCheck_eq : p.tCheck ℓ =
          (singleTargetSwitchingTimes u j (p.targetIdx ℓ) ϑ s₀
            (p.tBar ℓ.castSucc) (p.tBar ℓ.succ)).1 := congrArg Prod.fst (hp_sw ℓ)
      have htHat_eq : p.tHat ℓ =
          (singleTargetSwitchingTimes u j (p.targetIdx ℓ) ϑ s₀
            (p.tBar ℓ.castSucc) (p.tBar ℓ.succ)).2 := congrArg Prod.snd (hp_sw ℓ)
      have hprops := singleTargetSwitchingTimes_props hSA s₀ (hu j) (i := p.targetIdx ℓ)
        (htBar_Icc ℓ.castSucc).1
        (le_trans (p.ordered ℓ).1 (le_trans (p.ordered ℓ).2.1 (p.ordered ℓ).2.2))
        (htBar_Icc ℓ.succ).2
      rw [htCheck_eq, htHat_eq]
      exact hprops.2.2.2.1
  have hex_block : ∃ ℓ : Fin (maxSensingBlocks T Δmin),
      t ∈ Icc (p.tBar ℓ.castSucc) (p.tBar ℓ.succ) := by
    by_contra hnone
    push Not at hnone
    have hgt_all : ∀ k : Fin (maxSensingBlocks T Δmin + 1), p.tBar k ≤ t := by
      intro k
      obtain ⟨m, hm⟩ : ∃ m : ℕ, k.val = m := ⟨k.val, rfl⟩
      induction m generalizing k with
      | zero =>
        have hk0 : k = 0 := Fin.ext hm
        subst hk0; rw [p.tBar_zero]; exact ht.1
      | succ m ih =>
        have hlt : m < maxSensingBlocks T Δmin := by omega
        let ℓ : Fin (maxSensingBlocks T Δmin) := ⟨m, hlt⟩
        have hprev := ih ℓ.castSucc rfl
        have hsucc_eq : ℓ.succ = k := Fin.ext (by dsimp [ℓ]; omega)
        rw [← hsucc_eq]
        by_contra hgt
        push Not at hgt
        exact hnone ℓ ⟨hprev, hgt.le⟩
    have hT_le : T ≤ t := by
      simpa [p.tBar_last] using hgt_all (Fin.last (maxSensingBlocks T Δmin))
    have ht_eq : t = T := le_antisymm ht.2 hT_le
    let ℓ_last : Fin (maxSensingBlocks T Δmin) :=
      ⟨maxSensingBlocks T Δmin - 1, Nat.sub_lt (maxSensingBlocks_pos T Δmin) zero_lt_one⟩
    have hlast_succ : ℓ_last.succ = Fin.last (maxSensingBlocks T Δmin) :=
      Fin.ext (Nat.sub_add_cancel (maxSensingBlocks_pos T Δmin))
    refine hnone ℓ_last ⟨?_, ?_⟩
    · rw [ht_eq]; exact (htBar_Icc ℓ_last.castSucc).2
    · rw [ht_eq, hlast_succ, p.tBar_last]
  rcases hex_block with ⟨ℓ, htℓ⟩
  by_cases ht_open : t ∈ Ioo (p.tBar ℓ.castSucc) (p.tBar ℓ.succ)
  · rw [htraj_sub_block ℓ (htraj_node ℓ.castSucc) t htℓ]
    by_cases hi_eq : i' = p.targetIdx ℓ
    · have htCheck_eq : p.tCheck ℓ =
          (singleTargetSwitchingTimes u j (p.targetIdx ℓ) ϑ s₀
            (p.tBar ℓ.castSucc) (p.tBar ℓ.succ)).1 := congrArg Prod.fst (hp_sw ℓ)
      have htHat_eq : p.tHat ℓ =
          (singleTargetSwitchingTimes u j (p.targetIdx ℓ) ϑ s₀
            (p.tBar ℓ.castSucc) (p.tBar ℓ.succ)).2 := congrArg Prod.snd (hp_sw ℓ)
      have hprops := singleTargetSwitchingTimes_props hSA s₀ (hu j) (i := p.targetIdx ℓ)
        (htBar_Icc ℓ.castSucc).1
        (le_trans (p.ordered ℓ).1 (le_trans (p.ordered ℓ).2.1 (p.ordered ℓ).2.2))
        (htBar_Icc ℓ.succ).2
      have hdist := hprops.2.2.2.2.2 t ht_open
      rw [← htCheck_eq, ← htHat_eq] at hdist
      rw [hi_eq]
      exact monitoringFun_anti_dist (hSA.pos_r j) hdist
    · rw [monitoringFun_eq_zero_of_le_abs (hSA.pos_r j) (hp_spec ℓ t ht_open i' hi_eq)]
      exact monitoringFun_nonneg r j (ϑ i' t) _
  · have hend : t = p.tBar ℓ.castSucc ∨ t = p.tBar ℓ.succ := by
      rcases eq_or_lt_of_le htℓ.1 with h1 | h1
      · exact Or.inl h1.symm
      · rcases eq_or_lt_of_le htℓ.2 with h2 | h2
        · exact Or.inr h2
        · exact absurd ⟨h1, h2⟩ ht_open
    rcases hend with rfl | rfl
    · rw [htraj_node ℓ.castSucc]
    · rw [htraj_node ℓ.succ]

/-! ### Continuity of `J ∘ H` and Optimal Control Existence (Lemma 3, Theorem 1) -/

private lemma finset_prod_sub_le_sum {ι : Type*} (S : Finset ι) (f g : ι → ℝ)
    (hf : ∀ j ∈ S, 0 ≤ f j ∧ f j ≤ 1) (hg : ∀ j ∈ S, 0 ≤ g j ∧ g j ≤ 1) :
    |∏ j ∈ S, f j - ∏ j ∈ S, g j| ≤ ∑ j ∈ S, |f j - g j| := by
  classical
  have hprod_le : ∀ T : Finset ι, (∀ j ∈ T, 0 ≤ g j ∧ g j ≤ 1) → ∏ j ∈ T, g j ≤ 1 := by
    intro T hT
    induction T using Finset.induction_on with
    | empty => simp
    | @insert b T hb ihT =>
      rw [Finset.prod_insert hb]
      nlinarith [(hT b (Finset.mem_insert_self b T)).1, (hT b (Finset.mem_insert_self b T)).2,
        Finset.prod_nonneg fun j hj ↦ (hT j (Finset.mem_insert_of_mem hj)).1,
        ihT fun j hj ↦ hT j (Finset.mem_insert_of_mem hj)]
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    have ha_f := hf a (Finset.mem_insert_self a S)
    have hS_g0 : 0 ≤ ∏ j ∈ S, g j :=
      Finset.prod_nonneg fun j hj ↦ (hg j (Finset.mem_insert_of_mem hj)).1
    have hS_g1 : ∏ j ∈ S, g j ≤ 1 :=
      hprod_le S fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)
    have hih := ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
      (fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))
    have hdecomp : f a * ∏ j ∈ S, f j - g a * ∏ j ∈ S, g j =
        f a * (∏ j ∈ S, f j - ∏ j ∈ S, g j) + (f a - g a) * ∏ j ∈ S, g j := by ring
    rw [hdecomp]
    calc |f a * (∏ j ∈ S, f j - ∏ j ∈ S, g j) + (f a - g a) * ∏ j ∈ S, g j|
        ≤ |f a| * |∏ j ∈ S, f j - ∏ j ∈ S, g j| + |f a - g a| * |∏ j ∈ S, g j| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ 1 * (∑ j ∈ S, |f j - g j|) + |f a - g a| * 1 := by
          rw [abs_of_nonneg ha_f.1, abs_of_nonneg hS_g0]
          exact add_le_add
            (mul_le_mul ha_f.2 hih (abs_nonneg _) zero_le_one)
            (mul_le_mul_of_nonneg_left hS_g1 (abs_nonneg _))
      _ = |f a - g a| + ∑ j ∈ S, |f j - g j| := by ring

private lemma intervalIntegrable_abs_indicator_sub {T a b a' b' : ℝ} (hT : 0 ≤ T)
    {f f' : ℝ → ℝ} (hf : Measurable f) (hf' : Measurable f')
    (hbnd : ∀ t ∈ Icc (0 : ℝ) T, |f t| ≤ 1) (hbnd' : ∀ t ∈ Icc (0 : ℝ) T, |f' t| ≤ 1) :
    IntervalIntegrable (fun t ↦ |(Ico a' b').indicator f' t - (Ico a b).indicator f t|)
      volume 0 T := by
  refine IntervalIntegrable.mono_fun' (g := fun _ ↦ (2 : ℝ)) intervalIntegrable_const
    (((hf'.indicator measurableSet_Ico).sub
      (hf.indicator measurableSet_Ico)).norm.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
  have ht0T := uIcc_subset_Icc (left_mem_Icc.2 hT) (right_mem_Icc.2 hT) (uIoc_subset_uIcc ht)
  rw [Real.norm_eq_abs, abs_abs]
  have h1 : |(Ico a' b').indicator f' t| ≤ 1 := by
    by_cases h : t ∈ Ico a' b' <;> simp [h, hbnd' t ht0T]
  have h2 : |(Ico a b).indicator f t| ≤ 1 := by
    by_cases h : t ∈ Ico a b <;> simp [h, hbnd t ht0T]
  linarith [abs_sub ((Ico a' b').indicator f' t) ((Ico a b).indicator f t)]

private lemma integral_Ico_indicator_sub_le {T a b a' b' δ : ℝ}
    (hT : 0 ≤ T)
    (ha : a ∈ Icc (0 : ℝ) T) (hb : b ∈ Icc (0 : ℝ) T)
    (ha' : a' ∈ Icc (0 : ℝ) T) (hb' : b' ∈ Icc (0 : ℝ) T)
    (hda : |a' - a| ≤ δ) (hdb : |b' - b| ≤ δ)
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_bnd : ∀ t ∈ Icc (0 : ℝ) T, |f t| ≤ 1) :
    ∫ t in (0 : ℝ)..T, |(Ico a' b').indicator f t - (Ico a b).indicator f t| ≤ 2 * δ := by
  let gA : ℝ → ℝ := (uIcc a a').indicator (fun _ ↦ (1 : ℝ))
  let gB : ℝ → ℝ := (uIcc b b').indicator (fun _ ↦ (1 : ℝ))
  have hpt : ∀ t ∈ Icc (0 : ℝ) T,
      |(Ico a' b').indicator f t - (Ico a b).indicator f t| ≤ gA t + gB t := by
    intro t ht
    by_cases htA : t ∈ uIcc a a'
    · have hgA : gA t = 1 := indicator_of_mem htA _
      have hgB : 0 ≤ gB t := indicator_nonneg (fun _ _ ↦ zero_le_one) t
      have hdiff : |(Ico a' b').indicator f t - (Ico a b).indicator f t| ≤ 1 := by
        by_cases h1 : t ∈ Ico a' b' <;> by_cases h2 : t ∈ Ico a b <;> simp [h1, h2, hf_bnd t ht]
      linarith
    · by_cases htB : t ∈ uIcc b b'
      · have hgA : 0 ≤ gA t := indicator_nonneg (fun _ _ ↦ zero_le_one) t
        have hgB : gB t = 1 := indicator_of_mem htB _
        have hdiff : |(Ico a' b').indicator f t - (Ico a b).indicator f t| ≤ 1 := by
          by_cases h1 : t ∈ Ico a' b' <;> by_cases h2 : t ∈ Ico a b <;> simp [h1, h2, hf_bnd t ht]
        linarith
      · have hleft_iff : a' ≤ t ↔ a ≤ t := by
          rw [mem_uIcc] at htA
          push Not at htA
          exact ⟨fun ha't ↦ le_of_lt (htA.2 ha't), fun hat ↦ le_of_lt (htA.1 hat)⟩
        have hright_iff : t < b' ↔ t < b := by
          rw [mem_uIcc] at htB
          push Not at htB
          constructor
          · intro htb'; by_contra hbt; push Not at hbt; exact not_lt_of_gt (htB.1 hbt) htb'
          · intro htb; by_contra hb't; push Not at hb't; exact not_lt_of_gt (htB.2 hb't) htb
        have hmem_iff : t ∈ Ico a' b' ↔ t ∈ Ico a b := and_congr hleft_iff hright_iff
        have hzero : (Ico a' b').indicator f t - (Ico a b).indicator f t = 0 := by
          by_cases h2 : t ∈ Ico a b
          · simp [hmem_iff.2 h2, h2]
          · have h1 : t ∉ Ico a' b' := fun h ↦ h2 (hmem_iff.1 h)
            simp [h1, h2]
        rw [hzero, abs_zero]
        exact add_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) t)
          (indicator_nonneg (fun _ _ ↦ zero_le_one) t)
  have hint_uIcc : ∀ u v : ℝ, u ∈ Icc (0 : ℝ) T → v ∈ Icc (0 : ℝ) T →
      ∫ t in (0 : ℝ)..T, (uIcc u v).indicator (fun _ ↦ (1 : ℝ)) t = |v - u| := by
    intro u v hu hv
    rw [intervalIntegral.integral_of_le hT,
      MeasureTheory.integral_indicator measurableSet_uIcc]
    have hmeas_eq : (volume.restrict (Ioc 0 T)) (uIcc u v) = volume (uIcc u v) := by
      rw [Measure.restrict_apply measurableSet_uIcc]
      refine le_antisymm (measure_mono inter_subset_left) ?_
      have hsub : uIcc u v ⊆ (uIcc u v ∩ Ioc 0 T) ∪ ({0} : Set ℝ) := by
        intro x hx
        have hx0T := uIcc_subset_Icc hu hv hx
        rcases eq_or_lt_of_le hx0T.1 with rfl | hpos
        · exact Or.inr rfl
        · exact Or.inl ⟨hx, hpos, hx0T.2⟩
      calc volume (uIcc u v)
          ≤ volume ((uIcc u v ∩ Ioc 0 T) ∪ ({0} : Set ℝ)) := measure_mono hsub
        _ ≤ volume (uIcc u v ∩ Ioc 0 T) + volume ({0} : Set ℝ) := measure_union_le _ _
        _ = volume (uIcc u v ∩ Ioc 0 T) := by rw [measure_singleton, add_zero]
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_one,
      Measure.real, hmeas_eq, uIcc, Real.volume_Icc,
      ENNReal.toReal_ofReal (sub_nonneg.2 inf_le_sup), max_sub_min_eq_abs, abs_sub_comm]
  have hint_uIcc_int : ∀ u v : ℝ,
      IntervalIntegrable ((uIcc u v).indicator (fun _ ↦ (1 : ℝ))) volume 0 T := by
    intro u v
    refine IntervalIntegrable.mono_fun' (g := fun _ ↦ (1 : ℝ)) intervalIntegrable_const
      ((measurable_const.indicator measurableSet_uIcc).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t _
    rw [Real.norm_eq_abs]
    by_cases h : t ∈ uIcc u v <;> simp [h]
  have hint_gA : IntervalIntegrable gA volume 0 T := hint_uIcc_int a a'
  have hint_gB : IntervalIntegrable gB volume 0 T := hint_uIcc_int b b'
  have hmono := intervalIntegral.integral_mono_on hT
    (intervalIntegrable_abs_indicator_sub hT hf_meas hf_meas hf_bnd hf_bnd)
    (hint_gA.add hint_gB) hpt
  rw [intervalIntegral.integral_add hint_gA hint_gB, hint_uIcc a a' ha ha',
    hint_uIcc b b' hb hb'] at hmono
  linarith

private lemma agentParamToControl_L1_bound {M n : ℕ} {T : ℝ}
    {dϑ : Fin M → ℝ → ℝ} (hdϑ_meas : ∀ i, Measurable (dϑ i))
    (hdϑ_bnd : ∀ t ∈ Icc (0 : ℝ) T, ∀ i, |dϑ i t| ≤ 1)
    (hT : 0 ≤ T) {p p' : AgentParam M n T}
    (hIdx : p'.targetIdx = p.targetIdx) (hS1 : p'.sign1 = p.sign1) (hS2 : p'.sign2 = p.sign2)
    {δ : ℝ}
    (hBar : ∀ k : Fin (n + 1), |p'.tBar k - p.tBar k| ≤ δ)
    (hCheck : ∀ ℓ : Fin n, |p'.tCheck ℓ - p.tCheck ℓ| ≤ δ)
    (hHat : ∀ ℓ : Fin n, |p'.tHat ℓ - p.tHat ℓ| ≤ δ) :
    ∫ t in (0 : ℝ)..T, |agentParamToControl dϑ p' t - agentParamToControl dϑ p t| ≤
      6 * (n : ℝ) * δ := by
  obtain ⟨hBar_Icc, hCheck_Icc, hHat_Icc⟩ := agentParam_times_mem_Icc p
  obtain ⟨hBar'_Icc, hCheck'_Icc, hHat'_Icc⟩ := agentParam_times_mem_Icc p'
  let d1 : Fin n → ℝ → ℝ := fun ℓ t ↦
    |(Ico (p'.tBar ℓ.castSucc) (p'.tCheck ℓ)).indicator (fun _ ↦ signFlagToReal (p'.sign1 ℓ)) t -
      (Ico (p.tBar ℓ.castSucc) (p.tCheck ℓ)).indicator (fun _ ↦ signFlagToReal (p.sign1 ℓ)) t|
  let d2 : Fin n → ℝ → ℝ := fun ℓ t ↦
    |(Ico (p'.tCheck ℓ) (p'.tHat ℓ)).indicator (dϑ (p'.targetIdx ℓ)) t -
      (Ico (p.tCheck ℓ) (p.tHat ℓ)).indicator (dϑ (p.targetIdx ℓ)) t|
  let d3 : Fin n → ℝ → ℝ := fun ℓ t ↦
    |(Ico (p'.tHat ℓ) (p'.tBar ℓ.succ)).indicator (fun _ ↦ signFlagToReal (p'.sign2 ℓ)) t -
      (Ico (p.tHat ℓ) (p.tBar ℓ.succ)).indicator (fun _ ↦ signFlagToReal (p.sign2 ℓ)) t|
  let termDiff : Fin n → ℝ → ℝ := fun ℓ t ↦ d1 ℓ t + d2 ℓ t + d3 ℓ t
  have hd1_int : ∀ ℓ : Fin n, IntervalIntegrable (d1 ℓ) volume 0 T := fun ℓ ↦
    intervalIntegrable_abs_indicator_sub hT measurable_const measurable_const
      (fun _ _ ↦ abs_le.2 (signFlagToReal_mem_Icc _))
      (fun _ _ ↦ abs_le.2 (signFlagToReal_mem_Icc _))
  have hd2_int : ∀ ℓ : Fin n, IntervalIntegrable (d2 ℓ) volume 0 T := fun ℓ ↦
    intervalIntegrable_abs_indicator_sub hT (hdϑ_meas _) (hdϑ_meas _)
      (fun t ht ↦ hdϑ_bnd t ht _) (fun t ht ↦ hdϑ_bnd t ht _)
  have hd3_int : ∀ ℓ : Fin n, IntervalIntegrable (d3 ℓ) volume 0 T := fun ℓ ↦
    intervalIntegrable_abs_indicator_sub hT measurable_const measurable_const
      (fun _ _ ↦ abs_le.2 (signFlagToReal_mem_Icc _))
      (fun _ _ ↦ abs_le.2 (signFlagToReal_mem_Icc _))
  have hterm_int : ∀ ℓ : Fin n, IntervalIntegrable (termDiff ℓ) volume 0 T := fun ℓ ↦
    ((hd1_int ℓ).add (hd2_int ℓ)).add (hd3_int ℓ)
  have hpt : ∀ t ∈ Icc (0 : ℝ) T,
      |agentParamToControl dϑ p' t - agentParamToControl dϑ p t| ≤ ∑ ℓ : Fin n, termDiff ℓ t := by
    intro t _
    rw [agentParamToControl, agentParamToControl, ← Finset.sum_sub_distrib]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun ℓ _ ↦ ?_)
    dsimp [termDiff, d1, d2, d3]
    set a1 := (Ico (p'.tBar ℓ.castSucc) (p'.tCheck ℓ)).indicator
      (fun _ ↦ signFlagToReal (p'.sign1 ℓ)) t
    set b1 := (Ico (p.tBar ℓ.castSucc) (p.tCheck ℓ)).indicator
      (fun _ ↦ signFlagToReal (p.sign1 ℓ)) t
    set a2 := (Ico (p'.tCheck ℓ) (p'.tHat ℓ)).indicator (dϑ (p'.targetIdx ℓ)) t
    set b2 := (Ico (p.tCheck ℓ) (p.tHat ℓ)).indicator (dϑ (p.targetIdx ℓ)) t
    set a3 := (Ico (p'.tHat ℓ) (p'.tBar ℓ.succ)).indicator
      (fun _ ↦ signFlagToReal (p'.sign2 ℓ)) t
    set b3 := (Ico (p.tHat ℓ) (p.tBar ℓ.succ)).indicator
      (fun _ ↦ signFlagToReal (p.sign2 ℓ)) t
    have hrearr : (a1 + a2 + a3) - (b1 + b2 + b3) = (a1 - b1) + (a2 - b2) + (a3 - b3) := by ring
    rw [hrearr]
    linarith [abs_add_le ((a1 - b1) + (a2 - b2)) (a3 - b3), abs_add_le (a1 - b1) (a2 - b2)]
  have hsum_int : ∀ S : Finset (Fin n),
      IntervalIntegrable (fun t ↦ ∑ ℓ ∈ S, termDiff ℓ t) volume 0 T := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      have heq : (fun t ↦ ∑ ℓ ∈ insert a S, termDiff ℓ t) =
          fun t ↦ termDiff a t + ∑ ℓ ∈ S, termDiff ℓ t := by
        ext t; exact Finset.sum_insert ha
      rw [heq]; exact (hterm_int a).add ih
  have hlhs_int : IntervalIntegrable
      (fun t ↦ |agentParamToControl dϑ p' t - agentParamToControl dϑ p t|) volume 0 T := by
    have hadm1 := agentParamToControl_mem_admissibleControl hdϑ_meas hdϑ_bnd p'
    have hadm2 := agentParamToControl_mem_admissibleControl hdϑ_meas hdϑ_bnd p
    refine IntervalIntegrable.mono_fun' (g := fun _ ↦ (2 : ℝ)) intervalIntegrable_const
      (hadm1.1.sub hadm2.1).norm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    have ht0T := uIcc_subset_Icc (left_mem_Icc.2 hT) (right_mem_Icc.2 hT) (uIoc_subset_uIcc ht)
    rw [Real.norm_eq_abs, abs_abs]
    have h1 := abs_le.2 (hadm1.2 t ht0T)
    have h2 := abs_le.2 (hadm2.2 t ht0T)
    linarith [abs_sub (agentParamToControl dϑ p' t) (agentParamToControl dϑ p t)]
  have hmono := intervalIntegral.integral_mono_on hT hlhs_int (hsum_int Finset.univ) hpt
  have hsum_eq : ∀ S : Finset (Fin n),
      ∫ t in (0 : ℝ)..T, ∑ ℓ ∈ S, termDiff ℓ t = ∑ ℓ ∈ S, ∫ t in (0 : ℝ)..T, termDiff ℓ t := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      have heq : (fun t ↦ ∑ ℓ ∈ insert a S, termDiff ℓ t) =
          fun t ↦ termDiff a t + ∑ ℓ ∈ S, termDiff ℓ t := by
        ext t; exact Finset.sum_insert ha
      rw [heq, intervalIntegral.integral_add (hterm_int a) (hsum_int S), Finset.sum_insert ha, ih]
  rw [hsum_eq] at hmono
  have heach : ∀ ℓ : Fin n, ∫ t in (0 : ℝ)..T, termDiff ℓ t ≤ 6 * δ := by
    intro ℓ
    have i1 := integral_Ico_indicator_sub_le hT (hBar_Icc ℓ.castSucc) (hCheck_Icc ℓ)
      (hBar'_Icc ℓ.castSucc) (hCheck'_Icc ℓ) (hBar ℓ.castSucc) (hCheck ℓ)
      (f := fun _ ↦ signFlagToReal (p.sign1 ℓ)) measurable_const
      (fun _ _ ↦ abs_le.2 (signFlagToReal_mem_Icc _))
    have i2 := integral_Ico_indicator_sub_le hT (hCheck_Icc ℓ) (hHat_Icc ℓ)
      (hCheck'_Icc ℓ) (hHat'_Icc ℓ) (hCheck ℓ) (hHat ℓ)
      (f := dϑ (p.targetIdx ℓ)) (hdϑ_meas _) (fun t ht ↦ hdϑ_bnd t ht _)
    have i3 := integral_Ico_indicator_sub_le hT (hHat_Icc ℓ) (hBar_Icc ℓ.succ)
      (hHat'_Icc ℓ) (hBar'_Icc ℓ.succ) (hHat ℓ) (hBar ℓ.succ)
      (f := fun _ ↦ signFlagToReal (p.sign2 ℓ)) measurable_const
      (fun _ _ ↦ abs_le.2 (signFlagToReal_mem_Icc _))
    dsimp [termDiff]
    rw [intervalIntegral.integral_add ((hd1_int ℓ).add (hd2_int ℓ)) (hd3_int ℓ),
      intervalIntegral.integral_add (hd1_int ℓ) (hd2_int ℓ)]
    linarith
      [show ∫ t in (0 : ℝ)..T, d1 ℓ t ≤ 2 * δ by simpa only [d1, congrFun hS1 ℓ] using i1,
       show ∫ t in (0 : ℝ)..T, d2 ℓ t ≤ 2 * δ by simpa only [d2, congrFun hIdx ℓ] using i2,
       show ∫ t in (0 : ℝ)..T, d3 ℓ t ≤ 2 * δ by simpa only [d3, congrFun hS2 ℓ] using i3]
  exact le_trans hmono (by
    calc ∑ ℓ : Fin n, ∫ t in (0 : ℝ)..T, termDiff ℓ t
        ≤ ∑ _ℓ : Fin n, 6 * δ := Finset.sum_le_sum fun ℓ _ ↦ heach ℓ
      _ = 6 * (n : ℝ) * δ := by simp; ring)

private lemma cost_sub_le_of_L1_bound {N M : ℕ} {T : ℝ} {A B : Fin M → ℝ} {r : Fin N → ℝ}
    (hT : 0 < T) (hr : ∀ j, 0 < r j) (hA : ∀ i, 0 < A i) (hAB : ∀ i, A i < B i)
    (R₀ : Fin M → ℝ) {ϑ : Fin M → ℝ → ℝ} (hϑ : ∀ i, ContinuousOn (ϑ i) (Icc (0 : ℝ) T))
    (s₀ : Fin N → ℝ) {u u' : Fin N → ℝ → ℝ}
    (hu : ∀ j, u j ∈ AdmissibleControl T) (hu' : ∀ j, u' j ∈ AdmissibleControl T)
    {C_L1 : ℝ} (hC_L1 : 0 ≤ C_L1)
    (hL1 : ∀ j, ∫ t in (0 : ℝ)..T, |u' j t - u j t| ≤ C_L1) :
    |cost T A B r R₀ ϑ s₀ u' - cost T A B r R₀ ϑ s₀ u| ≤
      (∑ i : Fin M, B i * T) * (∑ j : Fin N, C_L1 / r j) := by
  have htraj_diff : ∀ j, ∀ t ∈ Icc (0 : ℝ) T,
      |agentTraj s₀ u' j t - agentTraj s₀ u j t| ≤ C_L1 := by
    intro j t ht
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) T := left_mem_Icc.2 hT.le
    rw [agentTraj_def, agentTraj_def, add_sub_add_left_eq_sub,
      ← intervalIntegral.integral_sub
        (admissibleControl_intervalIntegrable (hu' j) h0 ht)
        (admissibleControl_intervalIntegrable (hu j) h0 ht)]
    have habs_int : IntervalIntegrable (fun σ ↦ |u' j σ - u j σ|) volume 0 T :=
      ((admissibleControl_intervalIntegrable (hu' j) h0 (right_mem_Icc.2 hT.le)).sub
        (admissibleControl_intervalIntegrable (hu j) h0 (right_mem_Icc.2 hT.le))).norm
    calc |∫ σ in (0 : ℝ)..t, (u' j σ - u j σ)|
        ≤ ∫ σ in (0 : ℝ)..t, |u' j σ - u j σ| :=
          intervalIntegral.abs_integral_le_integral_abs ht.1
      _ ≤ ∫ σ in (0 : ℝ)..T, |u' j σ - u j σ| :=
          intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
            (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) habs_int
      _ ≤ C_L1 := hL1 j
  have hrate_diff : ∀ i : Fin M, ∀ σ ∈ Icc (0 : ℝ) T,
      |uncertaintyRate A B r ϑ (agentTraj s₀ u') i σ -
        uncertaintyRate A B r ϑ (agentTraj s₀ u) i σ| ≤
        B i * ∑ j : Fin N, C_L1 / r j := by
    intro i σ hσ
    rw [uncertaintyRate_def, uncertaintyRate_def, jointMonitoring_def, jointMonitoring_def]
    have hB0 : 0 ≤ B i := (lt_trans (hA i) (hAB i)).le
    have hsub_eq :
        (A i - B i * (1 - ∏ j : Fin N,
          (1 - monitoringFun r j (ϑ i σ) (agentTraj s₀ u' j σ)))) -
        (A i - B i * (1 - ∏ j : Fin N,
          (1 - monitoringFun r j (ϑ i σ) (agentTraj s₀ u j σ)))) =
        B i * (∏ j : Fin N, (1 - monitoringFun r j (ϑ i σ) (agentTraj s₀ u' j σ)) -
          ∏ j : Fin N, (1 - monitoringFun r j (ϑ i σ) (agentTraj s₀ u j σ))) := by
      ring
    rw [hsub_eq, abs_mul, abs_of_nonneg hB0]
    refine mul_le_mul_of_nonneg_left ?_ hB0
    have hprod := finset_prod_sub_le_sum Finset.univ
      (fun j : Fin N ↦ 1 - monitoringFun r j (ϑ i σ) (agentTraj s₀ u' j σ))
      (fun j : Fin N ↦ 1 - monitoringFun r j (ϑ i σ) (agentTraj s₀ u j σ))
      (fun j _ ↦ ⟨sub_nonneg.2 (monitoringFun_le_one (hr j) _ _),
        sub_le_self 1 (monitoringFun_nonneg r j _ _)⟩)
      (fun j _ ↦ ⟨sub_nonneg.2 (monitoringFun_le_one (hr j) _ _),
        sub_le_self 1 (monitoringFun_nonneg r j _ _)⟩)
    refine le_trans hprod (Finset.sum_le_sum fun j _ ↦ ?_)
    have h1 : |(1 - monitoringFun r j (ϑ i σ) (agentTraj s₀ u' j σ)) -
        (1 - monitoringFun r j (ϑ i σ) (agentTraj s₀ u j σ))| =
        |monitoringFun r j (ϑ i σ) (agentTraj s₀ u' j σ) -
          monitoringFun r j (ϑ i σ) (agentTraj s₀ u j σ)| := by
      rw [show (1 - monitoringFun r j (ϑ i σ) (agentTraj s₀ u' j σ)) -
          (1 - monitoringFun r j (ϑ i σ) (agentTraj s₀ u j σ)) =
          -(monitoringFun r j (ϑ i σ) (agentTraj s₀ u' j σ) -
            monitoringFun r j (ϑ i σ) (agentTraj s₀ u j σ)) by ring, abs_neg]
    rw [h1]
    have hlip := monitoringFun_abs_sub_le (hr j) (ϑ i σ) (agentTraj s₀ u' j σ)
      (ϑ i σ) (agentTraj s₀ u j σ)
    simp only [sub_self, abs_zero, zero_add] at hlip
    exact le_trans hlip (div_le_div_of_nonneg_right (htraj_diff j σ hσ) (hr j).le)
  have hsum_nonneg : 0 ≤ ∑ j : Fin N, C_L1 / r j :=
    Finset.sum_nonneg fun j _ ↦ div_nonneg hC_L1 (hr j).le
  have hR_diff : ∀ i : Fin M, ∀ t ∈ Icc (0 : ℝ) T,
      |uncertaintyTraj A B r R₀ ϑ (agentTraj s₀ u') i t -
        uncertaintyTraj A B r R₀ ϑ (agentTraj s₀ u) i t| ≤
        B i * (∑ j : Fin N, C_L1 / r j) * T := by
    intro i t ht
    have hB0 : 0 ≤ B i := (lt_trans (hA i) (hAB i)).le
    have hδ0 : 0 ≤ B i * ∑ j : Fin N, C_L1 / r j := mul_nonneg hB0 hsum_nonneg
    have hbound := uncertaintyTraj_abs_sub_le_of_rate_bound hr (hA i) (hAB i) R₀ (hϑ i)
      (fun j ↦ agentTraj_continuousOn s₀ (hu j))
      (fun j ↦ agentTraj_continuousOn s₀ (hu' j)) hδ0 (hrate_diff i) ht
    exact le_trans hbound (mul_le_mul_of_nonneg_left ht.2 hδ0)
  rw [cost_def, cost_def, ← mul_sub, abs_mul, abs_of_pos (one_div_pos.2 hT)]
  have hint_fn : ∀ w : Fin N → ℝ → ℝ, (∀ j, w j ∈ AdmissibleControl T) →
      IntervalIntegrable
        (fun t ↦ ∑ i : Fin M, uncertaintyTraj A B r R₀ ϑ (agentTraj s₀ w) i t)
        volume 0 T := by
    intro w hw
    have h_each : ∀ i : Fin M, IntervalIntegrable
        (uncertaintyTraj A B r R₀ ϑ (agentTraj s₀ w) i) volume 0 T := fun i ↦
      (uncertaintyTraj_continuousOn hr (hA i) (hAB i) R₀ (hϑ i)
        (fun j ↦ agentTraj_continuousOn s₀ (hw j))).intervalIntegrable_of_Icc hT.le
    induction (Finset.univ : Finset (Fin M)) using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      have heq : (fun t ↦ ∑ i ∈ insert a S, uncertaintyTraj A B r R₀ ϑ (agentTraj s₀ w) i t) =
          fun t ↦ uncertaintyTraj A B r R₀ ϑ (agentTraj s₀ w) a t +
            ∑ i ∈ S, uncertaintyTraj A B r R₀ ϑ (agentTraj s₀ w) i t := by
        ext t; exact Finset.sum_insert ha
      rw [heq]; exact (h_each a).add ih
  have hint_sub : IntervalIntegrable
      (fun t ↦ (∑ i : Fin M, uncertaintyTraj A B r R₀ ϑ (agentTraj s₀ u') i t) -
        (∑ i : Fin M, uncertaintyTraj A B r R₀ ϑ (agentTraj s₀ u) i t)) volume 0 T :=
    (hint_fn u' hu').sub (hint_fn u hu)
  have hconst_int : IntervalIntegrable
      (fun _ : ℝ ↦ ∑ i : Fin M, B i * (∑ j : Fin N, C_L1 / r j) * T) volume 0 T :=
    intervalIntegrable_const
  have habs_le_const : ∀ t ∈ Icc (0 : ℝ) T,
      |(∑ i : Fin M, uncertaintyTraj A B r R₀ ϑ (agentTraj s₀ u') i t) -
        (∑ i : Fin M, uncertaintyTraj A B r R₀ ϑ (agentTraj s₀ u) i t)| ≤
        ∑ i : Fin M, B i * (∑ j : Fin N, C_L1 / r j) * T := by
    intro t ht
    rw [← Finset.sum_sub_distrib]
    exact le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ ↦ hR_diff i t ht)
  have hint_bound : |(∫ t in (0 : ℝ)..T,
        ∑ i : Fin M, uncertaintyTraj A B r R₀ ϑ (agentTraj s₀ u') i t) -
      (∫ t in (0 : ℝ)..T,
        ∑ i : Fin M, uncertaintyTraj A B r R₀ ϑ (agentTraj s₀ u) i t)| ≤
      (∑ i : Fin M, B i * (∑ j : Fin N, C_L1 / r j) * T) * T := by
    rw [← intervalIntegral.integral_sub (hint_fn u' hu') (hint_fn u hu)]
    calc |∫ t in (0 : ℝ)..T, ((∑ i : Fin M, uncertaintyTraj A B r R₀ ϑ (agentTraj s₀ u') i t) -
            (∑ i : Fin M, uncertaintyTraj A B r R₀ ϑ (agentTraj s₀ u) i t))|
        ≤ ∫ t in (0 : ℝ)..T, |(∑ i : Fin M, uncertaintyTraj A B r R₀ ϑ (agentTraj s₀ u') i t) -
            (∑ i : Fin M, uncertaintyTraj A B r R₀ ϑ (agentTraj s₀ u) i t)| :=
          intervalIntegral.abs_integral_le_integral_abs hT.le
      _ ≤ ∫ _ in (0 : ℝ)..T, ∑ i : Fin M, B i * (∑ j : Fin N, C_L1 / r j) * T :=
          intervalIntegral.integral_mono_on hT.le hint_sub.norm hconst_int habs_le_const
      _ = (∑ i : Fin M, B i * (∑ j : Fin N, C_L1 / r j) * T) * T := by
          simp [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  have hsum_factor : ∑ i : Fin M, B i * (∑ j : Fin N, C_L1 / r j) * T =
      (∑ i : Fin M, B i * T) * (∑ j : Fin N, C_L1 / r j) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hsum_factor] at hint_bound
  calc (1 / T) * |(∫ t in (0 : ℝ)..T,
        ∑ i : Fin M, uncertaintyTraj A B r R₀ ϑ (agentTraj s₀ u') i t) -
      (∫ t in (0 : ℝ)..T,
        ∑ i : Fin M, uncertaintyTraj A B r R₀ ϑ (agentTraj s₀ u) i t)|
      ≤ (1 / T) * (((∑ i : Fin M, B i * T) * (∑ j : Fin N, C_L1 / r j)) * T) :=
        mul_le_mul_of_nonneg_left hint_bound (one_div_nonneg.2 hT.le)
    _ = (∑ i : Fin M, B i * T) * (∑ j : Fin N, C_L1 / r j) := by
        field_simp [ne_of_gt hT]

private lemma exists_paramNeighborhood_L1_bound {N M : ℕ} {T Δmin : ℝ} {r : Fin N → ℝ}
    {dϑ ϑ : Fin M → ℝ → ℝ} (hSA : StandingAssumptions T r dϑ ϑ Δmin)
    (y₀ : ParamSpace N M T Δmin) {δ : ℝ} (hδ : 0 < δ) :
    ∃ U : Set (ParamSpace N M T Δmin), IsOpen U ∧ y₀ ∈ U ∧
      ∀ y ∈ U, ∀ j : Fin N,
        ∫ t in (0 : ℝ)..T, |paramToControl dϑ y j t - paramToControl dϑ y₀ j t| ≤
          6 * (maxSensingBlocks T Δmin : ℝ) * δ := by
  let _ : TopologicalSpace (Fin M) := ⊥
  let _ : TopologicalSpace (Fin 3) := ⊥
  have : DiscreteTopology (Fin M) := ⟨rfl⟩
  have : DiscreteTopology (Fin 3) := ⟨rfl⟩
  set n := maxSensingBlocks T Δmin
  let U : Set (ParamSpace N M T Δmin) :=
    { y | ∀ j : Fin N,
      (y j).targetIdx = (y₀ j).targetIdx ∧
      (y j).sign1 = (y₀ j).sign1 ∧
      (y j).sign2 = (y₀ j).sign2 ∧
      (∀ k : Fin (n + 1), dist ((y j).tBar k) ((y₀ j).tBar k) < δ) ∧
      (∀ ℓ : Fin n, dist ((y j).tCheck ℓ) ((y₀ j).tCheck ℓ) < δ) ∧
      (∀ ℓ : Fin n, dist ((y j).tHat ℓ) ((y₀ j).tHat ℓ) < δ) }
  have hU_open : IsOpen U := by
    have heq : U = ⋂ j : Fin N,
        (fun y : ParamSpace N M T Δmin ↦ y j) ⁻¹'
          ((agentParamEmbed M n T) ⁻¹'
            ({(y₀ j).targetIdx} ×ˢ {(y₀ j).sign1} ×ˢ {(y₀ j).sign2} ×ˢ
              { tb | ∀ k : Fin (n + 1), dist (tb k) ((y₀ j).tBar k) < δ } ×ˢ
              { tc | ∀ ℓ : Fin n, dist (tc ℓ) ((y₀ j).tCheck ℓ) < δ } ×ˢ
              { th | ∀ ℓ : Fin n, dist (th ℓ) ((y₀ j).tHat ℓ) < δ })) := by
      ext y
      simp only [U, mem_iInter, mem_preimage, agentParamEmbed, mem_prod, mem_singleton_iff,
        mem_ofPred_eq]
    rw [heq]
    refine isOpen_iInter_of_finite fun j ↦ ?_
    have hproj : Continuous (fun y : ParamSpace N M T Δmin ↦ y j) :=
      @continuous_apply (Fin N) (fun _ ↦ AgentParam M n T) _ j
    refine hproj.isOpen_preimage _ ?_
    have hind : Topology.IsInducing (agentParamEmbed M n T) := ⟨rfl⟩
    rw [hind.isOpen_iff]
    refine ⟨_, ?_, rfl⟩
    have ho_pi : ∀ (m : ℕ) (f₀ : Fin m → ℝ),
        IsOpen { f : Fin m → ℝ | ∀ k, dist (f k) (f₀ k) < δ } := fun m f₀ ↦ by
      rw [show { f : Fin m → ℝ | ∀ k, dist (f k) (f₀ k) < δ } =
          ⋂ k, (fun f : Fin m → ℝ ↦ f k) ⁻¹' Metric.ball (f₀ k) δ by
        ext f; simp [Metric.mem_ball]]
      exact isOpen_iInter_of_finite fun k ↦
        (continuous_apply k).isOpen_preimage _ Metric.isOpen_ball
    exact (isOpen_discrete _).prod ((isOpen_discrete _).prod ((isOpen_discrete _).prod
      ((ho_pi _ _).prod ((ho_pi _ _).prod (ho_pi _ _)))))
  have hy₀U : y₀ ∈ U := fun _ ↦ ⟨rfl, rfl, rfl, fun _ ↦ by simpa, fun _ ↦ by simpa,
    fun _ ↦ by simpa⟩
  refine ⟨U, hU_open, hy₀U, fun y hyU j ↦ ?_⟩
  rcases hyU j with ⟨h1, h2, h3, h4, h5, h6⟩
  exact agentParamToControl_L1_bound hSA.measurable_dϑ
    (fun t ht i ↦ hSA.target_vel_bound t ht i) hSA.pos_T.le h1 h2 h3
    (fun k ↦ by simpa [Real.dist_eq] using (h4 k).le)
    (fun ℓ ↦ by simpa [Real.dist_eq] using (h5 ℓ).le)
    (fun ℓ ↦ by simpa [Real.dist_eq] using (h6 ℓ).le)

/-- Continuity of `H = paramToControl dϑ` into `L¹([0, T]; ℝ^N)` (Lemma 3,
Eq. (10), `sections/optimal_control_characterization.tex:105-112`): for every parameter tuple `y₀`
and `ε > 0`, there exists an open neighborhood `U` of `y₀` in `ParamSpace N M T Δmin` on which
`∑ j, ∫ t in 0..T, |H(y)_j(t) - H(y₀)_j(t)| < ε`. -/
theorem paramToControl_continuous_L1 {N M : ℕ} {T Δmin : ℝ} {r : Fin N → ℝ}
    {dϑ ϑ : Fin M → ℝ → ℝ} (hSA : StandingAssumptions T r dϑ ϑ Δmin)
    (y₀ : ParamSpace N M T Δmin) {ε : ℝ} (hε : 0 < ε) :
    ∃ U : Set (ParamSpace N M T Δmin), IsOpen U ∧ y₀ ∈ U ∧
      ∀ y ∈ U, ∑ j : Fin N,
        ∫ t in (0 : ℝ)..T, |paramToControl dϑ y j t - paramToControl dϑ y₀ j t| < ε := by
  set n := maxSensingBlocks T Δmin
  set δ : ℝ := ε / (6 * (N : ℝ) * (n : ℝ) + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨U, hU_open, hy₀U, hL1⟩ := exists_paramNeighborhood_L1_bound hSA y₀ hδ
  refine ⟨U, hU_open, hy₀U, fun y hyU ↦ ?_⟩
  calc ∑ j : Fin N,
      ∫ t in (0 : ℝ)..T, |paramToControl dϑ y j t - paramToControl dϑ y₀ j t|
      ≤ ∑ _j : Fin N, 6 * (n : ℝ) * δ := Finset.sum_le_sum fun j _ ↦ hL1 y hyU j
    _ = (6 * (N : ℝ) * (n : ℝ)) * δ := by simp; ring
    _ < ε := by
        dsimp [δ]
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith

/-- Lemma 3 (`sections/optimal_control_characterization.tex:81-87`): the map `y ↦ J(H(y))` is
continuous on the compact parameter space `ParamSpace N M T Δmin`, and `J(H(T_map(u))) ≤ J(u)` for
every admissible control `u`. -/
theorem lem_compact_parameter_space {N M : ℕ} {T Δmin : ℝ} {A B : Fin M → ℝ} {r : Fin N → ℝ}
    {dϑ ϑ : Fin M → ℝ → ℝ} (hSA : StandingAssumptions T r dϑ ϑ Δmin) [NeZero M]
    (hA : ∀ i, 0 < A i) (hAB : ∀ i, A i < B i) (R₀ : Fin M → ℝ) (s₀ : Fin N → ℝ) :
    Continuous (fun y : ParamSpace N M T Δmin ↦
      cost T A B r R₀ ϑ s₀ (paramToControl dϑ y)) ∧
    ∀ u, (∀ j, u j ∈ AdmissibleControl T) →
      cost T A B r R₀ ϑ s₀ (paramToControl dϑ (controlToParam hSA s₀ u)) ≤
        cost T A B r R₀ ϑ s₀ u := by
  refine ⟨?_, fun u hu ↦ lem_finite_parameters hSA hA hAB R₀ s₀ hu⟩
  have hdϑ := hSA.measurable_dϑ
  rw [continuous_iff_continuousAt]
  intro y₀ V hV
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hV
  set n := maxSensingBlocks T Δmin
  let C : ℝ := (∑ i : Fin M, B i * T) * (∑ j : Fin N, (6 * (n : ℝ)) / r j)
  have hC0 : 0 ≤ C := mul_nonneg
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (lt_trans (hA i) (hAB i)).le hSA.pos_T.le)
    (Finset.sum_nonneg fun j _ ↦ div_nonneg (by positivity) (hSA.pos_r j).le)
  set δ : ℝ := ε / (C + 1)
  have hδ : 0 < δ := div_pos hε (by linarith)
  obtain ⟨U, hU_open, hy₀U, hL1⟩ := exists_paramNeighborhood_L1_bound hSA y₀ hδ
  refine Filter.mem_map.2 (Filter.mem_of_superset (hU_open.mem_nhds hy₀U) fun y hyU ↦ hball ?_)
  rw [Metric.mem_ball, Real.dist_eq]
  have hcost_diff := cost_sub_le_of_L1_bound hSA.pos_T hSA.pos_r hA hAB R₀
    (fun i ↦ (target_continuous' hSA i).continuousOn) s₀
    (paramToControl_mem_admissibleControl hdϑ (fun t ht i ↦ hSA.target_vel_bound t ht i) y₀)
    (paramToControl_mem_admissibleControl hdϑ (fun t ht i ↦ hSA.target_vel_bound t ht i) y)
    (by positivity) (hL1 y hyU)
  have hsum_j : ∑ j : Fin N, (6 * (n : ℝ) * δ) / r j =
      (∑ j : Fin N, (6 * (n : ℝ)) / r j) * δ := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hbound_eq : (∑ i : Fin M, B i * T) * (∑ j : Fin N, (6 * (n : ℝ) * δ) / r j) = C * δ := by
    rw [hsum_j, ← mul_assoc]
  rw [hbound_eq] at hcost_diff
  exact lt_of_le_of_lt hcost_diff (by
    dsimp [δ]; rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith)

/-- Theorem 1 (`sections/optimal_control_characterization.tex:117-119`): under
`StandingAssumptions`, there exist an optimal parameter tuple `π* ∈ ParamSpace N M T Δmin` and an
optimal bang-track-bang control `u* = paramToControl dϑ π*` minimizing the average uncertainty
cost `J(u)` over all admissible controls. -/
theorem exists_optimal_control {N M : ℕ} {T Δmin : ℝ} {A B : Fin M → ℝ} {r : Fin N → ℝ}
    {dϑ ϑ : Fin M → ℝ → ℝ} (hSA : StandingAssumptions T r dϑ ϑ Δmin) [NeZero M]
    (hA : ∀ i, 0 < A i) (hAB : ∀ i, A i < B i) (R₀ : Fin M → ℝ) (s₀ : Fin N → ℝ) :
    ∃ (π_star : ParamSpace N M T Δmin) (u_star : Fin N → ℝ → ℝ),
      paramToControl dϑ π_star = u_star ∧
      (∀ j, u_star j ∈ AdmissibleControl T) ∧
      ∀ u, (∀ j, u j ∈ AdmissibleControl T) →
        cost T A B r R₀ ϑ s₀ u_star ≤ cost T A B r R₀ ϑ s₀ u := by
  have hdϑ := hSA.measurable_dϑ
  obtain ⟨hcont, hred⟩ := lem_compact_parameter_space hSA hA hAB R₀ s₀
  have : Nonempty (ParamSpace N M T Δmin) := paramSpace_nonempty hSA.pos_T.le
  rcases (paramSpace_isCompact N M T Δmin).exists_isMinOn Set.univ_nonempty hcont.continuousOn with
    ⟨π_star, _, hmin⟩
  refine ⟨π_star, paramToControl dϑ π_star, rfl,
    paramToControl_mem_admissibleControl hdϑ (fun t ht i ↦ hSA.target_vel_bound t ht i) π_star,
    fun u hu ↦ ?_⟩
  exact le_trans (hmin (mem_univ (controlToParam hSA s₀ u))) (hred u hu)

/-- Unconditional non-degenerate joint-hypothesis witness for `exists_optimal_control` with
`N = 2` agents, `M = 2` targets, horizon `T = 1`, and separation `Δmin = 1`. -/
theorem exists_optimal_control_witness :
    let T : ℝ := 1
    let Δmin : ℝ := 1
    let r : Fin 2 → ℝ := ![1, 1]
    let A : Fin 2 → ℝ := ![1, 2]
    let B : Fin 2 → ℝ := ![3, 4]
    let ϑ : Fin 2 → ℝ → ℝ := fun i t ↦ if i = 0 then (1 / 2) * t else 4 - (1 / 2) * t
    let dϑ : Fin 2 → ℝ → ℝ := fun i _ ↦ if i = 0 then 1 / 2 else -1 / 2
    let R₀ : Fin 2 → ℝ := ![1, 2]
    let s₀ : Fin 2 → ℝ := ![-1, 4]
    StandingAssumptions T r dϑ ϑ Δmin ∧
      ∃ (π_star : ParamSpace 2 2 T Δmin) (u_star : Fin 2 → ℝ → ℝ),
        paramToControl dϑ π_star = u_star ∧
        (∀ j, u_star j ∈ AdmissibleControl T) ∧
        ∀ u, (∀ j, u j ∈ AdmissibleControl T) →
          cost T A B r R₀ ϑ s₀ u_star ≤ cost T A B r R₀ ϑ s₀ u := by
  intro T Δmin r A B ϑ dϑ R₀ s₀
  have hSA : StandingAssumptions T r dϑ ϑ Δmin := by
    refine ⟨by norm_num [T], by norm_num [Δmin], fun j ↦ by fin_cases j <;> norm_num [r],
      ?_, ?_, ?_⟩
    · intro i t
      fin_cases i
      · simpa [ϑ, dϑ] using ((hasDerivAt_id' t).const_mul (1 / 2 : ℝ))
      · have hd := ((hasDerivAt_id' t).const_mul (1 / 2 : ℝ)).const_sub (4 : ℝ)
        simpa [ϑ, dϑ] using hd.congr_deriv (by norm_num)
    · intro t _ i
      fin_cases i <;> norm_num [dϑ]
    · intro t ht i₁ i₂ hne j
      fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j <;> simp at hne
      · dsimp [ϑ, r, Δmin]; rw [abs_of_nonpos (by linarith [ht.1, ht.2])]; linarith [ht.1, ht.2]
      · dsimp [ϑ, r, Δmin]; rw [abs_of_nonpos (by linarith [ht.1, ht.2])]; linarith [ht.1, ht.2]
      · dsimp [ϑ, r, Δmin]; rw [abs_of_nonneg (by linarith [ht.1, ht.2])]; linarith [ht.1, ht.2]
      · dsimp [ϑ, r, Δmin]; rw [abs_of_nonneg (by linarith [ht.1, ht.2])]; linarith [ht.1, ht.2]
  exact ⟨hSA, exists_optimal_control hSA (fun i ↦ by fin_cases i <;> norm_num [A])
    (fun i ↦ by fin_cases i <;> norm_num [A, B]) R₀ s₀⟩

end Papers.arxiv_2210_01294

