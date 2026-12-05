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

public import Papers.arxiv_2205_05556.AsymptoticallyAutonomous
public import Papers.arxiv_2205_05556.DifferenceEquations
public import Mathlib.Analysis.Normed.Algebra.GelfandRadius

/-!
# Asymptotically Autonomous Linear and Semilinear Difference Equations in Normed Spaces

Formalization of the Banach-space sufficient criteria for asymptotic autonomy in Subsection 4.2
("Asymptotically autonomous difference equations", Theorems 4.13 and 4.14 and the spectral-radius
remark) of `arXiv:2205.05556v1` under standard Lean axioms on canonical `Mathlib` and
`PaperLib` carriers.

## Main declarations

* Constant-linear transition and spectral-radius bound:
  `linTransition_const_add_nat`, `linTransition_const_of_le`,
  `norm_linTransition_const_le_of_gelfandRadius_lt`.
* Asymptotically autonomous linear difference equations:
  `tendsto_asymptoticallyAutonomous_linear_on`,
  `tendsto_asymptoticallyAutonomous_linear`.
* Asymptotically autonomous semilinear difference equations:
  `norm_iterate_semilinear_le_of_basepoint`,
  `norm_iterate_semilinear_le_zero`,
  `exists_exp_bound_asymptoticallyAutonomous_semilinear`,
  `tendsto_asymptoticallyAutonomous_semilinear`.

## Source correspondence

* `ForwardPullbackDynamics.tex` (Section 4.2, L848–948):
  Theorem 4.13 (, L849–886), Przyłuski spectral-radius remark (L899–903), and
  Theorem 4.14 (, L888–948).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2205_05556

open Set Filter Topology Bornology
open scoped NNReal ENNReal

/-! ### Constant-linear transition operators and Przyłuski spectral-radius remark -/

section ConstantLinearTransition

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- For a constant operator `L : X →L[ℝ] X`, the `n`-step linear transition operator
`linTransition (fun _ ↦ L) (τ + n) τ` equals `L ^ n`. -/
lemma linTransition_const_add_nat (L : X →L[ℝ] X) (τ : ℤ) (n : ℕ) :
    linTransition (fun _ ↦ L) (τ + n) τ = L ^ n := by
  induction n with
  | zero =>
    simp [ContinuousLinearMap.one_def]
  | succ n ih =>
    rw [show τ + ((n + 1 : ℕ) : ℤ) = (τ + n) + 1 by push_cast; ring,
      linTransition_succ_of_le _ (by omega), ih, pow_succ', ContinuousLinearMap.mul_def]

/-- For `s ≤ t`, `linTransition (fun _ ↦ L) t s = L ^ (t - s).toNat`. -/
lemma linTransition_const_of_le (L : X →L[ℝ] X) {s t : ℤ} (hst : s ≤ t) :
    linTransition (fun _ ↦ L) t s = L ^ (t - s).toNat := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, t = s + n := ⟨(t - s).toNat, by omega⟩
  rw [add_sub_cancel_left, Int.toNat_natCast]
  exact linTransition_const_add_nat L s n

/-- If `α ∈ (gelfandRadius L, 1)`, then there exists `K ≥ 1` such that
`‖linTransition (fun _ ↦ L) t s‖ ≤ K * α ^ (t - s).toNat` for all `s ≤ t`. -/
theorem norm_linTransition_const_le_of_gelfandRadius_lt {L : X →L[ℝ] X} {α : ℝ}
    (hα : α ∈ Set.Ioo (gelfandRadius L) 1) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ s t : ℤ, s ≤ t →
      ‖linTransition (fun _ ↦ L) t s‖ ≤ K * α ^ (t - s).toNat := by
  obtain ⟨C₀, _, hC₀⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt L hα.1
  have hα0 : 0 ≤ α := (gelfandRadius_nonneg L).trans hα.1.le
  refine ⟨max 1 C₀, le_max_left 1 C₀, fun s t hst ↦ ?_⟩
  rw [linTransition_const_of_le L hst]
  exact (hC₀ _).trans (mul_le_mul_of_nonneg_right (le_max_right 1 C₀) (pow_nonneg hα0 _))

end ConstantLinearTransition

/-! ### Theorem 4.13: Asymptotically autonomous linear difference equations -/

section Theorem413

private lemma tendsto_geom_conv_zero {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) {η : ℕ → ℝ}
    (hη_nonneg : ∀ k, 0 ≤ η k) (hη_lim : Tendsto η atTop (𝓝 0)) :
    Tendsto (fun s : ℕ ↦ ∑ k ∈ Finset.range s, q ^ (s - 1 - k) * η k) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have h1q : 0 < 1 - q := by linarith
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hη_lim) (ε * (1 - q) / 2) (by positivity)
  let S₁ : ℝ := ∑ k ∈ Finset.range N₁, η k
  have hS₁_nonneg : 0 ≤ S₁ := Finset.sum_nonneg fun k _ ↦ hη_nonneg k
  have htail_lim : Tendsto (fun m : ℕ ↦ S₁ * q ^ m) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul S₁
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp htail_lim) (ε / 2) (by linarith)
  refine ⟨N₁ + N₂ + 1, fun s hs ↦ ?_⟩
  have hNonneg : 0 ≤ ∑ k ∈ Finset.range s, q ^ (s - 1 - k) * η k :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (pow_nonneg hq0 _) (hη_nonneg k)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hNonneg]
  have hN₁_le : N₁ ≤ s := by omega
  rw [← Finset.sum_range_add_sum_Ico _ hN₁_le]
  have hPart1 : (∑ k ∈ Finset.range N₁, q ^ (s - 1 - k) * η k) < ε / 2 := by
    have hle : (∑ k ∈ Finset.range N₁, q ^ (s - 1 - k) * η k) ≤ S₁ * q ^ (s - N₁) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      have hexp : s - N₁ ≤ s - 1 - k := by omega
      have hpow : q ^ (s - 1 - k) ≤ q ^ (s - N₁) := pow_le_pow_of_le_one hq0 hq1.le hexp
      exact (mul_le_mul_of_nonneg_right hpow (hη_nonneg k)).trans_eq (mul_comm _ _)
    have hd := hN₂ (s - N₁) (by omega)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hS₁_nonneg (pow_nonneg hq0 _))] at hd
    exact hle.trans_lt hd
  have hPart2 : (∑ k ∈ Finset.Ico N₁ s, q ^ (s - 1 - k) * η k) ≤ ε / 2 := by
    have hle1 : (∑ k ∈ Finset.Ico N₁ s, q ^ (s - 1 - k) * η k) ≤
        ∑ k ∈ Finset.Ico N₁ s, q ^ (s - 1 - k) * (ε * (1 - q) / 2) := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      rw [Finset.mem_Ico] at hk
      have hd := hN₁ k hk.1
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hη_nonneg k)] at hd
      exact mul_le_mul_of_nonneg_left hd.le (pow_nonneg hq0 _)
    have hle2 : (∑ k ∈ Finset.Ico N₁ s, q ^ (s - 1 - k)) ≤ 1 / (1 - q) := by
      have hsub_sum : (∑ k ∈ Finset.Ico N₁ s, q ^ (s - 1 - k)) ≤
          ∑ k ∈ Finset.range s, q ^ (s - 1 - k) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun k hk ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2)
          (fun _ _ _ ↦ pow_nonneg hq0 _)
      have hrefl : (∑ k ∈ Finset.range s, q ^ (s - 1 - k)) = ∑ j ∈ Finset.range s, q ^ j :=
        Finset.sum_range_reflect (fun j ↦ q ^ j) s
      have hgeom : (∑ j ∈ Finset.range s, q ^ j) ≤ 1 / (1 - q) := by
        rw [geom_sum_eq hq1.ne, le_div_iff₀ h1q]
        have hq_pow : 0 ≤ q ^ s := pow_nonneg hq0 s
        have h1 : (q ^ s - 1) / (q - 1) * (1 - q) = 1 - q ^ s := by
          field_simp [(by linarith : q - 1 ≠ 0)]; ring
        linarith
      exact (hsub_sum.trans_eq hrefl).trans hgeom
    rw [← Finset.sum_mul] at hle1
    refine hle1.trans ((mul_le_mul_of_nonneg_right hle2 (by positivity)).trans_eq ?_)
    field_simp [h1q.ne']
  linarith

private lemma sum_Ico_prod_const_le_div {q b : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hb : 0 ≤ b)
    (t₀ : ℤ) (m : ℕ) :
    (∑ s ∈ Finset.Ico t₀ (t₀ + (m : ℤ)),
      b * ∏ _r ∈ Finset.Ico (s + 1) (t₀ + (m : ℤ)), q) ≤ b / (1 - q) := by
  have h1q : 0 < 1 - q := by linarith
  have hbij : (∑ s ∈ Finset.Ico t₀ (t₀ + (m : ℤ)),
      b * ∏ _r ∈ Finset.Ico (s + 1) (t₀ + (m : ℤ)), q) =
      b * ∑ k ∈ Finset.range m, q ^ (m - 1 - k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun s _ ↦ (s - t₀).toNat) ?_ ?_ ?_ ?_
    · intro s hs; rw [Finset.mem_Ico] at hs; rw [Finset.mem_range]; omega
    · intro s₁ hs₁ s₂ hs₂ heq; rw [Finset.mem_Ico] at hs₁ hs₂; omega
    · intro k hk; rw [Finset.mem_range] at hk
      exact ⟨t₀ + k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro s hs; rw [Finset.mem_Ico] at hs
      rw [Finset.prod_const, Int.card_Ico]
      rw [show (t₀ + (m : ℤ) - (s + 1)).toNat = m - 1 - (s - t₀).toNat by omega]
  rw [hbij, Finset.sum_range_reflect (fun j ↦ q ^ j) m, geom_sum_eq hq1.ne]
  have hgeom_le : (q ^ m - 1) / (q - 1) ≤ 1 / (1 - q) := by
    rw [le_div_iff₀ h1q]
    have h1 : (q ^ m - 1) / (q - 1) * (1 - q) = 1 - q ^ m := by
      field_simp [(by linarith : q - 1 ≠ 0)]; ring
    linarith [pow_nonneg hq0 m]
  exact (mul_le_mul_of_nonneg_left hgeom_le hb).trans_eq (by ring)

/-- On a discrete interval `I` unbounded above, if `Lseq t → L` and `bSeq t → b` along
`atTop ⊓ 𝓟 I` with `gelfandRadius L < 1`, then trajectories of `t u ↦ Lseq t u + bSeq t` from
`τ ∈ I` converge uniformly to iterates of `u ↦ L u + b` on every bounded subset `A ⊆ X`. -/
theorem tendsto_asymptoticallyAutonomous_linear_on
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {I : Set ℤ}
    (hI : IsDiscreteInterval I) (htop : IsUnboundedAbove I)
    {Lseq : ℤ → X →L[ℝ] X} {L : X →L[ℝ] X} {bSeq : ℤ → X} {b : X}
    (hL : Tendsto Lseq (atTop ⊓ 𝓟 I) (𝓝 L)) (hb : Tendsto bSeq (atTop ⊓ 𝓟 I) (𝓝 b))
    (hg : gelfandRadius L < 1) {A : Set X} (hAbdd : IsBounded A) {τ : ℤ} (hτ : τ ∈ I) :
    Tendsto (fun s : ℕ ↦
      ⨆ a ∈ A, edist (genSol (fun t u ↦ Lseq t u + bSeq t) (τ + s) τ a)
        ((fun u ↦ L u + b)^[s] a)) atTop (𝓝 0) ∧
    Tendsto (fun s : ℕ ↦
      sSup ((fun a ↦ ‖genSol (fun t u ↦ Lseq t u + bSeq t) (τ + s) τ a -
        (fun u ↦ L u + b)^[s] a‖) '' A)) atTop (𝓝 0) := by
  let F : ℤ → X → X := fun t u ↦ Lseq t u + bSeq t
  let f : X → X := fun u ↦ L u + b
  let q : ℝ := (gelfandRadius L + 1) / 2
  have hq_gt : gelfandRadius L < q := by dsimp [q]; linarith
  have hq0 : 0 < q := by linarith [gelfandRadius_nonneg L]
  have hq1 : q < 1 := by dsimp [q]; linarith
  obtain ⟨C₀, _, hC₀⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt L hq_gt
  let C : ℝ := max 1 C₀
  have hC1 : 1 ≤ C := le_max_left 1 C₀
  have hLpow : ∀ n : ℕ, ‖L ^ n‖ ≤ C * q ^ n := fun n ↦
    (hC₀ n).trans (mul_le_mul_of_nonneg_right (le_max_right 1 C₀) (pow_nonneg hq0.le n))
  have hShiftI : Tendsto (fun k : ℕ ↦ τ + (k : ℤ)) atTop (atTop ⊓ 𝓟 I) :=
    tendsto_inf.mpr ⟨tendsto_atTop_add_const_left atTop τ tendsto_natCast_atTop_atTop,
      tendsto_principal.mpr (Filter.Eventually.of_forall fun k ↦ hI.add_nat_mem htop hτ k)⟩
  have hL_norm0 : Tendsto (fun k : ℕ ↦ ‖Lseq (τ + k) - L‖) atTop (𝓝 0) := by
    simpa [dist_eq_norm] using tendsto_iff_dist_tendsto_zero.mp (hL.comp hShiftI)
  have hb_norm0 : Tendsto (fun k : ℕ ↦ ‖bSeq (τ + k) - b‖) atTop (𝓝 0) := by
    simpa [dist_eq_norm] using tendsto_iff_dist_tendsto_zero.mp (hb.comp hShiftI)
  let δ : ℝ := (1 - q) / (2 * C)
  have hδ : 0 < δ := by positivity
  let r : ℝ := q + C * δ
  have hr_eq : r = (1 + q) / 2 := by dsimp [r, δ]; field_simp [(by positivity : C ≠ 0)]; ring
  have hr0 : 0 ≤ r := by linarith
  have hr1 : r < 1 := by linarith
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hL_norm0) δ hδ
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hb_norm0) 1 zero_lt_one
  let N₀ : ℕ := max N₁ N₂
  obtain ⟨R₀, hR₀⟩ := isBounded_iff_forall_norm_le.mp hAbdd
  let B_pre : ℕ → ℝ := Nat.rec (max 0 R₀) fun k prev ↦ ‖Lseq (τ + k)‖ * prev + ‖bSeq (τ + k)‖
  have hB_pre_nonneg : ∀ k : ℕ, 0 ≤ B_pre k := fun k ↦ by
    induction k with
    | zero => exact le_max_left 0 R₀
    | succ k ih => change 0 ≤ ‖Lseq (τ + k)‖ * B_pre k + ‖bSeq (τ + k)‖; positivity
  have hB_pre_bound : ∀ k : ℕ, ∀ a ∈ A, ‖genSol F (τ + k) τ a‖ ≤ B_pre k := fun k ↦ by
    induction k with
    | zero =>
      intro a ha; rw [Nat.cast_zero, add_zero, genSol_self]
      exact (hR₀ a ha).trans (le_max_right 0 R₀)
    | succ k ih =>
      intro a ha
      rw [show τ + ((k + 1 : ℕ) : ℤ) = (τ + k) + 1 by push_cast; ring,
        genSol_succ_of_le _ (by omega)]
      change ‖Lseq (τ + k) (genSol F (τ + k) τ a) + bSeq (τ + k)‖ ≤
        ‖Lseq (τ + k)‖ * B_pre k + ‖bSeq (τ + k)‖
      exact (norm_add_le _ _).trans (add_le_add
        ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_left (ih a ha) (norm_nonneg _))) le_rfl)
  let M₀ : ℝ := ∑ k ∈ Finset.range (N₀ + 1), B_pre k
  have hM₀_nonneg : 0 ≤ M₀ := Finset.sum_nonneg fun k _ ↦ hB_pre_nonneg k
  have hPreLe : ∀ s ≤ N₀, ∀ a ∈ A, ‖genSol F (τ + s) τ a‖ ≤ M₀ := fun s hs a ha ↦
    (hB_pre_bound s a ha).trans
      (Finset.single_le_sum (fun k _ ↦ hB_pre_nonneg k) (Finset.mem_range.mpr (by omega)))
  let M : ℝ := C * M₀ + C * (‖b‖ + 1) / (1 - r)
  have hM_nonneg : 0 ≤ M := by
    have : 0 < 1 - r := by linarith
    positivity
  have hOrbitBound : ∀ s : ℕ, ∀ a ∈ A, ‖genSol F (τ + s) τ a‖ ≤ M := fun s a ha ↦ by
    rcases le_or_gt s N₀ with hs | hs
    · have h1 : M₀ ≤ C * M₀ := le_mul_of_one_le_left hM₀_nonneg hC1
      have h2 : 0 ≤ C * (‖b‖ + 1) / (1 - r) := by
        have : 0 < 1 - r := by linarith
        positivity
      linarith [hPreLe s hs a ha]
    · obtain ⟨m, rfl⟩ : ∃ m : ℕ, s = N₀ + m := ⟨s - N₀, by omega⟩
      let t₀ : ℤ := τ + N₀
      let Itail : Set ℤ := Set.Ici t₀
      have hItail : IsDiscreteInterval Itail :=
        isDiscreteInterval_iff.mpr ⟨⟨t₀, mem_Ici.mpr le_rfl⟩, Set.ordConnected_Ici⟩
      have hproc : genSol F (τ + ((N₀ + m : ℕ) : ℤ)) τ a =
          genSol F (t₀ + m) t₀ (genSol F t₀ τ a) := by
        rw [show τ + ((N₀ + m : ℕ) : ℤ) = t₀ + (m : ℤ) by dsimp [t₀]; omega]
        exact (genSol_process F (by dsimp [t₀]; omega) (by omega) a).symm
      rw [hproc]
      have ht₀_mem : t₀ ∈ Itail := mem_Ici.mpr le_rfl
      have htm_mem : t₀ + (m : ℤ) ∈ Itail :=
        mem_Ici.mpr (Int.le_add_of_nonneg_right (by positivity))
      have hsemi := norm_genSol_semilinear_le (I := Itail) (U := fun _ ↦ Set.univ) (F := F)
        hItail (fun _ ↦ L) (fun t x ↦ (Lseq t - L) x + bSeq t) (fun _ _ _ _ ↦ trivial)
        (fun t _ u _ ↦ by dsimp [F]; rw [FunLike.coe_sub, Pi.sub_apply]; abel)
        (α := fun _ ↦ q) (a := fun _ ↦ δ) (b := fun _ ↦ ‖b‖ + 1) (fun _ ↦ hq0.le) hC1
        (fun s₁ _ t₁ _ hst ↦ by
          rw [linTransition_const_of_le L hst]
          simpa [Int.card_Ico, Int.toNat_of_nonneg (sub_nonneg.mpr hst)] using
            hLpow (t₁ - s₁).toNat)
        (fun _ ↦ hδ.le)
        (fun t ht u _ ↦ by
          have ht_ge : t₀ ≤ t := (mem_stepSet_iff.mp ht).1
          obtain ⟨k, rfl⟩ : ∃ k : ℕ, t = τ + (N₀ + k : ℕ) :=
            ⟨(t - t₀).toNat, by dsimp [t₀] at ht_ge ⊢; omega⟩
          have hLk : ‖Lseq (τ + (N₀ + k : ℕ)) - L‖ ≤ δ := by
            have hd := hN₁ (N₀ + k) ((le_max_left N₁ N₂).trans (Nat.le_add_right N₀ k))
            simpa [Real.dist_eq] using hd.le
          have hbk : ‖bSeq (τ + (N₀ + k : ℕ))‖ ≤ ‖b‖ + 1 := by
            have hd := hN₂ (N₀ + k) ((le_max_right N₁ N₂).trans (Nat.le_add_right N₀ k))
            rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hd
            linarith [norm_sub_norm_le (bSeq (τ + (N₀ + k : ℕ))) b]
          calc ‖(Lseq (τ + (N₀ + k : ℕ)) - L) u + bSeq (τ + (N₀ + k : ℕ))‖
              ≤ ‖(Lseq (τ + (N₀ + k : ℕ)) - L) u‖ + ‖bSeq (τ + (N₀ + k : ℕ))‖ := norm_add_le _ _
            _ ≤ ‖Lseq (τ + (N₀ + k : ℕ)) - L‖ * ‖u‖ + ‖bSeq (τ + (N₀ + k : ℕ))‖ :=
                add_le_add (ContinuousLinearMap.le_opNorm _ _) le_rfl
            _ ≤ (‖b‖ + 1) + δ * ‖u‖ := by
                have := mul_le_mul_of_nonneg_right hLk (norm_nonneg u); linarith)
        ht₀_mem htm_mem (Int.le_add_of_nonneg_right (by positivity))
        (u := genSol F t₀ τ a) trivial
      have hInit : ‖genSol F t₀ τ a‖ ≤ M₀ := hPreLe N₀ le_rfl a ha
      have hProd1 : (∏ _x ∈ Finset.Ico t₀ (t₀ + (m : ℤ)), (q + C * δ)) ≤ 1 := by
        rw [Finset.prod_const]; exact pow_le_one₀ hr0 hr1.le
      have hTermA : C * ‖genSol F t₀ τ a‖ *
          (∏ _x ∈ Finset.Ico t₀ (t₀ + (m : ℤ)), (q + C * δ)) ≤ C * M₀ := by
        calc C * ‖genSol F t₀ τ a‖ * (∏ _x ∈ Finset.Ico t₀ (t₀ + (m : ℤ)), (q + C * δ))
            ≤ C * ‖genSol F t₀ τ a‖ * 1 := mul_le_mul_of_nonneg_left hProd1 (by positivity)
          _ ≤ C * M₀ * 1 := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hInit (by positivity)) zero_le_one
          _ = C * M₀ := mul_one _
      have hTermB : C * (∑ s₁ ∈ Finset.Ico t₀ (t₀ + (m : ℤ)),
          (‖b‖ + 1) * ∏ _x ∈ Finset.Ico (s₁ + 1) (t₀ + (m : ℤ)), (q + C * δ)) ≤
          C * (‖b‖ + 1) / (1 - r) :=
        (mul_le_mul_of_nonneg_left
          (sum_Ico_prod_const_le_div hr0 hr1 (by positivity) t₀ m) (by positivity)).trans_eq
          (mul_div_assoc _ _ _).symm
      exact hsemi.trans (add_le_add hTermA hTermB)
  have hDiffEq : ∀ s : ℕ, ∀ a : X,
      genSol F (τ + s) τ a - f^[s] a =
        ∑ k ∈ Finset.range s, (L ^ (s - 1 - k))
          ((Lseq (τ + k) - L) (genSol F (τ + k) τ a) + (bSeq (τ + k) - b)) := by
    intro s a
    induction s with
    | zero => simp
    | succ s ih =>
      rw [show τ + ((s + 1 : ℕ) : ℤ) = (τ + s) + 1 by push_cast; ring,
        genSol_succ_of_le _ (by omega), Function.iterate_succ_apply']
      have hstep : F (τ + s) (genSol F (τ + s) τ a) - f (f^[s] a) =
          L (genSol F (τ + s) τ a - f^[s] a) +
            ((Lseq (τ + s) - L) (genSol F (τ + s) τ a) + (bSeq (τ + s) - b)) := by
        dsimp [F, f]; rw [map_sub, FunLike.coe_sub, Pi.sub_apply]; abel
      rw [hstep, ih, map_sum, Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero,
        ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      rw [show s - k = (s - 1 - k) + 1 by omega, pow_succ', ContinuousLinearMap.mul_def,
        ContinuousLinearMap.comp_apply]
  let η : ℕ → ℝ := fun k ↦ ‖Lseq (τ + k) - L‖ * M + ‖bSeq (τ + k) - b‖
  have hη_nonneg : ∀ k, 0 ≤ η k := fun k ↦ by dsimp [η]; positivity
  have hη_lim : Tendsto η atTop (𝓝 0) := by
    simpa [η] using (hL_norm0.mul_const M).add hb_norm0
  let B : ℕ → ℝ := fun s ↦ C * ∑ k ∈ Finset.range s, q ^ (s - 1 - k) * η k
  have hB_lim : Tendsto B atTop (𝓝 0) := by
    simpa [B] using (tendsto_geom_conv_zero hq0.le hq1 hη_nonneg hη_lim).const_mul C
  have hBound : ∀ s : ℕ, ∀ a ∈ A, dist (genSol F (τ + s) τ a) (f^[s] a) ≤ B s := fun s a ha ↦ by
    rw [dist_eq_norm, hDiffEq s a]
    refine (norm_sum_le _ _).trans ?_
    dsimp [B]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hpert : ‖(Lseq (τ + k) - L) (genSol F (τ + k) τ a) + (bSeq (τ + k) - b)‖ ≤ η k :=
      (norm_add_le _ _).trans (add_le_add ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_left (hOrbitBound k a ha) (norm_nonneg _))) le_rfl)
    calc ‖(L ^ (s - 1 - k)) ((Lseq (τ + k) - L) (genSol F (τ + k) τ a) + (bSeq (τ + k) - b))‖
        ≤ ‖L ^ (s - 1 - k)‖ *
            ‖(Lseq (τ + k) - L) (genSol F (τ + k) τ a) + (bSeq (τ + k) - b)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (C * q ^ (s - 1 - k)) * η k :=
          mul_le_mul (hLpow _) hpert (norm_nonneg _) (by positivity)
      _ = C * (q ^ (s - 1 - k) * η k) := by ring
  have hEdist := tendsto_biSup_edist_of_eventually_le hB_lim (Filter.Eventually.of_forall hBound)
  exact ⟨hEdist, (tendsto_sSup_dist_of_tendsto_biSup_edist hEdist).congr fun s ↦ by
    dsimp only [F, f]; simp only [dist_eq_norm]⟩

/-- On a discrete interval `I` unbounded above, if `Lseq → L` and `bSeq → b` along `atTop` with
`gelfandRadius L < 1`, then trajectories of `t u ↦ Lseq t u + bSeq t` from `τ ∈ I` converge
uniformly to iterates of `u ↦ L u + b` on every bounded subset `A ⊆ X`. -/
theorem tendsto_asymptoticallyAutonomous_linear
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {I : Set ℤ}
    (hI : IsDiscreteInterval I) (htop : IsUnboundedAbove I)
    {Lseq : ℤ → X →L[ℝ] X} {L : X →L[ℝ] X} {bSeq : ℤ → X} {b : X}
    (hL : Tendsto Lseq atTop (𝓝 L)) (hb : Tendsto bSeq atTop (𝓝 b))
    (hg : gelfandRadius L < 1) {A : Set X} (hAbdd : IsBounded A) {τ : ℤ} (hτ : τ ∈ I) :
    Tendsto (fun s : ℕ ↦
      ⨆ a ∈ A, edist (genSol (fun t u ↦ Lseq t u + bSeq t) (τ + s) τ a)
        ((fun u ↦ L u + b)^[s] a)) atTop (𝓝 0) ∧
    Tendsto (fun s : ℕ ↦
      sSup ((fun a ↦ ‖genSol (fun t u ↦ Lseq t u + bSeq t) (τ + s) τ a -
        (fun u ↦ L u + b)^[s] a‖) '' A)) atTop (𝓝 0) :=
  tendsto_asymptoticallyAutonomous_linear_on hI htop
    (hL.mono_left inf_le_left) (hb.mono_left inf_le_left) hg hAbdd hτ

end Theorem413

/-! ### Theorem 4.14: Asymptotically autonomous semilinear difference equations -/

section Theorem414

private lemma tendsto_zpow_add_nat_zero {α : ℝ} (hα : α ∈ Set.Ioo 0 1) (τ₀ : ℤ) :
    Tendsto (fun k : ℕ ↦ α ^ (τ₀ + (k : ℤ))) atTop (𝓝 0) := by
  have hlim : Tendsto (fun k : ℕ ↦ (α ^ τ₀) * α ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hα.1.le hα.2).const_mul (α ^ τ₀)
  exact hlim.congr fun k ↦ by rw [zpow_add₀ hα.1.ne', zpow_natCast]

private lemma norm_pow_limit_op_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {I : Set ℤ} (hI : IsDiscreteInterval I) (htop : IsUnboundedAbove I)
    {Lseq : ℤ → X →L[ℝ] X} {L : X →L[ℝ] X} {K α : ℝ} (hα : α ∈ Set.Ioo 0 1)
    (hPhi : ∀ s ∈ I, ∀ t ∈ I, s ≤ t → ‖linTransition Lseq t s‖ ≤ K * α ^ (t - s).toNat)
    (hL_rate : ∃ K₁ : ℝ, 0 ≤ K₁ ∧ ∀ t ∈ I, ‖Lseq t - L‖ ≤ K₁ * α ^ t) (m : ℕ) :
    ‖L ^ m‖ ≤ K * α ^ m := by
  obtain ⟨τ₀, hτ₀⟩ := (isDiscreteInterval_iff.mp hI).1
  rcases hL_rate with ⟨K₁, hK₁, hK₁_le⟩
  have hLseq_lim : ∀ j : ℕ, Tendsto (fun k : ℕ ↦ Lseq (τ₀ + (k : ℤ) + (j : ℤ))) atTop (𝓝 L) :=
    fun j ↦ by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have h0 : Tendsto (fun k : ℕ ↦ K₁ * α ^ ((τ₀ + j) + (k : ℤ))) atTop (𝓝 0) := by
        simpa using (tendsto_zpow_add_nat_zero hα (τ₀ + j)).const_mul K₁
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
        (fun _ ↦ norm_nonneg _) fun k ↦ ?_
      have hmem : τ₀ + (k : ℤ) + (j : ℤ) ∈ I := by
        rw [show τ₀ + (k : ℤ) + (j : ℤ) = τ₀ + ((k + j : ℕ) : ℤ) by push_cast; ring]
        exact hI.add_nat_mem htop hτ₀ (k + j)
      rw [show (τ₀ + (j : ℤ)) + (k : ℤ) = τ₀ + (k : ℤ) + (j : ℤ) by ring]
      exact hK₁_le _ hmem
  have hTrans_lim : Tendsto (fun k : ℕ ↦ linTransition Lseq ((τ₀ + k) + m) (τ₀ + k))
      atTop (𝓝 (L ^ m)) := by
    induction m with
    | zero => simp [ContinuousLinearMap.one_def]
    | succ m ih =>
      have hcomp : Tendsto (fun k : ℕ ↦
          (Lseq (τ₀ + (k : ℤ) + (m : ℤ))).comp (linTransition Lseq ((τ₀ + k) + m) (τ₀ + k)))
          atTop (𝓝 (L.comp (L ^ m))) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        let A_k : ℕ → X →L[ℝ] X := fun k ↦ Lseq (τ₀ + (k : ℤ) + (m : ℤ))
        let B_k : ℕ → X →L[ℝ] X := fun k ↦ linTransition Lseq ((τ₀ + k) + m) (τ₀ + k)
        have hA0 := tendsto_iff_norm_sub_tendsto_zero.mp (hLseq_lim m)
        have hB0 := tendsto_iff_norm_sub_tendsto_zero.mp ih
        have hB_le : ∀ k : ℕ, ‖B_k k‖ ≤ max 0 (K * α ^ m) := fun k ↦ by
          have hkI := hI.add_nat_mem htop hτ₀ k
          have hkmI : (τ₀ + (k : ℤ)) + (m : ℤ) ∈ I := by
            rw [show (τ₀ + (k : ℤ)) + (m : ℤ) = τ₀ + ((k + m : ℕ) : ℤ) by push_cast; ring]
            exact hI.add_nat_mem htop hτ₀ (k + m)
          exact (hPhi _ hkI _ hkmI (by omega)).trans (by simp)
        have hUpper : Tendsto (fun k : ℕ ↦
            ‖A_k k - L‖ * max 0 (K * α ^ m) + ‖L‖ * ‖B_k k - L ^ m‖) atTop (𝓝 0) := by
          simpa only [zero_mul, mul_zero, add_zero] using
            (hA0.mul_const (max 0 (K * α ^ m))).add (hB0.const_mul ‖L‖)
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hUpper
          (fun _ ↦ norm_nonneg _) fun k ↦ ?_
        have hsplit : (A_k k).comp (B_k k) - L.comp (L ^ m) =
            (A_k k - L).comp (B_k k) + L.comp (B_k k - L ^ m) := by ext x; simp
        rw [hsplit]
        exact (norm_add_le _ _).trans (add_le_add
          ((ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_left (hB_le k) (norm_nonneg _)))
          (ContinuousLinearMap.opNorm_comp_le _ _))
      rw [pow_succ', ContinuousLinearMap.mul_def]
      exact hcomp.congr fun k ↦ by
        rw [show (τ₀ + (k : ℤ)) + ((m + 1 : ℕ) : ℤ) = ((τ₀ + k) + m) + 1 by push_cast; ring,
          linTransition_succ_of_le _ (by omega)]
  have hNorm_lim : Tendsto (fun k : ℕ ↦ ‖linTransition Lseq ((τ₀ + k) + m) (τ₀ + k)‖)
      atTop (𝓝 ‖L ^ m‖) := (continuous_norm.tendsto _).comp hTrans_lim
  refine le_of_tendsto hNorm_lim (Filter.Eventually.of_forall fun k ↦ ?_)
  have hkI := hI.add_nat_mem htop hτ₀ k
  have hkmI : (τ₀ + (k : ℤ)) + (m : ℤ) ∈ I := by
    rw [show (τ₀ + (k : ℤ)) + (m : ℤ) = τ₀ + ((k + m : ℕ) : ℤ) by push_cast; ring]
    exact hI.add_nat_mem htop hτ₀ (k + m)
  simpa using hPhi _ hkI _ hkmI (by omega)

private lemma norm_limit_nonlin_sub_le {X : Type*} [NormedAddCommGroup X]
    {I : Set ℤ} (hI : IsDiscreteInterval I) (htop : IsUnboundedAbove I) {U : Set X}
    {Nseq : ℤ → X → X} {N : X → X} {α Lip : ℝ} (hα : α ∈ Set.Ioo 0 1)
    (hNLip : ∀ t ∈ I, ∀ u ∈ U, ∀ v ∈ U, ‖Nseq t u - Nseq t v‖ ≤ Lip * ‖u - v‖)
    (hN_rate : ∀ r : ℝ, 0 < r → ∃ K₂ : ℝ, 1 ≤ K₂ ∧
      ∀ t ∈ I, ∀ u ∈ U ∩ Metric.ball 0 r, ‖Nseq t u - N u‖ ≤ K₂ * α ^ t)
    {u v : X} (hu : u ∈ U) (hv : v ∈ U) :
    ‖N u - N v‖ ≤ Lip * ‖u - v‖ := by
  obtain ⟨τ₀, hτ₀⟩ := (isDiscreteInterval_iff.mp hI).1
  let r : ℝ := max ‖u‖ ‖v‖ + 1
  obtain ⟨K₂, _, hK₂⟩ := hN_rate r (by positivity)
  have hu_ball : u ∈ U ∩ Metric.ball 0 r :=
    ⟨hu, Metric.mem_ball.mpr (by simp [r]; linarith [le_max_left ‖u‖ ‖v‖])⟩
  have hv_ball : v ∈ U ∩ Metric.ball 0 r :=
    ⟨hv, Metric.mem_ball.mpr (by simp [r]; linarith [le_max_right ‖u‖ ‖v‖])⟩
  have hLim : Tendsto (fun k : ℕ ↦ Lip * ‖u - v‖ + 2 * K₂ * α ^ (τ₀ + (k : ℤ)))
      atTop (𝓝 (Lip * ‖u - v‖)) := by
    simpa using tendsto_const_nhds.add ((tendsto_zpow_add_nat_zero hα τ₀).const_mul (2 * K₂))
  refine le_of_tendsto_of_tendsto' tendsto_const_nhds hLim fun k ↦ ?_
  have hkI := hI.add_nat_mem htop hτ₀ k
  have h1 := hK₂ _ hkI u hu_ball
  have h2 := hK₂ _ hkI v hv_ball
  have h3 := hNLip _ hkI u hu v hv
  have hsplit : N u - N v = (N u - Nseq (τ₀ + k) u) + (Nseq (τ₀ + k) u - Nseq (τ₀ + k) v) +
      (Nseq (τ₀ + k) v - N v) := by abel
  have htri : ‖N u - N v‖ ≤ ‖Nseq (τ₀ + k) u - N u‖ + ‖Nseq (τ₀ + k) u - Nseq (τ₀ + k) v‖ +
      ‖Nseq (τ₀ + k) v - N v‖ := by
    rw [hsplit, norm_sub_rev (Nseq (τ₀ + k) u) (N u)]
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  linarith

/-- Uniform bound on iterates of the limit semilinear map `f u = L u + N u` on `U` relative to any
basepoint `u₀ ∈ U`. -/
theorem norm_iterate_semilinear_le_of_basepoint
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {I : Set ℤ}
    (hI : IsDiscreteInterval I) (htop : IsUnboundedAbove I) {U : Set X}
    {Lseq : ℤ → X →L[ℝ] X} {Nseq : ℤ → X → X} {L : X →L[ℝ] X} {N : X → X} {f : X → X}
    (hf_maps : MapsTo f U U) (hf_eq : ∀ u ∈ U, f u = L u + N u)
    {K α Lip : ℝ} (hK : 1 ≤ K) (hα : α ∈ Set.Ioo 0 1) (hLip : Lip ∈ Set.Ioo 0 ((1 - α) / K))
    (hPhi : ∀ s ∈ I, ∀ t ∈ I, s ≤ t → ‖linTransition Lseq t s‖ ≤ K * α ^ (t - s).toNat)
    (hNLip : ∀ t ∈ I, ∀ u ∈ U, ∀ v ∈ U, ‖Nseq t u - Nseq t v‖ ≤ Lip * ‖u - v‖)
    (hL_rate : ∃ K₁ : ℝ, 0 ≤ K₁ ∧ ∀ t ∈ I, ‖Lseq t - L‖ ≤ K₁ * α ^ t)
    (hN_rate : ∀ r : ℝ, 0 < r → ∃ K₂ : ℝ, 1 ≤ K₂ ∧
      ∀ t ∈ I, ∀ u ∈ U ∩ Metric.ball 0 r, ‖Nseq t u - N u‖ ≤ K₂ * α ^ t)
    {u₀ a : X} (hu₀ : u₀ ∈ U) (ha : a ∈ U) (t : ℕ) :
    ‖f^[t] a‖ ≤ K * ‖a‖ + K / (1 - α - K * Lip) * (‖N u₀‖ + Lip * ‖u₀‖) := by
  have hLpow : ∀ m : ℕ, ‖L ^ m‖ ≤ K * α ^ m := norm_pow_limit_op_le hI htop hα hPhi hL_rate
  let B₀ : ℝ := ‖N u₀‖ + Lip * ‖u₀‖
  have hB₀_nonneg : 0 ≤ B₀ := by dsimp [B₀]; have := hLip.1; positivity
  have hN_bound : ∀ u ∈ U, ‖N u‖ ≤ B₀ + Lip * ‖u‖ := fun u hu ↦ by
    have hdiff := norm_limit_nonlin_sub_le hI htop hα hNLip hN_rate hu hu₀
    have htri1 : ‖N u‖ ≤ ‖N u₀‖ + ‖N u - N u₀‖ := by simpa using norm_add_le (N u₀) (N u - N u₀)
    have htri2 : Lip * ‖u - u₀‖ ≤ Lip * (‖u‖ + ‖u₀‖) :=
      mul_le_mul_of_nonneg_left (norm_sub_le u u₀) hLip.1.le
    dsimp [B₀]; linarith
  let q : ℝ := α + K * Lip
  have hK0 : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hKL_lt : K * Lip < 1 - α := by have := (lt_div_iff₀ hK0).mp hLip.2; linarith
  have hq0 : 0 < q := by dsimp [q]; have := hα.1; have := hLip.1; positivity
  have hq1 : q < 1 := by dsimp [q]; linarith
  have hsemi := norm_genSol_semilinear_le (I := Set.univ) (U := fun _ ↦ U) (F := fun _ ↦ f)
    isDiscreteInterval_univ (fun _ ↦ L) (fun _ ↦ N)
    (fun _ _ ↦ hf_maps) (fun _ _ u hu ↦ hf_eq u hu)
    (α := fun _ ↦ α) (a := fun _ ↦ Lip) (b := fun _ ↦ B₀) (fun _ ↦ hα.1.le) hK
    (fun s _ r _ hsr ↦ by
      rw [linTransition_const_of_le L hsr]
      simpa [Int.card_Ico, Int.toNat_of_nonneg (sub_nonneg.mpr hsr)] using hLpow (r - s).toNat)
    (fun _ ↦ hLip.1.le) (fun _ _ u hu ↦ hN_bound u hu)
    (τ := 0) (t := (0 : ℤ) + t) trivial trivial (by omega) ha
  rw [genSol_autonomous] at hsemi
  have hTerm1 : K * ‖a‖ *
      (∏ _r ∈ Finset.Ico (0 : ℤ) ((0 : ℤ) + (t : ℤ)), (α + K * Lip)) ≤ K * ‖a‖ := by
    rw [Finset.prod_const]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hq0.le hq1.le)
  have hTerm2 : K * (∑ s ∈ Finset.Ico (0 : ℤ) ((0 : ℤ) + (t : ℤ)),
      B₀ * ∏ _r ∈ Finset.Ico (s + 1) ((0 : ℤ) + (t : ℤ)), (α + K * Lip)) ≤
      K / (1 - α - K * Lip) * B₀ := by
    have hle := sum_Ico_prod_const_le_div hq0.le hq1 hB₀_nonneg 0 t
    exact (mul_le_mul_of_nonneg_left hle hK0.le).trans_eq (by dsimp [q]; ring)
  exact hsemi.trans (add_le_add hTerm1 hTerm2)

/-- Uniform bound on iterates of the limit semilinear map `f u = L u + N u` on `U` when `0 ∈ U`:
`‖f^[t] a‖ ≤ K * ‖a‖ + K / (1 - α - K * Lip) * ‖N 0‖`. -/
theorem norm_iterate_semilinear_le_zero
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {I : Set ℤ}
    (hI : IsDiscreteInterval I) (htop : IsUnboundedAbove I) {U : Set X}
    {Lseq : ℤ → X →L[ℝ] X} {Nseq : ℤ → X → X} {L : X →L[ℝ] X} {N : X → X} {f : X → X}
    (hf_maps : MapsTo f U U) (hf_eq : ∀ u ∈ U, f u = L u + N u)
    {K α Lip : ℝ} (hK : 1 ≤ K) (hα : α ∈ Set.Ioo 0 1) (hLip : Lip ∈ Set.Ioo 0 ((1 - α) / K))
    (hPhi : ∀ s ∈ I, ∀ t ∈ I, s ≤ t → ‖linTransition Lseq t s‖ ≤ K * α ^ (t - s).toNat)
    (hNLip : ∀ t ∈ I, ∀ u ∈ U, ∀ v ∈ U, ‖Nseq t u - Nseq t v‖ ≤ Lip * ‖u - v‖)
    (hL_rate : ∃ K₁ : ℝ, 0 ≤ K₁ ∧ ∀ t ∈ I, ‖Lseq t - L‖ ≤ K₁ * α ^ t)
    (hN_rate : ∀ r : ℝ, 0 < r → ∃ K₂ : ℝ, 1 ≤ K₂ ∧
      ∀ t ∈ I, ∀ u ∈ U ∩ Metric.ball 0 r, ‖Nseq t u - N u‖ ≤ K₂ * α ^ t)
    (h0U : (0 : X) ∈ U) {a : X} (ha : a ∈ U) (t : ℕ) :
    ‖f^[t] a‖ ≤ K * ‖a‖ + K / (1 - α - K * Lip) * ‖N 0‖ := by
  simpa using norm_iterate_semilinear_le_of_basepoint hI htop hf_maps hf_eq hK hα hLip hPhi
    hNLip hL_rate hN_rate h0U ha t

private lemma diff_pow_sum_eq (α q : ℝ) (n : ℕ) :
    (q - α) * ∑ k ∈ Finset.range n, α ^ k * q ^ (n - 1 - k) = q ^ n - α ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit : (∑ k ∈ Finset.range (n + 1), α ^ k * q ^ (n + 1 - 1 - k)) =
        q * (∑ k ∈ Finset.range n, α ^ k * q ^ (n - 1 - k)) + α ^ n := by
      rw [Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one,
        Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      rw [show n - k = (n - 1 - k) + 1 by omega, pow_succ']; ring
    rw [hsplit]; linear_combination q * ih

/-- Under exponential dichotomy of `Lseq`, small uniform Lipschitz bound `Lip < (1 - α) / K` on
`Nseq`, and exponential convergence `Lseq t → L` and `Nseq t → N` on bounded subsets of `U`, for
every bounded subset `A ⊆ U` there exists `C : ℤ → ℝ` (`∀ τ ∈ I, 0 ≤ C τ`) such that
`‖genSol F (τ + s) τ a - f^[s] a‖ ≤ C τ * (α + K * Lip) ^ s` for all `τ ∈ I`, `s : ℕ`, `a ∈ A`.
-/
theorem exists_exp_bound_asymptoticallyAutonomous_semilinear
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {I : Set ℤ}
    (hI : IsDiscreteInterval I) (htop : IsUnboundedAbove I) {U : Set X}
    {Lseq : ℤ → X →L[ℝ] X} {Nseq : ℤ → X → X} {F : ℤ → X → X}
    (hF_maps : ∀ t ∈ I, MapsTo (F t) U U)
    (hF_eq : ∀ t ∈ I, ∀ u ∈ U, F t u = Lseq t u + Nseq t u)
    {L : X →L[ℝ] X} {N : X → X} {f : X → X}
    (hf_maps : MapsTo f U U) (hf_eq : ∀ u ∈ U, f u = L u + N u)
    {K α Lip : ℝ} (hK : 1 ≤ K) (hα : α ∈ Set.Ioo 0 1) (hLip : Lip ∈ Set.Ioo 0 ((1 - α) / K))
    (hPhi : ∀ s ∈ I, ∀ t ∈ I, s ≤ t → ‖linTransition Lseq t s‖ ≤ K * α ^ (t - s).toNat)
    (hNLip : ∀ t ∈ I, ∀ u ∈ U, ∀ v ∈ U, ‖Nseq t u - Nseq t v‖ ≤ Lip * ‖u - v‖)
    (hL_rate : ∃ K₁ : ℝ, 0 ≤ K₁ ∧ ∀ t ∈ I, ‖Lseq t - L‖ ≤ K₁ * α ^ t)
    (hN_rate : ∀ r : ℝ, 0 < r → ∃ K₂ : ℝ, 1 ≤ K₂ ∧
      ∀ t ∈ I, ∀ u ∈ U ∩ Metric.ball 0 r, ‖Nseq t u - N u‖ ≤ K₂ * α ^ t)
    {A : Set X} (hAU : A ⊆ U) (hAbdd : IsBounded A) :
    ∃ C : ℤ → ℝ, (∀ τ ∈ I, 0 ≤ C τ) ∧
      ∀ τ ∈ I, ∀ s : ℕ, ∀ a ∈ A,
        ‖genSol F (τ + s) τ a - f^[s] a‖ ≤ C τ * (α + K * Lip) ^ s := by
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · exact ⟨fun _ ↦ 0, fun _ _ ↦ le_rfl, fun _ _ _ _ ha ↦ absurd ha (notMem_empty _)⟩
  let u₀ : X := hAne.some
  have hu₀U : u₀ ∈ U := hAU hAne.some_mem
  obtain ⟨R₀, hR₀⟩ := isBounded_iff_forall_norm_le.mp hAbdd
  let R_A : ℝ := max 0 R₀
  have hR_A_nonneg : 0 ≤ R_A := le_max_left 0 R₀
  have hK0 : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hKL_lt : K * Lip < 1 - α := by have := (lt_div_iff₀ hK0).mp hLip.2; linarith
  have h1q : 0 < 1 - α - K * Lip := by linarith
  let r : ℝ := K * R_A + K / (1 - α - K * Lip) * (‖N u₀‖ + Lip * ‖u₀‖) + 1
  have hr : 0 < r := by dsimp [r]; have := hLip.1; positivity
  rcases hL_rate with ⟨K₁, hK₁_nonneg, hK₁⟩
  obtain ⟨K₂, hK₂_one, hK₂⟩ := hN_rate r hr
  have hf_iter_mem : ∀ k : ℕ, ∀ a ∈ A, f^[k] a ∈ U ∩ Metric.ball 0 r := fun k a ha ↦ by
    have hU_mem : f^[k] a ∈ U := by
      induction k with
      | zero => exact hAU ha
      | succ k ih => rw [Function.iterate_succ_apply']; exact hf_maps ih
    have hnorm := norm_iterate_semilinear_le_of_basepoint hI htop hf_maps hf_eq hK hα hLip hPhi
      hNLip ⟨K₁, hK₁_nonneg, hK₁⟩ hN_rate hu₀U (hAU ha) k
    have ha_le : K * ‖a‖ ≤ K * R_A :=
      mul_le_mul_of_nonneg_left ((hR₀ a ha).trans (le_max_right 0 R₀)) hK0.le
    exact ⟨hU_mem, Metric.mem_ball.mpr (by dsimp [r]; rw [dist_zero_right]; linarith)⟩
  let C : ℤ → ℝ := fun τ ↦ ((K₁ * r + K₂) * α ^ τ) / Lip
  refine ⟨C, fun τ _ ↦ by dsimp [C]; have := hLip.1; have := zpow_pos hα.1 τ; positivity,
    fun τ hτ s a ha ↦ ?_⟩
  let Iτ : Set ℤ := {t ∈ I | τ ≤ t}
  have hIτ : IsDiscreteInterval Iτ := isDiscreteInterval_iff.mpr
    ⟨⟨τ, hτ, le_rfl⟩, ⟨fun t₁ ht₁ t₂ ht₂ t₃ ht₃ ↦
      ⟨hI.mem_of_le_of_le ht₁.1 ht₂.1 ht₃.1 ht₃.2, ht₁.2.trans ht₃.1⟩⟩⟩
  let v : ℤ → X := fun t ↦ f^[(t - τ).toNat] a
  let Udiff : ℤ → Set X := fun t ↦ {w : X | v t + w ∈ U}
  let Ndiff : ℤ → X → X := fun t w ↦
    (Lseq t - L) (v t) + (Nseq t (v t) - N (v t)) + (Nseq t (v t + w) - Nseq t (v t))
  let Fdiff : ℤ → X → X := fun t w ↦ Lseq t w + Ndiff t w
  have hv_succ : ∀ t : ℤ, τ ≤ t → v (t + 1) = f (v t) := fun t _ ↦ by
    dsimp [v]
    rw [show (t + 1 - τ).toNat = (t - τ).toNat + 1 by omega, Function.iterate_succ_apply']
  have hFdiff_val : ∀ t ∈ Iτ, ∀ w ∈ Udiff t,
      v (t + 1) + Fdiff t w = F t (v t + w) := fun t ht w hw ↦ by
    rw [hv_succ t ht.2, hf_eq (v t) (hf_iter_mem (t - τ).toNat a ha).1, hF_eq t ht.1 (v t + w) hw]
    dsimp [Fdiff, Ndiff]; rw [map_add, FunLike.coe_sub, Pi.sub_apply]; abel
  have hMapsDiff : ∀ t ∈ stepSet Iτ, MapsTo (Fdiff t) (Udiff t) (Udiff (t + 1)) :=
    fun t ht w hw ↦ by
      change v (t + 1) + Fdiff t w ∈ U
      rw [hFdiff_val t (mem_stepSet_iff.mp ht).1 w hw]
      exact hF_maps t (mem_stepSet_iff.mp ht).1.1 hw
  have hGenDiff : ∀ n : ℕ, genSol Fdiff (τ + n) τ 0 = genSol F (τ + n) τ a - f^[n] a := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hnIτ : τ + (n : ℤ) ∈ Iτ := ⟨hI.add_nat_mem htop hτ n, by omega⟩
      have hu_mem : genSol F (τ + n) τ a ∈ U :=
        genSol_mem (U := fun _ ↦ U) hI (fun r hr ↦ hF_maps r (mem_stepSet_iff.mp hr).1)
          hτ hnIτ.1 (by omega) (hAU ha)
      have hw_mem : genSol Fdiff (τ + n) τ 0 ∈ Udiff (τ + n) := by
        change v (τ + n) + genSol Fdiff (τ + n) τ 0 ∈ U
        rw [ih, show v (τ + n) = f^[n] a by dsimp [v]; simp, add_sub_cancel]; exact hu_mem
      have hval := hFdiff_val (τ + n) hnIτ _ hw_mem
      have hv1_eq : v (τ + n + 1) = f^[n + 1] a := by
        rw [hv_succ (τ + n) (by omega), Function.iterate_succ_apply']; dsimp [v]; simp
      have hsum_eq : v (τ + n) + genSol Fdiff (τ + n) τ 0 = genSol F (τ + n) τ a := by
        rw [ih]; dsimp [v]; simp
      rw [show τ + ((n + 1 : ℕ) : ℤ) = (τ + n) + 1 by push_cast; ring,
        genSol_succ_of_le Fdiff (by omega), genSol_succ_of_le F (by omega)]
      rw [hv1_eq, hsum_eq] at hval; exact eq_sub_of_add_eq' hval
  have hsemi := norm_genSol_semilinear_le (I := Iτ) (U := Udiff) (F := Fdiff) hIτ Lseq Ndiff
    hMapsDiff (fun _ _ _ _ ↦ rfl) (α := fun _ ↦ α) (a := fun _ ↦ Lip)
    (b := fun t ↦ (K₁ * r + K₂) * α ^ t) (fun _ ↦ hα.1.le) hK
    (fun s₁ hs₁ t₁ ht₁ hst ↦ by
      simpa [Int.card_Ico, Int.toNat_of_nonneg (sub_nonneg.mpr hst)] using
        hPhi s₁ hs₁.1 t₁ ht₁.1 hst)
    (fun _ ↦ hLip.1.le)
    (fun t ht w hw ↦ by
      have htIτ : t ∈ Iτ := (mem_stepSet_iff.mp ht).1
      have hv_in := hf_iter_mem (t - τ).toNat a ha
      have hv_norm : ‖v t‖ ≤ r := by
        have := Metric.mem_ball.mp hv_in.2; rw [dist_zero_right] at this; exact this.le
      have h1 : ‖(Lseq t - L) (v t)‖ ≤ (K₁ * r) * α ^ t := by
        calc ‖(Lseq t - L) (v t)‖
            ≤ ‖Lseq t - L‖ * ‖v t‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ (K₁ * α ^ t) * r := mul_le_mul (hK₁ t htIτ.1) hv_norm (norm_nonneg _)
                (mul_nonneg hK₁_nonneg (zpow_nonneg hα.1.le t))
          _ = (K₁ * r) * α ^ t := by ring
      have h2 : ‖Nseq t (v t) - N (v t)‖ ≤ K₂ * α ^ t := hK₂ t htIτ.1 (v t) hv_in
      have h3 : ‖Nseq t (v t + w) - Nseq t (v t)‖ ≤ Lip * ‖w‖ := by
        simpa using hNLip t htIτ.1 (v t + w) hw (v t) hv_in.1
      dsimp [Ndiff]
      have htri : ‖(Lseq t - L) (v t) + (Nseq t (v t) - N (v t)) +
          (Nseq t (v t + w) - Nseq t (v t))‖ ≤
          ‖(Lseq t - L) (v t)‖ + ‖Nseq t (v t) - N (v t)‖ +
            ‖Nseq t (v t + w) - Nseq t (v t)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      linarith)
    (τ := τ) (t := τ + s) ⟨hτ, le_rfl⟩ ⟨hI.add_nat_mem htop hτ s, by omega⟩ (by omega)
    (u := 0) (by change v τ + 0 ∈ U; simpa [v] using hAU ha)
  rw [hGenDiff s, norm_zero, mul_zero, zero_mul, zero_add] at hsemi
  let q : ℝ := α + K * Lip
  have hbij : (∑ s₁ ∈ Finset.Ico τ (τ + (s : ℤ)),
      ((K₁ * r + K₂) * α ^ s₁) * ∏ _x ∈ Finset.Ico (s₁ + 1) (τ + (s : ℤ)), (α + K * Lip)) =
      ((K₁ * r + K₂) * α ^ τ) * ∑ k ∈ Finset.range s, α ^ k * q ^ (s - 1 - k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun s₁ _ ↦ (s₁ - τ).toNat) ?_ ?_ ?_ ?_
    · intro s₁ hs₁; rw [Finset.mem_Ico] at hs₁; rw [Finset.mem_range]; omega
    · intro s₁ hs₁ s₂ hs₂ heq; rw [Finset.mem_Ico] at hs₁ hs₂; omega
    · intro k hk; rw [Finset.mem_range] at hk
      exact ⟨τ + k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro s₁ hs₁; rw [Finset.mem_Ico] at hs₁
      rw [Finset.prod_const, Int.card_Ico]
      have hcard : (τ + (s : ℤ) - (s₁ + 1)).toNat = s - 1 - (s₁ - τ).toNat := by omega
      have hs₁_eq : s₁ = τ + ((s₁ - τ).toNat : ℤ) := by omega
      rw [hcard]; nth_rw 1 [hs₁_eq]; rw [zpow_add₀ hα.1.ne', zpow_natCast]; dsimp [q]; ring
  have hConvLe : ∑ k ∈ Finset.range s, α ^ k * q ^ (s - 1 - k) ≤ q ^ s / (K * Lip) := by
    rw [le_div_iff₀ (mul_pos hK0 hLip.1)]
    have hdiff := diff_pow_sum_eq α q s
    rw [show q - α = K * Lip by dsimp [q]; ring] at hdiff
    linarith [pow_nonneg hα.1.le s]
  change ‖genSol F (τ + s) τ a - f^[s] a‖ ≤ C τ * q ^ s
  rw [hbij] at hsemi
  refine hsemi.trans ?_
  have hCoeffNonneg : 0 ≤ K * ((K₁ * r + K₂) * α ^ τ) := by
    have := zpow_pos hα.1 τ; positivity
  calc K * (((K₁ * r + K₂) * α ^ τ) * ∑ k ∈ Finset.range s, α ^ k * q ^ (s - 1 - k))
      = (K * ((K₁ * r + K₂) * α ^ τ)) * ∑ k ∈ Finset.range s, α ^ k * q ^ (s - 1 - k) := by ring
    _ ≤ (K * ((K₁ * r + K₂) * α ^ τ)) * (q ^ s / (K * Lip)) :=
        mul_le_mul_of_nonneg_left hConvLe hCoeffNonneg
    _ = C τ * q ^ s := by dsimp [C]; field_simp [hK0.ne', hLip.1.ne']

/-- Under exponential dichotomy of `Lseq`, small uniform Lipschitz bound `Lip < (1 - α) / K` on
`Nseq`, and exponential convergence `Lseq t → L` and `Nseq t → N` on bounded subsets of `U`, the
trajectories of `F t u = Lseq t u + Nseq t u` converge uniformly on every bounded subset `A ⊆ U`
to the iterates of `f u = L u + N u`. -/
theorem tendsto_asymptoticallyAutonomous_semilinear
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {I : Set ℤ}
    (hI : IsDiscreteInterval I) (htop : IsUnboundedAbove I) {U : Set X}
    {Lseq : ℤ → X →L[ℝ] X} {Nseq : ℤ → X → X} {F : ℤ → X → X}
    (hF_maps : ∀ t ∈ I, MapsTo (F t) U U)
    (hF_eq : ∀ t ∈ I, ∀ u ∈ U, F t u = Lseq t u + Nseq t u)
    {L : X →L[ℝ] X} {N : X → X} {f : X → X}
    (hf_maps : MapsTo f U U) (hf_eq : ∀ u ∈ U, f u = L u + N u)
    {K α Lip : ℝ} (hK : 1 ≤ K) (hα : α ∈ Set.Ioo 0 1) (hLip : Lip ∈ Set.Ioo 0 ((1 - α) / K))
    (hPhi : ∀ s ∈ I, ∀ t ∈ I, s ≤ t → ‖linTransition Lseq t s‖ ≤ K * α ^ (t - s).toNat)
    (hNLip : ∀ t ∈ I, ∀ u ∈ U, ∀ v ∈ U, ‖Nseq t u - Nseq t v‖ ≤ Lip * ‖u - v‖)
    (hL_rate : ∃ K₁ : ℝ, 0 ≤ K₁ ∧ ∀ t ∈ I, ‖Lseq t - L‖ ≤ K₁ * α ^ t)
    (hN_rate : ∀ r : ℝ, 0 < r → ∃ K₂ : ℝ, 1 ≤ K₂ ∧
      ∀ t ∈ I, ∀ u ∈ U ∩ Metric.ball 0 r, ‖Nseq t u - N u‖ ≤ K₂ * α ^ t)
    {A : Set X} (hAU : A ⊆ U) (hAbdd : IsBounded A) {τ : ℤ} (hτ : τ ∈ I) :
    Tendsto (fun s : ℕ ↦ ⨆ a ∈ A, edist (genSol F (τ + s) τ a) (f^[s] a)) atTop (𝓝 0) ∧
    Tendsto (fun s : ℕ ↦ sSup ((fun a ↦ ‖genSol F (τ + s) τ a - f^[s] a‖) '' A)) atTop (𝓝 0) := by
  obtain ⟨C, _, hBound⟩ := exists_exp_bound_asymptoticallyAutonomous_semilinear hI htop hF_maps
    hF_eq hf_maps hf_eq hK hα hLip hPhi hNLip hL_rate hN_rate hAU hAbdd
  have hK0 : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hKL_lt : K * Lip < 1 - α := by have := (lt_div_iff₀ hK0).mp hLip.2; linarith
  have hq0 : 0 ≤ α + K * Lip := by have := hα.1; have := hLip.1; positivity
  have hq1 : α + K * Lip < 1 := by linarith
  have hB_lim : Tendsto (fun s : ℕ ↦ C τ * (α + K * Lip) ^ s) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul (C τ)
  have hEdist := tendsto_biSup_edist_of_eventually_le (F := F) (f := f) (A := A) (τ := τ) hB_lim
    (Filter.Eventually.of_forall fun s a ha ↦ by
      rw [dist_eq_norm]; exact hBound τ hτ s a ha)
  exact ⟨hEdist, (tendsto_sSup_dist_of_tendsto_biSup_edist hEdist).congr fun s ↦ by
    simp only [dist_eq_norm]⟩

end Theorem414

end Papers.arxiv_2205_05556

end
