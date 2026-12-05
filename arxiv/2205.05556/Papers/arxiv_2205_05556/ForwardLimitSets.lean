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

public import Papers.arxiv_2205_05556.ForwardFibreLimitSets

/-!
# Forward Limit Sets and Asymptotic Invariance (Section 4.1, Part II)

Formalization of the second half of Section 4.1 of `arXiv:2205.05556v1`, re-exporting
`Papers.arxiv_2205_05556.ForwardFibreLimitSets` under standard Lean axioms.

## Main declarations

* **Sequential Characterization & Periodic Equations**: `mem_forwardOmegaPlus_imp_seq`,
  `exRem47NoGrowth_counterexample`, `exRem47Converse_valid`, `exRem47Converse_counterexample`,
  `forwardFibreLimitSet_periodic`, `forwardFibreLimitSet_eq_forwardOmegaMinus_of_periodic`,
  `forwardOmegaMinus_eq_forwardOmegaPlus_of_periodic`.
* **Asymptotic Positive & Negative Invariance**: `isAsymptoticallyPosInvariant_target_of_tendsto`,
  `isAsymptoticallyPosInvariant_forwardOmegaPlus`,
  `isAsymptoticallyPosInvariant_forwardOmegaPlus_self`, `exThm49_valid`, `exThm49_counterexample`,
  `isAsymptoticallyNegInvariant_forwardOmegaPlus`.

## Source correspondence

* `ForwardPullbackDynamics.tex` (Section 4.1, L619–738):
  Remark 4.7 (, L619–624), Remark 4.8 (L625–627), Theorem 4.9 (,
  , L637–647), and Theorem 4.10 (, , L680–697).

## Formalization Notes

* **Remark 4.7 (, L619–624)**: Without $s_n \to \infty$, taking $s_n = 0$ converges
  outside $\omega_{\mathcal{A}}^+$ (`exRem47NoGrowth_counterexample`), and even with
  $s_n \to \infty$ the converse fails when $\tau_n \to \infty$ simultaneously
  (`exRem47Converse_valid`, `exRem47Converse_counterexample`); `mem_forwardOmegaPlus_imp_seq`
  proves the forward implication with $s_n \to \infty$.
* **Theorem 4.9 (, L637–647)**: Uniform self-attraction of $K$ yields asymptotic
  positive invariance of $K$ (`isAsymptoticallyPosInvariant_target_of_tendsto`) rather than of
  $\omega_{\mathcal{A}}^+$ (`exThm49_valid`, `exThm49_counterexample`);
  `isAsymptoticallyPosInvariant_forwardOmegaPlus` proves asymptotic positive invariance of
  $\omega_{\mathcal{A}}^+$ when $\varphi(\tau_n + s_n; \tau_n, K)$ is uniformly attracted to
  $\omega_{\mathcal{A}}^+$.
-/

public section

namespace Papers.arxiv_2205_05556

open Set Filter Topology Bornology
open scoped NNReal ENNReal

/-! ### Remark 4.7, Counterexamples, and Remark 4.8 (Periodic Equations) -/

section Remarks47And48

/-- Under positive invariance of $\mathcal{A}$ on a discrete interval $I$ unbounded above, every
$v \in \omega_{\mathcal{A}}^+$ is approached by $\varphi(\tau_n + s_n; \tau_n, a_n)$ with
$s_n \to \infty$, $\tau_n \to \infty$, and $(\tau_n, a_n) \in \mathcal{A}$. -/
theorem mem_forwardOmegaPlus_imp_seq {X : Type*} [PseudoMetricSpace X]
    {I : Set ℤ} {F : ℤ → X → X} {𝒜 : Set (ℤ × X)} (hI : IsDiscreteInterval I)
    (htop : IsUnboundedAbove I) (hpos : IsPosInvariant I F 𝒜) {v : X}
    (hv : v ∈ forwardOmegaPlus I F 𝒜) :
    ∃ (s : ℕ → ℕ) (τ : ℕ → ℤ) (a : ℕ → X),
      Tendsto s atTop atTop ∧ Tendsto τ atTop atTop ∧ (∀ n, (τ n, a n) ∈ 𝒜) ∧
        Tendsto (fun n ↦ genSol F (τ n + s n) (τ n) (a n)) atTop (𝓝 v) := by
  rw [forwardOmegaPlus_def] at hv
  have hstep : ∀ n : ℕ, ∃ s : ℕ, ∃ τ ∈ I, ∃ a ∈ nonautFibre 𝒜 τ,
      n ≤ s ∧ (n : ℤ) ≤ τ ∧ dist (genSol F (τ + s) τ a) v < 1 / ((n : ℝ) + 1) := fun n ↦ by
    have hr : (0 : ℝ) < 1 / (2 * ((n : ℝ) + 1)) := by positivity
    obtain ⟨w, hw, hwd⟩ := Metric.mem_closure_iff.mp hv (1 / (2 * ((n : ℝ) + 1))) hr
    rw [mem_iUnion₂] at hw
    rcases hw with ⟨τ₀, hτ₀, hw₀⟩
    obtain ⟨τ, hτ, hτ_ge⟩ := (isUnboundedAbove_iff.mp htop) (max τ₀ (n : ℤ))
    have hwτ : w ∈ forwardFibreLimitSet F 𝒜 τ :=
      hpos.forwardFibreLimitSet_mono_time hI hτ₀ hτ (le_trans (le_max_left _ _) hτ_ge) hw₀
    obtain ⟨sSeq, aSeq, hsLim, haSeq, hlim⟩ := mem_forwardFibreLimitSet_iff_seq.mp hwτ
    obtain ⟨N₁, hN₁⟩ := tendsto_atTop_atTop.mp hsLim n
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hlim (1 / (2 * ((n : ℝ) + 1))) hr
    refine ⟨sSeq (max N₁ N₂), τ, hτ, aSeq (max N₁ N₂), haSeq _,
      hN₁ _ (le_max_left _ _), le_trans (le_max_right _ _) hτ_ge, ?_⟩
    have h1 := hN₂ (max N₁ N₂) (le_max_right _ _)
    have h2 : dist w v < 1 / (2 * ((n : ℝ) + 1)) := by simpa [dist_comm] using hwd
    have hsum : 1 / (2 * ((n : ℝ) + 1)) + 1 / (2 * ((n : ℝ) + 1)) = 1 / ((n : ℝ) + 1) := by
      field_simp; ring
    linarith [dist_triangle (genSol F (τ + sSeq (max N₁ N₂)) τ (aSeq (max N₁ N₂))) w v, hsum]
  choose s τ _ a ha hs_ge hτ_ge hdist using hstep
  refine ⟨s, τ, a, tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun n hn ↦ hn.trans (hs_ge n)⟩,
    tendsto_atTop_atTop.mpr fun M ↦ ⟨M.toNat, fun n hn ↦ by have := hτ_ge n; omega⟩,
    fun n ↦ mem_nonautFibre_iff.mp (ha n),
    tendsto_iff_dist_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        tendsto_one_div_add_atTop_nhds_zero_nat (fun _ ↦ dist_nonneg) fun n ↦ (hdist n).le)⟩

/-- Without requiring $s_n \to \infty$, for `exNonInvRhs (1 / 2)` on
$\mathcal{A} = \mathbb{N}_0 \times [-2, 2]$ the sequence $\tau_n = n$, $s_n = 0$, $a_n = 2$
converges to $2 \notin \omega_{\mathcal{A}}^+$. -/
theorem exRem47NoGrowth_counterexample :
    let F := exNonInvRhs (1 / 2)
    let 𝒜 : Set (ℤ × ℝ) := natZeroInterval ×ˢ Set.Icc (-2) 2
    let τ : ℕ → ℤ := fun n ↦ n
    let s : ℕ → ℕ := fun _ ↦ 0
    let a : ℕ → ℝ := fun _ ↦ 2
    Tendsto τ atTop atTop ∧ (∀ n, (τ n, a n) ∈ 𝒜) ∧
      Tendsto (fun n ↦ genSol F (τ n + s n) (τ n) (a n)) atTop (𝓝 2) ∧
      (2 : ℝ) ∉ forwardOmegaPlus natZeroInterval F 𝒜 := by
  dsimp
  have h𝒜 : (natZeroInterval ×ˢ Set.Icc (-2 : ℝ) 2) =
      natZeroInterval ×ˢ Set.Icc (-(1 / (1 / 2 : ℝ))) (1 / (1 / 2 : ℝ)) := by norm_num
  refine ⟨tendsto_natCast_atTop_atTop, fun n ↦ ⟨by simp, by norm_num⟩, by simp, ?_⟩
  rw [h𝒜, exNonInvRhs_forwardOmegaPlus ⟨by norm_num, le_rfl⟩]; norm_num

/-- Nonautonomous map $F_t(x) = \max(0, x - \frac{1}{3(t_+ + 1)})$ with harmonic step decay on
$\mathbb{R}$. -/
noncomputable def exRem47ConverseRhs (t : ℤ) (x : ℝ) : ℝ :=
  max 0 (x - 1 / (3 * (t.toNat + 1 : ℝ)))

lemma exRem47ConverseRhs_def :
    exRem47ConverseRhs = fun t x ↦ max 0 (x - 1 / (3 * (t.toNat + 1 : ℝ))) := by rfl

@[simp]
lemma exRem47ConverseRhs_apply (t : ℤ) (x : ℝ) :
    exRem47ConverseRhs t x = max 0 (x - 1 / (3 * (t.toNat + 1 : ℝ))) := by rfl

/-- Elementary harmonic-block lower bound for $\sum_{k=0}^{(2^m - 1) N - 1} \frac{1}{N + k}$. -/
private lemma harmonic_block_sum_ge (N : ℕ) (hN : 1 ≤ N) (m : ℕ) :
    (m : ℝ) / 2 ≤ ∑ k ∈ Finset.range ((2 ^ m - 1) * N), (1 : ℝ) / (N + k) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsub : (2 ^ m - 1) * N ≤ (2 ^ (m + 1) - 1) * N :=
      Nat.mul_le_mul_right N
        (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by norm_num) (by omega)) 1)
    rw [← Finset.sum_range_add_sum_Ico _ hsub]
    have hIco : (1 : ℝ) / 2 ≤
        ∑ k ∈ Finset.Ico ((2 ^ m - 1) * N) ((2 ^ (m + 1) - 1) * N), (1 : ℝ) / (N + k) := by
      have hterm : ∀ k ∈ Finset.Ico ((2 ^ m - 1) * N) ((2 ^ (m + 1) - 1) * N),
          (1 : ℝ) / (2 ^ (m + 1) * N : ℝ) ≤ (1 : ℝ) / (N + k) := fun k hk ↦ by
        rw [Finset.mem_Ico] at hk
        refine one_div_le_one_div_of_le (by positivity) ?_
        have h1 : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow _ _ (by norm_num)
        have hk' : N + k < 2 ^ (m + 1) * N := calc
          N + k < N + (2 ^ (m + 1) - 1) * N := Nat.add_lt_add_left hk.2 N
          _ = 2 ^ (m + 1) * N := by
            rw [Nat.mul_sub_right_distrib, Nat.one_mul,
              Nat.add_sub_cancel' (Nat.le_mul_of_pos_left N h1)]
        exact_mod_cast hk'.le
      have hcard : (Finset.Ico ((2 ^ m - 1) * N) ((2 ^ (m + 1) - 1) * N)).card = 2 ^ m * N := by
        rw [Nat.card_Ico]
        have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by norm_num)
        have h2 : 1 ≤ 2 ^ (m + 1) := Nat.one_le_pow _ _ (by norm_num)
        zify [h1, h2, hsub]; ring
      have hsum := Finset.card_nsmul_le_sum _ _ _ hterm
      rw [hcard, nsmul_eq_mul] at hsum
      have hNpos : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hhalf : (2 ^ m * N : ℝ) * ((1 : ℝ) / (2 ^ (m + 1) * N : ℝ)) = 1 / 2 := by
        rw [pow_succ']; field_simp [hNpos]
      push_cast at hsum; linarith
    push_cast; linarith

private lemma exRem47Converse_genSol_nonneg (τ : ℤ) (s : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    genSol exRem47ConverseRhs (τ + s) τ x ∈ Set.Icc (0 : ℝ) 1 := by
  induction s with
  | zero => simpa using hx
  | succ s ih =>
    rw [show τ + ((s + 1 : ℕ) : ℤ) = (τ + s) + 1 by push_cast; ring,
      genSol_succ_of_le _ (by omega), exRem47ConverseRhs_apply]
    have hpos : (0 : ℝ) < 1 / (3 * ((τ + s).toNat + 1 : ℝ)) := by positivity
    exact ⟨le_max_left _ _, max_le zero_le_one (by linarith [ih.2])⟩

private lemma exRem47Converse_eventually_zero {τ : ℤ} (hτ : 0 ≤ τ) :
    ∃ S : ℕ, ∀ s ≥ S, ∀ x ∈ Set.Icc (0 : ℝ) 1, genSol exRem47ConverseRhs (τ + s) τ x = 0 := by
  let S := 63 * (τ.toNat + 1)
  have hS : (3 : ℝ) ≤ ∑ k ∈ Finset.range S, (1 : ℝ) / ((τ.toNat + 1 : ℕ) + k) := by
    have := harmonic_block_sum_ge (τ.toNat + 1) (by omega) 6
    push_cast at this ⊢; linarith
  have hExact : ∀ s : ℕ, ∀ x ∈ Set.Icc (0 : ℝ) 1,
      genSol exRem47ConverseRhs (τ + s) τ x = 0 ∨ genSol exRem47ConverseRhs (τ + s) τ x =
        x - (1 / 3 : ℝ) * ∑ k ∈ Finset.range s, (1 : ℝ) / ((τ.toNat + 1 : ℕ) + k) := by
    intro s x hx
    induction s with
    | zero => right; simp
    | succ s ih =>
      rw [show τ + ((s + 1 : ℕ) : ℤ) = (τ + s) + 1 by push_cast; ring,
        genSol_succ_of_le _ (by omega), exRem47ConverseRhs_apply]
      have htoNat : ((τ + (s : ℤ)).toNat + 1 : ℝ) = ((τ.toNat + 1 : ℕ) : ℝ) + s := by
        exact_mod_cast (by omega : (τ + (s : ℤ)).toNat + 1 = τ.toNat + 1 + s)
      rcases ih with h0 | hval
      · left; rw [h0]; simp only [zero_sub, max_eq_left_iff, neg_nonpos]; positivity
      · rw [hval]
        rcases le_or_gt (x - (1 / 3 : ℝ) *
            ∑ k ∈ Finset.range s, (1 : ℝ) / ((τ.toNat + 1 : ℕ) + k) -
            1 / (3 * ((τ + s).toNat + 1 : ℝ))) 0 with hle | hgt
        · exact Or.inl (max_eq_left hle)
        · have hstep : 1 / (3 * ((τ + (s : ℤ)).toNat + 1 : ℝ)) =
              (1 / 3 : ℝ) * (1 / (((τ.toNat + 1 : ℕ) : ℝ) + s)) := by rw [htoNat]; field_simp
          exact Or.inr (by rw [max_eq_right hgt.le, Finset.sum_range_succ, hstep]; ring)
  have hS_zero : ∀ x ∈ Set.Icc (0 : ℝ) 1, genSol exRem47ConverseRhs (τ + S) τ x = 0 :=
    fun x hx ↦ (hExact S x hx).elim id fun hval ↦ by
      have hnonneg := (exRem47Converse_genSol_nonneg τ S hx).1
      rw [hval] at hnonneg; linarith [hx.2]
  refine ⟨S, fun s hs x hx ↦ ?_⟩
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, s = S + d := ⟨s - S, by omega⟩
  induction d with
  | zero => exact hS_zero x hx
  | succ d ih =>
    rw [show τ + ((S + (d + 1) : ℕ) : ℤ) = (τ + ((S + d : ℕ) : ℤ)) + 1 by push_cast; ring,
      genSol_succ_of_le _ (by omega), ih (by omega), exRem47ConverseRhs_apply]
    simp only [zero_sub, max_eq_left_iff, neg_nonpos]; positivity

/-- On $U = [0, 1]$ and $\mathcal{A} = \mathbb{N}_0 \times U$, `exRem47ConverseRhs` satisfies
continuity, self-mapping, fibre nonemptiness, boundedness, positive invariance, and forward
asymptotic compactness with $\{0\}$, with $\omega_{\mathcal{A}}^+ = \{0\}$. -/
theorem exRem47Converse_valid :
    let U : Set ℝ := Set.Icc (0 : ℝ) 1
    let 𝒜 : Set (ℤ × ℝ) := natZeroInterval ×ˢ U
    IsDiscreteInterval natZeroInterval ∧ IsUnboundedAbove natZeroInterval ∧ IsClosed U ∧
      (∀ t ∈ natZeroInterval, ContinuousOn (exRem47ConverseRhs t) U ∧
        MapsTo (exRem47ConverseRhs t) U U) ∧
      IsFibreNonempty natZeroInterval 𝒜 ∧ IsBoundedNonaut natZeroInterval 𝒜 ∧
      IsPosInvariant natZeroInterval exRem47ConverseRhs 𝒜 ∧
      IsForwardAsymptoticallyCompactWith natZeroInterval U exRem47ConverseRhs 𝒜 {0} ∧
      forwardOmegaPlus natZeroInterval exRem47ConverseRhs 𝒜 = {0} := by
  intro U 𝒜
  have hMaps : ∀ t ∈ natZeroInterval, MapsTo (exRem47ConverseRhs t) U U := fun t _ x hx ↦ by
    rw [exRem47ConverseRhs_apply]
    have hpos : (0 : ℝ) < 1 / (3 * (t.toNat + 1 : ℝ)) := by positivity
    exact ⟨le_max_left _ _, max_le zero_le_one (by linarith [hx.2])⟩
  have hCont : ∀ t ∈ natZeroInterval, ContinuousOn (exRem47ConverseRhs t) U := fun t _ ↦ by
    rw [show exRem47ConverseRhs t = fun x ↦ max 0 (x - 1 / (3 * (t.toNat + 1 : ℝ))) from
      by ext; rfl]
    exact (continuous_const.max (continuous_id.sub continuous_const)).continuousOn
  have hPos : IsPosInvariant natZeroInterval exRem47ConverseRhs 𝒜 := by
    rw [isPosInvariant_iff]; rintro t ht _ ⟨x, hx, rfl⟩
    rw [mem_stepSet_iff] at ht; rw [nonautFibre_prod ht.1] at hx; rw [nonautFibre_prod ht.2]
    exact hMaps t ht.1 hx
  have hAttr0 : ∀ τ ∈ natZeroInterval,
      ForwardAttractsFrom exRem47ConverseRhs τ (nonautFibre 𝒜 τ) {0} := fun τ hτ ↦ by
    rw [forwardAttractsFrom_iff]
    obtain ⟨S, hS⟩ := exRem47Converse_eventually_zero (mem_natZeroInterval_iff.mp hτ)
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨S, fun s hs ↦ ?_⟩)
    have himg : genSol exRem47ConverseRhs (τ + s) τ '' nonautFibre 𝒜 τ ⊆ {0} := by
      rintro _ ⟨x, hx, rfl⟩; rw [nonautFibre_prod hτ] at hx; exact hS s hs x hx
    exact (Metric.hausdorffESemidist_eq_zero_iff_subset_closure.mpr
      (himg.trans subset_closure)).symm
  have hK : IsForwardAsymptoticallyCompactWith natZeroInterval U exRem47ConverseRhs 𝒜 {0} :=
    isForwardAsymptoticallyCompactWith_iff.mpr ⟨by norm_num [U], isCompact_singleton, hAttr0⟩
  have hBdd : IsBoundedNonaut natZeroInterval 𝒜 :=
    isBoundedNonaut_iff.mpr ⟨(2 : ℝ), (0 : ℝ), by norm_num, fun t ht x hx ↦ by
      rw [nonautFibre_prod ht] at hx
      simp only [U, mem_Icc, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt] at hx ⊢
      constructor <;> linarith⟩
  have h𝒜_ne : IsFibreNonempty natZeroInterval 𝒜 :=
    isFibreNonempty_iff.mpr fun t ht ↦ ⟨(0 : ℝ), by rw [nonautFibre_prod ht]; norm_num [U]⟩
  have hOmSub := forwardOmegaPlus_subset hK
  obtain ⟨v, hv⟩ := forwardOmegaPlus_nonempty isDiscreteInterval_natZeroInterval h𝒜_ne hK
  refine ⟨isDiscreteInterval_natZeroInterval, isUnboundedAbove_natZeroInterval, isClosed_Icc,
    fun t ht ↦ ⟨hCont t ht, hMaps t ht⟩, h𝒜_ne, hBdd, hPos, hK,
    Subset.antisymm hOmSub (singleton_subset_iff.mpr (by
      have := mem_singleton_iff.mp (hOmSub hv); simpa [this] using hv))⟩

/-- For `exRem47ConverseRhs` on $\mathcal{A} = \mathbb{N}_0 \times [0, 1]$, the diagonal sequence
$\tau_n = n$, $s_n = n$, $a_n = 1$ has a limit point $\ge 2/3$ outside
$\omega_{\mathcal{A}}^+ = \{0\}$. -/
theorem exRem47Converse_counterexample :
    let 𝒜 : Set (ℤ × ℝ) := natZeroInterval ×ˢ Set.Icc 0 1
    let τ : ℕ → ℤ := fun n ↦ n
    let s : ℕ → ℕ := fun n ↦ n
    let a : ℕ → ℝ := fun _ ↦ 1
    Tendsto τ atTop atTop ∧ Tendsto s atTop atTop ∧ (∀ n, (τ n, a n) ∈ 𝒜) ∧
      (∀ n, (2 : ℝ) / 3 ≤ genSol exRem47ConverseRhs (τ n + s n) (τ n) (a n)) ∧
      ∃ v ∉ forwardOmegaPlus natZeroInterval exRem47ConverseRhs 𝒜,
        ∃ φ : ℕ → ℕ, StrictMono φ ∧
          Tendsto (fun j ↦ genSol exRem47ConverseRhs (τ (φ j) + s (φ j)) (τ (φ j)) (a (φ j)))
            atTop (𝓝 v) := by
  dsimp
  have hlower : ∀ n k : ℕ, k ≤ n →
      1 - (k : ℝ) / (3 * ((n : ℝ) + 1)) ≤
        genSol exRem47ConverseRhs ((n : ℤ) + k) (n : ℤ) 1 := by
    intro n k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show (n : ℤ) + ((k + 1 : ℕ) : ℤ) = ((n : ℤ) + k) + 1 by push_cast; ring,
        genSol_succ_of_le _ (by omega), exRem47ConverseRhs_apply]
      have htoReal : (((n : ℤ) + (k : ℤ)).toNat + 1 : ℝ) = (n : ℝ) + k + 1 := by
        exact_mod_cast (by omega : ((n : ℤ) + (k : ℤ)).toNat + 1 = n + k + 1)
      have hle_step :
          1 / (3 * (((n : ℤ) + (k : ℤ)).toNat + 1 : ℝ)) ≤ 1 / (3 * ((n : ℝ) + 1)) := by
        rw [htoReal]; exact one_div_le_one_div_of_le (by positivity) (by linarith)
      have hadd : (k : ℝ) / (3 * ((n : ℝ) + 1)) + 1 / (3 * ((n : ℝ) + 1)) =
          ((k + 1 : ℕ) : ℝ) / (3 * ((n : ℝ) + 1)) := by push_cast; ring
      have ih' := ih (Nat.le_of_succ_le hk)
      exact le_trans (by linarith) (le_max_right _ _)
  have hge23 : ∀ n : ℕ,
      (2 : ℝ) / 3 ≤ genSol exRem47ConverseRhs ((n : ℤ) + n) (n : ℤ) 1 := fun n ↦ by
    have h2 : (n : ℝ) / (3 * ((n : ℝ) + 1)) ≤ 1 / 3 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith [hlower n n le_rfl]
  have hinIcc : ∀ n : ℕ,
      genSol exRem47ConverseRhs ((n : ℤ) + n) (n : ℤ) 1 ∈ Set.Icc ((2 : ℝ) / 3) 1 :=
    fun n ↦ ⟨hge23 n, (exRem47Converse_genSol_nonneg (n : ℤ) n ⟨zero_le_one, le_rfl⟩).2⟩
  obtain ⟨v, hvIcc, φ, hφMono, hφLim⟩ := isCompact_Icc.tendsto_subseq hinIcc
  refine ⟨tendsto_natCast_atTop_atTop, tendsto_id, fun n ↦ ⟨by simp, by norm_num⟩, hge23,
    v, fun hv ↦ ?_, φ, hφMono, hφLim⟩
  rw [exRem47Converse_valid.2.2.2.2.2.2.2.2, mem_singleton_iff] at hv
  linarith [hvIcc.1]

/-- For a $\theta$-periodic system and $\theta$-periodic set $\mathcal{A}$ on $\mathbb{Z}$,
$\Omega_{\mathcal{A}}(\tau + \theta) = \Omega_{\mathcal{A}}(\tau)$. -/
theorem forwardFibreLimitSet_periodic {X : Type*} [TopologicalSpace X] {θ : ℕ}
    {U_var : ℤ → Set X} {F : ℤ → X → X} {𝒜 : Set (ℤ × X)}
    (hperF : IsPeriodicSystem θ U_var F) (hperA : IsPeriodicNonaut Set.univ θ 𝒜) (τ : ℤ) :
    forwardFibreLimitSet F 𝒜 (τ + θ) = forwardFibreLimitSet F 𝒜 τ := by
  rw [forwardFibreLimitSet_def, forwardFibreLimitSet_def]
  have hfib : nonautFibre 𝒜 (τ + θ) = nonautFibre 𝒜 τ :=
    ((isPeriodicNonaut_iff.mp hperA) τ trivial trivial).symm
  have himg : ∀ t : ℕ, genSol F ((τ + θ) + (t : ℕ)) (τ + θ) '' nonautFibre 𝒜 (τ + θ) =
      genSol F (τ + (t : ℕ)) τ '' nonautFibre 𝒜 τ := fun t ↦ by
    rw [hfib]
    ext y; simp only [mem_image]
    refine exists_congr fun u ↦ and_congr_right fun _ ↦ ?_
    rw [show (τ + (θ : ℤ)) + (t : ℤ) = (τ + (t : ℤ)) + (θ : ℤ) by ring,
      genSol_periodic hperF (by omega : τ ≤ τ + t)]
  simp only [himg]

/-- Under positive invariance and $\theta$-periodicity on $\mathbb{Z}$,
$\Omega_{\mathcal{A}}(\tau) = \omega_{\mathcal{A}}^-$. -/
theorem forwardFibreLimitSet_eq_forwardOmegaMinus_of_periodic {X : Type*} [TopologicalSpace X]
    {θ : ℕ} {U_var : ℤ → Set X} {F : ℤ → X → X} {𝒜 : Set (ℤ × X)}
    (hperF : IsPeriodicSystem θ U_var F) (hperA : IsPeriodicNonaut Set.univ θ 𝒜)
    (hpos : IsPosInvariant Set.univ F 𝒜) (τ : ℤ) :
    forwardFibreLimitSet F 𝒜 τ = forwardOmegaMinus Set.univ F 𝒜 := by
  have hper_k : ∀ k : ℕ, ∀ σ : ℤ,
      forwardFibreLimitSet F 𝒜 (σ + (k : ℕ) * (θ : ℤ)) = forwardFibreLimitSet F 𝒜 σ := by
    intro k σ
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show σ + ((k + 1 : ℕ) : ℤ) * (θ : ℤ) = (σ + (k : ℕ) * (θ : ℤ)) + (θ : ℤ) by
        push_cast; ring, forwardFibreLimitSet_periodic hperF hperA, ih]
  have hθ1 : (1 : ℤ) ≤ θ := by have := (isPeriodicSystem_iff.mp hperF).1; omega
  have hconst : ∀ σ : ℤ, forwardFibreLimitSet F 𝒜 σ = forwardFibreLimitSet F 𝒜 τ := fun σ ↦ by
    have hk₁ : σ ≤ τ + ((σ - τ).toNat : ℕ) * (θ : ℤ) := by nlinarith [Int.self_le_toNat (σ - τ)]
    have hk₂ : τ ≤ σ + ((τ - σ).toNat : ℕ) * (θ : ℤ) := by nlinarith [Int.self_le_toNat (τ - σ)]
    exact Subset.antisymm
      ((hpos.forwardFibreLimitSet_mono_time isDiscreteInterval_univ trivial trivial hk₁).trans_eq
        (hper_k _ τ))
      ((hpos.forwardFibreLimitSet_mono_time isDiscreteInterval_univ trivial trivial hk₂).trans_eq
        (hper_k _ σ))
  rw [forwardOmegaMinus_def]
  ext x; simp only [mem_iInter, mem_univ, true_implies]
  exact ⟨fun h σ ↦ hconst σ ▸ h, fun h ↦ h τ⟩

/-- Under positive invariance and $\theta$-periodicity on $\mathbb{Z}$,
$\omega_{\mathcal{A}}^- = \omega_{\mathcal{A}}^+$. -/
theorem forwardOmegaMinus_eq_forwardOmegaPlus_of_periodic {X : Type*} [TopologicalSpace X]
    {θ : ℕ} {U_var : ℤ → Set X} {F : ℤ → X → X} {𝒜 : Set (ℤ × X)}
    (hperF : IsPeriodicSystem θ U_var F) (hperA : IsPeriodicNonaut Set.univ θ 𝒜)
    (hpos : IsPosInvariant Set.univ F 𝒜) :
    forwardOmegaMinus Set.univ F 𝒜 = forwardOmegaPlus Set.univ F 𝒜 := by
  refine Subset.antisymm
    (forwardOmegaMinus_subset_forwardOmegaPlus isDiscreteInterval_univ F 𝒜) ?_
  rw [forwardOmegaPlus_def]
  exact closure_minimal (iUnion₂_subset fun σ _ ↦
    (forwardFibreLimitSet_eq_forwardOmegaMinus_of_periodic hperF hperA hpos σ).le)
    (isClosed_forwardOmegaMinus Set.univ F 𝒜)

end Remarks47And48

/-! ### Theorem 4.9: Asymptotic positive invariance and counterexample -/

section Theorem49

private lemma asymptoticPosInvariance_of_tendsto_set {X : Type*} [PseudoMetricSpace X]
    {I : Set ℤ} {F : ℤ → X → X} {M₁ M₂ : Set X} (htop : IsUnboundedAbove I)
    (hTend : ∀ (s : ℕ → ℕ) (τ : ℕ → ℤ), (∀ n, τ n ∈ I) → Tendsto τ atTop atTop →
      Tendsto (fun n ↦ Metric.hausdorffESemidist (genSol F (τ n + s n) (τ n) '' M₁) M₂)
        atTop (𝓝 0))
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) :
    ∃ T : ℕ → ℤ, StrictMono T ∧ (∀ n, T n ∈ I) ∧ Tendsto T atTop atTop ∧
      ∀ n, ∀ τ ∈ I, T n ≤ τ → ∀ s : ℕ,
        genSol F (τ + s) τ '' M₁ ⊆ Metric.thickening (ε n) M₂ := by
  have htop' := isUnboundedAbove_iff.mp htop
  have hstep : ∀ δ : ℝ, 0 < δ → ∃ T₀ ∈ I, ∀ τ ∈ I, T₀ ≤ τ → ∀ s : ℕ,
      genSol F (τ + s) τ '' M₁ ⊆ Metric.thickening δ M₂ := fun δ hδ ↦ by
    by_contra hNot; push Not at hNot
    have hBad : ∀ n : ℕ, ∃ τ ∈ I, (n : ℤ) ≤ τ ∧ ∃ s : ℕ,
        ENNReal.ofReal δ ≤ Metric.hausdorffESemidist (genSol F (τ + s) τ '' M₁) M₂ := fun n ↦ by
      obtain ⟨T₀, hT₀, hT₀_ge⟩ := htop' (n : ℤ)
      obtain ⟨τ, hτ, hτ_ge, s, hs⟩ := hNot T₀ hT₀
      refine ⟨τ, hτ, hT₀_ge.trans hτ_ge, s, ?_⟩
      by_contra hlt; push Not at hlt
      exact hs fun x hx ↦
        Metric.mem_thickening_iff.mpr (Metric.exists_dist_lt_of_hausdorffESemidist_lt hlt hx)
    choose τ hτ_mem hτ_ge s hs using hBad
    have hτ_tend : Tendsto τ atTop atTop :=
      tendsto_atTop_atTop.mpr fun M ↦ ⟨M.toNat, fun n hn ↦ by have := hτ_ge n; omega⟩
    have hLim0 := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hTend s τ hτ_mem hτ_tend) (fun _ ↦ bot_le) hs
    exact (ENNReal.ofReal_pos.mpr hδ).ne' (tendsto_nhds_unique tendsto_const_nhds hLim0)
  choose T₀ _ hT₀_prop using fun n : ℕ ↦ hstep (ε n) (hε_pos n)
  let build : (n : ℕ) → {t : ℤ // t ∈ I ∧ T₀ n ≤ t ∧ (n : ℤ) ≤ t} := Nat.rec
    (⟨Classical.choose (htop' (max (T₀ 0) 0)),
      let hs := Classical.choose_spec (htop' (max (T₀ 0) 0))
      ⟨hs.1, (le_max_left _ _).trans hs.2, (le_max_right _ _).trans hs.2⟩⟩)
    (fun n prev ↦ ⟨Classical.choose (htop' (max (T₀ (n + 1)) (max (prev.1 + 1) (n + 1 : ℤ)))),
      let hs := Classical.choose_spec (htop' (max (T₀ (n + 1)) (max (prev.1 + 1) (n + 1 : ℤ))))
      ⟨hs.1, (le_max_left _ _).trans hs.2,
        ((le_max_right _ _).trans (le_max_right _ _)).trans hs.2⟩⟩)
  have hsucc : ∀ n : ℕ, (build n).1 < (build (n + 1)).1 := fun n ↦ by
    have hs := (Classical.choose_spec
      (htop' (max (T₀ (n + 1)) (max ((build n).1 + 1) (n + 1 : ℤ))))).2
    have hle : (build n).1 + 1 ≤ (build (n + 1)).1 :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hs
    omega
  refine ⟨fun n ↦ (build n).1, strictMono_nat_of_lt_succ hsucc, fun n ↦ (build n).2.1,
    tendsto_atTop_atTop.mpr fun M ↦ ⟨M.toNat, fun n hn ↦ by have := (build n).2.2.2; omega⟩,
    fun n τ hτ hle s ↦ hT₀_prop n τ hτ ((build n).2.2.1.trans hle) s⟩

/-- On $I$ unbounded above, if $\varphi(\tau_n + s_n; \tau_n, K)$ converges in extended Hausdorff
semidistance to $K$ whenever $\tau_n \in I$ tends to $\infty$, then $K$ is asymptotically
positively invariant. -/
theorem isAsymptoticallyPosInvariant_target_of_tendsto {X : Type*} [PseudoMetricSpace X]
    {I : Set ℤ} {F : ℤ → X → X} {K : Set X} (htop : IsUnboundedAbove I)
    (hTend : ∀ (s : ℕ → ℕ) (τ : ℕ → ℤ), (∀ n, τ n ∈ I) → Tendsto τ atTop atTop →
      Tendsto (fun n ↦ Metric.hausdorffESemidist (genSol F (τ n + s n) (τ n) '' K) K)
        atTop (𝓝 0)) :
    IsAsymptoticallyPosInvariant I F K := by
  rw [isAsymptoticallyPosInvariant_iff]
  exact fun ε _ hε_pos _ ↦ asymptoticPosInvariance_of_tendsto_set htop hTend hε_pos

/-- Under $\mathcal{A}$-asymptotic compactness with $K$ on $I$ unbounded above, if
$\varphi(\tau_n + s_n; \tau_n, K)$ is uniformly attracted to $\omega_{\mathcal{A}}^+$ whenever
$\tau_n \to \infty$ in $I$, then $\omega_{\mathcal{A}}^+$ is asymptotically positively invariant.
-/
theorem isAsymptoticallyPosInvariant_forwardOmegaPlus {X : Type*} [MetricSpace X]
    {I : Set ℤ} {U : Set X} {F : ℤ → X → X} {𝒜 : Set (ℤ × X)} {K : Set X}
    (htop : IsUnboundedAbove I) (hK : IsForwardAsymptoticallyCompactWith I U F 𝒜 K)
    (hTend : ∀ (s : ℕ → ℕ) (τ : ℕ → ℤ), (∀ n, τ n ∈ I) → Tendsto τ atTop atTop →
      Tendsto (fun n ↦ Metric.hausdorffESemidist (genSol F (τ n + s n) (τ n) '' K)
        (forwardOmegaPlus I F 𝒜)) atTop (𝓝 0)) :
    IsAsymptoticallyPosInvariant I F (forwardOmegaPlus I F 𝒜) := by
  rw [isAsymptoticallyPosInvariant_iff]
  intro ε _ hε_pos _
  obtain ⟨T, hMono, hMem, hTendT, hSub⟩ :=
    asymptoticPosInvariance_of_tendsto_set htop hTend hε_pos
  exact ⟨T, hMono, hMem, hTendT, fun n τ hτ hle s ↦
    (image_mono (forwardOmegaPlus_subset hK)).trans (hSub n τ hτ hle s)⟩

/-- On $I$ unbounded above, if $\varphi(\tau_n + s_n; \tau_n, \omega_{\mathcal{A}}^+)$ is
uniformly attracted to $\omega_{\mathcal{A}}^+$ whenever $\tau_n \to \infty$ in $I$, then
$\omega_{\mathcal{A}}^+$ is asymptotically positively invariant. -/
theorem isAsymptoticallyPosInvariant_forwardOmegaPlus_self {X : Type*} [PseudoMetricSpace X]
    {I : Set ℤ} {F : ℤ → X → X} {𝒜 : Set (ℤ × X)} (htop : IsUnboundedAbove I)
    (hTend : ∀ (s : ℕ → ℕ) (τ : ℕ → ℤ), (∀ n, τ n ∈ I) → Tendsto τ atTop atTop →
      Tendsto (fun n ↦ Metric.hausdorffESemidist
        (genSol F (τ n + s n) (τ n) '' forwardOmegaPlus I F 𝒜)
        (forwardOmegaPlus I F 𝒜)) atTop (𝓝 0)) :
    IsAsymptoticallyPosInvariant I F (forwardOmegaPlus I F 𝒜) :=
  isAsymptoticallyPosInvariant_target_of_tendsto htop hTend

/-- Nonautonomous piecewise affine map $F_t(x) = \max(1 - 2^{t_+} x, 2^{-(t_+ + 1)})$ on
$\mathbb{R}$. -/
noncomputable def exThm49Rhs (t : ℤ) (x : ℝ) : ℝ :=
  max (1 - (2 : ℝ) ^ t.toNat * x) ((2 : ℝ)⁻¹ ^ (t.toNat + 1))

lemma exThm49Rhs_def :
    exThm49Rhs = fun t x ↦ max (1 - (2 : ℝ) ^ t.toNat * x) ((2 : ℝ)⁻¹ ^ (t.toNat + 1)) := by rfl

@[simp]
lemma exThm49Rhs_apply (t : ℤ) (x : ℝ) :
    exThm49Rhs t x = max (1 - (2 : ℝ) ^ t.toNat * x) ((2 : ℝ)⁻¹ ^ (t.toNat + 1)) := by rfl

/-- Singleton-fibre nonautonomous set $\mathcal{A} = \{(t, 2^{-t}) : t \in \mathbb{N}_0\}$. -/
def exThm49Set : Set (ℤ × ℝ) :=
  {p : ℤ × ℝ | p.1 ∈ natZeroInterval ∧ p.2 = (2 : ℝ)⁻¹ ^ p.1.toNat}

lemma exThm49Set_def :
    exThm49Set = {p : ℤ × ℝ | p.1 ∈ natZeroInterval ∧ p.2 = (2 : ℝ)⁻¹ ^ p.1.toNat} := by rfl

@[simp]
lemma mem_exThm49Set_iff {p : ℤ × ℝ} :
    p ∈ exThm49Set ↔ p.1 ∈ natZeroInterval ∧ p.2 = (2 : ℝ)⁻¹ ^ p.1.toNat := by rfl

/-- On $U = [0, 1]$, `exThm49Rhs` and `exThm49Set` satisfy continuity, self-mapping, fibre
nonemptiness, boundedness, positive invariance, forward asymptotic compactness with $U$, and
uniform self-attraction of $U$, with $\omega_{\mathcal{A}}^+ = \{0\}$. -/
theorem exThm49_valid :
    let U : Set ℝ := Set.Icc (0 : ℝ) 1
    IsDiscreteInterval natZeroInterval ∧ IsUnboundedAbove natZeroInterval ∧ IsClosed U ∧
      (∀ t ∈ natZeroInterval, ContinuousOn (exThm49Rhs t) U ∧ MapsTo (exThm49Rhs t) U U) ∧
      IsFibreNonempty natZeroInterval exThm49Set ∧ IsBoundedNonaut natZeroInterval exThm49Set ∧
      IsPosInvariant natZeroInterval exThm49Rhs exThm49Set ∧
      IsForwardAsymptoticallyCompactWith natZeroInterval U exThm49Rhs exThm49Set U ∧
      (∀ (s : ℕ → ℕ) (τ : ℕ → ℤ), (∀ n, τ n ∈ natZeroInterval) → Tendsto τ atTop atTop →
        Tendsto (fun n ↦ Metric.hausdorffESemidist
          (genSol exThm49Rhs (τ n + s n) (τ n) '' U) U) atTop (𝓝 0)) ∧
      forwardOmegaPlus natZeroInterval exThm49Rhs exThm49Set = {0} := by
  intro U
  have hMaps : ∀ t ∈ natZeroInterval, MapsTo (exThm49Rhs t) U U := fun t _ x hx ↦ by
    rw [exThm49Rhs_apply]
    have hpow1 : (0 : ℝ) ≤ (2 : ℝ) ^ t.toNat := by positivity
    have hpow2 : (2 : ℝ)⁻¹ ^ (t.toNat + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    refine ⟨le_max_of_le_right (by positivity), max_le (by nlinarith [hx.1]) hpow2⟩
  have hCont : ∀ t ∈ natZeroInterval, ContinuousOn (exThm49Rhs t) U := fun t _ ↦ by
    rw [show exThm49Rhs t =
      fun x ↦ max (1 - (2 : ℝ) ^ t.toNat * x) ((2 : ℝ)⁻¹ ^ (t.toNat + 1)) from by ext; rfl]
    exact ((continuous_const.sub (continuous_const.mul continuous_id)).max
      continuous_const).continuousOn
  have hFibre : ∀ t ∈ natZeroInterval, nonautFibre exThm49Set t = {(2 : ℝ)⁻¹ ^ t.toNat} :=
    fun t ht ↦ by ext x; simp [mem_nonautFibre_iff, mem_exThm49Set_iff, ht]
  have hPos : IsPosInvariant natZeroInterval exThm49Rhs exThm49Set := by
    rw [isPosInvariant_iff]
    rintro t ht _ ⟨x, hx, rfl⟩
    rw [mem_stepSet_iff] at ht
    rw [hFibre t ht.1, mem_singleton_iff] at hx; subst hx
    rw [hFibre (t + 1) ht.2, mem_singleton_iff, exThm49Rhs_apply]
    have hcancel : (2 : ℝ) ^ t.toNat * (2 : ℝ)⁻¹ ^ t.toNat = 1 := by rw [← mul_pow]; norm_num
    have htoNat : (t + 1).toNat = t.toNat + 1 := by have := mem_natZeroInterval_iff.mp ht.1; omega
    rw [hcancel, sub_self, htoNat, max_eq_right (by positivity)]
  have hGenFibre : ∀ τ ∈ natZeroInterval, ∀ s : ℕ,
      genSol exThm49Rhs (τ + s) τ '' nonautFibre exThm49Set τ = {(2 : ℝ)⁻¹ ^ (τ.toNat + s)} := by
    intro τ hτ s
    induction s with
    | zero => simp [hFibre τ hτ]
    | succ s ih =>
      have himg : genSol exThm49Rhs (τ + ((s + 1 : ℕ) : ℤ)) τ '' nonautFibre exThm49Set τ =
          exThm49Rhs (τ + s) '' (genSol exThm49Rhs (τ + s) τ '' nonautFibre exThm49Set τ) := by
        ext y; simp only [mem_image, exists_exists_and_eq_and]
        refine exists_congr fun x ↦ and_congr_right fun _ ↦ ?_
        rw [show τ + ((s + 1 : ℕ) : ℤ) = (τ + s) + 1 by push_cast; ring,
          genSol_succ_of_le _ (by omega)]
      have htoNat : (τ + (s : ℤ)).toNat = τ.toNat + s := by
        have := mem_natZeroInterval_iff.mp hτ; omega
      have hcancel : (2 : ℝ) ^ (τ.toNat + s) * (2 : ℝ)⁻¹ ^ (τ.toNat + s) = 1 := by
        rw [← mul_pow]; norm_num
      rw [himg, ih, image_singleton, exThm49Rhs_apply, htoNat, hcancel, sub_self,
        max_eq_right (by positivity), Nat.add_assoc]
  have hOmFibre : ∀ τ ∈ natZeroInterval, forwardFibreLimitSet exThm49Rhs exThm49Set τ = {0} := by
    intro τ hτ
    have hlim : Tendsto (fun s : ℕ ↦ (2 : ℝ)⁻¹ ^ (τ.toNat + s)) atTop (𝓝 0) := by
      simpa [pow_add, mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹)
        (by norm_num) (by norm_num)).const_mul ((2 : ℝ)⁻¹ ^ τ.toNat)
    ext v; rw [mem_forwardFibreLimitSet_iff_seq]
    refine ⟨?_, ?_⟩
    · rintro ⟨s, a, hs, ha, hv⟩
      have heq : ∀ n, genSol exThm49Rhs (τ + s n) τ (a n) = (2 : ℝ)⁻¹ ^ (τ.toNat + s n) :=
        fun n ↦ by
          have hm : genSol exThm49Rhs (τ + s n) τ (a n) ∈
              genSol exThm49Rhs (τ + s n) τ '' nonautFibre exThm49Set τ := ⟨a n, ha n, rfl⟩
          rwa [hGenFibre τ hτ (s n), mem_singleton_iff] at hm
      simp only [heq] at hv
      exact mem_singleton_iff.mpr (tendsto_nhds_unique hv (hlim.comp hs))
    · rintro rfl
      refine ⟨id, fun _ ↦ (2 : ℝ)⁻¹ ^ τ.toNat, tendsto_id, fun _ ↦ by rw [hFibre τ hτ]; rfl, ?_⟩
      exact hlim.congr fun n ↦ by
        have hm : genSol exThm49Rhs (τ + n) τ ((2 : ℝ)⁻¹ ^ τ.toNat) ∈
            genSol exThm49Rhs (τ + n) τ '' nonautFibre exThm49Set τ :=
          ⟨_, by rw [hFibre τ hτ]; rfl, rfl⟩
        rw [hGenFibre τ hτ n, mem_singleton_iff] at hm; exact hm.symm
  have hGenU : ∀ τ ∈ natZeroInterval, ∀ s : ℕ, genSol exThm49Rhs (τ + s) τ '' U ⊆ U := by
    rintro τ hτ s _ ⟨x, hx, rfl⟩
    induction s with
    | zero => simpa using hx
    | succ s ih =>
      rw [show τ + ((s + 1 : ℕ) : ℤ) = (τ + s) + 1 by push_cast; ring,
        genSol_succ_of_le _ (by omega)]
      exact hMaps (τ + s)
        (isDiscreteInterval_natZeroInterval.add_nat_mem isUnboundedAbove_natZeroInterval hτ s) ih
  refine ⟨isDiscreteInterval_natZeroInterval, isUnboundedAbove_natZeroInterval, isClosed_Icc,
    fun t ht ↦ ⟨hCont t ht, hMaps t ht⟩,
    isFibreNonempty_iff.mpr fun t ht ↦ ⟨(2 : ℝ)⁻¹ ^ t.toNat, by rw [hFibre t ht]; rfl⟩,
    isBoundedNonaut_iff.mpr ⟨(2 : ℝ), (0 : ℝ), by norm_num, fun t ht x hx ↦ ?_⟩, hPos,
    isForwardAsymptoticallyCompactWith_iff.mpr ⟨Subset.rfl, isCompact_Icc, fun τ hτ ↦ ?_⟩,
    fun s τ hτ _ ↦ ?_, ?_⟩
  · rw [hFibre t ht, mem_singleton_iff] at hx; subst hx
    simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
    rw [abs_of_nonneg (pow_nonneg (by norm_num) _)]
    exact (pow_le_one₀ (by norm_num) (by norm_num)).trans_lt (by norm_num : (1 : ℝ) < 2)
  · rw [forwardAttractsFrom_iff]
    have h0 : ∀ s : ℕ, Metric.hausdorffESemidist
        (genSol exThm49Rhs (τ + s) τ '' nonautFibre exThm49Set τ) U = 0 := fun s ↦ by
      refine Metric.hausdorffESemidist_eq_zero_iff_subset_closure.mpr ?_
      rw [hGenFibre τ hτ s]
      refine (singleton_subset_iff.mpr ?_).trans subset_closure
      exact ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
    simp only [h0, tendsto_const_nhds_iff]
  · have h0 : ∀ n : ℕ, Metric.hausdorffESemidist
        (genSol exThm49Rhs (τ n + s n) (τ n) '' U) U = 0 := fun n ↦
      Metric.hausdorffESemidist_eq_zero_iff_subset_closure.mpr
        ((hGenU (τ n) (hτ n) (s n)).trans subset_closure)
    simp only [h0, tendsto_const_nhds_iff]
  · rw [forwardOmegaPlus_def]
    have hU : (⋃ τ ∈ natZeroInterval, forwardFibreLimitSet exThm49Rhs exThm49Set τ) = {0} := by
      ext v; simp only [mem_iUnion, exists_prop]
      exact ⟨fun ⟨τ, hτ, hv⟩ ↦ by rwa [hOmFibre τ hτ] at hv,
        fun hv ↦ ⟨0, by simp, by rwa [hOmFibre 0 (by simp)]⟩⟩
    rw [hU, closure_singleton]

/-- For `exThm49Rhs` and `exThm49Set`, $\varphi(\tau + 1; \tau, 0) = 1$ for all
$\tau \in \mathbb{N}_0$, so $\omega_{\mathcal{A}}^+ = \{0\}$ is not asymptotically positively
invariant. -/
theorem exThm49_counterexample :
    (∀ τ ∈ natZeroInterval, genSol exThm49Rhs (τ + 1) τ 0 = 1) ∧
      ¬ IsAsymptoticallyPosInvariant natZeroInterval exThm49Rhs
        (forwardOmegaPlus natZeroInterval exThm49Rhs exThm49Set) := by
  have h1 : ∀ τ ∈ natZeroInterval, genSol exThm49Rhs (τ + 1) τ 0 = 1 := fun τ _ ↦ by
    rw [genSol_succ_of_le _ le_rfl, genSol_self, exThm49Rhs_apply, mul_zero, sub_zero]
    exact max_eq_left (pow_le_one₀ (by norm_num) (by norm_num))
  refine ⟨h1, fun hApi ↦ ?_⟩
  rw [exThm49_valid.2.2.2.2.2.2.2.2.2, isAsymptoticallyPosInvariant_iff] at hApi
  obtain ⟨T, _, hT_mem, _, hT_prop⟩ := hApi (fun n : ℕ ↦ 1 / ((n : ℝ) + 2))
    (fun m n hmn ↦ one_div_lt_one_div_of_lt (by positivity) (by gcongr)) (fun _ ↦ by positivity)
    ((tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by
      simp only [Function.comp_def, Nat.cast_add, Nat.cast_one]; ring)
  have hmem : (1 : ℝ) ∈ Metric.thickening (1 / (((0 : ℕ) : ℝ) + 2)) {0} := by
    have hT1 := hT_prop 0 (T 0) (hT_mem 0) le_rfl 1 ⟨0, rfl, rfl⟩
    rwa [show T 0 + ((1 : ℕ) : ℤ) = T 0 + 1 by norm_num, h1 (T 0) (hT_mem 0)] at hT1
  rcases Metric.mem_thickening_iff.mp hmem with ⟨z, hz, hdz⟩
  rw [mem_singleton_iff] at hz; subst hz; norm_num at hdz

end Theorem49

/-! ### Theorem 4.10: Asymptotic negative invariance of $\omega_{\mathcal{A}}^+$ -/

section Theorem410

/-- On a discrete interval $I$ unbounded above, under positive invariance of $\mathcal{A}$, strong
$\mathcal{A}$-asymptotic compactness with $K$, and uniform finite-horizon equicontinuity on
$\mathcal{A}(\tau) \cup K$, $\omega_{\mathcal{A}}^+$ is asymptotically negatively invariant. -/
theorem isAsymptoticallyNegInvariant_forwardOmegaPlus {X : Type*} [MetricSpace X]
    {I : Set ℤ} {U : Set X} {F : ℤ → X → X} {𝒜 : Set (ℤ × X)} {K : Set X}
    (hI : IsDiscreteInterval I) (htop : IsUnboundedAbove I) (hpos : IsPosInvariant I F 𝒜)
    (hK : IsStronglyForwardAsymptoticallyCompactWith I U F 𝒜 K)
    (hEqui : ∀ ε : ℝ, 0 < ε → ∀ T : ℕ, 0 < T →
      ∃ δ : ℝ, 0 < δ ∧ ∀ τ ∈ I, ∀ u₀ ∈ nonautFibre 𝒜 τ ∪ K, ∀ v₀ ∈ nonautFibre 𝒜 τ ∪ K,
        dist u₀ v₀ < δ → ∀ s ≤ T,
          dist (genSol F (τ + s) τ u₀) (genSol F (τ + s) τ v₀) < ε) :
    IsAsymptoticallyNegInvariant I F (forwardOmegaPlus I F 𝒜) := by
  rcases isForwardAsymptoticallyCompactWith_iff.mp
      (hK.isForwardAsymptoticallyCompactWith hI htop hpos) with ⟨_, hKc, hAttr⟩
  rw [isAsymptoticallyNegInvariant_iff]
  intro u hu ε hε T hT τ hτ
  obtain ⟨δ, hδ, hδ_prop⟩ := hEqui (ε / 3) (by linarith) T hT
  have hu_cl : u ∈ closure (⋃ τ₀ ∈ I, forwardFibreLimitSet F 𝒜 τ₀) := by
    simpa [forwardOmegaPlus_def] using hu
  obtain ⟨u₀, hu₀, hdu⟩ := Metric.mem_closure_iff.mp hu_cl (ε / 3) (by linarith)
  rcases mem_iUnion₂.mp hu₀ with ⟨τ₀, hτ₀, hu₀⟩
  let τ₁ : ℤ := max τ τ₀
  have hτ₁ : τ₁ ∈ I := by
    rcases le_total τ τ₀ with h | h <;>
      [simpa [τ₁, max_eq_right h] using hτ₀; simpa [τ₁, max_eq_left h] using hτ]
  have hu₀₁ : u₀ ∈ forwardFibreLimitSet F 𝒜 τ₁ :=
    hpos.forwardFibreLimitSet_mono_time hI hτ₀ hτ₁ (le_max_right τ τ₀) hu₀
  obtain ⟨m, a, hm_tend, ha, hm_lim⟩ := mem_forwardFibreLimitSet_iff_seq.mp hu₀₁
  obtain ⟨N₀, hN₀⟩ := tendsto_atTop_atTop.mp hm_tend (T + 1)
  let r : ℕ → ℕ := fun n ↦ m (n + N₀) - T
  let b : ℕ → X := fun n ↦ a (n + N₀)
  have hr_eq : ∀ n, m (n + N₀) = r n + T := fun n ↦ by
    have := hN₀ (n + N₀) (Nat.le_add_left N₀ n); dsimp [r]; omega
  have hr_tend : Tendsto r atTop atTop := tendsto_atTop_atTop.mpr fun M ↦ by
    obtain ⟨N₁, hN₁⟩ := tendsto_atTop_atTop.mp hm_tend (M + T)
    exact ⟨N₁, fun n hn ↦ by
      have := hN₁ (n + N₀) (hn.trans (Nat.le_add_right n N₀)); dsimp [r]; omega⟩
  let y : ℕ → X := fun n ↦ genSol F (τ₁ + r n) τ₁ (b n)
  obtain ⟨kbar, hkbarK, φ, hφMono, hφLim⟩ := tendsto_subseq_of_hausdorffESemidist hKc
    (S := fun n ↦ genSol F (τ₁ + r n) τ₁ '' nonautFibre 𝒜 τ₁) (y := y)
    (fun n ↦ ⟨b n, ha (n + N₀), rfl⟩) ((forwardAttractsFrom_iff.mp (hAttr τ₁ hτ₁)).comp hr_tend)
  have hkbar_om : kbar ∈ forwardOmegaPlus I F 𝒜 :=
    forwardFibreLimitSet_subset_forwardOmegaPlus F 𝒜 hτ₁ (mem_forwardFibreLimitSet_iff_seq.mpr
      ⟨r ∘ φ, b ∘ φ, hr_tend.comp hφMono.tendsto_atTop, fun j ↦ ha (φ j + N₀), hφLim⟩)
  have hm_shift : Tendsto (fun j ↦ genSol F (τ₁ + (r (φ j) + T : ℕ)) τ₁ (b (φ j)))
      atTop (𝓝 u₀) :=
    (hm_lim.comp ((tendsto_add_atTop_nat N₀).comp hφMono.tendsto_atTop)).congr fun j ↦ by
      simp [b, ← hr_eq (φ j)]
  obtain ⟨J₁, hJ₁⟩ := Metric.tendsto_atTop.mp hφLim δ hδ
  obtain ⟨J₂, hJ₂⟩ := Metric.tendsto_atTop.mp hm_shift (ε / 3) (by linarith)
  let j := max J₁ J₂
  let tBase : ℤ := τ₁ + (r (φ j) : ℤ)
  let sStar : ℤ := (tBase + (T : ℤ)) - τ
  have htBase_mem : tBase ∈ I := hI.add_nat_mem htop hτ₁ (r (φ j))
  have hsStar_top : τ + sStar ∈ I := by
    rw [show τ + sStar = τ₁ + ((r (φ j) + T : ℕ) : ℤ) by dsimp [sStar, tBase]; omega]
    exact hI.add_nat_mem htop hτ₁ (r (φ j) + T)
  have hsStar_bot : τ + sStar - T ∈ I := by
    rwa [show τ + sStar - T = tBase by dsimp [sStar, tBase]; omega]
  have hy_mem : y (φ j) ∈ nonautFibre 𝒜 tBase :=
    hpos.image_genSol_subset hI hτ₁ htBase_mem (by omega) ⟨b (φ j), ha (φ j + N₀), rfl⟩
  have hequi := hδ_prop tBase htBase_mem kbar (Or.inr hkbarK) (y (φ j)) (Or.inl hy_mem)
    (by rw [dist_comm]; exact hJ₁ j (le_max_left _ _)) T le_rfl
  have hproc : genSol F (tBase + T) tBase (y (φ j)) =
      genSol F (τ₁ + (r (φ j) + T : ℕ)) τ₁ (b (φ j)) := by
    dsimp [y, tBase]
    rw [show τ₁ + (r (φ j) : ℤ) + (T : ℤ) = τ₁ + ((r (φ j) + T : ℕ) : ℤ) by omega]
    exact genSol_process F (by omega : τ₁ ≤ τ₁ + r (φ j)) (by omega) (b (φ j))
  refine ⟨sStar, hsStar_top, hsStar_bot, kbar, hkbar_om, ?_⟩
  rw [show τ + sStar - T = tBase by dsimp [sStar, tBase]; omega,
    show τ + sStar = tBase + T by dsimp [sStar, tBase]; omega]
  have h3 := hJ₂ j (le_max_right _ _)
  rw [← hproc] at h3
  linarith [dist_triangle (genSol F (tBase + T) tBase kbar)
      (genSol F (tBase + T) tBase (y (φ j))) u,
    dist_triangle (genSol F (tBase + T) tBase (y (φ j))) u₀ u, dist_comm u u₀]

end Theorem410

end Papers.arxiv_2205_05556

end
