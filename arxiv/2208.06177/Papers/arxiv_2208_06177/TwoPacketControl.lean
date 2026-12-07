module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Moltafet, Markus Leinonen, Marian
   Codreanu, Roy D. Yates, "Status Update Control and Analysis under Two-Way Delay",
   arXiv:2208.06177 (v2), https://arxiv.org/abs/2208.06177. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_06177.OnePacketControl
public import Papers.arxiv_2208_06177.TwoPacketMDP

/-!
# Section IV-B Optimal Control and RVI Convergence for 2-Packet Systems

Formalizes the optimal control results of Section IV-B (`\label{sec_2P_control}`) and Section VI
(`main.tex:1085`) of `arXiv:2208.06177v2` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):
1. Kernel expectation evaluations and reachability primitives.
2. Weak accessibility of `twoPacketKernel barΔ μ γ` (`isWeaklyAccessibleMDP_twoPacketKernel`).
3. Bellman optimality equation Eq. (15) (`\label{B_Eq_2}`), `twoPacketOptimalAvgAoI`,
   `twoPacketOptimalRule`, and state-independent optimality over `\Pi_{2-Packet}`.
4. Optimal idle action `a = false` at `twoPacketCtrlOnly` (`twoPacketQ_ctrlOnly_false_le_true`
   and `exists_optimalRule_twoPacketCtrlOnly_false`).
5. Global convergence of RVI (`tendsto_rvi_twoPacketKernel`, Alg. 1 applied to Eq. 15) across all
   regimes (`barΔ = 1`; `2 ≤ barΔ, μ < 1`; `2 ≤ barΔ, μ = 1, γ < 1`).
-/

public section
namespace Papers.arxiv_2208_06177
open Filter Finset Matrix ProbabilityTheory Topology
open scoped Topology

/-! ### Section 1: Kernel Sum Evaluations & Reachability Helpers -/

section KernelSumEval
variable {b d u s : ℕ} (μ γ : ℝ) (f : TwoPacketState b → ℝ)
  {h1 : 1 ≤ d} {hl : d ≤ b} {hu : u ≤ b} {hs : s ≤ b}

theorem sum_twoPacketKernel_empty_false :
    ∑ s', twoPacketKernel b μ γ (twoPacketEmpty b d h1 hl) false s' * f s' =
      f (twoPacketEmpty b (ageLimit b d) (one_le_ageLimit (h1.trans hl) d) (ageLimit_le b d)) := by
  simp [twoPacketKernel_empty_false]

theorem sum_twoPacketKernel_empty_true :
    ∑ s', twoPacketKernel b μ γ (twoPacketEmpty b d h1 hl) true s' * f s' =
      γ * f (twoPacketSampOnly b (ageLimit b d) 0 (one_le_ageLimit (h1.trans hl) d)
          (ageLimit_le b d) (Nat.zero_le _)) +
      (1 - γ) * f (twoPacketCtrlOnly b (ageLimit b d) (one_le_ageLimit (h1.trans hl) d)
          (ageLimit_le b d)) := by
  simp [twoPacketKernel_empty_true, add_mul, Finset.sum_add_distrib]

theorem sum_twoPacketKernel_ctrlFull (a : Bool) :
    ∑ s', twoPacketKernel b μ γ (twoPacketCtrlFull b d h1 hl) a s' * f s' =
      γ * f (twoPacketBothSrv b (ageLimit b d) 0 (one_le_ageLimit (h1.trans hl) d)
          (ageLimit_le b d) (Nat.zero_le _)) +
      (1 - γ) * f (twoPacketCtrlFull b (ageLimit b d) (one_le_ageLimit (h1.trans hl) d)
          (ageLimit_le b d)) := by
  simp [twoPacketKernel_ctrlFull, add_mul, Finset.sum_add_distrib]

theorem sum_twoPacketKernel_ctrlOnly_false :
    ∑ s', twoPacketKernel b μ γ (twoPacketCtrlOnly b d h1 hl) false s' * f s' =
      γ * f (twoPacketSampOnly b (ageLimit b d) 0 (one_le_ageLimit (h1.trans hl) d)
          (ageLimit_le b d) (Nat.zero_le _)) +
      (1 - γ) * f (twoPacketCtrlOnly b (ageLimit b d) (one_le_ageLimit (h1.trans hl) d)
          (ageLimit_le b d)) := by
  simp [twoPacketKernel_ctrlOnly_false, add_mul, Finset.sum_add_distrib]

theorem sum_twoPacketKernel_ctrlOnly_true :
    ∑ s', twoPacketKernel b μ γ (twoPacketCtrlOnly b d h1 hl) true s' * f s' =
      γ * f (twoPacketBothSrv b (ageLimit b d) 0 (one_le_ageLimit (h1.trans hl) d)
          (ageLimit_le b d) (Nat.zero_le _)) +
      (1 - γ) * f (twoPacketCtrlFull b (ageLimit b d) (one_le_ageLimit (h1.trans hl) d)
          (ageLimit_le b d)) := by
  simp [twoPacketKernel_ctrlOnly_true, add_mul, Finset.sum_add_distrib]

theorem sum_twoPacketKernel_bothSrv (a : Bool) :
    ∑ s', twoPacketKernel b μ γ (twoPacketBothSrv b d s h1 hl hs) a s' * f s' =
      (1 - γ) * (1 - μ) * f (twoPacketBothSrv b (ageLimit b d) (ageLimit b s)
          (one_le_ageLimit (h1.trans hl) d) (ageLimit_le b d) (ageLimit_le b s)) +
      γ * (1 - μ) * f (twoPacketSampFull b (ageLimit b d) 0 (ageLimit b s)
          (one_le_ageLimit (h1.trans hl) d) (ageLimit_le b d) (Nat.zero_le _) (ageLimit_le b s)) +
      (1 - γ) * μ * f (twoPacketCtrlOnly b (ageLimit b s)
          (one_le_ageLimit (h1.trans hl) s) (ageLimit_le b s)) +
      γ * μ * f (twoPacketSampOnly b (ageLimit b s) 0
          (one_le_ageLimit (h1.trans hl) s) (ageLimit_le b s) (Nat.zero_le _)) := by
  simp [twoPacketKernel_bothSrv, add_mul, Finset.sum_add_distrib]

theorem sum_twoPacketKernel_sampFull (a : Bool) :
    ∑ s', twoPacketKernel b μ γ (twoPacketSampFull b d u s h1 hl hu hs) a s' * f s' =
      μ * f (twoPacketSampOnly b (ageLimit b s) (ageLimit b u)
          (one_le_ageLimit (h1.trans hl) s) (ageLimit_le b s) (ageLimit_le b u)) +
      (1 - μ) * f (twoPacketSampFull b (ageLimit b d) (ageLimit b u) (ageLimit b s)
          (one_le_ageLimit (h1.trans hl) d) (ageLimit_le b d) (ageLimit_le b u)
          (ageLimit_le b s)) := by
  simp [twoPacketKernel_sampFull, add_mul, Finset.sum_add_distrib]

theorem sum_twoPacketKernel_sampOnly_false :
    ∑ s', twoPacketKernel b μ γ (twoPacketSampOnly b d s h1 hl hs) false s' * f s' =
      (1 - μ) * f (twoPacketSampOnly b (ageLimit b d) (ageLimit b s)
          (one_le_ageLimit (h1.trans hl) d) (ageLimit_le b d) (ageLimit_le b s)) +
      μ * f (twoPacketEmpty b (ageLimit b s)
          (one_le_ageLimit (h1.trans hl) s) (ageLimit_le b s)) := by
  simp [twoPacketKernel_sampOnly_false, add_mul, Finset.sum_add_distrib]

theorem sum_twoPacketKernel_sampOnly_true :
    ∑ s', twoPacketKernel b μ γ (twoPacketSampOnly b d s h1 hl hs) true s' * f s' =
      (1 - γ) * (1 - μ) * f (twoPacketBothSrv b (ageLimit b d) (ageLimit b s)
          (one_le_ageLimit (h1.trans hl) d) (ageLimit_le b d) (ageLimit_le b s)) +
      (1 - γ) * μ * f (twoPacketCtrlOnly b (ageLimit b s)
          (one_le_ageLimit (h1.trans hl) s) (ageLimit_le b s)) +
      γ * (1 - μ) * f (twoPacketSampFull b (ageLimit b d) 0 (ageLimit b s)
          (one_le_ageLimit (h1.trans hl) d) (ageLimit_le b d) (Nat.zero_le _) (ageLimit_le b s)) +
      γ * μ * f (twoPacketSampOnly b (ageLimit b s) 0
          (one_le_ageLimit (h1.trans hl) s) (ageLimit_le b s) (Nat.zero_le _)) := by
  simp [twoPacketKernel_sampOnly_true, add_mul, Finset.sum_add_distrib]
end KernelSumEval

private lemma pos_pow_add2 {S : Type*} [Fintype S] [DecidableEq S] {M : Matrix S S ℝ}
    (hM : IsStochasticMatrix M) {m n : ℕ} {x y z : S}
    (hxy : 0 < (M ^ m) x y) (hyz : 0 < (M ^ n) y z) : 0 < (M ^ (m + n)) x z := by
  rw [pow_add, Matrix.mul_apply]
  exact lt_of_lt_of_le (mul_pos hxy hyz) (Finset.single_le_sum
    (fun w _ ↦ mul_nonneg ((hM.pow m).nonneg x w) ((hM.pow n).nonneg w z)) (Finset.mem_univ y))

private lemma pow_eq_zero_of_closed2 {S : Type*} [Fintype S] [DecidableEq S] (M : Matrix S S ℝ)
    (A : Set S) (hA : ∀ x ∈ A, ∀ y ∉ A, M x y = 0) {x y : S} (hx : x ∈ A) (hy : y ∉ A)
    (n : ℕ) : (M ^ n) x y = 0 := by
  induction n generalizing x with
  | zero => rw [pow_zero, Matrix.one_apply, ite_eq_right_iff]; exact fun h ↦ absurd (h ▸ hx) hy
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply]; refine Finset.sum_eq_zero fun w _ ↦ ?_
    by_cases hw : w ∈ A <;> [rw [ih hw, mul_zero]; rw [hA x hx w hw, zero_mul]]

private lemma mem_ucc_of_pow_pos2 {S : Type*} [Fintype S] [DecidableEq S] {M : Matrix S S ℝ}
    (hU : M.IsUnichain) {x t : S} (hx : x ∈ hU.uniqueClosedClass) {n : ℕ}
    (hn : 0 < (M ^ n) x t) : t ∈ hU.uniqueClosedClass := by
  by_contra hnot
  linarith [pow_eq_zero_of_closed2 M hU.uniqueClosedClass hU.uniqueClosedClass_spec.2 hx hnot n]

private lemma mem_ucc_of_forall_pow_pos2 {S : Type*} [Fintype S] [DecidableEq S] {M : Matrix S S ℝ}
    (hU : M.IsUnichain) {t : S} (hreach : ∀ x : S, ∃ n : ℕ, 0 < (M ^ n) x t) :
    t ∈ hU.uniqueClosedClass := by
  obtain ⟨⟨y, hy⟩, _⟩ := hU.uniqueClosedClass_spec; obtain ⟨n, hn⟩ := hreach y
  exact mem_ucc_of_pow_pos2 hU (by rw [hy]; exact ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩) hn

private lemma ageLimit_iterate_eq2 (barΔ ξ k : ℕ) (hξ : ξ ≤ barΔ) :
    (ageLimit barΔ)^[k] ξ = min (ξ + k) barΔ := by
  induction k generalizing ξ with
  | zero => simp [hξ]
  | succ k ih => rw [Function.iterate_succ_apply, ih _ (ageLimit_le barΔ ξ), ageLimit_def]; omega

private lemma reaches_empty_or_sampOnlyZero {barΔ : ℕ} {μ γ : ℝ} (hμ : IsServiceRate μ)
    (hγ : IsServiceRate γ) (d : TwoPacketState barΔ → Bool) (s : TwoPacketState barΔ) :
    (∃ δ h1 hle n, 0 < ((mdpPolicyTransitionMatrix (twoPacketKernel barΔ μ γ)
        (deterministicPolicyMatrix d)) ^ n) s (twoPacketEmpty barΔ δ h1 hle)) ∨
    (∃ δ h1 hle n, 0 < ((mdpPolicyTransitionMatrix (twoPacketKernel barΔ μ γ)
        (deterministicPolicyMatrix d)) ^ n) s
        (twoPacketSampOnly barΔ δ 0 h1 hle (Nat.zero_le _))) := by
  let M := mdpPolicyTransitionMatrix (twoPacketKernel barΔ μ γ) (deterministicPolicyMatrix d)
  have hM := isStochasticMatrix_mdpPolicyTransitionMatrix
    (isMDPTransitionKernel_twoPacketKernel (barΔ := barΔ) hμ hγ)
    (isStochasticMatrix_deterministicPolicyMatrix d)
  rcases twoPacketState_cases s with hs | hs | hs | hs | hs | hs <;> rw [hs]
  · exact .inl ⟨s.aoi, s.aoi_pos, s.aoi_le, 0, by simp⟩
  · exact .inr ⟨ageLimit barΔ 0, one_le_ageLimit s.hbar 0, ageLimit_le barΔ 0, 2, by
      refine pos_pow_succ_of_pos hM.nonneg ?_ (pos_det_of_twoPacketKernel_pos μ γ d
        (twoPacketKernel_bothSrv_sampOnly_pos hμ hγ (one_le_ageLimit s.hbar s.aoi)
          (ageLimit_le barΔ s.aoi) (Nat.zero_le _) _))
      rw [pow_one]; exact pos_det_of_twoPacketKernel_pos μ γ d
        (twoPacketKernel_ctrlFull_bothSrv_pos μ hγ s.aoi_pos s.aoi_le _)⟩
  · cases hdc : d (twoPacketCtrlOnly barΔ s.aoi s.aoi_pos s.aoi_le)
    · exact .inr ⟨ageLimit barΔ s.aoi, one_le_ageLimit s.hbar s.aoi, ageLimit_le barΔ s.aoi, 1, by
        rw [pow_one]; exact pos_det_of_twoPacketKernel_pos μ γ d
          (hdc ▸ twoPacketKernel_ctrlOnly_false_sampOnly_pos μ hγ s.aoi_pos s.aoi_le)⟩
    · exact .inr ⟨ageLimit barΔ 0, one_le_ageLimit s.hbar 0, ageLimit_le barΔ 0, 2, by
        refine pos_pow_succ_of_pos hM.nonneg ?_ (pos_det_of_twoPacketKernel_pos μ γ d
          (twoPacketKernel_bothSrv_sampOnly_pos hμ hγ (one_le_ageLimit s.hbar s.aoi)
            (ageLimit_le barΔ s.aoi) (Nat.zero_le _) _))
        rw [pow_one]; exact pos_det_of_twoPacketKernel_pos μ γ d
          (hdc ▸ twoPacketKernel_ctrlOnly_true_bothSrv_pos μ hγ s.aoi_pos s.aoi_le)⟩
  · exact .inr ⟨ageLimit barΔ s.sampSrvAge, one_le_ageLimit s.hbar s.sampSrvAge,
      ageLimit_le barΔ s.sampSrvAge, 1, by
        rw [pow_one]; exact pos_det_of_twoPacketKernel_pos μ γ d
          (twoPacketKernel_bothSrv_sampOnly_pos hμ hγ s.aoi_pos s.aoi_le s.sampSrvAge_le _)⟩
  · let y := twoPacketSampOnly barΔ (ageLimit barΔ s.sampSrvAge) (ageLimit barΔ s.sampBufAge)
      (one_le_ageLimit s.hbar s.sampSrvAge) (ageLimit_le barΔ s.sampSrvAge)
      (ageLimit_le barΔ s.sampBufAge)
    have hstep1 : 0 < M (twoPacketSampFull barΔ s.aoi s.sampBufAge s.sampSrvAge
        s.aoi_pos s.aoi_le s.sampBufAge_le s.sampSrvAge_le) y :=
      pos_det_of_twoPacketKernel_pos μ γ d
        (twoPacketKernel_sampFull_sampOnly_pos γ hμ s.aoi_pos s.aoi_le s.sampBufAge_le
          s.sampSrvAge_le _)
    cases hdy : d y
    · exact .inl ⟨ageLimit barΔ (ageLimit barΔ s.sampBufAge),
        one_le_ageLimit s.hbar (ageLimit barΔ s.sampBufAge),
        ageLimit_le barΔ (ageLimit barΔ s.sampBufAge), 2,
        pos_pow_succ_of_pos hM.nonneg (by rwa [pow_one])
          (pos_det_of_twoPacketKernel_pos μ γ d (by
            dsimp only [y] at hdy ⊢; rw [hdy]
            exact twoPacketKernel_sampOnly_false_empty_pos γ hμ
              (one_le_ageLimit s.hbar s.sampSrvAge) (ageLimit_le barΔ s.sampSrvAge)
              (ageLimit_le barΔ s.sampBufAge)))⟩
    · exact .inr ⟨ageLimit barΔ (ageLimit barΔ s.sampBufAge),
        one_le_ageLimit s.hbar (ageLimit barΔ s.sampBufAge),
        ageLimit_le barΔ (ageLimit barΔ s.sampBufAge), 2,
        pos_pow_succ_of_pos hM.nonneg (by rwa [pow_one])
          (pos_det_of_twoPacketKernel_pos μ γ d (by
            dsimp only [y] at hdy ⊢; rw [hdy]
            exact twoPacketKernel_sampOnly_true_sampOnly_pos hμ hγ
              (one_le_ageLimit s.hbar s.sampSrvAge) (ageLimit_le barΔ s.sampSrvAge)
              (ageLimit_le barΔ s.sampBufAge)))⟩
  · cases hds : d (twoPacketSampOnly barΔ s.aoi s.sampSrvAge s.aoi_pos s.aoi_le s.sampSrvAge_le)
    · exact .inl ⟨ageLimit barΔ s.sampSrvAge, one_le_ageLimit s.hbar s.sampSrvAge,
        ageLimit_le barΔ s.sampSrvAge, 1, by
          rw [pow_one]; exact pos_det_of_twoPacketKernel_pos μ γ d
            (hds ▸ twoPacketKernel_sampOnly_false_empty_pos γ hμ s.aoi_pos s.aoi_le
              s.sampSrvAge_le)⟩
    · exact .inr ⟨ageLimit barΔ s.sampSrvAge, one_le_ageLimit s.hbar s.sampSrvAge,
        ageLimit_le barΔ s.sampSrvAge, 1, by
          rw [pow_one]; exact pos_det_of_twoPacketKernel_pos μ γ d
            (hds ▸ twoPacketKernel_sampOnly_true_sampOnly_pos hμ hγ s.aoi_pos s.aoi_le
              s.sampSrvAge_le)⟩

private lemma inf'_bool (f : Bool → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty f = min (f true) (f false) := by
  change (insert true ({false} : Finset Bool)).inf' _ f = min (f true) (f false)
  rw [Finset.inf'_insert (H := Finset.singleton_nonempty false), Finset.inf'_singleton]

/-! ### Section 2: Weak Accessibility & Bellman Optimality (Eq. 15 `\label{B_Eq_2}`) -/

/-- **Weak accessibility for the `2-Packet` MDP (Section IV-B `main.tex:665-666`):** for every
`1 ≤ barΔ` and nontrivial service-rate pair `IsNontrivialRatePair μ γ`, `twoPacketKernel barΔ μ γ`
is weakly accessible. -/
theorem isWeaklyAccessibleMDP_twoPacketKernel {barΔ : ℕ} (hbar : 1 ≤ barΔ) {μ γ : ℝ}
    (hpair : IsNontrivialRatePair μ γ) : IsWeaklyAccessibleMDP (twoPacketKernel barΔ μ γ) := by
  rcases isNontrivialRatePair_iff.mp hpair with ⟨hμ, hγ, _⟩
  let P := twoPacketKernel barΔ μ γ
  let M₀ := mdpPolicyTransitionMatrix P uniformPolicyMatrix
  have hP := isMDPTransitionKernel_twoPacketKernel (barΔ := barΔ) hμ hγ
  have hM₀ := isStochasticMatrix_mdpPolicyTransitionMatrix hP isStochasticMatrix_uniformPolicyMatrix
  let e1 := twoPacketEmpty barΔ 1 le_rfl hbar
  have hs0_e1 (δ : ℕ) (h1 : 1 ≤ δ) (hle : δ ≤ barΔ) :
      0 < M₀ (twoPacketSampOnly barΔ δ 0 h1 hle (Nat.zero_le _)) e1 :=
    (show twoPacketEmpty barΔ (ageLimit barΔ 0) (one_le_ageLimit (h1.trans hle) 0)
        (ageLimit_le barΔ 0) = e1 by ext <;> simp [e1, ageLimit_zero_right hbar]) ▸
      pos_uniform_of_twoPacketKernel_pos hμ hγ
        (twoPacketKernel_sampOnly_false_empty_pos γ hμ h1 hle (Nat.zero_le _))
  have h_to_e1 (s : TwoPacketState barΔ) : ∃ n : ℕ, 0 < (M₀ ^ n) s e1 := by
    rcases twoPacketState_cases s with hs | hs | hs | hs | hs | hs <;> rw [hs]
    · exact ⟨2, pos_pow_succ_of_pos hM₀.nonneg (by
        rw [pow_one]; exact pos_uniform_of_twoPacketKernel_pos hμ hγ
          (twoPacketKernel_empty_true_sampOnly_pos μ hγ s.aoi_pos s.aoi_le))
        (hs0_e1 _ (one_le_ageLimit hbar s.aoi) (ageLimit_le barΔ s.aoi))⟩
    · have hst1 : 0 < (M₀ ^ 1) (twoPacketCtrlFull barΔ s.aoi s.aoi_pos s.aoi_le)
          (twoPacketBothSrv barΔ (ageLimit barΔ s.aoi) 0 (one_le_ageLimit hbar s.aoi)
            (ageLimit_le barΔ s.aoi) (Nat.zero_le _)) := by
        rw [pow_one]; exact pos_uniform_of_twoPacketKernel_pos hμ hγ
          (twoPacketKernel_ctrlFull_bothSrv_pos μ hγ s.aoi_pos s.aoi_le false)
      have hst2 := pos_uniform_of_twoPacketKernel_pos hμ hγ
        (twoPacketKernel_bothSrv_sampOnly_pos hμ hγ (one_le_ageLimit hbar s.aoi)
          (ageLimit_le barΔ s.aoi) (Nat.zero_le _) false)
      have hst3 := hs0_e1 _ (one_le_ageLimit hbar 0) (ageLimit_le barΔ 0)
      exact ⟨3, pos_pow_succ_of_pos hM₀.nonneg (pos_pow_succ_of_pos hM₀.nonneg hst1 hst2) hst3⟩
    · exact ⟨2, pos_pow_succ_of_pos hM₀.nonneg (by
        rw [pow_one]; exact pos_uniform_of_twoPacketKernel_pos hμ hγ
          (twoPacketKernel_ctrlOnly_false_sampOnly_pos μ hγ s.aoi_pos s.aoi_le))
        (hs0_e1 _ (one_le_ageLimit hbar s.aoi) (ageLimit_le barΔ s.aoi))⟩
    · exact ⟨2, pos_pow_succ_of_pos hM₀.nonneg (by
        rw [pow_one]; exact pos_uniform_of_twoPacketKernel_pos hμ hγ
          (twoPacketKernel_bothSrv_sampOnly_pos hμ hγ s.aoi_pos s.aoi_le s.sampSrvAge_le false))
        (hs0_e1 _ (one_le_ageLimit hbar s.sampSrvAge) (ageLimit_le barΔ s.sampSrvAge))⟩
    · have hst1 : 0 < (M₀ ^ 1) (twoPacketSampFull barΔ s.aoi s.sampBufAge s.sampSrvAge
          s.aoi_pos s.aoi_le s.sampBufAge_le s.sampSrvAge_le)
          (twoPacketSampOnly barΔ (ageLimit barΔ s.sampSrvAge) (ageLimit barΔ s.sampBufAge)
            (one_le_ageLimit hbar s.sampSrvAge) (ageLimit_le barΔ s.sampSrvAge)
            (ageLimit_le barΔ s.sampBufAge)) := by
        rw [pow_one]; exact pos_uniform_of_twoPacketKernel_pos hμ hγ
          (twoPacketKernel_sampFull_sampOnly_pos γ hμ s.aoi_pos s.aoi_le s.sampBufAge_le
            s.sampSrvAge_le false)
      have hst2 := pos_uniform_of_twoPacketKernel_pos hμ hγ
        (twoPacketKernel_sampOnly_true_sampOnly_pos hμ hγ (one_le_ageLimit hbar s.sampSrvAge)
          (ageLimit_le barΔ s.sampSrvAge) (ageLimit_le barΔ s.sampBufAge))
      have hst3 := hs0_e1 (ageLimit barΔ (ageLimit barΔ s.sampBufAge))
        (one_le_ageLimit hbar _) (ageLimit_le barΔ _)
      exact ⟨3, pos_pow_succ_of_pos hM₀.nonneg (pos_pow_succ_of_pos hM₀.nonneg hst1 hst2) hst3⟩
    · exact ⟨2, pos_pow_succ_of_pos hM₀.nonneg (by
        rw [pow_one]; exact pos_uniform_of_twoPacketKernel_pos hμ hγ
          (twoPacketKernel_sampOnly_true_sampOnly_pos hμ hγ s.aoi_pos s.aoi_le s.sampSrvAge_le))
        (hs0_e1 _ (one_le_ageLimit hbar s.sampSrvAge) (ageLimit_le barΔ s.sampSrvAge))⟩
  have hU₀ : M₀.IsUnichain := (Matrix.isUnichain_iff_exists_forall_pow_pos hM₀).mpr ⟨e1, h_to_e1⟩
  have he1_mem := mem_ucc_of_forall_pow_pos2 hU₀ h_to_e1
  have h_e1_to_empty (δ : ℕ) (h1 : 1 ≤ δ) (hle : δ ≤ barΔ) :
      0 < (M₀ ^ (δ - 1)) e1 (twoPacketEmpty barΔ δ h1 hle) :=
    pow_empty_one_pos hM₀.nonneg (fun d hd1 hdle ↦ pos_uniform_of_twoPacketKernel_pos hμ hγ
      (twoPacketKernel_empty_false_pos μ γ hd1 hdle)) hbar h1 hle
  have h_empty_mem (δ : ℕ) (h1 : 1 ≤ δ) (hle : δ ≤ barΔ) :
      twoPacketEmpty barΔ δ h1 hle ∈ hU₀.uniqueClosedClass :=
    mem_ucc_of_pow_pos2 hU₀ he1_mem (h_e1_to_empty δ h1 hle)
  have h_sampOnly_mem (δ : ℕ) (h1 : 1 ≤ δ) (hle : δ ≤ barΔ) :
      twoPacketSampOnly barΔ δ 0 h1 hle (Nat.zero_le _) ∈ hU₀.uniqueClosedClass := by
    by_cases hδ1 : δ = 1
    · subst hδ1
      have hst1 : 0 < M₀ e1 (twoPacketSampOnly barΔ (ageLimit barΔ 1) 0 (one_le_ageLimit hbar 1)
          (ageLimit_le barΔ 1) (Nat.zero_le _)) :=
        pos_uniform_of_twoPacketKernel_pos hμ hγ
          (twoPacketKernel_empty_true_sampOnly_pos μ hγ le_rfl hbar)
      have heq1 : twoPacketSampOnly barΔ (ageLimit barΔ 0) 0 (one_le_ageLimit hbar 0)
          (ageLimit_le barΔ 0) (Nat.zero_le _) =
          twoPacketSampOnly barΔ 1 0 le_rfl hbar (Nat.zero_le _) := by
        ext <;> simp [ageLimit_zero_right hbar]
      have hst2 : 0 < M₀ (twoPacketSampOnly barΔ (ageLimit barΔ 1) 0 (one_le_ageLimit hbar 1)
          (ageLimit_le barΔ 1) (Nat.zero_le _))
          (twoPacketSampOnly barΔ 1 0 le_rfl hbar (Nat.zero_le _)) :=
        heq1 ▸ pos_uniform_of_twoPacketKernel_pos hμ hγ
          (twoPacketKernel_sampOnly_true_sampOnly_pos hμ hγ (one_le_ageLimit hbar 1)
            (ageLimit_le barΔ 1) (Nat.zero_le _))
      exact mem_ucc_of_pow_pos2 hU₀ he1_mem (pos_pow_succ_of_pos hM₀.nonneg (by rwa [pow_one]) hst2)
    · have h2 : 2 ≤ δ := by omega
      have heq : twoPacketSampOnly barΔ (ageLimit barΔ (δ - 1)) 0
          (one_le_ageLimit hbar (δ - 1)) (ageLimit_le barΔ (δ - 1)) (Nat.zero_le _) =
          twoPacketSampOnly barΔ δ 0 h1 hle (Nat.zero_le _) := by
        ext <;> simp [ageLimit_of_lt (by omega : δ - 1 < barΔ), Nat.sub_add_cancel h1]
      have hst := heq ▸ pos_uniform_of_twoPacketKernel_pos hμ hγ
        (twoPacketKernel_empty_true_sampOnly_pos μ hγ (by omega : 1 ≤ δ - 1)
          (by omega : δ - 1 ≤ barΔ))
      exact mem_ucc_of_pow_pos2 hU₀ (h_empty_mem (δ - 1) (by omega) (by omega))
        (by rwa [pow_one])
  refine isWeaklyAccessibleMDP_of_unichain_policy hP isStochasticMatrix_uniformPolicyMatrix
    (fun _ _ ↦ by simp [uniformPolicyMatrix_apply]) hU₀ fun d s _ ↦ ?_
  rcases reaches_empty_or_sampOnlyZero hμ hγ d s with ⟨δ, h1, hle, n, hn⟩ | ⟨δ, h1, hle, n, hn⟩
  · exact ⟨twoPacketEmpty barΔ δ h1 hle, h_empty_mem δ h1 hle, n, hn⟩
  · exact ⟨twoPacketSampOnly barΔ δ 0 h1 hle (Nat.zero_le _), h_sampOnly_mem δ h1 hle, n, hn⟩

/-- Existence of an average-cost Bellman optimality solution `(g*, h*)` for the `2-Packet` MDP
(Eq. 15 `\label{B_Eq_2}`). -/
theorem exists_isAvgBellmanSol_twoPacketKernel {barΔ : ℕ} (hbar : 1 ≤ barΔ) {μ γ : ℝ}
    (hpair : IsNontrivialRatePair μ γ) :
    ∃ (g : ℝ) (h : TwoPacketState barΔ → ℝ),
      IsAvgBellmanSol (twoPacketKernel barΔ μ γ) (twoPacketCost barΔ μ γ) g h :=
  let _ : Nonempty (TwoPacketState barΔ) := twoPacketState_nonempty hbar
  (isWeaklyAccessibleMDP_twoPacketKernel hbar hpair).exists_isAvgBellmanSol _

/-- Unique state-independent optimal average AoI `\underline{J}_{\pi^*}` for the `2-Packet` MDP. -/
noncomputable def twoPacketOptimalAvgAoI (barΔ : ℕ) (μ γ : ℝ) : ℝ := by
  classical
  exact if h : 1 ≤ barΔ ∧ IsNontrivialRatePair μ γ then
    (exists_isAvgBellmanSol_twoPacketKernel h.1 h.2).choose else 0

/-- Optimal relative value function `V^*_{\underline s}` paired with `twoPacketOptimalAvgAoI`. -/
noncomputable def twoPacketOptimalBias (barΔ : ℕ) (μ γ : ℝ) : TwoPacketState barΔ → ℝ := by
  classical
  exact if h : 1 ≤ barΔ ∧ IsNontrivialRatePair μ γ then
    (exists_isAvgBellmanSol_twoPacketKernel h.1 h.2).choose_spec.choose else 0

theorem isAvgBellmanSol_twoPacketOptimal {barΔ : ℕ} (hbar : 1 ≤ barΔ) {μ γ : ℝ}
    (hpair : IsNontrivialRatePair μ γ) :
    IsAvgBellmanSol (twoPacketKernel barΔ μ γ) (twoPacketCost barΔ μ γ)
      (twoPacketOptimalAvgAoI barΔ μ γ) (twoPacketOptimalBias barΔ μ γ) := by
  classical
  have h : 1 ≤ barΔ ∧ IsNontrivialRatePair μ γ := ⟨hbar, hpair⟩
  rw [twoPacketOptimalAvgAoI, twoPacketOptimalBias, dite_eq_left h, dite_eq_left h]
  exact (exists_isAvgBellmanSol_twoPacketKernel hbar hpair).choose_spec.choose_spec

/-- Uniqueness of the scalar `g` in any ACOE solution `(g, h)` of the `2-Packet` MDP. -/
theorem eq_twoPacketOptimalAvgAoI_of_isAvgBellmanSol {barΔ : ℕ} (hbar : 1 ≤ barΔ) {μ γ : ℝ}
    (hpair : IsNontrivialRatePair μ γ) {g : ℝ} {h : TwoPacketState barΔ → ℝ}
    (hsol : IsAvgBellmanSol (twoPacketKernel barΔ μ γ) (twoPacketCost barΔ μ γ) g h) :
    g = twoPacketOptimalAvgAoI barΔ μ γ :=
  let _ : Nonempty (TwoPacketState barΔ) := twoPacketState_nonempty hbar
  let hpair' := isNontrivialRatePair_iff.mp hpair
  eq_of_isAvgBellmanSol (isMDPTransitionKernel_twoPacketKernel hpair'.1 hpair'.2.1)
    hsol (isAvgBellmanSol_twoPacketOptimal hbar hpair)

/-- Admissible greedy deterministic rule extracted from `twoPacketOptimalBias` via
`clamp2PRule`. -/
noncomputable def twoPacketOptimalRule (barΔ : ℕ) (μ γ : ℝ) : TwoPacketState barΔ → Bool :=
  clamp2PRule (avgGreedyRule (twoPacketKernel barΔ μ γ) (twoPacketCost barΔ μ γ)
    (twoPacketOptimalBias barΔ μ γ))

theorem isAdmissible2PRule_twoPacketOptimalRule (barΔ : ℕ) (μ γ : ℝ) :
    IsAdmissible2PRule (twoPacketOptimalRule barΔ μ γ) := isAdmissible2PRule_clamp2PRule _

/-- Global state-independent optimality of `twoPacketOptimalRule` over all admissible Markov
strategies `σ` in `\Pi_{2-Packet}` for every initial state `s₀` (`(PII)` / `IsLeast`). -/
theorem twoPacketOptimalAvgAoI_isLeast {barΔ : ℕ} (hbar : 1 ≤ barΔ) {μ γ : ℝ}
    (hpair : IsNontrivialRatePair μ γ) (s₀ : TwoPacketState barΔ) :
    IsLeast ((fun σ ↦ twoPacketAvgAoI barΔ μ γ σ s₀) '' {σ | IsAdmissible2PStrategy σ})
      (twoPacketOptimalAvgAoI barΔ μ γ) := by
  have hpair' := isNontrivialRatePair_iff.mp hpair
  have hP := isMDPTransitionKernel_twoPacketKernel (barΔ := barΔ) hpair'.1 hpair'.2.1
  have hsol := isAvgBellmanSol_twoPacketOptimal hbar hpair
  let dstar := twoPacketOptimalRule barΔ μ γ
  have hπstar := (isAdmissible2PPolicy_deterministic dstar).mpr
    (isAdmissible2PRule_twoPacketOptimalRule barΔ μ γ)
  refine ⟨⟨fun _ ↦ deterministicPolicyMatrix dstar,
    by simpa only [Set.mem_ofPred_eq, isAdmissible2PStrategy_iff] using fun _ ↦ hπstar, ?_⟩, ?_⟩
  · dsimp only; rw [twoPacketAvgAoI_eq_limsup_cost hpair'.1 hpair'.2.1
      (IsMarkovStrategy.stationary (isStochasticMatrix_deterministicPolicyMatrix dstar)) s₀]
    refine limsup_cesaro_deterministic_eq_of_isAvgBellmanSol hP hsol (fun s ↦ ?_) s₀
    simp only [dstar, twoPacketOptimalRule, twoPacketCost_clamp2PRule, twoPacketKernel_clamp2PRule]
    exact avgGreedyRule_spec _ _ _ s
  · rintro _ ⟨σ, hσ, rfl⟩; dsimp only
    rw [twoPacketAvgAoI_eq_limsup_cost hpair'.1 hpair'.2.1 hσ.isMarkovStrategy s₀]
    exact le_limsup_cesaro_mdpStrategy_of_isAvgBellmanSol hP hsol hσ.isMarkovStrategy s₀

/-! ### Section 3: Optimality of Idling at `twoPacketCtrlOnly` (`main.tex:1085`) -/

/-- At every controller-busy-only state `twoPacketCtrlOnly barΔ δ`, staying idle (`a = false`) has
Bellman `Q`-value less than or equal to sending a second request (`a = true`) (`main.tex:1085`). -/
theorem twoPacketQ_ctrlOnly_false_le_true {barΔ : ℕ} {μ γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {g : ℝ} {h : TwoPacketState barΔ → ℝ}
    (hsol : IsAvgBellmanSol (twoPacketKernel barΔ μ γ) (twoPacketCost barΔ μ γ) g h)
    {δ : ℕ} (h1 : 1 ≤ δ) (hle : δ ≤ barΔ) :
    twoPacketCost barΔ μ γ (twoPacketCtrlOnly barΔ δ h1 hle) false +
      ∑ s', twoPacketKernel barΔ μ γ (twoPacketCtrlOnly barΔ δ h1 hle) false s' * h s' ≤
    twoPacketCost barΔ μ γ (twoPacketCtrlOnly barΔ δ h1 hle) true +
      ∑ s', twoPacketKernel barΔ μ γ (twoPacketCtrlOnly barΔ δ h1 hle) true s' * h s' := by
  have h1' := one_le_ageLimit (h1.trans hle) δ
  have hl' := ageLimit_le barΔ δ
  let d' := ageLimit barΔ δ
  have hsol_inf := (isAvgBellmanSol_iff _ _ _ _).mp hsol
  have hs_le : h (twoPacketSampOnly barΔ d' 0 h1' hl' (Nat.zero_le _)) ≤
      h (twoPacketBothSrv barΔ d' 0 h1' hl' (Nat.zero_le _)) := by
    have h_so := hsol.le_action (twoPacketSampOnly barΔ d' 0 h1' hl' (Nat.zero_le _)) true
    have h_bs := hsol_inf (twoPacketBothSrv barΔ d' 0 h1' hl' (Nat.zero_le _))
    rw [inf'_bool] at h_bs
    have hbs_eq : g + h (twoPacketBothSrv barΔ d' 0 h1' hl' (Nat.zero_le _)) =
        twoPacketCost barΔ μ γ (twoPacketBothSrv barΔ d' 0 h1' hl' (Nat.zero_le _)) false +
          ∑ s', twoPacketKernel barΔ μ γ (twoPacketBothSrv barΔ d' 0 h1' hl' (Nat.zero_le _))
            false s' * h s' := by
      have hid : twoPacketCost barΔ μ γ (twoPacketBothSrv barΔ d' 0 h1' hl' (Nat.zero_le _)) true +
            ∑ s', twoPacketKernel barΔ μ γ (twoPacketBothSrv barΔ d' 0 h1' hl' (Nat.zero_le _))
              true s' * h s' =
          twoPacketCost barΔ μ γ (twoPacketBothSrv barΔ d' 0 h1' hl' (Nat.zero_le _)) false +
            ∑ s', twoPacketKernel barΔ μ γ (twoPacketBothSrv barΔ d' 0 h1' hl' (Nat.zero_le _))
              false s' * h s' := by simp [twoPacketCost_bothSrv, sum_twoPacketKernel_bothSrv]
      rw [hid, min_self] at h_bs; exact h_bs
    have hq_eq : twoPacketCost barΔ μ γ (twoPacketSampOnly barΔ d' 0 h1' hl' (Nat.zero_le _))
          true +
          ∑ s', twoPacketKernel barΔ μ γ (twoPacketSampOnly barΔ d' 0 h1' hl' (Nat.zero_le _))
            true s' * h s' =
        twoPacketCost barΔ μ γ (twoPacketBothSrv barΔ d' 0 h1' hl' (Nat.zero_le _)) false +
          ∑ s', twoPacketKernel barΔ μ γ (twoPacketBothSrv barΔ d' 0 h1' hl' (Nat.zero_le _))
            false s' * h s' := by
      simp [twoPacketCost_sampOnly, twoPacketCost_bothSrv, sum_twoPacketKernel_sampOnly_true,
        sum_twoPacketKernel_bothSrv]; ring
    linarith
  have hc_le : h (twoPacketCtrlOnly barΔ d' h1' hl') ≤ h (twoPacketCtrlFull barΔ d' h1' hl') := by
    have h_co := hsol.le_action (twoPacketCtrlOnly barΔ d' h1' hl') true
    have h_cf := hsol_inf (twoPacketCtrlFull barΔ d' h1' hl')
    rw [inf'_bool] at h_cf
    have hcf_eq : g + h (twoPacketCtrlFull barΔ d' h1' hl') =
        twoPacketCost barΔ μ γ (twoPacketCtrlFull barΔ d' h1' hl') false +
          ∑ s', twoPacketKernel barΔ μ γ (twoPacketCtrlFull barΔ d' h1' hl') false s' * h s' := by
      simpa [twoPacketCost_ctrlFull, sum_twoPacketKernel_ctrlFull] using h_cf
    have hq_eq : twoPacketCost barΔ μ γ (twoPacketCtrlOnly barΔ d' h1' hl') true +
          ∑ s', twoPacketKernel barΔ μ γ (twoPacketCtrlOnly barΔ d' h1' hl') true s' * h s' =
        twoPacketCost barΔ μ γ (twoPacketCtrlFull barΔ d' h1' hl') false +
          ∑ s', twoPacketKernel barΔ μ γ (twoPacketCtrlFull barΔ d' h1' hl') false s' * h s' := by
      simp [twoPacketCost_ctrlOnly, twoPacketCost_ctrlFull, sum_twoPacketKernel_ctrlOnly_true,
        sum_twoPacketKernel_ctrlFull]
    linarith
  simp only [twoPacketCost_ctrlOnly, sum_twoPacketKernel_ctrlOnly_false,
    sum_twoPacketKernel_ctrlOnly_true]
  nlinarith [sub_nonneg.mpr hγ₁]

/-- There exists an admissible Bellman-optimal deterministic rule `d` for the `2-Packet` MDP that
always stays idle (`d s = false`) on every state `(δ, 0, 1, 0, 0, ★, ★)` (`main.tex:1085`). -/
theorem exists_optimalRule_twoPacketCtrlOnly_false {barΔ : ℕ} (hbar : 1 ≤ barΔ) {μ γ : ℝ}
    (hpair : IsNontrivialRatePair μ γ) :
    ∃ d : TwoPacketState barΔ → Bool, IsAdmissible2PRule d ∧
      (∀ s, twoPacketOptimalAvgAoI barΔ μ γ + twoPacketOptimalBias barΔ μ γ s =
        twoPacketCost barΔ μ γ s (d s) + ∑ s', twoPacketKernel barΔ μ γ s (d s) s' *
          twoPacketOptimalBias barΔ μ γ s') ∧
      (∀ (δ : ℕ) (h1 : 1 ≤ δ) (hle : δ ≤ barΔ), d (twoPacketCtrlOnly barΔ δ h1 hle) = false) := by
  have hγ := (isNontrivialRatePair_iff.mp hpair).2.1
  have hsol := isAvgBellmanSol_twoPacketOptimal hbar hpair
  have hsol_inf := (isAvgBellmanSol_iff _ _ _ _).mp hsol
  let d₀ := twoPacketOptimalRule barΔ μ γ
  let d : TwoPacketState barΔ → Bool := fun s ↦
    if s.ctrlBuf = false ∧ s.ctrlSrv = true ∧ s.sampBuf = false ∧ s.sampSrv = false
    then false else d₀ s
  refine ⟨d, isAdmissible2PRule_iff.mpr fun s hs ↦ ?_, fun s ↦ ?_, fun δ h1 hle ↦ ?_⟩
  · dsimp only [d]
    split_ifs with hc
    · rfl
    · exact isAdmissible2PRule_iff.mp
        (isAdmissible2PRule_twoPacketOptimalRule barΔ μ γ) s hs
  · dsimp only [d]
    split_ifs with hc
    · have hsc : s = twoPacketCtrlOnly barΔ s.aoi s.aoi_pos s.aoi_le := by
        ext <;> simp [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, s.sampBufAge_zero hc.2.2.1,
          s.sampSrvAge_zero hc.2.2.2]
      rw [hsc]
      have hle_t := twoPacketQ_ctrlOnly_false_le_true hγ.pos.le hγ.le_one hsol s.aoi_pos s.aoi_le
      have h_inf := hsol_inf (twoPacketCtrlOnly barΔ s.aoi s.aoi_pos s.aoi_le)
      rw [inf'_bool, min_comm, min_eq_left hle_t] at h_inf
      exact h_inf
    · simp only [d₀, twoPacketOptimalRule, twoPacketCost_clamp2PRule, twoPacketKernel_clamp2PRule]
      exact (hsol_inf s).trans (avgGreedyRule_spec _ _ _ s).symm
  · dsimp only [d]; simp [twoPacketCtrlOnly_ctrlBuf, twoPacketCtrlOnly_ctrlSrv,
      twoPacketCtrlOnly_sampBuf, twoPacketCtrlOnly_sampSrv]

/-! ### Section 4: Global RVI Convergence (`\label{B_Eq_2}`, Algorithm 1) -/

private lemma optimalAvgAoI_lt_bar {barΔ : ℕ} (hbar : 2 ≤ barΔ) {μ γ : ℝ}
    (hpair : IsNontrivialRatePair μ γ) :
    twoPacketOptimalAvgAoI barΔ μ γ < (barΔ : ℝ) := by
  rcases isNontrivialRatePair_iff.mp hpair with ⟨hμ, hγ, _⟩
  have hbar1 : 1 ≤ barΔ := by omega
  let P := twoPacketKernel barΔ μ γ; let c := twoPacketCost barΔ μ γ
  let dZW : TwoPacketState barΔ → Bool := fun s ↦ s.canSend
  let πZW := deterministicPolicyMatrix dZW
  let MZW := mdpPolicyTransitionMatrix P πZW
  have hP := isMDPTransitionKernel_twoPacketKernel (barΔ := barΔ) hμ hγ
  have hπZW := isStochasticMatrix_deterministicPolicyMatrix dZW
  have hMZW := isStochasticMatrix_mdpPolicyTransitionMatrix hP hπZW
  let s0 := twoPacketSampOnly barΔ 1 0 le_rfl hbar1 (Nat.zero_le _)
  have h_all_to_s0 (s : TwoPacketState barΔ) : ∃ n : ℕ, 0 < (MZW ^ n) s s0 := by
    have hso_s0 (δ : ℕ) (h1 : 1 ≤ δ) (hle : δ ≤ barΔ) :
        0 < MZW (twoPacketSampOnly barΔ δ 0 h1 hle (Nat.zero_le _)) s0 := by
      have heq : twoPacketSampOnly barΔ (ageLimit barΔ 0) 0 (one_le_ageLimit hbar1 0)
          (ageLimit_le barΔ 0) (Nat.zero_le _) = s0 := by
        ext <;> simp [s0, ageLimit_zero_right hbar1]
      exact heq ▸ pos_det_of_twoPacketKernel_pos μ γ dZW (by
        rw [show dZW (twoPacketSampOnly barΔ δ 0 h1 hle (Nat.zero_le _)) = true from
          twoPacketSampOnly_canSend]
        exact twoPacketKernel_sampOnly_true_sampOnly_pos hμ hγ h1 hle (Nat.zero_le _))
    rcases reaches_empty_or_sampOnlyZero hμ hγ dZW s with ⟨δ, h1, hle, n, hn⟩ | ⟨δ, h1, hle, n, hn⟩
    · have hst1 := pos_det_of_twoPacketKernel_pos μ γ dZW (by
        rw [show dZW (twoPacketEmpty barΔ δ h1 hle) = true from twoPacketEmpty_canSend]
        exact twoPacketKernel_empty_true_sampOnly_pos μ hγ h1 hle)
      have hst2 := hso_s0 _ (one_le_ageLimit hbar1 δ) (ageLimit_le barΔ δ)
      exact ⟨n + 2, pos_pow_succ_of_pos hMZW.nonneg (pos_pow_succ_of_pos hMZW.nonneg hn hst1) hst2⟩
    · exact ⟨n + 1, pos_pow_succ_of_pos hMZW.nonneg hn (hso_s0 δ h1 hle)⟩
  have hU_ZW : MZW.IsUnichain :=
    (Matrix.isUnichain_iff_exists_forall_pow_pos hMZW).mpr ⟨s0, h_all_to_s0⟩
  have hs0_mem := mem_ucc_of_forall_pow_pos2 hU_ZW h_all_to_s0
  have hcost_le (s : TwoPacketState barΔ) : c s (dZW s) ≤ (barΔ : ℝ) := by
    have ha (d : ℕ) : (ageLimit barΔ d : ℝ) ≤ (barΔ : ℝ) := by exact_mod_cast ageLimit_le barΔ d
    have hμ0 := hμ.pos.le; have hμ1 := hμ.sub_nonneg
    rcases twoPacketState_cases s with hs | hs | hs | hs | hs | hs <;> rw [hs]
    · simp only [c, twoPacketCost_empty]; exact ha s.aoi
    · simp only [c, twoPacketCost_ctrlFull]; exact ha s.aoi
    · simp only [c, twoPacketCost_ctrlOnly]; exact ha s.aoi
    · simp only [c, twoPacketCost_bothSrv]; nlinarith [ha s.aoi, ha s.sampSrvAge]
    · simp only [c, twoPacketCost_sampFull]; nlinarith [ha s.aoi, ha s.sampSrvAge]
    · simp only [c, twoPacketCost_sampOnly]; nlinarith [ha s.aoi, ha s.sampSrvAge]
  have havg_lt : policyAverageCost c hU_ZW < (barΔ : ℝ) := by
    rw [policyAverageCost_deterministic,
      show (barΔ : ℝ) = ∑ s : TwoPacketState barΔ, policyStationary hU_ZW s * (barΔ : ℝ) by
        rw [← Finset.sum_mul, (isProbDist_policyStationary hU_ZW).sum_eq_one, one_mul]]
    refine Finset.sum_lt_sum (fun s _ ↦ mul_le_mul_of_nonneg_left (hcost_le s)
      ((isProbDist_policyStationary hU_ZW).nonneg s)) ⟨s0, Finset.mem_univ s0, ?_⟩
    have hc0 : c s0 (dZW s0) = 2 - μ := by
      simp only [c, s0, twoPacketCost_sampOnly, ageLimit_of_lt (by omega : 1 < barΔ),
        ageLimit_zero_right hbar1]
      norm_num; ring
    exact mul_lt_mul_of_pos_left (by
      rw [hc0]; have : (2 : ℝ) ≤ (barΔ : ℝ) := by exact_mod_cast hbar
      linarith [hμ.pos]) ((policyStationary_pos_iff_mem_uniqueClosedClass hU_ZW s0).mpr hs0_mem)
  have hle := le_limsup_cesaro_mdpStrategy_of_isAvgBellmanSol hP
    (isAvgBellmanSol_twoPacketOptimal hbar1 hpair) (IsMarkovStrategy.stationary hπZW) s0
  have hlim := (tendsto_cesaro_strategy_stationary_policyAverageCost c hU_ZW s0).limsup_eq
  linarith

private lemma greedy_empty_bar_true {barΔ : ℕ} (hbar : 2 ≤ barΔ) {μ γ : ℝ}
    (hpair : IsNontrivialRatePair μ γ) {d : TwoPacketState barΔ → Bool}
    (hd : ∀ s, twoPacketOptimalAvgAoI barΔ μ γ + twoPacketOptimalBias barΔ μ γ s =
      twoPacketCost barΔ μ γ s (d s) + ∑ s', twoPacketKernel barΔ μ γ s (d s) s' *
        twoPacketOptimalBias barΔ μ γ s') :
    d (twoPacketEmpty barΔ barΔ (by omega) le_rfl) = true := by
  let ebar := twoPacketEmpty barΔ barΔ (by omega) le_rfl
  by_contra hfalse
  have hdf : d ebar = false := Bool.eq_false_iff.mpr hfalse
  have hde := hd ebar
  have hsum : ∑ s', twoPacketKernel barΔ μ γ ebar false s' *
      twoPacketOptimalBias barΔ μ γ s' = twoPacketOptimalBias barΔ μ γ ebar := by
    have heq : twoPacketEmpty barΔ (ageLimit barΔ barΔ) (one_le_ageLimit (by omega) barΔ)
        (ageLimit_le barΔ barΔ) = ebar := by ext <;> simp [ebar]
    simpa only [ebar, heq] using sum_twoPacketKernel_empty_false (b := barΔ) (d := barΔ) μ γ
      (twoPacketOptimalBias barΔ μ γ) (h1 := by omega) (hl := le_rfl)
  have hc : twoPacketCost barΔ μ γ ebar false = (barΔ : ℝ) := by simp [ebar, twoPacketCost_empty]
  rw [hdf, hc, hsum] at hde
  linarith [optimalAvgAoI_lt_bar hbar hpair]

private lemma det_unichain_mu_lt_one {barΔ : ℕ} (hbar : 2 ≤ barΔ) {μ γ : ℝ} (hμlt : μ < 1)
    (hμ : IsServiceRate μ) (hγ : IsServiceRate γ) {d : TwoPacketState barΔ → Bool}
    (hdeb : d (twoPacketEmpty barΔ barΔ (by omega) le_rfl) = true) :
    let M := mdpPolicyTransitionMatrix (twoPacketKernel barΔ μ γ) (deterministicPolicyMatrix d)
    ∃ hU : M.IsUnichain, ∃ z ∈ hU.uniqueClosedClass, 0 < M z z := by
  let M := mdpPolicyTransitionMatrix (twoPacketKernel barΔ μ γ) (deterministicPolicyMatrix d)
  have hbar1 : 1 ≤ barΔ := by omega
  have hM := isStochasticMatrix_mdpPolicyTransitionMatrix
    (isMDPTransitionKernel_twoPacketKernel (barΔ := barΔ) hμ hγ)
    (isStochasticMatrix_deterministicPolicyMatrix d)
  let ebar := twoPacketEmpty barΔ barΔ hbar1 le_rfl
  let sbar := twoPacketSampFull barΔ barΔ barΔ barΔ hbar1 le_rfl le_rfl le_rfl
  let s_so := twoPacketSampOnly barΔ barΔ barΔ hbar1 le_rfl le_rfl
  have hsbar_chain (d0 u0 Δ0 : ℕ) (h1 : 1 ≤ d0) (hl : d0 ≤ barΔ) (hu : u0 ≤ barΔ)
      (hs : Δ0 ≤ barΔ) :
      0 < (M ^ barΔ) (twoPacketSampFull barΔ d0 u0 Δ0 h1 hl hu hs) sbar :=
    pow_sampFull_bar_pos hM.nonneg (fun δ Δb Δs hd1 hdl hbu hsu ↦
      pos_det_of_twoPacketKernel_pos μ γ d
        (twoPacketKernel_sampFull_sampFull_pos γ hμlt hμ.pos.le hd1 hdl hbu hsu _))
      h1 hl hu hs
  have hsbar_s_so : 0 < M sbar s_so := by
    have heq : twoPacketSampOnly barΔ (ageLimit barΔ barΔ) (ageLimit barΔ barΔ)
        (one_le_ageLimit hbar1 barΔ) (ageLimit_le barΔ barΔ) (ageLimit_le barΔ barΔ) = s_so := by
      ext <;> simp [s_so]
    exact heq ▸ pos_det_of_twoPacketKernel_pos μ γ d
      (twoPacketKernel_sampFull_sampOnly_pos γ hμ hbar1 le_rfl le_rfl le_rfl (d sbar))
  have hsbar_sbar : 0 < M sbar sbar := by
    have heq : twoPacketSampFull barΔ (ageLimit barΔ barΔ) (ageLimit barΔ barΔ)
        (ageLimit barΔ barΔ) (one_le_ageLimit hbar1 barΔ) (ageLimit_le barΔ barΔ)
        (ageLimit_le barΔ barΔ) (ageLimit_le barΔ barΔ) = sbar := by
      ext <;> simp [sbar]
    have h := pos_det_of_twoPacketKernel_pos μ γ d
      (twoPacketKernel_sampFull_sampFull_pos γ hμlt hμ.pos.le hbar1 le_rfl le_rfl le_rfl (d sbar))
    rwa [heq] at h
  have hso_true_reaches (d0 Δ0 : ℕ) (h1 : 1 ≤ d0) (hl : d0 ≤ barΔ) (hs : Δ0 ≤ barΔ)
      (hdt : d (twoPacketSampOnly barΔ d0 Δ0 h1 hl hs) = true) :
      ∃ n : ℕ, 0 < (M ^ n) (twoPacketSampOnly barΔ d0 Δ0 h1 hl hs) s_so :=
    ⟨1 + barΔ + 1, pos_pow_succ_of_pos hM.nonneg (pos_pow_add2 hM
      (by rw [pow_one]; exact pos_det_of_twoPacketKernel_pos μ γ d (by
        rw [hdt]; exact twoPacketKernel_sampOnly_true_sampFull_pos hμlt hμ.pos.le hγ h1 hl hs))
      (hsbar_chain _ 0 _ (one_le_ageLimit hbar1 d0) (ageLimit_le barΔ d0) (Nat.zero_le _)
        (ageLimit_le barΔ Δ0))) hsbar_s_so⟩
  have hso_all_reaches (d0 Δ0 : ℕ) (h1 : 1 ≤ d0) (hl : d0 ≤ barΔ) (hs : Δ0 ≤ barΔ) :
      ∃ n : ℕ, 0 < (M ^ n) (twoPacketSampOnly barΔ d0 Δ0 h1 hl hs) s_so := by
    let F : ℕ → TwoPacketState barΔ := fun k ↦
      twoPacketSampOnly barΔ ((ageLimit barΔ)^[k] d0) ((ageLimit barΔ)^[k] Δ0)
        (by rw [ageLimit_iterate_eq2 _ _ _ hl]; exact le_min (by omega) hbar1)
        (by rw [ageLimit_iterate_eq2 _ _ _ hl]; exact min_le_right _ _)
        (by rw [ageLimit_iterate_eq2 _ _ _ hs]; exact min_le_right _ _)
    have hF0 : F 0 = twoPacketSampOnly barΔ d0 Δ0 h1 hl hs := by ext <;> simp [F]
    have hFbar : F barΔ = s_so := by ext <;> simp [F, s_so, ageLimit_iterate_eq2, hl, hs]
    by_cases hex : ∃ k < barΔ, d (F k) = true
    · let kmin := Nat.find hex
      have hkmin_spec := Nat.find_spec hex
      have hfalse_lt (j : ℕ) (hj : j < kmin) : d (F j) = false := by
        have hnot := Nat.find_min hex hj
        cases hx : d (F j) <;> [rfl; exact absurd ⟨hkmin_spec.1.trans' hj, hx⟩ hnot]
      have hreach_kmin : 0 < (M ^ kmin) (F 0) (F kmin) := by
        have hstep (j : ℕ) (hj : j < kmin) : 0 < M (F j) (F (j + 1)) := by
          have heq : twoPacketSampOnly barΔ (ageLimit barΔ (F j).aoi)
              (ageLimit barΔ (F j).sampSrvAge) (one_le_ageLimit hbar1 _) (ageLimit_le barΔ _)
              (ageLimit_le barΔ _) = F (j + 1) := by
            ext <;> simp [F, Function.iterate_succ_apply']
          exact heq ▸ pos_det_of_twoPacketKernel_pos μ γ d (by
            rw [hfalse_lt j hj, twoPacketKernel_sampOnly_false]
            exact add_pos_of_pos_of_nonneg (by simp [F, sub_pos.mpr hμlt])
              (by split_ifs <;> linarith [hμ.pos]))
        have hreach : ∀ m ≤ kmin, 0 < (M ^ m) (F 0) (F m) := by
          intro m; induction m with
          | zero =>
            intro _; rw [pow_zero, Matrix.one_apply_eq]; exact zero_lt_one
          | succ m ih =>
            intro hm
            exact pos_pow_succ_of_pos (M := M) hM.nonneg (ih (by omega)) (hstep m (by omega))
        exact hreach kmin le_rfl
      obtain ⟨n, hn⟩ := hso_true_reaches ((ageLimit barΔ)^[kmin] d0) ((ageLimit barΔ)^[kmin] Δ0)
        (by rw [ageLimit_iterate_eq2 _ _ _ hl]; exact le_min (by omega) hbar1)
        (by rw [ageLimit_iterate_eq2 _ _ _ hl]; exact min_le_right _ _)
        (by rw [ageLimit_iterate_eq2 _ _ _ hs]; exact min_le_right _ _) hkmin_spec.2
      exact ⟨kmin + n, hF0 ▸ pos_pow_add2 hM hreach_kmin hn⟩
    · have hfalse_all (j : ℕ) (hj : j < barΔ) : d (F j) = false :=
        Bool.eq_false_iff.mpr fun hx ↦ hex ⟨j, hj, hx⟩
      have hreach_bar : ∀ k ≤ barΔ, 0 < (M ^ k) (F 0) (F k) := fun k ↦ by
        induction k with
        | zero => intro _; simp
        | succ m ih =>
          intro hm
          have heq : twoPacketSampOnly barΔ (ageLimit barΔ (F m).aoi)
              (ageLimit barΔ (F m).sampSrvAge) (one_le_ageLimit hbar1 _) (ageLimit_le barΔ _)
              (ageLimit_le barΔ _) = F (m + 1) := by
            ext <;> simp [F, Function.iterate_succ_apply']
          have hst : 0 < M (F m) (F (m + 1)) := heq ▸ pos_det_of_twoPacketKernel_pos μ γ d (by
            rw [hfalse_all m (by omega), twoPacketKernel_sampOnly_false]
            exact add_pos_of_pos_of_nonneg (by simp [F, sub_pos.mpr hμlt])
              (by split_ifs <;> linarith [hμ.pos]))
          exact pos_pow_succ_of_pos hM.nonneg (ih (by omega)) hst
      exact ⟨barΔ, hF0 ▸ hFbar ▸ hreach_bar barΔ le_rfl⟩
  have h_empty_reaches (δ : ℕ) (h1 : 1 ≤ δ) (hle : δ ≤ barΔ) :
      ∃ n : ℕ, 0 < (M ^ n) (twoPacketEmpty barΔ δ h1 hle) s_so := by
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' hle
    induction r generalizing δ with
    | zero =>
      have heq : twoPacketEmpty barΔ δ h1 hle = ebar := by ext <;> simp [ebar]; omega
      rw [heq]
      obtain ⟨n, hn⟩ := hso_all_reaches (ageLimit barΔ barΔ) 0 (one_le_ageLimit hbar1 barΔ)
        (ageLimit_le barΔ barΔ) (Nat.zero_le _)
      exact ⟨1 + n, pos_pow_add2 hM (by
        rw [pow_one]; exact pos_det_of_twoPacketKernel_pos μ γ d
          (hdeb ▸ twoPacketKernel_empty_true_sampOnly_pos μ hγ hbar1 le_rfl)) hn⟩
    | succ r ih =>
      by_cases hdt : d (twoPacketEmpty barΔ δ h1 hle) = true
      · obtain ⟨n, hn⟩ := hso_all_reaches (ageLimit barΔ δ) 0 (one_le_ageLimit hbar1 δ)
          (ageLimit_le barΔ δ) (Nat.zero_le _)
        exact ⟨1 + n, pos_pow_add2 hM (by
          rw [pow_one]; exact pos_det_of_twoPacketKernel_pos μ γ d
            (hdt ▸ twoPacketKernel_empty_true_sampOnly_pos μ hγ h1 hle)) hn⟩
      · have hdf : d (twoPacketEmpty barΔ δ h1 hle) = false := Bool.eq_false_iff.mpr hdt
        have heq : twoPacketEmpty barΔ (ageLimit barΔ δ) (one_le_ageLimit hbar1 δ)
            (ageLimit_le barΔ δ) = twoPacketEmpty barΔ (δ + 1) (by omega) (by omega) := by
          ext <;> simp [ageLimit_of_lt (by omega : δ < barΔ)]
        obtain ⟨n, hn⟩ := ih (δ + 1) (by omega) (by omega) (by omega)
        exact ⟨1 + n, pos_pow_add2 hM (by
          rw [pow_one]; exact heq ▸ pos_det_of_twoPacketKernel_pos μ γ d
            (hdf ▸ twoPacketKernel_empty_false_pos μ γ h1 hle)) hn⟩
  have h_all_s_so (s : TwoPacketState barΔ) : ∃ n : ℕ, 0 < (M ^ n) s s_so := by
    rcases reaches_empty_or_sampOnlyZero hμ hγ d s with ⟨δ, h1, hle, n, hn⟩ | ⟨δ, h1, hle, n, hn⟩
    · obtain ⟨m, hm⟩ := h_empty_reaches δ h1 hle; exact ⟨n + m, pos_pow_add2 hM hn hm⟩
    · obtain ⟨m, hm⟩ := hso_all_reaches δ 0 h1 hle (Nat.zero_le _)
      exact ⟨n + m, pos_pow_add2 hM hn hm⟩
  have hU : M.IsUnichain := (Matrix.isUnichain_iff_exists_forall_pow_pos hM).mpr ⟨s_so, h_all_s_so⟩
  have hs_so_mem := mem_ucc_of_forall_pow_pos2 hU h_all_s_so
  by_cases hds : d s_so = false
  · have hloop : 0 < M s_so s_so := by
      have heq : twoPacketSampOnly barΔ (ageLimit barΔ barΔ) (ageLimit barΔ barΔ)
          (one_le_ageLimit hbar1 barΔ) (ageLimit_le barΔ barΔ) (ageLimit_le barΔ barΔ) = s_so := by
        ext <;> simp [s_so]
      exact heq ▸ pos_det_of_twoPacketKernel_pos μ γ d (by
        rw [heq, hds, twoPacketKernel_sampOnly_false]
        exact add_pos_of_pos_of_nonneg (by simp [s_so, sub_pos.mpr hμlt])
          (by split_ifs <;> linarith [hμ.pos]))
    exact ⟨hU, s_so, hs_so_mem, hloop⟩
  · have hdt : d s_so = true := Bool.eq_true_of_not_eq_false hds
    have h_so_to_sbar : 0 < (M ^ (1 + barΔ)) s_so sbar := pos_pow_add2 hM (by
      rw [pow_one]; exact pos_det_of_twoPacketKernel_pos μ γ d
        (hdt ▸ twoPacketKernel_sampOnly_true_sampFull_pos hμlt hμ.pos.le hγ hbar1 le_rfl le_rfl))
      (hsbar_chain (ageLimit barΔ barΔ) 0 (ageLimit barΔ barΔ) (one_le_ageLimit hbar1 barΔ)
        (ageLimit_le barΔ barΔ) (Nat.zero_le _) (ageLimit_le barΔ barΔ))
    exact ⟨hU, sbar, mem_ucc_of_pow_pos2 hU hs_so_mem h_so_to_sbar, hsbar_sbar⟩

private lemma one_lt_optimalAvgAoI_mu_one {barΔ : ℕ} (hbar : 2 ≤ barΔ) {γ : ℝ}
    (hγ : IsServiceRate γ) (hγlt : γ < 1) :
    1 < twoPacketOptimalAvgAoI barΔ 1 γ := by
  have hbar1 : 1 ≤ barΔ := by omega
  have hpair : IsNontrivialRatePair 1 γ :=
    isNontrivialRatePair_iff.mpr ⟨by simp, hγ, by simp [hγlt.ne]⟩
  let g := twoPacketOptimalAvgAoI barΔ 1 γ
  let h := twoPacketOptimalBias barΔ 1 γ
  let d := twoPacketOptimalRule barΔ 1 γ
  have hd (s : TwoPacketState barΔ) : g + h s = twoPacketCost barΔ 1 γ s (d s) +
      ∑ s', twoPacketKernel barΔ 1 γ s (d s) s' * h s' := by
    simp only [d, twoPacketOptimalRule, twoPacketCost_clamp2PRule, twoPacketKernel_clamp2PRule]
    exact ((isAvgBellmanSol_iff _ _ _ _).mp
      (isAvgBellmanSol_twoPacketOptimal hbar1 hpair) s).trans (avgGreedyRule_spec _ _ _ s).symm
  have hmu1 : IsServiceRate (1 : ℝ) := by simp
  have hP := isMDPTransitionKernel_twoPacketKernel (barΔ := barΔ) hmu1 hγ
  have hcost_ge_one (s : TwoPacketState barΔ) (a : Bool) : 1 ≤ twoPacketCost barΔ 1 γ s a := by
    rw [twoPacketCost_apply]
    refine (hP.sum_eq_one s a).symm.trans_le (Finset.sum_le_sum fun s' _ ↦ ?_)
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (Nat.one_le_cast.mpr s'.aoi_pos)
      (hP.nonneg s a s')
  by_contra hle; push Not at hle
  let _ : Nonempty (TwoPacketState barΔ) := twoPacketState_nonempty hbar1
  obtain ⟨s₀, _, hs₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty h
  have hmin (u : TwoPacketState barΔ) : h s₀ ≤ h u := hs₀ ▸ Finset.inf'_le h (Finset.mem_univ u)
  have hmin_prop (u : TwoPacketState barΔ) (hu : h u ≤ h s₀) :
      twoPacketCost barΔ 1 γ u (d u) = 1 ∧
      ∀ v : TwoPacketState barΔ, 0 < twoPacketKernel barΔ 1 γ u (d u) v → h v ≤ h s₀ := by
    have hdu := hd u
    have hsum_ge : h s₀ ≤ ∑ v, twoPacketKernel barΔ 1 γ u (d u) v * h v := by
      rw [show h s₀ = ∑ v, twoPacketKernel barΔ 1 γ u (d u) v * h s₀ by
        rw [← Finset.sum_mul, hP.sum_eq_one u (d u), one_mul]]
      exact Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left (hmin v) (hP.nonneg u (d u) v)
    have hcost1 : twoPacketCost barΔ 1 γ u (d u) = 1 :=
      le_antisymm (by linarith) (hcost_ge_one u (d u))
    have hsum_eq : ∑ v, twoPacketKernel barΔ 1 γ u (d u) v * (h v - h s₀) = 0 := by
      have hid : ∑ v, twoPacketKernel barΔ 1 γ u (d u) v * (h v - h s₀) =
          (∑ v, twoPacketKernel barΔ 1 γ u (d u) v * h v) - h s₀ := by
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hP.sum_eq_one u (d u),
          one_mul]
      linarith [hcost_ge_one u (d u)]
    refine ⟨hcost1, fun v hv ↦ ?_⟩
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun w _ ↦
      mul_nonneg (hP.nonneg u (d u) w) (sub_nonneg.mpr (hmin w))).mp hsum_eq v (Finset.mem_univ v)
    linarith [(mul_eq_zero.mp hterm).resolve_left hv.ne']
  have hbad_next {u v : TwoPacketState barΔ} (hu : h u ≤ h s₀)
      (huv : 0 < twoPacketKernel barΔ 1 γ u (d u) v) (hcv : 1 < twoPacketCost barΔ 1 γ v (d v)) :
      False := by linarith [(hmin_prop _ ((hmin_prop u hu).2 v huv)).1]
  have ⟨hc0, _⟩ := hmin_prop s₀ le_rfl
  rcases twoPacketState_cases s₀ with hs | hs | hs | hs | hs | hs <;> rw [hs] at hc0
  · simp only [twoPacketCost_empty] at hc0
    have : (2 : ℝ) ≤ (ageLimit barΔ s₀.aoi : ℝ) := by
      exact_mod_cast (by have := s₀.aoi_pos; rw [ageLimit_def]; omega : 2 ≤ ageLimit barΔ s₀.aoi)
    linarith
  · simp only [twoPacketCost_ctrlFull] at hc0
    have : (2 : ℝ) ≤ (ageLimit barΔ s₀.aoi : ℝ) := by
      exact_mod_cast (by have := s₀.aoi_pos; rw [ageLimit_def]; omega : 2 ≤ ageLimit barΔ s₀.aoi)
    linarith
  · simp only [twoPacketCost_ctrlOnly] at hc0
    have : (2 : ℝ) ≤ (ageLimit barΔ s₀.aoi : ℝ) := by
      exact_mod_cast (by have := s₀.aoi_pos; rw [ageLimit_def]; omega : 2 ≤ ageLimit barΔ s₀.aoi)
    linarith
  · let v := twoPacketCtrlOnly barΔ (ageLimit barΔ s₀.sampSrvAge)
        (one_le_ageLimit hbar1 s₀.sampSrvAge) (ageLimit_le barΔ s₀.sampSrvAge)
    have hpos : 0 < twoPacketKernel barΔ 1 γ s₀ (d s₀) v := by
      dsimp only [v]; rw [hs, twoPacketKernel_bothSrv]; simp only [twoPacketBothSrv_sampSrvAge,
        ↓reduceIte]
      have h3 : 0 < (1 - γ) * 1 := by linarith [sub_pos.mpr hγlt]
      exact add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (add_nonneg
        (by split_ifs <;> linarith [hγ.sub_nonneg]) (by split_ifs <;> linarith)) h3)
        (by split_ifs <;> linarith [hγ.pos])
    have hc_co : 1 < twoPacketCost barΔ 1 γ v (d v) := by
      dsimp only [v]; simp only [twoPacketCost_ctrlOnly]; exact_mod_cast
        (by have := one_le_ageLimit hbar1 s₀.sampSrvAge; rw [ageLimit_def]; omega :
          1 < ageLimit barΔ (ageLimit barΔ s₀.sampSrvAge))
    exact hbad_next le_rfl hpos hc_co
  · let v := twoPacketSampOnly barΔ (ageLimit barΔ s₀.sampSrvAge) (ageLimit barΔ s₀.sampBufAge)
        (one_le_ageLimit hbar1 s₀.sampSrvAge) (ageLimit_le barΔ s₀.sampSrvAge)
        (ageLimit_le barΔ s₀.sampBufAge)
    have hpos : 0 < twoPacketKernel barΔ 1 γ s₀ (d s₀) v := by
      dsimp only [v]; rw [hs]; simp only [twoPacketSampFull_sampSrvAge,
        twoPacketSampFull_sampBufAge]
      exact twoPacketKernel_sampFull_sampOnly_pos γ hmu1 s₀.aoi_pos s₀.aoi_le
        s₀.sampBufAge_le s₀.sampSrvAge_le _
    have hc_so : 1 < twoPacketCost barΔ 1 γ v (d v) := by
      dsimp only [v]; simp only [twoPacketCost_sampOnly]
      have : (2 : ℝ) ≤ (ageLimit barΔ (ageLimit barΔ s₀.sampBufAge) : ℝ) := by
        exact_mod_cast (by have := one_le_ageLimit hbar1 s₀.sampBufAge; rw [ageLimit_def]; omega :
          2 ≤ ageLimit barΔ (ageLimit barΔ s₀.sampBufAge))
      linarith
    exact hbad_next le_rfl hpos hc_so
  · cases hds : d s₀
    · let v := twoPacketEmpty barΔ (ageLimit barΔ s₀.sampSrvAge)
          (one_le_ageLimit hbar1 s₀.sampSrvAge) (ageLimit_le barΔ s₀.sampSrvAge)
      have hpos : 0 < twoPacketKernel barΔ 1 γ s₀ (d s₀) v := by
        dsimp only [v]; rw [hds, hs]; simp only [twoPacketSampOnly_sampSrvAge]
        exact twoPacketKernel_sampOnly_false_empty_pos γ hmu1 s₀.aoi_pos s₀.aoi_le
          s₀.sampSrvAge_le
      have hc_e : 1 < twoPacketCost barΔ 1 γ v (d v) := by
        dsimp only [v]; simp only [twoPacketCost_empty]; exact_mod_cast
          (by have := one_le_ageLimit hbar1 s₀.sampSrvAge; rw [ageLimit_def]; omega :
            1 < ageLimit barΔ (ageLimit barΔ s₀.sampSrvAge))
      exact hbad_next le_rfl hpos hc_e
    · let v := twoPacketCtrlOnly barΔ (ageLimit barΔ s₀.sampSrvAge)
          (one_le_ageLimit hbar1 s₀.sampSrvAge) (ageLimit_le barΔ s₀.sampSrvAge)
      have hpos : 0 < twoPacketKernel barΔ 1 γ s₀ (d s₀) v := by
        dsimp only [v]; rw [hds, hs, twoPacketKernel_sampOnly_true]
        simp only [twoPacketSampOnly_sampSrvAge, ↓reduceIte]
        have h2 : 0 < (1 - γ) * 1 := by linarith [sub_pos.mpr hγlt]
        exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos
          (by split_ifs <;> linarith) h2) (by split_ifs <;> linarith [hγ.pos]))
          (by split_ifs <;> linarith [hγ.pos])
      have hc_co : 1 < twoPacketCost barΔ 1 γ v (d v) := by
        dsimp only [v]; simp only [twoPacketCost_ctrlOnly]; exact_mod_cast
          (by have := one_le_ageLimit hbar1 s₀.sampSrvAge; rw [ageLimit_def]; omega :
            1 < ageLimit barΔ (ageLimit barΔ s₀.sampSrvAge))
      exact hbad_next le_rfl hpos hc_co

private lemma greedy_unichain_mu_one {barΔ : ℕ} (hbar : 2 ≤ barΔ) {γ : ℝ} (hγ : IsServiceRate γ)
    (hγlt : γ < 1) {d : TwoPacketState barΔ → Bool}
    (hd : ∀ s, twoPacketOptimalAvgAoI barΔ 1 γ + twoPacketOptimalBias barΔ 1 γ s =
      twoPacketCost barΔ 1 γ s (d s) + ∑ s', twoPacketKernel barΔ 1 γ s (d s) s' *
        twoPacketOptimalBias barΔ 1 γ s') :
    let M := mdpPolicyTransitionMatrix (twoPacketKernel barΔ 1 γ) (deterministicPolicyMatrix d)
    ∃ hU : M.IsUnichain, ∃ z ∈ hU.uniqueClosedClass, 0 < M z z := by
  have hbar1 : 1 ≤ barΔ := by omega
  have hmu1 : IsServiceRate (1 : ℝ) := by simp
  have hpair := isNontrivialRatePair_iff.mpr ⟨hmu1, hγ, by simp [hγlt.ne]⟩
  have hsol := isAvgBellmanSol_twoPacketOptimal hbar1 hpair
  have hsol_inf := (isAvgBellmanSol_iff _ _ _ _).mp hsol
  let g := twoPacketOptimalAvgAoI barΔ 1 γ
  let h := twoPacketOptimalBias barΔ 1 γ
  have hg_lt : g < (barΔ : ℝ) := optimalAvgAoI_lt_bar hbar hpair
  have hg_gt : 1 < g := one_lt_optimalAvgAoI_mu_one hbar hγ hγlt
  let s₀ := twoPacketSampOnly barΔ 1 0 le_rfl hbar1 (Nat.zero_le _)
  have h_so_const {δ : ℕ} (h1 : 1 ≤ δ) (hle : δ ≤ barΔ) :
      h (twoPacketSampOnly barΔ δ 0 h1 hle (Nat.zero_le _)) = h s₀ := by
    have hq_eq (k : ℕ) (hk1 : 1 ≤ k) (hkl : k ≤ barΔ) (a : Bool) :
        twoPacketCost barΔ 1 γ (twoPacketSampOnly barΔ k 0 hk1 hkl (Nat.zero_le _)) a +
          ∑ s', twoPacketKernel barΔ 1 γ (twoPacketSampOnly barΔ k 0 hk1 hkl (Nat.zero_le _))
            a s' * h s' =
        1 + (if a then (1 - γ) * h (twoPacketCtrlOnly barΔ 1 le_rfl hbar1) + γ * h s₀
          else h (twoPacketEmpty barΔ 1 le_rfl hbar1)) := by
      have he_eq : twoPacketEmpty barΔ (ageLimit barΔ 0) (one_le_ageLimit (hk1.trans hkl) 0)
          (ageLimit_le barΔ 0) = twoPacketEmpty barΔ 1 le_rfl hbar1 := by
        ext <;> simp [ageLimit_zero_right hbar1]
      have hc_eq : twoPacketCtrlOnly barΔ (ageLimit barΔ 0) (one_le_ageLimit (hk1.trans hkl) 0)
          (ageLimit_le barΔ 0) = twoPacketCtrlOnly barΔ 1 le_rfl hbar1 := by
        ext <;> simp [ageLimit_zero_right hbar1]
      have hs_eq : twoPacketSampOnly barΔ (ageLimit barΔ 0) 0 (one_le_ageLimit (hk1.trans hkl) 0)
          (ageLimit_le barΔ 0) (Nat.zero_le _) = s₀ := by
        ext <;> simp [s₀, ageLimit_zero_right hbar1]
      have hal0 : (ageLimit barΔ 0 : ℝ) = 1 := by exact_mod_cast ageLimit_zero_right hbar1
      cases a
      · rw [twoPacketCost_sampOnly, sum_twoPacketKernel_sampOnly_false, he_eq, hal0]; simp
      · rw [twoPacketCost_sampOnly, sum_twoPacketKernel_sampOnly_true, hc_eq, hs_eq, hal0]; simp
    have hs1 := hsol_inf (twoPacketSampOnly barΔ δ 0 h1 hle (Nat.zero_le _))
    have hs2 := hsol_inf s₀
    rw [inf'_bool, hq_eq δ h1 hle true, hq_eq δ h1 hle false] at hs1
    rw [inf'_bool, hq_eq 1 le_rfl hbar1 true, hq_eq 1 le_rfl hbar1 false] at hs2
    linarith
  have hco_eq {k : ℕ} (hk1 : 1 ≤ k) (hkl : k ≤ barΔ) :
      g + h (twoPacketCtrlOnly barΔ k hk1 hkl) = (ageLimit barΔ k : ℝ) +
        γ * h s₀ + (1 - γ) * h (twoPacketCtrlOnly barΔ (ageLimit barΔ k)
          (one_le_ageLimit hbar1 k) (ageLimit_le barΔ k)) := by
    have hinf := hsol_inf (twoPacketCtrlOnly barΔ k hk1 hkl)
    rw [inf'_bool, min_comm, min_eq_left (twoPacketQ_ctrlOnly_false_le_true hγ.pos.le hγ.le_one
      hsol hk1 hkl)] at hinf
    have hso := h_so_const (one_le_ageLimit hbar1 k) (ageLimit_le barΔ k)
    dsimp only [h] at hso
    rw [twoPacketCost_ctrlOnly, sum_twoPacketKernel_ctrlOnly_false, hso] at hinf
    linarith
  have he_le_co {k : ℕ} (hk1 : 1 ≤ k) (hkl : k ≤ barΔ) :
      h (twoPacketEmpty barΔ k hk1 hkl) ≤ h (twoPacketCtrlOnly barΔ k hk1 hkl) := by
    have hle_t := hsol.le_action (twoPacketEmpty barΔ k hk1 hkl) true
    have hq : twoPacketCost barΔ 1 γ (twoPacketEmpty barΔ k hk1 hkl) true +
        ∑ s', twoPacketKernel barΔ 1 γ (twoPacketEmpty barΔ k hk1 hkl) true s' * h s' =
        g + h (twoPacketCtrlOnly barΔ k hk1 hkl) := by
      rw [twoPacketCost_empty, sum_twoPacketKernel_empty_true,
        h_so_const (one_le_ageLimit hbar1 k) (ageLimit_le barΔ k), hco_eq hk1 hkl]; ring
    linarith
  let D : ∀ k : ℕ, 1 ≤ k → k ≤ barΔ → ℝ := fun k hk1 hkl ↦
    h (twoPacketCtrlOnly barΔ k hk1 hkl) - h s₀
  have hD_rec {k : ℕ} (hk1 : 1 ≤ k) (hkl : k ≤ barΔ) :
      D k hk1 hkl = ((ageLimit barΔ k : ℝ) - g) + (1 - γ) *
        D (ageLimit barΔ k) (one_le_ageLimit hbar1 k) (ageLimit_le barΔ k) := by
    dsimp only [D]; have := hco_eq hk1 hkl; linarith
  have hD_mono : ∀ r (k : ℕ) (hk1 : 1 ≤ k) (hkl : k + 1 ≤ barΔ) (hr : barΔ - k = r),
      0 ≤ D (k + 1) (by omega) hkl - D k hk1 (by omega) := by
    intro r; induction r with
    | zero => intro _ _ hkl hr; omega
    | succ r ih =>
      intro k hk1 hkl hr
      by_cases htop : k + 1 = barΔ
      · have heq1 : twoPacketCtrlOnly barΔ (ageLimit barΔ k) (one_le_ageLimit hbar1 k)
            (ageLimit_le barΔ k) = twoPacketCtrlOnly barΔ (k + 1) (by omega) hkl := by
          ext <;> simp [ageLimit_of_lt (by omega : k < barΔ)]
        have heq2 : twoPacketCtrlOnly barΔ (ageLimit barΔ (k + 1)) (one_le_ageLimit hbar1 (k + 1))
            (ageLimit_le barΔ (k + 1)) = twoPacketCtrlOnly barΔ (k + 1) (by omega) hkl := by
          ext <;> simp [htop]
        have h1 := hD_rec hk1 (by omega : k ≤ barΔ)
        have h2 := hD_rec (by omega : 1 ≤ k + 1) hkl
        have hal1 : (ageLimit barΔ k : ℝ) = ((k + 1 : ℕ) : ℝ) := by
          exact_mod_cast ageLimit_of_lt (by omega)
        have hal2 : (ageLimit barΔ (k + 1) : ℝ) = (barΔ : ℝ) := by
          exact_mod_cast ageLimit_of_le (by omega)
        dsimp only [D] at h1 h2 ⊢
        rw [heq1] at h1; rw [hal1] at h1
        rw [heq2] at h2; rw [hal2] at h2
        have htopR : ((k + 1 : ℕ) : ℝ) = (barΔ : ℝ) := by exact_mod_cast htop
        linarith
      · have hk2 : k + 2 ≤ barΔ := by omega
        have heq1 : twoPacketCtrlOnly barΔ (ageLimit barΔ k) (one_le_ageLimit hbar1 k)
            (ageLimit_le barΔ k) = twoPacketCtrlOnly barΔ (k + 1) (by omega) hkl := by
          ext <;> simp [ageLimit_of_lt (by omega : k < barΔ)]
        have heq2 : twoPacketCtrlOnly barΔ (ageLimit barΔ (k + 1)) (one_le_ageLimit hbar1 (k + 1))
            (ageLimit_le barΔ (k + 1)) = twoPacketCtrlOnly barΔ (k + 2) (by omega) hk2 := by
          ext <;> simp [ageLimit_of_lt (by omega : k + 1 < barΔ)]
        have h1 := hD_rec hk1 (by omega : k ≤ barΔ)
        have h2 := hD_rec (by omega : 1 ≤ k + 1) hkl
        have hal1 : (ageLimit barΔ k : ℝ) = ((k + 1 : ℕ) : ℝ) := by
          exact_mod_cast ageLimit_of_lt (by omega)
        have hal2 : (ageLimit barΔ (k + 1) : ℝ) = ((k + 2 : ℕ) : ℝ) := by
          exact_mod_cast ageLimit_of_lt (by omega)
        have hstep := ih (k + 1) (by omega) hk2 (by omega)
        dsimp only [D] at h1 h2 hstep ⊢
        rw [heq1] at h1; rw [hal1] at h1
        rw [heq2] at h2; rw [hal2] at h2
        push_cast at h1 h2
        have hdiff : h (twoPacketCtrlOnly barΔ (k + 1) (by omega) hkl) -
            h (twoPacketCtrlOnly barΔ k hk1 (by omega)) =
            1 + (1 - γ) * (D (k + 2) (by omega) hk2 - D (k + 1) (by omega) hkl) := by linarith
        nlinarith [hγ.sub_nonneg]
  have hD_one_pos : 0 < D 1 le_rfl hbar1 := by
    have hs_inf := hsol_inf s₀
    have hal0 : (ageLimit barΔ 0 : ℝ) = 1 := by exact_mod_cast ageLimit_zero_right hbar1
    have hq_f : twoPacketCost barΔ 1 γ s₀ false +
        ∑ s', twoPacketKernel barΔ 1 γ s₀ false s' * h s' =
        1 + h (twoPacketEmpty barΔ 1 le_rfl hbar1) := by
      have heq : twoPacketEmpty barΔ (ageLimit barΔ 0) (one_le_ageLimit hbar1 0)
          (ageLimit_le barΔ 0) = twoPacketEmpty barΔ 1 le_rfl hbar1 := by
        ext <;> simp [ageLimit_zero_right hbar1]
      rw [twoPacketCost_sampOnly, sum_twoPacketKernel_sampOnly_false, heq, hal0]
      simp
    have hq_t : twoPacketCost barΔ 1 γ s₀ true + ∑ s', twoPacketKernel barΔ 1 γ s₀ true s' * h s' =
        1 + (1 - γ) * h (twoPacketCtrlOnly barΔ 1 le_rfl hbar1) + γ * h s₀ := by
      have heq1 : twoPacketCtrlOnly barΔ (ageLimit barΔ 0) (one_le_ageLimit hbar1 0)
          (ageLimit_le barΔ 0) = twoPacketCtrlOnly barΔ 1 le_rfl hbar1 := by
        ext <;> simp [ageLimit_zero_right hbar1]
      have heq2 : twoPacketSampOnly barΔ (ageLimit barΔ 0) 0 (one_le_ageLimit hbar1 0)
          (ageLimit_le barΔ 0) (Nat.zero_le _) = s₀ := by
        ext <;> simp [s₀, ageLimit_zero_right hbar1]
      rw [twoPacketCost_sampOnly, sum_twoPacketKernel_sampOnly_true, heq1, heq2, hal0]
      simp; ring
    rw [inf'_bool, hq_t, hq_f] at hs_inf
    change g + h s₀ = min (1 + (1 - γ) * h (twoPacketCtrlOnly barΔ 1 le_rfl hbar1) + γ * h s₀)
      (1 + h (twoPacketEmpty barΔ 1 le_rfl hbar1)) at hs_inf
    rcases min_cases (1 + (1 - γ) * h (twoPacketCtrlOnly barΔ 1 le_rfl hbar1) + γ * h s₀)
        (1 + h (twoPacketEmpty barΔ 1 le_rfl hbar1)) with ⟨hm, _⟩ | ⟨hm, _⟩
    · have h1my : 0 < 1 - γ := sub_pos.mpr hγlt
      have hprod : 0 < (1 - γ) * D 1 le_rfl hbar1 := by dsimp only [D]; linarith
      exact pos_of_mul_pos_right hprod h1my.le
    · have := he_le_co le_rfl hbar1; dsimp only [D]; linarith
  have hD_pos (k : ℕ) (hk1 : 1 ≤ k) (hkl : k ≤ barΔ) : 0 < D k hk1 hkl := by
    have hstep : ∀ d0 (hd1 : 1 ≤ d0) (hdl : d0 ≤ barΔ),
        D 1 le_rfl hbar1 ≤ D d0 hd1 hdl := fun d0 ↦ by
      induction d0 with
      | zero => intro hd1; omega
      | succ m ih =>
        intro _ hdl
        by_cases hm0 : m = 0
        · subst hm0; rfl
        · have hm := ih (by omega) (by omega)
          have hinc := hD_mono (barΔ - m) m (by omega) hdl rfl
          linarith
    linarith [hstep k hk1 hkl]
  have h_empty_eq_and_true : ∀ r (k : ℕ) (hk1 : 1 ≤ k) (hkl : k ≤ barΔ) (hr : barΔ - k = r),
      h (twoPacketEmpty barΔ k hk1 hkl) = h (twoPacketCtrlOnly barΔ k hk1 hkl) ∧
      d (twoPacketEmpty barΔ k hk1 hkl) = true := by
    intro r; induction r with
    | zero =>
      intro k hk1 hkl hr
      have hk_eq : k = barΔ := by omega
      have heq_e : twoPacketEmpty barΔ k hk1 hkl = twoPacketEmpty barΔ barΔ (by omega) le_rfl := by
        ext <;> simp [hk_eq]
      have hd_bar : d (twoPacketEmpty barΔ k hk1 hkl) = true :=
        heq_e ▸ greedy_empty_bar_true hbar hpair hd
      have hde := hd (twoPacketEmpty barΔ k hk1 hkl)
      have hso := h_so_const (one_le_ageLimit hbar1 k) (ageLimit_le barΔ k)
      dsimp only [h] at hso
      rw [hd_bar, twoPacketCost_empty, sum_twoPacketKernel_empty_true, hso] at hde
      have hco_bar := hco_eq hk1 hkl
      exact ⟨by linarith, hd_bar⟩
    | succ r ih =>
      intro k hk1 hkl hr
      have hkl1 : k + 1 ≤ barΔ := by omega
      obtain ⟨ih_h, _⟩ := ih (k + 1) (by omega) hkl1 (by omega)
      have heq : twoPacketEmpty barΔ (ageLimit barΔ k) (one_le_ageLimit hbar1 k)
          (ageLimit_le barΔ k) = twoPacketEmpty barΔ (k + 1) (by omega) hkl1 := by
        ext <;> simp [ageLimit_of_lt (by omega : k < barΔ)]
      have hqt_lt_qf :
          twoPacketCost barΔ 1 γ (twoPacketEmpty barΔ k hk1 hkl) true +
            ∑ s', twoPacketKernel barΔ 1 γ (twoPacketEmpty barΔ k hk1 hkl) true s' * h s' <
          twoPacketCost barΔ 1 γ (twoPacketEmpty barΔ k hk1 hkl) false +
            ∑ s', twoPacketKernel barΔ 1 γ (twoPacketEmpty barΔ k hk1 hkl) false s' * h s' := by
        have hqt : twoPacketCost barΔ 1 γ (twoPacketEmpty barΔ k hk1 hkl) true +
            ∑ s', twoPacketKernel barΔ 1 γ (twoPacketEmpty barΔ k hk1 hkl) true s' * h s' =
            g + h (twoPacketCtrlOnly barΔ k hk1 hkl) := by
          rw [twoPacketCost_empty, sum_twoPacketKernel_empty_true,
            h_so_const (one_le_ageLimit hbar1 k) (ageLimit_le barΔ k), hco_eq hk1 hkl]; ring
        have hqf : twoPacketCost barΔ 1 γ (twoPacketEmpty barΔ k hk1 hkl) false +
            ∑ s', twoPacketKernel barΔ 1 γ (twoPacketEmpty barΔ k hk1 hkl) false s' * h s' =
            (ageLimit barΔ k : ℝ) + h (twoPacketCtrlOnly barΔ (k + 1) (by omega) hkl1) := by
          rw [twoPacketCost_empty, sum_twoPacketKernel_empty_false, heq, ih_h]
        have hco' := hco_eq hk1 hkl
        have heq_co : twoPacketCtrlOnly barΔ (ageLimit barΔ k) (one_le_ageLimit hbar1 k)
            (ageLimit_le barΔ k) = twoPacketCtrlOnly barΔ (k + 1) (by omega) hkl1 := by
          ext <;> simp [ageLimit_of_lt (by omega : k < barΔ)]
        rw [heq_co] at hco'
        have hdp := hD_pos (k + 1) (by omega) hkl1; dsimp only [D] at hdp
        have hgp := mul_pos hγ.pos hdp; linarith
      have hd_true : d (twoPacketEmpty barΔ k hk1 hkl) = true := by
        by_contra hnot
        have hdf : d (twoPacketEmpty barΔ k hk1 hkl) = false := Bool.eq_false_iff.mpr hnot
        have hde := hd (twoPacketEmpty barΔ k hk1 hkl); rw [hdf] at hde
        linarith [hsol.le_action (twoPacketEmpty barΔ k hk1 hkl) true]
      have hde := hd (twoPacketEmpty barΔ k hk1 hkl)
      have hso := h_so_const (one_le_ageLimit hbar1 k) (ageLimit_le barΔ k)
      dsimp only [h] at hso
      rw [hd_true, twoPacketCost_empty, sum_twoPacketKernel_empty_true, hso] at hde
      have hco_k := hco_eq hk1 hkl
      exact ⟨by linarith, hd_true⟩
  have hd_empty_true (k : ℕ) (hk1 : 1 ≤ k) (hkl : k ≤ barΔ) :
      d (twoPacketEmpty barΔ k hk1 hkl) = true := (h_empty_eq_and_true (barΔ - k) k hk1 hkl rfl).2
  have hd_so_true (δ : ℕ) (h1 : 1 ≤ δ) (hle : δ ≤ barΔ) :
      d (twoPacketSampOnly barΔ δ 0 h1 hle (Nat.zero_le _)) = true := by
    have he_eq := (h_empty_eq_and_true (barΔ - 1) 1 le_rfl hbar1 rfl).1
    have hqt_lt_qf :
        twoPacketCost barΔ 1 γ (twoPacketSampOnly barΔ δ 0 h1 hle (Nat.zero_le _)) true +
          ∑ s', twoPacketKernel barΔ 1 γ (twoPacketSampOnly barΔ δ 0 h1 hle (Nat.zero_le _))
            true s' * h s' <
        twoPacketCost barΔ 1 γ (twoPacketSampOnly barΔ δ 0 h1 hle (Nat.zero_le _)) false +
          ∑ s', twoPacketKernel barΔ 1 γ (twoPacketSampOnly barΔ δ 0 h1 hle (Nat.zero_le _))
            false s' * h s' := by
      have heq1 : twoPacketEmpty barΔ (ageLimit barΔ 0) (one_le_ageLimit (h1.trans hle) 0)
          (ageLimit_le barΔ 0) = twoPacketEmpty barΔ 1 le_rfl hbar1 := by
        ext <;> simp [ageLimit_zero_right hbar1]
      have heq2 : twoPacketCtrlOnly barΔ (ageLimit barΔ 0) (one_le_ageLimit (h1.trans hle) 0)
          (ageLimit_le barΔ 0) = twoPacketCtrlOnly barΔ 1 le_rfl hbar1 := by
        ext <;> simp [ageLimit_zero_right hbar1]
      have heq3 : twoPacketSampOnly barΔ (ageLimit barΔ 0) 0 (one_le_ageLimit (h1.trans hle) 0)
          (ageLimit_le barΔ 0) (Nat.zero_le _) = s₀ := by
        ext <;> simp [s₀, ageLimit_zero_right hbar1]
      have hal0 : (ageLimit barΔ 0 : ℝ) = 1 := by exact_mod_cast ageLimit_zero_right hbar1
      rw [twoPacketCost_sampOnly, twoPacketCost_sampOnly, sum_twoPacketKernel_sampOnly_true,
        sum_twoPacketKernel_sampOnly_false, heq1, heq2, heq3, he_eq, hal0]
      have hgp := mul_pos hγ.pos hD_one_pos; dsimp only [D] at hgp; norm_num; linarith
    by_contra hnot
    have hdf : d (twoPacketSampOnly barΔ δ 0 h1 hle (Nat.zero_le _)) = false :=
      Bool.eq_false_iff.mpr hnot
    have hds := hd (twoPacketSampOnly barΔ δ 0 h1 hle (Nat.zero_le _)); rw [hdf] at hds
    linarith [hsol.le_action (twoPacketSampOnly barΔ δ 0 h1 hle (Nat.zero_le _)) true]
  let M := mdpPolicyTransitionMatrix (twoPacketKernel barΔ 1 γ) (deterministicPolicyMatrix d)
  have hP := isMDPTransitionKernel_twoPacketKernel (barΔ := barΔ) hmu1 hγ
  have hM := isStochasticMatrix_mdpPolicyTransitionMatrix hP
    (isStochasticMatrix_deterministicPolicyMatrix d)
  have hso_s0 (δ : ℕ) (h1 : 1 ≤ δ) (hle : δ ≤ barΔ) :
      0 < M (twoPacketSampOnly barΔ δ 0 h1 hle (Nat.zero_le _)) s₀ := by
    have heq : twoPacketSampOnly barΔ (ageLimit barΔ 0) 0 (one_le_ageLimit (h1.trans hle) 0)
        (ageLimit_le barΔ 0) (Nat.zero_le _) = s₀ := by
      ext <;> simp [s₀, ageLimit_zero_right hbar1]
    exact heq ▸ pos_det_of_twoPacketKernel_pos 1 γ d (hd_so_true δ h1 hle ▸
      twoPacketKernel_sampOnly_true_sampOnly_pos hmu1 hγ h1 hle (Nat.zero_le _))
  have h_all_s0 (s : TwoPacketState barΔ) : ∃ n : ℕ, 0 < (M ^ n) s s₀ := by
    rcases reaches_empty_or_sampOnlyZero hmu1 hγ d s with ⟨δ, h1, hle, n, hn⟩ | ⟨δ, h1, hle, n, hn⟩
    · have hst1 := pos_det_of_twoPacketKernel_pos 1 γ d (hd_empty_true δ h1 hle ▸
        twoPacketKernel_empty_true_sampOnly_pos 1 hγ h1 hle)
      have hst2 := hso_s0 _ (one_le_ageLimit hbar1 δ) (ageLimit_le barΔ δ)
      exact ⟨n + 2, pos_pow_succ_of_pos (M := M) hM.nonneg
        (pos_pow_succ_of_pos (M := M) hM.nonneg hn hst1) hst2⟩
    · exact ⟨n + 1, pos_pow_succ_of_pos (M := M) hM.nonneg hn (hso_s0 δ h1 hle)⟩
  have hU : M.IsUnichain := (Matrix.isUnichain_iff_exists_forall_pow_pos hM).mpr ⟨s₀, h_all_s0⟩
  exact ⟨hU, s₀, mem_ucc_of_forall_pow_pos2 hU h_all_s0, hso_s0 1 le_rfl hbar1⟩

/-- **Global RVI convergence for the `2-Packet` MDP (Eq. 15 `\label{B_Eq_2}`, Alg. 1):** for
every `1 ≤ barΔ`, nontrivial `(μ, γ)`, and reference state `s_ref`, `rviValueIter` converges to an
ACOE solution attaining `twoPacketOptimalAvgAoI barΔ μ γ` at `s_ref`, with vanishing step
differences and eventual optimality of all RVI-greedy deterministic policies. -/
theorem tendsto_rvi_twoPacketKernel {barΔ : ℕ} (hbar : 1 ≤ barΔ) {μ γ : ℝ}
    (hpair : IsNontrivialRatePair μ γ) (s_ref : TwoPacketState barΔ) :
    ∃ V_inf : TwoPacketState barΔ → ℝ,
      Tendsto (rviValueIter (twoPacketKernel barΔ μ γ) (twoPacketCost barΔ μ γ) s_ref)
        atTop (𝓝 V_inf) ∧
      Tendsto (fun k ↦ @supNormDist _ _ ⟨s_ref⟩
          (rviValueIter (twoPacketKernel barΔ μ γ) (twoPacketCost barΔ μ γ) s_ref (k + 1))
          (rviValueIter (twoPacketKernel barΔ μ γ) (twoPacketCost barΔ μ γ) s_ref k))
        atTop (𝓝 0) ∧
      (V_inf s_ref = twoPacketOptimalAvgAoI barΔ μ γ ∧
        IsAvgBellmanSol (twoPacketKernel barΔ μ γ) (twoPacketCost barΔ μ γ)
          (twoPacketOptimalAvgAoI barΔ μ γ) V_inf) ∧
      (∃ K : ℕ, ∀ k ≥ K, ∀ d : TwoPacketState barΔ → Bool,
        (∀ s, twoPacketCost barΔ μ γ s (d s) + ∑ s', twoPacketKernel barΔ μ γ s (d s) s' *
              rviValueIter (twoPacketKernel barΔ μ γ) (twoPacketCost barΔ μ γ) s_ref k s' =
          avgBellmanOp (twoPacketKernel barΔ μ γ) (twoPacketCost barΔ μ γ)
            (rviValueIter (twoPacketKernel barΔ μ γ) (twoPacketCost barΔ μ γ) s_ref k) s) →
        ∀ s, twoPacketOptimalAvgAoI barΔ μ γ + V_inf s =
          twoPacketCost barΔ μ γ s (d s) +
            ∑ s', twoPacketKernel barΔ μ γ s (d s) s' * V_inf s') := by
  rcases isNontrivialRatePair_iff.mp hpair with ⟨hμ, hγ, hne⟩
  by_cases hbar1 : barΔ = 1
  · subst hbar1; let P := twoPacketKernel 1 μ γ; let c := twoPacketCost 1 μ γ
    have hP := isMDPTransitionKernel_twoPacketKernel (barΔ := 1) hμ hγ
    have hc_one (s : TwoPacketState 1) (a : Bool) : c s a = 1 := by
      simp only [c, twoPacketCost_apply]
      calc ∑ s' : TwoPacketState 1, P s a s' * (s'.aoi : ℝ)
          = ∑ s' : TwoPacketState 1, P s a s' * 1 := Finset.sum_congr rfl fun s' _ ↦ by
            have := s'.aoi_pos; have := s'.aoi_le; rw [show s'.aoi = 1 by omega, Nat.cast_one]
        _ = 1 := by simpa only [mul_one] using hP.sum_eq_one s a
    have hT_const (α : ℝ) (s : TwoPacketState 1) : avgBellmanOp P c (fun _ ↦ α) s = 1 + α := by
      rw [avgBellmanOp_apply]
      have hfa (a : Bool) : c s a + ∑ s', P s a s' * α = 1 + α := by
        rw [hc_one s a, ← Finset.sum_mul, hP.sum_eq_one s a, one_mul]
      simp_rw [hfa]; simp
    have hR_one (k : ℕ) (hk : k ≥ 1) : rviValueIter P c s_ref k = fun _ ↦ (1 : ℝ) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
      induction m with
      | zero =>
        ext s; rw [rviValueIter_succ, rviValueIter_zero]
        change avgBellmanOp P c (fun _ ↦ (0 : ℝ)) s - (0 : ℝ) = 1; rw [hT_const]; ring
      | succ m ih => ext s; rw [rviValueIter_succ, ih (by omega), hT_const 1 s]; ring
    have hsol_one : IsAvgBellmanSol P c 1 (fun _ ↦ (1 : ℝ)) :=
      (isAvgBellmanSol_iff_avgBellmanOp _ _ _ _).mpr fun s ↦ (hT_const 1 s).symm
    have hg_eq := eq_twoPacketOptimalAvgAoI_of_isAvgBellmanSol le_rfl hpair hsol_one
    refine ⟨fun _ ↦ (1 : ℝ), tendsto_const_nhds.congr' ?_, tendsto_const_nhds.congr' ?_,
      ⟨hg_eq, hg_eq ▸ hsol_one⟩, ⟨1, fun k hk d _ s ↦ ?_⟩⟩
    · filter_upwards [eventually_ge_atTop 1] with k hk; exact (hR_one k hk).symm
    · filter_upwards [eventually_ge_atTop 1] with k hk
      rw [hR_one k hk, hR_one (k + 1) (by omega), @supNormDist_self _ _ ⟨s_ref⟩ _]
    · change twoPacketOptimalAvgAoI 1 μ γ + (1 : ℝ) = c s (d s) + ∑ s', P s (d s) s' * 1
      rw [← hg_eq, hc_one s (d s), ← Finset.sum_mul, hP.sum_eq_one s (d s), one_mul]
  · have hbar2 : 2 ≤ barΔ := by omega
    let _ : Nonempty (TwoPacketState barΔ) := ⟨s_ref⟩
    have hP := isMDPTransitionKernel_twoPacketKernel (barΔ := barΔ) hμ hγ
    have hsol := isAvgBellmanSol_twoPacketOptimal hbar hpair
    let dstar := twoPacketOptimalRule barΔ μ γ
    have hdstar (s : TwoPacketState barΔ) :
        twoPacketOptimalAvgAoI barΔ μ γ + twoPacketOptimalBias barΔ μ γ s =
        twoPacketCost barΔ μ γ s (dstar s) + ∑ s', twoPacketKernel barΔ μ γ s (dstar s) s' *
          twoPacketOptimalBias barΔ μ γ s' := by
      simp only [dstar, twoPacketOptimalRule, twoPacketCost_clamp2PRule,
        twoPacketKernel_clamp2PRule, avgGreedyRule_spec, ← avgBellmanOp_apply]
      exact (isAvgBellmanSol_iff_avgBellmanOp _ _ _ _).mp hsol s
    have hUnichain : ∀ (d : TwoPacketState barΔ → Bool),
        (∀ s, twoPacketOptimalAvgAoI barΔ μ γ + twoPacketOptimalBias barΔ μ γ s =
          twoPacketCost barΔ μ γ s (d s) + ∑ s', twoPacketKernel barΔ μ γ s (d s) s' *
            twoPacketOptimalBias barΔ μ γ s') →
        let M := mdpPolicyTransitionMatrix (twoPacketKernel barΔ μ γ)
          (deterministicPolicyMatrix d)
        ∃ hU : M.IsUnichain, ∃ z ∈ hU.uniqueClosedClass, 0 < M z z := by
      rcases lt_or_eq_of_le hμ.le_one with hμlt | rfl
      · exact fun d hd ↦
          det_unichain_mu_lt_one hbar2 hμlt hμ hγ (greedy_empty_bar_true hbar2 hpair hd)
      · exact fun d hd ↦ greedy_unichain_mu_one hbar2 hγ
          (lt_of_le_of_ne hγ.le_one fun h ↦ hne (by simp [h])) hd
    obtain ⟨hU, z, hz, hloop⟩ := hUnichain dstar hdstar
    exact tendsto_rviValueIter_of_bellmanGreedy_unichain hP hsol (fun d hd ↦ (hUnichain d hd).1)
      ⟨dstar, hdstar, hU, tendsto_pow_mulVec_of_uniqueClosedClass_diag_pos hU hz hloop⟩ s_ref

end Papers.arxiv_2208_06177
