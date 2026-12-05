module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Moltafet, Markus Leinonen, Marian
   Codreanu, Roy D. Yates, "Status Update Control and Analysis under Two-Way Delay",
   arXiv:2208.06177 (v1), https://arxiv.org/abs/2208.06177. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_06177.TwoPacketControl

/-!
# 1-Packet Embedding, Performance Dominance, and Section IV-B Errata Witnesses

Formalizes Remark 1 (`\label{remark_state_aware}`), the 1-Packet policy embedding and optimality
dominance `\underline{J}^* ≤ J^*` (`main.tex:1136`), and the Section IV-B (`main.tex:665-670`)
errata witnesses of `arXiv:2208.06177v1` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):
1. `embed1P2P`, `lift1P2PPolicy`, `lift1P2PStrategy`, `twoPacketAvgAoI_lift1P2PStrategy`, and
   `twoPacketOptimalAvgAoI_le_onePacketOptimalAvgAoI`.
2. Errata witnesses: `twoPacket_alwaysIdle_not_reaches_ctrlFull_and_sampFull`,
   `twoPacket_thresholdOne_not_isUnichain`, and `twoPacketCtrlFull_not_recurrent_of_ctrlOnly_false`.
-/

public section
namespace Papers.arxiv_2208_06177
open Filter Finset Matrix ProbabilityTheory Topology

private lemma pow_eq_zero_of_closed3 {S : Type*} [Fintype S] [DecidableEq S] (M : Matrix S S ℝ)
    (A : Set S) (hA : ∀ x ∈ A, ∀ y ∉ A, M x y = 0) {x y : S} (hx : x ∈ A) (hy : y ∉ A)
    (n : ℕ) : (M ^ n) x y = 0 := by
  induction n generalizing x with
  | zero => rw [pow_zero, Matrix.one_apply, ite_eq_right_iff]; exact fun h ↦ absurd (h ▸ hx) hy
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply]; refine Finset.sum_eq_zero fun w _ ↦ ?_
    by_cases hw : w ∈ A <;> [rw [ih hw, mul_zero]; rw [hA x hx w hw, zero_mul]]

private lemma pos_pow_add3 {S : Type*} [Fintype S] [DecidableEq S] {M : Matrix S S ℝ}
    (hM : IsStochasticMatrix M) {m n : ℕ} {x y z : S}
    (hxy : 0 < (M ^ m) x y) (hyz : 0 < (M ^ n) y z) : 0 < (M ^ (m + n)) x z := by
  rw [pow_add, Matrix.mul_apply]
  exact lt_of_lt_of_le (mul_pos hxy hyz) (Finset.single_le_sum
    (fun w _ ↦ mul_nonneg ((hM.pow m).nonneg x w) ((hM.pow n).nonneg w z)) (Finset.mem_univ y))

/-! ### Section 1: 1-Packet Embedding & Performance Dominance (Remark 1 & Section VI) -/

/-- Canonical embedding of `OnePacketState barΔ` `(δ, e_s, E_s, Δ_s)` into `TwoPacketState barΔ`
with empty buffers `(δ, 0, e_s, 0, E_s, ★, Δ_s)`. -/
def embed1P2P {barΔ : ℕ} (s : OnePacketState barΔ) : TwoPacketState barΔ where
  aoi := s.aoi
  ctrlBuf := false
  ctrlSrv := s.ctrlBusy
  sampBuf := false
  sampSrv := s.sampBusy
  sampBufAge := 0
  sampSrvAge := s.sampAge
  aoi_pos := s.aoi_pos
  aoi_le := s.aoi_le
  ctrlBuf_imp_srv := fun h ↦ Bool.noConfusion h
  sampBuf_imp_srv := fun h ↦ Bool.noConfusion h
  active_le_two := by
    have := s.not_both
    cases s.ctrlBusy <;> cases s.sampBusy <;> simp_all
  sampBufAge_le := Nat.zero_le _
  sampBufAge_zero := fun _ ↦ rfl
  sampSrvAge_le := s.sampAge_le
  sampSrvAge_zero := s.sampAge_zero_of_idle

section EmbedSimp
variable {barΔ : ℕ} (s : OnePacketState barΔ)
@[simp] theorem embed1P2P_aoi : (embed1P2P s).aoi = s.aoi := by simp [embed1P2P]
@[simp] theorem embed1P2P_ctrlBuf : (embed1P2P s).ctrlBuf = false := by simp [embed1P2P]
@[simp] theorem embed1P2P_ctrlSrv : (embed1P2P s).ctrlSrv = s.ctrlBusy := by simp [embed1P2P]
@[simp] theorem embed1P2P_sampBuf : (embed1P2P s).sampBuf = false := by simp [embed1P2P]
@[simp] theorem embed1P2P_sampSrv : (embed1P2P s).sampSrv = s.sampBusy := by simp [embed1P2P]
@[simp] theorem embed1P2P_sampBufAge : (embed1P2P s).sampBufAge = 0 := by simp [embed1P2P]
@[simp] theorem embed1P2P_sampSrvAge : (embed1P2P s).sampSrvAge = s.sampAge := by simp [embed1P2P]
end EmbedSimp

theorem embed1P2P_injective {barΔ : ℕ} : Function.Injective (embed1P2P (barΔ := barΔ)) := by
  intro u v huv
  ext
  · simpa using congrArg TwoPacketState.aoi huv
  · simpa using congrArg TwoPacketState.ctrlSrv huv
  · simpa using congrArg TwoPacketState.sampSrv huv
  · simpa using congrArg TwoPacketState.sampSrvAge huv

private def unembed2P1P {barΔ : ℕ} (s : TwoPacketState barΔ) : Option (OnePacketState barΔ) :=
  if h : s.ctrlBuf = false ∧ s.sampBuf = false ∧ ¬ (s.ctrlSrv = true ∧ s.sampSrv = true) then
    some ⟨s.aoi, s.ctrlSrv, s.sampSrv, s.sampSrvAge, s.aoi_pos, s.aoi_le, h.2.2,
      s.sampSrvAge_le, s.sampSrvAge_zero⟩
  else none

private lemma unembed2P1P_embed1P2P {barΔ : ℕ} (u : OnePacketState barΔ) :
    unembed2P1P (embed1P2P u) = some u := by
  have hcond : (embed1P2P u).ctrlBuf = false ∧ (embed1P2P u).sampBuf = false ∧
      ¬ ((embed1P2P u).ctrlSrv = true ∧ (embed1P2P u).sampSrv = true) := by
    simpa using u.not_both
  rw [unembed2P1P, dite_eq_left hcond]
  congr 1

private lemma canSend_eq_false_imp_unembed_none {barΔ : ℕ} {s : TwoPacketState barΔ}
    (hs : s.canSend = false) : unembed2P1P s = none := by
  have hnot : ¬ (s.ctrlBuf = false ∧ s.sampBuf = false ∧
      ¬ (s.ctrlSrv = true ∧ s.sampSrv = true)) := by
    rcases twoPacketState_cases s with h | h | h | h | h | h <;> rw [h] at hs ⊢ <;> simp at hs ⊢
  exact dite_eq_right hnot

/-- Lift a `1-Packet` stationary policy matrix `π` to an admissible `2-Packet` stationary policy
matrix on `TwoPacketState barΔ` (`main.tex:574-576, 1136`). -/
def lift1P2PPolicy {barΔ : ℕ} (π : Matrix (OnePacketState barΔ) Bool ℝ) :
    Matrix (TwoPacketState barΔ) Bool ℝ :=
  Matrix.of fun s a ↦ match unembed2P1P s with
    | some u => clamp1PPolicy π u a
    | none => if a then 0 else 1

theorem isAdmissible2PPolicy_lift1P2PPolicy {barΔ : ℕ}
    {π : Matrix (OnePacketState barΔ) Bool ℝ} (hπ : IsStochasticMatrix π) :
    IsAdmissible2PPolicy (lift1P2PPolicy π) := by
  rw [isAdmissible2PPolicy_iff]
  refine ⟨⟨fun s a ↦ ?_, fun s ↦ ?_⟩, fun s hs ↦ ?_⟩
  · dsimp only [lift1P2PPolicy, Matrix.of_apply]
    cases hu : unembed2P1P s
    · split_ifs <;> norm_num
    · exact (isAdmissible1PPolicy_iff.mp (isAdmissible1PPolicy_clamp1PPolicy hπ)).1.nonneg _ a
  · dsimp only [lift1P2PPolicy, Matrix.of_apply]
    cases hu : unembed2P1P s
    · simp
    · exact (isAdmissible1PPolicy_iff.mp (isAdmissible1PPolicy_clamp1PPolicy hπ)).1.row_sum _
  · simp [lift1P2PPolicy, canSend_eq_false_imp_unembed_none hs]

/-- Lift a `1-Packet` Markov strategy stagewise into an admissible `2-Packet` Markov strategy. -/
def lift1P2PStrategy {barΔ : ℕ} (σ : ℕ → Matrix (OnePacketState barΔ) Bool ℝ) :
    ℕ → Matrix (TwoPacketState barΔ) Bool ℝ :=
  fun t ↦ lift1P2PPolicy (σ t)

theorem isAdmissible2PStrategy_lift1P2PStrategy {barΔ : ℕ}
    {σ : ℕ → Matrix (OnePacketState barΔ) Bool ℝ} (hσ : IsMarkovStrategy σ) :
    IsAdmissible2PStrategy (lift1P2PStrategy σ) :=
  isAdmissible2PStrategy_iff.mpr fun t ↦ isAdmissible2PPolicy_lift1P2PPolicy (hσ t)

private lemma embed_empty {b d : ℕ} (h1 : 1 ≤ d) (hle : d ≤ b) :
    embed1P2P (onePacketEmpty b d h1 hle) = twoPacketEmpty b d h1 hle := by
  ext <;> simp

private lemma embed_ctrl {b d : ℕ} (h1 : 1 ≤ d) (hle : d ≤ b) :
    embed1P2P (onePacketCtrl b d h1 hle) = twoPacketCtrlOnly b d h1 hle := by
  ext <;> simp

private lemma embed_samp {b d s : ℕ} (h1 : 1 ≤ d) (hle : d ≤ b) (hs : s ≤ b) :
    embed1P2P (onePacketSamp b d s h1 hle hs) = twoPacketSampOnly b d s h1 hle hs := by
  ext <;> simp

private lemma sum_mul_const_mul {S : Type*} [Fintype S] (k g : S → ℝ) (c : ℝ) :
    ∑ x : S, k x * c * g x = (∑ x : S, k x * g x) * c := by
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ mul_right_comm _ _ _

private lemma mdpPolicyMatrix_lift1P2PPolicy {barΔ : ℕ} (μ γ : ℝ)
    {π : Matrix (OnePacketState barΔ) Bool ℝ} (hπ : IsStochasticMatrix π)
    (g : TwoPacketState barΔ → ℝ) (u : OnePacketState barΔ) :
    (mdpPolicyTransitionMatrix (twoPacketKernel barΔ μ γ) (lift1P2PPolicy π) *ᵥ g) (embed1P2P u) =
      (mdpPolicyTransitionMatrix (onePacketKernel barΔ μ γ) π *ᵥ (fun x ↦ g (embed1P2P x))) u := by
  simp only [Matrix.mulVec, dotProduct, mdpPolicyTransitionMatrix_apply,
    lift1P2PPolicy, Matrix.of_apply, unembed2P1P_embed1P2P, clamp1PPolicy_apply]
  simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]; nth_rw 2 [Finset.sum_comm]
  simp only [Fintype.sum_bool, sum_mul_const_mul]
  have hsum := hπ.row_sum u; rw [Fintype.sum_bool] at hsum
  rcases onePacketState_cases u with hu | hu | hu <;> rw [hu] at hsum ⊢
  · simp only [onePacketEmpty_canSend, ↓reduceIte, embed_empty, sum_twoPacketKernel_empty_false,
      sum_twoPacketKernel_empty_true, sum_onePacketKernel_empty_false,
      sum_onePacketKernel_empty_true, embed_samp, embed_ctrl]
  · simp only [onePacketCtrl_canSend, Bool.false_eq_true, ↓reduceIte, mul_zero, mul_one,
      zero_add, embed_ctrl, sum_twoPacketKernel_ctrlOnly_false, sum_onePacketKernel_ctrl,
      embed_samp]
    rw [← mul_add, hsum, mul_one]
  · simp only [onePacketSamp_canSend, Bool.false_eq_true, ↓reduceIte, mul_zero, mul_one,
      zero_add, embed_samp, sum_twoPacketKernel_sampOnly_false, sum_onePacketKernel_samp,
      embed_empty]
    rw [← mul_add, hsum, mul_one, add_comm]

/-- Exact sample-expectation equivalence between a `1-Packet` Markov strategy `σ` and its lifted
`2-Packet` strategy `lift1P2PStrategy σ` starting from `embed1P2P s₀`. -/
theorem mdpStrategyTransitionOp_twoPacketKernel_lift1P2PStrategy {barΔ : ℕ} (μ γ : ℝ)
    {σ : ℕ → Matrix (OnePacketState barΔ) Bool ℝ} (hσ : IsMarkovStrategy σ) (t : ℕ)
    (g : TwoPacketState barΔ → ℝ) (u : OnePacketState barΔ) :
    mdpStrategyTransitionOp (twoPacketKernel barΔ μ γ) (lift1P2PStrategy σ) t g (embed1P2P u) =
      mdpStrategyTransitionOp (onePacketKernel barΔ μ γ) σ t (fun x ↦ g (embed1P2P x)) u := by
  induction t generalizing g with
  | zero => rfl
  | succ t ih =>
    simp only [mdpStrategyTransitionOp_succ, lift1P2PStrategy]
    rw [ih (mdpPolicyTransitionMatrix (twoPacketKernel barΔ μ γ) (lift1P2PPolicy (σ t)) *ᵥ g)]
    have hfun : (fun x ↦ (mdpPolicyTransitionMatrix (twoPacketKernel barΔ μ γ)
        (lift1P2PPolicy (σ t)) *ᵥ g) (embed1P2P x)) =
        mdpPolicyTransitionMatrix (onePacketKernel barΔ μ γ) (σ t) *ᵥ
          fun x ↦ g (embed1P2P x) :=
      funext fun x ↦ mdpPolicyMatrix_lift1P2PPolicy μ γ (hσ t) g x
    rw [hfun]

/-- Any `1-Packet` Markov strategy achieves the exact same long-run average AoI when lifted to
`2-Packet` from `embed1P2P s₀` (Remark 1 `\label{remark_state_aware}` & Section VI). -/
theorem twoPacketAvgAoI_lift1P2PStrategy {barΔ : ℕ} (μ γ : ℝ)
    {σ : ℕ → Matrix (OnePacketState barΔ) Bool ℝ} (hσ : IsMarkovStrategy σ)
    (s₀ : OnePacketState barΔ) :
    twoPacketAvgAoI barΔ μ γ (lift1P2PStrategy σ) (embed1P2P s₀) =
      onePacketAvgAoI barΔ μ γ σ s₀ := by
  simp only [twoPacketAvgAoI_def, onePacketAvgAoI_def]; congr 1; ext T; congr 1
  exact Finset.sum_congr rfl fun t _ ↦ by
    simpa only [embed1P2P_aoi] using
      mdpStrategyTransitionOp_twoPacketKernel_lift1P2PStrategy μ γ hσ t
        (fun s ↦ (s.aoi : ℝ)) s₀

/-- **1-Packet embedding dominance (Section VI `main.tex:1136` & Remark 1):** the optimal `2-Packet`
average AoI never exceeds the optimal `1-Packet` average AoI for every `1 ≤ barΔ` and nontrivial
`(μ, γ)`. -/
theorem twoPacketOptimalAvgAoI_le_onePacketOptimalAvgAoI {barΔ : ℕ} (hbar : 1 ≤ barΔ) {μ γ : ℝ}
    (hpair : IsNontrivialRatePair μ γ) :
    twoPacketOptimalAvgAoI barΔ μ γ ≤ onePacketOptimalAvgAoI barΔ μ γ := by
  have s₀ := onePacketEmpty barΔ 1 le_rfl hbar
  obtain ⟨⟨σ, hσ, hσ_eq⟩, _⟩ := onePacketOptimalAvgAoI_isLeast hbar hpair s₀
  have h2_le := (twoPacketOptimalAvgAoI_isLeast hbar hpair (embed1P2P s₀)).2
  have hmem : twoPacketAvgAoI barΔ μ γ (lift1P2PStrategy σ) (embed1P2P s₀) ∈
      (fun τ ↦ twoPacketAvgAoI barΔ μ γ τ (embed1P2P s₀)) '' {τ | IsAdmissible2PStrategy τ} :=
    ⟨lift1P2PStrategy σ, isAdmissible2PStrategy_lift1P2PStrategy hσ.isMarkovStrategy, rfl⟩
  calc twoPacketOptimalAvgAoI barΔ μ γ
      ≤ twoPacketAvgAoI barΔ μ γ (lift1P2PStrategy σ) (embed1P2P s₀) := h2_le hmem
    _ = onePacketAvgAoI barΔ μ γ σ s₀ :=
        twoPacketAvgAoI_lift1P2PStrategy μ γ hσ.isMarkovStrategy s₀
    _ = onePacketOptimalAvgAoI barΔ μ γ := hσ_eq

/-! ### Section 2: Source-Proof Errata Witnesses (`main.tex:665-670`) -/

/-- Counterexample to `main.tex:665-670`: for `2 ≤ barΔ`, under `fun _ ↦ false`, neither
`(barΔ, 1, 1, 0, 0, ★, ★)` nor `(barΔ, 0, 0, 1, 1, barΔ, barΔ)` is reachable from
`(1, 0, 0, 0, 0, ★, ★)`, and the chain is not unichain. -/
theorem twoPacket_alwaysIdle_not_reaches_ctrlFull_and_sampFull {barΔ : ℕ} (hbar : 2 ≤ barΔ)
    (μ γ : ℝ) :
    let d : TwoPacketState barΔ → Bool := fun _ ↦ false
    let M := mdpPolicyTransitionMatrix (twoPacketKernel barΔ μ γ) (deterministicPolicyMatrix d)
    IsAdmissible2PRule d ∧
      (∀ n : ℕ, (M ^ n) (twoPacketEmpty barΔ 1 le_rfl (by omega))
        (twoPacketCtrlFull barΔ barΔ (by omega) le_rfl) = 0) ∧
      (∀ n : ℕ, (M ^ n) (twoPacketEmpty barΔ 1 le_rfl (by omega))
        (twoPacketSampFull barΔ barΔ barΔ barΔ (by omega) le_rfl le_rfl le_rfl) = 0) := by
  intro d M
  let A : Set (TwoPacketState barΔ) :=
    {s | s.ctrlBuf = false ∧ s.ctrlSrv = false ∧ s.sampBuf = false ∧ s.sampSrv = false}
  have hA : ∀ x ∈ A, ∀ y ∉ A, M x y = 0 := fun x hx y hy ↦ by
    dsimp only [M]; rw [mdpPolicyTransitionMatrix_deterministicPolicyMatrix _ d x y]
    rcases twoPacketState_cases x with h | h | h | h | h | h <;> rw [h] at hx ⊢
    · rw [twoPacketKernel_empty_false, ite_eq_right_iff]; rintro rfl
      exact False.elim (hy (by simp [A]))
    · simp [A] at hx
    · simp [A] at hx
    · simp [A] at hx
    · simp [A] at hx
    · simp [A] at hx
  exact ⟨isAdmissible2PRule_iff.mpr fun _ _ ↦ rfl,
    fun n ↦ pow_eq_zero_of_closed3 M A hA (by simp [A]) (by simp [A]) n,
    fun n ↦ pow_eq_zero_of_closed3 M A hA (by simp [A]) (by simp [A]) n⟩

/-- Counterexample to `main.tex:665-670`: for `barΔ = 2, μ = 1, γ = 1 / 2`, the admissible
threshold rule `d(s) = (s.canSend ∧ s.aoi = 1)` is not `Matrix.IsUnichain`, refuting the implicit
unichain-for-all-deterministic-policies claim inherited from Lemma 1 (`main.tex:665`). -/
theorem twoPacket_thresholdOne_not_isUnichain :
    let barΔ := 2
    let d : TwoPacketState barΔ → Bool := fun s ↦ decide (s.canSend = true ∧ s.aoi = 1)
    let M := mdpPolicyTransitionMatrix (twoPacketKernel barΔ 1 (1 / 2))
      (deterministicPolicyMatrix d)
    IsAdmissible2PRule d ∧ ¬ M.IsUnichain := by
  intro barΔ d M
  refine ⟨isAdmissible2PRule_iff.mpr fun s hs ↦ by simp [d, hs], fun hU ↦ ?_⟩
  have hM := isStochasticMatrix_mdpPolicyTransitionMatrix
    (isMDPTransitionKernel_twoPacketKernel (by simp : IsServiceRate (1 : ℝ))
      (isServiceRate_iff.mpr (by norm_num) : IsServiceRate (1 / 2 : ℝ)))
    (isStochasticMatrix_deterministicPolicyMatrix d)
  obtain ⟨y, hy⟩ := (Matrix.isUnichain_iff_exists_forall_pow_pos hM).mp hU
  let e2 := twoPacketEmpty 2 2 (by omega) le_rfl; let e1 := twoPacketEmpty 2 1 le_rfl (by omega)
  have hstay : ∀ x ∈ ({e2} : Set (TwoPacketState 2)), ∀ z ∉ ({e2} : Set (TwoPacketState 2)),
      M x z = 0 := by
    rintro x rfl z hz; dsimp only [M]
    rw [mdpPolicyTransitionMatrix_deterministicPolicyMatrix _ d e2 z,
      show d e2 = false by simp [d, e2], twoPacketKernel_empty_false, ite_eq_right_iff]
    intro heq; exact False.elim (hz (by rw [heq]; ext <;> simp [e2, barΔ]))
  have hye2 : y = e2 := by
    obtain ⟨n, hn⟩ := hy e2; by_contra hne
    linarith [pow_eq_zero_of_closed3 M {e2} hstay rfl hne n]
  subst hye2
  let C : Set (TwoPacketState 2) := {e1,
    twoPacketCtrlOnly 2 2 (by omega) le_rfl,
    twoPacketSampOnly 2 2 0 (by omega) le_rfl (Nat.zero_le _)}
  have hC : ∀ s ∈ C, ∀ w ∉ C, M s w = 0 := fun s hs w hw ↦ by
    dsimp only [M]; rw [mdpPolicyTransitionMatrix_deterministicPolicyMatrix _ d s w]
    rcases hs with rfl | rfl | rfl
    · rw [show d e1 = true by simp [d, e1, barΔ], twoPacketKernel_empty_true,
        ite_eq_right fun h ↦ hw (Or.inr (Or.inr (by rw [h]; ext <;> simp [barΔ, ageLimit_def]))),
        ite_eq_right fun h ↦ hw (Or.inr (Or.inl (by rw [h]; ext <;> simp [barΔ, ageLimit_def])))]
      ring
    · rw [show d (twoPacketCtrlOnly 2 2 (by omega) le_rfl) = false by simp [d],
        twoPacketKernel_ctrlOnly_false,
        ite_eq_right fun heq ↦ hw (Or.inr (Or.inr (by rw [heq]; ext <;> simp [barΔ]))),
        ite_eq_right fun heq ↦ hw (Or.inr (Or.inl (by rw [heq]; ext <;> simp [barΔ])))]
      ring
    · rw [show d (twoPacketSampOnly 2 2 0 (by omega) le_rfl (Nat.zero_le _)) = false by simp [d],
        twoPacketKernel_sampOnly_false]
      simp only [sub_self, ite_self, zero_add]
      rw [ite_eq_right fun heq ↦ hw (Or.inl (by rw [heq]; ext <;> simp [e1, barΔ, ageLimit_def]))]
  obtain ⟨m, hm⟩ := hy e1
  have he2_not : e2 ∉ C := by
    rintro (h | h | h) <;>
      [exact absurd (congrArg TwoPacketState.aoi h) (by simp [e1, e2]);
       exact absurd (congrArg TwoPacketState.ctrlSrv h) (by simp [e2]);
       exact absurd (congrArg TwoPacketState.sampSrv h) (by simp [e2])]
  linarith [pow_eq_zero_of_closed3 M C hC (Or.inl rfl) he2_not m]

/-- Counterexample to `main.tex:666-667`: for any `1 ≤ barΔ` and `0 < μ, γ ≤ 1` (in particular
for the `0 < γ < 1` case asserted in `main.tex:667`), under any rule `d` choosing
`d (twoPacketCtrlOnly barΔ δ) = false` (always satisfied by a Bellman-optimal rule per
`exists_optimalRule_twoPacketCtrlOnly_false`), `twoPacketCtrlFull barΔ barΔ` is transient: it is
never reached from any non-`ctrlBuf` state (including `twoPacketEmpty`) and belongs to no closed
communicating class. -/
theorem twoPacketCtrlFull_not_recurrent_of_ctrlOnly_false {barΔ : ℕ} (hbar : 1 ≤ barΔ)
    {μ γ : ℝ} (hμ : IsServiceRate μ) (hγ : IsServiceRate γ) {d : TwoPacketState barΔ → Bool}
    (hco : ∀ (δ : ℕ) (h1 : 1 ≤ δ) (hle : δ ≤ barΔ), d (twoPacketCtrlOnly barΔ δ h1 hle) = false) :
    let M := mdpPolicyTransitionMatrix (twoPacketKernel barΔ μ γ) (deterministicPolicyMatrix d)
    let cf := twoPacketCtrlFull barΔ barΔ hbar le_rfl
    (∀ s : TwoPacketState barΔ, s.ctrlBuf = false → ∀ n : ℕ, (M ^ n) s cf = 0) ∧
    (∀ k ≥ 1, (M ^ k) cf cf = (1 - γ) ^ k) ∧
    (∀ y : TwoPacketState barΔ,
      (∀ x ∈ {z : TwoPacketState barΔ | (∃ m, 0 < (M ^ m) y z) ∧ (∃ k, 0 < (M ^ k) z y)},
        ∀ z ∉ {z : TwoPacketState barΔ | (∃ m, 0 < (M ^ m) y z) ∧ (∃ k, 0 < (M ^ k) z y)},
          M x z = 0) →
      cf ∉ {z : TwoPacketState barΔ | (∃ m, 0 < (M ^ m) y z) ∧ (∃ k, 0 < (M ^ k) z y)}) := by
  intro M cf
  let A : Set (TwoPacketState barΔ) := {s | s.ctrlBuf = false}
  have hzero_ite : ∀ {t y : TwoPacketState barΔ}, y.ctrlBuf = true → t.ctrlBuf = false →
      ∀ c : ℝ, (if y = t then c else 0) = 0 := by
    intro t y hy ht c; rw [ite_eq_right_iff]; rintro rfl; simp [ht] at hy
  have hA : ∀ x ∈ A, ∀ y ∉ A, M x y = 0 := fun x hx y hy ↦ by
    dsimp only [M]; rw [mdpPolicyTransitionMatrix_deterministicPolicyMatrix _ d x y]
    have hyn : y.ctrlBuf = true := Bool.eq_true_of_not_eq_false fun h ↦ hy h
    rcases twoPacketState_cases x with h | h | h | h | h | h <;> rw [h]
    · cases d (twoPacketEmpty barΔ x.aoi x.aoi_pos x.aoi_le)
      · rw [twoPacketKernel_empty_false, hzero_ite hyn twoPacketEmpty_ctrlBuf]
      · rw [twoPacketKernel_empty_true, hzero_ite hyn twoPacketSampOnly_ctrlBuf,
          hzero_ite hyn twoPacketCtrlOnly_ctrlBuf, add_zero]
    · rw [h] at hx; simp [A] at hx
    · rw [hco x.aoi x.aoi_pos x.aoi_le, twoPacketKernel_ctrlOnly_false,
        hzero_ite hyn twoPacketSampOnly_ctrlBuf, hzero_ite hyn twoPacketCtrlOnly_ctrlBuf,
        add_zero]
    · rw [twoPacketKernel_bothSrv, hzero_ite hyn twoPacketBothSrv_ctrlBuf,
        hzero_ite hyn twoPacketSampFull_ctrlBuf, hzero_ite hyn twoPacketCtrlOnly_ctrlBuf,
        hzero_ite hyn twoPacketSampOnly_ctrlBuf]; ring
    · rw [twoPacketKernel_sampFull, hzero_ite hyn twoPacketSampOnly_ctrlBuf,
        hzero_ite hyn twoPacketSampFull_ctrlBuf, add_zero]
    · cases d (twoPacketSampOnly barΔ x.aoi x.sampSrvAge x.aoi_pos x.aoi_le x.sampSrvAge_le)
      · rw [twoPacketKernel_sampOnly_false, hzero_ite hyn twoPacketSampOnly_ctrlBuf,
          hzero_ite hyn twoPacketEmpty_ctrlBuf, add_zero]
      · rw [twoPacketKernel_sampOnly_true, hzero_ite hyn twoPacketBothSrv_ctrlBuf,
          hzero_ite hyn twoPacketCtrlOnly_ctrlBuf, hzero_ite hyn twoPacketSampFull_ctrlBuf,
          hzero_ite hyn twoPacketSampOnly_ctrlBuf]; ring
  have hreach0 : ∀ s : TwoPacketState barΔ, s.ctrlBuf = false → ∀ n : ℕ, (M ^ n) s cf = 0 :=
    fun s hs n ↦ pow_eq_zero_of_closed3 M A hA hs (by simp [A, cf]) n
  have hcf_only : ∀ z : TwoPacketState barΔ, z ≠ cf →
      z ≠ twoPacketBothSrv barΔ barΔ 0 hbar le_rfl (Nat.zero_le _) →
      M cf z = 0 := fun z hz1 hz2 ↦ by
    dsimp only [M, cf]; rw [mdpPolicyTransitionMatrix_deterministicPolicyMatrix _ d,
      twoPacketKernel_ctrlFull]
    have heq1 : twoPacketCtrlFull barΔ (ageLimit barΔ barΔ) (one_le_ageLimit hbar barΔ)
        (ageLimit_le barΔ barΔ) = cf := by ext <;> simp [cf]
    have heq2 : twoPacketBothSrv barΔ (ageLimit barΔ barΔ) 0 (one_le_ageLimit hbar barΔ)
        (ageLimit_le barΔ barΔ) (Nat.zero_le _) =
        twoPacketBothSrv barΔ barΔ 0 hbar le_rfl (Nat.zero_le _) := by ext <;> simp
    rw [heq1, heq2, ite_eq_right fun h ↦ absurd h hz2, ite_eq_right fun h ↦ absurd h hz1]; ring
  have hcf_self : M cf cf = 1 - γ := by
    dsimp only [M, cf]; rw [mdpPolicyTransitionMatrix_deterministicPolicyMatrix _ d,
      twoPacketKernel_ctrlFull]
    have heq1 : twoPacketCtrlFull barΔ (ageLimit barΔ barΔ) (one_le_ageLimit hbar barΔ)
        (ageLimit_le barΔ barΔ) = cf := by ext <;> simp [cf]
    have hne : cf ≠ twoPacketBothSrv barΔ (ageLimit barΔ barΔ) 0 (one_le_ageLimit hbar barΔ)
        (ageLimit_le barΔ barΔ) (Nat.zero_le _) := by
      intro h; exact absurd (congrArg TwoPacketState.ctrlBuf h) (by simp [cf])
    rw [heq1, ite_eq_right fun h ↦ absurd h hne, ite_eq_left rfl]; simp
  have hpow_cf (k : ℕ) (hk : k ≥ 1) : (M ^ k) cf cf = (1 - γ) ^ k := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; clear hk
    induction m with
    | zero => simp [hcf_self]
    | succ m ih =>
      rw [pow_succ', Matrix.mul_apply]
      have hterm : ∀ z ∈ Finset.univ, M cf z * (M ^ (m + 1)) z cf =
          if z = cf then (1 - γ) * (1 - γ) ^ (m + 1) else 0 := fun z _ ↦ by
        by_cases hzc : z = cf
        · subst hzc; simp [hcf_self, ih]
        · by_cases hzb : z = twoPacketBothSrv barΔ barΔ 0 hbar le_rfl (Nat.zero_le _)
          · subst hzb
            have h0 := hreach0 (twoPacketBothSrv barΔ barΔ 0 hbar le_rfl (Nat.zero_le _))
              twoPacketBothSrv_ctrlBuf (m + 1)
            dsimp only [M, cf] at h0; rw [h0, mul_zero, ite_eq_right fun h ↦ absurd h hzc]
          · simp [hzc, hcf_only z hzc hzb]
      rw [Finset.sum_congr rfl hterm]; simp [pow_succ']
  refine ⟨hreach0, hpow_cf, fun y hclosed hmem ↦ ?_⟩
  let bs := twoPacketBothSrv barΔ barΔ 0 hbar le_rfl (Nat.zero_le _)
  have hcf_bs : 0 < M cf bs := by
    dsimp only [M, cf]; rw [mdpPolicyTransitionMatrix_deterministicPolicyMatrix _ d]
    have heq : twoPacketBothSrv barΔ (ageLimit barΔ barΔ) 0 (one_le_ageLimit hbar barΔ)
        (ageLimit_le barΔ barΔ) (Nat.zero_le _) = bs := by ext <;> simp [bs]
    rw [← heq]; exact twoPacketKernel_ctrlFull_bothSrv_pos μ hγ hbar le_rfl (d cf)
  have hbs_mem : bs ∈ {z | (∃ m, 0 < (M ^ m) y z) ∧ (∃ k, 0 < (M ^ k) z y)} := by
    by_contra hnot; linarith [hclosed cf hmem bs hnot]
  obtain ⟨_, ⟨k, hk⟩⟩ := hbs_mem
  obtain ⟨m, hm⟩ := hmem.1
  have hpow_bs_cf : 0 < (M ^ (k + m)) bs cf := by
    have hM := isStochasticMatrix_mdpPolicyTransitionMatrix
      (isMDPTransitionKernel_twoPacketKernel (barΔ := barΔ) hμ hγ)
      (isStochasticMatrix_deterministicPolicyMatrix d)
    exact pos_pow_add3 hM hk hm
  linarith [hreach0 bs twoPacketBothSrv_ctrlBuf (k + m)]

end Papers.arxiv_2208_06177
