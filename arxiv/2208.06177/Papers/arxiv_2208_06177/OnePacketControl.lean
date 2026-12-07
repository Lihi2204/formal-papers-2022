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

public import PaperLib.Probability.Decision.MarkovDecisionProcess.RelativeValueIteration
public import Papers.arxiv_2208_06177.Defs

/-!
# Section IV-A: 1-Packet Status Update Control MDP and Relative Value Iteration

Formalizes Section IV-A (`\label{sec_1P_control}`) of `arXiv:2208.06177v2` under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`): state space `OnePacketState barΔ`, kernel
`onePacketKernel` (Eqs. 9a–9c), admissible policies `\Pi_{1-Packet}` and Eq. (10)/(11) equivalence
(`onePacketAvgAoI_eq_limsup_cost`), weak accessibility (Lemma 1), Bellman optimality
(`onePacketOptimalAvgAoI_isLeast`), RVI convergence (`tendsto_rvi_onePacketKernel`, Alg. 1 &
Thm. 1), and errata witnesses for `main.tex:501-503, 544-546`.
-/

public section

namespace Papers.arxiv_2208_06177

open Filter Finset Matrix ProbabilityTheory Topology

/-! ### Section 1: 4-Tuple State Space `OnePacketState` -/

/-- State `(δ, e_s, E_s, Δ_s)` of the `1-Packet` system truncated at `barΔ` (`★ ↦ 0`). -/
@[ext] structure OnePacketState (barΔ : ℕ) where
  /-- Current Age of Information `δ ∈ {1, ..., barΔ}` at the sink. -/
  aoi : ℕ
  /-- Binary occupancy indicator `e_s` for the controller server. -/
  ctrlBusy : Bool
  /-- Binary occupancy indicator `E_s` for the sampler server. -/
  sampBusy : Bool
  /-- Age `Δ_s` of the status-update packet at the sampler server (`0` encodes `★` when idle). -/
  sampAge : ℕ
  aoi_pos : 1 ≤ aoi
  aoi_le : aoi ≤ barΔ
  not_both : ¬ (ctrlBusy = true ∧ sampBusy = true)
  sampAge_le : sampAge ≤ barΔ
  sampAge_zero_of_idle : sampBusy = false → sampAge = 0
  deriving DecidableEq

/-- `OnePacketState barΔ` is finite via embedding into bounded tuples. -/
instance instFintypeOnePacketState (barΔ : ℕ) : Fintype (OnePacketState barΔ) :=
  let rep := { p : Fin barΔ × Bool × Bool × Fin (barΔ + 1) //
    ¬ (p.2.1 = true ∧ p.2.2.1 = true) ∧ (p.2.2.1 = false → p.2.2.2.val = 0) }
  let eqv : OnePacketState barΔ ≃ rep :=
    { toFun := fun s ↦ ⟨(⟨s.aoi - 1, by have := s.aoi_pos; have := s.aoi_le; omega⟩,
        s.ctrlBusy, s.sampBusy, ⟨s.sampAge, Nat.lt_succ_of_le s.sampAge_le⟩),
        ⟨s.not_both, s.sampAge_zero_of_idle⟩⟩
      invFun := fun p ↦ ⟨p.1.1.val + 1, p.1.2.1, p.1.2.2.1, p.1.2.2.2.val, Nat.le_add_left 1 _,
        p.1.1.isLt, p.2.1, Nat.le_of_lt_succ p.1.2.2.2.isLt, p.2.2⟩
      left_inv := fun s ↦ by ext <;> dsimp; exact Nat.sub_add_cancel s.aoi_pos
      right_inv := fun p ↦ Subtype.ext (by rcases p with ⟨⟨⟨_, _⟩, _, _, ⟨_, _⟩⟩, _⟩; simp) }
  let _ : Fintype rep := Subtype.fintype _; Fintype.ofEquiv rep eqv.symm

theorem OnePacketState.hbar {barΔ : ℕ} (s : OnePacketState barΔ) : 1 ≤ barΔ :=
  s.aoi_pos.trans s.aoi_le

/-- Admissibility guard for sending a new request packet: true iff both servers are idle. -/
def OnePacketState.canSend {barΔ : ℕ} (s : OnePacketState barΔ) : Bool :=
  !s.ctrlBusy && !s.sampBusy

theorem OnePacketState.canSend_def {barΔ : ℕ} (s : OnePacketState barΔ) :
    s.canSend = (!s.ctrlBusy && !s.sampBusy) := by simp [OnePacketState.canSend]

/-- Constructor for idle state `(δ, 0, 0, ★)`. -/
def onePacketEmpty (barΔ δ : ℕ) (h1 : 1 ≤ δ) (hle : δ ≤ barΔ) : OnePacketState barΔ :=
  ⟨δ, false, false, 0, h1, hle, (fun h ↦ by cases h.1), Nat.zero_le _, (fun _ ↦ rfl)⟩

/-- Constructor for controller-busy state `(δ, 1, 0, ★)`. -/
def onePacketCtrl (barΔ δ : ℕ) (h1 : 1 ≤ δ) (hle : δ ≤ barΔ) : OnePacketState barΔ :=
  ⟨δ, true, false, 0, h1, hle, (fun h ↦ by cases h.2), Nat.zero_le _, (fun _ ↦ rfl)⟩

/-- Constructor for sampler-busy state `(δ, 0, 1, Δ_s)`. -/
def onePacketSamp (barΔ δ Δs : ℕ) (h1 : 1 ≤ δ) (hle : δ ≤ barΔ) (hΔs : Δs ≤ barΔ) :
    OnePacketState barΔ :=
  ⟨δ, false, true, Δs, h1, hle, (fun h ↦ by cases h.1), hΔs, (fun h ↦ by cases h)⟩

theorem onePacketState_nonempty {barΔ : ℕ} (hbar : 1 ≤ barΔ) : Nonempty (OnePacketState barΔ) :=
  ⟨onePacketEmpty barΔ 1 le_rfl hbar⟩

section StateSimp
variable {b d Δs : ℕ} {h1 : 1 ≤ d} {hl : d ≤ b} {hs : Δs ≤ b}
@[simp] theorem onePacketEmpty_aoi : (onePacketEmpty b d h1 hl).aoi = d := by simp [onePacketEmpty]
@[simp] theorem onePacketEmpty_ctrlBusy :
    (onePacketEmpty b d h1 hl).ctrlBusy = false := by simp [onePacketEmpty]
@[simp] theorem onePacketEmpty_sampBusy :
    (onePacketEmpty b d h1 hl).sampBusy = false := by simp [onePacketEmpty]
@[simp] theorem onePacketEmpty_sampAge :
    (onePacketEmpty b d h1 hl).sampAge = 0 := by simp [onePacketEmpty]
@[simp] theorem onePacketEmpty_canSend :
    (onePacketEmpty b d h1 hl).canSend = true := by simp [OnePacketState.canSend_def]
@[simp] theorem onePacketCtrl_aoi : (onePacketCtrl b d h1 hl).aoi = d := by simp [onePacketCtrl]
@[simp] theorem onePacketCtrl_ctrlBusy :
    (onePacketCtrl b d h1 hl).ctrlBusy = true := by simp [onePacketCtrl]
@[simp] theorem onePacketCtrl_sampBusy :
    (onePacketCtrl b d h1 hl).sampBusy = false := by simp [onePacketCtrl]
@[simp] theorem onePacketCtrl_sampAge :
    (onePacketCtrl b d h1 hl).sampAge = 0 := by simp [onePacketCtrl]
@[simp] theorem onePacketCtrl_canSend :
    (onePacketCtrl b d h1 hl).canSend = false := by simp [OnePacketState.canSend_def]
@[simp] theorem onePacketSamp_aoi :
    (onePacketSamp b d Δs h1 hl hs).aoi = d := by simp [onePacketSamp]
@[simp] theorem onePacketSamp_ctrlBusy :
    (onePacketSamp b d Δs h1 hl hs).ctrlBusy = false := by simp [onePacketSamp]
@[simp] theorem onePacketSamp_sampBusy :
    (onePacketSamp b d Δs h1 hl hs).sampBusy = true := by simp [onePacketSamp]
@[simp] theorem onePacketSamp_sampAge :
    (onePacketSamp b d Δs h1 hl hs).sampAge = Δs := by simp [onePacketSamp]
@[simp] theorem onePacketSamp_canSend :
    (onePacketSamp b d Δs h1 hl hs).canSend = false := by simp [OnePacketState.canSend_def]
end StateSimp

/-- Exhaustive decomposition of any `OnePacketState barΔ` into the three occupancy regimes. -/
theorem onePacketState_cases {barΔ : ℕ} (s : OnePacketState barΔ) :
    (s = onePacketEmpty barΔ s.aoi s.aoi_pos s.aoi_le) ∨
    (s = onePacketCtrl barΔ s.aoi s.aoi_pos s.aoi_le) ∨
    (s = onePacketSamp barΔ s.aoi s.sampAge s.aoi_pos s.aoi_le s.sampAge_le) := by
  have hnb := s.not_both; have hsz := s.sampAge_zero_of_idle
  cases hc : s.ctrlBusy <;> cases hs : s.sampBusy <;>
    simp only [hc, hs, Bool.false_eq_true] at hnb hsz
  · exact Or.inl (by ext <;> simp [hc, hs, hsz])
  · exact Or.inr (Or.inr (by ext <;> simp [hc, hs]))
  · exact Or.inr (Or.inl (by ext <;> simp [hc, hs, hsz]))
  · exact absurd hnb (by decide)

/-! ### Section 2: Transition Kernel, Admissibility, Cost, and `(PI)` Equivalence -/

/-- Literal `1-Packet` transition probability `Pr(s' | s, a)` from Eqs. (9a)–(9c), returning `0`
on inadmissible pairs `(s, true)` where `s.canSend = false`. -/
noncomputable def onePacketRawKernel (barΔ : ℕ) (μ γ : ℝ) (s : OnePacketState barΔ)
    (a : Bool) (s' : OnePacketState barΔ) : ℝ :=
  let h := s.hbar; let δ' := ageLimit barΔ s.aoi; let hδ1 := one_le_ageLimit h s.aoi
  let hδl := ageLimit_le barΔ s.aoi; let Δs' := ageLimit barΔ s.sampAge
  let hΔ1 := one_le_ageLimit h s.sampAge; let hΔl := ageLimit_le barΔ s.sampAge
  match s.ctrlBusy, s.sampBusy, a with
  | false, false, false => if s' = onePacketEmpty barΔ δ' hδ1 hδl then 1 else 0
  | false, false, true | true, false, false =>
      (if s' = onePacketSamp barΔ δ' 0 hδ1 hδl (Nat.zero_le _) then γ else 0) +
      (if s' = onePacketCtrl barΔ δ' hδ1 hδl then 1 - γ else 0)
  | false, true, false =>
      (if s' = onePacketEmpty barΔ Δs' hΔ1 hΔl then μ else 0) +
      (if s' = onePacketSamp barΔ δ' Δs' hδ1 hδl hΔl then 1 - μ else 0)
  | _, _, _ => 0

/-- Clamped MDP transition kernel on `OnePacketState barΔ × Bool`, redirecting `a = true` when
`s.canSend = false` to `a = false`. -/
noncomputable def onePacketKernel (barΔ : ℕ) (μ γ : ℝ) (s : OnePacketState barΔ)
    (a : Bool) (s' : OnePacketState barΔ) : ℝ :=
  onePacketRawKernel barΔ μ γ s (a && s.canSend) s'

theorem onePacketKernel_apply (barΔ : ℕ) (μ γ : ℝ) (s : OnePacketState barΔ) (a : Bool)
    (s' : OnePacketState barΔ) :
    onePacketKernel barΔ μ γ s a s' = onePacketRawKernel barΔ μ γ s (a && s.canSend) s' := by
  simp [onePacketKernel]

section KernelAndSumEval
variable {b d Δs : ℕ} {μ γ : ℝ} {h1 : 1 ≤ d} {hl : d ≤ b} {hs : Δs ≤ b}
theorem onePacketKernel_empty_false (s' : OnePacketState b) :
    onePacketKernel b μ γ (onePacketEmpty b d h1 hl) false s' =
      if s' = onePacketEmpty b (ageLimit b d) (one_le_ageLimit (h1.trans hl) d) (ageLimit_le b d)
        then 1 else 0 := by simp [onePacketKernel_apply, onePacketRawKernel]
theorem onePacketKernel_empty_true (s' : OnePacketState b) :
    onePacketKernel b μ γ (onePacketEmpty b d h1 hl) true s' =
      (if s' = onePacketSamp b (ageLimit b d) 0 (one_le_ageLimit (h1.trans hl) d)
          (ageLimit_le b d) (Nat.zero_le _) then γ else 0) +
      (if s' = onePacketCtrl b (ageLimit b d) (one_le_ageLimit (h1.trans hl) d) (ageLimit_le b d)
          then 1 - γ else 0) := by simp [onePacketKernel_apply, onePacketRawKernel]
theorem onePacketKernel_ctrl (a : Bool) (s' : OnePacketState b) :
    onePacketKernel b μ γ (onePacketCtrl b d h1 hl) a s' =
      (if s' = onePacketSamp b (ageLimit b d) 0 (one_le_ageLimit (h1.trans hl) d)
          (ageLimit_le b d) (Nat.zero_le _) then γ else 0) +
      (if s' = onePacketCtrl b (ageLimit b d) (one_le_ageLimit (h1.trans hl) d) (ageLimit_le b d)
          then 1 - γ else 0) := by cases a <;> simp [onePacketKernel_apply, onePacketRawKernel]
theorem onePacketKernel_samp (a : Bool) (s' : OnePacketState b) :
    onePacketKernel b μ γ (onePacketSamp b d Δs h1 hl hs) a s' =
      (if s' = onePacketEmpty b (ageLimit b Δs) (one_le_ageLimit (h1.trans hl) Δs)
          (ageLimit_le b Δs) then μ else 0) +
      (if s' = onePacketSamp b (ageLimit b d) (ageLimit b Δs) (one_le_ageLimit (h1.trans hl) d)
          (ageLimit_le b d) (ageLimit_le b Δs) then 1 - μ else 0) := by
  cases a <;> simp [onePacketKernel_apply, onePacketRawKernel]
theorem sum_onePacketKernel_empty_false (μ γ : ℝ) (f : OnePacketState b → ℝ) (h1 : 1 ≤ d)
    (hl : d ≤ b) :
    ∑ s', onePacketKernel b μ γ (onePacketEmpty b d h1 hl) false s' * f s' = f (onePacketEmpty b
      (ageLimit b d) (one_le_ageLimit (h1.trans hl) d) (ageLimit_le b d)) := by
  simp [onePacketKernel_empty_false]
theorem sum_onePacketKernel_empty_true (μ γ : ℝ) (f : OnePacketState b → ℝ) (h1 : 1 ≤ d)
    (hl : d ≤ b) :
    ∑ s', onePacketKernel b μ γ (onePacketEmpty b d h1 hl) true s' * f s' =
      γ * f (onePacketSamp b (ageLimit b d) 0 (one_le_ageLimit (h1.trans hl) d)
          (ageLimit_le b d) (Nat.zero_le _)) +
      (1 - γ) * f (onePacketCtrl b (ageLimit b d) (one_le_ageLimit (h1.trans hl) d)
          (ageLimit_le b d)) := by
  simp [onePacketKernel_empty_true, add_mul, Finset.sum_add_distrib]
theorem sum_onePacketKernel_ctrl (μ γ : ℝ) (f : OnePacketState b → ℝ) (h1 : 1 ≤ d)
    (hl : d ≤ b) (a : Bool) :
    ∑ s', onePacketKernel b μ γ (onePacketCtrl b d h1 hl) a s' * f s' =
      γ * f (onePacketSamp b (ageLimit b d) 0 (one_le_ageLimit (h1.trans hl) d)
          (ageLimit_le b d) (Nat.zero_le _)) +
      (1 - γ) * f (onePacketCtrl b (ageLimit b d) (one_le_ageLimit (h1.trans hl) d)
          (ageLimit_le b d)) := by simp [onePacketKernel_ctrl, add_mul, Finset.sum_add_distrib]
theorem sum_onePacketKernel_samp (μ γ : ℝ) (f : OnePacketState b → ℝ) (h1 : 1 ≤ d) (hl : d ≤ b)
    (hs : Δs ≤ b) (a : Bool) :
    ∑ s', onePacketKernel b μ γ (onePacketSamp b d Δs h1 hl hs) a s' * f s' =
      μ * f (onePacketEmpty b (ageLimit b Δs) (one_le_ageLimit (h1.trans hl) Δs)
          (ageLimit_le b Δs)) +
      (1 - μ) * f (onePacketSamp b (ageLimit b d) (ageLimit b Δs)
          (one_le_ageLimit (h1.trans hl) d) (ageLimit_le b d) (ageLimit_le b Δs)) := by
  simp [onePacketKernel_samp, add_mul, Finset.sum_add_distrib]
end KernelAndSumEval

/-- Nonnegativity of `onePacketKernel` for valid service rates `μ, γ ∈ (0, 1]`. -/
theorem onePacketKernel_nonneg {barΔ : ℕ} {μ γ : ℝ} (hμ : IsServiceRate μ) (hγ : IsServiceRate γ)
    (s : OnePacketState barΔ) (a : Bool) (s' : OnePacketState barΔ) :
    0 ≤ onePacketKernel barΔ μ γ s a s' := by
  have := hμ.pos; have := hμ.sub_nonneg; have := hγ.pos; have := hγ.sub_nonneg
  rcases onePacketState_cases s with hs | hs | hs <;> rw [hs]
  · cases a <;> simp only [onePacketKernel_empty_false, onePacketKernel_empty_true] <;>
      split_ifs <;> linarith
  · rw [onePacketKernel_ctrl]; split_ifs <;> linarith
  · rw [onePacketKernel_samp]; split_ifs <;> linarith

/-- Row-sum identity `∑ s', onePacketKernel barΔ μ γ s a s' = 1`. -/
theorem sum_onePacketKernel_eq_one {barΔ : ℕ} (μ γ : ℝ) (s : OnePacketState barΔ) (a : Bool) :
    ∑ s' : OnePacketState barΔ, onePacketKernel barΔ μ γ s a s' = 1 := by
  rw [show ∑ s', onePacketKernel barΔ μ γ s a s' = ∑ s', onePacketKernel barΔ μ γ s a s' * 1
    by simp]
  rcases onePacketState_cases s with hs | hs | hs <;> rw [hs]
  · cases a
    · rw [sum_onePacketKernel_empty_false]
    · rw [sum_onePacketKernel_empty_true]; ring
  · rw [sum_onePacketKernel_ctrl]; ring
  · rw [sum_onePacketKernel_samp]; ring

/-- For service rates `μ, γ ∈ (0, 1]`, `onePacketKernel barΔ μ γ` is an MDP kernel. -/
theorem isMDPTransitionKernel_onePacketKernel {barΔ : ℕ} {μ γ : ℝ} (hμ : IsServiceRate μ)
    (hγ : IsServiceRate γ) : IsMDPTransitionKernel (onePacketKernel barΔ μ γ) :=
  isMDPTransitionKernel_iff.mpr fun a ↦
    ⟨fun s s' ↦ onePacketKernel_nonneg hμ hγ s a s', fun s ↦ sum_onePacketKernel_eq_one μ γ s a⟩

/-- Expected one-step AoI cost `C(s, a) = E[δ^{t+1} | s^t = s, a^t = a]`. -/
noncomputable def onePacketCost (barΔ : ℕ) (μ γ : ℝ) (s : OnePacketState barΔ) (a : Bool) : ℝ :=
  ∑ s' : OnePacketState barΔ, onePacketKernel barΔ μ γ s a s' * (s'.aoi : ℝ)
theorem onePacketCost_apply (barΔ : ℕ) (μ γ : ℝ) (s : OnePacketState barΔ) (a : Bool) :
    onePacketCost barΔ μ γ s a =
      ∑ s' : OnePacketState barΔ, onePacketKernel barΔ μ γ s a s' * (s'.aoi : ℝ) := by
  simp [onePacketCost]
theorem onePacketCost_empty {barΔ δ : ℕ} (μ γ : ℝ) (h1 : 1 ≤ δ) (hle : δ ≤ barΔ) (a : Bool) :
    onePacketCost barΔ μ γ (onePacketEmpty barΔ δ h1 hle) a = (ageLimit barΔ δ : ℝ) := by
  cases a <;> [simp [onePacketCost_apply, sum_onePacketKernel_empty_false];
    (simp [onePacketCost_apply, sum_onePacketKernel_empty_true]; ring)]
theorem onePacketCost_ctrl {barΔ δ : ℕ} (μ γ : ℝ) (h1 : 1 ≤ δ) (hle : δ ≤ barΔ) (a : Bool) :
    onePacketCost barΔ μ γ (onePacketCtrl barΔ δ h1 hle) a = (ageLimit barΔ δ : ℝ) := by
  simp [onePacketCost_apply, sum_onePacketKernel_ctrl]; ring
theorem onePacketCost_samp {barΔ δ Δs : ℕ} (μ γ : ℝ) (h1 : 1 ≤ δ) (hle : δ ≤ barΔ)
    (hs : Δs ≤ barΔ) (a : Bool) :
    onePacketCost barΔ μ γ (onePacketSamp barΔ δ Δs h1 hle hs) a =
      μ * (ageLimit barΔ Δs : ℝ) + (1 - μ) * (ageLimit barΔ δ : ℝ) := by
  simp [onePacketCost_apply, sum_onePacketKernel_samp]

/-- Admissible deterministic decision rule for the `1-Packet` system. -/
def IsAdmissible1PRule {barΔ : ℕ} (d : OnePacketState barΔ → Bool) : Prop :=
  ∀ s, s.canSend = false → d s = false
@[simp] theorem isAdmissible1PRule_iff {barΔ : ℕ} {d : OnePacketState barΔ → Bool} :
    IsAdmissible1PRule d ↔ ∀ s, s.canSend = false → d s = false := Iff.rfl

/-- Admissible stationary randomized policy in `\Pi_{1-Packet}`. -/
def IsAdmissible1PPolicy {barΔ : ℕ} (π : Matrix (OnePacketState barΔ) Bool ℝ) : Prop :=
  IsStochasticMatrix π ∧ ∀ s, s.canSend = false → π s true = 0
@[simp] theorem isAdmissible1PPolicy_iff {barΔ : ℕ} {π : Matrix (OnePacketState barΔ) Bool ℝ} :
    IsAdmissible1PPolicy π ↔ IsStochasticMatrix π ∧ ∀ s, s.canSend = false → π s true = 0 :=
  Iff.rfl
theorem isAdmissible1PPolicy_deterministic {barΔ : ℕ} (d : OnePacketState barΔ → Bool) :
    IsAdmissible1PPolicy (deterministicPolicyMatrix d) ↔ IsAdmissible1PRule d := by
  refine ⟨fun ⟨_, hd⟩ s hs ↦ by by_contra h; have := hd s hs; cases hx : d s <;> simp_all,
    fun hd ↦ ⟨isStochasticMatrix_deterministicPolicyMatrix d, fun s hs ↦ by simp [hd s hs]⟩⟩

/-- Admissible nonstationary Markov strategy in `\Pi_{1-Packet}`. -/
def IsAdmissible1PStrategy {barΔ : ℕ} (σ : ℕ → Matrix (OnePacketState barΔ) Bool ℝ) : Prop :=
  ∀ t : ℕ, IsAdmissible1PPolicy (σ t)
@[simp] theorem isAdmissible1PStrategy_iff {barΔ : ℕ}
    {σ : ℕ → Matrix (OnePacketState barΔ) Bool ℝ} :
    IsAdmissible1PStrategy σ ↔ ∀ t : ℕ, IsAdmissible1PPolicy (σ t) := Iff.rfl
theorem IsAdmissible1PStrategy.isMarkovStrategy {barΔ : ℕ}
    {σ : ℕ → Matrix (OnePacketState barΔ) Bool ℝ} (hσ : IsAdmissible1PStrategy σ) :
    IsMarkovStrategy σ := fun t ↦ (isAdmissible1PStrategy_iff.mp hσ t).1

/-- Clamp a deterministic rule to `\Pi_{1-Packet}` via `d s && s.canSend`. -/
def clamp1PRule {barΔ : ℕ} (d : OnePacketState barΔ → Bool) (s : OnePacketState barΔ) : Bool :=
  d s && s.canSend
@[simp] theorem clamp1PRule_apply {barΔ : ℕ} (d : OnePacketState barΔ → Bool)
    (s : OnePacketState barΔ) : clamp1PRule d s = (d s && s.canSend) := by simp [clamp1PRule]
theorem isAdmissible1PRule_clamp1PRule {barΔ : ℕ} (d : OnePacketState barΔ → Bool) :
    IsAdmissible1PRule (clamp1PRule d) := fun s hs ↦ by simp [hs]

/-- Clamp a stationary policy matrix to `\Pi_{1-Packet}` when `s.canSend = false`. -/
def clamp1PPolicy {barΔ : ℕ} (π : Matrix (OnePacketState barΔ) Bool ℝ) :
    Matrix (OnePacketState barΔ) Bool ℝ :=
  Matrix.of fun s a ↦ if s.canSend then π s a else if a then 0 else 1
@[simp] theorem clamp1PPolicy_apply {barΔ : ℕ} (π : Matrix (OnePacketState barΔ) Bool ℝ)
    (s : OnePacketState barΔ) (a : Bool) : clamp1PPolicy π s a =
      if s.canSend then π s a else if a then 0 else 1 := by simp [clamp1PPolicy]
theorem isAdmissible1PPolicy_clamp1PPolicy {barΔ : ℕ}
    {π : Matrix (OnePacketState barΔ) Bool ℝ} (hπ : IsStochasticMatrix π) :
    IsAdmissible1PPolicy (clamp1PPolicy π) := by
  refine ⟨⟨fun s a ↦ ?_, fun s ↦ ?_⟩, fun s hs ↦ by simp [hs]⟩
  · rw [clamp1PPolicy_apply]; split_ifs <;> first | exact hπ.nonneg s a | norm_num
  · rw [Fintype.sum_bool, clamp1PPolicy_apply, clamp1PPolicy_apply]
    cases hs : s.canSend <;> [norm_num; simpa [Fintype.sum_bool] using hπ.row_sum s]

/-- Clamp a Markov strategy stagewise to an admissible `1-Packet` strategy. -/
def clamp1PStrategy {barΔ : ℕ} (σ : ℕ → Matrix (OnePacketState barΔ) Bool ℝ) :
    ℕ → Matrix (OnePacketState barΔ) Bool ℝ := fun t ↦ clamp1PPolicy (σ t)
@[simp] theorem clamp1PStrategy_apply {barΔ : ℕ}
    (σ : ℕ → Matrix (OnePacketState barΔ) Bool ℝ) (t : ℕ) :
    clamp1PStrategy σ t = clamp1PPolicy (σ t) := by simp [clamp1PStrategy]
theorem isAdmissible1PStrategy_clamp1PStrategy {barΔ : ℕ}
    {σ : ℕ → Matrix (OnePacketState barΔ) Bool ℝ} (hσ : IsMarkovStrategy σ) :
    IsAdmissible1PStrategy (clamp1PStrategy σ) :=
  fun t ↦ isAdmissible1PPolicy_clamp1PPolicy (hσ t)

theorem mdpPolicyTransitionMatrix_onePacketKernel_clamp1PPolicy {barΔ : ℕ} (μ γ : ℝ)
    {π : Matrix (OnePacketState barΔ) Bool ℝ} (hπ : IsStochasticMatrix π) :
    mdpPolicyTransitionMatrix (onePacketKernel barΔ μ γ) (clamp1PPolicy π) =
      mdpPolicyTransitionMatrix (onePacketKernel barΔ μ γ) π := by
  ext s s'; simp only [mdpPolicyTransitionMatrix_apply, Fintype.sum_bool, clamp1PPolicy_apply]
  cases hs : s.canSend
  · have hsum := hπ.row_sum s; rw [Fintype.sum_bool] at hsum
    have hk : onePacketKernel barΔ μ γ s true s' = onePacketKernel barΔ μ γ s false s' := by
      simp [onePacketKernel_apply, hs]
    simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, mul_one, zero_add, hk]
    calc onePacketKernel barΔ μ γ s false s'
        = onePacketKernel barΔ μ γ s false s' * (π s true + π s false) := by rw [hsum, mul_one]
      _ = _ := by ring
  · simp

theorem mdpStrategyTransitionOp_onePacketKernel_clamp1PStrategy {barΔ : ℕ} (μ γ : ℝ)
    {σ : ℕ → Matrix (OnePacketState barΔ) Bool ℝ} (hσ : IsMarkovStrategy σ) (t : ℕ) :
    mdpStrategyTransitionOp (onePacketKernel barΔ μ γ) (clamp1PStrategy σ) t =
      mdpStrategyTransitionOp (onePacketKernel barΔ μ γ) σ t := by
  induction t with | zero => rfl | succ t ih =>
    ext v s; simp only [mdpStrategyTransitionOp_succ, LinearMap.comp_apply, clamp1PStrategy_apply,
      mdpPolicyTransitionMatrix_onePacketKernel_clamp1PPolicy μ γ (hσ t), ih]

theorem mdpPolicyTransitionMatrix_onePacketKernel_eq_raw {barΔ : ℕ} (μ γ : ℝ)
    {π : Matrix (OnePacketState barΔ) Bool ℝ} (hπ : IsAdmissible1PPolicy π) :
    mdpPolicyTransitionMatrix (onePacketKernel barΔ μ γ) π =
      mdpPolicyTransitionMatrix (onePacketRawKernel barΔ μ γ) π := by
  ext s s'; simp only [mdpPolicyTransitionMatrix_apply, Fintype.sum_bool]
  cases hs : s.canSend <;> simp [onePacketKernel_apply, hs, hπ.2]

theorem onePacketKernel_clamp1PRule {barΔ : ℕ} (μ γ : ℝ) (d : OnePacketState barΔ → Bool)
    (s s' : OnePacketState barΔ) :
    onePacketKernel barΔ μ γ s (clamp1PRule d s) s' = onePacketKernel barΔ μ γ s (d s) s' := by
  cases hs : s.canSend <;> simp [onePacketKernel_apply, clamp1PRule_apply, hs]

theorem onePacketCost_clamp1PRule {barΔ : ℕ} (μ γ : ℝ) (d : OnePacketState barΔ → Bool)
    (s : OnePacketState barΔ) :
    onePacketCost barΔ μ γ s (clamp1PRule d s) = onePacketCost barΔ μ γ s (d s) := by
  simp only [onePacketCost_apply, onePacketKernel_clamp1PRule]

/-- Long-term expected average AoI `J_π(s^0)` starting from initial state `s₀` (Eq. 10). -/
noncomputable def onePacketAvgAoI (barΔ : ℕ) (μ γ : ℝ)
    (σ : ℕ → Matrix (OnePacketState barΔ) Bool ℝ) (s₀ : OnePacketState barΔ) : ℝ :=
  limsup (fun T : ℕ ↦ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
    mdpStrategyTransitionOp (onePacketKernel barΔ μ γ) σ t (fun s ↦ (s.aoi : ℝ)) s₀) atTop

theorem onePacketAvgAoI_def (barΔ : ℕ) (μ γ : ℝ)
    (σ : ℕ → Matrix (OnePacketState barΔ) Bool ℝ) (s₀ : OnePacketState barΔ) :
    onePacketAvgAoI barΔ μ γ σ s₀ =
      limsup (fun T : ℕ ↦ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
        mdpStrategyTransitionOp (onePacketKernel barΔ μ γ) σ t (fun s ↦ (s.aoi : ℝ)) s₀)
        atTop := by simp [onePacketAvgAoI]

theorem onePacketAvgAoI_clamp1PStrategy {barΔ : ℕ} (μ γ : ℝ)
    {σ : ℕ → Matrix (OnePacketState barΔ) Bool ℝ} (hσ : IsMarkovStrategy σ)
    (s₀ : OnePacketState barΔ) :
    onePacketAvgAoI barΔ μ γ (clamp1PStrategy σ) s₀ = onePacketAvgAoI barΔ μ γ σ s₀ := by
  simp only [onePacketAvgAoI_def]; congr 1; ext T; congr 1
  exact Finset.sum_congr rfl fun t _ ↦
    by rw [mdpStrategyTransitionOp_onePacketKernel_clamp1PStrategy μ γ hσ t]

private lemma limsup_le_of_tendsto_sub_zero {a b : ℕ → ℝ} (hbg : IsBoundedUnder (· ≥ ·) atTop b)
    (hbl : IsBoundedUnder (· ≤ ·) atTop b) (hag : IsBoundedUnder (· ≥ ·) atTop a)
    (ht : Tendsto (fun n ↦ a n - b n) atTop (𝓝 0)) : limsup a atTop ≤ limsup b atTop := by
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  obtain ⟨M, hM⟩ := hbl; simp only [eventually_map] at hM
  have hev : ∀ᶠ n in atTop, a n ≤ b n + ε / 2 := by
    filter_upwards [ht.eventually (eventually_lt_nhds (half_pos hε))] with n hn; linarith
  have h1 : limsup a atTop ≤ limsup b atTop + ε / 2 :=
    (limsup_le_limsup hev hag.isCoboundedUnder_le ⟨M + ε / 2, by
      simp only [eventually_map]; filter_upwards [hM] with n hn; linarith⟩).trans_eq
      (limsup_add_const atTop b (ε / 2) ⟨M, hM⟩ hbg.isCoboundedUnder_le)
  linarith

/-- Equivalence between `J_π(s^0)` in Eq. (10) and the MDP Cesàro `limsup` objective with
one-step cost `C(s^t, a^t) = δ^{t+1}` in Eq. (11). -/
theorem onePacketAvgAoI_eq_limsup_cost {barΔ : ℕ} {μ γ : ℝ} (hμ : IsServiceRate μ)
    (hγ : IsServiceRate γ) {σ : ℕ → Matrix (OnePacketState barΔ) Bool ℝ}
    (hσ : IsMarkovStrategy σ) (s₀ : OnePacketState barΔ) :
    onePacketAvgAoI barΔ μ γ σ s₀ =
      limsup (fun T : ℕ ↦ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
        mdpStrategyTransitionOp (onePacketKernel barΔ μ γ) σ t
          (mdpPolicyCost (onePacketCost barΔ μ γ) (σ t)) s₀) atTop := by
  let P := onePacketKernel barΔ μ γ; let c := onePacketCost barΔ μ γ
  let f : ℕ → ℝ := fun T ↦ mdpStrategyTransitionOp P σ T (fun s ↦ (s.aoi : ℝ)) s₀
  let u : ℕ → ℝ := fun T ↦ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, f t
  let v : ℕ → ℝ := fun T ↦ (1 / (T : ℝ)) *
    ∑ t ∈ Finset.range T, mdpStrategyTransitionOp P σ t (mdpPolicyCost c (σ t)) s₀
  have hP := isMDPTransitionKernel_onePacketKernel (barΔ := barΔ) hμ hγ
  have hBv := isBoundedUnder_cesaro_mdpStrategyTransitionOp hP c hσ s₀
  have hstep (t : ℕ) : mdpStrategyTransitionOp P σ t (mdpPolicyCost c (σ t)) s₀ = f (t + 1) := by
    dsimp only [f]; rw [mdpStrategyTransitionOp_succ]
    refine congrFun (congrArg _ (funext fun s ↦ ?_)) s₀
    simp only [mdpPolicyCost_apply, c, onePacketCost_apply, Matrix.mulVec, dotProduct,
      mdpPolicyTransitionMatrix_apply, Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have htel (T : ℕ) : (∑ t ∈ Finset.range T, f t) - ∑ t ∈ Finset.range T,
      mdpStrategyTransitionOp P σ t (mdpPolicyCost c (σ t)) s₀ = (s₀.aoi : ℝ) - f T := by
    induction T with | zero => simp [f] | succ T ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, hstep T]; linarith
  have hbds (t : ℕ) : 0 ≤ f t ∧ f t ≤ (barΔ : ℝ) := by
    have hOp : ∀ k, IsMarkovExpectationOp (mdpStrategyTransitionOp P σ k) := fun k ↦ by
      induction k with | zero => exact IsMarkovExpectationOp.id | succ k ih =>
        have hM := isStochasticMatrix_mdpPolicyTransitionMatrix hP (hσ k)
        exact ih.comp ⟨fun _ _ huv s ↦ Finset.sum_le_sum fun s' _ ↦
            mul_le_mul_of_nonneg_left (huv s') (hM.nonneg s s'),
          fun s ↦ by simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] using hM.row_sum s⟩
    exact ⟨(hOp t).nonneg (fun s ↦ Nat.cast_nonneg _) s₀,
      ((hOp t).1 _ _ (fun s ↦ Nat.cast_le.mpr s.aoi_le) s₀).trans_eq ((hOp t).map_const _ s₀)⟩
  have hdiff : Tendsto (fun T ↦ u T - v T) atTop (𝓝 0) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (g := fun T : ℕ ↦ (barΔ : ℝ) / T)
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (tendsto_const_div_atTop_nhds_zero_nat _))
    filter_upwards [eventually_ge_atTop 1] with T hT
    have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
    have h1 := hbds T; have hs₀ : (s₀.aoi : ℝ) ≤ (barΔ : ℝ) := by exact_mod_cast s₀.aoi_le
    rw [sub_zero, Real.norm_eq_abs, show u T - v T = ((s₀.aoi : ℝ) - f T) / (T : ℝ) by
      dsimp only [u, v]; rw [← mul_sub, htel]; ring, abs_div, abs_of_pos hTpos]
    exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) hTpos.le
  have hBu : IsBoundedUnder (· ≥ ·) atTop u ∧ IsBoundedUnder (· ≤ ·) atTop u := by
    refine ⟨⟨0, ?_⟩, ⟨(barΔ : ℝ), ?_⟩⟩ <;> simp only [eventually_map] <;>
      filter_upwards [eventually_ge_atTop 1] with T hT
    · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ ↦ (hbds t).1)
    · have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
      calc u T ≤ (1 / (T : ℝ)) * ((T : ℝ) * (barΔ : ℝ)) := mul_le_mul_of_nonneg_left
            ((Finset.sum_le_sum fun t _ ↦ (hbds t).2).trans_eq (by simp)) (by positivity)
        _ = (barΔ : ℝ) := by field_simp [hTpos.ne']
  exact le_antisymm (limsup_le_of_tendsto_sub_zero hBv.2 hBv.1 hBu.1 hdiff)
    (limsup_le_of_tendsto_sub_zero hBu.1 hBu.2 hBv.2 (by
      simpa only [u, v, one_div, neg_sub, neg_zero] using hdiff.neg))

/-! ### Section 3: Weak Accessibility (Definition 1 & Lemma 1 `\label{W_acc_con_1}`) -/

private lemma pos_pow_succ {S : Type*} [Fintype S] [DecidableEq S] {M : Matrix S S ℝ}
    (hM : IsStochasticMatrix M) {n : ℕ} {x y z : S} (hxy : 0 < (M ^ n) x y) (hyz : 0 < M y z) :
    0 < (M ^ (n + 1)) x z := by
  rw [pow_succ, Matrix.mul_apply]; exact lt_of_lt_of_le (mul_pos hxy hyz) (Finset.single_le_sum
    (fun w _ ↦ mul_nonneg ((hM.pow n).nonneg x w) (hM.nonneg w z)) (Finset.mem_univ y))

private lemma pos_pow_add {S : Type*} [Fintype S] [DecidableEq S] {M : Matrix S S ℝ}
    (hM : IsStochasticMatrix M) {m n : ℕ} {x y z : S}
    (hxy : 0 < (M ^ m) x y) (hyz : 0 < (M ^ n) y z) : 0 < (M ^ (m + n)) x z := by
  induction n generalizing z with
  | zero =>
    rw [pow_zero, Matrix.one_apply] at hyz
    by_cases heq : y = z <;> [subst heq; simp [heq] at hyz]; simpa using hxy
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply] at hyz
    obtain ⟨w, _, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero hyz.ne'
    have hpos := lt_of_le_of_ne (mul_nonneg ((hM.pow n).nonneg y w) (hM.nonneg w z)) hw.symm
    exact pos_pow_succ hM (ih (pos_of_mul_pos_left hpos (hM.nonneg w z)))
      (pos_of_mul_pos_right hpos ((hM.pow n).nonneg y w))

private lemma pow_eq_zero_of_closed {S : Type*} [Fintype S] [DecidableEq S] (M : Matrix S S ℝ)
    (A : Set S) (hA : ∀ x ∈ A, ∀ y ∉ A, M x y = 0) {x y : S} (hx : x ∈ A) (hy : y ∉ A)
    (n : ℕ) : (M ^ n) x y = 0 := by
  induction n generalizing x with
  | zero => rw [pow_zero, Matrix.one_apply, ite_eq_right_iff]; exact fun h ↦ absurd (h ▸ hx) hy
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply]; refine Finset.sum_eq_zero fun w _ ↦ ?_
    by_cases hw : w ∈ A <;> [rw [ih hw, mul_zero]; rw [hA x hx w hw, zero_mul]]

private lemma pos_uniform_of_kernel_pos {barΔ : ℕ} {μ γ : ℝ} (hμ : IsServiceRate μ)
    (hγ : IsServiceRate γ) {s s' : OnePacketState barΔ} {a : Bool}
    (hpos : 0 < onePacketKernel barΔ μ γ s a s') :
    0 < mdpPolicyTransitionMatrix (onePacketKernel barΔ μ γ) uniformPolicyMatrix s s' := by
  rw [mdpPolicyTransitionMatrix_apply]
  exact lt_of_lt_of_le (mul_pos hpos (by simp [uniformPolicyMatrix_apply]))
    (Finset.single_le_sum (fun b _ ↦ mul_nonneg (onePacketKernel_nonneg hμ hγ s b s')
      (by simp [uniformPolicyMatrix_apply])) (Finset.mem_univ a))

private lemma pos_det_of_kernel_pos {barΔ : ℕ} (μ γ : ℝ) (d : OnePacketState barΔ → Bool)
    {s s' : OnePacketState barΔ} (hpos : 0 < onePacketKernel barΔ μ γ s (d s) s') :
    0 < mdpPolicyTransitionMatrix (onePacketKernel barΔ μ γ)
      (deterministicPolicyMatrix d) s s' := by
  simpa [mdpPolicyTransitionMatrix_deterministicPolicyMatrix] using hpos

private lemma ageLimit_iterate_eq (barΔ ξ k : ℕ) (hξ : ξ ≤ barΔ) :
    (ageLimit barΔ)^[k] ξ = min (ξ + k) barΔ := by
  induction k generalizing ξ with | zero => simp [hξ] | succ k ih =>
    rw [Function.iterate_succ_apply, ih _ (ageLimit_le barΔ ξ), ageLimit_def]; omega

private lemma mem_uniqueClosedClass_of_mem_pow_pos {S : Type*} [Fintype S] [DecidableEq S]
    {M : Matrix S S ℝ} (hU : M.IsUnichain) {x t : S} (hx : x ∈ hU.uniqueClosedClass)
    {n : ℕ} (hn : 0 < (M ^ n) x t) : t ∈ hU.uniqueClosedClass := by
  by_contra hnot
  linarith [pow_eq_zero_of_closed M hU.uniqueClosedClass hU.uniqueClosedClass_spec.2 hx hnot n]

private lemma mem_uniqueClosedClass_of_forall_pow_pos {S : Type*} [Fintype S] [DecidableEq S]
    {M : Matrix S S ℝ} (hU : M.IsUnichain) {t : S}
    (hreach : ∀ x : S, ∃ n : ℕ, 0 < (M ^ n) x t) : t ∈ hU.uniqueClosedClass := by
  obtain ⟨⟨y, hy⟩, _⟩ := hU.uniqueClosedClass_spec; obtain ⟨n, hn⟩ := hreach y
  exact mem_uniqueClosedClass_of_mem_pow_pos hU (by rw [hy]; exact ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩)
    hn

private lemma k_es_pos {b d : ℕ} {μ γ : ℝ} (hγ : IsServiceRate γ) (h1 : 1 ≤ d) (hl : d ≤ b) :
    0 < onePacketKernel b μ γ (onePacketEmpty b d h1 hl) true (onePacketSamp b (ageLimit b d) 0
      (one_le_ageLimit (h1.trans hl) d) (ageLimit_le b d) (Nat.zero_le _)) := by
  rw [onePacketKernel_empty_true]
  exact add_pos_of_pos_of_nonneg (by simp [hγ.pos]) (by split_ifs <;> linarith [hγ.sub_nonneg])

private lemma k_cs_pos {b d : ℕ} {μ γ : ℝ} (hγ : IsServiceRate γ) (h1 : 1 ≤ d) (hl : d ≤ b)
    (a : Bool) :
    0 < onePacketKernel b μ γ (onePacketCtrl b d h1 hl) a (onePacketSamp b (ageLimit b d) 0
      (one_le_ageLimit (h1.trans hl) d) (ageLimit_le b d) (Nat.zero_le _)) := by
  rw [onePacketKernel_ctrl]
  exact add_pos_of_pos_of_nonneg (by simp [hγ.pos]) (by split_ifs <;> linarith [hγ.sub_nonneg])

private lemma k_se_pos {b d Δs : ℕ} {μ γ : ℝ} (hμ : IsServiceRate μ) (h1 : 1 ≤ d) (hl : d ≤ b)
    (hs : Δs ≤ b) (a : Bool) :
    0 < onePacketKernel b μ γ (onePacketSamp b d Δs h1 hl hs) a (onePacketEmpty b (ageLimit b Δs)
      (one_le_ageLimit (h1.trans hl) Δs) (ageLimit_le b Δs)) := by
  rw [onePacketKernel_samp]
  exact add_pos_of_pos_of_nonneg (by simp [hμ.pos]) (by split_ifs <;> linarith [hμ.sub_nonneg])

private lemma reaches_empty_under_det {barΔ : ℕ} {μ γ : ℝ} (hμ : IsServiceRate μ)
    (hγ : IsServiceRate γ) (d : OnePacketState barΔ → Bool) (s : OnePacketState barΔ) :
    ∃ δ : ℕ, ∃ h1 : 1 ≤ δ, ∃ hle : δ ≤ barΔ, ∃ n : ℕ,
      0 < ((mdpPolicyTransitionMatrix (onePacketKernel barΔ μ γ)
        (deterministicPolicyMatrix d)) ^ n) s (onePacketEmpty barΔ δ h1 hle) := by
  have hM := isStochasticMatrix_mdpPolicyTransitionMatrix
    (isMDPTransitionKernel_onePacketKernel hμ hγ) (isStochasticMatrix_deterministicPolicyMatrix d)
  rcases onePacketState_cases s with hs | hs | hs
  · exact ⟨s.aoi, s.aoi_pos, s.aoi_le, 0, by rw [← hs]; simp⟩
  · exact ⟨ageLimit barΔ 0, one_le_ageLimit s.hbar 0, ageLimit_le barΔ 0, 2, by
      rw [hs]; exact pos_pow_succ hM (pos_pow_succ hM (by simp)
        (pos_det_of_kernel_pos μ γ d (k_cs_pos (μ := μ) hγ s.aoi_pos s.aoi_le _)))
        (pos_det_of_kernel_pos μ γ d (k_se_pos (γ := γ) hμ (one_le_ageLimit s.hbar s.aoi)
          (ageLimit_le barΔ s.aoi) (Nat.zero_le _) _))⟩
  · exact ⟨ageLimit barΔ s.sampAge, one_le_ageLimit s.hbar s.sampAge, ageLimit_le barΔ s.sampAge,
      1, by
        rw [pow_one, hs]
        exact pos_det_of_kernel_pos μ γ d (k_se_pos (γ := γ) hμ s.aoi_pos s.aoi_le s.sampAge_le _)⟩

/-- **Weak accessibility (Definition 1 & Lemma 1 `\label{W_acc_con_1}`):** for every truncation
bound `1 ≤ barΔ` and every nontrivial service-rate pair `IsNontrivialRatePair μ γ`, the
`1-Packet` MDP kernel `onePacketKernel barΔ μ γ` is weakly accessible. -/
theorem isWeaklyAccessibleMDP_onePacketKernel {barΔ : ℕ} (hbar : 1 ≤ barΔ) {μ γ : ℝ}
    (hpair : IsNontrivialRatePair μ γ) :
    IsWeaklyAccessibleMDP (onePacketKernel barΔ μ γ) := by
  rcases isNontrivialRatePair_iff.mp hpair with ⟨hμ, hγ, _⟩
  let P := onePacketKernel barΔ μ γ; let e1 := onePacketEmpty barΔ 1 le_rfl hbar
  let M₀ := mdpPolicyTransitionMatrix P uniformPolicyMatrix
  have hP := isMDPTransitionKernel_onePacketKernel (barΔ := barΔ) hμ hγ
  have hM₀ := isStochasticMatrix_mdpPolicyTransitionMatrix hP isStochasticMatrix_uniformPolicyMatrix
  have hs_e1 (δ : ℕ) (h1 : 1 ≤ δ) (hle : δ ≤ barΔ) :
      0 < M₀ (onePacketSamp barΔ δ 0 h1 hle (Nat.zero_le _)) e1 :=
    (show onePacketEmpty barΔ (ageLimit barΔ 0) (one_le_ageLimit (h1.trans hle) 0)
      (ageLimit_le barΔ 0) = e1 by ext <;> simp [e1, ageLimit_zero_right hbar]) ▸
      pos_uniform_of_kernel_pos hμ hγ (k_se_pos hμ h1 hle (Nat.zero_le _) false)
  have hto_e1 (s : OnePacketState barΔ) : ∃ n : ℕ, 0 < (M₀ ^ n) s e1 := by
    rcases onePacketState_cases s with hs | hs | hs <;> rw [hs]
    · exact ⟨2, pos_pow_succ hM₀ (pos_pow_succ hM₀ (by simp)
        (pos_uniform_of_kernel_pos hμ hγ (k_es_pos hγ s.aoi_pos s.aoi_le)))
        (hs_e1 _ (one_le_ageLimit hbar s.aoi) (ageLimit_le barΔ s.aoi))⟩
    · exact ⟨2, pos_pow_succ hM₀ (pos_pow_succ hM₀ (by simp)
        (pos_uniform_of_kernel_pos hμ hγ (k_cs_pos hγ s.aoi_pos s.aoi_le false)))
        (hs_e1 _ (one_le_ageLimit hbar s.aoi) (ageLimit_le barΔ s.aoi))⟩
    · exact ⟨3, pos_pow_succ hM₀ (pos_pow_succ hM₀ (pos_pow_succ hM₀ (by simp)
        (pos_uniform_of_kernel_pos hμ hγ (k_se_pos (γ := γ) hμ s.aoi_pos s.aoi_le s.sampAge_le
          false))) (pos_uniform_of_kernel_pos hμ hγ (k_es_pos (μ := μ) hγ
        (one_le_ageLimit hbar s.sampAge) (ageLimit_le barΔ s.sampAge))))
        (hs_e1 _ (one_le_ageLimit hbar _) (ageLimit_le barΔ _))⟩
  have hU₀ : M₀.IsUnichain := (Matrix.isUnichain_iff_exists_forall_pow_pos hM₀).mpr ⟨e1, hto_e1⟩
  have h_e1_to_e (δ : ℕ) (h1 : 1 ≤ δ) (hle : δ ≤ barΔ) :
      0 < (M₀ ^ (δ - 1)) e1 (onePacketEmpty barΔ δ h1 hle) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h1; rw [Nat.add_sub_cancel]
    induction k with | zero => simp [e1] | succ k ih =>
      have heq : onePacketEmpty barΔ (ageLimit barΔ (k + 1)) (one_le_ageLimit hbar (k + 1))
          (ageLimit_le barΔ (k + 1)) = onePacketEmpty barΔ (k + 2) (by omega) hle := by
        ext <;> simp [ageLimit_of_lt (by omega : k + 1 < barΔ)]
      refine pos_pow_succ hM₀ (ih (by omega) (by omega))
        (pos_uniform_of_kernel_pos hμ hγ (a := false) ?_)
      rw [← heq, onePacketKernel_empty_false]; simp
  refine isWeaklyAccessibleMDP_of_unichain_policy hP isStochasticMatrix_uniformPolicyMatrix
    (fun _ _ ↦ by simp [uniformPolicyMatrix_apply]) hU₀ fun d s _ ↦ ?_
  obtain ⟨δ, h1, hle, n, hn⟩ := reaches_empty_under_det hμ hγ d s
  exact ⟨onePacketEmpty barΔ δ h1 hle, mem_uniqueClosedClass_of_mem_pow_pos hU₀
    (mem_uniqueClosedClass_of_forall_pow_pos hU₀ hto_e1) (h_e1_to_e δ h1 hle), n, hn⟩

/-! ### Section 4: Bellman Optimality and Relative Value Iteration Convergence -/

/-- Existence of an average-cost Bellman optimality solution `(g*, h*)` for the `1-Packet` MDP. -/
theorem exists_isAvgBellmanSol_onePacketKernel {barΔ : ℕ} (hbar : 1 ≤ barΔ) {μ γ : ℝ}
    (hpair : IsNontrivialRatePair μ γ) :
    ∃ (g : ℝ) (h : OnePacketState barΔ → ℝ),
      IsAvgBellmanSol (onePacketKernel barΔ μ γ) (onePacketCost barΔ μ γ) g h :=
  let _ : Nonempty (OnePacketState barΔ) := onePacketState_nonempty hbar
  (isWeaklyAccessibleMDP_onePacketKernel hbar hpair).exists_isAvgBellmanSol _

/-- Unique state-independent optimal average AoI `g*` for the `1-Packet` MDP. -/
noncomputable def onePacketOptimalAvgAoI (barΔ : ℕ) (μ γ : ℝ) : ℝ := by
  classical
  exact if h : 1 ≤ barΔ ∧ IsNontrivialRatePair μ γ then
    (exists_isAvgBellmanSol_onePacketKernel h.1 h.2).choose else 0

/-- Optimal relative value function `h*` paired with `onePacketOptimalAvgAoI`. -/
noncomputable def onePacketOptimalBias (barΔ : ℕ) (μ γ : ℝ) : OnePacketState barΔ → ℝ := by
  classical
  exact if h : 1 ≤ barΔ ∧ IsNontrivialRatePair μ γ then
    (exists_isAvgBellmanSol_onePacketKernel h.1 h.2).choose_spec.choose else 0

theorem isAvgBellmanSol_onePacketOptimal {barΔ : ℕ} (hbar : 1 ≤ barΔ) {μ γ : ℝ}
    (hpair : IsNontrivialRatePair μ γ) :
    IsAvgBellmanSol (onePacketKernel barΔ μ γ) (onePacketCost barΔ μ γ)
      (onePacketOptimalAvgAoI barΔ μ γ) (onePacketOptimalBias barΔ μ γ) := by
  classical
  have h : 1 ≤ barΔ ∧ IsNontrivialRatePair μ γ := ⟨hbar, hpair⟩
  rw [onePacketOptimalAvgAoI, onePacketOptimalBias, dite_eq_left h, dite_eq_left h]
  exact (exists_isAvgBellmanSol_onePacketKernel hbar hpair).choose_spec.choose_spec

/-- Any ACOE solution `(g, h)` on `onePacketKernel barΔ μ γ` has `g = onePacketOptimalAvgAoI`. -/
theorem eq_onePacketOptimalAvgAoI_of_isAvgBellmanSol {barΔ : ℕ} (hbar : 1 ≤ barΔ) {μ γ : ℝ}
    (hpair : IsNontrivialRatePair μ γ) {g : ℝ} {h : OnePacketState barΔ → ℝ}
    (hsol : IsAvgBellmanSol (onePacketKernel barΔ μ γ) (onePacketCost barΔ μ γ) g h) :
    g = onePacketOptimalAvgAoI barΔ μ γ :=
  let _ : Nonempty (OnePacketState barΔ) := onePacketState_nonempty hbar
  let hpair' := isNontrivialRatePair_iff.mp hpair
  eq_of_isAvgBellmanSol (isMDPTransitionKernel_onePacketKernel hpair'.1 hpair'.2.1)
    hsol (isAvgBellmanSol_onePacketOptimal hbar hpair)

/-- Admissible greedy deterministic rule extracted from `onePacketOptimalBias` via
`clamp1PRule`. -/
noncomputable def onePacketOptimalRule (barΔ : ℕ) (μ γ : ℝ) : OnePacketState barΔ → Bool :=
  clamp1PRule (avgGreedyRule (onePacketKernel barΔ μ γ) (onePacketCost barΔ μ γ)
    (onePacketOptimalBias barΔ μ γ))

theorem isAdmissible1PRule_onePacketOptimalRule (barΔ : ℕ) (μ γ : ℝ) :
    IsAdmissible1PRule (onePacketOptimalRule barΔ μ γ) := isAdmissible1PRule_clamp1PRule _

/-- Global state-independent optimality of `onePacketOptimalRule` over all admissible Markov
strategies `σ` in `\Pi_{1-Packet}` for every initial state `s₀` (`IsLeast`). -/
theorem onePacketOptimalAvgAoI_isLeast {barΔ : ℕ} (hbar : 1 ≤ barΔ) {μ γ : ℝ}
    (hpair : IsNontrivialRatePair μ γ) (s₀ : OnePacketState barΔ) :
    IsLeast ((fun σ ↦ onePacketAvgAoI barΔ μ γ σ s₀) '' {σ | IsAdmissible1PStrategy σ})
      (onePacketOptimalAvgAoI barΔ μ γ) := by
  have hpair' := isNontrivialRatePair_iff.mp hpair
  have hP := isMDPTransitionKernel_onePacketKernel (barΔ := barΔ) hpair'.1 hpair'.2.1
  have hsol := isAvgBellmanSol_onePacketOptimal hbar hpair
  let dstar := onePacketOptimalRule barΔ μ γ
  have hπstar := (isAdmissible1PPolicy_deterministic dstar).mpr
    (isAdmissible1PRule_onePacketOptimalRule barΔ μ γ)
  refine ⟨⟨fun _ ↦ deterministicPolicyMatrix dstar,
    by simpa only [Set.mem_ofPred_eq, isAdmissible1PStrategy_iff] using fun _ ↦ hπstar, ?_⟩, ?_⟩
  · dsimp only; rw [onePacketAvgAoI_eq_limsup_cost hpair'.1 hpair'.2.1
      (IsMarkovStrategy.stationary (isStochasticMatrix_deterministicPolicyMatrix dstar)) s₀]
    refine limsup_cesaro_deterministic_eq_of_isAvgBellmanSol hP hsol (fun s ↦ ?_) s₀
    simp only [dstar, onePacketOptimalRule, onePacketCost_clamp1PRule, onePacketKernel_clamp1PRule]
    exact avgGreedyRule_spec _ _ _ s
  · rintro _ ⟨σ, hσ, rfl⟩; dsimp only
    rw [onePacketAvgAoI_eq_limsup_cost hpair'.1 hpair'.2.1 hσ.isMarkovStrategy s₀]
    exact le_limsup_cesaro_mdpStrategy_of_isAvgBellmanSol hP hsol hσ.isMarkovStrategy s₀

private lemma all_reaches_of_empty_branches {barΔ : ℕ} {μ γ : ℝ} (hμ : IsServiceRate μ)
    (hγ : IsServiceRate γ) (hbar : 1 ≤ barΔ) (d : OnePacketState barΔ → Bool)
    (t : OnePacketState barΔ)
    (ht_bar : ∃ m, 0 < ((mdpPolicyTransitionMatrix (onePacketKernel barΔ μ γ)
      (deterministicPolicyMatrix d)) ^ m) (onePacketEmpty barΔ barΔ hbar le_rfl) t)
    (ht_true : ∀ (δ : ℕ) (h1 : 1 ≤ δ) (hle : δ ≤ barΔ), d (onePacketEmpty barΔ δ h1 hle) = true →
      ∃ m, 0 < ((mdpPolicyTransitionMatrix (onePacketKernel barΔ μ γ)
        (deterministicPolicyMatrix d)) ^ m) (onePacketEmpty barΔ δ h1 hle) t) :
    ∀ s : OnePacketState barΔ, ∃ n : ℕ, 0 < ((mdpPolicyTransitionMatrix
      (onePacketKernel barΔ μ γ) (deterministicPolicyMatrix d)) ^ n) s t := by
  let M := mdpPolicyTransitionMatrix (onePacketKernel barΔ μ γ) (deterministicPolicyMatrix d)
  have hM := isStochasticMatrix_mdpPolicyTransitionMatrix
    (isMDPTransitionKernel_onePacketKernel hμ hγ) (isStochasticMatrix_deterministicPolicyMatrix d)
  have h_empty (δ : ℕ) (h1 : 1 ≤ δ) (hle : δ ≤ barΔ) :
      ∃ m : ℕ, 0 < (M ^ m) (onePacketEmpty barΔ δ h1 hle) t := by
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' hle
    induction r generalizing δ with
    | zero =>
      exact (show onePacketEmpty barΔ δ h1 hle = onePacketEmpty barΔ barΔ hbar le_rfl by
        ext <;> simp; omega) ▸ ht_bar
    | succ r ih =>
      by_cases hdt : d (onePacketEmpty barΔ δ h1 hle) = true
      · exact ht_true δ h1 hle hdt
      · have hdf : d (onePacketEmpty barΔ δ h1 hle) = false := by cases hx : d _ <;> simp_all
        have hstep := pos_det_of_kernel_pos μ γ d (by
          rw [hdf, onePacketKernel_empty_false, ite_eq_left rfl]; norm_num :
            0 < onePacketKernel barΔ μ γ (onePacketEmpty barΔ δ h1 hle)
              (d (onePacketEmpty barΔ δ h1 hle)) (onePacketEmpty barΔ (ageLimit barΔ δ)
                (one_le_ageLimit (h1.trans hle) δ) (ageLimit_le barΔ δ)))
        have heq : onePacketEmpty barΔ (ageLimit barΔ δ) (one_le_ageLimit (h1.trans hle) δ)
            (ageLimit_le barΔ δ) = onePacketEmpty barΔ (δ + 1) (by omega) (by omega) := by
          ext <;> simp [ageLimit_of_lt (by omega : δ < barΔ)]
        obtain ⟨m, hm⟩ := ih (δ + 1) (by omega) (by omega) (by omega)
        exact ⟨1 + m, pos_pow_add hM ((pow_one M).symm ▸ (heq ▸ hstep)) hm⟩
  intro s; obtain ⟨δ, h1, hle, n, hn⟩ := reaches_empty_under_det hμ hγ d s
  obtain ⟨m, hm⟩ := h_empty δ h1 hle; exact ⟨n + m, pos_pow_add hM hn hm⟩

private lemma pow_ageLimit_chain {barΔ : ℕ}
    {M : Matrix (OnePacketState barΔ) (OnePacketState barΔ) ℝ} (hM : IsStochasticMatrix M)
    (F : ℕ → OnePacketState barΔ) (hstep : ∀ k, 0 < M (F k) (F (k + 1))) :
    0 < (M ^ barΔ) (F 0) (F barΔ) := by
  suffices h : ∀ k, 0 < (M ^ k) (F 0) (F k) from h barΔ
  intro k; induction k with | zero => simp | succ k ih => exact pos_pow_succ hM ih (hstep k)

private lemma det_unichain_of_mu_lt_one {barΔ : ℕ} (hbar : 1 ≤ barΔ) {μ γ : ℝ} (hμlt : μ < 1)
    (hμ : IsServiceRate μ) (hγ : IsServiceRate γ) (d : OnePacketState barΔ → Bool) :
    let M := mdpPolicyTransitionMatrix (onePacketKernel barΔ μ γ) (deterministicPolicyMatrix d)
    ∃ hU : M.IsUnichain, ∃ z ∈ hU.uniqueClosedClass, 0 < M z z := by
  let M := mdpPolicyTransitionMatrix (onePacketKernel barΔ μ γ) (deterministicPolicyMatrix d)
  have hM := isStochasticMatrix_mdpPolicyTransitionMatrix
    (isMDPTransitionKernel_onePacketKernel (barΔ := barΔ) hμ hγ)
    (isStochasticMatrix_deterministicPolicyMatrix d)
  let ebar := onePacketEmpty barΔ barΔ hbar le_rfl
  let sbar := onePacketSamp barΔ barΔ barΔ hbar le_rfl le_rfl
  have heq_s : onePacketSamp barΔ (ageLimit barΔ barΔ) (ageLimit barΔ barΔ)
      (one_le_ageLimit hbar barΔ) (ageLimit_le barΔ barΔ) (ageLimit_le barΔ barΔ) = sbar := by
    ext <;> simp [sbar]
  have heq_e : onePacketEmpty barΔ (ageLimit barΔ barΔ) (one_le_ageLimit hbar barΔ)
      (ageLimit_le barΔ barΔ) = ebar := by ext <;> simp [ebar]
  have hs_self (d0 Δ0 : ℕ) (h1 : 1 ≤ d0) (hl : d0 ≤ barΔ) (hs0 : Δ0 ≤ barΔ) :
      0 < M (onePacketSamp barΔ d0 Δ0 h1 hl hs0) (onePacketSamp barΔ (ageLimit barΔ d0)
        (ageLimit barΔ Δ0) (one_le_ageLimit hbar d0) (ageLimit_le barΔ d0)
        (ageLimit_le barΔ Δ0)) := pos_det_of_kernel_pos μ γ d (by
    rw [onePacketKernel_samp]
    exact add_pos_of_nonneg_of_pos (by split_ifs <;> linarith [hμ.pos])
      (by rw [ite_eq_left rfl]; linarith))
  have hs_chain (d0 Δ0 : ℕ) (h1 : 1 ≤ d0) (hl : d0 ≤ barΔ) (hs0 : Δ0 ≤ barΔ) :
      0 < (M ^ barΔ) (onePacketSamp barΔ d0 Δ0 h1 hl hs0) sbar := by
    let F : ℕ → OnePacketState barΔ := fun k ↦
      onePacketSamp barΔ ((ageLimit barΔ)^[k] d0) ((ageLimit barΔ)^[k] Δ0)
        (by rw [ageLimit_iterate_eq _ _ _ hl]; exact le_min (by omega) hbar)
        (by rw [ageLimit_iterate_eq _ _ _ hl]; exact min_le_right _ _)
        (by rw [ageLimit_iterate_eq _ _ _ hs0]; exact min_le_right _ _)
    exact (show F 0 = onePacketSamp barΔ d0 Δ0 h1 hl hs0 by ext <;> simp [F]) ▸
      (show F barΔ = sbar by ext <;> simp [F, sbar, ageLimit_iterate_eq, hl, hs0]) ▸
      pow_ageLimit_chain hM F fun k ↦ (show onePacketSamp barΔ (ageLimit barΔ
        ((ageLimit barΔ)^[k] d0)) (ageLimit barΔ ((ageLimit barΔ)^[k] Δ0)) (one_le_ageLimit hbar _)
        (ageLimit_le barΔ _) (ageLimit_le barΔ _) = F (k + 1) by
          ext <;> simp [F, Function.iterate_succ_apply']) ▸
        hs_self _ _ (F k).aoi_pos (F k).aoi_le (F k).sampAge_le
  have h_sbar_sbar : 0 < M sbar sbar := by
    have h := hs_self barΔ barΔ hbar le_rfl le_rfl; rwa [heq_s] at h
  have h_sbar_ebar : 0 < M sbar ebar :=
    heq_e ▸ pos_det_of_kernel_pos μ γ d (k_se_pos (γ := γ) hμ hbar le_rfl le_rfl _)
  have h_all_ebar := all_reaches_of_empty_branches hμ hγ hbar d ebar ⟨0, by simp [ebar]⟩
    fun δ h1 hle hdt ↦ ⟨1 + barΔ + 1, pos_pow_succ hM (pos_pow_add hM
      ((pow_one M).symm ▸ pos_det_of_kernel_pos μ γ d (hdt ▸ k_es_pos hγ h1 hle))
      (hs_chain _ 0 (one_le_ageLimit (h1.trans hle) δ) (ageLimit_le barΔ δ) (Nat.zero_le _)))
      h_sbar_ebar⟩
  have hU : M.IsUnichain := (Matrix.isUnichain_iff_exists_forall_pow_pos hM).mpr ⟨ebar, h_all_ebar⟩
  have hebar_mem := mem_uniqueClosedClass_of_forall_pow_pos hU h_all_ebar
  by_cases hde : d ebar = false
  · have h_loop : 0 < M ebar (onePacketEmpty barΔ (ageLimit barΔ barΔ) (one_le_ageLimit hbar barΔ)
        (ageLimit_le barΔ barΔ)) := pos_det_of_kernel_pos μ γ d
      (by rw [hde, onePacketKernel_empty_false, ite_eq_left rfl]; norm_num)
    rw [heq_e] at h_loop; exact ⟨hU, ebar, hebar_mem, h_loop⟩
  · have hdt : d ebar = true := by cases hx : d ebar <;> simp_all
    have heq : onePacketSamp barΔ (ageLimit barΔ barΔ) 0 (one_le_ageLimit hbar barΔ)
        (ageLimit_le barΔ barΔ) (Nat.zero_le _) =
        onePacketSamp barΔ barΔ 0 hbar le_rfl (Nat.zero_le _) := by ext <;> simp
    have h_ebar_snext : 0 < M ebar (onePacketSamp barΔ barΔ 0 hbar le_rfl (Nat.zero_le _)) :=
      heq ▸ pos_det_of_kernel_pos μ γ d (hdt ▸ k_es_pos (μ := μ) hγ hbar le_rfl)
    exact ⟨hU, sbar, mem_uniqueClosedClass_of_mem_pow_pos hU hebar_mem (pos_pow_add hM
      ((pow_one M).symm ▸ h_ebar_snext)
      (hs_chain barΔ 0 hbar le_rfl (Nat.zero_le _))), h_sbar_sbar⟩

private lemma greedy_rule_unichain_mu_one {barΔ : ℕ} (hbar : 2 ≤ barΔ) {γ : ℝ}
    (hγ : IsServiceRate γ) (hγlt : γ < 1) {d : OnePacketState barΔ → Bool}
    (hd : ∀ s, onePacketOptimalAvgAoI barΔ 1 γ + onePacketOptimalBias barΔ 1 γ s =
      onePacketCost barΔ 1 γ s (d s) + ∑ s', onePacketKernel barΔ 1 γ s (d s) s' *
        onePacketOptimalBias barΔ 1 γ s') :
    let M := mdpPolicyTransitionMatrix (onePacketKernel barΔ 1 γ) (deterministicPolicyMatrix d)
    ∃ hU : M.IsUnichain, ∃ z ∈ hU.uniqueClosedClass, 0 < M z z := by
  let P := onePacketKernel barΔ 1 γ; let c := onePacketCost barΔ 1 γ
  let M := mdpPolicyTransitionMatrix P (deterministicPolicyMatrix d)
  have hbar1 : 1 ≤ barΔ := by omega
  have hmu1 : IsServiceRate (1 : ℝ) := by simp
  have hP := isMDPTransitionKernel_onePacketKernel (barΔ := barΔ) hmu1 hγ
  have hM := isStochasticMatrix_mdpPolicyTransitionMatrix hP
    (isStochasticMatrix_deterministicPolicyMatrix d)
  have h_ec_k {d0 : ℕ} (h1 : 1 ≤ d0) (hl : d0 ≤ barΔ) :
      0 < onePacketKernel barΔ 1 γ (onePacketEmpty barΔ d0 h1 hl) true (onePacketCtrl barΔ
        (ageLimit barΔ d0) (one_le_ageLimit hbar1 d0) (ageLimit_le barΔ d0)) := by
    rw [onePacketKernel_empty_true]
    exact add_pos_of_nonneg_of_pos (by split_ifs <;> linarith [hγ.pos])
      (by rw [ite_eq_left rfl]; linarith)
  have h_cc_k {d0 : ℕ} (h1 : 1 ≤ d0) (hl : d0 ≤ barΔ) (a : Bool) :
      0 < onePacketKernel barΔ 1 γ (onePacketCtrl barΔ d0 h1 hl) a (onePacketCtrl barΔ
        (ageLimit barΔ d0) (one_le_ageLimit hbar1 d0) (ageLimit_le barΔ d0)) := by
    rw [onePacketKernel_ctrl]
    exact add_pos_of_nonneg_of_pos (by split_ifs <;> linarith [hγ.pos])
      (by rw [ite_eq_left rfl]; linarith)
  have hopt_lt : onePacketOptimalAvgAoI barΔ 1 γ < (barΔ : ℝ) := by
    let dZW : OnePacketState barΔ → Bool := fun s ↦ s.canSend
    let MZW := mdpPolicyTransitionMatrix P (deterministicPolicyMatrix dZW)
    have hπZW := isStochasticMatrix_deterministicPolicyMatrix dZW
    have hMZW := isStochasticMatrix_mdpPolicyTransitionMatrix hP hπZW
    let t1 := onePacketEmpty barΔ 1 le_rfl hbar1
    have h_all_to_t1 (s : OnePacketState barΔ) : ∃ n : ℕ, 0 < (MZW ^ n) s t1 := by
      obtain ⟨δ, h1, hle, n, hn⟩ := reaches_empty_under_det hmu1 hγ dZW s
      have heq : onePacketEmpty barΔ (ageLimit barΔ 0) (one_le_ageLimit hbar1 0)
          (ageLimit_le barΔ 0) = t1 := by ext <;> simp [t1, ageLimit_zero_right hbar1]
      exact ⟨n + 2, pos_pow_succ hMZW (pos_pow_succ hMZW hn (pos_det_of_kernel_pos 1 γ dZW
        ((show dZW (onePacketEmpty barΔ δ h1 hle) = true from rfl) ▸
          k_es_pos (μ := 1) hγ h1 hle)))
        (heq ▸ pos_det_of_kernel_pos 1 γ dZW (k_se_pos (γ := γ) hmu1
          (one_le_ageLimit hbar1 δ) (ageLimit_le barΔ δ) (Nat.zero_le _) _))⟩
    have hU_ZW : MZW.IsUnichain :=
      (Matrix.isUnichain_iff_exists_forall_pow_pos hMZW).mpr ⟨t1, h_all_to_t1⟩
    let s0 := onePacketSamp barΔ 2 0 (by omega) hbar (Nat.zero_le _)
    have hs0_mem : s0 ∈ hU_ZW.uniqueClosedClass := by
      refine mem_uniqueClosedClass_of_mem_pow_pos hU_ZW
        (mem_uniqueClosedClass_of_forall_pow_pos hU_ZW h_all_to_t1) (n := 1) ?_
      have heq : onePacketSamp barΔ (ageLimit barΔ 1) 0 (one_le_ageLimit hbar1 1)
          (ageLimit_le barΔ 1) (Nat.zero_le _) = s0 := by
        ext <;> simp [s0, ageLimit_of_lt (by omega : 1 < barΔ)]
      rw [pow_one]; exact heq ▸ pos_det_of_kernel_pos 1 γ dZW
        ((show dZW t1 = true from rfl) ▸ k_es_pos (μ := 1) hγ le_rfl hbar1)
    have hcost_le (s : OnePacketState barΔ) : c s (dZW s) ≤ (barΔ : ℝ) := by
      rcases onePacketState_cases s with hs | hs | hs <;> rw [hs]
      · simp only [c, onePacketCost_empty]; exact_mod_cast ageLimit_le barΔ s.aoi
      · simp only [c, onePacketCost_ctrl]; exact_mod_cast ageLimit_le barΔ s.aoi
      · simp only [c, onePacketCost_samp]; ring_nf; exact_mod_cast ageLimit_le barΔ s.sampAge
    have havg_lt : policyAverageCost c hU_ZW < (barΔ : ℝ) := by
      rw [policyAverageCost_deterministic,
        show (barΔ : ℝ) = ∑ s : OnePacketState barΔ, policyStationary hU_ZW s * (barΔ : ℝ) by
          rw [← Finset.sum_mul, (isProbDist_policyStationary hU_ZW).sum_eq_one, one_mul]]
      refine Finset.sum_lt_sum (fun s _ ↦ mul_le_mul_of_nonneg_left (hcost_le s)
        ((isProbDist_policyStationary hU_ZW).nonneg s)) ⟨s0, Finset.mem_univ s0, ?_⟩
      have hc0 : c s0 (dZW s0) = 1 := by
        simp only [c, s0, onePacketCost_samp, ageLimit_zero_right hbar1]; norm_num
      exact mul_lt_mul_of_pos_left (by rw [hc0]; exact_mod_cast (by omega : 1 < barΔ))
        ((policyStationary_pos_iff_mem_uniqueClosedClass hU_ZW s0).mpr hs0_mem)
    have hpair := isNontrivialRatePair_iff.mpr ⟨hmu1, hγ, by simp [hγlt.ne]⟩
    have hle := le_limsup_cesaro_mdpStrategy_of_isAvgBellmanSol hP
      (isAvgBellmanSol_onePacketOptimal hbar1 hpair) (IsMarkovStrategy.stationary hπZW) t1
    have hlim := (tendsto_cesaro_strategy_stationary_policyAverageCost c hU_ZW t1).limsup_eq
    linarith
  let ebar := onePacketEmpty barΔ barΔ hbar1 le_rfl
  let cbar := onePacketCtrl barΔ barΔ hbar1 le_rfl
  have hd_ebar : d ebar = true := by
    by_contra hfalse; have hdf : d ebar = false := by cases hx : d ebar <;> simp_all
    have hde := hd ebar
    have hsum_bar : ∑ s', P ebar false s' * onePacketOptimalBias barΔ 1 γ s' =
        onePacketOptimalBias barΔ 1 γ ebar := by
      have heq : onePacketEmpty barΔ (ageLimit barΔ barΔ) (one_le_ageLimit hbar1 barΔ)
          (ageLimit_le barΔ barΔ) = ebar := by ext <;> simp [ebar]
      simpa only [P, ebar, heq] using
        sum_onePacketKernel_empty_false 1 γ (onePacketOptimalBias barΔ 1 γ) hbar1 le_rfl
    have hc_bar : onePacketCost barΔ 1 γ ebar false = (barΔ : ℝ) := by
      simp [ebar, onePacketCost_empty]
    rw [hdf, hc_bar, hsum_bar] at hde; linarith
  have heq_c : onePacketCtrl barΔ (ageLimit barΔ barΔ) (one_le_ageLimit hbar1 barΔ)
      (ageLimit_le barΔ barΔ) = cbar := by ext <;> simp [cbar]
  have h_cbar_cbar : 0 < M cbar cbar := by
    have h := pos_det_of_kernel_pos 1 γ d (h_cc_k hbar1 le_rfl _); rwa [heq_c] at h
  have h_ec : 0 < M ebar cbar := by
    have h := pos_det_of_kernel_pos 1 γ d (hd_ebar ▸ h_ec_k hbar1 le_rfl); rwa [heq_c] at h
  have hc_chain {d0 : ℕ} (h1 : 1 ≤ d0) (hl : d0 ≤ barΔ) :
      0 < (M ^ barΔ) (onePacketCtrl barΔ d0 h1 hl) cbar := by
    let F : ℕ → OnePacketState barΔ := fun k ↦ onePacketCtrl barΔ ((ageLimit barΔ)^[k] d0)
      (by rw [ageLimit_iterate_eq _ _ _ hl]; exact le_min (by omega) hbar1)
      (by rw [ageLimit_iterate_eq _ _ _ hl]; exact min_le_right _ _)
    exact (show F 0 = onePacketCtrl barΔ d0 h1 hl by ext <;> simp [F]) ▸
      (show F barΔ = cbar by ext <;> simp [F, cbar, ageLimit_iterate_eq, hl]) ▸
      pow_ageLimit_chain hM F fun k ↦ (show onePacketCtrl barΔ (ageLimit barΔ
        ((ageLimit barΔ)^[k] d0)) (one_le_ageLimit hbar1 _) (ageLimit_le barΔ _) = F (k + 1) by
          ext <;> simp [F, Function.iterate_succ_apply']) ▸
        pos_det_of_kernel_pos 1 γ d (h_cc_k (F k).aoi_pos (F k).aoi_le _)
  have h_all_cbar := all_reaches_of_empty_branches hmu1 hγ hbar1 d cbar ⟨1, by rwa [pow_one]⟩
    fun δ h1 hle hdt ↦ ⟨1 + barΔ, pos_pow_add hM
      ((pow_one M).symm ▸ pos_det_of_kernel_pos 1 γ d (hdt ▸ h_ec_k h1 hle))
      (hc_chain (one_le_ageLimit (h1.trans hle) δ) (ageLimit_le barΔ δ))⟩
  have hU : M.IsUnichain := (Matrix.isUnichain_iff_exists_forall_pow_pos hM).mpr ⟨cbar, h_all_cbar⟩
  exact ⟨hU, cbar, mem_uniqueClosedClass_of_forall_pow_pos hU h_all_cbar, h_cbar_cbar⟩

/-- **Global convergence of Relative Value Iteration (`\label{RVI_conver}`):** for every
`1 ≤ barΔ`, nontrivial `μ, γ`, and `s_ref : OnePacketState barΔ`, `rviValueIter` converges to an
ACOE solution `V_inf` attaining `onePacketOptimalAvgAoI barΔ μ γ` at `s_ref`, with vanishing step
differences and eventual optimality of all RVI-greedy deterministic policies. -/
theorem tendsto_rvi_onePacketKernel {barΔ : ℕ} (hbar : 1 ≤ barΔ) {μ γ : ℝ}
    (hpair : IsNontrivialRatePair μ γ) (s_ref : OnePacketState barΔ) :
    ∃ V_inf : OnePacketState barΔ → ℝ,
      Tendsto (rviValueIter (onePacketKernel barΔ μ γ) (onePacketCost barΔ μ γ) s_ref)
        atTop (𝓝 V_inf) ∧
      Tendsto (fun k ↦ @supNormDist _ _ ⟨s_ref⟩
          (rviValueIter (onePacketKernel barΔ μ γ) (onePacketCost barΔ μ γ) s_ref (k + 1))
          (rviValueIter (onePacketKernel barΔ μ γ) (onePacketCost barΔ μ γ) s_ref k))
        atTop (𝓝 0) ∧
      (V_inf s_ref = onePacketOptimalAvgAoI barΔ μ γ ∧
        IsAvgBellmanSol (onePacketKernel barΔ μ γ) (onePacketCost barΔ μ γ)
          (onePacketOptimalAvgAoI barΔ μ γ) V_inf) ∧
      (∃ K : ℕ, ∀ k ≥ K, ∀ d : OnePacketState barΔ → Bool,
        (∀ s, onePacketCost barΔ μ γ s (d s) + ∑ s', onePacketKernel barΔ μ γ s (d s) s' *
              rviValueIter (onePacketKernel barΔ μ γ) (onePacketCost barΔ μ γ) s_ref k s' =
          avgBellmanOp (onePacketKernel barΔ μ γ) (onePacketCost barΔ μ γ)
            (rviValueIter (onePacketKernel barΔ μ γ) (onePacketCost barΔ μ γ) s_ref k) s) →
        ∀ s, onePacketOptimalAvgAoI barΔ μ γ + V_inf s =
          onePacketCost barΔ μ γ s (d s) +
            ∑ s', onePacketKernel barΔ μ γ s (d s) s' * V_inf s') := by
  rcases isNontrivialRatePair_iff.mp hpair with ⟨hμ, hγ, hne⟩
  by_cases hbar1 : barΔ = 1
  · subst hbar1; let P := onePacketKernel 1 μ γ; let c := onePacketCost 1 μ γ
    have hP := isMDPTransitionKernel_onePacketKernel (barΔ := 1) hμ hγ
    have hc_one (s : OnePacketState 1) (a : Bool) : c s a = 1 := by
      simp only [c, onePacketCost_apply]
      calc ∑ s' : OnePacketState 1, P s a s' * (s'.aoi : ℝ)
          = ∑ s' : OnePacketState 1, P s a s' * 1 := Finset.sum_congr rfl fun s' _ ↦ by
            have := s'.aoi_pos; have := s'.aoi_le; rw [show s'.aoi = 1 by omega, Nat.cast_one]
        _ = 1 := by simpa only [mul_one] using hP.sum_eq_one s a
    have hT_const (α : ℝ) (s : OnePacketState 1) : avgBellmanOp P c (fun _ ↦ α) s = 1 + α := by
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
    have hg_eq := eq_onePacketOptimalAvgAoI_of_isAvgBellmanSol le_rfl hpair hsol_one
    refine ⟨fun _ ↦ (1 : ℝ), tendsto_const_nhds.congr' ?_, tendsto_const_nhds.congr' ?_,
      ⟨hg_eq, hg_eq ▸ hsol_one⟩, ⟨1, fun k hk d _ s ↦ ?_⟩⟩
    · filter_upwards [eventually_ge_atTop 1] with k hk; exact (hR_one k hk).symm
    · filter_upwards [eventually_ge_atTop 1] with k hk
      rw [hR_one k hk, hR_one (k + 1) (by omega), @supNormDist_self _ _ ⟨s_ref⟩ _]
    · change onePacketOptimalAvgAoI 1 μ γ + (1 : ℝ) = c s (d s) + ∑ s', P s (d s) s' * 1
      rw [← hg_eq, hc_one s (d s), ← Finset.sum_mul, hP.sum_eq_one s (d s), one_mul]
  · have hbar2 : 2 ≤ barΔ := by omega
    let _ : Nonempty (OnePacketState barΔ) := ⟨s_ref⟩
    have hP := isMDPTransitionKernel_onePacketKernel (barΔ := barΔ) hμ hγ
    have hsol := isAvgBellmanSol_onePacketOptimal hbar hpair
    let dstar := onePacketOptimalRule barΔ μ γ
    have hdstar (s : OnePacketState barΔ) :
        onePacketOptimalAvgAoI barΔ μ γ + onePacketOptimalBias barΔ μ γ s =
        onePacketCost barΔ μ γ s (dstar s) + ∑ s', onePacketKernel barΔ μ γ s (dstar s) s' *
          onePacketOptimalBias barΔ μ γ s' := by
      simp only [dstar, onePacketOptimalRule, onePacketCost_clamp1PRule,
        onePacketKernel_clamp1PRule, avgGreedyRule_spec, ← avgBellmanOp_apply]
      exact (isAvgBellmanSol_iff_avgBellmanOp _ _ _ _).mp hsol s
    have hUnichain : ∀ (d : OnePacketState barΔ → Bool),
        (∀ s, onePacketOptimalAvgAoI barΔ μ γ + onePacketOptimalBias barΔ μ γ s =
          onePacketCost barΔ μ γ s (d s) + ∑ s', onePacketKernel barΔ μ γ s (d s) s' *
            onePacketOptimalBias barΔ μ γ s') →
        let M := mdpPolicyTransitionMatrix (onePacketKernel barΔ μ γ)
          (deterministicPolicyMatrix d)
        ∃ hU : M.IsUnichain, ∃ z ∈ hU.uniqueClosedClass, 0 < M z z := by
      rcases lt_or_eq_of_le hμ.le_one with hμlt | rfl
      · exact fun d _ ↦ det_unichain_of_mu_lt_one hbar hμlt hμ hγ d
      · exact fun d hd ↦ greedy_rule_unichain_mu_one hbar2 hγ
          (lt_of_le_of_ne hγ.le_one fun h ↦ hne (by simp [h])) hd
    obtain ⟨hU, z, hz, hloop⟩ := hUnichain dstar hdstar
    exact tendsto_rviValueIter_of_bellmanGreedy_unichain hP hsol (fun d hd ↦ (hUnichain d hd).1)
      ⟨dstar, hdstar, hU, tendsto_pow_mulVec_of_uniqueClosedClass_diag_pos hU hz hloop⟩ s_ref

/-! ### Section 5: Source-Proof Errata Witnesses (`main.tex:501-503, 544-546`) -/

/-- Counterexample to `main.tex:501-503`: for `2 ≤ barΔ`, under `fun _ ↦ false`, neither
`(barΔ, 1, 0, ★)` nor `(barΔ, 0, 1, barΔ)` is reachable from `(1, 0, 0, ★)`. -/
theorem onePacket_alwaysIdle_not_reaches_ctrl_and_samp {barΔ : ℕ} (hbar : 2 ≤ barΔ) (μ γ : ℝ) :
    let d : OnePacketState barΔ → Bool := fun _ ↦ false
    let M := mdpPolicyTransitionMatrix (onePacketKernel barΔ μ γ) (deterministicPolicyMatrix d)
    IsAdmissible1PRule d ∧
      (∀ n : ℕ, (M ^ n) (onePacketEmpty barΔ 1 le_rfl (by omega))
        (onePacketCtrl barΔ barΔ (by omega) le_rfl) = 0) ∧
      (∀ n : ℕ, (M ^ n) (onePacketEmpty barΔ 1 le_rfl (by omega))
        (onePacketSamp barΔ barΔ barΔ (by omega) le_rfl le_rfl) = 0) := by
  intro d M
  let A : Set (OnePacketState barΔ) := {s | s.ctrlBusy = false ∧ s.sampBusy = false}
  have hA : ∀ x ∈ A, ∀ y ∉ A, M x y = 0 := fun x hx y hy ↦ by
    dsimp only [M]; rw [mdpPolicyTransitionMatrix_deterministicPolicyMatrix _ d x y]
    rcases onePacketState_cases x with h | h | h
    · rw [h, onePacketKernel_empty_false, ite_eq_right_iff]; rintro rfl
      exact False.elim (hy ⟨onePacketEmpty_ctrlBusy, onePacketEmpty_sampBusy⟩)
    · simp [A, show x.ctrlBusy = true by rw [h]; exact onePacketCtrl_ctrlBusy] at hx
    · simp [A, show x.sampBusy = true by rw [h]; exact onePacketSamp_sampBusy] at hx
  exact ⟨fun _ _ ↦ rfl, fun n ↦ pow_eq_zero_of_closed M A hA ⟨rfl, rfl⟩ (by simp [A]) n,
    fun n ↦ pow_eq_zero_of_closed M A hA ⟨rfl, rfl⟩ (by simp [A]) n⟩

/-- Counterexample to `main.tex:501-503, 544-546`: for `barΔ = 2, μ = 1, γ = 1 / 2`, the
admissible threshold policy `d(s) = (s.canSend ∧ s.aoi = 1)` is not `Matrix.IsUnichain`. -/
theorem onePacket_thresholdOne_not_isUnichain :
    let barΔ := 2
    let d : OnePacketState barΔ → Bool := fun s ↦ decide (s.canSend = true ∧ s.aoi = 1)
    let M := mdpPolicyTransitionMatrix (onePacketKernel barΔ 1 (1 / 2))
      (deterministicPolicyMatrix d)
    IsAdmissible1PRule d ∧ ¬ M.IsUnichain := by
  intro barΔ d M; refine ⟨fun s hs ↦ by simp [d, hs], fun hU ↦ ?_⟩
  have hM := isStochasticMatrix_mdpPolicyTransitionMatrix
    (isMDPTransitionKernel_onePacketKernel (by simp : IsServiceRate (1 : ℝ))
      (isServiceRate_iff.mpr (by norm_num) : IsServiceRate (1 / 2 : ℝ)))
    (isStochasticMatrix_deterministicPolicyMatrix d)
  obtain ⟨y, hy⟩ := (Matrix.isUnichain_iff_exists_forall_pow_pos hM).mp hU
  let e2 := onePacketEmpty 2 2 (by omega) le_rfl; let e1 := onePacketEmpty 2 1 le_rfl (by omega)
  have hstay : ∀ x ∈ ({e2} : Set (OnePacketState 2)), ∀ z ∉ ({e2} : Set (OnePacketState 2)),
      M x z = 0 := by
    rintro x rfl z hz; dsimp only [M]
    rw [mdpPolicyTransitionMatrix_deterministicPolicyMatrix _ d e2 z,
      show d e2 = false by simp [d, e2], onePacketKernel_empty_false, ite_eq_right_iff]
    intro heq; exact False.elim (hz (by rw [heq]; ext <;> simp [e2, barΔ]))
  have hye2 : y = e2 := by
    obtain ⟨n, hn⟩ := hy e2; by_contra hne
    linarith [pow_eq_zero_of_closed M {e2} hstay rfl hne n]
  subst hye2
  let C : Set (OnePacketState 2) := {e1,
    onePacketCtrl 2 2 (by omega) le_rfl, onePacketSamp 2 2 0 (by omega) le_rfl (Nat.zero_le _)}
  have hC : ∀ s ∈ C, ∀ w ∉ C, M s w = 0 := fun s hs w hw ↦ by
    dsimp only [M]; rw [mdpPolicyTransitionMatrix_deterministicPolicyMatrix _ d s w]
    rcases hs with rfl | rfl | rfl
    · rw [show d e1 = true from rfl, onePacketKernel_empty_true,
        ite_eq_right fun h ↦ hw (Or.inr (Or.inr (by rw [h]; ext <;> simp [barΔ, ageLimit_def]))),
        ite_eq_right fun h ↦ hw (Or.inr (Or.inl (by rw [h]; ext <;> simp [barΔ, ageLimit_def])))]
      ring
    · rw [onePacketKernel_ctrl,
        ite_eq_right fun heq ↦ hw (Or.inr (Or.inr (by rw [heq]; ext <;> simp [barΔ]))),
        ite_eq_right fun heq ↦ hw (Or.inr (Or.inl (by rw [heq]; ext <;> simp [barΔ])))]
      ring
    · rw [onePacketKernel_samp,
        ite_eq_right fun heq ↦ hw (Or.inl (by rw [heq]; ext <;> simp [e1, barΔ, ageLimit_def]))]
      simp
  obtain ⟨m, hm⟩ := hy e1
  have he2_not : e2 ∉ C := by
    rintro (h | h | h) <;>
      [exact absurd (congrArg OnePacketState.aoi h) (by simp [e1, e2]);
       exact absurd (congrArg OnePacketState.ctrlBusy h) (by simp [e2]);
       exact absurd (congrArg OnePacketState.sampBusy h) (by simp [e2])]
  linarith [pow_eq_zero_of_closed M C hC (Or.inl rfl) he2_not m]

end Papers.arxiv_2208_06177
