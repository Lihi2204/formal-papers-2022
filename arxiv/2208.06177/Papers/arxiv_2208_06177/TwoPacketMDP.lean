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
# Section IV-B 2-Packet MDP Model, Admissibility, Cost, and Reachability Primitives

Section IV-B (`\label{sec_2P_control}`, `arXiv:2208.06177v2`, standard Lean axioms):
1. `TwoPacketState barΔ`: 7-tuple `(δ, e_b, e_s, E_b, E_s, Δ_b, Δ_s)`, `Fintype`, `canSend`,
   6 constructors, and `twoPacketState_cases`.
2. `twoPacketRawKernel` (Eqs. 13a–13f), clamped `twoPacketKernel`, `IsMDPTransitionKernel`,
   branch evaluations, and `twoPacketCost`.
3. `IsAdmissible2PRule`/`IsAdmissible2PPolicy`/`IsAdmissible2PStrategy`, clamping maps, raw-kernel
   equivalence, and `twoPacketAvgAoI_eq_limsup_cost` (Eq. 14).
4. Reachability primitives under `uniformPolicyMatrix` and deterministic rules `d`.

## Source correspondence
* Section IV-B.1–3 (`main.tex:561-655`, Eqs. 13a–14): `TwoPacketState`, `twoPacketRawKernel`,
  `twoPacketKernel`, `twoPacketCost`, `twoPacketAvgAoI_eq_limsup_cost`.
-/

public section
namespace Papers.arxiv_2208_06177
open Filter Finset Matrix ProbabilityTheory Topology
open scoped Topology

/-! ### Section 1: 7-Tuple State Space `TwoPacketState` -/

/-- State `(δ, e_b, e_s, E_b, E_s, Δ_b, Δ_s)` of the `2-Packet` system truncated at `barΔ`. -/
@[ext] structure TwoPacketState (barΔ : ℕ) where
  /-- Current Age of Information `δ ∈ {1, ..., barΔ}` at the sink. -/
  aoi : ℕ
  /-- Binary occupancy indicator `e_b` for the controller buffer (`1` iff queued). -/
  ctrlBuf : Bool
  /-- Binary occupancy indicator `e_s` for the controller server. -/
  ctrlSrv : Bool
  /-- Binary occupancy indicator `E_b` for the sampler buffer (`1` iff queued). -/
  sampBuf : Bool
  /-- Binary occupancy indicator `E_s` for the sampler server. -/
  sampSrv : Bool
  /-- Age `Δ_b` of the buffered status update (`0` encodes `★` when `sampBuf = false`). -/
  sampBufAge : ℕ
  /-- Age `Δ_s` of the status update in service (`0` encodes `★` when `sampSrv = false`). -/
  sampSrvAge : ℕ
  aoi_pos : 1 ≤ aoi
  aoi_le : aoi ≤ barΔ
  ctrlBuf_imp_srv : ctrlBuf = true → ctrlSrv = true
  sampBuf_imp_srv : sampBuf = true → sampSrv = true
  active_le_two : (if ctrlBuf then 1 else 0) + (if ctrlSrv then 1 else 0) +
    (if sampBuf then 1 else 0) + (if sampSrv then 1 else 0) ≤ 2
  sampBufAge_le : sampBufAge ≤ barΔ
  sampBufAge_zero : sampBuf = false → sampBufAge = 0
  sampSrvAge_le : sampSrvAge ≤ barΔ
  sampSrvAge_zero : sampSrv = false → sampSrvAge = 0
  deriving DecidableEq

/-- `TwoPacketState barΔ` is finite via equivalence with a subtype of `Fin × Bool⁴ × Fin²`. -/
instance instFintypeTwoPacketState (barΔ : ℕ) : Fintype (TwoPacketState barΔ) :=
  let rep := { p : Fin barΔ × Bool × Bool × Bool × Bool × Fin (barΔ + 1) × Fin (barΔ + 1) //
    (p.2.1 = true → p.2.2.1 = true) ∧ (p.2.2.2.1 = true → p.2.2.2.2.1 = true) ∧
    (if p.2.1 then 1 else 0) + (if p.2.2.1 then 1 else 0) + (if p.2.2.2.1 then 1 else 0) +
      (if p.2.2.2.2.1 then 1 else 0) ≤ 2 ∧ (p.2.2.2.1 = false → p.2.2.2.2.2.1.val = 0) ∧
    (p.2.2.2.2.1 = false → p.2.2.2.2.2.2.val = 0) }
  let eqv : TwoPacketState barΔ ≃ rep :=
    { toFun := fun s ↦ ⟨(⟨s.aoi - 1, by have := s.aoi_pos; have := s.aoi_le; omega⟩, s.ctrlBuf,
        s.ctrlSrv, s.sampBuf, s.sampSrv, ⟨s.sampBufAge, Nat.lt_succ_of_le s.sampBufAge_le⟩,
        ⟨s.sampSrvAge, Nat.lt_succ_of_le s.sampSrvAge_le⟩), ⟨s.ctrlBuf_imp_srv,
        s.sampBuf_imp_srv, s.active_le_two, s.sampBufAge_zero, s.sampSrvAge_zero⟩⟩
      invFun := fun p ↦ ⟨p.1.1.val + 1, p.1.2.1, p.1.2.2.1, p.1.2.2.2.1, p.1.2.2.2.2.1,
        p.1.2.2.2.2.2.1.val, p.1.2.2.2.2.2.2.val, Nat.le_add_left 1 _, p.1.1.isLt, p.2.1, p.2.2.1,
        p.2.2.2.1, Nat.le_of_lt_succ p.1.2.2.2.2.2.1.isLt, p.2.2.2.2.1,
        Nat.le_of_lt_succ p.1.2.2.2.2.2.2.isLt, p.2.2.2.2.2⟩
      left_inv := fun s ↦ by ext <;> dsimp; exact Nat.sub_add_cancel s.aoi_pos
      right_inv := fun p ↦ by
        apply Subtype.ext; rcases p with ⟨⟨⟨_, _⟩, _, _, _, _, ⟨_, _⟩, ⟨_, _⟩⟩, _⟩; simp }
  let _ : Fintype rep := Subtype.fintype _; Fintype.ofEquiv rep eqv.symm

theorem TwoPacketState.hbar {barΔ : ℕ} (s : TwoPacketState barΔ) : 1 ≤ barΔ :=
  s.aoi_pos.trans s.aoi_le
/-- Admissibility guard: true iff fewer than two requests are active (`main.tex:588`). -/
def TwoPacketState.canSend {barΔ : ℕ} (s : TwoPacketState barΔ) : Bool :=
  !((s.ctrlBuf && s.ctrlSrv) || (s.ctrlSrv && s.sampSrv) || (s.sampBuf && s.sampSrv))
theorem TwoPacketState.canSend_def {barΔ : ℕ} (s : TwoPacketState barΔ) : s.canSend =
    !((s.ctrlBuf && s.ctrlSrv) || (s.ctrlSrv && s.sampSrv) || (s.sampBuf && s.sampSrv)) := by
  simp [TwoPacketState.canSend]

/-- Constructor for occupancy `(0, 0, 0, 0)`. -/
def twoPacketEmpty (b d : ℕ) (h1 : 1 ≤ d) (hle : d ≤ b) : TwoPacketState b :=
  ⟨d, false, false, false, false, 0, 0, h1, hle, (by decide), (by decide), (by decide),
    Nat.zero_le _, (fun _ ↦ rfl), Nat.zero_le _, (fun _ ↦ rfl)⟩
/-- Constructor for occupancy `(1, 1, 0, 0)`. -/
def twoPacketCtrlFull (b d : ℕ) (h1 : 1 ≤ d) (hle : d ≤ b) : TwoPacketState b :=
  ⟨d, true, true, false, false, 0, 0, h1, hle, (fun _ ↦ rfl), (by decide), (by decide),
    Nat.zero_le _, (fun _ ↦ rfl), Nat.zero_le _, (fun _ ↦ rfl)⟩
/-- Constructor for occupancy `(0, 1, 0, 0)`. -/
def twoPacketCtrlOnly (b d : ℕ) (h1 : 1 ≤ d) (hle : d ≤ b) : TwoPacketState b :=
  ⟨d, false, true, false, false, 0, 0, h1, hle, (by decide), (by decide), (by decide),
    Nat.zero_le _, (fun _ ↦ rfl), Nat.zero_le _, (fun _ ↦ rfl)⟩
/-- Constructor for occupancy `(0, 1, 0, 1)`. -/
def twoPacketBothSrv (b d s : ℕ) (h1 : 1 ≤ d) (hle : d ≤ b) (hs : s ≤ b) : TwoPacketState b :=
  ⟨d, false, true, false, true, 0, s, h1, hle, (by decide), (by decide), (by decide),
    Nat.zero_le _, (fun _ ↦ rfl), hs, (fun h ↦ Bool.noConfusion h)⟩
/-- Constructor for occupancy `(0, 0, 1, 1)`. -/
def twoPacketSampFull (b d u s : ℕ) (h1 : 1 ≤ d) (hle : d ≤ b) (hu : u ≤ b) (hs : s ≤ b) :
    TwoPacketState b :=
  ⟨d, false, false, true, true, u, s, h1, hle, (by decide), (fun _ ↦ rfl), (by decide),
    hu, (fun h ↦ Bool.noConfusion h), hs, (fun h ↦ Bool.noConfusion h)⟩
/-- Constructor for occupancy `(0, 0, 0, 1)`. -/
def twoPacketSampOnly (b d s : ℕ) (h1 : 1 ≤ d) (hle : d ≤ b) (hs : s ≤ b) : TwoPacketState b :=
  ⟨d, false, false, false, true, 0, s, h1, hle, (by decide), (by decide), (by decide),
    Nat.zero_le _, (fun _ ↦ rfl), hs, (fun h ↦ Bool.noConfusion h)⟩
theorem twoPacketState_nonempty {barΔ : ℕ} (hbar : 1 ≤ barΔ) : Nonempty (TwoPacketState barΔ) :=
  ⟨twoPacketEmpty barΔ 1 le_rfl hbar⟩

section StateSimp
variable {b d u s : ℕ} {h1 : 1 ≤ d} {hl : d ≤ b} {hu : u ≤ b} {hs : s ≤ b}
@[simp] theorem twoPacketEmpty_aoi : (twoPacketEmpty b d h1 hl).aoi = d := by simp [twoPacketEmpty]
@[simp] theorem twoPacketEmpty_ctrlBuf : (twoPacketEmpty b d h1 hl).ctrlBuf = false := by
  simp [twoPacketEmpty]
@[simp] theorem twoPacketEmpty_ctrlSrv : (twoPacketEmpty b d h1 hl).ctrlSrv = false := by
  simp [twoPacketEmpty]
@[simp] theorem twoPacketEmpty_sampBuf : (twoPacketEmpty b d h1 hl).sampBuf = false := by
  simp [twoPacketEmpty]
@[simp] theorem twoPacketEmpty_sampSrv : (twoPacketEmpty b d h1 hl).sampSrv = false := by
  simp [twoPacketEmpty]
@[simp] theorem twoPacketEmpty_sampBufAge : (twoPacketEmpty b d h1 hl).sampBufAge = 0 := by
  simp [twoPacketEmpty]
@[simp] theorem twoPacketEmpty_sampSrvAge : (twoPacketEmpty b d h1 hl).sampSrvAge = 0 := by
  simp [twoPacketEmpty]
@[simp] theorem twoPacketEmpty_canSend : (twoPacketEmpty b d h1 hl).canSend = true := by
  simp [TwoPacketState.canSend_def, twoPacketEmpty]
@[simp] theorem twoPacketCtrlFull_aoi : (twoPacketCtrlFull b d h1 hl).aoi = d := by
  simp [twoPacketCtrlFull]
@[simp] theorem twoPacketCtrlFull_ctrlBuf : (twoPacketCtrlFull b d h1 hl).ctrlBuf = true := by
  simp [twoPacketCtrlFull]
@[simp] theorem twoPacketCtrlFull_ctrlSrv : (twoPacketCtrlFull b d h1 hl).ctrlSrv = true := by
  simp [twoPacketCtrlFull]
@[simp] theorem twoPacketCtrlFull_sampBuf : (twoPacketCtrlFull b d h1 hl).sampBuf = false := by
  simp [twoPacketCtrlFull]
@[simp] theorem twoPacketCtrlFull_sampSrv : (twoPacketCtrlFull b d h1 hl).sampSrv = false := by
  simp [twoPacketCtrlFull]
@[simp] theorem twoPacketCtrlFull_sampBufAge :
    (twoPacketCtrlFull b d h1 hl).sampBufAge = 0 := by simp [twoPacketCtrlFull]
@[simp] theorem twoPacketCtrlFull_sampSrvAge :
    (twoPacketCtrlFull b d h1 hl).sampSrvAge = 0 := by simp [twoPacketCtrlFull]
@[simp] theorem twoPacketCtrlFull_canSend : (twoPacketCtrlFull b d h1 hl).canSend = false := by
  simp [TwoPacketState.canSend_def, twoPacketCtrlFull]
@[simp] theorem twoPacketCtrlOnly_aoi : (twoPacketCtrlOnly b d h1 hl).aoi = d := by
  simp [twoPacketCtrlOnly]
@[simp] theorem twoPacketCtrlOnly_ctrlBuf : (twoPacketCtrlOnly b d h1 hl).ctrlBuf = false := by
  simp [twoPacketCtrlOnly]
@[simp] theorem twoPacketCtrlOnly_ctrlSrv : (twoPacketCtrlOnly b d h1 hl).ctrlSrv = true := by
  simp [twoPacketCtrlOnly]
@[simp] theorem twoPacketCtrlOnly_sampBuf : (twoPacketCtrlOnly b d h1 hl).sampBuf = false := by
  simp [twoPacketCtrlOnly]
@[simp] theorem twoPacketCtrlOnly_sampSrv : (twoPacketCtrlOnly b d h1 hl).sampSrv = false := by
  simp [twoPacketCtrlOnly]
@[simp] theorem twoPacketCtrlOnly_sampBufAge :
    (twoPacketCtrlOnly b d h1 hl).sampBufAge = 0 := by simp [twoPacketCtrlOnly]
@[simp] theorem twoPacketCtrlOnly_sampSrvAge :
    (twoPacketCtrlOnly b d h1 hl).sampSrvAge = 0 := by simp [twoPacketCtrlOnly]
@[simp] theorem twoPacketCtrlOnly_canSend : (twoPacketCtrlOnly b d h1 hl).canSend = true := by
  simp [TwoPacketState.canSend_def, twoPacketCtrlOnly]
@[simp] theorem twoPacketBothSrv_aoi : (twoPacketBothSrv b d s h1 hl hs).aoi = d := by
  simp [twoPacketBothSrv]
@[simp] theorem twoPacketBothSrv_ctrlBuf : (twoPacketBothSrv b d s h1 hl hs).ctrlBuf = false := by
  simp [twoPacketBothSrv]
@[simp] theorem twoPacketBothSrv_ctrlSrv : (twoPacketBothSrv b d s h1 hl hs).ctrlSrv = true := by
  simp [twoPacketBothSrv]
@[simp] theorem twoPacketBothSrv_sampBuf : (twoPacketBothSrv b d s h1 hl hs).sampBuf = false := by
  simp [twoPacketBothSrv]
@[simp] theorem twoPacketBothSrv_sampSrv : (twoPacketBothSrv b d s h1 hl hs).sampSrv = true := by
  simp [twoPacketBothSrv]
@[simp] theorem twoPacketBothSrv_sampBufAge :
    (twoPacketBothSrv b d s h1 hl hs).sampBufAge = 0 := by simp [twoPacketBothSrv]
@[simp] theorem twoPacketBothSrv_canSend : (twoPacketBothSrv b d s h1 hl hs).canSend = false := by
  simp [TwoPacketState.canSend_def, twoPacketBothSrv]
@[simp] theorem twoPacketBothSrv_sampSrvAge : (twoPacketBothSrv b d s h1 hl hs).sampSrvAge = s := by
  simp [twoPacketBothSrv]
@[simp] theorem twoPacketSampFull_aoi : (twoPacketSampFull b d u s h1 hl hu hs).aoi = d := by
  simp [twoPacketSampFull]
@[simp] theorem twoPacketSampFull_ctrlBuf :
    (twoPacketSampFull b d u s h1 hl hu hs).ctrlBuf = false := by simp [twoPacketSampFull]
@[simp] theorem twoPacketSampFull_ctrlSrv :
    (twoPacketSampFull b d u s h1 hl hu hs).ctrlSrv = false := by simp [twoPacketSampFull]
@[simp] theorem twoPacketSampFull_sampBuf :
    (twoPacketSampFull b d u s h1 hl hu hs).sampBuf = true := by simp [twoPacketSampFull]
@[simp] theorem twoPacketSampFull_sampSrv :
    (twoPacketSampFull b d u s h1 hl hu hs).sampSrv = true := by simp [twoPacketSampFull]
@[simp] theorem twoPacketSampFull_canSend : (twoPacketSampFull b d u s h1 hl hu hs).canSend = false
    := by simp [TwoPacketState.canSend_def, twoPacketSampFull]
@[simp] theorem twoPacketSampFull_sampBufAge :
    (twoPacketSampFull b d u s h1 hl hu hs).sampBufAge = u := by simp [twoPacketSampFull]
@[simp] theorem twoPacketSampFull_sampSrvAge :
    (twoPacketSampFull b d u s h1 hl hu hs).sampSrvAge = s := by simp [twoPacketSampFull]
@[simp] theorem twoPacketSampOnly_aoi : (twoPacketSampOnly b d s h1 hl hs).aoi = d := by
  simp [twoPacketSampOnly]
@[simp] theorem twoPacketSampOnly_ctrlBuf :
    (twoPacketSampOnly b d s h1 hl hs).ctrlBuf = false := by simp [twoPacketSampOnly]
@[simp] theorem twoPacketSampOnly_ctrlSrv :
    (twoPacketSampOnly b d s h1 hl hs).ctrlSrv = false := by simp [twoPacketSampOnly]
@[simp] theorem twoPacketSampOnly_sampBuf :
    (twoPacketSampOnly b d s h1 hl hs).sampBuf = false := by simp [twoPacketSampOnly]
@[simp] theorem twoPacketSampOnly_sampSrv :
    (twoPacketSampOnly b d s h1 hl hs).sampSrv = true := by simp [twoPacketSampOnly]
@[simp] theorem twoPacketSampOnly_sampBufAge :
    (twoPacketSampOnly b d s h1 hl hs).sampBufAge = 0 := by simp [twoPacketSampOnly]
@[simp] theorem twoPacketSampOnly_canSend : (twoPacketSampOnly b d s h1 hl hs).canSend = true := by
  simp [TwoPacketState.canSend_def, twoPacketSampOnly]
@[simp] theorem twoPacketSampOnly_sampSrvAge :
    (twoPacketSampOnly b d s h1 hl hs).sampSrvAge = s := by simp [twoPacketSampOnly]
end StateSimp

/-- Exhaustive decomposition of `TwoPacketState barΔ` into its six occupancy classes. -/
theorem twoPacketState_cases {barΔ : ℕ} (s : TwoPacketState barΔ) :
    (s = twoPacketEmpty barΔ s.aoi s.aoi_pos s.aoi_le) ∨
    (s = twoPacketCtrlFull barΔ s.aoi s.aoi_pos s.aoi_le) ∨
    (s = twoPacketCtrlOnly barΔ s.aoi s.aoi_pos s.aoi_le) ∨
    (s = twoPacketBothSrv barΔ s.aoi s.sampSrvAge s.aoi_pos s.aoi_le s.sampSrvAge_le) ∨
    (s = twoPacketSampFull barΔ s.aoi s.sampBufAge s.sampSrvAge
      s.aoi_pos s.aoi_le s.sampBufAge_le s.sampSrvAge_le) ∨
    (s = twoPacketSampOnly barΔ s.aoi s.sampSrvAge s.aoi_pos s.aoi_le s.sampSrvAge_le) := by
  have h1 := s.ctrlBuf_imp_srv; have h2 := s.sampBuf_imp_srv; have h3 := s.active_le_two
  have hbz := s.sampBufAge_zero; have hsz := s.sampSrvAge_zero
  cases heb : s.ctrlBuf <;> cases hes : s.ctrlSrv <;> cases hEb : s.sampBuf <;>
    cases hEs : s.sampSrv <;> simp only [heb, hes, hEb, hEs, Bool.false_eq_true, ↓reduceIte,
      zero_add, add_zero] at h1 h2 h3 hbz hsz
  · exact .inl (by ext <;> simp [twoPacketEmpty, heb, hes, hEb, hEs, hbz, hsz])
  · exact .inr (.inr (.inr (.inr (.inr (by ext <;> simp [twoPacketSampOnly, heb, hes, hEb, hEs,
      hbz])))))
  · exact absurd trivial h2
  · exact .inr (.inr (.inr (.inr (.inl (by ext <;> simp [twoPacketSampFull, heb, hes, hEb, hEs])))))
  · exact .inr (.inr (.inl (by ext <;> simp [twoPacketCtrlOnly, heb, hes, hEb, hEs, hbz, hsz])))
  · exact .inr (.inr (.inr (.inl (by ext <;> simp [twoPacketBothSrv, heb, hes, hEb, hEs, hbz]))))
  case true.true.false.false =>
    exact .inr (.inl (by ext <;> simp [twoPacketCtrlFull, heb, hes, hEb, hEs, hbz, hsz]))
  all_goals first | exact absurd trivial h1 | exact absurd trivial h2 | omega

/-! ### Section 2: Transition Kernels and One-Step Expected AoI Cost -/

/-- Literal `2-Packet` transition probability `Pr(s' | s, a)` (Eqs. 13a–13f), `0` if inadmissible.
-/
noncomputable def twoPacketRawKernel (barΔ : ℕ) (μ γ : ℝ) (s : TwoPacketState barΔ)
    (a : Bool) (s' : TwoPacketState barΔ) : ℝ :=
  let h := s.hbar; let δ' := ageLimit barΔ s.aoi; let hδ1 := one_le_ageLimit h s.aoi
  let hδl := ageLimit_le barΔ s.aoi; let Δb' := ageLimit barΔ s.sampBufAge
  let hbl := ageLimit_le barΔ s.sampBufAge; let Δs' := ageLimit barΔ s.sampSrvAge
  let hs1 := one_le_ageLimit h s.sampSrvAge; let hsl := ageLimit_le barΔ s.sampSrvAge
  let h0 := Nat.zero_le barΔ
  match s.ctrlBuf, s.ctrlSrv, s.sampBuf, s.sampSrv, a with
  | false, false, false, false, false => if s' = twoPacketEmpty barΔ δ' hδ1 hδl then 1 else 0
  | false, false, false, false, true => (if s' = twoPacketSampOnly barΔ δ' 0 hδ1 hδl h0 then γ
      else 0) + (if s' = twoPacketCtrlOnly barΔ δ' hδ1 hδl then 1 - γ else 0)
  | true, true, false, false, false => (if s' = twoPacketBothSrv barΔ δ' 0 hδ1 hδl h0 then γ
      else 0) + (if s' = twoPacketCtrlFull barΔ δ' hδ1 hδl then 1 - γ else 0)
  | false, true, false, false, false => (if s' = twoPacketSampOnly barΔ δ' 0 hδ1 hδl h0 then γ
      else 0) + (if s' = twoPacketCtrlOnly barΔ δ' hδ1 hδl then 1 - γ else 0)
  | false, true, false, false, true => (if s' = twoPacketBothSrv barΔ δ' 0 hδ1 hδl h0 then γ
      else 0) + (if s' = twoPacketCtrlFull barΔ δ' hδ1 hδl then 1 - γ else 0)
  | false, true, false, true, false =>
      (if s' = twoPacketBothSrv barΔ δ' Δs' hδ1 hδl hsl then (1 - γ) * (1 - μ) else 0) +
      (if s' = twoPacketSampFull barΔ δ' 0 Δs' hδ1 hδl h0 hsl then γ * (1 - μ) else 0) +
      (if s' = twoPacketCtrlOnly barΔ Δs' hs1 hsl then (1 - γ) * μ else 0) +
      (if s' = twoPacketSampOnly barΔ Δs' 0 hs1 hsl h0 then γ * μ else 0)
  | false, false, true, true, false =>
      (if s' = twoPacketSampOnly barΔ Δs' Δb' hs1 hsl hbl then μ else 0) +
      (if s' = twoPacketSampFull barΔ δ' Δb' Δs' hδ1 hδl hbl hsl then 1 - μ else 0)
  | false, false, false, true, false =>
      (if s' = twoPacketSampOnly barΔ δ' Δs' hδ1 hδl hsl then 1 - μ else 0) +
      (if s' = twoPacketEmpty barΔ Δs' hs1 hsl then μ else 0)
  | false, false, false, true, true =>
      (if s' = twoPacketBothSrv barΔ δ' Δs' hδ1 hδl hsl then (1 - γ) * (1 - μ) else 0) +
      (if s' = twoPacketCtrlOnly barΔ Δs' hs1 hsl then (1 - γ) * μ else 0) +
      (if s' = twoPacketSampFull barΔ δ' 0 Δs' hδ1 hδl h0 hsl then γ * (1 - μ) else 0) +
      (if s' = twoPacketSampOnly barΔ Δs' 0 hs1 hsl h0 then γ * μ else 0)
  | _, _, _, _, _ => 0

/-- Clamped MDP transition kernel mapping `(s, true)` with `s.canSend = false` to `a = false`. -/
noncomputable def twoPacketKernel (barΔ : ℕ) (μ γ : ℝ) (s : TwoPacketState barΔ)
    (a : Bool) (s' : TwoPacketState barΔ) : ℝ :=
  twoPacketRawKernel barΔ μ γ s (a && s.canSend) s'
theorem twoPacketKernel_apply (barΔ : ℕ) (μ γ : ℝ) (s : TwoPacketState barΔ) (a : Bool)
    (s' : TwoPacketState barΔ) : twoPacketKernel barΔ μ γ s a s' =
      twoPacketRawKernel barΔ μ γ s (a && s.canSend) s' := by simp [twoPacketKernel]
theorem twoPacketRawKernel_eq_zero_of_not_canSend {barΔ : ℕ} (μ γ : ℝ)
    {s : TwoPacketState barΔ} (hs : s.canSend = false) (s' : TwoPacketState barΔ) :
    twoPacketRawKernel barΔ μ γ s true s' = 0 := by
  rcases twoPacketState_cases s with h | h | h | h | h | h <;> rw [h] at hs ⊢ <;>
    simp [twoPacketRawKernel, TwoPacketState.canSend_def, twoPacketEmpty, twoPacketCtrlFull,
      twoPacketCtrlOnly, twoPacketBothSrv, twoPacketSampFull, twoPacketSampOnly] at hs ⊢

section KernelEval
variable {b d u s : ℕ} {μ γ : ℝ} {h1 : 1 ≤ d} {hl : d ≤ b} {hu : u ≤ b} {hs : s ≤ b}
theorem twoPacketKernel_empty_false (s' : TwoPacketState b) : twoPacketKernel b μ γ
    (twoPacketEmpty b d h1 hl) false s' = if s' = twoPacketEmpty b (ageLimit b d)
      (one_le_ageLimit (h1.trans hl) d) (ageLimit_le b d) then 1 else 0 := by
  simp [twoPacketKernel_apply, twoPacketRawKernel, twoPacketEmpty]
theorem twoPacketKernel_empty_true (s' : TwoPacketState b) : twoPacketKernel b μ γ
    (twoPacketEmpty b d h1 hl) true s' = (if s' = twoPacketSampOnly b (ageLimit b d) 0
      (one_le_ageLimit (h1.trans hl) d) (ageLimit_le b d) (Nat.zero_le _) then γ else 0) +
      (if s' = twoPacketCtrlOnly b (ageLimit b d) (one_le_ageLimit (h1.trans hl) d)
        (ageLimit_le b d) then 1 - γ else 0) := by
  simp [twoPacketKernel_apply, TwoPacketState.canSend_def, twoPacketRawKernel, twoPacketEmpty]
theorem twoPacketKernel_ctrlFull (a : Bool) (s' : TwoPacketState b) : twoPacketKernel b μ γ
    (twoPacketCtrlFull b d h1 hl) a s' = (if s' = twoPacketBothSrv b (ageLimit b d) 0
      (one_le_ageLimit (h1.trans hl) d) (ageLimit_le b d) (Nat.zero_le _) then γ else 0) +
      (if s' = twoPacketCtrlFull b (ageLimit b d) (one_le_ageLimit (h1.trans hl) d)
        (ageLimit_le b d) then 1 - γ else 0) := by
  cases a <;>
    simp [twoPacketKernel_apply, TwoPacketState.canSend_def, twoPacketRawKernel, twoPacketCtrlFull]
theorem twoPacketKernel_ctrlOnly_false (s' : TwoPacketState b) : twoPacketKernel b μ γ
    (twoPacketCtrlOnly b d h1 hl) false s' = (if s' = twoPacketSampOnly b (ageLimit b d) 0
      (one_le_ageLimit (h1.trans hl) d) (ageLimit_le b d) (Nat.zero_le _) then γ else 0) +
      (if s' = twoPacketCtrlOnly b (ageLimit b d) (one_le_ageLimit (h1.trans hl) d)
        (ageLimit_le b d) then 1 - γ else 0) := by
  simp [twoPacketKernel_apply, twoPacketRawKernel, twoPacketCtrlOnly]
theorem twoPacketKernel_ctrlOnly_true (s' : TwoPacketState b) : twoPacketKernel b μ γ
    (twoPacketCtrlOnly b d h1 hl) true s' = (if s' = twoPacketBothSrv b (ageLimit b d) 0
      (one_le_ageLimit (h1.trans hl) d) (ageLimit_le b d) (Nat.zero_le _) then γ else 0) +
      (if s' = twoPacketCtrlFull b (ageLimit b d) (one_le_ageLimit (h1.trans hl) d)
        (ageLimit_le b d) then 1 - γ else 0) := by
  simp [twoPacketKernel_apply, TwoPacketState.canSend_def, twoPacketRawKernel, twoPacketCtrlOnly]
theorem twoPacketKernel_bothSrv (a : Bool) (s' : TwoPacketState b) : twoPacketKernel b μ γ
    (twoPacketBothSrv b d s h1 hl hs) a s' = (if s' = twoPacketBothSrv b (ageLimit b d)
      (ageLimit b s) (one_le_ageLimit (h1.trans hl) d) (ageLimit_le b d) (ageLimit_le b s) then
      (1 - γ) * (1 - μ) else 0) + (if s' = twoPacketSampFull b (ageLimit b d) 0 (ageLimit b s)
      (one_le_ageLimit (h1.trans hl) d) (ageLimit_le b d) (Nat.zero_le _) (ageLimit_le b s) then
      γ * (1 - μ) else 0) + (if s' = twoPacketCtrlOnly b (ageLimit b s)
      (one_le_ageLimit (h1.trans hl) s) (ageLimit_le b s) then (1 - γ) * μ else 0) +
      (if s' = twoPacketSampOnly b (ageLimit b s) 0 (one_le_ageLimit (h1.trans hl) s)
        (ageLimit_le b s) (Nat.zero_le _) then γ * μ else 0) := by
  cases a <;>
    simp [twoPacketKernel_apply, TwoPacketState.canSend_def, twoPacketRawKernel, twoPacketBothSrv]
theorem twoPacketKernel_sampFull (a : Bool) (s' : TwoPacketState b) : twoPacketKernel b μ γ
    (twoPacketSampFull b d u s h1 hl hu hs) a s' = (if s' = twoPacketSampOnly b (ageLimit b s)
      (ageLimit b u) (one_le_ageLimit (h1.trans hl) s) (ageLimit_le b s) (ageLimit_le b u) then μ
      else 0) + (if s' = twoPacketSampFull b (ageLimit b d) (ageLimit b u) (ageLimit b s)
      (one_le_ageLimit (h1.trans hl) d) (ageLimit_le b d) (ageLimit_le b u) (ageLimit_le b s) then
      1 - μ else 0) := by
  cases a <;>
    simp [twoPacketKernel_apply, TwoPacketState.canSend_def, twoPacketRawKernel, twoPacketSampFull]
theorem twoPacketKernel_sampOnly_false (s' : TwoPacketState b) : twoPacketKernel b μ γ
    (twoPacketSampOnly b d s h1 hl hs) false s' = (if s' = twoPacketSampOnly b (ageLimit b d)
      (ageLimit b s) (one_le_ageLimit (h1.trans hl) d) (ageLimit_le b d) (ageLimit_le b s) then
      1 - μ else 0) + (if s' = twoPacketEmpty b (ageLimit b s) (one_le_ageLimit (h1.trans hl) s)
      (ageLimit_le b s) then μ else 0) := by
  simp [twoPacketKernel_apply, twoPacketRawKernel, twoPacketSampOnly]
theorem twoPacketKernel_sampOnly_true (s' : TwoPacketState b) : twoPacketKernel b μ γ
    (twoPacketSampOnly b d s h1 hl hs) true s' = (if s' = twoPacketBothSrv b (ageLimit b d)
      (ageLimit b s) (one_le_ageLimit (h1.trans hl) d) (ageLimit_le b d) (ageLimit_le b s) then
      (1 - γ) * (1 - μ) else 0) + (if s' = twoPacketCtrlOnly b (ageLimit b s)
      (one_le_ageLimit (h1.trans hl) s) (ageLimit_le b s) then (1 - γ) * μ else 0) +
      (if s' = twoPacketSampFull b (ageLimit b d) 0 (ageLimit b s) (one_le_ageLimit (h1.trans hl) d)
        (ageLimit_le b d) (Nat.zero_le _) (ageLimit_le b s) then γ * (1 - μ) else 0) +
      (if s' = twoPacketSampOnly b (ageLimit b s) 0 (one_le_ageLimit (h1.trans hl) s)
        (ageLimit_le b s) (Nat.zero_le _) then γ * μ else 0) := by
  simp [twoPacketKernel_apply, TwoPacketState.canSend_def, twoPacketRawKernel, twoPacketSampOnly]
end KernelEval

private lemma sum2 {S : Type*} [Fintype S] [DecidableEq S] (t₁ t₂ : S) (c₁ c₂ : ℝ) (f : S → ℝ) :
    (∑ s', ((if s' = t₁ then c₁ else 0) + (if s' = t₂ then c₂ else 0)) * f s') =
      c₁ * f t₁ + c₂ * f t₂ := by simp [add_mul, Finset.sum_add_distrib]
private lemma sum4 {S : Type*} [Fintype S] [DecidableEq S] (t₁ t₂ t₃ t₄ : S) (c₁ c₂ c₃ c₄ : ℝ)
    (f : S → ℝ) : (∑ s', ((if s' = t₁ then c₁ else 0) + (if s' = t₂ then c₂ else 0) +
      (if s' = t₃ then c₃ else 0) + (if s' = t₄ then c₄ else 0)) * f s') =
      c₁ * f t₁ + c₂ * f t₂ + c₃ * f t₃ + c₄ * f t₄ := by simp [add_mul, Finset.sum_add_distrib]
private lemma nn2 {S : Type*} [DecidableEq S] {x t₁ t₂ : S} {c₁ c₂ : ℝ} (h₁ : 0 ≤ c₁)
    (h₂ : 0 ≤ c₂) : 0 ≤ (if x = t₁ then c₁ else 0) + (if x = t₂ then c₂ else 0) := by
  split_ifs <;> linarith
private lemma nn4 {S : Type*} [DecidableEq S] {x t₁ t₂ t₃ t₄ : S} {c₁ c₂ c₃ c₄ : ℝ} (h₁ : 0 ≤ c₁)
    (h₂ : 0 ≤ c₂) (h₃ : 0 ≤ c₃) (h₄ : 0 ≤ c₄) : 0 ≤ (if x = t₁ then c₁ else 0) +
      (if x = t₂ then c₂ else 0) + (if x = t₃ then c₃ else 0) + (if x = t₄ then c₄ else 0) := by
  split_ifs <;> linarith

/-- Nonnegativity of `twoPacketKernel` for valid service rates `μ, γ ∈ (0, 1]`. -/
theorem twoPacketKernel_nonneg {barΔ : ℕ} {μ γ : ℝ} (hμ : IsServiceRate μ)
    (hγ : IsServiceRate γ) (s : TwoPacketState barΔ) (a : Bool) (s' : TwoPacketState barΔ) :
    0 ≤ twoPacketKernel barΔ μ γ s a s' := by
  have hμ₀ := hμ.pos.le; have hμ₁ := hμ.sub_nonneg; have hγ₀ := hγ.pos.le; have hγ₁ := hγ.sub_nonneg
  rcases twoPacketState_cases s with h | h | h | h | h | h <;> rw [h]
  · cases a
    · rw [twoPacketKernel_empty_false]; split_ifs <;> positivity
    · rw [twoPacketKernel_empty_true]; exact nn2 hγ₀ hγ₁
  · rw [twoPacketKernel_ctrlFull]; exact nn2 hγ₀ hγ₁
  · cases a <;> [rw [twoPacketKernel_ctrlOnly_false]; rw [twoPacketKernel_ctrlOnly_true]] <;>
      exact nn2 hγ₀ hγ₁
  · rw [twoPacketKernel_bothSrv]
    exact nn4 (mul_nonneg hγ₁ hμ₁) (mul_nonneg hγ₀ hμ₁) (mul_nonneg hγ₁ hμ₀) (mul_nonneg hγ₀ hμ₀)
  · rw [twoPacketKernel_sampFull]; exact nn2 hμ₀ hμ₁
  · cases a
    · rw [twoPacketKernel_sampOnly_false]; exact nn2 hμ₁ hμ₀
    · rw [twoPacketKernel_sampOnly_true]
      exact nn4 (mul_nonneg hγ₁ hμ₁) (mul_nonneg hγ₁ hμ₀) (mul_nonneg hγ₀ hμ₁) (mul_nonneg hγ₀ hμ₀)

/-- Row-sum identity `∑ s', twoPacketKernel barΔ μ γ s a s' = 1`. -/
theorem sum_twoPacketKernel_eq_one {barΔ : ℕ} (μ γ : ℝ) (s : TwoPacketState barΔ) (a : Bool) :
    ∑ s' : TwoPacketState barΔ, twoPacketKernel barΔ μ γ s a s' = 1 := by
  rw [show (∑ s', twoPacketKernel barΔ μ γ s a s') =
    ∑ s', twoPacketKernel barΔ μ γ s a s' * (1 : ℝ) by simp]
  rcases twoPacketState_cases s with h | h | h | h | h | h <;> rw [h]
  · cases a <;> [simp [twoPacketKernel_empty_false];
      (simp_rw [twoPacketKernel_empty_true, sum2]; ring)]
  · simp_rw [twoPacketKernel_ctrlFull, sum2]; ring
  · cases a <;> [simp_rw [twoPacketKernel_ctrlOnly_false, sum2];
      simp_rw [twoPacketKernel_ctrlOnly_true, sum2]] <;> ring
  · simp_rw [twoPacketKernel_bothSrv, sum4]; ring
  · simp_rw [twoPacketKernel_sampFull, sum2]; ring
  · cases a <;> [simp_rw [twoPacketKernel_sampOnly_false, sum2];
      simp_rw [twoPacketKernel_sampOnly_true, sum4]] <;> ring

/-- For `μ, γ ∈ (0, 1]`, `twoPacketKernel barΔ μ γ` is a finite-state MDP transition kernel. -/
theorem isMDPTransitionKernel_twoPacketKernel {barΔ : ℕ} {μ γ : ℝ} (hμ : IsServiceRate μ)
    (hγ : IsServiceRate γ) : IsMDPTransitionKernel (twoPacketKernel barΔ μ γ) :=
  isMDPTransitionKernel_iff.mpr fun a ↦
    ⟨fun s s' ↦ twoPacketKernel_nonneg hμ hγ s a s', fun s ↦ sum_twoPacketKernel_eq_one μ γ s a⟩

/-- Expected one-step AoI cost `C(s, a) = E[δ^{t+1} | s^t = s, a^t = a]`. -/
noncomputable def twoPacketCost (barΔ : ℕ) (μ γ : ℝ) (s : TwoPacketState barΔ) (a : Bool) : ℝ :=
  ∑ s' : TwoPacketState barΔ, twoPacketKernel barΔ μ γ s a s' * (s'.aoi : ℝ)
theorem twoPacketCost_apply (barΔ : ℕ) (μ γ : ℝ) (s : TwoPacketState barΔ) (a : Bool) :
    twoPacketCost barΔ μ γ s a =
      ∑ s' : TwoPacketState barΔ, twoPacketKernel barΔ μ γ s a s' * (s'.aoi : ℝ) := by
  simp [twoPacketCost]

section CostEval
variable {b d u s : ℕ} (μ γ : ℝ)
theorem twoPacketCost_empty (h1 : 1 ≤ d) (hl : d ≤ b) (a : Bool) :
    twoPacketCost b μ γ (twoPacketEmpty b d h1 hl) a = (ageLimit b d : ℝ) := by
  cases a <;> rw [twoPacketCost_apply]
  · simp [twoPacketKernel_empty_false]
  · simp_rw [twoPacketKernel_empty_true, sum2, twoPacketSampOnly_aoi, twoPacketCtrlOnly_aoi]; ring
theorem twoPacketCost_ctrlFull (h1 : 1 ≤ d) (hl : d ≤ b) (a : Bool) :
    twoPacketCost b μ γ (twoPacketCtrlFull b d h1 hl) a = (ageLimit b d : ℝ) := by
  simp_rw [twoPacketCost_apply, twoPacketKernel_ctrlFull, sum2, twoPacketBothSrv_aoi,
    twoPacketCtrlFull_aoi]; ring
theorem twoPacketCost_ctrlOnly (h1 : 1 ≤ d) (hl : d ≤ b) (a : Bool) :
    twoPacketCost b μ γ (twoPacketCtrlOnly b d h1 hl) a = (ageLimit b d : ℝ) := by
  cases a <;> rw [twoPacketCost_apply] <;>
    [simp_rw [twoPacketKernel_ctrlOnly_false, sum2, twoPacketSampOnly_aoi, twoPacketCtrlOnly_aoi];
     simp_rw [twoPacketKernel_ctrlOnly_true, sum2, twoPacketBothSrv_aoi, twoPacketCtrlFull_aoi]] <;>
    ring
theorem twoPacketCost_bothSrv (h1 : 1 ≤ d) (hl : d ≤ b) (hs : s ≤ b) (a : Bool) :
    twoPacketCost b μ γ (twoPacketBothSrv b d s h1 hl hs) a =
      (1 - μ) * (ageLimit b d : ℝ) + μ * (ageLimit b s : ℝ) := by
  simp_rw [twoPacketCost_apply, twoPacketKernel_bothSrv, sum4, twoPacketBothSrv_aoi,
    twoPacketSampFull_aoi, twoPacketCtrlOnly_aoi, twoPacketSampOnly_aoi]; ring
theorem twoPacketCost_sampFull (h1 : 1 ≤ d) (hl : d ≤ b) (hu : u ≤ b) (hs : s ≤ b) (a : Bool) :
    twoPacketCost b μ γ (twoPacketSampFull b d u s h1 hl hu hs) a =
      (1 - μ) * (ageLimit b d : ℝ) + μ * (ageLimit b s : ℝ) := by
  simp_rw [twoPacketCost_apply, twoPacketKernel_sampFull, sum2, twoPacketSampOnly_aoi,
    twoPacketSampFull_aoi]; ring
theorem twoPacketCost_sampOnly (h1 : 1 ≤ d) (hl : d ≤ b) (hs : s ≤ b) (a : Bool) :
    twoPacketCost b μ γ (twoPacketSampOnly b d s h1 hl hs) a =
      (1 - μ) * (ageLimit b d : ℝ) + μ * (ageLimit b s : ℝ) := by
  cases a <;> rw [twoPacketCost_apply]
  · simp_rw [twoPacketKernel_sampOnly_false, sum2, twoPacketSampOnly_aoi, twoPacketEmpty_aoi]
  · simp_rw [twoPacketKernel_sampOnly_true, sum4, twoPacketBothSrv_aoi, twoPacketCtrlOnly_aoi,
      twoPacketSampFull_aoi, twoPacketSampOnly_aoi]; ring
end CostEval

/-! ### Section 3: Admissible `\Pi_{2-Packet}` Policies, Clamping, and `(PII)` Objective -/

/-- Admissible deterministic rule: `d s = false` whenever two requests are active. -/
def IsAdmissible2PRule {barΔ : ℕ} (d : TwoPacketState barΔ → Bool) : Prop :=
  ∀ s, s.canSend = false → d s = false
@[simp] theorem isAdmissible2PRule_iff {barΔ : ℕ} {d : TwoPacketState barΔ → Bool} :
    IsAdmissible2PRule d ↔ ∀ s, s.canSend = false → d s = false := Iff.rfl
/-- Admissible stationary randomized policy in `\Pi_{2-Packet}`. -/
def IsAdmissible2PPolicy {barΔ : ℕ} (π : Matrix (TwoPacketState barΔ) Bool ℝ) : Prop :=
  IsStochasticMatrix π ∧ ∀ s, s.canSend = false → π s true = 0
@[simp] theorem isAdmissible2PPolicy_iff {barΔ : ℕ} {π : Matrix (TwoPacketState barΔ) Bool ℝ} :
    IsAdmissible2PPolicy π ↔ IsStochasticMatrix π ∧ ∀ s, s.canSend = false → π s true = 0 := Iff.rfl
theorem IsAdmissible2PPolicy.isStochasticMatrix {barΔ : ℕ}
    {π : Matrix (TwoPacketState barΔ) Bool ℝ} (hπ : IsAdmissible2PPolicy π) :
    IsStochasticMatrix π := hπ.1
theorem isAdmissible2PPolicy_deterministic {barΔ : ℕ} (d : TwoPacketState barΔ → Bool) :
    IsAdmissible2PPolicy (deterministicPolicyMatrix d) ↔ IsAdmissible2PRule d := by
  refine ⟨fun ⟨_, hd⟩ s hs ↦ ?_, fun hd ↦ ⟨isStochasticMatrix_deterministicPolicyMatrix d, ?_⟩⟩
  · cases h : d s <;> [rfl; simpa [h] using hd s hs]
  · intro s hs; simp [hd s hs]
/-- Admissible nonstationary Markov strategy in `\Pi_{2-Packet}`. -/
def IsAdmissible2PStrategy {barΔ : ℕ} (σ : ℕ → Matrix (TwoPacketState barΔ) Bool ℝ) : Prop :=
  ∀ t : ℕ, IsAdmissible2PPolicy (σ t)
@[simp] theorem isAdmissible2PStrategy_iff {barΔ : ℕ}
    {σ : ℕ → Matrix (TwoPacketState barΔ) Bool ℝ} :
    IsAdmissible2PStrategy σ ↔ ∀ t : ℕ, IsAdmissible2PPolicy (σ t) := Iff.rfl
theorem IsAdmissible2PStrategy.isMarkovStrategy {barΔ : ℕ}
    {σ : ℕ → Matrix (TwoPacketState barΔ) Bool ℝ} (hσ : IsAdmissible2PStrategy σ) :
    IsMarkovStrategy σ := fun t ↦ (hσ t).isStochasticMatrix
/-- Clamp a deterministic decision rule to `\Pi_{2-Packet}` via `d s && s.canSend`. -/
def clamp2PRule {barΔ : ℕ} (d : TwoPacketState barΔ → Bool) (s : TwoPacketState barΔ) : Bool :=
  d s && s.canSend
@[simp] theorem clamp2PRule_apply {barΔ : ℕ} (d : TwoPacketState barΔ → Bool)
    (s : TwoPacketState barΔ) : clamp2PRule d s = (d s && s.canSend) := by simp [clamp2PRule]
theorem isAdmissible2PRule_clamp2PRule {barΔ : ℕ} (d : TwoPacketState barΔ → Bool) :
    IsAdmissible2PRule (clamp2PRule d) := fun s hs ↦ by simp [hs]
/-- Clamp a stationary policy matrix to `\Pi_{2-Packet}` by shifting mass onto `false`. -/
def clamp2PPolicy {barΔ : ℕ} (π : Matrix (TwoPacketState barΔ) Bool ℝ) :
    Matrix (TwoPacketState barΔ) Bool ℝ :=
  Matrix.of fun s a ↦ if s.canSend then π s a else if a then 0 else 1
@[simp] theorem clamp2PPolicy_apply {barΔ : ℕ} (π : Matrix (TwoPacketState barΔ) Bool ℝ)
    (s : TwoPacketState barΔ) (a : Bool) :
    clamp2PPolicy π s a = if s.canSend then π s a else if a then 0 else 1 := by simp [clamp2PPolicy]
theorem isAdmissible2PPolicy_clamp2PPolicy {barΔ : ℕ}
    {π : Matrix (TwoPacketState barΔ) Bool ℝ} (hπ : IsStochasticMatrix π) :
    IsAdmissible2PPolicy (clamp2PPolicy π) := by
  refine ⟨⟨fun s a ↦ ?_, fun s ↦ ?_⟩, fun s hs ↦ by simp [hs]⟩
  · rw [clamp2PPolicy_apply]; split_ifs <;> first | exact hπ.nonneg s a | norm_num
  · rw [Fintype.sum_bool, clamp2PPolicy_apply, clamp2PPolicy_apply]
    cases hs : s.canSend <;> [norm_num; simpa [Fintype.sum_bool] using hπ.row_sum s]
/-- Clamp a Markov strategy stagewise to an admissible `2-Packet` strategy. -/
def clamp2PStrategy {barΔ : ℕ} (σ : ℕ → Matrix (TwoPacketState barΔ) Bool ℝ) :
    ℕ → Matrix (TwoPacketState barΔ) Bool ℝ := fun t ↦ clamp2PPolicy (σ t)
@[simp] theorem clamp2PStrategy_apply {barΔ : ℕ} (σ : ℕ → Matrix (TwoPacketState barΔ) Bool ℝ)
    (t : ℕ) : clamp2PStrategy σ t = clamp2PPolicy (σ t) := by simp [clamp2PStrategy]
theorem isAdmissible2PStrategy_clamp2PStrategy {barΔ : ℕ}
    {σ : ℕ → Matrix (TwoPacketState barΔ) Bool ℝ} (hσ : IsMarkovStrategy σ) :
    IsAdmissible2PStrategy (clamp2PStrategy σ) := fun t ↦ isAdmissible2PPolicy_clamp2PPolicy (hσ t)

private lemma sum_bool_clamp_eq {barΔ : ℕ} {π : Matrix (TwoPacketState barΔ) Bool ℝ}
    (hπ : IsStochasticMatrix π) {s : TwoPacketState barΔ} {f : Bool → ℝ}
    (hf : s.canSend = false → f true = f false) :
    ∑ a : Bool, f a * clamp2PPolicy π s a = ∑ a : Bool, f a * π s a := by
  simp only [Fintype.sum_bool, clamp2PPolicy_apply]; cases hs : s.canSend
  · have hsum := hπ.row_sum s; rw [Fintype.sum_bool] at hsum
    simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, mul_one, zero_add, hf hs]
    calc f false = f false * (π s true + π s false) := by rw [hsum, mul_one]
      _ = _ := by ring
  · simp

theorem mdpPolicyTransitionMatrix_twoPacketKernel_clamp2PPolicy {barΔ : ℕ} (μ γ : ℝ)
    {π : Matrix (TwoPacketState barΔ) Bool ℝ} (hπ : IsStochasticMatrix π) :
    mdpPolicyTransitionMatrix (twoPacketKernel barΔ μ γ) (clamp2PPolicy π) =
      mdpPolicyTransitionMatrix (twoPacketKernel barΔ μ γ) π := by
  ext s s'; simp only [mdpPolicyTransitionMatrix_apply]
  exact sum_bool_clamp_eq hπ fun hs ↦ by simp [twoPacketKernel_apply, hs]
theorem mdpPolicyCost_twoPacketCost_clamp2PPolicy {barΔ : ℕ} (μ γ : ℝ)
    {π : Matrix (TwoPacketState barΔ) Bool ℝ} (hπ : IsStochasticMatrix π) :
    mdpPolicyCost (twoPacketCost barΔ μ γ) (clamp2PPolicy π) =
      mdpPolicyCost (twoPacketCost barΔ μ γ) π := by
  ext s; simp only [mdpPolicyCost_apply]
  exact sum_bool_clamp_eq hπ fun hs ↦ by simp [twoPacketCost_apply, twoPacketKernel_apply, hs]
theorem mdpStrategyTransitionOp_twoPacketKernel_clamp2PStrategy {barΔ : ℕ} (μ γ : ℝ)
    {σ : ℕ → Matrix (TwoPacketState barΔ) Bool ℝ} (hσ : IsMarkovStrategy σ) (t : ℕ) :
    mdpStrategyTransitionOp (twoPacketKernel barΔ μ γ) (clamp2PStrategy σ) t =
      mdpStrategyTransitionOp (twoPacketKernel barΔ μ γ) σ t := by
  induction t with | zero => rfl | succ t ih =>
    ext v s; simp only [mdpStrategyTransitionOp_succ, LinearMap.comp_apply, clamp2PStrategy_apply,
      mdpPolicyTransitionMatrix_twoPacketKernel_clamp2PPolicy μ γ (hσ t), ih]
theorem mdpPolicyTransitionMatrix_twoPacketKernel_eq_raw {barΔ : ℕ} (μ γ : ℝ)
    {π : Matrix (TwoPacketState barΔ) Bool ℝ} (hπ : IsAdmissible2PPolicy π) :
    mdpPolicyTransitionMatrix (twoPacketKernel barΔ μ γ) π =
      mdpPolicyTransitionMatrix (twoPacketRawKernel barΔ μ γ) π := by
  ext s s'; simp only [mdpPolicyTransitionMatrix_apply, Fintype.sum_bool]
  cases hs : s.canSend <;> simp [twoPacketKernel_apply, hs, hπ.2]
theorem twoPacketKernel_clamp2PRule {barΔ : ℕ} (μ γ : ℝ) (d : TwoPacketState barΔ → Bool)
    (s s' : TwoPacketState barΔ) :
    twoPacketKernel barΔ μ γ s (clamp2PRule d s) s' = twoPacketKernel barΔ μ γ s (d s) s' := by
  cases hs : s.canSend <;> simp [twoPacketKernel_apply, clamp2PRule_apply, hs]
theorem twoPacketCost_clamp2PRule {barΔ : ℕ} (μ γ : ℝ) (d : TwoPacketState barΔ → Bool)
    (s : TwoPacketState barΔ) :
    twoPacketCost barΔ μ γ s (clamp2PRule d s) = twoPacketCost barΔ μ γ s (d s) := by
  simp only [twoPacketCost_apply, twoPacketKernel_clamp2PRule]

/-- Long-term expected average AoI `\underline{J}_π(\underline{s}^0)` from initial state `s₀`. -/
noncomputable def twoPacketAvgAoI (barΔ : ℕ) (μ γ : ℝ)
    (σ : ℕ → Matrix (TwoPacketState barΔ) Bool ℝ) (s₀ : TwoPacketState barΔ) : ℝ :=
  limsup (fun T : ℕ ↦ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
    mdpStrategyTransitionOp (twoPacketKernel barΔ μ γ) σ t (fun s ↦ (s.aoi : ℝ)) s₀) atTop
theorem twoPacketAvgAoI_def (barΔ : ℕ) (μ γ : ℝ)
    (σ : ℕ → Matrix (TwoPacketState barΔ) Bool ℝ) (s₀ : TwoPacketState barΔ) :
    twoPacketAvgAoI barΔ μ γ σ s₀ = limsup (fun T : ℕ ↦ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
      mdpStrategyTransitionOp (twoPacketKernel barΔ μ γ) σ t (fun s ↦ (s.aoi : ℝ)) s₀) atTop := by
  simp [twoPacketAvgAoI]
theorem twoPacketAvgAoI_clamp2PStrategy {barΔ : ℕ} (μ γ : ℝ)
    {σ : ℕ → Matrix (TwoPacketState barΔ) Bool ℝ} (hσ : IsMarkovStrategy σ)
    (s₀ : TwoPacketState barΔ) :
    twoPacketAvgAoI barΔ μ γ (clamp2PStrategy σ) s₀ = twoPacketAvgAoI barΔ μ γ σ s₀ := by
  simp only [twoPacketAvgAoI_def]; congr 1; ext T; congr 1
  exact Finset.sum_congr rfl fun t _ ↦ by
    rw [mdpStrategyTransitionOp_twoPacketKernel_clamp2PStrategy μ γ hσ t]

private lemma limsup_le_of_tendsto_sub {a b : ℕ → ℝ} (hb_ge : IsBoundedUnder (· ≥ ·) atTop b)
    (hb_le : IsBoundedUnder (· ≤ ·) atTop b) (ha_ge : IsBoundedUnder (· ≥ ·) atTop a)
    (h : Tendsto (fun n ↦ a n - b n) atTop (𝓝 0)) : limsup a atTop ≤ limsup b atTop := by
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  have hev : ∀ᶠ n in atTop, a n ≤ b n + ε / 2 := by
    filter_upwards [h.eventually (eventually_lt_nhds (half_pos hε))] with n hn; linarith
  have hb_plus : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ b n + ε / 2) :=
    let ⟨M, hM⟩ := hb_le; ⟨M + ε / 2, by
      simp only [eventually_map] at hM ⊢; filter_upwards [hM] with n hn; linarith⟩
  linarith [limsup_le_limsup hev ha_ge.isCoboundedUnder_le hb_plus,
    limsup_add_const atTop b (ε / 2) hb_le hb_ge.isCoboundedUnder_le]

/-- Equivalence of `\underline{J}_π(\underline{s}^0)` (Eq. 12) and the MDP Cesàro `limsup`
objective with cost `C(s^t, a^t) = δ^{t+1}` (Eq. 14). -/
theorem twoPacketAvgAoI_eq_limsup_cost {barΔ : ℕ} {μ γ : ℝ} (hμ : IsServiceRate μ)
    (hγ : IsServiceRate γ) {σ : ℕ → Matrix (TwoPacketState barΔ) Bool ℝ} (hσ : IsMarkovStrategy σ)
    (s₀ : TwoPacketState barΔ) :
    twoPacketAvgAoI barΔ μ γ σ s₀ = limsup (fun T : ℕ ↦ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T,
      mdpStrategyTransitionOp (twoPacketKernel barΔ μ γ) σ t
        (mdpPolicyCost (twoPacketCost barΔ μ γ) (σ t)) s₀) atTop := by
  let P := twoPacketKernel barΔ μ γ; let c := twoPacketCost barΔ μ γ
  let f : TwoPacketState barΔ → ℝ := fun s ↦ (s.aoi : ℝ)
  let u : ℕ → ℝ := fun T ↦ (1 / (T : ℝ)) * ∑ t ∈ Finset.range T, mdpStrategyTransitionOp P σ t f s₀
  let v : ℕ → ℝ := fun T ↦ (1 / (T : ℝ)) *
    ∑ t ∈ Finset.range T, mdpStrategyTransitionOp P σ t (mdpPolicyCost c (σ t)) s₀
  have hP := isMDPTransitionKernel_twoPacketKernel (barΔ := barΔ) hμ hγ
  have hOp : ∀ k : ℕ, IsMarkovExpectationOp (mdpStrategyTransitionOp P σ k) := fun k ↦ by
    induction k with | zero => exact IsMarkovExpectationOp.id | succ k ih =>
      have hM := isStochasticMatrix_mdpPolicyTransitionMatrix hP (hσ k)
      exact ih.comp ⟨fun _ _ huv s ↦ Finset.sum_le_sum fun s' _ ↦
          mul_le_mul_of_nonneg_left (huv s') (hM.nonneg s s'),
        fun s ↦ by simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] using hM.row_sum s⟩
  have hbds (k : ℕ) : 0 ≤ mdpStrategyTransitionOp P σ k f s₀ ∧
      mdpStrategyTransitionOp P σ k f s₀ ≤ (barΔ : ℝ) :=
    ⟨(hOp k).nonneg (fun s ↦ Nat.cast_nonneg _) s₀,
      ((hOp k).1 _ _ (fun s ↦ Nat.cast_le.mpr s.aoi_le) s₀).trans_eq ((hOp k).map_const _ s₀)⟩
  have hsub (T : ℕ) : (∑ t ∈ Finset.range T, mdpStrategyTransitionOp P σ t f s₀) -
      (∑ t ∈ Finset.range T, mdpStrategyTransitionOp P σ t (mdpPolicyCost c (σ t)) s₀) =
      (s₀.aoi : ℝ) - mdpStrategyTransitionOp P σ T f s₀ := by
    have hstep (t : ℕ) : mdpStrategyTransitionOp P σ t (mdpPolicyCost c (σ t)) s₀ =
        mdpStrategyTransitionOp P σ (t + 1) f s₀ := by
      rw [mdpStrategyTransitionOp_succ]
      refine congr_arg (fun g ↦ mdpStrategyTransitionOp P σ t g s₀) (funext fun s ↦ ?_)
      simp only [mdpPolicyCost_apply, twoPacketCost_apply, Matrix.mulVec, dotProduct,
        mdpPolicyTransitionMatrix_apply, Finset.sum_mul, c, P, f]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun s' _ ↦ by ring
    induction T with | zero => simp [f] | succ T ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, hstep T]; linarith
  have hBv := isBoundedUnder_cesaro_mdpStrategyTransitionOp hP c hσ s₀
  have hdiff : Tendsto (fun T ↦ u T - v T) atTop (𝓝 0) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ ↦
      norm_nonneg _) ?_ (tendsto_const_div_atTop_nhds_zero_nat (barΔ : ℝ)))
    filter_upwards [eventually_ge_atTop 1] with T hT
    have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
    have h1 := hbds T; have h2 : (s₀.aoi : ℝ) ≤ barΔ := Nat.cast_le.mpr s₀.aoi_le
    have h0 : (0 : ℝ) ≤ s₀.aoi := Nat.cast_nonneg _
    rw [sub_zero, Real.norm_eq_abs, show u T - v T =
        ((s₀.aoi : ℝ) - mdpStrategyTransitionOp P σ T f s₀) / (T : ℝ) by
      dsimp only [u, v]; rw [← mul_sub, hsub T]; ring, abs_div, abs_of_pos hTpos]
    exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) hTpos.le
  have hBu_le : IsBoundedUnder (· ≤ ·) atTop u := ⟨(barΔ : ℝ), by
    simp only [eventually_map]; filter_upwards [eventually_ge_atTop 1] with T hT
    have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
    have hsum : (∑ t ∈ Finset.range T, mdpStrategyTransitionOp P σ t f s₀) ≤ (T : ℝ) * barΔ :=
      (Finset.sum_le_sum fun t _ ↦ (hbds t).2).trans_eq (by simp)
    calc u T ≤ (1 / (T : ℝ)) * ((T : ℝ) * barΔ) := mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = barΔ := by field_simp [hTpos.ne']⟩
  have hBu_ge : IsBoundedUnder (· ≥ ·) atTop u := ⟨0, by
    simp only [eventually_map]; filter_upwards [eventually_ge_atTop 1] with T _
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ ↦ (hbds t).1)⟩
  refine le_antisymm (limsup_le_of_tendsto_sub hBv.2 hBv.1 hBu_ge hdiff)
    (limsup_le_of_tendsto_sub hBu_ge hBu_le hBv.2 ?_)
  simpa only [neg_sub, neg_zero] using hdiff.neg

/-! ### Section 4: Positive-Transition Stepping and Reachability Primitives -/

/-- Matrix power one-step positive-entry extension under nonnegative transition matrix `M`. -/
theorem pos_pow_succ_of_pos {S : Type*} [Fintype S] [DecidableEq S] {M : Matrix S S ℝ}
    (hnn : ∀ i j, 0 ≤ M i j) {n : ℕ} {x y z : S} (hxy : 0 < (M ^ n) x y) (hyz : 0 < M y z) :
    0 < (M ^ (n + 1)) x z := by
  have hpow_nn : ∀ k i j, 0 ≤ (M ^ k) i j := fun k ↦ by
    induction k with
    | zero => intro i j; rw [pow_zero, Matrix.one_apply]; split_ifs <;> positivity
    | succ k ih =>
      intro i j; rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun w _ ↦ mul_nonneg (ih i w) (hnn w j)
  rw [pow_succ, Matrix.mul_apply]; exact lt_of_lt_of_le (mul_pos hxy hyz)
    (Finset.single_le_sum (fun w _ ↦ mul_nonneg (hpow_nn n x w) (hnn w z)) (Finset.mem_univ y))

/-- Any one-step positive kernel transition gives a positive entry under `uniformPolicyMatrix`. -/
theorem pos_uniform_of_twoPacketKernel_pos {barΔ : ℕ} {μ γ : ℝ} (hμ : IsServiceRate μ)
    (hγ : IsServiceRate γ) {s s' : TwoPacketState barΔ} {a : Bool}
    (hpos : 0 < twoPacketKernel barΔ μ γ s a s') :
    0 < mdpPolicyTransitionMatrix (twoPacketKernel barΔ μ γ) uniformPolicyMatrix s s' := by
  rw [mdpPolicyTransitionMatrix_apply]
  exact lt_of_lt_of_le (mul_pos hpos (by simp [uniformPolicyMatrix_apply])) (Finset.single_le_sum
    (fun b _ ↦ mul_nonneg (twoPacketKernel_nonneg hμ hγ s b s')
      (by simp [uniformPolicyMatrix_apply])) (Finset.mem_univ a))

/-- Under deterministic rule `d`, `twoPacketKernel` entry positivity matches policy matrix entry. -/
theorem pos_det_of_twoPacketKernel_pos {barΔ : ℕ} (μ γ : ℝ) (d : TwoPacketState barΔ → Bool)
    {s s' : TwoPacketState barΔ} (hpos : 0 < twoPacketKernel barΔ μ γ s (d s) s') :
    0 < mdpPolicyTransitionMatrix (twoPacketKernel barΔ μ γ) (deterministicPolicyMatrix d) s s' :=
  by rwa [mdpPolicyTransitionMatrix_deterministicPolicyMatrix]

section KernelPos
variable {b d u s : ℕ}
private lemma p2 {S : Type*} [DecidableEq S] (x t₁ t₂ : S) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : x = t₁ ∧ 0 < a ∨ x = t₂ ∧ 0 < b) :
    0 < (if x = t₁ then a else 0) + (if x = t₂ then b else 0) := by
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · exact add_pos_of_pos_of_nonneg (by simp [h]) (by split_ifs <;> linarith)
  · exact add_pos_of_nonneg_of_pos (by split_ifs <;> linarith) (by simp [h])
private lemma p4 {S : Type*} [DecidableEq S] (x t₁ t₂ t₃ t₄ : S) {a b c d : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (h : x = t₃ ∧ 0 < c ∨ x = t₄ ∧ 0 < d) :
    0 < (if x = t₁ then a else 0) + (if x = t₂ then b else 0) +
      (if x = t₃ then c else 0) + (if x = t₄ then d else 0) := by
  have n1 : 0 ≤ (if x = t₁ then a else 0) := by split_ifs <;> linarith
  have n2 : 0 ≤ (if x = t₂ then b else 0) := by split_ifs <;> linarith
  rcases h with ⟨hx, h⟩ | ⟨hx, h⟩
  · subst hx
    have n4 : 0 ≤ (if x = t₄ then d else 0) := by split_ifs <;> linarith
    have n12 : 0 < (if x = t₁ then a else 0) + (if x = t₂ then b else 0) + c := by linarith
    simpa using add_pos_of_pos_of_nonneg n12 n4
  · subst hx
    have n3 : 0 ≤ (if x = t₃ then c else 0) := by split_ifs <;> linarith
    have n123 : 0 ≤ (if x = t₁ then a else 0) + (if x = t₂ then b else 0) +
        (if x = t₃ then c else 0) := by linarith
    simpa using add_pos_of_nonneg_of_pos n123 h

theorem twoPacketKernel_empty_false_pos (μ γ : ℝ) (h1 : 1 ≤ d) (hl : d ≤ b) :
    0 < twoPacketKernel b μ γ (twoPacketEmpty b d h1 hl) false (twoPacketEmpty b (ageLimit b d)
      (one_le_ageLimit (h1.trans hl) d) (ageLimit_le b d)) := by
  simp [twoPacketKernel_empty_false]
theorem twoPacketKernel_empty_true_sampOnly_pos (μ : ℝ) {γ : ℝ} (hγ : IsServiceRate γ)
    (h1 : 1 ≤ d) (hl : d ≤ b) : 0 < twoPacketKernel b μ γ (twoPacketEmpty b d h1 hl) true
      (twoPacketSampOnly b (ageLimit b d) 0 (one_le_ageLimit (h1.trans hl) d)
        (ageLimit_le b d) (Nat.zero_le _)) := by
  rw [twoPacketKernel_empty_true]; exact p2 _ _ _ hγ.pos.le hγ.sub_nonneg (.inl ⟨rfl, hγ.pos⟩)
theorem twoPacketKernel_empty_true_ctrlOnly_pos (μ : ℝ) {γ : ℝ} (hγlt : γ < 1) (hγ₀ : 0 ≤ γ)
    (h1 : 1 ≤ d) (hl : d ≤ b) : 0 < twoPacketKernel b μ γ (twoPacketEmpty b d h1 hl) true
      (twoPacketCtrlOnly b (ageLimit b d) (one_le_ageLimit (h1.trans hl) d) (ageLimit_le b d)) := by
  rw [twoPacketKernel_empty_true]
  exact p2 _ _ _ hγ₀ (sub_pos.mpr hγlt).le (.inr ⟨rfl, sub_pos.mpr hγlt⟩)
theorem twoPacketKernel_ctrlFull_bothSrv_pos (μ : ℝ) {γ : ℝ} (hγ : IsServiceRate γ) (h1 : 1 ≤ d)
    (hl : d ≤ b) (a : Bool) : 0 < twoPacketKernel b μ γ (twoPacketCtrlFull b d h1 hl) a
      (twoPacketBothSrv b (ageLimit b d) 0 (one_le_ageLimit (h1.trans hl) d)
        (ageLimit_le b d) (Nat.zero_le _)) := by
  rw [twoPacketKernel_ctrlFull]; exact p2 _ _ _ hγ.pos.le hγ.sub_nonneg (.inl ⟨rfl, hγ.pos⟩)
theorem twoPacketKernel_ctrlFull_ctrlFull_pos (μ : ℝ) {γ : ℝ} (hγlt : γ < 1) (hγ₀ : 0 ≤ γ)
    (h1 : 1 ≤ d) (hl : d ≤ b) (a : Bool) : 0 < twoPacketKernel b μ γ (twoPacketCtrlFull b d h1 hl)
      a (twoPacketCtrlFull b (ageLimit b d) (one_le_ageLimit (h1.trans hl) d)
        (ageLimit_le b d)) := by
  rw [twoPacketKernel_ctrlFull]
  exact p2 _ _ _ hγ₀ (sub_pos.mpr hγlt).le (.inr ⟨rfl, sub_pos.mpr hγlt⟩)
theorem twoPacketKernel_ctrlOnly_false_sampOnly_pos (μ : ℝ) {γ : ℝ} (hγ : IsServiceRate γ)
    (h1 : 1 ≤ d) (hl : d ≤ b) : 0 < twoPacketKernel b μ γ (twoPacketCtrlOnly b d h1 hl) false
      (twoPacketSampOnly b (ageLimit b d) 0 (one_le_ageLimit (h1.trans hl) d)
        (ageLimit_le b d) (Nat.zero_le _)) := by
  rw [twoPacketKernel_ctrlOnly_false]; exact p2 _ _ _ hγ.pos.le hγ.sub_nonneg (.inl ⟨rfl, hγ.pos⟩)
theorem twoPacketKernel_ctrlOnly_true_bothSrv_pos (μ : ℝ) {γ : ℝ} (hγ : IsServiceRate γ)
    (h1 : 1 ≤ d) (hl : d ≤ b) : 0 < twoPacketKernel b μ γ (twoPacketCtrlOnly b d h1 hl) true
      (twoPacketBothSrv b (ageLimit b d) 0 (one_le_ageLimit (h1.trans hl) d)
        (ageLimit_le b d) (Nat.zero_le _)) := by
  rw [twoPacketKernel_ctrlOnly_true]; exact p2 _ _ _ hγ.pos.le hγ.sub_nonneg (.inl ⟨rfl, hγ.pos⟩)
theorem twoPacketKernel_ctrlOnly_true_ctrlFull_pos (μ : ℝ) {γ : ℝ} (hγlt : γ < 1) (hγ₀ : 0 ≤ γ)
    (h1 : 1 ≤ d) (hl : d ≤ b) : 0 < twoPacketKernel b μ γ (twoPacketCtrlOnly b d h1 hl) true
      (twoPacketCtrlFull b (ageLimit b d) (one_le_ageLimit (h1.trans hl) d) (ageLimit_le b d)) := by
  rw [twoPacketKernel_ctrlOnly_true]
  exact p2 _ _ _ hγ₀ (sub_pos.mpr hγlt).le (.inr ⟨rfl, sub_pos.mpr hγlt⟩)
theorem twoPacketKernel_bothSrv_sampOnly_pos {μ γ : ℝ} (hμ : IsServiceRate μ)
    (hγ : IsServiceRate γ) (h1 : 1 ≤ d) (hl : d ≤ b) (hs : s ≤ b) (a : Bool) :
    0 < twoPacketKernel b μ γ (twoPacketBothSrv b d s h1 hl hs) a (twoPacketSampOnly b
      (ageLimit b s) 0 (one_le_ageLimit (h1.trans hl) s) (ageLimit_le b s) (Nat.zero_le _)) := by
  rw [twoPacketKernel_bothSrv]
  exact p4 _ _ _ _ _ (mul_nonneg hγ.sub_nonneg hμ.sub_nonneg) (mul_nonneg hγ.pos.le hμ.sub_nonneg)
    (mul_nonneg hγ.sub_nonneg hμ.pos.le) (mul_nonneg hγ.pos.le hμ.pos.le)
    (.inr ⟨rfl, mul_pos hγ.pos hμ.pos⟩)
theorem twoPacketKernel_sampFull_sampOnly_pos {μ : ℝ} (γ : ℝ) (hμ : IsServiceRate μ)
    (h1 : 1 ≤ d) (hl : d ≤ b) (hu : u ≤ b) (hs : s ≤ b) (a : Bool) :
    0 < twoPacketKernel b μ γ (twoPacketSampFull b d u s h1 hl hu hs) a (twoPacketSampOnly b
      (ageLimit b s) (ageLimit b u) (one_le_ageLimit (h1.trans hl) s) (ageLimit_le b s)
      (ageLimit_le b u)) := by
  rw [twoPacketKernel_sampFull]; exact p2 _ _ _ hμ.pos.le hμ.sub_nonneg (.inl ⟨rfl, hμ.pos⟩)
theorem twoPacketKernel_sampFull_sampFull_pos {μ : ℝ} (γ : ℝ) (hμlt : μ < 1) (hμ₀ : 0 ≤ μ)
    (h1 : 1 ≤ d) (hl : d ≤ b) (hu : u ≤ b) (hs : s ≤ b) (a : Bool) :
    0 < twoPacketKernel b μ γ (twoPacketSampFull b d u s h1 hl hu hs) a (twoPacketSampFull b
      (ageLimit b d) (ageLimit b u) (ageLimit b s) (one_le_ageLimit (h1.trans hl) d)
      (ageLimit_le b d) (ageLimit_le b u) (ageLimit_le b s)) := by
  rw [twoPacketKernel_sampFull]
  exact p2 _ _ _ hμ₀ (sub_pos.mpr hμlt).le (.inr ⟨rfl, sub_pos.mpr hμlt⟩)
theorem twoPacketKernel_sampOnly_false_empty_pos {μ : ℝ} (γ : ℝ) (hμ : IsServiceRate μ)
    (h1 : 1 ≤ d) (hl : d ≤ b) (hs : s ≤ b) :
    0 < twoPacketKernel b μ γ (twoPacketSampOnly b d s h1 hl hs) false (twoPacketEmpty b
      (ageLimit b s) (one_le_ageLimit (h1.trans hl) s) (ageLimit_le b s)) := by
  rw [twoPacketKernel_sampOnly_false]; exact p2 _ _ _ hμ.sub_nonneg hμ.pos.le (.inr ⟨rfl, hμ.pos⟩)
theorem twoPacketKernel_sampOnly_true_sampOnly_pos {μ γ : ℝ} (hμ : IsServiceRate μ)
    (hγ : IsServiceRate γ) (h1 : 1 ≤ d) (hl : d ≤ b) (hs : s ≤ b) :
    0 < twoPacketKernel b μ γ (twoPacketSampOnly b d s h1 hl hs) true (twoPacketSampOnly b
      (ageLimit b s) 0 (one_le_ageLimit (h1.trans hl) s) (ageLimit_le b s) (Nat.zero_le _)) := by
  rw [twoPacketKernel_sampOnly_true]
  exact p4 _ _ _ _ _ (mul_nonneg hγ.sub_nonneg hμ.sub_nonneg) (mul_nonneg hγ.sub_nonneg hμ.pos.le)
    (mul_nonneg hγ.pos.le hμ.sub_nonneg) (mul_nonneg hγ.pos.le hμ.pos.le)
    (.inr ⟨rfl, mul_pos hγ.pos hμ.pos⟩)
theorem twoPacketKernel_sampOnly_true_sampFull_pos {μ γ : ℝ} (hμlt : μ < 1) (hμ₀ : 0 ≤ μ)
    (hγ : IsServiceRate γ) (h1 : 1 ≤ d) (hl : d ≤ b) (hs : s ≤ b) :
    0 < twoPacketKernel b μ γ (twoPacketSampOnly b d s h1 hl hs) true (twoPacketSampFull b
      (ageLimit b d) 0 (ageLimit b s) (one_le_ageLimit (h1.trans hl) d) (ageLimit_le b d)
      (Nat.zero_le _) (ageLimit_le b s)) := by
  rw [twoPacketKernel_sampOnly_true]; have h1m := sub_pos.mpr hμlt
  exact p4 _ _ _ _ _ (mul_nonneg hγ.sub_nonneg h1m.le) (mul_nonneg hγ.sub_nonneg hμ₀)
    (mul_nonneg hγ.pos.le h1m.le) (mul_nonneg hγ.pos.le hμ₀) (.inl ⟨rfl, mul_pos hγ.pos h1m⟩)
end KernelPos

private lemma ageLimit_iterate_eq (barΔ ξ k : ℕ) (hξ : ξ ≤ barΔ) :
    (ageLimit barΔ)^[k] ξ = min (ξ + k) barΔ := by
  induction k generalizing ξ with | zero => simp [hξ] | succ k ih =>
    rw [Function.iterate_succ_apply, ih (ageLimit barΔ ξ) (ageLimit_le barΔ ξ), ageLimit_def]; omega
private lemma pow_iterate_bar_pos {barΔ : ℕ}
    {M : Matrix (TwoPacketState barΔ) (TwoPacketState barΔ) ℝ} (hnn : ∀ i j, 0 ≤ M i j)
    (f : ℕ → TwoPacketState barΔ) (hstep : ∀ k, 0 < M (f k) (f (k + 1))) :
    0 < (M ^ barΔ) (f 0) (f barΔ) := by
  have hgen : ∀ k : ℕ, 0 < (M ^ k) (f 0) (f k) := fun k ↦ by
    induction k with | zero => simp | succ k ih => exact pos_pow_succ_of_pos hnn ih (hstep k)
  exact hgen barΔ

/-- From `twoPacketEmpty barΔ 1`, any `twoPacketEmpty barΔ δ` is reachable in `δ - 1` steps. -/
theorem pow_empty_one_pos {barΔ : ℕ} {M : Matrix (TwoPacketState barΔ) (TwoPacketState barΔ) ℝ}
    (hnn : ∀ i j, 0 ≤ M i j)
    (hstep : ∀ (δ : ℕ) (h1 : 1 ≤ δ) (hle : δ ≤ barΔ), 0 < M (twoPacketEmpty barΔ δ h1 hle)
      (twoPacketEmpty barΔ (ageLimit barΔ δ) (one_le_ageLimit (h1.trans hle) δ)
        (ageLimit_le barΔ δ)))
    (hbar : 1 ≤ barΔ) {δ : ℕ} (h1 : 1 ≤ δ) (hle : δ ≤ barΔ) :
    0 < (M ^ (δ - 1)) (twoPacketEmpty barΔ 1 le_rfl hbar) (twoPacketEmpty barΔ δ h1 hle) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h1; rw [Nat.add_sub_cancel]
  induction k with | zero => simp | succ k ih =>
    have hle' : k + 1 ≤ barΔ := by omega
    have hst := hstep (k + 1) (by omega) hle'
    rw [show twoPacketEmpty barΔ (ageLimit barΔ (k + 1)) (one_le_ageLimit
        ((by omega : 1 ≤ k + 1).trans hle') (k + 1)) (ageLimit_le barΔ (k + 1)) =
        twoPacketEmpty barΔ (k + 2) (by omega) hle by
      ext <;> simp [twoPacketEmpty, ageLimit_of_lt (by omega : k + 1 < barΔ)]] at hst
    exact pos_pow_succ_of_pos hnn (ih (by omega) hle') hst

/-- From any `twoPacketCtrlFull barΔ δ`, `barΔ` self-steps reach `twoPacketCtrlFull barΔ barΔ`. -/
theorem pow_ctrlFull_bar_pos {barΔ : ℕ} {M : Matrix (TwoPacketState barΔ) (TwoPacketState barΔ) ℝ}
    (hnn : ∀ i j, 0 ≤ M i j)
    (hstep : ∀ (δ : ℕ) (h1 : 1 ≤ δ) (hle : δ ≤ barΔ), 0 < M (twoPacketCtrlFull barΔ δ h1 hle)
      (twoPacketCtrlFull barΔ (ageLimit barΔ δ) (one_le_ageLimit (h1.trans hle) δ)
        (ageLimit_le barΔ δ)))
    {δ : ℕ} (h1 : 1 ≤ δ) (hle : δ ≤ barΔ) :
    0 < (M ^ barΔ) (twoPacketCtrlFull barΔ δ h1 hle)
      (twoPacketCtrlFull barΔ barΔ (h1.trans hle) le_rfl) := by
  have hL (ξ k) (hξ : ξ ≤ barΔ) : (ageLimit barΔ)^[k] ξ ≤ barΔ :=
    (ageLimit_iterate_eq barΔ ξ k hξ) ▸ min_le_right _ _
  have h1k (k) : 1 ≤ (ageLimit barΔ)^[k] δ :=
    (ageLimit_iterate_eq barΔ δ k hle) ▸ le_min (by omega) (h1.trans hle)
  let f : ℕ → TwoPacketState barΔ :=
    fun k ↦ twoPacketCtrlFull barΔ ((ageLimit barΔ)^[k] δ) (h1k k) (hL δ k hle)
  rw [show twoPacketCtrlFull barΔ δ h1 hle = f 0 by ext <;> simp [f, twoPacketCtrlFull],
    show twoPacketCtrlFull barΔ barΔ (h1.trans hle) le_rfl = f barΔ by
      ext <;> simp [f, twoPacketCtrlFull, ageLimit_iterate_eq barΔ δ barΔ hle]]
  refine pow_iterate_bar_pos hnn f fun k ↦ ?_
  have hs := hstep ((ageLimit barΔ)^[k] δ) (h1k k) (hL δ k hle)
  rwa [show twoPacketCtrlFull barΔ (ageLimit barΔ ((ageLimit barΔ)^[k] δ)) (one_le_ageLimit
      ((h1k k).trans (hL δ k hle)) _) (ageLimit_le barΔ _) = f (k + 1) by
    ext <;> simp [f, twoPacketCtrlFull, Function.iterate_succ_apply']] at hs

/-- From `twoPacketSampFull barΔ δ Δb Δs`, `barΔ` steps reach `(barΔ, 0, 0, 1, 1, barΔ, barΔ)`.
-/
theorem pow_sampFull_bar_pos {barΔ : ℕ} {M : Matrix (TwoPacketState barΔ) (TwoPacketState barΔ) ℝ}
    (hnn : ∀ i j, 0 ≤ M i j)
    (hstep : ∀ (δ Δb Δs : ℕ) (h1 : 1 ≤ δ) (hle : δ ≤ barΔ) (hb : Δb ≤ barΔ) (hs : Δs ≤ barΔ),
      0 < M (twoPacketSampFull barΔ δ Δb Δs h1 hle hb hs)
        (twoPacketSampFull barΔ (ageLimit barΔ δ) (ageLimit barΔ Δb) (ageLimit barΔ Δs)
          (one_le_ageLimit (h1.trans hle) δ) (ageLimit_le barΔ δ) (ageLimit_le barΔ Δb)
          (ageLimit_le barΔ Δs)))
    {δ Δb Δs : ℕ} (h1 : 1 ≤ δ) (hle : δ ≤ barΔ) (hb : Δb ≤ barΔ) (hs : Δs ≤ barΔ) :
    0 < (M ^ barΔ) (twoPacketSampFull barΔ δ Δb Δs h1 hle hb hs)
      (twoPacketSampFull barΔ barΔ barΔ barΔ (h1.trans hle) le_rfl le_rfl le_rfl) := by
  have hL (ξ k) (hξ : ξ ≤ barΔ) : (ageLimit barΔ)^[k] ξ ≤ barΔ :=
    (ageLimit_iterate_eq barΔ ξ k hξ) ▸ min_le_right _ _
  have h1k (k) : 1 ≤ (ageLimit barΔ)^[k] δ :=
    (ageLimit_iterate_eq barΔ δ k hle) ▸ le_min (by omega) (h1.trans hle)
  let f : ℕ → TwoPacketState barΔ := fun k ↦ twoPacketSampFull barΔ ((ageLimit barΔ)^[k] δ)
    ((ageLimit barΔ)^[k] Δb) ((ageLimit barΔ)^[k] Δs) (h1k k) (hL δ k hle) (hL Δb k hb)
    (hL Δs k hs)
  rw [show twoPacketSampFull barΔ δ Δb Δs h1 hle hb hs = f 0 by ext <;> simp [f, twoPacketSampFull],
    show twoPacketSampFull barΔ barΔ barΔ barΔ (h1.trans hle) le_rfl le_rfl le_rfl = f barΔ by
      ext <;> simp [f, twoPacketSampFull, ageLimit_iterate_eq barΔ _ barΔ, hle, hb, hs]]
  refine pow_iterate_bar_pos hnn f fun k ↦ ?_
  have hst := hstep ((ageLimit barΔ)^[k] δ) ((ageLimit barΔ)^[k] Δb) ((ageLimit barΔ)^[k] Δs)
    (h1k k) (hL δ k hle) (hL Δb k hb) (hL Δs k hs)
  rwa [show twoPacketSampFull barΔ (ageLimit barΔ ((ageLimit barΔ)^[k] δ))
      (ageLimit barΔ ((ageLimit barΔ)^[k] Δb)) (ageLimit barΔ ((ageLimit barΔ)^[k] Δs))
      (one_le_ageLimit ((h1k k).trans (hL δ k hle)) _) (ageLimit_le barΔ _) (ageLimit_le barΔ _)
      (ageLimit_le barΔ _) = f (k + 1) by
    ext <;> simp [f, twoPacketSampFull, Function.iterate_succ_apply']] at hst

end Papers.arxiv_2208_06177
