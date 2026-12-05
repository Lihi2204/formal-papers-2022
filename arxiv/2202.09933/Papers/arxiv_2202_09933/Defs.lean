module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Heidari, Achilleas Anastasopoulos,
   S. Sandeep Pradhan, "Upper Bounds on the Feedback Error Exponent of Channels With States and
   Memory", arXiv:2202.09933 (v1), https://arxiv.org/abs/2202.09933. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import PaperLib.InformationTheory.Entropy.Shannon

/-!
# Channel Model and Variable-Length Code Definitions (`arXiv:2202.09933v1`, Section II)

Canonical Lean 4 definitions for causal state-dependent discrete channels and variable-length
feedback codes (VLCs) corresponding to `main_arxiv.tex`
(`arXiv:2202.09933v1`, Section II).

## Main declarations

- `takePrefix`, `condPMF`: prefix truncation and finite conditional probability mass functions.
- `StateKernel`, `InputStrategy`, `feasibleJointPMF`, `IsFeasibleJointPMF`: causal state
  evolution kernels, causal randomized input strategies, and the feasible joint distribution
  family $\mathcal{P}^N$.
- `VLC`, `vlcConditionalPathPMF`, `vlcJointPMF`, `VLC.decode`, `VLC.errorProb`,
  `VLC.expectedStopTime`: $(M, N)$-variable-length codes with causal feedback and bounded stopping
  time (Definition 1).
- `IsAchievableRate`, `feedbackCapacity`, `IsAchievableErrorExponent`: operational achievable
  rate, feedback capacity $\mathcal{C}_F^{\mathrm{VLC}}$, and achievable
  error exponent $E(R)$.

## Formalization notes

See `Papers/arxiv_2202_09933/README.md` (`## Formalization Notes` and `## Refuted Key Results`)
for the refuted claims of `arXiv:2202.09933v1`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Filter MeasureTheory ProbabilityTheory InformationTheory Set

namespace Papers.arxiv_2202_09933

/-! ### Prefix utilities and conditional probability mass functions -/

section PrefixHelpers

/-- Truncates a length-`N` tuple `f` to a prefix of length `k ≤ N`. -/
def takePrefix {α : Type*} {N : ℕ} (k : ℕ) (hk : k ≤ N) (f : Fin N → α) : Fin k → α :=
  fun i ↦ f ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩

/-- Definitional unfolding of `takePrefix`. -/
lemma takePrefix_def {α : Type*} {N : ℕ} (k : ℕ) (hk : k ≤ N) (f : Fin N → α) :
    takePrefix k hk f = fun i ↦ f ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩ := by rfl

/-- Evaluation of `takePrefix` at index `i : Fin k`. -/
@[simp, grind =]
lemma takePrefix_apply {α : Type*} {N : ℕ} (k : ℕ) (hk : k ≤ N) (f : Fin N → α) (i : Fin k) :
    takePrefix k hk f i = f ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩ := by rfl

/-- `takePrefix N le_rfl` is the identity on `Fin N → α`. -/
@[simp]
lemma takePrefix_self {α : Type*} {N : ℕ} (f : Fin N → α) :
    takePrefix N le_rfl f = f := by
  ext i; rfl

/-- `takePrefix` of `Fin.snoc z a` at length `N` recovers `z`. -/
@[simp]
lemma takePrefix_snoc {α : Type*} {N : ℕ} (z : Fin N → α) (a : α) :
    takePrefix N (Nat.le_succ N) (Fin.snoc z a) = z := by
  ext i; simp [Fin.snoc]

/-- Conditional `PMF` of `U` given `V = v`, falling back to uniform distribution on `α` when
`P.map V v = 0`. -/
def condPMF {Ω α β : Type*} [Fintype α] [Nonempty α] (P : PMF Ω) (U : Ω → α)
    (V : Ω → β) (v : β) : PMF α :=
  if h : P.map V v ≠ 0 then (P.fiberCond V v h).map U else PMF.uniformFintype α

/-- Definitional unfolding of `condPMF`. -/
lemma condPMF_def {Ω α β : Type*} [Fintype α] [Nonempty α] (P : PMF Ω) (U : Ω → α)
    (V : Ω → β) (v : β) :
    condPMF P U V v =
      if h : P.map V v ≠ 0 then (P.fiberCond V v h).map U else PMF.uniformFintype α := by rfl

/-- When `P.map V v ≠ 0`, `condPMF P U V v` equals `(P.fiberCond V v h).map U`. -/
lemma condPMF_of_ne_zero {Ω α β : Type*} [Fintype α] [Nonempty α] (P : PMF Ω) (U : Ω → α)
    (V : Ω → β) {v : β} (hv : P.map V v ≠ 0) :
    condPMF P U V v = (P.fiberCond V v hv).map U := by
  rw [condPMF_def]
  split_ifs
  rfl

/-- When `P.map V v = 0`, `condPMF P U V v` equals `PMF.uniformFintype α`. -/
lemma condPMF_of_eq_zero {Ω α β : Type*} [Fintype α] [Nonempty α] (P : PMF Ω) (U : Ω → α)
    (V : Ω → β) {v : β} (hv : P.map V v = 0) :
    condPMF P U V v = PMF.uniformFintype α := by
  rw [condPMF_def]
  split_ifs with h
  · exact absurd hv h
  · rfl

/-- Pointwise evaluation of `condPMF` as a ratio of finite sums on `[Fintype Ω]`. -/
lemma toReal_condPMF_apply {Ω α β : Type*} [Fintype Ω] [Fintype α] [Nonempty α]
    [DecidableEq α] [DecidableEq β] (P : PMF Ω) (U : Ω → α) (V : Ω → β) {v : β}
    (hv : P.map V v ≠ 0) (a : α) :
    (condPMF P U V v a).toReal =
      (∑ ω : Ω, if U ω = a ∧ V ω = v then (P ω).toReal else 0) / (P.map V v).toReal := by
  classical
  have hts : (∑' ω : Ω, if a = U ω then P.fiberCond V v hv ω else 0) =
      ∑ ω : Ω, if a = U ω then P.fiberCond V v hv ω else 0 := tsum_fintype _
  have hterm : ∀ ω : Ω, (if a = U ω then P.fiberCond V v hv ω else 0) =
      (if U ω = a ∧ V ω = v then P ω else 0) * (P.map V v)⁻¹ := fun ω ↦ by
    rw [PMF.fiberCond_apply]
    by_cases hU : U ω = a <;> by_cases hV : V ω = v
    · simp [hU, hV]
    · simp [hU, hV]
    · have hU' : a ≠ U ω := fun h ↦ hU h.symm
      simp [hU, hU', hV]
    · have hU' : a ≠ U ω := fun h ↦ hU h.symm
      simp [hU, hU', hV]
  have hsum : (∑ ω : Ω, if a = U ω then P.fiberCond V v hv ω else 0) =
      (∑ ω : Ω, if U ω = a ∧ V ω = v then P ω else 0) * (P.map V v)⁻¹ := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    convert hterm ω
  rw [condPMF_of_ne_zero P U V hv, PMF.map_apply]
  trans ((∑ ω : Ω, if U ω = a ∧ V ω = v then P ω else 0) * (P.map V v)⁻¹).toReal
  · congr 1
    convert hts.trans hsum
  · rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ← div_eq_mul_inv]
    congr 1
    rw [ENNReal.toReal_sum fun ω _ ↦ by split_ifs <;> simp [P.apply_ne_top]]
    exact Finset.sum_congr rfl fun ω _ ↦ by split_ifs <;> [rfl; simp]

end PrefixHelpers

/-! ### Channels with causal stochastic states and the family $\mathcal{P}^N$ -/

section ChannelModel

/-- Causal stochastic state transition kernel $P_{t,S}(s_t \mid s^{t-1}, x^{t-1})$. -/
abbrev StateKernel (X S : Type*) : Type _ :=
  ∀ t : ℕ, (Fin t → S) → (Fin t → X) → PMF S

/-- Causal randomized input strategy $P_{t,X}(x_t \mid x^{t-1}, y^{t-1})$. -/
abbrev InputStrategy (X Y : Type*) : Type _ :=
  ∀ t : ℕ, (Fin t → X) → (Fin t → Y) → PMF X

/-- Joint distribution on $(X^N, S^N, Y^N)$ induced by channel collection `Q`, state kernel
`stateKernel`, and causal strategy `input` over `N` channel uses (`eq: factorization of P`). -/
def feasibleJointPMF {X Y S : Type*} (Q : S → DiscreteChannel X Y)
    (stateKernel : StateKernel X S) (input : InputStrategy X Y) :
    (N : ℕ) → PMF (Fin N → X × S × Y)
  | 0 => PMF.pure Fin.elim0
  | N + 1 =>
    (feasibleJointPMF Q stateKernel input N).bind fun z ↦
      (input N (fun i ↦ (z i).1) (fun i ↦ (z i).2.2)).bind fun x ↦
        (stateKernel N (fun i ↦ (z i).2.1) (fun i ↦ (z i).1)).bind fun s ↦
          (Q s x).map fun y ↦ Fin.snoc z (x, s, y)

/-- Base case `N = 0` for `feasibleJointPMF`. -/
@[simp]
lemma feasibleJointPMF_zero {X Y S : Type*} (Q : S → DiscreteChannel X Y)
    (stateKernel : StateKernel X S) (input : InputStrategy X Y) :
    feasibleJointPMF Q stateKernel input 0 = PMF.pure Fin.elim0 := by rfl

/-- Inductive step `N + 1` for `feasibleJointPMF`. -/
lemma feasibleJointPMF_succ {X Y S : Type*} (Q : S → DiscreteChannel X Y)
    (stateKernel : StateKernel X S) (input : InputStrategy X Y) (N : ℕ) :
    feasibleJointPMF Q stateKernel input (N + 1) =
      (feasibleJointPMF Q stateKernel input N).bind fun z ↦
        (input N (fun i ↦ (z i).1) (fun i ↦ (z i).2.2)).bind fun x ↦
          (stateKernel N (fun i ↦ (z i).2.1) (fun i ↦ (z i).1)).bind fun s ↦
            (Q s x).map fun y ↦ Fin.snoc z (x, s, y) := by rfl

/-- Pointwise evaluation of `feasibleJointPMF ... (N + 1)` at `Fin.snoc z (x, s, y)`. -/
@[simp]
lemma feasibleJointPMF_snoc {X Y S : Type*} (Q : S → DiscreteChannel X Y)
    (stateKernel : StateKernel X S) (input : InputStrategy X Y) (N : ℕ)
    (z : Fin N → X × S × Y) (x : X) (s : S) (y : Y) :
    feasibleJointPMF Q stateKernel input (N + 1) (Fin.snoc z (x, s, y)) =
      feasibleJointPMF Q stateKernel input N z *
        input N (fun i ↦ (z i).1) (fun i ↦ (z i).2.2) x *
        stateKernel N (fun i ↦ (z i).2.1) (fun i ↦ (z i).1) s *
        Q s x y := by
  classical
  rw [feasibleJointPMF_succ, PMF.bind_apply, tsum_eq_single z]
  · rw [PMF.bind_apply, tsum_eq_single x]
    · rw [PMF.bind_apply, tsum_eq_single s]
      · rw [PMF.map_apply, tsum_eq_single y]
        · simp [mul_assoc]
        · intro y' hy'
          have hne : (Fin.snoc z (x, s, y) : Fin (N + 1) → X × S × Y) ≠
              Fin.snoc z (x, s, y') := fun h ↦ by
            have := congrArg (fun f : Fin (N + 1) → X × S × Y ↦ f (Fin.last N)) h
            simp only [Fin.snoc_last] at this
            exact hy' (congrArg (fun p : X × S × Y ↦ p.2.2) this).symm
          simp [hne]
      · intro s' hs'
        rw [PMF.map_apply, tsum_eq_zero_iff.mpr, mul_zero]
        intro y'
        have hne : (Fin.snoc z (x, s, y) : Fin (N + 1) → X × S × Y) ≠
            Fin.snoc z (x, s', y') := fun h ↦ by
          have := congrArg (fun f : Fin (N + 1) → X × S × Y ↦ f (Fin.last N)) h
          simp only [Fin.snoc_last] at this
          exact hs' (congrArg (fun p : X × S × Y ↦ p.2.1) this).symm
        simp [hne]
    · intro x' hx'
      rw [PMF.bind_apply, tsum_eq_zero_iff.mpr, mul_zero]
      intro s'
      rw [PMF.map_apply, tsum_eq_zero_iff.mpr, mul_zero]
      intro y'
      have hne : (Fin.snoc z (x, s, y) : Fin (N + 1) → X × S × Y) ≠
          Fin.snoc z (x', s', y') := fun h ↦ by
        have := congrArg (fun f : Fin (N + 1) → X × S × Y ↦ f (Fin.last N)) h
        simp only [Fin.snoc_last] at this
        exact hx' (congrArg Prod.fst this).symm
      simp [hne]
  · intro z' hz'
    rw [PMF.bind_apply, tsum_eq_zero_iff.mpr, mul_zero]
    intro x'
    rw [PMF.bind_apply, tsum_eq_zero_iff.mpr, mul_zero]
    intro s'
    rw [PMF.map_apply, tsum_eq_zero_iff.mpr, mul_zero]
    intro y'
    have hne : (Fin.snoc z (x, s, y) : Fin (N + 1) → X × S × Y) ≠
        Fin.snoc z' (x', s', y') := fun h ↦ by
      apply hz'
      funext i
      have := congrArg (fun f : Fin (N + 1) → X × S × Y ↦ f i.castSucc) h
      simpa only [Fin.snoc_castSucc] using this.symm
    simp [hne]

/-- Exact product factorization of `feasibleJointPMF` (`eq: factorization of P`). -/
theorem feasibleJointPMF_apply {X Y S : Type*} (Q : S → DiscreteChannel X Y)
    (stateKernel : StateKernel X S) (input : InputStrategy X Y) :
    ∀ (N : ℕ) (z : Fin N → X × S × Y),
      feasibleJointPMF Q stateKernel input N z =
        ∏ t : Fin N,
          input t.1 (fun i : Fin t.1 ↦ (z ⟨i.1, i.2.trans t.2⟩).1)
            (fun i : Fin t.1 ↦ (z ⟨i.1, i.2.trans t.2⟩).2.2) (z t).1 *
          stateKernel t.1 (fun i : Fin t.1 ↦ (z ⟨i.1, i.2.trans t.2⟩).2.1)
            (fun i : Fin t.1 ↦ (z ⟨i.1, i.2.trans t.2⟩).1) (z t).2.1 *
          Q (z t).2.1 (z t).1 (z t).2.2
  | 0, z => by
    have hz : z = Fin.elim0 := Subsingleton.elim z Fin.elim0
    subst hz
    simp
  | N + 1, z => by
    have hz : z = Fin.snoc (Fin.init z)
        ((z (Fin.last N)).1, (z (Fin.last N)).2.1, (z (Fin.last N)).2.2) := by
      simp
    conv_lhs => rw [hz]
    rw [feasibleJointPMF_snoc, feasibleJointPMF_apply Q stateKernel input N (Fin.init z),
      Fin.prod_univ_castSucc]
    simp only [Fin.init_def, Fin.val_castSucc, Fin.val_last, mul_assoc]
    rfl

/-- Prefix marginal consistency: restricting `feasibleJointPMF ... (N + 1)` via `Fin.init` gives
`feasibleJointPMF ... N`. -/
@[simp]
lemma feasibleJointPMF_map_init {X Y S : Type*} (Q : S → DiscreteChannel X Y)
    (stateKernel : StateKernel X S) (input : InputStrategy X Y) (N : ℕ) :
    (feasibleJointPMF Q stateKernel input (N + 1)).map
        (Fin.init : (Fin (N + 1) → X × S × Y) → Fin N → X × S × Y) =
      feasibleJointPMF Q stateKernel input N := by
  have hinit : ∀ (z : Fin N → X × S × Y) (x : X) (s : S),
      (Fin.init : (Fin (N + 1) → X × S × Y) → Fin N → X × S × Y) ∘
        (fun y : Y ↦ (Fin.snoc z (x, s, y) : Fin (N + 1) → X × S × Y)) =
        fun _ ↦ z := fun z x s ↦ by
    funext y i
    change (Fin.snoc z (x, s, y) : Fin (N + 1) → X × S × Y) i.castSucc = z i
    simp
  rw [feasibleJointPMF_succ, PMF.map_bind]
  conv_rhs => rw [← PMF.bind_pure (feasibleJointPMF Q stateKernel input N)]
  congr 1; funext z
  rw [PMF.map_bind]
  have h2 : (fun x ↦ PMF.map
      (Fin.init : (Fin (N + 1) → X × S × Y) → Fin N → X × S × Y)
      ((stateKernel N (fun i ↦ (z i).2.1) (fun i ↦ (z i).1)).bind fun s ↦
        (Q s x).map fun y ↦ Fin.snoc z (x, s, y))) = fun _ ↦ PMF.pure z :=
    funext fun x ↦ by
      rw [PMF.map_bind]
      have h3 : (fun s ↦ PMF.map
          (Fin.init : (Fin (N + 1) → X × S × Y) → Fin N → X × S × Y)
          ((Q s x).map fun y ↦ Fin.snoc z (x, s, y))) =
          fun _ ↦ PMF.pure z := funext fun s ↦ by
        rw [PMF.map_comp, hinit z x s]
        exact PMF.map_const (Q s x) z
      rw [h3]
      exact PMF.bind_const _ _
  rw [h2]
  exact PMF.bind_const _ _

/-- Membership predicate for the set $\mathcal{P}^N$ of feasible $N$-letter distributions
(`eq: factorization of P`). -/
def IsFeasibleJointPMF {X Y S : Type*} (Q : S → DiscreteChannel X Y)
    (stateKernel : StateKernel X S) (N : ℕ) (P : PMF (Fin N → X × S × Y)) : Prop :=
  ∃ input : InputStrategy X Y, P = feasibleJointPMF Q stateKernel input N

/-- Equivalence characterization of `IsFeasibleJointPMF`. -/
@[simp, grind =]
lemma isFeasibleJointPMF_iff {X Y S : Type*} (Q : S → DiscreteChannel X Y)
    (stateKernel : StateKernel X S) (N : ℕ) (P : PMF (Fin N → X × S × Y)) :
    IsFeasibleJointPMF Q stateKernel N P ↔
      ∃ input : InputStrategy X Y, P = feasibleJointPMF Q stateKernel input N := Iff.rfl

end ChannelModel

/-! ### Variable-length codes (`Def 1`), capacity (`Def 2`), and error exponent (`Def 3`) -/

section VLCCodes

/-- An $(M, N)$-variable-length code (`Def 1`, `main_arxiv.tex:92-106`) with deterministic
causal encoders `e_t : [1:M] × Y^{t-1} → X`, decoders `d_t : Y^t → [1:M]`, and causal
stopping time `1 ≤ T ≤ N` measurable w.r.t. the output filtration `σ(Y^t)`. -/
@[ext]
structure VLC (X Y : Type*) (M N : ℕ) where
  /-- Causal deterministic encoder `e_t : [1:M] × Y^{t-1} → X`. -/
  encoder : ∀ t : Fin N, Fin M → (Fin t.1 → Y) → X
  /-- Decoder `d_t : Y^t → [1:M]`. -/
  decoder : ∀ t : Fin N, (Fin (t.1 + 1) → Y) → Fin M
  /-- Stopping time `T(y^N)` on output realizations. -/
  stopTime : (Fin N → Y) → ℕ
  /-- Positivity of the stopping time: `1 ≤ T`. -/
  stopTime_pos : ∀ y, 1 ≤ stopTime y
  /-- Uniform upper bound `T ≤ N`. -/
  stopTime_le : ∀ y, stopTime y ≤ N
  /-- Causality: `{T = t}` depends only on the first `t` outputs `y^t`. -/
  stopTime_causal : ∀ (t : ℕ) (ht : t ≤ N), ∀ y y',
    (∀ i : Fin t, y ⟨i.1, Nat.lt_of_lt_of_le i.2 ht⟩ =
      y' ⟨i.1, Nat.lt_of_lt_of_le i.2 ht⟩) →
    (stopTime y = t ↔ stopTime y' = t)

/-- Any `VLC X Y M N` has `1 ≤ N` whenever `Y` is nonempty. -/
lemma VLC.one_le_length {X Y : Type*} {M N : ℕ} [Nonempty Y] (vlc : VLC X Y M N) : 1 ≤ N :=
  le_trans (vlc.stopTime_pos (fun _ ↦ Classical.arbitrary Y))
    (vlc.stopTime_le (fun _ ↦ Classical.arbitrary Y))

/-- Final decoded message $\hat{W}_T = d_T(Y^T)$ of a `VLC` on output realization `y`. -/
def VLC.decode {X Y : Type*} {M N : ℕ} (vlc : VLC X Y M N) (y : Fin N → Y) : Fin M :=
  let tIdx : Fin N := ⟨vlc.stopTime y - 1,
    Nat.lt_of_lt_of_le (Nat.sub_lt (vlc.stopTime_pos y) Nat.zero_lt_one) (vlc.stopTime_le y)⟩
  vlc.decoder tIdx fun i ↦
    y ⟨i.1, Nat.lt_of_lt_of_le i.2
      ((Nat.sub_add_cancel (vlc.stopTime_pos y)).le.trans (vlc.stopTime_le y))⟩

/-- Definitional unfolding of `VLC.decode`. -/
lemma VLC.decode_def {X Y : Type*} {M N : ℕ} (vlc : VLC X Y M N) (y : Fin N → Y) :
    vlc.decode y =
      vlc.decoder ⟨vlc.stopTime y - 1,
        Nat.lt_of_lt_of_le (Nat.sub_lt (vlc.stopTime_pos y) Nat.zero_lt_one) (vlc.stopTime_le y)⟩
        fun i ↦ y ⟨i.1, Nat.lt_of_lt_of_le i.2
          ((Nat.sub_add_cancel (vlc.stopTime_pos y)).le.trans (vlc.stopTime_le y))⟩ := by rfl

/-- Message-conditioned `(X^k, S^k, Y^k)` path distribution of a `VLC` for `k ≤ N`. -/
def vlcConditionalPathPMF {X Y S : Type*} {M N : ℕ} (Q : S → DiscreteChannel X Y)
    (stateKernel : StateKernel X S) (vlc : VLC X Y M N) (w : Fin M) :
    (k : ℕ) → k ≤ N → PMF (Fin k → X × S × Y)
  | 0, _ => PMF.pure Fin.elim0
  | k + 1, hk =>
    (vlcConditionalPathPMF Q stateKernel vlc w k (Nat.le_of_succ_le hk)).bind fun z ↦
      let x := vlc.encoder ⟨k, hk⟩ w (fun i ↦ (z i).2.2)
      (stateKernel k (fun i ↦ (z i).2.1) (fun i ↦ (z i).1)).bind fun s ↦
        (Q s x).map fun y ↦ Fin.snoc z (x, s, y)

/-- Base case `k = 0` for `vlcConditionalPathPMF`. -/
@[simp]
lemma vlcConditionalPathPMF_zero {X Y S : Type*} {M N : ℕ} (Q : S → DiscreteChannel X Y)
    (stateKernel : StateKernel X S) (vlc : VLC X Y M N) (w : Fin M) (hk : 0 ≤ N) :
    vlcConditionalPathPMF Q stateKernel vlc w 0 hk = PMF.pure Fin.elim0 := by rfl

/-- Inductive step `k + 1` for `vlcConditionalPathPMF`. -/
lemma vlcConditionalPathPMF_succ {X Y S : Type*} {M N : ℕ} (Q : S → DiscreteChannel X Y)
    (stateKernel : StateKernel X S) (vlc : VLC X Y M N) (w : Fin M) (k : ℕ) (hk : k + 1 ≤ N) :
    vlcConditionalPathPMF Q stateKernel vlc w (k + 1) hk =
      (vlcConditionalPathPMF Q stateKernel vlc w k (Nat.le_of_succ_le hk)).bind fun z ↦
        let x := vlc.encoder ⟨k, hk⟩ w (fun i ↦ (z i).2.2)
        (stateKernel k (fun i ↦ (z i).2.1) (fun i ↦ (z i).1)).bind fun s ↦
          (Q s x).map fun y ↦ Fin.snoc z (x, s, y) := by rfl

/-- Pointwise evaluation of `vlcConditionalPathPMF` at `Fin.snoc z (x, s, y)`. -/
@[simp]
lemma vlcConditionalPathPMF_snoc {X Y S : Type*} [DecidableEq X] {M N : ℕ}
    (Q : S → DiscreteChannel X Y) (stateKernel : StateKernel X S) (vlc : VLC X Y M N)
    (w : Fin M) (k : ℕ) (hk : k + 1 ≤ N) (z : Fin k → X × S × Y) (x : X) (s : S) (y : Y) :
    vlcConditionalPathPMF Q stateKernel vlc w (k + 1) hk (Fin.snoc z (x, s, y)) =
      if x = vlc.encoder ⟨k, hk⟩ w (fun i ↦ (z i).2.2) then
        vlcConditionalPathPMF Q stateKernel vlc w k (Nat.le_of_succ_le hk) z *
          stateKernel k (fun i ↦ (z i).2.1) (fun i ↦ (z i).1) s * Q s x y
      else 0 := by
  classical
  rw [vlcConditionalPathPMF_succ, PMF.bind_apply, tsum_eq_single z]
  · simp only [PMF.bind_apply, PMF.map_apply]
    by_cases hx : x = vlc.encoder ⟨k, hk⟩ w (fun i ↦ (z i).2.2)
    · simp only [hx, ↓reduceIte]
      rw [tsum_eq_single s]
      · rw [tsum_eq_single y]
        · simp [mul_assoc]
        · intro y' hy'
          have hne : (Fin.snoc z (vlc.encoder ⟨k, hk⟩ w (fun i ↦ (z i).2.2), s, y) :
              Fin (k + 1) → X × S × Y) ≠
              Fin.snoc z (vlc.encoder ⟨k, hk⟩ w (fun i ↦ (z i).2.2), s, y') := fun h ↦ by
            have := congrArg (fun f : Fin (k + 1) → X × S × Y ↦ f (Fin.last k)) h
            simp only [Fin.snoc_last] at this
            exact hy' (congrArg (fun p : X × S × Y ↦ p.2.2) this).symm
          split_ifs with heq
          · exact absurd heq hne
          · rfl
      · intro s' hs'
        rw [tsum_eq_zero_iff.mpr, mul_zero]
        intro y'
        have hne : (Fin.snoc z (vlc.encoder ⟨k, hk⟩ w (fun i ↦ (z i).2.2), s, y) :
            Fin (k + 1) → X × S × Y) ≠
            Fin.snoc z (vlc.encoder ⟨k, hk⟩ w (fun i ↦ (z i).2.2), s', y') := fun h ↦ by
          have := congrArg (fun f : Fin (k + 1) → X × S × Y ↦ f (Fin.last k)) h
          simp only [Fin.snoc_last] at this
          exact hs' (congrArg (fun p : X × S × Y ↦ p.2.1) this).symm
        split_ifs with heq
        · exact absurd heq hne
        · rfl
    · simp only [hx, ↓reduceIte, mul_eq_zero]
      right
      rw [tsum_eq_zero_iff]
      intro s'
      rw [tsum_eq_zero_iff.mpr, mul_zero]
      intro y'
      have hne : (Fin.snoc z (x, s, y) : Fin (k + 1) → X × S × Y) ≠
          Fin.snoc z (vlc.encoder ⟨k, hk⟩ w (fun i ↦ (z i).2.2), s', y') := fun h ↦ by
        have := congrArg (fun f : Fin (k + 1) → X × S × Y ↦ f (Fin.last k)) h
        simp only [Fin.snoc_last] at this
        exact hx (congrArg Prod.fst this)
      split_ifs with heq
      · exact absurd heq hne
      · rfl
  · intro z' hz'
    rw [PMF.bind_apply, tsum_eq_zero_iff.mpr, mul_zero]
    intro s'
    rw [PMF.map_apply, tsum_eq_zero_iff.mpr, mul_zero]
    intro y'
    have hne : (Fin.snoc z (x, s, y) : Fin (k + 1) → X × S × Y) ≠
        Fin.snoc z' (vlc.encoder ⟨k, hk⟩ w (fun i ↦ (z' i).2.2), s', y') := fun h ↦ by
      apply hz'
      funext i
      have := congrArg (fun f : Fin (k + 1) → X × S × Y ↦ f i.castSucc) h
      simpa only [Fin.snoc_castSucc] using this.symm
    split_ifs with heq
    · exact absurd heq hne
    · rfl

/-- Prefix marginal consistency of `vlcConditionalPathPMF`. -/
@[simp]
lemma vlcConditionalPathPMF_map_init {X Y S : Type*} {M N : ℕ}
    (Q : S → DiscreteChannel X Y) (stateKernel : StateKernel X S) (vlc : VLC X Y M N)
    (w : Fin M) (k : ℕ) (hk : k + 1 ≤ N) :
    (vlcConditionalPathPMF Q stateKernel vlc w (k + 1) hk).map
        (Fin.init : (Fin (k + 1) → X × S × Y) → Fin k → X × S × Y) =
      vlcConditionalPathPMF Q stateKernel vlc w k (Nat.le_of_succ_le hk) := by
  have hinit : ∀ (z : Fin k → X × S × Y) (x : X) (s : S),
      (Fin.init : (Fin (k + 1) → X × S × Y) → Fin k → X × S × Y) ∘
        (fun y : Y ↦ (Fin.snoc z (x, s, y) : Fin (k + 1) → X × S × Y)) =
        fun _ ↦ z := fun z x s ↦ by
    funext y i
    change (Fin.snoc z (x, s, y) : Fin (k + 1) → X × S × Y) i.castSucc = z i
    simp
  rw [vlcConditionalPathPMF_succ, PMF.map_bind]
  have hkle := Nat.le_of_succ_le hk
  conv_rhs => rw [← PMF.bind_pure (vlcConditionalPathPMF Q stateKernel vlc w k hkle)]
  congr 1; funext z
  rw [PMF.map_bind]
  have h2 : (fun s ↦ PMF.map
      (Fin.init : (Fin (k + 1) → X × S × Y) → Fin k → X × S × Y)
      ((Q s (vlc.encoder ⟨k, hk⟩ w fun i ↦ (z i).2.2)).map fun y ↦
        Fin.snoc z (vlc.encoder ⟨k, hk⟩ w (fun i ↦ (z i).2.2), s, y))) =
      fun _ ↦ PMF.pure z := funext fun s ↦ by
    rw [PMF.map_comp, hinit z (vlc.encoder ⟨k, hk⟩ w fun i ↦ (z i).2.2) s]
    exact PMF.map_const _ z
  rw [h2]
  exact PMF.bind_const _ _

/-- Joint probability mass function on `Fin M × (Fin N → X × S × Y)` induced by uniform message
$W$ over `Fin M` (`[NeZero M]`) and variable-length code `vlc`. -/
def vlcJointPMF {X Y S : Type*} {M N : ℕ} [NeZero M] (Q : S → DiscreteChannel X Y)
    (stateKernel : StateKernel X S) (vlc : VLC X Y M N) :
    PMF (Fin M × (Fin N → X × S × Y)) :=
  (PMF.uniformFintype (Fin M)).bind fun w ↦
    (vlcConditionalPathPMF Q stateKernel vlc w N le_rfl).map (Prod.mk w)

/-- Definitional unfolding of `vlcJointPMF`. -/
lemma vlcJointPMF_def {X Y S : Type*} {M N : ℕ} [NeZero M] (Q : S → DiscreteChannel X Y)
    (stateKernel : StateKernel X S) (vlc : VLC X Y M N) :
    vlcJointPMF Q stateKernel vlc = (PMF.uniformFintype (Fin M)).bind fun w ↦
      (vlcConditionalPathPMF Q stateKernel vlc w N le_rfl).map (Prod.mk w) := by rfl

/-- Pointwise evaluation of `vlcJointPMF` at `(w, z)`. -/
@[simp]
lemma vlcJointPMF_apply {X Y S : Type*} {M N : ℕ} [NeZero M] (Q : S → DiscreteChannel X Y)
    (stateKernel : StateKernel X S) (vlc : VLC X Y M N) (w : Fin M)
    (z : Fin N → X × S × Y) :
    vlcJointPMF Q stateKernel vlc (w, z) =
      (M : ℝ≥0∞)⁻¹ * vlcConditionalPathPMF Q stateKernel vlc w N le_rfl z := by
  classical
  rw [vlcJointPMF_def, PMF.bind_apply, tsum_eq_single w]
  · rw [PMF.uniformFintype_apply, Fintype.card_fin, PMF.map_apply, tsum_eq_single z]
    · simp
    · intro z' hz'; simp [hz'.symm]
  · intro w' hw'
    rw [PMF.map_apply, tsum_eq_zero_iff.mpr, mul_zero]
    intro z'; simp [hw'.symm]

/-- First coordinate marginal of `vlcJointPMF` is uniform on `Fin M`. -/
@[simp]
lemma map_fst_vlcJointPMF {X Y S : Type*} {M N : ℕ} [NeZero M]
    (Q : S → DiscreteChannel X Y) (stateKernel : StateKernel X S) (vlc : VLC X Y M N) :
    (vlcJointPMF Q stateKernel vlc).map Prod.fst = PMF.uniformFintype (Fin M) := by
  rw [vlcJointPMF_def, PMF.map_bind]
  have hrow : (fun w : Fin M ↦
      ((vlcConditionalPathPMF Q stateKernel vlc w N le_rfl).map (Prod.mk w)).map Prod.fst) =
      PMF.pure := funext fun w ↦ by
    rw [PMF.map_comp, show Prod.fst ∘ Prod.mk w = Function.const _ w from rfl, PMF.map_const]
  rw [hrow, PMF.bind_pure]

/-- Average block decoding error probability $P_e = \mathbb{P}(\hat{W}_T \neq W)$ of a `VLC`. -/
def VLC.errorProb {X Y S : Type*} [Fintype X] [Fintype Y] [Fintype S] {M N : ℕ}
    [NeZero M] (Q : S → DiscreteChannel X Y) (stateKernel : StateKernel X S)
    (vlc : VLC X Y M N) : ℝ :=
  ∑ ω : Fin M × (Fin N → X × S × Y),
    if vlc.decode (fun i ↦ (ω.2 i).2.2) ≠ ω.1 then
      (vlcJointPMF Q stateKernel vlc ω).toReal
    else 0

/-- Definitional unfolding of `VLC.errorProb`. -/
lemma VLC.errorProb_def {X Y S : Type*} [Fintype X] [Fintype Y] [Fintype S] {M N : ℕ}
    [NeZero M] (Q : S → DiscreteChannel X Y) (stateKernel : StateKernel X S)
    (vlc : VLC X Y M N) :
    vlc.errorProb Q stateKernel =
      ∑ ω : Fin M × (Fin N → X × S × Y),
        if vlc.decode (fun i ↦ (ω.2 i).2.2) ≠ ω.1 then
          (vlcJointPMF Q stateKernel vlc ω).toReal
        else 0 := by rfl

attribute [irreducible] VLC.errorProb

/-- `0 ≤ vlc.errorProb Q stateKernel`. -/
lemma VLC.errorProb_nonneg {X Y S : Type*} [Fintype X] [Fintype Y] [Fintype S] {M N : ℕ}
    [NeZero M] (Q : S → DiscreteChannel X Y) (stateKernel : StateKernel X S)
    (vlc : VLC X Y M N) : 0 ≤ vlc.errorProb Q stateKernel := by
  rw [VLC.errorProb_def]
  exact Finset.sum_nonneg fun ω _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]

/-- `vlc.errorProb Q stateKernel ≤ 1`. -/
lemma VLC.errorProb_le_one {X Y S : Type*} [Fintype X] [Fintype Y] [Fintype S] {M N : ℕ}
    [NeZero M] (Q : S → DiscreteChannel X Y) (stateKernel : StateKernel X S)
    (vlc : VLC X Y M N) : vlc.errorProb Q stateKernel ≤ 1 := by
  rw [VLC.errorProb_def]
  have hts : (∑' ω : Fin M × (Fin N → X × S × Y), vlcJointPMF Q stateKernel vlc ω) =
      ∑ ω : Fin M × (Fin N → X × S × Y), vlcJointPMF Q stateKernel vlc ω :=
    tsum_fintype _
  have hsum : (∑ ω : Fin M × (Fin N → X × S × Y),
      (vlcJointPMF Q stateKernel vlc ω).toReal) = 1 := by
    rw [← ENNReal.toReal_sum fun ω _ ↦ (vlcJointPMF Q stateKernel vlc).apply_ne_top ω,
      ← hts, (vlcJointPMF Q stateKernel vlc).tsum_coe, ENNReal.toReal_one]
  refine (Finset.sum_le_sum fun ω _ ↦ ?_).trans_eq hsum
  split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]

/-- Expected stopping time $\mathbb{E}[T]$ of a `VLC`. -/
def VLC.expectedStopTime {X Y S : Type*} [Fintype X] [Fintype Y] [Fintype S] {M N : ℕ}
    [NeZero M] (Q : S → DiscreteChannel X Y) (stateKernel : StateKernel X S)
    (vlc : VLC X Y M N) : ℝ :=
  ∑ ω : Fin M × (Fin N → X × S × Y),
    (vlcJointPMF Q stateKernel vlc ω).toReal * (vlc.stopTime (fun i ↦ (ω.2 i).2.2) : ℝ)

/-- Definitional unfolding of `VLC.expectedStopTime`. -/
lemma VLC.expectedStopTime_def {X Y S : Type*} [Fintype X] [Fintype Y] [Fintype S] {M N : ℕ}
    [NeZero M] (Q : S → DiscreteChannel X Y) (stateKernel : StateKernel X S)
    (vlc : VLC X Y M N) :
    vlc.expectedStopTime Q stateKernel =
      ∑ ω : Fin M × (Fin N → X × S × Y),
        (vlcJointPMF Q stateKernel vlc ω).toReal * (vlc.stopTime (fun i ↦ (ω.2 i).2.2) : ℝ) := by
  rfl

/-- Since `1 ≤ T ≤ N` pointwise, `1 ≤ vlc.expectedStopTime Q stateKernel`. -/
lemma VLC.one_le_expectedStopTime {X Y S : Type*} [Fintype X] [Fintype Y] [Fintype S] {M N : ℕ}
    [NeZero M] (Q : S → DiscreteChannel X Y) (stateKernel : StateKernel X S)
    (vlc : VLC X Y M N) : 1 ≤ vlc.expectedStopTime Q stateKernel := by
  rw [VLC.expectedStopTime_def]
  have hts : (∑' ω : Fin M × (Fin N → X × S × Y), vlcJointPMF Q stateKernel vlc ω) =
      ∑ ω : Fin M × (Fin N → X × S × Y), vlcJointPMF Q stateKernel vlc ω :=
    tsum_fintype _
  have hsum : (∑ ω : Fin M × (Fin N → X × S × Y),
      (vlcJointPMF Q stateKernel vlc ω).toReal) = 1 := by
    rw [← ENNReal.toReal_sum fun ω _ ↦ (vlcJointPMF Q stateKernel vlc).apply_ne_top ω,
      ← hts, (vlcJointPMF Q stateKernel vlc).tsum_coe, ENNReal.toReal_one]
  have hle : (∑ ω : Fin M × (Fin N → X × S × Y), (vlcJointPMF Q stateKernel vlc ω).toReal) ≤
      ∑ ω : Fin M × (Fin N → X × S × Y),
        (vlcJointPMF Q stateKernel vlc ω).toReal * (vlc.stopTime (fun i ↦ (ω.2 i).2.2) : ℝ) := by
    refine Finset.sum_le_sum fun ω _ ↦ ?_
    have h1 : (1 : ℝ) ≤ (vlc.stopTime (fun i ↦ (ω.2 i).2.2) : ℝ) :=
      Nat.one_le_cast.mpr (vlc.stopTime_pos _)
    exact le_mul_of_one_le_right ENNReal.toReal_nonneg h1
  rwa [hsum] at hle

/-- Achievable rate `R ≥ 0` (`Def 2`, `def:capcity`, `main_arxiv.tex:122-128`), in natural
log units (`Real.log M / E[T]`). Uses `∀ ε > 0, ∃ᶠ n, ...` for $\limsup \ge R$ without
unbounded `Filter.limsup` artifacts. -/
def IsAchievableRate {X Y S : Type*} [Fintype X] [Fintype Y] [Fintype S]
    (Q : S → DiscreteChannel X Y) (stateKernel : StateKernel X S) (R : ℝ) : Prop :=
  0 ≤ R ∧ ∃ (M N : ℕ → ℕ) (_hM : ∀ n, NeZero (M n)) (m : ℕ)
    (vlc : ∀ n, VLC X Y (M n) (N n)),
    (∀ n, 1 < n → N n ≤ n ^ m) ∧
    Filter.Tendsto (fun n ↦ (vlc n).errorProb Q stateKernel) Filter.atTop (nhds 0) ∧
    ∀ ε > 0, ∃ᶠ n in Filter.atTop,
      R - ε ≤ Real.log (M n : ℝ) / (vlc n).expectedStopTime Q stateKernel

/-- Equivalence characterization of `IsAchievableRate`. -/
lemma isAchievableRate_iff {X Y S : Type*} [Fintype X] [Fintype Y] [Fintype S]
    (Q : S → DiscreteChannel X Y) (stateKernel : StateKernel X S) (R : ℝ) :
    IsAchievableRate Q stateKernel R ↔
      0 ≤ R ∧ ∃ (M N : ℕ → ℕ) (_hM : ∀ n, NeZero (M n)) (m : ℕ)
        (vlc : ∀ n, VLC X Y (M n) (N n)),
        (∀ n, 1 < n → N n ≤ n ^ m) ∧
        Filter.Tendsto (fun n ↦ (vlc n).errorProb Q stateKernel) Filter.atTop (nhds 0) ∧
        ∀ ε > 0, ∃ᶠ n in Filter.atTop,
          R - ε ≤ Real.log (M n : ℝ) / (vlc n).expectedStopTime Q stateKernel := Iff.rfl

/-- Feedback capacity $\mathcal{C}_F^{\mathrm{VLC}}$ as the supremum of the convex closure of
all achievable rates (`Def 2`, `main_arxiv.tex:127`). -/
def feedbackCapacity {X Y S : Type*} [Fintype X] [Fintype Y] [Fintype S]
    (Q : S → DiscreteChannel X Y) (stateKernel : StateKernel X S) : ℝ :=
  sSup (closure (convexHull ℝ {R : ℝ | IsAchievableRate Q stateKernel R}))

/-- Definitional unfolding of `feedbackCapacity`. -/
lemma feedbackCapacity_def {X Y S : Type*} [Fintype X] [Fintype Y] [Fintype S]
    (Q : S → DiscreteChannel X Y) (stateKernel : StateKernel X S) :
    feedbackCapacity Q stateKernel =
      sSup (closure (convexHull ℝ {R : ℝ | IsAchievableRate Q stateKernel R})) := by rfl

/-- Achievable error exponent `E_val` at rate `R > 0` (`Def 3`, `def:ErrExponent`,
`main_arxiv.tex:131-137`), in natural log units. -/
def IsAchievableErrorExponent {X Y S : Type*} [Fintype X] [Fintype Y] [Fintype S]
    (Q : S → DiscreteChannel X Y) (stateKernel : StateKernel X S) (R E_val : ℝ) : Prop :=
  0 < R ∧ ∃ (M N : ℕ → ℕ) (_hM : ∀ n, NeZero (M n)) (m : ℕ)
    (vlc : ∀ n, VLC X Y (M n) (N n)),
    (∀ n, 1 < n → N n ≤ n ^ m) ∧
    (∀ K : ℕ, ∃ᶠ n in Filter.atTop, K ≤ M n) ∧
    (∀ ε > 0, ∃ᶠ n in Filter.atTop,
      R - ε ≤ Real.log (M n : ℝ) / (vlc n).expectedStopTime Q stateKernel) ∧
    ∀ ε > 0, ∀ᶠ n in Filter.atTop,
      (vlc n).errorProb Q stateKernel = 0 ∨
        E_val - ε ≤
          -Real.log ((vlc n).errorProb Q stateKernel) / (vlc n).expectedStopTime Q stateKernel

/-- Equivalence characterization of `IsAchievableErrorExponent`. -/
lemma isAchievableErrorExponent_iff {X Y S : Type*} [Fintype X] [Fintype Y] [Fintype S]
    (Q : S → DiscreteChannel X Y) (stateKernel : StateKernel X S) (R E_val : ℝ) :
    IsAchievableErrorExponent Q stateKernel R E_val ↔
      0 < R ∧ ∃ (M N : ℕ → ℕ) (_hM : ∀ n, NeZero (M n)) (m : ℕ)
        (vlc : ∀ n, VLC X Y (M n) (N n)),
        (∀ n, 1 < n → N n ≤ n ^ m) ∧
        (∀ K : ℕ, ∃ᶠ n in Filter.atTop, K ≤ M n) ∧
        (∀ ε > 0, ∃ᶠ n in Filter.atTop,
          R - ε ≤ Real.log (M n : ℝ) / (vlc n).expectedStopTime Q stateKernel) ∧
        ∀ ε > 0, ∀ᶠ n in Filter.atTop,
          (vlc n).errorProb Q stateKernel = 0 ∨
            E_val - ε ≤
              -Real.log ((vlc n).errorProb Q stateKernel) /
                (vlc n).expectedStopTime Q stateKernel := Iff.rfl

end VLCCodes

end Papers.arxiv_2202_09933

end
