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

public import Papers.arxiv_2202_09933.StoppedEntropyLemmas

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Induced Input Strategy, Massey Directed MI, and Fano Converse (`arXiv:2202.09933v1`)

Sound capacity-converse machinery for `arXiv:2202.09933` (`arXiv:2202.09933v1`,
`Proof_thm_capacity.tex:11-41`), re-exporting `StoppedEntropyLemmas` and establishing:

- `vlcInducedInputStrategy`: causal randomized input strategy in $\mathcal{P}^N$ realizing the
  $(X^N, S^N, Y^N)$ marginal of `vlcJointPMF` (`feasibleJointPMF_vlcInducedInputStrategy`,
  `isFeasibleJointPMF_map_snd_vlcJointPMF`).
- `condEntropyRVReal_Y_given_W_eq_XPrefix`: conditional Markov equivalence
  $H(Y_k \mid W, Y^k) = H(Y_k \mid X^{k+1}, Y^k)$.
- `log_card_eq_massey_add_expected_condMsgEntropy` and `log_card_le_massey_add_fano`: Massey's
  conservation identity $\log M = I(X^N \to Y^N) + \mathbb{E}[H_N]$ and the Fano converse bound
  $\log M \le I(X^N \to Y^N) + h_b(P_e) + P_e \log M$.

## Formalization notes

See `Papers/arxiv_2202_09933/README.md` (`## Formalization Notes` and `## Refuted Key Results`)
for the refuted claims of `arXiv:2202.09933v1`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Filter MeasureTheory ProbabilityTheory InformationTheory Set

namespace Papers.arxiv_2202_09933

/-! ### Induced causal input strategy and Massey MI (`Proof_thm_capacity.tex`) -/

section InducedStrategyAndMassey

/-- Causal randomized input strategy $P_{t,X}(x_t \mid x^{t-1}, y^{t-1})$ induced by a
variable-length code `vlc` (`Proof_thm_capacity.tex:38`). -/
def vlcInducedInputStrategy {X Y S : Type*} [Fintype X] [Nonempty X] {M N : ℕ} [NeZero M]
    (Q : S → DiscreteChannel X Y) (stateKernel : StateKernel X S)
    (vlc : VLC X Y M N) : InputStrategy X Y :=
  fun t xPrev yPrev ↦ if ht : t < N then
    condPMF (vlcJointPMF Q stateKernel vlc) (fun ω ↦ (ω.2 ⟨t, ht⟩).1)
      (fun ω ↦ (takePrefix t ht.le (fun i ↦ (ω.2 i).1), takePrefix t ht.le (fun i ↦ (ω.2 i).2.2)))
      (xPrev, yPrev)
  else PMF.uniformFintype X

/-- Definitional unfolding of `vlcInducedInputStrategy`. -/
lemma vlcInducedInputStrategy_def {X Y S : Type*} [Fintype X] [Nonempty X] {M N : ℕ} [NeZero M]
    (Q : S → DiscreteChannel X Y) (stateKernel : StateKernel X S) (vlc : VLC X Y M N)
    (t : ℕ) (xPrev : Fin t → X) (yPrev : Fin t → Y) :
    vlcInducedInputStrategy Q stateKernel vlc t xPrev yPrev =
      if ht : t < N then
        condPMF (vlcJointPMF Q stateKernel vlc) (fun ω ↦ (ω.2 ⟨t, ht⟩).1)
          (fun ω ↦
            (takePrefix t ht.le (fun i ↦ (ω.2 i).1), takePrefix t ht.le (fun i ↦ (ω.2 i).2.2)))
          (xPrev, yPrev)
      else PMF.uniformFintype X := by rfl

/-- Evaluation of `vlcInducedInputStrategy` for `t < N`. -/
@[simp]
lemma vlcInducedInputStrategy_apply_lt {X Y S : Type*} [Fintype X] [Nonempty X] {M N : ℕ}
    [NeZero M] (Q : S → DiscreteChannel X Y) (stateKernel : StateKernel X S)
    (vlc : VLC X Y M N) {t : ℕ} (ht : t < N) (xPrev : Fin t → X) (yPrev : Fin t → Y) :
    vlcInducedInputStrategy Q stateKernel vlc t xPrev yPrev =
      condPMF (vlcJointPMF Q stateKernel vlc) (fun ω ↦ (ω.2 ⟨t, ht⟩).1)
        (fun ω ↦
          (takePrefix t ht.le (fun i ↦ (ω.2 i).1), takePrefix t ht.le (fun i ↦ (ω.2 i).2.2)))
        (xPrev, yPrev) := by rw [vlcInducedInputStrategy_def]; simp [ht]

private def vlcEncInd {X Y : Type*} {M N : ℕ} (vlc : VLC X Y M N)
    (w : Fin M) (k : ℕ) (hk : k ≤ N) (xSeq : Fin k → X) (ySeq : Fin k → Y) : ℝ≥0∞ :=
  let _ := Classical.propDecidable
  ∏ t : Fin k,
    if xSeq t =
        vlc.encoder ⟨t.1, t.2.trans_le hk⟩ w (fun i : Fin t.1 ↦ ySeq ⟨i.1, i.2.trans t.2⟩)
    then 1 else 0

private lemma vlcEncInd_snoc {X Y : Type*} {M N : ℕ} (vlc : VLC X Y M N)
    (w : Fin M) (k : ℕ) (hk : k + 1 ≤ N) (xPrev : Fin k → X) (yPrev : Fin k → Y)
    (x : X) (y : Y) :
    vlcEncInd vlc w (k + 1) hk (Fin.snoc xPrev x) (Fin.snoc yPrev y) =
      vlcEncInd vlc w k (Nat.le_of_succ_le hk) xPrev yPrev *
        (let _ := Classical.propDecidable; if x = vlc.encoder ⟨k, hk⟩ w yPrev then 1 else 0) := by
  classical
  dsimp only [vlcEncInd]
  rw [Fin.prod_univ_castSucc]
  have hsnoc : ∀ {m : ℕ} (hm : m < k + 1) (hm' : m < k),
      (Fin.snoc yPrev y : Fin (k + 1) → Y) ⟨m, hm⟩ = yPrev ⟨m, hm'⟩ :=
    fun {_} _ hm' ↦ by simp [Fin.snoc, hm']
  congr 1
  · refine Finset.prod_congr rfl fun t _ ↦ ?_
    simp only [Fin.snoc_castSucc, Fin.val_castSucc, hsnoc _ (Nat.lt_trans (Fin.isLt _) t.isLt)]
  · simp only [Fin.snoc_last, Fin.val_last, hsnoc _ (Fin.isLt _)]

/-- Path weight of states and channel transitions for a length-`k` trajectory `z`. -/
def channelPathWeight {X Y S : Type*} (Q : S → DiscreteChannel X Y)
    (stateKernel : StateKernel X S) (k : ℕ) (z : Fin k → X × S × Y) : ℝ≥0∞ :=
  ∏ t : Fin k,
    stateKernel t.1 (fun i : Fin t.1 ↦ (z ⟨i.1, i.2.trans t.2⟩).2.1)
      (fun i : Fin t.1 ↦ (z ⟨i.1, i.2.trans t.2⟩).1) (z t).2.1 *
      Q (z t).2.1 (z t).1 (z t).2.2

/-- Definitional unfolding of `channelPathWeight`. -/
lemma channelPathWeight_def {X Y S : Type*} (Q : S → DiscreteChannel X Y)
    (stateKernel : StateKernel X S) (k : ℕ) (z : Fin k → X × S × Y) :
    channelPathWeight Q stateKernel k z =
      ∏ t : Fin k,
        stateKernel t.1 (fun i : Fin t.1 ↦ (z ⟨i.1, i.2.trans t.2⟩).2.1)
          (fun i : Fin t.1 ↦ (z ⟨i.1, i.2.trans t.2⟩).1) (z t).2.1 *
          Q (z t).2.1 (z t).1 (z t).2.2 := by rfl

/-- Step-wise factorization of `channelPathWeight` at `Fin.snoc z (x, s, y)`. -/
lemma channelPathWeight_snoc {X Y S : Type*} (Q : S → DiscreteChannel X Y)
    (stateKernel : StateKernel X S) (k : ℕ) (z : Fin k → X × S × Y)
    (x : X) (s : S) (y : Y) :
    channelPathWeight Q stateKernel (k + 1)
        (Fin.snoc (α := fun _ ↦ X × S × Y) z (x, s, y)) =
      channelPathWeight Q stateKernel k z *
        stateKernel k (fun i ↦ (z i).2.1) (fun i ↦ (z i).1) s * Q s x y := by
  rw [channelPathWeight_def, channelPathWeight_def, Fin.prod_univ_castSucc, mul_assoc]
  have hsnoc : ∀ {m : ℕ} (hm : m < k + 1) (hm' : m < k),
      (Fin.snoc (α := fun _ ↦ X × S × Y) z (x, s, y)) ⟨m, hm⟩ = z ⟨m, hm'⟩ :=
    fun {_} _ hm' ↦ by simp [Fin.snoc, hm']
  congr 1
  · refine Finset.prod_congr rfl fun t _ ↦ ?_
    simp only [Fin.snoc_castSucc, Fin.val_castSucc, hsnoc _ (Nat.lt_trans (Fin.isLt _) t.isLt)]
  · simp only [Fin.snoc_last, Fin.val_last, hsnoc _ (Fin.isLt _)]

/-- Upper bound `channelPathWeight Q stateKernel k z ≤ 1`. -/
lemma channelPathWeight_le_one {X Y S : Type*} (Q : S → DiscreteChannel X Y)
    (stateKernel : StateKernel X S) (k : ℕ) (z : Fin k → X × S × Y) :
    channelPathWeight Q stateKernel k z ≤ 1 := by
  rw [channelPathWeight_def]
  exact Finset.prod_le_one fun t _ ↦ mul_le_one' (PMF.coe_le_one _ _) (PMF.coe_le_one _ _)

private lemma snoc_proj_fst {X S Y : Type*} {k : ℕ} (z : Fin k → X × S × Y) (x : X) (s : S)
    (y : Y) : (fun i : Fin (k + 1) ↦ (Fin.snoc (α := fun _ ↦ X × S × Y) z (x, s, y) i).1) =
      Fin.snoc (fun i ↦ (z i).1) x :=
  funext fun i ↦ Fin.lastCases (by simp) (fun j ↦ by simp) i

private lemma snoc_proj_snd2 {X S Y : Type*} {k : ℕ} (z : Fin k → X × S × Y) (x : X) (s : S)
    (y : Y) : (fun i : Fin (k + 1) ↦ (Fin.snoc (α := fun _ ↦ X × S × Y) z (x, s, y) i).2.2) =
      Fin.snoc (fun i ↦ (z i).2.2) y :=
  funext fun i ↦ Fin.lastCases (by simp) (fun j ↦ by simp) i

private lemma vlcConditionalPathPMF_eq_encInd_mul_weight {X Y S : Type*}
    {M N : ℕ} (Q : S → DiscreteChannel X Y) (stateKernel : StateKernel X S)
    (vlc : VLC X Y M N) (w : Fin M) :
    ∀ (k : ℕ) (hk : k ≤ N) (z : Fin k → X × S × Y),
      vlcConditionalPathPMF Q stateKernel vlc w k hk z =
        vlcEncInd vlc w k hk (fun i ↦ (z i).1) (fun i ↦ (z i).2.2) *
          channelPathWeight Q stateKernel k z
  | 0, hk, z => by
    rw [Subsingleton.elim z Fin.elim0, vlcConditionalPathPMF_zero, PMF.pure_apply_self,
      channelPathWeight_def]; simp [vlcEncInd]
  | k + 1, hk, z => by
    classical
    have hz : z = Fin.snoc (α := fun _ ↦ X × S × Y) (Fin.init z)
        ((z (Fin.last k)).1, (z (Fin.last k)).2.1, (z (Fin.last k)).2.2) := by simp
    conv_lhs => rw [hz]
    conv_rhs => rw [hz]
    rw [vlcConditionalPathPMF_snoc,
      vlcConditionalPathPMF_eq_encInd_mul_weight Q stateKernel vlc w k (Nat.le_of_succ_le hk),
      snoc_proj_fst, snoc_proj_snd2, vlcEncInd_snoc, channelPathWeight_snoc]
    by_cases hc : (z (Fin.last k)).1 = vlc.encoder ⟨k, hk⟩ w (fun i ↦ ((Fin.init z) i).2.2)
    · simp only [hc, ↓reduceIte, mul_one]; ring
    · simp [hc]

private lemma vlcConditionalPathPMF_map_takePrefix {X Y S : Type*} {M N : ℕ}
    (Q : S → DiscreteChannel X Y) (stateKernel : StateKernel X S)
    (vlc : VLC X Y M N) (w : Fin M) :
    ∀ (d k : ℕ) (hdk : k + d = N),
      (vlcConditionalPathPMF Q stateKernel vlc w N le_rfl).map (takePrefix k (by omega)) =
        vlcConditionalPathPMF Q stateKernel vlc w k (by omega)
  | 0, k, hdk => by
    have hk : k = N := by omega
    subst hk
    rw [show (takePrefix k le_rfl : (Fin k → X × S × Y) → Fin k → X × S × Y) = id from
      funext takePrefix_self, PMF.map_id]
  | d + 1, k, hdk => by
    have hcomp : (takePrefix k (by omega) : (Fin N → X × S × Y) → Fin k → X × S × Y) =
        Fin.init ∘ takePrefix (k + 1) (by omega) := by
      funext z i; simp [takePrefix_apply, Fin.init_def]
    rw [hcomp, ← PMF.map_comp,
      vlcConditionalPathPMF_map_takePrefix Q stateKernel vlc w d (k + 1) (by omega),
      vlcConditionalPathPMF_map_init]

private lemma vlcJointPMF_map_fst_takePrefix_apply {X Y S : Type*} {M N : ℕ} [NeZero M]
    (Q : S → DiscreteChannel X Y) (stateKernel : StateKernel X S) (vlc : VLC X Y M N)
    {k : ℕ} (hk : k ≤ N) (w : Fin M) (z : Fin k → X × S × Y) :
    ((vlcJointPMF Q stateKernel vlc).map (fun ω ↦ (ω.1, takePrefix k hk ω.2))) (w, z) =
      (M : ℝ≥0∞)⁻¹ * vlcConditionalPathPMF Q stateKernel vlc w k hk z := by
  classical
  rw [vlcJointPMF_def, PMF.map_bind, PMF.bind_apply, tsum_eq_single w]
  · rw [PMF.uniformFintype_apply, Fintype.card_fin, PMF.map_comp,
      show (fun ω : Fin M × (Fin N → X × S × Y) ↦ (ω.1, takePrefix k hk ω.2)) ∘ Prod.mk w =
        Prod.mk w ∘ takePrefix k hk from rfl, ← PMF.map_comp,
      vlcConditionalPathPMF_map_takePrefix Q stateKernel vlc w (N - k) k (by omega),
      PMF.map_apply, tsum_eq_single z]
    · simp
    · intro z' hz'; simp [hz'.symm]
  · intro w' hw'; rw [PMF.map_comp, PMF.map_apply, tsum_eq_zero_iff.mpr, mul_zero]
    intro z'; simp [Ne.symm hw']

/-- Deterministic `(k + 1)`-letter encoder sequence generated by message `w` on output prefix
`yPrev : Fin k → Y`. -/
def vlcPrefixEnc {X Y : Type*} {M N : ℕ} (vlc : VLC X Y M N) (w : Fin M)
    (k : ℕ) (hk : k < N) (yPrev : Fin k → Y) : Fin (k + 1) → X :=
  fun t ↦ vlc.encoder ⟨t.1, t.2.trans_le hk⟩ w
    (fun i : Fin t.1 ↦ yPrev ⟨i.1, i.2.trans_le (Nat.lt_succ_iff.mp t.2)⟩)

/-- Definitional unfolding of `vlcPrefixEnc`. -/
lemma vlcPrefixEnc_def {X Y : Type*} {M N : ℕ} (vlc : VLC X Y M N) (w : Fin M)
    (k : ℕ) (hk : k < N) (yPrev : Fin k → Y) :
    vlcPrefixEnc vlc w k hk yPrev = fun t ↦ vlc.encoder ⟨t.1, t.2.trans_le hk⟩ w
      (fun i : Fin t.1 ↦ yPrev ⟨i.1, i.2.trans_le (Nat.lt_succ_iff.mp t.2)⟩) := by rfl

private lemma vlcEncInd_eq_one_iff_prefixEnc {X Y : Type*} {M N : ℕ}
    (vlc : VLC X Y M N) (w : Fin M) (k : ℕ) (hk : k < N)
    (xSeq : Fin (k + 1) → X) (yPrev : Fin k → Y) (y : Y) :
    vlcEncInd vlc w (k + 1) hk xSeq (Fin.snoc yPrev y) =
      let _ := Classical.propDecidable; if xSeq = vlcPrefixEnc vlc w k hk yPrev then 1 else 0 := by
  classical
  dsimp only [vlcEncInd]
  have hterm : ∀ t : Fin (k + 1),
      (if xSeq t = vlc.encoder ⟨t.1, t.2.trans_le hk⟩ w
          (fun i : Fin t.1 ↦ (Fin.snoc yPrev y : Fin (k + 1) → Y) ⟨i.1, i.2.trans t.2⟩)
        then (1 : ℝ≥0∞) else 0) =
      if xSeq t = vlcPrefixEnc vlc w k hk yPrev t then 1 else 0 := fun t ↦ by
    rw [vlcPrefixEnc_def]; dsimp only
    refine congrArg (fun f ↦ if xSeq t = vlc.encoder ⟨t.1, t.2.trans_le hk⟩ w f then 1 else 0) ?_
    exact funext fun i ↦ by simp [Fin.snoc, i.2.trans_le (Nat.lt_succ_iff.mp t.2)]
  simp_rw [hterm]
  by_cases hx : xSeq = vlcPrefixEnc vlc w k hk yPrev
  · simp [hx]
  · simp only [hx, ↓reduceIte]
    obtain ⟨t₀, ht₀⟩ : ∃ t : Fin (k + 1), xSeq t ≠ vlcPrefixEnc vlc w k hk yPrev t :=
      by_contra fun h ↦ hx (funext fun t ↦ of_not_not fun ht ↦ h ⟨t, ht⟩)
    exact Finset.prod_eq_zero (Finset.mem_univ t₀) (by simp [ht₀])

/-- State-marginalized channel transition weight for `(xPrev, yPrev, x, y)`. -/
def effChannelAtom {X Y S : Type*} [Fintype S] (Q : S → DiscreteChannel X Y)
    (stateKernel : StateKernel X S) (k : ℕ) (xPrev : Fin k → X) (yPrev : Fin k → Y)
    (x : X) (y : Y) : ℝ≥0∞ :=
  ∑ sPrev : Fin k → S, ∑ s : S,
    channelPathWeight Q stateKernel k (fun i ↦ (xPrev i, sPrev i, yPrev i)) *
      stateKernel k sPrev xPrev s * Q s x y

/-- Definitional unfolding of `effChannelAtom`. -/
lemma effChannelAtom_def {X Y S : Type*} [Fintype S] (Q : S → DiscreteChannel X Y)
    (stateKernel : StateKernel X S) (k : ℕ) (xPrev : Fin k → X) (yPrev : Fin k → Y)
    (x : X) (y : Y) :
    effChannelAtom Q stateKernel k xPrev yPrev x y =
      ∑ sPrev : Fin k → S, ∑ s : S,
        channelPathWeight Q stateKernel k (fun i ↦ (xPrev i, sPrev i, yPrev i)) *
          stateKernel k sPrev xPrev s * Q s x y := by rfl

/-- Summing `effChannelAtom` over `y : Y` eliminates the step-`k` state and channel factors. -/
lemma sum_effChannelAtom {X Y S : Type*} [Fintype Y] [Fintype S]
    (Q : S → DiscreteChannel X Y) (stateKernel : StateKernel X S) (k : ℕ)
    (xPrev : Fin k → X) (yPrev : Fin k → Y) (x : X) :
    (∑ y : Y, effChannelAtom Q stateKernel k xPrev yPrev x y) =
      ∑ sPrev : Fin k → S,
        channelPathWeight Q stateKernel k (fun i ↦ (xPrev i, sPrev i, yPrev i)) := by
  simp_rw [effChannelAtom_def]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun sPrev _ ↦ ?_; rw [Finset.sum_comm]
  have hQ : ∀ s : S, (∑ y : Y, Q s x y) = 1 := fun s ↦ (tsum_fintype _).symm.trans (Q s x).tsum_coe
  have hS : (∑ s : S, stateKernel k sPrev xPrev s) = 1 :=
    (tsum_fintype _).symm.trans (stateKernel k sPrev xPrev).tsum_coe
  simp_rw [← Finset.mul_sum, hQ, mul_one]; rw [← Finset.mul_sum, hS, mul_one]

private def pathTupleSuccEquiv (X Y S : Type*) (k : ℕ) :
    (Fin (k + 1) → X × S × Y) ≃
      (Fin (k + 1) → X) × (Fin k → Y) × Y × (Fin k → S) × S where
  toFun z := (fun i ↦ (z i).1, fun i ↦ (z i.castSucc).2.2, (z (Fin.last k)).2.2,
     fun i ↦ (z i.castSucc).2.1, (z (Fin.last k)).2.1)
  invFun p := Fin.snoc (α := fun _ ↦ X × S × Y)
      (fun i : Fin k ↦ (p.1 i.castSucc, p.2.2.2.1 i, p.2.1 i))
      (p.1 (Fin.last k), p.2.2.2.2, p.2.2.1)
  left_inv z := funext fun i ↦ Fin.lastCases (by simp) (fun j ↦ by simp) i
  right_inv p := by rcases p with ⟨xSeq, yPrev, y, sPrev, s⟩; ext i <;>
    [refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp; simp; simp; simp; simp]

private lemma sum_vlcConditionalPath_fixed_xy {X Y S : Type*} [Fintype S]
    {M N : ℕ} (Q : S → DiscreteChannel X Y) (stateKernel : StateKernel X S) (vlc : VLC X Y M N)
    (w : Fin M) {k : ℕ} (hk : k < N)
    (xSeq : Fin (k + 1) → X) (yPrev : Fin k → Y) (y : Y) :
    (∑ sPrev : Fin k → S, ∑ s : S,
      vlcConditionalPathPMF Q stateKernel vlc w (k + 1) hk
        ((pathTupleSuccEquiv X Y S k).symm (xSeq, yPrev, y, sPrev, s))) =
      (let _ := Classical.propDecidable
      if xSeq = vlcPrefixEnc vlc w k hk yPrev then 1 else 0) *
        effChannelAtom Q stateKernel k (Fin.init xSeq) yPrev (xSeq (Fin.last k)) y := by
  classical
  rw [effChannelAtom_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun sPrev _ ↦ ?_; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hsymm : (pathTupleSuccEquiv X Y S k).symm (xSeq, yPrev, y, sPrev, s) =
      Fin.snoc (α := fun _ ↦ X × S × Y)
        (fun i : Fin k ↦ (xSeq i.castSucc, sPrev i, yPrev i)) (xSeq (Fin.last k), s, y) := rfl
  rw [hsymm, vlcConditionalPathPMF_eq_encInd_mul_weight, snoc_proj_fst, snoc_proj_snd2,
    show Fin.snoc (fun i : Fin k ↦ xSeq i.castSucc) (xSeq (Fin.last k)) = xSeq from
      funext (Fin.lastCases (by simp) (fun j ↦ by simp)),
    vlcEncInd_eq_one_iff_prefixEnc, channelPathWeight_snoc]; rfl

private lemma vlcJointPMF_map_condProj {X Y S : Type*} [Fintype X] [Fintype Y] [Fintype S]
    {M N : ℕ} [NeZero M] (Q : S → DiscreteChannel X Y) (stateKernel : StateKernel X S)
    (vlc : VLC X Y M N) {k : ℕ} (hk : k < N)
    {α : Type*} (g : Fin M → (Fin (k + 1) → X) → (Fin k → Y) → Y → α) (a : α) :
    ((vlcJointPMF Q stateKernel vlc).map fun ω ↦
      g ω.1 (takePrefix (k + 1) hk (fun i ↦ (ω.2 i).1))
        (takePrefix k hk.le (fun i ↦ (ω.2 i).2.2)) (ω.2 ⟨k, hk⟩).2.2) a =
      ∑ w : Fin M, ∑ xSeq : Fin (k + 1) → X, ∑ yPrev : Fin k → Y, ∑ y : Y,
        (let _ := Classical.propDecidable
        if a = g w xSeq yPrev y then
          (M : ℝ≥0∞)⁻¹ * (if xSeq = vlcPrefixEnc vlc w k hk yPrev then 1 else 0) *
            effChannelAtom Q stateKernel k (Fin.init xSeq) yPrev (xSeq (Fin.last k)) y
        else 0) := by
  classical
  let g0 : Fin M × (Fin (k + 1) → X × S × Y) → α := fun p ↦
    g p.1 (fun i ↦ (p.2 i).1) (fun i ↦ (p.2 i.castSucc).2.2) (p.2 (Fin.last k)).2.2
  have hcomp :
      (fun ω : Fin M × (Fin N → X × S × Y) ↦
        g ω.1 (takePrefix (k + 1) hk (fun i ↦ (ω.2 i).1))
          (takePrefix k hk.le (fun i ↦ (ω.2 i).2.2)) (ω.2 ⟨k, hk⟩).2.2) =
        g0 ∘ (fun ω ↦ (ω.1, takePrefix (k + 1) hk ω.2)) := by
    funext ω; dsimp only [g0, Function.comp_apply]
    congr 1 <;> [funext i; funext i; skip] <;> simp [takePrefix_apply]
  rw [hcomp, ← PMF.map_comp, PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [Fintype.sum_equiv (pathTupleSuccEquiv X Y S k) _
    (fun q ↦ if a = g w q.1 q.2.1 q.2.2.1 then
      (M : ℝ≥0∞)⁻¹ * vlcConditionalPathPMF Q stateKernel vlc w (k + 1) hk
        ((pathTupleSuccEquiv X Y S k).symm q) else 0)
    (fun z ↦ by
      rw [show g0 (w, z) = g w ((pathTupleSuccEquiv X Y S k z).1)
          ((pathTupleSuccEquiv X Y S k z).2.1) ((pathTupleSuccEquiv X Y S k z).2.2.1) from rfl,
        (pathTupleSuccEquiv X Y S k).symm_apply_apply z,
        vlcJointPMF_map_fst_takePrefix_apply Q stateKernel vlc hk w z])]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun xSeq _ ↦ Finset.sum_congr rfl fun yPrev _ ↦
    Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases ha : a = g w xSeq yPrev y
  · simp only [ha, ↓reduceIte, ← Finset.mul_sum,
      sum_vlcConditionalPath_fixed_xy Q stateKernel vlc w hk xSeq yPrev y, mul_assoc]
  · simp [ha]

/-- Joint probability of `(Y_k, W, Y^k)` under `vlcJointPMF` expressed via `effChannelAtom`. -/
lemma vlcJointPMF_map_Y_W_YPrev_apply {X Y S : Type*} [Finite X] [Finite Y] [Fintype S]
    {M N : ℕ} [NeZero M] (Q : S → DiscreteChannel X Y) (stateKernel : StateKernel X S)
    (vlc : VLC X Y M N) {k : ℕ} (hk : k < N)
    (w₀ : Fin M) (yPrev₀ : Fin k → Y) (y : Y) :
    ((vlcJointPMF Q stateKernel vlc).map fun ω ↦
      ((ω.2 ⟨k, hk⟩).2.2, (ω.1, takePrefix k hk.le (fun i ↦ (ω.2 i).2.2))))
      (y, (w₀, yPrev₀)) =
      (M : ℝ≥0∞)⁻¹ * effChannelAtom Q stateKernel k
        (Fin.init (vlcPrefixEnc vlc w₀ k hk yPrev₀)) yPrev₀
        (vlcPrefixEnc vlc w₀ k hk yPrev₀ (Fin.last k)) y := by
  classical
  let _ : Fintype X := Fintype.ofFinite X; let _ : Fintype Y := Fintype.ofFinite Y
  let g₁ : Fin M → (Fin (k + 1) → X) → (Fin k → Y) → Y → Y × Fin M × (Fin k → Y) :=
    fun w _ yP y' ↦ (y', (w, yP))
  rw [show (fun ω : Fin M × (Fin N → X × S × Y) ↦
        ((ω.2 ⟨k, hk⟩).2.2, (ω.1, takePrefix k hk.le (fun i ↦ (ω.2 i).2.2)))) =
      fun ω ↦ g₁ ω.1 (takePrefix (k + 1) hk (fun i ↦ (ω.2 i).1))
        (takePrefix k hk.le (fun i ↦ (ω.2 i).2.2)) (ω.2 ⟨k, hk⟩).2.2 from rfl,
    vlcJointPMF_map_condProj Q stateKernel vlc hk g₁,
    Finset.sum_eq_single_of_mem w₀ (Finset.mem_univ _)]
  · simp_rw [g₁, Prod.mk.injEq]
    rw [Finset.sum_eq_single_of_mem (vlcPrefixEnc vlc w₀ k hk yPrev₀) (Finset.mem_univ _),
      Finset.sum_eq_single_of_mem yPrev₀ (Finset.mem_univ _),
      Finset.sum_eq_single_of_mem y (Finset.mem_univ _)]
    · simp
    · intro y' _ hy'; simp [Ne.symm hy']
    · intro yP _ hyP; exact Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hyP]
    · intro xS _ hxS; exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
        split_ifs with h1 h2 <;> [exact absurd (h1.2.2 ▸ h2) hxS; simp; rfl]
  · intro w _ hw; exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
      Finset.sum_eq_zero fun _ _ ↦ by simp [g₁, Ne.symm hw]

private lemma vlcJointPMF_map_X_XY_apply {X Y S : Type*} [Finite X] [Finite Y] [Fintype S]
    {M N : ℕ} [NeZero M] (Q : S → DiscreteChannel X Y) (stateKernel : StateKernel X S)
    (vlc : VLC X Y M N) {k : ℕ} (hk : k < N)
    (x : X) (xPrev : Fin k → X) (yPrev : Fin k → Y) :
    ((vlcJointPMF Q stateKernel vlc).map fun ω ↦
      ((ω.2 ⟨k, hk⟩).1, takePrefix k hk.le (fun i ↦ (ω.2 i).1),
        takePrefix k hk.le (fun i ↦ (ω.2 i).2.2))) (x, xPrev, yPrev) =
      (∑ w : Fin M, (M : ℝ≥0∞)⁻¹ *
        (vlcEncInd vlc w k hk.le xPrev yPrev *
          let _ := Classical.propDecidable; if x = vlc.encoder ⟨k, hk⟩ w yPrev then 1 else 0)) *
        ∑ sPrev : Fin k → S,
          channelPathWeight Q stateKernel k (fun i ↦ (xPrev i, sPrev i, yPrev i)) := by
  classical
  let _ : Fintype X := Fintype.ofFinite X; let _ : Fintype Y := Fintype.ofFinite Y
  obtain ⟨ω₀, _⟩ := (vlcJointPMF Q stateKernel vlc).support_nonempty
  let y₀ : Y := (ω₀.2 ⟨k, hk⟩).2.2
  let g : Fin M → (Fin (k + 1) → X) → (Fin k → Y) → Y → X × (Fin k → X) × (Fin k → Y) :=
    fun _ xSeq yP _ ↦ (xSeq (Fin.last k), Fin.init xSeq, yP)
  have hfeq :
      (fun ω : Fin M × (Fin N → X × S × Y) ↦
        ((ω.2 ⟨k, hk⟩).1, takePrefix k hk.le (fun i ↦ (ω.2 i).1),
          takePrefix k hk.le (fun i ↦ (ω.2 i).2.2))) =
      fun ω ↦ g ω.1 (takePrefix (k + 1) hk (fun i ↦ (ω.2 i).1))
        (takePrefix k hk.le (fun i ↦ (ω.2 i).2.2)) (ω.2 ⟨k, hk⟩).2.2 := by
    funext ω; refine Prod.ext (by simp [g, takePrefix_apply]) (Prod.ext ?_ rfl)
    funext i; simp [g, takePrefix_apply, Fin.init_def]
  rw [hfeq, vlcJointPMF_map_condProj Q stateKernel vlc hk g, Finset.sum_mul]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  simp_rw [g, Prod.mk.injEq]
  rw [Finset.sum_eq_single_of_mem (Fin.snoc xPrev x) (Finset.mem_univ _)]
  · simp only [Fin.snoc_last, Fin.init_snoc, true_and]
    rw [Finset.sum_eq_single_of_mem yPrev (Finset.mem_univ _)]
    · simp only [↓reduceIte, ← Finset.mul_sum, sum_effChannelAtom]
      rw [← vlcEncInd_eq_one_iff_prefixEnc vlc w k hk (Fin.snoc xPrev x) yPrev y₀,
        ← vlcEncInd_snoc vlc w k hk xPrev yPrev x y₀]
    · intro yP _ hyP; exact Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hyP]
  · intro xSeq _ hxSeq; exact Finset.sum_eq_zero fun yP _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
      by_cases hc : x = xSeq (Fin.last k) ∧ xPrev = Fin.init xSeq ∧ yPrev = yP
      · exact absurd (funext (Fin.lastCases (by simp [hc.1])
          (fun j ↦ by simp [hc.2.1, Fin.init_def]))) hxSeq
      · simp [hc]

/-- For every horizon `k ≤ N`, `feasibleJointPMF` under `vlcInducedInputStrategy` coincides with
the `k`-step prefix marginal of `vlcJointPMF`. -/
theorem feasibleJointPMF_vlcInducedInputStrategy {X Y S : Type*}
    [Fintype X] [Finite Y] [Finite S] [Nonempty X] {M N : ℕ} [NeZero M]
    (Q : S → DiscreteChannel X Y) (stateKernel : StateKernel X S) (vlc : VLC X Y M N) :
    ∀ (k : ℕ) (hk : k ≤ N),
      feasibleJointPMF Q stateKernel (vlcInducedInputStrategy Q stateKernel vlc) k =
        (vlcJointPMF Q stateKernel vlc).map (fun ω ↦ takePrefix k hk ω.2)
  | 0, hk => by
    classical
    ext z
    rw [Subsingleton.elim z Fin.elim0, feasibleJointPMF_zero, PMF.pure_apply_self, PMF.map_apply]
    exact ((tsum_congr fun ω ↦ by
      simp [Subsingleton.elim (Fin.elim0 : Fin 0 → X × S × Y) (takePrefix 0 hk ω.2)]).trans
      (vlcJointPMF Q stateKernel vlc).tsum_coe).symm
  | k + 1, hk => by
    classical
    let _ : Fintype Y := Fintype.ofFinite Y; let _ : Fintype S := Fintype.ofFinite S
    ext z₁
    have hz₁ : z₁ = Fin.snoc (α := fun _ ↦ X × S × Y) (Fin.init z₁)
        ((z₁ (Fin.last k)).1, (z₁ (Fin.last k)).2.1, (z₁ (Fin.last k)).2.2) := by simp
    conv_lhs => rw [hz₁]
    conv_rhs => rw [hz₁]
    let z := Fin.init z₁
    let x := (z₁ (Fin.last k)).1; let s := (z₁ (Fin.last k)).2.1; let y := (z₁ (Fin.last k)).2.2
    let xPrev : Fin k → X := fun i ↦ (z i).1; let yPrev : Fin k → Y := fun i ↦ (z i).2.2
    let P := vlcJointPMF Q stateKernel vlc; let hk_le : k ≤ N := Nat.le_of_succ_le hk
    have htake : ∀ (m : ℕ) (hm : m ≤ N) (u : Fin m → X × S × Y),
        (P.map (fun ω ↦ takePrefix m hm ω.2)) u =
          (∑ w : Fin M, (M : ℝ≥0∞)⁻¹ *
            vlcEncInd vlc w m hm (fun i ↦ (u i).1) (fun i ↦ (u i).2.2)) *
            channelPathWeight Q stateKernel m u := fun m hm u ↦ by
      rw [show P.map (fun ω ↦ takePrefix m hm ω.2) =
          (P.map (fun ω ↦ (ω.1, takePrefix m hm ω.2))).map Prod.snd by rw [PMF.map_comp]; rfl,
        PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [Finset.sum_eq_single_of_mem u (Finset.mem_univ _)]
      · simp only [↓reduceIte, P, vlcJointPMF_map_fst_takePrefix_apply,
          vlcConditionalPathPMF_eq_encInd_mul_weight, mul_assoc]
      · intro u' _ hu'; simp [Ne.symm hu']
    rw [feasibleJointPMF_snoc, feasibleJointPMF_vlcInducedInputStrategy Q stateKernel vlc k hk_le,
      htake k hk_le z, vlcInducedInputStrategy_apply_lt Q stateKernel vlc hk,
      htake (k + 1) hk (Fin.snoc (α := fun _ ↦ X × S × Y) z (x, s, y)),
      snoc_proj_fst, snoc_proj_snd2, channelPathWeight_snoc]
    simp_rw [vlcEncInd_snoc]
    set W_enc : ℝ≥0∞ := ∑ w : Fin M, (M : ℝ≥0∞)⁻¹ * vlcEncInd vlc w k hk_le xPrev yPrev
    set W_enc₁ : ℝ≥0∞ := ∑ w : Fin M, (M : ℝ≥0∞)⁻¹ * (vlcEncInd vlc w k hk_le xPrev yPrev *
      if x = vlc.encoder ⟨k, hk⟩ w yPrev then 1 else 0)
    set wt : ℝ≥0∞ := channelPathWeight Q stateKernel k z
    set S_wt : ℝ≥0∞ := ∑ sPrev : Fin k → S,
      channelPathWeight Q stateKernel k (fun i ↦ (xPrev i, sPrev i, yPrev i))
    have hW_ne_top : W_enc ≠ ⊤ := ENNReal.sum_ne_top.mpr fun _ _ ↦ ENNReal.mul_ne_top
      (by simp [NeZero.ne M])
      ((Finset.prod_le_one fun _ _ ↦ by split_ifs <;> simp).trans_lt ENNReal.one_lt_top).ne
    have hS_ne_top : S_wt ≠ ⊤ := ENNReal.sum_ne_top.mpr fun _ _ ↦
      ((channelPathWeight_le_one Q stateKernel k _).trans_lt ENNReal.one_lt_top).ne
    have hwt_le : wt ≤ S_wt := Finset.single_le_sum (f := fun sPrev ↦
      channelPathWeight Q stateKernel k (fun i ↦ (xPrev i, sPrev i, yPrev i)))
      (fun _ _ ↦ zero_le) (Finset.mem_univ fun i ↦ (z i).2.1)
    have hW₁_le : W_enc₁ ≤ W_enc := Finset.sum_le_sum fun _ _ ↦
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_right zero_le (by split_ifs <;> simp)) zero_le
    let U_k : Fin M × (Fin N → X × S × Y) → X := fun ω ↦ (ω.2 ⟨k, hk⟩).1
    let V_k : Fin M × (Fin N → X × S × Y) → (Fin k → X) × (Fin k → Y) :=
      fun ω ↦ (takePrefix k hk_le (fun i ↦ (ω.2 i).1), takePrefix k hk_le (fun i ↦ (ω.2 i).2.2))
    have hUV : ∀ x' : X, P.map (fun ω ↦ (U_k ω, V_k ω)) (x', (xPrev, yPrev)) =
        (∑ w : Fin M, (M : ℝ≥0∞)⁻¹ * (vlcEncInd vlc w k hk_le xPrev yPrev *
          if x' = vlc.encoder ⟨k, hk⟩ w yPrev then 1 else 0)) * S_wt := fun x' ↦
      vlcJointPMF_map_X_XY_apply Q stateKernel vlc hk x' xPrev yPrev
    have hV : P.map V_k (xPrev, yPrev) = W_enc * S_wt := by
      rw [pmf_map_snd_eq_sum P U_k V_k (xPrev, yPrev)]; simp_rw [hUV, ← Finset.sum_mul]
      rw [Finset.sum_comm]; congr 1
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      simp_rw [← Finset.mul_sum]; simp [Finset.sum_ite_eq']
    by_cases hwt0 : wt = 0
    · simp [hwt0]
    · have hS0 : S_wt ≠ 0 := fun h0 ↦ hwt0 (le_antisymm (hwt_le.trans_eq h0) zero_le)
      suffices hcoef : W_enc * condPMF P U_k V_k (xPrev, yPrev) x = W_enc₁ by
        calc W_enc * wt * condPMF P U_k V_k (xPrev, yPrev) x *
              stateKernel k (fun i ↦ (z i).2.1) (fun i ↦ (z i).1) s * Q s x y
          _ = (W_enc * condPMF P U_k V_k (xPrev, yPrev) x) *
              (wt * stateKernel k (fun i ↦ (z i).2.1) (fun i ↦ (z i).1) s * Q s x y) := by ring
          _ = _ := by rw [hcoef]
      by_cases hV0 : P.map V_k (xPrev, yPrev) = 0
      · have hW0 : W_enc = 0 := ((mul_eq_zero.mp (hV ▸ hV0)).resolve_right hS0)
        rw [hW0, le_antisymm (hW₁_le.trans_eq hW0) zero_le, zero_mul]
      · have hW0 : W_enc ≠ 0 := (mul_ne_zero_iff.mp (hV ▸ hV0)).1
        rw [condPMF_apply_of_ne_zero P U_k V_k hV0 x, hUV x, hV,
          ENNReal.mul_inv (Or.inl hW0) (Or.inr hS0),
          show W_enc * (W_enc₁ * S_wt * (W_enc⁻¹ * S_wt⁻¹)) =
            W_enc₁ * (W_enc * W_enc⁻¹) * (S_wt * S_wt⁻¹) by ring,
          ENNReal.mul_inv_cancel hW0 hW_ne_top, ENNReal.mul_inv_cancel hS0 hS_ne_top,
          mul_one, mul_one]

/-- The `(X^N, S^N, Y^N)` marginal of `vlcJointPMF` is in the feasible set $\mathcal{P}^N$. -/
theorem isFeasibleJointPMF_map_snd_vlcJointPMF {X Y S : Type*}
    [Finite X] [Finite Y] [Finite S] [Nonempty X] {M N : ℕ} [NeZero M]
    (Q : S → DiscreteChannel X Y) (stateKernel : StateKernel X S) (vlc : VLC X Y M N) :
    IsFeasibleJointPMF Q stateKernel N ((vlcJointPMF Q stateKernel vlc).map Prod.snd) := by
  let _ : Fintype X := Fintype.ofFinite X
  refine (isFeasibleJointPMF_iff Q stateKernel N _).mpr
    ⟨vlcInducedInputStrategy Q stateKernel vlc, ?_⟩
  rw [feasibleJointPMF_vlcInducedInputStrategy Q stateKernel vlc N le_rfl]
  congr 1; funext ω; exact (takePrefix_self ω.2).symm

/-- Conditional Markov equivalence: conditioned on `(W, Y^k)`, `Y_k` has the same conditional
distribution (and hence the same conditional entropy) as conditioned on `(X^{k+1}, Y^k)`. -/
theorem condEntropyRVReal_Y_given_W_eq_XPrefix {X Y S : Type*}
    [Fintype X] [Fintype Y] [Finite S] [Nonempty Y] {M N : ℕ} [NeZero M]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (Q : S → DiscreteChannel X Y) (stateKernel : StateKernel X S) (vlc : VLC X Y M N)
    {k : ℕ} (hk : k < N) :
    let _ : MeasurableSpace (Fin M × (Fin N → X × S × Y)) := ⊤
    condEntropyRVReal (fun ω ↦ (ω.2 ⟨k, hk⟩).2.2)
      (fun ω ↦ (ω.1, takePrefix k hk.le (fun i ↦ (ω.2 i).2.2)))
      (vlcJointPMF Q stateKernel vlc).toMeasure =
    condEntropyRVReal (fun ω ↦ (ω.2 ⟨k, hk⟩).2.2)
      (fun ω ↦ (takePrefix (k + 1) hk (fun i ↦ (ω.2 i).1),
        takePrefix k hk.le (fun i ↦ (ω.2 i).2.2)))
      (vlcJointPMF Q stateKernel vlc).toMeasure := by
  classical
  dsimp only
  let _ : Fintype S := Fintype.ofFinite S
  let _ : MeasurableSpace (Fin M × (Fin N → X × S × Y)) := ⊤
  let _ : MeasurableSingletonClass (Fin M × (Fin N → X × S × Y)) := ⟨fun _ ↦ trivial⟩
  let P := vlcJointPMF Q stateKernel vlc
  let Y_k : Fin M × (Fin N → X × S × Y) → Y := fun ω ↦ (ω.2 ⟨k, hk⟩).2.2
  let V₁ : Fin M × (Fin N → X × S × Y) → Fin M × (Fin k → Y) :=
    fun ω ↦ (ω.1, takePrefix k hk.le (fun i ↦ (ω.2 i).2.2))
  let V₂ : Fin M × (Fin N → X × S × Y) → (Fin (k + 1) → X) × (Fin k → Y) :=
    fun ω ↦ (takePrefix (k + 1) hk (fun i ↦ (ω.2 i).1), takePrefix k hk.le (fun i ↦ (ω.2 i).2.2))
  rw [← sum_toReal_mul_pmfShannonEntropyReal_condPMF P Y_k V₁,
    ← sum_toReal_mul_pmfShannonEntropyReal_condPMF P Y_k V₂]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases hPω : P ω = 0
  · simp [P, hPω]
  · congr 1
    let w₀ : Fin M := ω.1; let yPrev₀ : Fin k → Y := takePrefix k hk.le (fun i ↦ (ω.2 i).2.2)
    let xSeq₀ : Fin (k + 1) → X := takePrefix (k + 1) hk (fun i ↦ (ω.2 i).1)
    have hV₁_ne := map_apply_ne_zero_of_ne_zero P V₁ hPω
    have hV₂_ne := map_apply_ne_zero_of_ne_zero P V₂ hPω
    have hmarg_ne :=
      map_apply_ne_zero_of_ne_zero P (fun ω' ↦ (ω'.1, takePrefix (k + 1) hk ω'.2)) hPω
    rw [vlcJointPMF_map_fst_takePrefix_apply,
      vlcConditionalPathPMF_eq_encInd_mul_weight] at hmarg_ne
    have hsnoc_y : (fun i : Fin (k + 1) ↦ (takePrefix (k + 1) hk ω.2 i).2.2) =
        Fin.snoc yPrev₀ (ω.2 ⟨k, hk⟩).2.2 := funext fun i ↦
      Fin.lastCases (by simp [takePrefix_apply]) (fun j ↦ by simp [yPrev₀, takePrefix_apply]) i
    have hx_pref : (fun i : Fin (k + 1) ↦ (takePrefix (k + 1) hk ω.2 i).1) = xSeq₀ :=
      funext fun i ↦ by simp [xSeq₀, takePrefix_apply]
    rw [hx_pref, hsnoc_y, vlcEncInd_eq_one_iff_prefixEnc] at hmarg_ne
    have hxSeq₀ : xSeq₀ = vlcPrefixEnc vlc w₀ k hk yPrev₀ := by
      by_contra hne; dsimp only [w₀] at hne; simp [hne] at hmarg_ne
    let A : Y → ℝ≥0∞ :=
      fun y ↦ effChannelAtom Q stateKernel k (Fin.init xSeq₀) yPrev₀ (xSeq₀ (Fin.last k)) y
    let S_A : ℝ≥0∞ := ∑ y' : Y, A y'
    have hjoint₁ : ∀ y : Y, P.map (fun ω' ↦ (Y_k ω', V₁ ω')) (y, (w₀, yPrev₀)) =
        (M : ℝ≥0∞)⁻¹ * A y := fun y ↦ by
      simpa only [A, ← hxSeq₀] using
        vlcJointPMF_map_Y_W_YPrev_apply Q stateKernel vlc hk w₀ yPrev₀ y
    have hmarg₁ : P.map V₁ (w₀, yPrev₀) = (M : ℝ≥0∞)⁻¹ * S_A := by
      rw [pmf_map_snd_eq_sum P Y_k V₁ (w₀, yPrev₀)]; simp_rw [hjoint₁, ← Finset.mul_sum]; rfl
    let g₂ : Fin M → (Fin (k + 1) → X) → (Fin k → Y) → Y → Y × (Fin (k + 1) → X) × (Fin k → Y) :=
      fun _ xS yP y' ↦ (y', (xS, yP))
    let C : ℝ≥0∞ := ∑ w : Fin M, (M : ℝ≥0∞)⁻¹ *
      (let _ := Classical.propDecidable; if xSeq₀ = vlcPrefixEnc vlc w k hk yPrev₀ then 1 else 0)
    have hjoint₂ : ∀ y : Y, P.map (fun ω' ↦ (Y_k ω', V₂ ω')) (y, (xSeq₀, yPrev₀)) =
        C * A y := fun y ↦ by
      rw [vlcJointPMF_map_condProj Q stateKernel vlc hk g₂, Finset.sum_mul]
      refine Finset.sum_congr rfl fun w _ ↦ ?_; simp_rw [g₂, Prod.mk.injEq]
      rw [Finset.sum_eq_single_of_mem xSeq₀ (Finset.mem_univ _),
        Finset.sum_eq_single_of_mem yPrev₀ (Finset.mem_univ _),
        Finset.sum_eq_single_of_mem y (Finset.mem_univ _)]
      · simp [A]
      · intro y' _ hy'; simp [Ne.symm hy']
      · intro yP _ hyP; exact Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hyP]
      · intro xS _ hxS; exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦
          by simp [hxS.symm]
    have hmarg₂ : P.map V₂ (xSeq₀, yPrev₀) = C * S_A := by
      rw [pmf_map_snd_eq_sum P Y_k V₂ (xSeq₀, yPrev₀)]; simp_rw [hjoint₂, ← Finset.mul_sum]; rfl
    have hM_ne : (M : ℝ≥0∞)⁻¹ ≠ 0 := by simp
    have hM_top : (M : ℝ≥0∞)⁻¹ ≠ ⊤ := by simp [NeZero.ne M]
    have hSA_ne : S_A ≠ 0 := (mul_ne_zero_iff.mp (hmarg₁ ▸ hV₁_ne)).2
    have hC_ne : C ≠ 0 := (mul_ne_zero_iff.mp (hmarg₂ ▸ hV₂_ne)).1
    have hC_top : C ≠ ⊤ := ENNReal.sum_ne_top.mpr fun _ _ ↦
      ENNReal.mul_ne_top hM_top (by split_ifs <;> simp)
    refine congrArg pmfShannonEntropyReal ?_; ext y
    rw [condPMF_apply_of_ne_zero P Y_k V₁ hV₁_ne y, condPMF_apply_of_ne_zero P Y_k V₂ hV₂_ne y,
      hjoint₁ y, hmarg₁, hjoint₂ y, hmarg₂, ENNReal.mul_inv (Or.inl hM_ne) (Or.inr hSA_ne),
      ENNReal.mul_inv (Or.inl hC_ne) (Or.inr hSA_ne),
      show (M : ℝ≥0∞)⁻¹ * A y * ((M : ℝ≥0∞)⁻¹⁻¹ * S_A⁻¹) =
        ((M : ℝ≥0∞)⁻¹ * (M : ℝ≥0∞)⁻¹⁻¹) * (A y * S_A⁻¹) by ring,
      show C * A y * (C⁻¹ * S_A⁻¹) = (C * C⁻¹) * (A y * S_A⁻¹) by ring,
      ENNReal.mul_inv_cancel hM_ne hM_top, ENNReal.mul_inv_cancel hC_ne hC_top]

private lemma condEntropyRVReal_map_proj {Ω Ω' α β : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [Fintype α] [Fintype β] [MeasurableSpace α] [MeasurableSpace β] (P : Measure Ω) (f : Ω → Ω')
    (hf : AEMeasurable f P) (U : Ω' → α) (V : Ω' → β) (hU : Measurable U) (hV : Measurable V) :
    condEntropyRVReal U V (P.map f) = condEntropyRVReal (U ∘ f) (V ∘ f) P := by
  rw [condEntropyRVReal_def, condEntropyRVReal_def,
    AEMeasurable.map_map_of_aemeasurable (hU.prodMk hV).aemeasurable hf]; rfl

private lemma condEntropyRVReal_takePrefix_given {X Y S : Type*}
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y] {M N : ℕ}
    [MeasurableSpace (Fin M × (Fin N → X × S × Y))]
    (hdisc : ∀ s : Set (Fin M × (Fin N → X × S × Y)), MeasurableSet s)
    (P : Measure (Fin M × (Fin N → X × S × Y))) [IsProbabilityMeasure P] :
    ∀ (n : ℕ) (hn : n ≤ N), condEntropyRVReal
        (fun ω : Fin M × (Fin N → X × S × Y) ↦ takePrefix n hn (fun i ↦ (ω.2 i).2.2))
        Prod.fst P = ∑ k : Fin n, condEntropyRVReal
        (fun ω : Fin M × (Fin N → X × S × Y) ↦ (ω.2 ⟨k.1, k.2.trans_le hn⟩).2.2)
        (fun ω : Fin M × (Fin N → X × S × Y) ↦
          (ω.1, takePrefix k.1 (k.2.le.trans hn) (fun i ↦ (ω.2 i).2.2))) P
  | 0, hn => by
    let _ : DiscreteMeasurableSpace (Fin M × (Fin N → X × S × Y)) := ⟨hdisc⟩
    rw [Fin.sum_univ_zero, show (fun ω : Fin M × (Fin N → X × S × Y) ↦
        takePrefix 0 hn (fun i ↦ (ω.2 i).2.2)) = fun _ ↦ Fin.elim0 from
      funext fun _ ↦ Subsingleton.elim _ _]
    exact condEntropyRVReal_const_left Fin.elim0 AEMeasurable.of_discrete
  | n + 1, hn => by
    let _ : DiscreteMeasurableSpace (Fin M × (Fin N → X × S × Y)) := ⟨hdisc⟩
    let e : (Fin (n + 1) → Y) ≃ᵐ Y × (Fin n → Y) :=
      MeasurableEquiv.piFinSuccAbove (fun _ ↦ Y) (Fin.last n)
    have he_eq : (e ∘ fun ω : Fin M × (Fin N → X × S × Y) ↦
        takePrefix (n + 1) hn (fun i ↦ (ω.2 i).2.2)) = fun ω ↦ ((ω.2 ⟨n, hn⟩).2.2,
          takePrefix n (Nat.le_of_succ_le hn) (fun i ↦ (ω.2 i).2.2)) := by
      funext ω; ext1 <;> [skip; funext j] <;>
        simp [e, MeasurableEquiv.piFinSuccAbove_apply, Fin.init_def, takePrefix_apply]
    rw [← condEntropyRVReal_comp_equiv_left e AEMeasurable.of_discrete AEMeasurable.of_discrete,
      he_eq, condEntropyRVReal_prod_left AEMeasurable.of_discrete AEMeasurable.of_discrete
        AEMeasurable.of_discrete, condEntropyRVReal_takePrefix_given hdisc P n _,
      ← condEntropyRVReal_comp_equiv_right MeasurableEquiv.prodComm AEMeasurable.of_discrete
        AEMeasurable.of_discrete, Fin.sum_univ_castSucc]; rfl

private lemma masseyDirectedMI_eq_sum_condEntropy {X Y S : Type*}
    [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y] {N : ℕ} (P : PMF (Fin N → X × S × Y)) :
    let _ : MeasurableSpace (Fin N → X × S × Y) := ⊤
    let Xproc : ℕ → (Fin N → X × S × Y) → X := fun t z ↦
      if h : t < N then (z ⟨t, h⟩).1 else Classical.arbitrary X
    let Yproc : ℕ → (Fin N → X × S × Y) → Y := fun t z ↦
      if h : t < N then (z ⟨t, h⟩).2.2 else Classical.arbitrary Y
    masseyDirectedMI P = ∑ k ∈ Finset.range N, (condEntropyRVReal (Yproc k) (prefixTuple Yproc k)
      P.toMeasure - condEntropyRVReal (Yproc k)
        (fun z ↦ (prefixTuple Xproc (k + 1) z, prefixTuple Yproc k z)) P.toMeasure) := by
  let _ : MeasurableSpace (Fin N → X × S × Y) := ⊤
  let _ : DiscreteMeasurableSpace (Fin N → X × S × Y) := ⟨fun _ ↦ trivial⟩
  rw [masseyDirectedMI_def]
  exact directedInfoRVReal_eq_sum_condEntropy
    (fun _ _ ↦ AEMeasurable.of_discrete) (fun _ _ ↦ AEMeasurable.of_discrete)

/-- **Massey identity for VLCs** (`Proof_thm_capacity.tex:33-41`):
$\log M = I(X^N \to Y^N) + \mathbb{E}[H_N]$ under the induced joint law. -/
theorem log_card_eq_massey_add_expected_condMsgEntropy {X Y S : Type*}
    [Fintype X] [Fintype Y] [Fintype S] [Nonempty X] [Nonempty Y] {M N : ℕ} [NeZero M]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (Q : S → DiscreteChannel X Y) (stateKernel : StateKernel X S) (vlc : VLC X Y M N) :
    Real.log (M : ℝ) = masseyDirectedMI ((vlcJointPMF Q stateKernel vlc).map Prod.snd) +
      ∑ ω : Fin M × (Fin N → X × S × Y),
        (vlcJointPMF Q stateKernel vlc ω).toReal * condMsgEntropy Q stateKernel vlc N ω := by
  classical
  let _ : MeasurableSpace (Fin M × (Fin N → X × S × Y)) := ⊤
  let _ : MeasurableSingletonClass (Fin M × (Fin N → X × S × Y)) := ⟨fun _ ↦ trivial⟩
  let _ : DiscreteMeasurableSpace (Fin M × (Fin N → X × S × Y)) := ⟨fun _ ↦ trivial⟩
  let P := vlcJointPMF Q stateKernel vlc; let μ := P.toMeasure
  let Y_vec : Fin M × (Fin N → X × S × Y) → Fin N → Y := fun ω i ↦ (ω.2 i).2.2
  have hlogM : Real.log (M : ℝ) = shannonEntropyRVReal Prod.fst μ := by
    rw [shannonEntropyRVReal_def, PMF.toMeasure_map Prod.fst P Measurable.of_discrete,
      map_fst_vlcJointPMF, shannonEntropyReal_toMeasure,
      (pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype (Fin M))).mpr rfl,
      Fintype.card_fin]
  have hchain : shannonEntropyRVReal Prod.fst μ + condEntropyRVReal Y_vec Prod.fst μ =
      shannonEntropyRVReal Y_vec μ + condEntropyRVReal Prod.fst Y_vec μ := by
    linarith [shannonEntropyRVReal_prod_eq_left (U := Prod.fst) (V := Y_vec) (P := μ)
        AEMeasurable.of_discrete AEMeasurable.of_discrete,
      shannonEntropyRVReal_prod_eq_right (U := Prod.fst) (V := Y_vec) (P := μ)
        AEMeasurable.of_discrete AEMeasurable.of_discrete]
  have hH_N : condEntropyRVReal Prod.fst Y_vec μ =
      ∑ ω : Fin M × (Fin N → X × S × Y), (P ω).toReal * condMsgEntropy Q stateKernel vlc N ω := by
    rw [← sum_toReal_mul_pmfShannonEntropyReal_condPMF P Prod.fst Y_vec]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    by_cases hPω : P ω = 0
    · simp [P, hPω]
    · rw [condMsgEntropy_def]; dsimp only; congr 2
      set yPref : Fin M × (Fin N → X × S × Y) → Fin (min N N) → Y :=
        fun ω' ↦ takePrefix (min N N) (min_le_right N N) (fun i ↦ (ω'.2 i).2.2)
      have hinj : ∀ ω', yPref ω = yPref ω' ↔ Y_vec ω = Y_vec ω' := fun ω' ↦
        ⟨fun h ↦ funext fun i ↦ by
          simpa [yPref, Y_vec] using (congrFun h ⟨i.1, (min_self N).symm ▸ i.2⟩),
         fun h ↦ funext fun i ↦ by
          simpa [yPref, Y_vec] using (congrFun h ⟨i.1, i.2.trans_le (min_le_right N N)⟩)⟩
      ext w
      rw [condPMF_apply_of_ne_zero P Prod.fst Y_vec (map_apply_ne_zero_of_ne_zero P Y_vec hPω) w,
        condPMF_apply_of_ne_zero P Prod.fst yPref (map_apply_ne_zero_of_ne_zero P yPref hPω) w]
      simp only [PMF.map_apply, tsum_fintype, Prod.mk.injEq, hinj]; convert rfl
  have hHY : shannonEntropyRVReal Y_vec μ = ∑ k : Fin N, condEntropyRVReal
      (fun ω ↦ (ω.2 k).2.2) (fun ω ↦ takePrefix k.1 k.2.le (fun i ↦ (ω.2 i).2.2)) μ := by
    simpa only [takePrefix_def] using shannonEntropyRVReal_pi_fin (P := μ)
      (U := fun (k : Fin N) ω ↦ (ω.2 k).2.2) fun _ ↦ AEMeasurable.of_discrete
  have hHYW : condEntropyRVReal Y_vec Prod.fst μ = ∑ k : Fin N, condEntropyRVReal
      (fun ω ↦ (ω.2 k).2.2) (fun ω ↦ (ω.1, takePrefix k.1 k.2.le (fun i ↦ (ω.2 i).2.2))) μ := by
    rw [show Y_vec = fun ω ↦ takePrefix N le_rfl (fun i ↦ (ω.2 i).2.2) from
      funext fun ω ↦ (takePrefix_self _).symm]
    exact condEntropyRVReal_takePrefix_given DiscreteMeasurableSpace.forall_measurableSet μ N le_rfl
  have hMI : masseyDirectedMI (P.map Prod.snd) =
      shannonEntropyRVReal Y_vec μ - condEntropyRVReal Y_vec Prod.fst μ := by
    let _ : MeasurableSpace (Fin N → X × S × Y) := ⊤
    let _ : MeasurableSingletonClass (Fin N → X × S × Y) := ⟨fun _ ↦ trivial⟩
    let _ : DiscreteMeasurableSpace (Fin N → X × S × Y) := ⟨fun _ ↦ trivial⟩
    let Xproc : ℕ → (Fin N → X × S × Y) → X := fun t z ↦
      if h : t < N then (z ⟨t, h⟩).1 else Classical.arbitrary X
    let Yproc : ℕ → (Fin N → X × S × Y) → Y := fun t z ↦
      if h : t < N then (z ⟨t, h⟩).2.2 else Classical.arbitrary Y
    let F : ℕ → ℝ := fun k ↦ if hk : k < N then condEntropyRVReal (fun ω ↦ (ω.2 ⟨k, hk⟩).2.2)
        (fun ω ↦ takePrefix k hk.le (fun i ↦ (ω.2 i).2.2)) μ - condEntropyRVReal
          (fun ω ↦ (ω.2 ⟨k, hk⟩).2.2) (fun ω ↦ (ω.1, takePrefix k hk.le (fun i ↦ (ω.2 i).2.2)))
            μ else 0
    rw [masseyDirectedMI_eq_sum_condEntropy (P.map Prod.snd), hHY, hHYW, ← Finset.sum_sub_distrib,
      Finset.sum_congr (s₁ := Finset.univ) (g := fun k : Fin N ↦ F k.1) rfl fun k _ ↦ by
        simp [F, k.2], Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun k hk ↦ ?_; rw [Finset.mem_range] at hk
    conv_rhs => simp only [F, hk, ↓reduceDIte]
    rw [(PMF.toMeasure_map Prod.snd P Measurable.of_discrete).symm,
      condEntropyRVReal_map_proj μ Prod.snd AEMeasurable.of_discrete (Yproc k)
        (prefixTuple Yproc k) Measurable.of_discrete Measurable.of_discrete,
      condEntropyRVReal_map_proj μ Prod.snd AEMeasurable.of_discrete (Yproc k)
        (fun z ↦ (prefixTuple Xproc (k + 1) z, prefixTuple Yproc k z))
        Measurable.of_discrete Measurable.of_discrete,
      show (Yproc k ∘ Prod.snd) = fun ω : Fin M × (Fin N → X × S × Y) ↦ (ω.2 ⟨k, hk⟩).2.2 from
        funext fun ω ↦ by simp [Yproc, hk],
      show (prefixTuple Yproc k ∘ Prod.snd) = fun ω : Fin M × (Fin N → X × S × Y) ↦
          takePrefix k hk.le (fun i ↦ (ω.2 i).2.2) from
        funext fun ω ↦ funext fun i ↦ by simp [prefixTuple_apply, Yproc, i.2.trans hk],
      show ((fun z ↦ (prefixTuple Xproc (k + 1) z, prefixTuple Yproc k z)) ∘ Prod.snd) =
          fun ω : Fin M × (Fin N → X × S × Y) ↦ (takePrefix (k + 1) hk (fun i ↦ (ω.2 i).1),
            takePrefix k hk.le (fun i ↦ (ω.2 i).2.2)) from funext fun ω ↦ by ext1 <;> funext i <;>
        [simp [prefixTuple_apply, Xproc, i.2.trans_le hk];
         simp [prefixTuple_apply, Yproc, i.2.trans hk]],
      ← condEntropyRVReal_Y_given_W_eq_XPrefix Q stateKernel vlc hk]
  linarith

/-- **Massey + Fano converse bound** (`Proof_thm_capacity.tex:12-41`):
$\log M \le I(X^N \to Y^N) + h_b(P_e) + P_e \log M$ for the induced feasible joint distribution. -/
theorem log_card_le_massey_add_fano {X Y S : Type*}
    [Fintype X] [Fintype Y] [Fintype S] [Nonempty X] [Nonempty Y] {M N : ℕ} [NeZero M]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (Q : S → DiscreteChannel X Y) (stateKernel : StateKernel X S) (vlc : VLC X Y M N) :
    Real.log (M : ℝ) ≤
      masseyDirectedMI ((vlcJointPMF Q stateKernel vlc).map Prod.snd) +
      Real.binEntropy (vlc.errorProb Q stateKernel) +
      vlc.errorProb Q stateKernel * Real.log (M : ℝ) := by
  linarith [log_card_eq_massey_add_expected_condMsgEntropy Q stateKernel vlc,
    expected_condMsgEntropy_N_le_expected_stopped Q stateKernel vlc,
    vlc_fano_inequality Q stateKernel vlc]

end InducedStrategyAndMassey

end Papers.arxiv_2202_09933

end
