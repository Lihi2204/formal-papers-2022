module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raghuvansh R. Saxena, Noah Singer, Madhu
   Sudan, Santhoshini Velusamy, "Streaming complexity of CSPs with randomly ordered
   constraints", arXiv:2207.07158, https://arxiv.org/abs/2207.07158, DOI:
   https://doi.org/10.1137/1.9781611977554.ch156. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Cslib.Probability.PMF
public import Cslib.Probability.StatisticalDistance
public import CslibFrontier.Computability.Streaming.Basic
public import CslibFrontier.Computability.Streaming.MultiPass

import Mathlib.Data.List.OfFn

/-!
# Random-Order and Worst-Case Single-Pass Streaming Model

This module formalizes Section 1.1.1 (`\label{sec:model:streaming}`, `files/01-prelims.tex:13–73`)
of Saxena, Singer, Sudan, and Velusamy, *"Streaming complexity of CSPs with randomly ordered
constraints"* (`arXiv:2207.07158`), under standard Lean axioms:

- Stream reorderings `permuteList`, `randomOrderPMF`, permutation invariance `IsPermInvariant`,
  and **Lemma 1.1** (`\label{lemma:random-to-worst-case}`, `randomOrder_bind_apply`,
  `randomOrder_bind_eq`).
- Deterministic (`DetStreamAlg`) and randomized (`RandStreamAlg`) bit-space streaming algorithms,
  exact two-way bridges to `Cslib.Streaming.Algorithm` (`toCslib`, `exists_of_cslib_spaceLE`),
  **Corollary 1.2** (`\label{cor:random-to-worst-case}`, `distinguishesRandOrder_iff_worst`),
  and **Fact 1.3** (`\label{fact:comp-to-dist}`,
  `exists_det_distinguisher_of_computesInRandomOrder`).
-/

public section
noncomputable section

namespace Papers.arxiv_2207_07158

open scoped BigOperators ENNReal NNReal

/-! ### Section 1.1.1: The Random-Order Streaming Model -/

section StreamingModel

/-- Permutes a finite stream `σ : List α` by `π : Equiv.Perm (Fin σ.length)`, sending position `i`
to `σ[π i]` (`files/01-prelims.tex:6`). -/
def permuteList {α : Type*} (σ : List α) (π : Equiv.Perm (Fin σ.length)) : List α :=
  List.ofFn fun i : Fin σ.length ↦ σ[π i]

lemma permuteList_eq_ofFn {α : Type*} (σ : List α) (π : Equiv.Perm (Fin σ.length)) :
    permuteList σ π = List.ofFn fun i : Fin σ.length ↦ σ[π i] := by rfl

/-- Permuting a stream preserves its length. -/
@[simp]
lemma length_permuteList {α : Type*} (σ : List α) (π : Equiv.Perm (Fin σ.length)) :
    (permuteList σ π).length = σ.length := by
  simp [permuteList]

/-- Indexing into `permuteList σ π` reads `σ` at `π`. -/
@[simp]
lemma getElem_permuteList {α : Type*} (σ : List α) (π : Equiv.Perm (Fin σ.length))
    (i : ℕ) (hi : i < (permuteList σ π).length) :
    (permuteList σ π)[i] = σ[(π ⟨i, by simpa using hi⟩).val] := by
  simp [permuteList]

/-- The identity permutation leaves every stream unchanged. -/
@[simp]
lemma permuteList_refl {α : Type*} (σ : List α) :
    permuteList σ (Equiv.refl (Fin σ.length)) = σ := by
  refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
  simp

/-- Transport a permutation across an equality of lengths. -/
def castPerm {m n : ℕ} (h : m = n) (π : Equiv.Perm (Fin m)) : Equiv.Perm (Fin n) :=
  (finCongr h).symm.trans (π.trans (finCongr h))

/-- Inversion relation for `permuteList`: for streams `σ, τ` of equal length `h`, `permuteList σ π`
equals `τ` if and only if `σ = permuteList τ (castPerm h π⁻¹)`. -/
lemma permuteList_eq_iff {α : Type*} {σ τ : List α} (h : σ.length = τ.length)
    (π : Equiv.Perm (Fin σ.length)) :
    permuteList σ π = τ ↔ σ = permuteList τ (castPerm h π⁻¹) := by
  constructor
  · rintro rfl
    refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
    simp [castPerm]
  · intro hσ
    refine List.ext_getElem (by simpa using h) fun i h1 h2 ↦ ?_
    have hi : i < σ.length := by simpa using h1
    let idx : Fin σ.length := π ⟨i, hi⟩
    have hidx := congrArg (fun l : List α ↦ l[idx.val]?) hσ
    simp only [List.getElem?_eq_getElem idx.isLt,
      List.getElem?_eq_getElem (show idx.val < (permuteList τ (castPerm h π⁻¹)).length by
        rw [length_permuteList, ← h]; exact idx.isLt),
      Option.some.injEq] at hidx
    rw [getElem_permuteList, hidx, getElem_permuteList]
    congr 1
    simp [idx, castPerm]

/-- Uniformly random reordering of a finite stream `σ : List α` (`files/01-prelims.tex:33`). -/
def randomOrderPMF {α : Type*} (σ : List α) : PMF (List α) :=
  (Cslib.Probability.PMF.uniformOfFintype (Equiv.Perm (Fin σ.length))).map (permuteList σ)

/-- A distribution `D : PMF (List α)` over streams is permutation-invariant if every reordering of
any stream `σ` preserves its probability mass (`files/01-prelims.tex:47`). -/
@[expose]
def IsPermInvariant {α : Type*} (D : PMF (List α)) : Prop :=
  ∀ (σ : List α) (π : Equiv.Perm (Fin σ.length)), D σ = D (permuteList σ π)

/-- **Lemma 1.1** (`\label{lemma:random-to-worst-case}`, `files/01-prelims.tex:45–51`): if a stream
distribution `D` satisfies `D σ = D (π σ)` for all `σ` and `π ∈ S_{|σ|}`, then sampling `σ ~ D` and
uniformly permuting `σ` assigns every `τ` the exact probability `D τ`. -/
theorem randomOrder_bind_apply {α : Type*} {D : PMF (List α)} (hD : IsPermInvariant D)
    (τ : List α) :
    (D.bind randomOrderPMF) τ = D τ := by
  classical
  rw [PMF.bind_apply]
  have hterm : ∀ σ : List α, D σ * randomOrderPMF σ τ =
      if h : σ.length = τ.length then
        ∑ π : Equiv.Perm (Fin τ.length),
          (Nat.factorial τ.length : ℝ≥0∞)⁻¹ * (if σ = permuteList τ π⁻¹ then D τ else 0)
      else 0 := fun σ ↦ by
    by_cases h : σ.length = τ.length
    · simp only [h, ↓reduceDIte, randomOrderPMF, PMF.map_apply, tsum_fintype,
        Cslib.Probability.PMF.uniformOfFintype_apply, Fintype.card_perm, Fintype.card_fin,
          Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.permCongr (finCongr h)) _ _ fun π ↦ ?_
      have hcast : castPerm h π⁻¹ = (Equiv.permCongr (finCongr h) π)⁻¹ := by
        ext j; rfl
      have hiff : (τ = permuteList σ π) ↔
          (σ = permuteList τ (Equiv.permCongr (finCongr h) π)⁻¹) := by
        rw [eq_comm, permuteList_eq_iff h π, hcast]
      by_cases hσ : σ = permuteList τ (Equiv.permCongr (finCongr h) π)⁻¹
      · rw [ite_eq_left (hiff.mpr hσ), ite_eq_left hσ, hσ,
          ← hD τ (Equiv.permCongr (finCongr h) π)⁻¹, mul_comm]
      · rw [ite_eq_right (mt hiff.mp hσ), ite_eq_right hσ, mul_zero, mul_zero]
    · simp only [h, ↓reduceDIte, randomOrderPMF, PMF.map_apply]
      refine mul_eq_zero.mpr (Or.inr ?_)
      convert tsum_zero with π
      split_ifs with hEq
      · exact absurd (by simpa using (congrArg List.length hEq).symm) h
      · rfl
  simp_rw [hterm]
  have hpush : ∀ σ : List α,
      (if h : σ.length = τ.length then
        ∑ π : Equiv.Perm (Fin τ.length),
          (Nat.factorial τ.length : ℝ≥0∞)⁻¹ * (if σ = permuteList τ π⁻¹ then D τ else 0)
      else 0) =
      ∑ π : Equiv.Perm (Fin τ.length),
        (Nat.factorial τ.length : ℝ≥0∞)⁻¹ * (if σ = permuteList τ π⁻¹ then D τ else 0) :=
    fun σ ↦ by
      split_ifs with h
      · rfl
      · symm
        refine Finset.sum_eq_zero fun π _ ↦ ?_
        split_ifs with hσ
        · exact absurd (by rw [hσ, length_permuteList]) h
        · simp
  simp_rw [hpush]
  have htsum_fin : ∀ (S : Finset (Equiv.Perm (Fin τ.length))),
      (∑' σ : List α, ∑ π ∈ S,
        (Nat.factorial τ.length : ℝ≥0∞)⁻¹ * (if σ = permuteList τ π⁻¹ then D τ else 0)) =
      ∑ π ∈ S, ∑' σ : List α,
        (Nat.factorial τ.length : ℝ≥0∞)⁻¹ * (if σ = permuteList τ π⁻¹ then D τ else 0) := by
    intro S; induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih => simp_rw [Finset.sum_insert ha]; rw [tsum_add, ih]
  rw [htsum_fin]
  have hsingle : ∀ π : Equiv.Perm (Fin τ.length),
      (∑' σ : List α,
        (Nat.factorial τ.length : ℝ≥0∞)⁻¹ * (if σ = permuteList τ π⁻¹ then D τ else 0)) =
      (Nat.factorial τ.length : ℝ≥0∞)⁻¹ * D τ := fun π ↦ by
    rw [ENNReal.tsum_mul_left, tsum_ite_eq]
  simp_rw [hsingle]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc, ENNReal.mul_inv_cancel
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) (ENNReal.natCast_ne_top _), one_mul]

/-- PMF-level form of Lemma 1.1: a permutation-invariant
stream distribution is invariant under random-order resampling. -/
theorem randomOrder_bind_eq {α : Type*} {D : PMF (List α)} (hD : IsPermInvariant D) :
    D.bind randomOrderPMF = D :=
  PMF.ext (randomOrder_bind_apply hD)

/-- Deterministic single-pass streaming algorithm `(S, mdfy, out)` with `S`-bit state space
`Fin S → Bool`, initial state `0^S`, transition `mdfy`, and output map `out`
(`files/01-prelims.tex:15–30`). -/
structure DetStreamAlg (α β : Type*) where
  /-- Working memory `S = ‖ALG‖` measured in bits. -/
  space : ℕ
  /-- State update map `mdfy : α → {0, 1}^S → {0, 1}^S`. -/
  mdfy : α → (Fin space → Bool) → (Fin space → Bool)
  /-- Final output map `out : {0, 1}^S → β`. -/
  out : (Fin space → Bool) → β

/-- Deterministic Boolean-output streaming algorithm (`files/01-prelims.tex:29`). -/
abbrev BoolStreamAlg (α : Type*) := DetStreamAlg α Bool

/-- The all-zero initial state `0^S : Fin S → Bool` (`files/01-prelims.tex:27`). -/
def initBitState (S : ℕ) : Fin S → Bool := fun _ ↦ false

/-- Iterated state transition of a deterministic streaming algorithm starting from state `s`. -/
def DetStreamAlg.runFrom {α β : Type*} (A : DetStreamAlg α β) (s : Fin A.space → Bool)
    (σ : List α) : Fin A.space → Bool :=
  σ.foldl (fun st a ↦ A.mdfy a st) s

@[simp] lemma DetStreamAlg.runFrom_nil {α β : Type*} (A : DetStreamAlg α β)
    (s : Fin A.space → Bool) : A.runFrom s [] = s := by rfl

@[simp] lemma DetStreamAlg.runFrom_cons {α β : Type*} (A : DetStreamAlg α β)
    (s : Fin A.space → Bool) (a : α) (σ : List α) :
    A.runFrom s (a :: σ) = A.runFrom (A.mdfy a s) σ := by rfl

/-- State `ALG(σ, i) ∈ {0, 1}^S` after reading `i` symbols of `σ` (`files/01-prelims.tex:29`). -/
def DetStreamAlg.stateAt {α β : Type*} (A : DetStreamAlg α β) (σ : List α) (i : ℕ) :
    Fin A.space → Bool :=
  A.runFrom (initBitState A.space) (σ.take i)

/-- Final output `ALG(σ)` of a deterministic streaming algorithm (`files/01-prelims.tex:29`). -/
def DetStreamAlg.eval {α β : Type*} (A : DetStreamAlg α β) (σ : List α) : β :=
  A.out (A.runFrom (initBitState A.space) σ)

lemma DetStreamAlg.eval_eq_out {α β : Type*} (A : DetStreamAlg α β) (σ : List α) :
    A.eval σ = A.out (A.runFrom (initBitState A.space) σ) := by rfl

/-- State composition across concatenated streams `σ₁ ++ σ₂`. -/
@[simp]
lemma DetStreamAlg.runFrom_append {α β : Type*} (A : DetStreamAlg α β)
    (s : Fin A.space → Bool) (σ₁ σ₂ : List α) :
    A.runFrom s (σ₁ ++ σ₂) = A.runFrom (A.runFrom s σ₁) σ₂ :=
  List.foldl_append

/-- At step `0`, `A.stateAt σ 0` equals the initial state `0^S`. -/
@[simp]
lemma DetStreamAlg.stateAt_zero {α β : Type*} (A : DetStreamAlg α β) (σ : List α) :
    A.stateAt σ 0 = initBitState A.space := by rfl

/-- Evaluating `A` on `σ₁ ++ σ₂` equals continuing from `A`'s state after `σ₁`. -/
lemma DetStreamAlg.eval_append {α β : Type*} (A : DetStreamAlg α β) (σ₁ σ₂ : List α) :
    A.eval (σ₁ ++ σ₂) = A.out (A.runFrom (A.runFrom (initBitState A.space) σ₁) σ₂) := by
  simp [DetStreamAlg.eval]

/-- Canonical representation of `A : DetStreamAlg α β` as a `Cslib.Streaming.Algorithm` with state
type `Fin A.space → Bool`. -/
def DetStreamAlg.toCslib {α β : Type*} (A : DetStreamAlg α β) :
    Cslib.Streaming.Algorithm (Fin A.space → Bool) α β where
  init := initBitState A.space
  update st a := A.mdfy a st
  output := A.out

/-- `A.toCslib.run` agrees pointwise with `A.eval`. -/
@[simp]
lemma DetStreamAlg.toCslib_run {α β : Type*} (A : DetStreamAlg α β) (σ : List α) :
    A.toCslib.run σ = A.eval σ := by rfl

/-- Every `A : DetStreamAlg α β` satisfies `Cslib.Streaming.Algorithm.SpaceLE m A.space` for all
stream lengths `m`. -/
lemma DetStreamAlg.toCslib_spaceLE {α β : Type*} (A : DetStreamAlg α β) (m : ℕ) :
    A.toCslib.SpaceLE m A.space :=
  Cslib.Streaming.Algorithm.spaceLE_of_card_le (by simp)

/-- Compiles any single-pass `Cslib.Streaming.Algorithm σ α β` satisfying `A.SpaceLE m b` into an
equivalent `b`-bit `DetStreamAlg α β` on all streams of length at most `m`. -/
theorem DetStreamAlg.exists_of_cslib_spaceLE {σ α β : Type*}
    (A : Cslib.Streaming.Algorithm σ α β) {m b : ℕ} (hA : A.SpaceLE m b) :
    ∃ B : DetStreamAlg α β, B.space = b ∧ ∀ s : List α, s.length ≤ m → B.eval s = A.run s := by
  classical
  obtain ⟨enc, henc⟩ := hA
  let e : (Fin b → Bool) ≃ Cslib.BitString b := Equiv.refl (Fin b → Bool)
  let enc0 : Fin b → Bool := e.symm (enc A.init)
  let swap0 : Equiv.Perm (Fin b → Bool) := Equiv.swap (initBitState b) enc0
  let enc' : σ → (Fin b → Bool) := fun q ↦ swap0 (e.symm (enc q))
  have hinit_mem : A.init ∈ A.reachable m :=
    A.state_mem_reachable (s := []) (Nat.zero_le m)
  have henc' : Set.InjOn enc' (A.reachable m) := fun q₁ h₁ q₂ h₂ hEq ↦
    henc h₁ h₂ (e.symm.injective (swap0.injective hEq))
  let dec' : (Fin b → Bool) → σ := fun w ↦
    if h : ∃ q ∈ A.reachable m, enc' q = w then Classical.choose h else A.init
  have hdec' : ∀ {q : σ}, q ∈ A.reachable m → dec' (enc' q) = q := fun {q} hq ↦ by
    have hex : ∃ q' ∈ A.reachable m, enc' q' = enc' q := ⟨q, hq, rfl⟩
    simp only [dec', hex, ↓reduceDIte]
    exact henc' (Classical.choose_spec hex).1 hq (Classical.choose_spec hex).2
  let B : DetStreamAlg α β :=
    { space := b
      mdfy := fun a w ↦ enc' (A.update (dec' w) a)
      out := fun w ↦ A.output (dec' w) }
  refine ⟨B, rfl, fun s hs ↦ ?_⟩
  have hstate : ∀ t : List α, t.length ≤ m →
      B.runFrom (initBitState b) t = enc' (A.state t) := by
    intro t
    induction t using List.reverseRecOn with
    | nil =>
      intro _
      change initBitState b = swap0 enc0
      simp [swap0]
    | append_singleton t a ih =>
      intro htm
      have ht : t.length ≤ m := by simp at htm; omega
      have hreach_t : A.state t ∈ A.reachable m := A.state_mem_reachable ht
      simp only [DetStreamAlg.runFrom, List.foldl_append, List.foldl_cons, List.foldl_nil]
      change B.mdfy a (B.runFrom (initBitState b) t) = enc' (A.state (t ++ [a]))
      rw [ih ht]
      simp only [B, hdec' hreach_t, Cslib.Streaming.Algorithm.state_append,
        Cslib.Streaming.Algorithm.stateFrom_cons, Cslib.Streaming.Algorithm.stateFrom_nil]
  simp only [DetStreamAlg.eval, hstate s hs, B, hdec' (A.state_mem_reachable hs),
    Cslib.Streaming.Algorithm.run]

/-- Randomized single-pass streaming algorithm modeled as a distribution over deterministic
streaming algorithms with uniform space bound `space = ‖𝒜‖` (`files/01-prelims.tex:25–26`). -/
structure RandStreamAlg (α β : Type*) where
  /-- Worst-case working space `‖𝒜‖` in bits over all algorithms in `dist.support`. -/
  space : ℕ
  /-- Distribution over deterministic streaming algorithms. -/
  dist : PMF (DetStreamAlg α β)
  /-- Every deterministic algorithm in the support uses at most `space` bits. -/
  space_le : ∀ A ∈ dist.support, A.space ≤ space

/-- A randomized streaming algorithm `𝒜` computes a partial Boolean function
`f : List α → Option Bool` in the random-order model with probability `p` if on every stream `σ`
in `dom(f)`, `𝒜` outputs `f(σ)` with probability at least `p` over both its internal randomness and
a uniformly random stream permutation (`files/01-prelims.tex:31–34`). -/
@[expose]
def ComputesInRandomOrder {α : Type*} (𝒜 : RandStreamAlg α Bool)
    (f : List α → Option Bool) (p : ℝ) : Prop :=
  ∀ (σ : List α) (b : Bool), f σ = some b →
    p ≤ ((𝒜.dist.bind fun A ↦ (randomOrderPMF σ).map A.eval) b).toReal

/-- Acceptance probability `Pr_{σ ~ D}[A(σ) = true]` in the worst-case streaming model
(`files/01-prelims.tex:42`). -/
def acceptProbWorst {α : Type*} (A : BoolStreamAlg α) (D : PMF (List α)) : ℝ :=
  ((D.map A.eval) true).toReal

/-- Acceptance probability `Pr_{σ ~ D, π ~ S_{|σ|}}[A(π(σ)) = true]` in the random-order streaming
model (`files/01-prelims.tex:38`). -/
def acceptProbRandOrder {α : Type*} (A : BoolStreamAlg α) (D : PMF (List α)) : ℝ :=
  (((D.bind randomOrderPMF).map A.eval) true).toReal

/-- Deterministic worst-case streaming distinguishability with advantage `δ`
(`files/01-prelims.tex:40–43`). -/
def DistinguishesWorst {α : Type*} (A : BoolStreamAlg α) (Y N : PMF (List α)) (δ : ℝ) : Prop :=
  δ ≤ |acceptProbWorst A Y - acceptProbWorst A N|

/-- Deterministic random-order streaming distinguishability with advantage `δ`
(`files/01-prelims.tex:36–39`). -/
def DistinguishesRandOrder {α : Type*} (A : BoolStreamAlg α) (Y N : PMF (List α)) (δ : ℝ) : Prop :=
  δ ≤ |acceptProbRandOrder A Y - acceptProbRandOrder A N|

lemma acceptProbWorst_eq {α : Type*} (A : BoolStreamAlg α) (D : PMF (List α)) :
    acceptProbWorst A D = ((D.map A.eval) true).toReal := by rfl

lemma acceptProbRandOrder_eq {α : Type*} (A : BoolStreamAlg α) (D : PMF (List α)) :
    acceptProbRandOrder A D = (((D.bind randomOrderPMF).map A.eval) true).toReal := by rfl

lemma distinguishesRandOrder_iff {α : Type*} (A : BoolStreamAlg α) (Y N : PMF (List α)) (δ : ℝ) :
    DistinguishesRandOrder A Y N δ ↔ δ ≤ |acceptProbRandOrder A Y - acceptProbRandOrder A N| := by
  rfl

/-- **Corollary 1.2** (`\label{cor:random-to-worst-case}`, `files/01-prelims.tex:63–66`): when both
`Y` and `N` are permutation-invariant, random-order and worst-case streaming distinguishability with
advantage `δ ≥ 0` are equivalent. -/
theorem distinguishesRandOrder_iff_worst {α : Type*} {Y N : PMF (List α)}
    (hY : IsPermInvariant Y) (hN : IsPermInvariant N) (A : BoolStreamAlg α) {δ : ℝ}
    (_hδ : 0 ≤ δ) :
    DistinguishesRandOrder A Y N δ ↔ DistinguishesWorst A Y N δ := by
  simp only [DistinguishesRandOrder, DistinguishesWorst, acceptProbRandOrder, acceptProbWorst,
    randomOrder_bind_eq hY, randomOrder_bind_eq hN]

private lemma pmf_bool_false_toReal (P : PMF Bool) :
    (P false).toReal = 1 - (P true).toReal := by
  have hsum : P true + P false = 1 := by
    have h := P.tsum_coe
    rw [tsum_fintype] at h
    simpa [add_comm] using h
  have hreal := congrArg ENNReal.toReal hsum
  rw [ENNReal.toReal_add (P.apply_ne_top _) (P.apply_ne_top _), ENNReal.toReal_one] at hreal
  linarith

private lemma accept_bind_swap {α : Type*} (μ : PMF (BoolStreamAlg α)) (D : PMF (List α))
    (b : Bool) :
    (∑' A : BoolStreamAlg α, μ A * (((D.bind randomOrderPMF).map A.eval) b)) =
      ∑' σ : List α, D σ * ((μ.bind fun A ↦ (randomOrderPMF σ).map A.eval) b) := by
  simp_rw [PMF.map_bind, PMF.bind_apply, ← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  refine tsum_congr fun σ ↦ tsum_congr fun A ↦ ?_
  rw [← mul_assoc, mul_comm (μ A) (D σ), mul_assoc]

/-- **Fact 1.3** (`\label{fact:comp-to-dist}`, `files/01-prelims.tex:69–72`): if a randomized
streaming algorithm `𝒜` computes a partial Boolean function `f` in random order with probability
`p > 0`, then for any distributions `Y` supported on `f⁻¹(1)` and `N` supported on `f⁻¹(0)` there
exists a deterministic streaming algorithm `A` with `A.space ≤ 𝒜.space` distinguishing `Y` and `N`
in random order with advantage `2 * (p - 1 / 2)`. -/
theorem exists_det_distinguisher_of_computesInRandomOrder {α : Type*}
    {𝒜 : RandStreamAlg α Bool} {f : List α → Option Bool} {p : ℝ} (hp : 0 < p)
    (hcomp : ComputesInRandomOrder 𝒜 f p) (Y N : PMF (List α))
    (hY : ∀ σ ∈ Y.support, f σ = some true) (hN : ∀ σ ∈ N.support, f σ = some false) :
    ∃ A : BoolStreamAlg α, A.space ≤ 𝒜.space ∧
      DistinguishesRandOrder A Y N (2 * (p - 1 / 2)) := by
  by_cases hp_half : p ≤ 1 / 2
  · obtain ⟨A, hA⟩ := 𝒜.dist.support_nonempty
    exact ⟨A, 𝒜.space_le A hA, (by linarith : 2 * (p - 1 / 2) ≤ 0).trans (abs_nonneg _)⟩
  push Not at hp_half
  have hY_ge : ENNReal.ofReal p ≤
      ∑' A : BoolStreamAlg α, 𝒜.dist A * (((Y.bind randomOrderPMF).map A.eval) true) := by
    rw [accept_bind_swap]
    calc ENNReal.ofReal p
        = (∑' σ : List α, Y σ) * ENNReal.ofReal p := by rw [Y.tsum_coe, one_mul]
      _ = ∑' σ : List α, Y σ * ENNReal.ofReal p := ENNReal.tsum_mul_right.symm
      _ ≤ ∑' σ : List α, Y σ * ((𝒜.dist.bind fun A ↦ (randomOrderPMF σ).map A.eval) true) := by
        refine tsum_le_tsum fun σ ↦ ?_
        by_cases hσ : σ ∈ Y.support
        · refine mul_le_mul_right (ENNReal.ofReal_le_of_le_toReal (hcomp σ true (hY σ hσ))) _
        · rw [PMF.mem_support_iff, not_not] at hσ; simp [hσ]
  have hN_ge : ENNReal.ofReal p ≤
      ∑' A : BoolStreamAlg α, 𝒜.dist A * (((N.bind randomOrderPMF).map A.eval) false) := by
    rw [accept_bind_swap]
    calc ENNReal.ofReal p
        = (∑' σ : List α, N σ) * ENNReal.ofReal p := by rw [N.tsum_coe, one_mul]
      _ = ∑' σ : List α, N σ * ENNReal.ofReal p := ENNReal.tsum_mul_right.symm
      _ ≤ ∑' σ : List α, N σ * ((𝒜.dist.bind fun A ↦ (randomOrderPMF σ).map A.eval) false) := by
        refine tsum_le_tsum fun σ ↦ ?_
        by_cases hσ : σ ∈ N.support
        · refine mul_le_mul_right (ENNReal.ofReal_le_of_le_toReal (hcomp σ false (hN σ hσ))) _
        · rw [PMF.mem_support_iff, not_not] at hσ; simp [hσ]
  by_contra! hno
  have hlt_all : ∀ A ∈ 𝒜.dist.support,
      (((Y.bind randomOrderPMF).map A.eval) true) +
        (((N.bind randomOrderPMF).map A.eval) false) < ENNReal.ofReal (2 * p) := fun A hA ↦ by
    have hdiff : acceptProbRandOrder A Y - acceptProbRandOrder A N < 2 * (p - 1 / 2) :=
      (le_abs_self _).trans_lt (lt_of_not_ge (hno A (𝒜.space_le A hA)))
    let pY := ((Y.bind randomOrderPMF).map A.eval) true
    let qN := ((N.bind randomOrderPMF).map A.eval) false
    have hqN : qN.toReal = 1 - acceptProbRandOrder A N :=
      pmf_bool_false_toReal ((N.bind randomOrderPMF).map A.eval)
    have hsum_lt : (pY + qN).toReal < 2 * p := by
      rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _), hqN]
      change acceptProbRandOrder A Y + (1 - acceptProbRandOrder A N) < 2 * p
      linarith
    exact (ENNReal.toReal_lt_toReal
      (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩)
      ENNReal.ofReal_ne_top).mp (by rwa [ENNReal.toReal_ofReal (by linarith)])
  obtain ⟨A₀, hA₀⟩ := 𝒜.dist.support_nonempty
  have hsum_le :
      (∑' A : BoolStreamAlg α,
        𝒜.dist A * ((((Y.bind randomOrderPMF).map A.eval) true) +
          (((N.bind randomOrderPMF).map A.eval) false))) <
      ∑' A : BoolStreamAlg α, 𝒜.dist A * ENNReal.ofReal (2 * p) := by
    have hle : ∀ A : BoolStreamAlg α,
        𝒜.dist A * ((((Y.bind randomOrderPMF).map A.eval) true) +
          (((N.bind randomOrderPMF).map A.eval) false)) ≤
        𝒜.dist A * ENNReal.ofReal (2 * p) := fun A ↦ by
      by_cases hA : A ∈ 𝒜.dist.support
      · exact mul_le_mul_right (hlt_all A hA).le _
      · rw [PMF.mem_support_iff, not_not] at hA; simp [hA]
    have hne_top : (∑' A, 𝒜.dist A * ENNReal.ofReal (2 * p)) ≠ ⊤ := by
      rw [ENNReal.tsum_mul_right, 𝒜.dist.tsum_coe, one_mul]
      exact ENNReal.ofReal_ne_top
    have hsumm : Summable fun A ↦
        (𝒜.dist A * ((((Y.bind randomOrderPMF).map A.eval) true) +
          (((N.bind randomOrderPMF).map A.eval) false))).toReal :=
      ENNReal.summable_toReal (ne_top_of_le_ne_top hne_top (tsum_le_tsum hle))
    have hsumm2 : Summable fun A ↦ (𝒜.dist A * ENNReal.ofReal (2 * p)).toReal :=
      ENNReal.summable_toReal hne_top
    have hstrict : (𝒜.dist A₀ * ((((Y.bind randomOrderPMF).map A₀.eval) true) +
          (((N.bind randomOrderPMF).map A₀.eval) false))).toReal <
        (𝒜.dist A₀ * ENNReal.ofReal (2 * p)).toReal := by
      refine (ENNReal.toReal_lt_toReal ?_ ?_).mpr ?_
      · exact ENNReal.mul_ne_top (𝒜.dist.apply_ne_top _)
          (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩)
      · exact ENNReal.mul_ne_top (𝒜.dist.apply_ne_top _) ENNReal.ofReal_ne_top
      · rw [mul_comm (𝒜.dist A₀), mul_comm (𝒜.dist A₀)]
        exact ENNReal.mul_lt_mul_left hA₀ (𝒜.dist.apply_ne_top A₀) (hlt_all A₀ hA₀)
    have hreal_lt :
        (∑' A, (𝒜.dist A * ((((Y.bind randomOrderPMF).map A.eval) true) +
          (((N.bind randomOrderPMF).map A.eval) false))).toReal) <
        ∑' A, (𝒜.dist A * ENNReal.ofReal (2 * p)).toReal :=
      hsumm.tsum_lt_tsum (i := A₀)
        (fun A ↦ ENNReal.toReal_mono
          (ENNReal.mul_ne_top (𝒜.dist.apply_ne_top _) ENNReal.ofReal_ne_top) (hle A))
        hstrict hsumm2
    rw [← ENNReal.tsum_toReal_eq (fun A ↦ ne_top_of_le_ne_top
        (ENNReal.mul_ne_top (𝒜.dist.apply_ne_top _) ENNReal.ofReal_ne_top) (hle A)),
      ← ENNReal.tsum_toReal_eq (fun A ↦
        ENNReal.mul_ne_top (𝒜.dist.apply_ne_top _) ENNReal.ofReal_ne_top)] at hreal_lt
    exact (ENNReal.toReal_lt_toReal
      (ne_top_of_le_ne_top hne_top (tsum_le_tsum hle)) hne_top).mp hreal_lt
  have hge2 : ENNReal.ofReal (2 * p) ≤
      ∑' A : BoolStreamAlg α,
        𝒜.dist A * ((((Y.bind randomOrderPMF).map A.eval) true) +
          (((N.bind randomOrderPMF).map A.eval) false)) := by
    calc ENNReal.ofReal (2 * p)
        = ENNReal.ofReal p + ENNReal.ofReal p := by
          rw [two_mul, ENNReal.ofReal_add hp.le hp.le]
      _ ≤ _ := by
          simp_rw [mul_add, tsum_add]
          exact add_le_add hY_ge hN_ge
  rw [ENNReal.tsum_mul_right, 𝒜.dist.tsum_coe, one_mul] at hsum_le
  exact (not_le_of_gt hsum_le) hge2

/-- On a finite sample space, `(D.toOuterMeasure {ω | P ω}).toReal` equals the sum of
`(D ω).toReal` over `Finset.univ.filter P`. -/
lemma pmf_toOuterMeasure_eq_sum_filter {Ω : Type*} [Fintype Ω] (D : PMF Ω)
    (P : Ω → Prop) [DecidablePred P] :
    (D.toOuterMeasure {ω | P ω}).toReal =
      ∑ ω ∈ Finset.univ.filter P, (D ω).toReal := by
  rw [PMF.toOuterMeasure_apply, tsum_fintype,
    ENNReal.toReal_sum fun ω _ ↦ by by_cases h : P ω <;> simp [h, D.apply_ne_top ω],
    Finset.sum_filter]
  exact Finset.sum_congr rfl fun ω _ ↦ by by_cases h : P ω <;> simp [h]

end StreamingModel

end Papers.arxiv_2207_07158
