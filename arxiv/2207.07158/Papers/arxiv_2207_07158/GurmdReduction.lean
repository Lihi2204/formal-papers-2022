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
public import Papers.arxiv_2207_07158.Analytics
public import Papers.arxiv_2207_07158.HypergraphCycles
public import Papers.arxiv_2207_07158.Models

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Generalized Uniform RMD and Reduction to Random-Order `Max-CSP(ℱ)`

This module formalizes Section 3 (`files/03-gurmd.tex`) of Saxena, Singer, Sudan, and Velusamy,
*"Streaming complexity of CSPs with randomly ordered constraints"* (`arXiv:2207.07158`), under
standard Lean axioms:

- **Generalized Uniform Randomized Mask Detection (`GURMD`)**:
  Definition 3.1 (`\label{def:gurmd}`, `gurmdJointHybridPMF`, `gurmdCommYesPMF`, `gurmdCommNoPMF`,
  `gurmdStreamHybridPMF`, `gurmdStreamYesPMF`, `gurmdStreamNoPMF`) and Definition 3.2
  (`\label{def:arb-well}`, `CanSolveGURMDNontrivially`).
- **Stream cleaning & `Max-CSP(ℱ)` concentration**: `cleanStream`, `yesCSPPMF`, `noCSPPMF`,
  permutation invariance, Claim 3.5 (`\label{claim:yes}`, `cspVal_eq_one_of_mem_yesCSP`),
  Claim 3.6 (`\label{claim:no-helper}`, `noCSP_single_constraint_prob_le`), and Claim 3.7
  (`\label{claim:no}`, `noCSP_val_gt_prob_le`).
- **Hybrid streaming-to-communication reduction**: Algorithm 5 (`\label{algo:pi}`,
  `gurmdReductionProto`), Lemma 3.8 (`\label{lemma:reduction-lb}`,
  `gurmd_protocol_concat_eq_hybrid`),
  and Theorem 3.4 (`\label{thm:reduction-lb}`, `approxResistant_of_not_canSolveGURMD`).
-/

public section
noncomputable section

namespace Papers.arxiv_2207_07158

open scoped Cslib.Probability.PMF

open scoped BigOperators Cslib.Probability.PMF ENNReal NNReal

/-! ### Section 3.1: Definition of the `GURMD` Problem -/

section GurmdDefinitions

/-- Finite-index independent product distribution `∏_{i : Fin m} P i` on `Fin m → α` (requiring no
`Fintype α` assumption, so it applies directly to finite-support distributions over
`↥ℱ × Δ_unif(ℤ_q^k)`). -/
def pmfPi {α : Type*} : ∀ {m : ℕ}, (Fin m → PMF α) → PMF (Fin m → α)
  | 0, _ => PMF.pure Fin.elim0
  | _ + 1, P => (P 0).bind fun a ↦ (pmfPi (Fin.tail P)).map (Fin.cons a)

lemma pmfPi_succ_eq {α : Type*} {m : ℕ} (P : Fin (m + 1) → PMF α) :
    pmfPi P = (P 0).bind fun a ↦ (pmfPi (Fin.tail P)).map (Fin.cons a) := by rfl

/-- Pointwise evaluation `(pmfPi P) f = ∏ i, P i (f i)`. -/
@[simp]
lemma pmfPi_apply {α : Type*} : ∀ {m : ℕ} (P : Fin m → PMF α) (f : Fin m → α),
    pmfPi P f = ∏ i : Fin m, P i (f i)
  | 0, _, f => by
    have : f = Fin.elim0 := funext fun i ↦ Fin.elim0 i
    simp [pmfPi, this]
  | m + 1, P, f => by
    rw [pmfPi, PMF.bind_apply, Fin.prod_univ_succ, tsum_eq_single (f 0)]
    · congr 1
      rw [PMF.map_apply, tsum_eq_single (Fin.tail f)]
      · have hcons : Fin.cons (f 0) (Fin.tail f) = f := Fin.cons_self_tail f
        simp [hcons, pmfPi_apply, Fin.tail]
      · intro g hgf
        have hne : f ≠ Fin.cons (f 0) g := fun h ↦
          hgf (by simpa [Fin.tail_cons] using (congrArg Fin.tail h).symm)
        simp [hne]
    · intro a ha
      have hz : ((pmfPi (Fin.tail P)).map (Fin.cons a)) f = 0 := by
        rw [PMF.map_apply]; convert tsum_zero with g
        have hne : f ≠ Fin.cons a g := fun h ↦ ha (by simpa using (congrArg (· 0) h).symm)
        simp [hne]
      rw [hz, mul_zero]

/-- Membership in `(pmfPi P).support` holds iff every coordinate lies in `(P i).support`. -/
lemma mem_support_pmfPi {α : Type*} {m : ℕ} (P : Fin m → PMF α) (f : Fin m → α) :
    f ∈ (pmfPi P).support ↔ ∀ i : Fin m, f i ∈ (P i).support := by
  simp [PMF.mem_support_iff, pmfPi_apply, Finset.prod_eq_zero_iff]

/-- Concatenation law for `pmfPi` along `Fin (m₁ + m₂)`. -/
lemma pmfPi_append {α : Type*} {m₁ m₂ : ℕ} (P₁ : Fin m₁ → PMF α) (P₂ : Fin m₂ → PMF α) :
    ((pmfPi P₁).bind fun f₁ ↦ (pmfPi P₂).map fun f₂ ↦ Fin.append f₁ f₂) =
      pmfPi (Fin.append P₁ P₂) := by
  ext f
  rw [PMF.bind_apply, pmfPi_apply]
  let f₁ : Fin m₁ → α := fun i ↦ f (Fin.castAdd m₂ i)
  let f₂ : Fin m₂ → α := fun j ↦ f (Fin.natAdd m₁ j)
  have happ : Fin.append f₁ f₂ = f := funext fun idx ↦ by
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx
    · simp [Fin.append_left, f₁]
    · simp [Fin.append_right, f₂]
  rw [tsum_eq_single f₁]
  · rw [PMF.map_apply, tsum_eq_single f₂]
    · simp only [happ, ↓reduceIte, pmfPi_apply, Fin.prod_univ_add, Fin.append_left,
        Fin.append_right, f₁, f₂]
    · intro g₂ hg₂
      have hne : f ≠ Fin.append f₁ g₂ := fun h ↦ hg₂ <| funext fun j ↦ by
        have := congrFun h (Fin.natAdd m₁ j); simpa [Fin.append_right, f₂] using this.symm
      simp [hne]
  · intro g₁ hg₁
    have hz : ((pmfPi P₂).map (Fin.append g₁)) f = 0 := by
      rw [PMF.map_apply]; convert tsum_zero with g₂
      have hne : f ≠ Fin.append g₁ g₂ := fun h ↦ hg₁ <| funext fun i ↦ by
        have := congrFun h (Fin.castAdd m₂ i); simpa [Fin.append_left, f₁] using this.symm
      simp [hne]
    rw [hz, mul_zero]

/-- Coordinatewise `map` commutes with `pmfPi`. -/
lemma pmfPi_map {α β : Type*} {m : ℕ} (P : Fin m → PMF α) (g : α → β) :
    (pmfPi P).map (fun f i ↦ g (f i)) = pmfPi (fun i ↦ (P i).map g) := by
  induction m with
  | zero =>
    ext h
    have hh : h = Fin.elim0 := funext fun i ↦ Fin.elim0 i
    subst hh
    simp [pmfPi, show (fun i : Fin 0 ↦ g (Fin.elim0 i)) = Fin.elim0 from funext fun i ↦ Fin.elim0 i]
  | succ m ih =>
    simp only [pmfPi, PMF.map_bind, PMF.map_comp]
    have htf : Fin.tail (fun i ↦ (P i).map g) = fun i ↦ (Fin.tail P i).map g := rfl
    rw [htf, ← ih (Fin.tail P)]
    simp only [PMF.bind_map, PMF.map_comp]
    refine congrArg (PMF.bind (P 0)) (funext fun a ↦ ?_)
    dsimp only [Function.comp_def]
    congr 1; funext f i
    exact Fin.cases rfl (fun _ ↦ rfl) i

/-- Bob's input `(M, z, D)` in the communication version of `GURMD_{ℱ, D_Y, α}(n)` with `m`
hyperedges (`files/03-gurmd.tex:27`). -/
abbrev BobInput (q k n m : ℕ) (ℱ : Set (CSPPred q k)) : Type :=
  KHypergraph k n m × (Fin m → Fin k → ZMod q) × (Fin m → ↥ℱ × OneWiseUnifPMF q k)

/-- Single stream symbol `(f_i, M_i, z(i))` in the streaming version of `GURMD_{ℱ, D_Y, α}(n)`
(`files/03-gurmd.tex:28`). -/
abbrev GurmdSymbol (q k n : ℕ) (ℱ : Set (CSPPred q k)) : Type :=
  ↥ℱ × KHyperedge k n × (Fin k → ZMod q)

/-- Single-coordinate triple `(M_i, z(i), (f_i, D_i))` sampled in Definition 3.1(1b)–(1e) given
`xStar : Fin n → ZMod q` and Boolean flag `useYes` (`true` for `i < t`, sampling `b(i) ~ D_i`;
`false` for `i ≥ t`, sampling `b(i) ~ Unif(ℤ_q^k)`). -/
def gurmdStepPMF {q k n : ℕ} [NeZero q] {ℱ : Set (CSPPred q k)} (hkn : k ≤ n)
    (DY : PMF (↥ℱ × OneWiseUnifPMF q k)) (xStar : Fin n → ZMod q) (useYes : Bool) :
    PMF (KHyperedge k n × (Fin k → ZMod q) × (↥ℱ × OneWiseUnifPMF q k)) :=
  let : Nonempty (KHyperedge k n) := ⟨Fin.castLEEmb hkn⟩
  (Cslib.Probability.PMF.uniformOfFintype (KHyperedge k n)).bind fun Mi ↦
    DY.bind fun p ↦
      let bDist : PMF (Fin k → ZMod q) :=
        if useYes then p.2.1 else Cslib.Probability.PMF.uniformOfFintype (Fin k → ZMod q)
      bDist.map fun bi ↦ (Mi, applyVars Mi xStar - bi, p)

/-- In the NO branch (`useYes = false`), subtracting a uniform `b(i) ∈ ℤ_q^k` makes
`z(i) = M_i x* - b(i)` uniform on `ℤ_q^k` and completely independent of `x*`
(`files/03-gurmd.tex:152, 259`). -/
lemma gurmdStepPMF_false_eq {q k n : ℕ} [NeZero q] {ℱ : Set (CSPPred q k)} (hkn : k ≤ n)
    (DY : PMF (↥ℱ × OneWiseUnifPMF q k)) (xStar : Fin n → ZMod q) :
    gurmdStepPMF hkn DY xStar false =
      (let : Nonempty (KHyperedge k n) := ⟨Fin.castLEEmb hkn⟩
       (Cslib.Probability.PMF.uniformOfFintype (KHyperedge k n)).bind fun Mi ↦
         DY.bind fun p ↦
           (Cslib.Probability.PMF.uniformOfFintype (Fin k → ZMod q)).map fun zi ↦ (Mi, zi, p)) := by
  classical
  let : Nonempty (KHyperedge k n) := ⟨Fin.castLEEmb hkn⟩
  unfold gurmdStepPMF
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine congrArg (PMF.bind _) (funext fun Mi ↦ congrArg (PMF.bind DY) (funext fun p ↦ ?_))
  ext ⟨M', z', p'⟩
  simp only [PMF.map_apply, tsum_fintype, Cslib.Probability.PMF.uniformOfFintype_apply]
  refine Fintype.sum_equiv (Equiv.subLeft (applyVars Mi xStar)) _ _ fun b ↦ ?_
  simp [Equiv.subLeft_apply]

/-- Unpack a coordinate tuple of `(M_i, z_i, (f_i, D_i))` triples into `BobInput q k n m ℱ`. -/
def packBobInput {q k n m : ℕ} {ℱ : Set (CSPPred q k)}
    (v : Fin m → KHyperedge k n × (Fin k → ZMod q) × (↥ℱ × OneWiseUnifPMF q k)) :
    BobInput q k n m ℱ :=
  (fun i ↦ (v i).1, fun i ↦ (v i).2.1, fun i ↦ (v i).2.2)

/-- Convert Bob's input `(M, z, D)` into the corresponding length-`m` stream
`[(f_0, M_0, z_0), ..., (f_{m-1}, M_{m-1}, z_{m-1})]` (`files/03-gurmd.tex:28, 217`). -/
def bobToStream {q k n m : ℕ} {ℱ : Set (CSPPred q k)}
    (B : BobInput q k n m ℱ) : List (GurmdSymbol q k n ℱ) :=
  List.ofFn fun i : Fin m ↦ ((B.2.2 i).1, B.1 i, B.2.1 i)

/-- **Definition 3.1 (Communication / joint hybrid `ℋ_{ℱ, D_Y}(n, m, t)`)** (`\label{def:gurmd}`,
`files/03-gurmd.tex:13–32`): samples `x* ~ Unif(ℤ_q^n)` and `m` conditionally independent triples
`(M_i, z(i), (f_i, D_i))`, using the YES mask `b(i) ~ D_i` for the first `t` coordinates (`i < t`)
and the NO mask `b(i) ~ Unif(ℤ_q^k)` for the remaining coordinates (`i ≥ t`). Setting
`m = ⌊α * n⌋₊` yields `ℋ_{ℱ, D_Y, α}(n, t)`. -/
def gurmdJointHybridPMF {q k n : ℕ} [NeZero q] {ℱ : Set (CSPPred q k)} (hkn : k ≤ n)
    (DY : PMF (↥ℱ × OneWiseUnifPMF q k)) (m t : ℕ) :
    PMF ((Fin n → ZMod q) × BobInput q k n m ℱ) :=
  (Cslib.Probability.PMF.uniformOfFintype (Fin n → ZMod q)).bind fun xStar ↦
    (pmfPi fun i : Fin m ↦ gurmdStepPMF hkn DY xStar (decide (i.val < t))).map fun v ↦
      (xStar, packBobInput v)

/-- Communication YES distribution `𝒴 = ℋ_{ℱ, D_Y, α}(n, ⌊α n⌋₊)` (`files/03-gurmd.tex:31`). -/
def gurmdCommYesPMF {q k n : ℕ} [NeZero q] {ℱ : Set (CSPPred q k)} (hkn : k ≤ n)
    (DY : PMF (↥ℱ × OneWiseUnifPMF q k)) (α : ℝ) :
    PMF ((Fin n → ZMod q) × BobInput q k n ⌊α * (n : ℝ)⌋₊ ℱ) :=
  gurmdJointHybridPMF hkn DY ⌊α * (n : ℝ)⌋₊ ⌊α * (n : ℝ)⌋₊

/-- Communication NO distribution `𝒩 = ℋ_{ℱ, D_Y, α}(n, 0)` (`files/03-gurmd.tex:31`). -/
def gurmdCommNoPMF {q k n : ℕ} [NeZero q] {ℱ : Set (CSPPred q k)} (hkn : k ≤ n)
    (DY : PMF (↥ℱ × OneWiseUnifPMF q k)) (α : ℝ) :
    PMF ((Fin n → ZMod q) × BobInput q k n ⌊α * (n : ℝ)⌋₊ ℱ) :=
  gurmdJointHybridPMF hkn DY ⌊α * (n : ℝ)⌋₊ 0

/-- **Definition 3.1 (Streaming hybrid `ℋ^stream_{ℱ, D_Y}(n, m, t)`)** (`\label{def:gurmd}`,
`files/03-gurmd.tex:28–32`): outputs the length-`m` stream `(f_i, M_i, z(i))_{i < m}`. -/
def gurmdStreamHybridPMF {q k n : ℕ} [NeZero q] {ℱ : Set (CSPPred q k)} (hkn : k ≤ n)
    (DY : PMF (↥ℱ × OneWiseUnifPMF q k)) (m t : ℕ) :
    PMF (List (GurmdSymbol q k n ℱ)) :=
  (gurmdJointHybridPMF hkn DY m t).map fun Φ ↦ bobToStream Φ.2

/-- Streaming YES distribution `𝒴^stream` of length `m` (`files/03-gurmd.tex:31, 88`). -/
def gurmdStreamYesPMF {q k n : ℕ} [NeZero q] {ℱ : Set (CSPPred q k)} (hkn : k ≤ n)
    (DY : PMF (↥ℱ × OneWiseUnifPMF q k)) (m : ℕ) :
    PMF (List (GurmdSymbol q k n ℱ)) :=
  gurmdStreamHybridPMF hkn DY m m

/-- Streaming NO distribution `𝒩^stream` of length `m` (`files/03-gurmd.tex:31, 88`). -/
def gurmdStreamNoPMF {q k n : ℕ} [NeZero q] {ℱ : Set (CSPPred q k)} (hkn : k ≤ n)
    (DY : PMF (↥ℱ × OneWiseUnifPMF q k)) (m : ℕ) :
    PMF (List (GurmdSymbol q k n ℱ)) :=
  gurmdStreamHybridPMF hkn DY m 0

/-- Direct i.i.d. characterization of `gurmdStreamNoPMF`: each symbol `(f_i, M_i, z_i)` is drawn
independently with `f_i ~ DY.fst`, `M_i ~ Unif(KHyperedge k n)`, and `z_i ~ Unif(ℤ_q^k)`. -/
def noSymbolPMF {q k n : ℕ} [NeZero q] {ℱ : Set (CSPPred q k)} (hkn : k ≤ n)
    (DY : PMF (↥ℱ × OneWiseUnifPMF q k)) : PMF (GurmdSymbol q k n ℱ) :=
  let : Nonempty (KHyperedge k n) := ⟨Fin.castLEEmb hkn⟩
  (DY.map Prod.fst).bind fun f ↦
    (Cslib.Probability.PMF.uniformOfFintype (KHyperedge k n)).bind fun Mi ↦
      (Cslib.Probability.PMF.uniformOfFintype (Fin k → ZMod q)).map fun zi ↦ (f, Mi, zi)

lemma gurmdStreamNoPMF_eq_iid {q k n : ℕ} [NeZero q] {ℱ : Set (CSPPred q k)} (hkn : k ≤ n)
    (DY : PMF (↥ℱ × OneWiseUnifPMF q k)) (m : ℕ) :
    gurmdStreamNoPMF hkn DY m =
      (pmfPi fun _ : Fin m ↦ noSymbolPMF hkn DY).map List.ofFn := by
  let : Nonempty (KHyperedge k n) := ⟨Fin.castLEEmb hkn⟩
  have hstep : ∀ xStar : Fin n → ZMod q,
      (gurmdStepPMF hkn DY xStar false).map (fun r ↦ (r.2.2.1, r.1, r.2.1)) =
        noSymbolPMF hkn DY := fun xStar ↦ by
    rw [gurmdStepPMF_false_eq, noSymbolPMF, PMF.bind_map, PMF.map_bind]
    symm; dsimp only [Function.comp_def]; rw [PMF.bind_comm]
    refine congrArg (PMF.bind _) (funext fun Mi ↦ ?_)
    simp only [PMF.map_bind, PMF.map_comp]
    rfl
  unfold gurmdStreamNoPMF gurmdStreamHybridPMF gurmdJointHybridPMF
  simp only [Nat.not_lt_zero, decide_false, PMF.map_bind, PMF.map_comp]
  have hconst : ∀ xStar : Fin n → ZMod q,
      (pmfPi fun _ : Fin m ↦ gurmdStepPMF hkn DY xStar false).map
        ((fun Φ : (Fin n → ZMod q) × BobInput q k n m ℱ ↦ bobToStream Φ.2) ∘
          fun v ↦ (xStar, packBobInput v)) =
      (pmfPi fun _ : Fin m ↦ noSymbolPMF hkn DY).map List.ofFn := fun xStar ↦ by
    rw [← hstep xStar, ← pmfPi_map, PMF.map_comp]
    rfl
  simp_rw [hconst, PMF.bind_const]

/-- **Definition 3.2 (Solving `GURMD` with non-trivial advantage)** (`\label{def:arb-well}`,
`files/03-gurmd.tex:41–44`): `(ℱ, D_Y)` (for finite-support `D_Y ∈ Δ(ℱ × Δ_unif(ℤ_q^k))`) can be
solved with non-trivial advantage using `o(s)` one-way communication if there exists `δ > 0` such
that for all `α ∈ (0, 1)` (the parameter domain of `𝒢_{k, α}(n)`, `files/01-prelims.tex:202`) and
all `τ > 0`, there exist infinitely many `n ≥ k` admitting a randomized one-way protocol `Π` with
`‖Π‖ ≤ τ * s(n)` solving `GURMD_{ℱ, D_Y, α}(n)` with advantage `δ * α`. -/
@[expose] def CanSolveGURMDNontrivially {q k : ℕ} [NeZero q] (ℱ : Set (CSPPred q k))
    (DY : PMF (↥ℱ × OneWiseUnifPMF q k)) (s : ℕ → ℝ) : Prop :=
  DY.support.Finite ∧
    ∃ δ : ℝ, 0 < δ ∧
      ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ τ : ℝ, 0 < τ →
        ∀ N₀ : ℕ, ∃ (n : ℕ) (hkn : k ≤ n), N₀ ≤ n ∧
          ∃ proto : RandOneWayProto (Fin n → ZMod q) (BobInput q k n ⌊α * (n : ℝ)⌋₊ ℱ),
            (proto.len : ℝ) ≤ τ * s n ∧
            proto.Solves (gurmdCommYesPMF hkn DY α) (gurmdCommNoPMF hkn DY α) (δ * α)

end GurmdDefinitions

/-! ### Section 3.2: Stream Cleaning, Claims 3.5–3.7, Lemma 3.8, and Theorem 3.4 -/

section ReductionProof

/-- Stream-cleaning map `clean(Ψ)` retaining (in order) those `(f_i, M_i)` with `z(i) = 0^k`
(`files/03-gurmd.tex:90`). -/
def cleanSymbol {q k n : ℕ} {ℱ : Set (CSPPred q k)}
    (sym : GurmdSymbol q k n ℱ) : Option (CSPConstraint q k n ℱ) :=
  if sym.2.2 = 0 then some (sym.1, sym.2.1) else none

/-- Full stream cleaning `clean(Ψ)` (`files/03-gurmd.tex:90`). -/
@[expose] def cleanStream {q k n : ℕ} {ℱ : Set (CSPPred q k)}
    (Ψ : List (GurmdSymbol q k n ℱ)) : CSPInstance q k n ℱ :=
  Ψ.filterMap cleanSymbol

/-- Cleaned YES CSP distribution `𝒴^CSP = clean(𝒴^stream)` (`files/03-gurmd.tex:90`). -/
def yesCSPPMF {q k n : ℕ} [NeZero q] {ℱ : Set (CSPPred q k)} (hkn : k ≤ n)
    (DY : PMF (↥ℱ × OneWiseUnifPMF q k)) (m : ℕ) : PMF (CSPInstance q k n ℱ) :=
  (gurmdStreamYesPMF hkn DY m).map cleanStream

/-- Cleaned NO CSP distribution `𝒩^CSP = clean(𝒩^stream)` (`files/03-gurmd.tex:90`). -/
def noCSPPMF {q k n : ℕ} [NeZero q] {ℱ : Set (CSPPred q k)} (hkn : k ≤ n)
    (DY : PMF (↥ℱ × OneWiseUnifPMF q k)) (m : ℕ) : PMF (CSPInstance q k n ℱ) :=
  (gurmdStreamNoPMF hkn DY m).map cleanStream

lemma noCSPPMF_eq_map {q k n : ℕ} [NeZero q] {ℱ : Set (CSPPred q k)} (hkn : k ≤ n)
    (DY : PMF (↥ℱ × OneWiseUnifPMF q k)) (m : ℕ) :
    noCSPPMF hkn DY m = (gurmdStreamHybridPMF hkn DY m 0).map cleanStream := by rfl

lemma yesCSPPMF_eq_map {q k n : ℕ} [NeZero q] {ℱ : Set (CSPPred q k)} (hkn : k ≤ n)
    (DY : PMF (↥ℱ × OneWiseUnifPMF q k)) (m : ℕ) :
    yesCSPPMF hkn DY m = (gurmdStreamHybridPMF hkn DY m m).map cleanStream := by rfl

lemma gurmdStepPMF_eq_bind {q k n : ℕ} [NeZero q] {ℱ : Set (CSPPred q k)} (hkn : k ≤ n)
    (DY : PMF (↥ℱ × OneWiseUnifPMF q k)) (xStar : Fin n → ZMod q) (useYes : Bool) :
    gurmdStepPMF hkn DY xStar useYes =
      (let _ : Nonempty (KHyperedge k n) := ⟨Fin.castLEEmb hkn⟩
       (Cslib.Probability.PMF.uniformOfFintype (KHyperedge k n)).bind fun Mi ↦
         DY.bind fun p ↦
           (if useYes then p.2.1 else Cslib.Probability.PMF.uniformOfFintype (Fin k → ZMod q)).map
             fun bi ↦
             (Mi, applyVars Mi xStar - bi, p)) := by rfl

lemma gurmdStepPMF_false_map_sym {q k n : ℕ} [NeZero q] {ℱ : Set (CSPPred q k)} (hkn : k ≤ n)
    (DY : PMF (↥ℱ × OneWiseUnifPMF q k)) (xStar : Fin n → ZMod q) :
    (gurmdStepPMF hkn DY xStar false).map (fun r ↦ (r.2.2.1, r.1, r.2.1)) =
      noSymbolPMF hkn DY := by
  let _ : Nonempty (KHyperedge k n) := ⟨Fin.castLEEmb hkn⟩
  rw [gurmdStepPMF_false_eq, noSymbolPMF, PMF.bind_map, PMF.map_bind]
  symm; dsimp only [Function.comp_def]; rw [PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun Mi ↦ ?_)
  simp only [PMF.map_bind, PMF.map_comp]; rfl

lemma bobToStream_packBobInput {q k n m : ℕ} {ℱ : Set (CSPPred q k)}
    (v : Fin m → KHyperedge k n × (Fin k → ZMod q) × (↥ℱ × OneWiseUnifPMF q k)) :
    bobToStream (packBobInput v) = List.ofFn fun i : Fin m ↦ ((v i).2.2.1, (v i).1, (v i).2.1) := by
  rfl

lemma packBobInput_eq_triple {q k n m : ℕ} {ℱ : Set (CSPPred q k)}
    (v : Fin m → KHyperedge k n × (Fin k → ZMod q) × (↥ℱ × OneWiseUnifPMF q k)) :
    packBobInput v = (fun i ↦ (v i).1, fun i ↦ (v i).2.1, fun i ↦ (v i).2.2) := by rfl

lemma gurmdJointHybridPMF_eq_bind {q k n : ℕ} [NeZero q] {ℱ : Set (CSPPred q k)} (hkn : k ≤ n)
    (DY : PMF (↥ℱ × OneWiseUnifPMF q k)) (m t : ℕ) :
    gurmdJointHybridPMF hkn DY m t =
      (Cslib.Probability.PMF.uniformOfFintype (Fin n → ZMod q)).bind fun xStar ↦
        (pmfPi fun i : Fin m ↦ gurmdStepPMF hkn DY xStar (decide (i.val < t))).map fun v ↦
          (xStar, packBobInput v) := by rfl

lemma gurmdStreamHybridPMF_eq_map {q k n : ℕ} [NeZero q] {ℱ : Set (CSPPred q k)} (hkn : k ≤ n)
    (DY : PMF (↥ℱ × OneWiseUnifPMF q k)) (m t : ℕ) :
    gurmdStreamHybridPMF hkn DY m t =
      (gurmdJointHybridPMF hkn DY m t).map fun Φ ↦ bobToStream Φ.2 := by rfl

lemma gurmdCommYesPMF_eq_hybrid {q k n : ℕ} [NeZero q] {ℱ : Set (CSPPred q k)} (hkn : k ≤ n)
    (DY : PMF (↥ℱ × OneWiseUnifPMF q k)) (α : ℝ) :
    gurmdCommYesPMF hkn DY α = gurmdJointHybridPMF hkn DY ⌊α * (n : ℝ)⌋₊ ⌊α * (n : ℝ)⌋₊ := by rfl

lemma gurmdCommNoPMF_eq_hybrid {q k n : ℕ} [NeZero q] {ℱ : Set (CSPPred q k)} (hkn : k ≤ n)
    (DY : PMF (↥ℱ × OneWiseUnifPMF q k)) (α : ℝ) :
    gurmdCommNoPMF hkn DY α = gurmdJointHybridPMF hkn DY ⌊α * (n : ℝ)⌋₊ 0 := by rfl

/-- Filtering an i.i.d. sequence `pmfPi (fun _ : Fin m ↦ P)` via `filterMap g` always yields a
permutation-invariant stream distribution (`files/03-gurmd.tex:181`). -/
private lemma isPermInvariant_iid_filterMap {α β : Type*} (P : PMF α) (g : α → Option β) (m : ℕ) :
    IsPermInvariant ((pmfPi fun _ : Fin m ↦ P).map fun v ↦ (List.ofFn v).filterMap g) := by
  classical
  -- Push forward first along `g` to an i.i.d. tuple `w : Fin m → Option β`, then remove `none`s!
  let Q : PMF (Option β) := P.map g
  have hfactor : ((pmfPi fun _ : Fin m ↦ P).map fun v ↦ (List.ofFn v).filterMap g) =
      (pmfPi fun _ : Fin m ↦ Q).map (fun w ↦ (List.ofFn w).filterMap id) := by
    rw [← pmfPi_map (fun _ : Fin m ↦ P) g, PMF.map_comp]
    congr 1; funext v
    have hmap : List.ofFn (fun i ↦ g (v i)) = (List.ofFn v).map g := by
      simp [← Function.comp_def g v]
    dsimp only [Function.comp_def]; rw [hmap, List.filterMap_map]; rfl
  rw [hfactor]
  -- Explicit formula: probability of `σ` is `∑_{S : powersetCard |σ| univ} Q(none)^{m-|σ|} *
  -- ∏_{r : Fin |σ|} Q(some σ[r])`, which is manifestly invariant under permuting `σ`!
  have hformula : ∀ {d : ℕ} (σ : List β),
      ((pmfPi fun _ : Fin d ↦ Q).map fun w ↦ (List.ofFn w).filterMap id) σ =
        (Nat.choose d σ.length : ℝ≥0∞) * (Q none) ^ (d - σ.length) *
          ∏ r : Fin σ.length, Q (some σ[r]) := by
    intro d; induction d with
    | zero =>
      intro σ; cases σ with
      | nil => simp [pmfPi]
      | cons a tl =>
        rw [PMF.map_apply]; simp
    | succ d ih =>
      intro σ
      rw [pmfPi, PMF.map_bind, PMF.bind_apply]
      have htail_map : ∀ a : Option β,
          (((pmfPi (Fin.tail fun _ : Fin (d + 1) ↦ Q)).map (Fin.cons a)).map
            fun w ↦ (List.ofFn w).filterMap id) =
          ((pmfPi fun _ : Fin d ↦ Q).map fun w ↦ (List.ofFn w).filterMap id).map
            (fun l ↦ match a with | none => l | some b => b :: l) := fun a ↦ by
        simp only [PMF.map_comp]; congr 1; funext w
        cases a <;> simp [List.ofFn_succ]
      simp_rw [htail_map]
      cases σ with
      | nil =>
        rw [tsum_eq_single none]
        · have hmap_id : ∀ D : PMF (List β), D.map (fun l ↦ l) = D := PMF.map_id
          simp only [hmap_id, ih [], List.length_nil, Nat.choose_zero_right, Nat.cast_one, one_mul,
            Nat.sub_zero, Finset.univ_eq_empty, Finset.prod_empty, mul_one, pow_succ']
        · intro a ha; cases a with
          | none => exact absurd rfl ha
          | some b =>
            refine mul_eq_zero.mpr (Or.inr ?_)
            rw [PMF.map_apply]
            convert tsum_zero with l; simp
      | cons b₀ tl =>
        have hmap_id : ∀ D : PMF (List β), D.map (fun l ↦ l) = D := PMF.map_id
        have hcons_apply : ∀ D : PMF (List β),
            (D.map (fun l ↦ b₀ :: l)) (b₀ :: tl) = D tl := fun D ↦ by
          rw [PMF.map_apply, tsum_eq_single tl]
          · simp
          · intro l hl; simp [hl.symm]
        rw [tsum_eq_add_tsum_ite none, tsum_eq_single (some b₀) (fun a ha ↦ by
          split_ifs with hn
          · rfl
          · cases a with
            | none => exact absurd rfl hn
            | some b =>
              have hne : b₀ ≠ b := fun h ↦ ha (h ▸ rfl)
              refine mul_eq_zero.mpr (Or.inr ?_)
              rw [PMF.map_apply]
              convert tsum_zero with l; simp [hne])]
        simp only [reduceCtorEq, ↓reduceIte, hmap_id, hcons_apply, ih (b₀ :: tl), ih tl,
          List.length_cons, Nat.succ_sub_succ_eq_sub, Nat.choose_succ_succ d tl.length,
          Nat.cast_add]
        have hprod : (∏ r : Fin (tl.length + 1), Q (some (b₀ :: tl)[r])) =
            Q (some b₀) * ∏ r : Fin tl.length, Q (some tl[r]) := by
          rw [Fin.prod_univ_succ]; simp
        by_cases hle : tl.length < d + 1
        · by_cases heq : tl.length = d
          · subst heq
            simp only [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self tl.length), Nat.cast_zero,
              Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one,
              one_mul, hprod]
            ring
          · have hsub' : d - tl.length = d - (tl.length + 1) + 1 := by omega
            rw [hsub', pow_succ', hprod]; ring
        · have hgt : d < tl.length := by omega
          simp [Nat.choose_eq_zero_of_lt hgt,
            Nat.choose_eq_zero_of_lt (Nat.lt_succ_of_lt hgt)]
  intro σ π
  have hlen := length_permuteList σ π
  rw [hformula σ, hformula (permuteList σ π)]
  congr 1
  · rw [hlen]
  · let e : Fin (permuteList σ π).length ≃ Fin σ.length := (finCongr hlen).trans π
    symm
    refine Fintype.prod_equiv e _ _ fun r ↦ ?_
    have hidx : (permuteList σ π)[r.val] = σ[(e r).val] := by
      rw [getElem_permuteList]; rfl
    exact congrArg (fun x ↦ Q (some x)) hidx

lemma isPermInvariant_yesCSPPMF {q k n : ℕ} [NeZero q] {ℱ : Set (CSPPred q k)} (hkn : k ≤ n)
    (DY : PMF (↥ℱ × OneWiseUnifPMF q k)) (m : ℕ) :
    IsPermInvariant (yesCSPPMF hkn DY m) := by
  intro σ π
  unfold yesCSPPMF gurmdStreamYesPMF gurmdStreamHybridPMF gurmdJointHybridPMF
  simp only [Fin.is_lt, decide_true, PMF.map_bind, PMF.bind_apply]
  refine tsum_congr fun xStar ↦ congrArg (Cslib.Probability.PMF.uniformOfFintype _ xStar * ·) ?_
  have hrw : (((pmfPi fun _ : Fin m ↦ gurmdStepPMF hkn DY xStar true).map
      fun v ↦ (xStar, packBobInput v)).map fun Φ ↦ bobToStream Φ.2).map cleanStream =
      (pmfPi fun _ : Fin m ↦ gurmdStepPMF hkn DY xStar true).map
        (fun v ↦ (List.ofFn v).filterMap fun r ↦ cleanSymbol (r.2.2.1, r.1, r.2.1)) := by
    simp only [PMF.map_comp]; congr 1; funext v
    let proj := fun r : KHyperedge k n × (Fin k → ZMod q) × (↥ℱ × OneWiseUnifPMF q k) ↦
      (r.2.2.1, r.1, r.2.1)
    have hmap : List.ofFn (fun i ↦ proj (v i)) = (List.ofFn v).map proj := by
      simp [← Function.comp_def proj v]
    change (List.ofFn (fun i ↦ proj (v i))).filterMap cleanSymbol =
      (List.ofFn v).filterMap (cleanSymbol ∘ proj)
    rw [hmap, List.filterMap_map]
  rw [hrw]
  exact isPermInvariant_iid_filterMap _ _ m σ π

lemma isPermInvariant_noCSPPMF {q k n : ℕ} [NeZero q] {ℱ : Set (CSPPred q k)} (hkn : k ≤ n)
    (DY : PMF (↥ℱ × OneWiseUnifPMF q k)) (m : ℕ) :
    IsPermInvariant (noCSPPMF hkn DY m) := by
  unfold noCSPPMF
  rw [gurmdStreamNoPMF_eq_iid, PMF.map_comp]
  exact isPermInvariant_iid_filterMap (noSymbolPMF hkn DY) cleanSymbol m

/-- **Claim 3.5** (`\label{claim:yes}`, `files/03-gurmd.tex:91–105`): when every `(f, D)` in the
support of `DY` has `D` supported on `f⁻¹(true)`, every CSP instance `Ψ'` in the support of
`𝒴^CSP` is completely satisfiable (`cspVal Ψ' = 1`). -/
theorem cspVal_eq_one_of_mem_yesCSP {q k n : ℕ} [NeZero q] {ℱ : Set (CSPPred q k)} (hkn : k ≤ n)
    {DY : PMF (↥ℱ × OneWiseUnifPMF q k)}
    (hDY : ∀ p ∈ DY.support, ∀ b ∈ p.2.1.support, p.1.1 b = true)
    {m : ℕ} {Ψ' : CSPInstance q k n ℱ} (hΨ' : Ψ' ∈ (yesCSPPMF hkn DY m).support) :
    cspVal Ψ' = 1 := by
  unfold yesCSPPMF gurmdStreamYesPMF gurmdStreamHybridPMF gurmdJointHybridPMF at hΨ'
  simp only [Fin.is_lt, decide_true, PMF.mem_support_map_iff, PMF.mem_support_bind_iff] at hΨ'
  obtain ⟨_, ⟨_, ⟨xStar, _, v, hv, rfl⟩, rfl⟩, rfl⟩ := hΨ'
  rw [mem_support_pmfPi] at hv
  have hall_sat : ∀ C ∈ cleanStream (bobToStream (packBobInput v)),
      C.1.1 (applyVars C.2 xStar) = true := fun C hC ↦ by
    simp only [cleanStream, bobToStream, packBobInput, List.mem_filterMap, List.mem_ofFn,
      cleanSymbol] at hC
    obtain ⟨_, ⟨i, rfl⟩, hif⟩ := hC
    split_ifs at hif with hz0
    injection hif with hC_eq; subst hC_eq
    have hvi := hv i
    simp only [gurmdStepPMF, ↓reduceIte, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hvi
    obtain ⟨Mi, _, p, hpDY, bi, hbi, htrip⟩ := hvi
    have hM : (v i).1 = Mi := (congrArg Prod.fst htrip).symm
    have hz : (v i).2.1 = applyVars Mi xStar - bi :=
      (congrArg (fun r ↦ r.2.1) htrip).symm
    have hp : (v i).2.2 = p := (congrArg (fun r ↦ r.2.2) htrip).symm
    have hbx : applyVars Mi xStar = bi := sub_eq_zero.mp (hz ▸ hz0)
    rw [hM, hp, hbx]
    exact hDY p hpDY bi hbi
  let Ψ := cleanStream (bobToStream (packBobInput v))
  have hat1 : cspValAt Ψ xStar = 1 := by
    by_cases hnil : Ψ = []
    · simp [hnil]
    · rw [cspValAt_eq_countP_div hnil, List.countP_eq_length.mpr hall_sat,
        div_self (Nat.cast_ne_zero.mpr (List.length_pos_iff.mpr hnil).ne')]
  exact le_antisymm (cspVal_mem_Icc Ψ).2 (hat1 ▸ cspValAt_le_cspVal Ψ xStar)

/-- **Claim 3.6** (`\label{claim:no-helper}`, `files/03-gurmd.tex:107–129`): when `D_pred : PMF ↥ℱ`
satisfies `∀ D' ∈ Δ(ℤ_q), cspProdExpect D_pred D' ≤ ρ` (as given by Lemma 1.3 with
`ρ = rhoMin ℱ`) and `k ^ 2 / n ≤ θ ^ 2 * ρ` (`1 ≤ n`, `k ≤ n`), for every assignment
`x : Fin n → ZMod q` we have `Pr_{f ~ D_pred, M ~ Unif}[f(M x) = true] ≤ ρ * (1 + θ ^ 2)`. -/
theorem noCSP_single_constraint_prob_le {q k n : ℕ} [NeZero q] {ℱ : Set (CSPPred q k)}
    (hkn : k ≤ n) (hn : 0 < n) (D_pred : PMF ↥ℱ) {ρ θ : ℝ}
    (hD_le : ∀ D' : PMF (ZMod q), cspProdExpect D_pred D' ≤ ρ)
    (hk2n : (k : ℝ) ^ 2 / (n : ℝ) ≤ θ ^ 2 * ρ) (x : Fin n → ZMod q) :
    let : Nonempty (KHyperedge k n) := ⟨Fin.castLEEmb hkn⟩
    (∑' f : ↥ℱ, (D_pred f).toReal *
      (∑ M : KHyperedge k n, ((Cslib.Probability.PMF.uniformOfFintype (KHyperedge k n)) M).toReal *
        if f.1 (applyVars M x) then (1 : ℝ) else 0)) ≤
      ρ * (1 + θ ^ 2) := by
  classical
  dsimp only
  rw [tsum_fintype]
  let : Nonempty (KHyperedge k n) := ⟨Fin.castLEEmb hkn⟩
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let : Nonempty (Fin k → Fin n) := ⟨fun j ↦ Fin.castLE hkn j⟩
  -- Empirical distribution `D' = Unif(Fin n).map x ∈ Δ(ℤ_q)` (`files/03-gurmd.tex:124`).
  let D' : PMF (ZMod q) := (Cslib.Probability.PMF.uniformOfFintype (Fin n)).map x
  have hD'_val : ∀ a : ZMod q,
      (D' a).toReal = ((Finset.univ.filter fun u : Fin n ↦ x u = a).card : ℝ) / (n : ℝ) :=
    fun a ↦ by
      simp only [D', PMF.map_apply, tsum_fintype, Cslib.Probability.PMF.uniformOfFintype_apply,
        Fintype.card_fin,
        ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
        ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv, div_eq_mul_inv]
      simp [eq_comm]
  have hper_f : ∀ f : ↥ℱ,
      (∑ M : KHyperedge k n, ((Cslib.Probability.PMF.uniformOfFintype (KHyperedge k n)) M).toReal *
        if f.1 (applyVars M x) then (1 : ℝ) else 0) ≤
      (∑ a : Fin k → ZMod q, (∏ j, (D' (a j)).toReal) * (if f.1 a then 1 else 0)) +
        θ ^ 2 * ρ := fun f ↦ by
    let P := (Cslib.Probability.PMF.uniformOfFintype (KHyperedge k n)).map (fun M : KHyperedge k n
      ↦ (M : Fin k →
      Fin n))
    let Q := Cslib.Probability.PMF.uniformOfFintype (Fin k → Fin n)
    let test : (Fin k → Fin n) → ℝ := fun g ↦ if f.1 (fun j ↦ x (g j)) then 1 else 0
    have hdiff := (abs_le.mp (expect_sub_le_dist P Q test
      fun g ↦ by dsimp [test]; split_ifs <;> norm_num)).2
    have hP : ∑ g : Fin k → Fin n, (P g).toReal * test g =
        ∑ M : KHyperedge k n, ((Cslib.Probability.PMF.uniformOfFintype (KHyperedge k n)) M).toReal *
          if f.1 (applyVars M x) then (1 : ℝ) else 0 := by
      have hPv : ∀ g : Fin k → Fin n, (P g).toReal =
          ∑ M : KHyperedge k n, if g = (M : Fin k → Fin n) then
            ((Cslib.Probability.PMF.uniformOfFintype (KHyperedge k n)) M).toReal else 0 :=
        fun g ↦ by
          rw [PMF.map_apply, tsum_fintype,
            ENNReal.toReal_sum fun M _ ↦ by
              split_ifs
              · exact PMF.apply_ne_top _ M
              · exact ENNReal.zero_ne_top]
          exact Finset.sum_congr rfl fun M _ ↦ by split_ifs <;> simp
      simp_rw [hPv, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun M _ ↦ ?_
      rw [Finset.sum_eq_single (M : Fin k → Fin n)]
      · simp only [↓reduceIte, test]; rfl
      · intro g _ hg; simp [hg]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hQ : ∑ g : Fin k → Fin n, (Q g).toReal * test g =
        ∑ a : Fin k → ZMod q, (∏ j, (D' (a j)).toReal) * (if f.1 a then 1 else 0) := by
      have hfib := Finset.sum_fiberwise_of_maps_to
        (s := (Finset.univ : Finset (Fin k → Fin n))) (t := Finset.univ)
        (g := fun g : Fin k → Fin n ↦ (fun j ↦ x (g j)))
        (f := fun g ↦ (Q g).toReal * test g) (fun _ _ ↦ Finset.mem_univ _)
      rw [← hfib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hconst : ∀ g ∈ Finset.univ.filter (fun g : Fin k → Fin n ↦ (fun j ↦ x (g j)) = a),
          (Q g).toReal * test g = ((n : ℝ) ^ k)⁻¹ * (if f.1 a then 1 else 0) := fun g hg ↦ by
        simp [Q, Cslib.Probability.PMF.uniformOfFintype_apply, test, (Finset.mem_filter.mp hg).2]
      have hpi : (Finset.univ.filter fun g : Fin k → Fin n ↦ (fun j ↦ x (g j)) = a) =
          Fintype.piFinset (fun j : Fin k ↦ Finset.univ.filter fun u : Fin n ↦ x u = a j) := by
        ext g; simp [Fintype.mem_piFinset, funext_iff]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, ← mul_assoc, hpi,
        Fintype.card_piFinset, Nat.cast_prod]
      congr 1
      simp_rw [hD'_val, div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, inv_pow]
    have htv := (tv_uniform_emb_le hkn hn).trans hk2n
    linarith
  have hsum_D : ∑ f : ↥ℱ, (D_pred f).toReal = 1 := by
    have h := congrArg ENNReal.toReal D_pred.tsum_coe
    rwa [tsum_fintype, ENNReal.toReal_sum fun _ _ ↦ D_pred.apply_ne_top _, ENNReal.toReal_one] at h
  calc ∑ f : ↥ℱ, (D_pred f).toReal * _
      ≤ ∑ f : ↥ℱ, (D_pred f).toReal *
          ((∑ a : Fin k → ZMod q, (∏ j, (D' (a j)).toReal) * (if f.1 a then 1 else 0)) +
            θ ^ 2 * ρ) :=
        Finset.sum_le_sum fun f _ ↦ mul_le_mul_of_nonneg_left (hper_f f) ENNReal.toReal_nonneg
    _ = cspProdExpect D_pred D' + θ ^ 2 * ρ := by
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsum_D, one_mul,
          cspProdExpect_eq_sum]
    _ ≤ ρ + θ ^ 2 * ρ := by linarith [hD_le D']
    _ = ρ * (1 + θ ^ 2) := by ring

/-- Every i.i.d. Bernoulli tuple `X i ω = f (ω i)` under `pmfPi (fun _ : Fin m ↦ P)` with
single-coordinate success probability `q_succ` satisfies `HasCondBernoulliUpper` (for `q_succ ≤ p`)
and `HasCondBernoulliLower` (for `p ≤ q_succ`). -/
private lemma iid_hasCondBernoulli {α : Type*} [Fintype α] (P : PMF α) {m : ℕ} (g : α → Bool) :
    let q_succ : ℝ := ∑ a ∈ Finset.univ.filter (fun a ↦ g a = true), (P a).toReal
    ∀ {p : ℝ},
      (q_succ ≤ p → HasCondBernoulliUpper (pmfPi fun _ : Fin m ↦ P) (fun i ω ↦ g (ω i)) p) ∧
      (p ≤ q_succ → HasCondBernoulliLower (pmfPi fun _ : Fin m ↦ P) (fun i ω ↦ g (ω i)) p) := by
  classical
  intro q_succ
  have hexact : ∀ (idx : Fin m) (pref : {i : Fin m // i < idx} → Bool),
      (∑ ω ∈ Finset.univ.filter (fun ω : Fin m → α ↦
          (∀ i : {i : Fin m // i < idx}, g (ω i.1) = pref i) ∧ g (ω idx) = true),
        (pmfPi (fun _ : Fin m ↦ P) ω).toReal) =
      q_succ * ∑ ω ∈ Finset.univ.filter (fun ω : Fin m → α ↦
          ∀ i : {i : Fin m // i < idx}, g (ω i.1) = pref i),
        (pmfPi (fun _ : Fin m ↦ P) ω).toReal := fun idx pref ↦ by
    let Rest := {j : Fin m // j ≠ idx} → α
    let eqv : (α × Rest) ≃ (Fin m → α) :=
      { toFun := fun ⟨a, r⟩ j ↦ if h : j = idx then a else r ⟨j, h⟩
        invFun := fun ω ↦ (ω idx, fun j ↦ ω j.1)
        left_inv := fun ⟨a, r⟩ ↦ Prod.ext (by simp) (funext fun j ↦ by simp [j.2])
        right_inv := fun ω ↦ funext fun j ↦ by by_cases h : j = idx <;> simp [h] }
    have hprob : ∀ a r, (pmfPi (fun _ : Fin m ↦ P) (eqv (a, r))).toReal =
        (P a).toReal * ∏ j : {j : Fin m // j ≠ idx}, (P (r j)).toReal := fun a r ↦ by
      rw [pmfPi_apply, ENNReal.toReal_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ idx)]
      congr 1
      · simp [eqv]
      · rw [← Finset.prod_attach (Finset.univ.erase idx)]
        refine Fintype.prod_equiv
          { toFun := fun j ↦ ⟨j.1, Finset.ne_of_mem_erase j.2⟩
            invFun := fun j ↦ ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl } _ _ fun j ↦ ?_
        have hne : j.1 ≠ idx := Finset.ne_of_mem_erase j.2
        simp [eqv, hne]
    let Rgood := Finset.univ.filter fun r : Rest ↦
      ∀ i : {i : Fin m // i < idx}, g (r ⟨i.1, i.2.ne⟩) = pref i
    have hsum1 : ∑ ω ∈ Finset.univ.filter (fun ω : Fin m → α ↦
          ∀ i : {i : Fin m // i < idx}, g (ω i.1) = pref i),
        (pmfPi (fun _ : Fin m ↦ P) ω).toReal =
        ∑ r ∈ Rgood, ∏ j : {j : Fin m // j ≠ idx}, (P (r j)).toReal := by
      simp_rw [Finset.sum_filter]
      rw [← Fintype.sum_equiv eqv _ _ (fun _ ↦ rfl), Fintype.sum_prod_type, Finset.sum_comm]
      conv_rhs => rw [Finset.sum_filter]
      have hP1 : ∑ a : α, (P a).toReal = 1 := by
        have h := congrArg ENNReal.toReal P.tsum_coe
        rwa [tsum_fintype, ENNReal.toReal_sum fun _ _ ↦ P.apply_ne_top _, ENNReal.toReal_one] at h
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hcond : ∀ a : α, (∀ i : {i : Fin m // i < idx}, g (eqv (a, r) i.1) = pref i) ↔
          r ∈ Rgood := fun a ↦ by simp [Rgood, eqv, fun i : {i : Fin m // i < idx} ↦ i.2.ne]
      simp_rw [hcond, hprob]
      by_cases hr : r ∈ Rgood
      · have hr' := (Finset.mem_filter.mp hr).2
        rw [ite_eq_left hr']
        simp only [hr, ↓reduceIte, ← Finset.sum_mul, hP1, one_mul]
      · have hr' : ¬ ∀ i : {i : Fin m // i < idx}, g (r ⟨i.1, i.2.ne⟩) = pref i :=
          fun h ↦ hr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        rw [ite_eq_right hr']
        simp only [hr, ↓reduceIte, Finset.sum_const_zero]
    have hsum2 : ∑ ω ∈ Finset.univ.filter (fun ω : Fin m → α ↦
          (∀ i : {i : Fin m // i < idx}, g (ω i.1) = pref i) ∧ g (ω idx) = true),
        (pmfPi (fun _ : Fin m ↦ P) ω).toReal =
        q_succ * ∑ r ∈ Rgood, ∏ j : {j : Fin m // j ≠ idx}, (P (r j)).toReal := by
      rw [Finset.sum_filter, ← Fintype.sum_equiv eqv _ _ (fun _ ↦ rfl),
        Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
      conv_rhs => rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hcond : ∀ a : α,
          ((∀ i : {i : Fin m // i < idx}, g (eqv (a, r) i.1) = pref i) ∧
            g (eqv (a, r) idx) = true) ↔ (r ∈ Rgood ∧ g a = true) := fun a ↦ by
        simp [Rgood, eqv, fun i : {i : Fin m // i < idx} ↦ i.2.ne]
      simp_rw [hcond, hprob]
      by_cases hr : r ∈ Rgood
      · have hr' := (Finset.mem_filter.mp hr).2
        rw [ite_eq_left hr']
        simp only [hr, true_and, ← Finset.sum_mul, ← Finset.sum_filter]; rfl
      · have hr' : ¬ ∀ i : {i : Fin m // i < idx}, g (r ⟨i.1, i.2.ne⟩) = pref i :=
          fun h ↦ hr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        rw [ite_eq_right hr']
        simp only [hr, false_and, ↓reduceIte, Finset.sum_const_zero]
    rw [hsum2, hsum1]
  intro p
  refine ⟨fun h idx pref ↦ ?_, fun h idx pref ↦ ?_⟩
  · rw [hexact idx pref]
    exact mul_le_mul_of_nonneg_right h (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
  · rw [hexact idx pref]
    exact mul_le_mul_of_nonneg_right h (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)

private lemma exp_tail_target_le {q k n : ℕ} (hq : 2 ≤ q) (hk : 2 ≤ k) (hn_pos : 0 < n)
    {θ : ℝ} (hθ_pos : 0 < θ) (hθ_lt : θ < 1 / 800)
    (hθ_le_qk : θ ≤ ((q : ℝ) ^ k)⁻¹ / 200) :
    Real.exp (-((5 / θ) * (n : ℝ))) ≤ (θ ^ 2 / 2) * ((q : ℝ) ^ n)⁻¹ := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hqk_pos : (0 : ℝ) < (q : ℝ) ^ k := pow_pos hq_pos k
  rw [show (θ ^ 2 / 2) * ((q : ℝ) ^ n)⁻¹ =
    Real.exp (Real.log (θ ^ 2 / 2) - (n : ℝ) * Real.log (q : ℝ)) by
      rw [Real.exp_sub, Real.exp_log (by positivity), Real.exp_nat_mul,
        Real.exp_log hq_pos, ← div_eq_mul_inv]]
  refine Real.exp_le_exp.mpr ?_
  have hlogq : Real.log (q : ℝ) ≤ 1 / θ := by
    have h1 : Real.log (q : ℝ) ≤ (q : ℝ) :=
      (Real.log_le_sub_one_of_pos hq_pos).trans (by linarith)
    have hq_le : (q : ℝ) ≤ (q : ℝ) ^ k :=
      le_self_pow₀ (by exact_mod_cast (by omega : 1 ≤ q)) (by omega)
    have hqk_le : (q : ℝ) ^ k ≤ 1 / θ := by
      rw [le_div_iff₀ hθ_pos]
      have h200 := (le_div_iff₀ (by norm_num : (0 : ℝ) < 200)).mp hθ_le_qk
      have hmul := mul_le_mul_of_nonneg_right h200 hqk_pos.le
      rw [inv_mul_cancel₀ hqk_pos.ne'] at hmul; linarith
    exact h1.trans (hq_le.trans hqk_le)
  have hlogθ : -(Real.log (θ ^ 2 / 2)) ≤ (4 / θ) * (n : ℝ) := by
    have hrw : -(Real.log (θ ^ 2 / 2)) = Real.log 2 + 2 * Real.log (1 / θ) := by
      rw [Real.log_div (by positivity) two_ne_zero, Real.log_pow, one_div, Real.log_inv]
      push_cast; ring
    have hl2 : Real.log 2 ≤ 1 / θ :=
      ((Real.log_le_sub_one_of_pos zero_lt_two).trans (by norm_num : (2 : ℝ) - 1 ≤ 1)).trans
        (by rw [one_le_div hθ_pos]; linarith)
    have hlθ : Real.log (1 / θ) ≤ 1 / θ :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn_pos
    have hsum : -(Real.log (θ ^ 2 / 2)) ≤ 4 / θ := by
      rw [hrw]
      have h34 : 1 / θ + 2 * (1 / θ) ≤ 4 / θ := by
        rw [show 1 / θ + 2 * (1 / θ) = 3 / θ by ring]
        exact div_le_div_of_nonneg_right (by norm_num) hθ_pos.le
      linarith
    calc -(Real.log (θ ^ 2 / 2)) ≤ (4 / θ) * 1 := by linarith
      _ ≤ (4 / θ) * (n : ℝ) := mul_le_mul_of_nonneg_left hn1 (by positivity)
  have hmul_q : (n : ℝ) * Real.log (q : ℝ) ≤ (1 / θ) * (n : ℝ) := by
    rw [mul_comm (1 / θ)]
    exact mul_le_mul_of_nonneg_left hlogq (Nat.cast_nonneg n)
  have h5 : (1 / θ) * (n : ℝ) + (4 / θ) * (n : ℝ) = (5 / θ) * (n : ℝ) := by ring
  linarith

private lemma chernoff_rates_ge {q k n M_tot : ℕ} {ρ ε θ : ℝ} (hn_pos : 0 < n)
    (hqk_pos : (0 : ℝ) < (q : ℝ) ^ k) (hρ_pos : 0 < ρ) (hε : ε ∈ Set.Ioo (0 : ℝ) (1 - ρ))
    (hθ_pos : 0 < θ) (hθ_lt : θ < 1 / 800) (hθ_ub : θ ≤ (ε * ρ) / (200 * (q : ℝ) ^ k))
    (hθ_le_qk : θ ≤ ((q : ℝ) ^ k)⁻¹ / 200) (hM_ge : (n : ℝ) / θ ^ 10 ≤ (M_tot : ℝ))
    (hpX : ((q : ℝ) ^ k)⁻¹ ∈ Set.Ioo (0 : ℝ) 1) :
    let pX : ℝ := ((q : ℝ) ^ k)⁻¹
    let pY : ℝ := pX * (ρ + ε / 2)
    let μX : ℝ := (M_tot : ℝ) * pX
    let μY : ℝ := (M_tot : ℝ) * pY
    (5 / θ) * (n : ℝ) ≤ (θ ^ 2 * μX) ^ 2 / (2 * ((M_tot : ℝ) - (μX - θ ^ 2 * μX))) ∧
    (5 / θ) * (n : ℝ) ≤ (θ ^ 2 * μY) ^ 2 / (2 * (μY + θ ^ 2 * μY)) := by
  intro pX pY μX μY
  have hM_pos : (0 : ℝ) < M_tot :=
    lt_of_lt_of_le (div_pos (Nat.cast_pos.mpr hn_pos) (pow_pos hθ_pos 10)) hM_ge
  have hθ2_pos : 0 < 1 - θ ^ 2 := by nlinarith
  have hθ2_le1 : 1 - θ ^ 2 ≤ 1 := by linarith [sq_nonneg θ]
  have hθ3_le1 : θ ^ 3 ≤ 1 := (pow_le_pow_left₀ hθ_pos.le (by linarith) 3).trans_eq (one_pow 3)
  have hθ4_le1 : θ ^ 4 ≤ 1 := (pow_le_pow_left₀ hθ_pos.le (by linarith) 4).trans_eq (one_pow 4)
  have hμX_pos : 0 < μX := mul_pos hM_pos hpX.1
  have hpY_pos : 0 < pY := mul_pos hpX.1 (by linarith [hε.1])
  have hμY_pos : 0 < μY := mul_pos hM_pos hpY_pos
  refine ⟨?_, ?_⟩
  · have hden_pos : 0 < 2 * ((M_tot : ℝ) - (μX - θ ^ 2 * μX)) := by
      have h1 : (M_tot : ℝ) - (μX - θ ^ 2 * μX) =
          (M_tot : ℝ) * (1 - pX * (1 - θ ^ 2)) := by dsimp [μX]; ring
      have h2 : pX * (1 - θ ^ 2) < 1 :=
        lt_of_le_of_lt (mul_le_of_le_one_right hpX.1.le hθ2_le1) hpX.2
      rw [h1]; exact mul_pos zero_lt_two (mul_pos hM_pos (by linarith))
    have hden_le : 2 * ((M_tot : ℝ) - (μX - θ ^ 2 * μX)) ≤ 2 * (M_tot : ℝ) := by
      have hnn : 0 ≤ μX * (1 - θ ^ 2) := mul_nonneg hμX_pos.le hθ2_pos.le
      linarith
    have hstep1 : θ ^ 4 * pX ^ 2 * (M_tot : ℝ) / 2 ≤
        (θ ^ 2 * μX) ^ 2 / (2 * ((M_tot : ℝ) - (μX - θ ^ 2 * μX))) := by
      calc θ ^ 4 * pX ^ 2 * (M_tot : ℝ) / 2
          = (θ ^ 2 * μX) ^ 2 / (2 * (M_tot : ℝ)) := by dsimp [μX]; field_simp [hM_pos.ne']
        _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
    refine le_trans ?_ hstep1
    have hpX_ge : 200 * θ ≤ pX := by dsimp [pX] at *; linarith
    have hpX2_ge : 40000 * θ ^ 2 ≤ pX ^ 2 := by
      calc 40000 * θ ^ 2 = (200 * θ) ^ 2 := by ring
        _ ≤ pX ^ 2 := pow_le_pow_left₀ (by positivity) hpX_ge 2
    calc (5 / θ) * (n : ℝ)
        ≤ (20000 / θ ^ 4) * (n : ℝ) := mul_le_mul_of_nonneg_right (by
            rw [div_le_div_iff₀ hθ_pos (pow_pos hθ_pos 4)]
            have h4 : θ ^ 4 ≤ θ := by
              simpa [pow_succ] using mul_le_mul_of_nonneg_right hθ3_le1 hθ_pos.le
            linarith) (Nat.cast_nonneg n)
      _ = (θ ^ 4 * (40000 * θ ^ 2) / 2) * ((n : ℝ) / θ ^ 10) := by field_simp [hθ_pos.ne']; ring
      _ ≤ (θ ^ 4 * pX ^ 2 / 2) * (M_tot : ℝ) :=
          mul_le_mul
            (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hpX2_ge (by positivity)) zero_le_two)
            hM_ge (by positivity) (by positivity)
      _ = θ ^ 4 * pX ^ 2 * (M_tot : ℝ) / 2 := by ring
  · have hsimp : (θ ^ 2 * μY) ^ 2 / (2 * (μY + θ ^ 2 * μY)) =
        (θ ^ 4 / (2 * (1 + θ ^ 2))) * μY := by
      field_simp [hμY_pos.ne', (show (0 : ℝ) < 1 + θ ^ 2 by positivity).ne']
    rw [hsimp]
    have h1 : θ ^ 4 / 4 ≤ θ ^ 4 / (2 * (1 + θ ^ 2)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    have hpY_ge : 200 * θ ≤ pY := by
      have h2 : 200 * θ ≤ pX * (ε * ρ) := by
        dsimp [pX]
        have h200 := (le_div_iff₀ (by positivity : 0 < 200 * (q : ℝ) ^ k)).mp hθ_ub
        field_simp [hqk_pos.ne']; linarith
      have h3 : ε * ρ ≤ ρ + ε / 2 :=
        (mul_le_of_le_one_left hρ_pos.le (by linarith [hε.2])).trans (by linarith [hε.1])
      exact h2.trans (mul_le_mul_of_nonneg_left h3 hpX.1.le)
    calc (5 / θ) * (n : ℝ)
        ≤ (50 / θ ^ 5) * (n : ℝ) := mul_le_mul_of_nonneg_right (by
            rw [div_le_div_iff₀ hθ_pos (pow_pos hθ_pos 5)]
            have h5 : θ ^ 5 ≤ θ := by
              simpa [pow_succ] using mul_le_mul_of_nonneg_right hθ4_le1 hθ_pos.le
            linarith) (Nat.cast_nonneg n)
      _ = (θ ^ 4 / 4) * ((200 * θ) * ((n : ℝ) / θ ^ 10)) := by field_simp [hθ_pos.ne']; ring
      _ ≤ (θ ^ 4 / (2 * (1 + θ ^ 2))) * (pY * (M_tot : ℝ)) :=
          mul_le_mul h1 (mul_le_mul hpY_ge hM_ge (by positivity) hpY_pos.le)
            (by positivity) (by positivity)
      _ = (θ ^ 4 / (2 * (1 + θ ^ 2))) * μY := by dsimp [μY]; ring

private lemma noCSP_per_assign_tail_le {q k n M_tot : ℕ} [NeZero q] {ℱ : Set (CSPPred q k)}
    (hq : 2 ≤ q) (hk : 2 ≤ k) (hkn : k ≤ n) (hn_pos : 0 < n)
    (DY : PMF (↥ℱ × OneWiseUnifPMF q k))
    {ρ ε θ : ℝ} (hqk_ge4 : (4 : ℝ) ≤ (q : ℝ) ^ k) (hqk_pos : (0 : ℝ) < (q : ℝ) ^ k)
    (hρ_pos : 0 < ρ) (hρ_hi : ρ < 1) (hε : ε ∈ Set.Ioo (0 : ℝ) (1 - ρ))
    (hD_le : ∀ D' : PMF (ZMod q), cspProdExpect (DY.map Prod.fst) D' ≤ ρ)
    (hθ_pos : 0 < θ) (hθ_lt : θ < 1 / 800) (hθ2_pos : 0 < 1 - θ ^ 2)
    (hθ_ub : θ ≤ (ε * ρ) / (200 * (q : ℝ) ^ k))
    (hθ_le_qk : θ ≤ ((q : ℝ) ^ k)⁻¹ / 200) (hθ_le_eps : θ ≤ ε / 800)
    (hk2n : (k : ℝ) ^ 2 / (n : ℝ) ≤ θ ^ 2 * ρ)
    (hM_ge : (n : ℝ) / θ ^ 10 ≤ (M_tot : ℝ))
    (x : Fin n → ZMod q) :
    (((pmfPi fun _ : Fin M_tot ↦ noSymbolPMF hkn DY).toOuterMeasure
      {ω | ρ + ε < cspValAt (cleanStream (List.ofFn ω)) x}).toReal) ≤
      θ ^ 2 * ((q : ℝ) ^ n)⁻¹ := by
  classical
  rw [pmf_toOuterMeasure_eq_sum_filter]
  let _ : Nonempty (KHyperedge k n) := ⟨Fin.castLEEmb hkn⟩
  let P0 := noSymbolPMF hkn DY
  let Pprod := pmfPi fun _ : Fin M_tot ↦ P0
  let gX (sym : GurmdSymbol q k n ℱ) : Bool := decide (sym.2.2 = 0)
  let gY (sym : GurmdSymbol q k n ℱ) : Bool :=
    decide (sym.2.2 = 0 ∧ sym.1.1 (applyVars sym.2.1 x) = true)
  let X (i : Fin M_tot) (ω : Fin M_tot → GurmdSymbol q k n ℱ) : Bool := gX (ω i)
  let Y (i : Fin M_tot) (ω : Fin M_tot → GurmdSymbol q k n ℱ) : Bool := gY (ω i)
  have hlen_clean : ∀ ω, (cleanStream (List.ofFn ω)).length = bernoulliSum X ω := fun ω ↦ by
    have haux : ∀ (d : ℕ) (w : Fin d → GurmdSymbol q k n ℱ),
        (cleanStream (List.ofFn w)).length =
          (Finset.univ.filter fun i : Fin d ↦ gX (w i) = true).card := by
      intro d; induction d with
      | zero => simp [cleanStream]
      | succ d ih =>
        intro w
        have ih' := ih (fun i ↦ w i.succ)
        simp only [cleanStream, gX, decide_eq_true_eq] at ih'
        rw [List.ofFn_succ, cleanStream, List.filterMap_cons, Fin.card_filter_univ_succ']
        by_cases hz : (w 0).2.2 = 0 <;> simp [cleanSymbol, gX, hz, ih', add_comm]
    exact haux M_tot ω
  have hsat_clean : ∀ ω,
      ((cleanStream (List.ofFn ω)).countP fun C ↦ C.1.1 (applyVars C.2 x)) =
        bernoulliSum Y ω := fun ω ↦ by
    have haux : ∀ (d : ℕ) (w : Fin d → GurmdSymbol q k n ℱ),
        ((cleanStream (List.ofFn w)).countP fun C ↦ C.1.1 (applyVars C.2 x)) =
          (Finset.univ.filter fun i : Fin d ↦ gY (w i) = true).card := by
      intro d; induction d with
      | zero => simp [cleanStream]
      | succ d ih =>
        intro w
        have ih' := ih (fun i ↦ w i.succ)
        simp only [cleanStream, gY, decide_eq_true_eq] at ih'
        rw [List.ofFn_succ, cleanStream, List.filterMap_cons, Fin.card_filter_univ_succ']
        by_cases hz : (w 0).2.2 = 0
        · by_cases hf : (w 0).1.1 (applyVars (w 0).2.1 x) = true <;>
            simp [cleanSymbol, gY, hz, hf, ih', add_comm]
        · simp [cleanSymbol, gY, hz, ih']
    exact haux M_tot ω
  let pX : ℝ := ((q : ℝ) ^ k)⁻¹
  let pY : ℝ := pX * (ρ + ε / 2)
  let μX : ℝ := (M_tot : ℝ) * pX
  let μY : ℝ := (M_tot : ℝ) * pY
  have hpX_Ioo : pX ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨inv_pos.mpr hqk_pos, inv_lt_one_of_one_lt₀ (by linarith)⟩
  have hpY_Ioo : pY ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨mul_pos hpX_Ioo.1 (by linarith [hε.1]),
      lt_of_le_of_lt (mul_le_of_le_one_right hpX_Ioo.1.le (by linarith [hε.1, hε.2])) hpX_Ioo.2⟩
  have hM_pos : (0 : ℝ) < M_tot :=
    lt_of_lt_of_le (div_pos (Nat.cast_pos.mpr hn_pos) (pow_pos hθ_pos 10)) hM_ge
  have hμX_pos : 0 < μX := mul_pos hM_pos hpX_Ioo.1
  have hμY_pos : 0 < μY := mul_pos hM_pos hpY_Ioo.1
  let badX := Finset.univ.filter fun ω ↦ (bernoulliSum X ω : ℝ) ≤ μX - θ ^ 2 * μX
  let badY := Finset.univ.filter fun ω ↦ μY + θ ^ 2 * μY ≤ (bernoulliSum Y ω : ℝ)
  have hsplit_evt : Finset.univ.filter (fun ω ↦
      ρ + ε < cspValAt (cleanStream (List.ofFn ω)) x) ⊆ badX ∪ badY := fun ω hω ↦ by
    have hgt := (Finset.mem_filter.mp hω).2
    rw [Finset.mem_union]
    by_contra hnot; push Not at hnot
    obtain ⟨hnX, hnY⟩ := hnot
    have hX_gt : (1 - θ ^ 2) * μX < (bernoulliSum X ω : ℝ) := by
      simp only [badX, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnX; linarith
    have hY_lt : (bernoulliSum Y ω : ℝ) < (1 + θ ^ 2) * μY := by
      simp only [badY, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnY; linarith
    have hX_pos : 0 < bernoulliSum X ω := by
      have hpos_r : (0 : ℝ) < bernoulliSum X ω :=
        lt_of_le_of_lt (mul_nonneg hθ2_pos.le hμX_pos.le) hX_gt
      exact_mod_cast hpos_r
    have hne_nil : cleanStream (List.ofFn ω) ≠ [] :=
      List.length_pos_iff.mp (hlen_clean ω ▸ hX_pos)
    rw [cspValAt_eq_countP_div hne_nil, hlen_clean, hsat_clean] at hgt
    have hY_ge : (ρ + ε) * ((1 - θ ^ 2) * μX) < (bernoulliSum Y ω : ℝ) :=
      (mul_lt_mul_of_pos_left hX_gt (add_pos hρ_pos hε.1)).trans
        ((lt_div_iff₀ (Nat.cast_pos.mpr hX_pos)).mp hgt)
    have hμY_eq : μY = (ρ + ε / 2) * μX := by dsimp [μY, μX, pY]; ring
    rw [hμY_eq] at hY_lt
    have hθ2_small : θ ^ 2 ≤ ε / 8 :=
      (sq θ ▸ mul_le_mul hθ_lt.le hθ_le_eps hθ_pos.le (by norm_num)).trans (by linarith [hε.1])
    have hcoef : (1 + θ ^ 2) * (ρ + ε / 2) ≤ (ρ + ε) * (1 - θ ^ 2) := by
      have h3 : θ ^ 2 * (2 * ρ + 3 * ε / 2) ≤ θ ^ 2 * 2 :=
        mul_le_mul_of_nonneg_left (by linarith [hε.2]) (sq_nonneg θ)
      linarith
    have hm1 := mul_le_mul_of_nonneg_right hcoef hμX_pos.le
    linarith
  have hP0_apply : ∀ sym : GurmdSymbol q k n ℱ,
      (P0 sym).toReal = ((DY.map Prod.fst) sym.1).toReal *
        ((Cslib.Probability.PMF.uniformOfFintype (KHyperedge k n)) sym.2.1).toReal * pX :=
    fun ⟨f, Mi, zi⟩ ↦ by
      have henn : P0 (f, Mi, zi) = (DY.map Prod.fst) f *
          ((Cslib.Probability.PMF.uniformOfFintype (KHyperedge k n)) Mi * ((q : ℝ≥0∞) ^ k)⁻¹) := by
        simp only [P0, noSymbolPMF, PMF.bind_apply, tsum_fintype]
        rw [Finset.sum_eq_single f]
        · congr 1; rw [Finset.sum_eq_single Mi]
          · congr 1; rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single zi]
            · simp [Cslib.Probability.PMF.uniformOfFintype_apply, ZMod.card]
            · intro z _ hz; simp [hz.symm]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro M' _ hM'
            refine mul_eq_zero.mpr (Or.inr ?_)
            rw [PMF.map_apply, tsum_fintype]; simp [hM'.symm]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro f' _ hf'
          refine mul_eq_zero.mpr (Or.inr (Finset.sum_eq_zero fun M' _ ↦ ?_))
          rw [PMF.map_apply, tsum_fintype]; simp [hf'.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [henn, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow,
        ENNReal.toReal_natCast, mul_assoc]
  have hqX : ∑ sym ∈ Finset.univ.filter (fun s ↦ gX s = true), (P0 sym).toReal = pX := by
    simp_rw [Finset.sum_filter, hP0_apply]
    rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
    have hDf : ∑ f : ↥ℱ, ((DY.map Prod.fst) f).toReal = 1 := by
      have h := congrArg ENNReal.toReal (DY.map Prod.fst).tsum_coe
      rwa [tsum_fintype, ENNReal.toReal_sum fun _ _ ↦ PMF.apply_ne_top _ _, ENNReal.toReal_one] at h
    have hDM : ∑ M : KHyperedge k n,
        ((Cslib.Probability.PMF.uniformOfFintype (KHyperedge k n)) M).toReal = 1 := by
      have h := congrArg ENNReal.toReal
        (Cslib.Probability.PMF.uniformOfFintype (KHyperedge k n)).tsum_coe
      rwa [tsum_fintype, ENNReal.toReal_sum fun _ _ ↦ PMF.apply_ne_top _ _, ENNReal.toReal_one] at h
    have hinner : ∀ (f : ↥ℱ) (M : KHyperedge k n),
        ∑ z : Fin k → ZMod q,
          (if gX (f, M, z) = true then ((DY.map Prod.fst) f).toReal *
            ((Cslib.Probability.PMF.uniformOfFintype (KHyperedge k n)) M).toReal * pX else 0) =
        ((DY.map Prod.fst) f).toReal *
          ((Cslib.Probability.PMF.uniformOfFintype (KHyperedge k n)) M).toReal * pX := fun f M ↦ by
      rw [Finset.sum_eq_single 0]
      · simp [gX]
      · intro z _ hz; simp [gX, hz]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hinner, ← Finset.sum_mul, ← Finset.mul_sum, hDM, mul_one, hDf, one_mul]
  have hqY : ∑ sym ∈ Finset.univ.filter (fun s ↦ gY s = true), (P0 sym).toReal ≤ pY := by
    simp_rw [Finset.sum_filter, hP0_apply]
    rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
    have hinner : ∀ (f : ↥ℱ) (M : KHyperedge k n),
        ∑ z : Fin k → ZMod q,
          (if gY (f, M, z) = true then ((DY.map Prod.fst) f).toReal *
            ((Cslib.Probability.PMF.uniformOfFintype (KHyperedge k n)) M).toReal * pX else 0) =
        pX * (((DY.map Prod.fst) f).toReal *
          (((Cslib.Probability.PMF.uniformOfFintype (KHyperedge k n)) M).toReal *
            if f.1 (applyVars M x) then 1 else 0)) := fun f M ↦ by
      rw [Finset.sum_eq_single 0]
      · by_cases hf : f.1 (applyVars M x) = true <;> simp [gY, hf, mul_comm]
      · intro z _ hz; simp [gY, hz]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hinner, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hpX_Ioo.1.le
    have hc36 := noCSP_single_constraint_prob_le hkn hn_pos (DY.map Prod.fst) hD_le hk2n x
    dsimp only at hc36; rw [tsum_fintype] at hc36
    refine hc36.trans ?_
    have h1 : θ ^ 2 ≤ ε / 2 :=
      (sq θ ▸ mul_le_mul hθ_lt.le hθ_le_eps hθ_pos.le (by norm_num)).trans (by linarith [hε.1])
    have h2 : ρ * θ ^ 2 ≤ 1 * (ε / 2) := mul_le_mul hρ_hi.le h1 (sq_nonneg θ) zero_le_one
    linarith
  have htailX := adaptive_bernoulli_lower_tail Pprod hpX_Ioo
    ((iid_hasCondBernoulli P0 gX).2 hqX.ge) (Δ := θ ^ 2 * μX)
    (mul_pos (sq_pos_of_pos hθ_pos) hμX_pos)
  have htailY := adaptive_bernoulli_upper_tail Pprod hpY_Ioo
    ((iid_hasCondBernoulli P0 gY).1 hqY) (Δ := θ ^ 2 * μY)
    (mul_pos (sq_pos_of_pos hθ_pos) hμY_pos)
  have hexp_target := exp_tail_target_le hq hk hn_pos hθ_pos hθ_lt hθ_le_qk
  obtain ⟨hX_rate, hY_rate⟩ := chernoff_rates_ge hn_pos hqk_pos hρ_pos hε hθ_pos hθ_lt hθ_ub
    hθ_le_qk hM_ge hpX_Ioo
  have hunion_XY : (∑ ω ∈ badX ∪ badY, (Pprod ω).toReal) ≤
      (∑ ω ∈ badX, (Pprod ω).toReal) + (∑ ω ∈ badY, (Pprod ω).toReal) := by
    have hu := Finset.sum_union_inter (s₁ := badX) (s₂ := badY) (f := fun ω ↦ (Pprod ω).toReal)
    have hnn : 0 ≤ ∑ ω ∈ badX ∩ badY, (Pprod ω).toReal :=
      Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg
    linarith
  calc ∑ ω ∈ Finset.univ.filter _, (Pprod ω).toReal
      ≤ (∑ ω ∈ badX, (Pprod ω).toReal) + (∑ ω ∈ badY, (Pprod ω).toReal) :=
        (Finset.sum_le_sum_of_subset_of_nonneg hsplit_evt fun _ _ _ ↦
          ENNReal.toReal_nonneg).trans hunion_XY
    _ ≤ Real.exp (-((5 / θ) * (n : ℝ))) + Real.exp (-((5 / θ) * (n : ℝ))) :=
        add_le_add (htailX.trans (Real.exp_le_exp.mpr (neg_le_neg hX_rate)))
          (htailY.trans (Real.exp_le_exp.mpr (neg_le_neg hY_rate)))
    _ ≤ (θ ^ 2 / 2) * ((q : ℝ) ^ n)⁻¹ + (θ ^ 2 / 2) * ((q : ℝ) ^ n)⁻¹ :=
        add_le_add hexp_target hexp_target
    _ = θ ^ 2 * ((q : ℝ) ^ n)⁻¹ := by ring

/-- **Claim 3.7** (`\label{claim:no}`, `files/03-gurmd.tex:131–171`): under the parameter scaling
of Theorem 3.4 (`2 ≤ q`, `2 ≤ k`, `q^{-k} ≤ ρ < 1`, `ε ∈ (0, 1 - ρ)`, `θ ∈ (0, ε * ρ / (200 *
q^k)]`, `n ≥ (k / θ) ^ 5`, `M_tot ≥ n / θ ^ 10`), the probability that `Ψ' ~ 𝒩^CSP` satisfies
`cspVal Ψ' > ρ + ε` is at most `θ ^ 2`. -/
theorem noCSP_val_gt_prob_le {q k n M_tot : ℕ} [NeZero q] {ℱ : Set (CSPPred q k)}
    (hq : 2 ≤ q) (hk : 2 ≤ k) (hkn : k ≤ n) (DY : PMF (↥ℱ × OneWiseUnifPMF q k))
    {ρ ε θ : ℝ} (hρ_lo : ((q : ℝ) ^ k)⁻¹ ≤ ρ) (hρ_hi : ρ < 1)
    (hε : ε ∈ Set.Ioo (0 : ℝ) (1 - ρ))
    (hD_le : ∀ D' : PMF (ZMod q), cspProdExpect (DY.map Prod.fst) D' ≤ ρ)
    (hθ_pos : 0 < θ) (hθ_ub : θ ≤ (ε * ρ) / (200 * (q : ℝ) ^ k))
    (hn_ge : ((k : ℝ) / θ) ^ 5 ≤ (n : ℝ)) (hM_ge : (n : ℝ) / θ ^ 10 ≤ (M_tot : ℝ)) :
    ((noCSPPMF hkn DY M_tot).toOuterMeasure
      {Ψ' : CSPInstance q k n ℱ | ρ + ε < cspVal Ψ'}).toReal ≤ θ ^ 2 := by
  classical
  let : Nonempty (KHyperedge k n) := ⟨Fin.castLEEmb hkn⟩
  have hn_pos : 0 < n := lt_of_lt_of_le (by omega) hkn
  have hqk_ge4 : (4 : ℝ) ≤ (q : ℝ) ^ k := by
    calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk
      _ ≤ (q : ℝ) ^ k := pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hq) k
  have hqk_pos : (0 : ℝ) < (q : ℝ) ^ k := by linarith
  have hρ_pos : 0 < ρ := lt_of_lt_of_le (inv_pos.mpr hqk_pos) hρ_lo
  have hε_lt1 : ε < 1 := by linarith [hε.2]
  have hερ_lt1 : ε * ρ < 1 := by nlinarith [hε.1, hε_lt1, hρ_pos, hρ_hi]
  have hθ_le_qk : θ ≤ ((q : ℝ) ^ k)⁻¹ / 200 := by
    calc θ ≤ 1 / (200 * (q : ℝ) ^ k) :=
          hθ_ub.trans (div_le_div_of_nonneg_right hερ_lt1.le (by positivity))
      _ = ((q : ℝ) ^ k)⁻¹ / 200 := by ring
  have hθ_lt : θ < 1 / 800 := by
    have h1 : θ < 1 / (200 * (q : ℝ) ^ k) :=
      lt_of_le_of_lt hθ_ub (div_lt_div_of_pos_right hερ_lt1 (by positivity))
    have h2 : 1 / (200 * (q : ℝ) ^ k) ≤ 1 / 800 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    exact lt_of_lt_of_le h1 h2
  have hθ2_pos : 0 < 1 - θ ^ 2 := by nlinarith [hθ_pos, hθ_lt]
  have hθ2_le1 : 1 - θ ^ 2 ≤ 1 := by linarith [sq_nonneg θ]
  have hθ3_le1 : θ ^ 3 ≤ 1 := by
    calc θ ^ 3 ≤ 1 ^ 3 := pow_le_pow_left₀ hθ_pos.le (by linarith) 3
      _ = 1 := one_pow 3
  have hθ4_le1 : θ ^ 4 ≤ 1 := by
    calc θ ^ 4 ≤ 1 ^ 4 := pow_le_pow_left₀ hθ_pos.le (by linarith) 4
      _ = 1 := one_pow 4
  have hθ_le_eps : θ ≤ ε / 800 := by
    have : ρ ≤ 1 := hρ_hi.le
    calc θ ≤ (ε * 1) / (200 * 4) := hθ_ub.trans <| by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith [hε.1]
      _ = ε / 800 := by ring
  have hθ_le_ρ : θ ≤ ρ / 800 := by
    calc θ ≤ (1 * ρ) / (200 * 4) := hθ_ub.trans <| by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith [hρ_pos]
      _ = ρ / 800 := by ring
  have hk2n : (k : ℝ) ^ 2 / (n : ℝ) ≤ θ ^ 2 * ρ := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hn_pos)]
    have hk_ge2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hk5 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 5 := by
      calc (k : ℝ) ^ 2 = (k : ℝ) ^ 2 * 1 := (mul_one _).symm
        _ ≤ (k : ℝ) ^ 2 * (k : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith)) (by positivity)
        _ = (k : ℝ) ^ 5 := by ring
    have hn_mul : (k : ℝ) ^ 5 ≤ θ ^ 5 * (n : ℝ) := by
      rw [mul_comm]; exact (div_le_iff₀ (pow_pos hθ_pos 5)).mp (div_pow (k : ℝ) θ 5 ▸ hn_ge)
    have hθ3_le : θ ^ 3 ≤ ρ := by
      have : θ ^ 3 ≤ θ := by nlinarith [sq_nonneg θ]
      linarith
    calc (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 5 := hk5
      _ ≤ θ ^ 5 * (n : ℝ) := hn_mul
      _ = θ ^ 2 * θ ^ 3 * (n : ℝ) := by ring
      _ ≤ θ ^ 2 * ρ * (n : ℝ) := by gcongr
  -- Rewrite `noCSPPMF` over the finite product PMF `Ω := Fin M_tot → GurmdSymbol q k n ℱ`.
  let P0 := noSymbolPMF hkn DY
  let Pprod := pmfPi fun _ : Fin M_tot ↦ P0
  have hno_eq : noCSPPMF hkn DY M_tot =
      Pprod.map (fun ω ↦ cleanStream (List.ofFn ω)) := by
    unfold noCSPPMF; rw [gurmdStreamNoPMF_eq_iid, PMF.map_comp]; rfl
  have hper_x : ∀ x : Fin n → ZMod q,
      (∑ ω ∈ Finset.univ.filter
          (fun ω : Fin M_tot → GurmdSymbol q k n ℱ ↦
            ρ + ε < cspValAt (cleanStream (List.ofFn ω)) x),
        (Pprod ω).toReal) ≤ θ ^ 2 * ((q : ℝ) ^ n)⁻¹ := fun x ↦ by
    rw [← pmf_toOuterMeasure_eq_sum_filter]
    exact noCSP_per_assign_tail_le hq hk hkn hn_pos DY hqk_ge4 hqk_pos hρ_pos hρ_hi hε hD_le
      hθ_pos hθ_lt hθ2_pos hθ_ub hθ_le_qk hθ_le_eps hk2n hM_ge x
  -- Union bound over all `x : Fin n → ZMod q` (`q ^ n` assignments)!
  let goodEvt : Finset (Fin M_tot → GurmdSymbol q k n ℱ) :=
    Finset.univ.filter fun ω ↦ ρ + ε < cspVal (cleanStream (List.ofFn ω))
  have hlhs : ((noCSPPMF hkn DY M_tot).toOuterMeasure
      {Ψ' : CSPInstance q k n ℱ | ρ + ε < cspVal Ψ'}).toReal =
      ∑ ω ∈ goodEvt, (Pprod ω).toReal := by
    rw [hno_eq, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply, tsum_fintype,
      ENNReal.toReal_sum fun ω _ ↦ by
        rw [Set.indicator_apply]; split_ifs
        · exact Pprod.apply_ne_top ω
        · exact ENNReal.zero_ne_top,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [Set.indicator_apply]
    change (if ρ + ε < cspVal (cleanStream (List.ofFn ω)) then Pprod ω else 0).toReal = _
    split_ifs <;> simp
  rw [hlhs]
  have hunion : goodEvt ⊆
      (Finset.univ : Finset (Fin n → ZMod q)).biUnion fun x ↦
        Finset.univ.filter fun ω : Fin M_tot → GurmdSymbol q k n ℱ ↦
          ρ + ε < cspValAt (cleanStream (List.ofFn ω)) x :=
    fun ω hω ↦ by
      have hgt : ρ + ε < cspVal (cleanStream (List.ofFn ω)) := (Finset.mem_filter.mp hω).2
      obtain ⟨x, hx⟩ := exists_cspValAt_eq_cspVal (cleanStream (List.ofFn ω))
      exact Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ x,
        Finset.mem_filter.mpr ⟨Finset.mem_univ ω, hx.symm ▸ hgt⟩⟩
  calc ∑ ω ∈ goodEvt, (Pprod ω).toReal
      ≤ ∑ x : Fin n → ZMod q,
          ∑ ω ∈ Finset.univ.filter (fun ω : Fin M_tot → GurmdSymbol q k n ℱ ↦
            ρ + ε < cspValAt (cleanStream (List.ofFn ω)) x),
            (Pprod ω).toReal :=
        (Finset.sum_le_sum_of_subset_of_nonneg hunion fun _ _ _ ↦ ENNReal.toReal_nonneg).trans
          (sum_biUnion_le_of_nonneg _ _ fun _ ↦ ENNReal.toReal_nonneg)
    _ ≤ ∑ _x : Fin n → ZMod q, θ ^ 2 * ((q : ℝ) ^ n)⁻¹ := Finset.sum_le_sum fun x _ ↦ hper_x x
    _ = ((q : ℝ) ^ n) * (θ ^ 2 * ((q : ℝ) ^ n)⁻¹) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card,
          nsmul_eq_mul, Nat.cast_pow]
    _ = θ ^ 2 := by field_simp [(show (0 : ℝ) < (q : ℝ) ^ n by positivity).ne']

end ReductionProof

end Papers.arxiv_2207_07158
