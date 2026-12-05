module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Wan, Xin Yao, Hua Sun, Mingyue Ji,
   Giuseppe Caire, "On the Information Theoretic Secure Aggregation With Uncoded Groupwise
   Keys", arXiv:2204.11364, https://arxiv.org/abs/2204.11364, DOI:
   https://doi.org/10.1109/tit.2024.3422087. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_11364.EntropySubmodularity

/-!
# Secure Aggregation with Uncoded Groupwise Keys: System Model and Capacity Region

System model definitions for the `(K, U, S)` information-theoretic secure aggregation problem
with uncoded groupwise keys over a finite field `F` (`arXiv:2204.11364`). Includes the underlying
groupwise key subsets, active user subsets, two-round protocol type `GroupSecAggScheme`, the
key-independence (`HasIndependentKeys`), uniform-input (`HasUniformInputs`), decodability
(`IsDecodable`), and security (`IsSecure`) predicates, communication rates (`round1Rate`,
`round2Rate`), `Achievable`, `CapacityRegion`, and exact needed-key counts across regimes.

## Main declarations

- Combinatorial subsets and counts: `GroupSubset`, `UserKeySubset`, `ActiveFirstRoundSets`,
  `ActiveSecondRoundSets`, `neededKeyCount`.
- Scheme carrier and instances: `GroupSecAggScheme`, `instMeasSpaceOmega`, `instFintypeKey`,
  `instMeasSpaceKey`, `instFintypeRound1`, `instMeasSpaceRound1`, `instFintypeRound2`,
  `instMeasSpaceRound2`.
- Messages, lengths, and rates: `round1Msg`, `round1Msg_def`, `round2Msg`, `round2Msg_def`,
  `round1Len`, `round1Len_def`, `round2Len`, `round2Len_def`, `round1Rate`, `round1Rate_def`,
  `round2Rate`, `round2Rate_def`.
- Feasibility conditions, achievability, and capacity region: `IsMeasurableScheme`,
  `HasUniformInputs`, `HasIndependentKeys`, `IsDecodable`, `IsSecure`, `IsFeasible`,
  `Achievable`, `CapacityRegion`.

## Source correspondence

- `secure_aggregation_with_groupwise_keys_v7.tex`:
  - Section II:
    - Groupwise key subsets $\binom{[K]}{S}$ and user-accessible keys: `GroupSubset`,
      `UserKeySubset`.
    - Key independence Eq. `\eqref{eq:key constraint}`: `HasIndependentKeys`.
    - First and second round rates Eq. `\eqref{eq:def of R1}`, `\eqref{eq:def of R2}`:
      `round1Rate`, `round2Rate`.
    - Decodability constraint Eq. `\eqref{eq:decodability}`: `IsDecodable`.
    - Security constraint Eq. `\eqref{eq:security constraint}`: `IsSecure`.
    - Objective (`Achievable`, `CapacityRegion`): `Achievable`, `CapacityRegion`.
  - Section III, Section IV: needed-key counts `neededKeyCount`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2204_11364

universe u w x y

section CombinatorialSubsets

/-- $S$-element key-sharing user subsets $\binom{[K]}{S} \subseteq \mathcal{P}(\mathrm{Fin}\;K)$. -/
abbrev GroupSubset (K S : ℕ) : Type :=
  { V : Finset (Fin K) // V.card = S }

/-- $S$-element key-sharing subsets containing user `k`. -/
abbrev UserKeySubset (K S : ℕ) (k : Fin K) : Type :=
  { V : GroupSubset K S // k ∈ V.1 }

/-- Active surviving user subsets $U_1 \subseteq [K]$ after the first round with $|U_1| \ge U$. -/
abbrev ActiveFirstRoundSets (K U : ℕ) : Type :=
  { U₁ : Finset (Fin K) // U ≤ U₁.card }

/-- Active surviving user subsets $U_2 \subseteq U_1$ after the second round with $|U_2| \ge U$. -/
abbrev ActiveSecondRoundSets (K U : ℕ) (U₁ : ActiveFirstRoundSets K U) : Type :=
  { U₂ : Finset (Fin K) // U₂ ⊆ U₁.1 ∧ U ≤ U₂.card }

/-- Number of groupwise keys used by the optimal scheme of `arXiv:2204.11364` when $S > K - U$. -/
def neededKeyCount (K U : ℕ) : ℕ :=
  if U = 1 then 1
  else if U ≤ K - U + 1 then K
  else if U = K - 1 then K * (K - 1) / 2
  else U + K * (2 * U - K + 1) / 2

/-- Unfolding formula for `neededKeyCount`. -/
lemma neededKeyCount_def (K U : ℕ) :
    neededKeyCount K U =
      if U = 1 then 1
      else if U ≤ K - U + 1 then K
      else if U = K - 1 then K * (K - 1) / 2
      else U + K * (2 * U - K + 1) / 2 :=
  rfl

end CombinatorialSubsets

section SchemeStructure

/-- Two-round `(K, U, S)` information-theoretic secure aggregation protocol over a finite field `F`
with blocklength `L` and uncoded groupwise keys. Only data and measurable/fintype type-level
fields live in this structure; all probability and independence axioms belong to
`IsMeasurableScheme` and `IsFeasible`. -/
@[ext]
structure GroupSecAggScheme (F : Type u) (K U S L : ℕ) where
  /-- Ambient sample space. -/
  Ω : Type w
  /-- Measurable structure on the sample space. -/
  instMeasΩ : MeasurableSpace Ω
  /-- Probability measure on the sample space. -/
  measure : Measure Ω
  /-- Alphabet for the groupwise key indexed by $V \in \binom{[K]}{S}$. -/
  keySpace : GroupSubset K S → Type y
  /-- Finiteness of each key alphabet. -/
  instFinKey : ∀ V, Fintype (keySpace V)
  /-- Measurable structure on each key alphabet. -/
  instMeasKey : ∀ V, MeasurableSpace (keySpace V)
  /-- First-round message alphabet for user `k`. -/
  round1Space : Fin K → Type x
  /-- Finiteness of each first-round message alphabet. -/
  instFinR1 : ∀ k, Fintype (round1Space k)
  /-- Measurable structure on each first-round message alphabet. -/
  instMeasR1 : ∀ k, MeasurableSpace (round1Space k)
  /-- Second-round message alphabet for active user `k ∈ U₁` given first-round survivors `U₁`. -/
  round2Space : (U₁ : ActiveFirstRoundSets K U) → ↥U₁.1 → Type x
  /-- Finiteness of each second-round message alphabet. -/
  instFinR2 : ∀ U₁ k, Fintype (round2Space U₁ k)
  /-- Measurable structure on each second-round message alphabet. -/
  instMeasR2 : ∀ U₁ k, MeasurableSpace (round2Space U₁ k)
  /-- Input random vector $W_k \in F^L$ of user `k`. -/
  input : Fin K → Ω → (Fin L → F)
  /-- Shared groupwise key random variable $Z_V$ for $V \in \binom{[K]}{S}$. -/
  key : ∀ V : GroupSubset K S, Ω → keySpace V
  /-- Deterministic first-round encoder sending `(W_k, Z_k)` to `X_k`. -/
  round1Enc : (k : Fin K) → (Fin L → F) → (Π V : UserKeySubset K S k, keySpace V.1) →
    round1Space k
  /-- Deterministic second-round encoder sending `(W_k, Z_k)` and `U₁` to $Y^{U_1}_k$. -/
  round2Enc : (U₁ : ActiveFirstRoundSets K U) → (k : ↥U₁.1) → (Fin L → F) →
    (Π V : UserKeySubset K S k.1, keySpace V.1) → round2Space U₁ k

section Instances

variable {F : Type u} {K U S L : ℕ} (scheme : GroupSecAggScheme.{u, w, x, y} F K U S L)

/-- Measurable space instance on `scheme.Ω`. -/
instance instMeasSpaceOmega : MeasurableSpace scheme.Ω := scheme.instMeasΩ

/-- Fintype instance on `scheme.keySpace V`. -/
instance instFintypeKey (V : GroupSubset K S) : Fintype (scheme.keySpace V) :=
  scheme.instFinKey V

/-- Measurable space instance on `scheme.keySpace V`. -/
instance instMeasSpaceKey (V : GroupSubset K S) : MeasurableSpace (scheme.keySpace V) :=
  scheme.instMeasKey V

/-- Fintype instance on `scheme.round1Space k`. -/
instance instFintypeRound1 (k : Fin K) : Fintype (scheme.round1Space k) :=
  scheme.instFinR1 k

/-- Measurable space instance on `scheme.round1Space k`. -/
instance instMeasSpaceRound1 (k : Fin K) : MeasurableSpace (scheme.round1Space k) :=
  scheme.instMeasR1 k

/-- Fintype instance on `scheme.round2Space U₁ k`. -/
instance instFintypeRound2 (U₁ : ActiveFirstRoundSets K U) (k : ↥U₁.1) :
    Fintype (scheme.round2Space U₁ k) :=
  scheme.instFinR2 U₁ k

/-- Measurable space instance on `scheme.round2Space U₁ k`. -/
instance instMeasSpaceRound2 (U₁ : ActiveFirstRoundSets K U) (k : ↥U₁.1) :
    MeasurableSpace (scheme.round2Space U₁ k) :=
  scheme.instMeasR2 U₁ k

end Instances

section MessagesAndRates

variable {F : Type u} {K U S L : ℕ}

/-- First-round transmitted message random variable $X_k$ of user `k`. -/
def round1Msg (scheme : GroupSecAggScheme.{u, w, x, y} F K U S L) (k : Fin K) (ω : scheme.Ω) :
    scheme.round1Space k :=
  scheme.round1Enc k (scheme.input k ω) (fun V ↦ scheme.key V.1 ω)

/-- Definitional unfolding of `round1Msg`. -/
lemma round1Msg_def (scheme : GroupSecAggScheme.{u, w, x, y} F K U S L) (k : Fin K)
    (ω : scheme.Ω) :
    round1Msg scheme k ω =
      scheme.round1Enc k (scheme.input k ω) (fun V ↦ scheme.key V.1 ω) :=
  rfl

/-- Second-round transmitted message random variable $Y^{U_1}_k$ of user `k ∈ U₁`. -/
def round2Msg (scheme : GroupSecAggScheme.{u, w, x, y} F K U S L)
    (U₁ : ActiveFirstRoundSets K U) (k : ↥U₁.1) (ω : scheme.Ω) : scheme.round2Space U₁ k :=
  scheme.round2Enc U₁ k (scheme.input k.1 ω) (fun V ↦ scheme.key V.1 ω)

/-- Definitional unfolding of `round2Msg`. -/
lemma round2Msg_def (scheme : GroupSecAggScheme.{u, w, x, y} F K U S L)
    (U₁ : ActiveFirstRoundSets K U) (k : ↥U₁.1) (ω : scheme.Ω) :
    round2Msg scheme U₁ k ω =
      scheme.round2Enc U₁ k (scheme.input k.1 ω) (fun V ↦ scheme.key V.1 ω) :=
  rfl

/-- Base-`q` symbol length $|X_k| = \log_{|F|} |\mathcal{X}_k|$ of user `k`'s first-round
message alphabet. -/
def round1Len (F : Type u) [Fintype F] (scheme : GroupSecAggScheme.{u, w, x, y} F K U S L)
    (k : Fin K) : ℝ :=
  Real.log (Fintype.card (scheme.round1Space k)) / Real.log (Fintype.card F)

/-- Definitional unfolding of `round1Len`. -/
lemma round1Len_def (F : Type u) [Fintype F] (scheme : GroupSecAggScheme.{u, w, x, y} F K U S L)
    (k : Fin K) :
    round1Len F scheme k =
      Real.log (Fintype.card (scheme.round1Space k)) / Real.log (Fintype.card F) :=
  rfl

/-- Base-`q` symbol length $|Y^{U_1}_k| = \log_{|F|} |\mathcal{Y}^{U_1}_k|$ of user `k`'s
second-round message alphabet. -/
def round2Len (F : Type u) [Fintype F] (scheme : GroupSecAggScheme.{u, w, x, y} F K U S L)
    (U₁ : ActiveFirstRoundSets K U) (k : ↥U₁.1) : ℝ :=
  Real.log (Fintype.card (scheme.round2Space U₁ k)) / Real.log (Fintype.card F)

/-- Definitional unfolding of `round2Len`. -/
lemma round2Len_def (F : Type u) [Fintype F] (scheme : GroupSecAggScheme.{u, w, x, y} F K U S L)
    (U₁ : ActiveFirstRoundSets K U) (k : ↥U₁.1) :
    round2Len F scheme U₁ k =
      Real.log (Fintype.card (scheme.round2Space U₁ k)) / Real.log (Fintype.card F) :=
  rfl

/-- First-round communication rate $R_1 := \max_{k \in [K]} |X_k| / L$. -/
def round1Rate (F : Type u) [Fintype F] (scheme : GroupSecAggScheme.{u, w, x, y} F K U S L) : ℝ :=
  sSup (Set.range fun k : Fin K ↦ round1Len F scheme k / (L : ℝ))

/-- Definitional unfolding of `round1Rate`. -/
lemma round1Rate_def (F : Type u) [Fintype F] (scheme : GroupSecAggScheme.{u, w, x, y} F K U S L) :
    round1Rate F scheme = sSup (Set.range fun k : Fin K ↦ round1Len F scheme k / (L : ℝ)) :=
  rfl

/-- Second-round communication rate
$R_2 := \max_{U_1 \subseteq [K] : |U_1| \ge U} \max_{k \in U_1} |Y^{U_1}_k| / L$. -/
def round2Rate (F : Type u) [Fintype F] (scheme : GroupSecAggScheme.{u, w, x, y} F K U S L) : ℝ :=
  sSup (Set.range fun p : Σ U₁ : ActiveFirstRoundSets K U, ↥U₁.1 ↦
    round2Len F scheme p.1 p.2 / (L : ℝ))

/-- Definitional unfolding of `round2Rate`. -/
lemma round2Rate_def (F : Type u) [Fintype F] (scheme : GroupSecAggScheme.{u, w, x, y} F K U S L) :
    round2Rate F scheme =
      sSup (Set.range fun p : Σ U₁ : ActiveFirstRoundSets K U, ↥U₁.1 ↦
        round2Len F scheme p.1 p.2 / (L : ℝ)) :=
  rfl

end MessagesAndRates

section FeasibilityAndCapacity

/-- Regularity and measurability axioms for `scheme`: discrete measurable singletons on `F` and
all finite key and message alphabets, a probability measure on `Ω`, and measurable inputs, keys,
and encoders. -/
def IsMeasurableScheme {F : Type u} [MeasurableSpace F]
    {K U S L : ℕ} (scheme : GroupSecAggScheme.{u, w, x, y} F K U S L) : Prop :=
  MeasurableSingletonClass F ∧
  @IsProbabilityMeasure scheme.Ω scheme.instMeasΩ scheme.measure ∧
  (∀ V : GroupSubset K S, @MeasurableSingletonClass (scheme.keySpace V) (scheme.instMeasKey V)) ∧
  (∀ k : Fin K, @MeasurableSingletonClass (scheme.round1Space k) (scheme.instMeasR1 k)) ∧
  (∀ (U₁ : ActiveFirstRoundSets K U) (k : ↥U₁.1),
    @MeasurableSingletonClass (scheme.round2Space U₁ k) (scheme.instMeasR2 U₁ k)) ∧
  (∀ k : Fin K, @Measurable scheme.Ω (Fin L → F) scheme.instMeasΩ _ (scheme.input k)) ∧
  (∀ V : GroupSubset K S,
    @Measurable scheme.Ω (scheme.keySpace V) scheme.instMeasΩ (scheme.instMeasKey V)
      (scheme.key V)) ∧
  (∀ k : Fin K,
    @Measurable ((Fin L → F) × (Π V : UserKeySubset K S k, scheme.keySpace V.1))
      (scheme.round1Space k) _ (scheme.instMeasR1 k)
      fun p ↦ scheme.round1Enc k p.1 p.2) ∧
  (∀ (U₁ : ActiveFirstRoundSets K U) (k : ↥U₁.1),
    @Measurable ((Fin L → F) × (Π V : UserKeySubset K S k.1, scheme.keySpace V.1))
      (scheme.round2Space U₁ k) _ (scheme.instMeasR2 U₁ k)
      fun p ↦ scheme.round2Enc U₁ k p.1 p.2)

/-- Uniform i.i.d. input vectors $W_k \sim \mathrm{Unif}(F^L)$ for all $k \in [K]$. -/
def HasUniformInputs {F : Type u} [Fintype F] [Nonempty F] [MeasurableSpace F]
    {K U S L : ℕ} (scheme : GroupSecAggScheme.{u, w, x, y} F K U S L) : Prop :=
  ∀ k : Fin K, scheme.measure.map (scheme.input k) = (PMF.uniformFintype (Fin L → F)).toMeasure

/-- Unfolding equivalence for `HasUniformInputs`. -/
lemma hasUniformInputs_iff {F : Type u} [Fintype F] [Nonempty F] [MeasurableSpace F]
    {K U S L : ℕ} (scheme : GroupSecAggScheme.{u, w, x, y} F K U S L) :
    HasUniformInputs scheme ↔
      ∀ k : Fin K, scheme.measure.map (scheme.input k) =
        (PMF.uniformFintype (Fin L → F)).toMeasure :=
  Iff.rfl

/-- Equation `(1)`: joint entropy of all groupwise keys `(Z_V)` and all input vectors `(W_k)`
equals the sum of their individual entropies, expressing mutual independence of keys and inputs. -/
def HasIndependentKeys {F : Type u} [Fintype F] [MeasurableSpace F]
    {K U S L : ℕ} (scheme : GroupSecAggScheme.{u, w, x, y} F K U S L) : Prop :=
  entQ F (fun ω ↦ (fun V : GroupSubset K S ↦ scheme.key V ω, fun k : Fin K ↦ scheme.input k ω))
      scheme.measure =
    (∑ V : GroupSubset K S, entQ F (scheme.key V) scheme.measure) +
      ∑ k : Fin K, entQ F (scheme.input k) scheme.measure

/-- Unfolding equivalence for `HasIndependentKeys`. -/
lemma hasIndependentKeys_iff {F : Type u} [Fintype F] [MeasurableSpace F]
    {K U S L : ℕ} (scheme : GroupSecAggScheme.{u, w, x, y} F K U S L) :
    HasIndependentKeys scheme ↔
      entQ F (fun ω ↦ (fun V : GroupSubset K S ↦ scheme.key V ω,
          fun k : Fin K ↦ scheme.input k ω)) scheme.measure =
        (∑ V : GroupSubset K S, entQ F (scheme.key V) scheme.measure) +
          ∑ k : Fin K, entQ F (scheme.input k) scheme.measure :=
  Iff.rfl

/-- Equation `(4)`: decodability of $\sum_{k \in U_1} W_k$ from $(X_{k_1} : k_1 \in U_1)$ and
$(Y^{U_1}_{k_2} : k_2 \in U_2)$ for all surviving user sets $U_2 \subseteq U_1 \subseteq [K]$
with $|U_1| \ge |U_2| \ge U$. -/
def IsDecodable {F : Type u} [Field F] [Fintype F] [MeasurableSpace F]
    {K U S L : ℕ} (scheme : GroupSecAggScheme.{u, w, x, y} F K U S L) : Prop :=
  ∀ (U₁ : ActiveFirstRoundSets K U) (U₂ : ActiveSecondRoundSets K U U₁),
    condEntQ F (fun ω ↦ ∑ k ∈ U₁.1, scheme.input k ω)
      (fun ω ↦ (fun k : ↥U₁.1 ↦ round1Msg scheme k.1 ω,
        fun k : ↥U₂.1 ↦ round2Msg scheme U₁ ⟨k.1, U₂.2.1 k.2⟩ ω))
      scheme.measure = 0

/-- Unfolding equivalence for `IsDecodable`. -/
lemma isDecodable_iff {F : Type u} [Field F] [Fintype F] [MeasurableSpace F]
    {K U S L : ℕ} (scheme : GroupSecAggScheme.{u, w, x, y} F K U S L) :
    IsDecodable scheme ↔
      ∀ (U₁ : ActiveFirstRoundSets K U) (U₂ : ActiveSecondRoundSets K U U₁),
        condEntQ F (fun ω ↦ ∑ k ∈ U₁.1, scheme.input k ω)
          (fun ω ↦ (fun k : ↥U₁.1 ↦ round1Msg scheme k.1 ω,
            fun k : ↥U₂.1 ↦ round2Msg scheme U₁ ⟨k.1, U₂.2.1 k.2⟩ ω))
          scheme.measure = 0 :=
  Iff.rfl

/-- Equation `(5)`: information-theoretic security constraint
$I_q(W_1, \dots, W_K ; X_1, \dots, X_K, (Y^{U_1}_k : k \in U_1) \mid \sum_{k \in U_1} W_k) = 0$
for every first-round surviving user set $U_1 \subseteq [K]$ with $|U_1| \ge U$. -/
def IsSecure {F : Type u} [Field F] [Fintype F] [MeasurableSpace F]
    {K U S L : ℕ} (scheme : GroupSecAggScheme.{u, w, x, y} F K U S L) : Prop :=
  ∀ U₁ : ActiveFirstRoundSets K U,
    condMutQ F (fun ω (k : Fin K) ↦ scheme.input k ω)
      (fun ω ↦ (fun k : Fin K ↦ round1Msg scheme k ω,
        fun k : ↥U₁.1 ↦ round2Msg scheme U₁ k ω))
      (fun ω ↦ ∑ k ∈ U₁.1, scheme.input k ω)
      scheme.measure = 0

/-- Unfolding equivalence for `IsSecure`. -/
lemma isSecure_iff {F : Type u} [Field F] [Fintype F] [MeasurableSpace F]
    {K U S L : ℕ} (scheme : GroupSecAggScheme.{u, w, x, y} F K U S L) :
    IsSecure scheme ↔
      ∀ U₁ : ActiveFirstRoundSets K U,
        condMutQ F (fun ω (k : Fin K) ↦ scheme.input k ω)
          (fun ω ↦ (fun k : Fin K ↦ round1Msg scheme k ω,
            fun k : ↥U₁.1 ↦ round2Msg scheme U₁ k ω))
          (fun ω ↦ ∑ k ∈ U₁.1, scheme.input k ω)
          scheme.measure = 0 :=
  Iff.rfl

/-- Complete feasibility of a `(K, U, S)` uncoded groupwise-key secure aggregation scheme. -/
def IsFeasible {F : Type u} [Field F] [Fintype F] [MeasurableSpace F]
    {K U S L : ℕ} (scheme : GroupSecAggScheme.{u, w, x, y} F K U S L) : Prop :=
  IsMeasurableScheme scheme ∧ HasUniformInputs scheme ∧ HasIndependentKeys scheme ∧
    IsDecodable scheme ∧ IsSecure scheme

/-- Unfolding lemma for `IsFeasible`. -/
lemma isFeasible_iff {F : Type u} [Field F] [Fintype F] [MeasurableSpace F]
    {K U S L : ℕ} (scheme : GroupSecAggScheme.{u, w, x, y} F K U S L) :
    IsFeasible scheme ↔
      IsMeasurableScheme scheme ∧ HasUniformInputs scheme ∧ HasIndependentKeys scheme ∧
        IsDecodable scheme ∧ IsSecure scheme :=
  Iff.rfl

/-- A rate tuple `(R₁, R₂)` is achievable for `(K, U, S)` over `F` if there exists a positive
blocklength `L > 0` and a feasible scheme attaining communication rates `(R₁, R₂)`. -/
def Achievable (F : Type u) [Field F] [Fintype F] [MeasurableSpace F]
    (K U S : ℕ) (R₁ R₂ : ℝ) : Prop :=
  ∃ (L : ℕ) (_ : 0 < L) (scheme : GroupSecAggScheme.{u, u, u, u} F K U S L),
    IsFeasible scheme ∧ round1Rate F scheme = R₁ ∧ round2Rate F scheme = R₂

/-- Unfolding equivalence for `Achievable`. -/
lemma achievable_iff (F : Type u) [Field F] [Fintype F] [MeasurableSpace F]
    (K U S : ℕ) (R₁ R₂ : ℝ) :
    Achievable F K U S R₁ R₂ ↔
      ∃ (L : ℕ) (_ : 0 < L) (scheme : GroupSecAggScheme.{u, u, u, u} F K U S L),
        IsFeasible scheme ∧ round1Rate F scheme = R₁ ∧ round2Rate F scheme = R₂ :=
  Iff.rfl

/-- The capacity region $\mathcal{R}^\star$ of the `(K, U, S)` secure aggregation problem with
uncoded groupwise keys: the topological closure in $\mathbb{R}^2$ of all achievable rate tuples. -/
def CapacityRegion (F : Type u) [Field F] [Fintype F] [MeasurableSpace F]
    (K U S : ℕ) : Set (ℝ × ℝ) :=
  closure { p : ℝ × ℝ | Achievable F K U S p.1 p.2 }

/-- Definitional unfolding of `CapacityRegion`. -/
lemma capacityRegion_def (F : Type u) [Field F] [Fintype F] [MeasurableSpace F]
    (K U S : ℕ) :
    CapacityRegion F K U S = closure { p : ℝ × ℝ | Achievable F K U S p.1 p.2 } :=
  rfl

end FeasibilityAndCapacity

end SchemeStructure

end Papers.arxiv_2204_11364
