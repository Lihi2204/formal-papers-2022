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

public import Papers.arxiv_2204_11364.MonotonicityAndRates

/-!
# General Two-Round Linear Coding Scheme and Security Proof

General `(K, U, S)` two-round linear coding scheme for `S = K - U + 1` over a finite field `F`
via a finite extension `E / F` of degree `d` (`e : E ≃ₗ[F] (Fin d → F)`), replication factor
`m ≥ 1`, and padding `(p₁, p₂)` (`arXiv:2204.11364`). All proofs use standard Lean axioms.

## Main declarations

- Vectorization and key extraction: `vecIdxEquiv`, `vecEquiv`, `LinearKeySpace`, `LinearOmega`,
  `keyExtract`, `codedKey`.
- Scheme construction and algebraic target: `linearSecAggScheme`, `linearFTask`.
- Feasibility, rates, key count, and capacity region: `linearSecAggScheme_isMeasurableScheme`,
  `linearSecAggScheme_hasUniformInputs`, `linearSecAggScheme_hasIndependentKeys`,
  `linearSecAggScheme_isDecodable`, `linearSecAggScheme_isSecure`,
  `linearSecAggScheme_isFeasible`, `linearSecAggScheme_round1Rate`,
  `linearSecAggScheme_round2Rate`, `linearSecAggScheme_activeKeyCard_le`,
  `linearSecAggScheme_activeKeyCard_eq`, `capacityRegion_superset_of_linearCoding`.

## Source correspondence

- `secure_aggregation_with_groupwise_keys_v7.tex`:
  - Section IV: field-extension vectorization,
    first-round transmission `\eqref{eq:transmission of X_k,j}`, full-rank condition
    `\eqref{eq:full rank constraint}`, coded keys `\eqref{eq:def of coded key}`, second-round
    interference target `\eqref{eq:second round recover}` and transmission
    `\eqref{eq:transmission of Y_k}`, null-space condition
    `\eqref{eq:constraint of a for null space}`, decodability `\eqref{eq:decodability constraint}`.
  - Appendix C: first-round independence
    `\eqref{eq:formal proof of Xk security}` and overall security `\eqref{eq:XindpendW}`–
    `\eqref{eq:FfunctionXW}`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators
open MeasureTheory ProbabilityTheory InformationTheory

namespace Papers.arxiv_2204_11364

universe u v

/-! ### 1. Vectorization, key spaces, and coded keys -/

section Carriers

/-- Index equivalence identifying `(Fin m × Fin U) × Fin d` with `Fin (m * U * d)`. -/
@[expose] def vecIdxEquiv (m U d : ℕ) : (Fin m × Fin U) × Fin d ≃ Fin (m * U * d) :=
  (finProdFinEquiv.prodCongr (Equiv.refl (Fin d))).trans finProdFinEquiv

/-- Vectorization equivalence between `(Fin m → Fin U → Fin d → F)` and `Fin (m * U * d) → F`. -/
@[expose] def vecEquiv (m U d : ℕ) (F : Type u) :
    (Fin m → Fin U → Fin d → F) ≃ (Fin (m * U * d) → F) where
  toFun f p := let q := (vecIdxEquiv m U d).symm p; f q.1.1 q.1.2 q.2
  invFun g t j c := g (vecIdxEquiv m U d ((t, j), c))
  left_inv _ := by ext t j c; simp
  right_inv _ := by ext p; simp

/-- Unfolding formula for `vecEquiv`. -/
lemma vecEquiv_def (m U d : ℕ) (F : Type u) :
    (vecEquiv m U d F : (Fin m → Fin U → Fin d → F) → Fin (m * U * d) → F) =
      fun f p ↦ let q := (vecIdxEquiv m U d).symm p; f q.1.1 q.1.2 q.2 := rfl

@[simp] lemma vecEquiv_apply (m U d : ℕ) {F : Type u} (f : Fin m → Fin U → Fin d → F)
    (p : Fin (m * U * d)) :
    vecEquiv m U d F f p = let q := (vecIdxEquiv m U d).symm p; f q.1.1 q.1.2 q.2 := rfl

@[simp] lemma vecEquiv_symm_apply (m U d : ℕ) {F : Type u} (g : Fin (m * U * d) → F)
    (t : Fin m) (j : Fin U) (c : Fin d) :
    (vecEquiv m U d F).symm g t j c = g (vecIdxEquiv m U d ((t, j), c)) := rfl

lemma vecEquiv_symm_sum {ι : Type*} (m U d : ℕ) {F : Type u} [AddCommMonoid F]
    (s : Finset ι) (g : ι → Fin (m * U * d) → F) (t : Fin m) (j : Fin U) :
    (vecEquiv m U d F).symm (∑ k ∈ s, g k) t j =
      ∑ k ∈ s, (vecEquiv m U d F).symm (g k) t j := by
  ext c; simp only [vecEquiv_symm_apply, Finset.sum_apply]

/-- Key alphabet for subset `V`: one `(↥V.1 → Fin m → Fin d → F)` block if `V ∈ activeV`, and a
`Fin 0`-indexed singleton otherwise. -/
abbrev LinearKeySpace (F : Type u) {K S : ℕ} (activeV : Finset (GroupSubset K S))
    (m d : ℕ) (V : GroupSubset K S) : Type u :=
  Fin (if V ∈ activeV then 1 else 0) → ↥V.1 → Fin m → Fin d → F

/-- Ambient sample space `(W, Z)` for the linear coding scheme. -/
abbrev LinearOmega (F : Type u) {K U : ℕ}
    (activeV : Finset (GroupSubset K (K - U + 1))) (m d : ℕ) : Type u :=
  (Fin K → Fin (m * U * d) → F) ×
    (Π V : GroupSubset K (K - U + 1), LinearKeySpace F activeV m d V)

section KeyOps

variable {F : Type u} [Field F] {E : Type v} [Field E] [Algebra F E]
variable {K U S m d : ℕ} (activeV : Finset (GroupSubset K S)) (e : E ≃ₗ[F] (Fin d → F))

/-- Extract the extension-field key symbol `Z_{V, k₁, t} ∈ E` (returning `0` if `V ∉ activeV`). -/
@[expose] def keyExtract (V : GroupSubset K S) (z : LinearKeySpace F activeV m d V)
    (k₁ : ↥V.1) (t : Fin m) : E :=
  if hV : V ∈ activeV then e.symm (z ⟨0, by simp [hV]⟩ k₁ t) else 0

/-- Unfolding formula for `keyExtract`. -/
lemma keyExtract_def (V : GroupSubset K S) (z : LinearKeySpace F activeV m d V)
    (k₁ : ↥V.1) (t : Fin m) :
    keyExtract activeV e V z k₁ t =
      if hV : V ∈ activeV then e.symm (z ⟨0, by simp [hV]⟩ k₁ t) else 0 := rfl

@[simp] lemma keyExtract_of_mem {V : GroupSubset K S} (hV : V ∈ activeV)
    (z : LinearKeySpace F activeV m d V) (k₁ : ↥V.1) (t : Fin m) :
    keyExtract activeV e V z k₁ t = e.symm (z ⟨0, by simp [hV]⟩ k₁ t) := dite_eq_left hV

@[simp] lemma keyExtract_of_notMem {V : GroupSubset K S} (hV : V ∉ activeV)
    (z : LinearKeySpace F activeV m d V) (k₁ : ↥V.1) (t : Fin m) :
    keyExtract activeV e V z k₁ t = 0 := dite_eq_right hV

@[simp] lemma keyExtract_zero (V : GroupSubset K S) (k₁ : ↥V.1) (t : Fin m) :
    keyExtract activeV e V 0 k₁ t = 0 := by by_cases hV : V ∈ activeV <;> simp [hV]

@[simp] lemma keyExtract_add (V : GroupSubset K S) (z₁ z₂ : LinearKeySpace F activeV m d V)
    (k₁ : ↥V.1) (t : Fin m) :
    keyExtract activeV e V (z₁ + z₂) k₁ t =
      keyExtract activeV e V z₁ k₁ t + keyExtract activeV e V z₂ k₁ t := by
  by_cases hV : V ∈ activeV <;> simp [hV, Pi.add_apply, map_add]

/-- Coded key $Z^{U_1}_V := \sum_{k_1 \in V \cap U_1} Z_{V, k_1}$ for active subset `U₁`. -/
@[expose] def codedKey (U₁ : ActiveFirstRoundSets K U) (V : GroupSubset K S)
    (z : LinearKeySpace F activeV m d V) (t : Fin m) : E :=
  ∑ k₁ ∈ (V.1 ∩ U₁.1).attach, keyExtract activeV e V z ⟨k₁.1, (Finset.mem_inter.mp k₁.2).1⟩ t

/-- Unfolding formula for `codedKey`. -/
lemma codedKey_def (U₁ : ActiveFirstRoundSets K U) (V : GroupSubset K S)
    (z : LinearKeySpace F activeV m d V) (t : Fin m) :
    codedKey activeV e U₁ V z t =
      ∑ k₁ ∈ (V.1 ∩ U₁.1).attach,
        keyExtract activeV e V z ⟨k₁.1, (Finset.mem_inter.mp k₁.2).1⟩ t := rfl

private lemma sum_active_keyExtract_eq_codedKey (U₁ : ActiveFirstRoundSets K U)
    (V : GroupSubset K S) (z : LinearKeySpace F activeV m d V) (c : E) (t : Fin m) :
    (∑ k ∈ U₁.1, if hk : k ∈ V.1 then c * keyExtract activeV e V z ⟨k, hk⟩ t else 0) =
      c * codedKey activeV e U₁ V z t := by
  classical
  rw [codedKey_def, Finset.mul_sum]
  have h1 : (∑ k ∈ U₁.1, if hk : k ∈ V.1 then c * keyExtract activeV e V z ⟨k, hk⟩ t else 0) =
      ∑ k ∈ U₁.1 with k ∈ V.1,
        if hk : k ∈ V.1 then c * keyExtract activeV e V z ⟨k, hk⟩ t else 0 := by
    rw [Finset.sum_filter_of_ne (p := fun k ↦ k ∈ V.1)]
    intro k _ hne; by_contra hnot; exact hne (dite_eq_right hnot)
  have hfilt : U₁.1.filter (fun k ↦ k ∈ V.1) = V.1 ∩ U₁.1 := by
    ext k; simp [Finset.mem_inter, and_comm]
  rw [h1, hfilt, ← Finset.sum_attach (V.1 ∩ U₁.1)]
  exact Finset.sum_congr rfl fun k₁ _ ↦ dite_eq_left (Finset.mem_inter.mp k₁.2).1

end KeyOps

end Carriers

/-! ### 2. Linear coding scheme construction and algebraic identities -/

section SchemeConstruction

/-- General `(K, U, K - U + 1)` two-round linear coding scheme over `F` using field extension
`E / F`, replication `m`, padding `(p₁, p₂)`, active key set `activeV`, key coefficients `a`,
and second-round decoding coefficients `s`. -/
def linearSecAggScheme
    (F : Type u) [Field F] [Fintype F] [MeasurableSpace F]
    {K U d : ℕ} (m p₁ p₂ : ℕ)
    {E : Type v} [Field E] [Algebra F E] (e : E ≃ₗ[F] (Fin d → F))
    (activeV : Finset (GroupSubset K (K - U + 1)))
    (a : GroupSubset K (K - U + 1) → Fin U → E) (s : Fin K → Fin U → E) :
    GroupSecAggScheme.{u, u, u, u} F K U (K - U + 1) (m * U * d) where
  Ω := LinearOmega F activeV m d
  instMeasΩ := inferInstance
  measure := (PMF.uniformFintype (LinearOmega F activeV m d)).toMeasure
  keySpace := fun V ↦ LinearKeySpace F activeV m d V
  instFinKey := fun _ ↦ inferInstance
  instMeasKey := fun _ ↦ inferInstance
  round1Space := fun _ ↦ (Fin m → Fin U → (Fin d → F)) × (Fin p₁ → F)
  instFinR1 := fun _ ↦ inferInstance
  instMeasR1 := fun _ ↦ inferInstance
  round2Space := fun _ _ ↦ (Fin m → (Fin d → F)) × (Fin p₂ → F)
  instFinR2 := fun _ _ ↦ inferInstance
  instMeasR2 := fun _ _ ↦ inferInstance
  input := fun k ω ↦ ω.1 k
  key := fun V ω ↦ ω.2 V
  round1Enc := fun k w zk ↦
    ((fun t j ↦ e (e.symm ((vecEquiv m U d F).symm w t j) +
      ∑ V : UserKeySubset K (K - U + 1) k,
        a V.1 j * keyExtract activeV e V.1 (zk V) ⟨k, V.2⟩ t)), 0)
  round2Enc := fun U₁ k _ zk ↦
    ((fun t ↦ e (∑ V : UserKeySubset K (K - U + 1) k.1,
      (s k.1 ⬝ᵥ a V.1) * codedKey activeV e U₁ V.1 (zk V) t)), 0)

/-- Second-round interference target $F^{U_1}_{t, j} = \sum_V a_{V, j} Z^{U_1}_{V, t}$. -/
@[expose] def linearFTask
    (F : Type u) [Field F] {K U d : ℕ} (m : ℕ)
    {E : Type v} [Field E] [Algebra F E] (e : E ≃ₗ[F] (Fin d → F))
    (activeV : Finset (GroupSubset K (K - U + 1)))
    (a : GroupSubset K (K - U + 1) → Fin U → E)
    (U₁ : ActiveFirstRoundSets K U)
    (z : Π V : GroupSubset K (K - U + 1), LinearKeySpace F activeV m d V)
    (t : Fin m) (j : Fin U) : E :=
  ∑ V : GroupSubset K (K - U + 1), a V j * codedKey activeV e U₁ V (z V) t

/-- Unfolding formula for `linearFTask`. -/
lemma linearFTask_def
    (F : Type u) [Field F] {K U d : ℕ} (m : ℕ)
    {E : Type v} [Field E] [Algebra F E] (e : E ≃ₗ[F] (Fin d → F))
    (activeV : Finset (GroupSubset K (K - U + 1)))
    (a : GroupSubset K (K - U + 1) → Fin U → E)
    (U₁ : ActiveFirstRoundSets K U)
    (z : Π V : GroupSubset K (K - U + 1), LinearKeySpace F activeV m d V)
    (t : Fin m) (j : Fin U) :
    linearFTask F m e activeV a U₁ z t j =
      ∑ V : GroupSubset K (K - U + 1), a V j * codedKey activeV e U₁ V (z V) t := rfl

section SchemeCore

variable (F : Type u) [Field F] [Fintype F] [MeasurableSpace F]
variable {K U d : ℕ} (m p₁ p₂ : ℕ)
variable {E : Type v} [Field E] [Algebra F E] (e : E ≃ₗ[F] (Fin d → F))
variable (activeV : Finset (GroupSubset K (K - U + 1)))
variable (a : GroupSubset K (K - U + 1) → Fin U → E) (s : Fin K → Fin U → E)

private def r1Fst (k : Fin K)
    (x : (linearSecAggScheme F m p₁ p₂ e activeV a s).round1Space k) :
    Fin m → Fin U → Fin d → F := x.1

private def r2Fst (U₁ : ActiveFirstRoundSets K U) (k : ↥U₁.1)
    (y : (linearSecAggScheme F m p₁ p₂ e activeV a s).round2Space U₁ k) :
    Fin m → Fin d → F := y.1

private def keyOf (ω : (linearSecAggScheme F m p₁ p₂ e activeV a s).Ω)
    (V : GroupSubset K (K - U + 1)) : LinearKeySpace F activeV m d V := ω.2 V

private lemma round1Msg_fst_apply (k : Fin K)
    (ω : (linearSecAggScheme F m p₁ p₂ e activeV a s).Ω) (t : Fin m) (j : Fin U) :
    r1Fst F m p₁ p₂ e activeV a s k
        (round1Msg (linearSecAggScheme F m p₁ p₂ e activeV a s) k ω) t j =
      (vecEquiv m U d F).symm ((linearSecAggScheme F m p₁ p₂ e activeV a s).input k ω) t j +
        e (∑ V : UserKeySubset K (K - U + 1) k,
          a V.1 j * keyExtract activeV e V.1 (keyOf F m p₁ p₂ e activeV a s ω V.1) ⟨k, V.2⟩ t) := by
  change e (e.symm ((vecEquiv m U d F).symm (ω.1 k) t j) +
      ∑ V : UserKeySubset K (K - U + 1) k,
        a V.1 j * keyExtract activeV e V.1 (ω.2 V.1) ⟨k, V.2⟩ t) = _
  rw [map_add, e.apply_symm_apply]; rfl

private lemma sum_userKeySubset {M : Type*} [AddCommMonoid M] {K S : ℕ} (k : Fin K)
    (g : ∀ V : GroupSubset K S, k ∈ V.1 → M) :
    (∑ V : UserKeySubset K S k, g V.1 V.2) =
      ∑ V : GroupSubset K S, if hk : k ∈ V.1 then g V hk else 0 := by
  classical
  have hbij : (∑ V : UserKeySubset K S k, g V.1 V.2) =
      ∑ V ∈ Finset.univ.filter (fun V : GroupSubset K S ↦ k ∈ V.1),
        if hk : k ∈ V.1 then g V hk else 0 :=
    Finset.sum_bij (fun V _ ↦ V.1) (fun V _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, V.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun V hV ↦ ⟨⟨V, (Finset.mem_filter.mp hV).2⟩, Finset.mem_univ _, rfl⟩)
      (fun V _ ↦ (dite_eq_left V.2).symm)
  rw [hbij]
  refine Finset.sum_filter_of_ne (p := fun V : GroupSubset K S ↦ k ∈ V.1) fun V _ hne ↦ ?_
  by_contra hnot; exact hne (dite_eq_right hnot)

private lemma sum_round1Msg_fst (U₁ : ActiveFirstRoundSets K U)
    (ω : (linearSecAggScheme F m p₁ p₂ e activeV a s).Ω) (t : Fin m) (j : Fin U) :
    (∑ k ∈ U₁.1, r1Fst F m p₁ p₂ e activeV a s k
        (round1Msg (linearSecAggScheme F m p₁ p₂ e activeV a s) k ω) t j) =
      (vecEquiv m U d F).symm
          (∑ k ∈ U₁.1, (linearSecAggScheme F m p₁ p₂ e activeV a s).input k ω) t j +
        e (linearFTask F m e activeV a U₁ (keyOf F m p₁ p₂ e activeV a s ω) t j) := by
  classical
  have hterm : ∀ k : Fin K,
      r1Fst F m p₁ p₂ e activeV a s k
          (round1Msg (linearSecAggScheme F m p₁ p₂ e activeV a s) k ω) t j =
        (vecEquiv m U d F).symm
            ((linearSecAggScheme F m p₁ p₂ e activeV a s).input k ω) t j +
          e (∑ V : GroupSubset K (K - U + 1), if hk : k ∈ V.1 then
            a V j * keyExtract activeV e V (keyOf F m p₁ p₂ e activeV a s ω V) ⟨k, hk⟩ t
            else 0) := fun k ↦ by
    rw [round1Msg_fst_apply]; congr 2
    exact sum_userKeySubset k fun V hk ↦
      a V j * keyExtract activeV e V (keyOf F m p₁ p₂ e activeV a s ω V) ⟨k, hk⟩ t
  simp_rw [hterm, Finset.sum_add_distrib]; congr 1
  · rw [vecEquiv_symm_sum]
  · rw [← map_sum, Finset.sum_comm, linearFTask_def]; congr 1
    exact Finset.sum_congr rfl fun V _ ↦ sum_active_keyExtract_eq_codedKey activeV e U₁ V
      (keyOf F m p₁ p₂ e activeV a s ω V) (a V j) t

private lemma round2Msg_fst_eq
    (hnull : ∀ (k : Fin K) (V : GroupSubset K (K - U + 1)), k ∉ V.1 → s k ⬝ᵥ a V = 0)
    (U₁ : ActiveFirstRoundSets K U) (k : ↥U₁.1)
    (ω : (linearSecAggScheme F m p₁ p₂ e activeV a s).Ω) (t : Fin m) :
    r2Fst F m p₁ p₂ e activeV a s U₁ k
        (round2Msg (linearSecAggScheme F m p₁ p₂ e activeV a s) U₁ k ω) t =
      e (∑ j : Fin U, s k.1 j *
        linearFTask F m e activeV a U₁ (keyOf F m p₁ p₂ e activeV a s ω) t j) := by
  classical
  change e (∑ V : UserKeySubset K (K - U + 1) k.1,
      (s k.1 ⬝ᵥ a V.1) * codedKey activeV e U₁ V.1 (ω.2 V.1) t) = _; congr 1
  rw [sum_userKeySubset k.1 fun V _ ↦ (s k.1 ⬝ᵥ a V) * codedKey activeV e U₁ V (ω.2 V) t]
  have hsub : (∑ V : GroupSubset K (K - U + 1), if _ : k.1 ∈ V.1 then
        (s k.1 ⬝ᵥ a V) * codedKey activeV e U₁ V (ω.2 V) t else 0) =
      ∑ V : GroupSubset K (K - U + 1),
        (s k.1 ⬝ᵥ a V) * codedKey activeV e U₁ V (ω.2 V) t :=
    Finset.sum_congr rfl fun V _ ↦ by
      by_cases hk : k.1 ∈ V.1
      · exact dite_eq_left hk
      · rw [dite_eq_right hk, hnull k.1 V hk, zero_mul]
  rw [hsub]; simp_rw [dotProduct, Finset.sum_mul, linearFTask_def, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun V _ ↦ ?_
  change _ = s k.1 j * (a V j * codedKey activeV e U₁ V (ω.2 V) t); ring

end SchemeCore

end SchemeConstruction

/-! ### 3. Measurability, uniform marginals, and key independence -/

section UniformAndIndependent

private lemma entQ_uniformFintype {F : Type u} [Fintype F]
    {Ω' α : Type*} [MeasurableSpace Ω'] [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {U : Ω' → α} {P : Measure Ω'}
    (hmap : P.map U = (PMF.uniformFintype α).toMeasure) :
    entQ F U P = Real.log (Fintype.card α) / Real.log (Fintype.card F) := by
  rw [entQ_def, shannonEntropyRVReal_def, hmap, shannonEntropyReal_toMeasure,
    (pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype α)).mpr rfl]

variable (F : Type u) [Field F] [Fintype F] [MeasurableSpace F] [MeasurableSingletonClass F]
variable {K U d : ℕ} (m p₁ p₂ : ℕ)
variable {E : Type v} [Field E] [Algebra F E] (e : E ≃ₗ[F] (Fin d → F))
variable (activeV : Finset (GroupSubset K (K - U + 1)))
variable (a : GroupSubset K (K - U + 1) → Fin U → E) (s : Fin K → Fin U → E)

/-- The linear coding scheme satisfies all measurability axioms. -/
theorem linearSecAggScheme_isMeasurableScheme :
    IsMeasurableScheme (linearSecAggScheme F m p₁ p₂ e activeV a s) := by
  dsimp only [linearSecAggScheme]
  exact ⟨inferInstance, PMF.toMeasure.isProbabilityMeasure _, fun _ ↦ inferInstance,
    fun _ ↦ inferInstance, fun _ _ ↦ inferInstance, fun _ ↦ measurable_of_finite _,
    fun _ ↦ measurable_of_finite _, fun _ ↦ measurable_of_finite _,
    fun _ _ ↦ measurable_of_finite _⟩

/-- Every user input `W_k` in the linear coding scheme is uniformly distributed on `F^L`. -/
theorem linearSecAggScheme_hasUniformInputs :
    HasUniformInputs (linearSecAggScheme F m p₁ p₂ e activeV a s) := by
  classical
  rw [hasUniformInputs_iff]; intro k
  let φ : LinearOmega F activeV m d →+ (Fin (m * U * d) → F) :=
    { toFun := fun ω ↦ ω.1 k, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
  exact map_uniformFintype_of_surjective_addMonoidHom φ fun w ↦
    ⟨(fun k' ↦ if k' = k then w else 0, 0), by simp [φ]⟩

/-- All group keys `(Z_V)` and user inputs `(W_k)` in the linear coding scheme are mutually
independent. -/
theorem linearSecAggScheme_hasIndependentKeys :
    HasIndependentKeys (linearSecAggScheme F m p₁ p₂ e activeV a s) := by
  classical
  set scheme := linearSecAggScheme F m p₁ p₂ e activeV a s
  have hunif := linearSecAggScheme_hasUniformInputs F m p₁ p₂ e activeV a s
  let _ : MeasurableSingletonClass scheme.Ω :=
    show MeasurableSingletonClass (LinearOmega F activeV m d) from inferInstance
  let _ : ∀ V, MeasurableSingletonClass (scheme.keySpace V) :=
    fun V ↦ show MeasurableSingletonClass (LinearKeySpace F activeV m d V) from inferInstance
  let _ : ∀ V, Nonempty (scheme.keySpace V) :=
    fun V ↦ show Nonempty (LinearKeySpace F activeV m d V) from inferInstance
  rw [hasIndependentKeys_iff]
  have hjoint : entQ F (fun ω ↦ (fun V ↦ scheme.key V ω, fun k ↦ scheme.input k ω))
      scheme.measure =
      Real.log (Fintype.card (LinearOmega F activeV m d)) / Real.log (Fintype.card F) := by
    let swap : LinearOmega F activeV m d ≃ᵐ
        ((Π V : GroupSubset K (K - U + 1), LinearKeySpace F activeV m d V) ×
          (Fin K → Fin (m * U * d) → F)) := MeasurableEquiv.prodComm
    change entQ F (swap ∘ id) (PMF.uniformFintype (LinearOmega F activeV m d)).toMeasure = _
    rw [entQ_comp_equiv F swap measurable_id.aemeasurable]; exact entQ_uniformFintype Measure.map_id
  have hkey_ent : ∀ V : GroupSubset K (K - U + 1), entQ F (scheme.key V) scheme.measure =
      Real.log (Fintype.card (LinearKeySpace F activeV m d V)) / Real.log (Fintype.card F) := by
    intro V
    let φV : LinearOmega F activeV m d →+ LinearKeySpace F activeV m d V :=
      { toFun := fun ω ↦ ω.2 V, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    exact entQ_uniformFintype (map_uniformFintype_of_surjective_addMonoidHom φV fun z ↦
      ⟨(0, fun V' ↦ if h : V' = V then h ▸ z else 0), by simp [φV]⟩)
  have hinput_ent : ∀ k : Fin K, entQ F (scheme.input k) scheme.measure =
      Real.log (Fintype.card (Fin (m * U * d) → F)) / Real.log (Fintype.card F) :=
    fun k ↦ entQ_uniformFintype (hunif k)
  rw [hjoint]; simp_rw [hkey_ent, hinput_ent, ← Finset.sum_div, ← add_div]; congr 1
  have hcard_omega : Fintype.card (LinearOmega F activeV m d) =
      (Fintype.card (Fin (m * U * d) → F)) ^ K *
        ∏ V : GroupSubset K (K - U + 1), Fintype.card (LinearKeySpace F activeV m d V) := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]; congr 1; exact Fintype.card_pi
  rw [hcard_omega, Nat.cast_mul, Nat.cast_pow, Nat.cast_prod,
    Real.log_mul (pow_ne_zero K (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
      (Finset.prod_ne_zero_iff.mpr fun V _ ↦ Nat.cast_ne_zero.mpr Fintype.card_ne_zero),
    Real.log_pow, Real.log_prod fun V _ ↦ Nat.cast_ne_zero.mpr Fintype.card_ne_zero]
  simp [add_comm]

end UniformAndIndependent

/-! ### 4. Decodability and security (Appendix C) -/

section DecodabilityAndSecurity

private abbrev UserBlockSpace (F : Type u) {K U : ℕ}
    (activeV : Finset (GroupSubset K (K - U + 1))) (m d : ℕ) (k : Fin K) : Type u :=
  (Fin (m * U * d) → F) × (Π V : UserKeySubset K (K - U + 1) k,
    Fin (if V.1 ∈ activeV then 1 else 0) → Fin m → Fin d → F)

private def userBlockEquiv (F : Type u) {K U : ℕ}
    (activeV : Finset (GroupSubset K (K - U + 1))) (m d : ℕ) :
    LinearOmega F activeV m d ≃ Π k : Fin K, UserBlockSpace F activeV m d k where
  toFun ω k := (ω.1 k, fun V i t c ↦ ω.2 V.1 i ⟨k, V.2⟩ t c)
  invFun b := (fun k ↦ (b k).1, fun V i k₁ t c ↦ (b k₁.1).2 ⟨V, k₁.2⟩ i t c)
  left_inv _ := rfl; right_inv _ := rfl

variable (F : Type u) [Field F] [Fintype F] [MeasurableSpace F] [MeasurableSingletonClass F]
variable {K U d : ℕ} (m p₁ p₂ : ℕ)
variable {E : Type v} [Field E] [Algebra F E] (e : E ≃ₗ[F] (Fin d → F))
variable (activeV : Finset (GroupSubset K (K - U + 1)))
variable (a : GroupSubset K (K - U + 1) → Fin U → E) (s : Fin K → Fin U → E)

private lemma lsa_prob :
    IsProbabilityMeasure (linearSecAggScheme F m p₁ p₂ e activeV a s).measure :=
  isProbabilityMeasure_of_isMeasurableScheme
    (linearSecAggScheme_isMeasurableScheme F m p₁ p₂ e activeV a s)

@[instance_reducible]
private def lsa_finOmega : Fintype (linearSecAggScheme F m p₁ p₂ e activeV a s).Ω :=
  show Fintype (LinearOmega F activeV m d) from inferInstance

private lemma lsa_mscOmega :
    MeasurableSingletonClass (linearSecAggScheme F m p₁ p₂ e activeV a s).Ω :=
  show MeasurableSingletonClass (LinearOmega F activeV m d) from inferInstance

private lemma lsa_mscR1 (k : Fin K) :
    MeasurableSingletonClass ((linearSecAggScheme F m p₁ p₂ e activeV a s).round1Space k) :=
  measurableSingletonClass_round1Space
    (linearSecAggScheme_isMeasurableScheme F m p₁ p₂ e activeV a s) k

private lemma lsa_mscR2 (U₁ : ActiveFirstRoundSets K U) (k : ↥U₁.1) :
    MeasurableSingletonClass ((linearSecAggScheme F m p₁ p₂ e activeV a s).round2Space U₁ k) :=
  measurableSingletonClass_round2Space
    (linearSecAggScheme_isMeasurableScheme F m p₁ p₂ e activeV a s) U₁ k

/-- The linear coding scheme satisfies the decodability constraint `IsDecodable` whenever every
`U`-element subset of `Fin K` induces a full-rank `U × U` matrix `(s k j)`. -/
theorem linearSecAggScheme_isDecodable
    (hnull : ∀ (k : Fin K) (V : GroupSubset K (K - U + 1)), k ∉ V.1 → s k ⬝ᵥ a V = 0)
    (hdec : ∀ A : Finset (Fin K), A.card = U →
      (Matrix.of fun (k : ↥A) (j : Fin U) ↦ s k.1 j).rank = U) :
    IsDecodable (linearSecAggScheme F m p₁ p₂ e activeV a s) := by
  classical
  let _ := lsa_prob F m p₁ p₂ e activeV a s; let _ := lsa_finOmega F m p₁ p₂ e activeV a s
  let _ := lsa_mscOmega F m p₁ p₂ e activeV a s; let _ := lsa_mscR1 F m p₁ p₂ e activeV a s
  let _ := lsa_mscR2 F m p₁ p₂ e activeV a s
  rw [isDecodable_iff]; intro U₁ U₂
  obtain ⟨A, hAU₂, hAcard⟩ := Finset.exists_subset_card_eq U₂.2.2
  obtain ⟨RA, hRA⟩ := exists_mul_eq_one_of_rank_eq_rows
    (Matrix.of fun (k : ↥A) (j : Fin U) ↦ s k.1 j).transpose
    (by rw [Matrix.rank_transpose, hdec A hAcard, Fintype.card_fin])
  let dec : ((Π k : ↥U₁.1, (linearSecAggScheme F m p₁ p₂ e activeV a s).round1Space k.1) ×
      (Π k : ↥U₂.1, (linearSecAggScheme F m p₁ p₂ e activeV a s).round2Space U₁
        ⟨k.1, U₂.2.1 k.2⟩)) → (Fin (m * U * d) → F) :=
    fun p ↦ vecEquiv m U d F fun t j ↦
      (∑ k : ↥U₁.1, r1Fst F m p₁ p₂ e activeV a s k.1 (p.1 k) t j) -
        e (∑ k : ↥A, RA k j * e.symm (r2Fst F m p₁ p₂ e activeV a s U₁
          ⟨k.1, U₂.2.1 (hAU₂ k.2)⟩ (p.2 ⟨k.1, hAU₂ k.2⟩) t))
  have hcomp : (fun ω ↦ ∑ k ∈ U₁.1,
        (linearSecAggScheme F m p₁ p₂ e activeV a s).input k ω) =
      dec ∘ fun ω ↦
        (fun k : ↥U₁.1 ↦ round1Msg (linearSecAggScheme F m p₁ p₂ e activeV a s) k.1 ω,
         fun k : ↥U₂.1 ↦ round2Msg (linearSecAggScheme F m p₁ p₂ e activeV a s) U₁
           ⟨k.1, U₂.2.1 k.2⟩ ω) := by
    funext ω; dsimp only [Function.comp_apply, dec]
    apply (vecEquiv m U d F).symm.injective; rw [Equiv.symm_apply_apply]; ext t j
    have hr2 : ∀ k : ↥A, e.symm (r2Fst F m p₁ p₂ e activeV a s U₁ ⟨k.1, U₂.2.1 (hAU₂ k.2)⟩
          (round2Msg (linearSecAggScheme F m p₁ p₂ e activeV a s) U₁
            ⟨k.1, U₂.2.1 (hAU₂ k.2)⟩ ω) t) =
        ∑ j' : Fin U, s k.1 j' *
          linearFTask F m e activeV a U₁ (keyOf F m p₁ p₂ e activeV a s ω) t j' := fun k ↦ by
      rw [round2Msg_fst_eq F m p₁ p₂ e activeV a s hnull U₁ _ ω t, e.symm_apply_apply]
    have hF : (∑ k : ↥A, RA k j * e.symm (r2Fst F m p₁ p₂ e activeV a s U₁
          ⟨k.1, U₂.2.1 (hAU₂ k.2)⟩ (round2Msg (linearSecAggScheme F m p₁ p₂ e activeV a s) U₁
            ⟨k.1, U₂.2.1 (hAU₂ k.2)⟩ ω) t)) =
        linearFTask F m e activeV a U₁ (keyOf F m p₁ p₂ e activeV a s ω) t j := by
      simp_rw [hr2, Finset.mul_sum]; rw [Finset.sum_comm]
      trans ∑ j' : Fin U, (1 : Matrix (Fin U) (Fin U) E) j' j *
          linearFTask F m e activeV a U₁ (keyOf F m p₁ p₂ e activeV a s ω) t j'
      · refine Finset.sum_congr rfl fun j' _ ↦ ?_
        have hentry : ∑ k : ↥A, s k.1 j' * RA k j = (1 : Matrix (Fin U) (Fin U) E) j' j := by
          simpa [Matrix.mul_apply, Matrix.transpose_apply] using congr_fun (congr_fun hRA j') j
        rw [← hentry, Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
      · simp [Matrix.one_apply]
    have hsum1 : (∑ k : ↥U₁.1, r1Fst F m p₁ p₂ e activeV a s k.1
          (round1Msg (linearSecAggScheme F m p₁ p₂ e activeV a s) k.1 ω) t j) =
        (vecEquiv m U d F).symm (∑ k ∈ U₁.1,
            (linearSecAggScheme F m p₁ p₂ e activeV a s).input k ω) t j +
          e (linearFTask F m e activeV a U₁ (keyOf F m p₁ p₂ e activeV a s ω) t j) := by
      rw [Finset.sum_coe_sort U₁.1 fun k ↦ r1Fst F m p₁ p₂ e activeV a s k
        (round1Msg (linearSecAggScheme F m p₁ p₂ e activeV a s) k ω) t j]
      exact sum_round1Msg_fst F m p₁ p₂ e activeV a s U₁ ω t j
    rw [hF, hsum1, add_sub_cancel_right]
  rw [hcomp]
  exact condEntQ_comp_self F (measurable_of_finite dec) (measurable_of_finite _).aemeasurable

private lemma iIndepFun_input_round1Msg :
    iIndepFun (fun k ω ↦ (
      (linearSecAggScheme F m p₁ p₂ e activeV a s).input k ω,
      round1Msg (linearSecAggScheme F m p₁ p₂ e activeV a s) k ω))
      (linearSecAggScheme F m p₁ p₂ e activeV a s).measure := by
  classical
  let _ := lsa_prob F m p₁ p₂ e activeV a s; let _ := lsa_finOmega F m p₁ p₂ e activeV a s
  let _ := lsa_mscOmega F m p₁ p₂ e activeV a s; let _ := lsa_mscR1 F m p₁ p₂ e activeV a s
  let B : ∀ k : Fin K,
      (linearSecAggScheme F m p₁ p₂ e activeV a s).Ω → UserBlockSpace F activeV m d k :=
    fun k ω ↦ userBlockEquiv F activeV m d ω k
  have hB_all : entQ F (fun ω k ↦ B k ω) (linearSecAggScheme F m p₁ p₂ e activeV a s).measure =
      Real.log (Fintype.card (Π k : Fin K, UserBlockSpace F activeV m d k)) /
        Real.log (Fintype.card F) :=
    entQ_uniformFintype (map_uniformFintype_of_surjective_addMonoidHom
      { toFun := fun ω k ↦ userBlockEquiv F activeV m d ω k
        map_zero' := rfl, map_add' := fun _ _ ↦ rfl } (userBlockEquiv F activeV m d).surjective)
  have hB_single : ∀ k : Fin K, entQ F (B k) (linearSecAggScheme F m p₁ p₂ e activeV a s).measure =
      Real.log (Fintype.card (UserBlockSpace F activeV m d k)) / Real.log (Fintype.card F) := by
    intro k
    let φk : LinearOmega F activeV m d →+ UserBlockSpace F activeV m d k :=
      { toFun := fun ω ↦ userBlockEquiv F activeV m d ω k
        map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    refine entQ_uniformFintype (map_uniformFintype_of_surjective_addMonoidHom φk fun y ↦
      ⟨(userBlockEquiv F activeV m d).symm (fun k' ↦ if hk : k' = k then hk ▸ y else 0), by
        change userBlockEquiv F activeV m d ((userBlockEquiv F activeV m d).symm
          fun k' ↦ if hk : k' = k then hk ▸ y else 0) k = y
        rw [(userBlockEquiv F activeV m d).apply_symm_apply]; simp⟩)
  have hindB : iIndepFun B (linearSecAggScheme F m p₁ p₂ e activeV a s).measure :=
    (entQ_pi_eq_sum_iff_iIndepFun F fun k ↦ (measurable_of_finite (B k)).aemeasurable).mp (by
      rw [hB_all]; simp_rw [hB_single, ← Finset.sum_div]; congr 1
      rw [Fintype.card_pi, Nat.cast_prod,
        Real.log_prod fun k _ ↦ Nat.cast_ne_zero.mpr Fintype.card_ne_zero])
  let out : ∀ k : Fin K, UserBlockSpace F activeV m d k →
      ((Fin (m * U * d) → F) × (linearSecAggScheme F m p₁ p₂ e activeV a s).round1Space k) :=
    fun k bk ↦ (bk.1, show (Fin m → Fin U → Fin d → F) × (Fin p₁ → F) from
      ((fun t j ↦ e (e.symm ((vecEquiv m U d F).symm bk.1 t j) +
        ∑ V : UserKeySubset K (K - U + 1) k, a V.1 j *
          (if hV : V.1 ∈ activeV then e.symm (bk.2 V ⟨0, by simp [hV]⟩ t) else 0))), 0))
  change iIndepFun (fun k ↦ out k ∘ B k) (linearSecAggScheme F m p₁ p₂ e activeV a s).measure
  exact hindB.comp out fun k ↦ measurable_of_finite (out k)

private lemma indepFun_input_round1Msg_of_full
    (hzero : ∀ V ∉ activeV, a V = 0)
    (hfull : ∀ k : Fin K,
      (Matrix.of fun (j : Fin U) (V : UserKeySubset K (K - U + 1) k) ↦ a V.1 j).rank = U)
    (k : Fin K) :
    (linearSecAggScheme F m p₁ p₂ e activeV a s).input k ⟂ᵢ[
        (linearSecAggScheme F m p₁ p₂ e activeV a s).measure]
      round1Msg (linearSecAggScheme F m p₁ p₂ e activeV a s) k := by
  classical
  have hmeas := linearSecAggScheme_isMeasurableScheme F m p₁ p₂ e activeV a s
  have hind := linearSecAggScheme_hasIndependentKeys F m p₁ p₂ e activeV a s
  let _ := lsa_prob F m p₁ p₂ e activeV a s; let _ := lsa_finOmega F m p₁ p₂ e activeV a s
  let _ := lsa_mscOmega F m p₁ p₂ e activeV a s; let _ := lsa_mscR1 F m p₁ p₂ e activeV a s k
  let _ : ∀ V, MeasurableSingletonClass ((linearSecAggScheme F m p₁ p₂ e activeV a s).keySpace V) :=
    fun V ↦ measurableSingletonClass_keySpace hmeas V
  let Wk' : (linearSecAggScheme F m p₁ p₂ e activeV a s).Ω → (Fin m → Fin U → Fin d → F) :=
    fun ω ↦ (vecEquiv m U d F).symm ((linearSecAggScheme F m p₁ p₂ e activeV a s).input k ω)
  let maskHom : LinearOmega F activeV m d →+ (Fin m → Fin U → Fin d → F) :=
    { toFun := fun ω t j ↦ e (∑ V : UserKeySubset K (K - U + 1) k,
        a V.1 j * keyExtract activeV e V.1 (ω.2 V.1) ⟨k, V.2⟩ t)
      map_zero' := by ext t j c; simp
      map_add' := fun ω₁ ω₂ ↦ by ext t j c; simp [mul_add, Finset.sum_add_distrib] }
  let Mk : Matrix (Fin U) (UserKeySubset K (K - U + 1) k) E := Matrix.of fun j V ↦ a V.1 j
  obtain ⟨Rk, hRk⟩ := exists_mul_eq_one_of_rank_eq_rows Mk (by rw [Fintype.card_fin]; exact hfull k)
  have hsurj : Function.Surjective maskHom := by
    intro y
    let zfun : ∀ V : GroupSubset K (K - U + 1), LinearKeySpace F activeV m d V := fun V _ k₁ t ↦
      if hkV : k ∈ V.1 then if k₁.1 = k then e (∑ j' : Fin U, Rk ⟨V, hkV⟩ j' * e.symm (y t j'))
        else 0 else 0
    refine ⟨(0, zfun), ?_⟩; ext t j c
    have hV_eq : ∀ V : UserKeySubset K (K - U + 1) k,
        a V.1 j * keyExtract activeV e V.1 (zfun V.1) ⟨k, V.2⟩ t =
          a V.1 j * ∑ j' : Fin U, Rk V j' * e.symm (y t j') := fun V ↦ by
      by_cases hV : V.1 ∈ activeV <;> simp [hV, zfun, V.2, hzero]
    change (e (∑ V : UserKeySubset K (K - U + 1) k,
      a V.1 j * keyExtract activeV e V.1 (zfun V.1) ⟨k, V.2⟩ t)) c = y t j c
    simp_rw [hV_eq, Finset.mul_sum]; rw [Finset.sum_comm]
    rw [show (∑ j' : Fin U, ∑ V : UserKeySubset K (K - U + 1) k,
        a V.1 j * (Rk V j' * e.symm (y t j'))) = e.symm (y t j) by
      trans ∑ j' : Fin U, (1 : Matrix (Fin U) (Fin U) E) j j' * e.symm (y t j')
      · refine Finset.sum_congr rfl fun j' _ ↦ ?_
        have hentry : ∑ V : UserKeySubset K (K - U + 1) k, a V.1 j * Rk V j' =
            (1 : Matrix (Fin U) (Fin U) E) j j' := by
          simpa [Mk, Matrix.mul_apply] using congr_fun (congr_fun hRk j) j'
        rw [← hentry, Finset.sum_mul]; exact Finset.sum_congr rfl fun V _ ↦ by ring
      · simp [Matrix.one_apply], e.apply_symm_apply]
  let extractMask : ((Π V : GroupSubset K (K - U + 1),
        (linearSecAggScheme F m p₁ p₂ e activeV a s).keySpace V) ×
      ({ j : Fin K // j ≠ k } → Fin (m * U * d) → F)) → (Fin m → Fin U → Fin d → F) :=
    fun p t j ↦ e (∑ V : UserKeySubset K (K - U + 1) k,
      a V.1 j * keyExtract activeV e V.1 (p.1 V.1) ⟨k, V.2⟩ t)
  have hotp := indepFun_add_of_indepFun_uniform (measurable_of_finite Wk').aemeasurable
    (measurable_of_finite ⇑maskHom).aemeasurable
    ((indepFun_input_and_rest hmeas hind k).comp (measurable_of_finite _)
      (measurable_of_finite extractMask))
    (map_uniformFintype_of_surjective_addMonoidHom maskHom hsurj) measurable_id
  let padR1 : (Fin m → Fin U → Fin d → F) →
      (linearSecAggScheme F m p₁ p₂ e activeV a s).round1Space k :=
    fun x ↦ show (Fin m → Fin U → Fin d → F) × (Fin p₁ → F) from (x, 0)
  have hback_in : (linearSecAggScheme F m p₁ p₂ e activeV a s).input k =
      vecEquiv m U d F ∘ Wk' := by funext ω; simp [Wk']
  have hback_r1 : round1Msg (linearSecAggScheme F m p₁ p₂ e activeV a s) k =
      padR1 ∘ fun ω ↦ Wk' ω + maskHom ω := funext fun ω ↦
    Prod.ext (funext fun t ↦ funext fun j ↦ by
      change r1Fst F m p₁ p₂ e activeV a s k
          (round1Msg (linearSecAggScheme F m p₁ p₂ e activeV a s) k ω) t j = _
      rw [round1Msg_fst_apply]; rfl) rfl
  rw [hback_in, hback_r1]; exact hotp.1.comp (measurable_of_finite _) (measurable_of_finite padR1)

/-- The linear coding scheme satisfies the information-theoretic security constraint `IsSecure`. -/
theorem linearSecAggScheme_isSecure
    (hzero : ∀ V ∉ activeV, a V = 0)
    (hfull : ∀ k : Fin K,
      (Matrix.of fun (j : Fin U) (V : UserKeySubset K (K - U + 1) k) ↦ a V.1 j).rank = U)
    (hnull : ∀ (k : Fin K) (V : GroupSubset K (K - U + 1)), k ∉ V.1 → s k ⬝ᵥ a V = 0) :
    IsSecure (linearSecAggScheme F m p₁ p₂ e activeV a s) := by
  classical
  let scheme := linearSecAggScheme F m p₁ p₂ e activeV a s
  have hmeas := linearSecAggScheme_isMeasurableScheme F m p₁ p₂ e activeV a s
  let _ := lsa_prob F m p₁ p₂ e activeV a s; let _ := lsa_finOmega F m p₁ p₂ e activeV a s
  let _ := lsa_mscOmega F m p₁ p₂ e activeV a s; let _ := lsa_mscR1 F m p₁ p₂ e activeV a s
  let _ := lsa_mscR2 F m p₁ p₂ e activeV a s
  have hW_ae : AEMeasurable (fun ω (k : Fin K) ↦ scheme.input k ω) scheme.measure :=
    AEMeasurable.of_eval fun k ↦ aemeasurable_input hmeas k
  have hX_ae : AEMeasurable (fun ω (k : Fin K) ↦ round1Msg scheme k ω) scheme.measure :=
    AEMeasurable.of_eval fun k ↦ aemeasurable_round1Msg hmeas k
  have hmut_all : mutQ F (fun ω k ↦ scheme.input k ω) (fun ω k ↦ round1Msg scheme k ω)
      scheme.measure = 0 := by
    rw [mutQ_pi_eq_sum_of_iIndepFun F (fun k ↦ aemeasurable_input hmeas k)
      (fun k ↦ aemeasurable_round1Msg hmeas k) (iIndepFun_input_round1Msg F m p₁ p₂ e activeV a s)]
    exact Finset.sum_eq_zero fun k _ ↦ (mutQ_eq_zero_iff_indepFun F
      (aemeasurable_input hmeas k) (aemeasurable_round1Msg hmeas k)).mpr
      (indepFun_input_round1Msg_of_full F m p₁ p₂ e activeV a s hzero hfull k)
  have hind_all : (fun ω (k : Fin K) ↦ scheme.input k ω) ⟂ᵢ[scheme.measure]
      (fun ω (k : Fin K) ↦ round1Msg scheme k ω) :=
    (mutQ_eq_zero_iff_indepFun F hW_ae hX_ae).mp hmut_all
  rw [isSecure_iff]; intro U₁
  have hY_ae : AEMeasurable (fun ω (k : ↥U₁.1) ↦ round2Msg scheme U₁ k ω) scheme.measure :=
    AEMeasurable.of_eval fun k ↦ aemeasurable_round2Msg hmeas U₁ k
  have hsum_ae : AEMeasurable (fun ω ↦ ∑ k ∈ U₁.1, scheme.input k ω) scheme.measure :=
    aemeasurable_finset_sum_input hmeas U₁.1
  rw [condMutQ_chain_right F hW_ae hX_ae hY_ae hsum_ae]
  have hterm1 : condMutQ F (fun ω k ↦ scheme.input k ω) (fun ω k ↦ round1Msg scheme k ω)
      (fun ω ↦ ∑ k ∈ U₁.1, scheme.input k ω) scheme.measure = 0 := by
    let gsum : (Fin K → Fin (m * U * d) → F) → (Fin (m * U * d) → F) := fun w ↦ ∑ k ∈ U₁.1, w k
    have hgsum : (fun ω ↦ ∑ k ∈ U₁.1, scheme.input k ω) =
        gsum ∘ fun ω k ↦ scheme.input k ω := rfl
    rw [hgsum]; exact condMutQ_eq_zero_of_indepFun_comp F hW_ae hX_ae hind_all
      (measurable_of_finite gsum)
  let decodeY : ((Π k : Fin K, scheme.round1Space k) × (Fin (m * U * d) → F)) →
      (Π k : ↥U₁.1, scheme.round2Space U₁ k) :=
    fun p k ↦ show (Fin m → Fin d → F) × (Fin p₂ → F) from
      ((fun t ↦ e (∑ j : Fin U, s k.1 j *
        e.symm ((∑ i ∈ U₁.1, r1Fst F m p₁ p₂ e activeV a s i (p.1 i) t j) -
          (vecEquiv m U d F).symm p.2 t j))), 0)
  have hY_eq : (fun ω (k : ↥U₁.1) ↦ round2Msg scheme U₁ k ω) =
      decodeY ∘ fun ω ↦ (fun k : Fin K ↦ round1Msg scheme k ω,
        ∑ k ∈ U₁.1, scheme.input k ω) := by
    funext ω k
    change (r2Fst F m p₁ p₂ e activeV a s U₁ k
        (round2Msg (linearSecAggScheme F m p₁ p₂ e activeV a s) U₁ k ω), 0) = _
    refine Prod.ext (funext fun t ↦ ?_) rfl; dsimp only [Function.comp_apply, decodeY]
    rw [round2Msg_fst_eq F m p₁ p₂ e activeV a s hnull U₁ k ω t]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 1
    change linearFTask F m e activeV a U₁ (keyOf F m p₁ p₂ e activeV a s ω) t j =
      e.symm ((∑ i ∈ U₁.1, r1Fst F m p₁ p₂ e activeV a s i
          (round1Msg (linearSecAggScheme F m p₁ p₂ e activeV a s) i ω) t j) -
        (vecEquiv m U d F).symm (∑ i ∈ U₁.1,
          (linearSecAggScheme F m p₁ p₂ e activeV a s).input i ω) t j)
    rw [sum_round1Msg_fst, add_sub_cancel_left, e.symm_apply_apply]
  have hterm2 : condMutQ F (fun ω k ↦ scheme.input k ω)
      (fun ω (k : ↥U₁.1) ↦ round2Msg scheme U₁ k ω)
      (fun ω ↦ (fun k : Fin K ↦ round1Msg scheme k ω, ∑ k ∈ U₁.1, scheme.input k ω))
      scheme.measure = 0 := by
    rw [hY_eq]; exact condMutQ_eq_zero_of_comp_right F hW_ae (measurable_of_finite decodeY)
      (hX_ae.prodMk hsum_ae)
  rw [hterm1, hterm2, add_zero]

end DecodabilityAndSecurity

/-! ### 5. Feasibility, rates, active key count, and capacity region -/

section RatesAndCapacity

/-- Complete feasibility of `linearSecAggScheme`. -/
theorem linearSecAggScheme_isFeasible
    (F : Type u) [Field F] [Fintype F] [MeasurableSpace F] [MeasurableSingletonClass F]
    {K U d : ℕ} (m p₁ p₂ : ℕ)
    {E : Type v} [Field E] [Algebra F E] (e : E ≃ₗ[F] (Fin d → F))
    (activeV : Finset (GroupSubset K (K - U + 1)))
    (a : GroupSubset K (K - U + 1) → Fin U → E) (s : Fin K → Fin U → E)
    (hzero : ∀ V ∉ activeV, a V = 0)
    (hfull : ∀ k : Fin K,
      (Matrix.of fun (j : Fin U) (V : UserKeySubset K (K - U + 1) k) ↦ a V.1 j).rank = U)
    (hnull : ∀ (k : Fin K) (V : GroupSubset K (K - U + 1)), k ∉ V.1 → s k ⬝ᵥ a V = 0)
    (hdec : ∀ A : Finset (Fin K), A.card = U →
      (Matrix.of fun (k : ↥A) (j : Fin U) ↦ s k.1 j).rank = U) :
    IsFeasible (linearSecAggScheme F m p₁ p₂ e activeV a s) :=
  ⟨linearSecAggScheme_isMeasurableScheme F m p₁ p₂ e activeV a s,
    linearSecAggScheme_hasUniformInputs F m p₁ p₂ e activeV a s,
    linearSecAggScheme_hasIndependentKeys F m p₁ p₂ e activeV a s,
    linearSecAggScheme_isDecodable F m p₁ p₂ e activeV a s hnull hdec,
    linearSecAggScheme_isSecure F m p₁ p₂ e activeV a s hzero hfull hnull⟩

section SchemeRates

variable (F : Type u) [Field F] [Fintype F] [MeasurableSpace F]
variable {K U d : ℕ} (m p₁ p₂ : ℕ)
variable {E : Type v} [Field E] [Algebra F E] (e : E ≃ₗ[F] (Fin d → F))
variable (activeV : Finset (GroupSubset K (K - U + 1)))
variable (a : GroupSubset K (K - U + 1) → Fin U → E) (s : Fin K → Fin U → E)

/-- Cardinality of `keySpace V` for an active subset `V ∈ activeV`. -/
theorem linearSecAggScheme_card_keySpace_of_mem
    {V : GroupSubset K (K - U + 1)} (hV : V ∈ activeV) :
    @Fintype.card ((linearSecAggScheme F m p₁ p₂ e activeV a s).keySpace V)
        ((linearSecAggScheme F m p₁ p₂ e activeV a s).instFinKey V) =
      Fintype.card F ^ ((K - U + 1) * m * d) := by
  change Fintype.card (LinearKeySpace F activeV m d V) = _
  simp only [LinearKeySpace, hV, ↓reduceIte, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
    V.2]
  rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring

/-- Cardinality of `keySpace V` for an inactive subset `V ∉ activeV` equals `1`. -/
theorem linearSecAggScheme_card_keySpace_of_notMem
    {V : GroupSubset K (K - U + 1)} (hV : V ∉ activeV) :
    @Fintype.card ((linearSecAggScheme F m p₁ p₂ e activeV a s).keySpace V)
        ((linearSecAggScheme F m p₁ p₂ e activeV a s).instFinKey V) = 1 := by
  change Fintype.card (LinearKeySpace F activeV m d V) = 1; simp [LinearKeySpace, hV]

/-- Number of nontrivial group keys (`1 < |keySpace V|`) is at most `activeV.card`. -/
theorem linearSecAggScheme_activeKeyCard_le :
    (Finset.univ.filter fun V : GroupSubset K (K - U + 1) ↦
      1 < @Fintype.card ((linearSecAggScheme F m p₁ p₂ e activeV a s).keySpace V)
        ((linearSecAggScheme F m p₁ p₂ e activeV a s).instFinKey V)).card ≤ activeV.card := by
  refine Finset.card_le_card fun V hV ↦ ?_
  rw [Finset.mem_filter] at hV; by_contra hnot
  have h1 := linearSecAggScheme_card_keySpace_of_notMem F m p₁ p₂ e activeV a s hnot; omega

/-- Number of nontrivial group keys (`1 < |keySpace V|`) equals `activeV.card` when `1 ≤ m` and
`0 < d`. -/
theorem linearSecAggScheme_activeKeyCard_eq (hm : 1 ≤ m) (hd : 0 < d) :
    (Finset.univ.filter fun V : GroupSubset K (K - U + 1) ↦
      1 < @Fintype.card ((linearSecAggScheme F m p₁ p₂ e activeV a s).keySpace V)
        ((linearSecAggScheme F m p₁ p₂ e activeV a s).instFinKey V)).card = activeV.card := by
  congr 1; ext V; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun _ ↦ by by_contra hnot; have :=
      linearSecAggScheme_card_keySpace_of_notMem F m p₁ p₂ e activeV a s hnot; omega,
    fun hV ↦ by
      rw [linearSecAggScheme_card_keySpace_of_mem F m p₁ p₂ e activeV a s hV]
      exact one_lt_pow₀ Fintype.one_lt_card
        (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) hm) hd).ne'⟩

/-- Exact first-round rate of `linearSecAggScheme`: `1 + p₁ / (m * U * d)`. -/
theorem linearSecAggScheme_round1Rate
    (hU1 : 1 ≤ U) (hUK : U ≤ K - 1) (hm : 1 ≤ m) (hd : 0 < d) :
    round1Rate F (linearSecAggScheme F m p₁ p₂ e activeV a s) =
      1 + (p₁ : ℝ) / ((m * U * d : ℕ) : ℝ) := by
  set scheme := linearSecAggScheme F m p₁ p₂ e activeV a s
  have hlen : ∀ k : Fin K, round1Len F scheme k = ((m * U * d + p₁ : ℕ) : ℝ) := fun k ↦
    round1Len_fin_fun scheme k (by
      change Fintype.card ((Fin m → Fin U → Fin d → F) × (Fin p₁ → F)) = _
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
      rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring)
  rw [round1Rate_eq_of_const scheme (by omega) fun k ↦ by rw [hlen k], Nat.cast_add, add_div,
    div_self (Nat.cast_ne_zero.mpr (Nat.mul_pos (Nat.mul_pos hm hU1) hd).ne')]

/-- Exact second-round rate of `linearSecAggScheme`: `1 / U + p₂ / (m * U * d)`. -/
theorem linearSecAggScheme_round2Rate
    (hU1 : 1 ≤ U) (hUK : U ≤ K - 1) (hm : 1 ≤ m) (hd : 0 < d) :
    round2Rate F (linearSecAggScheme F m p₁ p₂ e activeV a s) =
      1 / (U : ℝ) + (p₂ : ℝ) / ((m * U * d : ℕ) : ℝ) := by
  set scheme := linearSecAggScheme F m p₁ p₂ e activeV a s
  have hlen : ∀ (U₁ : ActiveFirstRoundSets K U) (k : ↥U₁.1),
      round2Len F scheme U₁ k = ((m * d + p₂ : ℕ) : ℝ) := fun U₁ k ↦
    round2Len_fin_fun scheme U₁ k (by
      change Fintype.card ((Fin m → Fin d → F) × (Fin p₂ → F)) = _
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
      rw [← pow_mul, ← pow_add]; congr 1; ring)
  have hUpos : (U : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmd_pos : ((m * d : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_pos hm hd).ne'
  rw [round2Rate_eq_of_const scheme hU1 (by omega) fun U₁ k ↦ by rw [hlen U₁ k], Nat.cast_add,
    add_div]
  congr 1; rw [show ((m * U * d : ℕ) : ℝ) = (U : ℝ) * ((m * d : ℕ) : ℝ) by push_cast; ring]
  field_simp

end SchemeRates

/-- **Achievability of `(1, 1/U)` and its upper quadrant.** Any linear coding triple
`(activeV, a, s)` over a degree-`d` finite extension `E / F` satisfying the full-rank, null-space,
and decodability conditions achieves the entire region `R₁ ≥ 1, R₂ ≥ 1 / U` for
`S = K - U + 1`. -/
theorem capacityRegion_superset_of_linearCoding
    (F : Type u) [Field F] [Fintype F] [MeasurableSpace F] [MeasurableSingletonClass F]
    {K U d : ℕ} (hU1 : 1 ≤ U) (hUK : U ≤ K - 1) (hd : 0 < d)
    {E : Type v} [Field E] [Algebra F E] (e : E ≃ₗ[F] (Fin d → F))
    (activeV : Finset (GroupSubset K (K - U + 1)))
    (a : GroupSubset K (K - U + 1) → Fin U → E) (s : Fin K → Fin U → E)
    (hzero : ∀ V ∉ activeV, a V = 0)
    (hfull : ∀ k : Fin K,
      (Matrix.of fun (j : Fin U) (V : UserKeySubset K (K - U + 1) k) ↦ a V.1 j).rank = U)
    (hnull : ∀ (k : Fin K) (V : GroupSubset K (K - U + 1)), k ∉ V.1 → s k ⬝ᵥ a V = 0)
    (hdec : ∀ A : Finset (Fin K), A.card = U →
      (Matrix.of fun (k : ↥A) (j : Fin U) ↦ s k.1 j).rank = U) :
    { p : ℝ × ℝ | 1 ≤ p.1 ∧ 1 / (U : ℝ) ≤ p.2 } ⊆ CapacityRegion F K U (K - U + 1) := by
  rintro ⟨r₁, r₂⟩ ⟨hr₁, hr₂⟩
  rw [capacityRegion_def, Metric.mem_closure_iff]; intro ε hε
  obtain ⟨m₀, hm₀⟩ := exists_nat_one_div_lt (mul_pos hε
    (Nat.cast_pos.mpr (Nat.mul_pos hU1 hd) : (0 : ℝ) < ((U * d : ℕ) : ℝ)))
  let m : ℕ := m₀ + 1; have hm1 : 1 ≤ m := Nat.succ_le_succ (Nat.zero_le m₀)
  have hL_pos : 0 < m * U * d := Nat.mul_pos (Nat.mul_pos hm1 hU1) hd
  let N : ℝ := ((m * U * d : ℕ) : ℝ); have hN_pos : 0 < N := Nat.cast_pos.mpr hL_pos
  have hinv_lt : 1 / N < ε := by
    have hmul : 1 < ε * ((U * d : ℕ) : ℝ) * ((m₀ : ℝ) + 1) :=
      (div_lt_iff₀ (by positivity : (0 : ℝ) < (m₀ : ℝ) + 1)).mp hm₀
    rw [div_lt_iff₀ hN_pos, show N = ((m₀ : ℝ) + 1) * ((U * d : ℕ) : ℝ) by
      dsimp [N, m]; push_cast; ring]; linarith
  let p₁ : ℕ := Nat.floor ((r₁ - 1) * N); let p₂ : ℕ := Nat.floor ((r₂ - 1 / (U : ℝ)) * N)
  refine ⟨(1 + (p₁ : ℝ) / N, 1 / (U : ℝ) + (p₂ : ℝ) / N),
    ⟨m * U * d, hL_pos, linearSecAggScheme F m p₁ p₂ e activeV a s,
      linearSecAggScheme_isFeasible F m p₁ p₂ e activeV a s hzero hfull hnull hdec,
      linearSecAggScheme_round1Rate F m p₁ p₂ e activeV a s hU1 hUK hm1 hd,
      linearSecAggScheme_round2Rate F m p₁ p₂ e activeV a s hU1 hUK hm1 hd⟩, ?_⟩
  have hp1_le : (p₁ : ℝ) / N ≤ r₁ - 1 :=
    (div_le_iff₀ hN_pos).mpr (Nat.floor_le (mul_nonneg (sub_nonneg.mpr hr₁) hN_pos.le))
  have hp1_lt : r₁ - 1 < (p₁ : ℝ) / N + 1 / N := by
    rw [← add_div]; exact (lt_div_iff₀ hN_pos).mpr (Nat.lt_floor_add_one _)
  have hp2_le : (p₂ : ℝ) / N ≤ r₂ - 1 / (U : ℝ) :=
    (div_le_iff₀ hN_pos).mpr (Nat.floor_le (mul_nonneg (sub_nonneg.mpr hr₂) hN_pos.le))
  have hp2_lt : r₂ - 1 / (U : ℝ) < (p₂ : ℝ) / N + 1 / N := by
    rw [← add_div]; exact (lt_div_iff₀ hN_pos).mpr (Nat.lt_floor_add_one _)
  exact max_lt (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)

end RatesAndCapacity

end Papers.arxiv_2204_11364
