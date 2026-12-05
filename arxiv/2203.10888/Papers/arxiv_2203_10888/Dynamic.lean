module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asmita Samanta, Arpita Maitra, Shion
   Samadder Chaudhury, "Proposal for Quantum Ciphertext-Policy Attribute-Based Encryption",
   arXiv:2203.10888, https://arxiv.org/abs/2203.10888. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Protocols.Quantum.OneTimePad
public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Basic
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.DensityMatrix.NoCloning
public import Papers.arxiv_2203_10888.Schemes

/-!
# Dynamic Access-Structure QCP-ABE (Procedures 1–3 and Dynamic Properties)

This module formalizes Section 2.6 and Section 6 of Samanta, Maitra, and Samadder Chaudhury,
*"Proposal for Quantum Ciphertext-Policy Attribute-Based Encryption"* (`arXiv:2203.10888`,
`main.tex:273-286, 502-580`).

We formalize:
* **Procedure 1 (Modifications by AA, `main.tex:518-539`)**: timestamped policy table
  `(a₁, …, a_k, status, t)` with `status ∈ {q, f}`, attribute addition preserving existing minimal
  authorized sets without share modification (Step 4), and policy transition `Γ → Γ'` at time
  `t + 1` (Steps 7–11).
* **Procedure 2 (Modifications for DU, `main.tex:544-551`)**: timestamped access requests
  `(mt, al, t)` checked against AA's current policy table.
* **Procedure 3 (Modifications by DO, `main.tex:556-574`)**: transition-driven ciphertext update
  rules, using the Quantum One-Time Pad (`Cslib.Crypto.Protocols.Quantum.OneTimePad`) when a
  previously qualified set becomes forbidden (`q → f`, Step 7).
* **Dynamic security properties (`main.tex:503-511, 579`)**: expandability (unbounded user
  population), renewability and revocability (perfect secrecy of QOTP re-encryption via
  `OneTimePad.averageCiphertext_eq_averageCiphertext` and `OneTimePad.averageCiphertextWith_eq`,
  together with quantum no-cloning via `Cslib.Quantum.not_exists_kraus_clone`), and independence
  (users remaining qualified keep unchanged policy entries and require no key renewal).

## Main definitions

* `Papers.arxiv_2203_10888.QualStatus`, `TimestampedEntry`, `PolicyTable`, `initPolicyTable`.
* `Papers.arxiv_2203_10888.addAttributeAccessStructure`, `aaUpdatePolicy`: Procedure 1.
* `Papers.arxiv_2203_10888.DUAccessRequest`, `duCurrentStatus`: Procedure 2.
* `Papers.arxiv_2203_10888.DOAction`, `doUpdateAction`: Procedure 3.

## Main results

* `Papers.arxiv_2203_10888.procedure1_sound`: Procedure 1 tracks `Γ'` accurately and leaves
  unchanged sets untouched.
* `Papers.arxiv_2203_10888.procedure1_attribute_addition_preserves_minimal`: adding a new
  attribute preserves all minimal authorized sets.
* `Papers.arxiv_2203_10888.dynamic_expandable`: unbounded user expandability for both QCP-ABE
  schemes.
* `Papers.arxiv_2203_10888.dynamic_revocable_renewable`: QOTP perfect secrecy + decoupling +
  quantum no-cloning for revocation and renewal.
* `Papers.arxiv_2203_10888.dynamic_independent`: independence of existing qualified users under
  attribute addition and policy evolution.
* `Papers.arxiv_2203_10888.dynamic_policy_witness`: concrete non-degenerate witness exercising
  all four transition cases (`q → q`, `q → f`, `f → q`, `f → f`).
-/

public section

namespace Papers.arxiv_2203_10888

open Cslib.Crypto.Protocols.Quantum Cslib.Crypto.Protocols.SecretSharing Cslib.Quantum
open scoped Kronecker Matrix

/-- Qualification status `q` (qualified) or `f` (forbidden) in a dynamic access policy
(`main.tex:114-115, 522`). -/
inductive QualStatus where
  /-- Qualified attribute set (`q`). -/
  | q
  /-- Forbidden attribute set (`f`). -/
  | f
  deriving DecidableEq, Repr

/-- Timestamped access-structure entry `(a₁, …, a_k, status, t)` maintained by AA in Procedure 1
(`main.tex:522`). -/
@[ext]
structure TimestampedEntry (Attr : Type*) where
  /-- The attribute set `(a₁, …, a_k)`. -/
  attrs : Finset Attr
  /-- Qualification status (`q` or `f`) at `timestamp`. -/
  status : QualStatus
  /-- Last timestamp at which `status` was recorded or updated. -/
  timestamp : ℕ

/-- AA's timestamped policy table mapping each attribute set to its current `TimestampedEntry`. -/
abbrev PolicyTable (Attr : Type*) := Finset Attr → TimestampedEntry Attr

/-- Consistency invariant stating that a policy table `tbl` accurately encodes access structure
`Γ`. -/
def PolicyTableConsistent {Attr : Type*} (tbl : PolicyTable Attr)
    (Γ : AccessStructure Attr) : Prop :=
  ∀ s : Finset Attr, (tbl s).attrs = s ∧ ((tbl s).status = .q ↔ Γ.authorized s)

/-- Procedure 1 Step 2 (`main.tex:522`): initialize AA's timestamped policy table for `Γ` at time
`t`. -/
noncomputable def initPolicyTable {Attr : Type*} (Γ : AccessStructure Attr) (t : ℕ) :
    PolicyTable Attr :=
  fun s ↦ ⟨s, @ite _ (Γ.authorized s) (Classical.propDecidable _) .q .f, t⟩

/-- `initPolicyTable Γ t` is consistent with `Γ`. -/
theorem initPolicyTable_consistent {Attr : Type*} (Γ : AccessStructure Attr) (t : ℕ) :
    PolicyTableConsistent (initPolicyTable Γ t) Γ := by
  classical
  intro s
  refine ⟨rfl, ?_⟩
  simp only [initPolicyTable]
  by_cases h : Γ.authorized s <;> simp [h]

/-- Procedure 1 Step 4 (`main.tex:525`): adding a new attribute (`none : Option Attr`) without
altering the existing authorization condition on old attributes (`some a`). -/
def addAttributeAccessStructure {Attr : Type*} (Γ : AccessStructure Attr) :
    AccessStructure (Option Attr) where
  authorized s := ∃ u : Finset Attr, Γ.authorized u ∧ ∀ a ∈ u, some a ∈ s
  mono := by
    rintro s t hst ⟨u, hu, hsub⟩
    exact ⟨u, hu, fun a ha ↦ hst (hsub a ha)⟩

/-- Embedding an old attribute set into `Option Attr` via `some`. -/
def embedOldAttrs {Attr : Type*} (u : Finset Attr) : Finset (Option Attr) :=
  u.map ⟨some, Option.some_injective Attr⟩

/-- An embedded old attribute set is authorized in `addAttributeAccessStructure Γ` iff it was
authorized in `Γ`. -/
theorem addAttributeAccessStructure_embed_iff {Attr : Type*} (Γ : AccessStructure Attr)
    (u : Finset Attr) :
    (addAttributeAccessStructure Γ).authorized (embedOldAttrs u) ↔ Γ.authorized u := by
  constructor
  · rintro ⟨v, hv, hsub⟩
    refine Γ.mono (fun a ha ↦ ?_) hv
    have hmem := hsub a ha
    simpa [embedOldAttrs] using hmem
  · intro hu
    exact ⟨u, hu, fun a ha ↦ by simp [embedOldAttrs, ha]⟩

/-- **Procedure 1 Step 4 (Minimal-Set Stability under Attribute Addition, `main.tex:525`)**:
adding a new attribute preserves every minimal authorized set of `Γ` as a minimal authorized set
of `addAttributeAccessStructure Γ`, so no modification of existing shares is required. -/
theorem procedure1_attribute_addition_preserves_minimal {Attr : Type*}
    (Γ : AccessStructure Attr) {u : Finset Attr} (hmin : Γ.IsMinimalAuthorized u) :
    (addAttributeAccessStructure Γ).IsMinimalAuthorized (embedOldAttrs u) := by
  refine ⟨(addAttributeAccessStructure_embed_iff Γ u).mpr hmin.1, ?_⟩
  intro s hsu hs
  rcases hs with ⟨v, hv, hvs⟩
  have hsub : s ⊆ embedOldAttrs u := (Finset.ssubset_iff_subset_ne.mp hsu).1
  have hne : s ≠ embedOldAttrs u := (Finset.ssubset_iff_subset_ne.mp hsu).2
  have hvu : v ⊆ u := by
    intro a ha
    have hmem : some a ∈ embedOldAttrs u := hsub (hvs a ha)
    simpa [embedOldAttrs] using hmem
  by_cases hveq : v = u
  · subst hveq
    apply hne
    refine Finset.Subset.antisymm hsub ?_
    intro x hx
    simp only [embedOldAttrs, Finset.mem_map, Function.Embedding.coeFn_mk] at hx
    rcases hx with ⟨a, ha, rfl⟩
    exact hvs a ha
  · exact hmin.2 v (Finset.ssubset_iff_subset_ne.mpr ⟨hvu, hveq⟩) hv

/-- Procedure 1 Steps 7–11 (`main.tex:528-536`): update a single timestamped policy entry under
transition to new access structure `Γ'` at time `tNext`. -/
noncomputable def aaUpdateEntry {Attr : Type*} (entry : TimestampedEntry Attr)
    (Γ' : AccessStructure Attr) (tNext : ℕ) : TimestampedEntry Attr :=
  match entry.status with
  | .q =>
      @ite _ (Γ'.authorized entry.attrs) (Classical.propDecidable _)
        entry ⟨entry.attrs, .f, tNext⟩
  | .f =>
      @ite _ (Γ'.authorized entry.attrs) (Classical.propDecidable _)
        ⟨entry.attrs, .q, tNext⟩ entry

/-- Procedure 1 (`main.tex:518-539`): AA updates its timestamped policy table for the new access
structure `Γ'` at time `tNext`. -/
noncomputable def aaUpdatePolicy {Attr : Type*} (tbl : PolicyTable Attr)
    (Γ' : AccessStructure Attr) (tNext : ℕ) : PolicyTable Attr :=
  fun s ↦ aaUpdateEntry (tbl s) Γ' tNext

/-- **Soundness of Procedure 1 (`main.tex:518-539`)**:
given a policy table `tbl` consistent with `Γ`, `aaUpdatePolicy tbl Γ' tNext`:
1. is consistent with `Γ'` (status is `q` iff `Γ'.authorized s`, and `f` iff `¬ Γ'.authorized s`);
2. leaves any set whose qualification status did not change completely untouched (Steps 9–10);
3. updates the timestamp to `tNext` and flips status whenever qualification changed (Steps 7–8). -/
theorem procedure1_sound {Attr : Type*} {tbl : PolicyTable Attr} {Γ : AccessStructure Attr}
    (hcons : PolicyTableConsistent tbl Γ) (Γ' : AccessStructure Attr) (tNext : ℕ) :
    PolicyTableConsistent (aaUpdatePolicy tbl Γ' tNext) Γ' ∧
    (∀ s : Finset Attr, (Γ.authorized s ↔ Γ'.authorized s) →
      aaUpdatePolicy tbl Γ' tNext s = tbl s) ∧
    (∀ s : Finset Attr, Γ.authorized s → ¬ Γ'.authorized s →
      aaUpdatePolicy tbl Γ' tNext s = ⟨s, .f, tNext⟩) ∧
    (∀ s : Finset Attr, ¬ Γ.authorized s → Γ'.authorized s →
      aaUpdatePolicy tbl Γ' tNext s = ⟨s, .q, tNext⟩) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s
    obtain ⟨hattrs, hstat⟩ := hcons s
    simp only [aaUpdatePolicy, aaUpdateEntry, hattrs]
    cases hs : (tbl s).status
    · by_cases h' : Γ'.authorized s <;> simp [h', hattrs, hs]
    · by_cases h' : Γ'.authorized s <;> simp [h', hattrs, hs]
  · intro s hiff
    obtain ⟨hattrs, hstat⟩ := hcons s
    simp only [aaUpdatePolicy, aaUpdateEntry, hattrs]
    cases hs : (tbl s).status
    · have hΓ : Γ.authorized s := hstat.mp hs
      have h' : Γ'.authorized s := hiff.mp hΓ
      simp [h']
    · have hΓ : ¬ Γ.authorized s := fun h ↦ by
        have := hstat.mpr h
        rw [hs] at this
        exact absurd this (by decide)
      have h' : ¬ Γ'.authorized s := fun h ↦ hΓ (hiff.mpr h)
      simp [h']
  · intro s hΓ hnΓ'
    obtain ⟨hattrs, hstat⟩ := hcons s
    have hq : (tbl s).status = .q := hstat.mpr hΓ
    simp [aaUpdatePolicy, aaUpdateEntry, hattrs, hq, hnΓ']
  · intro s hnΓ hΓ'
    obtain ⟨hattrs, hstat⟩ := hcons s
    have hf : (tbl s).status = .f := by
      cases hs : (tbl s).status
      · exact absurd (hstat.mp hs) hnΓ
      · rfl
    simp [aaUpdatePolicy, aaUpdateEntry, hattrs, hf, hΓ']

/-- Procedure 2 (`main.tex:544-551`): timestamped access request `(mt, al, t)` submitted by DU. -/
@[ext]
structure DUAccessRequest (Tag Attr : Type*) where
  /-- Message tag `mt` retrieved from cloud storage. -/
  mt : Tag
  /-- DU's attribute list `al`. -/
  al : Finset Attr
  /-- Request timestamp `t` attached for policy comparison. -/
  timestamp : ℕ

/-- Current qualification status returned by AA for DU's timestamped request (Procedure 2 +
Procedure 3 Step 4, `main.tex:548, 563`). -/
def duCurrentStatus {Tag Attr : Type*} (tbl : PolicyTable Attr)
    (req : DUAccessRequest Tag Attr) : QualStatus :=
  (tbl req.al).status

/-- Action performed by DO in Procedure 3 (`main.tex:556-574`) upon comparing previous and current
status of a user's attribute set. -/
inductive DOAction where
  /-- Step 5 (`q → q`): no modification needed. -/
  | noChange
  /-- Step 6 (`f → f`): assign random dummy state `|⊥⟩` to DU. -/
  | assignBot
  /-- Step 7 (`q → f`): apply Quantum One-Time Pad to ciphertext `C` and assign `|⊥⟩` to DU. -/
  | qotpAndAssignBot
  /-- Step 8 (`f → q`): run encryption procedure of Section 4 for the newly authorized set. -/
  | runFreshEncryption
  deriving DecidableEq, Repr

/-- Procedure 3 decision table (`main.tex:565-572`) mapping `(prevStatus, currStatus)` to DO's
update action. -/
def doUpdateAction (prevStatus currStatus : QualStatus) : DOAction :=
  match prevStatus, currStatus with
  | .q, .q => .noChange
  | .f, .f => .assignBot
  | .q, .f => .qotpAndAssignBot
  | .f, .q => .runFreshEncryption

/-! ### Four Dynamic Properties (`main.tex:503-511, 579`) -/

/-- **Dynamic Property 1 — Expandability (`main.tex:504, 579`)**:
no a priori bound is imposed on the number of data users (`User : Type*` is arbitrary). For any
user `u : User` whose attribute list `attrs u` is qualified in the updated policy table
`aaUpdatePolicy tbl Γ' tNext` (for a Semi-Quantum scheme realizing `Γ'`), `u` decrypts every
message with probability `1`; moreover, any user transitioning `f → q` triggers fresh encryption
via Procedure 3 Step 8. -/
theorem dynamic_expandable {m p : ℕ} {Attr Key Cipher User : Type*} [Fact (Nat.Prime p)]
    (S : SemiQuantumQCPABE m p Attr Key Cipher)
    {tbl : PolicyTable Attr} {Γ : AccessStructure Attr}
    (hcons : PolicyTableConsistent tbl Γ) (tNext : ℕ)
    (attrs : User → Finset Attr) (u : User)
    (hqual : (aaUpdatePolicy tbl S.lsss.accessStructure tNext (attrs u)).status = .q)
    (M : Fin (2 ^ m) → Bool) (B : Fin m → Bool) (k : LinearKey S.lsss) (msk : Key) :
    S.decryptPMF (S.encrypt M B) (S.norm_encrypt M B) (attrs u)
        (S.extractShares msk (S.keyGen k B msk) (attrs u)) = PMF.pure M ∧
    doUpdateAction .f .q = .runFreshEncryption := by
  have hcons' := (procedure1_sound hcons S.lsss.accessStructure tNext).1
  have hal : S.lsss.Accepts (attrs u) := by
    have hauth := (hcons' (attrs u)).2.mp hqual
    simpa using hauth
  exact ⟨S.theorem_1_semiQuantum_correct M B k msk hal, rfl⟩

/-- **Dynamic Properties 2 & 3 — Revocability and Renewability (`main.tex:506-508, 569, 579`)**:
when a previously qualified user is revoked (`q → f`), Procedure 3 Step 7 triggers QOTP
re-encryption (`DOAction.qotpAndAssignBot`). Under a fresh uniformly random QOTP key
(`Cslib.Crypto.Protocols.Quantum.OneTimePad`),
1. every encrypted state remains a valid density matrix and decrypts cleanly with the new key;
2. the key-averaged ciphertext state is maximally mixed and identical for all plaintexts
   (`OneTimePad.averageCiphertext_eq_averageCiphertext`), and completely decoupled from any
   quantum reference system held by the revoked user (`OneTimePad.averageCiphertextWith_eq`);
3. by the quantum no-cloning theorem (`Cslib.Quantum.not_exists_kraus_clone`), no CPTP Kraus
   channel on any nontrivial quantum system can clone arbitrary quantum states/shares. -/
theorem dynamic_revocable_renewable {ι κ α : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Nontrivial ι]
    (ρ ρ' : OneTimePad.Op ι) (hρ : IsDensityMatrix ρ) (hρ' : IsDensityMatrix ρ')
    (ρ_joint : Matrix ((ι → Bool) × κ) ((ι → Bool) × κ) ℂ)
    (k : (ι → Bool) × (ι → Bool)) (s : Finset α) :
    doUpdateAction .q .f = .qotpAndAssignBot ∧
    OneTimePad.decrypt k (OneTimePad.encrypt k ρ) = ρ ∧
    OneTimePad.averageCiphertext ρ = OneTimePad.averageCiphertext ρ' ∧
    OneTimePad.averageCiphertextWith ρ_joint =
      ((2 ^ Fintype.card ι : ℂ)⁻¹ • (1 : OneTimePad.Op ι)) ⊗ₖ partialTraceLeft ρ_joint ∧
    (¬ ∃ K : α → Matrix (ι × ι) ι ℂ,
      (∑ j ∈ s, (K j)ᴴ * K j = 1) ∧
      ∀ σ : Matrix ι ι ℂ, IsDensityMatrix σ → ∑ j ∈ s, K j * σ * (K j)ᴴ = σ ⊗ₖ σ) :=
  ⟨rfl,
   OneTimePad.decrypt_encrypt k ρ,
   OneTimePad.averageCiphertext_eq_averageCiphertext hρ hρ',
   OneTimePad.averageCiphertextWith_eq ρ_joint,
   Cslib.Quantum.not_exists_kraus_clone s⟩

/-- **Dynamic Property 4 — Independence (`main.tex:510, 525, 532, 565, 579`)**:
when the access policy evolves from `Γ` to `Γ'` and an existing user's attribute list `al` remains
qualified (`Γ.authorized al ∧ Γ'.authorized al`), Procedure 1 leaves `al`'s timestamped entry
unchanged (`aaUpdatePolicy tbl Γ' tNext al = tbl al`) and Procedure 3 requires no modification
(`doUpdateAction .q .q = .noChange`), so existing users do not need to renew their private keys. -/
theorem dynamic_independent {Attr : Type*}
    {tbl : PolicyTable Attr} {Γ : AccessStructure Attr}
    (hcons : PolicyTableConsistent tbl Γ) (Γ' : AccessStructure Attr) (tNext : ℕ)
    {al : Finset Attr} (hΓ : Γ.authorized al) (hΓ' : Γ'.authorized al) :
    aaUpdatePolicy tbl Γ' tNext al = tbl al ∧
    doUpdateAction (tbl al).status (aaUpdatePolicy tbl Γ' tNext al).status = .noChange := by
  have hsnd := procedure1_sound hcons Γ' tNext
  have hunch : aaUpdatePolicy tbl Γ' tNext al = tbl al :=
    hsnd.2.1 al ⟨fun _ ↦ hΓ', fun _ ↦ hΓ⟩
  have hq : (tbl al).status = .q := (hcons al).2.mpr hΓ
  refine ⟨hunch, ?_⟩
  rw [hunch, hq]
  rfl

/-- Concrete non-degenerate witness exercising Procedures 1–3 on `Fin 4` transitioning from
`threshold 2` at `t = 0` to `ofSets {{0, 1, 2}, {3}}` at `t = 1`, hitting all four status
transitions (`q → q`, `q → f`, `f → q`, `f → f`). -/
theorem dynamic_policy_witness :
    let Γ₀ : AccessStructure (Fin 4) := AccessStructure.threshold (Fin 4) 2
    let Γ₁ : AccessStructure (Fin 4) := AccessStructure.ofSets {{0, 1, 2}, {3}}
    let tbl₀ := initPolicyTable Γ₀ 0
    let tbl₁ := aaUpdatePolicy tbl₀ Γ₁ 1
    PolicyTableConsistent tbl₁ Γ₁ ∧
    (tbl₁ {0, 1, 2} = tbl₀ {0, 1, 2} ∧
      doUpdateAction (tbl₀ {0, 1, 2}).status (tbl₁ {0, 1, 2}).status = .noChange) ∧
    (tbl₁ {0, 1} = ⟨{0, 1}, .f, 1⟩ ∧
      doUpdateAction (tbl₀ {0, 1}).status (tbl₁ {0, 1}).status = .qotpAndAssignBot) ∧
    (tbl₁ {3} = ⟨{3}, .q, 1⟩ ∧
      doUpdateAction (tbl₀ {3}).status (tbl₁ {3}).status = .runFreshEncryption) ∧
    (tbl₁ {0} = tbl₀ {0} ∧
      doUpdateAction (tbl₀ {0}).status (tbl₁ {0}).status = .assignBot) := by
  intro Γ₀ Γ₁ tbl₀ tbl₁
  have hcons₀ : PolicyTableConsistent tbl₀ Γ₀ := initPolicyTable_consistent Γ₀ 0
  have hsnd := procedure1_sound hcons₀ Γ₁ 1
  have h012_0 : Γ₀.authorized {0, 1, 2} := by
    rw [AccessStructure.threshold_authorized_iff]; decide
  have h012_1 : Γ₁.authorized {0, 1, 2} := by
    rw [AccessStructure.ofSets_authorized_iff]
    exact ⟨{0, 1, 2}, by simp, Finset.Subset.refl _⟩
  have h01_0 : Γ₀.authorized {0, 1} := by
    rw [AccessStructure.threshold_authorized_iff]; decide
  have h01_1 : ¬ Γ₁.authorized {0, 1} := by
    rw [AccessStructure.ofSets_authorized_iff]
    rintro ⟨b, hb, hsub⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb
    rcases hb with rfl | rfl
    · have : (2 : Fin 4) ∈ ({0, 1} : Finset (Fin 4)) := hsub (by decide)
      exact absurd this (by decide)
    · have : (3 : Fin 4) ∈ ({0, 1} : Finset (Fin 4)) := hsub (by decide)
      exact absurd this (by decide)
  have h3_0 : ¬ Γ₀.authorized {3} := by
    rw [AccessStructure.threshold_authorized_iff]; decide
  have h3_1 : Γ₁.authorized {3} := by
    rw [AccessStructure.ofSets_authorized_iff]
    exact ⟨{3}, by simp, Finset.Subset.refl _⟩
  have h0_0 : ¬ Γ₀.authorized {0} := by
    rw [AccessStructure.threshold_authorized_iff]; decide
  have h0_1 : ¬ Γ₁.authorized {0} := by
    rw [AccessStructure.ofSets_authorized_iff]
    rintro ⟨b, hb, hsub⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb
    rcases hb with rfl | rfl
    · have : (1 : Fin 4) ∈ ({0} : Finset (Fin 4)) := hsub (by decide)
      exact absurd this (by decide)
    · have : (3 : Fin 4) ∈ ({0} : Finset (Fin 4)) := hsub (by decide)
      exact absurd this (by decide)
  have hind := dynamic_independent hcons₀ Γ₁ 1 h012_0 h012_1
  have h01_eq : tbl₁ {0, 1} = ⟨{0, 1}, .f, 1⟩ := hsnd.2.2.1 {0, 1} h01_0 h01_1
  have h01_q : (tbl₀ {0, 1}).status = .q := (hcons₀ {0, 1}).2.mpr h01_0
  have h3_eq : tbl₁ {3} = ⟨{3}, .q, 1⟩ := hsnd.2.2.2 {3} h3_0 h3_1
  have h3_f : (tbl₀ {3}).status = .f := by
    cases hs : (tbl₀ {3}).status
    · exact absurd ((hcons₀ {3}).2.mp hs) h3_0
    · rfl
  have h0_eq : tbl₁ {0} = tbl₀ {0} := hsnd.2.1 {0} ⟨fun h ↦ absurd h h0_0, fun h ↦ absurd h h0_1⟩
  have h0_f : (tbl₀ {0}).status = .f := by
    cases hs : (tbl₀ {0}).status
    · exact absurd ((hcons₀ {0}).2.mp hs) h0_0
    · rfl
  refine ⟨hsnd.1, hind, ⟨h01_eq, ?_⟩, ⟨h3_eq, ?_⟩, ⟨h0_eq, ?_⟩⟩
  · rw [h01_q, h01_eq]; rfl
  · rw [h3_f, h3_eq]; rfl
  · rw [h0_eq, h0_f]; rfl

end Papers.arxiv_2203_10888
