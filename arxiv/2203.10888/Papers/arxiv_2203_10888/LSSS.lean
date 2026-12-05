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

public import CslibFrontier.Computability.Circuit.SpanProgram.Basic
public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Basic
public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Linear
public import Mathlib.Logic.Equiv.Fin.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Linear Secret Sharing Schemes, Composition, and Worked Example

This module formalizes Section 2.4–2.5 of Samanta, Maitra, and Samadder Chaudhury,
*"Proposal for Quantum Ciphertext-Policy Attribute-Based Encryption"* (`arXiv:2203.10888`,
`main.tex:142-272`).

We reuse the canonical monotone access structure (`AccessStructure`), monotone span program
(`MonotoneSpanProgram`), and linear secret-sharing scheme (`linearAccessScheme`) from
`CslibFrontier`, and prove:

1. **LSSS composition theorem** (`main.tex:160-161`, citing Liu–Cao–Wong and Nikov–Nikova):
   substituting a monotone access structure `A₂` for a participant `pz` in `A₁` yields an LSSS
   of size `w₁ + (w₂ - 1) * q`, where `q` is the number of rows labeled by `pz` in the LSSS for
   `A₁`.
2. **Worked LSSS example** (`main.tex:163-272`): the explicit `5 × 4` share-generating matrix `W`
   realizing `((A ∧ B) ∨ (C ∧ D)) ∧ E` over any field of characteristic `≠ 2`, together with its
   exact share equations and linear reconstruction vector `(4, -2, -1)` for `{A, B, E}`.

## Main definitions

* `Papers.arxiv_2203_10888.substituteAccessStructure`: composition `A₁(pz → A₂)` of two monotone
  access structures.
* `Papers.arxiv_2203_10888.mspSize`: total number of rows of a monotone span program.
* `Papers.arxiv_2203_10888.composeMSP`: explicit matrix substitution realizing
  `A₁(pz → A₂)`.
* `Papers.arxiv_2203_10888.exampleMatrix`, `Papers.arxiv_2203_10888.exampleMSP`: the `5 × 4`
  LSSS matrix for `((A ∧ B) ∨ (C ∧ D)) ∧ E`.

## Main results

* `Papers.arxiv_2203_10888.composeMSP_accessStructure`: exact access structure realized by
  `composeMSP`.
* `Papers.arxiv_2203_10888.mspSize_composeMSP`: size identity
  `w₁ + (w₂ - 1) * q` when `1 ≤ w₂`.
* `Papers.arxiv_2203_10888.lsss_composition_theorem`: existential LSSS composition theorem
  (`main.tex:160-161`).
* `Papers.arxiv_2203_10888.exampleMSP_accepts_iff` and
  `Papers.arxiv_2203_10888.example_reconstruct_ABE`: verification of the Section 2.5 example.
-/

public section

namespace Papers.arxiv_2203_10888

open Cslib.Circuits Cslib.Crypto.Protocols.SecretSharing

section Size

variable {F Party : Type*} [Field F]

/-- Total size (number of rows) of a monotone span program over a finite party set. -/
def mspSize [Fintype Party] (P : MonotoneSpanProgram F Party) : ℕ :=
  ∑ p : Party, P.rowDim p

/-- Any monotone span program realizing at least one authorized coalition has size at least `1`. -/
theorem one_le_mspSize_of_accepts [Fintype Party] (P : MonotoneSpanProgram F Party)
    {s : Finset Party} (hs : P.Accepts s) : 1 ≤ mspSize P := by
  by_contra h
  have hzero : mspSize P = 0 := by omega
  have hdim : ∀ p : Party, P.rowDim p = 0 := by
    intro p
    have hle : P.rowDim p ≤ ∑ q : Party, P.rowDim q :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ p)
    have hsum : ∑ q : Party, P.rowDim q = 0 := hzero
    omega
  obtain ⟨w, hw⟩ := (P.accepts_iff_exists_vecMul s).mp hs
  have h0 : P.target = 0 := by
    rw [← hw]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    ext c
    simp only [Matrix.vecMul, dotProduct, Pi.zero_apply]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    exact Fin.elim0 (r.cast (hdim i.1))
  exact P.target_ne_zero h0

end Size

section Composition

variable {F Party : Type*} [Field F] [DecidableEq Party]

/-- Composition `A₁(pz → A₂)` of two monotone access structures (`main.tex:160-161`):
a coalition `s` is authorized iff either `s \ {pz}` is already authorized in `A₁`, or `s` is
authorized in `A₂` and `s ∪ {pz}` is authorized in `A₁`. -/
def substituteAccessStructure (A₁ : AccessStructure Party) (pz : Party)
    (A₂ : AccessStructure Party) : AccessStructure Party where
  authorized s := A₁.authorized (s.erase pz) ∨ (A₂.authorized s ∧ A₁.authorized (insert pz s))
  mono := by
    intro s t hst hs
    rcases hs with hs₁ | ⟨hs₂, hs₁⟩
    · exact Or.inl (A₁.mono (Finset.erase_subset_erase pz hst) hs₁)
    · exact Or.inr ⟨A₂.mono hst hs₂, A₁.mono (Finset.insert_subset_insert pz hst) hs₁⟩

/-- Characterization of authorized coalitions in `substituteAccessStructure`. -/
theorem substituteAccessStructure_authorized_iff (A₁ : AccessStructure Party) (pz : Party)
    (A₂ : AccessStructure Party) (s : Finset Party) :
    (substituteAccessStructure A₁ pz A₂).authorized s ↔
      A₁.authorized (s.erase pz) ∨ (A₂.authorized s ∧ A₁.authorized (insert pz s)) :=
  Iff.rfl

/-- Number of original `P₁` rows kept for party `p` after removing `pz`'s rows. -/
@[expose] def keptRowDim (P₁ : MonotoneSpanProgram F Party) (pz p : Party) : ℕ :=
  if p = pz then 0 else P₁.rowDim p

/-- Column-index equivalence splitting `composeMSP` columns into `P₁`'s columns and `q` fresh
copies of `P₂`'s tail columns. -/
@[expose] def composeColEquiv (d₁ q d₂ : ℕ) :
    Fin (d₁ + 1) ⊕ (Fin q × Fin d₂) ≃ Fin ((d₁ + q * d₂) + 1) :=
  (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans
    (finSumFinEquiv.trans (finCongr (by omega)))

private theorem composeColEquiv_inl_zero (d₁ q d₂ : ℕ) :
    composeColEquiv d₁ q d₂ (Sum.inl 0) = 0 := by
  apply Fin.ext
  simp [composeColEquiv, finSumFinEquiv_apply_left]

private theorem composeColEquiv_ne_zero_inl (d₁ q d₂ : ℕ) {c₁ : Fin (d₁ + 1)} (hc : c₁ ≠ 0) :
    composeColEquiv d₁ q d₂ (Sum.inl c₁) ≠ 0 := by
  intro h
  rw [← composeColEquiv_inl_zero d₁ q d₂] at h
  exact hc (Sum.inl.inj ((composeColEquiv d₁ q d₂).injective h))

private theorem composeColEquiv_ne_zero_inr (d₁ q d₂ : ℕ) (c₂ : Fin q × Fin d₂) :
    composeColEquiv d₁ q d₂ (Sum.inr c₂) ≠ 0 := by
  intro h
  rw [← composeColEquiv_inl_zero d₁ q d₂] at h
  exact Sum.inl_ne_inr ((composeColEquiv d₁ q d₂).injective h).symm

/-- Row-index equivalence splitting a party's rows in `composeMSP` into kept `P₁` rows and
substituted `P₂` rows. -/
@[expose] def composeRowEquiv (k q r₂ : ℕ) :
    Fin k ⊕ (Fin q × Fin r₂) ≃ Fin (k + q * r₂) :=
  (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv

/-- Original `P₁` row vector for a kept row of party `p ≠ pz`. -/
@[expose] def keptRowVec (P₁ : MonotoneSpanProgram F Party) (pz p : Party)
    (r : Fin (keptRowDim P₁ pz p)) : Fin (P₁.tailDim + 1) → F :=
  if hp : p = pz then
    Fin.elim0 (r.cast (by simp [keptRowDim, hp]))
  else
    P₁.matrix p (r.cast (by simp [keptRowDim, hp]))

/-- Entry function for the block-substituted span-program matrix of `composeMSP`. -/
@[expose] def composeRowAux (P₁ P₂ : MonotoneSpanProgram F Party) (pz p : Party) :
    Fin (keptRowDim P₁ pz p) ⊕ (Fin (P₁.rowDim pz) × Fin (P₂.rowDim p)) →
      Fin (P₁.tailDim + 1) ⊕ (Fin (P₁.rowDim pz) × Fin P₂.tailDim) → F
  | Sum.inl r₁, Sum.inl c₁ => keptRowVec P₁ pz p r₁ c₁
  | Sum.inl _, Sum.inr _ => 0
  | Sum.inr (r₁, r₂), Sum.inl c₁ => P₂.matrix p r₂ 0 * P₁.matrix pz r₁ c₁
  | Sum.inr (r₁, r₂), Sum.inr (r₁', c₂) => if r₁' = r₁ then P₂.matrix p r₂ c₂.succ else 0

/-- Explicit monotone span program substitution `P₁(pz → P₂)` (`main.tex:160-161`).
Each row of `P₁` not labeled by `pz` is kept and padded with zeros; each of the `q = P₁.rowDim pz`
rows labeled by `pz` is replaced by a block copy of `P₂` whose first column scales that `pz`-row
and whose tail columns occupy a dedicated fresh coordinate block. -/
@[expose] def composeMSP (P₁ P₂ : MonotoneSpanProgram F Party) (pz : Party) :
    MonotoneSpanProgram F Party where
  tailDim := P₁.tailDim + P₁.rowDim pz * P₂.tailDim
  rowDim p := keptRowDim P₁ pz p + P₁.rowDim pz * P₂.rowDim p
  matrix p := Matrix.of fun r c ↦
    composeRowAux P₁ P₂ pz p
      ((composeRowEquiv (keptRowDim P₁ pz p) (P₁.rowDim pz) (P₂.rowDim p)).symm r)
      ((composeColEquiv P₁.tailDim (P₁.rowDim pz) P₂.tailDim).symm c)

private theorem composeMSP_target_inl (P₁ P₂ : MonotoneSpanProgram F Party) (pz : Party)
    (c₁ : Fin (P₁.tailDim + 1)) :
    (composeMSP P₁ P₂ pz).target
      (composeColEquiv P₁.tailDim (P₁.rowDim pz) P₂.tailDim (Sum.inl c₁)) = P₁.target c₁ := by
  dsimp only [MonotoneSpanProgram.target, composeMSP]
  by_cases hc : c₁ = 0
  · subst hc
    rw [composeColEquiv_inl_zero, Pi.single_eq_same, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne (composeColEquiv_ne_zero_inl _ _ _ hc), Pi.single_eq_of_ne hc]

private theorem composeMSP_target_inr (P₁ P₂ : MonotoneSpanProgram F Party) (pz : Party)
    (c₂ : Fin (P₁.rowDim pz) × Fin P₂.tailDim) :
    (composeMSP P₁ P₂ pz).target
      (composeColEquiv P₁.tailDim (P₁.rowDim pz) P₂.tailDim (Sum.inr c₂)) = 0 := by
  dsimp only [MonotoneSpanProgram.target, composeMSP]
  exact Pi.single_eq_of_ne
    (M := fun _ : Fin ((P₁.tailDim + P₁.rowDim pz * P₂.tailDim) + 1) ↦ F)
    (composeColEquiv_ne_zero_inr _ _ _ c₂) 1

/-- Exact row count of `composeMSP` in terms of `mspSize P₁`, `mspSize P₂`, and
`q = P₁.rowDim pz`. -/
theorem mspSize_composeMSP_eq [Fintype Party] (P₁ P₂ : MonotoneSpanProgram F Party) (pz : Party) :
    mspSize (composeMSP P₁ P₂ pz) =
      (mspSize P₁ - P₁.rowDim pz) + P₁.rowDim pz * mspSize P₂ := by
  have hkept : ∑ p : Party, keptRowDim P₁ pz p = mspSize P₁ - P₁.rowDim pz := by
    have hsplit : ∑ p : Party, P₁.rowDim p =
        P₁.rowDim pz + ∑ p ∈ Finset.univ.erase pz, P₁.rowDim p := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ pz)]
    have hsum_kept : ∑ p : Party, keptRowDim P₁ pz p =
        ∑ p ∈ Finset.univ.erase pz, P₁.rowDim p := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ pz)]
      simp only [keptRowDim, ↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hne : p ≠ pz := (Finset.mem_erase.mp hp).1
      simp [hne]
    rw [hsum_kept, mspSize, hsplit, Nat.add_sub_cancel_left]
  simp only [mspSize, composeMSP, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hkept]
  rfl

/-- Size identity matching `main.tex:160`: `w₁ + (w₂ - 1) * q` whenever `1 ≤ w₂`. -/
theorem mspSize_composeMSP [Fintype Party] (P₁ P₂ : MonotoneSpanProgram F Party) (pz : Party)
    (hw₂ : 1 ≤ mspSize P₂) :
    mspSize (composeMSP P₁ P₂ pz) =
      mspSize P₁ + (mspSize P₂ - 1) * P₁.rowDim pz := by
  rw [mspSize_composeMSP_eq]
  have hq : P₁.rowDim pz ≤ mspSize P₁ :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ pz)
  have hmul : P₁.rowDim pz * mspSize P₂ = P₁.rowDim pz + (mspSize P₂ - 1) * P₁.rowDim pz := by
    rcases Nat.exists_eq_add_of_le hw₂ with ⟨k, hk⟩
    rw [hk, Nat.add_sub_cancel_left]
    ring
  omega

private theorem vecMul_composeMSP_apply (P₁ P₂ : MonotoneSpanProgram F Party) (pz : Party)
    {s : Finset Party} (w : (i : s) → Fin ((composeMSP P₁ P₂ pz).rowDim i.1) → F)
    (c : Fin (P₁.tailDim + 1) ⊕ (Fin (P₁.rowDim pz) × Fin P₂.tailDim)) :
    (∑ i : s, Matrix.vecMul (w i) ((composeMSP P₁ P₂ pz).matrix i.1))
        (composeColEquiv P₁.tailDim (P₁.rowDim pz) P₂.tailDim c) =
      ∑ i : s,
        ((∑ r₁ : Fin (keptRowDim P₁ pz i.1),
            w i (composeRowEquiv _ _ _ (Sum.inl r₁)) *
              composeRowAux P₁ P₂ pz i.1 (Sum.inl r₁) c) +
         ∑ r₁ : Fin (P₁.rowDim pz), ∑ r₂ : Fin (P₂.rowDim i.1),
            w i (composeRowEquiv _ _ _ (Sum.inr (r₁, r₂))) *
              composeRowAux P₁ P₂ pz i.1 (Sum.inr (r₁, r₂)) c) := by
  trans ∑ i : s, Matrix.vecMul (w i) ((composeMSP P₁ P₂ pz).matrix i.1)
      (composeColEquiv P₁.tailDim (P₁.rowDim pz) P₂.tailDim c)
  · exact Finset.sum_apply _ _ _
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let e := composeRowEquiv (keptRowDim P₁ pz i.1) (P₁.rowDim pz) (P₂.rowDim i.1)
  have h1 :
      Matrix.vecMul (w i) ((composeMSP P₁ P₂ pz).matrix i.1)
        (composeColEquiv P₁.tailDim (P₁.rowDim pz) P₂.tailDim c) =
      ∑ r : Fin (keptRowDim P₁ pz i.1 + P₁.rowDim pz * P₂.rowDim i.1),
        w i r * composeRowAux P₁ P₂ pz i.1 (e.symm r) c := by
    change ∑ r : Fin (keptRowDim P₁ pz i.1 + P₁.rowDim pz * P₂.rowDim i.1),
      w i r * composeRowAux P₁ P₂ pz i.1 (e.symm r)
        ((composeColEquiv P₁.tailDim (P₁.rowDim pz) P₂.tailDim).symm
          (composeColEquiv P₁.tailDim (P₁.rowDim pz) P₂.tailDim c)) = _
    simp only [Equiv.symm_apply_apply]
  rw [h1, ← Equiv.sum_comp e, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [e, Equiv.symm_apply_apply]

private theorem sum_keptRowVec_eq_zero_of_eq (P₁ : MonotoneSpanProgram F Party) (pz p : Party)
    (hp : p = pz) (f : Fin (keptRowDim P₁ pz p) → F) (c₁ : Fin (P₁.tailDim + 1)) :
    ∑ r₁ : Fin (keptRowDim P₁ pz p), f r₁ * keptRowVec P₁ pz p r₁ c₁ = 0 := by
  refine Finset.sum_eq_zero fun r₁ _ ↦ ?_
  exact Fin.elim0 (r₁.cast (by simp [keptRowDim, hp]))

private theorem accepts_composeMSP_of_erase (P₁ P₂ : MonotoneSpanProgram F Party) (pz : Party)
    {s : Finset Party} (hs : P₁.Accepts (s.erase pz)) :
    (composeMSP P₁ P₂ pz).Accepts s := by
  obtain ⟨w₁, hw₁⟩ := (P₁.accepts_iff_exists_vecMul (s.erase pz)).mp hs
  rw [(composeMSP P₁ P₂ pz).accepts_iff_exists_vecMul]
  refine ⟨fun i r ↦
    match (composeRowEquiv (keptRowDim P₁ pz i.1) (P₁.rowDim pz) (P₂.rowDim i.1)).symm r with
    | Sum.inl r₁ =>
        if hp : i.1 = pz then 0
        else w₁ ⟨i.1, Finset.mem_erase.mpr ⟨hp, i.2⟩⟩ (r₁.cast (by simp [keptRowDim, hp]))
    | Sum.inr _ => 0, ?_⟩
  ext c_fin
  obtain ⟨c, rfl⟩ := (composeColEquiv P₁.tailDim (P₁.rowDim pz) P₂.tailDim).surjective c_fin
  rw [vecMul_composeMSP_apply]
  cases c with
  | inl c₁ =>
      have hterm : ∀ i : s,
          (∑ r₁ : Fin (keptRowDim P₁ pz i.1),
            (if hp : i.1 = pz then (0 : F)
              else w₁ ⟨i.1, Finset.mem_erase.mpr ⟨hp, i.2⟩⟩
                (r₁.cast (by simp [keptRowDim, hp]))) *
              keptRowVec P₁ pz i.1 r₁ c₁) =
          if hp : i.1 = pz then 0
          else Matrix.vecMul (w₁ ⟨i.1, Finset.mem_erase.mpr ⟨hp, i.2⟩⟩) (P₁.matrix i.1) c₁ := by
        intro i
        by_cases hp : i.1 = pz
        · simp only [hp, ↓reduceDIte]
          exact sum_keptRowVec_eq_zero_of_eq P₁ pz i.1 hp _ c₁
        · simp only [hp, ↓reduceDIte, keptRowVec, Matrix.vecMul, dotProduct]
          have hdim : keptRowDim P₁ pz i.1 = P₁.rowDim i.1 := by simp [keptRowDim, hp]
          exact Equiv.sum_comp (finCongr hdim)
            (fun r ↦ w₁ ⟨i.1, Finset.mem_erase.mpr ⟨hp, i.2⟩⟩ r * P₁.matrix i.1 r c₁)
      simp only [Equiv.symm_apply_apply, composeRowAux, zero_mul, Finset.sum_const_zero, add_zero]
      simp_rw [hterm]
      have hsum_erase :
          (∑ i : s, if hp : i.1 = pz then (0 : F)
            else Matrix.vecMul (w₁ ⟨i.1, Finset.mem_erase.mpr ⟨hp, i.2⟩⟩) (P₁.matrix i.1) c₁) =
          (∑ i : ↥(s.erase pz), Matrix.vecMul (w₁ i) (P₁.matrix i.1)) c₁ := by
        rw [Finset.sum_apply]
        refine Finset.sum_bij_ne_zero
          (fun i _ hi ↦ ⟨i.1, Finset.mem_erase.mpr ⟨fun hp ↦ hi (by simp [hp]), i.2⟩⟩)
          (fun _ _ _ ↦ Finset.mem_univ _)
          (fun a₁ _ _ a₂ _ _ h ↦ Subtype.ext (congrArg (Subtype.val : ↥(s.erase pz) → Party) h))
          (fun b _ hb ↦ ⟨⟨b.1, Finset.mem_of_mem_erase b.2⟩, Finset.mem_univ _,
            by
              have hne : b.1 ≠ pz := (Finset.mem_erase.mp b.2).1
              simpa [hne] using hb,
            Subtype.ext rfl⟩)
          (fun i _ hi ↦ by
            have hne : i.1 ≠ pz := fun hp ↦ hi (by simp [hp])
            simp [hne])
      rw [hsum_erase, hw₁, composeMSP_target_inl]
  | inr c₂ =>
      simp only [Equiv.symm_apply_apply, composeRowAux, mul_zero, zero_mul,
        Finset.sum_const_zero, add_zero]
      rw [composeMSP_target_inr]

private theorem accepts_composeMSP_of_insert (P₁ P₂ : MonotoneSpanProgram F Party) (pz : Party)
    {s : Finset Party} (hs₂ : P₂.Accepts s) (hs₁ : P₁.Accepts (insert pz s)) :
    (composeMSP P₁ P₂ pz).Accepts s := by
  obtain ⟨w₁, hw₁⟩ := (P₁.accepts_iff_exists_vecMul (insert pz s)).mp hs₁
  obtain ⟨w₂, hw₂⟩ := (P₂.accepts_iff_exists_vecMul s).mp hs₂
  rw [(composeMSP P₁ P₂ pz).accepts_iff_exists_vecMul]
  refine ⟨fun i r ↦
    match (composeRowEquiv (keptRowDim P₁ pz i.1) (P₁.rowDim pz) (P₂.rowDim i.1)).symm r with
    | Sum.inl r₁ =>
        if hp : i.1 = pz then 0
        else w₁ ⟨i.1, Finset.mem_insert_of_mem i.2⟩ (r₁.cast (by simp [keptRowDim, hp]))
    | Sum.inr (r₁, r₂) =>
        w₁ ⟨pz, Finset.mem_insert_self pz s⟩ r₁ * w₂ i r₂, ?_⟩
  ext c_fin
  obtain ⟨c, rfl⟩ := (composeColEquiv P₁.tailDim (P₁.rowDim pz) P₂.tailDim).surjective c_fin
  rw [vecMul_composeMSP_apply]
  have hw₂_0 : ∑ i : s, ∑ r₂ : Fin (P₂.rowDim i.1), w₂ i r₂ * P₂.matrix i.1 r₂ 0 = 1 := by
    have h := congrFun hw₂ 0
    simpa [Finset.sum_apply, Matrix.vecMul, dotProduct, MonotoneSpanProgram.target] using h
  have hw₂_succ : ∀ c₂ : Fin P₂.tailDim,
      ∑ i : s, ∑ r₂ : Fin (P₂.rowDim i.1), w₂ i r₂ * P₂.matrix i.1 r₂ c₂.succ = 0 := by
    intro c₂
    have h := congrFun hw₂ c₂.succ
    simpa [Finset.sum_apply, Matrix.vecMul, dotProduct, MonotoneSpanProgram.target,
      Pi.single_eq_of_ne (Fin.succ_ne_zero c₂)] using h
  cases c with
  | inl c₁ =>
      simp only [Equiv.symm_apply_apply, composeRowAux]
      rw [Finset.sum_add_distrib]
      have hfirst :
          (∑ i : s, ∑ r₁ : Fin (keptRowDim P₁ pz i.1),
            (if hp : i.1 = pz then (0 : F)
              else w₁ ⟨i.1, Finset.mem_insert_of_mem i.2⟩ (r₁.cast (by simp [keptRowDim, hp]))) *
              keptRowVec P₁ pz i.1 r₁ c₁) =
          ∑ i : s, if hp : i.1 = pz then 0
            else Matrix.vecMul (w₁ ⟨i.1, Finset.mem_insert_of_mem i.2⟩) (P₁.matrix i.1) c₁ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hp : i.1 = pz
        · simp only [hp, ↓reduceDIte]
          exact sum_keptRowVec_eq_zero_of_eq P₁ pz i.1 hp _ c₁
        · simp only [hp, ↓reduceDIte, keptRowVec, Matrix.vecMul, dotProduct]
          have hdim : keptRowDim P₁ pz i.1 = P₁.rowDim i.1 := by simp [keptRowDim, hp]
          exact Equiv.sum_comp (finCongr hdim)
            (fun r ↦ w₁ ⟨i.1, Finset.mem_insert_of_mem i.2⟩ r * P₁.matrix i.1 r c₁)
      have hsecond :
          (∑ i : s, ∑ r₁ : Fin (P₁.rowDim pz), ∑ r₂ : Fin (P₂.rowDim i.1),
            (w₁ ⟨pz, Finset.mem_insert_self pz s⟩ r₁ * w₂ i r₂) *
              (P₂.matrix i.1 r₂ 0 * P₁.matrix pz r₁ c₁)) =
          Matrix.vecMul (w₁ ⟨pz, Finset.mem_insert_self pz s⟩) (P₁.matrix pz) c₁ := by
        rw [Finset.sum_comm]
        simp only [Matrix.vecMul, dotProduct]
        refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
        have hfactor : ∀ i : s,
            (∑ r₂ : Fin (P₂.rowDim i.1),
              (w₁ ⟨pz, Finset.mem_insert_self pz s⟩ r₁ * w₂ i r₂) *
                (P₂.matrix i.1 r₂ 0 * P₁.matrix pz r₁ c₁)) =
            (w₁ ⟨pz, Finset.mem_insert_self pz s⟩ r₁ * P₁.matrix pz r₁ c₁) *
              (∑ r₂ : Fin (P₂.rowDim i.1), w₂ i r₂ * P₂.matrix i.1 r₂ 0) := by
          intro i
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r₂ _ ↦ by ring
        simp_rw [hfactor]
        rw [← Finset.mul_sum, hw₂_0, mul_one]
      rw [hfirst, hsecond]
      have hcombine :
          (∑ i : s, if hp : i.1 = pz then (0 : F)
            else Matrix.vecMul (w₁ ⟨i.1, Finset.mem_insert_of_mem i.2⟩) (P₁.matrix i.1) c₁) +
            Matrix.vecMul (w₁ ⟨pz, Finset.mem_insert_self pz s⟩) (P₁.matrix pz) c₁ =
          (∑ i : ↥(insert pz s), Matrix.vecMul (w₁ i) (P₁.matrix i.1)) c₁ := by
        rw [Finset.sum_apply]
        have hpart :
            ∑ i : ↥(insert pz s), Matrix.vecMul (w₁ i) (P₁.matrix i.1) c₁ =
              Matrix.vecMul (w₁ ⟨pz, Finset.mem_insert_self pz s⟩) (P₁.matrix pz) c₁ +
                ∑ i ∈ Finset.univ.erase ⟨pz, Finset.mem_insert_self pz s⟩,
                  Matrix.vecMul (w₁ i) (P₁.matrix i.1) c₁ := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨pz, Finset.mem_insert_self pz s⟩)]
        rw [hpart, add_comm]
        congr 1
        refine Finset.sum_bij_ne_zero
          (fun i _ _ ↦ ⟨i.1, Finset.mem_insert_of_mem i.2⟩)
          (fun i _ hi ↦ Finset.mem_erase.mpr
            ⟨fun h ↦ by
              have hp : i.1 = pz := congrArg (Subtype.val : ↥(insert pz s) → Party) h
              exact hi (by simp [hp]),
             Finset.mem_univ _⟩)
          (fun a₁ _ _ a₂ _ _ h ↦
            Subtype.ext (congrArg (Subtype.val : ↥(insert pz s) → Party) h))
          (fun b hb hnz ↦ by
            have hne : b.1 ≠ pz := fun h ↦ (Finset.mem_erase.mp hb).1 (Subtype.ext h)
            have hbs : b.1 ∈ s := (Finset.mem_insert.mp b.2).resolve_left hne
            exact ⟨⟨b.1, hbs⟩, Finset.mem_univ _, by simpa [hne] using hnz, Subtype.ext rfl⟩)
          (fun i _ hi ↦ by
            have hne : i.1 ≠ pz := fun hp ↦ hi (by simp [hp])
            simp [hne])
      rw [hcombine, hw₁, composeMSP_target_inl]
  | inr rc =>
      rcases rc with ⟨r₁', c₂⟩
      simp only [Equiv.symm_apply_apply, composeRowAux, mul_zero, Finset.sum_const_zero, zero_add]
      rw [composeMSP_target_inr]
      have hinner : ∀ i : s,
          (∑ r₁ : Fin (P₁.rowDim pz), ∑ r₂ : Fin (P₂.rowDim i.1),
            (w₁ ⟨pz, Finset.mem_insert_self pz s⟩ r₁ * w₂ i r₂) *
              (if r₁' = r₁ then P₂.matrix i.1 r₂ c₂.succ else 0)) =
          w₁ ⟨pz, Finset.mem_insert_self pz s⟩ r₁' *
            ∑ r₂ : Fin (P₂.rowDim i.1), w₂ i r₂ * P₂.matrix i.1 r₂ c₂.succ := by
        intro i
        have hstep : ∀ r₁ : Fin (P₁.rowDim pz),
            (∑ r₂ : Fin (P₂.rowDim i.1),
              (w₁ ⟨pz, Finset.mem_insert_self pz s⟩ r₁ * w₂ i r₂) *
                (if r₁' = r₁ then P₂.matrix i.1 r₂ c₂.succ else 0)) =
            if r₁ = r₁' then
              w₁ ⟨pz, Finset.mem_insert_self pz s⟩ r₁' *
                ∑ r₂ : Fin (P₂.rowDim i.1), w₂ i r₂ * P₂.matrix i.1 r₂ c₂.succ
            else 0 := by
          intro r₁
          by_cases hrr : r₁ = r₁'
          · subst hrr
            simp only [↓reduceIte, Finset.mul_sum]
            refine Finset.sum_congr rfl fun r₂ _ ↦ by ring
          · have hrr' : r₁' ≠ r₁ := Ne.symm hrr
            simp [hrr, hrr']
        simp_rw [hstep]
        simp
      simp_rw [hinner]
      rw [← Finset.mul_sum, hw₂_succ c₂, mul_zero]

private theorem accepts_composeMSP_mp (P₁ P₂ : MonotoneSpanProgram F Party) (pz : Party)
    {s : Finset Party} (hs : (composeMSP P₁ P₂ pz).Accepts s) :
    P₁.Accepts (s.erase pz) ∨ (P₂.Accepts s ∧ P₁.Accepts (insert pz s)) := by
  obtain ⟨w, hw⟩ := ((composeMSP P₁ P₂ pz).accepts_iff_exists_vecMul s).mp hs
  let α : (i : s) → Fin (keptRowDim P₁ pz i.1) → F := fun i r₁ ↦
    w i (composeRowEquiv _ _ _ (Sum.inl r₁))
  let γ : (i : s) → Fin (P₁.rowDim pz) → Fin (P₂.rowDim i.1) → F := fun i r₁ r₂ ↦
    w i (composeRowEquiv _ _ _ (Sum.inr (r₁, r₂)))
  let coeff : Fin (P₁.rowDim pz) → F := fun r₁ ↦
    ∑ i : s, ∑ r₂ : Fin (P₂.rowDim i.1), γ i r₁ r₂ * P₂.matrix i.1 r₂ 0
  have hcol_inl : ∀ c₁ : Fin (P₁.tailDim + 1),
      (∑ i : s, ∑ r₁ : Fin (keptRowDim P₁ pz i.1), α i r₁ * keptRowVec P₁ pz i.1 r₁ c₁) +
        (∑ r₁ : Fin (P₁.rowDim pz), coeff r₁ * P₁.matrix pz r₁ c₁) = P₁.target c₁ := by
    intro c₁
    have h := congrFun hw (composeColEquiv P₁.tailDim (P₁.rowDim pz) P₂.tailDim (Sum.inl c₁))
    rw [vecMul_composeMSP_apply, composeMSP_target_inl] at h
    simp only [composeRowAux] at h
    rw [Finset.sum_add_distrib] at h
    have h2 :
        (∑ i : s, ∑ r₁ : Fin (P₁.rowDim pz), ∑ r₂ : Fin (P₂.rowDim i.1),
          γ i r₁ r₂ * (P₂.matrix i.1 r₂ 0 * P₁.matrix pz r₁ c₁)) =
        ∑ r₁ : Fin (P₁.rowDim pz), coeff r₁ * P₁.matrix pz r₁ c₁ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
      simp only [coeff, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      refine Finset.sum_congr rfl fun r₂ _ ↦ by ring
    change (∑ i : s, ∑ r₁ : Fin (keptRowDim P₁ pz i.1), α i r₁ * keptRowVec P₁ pz i.1 r₁ c₁) +
      (∑ i : s, ∑ r₁ : Fin (P₁.rowDim pz), ∑ r₂ : Fin (P₂.rowDim i.1),
        γ i r₁ r₂ * (P₂.matrix i.1 r₂ 0 * P₁.matrix pz r₁ c₁)) = P₁.target c₁ at h
    rwa [h2] at h
  have hcol_inr : ∀ (r₁' : Fin (P₁.rowDim pz)) (c₂ : Fin P₂.tailDim),
      ∑ i : s, ∑ r₂ : Fin (P₂.rowDim i.1), γ i r₁' r₂ * P₂.matrix i.1 r₂ c₂.succ = 0 := by
    intro r₁' c₂
    have h := congrFun hw
      (composeColEquiv P₁.tailDim (P₁.rowDim pz) P₂.tailDim (Sum.inr (r₁', c₂)))
    rw [vecMul_composeMSP_apply, composeMSP_target_inr] at h
    simp only [composeRowAux, mul_zero, Finset.sum_const_zero, zero_add] at h
    have hsimpl : ∀ i : s,
        (∑ r₁ : Fin (P₁.rowDim pz), ∑ r₂ : Fin (P₂.rowDim i.1),
          γ i r₁ r₂ * (if r₁' = r₁ then P₂.matrix i.1 r₂ c₂.succ else 0)) =
        ∑ r₂ : Fin (P₂.rowDim i.1), γ i r₁' r₂ * P₂.matrix i.1 r₂ c₂.succ := by
      intro i
      have hstep : ∀ r₁ : Fin (P₁.rowDim pz),
          (∑ r₂ : Fin (P₂.rowDim i.1),
            γ i r₁ r₂ * (if r₁' = r₁ then P₂.matrix i.1 r₂ c₂.succ else 0)) =
          if r₁ = r₁' then ∑ r₂ : Fin (P₂.rowDim i.1), γ i r₁' r₂ * P₂.matrix i.1 r₂ c₂.succ
          else 0 := by
        intro r₁
        by_cases hrr : r₁ = r₁'
        · subst hrr; simp
        · have hrr' : r₁' ≠ r₁ := Ne.symm hrr
          simp [hrr, hrr']
      simp_rw [hstep]
      simp
    change (∑ i : s, ∑ r₁ : Fin (P₁.rowDim pz), ∑ r₂ : Fin (P₂.rowDim i.1),
      γ i r₁ r₂ * (if r₁' = r₁ then P₂.matrix i.1 r₂ c₂.succ else 0)) = 0 at h
    simpa [hsimpl] using h
  by_cases hcoeff : ∀ r₁ : Fin (P₁.rowDim pz), coeff r₁ = 0
  · left
    rw [P₁.accepts_iff_exists_vecMul]
    refine ⟨fun i r ↦
      α ⟨i.1, Finset.mem_of_mem_erase i.2⟩
        (r.cast (by simp [keptRowDim, (Finset.mem_erase.mp i.2).1])), ?_⟩
    ext c₁
    have hc := hcol_inl c₁
    simp only [hcoeff, zero_mul, Finset.sum_const_zero, add_zero] at hc
    rw [← hc, Finset.sum_apply]
    symm
    refine Finset.sum_bij_ne_zero
      (fun i _ hi ↦ ⟨i.1, Finset.mem_erase.mpr
        ⟨fun hp ↦ hi (sum_keptRowVec_eq_zero_of_eq P₁ pz i.1 hp (α i) c₁), i.2⟩⟩)
      (fun _ _ _ ↦ Finset.mem_univ _)
      (fun a₁ _ _ a₂ _ _ h ↦
        Subtype.ext (congrArg (Subtype.val : ↥(s.erase pz) → Party) h))
      (fun b _ hnz ↦ by
        have hne : b.1 ≠ pz := (Finset.mem_erase.mp b.2).1
        refine ⟨⟨b.1, Finset.mem_of_mem_erase b.2⟩, Finset.mem_univ _, ?_, Subtype.ext rfl⟩
        intro hzero
        apply hnz
        rw [← hzero]
        simp only [Matrix.vecMul, dotProduct, keptRowVec, hne, ↓reduceDIte]
        have hdim : P₁.rowDim b.1 = keptRowDim P₁ pz b.1 := by simp [keptRowDim, hne]
        exact Equiv.sum_comp (finCongr hdim)
          (fun r ↦ α ⟨b.1, Finset.mem_of_mem_erase b.2⟩ r *
            P₁.matrix b.1 (r.cast hdim.symm) c₁))
      (fun i _ hi ↦ by
        have hne : i.1 ≠ pz := fun hp ↦ hi (sum_keptRowVec_eq_zero_of_eq P₁ pz i.1 hp (α i) c₁)
        simp only [Matrix.vecMul, dotProduct, keptRowVec, hne, ↓reduceDIte]
        have hdim : keptRowDim P₁ pz i.1 = P₁.rowDim i.1 := by simp [keptRowDim, hne]
        exact Equiv.sum_comp (finCongr hdim)
          (fun r ↦ α i (r.cast hdim.symm) * P₁.matrix i.1 r c₁))
  · right
    push Not at hcoeff
    obtain ⟨r₀, hr₀⟩ := hcoeff
    constructor
    · rw [P₂.accepts_iff_exists_vecMul]
      refine ⟨fun i r₂ ↦ (coeff r₀)⁻¹ * γ i r₀ r₂, ?_⟩
      ext c₂
      rw [Finset.sum_apply]
      induction c₂ using Fin.cases with
      | zero =>
          simp only [Matrix.vecMul, dotProduct, MonotoneSpanProgram.target, Pi.single_eq_same]
          have hfact :
              (∑ i : s, ∑ r₂ : Fin (P₂.rowDim i.1),
                (coeff r₀)⁻¹ * γ i r₀ r₂ * P₂.matrix i.1 r₂ 0) =
              (coeff r₀)⁻¹ * coeff r₀ := by
            simp only [coeff, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            refine Finset.sum_congr rfl fun r₂ _ ↦ by ring
          rw [hfact, inv_mul_cancel₀ hr₀]
      | succ c₂ =>
          simp only [Matrix.vecMul, dotProduct, MonotoneSpanProgram.target,
            Pi.single_eq_of_ne (Fin.succ_ne_zero c₂)]
          have hfact :
              (∑ i : s, ∑ r₂ : Fin (P₂.rowDim i.1),
                (coeff r₀)⁻¹ * γ i r₀ r₂ * P₂.matrix i.1 r₂ c₂.succ) =
              (coeff r₀)⁻¹ *
                (∑ i : s, ∑ r₂ : Fin (P₂.rowDim i.1), γ i r₀ r₂ * P₂.matrix i.1 r₂ c₂.succ) := by
            simp only [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            refine Finset.sum_congr rfl fun r₂ _ ↦ by ring
          rw [hfact, hcol_inr r₀ c₂, mul_zero]
    · rw [P₁.accepts_iff_exists_vecMul]
      refine ⟨fun i r ↦
        if hp : i.1 = pz then coeff (r.cast (by rw [hp]))
        else
          have his : i.1 ∈ s := (Finset.mem_insert.mp i.2).resolve_left hp
          α ⟨i.1, his⟩ (r.cast (by simp [keptRowDim, hp])), ?_⟩
      ext c₁
      rw [← hcol_inl c₁, Finset.sum_apply]
      have hpart :
          ∑ i : ↥(insert pz s),
            Matrix.vecMul
              (fun r ↦ if hp : i.1 = pz then coeff (r.cast (by rw [hp]))
                else α ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left hp⟩
                  (r.cast (by simp [keptRowDim, hp])))
              (P₁.matrix i.1) c₁ =
          (∑ r₁ : Fin (P₁.rowDim pz), coeff r₁ * P₁.matrix pz r₁ c₁) +
            ∑ i ∈ Finset.univ.erase (⟨pz, Finset.mem_insert_self pz s⟩ : ↥(insert pz s)),
              Matrix.vecMul
                (fun r ↦ if hp : i.1 = pz then coeff (r.cast (by rw [hp]))
                  else α ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left hp⟩
                    (r.cast (by simp [keptRowDim, hp])))
                (P₁.matrix i.1) c₁ := by
        rw [← Finset.add_sum_erase _ _
          (Finset.mem_univ (⟨pz, Finset.mem_insert_self pz s⟩ : ↥(insert pz s)))]
        simp [Matrix.vecMul, dotProduct]
      rw [hpart, add_comm]
      congr 1
      symm
      refine Finset.sum_bij_ne_zero
        (fun i _ _ ↦ ⟨i.1, Finset.mem_insert_of_mem i.2⟩)
        (fun i _ hi ↦ Finset.mem_erase.mpr
          ⟨fun h ↦ hi (sum_keptRowVec_eq_zero_of_eq P₁ pz i.1
            (congrArg (Subtype.val : ↥(insert pz s) → Party) h) (α i) c₁), Finset.mem_univ _⟩)
        (fun a₁ _ _ a₂ _ _ h ↦
          Subtype.ext (congrArg (Subtype.val : ↥(insert pz s) → Party) h))
        (fun b hb hnz ↦ by
          have hne : b.1 ≠ pz := fun h ↦ (Finset.mem_erase.mp hb).1 (Subtype.ext h)
          have hbs : b.1 ∈ s := (Finset.mem_insert.mp b.2).resolve_left hne
          refine ⟨⟨b.1, hbs⟩, Finset.mem_univ _, ?_, Subtype.ext rfl⟩
          intro hzero
          apply hnz
          rw [← hzero]
          simp only [Matrix.vecMul, dotProduct, keptRowVec, hne, ↓reduceDIte]
          have hdim : P₁.rowDim b.1 = keptRowDim P₁ pz b.1 := by simp [keptRowDim, hne]
          exact Equiv.sum_comp (finCongr hdim)
            (fun r ↦ α ⟨b.1, hbs⟩ r * P₁.matrix b.1 (r.cast hdim.symm) c₁))
        (fun i _ hi ↦ by
          have hne : i.1 ≠ pz :=
            fun hp ↦ hi (sum_keptRowVec_eq_zero_of_eq P₁ pz i.1 hp (α i) c₁)
          simp only [Matrix.vecMul, dotProduct, keptRowVec, hne, ↓reduceDIte]
          have hdim : keptRowDim P₁ pz i.1 = P₁.rowDim i.1 := by simp [keptRowDim, hne]
          exact Equiv.sum_comp (finCongr hdim)
            (fun r ↦ α i (r.cast hdim.symm) * P₁.matrix i.1 r c₁))

/-- Exact access-structure characterization of `composeMSP`: it realizes
`substituteAccessStructure P₁.accessStructure pz P₂.accessStructure`. -/
theorem composeMSP_accessStructure (P₁ P₂ : MonotoneSpanProgram F Party) (pz : Party) :
    (composeMSP P₁ P₂ pz).accessStructure =
      substituteAccessStructure P₁.accessStructure pz P₂.accessStructure := by
  ext s
  simp only [MonotoneSpanProgram.accessStructure_authorized_iff,
    substituteAccessStructure_authorized_iff]
  constructor
  · exact accepts_composeMSP_mp P₁ P₂ pz
  · rintro (hs | ⟨hs₂, hs₁⟩)
    · exact accepts_composeMSP_of_erase P₁ P₂ pz hs
    · exact accepts_composeMSP_of_insert P₁ P₂ pz hs₂ hs₁

/-- **LSSS Composition Theorem** (`main.tex:160-161`, citing Liu–Cao–Wong and Nikov–Nikova):
if monotone access structures `A₁` and `A₂` (with `A₂` nonempty per Section 2.4) are realized by
linear secret sharing schemes `P₁` and `P₂` of sizes `w₁` and `w₂`, then there exists an LSSS `P`
of size `w₁ + (w₂ - 1) * q` realizing `A₁(pz → A₂)`, where `q` is the number of rows labeled by
`pz` in `P₁`. -/
theorem lsss_composition_theorem [Fintype Party]
    (A₁ A₂ : AccessStructure Party)
    (P₁ P₂ : MonotoneSpanProgram F Party)
    (hP₁ : P₁.accessStructure = A₁)
    (hP₂ : P₂.accessStructure = A₂)
    (hA₂ : ∃ s, A₂.authorized s)
    (pz : Party) :
    ∃ P : MonotoneSpanProgram F Party,
      P.accessStructure = substituteAccessStructure A₁ pz A₂ ∧
      mspSize P = mspSize P₁ + (mspSize P₂ - 1) * P₁.rowDim pz := by
  refine ⟨composeMSP P₁ P₂ pz, ?_, ?_⟩
  · rw [composeMSP_accessStructure, hP₁, hP₂]
  · obtain ⟨s, hs⟩ := hA₂
    rw [← hP₂, MonotoneSpanProgram.accessStructure_authorized_iff] at hs
    exact mspSize_composeMSP P₁ P₂ pz (one_le_mspSize_of_accepts P₂ hs)

end Composition

section WorkedExample

/-- Share-generating matrix `W ∈ F^{5 × 4}` from the Section 2.5 worked example (`main.tex:196-207`)
for the access policy `((A ∧ B) ∨ (C ∧ D)) ∧ E`, where attributes `A, B, C, D, E` correspond to
`0, 1, 2, 3, 4 : Fin 5`. -/
@[expose] def exampleMatrix (F : Type*) [Field F] : Matrix (Fin 5) (Fin 4) F :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 1 | 0, 1 => 1 | 0, 2 => 1 | 0, 3 => 0
    | 1, 0 => 1 | 1, 1 => 1 | 1, 2 => 2 | 1, 3 => 0
    | 2, 0 => 1 | 2, 1 => 1 | 2, 2 => 0 | 2, 3 => 1
    | 3, 0 => 1 | 3, 1 => 1 | 3, 2 => 0 | 3, 3 => 2
    | 4, 0 => 1 | 4, 1 => 2 | 4, 2 => 0 | 4, 3 => 0

/-- Monotone span program on `Fin 5` (`0=A, 1=B, 2=C, 3=D, 4=E`) associated with `exampleMatrix`
(`main.tex:196-209`). -/
@[expose] def exampleMSP (F : Type*) [Field F] : MonotoneSpanProgram F (Fin 5) where
  tailDim := 3
  rowDim := fun _ ↦ 1
  matrix i := Matrix.of fun _ j ↦ exampleMatrix F i j

variable {F : Type*} [Field F]

private theorem example_dot (i : Fin 5) (r : Fin ((exampleMSP F).rowDim i))
    (v : Fin ((exampleMSP F).tailDim + 1) → F) :
    Matrix.mulVec ((exampleMSP F).matrix i) v r =
      exampleMatrix F i 0 * v (0 : Fin 4) + exampleMatrix F i 1 * v (1 : Fin 4) +
        exampleMatrix F i 2 * v (2 : Fin 4) + exampleMatrix F i 3 * v (3 : Fin 4) := by
  change ∑ j : Fin 4, exampleMatrix F i j * v j = _
  rw [Fin.sum_univ_four]

/-- Explicit share formulas `λ_A, λ_B, λ_C, λ_D, λ_E` (`main.tex:210-216`). -/
theorem example_shares (s r₁ r₂ r₃ : F) :
    let k : LinearKey (exampleMSP F) := ![r₁, r₂, r₃]
    let r0 : Fin 1 := 0
    linearShare (exampleMSP F) k s 0 r0 = s + r₁ + r₂ ∧
    linearShare (exampleMSP F) k s 1 r0 = s + r₁ + 2 * r₂ ∧
    linearShare (exampleMSP F) k s 2 r0 = s + r₁ + r₃ ∧
    linearShare (exampleMSP F) k s 3 r0 = s + r₁ + 2 * r₃ ∧
    linearShare (exampleMSP F) k s 4 r0 = s + 2 * r₁ := by
  let k : LinearKey (exampleMSP F) := ![r₁, r₂, r₃]
  let r0 : Fin 1 := 0
  have hrow : ∀ i : Fin 5,
      linearShare (exampleMSP F) k s i r0 =
        exampleMatrix F i 0 * s + exampleMatrix F i 1 * r₁ +
          exampleMatrix F i 2 * r₂ + exampleMatrix F i 3 * r₃ := fun i ↦
    (example_dot i r0 (Fin.cons s k)).trans rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (rw [hrow]; simp [exampleMatrix])

/-- Explicit linear reconstruction for `{A, B, E}` with coefficient vector `c = (4, -2, -1)`
(`main.tex:262-270`). -/
theorem example_reconstruct_ABE (s r₁ r₂ r₃ : F) :
    let k : LinearKey (exampleMSP F) := ![r₁, r₂, r₃]
    let r0 : Fin 1 := 0
    4 * linearShare (exampleMSP F) k s 0 r0 +
      (-2) * linearShare (exampleMSP F) k s 1 r0 +
      (-1) * linearShare (exampleMSP F) k s 4 r0 = s := by
  obtain ⟨hA, hB, _, _, hE⟩ := example_shares s r₁ r₂ r₃
  simp only [hA, hB, hE]
  ring

/-- Over any field of characteristic `≠ 2`, `exampleMSP` realizes the exact access policy
`((A ∧ B) ∨ (C ∧ D)) ∧ E` (`main.tex:163-209`). -/
theorem exampleMSP_accepts_iff (h2 : (2 : F) ≠ 0) (s : Finset (Fin 5)) :
    (exampleMSP F).Accepts s ↔
      (((0 : Fin 5) ∈ s ∧ (1 : Fin 5) ∈ s) ∨ ((2 : Fin 5) ∈ s ∧ (3 : Fin 5) ∈ s)) ∧
        (4 : Fin 5) ∈ s := by
  have h4ne : (4 : F) ≠ 0 := by
    intro h40
    apply h2
    have hmul : (2 : F) * 2 = 0 := by
      have : (2 : F) * 2 = 4 := by norm_num
      rw [this, h40]
    exact mul_self_eq_zero.mp hmul
  constructor
  · intro hs
    by_contra hnot
    have hcases : (4 : Fin 5) ∉ s ∨
        (((0 : Fin 5) ∉ s ∨ (1 : Fin 5) ∉ s) ∧ ((2 : Fin 5) ∉ s ∨ (3 : Fin 5) ∉ s)) := by
      tauto
    rcases hcases with h4 | ⟨h01, h23⟩
    · refine MonotoneSpanProgram.not_accepts_of_exists_nullVector (exampleMSP F)
        ![1, -1, 0, 0] rfl (fun i hi ↦ ?_) hs
      ext r
      rw [example_dot]
      fin_cases i
      · simp [exampleMatrix]
      · simp [exampleMatrix]
      · simp [exampleMatrix]
      · simp [exampleMatrix]
      · exact absurd hi h4
    · let x₂ : F := if (0 : Fin 5) ∈ s then -(2 : F)⁻¹ else -(4 : F)⁻¹
      let x₃ : F := if (2 : Fin 5) ∈ s then -(2 : F)⁻¹ else -(4 : F)⁻¹
      refine MonotoneSpanProgram.not_accepts_of_exists_nullVector (exampleMSP F)
        ![1, -(2 : F)⁻¹, x₂, x₃] rfl (fun i hi ↦ ?_) hs
      ext r
      rw [example_dot]
      fin_cases i
      · have h0 : (0 : Fin 5) ∈ s := hi
        simp [exampleMatrix, x₂, h0]
        field_simp [h2]; ring
      · have h0 : (0 : Fin 5) ∉ s := h01.resolve_right (not_not.mpr hi)
        simp [exampleMatrix, x₂, h0]
        field_simp [h2, h4ne]; ring
      · have h2m : (2 : Fin 5) ∈ s := hi
        simp [exampleMatrix, x₃, h2m]
        field_simp [h2]; ring
      · have h2m : (2 : Fin 5) ∉ s := h23.resolve_right (not_not.mpr hi)
        simp [exampleMatrix, x₃, h2m]
        field_simp [h2, h4ne]; ring
      · simp [exampleMatrix]
        field_simp [h2]; ring
  · rintro ⟨⟨h0, h1⟩ | ⟨h2m, h3⟩, h4⟩
    · refine (exampleMSP F).accepts_mono (a := {0, 1, 4}) ?_ ?_
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      · rw [(exampleMSP F).accepts_iff_exists_vecMul]
        refine ⟨fun i _ ↦ if i.1 = 0 then 4 else if i.1 = 1 then -2 else -1, ?_⟩
        have hgoal : ∀ k : Fin 4,
            (∑ i : ({0, 1, 4} : Finset (Fin 5)),
              Matrix.vecMul (fun _ ↦ if i.1 = 0 then (4 : F) else if i.1 = 1 then -2 else -1)
                ((exampleMSP F).matrix i.1)) k =
              Pi.single (M := fun _ : Fin 4 ↦ F) 0 (1 : F) k := by
          intro k
          trans ∑ i : ({0, 1, 4} : Finset (Fin 5)),
            (if i.1 = 0 then (4 : F) else if i.1 = 1 then -2 else -1) * exampleMatrix F i.1 k
          · trans ∑ i : ({0, 1, 4} : Finset (Fin 5)),
              Matrix.vecMul (fun _ ↦ if i.1 = 0 then (4 : F) else if i.1 = 1 then -2 else -1)
                ((exampleMSP F).matrix i.1) k
            · exact Finset.sum_apply _ _ _
            · refine Finset.sum_congr rfl fun i _ ↦ ?_
              change ∑ _ : Fin 1, _ = _
              simp [exampleMSP]
          · have hcoe :
                (∑ i : ({0, 1, 4} : Finset (Fin 5)),
                  (if i.1 = 0 then (4 : F) else if i.1 = 1 then -2 else -1) *
                    exampleMatrix F i.1 k) =
                ∑ i ∈ ({0, 1, 4} : Finset (Fin 5)),
                  (if i = 0 then (4 : F) else if i = 1 then -2 else -1) *
                    exampleMatrix F i k :=
              Finset.sum_coe_sort ({0, 1, 4} : Finset (Fin 5))
                (fun i ↦ (if i = 0 then (4 : F) else if i = 1 then -2 else -1) *
                  exampleMatrix F i k)
            rw [hcoe]
            simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert,
              Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true, ↓reduceIte]
            fin_cases k <;> simp [exampleMatrix] <;> ring
        ext j
        exact hgoal j
    · refine (exampleMSP F).accepts_mono (a := {2, 3, 4}) ?_ ?_
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      · rw [(exampleMSP F).accepts_iff_exists_vecMul]
        refine ⟨fun i _ ↦ if i.1 = 2 then 4 else if i.1 = 3 then -2 else -1, ?_⟩
        have hgoal : ∀ k : Fin 4,
            (∑ i : ({2, 3, 4} : Finset (Fin 5)),
              Matrix.vecMul (fun _ ↦ if i.1 = 2 then (4 : F) else if i.1 = 3 then -2 else -1)
                ((exampleMSP F).matrix i.1)) k =
              Pi.single (M := fun _ : Fin 4 ↦ F) 0 (1 : F) k := by
          intro k
          trans ∑ i : ({2, 3, 4} : Finset (Fin 5)),
            (if i.1 = 2 then (4 : F) else if i.1 = 3 then -2 else -1) * exampleMatrix F i.1 k
          · trans ∑ i : ({2, 3, 4} : Finset (Fin 5)),
              Matrix.vecMul (fun _ ↦ if i.1 = 2 then (4 : F) else if i.1 = 3 then -2 else -1)
                ((exampleMSP F).matrix i.1) k
            · exact Finset.sum_apply _ _ _
            · refine Finset.sum_congr rfl fun i _ ↦ ?_
              change ∑ _ : Fin 1, _ = _
              simp [exampleMSP]
          · have hcoe :
                (∑ i : ({2, 3, 4} : Finset (Fin 5)),
                  (if i.1 = 2 then (4 : F) else if i.1 = 3 then -2 else -1) *
                    exampleMatrix F i.1 k) =
                ∑ i ∈ ({2, 3, 4} : Finset (Fin 5)),
                  (if i = 2 then (4 : F) else if i = 3 then -2 else -1) *
                    exampleMatrix F i k :=
              Finset.sum_coe_sort ({2, 3, 4} : Finset (Fin 5))
                (fun i ↦ (if i = 2 then (4 : F) else if i = 3 then -2 else -1) *
                  exampleMatrix F i k)
            rw [hcoe]
            simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert,
              Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true, ↓reduceIte]
            fin_cases k <;> simp [exampleMatrix] <;> ring
        ext j
        exact hgoal j

end WorkedExample

end Papers.arxiv_2203_10888
