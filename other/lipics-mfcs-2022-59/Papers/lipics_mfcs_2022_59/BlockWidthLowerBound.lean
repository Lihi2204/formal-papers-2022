module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Itsykson and Artur Riazanov, "Automating
   OBDD proofs is NP-hard", lipics-mfcs-2022-59, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2022.59. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_mfcs_2022_59.BlockWidthGame
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Block-Width Lower Bound and Theorem 6 (Section 3)

Completes Section 3 by proving the UNSAT block-width lower bound for `amFormula` via the
Duplicator game and packaging the `encodeAM` reduction into Theorem 6.
-/

public section

namespace Papers.lipics_mfcs_2022_59

open Cslib.Logic.PL

section AMFormula

/-! ### Part 5: UNSAT Block-Width Lower Bound via the Duplicator Game -/

/-- A Duplicator configuration for `amFormula φ n b` assigns to a subset `S` of blocks
`(Fin (amNumBlocks n b))` a partial assignment `w` of length `level t`, distinct child pointers
`p₁, p₂` (for non-leaf blocks), and a falsified clause index `q` (for leaf blocks). -/
private structure AMState (φ : CNF ℕ) (n b : ℕ) where
  S : Finset (Fin (amNumBlocks n b))
  w : (t : Fin (amNumBlocks n b)) → Fin n → Bool
  p1 : Fin (amNumBlocks n b) → Fin (amWidthL b)
  p2 : Fin (amNumBlocks n b) → Fin (amWidthL b)
  q : Fin (amNumBlocks n b) → Fin φ.length
  /-- Distinct child targets among active internal blocks. -/
  p_ne : ∀ t ∈ S, blockLevel (amWidthL b) t.val < n → p1 t ≠ p2 t
  p_inj : ∀ t₁ ∈ S, ∀ t₂ ∈ S, t₁ ≠ t₂ →
    blockLevel (amWidthL b) t₁.val = blockLevel (amWidthL b) t₂.val →
    blockLevel (amWidthL b) t₁.val < n →
    p1 t₁ ≠ p1 t₂ ∧ p1 t₁ ≠ p2 t₂ ∧ p2 t₁ ≠ p1 t₂ ∧ p2 t₁ ≠ p2 t₂
  /-- Child consistency for `p1` (extends `w t` with `level ↦ false`). -/
  cons1 : ∀ t ∈ S, ∀ (hd : blockLevel (amWidthL b) t.val < n),
    let ch : Fin (amNumBlocks n b) :=
      ⟨childBlock (amWidthL b) (blockLevel (amWidthL b) t.val) (p1 t).val,
        childBlock_lt_numBlocks hd (p1 t).isLt⟩
    ch ∈ S →
    (∀ v : Fin n, v.val < blockLevel (amWidthL b) t.val → w ch v = w t v) ∧
    w ch ⟨blockLevel (amWidthL b) t.val, hd⟩ = false
  /-- Child consistency for `p2` (extends `w t` with `level ↦ true`). -/
  cons2 : ∀ t ∈ S, ∀ (hd : blockLevel (amWidthL b) t.val < n),
    let ch : Fin (amNumBlocks n b) :=
      ⟨childBlock (amWidthL b) (blockLevel (amWidthL b) t.val) (p2 t).val,
        childBlock_lt_numBlocks hd (p2 t).isLt⟩
    ch ∈ S →
    (∀ v : Fin n, v.val < blockLevel (amWidthL b) t.val → w ch v = w t v) ∧
    w ch ⟨blockLevel (amWidthL b) t.val, hd⟩ = true
  /-- Leaf blocks point to a clause of `φ` falsified by `w t`. -/
  leaf_falsified : ∀ t ∈ S, blockLevel (amWidthL b) t.val = n →
    (φ[(q t).val]'(q t).isLt).eval (fun v => if hv : v < n then w t ⟨v, hv⟩ else false) = false

/-- Decode a block-local assignment for block `t` from an `AMState`. -/
private def AMState.blockFn {φ : CNF ℕ} {n b : ℕ} (st : AMState φ n b)
    (t : Fin (amNumBlocks n b)) : ℕ → Bool :=
  let m := φ.length
  let ℓ := amBlockSize n m b
  let kL := amBitsL b
  let lvl := blockLevel (amWidthL b) t.val
  fun v =>
    let off := v % ℓ
    if off < 2 * n then
      let idx := off / 2
      let pol := decide (off % 2 = 1)
      if hidx : idx < n then
        decide (idx < lvl ∧ st.w t ⟨idx, hidx⟩ = !pol)
      else false
    else if off < 2 * n + kL then
      Nat.testBit (st.p1 t).val (off - 2 * n)
    else if off < 2 * n + 2 * kL then
      Nat.testBit (st.p2 t).val (off - (2 * n + kL))
    else
      Nat.testBit (st.q t).val (off - (2 * n + 2 * kL))

/-- Convert an `AMState` into a `BlockAssign ℕ (Fin (amNumBlocks n b))`. -/
private def AMState.toBlockAssign {φ : CNF ℕ} {n b : ℕ} (st : AMState φ n b) :
    BlockAssign ℕ (Fin (amNumBlocks n b)) :=
  fun t => if t ∈ st.S then some (st.blockFn t) else none

private theorem blockFn_varD {φ : CNF ℕ} {n b : ℕ} (st : AMState φ n b)
    (t : Fin (amNumBlocks n b)) {v : ℕ} (hv : v < n) (pol : Bool) :
    st.blockFn t (varD n φ.length b t.val v pol) =
      decide (v < blockLevel (amWidthL b) t.val ∧ st.w t ⟨v, hv⟩ = !pol) := by
  unfold AMState.blockFn
  rw [varD_eq]
  set ℓ := amBlockSize n φ.length b
  have hoff : 2 * v + (if pol then 1 else 0) < ℓ := by
    rw [show ℓ = 2 * n + 2 * amBitsL b + amBitsQ φ.length from amBlockSize_eq _ _ _, amBitsQ_eq]
    cases pol <;> simp <;> omega
  have hmod :
      (t.val * ℓ + 2 * v + (if pol then 1 else 0)) % ℓ = 2 * v + (if pol then 1 else 0) := by
    rw [Nat.add_assoc, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hoff]
  dsimp only
  rw [hmod]
  have hlt : 2 * v + (if pol then 1 else 0) < 2 * n := by cases pol <;> simp <;> omega
  simp only [hlt, ↓reduceIte]
  have hdiv : (2 * v + (if pol then 1 else 0)) / 2 = v := by cases pol <;> simp; omega
  have hrem : decide ((2 * v + (if pol then 1 else 0)) % 2 = 1) = pol := by cases pol <;> simp
  simp only [hdiv, hv, ↓reduceDIte, hrem]

private theorem blockFn_varP1 {φ : CNF ℕ} {n b : ℕ} (st : AMState φ n b)
    (t : Fin (amNumBlocks n b)) {j : ℕ} (hj : j < amBitsL b) :
    st.blockFn t (varP1 n φ.length b t.val j) = Nat.testBit (st.p1 t).val j := by
  unfold AMState.blockFn
  rw [varP1_eq]
  set ℓ := amBlockSize n φ.length b
  have hoff : 2 * n + j < ℓ := by
    rw [show ℓ = 2 * n + 2 * amBitsL b + amBitsQ φ.length from amBlockSize_eq _ _ _, amBitsQ_eq]
    omega
  have hmod : (t.val * ℓ + 2 * n + j) % ℓ = 2 * n + j := by
    rw [Nat.add_assoc, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hoff]
  simp only [hmod]
  have h1 : ¬ (2 * n + j < 2 * n) := by omega
  have h2 : 2 * n + j < 2 * n + amBitsL b := by omega
  simp only [h1, h2, ↓reduceIte, Nat.add_sub_cancel_left]

private theorem blockFn_varP2 {φ : CNF ℕ} {n b : ℕ} (st : AMState φ n b)
    (t : Fin (amNumBlocks n b)) {j : ℕ} (hj : j < amBitsL b) :
    st.blockFn t (varP2 n φ.length b t.val j) = Nat.testBit (st.p2 t).val j := by
  unfold AMState.blockFn
  rw [varP2_eq]
  set ℓ := amBlockSize n φ.length b
  have hoff : 2 * n + amBitsL b + j < ℓ := by
    rw [show ℓ = 2 * n + 2 * amBitsL b + amBitsQ φ.length from amBlockSize_eq _ _ _, amBitsQ_eq]
    omega
  have hmod : (t.val * ℓ + 2 * n + amBitsL b + j) % ℓ = 2 * n + amBitsL b + j := by
    have heq : t.val * ℓ + 2 * n + amBitsL b + j = ℓ * t.val + (2 * n + amBitsL b + j) := by ring
    rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt hoff]
  simp only [hmod]
  have h1 : ¬ (2 * n + amBitsL b + j < 2 * n) := by omega
  have h2 : ¬ (2 * n + amBitsL b + j < 2 * n + amBitsL b) := by omega
  have h3 : 2 * n + amBitsL b + j < 2 * n + 2 * amBitsL b := by omega
  simp only [h1, h2, h3, ↓reduceIte]
  congr 1; omega

private theorem blockFn_varQ {φ : CNF ℕ} {n b : ℕ} (st : AMState φ n b)
    (t : Fin (amNumBlocks n b)) {j : ℕ} (hj : j < amBitsQ φ.length) :
    st.blockFn t (varQ n φ.length b t.val j) = Nat.testBit (st.q t).val j := by
  unfold AMState.blockFn
  rw [varQ_eq]
  set ℓ := amBlockSize n φ.length b
  have hoff : 2 * n + 2 * amBitsL b + j < ℓ := by
    rw [show ℓ = 2 * n + 2 * amBitsL b + amBitsQ φ.length from amBlockSize_eq _ _ _]
    omega
  have hmod : (t.val * ℓ + 2 * n + 2 * amBitsL b + j) % ℓ = 2 * n + 2 * amBitsL b + j := by
    have heq : t.val * ℓ + 2 * n + 2 * amBitsL b + j =
        ℓ * t.val + (2 * n + 2 * amBitsL b + j) := by ring
    rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt hoff]
  simp only [hmod]
  have h1 : ¬ (2 * n + 2 * amBitsL b + j < 2 * n) := by omega
  have h2 : ¬ (2 * n + 2 * amBitsL b + j < 2 * n + amBitsL b) := by omega
  have h3 : ¬ (2 * n + 2 * amBitsL b + j < 2 * n + 2 * amBitsL b) := by omega
  simp only [h1, h2, h3, ↓reduceIte]
  congr 1; omega

private theorem blockLevel_le_n {n b : ℕ} (t : Fin (amNumBlocks n b)) :
    blockLevel (amWidthL b) t.val ≤ n := by
  rw [blockLevel_eq]
  split_ifs with h0
  · exact Nat.zero_le _
  · have ht := lt_of_lt_of_eq t.isLt (amNumBlocks_eq n b)
    have hL : 0 < amWidthL b := by rw [amWidthL_eq]; omega
    have hdiv : (t.val - 1) / amWidthL b < n := (Nat.div_lt_iff_lt_mul hL).2 (by omega)
    omega

private theorem blockLevel_of_mem_levelBlocks {L d t : ℕ} (ht : t ∈ levelBlocks L d) :
    blockLevel L t = d := by
  cases d with
  | zero =>
    simp only [levelBlocks_zero, List.mem_singleton] at ht
    subst ht; rfl
  | succ d' =>
    simp only [levelBlocks_succ, List.mem_map, List.mem_range] at ht
    obtain ⟨a, ha, rfl⟩ := ht
    exact blockLevel_childBlock ha

private theorem childBlock_inj {L d a₁ a₂ : ℕ}
    (h : childBlock L d a₁ = childBlock L d a₂) : a₁ = a₂ := by
  rw [childBlock_eq, childBlock_eq] at h; omega

/-- **UNSAT Block-Width Lower Bound**: If `φ` is unsatisfiable (with `1 ≤ n`, `1 ≤ φ.length`,
variables `< n`), then `amFormula φ n b` has no resolution refutation of block-width at most `b`. -/
theorem amFormula_not_refutableInBlockWidth_of_unsat {φ : CNF ℕ} {n b : ℕ}
    (hn : 1 ≤ n) (hm : 1 ≤ φ.length)
    (hvars : ∀ c ∈ φ, ∀ l ∈ c, l.1 < n)
    (hunsat : ¬ φ.Satisfiable) :
    let ℓ := amBlockSize n φ.length b
    ¬ RefutableInBlockWidth (fun v => v / ℓ) (amFormula φ n b) b := by
  intro ℓ
  set K := amNumBlocks n b
  set L := amWidthL b
  -- Map `ℕ → Fin K` clamping out-of-range indices (all formula variables have `v / ℓ < K`)
  have hKpos : 0 < K := by rw [show K = n * amWidthL b + 1 from amNumBlocks_eq _ _]; omega
  let partFin : ℕ → Fin K := fun v =>
    if h : v / ℓ < K then ⟨v / ℓ, h⟩ else ⟨0, hKpos⟩
  have hpart_eq : ∀ {v : ℕ}, v < K * ℓ → (partFin v).val = v / ℓ := by
    intro v hv
    have hℓpos : 0 < ℓ := by
      rw [show ℓ = 2 * n + 2 * amBitsL b + amBitsQ φ.length from amBlockSize_eq _ _ _, amBitsQ_eq]
      omega
    have hdiv : v / ℓ < K := (Nat.div_lt_iff_lt_mul hℓpos).2 hv
    simp [partFin, hdiv]
  -- Reduce `RefutableInBlockWidth (fun v => v / ℓ)` to `RefutableInBlockWidth partFin`
  intro href
  have hrefFin : RefutableInBlockWidth partFin (amFormula φ n b) b := by
    obtain ⟨ls, hp, hnil, hbw⟩ := href
    refine ⟨ls, hp, hnil, fun c hc => ?_⟩
    have hcard : clauseBlockWidth partFin c ≤ clauseBlockWidth (fun v => v / ℓ) c := by
      rw [clauseBlockWidth_eq, clauseBlockWidth_eq]
      have himg : (c.map fun l => partFin l.1).toFinset =
          ((c.map fun l => l.1 / ℓ).toFinset).image
            (fun q => if h : q < K then (⟨q, h⟩ : Fin K) else ⟨0, hKpos⟩) := by
        ext t
        simp only [List.mem_toFinset, List.mem_map, Finset.mem_image]
        constructor
        · rintro ⟨l, hl, rfl⟩
          exact ⟨l.1 / ℓ, ⟨l, hl, rfl⟩, rfl⟩
        · rintro ⟨q, ⟨l, hl, rfl⟩, rfl⟩
          exact ⟨l, hl, rfl⟩
      rw [himg]
      exact Finset.card_image_le
    exact hcard.trans (hbw c hc)
  -- Define Duplicator family `ℋ` of `AMState.toBlockAssign`
  let ℋ : Set (BlockAssign ℕ (Fin K)) := {ρ | ∃ st : AMState φ n b, ρ = st.toBlockAssign}
  refine not_refutableInBlockWidth_of_duplicatorFamily partFin (amFormula φ n b) b ℋ ?_ ?_ ?_ ?_
    hrefFin
  · -- Nonempty: empty state `S = ∅`
    have hLpos : 0 < L := by rw [show L = 3 * b + 2 from amWidthL_eq _]; omega
    refine ⟨(AMState.mk ∅ (fun _ _ => false) (fun _ => ⟨0, hLpos⟩) (fun _ => ⟨0, hLpos⟩)
      (fun _ => ⟨0, hm⟩) (by simp) (by simp) (by simp) (by simp) (by simp)).toBlockAssign,
      _, rfl⟩
  · -- Closure under restriction to `T : Finset (Fin K)`
    rintro ρ ⟨st, rfl⟩ T
    let st' : AMState φ n b :=
      { S := st.S ∩ T
        w := st.w
        p1 := st.p1
        p2 := st.p2
        q := st.q
        p_ne := fun t ht => st.p_ne t (Finset.mem_inter.1 ht).1
        p_inj := fun t₁ ht₁ t₂ ht₂ =>
          st.p_inj t₁ (Finset.mem_inter.1 ht₁).1 t₂ (Finset.mem_inter.1 ht₂).1
        cons1 := fun t ht hd hch =>
          st.cons1 t (Finset.mem_inter.1 ht).1 hd (Finset.mem_inter.1 hch).1
        cons2 := fun t ht hd hch =>
          st.cons2 t (Finset.mem_inter.1 ht).1 hd (Finset.mem_inter.1 hch).1
        leaf_falsified := fun t ht => st.leaf_falsified t (Finset.mem_inter.1 ht).1 }
    refine ⟨st', ?_⟩
    funext t
    simp only [BlockAssign.restrict_apply, AMState.toBlockAssign, st', Finset.mem_inter]
    by_cases hT : t ∈ T <;> by_cases hS : t ∈ st.S <;> simp [hT, hS]
    rfl
  · -- Extension by one block `t'` when `|dom ρ| ≤ b`
    rintro ρ ⟨st, rfl⟩ hdom t'
    by_cases ht'S : t' ∈ st.S
    · exact ⟨st.toBlockAssign, ⟨st, rfl⟩, fun _ _ => rfl, by simp [AMState.toBlockAssign, ht'S]⟩
    have hScard : st.S.card ≤ b := by
      have hdom_eq : st.toBlockAssign.dom = st.S := by
        ext t; simp [BlockAssign.mem_dom, AMState.toBlockAssign]
      rwa [hdom_eq] at hdom
    -- Step A: Choose `w'` for `t'` (follow unique active parent pointing to `t'`, if any)
    let isPar1 (t : Fin K) : Prop :=
      t ∈ st.S ∧ ∃ hd : blockLevel L t.val < n,
        childBlock L (blockLevel L t.val) (st.p1 t).val = t'.val
    let isPar2 (t : Fin K) : Prop :=
      t ∈ st.S ∧ ∃ hd : blockLevel L t.val < n,
        childBlock L (blockLevel L t.val) (st.p2 t).val = t'.val
    -- Uniqueness of active parent pointing to `t'`
    have huniq12 : ∀ t₁ t₂, isPar1 t₁ → isPar2 t₂ → False := by
      rintro t₁ t₂ ⟨h1S, hd1, heq1⟩ ⟨h2S, hd2, heq2⟩
      have hl1 := blockLevel_childBlock (d := blockLevel L t₁.val) (st.p1 t₁).isLt
      have hl2 := blockLevel_childBlock (d := blockLevel L t₂.val) (st.p2 t₂).isLt
      rw [heq1] at hl1; rw [heq2] at hl2
      have hlev : blockLevel L t₁.val = blockLevel L t₂.val := by omega
      rw [hlev] at heq1
      have hp := childBlock_inj (heq1.trans heq2.symm)
      by_cases ht12 : t₁ = t₂
      · subst ht12; exact st.p_ne t₁ h1S hd1 (Fin.ext hp)
      · exact (st.p_inj t₁ h1S t₂ h2S ht12 hlev hd1).2.1 (Fin.ext hp)
    have huniq11 : ∀ t₁ t₂, isPar1 t₁ → isPar1 t₂ → t₁ = t₂ := by
      rintro t₁ t₂ ⟨h1S, hd1, heq1⟩ ⟨h2S, hd2, heq2⟩
      by_contra hne
      have hl1 := blockLevel_childBlock (d := blockLevel L t₁.val) (st.p1 t₁).isLt
      have hl2 := blockLevel_childBlock (d := blockLevel L t₂.val) (st.p1 t₂).isLt
      rw [heq1] at hl1; rw [heq2] at hl2
      have hlev : blockLevel L t₁.val = blockLevel L t₂.val := by omega
      rw [hlev] at heq1
      exact (st.p_inj t₁ h1S t₂ h2S hne hlev hd1).1
        (Fin.ext (childBlock_inj (heq1.trans heq2.symm)))
    have huniq22 : ∀ t₁ t₂, isPar2 t₁ → isPar2 t₂ → t₁ = t₂ := by
      rintro t₁ t₂ ⟨h1S, hd1, heq1⟩ ⟨h2S, hd2, heq2⟩
      by_contra hne
      have hl1 := blockLevel_childBlock (d := blockLevel L t₁.val) (st.p2 t₁).isLt
      have hl2 := blockLevel_childBlock (d := blockLevel L t₂.val) (st.p2 t₂).isLt
      rw [heq1] at hl1; rw [heq2] at hl2
      have hlev : blockLevel L t₁.val = blockLevel L t₂.val := by omega
      rw [hlev] at heq1
      exact (st.p_inj t₁ h1S t₂ h2S hne hlev hd1).2.2.2
        (Fin.ext (childBlock_inj (heq1.trans heq2.symm)))
    classical
    let wt' : Fin n → Bool :=
      if h1 : ∃ t, isPar1 t then
        let t := h1.choose
        fun v => if v.val < blockLevel L t.val then st.w t v else false
      else if h2 : ∃ t, isPar2 t then
        let t := h2.choose
        fun v => if v.val < blockLevel L t.val then st.w t v
                 else if v.val = blockLevel L t.val then true else false
      else fun _ => false
    -- Step B: Choose two distinct fresh pointers `a₁, a₂ : Fin L` avoiding `st.S` and active ones.
    have hfresh : ∃ a₁ a₂ : Fin L, a₁ ≠ a₂ ∧
        (∀ hd : blockLevel L t'.val < n,
          (⟨childBlock L (blockLevel L t'.val) a₁.val, childBlock_lt_numBlocks hd a₁.isLt⟩ : Fin K)
            ∉ st.S ∧
          (⟨childBlock L (blockLevel L t'.val) a₂.val, childBlock_lt_numBlocks hd a₂.isLt⟩ : Fin K)
            ∉ st.S) ∧
        (∀ t ∈ st.S, a₁ ≠ st.p1 t ∧ a₁ ≠ st.p2 t ∧ a₂ ≠ st.p1 t ∧ a₂ ≠ st.p2 t) := by
      -- Forbidden slots in `Fin L`: at most `3 * |st.S| ≤ 3 * b`, while `L = 3 * b + 2`!
      let forb1 : Finset (Fin L) := st.S.image st.p1
      let forb2 : Finset (Fin L) := st.S.image st.p2
      let forb3 : Finset (Fin L) :=
        Finset.univ.filter fun a =>
          ∃ hd : blockLevel L t'.val < n,
            (⟨childBlock L (blockLevel L t'.val) a.val,
              childBlock_lt_numBlocks hd a.isLt⟩ : Fin K) ∈ st.S
      have hforb3_le : forb3.card ≤ st.S.card := by
        by_cases hd : blockLevel L t'.val < n
        · let f : Fin L → Fin K := fun a =>
            ⟨childBlock L (blockLevel L t'.val) a.val, childBlock_lt_numBlocks hd a.isLt⟩
          have hf_inj : Function.Injective f := fun a₁ a₂ h =>
            Fin.ext (childBlock_inj (congrArg Fin.val h))
          have hsub : forb3.image f ⊆ st.S := by
            intro x hx
            obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
            obtain ⟨_, hmem⟩ := (Finset.mem_filter.1 ha).2
            exact hmem
          calc forb3.card = (forb3.image f).card := (Finset.card_image_of_injective _ hf_inj).symm
            _ ≤ st.S.card := Finset.card_le_card hsub
        · have hempty : forb3 = ∅ := Finset.eq_empty_iff_forall_notMem.2 fun a ha =>
            hd (Finset.mem_filter.1 ha).2.1
          simp [hempty]
      let forb := forb1 ∪ forb2 ∪ forb3
      have hforb_le : forb.card ≤ 3 * b := by
        have h1 : forb1.card ≤ st.S.card := Finset.card_image_le
        have h2 : forb2.card ≤ st.S.card := Finset.card_image_le
        have hu1 := Finset.card_union_le forb1 forb2
        have hu2 : forb.card ≤ (forb1 ∪ forb2).card + forb3.card :=
          Finset.card_union_le (forb1 ∪ forb2) forb3
        omega
      let avail := (Finset.univ : Finset (Fin L)) \ forb
      have havail : 2 ≤ avail.card := by
        have hsub : forb ⊆ Finset.univ := Finset.subset_univ _
        have hL_eq : L = 3 * b + 2 := rfl
        rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨a₁, ha₁, a₂, ha₂, hne⟩ := Finset.one_lt_card.1 (by omega : 1 < avail.card)
      have ha₁' : a₁ ∉ forb := (Finset.mem_sdiff.1 ha₁).2
      have ha₂' : a₂ ∉ forb := (Finset.mem_sdiff.1 ha₂).2
      refine ⟨a₁, a₂, hne, ?_, ?_⟩
      · intro hd
        constructor
        · intro hmem
          exact ha₁' (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hd, hmem⟩))
        · intro hmem
          exact ha₂' (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hd, hmem⟩))
      · intro t ht
        refine ⟨fun heq => ha₁' (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_image.2 ⟨t, ht, heq.symm⟩))),
          fun heq => ha₁' (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image.2 ⟨t, ht, heq.symm⟩))),
          fun heq => ha₂' (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_image.2 ⟨t, ht, heq.symm⟩))),
          fun heq => ha₂' (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image.2 ⟨t, ht, heq.symm⟩)))⟩
    obtain ⟨a₁, a₂, ha₁₂, ha_notS, ha_neP⟩ := hfresh
    -- Step C: Choose a falsified clause index `qt' : Fin φ.length` for `wt'` (since `φ` is UNSAT)
    have hqt' : ∃ q : Fin φ.length,
        (φ[q.val]'q.isLt).eval (fun v => if hv : v < n then wt' ⟨v, hv⟩ else false) = false := by
      by_contra hall
      push Not at hall
      apply hunsat
      refine ⟨fun v => if hv : v < n then wt' ⟨v, hv⟩ else false, (CNF.eval_eq_true_iff _ _).2 ?_⟩
      intro c hc
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hc
      have hne := hall ⟨idx, hidx⟩
      cases hev : (φ[idx]'hidx).eval _ <;> simp_all
    obtain ⟨qt', hqt'_false⟩ := hqt'
    -- Assemble extended state `st'`
    let st' : AMState φ n b :=
      { S := insert t' st.S
        w := Function.update st.w t' wt'
        p1 := Function.update st.p1 t' a₁
        p2 := Function.update st.p2 t' a₂
        q := Function.update st.q t' qt'
        p_ne := fun t ht hd => by
          rcases Finset.mem_insert.1 ht with rfl | htS
          · simpa using ha₁₂
          · have hne : t ≠ t' := fun h => ht'S (h ▸ htS)
            simpa [hne] using st.p_ne t htS hd
        p_inj := fun t₁ ht₁ t₂ ht₂ h12 hlev hd => by
          rcases Finset.mem_insert.1 ht₁ with ht₁eq | ht₁S <;>
            rcases Finset.mem_insert.1 ht₂ with ht₂eq | ht₂S
          · exact (h12 (ht₁eq.trans ht₂eq.symm)).elim
          · subst ht₁eq
            have hne2 : t₂ ≠ t₁ := fun h => ht'S (h ▸ ht₂S)
            simpa [hne2] using ha_neP t₂ ht₂S
          · subst ht₂eq
            have hne1 : t₁ ≠ t₂ := fun h => ht'S (h ▸ ht₁S)
            obtain ⟨h1, h2, h3, h4⟩ := ha_neP t₁ ht₁S
            simpa [hne1] using ⟨h1.symm, h3.symm, h2.symm, h4.symm⟩
          · have hne1 : t₁ ≠ t' := fun h => ht'S (h ▸ ht₁S)
            have hne2 : t₂ ≠ t' := fun h => ht'S (h ▸ ht₂S)
            simpa [hne1, hne2] using st.p_inj t₁ ht₁S t₂ ht₂S h12 hlev hd
        cons1 := fun t ht hd hch => by
          rcases Finset.mem_insert.1 ht with rfl | htS
          · simp only [Function.update_self] at hch
            rcases Finset.mem_insert.1 hch with hself | hchS
            · have hlev := blockLevel_childBlock (d := blockLevel (amWidthL b) t.val) a₁.isLt
              have hval := congrArg Fin.val hself
              dsimp only at hval
              rw [hval] at hlev
              exact (Nat.succ_ne_self _ hlev.symm).elim
            · exact ((ha_notS hd).1 hchS).elim
          · have hne : t ≠ t' := fun h => ht'S (h ▸ htS)
            simp only [Function.update_of_ne hne] at hch ⊢
            rcases Finset.mem_insert.1 hch with hch_eq | hchS
            · -- `ch = t'`, so `t` is the unique `isPar1` parent of `t'`!
              have hpar : isPar1 t := ⟨htS, hd, congrArg Fin.val hch_eq⟩
              have hex1 : ∃ u, isPar1 u := ⟨t, hpar⟩
              have hch_t : hex1.choose = t := huniq11 _ t hex1.choose_spec hpar
              rw [hch_eq, Function.update_self]
              simp only [wt', hex1, ↓reduceDIte, hch_t, L]
              exact ⟨fun v hv => by simp [hv], by simp⟩
            · have hch_ne : (⟨childBlock (amWidthL b) (blockLevel (amWidthL b) t.val)
                  (st.p1 t).val, childBlock_lt_numBlocks hd (st.p1 t).isLt⟩ : Fin K) ≠ t' :=
                fun h => ht'S (h ▸ hchS)
              simp only [Function.update_of_ne hch_ne]
              exact st.cons1 t htS hd hchS
        cons2 := fun t ht hd hch => by
          rcases Finset.mem_insert.1 ht with rfl | htS
          · simp only [Function.update_self] at hch
            rcases Finset.mem_insert.1 hch with hself | hchS
            · have hlev := blockLevel_childBlock (d := blockLevel (amWidthL b) t.val) a₂.isLt
              have hval := congrArg Fin.val hself
              dsimp only at hval
              rw [hval] at hlev
              exact (Nat.succ_ne_self _ hlev.symm).elim
            · exact ((ha_notS hd).2 hchS).elim
          · have hne : t ≠ t' := fun h => ht'S (h ▸ htS)
            simp only [Function.update_of_ne hne] at hch ⊢
            rcases Finset.mem_insert.1 hch with hch_eq | hchS
            · have hpar : isPar2 t := ⟨htS, hd, congrArg Fin.val hch_eq⟩
              have hno1 : ¬ ∃ u, isPar1 u := fun ⟨u, hu⟩ => huniq12 u t hu hpar
              have hex2 : ∃ u, isPar2 u := ⟨t, hpar⟩
              have hch_t : hex2.choose = t := huniq22 _ t hex2.choose_spec hpar
              rw [hch_eq, Function.update_self]
              simp only [wt', hno1, hex2, ↓reduceDIte, hch_t, L]
              exact ⟨fun v hv => by simp [hv], by simp⟩
            · have hch_ne : (⟨childBlock (amWidthL b) (blockLevel (amWidthL b) t.val)
                  (st.p2 t).val, childBlock_lt_numBlocks hd (st.p2 t).isLt⟩ : Fin K) ≠ t' :=
                fun h => ht'S (h ▸ hchS)
              simp only [Function.update_of_ne hch_ne]
              exact st.cons2 t htS hd hchS
        leaf_falsified := fun t ht hlev => by
          rcases Finset.mem_insert.1 ht with rfl | htS
          · simpa using hqt'_false
          · have hne : t ≠ t' := fun h => ht'S (h ▸ htS)
            simpa [hne] using st.leaf_falsified t htS hlev }
    refine ⟨st'.toBlockAssign, ⟨st', rfl⟩, ?_, by simp [AMState.toBlockAssign, st']⟩
    intro s hs
    have hsS : s ∈ st.S := by
      simp only [AMState.toBlockAssign] at hs
      by_contra hns; simp [hns] at hs
    have hne : s ≠ t' := fun h => ht'S (h ▸ hsS)
    simp only [AMState.toBlockAssign, st', Finset.mem_insert, hsS, or_true, ↓reduceIte]
    congr 1
    funext v
    simp only [AMState.blockFn, Function.update_of_ne hne]
  · -- Axiom satisfaction: every clause `c ∈ amFormula φ n b` covered by `st` evaluates to `true`
    rintro c hc ρ ⟨st, rfl⟩ hcov
    have hstruct := amFormula_structural (b := b) hn hvars
    have hmem_toAssign : ∀ {v : ℕ} {t : Fin K}, v / ℓ = t.val → t ∈ st.S →
        st.toBlockAssign.toAssign partFin v = st.blockFn t v := by
      intro v t hdiv htS
      have hpf : partFin v = t := Fin.ext (by simp [partFin, hdiv, t.isLt])
      simp [BlockAssign.toAssign_apply, hpf, AMState.toBlockAssign, htS]
    have hcov_mem : ∀ {l : Literal ℕ} (_ : l ∈ c) {t : Fin K}, l.1 / ℓ = t.val → t ∈ st.S := by
      intro l hl t hdiv
      have hpf : partFin l.1 = t := Fin.ext (by simp [partFin, hdiv, t.isLt])
      have hsome := hcov l hl
      rw [hpf] at hsome
      simp only [AMState.toBlockAssign] at hsome
      by_contra hnt; simp [hnt] at hsome
    have clause_eval_append : ∀ (α : ℕ → Bool) (c₁ c₂ : Clause ℕ),
        (c₁ ++ c₂).eval α = (c₁.eval α || c₂.eval α) := by
      intro α c₁ c₂
      induction c₁ with
      | nil => simp [Clause.eval]
      | cons l ls _ => simp [Clause.eval, Bool.or_assoc]
    simp only [amFormula_eq, List.mem_append] at hc
    rcases hc with (hc | hc) | hc
    · -- Root unit clauses `[(varD 0 v pol, false)]`
      simp only [amRootClauses_eq, List.mem_flatMap, List.mem_range, List.mem_cons,
        List.not_mem_nil, or_false] at hc
      obtain ⟨v, hv, rfl | rfl⟩ := hc
      · have h0S : (⟨0, hKpos⟩ : Fin K) ∈ st.S :=
          hcov_mem List.mem_cons_self (varD_div_blockSize hv false)
        simp only [Clause.eval_cons, Clause.eval_nil, Literal.eval, Bool.or_false]
        rw [hmem_toAssign (varD_div_blockSize hv false) h0S, blockFn_varD st ⟨0, hKpos⟩ hv false]
        simp [blockLevel_zero]
      · have h0S : (⟨0, hKpos⟩ : Fin K) ∈ st.S :=
          hcov_mem List.mem_cons_self (varD_div_blockSize hv true)
        simp only [Clause.eval_cons, Clause.eval_nil, Literal.eval, Bool.or_false]
        rw [hmem_toAssign (varD_div_blockSize hv true) h0S, blockFn_varD st ⟨0, hKpos⟩ hv true]
        simp [blockLevel_zero]
    · -- Leaf clauses at level `n`
      simp only [amLeafClauses_eq, List.mem_flatMap, List.mem_range, List.mem_append,
        List.mem_map, List.mem_filter] at hc
      obtain ⟨a, ha, hleaf⟩ := hc
      let t : Fin K := ⟨childBlock L (n - 1) a, childBlock_lt_numBlocks (by omega) ha⟩
      have htlvl : blockLevel L t.val = n := by
        change blockLevel L (childBlock L (n - 1) a) = n
        rw [blockLevel_childBlock ha]; omega
      have hkq_pos : 0 < amBitsQ φ.length := by rw [amBitsQ_eq]; omega
      have hq_lt : (st.q t).val < 2 ^ amBitsQ φ.length := by
        have h1 : φ.length ≤ 2 ^ Nat.clog 2 φ.length := Nat.le_pow_clog (by omega) _
        have h2 : 2 ^ Nat.clog 2 φ.length ≤ 2 ^ amBitsQ φ.length :=
          Nat.pow_le_pow_right (by omega) (le_max_left _ _)
        exact lt_of_lt_of_le (st.q t).isLt (h1.trans h2)
      rcases hleaf with ⟨q, hq, rfl⟩ | ⟨⟨cl, q⟩, hclq, lit, hlit, rfl⟩
      · have hqlt : q < 2 ^ amBitsQ φ.length := hq.1
        have hqm : φ.length ≤ q := of_decide_eq_true hq.2
        have htS : t ∈ st.S :=
          hcov_mem (mem_bitsNe_iff.2 ⟨0, hkq_pos, rfl⟩)
            (by simpa [varQ_eq, Nat.add_assoc] using
              varQ_div_blockSize (n := n) (m := φ.length) (b := b) (t := t.val) hkq_pos)
        exact eval_bitsNe_of_bits_eq hq_lt hqlt (by have := (st.q t).isLt; omega) fun j hj => by
          have hdiv : (varQ n φ.length b t.val 0 + j) / ℓ = t.val := by
            simpa [varQ_eq, Nat.add_assoc] using
              varQ_div_blockSize (n := n) (m := φ.length) (b := b) (t := t.val) hj
          rw [hmem_toAssign hdiv htS]
          simpa [varQ_eq, Nat.add_assoc] using blockFn_varQ st t hj
      · have hzip := List.mem_zipIdx hclq
        have hqlt_m : q < φ.length := by omega
        have hcl_eq : φ[q]'hqlt_m = cl := by
          have h2 : q < φ.length ∧ cl = φ[q]'hqlt_m := by simpa using hzip.2
          exact h2.2.symm
        have hcl_mem : cl ∈ φ := hcl_eq ▸ List.getElem_mem hqlt_m
        have hlitv : lit.1 < n := hvars cl hcl_mem lit hlit
        have htS : t ∈ st.S :=
          hcov_mem (List.mem_append_right _ List.mem_cons_self) (varD_div_blockSize hlitv lit.2)
        rw [clause_eval_append]
        by_cases hqeq : (st.q t).val = q
        · rw [Bool.or_eq_true]; right
          simp only [Clause.eval_cons, Clause.eval_nil, Literal.eval, Bool.or_false]
          rw [hmem_toAssign (varD_div_blockSize hlitv lit.2) htS,
            blockFn_varD st t hlitv lit.2, htlvl]
          have hfals := st.leaf_falsified t htS htlvl
          simp only [hqeq, hcl_eq] at hfals
          have hlit_false : ((if hv : lit.1 < n then st.w t ⟨lit.1, hv⟩ else false) == lit.2) =
              false := by
            rw [Bool.eq_false_iff]
            intro htrue
            have hctrue : cl.eval (fun v => if hv : v < n then st.w t ⟨v, hv⟩ else false) = true :=
              (Clause.eval_eq_true_iff _ _).2 ⟨lit, hlit, beq_iff_eq.1 htrue⟩
            rw [hctrue] at hfals; exact Bool.noConfusion hfals
          simp only [hlitv, ↓reduceDIte] at hlit_false
          have hweq : st.w t ⟨lit.1, hlitv⟩ = !lit.2 := by
            cases hw : st.w t ⟨lit.1, hlitv⟩ <;> cases hp : lit.2 <;>
              simp [hw, hp] at hlit_false ⊢
          simp [hlitv, hweq]
        · rw [Bool.or_eq_true]; left
          have hqlt_pow : q < 2 ^ amBitsQ φ.length := by
            have h1 : φ.length ≤ 2 ^ Nat.clog 2 φ.length := Nat.le_pow_clog (by omega) _
            have h2 : 2 ^ Nat.clog 2 φ.length ≤ 2 ^ amBitsQ φ.length :=
              Nat.pow_le_pow_right (by omega) (le_max_left _ _)
            omega
          exact eval_bitsNe_of_bits_eq hq_lt hqlt_pow hqeq fun j hj => by
            have hdiv : (varQ n φ.length b t.val 0 + j) / ℓ = t.val := by
              simpa [varQ_eq, Nat.add_assoc] using
                varQ_div_blockSize (n := n) (m := φ.length) (b := b) (t := t.val) hj
            rw [hmem_toAssign hdiv htS]
            simpa [varQ_eq, Nat.add_assoc] using blockFn_varQ st t hj
    · -- Internal clauses at level `d < n`
      simp only [amInternalClauses_eq, List.mem_flatMap, List.mem_range, List.mem_append] at hc
      obtain ⟨d, hd, tval, htval, hint⟩ := hc
      have htK : tval < K := by
        cases d with
        | zero =>
          simp only [levelBlocks_zero, List.mem_singleton] at htval; subst htval; exact hKpos
        | succ d' =>
          simp only [levelBlocks_succ, List.mem_map, List.mem_range] at htval
          obtain ⟨a, ha, rfl⟩ := htval; exact childBlock_lt_numBlocks (by omega) ha
      let t : Fin K := ⟨tval, htK⟩
      have htlvl : blockLevel (amWidthL b) t.val = d := blockLevel_of_mem_levelBlocks htval
      have hkL_pos : 0 < amBitsL b := by
        have hne : amBitsL b ≠ 0 := by
          intro h0
          have h1 := Nat.le_pow_clog (by omega : 1 < 2) (amWidthL b)
          rw [amBitsL_eq] at h0; rw [h0, pow_zero] at h1
          rw [amWidthL_eq] at h1; omega
        omega
      have hp1_lt : (st.p1 t).val < 2 ^ amBitsL b :=
        lt_of_lt_of_le (st.p1 t).isLt (Nat.le_pow_clog (by omega) _)
      have hp2_lt : (st.p2 t).val < 2 ^ amBitsL b :=
        lt_of_lt_of_le (st.p2 t).isLt (Nat.le_pow_clog (by omega) _)
      rcases hint with ((hoob1 | hoob2) | hstep1) | hstep2
      · simp only [List.mem_map, List.mem_filter, List.mem_range] at hoob1
        obtain ⟨a, ⟨ha_pow, haL⟩, rfl⟩ := hoob1
        have htS : t ∈ st.S :=
          hcov_mem (mem_bitsNe_iff.2 ⟨0, hkL_pos, rfl⟩)
            (by simpa [varP1_eq, Nat.add_assoc] using
              varP1_div_blockSize (n := n) (m := φ.length) (t := t.val) hkL_pos)
        exact eval_bitsNe_of_bits_eq hp1_lt ha_pow
          (by have := (st.p1 t).isLt; have := of_decide_eq_true haL; omega) fun j hj => by
          have hdiv : (varP1 n φ.length b t.val 0 + j) / ℓ = t.val := by
            simpa [varP1_eq, Nat.add_assoc] using
              varP1_div_blockSize (n := n) (m := φ.length) (t := t.val) hj
          rw [hmem_toAssign hdiv htS]
          simpa [varP1_eq, Nat.add_assoc] using blockFn_varP1 st t hj
      · simp only [List.mem_map, List.mem_filter, List.mem_range] at hoob2
        obtain ⟨a, ⟨ha_pow, haL⟩, rfl⟩ := hoob2
        have htS : t ∈ st.S :=
          hcov_mem (mem_bitsNe_iff.2 ⟨0, hkL_pos, rfl⟩)
            (by simpa [varP2_eq, Nat.add_assoc] using
              varP2_div_blockSize (n := n) (m := φ.length) (t := t.val) hkL_pos)
        exact eval_bitsNe_of_bits_eq hp2_lt ha_pow
          (by have := (st.p2 t).isLt; have := of_decide_eq_true haL; omega) fun j hj => by
          have hdiv : (varP2 n φ.length b t.val 0 + j) / ℓ = t.val := by
            simpa [varP2_eq, Nat.add_assoc] using
              varP2_div_blockSize (n := n) (m := φ.length) (t := t.val) hj
          rw [hmem_toAssign hdiv htS]
          simpa [varP2_eq, Nat.add_assoc] using blockFn_varP2 st t hj
      · obtain ⟨a, ha, v, hv, pol, _, hcl⟩ := hstep1
        split_ifs at hcl with hcond
        · exact (List.not_mem_nil hcl).elim
        · simp only [List.mem_singleton] at hcl; subst hcl
          let ch : Fin K := ⟨childBlock L d a, childBlock_lt_numBlocks hd ha⟩
          have htS : t ∈ st.S :=
            hcov_mem (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))
              (varD_div_blockSize hv pol)
          have hchS : ch ∈ st.S :=
            hcov_mem (List.mem_append_right _ List.mem_cons_self) (varD_div_blockSize hv pol)
          rw [clause_eval_append]
          by_cases haeq : (st.p1 t).val = a
          · rw [Bool.or_eq_true]; right
            simp only [Clause.eval_cons, Clause.eval_nil, Literal.eval, Bool.or_false]
            rw [hmem_toAssign (varD_div_blockSize hv pol) hchS,
                hmem_toAssign (varD_div_blockSize hv pol) htS,
                blockFn_varD st ch hv pol, blockFn_varD st t hv pol]
            have hchlvl : blockLevel L ch.val = d + 1 := blockLevel_childBlock ha
            rw [hchlvl, htlvl]
            have hcons := st.cons1 t htS (by omega)
            have hch_eq : (⟨childBlock (amWidthL b) (blockLevel (amWidthL b) t.val) (st.p1 t).val,
                childBlock_lt_numBlocks (by omega) (st.p1 t).isLt⟩ : Fin K) = ch :=
              Fin.ext (by simp [ch, htlvl, haeq, L])
            rw [hch_eq] at hcons
            obtain ⟨hprev, hnew⟩ := hcons hchS
            by_cases hchtrue : v < d + 1 ∧ st.w ch ⟨v, hv⟩ = !pol
            · rw [Bool.or_eq_true]; right
              have hvd : v < d := by
                rcases Nat.lt_succ_iff_lt_or_eq.1 hchtrue.1 with hlt | rfl
                · exact hlt
                · exfalso
                  have hwf : st.w ch ⟨v, hv⟩ = false := by
                    have hfin : (⟨v, hv⟩ : Fin n) = ⟨blockLevel (amWidthL b) t.val, by omega⟩ :=
                      Fin.ext (by simp [htlvl])
                    rw [hfin]; exact hnew
                  rw [hwf] at hchtrue
                  have hpt : pol = true := by cases pol <;> simp at hchtrue ⊢
                  exact hcond ⟨rfl, hpt⟩
              have hwt : st.w t ⟨v, hv⟩ = !pol := by
                rw [← hprev ⟨v, hv⟩ (by simpa [htlvl] using hvd)]; exact hchtrue.2
              simp [hvd, hwt]
            · rw [Bool.or_eq_true]; left
              simp [hchtrue]
          · rw [Bool.or_eq_true]; left
            have ha_pow : a < 2 ^ amBitsL b := lt_of_lt_of_le ha (Nat.le_pow_clog (by omega) _)
            exact eval_bitsNe_of_bits_eq hp1_lt ha_pow haeq fun j hj => by
              have hdiv : (varP1 n φ.length b t.val 0 + j) / ℓ = t.val := by
                simpa [varP1_eq, Nat.add_assoc] using
                  varP1_div_blockSize (n := n) (m := φ.length) (t := t.val) hj
              rw [hmem_toAssign hdiv htS]
              simpa [varP1_eq, Nat.add_assoc] using blockFn_varP1 st t hj
      · obtain ⟨a, ha, v, hv, pol, _, hcl⟩ := hstep2
        split_ifs at hcl with hcond
        · exact (List.not_mem_nil hcl).elim
        · simp only [List.mem_singleton] at hcl; subst hcl
          let ch : Fin K := ⟨childBlock L d a, childBlock_lt_numBlocks hd ha⟩
          have htS : t ∈ st.S :=
            hcov_mem (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))
              (varD_div_blockSize hv pol)
          have hchS : ch ∈ st.S :=
            hcov_mem (List.mem_append_right _ List.mem_cons_self) (varD_div_blockSize hv pol)
          rw [clause_eval_append]
          by_cases haeq : (st.p2 t).val = a
          · rw [Bool.or_eq_true]; right
            simp only [Clause.eval_cons, Clause.eval_nil, Literal.eval, Bool.or_false]
            rw [hmem_toAssign (varD_div_blockSize hv pol) hchS,
                hmem_toAssign (varD_div_blockSize hv pol) htS,
                blockFn_varD st ch hv pol, blockFn_varD st t hv pol]
            have hchlvl : blockLevel L ch.val = d + 1 := blockLevel_childBlock ha
            rw [hchlvl, htlvl]
            have hcons := st.cons2 t htS (by omega)
            have hch_eq : (⟨childBlock (amWidthL b) (blockLevel (amWidthL b) t.val) (st.p2 t).val,
                childBlock_lt_numBlocks (by omega) (st.p2 t).isLt⟩ : Fin K) = ch :=
              Fin.ext (by simp [ch, htlvl, haeq, L])
            rw [hch_eq] at hcons
            obtain ⟨hprev, hnew⟩ := hcons hchS
            by_cases hchtrue : v < d + 1 ∧ st.w ch ⟨v, hv⟩ = !pol
            · rw [Bool.or_eq_true]; right
              have hvd : v < d := by
                rcases Nat.lt_succ_iff_lt_or_eq.1 hchtrue.1 with hlt | rfl
                · exact hlt
                · exfalso
                  have hwt_true : st.w ch ⟨v, hv⟩ = true := by
                    have hfin : (⟨v, hv⟩ : Fin n) = ⟨blockLevel (amWidthL b) t.val, by omega⟩ :=
                      Fin.ext (by simp [htlvl])
                    rw [hfin]; exact hnew
                  rw [hwt_true] at hchtrue
                  have hpf : pol = false := by cases pol <;> simp at hchtrue ⊢
                  exact hcond ⟨rfl, hpf⟩
              have hwt : st.w t ⟨v, hv⟩ = !pol := by
                rw [← hprev ⟨v, hv⟩ (by simpa [htlvl] using hvd)]; exact hchtrue.2
              simp [hvd, hwt]
            · rw [Bool.or_eq_true]; left
              simp [hchtrue]
          · rw [Bool.or_eq_true]; left
            have ha_pow : a < 2 ^ amBitsL b := lt_of_lt_of_le ha (Nat.le_pow_clog (by omega) _)
            exact eval_bitsNe_of_bits_eq hp2_lt ha_pow haeq fun j hj => by
              have hdiv : (varP2 n φ.length b t.val 0 + j) / ℓ = t.val := by
                simpa [varP2_eq, Nat.add_assoc] using
                  varP2_div_blockSize (n := n) (m := φ.length) (t := t.val) hj
              rw [hmem_toAssign hdiv htS]
              simpa [varP2_eq, Nat.add_assoc] using blockFn_varP2 st t hj

/-! ### Part 6: Theorem 6 Wrapper (`encodeAM`) -/

/-- Normalize an arbitrary CNF `φ : CNF ℕ` to a nonempty compact CNF with variables `< n`. -/
@[expose] def normalizeCNF (φ : CNF ℕ) : CNF ℕ :=
  let φ₀ := φ.compact
  if φ₀ = [] then [[(0, true), (0, false)]] else φ₀

theorem normalizeCNF_eq (φ : CNF ℕ) :
    normalizeCNF φ = if φ.compact = [] then [[(0, true), (0, false)]] else φ.compact := rfl

/-- Parameter `n` for `encodeAM`: at least `2` and strictly above all variables in
`normalizeCNF φ`. -/
@[expose] def amN (φ : CNF ℕ) : ℕ := max φ.vars.length 2

theorem amN_eq (φ : CNF ℕ) : amN φ = max φ.vars.length 2 := rfl

/-- Target block-width gap `b = (amN φ) ^ (c - 1)` for exponent `c ≥ 2`. -/
@[expose] def amB (c : ℕ) (φ : CNF ℕ) : ℕ := (amN φ) ^ (c - 1)

/-- The Section 3 reduction `ℰ_c(φ)` mapping a CNF `φ` to a formula with uniform block partition. -/
@[expose] def encodeAM (c : ℕ) (φ : CNF ℕ) : CNF ℕ :=
  amFormula (normalizeCNF φ) (amN φ) (amB c φ)

theorem satisfiable_normalizeCNF_iff (φ : CNF ℕ) :
    (normalizeCNF φ).Satisfiable ↔ φ.Satisfiable := by
  unfold normalizeCNF
  dsimp only
  split_ifs with h
  · constructor
    · intro _
      rw [← CNF.satisfiable_compact, h]
      exact ⟨fun _ => false, rfl⟩
    · intro _
      exact ⟨fun _ => true, by simp [CNF.eval, Clause.eval]⟩
  · exact CNF.satisfiable_compact φ

theorem length_normalizeCNF_pos (φ : CNF ℕ) : 1 ≤ (normalizeCNF φ).length := by
  unfold normalizeCNF
  dsimp only
  split_ifs with h
  · simp
  · exact List.length_pos_of_ne_nil h

theorem vars_normalizeCNF_lt (φ : CNF ℕ) :
    ∀ c ∈ normalizeCNF φ, ∀ l ∈ c, l.1 < amN φ := by
  intro c hc l hl
  unfold normalizeCNF at hc
  dsimp only at hc
  split_ifs at hc with h
  · simp only [List.mem_singleton] at hc; subst hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl <;> unfold amN <;> omega
  · have hmem : l.1 ∈ φ.compact.vars :=
      List.mem_map.2 ⟨l, List.mem_flatten.2 ⟨c, hc, hl⟩, rfl⟩
    exact lt_of_lt_of_le (CNF.mem_vars_compact_lt φ hmem) (le_max_left _ _)

/-- **Theorem 6 (Section 3)**: For every constant `c ≥ 2` and every CNF `φ : CNF ℕ`, `encodeAM c φ`
has variables partitioned uniformly into `K = amNumBlocks (amN φ) (amB c φ)` blocks of size
`ℓ = amBlockSize (amN φ) (normalizeCNF φ).length (amB c φ)`, clause width at most
`max (amBitsL (amB c φ)) (amBitsQ (normalizeCNF φ).length) + 2`, and:
1. If `φ` is satisfiable, `encodeAM c φ` has a resolution refutation of block-width `≤ 2` and size
   polynomial in `(amN φ) ^ c` and `φ.length`.
2. If `φ` is unsatisfiable, `encodeAM c φ` has no resolution refutation of block-width
   `≤ (amN φ) ^ (c - 1)`. -/
theorem theorem6_blockWidth_hardness (c : ℕ) (φ : CNF ℕ) :
    let n := amN φ
    let m := (normalizeCNF φ).length
    let b := amB c φ
    let L := amWidthL b
    let K := amNumBlocks n b
    let ℓ := amBlockSize n m b
    let part := fun v => v / ℓ
    (∀ cl ∈ encodeAM c φ, cl.length ≤ max (amBitsL b) (amBitsQ m) + 2) ∧
    (∀ cl ∈ encodeAM c φ, clauseBlockWidth part cl ≤ 2) ∧
    (∀ cl ∈ encodeAM c φ, ∀ l ∈ cl, l.1 < K * ℓ) ∧
    (φ.Satisfiable →
      RefutableInSizeAndBlockWidth part (encodeAM c φ)
        (4 * L * m + (n * L + 1) * (2 * L * (n + 2) + 4 * L) + 2 * n + 1) 2) ∧
    (¬ φ.Satisfiable →
      ¬ RefutableInBlockWidth part (encodeAM c φ) b) := by
  intro n m b L K ℓ part
  have hn : 1 ≤ n := by unfold n amN; omega
  have hm : 1 ≤ m := length_normalizeCNF_pos φ
  have hvars := vars_normalizeCNF_lt φ
  have hstruct := amFormula_structural (b := b) hn hvars
  refine ⟨hstruct.1, hstruct.2.1, hstruct.2.2, ?_, ?_⟩
  · intro hsat
    exact amFormula_refutable_of_satisfiable hn hm hvars ((satisfiable_normalizeCNF_iff φ).2 hsat)
  · intro hunsat
    exact amFormula_not_refutableInBlockWidth_of_unsat hn hm hvars
      (fun h => hunsat ((satisfiable_normalizeCNF_iff φ).1 h))

end AMFormula

end Papers.lipics_mfcs_2022_59

end
