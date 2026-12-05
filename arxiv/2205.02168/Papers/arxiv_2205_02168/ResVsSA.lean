module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mika Göös, Alexandros Hollender, Siddhartha
   Jain, Gilbert Maystre, William Pires, Robert Robere, Ran Tao, "Separations in Proof
   Complexity and TFNP", arXiv:2205.02168, https://arxiv.org/abs/2205.02168, DOI:
   https://doi.org/10.1145/3663758. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Logics.Propositional.Algebraic.CNF.Boolean
public import CslibFrontier.Logics.Propositional.CNF
public import CslibFrontier.Logics.Propositional.Resolution.Proof
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Monad
public import Papers.arxiv_2205_02168.ApproxNS
public import Papers.arxiv_2205_02168.Defs
public import Papers.arxiv_2205_02168.GridCNFs
public import Papers.arxiv_2205_02168.ProofSystems
public import Papers.arxiv_2205_02168.SAPreprocess
public import Papers.arxiv_2205_02168.SoDReduction
public import Papers.arxiv_2205_02168.SoLReduction
public import Papers.arxiv_2205_02168.SparseSoD
public import Papers.arxiv_2205_02168.SparseSoDPullback

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Resolution vs. Sherali–Adams (Section 5, Lemma 3 and Theorem 1)

This module completes the exponential Sherali–Adams coefficient lower bound on `SoD_{n^2}` and
its constant-width sparsification `sparseSoDCNF (n^2)`:
- Subgrid embedding `embedSubgrid` and polynomial substitution `subgridSubst` pulling a
  preprocessed real SA refutation of `sodCNF (n * n)` onto any `n × n` subgrid.
- Clean-up averaging step (`claim_cleanup`, Claim 3 of `main.tex:912-934`).
- `n`-stage subgrid induction (`lemma_sa_lb_eval`: `∃ x, (7 / 5) ^ n ≤ 1 + π.junta.eval x`).
- **Lemma 3 (`lem:sa-lb`, `main.tex:857-859`)**: `lemma_sa_lb`.
- **Theorem 1 (`thm:res-sa`, `main.tex:289-292`)**: `theorem_res_vs_sa`.
-/

namespace Papers.arxiv_2205_02168

open Cslib Cslib.Logic.PL Cslib.BitString

public section

/-! ## Subgrid stage invariant and embedding -/

/-- Stage invariant for the partially constructed `SoD_{n^2}` assignment `x` at the beginning of
stage `s : Fin n`, with all active boundary sinks on row `s * n - 1` pointing to the top-left
corner `(s * n, j * n)` of subgrid `(s, j)`. -/
private structure StageInput (n : ℕ) [NeZero n] (s j : Fin n) (x : SoDVar (n * n) → Bool) : Prop
    where
  allBitValid : ∀ u : Fin (n * n) × Fin (n * n),
    decodeNat (fun t : Fin (ptrBits (n * n)) => x (u, t)) ≤ n * n
  rowsGeNull : ∀ u : Fin (n * n) × Fin (n * n),
    s.val * n ≤ u.1.val → ∀ t : Fin (ptrBits (n * n)), x (u, t) = false
  initCol : s.val = 0 → j.val = 0
  srcActive : 0 < s.val →
    sodSucc x (⟨0, Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne n))
      (Nat.pos_of_ne_zero (NeZero.ne n))⟩,
      ⟨0, Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne n))
      (Nat.pos_of_ne_zero (NeZero.ne n))⟩) ≠ none
  noInternalSink : ∀ (u : Fin (n * n) × Fin (n * n)) (h : u.1.val + 1 < n * n) (k : Fin (n * n)),
    sodSucc x u = some k → u.1.val + 1 < s.val * n → sodSucc x (⟨u.1.val + 1, h⟩, k) ≠ none
  boundaryPointsToCorner : ∀ (u : Fin (n * n) × Fin (n * n)) (k : Fin (n * n)),
    u.1.val + 1 = s.val * n → sodSucc x u = some k → k.val = j.val * n

/-- Overwrite subgrid `(s, j)` of `x : SoDVar (n * n) → Bool` with the successor pointers of
`y : GridVar n → Bool` (shifted to column block `j * n + k`). -/
private def embedSubgrid (n : ℕ) [NeZero n] (s j : Fin n)
    (x : SoDVar (n * n) → Bool) (y : GridVar n → Bool) : SoDVar (n * n) → Bool :=
  fun v =>
    let u := v.1
    let t := v.2
    if u.1.val / n = s.val ∧ u.2.val / n = j.val then
      let hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
      let r : Fin n := ⟨u.1.val % n, Nat.mod_lt _ hn⟩
      let c : Fin n := ⟨u.2.val % n, Nat.mod_lt _ hn⟩
      match gridSucc y (r, c) with
      | none => false
      | some k => bitOfNat (ptrBits (n * n)) (j.val * n + k.val + 1) t
    else x v

/-- Redirect all active nodes on the last row of subgrid `(s, j)` to point to the top-left corner
`((s + 1) * n, j' * n)` of subgrid `(s + 1, j')`. -/
private def redirectSinks (n : ℕ) (s j : Fin n)
    (x' : SoDVar (n * n) → Bool) (j' : Fin n) : SoDVar (n * n) → Bool :=
  fun v =>
    let u := v.1
    let t := v.2
    if u.1.val = s.val * n + (n - 1) ∧ u.2.val / n = j.val ∧ sodSucc x' u ≠ none then
      bitOfNat (ptrBits (n * n)) (j'.val * n + 1) t
    else x' v

private theorem decodeOpt_eq_of_decodeNat_eq {N k : ℕ} {b : Fin k → Bool} {m : ℕ}
    (h : decodeNat b = m) :
    decodeOpt N b = if hm : 0 < m ∧ m ≤ N then some ⟨m - 1, by omega⟩ else none := by
  simp only [decodeOpt_eq_dite]
  by_cases hm : 0 < m ∧ m ≤ N
  · have hb : 0 < decodeNat b ∧ decodeNat b ≤ N := by rw [h]; exact hm
    rw [dite_eq_left hb, dite_eq_left hm]; congr 1; exact Fin.ext (by simp [h])
  · have hb : ¬ (0 < decodeNat b ∧ decodeNat b ≤ N) := by rw [h]; exact hm
    rw [dite_eq_right hb, dite_eq_right hm]

private theorem clause_eval_append {V : Type*} (c₁ c₂ : Clause V) (x : V → Bool) :
    (c₁ ++ c₂).eval x = (c₁.eval x || c₂.eval x) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Clause.eval_eq_true_iff, Bool.or_eq_true, List.mem_append]
  constructor
  · rintro ⟨l, hl | hl, hxl⟩
    · exact Or.inl ⟨l, hl, hxl⟩
    · exact Or.inr ⟨l, hl, hxl⟩
  · rintro (⟨l, hl, hxl⟩ | ⟨l, hl, hxl⟩)
    · exact ⟨l, Or.inl hl, hxl⟩
    · exact ⟨l, Or.inr hl, hxl⟩

private theorem ite_real_congr_iff {P Q : Prop} {instP : Decidable P} {instQ : Decidable Q}
    (h : P ↔ Q) (a b : ℝ) :
    @ite ℝ P instP a b = @ite ℝ Q instQ a b := by
  cases instP with
  | isTrue hp =>
    cases instQ with
    | isTrue _ => rfl
    | isFalse hnq => exact (hnq (h.mp hp)).elim
  | isFalse hnp =>
    cases instQ with
    | isTrue hq => exact (hnp (h.mpr hq)).elim
    | isFalse _ => rfl

private theorem block_end_le {n a : ℕ} (ha : a + 1 ≤ n) : a * n + n ≤ n * n := by
  calc a * n + n = (a + 1) * n := by ring
    _ ≤ n * n := Nat.mul_le_mul_right n ha

private theorem decodeNat_all_false (k : ℕ) : decodeNat (fun _ : Fin k => false) = 0 := by
  have h : (fun _ : Fin k => false) = bitOfNat k 0 := by
    funext t; simp [bitOfNat_apply]
  rw [h, decodeNat_bitOfNat (Nat.pos_of_ne_zero (by positivity))]

private theorem sodSucc_of_all_false {N : ℕ} {x : SoDVar N → Bool} {u : Fin N × Fin N}
    (hf : ∀ t : Fin (ptrBits N), x (u, t) = false) : sodSucc x u = none := by
  simp only [sodSucc_eq_decodeOpt]
  have h : decodeNat (fun t => x (u, t)) = 0 := by
    have hf' : (fun t => x (u, t)) = fun _ => false := funext hf
    rw [hf', decodeNat_all_false]
  rw [decodeOpt_eq_of_decodeNat_eq h]
  simp

private theorem decodeNat_embedSubgrid_of_mem {n : ℕ} [NeZero n] (s j : Fin n)
    (x : SoDVar (n * n) → Bool) (y : GridVar n → Bool) (u : Fin (n * n) × Fin (n * n))
    (hu : u.1.val / n = s.val ∧ u.2.val / n = j.val) :
    let hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    let r : Fin n := ⟨u.1.val % n, Nat.mod_lt _ hn⟩
    let c : Fin n := ⟨u.2.val % n, Nat.mod_lt _ hn⟩
    decodeNat (fun t : Fin (ptrBits (n * n)) => embedSubgrid n s j x y (u, t)) =
      match gridSucc y (r, c) with
      | none => 0
      | some k => j.val * n + k.val + 1 := by
  intro hn r c
  have hfn : (fun t : Fin (ptrBits (n * n)) => embedSubgrid n s j x y (u, t)) =
      match gridSucc y (r, c) with
      | none => fun _ => false
      | some k => bitOfNat (ptrBits (n * n)) (j.val * n + k.val + 1) := by
    funext t
    simp only [embedSubgrid, hu, and_self, ↓reduceIte]
    cases gridSucc y (r, c) <;> rfl
  rw [hfn]
  cases hgs : gridSucc y (r, c) with
  | none => exact decodeNat_all_false _
  | some k =>
    have hlt : j.val * n + k.val + 1 < 2 ^ ptrBits (n * n) := by
      have := block_end_le j.isLt; have := k.isLt; have := lt_two_pow_ptrBits (n * n); omega
    exact decodeNat_bitOfNat hlt

private theorem sodSucc_embedSubgrid_of_mem {n : ℕ} [NeZero n] (s j : Fin n)
    (x : SoDVar (n * n) → Bool) (y : GridVar n → Bool) (u : Fin (n * n) × Fin (n * n))
    (hu : u.1.val / n = s.val ∧ u.2.val / n = j.val) :
    let hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    let r : Fin n := ⟨u.1.val % n, Nat.mod_lt _ hn⟩
    let c : Fin n := ⟨u.2.val % n, Nat.mod_lt _ hn⟩
    sodSucc (embedSubgrid n s j x y) u =
      (gridSucc y (r, c)).map fun k =>
        ⟨j.val * n + k.val, by have := block_end_le j.isLt; have := k.isLt; omega⟩ := by
  intro hn r c
  simp only [sodSucc_eq_decodeOpt]
  rw [decodeOpt_eq_of_decodeNat_eq (decodeNat_embedSubgrid_of_mem s j x y u hu)]
  cases gridSucc y (r, c) with
  | none => simp
  | some k =>
    have hle : j.val * n + k.val + 1 ≤ n * n := by
      have := block_end_le j.isLt; have := k.isLt; omega
    have hcond : 0 < j.val * n + k.val + 1 ∧ j.val * n + k.val + 1 ≤ n * n :=
      ⟨Nat.succ_pos _, hle⟩
    rw [dite_eq_left hcond]
    simp only [Option.map_some, Option.some.injEq]
    ext
    simp

private theorem sodSucc_embedSubgrid_of_not_mem {n : ℕ} [NeZero n] (s j : Fin n)
    (x : SoDVar (n * n) → Bool) (y : GridVar n → Bool) (u : Fin (n * n) × Fin (n * n))
    (hu : ¬ (u.1.val / n = s.val ∧ u.2.val / n = j.val)) :
    sodSucc (embedSubgrid n s j x y) u = sodSucc x u := by
  simp only [sodSucc_eq_decodeOpt]
  congr 1; funext t
  simp [embedSubgrid, hu]

private theorem embedSubgrid_allBitValid {n : ℕ} [NeZero n] {s j : Fin n}
    {x : SoDVar (n * n) → Bool} (hx : StageInput n s j x) (y : GridVar n → Bool)
    (u : Fin (n * n) × Fin (n * n)) :
    decodeNat (fun t : Fin (ptrBits (n * n)) => embedSubgrid n s j x y (u, t)) ≤ n * n := by
  by_cases hu : u.1.val / n = s.val ∧ u.2.val / n = j.val
  · rw [decodeNat_embedSubgrid_of_mem s j x y u hu]
    rcases Option.eq_none_or_eq_some
        (gridSucc y (⟨u.1.val % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne n))⟩,
          ⟨u.2.val % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne n))⟩)) with hgs | ⟨k, hgs⟩
    · simp [hgs]
    · have hle : j.val * n + k.val + 1 ≤ n * n := by
        have := block_end_le j.isLt; have := k.isLt; omega
      simpa [hgs] using hle
  · have hfn : (fun t => embedSubgrid n s j x y (u, t)) = fun t => x (u, t) := by
      funext t; simp [embedSubgrid, hu]
    rw [hfn]
    exact hx.allBitValid u

private theorem eval_blockNeClause_eq_true_iff_decodeNat_ne {V : Type*} {k : ℕ}
    (vars : Fin k → V) (w : ℕ) (hw : w < 2 ^ k) (x : V → Bool) :
    (blockNeClause vars w).eval x = true ↔ decodeNat (fun t => x (vars t)) ≠ w := by
  rw [eval_blockNeClause_iff, ne_eq, ne_eq, decodeNat_eq_iff (fun t => x (vars t)) hw]

private theorem mem_sodNullVals_lt {N : ℕ} {w : ℕ} (hw : w ∈ sodNullVals N) :
    w < 2 ^ ptrBits N := by
  simp only [sodNullVals_eq_cons, List.mem_cons, List.mem_filter, List.mem_range] at hw
  rcases hw with rfl | ⟨hlt, _⟩
  · positivity
  · exact hlt

private theorem eval_blockNeClause_sodNullVals_ne_zero {N : ℕ} {x : SoDVar N → Bool}
    {u : Fin N × Fin N} (hval : decodeNat (fun t : Fin (ptrBits N) => x (u, t)) ≤ N)
    {w : ℕ} (hw : w ∈ sodNullVals N) (hw0 : w ≠ 0) :
    (blockNeClause (sodSuccVar u) w).eval x = true := by
  rw [eval_blockNeClause_eq_true_iff_decodeNat_ne (sodSuccVar u) w (mem_sodNullVals_lt hw) x]
  simp only [sodNullVals_eq_cons, List.mem_cons, List.mem_filter, List.mem_range,
    decide_eq_true_eq] at hw
  rcases hw with rfl | ⟨_, hgt⟩
  · exact (hw0 rfl).elim
  · change decodeNat (fun t : Fin (ptrBits N) => x (u, t)) ≠ w
    omega

private theorem soplActiveSinkClause_mem_soplCNF (n : ℕ) [NeZero n] (c k : Fin n) :
    soplActiveSinkClause n c k ∈ soplCNF n := by
  simp only [soplCNF_eq_append]
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
  exact Or.inl (Or.inl (Or.inl (Or.inl ⟨c, k, rfl⟩)))

/-- Canonical clause index of `soplActiveSinkClause n c k` inside `soplCNF n`. -/
private noncomputable def soplSinkIdx (n : ℕ) [NeZero n] (c k : Fin n) : Fin (soplCNF n).length :=
  Classical.choose (List.mem_iff_get.mp (soplActiveSinkClause_mem_soplCNF n c k))

private theorem get_soplSinkIdx (n : ℕ) [NeZero n] (c k : Fin n) :
    (soplCNF n).get (soplSinkIdx n c k) = soplActiveSinkClause n c k :=
  Classical.choose_spec (List.mem_iff_get.mp (soplActiveSinkClause_mem_soplCNF n c k))

/-- The exact clause of `sodCNF (n * n)` corresponding to `soplActiveSinkClause n c k` inside
subgrid `(s, j)`. -/
private def targetSoDClause (n : ℕ) [NeZero n] (s j c k : Fin n) : Clause (SoDVar (n * n)) :=
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  let row : Fin (n * n) := ⟨s.val * n + (n - 1), by have := block_end_le s.isLt; omega⟩
  let col : Fin (n * n) :=
    ⟨j.val * n + c.val, by have := block_end_le j.isLt; have := c.isLt; omega⟩
  let tgt : Fin (n * n) :=
    ⟨j.val * n + k.val, by have := block_end_le j.isLt; have := k.isLt; omega⟩
  if hs : s.val + 1 < n then
    have hnext_lt : row.val + 1 < n * n := by
      have h2 := block_end_le (show s.val + 1 + 1 ≤ n from hs)
      have h3 : (s.val + 1) * n = s.val * n + n := by ring
      dsimp only [row]; omega
    blockNeClause (sodSuccVar (row, col)) (tgt.val + 1) ++
    blockNeClause (sodSuccVar (⟨row.val + 1, hnext_lt⟩, tgt)) 0
  else
    blockNeClause (sodSuccVar (row, col)) (tgt.val + 1)

/-- Polynomial substitution realizing `embedSubgrid n s j x y` on `randSoPLInput n ρ xb`. -/
private noncomputable def subgridSubst (n : ℕ) [NeZero n] (s j : Fin n)
    (x : SoDVar (n * n) → Bool) : SoDVar (n * n) → MvPolynomial (GridVar n) ℝ :=
  fun v =>
    let u := v.1
    let t := v.2
    if u.1.val / n = s.val ∧ u.2.val / n = j.val then
      let hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
      let r : Fin n := ⟨u.1.val % n, Nat.mod_lt _ hn⟩
      let c : Fin n := ⟨u.2.val % n, Nat.mod_lt _ hn⟩
      ∑ k ∈ Finset.univ.filter (fun k : Fin n =>
          bitOfNat (ptrBits (n * n)) (j.val * n + k.val + 1) t = true),
        (blockNeClause (gridSuccVar (r, c)) (k.val + 1)).toBoolPoly ℝ
    else MvPolynomial.C (if x v then (1 : ℝ) else 0)

private theorem totalDegree_subgridSubst_le (n : ℕ) [NeZero n] (s j : Fin n)
    (x : SoDVar (n * n) → Bool) (v : SoDVar (n * n)) :
    (subgridSubst n s j x v).totalDegree ≤ ptrBits n := by
  unfold subgridSubst
  dsimp only
  by_cases hu : v.1.1.val / n = s.val ∧ v.1.2.val / n = j.val
  · rw [ite_eq_left hu]
    refine le_trans (totalDegree_sum_le _ _) ?_
    rw [Finset.sup_le_iff]
    intro k _
    exact le_trans (Clause.totalDegree_toBoolPoly_le (R := ℝ) _) (by simp [length_blockNeClause])
  · rw [ite_eq_right hu, MvPolynomial.totalDegree_C]
    exact Nat.zero_le _

private theorem eval_bind₁_subgridSubst (n : ℕ) [NeZero n] (s j : Fin n)
    (x : SoDVar (n * n) → Bool) (y : GridVar n → Bool) (p : MvPolynomial (SoDVar (n * n)) ℝ) :
    MvPolynomial.eval (bitPoint y) (MvPolynomial.bind₁ (subgridSubst n s j x) p) =
      MvPolynomial.eval (bitPoint (embedSubgrid n s j x y)) p := by
  have hvar : ∀ v : SoDVar (n * n),
      MvPolynomial.eval (bitPoint y) (subgridSubst n s j x v) =
        bitPoint (embedSubgrid n s j x y) v := by
    intro v
    unfold subgridSubst embedSubgrid bitPoint
    dsimp only
    by_cases hu : v.1.1.val / n = s.val ∧ v.1.2.val / n = j.val
    · rw [ite_eq_left hu, ite_eq_left hu, map_sum]
      set r : Fin n := ⟨v.1.1.val % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne n))⟩
      set c : Fin n := ⟨v.1.2.val % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne n))⟩
      have hterm : ∀ k : Fin n,
          MvPolynomial.eval (bitPoint y)
            ((blockNeClause (gridSuccVar (r, c)) (k.val + 1)).toBoolPoly ℝ) =
          if gridSucc y (r, c) = some k then 1 else 0 := by
        intro k
        rw [Clause.eval_toBoolPoly]
        have hiff := eval_blockNeClause_decodeOpt_eq_some (gridSuccVar (r, c)) k y
        by_cases hgs : gridSucc y (r, c) = some k
        · have hf : (blockNeClause (gridSuccVar (r, c)) (k.val + 1)).eval y = false := by
            rw [← Bool.not_eq_true, hiff]; exact not_not.mpr hgs
          simp [hf, hgs]
        · have ht : (blockNeClause (gridSuccVar (r, c)) (k.val + 1)).eval y = true :=
            hiff.mpr hgs
          simp [ht, hgs]
      simp_rw [hterm]
      cases hgs : gridSucc y (r, c) with
      | none => simp [bitVal]
      | some k₀ =>
        simp only [Option.some.injEq]
        rw [Finset.sum_ite_eq]
        by_cases hb : bitOfNat (ptrBits (n * n)) (j.val * n + k₀.val + 1) v.2 = true
        · have hmem : k₀ ∈ Finset.univ.filter (fun k : Fin n =>
              bitOfNat (ptrBits (n * n)) (j.val * n + k.val + 1) v.2 = true) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩
          simp [hmem, hb, bitVal]
        · have hnot : k₀ ∉ Finset.univ.filter (fun k : Fin n =>
              bitOfNat (ptrBits (n * n)) (j.val * n + k.val + 1) v.2 = true) := by
            simp [hb]
          simp only [Bool.not_eq_true] at hb
          simp [hnot, hb, bitVal]
    · rw [ite_eq_right hu, ite_eq_right hu]
      cases hx : x v <;> simp [bitVal]
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q ihp ihq => simp [ihp, ihq]
  | mul_X p v ih => simp [ih, hvar v]

/-- On `embedSubgrid n s j x (randSoPLInput n ρ xb)`, every clause of `sodCNF (n * n)` either
equals `targetSoDClause n s j c k` (which matches `soplActiveSinkClause n c k`) or evaluates to
`true`. -/
private theorem eval_sodCNF_embedSubgrid_rand {n : ℕ} [NeZero n] {s j : Fin n}
    {x : SoDVar (n * n) → Bool} (hx : StageInput n s j x)
    (ρ : RowPerms n) (xb : BitString (n - 1)) :
    let y := randSoPLInput n ρ xb
    let x' := embedSubgrid n s j x y
    (∀ c k : Fin n, (targetSoDClause n s j c k).eval x' = (soplActiveSinkClause n c k).eval y) ∧
    (∀ cl ∈ sodCNF (n * n),
      (∀ c k : Fin n, cl ≠ targetSoDClause n s j c k) → cl.eval x' = true) := by
  intro y x'
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hN : 0 < n * n := Nat.mul_pos hn hn
  have : NeZero (n * n) := ⟨by omega⟩
  have hval' : ∀ u, decodeNat (fun t : Fin (ptrBits (n * n)) => x' (u, t)) ≤ n * n :=
    embedSubgrid_allBitValid hx y
  have h00_act_y : gridSucc y (⟨0, hn⟩, ⟨0, hn⟩) ≠ none := by
    rw [randSoPLInput_gridSucc]
    simp [rowPerm_eq_dite, colActive_eq_dite]
  have hno_sink_y : ∀ (r c k : Fin n) (hr : r.val + 1 < n),
      gridSucc y (r, c) = some k → gridSucc y (⟨r.val + 1, hr⟩, k) ≠ none := by
    intro r c k hr hgs
    rw [randSoPLInput_gridSucc] at hgs
    dsimp only at hgs
    by_cases hc : colActive xb ((rowPerm ρ r).symm c) = true
    · simp only [hc, hr, ↓reduceDIte, ↓reduceIte, Option.some.injEq] at hgs
      rw [randSoPLInput_gridSucc]
      dsimp only
      rw [← hgs, Equiv.symm_apply_apply, hc]
      simp
    · simp [hc] at hgs
  have hdiv_mod : ∀ (a b : Fin n),
      (a.val * n + b.val) / n = a.val ∧ (a.val * n + b.val) % n = b.val := by
    intro a b
    have hmul : a.val * n + b.val = b.val + n * a.val := by ring
    rw [hmul, Nat.add_mul_div_left _ _ hn, Nat.add_mul_mod_self_left,
      Nat.div_eq_of_lt b.isLt, Nat.mod_eq_of_lt b.isLt]
    simp
  have hlast_eval : ∀ (c k : Fin n) (hrow : s.val * n + (n - 1) < n * n)
      (hcol : j.val * n + c.val < n * n) (htgt : j.val * n + k.val < n * n),
      (blockNeClause (sodSuccVar (⟨s.val * n + (n - 1), hrow⟩, ⟨j.val * n + c.val, hcol⟩))
        (j.val * n + k.val + 1)).eval x' =
        (soplActiveSinkClause n c k).eval y := by
    intro c k hrow hcol htgt
    let row : Fin (n * n) := ⟨s.val * n + (n - 1), hrow⟩
    let col : Fin (n * n) := ⟨j.val * n + c.val, hcol⟩
    let tgt : Fin (n * n) := ⟨j.val * n + k.val, htgt⟩
    have hdm_r := hdiv_mod s ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
    have hdm_c := hdiv_mod j c
    have hu : row.val / n = s.val ∧ col.val / n = j.val := ⟨hdm_r.1, hdm_c.1⟩
    rw [Bool.eq_iff_iff, eval_blockNeClause_decodeOpt_eq_some (sodSuccVar (row, col)) tgt x',
      soplActiveSinkClause_eq_blockNeClause, eval_blockNeClause_decodeOpt_eq_some]
    change sodSucc x' (row, col) ≠ some tgt ↔ gridSucc y (⟨n - 1, _⟩, c) ≠ some k
    rw [sodSucc_embedSubgrid_of_mem s j x y (row, col) hu]
    have hr_eq : (⟨row.val % n, Nat.mod_lt _ hn⟩ : Fin n) = ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ :=
      Fin.ext hdm_r.2
    have hc_eq : (⟨col.val % n, Nat.mod_lt _ hn⟩ : Fin n) = c := Fin.ext hdm_c.2
    rw [hr_eq, hc_eq]
    cases hgs : gridSucc y (⟨n - 1, Nat.sub_lt hn zero_lt_one⟩, c) with
    | none => simp
    | some k' =>
      simp only [Option.map_some, ne_eq, Option.some.injEq]
      have hiff : (⟨j.val * n + k'.val, by have := block_end_le j.isLt; have := k'.isLt; omega⟩ :
          Fin (n * n)) = tgt ↔ k' = k := by
        constructor
        · intro heq
          have hv := congrArg Fin.val heq
          dsimp [tgt] at hv
          exact Fin.ext (by omega)
        · intro heq; subst heq; exact Fin.ext rfl
      simp [hiff]
  constructor
  · intro c k
    unfold targetSoDClause
    dsimp only
    split_ifs with hs
    · rw [clause_eval_append, hlast_eval c k (by have := block_end_le s.isLt; omega)
        (by have := block_end_le j.isLt; have := c.isLt; omega)
        (by have := block_end_le j.isLt; have := k.isLt; omega)]
      let nextRow : Fin (n * n) := ⟨s.val * n + (n - 1) + 1, by
        have := block_end_le (show s.val + 1 + 1 ≤ n from hs)
        have : (s.val + 1) * n = s.val * n + n := by ring
        omega⟩
      let tgt : Fin (n * n) :=
        ⟨j.val * n + k.val, by have := block_end_le j.isLt; have := k.isLt; omega⟩
      have hnext_null : (blockNeClause (sodSuccVar (nextRow, tgt)) 0).eval x' = false := by
        rw [← Bool.not_eq_true, eval_blockNeClause_eq_true_iff_decodeNat_ne _ 0 (by positivity)]
        push Not
        have hnot_mem : ¬ (nextRow.val / n = s.val ∧ tgt.val / n = j.val) := by
          intro h
          have heq : nextRow.val = (s.val + 1) * n := by
            have : (s.val + 1) * n = s.val * n + n := by ring
            dsimp only [nextRow]; omega
          rw [heq, Nat.mul_div_cancel _ hn] at h
          omega
        have hf : ∀ t, x' ((nextRow, tgt), t) = false := by
          intro t
          simp only [x', embedSubgrid, hnot_mem, ↓reduceIte]
          exact hx.rowsGeNull (nextRow, tgt) (by dsimp only [nextRow]; omega) t
        change decodeNat (fun t : Fin (ptrBits (n * n)) => x' ((nextRow, tgt), t)) = 0
        have hfn : (fun t : Fin (ptrBits (n * n)) => x' ((nextRow, tgt), t)) = fun _ => false :=
          funext hf
        rw [hfn, decodeNat_all_false]
      rw [hnext_null, Bool.or_false]
    · exact hlast_eval c k (by have := block_end_le s.isLt; omega)
        (by have := block_end_le j.isLt; have := c.isLt; omega)
        (by have := block_end_le j.isLt; have := k.isLt; omega)
  · intro cl hcl hnot_tgt
    simp only [sodCNF_eq_append] at hcl
    simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hcl
    rcases hcl with (⟨w, hw, rfl⟩ | ⟨J, K, rfl⟩) | ⟨I, hI⟩
    · -- Source clause at `(0, 0)`
      by_cases hw0 : w = 0
      · subst hw0
        rw [eval_blockNeClause_eq_true_iff_decodeNat_ne _ 0 (by positivity)]
        have hact00 : sodSucc x' (⟨0, hN⟩, ⟨0, hN⟩) ≠ none := by
          by_cases hs0 : s.val = 0
          · have hj0 : j.val = 0 := hx.initCol hs0
            have hu : (0 : ℕ) / n = s.val ∧ (0 : ℕ) / n = j.val := by simp [hs0, hj0]
            rw [sodSucc_embedSubgrid_of_mem s j x y (⟨0, hN⟩, ⟨0, hN⟩) hu]
            simp only [ne_eq, Option.map_eq_none_iff]
            simpa using h00_act_y
          · have hu : ¬ ((0 : ℕ) / n = s.val ∧ (0 : ℕ) / n = j.val) := by
              simp [Ne.symm hs0]
            rw [sodSucc_embedSubgrid_of_not_mem s j x y (⟨0, hN⟩, ⟨0, hN⟩) hu]
            exact hx.srcActive (by omega)
        intro hdec0
        apply hact00
        simp only [sodSucc_eq_decodeOpt]
        change decodeOpt (n * n) (fun t => x' (sodSuccVar (⟨0, hN⟩, ⟨0, hN⟩) t)) = none
        rw [decodeOpt_eq_of_decodeNat_eq hdec0]
        simp
      · exact eval_blockNeClause_sodNullVals_ne_zero (hval' _) hw hw0
    · -- Last row clause at `(n * n - 1, J)` forbidding `some K`
      let lastN : Fin (n * n) := ⟨n * n - 1, Nat.sub_lt hN zero_lt_one⟩
      rw [eval_blockNeClause_decodeOpt_eq_some]
      change sodSucc x' (lastN, J) ≠ some K
      by_cases hs_last : s.val + 1 = n
      · by_cases hJ : J.val / n = j.val
        · have hu : lastN.val / n = s.val ∧ J.val / n = j.val := by
            refine ⟨?_, hJ⟩
            have heq : lastN.val = s.val * n + (n - 1) := by
              dsimp [lastN]
              have : (s.val + 1) * n = s.val * n + n := by ring
              have : (s.val + 1) * n = n * n := by rw [hs_last]
              omega
            rw [heq]
            exact (hdiv_mod s ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩).1
          rw [sodSucc_embedSubgrid_of_mem s j x y (lastN, J) hu]
          intro hmap
          cases hgs : gridSucc y (⟨lastN.val % n, Nat.mod_lt _ hn⟩,
              ⟨J.val % n, Nat.mod_lt _ hn⟩) with
          | none => simp [hgs] at hmap
          | some k =>
            simp only [hgs, Option.map_some, Option.some.injEq] at hmap
            have hKval : K.val = j.val * n + k.val := congrArg Fin.val hmap.symm
            let c : Fin n := ⟨J.val % n, Nat.mod_lt _ hn⟩
            have hJval : J.val = j.val * n + c.val := by
              have := Nat.div_add_mod J.val n
              rw [hJ] at this; dsimp [c]; linarith
            apply hnot_tgt c k
            unfold targetSoDClause
            have hnot_lt : ¬ s.val + 1 < n := by omega
            simp only [hnot_lt, ↓reduceDIte]
            have hrow_lt : s.val * n + (n - 1) < n * n := by
              have : (s.val + 1) * n = s.val * n + n := by ring
              have : (s.val + 1) * n = n * n := by rw [hs_last]
              omega
            have hrow_eq : (⟨n * n - 1, Nat.sub_lt hN zero_lt_one⟩ : Fin (n * n)) =
                ⟨s.val * n + (n - 1), hrow_lt⟩ := Fin.ext (by
              have : (s.val + 1) * n = s.val * n + n := by ring
              have : (s.val + 1) * n = n * n := by rw [hs_last]
              dsimp; omega)
            have hcol_eq : J = ⟨j.val * n + c.val, hJval ▸ J.isLt⟩ := Fin.ext hJval
            rw [hrow_eq, hcol_eq, hKval]
        · have hu : ¬ (lastN.val / n = s.val ∧ J.val / n = j.val) := fun h => hJ h.2
          rw [sodSucc_embedSubgrid_of_not_mem s j x y (lastN, J) hu]
          have hge : s.val * n ≤ lastN.val := by
            dsimp [lastN]
            have : s.val * n + n = n * n := by
              calc s.val * n + n = (s.val + 1) * n := by ring
                _ = n * n := by rw [hs_last]
            omega
          rw [sodSucc_of_all_false (hx.rowsGeNull (lastN, J) hge)]
          simp
      · have hge : s.val * n + n ≤ lastN.val + 1 := by
          have hs_le : s.val + 1 ≤ n := s.isLt
          have h1 : (s.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n hs_le
          have h2 : (s.val + 1) * n = s.val * n + n := by ring
          dsimp only [lastN]; omega
        have hnot_div : lastN.val / n ≠ s.val := by
          intro hdiv
          have h1 := Nat.div_add_mod lastN.val n
          have hmod := Nat.mod_lt lastN.val hn
          have hhs : s.val + 1 + 1 ≤ n := by omega
          have hle : (s.val + 1) * n + n ≤ n * n := by
            calc (s.val + 1) * n + n = (s.val + 1 + 1) * n := by ring
              _ ≤ n * n := Nat.mul_le_mul_right n hhs
          have h2 : (s.val + 1) * n = s.val * n + n := by ring
          have h3 : n * s.val = s.val * n := mul_comm n s.val
          have hlv : lastN.val = n * n - 1 := rfl
          rw [hlv] at h1 hmod hdiv
          rw [hdiv] at h1
          omega
        have hu : ¬ (lastN.val / n = s.val ∧ J.val / n = j.val) := fun h => hnot_div h.1
        rw [sodSucc_embedSubgrid_of_not_mem s j x y (lastN, J) hu]
        have hge' : s.val * n ≤ lastN.val := by omega
        rw [sodSucc_of_all_false (hx.rowsGeNull (lastN, J) hge')]
        simp
    · -- Proper-sink clauses
      split_ifs at hI with hIlt
      · simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hI
        rcases hI with ⟨J, K, w, hw, rfl⟩
        rw [clause_eval_append]
        by_cases hw0 : w = 0
        · subst hw0
          rw [Bool.or_eq_true, eval_blockNeClause_decodeOpt_eq_some,
            eval_blockNeClause_eq_true_iff_decodeNat_ne _ 0 (by positivity)]
          by_cases hsucc : sodSucc x' (I, J) = some K
          · right
            suffices hne : sodSucc x' (⟨I.val + 1, hIlt⟩, K) ≠ none by
              intro hdec0
              apply hne
              simp only [sodSucc_eq_decodeOpt]
              change decodeOpt (n * n) (fun t => x' (sodSuccVar (⟨I.val + 1, hIlt⟩, K) t)) = none
              rw [decodeOpt_eq_of_decodeNat_eq hdec0]
              simp
            by_cases hlt_s : I.val + 1 < s.val * n
            · have hnotI : ¬ (I.val / n = s.val ∧ J.val / n = j.val) := by
                intro h; have := Nat.div_mul_le_self I.val n; rw [h.1] at this; omega
              have hnotI1 : ¬ ((I.val + 1) / n = s.val ∧ K.val / n = j.val) := by
                intro h; have := Nat.div_mul_le_self (I.val + 1) n; rw [h.1] at this; omega
              rw [sodSucc_embedSubgrid_of_not_mem s j x y _ hnotI] at hsucc
              rw [sodSucc_embedSubgrid_of_not_mem s j x y _ hnotI1]
              exact hx.noInternalSink (I, J) hIlt K hsucc hlt_s
            · by_cases heq_s : I.val + 1 = s.val * n
              · have hnotI : ¬ (I.val / n = s.val ∧ J.val / n = j.val) := by
                  intro h; have := Nat.div_mul_le_self I.val n; rw [h.1] at this; omega
                rw [sodSucc_embedSubgrid_of_not_mem s j x y _ hnotI] at hsucc
                have hK0 : K.val = j.val * n := hx.boundaryPointsToCorner (I, J) K heq_s hsucc
                have hmemI1 : (I.val + 1) / n = s.val ∧ K.val / n = j.val := by
                  rw [heq_s, hK0, Nat.mul_div_cancel _ hn, Nat.mul_div_cancel _ hn]
                  exact ⟨rfl, rfl⟩
                rw [sodSucc_embedSubgrid_of_mem s j x y _ hmemI1]
                have hr0 : (⟨(I.val + 1) % n, Nat.mod_lt _ hn⟩ : Fin n) = ⟨0, hn⟩ := by
                  apply Fin.ext; dsimp only; rw [heq_s, Nat.mul_mod_left]
                have hc0 : (⟨K.val % n, Nat.mod_lt _ hn⟩ : Fin n) = ⟨0, hn⟩ := by
                  apply Fin.ext; dsimp only; rw [hK0, Nat.mul_mod_left]
                rw [hr0, hc0]
                simp only [ne_eq, Option.map_eq_none_iff]
                exact h00_act_y
              · -- Now `s.val * n ≤ I.val`.
                by_cases hI_in : I.val / n = s.val ∧ J.val / n = j.val
                · rw [sodSucc_embedSubgrid_of_mem s j x y (I, J) hI_in] at hsucc
                  cases hgs : gridSucc y (⟨I.val % n, _⟩, ⟨J.val % n, _⟩) with
                  | none => simp [hgs] at hsucc
                  | some k =>
                    simp only [hgs, Option.map_some, Option.some.injEq] at hsucc
                    have hKval : K.val = j.val * n + k.val := congrArg Fin.val hsucc.symm
                    by_cases hmod : I.val % n + 1 < n
                    · have hI1_val : I.val + 1 = s.val * n + (I.val % n + 1) := by
                        have := Nat.div_add_mod I.val n
                        rw [hI_in.1] at this; linarith
                      have hdm_r := hdiv_mod s ⟨I.val % n + 1, hmod⟩
                      have hdm_c := hdiv_mod j k
                      have hmemI1 : (I.val + 1) / n = s.val ∧ K.val / n = j.val := by
                        rw [hI1_val, hKval]; exact ⟨hdm_r.1, hdm_c.1⟩
                      rw [sodSucc_embedSubgrid_of_mem s j x y _ hmemI1]
                      have hr1 : (⟨(I.val + 1) % n, Nat.mod_lt _ hn⟩ : Fin n) =
                          ⟨I.val % n + 1, hmod⟩ := by
                        ext; rw [hI1_val]; exact hdm_r.2
                      have hc1 : (⟨K.val % n, Nat.mod_lt _ hn⟩ : Fin n) = k := by
                        ext; rw [hKval]; exact hdm_c.2
                      rw [hr1, hc1]
                      simp only [ne_eq, Option.map_eq_none_iff]
                      exact hno_sink_y ⟨I.val % n, Nat.mod_lt _ hn⟩ ⟨J.val % n, Nat.mod_lt _ hn⟩
                        k hmod hgs
                    · -- `I.val % n = n - 1`, so `I` is on the last row of subgrid `(s, j)`!
                      exfalso
                      have hmod_eq : I.val % n = n - 1 := by
                        have := Nat.mod_lt I.val hn; omega
                      have hIval : I.val = s.val * n + (n - 1) := by
                        have := Nat.div_add_mod I.val n
                        rw [hI_in.1, hmod_eq] at this; linarith
                      have hs_lt : s.val + 1 < n := by
                        by_contra hge_s
                        have hse : s.val + 1 = n := by have := s.isLt; omega
                        have : (s.val + 1) * n = s.val * n + n := by ring
                        have : (s.val + 1) * n = n * n := by rw [hse]
                        omega
                      let c : Fin n := ⟨J.val % n, Nat.mod_lt _ hn⟩
                      have hJval : J.val = j.val * n + c.val := by
                        have := Nat.div_add_mod J.val n; rw [hI_in.2] at this; dsimp [c]; linarith
                      apply hnot_tgt c k; unfold targetSoDClause; simp only [hs_lt, ↓reduceDIte]
                      have hI_eq : I = ⟨s.val * n + (n - 1), hIval ▸ I.isLt⟩ := Fin.ext hIval
                      have hJ_eq : J = ⟨j.val * n + c.val, hJval ▸ J.isLt⟩ := Fin.ext hJval
                      have hK_eq : K = ⟨j.val * n + k.val, hKval ▸ K.isLt⟩ := Fin.ext hKval
                      have hI1_eq : (⟨I.val + 1, hIlt⟩ : Fin (n * n)) =
                          ⟨s.val * n + (n - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
                      have hIJ : (I, J) = (⟨s.val * n + (n - 1), hIval ▸ I.isLt⟩,
                          ⟨j.val * n + c.val, hJval ▸ J.isLt⟩) := Prod.ext hI_eq hJ_eq
                      have hI1K : ((⟨I.val + 1, hIlt⟩ : Fin (n * n)), K) =
                          (⟨s.val * n + (n - 1) + 1, by omega⟩,
                            ⟨j.val * n + k.val, hKval ▸ K.isLt⟩) := Prod.ext hI1_eq hK_eq
                      rw [hIJ, hKval, hI1K]
                · -- `(I, J)` outside subgrid `(s, j)` with `s.val * n ≤ I.val` → `sodSucc = none`!
                  exfalso
                  rw [sodSucc_embedSubgrid_of_not_mem s j x y (I, J) hI_in] at hsucc
                  rw [sodSucc_of_all_false (hx.rowsGeNull (I, J) (by dsimp only; omega))] at hsucc
                  simp at hsucc
          · left
            exact hsucc
        · rw [eval_blockNeClause_sodNullVals_ne_zero (hval' _) hw hw0, Bool.or_true]
      · simp at hI

/-! ## Single-stage progress via Lemma 1 (`lemma_apx_ns_sopl_on_rand`) -/

private theorem stage_step {n : ℕ} [NeZero n] (π' : PreprocessedSA n)
    {s j : Fin n} {x : SoDVar (n * n) → Bool} (hx : StageInput n s j x)
    {L : ℝ} (hLpos : 0 < L)
    (hge : ∀ (ρ : RowPerms n) (xb : BitString (n - 1)),
      L ≤ 1 + π'.junta.eval (embedSubgrid n s j x (randSoPLInput n ρ xb)))
    (hdeg_small :
      1536 * ((π'.deg + 1) * ptrBits n) ^ 2 + 16 * ((π'.deg + 1) * ptrBits n) + 4 < n) :
    ∃ (ρ : RowPerms n) (xb : BitString (n - 1)),
      (3 / 2 : ℝ) * L ≤ 1 + π'.junta.eval (embedSubgrid n s j x (randSoPLInput n ρ xb)) := by
  classical
  by_contra hno
  push Not at hno
  let N := n * n
  have : NeZero N := ⟨by have := NeZero.ne n; positivity⟩
  let routeIdx (idx' : Fin (sodCNF N).length) : Option (Fin (soplCNF n).length) :=
    if h : ∃ p : Fin n × Fin n, (sodCNF N).get idx' = targetSoDClause n s j p.1 p.2 then
      some (soplSinkIdx n (Classical.choose h).1 (Classical.choose h).2)
    else none
  let poly_sopl : Fin (soplCNF n).length → MvPolynomial (GridVar n) ℝ := fun idx_sopl =>
    ∑ idx' ∈ Finset.univ.filter (fun idx' => routeIdx idx' = some idx_sopl),
      MvPolynomial.C (L⁻¹) * MvPolynomial.bind₁ (subgridSubst n s j x) (π'.poly idx')
  have hpoly_deg : ∀ idx_sopl : Fin (soplCNF n).length,
      poly_sopl idx_sopl ≠ 0 →
      (poly_sopl idx_sopl).totalDegree + ((soplCNF n).get idx_sopl).length ≤
        (π'.deg + 1) * ptrBits n := by
    intro idx_sopl hne
    have hnonemp : (Finset.univ.filter (fun idx' => routeIdx idx' = some idx_sopl)).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      apply hne
      simp [poly_sopl, hemp]
    rcases hnonemp with ⟨idx0, hidx0⟩
    have hrt0 : routeIdx idx0 = some idx_sopl := (Finset.mem_filter.mp hidx0).2
    have hlen_sopl : ((soplCNF n).get idx_sopl).length = ptrBits n := by
      unfold routeIdx at hrt0
      by_cases hex : ∃ p : Fin n × Fin n, (sodCNF N).get idx0 = targetSoDClause n s j p.1 p.2
      · rw [dite_eq_left hex] at hrt0
        injection hrt0 with hEq
        rw [← hEq, get_soplSinkIdx]
        simp [soplActiveSinkClause_eq_blockNeClause, length_blockNeClause]
      · rw [dite_eq_right hex] at hrt0; cases hrt0
    have htd : (poly_sopl idx_sopl).totalDegree ≤ π'.deg * ptrBits n := by
      refine le_trans (totalDegree_sum_le _ _) ?_
      rw [Finset.sup_le_iff]
      intro idx' _
      refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      refine le_trans (totalDegree_bind₁_le (subgridSubst n s j x)
        (totalDegree_subgridSubst_le n s j x) (π'.poly idx')) ?_
      by_cases h0 : π'.poly idx' = 0
      · simp [h0]
      · have hpi := π'.polyDeg idx' h0
        rw [mul_comm]
        exact Nat.mul_le_mul_right (ptrBits n) (by omega)
    rw [hlen_sopl]
    have : (π'.deg + 1) * ptrBits n = π'.deg * ptrBits n + ptrBits n := by ring
    omega
  have happrox : ∀ (ρ : RowPerms n) (xb : BitString (n - 1)),
      |(∑ idx_sopl : Fin (soplCNF n).length,
          MvPolynomial.eval (bitPoint (randSoPLInput n ρ xb))
            (poly_sopl idx_sopl * ((soplCNF n).get idx_sopl).toBoolPoly ℝ)) - 1| ≤ 1 / 2 := by
    intro ρ xb
    let y := randSoPLInput n ρ xb
    let x' := embedSubgrid n s j x y
    obtain ⟨heval_tgt, heval_other⟩ := eval_sodCNF_embedSubgrid_rand hx ρ xb
    have hsum_eq :
        (∑ idx_sopl : Fin (soplCNF n).length,
          MvPolynomial.eval (bitPoint y)
            (poly_sopl idx_sopl * ((soplCNF n).get idx_sopl).toBoolPoly ℝ)) =
        L⁻¹ * (1 + π'.junta.eval x') := by
      rw [← π'.refutes x', Finset.mul_sum]
      have hterm_sopl : ∀ idx_sopl : Fin (soplCNF n).length,
          MvPolynomial.eval (bitPoint y)
            (poly_sopl idx_sopl * ((soplCNF n).get idx_sopl).toBoolPoly ℝ) =
          ∑ idx' ∈ Finset.univ.filter (fun idx' => routeIdx idx' = some idx_sopl),
            L⁻¹ * MvPolynomial.eval (bitPoint x')
              (π'.poly idx' * ((sodCNF N).get idx').toBoolPoly ℝ) := by
        intro idx_sopl
        simp only [poly_sopl, Finset.sum_mul, map_sum]
        refine Finset.sum_congr rfl fun idx' hidx' => ?_
        have hrt : routeIdx idx' = some idx_sopl := (Finset.mem_filter.mp hidx').2
        have hcl_eq : ((sodCNF N).get idx').eval x' = ((soplCNF n).get idx_sopl).eval y := by
          unfold routeIdx at hrt
          by_cases hex : ∃ p : Fin n × Fin n, (sodCNF N).get idx' = targetSoDClause n s j p.1 p.2
          · rw [dite_eq_left hex] at hrt
            injection hrt with hEq
            set p := Classical.choose hex
            have hsp : (sodCNF N).get idx' = targetSoDClause n s j p.1 p.2 :=
              Classical.choose_spec hex
            rw [← hEq, get_soplSinkIdx, hsp]
            exact heval_tgt p.1 p.2
          · rw [dite_eq_right hex] at hrt; cases hrt
        rw [map_mul, map_mul, MvPolynomial.eval_C, eval_bind₁_subgridSubst,
          Clause.eval_toBoolPoly, ← hcl_eq, ← Clause.eval_toBoolPoly, mul_assoc, ← map_mul]
      simp_rw [hterm_sopl]
      have hpart :
          (∑ idx' : Fin (sodCNF N).length,
            L⁻¹ * MvPolynomial.eval (bitPoint x')
              (π'.poly idx' * ((sodCNF N).get idx').toBoolPoly ℝ)) =
          ∑ idx' ∈ Finset.univ.filter (fun idx' => (routeIdx idx').isSome),
            L⁻¹ * MvPolynomial.eval (bitPoint x')
              (π'.poly idx' * ((sodCNF N).get idx').toBoolPoly ℝ) := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun idx' _ hnot => ?_
        have hnone : routeIdx idx' = none := by
          cases hr : routeIdx idx' with
          | none => rfl
          | some _ =>
            exfalso; apply hnot
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hr]⟩
        have hnot_tgt : ∀ c k : Fin n, (sodCNF N).get idx' ≠ targetSoDClause n s j c k := by
          intro c k heq
          have hex : ∃ p : Fin n × Fin n, (sodCNF N).get idx' = targetSoDClause n s j p.1 p.2 :=
            ⟨(c, k), heq⟩
          dsimp only [routeIdx] at hnone
          rw [dite_eq_left hex] at hnone
          cases hnone
        have hsat : ((sodCNF N).get idx').eval x' = true :=
          heval_other _ (List.get_mem _ _) hnot_tgt
        rw [map_mul, Clause.eval_toBoolPoly, hsat]
        simp
      rw [hpart]
      rw [← Finset.sum_biUnion]
      · refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext idx'
        simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
        cases routeIdx idx' <;> simp
      · intro a _ b _ hab
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro idx' ha hb
        have h1 := (Finset.mem_filter.mp ha).2
        have h2 := (Finset.mem_filter.mp hb).2
        exact hab (Option.some.inj (h1.symm.trans h2))
    rw [hsum_eq]
    have hlo := hge ρ xb
    have hhi := hno ρ xb
    have h1 : (1 : ℝ) ≤ L⁻¹ * (1 + π'.junta.eval x') := by
      have : L⁻¹ * L ≤ L⁻¹ * (1 + π'.junta.eval x') :=
        mul_le_mul_of_nonneg_left hlo (inv_nonneg.mpr (le_of_lt hLpos))
      rwa [inv_mul_cancel₀ (ne_of_gt hLpos)] at this
    have h2 : L⁻¹ * (1 + π'.junta.eval x') ≤ 3 / 2 := by
      have : L⁻¹ * (1 + π'.junta.eval x') ≤ L⁻¹ * ((3 / 2 : ℝ) * L) :=
        mul_le_mul_of_nonneg_left (le_of_lt hhi) (inv_nonneg.mpr (le_of_lt hLpos))
      have hsimp : L⁻¹ * ((3 / 2 : ℝ) * L) = 3 / 2 := by field_simp [ne_of_gt hLpos]
      linarith
    rw [abs_le]
    constructor <;> linarith
  have hcontra := lemma_apx_ns_sopl_on_rand poly_sopl hpoly_deg happrox
  omega

/-! ## Clean-up averaging step (Claim 3, `main.tex:912-934`) -/

private theorem redirectSinks_stageInput {n : ℕ} [NeZero n] (hn2 : 2 ≤ n)
    {s j : Fin n} (hs : s.val + 1 < n) {x : SoDVar (n * n) → Bool} (hx : StageInput n s j x)
    (ρ : RowPerms n) (xb : BitString (n - 1)) (j' : Fin n) :
    let x' := embedSubgrid n s j x (randSoPLInput n ρ xb)
    StageInput n ⟨s.val + 1, hs⟩ j' (redirectSinks n s j x' j') := by
  intro x'
  let y := randSoPLInput n ρ xb
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hN : 0 < n * n := Nat.mul_pos hn hn
  have hval' := embedSubgrid_allBitValid hx y
  have hrow_last : s.val * n + (n - 1) + 1 = (s.val + 1) * n := by
    have : (s.val + 1) * n = s.val * n + n := by ring
    omega
  have hlt_pow : j'.val * n + 1 < 2 ^ ptrBits (n * n) := by
    have hj' : j'.val + 1 ≤ n := j'.isLt
    have hprod : j'.val * n + n ≤ n * n := by
      calc j'.val * n + n = (j'.val + 1) * n := by ring
        _ ≤ n * n := Nat.mul_le_mul_right n hj'
    have h2 := lt_two_pow_ptrBits (n * n)
    omega
  have hred_succ : ∀ u : Fin (n * n) × Fin (n * n),
      sodSucc (redirectSinks n s j x' j') u =
      if u.1.val = s.val * n + (n - 1) ∧ u.2.val / n = j.val ∧ sodSucc x' u ≠ none then
        some ⟨j'.val * n, by
          have hj' : j'.val + 1 ≤ n := j'.isLt
          have : j'.val * n + n ≤ n * n := by
            calc j'.val * n + n = (j'.val + 1) * n := by ring
              _ ≤ n * n := Nat.mul_le_mul_right n hj'
          omega⟩
      else sodSucc x' u := by
    intro u
    by_cases hc : u.1.val = s.val * n + (n - 1) ∧ u.2.val / n = j.val ∧ sodSucc x' u ≠ none
    · rw [ite_eq_left hc]
      simp only [sodSucc_eq_decodeOpt]
      have hdec : decodeNat (fun t => redirectSinks n s j x' j' (u, t)) = j'.val * n + 1 := by
        have hfn : (fun t => redirectSinks n s j x' j' (u, t)) =
            bitOfNat (ptrBits (n * n)) (j'.val * n + 1) := by
          funext t; simp [redirectSinks, hc]
        rw [hfn, decodeNat_bitOfNat hlt_pow]
      rw [decodeOpt_eq_of_decodeNat_eq hdec]
      have hle : j'.val * n + 1 ≤ n * n := by
        have hj' : j'.val + 1 ≤ n := j'.isLt
        have : j'.val * n + n ≤ n * n := by
          calc j'.val * n + n = (j'.val + 1) * n := by ring
            _ ≤ n * n := Nat.mul_le_mul_right n hj'
        omega
      have hcond : 0 < j'.val * n + 1 ∧ j'.val * n + 1 ≤ n * n := ⟨Nat.succ_pos _, hle⟩
      rw [dite_eq_left hcond]
      rfl
    · rw [ite_eq_right hc]
      simp only [sodSucc_eq_decodeOpt]
      congr 1; funext t
      simp [redirectSinks, hc]
  have h00_act_y : gridSucc y (⟨0, hn⟩, ⟨0, hn⟩) ≠ none := by
    rw [randSoPLInput_gridSucc]; simp [rowPerm_eq_dite, colActive_eq_dite]
  have hno_sink_y : ∀ (r c k : Fin n) (hr : r.val + 1 < n),
      gridSucc y (r, c) = some k → gridSucc y (⟨r.val + 1, hr⟩, k) ≠ none := by
    intro r c k hr hgs
    rw [randSoPLInput_gridSucc] at hgs
    dsimp only at hgs
    by_cases hc : colActive xb ((rowPerm ρ r).symm c) = true
    · simp only [hc, hr, ↓reduceDIte, ↓reduceIte, Option.some.injEq] at hgs
      rw [randSoPLInput_gridSucc]
      dsimp only
      rw [← hgs, Equiv.symm_apply_apply, hc]
      simp
    · simp [hc] at hgs
  have hdiv_mod : ∀ (a b : Fin n),
      (a.val * n + b.val) / n = a.val ∧ (a.val * n + b.val) % n = b.val := by
    intro a b
    have hmul : a.val * n + b.val = b.val + n * a.val := by ring
    rw [hmul, Nat.add_mul_div_left _ _ hn, Nat.add_mul_mod_self_left,
      Nat.div_eq_of_lt b.isLt, Nat.mod_eq_of_lt b.isLt]
    simp
  refine {
    allBitValid := fun u => by
      by_cases hc : u.1.val = s.val * n + (n - 1) ∧ u.2.val / n = j.val ∧ sodSucc x' u ≠ none
      · have hfn : (fun t => redirectSinks n s j x' j' (u, t)) =
            bitOfNat (ptrBits (n * n)) (j'.val * n + 1) := by
          funext t; simp [redirectSinks, hc]
        rw [hfn, decodeNat_bitOfNat hlt_pow]
        have hj' : j'.val + 1 ≤ n := j'.isLt
        have : j'.val * n + n ≤ n * n := by
          calc j'.val * n + n = (j'.val + 1) * n := by ring
            _ ≤ n * n := Nat.mul_le_mul_right n hj'
        omega
      · have hfn : (fun t => redirectSinks n s j x' j' (u, t)) = fun t => x' (u, t) := by
          funext t; simp [redirectSinks, hc]
        rw [hfn]; exact hval' u
    rowsGeNull := fun u hu t => by
      dsimp only at hu
      have hne_row : u.1.val ≠ s.val * n + (n - 1) := by omega
      have hnot_mem : ¬ (u.1.val / n = s.val ∧ u.2.val / n = j.val) := by
        intro h
        have h1 := Nat.div_add_mod u.1.val n
        have h2 := Nat.mod_lt u.1.val hn
        have h3 : n * s.val = s.val * n := mul_comm n s.val
        have h4 : (s.val + 1) * n = s.val * n + n := by ring
        rw [h.1] at h1; omega
      simp only [redirectSinks, hne_row, false_and, ↓reduceIte, x', embedSubgrid, hnot_mem]
      exact hx.rowsGeNull u (by omega) t
    initCol := fun h => by dsimp only at h; omega
    srcActive := fun _ => by
      rw [hred_succ]
      have hne0 : (0 : ℕ) ≠ s.val * n + (n - 1) := by omega
      simp only [hne0, false_and, ↓reduceIte]
      by_cases hs0 : s.val = 0
      · have hj0 : j.val = 0 := hx.initCol hs0
        have hu : (0 : ℕ) / n = s.val ∧ (0 : ℕ) / n = j.val := by simp [hs0, hj0]
        rw [sodSucc_embedSubgrid_of_mem s j x y _ hu]
        simp only [ne_eq, Option.map_eq_none_iff]
        simpa using h00_act_y
      · have hu : ¬ ((0 : ℕ) / n = s.val ∧ (0 : ℕ) / n = j.val) := by simp [Ne.symm hs0]
        rw [sodSucc_embedSubgrid_of_not_mem s j x y _ hu]
        exact hx.srcActive (by omega)
    noInternalSink := fun u hlt k hsucc hrow => by
      dsimp only at hrow
      rw [hred_succ] at hsucc
      have hne_u : u.1.val ≠ s.val * n + (n - 1) := by omega
      simp only [hne_u, false_and, ↓reduceIte] at hsucc
      rw [hred_succ]
      split_ifs with hc1
      · simp
      · -- Show `sodSucc x' (u.1 + 1, k) ≠ none`
        by_cases hlt_s : u.1.val + 1 < s.val * n
        · have hnotu : ¬ (u.1.val / n = s.val ∧ u.2.val / n = j.val) := by
            intro h; have := Nat.div_mul_le_self u.1.val n; rw [h.1] at this; omega
          have hnotu1 : ¬ ((u.1.val + 1) / n = s.val ∧ k.val / n = j.val) := by
            intro h; have := Nat.div_mul_le_self (u.1.val + 1) n; rw [h.1] at this; omega
          rw [sodSucc_embedSubgrid_of_not_mem s j x y _ hnotu] at hsucc
          rw [sodSucc_embedSubgrid_of_not_mem s j x y _ hnotu1]
          exact hx.noInternalSink u hlt k hsucc hlt_s
        · by_cases heq_s : u.1.val + 1 = s.val * n
          · have hnotu : ¬ (u.1.val / n = s.val ∧ u.2.val / n = j.val) := by
              intro h; have := Nat.div_mul_le_self u.1.val n; rw [h.1] at this; omega
            rw [sodSucc_embedSubgrid_of_not_mem s j x y _ hnotu] at hsucc
            have hk0 : k.val = j.val * n := hx.boundaryPointsToCorner u k heq_s hsucc
            have hmem1 : (u.1.val + 1) / n = s.val ∧ k.val / n = j.val := by
              rw [heq_s, hk0, Nat.mul_div_cancel _ hn, Nat.mul_div_cancel _ hn]; exact ⟨rfl, rfl⟩
            rw [sodSucc_embedSubgrid_of_mem s j x y _ hmem1]
            have hr0 : (⟨(u.1.val + 1) % n, Nat.mod_lt _ hn⟩ : Fin n) = ⟨0, hn⟩ := by
              apply Fin.ext; dsimp only; rw [heq_s, Nat.mul_mod_left]
            have hc0 : (⟨k.val % n, Nat.mod_lt _ hn⟩ : Fin n) = ⟨0, hn⟩ := by
              apply Fin.ext; dsimp only; rw [hk0, Nat.mul_mod_left]
            rw [hr0, hc0]
            simp only [ne_eq, Option.map_eq_none_iff]
            exact h00_act_y
          · by_cases hu_in : u.1.val / n = s.val ∧ u.2.val / n = j.val
            · rw [sodSucc_embedSubgrid_of_mem s j x y u hu_in] at hsucc
              cases hgs : gridSucc y (⟨u.1.val % n, _⟩, ⟨u.2.val % n, _⟩) with
              | none => simp [hgs] at hsucc
              | some k₀ =>
                simp only [hgs, Option.map_some, Option.some.injEq] at hsucc
                have hkval : k.val = j.val * n + k₀.val := congrArg Fin.val hsucc.symm
                have hmod_lt : u.1.val % n + 1 < n := by
                  have h1 := Nat.div_add_mod u.1.val n
                  have h2 := Nat.mod_lt u.1.val hn
                  have h3 : n * s.val = s.val * n := mul_comm n s.val
                  rw [hu_in.1] at h1; omega
                have hu1_val : u.1.val + 1 = s.val * n + (u.1.val % n + 1) := by
                  have h1 := Nat.div_add_mod u.1.val n
                  rw [hu_in.1] at h1; linarith
                have hdm_r := hdiv_mod s ⟨u.1.val % n + 1, hmod_lt⟩
                have hdm_c := hdiv_mod j k₀
                have hmem1 : (u.1.val + 1) / n = s.val ∧ k.val / n = j.val := by
                  rw [hu1_val, hkval]; exact ⟨hdm_r.1, hdm_c.1⟩
                rw [sodSucc_embedSubgrid_of_mem s j x y _ hmem1]
                have hr1 : (⟨(u.1.val + 1) % n, Nat.mod_lt _ hn⟩ : Fin n) =
                    ⟨u.1.val % n + 1, hmod_lt⟩ := by
                  apply Fin.ext; dsimp only; rw [hu1_val]; exact hdm_r.2
                have hc1 : (⟨k.val % n, Nat.mod_lt _ hn⟩ : Fin n) = k₀ := by
                  apply Fin.ext; dsimp only; rw [hkval]; exact hdm_c.2
                rw [hr1, hc1]
                simp only [ne_eq, Option.map_eq_none_iff]
                exact hno_sink_y ⟨u.1.val % n, Nat.mod_lt _ hn⟩ ⟨u.2.val % n, Nat.mod_lt _ hn⟩
                  k₀ hmod_lt hgs
            · rw [sodSucc_embedSubgrid_of_not_mem s j x y u hu_in] at hsucc
              rw [sodSucc_of_all_false (hx.rowsGeNull u (by omega))] at hsucc
              simp at hsucc
    boundaryPointsToCorner := fun u k hrow hsucc => by
      dsimp only at hrow
      have hu_row : u.1.val = s.val * n + (n - 1) := by omega
      rw [hred_succ] at hsucc
      by_cases hJ : u.2.val / n = j.val
      · by_cases hact : sodSucc x' u ≠ none
        · have hc : u.1.val = s.val * n + (n - 1) ∧ u.2.val / n = j.val ∧ sodSucc x' u ≠ none :=
            ⟨hu_row, hJ, hact⟩
          rw [ite_eq_left hc] at hsucc
          exact congrArg Fin.val (Option.some.inj hsucc.symm)
        · push Not at hact
          have hnc : ¬ (u.1.val = s.val * n + (n - 1) ∧ u.2.val / n = j.val ∧
              sodSucc x' u ≠ none) := fun h => h.2.2 hact
          rw [ite_eq_right hnc, hact] at hsucc
          cases hsucc
      · have hnc : ¬ (u.1.val = s.val * n + (n - 1) ∧ u.2.val / n = j.val ∧
            sodSucc x' u ≠ none) := fun h => hJ h.2.1
        rw [ite_eq_right hnc] at hsucc
        have hu_out : ¬ (u.1.val / n = s.val ∧ u.2.val / n = j.val) := fun h => hJ h.2
        rw [sodSucc_embedSubgrid_of_not_mem s j x y u hu_out] at hsucc
        rw [sodSucc_of_all_false (hx.rowsGeNull u (by omega))] at hsucc
        simp at hsucc
  }

/-- Claim 3 (`main.tex:912-934`): clean-up averaging step selecting the next subgrid column `j'`
with at most a `1 / 15` multiplicative loss when `15 * π'.maxNodes ≤ n`. -/
private theorem claim_cleanup {n : ℕ} [NeZero n] (hn2 : 2 ≤ n) (π' : PreprocessedSA n)
    {s j : Fin n} (hs : s.val + 1 < n) {x : SoDVar (n * n) → Bool} (hx : StageInput n s j x)
    (ρ : RowPerms n) (xb : BitString (n - 1))
    (hnodes : 15 * π'.maxNodes ≤ n) :
    let x' := embedSubgrid n s j x (randSoPLInput n ρ xb)
    ∃ j' : Fin n,
      StageInput n ⟨s.val + 1, hs⟩ j' (redirectSinks n s j x' j') ∧
      ∀ (ρ' : RowPerms n) (xb' : BitString (n - 1)),
        (14 / 15 : ℝ) * (1 + π'.junta.eval x') ≤
          1 + π'.junta.eval (embedSubgrid n ⟨s.val + 1, hs⟩ j' (redirectSinks n s j x' j')
            (randSoPLInput n ρ' xb')) := by
  intro x'
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hN : 0 < n * n := Nat.mul_pos hn hn
  have : NeZero (n * n) := ⟨by omega⟩
  have hrow_last : s.val * n + (n - 1) + 1 = (s.val + 1) * n := by
    have : (s.val + 1) * n = s.val * n + n := by ring
    omega
  have hno_sink_touch : ∀ (q : ℝ × List (Literal (SoDVar (n * n)))), q ∈ π'.junta.terms →
      ∀ (z : SoDVar (n * n) → Bool),
        (∀ v : Fin (n * n) × Fin (n * n), v.1.val = (s.val + 1) * n →
          ∀ t, z (v, t) = false) →
        (∀ l ∈ q.2, Literal.eval z l = true) →
        ∀ u ∈ termNodes q.2, u.1.val = s.val * n + (n - 1) → sodSucc z u = none := by
    intro q hq z hrow_null hsat u hu hu_row
    obtain ⟨_, hcons, halign, hcur, hnw, _⟩ := π'.termProps q hq
    by_contra hne
    cases hsu : sodSucc z u with
    | none => exact hne hsu
    | some K =>
      have hdec : termDecodeSucc q.2 u = some K := by
        rw [termDecodeSucc_eq_sodSucc hcons halign hu hsat, hsu]
      have hmod : u.1.val % n = n - 1 := by
        rw [hu_row]
        have hmul : s.val * n + (n - 1) = (n - 1) + n * s.val := by ring
        rw [hmul, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      have hu1_lt : u.1.val + 1 < n * n := by
        have h1 : s.val + 1 + 1 ≤ n := hs
        have h2 : (s.val + 1) * n + n ≤ n * n := by
          calc (s.val + 1) * n + n = (s.val + 1 + 1) * n := by ring
            _ ≤ n * n := Nat.mul_le_mul_right n h1
        omega
      let v : Fin (n * n) × Fin (n * n) := (⟨u.1.val + 1, hu1_lt⟩, K)
      have hv_mem : v ∈ termNodes q.2 := hcur u hu hmod hu1_lt K hdec
      let cl : Clause (SoDVar (n * n)) :=
        blockNeClause (sodSuccVar u) (K.val + 1) ++ blockNeClause (sodSuccVar v) 0
      have hcl_mem : cl ∈ sodCNF (n * n) := by
        simp only [sodCNF_eq_append]
        simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
        refine Or.inr ⟨u.1, ?_⟩
        simp only [hu1_lt, ↓reduceDIte, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
        exact ⟨u.2, K, 0, by simp [sodNullVals_eq_cons], rfl⟩
      rcases List.mem_iff_get.mp hcl_mem with ⟨idx, hidx⟩
      apply hnw idx
      rw [hidx]
      have hcl_false : cl.eval z = false := by
        rw [clause_eval_append, Bool.or_eq_false_iff]
        constructor
        · rw [← Bool.not_eq_true, eval_blockNeClause_decodeOpt_eq_some]
          exact not_not.mpr hsu
        · rw [← Bool.not_eq_true,
            eval_blockNeClause_eq_true_iff_decodeNat_ne _ 0 (by positivity)]
          push Not
          change decodeNat (fun t : Fin (ptrBits (n * n)) => z (v, t)) = 0
          have hvf : (fun t : Fin (ptrBits (n * n)) => z (v, t)) = fun _ => false :=
            funext (hrow_null v (by dsimp [v]; omega))
          rw [hvf, decodeNat_all_false]
      intro l hl
      have hl_false : Literal.eval z l = false := by
        by_contra hlt
        simp only [Bool.not_eq_false] at hlt
        have hct : cl.eval z = true :=
          (Clause.eval_eq_true_iff z cl).mpr ⟨l, hl, (Literal.eval_eq_true_iff z l).mp hlt⟩
        rw [hcl_false] at hct
        exact Bool.false_ne_true hct
      have hl_node : l.1.1 ∈ termNodes q.2 := by
        simp only [cl, List.mem_append, blockNeClause_eq_map, List.mem_map, List.mem_finRange,
          true_and] at hl
        rcases hl with ⟨t, rfl⟩ | ⟨t, rfl⟩
        · exact hu
        · exact hv_mem
      rcases halign l.1.1 hl_node l.1.2 with ht | hf
      · rcases l with ⟨⟨nd, bit⟩, pol⟩
        cases pol
        · exact ht
        · exfalso
          have hzt := hsat _ ht
          simp only [Literal.eval, sodSuccVar_apply] at hzt hl_false
          simp_all
      · rcases l with ⟨⟨nd, bit⟩, pol⟩
        cases pol
        · exfalso
          have hzf := hsat _ hf
          simp only [Literal.eval, sodSuccVar_apply, beq_false, Bool.not_eq_true'] at hzf
          simp only [Literal.eval, beq_false, Bool.not_eq_false'] at hl_false
          simp_all
        · exact hf
  have hterms_eq : ∀ (q : ℝ × List (Literal (SoDVar (n * n)))), q ∈ π'.junta.terms →
      ∀ j' : Fin n,
        (∀ l ∈ q.2, Literal.eval x' l = true) ↔
        (∀ l ∈ q.2, Literal.eval (redirectSinks n s j x' j') l = true) := by
    intro q hq j'
    have hrow_x' : ∀ v : Fin (n * n) × Fin (n * n), v.1.val = (s.val + 1) * n →
        ∀ t, x' (v, t) = false := by
      intro v hv t
      have hnot_mem : ¬ (v.1.val / n = s.val ∧ v.2.val / n = j.val) := by
        intro h; rw [hv, Nat.mul_div_cancel _ hn] at h; omega
      simp only [x', embedSubgrid, hnot_mem, ↓reduceIte]
      exact hx.rowsGeNull v (by omega) t
    have hrow_red : ∀ v : Fin (n * n) × Fin (n * n), v.1.val = (s.val + 1) * n →
        ∀ t, redirectSinks n s j x' j' (v, t) = false := by
      intro v hv t
      have hne : v.1.val ≠ s.val * n + (n - 1) := by omega
      simp only [redirectSinks, hne, false_and, ↓reduceIte]
      exact hrow_x' v hv t
    have hred_none_iff : ∀ u, sodSucc (redirectSinks n s j x' j') u = none ↔
      sodSucc x' u = none := by
      intro u
      have hst := redirectSinks_stageInput hn2 hs hx ρ xb j'
      by_cases hc : u.1.val = s.val * n + (n - 1) ∧ u.2.val / n = j.val ∧ sodSucc x' u ≠ none
      · have hne1 : sodSucc (redirectSinks n s j x' j') u ≠ none := by
          simp only [sodSucc_eq_decodeOpt]
          have hlt_pow : j'.val * n + 1 < 2 ^ ptrBits (n * n) := by
            have hj' : j'.val + 1 ≤ n := j'.isLt
            have : j'.val * n + n ≤ n * n := by
              calc j'.val * n + n = (j'.val + 1) * n := by ring
                _ ≤ n * n := Nat.mul_le_mul_right n hj'
            have h2 := lt_two_pow_ptrBits (n * n); omega
          have hdec : decodeNat (fun t => redirectSinks n s j x' j' (u, t)) = j'.val * n + 1 := by
            have hfn : (fun t => redirectSinks n s j x' j' (u, t)) =
                bitOfNat (ptrBits (n * n)) (j'.val * n + 1) := by
              funext t; simp [redirectSinks, hc]
            rw [hfn, decodeNat_bitOfNat hlt_pow]
          have hle : j'.val * n + 1 ≤ n * n := by
            have hj' : j'.val + 1 ≤ n := j'.isLt
            have : j'.val * n + n ≤ n * n := by
              calc j'.val * n + n = (j'.val + 1) * n := by ring
                _ ≤ n * n := Nat.mul_le_mul_right n hj'
            omega
          have hcond : 0 < j'.val * n + 1 ∧ j'.val * n + 1 ≤ n * n := ⟨Nat.succ_pos _, hle⟩
          rw [decodeOpt_eq_of_decodeNat_eq hdec]
          simp [hcond]
        exact ⟨fun h => (hne1 h).elim, fun h => (hc.2.2 h).elim⟩
      · have heq : sodSucc (redirectSinks n s j x' j') u = sodSucc x' u := by
          simp only [sodSucc_eq_decodeOpt]; congr 1; funext t; simp [redirectSinks, hc]
        rw [heq]
    constructor
    · intro hsat l hl
      have hu_mem : l.1.1 ∈ termNodes q.2 := mem_termNodes_iff.mpr ⟨l, hl, rfl⟩
      have hvar_eq : redirectSinks n s j x' j' l.1 = x' l.1 := by
        unfold redirectSinks
        dsimp only
        split_ifs with hc
        · exfalso
          exact hc.2.2 (hno_sink_touch q hq x' hrow_x' hsat l.1.1 hu_mem hc.1)
        · rfl
      have := hsat l hl
      simp only [Literal.eval, hvar_eq] at this ⊢
      exact this
    · intro hsat l hl
      have hu_mem : l.1.1 ∈ termNodes q.2 := mem_termNodes_iff.mpr ⟨l, hl, rfl⟩
      have hvar_eq : redirectSinks n s j x' j' l.1 = x' l.1 := by
        unfold redirectSinks
        dsimp only
        split_ifs with hc
        · exfalso
          have hnone_red := hno_sink_touch q hq (redirectSinks n s j x' j') hrow_red hsat
            l.1.1 hu_mem hc.1
          exact hc.2.2 ((hred_none_iff l.1.1).mp hnone_red)
        · rfl
      have := hsat l hl
      simp only [Literal.eval, hvar_eq] at this
      exact this
  let avoids (j' : Fin n) (t : List (Literal (SoDVar (n * n)))) : Bool :=
    decide (∀ u ∈ termNodes t, ¬ (u.1.val / n = s.val + 1 ∧ u.2.val / n = j'.val))
  let Jsub (j' : Fin n) (z : SoDVar (n * n) → Bool) : ℝ :=
    ((π'.junta.terms.filter (fun q => avoids j' q.2)).map fun q =>
      q.1 * if ∀ l ∈ q.2, Literal.eval z l = true then (1 : ℝ) else 0).sum
  have hsum_avg :
      (∑ j' : Fin n, (1 + Jsub j' x')) ≥ (14 / 15 : ℝ) * (n : ℝ) * (1 + π'.junta.eval x') := by
    have hswap : ∀ L : List (ℝ × List (Literal (SoDVar (n * n)))),
        (∑ j' : Fin n, ((L.filter (fun q => avoids j' q.2)).map fun q =>
          q.1 * if ∀ l ∈ q.2, Literal.eval x' l = true then (1 : ℝ) else 0).sum) =
        (L.map fun q =>
          ((Finset.univ.filter (fun j' : Fin n => avoids j' q.2 = true)).card : ℝ) *
            (q.1 * if ∀ l ∈ q.2, Literal.eval x' l = true then 1 else 0)).sum := by
      intro L
      induction L with
      | nil => simp
      | cons q tl ih =>
        simp only [List.filter_cons, List.map_cons, List.sum_cons]
        have hhead : ∀ j' : Fin n,
            (((if avoids j' q.2 = true then q :: tl.filter (fun r => avoids j' r.2)
              else tl.filter (fun r => avoids j' r.2)).map fun r =>
              r.1 * if ∀ l ∈ r.2, Literal.eval x' l = true then (1 : ℝ) else 0).sum) =
            (if avoids j' q.2 = true then
              q.1 * if ∀ l ∈ q.2, Literal.eval x' l = true then (1 : ℝ) else 0 else 0) +
            ((tl.filter (fun r => avoids j' r.2)).map fun r =>
              r.1 * if ∀ l ∈ r.2, Literal.eval x' l = true then (1 : ℝ) else 0).sum := by
          intro j'
          by_cases ha : avoids j' q.2 = true <;> simp [ha]
        simp_rw [hhead]
        rw [Finset.sum_add_distrib, ih, Finset.sum_ite, Finset.sum_const_zero, add_zero,
          Finset.sum_const, nsmul_eq_mul]
    have hcard_avoids : ∀ q ∈ π'.junta.terms,
        (14 / 15 : ℝ) * (n : ℝ) ≤
          ((Finset.univ.filter (fun j' : Fin n => avoids j' q.2 = true)).card : ℝ) := by
      intro q hq
      have hcard_nodes := (π'.termProps q hq).2.2.2.2.2
      let bad : Finset (Fin n) := Finset.univ.filter (fun j' : Fin n => avoids j' q.2 = false)
      have hbad_sub : bad ⊆ (termNodes q.2).image (fun u => ⟨u.2.val / n, by
          have := u.2.isLt; exact Nat.div_lt_of_lt_mul this⟩) := by
        intro j' hj'
        have hf := (Finset.mem_filter.mp hj').2
        simp only [avoids, decide_eq_false_iff_not, not_forall, Classical.not_not] at hf
        rcases hf with ⟨u, hu, _, hdiv⟩
        exact Finset.mem_image.mpr ⟨u, hu, Fin.ext hdiv⟩
      have hbad_le : bad.card ≤ π'.maxNodes :=
        le_trans (Finset.card_le_card hbad_sub) (le_trans Finset.card_image_le hcard_nodes)
      have hcompl :
          (Finset.univ.filter (fun j' : Fin n => avoids j' q.2 = true)).card + bad.card = n := by
        have h := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin n))) (p := fun j' => avoids j' q.2 = true)
        simpa [bad] using h
      have hnat : 14 * n ≤ 15 * (Finset.univ.filter (fun j' : Fin n => avoids j' q.2 =
        true)).card := by
        omega
      have hreal : (14 : ℝ) * (n : ℝ) ≤
          15 * ((Finset.univ.filter (fun j' : Fin n => avoids j' q.2 = true)).card : ℝ) := by
        exact_mod_cast hnat
      linarith
    have hterm_ge : ∀ L : List (ℝ × List (Literal (SoDVar (n * n)))),
        (∀ q ∈ L, q ∈ π'.junta.terms) →
        (14 / 15 : ℝ) * (n : ℝ) * (L.map fun q =>
          q.1 * if ∀ l ∈ q.2, Literal.eval x' l = true then (1 : ℝ) else 0).sum ≤
        (L.map fun q =>
          ((Finset.univ.filter (fun j' : Fin n => avoids j' q.2 = true)).card : ℝ) *
            (q.1 * if ∀ l ∈ q.2, Literal.eval x' l = true then 1 else 0)).sum := by
      intro L hL
      induction L with
      | nil => simp
      | cons q tl ih =>
        simp only [List.map_cons, List.sum_cons, mul_add]
        have hq := hL q List.mem_cons_self
        have hqnn : 0 ≤ q.1 * if ∀ l ∈ q.2, Literal.eval x' l = true then (1 : ℝ) else 0 := by
          have := π'.junta.nonneg q hq
          split_ifs <;> linarith
        have h1 := mul_le_mul_of_nonneg_right (hcard_avoids q hq) hqnn
        have h2 := ih (fun r hr => hL r (List.mem_cons_of_mem q hr))
        linarith
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    dsimp only [Jsub]
    rw [hswap π'.junta.terms]
    have hge_J := hterm_ge π'.junta.terms (fun _ h => h)
    have hev_eq : π'.junta.eval x' =
        (π'.junta.terms.map fun q =>
          q.1 * if ∀ l ∈ q.2, Literal.eval x' l = true then (1 : ℝ) else 0).sum := by
      simp only [ConicalJunta.eval_eq_sum]
      congr 1
      refine List.map_congr_left fun q _ => ?_
      congr 1
      exact ite_real_congr_iff Iff.rfl 1 0
    rw [hev_eq]
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have hex_j' : ∃ j' : Fin n, (14 / 15 : ℝ) * (1 + π'.junta.eval x') ≤ 1 + Jsub j' x' := by
    by_contra hall
    push Not at hall
    have hlt_sum : (∑ j' : Fin n, (1 + Jsub j' x')) <
        ∑ _j' : Fin n, (14 / 15 : ℝ) * (1 + π'.junta.eval x') :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun j' _ => hall j')
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt_sum
    linarith
  rcases hex_j' with ⟨j', hj'⟩
  refine ⟨j', redirectSinks_stageInput hn2 hs hx ρ xb j', fun ρ' xb' => ?_⟩
  let x1 := redirectSinks n s j x' j'
  let x2 := embedSubgrid n ⟨s.val + 1, hs⟩ j' x1 (randSoPLInput n ρ' xb')
  -- `Jsub j' x' = Jsub j' x1 = Jsub j' x2 ≤ π'.junta.eval x2`.
  have hJ_eq1 : Jsub j' x' = Jsub j' x1 := by
    unfold Jsub
    congr 1
    refine List.map_congr_left fun q hq => ?_
    congr 1
    exact ite_real_congr_iff (hterms_eq q (List.mem_filter.mp hq).1 j') 1 0
  have hJ_eq2 : Jsub j' x1 = Jsub j' x2 := by
    unfold Jsub
    congr 1
    refine List.map_congr_left fun q hq => ?_
    have hav : avoids j' q.2 = true := (List.mem_filter.mp hq).2
    have hnav : ∀ u ∈ termNodes q.2, ¬ (u.1.val / n = s.val + 1 ∧ u.2.val / n = j'.val) :=
      of_decide_eq_true hav
    have hagree : ∀ l ∈ q.2, x2 l.1 = x1 l.1 := by
      intro l hl
      have hu : ¬ (l.1.1.1.val / n = s.val + 1 ∧ l.1.1.2.val / n = j'.val) :=
        hnav l.1.1 (mem_termNodes_iff.mpr ⟨l, hl, rfl⟩)
      simp [x2, embedSubgrid, hu]
    have hiff : (∀ l ∈ q.2, Literal.eval x1 l = true) ↔ (∀ l ∈ q.2, Literal.eval x2 l = true) := by
      constructor <;> intro h l hl
      · have := h l hl; simp only [Literal.eval, hagree l hl] at this ⊢; exact this
      · have := h l hl; simp only [Literal.eval, hagree l hl] at this; exact this
    congr 1
    exact ite_real_congr_iff hiff 1 0
  have hJ_le : Jsub j' x2 ≤ π'.junta.eval x2 := by
    have hpart := sum_filter_not_add_filter π'.junta.terms (fun q => avoids j' q.2)
      (fun q => q.1 * if ∀ l ∈ q.2, Literal.eval x2 l = true then (1 : ℝ) else 0)
    have hnn : 0 ≤ ((π'.junta.terms.filter (fun q => !avoids j' q.2)).map fun q =>
        q.1 * if ∀ l ∈ q.2, Literal.eval x2 l = true then (1 : ℝ) else 0).sum := by
      refine List.sum_nonneg ?_
      intro r hr
      rcases List.mem_map.mp hr with ⟨q, hq, rfl⟩
      have hqnn := π'.junta.nonneg q (List.mem_filter.mp hq).1
      split_ifs <;> linarith
    have hev_eq : π'.junta.eval x2 =
        (π'.junta.terms.map fun q =>
          q.1 * if ∀ l ∈ q.2, Literal.eval x2 l = true then (1 : ℝ) else 0).sum := by
      simp only [ConicalJunta.eval_eq_sum]
      congr 1
      refine List.map_congr_left fun q _ => ?_
      congr 1
      exact ite_real_congr_iff Iff.rfl 1 0
    rw [hev_eq]
    dsimp only [Jsub]
    linarith
  linarith

/-! ## `n`-stage induction, Lemma 3 (`lem:sa-lb`), and Theorem 1 (`thm:res-sa`) -/

/-- Iterative `n`-stage evaluation lower bound: every low-degree real SA refutation of
`sodCNF (n * n)` attains `1 + J(x) ≥ (7 / 5)^n` on some Boolean assignment `x`
(`main.tex:862-952`). -/
public theorem lemma_sa_lb_eval {n d : ℕ} [NeZero n] (hn2 : 2 ≤ n)
    (π : SARefutation (sodCNF (n * n))) (hd : π.HasDegree d)
    (hd_clean : 30 * d ≤ n)
    (hd_apx :
      let D := (max d (2 * d * ptrBits (n * n)) + 1) * ptrBits n
      1536 * D ^ 2 + 16 * D + 4 < n) :
    ∃ x : SoDVar (n * n) → Bool, (7 / 5 : ℝ) ^ n ≤ 1 + π.junta.eval x := by
  obtain ⟨π', hdeg', hnodes', hjle⟩ := preprocessSA hn2 π hd
  have hD_le : (π'.deg + 1) * ptrBits n ≤ (max d (2 * d * ptrBits (n * n)) + 1) * ptrBits n :=
    Nat.mul_le_mul_right _ (Nat.add_le_add_right hdeg' 1)
  have hdeg_small :
      1536 * ((π'.deg + 1) * ptrBits n) ^ 2 + 16 * ((π'.deg + 1) * ptrBits n) + 4 < n := by
    dsimp only at hd_apx
    have hsq : ((π'.deg + 1) * ptrBits n) ^ 2 ≤
        ((max d (2 * d * ptrBits (n * n)) + 1) * ptrBits n) ^ 2 :=
      Nat.pow_le_pow_left hD_le 2
    omega
  have hnodes_small : 15 * π'.maxNodes ≤ n := by omega
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  -- Induction on stage `s < n` producing `(j, x)` satisfying `StageInput` and lower bound
  -- `(7/5)^s`.
  have hstages : ∀ (s : ℕ) (hs : s < n),
      ∃ (j : Fin n) (x : SoDVar (n * n) → Bool),
        StageInput n ⟨s, hs⟩ j x ∧
        ∀ (ρ : RowPerms n) (xb : BitString (n - 1)),
          (7 / 5 : ℝ) ^ s ≤
            1 + π'.junta.eval (embedSubgrid n ⟨s, hs⟩ j x (randSoPLInput n ρ xb)) := by
    intro s
    induction s with
    | zero =>
      intro hs
      refine ⟨⟨0, hn⟩, fun _ => false, ?_, fun ρ xb => ?_⟩
      · exact {
          allBitValid := fun _ => by rw [decodeNat_all_false]; exact Nat.zero_le _
          rowsGeNull := fun _ _ _ => rfl
          initCol := fun _ => rfl
          srcActive := fun h => by dsimp only at h; omega
          noInternalSink := fun _ _ _ _ h => by dsimp only at h; omega
          boundaryPointsToCorner := fun _ _ h => by dsimp only at h; omega
        }
      · simp only [pow_zero]
        have := π'.junta.eval_nonneg (embedSubgrid n ⟨0, hs⟩ ⟨0, hn⟩ (fun _ => false)
          (randSoPLInput n ρ xb))
        linarith
    | succ s ih =>
      intro hs
      obtain ⟨j, x, hx, hge⟩ := ih (by omega)
      have hLpos : (0 : ℝ) < (7 / 5 : ℝ) ^ s := by positivity
      obtain ⟨ρ, xb, hstep⟩ := stage_step π' hx hLpos hge hdeg_small
      obtain ⟨j', hx', hclean⟩ := claim_cleanup hn2 π' hs hx ρ xb hnodes_small
      refine ⟨j', redirectSinks n ⟨s, by omega⟩ j
        (embedSubgrid n ⟨s, by omega⟩ j x (randSoPLInput n ρ xb)) j', hx', fun ρ' xb' => ?_⟩
      have h1 := hclean ρ' xb'
      have h2 : (14 / 15 : ℝ) * ((3 / 2 : ℝ) * (7 / 5 : ℝ) ^ s) = (7 / 5 : ℝ) ^ (s + 1) := by
        rw [pow_succ]; ring
      nlinarith
  -- Run the final stage `s = n - 1` (no clean-up needed: `(3/2) * (7/5)^(n-1) ≥ (7/5)^n`).
  obtain ⟨j, x, hx, hge⟩ := hstages (n - 1) (by omega)
  have hLpos : (0 : ℝ) < (7 / 5 : ℝ) ^ (n - 1) := by positivity
  obtain ⟨ρ, xb, hstep⟩ := stage_step π' hx hLpos hge hdeg_small
  let x_final := embedSubgrid n ⟨n - 1, by omega⟩ j x (randSoPLInput n ρ xb)
  refine ⟨x_final, ?_⟩
  have hpow : (7 / 5 : ℝ) ^ n = (7 / 5 : ℝ) * (7 / 5 : ℝ) ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ, mul_comm]
  have h1 := hjle x_final
  nlinarith

/-- **Lemma 3 (`lem:sa-lb`, `main.tex:857-859`)**: Any low-degree real Sherali–Adams refutation of
`sodCNF (n * n)` requires coefficients of magnitude `exp(Ω(n))`. -/
public theorem lemma_sa_lb {n d : ℕ} [NeZero n] (hn2 : 2 ≤ n)
    {B : ℝ} (π : SARefutation (sodCNF (n * n))) (hd : π.HasDegree d) (hB : π.HasCoeffBound B)
    (hd_clean : 30 * d ≤ n)
    (hd_apx :
      let D := (max d (2 * d * ptrBits (n * n)) + 1) * ptrBits n
      1536 * D ^ 2 + 16 * D + 4 < n) :
    (7 / 5 : ℝ) ^ n ≤
      ((sodCNF (n * n)).length : ℝ) * ((Fintype.card (SoDVar (n * n)) + 1 : ℝ) ^ d) * B := by
  have : NeZero (n * n) := ⟨by have := NeZero.ne n; positivity⟩
  obtain ⟨x, hx⟩ := lemma_sa_lb_eval hn2 π hd hd_clean hd_apx
  exact le_trans hx (sa_rhs_le_of_hasCoeffBound π hd hB x)

/-- **Theorem 1 (`thm:res-sa`, `main.tex:289-292`)**: The constant-width (width-3) family of
unsatisfiable CNFs `sparseSoDCNF (n * n)` admits a linear-size width-3 Resolution refutation,
yet every low-degree real Sherali–Adams refutation requires coefficients of magnitude
`exp(Ω(n))`. -/
public theorem theorem_res_vs_sa (n : ℕ) [NeZero n] (hn2 : 2 ≤ n) :
    let N := n * n
    have : NeZero N := ⟨by have := NeZero.ne n; positivity⟩
    (∀ c ∈ sparseSoDCNF N, c.length ≤ 3) ∧
    Fintype.card (SparseSoDVar N) ≤ 4 * N ^ 3 ∧
    (sparseSoDCNF N).length ≤ 1 + N + 4 * N ^ 3 ∧
    (sparseSoDCNF N).RefutableInWidth 3 ∧
    (∀ (d : ℕ) (B : ℝ) (π : SARefutation (sparseSoDCNF N)),
      π.HasDegree d → π.HasCoeffBound B →
      let d' := (d + 2) * ptrBits N
      let D := (max d' (2 * d' * ptrBits N) + 1) * ptrBits n
      30 * d' ≤ n → 1536 * D ^ 2 + 16 * D + 4 < n →
      (7 / 5 : ℝ) ^ n ≤
        ((sparseSoDCNF N).length : ℝ) * ((Fintype.card (SparseSoDVar N) + 1 : ℝ) ^ d) * B) := by
  intro N
  have : NeZero N := ⟨by have := NeZero.ne n; positivity⟩
  refine ⟨fun c hc => sparseSoDCNF_width_le N hc, card_sparseSoDVar_le N,
    length_sparseSoDCNF_le N, sparseSoDCNF_refutableInWidth_three N, ?_⟩
  intro d B π hd hB d' D hclean hapx
  obtain ⟨π', hd', heval⟩ := sa_pullback_sparseSoDCNF π hd
  have hdeq : d * ptrBits N + 2 * ptrBits N = d' := by dsimp only [d']; ring
  rw [hdeq] at hd'
  obtain ⟨x, hx⟩ := lemma_sa_lb_eval hn2 π' hd' hclean hapx
  rw [heval x] at hx
  exact le_trans hx (sa_rhs_le_of_hasCoeffBound π hd hB (embedSoDToSparse x))

end

end Papers.arxiv_2205_02168
