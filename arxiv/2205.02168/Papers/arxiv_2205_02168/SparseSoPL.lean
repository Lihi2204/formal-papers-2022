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

public import CslibFrontier.Logics.Propositional.Algebraic.Boolean
public import CslibFrontier.Logics.Propositional.Algebraic.CNF.Boolean
public import CslibFrontier.Logics.Propositional.Algebraic.Nullstellensatz.Proof
public import CslibFrontier.Logics.Propositional.CNF
public import Papers.arxiv_2205_02168.AlgebraicCharBase
public import Papers.arxiv_2205_02168.CharacterisationsRevRes
public import Papers.arxiv_2205_02168.Defs
public import Papers.arxiv_2205_02168.GridCNFs
public import Papers.arxiv_2205_02168.NullstellensatzDesign
public import Papers.arxiv_2205_02168.ProofSystems

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Sparse Constant-Width `SoPL_G` (Section 4.3, `main.tex:794-802`)

Constructs the bounded-degree layered DAG `G` modeling the `[n] × [n]` grid of `SoPL_n` using
depth-`⌈log₂ n⌉` binary successor trees `S_u` and predecessor trees `P_v` with identified leaves,
and defines the constant-width (`≤ 8`) unsatisfiable CNF family `sparseSoPLCNF n`:
- `sparseSoPLCNF_width_le`: every clause of `sparseSoPLCNF n` has width at most `8`.
- `sparseSoPLCNF_revres_upper_bound`: constant-width (`≤ 40`), polynomial-size `RevRes`
  refutation of `sparseSoPLCNF n` (via `theorem_sopl_to_revres`).
- `sparseSoPLCNF_fns_pullback` and `sparseSoPLCNF_eps_ns_pullback`: `O(log n)`-degree pullback of
  both `F`-NS refutations (over any field `F`) and `ε`-NS refutations (over `ℝ`) from
  `sparseSoPLCNF n` to `soplCNF n`.
-/

namespace Papers.arxiv_2205_02168

open Cslib Cslib.Logic.PL

public section

/-! ## Bounded-degree layered DAG `G` for `SoPL_G` (`main.tex:798-800`) -/

/-- Tree depth `b = max 1 ⌈log₂ n⌉` of the binary successor/predecessor trees in `G`. -/
@[expose] public def soplDagBits (n : ℕ) : ℕ :=
  max 1 (Nat.clog 2 n)

public theorem soplDagBits_eq_max (n : ℕ) : soplDagBits n = max 1 (Nat.clog 2 n) := rfl

public theorem soplDagBits_pos (n : ℕ) : 0 < soplDagBits n := by
  unfold soplDagBits; omega

public theorem le_two_pow_soplDagBits (n : ℕ) : n ≤ 2 ^ soplDagBits n := by
  unfold soplDagBits
  exact le_trans (Nat.le_pow_clog (by decide) n)
    (Nat.pow_le_pow_right (by decide) (le_max_right _ _))

public theorem two_pow_soplDagBits_le (n : ℕ) [NeZero n] : 2 ^ soplDagBits n ≤ 2 * n := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  unfold soplDagBits
  by_cases h1 : n = 1
  · subst h1; decide
  · have hgt : 1 < n := by omega
    have hpos : 0 < Nat.clog 2 n := Nat.clog_pos (by decide) hgt
    rw [max_eq_right hpos]
    have hlt : 2 ^ (Nat.clog 2 n - 1) < n := by
      by_contra hle; push Not at hle
      have hc := (Nat.clog_le_iff_le_pow (by decide)).mpr hle
      omega
    have hpow : 2 ^ Nat.clog 2 n = 2 * 2 ^ (Nat.clog 2 n - 1) := by
      conv_lhs => rw [show Nat.clog 2 n = (Nat.clog 2 n - 1) + 1 by omega, pow_succ]
      ring
    omega

public theorem soplDagBits_le_ptrBits (n : ℕ) [NeZero n] : soplDagBits n ≤ ptrBits n := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  simp only [soplDagBits, ptrBits_eq_clog]
  exact max_le (Nat.clog_pos (by decide) (by omega)) (Nat.clog_mono_right 2 (Nat.le_succ n))

/-- Number of layers in the layered DAG `G`: `(n - 1) * (2 * b) + 1`. -/
@[expose] public def dagRows (n : ℕ) : ℕ :=
  (n - 1) * (2 * soplDagBits n) + 1

public theorem dagRows_eq_mul_add (n : ℕ) :
    dagRows n = (n - 1) * (2 * soplDagBits n) + 1 := rfl

public instance instNeZeroDagRows (n : ℕ) : NeZero (dagRows n) :=
  ⟨by unfold dagRows; omega⟩

/-- Number of columns per layer in `G`: `n * 2^b`. -/
@[expose] public def dagCols (n : ℕ) : ℕ :=
  n * 2 ^ soplDagBits n

public instance instNeZeroDagCols (n : ℕ) [NeZero n] : NeZero (dagCols n) :=
  ⟨by unfold dagCols; have := NeZero.ne n; positivity⟩

/-- Square grid dimension `max (dagRows n) (dagCols n)` hosting `G`. -/
@[expose] public def dagGridDim (n : ℕ) : ℕ :=
  max (dagRows n) (dagCols n)

public instance instNeZeroDagGridDim (n : ℕ) : NeZero (dagGridDim n) :=
  ⟨by unfold dagGridDim dagRows; omega⟩

/-- Pack `(a, m) ∈ Fin n × Fin (2^b)` into a column index in `Fin (dagCols n)`. -/
@[expose] public def dagColOf {n : ℕ} (a : Fin n) (m : ℕ) (hm : m < 2 ^ soplDagBits n) :
    Fin (dagCols n) :=
  ⟨a.val * 2 ^ soplDagBits n + m, by
    unfold dagCols
    have ha : a.val + 1 ≤ n := a.isLt
    have hpos : 0 < 2 ^ soplDagBits n := Nat.two_pow_pos _
    calc a.val * 2 ^ soplDagBits n + m
        < a.val * 2 ^ soplDagBits n + 2 ^ soplDagBits n := Nat.add_lt_add_left hm _
      _ = (a.val + 1) * 2 ^ soplDagBits n := by ring
      _ ≤ n * 2 ^ soplDagBits n := Nat.mul_le_mul_right _ ha⟩

public theorem dagColOf_val {n : ℕ} (a : Fin n) (m : ℕ) (hm : m < 2 ^ soplDagBits n) :
    (dagColOf a m hm).val = a.val * 2 ^ soplDagBits n + m := rfl

public theorem dagColOf_eq_mk {n : ℕ} (a : Fin n) (m : ℕ) (hm : m < 2 ^ soplDagBits n) :
    dagColOf a m hm = ⟨a.val * 2 ^ soplDagBits n + m, by
      have ha : a.val + 1 ≤ n := a.isLt
      calc a.val * 2 ^ soplDagBits n + m
          < a.val * 2 ^ soplDagBits n + 2 ^ soplDagBits n := Nat.add_lt_add_left hm _
        _ = (a.val + 1) * 2 ^ soplDagBits n := by ring
        _ ≤ n * 2 ^ soplDagBits n := Nat.mul_le_mul_right _ ha⟩ := rfl

/-- Unpack the macro-index `a = c / 2^b : Fin n` from a column `c : Fin (dagCols n)`. -/
@[expose] public def dagColA {n : ℕ} (c : Fin (dagCols n)) : Fin n :=
  ⟨c.val / 2 ^ soplDagBits n, by
    have hc : c.val < n * 2 ^ soplDagBits n := c.isLt
    exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩

public theorem dagColA_val {n : ℕ} (c : Fin (dagCols n)) :
    (dagColA c).val = c.val / 2 ^ soplDagBits n := rfl

public theorem dagColA_eq_mk {n : ℕ} (c : Fin (dagCols n)) :
    dagColA c = ⟨c.val / 2 ^ soplDagBits n,
      Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact c.isLt)⟩ := rfl

/-- Unpack the tree-offset `m = c % 2^b < 2^b` from a column `c : Fin (dagCols n)`. -/
@[expose] public def dagColM {n : ℕ} (c : Fin (dagCols n)) : ℕ :=
  c.val % 2 ^ soplDagBits n

public theorem dagColM_eq_mod {n : ℕ} (c : Fin (dagCols n)) :
    dagColM c = c.val % 2 ^ soplDagBits n := rfl

private theorem dagColA_dagColOf {n : ℕ} (a : Fin n) (m : ℕ) (hm : m < 2 ^ soplDagBits n) :
    dagColA (dagColOf a m hm) = a := by
  ext
  unfold dagColA dagColOf
  dsimp only
  rw [mul_comm a.val (2 ^ soplDagBits n), Nat.mul_add_div (Nat.two_pow_pos _),
    Nat.div_eq_of_lt hm, add_zero]

private theorem dagColM_dagColOf {n : ℕ} (a : Fin n) (m : ℕ) (hm : m < 2 ^ soplDagBits n) :
    dagColM (dagColOf a m hm) = m := by
  unfold dagColM dagColOf
  dsimp only
  rw [mul_comm a.val (2 ^ soplDagBits n), Nat.mul_add_mod, Nat.mod_eq_of_lt hm]

private theorem dagColOf_eta {n : ℕ} (c : Fin (dagCols n)) :
    dagColOf (dagColA c) (dagColM c) (Nat.mod_lt _ (Nat.two_pow_pos _)) = c := by
  ext
  unfold dagColOf dagColA dagColM
  dsimp only
  have h := Nat.div_add_mod c.val (2 ^ soplDagBits n)
  rw [mul_comm]; exact h

/-- Static out-neighbor `dir ∈ {0, 1}` of node `u = (r, c)` on layer `r + 1` in the DAG `G`. -/
@[expose] public def dagSuccTarget (n : ℕ) (u : Fin (dagRows n) × Fin (dagCols n))
    (dir : Fin 2) : Option (Fin (dagCols n)) :=
  let b := soplDagBits n
  if _hr : u.1.val + 1 < dagRows n then
    let off := u.1.val % (2 * b)
    let a := dagColA u.2
    let m := dagColM u.2
    if h1 : off + 1 < b then
      if hm : m < 2 ^ off then
        have hlt : m + dir.val * 2 ^ off < 2 ^ b := by
          have hstep : m + dir.val * 2 ^ off < 2 ^ (off + 1) := by
            have hd := dir.isLt; rw [pow_succ]; nlinarith
          exact lt_of_lt_of_le hstep (Nat.pow_le_pow_right (by decide) (by omega))
        some (dagColOf a (m + dir.val * 2 ^ off) hlt)
      else none
    else if h2 : off + 1 = b then
      if hm : m < 2 ^ off then
        let kVal := m + dir.val * 2 ^ off
        if hk : kVal < n then
          some (dagColOf ⟨kVal, hk⟩ a.val (lt_of_lt_of_le a.isLt (le_two_pow_soplDagBits n)))
        else none
      else none
    else
      let s := off - b
      let valid : Prop := if s = 0 then m < n else m < 2 ^ (b - s)
      if _hvalid : dir.val = 0 ∧ valid then
        have hlt : m / 2 < 2 ^ b :=
          lt_of_le_of_lt (Nat.div_le_self m 2) (Nat.mod_lt _ (Nat.two_pow_pos _))
        some (dagColOf a (m / 2) hlt)
      else none
  else none

public theorem dagSuccTarget_eq_dite (n : ℕ) (u : Fin (dagRows n) × Fin (dagCols n))
    (dir : Fin 2) :
    dagSuccTarget n u dir =
      let b := soplDagBits n
      if _hr : u.1.val + 1 < dagRows n then
        let off := u.1.val % (2 * b)
        let a := dagColA u.2
        let m := dagColM u.2
        if h1 : off + 1 < b then
          if hm : m < 2 ^ off then
            some (dagColOf a (m + dir.val * 2 ^ off) (by
              have hstep : m + dir.val * 2 ^ off < 2 ^ (off + 1) := by
                have hd := dir.isLt; rw [pow_succ]; nlinarith
              exact lt_of_lt_of_le hstep (Nat.pow_le_pow_right (by decide) (by omega))))
          else none
        else if h2 : off + 1 = b then
          if hm : m < 2 ^ off then
            let kVal := m + dir.val * 2 ^ off
            if hk : kVal < n then
              some (dagColOf ⟨kVal, hk⟩ a.val (lt_of_lt_of_le a.isLt (le_two_pow_soplDagBits n)))
            else none
          else none
        else
          let s := off - b
          let valid : Prop := if s = 0 then m < n else m < 2 ^ (b - s)
          if _hvalid : dir.val = 0 ∧ valid then
            some (dagColOf a (m / 2)
              (lt_of_le_of_lt (Nat.div_le_self m 2) (Nat.mod_lt _ (Nat.two_pow_pos _))))
          else none
      else none := rfl

/-- Static in-neighbor `dir ∈ {0, 1}` of node `v = (r', c')` on layer `r' - 1` in the DAG `G`. -/
@[expose] public def dagPredTarget (n : ℕ) (v : Fin (dagRows n) × Fin (dagCols n))
    (dir : Fin 2) : Option (Fin (dagCols n)) :=
  let b := soplDagBits n
  if _hr : 0 < v.1.val then
    let off := (v.1.val - 1) % (2 * b)
    let a := dagColA v.2
    let m := dagColM v.2
    if h1 : off + 1 < b then
      if _hm : dir.val = 0 ∧ m < 2 ^ (off + 1) then
        have hlt : m % 2 ^ off < 2 ^ b :=
          lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
            (Nat.pow_le_pow_right (by decide) (by omega))
        some (dagColOf a (m % 2 ^ off) hlt)
      else none
    else if h2 : off + 1 = b then
      if hm : dir.val = 0 ∧ m < n then
        have hlt : a.val % 2 ^ off < 2 ^ b :=
          lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
            (Nat.pow_le_pow_right (by decide) (by omega))
        some (dagColOf ⟨m, hm.2⟩ (a.val % 2 ^ off) hlt)
      else none
    else
      let s := off - b
      let q := 2 * m + dir.val
      let validQ : Prop := if s = 0 then q < n else q < 2 ^ (b - s)
      if _hq : m < 2 ^ (b - (s + 1)) ∧ validQ then
        have hlt : q < 2 ^ b := by
          by_cases hs0 : s = 0
          · have hqn : q < n := by simpa [validQ, hs0] using _hq.2
            exact lt_of_lt_of_le hqn (le_two_pow_soplDagBits n)
          · have hqb : q < 2 ^ (b - s) := by simpa [validQ, hs0] using _hq.2
            exact lt_of_lt_of_le hqb (Nat.pow_le_pow_right (by decide) (Nat.sub_le b s))
        some (dagColOf a q hlt)
      else none
  else none

public theorem dagPredTarget_q_lt {n b s q : ℕ} (hb : b = soplDagBits n)
    (h : if s = 0 then q < n else q < 2 ^ (b - s)) :
    q < 2 ^ soplDagBits n := by
  subst hb
  by_cases hs0 : s = 0
  · exact lt_of_lt_of_le (by simpa [hs0] using h) (le_two_pow_soplDagBits n)
  · exact lt_of_lt_of_le (by simpa [hs0] using h)
      (Nat.pow_le_pow_right (Nat.le_succ 1) (Nat.sub_le _ s))

public theorem dagPredTarget_eq_dite (n : ℕ) (v : Fin (dagRows n) × Fin (dagCols n))
    (dir : Fin 2) :
    dagPredTarget n v dir =
      if _hr : 0 < v.1.val then
        if h1 : (v.1.val - 1) % (2 * soplDagBits n) + 1 < soplDagBits n then
          if _hm : dir.val = 0 ∧ dagColM v.2 < 2 ^ ((v.1.val - 1) % (2 * soplDagBits n) + 1) then
            some (dagColOf (dagColA v.2) (dagColM v.2 % 2 ^ ((v.1.val - 1) % (2 * soplDagBits n)))
              (lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
                (Nat.pow_le_pow_right (Nat.le_succ 1) (Nat.le_of_lt (Nat.lt_of_succ_lt h1)))))
          else none
        else if h2 : (v.1.val - 1) % (2 * soplDagBits n) + 1 = soplDagBits n then
          if hm : dir.val = 0 ∧ dagColM v.2 < n then
            some (dagColOf ⟨dagColM v.2, hm.2⟩
              ((dagColA v.2).val % 2 ^ ((v.1.val - 1) % (2 * soplDagBits n)))
              (lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
                (Nat.pow_le_pow_right (Nat.le_succ 1)
                  (Nat.le_of_lt (lt_of_lt_of_eq (Nat.lt_succ_self _) h2)))))
          else none
        else
          if hq : dagColM v.2 <
                2 ^ (soplDagBits n - (((v.1.val - 1) % (2 * soplDagBits n) - soplDagBits n) + 1)) ∧
              (if (v.1.val - 1) % (2 * soplDagBits n) - soplDagBits n = 0 then
                2 * dagColM v.2 + dir.val < n
              else
                2 * dagColM v.2 + dir.val <
                  2 ^ (soplDagBits n - ((v.1.val - 1) % (2 * soplDagBits n) - soplDagBits n))) then
            some (dagColOf (dagColA v.2) (2 * dagColM v.2 + dir.val)
              (dagPredTarget_q_lt rfl hq.2))
          else none
      else none := rfl

/-- Input variables of `sparseSoPLCNF n`: 2-bit successor and predecessor choices at each node. -/
public abbrev SparseSoPLVar (n : ℕ) :=
  Bool × (Fin (dagRows n) × Fin (dagCols n)) × Fin 2

/-- Successor 2-bit block accessor at DAG node `u`. -/
@[expose] public def sparseSoPLSuccVar {n : ℕ} (u : Fin (dagRows n) × Fin (dagCols n)) :
    Fin 2 → SparseSoPLVar n :=
  fun t => (false, u, t)

/-- Predecessor 2-bit block accessor at DAG node `u`. -/
@[expose] public def sparseSoPLPredVar {n : ℕ} (u : Fin (dagRows n) × Fin (dagCols n)) :
    Fin 2 → SparseSoPLVar n :=
  fun t => (true, u, t)

/-- Decode the 2-bit successor choice (`none`, `some 0`, or `some 1`) at DAG node `u`. -/
@[expose] public def sparseSoPLSuccDir {n : ℕ} (x : SparseSoPLVar n → Bool)
    (u : Fin (dagRows n) × Fin (dagCols n)) : Option (Fin 2) :=
  decodeOpt 2 (fun t => x (sparseSoPLSuccVar u t))

public theorem sparseSoPLSuccDir_eq_decodeOpt {n : ℕ} (x : SparseSoPLVar n → Bool)
    (u : Fin (dagRows n) × Fin (dagCols n)) :
    sparseSoPLSuccDir x u = decodeOpt 2 (fun t => x (sparseSoPLSuccVar u t)) := rfl

/-- Decode the 2-bit predecessor choice (`none`, `some 0`, or `some 1`) at DAG node `u`. -/
@[expose] public def sparseSoPLPredDir {n : ℕ} (x : SparseSoPLVar n → Bool)
    (u : Fin (dagRows n) × Fin (dagCols n)) : Option (Fin 2) :=
  decodeOpt 2 (fun t => x (sparseSoPLPredVar u t))

public theorem sparseSoPLPredDir_eq_decodeOpt {n : ℕ} (x : SparseSoPLVar n → Bool)
    (u : Fin (dagRows n) × Fin (dagCols n)) :
    sparseSoPLPredDir x u = decodeOpt 2 (fun t => x (sparseSoPLPredVar u t)) := rfl

/-- Resolved successor column of `u` on layer `u.1 + 1`. -/
@[expose] public def sparseSoPLSucc {n : ℕ} (x : SparseSoPLVar n → Bool)
    (u : Fin (dagRows n) × Fin (dagCols n)) : Option (Fin (dagCols n)) :=
  (sparseSoPLSuccDir x u).bind (dagSuccTarget n u)

public theorem sparseSoPLSucc_eq_bind {n : ℕ} (x : SparseSoPLVar n → Bool)
    (u : Fin (dagRows n) × Fin (dagCols n)) :
    sparseSoPLSucc x u = (sparseSoPLSuccDir x u).bind (dagSuccTarget n u) := rfl

/-- Resolved predecessor column of `u` on layer `u.1 - 1`. -/
@[expose] public def sparseSoPLPred {n : ℕ} (x : SparseSoPLVar n → Bool)
    (u : Fin (dagRows n) × Fin (dagCols n)) : Option (Fin (dagCols n)) :=
  (sparseSoPLPredDir x u).bind (dagPredTarget n u)

public theorem sparseSoPLPred_eq_bind {n : ℕ} (x : SparseSoPLVar n → Bool)
    (u : Fin (dagRows n) × Fin (dagCols n)) :
    sparseSoPLPred x u = (sparseSoPLPredDir x u).bind (dagPredTarget n u) := rfl

/-- Active node predicate in `SoPL_G`. -/
@[expose] public def sparseSoPLActive {n : ℕ} (x : SparseSoPLVar n → Bool)
    (u : Fin (dagRows n) × Fin (dagCols n)) : Prop :=
  if h : u.1.val + 1 < dagRows n then
    ∃ c' : Fin (dagCols n), sparseSoPLSucc x u = some c' ∧
      sparseSoPLPred x (⟨u.1.val + 1, h⟩, c') = some u.2
  else
    (sparseSoPLSuccDir x u).isSome

/-- Valid 2-bit block values in `{0, 1, 2, 3}` that do NOT yield a valid `dagSuccTarget` at `u`. -/
@[expose] public def badSuccVals (n : ℕ) (u : Fin (dagRows n) × Fin (dagCols n)) : List ℕ :=
  (List.range 4).filter fun v =>
    if h : 0 < v ∧ v ≤ 2 then
      (dagSuccTarget n u ⟨v - 1, by omega⟩).isNone
    else true

/-- Valid 2-bit block values in `{0, 1, 2, 3}` whose `dagPredTarget` at `v` is NOT `some c`. -/
@[expose] public def badPredVals (n : ℕ) (v : Fin (dagRows n) × Fin (dagCols n))
    (c : Fin (dagCols n)) : List ℕ :=
  (List.range 4).filter fun w =>
    if h : 0 < w ∧ w ≤ 2 then
      decide (dagPredTarget n v ⟨w - 1, by omega⟩ ≠ some c)
    else true

/-- Explicit constant-width (`≤ 8`) CNF encoding `sparseSoPLCNF n` of `SoPL_G` (`main.tex:798-800`).
Every clause involves at most 4 2-bit pointer blocks (`≤ 8` literals). -/
@[expose] public def sparseSoPLCNF (n : ℕ) [NeZero n] : CNF (SparseSoPLVar n) :=
  let hr0 : 0 < dagRows n := Nat.pos_of_ne_zero (NeZero.ne (dagRows n))
  let hc0 : 0 < dagCols n := Nat.pos_of_ne_zero (NeZero.ne (dagCols n))
  let zR : Fin (dagRows n) := ⟨0, hr0⟩
  let zC : Fin (dagCols n) := ⟨0, hc0⟩
  let lastR : Fin (dagRows n) := ⟨dagRows n - 1, Nat.sub_lt hr0 zero_lt_one⟩
  -- 1. Last-row active sink clauses: `s_{(lastR, c)} ∉ {1, 2}`
  let sinkClauses : CNF (SparseSoPLVar n) :=
    (List.finRange (dagCols n)).flatMap fun c =>
      (List.finRange 2).map fun d =>
        blockNeClause (sparseSoPLSuccVar (lastR, c)) (d.val + 1)
  -- 2. Source `(0, 0)` active clauses
  let srcClauses : CNF (SparseSoPLVar n) :=
    if h1 : 1 < dagRows n then
      ((badSuccVals n (zR, zC)).map fun v =>
        blockNeClause (sparseSoPLSuccVar (zR, zC)) v) ++
      ((List.finRange 2).flatMap fun d =>
        match dagSuccTarget n (zR, zC) d with
        | none => []
        | some c' =>
          (badPredVals n (⟨1, h1⟩, c') zC).map fun w =>
            blockNeClause (sparseSoPLSuccVar (zR, zC)) (d.val + 1) ++
            blockNeClause (sparseSoPLPredVar (⟨1, h1⟩, c')) w)
    else
      ([0, 3].map fun v => blockNeClause (sparseSoPLSuccVar (zR, zC)) v)
  -- 3. No proper sink clauses on rows `r + 1 < dagRows n`
  let noSinkClauses : CNF (SparseSoPLVar n) :=
    (List.finRange (dagRows n)).flatMap fun r =>
      if hr : r.val + 1 < dagRows n then
        let r1 : Fin (dagRows n) := ⟨r.val + 1, hr⟩
        (List.finRange (dagCols n)).flatMap fun c =>
          (List.finRange 2).flatMap fun d0 =>
            match dagSuccTarget n (r, c) d0 with
            | none => []
            | some c1 =>
              ((List.finRange 2).filter fun p0 =>
                  decide (dagPredTarget n (r1, c1) p0 = some c)).flatMap fun p0 =>
                let pre : Clause (SparseSoPLVar n) :=
                  blockNeClause (sparseSoPLSuccVar (r, c)) (d0.val + 1) ++
                  blockNeClause (sparseSoPLPredVar (r1, c1)) (p0.val + 1)
                if hr2 : r.val + 2 < dagRows n then
                  let r2 : Fin (dagRows n) := ⟨r.val + 2, hr2⟩
                  ((badSuccVals n (r1, c1)).map fun v =>
                    pre ++ blockNeClause (sparseSoPLSuccVar (r1, c1)) v) ++
                  ((List.finRange 2).flatMap fun d1 =>
                    match dagSuccTarget n (r1, c1) d1 with
                    | none => []
                    | some c2 =>
                      (badPredVals n (r2, c2) c1).map fun w =>
                        pre ++ blockNeClause (sparseSoPLSuccVar (r1, c1)) (d1.val + 1) ++
                        blockNeClause (sparseSoPLPredVar (r2, c2)) w)
                else
                  ([0, 3].map fun v => pre ++ blockNeClause (sparseSoPLSuccVar (r1, c1)) v)
      else []
  sinkClauses ++ srcClauses ++ noSinkClauses

public theorem sparseSoPLCNF_eq_append (n : ℕ) [NeZero n] :
    sparseSoPLCNF n =
      let hr0 : 0 < dagRows n := Nat.pos_of_ne_zero (NeZero.ne (dagRows n))
      let hc0 : 0 < dagCols n := Nat.pos_of_ne_zero (NeZero.ne (dagCols n))
      let zR : Fin (dagRows n) := ⟨0, hr0⟩
      let zC : Fin (dagCols n) := ⟨0, hc0⟩
      let lastR : Fin (dagRows n) := ⟨dagRows n - 1, Nat.sub_lt hr0 zero_lt_one⟩
      let sinkClauses : CNF (SparseSoPLVar n) :=
        (List.finRange (dagCols n)).flatMap fun c =>
          (List.finRange 2).map fun d =>
            blockNeClause (sparseSoPLSuccVar (lastR, c)) (d.val + 1)
      let srcClauses : CNF (SparseSoPLVar n) :=
        if h1 : 1 < dagRows n then
          ((badSuccVals n (zR, zC)).map fun v =>
            blockNeClause (sparseSoPLSuccVar (zR, zC)) v) ++
          ((List.finRange 2).flatMap fun d =>
            match dagSuccTarget n (zR, zC) d with
            | none => []
            | some c' =>
              (badPredVals n (⟨1, h1⟩, c') zC).map fun w =>
                blockNeClause (sparseSoPLSuccVar (zR, zC)) (d.val + 1) ++
                blockNeClause (sparseSoPLPredVar (⟨1, h1⟩, c')) w)
        else
          ([0, 3].map fun v => blockNeClause (sparseSoPLSuccVar (zR, zC)) v)
      let noSinkClauses : CNF (SparseSoPLVar n) :=
        (List.finRange (dagRows n)).flatMap fun r =>
          if hr : r.val + 1 < dagRows n then
            let r1 : Fin (dagRows n) := ⟨r.val + 1, hr⟩
            (List.finRange (dagCols n)).flatMap fun c =>
              (List.finRange 2).flatMap fun d0 =>
                match dagSuccTarget n (r, c) d0 with
                | none => []
                | some c1 =>
                  ((List.finRange 2).filter fun p0 =>
                      decide (dagPredTarget n (r1, c1) p0 = some c)).flatMap fun p0 =>
                    let pre : Clause (SparseSoPLVar n) :=
                      blockNeClause (sparseSoPLSuccVar (r, c)) (d0.val + 1) ++
                      blockNeClause (sparseSoPLPredVar (r1, c1)) (p0.val + 1)
                    if hr2 : r.val + 2 < dagRows n then
                      let r2 : Fin (dagRows n) := ⟨r.val + 2, hr2⟩
                      ((badSuccVals n (r1, c1)).map fun v =>
                        pre ++ blockNeClause (sparseSoPLSuccVar (r1, c1)) v) ++
                      ((List.finRange 2).flatMap fun d1 =>
                        match dagSuccTarget n (r1, c1) d1 with
                        | none => []
                        | some c2 =>
                          (badPredVals n (r2, c2) c1).map fun w =>
                            pre ++ blockNeClause (sparseSoPLSuccVar (r1, c1)) (d1.val + 1) ++
                            blockNeClause (sparseSoPLPredVar (r2, c2)) w)
                    else
                      ([0, 3].map fun v => pre ++ blockNeClause (sparseSoPLSuccVar (r1, c1)) v)
          else []
      sinkClauses ++ srcClauses ++ noSinkClauses := rfl

/-- Every clause of `sparseSoPLCNF n` has constant width at most `8` (`main.tex:800`). -/
public theorem sparseSoPLCNF_width_le (n : ℕ) [NeZero n] {c : Clause (SparseSoPLVar n)}
    (hc : c ∈ sparseSoPLCNF n) : c.length ≤ 8 := by
  unfold sparseSoPLCNF at hc
  simp only [List.mem_append] at hc
  rcases hc with (h1 | h2) | h3
  · simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at h1
    rcases h1 with ⟨_, _, rfl⟩
    simp [length_blockNeClause]
  · split_ifs at h2 with hr1
    · simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_finRange, true_and] at h2
      rcases h2 with ⟨_, _, rfl⟩ | ⟨d, hd⟩
      · simp [length_blockNeClause]
      · cases htg : dagSuccTarget n (⟨0, Nat.pos_of_ne_zero (NeZero.ne (dagRows n))⟩,
            ⟨0, Nat.pos_of_ne_zero (NeZero.ne (dagCols n))⟩) d with
        | none => rw [htg] at hd; simp at hd
        | some c' =>
          rw [htg] at hd
          simp only [List.mem_map] at hd
          rcases hd with ⟨_, _, rfl⟩
          simp [length_blockNeClause]
    · simp only [List.mem_map] at h2
      rcases h2 with ⟨_, _, rfl⟩
      simp [length_blockNeClause]
  · simp only [List.mem_flatMap, List.mem_finRange, true_and] at h3
    rcases h3 with ⟨r, hr⟩
    by_cases hr1 : r.val + 1 < dagRows n
    · rw [dite_eq_left hr1] at hr
      simp only [List.mem_flatMap, List.mem_finRange, true_and] at hr
      rcases hr with ⟨c0, d0, hd0⟩
      cases htg0 : dagSuccTarget n (r, c0) d0 with
      | none => rw [htg0] at hd0; simp at hd0
      | some c1 =>
        rw [htg0] at hd0
        simp only [List.mem_flatMap, List.mem_filter, List.mem_finRange, true_and] at hd0
        rcases hd0 with ⟨p0, _, hp0⟩
        by_cases hr2 : r.val + 2 < dagRows n
        · rw [dite_eq_left hr2] at hp0
          simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_finRange,
            true_and] at hp0
          rcases hp0 with ⟨_, _, rfl⟩ | ⟨d1, hd1⟩
          · simp [length_blockNeClause]
          · cases htg1 : dagSuccTarget n (⟨r.val + 1, hr1⟩, c1) d1 with
            | none => rw [htg1] at hd1; simp at hd1
            | some c2 =>
              rw [htg1] at hd1
              simp only [List.mem_map] at hd1
              rcases hd1 with ⟨_, _, rfl⟩
              simp [length_blockNeClause]
        · rw [dite_eq_right hr2] at hp0
          simp only [List.mem_map] at hp0
          rcases hp0 with ⟨_, _, rfl⟩
          simp [length_blockNeClause]
    · rw [dite_eq_right hr1] at hr
      simp at hr

public theorem card_sparseSoPLVar_le (n : ℕ) [NeZero n] :
    Fintype.card (SparseSoPLVar n) ≤ 16 * n ^ 3 * ptrBits n := by
  have h1 : Fintype.card (SparseSoPLVar n) = 4 * dagRows n * dagCols n := by
    simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]; ring
  rw [h1]
  have hn : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hpb : 1 ≤ ptrBits n := Nat.clog_pos (by decide) (by omega)
  have hsb : soplDagBits n ≤ ptrBits n := soplDagBits_le_ptrBits n
  have hr : dagRows n ≤ 2 * n * ptrBits n := by
    unfold dagRows
    have hmul : (n - 1) * (2 * soplDagBits n) ≤ (n - 1) * (2 * ptrBits n) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 hsb)
    have h2 : (n - 1) * (2 * ptrBits n) + 1 ≤ 2 * n * ptrBits n := by
      have : (n - 1) * (2 * ptrBits n) + 2 * ptrBits n = 2 * n * ptrBits n := by
        cases n with
        | zero => omega
        | succ m => simp; ring
      omega
    omega
  have hc : dagCols n ≤ 2 * n ^ 2 := by
    unfold dagCols
    have hpow := two_pow_soplDagBits_le n
    calc n * 2 ^ soplDagBits n ≤ n * (2 * n) := Nat.mul_le_mul_left n hpow
      _ = 2 * n ^ 2 := by ring
  calc 4 * dagRows n * dagCols n
      ≤ 4 * (2 * n * ptrBits n) * (2 * n ^ 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 4 hr) hc
    _ = 16 * n ^ 3 * ptrBits n := by ring

/-! ## Constant-depth (`≤ 8`) `GridPtrFormulation` and constant-width `RevRes` -/

private theorem eval_blockNeClause_two_false {V : Type*} (var : Fin 2 → V) (x : V → Bool) :
    (blockNeClause var (decodeNat fun t => x (var t))).eval x = false := by
  rw [← Bool.not_eq_true, eval_blockNeClause_iff, not_not, bitOfNat_decodeNat]

private theorem eval_blockNeClause_two_some {V : Type*} (var : Fin 2 → V) (d : Fin 2)
    (x : V → Bool) (h : decodeOpt 2 (fun t => x (var t)) = some d) :
    (blockNeClause var (d.val + 1)).eval x = false := by
  rw [← Bool.not_eq_true, eval_blockNeClause_iff, not_not]
  have hdec : decodeNat (fun t => x (var t)) = d.val + 1 := (decodeOpt_eq_some_iff _ d).mp h
  rw [← hdec, bitOfNat_decodeNat]

private theorem append_eval_false {V : Type*} {c₁ c₂ : Clause V} {x : V → Bool}
    (h1 : c₁.eval x = false) (h2 : c₂.eval x = false) : (c₁ ++ c₂).eval x = false := by
  rw [← Bool.not_eq_true, Clause.eval_eq_true_iff]
  rintro ⟨l, hl, hxl⟩
  rcases List.mem_append.mp hl with hl1 | hl2
  · have ht : c₁.eval x = true := (Clause.eval_eq_true_iff x c₁).mpr ⟨l, hl1, hxl⟩
    rw [h1] at ht; exact Bool.false_ne_true ht
  · have ht : c₂.eval x = true := (Clause.eval_eq_true_iff x c₂).mpr ⟨l, hl2, hxl⟩
    rw [h2] at ht; exact Bool.false_ne_true ht

private theorem decodeNat_mem_badSuccVals {n : ℕ} (u : Fin (dagRows n) × Fin (dagCols n))
    (b : Fin 2 → Bool) (hnone : (decodeOpt 2 b).bind (dagSuccTarget n u) = none) :
    decodeNat b ∈ badSuccVals n u := by
  unfold badSuccVals
  rw [List.mem_filter, List.mem_range]
  refine ⟨by have := decodeNat_lt b; omega, ?_⟩
  split_ifs with h
  · have hsome : decodeOpt 2 b = some ⟨decodeNat b - 1, by omega⟩ := by
      rw [decodeOpt_eq_some_iff]; dsimp; omega
    rw [hsome, Option.bind_some] at hnone
    simp [hnone]
  · rfl

private theorem decodeNat_mem_badPredVals {n : ℕ} (v : Fin (dagRows n) × Fin (dagCols n))
    (c : Fin (dagCols n)) (b : Fin 2 → Bool)
    (hne : (decodeOpt 2 b).bind (dagPredTarget n v) ≠ some c) :
    decodeNat b ∈ badPredVals n v c := by
  unfold badPredVals
  rw [List.mem_filter, List.mem_range]
  refine ⟨by have := decodeNat_lt b; omega, ?_⟩
  split_ifs with h
  · have hsome : decodeOpt 2 b = some ⟨decodeNat b - 1, by omega⟩ := by
      rw [decodeOpt_eq_some_iff]; dsimp; omega
    rw [hsome, Option.bind_some] at hne
    exact decide_eq_true hne
  · rfl

private theorem decodeNat_mem_03 {b : Fin 2 → Bool} (hnone : decodeOpt 2 b = none) :
    decodeNat b ∈ [0, 3] := by
  have hlt : decodeNat b < 4 := by have := decodeNat_lt b; omega
  simp only [decodeOpt_eq_dite] at hnone
  split_ifs at hnone with hc
  simp only [List.mem_cons, List.not_mem_nil, or_false]; omega

/-- Witness clause in `sparseSoPLCNF n` falsified at DAG node `u`, computed purely from the
4 local 2-bit blocks around `u` (at most 8 queried variables). -/
private def sparseSoPLWitnessClause (n : ℕ) [NeZero n] (u : Fin (dagRows n) × Fin (dagCols n))
    (bsu bpk bpu bsa : Fin 2 → Bool) : Clause (SparseSoPLVar n) :=
  let hr0 : 0 < dagRows n := Nat.pos_of_ne_zero (NeZero.ne (dagRows n))
  let hc0 : 0 < dagCols n := Nat.pos_of_ne_zero (NeZero.ne (dagCols n))
  let zR : Fin (dagRows n) := ⟨0, hr0⟩
  let zC : Fin (dagCols n) := ⟨0, hc0⟩
  let lastR : Fin (dagRows n) := ⟨dagRows n - 1, Nat.sub_lt hr0 zero_lt_one⟩
  if hlast : u.1.val + 1 = dagRows n then
    match decodeOpt 2 bsu with
    | some d => blockNeClause (sparseSoPLSuccVar (lastR, u.2)) (d.val + 1)
    | none =>
      if h00 : u.1.val = 0 ∧ u.2.val = 0 then
        blockNeClause (sparseSoPLSuccVar (zR, zC)) (decodeNat bsu)
      else if hprev : 0 < u.1.val then
        match decodeOpt 2 bpu with
        | some p0 =>
          match dagPredTarget n u p0 with
          | some c0 =>
            match decodeOpt 2 bsa with
            | some d0 =>
              blockNeClause (sparseSoPLSuccVar (⟨u.1.val - 1, by omega⟩, c0)) (d0.val + 1) ++
              blockNeClause (sparseSoPLPredVar u) (p0.val + 1) ++
              blockNeClause (sparseSoPLSuccVar u) (decodeNat bsu)
            | none => []
          | none => []
        | none => []
      else []
  else if h00 : u.1.val = 0 ∧ u.2.val = 0 then
    match decodeOpt 2 bsu with
    | none => blockNeClause (sparseSoPLSuccVar (zR, zC)) (decodeNat bsu)
    | some d =>
      match dagSuccTarget n (zR, zC) d with
      | none => blockNeClause (sparseSoPLSuccVar (zR, zC)) (decodeNat bsu)
      | some c' =>
        blockNeClause (sparseSoPLSuccVar (zR, zC)) (d.val + 1) ++
        blockNeClause (sparseSoPLPredVar (⟨1, by omega⟩, c')) (decodeNat bpk)
  else if hprev : 0 < u.1.val then
    match decodeOpt 2 bpu with
    | none => []
    | some p0 =>
      match dagPredTarget n u p0 with
      | none => []
      | some c0 =>
        match decodeOpt 2 bsa with
        | none => []
        | some d0 =>
          let pre :=
            blockNeClause (sparseSoPLSuccVar (⟨u.1.val - 1, by omega⟩, c0)) (d0.val + 1) ++
            blockNeClause (sparseSoPLPredVar u) (p0.val + 1)
          match decodeOpt 2 bsu with
          | none => pre ++ blockNeClause (sparseSoPLSuccVar u) (decodeNat bsu)
          | some d1 =>
            match dagSuccTarget n u d1 with
            | none => pre ++ blockNeClause (sparseSoPLSuccVar u) (decodeNat bsu)
            | some c2 =>
              pre ++ blockNeClause (sparseSoPLSuccVar u) (d1.val + 1) ++
              blockNeClause (sparseSoPLPredVar (⟨u.1.val + 1, by omega⟩, c2)) (decodeNat bpk)
  else []

/-- Exact faithfulness of `sparseSoPLWitnessClause` at every DAG `SoPL_G` solution node `u`. -/
private theorem sparseSoPLWitnessClause_spec (n : ℕ) [NeZero n] (x : SparseSoPLVar n → Bool)
    (u : Fin (dagRows n) × Fin (dagCols n))
    (hsol : (u.1.val = 0 ∧ u.2.val = 0 ∧ ¬ sparseSoPLActive x u) ∨
      (u.1.val + 1 = dagRows n ∧ sparseSoPLActive x u) ∨
      (¬ sparseSoPLActive x u ∧ ∃ (h : 0 < u.1.val) (c0 : Fin (dagCols n)),
        sparseSoPLPred x u = some c0 ∧
        sparseSoPLSucc x (⟨u.1.val - 1, by omega⟩, c0) = some u.2)) :
    let bsu : Fin 2 → Bool := fun t => x (sparseSoPLSuccVar u t)
    let bpk : Fin 2 → Bool :=
      if h : u.1.val + 1 < dagRows n then
        match (decodeOpt 2 bsu).bind (dagSuccTarget n u) with
        | some c' => fun t => x (sparseSoPLPredVar (⟨u.1.val + 1, h⟩, c') t)
        | none => fun _ => false
      else fun _ => false
    let bpu : Fin 2 → Bool := fun t => x (sparseSoPLPredVar u t)
    let bsa : Fin 2 → Bool :=
      if h : 0 < u.1.val then
        match (decodeOpt 2 bpu).bind (dagPredTarget n u) with
        | some c0 => fun t => x (sparseSoPLSuccVar (⟨u.1.val - 1, by omega⟩, c0) t)
        | none => fun _ => false
      else fun _ => false
    let cl := sparseSoPLWitnessClause n u bsu bpk bpu bsa
    cl ∈ sparseSoPLCNF n ∧ cl.eval x = false := by
  intro bsu bpk bpu bsa cl
  have hr0 : 0 < dagRows n := Nat.pos_of_ne_zero (NeZero.ne (dagRows n))
  have hc0 : 0 < dagCols n := Nat.pos_of_ne_zero (NeZero.ne (dagCols n))
  let zR : Fin (dagRows n) := ⟨0, hr0⟩
  let zC : Fin (dagCols n) := ⟨0, hc0⟩
  let lastR : Fin (dagRows n) := ⟨dagRows n - 1, Nat.sub_lt hr0 zero_lt_one⟩
  by_cases hlast : u.1.val + 1 = dagRows n
  · have hu1 : u.1 = lastR := Fin.ext (by dsimp [lastR]; omega)
    have hu_eq : u = (lastR, u.2) := Prod.ext hu1 rfl
    cases hsu : decodeOpt 2 bsu with
    | some d =>
      have hcl : cl = blockNeClause (sparseSoPLSuccVar (lastR, u.2)) (d.val + 1) := by
        simp only [cl, sparseSoPLWitnessClause, hlast, ↓reduceDIte, hsu]; rfl
      rw [hcl]
      refine ⟨?_, ?_⟩
      · unfold sparseSoPLCNF
        simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
        exact Or.inl (Or.inl ⟨u.2, d, rfl⟩)
      · rw [← hu_eq]; exact eval_blockNeClause_two_some _ d x hsu
    | none =>
      have hna : ¬ sparseSoPLActive x u := by
        unfold sparseSoPLActive
        have hnl : ¬ u.1.val + 1 < dagRows n := by omega
        simp only [hnl, ↓reduceDIte]
        change (decodeOpt 2 bsu).isSome = true → False
        simp [hsu]
      by_cases h00 : u.1.val = 0 ∧ u.2.val = 0
      · have huz : u = (zR, zC) := Prod.ext (Fin.ext h00.1) (Fin.ext h00.2)
        have hcl : cl = blockNeClause (sparseSoPLSuccVar (zR, zC)) (decodeNat bsu) := by
          simp only [cl, sparseSoPLWitnessClause, ↓reduceDIte, hsu, h00, and_self]
          split_ifs <;> rfl
        have hn1 : ¬ 1 < dagRows n := by omega
        rw [hcl]
        refine ⟨?_, ?_⟩
        · unfold sparseSoPLCNF
          simp only [List.mem_append]
          refine Or.inl (Or.inr ?_)
          simp only [hn1, ↓reduceDIte, List.mem_map]
          exact ⟨decodeNat bsu, decodeNat_mem_03 hsu, rfl⟩
        · rw [← huz]; exact eval_blockNeClause_two_false _ x
      · rcases hsol with ⟨h1, h2, _⟩ | ⟨_, hact⟩ | ⟨_, hprev, c0, hp, hs⟩
        · exact (h00 ⟨h1, h2⟩).elim
        · exact (hna hact).elim
        · unfold sparseSoPLPred sparseSoPLPredDir at hp
          cases hpu : decodeOpt 2 bpu with
          | none => simp [bpu, hpu] at hp
          | some p0 =>
            have hptg : dagPredTarget n u p0 = some c0 := by simpa [bpu, hpu] using hp
            unfold sparseSoPLSucc sparseSoPLSuccDir at hs
            cases hsd0 : decodeOpt 2 bsa with
            | none =>
              have hbsa_eq : bsa = fun t =>
                  x (sparseSoPLSuccVar (⟨u.1.val - 1, by omega⟩, c0) t) := by
                simp only [bsa, hprev, ↓reduceDIte, hpu, Option.bind_some, hptg]
              rw [hbsa_eq] at hsd0; simp [hsd0] at hs
            | some d0 =>
              have hbsa_eq : bsa = fun t =>
                  x (sparseSoPLSuccVar (⟨u.1.val - 1, by omega⟩, c0) t) := by
                simp only [bsa, hprev, ↓reduceDIte, hpu, Option.bind_some, hptg]
              have hstg0 : dagSuccTarget n (⟨u.1.val - 1, by omega⟩, c0) d0 = some u.2 := by
                rw [hbsa_eq] at hsd0; simpa [hsd0] using hs
              have hcl : cl =
                  blockNeClause (sparseSoPLSuccVar (⟨u.1.val - 1, by omega⟩, c0)) (d0.val + 1) ++
                  blockNeClause (sparseSoPLPredVar u) (p0.val + 1) ++
                  blockNeClause (sparseSoPLSuccVar u) (decodeNat bsu) := by
                simp only [cl, sparseSoPLWitnessClause, hlast, ↓reduceDIte, hsu, h00, hprev, hpu,
                  hptg, hsd0]
              let rprev : Fin (dagRows n) := ⟨u.1.val - 1, by omega⟩
              have hrp1 : rprev.val + 1 < dagRows n := by dsimp [rprev]; omega
              have hrp2 : ¬ rprev.val + 2 < dagRows n := by dsimp [rprev]; omega
              have hr1_eq : (⟨rprev.val + 1, hrp1⟩ : Fin (dagRows n)) = u.1 :=
                Fin.ext (by dsimp [rprev]; omega)
              rw [hcl]
              refine ⟨?_, ?_⟩
              · unfold sparseSoPLCNF
                simp only [List.mem_append]
                refine Or.inr ?_
                simp only [List.mem_flatMap, List.mem_finRange, true_and]
                refine ⟨rprev, ?_⟩
                simp only [hrp1, ↓reduceDIte, List.mem_flatMap, List.mem_finRange, true_and]
                refine ⟨c0, d0, ?_⟩
                dsimp only [rprev]; rw [hstg0]
                simp only [List.mem_flatMap, List.mem_filter, List.mem_finRange, true_and]
                refine ⟨p0, decide_eq_true (by rw [hr1_eq]; exact hptg), ?_⟩
                have hrp2' : ¬ (u.1.val - 1 + 2 < dagRows n) := by omega
                have hr1_eq' : (⟨u.1.val - 1 + 1, hrp1⟩ : Fin (dagRows n)) = u.1 :=
                  Fin.ext (by dsimp; omega)
                simp only [hrp2', ↓reduceDIte, List.mem_map]
                refine ⟨decodeNat bsu, decodeNat_mem_03 hsu, ?_⟩
                simp only [hr1_eq']
              · have h1 := eval_blockNeClause_two_some (sparseSoPLSuccVar (rprev, c0)) d0 x
                  (by rw [← hbsa_eq]; exact hsd0)
                have h2 := eval_blockNeClause_two_some (sparseSoPLPredVar u) p0 x hpu
                have h3 := eval_blockNeClause_two_false (sparseSoPLSuccVar u) x
                exact append_eval_false (append_eval_false h1 h2) h3
  · have hnext : u.1.val + 1 < dagRows n := by have := u.1.isLt; omega
    by_cases h00 : u.1.val = 0 ∧ u.2.val = 0
    · have huz : u = (zR, zC) := Prod.ext (Fin.ext h00.1) (Fin.ext h00.2)
      have hn1 : 1 < dagRows n := by omega
      have hna : ¬ sparseSoPLActive x u := by
        rcases hsol with ⟨_, _, h⟩ | ⟨hl, _⟩ | ⟨h, _⟩
        · exact h
        · exact (hlast hl).elim
        · exact h
      cases hsu : decodeOpt 2 bsu with
      | none =>
        have hcl : cl = blockNeClause (sparseSoPLSuccVar (zR, zC)) (decodeNat bsu) := by
          simp only [cl, sparseSoPLWitnessClause, ↓reduceDIte, h00, and_self, hsu]
          split_ifs <;> rfl
        rw [hcl]
        refine ⟨?_, by rw [← huz]; exact eval_blockNeClause_two_false _ x⟩
        unfold sparseSoPLCNF
        simp only [List.mem_append]
        refine Or.inl (Or.inr ?_)
        simp only [hn1, ↓reduceDIte, List.mem_append, List.mem_map]
        exact Or.inl ⟨decodeNat bsu, decodeNat_mem_badSuccVals (zR, zC) bsu (by simp [hsu]), rfl⟩
      | some d =>
        cases htg : dagSuccTarget n (zR, zC) d with
        | none =>
          have hcl : cl = blockNeClause (sparseSoPLSuccVar (zR, zC)) (decodeNat bsu) := by
            dsimp only [cl, sparseSoPLWitnessClause]
            rw [dite_eq_right hlast, dite_eq_left h00, hsu]; dsimp only
            dsimp only [zR, zC] at htg; rw [htg]
          rw [hcl]
          refine ⟨?_, by rw [← huz]; exact eval_blockNeClause_two_false _ x⟩
          unfold sparseSoPLCNF
          simp only [List.mem_append]
          refine Or.inl (Or.inr ?_)
          simp only [hn1, ↓reduceDIte, List.mem_append, List.mem_map]
          exact Or.inl ⟨decodeNat bsu,
            decodeNat_mem_badSuccVals (zR, zC) bsu (by simp [hsu, htg]), rfl⟩
        | some c' =>
          have hcl : cl =
              blockNeClause (sparseSoPLSuccVar (zR, zC)) (d.val + 1) ++
              blockNeClause (sparseSoPLPredVar (⟨1, hn1⟩, c')) (decodeNat bpk) := by
            dsimp only [cl, sparseSoPLWitnessClause]
            rw [dite_eq_right hlast, dite_eq_left h00, hsu]; dsimp only
            dsimp only [zR, zC] at htg; rw [htg]
          have h1eq : (⟨u.1.val + 1, hnext⟩ : Fin (dagRows n)) = ⟨1, hn1⟩ :=
            Fin.ext (by dsimp; omega)
          have htg_u : dagSuccTarget n u d = some c' := by rw [huz]; exact htg
          have hbpk_eq : bpk = fun t => x (sparseSoPLPredVar (⟨1, hn1⟩, c') t) := by
            dsimp only [bpk]
            rw [dite_eq_left hnext, hsu, Option.bind_some, htg_u, h1eq]
          have hne_p : (decodeOpt 2 bpk).bind (dagPredTarget n (⟨1, hn1⟩, c')) ≠ some zC := by
            intro heq
            apply hna
            unfold sparseSoPLActive
            simp only [hnext, ↓reduceDIte]
            refine ⟨c', ?_, ?_⟩
            · unfold sparseSoPLSucc sparseSoPLSuccDir
              change (decodeOpt 2 bsu).bind (dagSuccTarget n u) = some c'
              rw [hsu, Option.bind_some, huz, htg]
            · rw [h1eq]
              unfold sparseSoPLPred sparseSoPLPredDir
              rw [← hbpk_eq, huz]; exact heq
          rw [hcl]
          refine ⟨?_, ?_⟩
          · unfold sparseSoPLCNF
            simp only [List.mem_append]
            refine Or.inl (Or.inr ?_)
            simp only [hn1, ↓reduceDIte, List.mem_append]
            refine Or.inr ?_
            simp only [List.mem_flatMap, List.mem_finRange, true_and]
            refine ⟨d, ?_⟩
            dsimp only [zR, zC] at htg; rw [htg]
            simp only [List.mem_map]
            exact ⟨decodeNat bpk, decodeNat_mem_badPredVals (⟨1, hn1⟩, c') zC bpk hne_p, rfl⟩
          · have h1 := eval_blockNeClause_two_some (sparseSoPLSuccVar u) d x hsu
            have h2 := eval_blockNeClause_two_false (sparseSoPLPredVar (⟨1, hn1⟩, c')) x
            rw [← huz]
            exact append_eval_false h1 (by rw [hbpk_eq]; exact h2)
    · rcases hsol with ⟨h1, h2, _⟩ | ⟨hl, _⟩ | ⟨hna, hprev, c0, hp, hs⟩
      · exact (h00 ⟨h1, h2⟩).elim
      · exact (hlast hl).elim
      · unfold sparseSoPLPred sparseSoPLPredDir at hp
        cases hpu : decodeOpt 2 bpu with
        | none => simp [bpu, hpu] at hp
        | some p0 =>
          have hptg : dagPredTarget n u p0 = some c0 := by simpa [bpu, hpu] using hp
          unfold sparseSoPLSucc sparseSoPLSuccDir at hs
          cases hsd0 : decodeOpt 2 bsa with
          | none =>
            have hbsa_eq : bsa = fun t =>
                x (sparseSoPLSuccVar (⟨u.1.val - 1, by omega⟩, c0) t) := by
              simp only [bsa, hprev, ↓reduceDIte, hpu, Option.bind_some, hptg]
            rw [hbsa_eq] at hsd0; simp [hsd0] at hs
          | some d0 =>
            have hbsa_eq : bsa = fun t =>
                x (sparseSoPLSuccVar (⟨u.1.val - 1, by omega⟩, c0) t) := by
              simp only [bsa, hprev, ↓reduceDIte, hpu, Option.bind_some, hptg]
            have hstg0 : dagSuccTarget n (⟨u.1.val - 1, by omega⟩, c0) d0 = some u.2 := by
              rw [hbsa_eq] at hsd0; simpa [hsd0] using hs
            let rprev : Fin (dagRows n) := ⟨u.1.val - 1, by omega⟩
            have hrp1 : rprev.val + 1 < dagRows n := by dsimp [rprev]; omega
            have hrp2 : rprev.val + 2 < dagRows n := by dsimp [rprev]; omega
            have hr1_eq : (⟨rprev.val + 1, hrp1⟩ : Fin (dagRows n)) = u.1 :=
              Fin.ext (by dsimp [rprev]; omega)
            have hr2_eq : (⟨rprev.val + 2, hrp2⟩ : Fin (dagRows n)) = ⟨u.1.val + 1, hnext⟩ :=
              Fin.ext (by dsimp [rprev]; omega)
            have hr1_eq' : (⟨u.1.val - 1 + 1, hrp1⟩ : Fin (dagRows n)) = u.1 :=
              Fin.ext (by dsimp; omega)
            have hr2_eq' : (⟨u.1.val - 1 + 2, hrp2⟩ : Fin (dagRows n)) = ⟨u.1.val + 1, hnext⟩ :=
              Fin.ext (by dsimp; omega)
            have h1 := eval_blockNeClause_two_some (sparseSoPLSuccVar (rprev, c0)) d0 x
              (by rw [← hbsa_eq]; exact hsd0)
            have h2 := eval_blockNeClause_two_some (sparseSoPLPredVar u) p0 x hpu
            have hpre := append_eval_false h1 h2
            cases hsu : decodeOpt 2 bsu with
            | none =>
              have hcl : cl =
                  (blockNeClause (sparseSoPLSuccVar (rprev, c0)) (d0.val + 1) ++
                    blockNeClause (sparseSoPLPredVar u) (p0.val + 1)) ++
                  blockNeClause (sparseSoPLSuccVar u) (decodeNat bsu) := by
                simp only [cl, sparseSoPLWitnessClause, hlast, ↓reduceDIte, h00, hprev, hpu, hptg,
                  hsd0, hsu]; rfl
              rw [hcl]
              refine ⟨?_, append_eval_false hpre (eval_blockNeClause_two_false _ x)⟩
              unfold sparseSoPLCNF
              simp only [List.mem_append]
              refine Or.inr ?_
              simp only [List.mem_flatMap, List.mem_finRange, true_and]
              refine ⟨rprev, ?_⟩
              simp only [hrp1, ↓reduceDIte, List.mem_flatMap, List.mem_finRange, true_and]
              refine ⟨c0, d0, ?_⟩
              dsimp only [rprev]; rw [hstg0]
              simp only [List.mem_flatMap, List.mem_filter, List.mem_finRange, true_and]
              refine ⟨p0, decide_eq_true (by rw [hr1_eq]; exact hptg), ?_⟩
              have hrp2' : u.1.val - 1 + 2 < dagRows n := by omega
              simp only [hrp2', ↓reduceDIte, List.mem_append, List.mem_map]
              refine Or.inl ⟨decodeNat bsu, ?_, by rw [hr1_eq']⟩
              rw [hr1_eq']; exact decodeNat_mem_badSuccVals u bsu (by simp [hsu])
            | some d1 =>
              cases htg1 : dagSuccTarget n u d1 with
              | none =>
                have hcl : cl =
                    (blockNeClause (sparseSoPLSuccVar (rprev, c0)) (d0.val + 1) ++
                      blockNeClause (sparseSoPLPredVar u) (p0.val + 1)) ++
                    blockNeClause (sparseSoPLSuccVar u) (decodeNat bsu) := by
                  simp only [cl, sparseSoPLWitnessClause, hlast, ↓reduceDIte, h00, hprev, hpu, hptg,
                    hsd0, hsu, htg1]; rfl
                rw [hcl]
                refine ⟨?_, append_eval_false hpre (eval_blockNeClause_two_false _ x)⟩
                unfold sparseSoPLCNF
                simp only [List.mem_append]
                refine Or.inr ?_
                simp only [List.mem_flatMap, List.mem_finRange, true_and]
                refine ⟨rprev, ?_⟩
                simp only [hrp1, ↓reduceDIte, List.mem_flatMap, List.mem_finRange, true_and]
                refine ⟨c0, d0, ?_⟩
                dsimp only [rprev]; rw [hstg0]
                simp only [List.mem_flatMap, List.mem_filter, List.mem_finRange, true_and]
                refine ⟨p0, decide_eq_true (by rw [hr1_eq]; exact hptg), ?_⟩
                have hrp2' : u.1.val - 1 + 2 < dagRows n := by omega
                simp only [hrp2', ↓reduceDIte, List.mem_append, List.mem_map]
                refine Or.inl ⟨decodeNat bsu, ?_, by rw [hr1_eq']⟩
                rw [hr1_eq']; exact decodeNat_mem_badSuccVals u bsu (by simp [hsu, htg1])
              | some c2 =>
                have hcl : cl =
                    (blockNeClause (sparseSoPLSuccVar (rprev, c0)) (d0.val + 1) ++
                      blockNeClause (sparseSoPLPredVar u) (p0.val + 1)) ++
                    blockNeClause (sparseSoPLSuccVar u) (d1.val + 1) ++
                    blockNeClause (sparseSoPLPredVar (⟨u.1.val +
                      1, hnext⟩, c2)) (decodeNat bpk) := by
                  simp only [cl, sparseSoPLWitnessClause, hlast, ↓reduceDIte, h00, hprev, hpu, hptg,
                    hsd0, hsu, htg1]; rfl
                have hbpk_eq : bpk = fun t =>
                    x (sparseSoPLPredVar (⟨u.1.val + 1, hnext⟩, c2) t) := by
                  simp only [bpk, hnext, ↓reduceDIte, hsu, Option.bind_some, htg1]
                have hne_p :
                    (decodeOpt 2 bpk).bind (dagPredTarget n (⟨u.1.val + 1, hnext⟩, c2)) ≠
                      some u.2 := by
                  intro heq
                  apply hna
                  unfold sparseSoPLActive
                  simp only [hnext, ↓reduceDIte]
                  refine ⟨c2, ?_, ?_⟩
                  · unfold sparseSoPLSucc sparseSoPLSuccDir
                    change (decodeOpt 2 bsu).bind (dagSuccTarget n u) = some c2
                    rw [hsu, Option.bind_some, htg1]
                  · unfold sparseSoPLPred sparseSoPLPredDir
                    change (decodeOpt 2 (fun t =>
                      x (sparseSoPLPredVar (⟨u.1.val + 1, hnext⟩, c2) t))).bind _ = _
                    rw [← hbpk_eq]; exact heq
                have h3 := eval_blockNeClause_two_some (sparseSoPLSuccVar u) d1 x hsu
                have h4 := eval_blockNeClause_two_false
                  (sparseSoPLPredVar (⟨u.1.val + 1, hnext⟩, c2)) x
                rw [hcl]
                refine ⟨?_, append_eval_false (append_eval_false hpre h3)
                  (by rw [hbpk_eq]; exact h4)⟩
                unfold sparseSoPLCNF
                simp only [List.mem_append]
                refine Or.inr ?_
                simp only [List.mem_flatMap, List.mem_finRange, true_and]
                refine ⟨rprev, ?_⟩
                simp only [hrp1, ↓reduceDIte, List.mem_flatMap, List.mem_finRange, true_and]
                refine ⟨c0, d0, ?_⟩
                dsimp only [rprev]; rw [hstg0]
                simp only [List.mem_flatMap, List.mem_filter, List.mem_finRange, true_and]
                refine ⟨p0, decide_eq_true (by rw [hr1_eq]; exact hptg), ?_⟩
                have hrp2' : u.1.val - 1 + 2 < dagRows n := by omega
                simp only [hrp2', ↓reduceDIte, List.mem_append]
                refine Or.inr ?_
                simp only [List.mem_flatMap, List.mem_finRange, true_and]
                refine ⟨d1, ?_⟩
                have htg1' : dagSuccTarget n (⟨u.1.val - 1 + 1, hrp1⟩, u.2) d1 = some c2 := by
                  rw [hr1_eq']; exact htg1
                simp only [htg1', List.mem_map]
                refine ⟨decodeNat bpk, ?_, by rw [hr1_eq', hr2_eq']⟩
                rw [hr2_eq']
                exact decodeNat_mem_badPredVals (⟨u.1.val + 1, hnext⟩, c2) u.2 bpk hne_p

/-- Every `SparseSoPLVar n → Bool` input has a `SoPL_G` solution, hence `sparseSoPLCNF n` is
unsatisfiable. -/
public theorem not_satisfiable_sparseSoPLCNF (n : ℕ) [NeZero n] :
    ¬ (sparseSoPLCNF n).Satisfiable := by
  rintro ⟨x, hx⟩
  rw [CNF.eval_eq_true_iff] at hx
  have hr0 : 0 < dagRows n := Nat.pos_of_ne_zero (NeZero.ne (dagRows n))
  have hc0 : 0 < dagCols n := Nat.pos_of_ne_zero (NeZero.ne (dagCols n))
  let zR : Fin (dagRows n) := ⟨0, hr0⟩
  let zC : Fin (dagCols n) := ⟨0, hc0⟩
  have hex : ∃ u : Fin (dagRows n) × Fin (dagCols n),
      (u.1.val = 0 ∧ u.2.val = 0 ∧ ¬ sparseSoPLActive x u) ∨
      (u.1.val + 1 = dagRows n ∧ sparseSoPLActive x u) ∨
      (¬ sparseSoPLActive x u ∧ ∃ (h : 0 < u.1.val) (c0 : Fin (dagCols n)),
        sparseSoPLPred x u = some c0 ∧
        sparseSoPLSucc x (⟨u.1.val - 1, by omega⟩, c0) = some u.2) := by
    by_cases h0 : sparseSoPLActive x (zR, zC)
    · suffices ∀ (d : ℕ) (r : Fin (dagRows n)) (c : Fin (dagCols n)),
          r.val + d = dagRows n - 1 → sparseSoPLActive x (r, c) →
          ∃ u, (u.1.val = 0 ∧ u.2.val = 0 ∧ ¬ sparseSoPLActive x u) ∨
            (u.1.val + 1 = dagRows n ∧ sparseSoPLActive x u) ∨
            (¬ sparseSoPLActive x u ∧ ∃ (h : 0 < u.1.val) (c0 : Fin (dagCols n)),
              sparseSoPLPred x u = some c0 ∧
              sparseSoPLSucc x (⟨u.1.val - 1, by omega⟩, c0) = some u.2) by
        exact this (dagRows n - 1) zR zC (by simp [zR]) h0
      intro d
      induction d with
      | zero =>
        intro r c hr hact
        exact ⟨(r, c), Or.inr (Or.inl ⟨by dsimp; omega, hact⟩)⟩
      | succ d ih =>
        intro r c hr hact
        have hrlt : r.val + 1 < dagRows n := by omega
        unfold sparseSoPLActive at hact
        simp only [hrlt, ↓reduceDIte] at hact
        rcases hact with ⟨c', hsc, hpc⟩
        by_cases hact' : sparseSoPLActive x (⟨r.val + 1, hrlt⟩, c')
        · exact ih ⟨r.val + 1, hrlt⟩ c' (by dsimp; omega) hact'
        · exact ⟨(⟨r.val + 1, hrlt⟩, c'), Or.inr (Or.inr ⟨hact', Nat.succ_pos r.val, c, hpc,
            by simpa using hsc⟩)⟩
    · exact ⟨(zR, zC), Or.inl ⟨rfl, rfl, h0⟩⟩
  rcases hex with ⟨u, hu⟩
  have hspec := sparseSoPLWitnessClause_spec n x u hu
  have ht := hx _ hspec.1
  rw [hspec.2] at ht
  exact Bool.false_ne_true ht

private def read2BitsDT {V : Type*} (var : Fin 2 → V) : DecisionTree V (Fin 2 → Bool) :=
  DecisionTree.node (var 0)
    (DecisionTree.node (var 1)
      (DecisionTree.leaf (fun t => if t.val = 0 then false else false))
      (DecisionTree.leaf (fun t => if t.val = 0 then false else true)))
    (DecisionTree.node (var 1)
      (DecisionTree.leaf (fun t => if t.val = 0 then true else false))
      (DecisionTree.leaf (fun t => if t.val = 0 then true else true)))

private theorem eval_read2BitsDT {V : Type*} (var : Fin 2 → V) (x : V → Bool) :
    (read2BitsDT var).eval x = fun t => x (var t) := by
  unfold read2BitsDT
  cases h0 : x (var 0) <;> cases h1 : x (var 1) <;>
    (simp only [DecisionTree.eval_node, DecisionTree.eval_leaf, h0, h1];
      funext t; fin_cases t <;> simp [h0, h1])

private theorem depth_read2BitsDT {V : Type*} (var : Fin 2 → V) :
    (read2BitsDT var).depth ≤ 2 := by
  simp [read2BitsDT, DecisionTree.depth_node, DecisionTree.depth_leaf]

/-- Constant-depth (`≤ 8`) pointer-level `SoPL_{dagGridDim n}` formulation of
`S(sparseSoPLCNF n)`. -/
public noncomputable def sparseSoPLGridPtrFormulation (n : ℕ) [NeZero n] :
    GridPtrFormulation
      (searchProblemOfCNF (sparseSoPLCNF n) (not_satisfiable_sparseSoPLCNF n))
      (dagGridDim n) false :=
  let M := dagGridDim n
  let φ := sparseSoPLCNF n
  let hr0 : 0 < dagRows n := Nat.pos_of_ne_zero (NeZero.ne (dagRows n))
  let lastR : Fin (dagRows n) := ⟨dagRows n - 1, Nat.sub_lt hr0 zero_lt_one⟩
  let fallback : Fin φ.length :=
    Classical.choose ((searchProblemOfCNF φ (not_satisfiable_sparseSoPLCNF n)).total fun _ => false)
  let pickIdx (cl : Clause (SparseSoPLVar n)) : Fin φ.length :=
    if h : cl ∈ φ then Classical.choose (List.mem_iff_get.mp h) else fallback
  let succDT (w : Fin M × Fin M) : DecisionTree (SparseSoPLVar n) (Option (Fin M)) :=
    if hc : w.2.val < dagCols n then
      let c : Fin (dagCols n) := ⟨w.2.val, hc⟩
      if hr : w.1.val + 1 < dagRows n then
        let u : Fin (dagRows n) × Fin (dagCols n) := (⟨w.1.val, by omega⟩, c)
        (read2BitsDT (sparseSoPLSuccVar u)).map fun b =>
          ((decodeOpt 2 b).bind (dagSuccTarget n u)).map fun c' =>
            ⟨c'.val, lt_of_lt_of_le c'.isLt (le_max_right _ _)⟩
      else
        (read2BitsDT (sparseSoPLSuccVar (lastR, c))).map fun b =>
          if (decodeOpt 2 b).isSome then some w.2 else none
    else DecisionTree.leaf none
  let predDT (w : Fin M × Fin M) : DecisionTree (SparseSoPLVar n) (Option (Fin M)) :=
    if hc : w.2.val < dagCols n then
      if hr : w.1.val < dagRows n then
        let u : Fin (dagRows n) × Fin (dagCols n) := (⟨w.1.val, hr⟩, ⟨w.2.val, hc⟩)
        (read2BitsDT (sparseSoPLPredVar u)).map fun b =>
          ((decodeOpt 2 b).bind (dagPredTarget n u)).map fun c0 =>
            ⟨c0.val, lt_of_lt_of_le c0.isLt (le_max_right _ _)⟩
      else DecisionTree.leaf (some w.2)
    else DecisionTree.leaf none
  let solDT (w : Fin M × Fin M) : DecisionTree (SparseSoPLVar n) (Fin φ.length) :=
    if hc : w.2.val < dagCols n then
      let c : Fin (dagCols n) := ⟨w.2.val, hc⟩
      if hr : w.1.val < dagRows n then
        let u : Fin (dagRows n) × Fin (dagCols n) := (⟨w.1.val, hr⟩, c)
        (read2BitsDT (sparseSoPLSuccVar u)).bind fun bsu =>
          (if hnext : u.1.val + 1 < dagRows n then
            match (decodeOpt 2 bsu).bind (dagSuccTarget n u) with
            | some c' => read2BitsDT (sparseSoPLPredVar (⟨u.1.val + 1, hnext⟩, c'))
            | none => DecisionTree.leaf (fun _ => false)
          else DecisionTree.leaf (fun _ => false)).bind fun bpk =>
            (read2BitsDT (sparseSoPLPredVar u)).bind fun bpu =>
              (if hprev : 0 < u.1.val then
                match (decodeOpt 2 bpu).bind (dagPredTarget n u) with
                | some c0 => read2BitsDT (sparseSoPLSuccVar (⟨u.1.val - 1, by omega⟩, c0))
                | none => DecisionTree.leaf (fun _ => false)
              else DecisionTree.leaf (fun _ => false)).map fun bsa =>
                pickIdx (sparseSoPLWitnessClause n u bsu bpk bpu bsa)
      else
        (read2BitsDT (sparseSoPLSuccVar (lastR, c))).map fun bsu =>
          match decodeOpt 2 bsu with
          | some d => pickIdx (blockNeClause (sparseSoPLSuccVar (lastR, c)) (d.val + 1))
          | none => fallback
    else DecisionTree.leaf fallback
  {
    succ := succDT
    pred := predDT
    sol := solDT
    correct := fun x w hw => by
      simp only [Bool.false_eq_true, ↓reduceIte] at hw
      let y : GridVar M → Bool := fun
        | (false, v, t) => encodeOpt M (ptrBits M) ((succDT v).eval x) t
        | (true, v, t) => encodeOpt M (ptrBits M) ((predDT v).eval x) t
      have hgs : ∀ v, gridSucc y v = (succDT v).eval x := fun v => by
        simp only [gridSucc_eq_decodeOpt]
        exact decodeOpt_encodeOpt (lt_two_pow_ptrBits M) _
      have hgp : ∀ v, gridPred y v = (predDT v).eval x := fun v => by
        simp only [gridPred_eq_decodeOpt]
        exact decodeOpt_encodeOpt (lt_two_pow_ptrBits M) _
      have hpick_spec : ∀ cl : Clause (SparseSoPLVar n), cl ∈ φ → φ.get (pickIdx cl) = cl := by
        intro cl hcl
        simp only [pickIdx, hcl, ↓reduceDIte]
        exact Classical.choose_spec (List.mem_iff_get.mp hcl)
      have hact_col : ∀ (v : Fin M × Fin M), gridActive y v → v.2.val < dagCols n := by
        intro v hv
        simp only [gridActive_iff] at hv
        by_contra hnot
        split_ifs at hv with hlt
        · rcases hv with ⟨k, hsk, _⟩
          rw [hgs] at hsk; simp [succDT, hnot, DecisionTree.eval_leaf] at hsk
        · rw [hgs] at hv; simp [succDT, hnot, DecisionTree.eval_leaf] at hv
      have hact_lt : ∀ (v : Fin M × Fin M) (hc : v.2.val < dagCols n) (hr : v.1.val +
        1 < dagRows n),
          gridActive y v ↔ sparseSoPLActive x (⟨v.1.val, by omega⟩, ⟨v.2.val, hc⟩) := by
        intro v hc hr
        have hvlt : v.1.val + 1 < M := lt_of_lt_of_le hr (le_max_left _ _)
        simp only [gridActive_iff, sparseSoPLActive]
        simp only [hvlt, hr, ↓reduceDIte]
        constructor
        · rintro ⟨k, hsk, hpk⟩
          rw [hgs] at hsk; rw [hgp] at hpk
          simp only [succDT, hc, hr, ↓reduceDIte, DecisionTree.eval_map, eval_read2BitsDT] at hsk
          cases hs : (decodeOpt 2 fun t =>
              x (sparseSoPLSuccVar (⟨v.1.val, by omega⟩, ⟨v.2.val, hc⟩) t)).bind
              (dagSuccTarget n (⟨v.1.val, by omega⟩, ⟨v.2.val, hc⟩)) with
          | none => simp [hs] at hsk
          | some c' =>
            simp only [hs, Option.map_some, Option.some.injEq] at hsk
            subst hsk
            refine ⟨c', hs, ?_⟩
            simp only [predDT, c'.isLt, hr, ↓reduceDIte, DecisionTree.eval_map, eval_read2BitsDT]
              at hpk
            cases hp : (decodeOpt 2 fun t =>
                x (sparseSoPLPredVar (⟨v.1.val + 1, hr⟩, c') t)).bind
                (dagPredTarget n (⟨v.1.val + 1, hr⟩, c')) with
            | none => simp [hp] at hpk
            | some c0 =>
              simp only [hp, Option.map_some, Option.some.injEq] at hpk
              have hc0 : c0 = ⟨v.2.val, hc⟩ := Fin.ext (by
                have := congrArg Fin.val hpk; dsimp only at this; exact this)
              subst hc0; exact hp
        · rintro ⟨c', hsc, hpc⟩
          refine ⟨⟨c'.val, lt_of_lt_of_le c'.isLt (le_max_right _ _)⟩, ?_, ?_⟩
          · rw [hgs]
            simp only [succDT, hc, hr, ↓reduceDIte, DecisionTree.eval_map, eval_read2BitsDT]
            change ((sparseSoPLSucc x (⟨v.1.val, by omega⟩, ⟨v.2.val, hc⟩)).map _) = _
            rw [hsc]; rfl
          · rw [hgp]
            simp only [predDT, c'.isLt, hr, ↓reduceDIte, DecisionTree.eval_map, eval_read2BitsDT]
            change ((sparseSoPLPred x (⟨v.1.val + 1, hr⟩, c')).map _) = _
            rw [hpc]; rfl
      have hact_tail : ∀ (v : Fin M × Fin M) (hc : v.2.val < dagCols n)
          (hge : ¬ v.1.val + 1 < dagRows n),
          gridActive y v ↔ sparseSoPLActive x (lastR, ⟨v.2.val, hc⟩) := by
        intro v hc hge
        have hlast_nl : ¬ lastR.val + 1 < dagRows n := by dsimp [lastR]; omega
        simp only [gridActive_iff, sparseSoPLActive]
        simp only [hlast_nl, ↓reduceDIte]
        by_cases hvlt : v.1.val + 1 < M
        · simp only [hvlt, ↓reduceDIte, hgs, hgp]
          have hge1 : ¬ v.1.val + 1 < dagRows n := hge
          constructor
          · rintro ⟨k, hsk, _⟩
            simp only [succDT, hc, hge, ↓reduceDIte, DecisionTree.eval_map, eval_read2BitsDT] at hsk
            cases hdir : (decodeOpt 2 fun t => x (sparseSoPLSuccVar (lastR, ⟨v.2.val,
              hc⟩) t)).isSome
            · simp [hdir] at hsk
            · exact hdir
          · intro hdir
            refine ⟨v.2, ?_, ?_⟩
            · simp only [succDT, hc, hge, ↓reduceDIte, DecisionTree.eval_map, eval_read2BitsDT]
              have hdir' : (decodeOpt 2 fun t =>
                  x (sparseSoPLSuccVar (lastR, ⟨v.2.val, hc⟩) t)).isSome = true := hdir
              simp [hdir']
            · simp only [predDT, hc, hge1, ↓reduceDIte, DecisionTree.eval_leaf]
        · simp only [hvlt, ↓reduceDIte, hgs, succDT, hc, hge, DecisionTree.eval_map,
            eval_read2BitsDT, sparseSoPLSuccDir]
          cases (decodeOpt 2 fun t => x (sparseSoPLSuccVar (lastR, ⟨v.2.val, hc⟩) t)).isSome <;>
            simp
      have hsol_dag : ∀ (hc : w.2.val < dagCols n) (hr : w.1.val < dagRows n),
          let u : Fin (dagRows n) × Fin (dagCols n) := (⟨w.1.val, hr⟩, ⟨w.2.val, hc⟩)
          ((u.1.val = 0 ∧ u.2.val = 0 ∧ ¬ sparseSoPLActive x u) ∨
            (u.1.val + 1 = dagRows n ∧ sparseSoPLActive x u) ∨
            (¬ sparseSoPLActive x u ∧ ∃ (h : 0 < u.1.val) (c0 : Fin (dagCols n)),
              sparseSoPLPred x u = some c0 ∧
              sparseSoPLSucc x (⟨u.1.val - 1, by omega⟩, c0) = some u.2)) →
          (φ.get ((solDT w).eval x)).eval x = false := by
        intro hc hr u hsol
        have hspec := sparseSoPLWitnessClause_spec n x u hsol
        have hev : (solDT w).eval x = pickIdx (sparseSoPLWitnessClause n u
            (fun t => x (sparseSoPLSuccVar u t))
            (if h : u.1.val + 1 < dagRows n then
              match (decodeOpt 2 fun t => x (sparseSoPLSuccVar u t)).bind (dagSuccTarget n u) with
              | some c' => fun t => x (sparseSoPLPredVar (⟨u.1.val + 1, h⟩, c') t)
              | none => fun _ => false
            else fun _ => false)
            (fun t => x (sparseSoPLPredVar u t))
            (if h : 0 < u.1.val then
              match (decodeOpt 2 fun t => x (sparseSoPLPredVar u t)).bind (dagPredTarget n u) with
              | some c0 => fun t => x (sparseSoPLSuccVar (⟨u.1.val - 1, by omega⟩, c0) t)
              | none => fun _ => false
            else fun _ => false)) := by
          simp only [solDT, hc, hr, ↓reduceDIte, DecisionTree.eval_bind, DecisionTree.eval_map,
            eval_read2BitsDT, u]
          congr 1; congr 1
          · split_ifs with hnext
            · cases (decodeOpt 2 fun t => x (sparseSoPLSuccVar (⟨w.1.val, hr⟩, ⟨w.2.val,
              hc⟩) t)).bind
                (dagSuccTarget n (⟨w.1.val, hr⟩, ⟨w.2.val, hc⟩)) <;>
                simp [eval_read2BitsDT, DecisionTree.eval_leaf]
            · simp [DecisionTree.eval_leaf]
          · split_ifs with hprev
            · cases (decodeOpt 2 fun t => x (sparseSoPLPredVar (⟨w.1.val, hr⟩, ⟨w.2.val,
              hc⟩) t)).bind
                (dagPredTarget n (⟨w.1.val, hr⟩, ⟨w.2.val, hc⟩)) <;>
                simp [eval_read2BitsDT, DecisionTree.eval_leaf]
            · simp [DecisionTree.eval_leaf]
        rw [hev, hpick_spec _ hspec.1]
        exact hspec.2
      change (φ.get ((solDT w).eval x)).eval x = false
      rcases hw with ⟨hw1, hw2, hna⟩ | ⟨hwlast, hact⟩ | ⟨hna, hpos, a, hp, hs⟩
      · have hc : w.2.val < dagCols n := by
          have := Nat.pos_of_ne_zero (NeZero.ne (dagCols n)); omega
        have hr : w.1.val < dagRows n := by omega
        apply hsol_dag hc hr
        left
        refine ⟨hw1, hw2, fun hact => hna ?_⟩
        by_cases h1 : w.1.val + 1 < dagRows n
        · exact (hact_lt w hc h1).mpr hact
        · have heq : (⟨w.1.val, hr⟩ : Fin (dagRows n)) = lastR := Fin.ext (by dsimp [lastR]; omega)
          rw [heq] at hact
          exact (hact_tail w hc h1).mpr hact
      · have hc : w.2.val < dagCols n := hact_col w hact
        have hge : ¬ w.1.val + 1 < dagRows n := by
          have := le_max_left (dagRows n) (dagCols n)
          dsimp only [M, dagGridDim] at hwlast; omega
        have hactL : sparseSoPLActive x (lastR, ⟨w.2.val, hc⟩) := (hact_tail w hc hge).mp hact
        by_cases hr : w.1.val < dagRows n
        · apply hsol_dag hc hr
          right; left
          have heq : (⟨w.1.val, hr⟩ : Fin (dagRows n)) = lastR := Fin.ext (by dsimp [lastR]; omega)
          exact ⟨by dsimp only; omega, by rw [heq]; exact hactL⟩
        · simp only [solDT, hc, hr, ↓reduceDIte, DecisionTree.eval_map, eval_read2BitsDT]
          have hlast_nl : ¬ lastR.val + 1 < dagRows n := by dsimp [lastR]; omega
          unfold sparseSoPLActive at hactL
          simp only [hlast_nl, ↓reduceDIte] at hactL
          cases hsu : decodeOpt 2 (fun t => x (sparseSoPLSuccVar (lastR, ⟨w.2.val, hc⟩) t)) with
          | none => simp [sparseSoPLSuccDir, hsu] at hactL
          | some d =>
            dsimp only
            have hmem : blockNeClause (sparseSoPLSuccVar (lastR, ⟨w.2.val, hc⟩)) (d.val +
              1) ∈ φ := by
              unfold φ sparseSoPLCNF
              simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_finRange,
                true_and]
              exact Or.inl (Or.inl ⟨⟨w.2.val, hc⟩, d, rfl⟩)
            rw [hpick_spec _ hmem]
            exact eval_blockNeClause_two_some _ d x hsu
      · change gridPred y w = some a at hp
        change gridSucc y (⟨w.1.val - 1, by omega⟩, a) = some w.2 at hs
        rw [hgp] at hp; rw [hgs] at hs
        have hc : w.2.val < dagCols n := by
          by_contra hnot; simp [predDT, hnot, DecisionTree.eval_leaf] at hp
        by_cases hr : w.1.val < dagRows n
        · simp only [predDT, hc, hr, ↓reduceDIte, DecisionTree.eval_map, eval_read2BitsDT] at hp
          cases hpu : (decodeOpt 2 fun t =>
              x (sparseSoPLPredVar (⟨w.1.val, hr⟩, ⟨w.2.val, hc⟩) t)).bind
              (dagPredTarget n (⟨w.1.val, hr⟩, ⟨w.2.val, hc⟩)) with
          | none => simp [hpu] at hp
          | some c0 =>
            simp only [hpu, Option.map_some, Option.some.injEq] at hp
            subst hp
            have hprev_lt : w.1.val - 1 + 1 < dagRows n := by omega
            simp only [succDT, c0.isLt, hprev_lt, ↓reduceDIte, DecisionTree.eval_map,
              eval_read2BitsDT] at hs
            cases hsu : (decodeOpt 2 fun t =>
                x (sparseSoPLSuccVar (⟨w.1.val - 1, by omega⟩, c0) t)).bind
                (dagSuccTarget n (⟨w.1.val - 1, by omega⟩, c0)) with
            | none => simp [hsu] at hs
            | some c1 =>
              simp only [hsu, Option.map_some, Option.some.injEq] at hs
              have hc1 : c1 = ⟨w.2.val, hc⟩ := Fin.ext (congrArg (Fin.val : Fin M → ℕ) hs)
              subst hc1
              apply hsol_dag hc hr
              right; right
              refine ⟨fun hact => hna ?_, hpos, c0, hpu, hsu⟩
              by_cases h1 : w.1.val + 1 < dagRows n
              · exact (hact_lt w hc h1).mpr hact
              · have heq : (⟨w.1.val, hr⟩ : Fin (dagRows n)) = lastR :=
                  Fin.ext (by dsimp [lastR]; omega)
                rw [heq] at hact
                exact (hact_tail w hc h1).mpr hact
        · exfalso
          simp only [predDT, hc, hr, ↓reduceDIte, DecisionTree.eval_leaf, Option.some.injEq] at hp
          subst hp
          have hprev_ge : ¬ (w.1.val - 1) + 1 < dagRows n := by omega
          have hge : ¬ w.1.val + 1 < dagRows n := by omega
          simp only [succDT, hc, hprev_ge, ↓reduceDIte, DecisionTree.eval_map,
            eval_read2BitsDT] at hs
          cases hdir : (decodeOpt 2 fun t => x (sparseSoPLSuccVar (lastR, ⟨w.2.val, hc⟩) t)).isSome
          · simp [hdir] at hs
          · apply hna
            change gridActive y w
            rw [hact_tail w hc hge]
            unfold sparseSoPLActive
            have hlast_nl : ¬ lastR.val + 1 < dagRows n := by dsimp [lastR]; omega
            simp only [hlast_nl, ↓reduceDIte]
            exact hdir
  }

/-- `sparseSoPLGridPtrFormulation n` has constant decision-tree depth at most `8`. -/
public theorem sparseSoPLGridPtrFormulation_hasDepth (n : ℕ) [NeZero n] :
    (sparseSoPLGridPtrFormulation n).HasDepth 8 := by
  refine ⟨fun w => ?_, fun w => ?_, fun w => ?_⟩
  · unfold sparseSoPLGridPtrFormulation
    dsimp only
    split_ifs
    · rw [DecisionTree.depth_map]; exact le_trans (depth_read2BitsDT _) (by decide)
    · rw [DecisionTree.depth_map]; exact le_trans (depth_read2BitsDT _) (by decide)
    · simp [DecisionTree.depth_leaf]
  · unfold sparseSoPLGridPtrFormulation
    dsimp only
    split_ifs
    · rw [DecisionTree.depth_map]; exact le_trans (depth_read2BitsDT _) (by decide)
    · simp [DecisionTree.depth_leaf]
    · simp [DecisionTree.depth_leaf]
  · unfold sparseSoPLGridPtrFormulation
    dsimp only
    by_cases hc : w.2.val < dagCols n
    · rw [dite_eq_left hc]
      by_cases hr : w.1.val < dagRows n
      · rw [dite_eq_left hr]
        refine le_trans (DecisionTree.depth_bind_le _ _ (d := 6) fun bsu => ?_) ?_
        · refine le_trans (DecisionTree.depth_bind_le _ _ (d := 4) fun bpk => ?_) ?_
          · refine le_trans (DecisionTree.depth_bind_le _ _ (d := 2) fun bpu => ?_) ?_
            · rw [DecisionTree.depth_map]
              by_cases h0 : 0 < w.1.val
              · rw [dite_eq_left h0]
                cases (decodeOpt 2 bpu).bind _ <;>
                  simp [depth_read2BitsDT, DecisionTree.depth_leaf]
              · rw [dite_eq_right h0]; simp [DecisionTree.depth_leaf]
            · have := depth_read2BitsDT (sparseSoPLPredVar (⟨w.1.val, hr⟩, ⟨w.2.val, hc⟩)); omega
          · have h2 : (if hnext : w.1.val + 1 < dagRows n then
                match (decodeOpt 2 bsu).bind (dagSuccTarget n (⟨w.1.val, hr⟩, ⟨w.2.val, hc⟩)) with
                | some c' => read2BitsDT (sparseSoPLPredVar (⟨w.1.val + 1, hnext⟩, c'))
                | none => DecisionTree.leaf (fun _ : Fin 2 => false)
              else DecisionTree.leaf (fun _ : Fin 2 => false)).depth ≤ 2 := by
              by_cases hnext : w.1.val + 1 < dagRows n
              · rw [dite_eq_left hnext]
                cases (decodeOpt 2 bsu).bind _ <;>
                  simp [depth_read2BitsDT, DecisionTree.depth_leaf]
              · rw [dite_eq_right hnext]; simp [DecisionTree.depth_leaf]
            omega
        · have := depth_read2BitsDT (sparseSoPLSuccVar (⟨w.1.val, hr⟩, ⟨w.2.val, hc⟩)); omega
      · rw [dite_eq_right hr, DecisionTree.depth_map]
        exact le_trans (depth_read2BitsDT _) (by decide)
    · rw [dite_eq_right hc]; simp [DecisionTree.depth_leaf]

/-- Constant-width (`≤ 40`), polynomial-size `RevRes` refutation of `sparseSoPLCNF n`
(`main.tex:798-802`). -/
public theorem sparseSoPLCNF_revres_upper_bound (n : ℕ) [NeZero n] :
    ∃ π : RevResDeriv (SparseSoPLVar n),
      π.IsRefutation (sparseSoPLCNF n) ∧
      π.width ≤ 40 ∧
      π.size ≤ 500 * (dagGridDim n + 1) ^ 8 * 81 * 2 ^ 80 := by
  obtain ⟨π, href, hw, hsz⟩ :=
    theorem_sopl_to_revres (not_satisfiable_sparseSoPLCNF n)
      (sparseSoPLGridPtrFormulation n) (sparseSoPLGridPtrFormulation_hasDepth n)
  exact ⟨π, href, hw, hsz⟩

end

end Papers.arxiv_2205_02168
