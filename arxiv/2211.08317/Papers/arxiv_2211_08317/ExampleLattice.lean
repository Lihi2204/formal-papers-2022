module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Chajda, Helmut Länger, "The logic of
   quantum mechanics incorporating time dimension", arXiv:2211.08317,
   https://arxiv.org/abs/2211.08317. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.NonClassical.TenseDynamicAlgebra
public import Mathlib.Data.Fin.VecNotation

/-!
# Example Orthomodular Lattice $L$ and Concrete Tense-Operator Computations

This module constructs the 10-element orthomodular lattice `L10` depicted in Figure 1 of
`arXiv:2211.08317` (Example `\label{ex1}`), equips it with `CompleteOrthomodularLattice` and
`Nontrivial` instances, proves it is non-distributive, and formalizes every explicit computation in:
- Example `\label{ex1}` (Section 2, `main.tex:117-201`): $P(p), F(p), H(p), G(p)$ and
  $P(q), F(q), H(q), G(q)$ on $(T, R) = (\{1, 2, 3, 4, 5\}, \le)$.
- The unlabelled example of Section 3 (`main.tex:259-279`): $PG(p), GP(p), PG(q), GP(q)$ and the
  strict inequalities $PG(p) < p < GP(p)$ and $PG(q) < q < GP(q)$.
- Example `\label{ex2}` (Section 5, `main.tex:525-575`): custom tense operators $P, F, H, G$ on
  `L10` over $T = \{1, 2, 3, 4, 5\}$, proof that $H(q) \le q \le P(q)$ and $G(q) \le q \le F(q)$,
  exact characterization of the induced relation $R = \{1\}^2 \cup \{2\}^2 \cup \{3, 4, 5\}^2$, and
  strict inequalities $P^* < P$ and $F^* < F$ for the operators induced by $(T, R)$.

## Main declarations

- `Papers.«arxiv-2211.08317».L10`: the 10-element orthomodular lattice $\{0, a, b, c, d, d', c',
  b', a', 1\}$ of Fig. 1 (`Example \ref{ex1}`).
- `Papers.«arxiv-2211.08317».L10.instCompleteOrthomodularLattice`,
  `Papers.«arxiv-2211.08317».L10.not_distrib`: complete orthomodular lattice structure and
  non-distributivity witness.
- `Papers.«arxiv-2211.08317».ex1TimeRel`, `Papers.«arxiv-2211.08317».ex1P`,
  `Papers.«arxiv-2211.08317».ex1Q`: time frame $(\{1,2,3,4,5\}, \le)$ and propositions $p, q$
  of Example `\ref{ex1}`, together with exact evaluation theorems for $P, F, H, G, PG, GP$.
- `Papers.«arxiv-2211.08317».ex2InducedRel_eq`, `Papers.«arxiv-2211.08317».ex2PStar_lt_ex2P`,
  `Papers.«arxiv-2211.08317».ex2FStar_lt_ex2F`: induced relation computation and strict
  separation theorems of Example `\ref{ex2}`.

## Source correspondence

- `main.tex` lines 117-201 (`\label{ex1}`),
  lines 259-279 (Section 3 example), and lines 525-575 (`\label{ex2}`).
-/

@[expose] public section

namespace Papers.arxiv_2211_08317

open QuantumLogic

/-- The 10-element orthomodular lattice `L10`, formed as the horizontal sum of the 8-element
Boolean algebra `{0, a, b, c, c', b', a', 1}` and the 4-element Boolean algebra `{0, d, d', 1}`. -/
inductive L10 : Type
  /-- Bottom element `0`. -/
  | zero
  /-- Atom `a` (covered by `b'` and `c'`). -/
  | a
  /-- Atom `b` (covered by `a'` and `c'`). -/
  | b
  /-- Atom `c` (covered by `a'` and `b'`). -/
  | c
  /-- Isolated atom `d` (covered by `1`). -/
  | d
  /-- Complement `d'` of `d` (covers `0`, covered by `1`). -/
  | d'
  /-- Complement `c'` of `c` (covers `a` and `b`). -/
  | c'
  /-- Complement `b'` of `b` (covers `a` and `c`). -/
  | b'
  /-- Complement `a'` of `a` (covers `b` and `c`). -/
  | a'
  /-- Top element `1`. -/
  | one
  deriving DecidableEq

namespace L10

/-- `Fintype` instance enumerating the 10 elements of `L10`. -/
instance instFintype : Fintype L10 where
  elems := ⟨([zero, a, b, c, d, d', c', b', a', one] : List L10), by decide⟩
  complete x := by cases x <;> decide

/-- `L10` is nontrivial (`zero ≠ one`). -/
instance instNontrivial : Nontrivial L10 := ⟨⟨zero, one, by decide⟩⟩

/-- Boolean decision procedure for the partial order on `L10`. -/
def leBool (x y : L10) : Bool :=
  match x, y with
  | zero, _ => true
  | _, one => true
  | a, a | a, c' | a, b' => true
  | b, b | b, c' | b, a' => true
  | c, c | c, b' | c, a' => true
  | d, d => true
  | d', d' => true
  | c', c' | b', b' | a', a' => true
  | _, _ => false

/-- Orthocomplementation `x'` on `L10`. -/
def complFun : L10 → L10
  | zero => one
  | a => a'
  | b => b'
  | c => c'
  | d => d'
  | d' => d
  | c' => c
  | b' => b
  | a' => a
  | one => zero

/-- Binary join `x ⊔ y` on `L10`. -/
def supFun (x y : L10) : L10 :=
  if leBool x y then y
  else if leBool y x then x
  else match x, y with
  | a, b | b, a => c'
  | a, c | c, a => b'
  | b, c | c, b => a'
  | _, _ => one

/-- Binary meet `x ⊓ y` on `L10`. -/
def infFun (x y : L10) : L10 :=
  if leBool x y then x
  else if leBool y x then y
  else match x, y with
  | c', b' | b', c' => a
  | c', a' | a', c' => b
  | b', a' | a', b' => c
  | _, _ => zero

/-- Canonical `Lattice L10` instance on `L10`. -/
instance instLattice : Lattice L10 where
  le x y := leBool x y = true
  lt x y := leBool x y = true ∧ ¬ leBool y x = true
  sup := supFun
  inf := infFun
  le_refl x := by cases x <;> rfl
  le_trans x y z := by cases x <;> cases y <;> cases z <;> decide
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm x y := by cases x <;> cases y <;> decide
  le_sup_left x y := by cases x <;> cases y <;> decide
  le_sup_right x y := by cases x <;> cases y <;> decide
  sup_le x y z := by cases x <;> cases y <;> cases z <;> decide
  inf_le_left x y := by cases x <;> cases y <;> decide
  inf_le_right x y := by cases x <;> cases y <;> decide
  le_inf x y z := by cases x <;> cases y <;> cases z <;> decide

/-- Canonical `BoundedOrder L10` instance on `L10`. -/
instance instBoundedOrder : BoundedOrder L10 where
  top := one
  bot := zero
  le_top x := by cases x <;> rfl
  bot_le x := by cases x <;> rfl

/-- Decidable order relation on `L10`. -/
instance instDecidableLE : DecidableRel ((· ≤ ·) : L10 → L10 → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (leBool x y = true))

/-- Boolean characterization of `≤` on `L10`. -/
@[simp, grind =]
lemma le_iff_leBool {x y : L10} : x ≤ y ↔ leBool x y = true := Iff.rfl

private lemma zero_eq_bot : zero = ⊥ := rfl
private lemma one_eq_top : one = ⊤ := rfl

/-- Finite-set `CompleteLattice` structure on `L10`. -/
noncomputable instance instCompleteLattice : CompleteLattice L10 :=
  Fintype.toCompleteLattice L10

/-- Orthocomplementation `Compl L10`. -/
instance instCompl : Compl L10 where
  compl := complFun

/-- Evaluation of `compl` on `L10` via `L10.complFun`. -/
@[simp, grind =] lemma compl_eq (x : L10) : xᶜ = complFun x := rfl

/-- `L10` is a `CompleteOrthomodularLattice`. -/
noncomputable instance instCompleteOrthomodularLattice : CompleteOrthomodularLattice L10 :=
  CompleteOrthomodularLattice.ofCompleteLattice complFun
    (fun x ↦ by cases x <;> rfl)
    (fun x y hxy ↦ by
      have : leBool x y = true := hxy
      cases x <;> cases y <;> simp_all [leBool, complFun])
    (fun x ↦ by cases x <;> rfl)
    (fun x ↦ by cases x <;> rfl)
    (fun x y hxy ↦ by
      change y = supFun x (infFun y (complFun x))
      have : leBool x y = true := hxy
      cases x <;> cases y <;> simp_all [leBool, complFun, supFun, infFun])

/-- `L10` is not distributive (`a ⊓ (b ⊔ d) = a ≠ ⊥ = (a ⊓ b) ⊔ (a ⊓ d)`). -/
theorem not_distrib : ¬ ∀ x y z : L10, x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z) := by
  intro h
  have hd := h .a .b .d
  change L10.a = L10.zero at hd
  exact absurd hd (by decide)

end L10

/-- Time preference relation `(s, t) ∈ ex1TimeRel ↔ s ≤ t` on `Fin 5` (representing
`({1, 2, 3, 4, 5}, ≤)`). -/
def ex1TimeRel : SetRel (Fin 5) (Fin 5) := {p : Fin 5 × Fin 5 | p.1 ≤ p.2}

/-- Membership characterization for `ex1TimeRel`. -/
@[simp, grind =]
lemma mem_ex1TimeRel_iff {s t : Fin 5} : (s, t) ∈ ex1TimeRel ↔ s ≤ t := Iff.rfl

/-- `ex1TimeRel` is reflexive. -/
instance instIsReflEx1TimeRel : ex1TimeRel.IsRefl where
  refl _ := mem_ex1TimeRel_iff.mpr le_rfl

/-- `ex1TimeRel` is transitive. -/
instance instIsTransEx1TimeRel : ex1TimeRel.IsTrans where
  trans _ _ _ h1 h2 := mem_ex1TimeRel_iff.mpr (le_trans h1 h2)

/-- Time-dependent proposition `p` on `Fin 5 → L10` (`[c', b', c', a', b']`). -/
def ex1P : Fin 5 → L10 := ![L10.c', L10.b', L10.c', L10.a', L10.b']

/-- Time-dependent proposition `q` on `Fin 5 → L10` (`[a, b', d, a, a']`). -/
def ex1Q : Fin 5 → L10 := ![L10.a, L10.b', L10.d, L10.a, L10.a']

private lemma sSup_image_fin5_eq_fold (P : Fin 5 → Prop) [DecidablePred P] (f : Fin 5 → L10) :
    sSup (f '' {t : Fin 5 | P t}) =
      (if P 0 then f 0 else ⊥) ⊔ (if P 1 then f 1 else ⊥) ⊔ (if P 2 then f 2 else ⊥) ⊔
        (if P 3 then f 3 else ⊥) ⊔ (if P 4 then f 4 else ⊥) := by
  apply le_antisymm
  · refine sSup_le ?_
    rintro _ ⟨t, ht, rfl⟩
    have ht' : P t := ht
    have hle : ∀ i : Fin 5, P i → f i ≤ (if P i then f i else ⊥) := fun i hi ↦ by simp [hi]
    fin_cases t
    · exact (hle 0 ht').trans (le_trans le_sup_left
        (le_trans le_sup_left (le_trans le_sup_left le_sup_left)))
    · exact (hle 1 ht').trans (le_trans le_sup_right
        (le_trans le_sup_left (le_trans le_sup_left le_sup_left)))
    · exact (hle 2 ht').trans (le_trans le_sup_right (le_trans le_sup_left le_sup_left))
    · exact (hle 3 ht').trans (le_trans le_sup_right le_sup_left)
    · exact (hle 4 ht').trans le_sup_right
  · repeat' apply sup_le
    all_goals
      split_ifs with h
      · exact le_sSup ⟨_, h, rfl⟩
      · exact bot_le

private lemma sInf_image_fin5_eq_fold (P : Fin 5 → Prop) [DecidablePred P] (f : Fin 5 → L10) :
    sInf (f '' {t : Fin 5 | P t}) =
      (if P 0 then f 0 else ⊤) ⊓ (if P 1 then f 1 else ⊤) ⊓ (if P 2 then f 2 else ⊤) ⊓
        (if P 3 then f 3 else ⊤) ⊓ (if P 4 then f 4 else ⊤) := by
  apply le_antisymm
  · repeat' apply le_inf
    all_goals
      split_ifs with h
      · exact sInf_le ⟨_, h, rfl⟩
      · exact le_top
  · refine le_sInf ?_
    rintro _ ⟨t, ht, rfl⟩
    have ht' : P t := ht
    have hle : ∀ i : Fin 5, P i → (if P i then f i else ⊤) ≤ f i := fun i hi ↦ by simp [hi]
    fin_cases t
    · exact (le_trans inf_le_left
        (le_trans inf_le_left (le_trans inf_le_left inf_le_left))).trans (hle 0 ht')
    · exact (le_trans inf_le_left
        (le_trans inf_le_left (le_trans inf_le_left inf_le_right))).trans (hle 1 ht')
    · exact (le_trans inf_le_left (le_trans inf_le_left inf_le_right)).trans (hle 2 ht')
    · exact (le_trans inf_le_left inf_le_right).trans (hle 3 ht')
    · exact inf_le_right.trans (hle 4 ht')

/-- Evaluation of `ex1TimeRel.tenseP ex1P`: `[c', 1, 1, 1, 1]`. -/
theorem ex1P_tenseP_eq :
    ex1TimeRel.tenseP ex1P = ![L10.c', L10.one, L10.one, L10.one, L10.one] := by
  funext i
  rw [SetRel.tenseP_apply]
  have hset : {t : Fin 5 | (t, i) ∈ ex1TimeRel} = {t : Fin 5 | t ≤ i} := rfl
  rw [hset, sSup_image_fin5_eq_fold]
  fin_cases i <;> decide

/-- Evaluation of `ex1TimeRel.tenseF ex1P`: `[1, 1, 1, 1, b']`. -/
theorem ex1P_tenseF_eq :
    ex1TimeRel.tenseF ex1P = ![L10.one, L10.one, L10.one, L10.one, L10.b'] := by
  funext i
  rw [SetRel.tenseF_apply]
  have hset : {t : Fin 5 | (i, t) ∈ ex1TimeRel} = {t : Fin 5 | i ≤ t} := rfl
  rw [hset, sSup_image_fin5_eq_fold]
  fin_cases i <;> decide

/-- Evaluation of `ex1TimeRel.tenseH ex1P`: `[c', a, a, 0, 0]`. -/
theorem ex1P_tenseH_eq :
    ex1TimeRel.tenseH ex1P = ![L10.c', L10.a, L10.a, L10.zero, L10.zero] := by
  funext i
  rw [SetRel.tenseH_apply]
  have hset : {t : Fin 5 | (t, i) ∈ ex1TimeRel} = {t : Fin 5 | t ≤ i} := rfl
  rw [hset, sInf_image_fin5_eq_fold]
  fin_cases i <;> decide

/-- Evaluation of `ex1TimeRel.tenseG ex1P`: `[0, 0, 0, c, b']`. -/
theorem ex1P_tenseG_eq :
    ex1TimeRel.tenseG ex1P = ![L10.zero, L10.zero, L10.zero, L10.c, L10.b'] := by
  funext i
  rw [SetRel.tenseG_apply]
  have hset : {t : Fin 5 | (i, t) ∈ ex1TimeRel} = {t : Fin 5 | i ≤ t} := rfl
  rw [hset, sInf_image_fin5_eq_fold]
  fin_cases i <;> decide

/-- Evaluation of `ex1TimeRel.tenseP ex1Q`: `[a, b', 1, 1, 1]`. -/
theorem ex1Q_tenseP_eq :
    ex1TimeRel.tenseP ex1Q = ![L10.a, L10.b', L10.one, L10.one, L10.one] := by
  funext i
  rw [SetRel.tenseP_apply]
  have hset : {t : Fin 5 | (t, i) ∈ ex1TimeRel} = {t : Fin 5 | t ≤ i} := rfl
  rw [hset, sSup_image_fin5_eq_fold]
  fin_cases i <;> decide

/-- Evaluation of `ex1TimeRel.tenseF ex1Q`: `[1, 1, 1, 1, a']`. -/
theorem ex1Q_tenseF_eq :
    ex1TimeRel.tenseF ex1Q = ![L10.one, L10.one, L10.one, L10.one, L10.a'] := by
  funext i
  rw [SetRel.tenseF_apply]
  have hset : {t : Fin 5 | (i, t) ∈ ex1TimeRel} = {t : Fin 5 | i ≤ t} := rfl
  rw [hset, sSup_image_fin5_eq_fold]
  fin_cases i <;> decide

/-- Evaluation of `ex1TimeRel.tenseH ex1Q`: `[a, a, 0, 0, 0]`. -/
theorem ex1Q_tenseH_eq :
    ex1TimeRel.tenseH ex1Q = ![L10.a, L10.a, L10.zero, L10.zero, L10.zero] := by
  funext i
  rw [SetRel.tenseH_apply]
  have hset : {t : Fin 5 | (t, i) ∈ ex1TimeRel} = {t : Fin 5 | t ≤ i} := rfl
  rw [hset, sInf_image_fin5_eq_fold]
  fin_cases i <;> decide

/-- Evaluation of `ex1TimeRel.tenseG ex1Q`: `[0, 0, 0, 0, a']`. -/
theorem ex1Q_tenseG_eq :
    ex1TimeRel.tenseG ex1Q = ![L10.zero, L10.zero, L10.zero, L10.zero, L10.a'] := by
  funext i
  rw [SetRel.tenseG_apply]
  have hset : {t : Fin 5 | (i, t) ∈ ex1TimeRel} = {t : Fin 5 | i ≤ t} := rfl
  rw [hset, sInf_image_fin5_eq_fold]
  fin_cases i <;> decide

/-- Evaluation of `P (G ex1P)` on `ex1TimeRel`: `[0, 0, 0, c, b']`. -/
theorem ex1P_tenseP_tenseG_eq :
    ex1TimeRel.tenseP (ex1TimeRel.tenseG ex1P) =
      ![L10.zero, L10.zero, L10.zero, L10.c, L10.b'] := by
  rw [ex1P_tenseG_eq]
  funext i
  rw [SetRel.tenseP_apply]
  have hset : {t : Fin 5 | (t, i) ∈ ex1TimeRel} = {t : Fin 5 | t ≤ i} := rfl
  rw [hset, sSup_image_fin5_eq_fold]
  fin_cases i <;> decide

/-- Evaluation of `G (P ex1P)` on `ex1TimeRel`: `[c', 1, 1, 1, 1]`. -/
theorem ex1P_tenseG_tenseP_eq :
    ex1TimeRel.tenseG (ex1TimeRel.tenseP ex1P) =
      ![L10.c', L10.one, L10.one, L10.one, L10.one] := by
  rw [ex1P_tenseP_eq]
  funext i
  rw [SetRel.tenseG_apply]
  have hset : {t : Fin 5 | (i, t) ∈ ex1TimeRel} = {t : Fin 5 | i ≤ t} := rfl
  rw [hset, sInf_image_fin5_eq_fold]
  fin_cases i <;> decide

/-- Evaluation of `P (G ex1Q)` on `ex1TimeRel`: `[0, 0, 0, 0, a']`. -/
theorem ex1Q_tenseP_tenseG_eq :
    ex1TimeRel.tenseP (ex1TimeRel.tenseG ex1Q) =
      ![L10.zero, L10.zero, L10.zero, L10.zero, L10.a'] := by
  rw [ex1Q_tenseG_eq]
  funext i
  rw [SetRel.tenseP_apply]
  have hset : {t : Fin 5 | (t, i) ∈ ex1TimeRel} = {t : Fin 5 | t ≤ i} := rfl
  rw [hset, sSup_image_fin5_eq_fold]
  fin_cases i <;> decide

/-- Evaluation of `G (P ex1Q)` on `ex1TimeRel`: `[a, b', 1, 1, 1]`. -/
theorem ex1Q_tenseG_tenseP_eq :
    ex1TimeRel.tenseG (ex1TimeRel.tenseP ex1Q) =
      ![L10.a, L10.b', L10.one, L10.one, L10.one] := by
  rw [ex1Q_tenseP_eq]
  funext i
  rw [SetRel.tenseG_apply]
  have hset : {t : Fin 5 | (i, t) ∈ ex1TimeRel} = {t : Fin 5 | i ≤ t} := rfl
  rw [hset, sInf_image_fin5_eq_fold]
  fin_cases i <;> decide

/-- Strict dynamic-pair inequalities `P (G ex1P) < ex1P < G (P ex1P)` and
`P (G ex1Q) < ex1Q < G (P ex1Q)` on `ex1TimeRel`. -/
theorem ex1_strict_dynamic_inequalities :
    ex1TimeRel.tenseP (ex1TimeRel.tenseG ex1P) < ex1P ∧
      ex1P < ex1TimeRel.tenseG (ex1TimeRel.tenseP ex1P) ∧
      ex1TimeRel.tenseP (ex1TimeRel.tenseG ex1Q) < ex1Q ∧
      ex1Q < ex1TimeRel.tenseG (ex1TimeRel.tenseP ex1Q) := by
  rw [ex1P_tenseP_tenseG_eq, ex1P_tenseG_tenseP_eq, ex1Q_tenseP_tenseG_eq, ex1Q_tenseG_tenseP_eq]
  refine ⟨⟨fun i ↦ ?_, fun h ↦ ?_⟩, ⟨fun i ↦ ?_, fun h ↦ ?_⟩,
    ⟨fun i ↦ ?_, fun h ↦ ?_⟩, ⟨fun i ↦ ?_, fun h ↦ ?_⟩⟩
  · fin_cases i <;> decide
  · have := h 0; revert this; decide
  · fin_cases i <;> decide
  · have := h 1; revert this; decide
  · fin_cases i <;> decide
  · have := h 0; revert this; decide
  · fin_cases i <;> decide
  · have := h 2; revert this; decide

/-- Custom operator `P` on `Fin 5 → L10` (`P q 1 = q 1`, otherwise `1`). -/
def ex2P (q : Fin 5 → L10) (t : Fin 5) : L10 := if t = 1 then q t else L10.one

/-- Custom operator `F` on `Fin 5 → L10` (`F q 0 = q 0`, otherwise `1`). -/
def ex2F (q : Fin 5 → L10) (t : Fin 5) : L10 := if t = 0 then q t else L10.one

/-- Custom operator `H` on `Fin 5 → L10` (`H q 0 = q 0`, otherwise `0`). -/
def ex2H (q : Fin 5 → L10) (t : Fin 5) : L10 := if t = 0 then q t else L10.zero

/-- Custom operator `G` on `Fin 5 → L10` (`G q 1 = q 1`, otherwise `0`). -/
def ex2G (q : Fin 5 → L10) (t : Fin 5) : L10 := if t = 1 then q t else L10.zero

/-- The custom operators `ex2H, ex2P, ex2G, ex2F` satisfy `H q ≤ q ≤ P q` and `G q ≤ q ≤ F q`
for all `q : Fin 5 → L10`. -/
theorem ex2_tense_sandwich (q : Fin 5 → L10) :
    ex2H q ≤ q ∧ q ≤ ex2P q ∧ ex2G q ≤ q ∧ q ≤ ex2F q := by
  refine ⟨fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
  · by_cases h : t = 0 <;> simp [ex2H, h, L10.zero_eq_bot]
  · by_cases h : t = 1 <;> simp [ex2P, h, L10.one_eq_top]
  · by_cases h : t = 1 <;> simp [ex2G, h, L10.zero_eq_bot]
  · by_cases h : t = 0 <;> simp [ex2F, h, L10.one_eq_top]

/-- The relation `TenseAlgebra.inducedRel ex2P ex2F ex2H ex2G` on `Fin 5`. -/
noncomputable def ex2InducedRel : SetRel (Fin 5) (Fin 5) :=
  TenseAlgebra.inducedRel ex2P ex2F ex2H ex2G

/-- Explicit characterization of `ex2InducedRel` as `{0}² ∪ {1}² ∪ {2, 3, 4}²` on `Fin 5`. -/
theorem ex2InducedRel_eq :
    ex2InducedRel =
      {p : Fin 5 × Fin 5 | (p.1 = 0 ∧ p.2 = 0) ∨ (p.1 = 1 ∧ p.2 = 1) ∨
        (2 ≤ p.1 ∧ 2 ≤ p.2)} := by
  ext ⟨s, t⟩
  rw [ex2InducedRel, TenseAlgebra.mem_inducedRel_iff, Set.mem_ofPred_eq]
  constructor
  · intro h
    fin_cases s <;> fin_cases t
    · exact Or.inl ⟨rfl, rfl⟩
    all_goals
      try
        exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      try
        exact Or.inr (Or.inr ⟨by decide, by decide⟩)
    · have hq := (h (fun u ↦ if u = 1 then L10.one else L10.zero)).2.1; revert hq; decide
    · have hq := (h (fun u ↦ if u = 2 then L10.one else L10.zero)).2.1; revert hq; decide
    · have hq := (h (fun u ↦ if u = 3 then L10.one else L10.zero)).2.1; revert hq; decide
    · have hq := (h (fun u ↦ if u = 4 then L10.one else L10.zero)).2.1; revert hq; decide
    · have hq := (h (fun u ↦ if u = 0 then L10.zero else L10.one)).2.2.2; revert hq; decide
    · have hq := (h (fun u ↦ if u = 2 then L10.zero else L10.one)).2.2.2; revert hq; decide
    · have hq := (h (fun u ↦ if u = 3 then L10.zero else L10.one)).2.2.2; revert hq; decide
    · have hq := (h (fun u ↦ if u = 4 then L10.zero else L10.one)).2.2.2; revert hq; decide
    · have hq := (h (fun u ↦ if u = 0 then L10.one else L10.zero)).2.2.1; revert hq; decide
    · have hq := (h (fun u ↦ if u = 2 then L10.one else L10.zero)).1; revert hq; decide
    · have hq := (h (fun u ↦ if u = 0 then L10.one else L10.zero)).2.2.1; revert hq; decide
    · have hq := (h (fun u ↦ if u = 3 then L10.one else L10.zero)).1; revert hq; decide
    · have hq := (h (fun u ↦ if u = 0 then L10.one else L10.zero)).2.2.1; revert hq; decide
    · have hq := (h (fun u ↦ if u = 4 then L10.one else L10.zero)).1; revert hq; decide
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hs, ht⟩) q
    · refine ⟨by simp [ex2P, L10.one_eq_top], by simp [ex2F],
        by simp [ex2H], by simp [ex2G, L10.zero_eq_bot]⟩
    · refine ⟨by simp [ex2P], by simp [ex2F, L10.one_eq_top],
        by simp [ex2H, L10.zero_eq_bot], by simp [ex2G]⟩
    · have hs0 : s ≠ 0 := by fin_cases s <;> simp_all
      have hs1 : s ≠ 1 := by fin_cases s <;> simp_all
      have ht0 : t ≠ 0 := by fin_cases t <;> simp_all
      have ht1 : t ≠ 1 := by fin_cases t <;> simp_all
      refine ⟨by simp [ex2P, ht1, L10.one_eq_top], by simp [ex2F, hs0, L10.one_eq_top],
        by simp [ex2H, ht0, L10.zero_eq_bot], by simp [ex2G, hs1, L10.zero_eq_bot]⟩

/-- Evaluation of `ex2P ex1P`: `[1, b', 1, 1, 1]`. -/
theorem ex2P_ex1P_eq : ex2P ex1P = ![L10.one, L10.b', L10.one, L10.one, L10.one] := by
  funext i; fin_cases i <;> rfl

/-- Evaluation of `ex2F ex1P`: `[c', 1, 1, 1, 1]`. -/
theorem ex2F_ex1P_eq : ex2F ex1P = ![L10.c', L10.one, L10.one, L10.one, L10.one] := by
  funext i; fin_cases i <;> rfl

/-- Evaluation of `ex2InducedRel.tenseP ex1P`: `[c', b', 1, 1, 1]`. -/
theorem ex2PStar_ex1P_eq :
    ex2InducedRel.tenseP ex1P = ![L10.c', L10.b', L10.one, L10.one, L10.one] := by
  rw [ex2InducedRel_eq]
  funext i
  rw [SetRel.tenseP_apply]
  let P : Fin 5 → Prop := fun t ↦ (t = 0 ∧ i = 0) ∨ (t = 1 ∧ i = 1) ∨ (2 ≤ t ∧ 2 ≤ i)
  change sSup (ex1P '' {t : Fin 5 | P t}) = _
  rw [sSup_image_fin5_eq_fold P]
  fin_cases i <;> decide

/-- Evaluation of `ex2InducedRel.tenseF ex1P`: `[c', b', 1, 1, 1]`. -/
theorem ex2FStar_ex1P_eq :
    ex2InducedRel.tenseF ex1P = ![L10.c', L10.b', L10.one, L10.one, L10.one] := by
  rw [ex2InducedRel_eq]
  funext i
  rw [SetRel.tenseF_apply]
  let P : Fin 5 → Prop := fun t ↦ (i = 0 ∧ t = 0) ∨ (i = 1 ∧ t = 1) ∨ (2 ≤ i ∧ 2 ≤ t)
  change sSup (ex1P '' {t : Fin 5 | P t}) = _
  rw [sSup_image_fin5_eq_fold P]
  fin_cases i <;> decide

/-- Strict separation `ex2InducedRel.tenseP < ex2P` (witnessed on `ex1P`). -/
theorem ex2PStar_lt_ex2P :
    (∀ q : Fin 5 → L10, ex2InducedRel.tenseP q ≤ ex2P q) ∧
      ex2InducedRel.tenseP ex1P ≠ ex2P ex1P := by
  refine ⟨fun q s ↦ SetRel.tenseP_le_iff.mpr fun t hts ↦ ?_, fun h ↦ ?_⟩
  · rw [ex2InducedRel, TenseAlgebra.mem_inducedRel_iff] at hts
    exact (hts q).1
  · have h0 := congrFun h 0
    rw [ex2PStar_ex1P_eq, ex2P_ex1P_eq] at h0
    revert h0; decide

/-- Strict separation `ex2InducedRel.tenseF < ex2F` (witnessed on `ex1P`). -/
theorem ex2FStar_lt_ex2F :
    (∀ q : Fin 5 → L10, ex2InducedRel.tenseF q ≤ ex2F q) ∧
      ex2InducedRel.tenseF ex1P ≠ ex2F ex1P := by
  refine ⟨fun q s ↦ SetRel.tenseF_le_iff.mpr fun t hst ↦ ?_, fun h ↦ ?_⟩
  · rw [ex2InducedRel, TenseAlgebra.mem_inducedRel_iff] at hst
    exact (hst q).2.1
  · have h1 := congrFun h 1
    rw [ex2FStar_ex1P_eq, ex2F_ex1P_eq] at h1
    revert h1; decide

end Papers.arxiv_2211_08317
