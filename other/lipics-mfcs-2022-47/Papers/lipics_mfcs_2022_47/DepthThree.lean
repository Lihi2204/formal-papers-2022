module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregory Emdin, Alexander S. Kulikov, Ivan
   Mihajlin, and Nikita Slezkin, "CNF Encodings of Parity", lipics-mfcs-2022-47, DOI:
   https://doi.org/10.4230/LIPIcs.MFCS.2022.47. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_mfcs_2022_47.Defs
public import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Pi

/-!
# Transformations Between CNF Encodings and Depth-3 Circuits

This module formalizes Lemmas 3 and 4 from Section 2.5 of *CNF Encodings of Parity*
(`doi:10.4230/LIPIcs.MFCS.2022.47`), establishing mutual conversions between CNF encodings with
non-deterministic variables and depth-3 `Σ₃`-formulas / `Σ₃`-circuits.

## Main results

* `Papers.lipics_mfcs_2022_47.lemma3_formula`: a CNF encoding of `f` with `m` clauses and `s`
  non-deterministic variables expands to a `Σ₃(2 ^ s, m * 2 ^ s)`-formula computing `f`.
* `Papers.lipics_mfcs_2022_47.lemma3_circuit`: a CNF encoding of `f` with `m` clauses and `s`
  non-deterministic variables expands to a `Σ₃(2 ^ s, m)`-circuit computing `f`.
* `Papers.lipics_mfcs_2022_47.lemma4_formula`: a `Σ₃(t, r)`-formula (`t ≥ 1`) computing `f`
  converts to a CNF encoding of `f` with `⌈log₂ t⌉` non-deterministic variables and at most `r`
  clauses.
* `Papers.lipics_mfcs_2022_47.lemma4_circuit`: a `Σ₃(t, r)`-circuit (`t ≥ 1`) computing `f`
  converts to a CNF encoding of `f` with `⌈log₂ t⌉` non-deterministic variables and at most
  `2 * r * t` clauses (in fact at most `r * t`).
-/

public section

namespace Papers.lipics_mfcs_2022_47

open Cslib Cslib.Logic.PL Finset

/-! ### Lemma 3: CNF encodings to `Σ₃`-formulas and `Σ₃`-circuits -/

/-- The expansion of a CNF encoding `F` over `Fin n ⊕ Fin s` into a `Σ₃`-formula by enumerating
all `2 ^ s` assignments to the auxiliary variables. -/
noncomputable def expandToSigmaThreeFormula {n s : ℕ} (F : CNF (Fin n ⊕ Fin s)) :
    SigmaThreeFormula n :=
  (Finset.univ : Finset (BitString s)).toList.map (restrictAux F)

/-- Every CNF component of `expandToSigmaThreeFormula F` is `restrictAux F y` for some `y`. -/
theorem mem_expandToSigmaThreeFormula {n s : ℕ} {F : CNF (Fin n ⊕ Fin s)} {φ : CNF (Fin n)} :
    φ ∈ expandToSigmaThreeFormula F ↔ ∃ y : BitString s, restrictAux F y = φ := by
  simp [expandToSigmaThreeFormula]

/-- **Lemma 3 (formula part)** (Section 2.5): A CNF encoding `F` of `f` with `m = F.length`
clauses and `s` non-deterministic variables yields a `Σ₃(2 ^ s, m * 2 ^ s)`-formula computing
`f`. -/
theorem lemma3_formula {n s : ℕ} {f : BitString n → Bool} {F : CNF (Fin n ⊕ Fin s)}
    (hF : IsCNFEncoding f F) :
    (expandToSigmaThreeFormula F).IsSigmaThree (2 ^ s) (F.length * 2 ^ s) f := by
  rw [SigmaThreeFormula.isSigmaThree_iff]
  refine ⟨?_, ?_, ?_⟩
  · simp [expandToSigmaThreeFormula]
  · simp only [expandToSigmaThreeFormula, SigmaThreeFormula.numOrs_def, List.map_map,
      Function.comp_def]
    have hle : ∀ l : List (BitString s),
        (l.map fun y ↦ (restrictAux F y).length).sum ≤ F.length * l.length := by
      intro l
      induction l with
      | nil => simp
      | cons y rest ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
        have := length_restrictAux_le F y
        omega
    refine (hle _).trans_eq ?_
    simp
  · intro x
    rw [Bool.eq_iff_iff, SigmaThreeFormula.eval_def, expandToSigmaThreeFormula, List.any_map,
      List.any_eq_true]
    simp only [Finset.mem_toList, Finset.mem_univ, true_and, Function.comp_apply,
      eval_restrictAux]
    exact (isCNFEncoding_iff.mp hF x).symm

/-- **Lemma 3 (circuit part)** (Section 2.5): A CNF encoding `F` of `f` with `m = F.length`
clauses and `s` non-deterministic variables yields a `Σ₃(2 ^ s, m)`-circuit computing `f`. -/
theorem lemma3_circuit {n s : ℕ} {f : BitString n → Bool} {F : CNF (Fin n ⊕ Fin s)}
    (hF : IsCNFEncoding f F) :
    ∃ C : SigmaThreeCircuit n (2 ^ s) F.length, C.Computes f := by
  let e : Fin (2 ^ s) ≃ BitString s :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin])).symm
  refine ⟨⟨fun i ↦ projectDet (F.get i),
      fun j ↦ Finset.univ.filter fun i ↦ auxSatisfies (e j) (F.get i) = false⟩,
    SigmaThreeCircuit.computes_iff.mpr fun x ↦ ?_⟩
  rw [Bool.eq_iff_iff, SigmaThreeCircuit.eval_eq_true_iff, isCNFEncoding_iff.mp hF x]
  constructor
  · rintro ⟨j, hj⟩
    refine ⟨e j, (CNF.eval_eq_true_iff _ _).2 fun c hc ↦ ?_⟩
    obtain ⟨i, rfl⟩ := List.get_of_mem hc
    rw [eval_clause_sum_elim, Bool.or_eq_true]
    cases haux : auxSatisfies (e j) (F.get i)
    · exact Or.inr (hj i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, haux⟩))
    · exact Or.inl rfl
  · rintro ⟨y, hy⟩
    refine ⟨e.symm y, fun i hi ↦ ?_⟩
    have haux : auxSatisfies y (F.get i) = false := by
      simpa using (Finset.mem_filter.mp hi).2
    have hci := (CNF.eval_eq_true_iff _ _).1 hy (F.get i) (List.get_mem F i)
    rw [eval_clause_sum_elim, haux, Bool.false_or] at hci
    exact hci

/-! ### Prefix-free subcube partition of `{0, 1} ^ s` -/

/-- For `1 ≤ t ≤ 2 ^ s`, the Boolean cube `BitString s` admits a partition into `t` nonempty
subcubes, each given as the falsifying set of a single auxiliary clause. -/
private theorem exists_subcube_partition (s : ℕ) :
    ∀ {t : ℕ}, 1 ≤ t → t ≤ 2 ^ s →
      ∃ guard : Fin t → Clause (Fin s),
        (∀ y : BitString s, ∃ j : Fin t, (guard j).eval y = false) ∧
        (∀ j₁ j₂ : Fin t, ∀ y : BitString s,
          (guard j₁).eval y = false → (guard j₂).eval y = false → j₁ = j₂) ∧
        (∀ j : Fin t, ∃ y : BitString s, (guard j).eval y = false) := by
  induction s with
  | zero =>
    intro t ht1 htle
    have ht : t = 1 := by omega
    subst ht
    refine ⟨fun _ ↦ [], fun _ ↦ ⟨0, rfl⟩, fun j₁ j₂ _ _ _ ↦ Subsingleton.elim j₁ j₂,
      fun _ ↦ ⟨fun _ ↦ false, rfl⟩⟩
  | succ s ih =>
    intro t ht1 htle
    by_cases ht1' : t = 1
    · subst ht1'
      refine ⟨fun _ ↦ [], fun _ ↦ ⟨0, rfl⟩, fun j₁ j₂ _ _ _ ↦ Subsingleton.elim j₁ j₂,
        fun _ ↦ ⟨fun _ ↦ false, rfl⟩⟩
    · let t₀ : ℕ := t / 2
      let t₁ : ℕ := t - t₀
      have ht₀1 : 1 ≤ t₀ := by omega
      have ht₁1 : 1 ≤ t₁ := by omega
      have ht₀le : t₀ ≤ 2 ^ s := by
        have : 2 ^ (s + 1) = 2 * 2 ^ s := by ring
        omega
      have ht₁le : t₁ ≤ 2 ^ s := by
        have : 2 ^ (s + 1) = 2 * 2 ^ s := by ring
        omega
      obtain ⟨g₀, hcov₀, hdisj₀, hne₀⟩ := ih ht₀1 ht₀le
      obtain ⟨g₁, hcov₁, hdisj₁, hne₁⟩ := ih ht₁1 ht₁le
      let guard : Fin t → Clause (Fin (s + 1)) := fun j ↦
        if h : j.val < t₀ then
          (Fin.last s, true) :: (g₀ ⟨j.val, h⟩).relabel Fin.castSucc
        else
          (Fin.last s, false) :: (g₁ ⟨j.val - t₀, by omega⟩).relabel Fin.castSucc
      have heval_lt {j : Fin t} (h : j.val < t₀) (y : BitString (s + 1)) :
          (guard j).eval y = false ↔
            y (Fin.last s) = false ∧ (g₀ ⟨j.val, h⟩).eval (Fin.init y) = false := by
        simp only [guard, h, ↓reduceDIte, Clause.eval_cons, Bool.or_eq_false_iff, Literal.eval_mk,
          Clause.eval_relabel]
        have hcomp : y ∘ Fin.castSucc = Fin.init y := rfl
        rw [hcomp]
        cases y (Fin.last s) <;> simp
      have heval_ge {j : Fin t} (h : ¬ j.val < t₀) (y : BitString (s + 1)) :
          (guard j).eval y = false ↔
            y (Fin.last s) = true ∧ (g₁ ⟨j.val - t₀, by omega⟩).eval (Fin.init y) = false := by
        simp only [guard, h, ↓reduceDIte, Clause.eval_cons, Bool.or_eq_false_iff, Literal.eval_mk,
          Clause.eval_relabel]
        have hcomp : y ∘ Fin.castSucc = Fin.init y := rfl
        rw [hcomp]
        cases y (Fin.last s) <;> simp
      refine ⟨guard, ?_, ?_, ?_⟩
      · intro y
        cases hlast : y (Fin.last s)
        · obtain ⟨j₀, hj₀⟩ := hcov₀ (Fin.init y)
          refine ⟨⟨j₀.val, by omega⟩, (heval_lt j₀.isLt y).2 ⟨hlast, hj₀⟩⟩
        · obtain ⟨j₁, hj₁⟩ := hcov₁ (Fin.init y)
          have hge : ¬ (t₀ + j₁.val) < t₀ := by omega
          refine ⟨⟨t₀ + j₁.val, by omega⟩, (heval_ge hge y).2 ⟨hlast, ?_⟩⟩
          convert hj₁ using 2
          ext
          simp
      · intro j₁ j₂ y h1 h2
        by_cases hj₁ : j₁.val < t₀ <;> by_cases hj₂ : j₂.val < t₀
        · obtain ⟨_, hg1⟩ := (heval_lt hj₁ y).1 h1
          obtain ⟨_, hg2⟩ := (heval_lt hj₂ y).1 h2
          have hval : j₁.val = j₂.val :=
            congrArg (fun k : Fin t₀ ↦ k.val)
              (hdisj₀ ⟨j₁.val, hj₁⟩ ⟨j₂.val, hj₂⟩ (Fin.init y) hg1 hg2)
          exact Fin.ext hval
        · obtain ⟨hf, _⟩ := (heval_lt hj₁ y).1 h1
          obtain ⟨ht, _⟩ := (heval_ge hj₂ y).1 h2
          exact absurd (hf.symm.trans ht) Bool.false_ne_true
        · obtain ⟨ht, _⟩ := (heval_ge hj₁ y).1 h1
          obtain ⟨hf, _⟩ := (heval_lt hj₂ y).1 h2
          exact absurd (hf.symm.trans ht) Bool.false_ne_true
        · obtain ⟨_, hg1⟩ := (heval_ge hj₁ y).1 h1
          obtain ⟨_, hg2⟩ := (heval_ge hj₂ y).1 h2
          have hsub : j₁.val - t₀ = j₂.val - t₀ :=
            congrArg (fun k : Fin t₁ ↦ k.val)
              (hdisj₁ ⟨j₁.val - t₀, by omega⟩ ⟨j₂.val - t₀, by omega⟩ (Fin.init y) hg1 hg2)
          exact Fin.ext (by omega)
      · intro j
        by_cases hj : j.val < t₀
        · obtain ⟨y', hy'⟩ := hne₀ ⟨j.val, hj⟩
          refine ⟨Fin.snoc y' false, (heval_lt hj _).2 ⟨by simp, ?_⟩⟩
          simpa using hy'
        · obtain ⟨y', hy'⟩ := hne₁ ⟨j.val - t₀, by omega⟩
          refine ⟨Fin.snoc y' true, (heval_ge hj _).2 ⟨by simp, ?_⟩⟩
          simpa using hy'

/-! ### Lemma 4: `Σ₃`-formulas and `Σ₃`-circuits to CNF encodings -/

/-- Helper lemma encoding an OR of `t ≥ 1` CNF formulas `F : Fin t → CNF (Fin n)` into a single
CNF encoding with `s = Nat.clog 2 t` non-deterministic variables and `∑ j, (F j).length`
clauses. -/
private theorem exists_cnfEncoding_of_fin_cnfs {n t : ℕ} (ht : 1 ≤ t)
    (F : Fin t → CNF (Fin n)) :
    ∃ Φ : CNF (Fin n ⊕ Fin (Nat.clog 2 t)),
      Φ.length = ∑ j : Fin t, (F j).length ∧
      ∀ x : BitString n,
        (∃ j : Fin t, (F j).eval x = true) ↔
          ∃ y : BitString (Nat.clog 2 t), Φ.eval (Sum.elim x y) = true := by
  let s := Nat.clog 2 t
  have hts : t ≤ 2 ^ s := Nat.le_pow_clog (by omega) t
  obtain ⟨guard, hcov, hdisj, hne⟩ := exists_subcube_partition s ht hts
  let Φ : CNF (Fin n ⊕ Fin s) :=
    (List.finRange t).flatMap fun j ↦
      (F j).map fun c ↦ c.relabel Sum.inl ++ (guard j).relabel Sum.inr
  have heval_block (j : Fin t) (x : BitString n) (y : BitString s) :
      CNF.eval (Sum.elim x y)
          ((F j).map fun c ↦ c.relabel Sum.inl ++ (guard j).relabel Sum.inr) = true ↔
        ((guard j).eval y = false → (F j).eval x = true) := by
    rw [CNF.eval_map_eq_true_iff, CNF.eval_eq_true_iff]
    constructor
    · intro h hgy c hc
      have hc' := h c hc
      rw [Clause.eval_eq_true_iff] at hc' ⊢
      obtain ⟨l, hl, hval⟩ := hc'
      rcases List.mem_append.mp hl with hl1 | hl2
      · obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hl1
        exact ⟨l', hl', hval⟩
      · obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hl2
        have htrue : (guard j).eval y = true :=
          (Clause.eval_eq_true_iff y (guard j)).2 ⟨l', hl', hval⟩
        exact absurd (hgy.symm.trans htrue) Bool.false_ne_true
    · intro h c hc
      rw [Clause.eval_eq_true_iff]
      cases hgy : (guard j).eval y
      · obtain ⟨l, hl, hval⟩ := (Clause.eval_eq_true_iff x c).1 (h hgy c hc)
        exact ⟨(Sum.inl l.1, l.2),
          List.mem_append_left _ (List.mem_map.mpr ⟨l, hl, rfl⟩), hval⟩
      · obtain ⟨l, hl, hval⟩ := (Clause.eval_eq_true_iff y (guard j)).1 hgy
        exact ⟨(Sum.inr l.1, l.2),
          List.mem_append_right _ (List.mem_map.mpr ⟨l, hl, rfl⟩), hval⟩
  refine ⟨Φ, ?_, fun x ↦ ?_⟩
  · rw [List.length_flatMap]
    simp only [List.length_map]
    have huniv : (Finset.univ : Finset (Fin t)) = (List.finRange t).toFinset := by
      ext j
      simp
    rw [huniv, List.sum_toFinset _ (List.nodup_finRange t)]
  · constructor
    · rintro ⟨j, hj⟩
      obtain ⟨y, hy⟩ := hne j
      refine ⟨y, (CNF.eval_flatMap_eq_true_iff _ _ _).2 fun j' _ ↦ (heval_block j' x y).2 fun hy' ↦
        ?_⟩
      have hjeq : j' = j := hdisj j' j y hy' hy
      exact hjeq ▸ hj
    · rintro ⟨y, hy⟩
      obtain ⟨j, hj⟩ := hcov y
      have hblock := (CNF.eval_flatMap_eq_true_iff _ _ _).1 hy j (List.mem_finRange j)
      exact ⟨j, (heval_block j x y).1 hblock hj⟩

/-- **Lemma 4 (formula part)** (Section 2.5): Every `Σ₃(t, r)`-formula (`t ≥ 1`) computing `f`
can be converted into a CNF encoding of `f` with `⌈log₂ t⌉` non-deterministic variables and at
most `r` clauses. -/
theorem lemma4_formula {n t r : ℕ} {f : BitString n → Bool} {Fs : SigmaThreeFormula n}
    (ht : 1 ≤ Fs.numAnds) (hFs : Fs.IsSigmaThree t r f) :
    ∃ Φ : CNF (Fin n ⊕ Fin (Nat.clog 2 t)), IsCNFEncoding f Φ ∧ Φ.length ≤ r := by
  obtain ⟨ht_le, hr_le, heval⟩ := SigmaThreeFormula.isSigmaThree_iff.mp hFs
  rw [SigmaThreeFormula.numAnds_def] at ht ht_le
  rw [SigmaThreeFormula.numOrs_def] at hr_le
  have hclog : Nat.clog 2 Fs.length ≤ Nat.clog 2 t := Nat.clog_mono_right 2 ht_le
  obtain ⟨Φ₀, hlen, hsem⟩ := exists_cnfEncoding_of_fin_cnfs ht (fun j : Fin Fs.length ↦ Fs.get j)
  let emb : Fin n ⊕ Fin (Nat.clog 2 Fs.length) → Fin n ⊕ Fin (Nat.clog 2 t) :=
    Sum.map id (Fin.castLE hclog)
  refine ⟨Φ₀.relabel emb, isCNFEncoding_iff.mpr fun x ↦ ?_, ?_⟩
  · rw [← heval x, SigmaThreeFormula.eval_def, List.any_eq_true]
    constructor
    · rintro ⟨F, hF, hFx⟩
      obtain ⟨j, rfl⟩ := List.get_of_mem hF
      obtain ⟨y, hy⟩ := (hsem x).1 ⟨j, hFx⟩
      let y' : BitString (Nat.clog 2 t) := fun k ↦
        if h : k.val < Nat.clog 2 Fs.length then y ⟨k.val, h⟩ else false
      refine ⟨y', ?_⟩
      rw [CNF.eval_relabel]
      have hcomp : Sum.elim x y' ∘ emb = Sum.elim x y := by
        funext v
        rcases v with i | k
        · rfl
        · simp [emb, y']
      rwa [hcomp]
    · rintro ⟨y', hy'⟩
      rw [CNF.eval_relabel] at hy'
      let y : BitString (Nat.clog 2 Fs.length) := fun k ↦ y' (Fin.castLE hclog k)
      have hcomp : Sum.elim x y' ∘ emb = Sum.elim x y := by
        funext v
        rcases v with i | k <;> rfl
      rw [hcomp] at hy'
      obtain ⟨j, hj⟩ := (hsem x).2 ⟨y, hy'⟩
      exact ⟨Fs.get j, List.get_mem Fs j, hj⟩
  · rw [CNF.relabel, List.length_map, hlen]
    have hsum : ∀ (L : List (CNF (Fin n))),
        (∑ j : Fin L.length, (L.get j).length) = (L.map List.length).sum := by
      intro L
      induction L with
      | nil => simp
      | cons F rest ih =>
        simp only [List.length_cons, Fin.sum_univ_succ, List.get_eq_getElem, List.map_cons,
          List.sum_cons]
        rw [← ih]
        rfl
    rw [hsum Fs]
    exact hr_le

/-- **Lemma 4 (circuit part)** (Section 2.5): Every `Σ₃(t, r)`-circuit (`t ≥ 1`) computing `f`
can be converted into a CNF encoding of `f` with `⌈log₂ t⌉` non-deterministic variables and at
most `2 * r * t` clauses (in fact at most `r * t`). -/
theorem lemma4_circuit {n t r : ℕ} (ht : 1 ≤ t) {f : BitString n → Bool}
    {C : SigmaThreeCircuit n t r} (hC : C.Computes f) :
    ∃ Φ : CNF (Fin n ⊕ Fin (Nat.clog 2 t)), IsCNFEncoding f Φ ∧ Φ.length ≤ 2 * r * t := by
  let F : Fin t → CNF (Fin n) := fun j ↦ (C.ands j).toList.map C.clauses
  obtain ⟨Φ, hlen, hsem⟩ := exists_cnfEncoding_of_fin_cnfs ht F
  refine ⟨Φ, isCNFEncoding_iff.mpr fun x ↦ ?_, ?_⟩
  · rw [← SigmaThreeCircuit.computes_iff.mp hC x, SigmaThreeCircuit.eval_eq_true_iff, ← hsem x]
    refine exists_congr fun j ↦ ?_
    simp [F, CNF.eval_map_eq_true_iff]
  · rw [hlen]
    have hcard : ∀ j : Fin t, (F j).length ≤ r := fun j ↦ by
      simp only [F, List.length_map, Finset.length_toList]
      exact (Finset.card_le_univ (C.ands j)).trans_eq (Fintype.card_fin r)
    calc (∑ j : Fin t, (F j).length)
        ≤ ∑ _j : Fin t, r := Finset.sum_le_sum fun j _ ↦ hcard j
      _ = r * t := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
          Nat.mul_comm]
      _ ≤ 2 * (r * t) := Nat.le_mul_of_pos_left (r * t) (by omega)
      _ = 2 * r * t := (Nat.mul_assoc 2 r t).symm

end Papers.lipics_mfcs_2022_47

end
