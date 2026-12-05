module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pascal Baumann, Moses Ganardi, Ramanathan
   S. Thinniyam, Georg Zetzsche, "Existential Definability over the Subword Ordering",
   arXiv:2210.15642, https://arxiv.org/abs/2210.15642, DOI:
   https://doi.org/10.46298/lmcs-19(4:35)2023. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_15642.HartmanisHopcroft
public import TauCeti.Computability.Hierarchy.One

import CslibFrontier.Foundations.Computability.ComputablePred
import Mathlib.Computability.PartrecCode
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases

/-!
# Binary encoding, Theorem `thm:GPRM`, soundness, and Main Theorem `thm:main` (Section 3, Step VI)

This module completes Section 3 of Baumann–Ganardi–Thinniyam–Zetzsche and proves the main
characterization unconditionally under standard Lean axioms:

* **Lemma `lem:encoding`** (`sigma1_binary_encoding`): for `|A| ≥ 3`, the injective binary-subset
  encoding `binEncode : A* → ({a, b}*)^{choose |A| 2}` is `Σ₁`-definable over `basicConsts A`.
* **Theorem `thm:GPRM`** (`sigma1_re_of_card_ge_three`): for `|A| ≥ 3`, every recursively
  enumerable relation `R ⊆ (A*)^k` is `Σ₁`-definable over `basicConsts A` (and hence over `A`).
* **Arithmetical-hierarchy soundness** (`sigmaDefinableWith_isSigma`, `piDefinableWith_isPi`,
  `sigmaDefinableWith_rePred`): for any `[Primcodable A]` and any constant set `S ⊆ A*`,
  every `Σᵢ`-definable (resp. `Πᵢ`-definable) relation over `(A*, ≼, (w)_{w ∈ S})` lies in
  `Σᵢ⁰` (resp. `Πᵢ⁰`), and in particular every `Σ₁`-definable relation is recursively enumerable.
* **Theorem `thm:main`** (`sigma1_definable_iff_rePred`, `lang_sigma1_definable_iff_rePred`):
  for `|A| ≥ 3`, a `k`-ary relation (resp. language) over `A*` is `Σ₁`-definable in
  `(A*, ≼, (w)_{w ∈ A*})` if and only if it is recursively enumerable.
-/

public section

namespace Papers.arxiv_2210_15642

open FirstOrder FirstOrder.Language

section BinaryEncodingAndGPRM

variable {A : Type*}

private theorem proj_congr_set {B C : Set A} [DecidablePred (· ∈ B)] [DecidablePred (· ∈ C)]
    (hBC : B = C) (w : List A) : proj B w = proj C w := by
  induction w with
  | nil => simp
  | cons x xs ih =>
    rw [show x :: xs = [x] ++ xs from rfl, proj_append, proj_append, ih]
    by_cases hx : x ∈ B
    · rw [proj_singleton_of_mem hx, proj_singleton_of_mem (hBC ▸ hx)]
    · rw [proj_singleton_of_not_mem hx, proj_singleton_of_not_mem (hBC ▸ hx)]

private theorem snoc2_zero (v : Fin 2 → List A) (w : List A) :
    Fin.snoc (α := fun _ => List A) v w 0 = v 0 :=
  Fin.snoc_castSucc (α := fun _ => List A) w v 0

private theorem snoc2_one (v : Fin 2 → List A) (w : List A) :
    Fin.snoc (α := fun _ => List A) v w 1 = v 1 :=
  Fin.snoc_castSucc (α := fun _ => List A) w v 1

private theorem snoc2_two (v : Fin 2 → List A) (w : List A) :
    Fin.snoc (α := fun _ => List A) v w 2 = w :=
  Fin.snoc_last (α := fun _ => List A) w v

/-- Binary renaming fixing a shared letter `sep`: maps `c ↦ d` and `sep ↦ sep` on `{c, sep}*`. -/
private theorem sigma1_binary_renaming_fix [Finite A] [DecidableEq A] {c d sep : A}
    (hcd : c ≠ d) (hcs : c ≠ sep) (hds : d ≠ sep) :
    SigmaDefinableWith (basicConsts A) 1 (fun v : Fin 2 → List A =>
      v 0 ∈ Subalphabet ({c, sep} : Set A) ∧
      v 1 = (v 0).map fun x => if x = c then d else x) := by
  let _ := Fintype.ofFinite A
  have hcard2 : 2 ≤ Fintype.card A := by
    have : ({c, d} : Finset A).card ≤ Fintype.card A := Finset.card_le_univ _
    rw [Finset.card_pair hcd] at this; exact this
  have hBody :=
    ((sigma1_ab_sep_star hcd hcs hds).comp (k := 3) ![2]).and
      (((sigma1_proj_eq hcard2 ({c, sep} : Set A)).comp (k := 3) ![2, 0]).and
        ((sigma1_proj_eq hcard2 ({d, sep} : Set A)).comp (k := 3) ![2, 1]))
  refine hBody.exists_last.of_iff fun v => ?_
  have hproj_cd_c : proj ({c, sep} : Set A) [c, d] = [c] := by
    rw [show ([c, d] : List A) = [c] ++ [d] from rfl, proj_append,
      proj_singleton_of_mem (Or.inl rfl),
      proj_singleton_of_not_mem (by simp [hcd.symm, hds]), List.append_nil]
  have hproj_cd_d : proj ({d, sep} : Set A) [c, d] = [d] := by
    rw [show ([c, d] : List A) = [c] ++ [d] from rfl, proj_append,
      proj_singleton_of_not_mem (by simp [hcd, hcs]),
      proj_singleton_of_mem (Or.inl rfl), List.nil_append]
  have hproj_sep_c : proj ({c, sep} : Set A) [sep] = [sep] :=
    proj_singleton_of_mem (Or.inr rfl)
  have hproj_sep_d : proj ({d, sep} : Set A) [sep] = [sep] :=
    proj_singleton_of_mem (Or.inr rfl)
  constructor
  · rintro ⟨w, hw, hp0, hp1⟩
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
      snoc2_zero, snoc2_one, snoc2_two] at hw hp0 hp1
    obtain ⟨L, rfl, hL⟩ := Language.mem_kstar.mp hw
    refine ⟨hp0 ▸ proj_mem_subalphabet ({c, sep} : Set A) L.flatten, ?_⟩
    rw [hp0, hp1]
    clear hw hp0 hp1
    induction L with
    | nil => simp
    | cons t ts ih =>
      simp only [List.flatten_cons, proj_append, List.map_append]
      rw [ih fun x hx => hL x (List.mem_cons_of_mem _ hx)]
      congr 1
      have ht := hL t List.mem_cons_self
      rcases ht with rfl | rfl
      · rw [hproj_cd_c, hproj_cd_d]; simp
      · rw [hproj_sep_c, hproj_sep_d]; simp [hcs.symm]
  · rintro ⟨hv0, hv1⟩
    let w : List A := ((v 0).map fun x => if x = c then [c, d] else [sep]).flatten
    refine ⟨w, ?_, ?_, ?_⟩
    · simp only [Function.comp_apply, Matrix.cons_val_zero, Fin.isValue, snoc2_two]
      refine Language.mem_kstar.mpr ⟨(v 0).map fun x => if x = c then [c, d] else [sep], rfl, ?_⟩
      intro t ht
      obtain ⟨x, _, rfl⟩ := List.mem_map.mp ht
      split_ifs
      · exact Or.inl rfl
      · exact Or.inr rfl
    · simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
        snoc2_zero, snoc2_two, w]
      suffices ∀ u : List A, u ∈ Subalphabet ({c, sep} : Set A) →
          proj ({c, sep} : Set A) ((u.map fun x => if x = c then [c, d] else [sep]).flatten) =
            u from
        (this (v 0) hv0).symm
      intro u
      induction u with
      | nil => intro _; simp
      | cons x xs ih =>
        intro hu
        have hx : x = c ∨ x = sep := mem_subalphabet_iff.mp hu x List.mem_cons_self
        have hxs : xs ∈ Subalphabet ({c, sep} : Set A) := by
          rw [mem_subalphabet_iff]
          exact fun y hy => mem_subalphabet_iff.mp hu y (List.mem_cons_of_mem x hy)
        simp only [List.map_cons, List.flatten_cons, proj_append, ih hxs]
        rcases hx with rfl | rfl
        · simp [hproj_cd_c]
        · simp [hcs.symm, hproj_sep_c]
    · simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
        snoc2_one, snoc2_two, w]
      rw [hv1]
      suffices ∀ u : List A, u ∈ Subalphabet ({c, sep} : Set A) →
          proj ({d, sep} : Set A) ((u.map fun x => if x = c then [c, d] else [sep]).flatten) =
            u.map fun x => if x = c then d else x from (this (v 0) hv0).symm
      intro u
      induction u with
      | nil => intro _; simp
      | cons x xs ih =>
        intro hu
        have hx : x = c ∨ x = sep := mem_subalphabet_iff.mp hu x List.mem_cons_self
        have hxs : xs ∈ Subalphabet ({c, sep} : Set A) := by
          rw [mem_subalphabet_iff]
          exact fun y hy => mem_subalphabet_iff.mp hu y (List.mem_cons_of_mem x hy)
        simp only [List.map_cons, List.flatten_cons, proj_append, ih hxs]
        rcases hx with rfl | rfl
        · simp [hproj_cd_d]
        · simp [hcs.symm, hproj_sep_d]

/-- Renaming `(c₁, c₂) ↦ (d₁, d₂)` on `{c₁, c₂}*` as a word morphism. -/
private def rename2 (c₁ d₁ d₂ : A) [DecidableEq A] (u : List A) : List A :=
  u.map fun x => if x = c₁ then d₁ else d₂

private theorem rename2_mem_subalphabet [DecidableEq A] (c₁ d₁ d₂ : A) (u : List A) :
    rename2 c₁ d₁ d₂ u ∈ Subalphabet ({d₁, d₂} : Set A) := by
  rw [mem_subalphabet_iff]
  intro x hx
  obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
  split_ifs <;> simp

private theorem rename2_comp [DecidableEq A] {c₁ c₂ e₁ e₂ d₁ d₂ : A} (he : e₁ ≠ e₂)
    {u : List A} (hu : u ∈ Subalphabet ({c₁, c₂} : Set A)) :
    rename2 e₁ d₁ d₂ (rename2 c₁ e₁ e₂ u) = rename2 c₁ d₁ d₂ u := by
  simp only [rename2, List.map_map, Function.comp_def]
  refine List.map_congr_left fun x hx => ?_
  rcases mem_subalphabet_iff.mp hu x hx with rfl | rfl
  · simp
  · by_cases hxc : x = c₁
    · simp [hxc]
    · simp [hxc, he.symm]

private theorem sigma1_rename2_fix2 [Finite A] [DecidableEq A] {c₁ d₁ sep : A}
    (hcs : c₁ ≠ sep) (hds : d₁ ≠ sep) :
    SigmaDefinableWith (basicConsts A) 1 (fun v : Fin 2 → List A =>
      v 0 ∈ Subalphabet ({c₁, sep} : Set A) ∧ v 1 = rename2 c₁ d₁ sep (v 0)) := by
  let _ := Fintype.ofFinite A
  by_cases hcd : c₁ = d₁
  · subst hcd
    refine ((sigma1_subalphabet ({c₁, sep} : Set A)).comp (k := 2) ![0]).and
      (SigmaDefinableWith.var_eq (S := basicConsts A) (i := 1) 1 0) |>.of_iff fun v => ?_
    simp only [Function.comp_apply, Matrix.cons_val_zero, Fin.isValue, and_congr_right_iff]
    intro hv0
    have hid : rename2 c₁ c₁ sep (v 0) = v 0 := by
      unfold rename2
      conv_rhs => rw [← List.map_id (v 0)]
      refine List.map_congr_left fun x hx => ?_
      rcases mem_subalphabet_iff.mp hv0 x hx with rfl | rfl <;> simp [hcs.symm]
    rw [hid]
  · refine (sigma1_binary_renaming_fix hcd hcs hds).of_iff fun v => ?_
    simp only [and_congr_right_iff]
    intro hv0
    have heq : (v 0).map (fun x => if x = c₁ then d₁ else x) = rename2 c₁ d₁ sep (v 0) := by
      unfold rename2
      refine List.map_congr_left fun x hx => ?_
      rcases mem_subalphabet_iff.mp hv0 x hx with rfl | rfl <;> simp [hcs.symm]
    rw [heq]

private theorem sigma1_rename2_fix1 [Finite A] [DecidableEq A] {sep c₂ d₂ : A}
    (hsc : sep ≠ c₂) (hsd : sep ≠ d₂) :
    SigmaDefinableWith (basicConsts A) 1 (fun v : Fin 2 → List A =>
      v 0 ∈ Subalphabet ({sep, c₂} : Set A) ∧ v 1 = rename2 sep sep d₂ (v 0)) := by
  refine (sigma1_rename2_fix2 hsc.symm hsd.symm).of_iff fun v => ?_
  have hset : ({c₂, sep} : Set A) = ({sep, c₂} : Set A) := Set.pair_comm c₂ sep
  rw [hset]
  simp only [and_congr_right_iff]
  intro hv0
  have heq : rename2 c₂ d₂ sep (v 0) = rename2 sep sep d₂ (v 0) := by
    unfold rename2
    refine List.map_congr_left fun x hx => ?_
    rcases mem_subalphabet_iff.mp hv0 x hx with rfl | rfl <;> simp [hsc, hsc.symm]
  rw [heq]

private theorem sigma1_rename2_comp [DecidableEq A] {c₁ c₂ e₁ e₂ d₁ d₂ : A} (he : e₁ ≠ e₂)
    (h₁ : SigmaDefinableWith (basicConsts A) 1 (fun v : Fin 2 → List A =>
      v 0 ∈ Subalphabet ({c₁, c₂} : Set A) ∧ v 1 = rename2 c₁ e₁ e₂ (v 0)))
    (h₂ : SigmaDefinableWith (basicConsts A) 1 (fun v : Fin 2 → List A =>
      v 0 ∈ Subalphabet ({e₁, e₂} : Set A) ∧ v 1 = rename2 e₁ d₁ d₂ (v 0))) :
    SigmaDefinableWith (basicConsts A) 1 (fun v : Fin 2 → List A =>
      v 0 ∈ Subalphabet ({c₁, c₂} : Set A) ∧ v 1 = rename2 c₁ d₁ d₂ (v 0)) := by
  refine ((h₁.comp (k := 3) ![0, 2]).and (h₂.comp (k := 3) ![2, 1])).exists_last.of_iff fun v => ?_
  constructor
  · rintro ⟨w, ⟨hv0, hw⟩, ⟨_, hv1⟩⟩
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
      snoc2_zero, snoc2_one, snoc2_two] at hv0 hw hv1 ⊢
    exact ⟨hv0, by rw [hv1, hw, rename2_comp he hv0]⟩
  · rintro ⟨hv0, hv1⟩
    refine ⟨rename2 c₁ e₁ e₂ (v 0), ?_⟩
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
      snoc2_zero, snoc2_one, snoc2_two]
    exact ⟨⟨hv0, trivial⟩,
      ⟨rename2_mem_subalphabet c₁ e₁ e₂ (v 0), by rw [hv1, rename2_comp he hv0]⟩⟩

/-- Every binary renaming `(c₁, c₂) ↦ (d₁, d₂)` over an alphabet `A` with `|A| ≥ 3` is
`Σ₁`-definable over `basicConsts A` (proof of Lemma `lem:encoding`). -/
private theorem sigma1_binary_renaming [Fintype A] [DecidableEq A] (hcard : 3 ≤ Fintype.card A)
    {c₁ c₂ d₁ d₂ : A} (hc : c₁ ≠ c₂) (hd : d₁ ≠ d₂) :
    SigmaDefinableWith (basicConsts A) 1 (fun v : Fin 2 → List A =>
      v 0 ∈ Subalphabet ({c₁, c₂} : Set A) ∧ v 1 = rename2 c₁ d₁ d₂ (v 0)) := by
  by_cases h1 : c₂ ≠ d₁
  · exact sigma1_rename2_comp h1.symm
      (sigma1_rename2_fix2 hc h1.symm)
      (sigma1_rename2_fix1 h1.symm hd)
  · by_cases h2 : c₁ ≠ d₂
    · exact sigma1_rename2_comp h2
        (sigma1_rename2_fix1 hc h2)
        (sigma1_rename2_fix2 h2 hd)
    · push Not at h1 h2
      subst h1; subst h2
      have hlt : ({c₁, c₂} : Finset A).card < Fintype.card A := by
        rw [Finset.card_pair hc]; omega
      obtain ⟨e, _, he_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he_not
      have he1 : e ≠ c₁ := he_not.1
      have he2 : e ≠ c₂ := he_not.2
      exact sigma1_rename2_comp he1
        (sigma1_rename2_comp he2
          (sigma1_rename2_fix2 hc he2)
          (sigma1_rename2_fix1 he2 he1))
        (sigma1_rename2_fix2 he1 hc.symm)

/-- Canonical ordered pair extracted from a 2-element subset of `A`. -/
private noncomputable def pairFirst (s : { s : Finset A // s.card = 2 }) : A :=
  let _ := Classical.decEq A
  (Finset.card_eq_two.mp s.2).choose

private noncomputable def pairSecond (s : { s : Finset A // s.card = 2 }) : A :=
  let _ := Classical.decEq A
  (Finset.card_eq_two.mp s.2).choose_spec.choose

private theorem pair_ne (s : { s : Finset A // s.card = 2 }) : pairFirst s ≠ pairSecond s := by
  classical
  exact (Finset.card_eq_two.mp s.2).choose_spec.choose_spec.1

private theorem pair_eq_set (s : { s : Finset A // s.card = 2 }) :
    (s.val : Set A) = {pairFirst s, pairSecond s} := by
  let _ := Classical.decEq A
  have h : s.val = {pairFirst s, pairSecond s} :=
    (Finset.card_eq_two.mp s.2).choose_spec.choose_spec.2
  rw [h]; simp

private theorem card_binary_subsets [Fintype A] :
    Fintype.card { s : Finset A // s.card = 2 } = Nat.choose (Fintype.card A) 2 := by
  classical
  rw [Fintype.card_subtype]
  have h : Finset.filter (fun s : Finset A => s.card = 2) Finset.univ =
      Finset.powersetCard 2 (Finset.univ : Finset A) := by
    ext s; simp [Finset.mem_powersetCard]
  rw [h, Finset.card_powersetCard, Finset.card_univ]

/-- Canonical enumeration of all 2-element subsets of `A` by `Fin (choose |A| 2)`. -/
private noncomputable def binarySubsetEquiv [Fintype A] :
    Fin (Nat.choose (Fintype.card A) 2) ≃ { s : Finset A // s.card = 2 } :=
  (Fintype.equivFinOfCardEq card_binary_subsets).symm

/-- The encoding function `e : A* → ({a, b}*)^{choose |A| 2}` of Section 3, Step VI:
projects `u` onto each 2-element subset of `A` and renames it bijectively into `{a, b}`. -/
noncomputable def binEncode [Fintype A] (a b : A) (u : List A) :
    Fin (Nat.choose (Fintype.card A) 2) → List A :=
  let _ := Classical.decEq A
  fun i =>
    let s := binarySubsetEquiv i
    rename2 (pairFirst s) a b (proj (s.val : Set A) u)

theorem binEncode_mem_subalphabet [Fintype A] (a b : A) (u : List A)
    (i : Fin (Nat.choose (Fintype.card A) 2)) :
    binEncode a b u i ∈ Subalphabet ({a, b} : Set A) := by
  classical
  exact rename2_mem_subalphabet _ a b _

/-- The binary-subset encoding `binEncode` is injective (by Lemma `lem:binaryprojections`). -/
theorem binEncode_injective [Fintype A] (hcard : 2 ≤ Fintype.card A) {a b : A} (hab : a ≠ b) :
    Function.Injective (binEncode a b) := by
  classical
  intro u v huv
  refine eq_of_binary_proj hcard fun x y hxy => ?_
  let s : { s : Finset A // s.card = 2 } := ⟨{x, y}, Finset.card_pair hxy⟩
  let i := (binarySubsetEquiv (A := A)).symm s
  have hi : binarySubsetEquiv i = s := Equiv.apply_symm_apply _ s
  have heq := congrFun huv i
  simp only [binEncode, hi] at heq
  have hs_set : (s.val : Set A) = {pairFirst s, pairSecond s} := pair_eq_set s
  have hpu : proj (s.val : Set A) u ∈ Subalphabet ({pairFirst s, pairSecond s} : Set A) :=
    hs_set ▸ proj_mem_subalphabet _ u
  have hpv : proj (s.val : Set A) v ∈ Subalphabet ({pairFirst s, pairSecond s} : Set A) :=
    hs_set ▸ proj_mem_subalphabet _ v
  have hinj : ∀ (w₁ w₂ : List A),
      w₁ ∈ Subalphabet ({pairFirst s, pairSecond s} : Set A) →
      w₂ ∈ Subalphabet ({pairFirst s, pairSecond s} : Set A) →
      rename2 (pairFirst s) a b w₁ = rename2 (pairFirst s) a b w₂ → w₁ = w₂ := by
    intro w₁
    induction w₁ with
    | nil => intro w₂ _ _ h; cases w₂ with | nil => rfl | cons _ _ => simp [rename2] at h
    | cons c₁ t₁ ih =>
      intro w₂ hw₁ hw₂ h
      cases w₂ with
      | nil => simp [rename2] at h
      | cons c₂ t₂ =>
        simp only [rename2, List.map_cons, List.cons.injEq] at h
        have hc₁ := mem_subalphabet_iff.mp hw₁ c₁ List.mem_cons_self
        have hc₂ := mem_subalphabet_iff.mp hw₂ c₂ List.mem_cons_self
        have hc : c₁ = c₂ := by
          rcases hc₁ with rfl | rfl <;> rcases hc₂ with rfl | rfl
          · rfl
          · exfalso; simp only [ite_true, Ne.symm (pair_ne s), ite_false] at h; exact hab h.1
          · exfalso; simp only [ite_true, Ne.symm (pair_ne s), ite_false] at h; exact hab h.1.symm
          · rfl
        have ht₁ : t₁ ∈ Subalphabet ({pairFirst s, pairSecond s} : Set A) := by
          rw [mem_subalphabet_iff]
          exact fun z hz => mem_subalphabet_iff.mp hw₁ z (List.mem_cons_of_mem c₁ hz)
        have ht₂ : t₂ ∈ Subalphabet ({pairFirst s, pairSecond s} : Set A) := by
          rw [mem_subalphabet_iff]
          exact fun z hz => mem_subalphabet_iff.mp hw₂ z (List.mem_cons_of_mem c₂ hz)
        exact congrArg₂ List.cons hc (ih t₂ ht₁ ht₂ h.2)
  have hproj_eq := hinj _ _ hpu hpv heq
  have hs_xy : (s.val : Set A) = ({x, y} : Set A) := by simp [s]
  rw [← proj_congr_set hs_xy u, ← proj_congr_set hs_xy v]
  exact hproj_eq

/-- The binary-subset encoding `binEncode` is primitive recursive. -/
private theorem primrec_binEncode [Fintype A] [Primcodable A] (a b : A) :
    Primrec (binEncode a b) := by
  classical
  have hcoord : ∀ i : Fin (Nat.choose (Fintype.card A) 2),
      Primrec fun u : List A => binEncode a b u i := by
    intro i
    let s := binarySubsetEquiv i
    have hpred : PrimrecPred (fun x : A => x ∈ (s.val : Set A)) :=
      (Primrec.eq.comp (Primrec.dom_finite (f := fun x : A => decide (x ∈ (s.val : Set A))))
        (Primrec.const true)).of_eq fun x => by simp
    have hproj : Primrec fun u : List A => proj (s.val : Set A) u := by
      refine (Primrec.listFilter hpred).of_eq fun u => ?_
      induction u with
      | nil => simp
      | cons x xs ih =>
        rw [show proj (s.val : Set A) (x :: xs) =
          proj (s.val : Set A) [x] ++ proj (s.val : Set A) xs from proj_append _ [x] xs]
        rw [List.filter_cons]
        by_cases hx : x ∈ (s.val : Set A)
        · simp only [decide_eq_true hx, ite_true, proj_singleton_of_mem hx, List.singleton_append,
            ih]
        · simp only [decide_eq_false hx, Bool.false_eq_true, ite_false,
            proj_singleton_of_not_mem hx, List.nil_append, ih]
    have hren : Primrec fun x : A => if x = pairFirst s then a else b := Primrec.dom_finite _
    have hmap : Primrec fun u : List A => rename2 (pairFirst s) a b (proj (s.val : Set A) u) :=
      Primrec.list_map hproj (hren.comp Primrec.snd).to₂
    exact hmap.of_eq fun u => rfl
  exact Primrec.fin_curry.mpr (Primrec.fin_curry₁.mpr hcoord).swap

/-- **Lemma `lem:encoding`** (Section 3, Step VI):
If `|A| ≥ 3` and `a ≠ b ∈ A`, the graph of the binary-subset encoding
`binEncode a b : A* → ({a, b}*)^{choose |A| 2}` is `Σ₁`-definable over `basicConsts A`
(and hence over `A`). -/
theorem sigma1_binary_encoding [Fintype A] (hcard : 3 ≤ Fintype.card A) {a b : A} (hab : a ≠ b) :
    SigmaDefinableWith (basicConsts A) 1
      (fun v : Fin (Nat.choose (Fintype.card A) 2 + 1) → List A =>
        ∀ i : Fin (Nat.choose (Fintype.card A) 2), v i.succ = binEncode a b (v 0) i) := by
  classical
  have hcard2 : 2 ≤ Fintype.card A := by omega
  have hcoord : ∀ i : Fin (Nat.choose (Fintype.card A) 2),
      SigmaDefinableWith (basicConsts A) 1 (fun v : Fin 2 → List A =>
        v 1 = binEncode a b (v 0) i) := by
    intro i
    let s := binarySubsetEquiv i
    have hren := sigma1_binary_renaming hcard (pair_ne s) hab
    have hproj := sigma1_proj_eq hcard2 (s.val : Set A)
    have hBody := (hproj.comp (k := 3) ![0, 2]).and (hren.comp (k := 3) ![2, 1])
    refine hBody.exists_last.of_iff fun v => ?_
    constructor
    · rintro ⟨w, hp, _, hr⟩
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
        snoc2_zero, snoc2_one, snoc2_two] at hp hr
      rw [hr, hp]
      rfl
    · intro hv1
      refine ⟨proj (s.val : Set A) (v 0), ?_⟩
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
        snoc2_zero, snoc2_one, snoc2_two]
      refine ⟨trivial, (pair_eq_set s) ▸ proj_mem_subalphabet (s.val : Set A) (v 0), ?_⟩
      rw [hv1]
      rfl
  have hAll := SigmaDefinableWith.finset_all (S := basicConsts A) (i := 1)
    (Finset.univ : Finset (Fin (Nat.choose (Fintype.card A) 2)))
    (fun i _ => (hcoord i).comp (k := Nat.choose (Fintype.card A) 2 + 1) ![0, i.succ])
  refine hAll.of_iff fun v => ?_
  simp only [Finset.mem_univ, forall_true_left, Function.comp_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Fin.isValue]

/-- **Theorem `thm:GPRM`** (Section 3, Step VI):
Let `A` be a finite alphabet with `|A| ≥ 3`. Every recursively enumerable relation `R ⊆ (A*)^k`
is `Σ₁`-definable over `basicConsts A` (and hence over `(A*, ≼, (w)_{w ∈ A*})`). -/
theorem sigma1_re_of_card_ge_three [Fintype A] [Primcodable A]
    (hcard : 3 ≤ Fintype.card A) {k : ℕ} {R : (Fin k → List A) → Prop} (hRE : REPred R) :
    SigmaDefinableWith (basicConsts A) 1 R := by
  classical
  have hcard2 : 2 ≤ Fintype.card A := by omega
  have hpos : 0 < Fintype.card A := by omega
  let eA : Fin (Fintype.card A) ≃ A := (Fintype.equivFin A).symm
  let a : A := eA ⟨0, by omega⟩
  let b : A := eA ⟨1, by omega⟩
  have hab : a ≠ b := fun h => by
    have := eA.injective h
    simp [Fin.ext_iff] at this
  let m := Nat.choose (Fintype.card A) 2
  let enc : List A → Fin m → List A := binEncode a b
  have henc_inj : Function.Injective enc := binEncode_injective hcard2 hab
  let eR : (Fin (k * m) → List A) → Prop := fun z =>
    ∃ w : Fin k → List A, R w ∧ ∀ (i : Fin k) (j : Fin m), z (finProdFinEquiv (i, j)) = enc (w i) j
  have heR_sub : ∀ z, eR z → ∀ t, z t ∈ Subalphabet ({a, b} : Set A) := by
    rintro z ⟨w, _, hw⟩ t
    obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective t
    rw [hw i j]
    exact binEncode_mem_subalphabet a b (w i) j
  have heR_re : REPred eR := by
    obtain ⟨c, hc⟩ := rePred_iff_exists_code.mp hRE
    let encW : (Fin k → List A) → ℕ := @Encodable.encode (Fin k → List A) Primcodable.toEncodable
    have hcomp : ComputablePred (Function.uncurry fun (z : Fin (k * m) → List A)
        (p : (Fin k → List A) × ℕ) =>
        (∀ (i : Fin k) (j : Fin m), z (finProdFinEquiv (i, j)) = enc (p.1 i) j) ∧
        (Nat.Partrec.Code.evaln p.2 c (encW p.1)).isSome) := by
      have h1 : ComputablePred fun q : (Fin (k * m) → List A) × ((Fin k → List A) × ℕ) =>
          ∀ (i : Fin k) (j : Fin m), q.1 (finProdFinEquiv (i, j)) = enc (q.2.1 i) j := by
        have hpair : ∀ ij : Fin k × Fin m,
            ComputablePred fun q : (Fin (k * m) → List A) × ((Fin k → List A) × ℕ) =>
              q.1 (finProdFinEquiv ij) = enc (q.2.1 ij.1) ij.2 := by
          intro ij
          have hl : Primrec fun q : (Fin (k * m) → List A) × ((Fin k → List A) × ℕ) =>
              q.1 (finProdFinEquiv ij) :=
            Primrec.fin_app.comp Primrec.fst (Primrec.const (finProdFinEquiv ij))
          have hr : Primrec fun q : (Fin (k * m) → List A) × ((Fin k → List A) × ℕ) =>
              enc (q.2.1 ij.1) ij.2 :=
            Primrec.fin_app.comp
              ((primrec_binEncode a b).comp
                (Primrec.fin_app.comp (Primrec.fst.comp Primrec.snd) (Primrec.const ij.1)))
              (Primrec.const ij.2)
          exact (Primrec.eq.comp hl hr).computablePred
        have hlist : ∀ l : List (Fin k × Fin m),
            ComputablePred fun q : (Fin (k * m) → List A) × ((Fin k → List A) × ℕ) =>
              ∀ ij ∈ l, q.1 (finProdFinEquiv ij) = enc (q.2.1 ij.1) ij.2 := by
          intro l
          induction l with
          | nil =>
            have htrue : ComputablePred
                (fun _ : (Fin (k * m) → List A) × ((Fin k → List A) × ℕ) => True) :=
              ComputablePred.computable_iff.mpr
                ⟨fun _ => true, Computable.const true, by funext _; simp⟩
            exact htrue.of_eq fun _ => by simp
          | cons ij rest ih =>
            exact ((hpair ij).and ih).of_eq fun q => by simp
        refine (hlist (Finset.univ : Finset (Fin k × Fin m)).toList).of_eq fun q => ?_
        simp only [Finset.mem_toList, Finset.mem_univ, forall_true_left, Prod.forall]
      have h2 : ComputablePred fun q : (Fin (k * m) → List A) × ((Fin k → List A) × ℕ) =>
          (Nat.Partrec.Code.evaln q.2.2 c (encW q.2.1)).isSome := by
        have hev : Primrec fun q : (Fin (k * m) → List A) × ((Fin k → List A) × ℕ) =>
            (Nat.Partrec.Code.evaln q.2.2 c (encW q.2.1)).isSome :=
          Primrec.option_isSome.comp
            ((Nat.Partrec.Code.primrec_evaln.comp
              (Primrec.pair
                (Primrec.pair (Primrec.snd.comp Primrec.snd) (Primrec.const c))
                (Primrec.encode.comp (Primrec.fst.comp Primrec.snd)))).of_eq fun _ => rfl)
        exact ComputablePred.computable_iff.mpr ⟨_, hev.to_comp, rfl⟩
      exact h1.and h2
    refine (ComputablePred.rePred_exists hcomp).of_eq fun z => ?_
    constructor
    · rintro ⟨⟨w, n⟩, heq, hsome⟩
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hsome
      exact ⟨w, (hc w).mpr (Part.dom_iff_mem.mpr
        ⟨y, Nat.Partrec.Code.evaln_sound (Option.mem_def.mpr hy)⟩), heq⟩
    · rintro ⟨w, hRw, heq⟩
      obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp ((hc w).mp hRw)
      obtain ⟨n, hn⟩ := Nat.Partrec.Code.evaln_complete.mp hy
      exact ⟨(w, n), heq, Option.isSome_iff_exists.mpr ⟨y, Option.mem_def.mp hn⟩⟩
  have heR_def : SigmaDefinableWith (basicConsts A) 1 eR :=
    sigma1_re_binary hcard hab heR_sub heR_re
  have hEnc_def := sigma1_binary_encoding hcard hab
  have hEncAll : SigmaDefinableWith (basicConsts A) 1
      (fun u : Fin (k + k * m) → List A =>
        ∀ (i : Fin k) (j : Fin m),
          u (Fin.natAdd k (finProdFinEquiv (i, j))) = enc (u (Fin.castAdd (k * m) i)) j) := by
    have hOne : ∀ i : Fin k, SigmaDefinableWith (basicConsts A) 1
        (fun u : Fin (k + k * m) → List A =>
          ∀ j : Fin m,
            u (Fin.natAdd k (finProdFinEquiv (i, j))) = enc (u (Fin.castAdd (k * m) i)) j) := by
      intro i
      let idx : Fin (m + 1) → Fin (k + k * m) := fun t =>
        Fin.cases (Fin.castAdd (k * m) i) (fun j => Fin.natAdd k (finProdFinEquiv (i, j))) t
      refine (hEnc_def.comp idx).of_iff fun u => ?_
      simp [idx, enc, m]
    refine (SigmaDefinableWith.finset_all Finset.univ fun i _ => hOne i).of_iff fun u => ?_
    simp
  have hTail : SigmaDefinableWith (basicConsts A) 1
      (fun u : Fin (k + k * m) → List A => eR (fun t => u (Fin.natAdd k t))) :=
    heR_def.comp (fun t => Fin.natAdd k t)
  refine ((hEncAll.and hTail).exists_append (m := k * m)).of_iff fun w => ?_
  constructor
  · rintro ⟨z, hze, w', hRw', hw'⟩
    have hww' : w = w' := by
      funext i
      apply henc_inj
      funext j
      have h1 := hze i j
      simp only [Fin.append_left, Fin.append_right] at h1
      have h2 := hw' i j
      simp only [Fin.append_right] at h2
      rw [← h1, h2]
    rwa [hww']
  · intro hRw
    let z : Fin (k * m) → List A := fun t =>
      enc (w (finProdFinEquiv.symm t).1) (finProdFinEquiv.symm t).2
    refine ⟨z, ?_, w, hRw, ?_⟩
    · intro i j
      simp only [z, Fin.append_left, Fin.append_right, Equiv.symm_apply_apply]
    · intro i j
      simp only [z, Fin.append_right, Equiv.symm_apply_apply]

end BinaryEncodingAndGPRM

section SoundnessAndMainTheorem

variable {A : Type*}

/-- Single-step state transition for deciding `u.Sublist v` by folding over `v`. -/
private def eatHead [DecidableEq A] (x : A) : List A → List A
  | [] => []
  | y :: ys => if x = y then ys else y :: ys

private theorem eatHead_nil [DecidableEq A] (x : A) : eatHead x [] = [] := rfl

private theorem eatHead_cons [DecidableEq A] (x y : A) (ys : List A) :
    eatHead x (y :: ys) = if x = y then ys else y :: ys := rfl

private theorem sublist_iff_foldl_eatHead [DecidableEq A] (v u : List A) :
    u.Sublist v ↔ v.foldl (fun rem x => eatHead x rem) u = [] := by
  induction v generalizing u with
  | nil => simp
  | cons x v' ih =>
    cases u with
    | nil =>
      rw [List.foldl_cons, eatHead_nil]
      simp only [List.nil_sublist, true_iff]
      exact (ih []).mp (List.nil_sublist v')
    | cons y u' =>
      rw [List.foldl_cons, eatHead_cons]
      by_cases hxy : x = y
      · subst hxy
        rw [ite_eq_left_iff.mpr fun h => absurd rfl h, ← ih u']
        exact List.cons_sublist_cons
      · rw [ite_eq_right_iff.mpr fun h => absurd h hxy, ← ih (y :: u')]
        constructor
        · intro h
          cases h with
          | cons _ h' => exact h'
          | cons_cons _ _ => exact absurd rfl hxy
        · exact List.Sublist.cons x

private theorem primrecRel_sublist [Primcodable A] :
    PrimrecRel (fun u v : List A => u.Sublist v) := by
  classical
  have heat : Primrec₂ (fun (x : A) (rem : List A) => eatHead x rem) := by
    have hstep : Primrec₂ (fun (p : A × List A) (hd : A × List A) =>
        if p.1 = hd.1 then hd.2 else hd.1 :: hd.2) := by
      have hcond : Primrec fun q : (A × List A) × (A × List A) =>
          if q.1.1 = q.2.1 then q.2.2 else q.2.1 :: q.2.2 :=
        Primrec.ite
          (Primrec.eq.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
          (Primrec.snd.comp Primrec.snd)
          (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
      exact hcond.to₂
    refine (Primrec.list_casesOn Primrec.snd (Primrec.const []) hstep).of_eq fun p => ?_
    rcases p with ⟨x, rem⟩
    cases rem <;> rfl
  have hfold : Primrec fun p : List A × List A =>
      p.2.foldl (fun rem x => eatHead x rem) p.1 :=
    Primrec.list_foldl Primrec.snd Primrec.fst
      (heat.comp (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.snd)).to₂
  have hdec : PrimrecPred fun p : List A × List A =>
      p.2.foldl (fun rem x => eatHead x rem) p.1 = [] :=
    Primrec.eq.comp hfold (Primrec.const [])
  exact hdec.of_eq fun p => by simp [sublist_iff_foldl_eatHead]

/-- Every quantifier-free formula over the pure subword order `(A*, ≼)` defines a computable
predicate on `(Fin k → List A) × (Fin n → List A)`. -/
private theorem computablePred_realizeBoundedPure_of_isQF [Primcodable A] {k n : ℕ}
    {φ : Language.order.BoundedFormula (Fin k) n} (hqf : φ.IsQF) :
    ComputablePred (fun p : (Fin k → List A) × (Fin n → List A) =>
      RealizeBoundedPure φ p.1 p.2) := by
  classical
  have hlookup : ∀ i : Fin k ⊕ Fin n,
      Computable fun p : (Fin k → List A) × (Fin n → List A) => Sum.elim p.1 p.2 i := by
    intro i
    cases i with
    | inl j => exact (Primrec.fin_app.comp Primrec.fst (Primrec.const j)).to_comp
    | inr j => exact (Primrec.fin_app.comp Primrec.snd (Primrec.const j)).to_comp
  induction hqf with
  | falsum =>
    have hfalse : ComputablePred
        (fun _ : (Fin k → List A) × (Fin n → List A) => False) :=
      ComputablePred.computable_iff.mpr
        ⟨fun _ => false, Computable.const false, by funext _; simp⟩
    exact hfalse.of_eq fun p => (realizeBoundedPure_falsum p.1 p.2).symm
  | of_isAtomic hat =>
    cases hat with
    | equal t₁ t₂ =>
      obtain ⟨i, j, hij⟩ := realizeBoundedPure_equal_iff (A := A) t₁ t₂
      exact (Primrec.eq.computablePred.comp ((hlookup i).pair (hlookup j))).of_eq fun p =>
        (hij p.1 p.2).symm
    | rel R ts =>
      obtain ⟨i, j, hij⟩ := realizeBoundedPure_rel_iff (A := A) R ts
      exact (primrecRel_sublist.computablePred.comp ((hlookup i).pair (hlookup j))).of_eq fun p =>
        (hij p.1 p.2).symm
  | imp _ _ ih₁ ih₂ =>
    exact (ih₁.imp ih₂).of_eq fun p => (realizeBoundedPure_imp _ _ p.1 p.2).symm

private theorem isSigma_zero_of_computablePred {α : Type*} [Primcodable α] {p : α → Prop}
    (hp : ComputablePred p) : TauCeti.ArithmeticalHierarchy.IsSigma ∅ 0 p := by
  classical
  exact TauCeti.ArithmeticalHierarchy.isSigma_zero_iff.mpr
    ⟨fun x => decide (p x), hp.decide.computableIn, fun x => by simp⟩

private theorem isSigma_succ_exists_primcodable {α β : Type*} [Primcodable α] [Primcodable β]
    [Inhabited β] {i : ℕ} {Q : α × β → Prop}
    (hQ : TauCeti.ArithmeticalHierarchy.IsSigma ∅ (i + 1) Q) :
    TauCeti.ArithmeticalHierarchy.IsSigma ∅ (i + 1) (fun a => ∃ b : β, Q (a, b)) := by
  obtain ⟨q, hq_pi, hq_iff⟩ := TauCeti.ArithmeticalHierarchy.isSigma_succ_iff.mp hQ
  let g : ℕ → β := fun n => (Encodable.decode (α := β) n).getD default
  have hg : Computable g :=
    (Primrec.option_getD.comp Primrec.decode (Primrec.const (default : β))).to_comp
  have hcomp : Computable fun p : α × ℕ => ((p.1, g p.2.unpair.1), p.2.unpair.2) :=
    (Computable.fst.pair
        (hg.comp ((Primrec.fst.comp Primrec.unpair).comp Primrec.snd).to_comp)).pair
      ((Primrec.snd.comp Primrec.unpair).comp Primrec.snd).to_comp
  refine TauCeti.ArithmeticalHierarchy.isSigma_succ_iff.mpr
    ⟨fun p => q ((p.1, g p.2.unpair.1), p.2.unpair.2),
     hq_pi.preimage hcomp.computableIn, fun a => ?_⟩
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨m, hm⟩ := (hq_iff (a, b)).mp hb
    refine ⟨Nat.pair (Encodable.encode b) m, ?_⟩
    simpa [g, Nat.unpair_pair, Encodable.encodek] using hm
  · rintro ⟨c, hc⟩
    exact ⟨g c.unpair.1, (hq_iff (a, g c.unpair.1)).mpr ⟨c.unpair.2, hc⟩⟩

private theorem isPi_succ_forall_primcodable {α β : Type*} [Primcodable α] [Primcodable β]
    [Inhabited β] {i : ℕ} {Q : α × β → Prop}
    (hQ : TauCeti.ArithmeticalHierarchy.IsPi ∅ (i + 1) Q) :
    TauCeti.ArithmeticalHierarchy.IsPi ∅ (i + 1) (fun a => ∀ b : β, Q (a, b)) := by
  obtain ⟨q, hq_sig, hq_iff⟩ := TauCeti.ArithmeticalHierarchy.isPi_succ_iff.mp hQ
  let g : ℕ → β := fun n => (Encodable.decode (α := β) n).getD default
  have hg : Computable g :=
    (Primrec.option_getD.comp Primrec.decode (Primrec.const (default : β))).to_comp
  have hcomp : Computable fun p : α × ℕ => ((p.1, g p.2.unpair.1), p.2.unpair.2) :=
    (Computable.fst.pair
        (hg.comp ((Primrec.fst.comp Primrec.unpair).comp Primrec.snd).to_comp)).pair
      ((Primrec.snd.comp Primrec.unpair).comp Primrec.snd).to_comp
  refine TauCeti.ArithmeticalHierarchy.isPi_succ_iff.mpr
    ⟨fun p => q ((p.1, g p.2.unpair.1), p.2.unpair.2),
     hq_sig.preimage hcomp.computableIn, fun a => ?_⟩
  constructor
  · intro hall c
    exact (hq_iff (a, g c.unpair.1)).mp (hall (g c.unpair.1)) c.unpair.2
  · intro hall b
    refine (hq_iff (a, b)).mpr fun m => ?_
    have h := hall (Nat.pair (Encodable.encode b) m)
    simpa [g, Nat.unpair_pair, Encodable.encodek] using h

private theorem primrec_fin_snoc {α : Type*} [Primcodable α] (n : ℕ) :
    Primrec₂ (fun (xs : Fin n → α) (y : α) => Fin.snoc (α := fun _ => α) xs y) := by
  have hcoord : ∀ j : Fin (n + 1),
      Primrec fun p : (Fin n → α) × α => Fin.snoc (α := fun _ => α) p.1 p.2 j := by
    intro j
    refine Fin.lastCases ?_ ?_ j
    · exact Primrec.snd.of_eq fun p => (Fin.snoc_last (α := fun _ => α) p.2 p.1).symm
    · intro i
      exact (Primrec.fin_app.comp Primrec.fst (Primrec.const i)).of_eq fun p =>
        (Fin.snoc_castSucc (α := fun _ => α) p.2 p.1 i).symm
  exact Primrec.fin_curry.mpr (Primrec.fin_curry₁.mpr hcoord).swap

/-- Soundness for pure bounded formulas across all levels `i` of the quantifier-alternation
hierarchy (`Σᵢ` → `Σᵢ⁰`, `Πᵢ` → `Πᵢ⁰`). -/
private theorem isAlternating_realizeBoundedPure [Primcodable A] {k : ℕ} :
    ∀ (i : ℕ) (b : Bool) {n : ℕ} (φ : Language.order.BoundedFormula (Fin k) n),
      IsAlternatingFormula b i n φ →
      if b then
        TauCeti.ArithmeticalHierarchy.IsSigma ∅ i
          (fun p : (Fin k → List A) × (Fin n → List A) => RealizeBoundedPure φ p.1 p.2)
      else
        TauCeti.ArithmeticalHierarchy.IsPi ∅ i
          (fun p : (Fin k → List A) × (Fin n → List A) => RealizeBoundedPure φ p.1 p.2) := by
  intro i
  induction i with
  | zero =>
    intro b n φ h
    cases b with
    | true =>
      simp only [ite_true]
      exact isSigma_zero_of_computablePred
        (computablePred_realizeBoundedPure_of_isQF (isSigmaFormula_zero_iff.mp h))
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      exact TauCeti.ArithmeticalHierarchy.isPi_zero_iff.mpr
        (isSigma_zero_of_computablePred
          (computablePred_realizeBoundedPure_of_isQF (isPiFormula_zero_iff.mp h)))
  | succ i ih =>
    intro b n φ h
    cases b with
    | true =>
      simp only [ite_true]
      have h' := isSigmaFormula_succ_iff.mp h
      clear h
      induction h' with
      | @base m ψ hψ =>
        have hpi := ih false ψ hψ
        simp only [Bool.false_eq_true, ite_false] at hpi
        exact TauCeti.ArithmeticalHierarchy.isSigma_succ_iff.mpr
          ⟨fun p => RealizeBoundedPure ψ p.1.1 p.1.2,
           hpi.preimage Computable.fst.computableIn, fun _ => by simp⟩
      | @ex m ψ _ ihψ =>
        have hcomp : Computable fun p : ((Fin k → List A) × (Fin m → List A)) × List A =>
            (p.1.1, Fin.snoc (α := fun _ => List A) p.1.2 p.2) :=
          (Computable.fst.comp Computable.fst).pair
            (((primrec_fin_snoc m).comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to_comp)
        have hpre := ihψ.preimage hcomp.computableIn
        exact (isSigma_succ_exists_primcodable hpre).of_eq fun p =>
          (realizeBoundedPure_ex ψ p.1 p.2).symm
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      have h' := isPiFormula_succ_iff.mp h
      clear h
      induction h' with
      | @base m ψ hψ =>
        have hsig := ih true ψ hψ
        simp only [ite_true] at hsig
        exact TauCeti.ArithmeticalHierarchy.isPi_succ_iff.mpr
          ⟨fun p => RealizeBoundedPure ψ p.1.1 p.1.2,
           hsig.preimage Computable.fst.computableIn, fun _ => by simp⟩
      | @all m ψ _ ihψ =>
        have hcomp : Computable fun p : ((Fin k → List A) × (Fin m → List A)) × List A =>
            (p.1.1, Fin.snoc (α := fun _ => List A) p.1.2 p.2) :=
          (Computable.fst.comp Computable.fst).pair
            (((primrec_fin_snoc m).comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to_comp)
        have hpre := ihψ.preimage hcomp.computableIn
        exact (isPi_succ_forall_primcodable hpre).of_eq fun p =>
          (realizeBoundedPure_all ψ p.1 p.2).symm

/-- Every `Σᵢ`-definable relation over `(A*, ≼, (w)_{w ∈ S})` lies in `Σᵢ⁰` of the arithmetical
hierarchy (`TauCeti.ArithmeticalHierarchy.IsSigma ∅ i`). -/
theorem sigmaDefinableWith_isSigma [Primcodable A] {S : Set (List A)} {i k : ℕ}
    {R : (Fin k → List A) → Prop} (h : SigmaDefinableWith S i R) :
    TauCeti.ArithmeticalHierarchy.IsSigma ∅ i R := by
  classical
  obtain ⟨φ, hsig, hφ⟩ := h.exists_formula
  obtain ⟨cs, ψ, hψsig, hψ⟩ := exists_pure_formula_of_withConstants φ hsig
  have hpure := isAlternating_realizeBoundedPure (A := A) i true ψ hψsig
  simp only [ite_true] at hpure
  have hmap : Computable fun v : Fin k → List A =>
      (Fin.append v (fun j : Fin cs.length => (cs.get j : List A)),
       (Fin.elim0 : Fin 0 → List A)) := by
    have happ : Primrec fun v : Fin k → List A =>
        Fin.append v (fun j : Fin cs.length => (cs.get j : List A)) := by
      have hcoord : ∀ t : Fin (k + cs.length),
          Primrec fun v : Fin k → List A =>
            Fin.append v (fun j : Fin cs.length => (cs.get j : List A)) t := by
        intro t
        refine Fin.addCases ?_ ?_ t
        · intro j
          exact (Primrec.fin_app.comp Primrec.id (Primrec.const j)).of_eq fun v =>
            (Fin.append_left v (fun j : Fin cs.length => (cs.get j : List A)) j).symm
        · intro j
          exact (Primrec.const (cs.get j : List A)).of_eq fun v =>
            (Fin.append_right v (fun j : Fin cs.length => (cs.get j : List A)) j).symm
      exact Primrec.fin_curry.mpr (Primrec.fin_curry₁.mpr hcoord).swap
    exact (happ.to_comp).pair (Computable.const Fin.elim0)
  refine (hpure.preimage hmap.computableIn).of_eq fun v => ?_
  rw [hφ v, hψ v, realizePure_iff_bounded]

/-- Every `Πᵢ`-definable relation over `(A*, ≼, (w)_{w ∈ S})` lies in `Πᵢ⁰` of the arithmetical
hierarchy (`TauCeti.ArithmeticalHierarchy.IsPi ∅ i`). -/
theorem piDefinableWith_isPi [Primcodable A] {S : Set (List A)} {i k : ℕ}
    {R : (Fin k → List A) → Prop} (h : PiDefinableWith S i R) :
    TauCeti.ArithmeticalHierarchy.IsPi ∅ i R := by
  classical
  obtain ⟨φ, hpi, hφ⟩ := h.exists_formula
  obtain ⟨cs, ψ, hψpi, hψ⟩ := exists_pure_formula_of_withConstants_pi φ hpi
  have hpure := isAlternating_realizeBoundedPure (A := A) i false ψ hψpi
  simp only [Bool.false_eq_true, ite_false] at hpure
  have hmap : Computable fun v : Fin k → List A =>
      (Fin.append v (fun j : Fin cs.length => (cs.get j : List A)),
       (Fin.elim0 : Fin 0 → List A)) := by
    have happ : Primrec fun v : Fin k → List A =>
        Fin.append v (fun j : Fin cs.length => (cs.get j : List A)) := by
      have hcoord : ∀ t : Fin (k + cs.length),
          Primrec fun v : Fin k → List A =>
            Fin.append v (fun j : Fin cs.length => (cs.get j : List A)) t := by
        intro t
        refine Fin.addCases ?_ ?_ t
        · intro j
          exact (Primrec.fin_app.comp Primrec.id (Primrec.const j)).of_eq fun v =>
            (Fin.append_left v (fun j : Fin cs.length => (cs.get j : List A)) j).symm
        · intro j
          exact (Primrec.const (cs.get j : List A)).of_eq fun v =>
            (Fin.append_right v (fun j : Fin cs.length => (cs.get j : List A)) j).symm
      exact Primrec.fin_curry.mpr (Primrec.fin_curry₁.mpr hcoord).swap
    exact (happ.to_comp).pair (Computable.const Fin.elim0)
  refine (hpure.preimage hmap.computableIn).of_eq fun v => ?_
  rw [hφ v, hψ v, realizePure_iff_bounded]

/-- Every `Σ₁`-definable relation over `(A*, ≼, (w)_{w ∈ S})` is recursively enumerable. -/
theorem sigmaDefinableWith_rePred [Primcodable A] {S : Set (List A)} {k : ℕ}
    {R : (Fin k → List A) → Prop} (h : SigmaDefinableWith S 1 R) : REPred R :=
  TauCeti.ArithmeticalHierarchy.isSigma_one_empty_iff_rePred.mp (sigmaDefinableWith_isSigma h)

/-- **Theorem `thm:main`** (Section 1 / Section 3):
Let `A` be a finite alphabet with `|A| ≥ 3`. A `k`-ary relation `R ⊆ (A*)^k` is `Σ₁`-definable
in `(A*, ≼, (w)_{w ∈ A*})` if and only if `R` is recursively enumerable. -/
theorem sigma1_definable_iff_rePred [Fintype A] [Primcodable A]
    (hcard : 3 ≤ Fintype.card A) {k : ℕ} (R : (Fin k → List A) → Prop) :
    SigmaDefinable 1 R ↔ REPred R :=
  ⟨fun h => sigmaDefinableWith_rePred (sigmaDefinable_iff.mp h),
   fun hRE => (sigma1_re_of_card_ge_three hcard hRE).toSigmaDefinable⟩

/-- Unary language formulation of **Theorem `thm:main`**: for `|A| ≥ 3`, a language `L ⊆ A*` is
`Σ₁`-definable in `(A*, ≼, (w)_{w ∈ A*})` if and only if `L` is recursively enumerable. -/
theorem lang_sigma1_definable_iff_rePred [Fintype A] [Primcodable A]
    (hcard : 3 ≤ Fintype.card A) (L : Set (List A)) :
    LangSigmaDefinable 1 L ↔ REPred (fun w : List A => w ∈ L) := by
  rw [langSigmaDefinable_iff, sigma1_definable_iff_rePred hcard]
  constructor
  · intro h
    have hcomp : Computable fun w : List A => (fun _ : Fin 1 => w) :=
      (Primrec.fin_curry.mpr (Primrec.fin_curry₁.mpr fun _ => Primrec.id).swap).to_comp
    exact h.comp hcomp
  · intro h
    have hcomp : Computable fun v : Fin 1 → List A => v 0 :=
      (Primrec.fin_app.comp Primrec.id (Primrec.const (0 : Fin 1))).to_comp
    exact h.comp hcomp

end SoundnessAndMainTheorem

end Papers.arxiv_2210_15642
