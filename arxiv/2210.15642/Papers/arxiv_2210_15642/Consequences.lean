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

public import Papers.arxiv_2210_15642.MagicConstantUndecidable

import CslibFrontier.Foundations.Computability.ComputablePred
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases

/-!
# Further consequences: arithmetical hierarchy and pure logic (Sections 2 and 5)

This module formalizes Section 5 (and the corresponding Section 2 statements) of
Baumann–Ganardi–Thinniyam–Zetzsche unconditionally under standard Lean axioms:

* **Remark `rem:single-constant`** (`sigma_definable_magicWord_iff_arithmetical`,
  `exists_single_constant_sigma_iff_arithmetical`): for `|A| ≥ 3` and `W = magicWord e m` (`m ≥ 5`),
  a relation is `Σᵢ`-definable over `(A*, ≼, W)` iff it lies in `Σᵢ⁰` (`i ≥ 1`).
* **Corollary `level-by-level-constants`** (`sigma_definable_iff_arithmetical`): for `|A| ≥ 3`
  and `i ≥ 1`, a relation is `Σᵢ`-definable over `(A*, ≼, (w)_{w ∈ A*})` iff it lies in `Σᵢ⁰`.
* **Corollary `level-by-level-pure`** (`sigma_definable_pure_iff_autInvariant_arithmetical`): for
  `|A| ≥ 3` and `i ≥ 2`, a relation is `Σᵢ`-definable over the pure structure `(A*, ≼)` iff it is
  automorphism-invariant and lies in `Σᵢ⁰`, proved via a pure `Σ₂` characterization of the
  automorphism orbit of `magicWord e m`.
* **Observation `sigma1-pure`** (`exists_undecidable_binary_sigma1_pure`,
  `sigma1_pure_lang_closed_under_factors`, `autInvariant_unionUnaryStars`,
  `isRegular_unionUnaryStars`, `not_sigma1_pure_unionUnaryStars`, `obs_sigma1_pure`): for
  `|A| ≥ 2`, there are undecidable binary pure `Σ₁`-definable relations, yet every pure
  `Σ₁`-definable language satisfies `A* L A* ⊆ L`, so the automorphism-invariant regular language
  `⋃_{a ∈ A} a*` is not pure `Σ₁`-definable.
* Concrete intended-domain non-vacuity witnesses on `Fin 3` and `Fin 2`.
-/

public section

namespace Papers.arxiv_2210_15642

open FirstOrder FirstOrder.Language

/-! ### Section 5, Part 1: Arithmetical hierarchy with constants (`rem:single-constant` &
`level-by-level-constants`) -/

section LevelByLevelConstants

variable {A : Type*}

/-- **Remark `rem:single-constant`** (family form): for any finite `[Primcodable A]` with
`|A| ≥ 3`, any enumeration `e : Fin (Fintype.card A) ≃ A`, any `m ≥ 5`, and any `i ≥ 1`, a
`k`-ary relation `R` is `Σᵢ`-definable over `(A*, ≼, magicWord e m)` if and only if it belongs to
`Σᵢ⁰` (`TauCeti.ArithmeticalHierarchy.IsSigma ∅ i`). -/
theorem sigma_definable_magicWord_iff_arithmetical [Fintype A] [Primcodable A]
    (hcard : 3 ≤ Fintype.card A) (e : Fin (Fintype.card A) ≃ A) {m : ℕ} (hm : 5 ≤ m)
    {i : ℕ} (hi : 1 ≤ i) {k : ℕ} {R : (Fin k → List A) → Prop} :
    SigmaDefinableWith ({magicWord e m} : Set (List A)) i R ↔
      TauCeti.ArithmeticalHierarchy.IsSigma ∅ i R := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hi
  clear hi
  induction n generalizing k with
  | zero =>
    constructor
    · exact sigmaDefinableWith_isSigma
    · intro hSig
      exact sigma1_re_magicWord_family hcard e hm
        (TauCeti.ArithmeticalHierarchy.isSigma_one_empty_iff_rePred.mp hSig)
  | succ n ih =>
    constructor
    · exact sigmaDefinableWith_isSigma
    · intro hSig
      obtain ⟨q, hq_pi, hq_iff⟩ := TauCeti.ArithmeticalHierarchy.isSigma_succ_iff.mp hSig
      let a : A := e ⟨0, by omega⟩
      let S : (Fin (k + 1) → List A) → Prop :=
        fun u => ¬ q (Fin.init u, (u (Fin.last k)).length)
      have hinit_prim : Primrec fun u : Fin (k + 1) → List A => Fin.init u := by
        have hcoord : ∀ j : Fin k, Primrec fun u : Fin (k + 1) → List A => Fin.init u j :=
          fun j => (Primrec.fin_app.comp Primrec.id (Primrec.const j.castSucc)).of_eq fun _ => rfl
        exact Primrec.fin_curry.mpr (Primrec.fin_curry₁.mpr hcoord).swap
      have hlen_prim : Primrec fun u : Fin (k + 1) → List A => (u (Fin.last k)).length :=
        Primrec.list_length.comp (Primrec.fin_app.comp Primrec.id (Primrec.const (Fin.last k)))
      have hS_sig : TauCeti.ArithmeticalHierarchy.IsSigma ∅ (n + 1) S :=
        TauCeti.ArithmeticalHierarchy.isSigma_not_iff.mpr
          (hq_pi.preimage (hinit_prim.pair hlen_prim).to_comp.computableIn)
      have hS_def : SigmaDefinableWith ({magicWord e m} : Set (List A)) (n + 1) S :=
        (ih (R := S)).mpr hS_sig
      refine hS_def.exists_not.of_iff fun v => ?_
      rw [hq_iff v]
      have hnot_snoc : ∀ w : List A, ¬ S (Fin.snoc v w) ↔ q (v, w.length) := fun w => by
        dsimp only [S]
        rw [Fin.init_snoc, Fin.snoc_last, Classical.not_not]
      constructor
      · rintro ⟨w, hw⟩
        exact ⟨w.length, (hnot_snoc w).mp hw⟩
      · rintro ⟨y, hy⟩
        refine ⟨List.replicate y a, (hnot_snoc (List.replicate y a)).mpr ?_⟩
        simpa using hy

/-- **Remark `rem:single-constant`** (Section 2 & Section 5):
For any finite alphabet `A` with `|A| ≥ 3`, there exists a single word `W ∈ A*` such that both
**Theorem `thm:main`** (`Σ₁` = `RE`) and **Corollary `level-by-level-constants`** (`Σᵢ` = `Σᵢ⁰`
for all `i ≥ 1`) already hold over the single-constant structure `(A*, ≼, W)`. -/
theorem exists_single_constant_sigma_iff_arithmetical [Fintype A] [Primcodable A]
    (hcard : 3 ≤ Fintype.card A) :
    ∃ W : List A,
      (∀ (k : ℕ) (R : (Fin k → List A) → Prop),
        SigmaDefinableWith ({W} : Set (List A)) 1 R ↔ REPred R) ∧
      (∀ (i : ℕ), 1 ≤ i → ∀ (k : ℕ) (R : (Fin k → List A) → Prop),
        SigmaDefinableWith ({W} : Set (List A)) i R ↔
          TauCeti.ArithmeticalHierarchy.IsSigma ∅ i R) := by
  let e : Fin (Fintype.card A) ≃ A := (Fintype.equivFin A).symm
  refine ⟨magicWord e 5, fun k R => ?_, fun i hi k R => ?_⟩
  · exact ⟨sigmaDefinableWith_rePred, sigma1_re_magicWord_family hcard e le_rfl⟩
  · exact sigma_definable_magicWord_iff_arithmetical hcard e le_rfl hi

/-- **Corollary `level-by-level-constants`** (Section 2 & Section 5):
Let `A` be a finite alphabet with `|A| ≥ 3` and let `i ≥ 1`. A `k`-ary relation `R ⊆ (A*)^k` is
definable in the `Σᵢ`-fragment over `(A*, ≼, (w)_{w ∈ A*})` if and only if it belongs to `Σᵢ⁰`. -/
theorem sigma_definable_iff_arithmetical [Fintype A] [Primcodable A]
    (hcard : 3 ≤ Fintype.card A) {i : ℕ} (hi : 1 ≤ i) {k : ℕ}
    {R : (Fin k → List A) → Prop} :
    SigmaDefinable i R ↔ TauCeti.ArithmeticalHierarchy.IsSigma ∅ i R := by
  constructor
  · intro h
    exact sigmaDefinableWith_isSigma (sigmaDefinable_iff.mp h)
  · intro hSig
    exact ((sigma_definable_magicWord_iff_arithmetical hcard
      (Fintype.equivFin A).symm le_rfl hi).mpr hSig).toSigmaDefinable

end LevelByLevelConstants

/-! ### Section 5, Part 2: Pure `Σ₂` orbit of `magicWord` and `level-by-level-pure` -/

section LevelByLevelPure

variable {A : Type*}

private theorem fin_append_snoc_pure {α : Type*} {k m : ℕ} (v : Fin k → α) (u : Fin m → α)
    (z : α) : Fin.snoc (Fin.append v u) z = Fin.append v (Fin.snoc u z) := by
  funext j
  refine Fin.addCases (m := k) (n := m + 1) ?_ ?_ j
  · intro i
    have hcast : Fin.castAdd (m + 1) i = (Fin.castAdd m i).castSucc := by ext; rfl
    rw [hcast, Fin.snoc_castSucc, Fin.append_left, ← hcast, Fin.append_left]
  · intro r
    refine Fin.lastCases ?_ ?_ r
    · have hlast : Fin.natAdd k (Fin.last m) = Fin.last (k.add m) := by ext; rfl
      rw [hlast, Fin.snoc_last, ← hlast, Fin.append_right, Fin.snoc_last]
    · intro r'
      have hcast : Fin.natAdd k r'.castSucc = (Fin.natAdd k r').castSucc := by ext; rfl
      rw [hcast, Fin.snoc_castSucc, Fin.append_right, ← hcast, Fin.append_right, Fin.snoc_castSucc]

private theorem PiDefinablePure.forall_append {i k m : ℕ} {R : (Fin (k + m) → List A) → Prop}
    (h : PiDefinablePure (i + 1) R) :
    PiDefinablePure (i + 1)
      (fun v : Fin k → List A => ∀ u : Fin m → List A, R (Fin.append v u)) := by
  induction m generalizing k with
  | zero =>
    refine (h.comp (Fin.cast (Nat.add_zero k).symm)).of_iff fun v => ?_
    constructor
    · intro hv u
      convert hv using 1
      funext j
      have hj : j.1 < k := by omega
      exact Fin.append_left v u ⟨j.1, hj⟩
    · intro hu
      convert hu Fin.elim0 using 1
      funext j
      simp
  | succ m ih =>
    refine (ih h.forall_last).of_iff fun v => ?_
    constructor
    · intro h' u
      have := h' (Fin.init u) (u (Fin.last m))
      rwa [fin_append_snoc_pure, Fin.snoc_init_self] at this
    · intro h' u z
      rw [fin_append_snoc_pure]
      exact h' (Fin.snoc u z)

private theorem QFDefinableWith.finset_all_empty {ι : Type*} (s : Finset ι) {k : ℕ}
    {P : ι → (Fin k → List A) → Prop}
    (h : ∀ a ∈ s, QFDefinableWith (∅ : Set (List A)) (P a)) :
    QFDefinableWith (∅ : Set (List A)) (fun v => ∀ a ∈ s, P a v) := by
  classical
  induction s using Finset.induction with
  | empty => exact QFDefinableWith.const_true.of_iff fun _ => by simp
  | @insert a t ha ih =>
    have h₁ := h a (Finset.mem_insert_self a t)
    have h₂ := ih fun b hb => h b (Finset.mem_insert_of_mem hb)
    exact (h₁.and h₂).of_iff fun v => by simp

private theorem strict_chain_lb {L : ℕ} {z : Fin (L + 1) → List A}
    (hchain : ∀ j : Fin L, (z j.castSucc).Sublist (z j.succ) ∧ z j.castSucc ≠ z j.succ) :
    ∀ j : Fin (L + 1), j.val ≤ (z j).length := by
  have hstep : ∀ j : Fin L, (z j.castSucc).length + 1 ≤ (z j.succ).length := by
    intro j
    obtain ⟨hsub, hne⟩ := hchain j
    have hle := hsub.length_le
    by_contra hlt
    exact hne (hsub.eq_of_length (by omega))
  have haux : ∀ (n : ℕ) (hn : n < L + 1), n ≤ (z ⟨n, hn⟩).length := by
    intro n
    induction n with
    | zero => intro _; exact Nat.zero_le _
    | succ n ih =>
      intro hn
      have h1 := ih (by omega)
      have h2 := hstep ⟨n, by omega⟩
      exact le_trans (Nat.succ_le_succ h1) h2
  intro j
  exact haux j.val j.isLt

private theorem pi1_pure_length_le (M : ℕ) :
    PiDefinablePure 1 (fun v : Fin 1 → List A => (v 0).length ≤ M) := by
  let S : (Fin (1 + (M + 2)) → List A) → Prop := fun w =>
    ¬ ((∀ j ∈ (Finset.univ : Finset (Fin (M + 1))),
        (w (Fin.natAdd 1 j.castSucc)).Sublist (w (Fin.natAdd 1 j.succ)) ∧
        w (Fin.natAdd 1 j.castSucc) ≠ w (Fin.natAdd 1 j.succ)) ∧
      (w (Fin.natAdd 1 (Fin.last (M + 1)))).Sublist (w (Fin.castAdd (M + 2) 0)))
  have hS_qf : QFDefinableWith (∅ : Set (List A)) S := by
    have h1 := QFDefinableWith.finset_all_empty (Finset.univ : Finset (Fin (M + 1))) fun j _ =>
      (QFDefinableWith.var_sublist (S := (∅ : Set (List A)))
          (Fin.natAdd 1 j.castSucc) (Fin.natAdd 1 j.succ)).and
        (QFDefinableWith.var_eq (S := (∅ : Set (List A)))
          (Fin.natAdd 1 j.castSucc) (Fin.natAdd 1 j.succ)).not
    have h2 := QFDefinableWith.var_sublist (S := (∅ : Set (List A)))
      (Fin.natAdd 1 (Fin.last (M + 1))) (Fin.castAdd (M + 2) 0)
    exact (h1.and h2).not
  have hAll : PiDefinablePure 1 (fun v : Fin 1 → List A => ∀ z : Fin (M + 2) → List A,
      S (Fin.append v z)) :=
    (PiDefinablePure.of_qf_with_empty hS_qf).forall_append
  refine hAll.of_iff fun v => ?_
  have hS_app : ∀ z : Fin (M + 2) → List A,
      S (Fin.append v z) ↔
        ¬ ((∀ j : Fin (M + 1), (z j.castSucc).Sublist (z j.succ) ∧ z j.castSucc ≠ z j.succ) ∧
          (z (Fin.last (M + 1))).Sublist (v 0)) := fun z => by
    simp only [S, Fin.append_right, Fin.append_left, Finset.mem_univ, true_implies]
  constructor
  · intro hall
    by_contra hgt
    have hge : M + 1 ≤ (v 0).length := by omega
    let z : Fin (M + 2) → List A := fun j => (v 0).take j.val
    refine ((hS_app z).mp (hall z)) ⟨fun j => ?_, List.take_sublist (M + 1) (v 0)⟩
    have hsub : ((v 0).take j.val).Sublist ((v 0).take (j.val + 1)) := by
      have : (v 0).take j.val = ((v 0).take (j.val + 1)).take j.val := by
        rw [List.take_take, Nat.min_eq_left (Nat.le_succ _)]
      rw [this]
      exact List.take_sublist _ _
    have hne : (v 0).take j.val ≠ (v 0).take (j.val + 1) := by
      intro heq
      have hlen := congrArg List.length heq
      simp only [List.length_take] at hlen
      omega
    exact ⟨hsub, hne⟩
  · intro hle z
    refine (hS_app z).mpr fun ⟨hchain, hsub⟩ => ?_
    have h1 := strict_chain_lb hchain (Fin.last (M + 1))
    have h2 := hsub.length_le
    simp only [Fin.val_last] at h1
    omega

private theorem sigma1_pure_length_ge (M : ℕ) :
    SigmaDefinablePure 1 (fun v : Fin 1 → List A => M ≤ (v 0).length) := by
  let S : (Fin (1 + (M + 1)) → List A) → Prop := fun w =>
    (∀ j ∈ (Finset.univ : Finset (Fin M)),
      (w (Fin.natAdd 1 j.castSucc)).Sublist (w (Fin.natAdd 1 j.succ)) ∧
      w (Fin.natAdd 1 j.castSucc) ≠ w (Fin.natAdd 1 j.succ)) ∧
    (w (Fin.natAdd 1 (Fin.last M))).Sublist (w (Fin.castAdd (M + 1) 0))
  have hS_qf : QFDefinableWith (∅ : Set (List A)) S := by
    have h1 := QFDefinableWith.finset_all_empty (Finset.univ : Finset (Fin M)) fun j _ =>
      (QFDefinableWith.var_sublist (S := (∅ : Set (List A)))
          (Fin.natAdd 1 j.castSucc) (Fin.natAdd 1 j.succ)).and
        (QFDefinableWith.var_eq (S := (∅ : Set (List A)))
          (Fin.natAdd 1 j.castSucc) (Fin.natAdd 1 j.succ)).not
    have h2 := QFDefinableWith.var_sublist (S := (∅ : Set (List A)))
      (Fin.natAdd 1 (Fin.last M)) (Fin.castAdd (M + 1) 0)
    exact h1.and h2
  have hS_pure : SigmaDefinablePure 1 S :=
    sigmaDefinablePure_iff_with_empty.mpr (hS_qf.toSigma 1)
  refine (hS_pure.exists_append (m := M + 1)).of_iff fun v => ?_
  have hS_app : ∀ z : Fin (M + 1) → List A,
      S (Fin.append v z) ↔
        (∀ j : Fin M, (z j.castSucc).Sublist (z j.succ) ∧ z j.castSucc ≠ z j.succ) ∧
        (z (Fin.last M)).Sublist (v 0) := fun z => by
    simp only [S, Fin.append_right, Fin.append_left, Finset.mem_univ, true_implies]
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨hchain, hsub⟩ := (hS_app z).mp hz
    have h1 := strict_chain_lb hchain (Fin.last M)
    have h2 := hsub.length_le
    simp only [Fin.val_last] at h1
    omega
  · intro hge
    let z : Fin (M + 1) → List A := fun j => (v 0).take j.val
    refine ⟨z, (hS_app z).mpr ⟨fun j => ?_, List.take_sublist M (v 0)⟩⟩
    have hsub : ((v 0).take j.val).Sublist ((v 0).take (j.val + 1)) := by
      have : (v 0).take j.val = ((v 0).take (j.val + 1)).take j.val := by
        rw [List.take_take, Nat.min_eq_left (Nat.le_succ _)]
      rw [this]
      exact List.take_sublist _ _
    have hne : (v 0).take j.val ≠ (v 0).take (j.val + 1) := by
      intro heq
      have hlen := congrArg List.length heq
      simp only [List.length_take] at hlen
      omega
    exact ⟨hsub, hne⟩

private theorem sigma2_pure_length_eq (M : ℕ) :
    SigmaDefinablePure 2 (fun v : Fin 1 → List A => (v 0).length = M) :=
  ((pi1_pure_length_le M).toSigmaSucc.and
    ((sigma1_pure_length_ge M).of_le (by omega))).of_iff fun v => by omega

private theorem sigma2_pure_var_ne {k : ℕ} (a b : Fin k) :
    SigmaDefinablePure 2 (fun v : Fin k → List A => v a ≠ v b) :=
  sigmaDefinablePure_iff_with_empty.mpr (SigmaDefinableWith.var_ne a b)

private theorem sigma2_pure_var_sublist {k : ℕ} (a b : Fin k) :
    SigmaDefinablePure 2 (fun v : Fin k → List A => (v a).Sublist (v b)) :=
  sigmaDefinablePure_iff_with_empty.mpr (SigmaDefinableWith.var_sublist a b)

private theorem sigma2_pure_var_not_sublist {k : ℕ} (a b : Fin k) :
    SigmaDefinablePure 2 (fun v : Fin k → List A => ¬ (v a).Sublist (v b)) :=
  sigmaDefinablePure_iff_with_empty.mpr (SigmaDefinableWith.var_not_sublist a b)

private theorem eq_pair_or_swap_of_length_two {x y : A} (hxy : x ≠ y) {w : List A}
    (hlen : w.length = 2) (hx : ([x]).Sublist w) (hy : ([y]).Sublist w) :
    w = [x, y] ∨ w = [y, x] := by
  match w, hlen with
  | [a, b], _ =>
    have hx' : x = a ∨ x = b := by simpa using List.singleton_sublist.mp hx
    have hy' : y = a ∨ y = b := by simpa using List.singleton_sublist.mp hy
    rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
    · exact absurd rfl hxy
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd rfl hxy

private theorem eq_triple_of_sublist_pairs {x y z : A} (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    {t : List A} (hlen : t.length = 3) (h1 : ([x, y]).Sublist t) (h2 : ([y, z]).Sublist t) :
    t = [x, y, z] := by
  match t, hlen with
  | [u, v, w], _ =>
    have hpair : ∀ {p q : A}, ([p, q]).Sublist [u, v, w] →
        (p = u ∧ q = v) ∨ (p = u ∧ q = w) ∨ (p = v ∧ q = w) := by
      intro p q h
      cases h with
      | cons _ h' =>
        cases h' with
        | cons _ h'' =>
          have hlen'' := h''.length_le
          simp at hlen''
        | cons_cons _ h'' =>
          have hmem := List.singleton_sublist.mp h''
          simp only [List.mem_singleton] at hmem
          exact Or.inr (Or.inr ⟨rfl, hmem⟩)
      | cons_cons _ h' =>
        have hmem := List.singleton_sublist.mp h'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    rcases hpair h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hpair h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩
    · exact absurd h3.symm hxy
    · exact absurd h3.symm hxy
    · rw [h4]
    · exact absurd h3.symm hxy
    · exact absurd h3.symm hxy
    · exact absurd h4.symm hyz
    · exact absurd h4.symm hxz
    · exact absurd h4.symm hyz
    · exact absurd h4.symm hyz

private theorem sublist_pair_of_getElem_lt (u : List A) {p q : ℕ}
    (hp : p < q) (hq : q < u.length) :
    ([u[p], u[q] ]).Sublist u := by
  induction u generalizing p q with
  | nil => simp at hq
  | cons x xs ih =>
    cases p with
    | zero =>
      cases q with
      | zero => omega
      | succ q' =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        exact List.Sublist.cons_cons x
          (List.singleton_sublist.mpr (List.getElem_mem (by simpa using hq)))
    | succ p' =>
      cases q with
      | zero => omega
      | succ q' =>
        simp only [List.getElem_cons_succ]
        exact List.Sublist.cons x (ih (by omega) (by simpa using hq))

private theorem pairwise_le_of_no_adj_rev [DecidableEq A] {d : ℕ} (g : A ≃ Fin d) (u : List A)
    (hpos : ∀ k : Fin d, 0 < u.count (g.symm k))
    (hno : ∀ (j : ℕ) (hj : j + 1 < d),
      ¬ ([g.symm ⟨j + 1, hj⟩, g.symm ⟨j, by omega⟩]).Sublist u) :
    u.Pairwise (fun x y => g x ≤ g y) := by
  have hord : ∀ (b a : ℕ) (hb : b < d) (ha : a < b)
      (p q : ℕ) (hp : p < u.length) (hq : q < u.length),
        u[p] = g.symm ⟨b, hb⟩ → u[q] = g.symm ⟨a, by omega⟩ → q < p := by
    intro b
    induction b with
    | zero => intro _ _ ha; omega
    | succ b ih =>
      intro a hb ha p q hp hq hup huq
      by_cases hab : a = b
      · subst hab
        by_contra hle
        have hne : p ≠ q := by
          intro heq; subst heq
          have h1 := hup.symm.trans huq
          have h2 := g.symm.injective h1
          simp [Fin.ext_iff] at h2
        have hlt : p < q := by omega
        have hsub := sublist_pair_of_getElem_lt u hlt hq
        rw [hup, huq] at hsub
        exact hno a hb hsub
      · have hmem : g.symm ⟨b, by omega⟩ ∈ u :=
          List.count_pos_iff.mp (hpos ⟨b, by omega⟩)
        obtain ⟨r, hr, hur⟩ := List.mem_iff_getElem.mp hmem
        have hqr : q < r := ih a (by omega) (by omega) r q hr hq hur huq
        have hrp : r < p := by
          by_contra hle
          have hne : p ≠ r := by
            intro heq; subst heq
            have h1 := hup.symm.trans hur
            have h2 := g.symm.injective h1
            simp [Fin.ext_iff] at h2
          have hlt : p < r := by omega
          have hsub := sublist_pair_of_getElem_lt u hlt hr
          rw [hup, hur] at hsub
          exact hno b hb hsub
        omega
  refine List.pairwise_iff_getElem.mpr fun p q hp hq hpq => ?_
  by_contra hgt
  have hlt : g u[q] < g u[p] := lt_of_not_ge hgt
  have hqp := hord (g u[p]).val (g u[q]).val (g u[p]).isLt hlt p q hp hq
    (by simp) (by simp)
  omega

private theorem eq_flatten_replicate_of_pairwise [DecidableEq A] {d : ℕ} (g : A ≃ Fin d)
    (l : List (Fin d)) (hl : l.Pairwise (· < ·)) (w : List A)
    (hw : w.Pairwise (fun x y => g x ≤ g y)) (hmem : ∀ x ∈ w, g x ∈ l) :
    w = (l.map fun i => List.replicate (w.count (g.symm i)) (g.symm i)).flatten := by
  induction l generalizing w with
  | nil =>
    cases w with
    | nil => rfl
    | cons x _ => exact absurd (hmem x List.mem_cons_self) List.not_mem_nil
  | cons i ls ih =>
    rw [List.pairwise_cons] at hl
    induction w with
    | nil =>
      simp only [List.map_cons, List.flatten_cons, List.count_nil, List.replicate_zero,
        List.nil_append]
      exact ih hl.2 [] List.Pairwise.nil (fun _ h => absurd h List.not_mem_nil)
    | cons x xs ihw =>
      rw [List.pairwise_cons] at hw
      rcases List.mem_cons.mp (hmem x List.mem_cons_self) with hxi | hxls
      · have hx : x = g.symm i := by rw [← hxi]; simp
        subst hx
        have hxs := ihw hw.2 (fun y hy => hmem y (List.mem_cons_of_mem _ hy))
        simp only [List.map_cons, List.flatten_cons, List.count_cons_self, List.replicate_succ,
          List.cons_append] at hxs ⊢
        congr 1
        have htail :
            (ls.map fun k => List.replicate ((g.symm i :: xs).count (g.symm k)) (g.symm k)) =
            (ls.map fun k => List.replicate (xs.count (g.symm k)) (g.symm k)) := by
          refine List.map_congr_left fun k hk => ?_
          have hne : g.symm i ≠ g.symm k := fun h => ne_of_lt (hl.1 k hk) (g.symm.injective h)
          rw [List.count_cons_of_ne hne]
        rw [htail]
        exact hxs
      · have hi_lt : i < g x := hl.1 (g x) hxls
        have hmem_ls : ∀ y ∈ x :: xs, g y ∈ ls := by
          intro y hy
          rcases List.mem_cons.mp hy with rfl | hyt
          · exact hxls
          · rcases List.mem_cons.mp (hmem y (List.mem_cons_of_mem _ hyt)) with hyi | hyls
            · exfalso
              have hle := hw.1 y hyt
              have : i < g y := lt_of_lt_of_le hi_lt hle
              exact ne_of_lt this hyi.symm
            · exact hyls
        have hcnt0 : (x :: xs).count (g.symm i) = 0 := by
          rw [List.count_eq_zero]
          intro hin
          have := hmem_ls (g.symm i) hin
          simp only [Equiv.apply_symm_apply] at this
          exact lt_irrefl i (hl.1 i this)
        simp only [List.map_cons, List.flatten_cons, hcnt0, List.replicate_zero, List.nil_append]
        exact ih hl.2 (x :: xs) (List.pairwise_cons.mpr hw) hmem_ls

private theorem list_eq_replicate_of_other_not_sublist {d : ℕ} (f : Fin d ≃ A)
    (k : Fin d) (w : List A) (hother : ∀ j : Fin d, j ≠ k → ¬ ([f j]).Sublist w) :
    w = List.replicate w.length (f k) := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    have hx : x = f k := by
      by_contra hne
      have hne' : f.symm x ≠ k := fun h => hne (by rw [← h]; simp)
      have hsub : ([f (f.symm x)]).Sublist (x :: xs) := by simp
      exact hother (f.symm x) hne' hsub
    subst hx
    rw [List.length_cons, List.replicate_succ]
    congr 1
    exact ih fun j hj hsub => hother j hj (hsub.trans (List.sublist_cons_self _ _))

private theorem sum_count_eq_length_pure [Fintype A] [DecidableEq A] (w : List A) :
    ∑ a : A, w.count a = w.length := by
  induction w with
  | nil => simp
  | cons x xs ih =>
    simp only [List.count_cons, List.length_cons, beq_iff_eq, Finset.sum_add_distrib, ih,
      Finset.sum_boole]
    have h1 : (Finset.filter (fun a : A => x = a) Finset.univ).card = 1 := by
      have : Finset.filter (fun a : A => x = a) Finset.univ = {x} := by
        ext a; simp [eq_comm]
      rw [this, Finset.card_singleton]
    rw [h1]; simp

/-- The `SubwordAut A`-orbit of `magicWord e m` (`|A| ≥ 3`) is definable in the pure `Σ₂`-fragment
over `(A*, ≼)`. -/
theorem sigma2_pure_orbit_magicWord [Fintype A] (hcard : 3 ≤ Fintype.card A)
    (e : Fin (Fintype.card A) ≃ A) (m : ℕ) :
    SigmaDefinablePure 2
      (fun v : Fin 1 → List A => ∃ α : SubwordAut A, α (magicWord e m) = v 0) := by
  classical
  let d := Fintype.card A
  have hd3 : 3 ≤ d := hcard
  let W := magicWord e m
  let K : ℕ := ((1 + d) + (d - 1)) + (d - 1)
  let iU : Fin K := ⟨0, by dsimp [K]; omega⟩
  let iX : Fin d → Fin K := fun k => ⟨1 + k.val, by dsimp [K]; omega⟩
  let iP : Fin (d - 1) → Fin K := fun j => ⟨1 + d + j.val, by dsimp [K]; omega⟩
  let iQ : Fin (d - 1) → Fin K := fun j => ⟨1 + d + (d - 1) + j.val, by dsimp [K]; omega⟩
  let h1 : SigmaDefinablePure 2 (fun w : Fin K → List A => (w iU).length = W.length) :=
    (sigma2_pure_length_eq W.length).comp ![iU]
  let h2 : SigmaDefinablePure 2 (fun w : Fin K → List A => ∀ k : Fin d, (w (iX k)).length = 1) :=
    (SigmaDefinablePure.finset_all (Finset.univ : Finset (Fin d)) fun k _ =>
      (sigma2_pure_length_eq 1).comp ![iX k]).of_iff fun w => by simp
  let h3 : SigmaDefinablePure 2
      (fun w : Fin K → List A => ∀ i j : Fin d, i ≠ j → w (iX i) ≠ w (iX j)) := by
    refine (SigmaDefinablePure.finset_all
      ((Finset.univ : Finset (Fin d × Fin d)).filter fun p => p.1 ≠ p.2) fun p _ =>
        sigma2_pure_var_ne (iX p.1) (iX p.2)).of_iff fun w => ?_
    simp [Prod.forall]
  have h4_k : ∀ k : Fin d, SigmaDefinablePure 2
      (fun w : Fin K → List A => ∃ y : List A,
        y.length = m + 1 + k.val ∧ y.Sublist (w iU) ∧
        ∀ j : Fin d, j ≠ k → ¬ (w (iX j)).Sublist y) := by
    intro k
    have hlen := (sigma2_pure_length_eq (A := A) (m + 1 + k.val)).comp (k := K + 1) ![Fin.last K]
    have hsub := sigma2_pure_var_sublist (A := A) (Fin.last K) iU.castSucc
    have hnot : SigmaDefinablePure 2
        (fun w' : Fin (K + 1) → List A =>
          ∀ j : Fin d, j ≠ k → ¬ (w' (iX j).castSucc).Sublist (w' (Fin.last K))) := by
      refine (SigmaDefinablePure.finset_all
        ((Finset.univ : Finset (Fin d)).filter fun j => j ≠ k) fun j _ =>
          sigma2_pure_var_not_sublist (iX j).castSucc (Fin.last K)).of_iff fun w' => by simp
    refine (hlen.and (hsub.and hnot)).exists_last.of_iff fun w => ?_
    refine exists_congr fun y => ?_
    simp [Fin.snoc_last, Fin.snoc_castSucc]
  let h4 : SigmaDefinablePure 2
      (fun w : Fin K → List A => ∀ k : Fin d, ∃ y : List A,
        y.length = m + 1 + k.val ∧ y.Sublist (w iU) ∧
        ∀ j : Fin d, j ≠ k → ¬ (w (iX j)).Sublist y) :=
    (SigmaDefinablePure.finset_all (Finset.univ : Finset (Fin d)) fun k _ => h4_k k).of_iff
      fun w => by simp
  let h5 : SigmaDefinablePure 2
      (fun w : Fin K → List A => ∀ j : Fin (d - 1),
        (w (iP j)).length = 2 ∧ (w (iQ j)).length = 2 ∧
        (w (iX ⟨j.val, by omega⟩)).Sublist (w (iP j)) ∧
        (w (iX ⟨j.val + 1, by omega⟩)).Sublist (w (iP j)) ∧
        (w (iX ⟨j.val, by omega⟩)).Sublist (w (iQ j)) ∧
        (w (iX ⟨j.val + 1, by omega⟩)).Sublist (w (iQ j)) ∧
        (w (iP j)).Sublist (w iU) ∧ ¬ (w (iQ j)).Sublist (w iU)) := by
    refine (SigmaDefinablePure.finset_all (Finset.univ : Finset (Fin (d - 1))) fun j _ =>
      ((sigma2_pure_length_eq 2).comp ![iP j]).and
      (((sigma2_pure_length_eq 2).comp ![iQ j]).and
      ((sigma2_pure_var_sublist (iX ⟨j.val, by omega⟩) (iP j)).and
      ((sigma2_pure_var_sublist (iX ⟨j.val + 1, by omega⟩) (iP j)).and
      ((sigma2_pure_var_sublist (iX ⟨j.val, by omega⟩) (iQ j)).and
      ((sigma2_pure_var_sublist (iX ⟨j.val + 1, by omega⟩) (iQ j)).and
      ((sigma2_pure_var_sublist (iP j) iU).and
        (sigma2_pure_var_not_sublist (iQ j) iU)))))))).of_iff fun w => by simp
  have h6_j : ∀ j : Fin (d - 2), SigmaDefinablePure 2
      (fun w : Fin K → List A => ∃ t₁ t₂ : List A,
        t₁.length = 3 ∧ t₂.length = 3 ∧ t₁ ≠ t₂ ∧
        (w (iQ ⟨j.val, by omega⟩)).Sublist t₁ ∧ (w (iP ⟨j.val + 1, by omega⟩)).Sublist t₁ ∧
        (w (iQ ⟨j.val, by omega⟩)).Sublist t₂ ∧ (w (iP ⟨j.val + 1, by omega⟩)).Sublist t₂) := by
    intro j
    let iQ0 : Fin (K + 2) := (iQ ⟨j.val, by omega⟩).castSucc.castSucc
    let iP1 : Fin (K + 2) := (iP ⟨j.val + 1, by omega⟩).castSucc.castSucc
    let iT1 : Fin (K + 2) := (Fin.last K).castSucc
    let iT2 : Fin (K + 2) := Fin.last (K + 1)
    have hbody :=
      ((sigma2_pure_length_eq (A := A) 3).comp ![iT1]).and
      (((sigma2_pure_length_eq (A := A) 3).comp ![iT2]).and
      ((sigma2_pure_var_ne iT1 iT2).and
      ((sigma2_pure_var_sublist iQ0 iT1).and
      ((sigma2_pure_var_sublist iP1 iT1).and
      ((sigma2_pure_var_sublist iQ0 iT2).and
        (sigma2_pure_var_sublist iP1 iT2))))))
    refine hbody.exists_last.exists_last.of_iff fun w => ?_
    refine exists_congr fun t₁ => exists_congr fun t₂ => ?_
    simp [iQ0, iP1, iT1, iT2, Fin.snoc_last, Fin.snoc_castSucc]
  let h6 : SigmaDefinablePure 2
      (fun w : Fin K → List A => ∀ j : Fin (d - 2), ∃ t₁ t₂ : List A,
        t₁.length = 3 ∧ t₂.length = 3 ∧ t₁ ≠ t₂ ∧
        (w (iQ ⟨j.val, by omega⟩)).Sublist t₁ ∧ (w (iP ⟨j.val + 1, by omega⟩)).Sublist t₁ ∧
        (w (iQ ⟨j.val, by omega⟩)).Sublist t₂ ∧ (w (iP ⟨j.val + 1, by omega⟩)).Sublist t₂) :=
    (SigmaDefinablePure.finset_all (Finset.univ : Finset (Fin (d - 2))) fun j _ => h6_j j).of_iff
      fun w => by simp
  have hMat : SigmaDefinablePure 2 (fun w : Fin K → List A =>
      (w iU).length = W.length ∧
      (∀ k : Fin d, (w (iX k)).length = 1) ∧
      (∀ i j : Fin d, i ≠ j → w (iX i) ≠ w (iX j)) ∧
      (∀ k : Fin d, ∃ y : List A,
        y.length = m + 1 + k.val ∧ y.Sublist (w iU) ∧
        ∀ j : Fin d, j ≠ k → ¬ (w (iX j)).Sublist y) ∧
      (∀ j : Fin (d - 1),
        (w (iP j)).length = 2 ∧ (w (iQ j)).length = 2 ∧
        (w (iX ⟨j.val, by omega⟩)).Sublist (w (iP j)) ∧
        (w (iX ⟨j.val + 1, by omega⟩)).Sublist (w (iP j)) ∧
        (w (iX ⟨j.val, by omega⟩)).Sublist (w (iQ j)) ∧
        (w (iX ⟨j.val + 1, by omega⟩)).Sublist (w (iQ j)) ∧
        (w (iP j)).Sublist (w iU) ∧ ¬ (w (iQ j)).Sublist (w iU)) ∧
      (∀ j : Fin (d - 2), ∃ t₁ t₂ : List A,
        t₁.length = 3 ∧ t₂.length = 3 ∧ t₁ ≠ t₂ ∧
        (w (iQ ⟨j.val, by omega⟩)).Sublist t₁ ∧ (w (iP ⟨j.val + 1, by omega⟩)).Sublist t₁ ∧
        (w (iQ ⟨j.val, by omega⟩)).Sublist t₂ ∧ (w (iP ⟨j.val + 1, by omega⟩)).Sublist t₂)) :=
    h1.and (h2.and (h3.and (h4.and (h5.and h6))))
  have hOrb_pure := ((hMat.exists_append (m := d - 1)).exists_append (m := d - 1)).exists_append
    (m := d)
  have hApp : ∀ (v : Fin 1 → List A) (xs : Fin d → List A)
      (ps qs : Fin (d - 1) → List A),
      let w := Fin.append (Fin.append (Fin.append v xs) ps) qs
      w iU = v 0 ∧
      (∀ k : Fin d, w (iX k) = xs k) ∧
      (∀ j : Fin (d - 1), w (iP j) = ps j) ∧
      (∀ j : Fin (d - 1), w (iQ j) = qs j) := by
    intro v xs ps qs
    dsimp only
    refine ⟨?_, ?_, ?_, ?_⟩
    · change Fin.append (Fin.append (Fin.append v xs) ps) qs
        (Fin.castAdd (d - 1) (Fin.castAdd (d - 1) (Fin.castAdd d 0))) = v 0
      rw [Fin.append_left, Fin.append_left, Fin.append_left]
    · intro k
      change Fin.append (Fin.append (Fin.append v xs) ps) qs
        (Fin.castAdd (d - 1) (Fin.castAdd (d - 1) (Fin.natAdd 1 k))) = xs k
      rw [Fin.append_left, Fin.append_left, Fin.append_right]
    · intro j
      change Fin.append (Fin.append (Fin.append v xs) ps) qs
        (Fin.castAdd (d - 1) (Fin.natAdd (1 + d) j)) = ps j
      rw [Fin.append_left, Fin.append_right]
    · intro j
      change Fin.append (Fin.append (Fin.append v xs) ps) qs
        (Fin.natAdd ((1 + d) + (d - 1)) j) = qs j
      rw [Fin.append_right]
  -- First prove the predicate holds on `W` itself, then transport along `α : SubwordAut A`.
  have hW_holds :
      ∃ (xs : Fin d → List A) (ps qs : Fin (d - 1) → List A),
        let w := Fin.append (Fin.append (Fin.append ![W] xs) ps) qs
        (w iU).length = W.length ∧
        (∀ k : Fin d, (w (iX k)).length = 1) ∧
        (∀ i j : Fin d, i ≠ j → w (iX i) ≠ w (iX j)) ∧
        (∀ k : Fin d, ∃ y : List A,
          y.length = m + 1 + k.val ∧ y.Sublist (w iU) ∧
          ∀ j : Fin d, j ≠ k → ¬ (w (iX j)).Sublist y) ∧
        (∀ j : Fin (d - 1),
          (w (iP j)).length = 2 ∧ (w (iQ j)).length = 2 ∧
          (w (iX ⟨j.val, by omega⟩)).Sublist (w (iP j)) ∧
          (w (iX ⟨j.val + 1, by omega⟩)).Sublist (w (iP j)) ∧
          (w (iX ⟨j.val, by omega⟩)).Sublist (w (iQ j)) ∧
          (w (iX ⟨j.val + 1, by omega⟩)).Sublist (w (iQ j)) ∧
          (w (iP j)).Sublist (w iU) ∧ ¬ (w (iQ j)).Sublist (w iU)) ∧
        (∀ j : Fin (d - 2), ∃ t₁ t₂ : List A,
          t₁.length = 3 ∧ t₂.length = 3 ∧ t₁ ≠ t₂ ∧
          (w (iQ ⟨j.val, by omega⟩)).Sublist t₁ ∧ (w (iP ⟨j.val + 1, by omega⟩)).Sublist t₁ ∧
          (w (iQ ⟨j.val, by omega⟩)).Sublist t₂ ∧ (w (iP ⟨j.val + 1, by omega⟩)).Sublist t₂) := by
    let xs : Fin d → List A := fun k => [e k]
    let ps : Fin (d - 1) → List A := fun j => [e ⟨j.val, by omega⟩, e ⟨j.val + 1, by omega⟩]
    let qs : Fin (d - 1) → List A := fun j => [e ⟨j.val + 1, by omega⟩, e ⟨j.val, by omega⟩]
    refine ⟨xs, ps, qs, ?_⟩
    obtain ⟨hU, hX, hP, hQ⟩ := hApp ![W] xs ps qs
    dsimp only
    rw [hU]
    simp only [hX, hP, hQ, Matrix.cons_val_zero]
    refine ⟨trivial, fun k => rfl, fun i j hij h => hij (e.injective (List.cons.inj h).1), ?_, ?_,
      ?_⟩
    · intro k
      refine ⟨List.replicate (m + 1 + k.val) (e k), List.length_replicate, ?_, fun j hjk hsub => ?_⟩
      · rw [replicate_sublist_iff, count_magicWord]
      · have hmem : e j ∈ List.replicate (m + 1 + k.val) (e k) := List.singleton_sublist.mp hsub
        exact hjk (e.injective (List.mem_replicate.mp hmem).2)
    · intro j
      have hlt : (⟨j.val, by omega⟩ : Fin d) < ⟨j.val + 1, by omega⟩ := Nat.lt_succ_self j.val
      refine ⟨rfl, rfl,
        List.singleton_sublist.mpr (by simp [ps]),
        List.singleton_sublist.mpr (by simp [ps]),
        List.singleton_sublist.mpr (by simp [qs]),
        List.singleton_sublist.mpr (by simp [qs]),
        (sublist_pair_magicWord_iff e m (ne_of_lt hlt)).mpr hlt,
        fun h => lt_asymm hlt ((sublist_pair_magicWord_iff e m (ne_of_gt hlt)).mp h)⟩
    · intro j
      let a₀ := e ⟨j.val, by omega⟩
      let a₁ := e ⟨j.val + 1, by omega⟩
      let a₂ := e ⟨j.val + 2, by omega⟩
      have h02 : a₀ ≠ a₂ := fun h => by
        have := e.injective h; simp [Fin.ext_iff] at this
      refine ⟨[a₁, a₀, a₂], [a₁, a₂, a₀], rfl, rfl,
        fun h => h02 (List.cons.inj (List.cons.inj h).2).1,
        ?_, ?_, ?_, ?_⟩
      · exact List.Sublist.cons_cons a₁ (List.Sublist.cons_cons a₀ (List.nil_sublist _))
      · exact List.Sublist.cons_cons a₁
          (List.Sublist.cons a₀ (List.Sublist.cons_cons a₂ List.Sublist.slnil))
      · exact List.Sublist.cons_cons a₁
          (List.Sublist.cons a₂ (List.Sublist.cons_cons a₀ List.Sublist.slnil))
      · exact List.Sublist.cons_cons a₁ (List.Sublist.cons_cons a₂ (List.nil_sublist _))
  refine hOrb_pure.of_iff fun v => ?_
  constructor
  · rintro ⟨xs, ps, qs, hlen, hxs_len, hxs_inj, hys, hpq, htri⟩
    obtain ⟨hU, hX, hP, hQ⟩ := hApp v xs ps qs
    rw [hU] at hlen hys hpq
    simp only [hX, hP, hQ] at hxs_len hxs_inj hys hpq htri
    let u := v 0
    -- Extract the letter bijection `f : Fin d ≃ A` from `xs`.
    have hlet : ∀ k : Fin d, ∃ a : A, xs k = [a] := fun k => List.length_eq_one_iff.mp (hxs_len k)
    choose f hf_eq using hlet
    have hf_inj : Function.Injective f := by
      intro i j hij
      by_contra hne
      exact hxs_inj i j hne (by rw [hf_eq i, hf_eq j, hij])
    have hf_bij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, Fintype.card_fin d⟩
    let fEquiv : Fin d ≃ A := Equiv.ofBijective f hf_bij
    -- Pin exact letter counts in `u`.
    have hcnt_ge : ∀ k : Fin d, m + 1 + k.val ≤ u.count (f k) := by
      intro k
      obtain ⟨y, hylen, hysub, hynot⟩ := hys k
      have hy_rep : y = List.replicate (m + 1 + k.val) (f k) := by
        rw [← hylen]
        exact list_eq_replicate_of_other_not_sublist fEquiv k y fun j hj => by
          simpa [fEquiv, hf_eq j] using hynot j hj
      rw [hy_rep, replicate_sublist_iff] at hysub
      exact hysub
    have hsum_eq : ∑ k : Fin d, u.count (f k) = ∑ k : Fin d, (m + 1 + k.val) := by
      have h1 : ∑ k : Fin d, u.count (f k) = ∑ a : A, u.count a :=
        Fintype.sum_equiv fEquiv _ _ fun _ => rfl
      rw [h1, sum_count_eq_length_pure, hlen, length_magicWord]
    have hcnt_eq : ∀ k : Fin d, u.count (f k) = m + 1 + k.val := by
      intro k
      by_contra hne
      have hgt : m + 1 + k.val < u.count (f k) := lt_of_le_of_ne (hcnt_ge k) (Ne.symm hne)
      have hlt : ∑ i : Fin d, (m + 1 + i.val) < ∑ i : Fin d, u.count (f i) :=
        Finset.sum_lt_sum (fun i _ => hcnt_ge i) ⟨k, Finset.mem_univ k, hgt⟩
      omega
    -- Classify every adjacent pair `(ps j, qs j)` into forward or backward orientation.
    have hpq_cls : ∀ j : Fin (d - 1),
        (ps j = [f ⟨j.val, by omega⟩, f ⟨j.val + 1, by omega⟩] ∧
         qs j = [f ⟨j.val + 1, by omega⟩, f ⟨j.val, by omega⟩]) ∨
        (ps j = [f ⟨j.val + 1, by omega⟩, f ⟨j.val, by omega⟩] ∧
         qs j = [f ⟨j.val, by omega⟩, f ⟨j.val + 1, by omega⟩]) := by
      intro j
      obtain ⟨hp_len, hq_len, hx1p, hx2p, hx1q, hx2q, hp_sub, hq_nsub⟩ := hpq j
      have hne : f ⟨j.val, by omega⟩ ≠ f ⟨j.val + 1, by omega⟩ := fun h => by
        have := hf_inj h; simp [Fin.ext_iff] at this
      simp only [hf_eq] at hx1p hx2p hx1q hx2q
      have hp_or := eq_pair_or_swap_of_length_two hne hp_len hx1p hx2p
      have hq_or := eq_pair_or_swap_of_length_two hne hq_len hx1q hx2q
      have hpq_ne : ps j ≠ qs j := fun h => hq_nsub (h ▸ hp_sub)
      rcases hp_or with hp1 | hp2 <;> rcases hq_or with hq1 | hq2
      · exact absurd (hp1.trans hq1.symm) hpq_ne
      · exact Or.inl ⟨hp1, hq2⟩
      · exact Or.inr ⟨hp2, hq1⟩
      · exact absurd (hp2.trans hq2.symm) hpq_ne
    -- Triple witnesses force consecutive pairs to share the same orientation.
    let dir : Fin (d - 1) → Bool := fun j =>
      decide (ps j = [f ⟨j.val, by omega⟩, f ⟨j.val + 1, by omega⟩])
    have hdir_step : ∀ j : Fin (d - 2),
        dir ⟨j.val, by omega⟩ = dir ⟨j.val + 1, by omega⟩ := by
      intro j
      let a₀ := f ⟨j.val, by omega⟩
      let a₁ := f ⟨j.val + 1, by omega⟩
      let a₂ := f ⟨j.val + 2, by omega⟩
      have h01 : a₀ ≠ a₁ := fun h => by have := hf_inj h; simp [Fin.ext_iff] at this
      have h12 : a₁ ≠ a₂ := fun h => by have := hf_inj h; simp [Fin.ext_iff] at this
      have h02 : a₀ ≠ a₂ := fun h => by have := hf_inj h; simp [Fin.ext_iff] at this
      obtain ⟨t₁, t₂, ht1, ht2, htne, hq1, hp1, hq2, hp2⟩ := htri j
      rcases hpq_cls ⟨j.val, by omega⟩ with ⟨hpL, hqL⟩ | ⟨hpL, hqL⟩ <;>
        rcases hpq_cls ⟨j.val + 1, by omega⟩ with ⟨hpR, hqR⟩ | ⟨hpR, hqR⟩
      · simp [dir, hpL, hpR]
      · exfalso
        rw [hqL] at hq1 hq2
        rw [hpR] at hp1 hp2
        have h1eq := eq_triple_of_sublist_pairs h12.symm h01.symm h02.symm ht1 hp1 hq1
        have h2eq := eq_triple_of_sublist_pairs h12.symm h01.symm h02.symm ht2 hp2 hq2
        exact htne (h1eq.trans h2eq.symm)
      · exfalso
        rw [hqL] at hq1 hq2
        rw [hpR] at hp1 hp2
        have h1eq := eq_triple_of_sublist_pairs h01 h12 h02 ht1 hq1 hp1
        have h2eq := eq_triple_of_sublist_pairs h01 h12 h02 ht2 hq2 hp2
        exact htne (h1eq.trans h2eq.symm)
      · have hneL : [a₁, a₀] ≠ [a₀, a₁] := fun h => h01 (List.cons.inj h).1.symm
        have hneR : [a₂, a₁] ≠ [a₁, a₂] := fun h => h12 (List.cons.inj h).1.symm
        simp [dir, hpL, hpR, a₀, a₁, a₂, hneL, hneR]
    have hdir_const : ∀ j : Fin (d - 1), dir j = dir ⟨0, by omega⟩ := by
      have haux : ∀ (n : ℕ) (hn : n < d - 1), dir ⟨n, hn⟩ = dir ⟨0, by omega⟩ := by
        intro n
        induction n with
        | zero => intro _; rfl
        | succ n ih =>
          intro hn
          rw [← hdir_step ⟨n, by omega⟩, ih (by omega)]
      intro j
      exact haux j.val j.isLt
    let σ : Equiv.Perm A := e.symm.trans fEquiv
    have heσ : e.trans σ = fEquiv := by
      ext k; simp [σ]
    have hmapW : List.map σ W = magicWord fEquiv m := by
      rw [show W = magicWord e m from rfl, map_magicWord, heσ]
    cases h0 : dir ⟨0, by omega⟩ with
    | true =>
      have hno : ∀ (j : ℕ) (hj : j + 1 < d),
          ¬ ([fEquiv ⟨j + 1, hj⟩, fEquiv ⟨j, by omega⟩]).Sublist u := by
        intro j hj
        have hdj : dir ⟨j, by omega⟩ = true := (hdir_const ⟨j, by omega⟩).trans h0
        rcases hpq_cls ⟨j, by omega⟩ with ⟨_, hq⟩ | ⟨hp, _⟩
        · have hnsub := (hpq ⟨j, by omega⟩).2.2.2.2.2.2.2
          rwa [hq] at hnsub
        · exfalso
          have hne : f ⟨j, by omega⟩ ≠ f ⟨j + 1, hj⟩ := fun h => by
            have := hf_inj h; simp [Fin.ext_iff] at this
          have : ps ⟨j, by omega⟩ = [f ⟨j, by omega⟩, f ⟨j + 1, hj⟩] :=
            of_decide_eq_true hdj
          rw [hp] at this
          exact hne (List.cons.inj this).1.symm
      have hpw : u.Pairwise (fun x y => fEquiv.symm x ≤ fEquiv.symm y) :=
        pairwise_le_of_no_adj_rev fEquiv.symm u
          (fun k => by simp [fEquiv, hcnt_eq k])
          (fun j hj => by simpa [fEquiv] using hno j hj)
      have hu_eq : u = magicWord fEquiv m := by
        have h := eq_flatten_replicate_of_pairwise fEquiv.symm (List.finRange d)
          (List.pairwise_lt_finRange d) u hpw (fun x _ => List.mem_finRange _)
        rw [h, magicWord_eq_flatten]
        congr 1
        refine List.map_congr_left fun k _ => ?_
        simp [fEquiv, hcnt_eq k]
      refine ⟨subwordAutOfPerm σ, ?_⟩
      rw [subwordAutOfPerm_apply, hmapW]
      exact hu_eq.symm
    | false =>
      have hno_rev : ∀ (j : ℕ) (hj : j + 1 < d),
          ¬ ([fEquiv ⟨j + 1, hj⟩, fEquiv ⟨j, by omega⟩]).Sublist u.reverse := by
        intro j hj hsub
        have hsub' : ([fEquiv ⟨j, by omega⟩, fEquiv ⟨j + 1, hj⟩]).Sublist u := by
          have hrev := List.reverse_sublist.mpr hsub
          simpa using hrev
        have hdj : dir ⟨j, by omega⟩ = false := (hdir_const ⟨j, by omega⟩).trans h0
        rcases hpq_cls ⟨j, by omega⟩ with ⟨hp, _⟩ | ⟨_, hq⟩
        · simp [dir, hp] at hdj
        · have hnsub := (hpq ⟨j, by omega⟩).2.2.2.2.2.2.2
          rw [hq] at hnsub
          exact hnsub hsub'
      have hpw : u.reverse.Pairwise (fun x y => fEquiv.symm x ≤ fEquiv.symm y) :=
        pairwise_le_of_no_adj_rev fEquiv.symm u.reverse
          (fun k => by rw [List.count_reverse]; simp [fEquiv, hcnt_eq k])
          (fun j hj => by simpa [fEquiv] using hno_rev j hj)
      have hurev_eq : u.reverse = magicWord fEquiv m := by
        have h := eq_flatten_replicate_of_pairwise fEquiv.symm (List.finRange d)
          (List.pairwise_lt_finRange d) u.reverse hpw (fun x _ => List.mem_finRange _)
        rw [h, magicWord_eq_flatten]
        congr 1
        refine List.map_congr_left fun k _ => ?_
        simp [fEquiv, List.count_reverse, hcnt_eq k]
      refine ⟨(subwordAutOfPerm σ).trans (subwordAutReverse A), ?_⟩
      rw [RelIso.trans_apply, subwordAutOfPerm_apply, subwordAutReverse_apply, hmapW, ← hurev_eq,
        List.reverse_reverse]
  · rintro ⟨α, hα⟩
    have hinv := (autInvariant_iff.mp hOrb_pure.autInvariant) α ![W]
    have hvec : (fun i : Fin 1 => α ((![W] : Fin 1 → List A) i)) = v := by
      funext i
      rw [Fin.eq_zero i]
      exact hα
    rw [hvec] at hinv
    exact hinv.mp hW_holds

/-- **Corollary `level-by-level-pure`** (Section 2 & Section 5):
Let `A` be a finite alphabet with `|A| ≥ 3` and let `i ≥ 2`. A `k`-ary relation `R ⊆ (A*)^k` is
definable in the `Σᵢ`-fragment over the pure subword structure `(A*, ≼)` if and only if `R` is
automorphism-invariant and belongs to `Σᵢ⁰`. -/
theorem sigma_definable_pure_iff_autInvariant_arithmetical [Fintype A] [Primcodable A]
    (hcard : 3 ≤ Fintype.card A) {i : ℕ} (hi : 2 ≤ i) {k : ℕ}
    {R : (Fin k → List A) → Prop} :
    SigmaDefinablePure i R ↔
      AutInvariant R ∧ TauCeti.ArithmeticalHierarchy.IsSigma ∅ i R := by
  constructor
  · intro h
    exact ⟨h.autInvariant, sigmaDefinableWith_isSigma (h.toWith Set.univ)⟩
  · rintro ⟨hInv, hSig⟩
    let e : Fin (Fintype.card A) ≃ A := (Fintype.equivFin A).symm
    let W : List A := magicWord e 5
    have hWithW : SigmaDefinableWith ({W} : Set (List A)) i R :=
      (sigma_definable_magicWord_iff_arithmetical hcard e le_rfl (by omega)).mpr hSig
    obtain ⟨φ, hφ_sig, hφ⟩ := hWithW.exists_formula
    obtain ⟨cs, ψ₀, hψ₀_sig, hψ₀⟩ := exists_pure_formula_of_withConstants φ hφ_sig
    let g : Fin (k + cs.length) → Fin (k + 1) :=
      Fin.addCases (fun j => j.castSucc) (fun _ => Fin.last k)
    have hQ_pure : SigmaDefinablePure i
        (fun u : Fin (k + 1) → List A => RealizePure ψ₀ (u ∘ g)) :=
      (SigmaDefinablePure.of_formula ψ₀ hψ₀_sig fun _ => Iff.rfl).comp g
    have hQ_snocW : ∀ v : Fin k → List A, RealizePure ψ₀ (Fin.snoc v W ∘ g) ↔ R v := by
      intro v
      have hcomp : Fin.snoc (α := fun _ => List A) v W ∘ g =
          Fin.append v (fun j : Fin cs.length => (cs.get j : List A)) := by
        funext t
        refine Fin.addCases ?_ ?_ t
        · intro j; simp [g, Fin.snoc_castSucc, Fin.append_left]
        · intro j
          have hW : (cs.get j : List A) = W := (cs.get j).2
          rw [List.get_eq_getElem] at hW
          simp [g, Fin.snoc_last, Fin.append_right, hW]
      rw [hcomp, ← hψ₀ v, ← hφ v]
    have hOrb : SigmaDefinablePure i
        (fun u : Fin (k + 1) → List A => ∃ α : SubwordAut A, α W = u (Fin.last k)) :=
      ((sigma2_pure_orbit_magicWord hcard e 5).of_le hi).comp ![Fin.last k]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi
    have hEx : SigmaDefinablePure (m + 2)
        (fun v : Fin k → List A =>
          ∃ y : List A, RealizePure ψ₀ (Fin.snoc v y ∘ g) ∧ ∃ α : SubwordAut A, α W = y) := by
      refine (hQ_pure.and hOrb).exists_last.of_iff fun v => ?_
      refine exists_congr fun y => ?_
      simp [Fin.snoc_last]
    refine hEx.of_iff fun v => ?_
    constructor
    · rintro ⟨y, hyQ, α, rfl⟩
      have hQ_inv := (autInvariant_iff.mp hQ_pure.autInvariant) α.symm (Fin.snoc v (α W))
      have hvec : (fun t : Fin (k + 1) => α.symm (Fin.snoc (α := fun _ => List A) v (α W) t)) =
          Fin.snoc (fun j : Fin k => α.symm (v j)) W := by
        funext t
        refine Fin.lastCases ?_ ?_ t
        · simp [Fin.snoc_last]
        · intro j; simp [Fin.snoc_castSucc]
      rw [hvec] at hQ_inv
      have hR_symm : R (fun j => α.symm (v j)) := (hQ_snocW _).mp (hQ_inv.mp hyQ)
      exact (autInvariant_iff.mp hInv α.symm v).mpr hR_symm
    · intro hRv
      exact ⟨W, (hQ_snocW v).mpr hRv, RelIso.refl _, rfl⟩

end LevelByLevelPure

/-! ### Section 5, Part 3: Observation `sigma1-pure` (`|A| ≥ 2`) -/

section ObservationSigma1Pure

variable {A : Type*}

/-- First part of **Observation `sigma1-pure`** (Section 2 & Section 5):
For any finite alphabet `A` with `|A| ≥ 2`, there exists an undecidable binary relation
`R ⊆ (A*)^2` definable in the pure `Σ₁`-fragment over `(A*, ≼)`. -/
theorem exists_undecidable_binary_sigma1_pure [Fintype A] [Primcodable A]
    (hcard : 2 ≤ Fintype.card A) :
    ∃ R : (Fin 2 → List A) → Prop, SigmaDefinablePure 1 R ∧ ¬ ComputablePred R := by
  let a : A := (Fintype.equivFin A).symm ⟨0, by omega⟩
  obtain ⟨W, K, hK_undec, hDefK⟩ := exists_undecidable_unary_sigma1_single_const hcard a
  obtain ⟨ψ, hψ_sig, hψ⟩ := exists_pure_sigma1_of_single_const hDefK
  refine ⟨fun u : Fin 2 → List A => RealizePure ψ u,
    SigmaDefinablePure.of_formula ψ hψ_sig fun _ => Iff.rfl, fun hcomp => hK_undec ?_⟩
  let f : ℕ → Fin 2 → List A := fun n => ![List.replicate n a, W]
  have hf_prim : Primrec f := by
    have h0 : Primrec fun n : ℕ => List.replicate n a := by
      refine (Primrec.nat_iterate Primrec.id (Primrec.const ([] : List A))
        (Primrec.list_cons.comp (Primrec.const a) Primrec.snd).to₂).of_eq fun n => ?_
      dsimp only [id]
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply', ih, List.replicate_succ]
    have hcoord : ∀ j : Fin 2, Primrec fun n : ℕ => f n j := by
      intro j; fin_cases j
      · exact h0
      · exact Primrec.const W
    exact Primrec.fin_curry.mpr (Primrec.fin_curry₁.mpr hcoord).swap
  obtain ⟨inst, hdec⟩ := hcomp
  let _ : DecidablePred (fun n => RealizePure ψ (f n)) := fun n => inst (f n)
  have hK' : ComputablePred (fun n => RealizePure ψ (f n)) :=
    ⟨inferInstance, hdec.comp hf_prim.to_comp⟩
  refine hK'.of_eq fun n => ?_
  let v0 : Fin 1 → List A := ![List.replicate n a]
  have hsnoc : f n = Fin.snoc v0 W := by
    funext j; fin_cases j <;> rfl
  rw [hsnoc, ← hψ v0]
  constructor
  · rintro ⟨m, hKm, hrep⟩
    have hm : m = n := by simpa [v0] using congrArg List.length hrep.symm
    rwa [← hm]
  · intro hKn
    exact ⟨n, hKn, rfl⟩

private theorem sublist_append_left_right_iff (x y u v : List A) :
    (x ++ u ++ y).Sublist (x ++ v ++ y) ↔ u.Sublist v := by
  have hleft : ∀ (p q r : List A), (p ++ q).Sublist (p ++ r) ↔ q.Sublist r := by
    intro p
    induction p with
    | nil => intro _ _; simp
    | cons a p ih =>
      intro q r
      simp only [List.cons_append, List.cons_sublist_cons]
      exact ih q r
  have hright : ∀ (q r s : List A), (q ++ s).Sublist (r ++ s) ↔ q.Sublist r := by
    intro q r s
    rw [← List.reverse_sublist, List.reverse_append, List.reverse_append, hleft,
      List.reverse_sublist]
  rw [hright, hleft]

private theorem realizeBoundedPure_append_context_of_isQF {k n : ℕ}
    {φ : Language.order.BoundedFormula (Fin k) n} (hqf : φ.IsQF) (x y : List A)
    (v : Fin k → List A) (xs : Fin n → List A) :
    RealizeBoundedPure φ (fun i => x ++ v i ++ y) (fun j => x ++ xs j ++ y) ↔
      RealizeBoundedPure φ v xs := by
  induction hqf with
  | falsum =>
    change RealizeBoundedPure ⊥ _ _ ↔ RealizeBoundedPure ⊥ _ _
    rw [realizeBoundedPure_falsum, realizeBoundedPure_falsum]
  | of_isAtomic hat =>
    cases hat with
    | equal t₁ t₂ =>
      obtain ⟨i, j, hij⟩ := realizeBoundedPure_equal_iff (A := A) t₁ t₂
      rw [hij, hij]
      have helim : ∀ s : Fin k ⊕ Fin n,
          Sum.elim (fun i => x ++ v i ++ y) (fun j => x ++ xs j ++ y) s =
            x ++ Sum.elim v xs s ++ y := fun s => by cases s <;> rfl
      rw [helim i, helim j]
      simp [List.append_assoc]
    | rel R ts =>
      obtain ⟨i, j, hij⟩ := realizeBoundedPure_rel_iff (A := A) R ts
      change RealizeBoundedPure (BoundedFormula.rel R ts) _ _ ↔
        RealizeBoundedPure (BoundedFormula.rel R ts) _ _
      rw [hij, hij]
      have helim : ∀ s : Fin k ⊕ Fin n,
          Sum.elim (fun i => x ++ v i ++ y) (fun j => x ++ xs j ++ y) s =
            x ++ Sum.elim v xs s ++ y := fun s => by cases s <;> rfl
      rw [helim i, helim j]
      exact sublist_append_left_right_iff x y _ _
  | imp _ _ ih₁ ih₂ =>
    rw [realizeBoundedPure_imp, realizeBoundedPure_imp, ih₁, ih₂]

private theorem realizeBoundedPure_append_context_of_sigma1 {k n : ℕ}
    {φ : Language.order.BoundedFormula (Fin k) n} (hφ : IsSigmaFormula 1 φ)
    (x y : List A) (v : Fin k → List A) (xs : Fin n → List A)
    (h : RealizeBoundedPure φ v xs) :
    RealizeBoundedPure φ (fun i => x ++ v i ++ y) (fun j => x ++ xs j ++ y) := by
  have h' : ExClosure (fun _ ψ => IsPiFormula 0 ψ) n φ := isSigmaFormula_succ_iff.mp hφ
  clear hφ
  induction h' with
  | base hpi =>
    exact (realizeBoundedPure_append_context_of_isQF (isPiFormula_zero_iff.mp hpi) x y v xs).mpr h
  | ex _ ih =>
    rw [realizeBoundedPure_ex] at h ⊢
    obtain ⟨w, hw⟩ := h
    refine ⟨x ++ w ++ y, ?_⟩
    have hsnoc : Fin.snoc (fun j => x ++ xs j ++ y) (x ++ w ++ y) =
        fun j => x ++ Fin.snoc (α := fun _ => List A) xs w j ++ y := by
      funext j
      refine Fin.lastCases ?_ ?_ j
      · simp [Fin.snoc_last]
      · intro i; simp [Fin.snoc_castSucc]
    rw [hsnoc]
    exact ih (Fin.snoc xs w) hw

/-- Every language `L ⊆ A*` definable in the pure `Σ₁`-fragment over `(A*, ≼)` is closed under
arbitrary prefix and suffix insertion (`A* L A* ⊆ L`). -/
theorem sigma1_pure_lang_closed_under_factors {L : Set (List A)}
    (hL : LangSigmaDefinablePure 1 L) :
    ∀ x u y : List A, u ∈ L → x ++ u ++ y ∈ L := by
  obtain ⟨φ, hsig, hφ⟩ := (langSigmaDefinablePure_iff.mp hL).exists_formula
  intro x u y hu
  have hreal : RealizeBoundedPure φ ![u] Fin.elim0 :=
    (realizePure_iff_bounded φ ![u]).mp ((hφ ![u]).mp hu)
  have hreal' := realizeBoundedPure_append_context_of_sigma1 hsig x y ![u] Fin.elim0 hreal
  have hvec : (fun i : Fin 1 => x ++ (![u] : Fin 1 → List A) i ++ y) = ![x ++ u ++ y] := by
    funext i; rw [Fin.eq_zero i]; rfl
  have helm : (fun j : Fin 0 => x ++ (Fin.elim0 : Fin 0 → List A) j ++ y) = Fin.elim0 :=
    funext fun j => Fin.elim0 j
  rw [hvec, helm] at hreal'
  exact (hφ ![x ++ u ++ y]).mpr ((realizePure_iff_bounded φ ![x ++ u ++ y]).mpr hreal')

/-- The language `⋃_{a ∈ A} a*` of all monochromatic words over `A` (Section 5, Observation
`sigma1-pure`). -/
def unionUnaryStars (A : Type*) : Language A :=
  {w : List A | ∃ a : A, ∀ c ∈ w, c = a}

private theorem subwordAut_nil (α : SubwordAut A) : α [] = [] := by
  have hsub : (α []).Sublist [] := by
    have h := (α.map_rel_iff (a := []) (b := α.symm [])).mpr (List.nil_sublist _)
    simpa using h
  exact List.sublist_nil.mp hsub

private theorem length_eq_one_iff_atom (w : List A) :
    w.length = 1 ↔ w ≠ [] ∧ ∀ z : List A, z.Sublist w → z = [] ∨ z = w := by
  constructor
  · intro hlen
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hlen
    refine ⟨List.cons_ne_nil _ _, fun z hz => ?_⟩
    cases hz with
    | cons _ hz' => exact Or.inl (List.sublist_nil.mp hz')
    | cons_cons _ hz' => exact Or.inr (congrArg (List.cons a) (List.sublist_nil.mp hz'))
  · rintro ⟨hne, hat⟩
    cases w with
    | nil => exact absurd rfl hne
    | cons a t =>
      cases t with
      | nil => rfl
      | cons b t' =>
        exfalso
        have hsub : ([a]).Sublist (a :: b :: t') := List.Sublist.cons_cons a (List.nil_sublist _)
        rcases hat [a] hsub with h | h
        · exact List.cons_ne_nil _ _ h
        · have := congrArg List.length h; simp at this

private theorem subwordAut_length_eq_one_iff (α : SubwordAut A) (w : List A) :
    (α w).length = 1 ↔ w.length = 1 := by
  rw [length_eq_one_iff_atom, length_eq_one_iff_atom]
  have hnil := subwordAut_nil α
  constructor
  · rintro ⟨hne, hat⟩
    refine ⟨fun h => hne (by rw [h, hnil]), fun z hz => ?_⟩
    rcases hat (α z) (α.map_rel_iff.mpr hz) with h | h
    · exact Or.inl (α.injective (h.trans hnil.symm))
    · exact Or.inr (α.injective h)
  · rintro ⟨hne, hat⟩
    refine ⟨fun h => hne (α.injective (h.trans hnil.symm)), fun z hz => ?_⟩
    have hz' : (α.symm z).Sublist w := by
      have h := (α.map_rel_iff (a := α.symm z) (b := w)).mp
      rw [RelIso.apply_symm_apply] at h
      exact h hz
    rcases hat (α.symm z) hz' with h | h
    · left; have := congrArg α h; simpa [hnil] using this
    · right; have := congrArg α h; simpa using this

/-- The language `⋃_{a ∈ A} a*` is automorphism-invariant over `(A*, ≼)`. -/
theorem autInvariant_unionUnaryStars [Nonempty A] :
    AutInvariant (fun v : Fin 1 → List A => v 0 ∈ unionUnaryStars A) := by
  have hchar : ∀ w : List A, w ∈ unionUnaryStars A ↔
      ∀ u v : List A, u.length = 1 → v.length = 1 → u.Sublist w → v.Sublist w → u = v := by
    intro w
    constructor
    · rintro ⟨a, ha⟩ u v hu hv hus hvs
      obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hu
      obtain ⟨y, rfl⟩ := List.length_eq_one_iff.mp hv
      rw [ha x (List.singleton_sublist.mp hus), ha y (List.singleton_sublist.mp hvs)]
    · intro hall
      cases w with
      | nil => exact ⟨Classical.arbitrary A, fun _ h => absurd h List.not_mem_nil⟩
      | cons a t =>
        refine ⟨a, fun c hc => ?_⟩
        have heq := hall [c] [a] rfl rfl (List.singleton_sublist.mpr hc)
          (List.singleton_sublist.mpr List.mem_cons_self)
        exact (List.cons.inj heq).1
  rw [autInvariant_iff]
  intro α v
  change v 0 ∈ unionUnaryStars A ↔ α (v 0) ∈ unionUnaryStars A
  rw [hchar, hchar]
  constructor
  · intro h u₁ u₂ hu₁ hu₂ hs₁ hs₂
    have h1 : (α.symm u₁).length = 1 :=
      (subwordAut_length_eq_one_iff α (α.symm u₁)).mp (by simpa using hu₁)
    have h2 : (α.symm u₂).length = 1 :=
      (subwordAut_length_eq_one_iff α (α.symm u₂)).mp (by simpa using hu₂)
    have h1s : (α.symm u₁).Sublist (v 0) :=
      (α.map_rel_iff (a := α.symm u₁) (b := v 0)).mp (by simpa using hs₁)
    have h2s : (α.symm u₂).Sublist (v 0) :=
      (α.map_rel_iff (a := α.symm u₂) (b := v 0)).mp (by simpa using hs₂)
    have heq := h (α.symm u₁) (α.symm u₂) h1 h2 h1s h2s
    have := congrArg α heq
    simpa using this
  · intro h u₁ u₂ hu₁ hu₂ hs₁ hs₂
    exact α.injective (h (α u₁) (α u₂)
      ((subwordAut_length_eq_one_iff α u₁).mpr hu₁)
      ((subwordAut_length_eq_one_iff α u₂).mpr hu₂)
      (α.map_rel_iff.mpr hs₁)
      (α.map_rel_iff.mpr hs₂))

/-- The language `⋃_{a ∈ A} a*` is regular (`Language.IsRegular`) for any finite nonempty
alphabet `A`. -/
theorem isRegular_unionUnaryStars [Finite A] [Nonempty A] :
    (unionUnaryStars A).IsRegular := by
  classical
  let _ : Fintype A := Fintype.ofFinite A
  let M : DFA A (Option (Option A)) :=
    { step := fun s c => match s with
        | none => some (some c)
        | some (some a) => if c = a then some (some a) else some none
        | some none => some none
      start := none
      accept := {s | s ≠ some none} }
  have hsink : ∀ w : List A, M.evalFrom (some none) w = some none := by
    intro w; induction w with
    | nil => rfl
    | cons _ _ ih => exact ih
  have hsome : ∀ (a : A) (w : List A),
      M.evalFrom (some (some a)) w = if ∀ c ∈ w, c = a then some (some a) else some none := by
    intro a w
    induction w with
    | nil => simp [DFA.evalFrom]
    | cons x xs ih =>
      simp only [DFA.evalFrom_cons, M, List.mem_cons, forall_eq_or_imp]
      by_cases hxa : x = a
      · subst hxa
        simp only [ite_true, true_and]
        exact ih
      · simp only [hxa, ite_false, false_and]
        exact hsink xs
  refine Language.isRegular_iff.mpr ⟨Option (Option A), inferInstance, M, ?_⟩
  ext w
  change M.evalFrom none w ≠ some none ↔ ∃ a : A, ∀ c ∈ w, c = a
  cases w with
  | nil =>
    simp only [DFA.evalFrom_nil, ne_eq, reduceCtorEq, not_false_eq_true, List.not_mem_nil,
      IsEmpty.forall_iff, implies_true, exists_const]
  | cons x xs =>
    simp only [DFA.evalFrom_cons]
    change M.evalFrom (some (some x)) xs ≠ some none ↔ _
    rw [hsome x xs]
    split_ifs with h
    · refine ⟨fun _ => ⟨x, fun c hc => ?_⟩, fun _ => by simp⟩
      rcases List.mem_cons.mp hc with rfl | hxs
      · rfl
      · exact h c hxs
    · refine ⟨fun hne => absurd rfl hne, fun ⟨a, ha⟩ => ?_⟩
      have hxa : x = a := ha x List.mem_cons_self
      exact absurd (fun c hc => (ha c (List.mem_cons_of_mem _ hc)).trans hxa.symm) h

/-- For `|A| ≥ 2`, the language `⋃_{a ∈ A} a*` is NOT definable in the pure `Σ₁`-fragment over
`(A*, ≼)`. -/
theorem not_sigma1_pure_unionUnaryStars [Fintype A] (hcard : 2 ≤ Fintype.card A) :
    ¬ LangSigmaDefinablePure 1 (unionUnaryStars A) := by
  intro hDef
  let e : Fin (Fintype.card A) ≃ A := (Fintype.equivFin A).symm
  let a : A := e ⟨0, by omega⟩
  let b : A := e ⟨1, by omega⟩
  have hab : a ≠ b := fun h => by have := e.injective h; simp [Fin.ext_iff] at this
  have ha_mem : [a] ∈ unionUnaryStars A := ⟨a, fun c hc => by simpa using hc⟩
  have hab_mem : [] ++ [a] ++ [b] ∈ unionUnaryStars A :=
    sigma1_pure_lang_closed_under_factors hDef [] [a] [b] ha_mem
  rcases hab_mem with ⟨c, hc⟩
  have h1 : a = c := hc a (by simp)
  have h2 : b = c := hc b (by simp)
  exact hab (h1.trans h2.symm)

/-- **Observation `sigma1-pure`** (Section 2 & Section 5):
Let `A` be a finite alphabet with `|A| ≥ 2`. There exists an undecidable binary relation definable
in the `Σ₁`-fragment over `(A*, ≼)`, yet there exists an automorphism-invariant regular language
over `A` that is not definable in the `Σ₁`-fragment over `(A*, ≼)`. -/
theorem obs_sigma1_pure [Fintype A] [Primcodable A] (hcard : 2 ≤ Fintype.card A) :
    (∃ R : (Fin 2 → List A) → Prop, SigmaDefinablePure 1 R ∧ ¬ ComputablePred R) ∧
    (∃ L : Language A,
      AutInvariant (fun v : Fin 1 → List A => v 0 ∈ L) ∧
      L.IsRegular ∧
      ¬ LangSigmaDefinablePure 1 L) := by
  have : Nonempty A := Fintype.card_pos_iff.mp (by omega)
  exact ⟨exists_undecidable_binary_sigma1_pure hcard,
    ⟨unionUnaryStars A, autInvariant_unionUnaryStars, isRegular_unionUnaryStars,
      not_sigma1_pure_unionUnaryStars hcard⟩⟩

end ObservationSigma1Pure

/-! ### Concrete intended-domain non-vacuity witnesses -/

section NonVacuityWitnesses

/-- Non-vacuity witness for **Theorem `thm:main`**, **Corollary `level-by-level-constants`**,
**Remark `rem:single-constant`**, and **Corollary `level-by-level-pure`** on the concrete
3-letter alphabet `Fin 3` and the nontrivial automorphism-invariant relation `v 0 ≼ v 1`. -/
theorem witness_main_and_pure_fin3 :
    let R : (Fin 2 → List (Fin 3)) → Prop := fun v => (v 0).Sublist (v 1)
    SigmaDefinable 1 R ∧
    SigmaDefinablePure 2 R ∧
    AutInvariant R ∧
    TauCeti.ArithmeticalHierarchy.IsSigma ∅ 2 R ∧
    R ![ [0, 1], [2, 0, 1, 2] ] ∧
    ¬ R ![ [0, 1], [1, 0] ] := by
  intro R
  have hPure1 : SigmaDefinablePure 1 R :=
    sigmaDefinablePure_iff_with_empty.mpr (SigmaDefinableWith.var_sublist 0 1)
  have hPure2 : SigmaDefinablePure 2 R := hPure1.of_le (by omega)
  have hcard : 3 ≤ Fintype.card (Fin 3) := by simp
  have hAll := (sigma_definable_pure_iff_autInvariant_arithmetical hcard (i := 2) le_rfl).mp hPure2
  refine ⟨sigmaDefinable_iff.mpr (hPure1.toWith Set.univ), hPure2, hAll.1, hAll.2,
    by decide, by decide⟩

/-- Non-vacuity witness for **Observation `sigma1-pure`** and
**Observation `thm:magicConstantUndecidable`** on the concrete 2-letter alphabet `Fin 2`. -/
theorem witness_binary_observations_fin2 :
    (∃ R : (Fin 2 → List (Fin 2)) → Prop, SigmaDefinablePure 1 R ∧ ¬ ComputablePred R) ∧
    (∃ L : Language (Fin 2),
      AutInvariant (fun v : Fin 1 → List (Fin 2) => v 0 ∈ L) ∧
      L.IsRegular ∧ ¬ LangSigmaDefinablePure 1 L ∧ [0, 0] ∈ L ∧ [0, 1] ∉ L) ∧
    (∃ W : List (Fin 2), ¬ ComputablePred fun c : ℕ =>
      ∃ φ : Language.order.Formula (Fin 1),
        IsSigmaFormula 1 φ ∧ orderFormulaCode φ = c ∧ RealizePure φ ![W]) := by
  have hcard : 2 ≤ Fintype.card (Fin 2) := by simp
  refine ⟨exists_undecidable_binary_sigma1_pure hcard,
    ⟨unionUnaryStars (Fin 2), autInvariant_unionUnaryStars, isRegular_unionUnaryStars,
      not_sigma1_pure_unionUnaryStars hcard,
      ⟨0, fun c hc => by simp only [List.mem_cons, List.not_mem_nil,
        or_false] at hc; rcases hc with rfl | rfl <;> rfl⟩,
      fun ⟨a, ha⟩ => by
        have h0 : (0 : Fin 2) = a := ha 0 (by simp)
        have h1 : (1 : Fin 2) = a := ha 1 (by simp)
        exact absurd (h0.trans h1.symm) (by decide)⟩,
    exists_magicConstant_sigma1_pure_undecidable hcard⟩

end NonVacuityWitnesses

end Papers.arxiv_2210_15642
