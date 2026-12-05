module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Ezra and Ron D. Rothblum, "Small
   Circuits Imply Efficient Arthur-Merlin Protocols", lipics-itcs-2022-67, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2022.67. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import Papers.lipics_itcs_2022_67.Models

import CslibFrontier.Foundations.BooleanAnalysis.InnerProduct
import Mathlib.Data.Nat.Log
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear-Algebraic Width Pruning and Size Lower Bound for `DNF ∘ T` Circuits

This module formalizes two foundational properties of `DNF ∘ T` circuits (Section 1.2.1 of
`lipics-itcs-2022-67`):

1. **Width pruning (`exists_narrow_dnf_comp_linear`)**: every consistent term of a `DNF ∘ T`
   circuit defines an affine subspace over `GF(2)` whose codimension equals the rank `r` of its
   linear equations. Extracting a maximal linearly independent subset of literals preserves the
   term's semantics identically, and every consistent term of rank `r` is satisfied on exactly
   `2 ^ (m - r)` of the `2 ^ m` inputs. Deleting all terms of rank exceeding `⌈log₂(S / δ)⌉` yields
   a `DNF ∘ T` circuit of width at most `⌈log₂(S / δ)⌉` and size at most `S` that disagrees with
   the original circuit on at most a `δ` fraction of inputs (with one-sided error).
2. **Size lower bound for approximating `IP₂` (`le_size_add_one_of_approximatesIP2`)**: every
   `DNF ∘ T` circuit of size `S` computing `IP₂` on more than `5 / 6` of all `2 ^ (2n)` inputs
   satisfies `n ≤ S + 1`, proved via the spectral norm bound `2 ^ S - 1` on `S`-term `DNF ∘ T`
   circuits and the flat Fourier spectrum of `IP₂`.
-/

public section

namespace Papers.lipics_itcs_2022_67

open Cslib Cslib.BitString Cslib.Logic.PL Finset
open scoped BigOperators

/-! ### Linear-Algebraic Term Reduction and Exact Solution Counting -/

/-- The `j`-th coordinate linear functional `v ↦ (T v) j` of a linear code `T`. -/
def rowForm {m n' : ℕ} (T : LinearCode m n') (j : Fin n') :
    (Fin m → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
  (LinearMap.proj j).comp T

private noncomputable def pruneTermAux {m n' : ℕ} (T : LinearCode m n') :
    Submodule (ZMod 2) ((Fin m → ZMod 2) →ₗ[ZMod 2] ZMod 2) →
      Term (Fin n') → Term (Fin n')
  | _, [] => []
  | W, l :: rest =>
    by
      classical
      exact if rowForm T l.1 ∈ W then
        pruneTermAux T W rest
      else
        l :: pruneTermAux T (W ⊔ Submodule.span (ZMod 2) {rowForm T l.1}) rest

/-- Extract a linearly independent sub-term of `t` with respect to the rows of `T`. -/
noncomputable def pruneTerm {m n' : ℕ} (T : LinearCode m n') (t : Term (Fin n')) :
    Term (Fin n') :=
  pruneTermAux T ⊥ t

private theorem pruneTermAux_subset {m n' : ℕ} (T : LinearCode m n')
    (W : Submodule (ZMod 2) ((Fin m → ZMod 2) →ₗ[ZMod 2] ZMod 2))
    (t : Term (Fin n')) :
    ∀ l ∈ pruneTermAux T W t, l ∈ t := by
  classical
  induction t generalizing W with
  | nil => intro l hl; exact hl
  | cons a rest ih =>
    intro l hl
    simp only [pruneTermAux] at hl
    split_ifs at hl with hmem
    · exact List.mem_cons_of_mem a (ih W l hl)
    · rcases List.mem_cons.mp hl with rfl | hl'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem a (ih _ l hl')

private theorem pruneTermAux_span {m n' : ℕ} (T : LinearCode m n')
    (W : Submodule (ZMod 2) ((Fin m → ZMod 2) →ₗ[ZMod 2] ZMod 2))
    (t : Term (Fin n')) :
    ∀ l ∈ t, rowForm T l.1 ∈
      W ⊔ Submodule.span (ZMod 2) ((fun p : Literal (Fin n') ↦ rowForm T p.1) ''
        {p | p ∈ pruneTermAux T W t}) := by
  classical
  induction t generalizing W with
  | nil => intro l hl; cases hl
  | cons a rest ih =>
    intro l hl
    rcases List.mem_cons.mp hl with rfl | hl'
    · simp only [pruneTermAux]
      split_ifs with hmem
      · exact Submodule.mem_sup_left hmem
      · exact Submodule.mem_sup_right (Submodule.subset_span ⟨l, List.mem_cons_self, rfl⟩)
    · simp only [pruneTermAux]
      split_ifs with hmem
      · exact ih W l hl'
      · have hih := ih (W ⊔ Submodule.span (ZMod 2) {rowForm T a.1}) l hl'
        let W' := W ⊔ Submodule.span (ZMod 2) {rowForm T a.1}
        have hle :
            W' ⊔ Submodule.span (ZMod 2) ((fun p : Literal (Fin n') ↦ rowForm T p.1) ''
                {p | p ∈ pruneTermAux T W' rest}) ≤
            W ⊔ Submodule.span (ZMod 2) ((fun p : Literal (Fin n') ↦ rowForm T p.1) ''
              {p | p ∈ a :: pruneTermAux T W' rest}) := by
          refine sup_le (sup_le le_sup_left ?_) ?_
          · exact le_sup_of_le_right (Submodule.span_mono fun _ hx ↦ by
              rcases Set.mem_singleton_iff.mp hx with rfl
              exact ⟨a, List.mem_cons_self, rfl⟩)
          · exact le_sup_of_le_right (Submodule.span_mono fun _ ⟨p, hp, hpeq⟩ ↦
              ⟨p, List.mem_cons_of_mem a hp, hpeq⟩)
        exact hle hih

private theorem pruneTermAux_linearIndependent_aux {m n' : ℕ} (T : LinearCode m n')
    (W : Submodule (ZMod 2) ((Fin m → ZMod 2) →ₗ[ZMod 2] ZMod 2))
    (t : Term (Fin n')) :
    ∀ (c : Fin (pruneTermAux T W t).length → ZMod 2),
      (∑ i : Fin (pruneTermAux T W t).length, c i • rowForm T ((pruneTermAux T W t)[i]).1) ∈ W →
      ∀ i, c i = 0 := by
  classical
  induction t generalizing W with
  | nil => intro c _ i; exact Fin.elim0 i
  | cons a rest ih =>
    suffices ∀ (L : List (Literal (Fin n'))), L = pruneTermAux T W (a :: rest) →
        ∀ (c : Fin L.length → ZMod 2),
          (∑ i : Fin L.length, c i • rowForm T (L[i]).1) ∈ W → ∀ i, c i = 0 from
      this _ rfl
    intro L hL
    by_cases hmem : rowForm T a.1 ∈ W
    · have hEq : L = pruneTermAux T W rest := by simpa [pruneTermAux, hmem] using hL
      subst hEq
      exact ih W
    · have hEq : L =
          a :: pruneTermAux T (W ⊔ Submodule.span (ZMod 2) {rowForm T a.1}) rest := by
        simpa [pruneTermAux, hmem] using hL
      subst hEq
      intro c hsum
      let tail := pruneTermAux T (W ⊔ Submodule.span (ZMod 2) {rowForm T a.1}) rest
      have hsum' :
          c 0 • rowForm T a.1 +
            ∑ i : Fin tail.length, c i.succ • rowForm T (tail[i]).1 ∈ W := by
        simpa [tail, Fin.sum_univ_succ] using hsum
      have hrest_in :
          (∑ i : Fin tail.length, c i.succ • rowForm T (tail[i]).1) ∈
            W ⊔ Submodule.span (ZMod 2) {rowForm T a.1} := by
        have hsub : (∑ i : Fin tail.length, c i.succ • rowForm T (tail[i]).1) =
            (c 0 • rowForm T a.1 +
              ∑ i : Fin tail.length, c i.succ • rowForm T (tail[i]).1) -
              c 0 • rowForm T a.1 := by
          abel
        rw [hsub]
        refine Submodule.sub_mem _ (Submodule.mem_sup_left hsum')
          (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
      have htail := ih (W ⊔ Submodule.span (ZMod 2) {rowForm T a.1}) (fun i ↦ c i.succ) hrest_in
      have hzero : c 0 • rowForm T a.1 ∈ W := by
        have htail0 :
            (∑ i : Fin tail.length, c i.succ • rowForm T (tail[i]).1) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by rw [htail i, zero_smul]
        rwa [htail0, add_zero] at hsum'
      have hc0 : c 0 = 0 := by
        by_contra hc
        have h1 : c 0 = 1 := by
          generalize hx : c 0 = x at hc ⊢
          fin_cases x
          · exact absurd rfl hc
          · rfl
        rw [h1, one_smul] at hzero
        exact hmem hzero
      intro i
      refine Fin.cases hc0 (fun j ↦ htail j) i

/-- The rows of `T` indexed by `pruneTerm T t` are linearly independent over `ZMod 2`. -/
theorem pruneTerm_linearIndependent {m n' : ℕ} (T : LinearCode m n') (t : Term (Fin n')) :
    LinearIndependent (ZMod 2)
      (fun i : Fin (pruneTerm T t).length ↦ rowForm T ((pruneTerm T t)[i]).1) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  exact pruneTermAux_linearIndependent_aux T ⊥ t c (by rw [Submodule.mem_bot]; exact hc)

/-- On any consistent term `t` (satisfied by at least one `z₀`), `pruneTerm T t` defines the exact
same Boolean function after `T`. -/
theorem eval_pruneTerm_of_consistent {m n' : ℕ} (T : LinearCode m n') {t : Term (Fin n')}
    (hcons : ∃ z₀ : BitString m, t.eval (evalLinearCode T z₀) = true) (z : BitString m) :
    (pruneTerm T t).eval (evalLinearCode T z) = t.eval (evalLinearCode T z) := by
  classical
  obtain ⟨z₀, hz₀⟩ := hcons
  rw [Bool.eq_iff_iff, Term.eval_eq_true_iff, Term.eval_eq_true_iff]
  constructor
  · intro hpr l hl
    have hsp := pruneTermAux_span T ⊥ t l hl
    rw [bot_sup_eq] at hsp
    have hvanish : ∀ f ∈ Submodule.span (ZMod 2) ((fun p : Literal (Fin n') ↦ rowForm T p.1) ''
        {p | p ∈ pruneTerm T t}), f (toZMod2 z - toZMod2 z₀) = 0 := by
      intro f hf
      refine Submodule.span_induction ?_ (by simp) (fun x y _ _ hx hy ↦ by simp [hx, hy])
        (fun a x _ hx ↦ by simp [hx]) hf
      rintro _ ⟨p, hp, rfl⟩
      have hp1 : evalLinearCode T z p.1 = p.2 := hpr p hp
      have hp0 : evalLinearCode T z₀ p.1 = p.2 :=
        (Term.eval_eq_true_iff _ _).mp hz₀ p (pruneTermAux_subset T ⊥ t p hp)
      have heq : T (toZMod2 z) p.1 = T (toZMod2 z₀) p.1 :=
        bitEquiv.injective (hp1.trans hp0.symm)
      simp [rowForm, map_sub, heq]
    have hdiff : rowForm T l.1 (toZMod2 z - toZMod2 z₀) = 0 := hvanish _ hsp
    have hl0 : evalLinearCode T z₀ l.1 = l.2 := (Term.eval_eq_true_iff _ _).mp hz₀ l hl
    have heql : T (toZMod2 z) l.1 = T (toZMod2 z₀) l.1 := sub_eq_zero.mp (by
      simpa [rowForm, map_sub] using hdiff)
    rw [evalLinearCode_apply, heql]
    exact hl0
  · intro ht l hl
    exact ht l (pruneTermAux_subset T ⊥ t l hl)

/-- The evaluation map induced by `r` linearly independent linear functionals over `ZMod 2` is
surjective onto `Fin r → ZMod 2`. -/
theorem surjective_pi_of_linearIndependent {m r : ℕ}
    (f : Fin r → ((Fin m → ZMod 2) →ₗ[ZMod 2] ZMod 2))
    (hf : LinearIndependent (ZMod 2) f) :
    Function.Surjective (LinearMap.pi f) := by
  rw [← LinearMap.dualMap_injective_iff]
  rw [injective_iff_map_eq_zero]
  intro φ hφ
  have hsum : ∑ i : Fin r, φ (Pi.single i 1) • f i = 0 := by
    apply LinearMap.ext
    intro v
    have hφv : (LinearMap.pi f).dualMap φ v = 0 := by rw [hφ]; rfl
    simp only [LinearMap.dualMap_apply] at hφv
    have hv : LinearMap.pi f v = ∑ i : Fin r, (f i v) • Pi.single i (1 : ZMod 2) := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hv, map_sum] at hφv
    simpa [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, mul_comm] using hφv
  have hcoeff := Fintype.linearIndependent_iff.mp hf (fun i ↦ φ (Pi.single i 1)) hsum
  apply LinearMap.ext
  intro w
  have hw : w = ∑ i : Fin r, w i • Pi.single i (1 : ZMod 2) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hw, map_sum]
  simp [hcoeff]

/-- A consistent system of `r` linearly independent linear equations over `ZMod 2` on `m` bits has
exactly `2 ^ (m - r)` solutions (and `r ≤ m`). -/
theorem card_sat_pruneTerm_eq {m n' : ℕ} (T : LinearCode m n') {t : Term (Fin n')}
    (hcons : ∃ z₀ : BitString m, t.eval (evalLinearCode T z₀) = true) :
    (pruneTerm T t).length ≤ m ∧
    (univ.filter fun z : BitString m ↦ (pruneTerm T t).eval (evalLinearCode T z) = true).card =
      2 ^ (m - (pruneTerm T t).length) := by
  classical
  let r := (pruneTerm T t).length
  let f : Fin r → ((Fin m → ZMod 2) →ₗ[ZMod 2] ZMod 2) :=
    fun i ↦ rowForm T ((pruneTerm T t)[i]).1
  let M : (Fin m → ZMod 2) →ₗ[ZMod 2] (Fin r → ZMod 2) := LinearMap.pi f
  have hsurj : Function.Surjective M :=
    surjective_pi_of_linearIndependent f (pruneTerm_linearIndependent T t)
  have hrange : LinearMap.range M = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hrk := LinearMap.finrank_range_add_finrank_ker M
  rw [hrange, finrank_top, Module.finrank_pi, Module.finrank_pi,
    Fintype.card_fin, Fintype.card_fin] at hrk
  have hrle : r ≤ m := by omega
  have hker_dim : Module.finrank (ZMod 2) (LinearMap.ker M) = m - r := by omega
  have hker_card : Fintype.card (LinearMap.ker M) = 2 ^ (m - r) := by
    have hc := Module.card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker M)
    rw [ZMod.card, hker_dim] at hc
    simpa [Nat.card_eq_fintype_card] using hc
  obtain ⟨z₀, hz₀⟩ := hcons
  have hz₀' : (pruneTerm T t).eval (evalLinearCode T z₀) = true := by
    rwa [eval_pruneTerm_of_consistent T ⟨z₀, hz₀⟩ z₀]
  have hbij :
      (univ.filter fun z : BitString m ↦ (pruneTerm T t).eval (evalLinearCode T z) = true).card =
        Fintype.card (LinearMap.ker M) := by
    refine Finset.card_bij
      (fun z hz ↦ (⟨toZMod2 z - toZMod2 z₀, ?_⟩ : LinearMap.ker M))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun z₁ _ z₂ _ h ↦ ?_)
      (fun ⟨v, hv⟩ _ ↦ ?_)
    · rw [LinearMap.mem_ker]
      funext i
      have h1 : evalLinearCode T z ((pruneTerm T t)[i]).1 = ((pruneTerm T t)[i]).2 :=
        (Term.eval_eq_true_iff _ _).mp (Finset.mem_filter.mp hz).2 _ (List.getElem_mem i.2)
      have h0 : evalLinearCode T z₀ ((pruneTerm T t)[i]).1 = ((pruneTerm T t)[i]).2 :=
        (Term.eval_eq_true_iff _ _).mp hz₀' _ (List.getElem_mem i.2)
      have heq : T (toZMod2 z) ((pruneTerm T t)[i]).1 = T (toZMod2 z₀) ((pruneTerm T t)[i]).1 :=
        bitEquiv.injective (h1.trans h0.symm)
      simp only [M, LinearMap.pi_apply, f, rowForm, LinearMap.comp_apply, LinearMap.proj_apply,
        map_sub, heq, sub_self, Pi.zero_apply]
    · have hsub : toZMod2 z₁ - toZMod2 z₀ = toZMod2 z₂ - toZMod2 z₀ := congrArg Subtype.val h
      have heq : toZMod2 z₁ = toZMod2 z₂ := sub_left_inj.mp hsub
      funext k
      exact bitEquiv.symm.injective (congrFun heq k)
    · refine ⟨ofZMod2 (v + toZMod2 z₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [Term.eval_eq_true_iff]
        intro l hl
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
        have hvi : M v ⟨i, hi⟩ = 0 := congrFun (LinearMap.mem_ker.mp hv) ⟨i, hi⟩
        have h0 : evalLinearCode T z₀ ((pruneTerm T t)[i]).1 = ((pruneTerm T t)[i]).2 :=
          (Term.eval_eq_true_iff _ _).mp hz₀' _ (List.getElem_mem hi)
        rw [evalLinearCode_apply, toZMod2_ofZMod2, map_add, Pi.add_apply]
        have hTv : T v ((pruneTerm T t)[i]).1 = 0 := by simpa [M, f, rowForm] using hvi
        rw [hTv, zero_add]
        exact h0
      · apply Subtype.ext
        simp only [toZMod2_ofZMod2, add_sub_cancel_right]
  exact ⟨hrle, hbij.trans hker_card⟩

/-- **Width pruning for `DNF ∘ T` circuits** (Section 1.2.1): given a `DNF ∘ T` circuit `C` of size
`S` and any `δ > 0`, there exists a `DNF ∘ T` circuit `C'` with the *same* linear code `T` such
that:
1. `C'.size ≤ C.size`;
2. every term of `C'.dnf` has length at most `Nat.clog 2 ⌈(C.size : ℝ) / δ⌉₊`;
3. one-sided inclusion: `C'.eval z = true → C.eval z = true` for all `z`;
4. `C'` disagrees with `C` on at most a `δ` fraction of all `2 ^ m` inputs. -/
theorem exists_narrow_dnf_comp_linear {m n' : ℕ} (C : DNFCompLinear m n') {δ : ℝ} (hδ : 0 < δ) :
    ∃ φ' : DNF (Fin n'),
      φ'.length ≤ C.size ∧
      (∀ t ∈ φ', t.length ≤ Nat.clog 2 ⌈(C.size : ℝ) / δ⌉₊) ∧
      (∀ z : BitString m, φ'.eval (evalLinearCode C.linear z) = true → C.eval z = true) ∧
      ((univ.filter fun z : BitString m ↦
          φ'.eval (evalLinearCode C.linear z) ≠ C.eval z).card : ℝ) / (2 ^ m : ℝ) ≤ δ := by
  classical
  let w := Nat.clog 2 ⌈(C.size : ℝ) / δ⌉₊
  let isCons (t : Term (Fin n')) : Bool :=
    decide (∃ z : BitString m, t.eval (evalLinearCode C.linear z) = true)
  let φ' : DNF (Fin n') :=
    (C.dnf.filter fun t ↦ isCons t && decide ((pruneTerm C.linear t).length ≤ w)).map
      (pruneTerm C.linear)
  refine ⟨φ', (List.length_map _).trans_le (List.length_filter_le _ _), ?_, ?_, ?_⟩
  · intro t' ht'
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ht'
    simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at ht
    exact ht.2.2
  · intro z hz
    rw [DNFCompLinear.eval_eq, DNF.eval_eq_true_iff]
    obtain ⟨t', ht', hz'⟩ := (DNF.eval_eq_true_iff _ _).mp hz
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ht'
    simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, isCons] at ht
    refine ⟨t, ht.1, ?_⟩
    rwa [← eval_pruneTerm_of_consistent C.linear ht.2.1 z]
  · -- Any disagreement comes from a consistent dropped term of rank `> w`
    let B : Finset (Term (Fin n')) :=
      (C.dnf.filter fun t ↦ isCons t && decide (w < (pruneTerm C.linear t).length)).toFinset
    have hsub : (univ.filter fun z : BitString m ↦
          φ'.eval (evalLinearCode C.linear z) ≠ C.eval z) ⊆
        B.biUnion fun t ↦ univ.filter fun z ↦
          (pruneTerm C.linear t).eval (evalLinearCode C.linear z) = true := by
      intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      have hC : C.eval z = true := by
        by_contra hCf
        have hCf' : C.eval z = false := Bool.eq_false_iff.mpr hCf
        have hφ'f : φ'.eval (evalLinearCode C.linear z) = false := by
          by_contra h1
          have h1' : φ'.eval (evalLinearCode C.linear z) = true := Bool.not_eq_false _ |>.mp h1
          obtain ⟨t', ht', hz'⟩ := (DNF.eval_eq_true_iff _ _).mp h1'
          obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ht'
          simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, isCons] at ht
          have httrue : t.eval (evalLinearCode C.linear z) = true := by
            rwa [← eval_pruneTerm_of_consistent C.linear ht.2.1 z]
          exact hCf ((DNF.eval_eq_true_iff _ _).mpr ⟨t, ht.1, httrue⟩)
        exact hz (hφ'f.trans hCf'.symm)
      have hφ'f : φ'.eval (evalLinearCode C.linear z) = false := by
        cases h : φ'.eval (evalLinearCode C.linear z)
        · rfl
        · exact absurd (h.trans hC.symm) hz
      obtain ⟨t, ht, htz⟩ := (DNF.eval_eq_true_iff _ _).mp hC
      have hcons : ∃ z₀ : BitString m, t.eval (evalLinearCode C.linear z₀) = true := ⟨z, htz⟩
      have hgt : w < (pruneTerm C.linear t).length := by
        by_contra hle
        push Not at hle
        have hmem : pruneTerm C.linear t ∈ φ' := by
          refine List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨ht, ?_⟩, rfl⟩
          simp [isCons, hcons, hle]
        have hpr : (pruneTerm C.linear t).eval (evalLinearCode C.linear z) = true := by
          rwa [eval_pruneTerm_of_consistent C.linear hcons z]
        have htrue : φ'.eval (evalLinearCode C.linear z) = true :=
          (DNF.eval_eq_true_iff _ _).mpr ⟨pruneTerm C.linear t, hmem, hpr⟩
        rw [hφ'f] at htrue
        exact Bool.false_ne_true htrue
      refine Finset.mem_biUnion.mpr ⟨t, ?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      · simp [B, ht, isCons, hcons, hgt]
      · rwa [eval_pruneTerm_of_consistent C.linear hcons z]
    have hterm (t : Term (Fin n')) (ht : t ∈ B) :
        ((univ.filter fun z : BitString m ↦
          (pruneTerm C.linear t).eval (evalLinearCode C.linear z) = true).card : ℝ) ≤
        δ / (C.size : ℝ) * (2 ^ m : ℝ) := by
      simp only [B, List.mem_toFinset, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq,
        isCons] at ht
      have hspos : (0 : ℝ) < C.size := Nat.cast_pos.2 (List.length_pos_of_mem ht.1)
      obtain ⟨hrle, hcard⟩ := card_sat_pruneTerm_eq C.linear ht.2.1
      rw [hcard]
      have hw : (C.size : ℝ) / δ ≤ (2 ^ w : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_pow_clog one_lt_two _)
      have hr : (2 ^ w : ℝ) ≤ (2 ^ (pruneTerm C.linear t).length : ℝ) := by
        exact_mod_cast Nat.pow_le_pow_right (by norm_num) ht.2.2.le
      calc ((2 ^ (m - (pruneTerm C.linear t).length) : ℕ) : ℝ)
          = (2 ^ (pruneTerm C.linear t).length : ℝ)⁻¹ * (2 ^ m : ℝ) := by
            push_cast
            rw [pow_sub₀ _ two_ne_zero hrle, mul_comm]
        _ ≤ δ / (C.size : ℝ) * (2 ^ m : ℝ) := by
            gcongr
            rw [inv_le_comm₀ (by positivity) (by positivity), inv_div]
            exact hw.trans hr
    have hBcard : (B.card : ℝ) ≤ C.size := by
      exact_mod_cast (List.toFinset_card_le _).trans (List.length_filter_le _ _)
    rw [div_le_iff₀ (by positivity)]
    calc ((univ.filter fun z : BitString m ↦
            φ'.eval (evalLinearCode C.linear z) ≠ C.eval z).card : ℝ)
        ≤ ∑ t ∈ B, ((univ.filter fun z : BitString m ↦
            (pruneTerm C.linear t).eval (evalLinearCode C.linear z) = true).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ ≤ ∑ _t ∈ B, δ / (C.size : ℝ) * (2 ^ m : ℝ) := Finset.sum_le_sum hterm
      _ = (B.card : ℝ) * (δ / (C.size : ℝ) * (2 ^ m : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (C.size : ℝ) * (δ / (C.size : ℝ) * (2 ^ m : ℝ)) := by gcongr
      _ ≤ δ * (2 ^ m : ℝ) := by
          rcases eq_or_ne (C.size : ℝ) 0 with hs | hs
          · rw [hs, zero_mul]; positivity
          · rw [← mul_assoc, mul_div_cancel₀ _ hs]

/-! ### Spectral Norm Bound and `n ≤ S + 1` Lower Bound for `DNF ∘ T` Approximating `IP₂` -/

/-- The indicator of a single `DNF ∘ T` term has Fourier `L¹` (spectral) norm at most `1`. -/
theorem sum_abs_fourierCoeff_term_le_one {m n' : ℕ} (T : LinearCode m n') (t : Term (Fin n')) :
    ∑ S : Finset (Fin m),
      |fourierCoeff (fun z : BitString m ↦
        if t.eval (evalLinearCode T z) = true then (1 : ℝ) else 0) S| ≤ 1 := by
  classical
  let f : BitString m → ℝ := fun z ↦ if t.eval (evalLinearCode T z) = true then 1 else 0
  by_cases hcons : ∃ z₀ : BitString m, t.eval (evalLinearCode T z₀) = true
  · obtain ⟨z₀, hz₀⟩ := hcons
    let K : Finset (BitString m) :=
      univ.filter fun w : BitString m ↦ ∀ l ∈ t, evalLinearCode T w l.1 = false
    have hmem_iff (w : BitString m) :
        t.eval (evalLinearCode T (z₀ + w)) = true ↔ w ∈ K := by
      simp only [K, Finset.mem_filter, Finset.mem_univ, true_and, Term.eval_eq_true_iff,
        evalLinearCode_add, Pi.add_apply]
      constructor
      · intro h l hl
        have h0 : evalLinearCode T z₀ l.1 = l.2 := (Term.eval_eq_true_iff _ _).mp hz₀ l hl
        have h1 : evalLinearCode T z₀ l.1 + evalLinearCode T w l.1 = l.2 := h l hl
        rw [h0] at h1
        cases hw : evalLinearCode T w l.1 <;> cases hl2 : l.2 <;> simp_all
      · intro h l hl
        have h0 : evalLinearCode T z₀ l.1 = l.2 := (Term.eval_eq_true_iff _ _).mp hz₀ l hl
        have hw : evalLinearCode T w l.1 = false := h l hl
        rw [h0, hw]
        exact add_zero l.2
    have hK_add {w₁ w₂ : BitString m} (h1 : w₁ ∈ K) (h2 : w₂ ∈ K) : w₁ + w₂ ∈ K := by
      simp only [K, Finset.mem_filter, Finset.mem_univ, true_and, evalLinearCode_add,
        Pi.add_apply] at h1 h2 ⊢
      intro l hl
      rw [h1 l hl, h2 l hl]
      rfl
    have hnonneg (S : Finset (Fin m)) : 0 ≤ fourierCoeff f S * chi ℝ S z₀ := by
      have hshift : fourierCoeff f S * chi ℝ S z₀ =
          (∑ w ∈ K, chi ℝ S w) / (2 ^ m : ℝ) := by
        rw [fourierCoeff, Fintype.expect_eq_sum_div_card]
        simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
          Nat.cast_ofNat]
        rw [div_mul_eq_mul_div, Finset.sum_mul]
        congr 1
        have hterm (w : BitString m) :
            f (z₀ + w) * chi ℝ S (z₀ + w) * chi ℝ S z₀ =
              if w ∈ K then chi ℝ S w else 0 := by
          have hchi : chi ℝ S (z₀ + w) * chi ℝ S z₀ = chi ℝ S w := by
            rw [chi_add, mul_assoc, mul_comm (chi ℝ S w), ← mul_assoc, chi_mul_self, one_mul]
          rw [mul_assoc, hchi]
          simp only [f, hmem_iff]
          split_ifs <;> simp
        calc ∑ x : BitString m, f x * chi ℝ S x * chi ℝ S z₀
            = ∑ w : BitString m, f (z₀ + w) * chi ℝ S (z₀ + w) * chi ℝ S z₀ :=
              (Fintype.sum_equiv (Equiv.addLeft z₀) _ _ fun _ ↦ rfl).symm
          _ = ∑ w : BitString m, if w ∈ K then chi ℝ S w else 0 :=
              Finset.sum_congr rfl fun w _ ↦ hterm w
          _ = ∑ w ∈ K, chi ℝ S w := by simp [Finset.sum_ite_mem]
      rw [hshift]
      refine div_nonneg ?_ (by positivity)
      by_cases hall : ∀ w ∈ K, chi ℝ S w = 1
      · rw [Finset.sum_congr rfl fun w hw ↦ hall w hw]
        simp
      · push Not at hall
        obtain ⟨w₀, hw₀, hne⟩ := hall
        have hneg : chi ℝ S w₀ = -1 := by
          rw [chi_eq_neg_one_pow_parityOn] at hne ⊢
          cases hp : parityOn S w₀ <;> simp_all
        have hsum_neg : ∑ w ∈ K, chi ℝ S w = -(∑ w ∈ K, chi ℝ S w) := by
          calc ∑ w ∈ K, chi ℝ S w
              = ∑ w ∈ K, chi ℝ S (w₀ + w) := by
                refine (Finset.sum_bij (fun w _ ↦ w₀ + w) (fun w hw ↦ hK_add hw₀ hw)
                  (fun _ _ _ _ h ↦ add_left_cancel h)
                  (fun w hw ↦ ⟨w₀ + w, hK_add hw₀ hw, by
                    rw [← add_assoc, BitString.add_self, zero_add]⟩)
                  (fun _ _ ↦ rfl)).symm
            _ = ∑ w ∈ K, (-1) * chi ℝ S w :=
                Finset.sum_congr rfl fun w _ ↦ by rw [chi_add, hneg]
            _ = -(∑ w ∈ K, chi ℝ S w) := by
                rw [← Finset.mul_sum]
                simp
        linarith
    have habs (S : Finset (Fin m)) : |fourierCoeff f S| = fourierCoeff f S * chi ℝ S z₀ := by
      have h1 : |fourierCoeff f S| = |fourierCoeff f S * chi ℝ S z₀| := by
        rw [abs_mul, abs_chi, mul_one]
      rw [h1, abs_of_nonneg (hnonneg S)]
    have hinv : ∑ S : Finset (Fin m), fourierCoeff f S * chi ℝ S z₀ = f z₀ :=
      sum_fourierCoeff_mul_chi f z₀
    have heq1 : ∑ S : Finset (Fin m), |fourierCoeff f S| = 1 := by
      calc ∑ S : Finset (Fin m), |fourierCoeff f S|
          = ∑ S : Finset (Fin m), fourierCoeff f S * chi ℝ S z₀ :=
            Finset.sum_congr rfl fun S _ ↦ habs S
        _ = f z₀ := hinv
        _ = 1 := by simp [f, hz₀]
    exact le_of_eq heq1
  · have hzero : f = 0 := by
      funext z
      have hfalse : t.eval (evalLinearCode T z) = false :=
        Bool.eq_false_iff.mpr fun h ↦ hcons ⟨z, h⟩
      simp [f, hfalse]
    change ∑ S : Finset (Fin m), |fourierCoeff f S| ≤ 1
    rw [hzero]
    have hcoeff (S : Finset (Fin m)) : fourierCoeff (0 : BitString m → ℝ) S = 0 := by
      simp [fourierCoeff]
    simp [hcoeff]

/-- The indicator of a `DNF ∘ T` circuit with `S` terms has Fourier `L¹` norm at most `2 ^ S - 1`.
-/
theorem sum_abs_fourierCoeff_dnf_le {m n' : ℕ} (T : LinearCode m n') (φ : DNF (Fin n')) :
    ∑ M : Finset (Fin m),
      |fourierCoeff (fun z : BitString m ↦
        if φ.eval (evalLinearCode T z) = true then (1 : ℝ) else 0) M| ≤
      (2 ^ φ.length : ℝ) - 1 := by
  suffices h : ∀ (k : ℕ) (φ : DNF (Fin n')), φ.length = k →
      ∑ M : Finset (Fin m),
        |fourierCoeff (fun z : BitString m ↦
          if DNF.eval (evalLinearCode T z) φ = true then (1 : ℝ) else 0) M| ≤
        (2 ^ k : ℝ) - 1 from h φ.length φ rfl
  intro k
  induction k with
  | zero =>
    intro φ hlen
    have hnil : φ = [] := List.eq_nil_of_length_eq_zero hlen
    subst hnil
    simp [DNF.eval, fourierCoeff]
  | succ k ih =>
    intro φ hlen
    rcases φ with _ | ⟨t, ψ⟩
    · simp at hlen
    · simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      let ψ' : DNF (Fin n') := ψ
      let ψt : DNF (Fin n') := ψ.map fun s ↦ t ++ s
      have hlen_ψt : ψt.length = k := by simp [ψt, hlen]
      have hdecomp :
          (fun z : BitString m ↦
            if DNF.eval (evalLinearCode T z) (t :: ψ) = true then (1 : ℝ) else 0) =
          (fun z ↦ (if t.eval (evalLinearCode T z) = true then (1 : ℝ) else 0) +
            (if DNF.eval (evalLinearCode T z) ψ' = true then (1 : ℝ) else 0) -
            (if DNF.eval (evalLinearCode T z) ψt = true then (1 : ℝ) else 0)) := by
        funext z
        have hψt : DNF.eval (evalLinearCode T z) ψt =
            (t.eval (evalLinearCode T z) && DNF.eval (evalLinearCode T z) ψ') := by
          rw [Bool.eq_iff_iff, Bool.and_eq_true, DNF.eval_eq_true_iff, DNF.eval_eq_true_iff]
          constructor
          · rintro ⟨u, hu, huz⟩
            obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hu
            have hts : t.eval (evalLinearCode T z) = true ∧ s.eval (evalLinearCode T z) = true := by
              simpa [Term.eval, List.all_append] using huz
            exact ⟨hts.1, s, hs, hts.2⟩
          · rintro ⟨htz, s, hs, hsz⟩
            refine ⟨t ++ s, List.mem_map.mpr ⟨s, hs, rfl⟩, ?_⟩
            rw [Term.eval, List.all_append]
            rw [Term.eval] at htz hsz
            simp [htz, hsz]
        have hcons_eval : DNF.eval (evalLinearCode T z) (t :: ψ) =
            (t.eval (evalLinearCode T z) || DNF.eval (evalLinearCode T z) ψ') :=
          DNF.eval_cons _ _ _
        rw [hcons_eval, hψt]
        cases t.eval (evalLinearCode T z) <;> cases DNF.eval (evalLinearCode T z) ψ' <;> norm_num
      rw [hdecomp]
      let f₁ : BitString m → ℝ := fun z ↦ if t.eval (evalLinearCode T z) = true then 1 else 0
      let f₂ : BitString m → ℝ := fun z ↦ if DNF.eval (evalLinearCode T z) ψ' = true then 1 else 0
      let f₃ : BitString m → ℝ := fun z ↦ if DNF.eval (evalLinearCode T z) ψt = true then 1 else 0
      have hlin (M : Finset (Fin m)) :
          fourierCoeff (fun z ↦ f₁ z + f₂ z - f₃ z) M =
            fourierCoeff f₁ M + fourierCoeff f₂ M - fourierCoeff f₃ M := by
        simp only [fourierCoeff, sub_mul, add_mul, Finset.expect_sub_distrib,
          Finset.expect_add_distrib]
      have htri (M : Finset (Fin m)) :
          |fourierCoeff (fun z ↦ f₁ z + f₂ z - f₃ z) M| ≤
            |fourierCoeff f₁ M| + |fourierCoeff f₂ M| + |fourierCoeff f₃ M| := by
        rw [hlin]
        calc |fourierCoeff f₁ M + fourierCoeff f₂ M - fourierCoeff f₃ M|
            ≤ |fourierCoeff f₁ M + fourierCoeff f₂ M| + |fourierCoeff f₃ M| := abs_sub _ _
          _ ≤ |fourierCoeff f₁ M| + |fourierCoeff f₂ M| + |fourierCoeff f₃ M| := by
              gcongr; exact abs_add_le _ _
      calc ∑ M : Finset (Fin m), |fourierCoeff (fun z ↦ f₁ z + f₂ z - f₃ z) M|
          ≤ ∑ M : Finset (Fin m),
              (|fourierCoeff f₁ M| + |fourierCoeff f₂ M| + |fourierCoeff f₃ M|) :=
            Finset.sum_le_sum fun M _ ↦ htri M
        _ = (∑ M, |fourierCoeff f₁ M|) + (∑ M, |fourierCoeff f₂ M|) +
              (∑ M, |fourierCoeff f₃ M|) := by
            simp [Finset.sum_add_distrib]
        _ ≤ 1 + ((2 ^ k : ℝ) - 1) + ((2 ^ k : ℝ) - 1) := by
            gcongr
            · exact sum_abs_fourierCoeff_term_le_one T t
            · exact ih ψ' hlen
            · exact ih ψt hlen_ψt
        _ = (2 ^ (k + 1) : ℝ) - 1 := by rw [pow_succ]; ring

/-- Any `DNF ∘ T` circuit of size `S` computing `IP₂` on at least `5 / 6 + ε` (`ε > 0`) of all
`2n`-bit inputs satisfies `n ≤ S + 1` (and for `n ≥ 1`, `1 ≤ S`). -/
theorem le_size_add_one_of_approximatesIP2 {n n' : ℕ} (C : DNFCompLinear (n + n) n')
    {ε : ℝ} (hε : 0 < ε) (happrox : C.ApproximatesIP2 (5 / 6 + ε)) :
    n ≤ C.size + 1 := by
  classical
  -- Step 1: Lower bound correlation `𝔼[signVal(IP₂) * signVal(C)] ≥ 2/3 + 2ε`
  let A := univ.filter fun z : BitString (n + n) ↦ C.eval z = ip2 (fstBits z) (sndBits z)
  have hcardA : (5 / 6 + ε) * (2 ^ (n + n) : ℝ) ≤ (A.card : ℝ) := happrox
  have hcorr_eq :
      (𝔼 z : BitString (n + n), signVal (fstBits z ⬝ᵥ sndBits z) * signVal (C.eval z)) =
        2 * ((A.card : ℝ) / (2 ^ (n + n) : ℝ)) - 1 := by
    rw [Fintype.expect_eq_sum_div_card]
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have hterm (z : BitString (n + n)) :
        signVal (fstBits z ⬝ᵥ sndBits z) * signVal (C.eval z) =
          if z ∈ A then (1 : ℝ) else -1 := by
      by_cases hz : z ∈ A
      · have heq : C.eval z = fstBits z ⬝ᵥ sndBits z := (Finset.mem_filter.mp hz).2
        rw [ite_eq_left hz, heq, signVal_mul_self]
      · have hne : C.eval z ≠ fstBits z ⬝ᵥ sndBits z := fun h ↦
          hz (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        rw [ite_eq_right hz]
        cases h1 : C.eval z <;> cases h2 : fstBits z ⬝ᵥ sndBits z <;> simp_all [signVal]
    simp only [hterm, Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_one, mul_neg]
    have hAeq : (univ.filter fun z ↦ z ∈ A) = A := by ext z; simp
    rw [hAeq]
    have htot : (A.card : ℝ) + ((univ.filter fun z ↦ z ∉ A).card : ℝ) = (2 ^ (n + n) : ℝ) := by
      have := card_filter_add_card_filter_not (s := (univ : Finset (BitString (n + n)))) (· ∈ A)
      rw [hAeq] at this
      exact_mod_cast (by simpa [Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin] using this)
    have hpos : (0 : ℝ) < 2 ^ (n + n) := by positivity
    push_cast
    field_simp
    linarith
  have hcorr_lb : 2 / 3 <
      𝔼 z : BitString (n + n), signVal (fstBits z ⬝ᵥ sndBits z) * signVal (C.eval z) := by
    rw [hcorr_eq]
    have hpos : (0 : ℝ) < 2 ^ (n + n) := by positivity
    have hdiv : 5 / 6 + ε ≤ (A.card : ℝ) / (2 ^ (n + n) : ℝ) := (le_div_iff₀ hpos).mpr hcardA
    linarith
  -- Step 2: Upper bound spectral norm of `signVal (C.eval z) = 1 - 2 * 1_C(z)` by `2 ^ (S + 1) - 1`
  let indC : BitString (n + n) → ℝ := fun z ↦ if C.eval z = true then 1 else 0
  have hsign : (fun z ↦ signVal (C.eval z)) = fun z ↦ (1 : ℝ) - 2 * indC z := by
    funext z; cases h : C.eval z <;> norm_num [signVal, indC, h]
  have hspec : (∑ M : Finset (Fin (n + n)), |fourierCoeff (fun z ↦ signVal (C.eval z)) M|) ≤
      (2 ^ (C.size + 1) : ℝ) - 1 := by
    rw [hsign]
    have hlin (M : Finset (Fin (n + n))) :
        fourierCoeff (fun z ↦ (1 : ℝ) - 2 * indC z) M =
          fourierCoeff (fun _ ↦ (1 : ℝ)) M - 2 * fourierCoeff indC M := by
      simp only [fourierCoeff, sub_mul, mul_assoc, Finset.expect_sub_distrib, ← Finset.mul_expect]
    have hconst :
        ∑ M : Finset (Fin (n + n)), |fourierCoeff (fun _ : BitString (n + n) ↦ (1 : ℝ)) M| =
          1 := by
      rw [Finset.sum_eq_single ∅]
      · simp [fourierCoeff]
      · intro M _ hM
        have hzero : fourierCoeff (fun _ : BitString (n + n) ↦ (1 : ℝ)) M = 0 := by
          simpa [fourierCoeff, chi_empty, Ne.symm hM] using
            expect_chi_mul_chi (∅ : Finset (Fin (n + n))) M
        simp [hzero]
      · simp
    calc ∑ M, |fourierCoeff (fun z ↦ (1 : ℝ) - 2 * indC z) M|
        ≤ ∑ M, (|fourierCoeff (fun _ ↦ (1 : ℝ)) M| + 2 * |fourierCoeff indC M|) := by
          refine Finset.sum_le_sum fun M _ ↦ ?_
          rw [hlin]
          calc |fourierCoeff (fun _ ↦ (1 : ℝ)) M - 2 * fourierCoeff indC M|
              ≤ |fourierCoeff (fun _ ↦ (1 : ℝ)) M| + |2 * fourierCoeff indC M| := abs_sub _ _
            _ = |fourierCoeff (fun _ ↦ (1 : ℝ)) M| + 2 * |fourierCoeff indC M| := by
                rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ = (∑ M, |fourierCoeff (fun _ ↦ (1 : ℝ)) M|) + 2 * ∑ M, |fourierCoeff indC M| := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ 1 + 2 * ((2 ^ C.size : ℝ) - 1) := by
          rw [hconst]
          gcongr
          exact sum_abs_fourierCoeff_dnf_le C.linear C.dnf
      _ = (2 ^ (C.size + 1) : ℝ) - 1 := by rw [pow_succ]; ring
  have hcorr_ub :=
    (le_abs_self _).trans ((abs_expect_signVal_dotProduct_mul_le (fun z ↦ signVal (C.eval z))).trans
      (div_le_div_of_nonneg_right hspec (by positivity)))
  have hlt : (2 / 3 : ℝ) < ((2 ^ (C.size + 1) : ℝ) - 1) / (2 ^ n : ℝ) := hcorr_lb.trans_le hcorr_ub
  have hpow : (2 : ℝ) ^ (n + 1) < (2 : ℝ) ^ (C.size + 3) := by
    have h1 := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ n)).mp hlt
    have h2 : (2 : ℝ) ^ (n + 1) = 2 * (2 : ℝ) ^ n := by rw [pow_succ, mul_comm]
    have h3 : (2 : ℝ) ^ (C.size + 3) = 4 * (2 : ℝ) ^ (C.size + 1) := by
      rw [show C.size + 3 = (C.size + 1) + 2 by omega, pow_add]; ring
    have hposS : (0 : ℝ) ≤ (2 : ℝ) ^ (C.size + 1) := by positivity
    linarith
  have hnat : 2 ^ (n + 1) < 2 ^ (C.size + 3) := by exact_mod_cast hpow
  have hlt_exp : n + 1 < C.size + 3 := (Nat.pow_lt_pow_iff_right one_lt_two).mp hnat
  omega

end Papers.lipics_itcs_2022_67
