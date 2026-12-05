module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfredo Braunstein, Louise Budzynski,
   Stefano Crotti, Federico Ricci-Tersenghi, "The closest vector problem and the
   zero-temperature p-spin landscape for lossy compression", arXiv:2207.00504 (v1),
   https://arxiv.org/abs/2207.00504, DOI: https://doi.org/10.1103/PhysRevE.106.054101. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.InformationTheory.Coding.TannerGraph.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.InformationTheory.Hamming
public import Papers.arxiv_2207_00504.Deg2MaxSum
public import Papers.arxiv_2207_00504.Model
public import TauCeti.InformationTheory.Coding.Matrix
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Sign
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exactness of Max-Sum Fixed Points on Cycle Codes and Figure Example
This module completes the formalization of Section 3.2 (`subsec:proof_MS`,
`sections/deg2_results.tex:54-164`) and Figure `fig:ct` (`images/computation_tree.tex`,
`images/graph.pdf`) of Braunstein–Budzynski–Crotti–Ricci-Tersenghi (`arXiv:2207.00504v1`) under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
## Main declarations
* `Papers.arxiv_2207_00504.msFixedPoint_decision_eq_optimal`: every non-vanishing Max-Sum fixed
  point on a cycle code (`∀ i, G.vnDegree i ≤ 2`, `∀ a, 2 ≤ G.checkDegree a`) recovers the unique
  global minimizer of `xorsatEnergy s` over `G.toBinaryMatrix.checkedBy`.
* `Papers.arxiv_2207_00504.msFixedPoint_decision_eq_optimal_hammingDist`,
  `Papers.arxiv_2207_00504.msFixedPoint_decision_eq_optimal_distortion`: corollaries for Hamming
  distance and normalized distortion to a binary source vector `y : V → ZMod 2`.
* `Papers.arxiv_2207_00504.exists_msFixedPoint_zero_belief_disagree`: explicit 4-variable,
  2-factor cycle-code counterexample showing that the non-vanishing belief condition
  `∀ i, msBelief G s u i ≠ 0` is strictly necessary for exactness.
* `Papers.arxiv_2207_00504.figCtGraph`,
  `Papers.arxiv_2207_00504.figCtGraph_msFixedPoint_decision_eq_optimal`: the 5-variable,
  3-factor cycle code from Figure `fig:ct` and a concrete non-degenerate witness satisfying all
  hypotheses of `msFixedPoint_decision_eq_optimal`.
## Source correspondence
* `sections/deg2_results.tex:84,98-163`: `msFixedPoint_decision_eq_optimal`,
  `msFixedPoint_decision_eq_optimal_hammingDist`, `msFixedPoint_decision_eq_optimal_distortion`.
* `images/computation_tree.tex`, `images/graph.pdf`: `figCtGraph`,
  `figCtGraph_msFixedPoint_decision_eq_optimal`.
## Formalization Notes
* `sections/deg2_results.tex:98-99` (`Claim`) omits the implicit non-vanishing belief assumption
  `∀ i, msBelief G s u i ≠ 0` (witnessed by `exists_msFixedPoint_zero_belief_disagree`) as well
  as `∀ a, 2 ≤ G.checkDegree a`.
-/
public section
namespace Papers.arxiv_2207_00504
open CodingTheory Finset

/-! ### 1. Augmenting-Path Involutions on Cycle Codes -/
section AugmentingWalks
variable {V F : Type*} [Fintype V] [Fintype F]

private lemma zmod2_cases (z : ZMod 2) : z = 0 ∨ z = 1 := by revert z; decide

private lemma zmod2_ne_iff_eq_add_one {a b : ZMod 2} : a ≠ b ↔ a = b + 1 := by revert a b; decide

private lemma even_card_of_involution {α : Type*} [Fintype α] (σ : α → α)
    (hinv : ∀ x, σ (σ x) = x) (hne : ∀ x, σ x ≠ x) : Even (Fintype.card α) := by
  classical
  let e := Fintype.equivFin α; let p : α → Prop := fun x ↦ (e x).1 < (e (σ x)).1
  have hAB : (Finset.univ.filter p).card = (Finset.univ.filter fun x ↦ ¬ p x).card :=
    Finset.card_bij (fun x _ ↦ σ x)
      (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have := (Finset.mem_filter.mp hx).2; dsimp [p] at *; rw [hinv]; omega⟩)
      (fun x _ y _ hxy ↦ by simpa [hinv] using congrArg σ hxy)
      (fun y hy ↦ by
        have hyn := (Finset.mem_filter.mp hy).2; dsimp [p] at hyn ⊢
        have hyne : (e (σ y)).1 ≠ (e y).1 := fun h ↦ hne y (e.injective (Fin.ext h))
        exact ⟨σ y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hinv]; omega⟩, hinv y⟩)
  have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset α)) (p := p)
  rw [Finset.card_univ] at hsum; exact ⟨(Finset.univ.filter p).card, by omega⟩

private lemma exists_involution_of_even_card {α : Type*} [Fintype α]
    (h : Even (Fintype.card α)) : ∃ σ : α → α, (∀ x, σ (σ x) = x) ∧ (∀ x, σ x ≠ x) := by
  obtain ⟨m, hm⟩ := h; let e := Fintype.equivFinOfCardEq hm
  let sw : Fin (m + m) → Fin (m + m) := fun i ↦
    ⟨if i.1 % 2 = 0 then i.1 + 1 else i.1 - 1, by split_ifs <;> omega⟩
  refine ⟨fun x ↦ e.symm (sw (e x)), fun x ↦ ?_, fun x hxeq ↦ ?_⟩
  · have hsw : sw (sw (e x)) = e x := Fin.ext (by dsimp [sw]; split_ifs <;> omega)
    simp [hsw]
  · have hval := congrArg Fin.val (by simpa using congrArg e hxeq : sw (e x) = e x)
    dsimp [sw] at hval; split_ifs at hval <;> omega

private structure FlipCtx (G : TannerGraph V F) where
  hvn : ∀ i : V, G.vnDegree i ≤ 2
  g : V → ZMod 2
  xStar : V → ZMod 2
  hg : g ∈ G.toBinaryMatrix.checkedBy
  hx : xStar ∈ G.toBinaryMatrix.checkedBy

private abbrev FlipEdge {G : TannerGraph V F} (P : FlipCtx G) :=
  {e : V × F // G.adj e.1 e.2 ∧ P.g e.1 ≠ P.xStar e.1}

section Flip
variable {G : TannerGraph V F}

private noncomputable def flipSigma (P : FlipCtx G) (a : F) :
    {σ : ↥((G.vnNeighbors a).filter fun i ↦ P.g i ≠ P.xStar i) →
        ↥((G.vnNeighbors a).filter fun i ↦ P.g i ≠ P.xStar i) //
      (∀ x, σ (σ x) = x) ∧ (∀ x, σ x ≠ x)} := by
  classical
  have hinv : ∃ σ : ↥((G.vnNeighbors a).filter fun i ↦ P.g i ≠ P.xStar i) →
      ↥((G.vnNeighbors a).filter fun i ↦ P.g i ≠ P.xStar i),
      (∀ x, σ (σ x) = x) ∧ (∀ x, σ x ≠ x) := by
    have hpt : ∀ b c : ZMod 2, (if b ≠ c then (1 : ZMod 2) else 0) = b + c := by decide
    have hsum : ∑ i ∈ G.vnNeighbors a, (if P.g i ≠ P.xStar i then (1 : ZMod 2) else 0) = 0 := by
      simp_rw [hpt, Finset.sum_add_distrib, (G.mem_checkedBy_toBinaryMatrix_iff _).mp P.hg a,
        (G.mem_checkedBy_toBinaryMatrix_iff _).mp P.hx a, add_zero]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
    exact exists_involution_of_even_card (by
      rw [Fintype.card_coe]
      exact Nat.even_iff.mpr (by simpa [ZMod.val_natCast] using congrArg ZMod.val hsum))
  exact ⟨Classical.choose hinv, Classical.choose_spec hinv⟩

private noncomputable def flipTau1 {P : FlipCtx G} (e : FlipEdge P) : FlipEdge P :=
  let y := (flipSigma P e.1.2).1 ⟨e.1.1,
    Finset.mem_filter.mpr ⟨(G.mem_vnNeighbors _ _).mpr e.2.1, e.2.2⟩⟩
  have hy := Finset.mem_filter.mp y.2
  ⟨(y.1, e.1.2), (G.mem_vnNeighbors _ _).mp hy.1, hy.2⟩

private lemma flipTau1_snd {P : FlipCtx G} (e : FlipEdge P) : (flipTau1 e).1.2 = e.1.2 := rfl

private lemma flipTau1_invol {P : FlipCtx G} (e : FlipEdge P) : flipTau1 (flipTau1 e) = e :=
  Subtype.ext (Prod.ext (congrArg Subtype.val ((flipSigma P e.1.2).2.1 _)) rfl)

private lemma flipTau1_fst_ne {P : FlipCtx G} (e : FlipEdge P) : (flipTau1 e).1.1 ≠ e.1.1 :=
  fun heq ↦ (flipSigma P e.1.2).2.2 _ (Subtype.ext heq)

private lemma flipTau1_ne {P : FlipCtx G} (e : FlipEdge P) : flipTau1 e ≠ e := fun h ↦
  flipTau1_fst_ne e (congrArg (fun z ↦ z.1.1) h)

private noncomputable def flipTau2 {P : FlipCtx G} (e : FlipEdge P) : Option (FlipEdge P) := by
  classical
  exact if h : ((G.checkNeighbors e.1.1).erase e.1.2).Nonempty then
    let hb := Finset.mem_erase.mp (Classical.choose_spec h)
    some ⟨(e.1.1, Classical.choose h), (G.mem_checkNeighbors _ _).mp hb.2, e.2.2⟩
  else none

private lemma flipTau2_eq_some_iff {P : FlipCtx G} (e e' : FlipEdge P) :
    flipTau2 e = some e' ↔ e.1.1 = e'.1.1 ∧ e.1.2 ≠ e'.1.2 := by
  classical
  dsimp only [flipTau2]; split_ifs with hne
  · simp only [Option.some.injEq, Subtype.ext_iff, Prod.ext_iff]
    refine ⟨fun ⟨hfst, hsnd⟩ ↦ ⟨hfst, hsnd ▸
        (Finset.mem_erase.mp (Classical.choose_spec hne)).1.symm⟩,
      fun ⟨hfst, hsnd⟩ ↦ ⟨hfst, Finset.card_le_one.mp (by
        have hmem := (G.mem_checkNeighbors e.1.1 e.1.2).mpr e.2.1
        have hd := P.hvn e.1.1; rw [G.vnDegree_def, ← Finset.card_erase_add_one hmem] at hd; omega)
        _ (Classical.choose_spec hne) _ (Finset.mem_erase.mpr
          ⟨hsnd.symm, (G.mem_checkNeighbors _ _).mpr (hfst ▸ e'.2.1)⟩)⟩⟩
  · refine ⟨fun h ↦ by simp at h, fun ⟨hfst, hsnd⟩ ↦ absurd ⟨e'.1.2, Finset.mem_erase.mpr
      ⟨hsnd.symm, (G.mem_checkNeighbors _ _).mpr (hfst ▸ e'.2.1)⟩⟩ hne⟩

private lemma flipTau2_eq_none_iff [DecidableEq F] {P : FlipCtx G} (e : FlipEdge P) :
    flipTau2 e = none ↔ (G.checkNeighbors e.1.1).erase e.1.2 = ∅ := by
  rw [Option.eq_none_iff_forall_ne_some, Finset.eq_empty_iff_forall_notMem]
  refine ⟨fun h b hb ↦ ?_, fun h e' he' ↦ ?_⟩
  · obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hb
    exact h ⟨(e.1.1, b), (G.mem_checkNeighbors _ _).mp hmem, e.2.2⟩
      ((flipTau2_eq_some_iff _ _).mpr ⟨rfl, hne.symm⟩)
  · obtain ⟨hfst, hsnd⟩ := (flipTau2_eq_some_iff _ _).mp he'
    exact h e'.1.2 (Finset.mem_erase.mpr
      ⟨hsnd.symm, (G.mem_checkNeighbors _ _).mpr (hfst ▸ e'.2.1)⟩)

private lemma flipTau2_symm {P : FlipCtx G} (e e' : FlipEdge P) :
    flipTau2 e = some e' ↔ flipTau2 e' = some e := by
  rw [flipTau2_eq_some_iff, flipTau2_eq_some_iff, eq_comm, ne_comm]

private noncomputable def flipNext {P : FlipCtx G} (e : FlipEdge P) : Option (FlipEdge P) :=
  flipTau2 (flipTau1 e)

private noncomputable def flipStep {P : FlipCtx G} : ℕ → FlipEdge P → Option (FlipEdge P)
  | 0, e => some e
  | t + 1, e => (flipStep t e).bind flipNext

private lemma flipStep_add {P : FlipCtx G} (a b : ℕ) (e : FlipEdge P) :
    flipStep (a + b) e = (flipStep a e).bind (flipStep b) := by
  induction b with
  | zero => cases flipStep a e <;> rfl
  | succ b ih => rw [← add_assoc, flipStep, ih, Option.bind_assoc]; rfl

private lemma flipStep_isSome_of_le {P : FlipCtx G} {s t : ℕ} (hst : s ≤ t) {e : FlipEdge P}
    (hsome : (flipStep t e).isSome) : (flipStep s e).isSome := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hst
  rw [flipStep_add] at hsome; cases h : flipStep s e <;> simp_all

private lemma flipNext_symm {P : FlipCtx G} (x y : FlipEdge P) :
    flipNext x = some y ↔ flipNext (flipTau1 y) = some (flipTau1 x) := by
  dsimp only [flipNext]; rw [flipTau1_invol, flipTau2_symm]

private lemma flipStep_symm {P : FlipCtx G} (t : ℕ) (x y : FlipEdge P) :
    flipStep t x = some y ↔ flipStep t (flipTau1 y) = some (flipTau1 x) := by
  induction t generalizing x y with
  | zero =>
    simp only [flipStep, Option.some.injEq]
    exact ⟨fun h ↦ by subst h; rfl,
      fun h ↦ by simpa [flipTau1_invol] using (congrArg flipTau1 h).symm⟩
  | succ t ih =>
    conv_lhs => rw [show t + 1 = 1 + t by omega, flipStep_add]
    rw [flipStep_add (a := t) (b := 1)]
    simp only [flipStep, Option.bind_some, Option.bind_eq_some_iff]
    exact ⟨fun ⟨w, hxw, hwy⟩ ↦ ⟨flipTau1 w, (ih w y).mp hwy, (flipNext_symm x w).mp hxw⟩,
      fun ⟨w', hyw', hw'x⟩ ↦ ⟨flipTau1 w',
        (flipNext_symm x _).mpr (by simpa [flipTau1_invol] using hw'x),
        (ih _ y).mpr (by simpa [flipTau1_invol] using hyw')⟩⟩

private lemma flipStep_inj {P : FlipCtx G} {t : ℕ} {x₁ x₂ y : FlipEdge P}
    (h₁ : flipStep t x₁ = some y) (h₂ : flipStep t x₂ = some y) : x₁ = x₂ := by
  induction t generalizing x₁ x₂ y with
  | zero => exact Option.some.inj (h₁.trans h₂.symm)
  | succ t ih =>
    simp only [flipStep, Option.bind_eq_some_iff] at h₁ h₂
    rcases h₁ with ⟨z₁, hz₁, hy₁⟩; rcases h₂ with ⟨z₂, hz₂, hy₂⟩
    dsimp only [flipNext] at hy₁ hy₂; rw [flipTau2_symm] at hy₁ hy₂
    have hz : z₁ = z₂ := by
      simpa [flipTau1_invol] using congrArg flipTau1 (Option.some.inj (hy₁.symm.trans hy₂))
    exact ih hz₁ (hz ▸ hz₂)

private lemma flipStep_ne_tau1 {P : FlipCtx G} :
    ∀ (t : ℕ) (x y : FlipEdge P), flipStep t x = some y → flipTau1 y ≠ x
  | 0, x, y, h => by simp only [flipStep, Option.some.injEq] at h; subst h; exact flipTau1_ne x
  | 1, x, y, h => fun heq ↦ by
    simp only [flipStep, Option.bind_some, flipNext] at h
    have hsnd := ((flipTau2_eq_some_iff _ _).mp h).2
    have h1 := congrArg (fun z : FlipEdge P ↦ z.1.2) heq
    rw [flipTau1_snd] at hsnd h1; exact hsnd (h1.symm.trans (flipTau1_snd y).symm)
  | t + 2, x, y, h => fun heq ↦ by
    have hadd : flipStep (t + 2) x = ((flipNext x).bind (flipStep t)).bind flipNext := by
      rw [show t + 2 = (1 + t) + 1 by omega, flipStep_add, flipStep_add]; rfl
    rw [hadd] at h; simp only [Option.bind_eq_some_iff] at h
    rcases h with ⟨z, ⟨w, hxw, hwz⟩, hzy⟩; dsimp only [flipNext] at hzy
    have hy : y = flipTau1 x := by simpa [flipTau1_invol] using congrArg flipTau1 heq
    rw [flipTau2_symm, hy] at hzy
    exact flipStep_ne_tau1 t (flipTau1 z) z ((Option.some.inj (hxw.symm.trans hzy)) ▸ hwz) rfl

private lemma flipStep_periodic_isSome {P : FlipCtx G} {e : FlipEdge P} {L : ℕ} (hL : 0 < L)
    (hper : flipStep L e = some e) : ∀ t : ℕ, (flipStep t e).isSome := fun t ↦ by
  have hmul : ∀ q : ℕ, flipStep (q * L) e = some e := fun q ↦ by
    induction q with
    | zero => simp [flipStep]
    | succ q ih => rw [Nat.succ_mul, flipStep_add, ih, Option.bind_some, hper]
  have hrem := flipStep_isSome_of_le (le_of_lt (Nat.mod_lt t hL)) (by rw [hper]; rfl)
  rw [← Nat.div_add_mod t L, Nat.mul_comm L (t / L), flipStep_add, hmul (t / L), Option.bind_some]
  exact hrem

private lemma exists_period_of_forall_isSome {P : FlipCtx G} {e : FlipEdge P}
    (hall : ∀ t : ℕ, (flipStep t e).isSome) : ∃ L : ℕ, 0 < L ∧ flipStep L e = some e := by
  classical
  let f : Fin (Fintype.card (FlipEdge P) + 1) → FlipEdge P :=
    fun t ↦ (flipStep t.1 e).get (hall t.1)
  have hnot : ¬ Function.Injective f := fun hinj ↦ by
    have hle := Fintype.card_le_of_injective f hinj; rw [Fintype.card_fin] at hle; omega
  rw [Function.Injective] at hnot; push Not at hnot; obtain ⟨t₁, t₂, hfeq, hne⟩ := hnot
  have aux : ∀ a b : Fin (Fintype.card (FlipEdge P) + 1), a.1 < b.1 → f a = f b →
      ∃ L, 0 < L ∧ flipStep L e = some e := fun a b hlt hab ↦ by
    have hstep : flipStep a.1 e = flipStep b.1 e := by
      rw [← Option.some_get (hall a.1), ← Option.some_get (hall b.1)]; exact congrArg some hab
    let eL := (flipStep (b.1 - a.1) e).get (hall (b.1 - a.1))
    have hL_eq : flipStep (b.1 - a.1) e = some eL := (Option.some_get (hall (b.1 - a.1))).symm
    have h1 : flipStep a.1 eL = flipStep a.1 e := by
      rw [← Option.bind_some eL (flipStep a.1), ← hL_eq, ← flipStep_add,
        show b.1 - a.1 + a.1 = b.1 by omega, ← hstep]
    exact ⟨b.1 - a.1, by omega, hL_eq.trans (congrArg some (flipStep_inj
      (h1.trans (Option.some_get (hall a.1)).symm) (Option.some_get (hall a.1)).symm))⟩
  rcases lt_trichotomy t₁.1 t₂.1 with hlt | heq | hgt
  · exact aux t₁ t₂ hlt hfeq
  · exact absurd (Fin.ext heq) hne
  · exact aux t₂ t₁ hgt hfeq.symm

private lemma mem_checkedBy_flipEdgeSet [DecidableEq V] {P : FlipCtx G} (E : Finset (FlipEdge P))
    (h1 : ∀ e ∈ E, flipTau1 e ∈ E) (h2 : ∀ e ∈ E, ∀ e', flipTau2 e = some e' → e' ∈ E) :
    (fun v ↦ if v ∈ E.image (fun e ↦ e.1.1) then P.g v else P.xStar v) ∈
      G.toBinaryMatrix.checkedBy := by
  let VS := E.image (fun e : FlipEdge P ↦ e.1.1)
  have hne : ∀ v ∈ VS, P.g v ≠ P.xStar v := fun v hv ↦ by
    obtain ⟨e, _, hev⟩ := Finset.mem_image.mp hv; exact hev ▸ e.2.2
  have hmemE : ∀ e : FlipEdge P, e.1.1 ∈ VS → e ∈ E := fun e hv ↦ by
    obtain ⟨e₁, he₁, hfst⟩ := Finset.mem_image.mp hv
    by_cases hsnd : e₁.1.2 = e.1.2
    · exact (Subtype.ext (Prod.ext hfst hsnd) : e₁ = e) ▸ he₁
    · exact h2 e₁ he₁ e ((flipTau2_eq_some_iff e₁ e).mpr ⟨hfst, hsnd⟩)
  rw [G.mem_checkedBy_toBinaryMatrix_iff]; intro a
  have hpt : ∀ v : V, (if v ∈ VS then P.g v else P.xStar v) =
      P.xStar v + if v ∈ VS then (1 : ZMod 2) else 0 := fun v ↦ by
    by_cases hv : v ∈ VS
    · simp only [hv, ↓reduceIte]; exact zmod2_ne_iff_eq_add_one.mp (hne v hv)
    · simp only [hv, ↓reduceIte, add_zero]
  change ∑ v ∈ G.vnNeighbors a, (if v ∈ VS then P.g v else P.xStar v) = 0
  simp_rw [hpt, Finset.sum_add_distrib, (G.mem_checkedBy_toBinaryMatrix_iff _).mp P.hx a, zero_add]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  classical
  let Sa := (G.vnNeighbors a).filter (· ∈ VS); let Ca := E.filter (fun e ↦ e.1.2 = a)
  have hcard : Sa.card = Ca.card := Finset.card_bij
    (fun v hv ↦ ⟨(v, a), (G.mem_vnNeighbors _ _).mp (Finset.mem_filter.mp hv).1,
      hne v (Finset.mem_filter.mp hv).2⟩)
    (fun v hv ↦ Finset.mem_filter.mpr ⟨hmemE _ (Finset.mem_filter.mp hv).2, rfl⟩)
    (fun _ _ _ _ heq ↦ congrArg (fun z : FlipEdge P ↦ z.1.1) heq)
    (fun e he ↦ let hm := Finset.mem_filter.mp he
      ⟨e.1.1, Finset.mem_filter.mpr ⟨(G.mem_vnNeighbors _ _).mpr (hm.2 ▸ e.2.1),
        Finset.mem_image.mpr ⟨e, hm.1, rfl⟩⟩, Subtype.ext (Prod.ext rfl hm.2.symm)⟩)
  obtain ⟨m, hm⟩ := even_card_of_involution (fun e : ↥Ca ↦ ⟨flipTau1 e.1,
    Finset.mem_filter.mpr ⟨h1 e.1 (Finset.mem_filter.mp e.2).1,
      by rw [flipTau1_snd, (Finset.mem_filter.mp e.2).2]⟩⟩)
    (fun e ↦ Subtype.ext (flipTau1_invol e.1))
    (fun e heq ↦ flipTau1_ne e.1 (congrArg Subtype.val heq))
  rw [Fintype.card_coe] at hm; rw [hcard, hm, Nat.cast_add, ← two_mul,
    show (2 : ZMod 2) = 0 by decide, zero_mul]

end Flip

end AugmentingWalks

/-! ### 2. Check-Node Message Inequality and Cycle-Code Max-Sum Exactness -/
section Exactness
variable {V F : Type*} [Fintype V] [Fintype F]

private lemma real_sign_mul_spinOfBit (x : ℝ) (b : ZMod 2) :
    Real.sign x * spinOfBit b = Real.sign (x * spinOfBit b) := by
  rcases zmod2_cases b with rfl | rfl
  · simp
  · simp [Real.sign_neg]

private lemma abs_prod_real_sign_le_one {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    |∏ i ∈ s, Real.sign (f i)| ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, abs_mul]
    have h1 : |Real.sign (f a)| ≤ 1 := by
      rcases lt_trichotomy (f a) 0 with h | h | h
      · rw [Real.sign_of_neg h]; norm_num
      · rw [h, Real.sign_zero]; norm_num
      · rw [Real.sign_of_pos h]; norm_num
    calc |Real.sign (f a)| * |∏ i ∈ s, Real.sign (f i)|
        ≤ 1 * 1 := mul_le_mul h1 ih (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
/-- Check-node Max-Sum reparameterization inequality: at any check `a` with `2 ≤ checkDegree a`,
if `g = msDecision G s u` has non-vanishing beliefs and satisfies parity check `a`, then for every
pair of distinct neighbors `i ≠ j` of `a`, `u a j * σ_j ≤ h i a * σ_i`. -/
private lemma check_msg_le_var_msg [DecidableEq V] [DecidableEq F]
    {G : TannerGraph V F} (hcheck : ∀ a : F, 2 ≤ G.checkDegree a)
    {s : V → ℝ} {h : V → F → ℝ} {u : F → V → ℝ}
    (hfp : IsMSFixedPoint G s h u) (hbel : ∀ i : V, msBelief G s u i ≠ 0)
    (hg : msDecision G s u ∈ G.toBinaryMatrix.checkedBy)
    {a : F} {i j : V} (hi : i ∈ G.vnNeighbors a) (hj : j ∈ G.vnNeighbors a) (hij : i ≠ j) :
    u a j * spinOfBit (msDecision G s u j) ≤ h i a * spinOfBit (msDecision G s u i) := by
  obtain ⟨hfp1, hfp2⟩ := (isMSFixedPoint_def G s h u).mp hfp
  let g := msDecision G s u; let σ : V → ℝ := fun k ↦ spinOfBit (g k)
  let z : V → ℝ := fun k ↦ h k a * σ k; let w : V → ℝ := fun k ↦ u a k * σ k
  have hne_er : ∀ k ∈ G.vnNeighbors a, ((G.vnNeighbors a).erase k).Nonempty := fun k hk ↦
    Finset.card_pos.mp (by
      have hc := hcheck a; rw [G.checkDegree_def, ← Finset.card_erase_add_one hk] at hc; omega)
  have hpos : ∀ k ∈ G.vnNeighbors a, 0 < z k + w k := fun k hk ↦ by
    have hk_adj : G.adj k a := (G.mem_vnNeighbors a k).mp hk
    have hha : h k a + u a k = msBelief G s u k := by
      rw [hfp1 k a hk_adj, msBelief_apply, add_assoc,
        Finset.sum_erase_add _ (fun b ↦ u b k) ((G.mem_checkNeighbors k a).mpr hk_adj)]
    have hmul : z k + w k = msBelief G s u k * σ k := by dsimp only [z, w]; rw [← add_mul, hha]
    rw [hmul, msBelief_mul_spinOfBit_msDecision (hbel k)]; exact abs_pos.mpr (hbel k)
  have hprod_sig : ∀ k ∈ G.vnNeighbors a, ∏ l ∈ (G.vnNeighbors a).erase k, σ l = σ k :=
    fun k hk ↦ by
    have hall := (spinOfBit_prod_eq_one_iff (G.vnNeighbors a) g).mpr
      ((G.mem_checkedBy_toBinaryMatrix_iff g).mp hg a)
    have hsplit : σ k * ∏ l ∈ (G.vnNeighbors a).erase k, σ l = 1 := by
      rw [Finset.mul_prod_erase _ σ hk, hall]
    calc ∏ l ∈ (G.vnNeighbors a).erase k, σ l
        = (σ k * σ k) * ∏ l ∈ (G.vnNeighbors a).erase k, σ l := by rw [spinOfBit_mul_self, one_mul]
      _ = σ k * (σ k * ∏ l ∈ (G.vnNeighbors a).erase k, σ l) := by ring
      _ = σ k := by rw [hsplit, mul_one]
  have habs_z : (fun l ↦ |h l a|) = fun l ↦ |z l| := funext fun l ↦ by
    dsimp only [z, σ]; rw [abs_mul]
    rcases spinOfBit_eq_one_or_neg_one (g l) with h1 | h1 <;> rw [h1] <;> simp
  have hw_eq : ∀ k (hk : k ∈ G.vnNeighbors a),
      w k = (∏ l ∈ (G.vnNeighbors a).erase k, Real.sign (z l)) *
        ((G.vnNeighbors a).erase k).inf' (hne_er k hk) (fun l ↦ |z l|) := fun k hk ↦ by
    dsimp only [w]
    rw [hfp2 a k ((G.mem_vnNeighbors a k).mp hk) (hne_er k hk), ← hprod_sig k hk, habs_z,
      mul_right_comm, ← Finset.prod_mul_distrib]
    congr 1; exact Finset.prod_congr rfl fun l _ ↦ real_sign_mul_spinOfBit (h l a) (g l)
  have hw_le : ∀ k ∈ G.vnNeighbors a, ∀ l ∈ (G.vnNeighbors a).erase k, w k ≤ |z l| :=
    fun k hk l hl ↦ by
      let m := ((G.vnNeighbors a).erase k).inf' (hne_er k hk) (fun r ↦ |z r|)
      have hm_nn : 0 ≤ m := Finset.le_inf' _ _ fun r _ ↦ abs_nonneg _
      calc w k ≤ |w k| := le_abs_self _
        _ = |∏ r ∈ (G.vnNeighbors a).erase k, Real.sign (z r)| * |m| := by rw [hw_eq k hk, abs_mul]
        _ ≤ 1 * m := by
          rw [abs_of_nonneg hm_nn]
          exact mul_le_mul_of_nonneg_right (abs_prod_real_sign_le_one _ _) hm_nn
        _ = m := one_mul _
        _ ≤ |z l| := Finset.inf'_le (fun r ↦ |z r|) hl
  change w j ≤ z i; by_contra hlt; push Not at hlt
  have hwj_le : w j ≤ |z i| := hw_le j hj i (Finset.mem_erase.mpr ⟨hij, hi⟩)
  have hzi_neg : z i < 0 := by
    by_contra hnn; push Not at hnn; rw [abs_of_nonneg hnn] at hwj_le; linarith
  have hzi_abs : |z i| = -z i := abs_of_neg hzi_neg
  have hgt_all : ∀ l ∈ (G.vnNeighbors a).erase i, |z i| < |z l| := fun l hl ↦
    lt_of_lt_of_le (by linarith [hpos i hi] : |z i| < w i) (hw_le i hi l hl)
  have hpos_all : ∀ l ∈ (G.vnNeighbors a).erase i, 0 < z l := fun l hl ↦ by
    by_contra hle; push Not at hle
    have hlt_abs := hgt_all l hl; have hl_mem := Finset.mem_of_mem_erase hl
    have hwl_le := hw_le l hl_mem i (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hl).1.symm, hi⟩)
    rw [abs_of_nonpos hle] at hlt_abs; linarith [hpos l hl_mem]
  have hi_ej : i ∈ (G.vnNeighbors a).erase j := Finset.mem_erase.mpr ⟨hij, hi⟩
  have hprod_j : ∏ l ∈ (G.vnNeighbors a).erase j, Real.sign (z l) = -1 := by
    rw [← Finset.mul_prod_erase _ _ hi_ej, Real.sign_of_neg hzi_neg,
      Finset.prod_eq_one fun l hl ↦ Real.sign_of_pos (hpos_all l (Finset.mem_erase.mpr
        ⟨(Finset.mem_erase.mp hl).1, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hl)⟩)),
      mul_one]
  have hinf_j : ((G.vnNeighbors a).erase j).inf' (hne_er j hj) (fun l ↦ |z l|) = |z i| :=
    le_antisymm (Finset.inf'_le (fun l ↦ |z l|) hi_ej) (Finset.le_inf' _ _ fun l hl ↦ by
      by_cases hli : l = i
      · rw [hli]
      · exact le_of_lt (hgt_all l (Finset.mem_erase.mpr ⟨hli, Finset.mem_of_mem_erase hl⟩)))
  have hwj_eq : w j = z i := by rw [hw_eq j hj, hprod_j, hinf_j, hzi_abs]; ring
  linarith

private lemma sum_field_spin_neg_of_flip [DecidableEq V] {G : TannerGraph V F}
    {s : V → ℝ} {g xStar : V → ZMod 2}
    (huniq : ∀ x ∈ G.toBinaryMatrix.checkedBy, x ≠ xStar →
      xorsatEnergy s xStar < xorsatEnergy s x)
    {S : Finset V} (hSne : S.Nonempty) (hdiff : ∀ i ∈ S, g i ≠ xStar i)
    (hx' : (fun i ↦ if i ∈ S then g i else xStar i) ∈ G.toBinaryMatrix.checkedBy) :
    ∑ i ∈ S, s i * spinOfBit (g i) < 0 := by
  let x' : V → ZMod 2 := fun i ↦ if i ∈ S then g i else xStar i
  have hne : x' ≠ xStar := fun heq ↦ by
    obtain ⟨i, hi⟩ := hSne; have hval := congrFun heq i
    dsimp only [x'] at hval; simp only [hi, ↓reduceIte] at hval; exact hdiff i hi hval
  have hlt := huniq x' hx' hne
  have hdiff_eq : xorsatEnergy s x' - xorsatEnergy s xStar =
      -2 * ∑ i ∈ S, s i * spinOfBit (g i) := by
    rw [xorsatEnergy_apply, xorsatEnergy_apply,
      show (-∑ i : V, s i * spinOfBit (x' i)) - (-∑ i : V, s i * spinOfBit (xStar i)) =
        ∑ i : V, (s i * spinOfBit (xStar i) - s i * spinOfBit (x' i)) by
        rw [sub_neg_eq_add, add_comm, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]]
    have hpt : ∀ i : V, s i * spinOfBit (xStar i) - s i * spinOfBit (x' i) =
        if i ∈ S then -2 * (s i * spinOfBit (g i)) else 0 := fun i ↦ by
      by_cases hi : i ∈ S
      · simp only [hi, ↓reduceIte, x']
        rw [zmod2_ne_iff_eq_add_one.mp (hdiff i hi).symm, spinOfBit_add, spinOfBit_one]; ring
      · simp only [hi, ↓reduceIte, x', sub_self]
    simp_rw [hpt, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      ← Finset.mul_sum]
  linarith

private lemma flipEdgeSet_sum_neg [DecidableEq V] [DecidableEq F] {G : TannerGraph V F}
    {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ]
    {s : V → ℝ} {g xStar : V → ZMod 2}
    (huniq : ∀ x ∈ G.toBinaryMatrix.checkedBy, x ≠ xStar →
      xorsatEnergy s xStar < xorsatEnergy s x)
    {P : FlipCtx G} (hPg : P.g = g) (hPx : P.xStar = xStar)
    (f : ι → FlipEdge P) (v : κ → V) (hv_inj : Function.Injective v)
    (h2 : ∀ e ∈ (Finset.univ.image f ∪ Finset.univ.image fun t ↦ flipTau1 (f t)),
      ∀ e', flipTau2 e = some e' →
        e' ∈ (Finset.univ.image f ∪ Finset.univ.image fun t ↦ flipTau1 (f t)))
    (hS_eq : (Finset.univ.image f ∪ Finset.univ.image fun t ↦ flipTau1 (f t)).image
      (fun e ↦ e.1.1) = Finset.univ.image v) :
    ∑ t : κ, s (v t) * spinOfBit (g (v t)) < 0 := by
  let E := Finset.univ.image f ∪ Finset.univ.image fun t ↦ flipTau1 (f t)
  have h1 : ∀ e ∈ E, flipTau1 e ∈ E := fun e he ↦ by
    rcases Finset.mem_union.mp he with h | h
    · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp h
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t, Finset.mem_univ t, rfl⟩)
    · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp h; rw [flipTau1_invol]
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨t, Finset.mem_univ t, rfl⟩)
  let S := E.image (fun e ↦ e.1.1)
  have hS_eq' : S = Finset.univ.image v := hS_eq
  have hneg := sum_field_spin_neg_of_flip (g := g) (S := S) huniq
    (by rw [hS_eq']; exact ⟨v (Classical.arbitrary κ), Finset.mem_image.mpr ⟨_, Finset.mem_univ _,
      rfl⟩⟩)
    (fun x hx ↦ by obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hx; rw [← hPg, ← hPx]; exact e.2.2)
    (by simpa [S, hPg, hPx] using mem_checkedBy_flipEdgeSet E h1 h2)
  rwa [hS_eq', Finset.sum_image (fun x _ y _ hxy ↦ hv_inj hxy)] at hneg

private lemma checkNeighbors_erase_eq_singleton [DecidableEq F] {G : TannerGraph V F}
    {v : V} {a b : F} (hvn : G.vnDegree v ≤ 2)
    (ha : G.adj v a) (hb : G.adj v b) (hab : a ≠ b) :
    (G.checkNeighbors v).erase b = {a} := by
  have hmem_a := Finset.mem_erase.mpr ⟨hab, (G.mem_checkNeighbors v a).mpr ha⟩
  have hcard : ((G.checkNeighbors v).erase b).card ≤ 1 := by
    rw [G.vnDegree_def, ← Finset.card_erase_add_one ((G.mem_checkNeighbors v b).mpr hb)] at hvn
    omega
  exact Finset.eq_singleton_iff_unique_mem.mpr ⟨hmem_a, fun c hc ↦
    Finset.card_le_one.mp hcard c hc a hmem_a⟩

private lemma cycle_contradiction [DecidableEq V] [DecidableEq F]
    {G : TannerGraph V F} (hvn : ∀ i : V, G.vnDegree i ≤ 2)
    (hcheck : ∀ a : F, 2 ≤ G.checkDegree a)
    {s : V → ℝ} {h : V → F → ℝ} {u : F → V → ℝ}
    (hfp : IsMSFixedPoint G s h u) (hbel : ∀ i : V, msBelief G s u i ≠ 0)
    {xStar : V → ZMod 2}
    (huniq : ∀ x ∈ G.toBinaryMatrix.checkedBy, x ≠ xStar →
      xorsatEnergy s xStar < xorsatEnergy s x)
    {P : FlipCtx G} (hPg : P.g = msDecision G s u) (hPx : P.xStar = xStar)
    {e₀ : FlipEdge P} (hall : ∀ t : ℕ, (flipStep t e₀).isSome) : False := by
  classical
  obtain ⟨hfp1, _⟩ := (isMSFixedPoint_def G s h u).mp hfp
  have hex := exists_period_of_forall_isSome hall
  let L₀ : ℕ := Nat.find hex
  have hL₀_pos : 0 < L₀ := (Nat.find_spec hex).1
  have hL₀_per : flipStep L₀ e₀ = some e₀ := (Nat.find_spec hex).2
  have hL₀_min : ∀ d, 0 < d → d < L₀ → flipStep d e₀ ≠ some e₀ := fun d hd hlt hper ↦
    Nat.find_min hex hlt ⟨hd, hper⟩
  let cyc : ℕ → FlipEdge P := fun t ↦ (flipStep t e₀).get (hall t)
  have hcyc_step : ∀ t, flipStep t e₀ = some (cyc t) := fun t ↦ (Option.some_get (hall t)).symm
  have hcyc_next : ∀ t, flipNext (cyc t) = some (cyc (t + 1)) := fun t ↦ by
    have h := hcyc_step (t + 1); rw [flipStep, hcyc_step t, Option.bind_some] at h; exact h
  have hcyc_shift : ∀ r d, flipStep d (cyc r) = some (cyc (r + d)) := fun r d ↦ by
    have h := hcyc_step (r + d); rw [flipStep_add, hcyc_step r, Option.bind_some] at h; exact h
  have hcyc_mod : ∀ t, cyc (t % L₀) = cyc t := fun t ↦ by
    have hmul : ∀ q, flipStep (q * L₀) e₀ = some e₀ := fun q ↦ by
      induction q with
      | zero => simp [flipStep]
      | succ q ih => rw [Nat.succ_mul, flipStep_add, ih, Option.bind_some, hL₀_per]
    have h := hcyc_step t
    conv_lhs at h => rw [← Nat.div_add_mod t L₀, Nat.mul_comm L₀ (t / L₀), flipStep_add,
      hmul (t / L₀), Option.bind_some, hcyc_step (t % L₀)]
    exact Option.some.inj h
  let nxt : Fin L₀ ≃ Fin L₀ :=
    { toFun := fun t ↦ ⟨(t.1 + 1) % L₀, Nat.mod_lt _ hL₀_pos⟩
      invFun := fun t ↦ ⟨(t.1 + L₀ - 1) % L₀, Nat.mod_lt _ hL₀_pos⟩
      left_inv := fun t ↦ Fin.ext (by
        dsimp only; by_cases ht : t.1 + 1 < L₀
        · rw [Nat.mod_eq_of_lt ht, show t.1 + 1 + L₀ - 1 = t.1 + L₀ by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt t.2]
        · rw [show t.1 + 1 = L₀ by omega, Nat.mod_self, zero_add,
            Nat.mod_eq_of_lt (by omega : L₀ - 1 < L₀)]; omega)
      right_inv := fun t ↦ Fin.ext (by
        dsimp only; by_cases ht : t.1 = 0
        · rw [ht, zero_add, Nat.mod_eq_of_lt (by omega : L₀ - 1 < L₀),
            show L₀ - 1 + 1 = L₀ by omega, Nat.mod_self]
        · rw [show t.1 + L₀ - 1 = (t.1 - 1) + L₀ by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega : t.1 - 1 < L₀), show t.1 - 1 + 1 = t.1 by omega,
            Nat.mod_eq_of_lt t.2]) }
  have hcyc_nxt : ∀ t : Fin L₀, flipNext (cyc t.1) = some (cyc (nxt t).1) := fun t ↦ by
    rw [hcyc_next t.1]; exact congrArg some (hcyc_mod (t.1 + 1)).symm
  let v : Fin L₀ → V := fun t ↦ (cyc t.1).1.1; let a : Fin L₀ → F := fun t ↦ (cyc t.1).1.2
  have hv_inj : Function.Injective v := by
    have aux : ∀ r t : Fin L₀, r.1 < t.1 → v r ≠ v t := fun r t hlt hfst ↦ by
      by_cases hsnd : (cyc r.1).1.2 = (cyc t.1).1.2
      · have h1 := hcyc_shift (t.1 - r.1) r.1; rw [show t.1 - r.1 + r.1 = t.1 by omega] at h1
        have h2 : flipStep r.1 e₀ = some (cyc t.1) :=
          (hcyc_step r.1).trans (congrArg some (Subtype.ext (Prod.ext hfst hsnd)))
        exact hL₀_min (t.1 - r.1) (by omega) (by omega)
          ((hcyc_step (t.1 - r.1)).trans (congrArg some (flipStep_inj h1 h2)))
      · have ht2a := (flipTau2_eq_some_iff _ _).mpr ⟨hfst.symm, Ne.symm hsnd⟩
        have ht2b : flipTau2 (cyc t.1) = some (flipTau1 (cyc (t.1 - 1))) := by
          have h := hcyc_next (t.1 - 1); rw [show t.1 - 1 + 1 = t.1 by omega] at h
          exact (flipTau2_symm _ _).mp h
        have hsh := hcyc_shift r.1 (t.1 - 1 - r.1)
        rw [show r.1 + (t.1 - 1 - r.1) = t.1 - 1 by omega] at hsh
        exact flipStep_ne_tau1 _ _ _ hsh (Option.some.inj (ht2b.symm.trans ht2a))
    intro r t h; rcases lt_trichotomy r.1 t.1 with hlt | heq | hgt
    · exact absurd h (aux r t hlt)
    · exact Fin.ext heq
    · exact absurd h.symm (aux t r hgt)
  have hne_L0 : Nonempty (Fin L₀) := ⟨⟨0, hL₀_pos⟩⟩
  have hneg := flipEdgeSet_sum_neg huniq hPg hPx (fun t : Fin L₀ ↦ cyc t.1) v hv_inj
    (fun e he e' h2 ↦ by
      rcases Finset.mem_union.mp he with h1 | h1
      · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp h1
        have hprev := (flipTau2_symm _ _).mp (hcyc_nxt (nxt.symm t))
        rw [Equiv.apply_symm_apply] at hprev; rw [Option.some.inj (h2.symm.trans hprev)]
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨nxt.symm t, Finset.mem_univ _, rfl⟩)
      · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp h1
        rw [Option.some.inj (h2.symm.trans (hcyc_nxt t))]
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨nxt t, Finset.mem_univ _, rfl⟩))
    (by
      ext x; simp only [Finset.mem_image, Finset.mem_union, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨e, (⟨t, rfl⟩ | ⟨t, rfl⟩), rfl⟩
        · exact ⟨t, rfl⟩
        · exact ⟨nxt t, ((flipTau2_eq_some_iff _ _).mp (hcyc_nxt t)).1.symm⟩
      · rintro ⟨t, rfl⟩; exact ⟨cyc t.1, Or.inl ⟨t, rfl⟩, rfl⟩)
  let σ : V → ℝ := fun i ↦ spinOfBit (msDecision G s u i)
  have hsum_nonneg : 0 ≤ ∑ t : Fin L₀, s (v t) * σ (v t) := by
    have hpt : ∀ t : Fin L₀, s (v (nxt t)) * σ (v (nxt t)) =
        h (v (nxt t)) (a (nxt t)) * σ (v (nxt t)) - u (a t) (v (nxt t)) * σ (v (nxt t)) :=
      fun t ↦ by
        have hnxt := (flipTau2_eq_some_iff _ _).mp (hcyc_nxt t)
        have hadj1 : G.adj (v (nxt t)) (a t) := by
          change G.adj (cyc (nxt t).1).1.1 (cyc t.1).1.2
          rw [← hnxt.1, ← flipTau1_snd (cyc t.1)]; exact (flipTau1 (cyc t.1)).2.1
        have hadj2 : G.adj (v (nxt t)) (a (nxt t)) := (cyc (nxt t).1).2.1
        have her := checkNeighbors_erase_eq_singleton (hvn (v (nxt t))) hadj1 hadj2
          (by simpa [a, flipTau1_snd] using hnxt.2)
        have hh := hfp1 (v (nxt t)) (a (nxt t)) hadj2; rw [her, Finset.sum_singleton] at hh
        rw [show s (v (nxt t)) = h (v (nxt t)) (a (nxt t)) - u (a t) (v (nxt t)) by linarith,
          sub_mul]
    have hreidx : ∑ t : Fin L₀, s (v t) * σ (v t) =
        ∑ t : Fin L₀, (h (v t) (a t) * σ (v t) - u (a t) (v (nxt t)) * σ (v (nxt t))) := by
      calc ∑ t : Fin L₀, s (v t) * σ (v t)
          = ∑ t : Fin L₀, s (v (nxt t)) * σ (v (nxt t)) :=
            (Equiv.sum_comp nxt fun t ↦ s (v t) * σ (v t)).symm
        _ = (∑ t : Fin L₀, h (v (nxt t)) (a (nxt t)) * σ (v (nxt t))) -
              ∑ t : Fin L₀, u (a t) (v (nxt t)) * σ (v (nxt t)) := by
            rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun t _ ↦ hpt t
        _ = ∑ t : Fin L₀, (h (v t) (a t) * σ (v t) - u (a t) (v (nxt t)) * σ (v (nxt t))) := by
            rw [Equiv.sum_comp nxt fun t ↦ h (v t) (a t) * σ (v t), Finset.sum_sub_distrib]
    rw [hreidx]
    refine Finset.sum_nonneg fun t _ ↦ sub_nonneg.mpr ?_
    have hv_eq := ((flipTau2_eq_some_iff _ _).mp (hcyc_nxt t)).1
    have hadj2 : G.adj (v (nxt t)) (a t) := by
      change G.adj (cyc (nxt t).1).1.1 (cyc t.1).1.2
      rw [← hv_eq, ← flipTau1_snd (cyc t.1)]; exact (flipTau1 (cyc t.1)).2.1
    have hne_v : v t ≠ v (nxt t) := by
      change (cyc t.1).1.1 ≠ (cyc (nxt t).1).1.1
      rw [← hv_eq]; exact (flipTau1_fst_ne (cyc t.1)).symm
    exact check_msg_le_var_msg hcheck hfp hbel (msDecision_mem_checkedBy hcheck hfp hbel)
      ((G.mem_vnNeighbors _ _).mpr (cyc t.1).2.1) ((G.mem_vnNeighbors _ _).mpr hadj2) hne_v
  linarith

private lemma openPath_contradiction [DecidableEq V] [DecidableEq F]
    {G : TannerGraph V F} (hvn : ∀ i : V, G.vnDegree i ≤ 2)
    (hcheck : ∀ a : F, 2 ≤ G.checkDegree a)
    {s : V → ℝ} {h : V → F → ℝ} {u : F → V → ℝ}
    (hfp : IsMSFixedPoint G s h u) (hbel : ∀ i : V, msBelief G s u i ≠ 0)
    {xStar : V → ZMod 2}
    (huniq : ∀ x ∈ G.toBinaryMatrix.checkedBy, x ≠ xStar →
      xorsatEnergy s xStar < xorsatEnergy s x)
    {P : FlipCtx G} (hPg : P.g = msDecision G s u) (hPx : P.xStar = xStar)
    {e₀ : FlipEdge P} (hterm : ∃ t : ℕ, ¬ (flipStep t e₀).isSome) : False := by
  classical
  obtain ⟨hfp1, _⟩ := (isMSFixedPoint_def G s h u).mp hfp
  have hterm_back : ∃ r : ℕ, ¬ (flipStep r (flipTau1 e₀)).isSome := by
    by_contra hall_b; push Not at hall_b
    obtain ⟨L, hLpos, hLper⟩ := exists_period_of_forall_isSome hall_b
    have hLper' : flipStep L e₀ = some e₀ := by
      simpa [flipTau1_invol] using (flipStep_symm L (flipTau1 e₀) (flipTau1 e₀)).mp hLper
    obtain ⟨t, ht⟩ := hterm; exact ht (flipStep_periodic_isSome hLpos hLper' t)
  let rStop : ℕ := Nat.find hterm_back
  have hrStop_none : ¬ (flipStep rStop (flipTau1 e₀)).isSome := Nat.find_spec hterm_back
  have hrStop_pos : 0 < rStop := by
    by_contra h0; rw [show rStop = 0 by omega] at hrStop_none; simp [flipStep] at hrStop_none
  have hrPrev_some : (flipStep (rStop - 1) (flipTau1 e₀)).isSome :=
    Classical.byContradiction fun h ↦ Nat.find_min hterm_back (by omega) h
  let eBack : FlipEdge P := (flipStep (rStop - 1) (flipTau1 e₀)).get hrPrev_some
  let eStart : FlipEdge P := flipTau1 eBack
  have hStart_tau2 : flipTau2 eStart = none := by
    have hstep : flipStep rStop (flipTau1 e₀) = none :=
      Option.eq_none_iff_forall_ne_some.mpr fun z hz ↦ hrStop_none (by rw [hz]; rfl)
    rw [show rStop = (rStop - 1) + 1 by omega, flipStep,
      show flipStep (rStop - 1) (flipTau1 e₀) = some eBack from (Option.some_get hrPrev_some).symm,
      Option.bind_some] at hstep; exact hstep
  have hStart_to_e0 : flipStep (rStop - 1) eStart = some e₀ := by
    simpa [eStart, flipTau1_invol] using
      (flipStep_symm (rStop - 1) (flipTau1 e₀) eBack).mp (Option.some_get hrPrev_some).symm
  have hterm_start : ∃ t : ℕ, ¬ (flipStep t eStart).isSome := by
    obtain ⟨t, ht⟩ := hterm
    exact ⟨(rStop - 1) + t, by rw [flipStep_add, hStart_to_e0, Option.bind_some]; exact ht⟩
  let tStop : ℕ := Nat.find hterm_start
  have htStop_none : ¬ (flipStep tStop eStart).isSome := Nat.find_spec hterm_start
  have htStop_pos : 0 < tStop := by
    by_contra h0; rw [show tStop = 0 by omega] at htStop_none; simp [flipStep] at htStop_none
  let M : ℕ := tStop - 1
  have hM_some : ∀ t : ℕ, t ≤ M → (flipStep t eStart).isSome := fun t ht ↦
    Classical.byContradiction fun h ↦ Nat.find_min hterm_start (by omega) h
  let path : Fin (M + 1) → FlipEdge P := fun t ↦ (flipStep t.1 eStart).get (hM_some t.1 (by omega))
  have hpath_step : ∀ t : Fin (M + 1), flipStep t.1 eStart = some (path t) :=
    fun t ↦ (Option.some_get (hM_some t.1 (by omega))).symm
  have hpath_zero : path 0 = eStart := rfl
  have hpath_next : ∀ t : Fin M, flipNext (path t.castSucc) = some (path t.succ) := fun t ↦ by
    have h := hpath_step t.succ
    rw [Fin.val_succ, flipStep, show flipStep t.1 eStart = some (path t.castSucc) from
      hpath_step t.castSucc, Option.bind_some] at h; exact h
  have hpath_end : flipNext (path (Fin.last M)) = none := by
    have hnone : flipStep tStop eStart = none :=
      Option.eq_none_iff_forall_ne_some.mpr fun z hz ↦ htStop_none (by rw [hz]; rfl)
    rw [show tStop = M + 1 by omega, flipStep,
      show flipStep M eStart = some (path (Fin.last M)) from hpath_step (Fin.last M),
      Option.bind_some] at hnone; exact hnone
  let v : Fin (M + 2) → V := fun t ↦
    if ht : t.1 < M + 1 then (path ⟨t.1, ht⟩).1.1 else (flipTau1 (path (Fin.last M))).1.1
  let a : Fin (M + 1) → F := fun t ↦ (path t).1.2
  have hv_cast : ∀ t : Fin (M + 1), v t.castSucc = (path t).1.1 :=
    fun t ↦ by dsimp only [v]; simp [t.2]
  have hv0 : v 0 = eStart.1.1 := by simpa [Fin.castSucc_zero, hpath_zero] using hv_cast 0
  have hv_succ : ∀ t : Fin (M + 1), v t.succ = (flipTau1 (path t)).1.1 := fun t ↦ by
    by_cases ht : t.1 < M
    · dsimp only [v]; simp only [Fin.val_succ, show t.1 + 1 < M + 1 by omega, ↓reduceDIte]
      exact ((flipTau2_eq_some_iff _ _).mp (hpath_next ⟨t.1, ht⟩)).1.symm
    · have hteq : t = Fin.last M := Fin.ext (by dsimp; omega)
      subst hteq; dsimp only [v]; simp
  have hv_last : v (Fin.last (M + 1)) = (flipTau1 (path (Fin.last M))).1.1 := by
    dsimp only [v]; simp
  have hdeg_mid : ∀ t : Fin (M + 2), 0 < t.1 → t.1 < M + 1 → 2 ≤ G.vnDegree (v t) :=
    fun t h0 hlt ↦ by
      let t' : Fin M := ⟨t.1 - 1, by omega⟩
      have hnxt := (flipTau2_eq_some_iff _ _).mp (hpath_next t')
      have hv_eq : v t = (path t'.succ).1.1 := by
        dsimp only [v]; simp only [hlt, ↓reduceDIte]
        exact congrArg (fun e : FlipEdge P ↦ e.1.1) (congrArg path (Fin.ext (by dsimp [t']; omega)))
      have ha1 : (path t'.castSucc).1.2 ∈ G.checkNeighbors (v t) := by
        rw [hv_eq, ← hnxt.1]; exact (G.mem_checkNeighbors _ _).mpr (flipTau1 (path t'.castSucc)).2.1
      have ha2 : (path t'.succ).1.2 ∈ G.checkNeighbors (v t) := by
        rw [hv_eq]; exact (G.mem_checkNeighbors _ _).mpr (path t'.succ).2.1
      rw [G.vnDegree_def]
      calc 2 = ({(path t'.castSucc).1.2, (path t'.succ).1.2} : Finset F).card :=
            (Finset.card_pair (by simpa [flipTau1_snd] using hnxt.2)).symm
        _ ≤ (G.checkNeighbors (v t)).card := Finset.card_le_card fun c hc ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hc
            rcases hc with rfl | rfl <;> assumption
  have hv0_deg : G.vnDegree (v 0) = 1 := by
    rw [hv0, G.vnDegree_def, ← Finset.card_erase_add_one
      ((G.mem_checkNeighbors _ _).mpr eStart.2.1), (flipTau2_eq_none_iff eStart).mp hStart_tau2,
      Finset.card_empty]
  have hvlast_deg : G.vnDegree (v (Fin.last (M + 1))) = 1 := by
    rw [hv_last, G.vnDegree_def, ← Finset.card_erase_add_one
      ((G.mem_checkNeighbors _ _).mpr (flipTau1 (path (Fin.last M))).2.1),
      (flipTau2_eq_none_iff _).mp hpath_end, Finset.card_empty]
  have hv_inj : Function.Injective v := by
    have aux : ∀ p q : Fin (M + 2), p.1 < q.1 → v p ≠ v q := fun p q hlt hpq ↦ by
      by_cases hp0 : p.1 = 0
      · have hp : p = 0 := Fin.ext hp0; subst hp
        by_cases hql : q.1 < M + 1
        · have h2 := hdeg_mid q (by omega) hql; rw [← hpq, hv0_deg] at h2; omega
        · have hq : q = Fin.last (M + 1) := Fin.ext (by dsimp; omega); subst hq
          have hfst : (flipTau1 (path (Fin.last M))).1.1 = eStart.1.1 := by
            rw [← hv_last, ← hv0]; exact hpq.symm
          have hsnd : (flipTau1 (path (Fin.last M))).1.2 = eStart.1.2 := by
            by_contra hne_a
            exact Finset.notMem_empty _ ((flipTau2_eq_none_iff eStart).mp hStart_tau2 ▸
              Finset.mem_erase.mpr ⟨hne_a, by
                rw [← hfst]
                exact (G.mem_checkNeighbors _ _).mpr (flipTau1 (path (Fin.last M))).2.1⟩)
          exact flipStep_ne_tau1 M eStart (path (Fin.last M)) (hpath_step (Fin.last M))
            (Subtype.ext (Prod.ext hfst hsnd))
      · by_cases hql : q.1 < M + 1
        · let pf : Fin (M + 1) := ⟨p.1, by omega⟩; let qf : Fin (M + 1) := ⟨q.1, hql⟩
          have hfst : (path pf).1.1 = (path qf).1.1 := by rw [← hv_cast pf, ← hv_cast qf]; exact hpq
          by_cases hsnd : (path pf).1.2 = (path qf).1.2
          · have hd_le : q.1 - p.1 ≤ M := by omega
            let eD := (flipStep (q.1 - p.1) eStart).get (hM_some _ hd_le)
            have h1 : flipStep p.1 eD = some (path qf) := by
              rw [← Option.bind_some eD (flipStep p.1),
                ← (Option.some_get (hM_some _ hd_le)).symm, ← flipStep_add,
                show q.1 - p.1 + p.1 = qf.1 by dsimp [qf]; omega]; exact hpath_step qf
            have h2 : flipStep p.1 eStart = some (path qf) :=
              (hpath_step pf).trans (congrArg some (Subtype.ext (Prod.ext hfst hsnd)))
            exact htStop_none (flipStep_periodic_isSome (by omega)
              ((Option.some_get (hM_some _ hd_le)).symm.trans
                (congrArg some (flipStep_inj h1 h2))) tStop)
          · have ht2a := (flipTau2_eq_some_iff _ _).mpr ⟨hfst.symm, Ne.symm hsnd⟩
            let qprev : Fin M := ⟨q.1 - 1, by omega⟩
            have ht2b : flipTau2 (path qf) = some (flipTau1 (path qprev.castSucc)) := by
              have h := (flipTau2_symm _ _).mp (hpath_next qprev)
              rwa [show qprev.succ = qf from Fin.ext (by dsimp [qprev, qf]; omega)] at h
            have hsh := hpath_step qprev.castSucc
            rw [show qprev.castSucc.1 = pf.1 + (qprev.1 - pf.1) by dsimp [qprev, pf]; omega,
              flipStep_add, hpath_step pf, Option.bind_some] at hsh
            exact flipStep_ne_tau1 _ _ _ hsh (Option.some.inj (ht2b.symm.trans ht2a))
        · have hq : q = Fin.last (M + 1) := Fin.ext (by dsimp; omega); subst hq
          have h2 := hdeg_mid p (by omega) (by omega); rw [hpq, hvlast_deg] at h2; omega
    intro p q h; rcases lt_trichotomy p.1 q.1 with hlt | heq | hgt
    · exact absurd h (aux p q hlt)
    · exact Fin.ext heq
    · exact absurd h.symm (aux q p hgt)
  have hneg := flipEdgeSet_sum_neg huniq hPg hPx path v hv_inj
    (fun e he e' h2 ↦ by
      rcases Finset.mem_union.mp he with h1 | h1
      · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp h1
        by_cases ht0 : t.1 = 0
        · have ht : t = 0 := Fin.ext ht0; subst ht; rw [hpath_zero, hStart_tau2] at h2; cases h2
        · let tprev : Fin M := ⟨t.1 - 1, by omega⟩
          have hprev := (flipTau2_symm _ _).mp (hpath_next tprev)
          rw [show tprev.succ = t from Fin.ext (by dsimp [tprev]; omega)] at hprev
          rw [Option.some.inj (h2.symm.trans hprev)]
          exact Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨tprev.castSucc, Finset.mem_univ _, rfl⟩)
      · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp h1
        by_cases htl : t.1 < M
        · rw [Option.some.inj (h2.symm.trans (hpath_next ⟨t.1, htl⟩))]
          exact Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨(⟨t.1, htl⟩ : Fin M).succ, Finset.mem_univ _, rfl⟩)
        · have ht : t = Fin.last M := Fin.ext (by dsimp; omega); subst ht
          have hnone : flipTau2 (flipTau1 (path (Fin.last M))) = none := hpath_end
          rw [hnone] at h2; cases h2)
    (by
      ext x; simp only [Finset.mem_image, Finset.mem_union, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨e, (⟨t, rfl⟩ | ⟨t, rfl⟩), rfl⟩
        · exact ⟨t.castSucc, hv_cast t⟩
        · exact ⟨t.succ, hv_succ t⟩
      · rintro ⟨t, rfl⟩
        by_cases ht : t.1 < M + 1
        · exact ⟨path ⟨t.1, ht⟩, Or.inl ⟨⟨t.1, ht⟩, rfl⟩, (hv_cast ⟨t.1, ht⟩).symm⟩
        · have hteq : t = Fin.last (M + 1) := Fin.ext (by dsimp; omega); subst hteq
          exact ⟨flipTau1 (path (Fin.last M)), Or.inr ⟨Fin.last M, rfl⟩, hv_last.symm⟩)
  let σ : V → ℝ := fun i ↦ spinOfBit (msDecision G s u i)
  have h0_eq : s (v 0) * σ (v 0) = h (v 0) (a 0) * σ (v 0) := by
    have her : (G.checkNeighbors (v 0)).erase (a 0) = ∅ := by
      rw [hv0]; exact (flipTau2_eq_none_iff eStart).mp hStart_tau2
    have hh := hfp1 (v 0) (a 0) (by rw [hv0]; exact eStart.2.1)
    rw [her, Finset.sum_empty, add_zero] at hh; rw [hh]
  have hmid_eq : ∀ t : Fin M, s (v t.succ.castSucc) * σ (v t.succ.castSucc) =
      h (v t.succ.castSucc) (a t.succ) * σ (v t.succ.castSucc) -
      u (a t.castSucc) (v t.succ.castSucc) * σ (v t.succ.castSucc) := fun t ↦ by
    have hnxt := (flipTau2_eq_some_iff _ _).mp (hpath_next t)
    have hv_eq : v t.succ.castSucc = (path t.succ).1.1 := hv_cast t.succ
    have hadj1 : G.adj (v t.succ.castSucc) (a t.castSucc) := by
      rw [hv_eq, ← hnxt.1]; exact (flipTau1 (path t.castSucc)).2.1
    have hadj2 : G.adj (v t.succ.castSucc) (a t.succ) := by rw [hv_eq]; exact (path t.succ).2.1
    have her := checkNeighbors_erase_eq_singleton (hvn (v t.succ.castSucc)) hadj1 hadj2
      (by simpa [a, flipTau1_snd] using hnxt.2)
    have hh := hfp1 (v t.succ.castSucc) (a t.succ) hadj2; rw [her, Finset.sum_singleton] at hh
    rw [show s (v t.succ.castSucc) = h (v t.succ.castSucc) (a t.succ) -
      u (a t.castSucc) (v t.succ.castSucc) by linarith, sub_mul]
  have hlast_eq : s (v (Fin.last (M + 1))) * σ (v (Fin.last (M + 1))) =
      msBelief G s u (v (Fin.last (M + 1))) * σ (v (Fin.last (M + 1))) -
      u (a (Fin.last M)) (v (Fin.last (M + 1))) * σ (v (Fin.last (M + 1))) := by
    have hadj : G.adj (v (Fin.last (M + 1))) (a (Fin.last M)) := by
      rw [hv_last]; exact (flipTau1 (path (Fin.last M))).2.1
    have her : (G.checkNeighbors (v (Fin.last (M + 1)))).erase (a (Fin.last M)) = ∅ := by
      rw [hv_last]; exact (flipTau2_eq_none_iff _).mp hpath_end
    have hbel_eq : msBelief G s u (v (Fin.last (M + 1))) =
        s (v (Fin.last (M + 1))) + u (a (Fin.last M)) (v (Fin.last (M + 1))) := by
      rw [msBelief_apply, ← Finset.sum_erase_add _ _ ((G.mem_checkNeighbors _ _).mpr hadj),
        her, Finset.sum_empty, zero_add]
    rw [show s (v (Fin.last (M + 1))) = msBelief G s u (v (Fin.last (M + 1))) -
      u (a (Fin.last M)) (v (Fin.last (M + 1))) by linarith, sub_mul]
  have htele : ∑ t : Fin (M + 2), s (v t) * σ (v t) =
      (∑ t : Fin (M + 1), (h (v t.castSucc) (a t) * σ (v t.castSucc) -
        u (a t) (v t.succ) * σ (v t.succ))) +
      msBelief G s u (v (Fin.last (M + 1))) * σ (v (Fin.last (M + 1))) := by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ (n := M), Fin.castSucc_zero, h0_eq, hlast_eq]
    simp_rw [hmid_eq, Finset.sum_sub_distrib]
    rw [Fin.sum_univ_succ (n := M) (f := fun t : Fin (M + 1) ↦ h (v t.castSucc) (a t) *
        σ (v t.castSucc)),
      Fin.sum_univ_castSucc (n := M) (f := fun t : Fin (M + 1) ↦ u (a t) (v t.succ) *
        σ (v t.succ)), Fin.castSucc_zero]
    have hsucc_last : (Fin.last M).succ = Fin.last (M + 1) := rfl
    have hmid_u : ∀ t : Fin M, (t.castSucc : Fin (M + 1)).succ = t.succ.castSucc := fun _ ↦ rfl
    simp_rw [hsucc_last, hmid_u]; ring
  have hsum_nn : 0 ≤ ∑ t : Fin (M + 1), (h (v t.castSucc) (a t) * σ (v t.castSucc) -
      u (a t) (v t.succ) * σ (v t.succ)) :=
    Finset.sum_nonneg fun t _ ↦ sub_nonneg.mpr
      (check_msg_le_var_msg hcheck hfp hbel (msDecision_mem_checkedBy hcheck hfp hbel)
        ((G.mem_vnNeighbors _ _).mpr (by rw [hv_cast t]; exact (path t).2.1))
        ((G.mem_vnNeighbors _ _).mpr (by rw [hv_succ t]; exact (flipTau1 (path t)).2.1))
        (by rw [hv_cast t, hv_succ t]; exact (flipTau1_fst_ne (path t)).symm))
  have hbel_pos : 0 < msBelief G s u (v (Fin.last (M + 1))) * σ (v (Fin.last (M + 1))) := by
    dsimp only [σ]; rw [msBelief_mul_spinOfBit_msDecision (hbel _)]; exact abs_pos.mpr (hbel _)
  linarith
/-- Exactness of Max-Sum fixed points on cycle codes (`vnDegree ≤ 2`, `2 ≤ checkDegree`): if `xStar`
is the unique global minimizer of `xorsatEnergy s` over `G.toBinaryMatrix.checkedBy` and `(h, u)` is
a Max-Sum fixed point with non-vanishing beliefs (`∀ i, msBelief G s u i ≠ 0`), then
`msDecision G s u = xStar`. -/
theorem msFixedPoint_decision_eq_optimal [DecidableEq V] [DecidableEq F]
    {G : TannerGraph V F} (hvn : ∀ i : V, G.vnDegree i ≤ 2)
    (hcheck : ∀ a : F, 2 ≤ G.checkDegree a)
    {s : V → ℝ} {h : V → F → ℝ} {u : F → V → ℝ}
    (hfp : IsMSFixedPoint G s h u) (hbel : ∀ i : V, msBelief G s u i ≠ 0)
    {xStar : V → ZMod 2} (hxStar : xStar ∈ G.toBinaryMatrix.checkedBy)
    (huniq : ∀ x ∈ G.toBinaryMatrix.checkedBy, x ≠ xStar →
      xorsatEnergy s xStar < xorsatEnergy s x) :
    msDecision G s u = xStar := by
  by_contra hne
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne
  have hg := msDecision_mem_checkedBy hcheck hfp hbel
  by_cases hdeg0 : (G.checkNeighbors i₀).Nonempty
  · obtain ⟨a₀, ha₀⟩ := hdeg0
    let P : FlipCtx G := ⟨hvn, msDecision G s u, xStar, hg, hxStar⟩
    let e₀ : FlipEdge P := ⟨(i₀, a₀), (G.mem_checkNeighbors i₀ a₀).mp ha₀, hi₀⟩
    by_cases hall : ∀ t : ℕ, (flipStep t e₀).isSome
    · exact cycle_contradiction hvn hcheck hfp hbel huniq rfl rfl hall
    · push Not at hall; exact openPath_contradiction hvn hcheck hfp hbel huniq rfl rfl hall
  · have hemp : G.checkNeighbors i₀ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hdeg0
    have hchk : (fun i ↦ if i ∈ ({i₀} : Finset V) then msDecision G s u i else xStar i) ∈
        G.toBinaryMatrix.checkedBy := by
      rw [G.mem_checkedBy_toBinaryMatrix_iff]; intro a
      have hcongr : ∑ i ∈ G.vnNeighbors a,
          (if i ∈ ({i₀} : Finset V) then msDecision G s u i else xStar i) =
          ∑ i ∈ G.vnNeighbors a, xStar i :=
        Finset.sum_congr rfl fun i hi ↦ by
          have hne_i : i ≠ i₀ := fun heq ↦ by
            subst heq
            exact Finset.notMem_empty a (hemp ▸ (G.mem_checkNeighbors i a).mpr
              ((G.mem_vnNeighbors a i).mp hi))
          simp [hne_i]
      rw [hcongr, (G.mem_checkedBy_toBinaryMatrix_iff xStar).mp hxStar a]
    have hneg := sum_field_spin_neg_of_flip huniq (Finset.singleton_nonempty i₀)
      (fun i hi ↦ (Finset.mem_singleton.mp hi) ▸ hi₀) hchk
    rw [Finset.sum_singleton] at hneg
    have hbel_eq : msBelief G s u i₀ = s i₀ := by
      rw [msBelief_apply, hemp, Finset.sum_empty, add_zero]
    have hpos : 0 < s i₀ * spinOfBit (msDecision G s u i₀) := by
      rw [← hbel_eq, msBelief_mul_spinOfBit_msDecision (hbel i₀)]; exact abs_pos.mpr (hbel i₀)
    linarith
/-- Hamming-distance corollary of `msFixedPoint_decision_eq_optimal`: for a binary source vector
`y : V → ZMod 2` with Ising fields `s i = spinOfBit (y i)`, any non-vanishing Max-Sum fixed point on
a cycle code recovers the unique closest codeword `xStar` in Hamming distance. -/
theorem msFixedPoint_decision_eq_optimal_hammingDist [DecidableEq V] [DecidableEq F]
    {G : TannerGraph V F} (hvn : ∀ i : V, G.vnDegree i ≤ 2)
    (hcheck : ∀ a : F, 2 ≤ G.checkDegree a)
    {y : V → ZMod 2} {h : V → F → ℝ} {u : F → V → ℝ}
    (hfp : IsMSFixedPoint G (fun i ↦ spinOfBit (y i)) h u)
    (hbel : ∀ i : V, msBelief G (fun i ↦ spinOfBit (y i)) u i ≠ 0)
    {xStar : V → ZMod 2} (hxStar : xStar ∈ G.toBinaryMatrix.checkedBy)
    (huniq : ∀ x ∈ G.toBinaryMatrix.checkedBy, x ≠ xStar →
      hammingDist xStar y < hammingDist x y) :
    msDecision G (fun i ↦ spinOfBit (y i)) u = xStar :=
  msFixedPoint_decision_eq_optimal hvn hcheck hfp hbel hxStar fun x hx hne ↦ by
    rw [xorsatEnergy_spinOfBit_eq, xorsatEnergy_spinOfBit_eq]
    have hlt : (hammingDist xStar y : ℝ) < hammingDist x y := Nat.cast_lt.mpr (huniq x hx hne)
    linarith
/-- Normalized-distortion corollary of `msFixedPoint_decision_eq_optimal` for nonempty `V`. -/
theorem msFixedPoint_decision_eq_optimal_distortion [Nonempty V] [DecidableEq V] [DecidableEq F]
    {G : TannerGraph V F} (hvn : ∀ i : V, G.vnDegree i ≤ 2)
    (hcheck : ∀ a : F, 2 ≤ G.checkDegree a)
    {y : V → ZMod 2} {h : V → F → ℝ} {u : F → V → ℝ}
    (hfp : IsMSFixedPoint G (fun i ↦ spinOfBit (y i)) h u)
    (hbel : ∀ i : V, msBelief G (fun i ↦ spinOfBit (y i)) u i ≠ 0)
    {xStar : V → ZMod 2} (hxStar : xStar ∈ G.toBinaryMatrix.checkedBy)
    (huniq : ∀ x ∈ G.toBinaryMatrix.checkedBy, x ≠ xStar →
      distortion xStar y < distortion x y) :
    msDecision G (fun i ↦ spinOfBit (y i)) u = xStar :=
  msFixedPoint_decision_eq_optimal hvn hcheck hfp hbel hxStar fun x hx hne ↦ by
    rw [xorsatEnergy_spinOfBit_eq_card_mul, xorsatEnergy_spinOfBit_eq_card_mul]
    have hcard : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
    exact mul_lt_mul_of_pos_left (by linarith [huniq x hx hne]) hcard

end Exactness

/-! ### 3. Counterexample When Max-Sum Beliefs Vanish -/
section Counterexample

private lemma finset_erase_pair {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b) :
    ({a, b} : Finset α).erase a = {b} ∧ ({a, b} : Finset α).erase b = {a} :=
  ⟨by rw [Finset.erase_insert (Finset.notMem_singleton.mpr hab)],
   by rw [Finset.pair_comm, Finset.erase_insert (Finset.notMem_singleton.mpr hab.symm)]⟩

private lemma finset_erase_triple {α : Type*} [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Finset α).erase a = {b, c} ∧
    ({a, b, c} : Finset α).erase b = {a, c} ∧
    ({a, b, c} : Finset α).erase c = {a, b} := by
  refine ⟨Finset.erase_insert (by simp [hab, hac]), ?_, ?_⟩
  · rw [Finset.insert_comm a b]; exact Finset.erase_insert (by simp [hab.symm, hbc])
  · rw [Finset.pair_comm b c, Finset.insert_comm a c]
    exact Finset.erase_insert (by simp [hac.symm, hbc.symm])

/-- Explicit 4-variable, 2-factor cycle code with a unique optimal codeword `xStar` and a finite
Max-Sum fixed point `(h, u)` whose beliefs vanish at three variables, causing `msDecision G s u` to
disagree with `xStar` and fail to be a valid codeword. This demonstrates that the non-vanishing
belief condition `∀ i, msBelief G s u i ≠ 0` is strictly necessary in
`msFixedPoint_decision_eq_optimal`. -/
theorem exists_msFixedPoint_zero_belief_disagree :
    ∃ (G : TannerGraph (Fin 4) (Fin 2)) (s : Fin 4 → ℝ) (h : Fin 4 → Fin 2 → ℝ)
      (u : Fin 2 → Fin 4 → ℝ) (xStar : Fin 4 → ZMod 2),
      (∀ i, G.vnDegree i ≤ 2) ∧ (∀ a, 2 ≤ G.checkDegree a) ∧
      IsMSFixedPoint G s h u ∧
      xStar ∈ G.toBinaryMatrix.checkedBy ∧
      (∀ x ∈ G.toBinaryMatrix.checkedBy, x ≠ xStar →
        xorsatEnergy s xStar < xorsatEnergy s x) ∧
      (∃ i, msBelief G s u i = 0) ∧
      msDecision G s u ≠ xStar ∧
      msDecision G s u ∉ G.toBinaryMatrix.checkedBy := by
  let G : TannerGraph (Fin 4) (Fin 2) :=
    { adj i a := (a = 0 ∧ (i = 0 ∨ i = 1 ∨ i = 2)) ∨ (a = 1 ∧ (i = 0 ∨ i = 1 ∨ i = 3)) }
  let s : Fin 4 → ℝ := ![1, 1, -1, 1]
  let h : Fin 4 → Fin 2 → ℝ := ![![1, 0], ![1, 0], ![-1, 0], ![0, 1]]
  let u : Fin 2 → Fin 4 → ℝ := ![![-1, -1, 1, 0], ![0, 0, 0, 0]]
  have hvn0 : G.vnNeighbors 0 = {0, 1, 2} := by
    ext i; fin_cases i <;> simp [G, TannerGraph.mem_vnNeighbors]
  have hvn1 : G.vnNeighbors 1 = {0, 1, 3} := by
    ext i; fin_cases i <;> simp [G, TannerGraph.mem_vnNeighbors]
  have hcn0 : G.checkNeighbors 0 = {0, 1} := by
    ext a; fin_cases a <;> simp [G, TannerGraph.mem_checkNeighbors]
  have hcn1 : G.checkNeighbors 1 = {0, 1} := by
    ext a; fin_cases a <;> simp [G, TannerGraph.mem_checkNeighbors]
  have hcn2 : G.checkNeighbors 2 = {0} := by
    ext a; fin_cases a <;> simp [G, TannerGraph.mem_checkNeighbors]
  have hcn3 : G.checkNeighbors 3 = {1} := by
    ext a; fin_cases a <;> simp [G, TannerGraph.mem_checkNeighbors]
  refine ⟨G, s, h, u, 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp [TannerGraph.vnDegree_def, hcn0, hcn1, hcn2, hcn3]
  · intro a; fin_cases a <;> simp [TannerGraph.checkDegree_def, hvn0, hvn1]
  · rw [isMSFixedPoint_def]; refine ⟨?_, ?_⟩
    · have hce := finset_erase_pair (by decide : (0 : Fin 2) ≠ 1)
      intro i a hadj
      fin_cases i <;> fin_cases a <;>
        simp [G, hcn0, hcn1, hcn2, hcn3, hce.1, hce.2, s, h, u] at hadj ⊢
    · have he0 := finset_erase_triple
        (by decide : (0 : Fin 4) ≠ 1) (by decide : (0 : Fin 4) ≠ 2) (by decide : (1 : Fin 4) ≠ 2)
      have he1 := finset_erase_triple
        (by decide : (0 : Fin 4) ≠ 1) (by decide : (0 : Fin 4) ≠ 3) (by decide : (1 : Fin 4) ≠ 3)
      intro a i hadj hne
      fin_cases a <;> fin_cases i <;>
        simp [G, hvn0, hvn1, he0.1, he0.2.1, he0.2.2, he1.1, he1.2.1, he1.2.2,
          h, u, Real.sign_of_pos, Real.sign_of_neg, Real.sign_zero] at hadj ⊢
  · rw [G.mem_checkedBy_toBinaryMatrix_iff]; intro a; fin_cases a <;> simp [hvn0, hvn1]
  · intro x hx hne
    rw [G.mem_checkedBy_toBinaryMatrix_iff] at hx
    have hc0 : x 0 + x 1 + x 2 = 0 := by simpa [hvn0, add_assoc] using hx 0
    have hc1 : x 0 + x 1 + x 3 = 0 := by simpa [hvn1, add_assoc] using hx 1
    rw [xorsatEnergy_apply, xorsatEnergy_apply, Fin.sum_univ_four, Fin.sum_univ_four]
    simp only [Pi.zero_apply, spinOfBit_zero, mul_one, s, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    rcases zmod2_cases (x 0) with hx0 | hx0 <;> rcases zmod2_cases (x 1) with hx1 | hx1 <;>
      rcases zmod2_cases (x 2) with hx2 | hx2 <;> rcases zmod2_cases (x 3) with hx3 | hx3
    all_goals
      first
      | (exfalso; apply hne; ext i; fin_cases i <;> assumption)
      | (simp only [hx0, hx1, hx2, hx3] at hc0 hc1; exfalso; revert hc0 hc1; decide)
      | (simp only [hx0, hx1, hx2, hx3, spinOfBit_zero, spinOfBit_one]; norm_num)
  · refine ⟨0, ?_⟩; simp [hcn0, s, u]
  · intro heq
    have h0 := congrFun heq 0
    have hb0 : msBelief G s u 0 = 0 := by simp [hcn0, s, u]
    rw [msDecision_apply, hb0] at h0; simp at h0
  · rw [G.mem_checkedBy_toBinaryMatrix_iff]; intro hall
    have hc0 := hall 0
    have hb0 : msBelief G s u 0 = 0 := by simp [hcn0, s, u]
    have hb1 : msBelief G s u 1 = 0 := by simp [hcn1, s, u]
    have hb2 : msBelief G s u 2 = 0 := by simp [hcn2, s, u]
    rw [hvn0] at hc0
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      Fin.reduceEq, or_self, not_false_eq_true, msDecision_apply, hb0, hb1, hb2, lt_irrefl,
      ↓reduceIte] at hc0
    revert hc0; decide

end Counterexample

/-! ### 4. Concrete Figure `fig:ct` Graph and Non-Vacuity Witness -/
section FigCt
/-- Concrete 5-variable, 3-factor cycle code from Figure `fig:ct` (`images/graph.pdf`), with
variables `0..4` representing `1..5` and factors `{0, 2}`, `{0, 1, 3}`, `{2, 3, 4}`. -/
def figCtGraph : TannerGraph (Fin 5) (Fin 3) where
  adj i a := (a = 0 ∧ (i = 0 ∨ i = 2)) ∨
    (a = 1 ∧ (i = 0 ∨ i = 1 ∨ i = 3)) ∨
    (a = 2 ∧ (i = 2 ∨ i = 3 ∨ i = 4))
/-- Definitional characterization of adjacency in `figCtGraph`. -/
theorem figCtGraph_def :
    figCtGraph.adj = fun i a ↦ (a = 0 ∧ (i = 0 ∨ i = 2)) ∨
      (a = 1 ∧ (i = 0 ∨ i = 1 ∨ i = 3)) ∨
      (a = 2 ∧ (i = 2 ∨ i = 3 ∨ i = 4)) := by rfl
/-- Pointwise adjacency predicate of `figCtGraph`. -/
@[simp, grind =]
theorem figCtGraph_adj (i : Fin 5) (a : Fin 3) :
    figCtGraph.adj i a ↔ (a = 0 ∧ (i = 0 ∨ i = 2)) ∨
      (a = 1 ∧ (i = 0 ∨ i = 1 ∨ i = 3)) ∨
      (a = 2 ∧ (i = 2 ∨ i = 3 ∨ i = 4)) := by rfl
/-- Concrete non-vacuity witness on `figCtGraph` (Figure `fig:ct`): every hypothesis of
`msFixedPoint_decision_eq_optimal` is simultaneously satisfied with a nonzero optimal codeword
`xStar = ![1, 0, 1, 1, 0]`, mixed-sign external fields, and non-vanishing Max-Sum beliefs. -/
theorem figCtGraph_msFixedPoint_decision_eq_optimal :
    ∃ (s : Fin 5 → ℝ) (h : Fin 5 → Fin 3 → ℝ) (u : Fin 3 → Fin 5 → ℝ)
      (xStar : Fin 5 → ZMod 2),
      (∀ i, figCtGraph.vnDegree i ≤ 2) ∧ (∀ a, 2 ≤ figCtGraph.checkDegree a) ∧
      IsMSFixedPoint figCtGraph s h u ∧
      (∀ i, msBelief figCtGraph s u i ≠ 0) ∧
      xStar ∈ figCtGraph.toBinaryMatrix.checkedBy ∧
      xStar ≠ 0 ∧
      (∀ x ∈ figCtGraph.toBinaryMatrix.checkedBy, x ≠ xStar →
        xorsatEnergy s xStar < xorsatEnergy s x) ∧
      msDecision figCtGraph s u = xStar := by
  let xStar : Fin 5 → ZMod 2 := ![1, 0, 1, 1, 0]
  let s : Fin 5 → ℝ := fun i ↦ spinOfBit (xStar i)
  let h : Fin 5 → Fin 3 → ℝ :=
    ![![-2, -3, 0], ![0, 1, 0], ![-2, 0, -3], ![0, -2, -2], ![0, 0, 1]]
  let u : Fin 3 → Fin 5 → ℝ :=
    ![![-2, 0, -2, 0, 0], ![-1, 2, 0, -1, 0], ![0, 0, -1, -1, 2]]
  have hvn0 : figCtGraph.vnNeighbors 0 = {0, 2} := by
    ext i; fin_cases i <;> simp [TannerGraph.mem_vnNeighbors]
  have hvn1 : figCtGraph.vnNeighbors 1 = {0, 1, 3} := by
    ext i; fin_cases i <;> simp [TannerGraph.mem_vnNeighbors]
  have hvn2 : figCtGraph.vnNeighbors 2 = {2, 3, 4} := by
    ext i; fin_cases i <;> simp [TannerGraph.mem_vnNeighbors]
  have hcn0 : figCtGraph.checkNeighbors 0 = {0, 1} := by
    ext a; fin_cases a <;> simp [TannerGraph.mem_checkNeighbors]
  have hcn1 : figCtGraph.checkNeighbors 1 = {1} := by
    ext a; fin_cases a <;> simp [TannerGraph.mem_checkNeighbors]
  have hcn2 : figCtGraph.checkNeighbors 2 = {0, 2} := by
    ext a; fin_cases a <;> simp [TannerGraph.mem_checkNeighbors]
  have hcn3 : figCtGraph.checkNeighbors 3 = {1, 2} := by
    ext a; fin_cases a <;> simp [TannerGraph.mem_checkNeighbors]
  have hcn4 : figCtGraph.checkNeighbors 4 = {2} := by
    ext a; fin_cases a <;> simp [TannerGraph.mem_checkNeighbors]
  have hvn_deg : ∀ i, figCtGraph.vnDegree i ≤ 2 := fun i ↦ by
    fin_cases i <;> simp [TannerGraph.vnDegree_def, hcn0, hcn1, hcn2, hcn3, hcn4]
  have hchk_deg : ∀ a, 2 ≤ figCtGraph.checkDegree a := fun a ↦ by
    fin_cases a <;> simp [TannerGraph.checkDegree_def, hvn0, hvn1, hvn2]
  have hfp : IsMSFixedPoint figCtGraph s h u := by
    rw [isMSFixedPoint_def]; refine ⟨?_, ?_⟩
    · have hc0 := finset_erase_pair (by decide : (0 : Fin 3) ≠ 1)
      have hc2 := finset_erase_pair (by decide : (0 : Fin 3) ≠ 2)
      have hc3 := finset_erase_pair (by decide : (1 : Fin 3) ≠ 2)
      intro i a hadj
      fin_cases i <;> fin_cases a <;>
        simp [hcn0, hcn1, hcn2, hcn3, hcn4, hc0.1, hc0.2, hc2.1, hc2.2, hc3.1, hc3.2,
          s, xStar, h, u] at hadj ⊢ <;> norm_num
    · have hv0 := finset_erase_pair (by decide : (0 : Fin 5) ≠ 2)
      have hv1 := finset_erase_triple
        (by decide : (0 : Fin 5) ≠ 1) (by decide : (0 : Fin 5) ≠ 3) (by decide : (1 : Fin 5) ≠ 3)
      have hv2 := finset_erase_triple
        (by decide : (2 : Fin 5) ≠ 3) (by decide : (2 : Fin 5) ≠ 4) (by decide : (3 : Fin 5) ≠ 4)
      intro a i hadj hne
      fin_cases a <;> fin_cases i <;>
        simp [hvn0, hvn1, hvn2, hv0.1, hv0.2, hv1.1, hv1.2.1, hv1.2.2,
          hv2.1, hv2.2.1, hv2.2.2, h, u, Real.sign_of_pos, Real.sign_of_neg] at hadj ⊢ <;> norm_num
  have hbel : ∀ i, msBelief figCtGraph s u i ≠ 0 := fun i ↦ by
    fin_cases i <;>
      simp [hcn0, hcn1, hcn2, hcn3, hcn4, s, xStar, u] <;> norm_num
  have hxStar : xStar ∈ figCtGraph.toBinaryMatrix.checkedBy := by
    rw [figCtGraph.mem_checkedBy_toBinaryMatrix_iff]; intro a
    fin_cases a
    · change ∑ v ∈ figCtGraph.vnNeighbors 0, xStar v = 0; rw [hvn0]; decide
    · change ∑ v ∈ figCtGraph.vnNeighbors 1, xStar v = 0; rw [hvn1]; decide
    · change ∑ v ∈ figCtGraph.vnNeighbors 2, xStar v = 0; rw [hvn2]; decide
  have hxStar_ne : xStar ≠ 0 := fun heq ↦ by
    have h0 := congrFun heq 0; simp [xStar] at h0
  have huniq : ∀ x ∈ figCtGraph.toBinaryMatrix.checkedBy, x ≠ xStar →
      xorsatEnergy s xStar < xorsatEnergy s x := fun x _ hne ↦ by
    dsimp only [s]
    rw [xorsatEnergy_spinOfBit_eq, xorsatEnergy_spinOfBit_eq, hammingDist_self, Nat.cast_zero]
    have hpos : (0 : ℝ) < hammingDist x xStar := Nat.cast_pos.mpr (hammingDist_pos.mpr hne)
    linarith
  exact ⟨s, h, u, xStar, hvn_deg, hchk_deg, hfp, hbel, hxStar, hxStar_ne, huniq,
    msFixedPoint_decision_eq_optimal hvn_deg hchk_deg hfp hbel hxStar huniq⟩

end FigCt

end Papers.arxiv_2207_00504
