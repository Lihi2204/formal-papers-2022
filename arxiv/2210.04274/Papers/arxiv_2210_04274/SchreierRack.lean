module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgii Kadantsev, Aleksandra Shutova, "On
   Schreier varieties of racks", arXiv:2210.04274 (arXiv:2210.04274v1),
   https://arxiv.org/abs/2210.04274. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_04274.SchreierQuandle

import Mathlib.Tactic.Group

/-!
# Fibers, Canonical Reduced-Tail Section, and the Schreier Theorem for Free Racks

Complete formalization of the main theorem and normal-form proof of Georgii Kadantsev and Aleksandra
Shutova, *On Schreier varieties of racks* (`arXiv:2210.04274v1`), proved unconditionally under
standard Lean axioms: every subrack of a free rack is a free rack.

## Main declarations
- `fiber_toFreeQuandle_eq`, `fiber_toFreeQuandle_eq_setOf`, `fiberSubrack`,
  `closure_singleton_eq_fiber`, `fiber_subset_subrack`, `comap_map_toFreeQuandle`: structure of
  `toFreeQuandle`-fibers $\{ (x, x^n w) \mid n \in \mathbb{Z} \}$, single-element generation, and
  containment $f^{-1}(x^w) \subseteq R$.
- `HasNoLeadingGen`, `existsUnique_hasNoLeadingGen_in_fiber`, `canonicalSection`,
  `toFreeQuandle_canonicalSection`, `hasNoLeadingGen_canonicalSection`,
  `canonicalSection_injective`, `canonicalSection_mem_subrack`: unique reduced-tail fiber
  representatives and the canonical section $\mathrm{FQ}(X) \to \mathrm{FR}(X)$.
- `subrackBasisGen`, `subrackFreeRackBasis`, `subrack_freeRack_isFreeRack`,
  `Subrack.instIsFreeRack`, `Subrack.isFreeRack`: lifting a quandle basis of $f(R)$ to a free rack
  basis of $R$, proving that every subrack of a free rack is free.
- `IsReducedSignedTail`, `existsUnique_freeQuandle_normalForm`, `existsUnique_freeRack_normalForm`,
  `FreeRackBasis.ofExistsUniqueNormalForm`, `properSubrackBool`,
  `not_isFreeRack_of_quandle_nonempty`, `isFreeRack_quandle_iff_isEmpty`: existence and uniqueness
  of reduced normal forms, normal-form freeness criterion, and intended-domain/sharpness witnesses.

## Source correspondence
`main.tex` (`arXiv:2210.04274v1`):
- *Introduction* (lines 91–93): `subrack_freeRack_isFreeRack`, `Subrack.instIsFreeRack`,
  `Subrack.isFreeRack`.
- *Proof* (lines 125–126): `FreeQuandleBasis.closure_range_eq_top`,
  `existsUnique_freeQuandle_normalForm`.
- *Proof* (lines 128–133): `fiber_toFreeQuandle_eq`, `fiber_toFreeQuandle_eq_setOf`,
  `closure_singleton_eq_fiber`, `fiber_subset_subrack`, `comap_map_toFreeQuandle`.
- *Proof* (lines 135–138): `HasNoLeadingGen`, `existsUnique_hasNoLeadingGen_in_fiber`,
  `canonicalSection`, `subrackBasisGen`, `closure_range_subrackBasisGen`.
- *Proof* (lines 139–163): `subrackFreeRackBasis`, `existsUnique_freeRack_normalForm`,
  `FreeRackBasis.ofExistsUniqueNormalForm`.

## Formalization notes
In *Proof* (`main.tex`, lines 142 and 151–157), the displayed
uniqueness condition for $x_0^k \triangleright^{\varepsilon_1} x_1 \cdots
\triangleright^{\varepsilon_n} x_n$ states $x_0 \neq x_1$ and $k, l \neq 0$ without explicitly
requiring that the signed tail $(x_1, \varepsilon_1), \dots, (x_n, \varepsilon_n)$ contain no
adjacent inverse pairs $(b, \varepsilon), (b, -\varepsilon)$, and excludes $k = 0$ even though
basis elements $r_i \in S_R$ themselves correspond to $k = 0$ under $(x, w)^n = (x, x^n w)$; see
`not_unique_unreduced_signedWord_freeRack_bool`,
`not_exists_nonzero_zpow_reducedNormalForm_of_true`, and `existsUnique_freeRack_normalForm` (see
also `README.md#formalization-notes`).
-/

public section
open scoped Quandles
universe u v
namespace Papers.arxiv_2210_04274

/-! ### 1. Fibers of `toFreeQuandle` and Subrack Preimage Containment -/

section Fibers

/-- The `toFreeQuandle`-fiber through `r : FreeRack X` coincides with the integer self-power orbit
`Set.range (selfApplyZPow r)`. -/
theorem fiber_toFreeQuandle_eq {X : Type u} (r : FreeRack X) :
    toFreeQuandle ⁻¹' {toFreeQuandle r} = Set.range (selfApplyZPow r) := by
  ext s
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_range,
    toFreeQuandle_eq_iff_exists_selfApplyZPow]
  exact ⟨fun ⟨n, hn⟩ ↦ ⟨n, hn.symm⟩, fun ⟨n, hn⟩ ↦ ⟨n, hn.symm⟩⟩

/-- Explicit coordinate description $\{ (r.\mathrm{gen}, r.\mathrm{gen}^n \, r.\mathrm{word}) \mid
n \in \mathbb{Z} \}$ of the `toFreeQuandle`-fiber through `r : FreeRack X`. -/
theorem fiber_toFreeQuandle_eq_setOf {X : Type u} (r : FreeRack X) :
    toFreeQuandle ⁻¹' {toFreeQuandle r} =
      { (⟨r.gen, (FreeGroup.of r.gen) ^ n * r.word⟩ : FreeRack X) | n : ℤ } := by
  rw [fiber_toFreeQuandle_eq]; ext s; simp only [Set.mem_range, Set.mem_ofPred_eq]
  refine exists_congr fun n ↦ ?_; rcases r with ⟨x, w⟩; rw [FreeRack.selfApplyZPow_mk]

/-- The preimage `toFreeQuandle ⁻¹' {q}` of any element `q : FreeQuandle X` forms a subrack of
`FreeRack X`. -/
def fiberSubrack {X : Type u} (q : FreeQuandle X) : Subrack (FreeRack X) where
  carrier := toFreeQuandle ⁻¹' {q}
  act_mem' {x y} hx hy := by
    change toFreeQuandle (x ◃ y) = q; rw [toFreeQuandle.map_act, hx, hy, Quandle.fix]
  invAct_mem' {x y} hx hy := by
    change toFreeQuandle (x ◃⁻¹ y) = q; rw [toFreeQuandle.map_invAct, hx, hy, Quandle.fix_inv]

@[simp, grind =] theorem mem_fiberSubrack {X : Type u} {q : FreeQuandle X} {r : FreeRack X} :
    r ∈ fiberSubrack q ↔ toFreeQuandle r = q := by rfl

/-- Every `toFreeQuandle`-fiber is the subrack generated by any single element `r` in that fiber. -/
theorem closure_singleton_eq_fiber {X : Type u} (r : FreeRack X) :
    (Subrack.closure ({r} : Set (FreeRack X)) : Set (FreeRack X)) =
      toFreeQuandle ⁻¹' {toFreeQuandle r} := by
  refine Set.Subset.antisymm ?_ ?_
  · change Subrack.closure ({r} : Set (FreeRack X)) ≤ fiberSubrack (toFreeQuandle r)
    rw [Subrack.closure_le, Set.singleton_subset_iff, SetLike.mem_coe, mem_fiberSubrack]
  · rw [fiber_toFreeQuandle_eq]; rintro _ ⟨n, rfl⟩
    exact Subrack.selfApplyZPow_mem (Subrack.closure {r}) (Subrack.subset_closure rfl) n

/-- If a subrack `R` of `FreeRack X` contains `r`, then `R` contains the entire fiber
`toFreeQuandle ⁻¹' {toFreeQuandle r}`. -/
theorem fiber_subset_subrack {X : Type u} (R : Subrack (FreeRack X)) {r : FreeRack X}
    (hr : r ∈ R) : toFreeQuandle ⁻¹' {toFreeQuandle r} ⊆ (R : Set (FreeRack X)) := by
  rw [← closure_singleton_eq_fiber]; exact Subrack.closure_le.mpr (Set.singleton_subset_iff.mpr hr)

/-- Every subrack `R` of `FreeRack X` is the full preimage along `toFreeQuandle` of its image
subquandle `R.map toFreeQuandle`. -/
@[simp] theorem comap_map_toFreeQuandle {X : Type u} (R : Subrack (FreeRack X)) :
    (R.map toFreeQuandle).comap toFreeQuandle = R := by
  ext r; simp only [Subrack.mem_comap, Subrack.mem_map]
  exact ⟨fun ⟨r₀, hr₀, heq⟩ ↦ fiber_subset_subrack R hr₀ heq.symm, fun hr ↦ ⟨r, hr, rfl⟩⟩

end Fibers

/-! ### 2. Reduced-Tail Representatives and the Canonical Section -/

section CanonicalSection

/-- Predicate asserting that the reduced word of `w : FreeGroup X` does not begin with `(x, true)`
or `(x, false)`, i.e., `w` does not start with a non-zero integer power of `FreeGroup.of x`. -/
def HasNoLeadingGen {X : Type u} (x : X) (w : FreeGroup X) : Prop :=
  ∀ b : Bool, (@FreeGroup.toWord X (Classical.decEq X) w).head? ≠ some (x, b)

theorem hasNoLeadingGen_def {X : Type u} (x : X) (w : FreeGroup X) :
    HasNoLeadingGen x w =
      (∀ b : Bool, (@FreeGroup.toWord X (Classical.decEq X) w).head? ≠ some (x, b)) := by rfl

private theorem toWord_congr_decEq {X : Type u} (inst₁ inst₂ : DecidableEq X) (w : FreeGroup X) :
    @FreeGroup.toWord X inst₁ w = @FreeGroup.toWord X inst₂ w := by
  have hred : FreeGroup.IsReduced (@FreeGroup.toWord X inst₂ w) :=
    @FreeGroup.isReduced_toWord X inst₂ w
  have hmk : FreeGroup.mk (@FreeGroup.toWord X inst₂ w) = w := @FreeGroup.mk_toWord X inst₂ w
  conv_lhs => rw [← hmk]
  rw [@FreeGroup.toWord_mk X _ inst₁, @FreeGroup.IsReduced.reduce_eq X _ inst₁ hred]

/-- Characterization of `HasNoLeadingGen x w` via `w.toWord` under any `[DecidableEq X]` instance.
-/
@[grind =] theorem hasNoLeadingGen_iff_toWord {X : Type u} [DecidableEq X] (x : X)
    (w : FreeGroup X) : HasNoLeadingGen x w ↔ ∀ b : Bool, w.toWord.head? ≠ some (x, b) := by
  rw [hasNoLeadingGen_def, toWord_congr_decEq (Classical.decEq X) ‹DecidableEq X› w]

@[simp] theorem hasNoLeadingGen_one {X : Type u} (x : X) :
    HasNoLeadingGen x (1 : FreeGroup X) := by
  classical rw [hasNoLeadingGen_iff_toWord]; simp

private theorem isReduced_replicate_append_of_head_ne {X : Type u} {x : X} (dir : Bool)
    {L : List (X × Bool)} (hred : FreeGroup.IsReduced L)
    (hhead : ∀ b : Bool, L.head? ≠ some (x, b)) :
    ∀ k : ℕ, FreeGroup.IsReduced (List.replicate k (x, dir) ++ L)
  | 0 => by simpa using hred
  | 1 => by
    cases L with
    | nil => exact FreeGroup.IsReduced.singleton
    | cons p tl =>
      simp only [List.replicate_one, List.singleton_append, FreeGroup.isReduced_cons_cons]
      refine ⟨fun hxp ↦ False.elim (hhead p.2 ?_), hred⟩
      rw [List.head?_cons, Option.some.injEq]; exact Prod.ext hxp.symm rfl
  | k + 2 => by
    have ih := isReduced_replicate_append_of_head_ne dir hred hhead (k + 1)
    rw [List.replicate_succ, List.cons_append] at ih
    rw [List.replicate_succ, List.replicate_succ, List.cons_append, List.cons_append,
      FreeGroup.isReduced_cons_cons]
    exact ⟨fun _ ↦ rfl, ih⟩

private theorem toWord_zpow_mul_of_hasNoLeadingGen {X : Type u} [DecidableEq X] {x : X}
    {w : FreeGroup X} (hw : HasNoLeadingGen x w) (n : ℤ) :
    ((FreeGroup.of x) ^ n * w).toWord =
      List.replicate n.natAbs (x, decide (0 ≤ n)) ++ w.toWord := by
  have hred : FreeGroup.IsReduced (List.replicate n.natAbs (x, decide (0 ≤ n)) ++ w.toWord) :=
    isReduced_replicate_append_of_head_ne (decide (0 ≤ n)) FreeGroup.isReduced_toWord
      ((hasNoLeadingGen_iff_toWord x w).mp hw) n.natAbs
  rw [FreeGroup.toWord_mul, FreeGroup.toWord_of_zpow, hred.reduce_eq]

private theorem eq_zero_of_hasNoLeadingGen_zpow_mul {X : Type u} {x : X} {w : FreeGroup X}
    {n : ℤ} (hw : HasNoLeadingGen x w) (hnw : HasNoLeadingGen x ((FreeGroup.of x) ^ n * w)) :
    n = 0 := by
  classical
  by_contra hn
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Int.natAbs_ne_zero.mpr hn)
  have hword := toWord_zpow_mul_of_hasNoLeadingGen hw n
  rw [hm, List.replicate_succ, List.cons_append] at hword
  have hbad := (hasNoLeadingGen_iff_toWord x ((FreeGroup.of x) ^ n * w)).mp hnw (decide (0 ≤ n))
  rw [hword] at hbad; exact hbad rfl

private theorem exists_zpow_mul_hasNoLeadingGen_aux {X : Type u} [DecidableEq X] (x : X) :
    ∀ (m : ℕ) (w : FreeGroup X), w.toWord.length ≤ m →
      ∃ (k : ℤ) (w' : FreeGroup X), w' = (FreeGroup.of x) ^ k * w ∧ HasNoLeadingGen x w'
  | 0, w, hlen => by
    have hnil : w.toWord = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    exact ⟨0, w, by simp, (hasNoLeadingGen_iff_toWord x w).mpr (by simp [hnil])⟩
  | m + 1, w, hlen => by
    by_cases hlead : ∀ b : Bool, w.toWord.head? ≠ some (x, b)
    · exact ⟨0, w, by simp, (hasNoLeadingGen_iff_toWord x w).mpr hlead⟩
    · push Not at hlead; obtain ⟨b, hb⟩ := hlead
      let w₁ : FreeGroup X := FreeGroup.mk [(x, !b)] * w
      have hw₁_word : w₁.toWord = w.toWord.tail := by
        have hmul := FreeGroup.toWord_mk_mul_eq x (!b) w
        rw [Bool.not_not] at hmul; simpa only [w₁, hb, ↓reduceIte] using hmul
      have hpos : 0 < w.toWord.length := List.length_pos_of_ne_nil fun hnil ↦ by simp [hnil] at hb
      obtain ⟨k₁, w', hw', hnlg⟩ := exists_zpow_mul_hasNoLeadingGen_aux x m w₁
        (by rw [hw₁_word, List.length_tail]; omega)
      let step : ℤ := if b then -1 else 1
      have hmk_step : FreeGroup.mk [(x, !b)] = (FreeGroup.of x) ^ step := by
        cases b <;> simp [step] <;> rfl
      exact ⟨k₁ + step, w', by rw [hw', zpow_add, mul_assoc, ← hmk_step], hnlg⟩

/-- Every `toFreeQuandle`-fiber above `q : FreeQuandle X` contains a unique element
`r : FreeRack X` whose conjugating word `r.word` has no leading `r.gen` or `r.gen⁻¹`. -/
theorem existsUnique_hasNoLeadingGen_in_fiber {X : Type u} (q : FreeQuandle X) :
    ∃! r : FreeRack X, toFreeQuandle r = q ∧ HasNoLeadingGen r.gen r.word := by
  classical
  obtain ⟨⟨x, w⟩, rfl⟩ := toFreeQuandle_surjective q
  obtain ⟨k, w', hw', hnlg⟩ := exists_zpow_mul_hasNoLeadingGen_aux x w.toWord.length w le_rfl
  refine ⟨⟨x, w'⟩, ⟨(toFreeQuandle_eq_iff ⟨x, w'⟩ ⟨x, w⟩).mpr ⟨rfl, k, hw'⟩, hnlg⟩, ?_⟩
  rintro ⟨x₁, w₁⟩ ⟨hfib, hnlg₁⟩
  obtain ⟨hgen, n, hword⟩ := (toFreeQuandle_eq_iff ⟨x₁, w₁⟩ ⟨x, w'⟩).mp
    (hfib.trans ((toFreeQuandle_eq_iff ⟨x, w'⟩ ⟨x, w⟩).mpr ⟨rfl, k, hw'⟩).symm)
  dsimp only at hgen hword hnlg₁; subst hgen
  have hn0 : n = 0 := eq_zero_of_hasNoLeadingGen_zpow_mul hnlg (hword ▸ hnlg₁)
  subst hn0; exact FreeRack.ext rfl (by simpa using hword)

/-- Canonical reduced-tail section `FreeQuandle X → FreeRack X` choosing the unique fiber
representative `(x, w')` of `q` whose word `w'` does not start with `x` or `x⁻¹`. -/
noncomputable def canonicalSection {X : Type u} (q : FreeQuandle X) : FreeRack X :=
  (existsUnique_hasNoLeadingGen_in_fiber q).choose

@[simp, grind =] theorem toFreeQuandle_canonicalSection {X : Type u} (q : FreeQuandle X) :
    toFreeQuandle (canonicalSection q) = q :=
  (existsUnique_hasNoLeadingGen_in_fiber q).choose_spec.1.1

/-- The conjugating word of `canonicalSection q` has no leading power of `(canonicalSection q).gen`.
-/
theorem hasNoLeadingGen_canonicalSection {X : Type u} (q : FreeQuandle X) :
    HasNoLeadingGen (canonicalSection q).gen (canonicalSection q).word :=
  (existsUnique_hasNoLeadingGen_in_fiber q).choose_spec.1.2

/-- Uniqueness characterization of `canonicalSection q`. -/
theorem eq_canonicalSection_of_hasNoLeadingGen {X : Type u} {r : FreeRack X} {q : FreeQuandle X}
    (hq : toFreeQuandle r = q) (h : HasNoLeadingGen r.gen r.word) : r = canonicalSection q :=
  (existsUnique_hasNoLeadingGen_in_fiber q).choose_spec.2 r ⟨hq, h⟩

@[simp, grind =] theorem canonicalSection_of {X : Type u} (x : X) :
    canonicalSection (FreeQuandle.of x) = FreeRack.of x :=
  (eq_canonicalSection_of_hasNoLeadingGen (toFreeQuandle_of x)
    (by rw [FreeRack.gen_of, FreeRack.word_of]; exact hasNoLeadingGen_one x)).symm

/-- `canonicalSection` is injective because `toFreeQuandle` is a left inverse. -/
theorem canonicalSection_injective {X : Type u} : Function.Injective (canonicalSection (X := X)) :=
  Function.LeftInverse.injective toFreeQuandle_canonicalSection

/-- For every subrack `R` of `FreeRack X` and every `q ∈ R.map toFreeQuandle`, the canonical
reduced-tail representative `canonicalSection q` belongs to `R`. -/
theorem canonicalSection_mem_subrack {X : Type u} {R : Subrack (FreeRack X)} {q : FreeQuandle X}
    (hq : q ∈ R.map toFreeQuandle) : canonicalSection q ∈ R := by
  rcases hq with ⟨r, hr, rfl⟩
  exact fiber_subset_subrack R hr (toFreeQuandle_canonicalSection (toFreeQuandle r))

end CanonicalSection

/-! ### 3. Subrack Basis and the Schreier Theorem for Racks -/

section SchreierRack

/-- Surjective rack homomorphism `R →◃ R.map toFreeQuandle` obtained by restricting `toFreeQuandle`
to a subrack `R : Subrack (FreeRack X)`. -/
def toMapToFreeQuandle {X : Type u} (R : Subrack (FreeRack X)) : R →◃ R.map toFreeQuandle where
  toFun r := ⟨toFreeQuandle r.1, r.1, r.2, rfl⟩
  map_act' := Subtype.ext toFreeQuandle.map_act

@[simp, grind =] theorem coe_toMapToFreeQuandle_apply {X : Type u} (R : Subrack (FreeRack X))
    (r : R) : ((toMapToFreeQuandle R r : R.map toFreeQuandle) : FreeQuandle X) =
      toFreeQuandle r.1 := by rfl

/-- Lifts a free quandle basis `bQ` of `R.map toFreeQuandle` along `canonicalSection` to a family
of elements `ι → R` inside the subrack `R`. -/
noncomputable def subrackBasisGen {X : Type u} {ι : Type v} (R : Subrack (FreeRack X))
    (bQ : FreeQuandleBasis ι (R.map toFreeQuandle)) (i : ι) : R :=
  ⟨canonicalSection (bQ i).1, canonicalSection_mem_subrack (bQ i).2⟩

@[simp, grind =] theorem coe_subrackBasisGen {X : Type u} {ι : Type v} (R : Subrack (FreeRack X))
    (bQ : FreeQuandleBasis ι (R.map toFreeQuandle)) (i : ι) :
    (subrackBasisGen R bQ i : FreeRack X) = canonicalSection (bQ i).1 := by rfl

@[simp, grind =] theorem toMapToFreeQuandle_subrackBasisGen {X : Type u} {ι : Type v}
    (R : Subrack (FreeRack X)) (bQ : FreeQuandleBasis ι (R.map toFreeQuandle)) (i : ι) :
    toMapToFreeQuandle R (subrackBasisGen R bQ i) = bQ i :=
  Subtype.ext (toFreeQuandle_canonicalSection (bQ i).1)

/-- The canonical lift `FreeRack.lift (subrackBasisGen R bQ) : FreeRack ι →◃ R` intertwines the
projection `toFreeQuandle : FreeRack ι →◃ FreeQuandle ι` with `bQ.repr.symm` and
`toMapToFreeQuandle R`. -/
theorem toMapToFreeQuandle_comp_lift_subrackBasisGen {X : Type u} {ι : Type v}
    (R : Subrack (FreeRack X)) (bQ : FreeQuandleBasis ι (R.map toFreeQuandle)) :
    (toMapToFreeQuandle R).comp (FreeRack.lift (subrackBasisGen R bQ)) =
      bQ.repr.symm.toShelfHom.comp toFreeQuandle := by
  refine FreeRack.hom_ext fun i ↦ bQ.repr.injective ?_
  simp only [ShelfHom.comp_apply, FreeRack.lift_of, toMapToFreeQuandle_subrackBasisGen,
    toFreeQuandle_of, ShelfEquiv.coe_toShelfHom, bQ.repr_apply_coe, bQ.repr.apply_symm_apply]

/-- The rack homomorphism `FreeRack.lift (subrackBasisGen R bQ) : FreeRack ι →◃ R` is bijective. -/
theorem bijective_lift_subrackBasisGen {X : Type u} {ι : Type v} (R : Subrack (FreeRack X))
    (bQ : FreeQuandleBasis ι (R.map toFreeQuandle)) :
    Function.Bijective (FreeRack.lift (subrackBasisGen R bQ)) := by
  let Ψ : FreeRack ι →◃ R := FreeRack.lift (subrackBasisGen R bQ)
  have hsq : ∀ u : FreeRack ι, toMapToFreeQuandle R (Ψ u) = bQ.repr.symm (toFreeQuandle u) :=
    fun u ↦ DFunLike.congr_fun (toMapToFreeQuandle_comp_lift_subrackBasisGen R bQ) u
  refine ⟨fun u₁ u₂ hΨ ↦ ?_, fun r ↦ ?_⟩
  · have hq : bQ.repr.symm (toFreeQuandle u₁) = bQ.repr.symm (toFreeQuandle u₂) := by
      rw [← hsq u₁, ← hsq u₂, hΨ]
    obtain ⟨n, rfl⟩ :=
      (toFreeQuandle_eq_iff_exists_selfApplyZPow u₁ u₂).mp (bQ.repr.symm.injective hq)
    have hpow : selfApplyZPow (Ψ u₂).1 n = selfApplyZPow (Ψ u₂).1 0 := by
      rw [selfApplyZPow_zero]; have hsub := congrArg Subtype.val hΨ
      rwa [ShelfHom.map_selfApplyZPow, Subrack.coe_selfApplyZPow] at hsub
    rw [FreeRack.selfApplyZPow_right_injective (Ψ u₂).1 hpow, selfApplyZPow_zero]
  · obtain ⟨u₀, hu₀⟩ := toFreeQuandle_surjective (bQ.repr (toMapToFreeQuandle R r))
    have hq : toFreeQuandle r.1 = toFreeQuandle (Ψ u₀).1 := by
      have hmap : toMapToFreeQuandle R (Ψ u₀) = toMapToFreeQuandle R r := by
        rw [hsq u₀, hu₀, bQ.repr.symm_apply_apply]
      exact (congrArg Subtype.val hmap).symm
    obtain ⟨n, hn⟩ := (toFreeQuandle_eq_iff_exists_selfApplyZPow r.1 (Ψ u₀).1).mp hq
    exact ⟨selfApplyZPow u₀ n, Subtype.ext (by
      rw [ShelfHom.map_selfApplyZPow, Subrack.coe_selfApplyZPow, hn])⟩

/-- Free rack basis of `R : Subrack (FreeRack X)` obtained by lifting a free quandle basis `bQ` of
`R.map toFreeQuandle` via `canonicalSection`. -/
noncomputable def subrackFreeRackBasis {X : Type u} {ι : Type v} (R : Subrack (FreeRack X))
    (bQ : FreeQuandleBasis ι (R.map toFreeQuandle)) : FreeRackBasis ι R :=
  FreeRackBasis.ofRepr
    (ShelfEquiv.ofBijective (FreeRack.lift (subrackBasisGen R bQ))
      (bijective_lift_subrackBasisGen R bQ)).symm

@[simp, grind =] theorem subrackFreeRackBasis_apply {X : Type u} {ι : Type v}
    (R : Subrack (FreeRack X)) (bQ : FreeQuandleBasis ι (R.map toFreeQuandle)) (i : ι) :
    subrackFreeRackBasis R bQ i = subrackBasisGen R bQ i := by
  apply (subrackFreeRackBasis R bQ).repr.injective
  rw [(subrackFreeRackBasis R bQ).repr_apply_coe]; symm
  change (ShelfEquiv.ofBijective (FreeRack.lift (subrackBasisGen R bQ))
    (bijective_lift_subrackBasisGen R bQ)).symm (subrackBasisGen R bQ i) = FreeRack.of i
  rw [ShelfEquiv.symm_apply_eq, ShelfEquiv.ofBijective_apply, FreeRack.lift_of]

/-- The image of any `FreeRackBasis` generates the ambient rack as a subrack. -/
theorem FreeRackBasis.closure_range_eq_top {ι : Type*} {R : Type*} [Rack R]
    (b : FreeRackBasis ι R) : Subrack.closure (Set.range b) = ⊤ := by
  classical
  rw [eq_top_iff]; intro r _
  have hsymm : ∀ i : ι, b.repr.symm (FreeRack.of i) = b i := fun i ↦
    b.repr.injective (by rw [b.repr.apply_symm_apply, b.repr_apply_coe])
  have hr : r = b.repr.symm (evalSignedWord (FreeRack.of (b.repr r).gen)
      ((b.repr r).word.toWord.map fun p ↦ (FreeRack.of p.1, p.2))) := by
    rw [FreeRack.evalSignedWord_of, b.repr.symm_apply_apply]
  rw [hr, ShelfEquiv.map_evalSignedWord, List.map_map, hsymm]
  refine Subrack.evalSignedWord_mem _ (Subrack.subset_closure ⟨(b.repr r).gen, rfl⟩) fun t ht ↦ ?_
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp ht; dsimp only [Function.comp_apply]; rw [hsymm]
  exact Subrack.subset_closure ⟨p.1, rfl⟩

/-- The image of any `FreeQuandleBasis` generates the ambient quandle as a subquandle. -/
theorem FreeQuandleBasis.closure_range_eq_top {ι : Type*} {Q : Type*} [Quandle Q]
    (b : FreeQuandleBasis ι Q) : Subrack.closure (Set.range b) = ⊤ := by
  classical
  rw [eq_top_iff]; intro q _
  have hsymm : ∀ i : ι, b.repr.symm (FreeQuandle.of i) = b i := fun i ↦
    b.repr.injective (by rw [b.repr.apply_symm_apply, b.repr_apply_coe])
  obtain ⟨r, hr⟩ := toFreeQuandle_surjective (b.repr q)
  have hq : q = b.repr.symm (toFreeQuandle (evalSignedWord (FreeRack.of r.gen)
      (r.word.toWord.map fun p ↦ (FreeRack.of p.1, p.2)))) := by
    rw [FreeRack.evalSignedWord_of, hr, b.repr.symm_apply_apply]
  rw [hq, ShelfHom.map_evalSignedWord, ShelfEquiv.map_evalSignedWord, List.map_map, List.map_map,
    toFreeQuandle_of, hsymm]
  refine Subrack.evalSignedWord_mem _ (Subrack.subset_closure ⟨r.gen, rfl⟩) fun t ht ↦ ?_
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp ht; dsimp only [Function.comp_apply]
  rw [toFreeQuandle_of, hsymm]; exact Subrack.subset_closure ⟨p.1, rfl⟩

/-- The lifted basis set $S_R = \{ r_i \mid i \in \iota \}$ generates `R` as a subrack. -/
theorem closure_range_subrackBasisGen {X : Type u} {ι : Type v} (R : Subrack (FreeRack X))
    (bQ : FreeQuandleBasis ι (R.map toFreeQuandle)) :
    Subrack.closure (Set.range (subrackBasisGen R bQ)) = ⊤ := by
  have hrange : Set.range (subrackBasisGen R bQ) = Set.range (subrackFreeRackBasis R bQ) := by
    ext r; simp
  rw [hrange]; exact (subrackFreeRackBasis R bQ).closure_range_eq_top

/-- Every subrack of `FreeRack X` is a free rack. -/
theorem subrack_freeRack_isFreeRack {X : Type u} (R : Subrack (FreeRack X)) : IsFreeRack R := by
  obtain ⟨ι, ⟨bQ⟩⟩ := IsFreeQuandle.nonempty_basis (Q := R.map toFreeQuandle)
  exact (subrackFreeRackBasis R bQ).isFreeRack

/-- The variety of racks is Schreier: every subrack of a free rack is a free rack. -/
instance Subrack.instIsFreeRack {R₀ : Type u} [Rack R₀] [IsFreeRack R₀] (R : Subrack R₀) :
    IsFreeRack R := by
  obtain ⟨ι, ⟨b⟩⟩ := IsFreeRack.nonempty_basis (R := R₀)
  have _ : IsFreeRack (R.map b.repr.toShelfHom) :=
    subrack_freeRack_isFreeRack (R.map b.repr.toShelfHom)
  exact IsFreeRack.ofShelfEquiv (Subrack.equivMapOfEquiv R b.repr).symm

/-- Theorem alias for `Subrack.instIsFreeRack`: any subrack of a free rack is free. -/
theorem Subrack.isFreeRack {R₀ : Type u} [Rack R₀] [IsFreeRack R₀] (R : Subrack R₀) :
    IsFreeRack R :=
  inferInstance

end SchreierRack

/-! ### 4. Explicit Normal Forms, Normal-Form Discrepancies, and Intended-Domain Benchmarks -/

section NormalFormsAndBenchmarks

/-- Predicate asserting that `tail : List (ι × Bool)` is reduced in `FreeGroup ι` (no adjacent
inverse letters $(i, \varepsilon), (i, \neg \varepsilon)$) and its first letter (if non-empty) has
generator index distinct from `i₀`. -/
def IsReducedSignedTail {ι : Type*} (i₀ : ι) (tail : List (ι × Bool)) : Prop :=
  (∀ p, tail.head? = some p → p.1 ≠ i₀) ∧
    tail.IsChain (fun p q ↦ ¬ (p.1 = q.1 ∧ p.2 = !q.2))

theorem isReducedSignedTail_def {ι : Type*} (i₀ : ι) (tail : List (ι × Bool)) :
    IsReducedSignedTail i₀ tail =
      ((∀ p, tail.head? = some p → p.1 ≠ i₀) ∧
        tail.IsChain (fun p q ↦ ¬ (p.1 = q.1 ∧ p.2 = !q.2))) := by rfl

/-- Unfolding equivalence for `IsReducedSignedTail`. -/
@[grind =] theorem isReducedSignedTail_iff {ι : Type*} {i₀ : ι} {tail : List (ι × Bool)} :
    IsReducedSignedTail i₀ tail ↔
      (∀ p, tail.head? = some p → p.1 ≠ i₀) ∧
        tail.IsChain (fun p q ↦ ¬ (p.1 = q.1 ∧ p.2 = !q.2)) := by rfl

@[simp] theorem isReducedSignedTail_nil {ι : Type*} (i₀ : ι) :
    IsReducedSignedTail i₀ [] := ⟨fun _ h ↦ (by cases h), List.isChain_nil⟩

/-- `IsReducedSignedTail i₀ tail` is equivalent to the leading-generator condition combined with
`FreeGroup.IsReduced tail`. -/
theorem isReducedSignedTail_iff_isReduced {ι : Type*} (i₀ : ι) (tail : List (ι × Bool)) :
    IsReducedSignedTail i₀ tail ↔
      (∀ p, tail.head? = some p → p.1 ≠ i₀) ∧ FreeGroup.IsReduced tail := by
  have hrel : (fun p q : ι × Bool ↦ ¬ (p.1 = q.1 ∧ p.2 = !q.2)) =
      (fun p q : ι × Bool ↦ p.1 = q.1 → p.2 = q.2) := by
    ext p q; cases p.2 <;> cases q.2 <;> simp
  rw [isReducedSignedTail_iff, hrel, FreeGroup.IsReduced]

private theorem evalSignedWord_freeQuandle_of_eq_toFreeQuandle {ι : Type*} (i₀ : ι)
    (tail : List (ι × Bool)) :
    evalSignedWord (FreeQuandle.of i₀) (tail.map fun s ↦ (FreeQuandle.of s.1, s.2)) =
      toFreeQuandle ⟨i₀, FreeGroup.mk tail⟩ := by
  rw [← FreeRack.evalSignedWord_mk, ShelfHom.map_evalSignedWord, toFreeQuandle_of, List.map_map]
  exact congrArg (evalSignedWord (FreeQuandle.of i₀))
    (List.map_congr_left fun s _ ↦ Prod.ext (toFreeQuandle_of s.1).symm rfl)

/-- Normal-form existence and uniqueness for a free quandle basis `b : FreeQuandleBasis ι Q`:
every `q : Q` can be written uniquely as
$(b \, i_0) \triangleright^{\varepsilon_1} (b \, i_1) \triangleright^{\varepsilon_2} \cdots
\triangleright^{\varepsilon_m} (b \, i_m)$ with `IsReducedSignedTail i₀ tail`. -/
theorem existsUnique_freeQuandle_normalForm {ι : Type*} {Q : Type*} [Quandle Q]
    (b : FreeQuandleBasis ι Q) (q : Q) :
    ∃! p : ι × List (ι × Bool),
      IsReducedSignedTail p.1 p.2 ∧
        evalSignedWord (b p.1) (p.2.map fun s ↦ (b s.1, s.2)) = q := by
  classical
  have htranslate : ∀ (i₀ : ι) (tail : List (ι × Bool)),
      (evalSignedWord (b i₀) (tail.map fun s ↦ (b s.1, s.2)) = q) ↔
        toFreeQuandle ⟨i₀, FreeGroup.mk tail⟩ = b.repr q := fun i₀ tail ↦ by
    rw [← b.repr.injective.eq_iff, ShelfEquiv.map_evalSignedWord, b.repr_apply_coe, List.map_map,
      show ((fun p : Q × Bool ↦ (b.repr p.1, p.2)) ∘ fun s : ι × Bool ↦ (b s.1, s.2)) =
        fun s : ι × Bool ↦ (FreeQuandle.of s.1, s.2) from funext fun s ↦
          Prod.ext (b.repr_apply_coe s.1) rfl,
      evalSignedWord_freeQuandle_of_eq_toFreeQuandle]
  let r₀ : FreeRack ι := canonicalSection (b.repr q)
  refine ⟨(r₀.gen, r₀.word.toWord), ⟨?_, ?_⟩, ?_⟩
  · rw [isReducedSignedTail_iff_isReduced]
    refine ⟨fun p hp hpeq ↦ ?_, FreeGroup.isReduced_toWord⟩
    dsimp only at hp hpeq
    have hnlg := (hasNoLeadingGen_iff_toWord r₀.gen r₀.word).mp
      (hasNoLeadingGen_canonicalSection (b.repr q)) p.2
    exact hnlg (hp.trans (congrArg some (Prod.ext hpeq rfl)))
  · rw [htranslate, FreeGroup.mk_toWord, show (⟨r₀.gen, r₀.word⟩ : FreeRack ι) = r₀ from rfl,
      toFreeQuandle_canonicalSection]
  · rintro ⟨i₁, tail₁⟩ ⟨hred₁, heval₁⟩
    rw [isReducedSignedTail_iff_isReduced] at hred₁; rw [htranslate] at heval₁
    have htoWord₁ : (FreeGroup.mk tail₁).toWord = tail₁ := by
      rw [FreeGroup.toWord_mk, hred₁.2.reduce_eq]
    have hnlg₁ : HasNoLeadingGen i₁ (FreeGroup.mk tail₁) := by
      rw [hasNoLeadingGen_iff_toWord, htoWord₁]; exact fun dir hhead ↦ hred₁.1 (i₁, dir) hhead rfl
    have heq_r₀ : (⟨i₁, FreeGroup.mk tail₁⟩ : FreeRack ι) = r₀ :=
      eq_canonicalSection_of_hasNoLeadingGen heval₁ hnlg₁
    have hword : tail₁ = r₀.word.toWord := by
      rw [← htoWord₁,
        show FreeGroup.mk tail₁ = (⟨i₁, FreeGroup.mk tail₁⟩ : FreeRack ι).word from rfl, heq_r₀]
    exact Prod.ext (congrArg FreeRack.gen heq_r₀) hword

/-- Normal-form existence and uniqueness for a free rack basis `b : FreeRackBasis ι R`:
every `r : R` can be written uniquely as
$(b \, i_0)^n \triangleright^{\varepsilon_1} (b \, i_1) \triangleright^{\varepsilon_2} \cdots
\triangleright^{\varepsilon_m} (b \, i_m)$ with $n \in \mathbb{Z}$ and
`IsReducedSignedTail i₀ tail`. -/
theorem existsUnique_freeRack_normalForm {ι : Type*} {R : Type*} [Rack R]
    (b : FreeRackBasis ι R) (r : R) :
    ∃! t : ι × ℤ × List (ι × Bool),
      IsReducedSignedTail t.1 t.2.2 ∧
        evalSignedWord (selfApplyZPow (b t.1) t.2.1) (t.2.2.map fun s ↦ (b s.1, s.2)) = r := by
  have htranslate : ∀ (i₀ : ι) (n : ℤ) (tail : List (ι × Bool)),
      (evalSignedWord (selfApplyZPow (b i₀) n) (tail.map fun s ↦ (b s.1, s.2)) = r) ↔
        evalSignedWord (selfApplyZPow (FreeRack.of i₀) n)
          (tail.map fun s ↦ (FreeRack.of s.1, s.2)) = b.repr r := fun i₀ n tail ↦ by
    rw [← b.repr.injective.eq_iff, ShelfEquiv.map_evalSignedWord, ShelfEquiv.map_selfApplyZPow,
      b.repr_apply_coe, List.map_map,
      show ((fun p : R × Bool ↦ (b.repr p.1, p.2)) ∘ fun s : ι × Bool ↦ (b s.1, s.2)) =
          fun s : ι × Bool ↦ (FreeRack.of s.1, s.2) from funext fun s ↦
            Prod.ext (b.repr_apply_coe s.1) rfl]
  have hproj : ∀ (i₀ : ι) (n : ℤ) (tail : List (ι × Bool)),
      toFreeQuandle (evalSignedWord (selfApplyZPow (FreeRack.of i₀) n)
        (tail.map fun s ↦ (FreeRack.of s.1, s.2))) =
        evalSignedWord (FreeQuandle.of i₀) (tail.map fun s ↦ (FreeQuandle.of s.1, s.2)) := by
    intro i₀ n tail
    rw [ShelfHom.map_evalSignedWord, toFreeQuandle_selfApplyZPow, toFreeQuandle_of, List.map_map]
    exact congrArg (evalSignedWord (FreeQuandle.of i₀))
      (List.map_congr_left fun s _ ↦ Prod.ext (toFreeQuandle_of s.1) rfl)
  obtain ⟨⟨i₀, tail₀⟩, ⟨hred₀, hq₀⟩, huniq_q⟩ :=
    existsUnique_freeQuandle_normalForm (FreeQuandleBasis.ofFreeQuandle ι)
      (toFreeQuandle (b.repr r))
  simp only [FreeQuandleBasis.ofFreeQuandle_apply] at hq₀
  let u₀ : FreeRack ι := evalSignedWord (FreeRack.of i₀) (tail₀.map fun s ↦ (FreeRack.of s.1, s.2))
  have hfib : toFreeQuandle (b.repr r) = toFreeQuandle u₀ := by
    rw [← hq₀, ← hproj i₀ 0 tail₀, selfApplyZPow_zero]
  obtain ⟨n₀, hn₀⟩ := (toFreeQuandle_eq_iff_exists_selfApplyZPow (b.repr r) u₀).mp hfib
  refine ⟨(i₀, n₀, tail₀), ⟨hred₀, by rw [htranslate, ← selfApplyZPow_evalSignedWord, ← hn₀]⟩, ?_⟩
  rintro ⟨i₁, n₁, tail₁⟩ ⟨hred₁, heval₁⟩
  rw [htranslate] at heval₁
  have hq₁ : evalSignedWord (FreeQuandle.of i₁) (tail₁.map fun s ↦ (FreeQuandle.of s.1, s.2)) =
      toFreeQuandle (b.repr r) := by rw [← hproj i₁ n₁ tail₁, heval₁]
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (huniq_q (i₁, tail₁) ⟨hred₁, by simpa using hq₁⟩)
  have heval₀ : evalSignedWord (selfApplyZPow (FreeRack.of i₁) n₀)
      (tail₁.map fun s ↦ (FreeRack.of s.1, s.2)) = b.repr r := by
    rw [← selfApplyZPow_evalSignedWord, ← hn₀]
  have hpow_eq : selfApplyZPow (FreeRack.of i₁) n₁ = selfApplyZPow (FreeRack.of i₁) n₀ :=
    (evalSignedWord_left_inj _).mp (heval₁.trans heval₀.symm)
  exact Prod.ext rfl (Prod.ext (FreeRack.selfApplyZPow_right_injective (FreeRack.of i₁) hpow_eq)
    rfl)

/-- Normal-form freeness criterion: if `φ : ι → R` gives every `r : R` a unique representation
`(φ i₀)^n ▷^{ε₁} (φ i₁) ... ▷^{ε_m} (φ i_m)` with `IsReducedSignedTail i₀ tail`, then
`FreeRack.lift φ : FreeRack ι →◃ R` is bijective and yields a `FreeRackBasis ι R`. -/
noncomputable def FreeRackBasis.ofExistsUniqueNormalForm {ι : Type u} {R : Type v} [Rack R]
    (φ : ι → R)
    (hNF : ∀ r : R, ∃! t : ι × ℤ × List (ι × Bool),
      IsReducedSignedTail t.1 t.2.2 ∧
        evalSignedWord (selfApplyZPow (φ t.1) t.2.1) (t.2.2.map fun s ↦ (φ s.1, s.2)) = r) :
    FreeRackBasis ι R := by
  let Ψ : FreeRack ι →◃ R := FreeRack.lift φ
  have hΨ_eval : ∀ (i₀ : ι) (n : ℤ) (tail : List (ι × Bool)),
      Ψ (evalSignedWord (selfApplyZPow (FreeRack.of i₀) n)
        (tail.map fun s ↦ (FreeRack.of s.1, s.2))) =
        evalSignedWord (selfApplyZPow (φ i₀) n) (tail.map fun s ↦ (φ s.1, s.2)) := by
    intro i₀ n tail
    rw [ShelfHom.map_evalSignedWord, ShelfHom.map_selfApplyZPow, FreeRack.lift_of, List.map_map]
    exact congrArg (evalSignedWord (selfApplyZPow (φ i₀) n))
      (List.map_congr_left fun s _ ↦ Prod.ext (FreeRack.lift_of φ s.1) rfl)
  have hbij : Function.Bijective Ψ := by
    refine ⟨fun u₁ u₂ hu ↦ ?_, fun r ↦ ?_⟩
    · obtain ⟨⟨i₁, n₁, tl₁⟩, ⟨hred₁, hev₁⟩, _⟩ :=
        existsUnique_freeRack_normalForm (FreeRackBasis.ofFreeRack ι) u₁
      obtain ⟨⟨i₂, n₂, tl₂⟩, ⟨hred₂, hev₂⟩, _⟩ :=
        existsUnique_freeRack_normalForm (FreeRackBasis.ofFreeRack ι) u₂
      simp only [FreeRackBasis.ofFreeRack_apply] at hev₁ hev₂
      have h₁ : evalSignedWord (selfApplyZPow (φ i₁) n₁) (tl₁.map fun s ↦ (φ s.1, s.2)) = Ψ u₁ :=
        by rw [← hΨ_eval, hev₁]
      have h₂ : evalSignedWord (selfApplyZPow (φ i₂) n₂) (tl₂.map fun s ↦ (φ s.1, s.2)) = Ψ u₁ :=
        by rw [← hΨ_eval, hev₂, hu]
      cases (hNF (Ψ u₁)).unique ⟨hred₁, h₁⟩ ⟨hred₂, h₂⟩
      exact hev₁.symm.trans hev₂
    · obtain ⟨⟨i₀, n₀, tl₀⟩, ⟨_, hev₀⟩, _⟩ := hNF r
      exact ⟨evalSignedWord (selfApplyZPow (FreeRack.of i₀) n₀)
        (tl₀.map fun s ↦ (FreeRack.of s.1, s.2)), by rw [hΨ_eval, hev₀]⟩
  exact FreeRackBasis.ofRepr (ShelfEquiv.ofBijective Ψ hbij).symm

/-- Counterexample in `FreeRack Bool` showing that without the reduced-tail condition in
`IsReducedSignedTail`, the conditions $k, l \neq 0$ and $x_0 \neq x_1$, $y_0 \neq y_1$ from lines
151–157 of `main.tex` do not determine the tail length uniquely:
$(((a^1 \triangleright b) \triangleright^{-1} b) \triangleright b) = a^1 \triangleright b$. -/
theorem not_unique_unreduced_signedWord_freeRack_bool :
    ∃ (k l : ℤ) (tail₁ tail₂ : List (Bool × Bool)),
      k ≠ 0 ∧ l ≠ 0 ∧
      (∀ p, tail₁.head? = some p → p.1 ≠ true) ∧
      (∀ p, tail₂.head? = some p → p.1 ≠ true) ∧
      evalSignedWord (selfApplyZPow (FreeRack.of true) k)
        (tail₁.map fun s ↦ (FreeRack.of s.1, s.2)) =
      evalSignedWord (selfApplyZPow (FreeRack.of true) l)
        (tail₂.map fun s ↦ (FreeRack.of s.1, s.2)) ∧
      tail₁.length ≠ tail₂.length :=
  ⟨1, 1, [(false, true), (false, false), (false, true)], [(false, true)],
    by decide, by decide,
    by intro p hp; injection hp with hp'; subst hp'; decide,
    by intro p hp; injection hp with hp'; subst hp'; decide,
    by simp, by decide⟩

/-- Under $(x, w)^n = (x, x^n w)$ (`selfApplyZPow`), the free generator `FreeRack.of true` in
`FreeRack Bool` has unique reduced normal form `(true, 0, [])`, so excluding $k = 0$ (`k ≠ 0` in
line 151 of `main.tex`) omits the basis elements themselves. -/
theorem not_exists_nonzero_zpow_reducedNormalForm_of_true :
    ¬ ∃ t : Bool × ℤ × List (Bool × Bool),
      t.2.1 ≠ 0 ∧ IsReducedSignedTail t.1 t.2.2 ∧
        evalSignedWord (selfApplyZPow (FreeRack.of t.1) t.2.1)
          (t.2.2.map fun s ↦ (FreeRack.of s.1, s.2)) = FreeRack.of true := by
  rintro ⟨⟨i₀, k, tail⟩, hk_ne, hred, heval⟩
  obtain ⟨_, _, huniq⟩ :=
    existsUnique_freeRack_normalForm (FreeRackBasis.ofFreeRack Bool) (FreeRack.of true)
  have h1 := huniq (i₀, k, tail) ⟨hred, by simpa using heval⟩
  have h2 := huniq (true, 0, []) ⟨isReducedSignedTail_nil true, by simp⟩
  have heq : (i₀, k, tail) = (true, 0, []) := h1.trans h2.symm
  exact hk_ne (Prod.mk.inj (Prod.mk.inj heq).2).1

/-- Proper non-trivial subrack of the 2-generator free rack `FreeRack Bool` generated by
`FreeRack.of true = ⟨true, 1⟩` and `⟨true, FreeGroup.of false⟩`. -/
def properSubrackBool : Subrack (FreeRack Bool) :=
  Subrack.closure {FreeRack.of true, ⟨true, FreeGroup.of false⟩}

theorem properSubrackBool_def :
    properSubrackBool = Subrack.closure {FreeRack.of true, ⟨true, FreeGroup.of false⟩} := by rfl

private def genEqSubrack {X : Type u} (x : X) : Subrack (FreeRack X) where
  carrier := { r : FreeRack X | r.gen = x }
  act_mem' {a b} _ hb := by change (a ◃ b).gen = x; rw [FreeRack.gen_act]; exact hb
  invAct_mem' {a b} _ hb := by change (a ◃⁻¹ b).gen = x; rw [FreeRack.gen_invAct]; exact hb

private theorem properSubrackBool_le_genEqSubrack_true :
    properSubrackBool ≤ genEqSubrack true := by
  rw [properSubrackBool_def, Subrack.closure_le]
  rintro r (rfl | rfl); · exact FreeRack.gen_of true
  · rfl

/-- The second free generator `⟨false, 1⟩` of `FreeRack Bool` does not belong to
`properSubrackBool`. -/
theorem not_mem_properSubrackBool_of_false : (⟨false, 1⟩ : FreeRack Bool) ∉ properSubrackBool :=
  fun h ↦ Bool.false_ne_true (properSubrackBool_le_genEqSubrack_true h)

/-- `properSubrackBool` is a genuine proper, non-empty subrack (`⊥ < properSubrackBool < ⊤`) of
`FreeRack Bool`. -/
theorem properSubrackBool_bot_lt_and_lt_top :
    ⊥ < properSubrackBool ∧ properSubrackBool < ⊤ := by
  refine ⟨bot_lt_iff_ne_bot.mpr fun hbot ↦ ?_, lt_top_iff_ne_top.mpr fun htop ↦ ?_⟩
  · have hmem : FreeRack.of true ∈ properSubrackBool := Subrack.subset_closure (Or.inl rfl)
    rw [hbot] at hmem; exact Subrack.notMem_bot _ hmem
  · have hmem : (⟨false, 1⟩ : FreeRack Bool) ∈ properSubrackBool := by
      rw [htop]; exact Subrack.mem_top _
    exact not_mem_properSubrackBool_of_false hmem

/-- `properSubrackBool` is a free rack by automatic synthesis of `Subrack.instIsFreeRack`. -/
theorem properSubrackBool_isFreeRack : IsFreeRack properSubrackBool :=
  inferInstance

/-- `properSubrackBool` is not a quandle: `rightAct x x ≠ x` on its generator `FreeRack.of true`. -/
theorem not_forall_rightAct_self_properSubrackBool :
    ¬ ∀ x : properSubrackBool, rightAct x x = x := by
  intro h
  let x₀ : properSubrackBool := ⟨FreeRack.of true, Subrack.subset_closure (Or.inl rfl)⟩
  have hx₀ : rightAct (FreeRack.of true) (FreeRack.of true) = FreeRack.of true := by
    simpa using congrArg Subtype.val (h x₀)
  have hpow : selfApplyZPow (FreeRack.of true) 1 = selfApplyZPow (FreeRack.of true) 0 := by
    rw [selfApplyZPow_one, selfApplyZPow_zero, hx₀]
  have h10 : (1 : ℤ) = 0 := FreeRack.selfApplyZPow_right_injective (FreeRack.of true) hpow
  omega

/-- The image `properSubrackBool.map toFreeQuandle` is a proper, non-empty free subquandle of
`FreeQuandle Bool`. -/
theorem map_toFreeQuandle_properSubrackBool_bot_lt_and_lt_top :
    ⊥ < properSubrackBool.map toFreeQuandle ∧ properSubrackBool.map toFreeQuandle < ⊤ ∧
      IsFreeQuandle (properSubrackBool.map toFreeQuandle) := by
  refine ⟨bot_lt_iff_ne_bot.mpr fun hbot ↦ ?_, lt_top_iff_ne_top.mpr fun htop ↦ ?_, inferInstance⟩
  · have hmem : FreeQuandle.of true ∈ properSubrackBool.map toFreeQuandle :=
      ⟨FreeRack.of true, Subrack.subset_closure (Or.inl rfl), toFreeQuandle_of true⟩
    rw [hbot] at hmem; exact Subrack.notMem_bot _ hmem
  · have hmem : FreeQuandle.of false ∈ properSubrackBool.map toFreeQuandle := by
      rw [htop]; exact Subrack.mem_top _
    rcases hmem with ⟨r, hr, hrf⟩
    rw [← toFreeQuandle_of false, toFreeQuandle_eq_iff, FreeRack.gen_of] at hrf
    exact Bool.false_ne_true (hrf.1.symm.trans (properSubrackBool_le_genEqSubrack_true hr))

/-- No non-empty quandle is a free rack, because every element `r` of a free rack has infinite
self-action order (`selfApplyZPow r 1 ≠ selfApplyZPow r 0`). -/
theorem not_isFreeRack_of_quandle_nonempty {Q : Type u} [Quandle Q] [Nonempty Q] :
    ¬ IsFreeRack Q := by
  rintro ⟨ι, ⟨b⟩⟩; obtain ⟨q₀⟩ := ‹Nonempty Q›
  have hpow : selfApplyZPow (b.repr q₀) 1 = selfApplyZPow (b.repr q₀) 0 := by
    rw [← ShelfEquiv.map_selfApplyZPow, ← ShelfEquiv.map_selfApplyZPow,
      Quandle.selfApplyZPow_eq, Quandle.selfApplyZPow_eq]
  have h10 : (1 : ℤ) = 0 := FreeRack.selfApplyZPow_right_injective (b.repr q₀) hpow
  omega

/-- Every empty rack is free over `PEmpty`. -/
theorem isFreeRack_of_isEmpty {R : Type u} [Rack R] [IsEmpty R] : IsFreeRack R :=
  (FreeRackBasis.ofRepr (ι := PEmpty.{u + 1})
    { toFun := isEmptyElim, invFun := fun r ↦ isEmptyElim r.gen,
      left_inv := isEmptyElim, right_inv := fun r ↦ isEmptyElim r.gen,
      map_act' := fun {x} ↦ isEmptyElim x }).isFreeRack

/-- Sharpness characterization: a quandle `Q` is a free rack if and only if `Q` is empty. -/
theorem isFreeRack_quandle_iff_isEmpty {Q : Type u} [Quandle Q] :
    IsFreeRack Q ↔ IsEmpty Q :=
  ⟨fun h ↦ by
    by_contra hne; rw [not_isEmpty_iff] at hne; exact not_isFreeRack_of_quandle_nonempty h,
   fun _ ↦ isFreeRack_of_isEmpty⟩

end NormalFormsAndBenchmarks

end Papers.arxiv_2210_04274
end
