module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. L. Polyakov, "A note on the Canonical
   Ramsey Theorem and Ramsey ultrafilters", arXiv:2203.10293 (v1),
   https://arxiv.org/abs/2203.10293. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_10293.Defs
public import Papers.arxiv_2203_10293.UltrafilterExt
public import Papers.arxiv_2203_10293.CombinatorialTheorem
public import PaperLib.SetTheory.BanachBiorthogonalConsistency.MartinsAxiom
public import Mathlib.Data.List.TFAE

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.TFAE

/-!
# Ramsey Ultrafilters, Selectively Upward Injective Maps, and Ultrafilter Extensions

This module completes the formalization of Section 2 of N. L. Polyakov, *"A note on the Canonical
Ramsey Theorem and Ramsey ultrafilters"* (`arXiv:2203.10293v1`), under standard Lean axioms:

1. **Selectively upward injective and upward constant maps**: `IsSelectivelyUpwardInjWrt`,
   `IsSelectivelyUpwardInj`, `IsUpwardConst`, their `_def`/`_iff` characterizations, downward
   subset closure, and the exact bridge `funPartition` to `IsICanonical` and `IsCanonical`.
2. **Characterization of Ramsey ultrafilters (`ramsey_tfae`)**: Equivalence among free
   ultrafilters on $\mathbb{N}$ of being Ramsey, containing canonical sets for arbitrary
   partitions of $[\mathbb{N}]^n$, containing selectively upward injective or upward constant sets
   for every $f : \mathbb{N}^n \to \mathbb{N}$, and having every diagonal ultrafilter extension
   $\widetilde{f}(u, \ldots, u)$ either principal or Rudin–Keisler equivalent to an iterated
   product $u^{\times m}$ with $1 \le m \le n$, together with direct `Iff` theorems.
3. **Ultrafilter extensions equal to $u$ (`ultraExt_eq_self_iff_exists_proj`)**: For a Ramsey
   ultrafilter $u$ and $n \ge 1$, $\widetilde{f}(u, \ldots, u) = u$ holds if and only if $f$
   agrees with a coordinate projection $x \mapsto x_i$ on strictly increasing $n$-tuples from some
   member $X \in u$, yielding non-idempotency for addition and multiplication
   (`ultraExt_add_ne_self`, `ultraExt_mul_ne_self`).
4. **Consistency, concrete witnesses, and unconditional separation**: Existence of a Ramsey
   ultrafilter under `Cardinal.ContinuumHypothesis` (`exists_isRamsey_of_continuumHypothesis`),
   concrete projection and binary operation extension evaluations on Ramsey ultrafilters, sharpness
   of the freeness hypothesis on `pure 0`, and unconditional non-Ramsey free ultrafilter witnesses
   under standard Lean axioms.

## Main declarations

- `IsSelectivelyUpwardInjWrt`, `IsSelectivelyUpwardInj`, `IsUpwardConst`, `funPartition`,
  `isPartition_funPartition`, `isICanonical_funPartition_iff`, `isCanonical_funPartition_iff`.
- `not_isFree_iff_exists_eq_pure`, `ramsey_tfae`, `isRamsey_iff_forall_isCanonical`,
  `isRamsey_iff_forall_selectivelyUpwardInj_or_const`,
  `isRamsey_iff_forall_ultraExt_principal_or_rkEquiv_ultraPow`.
- `ultraExt_eq_self_iff_exists_proj`, `ultraExt_add_ne_self`, `ultraExt_mul_ne_self`.
- `exists_isRamsey_of_continuumHypothesis`, `ultraExt_fst_eq_self`, `ultraExt_pair_ne_self`,
  `forall_selectivelyUpwardInj_or_const_pure`,
  `exists_isFree_and_not_forall_selectivelyUpwardInj_or_const`,
  `exists_isFree_and_not_forall_isCanonical`,
  `exists_isFree_and_not_forall_ultraExt_principal_or_rkEquiv_ultraPow`.

## Source correspondence

Corresponds to Section 2 of `main.tex` (`arXiv:2203.10293v1`,
lines 584 and 623–743):
- Continuum Hypothesis remark (line 584): `exists_isRamsey_of_continuumHypothesis`.
- Definition 5 (lines 623–635): `IsSelectivelyUpwardInjWrt`, `IsSelectivelyUpwardInj`,
  `IsUpwardConst`, `isUpwardConst_iff_isSelectivelyUpwardInjWrt_empty`.
- Theorem 3 (, lines 636–722): `ramsey_tfae`, `isRamsey_iff_forall_isCanonical`,
  `isRamsey_iff_forall_selectivelyUpwardInj_or_const`,
  `isRamsey_iff_forall_ultraExt_principal_or_rkEquiv_ultraPow`, via `funPartition` and the
  parity-encoding construction.
- Remark and Proposition 2 (unlabelled in TeX, lines 725–743): `ultraExt_eq_self_iff_exists_proj`,
  `ultraExt_add_ne_self`, `ultraExt_mul_ne_self`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2203_10293

/-! ### 1. Selectively Upward Injective and Upward Constant Functions -/

section SelectivelyUpwardInj

/-- A function `f : (Fin n → ℕ) → ℕ` is *selectively upward injective* on `X : Set ℕ` with
respect to an index set `I : Set (Fin n)` if for all strictly increasing `n`-tuples `x, y` taking
values in `X`, `f x = f y` holds iff `x i = y i` for every `i ∈ I`. -/
def IsSelectivelyUpwardInjWrt (n : ℕ) (f : (Fin n → ℕ) → ℕ) (X : Set ℕ)
    (I : Set (Fin n)) : Prop :=
  ∀ x y : Fin n → ℕ, StrictMono x → StrictMono y → (∀ j, x j ∈ X) → (∀ j, y j ∈ X) →
    (f x = f y ↔ ∀ i ∈ I, x i = y i)

/-- Definitional unfolding of `IsSelectivelyUpwardInjWrt`. -/
lemma isSelectivelyUpwardInjWrt_def (n : ℕ) (f : (Fin n → ℕ) → ℕ) (X : Set ℕ)
    (I : Set (Fin n)) :
    IsSelectivelyUpwardInjWrt n f X I =
      (∀ x y : Fin n → ℕ, StrictMono x → StrictMono y → (∀ j, x j ∈ X) → (∀ j, y j ∈ X) →
        (f x = f y ↔ ∀ i ∈ I, x i = y i)) :=
  rfl

/-- Logical equivalence unfolding `IsSelectivelyUpwardInjWrt`. -/
@[simp, grind =]
lemma isSelectivelyUpwardInjWrt_iff {n : ℕ} {f : (Fin n → ℕ) → ℕ} {X : Set ℕ}
    {I : Set (Fin n)} :
    IsSelectivelyUpwardInjWrt n f X I ↔
      ∀ x y : Fin n → ℕ, StrictMono x → StrictMono y → (∀ j, x j ∈ X) → (∀ j, y j ∈ X) →
        (f x = f y ↔ ∀ i ∈ I, x i = y i) :=
  Iff.rfl

/-- Downward subset closure of `IsSelectivelyUpwardInjWrt`. -/
theorem IsSelectivelyUpwardInjWrt.subset {n : ℕ} {f : (Fin n → ℕ) → ℕ} {X Y : Set ℕ}
    {I : Set (Fin n)} (hX : IsSelectivelyUpwardInjWrt n f X I) (hYX : Y ⊆ X) :
    IsSelectivelyUpwardInjWrt n f Y I :=
  fun x y hx hy hxY hyY ↦ hX x y hx hy (fun j ↦ hYX (hxY j)) (fun j ↦ hYX (hyY j))

/-- A function `f : (Fin n → ℕ) → ℕ` is *selectively upward injective* on `X : Set ℕ` if it is
selectively upward injective on `X` with respect to some nonempty index set `I : Set (Fin n)`. -/
def IsSelectivelyUpwardInj (n : ℕ) (f : (Fin n → ℕ) → ℕ) (X : Set ℕ) : Prop :=
  ∃ I : Set (Fin n), I.Nonempty ∧ IsSelectivelyUpwardInjWrt n f X I

/-- Definitional unfolding of `IsSelectivelyUpwardInj`. -/
lemma isSelectivelyUpwardInj_def (n : ℕ) (f : (Fin n → ℕ) → ℕ) (X : Set ℕ) :
    IsSelectivelyUpwardInj n f X =
      (∃ I : Set (Fin n), I.Nonempty ∧ IsSelectivelyUpwardInjWrt n f X I) :=
  rfl

/-- Logical equivalence unfolding `IsSelectivelyUpwardInj`. -/
@[simp, grind =]
lemma isSelectivelyUpwardInj_iff {n : ℕ} {f : (Fin n → ℕ) → ℕ} {X : Set ℕ} :
    IsSelectivelyUpwardInj n f X ↔
      ∃ I : Set (Fin n), I.Nonempty ∧ IsSelectivelyUpwardInjWrt n f X I :=
  Iff.rfl

/-- Downward subset closure of `IsSelectivelyUpwardInj`. -/
theorem IsSelectivelyUpwardInj.subset {n : ℕ} {f : (Fin n → ℕ) → ℕ} {X Y : Set ℕ}
    (hX : IsSelectivelyUpwardInj n f X) (hYX : Y ⊆ X) :
    IsSelectivelyUpwardInj n f Y :=
  let ⟨I, hIne, hWrt⟩ := hX
  ⟨I, hIne, hWrt.subset hYX⟩

/-- A function `f : (Fin n → ℕ) → ℕ` is *upward constant* on `X : Set ℕ` if `f x = f y` for
all strictly increasing `n`-tuples `x, y` taking values in `X`. -/
def IsUpwardConst (n : ℕ) (f : (Fin n → ℕ) → ℕ) (X : Set ℕ) : Prop :=
  ∀ x y : Fin n → ℕ, StrictMono x → StrictMono y → (∀ j, x j ∈ X) → (∀ j, y j ∈ X) → f x = f y

/-- Definitional unfolding of `IsUpwardConst`. -/
lemma isUpwardConst_def (n : ℕ) (f : (Fin n → ℕ) → ℕ) (X : Set ℕ) :
    IsUpwardConst n f X =
      (∀ x y : Fin n → ℕ, StrictMono x → StrictMono y →
        (∀ j, x j ∈ X) → (∀ j, y j ∈ X) → f x = f y) :=
  rfl

/-- Logical equivalence unfolding `IsUpwardConst`. -/
@[simp, grind =]
lemma isUpwardConst_iff {n : ℕ} {f : (Fin n → ℕ) → ℕ} {X : Set ℕ} :
    IsUpwardConst n f X ↔
      ∀ x y : Fin n → ℕ, StrictMono x → StrictMono y →
        (∀ j, x j ∈ X) → (∀ j, y j ∈ X) → f x = f y :=
  Iff.rfl

/-- Downward subset closure of `IsUpwardConst`. -/
theorem IsUpwardConst.subset {n : ℕ} {f : (Fin n → ℕ) → ℕ} {X Y : Set ℕ}
    (hX : IsUpwardConst n f X) (hYX : Y ⊆ X) :
    IsUpwardConst n f Y :=
  fun x y hx hy hxY hyY ↦ hX x y hx hy (fun j ↦ hYX (hxY j)) (fun j ↦ hYX (hyY j))

/-- A function `f` is upward constant on `X` iff it is selectively upward injective on `X` with
respect to the empty index set `∅`. -/
theorem isUpwardConst_iff_isSelectivelyUpwardInjWrt_empty {n : ℕ} {f : (Fin n → ℕ) → ℕ}
    {X : Set ℕ} :
    IsUpwardConst n f X ↔ IsSelectivelyUpwardInjWrt n f X ∅ := by
  simp only [isUpwardConst_iff, isSelectivelyUpwardInjWrt_iff, Set.mem_empty_iff_false,
    IsEmpty.forall_iff, implies_true, iff_true]

/-- The partition of `Finset.kSubsets Set.univ n` induced by `f : (Fin n → ℕ) → ℕ`, grouping
`n`-element sets `p` by the value `f (fun i ↦ finsetNth p i.1)`. -/
def funPartition (n : ℕ) (f : (Fin n → ℕ) → ℕ) : Set (Set (Finset ℕ)) :=
  Set.range fun c : ℕ ↦
    {p : Finset ℕ | p ∈ Finset.kSubsets Set.univ n ∧ f (fun i : Fin n ↦ finsetNth p i.1) = c}

/-- Definitional unfolding of `funPartition`. -/
lemma funPartition_def (n : ℕ) (f : (Fin n → ℕ) → ℕ) :
    funPartition n f = Set.range fun c : ℕ ↦
      {p : Finset ℕ | p ∈ Finset.kSubsets Set.univ n ∧ f (fun i : Fin n ↦ finsetNth p i.1) = c} :=
  rfl

/-- Membership characterization for `funPartition`. -/
@[simp, grind =]
lemma mem_funPartition_iff {n : ℕ} {f : (Fin n → ℕ) → ℕ} {S : Set (Finset ℕ)} :
    S ∈ funPartition n f ↔ ∃ c : ℕ,
      {p : Finset ℕ | p ∈ Finset.kSubsets Set.univ n ∧
        f (fun i : Fin n ↦ finsetNth p i.1) = c} = S :=
  Iff.rfl

/-- For every `n : ℕ` and `f : (Fin n → ℕ) → ℕ`, `funPartition n f` is a partition of
`Finset.kSubsets Set.univ n`. -/
theorem isPartition_funPartition (n : ℕ) (f : (Fin n → ℕ) → ℕ) :
    IsPartition (funPartition n f) (Finset.kSubsets Set.univ n) := by
  rw [isPartition_iff]
  refine ⟨?_, ?_⟩
  · ext p
    simp only [Set.mem_sUnion, mem_funPartition_iff]
    refine ⟨?_, fun hp ↦ ?_⟩
    · rintro ⟨_, ⟨c, rfl⟩, hp, -⟩
      exact hp
    · exact ⟨_, ⟨f (fun i : Fin n ↦ finsetNth p i.1), rfl⟩, hp, rfl⟩
  · rintro _ ⟨c₁, rfl⟩ _ ⟨c₂, rfl⟩ hne
    rw [Function.onFun, id, Set.disjoint_left]
    rintro p ⟨-, h1⟩ ⟨-, h2⟩
    exact hne (congrArg (fun c ↦
      {q : Finset ℕ | q ∈ Finset.kSubsets Set.univ n ∧
        f (fun i : Fin n ↦ finsetNth q i.1) = c}) (h1.symm.trans h2))

private lemma partEquiv_funPartition_iff {n : ℕ} {f : (Fin n → ℕ) → ℕ}
    {p q : Finset ℕ} (hp : p ∈ Finset.kSubsets Set.univ n)
    (hq : q ∈ Finset.kSubsets Set.univ n) :
    partEquiv (funPartition n f) p q ↔
      f (fun i : Fin n ↦ finsetNth p i.1) = f (fun i : Fin n ↦ finsetNth q i.1) := by
  simp only [partEquiv_iff, mem_funPartition_iff]
  refine ⟨?_, fun heq ↦ ?_⟩
  · rintro ⟨_, ⟨c, rfl⟩, ⟨-, hpc⟩, ⟨-, hqc⟩⟩
    exact hpc.trans hqc.symm
  · exact ⟨_, ⟨f (fun i : Fin n ↦ finsetNth p i.1), rfl⟩, ⟨hp, rfl⟩, ⟨hq, heq.symm⟩⟩

private lemma tupleFinset_mem_kSubsets {n : ℕ} {X : Set ℕ} {x : Fin n → ℕ}
    (hx : StrictMono x) (hxX : ∀ j, x j ∈ X) :
    Finset.univ.image x ∈ Finset.kSubsets X n := by
  rw [Finset.mem_kSubsets]
  refine ⟨?_, ?_⟩
  · intro z hz
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hz) with ⟨j, -, rfl⟩
    exact hxX j
  · rw [Finset.card_image_of_injective _ hx.injective, Finset.card_univ, Fintype.card_fin]

private lemma finsetNth_tupleFinset {n : ℕ} {x : Fin n → ℕ} (hx : StrictMono x) (i : Fin n) :
    finsetNth (Finset.univ.image x) i.1 = x i := by
  let g : ℕ → ℕ := fun k ↦ if hk : k < n then x ⟨k, hk⟩ else 0
  have hg_mono : StrictMonoOn g (Set.Iio n) := by
    intro a ha b hb hab
    dsimp only [g]
    rw [dite_eq_left (Set.mem_Iio.mp ha), dite_eq_left (Set.mem_Iio.mp hb)]
    exact hx hab
  have hg_img : (Finset.range n).image g = Finset.univ.image x := by
    ext z
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_univ, true_and, g]
    refine ⟨?_, fun ⟨j, hj⟩ ↦ ⟨j.1, j.2, by rw [dite_eq_left j.2]; exact hj⟩⟩
    rintro ⟨k, hk, hkz⟩
    rw [dite_eq_left hk] at hkz
    exact ⟨⟨k, hk⟩, hkz⟩
  have huniq := finsetNth_unique hg_mono hg_img
  simpa only [g, dite_eq_left i.2] using huniq.2 i.1 i.2

/-- A set `X : Set ℕ` is `I`-canonical for `funPartition n f` iff `f` is selectively upward
injective on `X` with respect to `I`. -/
theorem isICanonical_funPartition_iff (n : ℕ) (f : (Fin n → ℕ) → ℕ) (I : Set (Fin n))
    (X : Set ℕ) :
    IsICanonical n (funPartition n f) I X ↔ IsSelectivelyUpwardInjWrt n f X I := by
  rw [isICanonical_iff, isSelectivelyUpwardInjWrt_iff]
  refine ⟨fun h x y hx hy hxX hyX ↦ ?_, fun h p hp q hq ↦ ?_⟩
  · let p : Finset ℕ := Finset.univ.image x
    let q : Finset ℕ := Finset.univ.image y
    have hp : p ∈ Finset.kSubsets X n := tupleFinset_mem_kSubsets hx hxX
    have hq : q ∈ Finset.kSubsets X n := tupleFinset_mem_kSubsets hy hyX
    have hpeq := h p hp q hq
    rw [partEquiv_funPartition_iff (Finset.kSubsets_mono (Set.subset_univ X) hp)
      (Finset.kSubsets_mono (Set.subset_univ X) hq)] at hpeq
    dsimp only [p, q] at hpeq
    simpa only [finsetNth_tupleFinset hx, finsetNth_tupleFinset hy] using hpeq
  · have hp_card : p.card = n := (Finset.mem_kSubsets.mp hp).2
    have hq_card : q.card = n := (Finset.mem_kSubsets.mp hq).2
    let x : Fin n → ℕ := fun i ↦ finsetNth p i.1
    let y : Fin n → ℕ := fun i ↦ finsetNth q i.1
    have hx : StrictMono x := fun i j hij ↦
      finsetNth_strictMono p (hp_card ▸ i.2) (hp_card ▸ j.2) hij
    have hy : StrictMono y := fun i j hij ↦
      finsetNth_strictMono q (hq_card ▸ i.2) (hq_card ▸ j.2) hij
    have hxX : ∀ j, x j ∈ X := fun j ↦
      (Finset.mem_kSubsets.mp hp).1 (finsetNth_mem (hp_card ▸ j.2))
    have hyX : ∀ j, y j ∈ X := fun j ↦
      (Finset.mem_kSubsets.mp hq).1 (finsetNth_mem (hq_card ▸ j.2))
    rw [partEquiv_funPartition_iff (Finset.kSubsets_mono (Set.subset_univ X) hp)
      (Finset.kSubsets_mono (Set.subset_univ X) hq)]
    exact h x y hx hy hxX hyX

/-- A set `X : Set ℕ` is canonical for `funPartition n f` iff `f` is either selectively upward
injective or upward constant on `X`. -/
theorem isCanonical_funPartition_iff (n : ℕ) (f : (Fin n → ℕ) → ℕ) (X : Set ℕ) :
    IsCanonical n (funPartition n f) X ↔
      IsSelectivelyUpwardInj n f X ∨ IsUpwardConst n f X := by
  rw [isCanonical_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨I, hI⟩
    rw [isICanonical_funPartition_iff] at hI
    rcases Set.eq_empty_or_nonempty I with rfl | hIne
    · exact Or.inr (isUpwardConst_iff_isSelectivelyUpwardInjWrt_empty.mpr hI)
    · exact Or.inl ⟨I, hIne, hI⟩
  · rintro (⟨I, -, hI⟩ | hConst)
    · exact ⟨I, (isICanonical_funPartition_iff n f I X).mpr hI⟩
    · exact ⟨∅, (isICanonical_funPartition_iff n f ∅ X).mpr
        (isUpwardConst_iff_isSelectivelyUpwardInjWrt_empty.mp hConst)⟩

end SelectivelyUpwardInj

/-! ### 2. Characterization of Ramsey Ultrafilters -/

section RamseyCharacterization

/-- An ultrafilter `v` on `ℕ` is not free iff it is principal (`∃ c : ℕ, v = pure c`). -/
theorem not_isFree_iff_exists_eq_pure (v : Ultrafilter ℕ) :
    ¬ v.IsFree ↔ ∃ c : ℕ, v = pure c := by
  refine ⟨fun hnotfree ↦ ?_, ?_⟩
  · rcases v.le_cofinite_or_eq_pure with hcof | ⟨c, rfl⟩
    · exact (hnotfree ((Ultrafilter.isFree_iff v).mpr hcof)).elim
    · exact ⟨c, rfl⟩
  · rintro ⟨c, rfl⟩
    exact Ultrafilter.not_isFree_pure c

private lemma ultraExt_eq_pure_of_isUpwardConst {u : Ultrafilter ℕ} (hu : u.IsFree)
    {n : ℕ} {f : (Fin n → ℕ) → ℕ} {Y : Set ℕ} (hYu : Y ∈ u)
    (hConst : IsUpwardConst n f Y) :
    ∃ c : ℕ, ultraExt f (fun _ ↦ u) = pure c := by
  have hYinf : Y.Infinite :=
    fun hfin ↦ (Ultrafilter.isFree_iff_notMem_of_finite u).mp hu Y hfin hYu
  let y₀ : Fin n → ℕ := fun j ↦ setNth Y j.1
  have hy₀_strict : StrictMono y₀ := fun _ _ hij ↦ (setNth_lt_iff_lt hYinf).mpr hij
  have hy₀Y : ∀ j : Fin n, y₀ j ∈ Y := fun j ↦ setNth_mem hYinf j.1
  refine ⟨f y₀, ?_⟩
  have hcong : ultraExt f (fun _ ↦ u) =
      ultraExt (fun _ : Fin 0 → ℕ ↦ f y₀) (fun _ ↦ u) :=
    ultraExt_eq_of_eventually_eq hu (p := id) (q := (![] : Fin 0 → Fin n)) strictMono_id
      (fun i ↦ Fin.elim0 i) hYu fun x hx hxY ↦ hConst x y₀ hx hy₀_strict hxY hy₀Y
  exact hcong.trans (ultraExt_zero (fun _ : Fin 0 → ℕ ↦ f y₀) (fun _ ↦ u))

private lemma ultraExt_rkEquiv_ultraPow_of_isSelectivelyUpwardInjWrt
    {u : Ultrafilter ℕ} (hu : u.IsFree) {n : ℕ} {f : (Fin n → ℕ) → ℕ}
    {Y : Set ℕ} (hYu : Y ∈ u) {F : Finset (Fin n)} (hFne : F.Nonempty)
    (hWrt : IsSelectivelyUpwardInjWrt n f Y (F : Set (Fin n))) :
    1 ≤ F.card ∧ F.card ≤ n ∧
      (ultraExt f (fun _ ↦ u)).RudinKeislerEquiv (ultraPow u F.card) := by
  classical
  let m : ℕ := F.card
  have hm1 : 1 ≤ m := Finset.card_pos.mpr hFne
  have hmn : m ≤ n := (Finset.card_le_univ F).trans_eq (Finset.card_fin n)
  let r : Fin m → Fin n := F.orderEmbOfFin rfl
  have hr_strict : StrictMono r := (F.orderEmbOfFin rfl).strictMono
  have hr_mem : ∀ j : Fin m, r j ∈ (F : Set (Fin n)) := fun j ↦ F.orderEmbOfFin_mem rfl j
  have hr_surj : ∀ i ∈ (F : Set (Fin n)), ∃ j : Fin m, r j = i := by
    intro i hi
    have hi' : i ∈ Set.range r := by
      simpa only [r, Finset.range_orderEmbOfFin] using hi
    exact hi'
  let Z : Set (Fin m → ℕ) :=
    {xs : Fin m → ℕ | ∃ y : Fin n → ℕ, StrictMono y ∧ (∀ i, y i ∈ Y) ∧ y ∘ r = xs}
  let g₀ : (Fin m → ℕ) → ℕ := fun xs ↦ if hxs : xs ∈ Z then f hxs.choose else 0
  have hg₀_eq : ∀ y : Fin n → ℕ, StrictMono y → (∀ i, y i ∈ Y) → g₀ (y ∘ r) = f y := by
    intro y hy_strict hyY
    have hmem : y ∘ r ∈ Z := ⟨y, hy_strict, hyY, rfl⟩
    dsimp only [g₀]
    rw [dite_eq_left hmem]
    have hy' := hmem.choose_spec
    refine (hWrt hmem.choose y hy'.1 hy_strict hy'.2.1 hyY).mpr fun i hi ↦ ?_
    obtain ⟨j, rfl⟩ := hr_surj i hi
    exact congrFun hy'.2.2 j
  have hg₀_inj : Set.InjOn g₀ Z := by
    rintro xs₁ hxs₁ xs₂ hxs₂ hEq
    have hy₁ := hxs₁.choose_spec
    have hy₂ := hxs₂.choose_spec
    have hfeq : f hxs₁.choose = f hxs₂.choose := by
      have h1 : g₀ xs₁ = f hxs₁.choose := dite_eq_left hxs₁
      have h2 : g₀ xs₂ = f hxs₂.choose := dite_eq_left hxs₂
      exact h1.symm.trans (hEq.trans h2)
    have hcoord := (hWrt hxs₁.choose hxs₂.choose hy₁.1 hy₂.1 hy₁.2.1 hy₂.2.1).mp hfeq
    funext j
    calc
      xs₁ j = hxs₁.choose (r j) := (congrFun hy₁.2.2 j).symm
      _ = hxs₂.choose (r j) := hcoord (r j) (hr_mem j)
      _ = xs₂ j := congrFun hy₂.2.2 j
  let h₁ : ℕ → ℕ := (2 * ·)
  let h₂ : ℕ → ℕ := (· / 2)
  let w : (Fin m → ℕ) → ℕ :=
    fun xs ↦ if xs ∈ Z then 2 * g₀ xs else 2 * tupleEncode m xs + 1
  have hw_inj : Function.Injective w := by
    intro xs₁ xs₂ hEq
    dsimp only [w] at hEq
    by_cases h1 : xs₁ ∈ Z <;> by_cases h2 : xs₂ ∈ Z
    · rw [ite_eq_left h1, ite_eq_left h2] at hEq
      exact hg₀_inj h1 h2 (by omega)
    · rw [ite_eq_left h1, ite_eq_right h2] at hEq
      omega
    · rw [ite_eq_right h1, ite_eq_left h2] at hEq
      omega
    · rw [ite_eq_right h1, ite_eq_right h2] at hEq
      exact tupleEncode_injective m (by omega)
  have hmap₁ : Ultrafilter.map h₁ (ultraExt f (fun _ ↦ u)) = ultraExt w (fun _ ↦ u) := by
    rw [map_ultraExt]
    refine ultraExt_eq_of_eventually_eq hu strictMono_id hr_strict hYu fun x hx hxY ↦ ?_
    have hmem : x ∘ r ∈ Z := ⟨x, hx, hxY, rfl⟩
    change 2 * f x = w (x ∘ r)
    dsimp only [w]
    rw [ite_eq_left hmem, hg₀_eq x hx hxY]
  have hmap₂ : Ultrafilter.map h₂ (ultraExt w (fun _ ↦ u)) = ultraExt f (fun _ ↦ u) := by
    rw [map_ultraExt]
    refine (ultraExt_eq_of_eventually_eq hu strictMono_id hr_strict hYu fun x hx hxY ↦ ?_).symm
    have hmem : x ∘ r ∈ Z := ⟨x, hx, hxY, rfl⟩
    change f x = w (x ∘ r) / 2
    dsimp only [w]
    rw [ite_eq_left hmem, hg₀_eq x hx hxY]
    omega
  have heqv_w : (ultraExt f (fun _ ↦ u)).RudinKeislerEquiv (ultraExt w (fun _ ↦ u)) :=
    Ultrafilter.rudinKeislerLe_and_symm_iff_rudinKeislerEquiv.mp ⟨⟨h₂, hmap₂⟩, ⟨h₁, hmap₁⟩⟩
  exact ⟨hm1, hmn, heqv_w.trans (ultraPow_rudinKeislerEquiv_of_injective hw_inj u)⟩

/-- Equivalence for free ultrafilters `u` on `ℕ` of:
1. `u` is a Ramsey ultrafilter;
2. for every `n ≥ 1` and every partition `P` of `Finset.kSubsets Set.univ n`, `u` contains a
   `P`-canonical set;
3. for every `n ≥ 1` and every `f : (Fin n → ℕ) → ℕ`, `u` contains a set on which `f` is either
   selectively upward injective or upward constant;
4. for every `n ≥ 1` and every `f : (Fin n → ℕ) → ℕ`, `ultraExt f (fun _ ↦ u)` is either
   principal or Rudin–Keisler equivalent to `ultraPow u m` for some `1 ≤ m ≤ n`. -/
theorem ramsey_tfae {u : Ultrafilter ℕ} (hu : u.IsFree) :
    List.TFAE
      [ IsRamsey u,
        ∀ n ≥ 1, ∀ P : Set (Set (Finset ℕ)),
          IsPartition P (Finset.kSubsets Set.univ n) → ∃ X ∈ u, IsCanonical n P X,
        ∀ n ≥ 1, ∀ f : (Fin n → ℕ) → ℕ,
          ∃ X ∈ u, IsSelectivelyUpwardInj n f X ∨ IsUpwardConst n f X,
        ∀ n ≥ 1, ∀ f : (Fin n → ℕ) → ℕ,
          (∃ c : ℕ, ultraExt f (fun _ ↦ u) = pure c) ∨
            ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧
              (ultraExt f (fun _ ↦ u)).RudinKeislerEquiv (ultraPow u m) ] := by
  tfae_have 1 → 2 := by
    intro huR n hn P hP
    obtain ⟨Q, hQfin, hQpart, hQcan⟩ := exists_finite_partition_canonical hn hP
    obtain ⟨X, hXu, S, hSQ, hXS⟩ :=
      (isRamsey_iff.mp huR).2 (2 * n) (by omega) Q hQfin hQpart.1 hQpart.2
    obtain ⟨F, hFfin, hFsU, hFcan⟩ := hQcan X ⟨S, hSQ, hXS⟩
    have hUnion : ⋃₀ F ∈ u := hFsU ▸ hXu
    obtain ⟨R, hRF, hRu⟩ := (Ultrafilter.finite_sUnion_mem_iff hFfin).mp hUnion
    exact ⟨R, hRu, hFcan R hRF⟩
  tfae_have 2 → 3 := by
    intro h2 n hn f
    obtain ⟨X, hXu, hXcan⟩ := h2 n hn (funPartition n f) (isPartition_funPartition n f)
    exact ⟨X, hXu, (isCanonical_funPartition_iff n f X).mp hXcan⟩
  tfae_have 3 → 4 := by
    classical
    intro h3 n hn f
    obtain ⟨Y, hYu, ⟨I, hIne, hWrt⟩ | hConst⟩ := h3 n hn f
    · let F : Finset (Fin n) := Finset.univ.filter (· ∈ I)
      have hFI : (F : Set (Fin n)) = I := by
        ext j
        simp [F]
      have hFne : F.Nonempty := let ⟨i₀, hi₀⟩ := hIne; ⟨i₀, by simp [F, hi₀]⟩
      obtain ⟨hm1, hmn, heqv⟩ :=
        ultraExt_rkEquiv_ultraPow_of_isSelectivelyUpwardInjWrt hu hYu hFne (hFI ▸ hWrt)
      exact Or.inr ⟨F.card, hm1, hmn, heqv⟩
    · exact Or.inl (ultraExt_eq_pure_of_isUpwardConst hu hYu hConst)
  tfae_have 4 → 1 := by
    intro h4
    refine (isRamsey_iff_isRKMinimal u).mpr (isRKMinimal_iff.mpr ⟨hu, fun v hvle ↦ ?_⟩)
    obtain ⟨g, hmap⟩ := Ultrafilter.rudinKeislerLe_iff.mp hvle
    have hv : ultraExt (fun xs : Fin 1 → ℕ ↦ g (xs 0)) (fun _ ↦ u) = v := by
      rw [ultraExt_one_comp_zero, hmap]
    rcases h4 1 le_rfl (fun xs : Fin 1 → ℕ ↦ g (xs 0)) with ⟨c, hc⟩ | ⟨m, hm1, hmle, heqv⟩
    · exact Or.inl ((not_isFree_iff_exists_eq_pure v).mpr ⟨c, hv.symm.trans hc⟩)
    · have hm : m = 1 := by omega
      subst hm
      rw [hv] at heqv
      exact Or.inr (heqv.trans (ultraPow_one_rudinKeislerEquiv u)).rudinKeislerLe_symm
  tfae_finish

/-- A free ultrafilter `u` on `ℕ` is Ramsey iff every partition `P` of `Finset.kSubsets Set.univ n`
(`1 ≤ n`) admits a `P`-canonical member `X ∈ u`. -/
theorem isRamsey_iff_forall_isCanonical {u : Ultrafilter ℕ} (hu : u.IsFree) :
    IsRamsey u ↔ ∀ n ≥ 1, ∀ P : Set (Set (Finset ℕ)),
      IsPartition P (Finset.kSubsets Set.univ n) → ∃ X ∈ u, IsCanonical n P X :=
  (ramsey_tfae hu).out 1 2

/-- A free ultrafilter `u` on `ℕ` is Ramsey iff every `f : (Fin n → ℕ) → ℕ` (`1 ≤ n`) is either
selectively upward injective or upward constant on some member `X ∈ u`. -/
theorem isRamsey_iff_forall_selectivelyUpwardInj_or_const {u : Ultrafilter ℕ} (hu : u.IsFree) :
    IsRamsey u ↔ ∀ n ≥ 1, ∀ f : (Fin n → ℕ) → ℕ,
      ∃ X ∈ u, IsSelectivelyUpwardInj n f X ∨ IsUpwardConst n f X :=
  (ramsey_tfae hu).out 1 3

/-- A free ultrafilter `u` on `ℕ` is Ramsey iff for every `1 ≤ n` and `f : (Fin n → ℕ) → ℕ`,
`ultraExt f (fun _ ↦ u)` is either principal or Rudin–Keisler equivalent to `ultraPow u m` for
some `1 ≤ m ≤ n`. -/
theorem isRamsey_iff_forall_ultraExt_principal_or_rkEquiv_ultraPow
    {u : Ultrafilter ℕ} (hu : u.IsFree) :
    IsRamsey u ↔ ∀ n ≥ 1, ∀ f : (Fin n → ℕ) → ℕ,
      (∃ c : ℕ, ultraExt f (fun _ ↦ u) = pure c) ∨
        ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧
          (ultraExt f (fun _ ↦ u)).RudinKeislerEquiv (ultraPow u m) :=
  (ramsey_tfae hu).out 1 4

end RamseyCharacterization

/-! ### 3. Ultrafilter Extensions Equal to `u` -/

section FixedPointExtension

/-- For a Ramsey ultrafilter `u` on `ℕ` and `1 ≤ n`, `ultraExt f (fun _ ↦ u) = u` iff there exist
`X ∈ u` and `i : Fin n` such that `f x = x i` on all strictly increasing `n`-tuples `x` in `X`. -/
theorem ultraExt_eq_self_iff_exists_proj {u : Ultrafilter ℕ} (hu : IsRamsey u)
    {n : ℕ} (hn : 1 ≤ n) (f : (Fin n → ℕ) → ℕ) :
    ultraExt f (fun _ ↦ u) = u ↔
      ∃ X ∈ u, ∃ i : Fin n, ∀ x : Fin n → ℕ, StrictMono x → (∀ j, x j ∈ X) → f x = x i := by
  classical
  refine ⟨fun heq ↦ ?_, ?_⟩
  · obtain ⟨Y, hYu, ⟨I, hIne, hWrt⟩ | hConst⟩ :=
      (isRamsey_iff_forall_selectivelyUpwardInj_or_const hu.isFree).mp hu n hn f
    · let F : Finset (Fin n) := Finset.univ.filter (· ∈ I)
      have hFI : (F : Set (Fin n)) = I := by
        ext j
        simp [F]
      have hFne : F.Nonempty := let ⟨i₀, hi₀⟩ := hIne; ⟨i₀, by simp [F, hi₀]⟩
      obtain ⟨hm1, -, heqv⟩ :=
        ultraExt_rkEquiv_ultraPow_of_isSelectivelyUpwardInjWrt hu.isFree hYu hFne (hFI ▸ hWrt)
      rw [heq] at heqv
      have hm_lt_two : F.card < 2 := by
        by_contra! hm2
        exact (rudinKeislerLt_ultraPow hu.isFree hm2).not_rudinKeislerEquiv heqv
      have hm_eq_one : F.card = 1 := by omega
      obtain ⟨i, hi_eq⟩ := Finset.card_eq_one.mp hm_eq_one
      have hWrt_i : IsSelectivelyUpwardInjWrt n f Y {i} := by
        have hI_eq : I = {i} := by rw [← hFI, hi_eq, Finset.coe_singleton]
        exact hI_eq ▸ hWrt
      let g : ℕ → ℕ := fun a ↦
        if ha : ∃ y : Fin n → ℕ, StrictMono y ∧ (∀ j, y j ∈ Y) ∧ y i = a then f ha.choose else 0
      have hg_eq : ∀ x : Fin n → ℕ, StrictMono x → (∀ j, x j ∈ Y) → f x = g (x i) := by
        intro x hx hxY
        have hex : ∃ y : Fin n → ℕ, StrictMono y ∧ (∀ j, y j ∈ Y) ∧ y i = x i :=
          ⟨x, hx, hxY, rfl⟩
        dsimp only [g]
        rw [dite_eq_left hex]
        have hy := hex.choose_spec
        exact ((hWrt_i hex.choose x hy.1 hx hy.2.1 hxY).mpr fun k hk ↦ by
          obtain rfl : k = i := Set.mem_singleton_iff.mp hk
          exact hy.2.2).symm
      let q : Fin 1 → Fin n := fun _ ↦ i
      have hq : StrictMono q := fun a b hab ↦ by
        fin_cases a
        fin_cases b
        exact absurd hab (by decide)
      have hcong : ultraExt f (fun _ ↦ u) =
          ultraExt (fun xs : Fin 1 → ℕ ↦ g (xs 0)) (fun _ ↦ u) :=
        ultraExt_eq_of_eventually_eq hu.isFree strictMono_id hq hYu fun x hx hxY ↦ hg_eq x hx hxY
      have hmap : u.map g = u := by
        rw [← ultraExt_one_comp_zero g u, ← hcong, heq]
      have hZu : {a : ℕ | g a = a} ∈ u :=
        (Ultrafilter.fixedPoints_mem_iff_map_eq_self g u).mpr hmap
      refine ⟨Y ∩ {a : ℕ | g a = a}, Filter.inter_mem hYu hZu, i, fun x hx hxYZ ↦ ?_⟩
      exact (hg_eq x hx fun j ↦ (hxYZ j).1).trans (hxYZ i).2
    · obtain ⟨c, hc⟩ := ultraExt_eq_pure_of_isUpwardConst hu.isFree hYu hConst
      exact ((not_isFree_iff_exists_eq_pure u).mpr ⟨c, heq.symm.trans hc⟩ hu.isFree).elim
  · rintro ⟨X, hXu, i, hproj⟩
    let q : Fin 1 → Fin n := fun _ ↦ i
    have hq : StrictMono q := fun a b hab ↦ by
      fin_cases a
      fin_cases b
      exact absurd hab (by decide)
    have hcong : ultraExt f (fun _ ↦ u) =
        ultraExt (fun xs : Fin 1 → ℕ ↦ id (xs 0)) (fun _ ↦ u) :=
      ultraExt_eq_of_eventually_eq hu.isFree strictMono_id hq hXu fun x hx hxX ↦ hproj x hx hxX
    rw [hcong, ultraExt_one_comp_zero, Ultrafilter.map_id]

/-- No Ramsey ultrafilter `u` on `ℕ` is an additive idempotent (`u + u = u`) under binary
ultrafilter extension. -/
theorem ultraExt_add_ne_self {u : Ultrafilter ℕ} (hu : IsRamsey u) :
    ultraExt (fun xs : Fin 2 → ℕ ↦ xs 0 + xs 1) (fun _ ↦ u) ≠ u := by
  intro hEq
  obtain ⟨X, hXu, i, hproj⟩ :=
    (ultraExt_eq_self_iff_exists_proj hu (by omega) (fun xs : Fin 2 → ℕ ↦ xs 0 + xs 1)).mp hEq
  have hXinf : X.Infinite :=
    fun hfin ↦ (Ultrafilter.isFree_iff_notMem_of_finite u).mp hu.isFree X hfin hXu
  let x : Fin 2 → ℕ := ![setNth X 1, setNth X 2]
  have h12 : setNth X 1 < setNth X 2 := (setNth_lt_iff_lt hXinf).mpr (by omega)
  have hpos1 : 1 ≤ setNth X 1 := by
    have h01 : setNth X 0 < setNth X 1 := (setNth_lt_iff_lt hXinf).mpr (by omega)
    omega
  have hx_strict : StrictMono x := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | exact h12
  have hx_mem : ∀ j : Fin 2, x j ∈ X := fun j ↦ by
    fin_cases j
    · exact setNth_mem hXinf 1
    · exact setNth_mem hXinf 2
  have hval := hproj x hx_strict hx_mem
  fin_cases i
  · change setNth X 1 + setNth X 2 = setNth X 1 at hval
    omega
  · change setNth X 1 + setNth X 2 = setNth X 2 at hval
    omega

/-- No Ramsey ultrafilter `u` on `ℕ` is a multiplicative idempotent (`u * u = u`) under binary
ultrafilter extension. -/
theorem ultraExt_mul_ne_self {u : Ultrafilter ℕ} (hu : IsRamsey u) :
    ultraExt (fun xs : Fin 2 → ℕ ↦ xs 0 * xs 1) (fun _ ↦ u) ≠ u := by
  intro hEq
  obtain ⟨X, hXu, i, hproj⟩ :=
    (ultraExt_eq_self_iff_exists_proj hu (by omega) (fun xs : Fin 2 → ℕ ↦ xs 0 * xs 1)).mp hEq
  have hXinf : X.Infinite :=
    fun hfin ↦ (Ultrafilter.isFree_iff_notMem_of_finite u).mp hu.isFree X hfin hXu
  let x : Fin 2 → ℕ := ![setNth X 2, setNth X 3]
  have h23 : setNth X 2 < setNth X 3 := (setNth_lt_iff_lt hXinf).mpr (by omega)
  have hge2 : 2 ≤ setNth X 2 := by
    have h01 : setNth X 0 < setNth X 1 := (setNth_lt_iff_lt hXinf).mpr (by omega)
    have h12 : setNth X 1 < setNth X 2 := (setNth_lt_iff_lt hXinf).mpr (by omega)
    omega
  have hx_strict : StrictMono x := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | exact h23
  have hx_mem : ∀ j : Fin 2, x j ∈ X := fun j ↦ by
    fin_cases j
    · exact setNth_mem hXinf 2
    · exact setNth_mem hXinf 3
  have hval := hproj x hx_strict hx_mem
  have hgt : setNth X 3 < setNth X 2 * setNth X 3 := by
    have hmul : 2 * setNth X 3 ≤ setNth X 2 * setNth X 3 := Nat.mul_le_mul_right _ hge2
    omega
  fin_cases i
  · change setNth X 2 * setNth X 3 = setNth X 2 at hval
    omega
  · change setNth X 2 * setNth X 3 = setNth X 3 at hval
    omega

end FixedPointExtension

/-! ### 4. Consistency Under CH, Concrete Witnesses, and Negative Witnesses -/

section Witnesses

/-- Under the Continuum Hypothesis `Cardinal.ContinuumHypothesis`, there exists a Ramsey
ultrafilter on `ℕ`. -/
theorem exists_isRamsey_of_continuumHypothesis (hCH : Cardinal.ContinuumHypothesis) :
    ∃ u : Ultrafilter ℕ, IsRamsey u := by
  obtain ⟨u, hu⟩ :=
    Ultrafilter.exists_isSelective_of_continuum_eq_aleph_one
      (Cardinal.continuumHypothesis_iff.mp hCH)
  exact ⟨u, (isRamsey_iff_isSelective u).mpr hu⟩

/-- Concrete positive witness on any Ramsey ultrafilter `u`: the binary first projection extends
to `u` itself. -/
theorem ultraExt_fst_eq_self {u : Ultrafilter ℕ} (hu : IsRamsey u) :
    ultraExt (fun xs : Fin 2 → ℕ ↦ xs 0) (fun _ ↦ u) = u :=
  (ultraExt_eq_self_iff_exists_proj hu (by omega) (fun xs : Fin 2 → ℕ ↦ xs 0)).mpr
    ⟨Set.univ, Filter.univ_mem, 0, fun _ _ _ ↦ rfl⟩

/-- Concrete negative witness on any Ramsey ultrafilter `u`: the binary Cantor pairing map does
not extend to `u`. -/
theorem ultraExt_pair_ne_self {u : Ultrafilter ℕ} (hu : IsRamsey u) :
    ultraExt (fun xs : Fin 2 → ℕ ↦ Nat.pair (xs 0) (xs 1)) (fun _ ↦ u) ≠ u := by
  intro hEq
  have hinj : Function.Injective (fun xs : Fin 2 → ℕ ↦ Nat.pair (xs 0) (xs 1)) := by
    intro xs ys hpair
    have hxy := Nat.pair_eq_pair.mp hpair
    funext i
    fin_cases i
    · exact hxy.1
    · exact hxy.2
  have heqv := ultraPow_rudinKeislerEquiv_of_injective hinj u
  rw [hEq] at heqv
  exact (rudinKeislerLt_ultraPow hu.isFree (by omega : 2 ≤ 2)).not_rudinKeislerEquiv heqv

/-- Sharpness of the freeness assumption in `ramsey_tfae`: every principal ultrafilter `pure a`
satisfies the upward-constancy/selective-injectivity condition despite not being Ramsey. -/
theorem forall_selectivelyUpwardInj_or_const_pure (a : ℕ) :
    ∀ n ≥ 1, ∀ f : (Fin n → ℕ) → ℕ,
      ∃ X ∈ (pure a : Ultrafilter ℕ), IsSelectivelyUpwardInj n f X ∨ IsUpwardConst n f X :=
  fun _ _ f ↦ ⟨{a}, Ultrafilter.mem_pure.mpr rfl,
    Or.inr fun _ _ _ _ hx hy ↦ congrArg f (funext fun j ↦ (hx j).trans (hy j).symm)⟩

/-- Unconditional witness under standard Lean axioms: there exists a free ultrafilter on `ℕ`
failing the selective-injectivity/upward-constancy characterization of Ramsey ultrafilters. -/
theorem exists_isFree_and_not_forall_selectivelyUpwardInj_or_const :
    ∃ u : Ultrafilter ℕ, u.IsFree ∧
      ¬ ∀ n ≥ 1, ∀ f : (Fin n → ℕ) → ℕ,
        ∃ X ∈ u, IsSelectivelyUpwardInj n f X ∨ IsUpwardConst n f X := by
  obtain ⟨u, hu, hnR⟩ := exists_isFree_and_not_isRamsey
  exact ⟨u, hu, fun h ↦ hnR ((isRamsey_iff_forall_selectivelyUpwardInj_or_const hu).mpr h)⟩

/-- Unconditional witness under standard Lean axioms: there exists a free ultrafilter on `ℕ`
failing the arbitrary-partition canonicality characterization of Ramsey ultrafilters. -/
theorem exists_isFree_and_not_forall_isCanonical :
    ∃ u : Ultrafilter ℕ, u.IsFree ∧
      ¬ ∀ n ≥ 1, ∀ P : Set (Set (Finset ℕ)),
        IsPartition P (Finset.kSubsets Set.univ n) → ∃ X ∈ u, IsCanonical n P X := by
  obtain ⟨u, hu, hnR⟩ := exists_isFree_and_not_isRamsey
  exact ⟨u, hu, fun h ↦ hnR ((isRamsey_iff_forall_isCanonical hu).mpr h)⟩

/-- Unconditional witness under standard Lean axioms: there exists a free ultrafilter on `ℕ`
failing the ultrafilter-extension dichotomy characterization of Ramsey ultrafilters. -/
theorem exists_isFree_and_not_forall_ultraExt_principal_or_rkEquiv_ultraPow :
    ∃ u : Ultrafilter ℕ, u.IsFree ∧
      ¬ ∀ n ≥ 1, ∀ f : (Fin n → ℕ) → ℕ,
        (∃ c : ℕ, ultraExt f (fun _ ↦ u) = pure c) ∨
          ∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧
            (ultraExt f (fun _ ↦ u)).RudinKeislerEquiv (ultraPow u m) := by
  obtain ⟨u, hu, hnR⟩ := exists_isFree_and_not_isRamsey
  exact ⟨u, hu, fun h ↦
    hnR ((isRamsey_iff_forall_ultraExt_principal_or_rkEquiv_ultraPow hu).mpr h)⟩

end Witnesses

end Papers.arxiv_2203_10293
