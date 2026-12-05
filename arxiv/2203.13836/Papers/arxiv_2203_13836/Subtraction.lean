module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter G. Doyle, "Let's reinvent
   subtraction", arXiv:2203.13836, https://arxiv.org/abs/2203.13836. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.PFun
public import Papers.arxiv_2203_13836.Matchings

import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.SetTheory.Cardinal.Finite

/-!
# General Bijection Subtraction and Closure Laws

Formalizes Section 3 ("Subtraction") of Peter G. Doyle, *Let's reinvent subtraction*
(`arXiv:2203.13836`). Given bijections $f : A + C \equiv B + D$ and $g : C \equiv D$ with $D$
finite, the `while` loop defines a bijection $f \setminus g : A \equiv B$ satisfying
$f \setminus g \ll f$, the characterization $f \setminus (f \setminus g) = g \iff g \ll f$,
and the closure identity $f \setminus (f \setminus (f \setminus g)) = f \setminus g$.

## Main declarations

- `Papers.arxiv_2203_13836.subStep`, `Papers.arxiv_2203_13836.subPFun`: one step and the
  least-fixed-point partial function `B ⊕ D →. B` of the subtraction `while` loop.
- `Papers.arxiv_2203_13836.sdiff`, `Papers.arxiv_2203_13836.sdiffLeft`: general bijection
  subtraction $f \setminus g : A \simeq B$ (requiring only `[Finite D]`) and its left-summand
  companion (requiring `[Finite B]`).
- `Papers.arxiv_2203_13836.sdiff_eq_respectfulSdiff`: agreement with `respectfulSdiff` when
  $g \ll f$.
- `Papers.arxiv_2203_13836.respectsLeft_sdiff`: $f \setminus g \ll f$.
- `Papers.arxiv_2203_13836.respectfulSdiffLeft_sdiff_iff`,
  `Papers.arxiv_2203_13836.sdiffLeft_sdiff_iff`: characterization
  $f \setminus (f \setminus g) = g \iff g \ll f$.
- `Papers.arxiv_2203_13836.sdiff_sdiffLeft_sdiff`,
  `Papers.arxiv_2203_13836.sdiffLeft_sdiff_sdiffLeft_sdiff`: closure identities for 3-fold and
  4-fold iterated subtraction.

## Source correspondence

- `lrs.tex:243-267` (, Proposition: Subtraction): `subStep`, `subPFun`,
  `subPFun_inl`, `subPFun_inr`, `sdiff`, `sdiff_mem_subPFun`, `sdiff_symm`.
- `lrs.tex:275-284` (Proposition, respectful case): `sdiff_eq_respectfulSdiff`,
  `sdiff_apply_of_respects`.
- `lrs.tex:287-290` (, Proposition): `respectsLeft_sdiff`.
- `lrs.tex:313-321` (, Proposition): `respectfulSdiffLeft_sdiff_iff`,
  `sdiffLeft_sdiff_iff`.
- `lrs.tex:385-397` (, Proposition): `sdiff_sdiffLeft_sdiff`,
  `sdiffLeft_sdiff_sdiffLeft_sdiff` (and their variants without `[Finite B]`).

## Formalization Notes

None. Note that `f \ (f \ g)` subtracts a bijection `A ≃ B` from `f` on the left summands;
because `f \ g ≪ f`, `respectfulSdiffLeft f (sdiff f g)` is already well-defined without
requiring `A` or `B` to be finite, and agrees with `sdiffLeft f (sdiff f g)` when `[Finite B]`.
-/

public section

namespace Papers.arxiv_2203_13836

section SubtractionLoop

/-- One iteration of the subtraction `while` loop on `B ⊕ D`:
leave `Sum.inl b` fixed and step `Sum.inr d` to `f (Sum.inr (g.symm d))`. -/
@[expose] def subStep {A B C D : Type*} (f : A ⊕ C ≃ B ⊕ D) (g : C ≃ D) : B ⊕ D → B ⊕ D :=
  Sum.elim Sum.inl (fun d ↦ f (Sum.inr (g.symm d)))

/-- Definitional unfolding of `subStep`. -/
theorem subStep_def {A B C D : Type*} (f : A ⊕ C ≃ B ⊕ D) (g : C ≃ D) :
    subStep f g = Sum.elim Sum.inl (fun d ↦ f (Sum.inr (g.symm d))) := rfl

@[simp]
theorem subStep_inl {A B C D : Type*} (f : A ⊕ C ≃ B ⊕ D) (g : C ≃ D) (b : B) :
    subStep f g (Sum.inl b) = Sum.inl b := rfl

@[simp]
theorem subStep_inr {A B C D : Type*} (f : A ⊕ C ≃ B ⊕ D) (g : C ≃ D) (d : D) :
    subStep f g (Sum.inr d) = f (Sum.inr (g.symm d)) := rfl

@[simp]
theorem subStep_iterate_inl {A B C D : Type*} (f : A ⊕ C ≃ B ⊕ D) (g : C ≃ D)
    (n : ℕ) (b : B) : (subStep f g)^[n] (Sum.inl b) = Sum.inl b := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, subStep_inl]

private lemma subStep_iterate_unique {A B C D : Type*} (f : A ⊕ C ≃ B ⊕ D) (g : C ≃ D)
    {y : B ⊕ D} {n₁ n₂ : ℕ} {b₁ b₂ : B}
    (h₁ : (subStep f g)^[n₁] y = Sum.inl b₁)
    (h₂ : (subStep f g)^[n₂] y = Sum.inl b₂) : b₁ = b₂ := by
  wlog hle : n₁ ≤ n₂ with H
  · exact (H f g h₂ h₁ (le_of_not_ge hle)).symm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [add_comm, Function.iterate_add_apply, h₁, subStep_iterate_inl] at h₂
  exact Sum.inl.inj h₂

/-- Termination domain of the subtraction `while` loop starting at `y : B ⊕ D`. -/
@[expose] def subTerm {A B C D : Type*} (f : A ⊕ C ≃ B ⊕ D) (g : C ≃ D) (y : B ⊕ D) : Prop :=
  ∃ (n : ℕ) (b : B), (subStep f g)^[n] y = Sum.inl b

/-- Characterization of `subTerm`. -/
theorem subTerm_iff {A B C D : Type*} {f : A ⊕ C ≃ B ⊕ D} {g : C ≃ D} {y : B ⊕ D} :
    subTerm f g y ↔ ∃ (n : ℕ) (b : B), (subStep f g)^[n] y = Sum.inl b := Iff.rfl

@[simp]
theorem subTerm_inl {A B C D : Type*} (f : A ⊕ C ≃ B ⊕ D) (g : C ≃ D) (b : B) :
    subTerm f g (Sum.inl b) :=
  ⟨0, b, rfl⟩

@[simp]
theorem subTerm_inr_iff {A B C D : Type*} (f : A ⊕ C ≃ B ⊕ D) (g : C ≃ D) (d : D) :
    subTerm f g (Sum.inr d) ↔ subTerm f g (f (Sum.inr (g.symm d))) := by
  constructor
  · rintro ⟨n, b, hn⟩
    cases n with
    | zero => simp at hn
    | succ n =>
      rw [Function.iterate_succ_apply, subStep_inr] at hn
      exact ⟨n, b, hn⟩
  · rintro ⟨n, b, hn⟩
    exact ⟨n + 1, b, by rw [Function.iterate_succ_apply, subStep_inr]; exact hn⟩

private noncomputable def subTermVal {A B C D : Type*} (f : A ⊕ C ≃ B ⊕ D) (g : C ≃ D)
    (y : B ⊕ D) (hy : subTerm f g y) : B :=
  Classical.choose (Classical.choose_spec hy)

private lemma subStep_iterate_subTermVal {A B C D : Type*} (f : A ⊕ C ≃ B ⊕ D) (g : C ≃ D)
    (y : B ⊕ D) (hy : subTerm f g y) :
    (subStep f g)^[Classical.choose hy] y = Sum.inl (subTermVal f g y hy) :=
  Classical.choose_spec (Classical.choose_spec hy)

/-- Least-fixed-point partial function `B ⊕ D →. B` computing the `while` loop
`while y ∈ D do y := f (g⁻¹ y); return y`. -/
noncomputable def subPFun {A B C D : Type*} (f : A ⊕ C ≃ B ⊕ D) (g : C ≃ D) : B ⊕ D →. B :=
  fun y ↦ ⟨subTerm f g y, subTermVal f g y⟩

@[simp]
theorem mem_subPFun_iff {A B C D : Type*} {f : A ⊕ C ≃ B ⊕ D} {g : C ≃ D}
    {y : B ⊕ D} {b : B} :
    b ∈ subPFun f g y ↔ ∃ n : ℕ, (subStep f g)^[n] y = Sum.inl b := by
  unfold subPFun
  rw [Part.mem_mk_iff]
  constructor
  · rintro ⟨hy, rfl⟩
    exact ⟨Classical.choose hy, subStep_iterate_subTermVal f g y hy⟩
  · rintro ⟨n, hn⟩
    have hy : subTerm f g y := ⟨n, b, hn⟩
    exact ⟨hy, subStep_iterate_unique f g (subStep_iterate_subTermVal f g y hy) hn⟩

@[simp]
theorem subPFun_inl {A B C D : Type*} (f : A ⊕ C ≃ B ⊕ D) (g : C ≃ D) (b : B) :
    subPFun f g (Sum.inl b) = Part.some b := by
  ext b'
  simp [eq_comm]

@[simp]
theorem subPFun_inr {A B C D : Type*} (f : A ⊕ C ≃ B ⊕ D) (g : C ≃ D) (d : D) :
    subPFun f g (Sum.inr d) = subPFun f g (f (Sum.inr (g.symm d))) := by
  ext b
  simp only [mem_subPFun_iff]
  constructor
  · rintro ⟨n, hn⟩
    cases n with
    | zero => simp at hn
    | succ n =>
      rw [Function.iterate_succ_apply, subStep_inr] at hn
      exact ⟨n, hn⟩
  · rintro ⟨n, hn⟩
    exact ⟨n + 1, by rw [Function.iterate_succ_apply, subStep_inr]; exact hn⟩

private lemma subStep_trajectory_ne {A B C D : Type*} (f : A ⊕ C ≃ B ⊕ D) (g : C ≃ D)
    (a : A) {n : ℕ} (hn_inr : ∀ i ≤ n, ∃ d : D, (subStep f g)^[i] (f (Sum.inl a)) = Sum.inr d) :
    ∀ i j : ℕ, i < j → j ≤ n →
      (subStep f g)^[i] (f (Sum.inl a)) ≠ (subStep f g)^[j] (f (Sum.inl a)) := by
  intro i
  induction i with
  | zero =>
    intro j hij hjn heq
    cases j with
    | zero => exact absurd hij (Nat.not_lt_zero 0)
    | succ j =>
      obtain ⟨d, hd⟩ := hn_inr j (Nat.le_of_lt hjn)
      rw [Function.iterate_zero_apply, Function.iterate_succ_apply', hd, subStep_inr] at heq
      exact Sum.inl_ne_inr (f.injective heq)
  | succ i ih =>
    intro j hij hjn heq
    cases j with
    | zero => exact absurd hij (Nat.not_lt_zero _)
    | succ j =>
      obtain ⟨di, hdi⟩ := hn_inr i (Nat.le_of_lt (Nat.lt_trans (Nat.lt_succ_self i)
        (lt_of_lt_of_le hij hjn)))
      obtain ⟨dj, hdj⟩ := hn_inr j (Nat.le_of_lt hjn)
      rw [Function.iterate_succ_apply', hdi, subStep_inr] at heq
      rw [Function.iterate_succ_apply', hdj, subStep_inr] at heq
      have hdg := Sum.inr.inj (f.injective heq)
      have hd_eq : di = dj := g.symm.injective hdg
      exact ih j (Nat.succ_lt_succ_iff.mp hij) (Nat.le_of_lt hjn) (hdi.trans (hd_eq ▸ hdj.symm))

/-- When `D` is finite, iterating `subStep f g` starting from `f (Sum.inl a)` reaches `B`. -/
theorem subTerm_of_finite {A B C D : Type*} [Finite D] (f : A ⊕ C ≃ B ⊕ D) (g : C ≃ D)
    (a : A) : subTerm f g (f (Sum.inl a)) := by
  by_contra hnot
  let N := Nat.card D
  have h_all : ∀ i ≤ N, ∃ d : D, (subStep f g)^[i] (f (Sum.inl a)) = Sum.inr d := by
    intro i _
    cases h : (subStep f g)^[i] (f (Sum.inl a)) with
    | inl b => exact False.elim (hnot ⟨i, b, h⟩)
    | inr d => exact ⟨d, rfl⟩
  let seq : Fin (N + 1) → D := fun i ↦ Classical.choose (h_all i.1 (Nat.le_of_lt_succ i.2))
  have hinj : Function.Injective seq := by
    intro i j hij
    by_contra hne
    have hspec_i := Classical.choose_spec (h_all i.1 (Nat.le_of_lt_succ i.2))
    have hspec_j := Classical.choose_spec (h_all j.1 (Nat.le_of_lt_succ j.2))
    have hval : (subStep f g)^[i.1] (f (Sum.inl a)) =
        (subStep f g)^[j.1] (f (Sum.inl a)) :=
      hspec_i.trans ((congrArg Sum.inr hij).trans hspec_j.symm)
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · exact subStep_trajectory_ne f g a h_all i.1 j.1 hlt (Nat.le_of_lt_succ j.2) hval
    · exact subStep_trajectory_ne f g a h_all j.1 i.1 hlt (Nat.le_of_lt_succ i.2) hval.symm
  have hle := Nat.card_le_card_of_injective seq hinj
  rw [Nat.card_fin] at hle
  omega

private lemma subStep_reverse_lemma {A B C D : Type*} (f : A ⊕ C ≃ B ⊕ D) (g : C ≃ D) :
    ∀ (k : ℕ) (y : B ⊕ D) (b : B), (subStep f g)^[k] y = Sum.inl b →
      ∃ m : ℕ, (subStep f.symm g.symm)^[m] (f.symm (Sum.inl b)) = f.symm y := by
  intro k
  induction k with
  | zero =>
    intro y b hy
    rw [Function.iterate_zero_apply] at hy
    subst hy
    exact ⟨0, rfl⟩
  | succ k ih =>
    intro y b hy
    rw [Function.iterate_succ_apply] at hy
    cases y with
    | inl b' =>
      rw [subStep_inl, subStep_iterate_inl] at hy
      cases hy
      exact ⟨0, rfl⟩
    | inr d =>
      rw [subStep_inr] at hy
      obtain ⟨m, hm⟩ := ih (f (Sum.inr (g.symm d))) b hy
      rw [f.symm_apply_apply] at hm
      refine ⟨m + 1, ?_⟩
      rw [Function.iterate_succ_apply', hm, subStep_inr]
      simp

private noncomputable def sdiffFun {A B C D : Type*} [Finite D]
    (f : A ⊕ C ≃ B ⊕ D) (g : C ≃ D) (a : A) : B :=
  (subPFun f g (f (Sum.inl a))).get (subTerm_of_finite f g a)

private lemma sdiffFun_left_inv {A B C D : Type*} [Finite D]
    (f : A ⊕ C ≃ B ⊕ D) (g : C ≃ D) (a : A) :
    have : Finite C := Finite.of_equiv D g.symm
    sdiffFun f.symm g.symm (sdiffFun f g a) = a := by
  have : Finite C := Finite.of_equiv D g.symm
  set b := sdiffFun f g a
  have hb_mem : b ∈ subPFun f g (f (Sum.inl a)) := Part.get_mem (subTerm_of_finite f g a)
  obtain ⟨k, hk⟩ := mem_subPFun_iff.mp hb_mem
  obtain ⟨m, hm⟩ := subStep_reverse_lemma f g k (f (Sum.inl a)) b hk
  rw [f.symm_apply_apply] at hm
  have ha_mem : a ∈ subPFun f.symm g.symm (f.symm (Sum.inl b)) :=
    mem_subPFun_iff.mpr ⟨m, hm⟩
  exact (Part.mem_unique ha_mem (Part.get_mem (subTerm_of_finite f.symm g.symm b))).symm

/-- **General bijection subtraction** (`f \ g` in Proposition: Subtraction): given
`f : A ⊕ C ≃ B ⊕ D` and `g : C ≃ D` with `[Finite D]`, produces `A ≃ B` via the
`while` loop `subPFun`. -/
noncomputable def sdiff {A B C D : Type*} [Finite D]
    (f : A ⊕ C ≃ B ⊕ D) (g : C ≃ D) : A ≃ B where
  toFun := sdiffFun f g
  invFun := have : Finite C := Finite.of_equiv D g.symm; sdiffFun f.symm g.symm
  left_inv := sdiffFun_left_inv f g
  right_inv := have : Finite C := Finite.of_equiv D g.symm; sdiffFun_left_inv f.symm g.symm

/-- Propositional matching subtraction (`A + C ≡ B + D ∧ C ≡ D → A ≡ B` when `D` is finite). -/
theorem matching_sdiff {A B C D : Type*} [Finite D]
    (hf : Matching (A ⊕ C) (B ⊕ D)) (hg : Matching C D) : Matching A B :=
  let ⟨f⟩ := hf
  let ⟨g⟩ := hg
  ⟨sdiff f g⟩

/-- Left-summand general bijection subtraction (`f \ h` subtracting `h : A ≃ B` to yield
`C ≃ D`, assuming `[Finite B]`). -/
noncomputable def sdiffLeft {A B C D : Type*} [Finite B]
    (f : A ⊕ C ≃ B ⊕ D) (h : A ≃ B) : C ≃ D :=
  sdiff (swapSum f) h

/-- Definitional unfolding of `sdiffLeft`. -/
theorem sdiffLeft_def {A B C D : Type*} [Finite B]
    (f : A ⊕ C ≃ B ⊕ D) (h : A ≃ B) :
    sdiffLeft f h = sdiff (swapSum f) h := by
  unfold sdiffLeft
  rfl

/-- Characterization of `(sdiff f g) a` as the output of `subPFun f g (f (Sum.inl a))`. -/
theorem sdiff_mem_subPFun {A B C D : Type*} [Finite D]
    (f : A ⊕ C ≃ B ⊕ D) (g : C ≃ D) (a : A) :
    sdiff f g a ∈ subPFun f g (f (Sum.inl a)) :=
  Part.get_mem (subTerm_of_finite f g a)

/-- Equality characterization in `Part B`: `Part.some (sdiff f g a) = subPFun f g (f (Sum.inl a))`.
-/
theorem part_some_sdiff {A B C D : Type*} [Finite D]
    (f : A ⊕ C ≃ B ⊕ D) (g : C ≃ D) (a : A) :
    Part.some (sdiff f g a) = subPFun f g (f (Sum.inl a)) :=
  (Part.eq_some_iff.mpr (sdiff_mem_subPFun f g a)).symm

/-- Unfolding formula for `sdiff`: `sdiff f g a = b` iff `b ∈ subPFun f g (f (Sum.inl a))`. -/
theorem sdiff_eq_iff_mem_subPFun {A B C D : Type*} [Finite D]
    {f : A ⊕ C ≃ B ⊕ D} {g : C ≃ D} {a : A} {b : B} :
    sdiff f g a = b ↔ b ∈ subPFun f g (f (Sum.inl a)) := by
  constructor
  · rintro rfl; exact sdiff_mem_subPFun f g a
  · intro hb; exact Part.mem_unique (sdiff_mem_subPFun f g a) hb

/-- Direct case of `sdiff`: when `f (Sum.inl a) = Sum.inl b`, `sdiff f g a = b`. -/
@[simp]
theorem sdiff_apply_inl {A B C D : Type*} [Finite D]
    {f : A ⊕ C ≃ B ⊕ D} {g : C ≃ D} {a : A} {b : B} (h : f (Sum.inl a) = Sum.inl b) :
    sdiff f g a = b := by
  rw [sdiff_eq_iff_mem_subPFun, h, subPFun_inl]
  exact Part.mem_some b

/-- Step equation of `sdiff` when `f (Sum.inl a) = Sum.inr d`:
`sdiff f g a` equals the `subPFun` evaluation at `f (Sum.inr (g.symm d))`. -/
theorem sdiff_apply_inr_mem {A B C D : Type*} [Finite D]
    {f : A ⊕ C ≃ B ⊕ D} {g : C ≃ D} {a : A} {d : D} (h : f (Sum.inl a) = Sum.inr d) :
    sdiff f g a ∈ subPFun f g (f (Sum.inr (g.symm d))) := by
  have hm := sdiff_mem_subPFun f g a
  rwa [h, subPFun_inr] at hm

/-- The inverse of `sdiff f g` is `sdiff f.symm g.symm`. -/
theorem sdiff_symm {A B C D : Type*} [Finite D]
    (f : A ⊕ C ≃ B ⊕ D) (g : C ≃ D) :
    have : Finite C := Finite.of_equiv D g.symm
    (sdiff f g).symm = sdiff f.symm g.symm := by
  ext b
  rfl

end SubtractionLoop

section SubtractionLaws

/-- **Respectful case of general subtraction** (`lrs.tex:275-284`):
if `g ≪ f`, then `sdiff f g = respectfulSdiff f g hg`. -/
theorem sdiff_eq_respectfulSdiff {A B C D : Type*} [Finite D]
    {f : A ⊕ C ≃ B ⊕ D} {g : C ≃ D} (hg : Respects f g) :
    sdiff f g = respectfulSdiff f g hg := by
  ext a
  cases hfa : f (Sum.inl a) with
  | inl b =>
    rw [sdiff_apply_inl hfa, respectfulSdiff_apply_inl hg hfa]
  | inr d =>
    have hmem := sdiff_apply_inr_mem (g := g) hfa
    have hres := respectfulSdiff_apply_inr hg hfa
    rw [← hres, subPFun_inl, Part.mem_some_iff] at hmem
    exact hmem

/-- Pointwise formula in the respectful case (`lrs.tex:279-280`). -/
theorem sdiff_apply_of_respects {A B C D : Type*} [Finite D]
    {f : A ⊕ C ≃ B ⊕ D} {g : C ≃ D} (hg : Respects f g) (a : A) :
    Sum.inl (sdiff f g a) =
      match f (Sum.inl a) with
      | Sum.inl b => Sum.inl b
      | Sum.inr d => f (Sum.inr (g.symm d)) := by
  rw [sdiff_eq_respectfulSdiff hg]
  cases hfa : f (Sum.inl a) with
  | inl b => simp [respectfulSdiff_apply_inl hg hfa]
  | inr d => exact respectfulSdiff_apply_inr hg hfa

/-- **Proposition 2** (, `lrs.tex:287-290`): `f \ g ≪ f`. -/
theorem respectsLeft_sdiff {A B C D : Type*} [Finite D]
    (f : A ⊕ C ≃ B ⊕ D) (g : C ≃ D) : RespectsLeft f (sdiff f g) := by
  rw [respectsLeft_iff]
  intro a b hab
  exact sdiff_apply_inl hab

/-- Left-subtraction agreement with respectful subtraction when `h ≪ f`. -/
theorem sdiffLeft_eq_respectfulSdiffLeft {A B C D : Type*} [Finite B]
    {f : A ⊕ C ≃ B ⊕ D} {h : A ≃ B} (hh : RespectsLeft f h) :
    sdiffLeft f h = respectfulSdiffLeft f h hh := by
  rw [sdiffLeft_def, respectfulSdiffLeft_def]
  exact sdiff_eq_respectfulSdiff hh

/-- **Proposition 3** (, `lrs.tex:313-321`, general `A, B` version):
because `f \ g ≪ f`, subtracting `f \ g` from `f` yields `g` if and only if `g ≪ f`. -/
theorem respectfulSdiffLeft_sdiff_iff {A B C D : Type*} [Finite D]
    (f : A ⊕ C ≃ B ⊕ D) (g : C ≃ D) :
    respectfulSdiffLeft f (sdiff f g) (respectsLeft_sdiff f g) = g ↔ Respects f g := by
  constructor
  · intro heq
    have hresp : Respects f (respectfulSdiffLeft f (sdiff f g) (respectsLeft_sdiff f g)) := by
      have hL := respectsLeft_respectfulSdiff (swapSum f) (sdiff f g) (respectsLeft_sdiff f g)
      rw [respectsLeft_def, swapSum_swapSum, ← respectfulSdiffLeft_def] at hL
      exact hL
    rwa [heq] at hresp
  · intro hg
    have hsub : sdiff f g = respectfulSdiff f g hg := sdiff_eq_respectfulSdiff hg
    have h1 := respectfulSdiffLeft_respectfulSdiff f g hg
    ext c
    have h2 : respectfulSdiffLeft f (sdiff f g) (respectsLeft_sdiff f g) c =
        respectfulSdiffLeft f (respectfulSdiff f g hg) (respectsLeft_respectfulSdiff f g hg) c := by
      cases hfc : f (Sum.inr c) with
      | inr d => simp [hfc]
      | inl b =>
        have ha1 := respectfulSdiffLeft_apply_inl (respectsLeft_sdiff f g) hfc
        have ha2 := respectfulSdiffLeft_apply_inl (respectsLeft_respectfulSdiff f g hg) hfc
        have hsym : (sdiff f g).symm b = (respectfulSdiff f g hg).symm b := by rw [hsub]
        rw [hsym] at ha1
        exact Sum.inr.inj (ha1.trans ha2.symm)
    rw [h2, h1]

/-- **Proposition 3** (, `lrs.tex:313-321`, finite `B` version):
`f \ (f \ g) = g ↔ g ≪ f`. -/
theorem sdiffLeft_sdiff_iff {A B C D : Type*} [Finite B] [Finite D]
    (f : A ⊕ C ≃ B ⊕ D) (g : C ≃ D) :
    sdiffLeft f (sdiff f g) = g ↔ Respects f g := by
  rw [sdiffLeft_eq_respectfulSdiffLeft (respectsLeft_sdiff f g)]
  exact respectfulSdiffLeft_sdiff_iff f g

/-- **Proposition 4** (, `lrs.tex:385-397`, 3-fold closure without `[Finite B]`):
`f \ (f \ (f \ g)) = f \ g`. -/
theorem sdiff_respectfulSdiffLeft_sdiff {A B C D : Type*} [Finite D]
    (f : A ⊕ C ≃ B ⊕ D) (g : C ≃ D) :
    sdiff f (respectfulSdiffLeft f (sdiff f g) (respectsLeft_sdiff f g)) = sdiff f g := by
  rw [respectfulSdiffLeft_def]
  have h1 : Respects (swapSum f) (sdiff f g) := respectsLeft_sdiff f g
  have hL := respectfulSdiffLeft_respectfulSdiff (swapSum f) (sdiff f g) h1
  rw [respectfulSdiffLeft_def] at hL
  have hresp2 : Respects (swapSum (swapSum f))
      (respectfulSdiff (swapSum f) (sdiff f g) h1) :=
    respectsLeft_respectfulSdiff (swapSum f) (sdiff f g) h1
  have hresp : Respects f (respectfulSdiff (swapSum f) (sdiff f g) h1) := by
    simpa [swapSum_swapSum] using hresp2
  rw [sdiff_eq_respectfulSdiff hresp]
  ext a
  have hk : respectfulSdiff (swapSum (swapSum f))
      (respectfulSdiff (swapSum f) (sdiff f g) h1) hresp2 a = sdiff f g a :=
    congrArg (fun k : A ≃ B ↦ k a) hL
  rw [← hk]
  cases hfa : f (Sum.inl a) with
  | inl b =>
    have hfa2 : swapSum (swapSum f) (Sum.inl a) = Sum.inl b := by
      simpa [swapSum_swapSum] using hfa
    rw [respectfulSdiff_apply_inl hresp hfa, respectfulSdiff_apply_inl hresp2 hfa2]
  | inr d =>
    have hfa2 : swapSum (swapSum f) (Sum.inl a) = Sum.inr d := by
      simpa [swapSum_swapSum] using hfa
    have ha_l := respectfulSdiff_apply_inr hresp hfa
    have ha_r := respectfulSdiff_apply_inr hresp2 hfa2
    have hsw : swapSum (swapSum f)
        (Sum.inr ((respectfulSdiff (swapSum f) (sdiff f g) h1).symm d)) =
        f (Sum.inr ((respectfulSdiff (swapSum f) (sdiff f g) h1).symm d)) := by
      rw [swapSum_swapSum]
    rw [hsw] at ha_r
    exact Sum.inl.inj (ha_l.trans ha_r.symm)

/-- **Proposition 4** (, `lrs.tex:391-394`, 4-fold closure without `[Finite B]`):
`f \ (f \ (f \ (f \ g))) = f \ (f \ g)`. -/
theorem respectfulSdiffLeft_sdiff_respectfulSdiffLeft_sdiff {A B C D : Type*} [Finite D]
    (f : A ⊕ C ≃ B ⊕ D) (g : C ≃ D) :
    let h1 := respectfulSdiffLeft f (sdiff f g) (respectsLeft_sdiff f g)
    respectfulSdiffLeft f (sdiff f h1) (respectsLeft_sdiff f h1) = h1 := by
  intro h1
  have heq : sdiff f h1 = sdiff f g := sdiff_respectfulSdiffLeft_sdiff f g
  ext c
  cases hfc : f (Sum.inr c) with
  | inr d => simp [h1, hfc]
  | inl b =>
    have ha1 := respectfulSdiffLeft_apply_inl (respectsLeft_sdiff f h1) hfc
    have ha2 := respectfulSdiffLeft_apply_inl (respectsLeft_sdiff f g) hfc
    have hsym : (sdiff f h1).symm b = (sdiff f g).symm b := by rw [heq]
    rw [hsym] at ha1
    exact Sum.inr.inj (ha1.trans ha2.symm)

/-- **Proposition 4** (, `lrs.tex:385-397`, 3-fold closure):
`f \ (f \ (f \ g)) = f \ g`. -/
theorem sdiff_sdiffLeft_sdiff {A B C D : Type*} [Finite B] [Finite D]
    (f : A ⊕ C ≃ B ⊕ D) (g : C ≃ D) :
    sdiff f (sdiffLeft f (sdiff f g)) = sdiff f g := by
  rw [sdiffLeft_eq_respectfulSdiffLeft (respectsLeft_sdiff f g)]
  exact sdiff_respectfulSdiffLeft_sdiff f g

/-- **Proposition 4** (, `lrs.tex:391-394`, 4-fold closure):
`f \ (f \ (f \ (f \ g))) = f \ (f \ g)`. -/
theorem sdiffLeft_sdiff_sdiffLeft_sdiff {A B C D : Type*} [Finite B] [Finite D]
    (f : A ⊕ C ≃ B ⊕ D) (g : C ≃ D) :
    sdiffLeft f (sdiff f (sdiffLeft f (sdiff f g))) = sdiffLeft f (sdiff f g) := by
  rw [sdiff_sdiffLeft_sdiff f g]

end SubtractionLaws

section Witness

/-- Non-respectful subtraction witness on `Fin 2`:
here `g` does not respect `f`, so `f \ (f \ g) ≠ g` while `f \ (f \ (f \ g)) = f \ g`. -/
example :
    let f : Fin 2 ⊕ Fin 2 ≃ Fin 2 ⊕ Fin 2 := Equiv.refl _
    let g : Fin 2 ≃ Fin 2 := Equiv.swap (0 : Fin 2) 1
    ¬ Respects f g ∧ sdiffLeft f (sdiff f g) ≠ g ∧
      sdiff f (sdiffLeft f (sdiff f g)) = sdiff f g := by
  intro f g
  have hnr : ¬ Respects f g := by
    intro h
    have h0 : f (Sum.inr (0 : Fin 2)) = Sum.inr 0 := rfl
    have hg0 := h 0 0 h0
    simp [g] at hg0
  have hne : sdiffLeft f (sdiff f g) ≠ g := by
    intro heq
    exact hnr ((sdiffLeft_sdiff_iff f g).mp heq)
  exact ⟨hnr, hne, sdiff_sdiffLeft_sdiff f g⟩

end Witness

end Papers.arxiv_2203_13836
