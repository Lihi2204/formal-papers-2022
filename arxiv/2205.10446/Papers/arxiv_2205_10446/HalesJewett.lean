module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sławomir Solecki, "Finite Ramsey Theory
   through Category Theory", arXiv:2205.10446, https://arxiv.org/abs/2205.10446. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_10446.Basic
public import Papers.arxiv_2205_10446.Products
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Pi

/-!
# The Hales–Jewett Category and Theorem

This module formalizes the Hales–Jewett category `HJ_{k₀}`, its endofunctor `∂_{k₀}`, the modeling
proof that `∂_{k₀}` fulfills condition (P), propagation of condition (P) to all iterates of
`∂_{k₀}`, and the deduction of the Hales–Jewett theorem, from Sławomir Solecki, *Finite Ramsey
theory through category theory* (`arXiv:2205.10446v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2205.10446».divdotOne`, `Papers.«arxiv-2205.10446».concatIntervalFun`,
  `Papers.«arxiv-2205.10446».concatNegPosFun`: modified truncated subtraction and disjoint-interval
  concatenation (`h^\frown h'`).
- `Papers.«arxiv-2205.10446».HJSurj`, `Papers.«arxiv-2205.10446».CatHJ`,
  `Papers.«arxiv-2205.10446».CatHJ.idSurjObj`, `Papers.«arxiv-2205.10446».SurjToNatHom`,
  `Papers.«arxiv-2205.10446».NatToNatHom`, `Papers.«arxiv-2205.10446».CatHJHom`: objects, morphisms,
  and category structure of `HJ_{k₀}`.
- `Papers.«arxiv-2205.10446».partialHJ`, `Papers.«arxiv-2205.10446».not_isFrank_partialHJ_of_pos`,
  `Papers.«arxiv-2205.10446».isFrank_partialHJ_zero`,
  `Papers.«arxiv-2205.10446».isFrank_partialHJ_iff`,
  `Papers.«arxiv-2205.10446».partialHJ_frank_at_natObj`,
  `Papers.«arxiv-2205.10446».partialHJ_frank_at_nonempty_hom`: endofunctor `∂_{k₀}` and its exact
  frankness characterization and natural-target frankness.
- `Papers.«arxiv-2205.10446».isModeledBy_partialHJ_finSuppProd_partialP`,
  `Papers.«arxiv-2205.10446».fulfillsP_partialHJ`,
  `Papers.«arxiv-2205.10446».fulfillsP_iter_partialHJ`: modeling of `∂_{k₀}` by `⨂_ℕ ∂_P` and
  condition (P) for `∂_{k₀}` and all its iterates.
- `Papers.«arxiv-2205.10446».encard_functorHomImage_iter_partialHJ_idSurjObj_eq_one`,
  `Papers.«arxiv-2205.10446».ramseyDegreePair_idSurjObj_natObj_eq_one`,
  `Papers.«arxiv-2205.10446».hales_jewett`: Ramsey degree `rd(id_k, l) = 1` and the Hales–Jewett
  theorem.

## Source correspondence

- Section 3.4 (`main.tex:978–1040`): `divdotOne`, `concatIntervalFun`, `concatNegPosFun`,
  `HJSurj`, `CatHJ`, `CatHJ.idSurjObj`, `SurjToNatHom`, `NatToNatHom`, `CatHJHom`, `partialHJ`.
- Section 3.4, Lemma 16 (`\label{L:hjt}`, `main.tex:1043–1157`):
  `not_isFrank_partialHJ_of_pos`, `isFrank_partialHJ_zero`, `isFrank_partialHJ_iff`,
  `partialHJ_frank_at_natObj`, `partialHJ_frank_at_nonempty_hom`,
  `isModeledBy_partialHJ_finSuppProd_partialP`, `fulfillsP_partialHJ`.
- Section 3.4, Corollary 17 (`\label{C:hj}`, `main.tex:1161–1178`):
  `fulfillsP_iter_partialHJ`, `encard_functorHomImage_iter_partialHJ_idSurjObj_eq_one`,
  `ramseyDegreePair_idSurjObj_natObj_eq_one`, `hales_jewett`.
-/

@[expose] public section

namespace Papers.arxiv_2205_10446

open CategoryTheory

/-! ### 1. Modified Truncated Subtraction and Disjoint-Interval Concatenation -/

section ConcatAndDivdot

/-- Modified truncated subtraction `n \divdot 1 = max(n - 1, 1)` clamping below at `1`. -/
def divdotOne (n : ℕ) : ℕ := max (n - 1) 1

lemma divdotOne_def (n : ℕ) : divdotOne n = max (n - 1) 1 := rfl

@[simp, grind =]
lemma divdotOne_zero : divdotOne 0 = 1 := rfl

@[simp, grind =]
lemma divdotOne_one : divdotOne 1 = 1 := rfl

@[simp]
lemma divdotOne_add_one_of_pos {n : ℕ} (hn : 1 ≤ n) : divdotOne (n + 1) = n := by
  simp [divdotOne, hn]

lemma one_le_divdotOne (n : ℕ) : 1 ≤ divdotOne n := le_max_right _ _

lemma divdotOne_le_self {n : ℕ} (hn : 1 ≤ n) : divdotOne n ≤ n := by simp only [divdotOne]; omega

lemma divdotOne_eq_sub_one_of_two_le {n : ℕ} (hn : 2 ≤ n) : divdotOne n = n - 1 := by
  simp only [divdotOne]; omega

lemma iterate_divdotOne_of_one_le {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    divdotOne^[n] m = max (m - n) 1 := by
  induction n with
  | zero => simp; omega
  | succ n ih => rw [Function.iterate_succ_apply', ih]; simp only [divdotOne]; omega

/-- Concatenation `h₁^\frown h₂` of two functions defined on integer intervals `intInterval a₁ b₁`
and `intInterval a₂ b₂` onto their union `intInterval a₁ b₁ ∪ intInterval a₂ b₂`. When the two
intervals are disjoint, it restricts to `h₁` on `intInterval a₁ b₁` and `h₂` on
`intInterval a₂ b₂`. -/
def concatIntervalFun {α : Type*} {a₁ b₁ a₂ b₂ : ℤ}
    (h₁ : intInterval a₁ b₁ → α) (h₂ : intInterval a₂ b₂ → α)
    (x : ↥(intInterval a₁ b₁ ∪ intInterval a₂ b₂)) : α :=
  if hx₁ : a₁ ≤ x.1 ∧ x.1 ≤ b₁ then
    h₁ ⟨x.1, mem_intInterval.mpr hx₁⟩
  else
    h₂ ⟨x.1, x.2.resolve_left (fun hm ↦ hx₁ (mem_intInterval.mp hm))⟩

lemma concatIntervalFun_def {α : Type*} {a₁ b₁ a₂ b₂ : ℤ}
    (h₁ : intInterval a₁ b₁ → α) (h₂ : intInterval a₂ b₂ → α)
    (x : ↥(intInterval a₁ b₁ ∪ intInterval a₂ b₂)) :
    concatIntervalFun h₁ h₂ x =
      if hx₁ : a₁ ≤ x.1 ∧ x.1 ≤ b₁ then
        h₁ ⟨x.1, mem_intInterval.mpr hx₁⟩
      else
        h₂ ⟨x.1, x.2.resolve_left (fun hm ↦ hx₁ (mem_intInterval.mp hm))⟩ := rfl

@[simp, grind =]
lemma concatIntervalFun_apply_left {α : Type*} {a₁ b₁ a₂ b₂ : ℤ}
    (h₁ : intInterval a₁ b₁ → α) (h₂ : intInterval a₂ b₂ → α)
    (x : ↥(intInterval a₁ b₁ ∪ intInterval a₂ b₂)) (hx : x.1 ∈ intInterval a₁ b₁) :
    concatIntervalFun h₁ h₂ x = h₁ ⟨x.1, hx⟩ := by
  simp [concatIntervalFun, mem_intInterval.mp hx]

@[simp]
lemma concatIntervalFun_apply_right {α : Type*} {a₁ b₁ a₂ b₂ : ℤ}
    (hdisj : Disjoint (intInterval a₁ b₁) (intInterval a₂ b₂))
    (h₁ : intInterval a₁ b₁ → α) (h₂ : intInterval a₂ b₂ → α)
    (x : ↥(intInterval a₁ b₁ ∪ intInterval a₂ b₂)) (hx : x.1 ∈ intInterval a₂ b₂) :
    concatIntervalFun h₁ h₂ x = h₂ ⟨x.1, hx⟩ := by
  have hnot : ¬ (a₁ ≤ x.1 ∧ x.1 ≤ b₁) := fun hx₁ ↦
    Disjoint.notMem_of_mem_right hdisj hx (mem_intInterval.mpr hx₁)
  simp [concatIntervalFun, hnot]

/-- Disjointness of `[-k₀, 0]` and `[l] = [1, l]`. -/
lemma disjoint_intInterval_neg_natInterval (k₀ l : ℕ) :
    Disjoint (intInterval (-(k₀ : ℤ)) 0) (natInterval l) := by
  rw [Set.disjoint_iff]
  intro z ⟨hz₁, hz₂⟩; rw [mem_intInterval] at hz₁; rw [mem_natInterval] at hz₂; omega

/-- Partition identity `[-k₀, 0] ∪ [l] = [-k₀, l]` for all `k₀, l : ℕ`. -/
lemma intInterval_neg_union_natInterval (k₀ l : ℕ) :
    intInterval (-(k₀ : ℤ)) 0 ∪ natInterval l = intInterval (-(k₀ : ℤ)) (l : ℤ) := by
  ext z; simp only [Set.mem_union, mem_intInterval, mem_natInterval]; omega

/-- Concatenation `h₁^\frown h₂ : [-k₀, l] → α` of `h₁ : [-k₀, 0] → α` and `h₂ : [l] → α` along
the disjoint decomposition `[-k₀, l] = [-k₀, 0] ∪ [l]`. -/
def concatNegPosFun {α : Type*} {k₀ l : ℕ}
    (h₁ : intInterval (-(k₀ : ℤ)) 0 → α) (h₂ : natInterval l → α)
    (x : intInterval (-(k₀ : ℤ)) (l : ℤ)) : α :=
  concatIntervalFun h₁ h₂ ⟨x.1, by
    rw [← natInterval_eq_intInterval, intInterval_neg_union_natInterval]; exact x.2⟩

lemma concatNegPosFun_def {α : Type*} {k₀ l : ℕ}
    (h₁ : intInterval (-(k₀ : ℤ)) 0 → α) (h₂ : natInterval l → α)
    (x : intInterval (-(k₀ : ℤ)) (l : ℤ)) :
    concatNegPosFun h₁ h₂ x =
      if hx : x.1 ≤ 0 then h₁ ⟨x.1, ⟨x.2.1, hx⟩⟩ else h₂ ⟨x.1, ⟨by omega, x.2.2⟩⟩ := by
  dsimp only [concatNegPosFun, concatIntervalFun]
  have := x.2.1; split_ifs <;> first | rfl | omega

@[simp, grind =]
lemma concatNegPosFun_apply_nonpos {α : Type*} {k₀ l : ℕ}
    (h₁ : intInterval (-(k₀ : ℤ)) 0 → α) (h₂ : natInterval l → α)
    (x : intInterval (-(k₀ : ℤ)) (l : ℤ)) (hx : x.1 ≤ 0) :
    concatNegPosFun h₁ h₂ x = h₁ ⟨x.1, ⟨x.2.1, hx⟩⟩ := by
  rw [concatNegPosFun_def]; simp [hx]

@[simp, grind =]
lemma concatNegPosFun_apply_pos {α : Type*} {k₀ l : ℕ}
    (h₁ : intInterval (-(k₀ : ℤ)) 0 → α) (h₂ : natInterval l → α)
    (x : intInterval (-(k₀ : ℤ)) (l : ℤ)) (hx : 1 ≤ x.1) :
    concatNegPosFun h₁ h₂ x = h₂ ⟨x.1, ⟨hx, x.2.2⟩⟩ := by
  rw [concatNegPosFun_def]; simp [show ¬ x.1 ≤ 0 by omega]

end ConcatAndDivdot

/-! ### 2. The Category `HJ_{k₀}` (`CatHJ k₀`) -/

section CategoryHJ

/-- Surjection object `v : [-k₀, 0] → [k]` (`k ∈ ℕ`) of the Hales–Jewett category `HJ_{k₀}`,
represented by its underlying map `toFun : intInterval (-(k₀ : ℤ)) 0 → ℤ` whose range equals
`natInterval k` for some (necessarily unique) `k : ℕ`. -/
@[ext]
structure HJSurj (k₀ : ℕ) where
  /-- Underlying integer-valued map on `[-k₀, 0]`. -/
  toFun : intInterval (-(k₀ : ℤ)) 0 → ℤ
  /-- Surjectivity onto `[k] = natInterval k` for some `k : ℕ`. -/
  exists_range_eq : ∃ k : ℕ, Set.range toFun = natInterval k

instance instCoeFunHJSurj (k₀ : ℕ) : CoeFun (HJSurj k₀) (fun _ ↦ intInterval (-(k₀ : ℤ)) 0 → ℤ) :=
  ⟨HJSurj.toFun⟩

private lemma natInterval_injective : Function.Injective natInterval := fun k₁ k₂ h ↦ by
  have henc := congr_arg Set.encard h
  rw [encard_natInterval, encard_natInterval] at henc
  exact ENat.natCast_inj.mp henc

/-- Unique natural number `k` (`= max(im(v))`) such that `Set.range v.toFun = natInterval k`,
computed as the cardinality of the image of `[-k₀, 0]` under `v`. -/
def HJSurj.codomain {k₀ : ℕ} (v : HJSurj k₀) : ℕ :=
  ((finsetIntInterval (-(k₀ : ℤ)) 0).attach.image
    (fun x ↦ v.toFun ⟨x.1, mem_finsetIntInterval.mp x.2⟩)).card

/-- The range of `v : HJSurj k₀` equals `natInterval v.codomain`. -/
theorem HJSurj.range_eq {k₀ : ℕ} (v : HJSurj k₀) :
    Set.range v.toFun = natInterval v.codomain := by
  obtain ⟨k, hk⟩ := v.exists_range_eq
  suffices v.codomain = k by rw [this, hk]
  have himg : (finsetIntInterval (-(k₀ : ℤ)) 0).attach.image
      (fun x ↦ v.toFun ⟨x.1, mem_finsetIntInterval.mp x.2⟩) = finsetNatInterval k := by
    ext y
    simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
      mem_finsetIntInterval, mem_finsetNatInterval]
    rw [← mem_natInterval, ← hk]
    exact ⟨fun ⟨a, ha, hya⟩ ↦ ⟨⟨a, ha⟩, hya⟩, fun ⟨⟨a, ha⟩, hya⟩ ↦ ⟨a, ha, hya⟩⟩
  rw [HJSurj.codomain, himg, card_finsetNatInterval]

/-- Characterization of `v.codomain` by the image equation `Set.range v.toFun = natInterval k`. -/
theorem HJSurj.codomain_eq_iff {k₀ : ℕ} {v : HJSurj k₀} {k : ℕ} :
    v.codomain = k ↔ Set.range v.toFun = natInterval k :=
  ⟨fun h ↦ h ▸ v.range_eq, fun h ↦ natInterval_injective (v.range_eq.symm.trans h)⟩

/-- Every `v : HJSurj k₀` has `1 ≤ v.codomain` since `0 ∈ [-k₀, 0]`. -/
theorem HJSurj.one_le_codomain {k₀ : ℕ} (v : HJSurj k₀) : 1 ≤ v.codomain := by
  rw [← natInterval_nonempty_iff, ← v.range_eq]
  exact ⟨v.toFun ⟨0, ⟨by omega, le_rfl⟩⟩, ⟨0, ⟨by omega, le_rfl⟩⟩, rfl⟩

/-- Every `v : HJSurj k₀` has `v.codomain ≤ k₀ + 1` since `|[-k₀, 0]| = k₀ + 1`. -/
theorem HJSurj.codomain_le_succ {k₀ : ℕ} (v : HJSurj k₀) : v.codomain ≤ k₀ + 1 := by
  have hle : v.codomain ≤ (finsetIntInterval (-(k₀ : ℤ)) 0).attach.card := Finset.card_image_le
  rw [finsetIntInterval_def] at hle
  simp only [Finset.card_attach, Int.card_Icc] at hle; omega

lemma HJSurj.mem_natInterval_codomain {k₀ : ℕ} (v : HJSurj k₀)
    (x : intInterval (-(k₀ : ℤ)) 0) : v.toFun x ∈ natInterval v.codomain :=
  v.range_eq ▸ ⟨x, rfl⟩

lemma HJSurj.exists_apply_eq {k₀ : ℕ} (v : HJSurj k₀) {y : ℤ}
    (hy : y ∈ natInterval v.codomain) : ∃ x : intInterval (-(k₀ : ℤ)) 0, v.toFun x = y := by
  rwa [← v.range_eq] at hy

/-- `v.codomain` is the greatest element `max(im(v))` of `Set.range v.toFun`. -/
theorem HJSurj.isGreatest_codomain {k₀ : ℕ} (v : HJSurj k₀) :
    IsGreatest (Set.range v.toFun) (v.codomain : ℤ) := by
  rw [v.range_eq]; exact ⟨⟨by have := v.one_le_codomain; omega, le_rfl⟩, fun _ hz ↦ hz.2⟩

private lemma clamp_range_eq {k₀ : ℕ} (v : HJSurj k₀) :
    Set.range (fun x : intInterval (-(k₀ : ℤ)) 0 ↦ min (v.toFun x) (divdotOne v.codomain : ℤ)) =
      natInterval (divdotOne v.codomain) := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩; dsimp only
    have hx := mem_natInterval.mp (v.mem_natInterval_codomain x)
    have h1 := one_le_divdotOne v.codomain
    rw [mem_natInterval]; omega
  · intro y hy
    obtain ⟨x, rfl⟩ := v.exists_apply_eq
      ⟨hy.1, hy.2.trans (Nat.cast_le.mpr (divdotOne_le_self v.one_le_codomain))⟩
    exact ⟨x, min_eq_left hy.2⟩

/-- Clamped surjection `min(v, max(im(v)) \divdot 1)` representing the object action of `∂_{k₀}`
on `v : HJSurj k₀`. -/
def HJSurj.clamp {k₀ : ℕ} (v : HJSurj k₀) : HJSurj k₀ where
  toFun x := min (v.toFun x) (divdotOne v.codomain : ℤ)
  exists_range_eq := by exact ⟨divdotOne v.codomain, clamp_range_eq v⟩

@[simp, grind =]
lemma HJSurj.clamp_toFun {k₀ : ℕ} (v : HJSurj k₀) (x : intInterval (-(k₀ : ℤ)) 0) :
    v.clamp.toFun x = min (v.toFun x) (divdotOne v.codomain : ℤ) := rfl

@[simp, grind =]
lemma HJSurj.clamp_codomain {k₀ : ℕ} (v : HJSurj k₀) :
    v.clamp.codomain = divdotOne v.codomain :=
  HJSurj.codomain_eq_iff.mpr (clamp_range_eq v)

private lemma idHJSurj_range_eq (k : ℕ) :
    Set.range (fun x : intInterval (-(k : ℤ)) 0 ↦ x.1 + (k : ℤ) + 1) = natInterval (k + 1) := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩; dsimp only
    have hx := mem_intInterval.mp x.2; rw [mem_natInterval]; push_cast; omega
  · intro y hy; rw [mem_natInterval] at hy; push_cast at hy
    exact ⟨⟨y - (k : ℤ) - 1, by rw [mem_intInterval]; omega⟩, by dsimp only; omega⟩

/-- Canonical order-preserving bijection `[-k, 0] → [k + 1]` sending `i ↦ i + k + 1`. -/
def idHJSurj (k : ℕ) : HJSurj k where
  toFun x := x.1 + (k : ℤ) + 1
  exists_range_eq := by exact ⟨k + 1, idHJSurj_range_eq k⟩

@[simp, grind =]
lemma idHJSurj_toFun (k : ℕ) (x : intInterval (-(k : ℤ)) 0) :
    (idHJSurj k).toFun x = x.1 + (k : ℤ) + 1 := rfl

@[simp, grind =]
lemma idHJSurj_codomain (k : ℕ) : (idHJSurj k).codomain = k + 1 :=
  HJSurj.codomain_eq_iff.mpr (idHJSurj_range_eq k)

/-- Objects of the Hales–Jewett category `HJ_{k₀}`: natural numbers `l ∈ ℕ` and surjections
`v : [-k₀, 0] → [k]` (`k ∈ ℕ`). -/
inductive CatHJ (k₀ : ℕ) : Type
  /-- Natural-number object `l ∈ ℕ`. -/
  | natObj (l : ℕ) : CatHJ k₀
  /-- Surjection object `v : [-k₀, 0] → [k]`. -/
  | surjObj (v : HJSurj k₀) : CatHJ k₀

/-- Canonical bijection object `id_k` in `CatHJ k` representing
`i ↦ i + k + 1 : [-k, 0] → [k + 1]`. -/
def CatHJ.idSurjObj (k : ℕ) : CatHJ k := CatHJ.surjObj (idHJSurj k)

lemma CatHJ.idSurjObj_def (k : ℕ) : CatHJ.idSurjObj k = CatHJ.surjObj (idHJSurj k) := rfl

instance instInhabitedCatHJ (k₀ : ℕ) : Inhabited (CatHJ k₀) := ⟨CatHJ.natObj 0⟩

/-- Morphism `f : v ⟶ l` in `CatHJ k₀`: a function `f : [l] → im(v)`. -/
@[ext]
structure SurjToNatHom {k₀ : ℕ} (v : HJSurj k₀) (l : ℕ) where
  /-- Underlying function `[l] → ℤ`. -/
  toFun : natInterval l → ℤ
  /-- Range containment `im(f) ⊆ im(v)`. -/
  range_subset : Set.range toFun ⊆ Set.range v.toFun

lemma SurjToNatHom.apply_mem_range {k₀ : ℕ} {v : HJSurj k₀} {l : ℕ} (f : SurjToNatHom v l)
    (t : natInterval l) : f.toFun t ∈ Set.range v.toFun :=
  f.range_subset ⟨t, rfl⟩

lemma SurjToNatHom.apply_mem_natInterval {k₀ : ℕ} {v : HJSurj k₀} {l : ℕ} (f : SurjToNatHom v l)
    (t : natInterval l) : f.toFun t ∈ natInterval v.codomain :=
  v.range_eq ▸ f.apply_mem_range t

/-- Constant morphism `[l] → im(v)` taking value `1` everywhere. -/
def SurjToNatHom.constOne {k₀ : ℕ} (v : HJSurj k₀) (l : ℕ) : SurjToNatHom v l where
  toFun _ := 1
  range_subset := by
    rintro _ ⟨_, rfl⟩
    rw [v.range_eq, mem_natInterval]
    exact ⟨le_rfl, Nat.cast_le.mpr v.one_le_codomain⟩

/-- Morphism `g : l₁ ⟶ l₂` in `CatHJ k₀`: a function `g : [l₂] → [-k₀, l₁]` with
`[l₁] ⊆ im(g)`. -/
@[ext]
structure NatToNatHom (k₀ l₁ l₂ : ℕ) where
  /-- Underlying function `[l₂] → ℤ`. -/
  toFun : natInterval l₂ → ℤ
  /-- Codomain containment `im(g) ⊆ [-k₀, l₁]`. -/
  range_subset : Set.range toFun ⊆ intInterval (-(k₀ : ℤ)) (l₁ : ℤ)
  /-- Surjectivity onto positive coordinates `[l₁] ⊆ im(g)`. -/
  natInterval_subset_range : natInterval l₁ ⊆ Set.range toFun

/-- Typed evaluation `[l₂] → [-k₀, l₁]` of `g : NatToNatHom k₀ l₁ l₂`. -/
def NatToNatHom.eval {k₀ l₁ l₂ : ℕ} (g : NatToNatHom k₀ l₁ l₂)
    (t : natInterval l₂) : intInterval (-(k₀ : ℤ)) (l₁ : ℤ) :=
  ⟨g.toFun t, g.range_subset ⟨t, rfl⟩⟩

@[simp, grind =]
lemma NatToNatHom.coe_eval {k₀ l₁ l₂ : ℕ} (g : NatToNatHom k₀ l₁ l₂) (t : natInterval l₂) :
    (g.eval t).1 = g.toFun t := rfl

/-- Existence of a morphism `l₁ ⟶ l₂` in `CatHJ k₀` implies `l₁ ≤ l₂`. -/
theorem NatToNatHom.le {k₀ l₁ l₂ : ℕ} (g : NatToNatHom k₀ l₁ l₂) : l₁ ≤ l₂ := by
  have hsub : finsetNatInterval l₁ ⊆ (finsetNatInterval l₂).attach.image
      (fun t ↦ g.toFun ⟨t.1, mem_finsetNatInterval.mp t.2⟩) := by
    intro w hw
    obtain ⟨t, rfl⟩ := g.natInterval_subset_range (mem_finsetNatInterval.mp hw)
    exact Finset.mem_image.mpr ⟨⟨t.1, mem_finsetNatInterval.mpr t.2⟩, Finset.mem_attach _ _, rfl⟩
  simpa using (Finset.card_le_card hsub).trans Finset.card_image_le

/-- Hom-type family `CatHJHom x y` between objects `x, y : CatHJ k₀`. -/
@[reducible]
def CatHJHom {k₀ : ℕ} : CatHJ k₀ → CatHJ k₀ → Type
  | .natObj l₁, .natObj l₂ => NatToNatHom k₀ l₁ l₂
  | .surjObj v, .natObj l => SurjToNatHom v l
  | .surjObj v₁, .surjObj v₂ => PLift (v₁ = v₂)
  | .natObj _, .surjObj _ => PEmpty

/-- Identity morphism `x ↦ x` on `CatHJ.natObj l` in `CatHJ k₀`. -/
def NatToNatHom.id (k₀ l : ℕ) : NatToNatHom k₀ l l where
  toFun t := t.1
  range_subset := by
    rintro _ ⟨t, rfl⟩
    dsimp only
    have ht := mem_natInterval.mp t.2
    rw [mem_intInterval]; omega
  natInterval_subset_range y hy := ⟨⟨y, hy⟩, rfl⟩

/-- Categorical composite `(v^\frown f) ∘ g` of `f : v ⟶ l₁` and `g : l₁ ⟶ l₂` in `CatHJ k₀`. -/
def SurjToNatHom.compNat {k₀ l₁ l₂ : ℕ} {v : HJSurj k₀}
    (f : SurjToNatHom v l₁) (g : NatToNatHom k₀ l₁ l₂) : SurjToNatHom v l₂ where
  toFun t := concatNegPosFun v.toFun f.toFun (g.eval t)
  range_subset := by
    rintro _ ⟨t, rfl⟩
    dsimp only
    by_cases hu : (g.eval t).1 ≤ 0
    · rw [concatNegPosFun_apply_nonpos _ _ _ hu]
      exact ⟨_, rfl⟩
    · have hu' : 1 ≤ (g.eval t).1 := by omega
      rw [concatNegPosFun_apply_pos _ _ _ hu']
      exact f.apply_mem_range _

/-- Categorical composite `(id_{[-k₀, 0]}^\frown g₁) ∘ g₂` of `g₁ : l₁ ⟶ l₂` and `g₂ : l₂ ⟶ l₃`
in `CatHJ k₀`. -/
def NatToNatHom.comp {k₀ l₁ l₂ l₃ : ℕ}
    (g₁ : NatToNatHom k₀ l₁ l₂) (g₂ : NatToNatHom k₀ l₂ l₃) : NatToNatHom k₀ l₁ l₃ where
  toFun t := concatNegPosFun Subtype.val g₁.toFun (g₂.eval t)
  range_subset := by
    rintro _ ⟨t, rfl⟩
    dsimp only
    by_cases hu : (g₂.eval t).1 ≤ 0
    · rw [concatNegPosFun_apply_nonpos _ _ _ hu]
      exact ⟨(g₂.eval t).2.1, hu.trans (Int.natCast_nonneg l₁)⟩
    · have hu' : 1 ≤ (g₂.eval t).1 := by omega
      rw [concatNegPosFun_apply_pos _ _ _ hu']
      exact g₁.range_subset ⟨_, rfl⟩
  natInterval_subset_range w hw := by
    obtain ⟨s, rfl⟩ := g₁.natInterval_subset_range hw
    obtain ⟨t, ht⟩ := g₂.natInterval_subset_range s.2
    refine ⟨t, ?_⟩
    dsimp only
    have hu' : 1 ≤ (g₂.eval t).1 := by rw [NatToNatHom.coe_eval, ht]; exact s.2.1
    rw [concatNegPosFun_apply_pos _ _ _ hu']
    congr 1; exact Subtype.ext ht

instance instCategoryCatHJ (k₀ : ℕ) : Category.{0} (CatHJ k₀) where
  Hom := CatHJHom
  id
    | .natObj l => NatToNatHom.id k₀ l
    | .surjObj _ => PLift.up rfl
  comp := fun {x y z} f g ↦
    match x, y, z, f, g with
    | .natObj _, .natObj _, .natObj _, g₁, g₂ => g₁.comp g₂
    | .surjObj _, .natObj _, .natObj _, f, g => f.compNat g
    | .surjObj _, .surjObj _, .natObj _, e, f =>
      { toFun := f.toFun, range_subset := e.down.symm ▸ f.range_subset }
    | .surjObj _, .surjObj _, .surjObj _, e₁, e₂ => PLift.up (e₁.down.trans e₂.down)
    | .natObj _, .surjObj _, _, e, _ => e.elim
    | _, .natObj _, .surjObj _, _, e => e.elim
  id_comp {x y} f := by
    cases x <;> cases y
    · refine NatToNatHom.ext (funext fun t ↦ ?_)
      change concatNegPosFun Subtype.val (NatToNatHom.id k₀ _).toFun (f.eval t) = f.toFun t
      by_cases hu : (f.eval t).1 ≤ 0
      · rw [concatNegPosFun_apply_nonpos _ _ _ hu]; rfl
      · rw [concatNegPosFun_apply_pos _ _ _ (by omega)]; rfl
    · exact f.elim
    · rfl
    · exact Subsingleton.elim _ _
  comp_id {x y} f := by
    cases x <;> cases y
    · refine NatToNatHom.ext (funext fun t ↦ ?_)
      change concatNegPosFun Subtype.val f.toFun ⟨t.1, _⟩ = f.toFun t
      rw [concatNegPosFun_apply_pos _ _ _ t.2.1]
    · exact f.elim
    · refine SurjToNatHom.ext (funext fun t ↦ ?_)
      change concatNegPosFun _ f.toFun ⟨t.1, _⟩ = f.toFun t
      rw [concatNegPosFun_apply_pos _ _ _ t.2.1]
    · exact Subsingleton.elim _ _
  assoc {w x y z} f g h := by
    cases x with
    | surjObj _ =>
      cases w with
      | natObj _ => exact f.elim
      | surjObj _ =>
        rcases f with ⟨rfl⟩
        cases y <;> cases z
        · rfl
        · exact h.elim
        · rcases g with ⟨rfl⟩; rfl
        · exact Subsingleton.elim _ _
    | natObj _ =>
      cases y with
      | surjObj _ => exact g.elim
      | natObj _ =>
        cases z with
        | surjObj _ => exact h.elim
        | natObj _ =>
          cases w with
          | natObj _ =>
            refine NatToNatHom.ext (funext fun t ↦ ?_)
            change concatNegPosFun Subtype.val (f.comp g).toFun (h.eval t) =
              concatNegPosFun Subtype.val f.toFun ((g.comp h).eval t)
            by_cases hu : (h.eval t).1 ≤ 0
            · have hrhs : ((g.comp h).eval t).1 ≤ 0 := by
                change concatNegPosFun Subtype.val g.toFun (h.eval t) ≤ 0
                rw [concatNegPosFun_apply_nonpos _ _ _ hu]; exact hu
              rw [concatNegPosFun_apply_nonpos _ _ _ hu, concatNegPosFun_apply_nonpos _ _ _ hrhs]
              change (h.eval t).1 = concatNegPosFun Subtype.val g.toFun (h.eval t)
              rw [concatNegPosFun_apply_nonpos _ _ _ hu]
            · have hu' : 1 ≤ (h.eval t).1 := by omega
              rw [concatNegPosFun_apply_pos _ _ _ hu']
              have heval : (g.comp h).eval t = g.eval ⟨(h.eval t).1, ⟨hu', (h.eval t).2.2⟩⟩ := by
                apply Subtype.ext; change concatNegPosFun Subtype.val g.toFun (h.eval t) = _
                rw [concatNegPosFun_apply_pos _ _ _ hu']; rfl
              rw [heval]; rfl
          | surjObj _ =>
            refine SurjToNatHom.ext (funext fun t ↦ ?_)
            change concatNegPosFun _ (f.compNat g).toFun (h.eval t) =
              concatNegPosFun _ f.toFun ((g.comp h).eval t)
            by_cases hu : (h.eval t).1 ≤ 0
            · have hrhs : ((g.comp h).eval t).1 ≤ 0 := by
                change concatNegPosFun Subtype.val g.toFun (h.eval t) ≤ 0
                rw [concatNegPosFun_apply_nonpos _ _ _ hu]; exact hu
              rw [concatNegPosFun_apply_nonpos _ _ _ hu, concatNegPosFun_apply_nonpos _ _ _ hrhs]
              congr 1; apply Subtype.ext
              change (h.eval t).1 = concatNegPosFun Subtype.val g.toFun (h.eval t)
              rw [concatNegPosFun_apply_nonpos _ _ _ hu]
            · have hu' : 1 ≤ (h.eval t).1 := by omega
              rw [concatNegPosFun_apply_pos _ _ _ hu']
              have heval : (g.comp h).eval t = g.eval ⟨(h.eval t).1, ⟨hu', (h.eval t).2.2⟩⟩ := by
                apply Subtype.ext; change concatNegPosFun Subtype.val g.toFun (h.eval t) = _
                rw [concatNegPosFun_apply_pos _ _ _ hu']; rfl
              rw [heval]; rfl

instance instSubsingletonSurjHom {k₀ : ℕ} (v₁ v₂ : HJSurj k₀) :
    Subsingleton (CatHJ.surjObj v₁ ⟶ CatHJ.surjObj v₂) :=
  inferInstanceAs (Subsingleton (PLift (v₁ = v₂)))

@[simp]
lemma CatHJ.id_natObj_toFun (k₀ l : ℕ) (t : natInterval l) :
    NatToNatHom.toFun (𝟙 (CatHJ.natObj l : CatHJ k₀)) t = t.1 := rfl

@[simp, grind =]
lemma CatHJ.comp_surj_nat_nat_toFun {k₀ l₁ l₂ : ℕ} {v : HJSurj k₀}
    (f : CatHJ.surjObj v ⟶ CatHJ.natObj l₁) (g : CatHJ.natObj l₁ ⟶ CatHJ.natObj l₂)
    (t : natInterval l₂) :
    SurjToNatHom.toFun (f ≫ g) t = concatNegPosFun v.toFun f.toFun (g.eval t) := rfl

@[simp, grind =]
lemma CatHJ.comp_nat_nat_nat_toFun {k₀ l₁ l₂ l₃ : ℕ}
    (g₁ : CatHJ.natObj l₁ ⟶ (CatHJ.natObj l₂ : CatHJ k₀))
    (g₂ : CatHJ.natObj l₂ ⟶ (CatHJ.natObj l₃ : CatHJ k₀)) (t : natInterval l₃) :
    NatToNatHom.toFun (g₁ ≫ g₂) t = concatNegPosFun Subtype.val g₁.toFun (g₂.eval t) := rfl

/-- All hom-types in `CatHJ k₀` are finite. -/
instance instFiniteHomCatHJ (k₀ : ℕ) (x y : CatHJ k₀) : Finite (x ⟶ y) := by
  have fin_nat (n : ℕ) : Finite (natInterval n) :=
    coe_finsetNatInterval n ▸ Finset.finite_toSet _
  cases x with
  | natObj l₁ =>
    cases y with
    | natObj l₂ =>
      have : Finite (natInterval l₂) := fin_nat l₂
      have : Finite (intInterval (-(k₀ : ℤ)) (l₁ : ℤ)) :=
        coe_finsetIntInterval (-(k₀ : ℤ)) (l₁ : ℤ) ▸ Finset.finite_toSet _
      exact Finite.of_injective (fun g : CatHJ.natObj l₁ ⟶ (CatHJ.natObj l₂ : CatHJ k₀) ↦ g.eval)
        fun _ _ h ↦ NatToNatHom.ext (funext fun t ↦ congr_arg Subtype.val (congr_fun h t))
    | surjObj _ => exact Finite.of_fintype PEmpty
  | surjObj v =>
    cases y with
    | natObj l =>
      have : Finite (natInterval l) := fin_nat l
      have : Finite (natInterval v.codomain) := fin_nat v.codomain
      exact Finite.of_injective
        (fun (f : CatHJ.surjObj v ⟶ CatHJ.natObj l) (t : natInterval l) ↦
          (⟨f.toFun t, f.apply_mem_natInterval t⟩ : natInterval v.codomain))
        fun _ _ h ↦ SurjToNatHom.ext (funext fun t ↦ congr_arg Subtype.val (congr_fun h t))
    | surjObj v₂ => exact inferInstanceAs (Finite (PLift (v = v₂)))

/-- Non-vacuity witness: `CatHJ.idSurjObj 1 ⟶ CatHJ.natObj 1` in `CatHJ 1` has at least two
distinct morphisms (`1 ↦ 1` and `1 ↦ 2`). -/
theorem nontrivial_hom_idSurjObj_one_natObj_one :
    Nontrivial (CatHJ.idSurjObj 1 ⟶ CatHJ.natObj 1) := by
  let f₁ : CatHJ.idSurjObj 1 ⟶ CatHJ.natObj 1 := SurjToNatHom.constOne (idHJSurj 1) 1
  let f₂ : CatHJ.idSurjObj 1 ⟶ CatHJ.natObj 1 :=
    { toFun := fun _ ↦ 2, range_subset := by rintro _ ⟨_, rfl⟩; exact ⟨⟨0, by simp⟩, by simp⟩ }
  refine ⟨⟨f₁, f₂, fun h ↦ ?_⟩⟩
  have h1 := congr_fun (congr_arg SurjToNatHom.toFun h) ⟨1, ⟨le_rfl, le_rfl⟩⟩
  dsimp [f₁, f₂, SurjToNatHom.constOne] at h1; omega

/-- Non-vacuity witness: `CatHJ.natObj 1 ⟶ CatHJ.natObj 2` in `CatHJ 1` has at least two
distinct morphisms (`(1, 0)` and `(1, -1)`). -/
theorem nontrivial_hom_natObj_one_natObj_two :
    Nontrivial ((CatHJ.natObj 1 : CatHJ 1) ⟶ CatHJ.natObj 2) := by
  let mkHom (c : ℤ) (hc : -1 ≤ c ∧ c ≤ 1) : (CatHJ.natObj 1 : CatHJ 1) ⟶ CatHJ.natObj 2 :=
    { toFun := fun x ↦ if x.1 = 1 then 1 else c
      range_subset := by rintro _ ⟨x, rfl⟩; dsimp only; rw [mem_intInterval]; split_ifs <;> omega
      natInterval_subset_range := fun y hy ↦ by
        rw [mem_natInterval] at hy; exact ⟨⟨1, ⟨le_rfl, by omega⟩⟩, by simp; omega⟩ }
  refine ⟨⟨mkHom 0 (by omega), mkHom (-1) (by omega), fun h ↦ ?_⟩⟩
  have h2 := congr_fun (congr_arg NatToNatHom.toFun h) ⟨2, ⟨by omega, le_rfl⟩⟩
  dsimp [mkHom] at h2; omega

end CategoryHJ

/-! ### 3. The Endofunctor `∂_{k₀}` (`partialHJ`), Frankness, and Modeling -/

section PartialHJ

/-- Clamped morphism `min(f, max(im(v)) \divdot 1)` representing the action of `∂_{k₀}` on
`f : v ⟶ l`. -/
def SurjToNatHom.clamp {k₀ l : ℕ} {v : HJSurj k₀} (f : SurjToNatHom v l) :
    SurjToNatHom v.clamp l where
  toFun t := min (f.toFun t) (divdotOne v.codomain : ℤ)
  range_subset := by
    rintro _ ⟨t, rfl⟩; obtain ⟨x, hx⟩ := f.apply_mem_range t; exact ⟨x, by simp [hx]⟩

/-- The Hales–Jewett endofunctor `∂_{k₀} : CatHJ k₀ ⥤ CatHJ k₀`, fixing natural-number objects and
their morphisms while clamping surjection objects `v` and morphisms `f : v ⟶ l` at
`max(im(v)) \divdot 1`. -/
def partialHJ (k₀ : ℕ) : CatHJ k₀ ⥤ CatHJ k₀ where
  obj
    | .natObj l => .natObj l
    | .surjObj v => .surjObj v.clamp
  map := fun {x y} f ↦
    match x, y, f with
    | .natObj _, .natObj _, g => g
    | .surjObj _, .natObj _, f => f.clamp
    | .surjObj _, .surjObj _, e => PLift.up (congr_arg HJSurj.clamp e.down)
    | .natObj _, .surjObj _, e => e.elim
  map_id
    | .natObj _ => rfl
    | .surjObj _ => by dsimp only; exact Subsingleton.elim _ _
  map_comp {x y z} f g := by
    cases x <;> cases y <;> cases z
    · rfl
    · exact g.elim
    · exact f.elim
    · exact f.elim
    · refine SurjToNatHom.ext (funext fun t ↦ ?_)
      change min (concatNegPosFun _ f.toFun (g.eval t)) _ =
        concatNegPosFun _ f.clamp.toFun (g.eval t)
      by_cases hu : (g.eval t).1 ≤ 0
      · rw [concatNegPosFun_apply_nonpos _ _ _ hu, concatNegPosFun_apply_nonpos _ _ _ hu]; rfl
      · rw [concatNegPosFun_apply_pos _ _ _ (by omega),
          concatNegPosFun_apply_pos _ _ _ (by omega)]; rfl
    · exact g.elim
    · rcases f with ⟨rfl⟩; rfl
    · dsimp only; exact Subsingleton.elim _ _

@[simp, grind =]
lemma partialHJ_obj_natObj (k₀ l : ℕ) : (partialHJ k₀).obj (CatHJ.natObj l) = CatHJ.natObj l := rfl

@[simp, grind =]
lemma partialHJ_obj_surjObj {k₀ : ℕ} (v : HJSurj k₀) :
    (partialHJ k₀).obj (CatHJ.surjObj v) = CatHJ.surjObj v.clamp := rfl

@[simp]
lemma partialHJ_map_natObj {k₀ l₁ l₂ : ℕ} (g : CatHJ.natObj l₁ ⟶ (CatHJ.natObj l₂ : CatHJ k₀)) :
    (partialHJ k₀).map g = g := rfl

@[simp, grind =]
lemma partialHJ_map_surjToNat_toFun {k₀ l : ℕ} {v : HJSurj k₀}
    (f : CatHJ.surjObj v ⟶ CatHJ.natObj l) (t : natInterval l) :
    SurjToNatHom.toFun ((partialHJ k₀).map f) t = min (f.toFun t) (divdotOne v.codomain : ℤ) := rfl

/-- Natural-target frankness: for all `k₀ : ℕ`, `a : CatHJ k₀`, and `m : ℕ`, `CatHJ.natObj m` lifts
along `partialHJ k₀` with surjective hom-map from `a`. -/
theorem partialHJ_frank_at_natObj (k₀ : ℕ) (a : CatHJ k₀) (m : ℕ) :
    ∃ b : CatHJ k₀, (partialHJ k₀).obj b = CatHJ.natObj m ∧
      Function.Surjective (fun f : a ⟶ b ↦ (partialHJ k₀).map f) := by
  refine ⟨CatHJ.natObj m, rfl, fun g ↦ ?_⟩
  cases a with
  | natObj l => exact ⟨g, rfl⟩
  | surjObj v =>
    have hsub : Set.range v.clamp.toFun ⊆ Set.range v.toFun := by
      rw [v.clamp.range_eq, v.range_eq, HJSurj.clamp_codomain]
      intro y hy
      exact ⟨hy.1, hy.2.trans (Nat.cast_le.mpr (divdotOne_le_self v.one_le_codomain))⟩
    refine ⟨{ toFun := g.toFun, range_subset := g.range_subset.trans hsub }, ?_⟩
    refine SurjToNatHom.ext (funext fun t ↦ ?_)
    have hgt := (HJSurj.clamp_codomain v ▸ g.apply_mem_natInterval t).2
    exact min_eq_left hgt

/-- Whenever `(partialHJ k₀).obj (CatHJ.natObj l) ⟶ d` is nonempty, `d` lifts along `partialHJ k₀`
with surjective hom-map from `CatHJ.natObj l`. -/
theorem partialHJ_frank_at_nonempty_hom (k₀ l : ℕ) (d : CatHJ k₀)
    (hne : Nonempty ((partialHJ k₀).obj (CatHJ.natObj l) ⟶ d)) :
    ∃ c : CatHJ k₀, (partialHJ k₀).obj c = d ∧
      Function.Surjective (fun g : CatHJ.natObj l ⟶ c ↦ (partialHJ k₀).map g) := by
  cases d with
  | natObj m => exact partialHJ_frank_at_natObj k₀ (CatHJ.natObj l) m
  | surjObj _ =>
    obtain ⟨g⟩ := hne
    exact g.elim

/-- Counterexample showing `partialHJ k₀` is not frank whenever `0 < k₀`: `CatHJ.idSurjObj k₀`
(with codomain `k₀ + 1`) does not lie in the object range of `partialHJ k₀`. -/
theorem not_isFrank_partialHJ_of_pos {k₀ : ℕ} (hk₀ : 0 < k₀) : ¬ IsFrank (partialHJ k₀) := by
  intro hfrank
  obtain ⟨b, hb, -⟩ := hfrank (CatHJ.natObj 0) (CatHJ.idSurjObj k₀)
  cases b with
  | natObj l =>
    dsimp only [partialHJ_obj_natObj, CatHJ.idSurjObj] at hb
    cases hb
  | surjObj v =>
    change CatHJ.surjObj v.clamp = CatHJ.surjObj (idHJSurj k₀) at hb
    injection hb with hv
    have hcod := congr_arg HJSurj.codomain hv
    rw [HJSurj.clamp_codomain, idHJSurj_codomain] at hcod
    have hbound := v.codomain_le_succ
    simp only [divdotOne] at hcod
    omega

private lemma subsingleton_hjSurj_zero : Subsingleton (HJSurj 0) := by
  refine ⟨fun v₁ v₂ ↦ HJSurj.ext (funext fun x ↦ ?_)⟩
  have hc₁ : v₁.codomain = 1 := le_antisymm v₁.codomain_le_succ v₁.one_le_codomain
  have hc₂ : v₂.codomain = 1 := le_antisymm v₂.codomain_le_succ v₂.one_le_codomain
  have hx₁ := mem_natInterval.mp (hc₁ ▸ v₁.mem_natInterval_codomain x)
  have hx₂ := mem_natInterval.mp (hc₂ ▸ v₂.mem_natInterval_codomain x)
  omega

/-- For `k₀ = 0`, `partialHJ 0` is frank (in fact every surjection `v : [0, 0] → [1]` is fixed). -/
theorem isFrank_partialHJ_zero : IsFrank (partialHJ 0) := by
  have hsub0 : Subsingleton (HJSurj 0) := subsingleton_hjSurj_zero
  intro a b'
  cases b' with
  | natObj m => exact partialHJ_frank_at_natObj 0 a m
  | surjObj v' =>
    refine ⟨CatHJ.surjObj v', congr_arg CatHJ.surjObj (hsub0.elim v'.clamp v'), fun g ↦ ?_⟩
    cases a with
    | natObj _ => exact g.elim
    | surjObj v =>
      exact ⟨PLift.up (hsub0.elim v v'), PLift.ext (Subsingleton.elim _ _)⟩

/-- Exact frankness characterization: `partialHJ k₀` is frank if and only if `k₀ = 0`. -/
theorem isFrank_partialHJ_iff (k₀ : ℕ) : IsFrank (partialHJ k₀) ↔ k₀ = 0 :=
  ⟨fun h ↦ Nat.eq_zero_or_pos k₀ |>.resolve_right fun hpos ↦ not_isFrank_partialHJ_of_pos hpos h,
    fun h ↦ h ▸ isFrank_partialHJ_zero⟩

/-! #### Modeling `partialHJ k₀` at `(surjObj v, natObj l)` by `⨂_ℕ ∂_P` -/

/-- Domain object `(a_i)_{i < l}` in `⨂_ℕ CatP` with `a_i = (k₁, 1)` used to model `partialHJ k₀`
at `(surjObj v, natObj l)` when `v.codomain = k₁ ≥ 2`. -/
abbrev hjModelA (k₁ : ℕ) (hk₁ : 2 ≤ k₁) (l : ℕ) : FinSuppProdConst ℕ CatP where
  supp := Finset.range l
  obj _ _ := CatP.mk1 k₁ hk₁

/-- Codomain object `(b_i)_{i < l}` in `⨂_ℕ CatP` with `b_i = (3, 2)` used to model `partialHJ k₀`
at `(surjObj v, natObj l)`. -/
abbrev hjModelB (l : ℕ) : FinSuppProdConst ℕ CatP where
  supp := Finset.range l
  obj _ _ := CatP.mk2 3 (by decide)

private def partSum (m : ℕ → ℕ) (n : ℕ) : ℕ := ∑ u ∈ Finset.range n, m u

@[simp]
private lemma partSum_zero (m : ℕ → ℕ) : partSum m 0 = 0 := Finset.sum_range_zero m

@[simp]
private lemma partSum_succ (m : ℕ → ℕ) (n : ℕ) : partSum m (n + 1) = partSum m n + m n :=
  Finset.sum_range_succ m n

private lemma partSum_mono (m : ℕ → ℕ) {a b : ℕ} (h : a ≤ b) : partSum m a ≤ partSum m b := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [partSum_succ]; exact ih.trans (Nat.le_add_right _ _)

private def blockIndex (m : ℕ → ℕ) :
    ∀ (n : ℕ) (j : ℤ), j ∈ natInterval (partSum m n) →
      { i : ℕ // i < n ∧ ((partSum m i : ℕ) : ℤ) < j ∧ j ≤ ((partSum m (i + 1) : ℕ) : ℤ) }
  | 0, _, hj => absurd hj (by simp)
  | n + 1, j, hj =>
    if hle : j ≤ ((partSum m n : ℕ) : ℤ) then
      let ⟨i, hi_lt, hlo, hhi⟩ := blockIndex m n j ⟨hj.1, hle⟩
      ⟨i, Nat.lt_succ_of_lt hi_lt, hlo, hhi⟩
    else
      ⟨n, Nat.lt_succ_self n, by omega, hj.2⟩

private lemma blockIndex_unique (m : ℕ → ℕ) {i₁ i₂ : ℕ} {j : ℤ}
    (hlo₁ : ((partSum m i₁ : ℕ) : ℤ) < j) (hhi₁ : j ≤ ((partSum m (i₁ + 1) : ℕ) : ℤ))
    (hlo₂ : ((partSum m i₂ : ℕ) : ℤ) < j) (hhi₂ : j ≤ ((partSum m (i₂ + 1) : ℕ) : ℤ)) :
    i₁ = i₂ := by
  rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
  · have : ((partSum m (i₁ + 1) : ℕ) : ℤ) ≤ ((partSum m i₂ : ℕ) : ℤ) :=
      Nat.cast_le.mpr (partSum_mono m hlt)
    omega
  · rfl
  · have : ((partSum m (i₂ + 1) : ℕ) : ℤ) ≤ ((partSum m i₁ : ℕ) : ℤ) :=
      Nat.cast_le.mpr (partSum_mono m hgt)
    omega

private lemma blockIndex_of_mem_block (m : ℕ → ℕ) {n i : ℕ} (hi : i < n)
    {t : ℤ} (ht : t ∈ natInterval (m i)) :
    ∃ hj : ((partSum m i : ℕ) : ℤ) + t ∈ natInterval (partSum m n),
      (blockIndex m n (((partSum m i : ℕ) : ℤ) + t) hj).1 = i := by
  have ht' := mem_natInterval.mp ht
  have hle_sum : ((partSum m (i + 1) : ℕ) : ℤ) ≤ ((partSum m n : ℕ) : ℤ) :=
    Nat.cast_le.mpr (partSum_mono m hi)
  have hsucc : ((partSum m (i + 1) : ℕ) : ℤ) = ((partSum m i : ℕ) : ℤ) + (m i : ℤ) := by
    rw [partSum_succ]; push_cast; rfl
  have hj : ((partSum m i : ℕ) : ℤ) + t ∈ natInterval (partSum m n) := by
    rw [mem_natInterval]; omega
  refine ⟨hj, ?_⟩
  let blk := blockIndex m n (((partSum m i : ℕ) : ℤ) + t) hj
  exact blockIndex_unique m blk.2.2.1 blk.2.2.2 (by omega) (by omega)

private def hjPhiHom {k₀ l : ℕ} (v : HJSurj k₀) (hk₁ : 2 ≤ v.codomain)
    (f : CatHJ.surjObj v ⟶ CatHJ.natObj l) :
    hjModelA v.codomain hk₁ l ⟶ hjModelB l where
  supp_eq := rfl
  mor i ha _ :=
    have hi : i < l := Finset.mem_range.mp ha
    have hidx : (i : ℤ) + 1 ∈ natInterval l := ⟨by omega, by omega⟩
    CatP.threePointHom v.codomain hk₁ ⟨f.toFun ⟨(i : ℤ) + 1, hidx⟩, f.apply_mem_natInterval _⟩

/-- Whenever `2 ≤ v.codomain`, `partialHJ k₀` at `(CatHJ.surjObj v, CatHJ.natObj l)` is modeled by
`finSuppProdConstFunctor ℕ partialP` at `(hjModelA v.codomain hk₁ l, hjModelB l)`. -/
theorem isModeledBy_partialHJ_finSuppProd_partialP {k₀ : ℕ} (v : HJSurj k₀)
    (hk₁ : 2 ≤ v.codomain) (l : ℕ) :
    IsModeledBy (partialHJ k₀) (CatHJ.surjObj v) (CatHJ.natObj l)
      (finSuppProdConstFunctor ℕ partialP) (hjModelA v.codomain hk₁ l) (hjModelB l) := by
  intro c
  rcases isEmpty_or_nonempty (hjModelB l ⟶ c) with hemp | hne
  · refine ⟨CatHJ.natObj l, fun fg ↦ hemp.elim fg.2, fun p ↦ hemp.elim p,
      ⟨fun _ ↦ SurjToNatHom.constOne v l, fun _ p ↦ hemp.elim p⟩,
      fun _ _ p _ ↦ hemp.elim p⟩
  · obtain ⟨p₀⟩ := hne
    have hsupp : Finset.range l = c.supp := p₀.supp_eq
    let m : ℕ → ℕ := fun i ↦
      if hi : i < l then (c.obj i (hsupp ▸ Finset.mem_range.mpr hi)).k else 0
    let l' : ℕ := partSum m l
    obtain ⟨xTop, hxTop⟩ := v.exists_apply_eq (y := (v.codomain : ℤ)) ⟨by omega, le_rfl⟩
    obtain ⟨xSub, hxSub⟩ := v.exists_apply_eq (y := (v.codomain : ℤ) - 1) ⟨by omega, by omega⟩
    let ψFun (p : hjModelB l ⟶ c) (j : natInterval l') : ℤ :=
      let blk := blockIndex m l j.1 j.2
      let hb : blk.1 ∈ (hjModelB l).supp := Finset.mem_range.mpr blk.2.1
      let hic : blk.1 ∈ c.supp := hsupp ▸ Finset.mem_range.mpr blk.2.1
      let t : ℤ := j.1 - ((partSum m blk.1 : ℕ) : ℤ)
      let pv := (p.mor blk.1 hb hic).val t
      if pv = 1 then xTop.1
      else if pv = 2 then (blk.1 : ℤ) + 1
      else xSub.1
    let ψ : (hjModelB l ⟶ c) → ((CatHJ.natObj l : CatHJ k₀) ⟶ CatHJ.natObj l') := fun p ↦
      { toFun := ψFun p
        range_subset := by
          rintro _ ⟨j, rfl⟩
          dsimp only [ψFun]
          have htop := mem_intInterval.mp xTop.2
          have hsub := mem_intInterval.mp xSub.2
          have hblk : (blockIndex m l j.1 j.2).1 < l := (blockIndex m l j.1 j.2).2.1
          rw [mem_intInterval]
          split_ifs <;> omega
        natInterval_subset_range := fun w hw ↦ by
          rw [mem_natInterval] at hw
          let i₀ : ℕ := (w - 1).toNat
          have hi₀_eq : (i₀ : ℤ) + 1 = w := by dsimp [i₀]; omega
          have hi₀_lt : i₀ < l := by omega
          have hb₀ : i₀ ∈ (hjModelB l).supp := Finset.mem_range.mpr hi₀_lt
          have hic₀ : i₀ ∈ c.supp := hsupp ▸ Finset.mem_range.mpr hi₀_lt
          have hsurj := CatPHom.surjective_of_tag_two rfl (p.mor i₀ hb₀ hic₀)
          have h2_mem : (2 : ℤ) ∈ natInterval 3 := ⟨by omega, by omega⟩
          obtain ⟨t₀, ht₀_eq⟩ := hsurj ⟨2, h2_mem⟩
          have hm_eq : m i₀ = (c.obj i₀ hic₀).k := by simp [m, hi₀_lt]
          have ht₀_m : t₀.1 ∈ natInterval (m i₀) := by rw [hm_eq]; exact t₀.2
          have hpv : (p.mor i₀ hb₀ hic₀).val t₀.1 = 2 := congr_arg Subtype.val ht₀_eq
          obtain ⟨hj₀, hblk_eq⟩ := blockIndex_of_mem_block m hi₀_lt ht₀_m
          refine ⟨⟨((partSum m i₀ : ℕ) : ℤ) + t₀.1, hj₀⟩, ?_⟩
          dsimp only [ψFun]
          set blk₀ := blockIndex m l (((partSum m i₀ : ℕ) : ℤ) + t₀.1) hj₀
          have hmor_eq : ∀ {i₁ i₂ : ℕ} (h : i₁ = i₂)
              {hb₁ : i₁ ∈ (hjModelB l).supp} {hc₁ : i₁ ∈ c.supp}
              {hb₂ : i₂ ∈ (hjModelB l).supp} {hc₂ : i₂ ∈ c.supp} (t₁ t₂ : ℤ),
              t₁ = t₂ → (p.mor i₁ hb₁ hc₁).val t₁ = (p.mor i₂ hb₂ hc₂).val t₂ := by
            rintro i₁ _ rfl _ _ _ _ t₁ _ rfl; rfl
          have hpv' : (p.mor blk₀.1 (Finset.mem_range.mpr blk₀.2.1)
              (hsupp ▸ Finset.mem_range.mpr blk₀.2.1)).val
              ((((partSum m i₀ : ℕ) : ℤ) + t₀.1) - ((partSum m blk₀.1 : ℕ) : ℤ)) = 2 :=
            (hmor_eq hblk_eq _ t₀.1 (by rw [hblk_eq]; omega)).trans hpv
          rw [hpv']
          simp [hblk_eq, hi₀_eq] }
    have offset_mem (j : natInterval l') :
        let blk := blockIndex m l j.1 j.2
        j.1 - ((partSum m blk.1 : ℕ) : ℤ) ∈
          natInterval (c.obj blk.1 (hsupp ▸ Finset.mem_range.mpr blk.2.1)).k := by
      intro blk
      let hic : blk.1 ∈ c.supp := hsupp ▸ Finset.mem_range.mpr blk.2.1
      have hsum_succ : ((partSum m (blk.1 + 1) : ℕ) : ℤ) =
          ((partSum m blk.1 : ℕ) : ℤ) + ((c.obj blk.1 hic).k : ℤ) := by
        rw [partSum_succ]; push_cast; simp [m, blk.2.1]
      rw [mem_natInterval]; have := blk.2.2.1; have := blk.2.2.2; omega
    let ζ : (hjModelA v.codomain hk₁ l ⟶ c) → (CatHJ.surjObj v ⟶ CatHJ.natObj l') := fun h ↦
      { toFun := fun j ↦
          let blk := blockIndex m l j.1 j.2
          (h.mor blk.1 (Finset.mem_range.mpr blk.2.1) (hsupp ▸ Finset.mem_range.mpr blk.2.1)).val
            (j.1 - ((partSum m blk.1 : ℕ) : ℤ))
        range_subset := by
          rintro _ ⟨j, rfl⟩; dsimp only; rw [v.range_eq]
          exact (h.mor _ _ _).maps_to _ (offset_mem j) }
    refine ⟨CatHJ.natObj l', fun fg ↦ hjPhiHom v hk₁ fg.1, ψ, ⟨ζ, fun f p ↦ ?_⟩,
      fun f f' _ hmap ↦ ?_⟩
    · refine SurjToNatHom.ext (funext fun j ↦ ?_)
      set blk := blockIndex m l j.1 j.2
      let ha : blk.1 ∈ (hjModelA v.codomain hk₁ l).supp := Finset.mem_range.mpr blk.2.1
      let hb : blk.1 ∈ (hjModelB l).supp := Finset.mem_range.mpr blk.2.1
      let hic : blk.1 ∈ c.supp := hsupp ▸ Finset.mem_range.mpr blk.2.1
      let t : ℤ := j.1 - ((partSum m blk.1 : ℕ) : ℤ)
      have ht_mem : t ∈ natInterval (c.obj blk.1 hic).k := offset_mem j
      change ((hjPhiHom v hk₁ f).mor blk.1 ha hb ≫ p.mor blk.1 hb hic).val t =
        concatNegPosFun v.toFun f.toFun ((ψ p).eval j)
      rw [CatP.comp_val_of_mem _ _ ht_mem]
      have hp_mem := mem_natInterval.mp ((p.mor blk.1 hb hic).maps_to t ht_mem)
      change (CatP.threePointHom v.codomain hk₁
          ⟨f.toFun ⟨(blk.1 : ℤ) + 1, ⟨by omega, by have := blk.2.1; omega⟩⟩, _⟩).val
        ((p.mor blk.1 hb hic).val t) = _
      set pv := (p.mor blk.1 hb hic).val t
      rcases (by simp only [CatP.mk2_k] at hp_mem; omega : pv = 1 ∨ pv = 2 ∨ pv = 3) with
        h1 | h2 | h3
      · have hev : ((ψ p).eval j).1 = xTop.1 := by
          change ψFun p j = xTop.1; dsimp only [ψFun]; simp [pv, t, blk, h1]
        have hle0 : ((ψ p).eval j).1 ≤ 0 := hev ▸ xTop.2.2
        rw [h1, CatP.threePointHom_val_one, concatNegPosFun_apply_nonpos _ _ _ hle0,
          show (⟨((ψ p).eval j).1, ⟨((ψ p).eval j).2.1, hle0⟩⟩ :
            intInterval (-(k₀ : ℤ)) 0) = xTop from Subtype.ext hev, hxTop]
      · have hev : ((ψ p).eval j).1 = (blk.1 : ℤ) + 1 := by
          change ψFun p j = (blk.1 : ℤ) + 1; dsimp only [ψFun]; simp [pv, t, blk, h2]
        have hge1 : 1 ≤ ((ψ p).eval j).1 := by rw [hev]; omega
        rw [h2, CatP.threePointHom_val_two, concatNegPosFun_apply_pos _ _ _ hge1]
        exact congr_arg f.toFun (Subtype.ext hev.symm)
      · have hev : ((ψ p).eval j).1 = xSub.1 := by
          change ψFun p j = xSub.1; dsimp only [ψFun]; simp [pv, t, blk, h3]
        have hle0 : ((ψ p).eval j).1 ≤ 0 := hev ▸ xSub.2.2
        rw [h3, CatP.threePointHom_val_three, concatNegPosFun_apply_nonpos _ _ _ hle0,
          show (⟨((ψ p).eval j).1, ⟨((ψ p).eval j).2.1, hle0⟩⟩ :
            intInterval (-(k₀ : ℤ)) 0) = xSub from Subtype.ext hev, hxSub]
    · refine FinSuppProdCat.hom_ext fun i ha hb ↦ ?_
      have hi : i < l := Finset.mem_range.mp ha
      let idx : natInterval l := ⟨(i : ℤ) + 1, ⟨by omega, by omega⟩⟩
      change partialP.map (CatP.threePointHom v.codomain hk₁
          ⟨f.toFun idx, f.apply_mem_natInterval idx⟩) =
        partialP.map (CatP.threePointHom v.codomain hk₁
          ⟨f'.toFun idx, f'.apply_mem_natInterval idx⟩)
      refine (partialP_map_threePointHom_eq_iff v.codomain hk₁ _ _).mpr ?_
      have hval := congr_fun (congr_arg SurjToNatHom.toFun hmap) idx
      simp only [partialHJ_map_surjToNat_toFun, divdotOne_eq_sub_one_of_two_le hk₁] at hval
      simpa only [show ((v.codomain - 1 : ℕ) : ℤ) = (v.codomain : ℤ) - 1 by omega] using hval

private lemma subsingleton_surjToNatHom_of_codomain_le_one {k₀ l : ℕ} {v : HJSurj k₀}
    (hv : v.codomain ≤ 1) : Subsingleton (CatHJ.surjObj v ⟶ CatHJ.natObj l) := by
  refine ⟨fun f₁ f₂ ↦ SurjToNatHom.ext (funext fun t ↦ ?_)⟩
  have := mem_natInterval.mp (f₁.apply_mem_natInterval t)
  have := mem_natInterval.mp (f₂.apply_mem_natInterval t)
  omega

/-- The endofunctor `partialHJ k₀ : CatHJ k₀ ⥤ CatHJ k₀` fulfills condition (P) at all pairs of
objects. -/
theorem fulfillsP_partialHJ (k₀ : ℕ) : FulfillsP (partialHJ k₀) := by
  intro x y
  cases x with
  | natObj l₁ =>
    cases y with
    | natObj l₂ =>
      exact fun _ ↦ ⟨CatHJ.natObj l₂, fun _ ↦ ⟨𝟙 _, fun f₁ f₂ h ↦ by change f₁ = f₂ at h; rw [h]⟩⟩
    | surjObj v => exact fun _ ↦ ⟨CatHJ.surjObj v, fun _ ↦ ⟨𝟙 _, fun f₁ _ _ ↦ f₁.elim⟩⟩
  | surjObj v =>
    cases y with
    | surjObj v₂ =>
      exact fun _ ↦ ⟨CatHJ.surjObj v₂, fun _ ↦ ⟨𝟙 _, fun f₁ f₂ _ ↦ by rw [Subsingleton.elim f₁ f₂]⟩⟩
    | natObj l =>
      by_cases hk₁ : 2 ≤ v.codomain
      · exact FulfillsPAtPair.of_isModeledBy
          (isModeledBy_partialHJ_finSuppProd_partialP v hk₁ l)
          (fulfillsP_finSuppProd_partialP _ _)
      · have hsub := subsingleton_surjToNatHom_of_codomain_le_one (v := v) (l := l) (by omega)
        exact fun _ ↦ ⟨CatHJ.natObj l, fun _ ↦ ⟨𝟙 _, fun f₁ f₂ _ ↦ by rw [hsub.elim f₁ f₂]⟩⟩

end PartialHJ

/-! ### 4. Iterates of `∂_{k₀}` and the Hales–Jewett Theorem -/

section HalesJewettTheorem

@[simp, grind =]
lemma partialHJ_iter_obj_natObj (k₀ n l : ℕ) :
    (functorIter (partialHJ k₀) n).obj (CatHJ.natObj l) = CatHJ.natObj l := by
  induction n <;> simp [*]

@[simp, grind =]
lemma partialHJ_iter_obj_surjObj {k₀ : ℕ} (n : ℕ) (v : HJSurj k₀) :
    (functorIter (partialHJ k₀) n).obj (CatHJ.surjObj v) =
      CatHJ.surjObj (HJSurj.clamp^[n] v) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [functorIter_succ_obj, ih, partialHJ_obj_surjObj, Function.iterate_succ_apply']

private lemma clamp_iterate_codomain {k₀ : ℕ} (n : ℕ) (v : HJSurj k₀) :
    (HJSurj.clamp^[n] v).codomain = max (v.codomain - n) 1 := by
  have h : (HJSurj.clamp^[n] v).codomain = divdotOne^[n] v.codomain := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', HJSurj.clamp_codomain, ih, Function.iterate_succ_apply']
  rw [h, iterate_divdotOne_of_one_le v.one_le_codomain]

private lemma partialHJ_frank_at_nonempty_hom_of_eq_natObj {k₀ l : ℕ} {a d : CatHJ k₀}
    (ha : a = CatHJ.natObj l) (hne : Nonempty ((partialHJ k₀).obj a ⟶ d)) :
    ∃ c : CatHJ k₀, (partialHJ k₀).obj c = d ∧
      Function.Surjective (fun g : a ⟶ c ↦ (partialHJ k₀).map g) := by
  subst ha; exact partialHJ_frank_at_nonempty_hom k₀ l d hne

private lemma partialHJ_iter_frank_at_nonempty_hom (k₀ n l : ℕ) (d : CatHJ k₀)
    (hne : Nonempty ((functorIter (partialHJ k₀) n).obj (CatHJ.natObj l) ⟶ d)) :
    ∃ c : CatHJ k₀, (functorIter (partialHJ k₀) n).obj c = d ∧
      Function.Surjective (fun g : CatHJ.natObj l ⟶ c ↦ (functorIter (partialHJ k₀) n).map g) := by
  induction n generalizing d with
  | zero => exact ⟨d, rfl, Function.surjective_id⟩
  | succ n ih =>
    obtain ⟨c₁, rfl, hsurj₁⟩ := partialHJ_frank_at_nonempty_hom_of_eq_natObj
      (partialHJ_iter_obj_natObj k₀ n l) hne
    obtain ⟨k₀_hom⟩ := hne
    obtain ⟨h₀, -⟩ := hsurj₁ k₀_hom
    obtain ⟨c, rfl, hsurj_n⟩ := ih c₁ ⟨h₀⟩
    refine ⟨c, rfl, fun k ↦ ?_⟩
    obtain ⟨h, rfl⟩ := hsurj₁ k; obtain ⟨g, rfl⟩ := hsurj_n h; exact ⟨g, rfl⟩

private lemma partialHJ_map_injective_of_eq_natObj {k₀ l₁ : ℕ} {x y : CatHJ k₀}
    (hx : x = CatHJ.natObj l₁) :
    Function.Injective (fun f : x ⟶ y ↦ (partialHJ k₀).map f) := by
  subst hx
  cases y with
  | natObj _ => exact fun _ _ h ↦ h
  | surjObj _ => exact fun f _ _ ↦ f.elim

private lemma partialHJ_iter_map_injective_natObj (k₀ n l₁ : ℕ) (y : CatHJ k₀) :
    Function.Injective
      (fun f : (CatHJ.natObj l₁ : CatHJ k₀) ⟶ y ↦ (functorIter (partialHJ k₀) n).map f) := by
  induction n with
  | zero => exact Function.injective_id
  | succ n ih =>
    exact fun _ _ h ↦
      ih (partialHJ_map_injective_of_eq_natObj (partialHJ_iter_obj_natObj k₀ n l₁) h)

/-- Every iterate `functorIter (partialHJ k₀) n` fulfills condition (P) at all pairs of objects of
`CatHJ k₀`. -/
theorem fulfillsP_iter_partialHJ (k₀ n : ℕ) : FulfillsP (functorIter (partialHJ k₀) n) := by
  induction n with
  | zero => exact fulfillsP_id
  | succ n ih =>
    intro x y
    cases x with
    | natObj l₁ =>
      exact fun _ ↦ ⟨y, fun _ ↦ ⟨𝟙 y, fun f₁ f₂ h ↦ by
        rw [partialHJ_iter_map_injective_natObj k₀ (n + 1) l₁ y h]⟩⟩
    | surjObj v =>
      cases y with
      | surjObj v₂ =>
        exact fun _ ↦ ⟨CatHJ.surjObj v₂, fun _ ↦ ⟨𝟙 _, fun f₁ f₂ _ ↦ by
          rw [Subsingleton.elim f₁ f₂]⟩⟩
      | natObj l =>
        exact FulfillsPAtPair.comp_of_frank_at_target
          (partialHJ_iter_frank_at_nonempty_hom k₀ n l)
          (ih.atObj (CatHJ.surjObj v)) (fulfillsP_partialHJ k₀ _ _)

private lemma subsingleton_hom_of_eq_surj_nat {k₀ l : ℕ} {x y : CatHJ k₀} {w : HJSurj k₀}
    (hx : x = CatHJ.surjObj w) (hw : w.codomain ≤ 1) (hy : y = CatHJ.natObj l) :
    Subsingleton (x ⟶ y) := by
  subst hx hy; exact subsingleton_surjToNatHom_of_codomain_le_one hw

/-- After `k` iterations of `partialHJ k`, the image of `CatHJ.idSurjObj k ⟶ CatHJ.natObj l` has
cardinality `1`. -/
theorem encard_functorHomImage_iter_partialHJ_idSurjObj_eq_one (k l : ℕ) :
    (functorHomImage (functorIter (partialHJ k) k) (CatHJ.idSurjObj k) (CatHJ.natObj l)).encard =
      1 := by
  have hcod : (HJSurj.clamp^[k] (idHJSurj k)).codomain ≤ 1 := by
    rw [clamp_iterate_codomain, idHJSurj_codomain]; omega
  have hsub := subsingleton_hom_of_eq_surj_nat (partialHJ_iter_obj_surjObj k (idHJSurj k)) hcod
    (partialHJ_iter_obj_natObj k k l)
  let f₀ : CatHJ.idSurjObj k ⟶ CatHJ.natObj l := SurjToNatHom.constOne (idHJSurj k) l
  rw [Set.encard_eq_one]
  exact ⟨(functorIter (partialHJ k) k).map f₀,
    Set.eq_singleton_iff_unique_mem.mpr ⟨⟨f₀, rfl⟩, fun h _ ↦ hsub.elim h _⟩⟩

/-- The pairwise Ramsey degree `rd(id_k, l)` in `CatHJ k` equals `1` for all `k, l : ℕ`. -/
theorem ramseyDegreePair_idSurjObj_natObj_eq_one (k l : ℕ) :
    ramseyDegreePair (CatHJ.idSurjObj k) (CatHJ.natObj l) = 1 := by
  refine le_antisymm ?_ (one_le_ramseyDegreePair_of_nonempty
    ⟨SurjToNatHom.constOne (idHJSurj k) l⟩)
  exact (fulfillsP_iter_partialHJ k k (CatHJ.idSurjObj k) (CatHJ.natObj l)).ramseyDegreePair_le
    |>.trans_eq (encard_functorHomImage_iter_partialHJ_idSurjObj_eq_one k l)

/-- **Hales–Jewett Theorem**: for all `k, l, r : ℕ`, there exists `m : ℕ` such that for every
`r`-coloring `χ` of all functions `[m] → [-k, 0]`, there exists a variable word `g : [m] → [-k, l]`
surjecting onto `[l]` whose combinatorial space `{f ∘ g | f : [-k, l] → [-k, 0], f|[-k, 0] = id}`
is `χ`-monochromatic. -/
theorem hales_jewett (k l r : ℕ) :
    ∃ m : ℕ, ∀ χ : (natInterval m → intInterval (-(k : ℤ)) 0) → Fin r,
      ∃ g : natInterval m → intInterval (-(k : ℤ)) (l : ℤ),
        natInterval l ⊆ Set.range (fun x ↦ (g x).1) ∧
        ∀ (f₁ f₂ : intInterval (-(k : ℤ)) (l : ℤ) → intInterval (-(k : ℤ)) 0),
          (∀ z : intInterval (-(k : ℤ)) 0,
            (f₁ ⟨z.1, z.2.1, z.2.2.trans (Int.natCast_nonneg l)⟩).1 = z.1) →
          (∀ z : intInterval (-(k : ℤ)) 0,
            (f₂ ⟨z.1, z.2.1, z.2.2.trans (Int.natCast_nonneg l)⟩).1 = z.1) →
          χ (f₁ ∘ g) = χ (f₂ ∘ g) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact ⟨0, fun χ ↦ Fin.elim0 (χ (fun _ ↦ ⟨0, ⟨by omega, le_rfl⟩⟩))⟩
  · have hbound : HasRamseyDegreeBound (CatHJ.idSurjObj k) (CatHJ.natObj l) 1 := by
      rw [← ramseyDegreePair_le_coe_iff, ramseyDegreePair_idSurjObj_natObj_eq_one]; rfl
    obtain ⟨c, hc⟩ := hbound r
    obtain ⟨g_wit, -⟩ := hc (fun _ ↦ ⟨0, hr⟩)
    cases c with
    | surjObj _ => exact g_wit.elim
    | natObj m =>
      refine ⟨m, fun χ ↦ ?_⟩
      let decode (h : CatHJ.idSurjObj k ⟶ CatHJ.natObj m) :
          natInterval m → intInterval (-(k : ℤ)) 0 := fun x ↦
        ⟨h.toFun x - ((k : ℤ) + 1), by
          have hx := mem_natInterval.mp (idHJSurj_codomain k ▸ h.apply_mem_natInterval x)
          rw [mem_intInterval]; push_cast at hx; omega⟩
      let encode (f : intInterval (-(k : ℤ)) (l : ℤ) → intInterval (-(k : ℤ)) 0) :
          CatHJ.idSurjObj k ⟶ CatHJ.natObj l :=
        { toFun := fun s ↦ (f ⟨s.1, ⟨by have := s.2.1; omega, s.2.2⟩⟩).1 + (k : ℤ) + 1
          range_subset := by
            rintro _ ⟨s, rfl⟩; exact ⟨f ⟨s.1, ⟨by have := s.2.1; omega, s.2.2⟩⟩, rfl⟩ }
      obtain ⟨g_hom, hg_hom⟩ := hc (fun h ↦ χ (decode h))
      refine ⟨g_hom.eval, g_hom.natInterval_subset_range, fun f₁ f₂ hf₁ hf₂ ↦ ?_⟩
      have hdec : ∀ (f : intInterval (-(k : ℤ)) (l : ℤ) → intInterval (-(k : ℤ)) 0),
          (∀ z : intInterval (-(k : ℤ)) 0,
            (f ⟨z.1, z.2.1, z.2.2.trans (Int.natCast_nonneg l)⟩).1 = z.1) →
          decode (encode f ≫ g_hom) = f ∘ g_hom.eval := fun f hf ↦ by
        funext x; apply Subtype.ext
        dsimp only [decode, Function.comp_apply, CatHJ.idSurjObj]
        rw [CatHJ.comp_surj_nat_nat_toFun]
        by_cases hu : (g_hom.eval x).1 ≤ 0
        · rw [concatNegPosFun_apply_nonpos _ _ _ hu, idHJSurj_toFun]
          have hfx := hf ⟨(g_hom.eval x).1, ⟨(g_hom.eval x).2.1, hu⟩⟩
          have heq : (⟨(g_hom.eval x).1, (g_hom.eval x).2.1,
              hu.trans (Int.natCast_nonneg l)⟩ : intInterval (-(k : ℤ)) (l : ℤ)) = g_hom.eval x :=
            Subtype.ext rfl
          rw [heq] at hfx; omega
        · have hu' : 1 ≤ (g_hom.eval x).1 := by omega
          rw [concatNegPosFun_apply_pos _ _ _ hu']
          dsimp only [encode]
          have heq : (⟨(g_hom.eval x).1, ⟨by omega, (g_hom.eval x).2.2⟩⟩ :
              intInterval (-(k : ℤ)) (l : ℤ)) = g_hom.eval x := Subtype.ext rfl
          rw [heq]; omega
      rw [← hdec f₁ hf₁, ← hdec f₂ hf₂]
      rw [Nat.cast_one, Set.encard_le_one_iff] at hg_hom
      exact hg_hom _ _ ⟨encode f₁, rfl⟩ ⟨encode f₂, rfl⟩

end HalesJewettTheorem

end Papers.arxiv_2205_10446
