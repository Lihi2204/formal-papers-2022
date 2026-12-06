module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Longjiang Qu, Kangquan Li, "More infinite
   classes of APN-like Power Functions", arXiv:2209.13456 (v1),
   https://arxiv.org/abs/2209.13456. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Finite.DifferentialUniformity

import PaperLib.Algebra.CharP.Two

/-!
# Definitions and Differential Uniformity API for APN-like Power Functions

This module formalizes the cryptographic definitions of Section 1 (Introduction) of Longjiang Qu
and Kangquan Li, *"More infinite classes of APN-like Power Functions"* (`arXiv:2209.13456v1`),
built on the canonical shared carriers `Function.addDeriv`, `Function.diffTableCount`,
`Function.differentialUniformity`, `Function.IsDiffUniform`, and `Function.IsAPN` from
`PaperLib.FieldTheory.Finite.DifferentialUniformity`:

1. **Characteristic-$2$ and power-function differential API**:
   bridges `Function.diffTableCount`, `Function.differentialUniformity`, and `Function.IsAPN` to
   characteristic-$2$ additive differences $F(x + a) + F(x) = b$, proves fiber parity
   (`even_diffTableCount`), exact pair characterization (`diffTableCount_le_two_iff`), and the
   power-function scaling reduction to $a = 1$ (`diffTableCount_pow_eq`,
   `differentialUniformity_pow_eq`, `isAPN_pow_iff`).
2. **Locally-APN, partial $x_0$-APN, $0$-APN, and boomerang uniformity**:
   defines `IsLocallyAPN`, `IsPartialAPN`, `IsZeroAPN`, `boomerangCount`, and
   `boomerangUniformity`, proves `isLocallyAPN_of_isAPN`, `isPartialAPN_of_isAPN`,
   `isZeroAPN_of_isAPN`, the power-function reductions `isPartialAPN_pow_iff_one`,
   `isZeroAPN_pow_iff`, `boomerangCount_pow_eq`, and `boomerangUniformity_pow_eq`, and provides
   concrete positive and negative sanity witnesses over `GaloisField 2 2`.

## Main declarations

* `diffTableCount_eq_natCard_add`, `diffTableCount_eq_card_filter_add`, `diffTableCount_pow_eq`,
  `even_diffTableCount`, `diffTableCount_le_two_iff`, `diffTableCount_one_le_two_iff`.
* `differentialUniformity_le_iff`, `differentialUniformity_eq_iff`,
  `differentialUniformity_pow_eq`, `differentialUniformity_pow_le_iff`,
  `differentialUniformity_pow_eq_iff`, `isAPN_iff_differentialUniformity_eq_two`,
  `isAPN_iff_differentialUniformity_le_two`, `isAPN_pow_iff`.
* `IsLocallyAPN`, `isLocallyAPN_def`, `isLocallyAPN_iff`, `isLocallyAPN_of_isAPN`,
  `isLocallyAPN_pow_iff_forall_ne`.
* `IsPartialAPN`, `isPartialAPN_def`, `isPartialAPN_iff`, `isPartialAPN_of_isAPN`,
  `isPartialAPN_pow_iff_one`, `IsZeroAPN`, `isZeroAPN_def`, `isZeroAPN_iff`,
  `isZeroAPN_of_isAPN`, `isZeroAPN_pow_iff`.
* `boomerangCount`, `boomerangCount_def`, `boomerangCount_apply`, `boomerangCount_pow_eq`,
  `boomerangUniformity`, `boomerangUniformity_def`, `boomerangCount_le_boomerangUniformity`,
  `boomerangUniformity_le_iff`, `boomerangUniformity_eq_iff`, `boomerangUniformity_pow_eq`,
  `boomerangUniformity_pow_le_iff`, `boomerangUniformity_pow_eq_iff`.
* `isLocallyAPN_cube_galoisField_two_two`, `isZeroAPN_cube_galoisField_two_two`,
  `not_isZeroAPN_sq_galoisField_two_two`.

## Source correspondence

* Paper: Longjiang Qu and Kangquan Li, *"More infinite classes of APN-like Power Functions"*,
  `arXiv:2209.13456v1` (`More_APN-like_Power_Functions.tex`).
* Section 1 (Introduction, lines 108–197):
  * Differential uniformity $\delta_F$ and APN functions (lines 108–109): canonical
    `Function.diffTableCount`, `Function.differentialUniformity`, `Function.IsAPN`, together with
    `diffTableCount_pow_eq`, `differentialUniformity_pow_eq`, `isAPN_pow_iff`.
  * Locally-APN functions (line 138): `IsLocallyAPN`, `isLocallyAPN_of_isAPN`,
    `isLocallyAPN_pow_iff_forall_ne`.
  * Partial $x_0$-APN and $0$-APN functions (lines 161–163): `IsPartialAPN`,
    `isPartialAPN_of_isAPN`, `isPartialAPN_pow_iff_one`, `IsZeroAPN`, `isZeroAPN_of_isAPN`,
    `isZeroAPN_pow_iff`.
  * Boomerang uniformity $\Delta_F$ (lines 186–194): `boomerangCount`,
    `boomerangCount_pow_eq`, `boomerangUniformity`, `boomerangUniformity_pow_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_13456

open Finset

/-! ### 1. Characteristic-$2$ and Power-Function Differential Uniformity API -/

section Differential

variable {K : Type*} [Field K]

/-- Over a field $K$ of characteristic $2$, `Function.diffTableCount F a b` counts solutions
$x \in K$ to the additive equation $F(x + a) + F(x) = b$. -/
theorem diffTableCount_eq_natCard_add [CharP K 2] (F : K → K) (a b : K) :
    Function.diffTableCount F a b = Nat.card {x : K // F (x + a) + F x = b} := by
  rw [Function.diffTableCount_def]
  simp_rw [Function.addDeriv_eq_add_charTwo]

/-- Over a `Fintype` field $K$ of characteristic $2$ with decidable equality,
`Function.diffTableCount F a b` equals the cardinality of the filtered finset
`{x ∈ univ | F (x + a) + F x = b}`. -/
theorem diffTableCount_eq_card_filter_add [Fintype K] [DecidableEq K] [CharP K 2]
    (F : K → K) (a b : K) :
    Function.diffTableCount F a b = #(univ.filter fun x : K ↦ F (x + a) + F x = b) := by
  rw [Function.diffTableCount_eq_card_filter]
  simp_rw [Function.addDeriv_eq_add_charTwo]

/-- For a power function $F(x) = x^d$ over a field $K$ and any nonzero difference $a \neq 0$, the
scaling bijection $x \mapsto x / a$ identifies `Function.diffTableCount (fun x ↦ x ^ d) a b` with
`Function.diffTableCount (fun x ↦ x ^ d) 1 (b / a ^ d)`. -/
theorem diffTableCount_pow_eq {d : ℕ} {a : K} (ha : a ≠ 0) (b : K) :
    Function.diffTableCount (fun x : K ↦ x ^ d) a b =
      Function.diffTableCount (fun x : K ↦ x ^ d) 1 (b / a ^ d) := by
  have had : a ^ d ≠ 0 := pow_ne_zero d ha
  have hrel (x : K) :
      (x + a) ^ d - x ^ d = b ↔ (x / a + 1) ^ d - (x / a) ^ d = b / a ^ d := by
    have hmul : ((x / a + 1) ^ d - (x / a) ^ d) * a ^ d = (x + a) ^ d - x ^ d := by
      rw [sub_mul, ← mul_pow, ← mul_pow, add_mul, one_mul, div_mul_cancel₀ _ ha]
    rw [← hmul, eq_div_iff had]
  rw [Function.diffTableCount_def, Function.diffTableCount_def]
  simp_rw [Function.addDeriv_apply]
  refine Nat.card_congr
    { toFun := fun ⟨x, hx⟩ ↦ ⟨x / a, (hrel x).mp hx⟩
      invFun := fun ⟨y, hy⟩ ↦ ⟨y * a, (hrel (y * a)).mpr (by simpa [mul_div_cancel_right₀ y ha])⟩
      left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (div_mul_cancel₀ x ha)
      right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (mul_div_cancel_right₀ y ha) }

private lemma bddAbove_diffTableCount_set [Finite K] (F : K → K) :
    BddAbove {k : ℕ | ∃ a ≠ (0 : K), ∃ b : K, Function.diffTableCount F a b = k} := by
  refine ⟨Nat.card K, ?_⟩
  rintro k ⟨a, -, b, rfl⟩
  exact Function.diffTableCount_le_card F a b

private lemma nonempty_diffTableCount_set (F : K → K) :
    {k : ℕ | ∃ a ≠ (0 : K), ∃ b : K, Function.diffTableCount F a b = k}.Nonempty :=
  ⟨Function.diffTableCount F 1 (Function.addDeriv F 1 0), 1, one_ne_zero,
    Function.addDeriv F 1 0, rfl⟩

/-- Over a finite field $K$, `Function.differentialUniformity F ≤ m` if and only if
`Function.diffTableCount F a b ≤ m` for every $a \neq 0$ and $b \in K$. -/
theorem differentialUniformity_le_iff [Finite K] (F : K → K) (m : ℕ) :
    Function.differentialUniformity F ≤ m ↔
      ∀ a : K, a ≠ 0 → ∀ b : K, Function.diffTableCount F a b ≤ m :=
  ⟨fun h _ ha b ↦ (Function.le_differentialUniformity F ha b).trans h,
    Function.differentialUniformity_le⟩

/-- Over a finite field $K$, `Function.differentialUniformity F = m` if and only if every
`Function.diffTableCount F a b` ($a \neq 0$) is at most $m$ and some pair $(a, b)$ with $a \neq 0$
achieves `Function.diffTableCount F a b = m`. -/
theorem differentialUniformity_eq_iff [Finite K] (F : K → K) (m : ℕ) :
    Function.differentialUniformity F = m ↔
      (∀ a : K, a ≠ 0 → ∀ b : K, Function.diffTableCount F a b ≤ m) ∧
        ∃ a : K, a ≠ 0 ∧ ∃ b : K, Function.diffTableCount F a b = m := by
  refine ⟨fun h ↦ ?_, fun ⟨hle, a, ha, b, hab⟩ ↦ ?_⟩
  · refine ⟨(differentialUniformity_le_iff F m).mp h.le, ?_⟩
    rw [← h, Function.differentialUniformity_def]
    exact Nat.sSup_mem (nonempty_diffTableCount_set F) (bddAbove_diffTableCount_set F)
  · refine le_antisymm ((differentialUniformity_le_iff F m).mpr hle) ?_
    rw [← hab]
    exact Function.le_differentialUniformity F ha b

/-- For a power function $F(x) = x^d$, `Function.differentialUniformity` reduces to the supremum
of `Function.diffTableCount (fun x ↦ x ^ d) 1 b` at $a = 1$ over all $b \in K$. -/
theorem differentialUniformity_pow_eq (d : ℕ) :
    Function.differentialUniformity (fun x : K ↦ x ^ d) =
      sSup {k : ℕ | ∃ b : K, Function.diffTableCount (fun x : K ↦ x ^ d) 1 b = k} := by
  rw [Function.differentialUniformity_def]
  congr 1
  ext k
  simp only [Set.mem_ofPred_eq]
  refine ⟨?_, fun ⟨b, hb⟩ ↦ ⟨1, one_ne_zero, b, hb⟩⟩
  rintro ⟨a, ha, b, rfl⟩
  exact ⟨b / a ^ d, (diffTableCount_pow_eq ha b).symm⟩

/-- Over a finite field $K$, the differential uniformity of $x \mapsto x^d$ is at most $m$ if and
only if `Function.diffTableCount (fun x ↦ x ^ d) 1 b ≤ m` for every $b \in K$. -/
theorem differentialUniformity_pow_le_iff [Finite K] (d m : ℕ) :
    Function.differentialUniformity (fun x : K ↦ x ^ d) ≤ m ↔
      ∀ b : K, Function.diffTableCount (fun x : K ↦ x ^ d) 1 b ≤ m := by
  rw [differentialUniformity_le_iff]
  refine ⟨fun h b ↦ h 1 one_ne_zero b, fun h a ha b ↦ ?_⟩
  rw [diffTableCount_pow_eq ha b]
  exact h (b / a ^ d)

/-- Over a finite field $K$, the differential uniformity of $x \mapsto x^d$ equals $m$ if and only
if `Function.diffTableCount (fun x ↦ x ^ d) 1 b ≤ m` for all $b \in K$ and equals $m$ for some
$b \in K$. -/
theorem differentialUniformity_pow_eq_iff [Finite K] (d m : ℕ) :
    Function.differentialUniformity (fun x : K ↦ x ^ d) = m ↔
      (∀ b : K, Function.diffTableCount (fun x : K ↦ x ^ d) 1 b ≤ m) ∧
        ∃ b : K, Function.diffTableCount (fun x : K ↦ x ^ d) 1 b = m := by
  rw [differentialUniformity_eq_iff, ← differentialUniformity_le_iff,
    differentialUniformity_pow_le_iff]
  refine and_congr_right fun _ ↦ ⟨?_, fun ⟨b, hb⟩ ↦ ⟨1, one_ne_zero, b, hb⟩⟩
  rintro ⟨a, ha, b, rfl⟩
  exact ⟨b / a ^ d, (diffTableCount_pow_eq ha b).symm⟩

/-- Over any field $K$ (which is automatically nontrivial), `Function.IsAPN F` holds if and only
if `Function.differentialUniformity F = 2`. -/
theorem isAPN_iff_differentialUniformity_eq_two {F : K → K} :
    Function.IsAPN F ↔ Function.differentialUniformity F = 2 := by
  rw [Function.isAPN_iff, Function.isDiffUniform_iff]
  exact and_iff_right inferInstance

private lemma even_card_of_fixed_point_free_involution {α : Type*}
    (f : α → α) (hinv : Function.Involutive f) :
    ∀ s : Finset α, (∀ x ∈ s, f x ∈ s ∧ f x ≠ x) → Even #s := by
  classical
  intro s
  induction s using Finset.strongInduction with
  | H s ih =>
    intro hs
    by_cases hne : s.Nonempty
    · obtain ⟨x, hx⟩ := hne
      have hfx_mem : f x ∈ s := (hs x hx).1
      have hfx_ne : f x ≠ x := (hs x hx).2
      have hfx_erase : f x ∈ s.erase x := mem_erase.mpr ⟨hfx_ne, hfx_mem⟩
      let s' : Finset α := (s.erase x).erase (f x)
      have hssub : s' ⊂ s := (erase_ssubset hfx_erase).trans (erase_ssubset hx)
      have hs' : ∀ y ∈ s', f y ∈ s' ∧ f y ≠ y := by
        intro y hy
        have hy1 : y ≠ f x ∧ y ∈ s.erase x := mem_erase.mp hy
        have hy2 : y ≠ x ∧ y ∈ s := mem_erase.mp hy1.2
        have hfy_ne_x : f y ≠ x := fun h ↦ hy1.1 (by rw [← h, hinv y])
        have hfy_ne_fx : f y ≠ f x := fun h ↦ hy2.1 (hinv.injective h)
        exact ⟨mem_erase.mpr ⟨hfy_ne_fx, mem_erase.mpr ⟨hfy_ne_x, (hs y hy2.2).1⟩⟩, (hs y hy2.2).2⟩
      have hcard : #s = #s' + 2 := by
        have h1 : #(s.erase x) + 1 = #s := card_erase_add_one hx
        have h2 : #s' + 1 = #(s.erase x) := card_erase_add_one hfx_erase
        omega
      rw [hcard]
      exact (ih s' hssub hs').add even_two
    · rw [not_nonempty_iff_eq_empty.mp hne, card_empty]
      exact Even.zero

/-- Over a finite field $K$ of characteristic $2$, for every $F : K \to K$, nonzero $a \neq 0$, and
$b \in K$, the solution count `Function.diffTableCount F a b` is even, because translation
$x \mapsto x + a$ is a fixed-point-free involution on the solution set. -/
theorem even_diffTableCount [Finite K] [CharP K 2] (F : K → K) {a : K} (ha : a ≠ 0) (b : K) :
    Even (Function.diffTableCount F a b) := by
  classical
  let _ := Fintype.ofFinite K
  rw [diffTableCount_eq_card_filter_add]
  refine even_card_of_fixed_point_free_involution (fun x : K ↦ x + a)
    (fun x ↦ by dsimp only; rw [add_assoc, TauCeti.add_self_eq_zero_of_charTwo K a, add_zero])
    (univ.filter fun x : K ↦ F (x + a) + F x = b) ?_
  intro x hx
  rw [mem_filter] at hx
  refine ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, (CharTwo.ne_add_of_ne_zero ha x).symm⟩
  rw [add_assoc, TauCeti.add_self_eq_zero_of_charTwo K a, add_zero, add_comm (F x), hx.2]

/-- Over a finite field $K$ of characteristic $2$, `Function.diffTableCount F a b ≤ 2` ($a \neq 0$)
holds if and only if any two solutions $x, y$ to $F(z + a) + F(z) = b$ satisfy $y = x$ or
$y = x + a$. -/
theorem diffTableCount_le_two_iff [Finite K] [CharP K 2] (F : K → K) {a : K} (ha : a ≠ 0) (b : K) :
    Function.diffTableCount F a b ≤ 2 ↔
      ∀ x y : K, F (x + a) + F x = b → F (y + a) + F y = b → y = x ∨ y = x + a := by
  classical
  let _ := Fintype.ofFinite K
  rw [diffTableCount_eq_card_filter_add]
  set S : Finset K := univ.filter fun x : K ↦ F (x + a) + F x = b
  refine ⟨fun hle x y hx hy ↦ ?_, fun hpair ↦ ?_⟩
  · have hxS : x ∈ S := mem_filter.mpr ⟨mem_univ _, hx⟩
    have hxaS : x + a ∈ S := mem_filter.mpr ⟨mem_univ _, by
      rw [add_assoc, TauCeti.add_self_eq_zero_of_charTwo K a, add_zero, add_comm (F x), hx]⟩
    have hyS : y ∈ S := mem_filter.mpr ⟨mem_univ _, hy⟩
    by_contra! hne
    have hsub : ({x, x + a, y} : Finset K) ⊆ S := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact hxS
      · exact hxaS
      · exact hyS
    have hcard3 : #({x, x + a, y} : Finset K) = 3 := by
      have h1 : x ∉ ({x + a, y} : Finset K) := by
        simp [CharTwo.ne_add_of_ne_zero ha x, hne.1.symm]
      have h2 : x + a ∉ ({y} : Finset K) := by simp [hne.2.symm]
      rw [card_insert_of_notMem h1, card_insert_of_notMem h2, card_singleton]
    have h3le : 3 ≤ #S := hcard3 ▸ card_le_card hsub
    omega
  · by_cases hne : S.Nonempty
    · obtain ⟨x, hx⟩ := hne
      have hsub : S ⊆ ({x, x + a} : Finset K) := fun y hy ↦ by
        simp only [mem_insert, mem_singleton]
        exact hpair x y (mem_filter.mp hx).2 (mem_filter.mp hy).2
      exact (card_le_card hsub).trans card_le_two
    · rw [not_nonempty_iff_eq_empty.mp hne, card_empty]
      exact Nat.zero_le 2

/-- Specialization of `diffTableCount_le_two_iff` to $a = 1$: `Function.diffTableCount F 1 b ≤ 2`
holds if and only if any two solutions $x, y$ to $F(z + 1) + F(z) = b$ satisfy $y = x$ or
$y = x + 1$. -/
theorem diffTableCount_one_le_two_iff [Finite K] [CharP K 2] (F : K → K) (b : K) :
    Function.diffTableCount F 1 b ≤ 2 ↔
      ∀ x y : K, F (x + 1) + F x = b → F (y + 1) + F y = b → y = x ∨ y = x + 1 :=
  diffTableCount_le_two_iff F one_ne_zero b

/-- Over a finite field $K$ of characteristic $2$, `Function.IsAPN F` holds if and only if
`Function.differentialUniformity F ≤ 2`. -/
theorem isAPN_iff_differentialUniformity_le_two [Finite K] [CharP K 2] {F : K → K} :
    Function.IsAPN F ↔ Function.differentialUniformity F ≤ 2 := by
  rw [isAPN_iff_differentialUniformity_eq_two]
  exact ⟨fun h ↦ h.le, fun h ↦ le_antisymm h
    (Function.two_le_differentialUniformity
      (TauCeti.add_self_eq_zero_of_charTwo K) (TauCeti.add_self_eq_zero_of_charTwo K) F)⟩

/-- Over a finite field $K$ of characteristic $2$, a power function $F(x) = x^d$ is APN if and only
if the equation $(x + 1)^d + x^d = b$ has at most two solutions in $K$ for every $b \in K$. -/
theorem isAPN_pow_iff [Finite K] [CharP K 2] {d : ℕ} :
    Function.IsAPN (fun x : K ↦ x ^ d) ↔
      ∀ b : K, Function.diffTableCount (fun x : K ↦ x ^ d) 1 b ≤ 2 := by
  rw [isAPN_iff_differentialUniformity_le_two, differentialUniformity_pow_le_iff]

/-! ### 2. Locally-APN, Partial $x_0$-APN, $0$-APN, and Boomerang Uniformity -/

/-- A function $F : K \to K$ is *locally-APN* if for every $b \in K \setminus \{0, 1\}$, the
equation $F(x + 1) - F(x) = b$ (equivalently $F(x + 1) + F(x) = b$ in characteristic $2$) has at
most two solutions in $K$. -/
def IsLocallyAPN (F : K → K) : Prop :=
  ∀ b : K, b ≠ 0 → b ≠ 1 → Function.diffTableCount F 1 b ≤ 2

/-- Definitional expansion of `IsLocallyAPN`. -/
theorem isLocallyAPN_def (F : K → K) :
    IsLocallyAPN F = (∀ b : K, b ≠ 0 → b ≠ 1 → Function.diffTableCount F 1 b ≤ 2) := by rfl

/-- Characterization of `IsLocallyAPN`. -/
@[simp, grind =]
theorem isLocallyAPN_iff {F : K → K} :
    IsLocallyAPN F ↔ ∀ b : K, b ≠ 0 → b ≠ 1 → Function.diffTableCount F 1 b ≤ 2 := by
  exact Iff.rfl

/-- Every APN function over a finite field $K$ is locally-APN. -/
theorem isLocallyAPN_of_isAPN [Finite K] {F : K → K} (h : Function.IsAPN F) : IsLocallyAPN F :=
  fun b _ _ ↦ (differentialUniformity_le_iff F 2).mp
    (isAPN_iff_differentialUniformity_eq_two.mp h).le 1 one_ne_zero b

/-- A power function $F(x) = x^d$ is locally-APN if and only if for every $a \neq 0$ and every
$b \notin \{0, a^d\}$, `Function.diffTableCount (fun x ↦ x ^ d) a b ≤ 2`. -/
theorem isLocallyAPN_pow_iff_forall_ne {d : ℕ} :
    IsLocallyAPN (fun x : K ↦ x ^ d) ↔
      ∀ a : K, a ≠ 0 → ∀ b : K, b ≠ 0 → b ≠ a ^ d →
        Function.diffTableCount (fun x : K ↦ x ^ d) a b ≤ 2 := by
  rw [isLocallyAPN_iff]
  refine ⟨fun h a ha b hb0 hba ↦ ?_, fun h b hb0 hb1 ↦ ?_⟩
  · have had : a ^ d ≠ 0 := pow_ne_zero d ha
    rw [diffTableCount_pow_eq ha b]
    exact h (b / a ^ d) (div_ne_zero hb0 had) (fun h1 ↦ hba ((div_eq_one_iff_eq had).mp h1))
  · simpa using h 1 one_ne_zero b hb0 (by simpa using hb1)

/-- For a fixed $x_0 \in K$, a function $F : K \to K$ is *(partial) $x_0$-APN* if every pair
$(x, y) \in K \times K$ satisfying $F(x_0) + F(x) + F(y) + F(x_0 + x + y) = 0$ lies on the curve
$(x_0 + x)(x_0 + y)(x + y) = 0$. -/
def IsPartialAPN (F : K → K) (x₀ : K) : Prop :=
  ∀ x y : K, F x₀ + F x + F y + F (x₀ + x + y) = 0 → (x₀ + x) * (x₀ + y) * (x + y) = 0

/-- Definitional expansion of `IsPartialAPN`. -/
theorem isPartialAPN_def (F : K → K) (x₀ : K) :
    IsPartialAPN F x₀ =
      (∀ x y : K, F x₀ + F x + F y + F (x₀ + x + y) = 0 → (x₀ + x) * (x₀ + y) * (x + y) = 0) := by
  rfl

/-- Characterization of `IsPartialAPN`. -/
@[simp, grind =]
theorem isPartialAPN_iff {F : K → K} {x₀ : K} :
    IsPartialAPN F x₀ ↔
      ∀ x y : K, F x₀ + F x + F y + F (x₀ + x + y) = 0 → (x₀ + x) * (x₀ + y) * (x + y) = 0 := by
  exact Iff.rfl

/-- Over a finite field $K$ of characteristic $2$, every APN function $F : K \to K$ is partial
$x_0$-APN for every $x_0 \in K$. -/
theorem isPartialAPN_of_isAPN [Finite K] [CharP K 2] {F : K → K} (h : Function.IsAPN F) (x₀ : K) :
    IsPartialAPN F x₀ := by
  intro x y hsum
  have hchar := (Function.isAPN_iff_add_eq_zero
    (TauCeti.add_self_eq_zero_of_charTwo K) (TauCeti.add_self_eq_zero_of_charTwo K)).mp h
  have hsum' : F x₀ + F x + F y + F (x₀ + x + y) = 0 := hsum
  rcases (hchar x₀ x y).mp hsum' with rfl | rfl | rfl
  · rw [TauCeti.add_self_eq_zero_of_charTwo K, zero_mul, zero_mul]
  · rw [TauCeti.add_self_eq_zero_of_charTwo K, mul_zero, zero_mul]
  · rw [TauCeti.add_self_eq_zero_of_charTwo K, mul_zero]

/-- For a power function $F(x) = x^d$ over a field $K$ and any nonzero $x_0 \neq 0$, partial
$x_0$-APN-ness is equivalent to partial $1$-APN-ness (Section 1, line 163). -/
theorem isPartialAPN_pow_iff_one {d : ℕ} {x₀ : K} (hx₀ : x₀ ≠ 0) :
    IsPartialAPN (fun x : K ↦ x ^ d) x₀ ↔ IsPartialAPN (fun x : K ↦ x ^ d) 1 := by
  have hx₀d : x₀ ^ d ≠ 0 := pow_ne_zero d hx₀
  have hscale (u v : K) :
      ((1 : K) ^ d + u ^ d + v ^ d + (1 + u + v) ^ d = 0 ↔
        x₀ ^ d + (x₀ * u) ^ d + (x₀ * v) ^ d + (x₀ + x₀ * u + x₀ * v) ^ d = 0) ∧
      (((1 + u) * (1 + v) * (u + v) = 0) ↔
        (x₀ + x₀ * u) * (x₀ + x₀ * v) * (x₀ * u + x₀ * v) = 0) := by
    refine ⟨?_, ?_⟩
    · have h1 : x₀ ^ d * (1 ^ d + u ^ d + v ^ d + (1 + u + v) ^ d) =
          x₀ ^ d + (x₀ * u) ^ d + (x₀ * v) ^ d + (x₀ + x₀ * u + x₀ * v) ^ d := by
        rw [one_pow, mul_add, mul_add, mul_add, mul_one, ← mul_pow, ← mul_pow, ← mul_pow]
        ring
      exact (mul_eq_zero_iff_left hx₀d).symm.trans (by rw [h1])
    · have h2 : x₀ ^ 3 * ((1 + u) * (1 + v) * (u + v)) =
          (x₀ + x₀ * u) * (x₀ + x₀ * v) * (x₀ * u + x₀ * v) := by ring
      exact (mul_eq_zero_iff_left (pow_ne_zero 3 hx₀)).symm.trans (by rw [h2])
  rw [isPartialAPN_iff, isPartialAPN_iff]
  refine ⟨fun h u v heq ↦ (hscale u v).2.mpr (h (x₀ * u) (x₀ * v) ((hscale u v).1.mp heq)),
    fun h x y heq ↦ ?_⟩
  have hx : x₀ * (x / x₀) = x := mul_div_cancel₀ x hx₀
  have hy : x₀ * (y / x₀) = y := mul_div_cancel₀ y hx₀
  have h1 := h (x / x₀) (y / x₀) ((hscale (x / x₀) (y / x₀)).1.mpr (by rwa [hx, hy]))
  have h2 := (hscale (x / x₀) (y / x₀)).2.mp h1
  rwa [hx, hy] at h2

/-- A function $F : K \to K$ is *$0$-APN* if it is partial $0$-APN (`IsPartialAPN F 0`). -/
def IsZeroAPN (F : K → K) : Prop :=
  IsPartialAPN F 0

/-- Definitional expansion of `IsZeroAPN`. -/
theorem isZeroAPN_def (F : K → K) : IsZeroAPN F = IsPartialAPN F 0 := by rfl

/-- Characterization of `IsZeroAPN`. -/
@[simp, grind =]
theorem isZeroAPN_iff {F : K → K} : IsZeroAPN F ↔ IsPartialAPN F 0 := by exact Iff.rfl

/-- Over a finite field $K$ of characteristic $2$, every APN function is $0$-APN. -/
theorem isZeroAPN_of_isAPN [Finite K] [CharP K 2] {F : K → K} (h : Function.IsAPN F) :
    IsZeroAPN F :=
  isPartialAPN_of_isAPN h 0

/-- Over a field $K$ of characteristic $2$, a power function $F(x) = x^d$ with $d > 0$ is $0$-APN
if and only if the equation $(x + 1)^d + x^d + 1 = 0$ has no solution in $K \setminus \{0, 1\}$. -/
theorem isZeroAPN_pow_iff [CharP K 2] {d : ℕ} (hd : 0 < d) :
    IsZeroAPN (fun x : K ↦ x ^ d) ↔
      ∀ x : K, x ≠ 0 → x ≠ 1 → (x + 1) ^ d + x ^ d + 1 ≠ 0 := by
  rw [isZeroAPN_iff, isPartialAPN_iff]
  simp only [zero_pow hd.ne', zero_add]
  refine ⟨fun h x hx0 hx1 heq ↦ ?_, fun h x y heq ↦ ?_⟩
  · have hsum : x ^ d + 1 ^ d + (x + 1) ^ d = 0 := by
      rw [one_pow]
      calc x ^ d + 1 + (x + 1) ^ d = (x + 1) ^ d + x ^ d + 1 := by abel
        _ = 0 := heq
    have hprod := h x 1 hsum
    rw [mul_one, mul_eq_zero] at hprod
    rcases hprod with h0 | h1
    · exact hx0 h0
    · exact hx1 ((TauCeti.add_eq_zero_iff_eq_of_charTwo K).mp h1)
  · by_contra hprod
    have hxy0 : x * y ≠ 0 := left_ne_zero_of_mul hprod
    have hx0 : x ≠ 0 := left_ne_zero_of_mul hxy0
    have hy0 : y ≠ 0 := right_ne_zero_of_mul hxy0
    have hxy : x + y ≠ 0 := right_ne_zero_of_mul hprod
    have hdiv0 : x / y ≠ 0 := div_ne_zero hx0 hy0
    have hdiv1 : x / y ≠ 1 := fun h1 ↦
      hxy ((TauCeti.add_eq_zero_iff_eq_of_charTwo K).mpr ((div_eq_one_iff_eq hy0).mp h1))
    apply h (x / y) hdiv0 hdiv1
    apply mul_right_cancel₀ (pow_ne_zero d hy0)
    rw [zero_mul, add_mul, add_mul, one_mul, ← mul_pow, ← mul_pow, add_mul, one_mul,
      div_mul_cancel₀ x hy0]
    calc (x + y) ^ d + x ^ d + y ^ d = x ^ d + y ^ d + (x + y) ^ d := by abel
      _ = 0 := heq

/-- The number of solutions $(x, y) \in K \times K$ to the boomerang equation system
$F(x + a) + F(y + a) = b$ and $F(x) + F(y) = b$. -/
noncomputable def boomerangCount (F : K → K) (a b : K) : ℕ :=
  Nat.card {p : K × K // F (p.1 + a) + F (p.2 + a) = b ∧ F p.1 + F p.2 = b}

/-- Definitional expansion of `boomerangCount`. -/
theorem boomerangCount_def (F : K → K) (a b : K) :
    boomerangCount F a b =
      Nat.card {p : K × K // F (p.1 + a) + F (p.2 + a) = b ∧ F p.1 + F p.2 = b} := by rfl

/-- Evaluation formula for `boomerangCount`. -/
@[simp, grind =]
theorem boomerangCount_apply (F : K → K) (a b : K) :
    boomerangCount F a b =
      Nat.card {p : K × K // F (p.1 + a) + F (p.2 + a) = b ∧ F p.1 + F p.2 = b} := by rfl

/-- For a power function $F(x) = x^d$ and any nonzero $a \neq 0$, coordinate scaling
$(x, y) \mapsto (x / a, y / a)$ identifies `boomerangCount (fun x ↦ x ^ d) a b` with
`boomerangCount (fun x ↦ x ^ d) 1 (b / a ^ d)`. -/
theorem boomerangCount_pow_eq {d : ℕ} {a : K} (ha : a ≠ 0) (b : K) :
    boomerangCount (fun x : K ↦ x ^ d) a b =
      boomerangCount (fun x : K ↦ x ^ d) 1 (b / a ^ d) := by
  have had : a ^ d ≠ 0 := pow_ne_zero d ha
  have hrel (x y : K) :
      ((x + a) ^ d + (y + a) ^ d = b ∧ x ^ d + y ^ d = b) ↔
        ((x / a + 1) ^ d + (y / a + 1) ^ d = b / a ^ d ∧
          (x / a) ^ d + (y / a) ^ d = b / a ^ d) := by
    have h1 : (x + a) ^ d + (y + a) ^ d = b ↔
        (x / a + 1) ^ d + (y / a + 1) ^ d = b / a ^ d := by
      have hmul : ((x / a + 1) ^ d + (y / a + 1) ^ d) * a ^ d = (x + a) ^ d + (y + a) ^ d := by
        rw [add_mul, ← mul_pow, ← mul_pow, add_mul, add_mul, one_mul,
          div_mul_cancel₀ _ ha, div_mul_cancel₀ _ ha]
      rw [← hmul, eq_div_iff had]
    have h2 : x ^ d + y ^ d = b ↔ (x / a) ^ d + (y / a) ^ d = b / a ^ d := by
      have hmul : ((x / a) ^ d + (y / a) ^ d) * a ^ d = x ^ d + y ^ d := by
        rw [add_mul, ← mul_pow, ← mul_pow, div_mul_cancel₀ _ ha, div_mul_cancel₀ _ ha]
      rw [← hmul, eq_div_iff had]
    exact and_congr h1 h2
  rw [boomerangCount_def, boomerangCount_def]
  refine Nat.card_congr
    { toFun := fun ⟨p, hp⟩ ↦ ⟨(p.1 / a, p.2 / a), (hrel p.1 p.2).mp hp⟩
      invFun := fun ⟨q, hq⟩ ↦
        ⟨(q.1 * a, q.2 * a), (hrel (q.1 * a) (q.2 * a)).mpr
          (by simpa [mul_div_cancel_right₀ _ ha] using hq)⟩
      left_inv := fun ⟨⟨x, y⟩, _⟩ ↦
        Subtype.ext (Prod.ext (div_mul_cancel₀ x ha) (div_mul_cancel₀ y ha))
      right_inv := fun ⟨⟨x, y⟩, _⟩ ↦
        Subtype.ext (Prod.ext (mul_div_cancel_right₀ x ha) (mul_div_cancel_right₀ y ha)) }

/-- The *boomerang uniformity* $\Delta_F$ of a function $F : K \to K$ (in the permutation-free
formulation of Li, Qu, Wang, and Li), defined as the supremum of `boomerangCount F a b` over all
nonzero $a, b \in K^\times$. -/
noncomputable def boomerangUniformity (F : K → K) : ℕ :=
  sSup {k : ℕ | ∃ a : K, a ≠ 0 ∧ ∃ b : K, b ≠ 0 ∧ boomerangCount F a b = k}

/-- Definitional expansion of `boomerangUniformity`. -/
theorem boomerangUniformity_def (F : K → K) :
    boomerangUniformity F =
      sSup {k : ℕ | ∃ a : K, a ≠ 0 ∧ ∃ b : K, b ≠ 0 ∧ boomerangCount F a b = k} := by rfl

private lemma bddAbove_boomerangCount_set [Finite K] (F : K → K) :
    BddAbove {k : ℕ | ∃ a : K, a ≠ 0 ∧ ∃ b : K, b ≠ 0 ∧ boomerangCount F a b = k} := by
  classical
  let _ := Fintype.ofFinite K
  refine ⟨Nat.card (K × K), ?_⟩
  rintro k ⟨a, -, b, -, rfl⟩
  rw [boomerangCount_def, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Fintype.card_subtype_le _

private lemma nonempty_boomerangCount_set (F : K → K) :
    {k : ℕ | ∃ a : K, a ≠ 0 ∧ ∃ b : K, b ≠ 0 ∧ boomerangCount F a b = k}.Nonempty :=
  ⟨boomerangCount F 1 1, 1, one_ne_zero, 1, one_ne_zero, rfl⟩

/-- Over a finite field $K$, every `boomerangCount F a b` with $a \neq 0$ and $b \neq 0$ is bounded
above by `boomerangUniformity F`. -/
theorem boomerangCount_le_boomerangUniformity [Finite K] (F : K → K) {a b : K} (ha : a ≠ 0)
    (hb : b ≠ 0) :
    boomerangCount F a b ≤ boomerangUniformity F :=
  le_csSup (bddAbove_boomerangCount_set F) ⟨a, ha, b, hb, rfl⟩

/-- Over a finite field $K$, `boomerangUniformity F ≤ m` if and only if `boomerangCount F a b ≤ m`
for all nonzero $a, b \in K^\times$. -/
theorem boomerangUniformity_le_iff [Finite K] (F : K → K) (m : ℕ) :
    boomerangUniformity F ≤ m ↔
      ∀ a : K, a ≠ 0 → ∀ b : K, b ≠ 0 → boomerangCount F a b ≤ m := by
  rw [boomerangUniformity_def,
    csSup_le_iff (bddAbove_boomerangCount_set F) (nonempty_boomerangCount_set F)]
  refine ⟨fun h a ha b hb ↦ h (boomerangCount F a b) ⟨a, ha, b, hb, rfl⟩, ?_⟩
  rintro h k ⟨a, ha, b, hb, rfl⟩
  exact h a ha b hb

/-- Over a finite field $K$, `boomerangUniformity F = m` if and only if `boomerangCount F a b ≤ m`
for all $a, b \in K^\times$ and `boomerangCount F a b = m` for some $a, b \in K^\times$. -/
theorem boomerangUniformity_eq_iff [Finite K] (F : K → K) (m : ℕ) :
    boomerangUniformity F = m ↔
      (∀ a : K, a ≠ 0 → ∀ b : K, b ≠ 0 → boomerangCount F a b ≤ m) ∧
        ∃ a : K, a ≠ 0 ∧ ∃ b : K, b ≠ 0 ∧ boomerangCount F a b = m := by
  refine ⟨fun h ↦ ?_, fun ⟨hle, a, ha, b, hb, hab⟩ ↦ ?_⟩
  · refine ⟨(boomerangUniformity_le_iff F m).mp h.le, ?_⟩
    rw [← h, boomerangUniformity_def]
    exact Nat.sSup_mem (nonempty_boomerangCount_set F) (bddAbove_boomerangCount_set F)
  · refine le_antisymm ((boomerangUniformity_le_iff F m).mpr hle) ?_
    rw [← hab]
    exact boomerangCount_le_boomerangUniformity F ha hb

/-- For a power function $F(x) = x^d$, the boomerang uniformity reduces to the supremum of
`boomerangCount (fun x ↦ x ^ d) 1 b` at $a = 1$ over all nonzero $b \in K^\times$. -/
theorem boomerangUniformity_pow_eq (d : ℕ) :
    boomerangUniformity (fun x : K ↦ x ^ d) =
      sSup {k : ℕ | ∃ b : K, b ≠ 0 ∧ boomerangCount (fun x : K ↦ x ^ d) 1 b = k} := by
  rw [boomerangUniformity_def]
  congr 1
  ext k
  simp only [Set.mem_ofPred_eq]
  refine ⟨?_, fun ⟨b, hb, hk⟩ ↦ ⟨1, one_ne_zero, b, hb, hk⟩⟩
  rintro ⟨a, ha, b, hb, rfl⟩
  exact ⟨b / a ^ d, div_ne_zero hb (pow_ne_zero d ha), (boomerangCount_pow_eq ha b).symm⟩

/-- Over a finite field $K$, the boomerang uniformity of $x \mapsto x^d$ is at most $m$ if and only
if `boomerangCount (fun x ↦ x ^ d) 1 b ≤ m` for every nonzero $b \in K^\times$. -/
theorem boomerangUniformity_pow_le_iff [Finite K] (d m : ℕ) :
    boomerangUniformity (fun x : K ↦ x ^ d) ≤ m ↔
      ∀ b : K, b ≠ 0 → boomerangCount (fun x : K ↦ x ^ d) 1 b ≤ m := by
  rw [boomerangUniformity_le_iff]
  refine ⟨fun h b hb ↦ h 1 one_ne_zero b hb, fun h a ha b hb ↦ ?_⟩
  rw [boomerangCount_pow_eq ha b]
  exact h (b / a ^ d) (div_ne_zero hb (pow_ne_zero d ha))

/-- Over a finite field $K$, the boomerang uniformity of $x \mapsto x^d$ equals $m$ if and only if
`boomerangCount (fun x ↦ x ^ d) 1 b ≤ m` for all $b \neq 0$ and equals $m$ for some $b \neq 0$. -/
theorem boomerangUniformity_pow_eq_iff [Finite K] (d m : ℕ) :
    boomerangUniformity (fun x : K ↦ x ^ d) = m ↔
      (∀ b : K, b ≠ 0 → boomerangCount (fun x : K ↦ x ^ d) 1 b ≤ m) ∧
        ∃ b : K, b ≠ 0 ∧ boomerangCount (fun x : K ↦ x ^ d) 1 b = m := by
  rw [boomerangUniformity_eq_iff, ← boomerangUniformity_le_iff, boomerangUniformity_pow_le_iff]
  refine and_congr_right fun _ ↦ ⟨?_, fun ⟨b, hb, hk⟩ ↦ ⟨1, one_ne_zero, b, hb, hk⟩⟩
  rintro ⟨a, ha, b, hb, rfl⟩
  exact ⟨b / a ^ d, div_ne_zero hb (pow_ne_zero d ha), (boomerangCount_pow_eq ha b).symm⟩

end Differential

/-! ### 3. Concrete Positive and Negative Sanity Witnesses on `GaloisField 2 2` -/

section SanityWitnesses

/-- Positive witness: on `GaloisField 2 2` ($\mathbb{F}_4$), the cube map $x \mapsto x^3$ is
locally-APN. -/
theorem isLocallyAPN_cube_galoisField_two_two :
    IsLocallyAPN (fun x : GaloisField 2 2 ↦ x ^ 3) :=
  isLocallyAPN_of_isAPN FiniteField.isAPN_cube_galoisField_two_two

/-- Positive witness: on `GaloisField 2 2` ($\mathbb{F}_4$), the cube map $x \mapsto x^3$ is
$0$-APN. -/
theorem isZeroAPN_cube_galoisField_two_two :
    IsZeroAPN (fun x : GaloisField 2 2 ↦ x ^ 3) :=
  isZeroAPN_of_isAPN FiniteField.isAPN_cube_galoisField_two_two

/-- Negative witness: on `GaloisField 2 2` ($\mathbb{F}_4$), the Frobenius map $x \mapsto x^2$ is
not $0$-APN. -/
theorem not_isZeroAPN_sq_galoisField_two_two :
    ¬ IsZeroAPN (fun x : GaloisField 2 2 ↦ x ^ 2) := by
  rw [isZeroAPN_pow_iff (by decide : 0 < 2)]
  push Not
  have hcard : 2 < Nat.card (GaloisField 2 2) := by
    rw [GaloisField.card 2 2 two_ne_zero]
    decide
  classical
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
  have hlt : #({0, 1} : Finset (GaloisField 2 2)) < #(univ : Finset (GaloisField 2 2)) := by
    rw [card_pair zero_ne_one, card_univ, ← Nat.card_eq_fintype_card]
    exact hcard
  obtain ⟨x, -, hx_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [mem_insert, mem_singleton, not_or] at hx_not
  refine ⟨x, hx_not.1, hx_not.2, ?_⟩
  rw [CharTwo.add_sq, one_pow, add_comm (x ^ 2) 1, add_assoc,
    add_comm (x ^ 2) 1, TauCeti.add_self_eq_zero_of_charTwo (GaloisField 2 2)]

end SanityWitnesses

end Papers.arxiv_2209_13456

end
