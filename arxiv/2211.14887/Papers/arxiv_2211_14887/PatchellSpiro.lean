module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noga Alon, Noah Kravitz, "Cats in cubes",
   arXiv:2211.14887, https://arxiv.org/abs/2211.14887. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Sigma
public import Papers.arxiv_2211_14887.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Generalized Patchell--Spiro constructions and occurrence counts

Modular arithmetic helpers for `ZMod n`, exact `CAT` counts and per-point containment counts for
the 2-dimensional and generalized Patchell--Spiro labelings, enumeration of all generalized
Patchell--Spiro labelings, and exact `w`-counts for generalized word labelings.

## Main declarations

- `Papers.arxiv_2211_14887.val_castHom_of_dvd`, `val_add_natCast_mod_of_dvd`,
  `castHom_eq_zero_iff_mod`: modular helpers for `ZMod.castHom`.
- `Papers.arxiv_2211_14887.two_mul_countCat_asymmPatchellSpiro`,
  `asymmPatchellSpiro_countCat`, `genPatchellSpiroCAT_countCat`: exact `CAT` counts.
- `Papers.arxiv_2211_14887.patchellSpiro2D_eq_gen`, `modifiedPatchellSpiro2D_eq_gen`,
  `figExamples_counts`: 2-dimensional examples and per-point counts.
- `Papers.arxiv_2211_14887.card_genPatchellSpiroCAT_examples`, `genPatchellSpiroWord_countWord`:
  enumeration of generalized labelings and exact `w`-counts for general words.

## Source correspondence

Formalizes the constructions, counts, and example enumerations from
`main.tex` (Sections 1 and 3, lines 78--132 and 203--216), proved
under standard Lean axioms.

## Formalization Notes

See `README.md#formalization-notes` for the minor factor-of-2 proof-step discrepancy at
`main.tex:163` (unaffected here).
-/

public section

namespace Papers.arxiv_2211_14887

/-! ### Modular arithmetic helpers for `ZMod` -/

private lemma neZero_of_dvd {m n : ℕ} [NeZero n] (hm : m ∣ n) : NeZero m :=
  ⟨fun h0 ↦ NeZero.ne n (by subst h0; exact zero_dvd_iff.1 hm)⟩

/-- Remainder representation of `(ZMod.castHom hm (ZMod m) x).val` when `m ∣ n`. -/
theorem val_castHom_of_dvd {m n : ℕ} [NeZero n] (hm : m ∣ n) (x : ZMod n) :
    (ZMod.castHom hm (ZMod m) x).val = x.val % m := by
  rw [ZMod.castHom_apply, ← ZMod.natCast_val (R := ZMod m), ZMod.val_natCast]

/-- Addition of a natural number in `ZMod n` reduces cleanly modulo any divisor `m ∣ n`. -/
theorem val_add_natCast_mod_of_dvd {m n : ℕ} [NeZero n] (hm : m ∣ n) (x : ZMod n) (k : ℕ) :
    (x + (k : ZMod n)).val % m = (x.val + k) % m := by
  have : NeZero m := neZero_of_dvd hm
  rw [← val_castHom_of_dvd hm, map_add, map_natCast, ZMod.val_add, ZMod.val_natCast,
    val_castHom_of_dvd hm, Nat.add_mod_mod, Nat.mod_add_mod]

/-- Characterization of the kernel of `ZMod.castHom hm (ZMod m)` via `x.val % m = 0`. -/
theorem castHom_eq_zero_iff_mod {m n : ℕ} [NeZero n] (hm : m ∣ n) (x : ZMod n) :
    ZMod.castHom hm (ZMod m) x = 0 ↔ x.val % m = 0 := by
  have : NeZero m := neZero_of_dvd hm
  rw [← ZMod.val_eq_zero, val_castHom_of_dvd hm]

private lemma castHom_comp_two_four {n : ℕ} (hn : 4 ∣ n) (x : ZMod n) :
    ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) (ZMod.castHom hn (ZMod 4) x) =
      ZMod.castHom (dvd_trans (by decide : 2 ∣ 4) hn) (ZMod 2) x := by
  rw [← RingHom.comp_apply, ZMod.castHom_comp]

/-! ### Finite `ZMod 4` / `ZMod 2` label helpers -/

private def catCell (u : ZMod 4) (b : Bool) : Letter :=
  if ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) u = 0 then Letter.A
  else if decide (u = 1) = b then Letter.C else Letter.T

private lemma catCell_eq_A_iff (u : ZMod 4) (b : Bool) :
    catCell u b = Letter.A ↔ ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) u = 0 := by
  rw [catCell]; fin_cases u <;> cases b <;> decide

private lemma catCell_add_pm1_eq_A {u : ZMod 4} {b₁ b₂ : Bool} {t : ℤ}
    (hu : catCell u b₁ = Letter.C) (ht : t = -1 ∨ t = 1) :
    catCell (u + (t : ZMod 4)) b₂ = Letter.A := by
  rw [catCell] at hu ⊢
  rcases ht with rfl | rfl <;> fin_cases u <;> cases b₁ <;> cases b₂ <;> revert hu <;> decide

private lemma catCell_add_two_of_eq_C {u : ZMod 4} {b : Bool} (hu : catCell u b = Letter.C) :
    catCell (u + 2) b = Letter.T := by
  rw [catCell] at hu ⊢; fin_cases u <;> cases b <;> revert hu <;> decide

private lemma catCell_sub_two_of_eq_T {u : ZMod 4} {b : Bool} (hu : catCell u b = Letter.T) :
    catCell (u - 2) b = Letter.C := by
  rw [catCell] at hu ⊢; fin_cases u <;> cases b <;> revert hu <;> decide

private lemma catCell_sub_pm1_eq_C_iff {u : ZMod 4}
    (hu : ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) u = 0) (b : Bool) :
    ∃ t0 : ℤ, (t0 = -1 ∨ t0 = 1) ∧
      ∀ t : ℤ, (t = -1 ∨ t = 1) → (catCell (u - (t : ZMod 4)) b = Letter.C ↔ t = t0) := by
  refine ⟨if decide (u = 0) = b then -1 else 1, ?_, fun t ht ↦ ?_⟩
  · fin_cases u <;> cases b <;> revert hu <;> decide
  · rcases ht with rfl | rfl <;> fin_cases u <;> cases b <;> revert hu <;> rw [catCell] <;>
      decide

private lemma mod_label_eq_catCell (u₀ u₁ : ZMod 4) :
    (if ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) u₀ = 0 then Letter.A
     else if u₀ + 2 * u₁ = 1 then Letter.C else Letter.T) =
      catCell u₀ (decide (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) u₁ = 0)) := by
  rw [catCell]; fin_cases u₀ <;> fin_cases u₁ <;> decide

private lemma zmod4_two_mul_pm1 {t : ℤ} (ht : t = -1 ∨ t = 1) :
    (2 : ZMod 4) * (t : ZMod 4) = 2 := by
  rcases ht with rfl | rfl <;> decide

/-! ### Step-vector, update-bijection, and fiber counting helpers -/

private lemma stepVector_coord_pm1 {d : ℕ} {r : Fin d} {y : Fin d → ℤ}
    (hy : y ∈ stepVectors d) (hyr : y r ≠ 0) : y r = -1 ∨ y r = 1 := by
  rcases (mem_stepVectors.1 hy).1 r with h | h | h <;>
    [exact Or.inl h; exact absurd h hyr; exact Or.inr h]

private lemma card_ne_fin (d : ℕ) (r : Fin d) : Fintype.card {j : Fin d // j ≠ r} = d - 1 := by
  have : Unique {j : Fin d // j = r} := ⟨⟨r, rfl⟩, fun ⟨_, hj⟩ ↦ Subtype.ext hj⟩
  rw [Fintype.card_subtype_compl (p := fun j : Fin d ↦ j = r), Fintype.card_fin,
    Fintype.card_unique]

private lemma card_stepVectors_coord_ne_zero (d : ℕ) (r : Fin d) :
    ((stepVectors d).filter fun y ↦ y r ≠ 0).card = 2 * 3 ^ (d - 1) := by
  let S : Finset ({j : Fin d // j ≠ r} → ℤ) := Fintype.piFinset fun _ ↦ ({-1, 0, 1} : Finset ℤ)
  have hprod : (({-1, 1} : Finset ℤ) ×ˢ S).card = 2 * 3 ^ (d - 1) := by
    rw [Finset.card_product]; simp [S, Fintype.card_piFinset, card_ne_fin d r]
  rw [← hprod]
  refine Finset.card_bij (fun (y : Fin d → ℤ) _ ↦ (y r, fun j ↦ y j.1)) ?_ ?_ ?_
  · intro y hy; rw [Finset.mem_filter, mem_stepVectors] at hy
    simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_singleton, Fintype.mem_piFinset,
      S]
    exact ⟨stepVector_coord_pm1 (mem_stepVectors.2 hy.1) hy.2, fun j ↦ hy.1.1 j.1⟩
  · intro y₁ _ y₂ _ h; ext i
    by_cases hi : i = r <;> [exact hi ▸ congrArg Prod.fst h;
      exact congrFun (congrArg Prod.snd h) ⟨i, hi⟩]
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_insert, Finset.mem_singleton, Fintype.mem_piFinset,
      S] at hp
    refine ⟨fun i ↦ if h : i = r then p.1 else p.2 ⟨i, h⟩, ?_,
      Prod.ext (by simp) (funext fun j ↦ by simp [j.2])⟩
    rw [Finset.mem_filter, mem_stepVectors]
    have hpr : p.1 ≠ 0 := by rcases hp.1 with h | h <;> omega
    refine ⟨⟨fun i ↦ ?_, fun h0 ↦ hpr (by simpa using congrFun h0 r)⟩, by simpa⟩
    by_cases hi : i = r <;> [subst hi; simp only [hi, ↓reduceDIte]]
    · rcases hp.1 with h | h <;> simp [h]
    · exact hp.2 ⟨i, hi⟩

private lemma update_add_sub {ι : Type*} [DecidableEq ι] {A : ι → Type*}
    [∀ i, AddCommGroup (A i)] (x : ∀ i, A i) (r : ι) (t : A r) :
    Function.update (Function.update x r (x r + t)) r
      (Function.update x r (x r + t) r - t) = x := by
  ext i; by_cases hi : i = r <;> simp [hi]

private lemma update_sub_add {ι : Type*} [DecidableEq ι] {A : ι → Type*}
    [∀ i, AddCommGroup (A i)] (x : ∀ i, A i) (r : ι) (t : A r) :
    Function.update (Function.update x r (x r - t)) r
      (Function.update x r (x r - t) r + t) = x := by
  ext i; by_cases hi : i = r <;> simp [hi]

private lemma card_filter_update_bij {d : ℕ} {n : Fin d → ℕ} [∀ i, NeZero (n i)]
    (r : Fin d) (t : ZMod (n r)) (P Q : ((i : Fin d) → ZMod (n i)) → Prop)
    [DecidablePred P] [DecidablePred Q]
    (hPQ : ∀ x, P x → Q (Function.update x r (x r + t)))
    (hQP : ∀ y, Q y → P (Function.update y r (y r - t))) :
    (Finset.univ.filter P).card = (Finset.univ.filter Q).card := by
  refine Finset.card_bij (fun x _ ↦ Function.update x r (x r + t)) ?_ ?_ ?_
  · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hPQ x hx
  · intro x₁ _ x₂ _ h
    simpa [update_add_sub] using congrArg (fun f ↦ Function.update f r (f r - t)) h
  · intro y hy; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    exact ⟨Function.update y r (y r - t), by simp [hQP y hy], update_sub_add y r t⟩

private lemma card_filter_castHom_coord_eq_zero {d n M : ℕ} [NeZero n] [NeZero M]
    (hm : M ∣ n) (r : Fin d) (c : ZMod n) :
    M * ((Finset.univ : Finset (Fin d → ZMod n)).filter
      fun x ↦ ZMod.castHom hm (ZMod M) (x r - c) = 0).card = n ^ d := by
  let modM := ZMod.castHom hm (ZMod M)
  let S (m : ZMod M) : Finset (Fin d → ZMod n) := Finset.univ.filter fun x ↦ modM (x r - c) = m
  have hsum : (∑ m : ZMod M, (S m).card) = Fintype.card (Fin d → ZMod n) := by
    rw [← Finset.card_biUnion]
    · congr 1; ext x; simp [S]
    · intro a _ b _ hab; dsimp [Function.onFun]; rw [Finset.disjoint_left]
      intro x hxa hxb; simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hxa hxb
      exact hab (hxa.symm.trans hxb)
  have hconst (m : ZMod M) : (S m).card = (S 0).card := by
    obtain ⟨t, ht⟩ := ZMod.castHom_surjective hm m; symm
    refine card_filter_update_bij r t (fun x ↦ modM (x r - c) = 0)
      (fun x ↦ modM (x r - c) = m) ?_ ?_
    · intro x hx; rw [Function.update_self, show x r + t - c = (x r - c) + t by ring,
        map_add, hx, ht, zero_add]
    · intro y hy; rw [Function.update_self, show y r - t - c = (y r - c) - t by ring,
        map_sub, hy, ht, sub_self]
  rw [Fintype.card_pi, Finset.prod_const, Finset.card_fin, ZMod.card] at hsum
  simp_rw [hconst, Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul] at hsum
  exact hsum

/-! ### Generalized Patchell--Spiro `CAT` counts -/

private lemma asymm_eps_add_two_castStep {d : ℕ} {n : Fin d → ℕ}
    (ε : ((i : Fin d) → ZMod (n i)) → Bool)
    (hε : ∀ x i, ε (Function.update x i (x i + 2)) = ε x)
    (x : (i : Fin d) → ZMod (n i)) {y : Fin d → ℤ} (hy : y ∈ stepVectors d) :
    ε (x + (2 : ℤ) • castStep n y) = ε x := by
  have hε_sub (z i) : ε (Function.update z i (z i - 2)) = ε z := by
    have h := hε (Function.update z i (z i - 2)) i; rwa [update_sub_add, eq_comm] at h
  have hpref : ∀ (k : ℕ), k ≤ d →
      ε (fun i ↦ if i.1 < k then x i + 2 * (y i : ZMod (n i)) else x i) = ε x := by
    intro k hk; induction k with
    | zero => simp
    | succ k ih =>
      let i₀ : Fin d := ⟨k, hk⟩
      let z : (i : Fin d) → ZMod (n i) :=
        fun i ↦ if i.1 < k then x i + 2 * (y i : ZMod (n i)) else x i
      have hz0 : z i₀ = x i₀ := by simp [z, i₀]
      rw [show (fun i : Fin d ↦ if i.1 < k + 1 then x i + 2 * (y i : ZMod (n i)) else x i) =
          Function.update z i₀ (x i₀ + 2 * (y i₀ : ZMod (n i₀))) by
        ext i; by_cases hi : i = i₀
        · subst hi; simp [i₀]
        · have hne : i.1 ≠ k := fun h ↦ hi (Fin.ext h)
          simp [z, Function.update_of_ne hi, show i.1 < k + 1 ↔ i.1 < k by omega]]
      rcases (mem_stepVectors.1 hy).1 i₀ with h | h | h
      · rw [h, Int.cast_neg, Int.cast_one, mul_neg_one, ← sub_eq_add_neg, ← hz0, hε_sub z i₀,
          ih (by omega)]
      · rw [h, Int.cast_zero, mul_zero, add_zero, ← hz0, Function.update_eq_self, ih (by omega)]
      · rw [h, Int.cast_one, mul_one, ← hz0, hε z i₀, ih (by omega)]
  rw [show x + (2 : ℤ) • castStep n y =
      fun i : Fin d ↦ if i.1 < d then x i + 2 * (y i : ZMod (n i)) else x i by
    ext i; simp [i.isLt, castStep_apply, zsmul_eq_mul]]
  exact hpref d le_rfl

private lemma isWordAt_cat_iff_asymm {d : ℕ} {n : Fin d → ℕ}
    (L : ((i : Fin d) → ZMod (n i)) → Letter)
    (r : Fin d) (hn : 4 ∣ n r) (s : ZMod 2)
    (ε : ((i : Fin d) → ZMod (n i)) → Bool)
    (hεj : ∀ x j, j ≠ r → ε (Function.update x j (x j + 2)) = ε x)
    (hεr : ∀ x, ε (Function.update x r (x r + 2)) = ε x)
    (hL : ∀ x, L x =
      catCell (ZMod.castHom hn (ZMod 4) (x r - (s.val : ZMod (n r)))) (ε x))
    (x : (i : Fin d) → ZMod (n i)) (y : Fin d → ℤ) :
    IsWordAt [Letter.C, Letter.A, Letter.T] L x y ↔
      (y ∈ stepVectors d ∧ y r ≠ 0) ∧ L x = Letter.C := by
  let mod4 := ZMod.castHom hn (ZMod 4)
  have hε (z i) : ε (Function.update z i (z i + 2)) = ε z :=
    if hi : i = r then hi ▸ hεr z else hεj z i hi
  rw [isWordAt_cat_iff]; constructor
  · rintro ⟨hy, hxC, hxyA, -⟩; refine ⟨⟨hy, fun hyr0 ↦ ?_⟩, hxC⟩
    rw [hL, show (x + castStep n y) r - (s.val : ZMod (n r)) =
      x r - (s.val : ZMod (n r)) by simp [castStep_apply, hyr0], catCell_eq_A_iff] at hxyA
    rw [hL, (catCell_eq_A_iff _ (ε x)).2 hxyA] at hxC; exact absurd hxC (by decide)
  · rintro ⟨⟨hy, hyr0⟩, hxC⟩
    have hyr := stepVector_coord_pm1 hy hyr0
    refine ⟨hy, hxC, ?_, ?_⟩
    · rw [hL] at hxC ⊢
      rw [show mod4 ((x + castStep n y) r - (s.val : ZMod (n r))) =
          mod4 (x r - (s.val : ZMod (n r))) + (y r : ZMod 4) by
        rw [Pi.add_apply, castStep_apply, show x r + (y r : ZMod (n r)) - (s.val : ZMod (n r)) =
          (x r - (s.val : ZMod (n r))) + (y r : ZMod (n r)) by ring, map_add, map_intCast]]
      exact catCell_add_pm1_eq_A hxC hyr
    · rw [hL] at hxC ⊢
      rw [show mod4 ((x + (2 : ℤ) • castStep n y) r - (s.val : ZMod (n r))) =
          mod4 (x r - (s.val : ZMod (n r))) + 2 by
        rw [Pi.add_apply, Pi.smul_apply, castStep_apply, zsmul_eq_mul,
          show x r + (2 : ℤ) * (y r : ZMod (n r)) - (s.val : ZMod (n r)) =
            (x r - (s.val : ZMod (n r))) + (2 : ℤ) * (y r : ZMod (n r)) by ring,
          map_add, map_mul, map_intCast, map_intCast, show ((2 : ℤ) : ZMod 4) = 2 from rfl,
          zmod4_two_mul_pm1 hyr], asymm_eps_add_two_castStep ε hε x hy]
      exact catCell_add_two_of_eq_C hxC

private lemma asymm_label_eq_catCell {n : ℕ} (hn : 4 ∣ n) (s : ZMod 2) (u : ZMod n) (b : Bool) :
    (let mod2 := ZMod.castHom (dvd_trans (by decide : 2 ∣ 4) hn) (ZMod 2)
     let mod4 := ZMod.castHom hn (ZMod 4)
     let xr := u - (s.val : ZMod n)
     if mod2 xr = 0 then Letter.A
     else if decide (mod4 xr = 1) = b then Letter.C else Letter.T) =
      catCell (ZMod.castHom hn (ZMod 4) (u - (s.val : ZMod n))) b := by
  dsimp only; rw [← castHom_comp_two_four hn, catCell]

/-- Exact `CAT` count for any generalized Patchell--Spiro labeling on an asymmetric torus
whose phase function `ε` is invariant under shifting the distinguished coordinate by `2`. -/
theorem two_mul_countCat_asymmPatchellSpiro {d : ℕ} {n : Fin d → ℕ} [∀ i, NeZero (n i)]
    (L : ((i : Fin d) → ZMod (n i)) → Letter)
    (r : Fin d) (hn : 4 ∣ n r) (s : ZMod 2)
    (ε : ((i : Fin d) → ZMod (n i)) → Bool)
    (hεj : ∀ x j, j ≠ r → ε (Function.update x j (x j + 2)) = ε x)
    (hεr : ∀ x, ε (Function.update x r (x r + 2)) = ε x)
    (hL : ∀ x, L x =
      let mod2 := ZMod.castHom (dvd_trans (by decide : 2 ∣ 4) hn) (ZMod 2)
      let mod4 := ZMod.castHom hn (ZMod 4)
      let xr := x r - (s.val : ZMod (n r))
      if mod2 xr = 0 then Letter.A
      else if decide (mod4 xr = 1) = ε x then Letter.C else Letter.T) :
    2 * countCat L = 3 ^ (d - 1) * ∏ i, n i := by
  let mod2 := ZMod.castHom (dvd_trans (by decide : 2 ∣ 4) hn) (ZMod 2)
  let mod4 := ZMod.castHom hn (ZMod 4)
  have hL' (x) : L x = catCell (mod4 (x r - (s.val : ZMod (n r)))) (ε x) :=
    (hL x).trans (asymm_label_eq_catCell hn s (x r) (ε x))
  let cC := (Finset.univ.filter fun x ↦ L x = Letter.C).card
  let cT := (Finset.univ.filter fun x ↦ L x = Letter.T).card
  let c0 := (Finset.univ.filter fun x : (i : Fin d) → ZMod (n i) ↦
    mod2 (x r - (s.val : ZMod (n r))) = 0).card
  let c1 := (Finset.univ.filter fun x : (i : Fin d) → ZMod (n i) ↦
    mod2 (x r - (s.val : ZMod (n r))) ≠ 0).card
  have hocc : wordOccurrences [Letter.C, Letter.A, Letter.T] L =
      (Finset.univ.filter fun x ↦ L x = Letter.C) ×ˢ
        ((stepVectors d).filter fun y ↦ y r ≠ 0) := by
    ext ⟨x, y⟩; simp only [mem_wordOccurrences, Finset.mem_product, Finset.mem_filter,
      Finset.mem_univ, true_and, isWordAt_cat_iff_asymm L r hn s ε hεj hεr hL' x y, and_comm]
  have hcount : countCat L = cC * (2 * 3 ^ (d - 1)) := by
    rw [countCat_def, countWord_def, hocc, Finset.card_product, card_stepVectors_coord_ne_zero]
  have hC_T : cC = cT := by
    refine card_filter_update_bij r 2 (fun x ↦ L x = Letter.C) (fun x ↦ L x = Letter.T) ?_ ?_
    · intro x hx; rw [hL'] at hx ⊢
      rw [Function.update_self, show x r + 2 - (s.val : ZMod (n r)) =
        (x r - (s.val : ZMod (n r))) + 2 by ring, map_add, map_ofNat, hεr x]
      exact catCell_add_two_of_eq_C hx
    · intro y hy
      have hε_sub : ε (Function.update y r (y r - 2)) = ε y := by
        have h := hεr (Function.update y r (y r - 2)); rwa [update_sub_add, eq_comm] at h
      rw [hL'] at hy ⊢
      rw [Function.update_self, show y r - 2 - (s.val : ZMod (n r)) =
        (y r - (s.val : ZMod (n r))) - 2 by ring, map_sub, map_ofNat, hε_sub]
      exact catCell_sub_two_of_eq_T hy
  have hCT_ne : c1 = cC + cT := by
    dsimp only [c1, cC, cT]; rw [← Finset.card_union_of_disjoint]
    · congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      rw [hL', ← castHom_comp_two_four hn, catCell]
      generalize mod4 (x r - (s.val : ZMod (n r))) = u; cases ε x <;> fin_cases u <;> decide
    · rw [Finset.disjoint_left]; intro x hxC hxT
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxC hxT
      exact absurd (hxC.symm.trans hxT) (by decide)
  have hmod2_eq : c0 = c1 := by
    refine card_filter_update_bij r 1 (fun x ↦ mod2 (x r - (s.val : ZMod (n r))) = 0)
      (fun x ↦ mod2 (x r - (s.val : ZMod (n r))) ≠ 0) ?_ ?_
    · intro x hx; rw [Function.update_self, show x r + 1 - (s.val : ZMod (n r)) =
        (x r - (s.val : ZMod (n r))) + 1 by ring, map_add, map_one, hx, zero_add]; decide
    · intro y hy; rw [Function.update_self, show y r - 1 - (s.val : ZMod (n r)) =
        (y r - (s.val : ZMod (n r))) - 1 by ring, map_sub, map_one]
      generalize hm : mod2 (y r - (s.val : ZMod (n r))) = m; rw [hm] at hy
      fin_cases m <;> [exact absurd rfl hy; decide]
  have htot : c0 + c1 = ∏ i, n i := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_pi]
    simp [ZMod.card]
  have h4C : 4 * cC = ∏ i, n i := by linarith
  rw [hcount]; calc 2 * (cC * (2 * 3 ^ (d - 1))) = (4 * cC) * 3 ^ (d - 1) := by ring
    _ = 3 ^ (d - 1) * ∏ i, n i := by rw [h4C, mul_comm]

private lemma real_eq_zpow_div_two {c d : ℕ} {b : ℝ} (hd : 1 ≤ d)
    (h : (2 : ℝ) * (c : ℝ) = (3 : ℝ) ^ (d - 1) * b) :
    (c : ℝ) = (3 : ℝ) ^ ((d : ℤ) - 1) / 2 * b := by
  rw [show (d : ℤ) - 1 = ((d - 1 : ℕ) : ℤ) by omega, zpow_natCast]; linarith

/-- Real-valued exact `CAT` count for any generalized Patchell--Spiro labeling on an asymmetric
torus whose phase function is invariant under shifting the distinguished coordinate by `2`. -/
theorem asymmPatchellSpiro_countCat {d : ℕ} {n : Fin d → ℕ} [∀ i, NeZero (n i)]
    (L : ((i : Fin d) → ZMod (n i)) → Letter)
    (r : Fin d) (hn : 4 ∣ n r) (s : ZMod 2)
    (ε : ((i : Fin d) → ZMod (n i)) → Bool)
    (hεj : ∀ x j, j ≠ r → ε (Function.update x j (x j + 2)) = ε x)
    (hεr : ∀ x, ε (Function.update x r (x r + 2)) = ε x)
    (hL : ∀ x, L x =
      let mod2 := ZMod.castHom (dvd_trans (by decide : 2 ∣ 4) hn) (ZMod 2)
      let mod4 := ZMod.castHom hn (ZMod 4)
      let xr := x r - (s.val : ZMod (n r))
      if mod2 xr = 0 then Letter.A
      else if decide (mod4 xr = 1) = ε x then Letter.C else Letter.T) :
    (countCat L : ℝ) = (3 : ℝ) ^ ((d : ℤ) - 1) / 2 * ∏ i, (n i : ℝ) := by
  refine real_eq_zpow_div_two (by have := r.isLt; omega) ?_
  have h := congrArg (Nat.cast (R := ℝ))
    (two_mul_countCat_asymmPatchellSpiro L r hn s ε hεj hεr hL)
  simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_prod, Nat.cast_ofNat] using h

/-- Exact `CAT` count `(3^(d-1)/2) ∏ n_i` for generalized Patchell--Spiro labelings on an
asymmetric discrete torus `(i : Fin d) → ZMod (n i)`. -/
theorem genPatchellSpiroCATAsymm_countCat {d : ℕ} {n : Fin d → ℕ} [∀ i, NeZero (n i)]
    {L : ((i : Fin d) → ZMod (n i)) → Letter} (hL : IsGenPatchellSpiroCATAsymm L) :
    (countCat L : ℝ) = (3 : ℝ) ^ ((d : ℤ) - 1) / 2 * ∏ i, (n i : ℝ) := by
  rw [isGenPatchellSpiroCATAsymm_iff] at hL
  rcases hL with ⟨r, hn, s, ε, hε, hLx⟩
  exact asymmPatchellSpiro_countCat L r hn s ε (fun x j _ ↦ hε x j) (fun x ↦ hε x r) hLx

private lemma eps_proj_inv {d n : ℕ} (hn : 4 ∣ n) (r : Fin d)
    (ε : ({j : Fin d // j ≠ r} → ZMod 2) → Bool) (x : Fin d → ZMod n) (j : Fin d) :
    let mod2 := ZMod.castHom (dvd_trans (by decide : 2 ∣ 4) hn) (ZMod 2)
    ε (fun k ↦ mod2 (Function.update x j (x j + 2) k.1)) = ε (fun k ↦ mod2 (x k.1)) := by
  congr 1; ext ⟨k, hk⟩; by_cases hkj : k = j
  · subst hkj; rw [Function.update_self, map_add, map_ofNat]
    simp [show (2 : ZMod 2) = 0 by decide]
  · rw [Function.update_of_ne hkj]

/-- Twice the number of `CAT` occurrences in `genPatchellSpiroCAT`. -/
theorem two_mul_countCat_genPatchellSpiroCAT {d n : ℕ} [NeZero n] (hn : 4 ∣ n)
    (r : Fin d) (s : ZMod 2) (ε : ({j : Fin d // j ≠ r} → ZMod 2) → Bool) :
    2 * countCat (genPatchellSpiroCAT hn r s ε) = 3 ^ (d - 1) * n ^ d := by
  let mod2 := ZMod.castHom (dvd_trans (by decide : 2 ∣ 4) hn) (ZMod 2)
  let ε' : (Fin d → ZMod n) → Bool := fun x ↦ ε (fun j ↦ mod2 (x j.1))
  simpa using two_mul_countCat_asymmPatchellSpiro (genPatchellSpiroCAT hn r s ε) r hn s ε'
    (fun x j _ ↦ eps_proj_inv hn r ε x j) (fun x ↦ eps_proj_inv hn r ε x r)
    (fun x ↦ genPatchellSpiroCAT_def hn r s ε x)

/-- Natural-number count of `CAT` occurrences in `genPatchellSpiroCAT`. -/
theorem genPatchellSpiroCAT_countCat_nat {d n : ℕ} [NeZero n] (hn : 4 ∣ n)
    (r : Fin d) (s : ZMod 2) (ε : ({j : Fin d // j ≠ r} → ZMod 2) → Bool) :
    countCat (genPatchellSpiroCAT hn r s ε) = 3 ^ (d - 1) * n ^ d / 2 := by
  have h := two_mul_countCat_genPatchellSpiroCAT hn r s ε; omega

/-- Exact `CAT` count `(3^(d-1)/2) n^d` in `genPatchellSpiroCAT`. -/
theorem genPatchellSpiroCAT_countCat {d n : ℕ} [NeZero n] (hn : 4 ∣ n)
    (r : Fin d) (s : ZMod 2) (ε : ({j : Fin d // j ≠ r} → ZMod 2) → Bool) :
    (countCat (genPatchellSpiroCAT hn r s ε) : ℝ) =
      (3 : ℝ) ^ ((d : ℤ) - 1) / 2 * (n : ℝ) ^ d := by
  refine real_eq_zpow_div_two (by have := r.isLt; omega) ?_
  have h := congrArg (Nat.cast (R := ℝ)) (two_mul_countCat_genPatchellSpiroCAT hn r s ε)
  push_cast at h; exact h

/-! ### 2-dimensional Patchell--Spiro labelings and per-point counts -/

/-- Original 2-dimensional Patchell--Spiro labeling as a special case of `genPatchellSpiroCAT`. -/
theorem patchellSpiro2D_eq_gen {n : ℕ} (hn : 4 ∣ n) :
    patchellSpiro2D hn = genPatchellSpiroCAT hn 0 0 (fun _ ↦ true) := by
  ext x; rw [patchellSpiro2D_def, genPatchellSpiroCAT_def]
  simp only [ZMod.val_zero, Nat.cast_zero, sub_zero, decide_eq_true_eq]

/-- Modified 2-dimensional Patchell--Spiro labeling as a special case of `genPatchellSpiroCAT`. -/
theorem modifiedPatchellSpiro2D_eq_gen {n : ℕ} (hn : 4 ∣ n) :
    modifiedPatchellSpiro2D hn =
      genPatchellSpiroCAT hn 0 0 (fun y ↦ decide (y ⟨1, by decide⟩ = 0)) := by
  ext x; rw [modifiedPatchellSpiro2D_def, genPatchellSpiroCAT_def]; dsimp only
  simp only [ZMod.val_zero, Nat.cast_zero, sub_zero, ← castHom_comp_two_four hn, map_add,
    map_mul, map_ofNat]
  exact (mod_label_eq_catCell _ _).trans (by rw [catCell])

/-- Exact `CAT` count `3 n^2 / 2` in the original 2-dimensional Patchell--Spiro labeling. -/
theorem patchellSpiro2D_countCat {n : ℕ} [NeZero n] (hn : 4 ∣ n) :
    countCat (patchellSpiro2D hn) = 3 * n ^ 2 / 2 := by
  rw [patchellSpiro2D_eq_gen, genPatchellSpiroCAT_countCat_nat hn]; norm_num

/-- Exact `CAT` count `3 n^2 / 2` in the modified 2-dimensional Patchell--Spiro labeling. -/
theorem modifiedPatchellSpiro2D_countCat {n : ℕ} [NeZero n] (hn : 4 ∣ n) :
    countCat (modifiedPatchellSpiro2D hn) = 3 * n ^ 2 / 2 := by
  rw [modifiedPatchellSpiro2D_eq_gen, genPatchellSpiroCAT_countCat_nat hn]; norm_num

private lemma genPatchellSpiroCAT_eq_catCell {d n : ℕ} (hn : 4 ∣ n) (r : Fin d) (s : ZMod 2)
    (ε : ({j : Fin d // j ≠ r} → ZMod 2) → Bool) (x : Fin d → ZMod n) :
    genPatchellSpiroCAT hn r s ε x =
      catCell (ZMod.castHom hn (ZMod 4) (x r - (s.val : ZMod n)))
        (ε (fun j ↦ ZMod.castHom (dvd_trans (by decide : 2 ∣ 4) hn) (ZMod 2) (x j.1))) :=
  (genPatchellSpiroCAT_def hn r s ε x).trans (asymm_label_eq_catCell hn s (x r) _)

private lemma genPatchellSpiroCAT_isWordAt_iff {d n : ℕ} (hn : 4 ∣ n)
    (r : Fin d) (s : ZMod 2) (ε : ({j : Fin d // j ≠ r} → ZMod 2) → Bool)
    (x : Fin d → ZMod n) (y : Fin d → ℤ) :
    IsWordAt [Letter.C, Letter.A, Letter.T] (genPatchellSpiroCAT hn r s ε) x y ↔
      (y ∈ stepVectors d ∧ y r ≠ 0) ∧ genPatchellSpiroCAT hn r s ε x = Letter.C :=
  isWordAt_cat_iff_asymm (genPatchellSpiroCAT hn r s ε) r hn s _
    (fun z j _ ↦ eps_proj_inv hn r ε z j) (fun z ↦ eps_proj_inv hn r ε z r)
    (fun z ↦ genPatchellSpiroCAT_eq_catCell hn r s ε z) x y

/-- Every `C` or `T` point in `genPatchellSpiroCAT` lies in `2 * 3^(d - 1)` `CAT`s. -/
theorem catsContaining_genPatchellSpiroCAT_C_or_T {d n : ℕ} [NeZero n] (hn : 4 ∣ n)
    (r : Fin d) (s : ZMod 2) (ε : ({j : Fin d // j ≠ r} → ZMod 2) → Bool)
    {p : Fin d → ZMod n}
    (hp : genPatchellSpiroCAT hn r s ε p = Letter.C ∨
      genPatchellSpiroCAT hn r s ε p = Letter.T) :
    (catsContaining (genPatchellSpiroCAT hn r s ε) p).card = 2 * 3 ^ (d - 1) := by
  rw [← card_stepVectors_coord_ne_zero d r]
  rcases hp with hpC | hpT
  · refine Finset.card_bij (fun q _ ↦ q.2) ?_ ?_ ?_
    · intro q hq; rw [mem_catsContaining, genPatchellSpiroCAT_isWordAt_iff] at hq; simp [hq.1.1]
    · intro q₁ hq₁ q₂ hq₂ h2
      have hfst q (hq : q ∈ catsContaining (genPatchellSpiroCAT hn r s ε) p) : q.1 = p := by
        rw [mem_catsContaining, isWordAt_cat_iff] at hq
        rcases hq.2 with rfl | h1 | h2' <;>
          [rfl; rw [h1, hq.1.2.2.1] at hpC; rw [h2', hq.1.2.2.2] at hpC] <;>
          exact absurd hpC (by decide)
      exact Prod.ext ((hfst q₁ hq₁).trans (hfst q₂ hq₂).symm) h2
    · intro y hy; rw [Finset.mem_filter] at hy; refine ⟨(p, y), ?_, rfl⟩
      rw [mem_catsContaining, genPatchellSpiroCAT_isWordAt_iff]; exact ⟨⟨hy, hpC⟩, Or.inl rfl⟩
  · refine Finset.card_bij (fun q _ ↦ q.2) ?_ ?_ ?_
    · intro q hq; rw [mem_catsContaining, genPatchellSpiroCAT_isWordAt_iff] at hq; simp [hq.1.1]
    · intro q₁ hq₁ q₂ hq₂ h2
      have hfst q (hq : q ∈ catsContaining (genPatchellSpiroCAT hn r s ε) p) :
          q.1 = p - (2 : ℤ) • castStep (fun _ ↦ n) q.2 := by
        rw [mem_catsContaining, isWordAt_cat_iff] at hq
        rcases hq.2 with h0 | h1 | h2'
        · rw [h0, hq.1.2.1] at hpT; exact absurd hpT (by decide)
        · rw [h1, hq.1.2.2.1] at hpT; exact absurd hpT (by decide)
        · rw [h2']; abel
      have hq1' := hfst q₁ hq₁; rw [h2] at hq1'
      exact Prod.ext (hq1'.trans (hfst q₂ hq₂).symm) h2
    · intro y hy; rw [Finset.mem_filter] at hy
      have hyr1 := stepVector_coord_pm1 hy.1 hy.2
      have hpC : genPatchellSpiroCAT hn r s ε (p - (2 : ℤ) • castStep (fun _ ↦ n) y) =
          Letter.C := by
        rw [genPatchellSpiroCAT_eq_catCell] at hpT ⊢
        rw [show ZMod.castHom hn (ZMod 4)
            ((p - (2 : ℤ) • castStep (fun _ ↦ n) y) r - (s.val : ZMod n)) =
            ZMod.castHom hn (ZMod 4) (p r - (s.val : ZMod n)) - 2 by
          rw [Pi.sub_apply, Pi.smul_apply, castStep_apply, zsmul_eq_mul,
            show p r - (2 : ℤ) * (y r : ZMod n) - (s.val : ZMod n) =
              (p r - (s.val : ZMod n)) - (2 : ℤ) * (y r : ZMod n) by ring,
            map_sub, map_mul, map_intCast, map_intCast, show ((2 : ℤ) : ZMod 4) = 2 from rfl,
            zmod4_two_mul_pm1 hyr1], show (fun j : {j : Fin d // j ≠ r} ↦
            ZMod.castHom (dvd_trans (by decide : 2 ∣ 4) hn) (ZMod 2)
              ((p - (2 : ℤ) • castStep (fun _ ↦ n) y) j.1)) =
            fun j ↦ ZMod.castHom (dvd_trans (by decide : 2 ∣ 4) hn) (ZMod 2) (p j.1) by
          ext j; rw [Pi.sub_apply, Pi.smul_apply, castStep_apply, zsmul_eq_mul, map_sub,
            map_mul, map_intCast, show ((2 : ℤ) : ZMod 2) = 0 by decide, zero_mul, sub_zero]]
        exact catCell_sub_two_of_eq_T hpT
      refine ⟨(p - (2 : ℤ) • castStep (fun _ ↦ n) y, y), ?_, rfl⟩
      rw [mem_catsContaining, genPatchellSpiroCAT_isWordAt_iff]
      exact ⟨⟨hy, hpC⟩, Or.inr (Or.inr (sub_add_cancel p _).symm)⟩

/-- Every `A` point in `genPatchellSpiroCAT` lies in `3^(d - 1)` occurrences of `CAT`. -/
theorem catsContaining_genPatchellSpiroCAT_A {d n : ℕ} [NeZero n] (hn : 4 ∣ n)
    (r : Fin d) (s : ZMod 2) (ε : ({j : Fin d // j ≠ r} → ZMod 2) → Bool)
    {p : Fin d → ZMod n} (hp : genPatchellSpiroCAT hn r s ε p = Letter.A) :
    (catsContaining (genPatchellSpiroCAT hn r s ε) p).card = 3 ^ (d - 1) := by
  let mod2 := ZMod.castHom (dvd_trans (by decide : 2 ∣ 4) hn) (ZMod 2)
  let mod4 := ZMod.castHom hn (ZMod 4)
  let S : Finset ({j : Fin d // j ≠ r} → ℤ) := Fintype.piFinset fun _ ↦ ({-1, 0, 1} : Finset ℤ)
  have hS : S.card = 3 ^ (d - 1) := by simp [S, Fintype.card_piFinset, card_ne_fin d r]
  have hp2 : ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) (mod4 (p r - (s.val : ZMod n))) = 0 := by
    rw [genPatchellSpiroCAT_eq_catCell, catCell_eq_A_iff] at hp; exact hp
  have hmem_iff (q : (Fin d → ZMod n) × (Fin d → ℤ)) :
      q ∈ catsContaining (genPatchellSpiroCAT hn r s ε) p ↔
        q.1 = p - castStep (fun _ ↦ n) q.2 ∧ q.2 ∈ stepVectors d ∧ q.2 r ≠ 0 ∧
          genPatchellSpiroCAT hn r s ε (p - castStep (fun _ ↦ n) q.2) = Letter.C := by
    rw [mem_catsContaining, genPatchellSpiroCAT_isWordAt_iff]; constructor
    · rintro ⟨⟨⟨hy, hyr⟩, hqC⟩, hqp⟩
      have hq1 : q.1 = p - castStep (fun _ ↦ n) q.2 := by
        rcases hqp with rfl | h1 | h2
        · rw [hp] at hqC; exact absurd hqC (by decide)
        · rw [h1]; abel
        · have hT := ((isWordAt_cat_iff _ q.1 q.2).1
            ((genPatchellSpiroCAT_isWordAt_iff hn r s ε q.1 q.2).2 ⟨⟨hy, hyr⟩, hqC⟩)).2.2.2
          rw [← h2, hp] at hT; exact absurd hT (by decide)
      exact ⟨hq1, hy, hyr, by rwa [← hq1]⟩
    · rintro ⟨hq1, hy, hyr, hpC⟩
      exact ⟨⟨⟨hy, hyr⟩, by rwa [hq1]⟩, Or.inr (Or.inl (by rw [hq1]; abel))⟩
  have hC_step (z : {j : Fin d // j ≠ r} → ℤ) (t : ℤ) :
      genPatchellSpiroCAT hn r s ε (p - castStep (fun _ ↦ n) fun i ↦
          if h : i = r then t else z ⟨i, h⟩) =
        catCell (mod4 (p r - (s.val : ZMod n)) - (t : ZMod 4))
          (ε (fun j ↦ mod2 (p j.1 - (z j : ZMod n)))) := by
    let y : Fin d → ℤ := fun i ↦ if h : i = r then t else z ⟨i, h⟩
    rw [genPatchellSpiroCAT_eq_catCell,
      show mod4 ((p - castStep (fun _ ↦ n) y) r - (s.val : ZMod n)) =
          mod4 (p r - (s.val : ZMod n)) - (t : ZMod 4) by
        rw [Pi.sub_apply, castStep_apply, show y r = t by simp [y],
          show p r - (t : ZMod n) - (s.val : ZMod n) =
            (p r - (s.val : ZMod n)) - (t : ZMod n) by ring, map_sub, map_intCast],
      show (fun j : {j : Fin d // j ≠ r} ↦ mod2 ((p - castStep (fun _ ↦ n) y) j.1)) =
          fun j : {j : Fin d // j ≠ r} ↦ mod2 (p j.1 - (z j : ZMod n)) by
        ext j; simp [y, j.2, castStep_apply]]
  rw [← hS]; refine Finset.card_bij (fun q _ j ↦ q.2 j.1) ?_ ?_ ?_
  · intro q hq; rw [hmem_iff] at hq
    simp only [Fintype.mem_piFinset, Finset.mem_insert, Finset.mem_singleton, S]
    exact fun j ↦ (mem_stepVectors.1 hq.2.1).1 j.1
  · intro q₁ hq₁ q₂ hq₂ hrest; rw [hmem_iff] at hq₁ hq₂
    have hy1 := stepVector_coord_pm1 hq₁.2.1 hq₁.2.2.1
    have hy2 := stepVector_coord_pm1 hq₂.2.1 hq₂.2.2.1
    let z : {j : Fin d // j ≠ r} → ℤ := fun j ↦ q₁.2 j.1
    have hq1_eq : q₁.2 = fun i ↦ if h : i = r then q₁.2 r else z ⟨i, h⟩ := by
      ext i; by_cases hi : i = r <;> simp [z, hi]
    have hq2_eq : q₂.2 = fun i ↦ if h : i = r then q₂.2 r else z ⟨i, h⟩ := by
      ext i; by_cases hi : i = r
      · simp [hi]
      · simpa [z, hi] using (congrFun hrest ⟨i, hi⟩).symm
    obtain ⟨t0, _, ht0_uniq⟩ :=
      catCell_sub_pm1_eq_C_iff hp2 (ε (fun j ↦ mod2 (p j.1 - (z j : ZMod n))))
    have hC1 := hq₁.2.2.2; have hC2 := hq₂.2.2.2
    rw [hq1_eq, hC_step z (q₁.2 r)] at hC1; rw [hq2_eq, hC_step z (q₂.2 r)] at hC2
    have hy_eq : q₁.2 = q₂.2 := by
      rw [hq1_eq, hq2_eq, ((ht0_uniq _ hy1).1 hC1).trans ((ht0_uniq _ hy2).1 hC2).symm]
    exact Prod.ext (hq₁.1.trans (hy_eq ▸ hq₂.1.symm)) hy_eq
  · intro z hz; simp only [Fintype.mem_piFinset, Finset.mem_insert, Finset.mem_singleton, S] at hz
    obtain ⟨t0, ht0_pm1, ht0_uniq⟩ :=
      catCell_sub_pm1_eq_C_iff hp2 (ε (fun j ↦ mod2 (p j.1 - (z j : ZMod n))))
    let y : Fin d → ℤ := fun i ↦ if h : i = r then t0 else z ⟨i, h⟩
    have hy_step : y ∈ stepVectors d := by
      rw [mem_stepVectors]
      have ht0_ne : t0 ≠ 0 := by rcases ht0_pm1 with h | h <;> omega
      refine ⟨fun i ↦ ?_, fun h0 ↦ ht0_ne (by simpa [y] using congrFun h0 r)⟩
      by_cases hi : i = r <;> [subst hi; simp only [y, hi, ↓reduceDIte]]
      · rcases ht0_pm1 with h | h <;> simp [y, h]
      · exact hz ⟨i, hi⟩
    have hpC : genPatchellSpiroCAT hn r s ε (p - castStep (fun _ ↦ n) y) = Letter.C := by
      rw [show y = fun i ↦ if h : i = r then t0 else z ⟨i, h⟩ from rfl, hC_step z t0]
      exact (ht0_uniq t0 ht0_pm1).2 rfl
    refine ⟨(p - castStep (fun _ ↦ n) y, y), ?_, by ext ⟨j, hj⟩; simp [y, hj]⟩
    rw [hmem_iff]; exact ⟨rfl, hy_step, by rcases ht0_pm1 with h | h <;> simp [y, h], hpC⟩

/-- Per-point `CAT` containment counts (`3` for `A`, `6` for `C` or `T`) in both 2-dimensional
Patchell--Spiro labelings. -/
theorem figExamples_counts {n : ℕ} [NeZero n] (hn : 4 ∣ n) :
    (∀ p, patchellSpiro2D hn p = Letter.A → (catsContaining (patchellSpiro2D hn) p).card = 3) ∧
      (∀ p, patchellSpiro2D hn p = Letter.C ∨ patchellSpiro2D hn p = Letter.T →
        (catsContaining (patchellSpiro2D hn) p).card = 6) ∧
      (∀ p, modifiedPatchellSpiro2D hn p = Letter.A →
        (catsContaining (modifiedPatchellSpiro2D hn) p).card = 3) ∧
      (∀ p, modifiedPatchellSpiro2D hn p = Letter.C ∨
          modifiedPatchellSpiro2D hn p = Letter.T →
        (catsContaining (modifiedPatchellSpiro2D hn) p).card = 6) := by
  simp only [patchellSpiro2D_eq_gen, modifiedPatchellSpiro2D_eq_gen]
  exact ⟨fun _ h ↦ by simpa using catsContaining_genPatchellSpiroCAT_A hn 0 0 _ h,
    fun _ h ↦ by simpa using catsContaining_genPatchellSpiroCAT_C_or_T hn 0 0 _ h,
    fun _ h ↦ by simpa using catsContaining_genPatchellSpiroCAT_A hn 0 0 _ h,
    fun _ h ↦ by simpa using catsContaining_genPatchellSpiroCAT_C_or_T hn 0 0 _ h⟩

/-- Specialization of `figExamples_counts` to `n = 8`. -/
theorem figExamples_counts_eight :
    let hn : 4 ∣ 8 := by decide
    (∀ p, patchellSpiro2D hn p = Letter.A → (catsContaining (patchellSpiro2D hn) p).card = 3) ∧
      (∀ p, patchellSpiro2D hn p = Letter.C ∨ patchellSpiro2D hn p = Letter.T →
        (catsContaining (patchellSpiro2D hn) p).card = 6) ∧
      (∀ p, modifiedPatchellSpiro2D hn p = Letter.A →
        (catsContaining (modifiedPatchellSpiro2D hn) p).card = 3) ∧
      (∀ p, modifiedPatchellSpiro2D hn p = Letter.C ∨
          modifiedPatchellSpiro2D hn p = Letter.T →
        (catsContaining (modifiedPatchellSpiro2D hn) p).card = 6) :=
  figExamples_counts (by decide)

/-! ### Enumeration of generalized Patchell--Spiro labelings -/

/-- The `d * 2^(2^(d - 1) + 1)` generalized Patchell--Spiro labelings are all distinct. -/
theorem card_genPatchellSpiroCAT_examples {d n : ℕ} [NeZero n] (hn : 4 ∣ n) :
    (Finset.univ.image
      (fun p : (Σ r : Fin d, ZMod 2 × (({j : Fin d // j ≠ r} → ZMod 2) → Bool)) ↦
        genPatchellSpiroCAT hn p.1 p.2.1 p.2.2)).card = d * 2 ^ (2 ^ (d - 1) + 1) := by
  let mod2 := ZMod.castHom (dvd_trans (by decide : 2 ∣ 4) hn) (ZMod 2)
  let mod4 := ZMod.castHom hn (ZMod 4)
  have hinj : Function.Injective
      (fun p : (Σ r : Fin d, ZMod 2 × (({j : Fin d // j ≠ r} → ZMod 2) → Bool)) ↦
        genPatchellSpiroCAT hn p.1 p.2.1 p.2.2) := by
    rintro ⟨r₁, s₁, ε₁⟩ ⟨r₂, s₂, ε₂⟩ h; dsimp only at h
    have hA_iff (r : Fin d) s ε x : genPatchellSpiroCAT hn r s ε x = Letter.A ↔
        ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) (mod4 (x r - (s.val : ZMod n))) = 0 := by
      rw [genPatchellSpiroCAT_eq_catCell, catCell_eq_A_iff]
    let x₀ : Fin d → ZMod n := fun _ ↦ (s₁.val : ZMod n)
    have h2 : genPatchellSpiroCAT hn r₂ s₂ ε₂ x₀ = Letter.A := by rw [← h, hA_iff]; simp [x₀]
    have hr : r₁ = r₂ := by
      by_contra hne
      let x₁ := Function.update x₀ r₂ (x₀ r₂ + 1)
      have hx1_2 : genPatchellSpiroCAT hn r₂ s₂ ε₂ x₁ = Letter.A := by
        rw [← h, hA_iff]; simp [x₁, Function.update_of_ne hne, x₀]
      rw [hA_iff, castHom_comp_two_four hn] at h2 hx1_2
      have hx1_sub : x₁ r₂ - (s₂.val : ZMod n) = (x₀ r₂ - (s₂.val : ZMod n)) + 1 := by
        dsimp only [x₁]; rw [Function.update_self]; ring
      have h10 : (1 : ZMod 2) = 0 := by
        rw [← add_sub_cancel_left (mod2 (x₀ r₂ - (s₂.val : ZMod n))) 1, ← map_one mod2,
          ← map_add, ← hx1_sub, hx1_2, h2, sub_self]
      exact absurd h10 (by decide)
    subst hr
    have hs : s₁ = s₂ := by
      rw [hA_iff, castHom_comp_two_four hn] at h2
      simpa [x₀, map_sub, sub_eq_zero] using h2
    subst hs
    have hε : ε₁ = ε₂ := by
      funext y
      let x : Fin d → ZMod n := fun i ↦
        if hi : i = r₁ then ((s₁.val + 1 : ℕ) : ZMod n) else ((y ⟨i, hi⟩).val : ZMod n)
      have hx_eq := congrFun h x
      have hx_r : x r₁ - (s₁.val : ZMod n) = 1 := by simp [x]
      have hy_arg : (fun j : {j : Fin d // j ≠ r₁} ↦ mod2 (x j.1)) = y := by
        ext j; simp [x, j.2]
      rw [genPatchellSpiroCAT_def, genPatchellSpiroCAT_def] at hx_eq; dsimp only at hx_eq
      rw [hx_r, map_one, map_one, hy_arg] at hx_eq
      cases h1 : ε₁ y <;> cases h2' : ε₂ y <;> simp [h1, h2'] at hx_eq ⊢
    exact Sigma.ext rfl (heq_of_eq (Prod.ext rfl hε))
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_sigma]
  have hterm (r : Fin d) : Fintype.card (ZMod 2 × (({j : Fin d // j ≠ r} → ZMod 2) → Bool)) =
      2 ^ (2 ^ (d - 1) + 1) := by
    rw [Fintype.card_prod, ZMod.card, Fintype.card_fun, Fintype.card_bool, Fintype.card_fun,
      ZMod.card, card_ne_fin d r, pow_add, pow_one, mul_comm]
  simp [hterm]

/-! ### General word labelings -/

private lemma nat_mul_card_eq {k M A d n : ℕ} (hM : 2 * k = M) (hfib : M * A = n ^ d) :
    k * (A * (2 * 3 ^ (d - 1))) = 3 ^ (d - 1) * n ^ d := by
  calc k * (A * (2 * 3 ^ (d - 1))) = (2 * k * A) * 3 ^ (d - 1) := by ring
    _ = (M * A) * 3 ^ (d - 1) := by rw [hM]
    _ = 3 ^ (d - 1) * n ^ d := by rw [hfib, mul_comm]

private lemma countWord_of_fold_aux {d n M : ℕ} {α : Type*} [DecidableEq α] [NeZero n]
    [NeZero M] {w : List α} (hw2 : 2 ≤ w.length) (hwnodup : w.Nodup)
    (hM : M = 2 * w.length - 2) (hm : M ∣ n) (r : Fin d) (c : ZMod n)
    {L : (Fin d → ZMod n) → α}
    (hL : ∀ x, L x =
      w[foldIndex w.length (ZMod.castHom hm (ZMod M) (x r - c)).val]'(foldIndex_lt hw2)) :
    (w.length - 1) * countWord w L = 3 ^ (d - 1) * n ^ d := by
  have hocc_iff : ∀ x y, IsWordAt w L x y ↔
      ZMod.castHom hm (ZMod M) (x r - c) = 0 ∧ y ∈ stepVectors d ∧ y r ≠ 0 := by
    intro x y; rw [isWordAt_def]
    have hstep (k : ℕ) :
        ZMod.castHom hm (ZMod M) ((x + (k : ℤ) • castStep (fun _ ↦ n) y) r - c) =
          ZMod.castHom hm (ZMod M) (x r - c) + (k : ZMod M) * (y r : ZMod M) := by
      rw [Pi.add_apply, Pi.smul_apply, castStep_apply, zsmul_eq_mul,
        show x r + (k : ℤ) * (y r : ZMod n) - c = (x r - c) + (k : ℤ) * (y r : ZMod n) by ring,
        map_add, map_mul, map_intCast, map_intCast, Int.cast_natCast]
    constructor
    · rintro ⟨hy, hk⟩
      have hk0 := hk ⟨0, by omega⟩
      simp only [Fin.getElem_fin, Nat.cast_zero, zero_smul, add_zero, hL x] at hk0
      have hx0 : ZMod.castHom hm (ZMod M) (x r - c) = 0 := (ZMod.val_eq_zero _).1
        ((foldIndex_eq_zero_iff hw2
          (hM ▸ ZMod.val_lt (ZMod.castHom hm (ZMod M) (x r - c)))).1
          (hwnodup.getElem_inj_iff.1 hk0))
      have hk1 := hk ⟨1, by omega⟩
      rw [hL, Fin.getElem_fin, show ZMod.castHom hm (ZMod M)
        ((x + ((⟨1, by omega⟩ : Fin w.length) : ℤ) • castStep (fun _ ↦ n) y) r - c) =
        (y r : ZMod M) by simpa [hx0] using hstep 1] at hk1
      have hfold1 : foldIndex w.length (y r : ZMod M).val = 1 := hwnodup.getElem_inj_iff.1 hk1
      refine ⟨hx0, hy, fun hyr0 ↦ ?_⟩
      rw [hyr0, Int.cast_zero, ZMod.val_zero, foldIndex_of_lt (by omega)] at hfold1
      exact absurd hfold1 (by decide)
    · rintro ⟨hx0, hy, hyr0⟩; refine ⟨hy, fun k ↦ ?_⟩
      rw [hL, Fin.getElem_fin]; congr 1
      have hstepk := hstep k.1; rw [hx0, zero_add] at hstepk
      rw [show (k : ℤ) = (k.1 : ℤ) from rfl, hstepk]
      rcases stepVector_coord_pm1 hy hyr0 with h | h
      · rw [h, Int.cast_neg, Int.cast_one, mul_neg_one]
        by_cases hk0 : k.1 = 0
        · simp [hk0, foldIndex_of_lt (by omega : 0 < w.length)]
        · have hcast : -((k.1 : ℕ) : ZMod M) = ((M - k.1 : ℕ) : ZMod M) := by
            rw [Nat.cast_sub (by omega : k.1 ≤ M), ZMod.natCast_self, zero_sub]
          rw [hcast, ZMod.val_natCast_of_lt (by omega : M - k.1 < M), foldIndex_def]
          split_ifs <;> omega
      · rw [h, Int.cast_one, mul_one, ZMod.val_natCast_of_lt (by omega : k.1 < M),
          foldIndex_of_lt k.isLt]
  have hocc : wordOccurrences w L =
      (Finset.univ.filter fun x ↦ ZMod.castHom hm (ZMod M) (x r - c) = 0) ×ˢ
        ((stepVectors d).filter fun y ↦ y r ≠ 0) := by
    ext ⟨x, y⟩; simp only [mem_wordOccurrences, Finset.mem_product, Finset.mem_filter,
      Finset.mem_univ, true_and]; exact hocc_iff x y
  rw [countWord_def, hocc, Finset.card_product, card_stepVectors_coord_ne_zero]
  exact nat_mul_card_eq (by omega) (card_filter_castHom_coord_eq_zero hm r c)

/-- Exact `w`-count `(3^(d-1) / (w.length - 1)) n^d` for generalized Patchell--Spiro word
labelings when `w` has length `≥ 2` and distinct letters. -/
theorem genPatchellSpiroWord_countWord {d n : ℕ} {α : Type*} [DecidableEq α] [NeZero n]
    {w : List α} (hw2 : 2 ≤ w.length) (hwnodup : w.Nodup)
    {L : (Fin d → ZMod n) → α} (hL : IsGenPatchellSpiroWord w L) :
    (countWord w L : ℝ) = (3 : ℝ) ^ ((d : ℤ) - 1) / (w.length - 1 : ℝ) * (n : ℝ) ^ d := by
  rw [isGenPatchellSpiroWord_iff] at hL; obtain ⟨hm, hL'⟩ := hL
  split_ifs at hL' with hw3
  · obtain ⟨r, s, ε, hL_eq⟩ := hL'
    have hn4 : 4 ∣ n := by rwa [hw3] at hm
    have hcount : countWord w L = countCat (genPatchellSpiroCAT hn4 r s ε) := by
      rw [countCat_def, countWord_def, countWord_def]; congr 1; ext ⟨x, y⟩
      simp only [mem_wordOccurrences, isWordAt_def, and_congr_right_iff]; intro _
      have hletter (z) (k : Fin 3) : w[k.1]'(by rw [hw3]; exact k.isLt) = L z ↔
          [Letter.C, Letter.A, Letter.T][k.1] = genPatchellSpiroCAT hn4 r s ε z := by
        rw [hL_eq z]
        fin_cases k <;> cases genPatchellSpiroCAT hn4 r s ε z <;> simp [hwnodup.getElem_inj_iff]
      refine ⟨fun h k ↦ ?_, fun h k ↦ ?_⟩
      · have hk := h ⟨k.1, by rw [hw3]; exact k.isLt⟩
        simp only [Fin.getElem_fin] at hk ⊢; exact ((hletter _ k).1 hk.symm).symm
      · have hk := h ⟨k.1, by simpa [hw3] using k.isLt⟩
        simp only [Fin.getElem_fin] at hk ⊢
        exact ((hletter _ ⟨k.1, by simpa [hw3] using k.isLt⟩).2 hk.symm).symm
    rw [hcount, genPatchellSpiroCAT_countCat hn4 r s ε, hw3]; norm_num
  · obtain ⟨_, r, c, hL_eq⟩ := hL'
    have : NeZero (2 * w.length - 2) := ⟨by omega⟩
    have hmul : (w.length - 1) * countWord w L = 3 ^ (d - 1) * n ^ d :=
      countWord_of_fold_aux hw2 hwnodup rfl hm r c fun x ↦ by simpa using hL_eq x
    have hd : 1 ≤ d := by have := r.isLt; omega
    have hcast : ((w.length - 1 : ℕ) : ℝ) = (w.length : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ w.length), Nat.cast_one]
    have hreal : ((w.length : ℝ) - 1) * (countWord w L : ℝ) =
        (3 : ℝ) ^ (d - 1) * (n : ℝ) ^ d := by
      have h := congrArg (Nat.cast (R := ℝ)) hmul; push_cast at h; rwa [hcast] at h
    have hdiv := congrArg (· / ((w.length : ℝ) - 1)) hreal
    rw [mul_div_cancel_left₀ _ (hcast ▸ Nat.cast_ne_zero.2 (by omega))] at hdiv
    rw [show (d : ℤ) - 1 = ((d - 1 : ℕ) : ℤ) by omega, zpow_natCast, hdiv]; ring

end Papers.arxiv_2211_14887
