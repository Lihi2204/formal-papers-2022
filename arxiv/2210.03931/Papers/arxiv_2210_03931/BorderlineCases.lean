module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dragomir Ž. Djoković, "A few new orders for
   D-optimal matrices", arXiv:2210.03931, https://arxiv.org/abs/2210.03931. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_03931.ParameterSets

/-!
# Borderline D-Optimal Parameter Sets `λ = s` and `r = s` (`arXiv:2210.03931v1` §§4–5)

This module formalizes Sections 4 and 5 of Dragomir Ž. Djoković, *"A few new orders for D-optimal
matrices"* (`arXiv:2210.03931v1`), covering the two borderline families of normalized D-optimal
two-block difference-family parameter sets:

1. **Section 4 (`λ = s ↔ y = 0`, Table 2)**: equivalence `l = s ↔ y = 0`, closed-form family
   `(1 + x + x^2; x(x + 1)/2, x(x - 1)/2; x(x - 1)/2)`, Table 2 (`1 ≤ x ≤ 15`), containment of
   the KKS series for prime powers `x ∈ {2, 3, 4, 5, 7, 8, 9, 11, 13}` together with the degenerate
   `x = 1` case `(3; 1, 0; 0)` (`¬ IsPrimePow 1`, realized explicitly by `({1}, ∅)` in `ZMod 3`),
   and the `x = 15` (`v = 241`, order `482`) parameter verification.
2. **Section 5 (`r = s ↔ x = y`, Table 3)**: equivalence `r = s ↔ x = y`, closed-form family
   `(1 + 2x + 2x^2; x^2, x^2; x^2 - x)`, Table 3 (`1 ≤ x ≤ 15`), two-block multiplier coset and
   swap-inverse invariance, Whiteman (`W`) order coverage (`x = 1` via `2•1 - J` and `x = 2` via
   Brouwer's `(13, 4, 1)` design under standard Lean axioms; `x ∈ {3, 5, 7, 9, 11, 13}` via
   `exists_isDOptimalMatrix_whiteman_series`), open problems `BorderlineEqualBlockDSQuestion` and
   `KswxConjecture`, and cyclic difference-family constructions with D-optimal matrices at `x = 1`
   (`v = 5`), `x = 2` (`v = 13`, inequivalent `μ = 5` and `μ = 1` difference-set solutions),
   `x = 6` (`v = 85`, `μ = 3`), `x = 7` (`v = 113`, inequivalent `μ = 2` and `μ = 15` families and
   swap equivalence of `(X₁, 2X₁)` with `(X₁, 15X₁)`), and `x = 8` (`v = 145`).

## Main declarations

- `borderline_zero_iff`, `borderline_zero_formula`, `table2Params_valid`, `table2_kks_coverage`,
  `table2_x15_order_482`: borderline `λ = s` (`y = 0`) characterization, Table 2, and KKS coverage.
- `borderline_diag_iff`, `borderline_diag_formula`, `table3Params_valid`,
  `isTwoBlockDFMultiplier_coset`, `isTwoBlockDFMultiplier_swap_inv`, `table3_whiteman_coverage`:
  borderline `r = s` (`x = y`) characterization, Table 3, multiplier properties, and Whiteman
  coverage.
- `BorderlineEqualBlockDSQuestion`, `KswxConjecture`: open difference-set question and KSWX
  conjecture.
- `x85_isTwoBlockDF`, `x113_1_isTwoBlockDF`, `x113_2_isTwoBlockDF`, `x145_printed_not_df`,
  `x145_repaired_df_11`, `x145_repaired_df_14`: explicit borderline cyclic difference families.

## Source correspondence

- `main.tex` (`arXiv:2210.03931v1`):
  - Section `\label{y=0}` / `\label{prv-sl}` (`main.tex:332-379`): Eq. `\label{PS-0}`, Table 2.
  - Section `\label{x=y}` / `\label{drg-sl}` (`main.tex:380-457`): Eq. `\label{PS=}`, Table 3,
    equal-block difference-set question, KSWX multiplier conjecture, and `x = 6, 7, 8`
    constructions.
-/

public section

namespace Papers.arxiv_2210_03931

open Matrix Finset

section FastBitmaskHelpers

private lemma zmod_mem_iff_list {v : ℕ} [NeZero v] {S : Finset (ZMod v)} {L : List ℕ}
    (h1 : ∀ x ∈ S, x.val ∈ L) (h2 : ∀ a ∈ L, (a : ZMod v) ∈ S) :
    ∀ x : ZMod v, x ∈ S ↔ x.val ∈ L :=
  fun x ↦ ⟨h1 x, fun hx ↦ ZMod.natCast_zmod_val x ▸ h2 x.val hx⟩

private def zmodFinsetOfList {v : ℕ} : List ℕ → Finset (ZMod v)
  | [] => ∅
  | [a] => {(a : ZMod v)}
  | a :: b :: t => insert (a : ZMod v) (zmodFinsetOfList (b :: t))

private lemma zmod_mem_iff_of_eq {v : ℕ} [NeZero v] {S : Finset (ZMod v)} {L : List ℕ}
    (hlt : L.all (fun a ↦ decide (a < v)) = true) (hS : S = zmodFinsetOfList L) :
    ∀ x : ZMod v, x ∈ S ↔ x.val ∈ L := by
  subst hS
  induction L with
  | nil => simp [zmodFinsetOfList]
  | cons a t ih =>
    cases t with
    | nil =>
      intro x
      simp only [zmodFinsetOfList, Finset.mem_singleton, List.mem_singleton]
      have ha : a < v := of_decide_eq_true (List.all_eq_true.mp hlt a List.mem_cons_self)
      exact ⟨fun hx ↦ hx ▸ ZMod.val_natCast_of_lt ha, fun hx ↦ (ZMod.natCast_zmod_val x ▸ hx ▸ rfl)⟩
    | cons b t' =>
      intro x
      have hlt' : (b :: t').all (fun c ↦ decide (c < v)) = true :=
        List.all_eq_true.mpr fun c hc ↦
          List.all_eq_true.mp hlt c (List.mem_cons_of_mem a hc)
      have ih' := ih hlt' x
      simp only [zmodFinsetOfList, Finset.mem_insert, List.mem_cons] at ih' ⊢
      have ha : a < v := of_decide_eq_true (List.all_eq_true.mp hlt a List.mem_cons_self)
      constructor
      · rintro (rfl | hx)
        · exact Or.inl (ZMod.val_natCast_of_lt ha)
        · exact Or.inr (ih'.mp hx)
      · rintro (hx | hx)
        · exact Or.inl (ZMod.natCast_zmod_val x ▸ hx ▸ rfl)
        · exact Or.inr (ih'.mpr hx)

private def balSumAux (f : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, len => if len = 0 then 0 else f lo
  | k + 1, lo, len =>
    if len ≤ 1 then (if len = 0 then 0 else f lo)
    else
      let mid := len / 2
      balSumAux f k lo mid + balSumAux f k (lo + mid) (len - mid)

private lemma balSumAux_eq (f : ℕ → ℕ) (k lo len : ℕ) (hlen : len ≤ 2 ^ k) :
    balSumAux f k lo len = ((List.range len).map (fun i ↦ f (lo + i))).sum := by
  induction k generalizing lo len with
  | zero =>
    have h01 : len = 0 ∨ len = 1 := by simp only [pow_zero] at hlen; omega
    rcases h01 with rfl | rfl <;> simp [balSumAux]
  | succ k ih =>
    by_cases hle : len ≤ 1
    · have h01 : len = 0 ∨ len = 1 := by omega
      rcases h01 with rfl | rfl <;> simp [balSumAux]
    · have hmid1 : len / 2 ≤ 2 ^ k := by rw [Nat.pow_succ] at hlen; omega
      have hmid2 : len - len / 2 ≤ 2 ^ k := by rw [Nat.pow_succ] at hlen; omega
      simp only [balSumAux, hle, ↓reduceIte]
      rw [ih lo (len / 2) hmid1, ih (lo + len / 2) (len - len / 2) hmid2]
      conv_rhs =>
        rw [← Nat.add_sub_of_le (Nat.div_le_self len 2), List.range_add, List.map_append,
          List.sum_append, List.map_map]
      congr 1
      refine congrArg List.sum (List.map_congr_left fun i _ ↦ ?_)
      simp [Function.comp_apply, Nat.add_assoc]

private lemma foldl_add_eq_sum_map' (L : List ℕ) (f : ℕ → ℕ) (init : ℕ) :
    L.foldl (fun acc d ↦ acc + f d) init = init + (L.map f).sum := by
  induction L generalizing init with
  | nil => simp
  | cons a t ih => simp [List.foldl_cons, ih (init + f a), Nat.add_assoc]

private lemma zmodOrbitUnion_mem_iff_list {v : ℕ} [NeZero v] (H R : Finset (ZMod v))
    (LH LR L : List ℕ)
    (hH : ∀ h : ZMod v, h ∈ H ↔ h.val ∈ LH) (hR : ∀ r : ZMod v, r ∈ R ↔ r.val ∈ LR)
    (hltH : ∀ a ∈ LH, a < v) (hltR : ∀ b ∈ LR, b < v)
    (h1 : (LH.flatMap fun h ↦ LR.map fun r ↦ (h * r) % v).all (fun c ↦ c ∈ L) = true)
    (h2 : L.all (fun c ↦ LH.any fun h ↦ LR.any fun r ↦ (h * r) % v == c) = true)
    (x : ZMod v) :
    x ∈ Finset.zmodOrbitUnion H R ↔ x.val ∈ L := by
  rw [Finset.mem_zmodOrbitUnion_iff]
  constructor
  · rintro ⟨h, hh, r, hr, rfl⟩
    have hmem : (h.val * r.val) % v ∈ LH.flatMap fun a ↦ LR.map fun b ↦ (a * b) % v :=
      List.mem_flatMap.mpr ⟨h.val, (hH h).mp hh, List.mem_map.mpr ⟨r.val, (hR r).mp hr, rfl⟩⟩
    have hc := of_decide_eq_true (List.all_eq_true.mp h1 _ hmem)
    simpa only [ZMod.val_mul] using hc
  · intro hxL
    have hany := List.all_eq_true.mp h2 x.val hxL
    rw [List.any_eq_true] at hany
    rcases hany with ⟨h₀, hh₀, hanyR⟩
    rw [List.any_eq_true] at hanyR
    rcases hanyR with ⟨r₀, hr₀, heq⟩
    have hmod : (h₀ * r₀) % v = x.val := beq_iff_eq.mp heq
    refine ⟨(h₀ : ZMod v), (hH _).mpr ?_, (r₀ : ZMod v), (hR _).mpr ?_, ?_⟩
    · rwa [ZMod.val_natCast_of_lt (hltH h₀ hh₀)]
    · rwa [ZMod.val_natCast_of_lt (hltR r₀ hr₀)]
    · rw [← Nat.cast_mul, ← ZMod.natCast_mod, hmod, ZMod.natCast_zmod_val]

private lemma image_mul_mem_iff_list {v : ℕ} [NeZero v] (X : Finset (ZMod v)) (μ : ℕ)
    (LX LY : List ℕ) (hX : ∀ x : ZMod v, x ∈ X ↔ x.val ∈ LX) (hltX : ∀ a ∈ LX, a < v)
    (h1 : LX.all (fun a ↦ (μ * a) % v ∈ LY) = true)
    (h2 : LY.all (fun b ↦ LX.any fun a ↦ (μ * a) % v == b) = true)
    (y : ZMod v) :
    y ∈ X.image ((μ : ZMod v) * ·) ↔ y.val ∈ LY := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hc := of_decide_eq_true (List.all_eq_true.mp h1 x.val ((hX x).mp hx))
    rwa [ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod]
  · intro hyL
    have hany := List.all_eq_true.mp h2 y.val hyL
    rw [List.any_eq_true] at hany
    rcases hany with ⟨a, ha, heq⟩
    have hmod : (μ * a) % v = y.val := beq_iff_eq.mp heq
    refine ⟨(a : ZMod v), (hX _).mpr ?_, ?_⟩
    · rwa [ZMod.val_natCast_of_lt (hltX a ha)]
    · rw [← Nat.cast_mul, ← ZMod.natCast_mod, hmod, ZMod.natCast_zmod_val]

private lemma card_eq_length_of_mem_iff {v : ℕ} [NeZero v] (X : Finset (ZMod v)) (L : List ℕ)
    (hX : ∀ x : ZMod v, x ∈ X ↔ x.val ∈ L) (hnd : L.Nodup) (hlt : ∀ a ∈ L, a < v) :
    X.card = L.length := by
  rw [← List.toFinset_card_of_nodup hnd]
  refine Finset.card_bij (fun x _ ↦ x.val) (fun x hx ↦ List.mem_toFinset.mpr ((hX x).mp hx))
    (fun x₁ _ x₂ _ heq ↦ by rw [← ZMod.natCast_zmod_val x₁, ← ZMod.natCast_zmod_val x₂, heq])
    fun a ha ↦ ?_
  have halt : a < v := hlt a (List.mem_toFinset.mp ha)
  refine ⟨(a : ZMod v), (hX _).mpr ?_, ZMod.val_natCast_of_lt halt⟩
  rw [ZMod.val_natCast_of_lt halt]
  exact List.mem_toFinset.mp ha

private lemma mask_iff_of_mem_iff {v : ℕ} (X : Finset (ZMod v)) (L : List ℕ)
    (mask : ℕ) (hX : ∀ x : ZMod v, x ∈ X ↔ x.val ∈ L)
    (hmask : (List.range v).all (fun j ↦ decide (j ∈ L) == mask.testBit j) = true)
    (j : Fin v) :
    (j.val : ZMod v) ∈ X ↔ mask.testBit j.val = true := by
  rw [hX, ZMod.val_natCast_of_lt j.isLt]
  have h1 := beq_iff_eq.mp (List.all_eq_true.mp hmask j.val (List.mem_range.mpr j.isLt))
  rw [← decide_eq_true_eq (p := j.val ∈ L), h1]

private lemma hcov_of_list {v : ℕ} [NeZero v] (H T : Finset (ZMod v)) (LH LT : List ℕ)
    (hH : ∀ h : ZMod v, h ∈ H ↔ h.val ∈ LH) (hT : ∀ t : ZMod v, t ∈ T ↔ t.val ∈ LT)
    (hltH : ∀ a ∈ LH, a < v) (hltT : ∀ b ∈ LT, b < v)
    (hcov : (List.range v).all (fun d ↦ d == 0 ||
      LT.any fun t ↦ LH.any fun h ↦ ((h * t) % v == d) || ((h * t + d) % v == 0)) = true)
    (d : ZMod v) (hd : d ≠ 0) :
    ∃ t ∈ T, ∃ h ∈ H, d = h * t ∨ d = -(h * t) := by
  have hd_val_ne : d.val ≠ 0 := fun hz ↦ hd (by rw [← ZMod.natCast_zmod_val d, hz, Nat.cast_zero])
  have h1 := List.all_eq_true.mp hcov d.val (List.mem_range.mpr (ZMod.val_lt d))
  rw [Bool.or_eq_true, beq_iff_eq] at h1
  rcases h1 with h0 | hany
  · exact absurd h0 hd_val_ne
  · rw [List.any_eq_true] at hany
    rcases hany with ⟨t₀, ht₀, hanyH⟩
    rw [List.any_eq_true] at hanyH
    rcases hanyH with ⟨h₀, hh₀, hor⟩
    refine ⟨(t₀ : ZMod v), (hT _).mpr (by rwa [ZMod.val_natCast_of_lt (hltT t₀ ht₀)]),
      (h₀ : ZMod v), (hH _).mpr (by rwa [ZMod.val_natCast_of_lt (hltH h₀ hh₀)]), ?_⟩
    rw [Bool.or_eq_true, beq_iff_eq, beq_iff_eq] at hor
    rcases hor with heq | hadd
    · left; rw [← Nat.cast_mul, ← ZMod.natCast_mod, heq, ZMod.natCast_zmod_val]
    · right
      apply eq_neg_of_add_eq_zero_right
      rw [← Nat.cast_mul, ← ZMod.natCast_zmod_val d, ← Nat.cast_add, ZMod.natCast_eq_zero_iff]
      exact Nat.dvd_of_mod_eq_zero hadd

private lemma zmodOrbitUnion_image_mul {v : ℕ} (H R : Finset (ZMod v)) (μ : ZMod v) :
    Finset.zmodOrbitUnion H (R.image (μ * ·)) = (Finset.zmodOrbitUnion H R).image (μ * ·) := by
  ext x
  simp only [Finset.mem_zmodOrbitUnion_iff, Finset.mem_image]
  constructor
  · rintro ⟨h, hh, _, ⟨r, hr, rfl⟩, rfl⟩; exact ⟨h * r, ⟨h, hh, r, hr, rfl⟩, by ring⟩
  · rintro ⟨_, ⟨h, hh, r, hr, rfl⟩, rfl⟩; exact ⟨h, hh, μ * r, ⟨r, hr, rfl⟩, by ring⟩

private lemma orbit_hinv_of_list {v : ℕ} [NeZero v] (H : Finset (ZMod v)) (LH : List ℕ)
    (hH : ∀ h : ZMod v, h ∈ H ↔ h.val ∈ LH) (hltH : ∀ a ∈ LH, a < v)
    (hinv : LH.all (fun a ↦ LH.any fun b ↦ (a * b) % v == 1 % v) = true) :
    ∀ h ∈ H, ∃ h' ∈ H, h * h' = 1 := by
  intro h hh
  have hany := List.all_eq_true.mp hinv h.val ((hH h).mp hh)
  rw [List.any_eq_true] at hany
  rcases hany with ⟨b, hb, heq⟩
  have hmod : (h.val * b) % v = 1 % v := beq_iff_eq.mp heq
  refine ⟨(b : ZMod v), (hH _).mpr (by rwa [ZMod.val_natCast_of_lt (hltH b hb)]), ?_⟩
  calc h * (b : ZMod v) = ((h.val * b : ℕ) : ZMod v) := by rw [Nat.cast_mul, ZMod.natCast_zmod_val]
    _ = ((1 % v : ℕ) : ZMod v) := by rw [← ZMod.natCast_mod, hmod]
    _ = 1 := by rw [ZMod.natCast_mod, Nat.cast_one]

private lemma orbit_hmul_of_list {v : ℕ} (H : Finset (ZMod v)) (LH : List ℕ)
    (hH : ∀ h : ZMod v, h ∈ H ↔ h.val ∈ LH)
    (hmul : LH.all (fun a ↦ LH.all fun b ↦ (a * b) % v ∈ LH) = true) :
    ∀ h₁ ∈ H, ∀ h₂ ∈ H, h₁ * h₂ ∈ H := fun h₁ hh₁ h₂ hh₂ ↦
  (hH _).mpr (by
    have hc := of_decide_eq_true (List.all_eq_true.mp
      (List.all_eq_true.mp hmul h₁.val ((hH h₁).mp hh₁)) h₂.val ((hH h₂).mp hh₂))
    rwa [ZMod.val_mul])

private lemma isUnit_of_mul_eq_one {v : ℕ} (a b : ZMod v) (h : a * b = 1) : IsUnit a :=
  ⟨⟨a, b, h, mul_comm a b ▸ h⟩, rfl⟩

private lemma verify_orbit_df {v r s l : ℕ} [NeZero v]
    (H I T X Y : Finset (ZMod v)) (μ : ℕ)
    (LH LI LT LX LY : List ℕ) (maskX maskY : ℕ)
    (hH : ∀ h : ZMod v, h ∈ H ↔ h.val ∈ LH)
    (hI : ∀ x : ZMod v, x ∈ I ↔ x.val ∈ LI)
    (hT : ∀ t : ZMod v, t ∈ T ↔ t.val ∈ LT)
    (hXeq : Finset.zmodOrbitUnion H I = X)
    (hYeq : Y = X.image ((μ : ZMod v) * ·))
    (hltH : ∀ a ∈ LH, a < v) (hltI : ∀ a ∈ LI, a < v) (hltT : ∀ a ∈ LT, a < v)
    (hndX : LX.Nodup) (hltX : ∀ a ∈ LX, a < v) (hndY : LY.Nodup) (hltY : ∀ a ∈ LY, a < v)
    (hX1 : (LH.flatMap fun h ↦ LI.map fun a ↦ (h * a) % v).all (fun c ↦ c ∈ LX) = true)
    (hX2 : LX.all (fun c ↦ LH.any fun h ↦ LI.any fun a ↦ (h * a) % v == c) = true)
    (hY1 : LX.all (fun a ↦ (μ * a) % v ∈ LY) = true)
    (hY2 : LY.all (fun b ↦ LX.any fun a ↦ (μ * a) % v == b) = true)
    (hHinv : LH.all (fun a ↦ LH.any fun b ↦ (a * b) % v == 1 % v) = true)
    (hHmul : LH.all (fun a ↦ LH.all fun b ↦ (a * b) % v ∈ LH) = true)
    (hcov : (List.range v).all (fun d ↦ d == 0 ||
      LT.any fun t ↦ LH.any fun h ↦ ((h * t) % v == d) || ((h * t + d) % v == 0)) = true)
    (hmaskX : (List.range v).all (fun j ↦ decide (j ∈ LX) == maskX.testBit j) = true)
    (hmaskY : (List.range v).all (fun j ↦ decide (j ∈ LY) == maskY.testBit j) = true)
    (hcardX : LX.length = r) (hcardY : LY.length = s)
    (ht : LT.all (fun t ↦
      (LX.countP fun a ↦ maskX.testBit ((a + (v - t)) % v)) +
      (LY.countP fun a ↦ maskY.testBit ((a + (v - t)) % v)) == l) = true) :
    Finset.IsTwoBlockDifferenceFamily v r s l X Y := by
  have hmemX : ∀ x : ZMod v, x ∈ X ↔ x.val ∈ LX := fun x ↦
    hXeq ▸ zmodOrbitUnion_mem_iff_list H I LH LI LX hH hI hltH hltI hX1 hX2 x
  have hmemY : ∀ y : ZMod v, y ∈ Y ↔ y.val ∈ LY := fun y ↦
    hYeq ▸ image_mul_mem_iff_list X μ LX LY hmemX hltX hY1 hY2 y
  refine isTwoBlockDF_zmodOrbitUnion_fast H I (I.image ((μ : ZMod v) * ·)) T X Y LX LY
    maskX maskY hXeq (by rw [zmodOrbitUnion_image_mul, hXeq, ← hYeq])
    (orbit_hinv_of_list H LH hH hltH hHinv) (orbit_hmul_of_list H LH hH hHmul)
    (by rw [card_eq_length_of_mem_iff X LX hmemX hndX hltX, hcardX])
    (by rw [card_eq_length_of_mem_iff Y LY hmemY hndY hltY, hcardY])
    (hcov_of_list H T LH LT hH hT hltH hltT hcov)
    hndX hltX (fun i ↦ by rw [hmemX, ZMod.val_natCast_of_lt i.isLt])
    (mask_iff_of_mem_iff X LX maskX hmemX hmaskX)
    hndY hltY (fun i ↦ by rw [hmemY, ZMod.val_natCast_of_lt i.isLt])
    (mask_iff_of_mem_iff Y LY maskY hmemY hmaskY)
    fun t htT ↦ beq_iff_eq.mp (List.all_eq_true.mp ht t.val ((hT t).mp htT))

private lemma card_inter_of_mem_iff {v : ℕ} [NeZero v] (X Y : Finset (ZMod v)) (LX LY : List ℕ)
    (hX : ∀ x : ZMod v, x ∈ X ↔ x.val ∈ LX) (hY : ∀ y : ZMod v, y ∈ Y ↔ y.val ∈ LY)
    (hndX : LX.Nodup) (hltX : ∀ a ∈ LX, a < v) :
    (X ∩ Y).card = (LX.filter fun a ↦ a ∈ LY).length := by
  refine card_eq_length_of_mem_iff (X ∩ Y) (LX.filter fun a ↦ a ∈ LY) ?_ (hndX.filter _)
    fun a ha ↦ hltX a (List.mem_filter.mp ha).1
  intro x
  simp only [Finset.mem_inter, List.mem_filter, hX, hY, decide_eq_true_eq]

private lemma not_df_at_one_of_countP_ne {v r s l : ℕ} [NeZero v]
    (hv1 : 1 < v) (hd1 : (1 : ZMod v) ≠ 0) (X Y : Finset (ZMod v)) (LX LY : List ℕ)
    (maskX maskY : ℕ) (hndX : LX.Nodup) (hltX : ∀ a ∈ LX, a < v)
    (hX : ∀ x : ZMod v, x ∈ X ↔ x.val ∈ LX)
    (hmaskX : (List.range v).all (fun j ↦ decide (j ∈ LX) == maskX.testBit j) = true)
    (hndY : LY.Nodup) (hltY : ∀ a ∈ LY, a < v)
    (hY : ∀ y : ZMod v, y ∈ Y ↔ y.val ∈ LY)
    (hmaskY : (List.range v).all (fun j ↦ decide (j ∈ LY) == maskY.testBit j) = true)
    (hne : (LX.countP fun a ↦ maskX.testBit ((a + (v - 1)) % v)) +
      (LY.countP fun a ↦ maskY.testBit ((a + (v - 1)) % v)) ≠ l) :
    ¬ Finset.IsTwoBlockDifferenceFamily v r s l X Y := by
  intro hDF
  have hcnt := hDF.addDiffCount_add_eq hd1
  rw [Finset.addDiffCount_eq_card_filter_sub_mem,
    Finset.addDiffCount_eq_card_filter_sub_mem] at hcnt
  rw [show (1 : ZMod v) = ((1 : ℕ) : ZMod v) from Nat.cast_one.symm] at hcnt
  rw [card_filter_sub_mem_eq_countP X X LX maskX hndX hltX
      (fun i ↦ by rw [hX, ZMod.val_natCast_of_lt i.isLt])
      (mask_iff_of_mem_iff X LX maskX hX hmaskX) hv1,
    card_filter_sub_mem_eq_countP Y Y LY maskY hndY hltY
      (fun i ↦ by rw [hY, ZMod.val_natCast_of_lt i.isLt])
      (mask_iff_of_mem_iff Y LY maskY hY hmaskY) hv1] at hcnt
  exact hne hcnt

end FastBitmaskHelpers

section BorderlineLambdaEqS

/-- Borderline characterization `l = s ↔ y = 0` for `Finset.dOptimalParamOfPair x y`
(`main.tex:146, 335`). -/
theorem borderline_zero_iff (x y : ℕ) :
    (Finset.dOptimalParamOfPair x y).2.2.2 = (Finset.dOptimalParamOfPair x y).2.2.1 ↔ y = 0 :=
  Finset.dOptimalParamOfPair_eq_borderline_zero_iff x y

/-- Normalized parameter-set variant of `borderline_zero_iff`. -/
theorem borderline_zero_iff_of_normalized {v r s l : ℕ}
    (h : Finset.IsNormalizedDOptimalDFParamSet v r s l) :
    (Finset.pairOfDOptimalParam r s l).2 = 0 ↔ l = s := by
  have hdp := Finset.dOptimalParamOfPair_pairOfDOptimalParam h
  have hiff := borderline_zero_iff (Finset.pairOfDOptimalParam r s l).1
    (Finset.pairOfDOptimalParam r s l).2
  simp only [Finset.pairOfDOptimalParam_def] at hdp hiff ⊢
  rw [hdp] at hiff
  exact hiff.symm

/-- Closed-form parameters `(1 + x + x^2, x(x + 1)/2, x(x - 1)/2, x(x - 1)/2)` when `y = 0`
(`main.tex:337-339`, Eq. `(PS-0)`). -/
theorem borderline_zero_formula (x : ℕ) :
    Finset.dOptimalParamOfPair x 0 =
      (1 + x + x ^ 2, x * (x + 1) / 2, x * (x - 1) / 2, x * (x - 1) / 2) :=
  Finset.dOptimalParamOfPair_zero_right x

/-- The 15 normalized D-optimal parameter sets with `λ = s` (`1 ≤ x ≤ 15`) listed in Table 2
(`main.tex:351-372`). -/
def table2Params : List (ℕ × ℕ × ℕ × ℕ) :=
  [ (3, 1, 0, 0), (7, 3, 1, 1), (13, 6, 3, 3), (21, 10, 6, 6), (31, 15, 10, 10),
    (43, 21, 15, 15), (57, 28, 21, 21), (73, 36, 28, 28), (91, 45, 36, 36), (111, 55, 45, 45),
    (133, 66, 55, 55), (157, 78, 66, 66), (183, 91, 78, 78), (211, 105, 91, 91),
    (241, 120, 105, 105) ]

/-- Definitional unfolding of `table2Params`. -/
private lemma table2Params_def : table2Params =
    [ (3, 1, 0, 0), (7, 3, 1, 1), (13, 6, 3, 3), (21, 10, 6, 6), (31, 15, 10, 10),
      (43, 21, 15, 15), (57, 28, 21, 21), (73, 36, 28, 28), (91, 45, 36, 36), (111, 55, 45, 45),
      (133, 66, 55, 55), (157, 78, 66, 66), (183, 91, 78, 78), (211, 105, 91, 91),
      (241, 120, 105, 105) ] := by
  rfl

/-- Every entry of `table2Params` matches `dOptimalParamOfPair x 0` (`1 ≤ x ≤ 15`) and is a
normalized D-optimal parameter set (`main.tex:340, 351-372`). -/
theorem table2Params_valid :
    table2Params.length = 15 ∧ table2Params.Nodup ∧
      table2Params = ((List.range 15).map fun i ↦ Finset.dOptimalParamOfPair (i + 1) 0) ∧
      (∀ q ∈ table2Params, Finset.IsNormalizedDOptimalDFParamSet q.1 q.2.1 q.2.2.1 q.2.2.2) ∧
      (∀ x : ℕ, 1 ≤ x → x ≤ 15 → Finset.dOptimalParamOfPair x 0 ∈ table2Params) := by
  have hmap : table2Params =
      (List.range 15).map fun i ↦ Finset.dOptimalParamOfPair (i + 1) 0 := by
    simp only [table2Params_def, Finset.dOptimalParamOfPair_zero_right]
    decide
  refine ⟨by decide, by decide, hmap, ?_, ?_⟩
  · intro q hq
    rw [hmap, List.mem_map] at hq
    rcases hq with ⟨i, _, rfl⟩
    simpa only [Finset.dOptimalParamOfPair_zero_right] using
      Finset.isNormalizedDOptimalDFParamSet_dOptimalParamOfPair (Nat.zero_le (i + 1))
  · intro x hx1 hx15
    rw [hmap, List.mem_map]
    exact ⟨x - 1, List.mem_range.mpr (by omega), by rw [Nat.sub_add_cancel hx1]⟩

/-- Explicit `(3; 1, 0; 0)` cyclic difference family `({1}, ∅)` in `ZMod 3` and order-`6`
D-optimal matrix (`x = 1` in Table 2, `main.tex:356`), proved under standard Lean axioms. -/
theorem table2_x1_zmod3 :
    Finset.IsTwoBlockDifferenceFamily 3 1 0 0 ({1} : Finset (ZMod 3)) (∅ : Finset (ZMod 3)) ∧
      (Matrix.twoBlockArray (Matrix.circulantPmOneMatrix ({1} : Finset (ZMod 3)))
        (Matrix.circulantPmOneMatrix (∅ : Finset (ZMod 3)))).IsDOptimalMatrix ∧
      Matrix.maxPmOneDet 6 = Matrix.ehlichBound 3 := by
  have hDF : Finset.IsTwoBlockDifferenceFamily 3 1 0 0
      ({1} : Finset (ZMod 3)) (∅ : Finset (ZMod 3)) := by
    rw [Finset.isTwoBlockDifferenceFamily_iff, ZMod.card]
    decide
  have hopt := isDOptimalMatrix_twoBlockArray_of_df_zmod hDF (by decide) (by decide)
  exact ⟨hDF, hopt.2.2.2.1, hopt.2.2.2.2⟩

/-- Table 2 KKS containment (`main.tex:341-372`): `IsPrimePow x` holds for every
`x ∈ [2, 3, 4, 5, 7, 8, 9, 11, 13]` giving cyclic D-optimal difference families and matrices of
order `2 * (1 + x + x^2)`; at `x = 1`, `¬ IsPrimePow 1` while the planar conic-sum construction
still gives `(3; 1, 0; 0)` (`({1}, ∅)` in `ZMod 3`) and an order-`6` D-optimal matrix. -/
theorem table2_kks_coverage :
    (∀ x ∈ ([2, 3, 4, 5, 7, 8, 9, 11, 13] : List ℕ), IsPrimePow x ∧
      ∃ (X Y : Finset (ZMod (1 + x + x ^ 2))),
        Finset.IsTwoBlockDifferenceFamily (1 + x + x ^ 2)
          (x * (x + 1) / 2) (x * (x - 1) / 2) (x * (x - 1) / 2) X Y ∧
        (Matrix.twoBlockArray (Matrix.circulantPmOneMatrix X)
          (Matrix.circulantPmOneMatrix Y)).IsDOptimalMatrix ∧
        Matrix.maxPmOneDet (2 * (1 + x + x ^ 2)) = Matrix.ehlichBound (1 + x + x ^ 2)) ∧
      (¬ IsPrimePow 1 ∧
        (∃ X Y : Finset (ZMod (1 + 1 + 1 ^ 2)),
          Finset.IsTwoBlockDifferenceFamily (1 + 1 + 1 ^ 2)
            (1 * (1 + 1) / 2) (1 * (1 - 1) / 2) (1 * (1 - 1) / 2) X Y) ∧
        Finset.IsTwoBlockDifferenceFamily 3 1 0 0 ({1} : Finset (ZMod 3)) (∅ : Finset (ZMod 3)) ∧
        (Matrix.twoBlockArray (Matrix.circulantPmOneMatrix ({1} : Finset (ZMod 3)))
          (Matrix.circulantPmOneMatrix (∅ : Finset (ZMod 3)))).IsDOptimalMatrix ∧
        Matrix.maxPmOneDet 6 = Matrix.ehlichBound 3) := by
  refine ⟨fun x hx ↦ ?_, not_isPrimePow_one,
    Finset.exists_isTwoBlockDifferenceFamily_koukouvinos_of_or_le_one (q := 1) (Or.inr le_rfl),
    table2_x1_zmod3⟩
  have hpp : IsPrimePow x := by
    fin_cases hx
    · exact Nat.prime_two.isPrimePow
    · exact Nat.prime_three.isPrimePow
    · exact show IsPrimePow (2 ^ 2) from Nat.prime_two.isPrimePow.pow (by decide)
    · exact (by decide : Nat.Prime 5).isPrimePow
    · exact (by decide : Nat.Prime 7).isPrimePow
    · exact show IsPrimePow (2 ^ 3) from Nat.prime_two.isPrimePow.pow (by decide)
    · exact show IsPrimePow (3 ^ 2) from Nat.prime_three.isPrimePow.pow (by decide)
    · exact (by decide : Nat.Prime 11).isPrimePow
    · exact (by decide : Nat.Prime 13).isPrimePow
  exact ⟨hpp, exists_isDOptimalMatrix_kks_series hpp⟩

/-- Last entry of Table 2 (`x = 15`): normalized parameter set `(241; 120, 105; 105)`
corresponding to a D-optimal matrix of order `482` (`main.tex:370, 375-378`). -/
theorem table2_x15_order_482 :
    Finset.dOptimalParamOfPair 15 0 = (241, 120, 105, 105) ∧
      2 * (Finset.dOptimalParamOfPair 15 0).1 = 482 ∧
      Finset.IsNormalizedDOptimalDFParamSet 241 120 105 105 ∧
      ¬ IsPrimePow 15 := by
  have hdp : Finset.dOptimalParamOfPair 15 0 = (241, 120, 105, 105) := by
    rw [Finset.dOptimalParamOfPair_zero_right]
    decide
  have hnorm : Finset.IsNormalizedDOptimalDFParamSet 241 120 105 105 := by
    have h := Finset.isNormalizedDOptimalDFParamSet_dOptimalParamOfPair (x := 15) (y := 0)
      (by decide)
    rwa [hdp] at h
  have hnotpp : ¬ IsPrimePow 15 := by
    rw [isPrimePow_nat_iff]
    rintro ⟨p, k, hp, hk, hpk⟩
    have hp15 : p ∣ 3 * 5 := by
      rw [show 3 * 5 = 15 by rfl, ← hpk]
      exact dvd_pow_self p hk.ne'
    rcases hp.dvd_mul.mp hp15 with hp3 | hp5
    · have hp_eq : p = 3 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp hp3
      have h5 : 5 ∣ 3 ^ k := hp_eq ▸ hpk ▸ (by decide : 5 ∣ 15)
      exact absurd ((by decide : Nat.Prime 5).dvd_of_dvd_pow h5) (by decide)
    · have hp_eq : p = 5 := (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp hp5
      have h3 : 3 ∣ 5 ^ k := hp_eq ▸ hpk ▸ (by decide : 3 ∣ 15)
      exact absurd ((by decide : Nat.Prime 3).dvd_of_dvd_pow h3) (by decide)
  exact ⟨hdp, by rw [hdp]; rfl, hnorm, hnotpp⟩

end BorderlineLambdaEqS

section BorderlineREqS

/-- Borderline characterization `r = s ↔ x = y` for `Finset.dOptimalParamOfPair x y`
(`main.tex:146, 383`). -/
theorem borderline_diag_iff (x y : ℕ) :
    (Finset.dOptimalParamOfPair x y).2.1 = (Finset.dOptimalParamOfPair x y).2.2.1 ↔ x = y :=
  Finset.dOptimalParamOfPair_eq_borderline_diag_iff x y

/-- Normalized parameter-set variant of `borderline_diag_iff`. -/
theorem borderline_diag_iff_of_normalized {v r s l : ℕ}
    (h : Finset.IsNormalizedDOptimalDFParamSet v r s l) :
    (Finset.pairOfDOptimalParam r s l).1 = (Finset.pairOfDOptimalParam r s l).2 ↔ r = s := by
  have hdp := Finset.dOptimalParamOfPair_pairOfDOptimalParam h
  have hiff := borderline_diag_iff (Finset.pairOfDOptimalParam r s l).1
    (Finset.pairOfDOptimalParam r s l).2
  simp only [Finset.pairOfDOptimalParam_def] at hdp hiff ⊢
  rw [hdp] at hiff
  exact hiff.symm

/-- Closed-form parameters `(1 + 2x + 2x^2, x^2, x^2, x^2 - x)` when `x = y`
(`main.tex:384-386`, Eq. `(PS=)`). -/
theorem borderline_diag_formula (x : ℕ) :
    Finset.dOptimalParamOfPair x x = (1 + 2 * x + 2 * x ^ 2, x ^ 2, x ^ 2, x ^ 2 - x) :=
  Finset.dOptimalParamOfPair_self x

/-- The 15 normalized D-optimal parameter sets with `r = s` (`1 ≤ x ≤ 15`) listed in Table 3
(`main.tex:408-429`). -/
def table3Params : List (ℕ × ℕ × ℕ × ℕ) :=
  [ (5, 1, 1, 0), (13, 4, 4, 2), (25, 9, 9, 6), (41, 16, 16, 12), (61, 25, 25, 20),
    (85, 36, 36, 30), (113, 49, 49, 42), (145, 64, 64, 56), (181, 81, 81, 72),
    (221, 100, 100, 90), (265, 121, 121, 110), (313, 144, 144, 132),
    (365, 169, 169, 156), (421, 196, 196, 182), (481, 225, 225, 210) ]

/-- Definitional unfolding of `table3Params`. -/
private lemma table3Params_def : table3Params =
    [ (5, 1, 1, 0), (13, 4, 4, 2), (25, 9, 9, 6), (41, 16, 16, 12), (61, 25, 25, 20),
      (85, 36, 36, 30), (113, 49, 49, 42), (145, 64, 64, 56), (181, 81, 81, 72),
      (221, 100, 100, 90), (265, 121, 121, 110), (313, 144, 144, 132),
      (365, 169, 169, 156), (421, 196, 196, 182), (481, 225, 225, 210) ] := by
  rfl

/-- Every entry of `table3Params` matches `dOptimalParamOfPair x x` (`1 ≤ x ≤ 15`) and is a
normalized D-optimal parameter set (`main.tex:387, 408-429`). -/
theorem table3Params_valid :
    table3Params.length = 15 ∧ table3Params.Nodup ∧
      table3Params = ((List.range 15).map fun i ↦ Finset.dOptimalParamOfPair (i + 1) (i + 1)) ∧
      (∀ q ∈ table3Params, Finset.IsNormalizedDOptimalDFParamSet q.1 q.2.1 q.2.2.1 q.2.2.2) ∧
      (∀ x : ℕ, 1 ≤ x → x ≤ 15 → Finset.dOptimalParamOfPair x x ∈ table3Params) := by
  have hmap : table3Params =
      (List.range 15).map fun i ↦ Finset.dOptimalParamOfPair (i + 1) (i + 1) := by
    simp only [table3Params_def, Finset.dOptimalParamOfPair_self]
    decide
  refine ⟨by decide, by decide, hmap, ?_, ?_⟩
  · intro q hq
    rw [hmap, List.mem_map] at hq
    rcases hq with ⟨i, _, rfl⟩
    simpa only [Finset.dOptimalParamOfPair_self] using
      Finset.isNormalizedDOptimalDFParamSet_dOptimalParamOfPair (le_refl (i + 1))
  · intro x hx1 hx15
    rw [hmap, List.mem_map]
    exact ⟨x - 1, List.mem_range.mpr (by omega), by rw [Nat.sub_add_cancel hx1]⟩

/-- Coset invariance of two-block multipliers (`main.tex:390-391`): if `μ` is a multiplier of
`(X, Y)` and every `h ∈ H` is a unit fixing `X`, then every element of `μH` is a multiplier of
`(X, Y)`. -/
theorem isTwoBlockDFMultiplier_coset {v : ℕ} {μ : ZMod v} {H X Y : Finset (ZMod v)}
    (hμ : Finset.IsTwoBlockDFMultiplier μ X Y)
    (hH : ∀ h ∈ H, IsUnit h ∧ X.image (h * ·) = X) :
    ∀ m ∈ H.image (μ * ·), Finset.IsTwoBlockDFMultiplier m X Y := by
  intro m hm
  rcases Finset.mem_image.mp hm with ⟨h, hh, rfl⟩
  exact hμ.mul_right (hH h hh).1 (hH h hh).2

/-- Swap-inverse property of two-block multipliers (`main.tex:391-392`): if `u` is a unit
multiplier of `(X, Y)`, then `u⁻¹` is a multiplier of the swapped difference family `(Y, X)`. -/
theorem isTwoBlockDFMultiplier_swap_inv {v r s l : ℕ} [NeZero v] {u : (ZMod v)ˣ}
    {X Y : Finset (ZMod v)}
    (hDF : Finset.IsTwoBlockDifferenceFamily v r s l X Y)
    (hμ : Finset.IsTwoBlockDFMultiplier (u : ZMod v) X Y) :
    Finset.IsTwoBlockDifferenceFamily v s r l Y X ∧
      Finset.IsTwoBlockDFMultiplier ((u⁻¹ : (ZMod v)ˣ) : ZMod v) Y X :=
  ⟨hDF.swap, hμ.inv_units_swap u⟩

/-- Open question from `main.tex:398-400`: does there exist an abelian difference set with
parameters `(1 + 2x + 2x^2, x^2, x(x - 1)/2)` for some `x > 2`? -/
def BorderlineEqualBlockDSQuestion : Prop :=
  Finset.BorderlineEqualBlockDifferenceSetQuestion

/-- Definitional unfolding of `BorderlineEqualBlockDSQuestion`. -/
private lemma borderlineEqualBlockDSQuestion_def :
    BorderlineEqualBlockDSQuestion = Finset.BorderlineEqualBlockDifferenceSetQuestion := by
  rfl

/-- Characterization of `BorderlineEqualBlockDSQuestion`. -/
@[simp] private lemma borderlineEqualBlockDSQuestion_iff :
    BorderlineEqualBlockDSQuestion ↔ Finset.BorderlineEqualBlockDifferenceSetQuestion := by
  rfl

/-- KSWX multiplier conjecture (`main.tex:433-435`): for every prime power `x`, does there exist
a cyclic `(1 + 2x + 2x^2; x^2, x^2; x^2 - x)` difference family with multiplier `2x + 1`? -/
def KswxConjecture : Prop :=
  Finset.KswxMultiplierConjecture

/-- Definitional unfolding of `KswxConjecture`. -/
private lemma kswxConjecture_def : KswxConjecture = Finset.KswxMultiplierConjecture := by rfl

/-- Characterization of `KswxConjecture`. -/
@[simp] private lemma kswxConjecture_iff :
    KswxConjecture ↔ Finset.KswxMultiplierConjecture := by rfl

/-- Explicit Whiteman `{±1}` matrix `S₅ = 2•1 - J` at `x = 1` (`v = 5`, order `10` D-optimal
matrix, Table 3 `W` entry, `main.tex:413`), proved under standard Lean axioms. -/
theorem table3_whiteman_one :
    let S : Matrix (Fin 5) (Fin 5) ℤ := 2 • (1 : Matrix (Fin 5) (Fin 5) ℤ) -
      Matrix.allOnesSquare (Fin 5) ℤ
    S.IsPmOneMatrix ∧
      S * Sᵀ = ((5 : ℤ) - 1) • 1 + Matrix.allOnesSquare (Fin 5) ℤ ∧
      (Matrix.whitemanArray S).IsDOptimalMatrix ∧
      Matrix.maxPmOneDet 10 = Matrix.ehlichBound 5 := by
  intro S
  have hS_pm : S.IsPmOneMatrix := Matrix.isPmOneMatrix_iff.mpr fun i j ↦ by
    dsimp only [S]
    rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.allOnesSquare_apply]
    by_cases hij : i = j <;> simp [hij]
  have hST : Sᵀ = S := by
    simp [S, Matrix.transpose_sub, Matrix.allOnesSquare_transpose]
  have hgram : S * Sᵀ = ((5 : ℤ) - 1) • 1 + Matrix.allOnesSquare (Fin 5) ℤ := by
    rw [hST]
    have hJJ := Matrix.allOnesSquare_mul_allOnesSquare (Fin 5) ℤ
    rw [Fintype.card_fin] at hJJ
    calc
      (2 • (1 : Matrix (Fin 5) (Fin 5) ℤ) - Matrix.allOnesSquare (Fin 5) ℤ) *
          (2 • (1 : Matrix (Fin 5) (Fin 5) ℤ) - Matrix.allOnesSquare (Fin 5) ℤ)
          = (2 : ℤ) • (2 : ℤ) • 1 - (2 : ℤ) • Matrix.allOnesSquare (Fin 5) ℤ -
              (2 : ℤ) • Matrix.allOnesSquare (Fin 5) ℤ +
              Matrix.allOnesSquare (Fin 5) ℤ * Matrix.allOnesSquare (Fin 5) ℤ := by
            simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
            module
      _ = ((5 : ℤ) - 1) • 1 + Matrix.allOnesSquare (Fin 5) ℤ := by
            rw [hJJ]
            ext i j
            simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
              Matrix.allOnesSquare_apply]
            by_cases hij : i = j <;> simp [hij]
  exact ⟨hS_pm, hgram,
    Matrix.isDOptimalMatrix_whitemanArray (by decide) (Fintype.card_fin 5) hS_pm hgram,
    Matrix.maxPmOneDet_two_mul_eq_ehlichBound_of_whitemanArray (by decide)
      (Fintype.card_fin 5) hS_pm hgram⟩

/-- Whiteman `{±1}` matrix at `x = 2` (`v = 13`, order `26` D-optimal matrix, Table 3 `W` entry,
`main.tex:414`) from Brouwer's `(13, 4, 1)` design, proved under standard Lean axioms. -/
theorem table3_whiteman_two :
    ∃ S : Matrix (Fin 13) (Fin 13) ℤ,
      S.IsPmOneMatrix ∧
      S * Sᵀ = ((13 : ℤ) - 1) • 1 + Matrix.allOnesSquare (Fin 13) ℤ ∧
      (Matrix.whitemanArray S).IsDOptimalMatrix ∧
      Matrix.maxPmOneDet 26 = Matrix.ehlichBound 13 := by
  obtain ⟨B, hB⟩ := Finset.exists_isSymmetricBIBD_brouwer_two_two
  have hB' : B.IsSymmetricBIBD (1 + 2 * 2 + 2 * 2 ^ 2) (2 ^ 2) (2 * (2 - 1) / 2) := by
    simpa only [Finset.brouwerNumPoints_two, Finset.brouwerLambda_two] using hB
  obtain ⟨S, hS_pm, hS_gram⟩ := hB'.exists_whiteman_gram_matrix (by decide : 2 ≤ 2)
  let S' : Matrix (Fin 13) (Fin 13) ℤ := S
  have hS_pm' : S'.IsPmOneMatrix := Matrix.isPmOneMatrix_iff.mpr hS_pm
  have hS_gram' : S' * S'ᵀ = ((13 : ℤ) - 1) • 1 + Matrix.allOnesSquare (Fin 13) ℤ := by
    have hS0 : S * Sᵀ = ((1 + 2 * ((2 : ℕ) : ℤ) + 2 * ((2 : ℕ) : ℤ) ^ 2) - 1) •
        (1 : Matrix (Fin (1 + 2 * 2 + 2 * 2 ^ 2)) (Fin (1 + 2 * 2 + 2 * 2 ^ 2)) ℤ) +
        Matrix.allOnesSquare (Fin (1 + 2 * 2 + 2 * 2 ^ 2)) ℤ := by
      simpa only [← Matrix.allOnesSquare_def] using hS_gram
    change S' * S'ᵀ = ((1 + 2 * ((2 : ℕ) : ℤ) + 2 * ((2 : ℕ) : ℤ) ^ 2) - 1) •
        (1 : Matrix (Fin 13) (Fin 13) ℤ) + Matrix.allOnesSquare (Fin 13) ℤ at hS0
    rwa [show (1 + 2 * ((2 : ℕ) : ℤ) + 2 * ((2 : ℕ) : ℤ) ^ 2) - 1 = (13 : ℤ) - 1 by
      norm_num] at hS0
  exact ⟨S', hS_pm', hS_gram',
    Matrix.isDOptimalMatrix_whitemanArray (by decide) (Fintype.card_fin 13) hS_pm' hS_gram',
    Matrix.maxPmOneDet_two_mul_eq_ehlichBound_of_whitemanArray (by decide)
      (Fintype.card_fin 13) hS_pm' hS_gram'⟩

/-- Table 3 Whiteman (`W`) coverage for odd prime powers `x ∈ [3, 5, 7, 9, 11, 13]`
(`main.tex:402-403, 415-425`) via `exists_isDOptimalMatrix_whiteman_series`. -/
theorem table3_whiteman_coverage :
    ∀ x ∈ ([3, 5, 7, 9, 11, 13] : List ℕ), IsPrimePow x ∧ Odd x ∧
      ∃ S : Matrix (Fin (1 + 2 * x + 2 * x ^ 2)) (Fin (1 + 2 * x + 2 * x ^ 2)) ℤ,
        S.IsPmOneMatrix ∧
        S * Sᵀ = ((1 + 2 * (x : ℤ) + 2 * (x : ℤ) ^ 2) - 1) • 1 +
          Matrix.allOnesSquare (Fin (1 + 2 * x + 2 * x ^ 2)) ℤ ∧
        (Matrix.whitemanArray S).IsDOptimalMatrix ∧
        Matrix.maxPmOneDet (2 * (1 + 2 * x + 2 * x ^ 2)) =
          Matrix.ehlichBound (1 + 2 * x + 2 * x ^ 2) := by
  intro x hx
  have hpp_odd : IsPrimePow x ∧ Odd x := by
    fin_cases hx
    · exact ⟨Nat.prime_three.isPrimePow, by decide⟩
    · exact ⟨(by decide : Nat.Prime 5).isPrimePow, by decide⟩
    · exact ⟨(by decide : Nat.Prime 7).isPrimePow, by decide⟩
    · exact ⟨show IsPrimePow (3 ^ 2) from Nat.prime_three.isPrimePow.pow (by decide), by decide⟩
    · exact ⟨(by decide : Nat.Prime 11).isPrimePow, by decide⟩
    · exact ⟨(by decide : Nat.Prime 13).isPrimePow, by decide⟩
  exact ⟨hpp_odd.1, hpp_odd.2, exists_isDOptimalMatrix_whiteman_series hpp_odd.1 hpp_odd.2⟩

end BorderlineREqS

section SmallDiagonalCases

/-- Table 3 `x = 1` (`v = 5`, order `10`): `({1}, {3})` is a `(5; 1, 1; 0)` difference family in
`ZMod 5` with multiplier `3`, giving a D-optimal matrix of order `10` (`main.tex:413`), proved
under standard Lean axioms. -/
theorem table3_x1_df_order_10 :
    Finset.IsTwoBlockDifferenceFamily 5 1 1 0
        ({1} : Finset (ZMod 5)) ({3} : Finset (ZMod 5)) ∧
      Finset.IsTwoBlockDFMultiplier (3 : ZMod 5)
        ({1} : Finset (ZMod 5)) ({3} : Finset (ZMod 5)) ∧
      (Matrix.twoBlockArray (Matrix.circulantPmOneMatrix ({1} : Finset (ZMod 5)))
        (Matrix.circulantPmOneMatrix ({3} : Finset (ZMod 5)))).IsDOptimalMatrix ∧
      Matrix.maxPmOneDet 10 = Matrix.ehlichBound 5 := by
  have hw := Finset.isTwoBlockDifferenceFamily_zmod_five_witness
  have hopt := isDOptimalMatrix_twoBlockArray_of_df_zmod hw.1 (by decide) (by decide)
  exact ⟨hw.1, hw.2, hopt.2.2.2.1, hopt.2.2.2.2⟩

/-- Table 3 `x = 2` (`v = 13`), `μ = 5` solution (`main.tex:395-396, 414`):
`({0, 1, 3, 9}, {0, 2, 5, 6})` is a `(13; 4, 4; 2)` difference family in `ZMod 13` with
multiplier `5`, proved under standard Lean axioms. -/
theorem table3_x2_df_mu5 :
    Finset.IsTwoBlockDifferenceFamily 13 4 4 2
        ({0, 1, 3, 9} : Finset (ZMod 13)) ({0, 2, 5, 6} : Finset (ZMod 13)) ∧
      Finset.IsTwoBlockDFMultiplier (5 : ZMod 13)
        ({0, 1, 3, 9} : Finset (ZMod 13)) ({0, 2, 5, 6} : Finset (ZMod 13)) := by
  refine ⟨?_, Finset.isTwoBlockDFMultiplier_iff.mpr
    ⟨isUnit_of_mul_eq_one (5 : ZMod 13) 8 (by decide), by decide⟩⟩
  rw [Finset.isTwoBlockDifferenceFamily_iff, ZMod.card]
  decide

/-- Table 3 `x = 2` (`v = 13`), `μ = 1` solution (`main.tex:396-398, 414`):
`D = {0, 1, 4, 6}` is a `(13, 4, 1)`-difference set in `ZMod 13`, so `(D, D)` is a `(13; 4, 4; 2)`
difference family with multiplier `1`, proved under standard Lean axioms. -/
theorem table3_x2_df_mu1_diffset :
    ({0, 1, 4, 6} : Finset (ZMod 13)).IsDifferenceSet 13 4 1 ∧
      Finset.IsTwoBlockDifferenceFamily 13 4 4 2
        ({0, 1, 4, 6} : Finset (ZMod 13)) ({0, 1, 4, 6} : Finset (ZMod 13)) ∧
      Finset.IsTwoBlockDFMultiplier (1 : ZMod 13)
        ({0, 1, 4, 6} : Finset (ZMod 13)) ({0, 1, 4, 6} : Finset (ZMod 13)) := by
  have hD : ({0, 1, 4, 6} : Finset (ZMod 13)).IsDifferenceSet 13 4 1 := by
    rw [Finset.isDifferenceSet_iff, ZMod.card]
    decide
  have hDF : Finset.IsTwoBlockDifferenceFamily 13 4 4 2
      ({0, 1, 4, 6} : Finset (ZMod 13)) ({0, 1, 4, 6} : Finset (ZMod 13)) := by
    simpa only [mul_one] using hD.isTwoBlockDifferenceFamily_self
  exact ⟨hD, hDF, Finset.isTwoBlockDFMultiplier_iff.mpr ⟨isUnit_one, by ext x; simp⟩⟩

/-- The two `v = 13` families `({0, 1, 3, 9}, {0, 2, 5, 6})` and `({0, 1, 4, 6}, {0, 1, 4, 6})` are
inequivalent (`main.tex:393-398`), certified by distinct `crossDiffCubeSum` values (`52 ≠ 76`). -/
theorem table3_x2_inequiv :
    ¬ Finset.AreEquivalentTwoBlockDF
      ({0, 1, 3, 9} : Finset (ZMod 13)) ({0, 2, 5, 6} : Finset (ZMod 13))
      ({0, 1, 4, 6} : Finset (ZMod 13)) ({0, 1, 4, 6} : Finset (ZMod 13)) := by
  refine Finset.not_areEquivalentTwoBlockDF_of_crossDiffCubeSum_ne ?_
  have hc1 : Finset.crossDiffCubeSum
      ({0, 1, 3, 9} : Finset (ZMod 13)) ({0, 2, 5, 6} : Finset (ZMod 13)) = 52 := by
    rw [Finset.crossDiffCubeSum_eq_sum_filter]
    decide
  have hc2 : Finset.crossDiffCubeSum
      ({0, 1, 4, 6} : Finset (ZMod 13)) ({0, 1, 4, 6} : Finset (ZMod 13)) = 76 := by
    rw [Finset.crossDiffCubeSum_eq_sum_filter]
    decide
  omega

/-- D-optimal matrices of order `26` from both `v = 13` cyclic difference families (`main.tex:414`),
proved under standard Lean axioms. -/
theorem table3_x2_order_26 :
    (Matrix.twoBlockArray
      (Matrix.circulantPmOneMatrix ({0, 1, 3, 9} : Finset (ZMod 13)))
      (Matrix.circulantPmOneMatrix ({0, 2, 5, 6} : Finset (ZMod 13)))).IsDOptimalMatrix ∧
      (Matrix.twoBlockArray
        (Matrix.circulantPmOneMatrix ({0, 1, 4, 6} : Finset (ZMod 13)))
        (Matrix.circulantPmOneMatrix ({0, 1, 4, 6} : Finset (ZMod 13)))).IsDOptimalMatrix ∧
      Matrix.maxPmOneDet 26 = Matrix.ehlichBound 13 := by
  have h1 := isDOptimalMatrix_twoBlockArray_of_df_zmod table3_x2_df_mu5.1 (by decide) (by decide)
  have h2 := isDOptimalMatrix_twoBlockArray_of_df_zmod table3_x2_df_mu1_diffset.2.1
    (by decide) (by decide)
  exact ⟨h1.2.2.2.1, h2.2.2.2.1, h1.2.2.2.2⟩

end SmallDiagonalCases

section Order85

/-- Cyclic subgroup `H` of order `8` in `(ZMod 85)ˣ` (`main.tex:440-441`). -/
def H₈₅ : Finset (ZMod 85) := {1, 9, 16, 19, 21, 49, 59, 81}

/-- Orbit representatives `R₈₅` for `x = 6`, `v = 85` (`main.tex:442-443`). -/
def R₈₅ : Finset (ZMod 85) := {3, 12, 15, 17, 24, 34}

/-- First block `X₈₅ = H₈₅ · R₈₅` for `x = 6`, `v = 85` (`main.tex:442-443`). -/
def X₈₅ : Finset (ZMod 85) := Finset.zmodOrbitUnion H₈₅ R₈₅

/-- Definitional unfolding of `X₈₅`. -/
private lemma X₈₅_def : X₈₅ = Finset.zmodOrbitUnion H₈₅ R₈₅ := by rfl

private def LH₈₅ : List ℕ := [1, 9, 16, 19, 21, 49, 59, 81]
private def LR₈₅ : List ℕ := [3, 12, 15, 17, 24, 34]
private def LT₈₅ : List ℕ := [1, 2, 3, 5, 6, 15, 17, 34]
private def T₈₅ : Finset (ZMod 85) := {1, 2, 3, 5, 6, 15, 17, 34}
private def Lx₈₅ : List ℕ :=
  [3, 7, 12, 15, 17, 22, 23, 24, 25, 27, 28, 30, 31, 34, 35, 37, 44, 46,
   48, 50, 51, 55, 56, 57, 58, 60, 62, 63, 68, 70, 71, 73, 74, 78, 79, 82]
private def Ly₈₅ : List ℕ :=
  [1, 4, 5, 8, 9, 10, 16, 17, 19, 20, 21, 26, 34, 36, 40, 43, 45, 47,
   49, 51, 52, 53, 59, 64, 65, 66, 67, 68, 69, 72, 75, 76, 80, 81, 83, 84]
private def maskX₈₅ : ℕ := 5774584296992881504325768
private def maskY₈₅ : ℕ := 32760219029515576937219890

private lemma mem_H₈₅_iff : ∀ x : ZMod 85, x ∈ H₈₅ ↔ x.val ∈ LH₈₅ :=
  zmod_mem_iff_list (by decide) (by decide)

private lemma mem_R₈₅_iff : ∀ x : ZMod 85, x ∈ R₈₅ ↔ x.val ∈ LR₈₅ :=
  zmod_mem_iff_list (by decide) (by decide)

private lemma mem_T₈₅_iff : ∀ x : ZMod 85, x ∈ T₈₅ ↔ x.val ∈ LT₈₅ :=
  zmod_mem_iff_list (by decide) (by decide)

private lemma mem_X₈₅_iff (x : ZMod 85) : x ∈ X₈₅ ↔ x.val ∈ Lx₈₅ := by
  rw [X₈₅_def]
  exact zmodOrbitUnion_mem_iff_list H₈₅ R₈₅ LH₈₅ LR₈₅ Lx₈₅
    mem_H₈₅_iff mem_R₈₅_iff (by decide) (by decide) (by decide) (by decide) x

private lemma mem_Y₈₅_iff (x : ZMod 85) : x ∈ X₈₅.image ((3 : ZMod 85) * ·) ↔ x.val ∈ Ly₈₅ :=
  image_mul_mem_iff_list X₈₅ 3 Lx₈₅ Ly₈₅ mem_X₈₅_iff (by decide) (by decide) (by decide) x

/-- Cardinalities `#X₈₅ = 36` and `#(X₈₅ ∩ 3 * X₈₅) = 4` (`main.tex:443-444`), proved under
standard Lean axioms. -/
theorem x85_card_and_inter :
    X₈₅.card = 36 ∧ (X₈₅ ∩ X₈₅.image ((3 : ZMod 85) * ·)).card = 4 :=
  ⟨(card_eq_length_of_mem_iff X₈₅ Lx₈₅ mem_X₈₅_iff (by decide) (by decide)).trans (by decide),
   (card_inter_of_mem_iff X₈₅ (X₈₅.image ((3 : ZMod 85) * ·)) Lx₈₅ Ly₈₅
     mem_X₈₅_iff mem_Y₈₅_iff (by decide) (by decide)).trans (by decide)⟩

/-- `(X₈₅, 3 * X₈₅)` is a `(85; 36, 36; 30)` two-block difference family in `ZMod 85` with
multiplier `μ = 3` (`main.tex:418, 440-444`), proved under standard Lean axioms. -/
theorem x85_isTwoBlockDF :
    Finset.IsTwoBlockDifferenceFamily 85 36 36 30 X₈₅ (X₈₅.image ((3 : ZMod 85) * ·)) ∧
      Finset.IsTwoBlockDFMultiplier (3 : ZMod 85) X₈₅ (X₈₅.image ((3 : ZMod 85) * ·)) :=
  ⟨verify_orbit_df H₈₅ R₈₅ T₈₅ X₈₅ (X₈₅.image ((3 : ZMod 85) * ·)) 3
      LH₈₅ LR₈₅ LT₈₅ Lx₈₅ Ly₈₅ maskX₈₅ maskY₈₅
      mem_H₈₅_iff mem_R₈₅_iff mem_T₈₅_iff X₈₅_def rfl
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide),
   Finset.isTwoBlockDFMultiplier_iff.mpr ⟨isUnit_of_mul_eq_one (3 : ZMod 85) 57 (by decide), rfl⟩⟩

/-- Order-`170` D-optimal matrix from `(X₈₅, 3 * X₈₅)` (`main.tex:418, 440-444`), proved under
standard Lean axioms. -/
theorem x85_dOptimal_order_170 :
    (Matrix.twoBlockArray (Matrix.circulantPmOneMatrix X₈₅)
      (Matrix.circulantPmOneMatrix (X₈₅.image ((3 : ZMod 85) * ·)))).IsDOptimalMatrix ∧
      Matrix.maxPmOneDet 170 = Matrix.ehlichBound 85 := by
  have hopt := isDOptimalMatrix_twoBlockArray_of_df_zmod x85_isTwoBlockDF.1 (by decide) (by decide)
  exact ⟨hopt.2.2.2.1, hopt.2.2.2.2⟩

end Order85

section Order113

/-- Subgroup `H₁₁₃` of order `7` in `(ZMod 113)ˣ` (`main.tex:446`). -/
def H₁₁₃ : Finset (ZMod 113) := {1, 16, 28, 30, 49, 106, 109}

/-- First orbit-representative set `R₁₁₃_₁` for `x = 7`, `v = 113` (`main.tex:447`). -/
def R₁₁₃_₁ : Finset (ZMod 113) := {1, 2, 3, 7, 17, 27, 40}

private lemma R₁₁₃_₁_def : R₁₁₃_₁ = {1, 2, 3, 7, 17, 27, 40} := by rfl

/-- Second orbit-representative set `R₁₁₃_₂` for `x = 7`, `v = 113` (multiplier `15`). -/
def R₁₁₃_₂ : Finset (ZMod 113) := {1, 3, 7, 17, 18, 21, 81}

/-- First block `X₁₁₃_₁ = H₁₁₃ · R₁₁₃_₁` (`main.tex:447`). -/
def X₁₁₃_₁ : Finset (ZMod 113) := Finset.zmodOrbitUnion H₁₁₃ R₁₁₃_₁

/-- Definitional unfolding of `X₁₁₃_₁`. -/
private lemma X₁₁₃_₁_def : X₁₁₃_₁ = Finset.zmodOrbitUnion H₁₁₃ R₁₁₃_₁ := by rfl

/-- First block `X₁₁₃_₂ = H₁₁₃ · R₁₁₃_₂` for the `μ = 15` solution (`main.tex:419, 448-449`). -/
def X₁₁₃_₂ : Finset (ZMod 113) := Finset.zmodOrbitUnion H₁₁₃ R₁₁₃_₂

/-- Definitional unfolding of `X₁₁₃_₂`. -/
private lemma X₁₁₃_₂_def : X₁₁₃_₂ = Finset.zmodOrbitUnion H₁₁₃ R₁₁₃_₂ := by rfl

private def LH₁₁₃ : List ℕ := [1, 16, 28, 30, 49, 106, 109]
private def LR₁₁₃_₁ : List ℕ := [1, 2, 3, 7, 17, 27, 40]
private def LR₁₁₃_₂ : List ℕ := [1, 3, 7, 17, 18, 21, 81]
private def LT₁₁₃ : List ℕ := [1, 2, 3, 5, 6, 9, 10, 13]
private def T₁₁₃ : Finset (ZMod 113) := {1, 2, 3, 5, 6, 9, 10, 13}
private def Lx₁₁₃_₁ : List ℕ :=
  [1, 2, 3, 4, 5, 7, 16, 17, 19, 24, 27, 28, 30, 32, 34, 37, 39, 40, 42, 45, 46, 48, 49, 56, 58,
   59, 60, 64, 66, 70, 75, 78, 80, 83, 84, 85, 90, 92, 93, 97, 98, 99, 101, 103, 105, 106, 107,
   109, 112]
private def Ly₁₁₃_₁ : List ℕ :=
  [2, 3, 4, 5, 6, 7, 8, 10, 14, 15, 19, 27, 32, 34, 37, 38, 43, 47, 48, 53, 54, 55, 56, 57, 60,
   64, 67, 68, 71, 73, 74, 78, 80, 81, 83, 84, 85, 89, 90, 92, 93, 96, 97, 98, 99, 101, 105,
   111, 112]
private def maskX₁₁₃_₁ : ℕ := 6139089563050854193484896464994494
private def maskY₁₁₃_₁ : ℕ := 7832750614498258355627644722660860
private def Lx₁₁₃_₂ : List ℕ :=
  [1, 3, 4, 7, 8, 12, 14, 15, 16, 17, 18, 21, 23, 24, 28, 29, 30, 34, 41, 42, 45, 46, 48, 49, 52,
   53, 57, 58, 62, 64, 65, 79, 81, 83, 84, 85, 88, 90, 91, 92, 97, 100, 101, 106, 107, 109, 110,
   111, 112]
private def Ly₁₁₃_₂ : List ℕ :=
  [2, 4, 6, 7, 8, 9, 12, 14, 15, 17, 21, 23, 24, 26, 29, 31, 32, 42, 44, 45, 46, 50, 53, 55, 56,
   57, 58, 60, 64, 65, 67, 68, 71, 77, 79, 81, 83, 85, 89, 96, 97, 98, 99, 102, 105, 107, 110,
   111, 112]
private def maskX₁₁₃_₂ : ℕ := 9982915978909840730655721437778330
private def maskY₁₁₃_₂ : ℕ := 9295603293814435589546971538576340

private lemma mem_H₁₁₃_iff : ∀ x : ZMod 113, x ∈ H₁₁₃ ↔ x.val ∈ LH₁₁₃ :=
  zmod_mem_iff_list (by decide) (by decide)

private lemma mem_R₁₁₃_₁_iff : ∀ x : ZMod 113, x ∈ R₁₁₃_₁ ↔ x.val ∈ LR₁₁₃_₁ :=
  zmod_mem_iff_list (by decide) (by decide)

private lemma mem_R₁₁₃_₂_iff : ∀ x : ZMod 113, x ∈ R₁₁₃_₂ ↔ x.val ∈ LR₁₁₃_₂ :=
  zmod_mem_iff_list (by decide) (by decide)

private lemma mem_T₁₁₃_iff : ∀ x : ZMod 113, x ∈ T₁₁₃ ↔ x.val ∈ LT₁₁₃ :=
  zmod_mem_iff_list (by decide) (by decide)

private lemma mem_X₁₁₃_₁_iff (x : ZMod 113) : x ∈ X₁₁₃_₁ ↔ x.val ∈ Lx₁₁₃_₁ := by
  rw [X₁₁₃_₁_def]
  exact zmodOrbitUnion_mem_iff_list H₁₁₃ R₁₁₃_₁ LH₁₁₃ LR₁₁₃_₁ Lx₁₁₃_₁
    mem_H₁₁₃_iff mem_R₁₁₃_₁_iff (by decide) (by decide) (by decide) (by decide) x

private lemma mem_Y₁₁₃_₁_iff (x : ZMod 113) :
    x ∈ X₁₁₃_₁.image ((2 : ZMod 113) * ·) ↔ x.val ∈ Ly₁₁₃_₁ :=
  image_mul_mem_iff_list X₁₁₃_₁ 2 Lx₁₁₃_₁ Ly₁₁₃_₁ mem_X₁₁₃_₁_iff (by decide)
    (by decide) (by decide) x

private lemma mem_X₁₁₃_₂_iff (x : ZMod 113) : x ∈ X₁₁₃_₂ ↔ x.val ∈ Lx₁₁₃_₂ := by
  rw [X₁₁₃_₂_def]
  exact zmodOrbitUnion_mem_iff_list H₁₁₃ R₁₁₃_₂ LH₁₁₃ LR₁₁₃_₂ Lx₁₁₃_₂
    mem_H₁₁₃_iff mem_R₁₁₃_₂_iff (by decide) (by decide) (by decide) (by decide) x

private lemma mem_Y₁₁₃_₂_iff (x : ZMod 113) :
    x ∈ X₁₁₃_₂.image ((15 : ZMod 113) * ·) ↔ x.val ∈ Ly₁₁₃_₂ :=
  image_mul_mem_iff_list X₁₁₃_₂ 15 Lx₁₁₃_₂ Ly₁₁₃_₂ mem_X₁₁₃_₂_iff (by decide)
    (by decide) (by decide) x

/-- All elements of `R₁₁₃_₁` are units in `ZMod 113` (`main.tex:447`). -/
theorem R₁₁₃_₁_subset_units : ∀ r ∈ R₁₁₃_₁, IsUnit r := by
  intro r hr
  rw [R₁₁₃_₁_def] at hr
  simp only [Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact isUnit_of_mul_eq_one 1 1 (by decide)
  · exact isUnit_of_mul_eq_one 2 57 (by decide)
  · exact isUnit_of_mul_eq_one 3 38 (by decide)
  · exact isUnit_of_mul_eq_one 7 97 (by decide)
  · exact isUnit_of_mul_eq_one 17 20 (by decide)
  · exact isUnit_of_mul_eq_one 27 67 (by decide)
  · exact isUnit_of_mul_eq_one 40 65 (by decide)

/-- First `v = 113` solution (`main.tex:446-448`): `#X₁₁₃_₁ = 49` and `(X₁₁₃_₁, 2 * X₁₁₃_₁)` is a
`(113; 49, 49; 42)` difference family with multiplier `2`, proved under standard Lean axioms. -/
theorem x113_1_isTwoBlockDF :
    X₁₁₃_₁.card = 49 ∧
      Finset.IsTwoBlockDifferenceFamily 113 49 49 42
        X₁₁₃_₁ (X₁₁₃_₁.image ((2 : ZMod 113) * ·)) ∧
      Finset.IsTwoBlockDFMultiplier (2 : ZMod 113)
        X₁₁₃_₁ (X₁₁₃_₁.image ((2 : ZMod 113) * ·)) :=
  ⟨(card_eq_length_of_mem_iff X₁₁₃_₁ Lx₁₁₃_₁ mem_X₁₁₃_₁_iff (by decide)
      (by decide)).trans (by decide),
   verify_orbit_df H₁₁₃ R₁₁₃_₁ T₁₁₃ X₁₁₃_₁ (X₁₁₃_₁.image ((2 : ZMod 113) * ·)) 2
      LH₁₁₃ LR₁₁₃_₁ LT₁₁₃ Lx₁₁₃_₁ Ly₁₁₃_₁ maskX₁₁₃_₁ maskY₁₁₃_₁
      mem_H₁₁₃_iff mem_R₁₁₃_₁_iff mem_T₁₁₃_iff X₁₁₃_₁_def rfl
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide),
   Finset.isTwoBlockDFMultiplier_iff.mpr ⟨isUnit_of_mul_eq_one (2 : ZMod 113) 57 (by decide), rfl⟩⟩

/-- Second `v = 113` solution (`main.tex:419, 448-449`): `#X₁₁₃_₂ = 49` and
`(X₁₁₃_₂, 15 * X₁₁₃_₂)` is a `(113; 49, 49; 42)` difference family with multiplier `15`, proved
under standard Lean axioms. -/
theorem x113_2_isTwoBlockDF :
    X₁₁₃_₂.card = 49 ∧
      Finset.IsTwoBlockDifferenceFamily 113 49 49 42
        X₁₁₃_₂ (X₁₁₃_₂.image ((15 : ZMod 113) * ·)) ∧
      Finset.IsTwoBlockDFMultiplier (15 : ZMod 113)
        X₁₁₃_₂ (X₁₁₃_₂.image ((15 : ZMod 113) * ·)) :=
  ⟨(card_eq_length_of_mem_iff X₁₁₃_₂ Lx₁₁₃_₂ mem_X₁₁₃_₂_iff (by decide)
      (by decide)).trans (by decide),
   verify_orbit_df H₁₁₃ R₁₁₃_₂ T₁₁₃ X₁₁₃_₂ (X₁₁₃_₂.image ((15 : ZMod 113) * ·)) 15
      LH₁₁₃ LR₁₁₃_₂ LT₁₁₃ Lx₁₁₃_₂ Ly₁₁₃_₂ maskX₁₁₃_₂ maskY₁₁₃_₂
      mem_H₁₁₃_iff mem_R₁₁₃_₂_iff mem_T₁₁₃_iff X₁₁₃_₂_def rfl
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide),
   Finset.isTwoBlockDFMultiplier_iff.mpr
     ⟨isUnit_of_mul_eq_one (15 : ZMod 113) 98 (by decide), rfl⟩⟩

/-- Non-equivalence of `(X₁₁₃_₁, 2 * X₁₁₃_₁)` and `(X₁₁₃_₂, 15 * X₁₁₃_₂)` (`main.tex:448-449`),
certified by `crossDiffCubeSum` (`1116157 ≠ 1107463`). -/
theorem x113_inequiv :
    ¬ Finset.AreEquivalentTwoBlockDF
      X₁₁₃_₁ (X₁₁₃_₁.image ((2 : ZMod 113) * ·))
      X₁₁₃_₂ (X₁₁₃_₂.image ((15 : ZMod 113) * ·)) := by
  refine Finset.not_areEquivalentTwoBlockDF_of_crossDiffCubeSum_ne ?_
  have hc1 : Finset.crossDiffCubeSum X₁₁₃_₁ (X₁₁₃_₁.image ((2 : ZMod 113) * ·)) = 1116157 := by
    have hbal := balSumAux_eq
      (fun d ↦ (Lx₁₁₃_₁.countP fun a ↦ maskY₁₁₃_₁.testBit ((a + (113 - d)) % 113)) ^ 3)
      7 0 113 (by decide)
    simp only [Nat.zero_add] at hbal
    rw [crossDiffCubeSum_eq_fastZMod X₁₁₃_₁ (X₁₁₃_₁.image ((2 : ZMod 113) * ·))
      Lx₁₁₃_₁ maskY₁₁₃_₁ (by decide) (by decide)
      (fun i ↦ by rw [mem_X₁₁₃_₁_iff, ZMod.val_natCast_of_lt i.isLt])
      (mask_iff_of_mem_iff _ Ly₁₁₃_₁ maskY₁₁₃_₁ mem_Y₁₁₃_₁_iff (by decide)),
      fastZModCrossDiffCubeSum_def, foldl_add_eq_sum_map', zero_add, ← hbal]
    decide
  have hc2 : Finset.crossDiffCubeSum X₁₁₃_₂ (X₁₁₃_₂.image ((15 : ZMod 113) * ·)) = 1107463 := by
    have hbal := balSumAux_eq
      (fun d ↦ (Lx₁₁₃_₂.countP fun a ↦ maskY₁₁₃_₂.testBit ((a + (113 - d)) % 113)) ^ 3)
      7 0 113 (by decide)
    simp only [Nat.zero_add] at hbal
    rw [crossDiffCubeSum_eq_fastZMod X₁₁₃_₂ (X₁₁₃_₂.image ((15 : ZMod 113) * ·))
      Lx₁₁₃_₂ maskY₁₁₃_₂ (by decide) (by decide)
      (fun i ↦ by rw [mem_X₁₁₃_₂_iff, ZMod.val_natCast_of_lt i.isLt])
      (mask_iff_of_mem_iff _ Ly₁₁₃_₂ maskY₁₁₃_₂ mem_Y₁₁₃_₂_iff (by decide)),
      fastZModCrossDiffCubeSum_def, foldl_add_eq_sum_map', zero_add, ← hbal]
    decide
  omega

/-- Because `2 * 15 = 30 ∈ H₁₁₃`, multiplying `(X₁₁₃_₁, 2 * X₁₁₃_₁)` by `15` and swapping blocks
produces `(X₁₁₃_₁, 15 * X₁₁₃_₁)`, so `(X₁₁₃_₁, 2 * X₁₁₃_₁)` is equivalent (with swap) to
`(X₁₁₃_₁, 15 * X₁₁₃_₁)` (`main.tex:448-449`). -/
theorem x113_equiv_swap_15 :
    (2 : ZMod 113) * 15 = 30 ∧ (30 : ZMod 113) ∈ H₁₁₃ ∧
      Finset.AreEquivalentTwoBlockDF
        X₁₁₃_₁ (X₁₁₃_₁.image ((2 : ZMod 113) * ·))
        X₁₁₃_₁ (X₁₁₃_₁.image ((15 : ZMod 113) * ·)) := by
  have h30 : (2 : ZMod 113) * 15 = 30 := by decide
  have hmem30 : (30 : ZMod 113) ∈ H₁₁₃ := (mem_H₁₁₃_iff 30).mpr (by decide)
  refine ⟨h30, hmem30, Finset.areEquivalentTwoBlockDF_iff.mpr ?_⟩
  let e : ZMod 113 ≃+ ZMod 113 :=
    { toFun := fun x ↦ (15 : ZMod 113) * x
      invFun := fun x ↦ (98 : ZMod 113) * x
      left_inv := fun x ↦ by
        dsimp only
        rw [← mul_assoc, show (98 : ZMod 113) * 15 = 1 by decide, one_mul]
      right_inv := fun x ↦ by
        dsimp only
        rw [← mul_assoc, show (15 : ZMod 113) * 98 = 1 by decide, one_mul]
      map_add' := fun x y ↦ mul_add 15 x y }
  refine ⟨e, 0, 0, Or.inr ⟨?_, ?_⟩⟩
  · have hfix : X₁₁₃_₁.image ((30 : ZMod 113) * ·) = X₁₁₃_₁ := by
      rw [X₁₁₃_₁_def]
      exact Finset.image_mul_zmodOrbitUnion_eq
        (orbit_hmul_of_list H₁₁₃ LH₁₁₃ mem_H₁₁₃_iff (by decide)) hmem30
        (isUnit_of_mul_eq_one 30 49 (by decide))
    rw [Finset.map_eq_image, Finset.image_image, Finset.image_image]
    have h15_2 : (15 : ZMod 113) * 2 = 30 := by decide
    have hcomp : (((fun x ↦ x + (0 : ZMod 113)) ∘ ⇑e.toEmbedding) ∘ ((2 : ZMod 113) * ·)) =
        ((30 : ZMod 113) * ·) := by
      ext x
      dsimp only [Function.comp_apply, e]
      change (15 : ZMod 113) * ((2 : ZMod 113) * x) + 0 = 30 * x
      rw [add_zero, ← mul_assoc, h15_2]
    rw [hcomp, hfix]
  · rw [Finset.map_eq_image, Finset.image_image]
    congr 1
    ext x
    dsimp only [Function.comp_apply, e]
    change (15 : ZMod 113) * x + 0 = 15 * x
    rw [add_zero]

/-- Order-`226` D-optimal matrices from both `v = 113` cyclic difference families (`main.tex:419,
446-449`), proved under standard Lean axioms. -/
theorem x113_dOptimal_order_226 :
    (Matrix.twoBlockArray (Matrix.circulantPmOneMatrix X₁₁₃_₁)
      (Matrix.circulantPmOneMatrix (X₁₁₃_₁.image ((2 : ZMod 113) * ·)))).IsDOptimalMatrix ∧
      (Matrix.twoBlockArray (Matrix.circulantPmOneMatrix X₁₁₃_₂)
        (Matrix.circulantPmOneMatrix (X₁₁₃_₂.image ((15 : ZMod 113) * ·)))).IsDOptimalMatrix ∧
      Matrix.maxPmOneDet 226 = Matrix.ehlichBound 113 := by
  have h1 := isDOptimalMatrix_twoBlockArray_of_df_zmod x113_1_isTwoBlockDF.2.1
    (by decide) (by decide)
  have h2 := isDOptimalMatrix_twoBlockArray_of_df_zmod x113_2_isTwoBlockDF.2.1
    (by decide) (by decide)
  exact ⟨h1.2.2.2.1, h2.2.2.2.1, h1.2.2.2.2⟩

end Order113

section Order145

/-- Subgroup `H₁₄₅` of order `7` in `(ZMod 145)ˣ` (`main.tex:451`). -/
def H₁₄₅ : Finset (ZMod 145) := {1, 16, 36, 81, 111, 136, 141}

private lemma H₁₄₅_def : H₁₄₅ = {1, 16, 36, 81, 111, 136, 141} := by rfl

/-- Printed orbit-representative set from `main.tex:452` (contains typo `46`). -/
def R₁₄₅_printed : Finset (ZMod 145) := {1, 3, 4, 7, 8, 10, 12, 26, 29, 46}

/-- Repaired orbit-representative set for `v = 145` (`46` replaced by `40`). -/
def R₁₄₅_repaired : Finset (ZMod 145) := {1, 3, 4, 7, 8, 10, 12, 26, 29, 40}

private lemma R₁₄₅_repaired_def : R₁₄₅_repaired = {1, 3, 4, 7, 8, 10, 12, 26, 29, 40} := by rfl

/-- Orbit union `X₁₄₅_printed = H₁₄₅ · R₁₄₅_printed` from the printed representatives. -/
def X₁₄₅_printed : Finset (ZMod 145) := Finset.zmodOrbitUnion H₁₄₅ R₁₄₅_printed

/-- Definitional unfolding of `X₁₄₅_printed`. -/
private lemma X₁₄₅_printed_def : X₁₄₅_printed = Finset.zmodOrbitUnion H₁₄₅ R₁₄₅_printed := by rfl

/-- Repaired orbit union `X₁₄₅_repaired = H₁₄₅ · R₁₄₅_repaired`. -/
def X₁₄₅_repaired : Finset (ZMod 145) := Finset.zmodOrbitUnion H₁₄₅ R₁₄₅_repaired

/-- Definitional unfolding of `X₁₄₅_repaired`. -/
private lemma X₁₄₅_repaired_def : X₁₄₅_repaired = Finset.zmodOrbitUnion H₁₄₅ R₁₄₅_repaired := by rfl

private def LH₁₄₅ : List ℕ := [1, 16, 36, 81, 111, 136, 141]
private def LR₁₄₅_p : List ℕ := [1, 3, 4, 7, 8, 10, 12, 26, 29, 46]
private def LR₁₄₅_r : List ℕ := [1, 3, 4, 7, 8, 10, 12, 26, 29, 40]
private def LT₁₄₅ : List ℕ := [1, 2, 3, 5, 6, 7, 10, 11, 14, 22, 29, 58]
private def T₁₄₅ : Finset (ZMod 145) := {1, 2, 3, 5, 6, 7, 10, 11, 14, 22, 29, 58}
private def Lx₁₄₅_p : List ℕ :=
  [1, 3, 4, 7, 8, 9, 10, 11, 12, 15, 16, 18, 21, 26, 27, 29, 31, 34, 36, 37, 41, 43, 46, 47,
   48, 52, 55, 56, 61, 64, 66, 68, 70, 73, 76, 81, 82, 85, 95, 97, 98, 101, 102, 105, 106, 107,
   108, 109, 111, 112, 113, 117, 118, 126, 128, 129, 131, 132, 133, 136, 141, 142, 143, 144]
private def Ly₁₄₅_p11 : List ℕ :=
  [1, 2, 6, 7, 11, 13, 16, 17, 20, 21, 23, 25, 28, 29, 30, 31, 32, 33, 36, 38, 39, 44, 45, 46,
   51, 52, 53, 61, 63, 65, 71, 72, 77, 78, 81, 82, 83, 84, 86, 88, 91, 93, 96, 99, 101, 103, 106,
   107, 110, 111, 112, 114, 117, 121, 123, 124, 127, 132, 134, 136, 137, 138, 140, 141]
private def Ly₁₄₅_p14 : List ℕ :=
  [3, 4, 7, 9, 14, 19, 20, 22, 23, 24, 25, 26, 30, 34, 41, 42, 43, 45, 48, 49, 52, 53, 54, 56,
   57, 59, 62, 64, 65, 66, 67, 69, 74, 76, 78, 79, 82, 83, 88, 89, 92, 94, 98, 103, 104, 107, 108,
   109, 110, 112, 116, 117, 118, 119, 122, 123, 126, 129, 131, 132, 133, 139, 140, 144]
private def maskX₁₄₅_p : ℕ := 41921171781315911993311519440111625358909338
private def maskY₁₄₅_p11 : ℕ := 4818603212977837207069194212280631760726214
private def maskY₁₄₅_p14 : ℕ := 24411278713310161434694040902082204282667672
private def Lx₁₄₅_r : List ℕ :=
  [1, 3, 4, 7, 8, 9, 10, 12, 15, 16, 18, 26, 27, 29, 34, 36, 37, 40, 41, 43, 47, 48, 50, 52, 55,
   56, 60, 64, 66, 68, 70, 73, 75, 76, 81, 82, 85, 90, 95, 97, 98, 102, 105, 107, 108, 109, 111,
   112, 113, 117, 118, 126, 128, 129, 130, 131, 132, 133, 135, 136, 141, 142, 143, 144]
private def Ly₁₄₅_r11 : List ℕ :=
  [1, 2, 5, 7, 11, 13, 16, 17, 20, 21, 23, 25, 28, 29, 30, 31, 32, 33, 35, 36, 38, 39, 44, 45,
   46, 52, 53, 61, 63, 65, 72, 77, 78, 80, 81, 82, 83, 84, 88, 93, 99, 100, 101, 103, 106, 107,
   110, 111, 112, 114, 115, 117, 120, 123, 124, 125, 127, 132, 134, 136, 137, 138, 140, 141]
private def Ly₁₄₅_r14 : List ℕ :=
  [3, 5, 7, 14, 19, 20, 22, 23, 24, 25, 26, 30, 35, 41, 42, 43, 45, 48, 49, 52, 53, 54, 56, 57,
   59, 62, 65, 66, 67, 69, 74, 76, 78, 79, 80, 82, 83, 88, 89, 92, 94, 98, 100, 103, 104, 107,
   108, 110, 112, 115, 116, 117, 118, 119, 120, 122, 123, 125, 126, 131, 132, 133, 139, 140]
private def maskX₁₄₅_r : ℕ := 41966089053665812168851438813172192329963418
private def maskY₁₄₅_r11 : ℕ := 4818644460585267278132822831631986163132582
private def maskY₁₄₅_r14 : ℕ := 2109896855460162731226104882801696432472232

private lemma mem_H₁₄₅_iff : ∀ x : ZMod 145, x ∈ H₁₄₅ ↔ x.val ∈ LH₁₄₅ :=
  zmod_mem_iff_of_eq (by decide) rfl

private lemma mem_R₁₄₅_p_iff : ∀ x : ZMod 145, x ∈ R₁₄₅_printed ↔ x.val ∈ LR₁₄₅_p :=
  zmod_mem_iff_of_eq (by decide) rfl

private lemma mem_R₁₄₅_r_iff : ∀ x : ZMod 145, x ∈ R₁₄₅_repaired ↔ x.val ∈ LR₁₄₅_r :=
  zmod_mem_iff_of_eq (by decide) rfl

private lemma mem_T₁₄₅_iff : ∀ x : ZMod 145, x ∈ T₁₄₅ ↔ x.val ∈ LT₁₄₅ :=
  zmod_mem_iff_of_eq (by decide) rfl

private lemma mem_X₁₄₅_p_iff (x : ZMod 145) : x ∈ X₁₄₅_printed ↔ x.val ∈ Lx₁₄₅_p := by
  rw [X₁₄₅_printed_def]
  exact zmodOrbitUnion_mem_iff_list H₁₄₅ R₁₄₅_printed LH₁₄₅ LR₁₄₅_p Lx₁₄₅_p
    mem_H₁₄₅_iff mem_R₁₄₅_p_iff (by decide) (by decide) (by decide) (by decide) x

private lemma mem_Y₁₄₅_p11_iff (x : ZMod 145) :
    x ∈ X₁₄₅_printed.image ((11 : ZMod 145) * ·) ↔ x.val ∈ Ly₁₄₅_p11 :=
  image_mul_mem_iff_list X₁₄₅_printed 11 Lx₁₄₅_p Ly₁₄₅_p11 mem_X₁₄₅_p_iff
    (by decide) (by decide) (by decide) x

private lemma mem_Y₁₄₅_p14_iff (x : ZMod 145) :
    x ∈ X₁₄₅_printed.image ((14 : ZMod 145) * ·) ↔ x.val ∈ Ly₁₄₅_p14 :=
  image_mul_mem_iff_list X₁₄₅_printed 14 Lx₁₄₅_p Ly₁₄₅_p14 mem_X₁₄₅_p_iff
    (by decide) (by decide) (by decide) x

private lemma mem_X₁₄₅_r_iff (x : ZMod 145) : x ∈ X₁₄₅_repaired ↔ x.val ∈ Lx₁₄₅_r := by
  rw [X₁₄₅_repaired_def]
  exact zmodOrbitUnion_mem_iff_list H₁₄₅ R₁₄₅_repaired LH₁₄₅ LR₁₄₅_r Lx₁₄₅_r
    mem_H₁₄₅_iff mem_R₁₄₅_r_iff (by decide) (by decide) (by decide) (by decide) x

private lemma mem_Y₁₄₅_r11_iff (x : ZMod 145) :
    x ∈ X₁₄₅_repaired.image ((11 : ZMod 145) * ·) ↔ x.val ∈ Ly₁₄₅_r11 :=
  image_mul_mem_iff_list X₁₄₅_repaired 11 Lx₁₄₅_r Ly₁₄₅_r11 mem_X₁₄₅_r_iff
    (by decide) (by decide) (by decide) x

private lemma mem_Y₁₄₅_r14_iff (x : ZMod 145) :
    x ∈ X₁₄₅_repaired.image ((14 : ZMod 145) * ·) ↔ x.val ∈ Ly₁₄₅_r14 :=
  image_mul_mem_iff_list X₁₄₅_repaired 14 Lx₁₄₅_r Ly₁₄₅_r14 mem_X₁₄₅_r_iff
    (by decide) (by decide) (by decide) x

/-- Erratum counterexample (`main.tex:452`): the printed representative set `R₁₄₅_printed` (with
`46`) produces `#X₁₄₅_printed = 64`, yet neither `(X₁₄₅_printed, 11 * X₁₄₅_printed)` nor
`(X₁₄₅_printed, 14 * X₁₄₅_printed)` is a `(145; 64, 64; 56)` difference family (both fail at
difference `d = 1`, giving counts `54 ≠ 56` and `57 ≠ 56`). -/
theorem x145_printed_not_df :
    X₁₄₅_printed.card = 64 ∧
      ¬ Finset.IsTwoBlockDifferenceFamily 145 64 64 56
        X₁₄₅_printed (X₁₄₅_printed.image ((11 : ZMod 145) * ·)) ∧
      ¬ Finset.IsTwoBlockDifferenceFamily 145 64 64 56
        X₁₄₅_printed (X₁₄₅_printed.image ((14 : ZMod 145) * ·)) :=
  ⟨(card_eq_length_of_mem_iff X₁₄₅_printed Lx₁₄₅_p mem_X₁₄₅_p_iff
      (by decide) (by decide)).trans (by decide),
   not_df_at_one_of_countP_ne (by decide) (by decide) X₁₄₅_printed
      (X₁₄₅_printed.image ((11 : ZMod 145) * ·)) Lx₁₄₅_p Ly₁₄₅_p11 maskX₁₄₅_p maskY₁₄₅_p11
      (by decide) (by decide) mem_X₁₄₅_p_iff (by decide)
      (by decide) (by decide) mem_Y₁₄₅_p11_iff (by decide) (by decide),
   not_df_at_one_of_countP_ne (by decide) (by decide) X₁₄₅_printed
      (X₁₄₅_printed.image ((14 : ZMod 145) * ·)) Lx₁₄₅_p Ly₁₄₅_p14 maskX₁₄₅_p maskY₁₄₅_p14
      (by decide) (by decide) mem_X₁₄₅_p_iff (by decide)
      (by decide) (by decide) mem_Y₁₄₅_p14_iff (by decide) (by decide)⟩

/-- Orbit structure of the repaired block `X₁₄₅_repaired` (`main.tex:453-454`): `29` is fixed by
`H₁₄₅`, all nine other orbits have size `7`, and `#X₁₄₅_repaired = 64`. -/
theorem x145_repaired_orbits :
    (∀ h ∈ H₁₄₅, h * (29 : ZMod 145) = 29) ∧
      (∀ r ∈ R₁₄₅_repaired, r ≠ 29 → (H₁₄₅.image (· * r)).card = 7) ∧
      X₁₄₅_repaired.card = 64 := by
  refine ⟨?_, ?_, (card_eq_length_of_mem_iff X₁₄₅_repaired Lx₁₄₅_r mem_X₁₄₅_r_iff
      (by decide) (by decide)).trans (by decide)⟩
  · intro h hh
    rw [H₁₄₅_def] at hh
    simp only [Finset.mem_insert, Finset.mem_singleton] at hh
    rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · intro r hr hrne
    rw [R₁₄₅_repaired_def] at hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact absurd rfl hrne | (rw [H₁₄₅_def]; decide)

/-- Repaired `(145; 64, 64; 56)` difference family `(X₁₄₅_repaired, 11 * X₁₄₅_repaired)` with
multiplier `11`, proved under standard Lean axioms. -/
theorem x145_repaired_df_11 :
    Finset.IsTwoBlockDifferenceFamily 145 64 64 56
        X₁₄₅_repaired (X₁₄₅_repaired.image ((11 : ZMod 145) * ·)) ∧
      Finset.IsTwoBlockDFMultiplier (11 : ZMod 145)
        X₁₄₅_repaired (X₁₄₅_repaired.image ((11 : ZMod 145) * ·)) :=
  ⟨verify_orbit_df H₁₄₅ R₁₄₅_repaired T₁₄₅ X₁₄₅_repaired
      (X₁₄₅_repaired.image ((11 : ZMod 145) * ·)) 11
      LH₁₄₅ LR₁₄₅_r LT₁₄₅ Lx₁₄₅_r Ly₁₄₅_r11 maskX₁₄₅_r maskY₁₄₅_r11
      mem_H₁₄₅_iff mem_R₁₄₅_r_iff mem_T₁₄₅_iff X₁₄₅_repaired_def rfl
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide),
   Finset.isTwoBlockDFMultiplier_iff.mpr
     ⟨isUnit_of_mul_eq_one (11 : ZMod 145) 66 (by decide), rfl⟩⟩

/-- Repaired `(145; 64, 64; 56)` difference family `(X₁₄₅_repaired, 14 * X₁₄₅_repaired)` with
multiplier `14`, proved under standard Lean axioms. -/
theorem x145_repaired_df_14 :
    Finset.IsTwoBlockDifferenceFamily 145 64 64 56
        X₁₄₅_repaired (X₁₄₅_repaired.image ((14 : ZMod 145) * ·)) ∧
      Finset.IsTwoBlockDFMultiplier (14 : ZMod 145)
        X₁₄₅_repaired (X₁₄₅_repaired.image ((14 : ZMod 145) * ·)) :=
  ⟨verify_orbit_df H₁₄₅ R₁₄₅_repaired T₁₄₅ X₁₄₅_repaired
      (X₁₄₅_repaired.image ((14 : ZMod 145) * ·)) 14
      LH₁₄₅ LR₁₄₅_r LT₁₄₅ Lx₁₄₅_r Ly₁₄₅_r14 maskX₁₄₅_r maskY₁₄₅_r14
      mem_H₁₄₅_iff mem_R₁₄₅_r_iff mem_T₁₄₅_iff X₁₄₅_repaired_def rfl
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide),
   Finset.isTwoBlockDFMultiplier_iff.mpr
     ⟨isUnit_of_mul_eq_one (14 : ZMod 145) 114 (by decide), rfl⟩⟩

/-- Order-`290` D-optimal matrices from both repaired `v = 145` difference families, proved under
standard Lean axioms. -/
theorem x145_repaired_dOptimal_order_290 :
    (Matrix.twoBlockArray (Matrix.circulantPmOneMatrix X₁₄₅_repaired)
      (Matrix.circulantPmOneMatrix
        (X₁₄₅_repaired.image ((11 : ZMod 145) * ·)))).IsDOptimalMatrix ∧
      (Matrix.twoBlockArray (Matrix.circulantPmOneMatrix X₁₄₅_repaired)
        (Matrix.circulantPmOneMatrix
          (X₁₄₅_repaired.image ((14 : ZMod 145) * ·)))).IsDOptimalMatrix ∧
      Matrix.maxPmOneDet 290 = Matrix.ehlichBound 145 := by
  have h1 := isDOptimalMatrix_twoBlockArray_of_df_zmod x145_repaired_df_11.1 (by decide) (by decide)
  have h2 := isDOptimalMatrix_twoBlockArray_of_df_zmod x145_repaired_df_14.1 (by decide) (by decide)
  exact ⟨h1.2.2.2.1, h2.2.2.2.1, h1.2.2.2.2⟩

/-- Intersection sizes `#(X ∩ 11X) = 15` and `#(X ∩ 14X) = 21` (`main.tex:456`), proving that
`(X₁₄₅_repaired, 11 * X₁₄₅_repaired)` and `(X₁₄₅_repaired, 14 * X₁₄₅_repaired)` are not
simultaneously affine equivalent (`Finset.AreSimultaneousAffineEquivDF`). -/
theorem x145_repaired_not_simultaneous_affine_equiv :
    (X₁₄₅_repaired ∩ X₁₄₅_repaired.image ((11 : ZMod 145) * ·)).card = 15 ∧
      (X₁₄₅_repaired ∩ X₁₄₅_repaired.image ((14 : ZMod 145) * ·)).card = 21 ∧
      ¬ Finset.AreSimultaneousAffineEquivDF
        X₁₄₅_repaired (X₁₄₅_repaired.image ((11 : ZMod 145) * ·))
        X₁₄₅_repaired (X₁₄₅_repaired.image ((14 : ZMod 145) * ·)) := by
  have h15 : (X₁₄₅_repaired ∩ X₁₄₅_repaired.image ((11 : ZMod 145) * ·)).card = 15 :=
    (card_inter_of_mem_iff X₁₄₅_repaired (X₁₄₅_repaired.image ((11 : ZMod 145) * ·))
      Lx₁₄₅_r Ly₁₄₅_r11 mem_X₁₄₅_r_iff mem_Y₁₄₅_r11_iff (by decide) (by decide)).trans (by decide)
  have h21 : (X₁₄₅_repaired ∩ X₁₄₅_repaired.image ((14 : ZMod 145) * ·)).card = 21 :=
    (card_inter_of_mem_iff X₁₄₅_repaired (X₁₄₅_repaired.image ((14 : ZMod 145) * ·))
      Lx₁₄₅_r Ly₁₄₅_r14 mem_X₁₄₅_r_iff mem_Y₁₄₅_r14_iff (by decide) (by decide)).trans (by decide)
  refine ⟨h15, h21, fun heq ↦ ?_⟩
  have hcard := heq.card_inter_eq
  omega

/-- Under independent block translations (`Finset.AreEquivalentTwoBlockDF`), `(X, 11X)` and
`(X, 14X)` are equivalent via `(id, 0, 87)` because `(11X) + 87 = 14X` in `ZMod 145`. -/
theorem x145_repaired_areEquivalentTwoBlockDF :
    (X₁₄₅_repaired.image ((11 : ZMod 145) * ·)).image (· + (87 : ZMod 145)) =
        X₁₄₅_repaired.image ((14 : ZMod 145) * ·) ∧
      Finset.AreEquivalentTwoBlockDF
        X₁₄₅_repaired (X₁₄₅_repaired.image ((11 : ZMod 145) * ·))
        X₁₄₅_repaired (X₁₄₅_repaired.image ((14 : ZMod 145) * ·)) := by
  have hshift : (X₁₄₅_repaired.image ((11 : ZMod 145) * ·)).image (· + (87 : ZMod 145)) =
      X₁₄₅_repaired.image ((14 : ZMod 145) * ·) := by
    have hbool : (List.range 145).all
        (fun y ↦ decide (((y + 58) % 145) ∈ Ly₁₄₅_r11) == decide (y ∈ Ly₁₄₅_r14)) = true := by
      decide
    ext y
    rw [Finset.mem_image]
    have hsub : (y - (87 : ZMod 145)).val = (y.val + 58) % 145 := by
      have hneg : -(87 : ZMod 145) = ((58 : ℕ) : ZMod 145) := by decide
      have h1 := congrArg ZMod.val (show y - (87 : ZMod 145) = ((y.val + 58 : ℕ) : ZMod 145) by
        rw [Nat.cast_add, ZMod.natCast_zmod_val, sub_eq_add_neg, hneg])
      rwa [ZMod.val_natCast] at h1
    have hl : (∃ x ∈ X₁₄₅_repaired.image ((11 : ZMod 145) * ·), x + (87 : ZMod 145) = y) ↔
        y - 87 ∈ X₁₄₅_repaired.image ((11 : ZMod 145) * ·) :=
      ⟨fun ⟨x, hx, hxy⟩ ↦ (eq_sub_iff_add_eq.mpr hxy) ▸ hx,
       fun hy ↦ ⟨y - 87, hy, sub_add_cancel y 87⟩⟩
    rw [hl, mem_Y₁₄₅_r11_iff, mem_Y₁₄₅_r14_iff, hsub]
    have hpt := List.all_eq_true.mp hbool y.val (List.mem_range.mpr (ZMod.val_lt y))
    rw [beq_iff_eq, decide_eq_decide] at hpt
    exact hpt
  refine ⟨hshift, Finset.areEquivalentTwoBlockDF_iff.mpr ⟨AddEquiv.refl (ZMod 145), 0, 87,
    Or.inl ⟨by ext x; simp, by rw [← hshift]; ext y; simp⟩⟩⟩

/-- Neither `(X₁₄₅_repaired, 11 * X₁₄₅_repaired)` nor `(X₁₄₅_repaired, 14 * X₁₄₅_repaired)` has
multiplier `2x + 1 = 17`, and `17` does not lie in either multiplier coset `11 * H₁₄₅` or
`14 * H₁₄₅` (`main.tex:437-438`). -/
theorem x145_repaired_not_mult_17 :
    ¬ Finset.IsTwoBlockDFMultiplier (17 : ZMod 145)
        X₁₄₅_repaired (X₁₄₅_repaired.image ((11 : ZMod 145) * ·)) ∧
      ¬ Finset.IsTwoBlockDFMultiplier (17 : ZMod 145)
        X₁₄₅_repaired (X₁₄₅_repaired.image ((14 : ZMod 145) * ·)) ∧
      (17 : ZMod 145) ∉ H₁₄₅.image ((11 : ZMod 145) * ·) ∧
      (17 : ZMod 145) ∉ H₁₄₅.image ((14 : ZMod 145) * ·) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hm
    have h11 := (Finset.isTwoBlockDFMultiplier_iff.mp hm).2
    have h3 : (3 : ZMod 145) ∈ X₁₄₅_repaired := (mem_X₁₄₅_r_iff 3).mpr (by decide)
    have h51 : (51 : ZMod 145) ∈ X₁₄₅_repaired.image ((11 : ZMod 145) * ·) := by
      rw [h11, Finset.mem_image]
      exact ⟨3, h3, by decide⟩
    exact absurd ((mem_Y₁₄₅_r11_iff 51).mp h51) (by decide)
  · intro hm
    have h14 := (Finset.isTwoBlockDFMultiplier_iff.mp hm).2
    have h1 : (1 : ZMod 145) ∈ X₁₄₅_repaired := (mem_X₁₄₅_r_iff 1).mpr (by decide)
    have h17 : (17 : ZMod 145) ∈ X₁₄₅_repaired.image ((14 : ZMod 145) * ·) := by
      rw [h14, Finset.mem_image]
      exact ⟨1, h1, by decide⟩
    exact absurd ((mem_Y₁₄₅_r14_iff 17).mp h17) (by decide)
  · intro hmem
    rcases Finset.mem_image.mp hmem with ⟨h, hh, heq⟩
    have h11v : (11 : ZMod 145).val = 11 := by decide
    have h17v : (17 : ZMod 145).val = 17 := by decide
    have hmod : (11 * h.val) % 145 = 17 := by
      have h1 := congrArg ZMod.val heq
      rwa [ZMod.val_mul, h11v, h17v] at h1
    have hne := List.all_eq_true.mp
      (by decide : LH₁₄₅.all (fun a ↦ (11 * a) % 145 != 17) = true)
      h.val ((mem_H₁₄₅_iff h).mp hh)
    simp [hmod] at hne
  · intro hmem
    rcases Finset.mem_image.mp hmem with ⟨h, hh, heq⟩
    have h14v : (14 : ZMod 145).val = 14 := by decide
    have h17v : (17 : ZMod 145).val = 17 := by decide
    have hmod : (14 * h.val) % 145 = 17 := by
      have h1 := congrArg ZMod.val heq
      rwa [ZMod.val_mul, h14v, h17v] at h1
    have hne := List.all_eq_true.mp
      (by decide : LH₁₄₅.all (fun a ↦ (14 * a) % 145 != 17) = true)
      h.val ((mem_H₁₄₅_iff h).mp hh)
    simp [hmod] at hne

end Order145

end Papers.arxiv_2210_03931
