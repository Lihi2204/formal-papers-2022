module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefanos Aivazidis, Maria Loukaki,
   "Subgroup congruences for groups of prime power order", arXiv:2201.07504,
   https://arxiv.org/abs/2201.07504, DOI: https://doi.org/10.1016/j.jalgebra.2022.08.002.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_07504.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Data.Nat.Bitwise

/-!
# Disproofs of the Converse of Theorem II and the `p = 2` Elementary Abelian Claim

This module provides `sorry`-free disproofs under standard Lean axioms only for two false
claims in Aivazidis–Loukaki (`arXiv:2201.07504`):

1. **Converse of Theorem II**: On `D_8 × C_4` of order `32` with the subgroup-closed class
   `embedC4C2Class` of finite groups embedding into `C_4 × C_2`, both `CondB1` and `CondB2`
   hold, while `CondA` fails. Consequently the converse `(1) & (2) → (A)` and the claimed
   equivalence `(A) ↔ (1) ∧ (2)` are false.
2. **`p = 2` elementary abelian claim**: On `D_8 = DihedralGroup 4`, `nsupX` of `⊥` for
   `elemAbelianClass 2` is `4` while `cCount` at order `2 ^ 2 = 4` is `2`, refuting both
   `CondB2` and `CondA` for `p = 2`.
-/

public section

namespace Papers.arxiv_2201_07504

/-! ### Part 1: Counterexample Group `D_8 × C_4` and Class `embedC4C2Class` -/

/-- The finite `2`-group `D_8 × C_4` of order `32`, serving as the counterexample ambient group
for the converse of Theorem II. -/
abbrev CounterexampleGroup : Type := DihedralGroup 4 × Multiplicative (ZMod 4)

/-- The subgroup-closed class of finite groups admitting an injective group homomorphism into
`C_4 × C_2`. -/
def embedC4C2Class : FiniteGroupClass.{0} :=
  fun K _ _ ↦ ∃ f : K →* Multiplicative (ZMod 4) × Multiplicative (ZMod 2), Function.Injective f

instance isSubgroupClosed_embedC4C2Class : IsSubgroupClosed.{0} embedC4C2Class where
  iso_closed e := fun ⟨f, hf⟩ ↦ ⟨f.comp e.symm.toMonoidHom, hf.comp e.symm.injective⟩
  subgroup_closed H := fun ⟨f, hf⟩ ↦ ⟨f.comp H.subtype, hf.comp H.subtype_injective⟩

theorem embedC4C2Class_def :
    embedC4C2Class =
      fun (K : Type) [Group K] [Finite K] ↦
        ∃ f : K →* Multiplicative (ZMod 4) × Multiplicative (ZMod 2), Function.Injective f := by
  rfl

@[simp]
theorem embedC4C2Class_mem (K : Type) [Group K] [Finite K] :
    embedC4C2Class K ↔
      ∃ f : K →* Multiplicative (ZMod 4) × Multiplicative (ZMod 2), Function.Injective f := by
  rfl

/-- A subgroup lies in `embedC4C2Class` iff it embeds into `C_4 × C_2`. -/
theorem isXSubgroup_embedC4C2Class_iff {G : Type} [Group G] [Finite G] (H : Subgroup G) :
    IsXSubgroup embedC4C2Class H ↔
      ∃ f : ↥H →* Multiplicative (ZMod 4) × Multiplicative (ZMod 2), Function.Injective f := by
  rw [isXSubgroup_iff, embedC4C2Class_mem]

private lemma card_counterexampleGroup : Nat.card CounterexampleGroup = 32 := by
  rw [Nat.card_prod, DihedralGroup.nat_card, Nat.card_eq_fintype_card,
    Fintype.card_multiplicative, ZMod.card]

private lemma isPGroup_counterexampleGroup : IsPGroup 2 CounterexampleGroup :=
  IsPGroup.iff_card.mpr ⟨5, by rw [card_counterexampleGroup]; norm_num⟩

/-- Non-vacuity witness showing that `CounterexampleGroup` and `embedC4C2Class` satisfy all
standing hypotheses of Theorem II. -/
theorem theorem_II_counterexample_standing_hypotheses :
    Nat.Prime 2 ∧ IsPGroup 2 CounterexampleGroup ∧ Nat.card CounterexampleGroup = 32 ∧
      IsXSubgroup embedC4C2Class (⊥ : Subgroup CounterexampleGroup) := by
  refine ⟨Nat.prime_two, isPGroup_counterexampleGroup, card_counterexampleGroup, ?_⟩
  rw [isXSubgroup_embedC4C2Class_iff]
  exact ⟨1, fun x y _ ↦
    Subtype.ext ((Subgroup.mem_bot.mp x.2).trans (Subgroup.mem_bot.mp y.2).symm)⟩

/-! ### Structure of `embedC4C2Class` Subgroups of `CounterexampleGroup` -/

private abbrev TargetGroup : Type := Multiplicative (ZMod 4) × Multiplicative (ZMod 2)
private lemma pow_four_counterexample (g : CounterexampleGroup) : g ^ 4 = 1 := by revert g; decide
private lemma pow_four_target (g : TargetGroup) : g ^ 4 = 1 := by revert g; decide

private lemma card_targetGroup : Nat.card TargetGroup = 8 := by
  rw [Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_multiplicative, Fintype.card_multiplicative, ZMod.card, ZMod.card]

private lemma pow_mod_eq {M : Type*} [Monoid M] {a : M} {n : ℕ} (ha : a ^ n = 1) (k : ℕ) :
    a ^ (k % n) = a ^ k := by
  conv_rhs => rw [← Nat.div_add_mod k n, pow_add, pow_mul, ha, one_pow, one_mul]

private def prodZMod4Hom {G : Type*} [Group G] (a b : G) (hab : a * b = b * a)
    (ha : a ^ 4 = 1) (hb : b ^ 4 = 1) :
    Multiplicative (ZMod 4) × Multiplicative (ZMod 4) →* G where
  toFun p := a ^ (Multiplicative.toAdd p.1).val * b ^ (Multiplicative.toAdd p.2).val
  map_one' := by simp
  map_mul' p q := by
    simp only [Prod.fst_mul, Prod.snd_mul, toAdd_mul, ZMod.val_add]
    rw [pow_mod_eq ha, pow_mod_eq hb, pow_add, pow_add]
    have hpow := ((show Commute a b from hab).pow_left (Multiplicative.toAdd q.1).val).pow_right
      (Multiplicative.toAdd p.2).val
    rw [mul_assoc, ← mul_assoc (a ^ (Multiplicative.toAdd q.1).val), hpow.eq]; group

private lemma range_prodZMod4Hom {G : Type*} [Group G] (a b : G) (hab : a * b = b * a)
    (ha : a ^ 4 = 1) (hb : b ^ 4 = 1) :
    (prodZMod4Hom a b hab ha hb).range = Subgroup.closure {a, b} := by
  refine le_antisymm ?_ ((Subgroup.closure_le _).mpr ?_)
  · rintro _ ⟨p, rfl⟩
    exact Subgroup.mul_mem _ (Subgroup.pow_mem _ (Subgroup.subset_closure (by simp)) _)
      (Subgroup.pow_mem _ (Subgroup.subset_closure (by simp)) _)
  · rintro x (rfl | rfl)
    · exact ⟨(Multiplicative.ofAdd (1 : ZMod 4), 1), by
        simp [prodZMod4Hom, show (1 : ZMod 4).val = 1 by decide]⟩
    · exact ⟨(1, Multiplicative.ofAdd (1 : ZMod 4)), by
        simp [prodZMod4Hom, show (1 : ZMod 4).val = 1 by decide]⟩

private lemma targetGroup_subgroup_two_gen (S : Subgroup TargetGroup) :
    ∃ u v : TargetGroup, u ∈ S ∧ v ∈ S ∧ S = Subgroup.closure {u, v} := by
  classical
  have hc13 : ∀ (a : Multiplicative (ZMod 4)) (y : TargetGroup),
      a = Multiplicative.ofAdd 1 ∨ a = Multiplicative.ofAdd 3 → ∃ i : Fin 4, y.1 = a ^ i.val := by
    decide
  have hc2 : ∀ y : Multiplicative (ZMod 4), y ≠ Multiplicative.ofAdd 1 →
      y ≠ Multiplicative.ofAdd 3 → ∃ i : Fin 4, y = Multiplicative.ofAdd 2 ^ i.val := by decide
  have hc0 : ∀ y : Multiplicative (ZMod 4), y ≠ Multiplicative.ofAdd 1 →
      y ≠ Multiplicative.ofAdd 3 → y ≠ Multiplicative.ofAdd 2 → y = 1 := by decide
  have hgen1 : ∃ u ∈ S, ∀ x ∈ S, ∃ i : Fin 4, x.1 = u.1 ^ i.val := by
    by_cases h1 : ∃ u ∈ S, u.1 = Multiplicative.ofAdd 1 ∨ u.1 = Multiplicative.ofAdd 3
    · obtain ⟨u, huS, hu⟩ := h1; exact ⟨u, huS, fun x _ ↦ hc13 u.1 x hu⟩
    · push Not at h1
      by_cases h2 : ∃ u ∈ S, u.1 = Multiplicative.ofAdd (2 : ZMod 4)
      · obtain ⟨u, huS, hu⟩ := h2
        exact ⟨u, huS, fun x hxS ↦ hu.symm ▸ hc2 x.1 (h1 x hxS).1 (h1 x hxS).2⟩
      · push Not at h2
        exact ⟨1, S.one_mem, fun x hxS ↦ ⟨0, by
          simpa using hc0 x.1 (h1 x hxS).1 (h1 x hxS).2 (h2 x hxS)⟩⟩
  obtain ⟨u, huS, hu⟩ := hgen1
  let e2 : TargetGroup := (1, Multiplicative.ofAdd (1 : ZMod 2))
  let v : TargetGroup := if e2 ∈ S then e2 else 1
  have hvS : v ∈ S := by dsimp [v]; split_ifs with h; exacts [h, S.one_mem]
  refine ⟨u, v, huS, hvS, le_antisymm ?_ ((Subgroup.closure_le S).mpr (by
    rintro x (rfl | rfl); exacts [huS, hvS]))⟩
  intro x hxS; obtain ⟨i, hi⟩ := hu x hxS
  have hremS : x * (u ^ i.val)⁻¹ ∈ S := S.mul_mem hxS (S.inv_mem (S.pow_mem huS _))
  have hrem_cases : ∀ z : TargetGroup, z.1 = 1 → z = 1 ∨ z = e2 := by decide
  rcases hrem_cases (x * (u ^ i.val)⁻¹) (by simp [hi]) with h0 | h1
  · rw [eq_of_mul_inv_eq_one h0]; exact Subgroup.pow_mem _ (Subgroup.subset_closure (by simp)) _
  · have hvEq : v = e2 := ite_eq_left_iff.mpr fun h ↦ absurd (h1 ▸ hremS) h
    rw [show x = v * u ^ i.val by rw [hvEq, ← h1, inv_mul_cancel_right]]
    exact Subgroup.mul_mem _ (Subgroup.subset_closure (by simp))
      (Subgroup.pow_mem _ (Subgroup.subset_closure (by simp)) _)

private lemma isXSubgroup_mp {H : Subgroup CounterexampleGroup}
    (hH : IsXSubgroup embedC4C2Class H) :
    (Nat.card H ≤ 4 ∨ (Nat.card H = 8 ∧ ∃ x ∈ H, x ^ 2 ≠ 1)) ∧
      ∃ a b : CounterexampleGroup, a * b = b * a ∧ H = Subgroup.closure {a, b} := by
  rw [isXSubgroup_embedC4C2Class_iff] at hH; obtain ⟨f, hf⟩ := hH
  refine ⟨?_, ?_⟩
  · have hle8 : Nat.card H ≤ 8 := card_targetGroup ▸ Nat.card_le_card_of_injective f hf
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp (isPGroup_counterexampleGroup.to_subgroup H)
    by_cases hk3 : k ≤ 2
    · left; have : 2 ^ k ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) hk3; omega
    · right
      have hk_eq : k = 3 := by
        by_contra h; have := Nat.pow_le_pow_right (show 1 ≤ 2 by norm_num) (show 4 ≤ k by omega)
        omega
      have hcard8 : Nat.card H = 8 := by rw [hk, hk_eq]; norm_num
      have : Fintype ↥H := Fintype.ofFinite ↥H
      have hcard_eq : Fintype.card ↥H = Fintype.card TargetGroup := by
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard8, card_targetGroup]
      obtain ⟨x, hx⟩ := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, hcard_eq⟩).2
        (Multiplicative.ofAdd (1 : ZMod 4), 1)
      refine ⟨hcard8, x.1, x.2, fun hsq ↦ ?_⟩
      have h1 : f (x ^ 2) = 1 := by rw [show x ^ 2 = 1 from Subtype.ext hsq, map_one]
      rw [map_pow, hx] at h1
      exact (by decide : (Multiplicative.ofAdd (1 : ZMod 4), (1 : Multiplicative (ZMod 2))) ^ 2 ≠ 1)
        h1
  · obtain ⟨_, _, ⟨a, rfl⟩, ⟨b, rfl⟩, hcl⟩ := targetGroup_subgroup_two_gen f.range
    refine ⟨a.1, b.1, congrArg Subtype.val
      (hf (show f (a * b) = f (b * a) by rw [map_mul, map_mul, mul_comm])),
      le_antisymm ?_ ((Subgroup.closure_le H).mpr (by rintro x (rfl | rfl); exacts [a.2, b.2]))⟩
    intro x hxH
    have hmap : (Subgroup.closure ({a, b} : Set ↥H)).map f = f.range := by
      rw [MonoidHom.map_closure, Set.image_pair, hcl]
    have hx_mem : (⟨x, hxH⟩ : ↥H) ∈ Subgroup.closure ({a, b} : Set ↥H) := by
      obtain ⟨y, hy, hfy⟩ := (SetLike.ext_iff.mp hmap (f ⟨x, hxH⟩)).mpr ⟨⟨x, hxH⟩, rfl⟩
      rwa [← hf hfy]
    exact (show (Subgroup.closure ({a, b} : Set ↥H)).map H.subtype = Subgroup.closure {a.1, b.1} by
      rw [MonoidHom.map_closure, Set.image_pair]; rfl) ▸ ⟨⟨x, hxH⟩, hx_mem, rfl⟩

/-! ### Bitmask Encoding and Exact Classification of `X`-Subgroups of `D_8 × C_4` -/

private def enc (g : CounterexampleGroup) : Fin 32 :=
  match g.1 with
  | DihedralGroup.r i =>
      ⟨i.val * 4 + (Multiplicative.toAdd g.2).val, by
        have := ZMod.val_lt i; have := ZMod.val_lt (Multiplicative.toAdd g.2); omega⟩
  | DihedralGroup.sr i =>
      ⟨16 + i.val * 4 + (Multiplicative.toAdd g.2).val, by
        have := ZMod.val_lt i; have := ZMod.val_lt (Multiplicative.toAdd g.2); omega⟩

private def dec (n : Fin 32) : CounterexampleGroup :=
  (if n.val / 16 = 0 then DihedralGroup.r ((n.val % 16) / 4 : ℕ)
   else DihedralGroup.sr ((n.val % 16) / 4 : ℕ),
   Multiplicative.ofAdd ((n.val % 4 : ℕ) : ZMod 4))

private lemma dec_enc (g : CounterexampleGroup) : dec (enc g) = g := by revert g; decide
private lemma enc_dec (n : Fin 32) : enc (dec n) = n := by revert n; decide

private def mul32 (a b : Fin 32) : Fin 32 :=
  let ta := a.val / 16; let ia := (a.val % 16) / 4; let tb := b.val / 16; let ib := (b.val % 16) / 4
  let c := (a.val % 4 + b.val % 4) % 4
  let i := if tb = 0 then (ia + ib) % 4 else (ib + 4 - ia) % 4
  ⟨(if ta = tb then 0 else 16) + i * 4 + c, by dsimp [i]; split_ifs <;> omega⟩

private def pow32 (a : Fin 32) : Fin 4 → Fin 32
  | ⟨0, _⟩ => 0 | ⟨1, _⟩ => a | ⟨2, _⟩ => mul32 a a | ⟨3, _⟩ => mul32 (mul32 a a) a

private lemma enc_mul (x y : CounterexampleGroup) : enc (x * y) = mul32 (enc x) (enc y) := by
  have h : ∀ a b : Fin 32, enc (dec a * dec b) = mul32 a b := by decide
  simpa only [dec_enc] using h (enc x) (enc y)

private lemma dec_mul32 (a b : Fin 32) : dec (mul32 a b) = dec a * dec b := by
  rw [← dec_enc (dec a * dec b), enc_mul, enc_dec, enc_dec]

private lemma enc_pow_dec (a : Fin 32) (i : Fin 4) : enc ((dec a) ^ i.val) = pow32 a i := by
  have h0 : enc (1 : CounterexampleGroup) = 0 := by decide
  fin_cases i <;> simp [pow32, pow_succ, enc_mul, enc_dec, h0]

private def dec8 (n : Fin 8) : TargetGroup :=
  (Multiplicative.ofAdd ((n.val / 2 : ℕ) : ZMod 4),
   Multiplicative.ofAdd ((n.val % 2 : ℕ) : ZMod 2))
private def mul8 (a b : Fin 8) : Fin 8 :=
  ⟨(((a.val / 2) + (b.val / 2)) % 4) * 2 + (((a.val % 2) + (b.val % 2)) % 2), by omega⟩
private def pow8 (a : Fin 8) : Fin 4 → Fin 8
  | ⟨0, _⟩ => 0 | ⟨1, _⟩ => a | ⟨2, _⟩ => mul8 a a | ⟨3, _⟩ => mul8 (mul8 a a) a
private lemma dec8_mul8 (a b : Fin 8) : dec8 (mul8 a b) = dec8 a * dec8 b := by revert a b; decide
private lemma dec8_pow8 (a : Fin 8) (i : Fin 4) : dec8 (pow8 a i) = (dec8 a) ^ i.val := by
  revert a i; decide
private lemma dec8_eq_one_iff (x : Fin 8) : dec8 x = 1 ↔ x = 0 := by revert x; decide

private def closureMask (a b : Fin 32) : ℕ :=
  (List.finRange 16).foldl (fun acc n ↦
    acc ||| (1 <<< (mul32 (pow32 a ⟨n.val / 4, by omega⟩) (pow32 b ⟨n.val % 4, by omega⟩)).val)) 0

private def nonInvMask : ℕ := 2863332090
private def popcount32 (m : ℕ) : ℕ := (List.range 32).countP (fun i ↦ m.testBit i)
private def isXAbelianMask (m : ℕ) : Bool :=
  let c := popcount32 m; c ≤ 4 || (c == 8 && (m &&& nonInvMask) != 0)
private def maskSub (m₁ m₂ : ℕ) : Bool := (m₁ &&& m₂) == m₁
private def conjR1 (i : Fin 32) : Fin 32 := mul32 (mul32 4 i) 12
private def conjSR0 (i : Fin 32) : Fin 32 := mul32 (mul32 16 i) 16
private def isNormalMask (m : ℕ) : Bool :=
  (List.finRange 32).all (fun i ↦
    !m.testBit i.val || (m.testBit (conjR1 i).val && m.testBit (conjSR0 i).val))
private def embedSpecOk (a b : Fin 32) (fa fb : Fin 8) : Bool :=
  (List.finRange 4).all (fun i ↦ (List.finRange 4).all (fun j ↦
    (mul32 (pow32 a i) (pow32 b j) == 0) == (mul8 (pow8 fa i) (pow8 fb j) == 0)))

private def allXSpecs : List (ℕ × Fin 32 × Fin 32 × Fin 8 × Fin 8) :=
  [ (1, 0, 0, 0, 0), (5, 0, 2, 0, 1), (15, 0, 1, 0, 2), (257, 0, 8, 0, 1),
    (1025, 0, 10, 0, 1), (1285, 2, 8, 1, 4), (2565, 0, 9, 0, 2), (3855, 1, 8, 2, 1),
    (4369, 0, 4, 0, 2), (9345, 0, 7, 0, 2), (16705, 0, 6, 0, 2), (21845, 2, 4, 1, 2),
    (33825, 0, 5, 0, 2), (42405, 2, 5, 1, 2), (65537, 0, 16, 0, 1), (262145, 0, 18, 0, 1),
    (327685, 2, 16, 1, 4), (655365, 0, 17, 0, 2), (983055, 1, 16, 2, 1),
    (1048577, 0, 20, 0, 1), (4194305, 0, 22, 0, 1), (5242885, 2, 20, 1, 4),
    (10485765, 0, 21, 0, 2), (15728655, 1, 20, 2, 1), (16777217, 0, 24, 0, 1),
    (16843009, 8, 16, 1, 4), (17040385, 10, 18, 1, 4), (67108865, 0, 26, 0, 1),
    (67175425, 10, 16, 1, 4), (67371265, 8, 18, 1, 4), (83886085, 2, 24, 1, 4),
    (84544005, 9, 17, 2, 3), (167772165, 0, 25, 0, 2), (168102405, 9, 16, 2, 1),
    (168428805, 8, 17, 1, 2), (251658255, 1, 24, 2, 1), (268435457, 0, 28, 0, 1),
    (269484289, 8, 20, 1, 4), (272630785, 10, 22, 1, 4), (1073741825, 0, 30, 0, 1),
    (1074791425, 10, 20, 1, 4), (1077936385, 8, 22, 1, 4), (1342177285, 2, 28, 1, 4),
    (1352665605, 9, 21, 2, 3), (2684354565, 0, 29, 0, 2), (2689600005, 9, 20, 2, 1),
    (2694841605, 8, 21, 1, 2), (4026531855, 1, 28, 2, 1) ]

private def allXMasks : List ℕ := allXSpecs.map (·.1)
private def isMaxXMask (m : ℕ) : Bool := allXMasks.all (fun k ↦ !maskSub m k || k == m)
private def isMaxNormalXMask (m : ℕ) : Bool :=
  isNormalMask m && allXMasks.all (fun k ↦ !(isNormalMask k && maskSub m k) || k == m)
private def countMask (m sz : ℕ) : ℕ :=
  (allXMasks.filter (fun k ↦ maskSub m k && popcount32 k == sz)).length

private noncomputable def maskOf (H : Subgroup CounterexampleGroup) : ℕ := by
  classical
  exact (List.finRange 32).foldl
    (fun acc i ↦ if decide (dec i ∈ H) then acc ||| (1 <<< i.val) else acc) 0

private lemma testBit_foldl_or {α : Type*} (l : List α) (f : α → ℕ) (p : α → Bool) (init k : ℕ) :
    (l.foldl (fun acc a ↦ if p a then acc ||| (1 <<< f a) else acc) init).testBit k =
      (init.testBit k || l.any (fun a ↦ p a && (f a == k))) := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.any_cons, ih]
    by_cases hp : p a = true
    · simp only [hp, ↓reduceIte, Bool.true_and, Nat.testBit_lor, Nat.testBit_shiftLeft]
      by_cases hk : f a ≤ k
      · simp only [hk, decide_true, Bool.true_and]
        have hbit : (1 : ℕ).testBit (k - f a) = (f a == k) := by
          cases h : k - f a with
          | zero => have hEq : f a = k := by omega
                    subst hEq; simp
          | succ d =>
            have h1 : (1 : ℕ).testBit (d + 1) = false := by rw [Nat.testBit_succ]; simp
            simp [h1, show f a ≠ k by omega]
        rw [hbit, Bool.or_assoc]
      · simp [hk, beq_false_of_ne (show f a ≠ k by omega)]
    · simp [hp]

private lemma testBit_maskOf (H : Subgroup CounterexampleGroup) (k : ℕ) :
    (maskOf H).testBit k = true ↔ ∃ hk : k < 32, dec ⟨k, hk⟩ ∈ H := by
  classical
  have h := testBit_foldl_or (List.finRange 32) (fun i : Fin 32 ↦ i.val)
    (fun i : Fin 32 ↦ decide (dec i ∈ H)) 0 k
  simp only [Nat.zero_testBit, Bool.false_or] at h
  change (List.foldl (fun acc i ↦ if decide (dec i ∈ H) then acc ||| 1 <<< i.val else acc) 0
    (List.finRange 32)).testBit k = true ↔ _
  rw [h, List.any_eq_true]
  refine ⟨fun ⟨i, _, hi⟩ ↦ ?_, fun ⟨hk, hm⟩ ↦ ⟨⟨k, hk⟩, List.mem_finRange _, by simp [hm]⟩⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hi
  exact ⟨hi.2 ▸ i.2, (Fin.ext hi.2.symm : (⟨k, hi.2 ▸ i.2⟩ : Fin 32) = i).symm ▸ hi.1⟩

private lemma maskOf_injective : Function.Injective maskOf := by
  intro H K hEq; ext x
  have h1 := testBit_maskOf H (enc x).val; rw [hEq] at h1
  have h2 := testBit_maskOf K (enc x).val
  have hx : dec ⟨(enc x).val, (enc x).2⟩ = x := dec_enc x
  exact ⟨fun h ↦ hx ▸ (h2.mp (h1.mpr ⟨(enc x).2, hx.symm ▸ h⟩)).2,
    fun h ↦ hx ▸ (h1.mp (h2.mpr ⟨(enc x).2, hx.symm ▸ h⟩)).2⟩

private lemma le_iff_maskSub (H K : Subgroup CounterexampleGroup) :
    H ≤ K ↔ maskSub (maskOf H) (maskOf K) = true := by
  simp only [maskSub, beq_iff_eq, Nat.eq_iff_testBit_eq, Nat.testBit_land]
  refine ⟨fun hle k ↦ ?_, fun h x hx ↦ ?_⟩
  · cases hm : (maskOf H).testBit k with
    | false => simp
    | true =>
      obtain ⟨hk, hmem⟩ := (testBit_maskOf H k).mp hm
      simp [(testBit_maskOf K k).mpr ⟨hk, hle hmem⟩]
  · have hbit := (testBit_maskOf H (enc x).val).mpr ⟨(enc x).2, by rwa [dec_enc]⟩
    have hland := h (enc x).val; rw [hbit, Bool.true_and] at hland
    have hmem := ((testBit_maskOf K (enc x).val).mp hland).2; rwa [dec_enc] at hmem

private lemma card_eq_popcount32 (H : Subgroup CounterexampleGroup) :
    Nat.card H = popcount32 (maskOf H) := by
  classical
  have h1 : Nat.card H = (Finset.univ.filter (fun i : Fin 32 ↦ dec i ∈ H)).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine Finset.card_bij (fun x _ ↦ enc x) (fun x hx ↦ by
        simpa [dec_enc] using (Finset.mem_filter.mp hx).2)
      (fun x _ y _ hxy ↦ by rw [← dec_enc x, ← dec_enc y, hxy])
      (fun i hi ↦ ⟨dec i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩,
        enc_dec i⟩)
  rw [h1, popcount32, List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  refine Finset.card_bij (fun i _ ↦ i.val)
    (fun i hi ↦ List.mem_toFinset.mpr (List.mem_filter.mpr
      ⟨List.mem_range.mpr i.2, (testBit_maskOf H i.val).mpr ⟨i.2, (Finset.mem_filter.mp hi).2⟩⟩))
    (fun _ _ _ _ hij ↦ Fin.ext hij) (fun k hk ↦ by
      simp only [List.mem_toFinset, List.mem_filter, List.mem_range] at hk
      exact ⟨⟨k, hk.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((testBit_maskOf H k).mp hk.2).2⟩,
        rfl⟩)

private lemma normal_iff_isNormalMask (H : Subgroup CounterexampleGroup) :
    H.Normal ↔ isNormalMask (maskOf H) = true := by
  have hconj1 : ∀ i : Fin 32, dec (conjR1 i) = dec 4 * dec i * (dec 4)⁻¹ := by decide
  have hconj2 : ∀ i : Fin 32, dec (conjSR0 i) = dec 16 * dec i * (dec 16)⁻¹ := by decide
  have hgen : ∀ g : CounterexampleGroup,
      ∃ t : Fin 2, ∃ i j : Fin 4, g = (dec 16) ^ t.val * (dec 4) ^ i.val * (dec 1) ^ j.val := by
    decide
  simp only [isNormalMask, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true]
  refine ⟨fun hN i _ ↦ ?_, fun h ↦ ?_⟩
  · by_cases hmem : (maskOf H).testBit i.val = true
    · obtain ⟨_, hi⟩ := (testBit_maskOf H i.val).mp hmem
      exact Or.inr ⟨(testBit_maskOf H (conjR1 i).val).mpr
          ⟨(conjR1 i).2, hconj1 i ▸ hN.conj_mem _ hi _⟩,
        (testBit_maskOf H (conjSR0 i).val).mpr ⟨(conjSR0 i).2, hconj2 i ▸ hN.conj_mem _ hi _⟩⟩
    · exact Or.inl (Bool.eq_false_iff.mpr hmem)
  · have hstep : ∀ g : CounterexampleGroup, (∀ x ∈ H, g * x * g⁻¹ ∈ H) →
        (∀ x ∈ H, g⁻¹ * x * g ∈ H) → g ∈ Subgroup.normalizer (H : Set CounterexampleGroup) :=
      fun g h1 h2 ↦ Subgroup.mem_normalizer_iff.mpr fun x ↦
        ⟨h1 x, fun hx ↦ by simpa [mul_assoc] using h2 _ hx⟩
    have hc : ∀ x ∈ H, dec 4 * x * (dec 4)⁻¹ ∈ H ∧ dec 16 * x * (dec 16)⁻¹ ∈ H := fun x hx ↦ by
      have hbit := (testBit_maskOf H (enc x).val).mpr ⟨(enc x).2, by rwa [dec_enc]⟩
      rcases h (enc x) (List.mem_finRange _) with h0 | ⟨h1, h2⟩
      · rw [hbit] at h0; cases h0
      · exact ⟨by have hm := ((testBit_maskOf H _).mp h1).2; rwa [hconj1, dec_enc] at hm,
          by have hm := ((testBit_maskOf H _).mp h2).2; rwa [hconj2, dec_enc] at hm⟩
    have h1_mem := hstep (dec 4) (fun x hx ↦ (hc x hx).1) fun x hx ↦
      (by decide : ∀ y : CounterexampleGroup, dec 4 * (dec 4 * (dec 4 * y * (dec 4)⁻¹) *
        (dec 4)⁻¹) * (dec 4)⁻¹ = (dec 4)⁻¹ * y * dec 4) x ▸ (hc _ (hc _ (hc x hx).1).1).1
    have h2_mem := hstep (dec 16) (fun x hx ↦ (hc x hx).2) fun x hx ↦
      (by decide : ∀ y : CounterexampleGroup,
        dec 16 * y * (dec 16)⁻¹ = (dec 16)⁻¹ * y * dec 16) x ▸ (hc x hx).2
    have h3_mem : dec 1 ∈ Subgroup.normalizer (H : Set CounterexampleGroup) :=
      Subgroup.mem_normalizer_iff.mpr fun x ↦ by
        rw [(by decide : ∀ y : CounterexampleGroup, dec 1 * y * (dec 1)⁻¹ = y) x]
    refine ⟨fun x hx g ↦ ?_⟩; obtain ⟨t, i, j, rfl⟩ := hgen g
    exact (Subgroup.mem_normalizer_iff.mp (Subgroup.mul_mem _ (Subgroup.mul_mem _
      (Subgroup.pow_mem _ h2_mem t.val) (Subgroup.pow_mem _ h1_mem i.val))
      (Subgroup.pow_mem _ h3_mem j.val)) x).mp hx

private lemma maskOf_closure_comm (a b : Fin 32) (hcomm : mul32 a b = mul32 b a) :
    maskOf (Subgroup.closure {dec a, dec b}) = closureMask a b := by
  have hab : dec a * dec b = dec b * dec a := by rw [← dec_mul32, ← dec_mul32, hcomm]
  have hmem_iff : ∀ x : CounterexampleGroup, x ∈ Subgroup.closure {dec a, dec b} ↔
      ∃ i j : Fin 4, x = (dec a) ^ i.val * (dec b) ^ j.val := fun x ↦ by
    rw [← range_prodZMod4Hom (dec a) (dec b) hab
      (pow_four_counterexample _) (pow_four_counterexample _)]
    exact ⟨fun ⟨⟨p1, p2⟩, h⟩ ↦ ⟨⟨_, ZMod.val_lt _⟩, ⟨_, ZMod.val_lt _⟩, h.symm⟩,
      fun ⟨i, j, h⟩ ↦ ⟨(Multiplicative.ofAdd (i.val : ZMod 4),
        Multiplicative.ofAdd (j.val : ZMod 4)), by
        simpa [prodZMod4Hom, ZMod.val_natCast_of_lt i.2, ZMod.val_natCast_of_lt j.2] using h.symm⟩⟩
  have htest_closure : ∀ k : ℕ, (closureMask a b).testBit k = true ↔
      ∃ i j : Fin 4, (mul32 (pow32 a i) (pow32 b j)).val = k := fun k ↦ by
    have h := testBit_foldl_or (List.finRange 16)
      (fun n : Fin 16 ↦ (mul32 (pow32 a ⟨n.val / 4, by omega⟩) (pow32 b ⟨n.val % 4, by omega⟩)).val)
      (fun _ ↦ true) 0 k
    simp only [Nat.zero_testBit, Bool.false_or, Bool.true_and, ↓reduceIte] at h
    rw [closureMask, h, List.any_eq_true]
    refine ⟨fun ⟨n, _, hn⟩ ↦ ⟨⟨n.val / 4, by omega⟩, ⟨n.val % 4, by omega⟩, beq_iff_eq.mp hn⟩,
      fun ⟨i, j, hij⟩ ↦ ⟨⟨i.val * 4 + j.val, by omega⟩, List.mem_finRange _, beq_iff_eq.mpr ?_⟩⟩
    have hi : (i.val * 4 + j.val) / 4 = i.val := by omega
    have hj : (i.val * 4 + j.val) % 4 = j.val := by omega
    simpa only [hi, hj] using hij
  apply Nat.eq_of_testBit_eq; intro k; apply Bool.eq_iff_iff.mpr
  rw [testBit_maskOf, htest_closure]
  refine ⟨fun ⟨hk, hmem⟩ ↦ ?_, fun ⟨i, j, hEq⟩ ↦ ?_⟩
  · obtain ⟨i, j, hEq⟩ := (hmem_iff _).mp hmem
    have h1 : enc (dec ⟨k, hk⟩) = mul32 (pow32 a i) (pow32 b j) := by
      rw [hEq, enc_mul, enc_pow_dec, enc_pow_dec]
    rw [enc_dec] at h1; exact ⟨i, j, (congrArg Fin.val h1).symm⟩
  · subst hEq
    refine ⟨(mul32 (pow32 a i) (pow32 b j)).2, (hmem_iff _).mpr ⟨i, j, ?_⟩⟩
    rw [← enc_pow_dec a i, ← enc_pow_dec b j, ← enc_mul, dec_enc]

private lemma isXSubgroup_of_embedSpec {a b : Fin 32} {fa fb : Fin 8}
    (hcomm : mul32 a b = mul32 b a) (hspec : embedSpecOk a b fa fb = true) :
    IsXSubgroup embedC4C2Class (Subgroup.closure {dec a, dec b}) := by
  classical
  rw [isXSubgroup_embedC4C2Class_iff]
  have hab : dec a * dec b = dec b * dec a := by rw [← dec_mul32, ← dec_mul32, hcomm]
  let φ := prodZMod4Hom (dec a) (dec b) hab (pow_four_counterexample _) (pow_four_counterexample _)
  let ψ := prodZMod4Hom (dec8 fa) (dec8 fb) (mul_comm _ _) (pow_four_target _) (pow_four_target _)
  have hker : ∀ p, φ p = 1 ↔ ψ p = 1 := by
    rintro ⟨p1, p2⟩
    let i : Fin 4 := ⟨(Multiplicative.toAdd p1).val, ZMod.val_lt _⟩
    let j : Fin 4 := ⟨(Multiplicative.toAdd p2).val, ZMod.val_lt _⟩
    have h1 : enc (φ (p1, p2)) = mul32 (pow32 a i) (pow32 b j) := by
      change enc (dec a ^ i.val * dec b ^ j.val) = _; rw [enc_mul, enc_pow_dec, enc_pow_dec]
    have h2 : ψ (p1, p2) = dec8 (mul8 (pow8 fa i) (pow8 fb j)) := by
      change dec8 fa ^ i.val * dec8 fb ^ j.val = _; rw [dec8_mul8, dec8_pow8, dec8_pow8]
    have h0 : enc (1 : CounterexampleGroup) = 0 := by decide
    have hcheck := beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp hspec i
      (List.mem_finRange i)) j (List.mem_finRange j))
    have hphi1 : φ (p1, p2) = 1 ↔ mul32 (pow32 a i) (pow32 b j) = 0 :=
      ⟨fun h ↦ by rw [← h1, h, h0], fun h ↦ by rw [← dec_enc (φ (p1, p2)), h1, h, ← h0, dec_enc]⟩
    rw [hphi1, h2, dec8_eq_one_iff, ← beq_iff_eq, hcheck, beq_iff_eq]
  have heq_iff : ∀ p q, φ p = φ q ↔ ψ p = ψ q := fun p q ↦ by
    rw [← mul_inv_eq_one, ← map_inv, ← map_mul, hker, map_mul, map_inv, mul_inv_eq_one]
  have hmem : ∀ x : ↥(Subgroup.closure {dec a, dec b}), ∃ p, φ p = x.1 := fun x ↦
    (SetLike.ext_iff.mp (range_prodZMod4Hom (dec a) (dec b) hab
      (pow_four_counterexample _) (pow_four_counterexample _)) x.1).mpr x.2
  let f : ↥(Subgroup.closure {dec a, dec b}) →* TargetGroup :=
    { toFun := fun x ↦ ψ (Classical.choose (hmem x))
      map_one' := by
        rw [(heq_iff (Classical.choose (hmem 1)) 1).mp
          (by rw [Classical.choose_spec (hmem 1), map_one]; rfl), map_one]
      map_mul' := fun x y ↦ by
        rw [(heq_iff (Classical.choose (hmem (x * y)))
          (Classical.choose (hmem x) * Classical.choose (hmem y))).mp
          (by rw [map_mul, Classical.choose_spec (hmem (x * y)),
            Classical.choose_spec (hmem x), Classical.choose_spec (hmem y)]; rfl), map_mul] }
  exact ⟨f, fun x y hxy ↦ Subtype.ext (by
    have := (heq_iff (Classical.choose (hmem x)) (Classical.choose (hmem y))).mpr hxy
    rwa [Classical.choose_spec (hmem x), Classical.choose_spec (hmem y)] at this)⟩

private lemma testBit_nonInvMask (i : Fin 32) :
    nonInvMask.testBit i.val = decide (dec i ^ 2 ≠ 1) := by revert i; decide

private lemma isXAbelianMask_of_isXSubgroup {H : Subgroup CounterexampleGroup}
    (hH : IsXSubgroup embedC4C2Class H) : isXAbelianMask (maskOf H) = true := by
  have hland : ((maskOf H &&& nonInvMask) != 0) = true ↔ ∃ x ∈ H, x ^ 2 ≠ 1 := by
    rw [bne_iff_ne, ne_eq, Nat.eq_iff_testBit_eq]; push Not
    simp only [Nat.testBit_land, Nat.zero_testBit, Bool.and_eq_true, ne_eq, Bool.not_eq_false]
    refine ⟨fun ⟨k, h1, h2⟩ ↦ ?_, fun ⟨x, hxH, hxsq⟩ ↦ ?_⟩
    · obtain ⟨hlt, hmem⟩ := (testBit_maskOf H k).mp h1
      have hsq := testBit_nonInvMask ⟨k, hlt⟩; rw [h2] at hsq
      exact ⟨dec ⟨k, hlt⟩, hmem, of_decide_eq_true hsq.symm⟩
    · refine ⟨(enc x).val, (testBit_maskOf H (enc x).val).mpr ⟨(enc x).2, by rwa [dec_enc]⟩, ?_⟩
      rw [testBit_nonInvMask, dec_enc]; exact decide_eq_true hxsq
  simp only [isXAbelianMask, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq,
    ← card_eq_popcount32, hland]
  exact (isXSubgroup_mp hH).1

private lemma allXSpecs_valid :
    allXSpecs.all (fun s ↦ mul32 s.2.1 s.2.2.1 == mul32 s.2.2.1 s.2.1 &&
      closureMask s.2.1 s.2.2.1 == s.1 &&
      embedSpecOk s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2) = true := by decide

private lemma allXMasks_nodup : allXMasks.Nodup := by decide

private lemma all_comm_x_in_allXMasks :
    (List.finRange 32).all (fun a ↦ (List.finRange 32).all (fun b ↦
      if a.val ≤ b.val && mul32 a b == mul32 b a && isXAbelianMask (closureMask a b)
      then allXMasks.any (· == closureMask a b) else true)) = true := by decide

private lemma mem_allXMasks_iff (m : ℕ) :
    m ∈ allXMasks ↔ ∃ H : Subgroup CounterexampleGroup,
      IsXSubgroup embedC4C2Class H ∧ maskOf H = m := by
  refine ⟨fun hm ↦ ?_, fun ⟨H, hHX, hEq⟩ ↦ ?_⟩
  · obtain ⟨⟨m', a, b, fa, fb⟩, hmem, rfl⟩ := List.mem_map.mp hm
    have hv := List.all_eq_true.mp allXSpecs_valid ⟨m', a, b, fa, fb⟩ hmem
    simp only [Bool.and_eq_true, beq_iff_eq] at hv
    exact ⟨Subgroup.closure {dec a, dec b},
      isXSubgroup_of_embedSpec hv.1.1 hv.2, (maskOf_closure_comm a b hv.1.1).trans hv.1.2⟩
  · subst hEq; obtain ⟨_, a0, b0, hab, hcl⟩ := isXSubgroup_mp hHX
    have hpair : ∃ a b : Fin 32, a.val ≤ b.val ∧ mul32 a b = mul32 b a ∧
        H = Subgroup.closure {dec a, dec b} := by
      by_cases hle : (enc a0).val ≤ (enc b0).val
      · exact ⟨enc a0, enc b0, hle, by rw [← enc_mul, ← enc_mul, hab], by rwa [dec_enc, dec_enc]⟩
      · exact ⟨enc b0, enc a0, by omega, by rw [← enc_mul, ← enc_mul, hab],
          by rw [dec_enc, dec_enc, Set.pair_comm]; exact hcl⟩
    obtain ⟨a, b, hle, hcomm, hEq⟩ := hpair
    have hmask : maskOf H = closureMask a b := hEq ▸ maskOf_closure_comm a b hcomm
    have hcheck := List.all_eq_true.mp (List.all_eq_true.mp all_comm_x_in_allXMasks a
      (List.mem_finRange a)) b (List.mem_finRange b)
    simp only [hle, decide_true, hcomm, beq_self_eq_true, hmask ▸ isXAbelianMask_of_isXSubgroup hHX,
      Bool.and_self, ↓reduceIte, List.any_eq_true, beq_iff_eq] at hcheck
    obtain ⟨m', hm', hmEq⟩ := hcheck; rwa [hmask, ← hmEq]

private lemma isMaxXSubgroup_iff_mask {H : Subgroup CounterexampleGroup}
    (hHX : IsXSubgroup embedC4C2Class H) :
    IsMaximalXSubgroup embedC4C2Class H ↔ isMaxXMask (maskOf H) = true := by
  rw [isMaximalXSubgroup_iff]
  simp only [hHX, true_and, isMaxXMask, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', beq_iff_eq]
  refine ⟨fun hmax k hk ↦ ?_, fun hmax K hKX hle ↦ ?_⟩
  · by_cases hsub : maskSub (maskOf H) k = true
    · obtain ⟨K, hKX, rfl⟩ := (mem_allXMasks_iff k).mp hk
      exact Or.inr (congrArg maskOf (hmax K hKX ((le_iff_maskSub H K).mpr hsub)))
    · exact Or.inl (Bool.eq_false_iff.mpr hsub)
  · rcases hmax (maskOf K) ((mem_allXMasks_iff _).mpr ⟨K, hKX, rfl⟩) with h0 | hEq
    · rw [(le_iff_maskSub H K).mp hle] at h0; cases h0
    · exact maskOf_injective hEq

private lemma isMaxNormalXSubgroup_iff_mask {H : Subgroup CounterexampleGroup}
    (hHX : IsXSubgroup embedC4C2Class H) :
    IsMaximalNormalXSubgroup embedC4C2Class H ↔ isMaxNormalXMask (maskOf H) = true := by
  rw [isMaximalNormalXSubgroup_iff, normal_iff_isNormalMask]
  simp only [hHX, true_and, isMaxNormalXMask, Bool.and_eq_true, List.all_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, beq_iff_eq]
  refine ⟨fun ⟨hN, hmax⟩ ↦ ⟨hN, fun k hk ↦ ?_⟩, fun ⟨hN, hmax⟩ ↦ ⟨hN, fun K hKN hKX hle ↦ ?_⟩⟩
  · by_cases hNk : isNormalMask k = true
    · by_cases hsub : maskSub (maskOf H) k = true
      · obtain ⟨K, hKX, rfl⟩ := (mem_allXMasks_iff k).mp hk
        exact Or.inr (congrArg maskOf (hmax K ((normal_iff_isNormalMask K).mpr hNk) hKX
          ((le_iff_maskSub H K).mpr hsub)))
      · exact Or.inl (Or.inr (Bool.eq_false_iff.mpr hsub))
    · exact Or.inl (Or.inl (Bool.eq_false_iff.mpr hNk))
  · rcases hmax (maskOf K) ((mem_allXMasks_iff _).mpr ⟨K, hKX, rfl⟩) with (h0 | h0) | hEq
    · rw [(normal_iff_isNormalMask K).mp hKN] at h0; cases h0
    · rw [(le_iff_maskSub H K).mp hle] at h0; cases h0
    · exact maskOf_injective hEq

private lemma cCount_eq_countMask (H : Subgroup CounterexampleGroup) (k : ℕ) :
    cCount embedC4C2Class 2 k H = countMask (maskOf H) (2 ^ k) := by
  classical
  rw [cCount_def, countMask]
  let S := allXMasks.filter (fun m ↦ maskSub (maskOf H) m && (popcount32 m == 2 ^ k))
  change Nat.card _ = S.length
  rw [← List.toFinset_card_of_nodup (allXMasks_nodup.filter _), ← Fintype.card_coe,
    ← Nat.card_eq_fintype_card]
  have hmem_S : ∀ m : ℕ, m ∈ S.toFinset ↔
      m ∈ allXMasks ∧ maskSub (maskOf H) m = true ∧ popcount32 m = 2 ^ k := fun m ↦ by simp [S]
  have hinv_ex : ∀ m : S.toFinset, ∃ K : Subgroup CounterexampleGroup,
      (H ≤ K ∧ IsXSubgroup embedC4C2Class K ∧ Nat.card K = 2 ^ k) ∧ maskOf K = m.1 := by
    rintro ⟨m, hm⟩; obtain ⟨hmX, hsub, hpop⟩ := (hmem_S m).mp hm
    obtain ⟨K, hKX, rfl⟩ := (mem_allXMasks_iff m).mp hmX
    exact ⟨K, ⟨(le_iff_maskSub H K).mpr hsub, hKX, (card_eq_popcount32 K).trans hpop⟩, rfl⟩
  exact Nat.card_congr
    { toFun := fun ⟨K, hle, hKX, hcard⟩ ↦
        ⟨maskOf K, (hmem_S _).mpr ⟨(mem_allXMasks_iff _).mpr ⟨K, hKX, rfl⟩,
          (le_iff_maskSub H K).mp hle, (card_eq_popcount32 K).symm.trans hcard⟩⟩
      invFun := fun m ↦ ⟨Classical.choose (hinv_ex m), (Classical.choose_spec (hinv_ex m)).1⟩
      left_inv := fun _ ↦ Subtype.ext (maskOf_injective (Classical.choose_spec (hinv_ex _)).2)
      right_inv := fun m ↦ Subtype.ext (Classical.choose_spec (hinv_ex m)).2 }

private lemma condB1_masks_check :
    allXMasks.all (fun m ↦ !isMaxNormalXMask m || isMaxXMask m) = true := by decide

/-- Condition (1) holds for `(D_8 × C_4, embedC4C2Class)`. -/
theorem counterexample_condB1 : CondB1 embedC4C2Class CounterexampleGroup := by
  rw [condB1_iff]; intro H hHmax; have hHX := hHmax.isXSubgroup
  rw [isMaxXSubgroup_iff_mask hHX]
  simpa [(isMaxNormalXSubgroup_iff_mask hHX).mp hHmax] using
    List.all_eq_true.mp condB1_masks_check (maskOf H) ((mem_allXMasks_iff _).mpr ⟨H, hHX, rfl⟩)

private lemma condB2_masks_check :
    allXMasks.all (fun m ↦ !isNormalMask m || ([0, 1, 2, 3].all (fun k ↦
      !(popcount32 m ≤ 2 ^ k && allXMasks.all (fun m' ↦
        !(maskSub m m' && isMaxNormalXMask m') || 2 ^ k ≤ popcount32 m')) ||
      countMask m (2 ^ k) % 2 == 1))) = true := by decide

/-- Condition (2) holds for `(D_8 × C_4, 2, embedC4C2Class)`. -/
theorem counterexample_condB2 : CondB2 embedC4C2Class 2 CounterexampleGroup := by
  rw [condB2_iff]; intro H hHN hHX k hle1 hle2
  have hk_le : k ≤ 3 := by
    have hnsup_le : nsupX embedC4C2Class H ≤ 8 := by
      obtain ⟨M, _, hMmax, hMcard⟩ := exists_maximalNormal_card_eq_nsupX embedC4C2Class hHN hHX
      rw [← hMcard]; rcases (isXSubgroup_mp hMmax.isXSubgroup).1 with h4 | ⟨h8, _⟩ <;> omega
    by_contra h; have := Nat.pow_le_pow_right (show 1 ≤ 2 by norm_num) (show 4 ≤ k by omega); omega
  have hcheck := List.all_eq_true.mp condB2_masks_check (maskOf H)
    ((mem_allXMasks_iff _).mpr ⟨H, hHX, rfl⟩)
  simp only [(normal_iff_isNormalMask H).mp hHN, Bool.not_true, Bool.false_or,
    List.all_eq_true] at hcheck
  have hkcheck := hcheck k (by interval_cases k <;> simp)
  have hall_nsup : allXMasks.all (fun m' ↦
      !(maskSub (maskOf H) m' && isMaxNormalXMask m') || 2 ^ k ≤ popcount32 m') = true := by
    rw [List.all_eq_true]; intro m' hm'
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_true_eq]
    by_cases hsub : maskSub (maskOf H) m' = true
    · by_cases hmax : isMaxNormalXMask m' = true
      · obtain ⟨K, hKX, rfl⟩ := (mem_allXMasks_iff m').mp hm'
        rw [← card_eq_popcount32]
        exact Or.inr (hle2.trans (nsupX_le_of_maximalNormal embedC4C2Class
          ((le_iff_maskSub H K).mpr hsub) ((isMaxNormalXSubgroup_iff_mask hKX).mpr hmax)))
      · exact Or.inl (Or.inr (Bool.eq_false_iff.mpr hmax))
    · exact Or.inl (Or.inl (Bool.eq_false_iff.mpr hsub))
  rw [card_eq_popcount32 H] at hle1
  simp only [hle1, hall_nsup, decide_true, Bool.and_self, Bool.not_true, Bool.false_or,
    beq_iff_eq] at hkcheck
  rw [cCount_eq_countMask, Nat.ModEq, hkcheck]

/-- Condition (A) fails for `(D_8 × C_4, 2, embedC4C2Class)`: the `X`-subgroup
`⟨(sr 0, 1), (1, ofAdd 2)⟩` of order `4` has `aCount = 2`, which is nonzero and even. -/
theorem counterexample_not_condA : ¬ CondA embedC4C2Class 2 CounterexampleGroup := by
  rw [condA_iff]; intro hA
  let H : Subgroup CounterexampleGroup := Subgroup.closure {dec 2, dec 16}
  have hmask : maskOf H = 327685 := (maskOf_closure_comm 2 16 (by decide)).trans (by decide)
  have hHX : IsXSubgroup embedC4C2Class H := by
    obtain ⟨H', hH'X, hH'mask⟩ := (mem_allXMasks_iff 327685).mp (by decide)
    rwa [maskOf_injective (hmask.trans hH'mask.symm)]
  have hcard : Nat.card H = 2 ^ 2 := by rw [card_eq_popcount32 H, hmask]; decide
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have ha : aCount embedC4C2Class 2 H = 2 := by
    rw [remark_3_aCount_eq_cCount_succ embedC4C2Class hcard, cCount_eq_countMask, hmask]; decide
  have hmod := hA H hHX (by omega); rw [ha] at hmod
  exact (by decide : ¬ (2 ≡ 1 [MOD 2])) hmod

/-- Disproof of the converse implication `(1) ∧ (2) → (A)` on finite `p`-groups. -/
theorem theorem_II_converse_disproof :
    ∃ (G : Type) (_ : Group G) (_ : Finite G) (p : ℕ) (_ : Fact p.Prime)
      (X : FiniteGroupClass.{0}) (_ : IsSubgroupClosed X),
      IsPGroup p G ∧ CondB1 X G ∧ CondB2 X p G ∧ ¬ CondA X p G :=
  ⟨CounterexampleGroup, inferInstance, inferInstance, 2, ⟨Nat.prime_two⟩, embedC4C2Class,
    inferInstance, isPGroup_counterexampleGroup, counterexample_condB1, counterexample_condB2,
    counterexample_not_condA⟩

/-- Disproof of the biconditional equivalence `(A) ↔ (1) ∧ (2)` on finite `p`-groups. -/
theorem theorem_II_iff_disproof :
    ¬ (∀ (G : Type) [Group G] [Finite G] (p : ℕ) [Fact p.Prime] (X : FiniteGroupClass.{0})
      [IsSubgroupClosed X],
      IsPGroup p G → (CondA X p G ↔ CondB1 X G ∧ CondB2 X p G)) := fun h ↦ by
  obtain ⟨G, _, _, p, _, X, _, hP, h1, h2, hnotA⟩ := theorem_II_converse_disproof
  exact hnotA ((h G p X hP).mpr ⟨h1, h2⟩)

/-! ### Part 2: Refutation of the `p = 2` Elementary Abelian Claim on `DihedralGroup 4` -/

private def d8Sub (p : DihedralGroup 4 → Bool) (h1 : p 1 = true)
    (hmul : ∀ a b, p a = true → p b = true → p (a * b) = true)
    (hinv : ∀ a, p a = true → p a⁻¹ = true) : Subgroup (DihedralGroup 4) where
  carrier := {x | p x = true}; one_mem' := h1
  mul_mem' {a b} := hmul a b; inv_mem' {a} := hinv a

private def pV0 : DihedralGroup 4 → Bool
  | .r i => i == 0 || i == 2 | .sr i => i == 0 || i == 2
private def pV1 : DihedralGroup 4 → Bool
  | .r i => i == 0 || i == 2 | .sr i => i == 1 || i == 3
private def pZ : DihedralGroup 4 → Bool
  | .r i => i == 0 || i == 2 | .sr _ => false

private def d8V0 : Subgroup (DihedralGroup 4) := d8Sub pV0 (by decide) (by decide) (by decide)
private def d8V1 : Subgroup (DihedralGroup 4) := d8Sub pV1 (by decide) (by decide) (by decide)
private def d8Z : Subgroup (DihedralGroup 4) := d8Sub pZ (by decide) (by decide) (by decide)

private lemma d8Sub_isX {p : DihedralGroup 4 → Bool} {h1 hmul hinv}
    (hc : ∀ a b, p a = true → p b = true → a * b = b * a)
    (hs : ∀ a, p a = true → a ^ 2 = 1) : IsXSubgroup (elemAbelianClass 2) (d8Sub p h1 hmul hinv) :=
  (isXSubgroup_elemAbelianClass_iff 2 _).mpr ((Subgroup.isElemAbelian_iff).mpr
    ⟨⟨⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ Subtype.ext (hc x y hx hy)⟩⟩, hs⟩)

private lemma card_d8Sub {p : DihedralGroup 4 → Bool} {h1 hmul hinv} {n : ℕ}
    (hc : (Finset.univ.filter (fun x : DihedralGroup 4 ↦ p x = true)).card = n) :
    Nat.card (d8Sub p h1 hmul hinv) = n := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; simpa [d8Sub] using hc

private lemma d8V0_isX : IsXSubgroup (elemAbelianClass 2) d8V0 := d8Sub_isX (by decide) (by decide)
private lemma d8V1_isX : IsXSubgroup (elemAbelianClass 2) d8V1 := d8Sub_isX (by decide) (by decide)
private lemma d8Z_isX : IsXSubgroup (elemAbelianClass 2) d8Z := d8Sub_isX (by decide) (by decide)
private lemma d8V0_normal : d8V0.Normal := ⟨fun n hn g ↦ (by decide :
  ∀ n g, pV0 n = true → pV0 (g * n * g⁻¹) = true) n g hn⟩
private lemma d8V1_normal : d8V1.Normal := ⟨fun n hn g ↦ (by decide :
  ∀ n g, pV1 n = true → pV1 (g * n * g⁻¹) = true) n g hn⟩
private lemma card_d8V0 : Nat.card d8V0 = 4 := card_d8Sub (by decide)
private lemma card_d8V1 : Nat.card d8V1 = 4 := card_d8Sub (by decide)
private lemma card_d8Z : Nat.card d8Z = 2 := card_d8Sub (by decide)

private lemma d8V0_ne_d8V1 : d8V0 ≠ d8V1 := fun h ↦ by
  have h0 : DihedralGroup.sr 0 ∈ d8V0 := (by decide : pV0 (DihedralGroup.sr 0) = true)
  rw [h] at h0; exact (by decide : pV1 (DihedralGroup.sr 0) ≠ true) h0

private lemma d8_ea2_subset (K : Subgroup (DihedralGroup 4))
    (hK : IsXSubgroup (elemAbelianClass 2) K) : K ≤ d8V0 ∨ K ≤ d8V1 := by
  rw [isXSubgroup_elemAbelianClass_iff, Subgroup.isElemAbelian_iff] at hK
  have hinv_mem : ∀ x : DihedralGroup 4, x ^ 2 = 1 → pV0 x = true ∨ pV1 x = true := by decide
  have hmix : ∀ x y : DihedralGroup 4, (pV0 x = true ∧ pV1 x = false) →
      (pV1 y = true ∧ pV0 y = false) → (x * y) ^ 2 ≠ 1 := by decide
  by_cases h0 : ∃ x ∈ K, pV0 x = true ∧ pV1 x = false
  · obtain ⟨x, hxK, hx0, hx1⟩ := h0
    refine Or.inl fun y hyK ↦ (hinv_mem y (hK.2 y hyK)).elim id fun hy1 ↦ ?_
    by_contra hy0
    exact hmix x y ⟨hx0, hx1⟩ ⟨hy1, Bool.eq_false_iff.mpr hy0⟩ (hK.2 _ (K.mul_mem hxK hyK))
  · push Not at h0
    refine Or.inr fun y hyK ↦ (hinv_mem y (hK.2 y hyK)).elim (fun hy0 ↦ ?_) id
    by_contra hy1; exact h0 y hyK hy0 (Bool.eq_false_iff.mpr hy1)

private lemma d8_ea2_card_four_eq (K : Subgroup (DihedralGroup 4))
    (hK : IsXSubgroup (elemAbelianClass 2) K) (hcard : Nat.card K = 4) :
    K = d8V0 ∨ K = d8V1 := (d8_ea2_subset K hK).imp
  (fun h ↦ Subgroup.eq_of_le_of_card_ge h (by rw [hcard, card_d8V0]))
  (fun h ↦ Subgroup.eq_of_le_of_card_ge h (by rw [hcard, card_d8V1]))

/-- In `D_8`, the minimum order of a maximal normal elementary abelian `2`-subgroup is `4`. -/
theorem dihedralGroup_four_elemAbelian_nsup_bot :
    nsupX (elemAbelianClass 2) (⊥ : Subgroup (DihedralGroup 4)) = 4 := by
  have hmaxV0 : IsMaximalNormalXSubgroup (elemAbelianClass 2) d8V0 := by
    rw [isMaximalNormalXSubgroup_iff]
    refine ⟨d8V0_normal, d8V0_isX, fun K _ hKX hle ↦ (d8_ea2_subset K hKX).elim
      (fun h0 ↦ le_antisymm h0 hle) fun h1 ↦ absurd
        (h1 (hle (by decide : pV0 (DihedralGroup.sr 0) = true)))
        (by decide : pV1 (DihedralGroup.sr 0) ≠ true)⟩
  apply le_antisymm
    ((nsupX_le_of_maximalNormal (elemAbelianClass 2) bot_le hmaxV0).trans_eq card_d8V0)
  obtain ⟨M, _, hMmax, hMcard⟩ := exists_maximalNormal_card_eq_nsupX (elemAbelianClass 2)
    (Subgroup.normal_bot : (⊥ : Subgroup (DihedralGroup 4)).Normal)
    ((isXSubgroup_elemAbelianClass_iff 2 _).mpr (Subgroup.isElemAbelian_bot 2 (DihedralGroup 4)))
  rw [← hMcard]
  rcases d8_ea2_subset M hMmax.isXSubgroup with hle | hle
  · rw [← hMmax.eq_of_le d8V0_normal d8V0_isX hle, card_d8V0]
  · rw [← hMmax.eq_of_le d8V1_normal d8V1_isX hle, card_d8V1]

/-- In `D_8`, there are exactly `2` elementary abelian `2`-subgroups of order `2 ^ 2 = 4`. -/
theorem dihedralGroup_four_elemAbelian_cCount_two :
    cCount (elemAbelianClass 2) 2 2 (⊥ : Subgroup (DihedralGroup 4)) = 2 := by
  rw [cCount_def]
  have hset : {K : Subgroup (DihedralGroup 4) | (⊥ : Subgroup (DihedralGroup 4)) ≤ K ∧
      IsXSubgroup (elemAbelianClass 2) K ∧ Nat.card K = 2 ^ 2} = ({d8V0, d8V1} : Set _) := by
    ext K; simp only [Set.mem_ofPred_eq, bot_le, true_and, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    exact ⟨fun ⟨hKX, hcard⟩ ↦ d8_ea2_card_four_eq K hKX hcard, fun h ↦ by
      rcases h with rfl | rfl; exacts [⟨d8V0_isX, card_d8V0⟩, ⟨d8V1_isX, card_d8V1⟩]⟩
  rw [hset, Nat.card_coe_set_eq, Set.ncard_pair d8V0_ne_d8V1]

/-- Elementary abelian `2`-subgroups of `D_8` fail the second congruence condition. -/
theorem elemAbelian_two_fails_theorem_II_cond2 :
    ¬ CondB2 (elemAbelianClass 2) 2 (DihedralGroup 4) := by
  rw [condB2_iff]; intro hB2
  have hmod := hB2 ⊥ Subgroup.normal_bot
    ((isXSubgroup_elemAbelianClass_iff 2 _).mpr (Subgroup.isElemAbelian_bot 2 (DihedralGroup 4))) 2
    (by simp) (by rw [dihedralGroup_four_elemAbelian_nsup_bot]; norm_num)
  rw [dihedralGroup_four_elemAbelian_cCount_two] at hmod; exact (by decide : ¬ (2 ≡ 1 [MOD 2])) hmod

/-- Elementary abelian `2`-subgroups of `D_8` fail Condition (A): for `Z(D_8) = ⟨r^2⟩` of order `2`,
there are `2` elementary abelian `2`-subgroups of order `4` containing it. -/
theorem elemAbelian_two_fails_theorem_I_condA :
    ¬ CondA (elemAbelianClass 2) 2 (DihedralGroup 4) := by
  rw [condA_iff]; intro hA
  have hZV0 : d8Z < d8V0 := lt_of_le_of_ne (by decide : ∀ x, pZ x = true → pV0 x = true) fun h ↦ by
    have h0 : DihedralGroup.sr 0 ∈ d8V0 := (by decide : pV0 _ = true)
    rw [← h] at h0; exact (by decide : pZ (DihedralGroup.sr 0) ≠ true) h0
  have hZV1 : d8Z < d8V1 := lt_of_le_of_ne (by decide : ∀ x, pZ x = true → pV1 x = true) fun h ↦ by
    have h1 : DihedralGroup.sr 1 ∈ d8V1 := (by decide : pV1 _ = true)
    rw [← h] at h1; exact (by decide : pZ (DihedralGroup.sr 1) ≠ true) h1
  have ha : aCount (elemAbelianClass 2) 2 d8Z = 2 := by
    rw [aCount_def, card_d8Z]
    have hset : {K : Subgroup (DihedralGroup 4) | d8Z < K ∧ IsXSubgroup (elemAbelianClass 2) K ∧
        Nat.card K = 2 * 2} = ({d8V0, d8V1} : Set _) := by
      ext K; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, hKX, hcard⟩ ↦ d8_ea2_card_four_eq K hKX hcard, fun h ↦ by
        rcases h with rfl | rfl; exacts [⟨hZV0, d8V0_isX, card_d8V0⟩, ⟨hZV1, d8V1_isX, card_d8V1⟩]⟩
    rw [hset, Nat.card_coe_set_eq, Set.ncard_pair d8V0_ne_d8V1]
  have hmod := hA d8Z d8Z_isX (by omega); rw [ha] at hmod
  exact (by decide : ¬ (2 ≡ 1 [MOD 2])) hmod

end Papers.arxiv_2201_07504
