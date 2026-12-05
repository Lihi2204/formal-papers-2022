module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexander Kozachinskiy, "Energy Games over Totally Ordered Groups", arXiv:2205.04508,
https://arxiv.org/abs/2205.04508. Original paper copyright (c) 2022 Alexander Kozachinskiy,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import PaperLib.Combinatorics.Ramsey.InfiniteRamsey
public import PaperLib.GroupTheory.LimitGroup.Magnus
public import Papers.arxiv_2205_04508.EnergyConditions

import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Refutation of Kopczyński's Conjecture via Energy Conditions over `FreeGroup (Fin 2)`

This module formalizes Section 1 (`Conjecture 1`, ) and Section 5
(, including both Additional remarks) of Alexander Kozachinskiy's paper *Energy
Games over Totally Ordered Groups* (`arXiv:2205.04508`):

1. **Kopczyński's conjecture (`KopczynskiConjecture`)**: prefix-independent half-positional winning
   conditions over finite color sets are closed under finite unions.
2. **Counterexample over `FreeGroup (Fin 2)`**: equipping the rank-2 free group $F_{\{a, b\}}$ with
   a bi-invariant total order $\le$ (from `FreeGroup.isBiOrderable`) and its dual $\le^{-1}$ over
   the 5-color alphabet $C = \{a, a^{-1}, b, b^{-1}, \varepsilon\}$ yields two prefix-independent
   bi-positional ETOG winning conditions `etogW₁` and `etogW₂` whose union `etogW₁ ∪ etogW₂` is not
   half-positional on the 3-vertex arena `refuteArena` (Alice wins from `sq` via the alternating
   strategy `aliceAltStrategy` by Infinite Ramsey's theorem, whereas neither of her positional
   strategies wins), refuting `KopczynskiConjecture`.
3. **Additional remarks**:
   * Non-permuting property (`exists_not_isPermuting_etog`, `not_isPermuting_etogUnion`):
     $(a b a^{-1} b^{-1})^\omega \in W_1 \cup W_2$ whereas $(a a^{-1} b b^{-1})^\omega \notin
     W_1 \cup W_2$.
   * Failure of 1-to-2-player lifting for half-positionality (`HalfPositionalBobFree`,
     `etogUnion_halfPositionalBobFree`): `etogW₁ ∪ etogW₂` is half-positional for Alice in every
     Bob-free finite arena (by repeating a reachable non-identity simple cycle when one exists, and
     bounding partial-sum values by $|V|$ otherwise), yet fails half-positionality once Bob is
     present.

## Main declarations

* `Papers.arxiv_2205_04508.KopczynskiConjecture`: Kopczyński's union conjecture.
* `Papers.arxiv_2205_04508.RefuteColor`, `refuteVal`, `etogW₁`, `etogW₂`,
  `etogW₁_prefixIndependent`, `etogW₂_prefixIndependent`, `etogW₁_biPositional`,
  `etogW₂_biPositional`, `etogW₁_halfPositional`, `etogW₂_halfPositional`: the two ETOG winning
  conditions over `FreeGroup (Fin 2)`.
* `Papers.arxiv_2205_04508.RefuteVertex`, `refuteArena`, `refuteArena_isSinkFree`,
  `not_isWinningPositionalStrategyFrom_refuteArena`, `aliceAltStrategy`,
  `aliceAltStrategy_isWinning`, `not_halfPositional_etogUnion`, `not_kopczynskiConjecture`:
  Section 5 arena, positional counter-strategies, Ramsey winning proof, and refutation.
* `Papers.arxiv_2205_04508.exists_not_isPermuting_etog`, `not_isPermuting_etogUnion`,
  `HalfPositionalBobFree`, `etogUnion_halfPositionalBobFree`: both Additional remarks of Section 5.

## Source correspondence

* `main.tex` (`arXiv:2205.04508`, Section 1  and
  Section 5 ).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2205_04508

/-! ### 1. Kopczyński's Union Conjecture (Section 1, ) -/

/-- Kopczyński's conjecture (Conjecture 1, ): prefix-independent half-positional
winning conditions over finite color alphabets are closed under finite unions. -/
def KopczynskiConjecture : Prop :=
  ∀ (C : Type) [Finite C] (W₁ W₂ : Set (ℕ → C)),
    PrefixIndependent W₁ → PrefixIndependent W₂ →
    HalfPositional W₁ → HalfPositional W₂ → HalfPositional (W₁ ∪ W₂)

/-- Definitional unfolding of `KopczynskiConjecture`. -/
lemma kopczynskiConjecture_def :
    KopczynskiConjecture = (∀ (C : Type) [Finite C] (W₁ W₂ : Set (ℕ → C)),
      PrefixIndependent W₁ → PrefixIndependent W₂ →
      HalfPositional W₁ → HalfPositional W₂ → HalfPositional (W₁ ∪ W₂)) := rfl

/-- Characterization of `KopczynskiConjecture`. -/
lemma kopczynskiConjecture_iff :
    KopczynskiConjecture ↔ ∀ (C : Type) [Finite C] (W₁ W₂ : Set (ℕ → C)),
      PrefixIndependent W₁ → PrefixIndependent W₂ →
      HalfPositional W₁ → HalfPositional W₂ → HalfPositional (W₁ ∪ W₂) := Iff.rfl

/-! ### 2. Energy Conditions over `FreeGroup (Fin 2)` (Section 5) -/

/-- Five-letter color alphabet `{a, a⁻¹, b, b⁻¹, ε}` for the Section 5 counterexample. -/
inductive RefuteColor : Type
  | a
  | aInv
  | b
  | bInv
  | eps
  deriving DecidableEq

instance : Fintype RefuteColor where
  elems := {.a, .aInv, .b, .bInv, .eps}
  complete := by rintro (_ | _ | _ | _ | _) <;> simp

/-- Valuation interpreting `RefuteColor` in the rank-2 free group `FreeGroup (Fin 2)`. -/
def refuteVal : RefuteColor → FreeGroup (Fin 2)
  | .a => FreeGroup.of 0
  | .aInv => (FreeGroup.of 0)⁻¹
  | .b => FreeGroup.of 1
  | .bInv => (FreeGroup.of 1)⁻¹
  | .eps => 1

@[simp, grind =] lemma refuteVal_a : refuteVal .a = FreeGroup.of 0 := rfl
@[simp, grind =] lemma refuteVal_aInv : refuteVal .aInv = (FreeGroup.of 0)⁻¹ := rfl
@[simp, grind =] lemma refuteVal_b : refuteVal .b = FreeGroup.of 1 := rfl
@[simp, grind =] lemma refuteVal_bInv : refuteVal .bInv = (FreeGroup.of 1)⁻¹ := rfl
@[simp, grind =] lemma refuteVal_eps : refuteVal .eps = 1 := rfl

/-- Bi-invariant linear order on `FreeGroup (Fin 2)` extracted from `FreeGroup.isBiOrderable`. -/
@[instance_reducible] noncomputable def f2LinearOrder : LinearOrder (FreeGroup (Fin 2)) :=
  (Group.isBiOrderable_iff_exists_mulMono.mp (FreeGroup.isBiOrderable (Fin 2))).choose

/-- Left-multiplication monotonicity for `f2LinearOrder`. -/
lemma f2MulLeftMono : @MulLeftMono (FreeGroup (Fin 2)) _ f2LinearOrder.toLE :=
  (Group.isBiOrderable_iff_exists_mulMono.mp (FreeGroup.isBiOrderable (Fin 2))).choose_spec.1

/-- Right-multiplication monotonicity for `f2LinearOrder`. -/
lemma f2MulRightMono : @MulRightMono (FreeGroup (Fin 2)) _ f2LinearOrder.toLE :=
  (Group.isBiOrderable_iff_exists_mulMono.mp (FreeGroup.isBiOrderable (Fin 2))).choose_spec.2

/-- Left-addition monotonicity on `Additive (FreeGroup (Fin 2))` induced by `f2MulLeftMono`. -/
lemma f2AddLeftMono :
    @AddLeftMono (Additive (FreeGroup (Fin 2))) _ (by let _ := f2LinearOrder; infer_instance) :=
  ⟨fun c _ _ hab ↦ f2MulLeftMono.elim c hab⟩

/-- Right-addition monotonicity on `Additive (FreeGroup (Fin 2))` induced by `f2MulRightMono`. -/
lemma f2AddRightMono :
    @AddRightMono (Additive (FreeGroup (Fin 2))) _ (by let _ := f2LinearOrder; infer_instance) :=
  ⟨fun c _ _ hab ↦ f2MulRightMono.elim c hab⟩

/-- ETOG winning condition `W₁` over `(FreeGroup (Fin 2), ≤)` with valuation `refuteVal`. -/
noncomputable def etogW₁ : Set (ℕ → RefuteColor) :=
  let _ := f2LinearOrder
  EnergyCondition (G := Additive (FreeGroup (Fin 2))) (fun c ↦ Additive.ofMul (refuteVal c))

/-- ETOG winning condition `W₂` over `(FreeGroup (Fin 2), ≤⁻¹)` with valuation `refuteVal`. -/
noncomputable def etogW₂ : Set (ℕ → RefuteColor) :=
  let _ := f2LinearOrder
  EnergyCondition (G := OrderDual (Additive (FreeGroup (Fin 2))))
    (fun c ↦ OrderDual.toDual (Additive.ofMul (refuteVal c)))

/-- Prefix product `refuteVal (α 0) * ... * refuteVal (α n)` in `FreeGroup (Fin 2)`. -/
def refutePrefixProd (α : ℕ → RefuteColor) : ℕ → FreeGroup (Fin 2)
  | 0 => refuteVal (α 0)
  | n + 1 => refutePrefixProd α n * refuteVal (α (n + 1))

@[simp, grind =] lemma refutePrefixProd_zero (α : ℕ → RefuteColor) :
    refutePrefixProd α 0 = refuteVal (α 0) := rfl

@[simp, grind =] lemma refutePrefixProd_succ (α : ℕ → RefuteColor) (n : ℕ) :
    refutePrefixProd α (n + 1) = refutePrefixProd α n * refuteVal (α (n + 1)) := rfl

private lemma prefixVal_ofMul_eq (α : ℕ → RefuteColor) (n : ℕ) :
    prefixVal (G := Additive (FreeGroup (Fin 2)))
      (fun c ↦ Additive.ofMul (refuteVal c)) α n = Additive.ofMul (refutePrefixProd α n) := by
  induction n with
  | zero => simp [prefixVal_zero, refutePrefixProd_zero]
  | succ k ih => rw [prefixVal_succ, ih, refutePrefixProd_succ, ofMul_mul]

private lemma prefixVal_dual_eq (α : ℕ → RefuteColor) (n : ℕ) :
    prefixVal (G := OrderDual (Additive (FreeGroup (Fin 2))))
      (fun c ↦ OrderDual.toDual (Additive.ofMul (refuteVal c))) α n =
      OrderDual.toDual (Additive.ofMul (refutePrefixProd α n)) := by
  induction n with
  | zero => simp [prefixVal_zero, refutePrefixProd_zero]
  | succ k ih => rw [prefixVal_succ, ih, refutePrefixProd_succ]; rfl

/-- Membership in `etogW₁`: `refutePrefixProd α` admits an infinite strictly decreasing
subsequence under `f2LinearOrder`. -/
lemma mem_etogW₁_iff (α : ℕ → RefuteColor) :
    α ∈ etogW₁ ↔
      let _ := f2LinearOrder
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ StrictAnti (fun k ↦ refutePrefixProd α (φ k)) := by
  let _ := f2LinearOrder
  simp only [etogW₁, mem_energyCondition_iff, prefixVal_ofMul_eq]; rfl

/-- Membership in `etogW₂`: `refutePrefixProd α` admits an infinite strictly increasing
subsequence under `f2LinearOrder`. -/
lemma mem_etogW₂_iff (α : ℕ → RefuteColor) :
    α ∈ etogW₂ ↔
      let _ := f2LinearOrder
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ StrictMono (fun k ↦ refutePrefixProd α (φ k)) := by
  let _ := f2LinearOrder
  simp only [etogW₂, mem_energyCondition_iff, prefixVal_dual_eq]; rfl

/-- `etogW₁` is prefix-independent. -/
theorem etogW₁_prefixIndependent : PrefixIndependent etogW₁ := by
  let _ := f2LinearOrder; have _ := f2AddLeftMono; have _ := f2AddRightMono
  exact energyCondition_prefixIndependent _

/-- `etogW₂` is prefix-independent. -/
theorem etogW₂_prefixIndependent : PrefixIndependent etogW₂ := by
  let _ := f2LinearOrder; have _ := f2AddLeftMono; have _ := f2AddRightMono
  exact energyCondition_prefixIndependent _

/-- `etogW₁` is bi-positional. -/
theorem etogW₁_biPositional : BiPositional etogW₁ := by
  let _ := f2LinearOrder; have _ := f2AddLeftMono; have _ := f2AddRightMono
  exact energyCondition_biPositional _

/-- `etogW₂` is bi-positional. -/
theorem etogW₂_biPositional : BiPositional etogW₂ := by
  let _ := f2LinearOrder; have _ := f2AddLeftMono; have _ := f2AddRightMono
  exact energyCondition_biPositional _

/-- `etogW₁` is half-positional. -/
theorem etogW₁_halfPositional : HalfPositional etogW₁ := etogW₁_biPositional.1

/-- `etogW₂` is half-positional. -/
theorem etogW₂_halfPositional : HalfPositional etogW₂ := etogW₂_biPositional.1

/-! ### 3. Section 5 Arena and Non-Positionality of `etogW₁ ∪ etogW₂` -/

/-- Three-vertex arena `{sq, left, right}` from Section 5 (square owned by Alice, circles owned by
Bob). -/
inductive RefuteVertex : Type
  | sq
  | left
  | right
  deriving DecidableEq

instance : Fintype RefuteVertex where
  elems := {.sq, .left, .right}
  complete := by rintro (_ | _ | _) <;> simp

/-- The Section 5 counterexample arena over `RefuteVertex` and `RefuteColor`. -/
def refuteArena : Arena RefuteVertex RefuteColor where
  owner
    | .sq => .eve
    | .left => .adam
    | .right => .adam
  edges :=
    { (.sq, .eps, .left), (.sq, .eps, .right),
      (.right, .b, .sq), (.right, .bInv, .sq),
      (.left, .a, .sq), (.left, .aInv, .sq) }

lemma refuteArena_isSinkFree : refuteArena.IsSinkFree
  | .sq => ⟨(.sq, .eps, .left), by simp [refuteArena], rfl⟩
  | .left => ⟨(.left, .a, .sq), by simp [refuteArena], rfl⟩
  | .right => ⟨(.right, .b, .sq), by simp [refuteArena], rfl⟩

private lemma not_mem_etogUnion_of_range_subset_three {α : ℕ → RefuteColor}
    {x y z : FreeGroup (Fin 2)} (hsub : ∀ n, refutePrefixProd α n ∈ ({x, y, z} : Set _)) :
    α ∉ etogW₁ ∪ etogW₂ := by
  let _ := f2LinearOrder
  have hfin : ({x, y, z} : Set (FreeGroup (Fin 2))).Finite :=
    ((Set.finite_singleton z).insert y).insert x
  have hno {f : ℕ → FreeGroup (Fin 2)} (hinj : Function.Injective f)
      (hr : ∀ k, f k ∈ ({x, y, z} : Set _)) : False :=
    Set.infinite_range_of_injective hinj (hfin.subset (Set.range_subset_iff.mpr hr))
  rintro (h1 | h2)
  · obtain ⟨φ, _, hanti⟩ := (mem_etogW₁_iff α).mp h1; exact hno hanti.injective fun k ↦ hsub (φ k)
  · obtain ⟨φ, _, hmono⟩ := (mem_etogW₂_iff α).mp h2; exact hno hmono.injective fun k ↦ hsub (φ k)

private def bobCounter (v : RefuteVertex) (c₁ c₂ : RefuteColor) (n : ℕ) :
    Edge RefuteVertex RefuteColor :=
  match n % 4 with
  | 0 => (.sq, .eps, v) | 1 => (v, c₁, .sq) | 2 => (.sq, .eps, v) | _ => (v, c₂, .sq)

private lemma isPlayFrom_bobCounter {v : RefuteVertex} {c₁ c₂ : RefuteColor}
    (he0 : (.sq, .eps, v) ∈ refuteArena.edges) (he1 : (v, c₁, .sq) ∈ refuteArena.edges)
    (he2 : (v, c₂, .sq) ∈ refuteArena.edges) :
    refuteArena.IsPlayFrom .sq (bobCounter v c₁ c₂) := by
  refine ⟨rfl, fun n ↦ ?_⟩
  have hsucc : (n + 1) % 4 = (n % 4 + 1) % 4 := by omega
  have hm := Nat.mod_lt n (by decide : 0 < 4)
  interval_cases h : n % 4 <;> simp [bobCounter, h, hsucc, he0, he1, he2]

private lemma prefixProd_bobCounter {v : RefuteVertex} {c₁ c₂ : RefuteColor}
    (h12 : refuteVal c₁ * refuteVal c₂ = 1) (n : ℕ) :
    refutePrefixProd (playColors (bobCounter v c₁ c₂)) n =
      if n % 4 = 1 ∨ n % 4 = 2 then refuteVal c₁ else 1 := by
  induction n with
  | zero => simp [bobCounter]
  | succ k ih =>
    rw [refutePrefixProd_succ, ih, playColors_apply]
    have hsucc : (k + 1) % 4 = (k % 4 + 1) % 4 := by omega
    have hm := Nat.mod_lt k (by decide : 0 < 4)
    interval_cases h : k % 4 <;> simp [bobCounter, hsucc, h12]

/-- Neither of Alice's positional strategies in `refuteArena` wins from `sq` w.r.t.
`etogW₁ ∪ etogW₂`. -/
theorem not_isWinningPositionalStrategyFrom_refuteArena
    (σ : PositionalStrategy RefuteVertex RefuteColor) :
    ¬ refuteArena.IsWinningPositionalStrategyFrom .eve (etogW₁ ∪ etogW₂) σ .sq := by
  intro hwin
  obtain ⟨hleg, hplays⟩ := (refuteArena.isWinningPositionalStrategyFrom_eve_iff _ _ _).mp hwin
  obtain ⟨hedge, hsrc⟩ := hleg .sq rfl
  simp only [refuteArena, Set.mem_insert_iff, Set.mem_singleton_iff] at hedge
  have check (v : RefuteVertex) (c₁ c₂ : RefuteColor) (hsq : σ .sq = (.sq, .eps, v))
      (h12 : refuteVal c₁ * refuteVal c₂ = 1) (he0 : (.sq, .eps, v) ∈ refuteArena.edges)
      (he1 : (v, c₁, .sq) ∈ refuteArena.edges)
      (he2 : (v, c₂, .sq) ∈ refuteArena.edges) : False := by
    have hfol : refuteArena.FollowsPositionalStrategy .eve σ (bobCounter v c₁ c₂) := fun n hown ↦ by
      have hm := Nat.mod_lt n (by decide : 0 < 4)
      interval_cases h : n % 4 <;> simp only [bobCounter, h] at hown ⊢
      · exact hsq.symm
      · cases v <;> simp [refuteArena] at hown he0
      · exact hsq.symm
      · cases v <;> simp [refuteArena] at hown he0
    exact not_mem_etogUnion_of_range_subset_three (x := 1) (y := refuteVal c₁) (z := 1)
      (fun n ↦ by rw [prefixProd_bobCounter h12]; split_ifs <;> simp)
      (hplays _ (isPlayFrom_bobCounter he0 he1 he2) hfol)
  rcases hedge with hsq | hsq | hsq | hsq | hsq | hsq
  · exact check .left .a .aInv hsq (by simp) (by simp [refuteArena])
      (by simp [refuteArena]) (by simp [refuteArena])
  · exact check .right .b .bInv hsq (by simp) (by simp [refuteArena])
      (by simp [refuteArena]) (by simp [refuteArena])
  all_goals (rw [hsq] at hsrc; cases hsrc)

/-- Alice's non-positional strategy alternating between moving to `left` on `4k`-step histories
and moving to `right` on `(4k + 2)`-step histories. -/
def aliceAltStrategy : Strategy RefuteVertex RefuteColor
  | hist, .sq => if hist.length % 4 = 0 then (.sq, .eps, .left) else (.sq, .eps, .right)
  | _, .left => (.left, .a, .sq)
  | _, .right => (.right, .b, .sq)

lemma aliceAltStrategy_isLegal : refuteArena.IsLegalStrategy .eve aliceAltStrategy := by
  intro hist v hv; cases v <;> simp [refuteArena, aliceAltStrategy] at hv ⊢
  by_cases h : hist.length % 4 = 0 <;> simp [h]

private lemma altPlay_structure {p : ℕ → Edge RefuteVertex RefuteColor}
    (hp : refuteArena.IsPlayFrom .sq p)
    (hfol : refuteArena.FollowsStrategy .eve aliceAltStrategy p) (k : ℕ) :
    p (4 * k) = (.sq, .eps, .left) ∧
      (p (4 * k + 1) = (.left, .a, .sq) ∨ p (4 * k + 1) = (.left, .aInv, .sq)) ∧
      p (4 * k + 2) = (.sq, .eps, .right) ∧
      (p (4 * k + 3) = (.right, .b, .sq) ∨ p (4 * k + 3) = (.right, .bInv, .sq)) := by
  have step4 {n : ℕ} (hn : n % 4 = 0) (hs : (p n).source = .sq) :
      p n = (.sq, .eps, .left) ∧
      (p (n + 1) = (.left, .a, .sq) ∨ p (n + 1) = (.left, .aInv, .sq)) ∧
      p (n + 2) = (.sq, .eps, .right) ∧
      (p (n + 3) = (.right, .b, .sq) ∨ p (n + 3) = (.right, .bInv, .sq)) ∧
      (p (n + 4)).source = .sq := by
    have h0 : p n = (.sq, .eps, .left) := by
      simpa [hs, aliceAltStrategy, hn] using hfol n (by simp [hs, refuteArena])
    have h1 : p (n + 1) = (.left, .a, .sq) ∨ p (n + 1) = (.left, .aInv, .sq) := by
      have hs1 : (p (n + 1)).source = .left := by rw [(hp.2 n).2, h0]; rfl
      have he1 := (hp.2 (n + 1)).1
      simp only [refuteArena, Set.mem_insert_iff, Set.mem_singleton_iff] at he1
      rcases he1 with h | h | h | h | h | h <;> rw [h] at hs1 <;> cases hs1 <;> simp [h]
    have h2 : p (n + 2) = (.sq, .eps, .right) := by
      have hs2 : (p (n + 2)).source = .sq := by
        rw [(hp.2 (n + 1)).2]; rcases h1 with h | h <;> simp [h]
      simpa [hs2, aliceAltStrategy, show (n + 2) % 4 ≠ 0 by omega] using
        hfol (n + 2) (by simp [hs2, refuteArena])
    have h3 : p (n + 3) = (.right, .b, .sq) ∨ p (n + 3) = (.right, .bInv, .sq) := by
      have hs3 : (p (n + 3)).source = .right := by rw [(hp.2 (n + 2)).2, h2]; rfl
      have he3 := (hp.2 (n + 3)).1
      simp only [refuteArena, Set.mem_insert_iff, Set.mem_singleton_iff] at he3
      rcases he3 with h | h | h | h | h | h <;> rw [h] at hs3 <;> cases hs3 <;> simp [h]
    refine ⟨h0, h1, h2, h3, ?_⟩
    rw [show n + 4 = (n + 3) + 1 by omega, (hp.2 (n + 3)).2]; rcases h3 with h | h <;> simp [h]
  have hsq : ∀ m : ℕ, (p (4 * m)).source = .sq := fun m ↦ by
    induction m with
    | zero => exact hp.1
    | succ r ih => rw [show 4 * (r + 1) = 4 * r + 4 by omega]; exact (step4 (by omega) ih).2.2.2.2
  obtain ⟨h0, h1, h2, h3, _⟩ := step4 (by omega) (hsq k); exact ⟨h0, h1, h2, h3⟩

private lemma altPlay_even_prefixProd_injective {p : ℕ → Edge RefuteVertex RefuteColor}
    (hp : refuteArena.IsPlayFrom .sq p)
    (hfol : refuteArena.FollowsStrategy .eve aliceAltStrategy p) :
    Function.Injective (fun k ↦ refutePrefixProd (playColors p) (2 * k + 1)) := by
  let genK (k : ℕ) : Fin 2 := if Even k then 0 else 1
  have hword : ∀ k : ℕ, ∃ w : List (Fin 2 × Bool),
      refutePrefixProd (playColors p) (2 * k + 1) = (FreeGroup.mk w)⁻¹ ∧
      FreeGroup.reduce w = w ∧ w.length = k + 1 ∧ ∃ s : Bool, w.head? = some (genK k, s) := by
    intro k; induction k with
    | zero =>
      obtain ⟨h0, h1, _, _⟩ := altPlay_structure hp hfol 0
      rcases h1 with h1 | h1
      · exact ⟨[(0, false)],
          by simp [playColors_apply, h0, h1, FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev],
          rfl, rfl, false, rfl⟩
      · exact ⟨[(0, true)],
          by simp [playColors_apply, h0, h1, FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev],
          rfl, rfl, true, rfl⟩
    | succ m ih =>
      obtain ⟨w, hw_eq, hw_red, hw_len, s, hw_head⟩ := ih
      rcases w with _ | ⟨hd, tl⟩
      · simp at hw_len
      simp only [List.head?_cons, Option.some.injEq] at hw_head
      have hne : genK (m + 1) ≠ genK m := by
        simp only [genK, Nat.even_add_one]; split_ifs <;> decide
      have hstep : ∃ s' : Bool,
          refutePrefixProd (playColors p) (2 * (m + 1) + 1) =
            refutePrefixProd (playColors p) (2 * m + 1) * FreeGroup.mk [(genK (m + 1), s')] := by
        rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega,
          refutePrefixProd_succ, refutePrefixProd_succ, mul_assoc]
        rcases Nat.even_or_odd m with ⟨q, hq⟩ | ⟨q, hq⟩
        · have hodd : ¬ Even (m + 1) := by simp [show Even m from ⟨q, by omega⟩]
          obtain ⟨_, _, h2, h3⟩ := altPlay_structure hp hfol q
          rcases h3 with h3 | h3
          · exact ⟨true, by simp [playColors_apply, show 2 * m + 2 = 4 * q + 2 by omega,
              h2, h3, genK, hodd, FreeGroup.of]⟩
          · exact ⟨false, by simp [playColors_apply, show 2 * m + 2 = 4 * q + 2 by omega,
              h2, h3, genK, hodd, FreeGroup.of, FreeGroup.invRev]⟩
        · have hev : Even (m + 1) := ⟨q + 1, by omega⟩
          obtain ⟨h0, h1, _, _⟩ := altPlay_structure hp hfol (q + 1)
          rcases h1 with h1 | h1
          · exact ⟨true, by simp [playColors_apply, show 2 * m + 2 = 4 * (q + 1) by omega,
              h0, h1, genK, hev, FreeGroup.of]⟩
          · exact ⟨false, by simp [playColors_apply, show 2 * m + 2 = 4 * (q + 1) by omega,
              h0, h1, genK, hev, FreeGroup.of, FreeGroup.invRev]⟩
      obtain ⟨s', hprod⟩ := hstep
      refine ⟨(genK (m + 1), !s') :: hd :: tl, ?_, ?_, ?_, !s', rfl⟩
      · rw [hprod, hw_eq, ← List.singleton_append, ← FreeGroup.mul_mk, mul_inv_rev]
        simp [FreeGroup.inv_mk, FreeGroup.invRev]
      · rw [FreeGroup.reduce.cons, hw_red, hw_head]; simp [hne]
      · simp at hw_len ⊢; omega
  intro k₁ k₂ heq; dsimp only at heq
  obtain ⟨w₁, hw₁_eq, hw₁_red, hw₁_len, _⟩ := hword k₁
  obtain ⟨w₂, hw₂_eq, hw₂_red, hw₂_len, _⟩ := hword k₂
  rw [hw₁_eq, hw₂_eq] at heq
  have hrev := FreeGroup.reduce.sound (inv_injective heq)
  rw [hw₁_red, hw₂_red] at hrev
  have hlen_eq := congrArg List.length hrev
  omega

private lemma exists_strictMono_mem_of_infinite {Y : Set ℕ} (hY : Y.Infinite) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ k, ψ k ∈ Y := by
  choose next hnext_mem hnext_gt using fun n : ℕ ↦ hY.exists_gt n
  let ψ : ℕ → ℕ := Nat.rec (next 0) (fun _ prev ↦ next prev)
  refine ⟨ψ, strictMono_nat_of_lt_succ fun k ↦ hnext_gt (ψ k), fun k ↦ ?_⟩
  cases k <;> exact hnext_mem _

/-- Alice's alternating strategy `aliceAltStrategy` is winning from `sq` w.r.t.
`etogW₁ ∪ etogW₂` via Infinite Ramsey's theorem. -/
theorem aliceAltStrategy_isWinning :
    refuteArena.IsWinningStrategyFrom .eve (etogW₁ ∪ etogW₂) aliceAltStrategy .sq := by
  refine ⟨aliceAltStrategy_isLegal, fun p hp hfol ↦ ?_⟩
  let _ := f2LinearOrder
  let g : ℕ → FreeGroup (Fin 2) := fun k ↦ refutePrefixProd (playColors p) (2 * k + 1)
  have hginj : Function.Injective g := altPlay_even_prefixProd_injective hp hfol
  let col : {e : Finset ℕ // e.card = 2} → Bool := fun e ↦
    let hne : e.1.Nonempty := Finset.card_pos.mp (by have := e.2; omega)
    decide (g (e.1.max' hne) < g (e.1.min' hne))
  obtain ⟨Y, c, hYinf, hmono⟩ := Finset.exists_infinite_isUniformMono_univ 2 col
  obtain ⟨ψ, hψ_mono, hψ_mem⟩ := exists_strictMono_mem_of_infinite hYinf
  have hpair : ∀ {m n : ℕ}, m < n → decide (g (ψ n) < g (ψ m)) = c := by
    intro m n hmn; have hlt : ψ m < ψ n := hψ_mono hmn
    let S : Finset ℕ := {ψ m, ψ n}
    have hSSub : (S : Set ℕ) ⊆ Y := fun x hx ↦ by
      simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl <;> exact hψ_mem _
    have hcolS := Finset.isUniformMono_iff.mp (hmono S hSSub) S (Finset.card_pair hlt.ne)
      Finset.Subset.rfl
    have hneS : S.Nonempty := ⟨ψ m, by simp [S]⟩
    have hmin : S.min' hneS = ψ m := le_antisymm (Finset.min'_le S (ψ m) (by simp [S]))
      (Finset.le_min' S hneS (ψ m) fun x hx ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact le_rfl
        · rw [Finset.mem_singleton.mp hx]; exact hlt.le)
    have hmax : S.max' hneS = ψ n := le_antisymm
      (Finset.max'_le S hneS (ψ n) fun x hx ↦ by
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hlt.le
        · rw [Finset.mem_singleton.mp hx])
      (Finset.le_max' S (ψ n) (by simp [S]))
    simpa only [col, hmin, hmax] using hcolS
  have hφ_mono : StrictMono (fun k ↦ 2 * ψ k + 1) := fun a b hab ↦ by
    dsimp only; have := hψ_mono hab; omega
  cases hc : c
  · right; rw [mem_etogW₂_iff]; refine ⟨fun k ↦ 2 * ψ k + 1, hφ_mono, fun a b hab ↦ ?_⟩
    have hdec := hpair hab; rw [hc, decide_eq_false_iff_not] at hdec
    exact lt_of_le_of_ne (not_lt.mp hdec) fun h ↦ (hψ_mono hab).ne (hginj h)
  · left; rw [mem_etogW₁_iff]; refine ⟨fun k ↦ 2 * ψ k + 1, hφ_mono, fun a b hab ↦ ?_⟩
    have hdec := hpair hab; rw [hc, decide_eq_true_iff] at hdec; exact hdec

/-- The union `etogW₁ ∪ etogW₂` of two prefix-independent bi-positional ETOG conditions is not
half-positional. -/
theorem not_halfPositional_etogUnion : ¬ HalfPositional (etogW₁ ∪ etogW₂) := by
  intro hhp
  obtain ⟨σ, _, hσ_or⟩ := hhp RefuteVertex refuteArena refuteArena_isSinkFree
  exact refuteArena.not_winsFrom_and_opp .eve (etogW₁ ∪ etogW₂) .sq
    ⟨⟨aliceAltStrategy, aliceAltStrategy_isWinning⟩,
      hσ_or .sq (not_isWinningPositionalStrategyFrom_refuteArena σ)⟩

/-- Refutation of Kopczyński's conjecture (Section 5). -/
theorem not_kopczynskiConjecture : ¬ KopczynskiConjecture := fun hconj ↦
  not_halfPositional_etogUnion (hconj RefuteColor etogW₁ etogW₂
    etogW₁_prefixIndependent etogW₂_prefixIndependent
    etogW₁_halfPositional etogW₂_halfPositional)

/-! ### 4. Section 5 Additional Remarks -/

/-! #### Remark 1: Non-Permuting Property -/

private def permWord₁ : List RefuteColor := [.a, .b, .aInv, .bInv]
private def permWord₂ : List RefuteColor := [.a, .aInv, .b, .bInv]
private lemma permWord₁_ne_nil : permWord₁ ≠ [] := by decide
private lemma permWord₂_ne_nil : permWord₂ ≠ [] := by decide
private lemma permWord₁_perm_permWord₂ : permWord₁.Perm permWord₂ := by decide

private def f2Commutator : FreeGroup (Fin 2) :=
  FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹

private lemma f2Commutator_ne_one : f2Commutator ≠ 1 := by decide

private lemma prefixProd_periodicWord_permWord₁ (k : ℕ) :
    refutePrefixProd (periodicWord permWord₁ permWord₁_ne_nil) (4 * k + 3) =
      f2Commutator ^ (k + 1) := by
  induction k with
  | zero =>
    simp only [refutePrefixProd_succ, refutePrefixProd_zero]
    simp [periodicWord_def, permWord₁, f2Commutator, mul_assoc]
  | succ m ih =>
    rw [show 4 * (m + 1) + 3 = (4 * m + 3) + 4 by omega, refutePrefixProd_succ,
      refutePrefixProd_succ, refutePrefixProd_succ, refutePrefixProd_succ, ih, pow_succ,
      mul_assoc, mul_assoc, mul_assoc]
    congr 1
    simp [periodicWord_def, permWord₁, show ((4 * m + 3) + 1) % 4 = 0 by omega,
      show ((4 * m + 3) + 2) % 4 = 1 by omega, show ((4 * m + 3) + 3) % 4 = 2 by omega,
      show (4 * m + 6 + 1) % 4 = 3 by omega, f2Commutator, mul_assoc]

private lemma prefixProd_periodicWord_permWord₂ (n : ℕ) :
    refutePrefixProd (periodicWord permWord₂ permWord₂_ne_nil) n ∈
      ({1, FreeGroup.of 0, FreeGroup.of 1} : Set (FreeGroup (Fin 2))) := by
  have hmod : ∀ m : ℕ, refutePrefixProd (periodicWord permWord₂ permWord₂_ne_nil) m =
      match m % 4 with | 0 => FreeGroup.of 0 | 1 => 1 | 2 => FreeGroup.of 1 | _ => 1 := fun m ↦ by
    induction m with
    | zero =>
      simp only [refutePrefixProd_zero]
      simp [periodicWord_def, permWord₂]
    | succ r ih =>
      rw [refutePrefixProd_succ, ih]
      have hsucc : (r + 1) % 4 = (r % 4 + 1) % 4 := by omega
      have hm := Nat.mod_lt r (by decide : 0 < 4)
      interval_cases h : r % 4 <;> simp [periodicWord_def, permWord₂, hsucc]
  rw [hmod]; have hm := Nat.mod_lt n (by decide : 0 < 4); interval_cases h : n % 4 <;> simp

private lemma periodicWord_permWord₁_mem_etogUnion :
    periodicWord permWord₁ permWord₁_ne_nil ∈ etogW₁ ∪ etogW₂ := by
  let _ := f2LinearOrder; have _ := f2MulLeftMono; have _ := f2MulRightMono
  have hφ : StrictMono (fun k ↦ 4 * k + 3) := fun a b hab ↦ by dsimp only; omega
  rcases lt_trichotomy f2Commutator 1 with hlt | heq | hgt
  · left; rw [mem_etogW₁_iff]; refine ⟨fun k ↦ 4 * k + 3, hφ, strictAnti_nat_of_succ_lt fun k ↦ ?_⟩
    rw [prefixProd_periodicWord_permWord₁, prefixProd_periodicWord_permWord₁]
    simpa only [one_mul, ← pow_succ'] using mul_lt_mul_left hlt (f2Commutator ^ (k + 1))
  · exact (f2Commutator_ne_one heq).elim
  · right; rw [mem_etogW₂_iff]; refine ⟨fun k ↦ 4 * k + 3, hφ, strictMono_nat_of_lt_succ fun k ↦ ?_⟩
    rw [prefixProd_periodicWord_permWord₁, prefixProd_periodicWord_permWord₁]
    simpa only [one_mul, ← pow_succ'] using mul_lt_mul_left hgt (f2Commutator ^ (k + 1))

/-- At least one of `etogW₁` and `etogW₂` fails to be permuting (Section 5, Additional remarks). -/
theorem exists_not_isPermuting_etog : ¬ IsPermuting etogW₁ ∨ ¬ IsPermuting etogW₂ := by
  have hnot2 := not_mem_etogUnion_of_range_subset_three prefixProd_periodicWord_permWord₂
  rcases periodicWord_permWord₁_mem_etogUnion with h1 | h2
  · exact Or.inl fun hp ↦ hnot2 (Or.inl (hp permWord₁ permWord₂ permWord₁_ne_nil
      permWord₂_ne_nil permWord₁_perm_permWord₂ h1))
  · exact Or.inr fun hp ↦ hnot2 (Or.inr (hp permWord₁ permWord₂ permWord₁_ne_nil
      permWord₂_ne_nil permWord₁_perm_permWord₂ h2))

/-- The union `etogW₁ ∪ etogW₂` is not permuting (Section 5, Additional remarks). -/
theorem not_isPermuting_etogUnion : ¬ IsPermuting (etogW₁ ∪ etogW₂) := fun hp ↦
  not_mem_etogUnion_of_range_subset_three prefixProd_periodicWord_permWord₂
    (hp permWord₁ permWord₂ permWord₁_ne_nil permWord₂_ne_nil
      permWord₁_perm_permWord₂ periodicWord_permWord₁_mem_etogUnion)

/-! #### Remark 2: Failure of 1-to-2-Player Lifting for Half-Positionality -/

/-- Half-positionality of `W` restricted to Bob-free finite sink-free arenas (where Alice owns
every vertex). -/
def HalfPositionalBobFree {C : Type*} (W : Set (ℕ → C)) : Prop :=
  ∀ (V : Type) [Finite V] (A : Arena V C), A.IsSinkFree → (∀ v : V, A.owner v = .eve) →
    ∃ σ : PositionalStrategy V C, A.IsLegalPositionalStrategy .eve σ ∧
      ∀ s : V, ¬ A.IsWinningPositionalStrategyFrom .eve W σ s → A.WinsFrom .adam W s

/-- Definitional unfolding of `HalfPositionalBobFree`. -/
lemma halfPositionalBobFree_def {C : Type*} (W : Set (ℕ → C)) :
    HalfPositionalBobFree W =
      (∀ (V : Type) [Finite V] (A : Arena V C), A.IsSinkFree → (∀ v : V, A.owner v = .eve) →
        ∃ σ : PositionalStrategy V C, A.IsLegalPositionalStrategy .eve σ ∧
          ∀ s : V, ¬ A.IsWinningPositionalStrategyFrom .eve W σ s → A.WinsFrom .adam W s) := rfl

/-- Characterization of `HalfPositionalBobFree`. -/
lemma halfPositionalBobFree_iff {C : Type*} (W : Set (ℕ → C)) :
    HalfPositionalBobFree W ↔
      ∀ (V : Type) [Finite V] (A : Arena V C), A.IsSinkFree → (∀ v : V, A.owner v = .eve) →
        ∃ σ : PositionalStrategy V C, A.IsLegalPositionalStrategy .eve σ ∧
          ∀ s : V, ¬ A.IsWinningPositionalStrategyFrom .eve W σ s → A.WinsFrom .adam W s := Iff.rfl

section BobFreeLifting

variable {V : Type*}

private def blockProd (p : ℕ → Edge V RefuteColor) (a : ℕ) : ℕ → FreeGroup (Fin 2)
  | 0 => 1
  | d + 1 => blockProd p a d * refuteVal (p (a + d)).color

@[simp] private lemma blockProd_zero (p : ℕ → Edge V RefuteColor) (a : ℕ) :
    blockProd p a 0 = 1 := rfl

@[simp] private lemma blockProd_succ (p : ℕ → Edge V RefuteColor) (a d : ℕ) :
    blockProd p a (d + 1) = blockProd p a d * refuteVal (p (a + d)).color := rfl

private lemma blockProd_add (p : ℕ → Edge V RefuteColor) (a d₁ d₂ : ℕ) :
    blockProd p a (d₁ + d₂) = blockProd p a d₁ * blockProd p (a + d₁) d₂ := by
  induction d₂ with
  | zero => simp
  | succ k ih => rw [Nat.add_succ, blockProd_succ, blockProd_succ, ih, mul_assoc, Nat.add_assoc]

private lemma refutePrefixProd_eq_blockProd (p : ℕ → Edge V RefuteColor) (n : ℕ) :
    refutePrefixProd (playColors p) n = blockProd p 0 (n + 1) := by
  induction n with
  | zero => simp
  | succ k ih => simp [refutePrefixProd_succ, ih, blockProd_succ]

private lemma periodic_tail_mem_etogUnion {p : ℕ → Edge V RefuteColor} {N L : ℕ}
    (hL : 0 < L) (hper : ∀ n : ℕ, p (N + n) = p (N + n % L)) (hg : blockProd p N L ≠ 1) :
    playColors p ∈ etogW₁ ∪ etogW₂ := by
  let _ := f2LinearOrder; have _ := f2MulLeftMono; have _ := f2MulRightMono
  have hblock : ∀ k : ℕ, blockProd p N ((k + 1) * L) = (blockProd p N L) ^ (k + 1) := fun k ↦ by
    induction k with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul (m + 1) L, blockProd_add, ih, pow_succ]; congr 1
      have hseg : ∀ r : ℕ, blockProd p (N + (m + 1) * L) r = blockProd p N r := fun r ↦ by
        induction r with
        | zero => rfl
        | succ t iht =>
          rw [blockProd_succ, blockProd_succ, iht, Nat.add_assoc, hper,
            Nat.add_comm ((m + 1) * L) t, Nat.add_mul_mod_self_right, ← hper]
      exact hseg L
  let φ : ℕ → ℕ := fun k ↦ N + (k + 1) * L - 1
  have hφ : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦ by
    dsimp only [φ]
    have hpos : 1 ≤ N + (k + 1) * L := Nat.le_add_left_of_le (Nat.mul_pos (Nat.succ_pos k) hL)
    have hsucc : N + (k + 1 + 1) * L = N + (k + 1) * L + L := by
      rw [show k + 1 + 1 = (k + 1) + 1 by omega, Nat.succ_mul (k + 1) L, Nat.add_assoc]
    omega
  have hval : ∀ k : ℕ,
      refutePrefixProd (playColors p) (φ k) = blockProd p 0 N * (blockProd p N L) ^ (k + 1) := by
    intro k; dsimp only [φ]
    have hpos : 1 ≤ N + (k + 1) * L := Nat.le_add_left_of_le (Nat.mul_pos (Nat.succ_pos k) hL)
    rw [refutePrefixProd_eq_blockProd, show N + (k + 1) * L - 1 + 1 = N + (k + 1) * L by omega,
      blockProd_add, Nat.zero_add, hblock]
  rcases lt_trichotomy (blockProd p N L) 1 with hlt | heq | hgt
  · left; rw [mem_etogW₁_iff]; refine ⟨φ, hφ, strictAnti_nat_of_succ_lt fun k ↦ ?_⟩
    rw [hval, hval]
    have hm := mul_lt_mul_right (mul_lt_mul_left hlt ((blockProd p N L) ^ (k + 1)))
      (blockProd p 0 N)
    simpa only [one_mul, ← pow_succ'] using hm
  · exact (hg heq).elim
  · right; rw [mem_etogW₂_iff]; refine ⟨φ, hφ, strictMono_nat_of_lt_succ fun k ↦ ?_⟩
    rw [hval, hval]
    have hm := mul_lt_mul_right (mul_lt_mul_left hgt ((blockProd p N L) ^ (k + 1)))
      (blockProd p 0 N)
    simpa only [one_mul, ← pow_succ'] using hm

private lemma blockProd_rotate_ne_one {p q : ℕ → Edge V RefuteColor} {N i L r₀ : ℕ}
    (hr₀ : r₀ < L) (hrot : ∀ m : ℕ, q (N + m) = p (i + (r₀ + m) % L))
    (hprod : blockProd p i L ≠ 1) : blockProd q N L ≠ 1 := by
  have h1 : ∀ d ≤ L - r₀, blockProd q N d = blockProd p (i + r₀) d := fun d hd ↦ by
    induction d with
    | zero => rfl
    | succ t ih => rw [blockProd_succ, blockProd_succ, ih (by omega), hrot,
        Nat.mod_eq_of_lt (by omega), Nat.add_assoc]
  have h2 : ∀ d ≤ r₀, blockProd q (N + (L - r₀)) d = blockProd p i d := fun d hd ↦ by
    induction d with
    | zero => rfl
    | succ t ih => rw [blockProd_succ, blockProd_succ, ih (by omega), Nat.add_assoc, hrot,
        show (r₀ + (L - r₀ + t)) % L = t by
          rw [show r₀ + (L - r₀ + t) = t + 1 * L by omega, Nat.add_mul_mod_self_right,
            Nat.mod_eq_of_lt (by omega)]]
  have hq : blockProd q N L = blockProd p (i + r₀) (L - r₀) * blockProd p i r₀ := by
    conv_lhs => rw [show L = (L - r₀) + r₀ by omega, blockProd_add, h1 _ le_rfl, h2 _ le_rfl]
  have hp : blockProd p i L = blockProd p i r₀ * blockProd p (i + r₀) (L - r₀) := by
    conv_lhs => rw [show L = r₀ + (L - r₀) by omega, blockProd_add]
  intro hq1; apply hprod
  calc blockProd p i L
    _ = blockProd p i r₀ * (blockProd p (i + r₀) (L - r₀) * blockProd p i r₀) *
          (blockProd p i r₀)⁻¹ := by rw [hp]; group
    _ = 1 := by rw [← hq, hq1, mul_one, mul_inv_cancel]

private def posPlay (σ : PositionalStrategy V RefuteColor) (s : V) : ℕ → Edge V RefuteColor
  | 0 => σ s
  | n + 1 => σ (posPlay σ s n).target

@[simp] private lemma posPlay_zero (σ : PositionalStrategy V RefuteColor) (s : V) :
    posPlay σ s 0 = σ s := rfl

@[simp] private lemma posPlay_succ (σ : PositionalStrategy V RefuteColor) (s : V) (n : ℕ) :
    posPlay σ s (n + 1) = σ (posPlay σ s n).target := rfl

private lemma posPlay_closed {σ : PositionalStrategy V RefuteColor} {S : Set V}
    (hFwd : ∀ v ∈ S, (σ v).source = v ∧ (σ v).target ∈ S) {s : V} (hs : s ∈ S) (n : ℕ) :
    (posPlay σ s n).source ∈ S ∧ (posPlay σ s n).target ∈ S := by
  induction n with
  | zero => simpa [posPlay_zero, (hFwd s hs).1] using ⟨hs, (hFwd s hs).2⟩
  | succ m ih => have ht := ih.2; simpa [posPlay_succ, (hFwd _ ht).1] using ⟨ht, (hFwd _ ht).2⟩

private lemma posPlay_congr_of_closed {σ σ' : PositionalStrategy V RefuteColor} {S : Set V}
    (hFwd : ∀ v ∈ S, (σ v).source = v ∧ (σ v).target ∈ S)
    (heq : ∀ v ∈ S, σ' v = σ v) {s : V} (hs : s ∈ S) :
    posPlay σ' s = posPlay σ s := funext fun n ↦ by
  induction n with
  | zero => rw [posPlay_zero, posPlay_zero, heq s hs]
  | succ m ih => rw [posPlay_succ, posPlay_succ, ih, heq _ (posPlay_closed hFwd hs m).2]

private lemma posPlay_isPlayFrom {A : Arena V RefuteColor} (hBob : ∀ v : V, A.owner v = .eve)
    {σ : PositionalStrategy V RefuteColor} (hleg : A.IsLegalPositionalStrategy .eve σ) (s : V) :
    A.IsPlayFrom s (posPlay σ s) :=
  ⟨by rw [posPlay_zero]; exact (hleg s (hBob s)).2, fun n ↦
    ⟨by cases n <;> exact (hleg _ (hBob _)).1, by rw [posPlay_succ]; exact (hleg _ (hBob _)).2⟩⟩

private lemma play_eq_posPlay {A : Arena V RefuteColor} (hBob : ∀ v : V, A.owner v = .eve)
    {σ : PositionalStrategy V RefuteColor} {s : V} {p : ℕ → Edge V RefuteColor}
    (hp : A.IsPlayFrom s p) (hfol : A.FollowsPositionalStrategy .eve σ p) :
    p = posPlay σ s := funext fun n ↦ by
  induction n with
  | zero => rw [posPlay_zero, ← hp.1]; exact hfol 0 (hBob _)
  | succ m ih => rw [posPlay_succ, ← ih, ← (hp.2 m).2]; exact hfol (m + 1) (hBob _)

private lemma exists_pos_win_of_play {A : Arena V RefuteColor} [Finite V]
    (hSink : A.IsSinkFree) (hBob : ∀ v : V, A.owner v = .eve)
    {s : V} {p : ℕ → Edge V RefuteColor}
    (hp : A.IsPlayFrom s p) (hwin : playColors p ∈ etogW₁ ∪ etogW₂) :
    ∃ σ : PositionalStrategy V RefuteColor,
      A.IsLegalPositionalStrategy .eve σ ∧ playColors (posPlay σ s) ∈ etogW₁ ∪ etogW₂ := by
  classical
  let _ := Fintype.ofFinite V; let _ := f2LinearOrder
  let W : Set (ℕ → RefuteColor) := etogW₁ ∪ etogW₂
  have hex_pair : ∃ i j : ℕ, i < j ∧ (p i).source = (p j).source ∧ blockProd p i (j - i) ≠ 1 := by
    let Q : ℕ → FreeGroup (Fin 2) := fun n ↦ blockProd p 0 n
    have hQ_inf : (Set.range Q).Infinite := by
      have hsub {φ : ℕ → ℕ}
          (hinj : Function.Injective fun k ↦ refutePrefixProd (playColors p) (φ k)) :
          (Set.range Q).Infinite :=
        (Set.infinite_range_of_injective hinj).mono
          (by rintro _ ⟨k, rfl⟩; exact ⟨φ k + 1, (refutePrefixProd_eq_blockProd p (φ k)).symm⟩)
      rcases hwin with h1 | h2
      · obtain ⟨φ, _, hanti⟩ := (mem_etogW₁_iff _).mp h1; exact hsub hanti.injective
      · obtain ⟨φ, _, hmono⟩ := (mem_etogW₂_iff _).mp h2; exact hsub hmono.injective
    by_contra hno; push Not at hno
    let f : V → FreeGroup (Fin 2) := fun v ↦
      if hv : ∃ n : ℕ, (p n).source = v then Q hv.choose else 1
    refine hQ_inf ((Set.finite_range f).subset fun _ ⟨n, hn⟩ ↦ ?_)
    have hv : ∃ m : ℕ, (p m).source = (p n).source := ⟨n, rfl⟩
    refine ⟨(p n).source, ?_⟩; simp only [f, hv, ↓reduceDIte, ← hn]
    have hQeq {a b : ℕ} (hab : a < b) (hs : (p a).source = (p b).source) : Q a = Q b := by
      dsimp only [Q]
      rw [show b = a + (b - a) by omega, blockProd_add, Nat.zero_add, hno a b hab hs, mul_one]
    rcases lt_trichotomy hv.choose n with hlt | heq | hgt
    · exact hQeq hlt hv.choose_spec
    · rw [heq]
    · exact (hQeq hgt hv.choose_spec.symm).symm
  obtain ⟨i₀, j₀, hij₀, hsrc₀, hprod₀⟩ := hex_pair
  have hmain : ∀ (d : ℕ) (p : ℕ → Edge V RefuteColor) (i j : ℕ),
      j - i = d → A.IsPlayFrom s p → playColors p ∈ W →
      i < j → (p i).source = (p j).source → blockProd p i (j - i) ≠ 1 →
      ∃ σ : PositionalStrategy V RefuteColor,
        A.IsLegalPositionalStrategy .eve σ ∧ playColors (posPlay σ s) ∈ W := by
    intro d; induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro p i j hd hp hwin hij hsrc hprod
      by_cases hrep : ∃ a b : ℕ, i ≤ a ∧ a < b ∧ b < j ∧ (p a).source = (p b).source
      · obtain ⟨a, b, hia, hab, hbj, hsrc_ab⟩ := hrep
        by_cases hprod_ab : blockProd p a (b - a) = 1
        · let p' : ℕ → Edge V RefuteColor := fun n ↦ if n < a then p n else p (n + (b - a))
          have hp'_play : A.IsPlayFrom s p' := by
            refine ⟨?_, fun n ↦ ⟨by dsimp only [p']; split_ifs <;> exact (hp.2 _).1, ?_⟩⟩
            · dsimp only [p']; split_ifs with ha0
              · exact hp.1
              · simpa [show a = 0 by omega, ← hsrc_ab] using hp.1
            · dsimp only [p']; split_ifs with h1 h2 h3
              · exact (hp.2 n).2
              · omega
              · rw [show n + 1 + (b - a) = b by omega, ← hsrc_ab, show a = n + 1 by omega,
                  (hp.2 n).2]
              · rw [show n + 1 + (b - a) = n + (b - a) + 1 by omega, (hp.2 (n + (b - a))).2]
          have hprefix_le_a : ∀ m ≤ a, blockProd p' 0 m = blockProd p 0 m := fun m hm ↦ by
            induction m with
            | zero => rfl
            | succ t iht => rw [blockProd_succ, blockProd_succ, iht (by omega)]
                            dsimp only [p']; split_ifs <;> [rfl; omega]
          have hblock_p' : ∀ n ≥ a, blockProd p' 0 n = blockProd p 0 (n + (b - a)) := fun n hn ↦ by
            obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hn; clear hn
            induction r with
            | zero => rw [Nat.add_zero, hprefix_le_a a le_rfl, show a + (b - a) = b by omega,
                show b = a + (b - a) by omega, blockProd_add, Nat.zero_add, hprod_ab, mul_one]
            | succ t iht =>
              rw [← Nat.add_assoc, show a + t + 1 + (b - a) = (a + t + (b - a)) + 1 by omega,
                blockProd_succ, blockProd_succ, iht]
              dsimp only [p']; split_ifs <;> [omega; simp only [Nat.add_assoc]]
          have hp'_win : playColors p' ∈ W := by
            have hlift : ∀ (φ : ℕ → ℕ), StrictMono φ → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
                ∀ k, refutePrefixProd (playColors p') (ψ k) =
                  refutePrefixProd (playColors p) (φ (k + b)) := fun φ hφ ↦ by
              have hge : ∀ k, b ≤ φ (k + b) := fun k ↦
                Nat.le_trans (Nat.le_add_left b k) (hφ.id_le (k + b))
              refine ⟨fun k ↦ φ (k + b) - (b - a), fun x y hxy ↦ ?_, fun k ↦ ?_⟩
              · dsimp only; have := hφ (Nat.add_lt_add_right hxy b)
                have := hge x; have := hge y; omega
              · have := hge k; dsimp only
                rw [refutePrefixProd_eq_blockProd, refutePrefixProd_eq_blockProd,
                  hblock_p' _ (by omega),
                  show φ (k + b) - (b - a) + 1 + (b - a) = φ (k + b) + 1 by omega]
            rcases hwin with h1 | h2
            · obtain ⟨φ, hm, ha⟩ := (mem_etogW₁_iff _).mp h1; obtain ⟨ψ, hψm, hψe⟩ := hlift φ hm
              exact Or.inl ((mem_etogW₁_iff _).mpr ⟨ψ, hψm, fun x y hxy ↦ by
                dsimp only; rw [hψe, hψe]; exact ha (Nat.add_lt_add_right hxy b)⟩)
            · obtain ⟨φ, hm, hs⟩ := (mem_etogW₂_iff _).mp h2; obtain ⟨ψ, hψm, hψe⟩ := hlift φ hm
              exact Or.inr ((mem_etogW₂_iff _).mpr ⟨ψ, hψm, fun x y hxy ↦ by
                dsimp only; rw [hψe, hψe]; exact hs (Nat.add_lt_add_right hxy b)⟩)
          let j' := j - (b - a)
          have hprod' : blockProd p' i (j' - i) ≠ 1 := fun h1 ↦ hprod <| by
            have h1' : blockProd p 0 j = blockProd p 0 i := by
              rw [show j = j' + (b - a) by omega, ← hblock_p' j' (by omega),
                show j' = i + (j' - i) by omega, blockProd_add, Nat.zero_add, h1, mul_one,
                hprefix_le_a i hia]
            rw [show j = i + (j - i) by omega, blockProd_add, Nat.zero_add] at h1'
            exact mul_left_cancel (h1'.trans (mul_one _).symm)
          have hsrc' : (p' i).source = (p' j').source := by
            have hi : (p' i).source = (p i).source := by dsimp only [p']; split_ifs <;>
              [rfl; rw [show i = a by omega, show a + (b - a) = b by omega, hsrc_ab]]
            have hj : (p' j').source = (p j).source := by
              dsimp only [p']; split_ifs <;> [omega; rw [show j' + (b - a) = j by omega]]
            rw [hi, hj, hsrc]
          exact ih (j' - i) (by omega) p' i j' rfl hp'_play hp'_win (by omega) hsrc' hprod'
        · exact ih (b - a) (by omega) p a b rfl hp hwin hab hsrc_ab hprod_ab
      · push Not at hrep
        let L := j - i
        let C : Finset V := (Finset.Ico i j).image (fun k ↦ (p k).source)
        let σ : PositionalStrategy V RefuteColor := fun v ↦
          if hvC : ∃ k ∈ Finset.Ico i j, (p k).source = v then p hvC.choose
          else if hvP : ∃ k ≤ i, (p k).source = v then
            p (Nat.findGreatest (fun k ↦ (p k).source = v) i)
          else A.defaultEdge hSink v
        have hσ_leg : A.IsLegalPositionalStrategy .eve σ := fun v _ ↦ by
          dsimp only [σ]; split_ifs with hvC hvP
          · exact ⟨(hp.2 _).1, hvC.choose_spec.2⟩
          · exact ⟨(hp.2 _).1, Nat.findGreatest_spec (P := fun k ↦ (p k).source = v)
              hvP.choose_spec.1 hvP.choose_spec.2⟩
          · exact ⟨A.defaultEdge_mem hSink v, A.defaultEdge_source hSink v⟩
        have hσ_play := posPlay_isPlayFrom hBob hσ_leg s
        have hσ_leg_step : ∀ k : ℕ, posPlay σ s k = σ (posPlay σ s k).source := fun k ↦ by
          cases k <;> simp [posPlay_zero, posPlay_succ, (hσ_leg _ (hBob _)).2]
        have hσ_cycle : ∀ r ∈ Finset.Ico i j, σ (p r).source = p r := fun r hr ↦ by
          have hex : ∃ k ∈ Finset.Ico i j, (p k).source = (p r).source := ⟨r, hr, rfl⟩
          simp only [σ, hex, ↓reduceDIte]; congr 1
          have hr' := Finset.mem_Ico.mp hr; have hk₀ := Finset.mem_Ico.mp hex.choose_spec.1
          rcases lt_trichotomy hex.choose r with hlt | heq | hgt
          · exact (hrep hex.choose r hk₀.1 hlt hr'.2 hex.choose_spec.2).elim
          · exact heq
          · exact (hrep r hex.choose hr'.1 hgt hk₀.2 hex.choose_spec.2.symm).elim
        have hcycle_play : ∀ r₀ < L, ∀ m : ℕ,
            posPlay σ (p (i + r₀)).source m = p (i + (r₀ + m) % L) := fun r₀ hr₀ m ↦ by
          induction m with
          | zero => rw [posPlay_zero, Nat.add_zero, Nat.mod_eq_of_lt hr₀]
                    exact hσ_cycle (i + r₀) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
          | succ t ih =>
            rw [posPlay_succ, ih, ← (hp.2 (i + (r₀ + t) % L)).2]
            have hlt : (r₀ + t) % L < L := Nat.mod_lt _ (by omega)
            by_cases hlast : (r₀ + t) % L + 1 = L
            · have hmod : (r₀ + (t + 1)) % L = 0 := by
                rw [show r₀ + (t + 1) = ((r₀ + t) % L + 1) + L * ((r₀ + t) / L) by
                    have := Nat.mod_add_div (r₀ + t) L; omega,
                  hlast, Nat.add_mul_mod_self_left, Nat.mod_self]
              rw [show i + (r₀ + t) % L + 1 = j by omega, ← hsrc, hmod, Nat.add_zero]
              exact hσ_cycle i (Finset.mem_Ico.mpr ⟨le_rfl, hij⟩)
            · have hmod : (r₀ + (t + 1)) % L = (r₀ + t) % L + 1 := by
                rw [show r₀ + (t + 1) = (r₀ + t) + 1 by omega, ← Nat.mod_add_mod,
                  Nat.mod_eq_of_lt (by omega)]
              rw [show i + (r₀ + t) % L + 1 = i + ((r₀ + t) % L + 1) by omega, hmod]
              exact hσ_cycle (i + ((r₀ + t) % L + 1)) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
        let idx : V → ℕ := fun v ↦ Nat.findGreatest (fun k ↦ (p k).source = v) i
        have hreach_C : ∃ N ≤ i + 1, (posPlay σ s N).source ∈ C := by
          by_contra hno; push Not at hno
          have hbound : ∀ n ≤ i + 1, (∃ k ≤ i, (p k).source = (posPlay σ s n).source) ∧
              n ≤ idx (posPlay σ s n).source := fun n hn ↦ by
            induction n with
            | zero => rw [hσ_play.1]; exact ⟨⟨0, Nat.zero_le i, hp.1⟩, Nat.zero_le _⟩
            | succ m ih_m =>
              obtain ⟨hex_m, hm_le⟩ := ih_m (by omega)
              have hmNotC : (posPlay σ s m).source ∉ C := hno m (by omega)
              have hstep_m : posPlay σ s m = p (idx (posPlay σ s m).source) := by
                conv_lhs => rw [hσ_leg_step m]
                have hnotC' : ¬ ∃ k ∈ Finset.Ico i j, (p k).source = (posPlay σ s m).source :=
                  fun ⟨k, hk, hkq⟩ ↦ hmNotC (Finset.mem_image.mpr ⟨k, hk, hkq⟩)
                simp only [σ, hnotC', hex_m, ↓reduceDIte]; rfl
              have hidx_le : idx (posPlay σ s m).source ≤ i := Nat.findGreatest_le i
              have hidx_ne : idx (posPlay σ s m).source ≠ i := fun heqi ↦
                hmNotC (Finset.mem_image.mpr ⟨i, Finset.mem_Ico.mpr ⟨le_rfl, hij⟩,
                  heqi ▸ Nat.findGreatest_spec (P := fun k ↦ (p k).source = (posPlay σ s m).source)
                    hex_m.choose_spec.1 hex_m.choose_spec.2⟩)
              rw [(hσ_play.2 m).2, hstep_m, ← (hp.2 _).2]
              refine ⟨⟨idx (posPlay σ s m).source + 1, by omega, rfl⟩, ?_⟩
              have hfg : idx (posPlay σ s m).source + 1 ≤
                  idx (p (idx (posPlay σ s m).source + 1)).source :=
                Nat.le_findGreatest (show idx (posPlay σ s m).source + 1 ≤ i by omega) rfl
              omega
          obtain ⟨_, hle_i⟩ := hbound (i + 1) le_rfl
          have := Nat.findGreatest_le (P := fun k ↦ (p k).source = (posPlay σ s (i + 1)).source) i
          dsimp only [idx] at hle_i; omega
        obtain ⟨N, _, hNC⟩ := hreach_C
        obtain ⟨r, hr_ico, hr_eq⟩ := Finset.mem_image.mp hNC
        simp only [Finset.mem_Ico] at hr_ico
        let r₀ := r - i
        have hshift : ∀ m : ℕ, posPlay σ s (N + m) = p (i + (r₀ + m) % L) := fun m ↦ by
          induction m with
          | zero => rw [Nat.add_zero, hσ_leg_step N, ← hr_eq, show r = i + r₀ by omega]
                    simpa [posPlay_zero] using hcycle_play r₀ (by omega) 0
          | succ t ih_t =>
            rw [show N + (t + 1) = (N + t) + 1 by omega, posPlay_succ, ih_t]
            have hstep := hcycle_play r₀ (by omega) (t + 1)
            rwa [posPlay_succ, hcycle_play r₀ (by omega) t] at hstep
        refine ⟨σ, hσ_leg, periodic_tail_mem_etogUnion (N := N) (L := L) (by omega) (fun n ↦ ?_) ?_⟩
        · rw [hshift n, hshift (n % L), Nat.add_mod_mod]
        · exact blockProd_rotate_ne_one (p := p) (i := i) (by omega) hshift hprod
  exact hmain (j₀ - i₀) p i₀ j₀ rfl hp hwin hij₀ hsrc₀ hprod₀

/-- `etogW₁ ∪ etogW₂` is half-positional in every Bob-free finite sink-free arena (Section 5,
Additional remarks). -/
theorem etogUnion_halfPositionalBobFree : HalfPositionalBobFree (etogW₁ ∪ etogW₂) := by
  intro V hFinV A hSink hBob
  classical
  let _ := Fintype.ofFinite V
  let W : Set (ℕ → RefuteColor) := etogW₁ ∪ etogW₂
  have hW_pi : PrefixIndependent W := etogW₁_prefixIndependent.union etogW₂_prefixIndependent
  let CanWin : V → Prop := fun s ↦ ∃ p : ℕ → Edge V RefuteColor, A.IsPlayFrom s p ∧ playColors p ∈ W
  have hex_full : ∀ (Done : Finset V) (σ₀ : PositionalStrategy V RefuteColor),
      (∀ v ∈ Done, (σ₀ v).target ∈ Done) → (∀ v ∈ Done, σ₀ v ∈ A.edges ∧ (σ₀ v).source = v) →
      (∀ v ∈ Done, playColors (posPlay σ₀ v) ∈ W) →
      ∃ σ : PositionalStrategy V RefuteColor,
        A.IsLegalPositionalStrategy .eve σ ∧ ∀ s : V, CanWin s → playColors (posPlay σ s) ∈ W := by
    intro Done
    induction hcard : (Finset.univ \ Done).card using Nat.strong_induction_on generalizing Done with
    | ind k ih =>
      intro σ₀ hFwd hLeg₀ hWin₀
      have hDone_cl : ∀ v ∈ (Done : Set V), (σ₀ v).source = v ∧ (σ₀ v).target ∈ (Done : Set V) :=
        fun v hv ↦ ⟨(hLeg₀ v hv).2, hFwd v hv⟩
      by_cases hall : ∀ s : V, CanWin s → s ∈ Done
      · let σ : PositionalStrategy V RefuteColor := fun v ↦
          if v ∈ Done then σ₀ v else A.defaultEdge hSink v
        refine ⟨σ, fun v _ ↦ ?_, fun s hs ↦ ?_⟩
        · by_cases hv : v ∈ Done
          · simp only [σ, hv, ↓reduceIte]; exact hLeg₀ v hv
          · simp only [σ, hv, ↓reduceIte]
            exact ⟨A.defaultEdge_mem hSink v, A.defaultEdge_source hSink v⟩
        · rw [posPlay_congr_of_closed hDone_cl
            (fun w hw ↦ by simp [σ, Finset.mem_coe.mp hw]) (hall s hs)]; exact hWin₀ s (hall s hs)
      · push Not at hall
        obtain ⟨s₀, ⟨p₀, hp₀, hwin₀⟩, hs₀_notD⟩ := hall
        obtain ⟨σ_s, hσ_s_leg, hσ_s_win⟩ := exists_pos_win_of_play hSink hBob hp₀ hwin₀
        have hσ_s_play := posPlay_isPlayFrom hBob hσ_s_leg
        have hσ_s_step : ∀ m : ℕ, posPlay σ_s s₀ m = σ_s (posPlay σ_s s₀ m).source := fun m ↦ by
          cases m <;> simp [posPlay_zero, posPlay_succ, (hσ_s_leg _ (hBob _)).2]
        let O : Finset V := Finset.univ.filter fun v ↦ ∃ n : ℕ, (posPlay σ_s s₀ n).source = v
        have hs₀_O : s₀ ∈ O := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨0, (hσ_s_play s₀).1⟩⟩
        have hO_fwd : ∀ v ∈ O, (σ_s v).target ∈ O := fun v hv ↦ by
          obtain ⟨n, hn⟩ := (Finset.mem_filter.mp hv).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ⟨n + 1, by rw [((hσ_s_play s₀).2 n).2, hσ_s_step n, hn]⟩⟩
        have hO_win : ∀ v ∈ O, playColors (posPlay σ_s v) ∈ W := fun v hv ↦ by
          obtain ⟨n, hn⟩ := (Finset.mem_filter.mp hv).2
          have hshift : ∀ r : ℕ, posPlay σ_s s₀ (n + r) = posPlay σ_s v r := fun r ↦ by
            induction r with
            | zero => rw [Nat.add_zero, posPlay_zero, hσ_s_step n, hn]
            | succ t ih_t =>
              rw [show n + (t + 1) = (n + t) + 1 by omega, posPlay_succ, posPlay_succ, ih_t]
          have hdrop : dropWord n (playColors (posPlay σ_s s₀)) = playColors (posPlay σ_s v) :=
            funext fun r ↦ by rw [dropWord_apply, playColors_apply, playColors_apply, hshift r]
          have hw : prependWord (takeWord n (playColors (posPlay σ_s s₀)))
              (playColors (posPlay σ_s v)) ∈ W := by
            rwa [← hdrop, prependWord_takeWord_dropWord]
          exact (hW_pi (takeWord n (playColors (posPlay σ_s s₀)))
            (playColors (posPlay σ_s v))).mpr hw
        let σ₁ : PositionalStrategy V RefuteColor := fun v ↦ if v ∈ Done then σ₀ v else σ_s v
        let Done' := Done ∪ O
        have hFwd' : ∀ v ∈ Done', (σ₁ v).target ∈ Done' := fun v hv ↦ by
          by_cases hvD : v ∈ Done
          · simp only [σ₁, hvD, ↓reduceIte]; exact Finset.mem_union_left _ (hFwd v hvD)
          · simp only [σ₁, hvD, ↓reduceIte]
            exact Finset.mem_union_right _ (hO_fwd v ((Finset.mem_union.mp hv).resolve_left hvD))
        have hLeg' : ∀ v ∈ Done', σ₁ v ∈ A.edges ∧ (σ₁ v).source = v := fun v hv ↦ by
          by_cases hvD : v ∈ Done
          · simp only [σ₁, hvD, ↓reduceIte]; exact hLeg₀ v hvD
          · simp only [σ₁, hvD, ↓reduceIte]; exact hσ_s_leg v (hBob v)
        have hDone'_cl : ∀ v ∈ (Done' : Set V),
            (σ₁ v).source = v ∧ (σ₁ v).target ∈ (Done' : Set V) :=
          fun v hv ↦ ⟨(hLeg' v hv).2, hFwd' v hv⟩
        have hWin' : ∀ v ∈ Done', playColors (posPlay σ₁ v) ∈ W := fun v hv ↦ by
          by_cases hvD : v ∈ Done
          · rw [posPlay_congr_of_closed hDone_cl
              (fun w hw ↦ by simp [σ₁, Finset.mem_coe.mp hw]) hvD]; exact hWin₀ v hvD
          · have hvO := (Finset.mem_union.mp hv).resolve_left hvD
            by_cases hhit : ∃ n : ℕ, (posPlay σ_s v n).source ∈ Done
            · let N := Nat.find hhit
              have hN_in : (posPlay σ_s v N).source ∈ Done := Nat.find_spec hhit
              have hN_min : ∀ m < N, (posPlay σ_s v m).source ∉ Done :=
                fun m hm ↦ Nat.find_min hhit hm
              have hpre : ∀ m ≤ N, (posPlay σ₁ v m).source = (posPlay σ_s v m).source ∧
                  (m < N → posPlay σ₁ v m = posPlay σ_s v m) := fun m hm ↦ by
                induction m with
                | zero =>
                  have h0 : posPlay σ₁ v 0 = posPlay σ_s v 0 := by
                    simp only [posPlay_zero, σ₁, hvD, ↓reduceIte]
                  exact ⟨by rw [h0], fun _ ↦ h0⟩
                | succ r ih_r =>
                  have hr_eq : posPlay σ₁ v r = posPlay σ_s v r := (ih_r (by omega)).2 (by omega)
                  have hcl := Finset.mem_coe.mp (posPlay_closed hDone'_cl hv r).2
                  refine ⟨by rw [posPlay_succ, (hLeg' _ hcl).2, ((hσ_s_play v).2 r).2, hr_eq],
                    fun hr1_lt ↦ ?_⟩
                  have ht_notD : (posPlay σ_s v r).target ∉ Done :=
                    ((hσ_s_play v).2 r).2 ▸ hN_min (r + 1) hr1_lt
                  rw [posPlay_succ, posPlay_succ, hr_eq]; simp only [σ₁, ht_notD, ↓reduceIte]
              let u := (posPlay σ₁ v N).source
              have huD : u ∈ Done := by dsimp only [u]; rw [(hpre N le_rfl).1]; exact hN_in
              have hσ₁_step : ∀ k : ℕ, posPlay σ₁ v k = σ₁ (posPlay σ₁ v k).source := fun k ↦ by
                cases k with
                | zero => simp [posPlay_zero, (hLeg' v hv).2]
                | succ q => simp [posPlay_succ,
                    (hLeg' _ (Finset.mem_coe.mp (posPlay_closed hDone'_cl hv q).2)).2]
              have hpost : ∀ r : ℕ, posPlay σ₁ v (N + r) = posPlay σ₀ u r := fun r ↦ by
                induction r with
                | zero => rw [Nat.add_zero, posPlay_zero, hσ₁_step N]
                          change σ₁ u = σ₀ u; simp only [σ₁, huD, ↓reduceIte]
                | succ t ih_t =>
                  have ht_in := Finset.mem_coe.mp (posPlay_closed hDone_cl huD t).2
                  rw [show N + (t + 1) = (N + t) + 1 by omega, posPlay_succ, posPlay_succ, ih_t]
                  simp only [σ₁, ht_in, ↓reduceIte]
              have hdrop : dropWord N (playColors (posPlay σ₁ v)) = playColors (posPlay σ₀ u) :=
                funext fun r ↦ by rw [dropWord_apply, playColors_apply, playColors_apply, hpost r]
              have hw : prependWord (takeWord N (playColors (posPlay σ₁ v)))
                  (playColors (posPlay σ₀ u)) ∈ W :=
                (hW_pi (takeWord N (playColors (posPlay σ₁ v))) (playColors (posPlay σ₀ u))).mp
                  (hWin₀ u huD)
              rwa [← hdrop, prependWord_takeWord_dropWord] at hw
            · push Not at hhit
              have hsame : posPlay σ₁ v = posPlay σ_s v := funext fun n ↦ by
                induction n with
                | zero => simp only [posPlay_zero, σ₁, hvD, ↓reduceIte]
                | succ m ih_m =>
                  have hm_notD : (posPlay σ_s v m).target ∉ Done :=
                    ((hσ_s_play v).2 m).2 ▸ hhit (m + 1)
                  rw [posPlay_succ, posPlay_succ, ih_m]; simp only [σ₁, hm_notD, ↓reduceIte]
              rw [hsame]; exact hO_win v hvO
        have hlt_card : (Finset.univ \ Done').card < k := by
          rw [← hcard]; apply Finset.card_lt_card; rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.sdiff_subset_sdiff Finset.Subset.rfl Finset.subset_union_left,
            fun heq ↦ ?_⟩
          have hs₀_mem : s₀ ∈ Finset.univ \ Done :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_univ s₀, hs₀_notD⟩
          rw [← heq, Finset.mem_sdiff] at hs₀_mem
          exact hs₀_mem.2 (Finset.mem_union_right _ hs₀_O)
        exact ih (Finset.univ \ Done').card hlt_card Done' rfl σ₁ hFwd' hLeg' hWin'
  obtain ⟨σ, hσ_leg, hσ_win⟩ := hex_full ∅ (fun v ↦ A.defaultEdge hSink v)
    (by simp) (by simp) (by simp)
  refine ⟨σ, hσ_leg, fun s hs_notWin ↦ ?_⟩
  refine ⟨fun _ v ↦ A.defaultEdge hSink v, fun _ v hv ↦ by simp [hBob v] at hv,
    fun p hp _ hwin ↦ hs_notWin ?_⟩
  refine (A.isWinningPositionalStrategyFrom_eve_iff W σ s).mpr ⟨hσ_leg, fun q hq hfol ↦ ?_⟩
  rw [play_eq_posPlay hBob hq hfol]; exact hσ_win s ⟨p, hp, hwin⟩

end BobFreeLifting

end Papers.arxiv_2205_04508
