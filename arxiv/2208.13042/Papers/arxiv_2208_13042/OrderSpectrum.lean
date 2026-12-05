module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Pinzauti, Daniela Bubboloni, "Power
   Graphs of Finite Groups", arXiv:2208.13042, https://arxiv.org/abs/2208.13042. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Order.OrderType
public import Papers.arxiv_2208_13042.Reconstruction
public import Mathlib.GroupTheory.Perm.Cycle.Type

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.FinCases

/-!
# Order Spectrum Invariance for Directed and Undirected Power Graphs

This module formalizes Chapter 4 of Pinzauti–Bubboloni, *Power Graphs
of Finite Groups* (`arXiv:2208.13042`, dated `2022-08-27`; version tag `vN` unstated in staged
`SOURCE_LICENSE.txt`):

1. **The partial order on `◇`-classes**: `diamondClassLe` (`[y]_◇ ≤ [x]_◇` iff `x ◇ y` or
   `(x, y)` is an arc in `directedPowerGraph G`) and `diamondPartialOrder`, with bottom `⟦1⟧`.
2. **Minimal classes in `◇*`**: `diamondStar` and `IsMinimalDiamondStar`, characterizing minimal
   non-identity classes as classes of prime-order elements (`orderOf x = p`, size `p - 1`) and
   characterizing `p ∈ (orderOf x).primeFactors` via minimal classes below `⟦x⟧`.
3. **Order reconstruction from `directedPowerGraph`**: invariance of `1`, `diamondRel`,
   `Nat.card (diamondClass _)`, `diamondClassLe`, minimal classes, and `primeFactors` under
   `Digraph.Iso`, and recovery of `orderOf (φ x) = orderOf x` via the totient formula.
4. **Element-order spectrum theorems**: `directedPowerGraphIso_orderType_eq`
   (`\label{DPG-elementOrder}`, Cameron 2010 Prop. 1) and `powerGraphIso_orderType_eq`
   (Chapter 4 Corollary, Cameron 2010 Cor. 3).
5. **Worked `◇`-poset examples (`C_6 × C_2` and `S_4`)**: explicit structure of `(◇, ≤)` for
   `Multiplicative (ZMod 6 × ZMod 2)` and `Equiv.Perm (Fin 4)` (Figs. `\label{C_6xC_2leqRelation}`).
-/

@[expose] public section

namespace Papers.arxiv_2208_13042

/-! ### 1. The Partial Order on `◇`-Classes (`(\Diamond, \le)`) -/

section DiamondPartialOrder

variable {G : Type*} [Group G]

variable (G) in
/-- **Definition (Chapter 4)**: the partial order `[y]_◇ ≤ [x]_◇` on `Quotient (diamondSetoid G)`,
holding iff `diamondRel G x y` or `(directedPowerGraph G).Adj x y`. -/
def diamondClassLe : Quotient (diamondSetoid G) → Quotient (diamondSetoid G) → Prop :=
  Quotient.lift₂ (fun y x : G ↦ diamondRel G x y ∨ (directedPowerGraph G).Adj x y)
    fun _ _ _ _ hy hx ↦ by
      have step : ∀ {a₁ a₂ b₁ b₂ : G}, diamondRel G a₁ a₂ → diamondRel G b₁ b₂ →
          diamondRel G a₁ b₁ ∨ (directedPowerGraph G).Adj a₁ b₁ →
          diamondRel G a₂ b₂ ∨ (directedPowerGraph G).Adj a₂ b₂ := by
        rintro a₁ a₂ b₁ b₂ ha hb (hdia | harc)
        · exact Or.inl (diamondRel_trans (diamondRel_symm ha) (diamondRel_trans hdia hb))
        · by_cases hdia : diamondRel G a₁ b₁
          · exact Or.inl (diamondRel_trans (diamondRel_symm ha) (diamondRel_trans hdia hb))
          · exact Or.inr (diamondClass_arcs_uniform hdia harc ha hb).1
      exact propext ⟨step hx hy, step (diamondRel_symm hx) (diamondRel_symm hy)⟩

/-- Characterization of `diamondClassLe` on quotient representatives. -/
theorem diamondClassLe_mk_iff {x y : G} :
    diamondClassLe G ⟦y⟧ ⟦x⟧ ↔ diamondRel G x y ∨ (directedPowerGraph G).Adj x y := Iff.rfl

/-- Algebraic characterization of `diamondClassLe`: `[y]_◇ ≤ [x]_◇` iff `⟨y⟩ ≤ ⟨x⟩`. -/
theorem diamondClassLe_mk_iff_zpowers_le {x y : G} :
    diamondClassLe G ⟦y⟧ ⟦x⟧ ↔ Subgroup.zpowers y ≤ Subgroup.zpowers x := by
  rw [diamondClassLe_mk_iff, diamondRel_iff_zpowers_eq, directedPowerGraph_adj]
  refine ⟨?_, fun hle ↦ ?_⟩
  · rintro (heq | ⟨_, hyx⟩)
    · exact heq.symm.le
    · exact Subgroup.zpowers_le.mpr hyx
  · by_cases hxy : x = y
    · exact Or.inl (by rw [hxy])
    · exact Or.inr ⟨hxy, hle (Subgroup.mem_zpowers y)⟩

/-- Reflexivity of `diamondClassLe`. -/
theorem diamondClassLe_refl (c : Quotient (diamondSetoid G)) : diamondClassLe G c c := by
  obtain ⟨x, rfl⟩ := Quotient.exists_rep c; exact Or.inl (diamondRel_refl x)

/-- Antisymmetry of `diamondClassLe`. -/
theorem diamondClassLe_antisymm {a b : Quotient (diamondSetoid G)}
    (hab : diamondClassLe G a b) (hba : diamondClassLe G b a) : a = b := by
  obtain ⟨y, rfl⟩ := Quotient.exists_rep a
  obtain ⟨x, rfl⟩ := Quotient.exists_rep b
  rw [quotient_diamondSetoid_eq_iff]
  rw [diamondClassLe_mk_iff] at hab hba
  exact hab.elim diamondRel_symm fun hxy ↦ hba.elim id fun hyx ↦ Or.inr ⟨hyx, hxy⟩

/-- Transitivity of `diamondClassLe`. -/
theorem diamondClassLe_trans {a b c : Quotient (diamondSetoid G)}
    (hab : diamondClassLe G a b) (hbc : diamondClassLe G b c) : diamondClassLe G a c := by
  obtain ⟨x, rfl⟩ := Quotient.exists_rep a
  obtain ⟨y, rfl⟩ := Quotient.exists_rep b
  obtain ⟨z, rfl⟩ := Quotient.exists_rep c
  by_cases hxy : (⟦x⟧ : Quotient (diamondSetoid G)) = ⟦y⟧
  · rwa [hxy]
  · by_cases hyz : (⟦y⟧ : Quotient (diamondSetoid G)) = ⟦z⟧
    · rwa [← hyz]
    · by_cases hxz : (⟦x⟧ : Quotient (diamondSetoid G)) = ⟦z⟧
      · rw [hxz]; exact diamondClassLe_refl ⟦z⟧
      · rw [quotient_diamondSetoid_eq_iff] at hxy hyz hxz
        rw [diamondClassLe_mk_iff] at hab hbc ⊢
        have hzx_ne : z ≠ x := fun h ↦ hxz (h ▸ diamondRel_refl z)
        exact Or.inr (directedPowerGraph_adj_trans_of_ne hzx_ne
          (hbc.resolve_left fun h ↦ hyz (diamondRel_symm h))
          (hab.resolve_left fun h ↦ hxy (diamondRel_symm h)))

variable (G) in
/-- **Proposition (Chapter 4)**: the partial order structure on
`Quotient (diamondSetoid G)` induced by `diamondClassLe G`. -/
@[instance_reducible]
def diamondPartialOrder : PartialOrder (Quotient (diamondSetoid G)) where
  le := diamondClassLe G
  le_refl := diamondClassLe_refl
  le_trans _ _ _ := diamondClassLe_trans
  le_antisymm _ _ := diamondClassLe_antisymm

/-- The identity class `⟦1⟧` is the bottom element under `diamondClassLe`. -/
theorem diamondClassLe_one_left (c : Quotient (diamondSetoid G)) :
    diamondClassLe G ⟦(1 : G)⟧ c := by
  obtain ⟨x, rfl⟩ := Quotient.exists_rep c
  by_cases hx : x = 1
  · exact Or.inl (hx ▸ diamondRel_refl (1 : G))
  · exact Or.inr (directedPowerGraph_adj_one_right.mpr hx)

/-- Only `⟦1⟧` lies below `⟦1⟧` under `diamondClassLe`. -/
theorem diamondClassLe_one_right_iff {c : Quotient (diamondSetoid G)} :
    diamondClassLe G c ⟦(1 : G)⟧ ↔ c = ⟦(1 : G)⟧ :=
  ⟨fun h ↦ diamondClassLe_antisymm h (diamondClassLe_one_left c),
    fun h ↦ h ▸ diamondClassLe_refl ⟦(1 : G)⟧⟩

/-- `◇`-equivalent elements have the same order. -/
theorem diamondRel_orderOf_eq {x y : G} (h : diamondRel G x y) : orderOf x = orderOf y := by
  rw [← Nat.card_zpowers x, ← Nat.card_zpowers y, diamondRel_iff_zpowers_eq.mp h]

variable (G) in
/-- The cardinality `|[x]_◇|` lifted to `Quotient (diamondSetoid G)`. -/
noncomputable def diamondClassCard : Quotient (diamondSetoid G) → ℕ :=
  Quotient.lift (fun x : G ↦ Nat.card (diamondClass x)) fun a b h ↦ by
    have heq : diamondClass a = diamondClass b := Set.ext fun _ ↦
      ⟨fun hz ↦ diamondRel_trans (diamondRel_symm h) hz, fun hz ↦ diamondRel_trans h hz⟩
    rw [heq]

/-- Evaluation of `diamondClassCard` on a quotient representative. -/
@[simp]
theorem diamondClassCard_mk (x : G) : diamondClassCard G ⟦x⟧ = Nat.card (diamondClass x) := rfl

end DiamondPartialOrder

/-! ### 2. Minimal Classes in `◇*` and Prime Divisors of Element Orders -/

section MinimalDiamondClasses

variable {G : Type*} [Group G]

variable (G) in
/-- **Definition (Chapter 4)**: `diamondStar G` (`◇*`) is the set of non-identity `◇`-classes. -/
def diamondStar : Set (Quotient (diamondSetoid G)) := {c | c ≠ ⟦(1 : G)⟧}

/-- Membership characterization for `diamondStar`. -/
@[simp]
theorem mem_diamondStar_iff {c : Quotient (diamondSetoid G)} :
    c ∈ diamondStar G ↔ c ≠ ⟦(1 : G)⟧ :=
  Iff.rfl

variable (G) in
/-- `IsMinimalDiamondStar G c` asserts that `c` is minimal in `diamondStar G` under
`diamondClassLe G`. -/
def IsMinimalDiamondStar (c : Quotient (diamondSetoid G)) : Prop :=
  c ≠ ⟦(1 : G)⟧ ∧ ∀ d : Quotient (diamondSetoid G),
    d ≠ ⟦(1 : G)⟧ → diamondClassLe G d c → d = c

private lemma not_diamondRel_one_of_ne_one {x : G} (hx : x ≠ 1) :
    (⟦x⟧ : Quotient (diamondSetoid G)) ≠ ⟦(1 : G)⟧ := by
  rw [ne_eq, quotient_diamondSetoid_eq_iff, diamondRel_iff_zpowers_eq, Subgroup.zpowers_one_eq_bot]
  exact fun h ↦ hx (Subgroup.mem_bot.mp (h ▸ Subgroup.mem_zpowers x))

private lemma isOfFinOrder_of_zpow_eq_one {x : G} {m : ℤ} (hm : m ≠ 0) (hx : x ^ m = 1) :
    IsOfFinOrder x := by
  rw [isOfFinOrder_iff_pow_eq_one]
  refine ⟨m.natAbs, Int.natAbs_pos.mpr hm, ?_⟩
  rcases le_or_gt 0 m with hm_nn | hm_neg
  · rwa [← zpow_natCast, Int.natAbs_of_nonneg hm_nn]
  · rw [← zpow_natCast, Int.ofNat_natAbs_of_nonpos hm_neg.le, zpow_neg, hx, inv_one]

private lemma orderOf_pow_div_prime {x : G} {p : ℕ} (hx_pos : 0 < orderOf x) (hp : p.Prime)
    (hpdvd : p ∣ orderOf x) : orderOf (x ^ (orderOf x / p)) = p := by
  have hdvd : orderOf (x ^ (orderOf x / p)) ∣ p := orderOf_dvd_iff_pow_eq_one.mpr (by
    rw [← pow_mul, Nat.div_mul_cancel hpdvd, pow_orderOf_eq_one])
  refine ((Nat.dvd_prime hp).mp hdvd).resolve_left fun h1 ↦ ?_
  have hdiv : orderOf x ∣ orderOf x / p :=
    orderOf_dvd_iff_pow_eq_one.mpr (orderOf_eq_one_iff.mp h1)
  have hle := Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd hx_pos hpdvd) hp.pos) hdiv
  have hlt : orderOf x / p < orderOf x := Nat.div_lt_self hx_pos hp.one_lt
  omega

/-- **Chapter 4 Claim**: a `◇`-class `c` is minimal in `◇*` under `diamondClassLe` if and only
if `c = ⟦x⟧` for an element `x` of prime order `p`. -/
theorem isMinimalDiamondStar_iff {c : Quotient (diamondSetoid G)} :
    IsMinimalDiamondStar G c ↔ ∃ p : ℕ, ∃ x : G, c = ⟦x⟧ ∧ p.Prime ∧ orderOf x = p := by
  refine ⟨fun ⟨hc1, hmin⟩ ↦ ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := Quotient.exists_rep c
    have hx1 : x ≠ 1 := fun h ↦ hc1 (by rw [h])
    by_cases hfin : orderOf x = 0
    · exfalso
      have hx2_ne1 : x ^ 2 ≠ 1 := fun h ↦
        (orderOf_eq_zero_iff.mp hfin) (isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, h⟩)
      have hle : diamondClassLe G ⟦x ^ 2⟧ ⟦x⟧ := diamondClassLe_mk_iff_zpowers_le.mpr
        (Subgroup.zpowers_le.mpr (Subgroup.npow_mem_zpowers x 2))
      have heq := hmin ⟦x ^ 2⟧ (not_diamondRel_one_of_ne_one hx2_ne1) hle
      rw [quotient_diamondSetoid_eq_iff, diamondRel_iff_zpowers_eq] at heq
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (heq ▸ Subgroup.mem_zpowers x)
      have hpow1 : x ^ (2 * k - 1) = 1 := by
        rw [zpow_sub, zpow_mul, zpow_ofNat, hk, zpow_one, mul_inv_cancel]
      exact (orderOf_eq_zero_iff.mp hfin) (isOfFinOrder_of_zpow_eq_one (by omega) hpow1)
    · have hx_pos : 0 < orderOf x := Nat.pos_of_ne_zero hfin
      have hx_gt1 : 1 < orderOf x :=
        Nat.lt_of_le_of_ne hx_pos fun h ↦ hx1 (orderOf_eq_one_iff.mp h.symm)
      obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hx_gt1.ne'
      let y : G := x ^ (orderOf x / p)
      have hy_ord : orderOf y = p := orderOf_pow_div_prime hx_pos hp hpdvd
      have hy1 : y ≠ 1 := fun h ↦ by rw [h, orderOf_one] at hy_ord; exact hp.ne_one hy_ord.symm
      have hle : diamondClassLe G ⟦y⟧ ⟦x⟧ := diamondClassLe_mk_iff_zpowers_le.mpr
        (Subgroup.zpowers_le.mpr (Subgroup.npow_mem_zpowers x _))
      have heq := hmin ⟦y⟧ (not_diamondRel_one_of_ne_one hy1) hle
      rw [quotient_diamondSetoid_eq_iff] at heq
      exact ⟨p, x, rfl, hp, (diamondRel_orderOf_eq heq).symm.trans hy_ord⟩
  · rintro ⟨p, x, rfl, hp, hx_ord⟩
    have hx1 : x ≠ 1 := fun h ↦ by rw [h, orderOf_one] at hx_ord; exact hp.ne_one hx_ord.symm
    refine ⟨not_diamondRel_one_of_ne_one hx1, fun d hd1 hdle ↦ ?_⟩
    obtain ⟨y, rfl⟩ := Quotient.exists_rep d
    have hy1 : y ≠ 1 := fun h ↦ hd1 (by rw [h])
    rw [diamondClassLe_mk_iff_zpowers_le] at hdle
    have hy_dvd : orderOf y ∣ p :=
      hx_ord ▸ orderOf_dvd_of_mem_zpowers (hdle (Subgroup.mem_zpowers y))
    have hy_ord : orderOf y = p :=
      ((Nat.dvd_prime hp).mp hy_dvd).resolve_left fun h ↦ hy1 (orderOf_eq_one_iff.mp h)
    have hfin : Finite (Subgroup.zpowers x) :=
      (Nat.card_pos_iff.mp (by rw [Nat.card_zpowers, hx_ord]; exact hp.pos)).2
    have hzp_eq : Subgroup.zpowers y = Subgroup.zpowers x :=
      Subgroup.eq_of_le_of_card_ge hdle (by rw [Nat.card_zpowers, Nat.card_zpowers, hx_ord, hy_ord])
    exact quotient_diamondSetoid_eq_iff.mpr (diamondRel_iff_zpowers_eq.mpr hzp_eq)

/-- Every element in a minimal class of `◇*` has prime order. -/
theorem orderOf_prime_of_isMinimalDiamondStar {x : G} (hc : IsMinimalDiamondStar G ⟦x⟧) :
    (orderOf x).Prime := by
  obtain ⟨p, y, heq, hp, hy⟩ := isMinimalDiamondStar_iff.mp hc
  rw [quotient_diamondSetoid_eq_iff] at heq
  rwa [diamondRel_orderOf_eq heq, hy]

/-- **Chapter 4 Claim**: a minimal class `⟦x⟧` in `◇*` has cardinality `orderOf x - 1`. -/
theorem card_diamondClass_of_isMinimalDiamondStar [Finite G] {x : G}
    (hc : IsMinimalDiamondStar G ⟦x⟧) : Nat.card (diamondClass x) = orderOf x - 1 := by
  rw [card_diamondClass_eq_totient, Nat.totient_prime (orderOf_prime_of_isMinimalDiamondStar hc)]

/-- `diamondClassCard` form of `card_diamondClass_of_isMinimalDiamondStar`. -/
theorem diamondClassCard_of_isMinimalDiamondStar [Finite G] {c : Quotient (diamondSetoid G)}
    (hc : IsMinimalDiamondStar G c) :
    ∃ p : ℕ, p.Prime ∧ diamondClassCard G c = p - 1 ∧ ∀ x : G, c = ⟦x⟧ → orderOf x = p := by
  obtain ⟨p, x, rfl, hp, hx⟩ := isMinimalDiamondStar_iff.mp hc
  refine ⟨p, hp, ?_, fun y hy ↦ ?_⟩
  · rw [diamondClassCard_mk, card_diamondClass_of_isMinimalDiamondStar hc, hx]
  · rw [quotient_diamondSetoid_eq_iff] at hy
    exact (diamondRel_orderOf_eq hy).symm.trans hx

/-- **Chapter 4 Claim**: for any `x : G` in a finite group `G`, `p ∈ (orderOf x).primeFactors`
iff there exists a minimal class `c` in `◇*` with `c ≤ ⟦x⟧` and `|c| + 1 = p`. -/
theorem mem_primeFactors_orderOf_iff_exists_minimal [Finite G] (x : G) (p : ℕ) :
    p ∈ (orderOf x).primeFactors ↔
      ∃ c : Quotient (diamondSetoid G),
        IsMinimalDiamondStar G c ∧ diamondClassLe G c ⟦x⟧ ∧ diamondClassCard G c + 1 = p := by
  refine ⟨fun hp_mem ↦ ?_, ?_⟩
  · obtain ⟨hp, hpdvd, _⟩ := Nat.mem_primeFactors.mp hp_mem
    let y : G := x ^ (orderOf x / p)
    have hy_ord : orderOf y = p := orderOf_pow_div_prime (orderOf_pos x) hp hpdvd
    have hy_min : IsMinimalDiamondStar G ⟦y⟧ :=
      isMinimalDiamondStar_iff.mpr ⟨p, y, rfl, hp, hy_ord⟩
    refine ⟨⟦y⟧, hy_min, diamondClassLe_mk_iff_zpowers_le.mpr
      (Subgroup.zpowers_le.mpr (Subgroup.npow_mem_zpowers x _)), ?_⟩
    rw [diamondClassCard_mk, card_diamondClass_of_isMinimalDiamondStar hy_min, hy_ord,
      Nat.sub_add_cancel hp.one_lt.le]
  · rintro ⟨c, hc_min, hcle, hcard⟩
    obtain ⟨q, hq, _, hord⟩ := diamondClassCard_of_isMinimalDiamondStar hc_min
    obtain ⟨y, rfl⟩ := Quotient.exists_rep c
    have hqp : q = p := by have := hq.one_lt; omega
    subst hqp
    have hq_dvd : q ∣ orderOf x := by
      rw [diamondClassLe_mk_iff_zpowers_le] at hcle
      exact hord y rfl ▸ orderOf_dvd_of_mem_zpowers (hcle (Subgroup.mem_zpowers y))
    exact Nat.mem_primeFactors.mpr ⟨hq, hq_dvd, (orderOf_pos x).ne'⟩

end MinimalDiamondClasses

/-! ### 3. Order Reconstruction from Directed Power Graph Isomorphisms -/

section OrderReconstruction

/-- **Chapter 4 Totient Factorization Formula**: for any `n ≠ 0`,
`φ(n) = (∏ p ∈ n.primeFactors, p ^ (n.factorization p - 1)) * ∏ p ∈ n.primeFactors, (p - 1)`. -/
theorem totient_eq_prod_primeFactors_sub_one_mul {n : ℕ} (hn : n ≠ 0) :
    Nat.totient n =
      (∏ p ∈ n.primeFactors, p ^ (n.factorization p - 1)) * ∏ p ∈ n.primeFactors, (p - 1) := by
  let P : ℕ := ∏ p ∈ n.primeFactors, p
  let Q : ℕ := ∏ p ∈ n.primeFactors, (p - 1)
  have hP_pos : 0 < P := Finset.prod_pos fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).pos
  have hn_prod : n = (∏ p ∈ n.primeFactors, p ^ (n.factorization p - 1)) * P := by
    have hself := Nat.prod_factorization_pow_eq_self hn
    rw [Finsupp.prod, Nat.support_factorization] at hself
    conv_lhs => rw [← hself]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have hpos : 0 < n.factorization p := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd
      hn (Nat.dvd_of_mem_primeFactors hp)
    rw [← pow_succ, Nat.sub_add_cancel hpos]
  have htot : Nat.totient n * P = n * Q := Nat.totient_mul_prod_primeFactors n
  have htot' : Nat.totient n * P =
      ((∏ p ∈ n.primeFactors, p ^ (n.factorization p - 1)) * Q) * P := by
    calc Nat.totient n * P = n * Q := htot
      _ = ((∏ p ∈ n.primeFactors, p ^ (n.factorization p - 1)) * P) * Q := by rw [← hn_prod]
      _ = ((∏ p ∈ n.primeFactors, p ^ (n.factorization p - 1)) * Q) * P := by
        rw [mul_assoc, mul_comm P Q, ← mul_assoc]
  exact Nat.eq_of_mul_eq_mul_right hP_pos htot'

/-- **Chapter 4 Quotient Formula**: for any `n ≠ 0`,
`φ(n) / ∏ p ∈ n.primeFactors, (p - 1) = ∏ p ∈ n.primeFactors, p ^ (n.factorization p - 1)`. -/
theorem totient_div_prod_primeFactors_sub_one {n : ℕ} (hn : n ≠ 0) :
    Nat.totient n / (∏ p ∈ n.primeFactors, (p - 1)) =
      ∏ p ∈ n.primeFactors, p ^ (n.factorization p - 1) := by
  have hQ_pos : 0 < ∏ p ∈ n.primeFactors, (p - 1) :=
    Finset.prod_pos fun p hp ↦ Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors hp).one_lt
  rw [totient_eq_prod_primeFactors_sub_one_mul hn, Nat.mul_div_cancel _ hQ_pos]

/-- **Chapter 4 Exponent Recovery**: for `n ≠ 0` and `p ∈ n.primeFactors`, `n.factorization p`
equals `1 + (φ(n) / ∏ q ∈ n.primeFactors, (q - 1)).factorization p`. -/
theorem factorization_eq_factorization_totient_div_add_one {n p : ℕ} (hn : n ≠ 0)
    (hp : p ∈ n.primeFactors) :
    n.factorization p =
      (Nat.totient n / ∏ q ∈ n.primeFactors, (q - 1)).factorization p + 1 := by
  rw [totient_div_prod_primeFactors_sub_one hn]
  have hnz : ∀ q ∈ n.primeFactors, q ^ (n.factorization q - 1) ≠ 0 := fun q hq ↦
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors hq).ne_zero
  have happly : ∀ (s : Finset ℕ) (f : ℕ → ℕ →₀ ℕ), (∑ q ∈ s, f q) p = ∑ q ∈ s, f q p := by
    intro s f; classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finsupp.add_apply, ih, Finset.sum_insert ha]
  rw [Nat.factorization_prod hnz, happly]
  have hsum : (∑ q ∈ n.primeFactors, (q ^ (n.factorization q - 1)).factorization p) =
      n.factorization p - 1 := by
    rw [Finset.sum_eq_single p]
    · rw [(Nat.prime_of_mem_primeFactors hp).factorization_pow, Finsupp.single_eq_same]
    · intro q hq hqp
      rw [(Nat.prime_of_mem_primeFactors hq).factorization_pow, Finsupp.single_eq_of_ne hqp.symm]
    · intro hnp; exact (hnp hp).elim
  have hpos : 0 < n.factorization p :=
    (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)
  omega

/-- Positive integers with the same prime factors and the same Euler totient are equal. -/
theorem eq_of_primeFactors_eq_of_totient_eq {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hpf : m.primeFactors = n.primeFactors) (hphi : Nat.totient m = Nat.totient n) : m = n := by
  refine Nat.eq_of_factorization_eq hm hn fun p ↦ ?_
  by_cases hp : p ∈ n.primeFactors
  · rw [factorization_eq_factorization_totient_div_add_one hm (hpf ▸ hp),
      factorization_eq_factorization_totient_div_add_one hn hp, hpf, hphi]
  · have hzm : m.factorization p = 0 := by
      rw [← Finsupp.notMem_support_iff, Nat.support_factorization]; exact hpf ▸ hp
    have hzn : n.factorization p = 0 := by
      rw [← Finsupp.notMem_support_iff, Nat.support_factorization]; exact hp
    exact hzm.trans hzn.symm

section DigraphIsoInvariance

variable {G₁ G₂ : Type*} [Group G₁] [Group G₂]

/-- Every digraph isomorphism `(directedPowerGraph G₁).Iso (directedPowerGraph G₂)` maps `1` to
`1`. -/
theorem directedPowerGraphIso_map_one
    (φ : (directedPowerGraph G₁).Iso (directedPowerGraph G₂)) : φ 1 = 1 := by
  by_contra h
  have hadj2 : (directedPowerGraph G₂).Adj (φ 1) (φ (φ.symm 1)) := by
    rw [φ.apply_symm_apply]; exact directedPowerGraph_adj_one_right.mpr h
  have hadj1 : (directedPowerGraph G₁).Adj 1 (φ.symm 1) := φ.map_rel_iff.mp hadj2
  rw [directedPowerGraph_adj, Subgroup.zpowers_one_eq_bot, Subgroup.mem_bot] at hadj1
  exact hadj1.1 hadj1.2.symm

/-- Every digraph isomorphism `(directedPowerGraph G₁).Iso (directedPowerGraph G₂)` preserves and
reflects `diamondRel`. -/
theorem directedPowerGraphIso_diamondRel_iff
    (φ : (directedPowerGraph G₁).Iso (directedPowerGraph G₂)) (x y : G₁) :
    diamondRel G₂ (φ x) (φ y) ↔ diamondRel G₁ x y := by
  simp only [diamondRel_def, φ.injective.eq_iff, φ.map_rel_iff]

/-- Every digraph isomorphism `(directedPowerGraph G₁).Iso (directedPowerGraph G₂)` preserves
`Nat.card (diamondClass _)`. -/
theorem directedPowerGraphIso_card_diamondClass
    (φ : (directedPowerGraph G₁).Iso (directedPowerGraph G₂)) (x : G₁) :
    Nat.card (diamondClass (φ x)) = Nat.card (diamondClass x) := by
  refine (Nat.card_congr ?_).symm
  exact
    { toFun := fun ⟨u, hu⟩ ↦ ⟨φ u, (directedPowerGraphIso_diamondRel_iff φ x u).mpr hu⟩
      invFun := fun ⟨v, hv⟩ ↦ ⟨φ.symm v, by
        rw [mem_diamondClass_iff, ← directedPowerGraphIso_diamondRel_iff φ x (φ.symm v),
          φ.apply_symm_apply]
        exact hv⟩
      left_inv := fun ⟨u, _⟩ ↦ Subtype.ext (φ.symm_apply_apply u)
      right_inv := fun ⟨v, _⟩ ↦ Subtype.ext (φ.apply_symm_apply v) }

/-- The bijection between `◇`-class quotients induced by a digraph isomorphism. -/
def directedPowerGraphQuotientEquiv
    (φ : (directedPowerGraph G₁).Iso (directedPowerGraph G₂)) :
    Quotient (diamondSetoid G₁) ≃ Quotient (diamondSetoid G₂) :=
  Quotient.congr φ.toEquiv fun x y ↦ (directedPowerGraphIso_diamondRel_iff φ x y).symm

/-- Evaluation of `directedPowerGraphQuotientEquiv` on a quotient class. -/
@[simp]
theorem directedPowerGraphQuotientEquiv_mk
    (φ : (directedPowerGraph G₁).Iso (directedPowerGraph G₂)) (x : G₁) :
    directedPowerGraphQuotientEquiv φ ⟦x⟧ = ⟦φ x⟧ := rfl

/-- `directedPowerGraphQuotientEquiv` is an order isomorphism for `diamondClassLe`. -/
theorem directedPowerGraphQuotientEquiv_le_iff
    (φ : (directedPowerGraph G₁).Iso (directedPowerGraph G₂))
    (a b : Quotient (diamondSetoid G₁)) :
    diamondClassLe G₂ (directedPowerGraphQuotientEquiv φ a)
        (directedPowerGraphQuotientEquiv φ b) ↔ diamondClassLe G₁ a b := by
  obtain ⟨y, rfl⟩ := Quotient.exists_rep a
  obtain ⟨x, rfl⟩ := Quotient.exists_rep b
  rw [directedPowerGraphQuotientEquiv_mk, directedPowerGraphQuotientEquiv_mk, diamondClassLe_mk_iff,
    diamondClassLe_mk_iff, directedPowerGraphIso_diamondRel_iff φ x y, φ.map_rel_iff]

/-- `directedPowerGraphQuotientEquiv` preserves `diamondClassCard`. -/
theorem directedPowerGraphQuotientEquiv_diamondClassCard
    (φ : (directedPowerGraph G₁).Iso (directedPowerGraph G₂))
    (c : Quotient (diamondSetoid G₁)) :
    diamondClassCard G₂ (directedPowerGraphQuotientEquiv φ c) = diamondClassCard G₁ c := by
  obtain ⟨x, rfl⟩ := Quotient.exists_rep c
  exact directedPowerGraphIso_card_diamondClass φ x

/-- `directedPowerGraphQuotientEquiv` preserves and reflects `IsMinimalDiamondStar`. -/
theorem directedPowerGraphQuotientEquiv_isMinimalDiamondStar_iff
    (φ : (directedPowerGraph G₁).Iso (directedPowerGraph G₂))
    (c : Quotient (diamondSetoid G₁)) :
    IsMinimalDiamondStar G₂ (directedPowerGraphQuotientEquiv φ c) ↔ IsMinimalDiamondStar G₁ c := by
  let e := directedPowerGraphQuotientEquiv φ
  have he1 : e ⟦(1 : G₁)⟧ = ⟦(1 : G₂)⟧ := by
    rw [directedPowerGraphQuotientEquiv_mk, directedPowerGraphIso_map_one φ]
  refine ⟨fun ⟨hc1, hmin⟩ ↦ ⟨fun h ↦ hc1 (h ▸ he1), fun d hd1 hdle ↦ ?_⟩,
      fun ⟨hc1, hmin⟩ ↦ ⟨fun h ↦ hc1 (e.injective (h.trans he1.symm)), fun d hd1 hdle ↦ ?_⟩⟩
  · exact e.injective (hmin (e d) (fun h ↦ hd1 (e.injective (h.trans he1.symm)))
      ((directedPowerGraphQuotientEquiv_le_iff φ d c).mpr hdle))
  · obtain ⟨d₀, rfl⟩ := e.surjective d
    rw [hmin d₀ (fun h ↦ hd1 (h ▸ he1)) ((directedPowerGraphQuotientEquiv_le_iff φ d₀ c).mp hdle)]

/-- For finite groups, a digraph isomorphism `(directedPowerGraph G₁).Iso (directedPowerGraph G₂)`
preserves `(orderOf _).primeFactors`. -/
theorem directedPowerGraphIso_primeFactors_orderOf_eq [Finite G₁] [Finite G₂]
    (φ : (directedPowerGraph G₁).Iso (directedPowerGraph G₂)) (x : G₁) :
    (orderOf (φ x)).primeFactors = (orderOf x).primeFactors := by
  ext p
  rw [mem_primeFactors_orderOf_iff_exists_minimal, mem_primeFactors_orderOf_iff_exists_minimal]
  let e := directedPowerGraphQuotientEquiv φ
  refine ⟨fun ⟨c, hmin, hle, hcard⟩ ↦ ?_, fun ⟨c, hmin, hle, hcard⟩ ↦ ?_⟩
  · obtain ⟨c₀, rfl⟩ := e.surjective c
    exact ⟨c₀, (directedPowerGraphQuotientEquiv_isMinimalDiamondStar_iff φ c₀).mp hmin,
      (directedPowerGraphQuotientEquiv_le_iff φ c₀ ⟦x⟧).mp hle,
      (directedPowerGraphQuotientEquiv_diamondClassCard φ c₀) ▸ hcard⟩
  · exact ⟨e c, (directedPowerGraphQuotientEquiv_isMinimalDiamondStar_iff φ c).mpr hmin,
      (directedPowerGraphQuotientEquiv_le_iff φ c ⟦x⟧).mpr hle,
      (directedPowerGraphQuotientEquiv_diamondClassCard φ c).symm ▸ hcard⟩

/-- **Chapter 4 Main Order-Reconstruction Step**: for finite groups `G₁` and `G₂`, every digraph
isomorphism `φ : (directedPowerGraph G₁).Iso (directedPowerGraph G₂)` preserves element orders. -/
theorem directedPowerGraphIso_orderOf_eq [Finite G₁] [Finite G₂]
    (φ : (directedPowerGraph G₁).Iso (directedPowerGraph G₂)) (x : G₁) :
    orderOf (φ x) = orderOf x := by
  have hphi : Nat.totient (orderOf (φ x)) = Nat.totient (orderOf x) := by
    rw [← card_diamondClass_eq_totient, ← card_diamondClass_eq_totient]
    exact directedPowerGraphIso_card_diamondClass φ x
  exact eq_of_primeFactors_eq_of_totient_eq (orderOf_pos (φ x)).ne' (orderOf_pos x).ne'
    (directedPowerGraphIso_primeFactors_orderOf_eq φ x) hphi

end DigraphIsoInvariance

end OrderReconstruction

/-! ### 4. Element-Order Spectrum Invariance (`\label{DPG-elementOrder}` and Corollary) -/

section OrderSpectrumTheorems

variable {G₁ G₂ : Type*} [Group G₁] [Group G₂] [Finite G₁] [Finite G₂]

/-- **Proposition (`\label{DPG-elementOrder}`, Cameron 2010 Proposition 1)**: if
`directedPowerGraph G₁` and `directedPowerGraph G₂` are isomorphic, then `Monoid.orderType G₁ =
Monoid.orderType G₂`. -/
theorem directedPowerGraphIso_orderType_eq
    (hiso : Nonempty ((directedPowerGraph G₁).Iso (directedPowerGraph G₂))) :
    Monoid.orderType G₁ = Monoid.orderType G₂ := by
  obtain ⟨φ⟩ := hiso
  funext n
  rw [Monoid.orderType_def, Monoid.orderType_def]
  exact Nat.card_congr
    { toFun := fun ⟨x, hx⟩ ↦ ⟨φ x, by
        rw [Monoid.mem_orderSlice_iff] at hx ⊢
        rw [directedPowerGraphIso_orderOf_eq φ x, hx]⟩
      invFun := fun ⟨y, hy⟩ ↦ ⟨φ.symm y, by
        rw [Monoid.mem_orderSlice_iff] at hy ⊢
        rw [← directedPowerGraphIso_orderOf_eq φ (φ.symm y), φ.apply_symm_apply, hy]⟩
      left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (φ.symm_apply_apply x)
      right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (φ.apply_symm_apply y) }

/-- **Proposition (`\label{DPG-elementOrder}`, cardinality form)**: if `directedPowerGraph G₁`
and `directedPowerGraph G₂` are isomorphic, then for every `n : ℕ`, `G₁` and `G₂` have the same
number of elements of order `n`. -/
theorem directedPowerGraphIso_card_orderOf_eq
    (hiso : Nonempty ((directedPowerGraph G₁).Iso (directedPowerGraph G₂))) (n : ℕ) :
    Nat.card {x : G₁ | orderOf x = n} = Nat.card {y : G₂ | orderOf y = n} :=
  congr_fun (directedPowerGraphIso_orderType_eq hiso) n

/-- **Corollary (Chapter 4, `\cite[Corollary 3]{Cameron_2}`)**: two finite groups with
isomorphic undirected power graphs have the same order type: `Monoid.orderType G₁ =
Monoid.orderType G₂`. -/
theorem powerGraphIso_orderType_eq
    (hiso : Nonempty (Group.powerGraph G₁ ≃g Group.powerGraph G₂)) :
    Monoid.orderType G₁ = Monoid.orderType G₂ :=
  directedPowerGraphIso_orderType_eq (powerGraphIso_implies_directedPowerGraphIso hiso)

/-- **Corollary (Chapter 4, `\cite[Corollary 3]{Cameron_2}`, cardinality form)**: two finite
groups with isomorphic undirected power graphs have the same number of elements of each order. -/
theorem powerGraphIso_card_orderOf_eq
    (hiso : Nonempty (Group.powerGraph G₁ ≃g Group.powerGraph G₂)) (n : ℕ) :
    Nat.card {x : G₁ | orderOf x = n} = Nat.card {y : G₂ | orderOf y = n} :=
  congr_fun (powerGraphIso_orderType_eq hiso) n

/-- Two finite groups with isomorphic undirected power graphs also have the same exponent type. -/
theorem powerGraphIso_exponentType_eq
    (hiso : Nonempty (Group.powerGraph G₁ ≃g Group.powerGraph G₂)) :
    Monoid.exponentType G₁ = Monoid.exponentType G₂ :=
  Group.orderType_eq_iff_exponentType_eq.mp (powerGraphIso_orderType_eq hiso)

end OrderSpectrumTheorems

/-! ### 5. Worked `◇`-Poset Examples (`C_6 × C_2` and `S_4`, Lines 3747–3757) -/

section WorkedDiamondPosetExamples

private lemma mem_zpowers_iff_exists_fin_pow {G : Type*} [Group G] {n : ℕ} (hn : 0 < n)
    (hpow : ∀ x : G, x ^ n = 1) (x y : G) :
    y ∈ Subgroup.zpowers x ↔ ∃ k : Fin n, x ^ k.1 = y := by
  refine ⟨fun ⟨m, hm⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ⟨(k.1 : ℤ), by simpa using hk⟩⟩
  have hm' : x ^ m = y := hm
  have hord_dvd : orderOf x ∣ n := orderOf_dvd_iff_pow_eq_one.mpr (hpow x)
  have hord_pos : 0 < orderOf x := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hord_dvd; omega
  have hord_le : orderOf x ≤ n := Nat.le_of_dvd hn hord_dvd
  have h0 : 0 ≤ m % (orderOf x : ℤ) := Int.emod_nonneg m (by omega)
  have hlt : m % (orderOf x : ℤ) < orderOf x := Int.emod_lt_of_pos m (by omega)
  refine ⟨⟨(m % (orderOf x : ℤ)).toNat, by omega⟩, ?_⟩
  rw [← zpow_natCast, Int.toNat_of_nonneg h0, zpow_mod_orderOf, hm']

private lemma c6c2_pow_six (x : Multiplicative (ZMod 6 × ZMod 2)) : x ^ 6 = 1 := by
  obtain ⟨a, rfl⟩ : ∃ a : ZMod 6 × ZMod 2, Multiplicative.ofAdd a = x := ⟨x.toAdd, rfl⟩
  rw [← ofAdd_nsmul]
  congr 1
  revert a
  decide

private lemma c6c2_mem_zpowers_iff (x y : Multiplicative (ZMod 6 × ZMod 2)) :
    y ∈ Subgroup.zpowers x ↔ ∃ k : Fin 6, x ^ k.1 = y :=
  mem_zpowers_iff_exists_fin_pow (by decide) c6c2_pow_six x y

private lemma c6c2_orderOf_dvd_six (x : Multiplicative (ZMod 6 × ZMod 2)) :
    orderOf x ∣ 6 :=
  orderOf_dvd_iff_pow_eq_one.mpr (c6c2_pow_six x)

private lemma c6c2_orderOf_cases (x : Multiplicative (ZMod 6 × ZMod 2)) :
    orderOf x = 1 ∨ orderOf x = 2 ∨ orderOf x = 3 ∨ orderOf x = 6 := by
  have hdvd := c6c2_orderOf_dvd_six x
  have hle := Nat.le_of_dvd (by decide) hdvd
  have hpos := orderOf_pos x
  interval_cases h : orderOf x
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · simp at hdvd
  · simp at hdvd
  · exact Or.inr (Or.inr (Or.inr rfl))

private lemma c6c2_isMinimalDiamondStar_iff (x : Multiplicative (ZMod 6 × ZMod 2)) :
    IsMinimalDiamondStar (Multiplicative (ZMod 6 × ZMod 2)) ⟦x⟧ ↔
      orderOf x = 2 ∨ orderOf x = 3 := by
  rw [isMinimalDiamondStar_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨p, y, heq, hp, hy⟩
    rw [quotient_diamondSetoid_eq_iff] at heq
    rw [diamondRel_orderOf_eq heq, hy]
    rcases hy ▸ c6c2_orderOf_cases y with h1 | h2 | h3 | h6
    · exact (hp.ne_one h1).elim
    · exact Or.inl h2
    · exact Or.inr h3
    · exact absurd (h6 ▸ hp) (by decide)
  · intro hord
    rcases hord with h2 | h3
    · exact ⟨2, x, rfl, Nat.prime_two, h2⟩
    · exact ⟨3, x, rfl, Nat.prime_three, h3⟩

private def c6c2DiamondB (x y : Multiplicative (ZMod 6 × ZMod 2)) : Bool :=
  decide ((∃ k : Fin 6, x ^ k.1 = y) ∧ (∃ k : Fin 6, y ^ k.1 = x))

private lemma c6c2_diamondRel_iff_b (x y : Multiplicative (ZMod 6 × ZMod 2)) :
    diamondRel (Multiplicative (ZMod 6 × ZMod 2)) x y ↔ c6c2DiamondB x y = true := by
  rw [diamondRel_iff_zpowers_eq, le_antisymm_iff, Subgroup.zpowers_le, Subgroup.zpowers_le,
    c6c2_mem_zpowers_iff, c6c2_mem_zpowers_iff]
  simp [c6c2DiamondB, and_comm]

private def c6c2Reps : List (Multiplicative (ZMod 6 × ZMod 2)) :=
  [1, Multiplicative.ofAdd (3, 0), Multiplicative.ofAdd (0, 1), Multiplicative.ofAdd (3, 1),
    Multiplicative.ofAdd (2, 0), Multiplicative.ofAdd (1, 0), Multiplicative.ofAdd (1, 1),
    Multiplicative.ofAdd (2, 1)]

private lemma c6c2Reps_len : c6c2Reps.length = 8 := rfl

private lemma c6c2Reps_pair_ne :
    ∀ i j : Fin 8, i ≠ j →
      c6c2DiamondB (c6c2Reps.get (i.cast c6c2Reps_len.symm))
        (c6c2Reps.get (j.cast c6c2Reps_len.symm)) = false := by
  decide

private lemma c6c2Reps_cover :
    ∀ x : ZMod 6 × ZMod 2,
      ∃ i : Fin 8, c6c2DiamondB (Multiplicative.ofAdd x)
        (c6c2Reps.get (i.cast c6c2Reps_len.symm)) = true := by
  decide

/-- **Chapter 4 Example (`C_6 × C_2`, Fig. `\label{C_6xC_2leqRelation}`, lines 3750–3756)**:
`Quotient (diamondSetoid (Multiplicative (ZMod 6 × ZMod 2)))` has `8` classes: the identity,
`4` minimal `◇*`-classes (`3` involution classes of size `1` and `1` order-`3` class of size
`2`), and `3` order-`6` classes (`⟦(1,0)⟧`, `⟦(1,1)⟧`, `⟦(2,1)⟧`), each of which lies above the
order-`3` class `⟦(2,0)⟧` and a unique involution class. -/
theorem c6ProdC2_diamondPoset_example :
    let G := Multiplicative (ZMod 6 × ZMod 2)
    let t : Quotient (diamondSetoid G) := ⟦Multiplicative.ofAdd (2, 0)⟧
    let i₁ : Quotient (diamondSetoid G) := ⟦Multiplicative.ofAdd (3, 0)⟧
    let i₂ : Quotient (diamondSetoid G) := ⟦Multiplicative.ofAdd (0, 1)⟧
    let i₃ : Quotient (diamondSetoid G) := ⟦Multiplicative.ofAdd (3, 1)⟧
    Nat.card (Quotient (diamondSetoid G)) = 8 ∧
      (∀ c : Quotient (diamondSetoid G),
        IsMinimalDiamondStar G c ↔ c = i₁ ∨ c = i₂ ∨ c = i₃ ∨ c = t) ∧
      diamondClassCard G i₁ = 1 ∧ diamondClassCard G i₂ = 1 ∧
      diamondClassCard G i₃ = 1 ∧ diamondClassCard G t = 2 ∧
      (∀ x : G, (⟦x⟧ : Quotient (diamondSetoid G)) ≠ ⟦(1 : G)⟧ →
        ¬ IsMinimalDiamondStar G ⟦x⟧ →
        orderOf x = 6 ∧ diamondClassCard G ⟦x⟧ = 2 ∧
          diamondClassLe G t ⟦x⟧ ∧
          (∃! i : Quotient (diamondSetoid G),
            IsMinimalDiamondStar G i ∧ diamondClassCard G i = 1 ∧
              diamondClassLe G i ⟦x⟧)) := by
  classical
  intro G t i₁ i₂ i₃
  let f : Fin 8 → Quotient (diamondSetoid G) := fun k ↦
    Quotient.mk (diamondSetoid G) (c6c2Reps.get (k.cast c6c2Reps_len.symm))
  have hf_bij : Function.Bijective f := by
    refine ⟨fun a b hab ↦ ?_, fun c ↦ ?_⟩
    · by_contra hne
      have hd : diamondRel G (c6c2Reps.get (a.cast c6c2Reps_len.symm))
          (c6c2Reps.get (b.cast c6c2Reps_len.symm)) := Quotient.exact hab
      have hb := (c6c2_diamondRel_iff_b _ _).mp hd
      rw [c6c2Reps_pair_ne a b hne] at hb
      cases hb
    · obtain ⟨x, rfl⟩ := Quotient.exists_rep c
      obtain ⟨k, hk⟩ := c6c2Reps_cover x.toAdd
      exact ⟨k, Quotient.sound (diamondRel_symm ((c6c2_diamondRel_iff_b _ _).mpr hk))⟩
  have hcard : Nat.card (Quotient (diamondSetoid G)) = 8 := by
    rw [← Nat.card_fin 8]
    exact (Nat.card_congr (Equiv.ofBijective f hf_bij)).symm
  have hord2 : ∀ a : ZMod 6 × ZMod 2, a ≠ 0 → 2 • a = 0 →
      orderOf (Multiplicative.ofAdd a : G) = 2 := by
    intro a ha0 ha2
    have ha1 : (Multiplicative.ofAdd a : G) ≠ 1 := fun h ↦ ha0 (Multiplicative.ofAdd.injective h)
    have hsq : (Multiplicative.ofAdd a : G) ^ 2 = 1 := by rw [← ofAdd_nsmul, ha2]; rfl
    exact orderOf_eq_prime hsq ha1
  have hord6_of : ∀ a : ZMod 6 × ZMod 2, 2 • a ≠ 0 → 3 • a ≠ 0 →
      orderOf (Multiplicative.ofAdd a : G) = 6 := by
    intro a ha2 ha3
    rcases c6c2_orderOf_cases (Multiplicative.ofAdd a) with h1 | h2 | h3 | h6
    · exfalso; apply ha2
      have ha0 : a = 0 := Multiplicative.ofAdd.injective (orderOf_eq_one_iff.mp h1)
      rw [ha0, smul_zero]
    · exfalso; apply ha2
      have hsq : (Multiplicative.ofAdd a : G) ^ 2 = 1 := by
        have hpow := pow_orderOf_eq_one (Multiplicative.ofAdd a : G)
        rwa [h2] at hpow
      rw [← ofAdd_nsmul] at hsq
      exact Multiplicative.ofAdd.injective hsq
    · exfalso; apply ha3
      have hcb : (Multiplicative.ofAdd a : G) ^ 3 = 1 := by
        have hpow := pow_orderOf_eq_one (Multiplicative.ofAdd a : G)
        rwa [h3] at hpow
      rw [← ofAdd_nsmul] at hcb
      exact Multiplicative.ofAdd.injective hcb
    · exact h6
  have hi₁_ord : orderOf (Multiplicative.ofAdd (3, 0) : G) = 2 := hord2 _ (by decide) (by decide)
  have hi₂_ord : orderOf (Multiplicative.ofAdd (0, 1) : G) = 2 := hord2 _ (by decide) (by decide)
  have hi₃_ord : orderOf (Multiplicative.ofAdd (3, 1) : G) = 2 := hord2 _ (by decide) (by decide)
  have ht_ord : orderOf (Multiplicative.ofAdd (2, 0) : G) = 3 := by
    have hne : (Multiplicative.ofAdd (2, 0) : G) ≠ 1 := fun h ↦ by
      have : ((2, 0) : ZMod 6 × ZMod 2) = 0 := Multiplicative.ofAdd.injective h
      revert this; decide
    have hcb : (Multiplicative.ofAdd (2, 0) : G) ^ 3 = 1 := by
      rw [← ofAdd_nsmul]; congr 1
    exact orderOf_eq_prime hcb hne
  have hs₁_ord : orderOf (Multiplicative.ofAdd (1, 0) : G) = 6 :=
    hord6_of _ (by decide) (by decide)
  have hs₂_ord : orderOf (Multiplicative.ofAdd (1, 1) : G) = 6 :=
    hord6_of _ (by decide) (by decide)
  have hs₃_ord : orderOf (Multiplicative.ofAdd (2, 1) : G) = 6 :=
    hord6_of _ (by decide) (by decide)
  have hi₁_min : IsMinimalDiamondStar G i₁ :=
    (c6c2_isMinimalDiamondStar_iff _).mpr (Or.inl hi₁_ord)
  have hi₂_min : IsMinimalDiamondStar G i₂ :=
    (c6c2_isMinimalDiamondStar_iff _).mpr (Or.inl hi₂_ord)
  have hi₃_min : IsMinimalDiamondStar G i₃ :=
    (c6c2_isMinimalDiamondStar_iff _).mpr (Or.inl hi₃_ord)
  have ht_min : IsMinimalDiamondStar G t :=
    (c6c2_isMinimalDiamondStar_iff _).mpr (Or.inr ht_ord)
  have hi₁_f : i₁ = f 1 := rfl
  have hi₂_f : i₂ = f 2 := rfl
  have hi₃_f : i₃ = f 3 := rfl
  have ht_f : t = f 4 := rfl
  have hmin_iff : ∀ c : Quotient (diamondSetoid G),
      IsMinimalDiamondStar G c ↔ c = i₁ ∨ c = i₂ ∨ c = i₃ ∨ c = t := by
    intro c
    obtain ⟨k, rfl⟩ := hf_bij.2 c
    have not_min_of_six : ∀ {m : Fin 8} {a : ZMod 6 × ZMod 2},
        f m = ⟦Multiplicative.ofAdd a⟧ → orderOf (Multiplicative.ofAdd a : G) = 6 →
        m ≠ 1 → m ≠ 2 → m ≠ 3 → m ≠ 4 →
        (IsMinimalDiamondStar G (f m) ↔
          f m = i₁ ∨ f m = i₂ ∨ f m = i₃ ∨ f m = t) := by
      intro m a hfm ha6 hm1 hm2 hm3 hm4
      refine ⟨fun hmin ↦ ?_, fun h ↦ ?_⟩
      · rw [hfm, c6c2_isMinimalDiamondStar_iff] at hmin; omega
      · rcases h with h | h | h | h
        · exact absurd (hf_bij.1 (h.trans hi₁_f)) hm1
        · exact absurd (hf_bij.1 (h.trans hi₂_f)) hm2
        · exact absurd (hf_bij.1 (h.trans hi₃_f)) hm3
        · exact absurd (hf_bij.1 (h.trans ht_f)) hm4
    fin_cases k
    · constructor
      · intro hc; exact (hc.1 rfl).elim
      · rintro (h | h | h | h)
        · exact absurd (hf_bij.1 (h.trans hi₁_f)) (by decide)
        · exact absurd (hf_bij.1 (h.trans hi₂_f)) (by decide)
        · exact absurd (hf_bij.1 (h.trans hi₃_f)) (by decide)
        · exact absurd (hf_bij.1 (h.trans ht_f)) (by decide)
    · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ hi₁_min⟩
    · exact ⟨fun _ ↦ Or.inr (Or.inl rfl), fun _ ↦ hi₂_min⟩
    · exact ⟨fun _ ↦ Or.inr (Or.inr (Or.inl rfl)), fun _ ↦ hi₃_min⟩
    · exact ⟨fun _ ↦ Or.inr (Or.inr (Or.inr rfl)), fun _ ↦ ht_min⟩
    · exact not_min_of_six rfl hs₁_ord (by decide) (by decide) (by decide) (by decide)
    · exact not_min_of_six rfl hs₂_ord (by decide) (by decide) (by decide) (by decide)
    · exact not_min_of_six rfl hs₃_ord (by decide) (by decide) (by decide) (by decide)
  have hcard_i₁ : diamondClassCard G i₁ = 1 := by
    rw [diamondClassCard_mk, card_diamondClass_eq_totient, hi₁_ord]; decide
  have hcard_i₂ : diamondClassCard G i₂ = 1 := by
    rw [diamondClassCard_mk, card_diamondClass_eq_totient, hi₂_ord]; decide
  have hcard_i₃ : diamondClassCard G i₃ = 1 := by
    rw [diamondClassCard_mk, card_diamondClass_eq_totient, hi₃_ord]; decide
  have hcard_t : diamondClassCard G t = 2 := by
    rw [diamondClassCard_mk, card_diamondClass_eq_totient, ht_ord]; decide
  refine ⟨hcard, hmin_iff, hcard_i₁, hcard_i₂, hcard_i₃, hcard_t, fun x hx1 hxnmin ↦ ?_⟩
  obtain ⟨a, rfl⟩ : ∃ a : ZMod 6 × ZMod 2, Multiplicative.ofAdd a = x := ⟨x.toAdd, rfl⟩
  have hx_ord : orderOf (Multiplicative.ofAdd a : G) = 6 := by
    rcases c6c2_orderOf_cases (Multiplicative.ofAdd a) with h1 | h2 | h3 | h6
    · exact (hx1 (congrArg (Quotient.mk (diamondSetoid G)) (orderOf_eq_one_iff.mp h1))).elim
    · exact (hxnmin ((c6c2_isMinimalDiamondStar_iff _).mpr (Or.inl h2))).elim
    · exact (hxnmin ((c6c2_isMinimalDiamondStar_iff _).mpr (Or.inr h3))).elim
    · exact h6
  have hx_card : diamondClassCard G ⟦Multiplicative.ofAdd a⟧ = 2 := by
    rw [diamondClassCard_mk, card_diamondClass_eq_totient, hx_ord]; decide
  have hle_t : diamondClassLe G t ⟦Multiplicative.ofAdd a⟧ := by
    rw [diamondClassLe_mk_iff_zpowers_le, Subgroup.zpowers_le, c6c2_mem_zpowers_iff]
    have hx_sub : ∀ b : ZMod 6 × ZMod 2,
        6 • b = 0 → 2 • b ≠ 0 → 3 • b ≠ 0 →
        ∃ k : Fin 6, Multiplicative.ofAdd (k.1 • b) = Multiplicative.ofAdd (2, 0) := by
      decide
    have ha6 : ∀ b : ZMod 6 × ZMod 2, 6 • b = 0 := by decide
    have ha2 : 2 • a ≠ 0 := fun h ↦ by
      have hsq : (Multiplicative.ofAdd a : G) ^ 2 = 1 := by rw [← ofAdd_nsmul, h]; rfl
      have hle := Nat.le_of_dvd (by decide) (orderOf_dvd_iff_pow_eq_one.mpr hsq)
      omega
    have ha3 : 3 • a ≠ 0 := fun h ↦ by
      have hcb : (Multiplicative.ofAdd a : G) ^ 3 = 1 := by rw [← ofAdd_nsmul, h]; rfl
      have hle := Nat.le_of_dvd (by decide) (orderOf_dvd_iff_pow_eq_one.mpr hcb)
      omega
    obtain ⟨k, hk⟩ := hx_sub a (ha6 a) ha2 ha3
    exact ⟨k, by rw [← ofAdd_nsmul]; exact hk⟩
  have hinv_le : ∀ j : Quotient (diamondSetoid G),
      IsMinimalDiamondStar G j → diamondClassCard G j = 1 →
      diamondClassLe G j ⟦Multiplicative.ofAdd a⟧ →
      j = ⟦(Multiplicative.ofAdd a : G) ^ 3⟧ := by
    intro j hjmin hjcard hjle
    obtain ⟨y, rfl⟩ := Quotient.exists_rep j
    have hy2 : orderOf y = 2 := by
      rcases (c6c2_isMinimalDiamondStar_iff y).mp hjmin with h2 | h3
      · exact h2
      · have hphi3 : Nat.totient 3 = 2 := by decide
        rw [diamondClassCard_mk, card_diamondClass_eq_totient, h3, hphi3] at hjcard
        omega
    rw [diamondClassLe_mk_iff_zpowers_le, Subgroup.zpowers_le] at hjle
    obtain ⟨⟨k, hk_lt⟩, hk⟩ := (c6c2_mem_zpowers_iff _ _).mp hjle
    dsimp only at hk
    subst hk
    interval_cases k
    · simp at hy2
    · simp only [pow_one] at hy2; omega
    · rw [orderOf_pow' (Multiplicative.ofAdd a) (by decide), hx_ord] at hy2; simp at hy2
    · rfl
    · rw [orderOf_pow' (Multiplicative.ofAdd a) (by decide), hx_ord] at hy2; simp at hy2
    · rw [orderOf_pow' (Multiplicative.ofAdd a) (by decide), hx_ord] at hy2; simp at hy2
  have hx3_ord : orderOf ((Multiplicative.ofAdd a : G) ^ 3) = 2 := by
    rw [orderOf_pow' (Multiplicative.ofAdd a) (by decide), hx_ord]; decide
  refine ⟨hx_ord, hx_card, hle_t, ⟦(Multiplicative.ofAdd a : G) ^ 3⟧,
    ⟨(c6c2_isMinimalDiamondStar_iff _).mpr (Or.inl hx3_ord),
      by rw [diamondClassCard_mk, card_diamondClass_eq_totient, hx3_ord]; decide,
      diamondClassLe_mk_iff_zpowers_le.mpr
        (Subgroup.zpowers_le.mpr (Subgroup.npow_mem_zpowers (Multiplicative.ofAdd a) 3))⟩,
    fun j ⟨hj1, hj2, hj3⟩ ↦ hinv_le j hj1 hj2 hj3⟩

private lemma s4_pow_eq_one_cases :
    ∀ σ : Equiv.Perm (Fin 4), σ ^ 1 = 1 ∨ σ ^ 2 = 1 ∨ σ ^ 3 = 1 ∨ σ ^ 4 = 1 := by
  decide

private lemma s4_orderOf_cases (σ : Equiv.Perm (Fin 4)) :
    orderOf σ = 1 ∨ orderOf σ = 2 ∨ orderOf σ = 3 ∨ orderOf σ = 4 := by
  rcases s4_pow_eq_one_cases σ with h1 | h2 | h3 | h4
  · rw [pow_one] at h1; exact Or.inl (orderOf_eq_one_iff.mpr h1)
  · have hd := orderOf_dvd_iff_pow_eq_one.mpr h2
    have hle := Nat.le_of_dvd (by decide) hd; have hpos := orderOf_pos σ
    interval_cases orderOf σ <;> simp
  · have hd := orderOf_dvd_iff_pow_eq_one.mpr h3
    have hle := Nat.le_of_dvd (by decide) hd; have hpos := orderOf_pos σ
    interval_cases orderOf σ <;> simp at hd ⊢
  · have hd := orderOf_dvd_iff_pow_eq_one.mpr h4
    have hle := Nat.le_of_dvd (by decide) hd; have hpos := orderOf_pos σ
    interval_cases h : orderOf σ
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · simp at hd
    · exact Or.inr (Or.inr (Or.inr rfl))

private lemma s4_mem_zpowers_iff (σ τ : Equiv.Perm (Fin 4)) :
    τ ∈ Subgroup.zpowers σ ↔ τ = 1 ∨ τ = σ ∨ τ = σ ^ 2 ∨ τ = σ ^ 3 := by
  refine ⟨fun hτ ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hτ
    have hord_pos : 0 < orderOf σ := orderOf_pos σ
    have hord_le : orderOf σ ≤ 4 := by
      rcases s4_orderOf_cases σ with h | h | h | h <;> omega
    have h0 : 0 ≤ k % (orderOf σ : ℤ) := Int.emod_nonneg k (by omega)
    have hlt : k % (orderOf σ : ℤ) < orderOf σ := Int.emod_lt_of_pos k (by omega)
    set r : ℕ := (k % (orderOf σ : ℤ)).toNat
    have hr_lt : r < 4 := by omega
    have hpow : σ ^ r = τ := by
      have hk' : σ ^ k = τ := hk
      rw [← hk', ← zpow_mod_orderOf, ← zpow_natCast, Int.toNat_of_nonneg h0]
    interval_cases r
    · exact Or.inl (by simpa using hpow.symm)
    · exact Or.inr (Or.inl (by simpa using hpow.symm))
    · exact Or.inr (Or.inr (Or.inl hpow.symm))
    · exact Or.inr (Or.inr (Or.inr hpow.symm))
  · rcases h with rfl | h | rfl | rfl
    · exact one_mem _
    · rw [h]; exact Subgroup.mem_zpowers σ
    · exact Subgroup.npow_mem_zpowers σ 2
    · exact Subgroup.npow_mem_zpowers σ 3

private lemma s4_isMinimalDiamondStar_iff (σ : Equiv.Perm (Fin 4)) :
    IsMinimalDiamondStar (Equiv.Perm (Fin 4)) ⟦σ⟧ ↔ orderOf σ = 2 ∨ orderOf σ = 3 := by
  rw [isMinimalDiamondStar_iff]
  refine ⟨?_, fun h ↦ h.elim (fun h2 ↦ ⟨2, σ, rfl, Nat.prime_two, h2⟩)
      fun h3 ↦ ⟨3, σ, rfl, Nat.prime_three, h3⟩⟩
  rintro ⟨p, τ, heq, hp, hτ⟩
  rw [quotient_diamondSetoid_eq_iff] at heq
  rw [diamondRel_orderOf_eq heq, hτ]
  rcases hτ ▸ s4_orderOf_cases τ with h1 | h2 | h3 | h4
  · exact (hp.ne_one h1).elim
  · exact Or.inl h2
  · exact Or.inr h3
  · exact absurd (h4 ▸ hp) (by decide)

private def s4DiamondB (σ τ : Equiv.Perm (Fin 4)) : Bool :=
  decide ((τ = 1 ∨ τ = σ ∨ τ = σ ^ 2 ∨ τ = σ ^ 3) ∧
    (σ = 1 ∨ σ = τ ∨ σ = τ ^ 2 ∨ σ = τ ^ 3))

private lemma s4_diamondRel_iff_b (σ τ : Equiv.Perm (Fin 4)) :
    diamondRel (Equiv.Perm (Fin 4)) σ τ ↔ s4DiamondB σ τ = true := by
  rw [diamondRel_iff_zpowers_eq, le_antisymm_iff, Subgroup.zpowers_le, Subgroup.zpowers_le,
    s4_mem_zpowers_iff, s4_mem_zpowers_iff]
  simp [s4DiamondB, and_comm]

private def s4DiamondReps : List (Equiv.Perm (Fin 4)) :=
  [1,
    Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 0 3,
    Equiv.swap 1 2, Equiv.swap 1 3, Equiv.swap 2 3,
    Equiv.swap 0 1 * Equiv.swap 2 3,
    Equiv.swap 0 2 * Equiv.swap 1 3,
    Equiv.swap 0 3 * Equiv.swap 1 2,
    ([0, 1, 2] : List (Fin 4)).formPerm, ([0, 1, 3] : List (Fin 4)).formPerm,
    ([0, 2, 3] : List (Fin 4)).formPerm, ([1, 2, 3] : List (Fin 4)).formPerm,
    ([0, 1, 2, 3] : List (Fin 4)).formPerm, ([0, 1, 3, 2] : List (Fin 4)).formPerm,
    ([0, 2, 1, 3] : List (Fin 4)).formPerm]

private lemma s4DiamondReps_len : s4DiamondReps.length = 17 := rfl

private lemma s4DiamondReps_pair_ne :
    ∀ i j : Fin 17, i ≠ j →
      s4DiamondB (s4DiamondReps.get (i.cast s4DiamondReps_len.symm))
        (s4DiamondReps.get (j.cast s4DiamondReps_len.symm)) = false := by
  decide

private lemma s4DiamondReps_cover :
    ∀ σ : Equiv.Perm (Fin 4),
      ∃ i : Fin 17, s4DiamondB σ
        (s4DiamondReps.get (i.cast s4DiamondReps_len.symm)) = true := by
  decide

/-- **Chapter 4 Example (`S_4`, Fig. `\label{S_4leqRelation}`, lines 3752–3756)**:
`Quotient (diamondSetoid (Equiv.Perm (Fin 4)))` has `17` classes:
- minimal `◇*`-classes have order `2` (`diamondClassCard = 1`) or order `3`
  (`diamondClassCard = 2`);
- no order-`3` minimal class lies below any non-minimal class (`L3752`);
- every non-minimal non-identity class consists of `2` elements of order `4` and lies above a
  unique minimal class, which necessarily has cardinality `1` (order `2`). -/
theorem s4_diamondPoset_example :
    let G := Equiv.Perm (Fin 4)
    Nat.card (Quotient (diamondSetoid G)) = 17 ∧
      (∀ c : Quotient (diamondSetoid G), IsMinimalDiamondStar G c →
        (diamondClassCard G c = 1 ∧ ∀ σ : G, c = ⟦σ⟧ → orderOf σ = 2) ∨
        (diamondClassCard G c = 2 ∧ ∀ σ : G, c = ⟦σ⟧ → orderOf σ = 3)) ∧
      (∃ c : Quotient (diamondSetoid G),
        IsMinimalDiamondStar G c ∧ diamondClassCard G c = 2) ∧
      (∀ c : Quotient (diamondSetoid G), IsMinimalDiamondStar G c → diamondClassCard G c = 2 →
        ∀ d : Quotient (diamondSetoid G), d ≠ ⟦(1 : G)⟧ → ¬ IsMinimalDiamondStar G d →
          ¬ diamondClassLe G c d) ∧
      (∀ σ : G, (⟦σ⟧ : Quotient (diamondSetoid G)) ≠ ⟦(1 : G)⟧ →
        ¬ IsMinimalDiamondStar G ⟦σ⟧ →
        orderOf σ = 4 ∧ diamondClassCard G ⟦σ⟧ = 2 ∧
          (∃! c : Quotient (diamondSetoid G),
            IsMinimalDiamondStar G c ∧ diamondClassLe G c ⟦σ⟧) ∧
          (∀ c : Quotient (diamondSetoid G),
            IsMinimalDiamondStar G c → diamondClassLe G c ⟦σ⟧ → diamondClassCard G c = 1)) := by
  classical
  intro G
  let f : Fin 17 → Quotient (diamondSetoid G) := fun k ↦
    Quotient.mk (diamondSetoid G) (s4DiamondReps.get (k.cast s4DiamondReps_len.symm))
  have hf_bij : Function.Bijective f := by
    refine ⟨fun a b hab ↦ ?_, fun c ↦ ?_⟩
    · by_contra hne
      have hb := (s4_diamondRel_iff_b _ _).mp (Quotient.exact hab)
      rw [s4DiamondReps_pair_ne a b hne] at hb
      cases hb
    · obtain ⟨σ, rfl⟩ := Quotient.exists_rep c
      obtain ⟨k, hk⟩ := s4DiamondReps_cover σ
      exact ⟨k, Quotient.sound (diamondRel_symm ((s4_diamondRel_iff_b _ _).mpr hk))⟩
  have hcard : Nat.card (Quotient (diamondSetoid G)) = 17 := by
    rw [← Nat.card_fin 17]
    exact (Nat.card_congr (Equiv.ofBijective f hf_bij)).symm
  have hmin_class : ∀ c : Quotient (diamondSetoid G), IsMinimalDiamondStar G c →
      (diamondClassCard G c = 1 ∧ ∀ σ : G, c = ⟦σ⟧ → orderOf σ = 2) ∨
      (diamondClassCard G c = 2 ∧ ∀ σ : G, c = ⟦σ⟧ → orderOf σ = 3) := by
    intro c hc
    obtain ⟨σ₀, rfl⟩ := Quotient.exists_rep c
    rcases (s4_isMinimalDiamondStar_iff σ₀).mp hc with h2 | h3
    · refine Or.inl ⟨?_, fun τ hτ ↦ ?_⟩
      · rw [diamondClassCard_mk, card_diamondClass_eq_totient, h2]; decide
      · rw [quotient_diamondSetoid_eq_iff] at hτ
        exact (diamondRel_orderOf_eq hτ).symm.trans h2
    · refine Or.inr ⟨?_, fun τ hτ ↦ ?_⟩
      · rw [diamondClassCard_mk, card_diamondClass_eq_totient, h3]; decide
      · rw [quotient_diamondSetoid_eq_iff] at hτ
        exact (diamondRel_orderOf_eq hτ).symm.trans h3
  let γ : G := ([0, 1, 2] : List (Fin 4)).formPerm
  have hγ_ord : orderOf γ = 3 := by
    have hne : γ ≠ 1 := by decide
    have hcb : γ ^ 3 = 1 := by decide
    exact orderOf_eq_prime hcb hne
  have hγ_ex : ∃ c : Quotient (diamondSetoid G),
      IsMinimalDiamondStar G c ∧ diamondClassCard G c = 2 :=
    ⟨⟦γ⟧, (s4_isMinimalDiamondStar_iff γ).mpr (Or.inr hγ_ord),
      by rw [diamondClassCard_mk, card_diamondClass_eq_totient, hγ_ord]; decide⟩
  have hnonmin_ord : ∀ σ : G, (⟦σ⟧ : Quotient (diamondSetoid G)) ≠ ⟦(1 : G)⟧ →
      ¬ IsMinimalDiamondStar G ⟦σ⟧ → orderOf σ = 4 := by
    intro σ h1 hnmin
    rcases s4_orderOf_cases σ with h | h | h | h
    · exact (h1 (congrArg _ (orderOf_eq_one_iff.mp h))).elim
    · exact (hnmin ((s4_isMinimalDiamondStar_iff σ).mpr (Or.inl h))).elim
    · exact (hnmin ((s4_isMinimalDiamondStar_iff σ).mpr (Or.inr h))).elim
    · exact h
  have hno_ord3_le : ∀ c : Quotient (diamondSetoid G), IsMinimalDiamondStar G c →
      diamondClassCard G c = 2 → ∀ d : Quotient (diamondSetoid G),
      d ≠ ⟦(1 : G)⟧ → ¬ IsMinimalDiamondStar G d → ¬ diamondClassLe G c d := by
    intro c hc hcc d hd1 hdn hle
    obtain ⟨y, rfl⟩ := Quotient.exists_rep c
    obtain ⟨x, rfl⟩ := Quotient.exists_rep d
    have hy3 : orderOf y = 3 := by
      rcases hmin_class ⟦y⟧ hc with ⟨h1, _⟩ | ⟨_, hord⟩
      · omega
      · exact hord y rfl
    have hx4 : orderOf x = 4 := hnonmin_ord x hd1 hdn
    rw [diamondClassLe_mk_iff_zpowers_le, Subgroup.zpowers_le] at hle
    have hdvd := orderOf_dvd_of_mem_zpowers hle
    rw [hy3, hx4] at hdvd
    revert hdvd; decide
  refine ⟨hcard, hmin_class, hγ_ex, hno_ord3_le, fun σ h1 hnmin ↦ ?_⟩
  have hσ4 : orderOf σ = 4 := hnonmin_ord σ h1 hnmin
  have hσ2_ord : orderOf (σ ^ 2) = 2 := by rw [orderOf_pow' σ (by decide), hσ4]; decide
  have hσ2_min : IsMinimalDiamondStar G ⟦σ ^ 2⟧ :=
    (s4_isMinimalDiamondStar_iff (σ ^ 2)).mpr (Or.inl hσ2_ord)
  have hσ2_le : diamondClassLe G ⟦σ ^ 2⟧ ⟦σ⟧ :=
    diamondClassLe_mk_iff_zpowers_le.mpr (Subgroup.zpowers_le.mpr (Subgroup.npow_mem_zpowers σ 2))
  have huniq : ∀ c : Quotient (diamondSetoid G),
      IsMinimalDiamondStar G c → diamondClassLe G c ⟦σ⟧ → c = ⟦σ ^ 2⟧ := by
    intro c hc hle
    obtain ⟨τ, rfl⟩ := Quotient.exists_rep c
    have hτ_le : τ ∈ Subgroup.zpowers σ :=
      diamondClassLe_mk_iff_zpowers_le.mp hle (Subgroup.mem_zpowers τ)
    have hτ_min := (s4_isMinimalDiamondStar_iff τ).mp hc
    have hτ2 : orderOf τ = 2 := by
      rcases hτ_min with h2 | h3
      · exact h2
      · have hdvd := orderOf_dvd_of_mem_zpowers hτ_le
        rw [h3, hσ4] at hdvd
        exact absurd hdvd (by decide)
    rcases (s4_mem_zpowers_iff σ τ).mp hτ_le with rfl | rfl | rfl | rfl
    · simp at hτ2
    · omega
    · rfl
    · have hσ3_ord : orderOf (σ ^ 3) = 4 := by rw [orderOf_pow' σ (by decide), hσ4]; decide
      omega
  refine ⟨hσ4, by rw [diamondClassCard_mk, card_diamondClass_eq_totient, hσ4]; decide,
    ⟨⟦σ ^ 2⟧, ⟨hσ2_min, hσ2_le⟩, fun c ⟨hc1, hc2⟩ ↦ huniq c hc1 hc2⟩,
    fun c hc hle ↦ ?_⟩
  rw [huniq c hc hle, diamondClassCard_mk, card_diamondClass_eq_totient, hσ2_ord]; decide

end WorkedDiamondPosetExamples

end Papers.arxiv_2208_13042
