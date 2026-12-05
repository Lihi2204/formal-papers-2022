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

public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.GroupTheory.Order.TSolvable.BurnsidePGroup
public import PaperLib.GroupTheory.PowerGraph.Basic
public import PaperLib.GroupTheory.SpecificGroups.Quaternion
public import Mathlib.Combinatorics.SimpleGraph.UniversalVerts
public import Mathlib.Data.Nat.Totient
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Sylow
import Mathlib.Tactic.FinCases
import TauCeti.Data.Nat.Totient

/-!
# Foundations: Star Vertices, Euler Totient, Power Graph, and Directed Power Graph

This module formalizes Chapters 1 and 2.1 of Pinzauti–Bubboloni, *Power Graphs of Finite Groups*
(`arXiv:2208.13042`, dated `2022-08-27`; version tag `vN` unstated in staged `SOURCE_LICENSE.txt`),
building directly on `SimpleGraph.universalVerts` from
`Mathlib.Combinatorics.SimpleGraph.UniversalVerts`, `Group.powerGraph` from
`PaperLib.GroupTheory.PowerGraph.Basic`, and `Digraph` from
`PaperLib.Combinatorics.Digraph.Basic`:

1. **Star (universal) vertices of a simple graph**: `SimpleGraph.universalVerts`, invariance of
   cardinality under graph isomorphisms.
2. **Euler's totient function** (Section 1.3): `totient_eq_one_iff_one_or_two`
   (`φ(n) = 1 ↔ n = 1 ∨ n = 2`), `Odd (φ n) ↔ φ n = 1`, and `\label{phiEulero}`
   (`m ∣ n → φ(m) ∣ φ(n)` with equality iff `m = n` or `Odd m ∧ n = 2 * m`).
3. **Power graph and proper power graph**: `properPowerGraph` `P*(G)`, subgroup induction
   `\label{InducedPG}`, non-generators in non-prime-power cyclic groups `\label{nonGeneratoriInPG}`,
   completeness characterizations `\label{PGcompleto_1}` and `\label{PGcompleto}`, star-vertex
   classification `\label{S>1}`, abelian star-vertex corollary `\label{abelUPG_ciclico}`, and
   concrete `C_8`, `C_6`, `Q_8` examples.
4. **Directed power graph**: `directedPowerGraph`, quasi-transitivity `\label{PG_transitive}`,
   functorial isomorphisms `\label{isoGroup-isoGraph}`, edge-arc relation `\label{Edge-Arcs}`, and
   the 11-arc characterization of `directedPowerGraph (DihedralGroup 4)`.
-/

@[expose] public section

namespace Papers.arxiv_2208_13042

/-! ### 1. Star Vertices of Graphs (Section 1.2) -/

section StarVertices

variable {V V₁ V₂ : Type*}

/-- Membership characterization for `SimpleGraph.universalVerts` with explicit vertex quantifier. -/
theorem mem_universalVerts_iff {Γ : SimpleGraph V} {x : V} :
    x ∈ Γ.universalVerts ↔ ∀ y : V, x ≠ y → Γ.Adj x y :=
  ⟨fun h _ hne ↦ h hne, fun h _ hne ↦ h _ hne⟩

/-- A vertex belongs to `Γ.universalVerts` if and only if its closed neighborhood equals `Set.univ`.
-/
theorem mem_universalVerts_iff_insert_neighborSet {Γ : SimpleGraph V} {x : V} :
    x ∈ Γ.universalVerts ↔ insert x (Γ.neighborSet x) = Set.univ :=
  SimpleGraph.insert_neighborSet_eq_univ.symm

/-- All vertices of `Γ` are universal vertices if and only if `Γ` is the complete graph `⊤`. -/
theorem universalVerts_eq_univ_iff {Γ : SimpleGraph V} : Γ.universalVerts = Set.univ ↔ Γ = ⊤ := by
  simp only [Set.eq_univ_iff_forall, mem_universalVerts_iff, SimpleGraph.ext_iff, funext_iff,
    eq_iff_iff, SimpleGraph.top_adj]
  exact ⟨fun h x y ↦ ⟨fun hadj ↦ hadj.ne, h x y⟩, fun h x y hxy ↦ (h x y).mpr hxy⟩

/-- **Remark**: isomorphic graphs have the same number of universal (star)
vertices. -/
theorem card_universalVerts_eq_of_iso {Γ₁ : SimpleGraph V₁} {Γ₂ : SimpleGraph V₂}
    (e : Γ₁ ≃g Γ₂) :
    Nat.card Γ₁.universalVerts = Nat.card Γ₂.universalVerts := by
  refine Nat.card_congr ?_
  refine
    { toFun := fun ⟨x, hx⟩ ↦ ⟨e x, fun y hy ↦ ?_⟩
      invFun := fun ⟨y, hy⟩ ↦ ⟨e.symm y, fun x hx ↦ ?_⟩
      left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (e.symm_apply_apply x)
      right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (e.apply_symm_apply y) }
  · rw [← e.apply_symm_apply y, e.map_adj_iff]
    exact hx (fun h ↦ hy (by rw [h, e.apply_symm_apply]))
  · rw [← e.map_adj_iff, e.apply_symm_apply]
    exact hy (fun h ↦ hx (by rw [h, e.symm_apply_apply]))

end StarVertices

/-! ### 2. Euler's Totient Function (Section 1.3) -/

section Totient

/-- **Section 1.3 Remark**: `φ(n) = 1` if and only if `n = 1` or `n = 2`. -/
theorem totient_eq_one_iff_one_or_two {n : ℕ} : Nat.totient n = 1 ↔ n = 1 ∨ n = 2 :=
  Nat.totient_eq_one_iff

/-- **Section 1.3 Remark**: `φ(n)` is odd if and only if `φ(n) = 1`. -/
theorem odd_totient_iff_eq_one {n : ℕ} : Odd (Nat.totient n) ↔ Nat.totient n = 1 := by
  refine ⟨fun hodd ↦ ?_, fun h ↦ h ▸ odd_one⟩
  rcases Nat.lt_trichotomy n 2 with hlt | rfl | hgt
  · have hn01 : n = 0 ∨ n = 1 := by omega
    rcases hn01 with rfl | rfl
    · simp at hodd
    · rfl
  · rfl
  · exfalso
    have heven : Even (Nat.totient n) := Nat.totient_even hgt
    exact (Nat.not_odd_iff_even.mpr heven) hodd

private lemma totient_split_coprime {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hdvd : m ∣ n) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ Nat.Coprime a b ∧ m ∣ a ∧ a.primeFactors = m.primeFactors ∧
      n = a * b := by
  let a := ∏ p ∈ m.primeFactors, p ^ (n.factorization p)
  let b := ∏ p ∈ n.primeFactors \ m.primeFactors, p ^ (n.factorization p)
  have hn0 : n ≠ 0 := hn.ne'
  have hm0 : m ≠ 0 := hm.ne'
  have hsub : m.primeFactors ⊆ n.primeFactors := Nat.primeFactors_mono hdvd hn0
  have ha_pos : 0 < a := Finset.prod_pos fun p hp ↦
    pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  have hb_pos : 0 < b := Finset.prod_pos fun p hp ↦
    pow_pos (Nat.prime_of_mem_primeFactors (Finset.sdiff_subset hp)).pos _
  have hsplit : n = a * b := by
    have hprod := Nat.prod_factorization_pow_eq_self hn0
    rw [Finsupp.prod, Nat.support_factorization] at hprod
    rw [← hprod, ← Finset.sdiff_union_of_subset hsub, Finset.prod_union Finset.sdiff_disjoint,
      mul_comm]
  have hcop : Nat.Coprime a b := by
    refine Nat.coprime_prod_left_iff.mpr fun p hp ↦
      Nat.coprime_prod_right_iff.mpr fun q hq ↦ ?_
    refine Nat.Coprime.pow _ _ ?_
    have hp_pr := Nat.prime_of_mem_primeFactors hp
    have hq_pr := Nat.prime_of_mem_primeFactors (Finset.sdiff_subset hq)
    exact (Nat.coprime_primes hp_pr hq_pr).mpr fun heq ↦ (Finset.mem_sdiff.mp hq).2 (heq ▸ hp)
  have hm_dvd_a : m ∣ a := by
    have hprod := Nat.prod_factorization_pow_eq_self hm0
    rw [Finsupp.prod, Nat.support_factorization] at hprod
    conv_lhs => rw [← hprod]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun p _ ↦ ?_
    exact Nat.pow_dvd_pow p ((Nat.factorization_le_iff_dvd hm0 hn0).mpr hdvd p)
  have ha_pf : a.primeFactors = m.primeFactors := by
    ext p
    refine ⟨fun hpa_mem ↦ ?_, fun hpm_mem ↦ ?_⟩
    · obtain ⟨hp, hpa, _⟩ := Nat.mem_primeFactors.mp hpa_mem
      by_contra hpm
      have hcop_p : Nat.Coprime p a := Nat.coprime_prod_right_iff.mpr fun q hq ↦ by
        have hq_pr := Nat.prime_of_mem_primeFactors hq
        exact Nat.Coprime.pow_right _ ((Nat.coprime_primes hp hq_pr).mpr fun h ↦ hpm (h ▸ hq))
      exact hp.not_dvd_one (hcop_p ▸ Nat.dvd_gcd dvd_rfl hpa)
    · obtain ⟨hp, hpm, _⟩ := Nat.mem_primeFactors.mp hpm_mem
      refine Nat.mem_primeFactors.mpr ⟨hp, dvd_trans ?_ (Finset.dvd_prod_of_mem _ hpm_mem),
        ha_pos.ne'⟩
      have hpos_v : 0 < n.factorization p :=
        hp.factorization_pos_of_dvd hn0 (hpm.trans hdvd)
      exact dvd_pow_self p hpos_v.ne'
  exact ⟨a, b, ha_pos, hb_pos, hcop, hm_dvd_a, ha_pf, hsplit⟩

private lemma totient_dvd_of_primeFactors_subset {m a : ℕ} (ha : 0 < a)
    (hsub : a.primeFactors ⊆ m.primeFactors) (hdvd : m ∣ a) :
    Nat.totient m * (a / m) = Nat.totient a := by
  have ha0 : a ≠ 0 := ha.ne'
  have h1 := Nat.totient_mul_prod_primeFactors m
  have h2 := Nat.totient_mul_prod_primeFactors a
  have hpf : a.primeFactors = m.primeFactors :=
    Finset.Subset.antisymm hsub (Nat.primeFactors_mono hdvd ha0)
  rw [hpf] at h2
  set P := ∏ p ∈ m.primeFactors, p
  set Q := ∏ p ∈ m.primeFactors, (p - 1)
  have hP_pos : 0 < P := Finset.prod_pos fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).pos
  have hmul : (Nat.totient m * (a / m)) * P = Nat.totient a * P := by
    calc (Nat.totient m * (a / m)) * P
        = (Nat.totient m * P) * (a / m) := by ring
      _ = (m * Q) * (a / m) := by rw [h1]
      _ = (m * (a / m)) * Q := by ring
      _ = a * Q := by rw [Nat.mul_div_cancel' hdvd]
      _ = Nat.totient a * P := h2.symm
  exact Nat.eq_of_mul_eq_mul_right hP_pos hmul

/-- **Lemma**: if `m ∣ n`, then `φ(m) ∣ φ(n)`, and for positive `m, n`
equality holds if and only if `m = n` or `Odd m ∧ n = 2 * m`. -/
theorem totient_dvd_and_eq_iff_of_dvd {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hdvd : m ∣ n) :
    Nat.totient m ∣ Nat.totient n ∧
      (Nat.totient m = Nat.totient n ↔ m = n ∨ (Odd m ∧ n = 2 * m)) := by
  refine ⟨Nat.totient_dvd_of_dvd hdvd, ⟨fun heq ↦ ?_, ?_⟩⟩
  · obtain ⟨a, b, ha, hb, hcop, hm_a, ha_pf, rfl⟩ := totient_split_coprime hm hn hdvd
    have hmul_a : Nat.totient m * (a / m) = Nat.totient a :=
      totient_dvd_of_primeFactors_subset ha (le_of_eq ha_pf) hm_a
    have hphi_ab : Nat.totient (a * b) = Nat.totient a * Nat.totient b := Nat.totient_mul hcop
    have hmul : Nat.totient m * ((a / m) * Nat.totient b) = Nat.totient m * 1 := by
      calc Nat.totient m * ((a / m) * Nat.totient b)
          = (Nat.totient m * (a / m)) * Nat.totient b := by ring
        _ = Nat.totient a * Nat.totient b := by rw [hmul_a]
        _ = Nat.totient (a * b) := hphi_ab.symm
        _ = Nat.totient m * 1 := by rw [heq, mul_one]
    have hphi_m_pos : 0 < Nat.totient m := Nat.totient_pos.mpr hm
    have hprod_one : (a / m) * Nat.totient b = 1 :=
      Nat.eq_of_mul_eq_mul_left hphi_m_pos hmul
    have ham_one : a / m = 1 := (mul_eq_one.mp hprod_one).1
    have hphib_one : Nat.totient b = 1 := (mul_eq_one.mp hprod_one).2
    have ha_eq_m : a = m := by
      have := Nat.mul_div_cancel' hm_a
      rw [ham_one, mul_one] at this
      exact this.symm
    subst ha_eq_m
    rcases Nat.totient_eq_one_iff.mp hphib_one with rfl | rfl
    · exact Or.inl (mul_one a).symm
    · refine Or.inr ⟨?_, by ring⟩
      exact Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mp hcop.symm |> fun h2 ↦
        Nat.not_even_iff_odd.mp (fun hev ↦ h2 (even_iff_two_dvd.mp hev))
  · rintro (rfl | ⟨hodd, rfl⟩)
    · rfl
    · have hcop : Nat.Coprime 2 m :=
        Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr
          (fun h2 ↦ (Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr h2)) hodd)
      rw [Nat.totient_mul hcop, Nat.totient_two, one_mul]

end Totient

/-! ### 3. Power Graph and Proper Power Graph (Section 2.1) -/

section PowerGraphSection

variable {G : Type*} [Group G]

variable (G) in
/-- The *proper power graph* `P*(G)` of a group `G`, defined as the subgraph of
`Group.powerGraph G` induced by `G \ {1}`. -/
def properPowerGraph : SimpleGraph {x : G // x ≠ 1} :=
  (Group.powerGraph G).induce {x : G | x ≠ 1}

variable (G) in
/-- Definitional expansion of `properPowerGraph`. -/
lemma properPowerGraph_def :
    properPowerGraph G = (Group.powerGraph G).induce {x : G | x ≠ 1} :=
  rfl

/-- Adjacency characterization for `properPowerGraph`. -/
@[simp]
theorem properPowerGraph_adj {x y : {g : G // g ≠ 1}} :
    (properPowerGraph G).Adj x y ↔ (Group.powerGraph G).Adj x.1 y.1 :=
  Iff.rfl

variable (G) in
/-- **Remark**: for any subgroup `H ≤ G`, the subgraph of
`Group.powerGraph G` induced by `H` equals `Group.powerGraph H`. -/
theorem powerGraph_induce_subgroup (H : Subgroup G) :
    (Group.powerGraph G).induce (H : Set G) = Group.powerGraph H := by
  ext ⟨x, hx⟩ ⟨y, hy⟩
  simp only [SimpleGraph.induce_adj, Group.powerGraph_adj, ne_eq, Subtype.mk.injEq,
    Subgroup.mem_zpowers_iff]
  refine and_congr_right fun _ ↦ or_congr ?_ ?_
  · exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, Subtype.ext hk⟩, fun ⟨k, hk⟩ ↦ ⟨k, congrArg Subtype.val hk⟩⟩
  · exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, Subtype.ext hk⟩, fun ⟨k, hk⟩ ↦ ⟨k, congrArg Subtype.val hk⟩⟩

/-- Order of any element in `Subgroup.zpowers v` divides `orderOf v`. -/
lemma orderOf_dvd_of_mem_zpowers {u v : G} (h : u ∈ Subgroup.zpowers v) :
    orderOf u ∣ orderOf v := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp h
  rw [← orderOf_pow_natAbs]
  exact orderOf_pow_dvd k.natAbs

/-- In a finite cyclic group `G`, every divisor `d ∣ Nat.card G` is realized as the order of some
element of `G`. -/
lemma exists_orderOf_eq_of_isCyclic [Finite G] [IsCyclic G] {d : ℕ}
    (hd : d ∣ Nat.card G) : ∃ y : G, orderOf y = d := by
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp ‹IsCyclic G›
  have hn_pos : 0 < Nat.card G := Nat.card_pos
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd hn_pos
  refine ⟨g ^ (Nat.card G / d), ?_⟩
  rw [orderOf_pow, hg, Nat.gcd_eq_right (Nat.div_dvd_of_dvd hd),
    Nat.div_div_self hd hn_pos.ne']

/-- **Lemma**: let `G` be a finite cyclic group that is not a
`p`-group; then every non-identity non-generator `x ∈ G \ {1}` (`⟨x⟩ ≠ G`) has a distinct
non-neighbor `y` in `Group.powerGraph G`. -/
theorem exists_not_powerGraph_adj_of_isCyclic_of_not_isPrimePow [Finite G] [IsCyclic G]
    (hnp : ¬ IsPrimePow (Nat.card G)) {x : G} (hx1 : x ≠ 1) (hxgen : Subgroup.zpowers x ≠ ⊤) :
    ∃ y : G, x ≠ y ∧ ¬ (Group.powerGraph G).Adj x y := by
  have hord_dvd : orderOf x ∣ Nat.card G := orderOf_dvd_natCard x
  have hord_ne : orderOf x ≠ Nat.card G := by
    intro h
    apply hxgen
    have hsub : Nat.card (Subgroup.zpowers x) = Nat.card G := by rw [Nat.card_zpowers, h]
    exact Subgroup.eq_top_of_card_eq _ hsub
  have hord_gt1 : 1 < orderOf x :=
    Nat.lt_of_le_of_ne (orderOf_pos x) fun h ↦ hx1 (orderOf_eq_one_iff.mp h.symm)
  by_cases hpp : IsPrimePow (orderOf x)
  · obtain ⟨p, k, hp, hk, hxk⟩ := (isPrimePow_nat_iff (orderOf x)).mp hpp
    have hex_q : ∃ q : ℕ, q.Prime ∧ q ≠ p ∧ q ∣ Nat.card G := by
      by_contra hall
      push Not at hall
      apply hnp
      have hcard0 : Nat.card G ≠ 0 := (Nat.card_pos (α := G)).ne'
      rw [isPrimePow_nat_iff]
      refine ⟨p, (Nat.card G).factorization p, hp, ?_, ?_⟩
      · have hp_dvd : p ∣ Nat.card G :=
          (dvd_pow_self p hk.ne').trans (hxk ▸ hord_dvd)
        exact hp.factorization_pos_of_dvd hcard0 hp_dvd
      · have hprod := Nat.prod_factorization_pow_eq_self hcard0
        rw [Finsupp.prod, Nat.support_factorization] at hprod
        have hpf : (Nat.card G).primeFactors = {p} := by
          ext q
          simp only [Nat.mem_primeFactors, ne_eq, hcard0, not_false_eq_true, and_true,
            Finset.mem_singleton]
          refine ⟨fun ⟨hq, hqdvd⟩ ↦ ?_, fun hqp ↦ hqp ▸ ⟨hp, (dvd_pow_self p hk.ne').trans
            (hxk ▸ hord_dvd)⟩⟩
          by_contra hqp
          exact hall q hq hqp hqdvd
        rw [hpf, Finset.prod_singleton] at hprod
        exact hprod
    obtain ⟨q, hq, hqp, hqdvd⟩ := hex_q
    obtain ⟨y, hy⟩ := exists_orderOf_eq_of_isCyclic hqdvd
    have hne : x ≠ y := by
      intro h
      have hord_eq : p ^ k = q := hxk.trans ((congrArg orderOf h).trans hy)
      have hpd : p ∣ q := hord_eq ▸ dvd_pow_self p hk.ne'
      exact hqp ((hq.dvd_iff_eq hp.ne_one).mp hpd)
    refine ⟨y, hne, fun hadj ↦ ?_⟩
    rcases hadj.2 with hmem | hmem
    · have hdvd : p ^ k ∣ q := hxk ▸ hy ▸ orderOf_dvd_of_mem_zpowers hmem
      have hpd : p ∣ q := (dvd_pow_self p hk.ne').trans hdvd
      exact hqp ((hq.dvd_iff_eq hp.ne_one).mp hpd)
    · have hdvd : q ∣ p ^ k := hxk ▸ hy ▸ orderOf_dvd_of_mem_zpowers hmem
      exact hqp ((hp.dvd_iff_eq hq.ne_one).mp (hq.dvd_of_dvd_pow hdvd)).symm
  · have hlt : orderOf x < Nat.card G := lt_of_le_of_ne
      (Nat.le_of_dvd Nat.card_pos hord_dvd) hord_ne
    have hcard0 : Nat.card G ≠ 0 := (Nat.card_pos (α := G)).ne'
    have hord0 : orderOf x ≠ 0 := (orderOf_pos x).ne'
    have hex_p : ∃ p : ℕ, p.Prime ∧ p ∣ Nat.card G ∧
        (orderOf x).factorization p < (Nat.card G).factorization p := by
      by_contra hall
      push Not at hall
      have hdiv : Nat.card G ∣ orderOf x := by
        refine (Nat.factorization_le_iff_dvd hcard0 hord0).mp fun p ↦ ?_
        by_cases hp : p ∈ (Nat.card G).primeFactors
        · have hp_pr := Nat.prime_of_mem_primeFactors hp
          have hp_dvd := Nat.dvd_of_mem_primeFactors hp
          exact hall p hp_pr hp_dvd
        · have hfz : (Nat.card G).factorization p = 0 := by
            rw [Nat.factorization_eq_zero_iff]
            by_contra h
            push Not at h
            exact hp (Nat.mem_primeFactors.mpr ⟨h.1, h.2.1, h.2.2⟩)
          omega
      have hle := Nat.le_of_dvd (orderOf_pos x) hdiv
      omega
    obtain ⟨p, hp, hpdvd, hfac_lt⟩ := hex_p
    set a := (Nat.card G).factorization p
    have ha_pos : 0 < a := hp.factorization_pos_of_dvd hcard0 hpdvd
    have hpa_dvd : p ^ a ∣ Nat.card G := Nat.ordProj_dvd (Nat.card G) p
    obtain ⟨y, hy⟩ := exists_orderOf_eq_of_isCyclic hpa_dvd
    have hy_pp : IsPrimePow (orderOf y) := hy ▸ hp.isPrimePow.pow ha_pos.ne'
    have hne : x ≠ y := fun h ↦ hpp (h ▸ hy_pp)
    have hnot_pa : ¬ p ^ a ∣ orderOf x := by
      intro hdiv
      have hle_f := (Nat.factorization_le_iff_dvd (pow_ne_zero a hp.ne_zero) hord0).mpr hdiv p
      simp only [hp.factorization_pow, Finsupp.single_eq_same] at hle_f
      omega
    have hnot_ord : ¬ orderOf x ∣ p ^ a := by
      intro hdiv
      apply hpp
      have hmin : (orderOf x).primeFactors ⊆ {p} := by
        intro q hq
        rw [Finset.mem_singleton]
        have hq_pr := Nat.prime_of_mem_primeFactors hq
        have hq_dvd_p := hq_pr.dvd_of_dvd_pow ((Nat.dvd_of_mem_primeFactors hq).trans hdiv)
        exact ((hp.dvd_iff_eq hq_pr.ne_one).mp hq_dvd_p).symm
      have hcard_pf : 0 < (orderOf x).primeFactors.card :=
        (Finset.nonempty_iff_ne_empty.mpr (by
          rw [ne_eq, Nat.primeFactors_eq_empty]; omega)).card_pos
      have hpf_eq : (orderOf x).primeFactors = {p} := by
        refine Finset.eq_of_subset_of_card_le hmin ?_
        rw [Finset.card_singleton]; exact hcard_pf
      rw [isPrimePow_nat_iff]
      refine ⟨p, (orderOf x).factorization p, hp, ?_, ?_⟩
      · exact hp.factorization_pos_of_dvd hord0
          (Nat.dvd_of_mem_primeFactors (hpf_eq ▸ Finset.mem_singleton_self p))
      · have hprod := Nat.prod_factorization_pow_eq_self hord0
        rw [Finsupp.prod, Nat.support_factorization, hpf_eq, Finset.prod_singleton] at hprod
        exact hprod
    refine ⟨y, hne, fun hadj ↦ ?_⟩
    rcases hadj.2 with hmem | hmem
    · exact hnot_ord (hy ▸ orderOf_dvd_of_mem_zpowers hmem)
    · exact hnot_pa (hy ▸ orderOf_dvd_of_mem_zpowers hmem)

/-- **Corollary**: for a finite cyclic group `G`, `Group.powerGraph G` is
complete if and only if `G` is trivial or `Nat.card G` is a prime power. -/
theorem powerGraph_eq_top_iff_of_isCyclic [Finite G] [IsCyclic G] :
    Group.powerGraph G = ⊤ ↔ Subsingleton G ∨ IsPrimePow (Nat.card G) := by
  rw [Group.powerGraph_eq_top_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨‹IsCyclic G›, h⟩⟩

/-- **Proposition**: for any finite group `G`, `Group.powerGraph G` is
complete if and only if `G` is cyclic and either trivial or of prime-power order. -/
theorem powerGraph_eq_top_iff' [Finite G] :
    Group.powerGraph G = ⊤ ↔ IsCyclic G ∧ (Subsingleton G ∨ IsPrimePow (Nat.card G)) :=
  Group.powerGraph_eq_top_iff

/-- **Claim 1 of `\label{S>1}`**: in a finite group `G`, every non-identity star
vertex `g ∈ S \ {1}` has order divisible by every prime divisor `q` of `Nat.card G`. -/
theorem prime_dvd_orderOf_of_mem_universalVerts [Finite G] {g : G}
    (hg : g ∈ (Group.powerGraph G).universalVerts) (hg1 : g ≠ 1) {q : ℕ} (hq : q.Prime)
    (hqdvd : q ∣ Nat.card G) : q ∣ orderOf g := by
  by_contra hndvd
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨h, hh⟩ := exists_prime_orderOf_dvd_card' (G := G) q hqdvd
  have hne : g ≠ h := fun heq ↦ hndvd (by rw [heq, hh])
  have hadj : (Group.powerGraph G).Adj g h := hg hne
  rcases hadj.2 with hmem | hmem
  · have hdvd : orderOf g ∣ q := hh ▸ orderOf_dvd_of_mem_zpowers hmem
    rcases (Nat.dvd_prime hq).mp hdvd with h1 | hq'
    · exact hg1 (orderOf_eq_one_iff.mp h1)
    · exact hndvd (by rw [hq'])
  · exact hndvd (hh ▸ orderOf_dvd_of_mem_zpowers hmem)

/-- **Claim 2 of `\label{S>1}`**: if `g ∈ S \ {1}` and `p ∣ Nat.card G` is prime, then every
element `h` of order `p` lies in `Subgroup.zpowers g`, hence `G` has a unique subgroup of order `p`.
-/
private lemma mem_zpowers_of_orderOf_eq_prime_of_mem_universalVerts [Finite G] {g : G}
    (hg : g ∈ (Group.powerGraph G).universalVerts) (hg1 : g ≠ 1) {p : ℕ} (hp : p.Prime)
    (hpdvd : p ∣ Nat.card G) {h : G} (hh : orderOf h = p) :
    h ∈ Subgroup.zpowers g := by
  have hp_dvd_g : p ∣ orderOf g := prime_dvd_orderOf_of_mem_universalVerts hg hg1 hp hpdvd
  by_cases hgh : g = h
  · rw [hgh]; exact Subgroup.mem_zpowers h
  · have hadj : (Group.powerGraph G).Adj g h := hg hgh
    rcases hadj.2 with hmem | hmem
    · have hdvd : orderOf g ∣ p := hh ▸ orderOf_dvd_of_mem_zpowers hmem
      have heq : orderOf g = p := Nat.dvd_antisymm hdvd hp_dvd_g
      have hcard_eq : Subgroup.zpowers g = Subgroup.zpowers h :=
        Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hmem)
          (by rw [Nat.card_zpowers, Nat.card_zpowers, heq, hh])
      exact hcard_eq ▸ Subgroup.mem_zpowers h
    · exact hmem

private lemma zpowers_eq_of_mem_cyclic_of_orderOf_eq_prime [Finite G] {g x y : G}
    {p : ℕ} (hp : p.Prime) (hx : orderOf x = p) (hy : orderOf y = p)
    (hxg : x ∈ Subgroup.zpowers g) (hyg : y ∈ Subgroup.zpowers g) :
    Subgroup.zpowers x = Subgroup.zpowers y := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let H := Subgroup.zpowers g
  have hH_cyc : IsCyclic H := Subgroup.isCyclic_zpowers g
  let x' : H := ⟨x, hxg⟩
  let y' : H := ⟨y, hyg⟩
  have hx'_ord : orderOf x' = p := by simpa [x', Subgroup.orderOf_coe] using hx
  have hy'_ord : orderOf y' = p := by simpa [y', Subgroup.orderOf_coe] using hy
  have hx_sub : (Subgroup.zpowers x' : Set H).toFinset ⊆
      Finset.univ.filter (fun z : H ↦ z ^ p = 1) := by
    intro z hz
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ z, ?_⟩
    rw [Set.mem_toFinset] at hz
    exact orderOf_dvd_iff_pow_eq_one.mp (hx'_ord ▸ orderOf_dvd_of_mem_zpowers hz)
  have hcard : (Finset.univ.filter (fun z : H ↦ z ^ p = 1)).card ≤
      (Subgroup.zpowers x' : Set H).toFinset.card := by
    calc (Finset.univ.filter (fun z : H ↦ z ^ p = 1)).card ≤ p :=
          IsCyclic.card_pow_eq_one_le hp.pos
      _ = Nat.card (Subgroup.zpowers x') := (Nat.card_zpowers x' ▸ hx'_ord).symm
      _ = (Subgroup.zpowers x' : Set H).toFinset.card := by
          rw [Nat.card_eq_fintype_card, Set.toFinset_card]
          exact Fintype.card_congr (Equiv.refl _)
  have heq_set := Finset.eq_of_subset_of_card_le hx_sub hcard
  have hy_in_f : y' ∈ Finset.univ.filter (fun z : H ↦ z ^ p = 1) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ y', hy'_ord ▸ pow_orderOf_eq_one y'⟩
  rw [← heq_set, Set.mem_toFinset] at hy_in_f
  have hle : Subgroup.zpowers y ≤ Subgroup.zpowers x := by
    rw [Subgroup.zpowers_le]
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hy_in_f
    exact ⟨k, congrArg Subtype.val hk⟩
  refine (Subgroup.eq_of_le_of_card_ge hle ?_).symm
  rw [Nat.card_zpowers, Nat.card_zpowers, hx, hy]

private lemma quaternionGroup_unique_involution_star {k : ℕ} (hk : 1 ≤ k) :
    let n := 2 ^ k
    (Group.powerGraph (QuaternionGroup n)).universalVerts = {1, QuaternionGroup.a n} := by
  intro n
  have hn2 : 2 ≤ n := by
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) hk
    simpa [n] using this
  have hn0 : n ≠ 0 := by omega
  have hpp : IsPGroup 2 (QuaternionGroup n) := by
    rw [isPGroup_iff_card_dvd_pow, QuaternionGroup.nat_card]
    refine ⟨k + 2, ?_⟩
    simp only [n, pow_add, pow_two]
    exact ⟨1, by ring⟩
  ext x
  simp only [mem_universalVerts_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun hx ↦ ?_, fun hx y hy ↦ ?_⟩
  · by_cases hx1 : x = 1
    · exact Or.inl hx1
    · refine Or.inr ?_
      by_cases hxz : x = QuaternionGroup.a n
      · exact hxz
      · exfalso
        let u : QuaternionGroup n := QuaternionGroup.xa 0
        let v : QuaternionGroup n := QuaternionGroup.xa 1
        have hu_sq : u ^ 2 = QuaternionGroup.a n := QuaternionGroup.xa_sq 0
        have hv_sq : v ^ 2 = QuaternionGroup.a n := QuaternionGroup.xa_sq 1
        have ha_ne1 : (QuaternionGroup.a (n : ℕ) : QuaternionGroup n) ≠ 1 := by
          intro h
          have hord := (QuaternionGroup.orderOf_eq_two_iff (n := n) hn0).mpr rfl
          rw [h, orderOf_one] at hord
          omega
        have huv_not_comm : u * v ≠ v * u := by
          intro h
          have hl : u * v = QuaternionGroup.a (n + 1) := by
            simp [u, v, QuaternionGroup.xa_mul_xa]
          have hr : v * u = QuaternionGroup.a (n - 1) := by
            simp [u, v, QuaternionGroup.xa_mul_xa, sub_eq_add_neg]
          rw [hl, hr, QuaternionGroup.a.injEq] at h
          have h2 : (2 : ZMod (2 * n)) = 0 := by
            have := congrArg (· - (n - 1 : ZMod (2 * n))) h
            ring_nf at this
            simpa using this
          have hdvd : 2 * n ∣ 2 := (ZMod.natCast_eq_zero_iff 2 (2 * n)).mp h2
          have hle := Nat.le_of_dvd (by decide) hdvd
          omega
        have hx_ne_u : x ≠ u := by
          intro h
          subst h
          have hadj := hx v (fun h' ↦ huv_not_comm (by rw [h']))
          rcases hadj.2 with hmem | hmem
          · have : u * v = v * u := (Subgroup.mem_zpowers_iff.mp hmem).elim fun m hm ↦ by
              rw [← hm]; exact (Commute.zpow_left rfl m).eq
            exact huv_not_comm this
          · have : u * v = v * u := (Subgroup.mem_zpowers_iff.mp hmem).elim fun m hm ↦ by
              rw [← hm]; exact (Commute.zpow_right rfl m).eq
            exact huv_not_comm this
        have hx_ne_v : x ≠ v := by
          intro h
          subst h
          have hadj := hx u (fun h' ↦ huv_not_comm (by rw [h']))
          rcases hadj.2 with hmem | hmem
          · have : u * v = v * u := (Subgroup.mem_zpowers_iff.mp hmem).elim fun m hm ↦ by
              rw [← hm]; exact (Commute.zpow_right rfl m).eq
            exact huv_not_comm this
          · have : u * v = v * u := (Subgroup.mem_zpowers_iff.mp hmem).elim fun m hm ↦ by
              rw [← hm]; exact (Commute.zpow_left rfl m).eq
            exact huv_not_comm this
        have hadj_u := hx u hx_ne_u
        have hadj_v := hx v hx_ne_v
        have hnot_both_in_x : ¬ (u ∈ Subgroup.zpowers x ∧ v ∈ Subgroup.zpowers x) := by
          rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
          apply huv_not_comm
          rw [← ha, ← hb]
          exact (Commute.zpow_zpow_self x a b).eq
        have hnot_in_both_uv : ¬ (x ∈ Subgroup.zpowers u ∧ x ∈ Subgroup.zpowers v) := by
          rintro ⟨hu_mem, hv_mem⟩
          have hz_ord2 : orderOf (QuaternionGroup.a (n : ℕ) : QuaternionGroup n) = 2 :=
            (QuaternionGroup.orderOf_eq_two_iff (n := n) hn0).mpr rfl
          have hz_sq : (QuaternionGroup.a (n : ℕ) : QuaternionGroup n) ^ 2 = 1 :=
            orderOf_dvd_iff_pow_eq_one.mp (by rw [hz_ord2])
          have hu_ord : orderOf u = 4 := by
            refine orderOf_eq_prime_pow (p := 2) (n := 1) ?_ ?_
            · rw [pow_one, hu_sq]; exact ha_ne1
            · rw [show 2 ^ (1 + 1) = 2 * 2 by norm_num, pow_mul, hu_sq, hz_sq]
          have hsub_u : x = 1 ∨ x = u ∨ x = QuaternionGroup.a n ∨ x = u⁻¹ := by
            obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hu_mem
            rw [← hm, ← zpow_mod_orderOf u m, hu_ord, show ((4 : ℕ) : ℤ) = (4 : ℤ) by rfl]
            have h0 : 0 ≤ m % (4 : ℤ) := Int.emod_nonneg m (by decide)
            have h4 : m % (4 : ℤ) < 4 := Int.emod_lt_of_pos m (by decide)
            have hm4 : m % (4 : ℤ) = 0 ∨ m % (4 : ℤ) = 1 ∨
                m % (4 : ℤ) = 2 ∨ m % (4 : ℤ) = 3 := by omega
            rcases hm4 with h | h | h | h
            · left; rw [h, zpow_zero]
            · right; left; rw [h, zpow_one]
            · right; right; left; rw [h]; simpa [sq] using hu_sq
            · right; right; right; rw [h]
              have hu4 : u ^ (4 : ℤ) = 1 := by
                simpa using hu_ord ▸ pow_orderOf_eq_one u
              calc u ^ (3 : ℤ) = u ^ (4 : ℤ) * u⁻¹ := by group
                _ = u⁻¹ := by rw [hu4, one_mul]
          have hsub_v : x = 1 ∨ x = v ∨ x = QuaternionGroup.a n ∨ x = v⁻¹ := by
            have hv_ord : orderOf v = 4 := by
              refine orderOf_eq_prime_pow (p := 2) (n := 1) ?_ ?_
              · rw [pow_one, hv_sq]; exact ha_ne1
              · rw [show 2 ^ (1 + 1) = 2 * 2 by norm_num, pow_mul, hv_sq, hz_sq]
            obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hv_mem
            rw [← hm, ← zpow_mod_orderOf v m, hv_ord, show ((4 : ℕ) : ℤ) = (4 : ℤ) by rfl]
            have h0 : 0 ≤ m % (4 : ℤ) := Int.emod_nonneg m (by decide)
            have h4 : m % (4 : ℤ) < 4 := Int.emod_lt_of_pos m (by decide)
            have hm4 : m % (4 : ℤ) = 0 ∨ m % (4 : ℤ) = 1 ∨
                m % (4 : ℤ) = 2 ∨ m % (4 : ℤ) = 3 := by omega
            rcases hm4 with h | h | h | h
            · left; rw [h, zpow_zero]
            · right; left; rw [h, zpow_one]
            · right; right; left; rw [h]; simpa [sq] using hv_sq
            · right; right; right; rw [h]
              have hv4 : v ^ (4 : ℤ) = 1 := by
                simpa using hv_ord ▸ pow_orderOf_eq_one v
              calc v ^ (3 : ℤ) = v ^ (4 : ℤ) * v⁻¹ := by group
                _ = v⁻¹ := by rw [hv4, one_mul]
          have h2n_eq : (n : ZMod (2 * n)) + (n : ZMod (2 * n)) = 0 := by
            have hnat : ((2 * n : ℕ) : ZMod (2 * n)) = 0 := ZMod.natCast_self (2 * n)
            simpa [Nat.cast_mul, Nat.cast_ofNat, two_mul] using hnat
          have ha0 : (QuaternionGroup.a (0 : ZMod (2 * n)) : QuaternionGroup n) = 1 := rfl
          have hu_inv : u⁻¹ = QuaternionGroup.xa (n : ZMod (2 * n)) := by
            rw [inv_eq_of_mul_eq_one_right]
            simp only [u, QuaternionGroup.xa_mul_xa, sub_zero, h2n_eq, ha0]
          have hv_inv : v⁻¹ = QuaternionGroup.xa (n + 1 : ZMod (2 * n)) := by
            rw [inv_eq_of_mul_eq_one_right]
            have hexp' : (n : ZMod (2 * n)) + (n + 1) - 1 = n + n := by ring
            simp only [v, QuaternionGroup.xa_mul_xa, hexp', h2n_eq, ha0]
          have h0_ne_1 : (0 : ZMod (2 * n)) ≠ 1 := by
            intro h
            have hval := congrArg ZMod.val h
            rw [ZMod.val_zero, ZMod.val_one_eq_one_mod,
              Nat.mod_eq_of_lt (by omega : 1 < 2 * n)] at hval
            omega
          have h0_ne_n1 : (0 : ZMod (2 * n)) ≠ n + 1 := by
            intro h
            have hdvd : 2 * n ∣ n + 1 := (ZMod.natCast_eq_zero_iff (n + 1) (2 * n)).mp
              (by simpa using h.symm)
            have hle := Nat.le_of_dvd (by omega) hdvd
            omega
          have hn_ne_1 : (n : ZMod (2 * n)) ≠ 1 := by
            intro h
            have hdvd : 2 * n ∣ n - 1 := by
              have h' : ((n - 1 : ℕ) : ZMod (2 * n)) = 0 := by
                rw [Nat.cast_sub (by omega : 1 ≤ n), h, Nat.cast_one, sub_self]
              exact (ZMod.natCast_eq_zero_iff _ _).mp h'
            have hle := Nat.le_of_dvd (by omega) hdvd
            omega
          have hn_ne_n1 : (n : ZMod (2 * n)) ≠ n + 1 := by
            intro h
            have h01 : (0 : ZMod (2 * n)) = 1 := by
              have := congrArg (· - (n : ZMod (2 * n))) h
              simpa using this
            exact h0_ne_1 h01
          rcases hsub_u with rfl | rfl | rfl | rfl
          · exact hx1 rfl
          · rcases hsub_v with h | h | h | h
            · exact hx1 h
            · exact h0_ne_1 (QuaternionGroup.xa.inj h)
            · exact hxz h
            · rw [hv_inv, QuaternionGroup.xa.injEq] at h; exact h0_ne_n1 h
          · exact hxz rfl
          · rcases hsub_v with h | h | h | h
            · exact hx1 h
            · rw [hu_inv, QuaternionGroup.xa.injEq] at h; exact hn_ne_1 h
            · exact hxz h
            · rw [hu_inv, hv_inv, QuaternionGroup.xa.injEq] at h; exact hn_ne_n1 h
        rcases hadj_u.2 with hxu | hux <;> rcases hadj_v.2 with hxv | hvx
        · exact hnot_in_both_uv ⟨hxu, hxv⟩
        · have huv : v ∈ Subgroup.zpowers u := (Subgroup.zpowers_le.mpr hxu) hvx
          have : u * v = v * u := (Subgroup.mem_zpowers_iff.mp huv).elim fun m hm ↦ by
            rw [← hm]; exact (Commute.zpow_right rfl m).eq
          exact huv_not_comm this
        · have hvu : u ∈ Subgroup.zpowers v := (Subgroup.zpowers_le.mpr hxv) hux
          have : u * v = v * u := (Subgroup.mem_zpowers_iff.mp hvu).elim fun m hm ↦ by
            rw [← hm]; exact (Commute.zpow_left rfl m).eq
          exact huv_not_comm this
        · exact hnot_both_in_x ⟨hux, hvx⟩
  · rcases hx with rfl | rfl
    · exact Group.powerGraph_adj_one_left.mpr hy.symm
    · rw [Group.powerGraph_adj]
      by_cases hy1 : y = 1
      · exact ⟨hy, Or.inr (hy1 ▸ one_mem _)⟩
      · refine ⟨hy, Or.inl ?_⟩
        obtain ⟨m, hm⟩ := hpp.exists_orderOf_eq_pow y
        have hm_pos : 0 < m := by
          by_contra hm0
          have hm0' : m = 0 := by omega
          rw [hm0', pow_zero] at hm
          exact hy1 (orderOf_eq_one_iff.mp hm)
        have hz_pow : orderOf (y ^ (2 ^ (m - 1))) = 2 := by
          rw [orderOf_pow, hm, Nat.gcd_eq_right (Nat.pow_dvd_pow 2 (by omega)),
            ← Nat.pow_sub_mul_pow 2 (by omega : m - 1 ≤ m),
            show m - (m - 1) = 1 by omega, pow_one,
            Nat.mul_div_cancel _ (pow_pos (by decide) _)]
        have hy_eq : y ^ (2 ^ (m - 1)) = QuaternionGroup.a n :=
          (QuaternionGroup.orderOf_eq_two_iff hn0).mp hz_pow
        rw [← hy_eq]
        exact Subgroup.npow_mem_zpowers y _

private lemma mulEquiv_universalVerts_map {H : Type*} [Group H] (e : G ≃* H) :
    e '' (Group.powerGraph G).universalVerts = (Group.powerGraph H).universalVerts := by
  ext y
  simp only [Set.mem_image, mem_universalVerts_iff]
  refine ⟨?_, fun hy ↦ ⟨e.symm y, fun x hx ↦ ?_, e.apply_symm_apply y⟩⟩
  · rintro ⟨x, hx, rfl⟩ w hw
    have hne : x ≠ e.symm w := fun h ↦ hw (by rw [h, e.apply_symm_apply])
    have := e.powerGraphIso.map_adj_iff.mpr (hx (e.symm w) hne)
    simpa [MulEquiv.powerGraphIso_apply, e.apply_symm_apply] using this
  · have hne : y ≠ e x := fun h ↦ hx (by rw [h, e.symm_apply_apply])
    have hadj := hy (e x) hne
    rw [← e.powerGraphIso_apply x] at hadj
    rw [← e.apply_symm_apply y, ← e.powerGraphIso_apply (e.symm y)] at hadj
    exact e.powerGraphIso.map_adj_iff.mp hadj

/-- **Proposition (`\label{S>1}`, Cameron 2010 Prop. 4)**: if `Group.powerGraph G` of a finite
group `G` has more than one universal vertex (`1 < Nat.card (Group.powerGraph G).universalVerts`),
then one of the following three cases holds:
(a) `G` is cyclic of prime-power order and `(Group.powerGraph G).universalVerts = Set.univ`;
(b) `G` is cyclic of non-prime-power order, `universalVerts` consists of `1` and all generators,
and `Nat.card (Group.powerGraph G).universalVerts = 1 + Nat.totient (Nat.card G)`;
(c) `G` is a generalized quaternion `2`-group (`QuaternionGroup (2 ^ k)` with `1 ≤ k`),
`universalVerts` consists of `1` and its unique involution, and `Nat.card _ = 2`. -/
theorem universalVerts_classify [Finite G]
    (hS : 1 < Nat.card (Group.powerGraph G).universalVerts) :
    (IsCyclic G ∧ IsPrimePow (Nat.card G) ∧ (Group.powerGraph G).universalVerts = Set.univ) ∨
      (IsCyclic G ∧ ¬ IsPrimePow (Nat.card G) ∧
        (Group.powerGraph G).universalVerts = insert 1 {x : G | Subgroup.zpowers x = ⊤} ∧
        Nat.card (Group.powerGraph G).universalVerts = 1 + Nat.totient (Nat.card G)) ∨
      (IsPGroup 2 G ∧ (∃ k : ℕ, 1 ≤ k ∧ Nonempty (G ≃* QuaternionGroup (2 ^ k))) ∧
        (∃ z : G, orderOf z = 2 ∧ (∀ w : G, orderOf w = 2 → w = z) ∧
          (Group.powerGraph G).universalVerts = {1, z}) ∧
        Nat.card (Group.powerGraph G).universalVerts = 2) := by
  classical
  have hex_g : ∃ g : G, g ∈ (Group.powerGraph G).universalVerts ∧ g ≠ 1 := by
    by_contra hall
    push Not at hall
    have hsub : Subsingleton (Group.powerGraph G).universalVerts :=
      ⟨fun a b ↦ Subtype.ext ((hall a.1 a.2).trans (hall b.1 b.2).symm)⟩
    have hle := Finite.card_le_one_iff_subsingleton.mpr hsub
    omega
  obtain ⟨g, hg_star, hg1⟩ := hex_g
  have hnt : Nontrivial G := ⟨⟨g, 1, hg1⟩⟩
  have hcard_gt1 : 1 < Nat.card G := Finite.one_lt_card
  by_cases hpp : IsPrimePow (Nat.card G)
  · obtain ⟨p, k, hp, hk, hcard⟩ := (isPrimePow_nat_iff (Nat.card G)).mp hpp
    have : Fact p.Prime := ⟨hp⟩
    have hP : IsPGroup p G := isPGroup_iff_card_dvd_pow.mpr ⟨k, hcard ▸ dvd_rfl⟩
    have hno : ∀ H : Subgroup G,
        ¬ Nonempty (H ≃* Multiplicative (ZMod p) × Multiplicative (ZMod p)) := by
      rintro H ⟨e⟩
      have : NeZero p := ⟨hp.ne_zero⟩
      have : Fact (1 < p) := ⟨hp.one_lt⟩
      let a₁ : Multiplicative (ZMod p) × Multiplicative (ZMod p) := (Multiplicative.ofAdd 1, 1)
      let a₂ : Multiplicative (ZMod p) × Multiplicative (ZMod p) := (1, Multiplicative.ofAdd 1)
      let x := (e.symm a₁ : G)
      let y := (e.symm a₂ : G)
      have ha₁_ord : orderOf a₁ = p := by
        refine orderOf_eq_prime ?_ ?_
        · ext <;> simp [a₁]
        · intro h
          have := congrArg (fun q ↦ Multiplicative.toAdd q.1) h
          simp [a₁] at this
      have ha₂_ord : orderOf a₂ = p := by
        refine orderOf_eq_prime ?_ ?_
        · ext <;> simp [a₂]
        · intro h
          have := congrArg (fun q ↦ Multiplicative.toAdd q.2) h
          simp [a₂] at this
      have hx_ord : orderOf x = p := by
        simpa [x, Subgroup.orderOf_coe, MulEquiv.orderOf_eq] using ha₁_ord
      have hy_ord : orderOf y = p := by
        simpa [y, Subgroup.orderOf_coe, MulEquiv.orderOf_eq] using ha₂_ord
      have hpdvd : p ∣ Nat.card G := hcard ▸ dvd_pow_self p hk.ne'
      have hxg :=
        mem_zpowers_of_orderOf_eq_prime_of_mem_universalVerts hg_star hg1 hp hpdvd hx_ord
      have hyg :=
        mem_zpowers_of_orderOf_eq_prime_of_mem_universalVerts hg_star hg1 hp hpdvd hy_ord
      have heq_sub := zpowers_eq_of_mem_cyclic_of_orderOf_eq_prime hp hx_ord hy_ord hxg hyg
      have hy_in_x : y ∈ Subgroup.zpowers x := heq_sub ▸ Subgroup.mem_zpowers y
      obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hy_in_x
      have hm' : e.symm (a₁ ^ m) = e.symm a₂ := by
        apply Subtype.ext
        simpa [x, y] using hm
      have h_eq : a₁ ^ m = a₂ := e.symm.injective hm'
      have h2 := congrArg (MonoidHom.snd (Multiplicative (ZMod p)) (Multiplicative (ZMod p))) h_eq
      rw [map_zpow] at h2
      simp only [a₁, a₂, MonoidHom.coe_snd, one_zpow] at h2
      have := congrArg Multiplicative.toAdd h2
      simp at this
    by_cases hp2 : p = 2
    · subst hp2
      rcases hP.isCyclic_or_quaternion_of_two_of_no_elemAbelian_sq hno with hcyc | ⟨m, hm1, ⟨e⟩⟩
      · left
        refine ⟨hcyc, hpp, universalVerts_eq_univ_iff.mpr ?_⟩
        exact Group.powerGraph_eq_top_iff.mpr ⟨hcyc, Or.inr hpp⟩
      · right; right
        have hm0 : 2 ^ m ≠ 0 := pow_ne_zero m (by decide)
        let z : G := e.symm (QuaternionGroup.a (2 ^ m : ℕ))
        have hz_ord : orderOf z = 2 := by
          rw [MulEquiv.orderOf_eq]
          exact (QuaternionGroup.orderOf_eq_two_iff hm0).mpr rfl
        have hz_uniq : ∀ w : G, orderOf w = 2 → w = z := fun w hw ↦ by
          have hw' : orderOf (e w) = 2 := by rwa [MulEquiv.orderOf_eq]
          have hwe := (QuaternionGroup.orderOf_eq_two_iff hm0).mp hw'
          calc w = e.symm (e w) := (e.symm_apply_apply w).symm
            _ = e.symm (QuaternionGroup.a (2 ^ m : ℕ)) := by rw [hwe]
        have hz_star : (Group.powerGraph G).universalVerts = {1, z} := by
          have hq_star := quaternionGroup_unique_involution_star hm1
          have himg := mulEquiv_universalVerts_map e
          rw [hq_star] at himg
          ext u
          have heu : u ∈ (Group.powerGraph G).universalVerts ↔
              e u ∈ ({1, (QuaternionGroup.a (2 ^ m : ℕ) : QuaternionGroup (2 ^ m))} :
                Set (QuaternionGroup (2 ^ m))) := by
            rw [← himg]
            exact ⟨fun h ↦ ⟨u, h, rfl⟩, fun ⟨v, hv, hvu⟩ ↦ e.injective hvu ▸ hv⟩
          rw [heu, Set.mem_insert_iff, Set.mem_singleton_iff, _root_.map_eq_one_iff e e.injective]
          refine or_congr_right ⟨fun h ↦ e.injective ?_,
            fun h ↦ by rw [h, e.apply_symm_apply]⟩
          simpa [z] using h
        have hz_ne1 : z ≠ 1 := fun h ↦ by rw [h, orderOf_one] at hz_ord; omega
        have hcard_S : Nat.card (Group.powerGraph G).universalVerts = 2 := by
          rw [hz_star, Nat.card_coe_set_eq, Set.ncard_pair (Ne.symm hz_ne1)]
        exact ⟨hP, ⟨m, hm1, ⟨e⟩⟩, ⟨z, hz_ord, hz_uniq, hz_star⟩, hcard_S⟩
    · left
      have hcyc := hP.isCyclic_of_odd_of_no_elemAbelian_sq hp2 hno
      refine ⟨hcyc, hpp, universalVerts_eq_univ_iff.mpr ?_⟩
      exact Group.powerGraph_eq_top_iff.mpr ⟨hcyc, Or.inr hpp⟩
  · right; left
    have hcyc : IsCyclic G := by
      rw [isCyclic_iff_exists_zpowers_eq_top]
      refine ⟨g, (Subgroup.eq_top_iff' _).mpr fun z ↦ ?_⟩
      by_cases hgz : g = z
      · rw [hgz]; exact Subgroup.mem_zpowers z
      · have hadj : (Group.powerGraph G).Adj g z := hg_star hgz
        rcases hadj.2 with hmem | hmem
        · by_contra hz_not_mem
          let H := Subgroup.zpowers z
          have hH_cyc : IsCyclic H := Subgroup.isCyclic_zpowers z
          have hH_not_pp : ¬ IsPrimePow (Nat.card H) := by
            intro hHpp
            obtain ⟨p, k, hp, hk, hHcard⟩ := (isPrimePow_nat_iff (Nat.card H)).mp hHpp
            apply hpp
            have hcard0 : Nat.card G ≠ 0 := (Nat.card_pos (α := G)).ne'
            have hpf_eq : (Nat.card G).primeFactors = {p} := by
              ext q
              simp only [Nat.mem_primeFactors, ne_eq, hcard0, not_false_eq_true, and_true,
                Finset.mem_singleton]
              refine ⟨fun ⟨hq, hqdvd⟩ ↦ ?_, fun hqp ↦ hqp ▸ ?_⟩
              · have hq_dvd_g := prime_dvd_orderOf_of_mem_universalVerts hg_star hg1 hq hqdvd
                have hq_dvd_H : q ∣ Nat.card H :=
                  hq_dvd_g.trans ((Subgroup.orderOf_coe (⟨g, hmem⟩ : H)).symm ▸
                    orderOf_dvd_natCard (⟨g, hmem⟩ : H))
                rw [← hHcard] at hq_dvd_H
                exact ((hp.dvd_iff_eq hq.ne_one).mp (hq.dvd_of_dvd_pow hq_dvd_H)).symm
              · have hp_dvd_H : p ∣ Nat.card H := hHcard ▸ dvd_pow_self p hk.ne'
                exact ⟨hp, hp_dvd_H.trans (Subgroup.card_subgroup_dvd_card H)⟩
            have hpdvd : p ∣ Nat.card G :=
              Nat.dvd_of_mem_primeFactors (hpf_eq ▸ Finset.mem_singleton_self p)
            rw [isPrimePow_nat_iff]
            refine ⟨p, (Nat.card G).factorization p, hp,
              hp.factorization_pos_of_dvd hcard0 hpdvd, ?_⟩
            have hprod := Nat.prod_factorization_pow_eq_self hcard0
            rw [Finsupp.prod, Nat.support_factorization, hpf_eq, Finset.prod_singleton] at hprod
            exact hprod
          let g' : H := ⟨g, hmem⟩
          have hg'1 : g' ≠ 1 := fun h ↦ hg1 (congrArg Subtype.val h)
          have hg'gen : Subgroup.zpowers g' ≠ ⊤ := by
            intro htop
            have hz_in : (⟨z, Subgroup.mem_zpowers z⟩ : H) ∈ Subgroup.zpowers g' :=
              htop ▸ Subgroup.mem_top _
            obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hz_in
            exact hz_not_mem (Subgroup.mem_zpowers_iff.mpr ⟨m, congrArg Subtype.val hm⟩)
          obtain ⟨w', hw'_ne, hw'⟩ := exists_not_powerGraph_adj_of_isCyclic_of_not_isPrimePow
            hH_not_pp hg'1 hg'gen
          apply hw'
          rw [← powerGraph_induce_subgroup G H, SimpleGraph.induce_adj]
          exact hg_star fun h ↦ hw'_ne (Subtype.ext h)
        · exact hmem
    have hS_eq :
        (Group.powerGraph G).universalVerts = insert 1 {x : G | Subgroup.zpowers x = ⊤} := by
      ext x
      simp only [mem_universalVerts_iff, Set.mem_insert_iff, Set.mem_ofPred_eq]
      refine ⟨fun hx ↦ ?_, ?_⟩
      · by_cases hx1 : x = 1
        · exact Or.inl hx1
        · right
          by_contra hxgen
          obtain ⟨y, hxy, hy⟩ := exists_not_powerGraph_adj_of_isCyclic_of_not_isPrimePow
            hpp hx1 hxgen
          exact hy (hx y hxy)
      · rintro (rfl | hxgen) y hy
        · exact Group.powerGraph_adj_one_left.mpr hy.symm
        · rw [Group.powerGraph_adj]
          exact ⟨hy, Or.inr (hxgen ▸ Subgroup.mem_top y)⟩
    have hgen_eq : {x : G | Subgroup.zpowers x = ⊤} = {x : G | orderOf x = Nat.card G} := by
      ext x
      simp only [Set.mem_ofPred_eq]
      refine ⟨fun h ↦ by rw [← Nat.card_zpowers, h, Subgroup.card_top], fun h ↦ ?_⟩
      have hsub : Nat.card (Subgroup.zpowers x) = Nat.card G := by rw [Nat.card_zpowers, h]
      exact Subgroup.eq_top_of_card_eq _ hsub
    have h1_not : (1 : G) ∉ {x : G | Subgroup.zpowers x = ⊤} := by
      simp only [Set.mem_ofPred_eq, Subgroup.zpowers_one_eq_bot]
      intro hbot
      have hcard_top : Nat.card (⊤ : Subgroup G) = Nat.card G := Subgroup.card_top
      have hcard_bot : Nat.card (⊥ : Subgroup G) = 1 := by simp
      rw [← hbot, hcard_bot] at hcard_top
      omega
    let _ : Fintype G := Fintype.ofFinite G
    have hcard_gen : Nat.card {x : G | Subgroup.zpowers x = ⊤} = Nat.totient (Nat.card G) := by
      rw [hgen_eq, Nat.card_eq_fintype_card, ← Set.toFinset_card]
      have hset : ({x : G | orderOf x = Nat.card G} : Set G).toFinset =
          Finset.univ.filter (fun x : G ↦ orderOf x = Fintype.card G) := by
        ext x; simp [Nat.card_eq_fintype_card]
      rw [hset, IsCyclic.card_orderOf_eq_totient dvd_rfl, Nat.card_eq_fintype_card]
    have hcard_S :
        Nat.card (Group.powerGraph G).universalVerts = 1 + Nat.totient (Nat.card G) := by
      rw [hS_eq, Nat.card_coe_set_eq, Set.ncard_insert_of_notMem h1_not,
        ← Nat.card_coe_set_eq, hcard_gen, add_comm]
    exact ⟨hcyc, hpp, hS_eq, hcard_S⟩

/-- **Corollary**: for a finite abelian group `G`, `Group.powerGraph G`
has more than one universal vertex if and only if `G` is nontrivial and cyclic. -/
theorem one_lt_card_universalVerts_iff_of_comm {G : Type*} [CommGroup G] [Finite G] :
    1 < Nat.card (Group.powerGraph G).universalVerts ↔ IsCyclic G ∧ Nontrivial G := by
  classical
  refine ⟨fun hS ↦ ?_, fun ⟨hcyc, hnt⟩ ↦ ?_⟩
  · rcases universalVerts_classify hS with
        ⟨hcyc, hpp, _⟩ | ⟨hcyc, _, _, _⟩ | ⟨_, ⟨k, hk1, ⟨e⟩⟩, _, _⟩
    · have hcard : 1 < Nat.card G := hpp.one_lt
      exact ⟨hcyc, Finite.one_lt_card_iff_nontrivial.mp hcard⟩
    · have hnt : Nontrivial (Group.powerGraph G).universalVerts :=
        Finite.one_lt_card_iff_nontrivial.mp hS
      obtain ⟨⟨x, _⟩, ⟨y, _⟩, hxy⟩ := hnt
      exact ⟨hcyc, ⟨⟨x, y, fun h ↦ hxy (Subtype.ext h)⟩⟩⟩
    · exfalso
      have hm0 : 2 ^ k ≠ 0 := pow_ne_zero k (by decide)
      have hn2 : 2 ≤ 2 ^ k := by
        have := Nat.pow_le_pow_right (by norm_num : 0 < 2) hk1
        simpa using this
      let u : QuaternionGroup (2 ^ k) := QuaternionGroup.xa 0
      let v : QuaternionGroup (2 ^ k) := QuaternionGroup.xa 1
      have hcomm : u * v = v * u := by
        apply e.symm.injective
        rw [map_mul, map_mul, mul_comm]
      have hl : u * v = QuaternionGroup.a (2 ^ k + 1) := by
        simp [u, v, QuaternionGroup.xa_mul_xa]
      have hr : v * u = QuaternionGroup.a (2 ^ k - 1) := by
        simp [u, v, QuaternionGroup.xa_mul_xa, sub_eq_add_neg, add_comm]
      rw [hl, hr, QuaternionGroup.a.injEq] at hcomm
      have h2 : (2 : ZMod (2 * 2 ^ k)) = 0 := by
        have := congrArg (· - ((2 ^ k : ZMod (2 * 2 ^ k)) - 1)) hcomm
        ring_nf at this
        simpa using this
      have hdvd : 2 * 2 ^ k ∣ 2 := (ZMod.natCast_eq_zero_iff 2 (2 * 2 ^ k)).mp h2
      have hle := Nat.le_of_dvd (by decide) hdvd
      omega
  · obtain ⟨g, hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hcyc
    have hg1 : g ≠ 1 := by
      intro h
      rw [h, Subgroup.zpowers_one_eq_bot] at hg
      exact bot_ne_top (α := Subgroup G) hg
    have hg_star : g ∈ (Group.powerGraph G).universalVerts := by
      rw [mem_universalVerts_iff]
      intro y hy
      rw [Group.powerGraph_adj]
      exact ⟨hy, Or.inr (hg ▸ Subgroup.mem_top y)⟩
    have h1_star : (1 : G) ∈ (Group.powerGraph G).universalVerts := by
      rw [mem_universalVerts_iff]
      intro y hy
      exact Group.powerGraph_adj_one_left.mpr hy.symm
    have hnt_S : Nontrivial (Group.powerGraph G).universalVerts :=
      ⟨⟨⟨1, h1_star⟩, ⟨g, hg_star⟩, fun h ↦ hg1 (congrArg Subtype.val h).symm⟩⟩
    exact Finite.one_lt_card

/-- **Section 2.1 Remark**: in a finite group `G`, the degree of `x` in `Group.powerGraph G` is
at least `orderOf x - 1`. -/
theorem orderOf_sub_one_le_card_neighborSet_powerGraph [Finite G] (x : G) :
    orderOf x - 1 ≤ Nat.card ((Group.powerGraph G).neighborSet x) := by
  let _ : Fintype G := Fintype.ofFinite G
  have hsub : (Subgroup.zpowers x : Set G) \ {x} ⊆ (Group.powerGraph G).neighborSet x := by
    intro y hy
    rw [SimpleGraph.mem_neighborSet, Group.powerGraph_adj]
    exact ⟨fun h ↦ hy.2 (Set.mem_singleton_iff.mpr h.symm), Or.inr hy.1⟩
  have hle := Nat.card_le_card_of_injective (Set.inclusion hsub) (Set.inclusion_injective hsub)
  have hx_mem : x ∈ (Subgroup.zpowers x : Set G) := Subgroup.mem_zpowers x
  have hdiff : Nat.card ((Subgroup.zpowers x : Set G) \ {x} : Set G) = orderOf x - 1 := by
    rw [Nat.card_coe_set_eq, Set.ncard_sdiff_singleton_of_mem hx_mem, ← Nat.card_coe_set_eq,
      SetLike.coe_sort_coe, Nat.card_zpowers]
  omega

/-- **Section 2.1 Remark**: for every `x : G` with `x ≠ 1` in a finite group `G`, its neighbor set
in `Group.powerGraph G` is obtained by inserting `1` into its neighbor set in `properPowerGraph G`.
-/
theorem card_neighborSet_powerGraph_eq_properPowerGraph_add_one [Finite G] (x : {g : G // g ≠ 1}) :
    Nat.card ((Group.powerGraph G).neighborSet x.1) =
      Nat.card ((properPowerGraph G).neighborSet x) + 1 := by
  classical
  let s : Set {g : G // g ≠ 1} := (properPowerGraph G).neighborSet x
  have himg : Subtype.val '' s = ((Group.powerGraph G).neighborSet x.1) \ {1} := by
    ext y
    simp only [Set.mem_image, s, SimpleGraph.mem_neighborSet, properPowerGraph_adj,
      Set.mem_sdiff, Set.mem_singleton_iff, Subtype.exists, exists_and_right, exists_eq_right]
    refine ⟨fun ⟨hy1, hadj⟩ ↦ ⟨hadj, hy1⟩, fun ⟨hadj, hy1⟩ ↦ ⟨hy1, hadj⟩⟩
  have h1_mem : (1 : G) ∈ (Group.powerGraph G).neighborSet x.1 := by
    rw [SimpleGraph.mem_neighborSet]
    exact Group.powerGraph_adj_one_right.mpr x.2
  have hcard_img : Nat.card (Subtype.val '' s) = Nat.card s :=
    Nat.card_image_of_injective Subtype.val_injective s
  rw [← hcard_img, himg, Nat.card_coe_set_eq, Nat.card_coe_set_eq,
    Set.ncard_sdiff_singleton_add_one h1_mem (Set.toFinite _)]

end PowerGraphSection

/-! ### 4. Directed Power Graph (Section 2.1) -/

section DirectedPowerGraphSection

variable {G H K : Type*} [Group G] [Group H] [Group K]

variable (G) in
/-- **Definition**: the directed power graph `directedPowerGraph G` on `G`,
where `(x, y)` is a directed arc if and only if `x ≠ y` and `y ∈ Subgroup.zpowers x` (equivalently
`y = x ^ m` for some positive integer `m` when `G` is finite). -/
def directedPowerGraph : Digraph G where
  Adj x y := x ≠ y ∧ y ∈ Subgroup.zpowers x

variable (G) in
/-- Definitional expansion of `directedPowerGraph`. -/
lemma directedPowerGraph_def :
    directedPowerGraph G = { Adj := fun x y ↦ x ≠ y ∧ y ∈ Subgroup.zpowers x } :=
  rfl

/-- Adjacency characterization for `directedPowerGraph G`. -/
@[simp, grind =]
theorem directedPowerGraph_adj {x y : G} :
    (directedPowerGraph G).Adj x y ↔ x ≠ y ∧ y ∈ Subgroup.zpowers x :=
  Iff.rfl

/-- The directed power graph `directedPowerGraph G` is loopless. -/
theorem directedPowerGraph_isLoopless : (directedPowerGraph G).IsLoopless :=
  fun _ h ↦ h.1 rfl

/-- Every non-identity element dominates `1` in `directedPowerGraph G`. -/
theorem directedPowerGraph_adj_one_right {x : G} :
    (directedPowerGraph G).Adj x 1 ↔ x ≠ 1 := by
  simp [one_mem]

/-- In a finite group `G`, `(x, y)` is an arc of `directedPowerGraph G` if and only if `x ≠ y` and
`y = x ^ m` for some positive integer `m`. -/
theorem directedPowerGraph_adj_iff_exists_pos_pow [Finite G] {x y : G} :
    (directedPowerGraph G).Adj x y ↔ x ≠ y ∧ ∃ m : ℕ, 0 < m ∧ x ^ m = y := by
  simp only [directedPowerGraph_adj, ← mem_powers_iff_mem_zpowers, Submonoid.mem_powers_iff]
  refine and_congr_right fun _ ↦ ⟨fun ⟨m, hm⟩ ↦ ?_, fun ⟨m, _, hm⟩ ↦ ⟨m, hm⟩⟩
  by_cases hm0 : m = 0
  · subst hm0
    rw [pow_zero] at hm
    exact ⟨orderOf x, orderOf_pos x, by rw [pow_orderOf_eq_one, hm]⟩
  · exact ⟨m, Nat.pos_of_ne_zero hm0, hm⟩

/-- **Remark (`\label{PG_transitive}`, repaired for loopless arcs)**: `directedPowerGraph G` is
quasi-transitive: if `(x, y)` and `(y, z)` are arcs and `x ≠ z`, then `(x, z)` is an arc.
(Without `x ≠ z`, elements of order `≥ 3` give symmetric 2-cycles `(x, x⁻¹)` and `(x⁻¹, x)` with no
self-loop `(x, x)`.) -/
theorem directedPowerGraph_adj_trans_of_ne {x y z : G} (hxz : x ≠ z)
    (hxy : (directedPowerGraph G).Adj x y) (hyz : (directedPowerGraph G).Adj y z) :
    (directedPowerGraph G).Adj x z :=
  ⟨hxz, (Subgroup.zpowers_le.mpr hxy.2) hyz.2⟩

/-- The reflexive closure of `(directedPowerGraph G).Adj` is transitive. -/
theorem reflGen_directedPowerGraph_trans {x y z : G}
    (hxy : Relation.ReflGen (directedPowerGraph G).Adj x y)
    (hyz : Relation.ReflGen (directedPowerGraph G).Adj y z) :
    Relation.ReflGen (directedPowerGraph G).Adj x z := by
  rcases hxy with rfl | hxy
  · exact hyz
  · rcases hyz with rfl | hyz
    · exact Relation.ReflGen.single hxy
    · by_cases hxz : x = z
      · rw [hxz]
      · exact Relation.ReflGen.single (directedPowerGraph_adj_trans_of_ne hxz hxy hyz)

/-- **Remark (`\label{isoGroup-isoGraph}`, undirected part)**: every group isomorphism
`e : G ≃* H` induces a graph isomorphism `Group.powerGraph G ≃g Group.powerGraph H`. -/
def mulEquiv_powerGraphIso (e : G ≃* H) : Group.powerGraph G ≃g Group.powerGraph H :=
  e.powerGraphIso

/-- Evaluation of `mulEquiv_powerGraphIso`. -/
@[simp]
theorem mulEquiv_powerGraphIso_apply (e : G ≃* H) (x : G) :
    mulEquiv_powerGraphIso e x = e x := rfl

private lemma mem_zpowers_map_iff_directed (e : G ≃* H) {x y : G} :
    e y ∈ Subgroup.zpowers (e x) ↔ y ∈ Subgroup.zpowers x := by
  simp only [Subgroup.mem_zpowers_iff]
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨k, e.injective (by simpa [map_zpow] using hk)⟩,
    fun ⟨k, hk⟩ ↦ ⟨k, by rw [← hk, map_zpow]⟩⟩

/-- **Remark (`\label{isoGroup-isoGraph}`, directed part)**: every group isomorphism
`e : G ≃* H` induces a digraph isomorphism `(directedPowerGraph G).Iso (directedPowerGraph H)`. -/
def mulEquiv_directedPowerGraphIso (e : G ≃* H) :
    (directedPowerGraph G).Iso (directedPowerGraph H) where
  toEquiv := e.toEquiv
  map_rel_iff' := by
    intro u v
    simp [directedPowerGraph_adj, e.injective.eq_iff, mem_zpowers_map_iff_directed]

/-- Evaluation of `mulEquiv_directedPowerGraphIso`. -/
@[simp]
theorem mulEquiv_directedPowerGraphIso_apply (e : G ≃* H) (x : G) :
    mulEquiv_directedPowerGraphIso e x = e x := rfl

/-- Evaluation of `(mulEquiv_directedPowerGraphIso e).symm`. -/
@[simp]
theorem mulEquiv_directedPowerGraphIso_symm_apply (e : G ≃* H) (y : H) :
    (mulEquiv_directedPowerGraphIso e).symm y = e.symm y := rfl

variable (G) in
/-- **Remark**: the underlying undirected simple graph of
`directedPowerGraph G` equals `Group.powerGraph G`. -/
theorem directedPowerGraph_toSimpleGraphInclusive :
    (directedPowerGraph G).toSimpleGraphInclusive = Group.powerGraph G := by
  ext x y
  simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, directedPowerGraph_adj,
    Group.powerGraph_adj, ne_eq]
  grind

/-- **Remark (`\label{Edge-Arcs}`, adjacency form)**: `{x, y}` is an edge of `Group.powerGraph G`
if and only if `(x, y)` or `(y, x)` is an arc of `directedPowerGraph G`. -/
theorem powerGraph_adj_iff_directedPowerGraph_adj {x y : G} :
    (Group.powerGraph G).Adj x y ↔
      (directedPowerGraph G).Adj x y ∨ (directedPowerGraph G).Adj y x := by
  rw [← directedPowerGraph_toSimpleGraphInclusive G]
  simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, directedPowerGraph_adj,
    ne_eq]
  grind

end DirectedPowerGraphSection

/-! ### 5. Worked Examples (Chapter 2.1, Lines 1055–1085) -/

section WorkedExamples

/-- **Chapter 2.1 Example (`C_8`, Fig. `\label{UPG_C_8}`)**: `P(C_8)` is complete and every
vertex is a universal (star) vertex. -/
theorem c8_powerGraph_complete_universalVerts :
    let G := Multiplicative (ZMod 8)
    Group.powerGraph G = ⊤ ∧ (Group.powerGraph G).universalVerts = Set.univ := by
  intro G
  have htop : Group.powerGraph G = ⊤ := by
    rw [powerGraph_eq_top_iff_of_isCyclic]
    right
    have hcard : Nat.card G = 8 := by
      rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    rw [hcard]
    exact ⟨2, 3, by decide, by decide, by norm_num⟩
  exact ⟨htop, universalVerts_eq_univ_iff.mpr htop⟩

/-- **Chapter 2.1 Example (`C_6`, Fig. `\label{UPG_C_6}`)**: in `C_6 = Multiplicative (ZMod 6)`,
`(Group.powerGraph G).universalVerts` consists of `{1, a, a^5}` (`Nat.card = 3`), whereas
`a^2, a^3, a^4` are not universal vertices. -/
theorem c6_universalVerts_eq :
    let G := Multiplicative (ZMod 6)
    (Group.powerGraph G).universalVerts =
        {1, Multiplicative.ofAdd (1 : ZMod 6), Multiplicative.ofAdd (5 : ZMod 6)} ∧
      Nat.card (Group.powerGraph G).universalVerts = 3 ∧
      Multiplicative.ofAdd (2 : ZMod 6) ∉ (Group.powerGraph G).universalVerts ∧
      Multiplicative.ofAdd (3 : ZMod 6) ∉ (Group.powerGraph G).universalVerts ∧
      Multiplicative.ofAdd (4 : ZMod 6) ∉ (Group.powerGraph G).universalVerts := by
  intro G
  have hcardG : Nat.card G = 6 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hord1 : orderOf (Multiplicative.ofAdd (1 : ZMod 6) : G) = 6 := by
    rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
  have hord5 : orderOf (Multiplicative.ofAdd (5 : ZMod 6) : G) = 6 := by
    rw [show (Multiplicative.ofAdd (5 : ZMod 6) : G) =
      (Multiplicative.ofAdd (1 : ZMod 6) : G)⁻¹ from by decide, orderOf_inv]
    exact hord1
  have hord2 : orderOf (Multiplicative.ofAdd (2 : ZMod 6) : G) = 3 := by
    rw [orderOf_ofAdd_eq_addOrderOf, addOrderOf_eq_iff (by decide)]
    exact ⟨by decide, fun m hm hm0 ↦ by interval_cases m <;> decide⟩
  have hord3 : orderOf (Multiplicative.ofAdd (3 : ZMod 6) : G) = 2 := by
    rw [orderOf_ofAdd_eq_addOrderOf, addOrderOf_eq_iff (by decide)]
    exact ⟨by decide, fun m hm hm0 ↦ by interval_cases m; decide⟩
  have hord4 : orderOf (Multiplicative.ofAdd (4 : ZMod 6) : G) = 3 := by
    rw [show (Multiplicative.ofAdd (4 : ZMod 6) : G) =
      (Multiplicative.ofAdd (2 : ZMod 6) : G)⁻¹ from by decide, orderOf_inv]
    exact hord2
  have hn23 : ¬ (Group.powerGraph G).Adj (Multiplicative.ofAdd 2) (Multiplicative.ofAdd 3) := by
    rintro ⟨_, h | h⟩
    · have := orderOf_dvd_of_mem_zpowers h; rw [hord2, hord3] at this; revert this; decide
    · have := orderOf_dvd_of_mem_zpowers h; rw [hord3, hord2] at this; revert this; decide
  have hn43 : ¬ (Group.powerGraph G).Adj (Multiplicative.ofAdd 4) (Multiplicative.ofAdd 3) := by
    rintro ⟨_, h | h⟩
    · have := orderOf_dvd_of_mem_zpowers h; rw [hord4, hord3] at this; revert this; decide
    · have := orderOf_dvd_of_mem_zpowers h; rw [hord3, hord4] at this; revert this; decide
  have hgen_star : ∀ {g : G}, orderOf g = 6 → g ∈ (Group.powerGraph G).universalVerts := by
    intro g hg
    have htop : Subgroup.zpowers g = ⊤ :=
      Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hg, hcardG])
    exact fun {y} hy ↦ ⟨hy, Or.inr (htop ▸ Subgroup.mem_top y)⟩
  have hS_eq : (Group.powerGraph G).universalVerts =
      {1, Multiplicative.ofAdd (1 : ZMod 6), Multiplicative.ofAdd (5 : ZMod 6)} := by
    ext x
    obtain ⟨a, rfl⟩ : ∃ a : ZMod 6, Multiplicative.ofAdd a = x := ⟨x.toAdd, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    fin_cases a
    · exact ⟨fun _ ↦ Or.inl rfl, fun _ y hy ↦ Group.powerGraph_adj_one_left.mpr hy.symm⟩
    · exact ⟨fun _ ↦ Or.inr (Or.inl rfl), fun _ ↦ hgen_star hord1⟩
    · exact ⟨fun hx ↦ (hn23 (hx (by decide))).elim,
        by rintro (h | h | h) <;> exact absurd h (by decide)⟩
    · exact ⟨fun hx ↦ (hn23 (hx (by decide)).symm).elim,
        by rintro (h | h | h) <;> exact absurd h (by decide)⟩
    · exact ⟨fun hx ↦ (hn43 (hx (by decide))).elim,
        by rintro (h | h | h) <;> exact absurd h (by decide)⟩
    · exact ⟨fun _ ↦ Or.inr (Or.inr rfl), fun _ ↦ hgen_star hord5⟩
  have hcardS : Nat.card (Group.powerGraph G).universalVerts = 3 := by
    have h15 : (Multiplicative.ofAdd (1 : ZMod 6) : G) ≠ Multiplicative.ofAdd 5 := by decide
    have h01 : (1 : G) ≠ Multiplicative.ofAdd 1 := by decide
    have h05 : (1 : G) ≠ Multiplicative.ofAdd 5 := by decide
    rw [hS_eq, Nat.card_coe_set_eq, Set.ncard_insert_of_notMem (by simp [h01, h05]),
      Set.ncard_pair h15]
  refine ⟨hS_eq, hcardS, ?_, ?_, ?_⟩ <;> rw [hS_eq] <;> simp only [Set.mem_insert_iff,
    Set.mem_singleton_iff] <;> decide

/-- **Chapter 2.1 Example (`Q_8`, Fig. `\label{UPG_Q_8}`)**: in `Q_8 = QuaternionGroup 2`,
the universal vertices are `{1, -1}` (`{1, QuaternionGroup.a 2}`), of cardinality `2`. -/
theorem q8_universalVerts_eq :
    let G := QuaternionGroup 2
    (Group.powerGraph G).universalVerts = {1, QuaternionGroup.a (2 : ZMod 4)} ∧
      Nat.card (Group.powerGraph G).universalVerts = 2 ∧
      orderOf (QuaternionGroup.a (2 : ZMod 4) : G) = 2 := by
  intro G
  have hstar := quaternionGroup_unique_involution_star (k := 1) (le_refl 1)
  change (Group.powerGraph G).universalVerts = {1, QuaternionGroup.a (2 : ZMod 4)} at hstar
  have hord : orderOf (QuaternionGroup.a (2 : ZMod 4) : G) = 2 :=
    (QuaternionGroup.orderOf_eq_two_iff (n := 2) (by decide)).mpr rfl
  have hne : (1 : G) ≠ QuaternionGroup.a (2 : ZMod 4) := fun h ↦ by
    rw [← h, orderOf_one] at hord; omega
  have hcard : Nat.card (Group.powerGraph G).universalVerts = 2 := by
    rw [hstar, Nat.card_coe_set_eq, Set.ncard_pair hne]
  exact ⟨hstar, hcard, hord⟩

private lemma zmod4_directed_arc_iff :
    ∀ i j : ZMod 4, (i ≠ j ∧ ∃ m : Fin 4, (m.1 : ZMod 4) * i = j) ↔
      (j = 0 ∧ i ≠ 0) ∨ (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) ∨
        (i = 1 ∧ j = 2) ∨ (i = 3 ∧ j = 2) := by
  decide

/-- **Chapter 2.1 Example (`D_4`, Fig. `\label{DPG_D_4_labeled}`)**: exact `11`-arc characterization
of `directedPowerGraph (DihedralGroup 4)`. -/
theorem directedPowerGraph_dihedralFour_adj_iff (u v : DihedralGroup 4) :
    (directedPowerGraph (DihedralGroup 4)).Adj u v ↔
      (v = 1 ∧ u ≠ 1) ∨
        (u = DihedralGroup.r 1 ∧ v = DihedralGroup.r 3) ∨
        (u = DihedralGroup.r 3 ∧ v = DihedralGroup.r 1) ∨
        (u = DihedralGroup.r 1 ∧ v = DihedralGroup.r 2) ∨
        (u = DihedralGroup.r 3 ∧ v = DihedralGroup.r 2) := by
  have hsr_mem : ∀ (j : ZMod 4) (w : DihedralGroup 4),
      w ∈ Subgroup.zpowers (DihedralGroup.sr j) ↔ w = 1 ∨ w = DihedralGroup.sr j := by
    intro j w
    rw [Subgroup.mem_zpowers_iff]
    refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun h ↦ h.elim (fun h ↦ ⟨0, by simp [h]⟩) fun h ↦ ⟨1, by simp [h]⟩⟩
    rw [← zpow_mod_orderOf, DihedralGroup.orderOf_sr, show ((2 : ℕ) : ℤ) = 2 by rfl] at hk
    have h0 := Int.emod_nonneg k (by decide : (2 : ℤ) ≠ 0)
    have h2 := Int.emod_lt_of_pos k (by decide : (0 : ℤ) < 2)
    rcases (by omega : k % (2 : ℤ) = 0 ∨ k % (2 : ℤ) = 1) with h0' | h1'
    · exact Or.inl (by rw [h0', zpow_zero] at hk; exact hk.symm)
    · exact Or.inr (by rw [h1', zpow_one] at hk; exact hk.symm)
  rcases u with i | i <;> rcases v with j | j
  · have hmem_r : DihedralGroup.r j ∈ Subgroup.zpowers (DihedralGroup.r i : DihedralGroup 4) ↔
        ∃ m : Fin 4, (m.1 : ZMod 4) * i = j := by
      rw [Subgroup.mem_zpowers_iff]
      refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun ⟨m, hm⟩ ↦ ⟨(m.1 : ℤ), by
        rw [DihedralGroup.r_zpow]
        exact congrArg DihedralGroup.r (by simpa [mul_comm] using hm)⟩⟩
      rw [DihedralGroup.r_zpow] at hk
      exact ⟨⟨(k : ZMod 4).val, ZMod.val_lt _⟩, by
        simpa [ZMod.natCast_zmod_val, mul_comm] using DihedralGroup.r.inj hk⟩
    simp only [directedPowerGraph_adj, hmem_r, ne_eq, DihedralGroup.r.injEq,
      show (1 : DihedralGroup 4) = DihedralGroup.r 0 from DihedralGroup.r_zero.symm]
    exact zmod4_directed_arc_iff i j
  · simp only [directedPowerGraph_adj, ne_eq]
    refine ⟨fun ⟨_, ⟨k, hk⟩⟩ ↦ by simp [DihedralGroup.r_zpow] at hk, fun h ↦ ?_⟩
    rcases h with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ <;>
      first | cases (h1.trans DihedralGroup.r_zero.symm) | cases h2
  · simp only [directedPowerGraph_adj, hsr_mem, ne_eq]
    refine ⟨fun ⟨hne, hmem⟩ ↦ Or.inl ⟨hmem.resolve_right fun h ↦ hne h.symm,
        fun h ↦ (by cases (h.trans DihedralGroup.r_zero.symm))⟩, fun h ↦ ?_⟩
    rcases h with ⟨hv1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
    · exact ⟨fun h' ↦ (by cases ((h'.trans hv1).trans DihedralGroup.r_zero.symm)), Or.inl hv1⟩
    all_goals cases h1
  · simp only [directedPowerGraph_adj, hsr_mem, ne_eq, DihedralGroup.sr.injEq]
    refine ⟨fun ⟨hne, hmem⟩ ↦ ?_, fun h ↦ ?_⟩
    · rcases hmem with h1 | h2
      · cases (h1.trans DihedralGroup.r_zero.symm)
      · exact (hne h2.symm).elim
    · rcases h with ⟨hv1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩
      · cases (hv1.trans DihedralGroup.r_zero.symm)
      all_goals cases h1

end WorkedExamples

end Papers.arxiv_2208_13042
