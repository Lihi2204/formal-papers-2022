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

public import Mathlib.GroupTheory.Exponent
public import Mathlib.GroupTheory.PGroup
public import Mathlib.SetTheory.Cardinal.NatCard
public import PaperLib.GroupTheory.PGroup.AgemoOhm
public import PaperLib.GroupTheory.PGroup.ElemAbelian
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PaperLib.GroupTheory.PGroup.CentralOmega
import PaperLib.GroupTheory.PGroup.Frattini
import PaperLib.GroupTheory.PGroup.NormalAbelian
import PaperLib.GroupTheory.PGroup.NormalAbelianExponent
import PaperLib.GroupTheory.PGroup.SubgroupCongruence
import Papers.arxiv_2201_07504.ElemAbelianTwoEquality
import Papers.arxiv_2201_07504.ElemAbelianTwoOrderEightAux

/-!
# Auxiliary Lemmas for the General `p = 2` Elementary Abelian Congruence

This module provides reusable counting, orbit-sum, and centralizer-index bounds used by
`ElemAbelianTwoGeneral`:

1. Subgroup-cardinality and fiber helpers: `gen_natCard_map_subtype`,
   `gen_map_subgroupOf_eq_self`, `gen_natCard_subgroupOf_eq`, `gen_exponent_subgroup_dvd`, and
   `gen_dvd_of_fiber_dvd`.
2. `sum_over_subgroups_modEq_normal`: conjugation-invariant sums over subgroup families reduce
   modulo `2` to sums over normal subgroups in the family.
3. `natCard_involutions_centralizer_eq`: `|{x ∈ C_G(E) | x ^ 2 = 1}| = 2 ^ k * (1 + a(E))`
   for an elementary abelian `2`-subgroup `E` of order `2 ^ k`.
4. `maximal_normal_abelian_exp4_bound`: shared Alperin `B`-centralizer index bound for
   `rM = k` and `k + 1 ≤ rM`.

All proofs use standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2201_07504

universe u

/-! ### Shared Subgroup-Card and Fiber Helpers -/

theorem gen_natCard_map_subtype {G : Type u} [Group G] {H : Subgroup G} (K : Subgroup ↥H) :
    Nat.card ↥(K.map H.subtype) = Nat.card ↥K :=
  (Nat.card_congr (Subgroup.equivMapOfInjective K H.subtype H.subtype_injective).toEquiv).symm

theorem gen_map_subgroupOf_eq_self {G : Type u} [Group G] {A B : Subgroup G} (hAB : A ≤ B) :
    (A.subgroupOf B).map B.subtype = A := by
  ext x
  simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, Subgroup.coe_subtype, Subtype.exists,
    exists_and_right, exists_eq_right]
  exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨hAB hx, hx⟩⟩

theorem gen_natCard_subgroupOf_eq {G : Type u} [Group G] {A B : Subgroup G} (hAB : A ≤ B) :
    Nat.card ↥(A.subgroupOf B) = Nat.card ↥A := by
  rw [← gen_natCard_map_subtype (A.subgroupOf B), gen_map_subgroupOf_eq_self hAB]

theorem gen_exponent_subgroup_dvd {G : Type u} [Group G] (H : Subgroup G) :
    Monoid.exponent ↥H ∣ Monoid.exponent G :=
  Monoid.exponent_dvd_of_forall_pow_eq_one fun x ↦ Subtype.ext (Monoid.pow_exponent_eq_one x.1)

theorem gen_dvd_of_fiber_dvd {α β : Type*} [Finite α] [Finite β] {d : ℕ} (f : α → β)
    (hf : ∀ b : β, d ∣ Nat.card {a : α // f a = b}) :
    d ∣ Nat.card α := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let _ : Fintype β := Fintype.ofFinite β
  have hpart : α ≃ Σ b : β, {a : α // f a = b} := (Equiv.sigmaFiberEquiv f).symm
  rw [Nat.card_congr hpart, Nat.card_eq_fintype_card, Fintype.card_sigma]
  refine Finset.dvd_sum fun b _ ↦ ?_
  rw [← Nat.card_eq_fintype_card]
  exact hf b

/-! ### Conjugation Orbit-Sum Parity -/

/-- For a finite `2`-group `G`, a conjugation-invariant family `S` of subgroups, and a
conjugation-invariant function `f : Subgroup G → ℕ`, the sum of `f` over `S` is congruent
modulo `2` to the sum of `f` over the normal subgroups in `S`. -/
theorem sum_over_subgroups_modEq_normal {G : Type u} [Group G] [Finite G]
    (hG : IsPGroup 2 G) (S : Set (Subgroup G))
    (hS : ∀ (g : G) (K : Subgroup G), K ∈ S → K.map (MulAut.conj g).toMonoidHom ∈ S)
    (f : Subgroup G → ℕ)
    (hf : ∀ (g : G) (K : Subgroup G), K ∈ S →
      f (K.map (MulAut.conj g).toMonoidHom) = f K) :
    let _ : Fintype S := Fintype.ofFinite S
    let _ : Fintype {K : Subgroup G | K ∈ S ∧ K.Normal} := Fintype.ofFinite _
    (∑ K : S, f K.1) ≡ ∑ K : {K : Subgroup G | K ∈ S ∧ K.Normal}, f K.1 [MOD 2] := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype S := Fintype.ofFinite S
  let _ : Fintype {K : Subgroup G | K ∈ S ∧ K.Normal} := Fintype.ofFinite _
  let _ : MulAction G S :=
    { smul := fun g K ↦ ⟨K.1.map (MulAut.conj g).toMonoidHom, hS g K.1 K.2⟩
      one_smul := fun K ↦ Subtype.ext <| by
        change K.1.map (MulAut.conj 1).toMonoidHom = K.1
        rw [map_one]
        exact Subgroup.map_id K.1
      mul_smul := fun g₁ g₂ K ↦ Subtype.ext <| by
        change K.1.map (MulAut.conj (g₁ * g₂)).toMonoidHom =
          (K.1.map (MulAut.conj g₂).toMonoidHom).map (MulAut.conj g₁).toMonoidHom
        rw [map_mul, Subgroup.map_map]
        rfl }
  let _ : Fintype (MulAction.orbitRel.Quotient G S) := Fintype.ofFinite _
  have hnorm_iff : ∀ K : Subgroup G, K.Normal ↔ ∀ g : G,
      K.map (MulAut.conj g).toMonoidHom = K := fun K ↦ by
    constructor
    · intro hN g
      ext x
      simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact hN.conj_mem y hy g
      · intro hx
        refine ⟨g⁻¹ * x * g, ?_, by group⟩
        simpa using hN.conj_mem x hx g⁻¹
    · intro h
      refine ⟨fun n hn g ↦ ?_⟩
      rw [← h g]
      exact ⟨n, hn, rfl⟩
  let φ : MulAction.orbitRel.Quotient G S → ℕ := fun q ↦
    ∑ x ∈ Finset.univ.filter (fun x : S ↦ Quotient.mk (MulAction.orbitRel G S) x = q), f x.1
  have hsum_part : (∑ K : S, f K.1) = ∑ q : MulAction.orbitRel.Quotient G S, φ q := by
    symm
    exact Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := fun x : S ↦ Quotient.mk (MulAction.orbitRel G S) x)
      (fun _ _ ↦ Finset.mem_univ _) (fun x : S ↦ f x.1)
  have hfix_sum : (∑ K : {K : Subgroup G | K ∈ S ∧ K.Normal}, f K.1) =
      ∑ x ∈ Finset.univ.filter (fun x : S ↦ x ∈ MulAction.fixedPoints G S), f x.1 := by
    refine Finset.sum_bij (fun K _ ↦ ⟨K.1, K.2.1⟩) (fun K _ ↦ ?_) ?_ ?_ ?_
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, MulAction.mem_fixedPoints]
      intro g
      exact Subtype.ext ((hnorm_iff K.1).mp K.2.2 g)
    · intro K₁ _ K₂ _ h
      exact Subtype.ext (congrArg (Subtype.val : S → Subgroup G) h)
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, MulAction.mem_fixedPoints] at hx
      refine ⟨⟨x.1, x.2, (hnorm_iff x.1).mpr fun g ↦ congrArg Subtype.val (hx g)⟩,
        Finset.mem_univ _, rfl⟩
    · intro _ _; rfl
  have horb_mod : ∀ q : MulAction.orbitRel.Quotient G S,
      φ q ≡ ∑ x ∈ (Finset.univ.filter (fun x : S ↦
        Quotient.mk (MulAction.orbitRel G S) x = q)).filter
        (fun x : S ↦ x ∈ MulAction.fixedPoints G S), f x.1 [MOD 2] := by
    intro q
    induction q using Quotient.inductionOn with
    | h x₀ =>
      let Q : Finset S := Finset.univ.filter
        (fun x : S ↦ Quotient.mk (MulAction.orbitRel G S) x =
          Quotient.mk (MulAction.orbitRel G S) x₀)
      have hconst : ∀ x ∈ Q, f x.1 = f x₀.1 := fun x hx ↦ by
        simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        have hrel : (MulAction.orbitRel G S).r x x₀ := Quotient.exact hx
        rcases hrel with ⟨g, rfl⟩
        exact hf g x₀.1 x₀.2
      have hQ_eq : φ (Quotient.mk (MulAction.orbitRel G S) x₀) = Q.card * f x₀.1 := by
        dsimp only [φ]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
      have hdvd_card : Q.card ∣ Nat.card G := by
        have eQ : Q ≃ MulAction.orbit G x₀ :=
          { toFun := fun ⟨x, hx⟩ ↦ ⟨x, by
              have hx' : Quotient.mk (MulAction.orbitRel G S) x =
                  Quotient.mk (MulAction.orbitRel G S) x₀ := (Finset.mem_filter.mp hx).2
              rcases Quotient.exact hx' with ⟨g, hg⟩
              exact MulAction.mem_orbit_iff.mpr ⟨g, hg⟩⟩
            invFun := fun ⟨x, hx⟩ ↦ ⟨x, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, by
                rcases MulAction.mem_orbit_iff.mp hx with ⟨g, hg⟩
                exact Quotient.sound ⟨g, hg⟩⟩⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
        have hQ_orb : Q.card = Nat.card (MulAction.orbit G x₀) := by
          rw [← Fintype.card_coe Q, Nat.card_eq_fintype_card]
          exact Fintype.card_congr eQ
        rw [hQ_orb]
        rw [Nat.card_congr (MulAction.orbitEquivQuotientStabilizer G x₀)]
        exact Subgroup.card_quotient_dvd_card (MulAction.stabilizer G x₀)
      rcases IsPGroup.iff_card.mp hG with ⟨n, hn⟩
      rw [hn] at hdvd_card
      rcases (Nat.dvd_prime_pow Nat.prime_two).mp hdvd_card with ⟨u, _, hu⟩
      by_cases hu0 : u = 0
      · have hcard1 : Q.card = 1 := by rw [hu, hu0, pow_zero]
        obtain ⟨y, hyQ⟩ := Finset.card_eq_one.mp hcard1
        have hx₀Q : x₀ ∈ Q := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
        have hyx₀ : y = x₀ := by
          rw [hyQ, Finset.mem_singleton] at hx₀Q
          exact hx₀Q.symm
        have hx₀_fix : x₀ ∈ MulAction.fixedPoints G S := by
          intro g
          have hgx₀Q : g • x₀ ∈ Q := Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, Quotient.sound ⟨g, rfl⟩⟩
          rw [hyQ, hyx₀, Finset.mem_singleton] at hgx₀Q
          exact hgx₀Q
        have hfilt : Q.filter (fun x : S ↦ x ∈ MulAction.fixedPoints G S) = Q := by
          rw [Finset.filter_eq_self]
          intro x hx
          rw [hyQ, hyx₀, Finset.mem_singleton] at hx
          rwa [hx]
        rw [hfilt]
      · have h2Q : 2 ∣ Q.card := by
          rw [hu]
          exact dvd_pow_self 2 hu0
        have hno_fix : Q.filter (fun x : S ↦ x ∈ MulAction.fixedPoints G S) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro x hx hfix
          have hmem : Quotient.mk (MulAction.orbitRel G S) x =
              Quotient.mk (MulAction.orbitRel G S) x₀ := (Finset.mem_filter.mp hx).2
          rcases Quotient.exact hmem with ⟨g, hgx₀⟩
          have hx₀_eq : x₀ = x := by
            have hgx₀' : g • x₀ = x := hgx₀
            calc x₀ = g⁻¹ • (g • x₀) := (inv_smul_smul g x₀).symm
              _ = g⁻¹ • x := by rw [hgx₀']
              _ = x := hfix g⁻¹
          have hx₀_fix : x₀ ∈ MulAction.fixedPoints G S := fun g' ↦ by
            rw [hx₀_eq]; exact hfix g'
          have hcard1 : Q.card = 1 := Finset.card_eq_one.mpr ⟨x₀, by
            ext z
            simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            constructor
            · intro hz
              rcases Quotient.exact hz with ⟨g', rfl⟩
              exact hx₀_fix g'
            · rintro rfl
              rfl⟩
          omega
        rw [hno_fix, Finset.sum_empty, hQ_eq]
        rcases h2Q with ⟨m, hm⟩
        rw [hm, mul_assoc]
        exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right 2 _)
  have hsum_mod : (∑ q : MulAction.orbitRel.Quotient G S, φ q) ≡
      ∑ q : MulAction.orbitRel.Quotient G S,
        ∑ x ∈ (Finset.univ.filter (fun x : S ↦
          Quotient.mk (MulAction.orbitRel G S) x = q)).filter
          (fun x : S ↦ x ∈ MulAction.fixedPoints G S), f x.1 [MOD 2] := by
    rw [Nat.ModEq]
    have hmod_sum : ∀ s : Finset (MulAction.orbitRel.Quotient G S),
        (∑ q ∈ s, φ q) % 2 =
          (∑ q ∈ s, ∑ x ∈ (Finset.univ.filter (fun x : S ↦
            Quotient.mk (MulAction.orbitRel G S) x = q)).filter
            (fun x : S ↦ x ∈ MulAction.fixedPoints G S), f x.1) % 2 := by
      intro s
      induction s using Finset.induction with
      | empty => simp
      | @insert q s hq ih =>
        have hq' := horb_mod q
        change φ q % 2 = _ at hq'
        rw [Finset.sum_insert hq, Finset.sum_insert hq, Nat.add_mod, hq', ih, ← Nat.add_mod]
    exact hmod_sum Finset.univ
  have hrhs : (∑ q : MulAction.orbitRel.Quotient G S,
      ∑ x ∈ (Finset.univ.filter (fun x : S ↦
        Quotient.mk (MulAction.orbitRel G S) x = q)).filter
        (fun x : S ↦ x ∈ MulAction.fixedPoints G S), f x.1) =
      ∑ x ∈ Finset.univ.filter (fun x : S ↦ x ∈ MulAction.fixedPoints G S), f x.1 := by
    have hcomm : ∀ q : MulAction.orbitRel.Quotient G S,
        (Finset.univ.filter (fun x : S ↦
          Quotient.mk (MulAction.orbitRel G S) x = q)).filter
          (fun x : S ↦ x ∈ MulAction.fixedPoints G S) =
        (Finset.univ.filter (fun x : S ↦ x ∈ MulAction.fixedPoints G S)).filter
          (fun x : S ↦ Quotient.mk (MulAction.orbitRel G S) x = q) := fun q ↦ by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact and_comm
    simp_rw [hcomm]
    exact Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter
      (fun x : S ↦ x ∈ MulAction.fixedPoints G S)) (t := Finset.univ)
      (g := fun x : S ↦ Quotient.mk (MulAction.orbitRel G S) x)
      (fun _ _ ↦ Finset.mem_univ _) (fun x : S ↦ f x.1)
  change (∑ K : S, f K.1) % 2 = _
  rw [hsum_part, hfix_sum, ← hrhs]
  exact hsum_mod

/-! ### Centralizer Involution Count Identity -/

/-- For an elementary abelian `2`-subgroup `E` of order `2 ^ k` in a finite group `G`, the number
of elements `x ∈ C_G(E)` satisfying `x ^ 2 = 1` equals `2 ^ k * (1 + a(E))`, where `a(E)` is the
number of elementary abelian subgroups of order `2 ^ (k + 1)` containing `E`. -/
theorem natCard_involutions_centralizer_eq {G : Type u} [Group G] [Finite G]
    {k : ℕ} {E : Subgroup G} (hEea : E.IsElemAbelian 2) (hEcard : Nat.card ↥E = 2 ^ k) :
    Nat.card {x : ↥(Subgroup.centralizer (E : Set G)) | x ^ 2 = 1} =
      2 ^ k * (1 + Nat.card {K : Subgroup G |
        K.IsElemAbelian 2 ∧ Nat.card ↥K = 2 ^ (k + 1) ∧ E ≤ K}) := by
  classical
  set C : Subgroup G := Subgroup.centralizer (E : Set G)
  have hEcomm : ∀ {a b : G}, a ∈ E → b ∈ E → a * b = b * a := fun {a b} ha hb ↦
    congrArg Subtype.val (hEea.1.is_comm.comm ⟨a, ha⟩ ⟨b, hb⟩)
  have hEC : E ≤ C := fun a ha b hb ↦ (hEcomm ha hb).symm
  let I₂ := {x : ↥C | x ^ 2 = 1}
  let I_in := {x : I₂ | x.1.1 ∈ E}
  let I_out := {x : I₂ | x.1.1 ∉ E}
  have ePart : I₂ ≃ I_in ⊕ I_out :=
    { toFun := fun x ↦ if hx : x.1.1 ∈ E then Sum.inl ⟨x, hx⟩ else Sum.inr ⟨x, hx⟩
      invFun := Sum.elim Subtype.val Subtype.val
      left_inv := fun x ↦ by
        dsimp only
        split_ifs <;> rfl
      right_inv := fun s ↦ by
        rcases s with ⟨x, hx⟩ | ⟨x, hx⟩
        · dsimp only [Sum.elim_inl]
          split_ifs with hx'
          · rfl
          · exact absurd hx hx'
        · dsimp only [Sum.elim_inr]
          split_ifs with hx'
          · exact absurd hx' hx
          · rfl }
  have eIn : I_in ≃ ↥E :=
    { toFun := fun x ↦ ⟨x.1.1.1, x.2⟩
      invFun := fun a ↦ ⟨⟨⟨a.1, hEC a.2⟩, Subtype.ext (by simpa using hEea.2 a.1 a.2)⟩, a.2⟩
      left_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hIn_card : Nat.card I_in = 2 ^ k := by
    rw [Nat.card_congr eIn, hEcard]
  let Over := {K : Subgroup G | K.IsElemAbelian 2 ∧ Nat.card ↥K = 2 ^ (k + 1) ∧ E ≤ K}
  have hsup_prop : ∀ x : I_out,
      (E ⊔ Subgroup.zpowers x.1.1.1).IsElemAbelian 2 ∧
        Nat.card ↥(E ⊔ Subgroup.zpowers x.1.1.1) = 2 ^ (k + 1) ∧
        E ≤ E ⊔ Subgroup.zpowers x.1.1.1 := by
    intro ⟨⟨⟨x, hxC⟩, hx2⟩, hxE⟩
    have hx2G : x ^ 2 = 1 := congrArg Subtype.val hx2
    have hmem_sup : ∀ y ∈ E ⊔ Subgroup.zpowers x,
        ∃ a ∈ E, y = a ∨ y = a * x := fun y hy ↦ by
      have hle : E ⊔ Subgroup.zpowers x ≤
          { carrier := {z | ∃ a ∈ E, z = a ∨ z = a * x}
            one_mem' := ⟨1, E.one_mem, Or.inl rfl⟩
            mul_mem' := by
              rintro y₁ y₂ ⟨a₁, ha₁, h1⟩ ⟨a₂, ha₂, h2⟩
              rcases h1 with h1e | h1e <;> rcases h2 with h2e | h2e
              · rw [h1e, h2e]; exact ⟨a₁ * a₂, E.mul_mem ha₁ ha₂, Or.inl rfl⟩
              · rw [h1e, h2e]; exact ⟨a₁ * a₂, E.mul_mem ha₁ ha₂, Or.inr (by group)⟩
              · rw [h1e, h2e]
                have hcm : x * a₂ = a₂ * x := (hxC a₂ ha₂).symm
                exact ⟨a₁ * a₂, E.mul_mem ha₁ ha₂, Or.inr (by calc
                  a₁ * x * a₂ = a₁ * (x * a₂) := by group
                  _ = a₁ * (a₂ * x) := by rw [hcm]
                  _ = a₁ * a₂ * x := by group)⟩
              · rw [h1e, h2e]
                have hcm : x * a₂ = a₂ * x := (hxC a₂ ha₂).symm
                have hxx : x * x = 1 := by simpa [sq] using hx2G
                refine ⟨a₁ * a₂, E.mul_mem ha₁ ha₂, Or.inl ?_⟩
                calc (a₁ * x) * (a₂ * x) = a₁ * (x * a₂) * x := by group
                  _ = a₁ * (a₂ * x) * x := by rw [hcm]
                  _ = a₁ * a₂ * (x * x) := by group
                  _ = a₁ * a₂ := by rw [hxx, mul_one]
            inv_mem' := by
              rintro y ⟨a, ha, hye | hye⟩
              · rw [hye]; exact ⟨a⁻¹, E.inv_mem ha, Or.inl rfl⟩
              · rw [hye]
                have hcm : x⁻¹ * a⁻¹ = a⁻¹ * x⁻¹ := by
                  have h1 : x * a = a * x := (hxC a ha).symm
                  calc x⁻¹ * a⁻¹ = (a * x)⁻¹ := (mul_inv_rev a x).symm
                    _ = (x * a)⁻¹ := by rw [h1]
                    _ = a⁻¹ * x⁻¹ := mul_inv_rev x a
                have hxinv : x⁻¹ = x := inv_eq_of_mul_eq_one_left (by simpa [sq] using hx2G)
                refine ⟨a⁻¹, E.inv_mem ha, Or.inr ?_⟩
                calc (a * x)⁻¹ = x⁻¹ * a⁻¹ := mul_inv_rev a x
                  _ = a⁻¹ * x⁻¹ := hcm
                  _ = a⁻¹ * x := by rw [hxinv] } :=
        sup_le (fun a ha ↦ ⟨a, ha, Or.inl rfl⟩) (Subgroup.zpowers_le.mpr
          ⟨1, E.one_mem, Or.inr (one_mul x).symm⟩)
      exact hle hy
    have hKea : (E ⊔ Subgroup.zpowers x).IsElemAbelian 2 := by
      refine ⟨⟨⟨fun y₁ y₂ ↦ Subtype.ext ?_⟩⟩, fun y hy ↦ ?_⟩
      · obtain ⟨a₁, ha₁, h1⟩ := hmem_sup y₁.1 y₁.2
        obtain ⟨a₂, ha₂, h2⟩ := hmem_sup y₂.1 y₂.2
        have h12 : a₁ * a₂ = a₂ * a₁ := hEcomm ha₁ ha₂
        have hx1 : x * a₁ = a₁ * x := (hxC a₁ ha₁).symm
        have hx2' : x * a₂ = a₂ * x := (hxC a₂ ha₂).symm
        change y₁.1 * y₂.1 = y₂.1 * y₁.1
        rcases h1 with h1e | h1e <;> rcases h2 with h2e | h2e
        · rw [h1e, h2e]; exact h12
        · rw [h1e, h2e]
          calc a₁ * (a₂ * x) = (a₁ * a₂) * x := by group
            _ = (a₂ * a₁) * x := by rw [h12]
            _ = a₂ * (a₁ * x) := by group
            _ = a₂ * (x * a₁) := by rw [hx1]
            _ = (a₂ * x) * a₁ := by group
        · rw [h1e, h2e]
          calc (a₁ * x) * a₂ = a₁ * (x * a₂) := by group
            _ = a₁ * (a₂ * x) := by rw [hx2']
            _ = (a₁ * a₂) * x := by group
            _ = (a₂ * a₁) * x := by rw [h12]
            _ = a₂ * (a₁ * x) := by group
        · rw [h1e, h2e]
          calc (a₁ * x) * (a₂ * x) = a₁ * (x * a₂) * x := by group
            _ = a₁ * (a₂ * x) * x := by rw [hx2']
            _ = (a₁ * a₂) * (x * x) := by group
            _ = (a₂ * a₁) * (x * x) := by rw [h12]
            _ = a₂ * (a₁ * x) * x := by group
            _ = a₂ * (x * a₁) * x := by rw [hx1]
            _ = (a₂ * x) * (a₁ * x) := by group
      · obtain ⟨a, ha, hye | hye⟩ := hmem_sup y hy
        · rw [hye]; exact hEea.2 a ha
        · rw [hye]
          have hcm : Commute a x := hxC a ha
          rw [hcm.mul_pow, hEea.2 a ha, hx2G, mul_one]
    have hKcard : Nat.card ↥(E ⊔ Subgroup.zpowers x) = 2 ^ (k + 1) := by
      let K := E ⊔ Subgroup.zpowers x
      let eK : ↥K ≃ ↥E ⊕ ↥E :=
        { toFun := fun y ↦
            if hy : y.1 ∈ E then Sum.inl ⟨y.1, hy⟩
            else Sum.inr ⟨y.1 * x, by
              rcases hmem_sup y.1 y.2 with ⟨a, ha, hye | hye⟩
              · exact absurd (hye ▸ ha) hy
              · have hxx : x * x = 1 := by simpa [sq] using hx2G
                rw [hye]
                simpa [mul_assoc, hxx] using ha⟩
          invFun := Sum.elim (fun a ↦ ⟨a.1, Subgroup.mem_sup_left a.2⟩)
            (fun a ↦ ⟨a.1 * x, K.mul_mem (Subgroup.mem_sup_left a.2)
              (Subgroup.mem_sup_right (Subgroup.mem_zpowers x))⟩)
          left_inv := fun y ↦ Subtype.ext <| by
            dsimp only
            split_ifs with hy
            · rfl
            · have hxx : x * x = 1 := by simpa [sq] using hx2G
              calc (y.1 * x) * x = y.1 * (x * x) := by group
                _ = y.1 := by rw [hxx, mul_one]
          right_inv := fun s ↦ by
            rcases s with ⟨a, ha⟩ | ⟨a, ha⟩
            · simp [ha]
            · have haxE : a * x ∉ E := fun hmem ↦ by
                apply hxE
                change x ∈ E
                have heq : x = a⁻¹ * (a * x) := by group
                rw [heq]
                exact E.mul_mem (E.inv_mem ha) hmem
              have hxx : x * x = 1 := by simpa [sq] using hx2G
              dsimp only [Sum.elim_inr]
              rw [dite_eq_right_of_eq_false (eq_false haxE)]
              simp only [Sum.inr.injEq, Subtype.mk.injEq]
              calc (a * x) * x = a * (x * x) := by group
                _ = a := by rw [hxx, mul_one] }
      rw [Nat.card_congr eK, Nat.card_sum, hEcard, pow_succ']
      ring
    exact ⟨hKea, hKcard, le_sup_left⟩
  let Φ : I_out → Over := fun x ↦ ⟨E ⊔ Subgroup.zpowers x.1.1.1, hsup_prop x⟩
  have hfiber : ∀ K : Over, Nat.card {x : I_out // Φ x = K} = 2 ^ k := fun K ↦ by
    rcases K with ⟨K, hKea, hKcard, hEK⟩
    have hKcomm : ∀ {u v : G}, u ∈ K → v ∈ K → u * v = v * u := fun {u v} hu hv ↦
      congrArg Subtype.val (hKea.1.is_comm.comm ⟨u, hu⟩ ⟨v, hv⟩)
    let F := {x : I_out // Φ x = ⟨K, hKea, hKcard, hEK⟩}
    let K_out := {x : ↥K | x.1 ∉ E}
    have eFK : F ≃ K_out :=
      { toFun := fun ⟨⟨⟨⟨x, _⟩, _⟩, hxE⟩, hΦ⟩ ↦
          ⟨⟨x, by
            have hKeq : E ⊔ Subgroup.zpowers x = K := congrArg Subtype.val hΦ
            rw [← hKeq]
            exact Subgroup.mem_sup_right (Subgroup.mem_zpowers x)⟩, hxE⟩
        invFun := fun ⟨⟨x, hxK⟩, hxE⟩ ↦
          have hxC : x ∈ C := fun a ha ↦ hKcomm (hEK ha) hxK
          have hx2 : (⟨x, hxC⟩ : ↥C) ^ 2 = 1 := Subtype.ext (hKea.2 x hxK)
          ⟨⟨⟨⟨x, hxC⟩, hx2⟩, hxE⟩, Subtype.ext <| by
            change E ⊔ Subgroup.zpowers x = K
            have hle : E ⊔ Subgroup.zpowers x ≤ K :=
              sup_le hEK (Subgroup.zpowers_le.mpr hxK)
            have hge : Nat.card ↥(E ⊔ Subgroup.zpowers x) ≥ Nat.card ↥K := by
              rw [(hsup_prop ⟨⟨⟨x, hxC⟩, hx2⟩, hxE⟩).2.1, hKcard]
            exact Subgroup.eq_of_le_of_card_ge hle hge⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hpartK : ↥K ≃ ↥E ⊕ K_out :=
      { toFun := fun x ↦ if hx : x.1 ∈ E then Sum.inl ⟨x.1, hx⟩ else Sum.inr ⟨x, hx⟩
        invFun := Sum.elim (fun a ↦ ⟨a.1, hEK a.2⟩) Subtype.val
        left_inv := fun x ↦ by
          dsimp only
          split_ifs <;> rfl
        right_inv := fun s ↦ by
          rcases s with ⟨a, ha⟩ | ⟨x, hx⟩
          · simp [ha]
          · dsimp only [Sum.elim_inr]
            rw [dite_eq_right_of_eq_false (eq_false hx)] }
    have hsumK := Nat.card_congr hpartK
    rw [Nat.card_sum, hKcard, hEcard] at hsumK
    rw [Nat.card_congr eFK]
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ']; ring
    omega
  have hOut_card : Nat.card I_out = 2 ^ k * Nat.card Over := by
    let _ : Fintype Over := Fintype.ofFinite Over
    let _ : ∀ K : Over, Fintype {x : I_out // Φ x = K} := fun _ ↦ Fintype.ofFinite _
    rw [Nat.card_congr (Equiv.sigmaFiberEquiv Φ).symm, Nat.card_eq_fintype_card,
      Fintype.card_sigma]
    simp_rw [← Nat.card_eq_fintype_card, hfiber, Finset.sum_const, Finset.card_univ,
      ← Nat.card_eq_fintype_card, smul_eq_mul, mul_comm]
  rw [Nat.card_congr ePart, Nat.card_sum, hIn_card, hOut_card, mul_add, mul_one]

/-! ### Shared Alperin Centralizer Index Bound -/

/-- Given a maximal normal elementary abelian `2`-subgroup `A` of `M` containing a central
elementary abelian `2`-subgroup `E` of order `2 ^ k`, and a maximal normal abelian subgroup `B ≥ A`
of exponent dividing `4` satisfying `[C_M(A), B] ≤ E` and `℧₁(B) ≤ E`, we have `tM ≤ k`,
`c' ≤ k * tM`, and `|C_M(B)| ≤ 2 ^ (rM + tM + tM * (e - 2))` where `|A| = 2 ^ rM` and
`|B : A| = 2 ^ tM`. -/
theorem maximal_normal_abelian_exp4_bound {M : Type u} [Group M] [Finite M]
    (hM : IsPGroup 2 M) {k e rM : ℕ} (he2 : 2 ≤ e)
    (hexp : Monoid.exponent M ∣ 2 ^ e)
    {E A B : Subgroup M} (hEA : E ≤ A) (hAB : A ≤ B)
    (hEea : E.IsElemAbelian 2) (hEcard : Nat.card ↥E = 2 ^ k)
    (hAmax : Maximal (fun H : Subgroup M ↦ H.Normal ∧ H.IsElemAbelian 2) A)
    (hAcard : Nat.card ↥A = 2 ^ rM)
    (hBmax : Maximal (fun H : Subgroup M ↦
      H.Normal ∧ IsMulCommutative ↥H ∧ Monoid.exponent ↥H ∣ 2 ^ 2) B)
    (hsq_mem_E : ∀ {x : M}, x ∈ B → x ^ 2 ∈ E)
    (hcomm_CB_E : ∀ {g b : M}, g ∈ Subgroup.centralizer (A : Set M) → b ∈ B →
      g * b * g⁻¹ * b⁻¹ ∈ E) :
    ∃ tM c' nD' : ℕ,
      Nat.card (↥B ⧸ A.subgroupOf B) = 2 ^ tM ∧
      Nat.card (↥(Subgroup.centralizer (A : Set M)) ⧸
        (Subgroup.centralizer (B : Set M)).subgroupOf (Subgroup.centralizer (A : Set M))) =
          2 ^ c' ∧
      Nat.card ↥(Subgroup.centralizer (B : Set M)) = 2 ^ nD' ∧
      tM ≤ k ∧ c' ≤ k * tM ∧ nD' ≤ rM + tM + tM * (e - 2) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hAnorm : A.Normal := hAmax.prop.1
  have hAea : A.IsElemAbelian 2 := hAmax.prop.2
  have hBnorm : B.Normal := hBmax.prop.1
  have hBcomm : IsMulCommutative ↥B := hBmax.prop.2.1
  have hBexp : Monoid.exponent ↥B ∣ 2 ^ 2 := hBmax.prop.2.2
  have hBcomm_val : ∀ {x y : M}, x ∈ B → y ∈ B → x * y = y * x := fun {x y} hx hy ↦
    congrArg Subtype.val (hBcomm.is_comm.comm ⟨x, hx⟩ ⟨y, hy⟩)
  have hBpow4 : ∀ {x : M}, x ∈ B → x ^ 4 = 1 := fun {x} hx ↦ by
    have := (Monoid.exponent_dvd_iff_forall_pow_eq_one.mp hBexp) ⟨x, hx⟩
    simpa using congrArg Subtype.val this
  have hBohm1 : B.ohm 2 1 = A := by
    have hAle : A ≤ B.ohm 2 1 := fun a ha ↦
      Subgroup.mem_ohm_of_pow_eq_one (hAB ha) (by simpa using hAea.2 a ha)
    have hElem : (B.ohm 2 1).IsElemAbelian 2 := by
      refine ⟨⟨⟨fun a b ↦ Subtype.ext (hBcomm_val (Subgroup.ohm_le_self a.2)
        (Subgroup.ohm_le_self b.2))⟩⟩, fun x hx ↦ ?_⟩
      rw [Subgroup.ohm_def] at hx
      refine Subgroup.closure_induction (p := fun y _ ↦ y ^ 2 = 1)
        (fun y hy ↦ by simpa using hy.2) (one_pow 2)
        (fun a b ha hb ha2 hb2 ↦ ?_)
        (fun a _ ha2 ↦ by rw [inv_pow, ha2, inv_one]) hx
      have haB : a ∈ B := Subgroup.ohm_le_self (by rw [Subgroup.ohm_def]; exact ha)
      have hbB : b ∈ B := Subgroup.ohm_le_self (by rw [Subgroup.ohm_def]; exact hb)
      rw [Commute.mul_pow (hBcomm_val haB hbB) 2, ha2, hb2, one_mul]
    exact le_antisymm (hAmax.le_of_ge ⟨Subgroup.ohm_normal, hElem⟩ hAle) hAle
  have hsq_mem_A : ∀ {x : M}, x ∈ B → x ^ 2 ∈ A := fun {x} hx ↦ hEA (hsq_mem_E hx)
  have _ : (A.subgroupOf B).Normal := Subgroup.normal_subgroupOf
  let sqHom : ↥B →* ↥B :=
    { toFun := fun b ↦ b ^ 2
      map_one' := one_pow 2
      map_mul' := fun x y ↦ Commute.mul_pow (hBcomm.is_comm.comm x y) 2 }
  have hsq_ker : sqHom.ker = A.subgroupOf B := by
    ext b
    simp only [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, sqHom, MonoidHom.coe_mk, OneHom.coe_mk]
    constructor
    · intro hb
      rw [← hBohm1]
      exact Subgroup.mem_ohm_of_pow_eq_one b.2 (by simpa using congrArg Subtype.val hb)
    · intro hb
      exact Subtype.ext (by simpa using hAea.2 b.1 hb)
  have hsq_range : sqHom.range ≤ E.subgroupOf B := by
    rintro _ ⟨b, rfl⟩
    exact hsq_mem_E b.2
  rcases IsPGroup.iff_card.mp ((hM.to_subgroup B).to_quotient (A.subgroupOf B)) with ⟨tM, htM⟩
  have htM_le : tM ≤ k := by
    have heq' := Nat.card_congr (QuotientGroup.quotientKerEquivRange sqHom).toEquiv
    have hle' : Nat.card ↥sqHom.range ≤ Nat.card ↥(E.subgroupOf B) :=
      Nat.card_le_card_of_injective (Subgroup.inclusion hsq_range)
        (Subgroup.inclusion_injective hsq_range)
    rw [hsq_ker, htM] at heq'
    rw [← heq', gen_natCard_subgroupOf_eq (hEA.trans hAB), hEcard] at hle'
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hle'
  have hBcard : Nat.card ↥B = 2 ^ (rM + tM) := by
    have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup (A.subgroupOf B)
    rw [htM, gen_natCard_subgroupOf_eq hAB, hAcard, ← pow_add, add_comm] at hmul
    exact hmul
  set C_M : Subgroup M := Subgroup.centralizer (A : Set M)
  set D_M : Subgroup M := Subgroup.centralizer (B : Set M)
  have hDC : D_M ≤ C_M := Subgroup.centralizer_le hAB
  have hBD : B ≤ D_M := fun b hb a ha ↦ hBcomm_val ha hb
  have hCD_bound : Nat.card (↥C_M ⧸ D_M.subgroupOf C_M) ≤ 2 ^ (k * tM) := by
    have h1 := natCard_quotient_centralizer_le_of_comm_le hM hAB hEA hBnorm hEea
      hsq_mem_A hcomm_CB_E htM
    rwa [hEcard, ← pow_mul] at h1
  have hDohm2 : D_M.ohm 2 2 = B :=
    hM.ohm_centralizer_eq_of_maximal_normal_abelian_exponent_dvd (s := 2) (by decide) hBmax
  have hDohm2_map : ((⊤ : Subgroup ↥D_M).ohm 2 2).map D_M.subtype = B := by
    rw [Subgroup.map_ohm_of_injective D_M.subtype_injective, Subgroup.map_top,
      Subgroup.range_subtype, hDohm2]
  have hDohm2_cent : (⊤ : Subgroup ↥D_M).ohm 2 2 ≤ Subgroup.center ↥D_M := by
    intro x hx
    rw [Subgroup.mem_center_iff]
    intro y
    apply Subtype.ext
    have hxB : x.1 ∈ B := by
      have hmap : ((⊤ : Subgroup ↥D_M).ohm 2 2).map D_M.subtype = B := hDohm2_map
      rw [← hmap]
      exact ⟨x, hx, rfl⟩
    exact (y.2 x.1 hxB).symm
  have hDohm1_map : ((⊤ : Subgroup ↥D_M).ohm 2 1).map D_M.subtype = A := by
    rw [Subgroup.map_ohm_of_injective D_M.subtype_injective, Subgroup.map_top,
      Subgroup.range_subtype, ← hBohm1]
    refine le_antisymm ?_ (Subgroup.ohm_mono hBD)
    rw [Subgroup.ohm_le_iff]
    intro x hx hx2
    have hx2' : x ^ 2 = 1 := by simpa using hx2
    have hx4 : x ^ (2 ^ 2) = 1 := by
      calc x ^ (2 ^ 2) = (x ^ 2) ^ 2 := by rw [← pow_mul]; rfl
        _ = 1 := by rw [hx2', one_pow]
    have hxB : x ∈ B := hDohm2 ▸ Subgroup.mem_ohm_of_pow_eq_one hx hx4
    exact Subgroup.mem_ohm_of_pow_eq_one hxB hx2
  have hD_bound : Nat.card ↥D_M ≤ 2 ^ (rM + tM + tM * (e - 2)) := by
    have h1 := natCard_le_ohm_two_mul_index_pow (hM.to_subgroup D_M)
      (dvd_trans (gen_exponent_subgroup_dvd D_M) hexp) he2 hDohm2_cent
    have h2card : Nat.card ↥((⊤ : Subgroup ↥D_M).ohm 2 2) = 2 ^ (rM + tM) := by
      rw [← gen_natCard_map_subtype, hDohm2_map, hBcard]
    have h1card : Nat.card ↥((⊤ : Subgroup ↥D_M).ohm 2 1) = 2 ^ rM := by
      rw [← gen_natCard_map_subtype, hDohm1_map, hAcard]
    have hidx_card : Nat.card (↥((⊤ : Subgroup ↥D_M).ohm 2 2) ⧸
        ((⊤ : Subgroup ↥D_M).ohm 2 1).subgroupOf ((⊤ : Subgroup ↥D_M).ohm 2 2)) = 2 ^ tM := by
      have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup
        (((⊤ : Subgroup ↥D_M).ohm 2 1).subgroupOf ((⊤ : Subgroup ↥D_M).ohm 2 2))
      rw [gen_natCard_subgroupOf_eq (Subgroup.ohm_le_succ 1), h2card, h1card] at hmul
      have hpow : 2 ^ (rM + tM) = 2 ^ tM * 2 ^ rM := by rw [add_comm, pow_add]
      exact mul_right_cancel₀ (pow_ne_zero rM (by decide)) (hmul.symm.trans hpow)
    rw [h2card, hidx_card, ← pow_mul, ← pow_add] at h1
    exact h1
  have _ : C_M.Normal := normal_centralizer_of_normal A
  have _ : D_M.Normal := normal_centralizer_of_normal B
  have _ : (D_M.subgroupOf C_M).Normal := Subgroup.normal_subgroupOf
  rcases IsPGroup.iff_card.mp ((hM.to_subgroup C_M).to_quotient (D_M.subgroupOf C_M)) with ⟨c', hc'⟩
  rcases IsPGroup.iff_card.mp (hM.to_subgroup D_M) with ⟨nD', hnD'⟩
  have hc'_le : c' ≤ k * tM := by
    rw [hc'] at hCD_bound
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hCD_bound
  have hnD'_le : nD' ≤ rM + tM + tM * (e - 2) := by
    rw [hnD'] at hD_bound
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hD_bound
  exact ⟨tM, c', nD', htM, hc', hnD', htM_le, hc'_le, hnD'_le⟩

end Papers.arxiv_2201_07504
