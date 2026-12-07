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
import Papers.arxiv_2201_07504.ElemAbelianTwoParity
import Papers.arxiv_2201_07504.ElemAbelianTwoEquality
import Papers.arxiv_2201_07504.ElemAbelianTwoOrderEightAux
import Papers.arxiv_2201_07504.ElemAbelianTwoOrderSixteenAux

/-!
# Odd-Parity Congruence for Elementary Abelian Subgroups of Order `16` (`p = 2, k = 4`)

This module proves `elemAbelian_two_card_sixteen_modEq_one_of_bound`: whenever a finite `2`-group
`G` of order `2 ^ n` and exponent `2 ^ e` satisfies Laffey's rank-`4` inequality `22 + 4 * e ≤ n`,
the number of elementary abelian subgroups of order `16` (`2 ^ 4`) in `G` is odd (`≡ 1 [MOD 2]`).

All proofs use standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2201_07504

universe u

/-! ### Private Helpers -/

private lemma natCard_map_subtype {G : Type u} [Group G] {H : Subgroup G} (K : Subgroup ↥H) :
    Nat.card ↥(K.map H.subtype) = Nat.card ↥K :=
  (Nat.card_congr (Subgroup.equivMapOfInjective K H.subtype H.subtype_injective).toEquiv).symm

private lemma map_subgroupOf_eq_self {G : Type u} [Group G] {A B : Subgroup G} (hAB : A ≤ B) :
    (A.subgroupOf B).map B.subtype = A := by
  ext x
  simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, Subgroup.coe_subtype, Subtype.exists,
    exists_and_right, exists_eq_right]
  exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨hAB hx, hx⟩⟩

private lemma natCard_subgroupOf_eq {G : Type u} [Group G] {A B : Subgroup G} (hAB : A ≤ B) :
    Nat.card ↥(A.subgroupOf B) = Nat.card ↥A := by
  rw [← natCard_map_subtype (A.subgroupOf B), map_subgroupOf_eq_self hAB]

private lemma quotient_subgroup_card_eq_map {G : Type u} [Group G] {N H : Subgroup G}
    [N.Normal] :
    Nat.card (↥H ⧸ (N.subgroupOf H)) = Nat.card ↥(H.map (QuotientGroup.mk' N)) := by
  have _ : (N.subgroupOf H).Normal := Subgroup.normal_subgroupOf
  let π := QuotientGroup.mk' N
  let f : ↥H →* ↥(H.map π) :=
    { toFun := fun x ↦ ⟨π x.1, ⟨x.1, x.2, rfl⟩⟩
      map_one' := Subtype.ext (map_one π)
      map_mul' := fun x y ↦ Subtype.ext (map_mul π x.1 y.1) }
  have hf_surj : Function.Surjective f := by
    rintro ⟨_, ⟨x, hx, rfl⟩⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  have hf_ker : f.ker = N.subgroupOf H := by
    ext x
    simp only [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Subtype.ext_iff, OneMemClass.coe_one]
    exact QuotientGroup.eq_one_iff x.1
  rw [← hf_ker]
  exact Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hf_surj).toEquiv

private lemma exponent_subgroup_dvd {G : Type u} [Group G] (H : Subgroup G) :
    Monoid.exponent ↥H ∣ Monoid.exponent G :=
  Monoid.exponent_dvd_iff_forall_pow_eq_one.mpr fun x ↦
    Subtype.ext (Monoid.pow_exponent_eq_one x.1)

private lemma natCard_lt_of_lt {G : Type u} [Group G] [Finite G] {A B : Subgroup G}
    (hAB : A < B) : Nat.card ↥A < Nat.card ↥B := by
  classical
  let _ : Fintype ↥A := Fintype.ofFinite ↥A
  let _ : Fintype ↥B := Fintype.ofFinite ↥B
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  obtain ⟨b, hbB, hbA⟩ := Set.exists_of_ssubset hAB
  refine Fintype.card_lt_of_injective_of_notMem
    (Subgroup.inclusion hAB.le) (Subgroup.inclusion_injective hAB.le) (b := ⟨b, hbB⟩) ?_
  rintro ⟨⟨a, ha⟩, heq⟩
  have hab : a = b := congrArg Subtype.val heq
  exact hbA (hab ▸ ha)

private lemma zmod2_pow_add {A : Type*} [CommGroup A] {x : A} (hx : x ^ 2 = 1)
    (a b : ZMod 2) : x ^ (a + b).val = x ^ a.val * x ^ b.val := by
  have hsq : x * x = 1 := by simpa [sq] using hx
  have ha : a = 0 ∨ a = 1 := by revert a; decide
  have hb : b = 0 ∨ b = 1 := by revert b; decide
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · simp
  · simp
  · simp
  · have h11 : ((1 : ZMod 2) + 1).val = 0 := by decide
    have h1v : (1 : ZMod 2).val = 1 := by decide
    rw [h11, h1v, pow_zero, pow_one, hsq]

/-! ### Exponent-4 Corner Contradiction -/

private lemma exponent_four_action_contradiction {G : Type u} [Group G]
    {A I : Subgroup G} [A.Normal] [I.Normal] (hIA : I ≤ A)
    (hAea : A.IsElemAbelian 2) (hIcard : Nat.card ↥I = 8)
    (hexp4 : ∀ x : G, x ^ 4 = 1)
    (θ : ↥A →* ↥I) (hθ_surj : Function.Surjective θ)
    (hθ_ker : ∀ a : ↥A, θ a = 1 ↔ a.1 ∈ I)
    (hθ_equiv : ∀ (g : G) (a : ↥A),
      g * (θ a).1 * g⁻¹ = (θ ⟨g * a.1 * g⁻¹, ‹A.Normal›.conj_mem a.1 a.2 g⟩).1)
    {g₀ : G} (hg₀ : g₀ ^ 2 ∉ Subgroup.centralizer (I : Set G))
    (hH_surj : ∀ φ : ↥I →* ↥I, ∃ h : G,
      ∀ a : ↥A, h * a.1 * h⁻¹ = a.1 * (φ (θ a)).1) :
    False := by
  let _ : CommGroup ↥I :=
    { (inferInstance : Group ↥I) with mul_comm := fun a b ↦ hAea.mono hIA |>.1.is_comm.comm a b }
  let _ : CommGroup ↥A :=
    { (inferInstance : Group ↥A) with mul_comm := fun a b ↦ hAea.1.is_comm.comm a b }
  have hI_sq : ∀ z : ↥I, z ^ 2 = 1 := fun z ↦ Subtype.ext (hAea.2 z.1 (hIA z.2))
  have hI_mul_self : ∀ z : ↥I, z * z = 1 := fun z ↦ by simpa [sq] using hI_sq z
  have hI_eq_of_mul : ∀ x y : ↥I, x * y = 1 → x = y := fun x y hxy ↦ by
    calc x = x * (y * y) := by rw [hI_mul_self y, mul_one]
      _ = (x * y) * y := (mul_assoc x y y).symm
      _ = y := by rw [hxy, one_mul]
  let σ : ↥I →* ↥I :=
    { toFun := fun z ↦ ⟨g₀ * z.1 * g₀⁻¹, ‹I.Normal›.conj_mem z.1 z.2 g₀⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun x y ↦ Subtype.ext (by simp only [Subgroup.coe_mul]; group) }
  let τ : ↥A →* ↥A :=
    { toFun := fun a ↦ ⟨g₀ * a.1 * g₀⁻¹, ‹A.Normal›.conj_mem a.1 a.2 g₀⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun x y ↦ Subtype.ext (by simp only [Subgroup.coe_mul]; group) }
  have hτ_four : ∀ a : ↥A, τ (τ (τ (τ a))) = a := fun a ↦ Subtype.ext (by
    change g₀ * (g₀ * (g₀ * (g₀ * a.1 * g₀⁻¹) * g₀⁻¹) * g₀⁻¹) * g₀⁻¹ = a.1
    have h4 : g₀ ^ 4 = 1 := hexp4 g₀
    have hg4 : g₀ ^ 4 = g₀ * g₀ * g₀ * g₀ := by
      rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, sq]
      group
    calc g₀ * (g₀ * (g₀ * (g₀ * a.1 * g₀⁻¹) * g₀⁻¹) * g₀⁻¹) * g₀⁻¹
        = g₀ ^ 4 * a.1 * (g₀ ^ 4)⁻¹ := by rw [hg4]; group
      _ = a.1 := by rw [h4, one_mul, inv_one, mul_one])
  have hσ_four : ∀ z : ↥I, σ (σ (σ (σ z))) = z := fun z ↦ Subtype.ext (by
    change g₀ * (g₀ * (g₀ * (g₀ * z.1 * g₀⁻¹) * g₀⁻¹) * g₀⁻¹) * g₀⁻¹ = z.1
    have h4 : g₀ ^ 4 = 1 := hexp4 g₀
    have hg4 : g₀ ^ 4 = g₀ * g₀ * g₀ * g₀ := by
      rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, sq]
      group
    calc g₀ * (g₀ * (g₀ * (g₀ * z.1 * g₀⁻¹) * g₀⁻¹) * g₀⁻¹) * g₀⁻¹
        = g₀ ^ 4 * z.1 * (g₀ ^ 4)⁻¹ := by rw [hg4]; group
      _ = z.1 := by rw [h4, one_mul, inv_one, mul_one])
  have hθτ : ∀ a : ↥A, θ (τ a) = σ (θ a) := fun a ↦ Subtype.ext (hθ_equiv g₀ a).symm
  have hσ_sq_ne : ∃ w : ↥I, σ (σ w) ≠ w := by
    by_contra h
    push Not at h
    apply hg₀
    intro z hzI
    have h2 := congrArg Subtype.val (h ⟨z, hzI⟩)
    change g₀ * (g₀ * z * g₀⁻¹) * g₀⁻¹ = z at h2
    calc z * g₀ ^ 2 = (g₀ * (g₀ * z * g₀⁻¹) * g₀⁻¹) * (g₀ * g₀) := by rw [h2, sq]
      _ = g₀ ^ 2 * z := by rw [sq]; group
  obtain ⟨w, hw_ne⟩ := hσ_sq_ne
  have hw_σ_ne : σ w ≠ w := fun h ↦ hw_ne (by rw [h, h])
  have h_id_of_φ : ∀ φ : ↥I →* ↥I,
      φ w * σ (σ (σ (φ (σ w)))) * σ (σ (φ (σ (σ w)))) * σ (φ (σ (σ (σ w)))) = 1 := by
    intro φ
    obtain ⟨h, hh⟩ := hH_surj φ
    obtain ⟨a₀, ha₀⟩ := hθ_surj w
    let x : G := g₀ * h
    have hx4 : x ^ 4 = 1 := hexp4 x
    let ι : ↥I →* ↥A := Subgroup.inclusion hIA
    have hθι : ∀ z : ↥I, θ (ι z) = 1 := fun z ↦ (hθ_ker (ι z)).mpr z.2
    have hτ_ι : ∀ z : ↥I, τ (ι z) = ι (σ z) := fun _ ↦ rfl
    let act : ↥A →* ↥A :=
      { toFun := fun a ↦ τ a * ι (σ (φ (θ a)))
        map_one' := by simp [map_one]
        map_mul' := fun a₁ a₂ ↦ by
          rw [map_mul, map_mul, map_mul, map_mul, map_mul, mul_mul_mul_comm] }
    have hact_eq : ∀ a : ↥A, (act a).1 = x * a.1 * x⁻¹ := fun a ↦ by
      have ha_conj : h * a.1 * h⁻¹ = a.1 * (φ (θ a)).1 := hh a
      calc (act a).1 = g₀ * a.1 * g₀⁻¹ * (g₀ * (φ (θ a)).1 * g₀⁻¹) := rfl
        _ = g₀ * (a.1 * (φ (θ a)).1) * g₀⁻¹ := by group
        _ = g₀ * (h * a.1 * h⁻¹) * g₀⁻¹ := by rw [ha_conj]
        _ = x * a.1 * x⁻¹ := by dsimp only [x]; group
    have hact_θ : ∀ a : ↥A, θ (act a) = σ (θ a) := fun a ↦ by
      change θ (τ a * ι (σ (φ (θ a)))) = σ (θ a)
      rw [map_mul, hθι, mul_one, hθτ]
    have hact4_eq : act (act (act (act a₀))) = a₀ := Subtype.ext (by
      rw [hact_eq, hact_eq, hact_eq, hact_eq]
      have hx4' : x ^ 4 = x * x * x * x := by
        rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, sq]
        group
      calc x * (x * (x * (x * a₀.1 * x⁻¹) * x⁻¹) * x⁻¹) * x⁻¹
          = x ^ 4 * a₀.1 * (x ^ 4)⁻¹ := by rw [hx4']; group
        _ = a₀.1 := by rw [hx4, one_mul, inv_one, mul_one])
    let b₁ := act a₀
    let b₂ := act b₁
    let b₃ := act b₂
    let b₄ := act b₃
    have hb₁θ : θ b₁ = σ w := by rw [show b₁ = act a₀ from rfl, hact_θ, ha₀]
    have hb₂θ : θ b₂ = σ (σ w) := by rw [show b₂ = act b₁ from rfl, hact_θ, hb₁θ]
    have hb₃θ : θ b₃ = σ (σ (σ w)) := by rw [show b₃ = act b₂ from rfl, hact_θ, hb₂θ]
    have hb₄_expand : b₄ = a₀ * ι (φ w * σ (σ (σ (φ (σ w)))) *
        σ (σ (φ (σ (σ w)))) * σ (φ (σ (σ (σ w))))) := by
      have hb₁_eq : b₁ = τ a₀ * ι (σ (φ w)) := by
        change τ a₀ * ι (σ (φ (θ a₀))) = τ a₀ * ι (σ (φ w))
        rw [ha₀]
      have hb₂_eq : b₂ = τ (τ a₀) * ι (σ (σ (φ w)) * σ (φ (σ w))) := by
        change τ b₁ * ι (σ (φ (θ b₁))) = _
        rw [hb₁θ, hb₁_eq, map_mul, hτ_ι, map_mul, mul_assoc]
      have hb₃_eq : b₃ = τ (τ (τ a₀)) *
          ι (σ (σ (σ (φ w))) * σ (σ (φ (σ w))) * σ (φ (σ (σ w)))) := by
        change τ b₂ * ι (σ (φ (θ b₂))) = _
        rw [hb₂θ, hb₂_eq, map_mul, hτ_ι, map_mul, map_mul]
        simp only [← map_mul, mul_assoc]
      change τ b₃ * ι (σ (φ (θ b₃))) = _
      rw [hb₃θ, hb₃_eq, map_mul, hτ_ι, hτ_four, map_mul, map_mul, map_mul, map_mul, hσ_four]
      simp only [← map_mul, mul_assoc]
    have h4_eq : b₄ = a₀ := hact4_eq
    rw [hb₄_expand] at h4_eq
    have hι1 : ι (φ w * σ (σ (σ (φ (σ w)))) * σ (σ (φ (σ (σ w)))) *
        σ (φ (σ (σ (σ w))))) = 1 :=
      mul_left_cancel (a := a₀) (h4_eq.trans (mul_one a₀).symm)
    exact Subgroup.inclusion_injective hIA (hι1.trans (map_one ι).symm)
  have hv0 : (0 : ZMod 2).val = 0 := by decide
  have hv1 : (1 : ZMod 2).val = 1 := by decide
  have zmod2_cases : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
  have hindep : ∀ c₀ c₁ c₂ : ZMod 2,
      w ^ c₀.val * (σ w) ^ c₁.val * (σ (σ w)) ^ c₂.val = 1 →
      c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0 := by
    intro c₀ c₁ c₂ hrel
    rcases zmod2_cases c₀ with rfl | rfl <;>
      rcases zmod2_cases c₁ with rfl | rfl <;>
      rcases zmod2_cases c₂ with rfl | rfl
    · exact ⟨rfl, rfl, rfl⟩
    · exfalso
      have h1 : σ (σ w) = 1 := by simpa [hv0, hv1] using hrel
      have h2 := congrArg (fun z ↦ σ (σ z)) h1
      rw [hσ_four, map_one, map_one] at h2
      rw [h2, map_one, map_one] at hw_ne
      exact hw_ne rfl
    · exfalso
      have h1 : σ w = 1 := by simpa [hv0, hv1] using hrel
      have h2 := congrArg (fun z ↦ σ (σ (σ z))) h1
      rw [hσ_four, map_one, map_one, map_one] at h2
      rw [h2, map_one, map_one] at hw_ne
      exact hw_ne rfl
    · exfalso
      have h1 : σ w * σ (σ w) = 1 := by simpa [hv0, hv1] using hrel
      have hw_mul : σ w = σ (σ w) := hI_eq_of_mul _ _ h1
      have hw' : w = σ w := by
        have h2 := congrArg (fun z ↦ σ (σ (σ z))) hw_mul
        simpa [hσ_four] using h2
      exact hw_σ_ne hw'.symm
    · exfalso
      have h1 : w = 1 := by simpa [hv0, hv1] using hrel
      rw [h1, map_one, map_one] at hw_ne
      exact hw_ne rfl
    · exfalso
      have h1 : w * σ (σ w) = 1 := by simpa [hv0, hv1] using hrel
      exact hw_ne (hI_eq_of_mul _ _ h1).symm
    · exfalso
      have h1 : w * σ w = 1 := by simpa [hv0, hv1] using hrel
      exact hw_σ_ne (hI_eq_of_mul _ _ h1).symm
    · exfalso
      have h1 : w * σ w * σ (σ w) = 1 := by simpa [hv0, hv1] using hrel
      have h2 := congrArg σ h1
      rw [map_mul, map_mul, map_one] at h2
      have hprod := congrArg (· * (σ w * σ (σ w) * σ (σ (σ w)))) h1
      have hmul' : (w * σ w * σ (σ w)) * (σ w * σ (σ w) * σ (σ (σ w))) =
          w * σ (σ (σ w)) := by
        calc (w * σ w * σ (σ w)) * (σ w * σ (σ w) * σ (σ (σ w)))
            = w * ((σ w * σ (σ w)) * (σ w * σ (σ w))) * σ (σ (σ w)) := by group
          _ = w * (1 : ↥I) * σ (σ (σ w)) := by rw [hI_mul_self (σ w * σ (σ w))]
          _ = w * σ (σ (σ w)) := by simp
      rw [hmul'] at hprod
      rw [h2, mul_one] at hprod
      have hσ3 : σ (σ (σ w)) = w := (hI_eq_of_mul _ _ hprod).symm
      have hσ4 := congrArg σ hσ3
      rw [hσ_four] at hσ4
      exact hw_σ_ne hσ4.symm
  let toI : Multiplicative (Fin 3 → ZMod 2) →* ↥I :=
    { toFun := fun c ↦
        w ^ (Multiplicative.toAdd c 0).val *
        (σ w) ^ (Multiplicative.toAdd c 1).val *
        (σ (σ w)) ^ (Multiplicative.toAdd c 2).val
      map_one' := by simp
      map_mul' := fun c₁ c₂ ↦ by
        simp only [toAdd_mul, Pi.add_apply]
        rw [zmod2_pow_add (hI_sq w), zmod2_pow_add (hI_sq (σ w)),
          zmod2_pow_add (hI_sq (σ (σ w)))]
        ac_rfl }
  have htoI_inj : Function.Injective toI := by
    intro c₁ c₂ h
    have heq1 : toI (c₁ * c₂⁻¹) = 1 := by rw [map_mul, map_inv, h, mul_inv_cancel]
    obtain ⟨h0, h1, h2⟩ := hindep _ _ _ heq1
    have hdiff : c₁ * c₂⁻¹ = 1 := by
      apply Multiplicative.toAdd.injective
      ext i
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
    exact eq_of_mul_inv_eq_one hdiff
  have htoI_bij : Function.Bijective toI := by
    have _ : Fintype (Multiplicative (Fin 3 → ZMod 2)) := Fintype.ofFinite _
    have _ : Finite ↥I := Nat.finite_of_card_ne_zero (by rw [hIcard]; decide)
    have _ : Fintype ↥I := Fintype.ofFinite ↥I
    refine (Fintype.bijective_iff_injective_and_card toI).mpr ⟨htoI_inj, ?_⟩
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hIcard,
      Nat.card_congr Multiplicative.toAdd, Nat.card_eq_fintype_card]
    simp
  let eI : Multiplicative (Fin 3 → ZMod 2) ≃* ↥I := MulEquiv.ofBijective toI htoI_bij
  let c₃ := Multiplicative.toAdd (eI.symm (σ (σ (σ w))))
  have hc₃_eq : w ^ (c₃ 0).val * (σ w) ^ (c₃ 1).val * (σ (σ w)) ^ (c₃ 2).val =
      σ (σ (σ w)) := eI.apply_symm_apply (σ (σ (σ w)))
  have hc₃_0 : c₃ 0 = 1 := by
    rcases zmod2_cases (c₃ 0) with h0 | h1
    · exfalso
      rw [h0, hv0, pow_zero, one_mul] at hc₃_eq
      rcases zmod2_cases (c₃ 1) with h1 | h1 <;> rcases zmod2_cases (c₃ 2) with h2 | h2
      · rw [h1, h2, hv0] at hc₃_eq
        have hσ3 : σ (σ (σ w)) = 1 := by simpa using hc₃_eq.symm
        have hσ4 := congrArg σ hσ3
        rw [hσ_four, map_one] at hσ4
        rw [hσ4, map_one, map_one] at hw_ne
        exact hw_ne rfl
      · rw [h1, h2, hv0, hv1] at hc₃_eq
        have hσ3 : σ (σ (σ w)) = σ (σ w) := by simpa using hc₃_eq.symm
        have hσ4 := congrArg σ hσ3
        rw [hσ_four] at hσ4
        exact hw_ne (hσ4.trans hσ3).symm
      · rw [h1, h2, hv0, hv1] at hc₃_eq
        have hσ3 : σ (σ (σ w)) = σ w := by simpa using hc₃_eq.symm
        have hσ4 := congrArg σ hσ3
        rw [hσ_four] at hσ4
        exact hw_ne hσ4.symm
      · rw [h1, h2, hv1] at hc₃_eq
        have hσ3 : σ w * σ (σ w) = σ (σ (σ w)) := by simpa using hc₃_eq
        have hσ4 := congrArg σ hσ3
        rw [map_mul, hσ_four] at hσ4
        have hmul : σ (σ w) * (σ w * σ (σ w)) = w := by simpa [← hσ3] using hσ4
        have hw_eq : σ w = w := by
          calc σ w = (σ (σ w) * σ (σ w)) * σ w := by rw [hI_mul_self (σ (σ w)), one_mul]
            _ = σ (σ w) * (σ w * σ (σ w)) := by rw [mul_comm (σ w) (σ (σ w)), mul_assoc]
            _ = w := hmul
        exact hw_σ_ne hw_eq
    · exact h1
  let proj0 : Multiplicative (Fin 3 → ZMod 2) →* ↥I :=
    { toFun := fun c ↦ w ^ (Multiplicative.toAdd c 0).val
      map_one' := by simp
      map_mul' := fun c₁ c₂ ↦ by
        simp only [toAdd_mul, Pi.add_apply]
        exact zmod2_pow_add (hI_sq w) _ _ }
  let φ₀ : ↥I →* ↥I := proj0.comp eI.symm.toMonoidHom
  have hφ₀_w : φ₀ w = w := by
    have hew : eI (Multiplicative.ofAdd ![1, 0, 0]) = w := by
      apply Subtype.ext
      change (toI (Multiplicative.ofAdd ![1, 0, 0])).1 = w.1
      simp [toI, hv0, hv1]
    conv_lhs => rw [← hew]
    simp [φ₀, proj0, hv1]
  have hφ₀_σw : φ₀ (σ w) = 1 := by
    have hew : eI (Multiplicative.ofAdd ![0, 1, 0]) = σ w := by
      apply Subtype.ext
      change (toI (Multiplicative.ofAdd ![0, 1, 0])).1 = (σ w).1
      simp [toI, hv0, hv1]
    rw [← hew]
    simp [φ₀, proj0, hv0]
  have hφ₀_σ2w : φ₀ (σ (σ w)) = 1 := by
    have hew : eI (Multiplicative.ofAdd ![0, 0, 1]) = σ (σ w) := by
      apply Subtype.ext
      change (toI (Multiplicative.ofAdd ![0, 0, 1])).1 = (σ (σ w)).1
      simp [toI, hv0, hv1]
    rw [← hew]
    simp [φ₀, proj0, hv0]
  have hφ₀_σ3w : φ₀ (σ (σ (σ w))) = w := by
    change proj0 (eI.symm (σ (σ (σ w)))) = w
    dsimp only [proj0]
    change w ^ (c₃ 0).val = w
    rw [hc₃_0, hv1, pow_one]
  have hid := h_id_of_φ φ₀
  simp only [hφ₀_w, hφ₀_σw, hφ₀_σ2w, hφ₀_σ3w, map_one, mul_one] at hid
  exact hw_σ_ne (hI_eq_of_mul w (σ w) hid).symm

/-! ### Centralizer Commutator Helper -/

private lemma comm_centralizer_le_inf_centralizer {G : Type u} [Group G]
    {A B K : Subgroup G} [A.Normal] [B.Normal] [K.Normal]
    (hAB : A ≤ B) (_hAea : A.IsElemAbelian 2) (hKea : K.IsElemAbelian 2)
    (hBcomm : IsMulCommutative ↥B) (hBohm1 : B.ohm 2 1 = A)
    (hsq_mem_A : ∀ {x : G}, x ∈ B → x ^ 2 ∈ A)
    (hKC_le_A : K ⊓ Subgroup.centralizer (A : Set G) ≤ A) :
    ∀ {g b : G}, g ∈ Subgroup.centralizer (A : Set G) → b ∈ B →
      g * b * g⁻¹ * b⁻¹ ∈ A ⊓ Subgroup.centralizer (K : Set G) := by
  set C : Subgroup G := Subgroup.centralizer (A : Set G)
  have hCnorm : C.Normal := normal_centralizer_of_normal A
  have hBcomm_val : ∀ {x y : G}, x ∈ B → y ∈ B → x * y = y * x := fun {x y} hx hy ↦
    congrArg Subtype.val (hBcomm.is_comm.comm ⟨x, hx⟩ ⟨y, hy⟩)
  intro g b hg hb
  have hmemA : g * b * g⁻¹ * b⁻¹ ∈ A := by
    have hconjB : g * b * g⁻¹ ∈ B := ‹B.Normal›.conj_mem b hb g
    have hmemB : g * b * g⁻¹ * b⁻¹ ∈ B := B.mul_mem hconjB (B.inv_mem hb)
    rw [← hBohm1]
    refine Subgroup.mem_ohm_of_pow_eq_one hmemB ?_
    rw [pow_one]
    have hc : Commute (g * b * g⁻¹) b⁻¹ := hBcomm_val hconjB (B.inv_mem hb)
    rw [hc.mul_pow, conj_pow, inv_pow]
    have hg_b2 : g * b ^ 2 * g⁻¹ = b ^ 2 := by
      calc g * b ^ 2 * g⁻¹ = b ^ 2 * g * g⁻¹ := by rw [hg (b ^ 2) (hsq_mem_A hb)]
        _ = b ^ 2 := by group
    rw [hg_b2, mul_inv_cancel]
  refine ⟨hmemA, fun k hkK ↦ ?_⟩
  set u : G := k * g * k⁻¹ * g⁻¹
  set v : G := k * b * k⁻¹ * b⁻¹
  have huKC : u ∈ K ⊓ C :=
    ⟨by simpa [u, mul_assoc] using K.mul_mem hkK (‹K.Normal›.conj_mem k⁻¹ (K.inv_mem hkK) g),
      C.mul_mem (hCnorm.conj_mem g hg k) (C.inv_mem hg)⟩
  have huA : u ∈ A := hKC_le_A huKC
  have hvB : v ∈ B := B.mul_mem (‹B.Normal›.conj_mem b hb k) (B.inv_mem hb)
  have hv2 : v ^ 2 = 1 := by
    refine hKea.2 v ?_
    have hbk : b * k⁻¹ * b⁻¹ ∈ K := ‹K.Normal›.conj_mem k⁻¹ (K.inv_mem hkK) b
    simpa [v, mul_assoc] using K.mul_mem hkK hbk
  have hvA : v ∈ A := hBohm1 ▸ Subgroup.mem_ohm_of_pow_eq_one hvB (by simpa using hv2)
  have hgu : g * u = u * g := (hg u huA).symm
  have hgv : g * v = v * g := (hg v hvA).symm
  have hbu : b * u = u * b := hBcomm_val hb (hAB huA)
  have hbv : b * v = v * b := hBcomm_val hb (hAB hvA)
  have hkg : k * g * k⁻¹ = u * g := by simp [u]
  have hkb : k * b * k⁻¹ = v * b := by simp [v]
  have hkg_inv : k * g⁻¹ * k⁻¹ = g⁻¹ * u⁻¹ := by
    have := congrArg (·⁻¹) hkg
    simpa [mul_inv_rev, mul_assoc] using this
  have hkb_inv : k * b⁻¹ * k⁻¹ = b⁻¹ * v⁻¹ := by
    have := congrArg (·⁻¹) hkb
    simpa [mul_inv_rev, mul_assoc] using this
  have hgu_inv : g⁻¹ * u⁻¹ = u⁻¹ * g⁻¹ := by
    calc g⁻¹ * u⁻¹ = (u * g)⁻¹ := (mul_inv_rev u g).symm
      _ = (g * u)⁻¹ := by rw [← hgu]
      _ = u⁻¹ * g⁻¹ := mul_inv_rev g u
  have hbu' : b * u⁻¹ = u⁻¹ * b := by
    calc b * u⁻¹ = u⁻¹ * (u * b) * u⁻¹ := by group
      _ = u⁻¹ * (b * u) * u⁻¹ := by rw [← hbu]
      _ = u⁻¹ * b := by group
  have hbv_inv : b⁻¹ * v⁻¹ = v⁻¹ * b⁻¹ := by
    calc b⁻¹ * v⁻¹ = (v * b)⁻¹ := (mul_inv_rev v b).symm
      _ = (b * v)⁻¹ := by rw [← hbv]
      _ = v⁻¹ * b⁻¹ := mul_inv_rev b v
  have hconj_eq : k * (g * b * g⁻¹ * b⁻¹) * k⁻¹ = g * b * g⁻¹ * b⁻¹ := by
    calc k * (g * b * g⁻¹ * b⁻¹) * k⁻¹
        = (k * g * k⁻¹) * (k * b * k⁻¹) * (k * g⁻¹ * k⁻¹) * (k * b⁻¹ * k⁻¹) := by group
      _ = (u * g) * (v * b) * (g⁻¹ * u⁻¹) * (b⁻¹ * v⁻¹) := by
            rw [hkg, hkb, hkg_inv, hkb_inv]
      _ = u * (g * v) * b * (u⁻¹ * g⁻¹) * (v⁻¹ * b⁻¹) := by
            rw [hgu_inv, hbv_inv]; group
      _ = u * (v * g) * b * (u⁻¹ * g⁻¹) * (v⁻¹ * b⁻¹) := by rw [hgv]
      _ = u * v * g * (b * u⁻¹) * g⁻¹ * (v⁻¹ * b⁻¹) := by group
      _ = u * v * g * (u⁻¹ * b) * g⁻¹ * (v⁻¹ * b⁻¹) := by rw [hbu']
      _ = u * v * (g * u⁻¹) * b * g⁻¹ * (v⁻¹ * b⁻¹) := by group
      _ = u * v * (u⁻¹ * g) * b * g⁻¹ * (v⁻¹ * b⁻¹) := by
            have hgu' : g * u⁻¹ = u⁻¹ * g := by
              calc g * u⁻¹ = u⁻¹ * (u * g) * u⁻¹ := by group
                _ = u⁻¹ * (g * u) * u⁻¹ := by rw [← hgu]
                _ = u⁻¹ * g := by group
            rw [hgu']
      _ = (u * u⁻¹) * v * (g * b * g⁻¹ * v⁻¹) * b⁻¹ := by
            have huv : v * u⁻¹ = u⁻¹ * v := hBcomm_val (hAB hvA) (B.inv_mem (hAB huA))
            calc u * v * (u⁻¹ * g) * b * g⁻¹ * (v⁻¹ * b⁻¹)
                = u * (v * u⁻¹) * (g * b * g⁻¹ * v⁻¹) * b⁻¹ := by group
              _ = u * (u⁻¹ * v) * (g * b * g⁻¹ * v⁻¹) * b⁻¹ := by rw [huv]
              _ = (u * u⁻¹) * v * (g * b * g⁻¹ * v⁻¹) * b⁻¹ := by group
      _ = v * (g * b * g⁻¹ * v⁻¹) * b⁻¹ := by simp
      _ = v * (g * b * (v⁻¹ * g⁻¹)) * b⁻¹ := by
            have hgv' : g⁻¹ * v⁻¹ = v⁻¹ * g⁻¹ := by
              calc g⁻¹ * v⁻¹ = (v * g)⁻¹ := (mul_inv_rev v g).symm
                _ = (g * v)⁻¹ := by rw [← hgv]
                _ = v⁻¹ * g⁻¹ := mul_inv_rev g v
            rw [mul_assoc (g * b) g⁻¹ v⁻¹, hgv']
      _ = v * (g * (v⁻¹ * b) * g⁻¹) * b⁻¹ := by
            have hbv' : b * v⁻¹ = v⁻¹ * b := by
              calc b * v⁻¹ = v⁻¹ * (v * b) * v⁻¹ := by group
                _ = v⁻¹ * (b * v) * v⁻¹ := by rw [← hbv]
                _ = v⁻¹ * b := by group
            calc v * (g * b * (v⁻¹ * g⁻¹)) * b⁻¹
                = v * (g * (b * v⁻¹) * g⁻¹) * b⁻¹ := by group
              _ = v * (g * (v⁻¹ * b) * g⁻¹) * b⁻¹ := by rw [hbv']
      _ = (v * v⁻¹) * (g * b * g⁻¹ * b⁻¹) := by
            have hgv'' : g * v⁻¹ = v⁻¹ * g := by
              calc g * v⁻¹ = v⁻¹ * (v * g) * v⁻¹ := by group
                _ = v⁻¹ * (g * v) * v⁻¹ := by rw [← hgv]
                _ = v⁻¹ * g := by group
            calc v * (g * (v⁻¹ * b) * g⁻¹) * b⁻¹
                = v * ((g * v⁻¹) * b * g⁻¹) * b⁻¹ := by group
              _ = v * ((v⁻¹ * g) * b * g⁻¹) * b⁻¹ := by rw [hgv'']
              _ = (v * v⁻¹) * (g * b * g⁻¹ * b⁻¹) := by group
      _ = g * b * g⁻¹ * b⁻¹ := by simp
  calc k * (g * b * g⁻¹ * b⁻¹) = (k * (g * b * g⁻¹ * b⁻¹) * k⁻¹) * k := by group
    _ = g * b * g⁻¹ * b⁻¹ * k := by rw [hconj_eq]

private lemma comm_H_A_le_I {G : Type u} [Group G] {A K I : Subgroup G}
    (hAnorm : A.Normal) (hKnorm : K.Normal) (hInorm : I.Normal)
    (hKA_eq : K ⊓ A = I) (hIK : I ≤ K) (hIA : I ≤ A)
    (hAea : A.IsElemAbelian 2) (hKea : K.IsElemAbelian 2) (hIea : I.IsElemAbelian 2)
    (hAC_eq : A ⊓ Subgroup.centralizer (K : Set G) = I)
    {h a : G} (hhI : h ∈ Subgroup.centralizer (I : Set G))
    (hhKI : QuotientGroup.mk' I h ∈
      Subgroup.centralizer ((K.map (QuotientGroup.mk' I) : Subgroup (G ⧸ I)) : Set (G ⧸ I)))
    (ha : a ∈ A) :
    h * a * h⁻¹ * a⁻¹ ∈ I := by
  have hIcomm : IsMulCommutative ↥I := hIea.1
  have hAcomm : ∀ {a₁ a₂ : G}, a₁ ∈ A → a₂ ∈ A → a₁ * a₂ = a₂ * a₁ := fun {a₁ a₂} ha₁ ha₂ ↦
    congrArg Subtype.val (hAea.1.is_comm.comm ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩)
  have hKcomm : ∀ {k₁ k₂ : G}, k₁ ∈ K → k₂ ∈ K → k₁ * k₂ = k₂ * k₁ := fun {k₁ k₂} hk₁ hk₂ ↦
    congrArg Subtype.val (hKea.1.is_comm.comm ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩)
  let πI := QuotientGroup.mk' I
  let KI : Subgroup (G ⧸ I) := K.map πI
  let C_I : Subgroup G := Subgroup.centralizer (I : Set G)
  let C_KI : Subgroup (G ⧸ I) := Subgroup.centralizer (KI : Set (G ⧸ I))
  have hcomm_K : ∀ k ∈ K, (h * a * h⁻¹ * a⁻¹) * k * (h * a * h⁻¹ * a⁻¹)⁻¹ = k := by
    intro k hk
    set w : G := h⁻¹ * k * h * k⁻¹
    have hwI : w ∈ I := by
      rw [← QuotientGroup.eq_one_iff]
      change πI (h⁻¹ * k * h * k⁻¹) = 1
      rw [map_mul, map_mul, map_mul, map_inv]
      have hkKI : πI k ∈ KI := ⟨k, hk, rfl⟩
      have hinv_comm := (C_KI.inv_mem hhKI) (πI k) hkKI
      calc (πI h)⁻¹ * πI k * πI h * (πI k)⁻¹
          = πI k * (πI h)⁻¹ * πI h * (πI k)⁻¹ := by rw [hinv_comm]
        _ = 1 := by group
    have hwk : h⁻¹ * k * h = w * k := by simp [w]
    have hhk : h * (w * k) * h⁻¹ = k := by
      calc h * (w * k) * h⁻¹ = h * (h⁻¹ * k * h) * h⁻¹ := by rw [hwk]
        _ = k := by group
    have hw_fix : h * w * h⁻¹ = w := by
      calc h * w * h⁻¹ = w * h * h⁻¹ := by rw [hhI w hwI]
        _ = w := by group
    set c : G := k⁻¹ * a⁻¹ * k * a
    have hcI : c ∈ I := by
      have hk_inv : k⁻¹ * a⁻¹ * k ∈ A := by
        simpa using hAnorm.conj_mem a⁻¹ (A.inv_mem ha) k⁻¹
      have hcA : c ∈ A := by simpa [c, mul_assoc] using A.mul_mem hk_inv ha
      have hk_conj : a⁻¹ * k * a ∈ K := by simpa using hKnorm.conj_mem k hk a⁻¹
      have hcK : c ∈ K := by simpa [c, mul_assoc] using K.mul_mem (K.inv_mem hk) hk_conj
      exact hKA_eq ▸ ⟨hcK, hcA⟩
    have hc_fix : h⁻¹ * c * h = c := by
      have hcC : h⁻¹ ∈ C_I := C_I.inv_mem hhI
      calc h⁻¹ * c * h = h⁻¹ * c * (h⁻¹)⁻¹ := by simp
        _ = c * h⁻¹ * (h⁻¹)⁻¹ := by rw [hcC c hcI]
        _ = c := by group
    have h_ak : a⁻¹ * k * a = c * k := by
      have hc_mul : k * c = a⁻¹ * k * a := by
        calc k * c = k * (k⁻¹ * a⁻¹ * k * a) := rfl
          _ = a⁻¹ * k * a := by group
      exact hc_mul.symm.trans (hKcomm hk (hIK hcI))
    have h_ac : a * c * a⁻¹ = c := by
      calc a * c * a⁻¹ = c * a * a⁻¹ := by rw [hAcomm ha (hIA hcI)]
        _ = c := by group
    have ha_k : a * (c * w * k) * a⁻¹ = w * k := by
      have haw : a * w * a⁻¹ = w := by
        calc a * w * a⁻¹ = w * a * a⁻¹ := by rw [hAcomm ha (hIA hwI)]
          _ = w := by group
      have hak_eq : a * k * a⁻¹ = (a * c * a⁻¹)⁻¹ * k := by
        have hcm1 : (a * k * a⁻¹) * (a * c * a⁻¹) = (a * c * a⁻¹) * (a * k * a⁻¹) := by
          rw [h_ac]
          exact hKcomm (hKnorm.conj_mem k hk a) (hIK hcI)
        calc a * k * a⁻¹ = (a * c * a⁻¹)⁻¹ * ((a * c * a⁻¹) * (a * k * a⁻¹)) := by group
          _ = (a * c * a⁻¹)⁻¹ * ((a * k * a⁻¹) * (a * c * a⁻¹)) := by rw [hcm1]
          _ = (a * c * a⁻¹)⁻¹ * (a * (k * c) * a⁻¹) := by group
          _ = (a * c * a⁻¹)⁻¹ * (a * (a⁻¹ * k * a) * a⁻¹) := by
                have : k * c = a⁻¹ * k * a := by dsimp only [c]; group
                rw [this]
          _ = (a * c * a⁻¹)⁻¹ * k := by group
      calc a * (c * w * k) * a⁻¹
          = (a * c * a⁻¹) * (a * w * a⁻¹) * (a * k * a⁻¹) := by group
        _ = (a * c * a⁻¹) * w * ((a * c * a⁻¹)⁻¹ * k) := by rw [haw, hak_eq]
        _ = (a * c * a⁻¹) * (a * c * a⁻¹)⁻¹ * (w * k) := by
              have hwc : w * (a * c * a⁻¹)⁻¹ = (a * c * a⁻¹)⁻¹ * w := by
                rw [h_ac]
                exact congrArg Subtype.val
                  (hIcomm.is_comm.comm ⟨w, hwI⟩ ⟨c⁻¹, I.inv_mem hcI⟩)
              calc (a * c * a⁻¹) * w * ((a * c * a⁻¹)⁻¹ * k)
                  = (a * c * a⁻¹) * (w * (a * c * a⁻¹)⁻¹) * k := by group
                _ = (a * c * a⁻¹) * ((a * c * a⁻¹)⁻¹ * w) * k := by rw [hwc]
                _ = (a * c * a⁻¹) * (a * c * a⁻¹)⁻¹ * (w * k) := by group
        _ = w * k := by group
    calc (h * a * h⁻¹ * a⁻¹) * k * (h * a * h⁻¹ * a⁻¹)⁻¹
        = h * a * h⁻¹ * (a⁻¹ * k * a) * h * a⁻¹ * h⁻¹ := by group
      _ = h * a * (h⁻¹ * (c * k) * h) * a⁻¹ * h⁻¹ := by rw [h_ak]; group
      _ = h * a * ((h⁻¹ * c * h) * (h⁻¹ * k * h)) * a⁻¹ * h⁻¹ := by group
      _ = h * a * (c * (w * k)) * a⁻¹ * h⁻¹ := by rw [hc_fix, hwk]
      _ = h * (a * (c * w * k) * a⁻¹) * h⁻¹ := by group
      _ = h * (w * k) * h⁻¹ := by rw [ha_k]
      _ = k := hhk
  have huA : h * a * h⁻¹ * a⁻¹ ∈ A := by
    have ha1 := hAnorm.conj_mem a ha h
    simpa [mul_assoc] using A.mul_mem ha1 (A.inv_mem ha)
  have huJ : h * a * h⁻¹ * a⁻¹ ∈ A ⊓ Subgroup.centralizer (K : Set G) := by
    refine ⟨huA, fun k hk ↦ ?_⟩
    calc k * (h * a * h⁻¹ * a⁻¹)
        = ((h * a * h⁻¹ * a⁻¹) * k * (h * a * h⁻¹ * a⁻¹)⁻¹) * (h * a * h⁻¹ * a⁻¹) := by
            rw [hcomm_K k hk]
      _ = (h * a * h⁻¹ * a⁻¹) * k := by group
  exact (SetLike.ext_iff.mp hAC_eq _).mp huJ

private lemma corner_r6_e2_contradiction {G : Type u} [Group G] [Finite G]
    (hG : IsPGroup 2 G) {A K I : Subgroup G}
    (hAnorm : A.Normal) (hKnorm : K.Normal) (hInorm : I.Normal)
    (hKA_eq : K ⊓ A = I) (hIK : I ≤ K) (hIA : I ≤ A)
    (hAea : A.IsElemAbelian 2) (hKea : K.IsElemAbelian 2) (hIea : I.IsElemAbelian 2)
    (hKcard : Nat.card ↥K = 2 ^ 4) (hIcard : Nat.card ↥I = 2 ^ 3)
    (hQK_card : Nat.card (↥K ⧸ (I.subgroupOf K)) = 2 ^ 1)
    (hQA_card : Nat.card (↥A ⧸ (I.subgroupOf A)) = 2 ^ (6 - 3))
    (hAC_eq : A ⊓ Subgroup.centralizer (K : Set G) = I)
    (hCI_card : Nat.card (G ⧸ Subgroup.centralizer (I : Set G)) = 8)
    (hexp4 : ∀ x : G, x ^ 4 = 1)
    (hconj_surj : ∀ f : (↥A ⧸ (I.subgroupOf A)) →* ↥I, ∃ h : G,
      ∀ a : ↥A, h * a.1 * h⁻¹ * a.1⁻¹ = (f (QuotientGroup.mk a)).1) :
    False := by
  classical
  let QK := ↥K ⧸ (I.subgroupOf K)
  let QA := ↥A ⧸ (I.subgroupOf A)
  have hIcomm : IsMulCommutative ↥I := hIea.1
  have hAcomm : ∀ {a₁ a₂ : G}, a₁ ∈ A → a₂ ∈ A → a₁ * a₂ = a₂ * a₁ := fun {a₁ a₂} ha₁ ha₂ ↦
    congrArg Subtype.val (hAea.1.is_comm.comm ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩)
  have hKcomm : ∀ {k₁ k₂ : G}, k₁ ∈ K → k₂ ∈ K → k₁ * k₂ = k₂ * k₁ := fun {k₁ k₂} hk₁ hk₂ ↦
    congrArg Subtype.val (hKea.1.is_comm.comm ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩)
  have hcomm_AK_I : ∀ a ∈ A, ∀ k ∈ K, a * k * a⁻¹ * k⁻¹ ∈ I := fun a ha k hk ↦ by
    have hkA : k * a⁻¹ * k⁻¹ ∈ A := hAnorm.conj_mem a⁻¹ (A.inv_mem ha) k
    exact hKA_eq ▸ ⟨K.mul_mem (hKnorm.conj_mem k hk a) (K.inv_mem hk),
      by simpa [mul_assoc] using A.mul_mem ha hkA⟩
  have hI8 : Nat.card ↥I = 8 := by rw [hIcard]; norm_num
  obtain ⟨g₀, hg₀⟩ := exists_sq_notMem_centralizer_of_card_eight hG hIea hI8 hCI_card
  have hIK_lt : I < K := lt_of_le_of_ne hIK fun heq ↦ by
    rw [heq, hKcard] at hIcard
    omega
  obtain ⟨k₀, hk₀K, hk₀nI⟩ := Set.exists_of_ssubset hIK_lt
  have hQK2 : Nat.card QK = 2 := by
    change Nat.card (↥K ⧸ (I.subgroupOf K)) = 2
    rw [hQK_card]
    norm_num
  have hqk_uniq : ∀ q₁ q₂ : QK, q₁ ≠ 1 → q₂ ≠ 1 → q₁ = q₂ := fun q₁ q₂ h1 h2 ↦ by
    by_contra h12
    have _ : Fintype QK := Fintype.ofFinite QK
    have hcard3 : 3 ≤ Fintype.card QK := by
      have hs : ({1, q₁, q₂} : Finset QK).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair h12]
        simp [h1.symm, h2.symm]
      exact hs ▸ Finset.card_le_univ _
    rw [← Nat.card_eq_fintype_card, hQK2] at hcard3
    omega
  have hk₀_bar_ne : (QuotientGroup.mk ⟨k₀, hk₀K⟩ : QK) ≠ 1 := by
    rw [ne_eq, QuotientGroup.eq_one_iff]
    exact hk₀nI
  have hk₀_mem_or : ∀ k ∈ K, k ∈ I ∨ ∃ z ∈ I, k = z * k₀ := fun k hk ↦ by
    by_cases hkI : k ∈ I
    · exact Or.inl hkI
    · right
      have hq_ne : (QuotientGroup.mk ⟨k, hk⟩ : QK) ≠ 1 := by
        rw [ne_eq, QuotientGroup.eq_one_iff]
        exact hkI
      have hq_eq : (QuotientGroup.mk ⟨k, hk⟩ : QK) = QuotientGroup.mk ⟨k₀, hk₀K⟩ :=
        hqk_uniq _ _ hq_ne hk₀_bar_ne
      have hdiv : k₀⁻¹ * k ∈ I := (QuotientGroup.eq (s := I.subgroupOf K)).mp hq_eq.symm
      refine ⟨k₀⁻¹ * k, hdiv, ?_⟩
      have hcm : (k₀⁻¹ * k) * k₀ = k₀ * (k₀⁻¹ * k) := hKcomm (hIK hdiv) hk₀K
      rw [hcm]
      group
  have hk₀_conj : ∀ g : G, ∃ z ∈ I, g * k₀ * g⁻¹ = z * k₀ := fun g ↦ by
    have hgK : g * k₀ * g⁻¹ ∈ K := hKnorm.conj_mem k₀ hk₀K g
    rcases hk₀_mem_or (g * k₀ * g⁻¹) hgK with hI | ⟨z, hzI, hz_eq⟩
    · exfalso
      apply hk₀nI
      have heq : k₀ = g⁻¹ * (g * k₀ * g⁻¹) * (g⁻¹)⁻¹ := by group
      rw [heq]
      exact hInorm.conj_mem _ hI g⁻¹
    · exact ⟨z, hzI, hz_eq⟩
  let θ : ↥A →* ↥I :=
    { toFun := fun a ↦ ⟨a.1 * k₀ * a.1⁻¹ * k₀⁻¹, hcomm_AK_I a.1 a.2 k₀ hk₀K⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun a₁ a₂ ↦ by
        apply Subtype.ext
        have hc₂ : a₂.1 * k₀ * a₂.1⁻¹ * k₀⁻¹ ∈ I := hcomm_AK_I a₂.1 a₂.2 k₀ hk₀K
        have ha₁c : a₁.1 * (a₂.1 * k₀ * a₂.1⁻¹ * k₀⁻¹) * a₁.1⁻¹ =
            a₂.1 * k₀ * a₂.1⁻¹ * k₀⁻¹ := by
          calc a₁.1 * (a₂.1 * k₀ * a₂.1⁻¹ * k₀⁻¹) * a₁.1⁻¹
              = (a₂.1 * k₀ * a₂.1⁻¹ * k₀⁻¹) * a₁.1 * a₁.1⁻¹ := by
                  rw [hAcomm a₁.2 (hIA hc₂)]
            _ = a₂.1 * k₀ * a₂.1⁻¹ * k₀⁻¹ := by group
        have hcm12 : (a₂.1 * k₀ * a₂.1⁻¹ * k₀⁻¹) * (a₁.1 * k₀ * a₁.1⁻¹ * k₀⁻¹) =
            (a₁.1 * k₀ * a₁.1⁻¹ * k₀⁻¹) * (a₂.1 * k₀ * a₂.1⁻¹ * k₀⁻¹) := by
          have := hIcomm.is_comm.comm ⟨_, hc₂⟩ ⟨_, hcomm_AK_I a₁.1 a₁.2 k₀ hk₀K⟩
          exact congrArg Subtype.val this
        change (a₁.1 * a₂.1) * k₀ * (a₁.1 * a₂.1)⁻¹ * k₀⁻¹ =
          (a₁.1 * k₀ * a₁.1⁻¹ * k₀⁻¹) * (a₂.1 * k₀ * a₂.1⁻¹ * k₀⁻¹)
        calc (a₁.1 * a₂.1) * k₀ * (a₁.1 * a₂.1)⁻¹ * k₀⁻¹
            = (a₁.1 * (a₂.1 * k₀ * a₂.1⁻¹ * k₀⁻¹) * a₁.1⁻¹) *
                (a₁.1 * k₀ * a₁.1⁻¹ * k₀⁻¹) := by group
          _ = (a₂.1 * k₀ * a₂.1⁻¹ * k₀⁻¹) * (a₁.1 * k₀ * a₁.1⁻¹ * k₀⁻¹) := by rw [ha₁c]
          _ = (a₁.1 * k₀ * a₁.1⁻¹ * k₀⁻¹) * (a₂.1 * k₀ * a₂.1⁻¹ * k₀⁻¹) := hcm12 }
  have hθ_ker : ∀ a : ↥A, θ a = 1 ↔ a.1 ∈ I := fun a ↦ by
    constructor
    · intro h1
      have h1' : a.1 * k₀ * a.1⁻¹ * k₀⁻¹ = 1 := congrArg Subtype.val h1
      have hak₀ : a.1 * k₀ = k₀ * a.1 := by
        calc a.1 * k₀ = (a.1 * k₀ * a.1⁻¹ * k₀⁻¹) * k₀ * a.1 := by group
          _ = k₀ * a.1 := by rw [h1', one_mul]
      have haC : a.1 ∈ A ⊓ Subgroup.centralizer (K : Set G) := by
        refine ⟨a.2, fun k hk ↦ ?_⟩
        rcases hk₀_mem_or k hk with hkI | ⟨z, hzI, rfl⟩
        · exact hAcomm (hIA hkI) a.2
        · have haz : z * a.1 = a.1 * z := hAcomm (hIA hzI) a.2
          calc (z * k₀) * a.1 = z * (k₀ * a.1) := by group
            _ = z * (a.1 * k₀) := by rw [hak₀]
            _ = (z * a.1) * k₀ := by group
            _ = (a.1 * z) * k₀ := by rw [haz]
            _ = a.1 * (z * k₀) := by group
      exact (SetLike.ext_iff.mp hAC_eq a.1).mp haC
    · intro haI
      apply Subtype.ext
      change a.1 * k₀ * a.1⁻¹ * k₀⁻¹ = 1
      rw [hKcomm (hIK haI) hk₀K]
      group
  have hθ_surj : Function.Surjective θ := by
    have hker_eq : θ.ker = I.subgroupOf A := by
      ext a
      exact hθ_ker a
    have _ : Finite ↥θ.range := Subtype.finite
    have hcard_eq : Nat.card ↥θ.range = Nat.card ↥I := by
      have heq := Nat.card_congr (QuotientGroup.quotientKerEquivRange θ).toEquiv
      rw [hker_eq] at heq
      have hQA8 : Nat.card (↥A ⧸ (I.subgroupOf A)) = 8 := by rw [hQA_card]; norm_num
      rw [hQA8] at heq
      rw [hI8, ← heq]
    have htop : θ.range = ⊤ := Subgroup.eq_top_of_card_eq θ.range hcard_eq
    intro z
    have hz : z ∈ θ.range := htop ▸ Subgroup.mem_top z
    exact hz
  have hθ_equiv : ∀ (g : G) (a : ↥A),
      g * (θ a).1 * g⁻¹ = (θ ⟨g * a.1 * g⁻¹, hAnorm.conj_mem a.1 a.2 g⟩).1 := by
    intro g a
    obtain ⟨z, hzI, hgk₀⟩ := hk₀_conj g
    have hgz : g * k₀⁻¹ * g⁻¹ = k₀⁻¹ * z⁻¹ := by
      have := congrArg (·⁻¹) hgk₀
      simpa [mul_inv_rev, mul_assoc] using this
    change g * (a.1 * k₀ * a.1⁻¹ * k₀⁻¹) * g⁻¹ =
      (g * a.1 * g⁻¹) * k₀ * (g * a.1 * g⁻¹)⁻¹ * k₀⁻¹
    have hgak : g * a.1 * g⁻¹ ∈ A := hAnorm.conj_mem a.1 a.2 g
    have hga_inv : g * a.1⁻¹ * g⁻¹ ∈ A := by
      simpa [mul_assoc] using A.inv_mem hgak
    have hzk₀ : z * k₀ = k₀ * z := hKcomm (hIK hzI) hk₀K
    have hzv : z * (g * a.1⁻¹ * g⁻¹) = (g * a.1⁻¹ * g⁻¹) * z :=
      hAcomm (hIA hzI) hga_inv
    have hzk₀i : z * k₀⁻¹ = k₀⁻¹ * z := hKcomm (hIK hzI) (K.inv_mem hk₀K)
    calc g * (a.1 * k₀ * a.1⁻¹ * k₀⁻¹) * g⁻¹
        = (g * a.1 * g⁻¹) * (g * k₀ * g⁻¹) * (g * a.1⁻¹ * g⁻¹) * (g * k₀⁻¹ * g⁻¹) := by
            group
      _ = (g * a.1 * g⁻¹) * ((z * k₀) * (g * a.1⁻¹ * g⁻¹)) * (k₀⁻¹ * z⁻¹) := by
            rw [hgk₀, hgz]; group
      _ = (g * a.1 * g⁻¹) * (k₀ * (z * (g * a.1⁻¹ * g⁻¹))) * (k₀⁻¹ * z⁻¹) := by
            rw [hzk₀]; group
      _ = (g * a.1 * g⁻¹) * k₀ * (g * a.1⁻¹ * g⁻¹) * ((z * k₀⁻¹) * z⁻¹) := by
            rw [hzv]; group
      _ = (g * a.1 * g⁻¹) * k₀ * (g * a.1⁻¹ * g⁻¹) * (k₀⁻¹ * (z * z⁻¹)) := by
            rw [hzk₀i]; group
      _ = (g * a.1 * g⁻¹) * k₀ * (g * a.1 * g⁻¹)⁻¹ * k₀⁻¹ := by
            rw [mul_inv_cancel, mul_one]; group
  have hH_surj : ∀ φ : ↥I →* ↥I, ∃ h : G,
      ∀ a : ↥A, h * a.1 * h⁻¹ = a.1 * (φ (θ a)).1 := by
    intro φ
    let f : QA →* ↥I := QuotientGroup.lift (I.subgroupOf A) (φ.comp θ) fun a ha ↦ by
      change φ (θ a) = 1
      rw [(hθ_ker a).mpr ha, map_one]
    obtain ⟨h, hf⟩ := hconj_surj f
    refine ⟨h, fun a ↦ ?_⟩
    have h1 := hf a
    calc h * a.1 * h⁻¹ = (h * a.1 * h⁻¹ * a.1⁻¹) * a.1 := by group
      _ = (φ (θ a)).1 * a.1 := by rw [h1]; rfl
      _ = a.1 * (φ (θ a)).1 := hAcomm (hIA (φ (θ a)).2) a.2
  exact exponent_four_action_contradiction hIA hAea hI8 hexp4 θ hθ_surj hθ_ker
    hθ_equiv hg₀ hH_surj

/-! ### Main Order-16 Theorem -/

/-- For every finite `2`-group `G` of order `2 ^ n` and exponent `2 ^ e` satisfying Laffey's
rank-`4` inequality `22 + 4 * e ≤ n`, the number of elementary abelian subgroups of order `16`
(`2 ^ 4`) in `G` is odd (`≡ 1 [MOD 2]`). -/
theorem elemAbelian_two_card_sixteen_modEq_one_of_bound {G : Type u} [Group G] [Finite G]
    (hG : IsPGroup 2 G) {n e : ℕ} (hcard : Nat.card G = 2 ^ n)
    (hexp : Monoid.exponent G = 2 ^ e) (hle : 22 + 4 * e ≤ n) :
    Nat.card {K : Subgroup G | K.IsElemAbelian 2 ∧ Nat.card ↥K = 2 ^ 4} ≡ 1 [MOD 2] := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  by_cases he : e ≤ 1
  · have hexp_dvd : Monoid.exponent G ∣ 2 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp he with rfl | rfl <;> simp [hexp]
    have hsq : ∀ x : G, x ^ 2 = 1 :=
      Monoid.exponent_dvd_iff_forall_pow_eq_one.mp hexp_dvd
    have hinv : ∀ x : G, x⁻¹ = x := fun x ↦ inv_eq_of_mul_eq_one_left (by simpa [sq] using hsq x)
    have hcomm : ∀ x y : G, x * y = y * x := fun x y ↦ by
      calc x * y = (x * y)⁻¹ := (hinv (x * y)).symm
        _ = y⁻¹ * x⁻¹ := mul_inv_rev x y
        _ = y * x := by rw [hinv y, hinv x]
    have htopEA : (⊤ : Subgroup G).IsElemAbelian 2 :=
      ⟨{ is_comm := ⟨fun a b ↦ Subtype.ext (hcomm a.1 b.1)⟩ }, fun x _ ↦ hsq x⟩
    have hset :
        {K : Subgroup G | K.IsElemAbelian 2 ∧ Nat.card ↥K = 2 ^ 4} =
        {K : Subgroup G | Nat.card ↥K = 2 ^ 4} := by
      ext K
      simp only [Set.mem_ofPred_eq, and_iff_right_iff_imp]
      intro _
      exact htopEA.mono le_top
    have hle16 : 2 ^ 4 ≤ Nat.card G := by
      rw [hcard]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    rw [hset]
    exact IsPGroup.card_subgroups_card_eq_pow_modEq_one hG hle16
  have he2 : 2 ≤ e := by omega
  let P_ea : Subgroup G → Prop := fun H ↦ H.Normal ∧ H.IsElemAbelian 2
  have hbotP : P_ea ⊥ := ⟨inferInstance, Subgroup.isElemAbelian_bot 2 G⟩
  rcases Set.Finite.exists_le_maximal (Set.toFinite {H : Subgroup G | P_ea H}) hbotP with
    ⟨A, -, hAmax⟩
  have hAnorm : A.Normal := hAmax.prop.1
  have hAea : A.IsElemAbelian 2 := hAmax.prop.2
  rcases IsPGroup.iff_card.mp (hG.to_subgroup A) with ⟨r, hAcard⟩
  have hlaffey : 2 * n ≤ r * (3 * r - 1) + 2 * e * r :=
    IsPGroup.two_mul_le_of_maximal_normal_elemAbelian_two hG hcard hexp hAmax hAcard
  have hr_ge4 : 4 ≤ r := by
    by_contra h
    have hr3 : r ≤ 3 := by omega
    interval_cases r <;> omega
  by_cases hr4 : r = 4
  · have heq : 2 * n = r * (3 * r - 1) + 2 * e * r := by subst hr4; omega
    have hmod := elemAbelian_two_card_modEq_one_of_equality_bound hG hcard hexp he2 hAmax
      hAcard heq
    simpa [hr4] using hmod
  by_cases hr7 : 7 ≤ r
  · have hgt : (4 + 3) ^ 2 < 8 * r := by omega
    exact elemAbelian_two_card_modEq_one_of_normal_rank_gt_eight hG hAnorm hAea hAcard hgt
  have hr56 : r = 5 ∨ r = 6 := by omega
  by_contra hNotOdd
  have hEven : 2 ∣ Nat.card {K : Subgroup G | K.IsElemAbelian 2 ∧ Nat.card ↥K = 2 ^ 4} := by
    change ¬ Nat.card _ % 2 = 1 % 2 at hNotOdd
    exact Nat.dvd_of_mod_eq_zero (by omega)
  have hA_ge16 : 2 ^ 4 ≤ Nat.card ↥A := by
    rw [hAcard]
    exact Nat.pow_le_pow_right (by decide) hr_ge4
  obtain ⟨K, hKea, hKcard, hKnorm, hKnC, hAC_eq, hKC_eq⟩ :=
    exists_normal_elemAbelian_not_le_centralizer_eq hG hAmax hA_ge16 hEven
  let I : Subgroup G := K ⊓ A
  have hIK : I ≤ K := inf_le_left
  have hIA : I ≤ A := inf_le_right
  have hInorm : I.Normal := ⟨fun x ⟨hxK, hxA⟩ g ↦
    ⟨hKnorm.conj_mem x hxK g, hAnorm.conj_mem x hxA g⟩⟩
  have hIea : I.IsElemAbelian 2 := hKea.mono hIK
  have hIcomm : IsMulCommutative ↥I := hIea.1
  let _ : CommGroup ↥I :=
    { (inferInstance : Group ↥I) with mul_comm := fun a b ↦ hIcomm.is_comm.comm a b }
  have hAcomm : ∀ {a₁ a₂ : G}, a₁ ∈ A → a₂ ∈ A → a₁ * a₂ = a₂ * a₁ := fun {a₁ a₂} ha₁ ha₂ ↦
    congrArg Subtype.val (hAea.1.is_comm.comm ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩)
  have hKcomm : ∀ {k₁ k₂ : G}, k₁ ∈ K → k₂ ∈ K → k₁ * k₂ = k₂ * k₁ := fun {k₁ k₂} hk₁ hk₂ ↦
    congrArg Subtype.val (hKea.1.is_comm.comm ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩)
  rcases IsPGroup.iff_card.mp (hG.to_subgroup I) with ⟨d, hIcard⟩
  have _ : (I.subgroupOf K).Normal := Subgroup.normal_subgroupOf
  let QK := ↥K ⧸ (I.subgroupOf K)
  rcases IsPGroup.iff_card.mp ((hG.to_subgroup K).to_quotient (I.subgroupOf K)) with
    ⟨j, hQK_card⟩
  have hdj : d + j = 4 := by
    have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup (I.subgroupOf K)
    rw [hKcard, hQK_card, natCard_subgroupOf_eq hIK, hIcard, ← pow_add] at hmul
    have h4 := Nat.pow_right_injective (by decide : 1 < 2) hmul
    omega
  have hj_pos : 1 ≤ j := by
    by_contra hj0
    have hj0' : j = 0 := by omega
    have hIeqK : I = K :=
      Subgroup.eq_of_le_of_card_ge hIK (by rw [hIcard, hKcard, show d = 4 by omega])
    apply hKnC
    intro k hk
    have hkA : k ∈ A := hIA (hIeqK ▸ hk)
    intro a ha
    exact (hAcomm hkA ha).symm
  have _ : (I.subgroupOf A).Normal := Subgroup.normal_subgroupOf
  let QA := ↥A ⧸ (I.subgroupOf A)
  have hrd : d ≤ r := by
    have hle := Nat.card_le_card_of_injective (Subgroup.inclusion hIA)
      (Subgroup.inclusion_injective hIA)
    rw [hIcard, hAcard] at hle
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hle
  have hQA_card : Nat.card QA = 2 ^ (r - d) := by
    have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup (I.subgroupOf A)
    rw [hAcard, natCard_subgroupOf_eq hIA, hIcard] at hmul
    have hpow : 2 ^ r = 2 ^ (r - d) * 2 ^ d := by
      rw [← pow_add, Nat.sub_add_cancel hrd]
    exact mul_right_cancel₀ (pow_ne_zero d (by decide)) (hmul.symm.trans hpow)
  have hQK_comm : IsMulCommutative QK := by
    refine ⟨⟨fun x y ↦ ?_⟩⟩
    rcases QuotientGroup.mk_surjective x with ⟨k₁, rfl⟩
    rcases QuotientGroup.mk_surjective y with ⟨k₂, rfl⟩
    exact congrArg QuotientGroup.mk (hKea.1.is_comm.comm k₁ k₂)
  have hQK_sq : ∀ q : QK, q ^ 2 = 1 := fun q ↦ by
    rcases QuotientGroup.mk_surjective q with ⟨k, rfl⟩
    change QuotientGroup.mk (k ^ 2) = 1
    rw [show k ^ 2 = 1 from Subtype.ext (by simpa using hKea.2 k.1 k.2), QuotientGroup.mk_one]
  have hQA_comm : IsMulCommutative QA := by
    refine ⟨⟨fun x y ↦ ?_⟩⟩
    rcases QuotientGroup.mk_surjective x with ⟨a₁, rfl⟩
    rcases QuotientGroup.mk_surjective y with ⟨a₂, rfl⟩
    exact congrArg QuotientGroup.mk (hAea.1.is_comm.comm a₁ a₂)
  have hQA_sq : ∀ q : QA, q ^ 2 = 1 := fun q ↦ by
    rcases QuotientGroup.mk_surjective q with ⟨a, rfl⟩
    change QuotientGroup.mk (a ^ 2) = 1
    rw [show a ^ 2 = 1 from Subtype.ext (by simpa using hAea.2 a.1 a.2), QuotientGroup.mk_one]
  have hcomm_AK_I : ∀ a ∈ A, ∀ k ∈ K, a * k * a⁻¹ * k⁻¹ ∈ I := fun a ha k hk ↦ by
    refine ⟨?_, ?_⟩
    · exact K.mul_mem (hKnorm.conj_mem k hk a) (K.inv_mem hk)
    · have hkA : k * a⁻¹ * k⁻¹ ∈ A := hAnorm.conj_mem a⁻¹ (A.inv_mem ha) k
      simpa [mul_assoc] using A.mul_mem ha hkA
  let Φ_A (a : ↥A) : ↥K →* ↥I :=
    { toFun := fun k ↦ ⟨a.1 * k.1 * a.1⁻¹ * k.1⁻¹, hcomm_AK_I a.1 a.2 k.1 k.2⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun k₁ k₂ ↦ by
        apply Subtype.ext
        have hc₂ : a.1 * k₂.1 * a.1⁻¹ * k₂.1⁻¹ ∈ I := hcomm_AK_I a.1 a.2 k₂.1 k₂.2
        have hk₁c : k₁.1 * (a.1 * k₂.1 * a.1⁻¹ * k₂.1⁻¹) * k₁.1⁻¹ =
            a.1 * k₂.1 * a.1⁻¹ * k₂.1⁻¹ := by
          have hcm := hKcomm k₁.2 (hIK hc₂)
          calc k₁.1 * (a.1 * k₂.1 * a.1⁻¹ * k₂.1⁻¹) * k₁.1⁻¹
              = (a.1 * k₂.1 * a.1⁻¹ * k₂.1⁻¹) * k₁.1 * k₁.1⁻¹ := by rw [hcm]
            _ = a.1 * k₂.1 * a.1⁻¹ * k₂.1⁻¹ := by group
        have hcm12 : (a.1 * k₁.1 * a.1⁻¹ * k₁.1⁻¹) * (a.1 * k₂.1 * a.1⁻¹ * k₂.1⁻¹) =
            (a.1 * k₂.1 * a.1⁻¹ * k₂.1⁻¹) * (a.1 * k₁.1 * a.1⁻¹ * k₁.1⁻¹) := by
          have := hIcomm.is_comm.comm ⟨_, hcomm_AK_I a.1 a.2 k₁.1 k₁.2⟩ ⟨_, hc₂⟩
          exact congrArg Subtype.val this
        change a.1 * (k₁.1 * k₂.1) * a.1⁻¹ * (k₁.1 * k₂.1)⁻¹ =
          (a.1 * k₁.1 * a.1⁻¹ * k₁.1⁻¹) * (a.1 * k₂.1 * a.1⁻¹ * k₂.1⁻¹)
        calc a.1 * (k₁.1 * k₂.1) * a.1⁻¹ * (k₁.1 * k₂.1)⁻¹
            = (a.1 * k₁.1 * a.1⁻¹) * (k₁.1⁻¹ * k₁.1) *
                (a.1 * k₂.1 * a.1⁻¹ * k₂.1⁻¹) * k₁.1⁻¹ := by group
          _ = (a.1 * k₁.1 * a.1⁻¹ * k₁.1⁻¹) *
                (k₁.1 * (a.1 * k₂.1 * a.1⁻¹ * k₂.1⁻¹) * k₁.1⁻¹) := by group
          _ = (a.1 * k₁.1 * a.1⁻¹ * k₁.1⁻¹) * (a.1 * k₂.1 * a.1⁻¹ * k₂.1⁻¹) := by rw [hk₁c] }
  let Φ_Q (a : ↥A) : QK →* ↥I :=
    QuotientGroup.lift (I.subgroupOf K) (Φ_A a) fun k hk ↦ by
      apply Subtype.ext
      change a.1 * k.1 * a.1⁻¹ * k.1⁻¹ = 1
      have hkI : k.1 ∈ I := hk
      rw [hAcomm a.2 (hIA hkI)]
      group
  let Φ : ↥A →* (QK →* ↥I) :=
    { toFun := Φ_Q
      map_one' := by
        ext k
        change (1 : G) * k.1 * (1 : G)⁻¹ * k.1⁻¹ = 1
        simp
      map_mul' := fun a₁ a₂ ↦ by
        ext k
        have hc₂ : a₂.1 * k.1 * a₂.1⁻¹ * k.1⁻¹ ∈ I := hcomm_AK_I a₂.1 a₂.2 k.1 k.2
        have ha₁c : a₁.1 * (a₂.1 * k.1 * a₂.1⁻¹ * k.1⁻¹) * a₁.1⁻¹ =
            a₂.1 * k.1 * a₂.1⁻¹ * k.1⁻¹ := by
          have hcm := hAcomm a₁.2 (hIA hc₂)
          calc a₁.1 * (a₂.1 * k.1 * a₂.1⁻¹ * k.1⁻¹) * a₁.1⁻¹
              = (a₂.1 * k.1 * a₂.1⁻¹ * k.1⁻¹) * a₁.1 * a₁.1⁻¹ := by rw [hcm]
            _ = a₂.1 * k.1 * a₂.1⁻¹ * k.1⁻¹ := by group
        have hcm12 : (a₂.1 * k.1 * a₂.1⁻¹ * k.1⁻¹) * (a₁.1 * k.1 * a₁.1⁻¹ * k.1⁻¹) =
            (a₁.1 * k.1 * a₁.1⁻¹ * k.1⁻¹) * (a₂.1 * k.1 * a₂.1⁻¹ * k.1⁻¹) := by
          have := hIcomm.is_comm.comm ⟨_, hc₂⟩ ⟨_, hcomm_AK_I a₁.1 a₁.2 k.1 k.2⟩
          exact congrArg Subtype.val this
        change (a₁.1 * a₂.1) * k.1 * (a₁.1 * a₂.1)⁻¹ * k.1⁻¹ =
          (a₁.1 * k.1 * a₁.1⁻¹ * k.1⁻¹) * (a₂.1 * k.1 * a₂.1⁻¹ * k.1⁻¹)
        calc (a₁.1 * a₂.1) * k.1 * (a₁.1 * a₂.1)⁻¹ * k.1⁻¹
            = (a₁.1 * (a₂.1 * k.1 * a₂.1⁻¹ * k.1⁻¹) * a₁.1⁻¹) *
                (a₁.1 * k.1 * a₁.1⁻¹ * k.1⁻¹) := by group
          _ = (a₂.1 * k.1 * a₂.1⁻¹ * k.1⁻¹) * (a₁.1 * k.1 * a₁.1⁻¹ * k.1⁻¹) := by rw [ha₁c]
          _ = (a₁.1 * k.1 * a₁.1⁻¹ * k.1⁻¹) * (a₂.1 * k.1 * a₂.1⁻¹ * k.1⁻¹) := hcm12 }
  have hΦ_ker : Φ.ker = I.subgroupOf A := by
    ext a
    simp only [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
    constructor
    · intro ha
      have haC : a.1 ∈ A ⊓ Subgroup.centralizer (K : Set G) := by
        refine ⟨a.2, fun k hk ↦ ?_⟩
        have h1 : a.1 * k * a.1⁻¹ * k⁻¹ = 1 :=
          congrArg (fun f : QK →* ↥I ↦ (f (QuotientGroup.mk ⟨k, hk⟩)).1) ha
        calc k * a.1 = (a.1 * k * a.1⁻¹ * k⁻¹)⁻¹ * (a.1 * k) := by group
          _ = a.1 * k := by rw [h1]; simp
      exact (SetLike.ext_iff.mp hAC_eq a.1).mp haC
    · intro haI
      ext k
      change a.1 * k.1 * a.1⁻¹ * k.1⁻¹ = 1
      rw [hKcomm (hIK haI) k.2]
      group
  have hr_le_dj : r ≤ d * (j + 1) := by
    have heq := Nat.card_congr (QuotientGroup.quotientKerEquivRange Φ).toEquiv
    rw [hΦ_ker, hQA_card] at heq
    have _ : Finite (QK →* ↥I) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
    have hle1 : Nat.card ↥Φ.range ≤ Nat.card (QK →* ↥I) :=
      Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    have hle2 : Nat.card (QK →* ↥I) ≤ Nat.card ↥I ^ j :=
      natCard_monoidHom_elemAbelian_two_le
        ((hG.to_subgroup K).to_quotient (I.subgroupOf K)) hQK_sq hQK_card
    have hle3 : 2 ^ (r - d) ≤ 2 ^ (d * j) := by
      rw [heq]
      refine hle1.trans (hle2.trans ?_)
      rw [hIcard, ← pow_mul]
    have hle_exp := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hle3
    have hd_add : r - d + d = r := Nat.sub_add_cancel hrd
    have hmul : d * (j + 1) = d * j + d := by ring
    omega
  have hd23 : d = 2 ∨ d = 3 := by
    have hd_le : d ≤ 3 := by omega
    rcases hr56 with rfl | rfl <;> interval_cases d <;> omega
  let πI := QuotientGroup.mk' I
  let KI : Subgroup (G ⧸ I) := K.map πI
  have hKI_norm : KI.Normal := Subgroup.Normal.map hKnorm πI QuotientGroup.mk_surjective
  have hKI_ea : KI.IsElemAbelian 2 := hKea.map πI
  have hKI_card : Nat.card ↥KI = 2 ^ j := by
    rw [← quotient_subgroup_card_eq_map (N := I) (H := K)]
    exact hQK_card
  let C_I : Subgroup G := Subgroup.centralizer (I : Set G)
  let C_KI : Subgroup (G ⧸ I) := Subgroup.centralizer (KI : Set (G ⧸ I))
  have hC_I_norm : C_I.Normal := normal_centralizer_of_normal I
  have hC_KI_norm : C_KI.Normal := normal_centralizer_of_normal KI
  let H : Subgroup G := C_I ⊓ C_KI.comap πI
  have hH_norm : H.Normal :=
    ⟨fun x ⟨hx1, hx2⟩ g ↦ ⟨hC_I_norm.conj_mem x hx1 g,
      (Subgroup.Normal.comap hC_KI_norm πI).conj_mem x hx2 g⟩⟩
  have hHC_I : H ≤ C_I := inf_le_left
  rcases IsPGroup.iff_card.mp (hG.to_quotient C_I) with ⟨m₁, hm₁⟩
  rcases IsPGroup.iff_card.mp ((hG.to_quotient I).to_quotient C_KI) with ⟨m₂, hm₂⟩
  have hm₁_bound : 2 * m₁ ≤ d * (d - 1) :=
    two_mul_natCard_quotient_centralizer_le hG hIea hIcard hm₁
  have hm₂_bound : 2 * m₂ ≤ j * (j - 1) :=
    two_mul_natCard_quotient_centralizer_le (hG.to_quotient I) hKI_ea hKI_card hm₂
  let ψ_CI : ↥C_I →* ((G ⧸ I) ⧸ C_KI) := (QuotientGroup.mk' C_KI).comp (πI.comp C_I.subtype)
  have hψ_CI_ker : ψ_CI.ker = H.subgroupOf C_I := by
    ext ⟨g, hg⟩
    simp only [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, H, Subgroup.mem_inf, Subgroup.mem_comap]
    change (QuotientGroup.mk' C_KI) (πI g) = 1 ↔ g ∈ C_I ∧ πI g ∈ C_KI
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    exact ⟨fun h ↦ ⟨hg, h⟩, fun ⟨_, h⟩ ↦ h⟩
  have _ : (H.subgroupOf C_I).Normal := hψ_CI_ker ▸ ψ_CI.normal_ker
  rcases IsPGroup.iff_card.mp ((hG.to_subgroup C_I).to_quotient (H.subgroupOf C_I)) with
    ⟨m₂', hm₂'⟩
  have hm₂'_le : m₂' ≤ m₂ := by
    have heq := Nat.card_congr (QuotientGroup.quotientKerEquivRange ψ_CI).toEquiv
    rw [hψ_CI_ker, hm₂'] at heq
    have hdvd := Subgroup.card_subgroup_dvd_card ψ_CI.range
    rw [← heq, hm₂] at hdvd
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (Nat.le_of_dvd (by positivity) hdvd)
  have hcomm_HA_I : ∀ h ∈ H, ∀ a ∈ A, h * a * h⁻¹ * a⁻¹ ∈ I := fun h hh a ha ↦
    comm_H_A_le_I hAnorm hKnorm hInorm rfl hIK hIA hAea hKea hIea hAC_eq hh.1 hh.2 ha
  let C : Subgroup G := Subgroup.centralizer (A : Set G)
  have hC_norm : C.Normal := normal_centralizer_of_normal A
  have hAC : A ≤ C := fun a ha b hb ↦ (hAcomm ha hb).symm
  let HC : Subgroup G := H ⊓ C
  have hHC_le_H : HC ≤ H := inf_le_left
  have hHC_le_C : HC ≤ C := inf_le_right
  let ψ_H : ↥H →* (QA →* ↥I) :=
    { toFun := fun h ↦
        QuotientGroup.lift (I.subgroupOf A)
          { toFun := fun a ↦ ⟨h.1 * a.1 * h.1⁻¹ * a.1⁻¹, hcomm_HA_I h.1 h.2 a.1 a.2⟩
            map_one' := Subtype.ext (by simp)
            map_mul' := fun a₁ a₂ ↦ by
              apply Subtype.ext
              have hc₂ : h.1 * a₂.1 * h.1⁻¹ * a₂.1⁻¹ ∈ I := hcomm_HA_I h.1 h.2 a₂.1 a₂.2
              have ha₁c : a₁.1⁻¹ * (h.1 * a₂.1 * h.1⁻¹ * a₂.1⁻¹) =
                  (h.1 * a₂.1 * h.1⁻¹ * a₂.1⁻¹) * a₁.1⁻¹ :=
                hAcomm (A.inv_mem a₁.2) (hIA hc₂)
              change h.1 * (a₁.1 * a₂.1) * h.1⁻¹ * (a₁.1 * a₂.1)⁻¹ =
                (h.1 * a₁.1 * h.1⁻¹ * a₁.1⁻¹) * (h.1 * a₂.1 * h.1⁻¹ * a₂.1⁻¹)
              calc h.1 * (a₁.1 * a₂.1) * h.1⁻¹ * (a₁.1 * a₂.1)⁻¹
                  = (h.1 * a₁.1 * h.1⁻¹) * (a₁.1⁻¹ * (h.1 * a₂.1 * h.1⁻¹ * a₂.1⁻¹)) := by
                      have : (h.1 * a₂.1 * h.1⁻¹ * a₂.1⁻¹) * a₁.1⁻¹ =
                          a₁.1⁻¹ * (h.1 * a₂.1 * h.1⁻¹ * a₂.1⁻¹) := ha₁c.symm
                      calc h.1 * (a₁.1 * a₂.1) * h.1⁻¹ * (a₁.1 * a₂.1)⁻¹
                          = (h.1 * a₁.1 * h.1⁻¹) *
                              ((h.1 * a₂.1 * h.1⁻¹ * a₂.1⁻¹) * a₁.1⁻¹) := by group
                        _ = (h.1 * a₁.1 * h.1⁻¹) *
                              (a₁.1⁻¹ * (h.1 * a₂.1 * h.1⁻¹ * a₂.1⁻¹)) := by rw [this]
                _ = (h.1 * a₁.1 * h.1⁻¹ * a₁.1⁻¹) * (h.1 * a₂.1 * h.1⁻¹ * a₂.1⁻¹) := by group }
          fun a ha ↦ by
            apply Subtype.ext
            change h.1 * a.1 * h.1⁻¹ * a.1⁻¹ = 1
            have haC : h.1 * a.1 = a.1 * h.1 := (h.2.1 a.1 ha).symm
            calc h.1 * a.1 * h.1⁻¹ * a.1⁻¹ = a.1 * h.1 * h.1⁻¹ * a.1⁻¹ := by rw [haC]
              _ = 1 := by group
      map_one' := by
        ext a
        change (1 : G) * a.1 * (1 : G)⁻¹ * a.1⁻¹ = 1
        simp
      map_mul' := fun h₁ h₂ ↦ by
        ext a
        have hc₂ : h₂.1 * a.1 * h₂.1⁻¹ * a.1⁻¹ ∈ I := hcomm_HA_I h₂.1 h₂.2 a.1 a.2
        have hh₁c : h₁.1 * (h₂.1 * a.1 * h₂.1⁻¹ * a.1⁻¹) * h₁.1⁻¹ =
            h₂.1 * a.1 * h₂.1⁻¹ * a.1⁻¹ := by
          calc h₁.1 * (h₂.1 * a.1 * h₂.1⁻¹ * a.1⁻¹) * h₁.1⁻¹
              = (h₂.1 * a.1 * h₂.1⁻¹ * a.1⁻¹) * h₁.1 * h₁.1⁻¹ := by rw [h₁.2.1 _ hc₂]
            _ = h₂.1 * a.1 * h₂.1⁻¹ * a.1⁻¹ := by group
        have hcm12 : (h₂.1 * a.1 * h₂.1⁻¹ * a.1⁻¹) * (h₁.1 * a.1 * h₁.1⁻¹ * a.1⁻¹) =
            (h₁.1 * a.1 * h₁.1⁻¹ * a.1⁻¹) * (h₂.1 * a.1 * h₂.1⁻¹ * a.1⁻¹) := by
          have := hIcomm.is_comm.comm ⟨_, hc₂⟩ ⟨_, hcomm_HA_I h₁.1 h₁.2 a.1 a.2⟩
          exact congrArg Subtype.val this
        change (h₁.1 * h₂.1) * a.1 * (h₁.1 * h₂.1)⁻¹ * a.1⁻¹ =
          (h₁.1 * a.1 * h₁.1⁻¹ * a.1⁻¹) * (h₂.1 * a.1 * h₂.1⁻¹ * a.1⁻¹)
        calc (h₁.1 * h₂.1) * a.1 * (h₁.1 * h₂.1)⁻¹ * a.1⁻¹
            = (h₁.1 * (h₂.1 * a.1 * h₂.1⁻¹ * a.1⁻¹) * h₁.1⁻¹) *
                (h₁.1 * a.1 * h₁.1⁻¹ * a.1⁻¹) := by group
          _ = (h₂.1 * a.1 * h₂.1⁻¹ * a.1⁻¹) * (h₁.1 * a.1 * h₁.1⁻¹ * a.1⁻¹) := by rw [hh₁c]
          _ = (h₁.1 * a.1 * h₁.1⁻¹ * a.1⁻¹) * (h₂.1 * a.1 * h₂.1⁻¹ * a.1⁻¹) := hcm12 }
  have hψ_H_ker : ψ_H.ker = HC.subgroupOf H := by
    ext ⟨h, hh⟩
    simp only [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, HC, Subgroup.mem_inf]
    constructor
    · intro hker
      refine ⟨hh, fun a ha ↦ ?_⟩
      have h1 : h * a * h⁻¹ * a⁻¹ = 1 :=
        congrArg (fun f : QA →* ↥I ↦ (f (QuotientGroup.mk ⟨a, ha⟩)).1) hker
      calc a * h = (h * a * h⁻¹ * a⁻¹)⁻¹ * (h * a) := by group
        _ = h * a := by rw [h1]; simp
    · rintro ⟨_, hC⟩
      ext a
      change h * a.1 * h⁻¹ * a.1⁻¹ = 1
      calc h * a.1 * h⁻¹ * a.1⁻¹ = a.1 * h * h⁻¹ * a.1⁻¹ := by rw [hC a.1 a.2]
        _ = 1 := by group
  have _ : (HC.subgroupOf H).Normal := hψ_H_ker ▸ ψ_H.normal_ker
  rcases IsPGroup.iff_card.mp ((hG.to_subgroup H).to_quotient (HC.subgroupOf H)) with ⟨m₃, hm₃⟩
  have _ : Finite (QA →* ↥I) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  have hψ_H_card_le : 2 ^ m₃ ≤ Nat.card (QA →* ↥I) := by
    have heq := Nat.card_congr (QuotientGroup.quotientKerEquivRange ψ_H).toEquiv
    rw [hψ_H_ker, hm₃] at heq
    rw [heq]
    exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  have hHom_QA_I_le : Nat.card (QA →* ↥I) ≤ 2 ^ (d * (r - d)) := by
    have h1 : Nat.card (QA →* ↥I) ≤ Nat.card ↥I ^ (r - d) :=
      natCard_monoidHom_elemAbelian_two_le
        ((hG.to_subgroup A).to_quotient (I.subgroupOf A)) hQA_sq hQA_card
    rwa [hIcard, ← pow_mul] at h1
  have hm₃_bound : m₃ ≤ d * (r - d) :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hψ_H_card_le.trans hHom_QA_I_le)
  rcases IsPGroup.iff_card.mp (hG.to_quotient C) with ⟨m, hm⟩
  have hHC_norm : HC.Normal := ⟨fun x ⟨hx1, hx2⟩ g ↦
    ⟨hH_norm.conj_mem x hx1 g, hC_norm.conj_mem x hx2 g⟩⟩
  have hm_le : m ≤ m₁ + m₂' + m₃ := by
    have _ : (HC.subgroupOf C).Normal := Subgroup.normal_subgroupOf
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup C_I
    have h2 := Subgroup.card_eq_card_quotient_mul_card_subgroup (H.subgroupOf C_I)
    have h3 := Subgroup.card_eq_card_quotient_mul_card_subgroup (HC.subgroupOf H)
    have h4 := Subgroup.card_eq_card_quotient_mul_card_subgroup C
    have h5 := Subgroup.card_eq_card_quotient_mul_card_subgroup (HC.subgroupOf C)
    rw [natCard_subgroupOf_eq hHC_I] at h2
    rw [natCard_subgroupOf_eq hHC_le_H] at h3
    rw [natCard_subgroupOf_eq hHC_le_C] at h5
    have hHC_eq : Nat.card (G ⧸ C_I) * (Nat.card (↥C_I ⧸ (H.subgroupOf C_I)) *
        (Nat.card (↥H ⧸ (HC.subgroupOf H)) * Nat.card ↥HC)) =
        Nat.card (G ⧸ C) * (Nat.card (↥C ⧸ (HC.subgroupOf C)) * Nat.card ↥HC) := by
      rw [← h3, ← h2, ← h1, ← h5, ← h4]
    have hHC_pos : 0 < Nat.card ↥HC := Nat.card_pos
    have hdvd_card : Nat.card (G ⧸ C) ∣ Nat.card (G ⧸ C_I) *
        Nat.card (↥C_I ⧸ (H.subgroupOf C_I)) * Nat.card (↥H ⧸ (HC.subgroupOf H)) := by
      refine ⟨Nat.card (↥C ⧸ (HC.subgroupOf C)), ?_⟩
      have h' : Nat.card (G ⧸ C_I) * Nat.card (↥C_I ⧸ (H.subgroupOf C_I)) *
          Nat.card (↥H ⧸ (HC.subgroupOf H)) * Nat.card ↥HC =
          Nat.card (G ⧸ C) * Nat.card (↥C ⧸ (HC.subgroupOf C)) * Nat.card ↥HC := by
        linarith
      exact mul_right_cancel₀ hHC_pos.ne' h'
    rw [hm, hm₁, hm₂', hm₃, ← pow_add, ← pow_add] at hdvd_card
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      (Nat.le_of_dvd (by positivity) hdvd_card)
  let P_B : Subgroup G → Prop := fun B0 ↦
    B0.Normal ∧ IsMulCommutative ↥B0 ∧ Monoid.exponent ↥B0 ∣ 2 ^ 2 ∧ A ≤ B0
  have hAP_B : P_B A := by
    refine ⟨hAnorm, hAea.1, ?_, le_rfl⟩
    rw [Monoid.exponent_dvd_iff_forall_pow_eq_one]
    intro x
    have hx2 : x ^ 2 = 1 := Subtype.ext (hAea.2 x.1 x.2)
    calc x ^ (2 ^ 2) = (x ^ 2) ^ 2 := by rw [← pow_mul]; rfl
      _ = 1 := by rw [hx2, one_pow]
  rcases Set.Finite.exists_le_maximal (Set.toFinite {H0 : Subgroup G | P_B H0}) hAP_B with
    ⟨B, hAB, hBmaxP⟩
  have hBnorm : B.Normal := hBmaxP.prop.1
  have hBcomm : IsMulCommutative ↥B := hBmaxP.prop.2.1
  have hBexp : Monoid.exponent ↥B ∣ 2 ^ 2 := hBmaxP.prop.2.2.1
  have hBmax : Maximal
      (fun H0 : Subgroup G ↦ H0.Normal ∧ IsMulCommutative ↥H0 ∧ Monoid.exponent ↥H0 ∣ 2 ^ 2) B :=
    ⟨⟨hBnorm, hBcomm, hBexp⟩, fun H0 hH0 hBH0 ↦
      hBmaxP.le_of_ge ⟨hH0.1, hH0.2.1, hH0.2.2, hAB.trans hBH0⟩ hBH0⟩
  have hBcomm_val : ∀ {x y : G}, x ∈ B → y ∈ B → x * y = y * x := fun {x y} hx hy ↦
    congrArg Subtype.val (hBcomm.is_comm.comm ⟨x, hx⟩ ⟨y, hy⟩)
  have hBpow4 : ∀ {x : G}, x ∈ B → x ^ 4 = 1 := fun {x} hx ↦ by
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
  have hsq_mem_A : ∀ {x : G}, x ∈ B → x ^ 2 ∈ A := fun {x} hx ↦ by
    rw [← hBohm1]
    refine Subgroup.mem_ohm_of_pow_eq_one (B.pow_mem hx 2) ?_
    rw [pow_one, ← pow_mul]
    exact hBpow4 hx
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
  have hsq_range : sqHom.range ≤ I.subgroupOf B := by
    rintro _ ⟨⟨b, hbB⟩, rfl⟩
    have hsqA : b ^ 2 ∈ A := hsq_mem_A hbB
    have hsqC : b ^ 2 ∈ Subgroup.centralizer (K : Set G) := fun k hkK ↦ by
      set c₀ : G := k * b * k⁻¹ * b⁻¹
      have hcK : c₀ ∈ K := by
        have hkb : b * k⁻¹ * b⁻¹ ∈ K := hKnorm.conj_mem k⁻¹ (K.inv_mem hkK) b
        simpa [c₀, mul_assoc] using K.mul_mem hkK hkb
      have hc2 : c₀ ^ 2 = 1 := hKea.2 c₀ hcK
      have hcB : c₀ ∈ B := B.mul_mem (hBnorm.conj_mem b hbB k) (B.inv_mem hbB)
      have hcA : c₀ ∈ A := hBohm1 ▸ Subgroup.mem_ohm_of_pow_eq_one hcB (by simpa using hc2)
      have hkb_eq : k * b * k⁻¹ = c₀ * b := by simp [c₀]
      have hkb_sq : k * b ^ 2 * k⁻¹ = b ^ 2 := by
        calc k * b ^ 2 * k⁻¹ = (k * b * k⁻¹) ^ 2 := by rw [conj_pow]
          _ = (c₀ * b) ^ 2 := by rw [hkb_eq]
          _ = c₀ ^ 2 * b ^ 2 := Commute.mul_pow (hBcomm_val (hAB hcA) hbB) 2
          _ = b ^ 2 := by rw [hc2, one_mul]
      calc k * b ^ 2 = (k * b ^ 2 * k⁻¹) * k := by group
        _ = b ^ 2 * k := by rw [hkb_sq]
    exact (SetLike.ext_iff.mp hAC_eq _).mp ⟨hsqA, hsqC⟩
  rcases IsPGroup.iff_card.mp ((hG.to_subgroup B).to_quotient (A.subgroupOf B)) with ⟨t, ht⟩
  have ht_le : t ≤ d := by
    have heq' := Nat.card_congr (QuotientGroup.quotientKerEquivRange sqHom).toEquiv
    have hle_I : Nat.card ↥sqHom.range ≤ Nat.card ↥I := by
      rw [← natCard_subgroupOf_eq (hIA.trans hAB)]
      exact Nat.card_le_card_of_injective (Subgroup.inclusion hsq_range)
        (Subgroup.inclusion_injective hsq_range)
    rw [hsq_ker, ht] at heq'
    rw [← heq', hIcard] at hle_I
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hle_I
  have hBcard : Nat.card ↥B = 2 ^ (r + t) := by
    have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup (A.subgroupOf B)
    rw [ht, natCard_subgroupOf_eq hAB, hAcard, ← pow_add, add_comm] at hmul
    exact hmul
  set D : Subgroup G := Subgroup.centralizer (B : Set G)
  have hDC : D ≤ C := Subgroup.centralizer_le hAB
  have hBD : B ≤ D := fun b hb a ha ↦ hBcomm_val ha hb
  have hKC_le_A : K ⊓ C ≤ A := hKC_eq.symm ▸ inf_le_right
  have hcomm_CB_I : ∀ {g b : G}, g ∈ C → b ∈ B → g * b * g⁻¹ * b⁻¹ ∈ I := fun {g b} hg hb ↦
    (SetLike.ext_iff.mp hAC_eq _).mp (comm_centralizer_le_inf_centralizer hAB hAea hKea hBcomm
      hBohm1 hsq_mem_A hKC_le_A hg hb)
  have hCD_bound : Nat.card (↥C ⧸ D.subgroupOf C) ≤ 2 ^ (d * t) := by
    have h1 := natCard_quotient_centralizer_le_of_comm_le hG hAB hIA hBnorm hIea hsq_mem_A
      hcomm_CB_I ht
    rwa [hIcard, ← pow_mul] at h1
  have hDohm2 : D.ohm 2 2 = B :=
    hG.ohm_centralizer_eq_of_maximal_normal_abelian_exponent_dvd (s := 2) (by decide) hBmax
  have hDohm2_map : ((⊤ : Subgroup ↥D).ohm 2 2).map D.subtype = B := by
    rw [Subgroup.map_ohm_of_injective D.subtype_injective, Subgroup.map_top,
      Subgroup.range_subtype, hDohm2]
  have hDohm2_cent : (⊤ : Subgroup ↥D).ohm 2 2 ≤ Subgroup.center ↥D := by
    intro x hx
    rw [Subgroup.mem_center_iff]
    intro y
    apply Subtype.ext
    have hxB : x.1 ∈ B := by
      have hmap : ((⊤ : Subgroup ↥D).ohm 2 2).map D.subtype = B := hDohm2_map
      rw [← hmap]
      exact ⟨x, hx, rfl⟩
    exact (y.2 x.1 hxB).symm
  have hDohm1_map : ((⊤ : Subgroup ↥D).ohm 2 1).map D.subtype = A := by
    rw [Subgroup.map_ohm_of_injective D.subtype_injective, Subgroup.map_top,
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
  have hD_bound : Nat.card ↥D ≤ 2 ^ (r + t + t * (e - 2)) := by
    have h1 := natCard_le_ohm_two_mul_index_pow (hG.to_subgroup D)
      (dvd_trans (exponent_subgroup_dvd D) (by rw [hexp])) he2 hDohm2_cent
    have h2card : Nat.card ↥((⊤ : Subgroup ↥D).ohm 2 2) = 2 ^ (r + t) := by
      rw [← natCard_map_subtype, hDohm2_map, hBcard]
    have h1card : Nat.card ↥((⊤ : Subgroup ↥D).ohm 2 1) = 2 ^ r := by
      rw [← natCard_map_subtype, hDohm1_map, hAcard]
    have hidx_card : Nat.card (↥((⊤ : Subgroup ↥D).ohm 2 2) ⧸
        ((⊤ : Subgroup ↥D).ohm 2 1).subgroupOf ((⊤ : Subgroup ↥D).ohm 2 2)) = 2 ^ t := by
      have hmul := Subgroup.card_eq_card_quotient_mul_card_subgroup
        (((⊤ : Subgroup ↥D).ohm 2 1).subgroupOf ((⊤ : Subgroup ↥D).ohm 2 2))
      rw [natCard_subgroupOf_eq (Subgroup.ohm_le_succ 1), h2card, h1card] at hmul
      have hpow : 2 ^ (r + t) = 2 ^ t * 2 ^ r := by rw [add_comm, pow_add]
      exact mul_right_cancel₀ (pow_ne_zero r (by decide)) (hmul.symm.trans hpow)
    rw [h2card, hidx_card, ← pow_mul, ← pow_add] at h1
    exact h1
  rcases IsPGroup.iff_card.mp ((hG.to_subgroup C).to_quotient (D.subgroupOf C)) with ⟨c, hc⟩
  rcases IsPGroup.iff_card.mp (hG.to_subgroup D) with ⟨nD, hnD⟩
  have hnmcd : n = m + c + nD := by
    have hmul₁ := Subgroup.card_eq_card_quotient_mul_card_subgroup C
    have hmul₂ := Subgroup.card_eq_card_quotient_mul_card_subgroup (D.subgroupOf C)
    rw [natCard_subgroupOf_eq hDC, hc, hnD, ← pow_add] at hmul₂
    rw [hcard, hm, hmul₂, ← pow_add, ← add_assoc] at hmul₁
    exact Nat.pow_right_injective (by decide) hmul₁
  have hc_bound : c ≤ d * t := by
    rw [hc] at hCD_bound
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hCD_bound
  have hnD_bound : nD ≤ r + t + t * (e - 2) := by
    rw [hnD] at hD_bound
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hD_bound
  rcases hd23 with rfl | rfl
  · have hj2 : j = 2 := by omega
    rw [hj2] at hm₂_bound
    have ht_mul_le : t * (e - 2) ≤ 2 * (e - 2) := Nat.mul_le_mul_right _ ht_le
    rcases hr56 with rfl | rfl <;> omega
  · have hj1 : j = 1 := by omega
    rw [hj1] at hm₂_bound
    have ht_mul_le : t * (e - 2) ≤ 3 * (e - 2) := Nat.mul_le_mul_right _ ht_le
    rcases hr56 with rfl | rfl
    · omega
    · by_cases he3 : 3 ≤ e
      · omega
      · have he2_eq : e = 2 := by omega
        have hnD_le : nD ≤ 6 + t := by
          have h0 : t * (e - 2) = 0 := by rw [he2_eq]; exact Nat.mul_zero t
          omega
        have hm₁3 : m₁ = 3 := by omega
        have hm₃9 : m₃ = 9 := by omega
        have hCI_card : Nat.card (G ⧸ C_I) = 8 := by rw [hm₁, hm₁3]; norm_num
        have hexp4 : ∀ x : G, x ^ 4 = 1 := fun x ↦ by
          have := Monoid.pow_exponent_eq_one x
          rwa [hexp, he2_eq] at this
        have hψH_surj : Function.Surjective ψ_H := by
          have _ : Finite ↥ψ_H.range := Subtype.finite
          have hcard_eq : Nat.card ↥ψ_H.range = Nat.card (QA →* ↥I) := by
            have heq := Nat.card_congr (QuotientGroup.quotientKerEquivRange ψ_H).toEquiv
            rw [hψ_H_ker, hm₃, hm₃9] at heq
            have hle_c : Nat.card ↥ψ_H.range ≤ Nat.card (QA →* ↥I) :=
              Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
            have hge_c : 2 ^ 9 ≤ Nat.card ↥ψ_H.range := by omega
            have hle_hom : Nat.card (QA →* ↥I) ≤ 2 ^ 9 := by
              simpa [show 3 * (6 - 3) = 9 by decide] using hHom_QA_I_le
            omega
          intro f
          have htop : ψ_H.range = ⊤ := Subgroup.eq_top_of_card_eq ψ_H.range hcard_eq
          have hf : f ∈ ψ_H.range := htop ▸ Subgroup.mem_top f
          exact hf
        have hconj_surj : ∀ f : QA →* ↥I, ∃ h : G,
            ∀ a : ↥A, h * a.1 * h⁻¹ * a.1⁻¹ = (f (QuotientGroup.mk a)).1 := fun f ↦ by
          obtain ⟨⟨h, _⟩, hf⟩ := hψH_surj f
          exact ⟨h, fun a ↦ congrArg (fun g : QA →* ↥I ↦ (g (QuotientGroup.mk a)).1) hf⟩
        exact corner_r6_e2_contradiction hG hAnorm hKnorm hInorm rfl hIK hIA hAea hKea hIea
          hKcard hIcard (hj1 ▸ hQK_card) hQA_card hAC_eq hCI_card hexp4 hconj_surj

end Papers.arxiv_2201_07504

