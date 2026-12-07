module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Albert Gevorgyan, "Towards the standard
   Majorana representations of 3-transposition groups", arXiv:2203.10801,
   https://arxiv.org/abs/2203.10801. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_10801.Basic
public import PaperLib.LinearAlgebra.BilinearForm.Transvection
public import PaperLib.LinearAlgebra.BilinearForm.WittExtension
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Properties

import Mathlib.Tactic.FinCases

/-!
# Transposition Chains and $\varphi(Sp_{2k}(2))$ in Symplectic Groups over $\mathbb{F}_2$

This module formalizes the symplectic 3-transposition structure (Section 2, line 87), Witt chain
extension (Lemma 4 / `main`, symplectic case), Proposition 2 ($\varphi(Sp_{2k}(2)) = 2k + 2$ for
$k \ge 2$), and the symplectic case of Proposition 8 ($\varphi(Sp_2(2)) = 3$) of
`arXiv:2203.10801` (*Towards the standard Majorana representations of 3-transposition groups*).

## Main declarations

- `Papers.arxiv_2203_10801.symplecticFormF2`, `Papers.arxiv_2203_10801.isAlt_symplecticFormF2`,
  `Papers.arxiv_2203_10801.nondegenerate_symplecticFormF2`
- `Papers.arxiv_2203_10801.symplecticTransvectionSet`,
  `Papers.arxiv_2203_10801.symplecticTransvectionElem`,
  `Papers.arxiv_2203_10801.symplecticTransvection_eq_iff`,
  `Papers.arxiv_2203_10801.commute_symplecticTransvection_iff`
- `Papers.arxiv_2203_10801.isThreeTranspositionGroup_symplectic`
- `Papers.arxiv_2203_10801.exists_extend_symplecticChain`
- `Papers.arxiv_2203_10801.symEmbedBound_symplecticF2`
- `Papers.arxiv_2203_10801.symEmbedBound_symplecticF2_one`

## Source correspondence

- `main.tex`:
  - Section 2 symplectic notation and 3-transposition structure (lines 87, 92):
    `symplecticFormF2`, `symplecticTransvectionSet`, `commute_symplecticTransvection_iff`,
    `isThreeTranspositionGroup_symplectic`.
  - Lemma 4 (`main`, lines 117–122, symplectic case): `exists_extend_symplecticChain`.
  - Proposition 2 (lines 127–139): `symEmbedBound_symplecticF2`.
  - Proposition 8, $Sp_2(2)$ case (lines 228–230): `symEmbedBound_symplecticF2_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_10801

section SymplecticHelpers

private lemma fact_prime_two_symp : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
attribute [local instance] fact_prime_two_symp

private lemma commute_conj_iff {G : Type*} [Group G] (g a b : G) :
    Commute (g * a * g⁻¹) (g * b * g⁻¹) ↔ Commute a b :=
  ⟨fun h ↦ mul_left_cancel (mul_right_cancel (by
      calc g * (a * b) * g⁻¹ = (g * a * g⁻¹) * (g * b * g⁻¹) := by group
        _ = (g * b * g⁻¹) * (g * a * g⁻¹) := h.eq
        _ = g * (b * a) * g⁻¹ := by group)), fun h ↦ by
      rw [Commute, SemiconjBy]
      calc (g * a * g⁻¹) * (g * b * g⁻¹) = g * (a * b) * g⁻¹ := by group
        _ = g * (b * a) * g⁻¹ := by rw [h.eq]
        _ = (g * b * g⁻¹) * (g * a * g⁻¹) := by group⟩

private lemma subgroup_commute_iff {G : Type*} [Group G] (H : Subgroup G) (a b : H) :
    Commute a b ↔ Commute (a : G) (b : G) :=
  ⟨fun h ↦ congrArg Subtype.val h.eq, fun h ↦ Subtype.ext h.eq⟩

private lemma isTranspositionChain_conj_iff {G : Type*} [Group G] {D : Set G}
    (hD : ∀ g d, d ∈ D → g * d * g⁻¹ ∈ D) (g : G) {m : ℕ} (c : Fin m → G) :
    IsTranspositionChain D (fun i ↦ g * c i * g⁻¹) ↔ IsTranspositionChain D c :=
  ⟨fun hc ↦ ⟨fun i ↦ by
      have h := hD g⁻¹ _ (hc.1 i)
      simpa only [inv_inv, ← mul_assoc, inv_mul_cancel, one_mul, mul_inv_cancel_right,
        inv_mul_cancel_right] using h, fun i j h ↦ hc.2.1 (congrArg (fun x ↦ g * x * g⁻¹) h :
      (fun k ↦ g * c k * g⁻¹) i = (fun k ↦ g * c k * g⁻¹) j),
    fun i j hij ↦ (commute_conj_iff g (c i) (c j)).symm.trans (hc.2.2 i j hij)⟩,
  fun hc ↦ ⟨fun i ↦ hD g _ (hc.1 i), fun i j h ↦ hc.2.1 (mul_left_cancel (mul_right_cancel h)),
    fun i j hij ↦ (commute_conj_iff g (c i) (c j)).trans (hc.2.2 i j hij)⟩⟩

private noncomputable def spanBasisConstr {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] {m : ℕ} {v : Fin m → V} (hv : LinearIndependent K v) (w : Fin m → V) :
    Submodule.span K (Set.range v) →ₗ[K] V := (Module.Basis.span hv).constr ℕ w

private lemma spanBasisConstr_basis {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {m : ℕ} {v : Fin m → V} (hv : LinearIndependent K v) (w : Fin m → V) (i : Fin m) :
    spanBasisConstr hv w (Module.Basis.span hv i) = w i :=
  (Module.Basis.span hv).constr_basis ℕ w i

private lemma basis_span_val {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {m : ℕ} {v : Fin m → V} (hv : LinearIndependent K v) (i : Fin m) :
    ((Module.Basis.span hv i : Submodule.span K (Set.range v)) : V) = v i :=
  congrArg Subtype.val (Module.Basis.span_apply hv i)

private lemma spanBasisConstr_injective {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {m : ℕ} {v : Fin m → V} (hv : LinearIndependent K v) {w : Fin m → V}
    (hw : LinearIndependent K w) : Function.Injective (spanBasisConstr hv w) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro x hx; let b := Module.Basis.span hv
  rw [LinearMap.mem_ker, ← b.sum_repr x, map_sum] at hx
  simp only [map_smul, b, spanBasisConstr_basis] at hx
  have hcoeff := Fintype.linearIndependent_iff.mp hw (fun i ↦ b.repr x i) hx
  rw [← b.sum_repr x]; exact Finset.sum_eq_zero fun i _ ↦ by simp [hcoeff i]

private lemma zmod2_eq_zero_or_one (c : ZMod 2) : c = 0 ∨ c = 1 := by
  fin_cases c; exacts [Or.inl rfl, Or.inr rfl]

private lemma zmod2_eq_one_of_ne_zero {c : ZMod 2} (hc : c ≠ 0) : c = 1 :=
  (zmod2_eq_zero_or_one c).resolve_left hc

/-- Symplectic partner involution `2r ↔ 2r + 1` on `Fin (2 * k)`. -/
@[expose] def symplecticPartner {k : ℕ} (i : Fin (2 * k)) : Fin (2 * k) :=
  ⟨if i.1 % 2 = 0 then i.1 + 1 else i.1 - 1, by split_ifs <;> omega⟩

theorem symplecticPartner_val {k : ℕ} (i : Fin (2 * k)) :
    (symplecticPartner i).1 = if i.1 % 2 = 0 then i.1 + 1 else i.1 - 1 := rfl

@[simp] theorem symplecticPartner_involutive {k : ℕ} (i : Fin (2 * k)) :
    symplecticPartner (symplecticPartner i) = i := by
  ext; dsimp [symplecticPartner]; split_ifs <;> omega

private def symplecticPartnerEquiv (k : ℕ) : Fin (2 * k) ≃ Fin (2 * k) :=
  { toFun := symplecticPartner, invFun := symplecticPartner,
    left_inv := symplecticPartner_involutive, right_inv := symplecticPartner_involutive }

/-- Standard nondegenerate alternating bilinear form on `Fin (2 * k) → ZMod 2` pairing
`e_{2i}` with `e_{2i+1}` (`B(e_{2i}, e_{2i+1}) = B(e_{2i+1}, e_{2i}) = 1` and `0` otherwise). -/
@[expose] def symplecticFormF2 (k : ℕ) : LinearMap.BilinForm (ZMod 2) (Fin (2 * k) → ZMod 2) :=
  LinearMap.mk₂ (ZMod 2) (fun x y ↦ ∑ i : Fin (2 * k), x i * y (symplecticPartner i))
    (fun _ _ _ ↦ by simp [add_mul, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by simp [smul_eq_mul, mul_assoc, Finset.mul_sum])
    (fun _ _ _ ↦ by simp [mul_add, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by simp [smul_eq_mul, mul_left_comm, Finset.mul_sum])

/-- Coordinate evaluation formula for `symplecticFormF2`. -/
@[simp, grind =] theorem symplecticFormF2_apply (k : ℕ) (x y : Fin (2 * k) → ZMod 2) :
    symplecticFormF2 k x y = ∑ i : Fin (2 * k), x i * y (symplecticPartner i) := rfl

/-- Left evaluation of `symplecticFormF2 k` on a standard basis vector `Pi.single p 1`. -/
@[grind =] theorem symplecticFormF2_single_left (k : ℕ) (p : Fin (2 * k))
    (y : Fin (2 * k) → ZMod 2) :
    symplecticFormF2 k (Pi.single p 1) y = y (symplecticPartner p) := by
  rw [symplecticFormF2_apply, Finset.sum_eq_single p]
  · simp
  · intro i _ hip; simp [Pi.single_eq_of_ne hip]
  · intro hp; exact absurd (Finset.mem_univ p) hp

/-- `symplecticFormF2 k` is an alternating bilinear form. -/
theorem isAlt_symplecticFormF2 (k : ℕ) : (symplecticFormF2 k).IsAlt := by
  intro x; rw [symplecticFormF2_apply]
  let evenTerm : Fin (2 * k) → ZMod 2 := fun i ↦
    if i.1 % 2 = 0 then x i * x (symplecticPartner i) else 0
  have hpair (i : Fin (2 * k)) :
      evenTerm i + evenTerm (symplecticPartner i) = x i * x (symplecticPartner i) := by
    by_cases hi : i.1 % 2 = 0
    · have hp : (symplecticPartner i).1 % 2 ≠ 0 := by
        dsimp [symplecticPartner]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi h)]; omega
      simp [evenTerm, hi, hp]
    · have hp : (symplecticPartner i).1 % 2 = 0 := by
        dsimp [symplecticPartner]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi)]; omega
      simp [evenTerm, hi, hp, symplecticPartner_involutive, mul_comm]
  have hsum_eq : ∑ i : Fin (2 * k), x i * x (symplecticPartner i) =
      (∑ i : Fin (2 * k), evenTerm i) +
        (∑ i : Fin (2 * k), evenTerm (symplecticPartnerEquiv k i)) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ (hpair i).symm
  rw [hsum_eq, (symplecticPartnerEquiv k).sum_comp evenTerm]; exact CharTwo.add_self_eq_zero _

/-- `symplecticFormF2 k` is nondegenerate. -/
theorem nondegenerate_symplecticFormF2 (k : ℕ) : (symplecticFormF2 k).Nondegenerate := by
  have hsep : (symplecticFormF2 k).SeparatingLeft := fun x hx ↦ funext fun i ↦ by
    have hi := hx (Pi.single (symplecticPartner i) 1)
    rw [symplecticFormF2_apply, Finset.sum_eq_single i] at hi
    · simpa using hi
    · intro j _ hji; simp only [Pi.single_apply]; split_ifs with h
      · exact absurd ((symplecticPartnerEquiv k).injective h) hji
      · exact mul_zero _
    · intro hi_mem; exact absurd (Finset.mem_univ i) hi_mem
  exact ⟨hsep, fun y hy ↦ hsep y fun x ↦ (isAlt_symplecticFormF2 k).isRefl x y (hy x)⟩

/-- The set of symplectic transvections `τ_{v, 1}` (`v ≠ 0`) inside `B.isometryGroup` over
`ZMod 2`. -/
@[expose] def symplecticTransvectionSet {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {B : LinearMap.BilinForm (ZMod 2) V} (hB : B.IsAlt) : Set B.isometryGroup :=
  {g | ∃ v : V, v ≠ 0 ∧ (g : V ≃ₗ[ZMod 2] V) = hB.symplecticTransvection v 1}

/-- Membership characterization for `symplecticTransvectionSet`. -/
@[simp, grind =] theorem mem_symplecticTransvectionSet_iff {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] {B : LinearMap.BilinForm (ZMod 2) V} (hB : B.IsAlt)
    (g : B.isometryGroup) :
    g ∈ symplecticTransvectionSet hB ↔
      ∃ v : V, v ≠ 0 ∧ (g : V ≃ₗ[ZMod 2] V) = hB.symplecticTransvection v 1 := Iff.rfl

/-- Bundled symplectic transvection `τ_{v, 1}` as an element of `B.isometryGroup`. -/
@[expose] def symplecticTransvectionElem {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {B : LinearMap.BilinForm (ZMod 2) V} (hB : B.IsAlt) (v : V) : B.isometryGroup :=
  ⟨hB.symplecticTransvection v 1,
    LinearMap.BilinForm.symplecticTransvection_mem_isometryGroup hB v 1⟩

/-- Underlying linear equivalence of `symplecticTransvectionElem`. -/
@[simp, grind =] theorem coe_symplecticTransvectionElem {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] {B : LinearMap.BilinForm (ZMod 2) V} (hB : B.IsAlt) (v : V) :
    ((symplecticTransvectionElem hB v : B.isometryGroup) : V ≃ₗ[ZMod 2] V) =
      hB.symplecticTransvection v 1 := rfl

theorem symplecticTransvectionElem_mem {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {B : LinearMap.BilinForm (ZMod 2) V} (hB : B.IsAlt) {v : V} (hv : v ≠ 0) :
    symplecticTransvectionElem hB v ∈ symplecticTransvectionSet hB := ⟨v, hv, rfl⟩

/-- Over `ZMod 2`, vectors yield equal symplectic transvections if and only if they are equal. -/
theorem symplecticTransvection_eq_iff {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {B : LinearMap.BilinForm (ZMod 2) V} (hB : B.IsAlt) (hnd : B.Nondegenerate) (v u : V) :
    hB.symplecticTransvection v 1 = hB.symplecticTransvection u 1 ↔ v = u := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩; by_cases hu : u = 0
  · subst hu; by_contra hv
    obtain ⟨x, hx⟩ : ∃ x, B v x ≠ 0 := by by_contra! hall; exact hv (hnd.1 v hall)
    have happ := DFunLike.congr_fun h x
    simp only [LinearMap.BilinForm.symplecticTransvection_apply, one_mul, map_zero,
      LinearMap.zero_apply, zero_smul, add_zero] at happ
    exact hv ((smul_eq_zero.mp (add_eq_left.mp happ)).resolve_left hx)
  · obtain ⟨x, hx⟩ : ∃ x, B u x ≠ 0 := by by_contra! hall; exact hu (hnd.1 u hall)
    have happ := DFunLike.congr_fun h x
    simp only [LinearMap.BilinForm.symplecticTransvection_apply, one_mul,
      zmod2_eq_one_of_ne_zero hx, one_smul, add_right_inj] at happ
    rcases zmod2_eq_zero_or_one (B v x) with h0 | h1
    · rw [h0, zero_smul] at happ; exact absurd happ.symm hu
    · rwa [h1, one_smul] at happ

/-- Two symplectic transvections `τ_{v, 1}` and `τ_{u, 1}` over `ZMod 2` commute if and only if
`B v u = 0`. -/
theorem commute_symplecticTransvection_iff {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {B : LinearMap.BilinForm (ZMod 2) V} (hB : B.IsAlt) (hnd : B.Nondegenerate) (v u : V) :
    Commute (hB.symplecticTransvection v 1) (hB.symplecticTransvection u 1) ↔ B v u = 0 := by
  have huv_symm : B u v = B v u :=
    by have hneg := hB.neg_eq v u; rwa [CharTwo.neg_eq, eq_comm] at hneg
  have hdiff (x : V) : (hB.symplecticTransvection v 1 * hB.symplecticTransvection u 1) x -
        (hB.symplecticTransvection u 1 * hB.symplecticTransvection v 1) x =
      (B v u) • ((B u x) • v - (B v x) • u) := by
    simp only [mul_apply_eq_comp, LinearMap.BilinForm.symplecticTransvection_apply,
      one_mul, map_add, map_smul, huv_symm]; module
  refine ⟨fun hcomm ↦ ?_, fun hvu0 ↦ LinearEquiv.ext fun x ↦ ?_⟩
  · by_contra hvu
    have hu0 : u ≠ 0 := by rintro rfl; simp at hvu
    have hv0 : v ≠ 0 := by rintro rfl; simp at hvu
    have hvu_ne : v ≠ u := by rintro rfl; exact hvu (hB.self_eq_zero v)
    obtain ⟨x, hx⟩ : ∃ x, B u x ≠ 0 := by by_contra! hall; exact hu0 (hnd.1 u hall)
    have h0 := hdiff x
    rw [DFunLike.congr_fun hcomm.eq x, sub_self, zmod2_eq_one_of_ne_zero hvu, one_smul,
      zmod2_eq_one_of_ne_zero hx, one_smul] at h0
    rcases zmod2_eq_zero_or_one (B v x) with hvx0 | hvx1
    · rw [hvx0, zero_smul, sub_zero] at h0; exact hv0 h0.symm
    · rw [hvx1, one_smul] at h0; exact hvu_ne (sub_eq_zero.mp h0.symm)
  · have h := hdiff x; rwa [hvu0, zero_smul, sub_eq_zero] at h

private lemma orderOf_symplecticTransvection_eq_two {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] {B : LinearMap.BilinForm (ZMod 2) V} (hB : B.IsAlt)
    (hnd : B.Nondegenerate) {v : V} (hv : v ≠ 0) :
    orderOf (symplecticTransvectionElem hB v) = 2 := by
  have hsq : symplecticTransvectionElem hB v ^ 2 = 1 := by
    ext1; rw [sq, Subgroup.coe_mul, symplecticTransvectionElem,
      LinearMap.BilinForm.symplecticTransvection_mul, show (1 + 1 : ZMod 2) = 0 by decide,
      LinearMap.BilinForm.symplecticTransvection_zero_right]; rfl
  have hne1 : symplecticTransvectionElem hB v ≠ 1 := fun h1 ↦ by
    obtain ⟨x, hx⟩ : ∃ x, B v x ≠ 0 := by by_contra! hall; exact hv (hnd.1 v hall)
    have happ := DFunLike.congr_fun (congrArg Subtype.val h1) x
    simp only [symplecticTransvectionElem, LinearMap.BilinForm.symplecticTransvection_apply,
      one_mul, OneMemClass.coe_one, FunLike.coe_one_eq_id, id_eq] at happ
    exact hv ((smul_eq_zero.mp (add_eq_left.mp happ)).resolve_left hx)
  refine (orderOf_eq_iff (by decide)).mpr ⟨hsq, fun m hm0 hm2 ↦ ?_⟩
  obtain rfl : m = 1 := by omega
  simpa using hne1

private lemma orderOf_symplecticTransvection_mul_le_three {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] {B : LinearMap.BilinForm (ZMod 2) V} (hB : B.IsAlt)
    (hnd : B.Nondegenerate) (v u : V) :
    0 < orderOf (symplecticTransvectionElem hB v * symplecticTransvectionElem hB u) ∧
      orderOf (symplecticTransvectionElem hB v * symplecticTransvectionElem hB u) ≤ 3 := by
  have of_pow : ∀ (k : ℕ), 0 < k → k ≤ 3 →
      (symplecticTransvectionElem hB v * symplecticTransvectionElem hB u) ^ k = 1 →
      0 < orderOf (symplecticTransvectionElem hB v * symplecticTransvectionElem hB u) ∧
        orderOf (symplecticTransvectionElem hB v * symplecticTransvectionElem hB u) ≤ 3 :=
    fun k hk0 hk3 hpow ↦ let hd := orderOf_dvd_iff_pow_eq_one.mpr hpow
      ⟨Nat.pos_of_dvd_of_pos hd hk0, (Nat.le_of_dvd hk0 hd).trans hk3⟩
  by_cases hvu : B v u = 0
  · have hcomm : Commute (symplecticTransvectionElem hB v) (symplecticTransvectionElem hB u) :=
      Subtype.ext ((commute_symplecticTransvection_iff hB hnd v u).mpr hvu)
    have hsq (w : V) : symplecticTransvectionElem hB w * symplecticTransvectionElem hB w = 1 :=
      Subtype.ext (by simp [symplecticTransvectionElem, show (1 + 1 : ZMod 2) = 0 by decide])
    exact of_pow 2 (by decide) (by decide) (by rw [hcomm.mul_pow 2, sq, sq, hsq v, hsq u, mul_one])
  · have hvu1 : B v u = 1 := zmod2_eq_one_of_ne_zero hvu
    have huv1 : B u v = 1 := by
      have hneg := hB.neg_eq v u; rw [CharTwo.neg_eq, hvu1] at hneg; exact hneg.symm
    have h2 (a : ZMod 2) (w : V) : (a + a) • w = 0 := by rw [CharTwo.add_self_eq_zero, zero_smul]
    refine of_pow 3 (by decide) (by decide) ?_
    ext1; rw [pow_succ, pow_two]; refine LinearEquiv.ext fun x ↦ ?_
    let T := hB.symplecticTransvection v 1 * hB.symplecticTransvection u 1; change T (T (T x)) = x
    have hT (y : V) : T y = y + (B u y) • u + (B v y + B u y) • v := by
      simp only [T, mul_apply_eq_comp, LinearMap.BilinForm.symplecticTransvection_apply,
        one_mul, map_add, map_smul, hvu1, mul_one]; module
    have hTu : T u = u + v := by rw [hT u, hB.self_eq_zero u, hvu1]; simp
    have hTv : T v = u := by
      rw [hT v, huv1, hB.self_eq_zero v]
      calc v + (1 : ZMod 2) • u + ((0 : ZMod 2) + 1) • v = u + (1 + 1 : ZMod 2) • v := by module
        _ = u := by rw [h2, add_zero]
    have hT2 : T (T x) = x + (B v x + B u x) • u + B v x • v := by
      rw [hT x, map_add, map_add, map_smul, map_smul, hT x, hTu, hTv]
      calc x + B u x • u + (B v x + B u x) • v + B u x • (u + v) + (B v x + B u x) • u
          = x + (B u x + B u x) • u + (B v x + B u x) • u + B v x • v +
              (B u x + B u x) • v := by module
        _ = x + (B v x + B u x) • u + B v x • v := by rw [h2, h2, add_zero, add_zero]
    rw [hT2, map_add, map_add, map_smul, map_smul, hT x, hTu, hTv]
    calc x + B u x • u + (B v x + B u x) • v + (B v x + B u x) • (u + v) + B v x • u
        = x + (B u x + B u x) • u + (B v x + B v x) • u +
            ((B v x + B u x) + (B v x + B u x)) • v := by module
      _ = x := by rw [h2, h2, h2, add_zero, add_zero, add_zero]

/-- Every finite-dimensional nondegenerate alternating space `(V, B)` over `ZMod 2` with
`2 ≤ Module.finrank (ZMod 2) V` yields a 3-transposition group `(B.isometryGroup, D)` where `D`
is the set of symplectic transvections `τ_{v, 1}` (`v ≠ 0`). -/
theorem isThreeTranspositionGroup_symplectic {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] {B : LinearMap.BilinForm (ZMod 2) V}
    (hB : B.IsAlt) (hnd : B.Nondegenerate) (_hdim : 2 ≤ Module.finrank (ZMod 2) V) :
    IsThreeTranspositionGroup B.isometryGroup (symplecticTransvectionSet hB) := by
  refine ⟨le_rfl, ?_, ?_, ?_, ?_⟩
  · rintro d ⟨v, hv, hd⟩
    rw [show d = symplecticTransvectionElem hB v from Subtype.ext hd]
    exact orderOf_symplecticTransvection_eq_two hB hnd hv
  · rintro g d ⟨v, hv, hd⟩
    refine ⟨(g : V ≃ₗ[ZMod 2] V) v,
      fun h0 ↦ hv ((g : V ≃ₗ[ZMod 2] V).injective (h0.trans (map_zero _).symm)), ?_⟩
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, hd]
    exact LinearMap.BilinForm.mul_symplecticTransvection_inv_of_mem_isometryGroup hB g.2 v 1
  · rw [eq_top_iff]; intro g _
    have hgen : (g : V ≃ₗ[ZMod 2] V) ∈ hB.transvectionSubgroup := by
      rw [LinearMap.BilinForm.transvectionSubgroup_eq_isometryGroup hB hnd]; exact g.2
    rw [LinearMap.BilinForm.transvectionSubgroup_def] at hgen; refine Subgroup.closure_induction
      (p := fun x _ ↦ ∀ g' : B.isometryGroup, (g' : V ≃ₗ[ZMod 2] V) = x →
        g' ∈ Subgroup.closure (symplecticTransvectionSet hB)) ?_ ?_ ?_ ?_ hgen g rfl
    · rintro _ ⟨v, c, rfl⟩ g' hg'
      rcases zmod2_eq_zero_or_one c with rfl | rfl
      · rw [show g' = 1 by ext1; simp [hg']]; exact one_mem _
      · by_cases hv : v = 0
        · subst hv; rw [show g' = 1 by ext1; simp [hg']]; exact one_mem _
        · rw [show g' = symplecticTransvectionElem hB v from Subtype.ext hg']
          exact Subgroup.subset_closure (symplecticTransvectionElem_mem hB hv)
    · intro g' hg'; rw [show g' = 1 from Subtype.ext hg']; exact one_mem _
    · intro x y hx hy ihx ihy g' hg'
      have hx' := LinearMap.BilinForm.transvectionSubgroup_le_isometryGroup hB hx
      have hy' := LinearMap.BilinForm.transvectionSubgroup_le_isometryGroup hB hy
      rw [show g' = ⟨x, hx'⟩ * ⟨y, hy'⟩ from Subtype.ext hg']
      exact mul_mem (ihx ⟨x, hx'⟩ rfl) (ihy ⟨y, hy'⟩ rfl)
    · intro x hx ihx g' hg'
      have hx' := LinearMap.BilinForm.transvectionSubgroup_le_isometryGroup hB hx
      rw [show g' = ⟨x, hx'⟩⁻¹ from Subtype.ext hg']; exact inv_mem (ihx ⟨x, hx'⟩ rfl)
  · rintro d₁ ⟨v, _, hd₁⟩ d₂ ⟨u, _, hd₂⟩
    rw [show d₁ = symplecticTransvectionElem hB v from Subtype.ext hd₁,
      show d₂ = symplecticTransvectionElem hB u from Subtype.ext hd₂]
    exact orderOf_symplecticTransvection_mul_le_three hB hnd v u

private lemma symplecticChain_pair {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {B : LinearMap.BilinForm (ZMod 2) V} (hB : B.IsAlt) (hnd : B.Nondegenerate) {m : ℕ}
    {c : Fin m → B.isometryGroup} (hc : IsTranspositionChain (symplecticTransvectionSet hB) c) :
    ∃ v : Fin m → V, (∀ i, v i ≠ 0) ∧
      (∀ i, (c i : V ≃ₗ[ZMod 2] V) = hB.symplecticTransvection (v i) 1) ∧
      (∀ i j : Fin m, i ≠ j → (B (v i) (v j) = 0 ↔ i.1 + 1 ≠ j.1 ∧ j.1 + 1 ≠ i.1)) := by
  choose v hv_ne hv_eq using fun i : Fin m ↦ hc.1 i; refine ⟨v, hv_ne, hv_eq, fun i j hij ↦ ?_⟩
  rw [← commute_symplecticTransvection_iff hB hnd, ← hv_eq i, ← hv_eq j, ← subgroup_commute_iff _]
  exact hc.2.2 i j hij

private lemma linearIndependent_of_bilinPair {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (B : LinearMap.BilinForm (ZMod 2) V) {m : ℕ} (w : Fin (m + 1) → V)
    (hw_pair : ∀ i j : Fin (m + 1), i ≠ j → (B (w i) (w j) = 0 ↔ i.1 + 1 ≠ j.1 ∧ j.1 + 1 ≠ i.1)) :
    LinearIndependent (ZMod 2) (fun i : Fin m ↦ w i.castSucc) :=
  linearIndependent_of_bilinChain B w
    (fun i j hij ↦ (hw_pair i j (Fin.ne_of_val_ne (by omega))).mpr ⟨by omega, by omega⟩)
    (fun i h0 ↦ by
      have hbad := (hw_pair i.castSucc i.succ (Fin.ne_of_val_ne (by simp))).mp h0
      simp only [Fin.val_castSucc, Fin.val_succ] at hbad; exact hbad.1 rfl)

/-- **Lemma 4 (`main`)** for symplectic spaces over `ZMod 2`: any linearly independent chain
`v : Fin m → V` can be extended to match any longer chain `c : Fin n → B.isometryGroup` (`m < n`)
via Witt's extension theorem. -/
theorem exists_extend_symplecticChain {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [FiniteDimensional (ZMod 2) V] {B : LinearMap.BilinForm (ZMod 2) V}
    (hB : B.IsAlt) (hnd : B.Nondegenerate) {m n : ℕ} (hmn : m < n)
    (v : Fin m → V) (hv_li : LinearIndependent (ZMod 2) v)
    (hv_chain : IsTranspositionChain (symplecticTransvectionSet hB)
      (fun i ↦ symplecticTransvectionElem hB (v i))) {c : Fin n → B.isometryGroup}
    (hc : IsTranspositionChain (symplecticTransvectionSet hB) c) : ∃ v_ext : Fin n → V,
      (∀ i : Fin m, v_ext ⟨i.1, Nat.lt_trans i.2 hmn⟩ = v i) ∧ (∀ j : Fin n, v_ext j ≠ 0) ∧
      IsTranspositionChain (symplecticTransvectionSet hB)
        (fun j ↦ symplecticTransvectionElem hB (v_ext j)) := by
  obtain ⟨w, hw_ne, hw_eq, hw_pair⟩ := symplecticChain_pair hB hnd hc
  have hv_pair : ∀ i j : Fin m, i ≠ j →
      (B (v i) (v j) = 0 ↔ i.1 + 1 ≠ j.1 ∧ j.1 + 1 ≠ i.1) := fun i j hij ↦ by
    rw [← commute_symplecticTransvection_iff hB hnd]
    exact (subgroup_commute_iff _ (symplecticTransvectionElem hB (v i))
      (symplecticTransvectionElem hB (v j))).symm.trans (hv_chain.2.2 i j hij)
  let idx (i : Fin m) : Fin n := ⟨i.1, Nat.lt_trans i.2 hmn⟩
  have hw_li : LinearIndependent (ZMod 2) (fun i : Fin m ↦ w (idx i)) :=
    linearIndependent_of_bilinPair B
      (fun i : Fin (m + 1) ↦ w ⟨i.1, Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp i.2) hmn⟩)
      fun i j hij ↦ hw_pair _ _ (fun h ↦ hij (Fin.ext (Fin.mk.inj h)))
  have hiso_pts : ∀ i j : Fin m, B (w (idx i)) (w (idx j)) = B (v i) (v j) := by
    intro i j; rcases eq_or_ne i j with rfl | hij
    · rw [hB.self_eq_zero, hB.self_eq_zero]
    · have hij' : idx i ≠ idx j := fun h ↦ hij (Fin.ext (Fin.mk.inj h))
      by_cases hadj : i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
      · have hw1 : B (w (idx i)) (w (idx j)) = 1 := zmod2_eq_one_of_ne_zero fun h0 ↦ by
          have := (hw_pair _ _ hij').mp h0; dsimp [idx] at this; omega
        have hv1 : B (v i) (v j) = 1 := zmod2_eq_one_of_ne_zero fun h0 ↦ by
          have := (hv_pair i j hij).mp h0; omega
        rw [hw1, hv1]
      · rw [(hw_pair _ _ hij').mpr (by dsimp [idx]; omega), (hv_pair i j hij).mpr (by omega)]
  let f := spanBasisConstr hv_li (fun i ↦ w (idx i)); let b := Module.Basis.span hv_li
  have hf_iso : ∀ x y : Submodule.span (ZMod 2) (Set.range v), B (f x) (f y) = B x y := by
    intro x y; rw [← b.sum_repr x, ← b.sum_repr y]
    simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, map_sum, LinearMap.sum_apply,
      map_smul, LinearMap.smul_apply, smul_eq_mul, f, b, spanBasisConstr_basis hv_li,
      basis_span_val hv_li, hiso_pts]
  obtain ⟨Φ, hΦ⟩ :=
    hB.exists_isometryGroup_extend hnd f (spanBasisConstr_injective hv_li hw_li) hf_iso
  let ψ : V ≃ₗ[ZMod 2] V := (Φ⁻¹ : B.isometryGroup)
  have hconj_val : ∀ j : Fin n,
      ((symplecticTransvectionElem hB (ψ (w j)) : B.isometryGroup) : V ≃ₗ[ZMod 2] V) =
        ((Φ⁻¹ * c j * (Φ⁻¹)⁻¹ : B.isometryGroup) : V ≃ₗ[ZMod 2] V) := fun j ↦ by
    change hB.symplecticTransvection (ψ (w j)) 1 = ψ * (c j : V ≃ₗ[ZMod 2] V) * (ψ⁻¹)
    rw [hw_eq j,
      LinearMap.BilinForm.mul_symplecticTransvection_inv_of_mem_isometryGroup hB Φ⁻¹.2 (w j) 1]
  refine ⟨fun j ↦ ψ (w j), fun i ↦ ?_,
    fun j h0 ↦ hw_ne j (ψ.injective (h0.trans (map_zero _).symm)), ?_⟩
  · have hΦi : (Φ : V ≃ₗ[ZMod 2] V) (v i) = w (idx i) := by
      have h1 := hΦ (b i); rwa [basis_span_val hv_li, spanBasisConstr_basis hv_li] at h1
    exact ((Φ : V ≃ₗ[ZMod 2] V).symm_apply_eq).mpr hΦi.symm
  · rw [show (fun j ↦ symplecticTransvectionElem hB (ψ (w j))) = fun j ↦ Φ⁻¹ * c j * (Φ⁻¹)⁻¹
      from funext fun j ↦ Subtype.ext (hconj_val j)]
    exact (isTranspositionChain_conj_iff (fun g d hd ↦ by
        rcases hd with ⟨u, hu, hd⟩
        refine ⟨g.1 u, fun h0 ↦ hu (g.1.injective (h0.trans (map_zero _).symm)), ?_⟩
        simp only [Subgroup.coe_mul, Subgroup.coe_inv, hd]
        exact LinearMap.BilinForm.mul_symplecticTransvection_inv_of_mem_isometryGroup hB g.2 u 1)
      Φ⁻¹ c).mpr hc

private def symplecticChainVec {k : ℕ} (hk : 2 ≤ k) (m : Fin (2 * k + 1)) :
    Fin (2 * k) → ZMod 2 := if hm : m.1 < 2 * k then
    if m.1 % 2 = 0 then if m.1 = 0 then Pi.single ⟨0, by omega⟩ 1
      else Pi.single ⟨m.1 - 2, by omega⟩ 1 + Pi.single ⟨m.1, hm⟩ 1 else Pi.single ⟨m.1, hm⟩ 1
  else Pi.single ⟨2 * k - 2, by omega⟩ 1

private lemma symplecticChainVec_apply {k : ℕ} (hk : 2 ≤ k) (m : Fin (2 * k + 1))
    (q : Fin (2 * k)) : symplecticChainVec hk m q = if m.1 < 2 * k then if m.1 % 2 = 0 then
          if m.1 = 0 then if q.1 = 0 then 1 else 0
          else (if q.1 = m.1 - 2 then 1 else 0) + (if q.1 = m.1 then 1 else 0)
        else if q.1 = m.1 then 1 else 0 else if q.1 = 2 * k - 2 then 1 else 0 := by
  dsimp [symplecticChainVec]
  split_ifs <;> simp only [Pi.add_apply, Pi.single_apply, Fin.ext_iff] <;> split_ifs <;> rfl

private lemma symplecticChainVec_ne_zero {k : ℕ} (hk : 2 ≤ k) (m : Fin (2 * k + 1)) :
    symplecticChainVec hk m ≠ 0 := by
  intro h; have hmlt := m.isLt
  have h0 := congrFun h (if hm : m.1 < 2 * k then ⟨m.1, hm⟩ else ⟨2 * k - 2, by omega⟩)
  rw [symplecticChainVec_apply, Pi.zero_apply] at h0
  split_ifs at h0 <;> first | contradiction | omega

private lemma symplecticPartner_even {k r : ℕ} (hr : r < 2 * k) (he : r % 2 = 0) :
    symplecticPartner ⟨r, hr⟩ = ⟨r + 1, by omega⟩ := Fin.ext (by simp [symplecticPartner, he])

private lemma symplecticPartner_odd {k r : ℕ} (hr : r < 2 * k) (ho : r % 2 ≠ 0) :
    symplecticPartner ⟨r, hr⟩ = ⟨r - 1, by omega⟩ := Fin.ext (by simp [symplecticPartner, ho])

private lemma symplecticFormF2_chainVec_pair {k : ℕ} (hk : 2 ≤ k) (a b : Fin (2 * k + 1))
    (hab : a ≠ b) : symplecticFormF2 k (symplecticChainVec hk a) (symplecticChainVec hk b) = 0 ↔
      a.1 + 1 ≠ b.1 ∧ b.1 + 1 ≠ a.1 := by
  have h1 : ∀ {i j : Fin (2 * k + 1)}, i.1 < j.1 →
      (symplecticFormF2 k (symplecticChainVec hk i) (symplecticChainVec hk j) = 0 ↔
        i.1 + 1 ≠ j.1) := by
    intro i j hij; have hilt := i.isLt; have hjlt := j.isLt; have hi1 : i.1 < 2 * k := by omega
    by_cases hi2 : i.1 % 2 = 0
    · by_cases hi3 : i.1 = 0
      · have hvi : symplecticChainVec hk i = Pi.single ⟨0, by omega⟩ 1 := funext fun q ↦ by
          simp only [symplecticChainVec_apply, hi3, ite_true, Pi.single_apply, Fin.ext_iff]
          split_ifs <;> first | rfl | omega
        rw [hvi, symplecticFormF2_single_left, symplecticPartner_even (by omega) (by decide),
          symplecticChainVec_apply]
        dsimp only; split_ifs <;> simp [hi3] <;> omega
      · have hvi : symplecticChainVec hk i =
            Pi.single ⟨i.1 - 2, by omega⟩ 1 + Pi.single ⟨i.1, hi1⟩ 1 := funext fun q ↦ by
          simp only [symplecticChainVec_apply, hi1, hi2, hi3, ite_true, ite_false,
            Pi.add_apply, Pi.single_apply, Fin.ext_iff]
        rw [hvi, map_add, LinearMap.add_apply, symplecticFormF2_single_left,
          symplecticFormF2_single_left, symplecticPartner_even (by omega) (by omega),
          symplecticPartner_even hi1 hi2, symplecticChainVec_apply, symplecticChainVec_apply]
        dsimp only; split_ifs <;> simp <;> omega
    · have hvi : symplecticChainVec hk i = Pi.single ⟨i.1, hi1⟩ 1 := funext fun q ↦ by
        simp only [symplecticChainVec_apply, hi1, hi2, ite_true, ite_false,
          Pi.single_apply, Fin.ext_iff]
      rw [hvi, symplecticFormF2_single_left, symplecticPartner_odd hi1 hi2,
        symplecticChainVec_apply]
      dsimp only; split_ifs <;> simp <;> omega
  rcases lt_trichotomy a.1 b.1 with hlt | heq | hgt
  · rw [h1 hlt]; constructor <;> intro <;> omega
  · exact absurd (Fin.ext heq) hab
  · have hneg :=
      (isAlt_symplecticFormF2 k).neg_eq (symplecticChainVec hk b) (symplecticChainVec hk a)
    rw [CharTwo.neg_eq, eq_comm] at hneg; rw [hneg, h1 hgt]; constructor <;> intro <;> omega

private lemma symplecticChainVec_injective {k : ℕ} (hk : 2 ≤ k) :
    Function.Injective (symplecticChainVec hk) := by
  intro a b hab; by_contra hne
  have h0 : symplecticFormF2 k (symplecticChainVec hk a) (symplecticChainVec hk b) = 0 := by
    rw [hab]; exact (isAlt_symplecticFormF2 k).self_eq_zero _
  have hidx := (symplecticFormF2_chainVec_pair hk a b hne).mp h0
  have hlt_imp : ∀ {x y : Fin (2 * k + 1)}, x.1 < y.1 → x.1 + 1 ≠ y.1 →
      symplecticChainVec hk x ≠ symplecticChainVec hk y := by
    intro x y hxy _ hxy_eq; have hxlt := x.isLt; have hylt := y.isLt
    have hq := congrFun hxy_eq (if hy2k : y.1 < 2 * k then ⟨y.1, hy2k⟩
      else if hx2k2 : x.1 = 2 * k - 2 then ⟨x.1 - 2, by omega⟩ else ⟨2 * k - 2, by omega⟩)
    rw [symplecticChainVec_apply, symplecticChainVec_apply] at hq
    split_ifs at hq <;> simp only [not_true_eq_false, add_zero, zero_add] at * <;>
      first | contradiction | omega
  rcases lt_trichotomy a.1 b.1 with hlt | heq | hgt
  · exact hlt_imp hlt hidx.1 hab
  · exact hne (Fin.ext heq)
  · exact hlt_imp hgt hidx.2 hab.symm

/-- **Proposition 2**: for $k \ge 2$, $\varphi(Sp_{2k}(2)) = 2k + 2$. -/
theorem symEmbedBound_symplecticF2 {k : ℕ} (hk : 2 ≤ k) :
    symEmbedBound (symplecticFormF2 k).isometryGroup
      (symplecticTransvectionSet (isAlt_symplecticFormF2 k)) = 2 * k + 2 := by
  have hAlt := isAlt_symplecticFormF2 k; have hnd := nondegenerate_symplecticFormF2 k
  refine symEmbedBound_eq_of_chain_bounds
    (isThreeTranspositionGroup_symplectic hAlt hnd (by simp; omega)) ?_ ?_
  · refine ⟨fun m ↦ symplecticTransvectionElem hAlt (symplecticChainVec hk m),
      fun m ↦ symplecticTransvectionElem_mem hAlt (symplecticChainVec_ne_zero hk m),
      fun a b h ↦ symplecticChainVec_injective hk
        ((symplecticTransvection_eq_iff hAlt hnd _ _).mp (congrArg Subtype.val h)),
      fun a b hab ↦ ?_⟩
    rw [subgroup_commute_iff _]; exact (commute_symplecticTransvection_iff hAlt hnd _ _).trans
      (symplecticFormF2_chainVec_pair hk a b hab)
  · intro c hc; obtain ⟨v, hv_ne, _, hv_pair⟩ := symplecticChain_pair hAlt hnd hc
    have hv_li := linearIndependent_of_bilinPair (symplecticFormF2 k)
      (fun i : Fin (2 * k + 1) ↦ v i.castSucc)
      (fun i j hij ↦ hv_pair _ _ ((Fin.castSucc_injective _).ne hij))
    have : Nonempty (Fin (2 * k)) := ⟨⟨0, by omega⟩⟩
    let b := basisOfLinearIndependentOfCardEqFinrank hv_li (by simp)
    refine hv_ne (Fin.last (2 * k + 1)) (hnd.1 _ fun y ↦ ?_)
    rw [← b.sum_repr y, map_sum]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hilt := i.isLt; rw [map_smul, smul_eq_mul, show b i = v i.castSucc.castSucc by
      simp [b], (hv_pair (Fin.last (2 * k + 1)) i.castSucc.castSucc
        (Fin.ne_of_gt (Nat.lt_succ_of_lt hilt))).mpr
        (by simp only [Fin.val_last, Fin.val_castSucc]; omega), mul_zero]

/-- **Proposition 8 (`Sp_2(2)`)**: $\varphi(Sp_2(2)) = 3$. -/
theorem symEmbedBound_symplecticF2_one : symEmbedBound (symplecticFormF2 1).isometryGroup
      (symplecticTransvectionSet (isAlt_symplecticFormF2 1)) = 3 := by
  have hAlt := isAlt_symplecticFormF2 1; have hnd := nondegenerate_symplecticFormF2 1
  have hnc01 : ¬ Commute (symplecticTransvectionElem hAlt ![1, 0])
      (symplecticTransvectionElem hAlt ![0, 1]) := fun hc ↦ by
    have h0 := (commute_symplecticTransvection_iff hAlt hnd ![1, 0] ![0, 1]).mp
      (congrArg Subtype.val hc.eq)
    revert h0; decide
  refine symEmbedBound_eq_of_chain_bounds
    (isThreeTranspositionGroup_symplectic hAlt hnd (by simp)) ?_ ?_
  · refine ⟨![symplecticTransvectionElem hAlt ![1, 0], symplecticTransvectionElem hAlt ![0, 1]],
      fun i ↦ by fin_cases i <;> exact symplecticTransvectionElem_mem hAlt (by decide),
      fun i j h ↦ by
        fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] at h ⊢
        · have h01' : symplecticTransvectionElem hAlt ![1, 0] =
              symplecticTransvectionElem hAlt ![0, 1] := h
          exact absurd (h01' ▸ Commute.refl _) hnc01
        · have h01' : symplecticTransvectionElem hAlt ![1, 0] =
              symplecticTransvectionElem hAlt ![0, 1] := h.symm
          exact absurd (h01' ▸ Commute.refl _) hnc01, fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] at hij ⊢
        · exact absurd rfl hij
        · exact ⟨fun hc ↦ absurd hc hnc01, fun hne ↦ absurd rfl hne.1⟩
        · exact ⟨fun hc ↦ absurd hc.symm hnc01, fun hne ↦ absurd rfl hne.2⟩
        · exact absurd rfl hij⟩
  · intro c hc; choose v hv_ne hv_eq using fun i : Fin 3 ↦ hc.1 i
    have h02 : symplecticFormF2 1 (v 0) (v 2) = 0 := by
      rw [← commute_symplecticTransvection_iff hAlt hnd, ← hv_eq 0, ← hv_eq 2]
      exact congrArg Subtype.val ((hc.2.2 0 2 (by decide)).mpr (by decide))
    have hne02 : v 0 ≠ v 2 := fun heq ↦ absurd
      (hc.2.1 (Subtype.ext ((hv_eq 0).trans (heq ▸ (hv_eq 2).symm)))) (by decide)
    exact (by decide : ∀ x y : Fin 2 → ZMod 2, x ≠ 0 → y ≠ 0 → x ≠ y →
      symplecticFormF2 1 x y ≠ 0) (v 0) (v 2) (hv_ne 0) (hv_ne 2) hne02 h02

end SymplecticHelpers

end Papers.arxiv_2203_10801
