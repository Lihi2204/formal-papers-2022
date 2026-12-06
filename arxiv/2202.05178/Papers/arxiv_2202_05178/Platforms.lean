module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Battarbee, Delaram Kahrobaei,
   Siamak F. Shahandashti, "Semidirect Product Key Exchange: the State of Play",
   arXiv:2202.05178v1, https://arxiv.org/abs/2202.05178v1. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_05178.Semidirect
public import Mathlib.Algebra.Group.Submonoid.Membership
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.Algebra.Tropical.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import CslibFrontier.Foundations.Data.BitString.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Schreier
import Mathlib.Tactic.NormNum

/-!
# Proposed Platforms for Semidirect Product Key Exchange

This module formalizes Section 2 and Section 3.1 of
*Semidirect Product Key Exchange: the State of Play*
(`arXiv:2202.05178v1`, `main.tex:88-119`, `125`):

- **Section 2.1 (`main.tex:91-96`)**: Matrices over group rings, specifically
  `M_3(ℤ_7[A_5])` (`HabeebPlatform`, `habeeb_groupRing_finrank`), conjugation automorphisms
  (`conjAut`, `conjAlgAut`), closed-form exchange values `H⁻ᵐ(HM)ᵐ` and shared key
  `H⁻⁽ᵐ⁺ⁿ⁾(HM)ᵐ⁺ⁿ` (`conjugation_sdpke_closed_form`, `conjugation_sdpke_shared_key`),
  commuting-matrix degeneracy (`conjugation_commute_degenerate`), and MR over `GL(r, K)`
  (`mr_gl_correct`).
- **Section 2.2 (`main.tex:98-100`)**: Finite `p`-groups are nilpotent
  (`finite_pGroup_isNilpotent`), free nilpotent `p`-group platforms
  `F_r / (F_r^{p²} · γ_c(F_r))` (`FreeNilpotentPGroup`), nilpotency class bound
  (`freeNilpotentPGroup_isNilpotent`, `freeNilpotentPGroup_nilpotencyClass_le`), exponent `p²`
  (`freeNilpotentPGroup_pow_eq_one`), `p`-group property (`freeNilpotentPGroup_isPGroup`),
  finiteness for `p ≥ 1` (`freeNilpotentPGroup_finite`), and existence of an element of order `p²`
  (`freeNilpotentPGroup_exists_orderOf_sq`).
- **Section 2.3 & Section 3.1 (`main.tex:104-110`, `125`)**: Tropical matrix algebras over
  `MinTropical (WithTop ℝ)` (`TropicalMatrix`), adjoint multiplication `a ⋆ b = a ⊕ b ⊕ (a ⊗ b)`
  (`adjointMul`), associativity (`adjointMul_assoc`), distributivity in additively idempotent
  semirings (`adjointMul_add_left`, `adjointMul_add_right`) contrasted with `ℝ`
  (`adjointMul_not_distrib_real`), the tropical adjoint semidirect product (`tropicalAdjointAction`,
  `tropical_adjoint_sdpke_agreement`), and Rudy-Monico monotonicity of the exchange sequence
  (`tropicalExchangeSeq_antitone`).
- **Section 2.4 (`main.tex:111-116`)**: Matrix Action Key Exchange (MAKE) additive endomorphism
  `M ↦ H₁ M H₂`, acting subsemigroup `S = {(H₁ⁱ, H₂ⁱ) : i ∈ ℕ}` (`makeActingSemigroup`,
  `makeRightAction`), semidirect product power formula
  `(∑_{i=0}^{k} H₁ⁱ M H₂ⁱ, (H₁^{k+1}, H₂^{k+1}))` (`make_sdpke_eq`, `make_semidirect_pow`),
  and key agreement (`make_key_agreement`).
- **Section 2.5 (`main.tex:117-119`)**: Matrices Over Bit Strings (MOBS) bitwise OR/AND semiring
  (`BitStringSemiring`), permutation automorphisms (`bitStringPermEquiv`, `mobsPermAut`), and
  order preservation (`mobsPermAut_orderOf`).
-/

public section

namespace Papers.arxiv_2202_05178

/-! ### Section 2.1: Matrices over Group Rings and `GL(r, K)` (`main.tex:91-96`) -/

/-- The platform semigroup `M_3(ℤ_7[A_5])` proposed in Habeeb et al. (`main.tex:92`). -/
abbrev HabeebPlatform : Type :=
  Matrix (Fin 3) (Fin 3) (MonoidAlgebra (ZMod 7) (alternatingGroup (Fin 5)))

/-- The group ring `ℤ_7[A_5]` is a `60`-dimensional algebra over `ℤ_7` (`main.tex:94`). -/
theorem habeeb_groupRing_finrank :
    have : Fact (Nat.Prime 7) := ⟨by decide⟩
    Module.finrank (ZMod 7) (MonoidAlgebra (ZMod 7) (alternatingGroup (Fin 5))) = 60 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  rw [Module.finrank_eq_card_basis (MonoidAlgebra.basis (alternatingGroup (Fin 5)) (ZMod 7)),
    card_alternatingGroup]
  decide

/-- Inner conjugation automorphism `X ↦ H⁻¹ * X * H` by a unit `H : Aˣ` of any monoid `A`
(`main.tex:92-94`). -/
def conjAut {A : Type*} [Monoid A] (H : Aˣ) : MulAut A where
  toFun X := (H⁻¹ : Aˣ).val * X * H.val
  invFun X := H.val * X * (H⁻¹ : Aˣ).val
  left_inv X := by
    simp [mul_assoc]
  right_inv X := by
    simp [mul_assoc]
  map_mul' X Y := by
    simp [mul_assoc]

/-- Evaluation of `conjAut H` on `X`: `H⁻¹ * X * H`. -/
@[simp]
theorem conjAut_apply {A : Type*} [Monoid A] (H : Aˣ) (X : A) :
    conjAut H X = (H⁻¹ : Aˣ).val * X * H.val := by
  rfl

/-- Algebra-automorphism lift of conjugation `X ↦ H⁻¹ * X * H` on an `R`-algebra `A`
(`main.tex:92-96`, `143`). -/
def conjAlgAut {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] (H : Aˣ) :
    A ≃ₐ[R] A where
  toFun X := (H⁻¹ : Aˣ).val * X * H.val
  invFun X := H.val * X * (H⁻¹ : Aˣ).val
  left_inv X := by simp [mul_assoc]
  right_inv X := by simp [mul_assoc]
  map_mul' X Y := by simp [mul_assoc]
  map_add' X Y := by rw [mul_add, add_mul]
  commutes' r := by
    rw [mul_assoc, Algebra.commutes, ← mul_assoc, Units.inv_mul, one_mul]

/-- Evaluation of `conjAlgAut H` on `X`: `H⁻¹ * X * H`. -/
@[simp]
theorem conjAlgAut_apply {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (H : Aˣ) (X : A) :
    conjAlgAut (R := R) H X = (H⁻¹ : Aˣ).val * X * H.val := by
  rfl

/-- Closed form for SDPKE exchange values under conjugation `φ(X) = H⁻¹ X H` (`main.tex:94`):
`sdpkePower M (conjAut H) m = H⁻ᵐ * (H * M)ᵐ`. -/
theorem conjugation_sdpke_closed_form {A : Type*} [Monoid A] (H : Aˣ) (M : A) (m : ℕ) :
    sdpkePower M (conjAut H).toMonoidHom m =
      ((H⁻¹ : Aˣ).val) ^ m * (H.val * M) ^ m := by
  induction m with
  | zero => simp
  | succ k ih =>
    calc
      sdpkePower M (conjAut H).toMonoidHom (k + 1)
          = (conjAut H) (sdpkePower M (conjAut H).toMonoidHom k) * M := sdpkePower_succ M _ k
      _ = (H⁻¹ : Aˣ).val * (((H⁻¹ : Aˣ).val) ^ k * (H.val * M) ^ k) * H.val * M := by
            rw [ih, conjAut_apply]
      _ = ((H⁻¹ : Aˣ).val * ((H⁻¹ : Aˣ).val) ^ k) * ((H.val * M) ^ k * (H.val * M)) := by
            simp only [mul_assoc]
      _ = ((H⁻¹ : Aˣ).val) ^ (k + 1) * (H.val * M) ^ (k + 1) := by
            rw [← pow_succ', ← pow_succ]

/-- Closed form for the shared secret key under conjugation (`main.tex:94`):
`K = H⁻⁽ᵐ⁺ⁿ⁾ * (H * M)ᵐ⁺ⁿ`. -/
theorem conjugation_sdpke_shared_key {A : Type*} [Monoid A] (H : Aˣ) (M : A) (m n : ℕ) :
    ((conjAut H).toMonoidHom^[m]) (sdpkePower M (conjAut H).toMonoidHom n) *
        sdpkePower M (conjAut H).toMonoidHom m =
      ((H⁻¹ : Aˣ).val) ^ (m + n) * (H.val * M) ^ (m + n) := by
  rw [sdpkePower_add, conjugation_sdpke_closed_form]

/-- If `H` and `M` commute, conjugation fixes `M`, so `A = Mᵐ`, `B = Mⁿ`, and the shared key
degenerates to `A * B = Mᵐ⁺ⁿ` (`main.tex:94`). -/
theorem conjugation_commute_degenerate {A : Type*} [Monoid A] (H : Aˣ) (M : A)
    (hcomm : Commute H.val M) (m n : ℕ) :
    sdpkePower M (conjAut H).toMonoidHom m = M ^ m ∧
      ((conjAut H).toMonoidHom^[m]) (sdpkePower M (conjAut H).toMonoidHom n) *
          sdpkePower M (conjAut H).toMonoidHom m =
        sdpkePower M (conjAut H).toMonoidHom m * sdpkePower M (conjAut H).toMonoidHom n := by
  have hpow : ∀ k : ℕ, sdpkePower M (conjAut H).toMonoidHom k = M ^ k := by
    intro k
    rw [conjugation_sdpke_closed_form, hcomm.mul_pow, ← mul_assoc, ← Units.val_pow_eq_pow_val,
      ← Units.val_pow_eq_pow_val, ← Units.val_mul, inv_pow, inv_mul_cancel, Units.val_one,
      one_mul]
  refine ⟨hpow m, ?_⟩
  rw [sdpkePower_add, hpow (m + n), hpow m, hpow n, pow_add]

/-- MR encryption/decryption correctness over the general linear group `GL(r, K)` with
conjugation by `H ∈ GL(r, K)` (`main.tex:96`). -/
theorem mr_gl_correct {K : Type*} [CommRing K] {r : ℕ}
    (H g m : Matrix.GeneralLinearGroup (Fin r) K) (n k : ℕ) :
    let φ : Matrix.GeneralLinearGroup (Fin r) K →* Matrix.GeneralLinearGroup (Fin r) K :=
      (MulAut.conj H⁻¹).toMonoidHom
    mrDecrypt g φ n (mrEncrypt g φ (mrPublicKey g φ n) k m) = m :=
  mr_decryption_correct g (MulAut.conj H⁻¹).toMonoidHom n k m

/-! ### Section 2.2: Free Nilpotent `p`-Groups (`main.tex:98-100`) -/

/-- Every finite `p`-group is nilpotent (`main.tex:99`, recalled from Mathlib). -/
theorem finite_pGroup_isNilpotent {G : Type*} [Group G] [Finite G] {p : ℕ}
    [Fact p.Prime] (h : IsPGroup p G) : Group.IsNilpotent G :=
  IsPGroup.isNilpotent h

/-- The verbal power subgroup `G^k` generated by `{g^k | g ∈ G}` (`main.tex:99`). -/
def powerSubgroup (G : Type*) [Group G] (k : ℕ) : Subgroup G :=
  Subgroup.closure { x : G | ∃ g : G, g ^ k = x }

/-- Every power `g^k` lies in `powerSubgroup G k`. -/
theorem pow_mem_powerSubgroup {G : Type*} [Group G] (k : ℕ) (g : G) :
    g ^ k ∈ powerSubgroup G k :=
  Subgroup.subset_closure ⟨g, rfl⟩

/-- `powerSubgroup G k` is a characteristic subgroup of `G`, hence normal (`main.tex:99`). -/
instance powerSubgroup_characteristic (G : Type*) [Group G] (k : ℕ) :
    (powerSubgroup G k).Characteristic := by
  refine Subgroup.characteristic_iff_map_le.mpr fun φ ↦ ?_
  rw [Subgroup.map_le_iff_le_comap, powerSubgroup, Subgroup.closure_le]
  rintro y ⟨g, rfl⟩
  change φ (g ^ k) ∈ powerSubgroup G k
  rw [map_pow]
  exact pow_mem_powerSubgroup k (φ g)

/-- The normal defining subgroup `F_r^{p²} ⊔ γ_c(F_r)` of the free nilpotent `p`-group platform
(`main.tex:99`). Here `Subgroup.lowerCentralSeries ⊤ c` is the `c`-th step of the descending
central series (`c = 1` is `[F_r, F_r]`). -/
def freeNilpotentRelator (r p c : ℕ) : Subgroup (FreeGroup (Fin r)) :=
  powerSubgroup (FreeGroup (Fin r)) (p ^ 2) ⊔
    Subgroup.lowerCentralSeries (⊤ : Subgroup (FreeGroup (Fin r))) c

instance freeNilpotentRelator_normal (r p c : ℕ) :
    (freeNilpotentRelator r p c).Normal := by
  unfold freeNilpotentRelator
  infer_instance

/-- The platform group `F_r / (F_r^{p²} · γ_c(F_r))` of Kahrobaei-Shpilrain (`main.tex:99`). -/
abbrev FreeNilpotentPGroup (r p c : ℕ) : Type :=
  FreeGroup (Fin r) ⧸ freeNilpotentRelator r p c

/-- The `c`-th lower central series term of `FreeNilpotentPGroup r p c` is trivial. -/
theorem freeNilpotentPGroup_lowerCentralSeries_eq_bot (r p c : ℕ) :
    (⊤ : Subgroup (FreeNilpotentPGroup r p c)).lowerCentralSeries c = ⊥ := by
  let q := QuotientGroup.mk' (freeNilpotentRelator r p c)
  have htop : (⊤ : Subgroup (FreeGroup (Fin r))).map q = ⊤ :=
    Subgroup.map_top_of_surjective q (QuotientGroup.mk'_surjective _)
  rw [← htop, ← Subgroup.map_lowerCentralSeries (⊤ : Subgroup (FreeGroup (Fin r))) q c]
  refine le_bot_iff.mp ?_
  calc
    ((⊤ : Subgroup (FreeGroup (Fin r))).lowerCentralSeries c).map q
        ≤ (freeNilpotentRelator r p c).map q := Subgroup.map_mono le_sup_right
    _ = ⊥ := QuotientGroup.map_mk'_self (freeNilpotentRelator r p c)

/-- `FreeNilpotentPGroup r p c` is nilpotent (`main.tex:99-100`). -/
theorem freeNilpotentPGroup_isNilpotent (r p c : ℕ) :
    Group.IsNilpotent (FreeNilpotentPGroup r p c) :=
  (Subgroup.nilpotent_iff_lowerCentralSeries (G := FreeNilpotentPGroup r p c)).mpr
    ⟨c, freeNilpotentPGroup_lowerCentralSeries_eq_bot r p c⟩

/-- `FreeNilpotentPGroup r p c` has nilpotency class at most `c` (`main.tex:100`). -/
theorem freeNilpotentPGroup_nilpotencyClass_le (r p c : ℕ) :
    Group.nilpotencyClass (FreeNilpotentPGroup r p c) ≤ c := by
  classical
  have hnil := freeNilpotentPGroup_isNilpotent r p c
  have hfind := Subgroup.least_descending_central_series_length_eq_nilpotencyClass (hG := hnil)
  rw [← hfind]
  exact Nat.find_min' _
    ⟨Subgroup.lowerCentralSeries ⊤, Subgroup.lowerCentralSeries_isDescendingCentralSeries,
      freeNilpotentPGroup_lowerCentralSeries_eq_bot r p c⟩

/-- Every element of `FreeNilpotentPGroup r p c` has `p²`-th power equal to `1` (`main.tex:99`). -/
theorem freeNilpotentPGroup_pow_eq_one (r p c : ℕ) (x : FreeNilpotentPGroup r p c) :
    x ^ (p ^ 2) = 1 := by
  rcases QuotientGroup.mk'_surjective (freeNilpotentRelator r p c) x with ⟨g, rfl⟩
  rw [← map_pow]
  have hle : powerSubgroup (FreeGroup (Fin r)) (p ^ 2) ≤ freeNilpotentRelator r p c := le_sup_left
  exact (QuotientGroup.eq_one_iff (g ^ (p ^ 2))).mpr (hle (pow_mem_powerSubgroup (p ^ 2) g))

/-- `FreeNilpotentPGroup r p c` is a `p`-group (`main.tex:99`). -/
theorem freeNilpotentPGroup_isPGroup (r p c : ℕ) :
    IsPGroup p (FreeNilpotentPGroup r p c) :=
  fun x ↦ ⟨2, freeNilpotentPGroup_pow_eq_one r p c x⟩

/-- Every finitely generated nilpotent group of positive finite exponent is finite. -/
private theorem finite_of_isNilpotent_of_fg_of_pow_eq_one (G : Type*) [Group G]
    [Group.IsNilpotent G] (hfg : Group.FG G) {k : ℕ} (hk : 0 < k)
    (hexp : ∀ g : G, g ^ k = 1) :
    Finite G := by
  have hind : Group.FG G → (∀ g : G, g ^ k = 1) → Finite G := by
    refine Group.nilpotent_center_quotient_ind
      (P := fun H _ _ ↦ Group.FG H → (∀ g : H, g ^ k = 1) → Finite H) G ?_ ?_
    · intro H _ _ _ _
      exact Finite.of_subsingleton
    · intro H _ _ ih _ hexpH
      have hq_fg : Group.FG (H ⧸ Subgroup.center H) := inferInstance
      have hq_exp : ∀ q : H ⧸ Subgroup.center H, q ^ k = 1 := by
        intro q
        refine QuotientGroup.induction_on q fun g ↦ ?_
        rw [← QuotientGroup.mk_pow, hexpH g, QuotientGroup.mk_one]
      have hq_fin : Finite (H ⧸ Subgroup.center H) := ih hq_fg hq_exp
      have hidx_ne : (Subgroup.center H).index ≠ 0 := by
        rw [Subgroup.index]
        exact Nat.card_ne_zero.mpr ⟨inferInstance, inferInstance⟩
      have : (Subgroup.center H).FiniteIndex := ⟨hidx_ne⟩
      have hZ_fg : Group.FG (Subgroup.center H) := Subgroup.fg_of_index_ne_zero (Subgroup.center H)
      let : CommGroup (Subgroup.center H) :=
        { Subgroup.toGroup (Subgroup.center H) with
          mul_comm := fun a b ↦ Subtype.ext (Subgroup.mem_center_iff.mp b.2 a.1) }
      have hZ_exp : ∀ z : Subgroup.center H, z ^ k = 1 := fun z ↦ Subtype.ext (hexpH z.1)
      have hdvd : Nat.card (Subgroup.center H) ∣ k ^ Group.rank (Subgroup.center H) :=
        card_dvd_exponent_pow_rank' (Subgroup.center H) hZ_exp
      have hZ_card_ne : Nat.card (Subgroup.center H) ≠ 0 :=
        ne_zero_of_dvd_ne_zero (pow_ne_zero _ hk.ne') hdvd
      have hH_card_ne : Nat.card H ≠ 0 := by
        rw [← Subgroup.index_mul_card (Subgroup.center H)]
        exact mul_ne_zero hidx_ne hZ_card_ne
      exact Nat.finite_of_card_ne_zero hH_card_ne
  exact hind hfg hexp

/-- For `p ≥ 1`, `FreeNilpotentPGroup r p c` is finite (`main.tex:99`). -/
theorem freeNilpotentPGroup_finite (r p c : ℕ) (hp : 0 < p) :
    Finite (FreeNilpotentPGroup r p c) := by
  have : Group.IsNilpotent (FreeNilpotentPGroup r p c) := freeNilpotentPGroup_isNilpotent r p c
  have hfg : Group.FG (FreeNilpotentPGroup r p c) := inferInstance
  exact finite_of_isNilpotent_of_fg_of_pow_eq_one (FreeNilpotentPGroup r p c)
    hfg (pow_pos hp 2) (freeNilpotentPGroup_pow_eq_one r p c)

/-- For `r ≥ 1`, `c ≥ 1`, and `p ≥ 1`, `FreeNilpotentPGroup r p c` contains an element of exact
order `p²` (`main.tex:100`). -/
theorem freeNilpotentPGroup_exists_orderOf_sq {r p c : ℕ}
    (hr : 0 < r) (hc : 1 ≤ c) (hp : 1 ≤ p) :
    ∃ x : FreeNilpotentPGroup r p c, orderOf x = p ^ 2 := by
  have : NeZero (p ^ 2) := ⟨by positivity⟩
  let ψ : FreeGroup (Fin r) →* Multiplicative (ZMod (p ^ 2)) :=
    FreeGroup.lift (fun _ ↦ Multiplicative.ofAdd (1 : ZMod (p ^ 2)))
  have hker_pow : powerSubgroup (FreeGroup (Fin r)) (p ^ 2) ≤ ψ.ker := by
    rw [powerSubgroup, Subgroup.closure_le]
    rintro y ⟨g, rfl⟩
    change ψ (g ^ (p ^ 2)) = 1
    rw [map_pow]
    change Multiplicative.ofAdd ((p ^ 2) • Multiplicative.toAdd (ψ g)) = Multiplicative.ofAdd 0
    simp
  have hker_lcs : Subgroup.lowerCentralSeries (⊤ : Subgroup (FreeGroup (Fin r))) c ≤ ψ.ker := by
    have h1 : Subgroup.lowerCentralSeries (⊤ : Subgroup (FreeGroup (Fin r))) c ≤
        Subgroup.lowerCentralSeries (⊤ : Subgroup (FreeGroup (Fin r))) 1 :=
      Subgroup.lowerCentralSeries_antitone ⊤ hc
    refine h1.trans ?_
    rw [Subgroup.top_lowerCentralSeries_one, commutator, Subgroup.commutator_def,
      Subgroup.closure_le]
    rintro y ⟨a, -, b, -, rfl⟩
    change ψ (a * b * a⁻¹ * b⁻¹) = 1
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_comm (ψ a) (ψ b),
      mul_inv_cancel_right, mul_inv_cancel]
  have hker : freeNilpotentRelator r p c ≤ ψ.ker := sup_le hker_pow hker_lcs
  let ψ' : FreeNilpotentPGroup r p c →* Multiplicative (ZMod (p ^ 2)) :=
    QuotientGroup.lift (freeNilpotentRelator r p c) ψ hker
  let x : FreeNilpotentPGroup r p c := QuotientGroup.mk (FreeGroup.of ⟨0, hr⟩)
  refine ⟨x, ?_⟩
  have hxpow : x ^ (p ^ 2) = 1 := freeNilpotentPGroup_pow_eq_one r p c x
  have hdvd₁ : orderOf x ∣ p ^ 2 := orderOf_dvd_of_pow_eq_one hxpow
  have hψx : ψ' x = Multiplicative.ofAdd (1 : ZMod (p ^ 2)) := by
    change ψ (FreeGroup.of ⟨0, hr⟩) = _
    simp [ψ]
  have hdvd₂ : p ^ 2 ∣ orderOf x := by
    have hpow0 : ψ' (x ^ orderOf x) = 1 := by rw [pow_orderOf_eq_one, map_one]
    rw [map_pow, hψx] at hpow0
    have hz : ((orderOf x : ℕ) : ZMod (p ^ 2)) = 0 := by
      have := congrArg Multiplicative.toAdd hpow0
      simpa using this
    exact (ZMod.natCast_eq_zero_iff (orderOf x) (p ^ 2)).mp hz
  exact Nat.dvd_antisymm hdvd₁ hdvd₂

/-! ### Section 2.3 & Section 3.1: Tropical Algebras (`main.tex:104-110`, `125`) -/

/-- `n × n` matrices over the min-plus tropical semiring `MinTropical (WithTop ℝ)`
(`main.tex:105-107`). -/
abbrev TropicalMatrix (n : ℕ) : Type :=
  Matrix (Fin n) (Fin n) (MinTropical (WithTop ℝ))

/-- Adjoint multiplication `a ⋆ b = a + b + a * b` (in tropical notation `a ⊕ b ⊕ (a ⊗ b)`)
(`main.tex:109`). -/
def adjointMul {A : Type*} [Add A] [Mul A] (a b : A) : A :=
  a + b + a * b

/-- Adjoint multiplication is associative in any non-unital semiring (`main.tex:109`). -/
theorem adjointMul_assoc {A : Type*} [NonUnitalSemiring A] (a b c : A) :
    adjointMul (adjointMul a b) c = adjointMul a (adjointMul b c) := by
  unfold adjointMul
  rw [add_mul, add_mul, mul_add, mul_add, mul_assoc]
  abel

/-- Left distributivity of adjoint multiplication over `+` in any additively idempotent semiring
(`main.tex:109`). -/
theorem adjointMul_add_left {A : Type*} [NonUnitalSemiring A]
    (hidem : ∀ x : A, x + x = x) (a₁ a₂ b : A) :
    adjointMul (a₁ + a₂) b = adjointMul a₁ b + adjointMul a₂ b := by
  unfold adjointMul
  rw [add_mul]
  calc
    a₁ + a₂ + b + (a₁ * b + a₂ * b)
        = a₁ + a₂ + (b + b) + (a₁ * b + a₂ * b) := by rw [hidem b]
    _ = (a₁ + b + a₁ * b) + (a₂ + b + a₂ * b) := by abel

/-- Right distributivity of adjoint multiplication over `+` in any additively idempotent semiring
(`main.tex:109`). -/
theorem adjointMul_add_right {A : Type*} [NonUnitalSemiring A]
    (hidem : ∀ x : A, x + x = x) (a b₁ b₂ : A) :
    adjointMul a (b₁ + b₂) = adjointMul a b₁ + adjointMul a b₂ := by
  unfold adjointMul
  rw [mul_add]
  calc
    a + (b₁ + b₂) + (a * b₁ + a * b₂)
        = (a + a) + (b₁ + b₂) + (a * b₁ + a * b₂) := by rw [hidem a]
    _ = (a + b₁ + a * b₁) + (a + b₂ + a * b₂) := by abel

/-- Tropical matrices are additively idempotent: `A ⊕ A = A` (`main.tex:106-109`). -/
theorem tropicalMatrix_add_self {n : ℕ} (A : TropicalMatrix n) : A + A = A := by
  ext i j
  exact MinTropical.add_self (A i j)

/-- In usual real arithmetic, adjoint multiplication fails to distribute over addition
(`main.tex:109`): `(1 + 1) ⋆ 1 = 5 ≠ 6 = (1 ⋆ 1) + (1 ⋆ 1)`. -/
theorem adjointMul_not_distrib_real :
    adjointMul ((1 : ℝ) + 1) 1 ≠ adjointMul (1 : ℝ) 1 + adjointMul 1 1 := by
  unfold adjointMul
  norm_num

/-- A non-unital semiring `A` equipped with the associative adjoint multiplication `a ⋆ b`
as its semigroup operation (`main.tex:109`). -/
@[ext]
structure AdjointSemigroup (A : Type*) where
  /-- The underlying element of `A`. -/
  val : A

instance {A : Type*} [NonUnitalSemiring A] : Semigroup (AdjointSemigroup A) where
  mul a b := ⟨adjointMul a.val b.val⟩
  mul_assoc a b c := by
    ext
    exact adjointMul_assoc a.val b.val c.val

/-- Right adjoint multiplication `G ↦ G ⋆ H` as an additive endomorphism (written multiplicatively
on `Multiplicative (TropicalMatrix n)`) (`main.tex:109`). -/
noncomputable def tropicalAdjointEndo {n : ℕ} (H : TropicalMatrix n) :
    Multiplicative (TropicalMatrix n) →ₙ* Multiplicative (TropicalMatrix n) where
  toFun G := Multiplicative.ofAdd (adjointMul (Multiplicative.toAdd G) H)
  map_mul' G₁ G₂ := by
    change Multiplicative.ofAdd (adjointMul (Multiplicative.toAdd G₁ + Multiplicative.toAdd G₂) H) =
      Multiplicative.ofAdd
        (adjointMul (Multiplicative.toAdd G₁) H + adjointMul (Multiplicative.toAdd G₂) H)
    rw [adjointMul_add_left tropicalMatrix_add_self]

/-- Evaluation of `tropicalAdjointEndo H`. -/
@[simp]
theorem tropicalAdjointEndo_apply {n : ℕ} (H G : TropicalMatrix n) :
    Multiplicative.toAdd (tropicalAdjointEndo H (Multiplicative.ofAdd G)) = adjointMul G H := by
  rfl

/-- Right semigroup action of `(TropicalMatrix n, ⋆)` on `(TropicalMatrix n, ⊕)` by
`H · G = G ⋆ H`, defining the tropical semidirect product (`main.tex:109`). -/
noncomputable def tropicalAdjointAction (n : ℕ) :
    RightEndoAction (Multiplicative (TropicalMatrix n)) (AdjointSemigroup (TropicalMatrix n)) where
  toFun H := tropicalAdjointEndo H.val
  map_mul' H₁ H₂ G := by
    change Multiplicative.ofAdd (adjointMul (Multiplicative.toAdd G) (adjointMul H₁.val H₂.val)) =
      Multiplicative.ofAdd (adjointMul (adjointMul (Multiplicative.toAdd G) H₁.val) H₂.val)
    rw [adjointMul_assoc]

/-- The sequence of tropical SDPKE exchange values `{M_k}` (`M_0 = M`, `M_{k+1} = (M_k ⋆ H) ⊕ M`)
(`main.tex:109`, `125`). -/
noncomputable def tropicalExchangeSeq {n : ℕ} (M H : TropicalMatrix n) (k : ℕ) :
    TropicalMatrix n :=
  Multiplicative.toAdd (sdpkePowerPos (Multiplicative.ofAdd M) (tropicalAdjointEndo H) k)

/-- Key agreement for the Grigoriev-Shpilrain tropical adjoint SDPKE (`main.tex:109`, `125`). -/
theorem tropical_adjoint_sdpke_agreement {n : ℕ} (M H : TropicalMatrix n) (x y : ℕ) :
    Multiplicative.toAdd
        (((tropicalAdjointEndo H)^[x + 1]) (Multiplicative.ofAdd (tropicalExchangeSeq M H y))) +
        tropicalExchangeSeq M H x =
      Multiplicative.toAdd
        (((tropicalAdjointEndo H)^[y + 1]) (Multiplicative.ofAdd (tropicalExchangeSeq M H x))) +
        tropicalExchangeSeq M H y := by
  have h := sdpke_key_agreement_semigroup (Multiplicative.ofAdd M) (tropicalAdjointEndo H) x y
  exact congrArg Multiplicative.toAdd h

/-- Rudy-Monico monotonicity (`main.tex:125`): relative to the entrywise partial order on
`TropicalMatrix n`, the sequence `{M_k}` of tropical SDPKE exchange values is monotone decreasing
(`Antitone` in every entry). -/
theorem tropicalExchangeSeq_antitone {n : ℕ} (M H : TropicalMatrix n) (i j : Fin n) :
    Antitone (fun k ↦ tropicalExchangeSeq M H k i j) := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  have hstep : tropicalExchangeSeq M H (k + 1) = adjointMul (tropicalExchangeSeq M H k) H + M := by
    unfold tropicalExchangeSeq
    rw [sdpkePowerPos_succ]
    rfl
  rw [hstep]
  unfold adjointMul
  simp only [Matrix.add_apply]
  have h1 :
      tropicalExchangeSeq M H k i j + H i j + (tropicalExchangeSeq M H k * H) i j + M i j ≤
        tropicalExchangeSeq M H k i j + H i j + (tropicalExchangeSeq M H k * H) i j := by
    rw [← MinTropical.untrop_le_iff, MinTropical.untrop_add]
    exact min_le_left _ _
  have h2 :
      tropicalExchangeSeq M H k i j + H i j + (tropicalExchangeSeq M H k * H) i j ≤
        tropicalExchangeSeq M H k i j + H i j := by
    rw [← MinTropical.untrop_le_iff, MinTropical.untrop_add]
    exact min_le_left _ _
  have h3 :
      tropicalExchangeSeq M H k i j + H i j ≤ tropicalExchangeSeq M H k i j := by
    rw [← MinTropical.untrop_le_iff, MinTropical.untrop_add]
    exact min_le_left _ _
  exact (h1.trans h2).trans h3

/-! ### Section 2.4: Matrix Action Key Exchange (MAKE) (`main.tex:111-116`) -/

/-- The additive endomorphism `M ↦ H₁ * M * H₂` of `M_n(R)` used in MAKE (`main.tex:112`). -/
def makeEndo {R : Type*} [Semiring R] {n : ℕ} (H₁ H₂ : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin n) (Fin n) R →+ Matrix (Fin n) (Fin n) R where
  toFun M := H₁ * M * H₂
  map_zero' := by simp
  map_add' X Y := by rw [mul_add, add_mul]

/-- Evaluation of `makeEndo H₁ H₂` on `M`. -/
@[simp]
theorem makeEndo_apply {R : Type*} [Semiring R] {n : ℕ}
    (H₁ H₂ M : Matrix (Fin n) (Fin n) R) :
    makeEndo H₁ H₂ M = H₁ * M * H₂ := by
  rfl

/-- Iterating `makeEndo H₁ H₂` `k` times sends `M` to `H₁^k * M * H₂^k`. -/
theorem makeEndo_iterate {R : Type*} [Semiring R] {n : ℕ}
    (H₁ H₂ M : Matrix (Fin n) (Fin n) R) (k : ℕ) :
    ((makeEndo H₁ H₂)^[k]) M = H₁ ^ k * M * H₂ ^ k := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, makeEndo_apply, pow_succ', pow_succ]
    simp only [mul_assoc]

/-- The MAKE exchange value `∑_{i=0}^{k-1} H₁^i * M * H₂^i` (`main.tex:113`). -/
def makeExchangeValue {R : Type*} [Semiring R] {n : ℕ}
    (H₁ H₂ M : Matrix (Fin n) (Fin n) R) (k : ℕ) : Matrix (Fin n) (Fin n) R :=
  ∑ i ∈ Finset.range k, H₁ ^ i * M * H₂ ^ i

/-- At exponent `0`, `makeExchangeValue H₁ H₂ M 0 = 0`. -/
@[simp]
theorem makeExchangeValue_zero {R : Type*} [Semiring R] {n : ℕ}
    (H₁ H₂ M : Matrix (Fin n) (Fin n) R) :
    makeExchangeValue H₁ H₂ M 0 = 0 := by
  simp [makeExchangeValue]

/-- Recurrence `makeExchangeValue H₁ H₂ M (k + 1) = H₁ * makeExchangeValue H₁ H₂ M k * H₂ + M`. -/
theorem makeExchangeValue_succ {R : Type*} [Semiring R] {n : ℕ}
    (H₁ H₂ M : Matrix (Fin n) (Fin n) R) (k : ℕ) :
    makeExchangeValue H₁ H₂ M (k + 1) = H₁ * makeExchangeValue H₁ H₂ M k * H₂ + M := by
  unfold makeExchangeValue
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.zero_lt_succ k)]
  simp only [pow_zero, one_mul, mul_one]
  rw [add_comm]
  congr 1
  rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_Ico_eq_sum_range]
  simp only [add_comm 1]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [pow_succ', pow_succ]
  simp only [mul_assoc]

/-- Right-peeling recurrence `makeExchangeValue H₁ H₂ M (k + 1) =
makeExchangeValue H₁ H₂ M k + H₁^k * M * H₂^k`. -/
theorem makeExchangeValue_succ_right {R : Type*} [Semiring R] {n : ℕ}
    (H₁ H₂ M : Matrix (Fin n) (Fin n) R) (k : ℕ) :
    makeExchangeValue H₁ H₂ M (k + 1) =
      makeExchangeValue H₁ H₂ M k + H₁ ^ k * M * H₂ ^ k := by
  unfold makeExchangeValue
  rw [Finset.sum_range_succ]

/-- Explicit sum characterization of `makeExchangeValue`. -/
theorem makeExchangeValue_eq_sum {R : Type*} [Semiring R] {n : ℕ}
    (H₁ H₂ M : Matrix (Fin n) (Fin n) R) (k : ℕ) :
    makeExchangeValue H₁ H₂ M k = ∑ i ∈ Finset.range k, H₁ ^ i * M * H₂ ^ i := by
  rfl

/-- Applying a ring homomorphism to `makeExchangeValue` distributes inside the sum. -/
theorem map_makeExchangeValue {R S : Type*} [Semiring R] [Semiring S] {n m : ℕ}
    (Φ : Matrix (Fin n) (Fin n) R →+* Matrix (Fin m) (Fin m) S)
    (H₁ H₂ M : Matrix (Fin n) (Fin n) R) (k : ℕ) :
    Φ (makeExchangeValue H₁ H₂ M k) = makeExchangeValue (Φ H₁) (Φ H₂) (Φ M) k := by
  unfold makeExchangeValue
  simp [map_sum, map_mul, map_pow]

/-- At exponent `2`, `makeExchangeValue H₁ H₂ M 2 = M + H₁ * M * H₂`. -/
theorem makeExchangeValue_two {R : Type*} [Semiring R] {n : ℕ}
    (H₁ H₂ M : Matrix (Fin n) (Fin n) R) :
    makeExchangeValue H₁ H₂ M 2 = M + H₁ * M * H₂ := by
  rw [makeExchangeValue_succ_right, makeExchangeValue_succ_right, makeExchangeValue_zero]
  simp

/-- The acting subsemigroup `S = {(H₁^i, H₂^i) : i ∈ ℕ}` of `M_n(R) × M_n(R)` used in MAKE
(`main.tex:112`). -/
abbrev makeActingSemigroup {R : Type*} [Semiring R] {n : ℕ}
    (H₁ H₂ : Matrix (Fin n) (Fin n) R) : Type _ :=
  Submonoid.powers (H₁, H₂)

/-- The MAKE right semigroup action of `S = {(H₁^i, H₂^i) : i ∈ ℕ}` on the additive group
of `M_n(R)` written multiplicatively, via `(H₁^i, H₂^i) · M = H₁^i * M * H₂^i`
(`main.tex:112`). -/
def makeRightAction {R : Type*} [Semiring R] {n : ℕ}
    (H₁ H₂ : Matrix (Fin n) (Fin n) R) :
    RightEndoAction (Multiplicative (Matrix (Fin n) (Fin n) R))
      (makeActingSemigroup H₁ H₂) where
  toFun s := (makeEndo s.val.1 s.val.2).toMultiplicative.toMulHom
  map_mul' s₁ s₂ M := by
    rcases (Submonoid.mem_powers_iff s₁.val (H₁, H₂)).mp s₁.property with ⟨i, hi⟩
    rcases (Submonoid.mem_powers_iff s₂.val (H₁, H₂)).mp s₂.property with ⟨j, hj⟩
    have hs1_1 : s₁.val.1 = H₁ ^ i := by simpa using congrArg Prod.fst hi.symm
    have hs1_2 : s₁.val.2 = H₂ ^ i := by simpa using congrArg Prod.snd hi.symm
    have hs2_1 : s₂.val.1 = H₁ ^ j := by simpa using congrArg Prod.fst hj.symm
    have hs2_2 : s₂.val.2 = H₂ ^ j := by simpa using congrArg Prod.snd hj.symm
    change Multiplicative.ofAdd
        ((s₁.val.1 * s₂.val.1) * Multiplicative.toAdd M * (s₁.val.2 * s₂.val.2)) =
      Multiplicative.ofAdd
        (s₂.val.1 * (s₁.val.1 * Multiplicative.toAdd M * s₁.val.2) * s₂.val.2)
    congr 1
    rw [hs1_1, hs1_2, hs2_1, hs2_2, ← pow_add, ← pow_add]
    have hH1 : H₁ ^ (i + j) = H₁ ^ j * H₁ ^ i := by rw [add_comm, pow_add]
    rw [hH1, pow_add]
    simp only [mul_assoc]

/-- MAKE semidirect product exponentiation formula (`main.tex:113`):
`sdpkePower (ofAdd M) (makeEndo H₁ H₂) k = ofAdd (∑_{i=0}^{k-1} H₁^i * M * H₂^i)`. -/
theorem make_sdpke_eq {R : Type*} [Semiring R] {n : ℕ}
    (H₁ H₂ M : Matrix (Fin n) (Fin n) R) (k : ℕ) :
    Multiplicative.toAdd
        (sdpkePower (Multiplicative.ofAdd M) (makeEndo H₁ H₂).toMultiplicative k) =
      makeExchangeValue H₁ H₂ M k := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [sdpkePower_succ, makeExchangeValue_succ]
    change makeEndo H₁ H₂
        (Multiplicative.toAdd
          (sdpkePower (Multiplicative.ofAdd M) (makeEndo H₁ H₂).toMultiplicative m)) + M = _
    rw [ih, makeEndo_apply]

/-- Semidirect product power in `RightSemidirectProduct (makeRightAction H₁ H₂)` (`main.tex:113`):
the `(k + 1)`-th power of `(M, (H₁, H₂))` equals
`(∑_{i=0}^{k} H₁^i M H₂^i, (H₁^{k+1}, H₂^{k+1}))`. -/
theorem make_semidirect_pow {R : Type*} [Semiring R] {n : ℕ}
    (H₁ H₂ M : Matrix (Fin n) (Fin n) R) (k : ℕ) :
    let x : RightSemidirectProduct (makeRightAction H₁ H₂) :=
      ⟨Multiplicative.ofAdd M, ⟨(H₁, H₂), Submonoid.mem_powers (H₁, H₂)⟩⟩
    Multiplicative.toAdd (semigroupPow x k).left = makeExchangeValue H₁ H₂ M (k + 1) ∧
      (semigroupPow x k).right.val = (H₁ ^ (k + 1), H₂ ^ (k + 1)) := by
  intro x
  induction k with
  | zero =>
    constructor
    · simp [x, makeExchangeValue]
    · simp [x]
  | succ m ih =>
    rcases ih with ⟨ihL, ihR⟩
    constructor
    · rw [semigroupPow_succ, RightSemidirectProduct.mul_left, makeExchangeValue_succ]
      change H₁ * Multiplicative.toAdd (semigroupPow x m).left * H₂ + M = _
      rw [ihL]
    · rw [semigroupPow_succ, RightSemidirectProduct.mul_right]
      change (semigroupPow x m).right.val * (H₁, H₂) = (H₁ ^ (m + 2), H₂ ^ (m + 2))
      rw [ihR]
      ext <;> simp [pow_succ]

/-- MAKE key agreement (`main.tex:113`, `159`): for `A = ∑_{i<x} H₁^i M H₂^i` and
`B = ∑_{j<y} H₁^j M H₂^j`, Alice's key `H₁^x B H₂^x + A` equals Bob's key `H₁^y A H₂^y + B`
and both equal `∑_{i<x+y} H₁^i M H₂^i`. -/
theorem make_key_agreement {R : Type*} [Semiring R] {n : ℕ}
    (H₁ H₂ M : Matrix (Fin n) (Fin n) R) (x y : ℕ) :
    H₁ ^ x * makeExchangeValue H₁ H₂ M y * H₂ ^ x + makeExchangeValue H₁ H₂ M x =
      makeExchangeValue H₁ H₂ M (x + y) ∧
      H₁ ^ x * makeExchangeValue H₁ H₂ M y * H₂ ^ x + makeExchangeValue H₁ H₂ M x =
        H₁ ^ y * makeExchangeValue H₁ H₂ M x * H₂ ^ y + makeExchangeValue H₁ H₂ M y := by
  have hiter : ∀ k (X : Matrix (Fin n) (Fin n) R),
      Multiplicative.toAdd (((makeEndo H₁ H₂).toMultiplicative^[k]) (Multiplicative.ofAdd X)) =
        H₁ ^ k * X * H₂ ^ k := by
    intro k X
    rw [← makeEndo_iterate H₁ H₂ X k]
    induction k with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      change makeEndo H₁ H₂
          (Multiplicative.toAdd
            (((makeEndo H₁ H₂).toMultiplicative^[m]) (Multiplicative.ofAdd X))) = _
      rw [ih]
  have hadd := congrArg Multiplicative.toAdd
    (sdpkePower_add (Multiplicative.ofAdd M) (makeEndo H₁ H₂).toMultiplicative x y)
  have hagree := congrArg Multiplicative.toAdd
    (sdpke_key_agreement (Multiplicative.ofAdd M) (makeEndo H₁ H₂).toMultiplicative x y)
  have hx : sdpkePower (Multiplicative.ofAdd M) (makeEndo H₁ H₂).toMultiplicative x =
      Multiplicative.ofAdd (makeExchangeValue H₁ H₂ M x) := by
    rw [← make_sdpke_eq]; rfl
  have hy : sdpkePower (Multiplicative.ofAdd M) (makeEndo H₁ H₂).toMultiplicative y =
      Multiplicative.ofAdd (makeExchangeValue H₁ H₂ M y) := by
    rw [← make_sdpke_eq]; rfl
  have hxy : sdpkePower (Multiplicative.ofAdd M) (makeEndo H₁ H₂).toMultiplicative (x + y) =
      Multiplicative.ofAdd (makeExchangeValue H₁ H₂ M (x + y)) := by
    rw [← make_sdpke_eq]; rfl
  rw [hx, hy, hxy] at hadd
  rw [hx, hy] at hagree
  rw [toAdd_mul, hiter, toAdd_ofAdd, toAdd_ofAdd] at hadd
  rw [toAdd_mul, toAdd_mul, hiter, hiter, toAdd_ofAdd, toAdd_ofAdd] at hagree
  exact ⟨hadd, hagree⟩

/-! ### Section 2.5: Matrices Over Bit Strings (MOBS) (`main.tex:117-119`) -/

/-- The bitstring semiring of width `k` (`Cslib.BitString k = Fin k → Bool`) equipped with
bitwise OR (`||`) as addition and bitwise AND (`&&`) as multiplication (`main.tex:118`). -/
@[ext]
structure BitStringSemiring (k : ℕ) where
  /-- Underlying `Cslib.BitString k` (`Fin k → Bool`). -/
  bits : Cslib.BitString k
  deriving DecidableEq

/-- Equivalence between `BitStringSemiring k` and `Cslib.BitString k`. -/
def BitStringSemiring.equivBitString (k : ℕ) : BitStringSemiring k ≃ Cslib.BitString k where
  toFun x := x.bits
  invFun b := ⟨b⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (k : ℕ) : Fintype (BitStringSemiring k) :=
  Fintype.ofEquiv (Cslib.BitString k) (BitStringSemiring.equivBitString k).symm

instance (k : ℕ) : CommSemiring (BitStringSemiring k) where
  zero := ⟨fun _ ↦ false⟩
  one := ⟨fun _ ↦ true⟩
  add x y := ⟨fun i ↦ x.bits i || y.bits i⟩
  mul x y := ⟨fun i ↦ x.bits i && y.bits i⟩
  add_assoc x y z := by ext i; exact Bool.or_assoc (x.bits i) (y.bits i) (z.bits i)
  zero_add x := by ext i; exact Bool.false_or (x.bits i)
  add_zero x := by ext i; exact Bool.or_false (x.bits i)
  add_comm x y := by ext i; exact Bool.or_comm (x.bits i) (y.bits i)
  nsmul n x := if n = 0 then ⟨fun _ ↦ false⟩ else x
  nsmul_zero _ := rfl
  nsmul_succ n x := by
    cases n with
    | zero =>
      ext i
      exact (Bool.false_or (x.bits i)).symm
    | succ m =>
      ext i
      exact (Bool.or_self (x.bits i)).symm
  mul_assoc x y z := by ext i; exact Bool.and_assoc (x.bits i) (y.bits i) (z.bits i)
  one_mul x := by ext i; exact Bool.true_and (x.bits i)
  mul_one x := by ext i; exact Bool.and_true (x.bits i)
  mul_comm x y := by ext i; exact Bool.and_comm (x.bits i) (y.bits i)
  zero_mul x := by ext i; exact Bool.false_and (x.bits i)
  mul_zero x := by ext i; exact Bool.and_false (x.bits i)
  left_distrib x y z := by ext i; exact Bool.and_or_distrib_left (x.bits i) (y.bits i) (z.bits i)
  right_distrib x y z := by ext i; exact Bool.and_or_distrib_right (x.bits i) (y.bits i) (z.bits i)

/-- Bit `i` of `0` in `BitStringSemiring k` is `false`. -/
@[simp]
theorem BitStringSemiring.zero_bits {k : ℕ} (i : Fin k) :
    (0 : BitStringSemiring k).bits i = false := by
  rfl

/-- Bit `i` of `1` in `BitStringSemiring k` is `true`. -/
@[simp]
theorem BitStringSemiring.one_bits {k : ℕ} (i : Fin k) :
    (1 : BitStringSemiring k).bits i = true := by
  rfl

/-- Bit `i` of `x + y` in `BitStringSemiring k` is `x.bits i || y.bits i`. -/
@[simp]
theorem BitStringSemiring.add_bits {k : ℕ} (x y : BitStringSemiring k) (i : Fin k) :
    (x + y).bits i = (x.bits i || y.bits i) := by
  rfl

/-- Bit `i` of `x * y` in `BitStringSemiring k` is `x.bits i && y.bits i`. -/
@[simp]
theorem BitStringSemiring.mul_bits {k : ℕ} (x y : BitStringSemiring k) (i : Fin k) :
    (x * y).bits i = (x.bits i && y.bits i) := by
  rfl

/-- Semiring automorphism of `BitStringSemiring k` induced by permuting bit positions by
`σ ∈ Perm (Fin k)` (`main.tex:118`). -/
def bitStringPermEquiv {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    BitStringSemiring k ≃+* BitStringSemiring k where
  toFun x := ⟨fun i ↦ x.bits (σ⁻¹ i)⟩
  invFun x := ⟨fun i ↦ x.bits (σ i)⟩
  left_inv x := by ext i; simp
  right_inv x := by ext i; simp
  map_mul' x y := by ext i; rfl
  map_add' x y := by ext i; rfl

/-- Evaluation of `bitStringPermEquiv σ` on bit `i`. -/
@[simp]
theorem bitStringPermEquiv_bits {k : ℕ} (σ : Equiv.Perm (Fin k))
    (x : BitStringSemiring k) (i : Fin k) :
    (bitStringPermEquiv σ x).bits i = x.bits (σ⁻¹ i) := by
  rfl

/-- The MOBS platform semiring `M_n(BitStringSemiring k)` (`main.tex:118`). -/
abbrev MobsMatrix (n k : ℕ) : Type :=
  Matrix (Fin n) (Fin n) (BitStringSemiring k)

/-- The MOBS semiring automorphism `h_σ` applying bit permutation `σ` to every matrix entry
(`main.tex:118`, `177`). -/
def mobsPermAut (n : ℕ) {k : ℕ} (σ : Equiv.Perm (Fin k)) :
    MobsMatrix n k ≃+* MobsMatrix n k :=
  (bitStringPermEquiv σ).mapMatrix

/-- Entry `(i, j)` of `mobsPermAut n σ M` is `bitStringPermEquiv σ (M i j)`. -/
@[simp]
theorem mobsPermAut_apply (n : ℕ) {k : ℕ} (σ : Equiv.Perm (Fin k))
    (M : MobsMatrix n k) (i j : Fin n) :
    mobsPermAut n σ M i j = bitStringPermEquiv σ (M i j) := by
  rfl

/-- Group homomorphism `Perm (Fin k) →* MulAut (MobsMatrix n k)` sending `σ` to
`mobsPermAut n σ`. -/
def mobsPermHom (n k : ℕ) : Equiv.Perm (Fin k) →* MulAut (MobsMatrix n k) where
  toFun σ := (mobsPermAut n σ).toMulEquiv
  map_one' := by
    ext M i j t
    simp
  map_mul' σ τ := by
    ext M i j t
    simp [Equiv.Perm.mul_apply]

/-- For `n ≥ 1`, `mobsPermHom n k` is injective, so the multiplicative automorphism order of
`mobsPermAut n σ` equals `orderOf σ` (`main.tex:118`). -/
theorem mobsPermAut_orderOf {n k : ℕ} (hn : 0 < n) (σ : Equiv.Perm (Fin k)) :
    orderOf (mobsPermHom n k σ) = orderOf σ := by
  refine orderOf_injective (mobsPermHom n k) ?_ σ
  intro σ₁ σ₂ h
  refine Equiv.Perm.ext fun t ↦ ?_
  let b : BitStringSemiring k := ⟨fun s ↦ decide (s = t)⟩
  let M : MobsMatrix n k := Matrix.of fun _ _ ↦ b
  have hM := congrArg (fun f : MulAut (MobsMatrix n k) ↦ (f M ⟨0, hn⟩ ⟨0, hn⟩).bits (σ₁ t)) h
  change (bitStringPermEquiv σ₁ b).bits (σ₁ t) = (bitStringPermEquiv σ₂ b).bits (σ₁ t) at hM
  have hself : σ₁⁻¹ (σ₁ t) = t := by simp
  rw [bitStringPermEquiv_bits, bitStringPermEquiv_bits, hself] at hM
  have hinv : σ₂⁻¹ (σ₁ t) = t := by
    have : decide (σ₂⁻¹ (σ₁ t) = t) = true := by
      simpa [b] using hM.symm
    exact of_decide_eq_true this
  calc
    σ₁ t = σ₂ (σ₂⁻¹ (σ₁ t)) := (σ₂.apply_symm_apply _).symm
    _ = σ₂ t := congrArg σ₂ hinv

end Papers.arxiv_2202_05178
