module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dipak K. Bhunia, Cristina
   Fernández-Córdoba, Mercè Villanueva, "Construction and Linearity of Z_pZ_{p^2}-Linear
   Generalized Hadamard Codes", arXiv:2203.15657 (v1), https://arxiv.org/abs/2203.15657.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_15657.SylvesterCodes
public import Papers.arxiv_2203_15657.Table1Codes

import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring

/-!
# Purely $\mathbb{Z}_{p^2}$-Linear Generalized Hadamard Codes: Construction and GH Property

This module formalizes the purely $\mathbb{Z}_{p^2}$-linear generalized Hadamard codes of type
$(0, p^{2 t_1 + t_2 - 2}; t_1, t_2)$ and length $p^{2 t_1 + t_2 - 1}$ for every prime $p$ and
integers $t_1 \ge 1, t_2 \ge 0$ (`arXiv:2203.15657v1`, Section 6 and Table 1), proving:

* `zpSqAlpha2`, `zpSqColEquiv`, `zpSqComboHom`: canonical column indexing and generator
  homomorphism,
* `zpSqAdditiveGHCode` and `zpSqLinearGHCode`: the $\mathbb{Z}_p\mathbb{Z}_{p^2}$-additive code
  (with $\alpha_1 = 0$) and its $p$-ary Gray image,
* `hasCodeType_zpSqAdditiveGHCode`: additive type $(0, p^{2 t_1 + t_2 - 2}; t_1, t_2)$,
* `isZpZp2AdditiveGHCodeOfType_zpSqAdditiveGHCode`: generalized Hadamard property.
-/

public section

namespace Papers.arxiv_2203_15657

open Finset Function

section ZpSqColEquiv

/-- Length parameter $\alpha_2 = p^{2 t_1 + t_2 - 2}$ of the purely $\mathbb{Z}_{p^2}$-linear
GH code of type $(0, \alpha_2; t_1, t_2)$ with $t_1 \ge 1$. -/
def zpSqAlpha2 (p t₁ t₂ : ℕ) : ℕ := p ^ (2 * t₁ + t₂ - 2)

/-- Definitional expansion of `zpSqAlpha2`. -/
theorem zpSqAlpha2_def (p t₁ t₂ : ℕ) :
    zpSqAlpha2 p t₁ t₂ = p ^ (2 * t₁ + t₂ - 2) := (rfl)

private def finZModSqEquiv (p : ℕ) [NeZero p] : Fin (p ^ 2) ≃ ZMod (p ^ 2) where
  toFun k := (k.val : ZMod (p ^ 2))
  invFun x := ⟨x.val, ZMod.val_lt x⟩
  left_inv k := Fin.ext (ZMod.val_natCast_of_lt k.isLt)
  right_inv x := ZMod.natCast_zmod_val x

private def snocZModSqEquiv (t p : ℕ) :
    (Fin t → ZMod (p ^ 2)) × ZMod (p ^ 2) ≃ (Fin (t + 1) → ZMod (p ^ 2)) where
  toFun q := Fin.snoc q.1 q.2
  invFun f := (Fin.init f, f (Fin.last t))
  left_inv q := Prod.ext (by ext i; simp) (by simp)
  right_inv f := Fin.snoc_init_self f

private def zpSqOrderPSqEquiv (p : ℕ) [Fact p.Prime] :
    ∀ t : ℕ, Fin ((p ^ 2) ^ t) ≃ (Fin t → ZMod (p ^ 2))
  | 0 =>
    { toFun := fun _ ↦ Fin.elim0
      invFun := fun _ ↦ ⟨0, pow_pos (pow_pos (Fact.out : p.Prime).pos 2) 0⟩
      left_inv := fun i ↦ Fin.ext (by
        have h : i.val < 1 := by simpa using i.isLt
        exact (Nat.lt_one_iff.mp h).symm)
      right_inv := fun f ↦ funext fun i ↦ Fin.elim0 i }
  | t + 1 =>
    have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 (Fact.out : p.Prime).ne_zero⟩
    ((finCongr (pow_succ (p ^ 2) t)).trans finProdFinEquiv.symm).trans
      ((Equiv.prodCongr (zpSqOrderPSqEquiv p t) (finZModSqEquiv p)).trans
        (snocZModSqEquiv t p))

private lemma zpSqOrderPSqEquiv_zero (p : ℕ) [Fact p.Prime] (t : ℕ) :
    zpSqOrderPSqEquiv p t ⟨0, pow_pos (pow_pos (Fact.out : p.Prime).pos 2) t⟩ = 0 := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  induction t with
  | zero => ext i; exact Fin.elim0 i
  | succ t ih =>
    dsimp only [zpSqOrderPSqEquiv, Equiv.trans_apply]
    have h1 :
        finProdFinEquiv.symm
            (finCongr (pow_succ (p ^ 2) t) ⟨0, pow_pos (pow_pos hp.pos 2) (t + 1)⟩) =
          (⟨0, pow_pos (pow_pos hp.pos 2) t⟩, ⟨0, pow_pos hp.pos 2⟩) := by
      ext <;> simp [finProdFinEquiv_symm_apply]
    rw [h1]
    simp only [Equiv.prodCongr_apply, Prod.map, ih]
    have hfz : finZModSqEquiv p ⟨0, pow_pos hp.pos 2⟩ = 0 := by simp [finZModSqEquiv]
    rw [hfz]
    ext i
    induction i using Fin.lastCases with
    | last => simp [snocZModSqEquiv]
    | cast j => simp [snocZModSqEquiv]

private lemma zpSqAlpha2_pow_mul (p t₁ t₂ : ℕ) (ht₁ : 1 ≤ t₁) :
    zpSqAlpha2 p t₁ t₂ = (p ^ 2) ^ (t₁ - 1) * p ^ t₂ := by
  rw [zpSqAlpha2_def, ← pow_mul, ← pow_add]
  congr 1
  omega

/-- Canonical bijection indexing the $\alpha_2 = p^{2 t_1 + t_2 - 2}$ columns of the purely
$\mathbb{Z}_{p^2}$-linear GH code of type $(0, \alpha_2; t_1, t_2)$ by
$(\mathbb{Z}_{p^2})^{t_1 - 1} \times \mathbb{Z}_p^{t_2}$. -/
def zpSqColEquiv (p t₁ t₂ : ℕ) [Fact p.Prime] (ht₁ : 1 ≤ t₁) :
    Fin (zpSqAlpha2 p t₁ t₂) ≃ (Fin (t₁ - 1) → ZMod (p ^ 2)) × (Fin t₂ → ZMod p) :=
  ((finCongr (zpSqAlpha2_pow_mul p t₁ t₂ ht₁)).trans finProdFinEquiv.symm).trans
    (Equiv.prodCongr (zpSqOrderPSqEquiv p (t₁ - 1)) (sylvesterColEquiv p t₂))

/-- Column `0` maps to `(0, 0)` under `zpSqColEquiv`. -/
theorem zpSqColEquiv_zero (p t₁ t₂ : ℕ) [Fact p.Prime] (ht₁ : 1 ≤ t₁) :
    zpSqColEquiv p t₁ t₂ ht₁
        ⟨0, by rw [zpSqAlpha2_def]; exact pow_pos (Fact.out : p.Prime).pos _⟩ =
      (0, 0) := by
  have hp : p.Prime := Fact.out
  dsimp only [zpSqColEquiv, Equiv.trans_apply]
  have h1 :
      finProdFinEquiv.symm (finCongr (zpSqAlpha2_pow_mul p t₁ t₂ ht₁)
        ⟨0, by rw [zpSqAlpha2_def]; exact pow_pos hp.pos _⟩) =
        (⟨0, pow_pos (pow_pos hp.pos 2) (t₁ - 1)⟩, ⟨0, pow_pos hp.pos t₂⟩) := by
    ext <;> simp [finProdFinEquiv_symm_apply]
  rw [h1]
  simp only [Equiv.prodCongr_apply, Prod.map]
  exact Prod.ext (zpSqOrderPSqEquiv_zero p (t₁ - 1)) (sylvesterColEquiv_zero p t₂)

end ZpSqColEquiv

section ZpSqCodesDef

/-- Canonical equivalence decomposing Gray-image coordinates `Fin (0 + p * α₂)` into
block index `Fin α₂` and inner Gray coordinate `Fin p`. -/
def zpSqLenEquiv (p α₂ : ℕ) : Fin (0 + p * α₂) ≃ Fin α₂ × Fin p :=
  (Coding.mixedGrayIndexEquiv p 0 α₂).symm.trans
    { toFun := fun s ↦ match s with | Sum.inl c => Fin.elim0 c | Sum.inr q => q
      invFun := fun q ↦ Sum.inr q
      left_inv := fun s ↦ by
        rcases s with c | q
        · exact Fin.elim0 c
        · rfl
      right_inv := fun _ ↦ rfl }

/-- Action of `(zpSqLenEquiv p α₂).symm` in terms of `Coding.mixedGrayIndexEquiv`. -/
theorem zpSqLenEquiv_symm_apply (p α₂ : ℕ) (q : Fin α₂ × Fin p) :
    (zpSqLenEquiv p α₂).symm q = Coding.mixedGrayIndexEquiv p 0 α₂ (Sum.inr q) := (rfl)

private lemma liftMulP_eq_zero_iff_local {p : ℕ} [Fact p.Prime] (x : ZMod p) :
    liftMulP p x = 0 ↔ x = 0 := by
  have hp : p.Prime := Fact.out
  constructor
  · intro h
    rw [liftMulP_apply] at h
    have hlt : p * x.val < p ^ 2 := by
      rw [sq]; exact Nat.mul_lt_mul_of_pos_left x.val_lt hp.pos
    have hcast : ((p * x.val : ℕ) : ZMod (p ^ 2)) = 0 := by push_cast; exact h
    have hv := congrArg ZMod.val hcast
    rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero, ← mul_zero p] at hv
    exact ZMod.val_injective p
      ((Nat.eq_of_mul_eq_mul_left hp.pos hv).trans (ZMod.val_zero (n := p)).symm)
  · intro h; simp [h, liftMulP_zero]

/-- Additive generator homomorphism `(c, d) ↦ (0, col ↦ c₀ + ∑ c'ᵢ xᵢ + ∑ p dⱼ yⱼ)` from
`ZMod (p ^ 2)^t₁ × ZMod p^t₂` into `MixedWord p 0 (zpSqAlpha2 p t₁ t₂)`. -/
def zpSqComboHom (p t₁ t₂ : ℕ) [Fact p.Prime] (ht₁ : 1 ≤ t₁) :
    (Fin t₁ → ZMod (p ^ 2)) × (Fin t₂ → ZMod p) →+ MixedWord p 0 (zpSqAlpha2 p t₁ t₂) where
  toFun cd :=
    (0, fun col ↦
      let xy := zpSqColEquiv p t₁ t₂ ht₁ col
      cd.1 ⟨0, by omega⟩ +
        (∑ i : Fin (t₁ - 1), cd.1 ⟨i.val + 1, by omega⟩ * xy.1 i) +
        (∑ j : Fin t₂, liftMulP p (cd.2 j) * (xy.2 j).val))
  map_zero' := by ext i <;> simp
  map_add' cd₁ cd₂ := by
    ext col
    · exact Fin.elim0 col
    · simp only [Prod.snd_add, Pi.add_apply, Prod.fst_add, liftMulP_add, add_mul,
        Finset.sum_add_distrib]
      ring

/-- Entry formula for the `ZMod (p ^ 2)`-block of `zpSqComboHom`. -/
theorem zpSqComboHom_apply_snd (p t₁ t₂ : ℕ) [Fact p.Prime] (ht₁ : 1 ≤ t₁)
    (cd : (Fin t₁ → ZMod (p ^ 2)) × (Fin t₂ → ZMod p)) (col : Fin (zpSqAlpha2 p t₁ t₂)) :
    (zpSqComboHom p t₁ t₂ ht₁ cd).2 col =
      cd.1 ⟨0, by omega⟩ +
        (∑ i : Fin (t₁ - 1),
          cd.1 ⟨i.val + 1, by omega⟩ * (zpSqColEquiv p t₁ t₂ ht₁ col).1 i) +
        (∑ j : Fin t₂,
          liftMulP p (cd.2 j) * ((zpSqColEquiv p t₁ t₂ ht₁ col).2 j).val) :=
  (rfl)

/-- Injectivity of `zpSqComboHom`. -/
theorem zpSqComboHom_injective (p t₁ t₂ : ℕ) [Fact p.Prime] (ht₁ : 1 ≤ t₁) :
    Function.Injective (zpSqComboHom p t₁ t₂ ht₁) := by
  have hp : p.Prime := Fact.out
  rw [injective_iff_map_eq_zero]
  intro cd hcd
  have hcol : ∀ (x : Fin (t₁ - 1) → ZMod (p ^ 2)) (y : Fin t₂ → ZMod p),
      cd.1 ⟨0, by omega⟩ +
        (∑ i : Fin (t₁ - 1), cd.1 ⟨i.val + 1, by omega⟩ * x i) +
        (∑ j : Fin t₂, liftMulP p (cd.2 j) * (y j).val) = 0 := by
    intro x y
    let col := (zpSqColEquiv p t₁ t₂ ht₁).symm (x, y)
    have h0 := congrFun (congrArg Prod.snd hcd) col
    rw [zpSqComboHom_apply_snd, Equiv.apply_symm_apply] at h0
    exact h0
  have hc0 : cd.1 ⟨0, by omega⟩ = 0 := by simpa using hcol 0 0
  have hci : ∀ i : Fin (t₁ - 1), cd.1 ⟨i.val + 1, by omega⟩ = 0 := by
    intro i
    have h := hcol (Pi.single i 1) 0
    rw [hc0, zero_add] at h
    simp only [Pi.zero_apply, ZMod.val_zero, Nat.cast_zero, mul_zero,
      Finset.sum_const_zero, add_zero] at h
    rw [Finset.sum_eq_single i] at h
    · simpa using h
    · intro k _ hk; simp [Pi.single_eq_of_ne hk]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hdj : cd.2 = 0 := by
    ext j
    have h := hcol 0 (Pi.single j 1)
    rw [hc0, zero_add] at h
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add] at h
    rw [Finset.sum_eq_single j] at h
    · simp only [Pi.single_eq_same, ZMod.val_one, Nat.cast_one, mul_one] at h
      exact (liftMulP_eq_zero_iff_local (cd.2 j)).mp h
    · intro k _ hk; simp [Pi.single_eq_of_ne hk]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  ext i
  · by_cases hi0 : i.val = 0
    · rw [show i = ⟨0, by omega⟩ from Fin.ext hi0, hc0]; rfl
    · have := hci ⟨i.val - 1, by omega⟩
      rwa [show (⟨(⟨i.val - 1, by omega⟩ : Fin (t₁ - 1)).val + 1, by omega⟩ : Fin t₁) = i from
        Fin.ext (by simp; omega)] at this
  · exact congrFun hdj i

/-- The purely $\mathbb{Z}_{p^2}$-linear generalized Hadamard code of type
$(0, p^{2 t_1 + t_2 - 2}; t_1, t_2)$ as a $\mathbb{Z}_p\mathbb{Z}_{p^2}$-additive code
(with $\alpha_1 = 0$). -/
def zpSqAdditiveGHCode (p t₁ t₂ : ℕ) [Fact p.Prime] (ht₁ : 1 ≤ t₁) :
    ZpZp2AdditiveCode p 0 (zpSqAlpha2 p t₁ t₂) :=
  (zpSqComboHom p t₁ t₂ ht₁).range

/-- Gray image of `zpSqAdditiveGHCode p t₁ t₂ ht₁` in
`Fin (0 + p * zpSqAlpha2 p t₁ t₂) → ZMod p`. -/
def zpSqLinearGHCode (p t₁ t₂ : ℕ) [Fact p.Prime] (ht₁ : 1 ≤ t₁) :
    Set (Fin (0 + p * zpSqAlpha2 p t₁ t₂) → ZMod p) :=
  Coding.mixedGrayMap p 0 (zpSqAlpha2 p t₁ t₂) ''
    (zpSqAdditiveGHCode p t₁ t₂ ht₁ : Set (MixedWord p 0 (zpSqAlpha2 p t₁ t₂)))

/-- Definitional expansion of `zpSqLinearGHCode`. -/
theorem zpSqLinearGHCode_def (p t₁ t₂ : ℕ) [Fact p.Prime] (ht₁ : 1 ≤ t₁) :
    zpSqLinearGHCode p t₁ t₂ ht₁ =
      Coding.mixedGrayMap p 0 (zpSqAlpha2 p t₁ t₂) ''
        (zpSqAdditiveGHCode p t₁ t₂ ht₁ : Set (MixedWord p 0 (zpSqAlpha2 p t₁ t₂))) :=
  (rfl)

/-- Range characterization of `zpSqLinearGHCode`. -/
theorem zpSqLinearGHCode_eq_range (p t₁ t₂ : ℕ) [Fact p.Prime] (ht₁ : 1 ≤ t₁) :
    zpSqLinearGHCode p t₁ t₂ ht₁ =
      Set.range ((Coding.mixedGrayMap p 0 (zpSqAlpha2 p t₁ t₂)) ∘ (zpSqComboHom p t₁ t₂ ht₁)) := by
  ext w
  simp only [zpSqLinearGHCode, zpSqAdditiveGHCode, Set.mem_image, SetLike.mem_coe,
    AddMonoidHom.mem_range, Set.mem_range, Function.comp_apply]
  constructor
  · rintro ⟨_, ⟨cd, rfl⟩, rfl⟩; exact ⟨cd, rfl⟩
  · rintro ⟨cd, rfl⟩; exact ⟨_, ⟨cd, rfl⟩, rfl⟩

/-- Additive type $(0, p^{2 t_1 + t_2 - 2}; t_1, t_2)$ of `zpSqAdditiveGHCode p t₁ t₂ ht₁`. -/
theorem hasCodeType_zpSqAdditiveGHCode (p t₁ t₂ : ℕ) [Fact p.Prime] (ht₁ : 1 ≤ t₁) :
    HasCodeType p 0 (zpSqAlpha2 p t₁ t₂) t₁ t₂ (zpSqAdditiveGHCode p t₁ t₂ ht₁) := by
  rw [hasCodeType_def]
  let hom := (zpSqComboHom p t₁ t₂ ht₁).rangeRestrict
  have hbij : Function.Bijective hom := by
    refine ⟨?_, AddMonoidHom.rangeRestrict_surjective _⟩
    intro a b h
    exact zpSqComboHom_injective p t₁ t₂ ht₁ (congrArg Subtype.val h)
  exact ⟨(AddEquiv.ofBijective hom hbij).symm⟩

private def zmodSqEquivProd (p : ℕ) [Fact p.Prime] : ZMod (p ^ 2) ≃ Fin p × Fin p :=
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  { toFun := fun z ↦
      (⟨z.val % p, Nat.mod_lt _ hp.pos⟩,
       ⟨z.val / p, by
         have hlt : z.val < p * p := by simpa only [sq] using ZMod.val_lt z
         exact Nat.div_lt_of_lt_mul hlt⟩)
    invFun := fun q ↦ (q.1.val + p * q.2.val : ℕ)
    left_inv := fun z ↦ by
      have h := Nat.div_add_mod z.val p
      conv_rhs => rw [← ZMod.natCast_zmod_val z, ← h]
      push_cast; ring
    right_inv := fun q ↦ by
      have hlt : q.1.val + p * q.2.val < p ^ 2 := by
        calc q.1.val + p * q.2.val < p + p * q.2.val := by omega
          _ = p * (q.2.val + 1) := by ring
          _ ≤ p * p := Nat.mul_le_mul_left p q.2.isLt
          _ = p ^ 2 := (sq p).symm
      have hval : ((q.1.val + p * q.2.val : ℕ) : ZMod (p ^ 2)).val = q.1.val + p * q.2.val :=
        ZMod.val_natCast_of_lt hlt
      ext
      · rw [Fin.val_mk, hval, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt q.1.isLt]
      · rw [Fin.val_mk, hval, mul_comm p, Nat.add_mul_div_right _ _ hp.pos,
          Nat.div_eq_of_lt q.1.isLt, zero_add] }

private lemma zmodSqEquivProd_symm_val_zmodp {p : ℕ} [Fact p.Prime] (lo hi : Fin p) :
    (((zmodSqEquivProd p).symm (lo, hi)).val : ZMod p) = (lo.val : ZMod p) := by
  have hp : p.Prime := Fact.out
  have hlt : lo.val + p * hi.val < p ^ 2 := by
    calc lo.val + p * hi.val < p + p * hi.val := by omega
      _ = p * (hi.val + 1) := by ring
      _ ≤ p * p := Nat.mul_le_mul_left p hi.isLt
      _ = p ^ 2 := (sq p).symm
  change (((lo.val + p * hi.val : ℕ) : ZMod (p ^ 2)).val : ZMod p) = (lo.val : ZMod p)
  rw [ZMod.val_natCast_of_lt hlt]
  push_cast
  simp

private lemma count_carletGrayMap_zmodSq {p : ℕ} [Fact p.Prime] (a : ZMod p) :
    ∑ z : ZMod (p ^ 2), #{j : Fin p | Coding.carletGrayMap p z j = a} = p ^ 2 := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have heq : ∀ lo hi : Fin p,
      Coding.carletGrayMap p ((zmodSqEquivProd p).symm (lo, hi)) =
        fun j ↦ (hi.val : ZMod p) + (j.val : ZMod p) * (lo.val : ZMod p) := by
    intro lo hi
    ext j
    have hlt : lo.val + p * hi.val < p ^ 2 := by
      calc lo.val + p * hi.val < p + p * hi.val := by omega
        _ = p * (hi.val + 1) := by ring
        _ ≤ p * p := Nat.mul_le_mul_left p hi.isLt
        _ = p ^ 2 := (sq p).symm
    have hval : ((zmodSqEquivProd p).symm (lo, hi)).val = lo.val + p * hi.val :=
      ZMod.val_natCast_of_lt hlt
    rw [Coding.carletGrayMap_apply, Coding.pAryHigh_def, Coding.pAryLow_def, hval, mul_comm p,
      Nat.add_mul_div_right _ _ hp.pos, Nat.div_eq_of_lt lo.isLt, zero_add,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt lo.isLt, add_comm]
  rw [← Equiv.sum_comp (zmodSqEquivProd p).symm, Fintype.sum_prod_type]
  simp_rw [heq]
  simp only [Finset.card_filter]
  have hper_lo : ∀ lo : Fin p, (∑ hi : Fin p, ∑ j : Fin p,
      if (hi.val : ZMod p) + (j.val : ZMod p) * (lo.val : ZMod p) = a then 1 else 0) = p := by
    intro lo
    rw [Finset.sum_comm]
    have hper_j : ∀ j : Fin p, (∑ hi : Fin p,
        if (hi.val : ZMod p) + (j.val : ZMod p) * (lo.val : ZMod p) = a then 1 else 0) = 1 := by
      intro j
      let target := a - (j.val : ZMod p) * (lo.val : ZMod p)
      let hi₀ : Fin p := ⟨target.val, ZMod.val_lt _⟩
      rw [Finset.sum_eq_single hi₀]
      · simp [hi₀, target]
      · intro hi _ hne
        rw [ite_eq_right_iff]
        intro hEq
        exfalso; apply hne
        apply Fin.ext
        have h1 : (hi.val : ZMod p) = target := by
          dsimp only [target]; rw [← hEq]; ring
        rw [← ZMod.val_natCast_of_lt hi.isLt, h1]
      · intro hi; exact absurd (Finset.mem_univ hi₀) hi
    simp [hper_j]
  simp only [hper_lo, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, sq]

private lemma sum_ite_mul_add_zmod {p : ℕ} [Fact p.Prime] {u : ZMod p} (hu : u ≠ 0)
    (b a : ZMod p) :
    (∑ z : ZMod p, if b + u * z = a then 1 else 0) = 1 := by
  let z₀ := (a - b) * u⁻¹
  rw [Finset.sum_eq_single z₀]
  · have hEq : b + u * z₀ = a := by
      dsimp only [z₀]
      rw [← mul_assoc, mul_comm u (a - b), mul_assoc, mul_inv_cancel₀ hu, mul_one]
      ring
    simp [hEq]
  · intro z _ hz
    rw [ite_eq_right_iff]
    intro h
    exfalso; apply hz
    calc z = u⁻¹ * (u * z) := by rw [← mul_assoc, inv_mul_cancel₀ hu, one_mul]
      _ = u⁻¹ * (a - b) := by rw [← h]; ring
      _ = z₀ := by ring
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma sum_zmodSq_gray_mul_p_add {p : ℕ} [Fact p.Prime] (rest : ZMod (p ^ 2))
    {u0 : ZMod p} (hu0 : u0 ≠ 0) (a : ZMod p) :
    (∑ z : ZMod (p ^ 2), ∑ j : Fin p,
      if Coding.carletGrayMap p
          (rest + ((u0 * (z.val : ZMod p)).val : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) j = a
      then 1 else 0) = p ^ 2 := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have heq : ∀ (z : ZMod (p ^ 2)) (j : Fin p),
      Coding.carletGrayMap p
          (rest + ((u0 * (z.val : ZMod p)).val : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) j =
        Coding.carletGrayMap p rest j + u0 * (z.val : ZMod p) := by
    intro z j
    rw [Coding.carletGrayMap_add_mul_p, Pi.add_apply]
  simp_rw [heq]
  rw [Finset.sum_comm]
  have hper_j : ∀ j : Fin p,
      (∑ z : ZMod (p ^ 2),
        if Coding.carletGrayMap p rest j + u0 * (z.val : ZMod p) = a then 1 else 0) = p := by
    intro j
    rw [← Equiv.sum_comp (zmodSqEquivProd p).symm, Fintype.sum_prod_type, Finset.sum_comm]
    have hper_hi : ∀ hi : Fin p,
        (∑ lo : Fin p,
          if Coding.carletGrayMap p rest j +
              u0 * (((zmodSqEquivProd p).symm (lo, hi)).val : ZMod p) = a
          then 1 else 0) = 1 := by
      intro hi
      simp_rw [zmodSqEquivProd_symm_val_zmodp]
      let eFin : Fin p ≃ ZMod p :=
        { toFun := fun k ↦ (k.val : ZMod p)
          invFun := fun x ↦ ⟨x.val, ZMod.val_lt x⟩
          left_inv := fun k ↦ Fin.ext (ZMod.val_natCast_of_lt k.isLt)
          right_inv := fun x ↦ ZMod.natCast_zmod_val x }
      let f : ZMod p → ℕ := fun z ↦ if Coding.carletGrayMap p rest j + u0 * z = a then 1 else 0
      change (∑ lo : Fin p, f (eFin lo)) = 1
      rw [Equiv.sum_comp eFin f]
      exact sum_ite_mul_add_zmod hu0 (Coding.carletGrayMap p rest j) a
    simp only [hper_hi, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one]
  simp only [hper_j, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, sq]

private lemma zmod_mul_p_cast_mul_val {p : ℕ} [Fact p.Prime] (e : ZMod (p ^ 2)) (z : ℕ) :
    ((p : ZMod (p ^ 2)) * e) * (z : ZMod (p ^ 2)) =
      (((e.val : ZMod p) * (z : ZMod p)).val : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have hmul : (((e.val : ZMod p) * (z : ZMod p)).val * p) % p ^ 2 = (e.val * z * p) % p ^ 2 := by
    rw [show ((e.val : ZMod p) * (z : ZMod p)).val = (e.val * z) % p by
      rw [← Nat.cast_mul, ZMod.val_natCast]]
    have hdiv := Nat.div_add_mod (e.val * z) p
    conv_rhs => rw [← hdiv]
    have hrw : (p * (e.val * z / p) + e.val * z % p) * p =
        (e.val * z % p) * p + (e.val * z / p) * p ^ 2 := by ring
    rw [hrw, Nat.add_mul_mod_self_right]
  have hcast : ((((e.val : ZMod p) * (z : ZMod p)).val * p : ℕ) : ZMod (p ^ 2)) =
      ((e.val * z * p : ℕ) : ZMod (p ^ 2)) := by
    rw [← ZMod.natCast_mod _ (p ^ 2), hmul, ZMod.natCast_mod]
  push_cast at hcast
  rw [hcast, ZMod.natCast_zmod_val]
  ring

private lemma count_carletGrayMap_zpSqComboHom {p : ℕ} [Fact p.Prime] (t₁ t₂ : ℕ)
    (ht₁ : 1 ≤ t₁) (k₀ : ZMod (p ^ 2)) (c' : Fin (t₁ - 1) → ZMod (p ^ 2))
    (d : Fin t₂ → ZMod p)
    (hnot : ¬ ∃ lam : ZMod p, k₀ = liftMulP p lam ∧ c' = 0 ∧ d = 0)
    (a : ZMod p) :
    (∑ col : Fin (zpSqAlpha2 p t₁ t₂),
        #{j : Fin p |
          Coding.carletGrayMap p ((zpSqComboHom p t₁ t₂ ht₁ (fun i ↦
            if h0 : i.val = 0 then k₀ else c' ⟨i.val - 1, by have := i.isLt; omega⟩, d)).2 col)
            j = a}) =
      zpSqAlpha2 p t₁ t₂ := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  let cd₀ : (Fin t₁ → ZMod (p ^ 2)) × (Fin t₂ → ZMod p) :=
    (fun i ↦ if h0 : i.val = 0 then k₀ else c' ⟨i.val - 1, by have := i.isLt; omega⟩, d)
  have hcol_form : ∀ x y,
      (zpSqComboHom p t₁ t₂ ht₁ cd₀).2 ((zpSqColEquiv p t₁ t₂ ht₁).symm (x, y)) =
        k₀ + (∑ i : Fin (t₁ - 1), c' i * x i) + (∑ j : Fin t₂, liftMulP p (d j) * (y j).val) := by
    intro x y
    rw [zpSqComboHom_apply_snd, Equiv.apply_symm_apply]
    dsimp only [cd₀]
    simp only [↓reduceDIte, Nat.succ_ne_zero, Nat.add_sub_cancel]
  simp_rw [Finset.card_filter]
  change (∑ col : Fin (zpSqAlpha2 p t₁ t₂), ∑ j : Fin p,
    if Coding.carletGrayMap p ((zpSqComboHom p t₁ t₂ ht₁ cd₀).2 col) j = a then 1 else 0) =
    zpSqAlpha2 p t₁ t₂
  rw [← Equiv.sum_comp (zpSqColEquiv p t₁ t₂ ht₁).symm, Fintype.sum_prod_type]
  simp_rw [hcol_form]
  by_cases hc'_nmod : ∃ i₀ : Fin (t₁ - 1), (c' i₀).val % p ≠ 0
  · obtain ⟨i₀, hi₀⟩ := hc'_nmod
    have hcop : Nat.Coprime (c' i₀).val (p ^ 2) :=
      (hp.coprime_iff_not_dvd.mpr (Nat.dvd_iff_mod_eq_zero.not.mpr hi₀)).symm.pow_right 2
    obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime _ _).mpr hcop
    let splitX :
        (Fin (t₁ - 1) → ZMod (p ^ 2)) ≃
          ZMod (p ^ 2) × {x : Fin (t₁ - 1) → ZMod (p ^ 2) // x i₀ = 0} :=
      { toFun := fun x ↦ (x i₀, ⟨Function.update x i₀ 0, Function.update_self _ _ _⟩)
        invFun := fun q ↦ Function.update q.2.1 i₀ q.1
        left_inv := fun x ↦ by ext k; by_cases hk : k = i₀ <;> simp [hk]
        right_inv := fun ⟨b, ⟨x, hx⟩⟩ ↦ by
          refine Prod.ext (Function.update_self _ _ _) (Subtype.ext ?_)
          ext k; by_cases hk : k = i₀
          · subst hk; simp only [Function.update_self, hx]
          · simp only [Function.update_of_ne hk] }
    have hcard_rest :
        Fintype.card {x : Fin (t₁ - 1) → ZMod (p ^ 2) // x i₀ = 0} * p ^ t₂ =
          p ^ (2 * (t₁ - 2) + t₂) := by
      have htot := Fintype.card_congr splitX
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card] at htot
      have hsub1 : 1 ≤ t₁ - 1 := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) i₀.isLt)
      have hpow : (p ^ 2) ^ (t₁ - 1) = p ^ 2 * (p ^ 2) ^ (t₁ - 2) := by
        have : t₁ - 1 = (t₁ - 2) + 1 := by omega
        rw [this, pow_succ']
      rw [hpow] at htot
      have hcard_x : Fintype.card {x : Fin (t₁ - 1) → ZMod (p ^ 2) // x i₀ = 0} =
          (p ^ 2) ^ (t₁ - 2) :=
        Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) htot.symm
      rw [hcard_x, ← pow_mul, ← pow_add]
    have hinner : ∀ (y : Fin t₂ → ZMod p)
        (xrest : {x : Fin (t₁ - 1) → ZMod (p ^ 2) // x i₀ = 0}),
        (∑ z : ZMod (p ^ 2), ∑ j : Fin p,
          if Coding.carletGrayMap p (k₀ + (∑ i, c' i * Function.update xrest.1 i₀ z i) +
            ∑ j, liftMulP p (d j) * (y j).val) j = a then 1 else 0) = p ^ 2 := by
      intro y xrest
      let rest : ZMod (p ^ 2) :=
        k₀ + (∑ i, c' i * xrest.1 i) + ∑ j, liftMulP p (d j) * (y j).val
      have heq_z : ∀ z : ZMod (p ^ 2),
          k₀ + (∑ i, c' i * Function.update xrest.1 i₀ z i) +
              ∑ j, liftMulP p (d j) * (y j).val =
            rest + (u : ZMod (p ^ 2)) * z := by
        intro z
        have hsum_upd :
            (∑ i : Fin (t₁ - 1), c' i * Function.update xrest.1 i₀ z i) =
              (∑ i : Fin (t₁ - 1), c' i * xrest.1 i) + c' i₀ * z := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
            ← Finset.add_sum_erase _ (fun i ↦ c' i * xrest.1 i) (Finset.mem_univ i₀)]
          simp only [Function.update_self, xrest.2, mul_zero, zero_add]
          rw [add_comm]
          congr 1
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
        rw [hsum_upd, ← ZMod.natCast_zmod_val (c' i₀), ← hu]
        simp only [rest]; ring
      simp_rw [heq_z]
      let shiftEquiv : ZMod (p ^ 2) ≃ ZMod (p ^ 2) :=
        { toFun := fun z ↦ rest + (u : ZMod (p ^ 2)) * z
          invFun := fun z ↦ ((u⁻¹ : (ZMod (p ^ 2))ˣ) : ZMod (p ^ 2)) * (z - rest)
          left_inv := fun z ↦ by
            calc ((u⁻¹ : (ZMod (p ^ 2))ˣ) : ZMod (p ^ 2)) *
                  (rest + (u : ZMod (p ^ 2)) * z - rest)
                = ((u⁻¹ * u : (ZMod (p ^ 2))ˣ) : ZMod (p ^ 2)) * z := by push_cast; ring
              _ = z := by simp
          right_inv := fun z ↦ by
            calc rest + (u : ZMod (p ^ 2)) *
                  (((u⁻¹ : (ZMod (p ^ 2))ˣ) : ZMod (p ^ 2)) * (z - rest))
                = rest + ((u * u⁻¹ : (ZMod (p ^ 2))ˣ) : ZMod (p ^ 2)) * (z - rest) := by
                    push_cast; ring
              _ = z := by simp }
      have hshift : ∀ z, rest + (u : ZMod (p ^ 2)) * z = shiftEquiv z := fun _ ↦ rfl
      simp_rw [hshift]
      rw [Equiv.sum_comp shiftEquiv (fun z ↦ ∑ j : Fin p,
        if Coding.carletGrayMap p z j = a then 1 else 0)]
      simpa only [Finset.card_filter] using count_carletGrayMap_zmodSq a
    have hper_y : ∀ y : Fin t₂ → ZMod p,
        (∑ x : Fin (t₁ - 1) → ZMod (p ^ 2), ∑ j : Fin p,
          if Coding.carletGrayMap p (k₀ + (∑ i, c' i * x i) +
            ∑ j, liftMulP p (d j) * (y j).val) j = a then 1 else 0) =
          Fintype.card {x : Fin (t₁ - 1) → ZMod (p ^ 2) // x i₀ = 0} * p ^ 2 := by
      intro y
      rw [← Equiv.sum_comp splitX.symm, Fintype.sum_prod_type, Finset.sum_comm]
      calc (∑ xrest : {x : Fin (t₁ - 1) → ZMod (p ^ 2) // x i₀ = 0},
              ∑ z : ZMod (p ^ 2), ∑ j : Fin p,
                if Coding.carletGrayMap p (k₀ + (∑ i, c' i * (splitX.symm (z, xrest)) i) +
                  ∑ j, liftMulP p (d j) * (y j).val) j = a then 1 else 0)
          = ∑ _xrest : {x : Fin (t₁ - 1) → ZMod (p ^ 2) // x i₀ = 0}, p ^ 2 :=
              Finset.sum_congr rfl fun xrest _ ↦ hinner y xrest
        _ = Fintype.card {x : Fin (t₁ - 1) → ZMod (p ^ 2) // x i₀ = 0} * p ^ 2 := by
              simp [Finset.sum_const, smul_eq_mul]
    rw [Finset.sum_comm]
    calc (∑ y : Fin t₂ → ZMod p, ∑ x : Fin (t₁ - 1) → ZMod (p ^ 2), ∑ j : Fin p,
            if Coding.carletGrayMap p (k₀ + (∑ i, c' i * x i) +
              ∑ j, liftMulP p (d j) * (y j).val) j = a then 1 else 0)
        = ∑ _y : Fin t₂ → ZMod p,
            Fintype.card {x : Fin (t₁ - 1) → ZMod (p ^ 2) // x i₀ = 0} * p ^ 2 :=
            Finset.sum_congr rfl fun y _ ↦ hper_y y
      _ = p ^ t₂ * (Fintype.card {x : Fin (t₁ - 1) → ZMod (p ^ 2) // x i₀ = 0} * p ^ 2) := by
            simp [Finset.sum_const, ZMod.card, smul_eq_mul]
      _ = (Fintype.card {x : Fin (t₁ - 1) → ZMod (p ^ 2) // x i₀ = 0} * p ^ t₂) * p ^ 2 := by
            ring
      _ = p ^ (2 * (t₁ - 2) + t₂) * p ^ 2 := by rw [hcard_rest]
      _ = zpSqAlpha2 p t₁ t₂ := by
          rw [← pow_add, zpSqAlpha2_def]
          congr 1
          have : 1 ≤ t₁ - 1 := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) i₀.isLt)
          omega
  · push Not at hc'_nmod
    choose e he using fun i : Fin (t₁ - 1) ↦ (mem_mul_p_iff_mod_eq_zero (c' i)).mpr (hc'_nmod i)
    by_cases he0 : ∃ i₀ : Fin (t₁ - 1), (e i₀).val % p ≠ 0
    · obtain ⟨i₀, hi₀⟩ := he0
      let u0 : ZMod p := (e i₀).val
      have hu0 : u0 ≠ 0 := by
        intro h0
        have h1 := congrArg ZMod.val h0
        rw [ZMod.val_natCast, ZMod.val_zero] at h1
        exact hi₀ h1
      let splitX :
          (Fin (t₁ - 1) → ZMod (p ^ 2)) ≃
            ZMod (p ^ 2) × {x : Fin (t₁ - 1) → ZMod (p ^ 2) // x i₀ = 0} :=
        { toFun := fun x ↦ (x i₀, ⟨Function.update x i₀ 0, Function.update_self _ _ _⟩)
          invFun := fun q ↦ Function.update q.2.1 i₀ q.1
          left_inv := fun x ↦ by ext k; by_cases hk : k = i₀ <;> simp [hk]
          right_inv := fun ⟨b, ⟨x, hx⟩⟩ ↦ by
            refine Prod.ext (Function.update_self _ _ _) (Subtype.ext ?_)
            ext k; by_cases hk : k = i₀
            · subst hk; simp only [Function.update_self, hx]
            · simp only [Function.update_of_ne hk] }
      have hcard_rest :
          Fintype.card {x : Fin (t₁ - 1) → ZMod (p ^ 2) // x i₀ = 0} * p ^ t₂ =
            p ^ (2 * (t₁ - 2) + t₂) := by
        have htot := Fintype.card_congr splitX
        rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card] at htot
        have hsub1 : 1 ≤ t₁ - 1 := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) i₀.isLt)
        have hpow : (p ^ 2) ^ (t₁ - 1) = p ^ 2 * (p ^ 2) ^ (t₁ - 2) := by
          have : t₁ - 1 = (t₁ - 2) + 1 := by omega
          rw [this, pow_succ']
        rw [hpow] at htot
        have hcard_x : Fintype.card {x : Fin (t₁ - 1) → ZMod (p ^ 2) // x i₀ = 0} =
            (p ^ 2) ^ (t₁ - 2) :=
          Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) htot.symm
        rw [hcard_x, ← pow_mul, ← pow_add]
      have hinner : ∀ (y : Fin t₂ → ZMod p)
          (xrest : {x : Fin (t₁ - 1) → ZMod (p ^ 2) // x i₀ = 0}),
          (∑ z : ZMod (p ^ 2), ∑ j : Fin p,
            if Coding.carletGrayMap p (k₀ + (∑ i, c' i * Function.update xrest.1 i₀ z i) +
              ∑ j, liftMulP p (d j) * (y j).val) j = a then 1 else 0) = p ^ 2 := by
        intro y xrest
        let rest : ZMod (p ^ 2) :=
          k₀ + (∑ i, c' i * xrest.1 i) + ∑ j, liftMulP p (d j) * (y j).val
        have hsum_upd : ∀ z : ZMod (p ^ 2),
            k₀ + (∑ i, c' i * Function.update xrest.1 i₀ z i) +
                ∑ j, liftMulP p (d j) * (y j).val =
              rest + ((u0 * (z.val : ZMod p)).val : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) := by
          intro z
          have h1 :
              (∑ i : Fin (t₁ - 1), c' i * Function.update xrest.1 i₀ z i) =
                (∑ i : Fin (t₁ - 1), c' i * xrest.1 i) + c' i₀ * z := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
              ← Finset.add_sum_erase _ (fun i ↦ c' i * xrest.1 i) (Finset.mem_univ i₀)]
            simp only [Function.update_self, xrest.2, mul_zero, zero_add]
            rw [add_comm]
            congr 1
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
          rw [h1, he i₀]
          have hmul : ((p : ZMod (p ^ 2)) * e i₀) * z =
              ((u0 * (z.val : ZMod p)).val : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) := by
            calc ((p : ZMod (p ^ 2)) * e i₀) * z
                = ((p : ZMod (p ^ 2)) * e i₀) * (z.val : ZMod (p ^ 2)) := by
                    rw [ZMod.natCast_zmod_val]
              _ = (((e i₀).val : ZMod p) * (z.val : ZMod p)).val * (p : ZMod (p ^ 2)) :=
                    zmod_mul_p_cast_mul_val (e i₀) z.val
              _ = ((u0 * (z.val : ZMod p)).val : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) := rfl
          rw [hmul]; simp only [rest]; ring
        simp_rw [hsum_upd]
        exact sum_zmodSq_gray_mul_p_add rest hu0 a
      have hper_y : ∀ y : Fin t₂ → ZMod p,
          (∑ x : Fin (t₁ - 1) → ZMod (p ^ 2), ∑ j : Fin p,
            if Coding.carletGrayMap p (k₀ + (∑ i, c' i * x i) +
              ∑ j, liftMulP p (d j) * (y j).val) j = a then 1 else 0) =
            Fintype.card {x : Fin (t₁ - 1) → ZMod (p ^ 2) // x i₀ = 0} * p ^ 2 := by
        intro y
        rw [← Equiv.sum_comp splitX.symm, Fintype.sum_prod_type, Finset.sum_comm]
        calc (∑ xrest : {x : Fin (t₁ - 1) → ZMod (p ^ 2) // x i₀ = 0},
                ∑ z : ZMod (p ^ 2), ∑ j : Fin p,
                  if Coding.carletGrayMap p (k₀ + (∑ i, c' i * (splitX.symm (z, xrest)) i) +
                    ∑ j, liftMulP p (d j) * (y j).val) j = a then 1 else 0)
            = ∑ _xrest : {x : Fin (t₁ - 1) → ZMod (p ^ 2) // x i₀ = 0}, p ^ 2 :=
                Finset.sum_congr rfl fun xrest _ ↦ hinner y xrest
          _ = Fintype.card {x : Fin (t₁ - 1) → ZMod (p ^ 2) // x i₀ = 0} * p ^ 2 := by
                simp [Finset.sum_const, smul_eq_mul]
      rw [Finset.sum_comm]
      calc (∑ y : Fin t₂ → ZMod p, ∑ x : Fin (t₁ - 1) → ZMod (p ^ 2), ∑ j : Fin p,
              if Coding.carletGrayMap p (k₀ + (∑ i, c' i * x i) +
                ∑ j, liftMulP p (d j) * (y j).val) j = a then 1 else 0)
          = ∑ _y : Fin t₂ → ZMod p,
              Fintype.card {x : Fin (t₁ - 1) → ZMod (p ^ 2) // x i₀ = 0} * p ^ 2 :=
              Finset.sum_congr rfl fun y _ ↦ hper_y y
        _ = p ^ t₂ * (Fintype.card {x : Fin (t₁ - 1) → ZMod (p ^ 2) // x i₀ = 0} * p ^ 2) := by
              simp [Finset.sum_const, ZMod.card, smul_eq_mul]
        _ = (Fintype.card {x : Fin (t₁ - 1) → ZMod (p ^ 2) // x i₀ = 0} * p ^ t₂) * p ^ 2 := by
              ring
        _ = p ^ (2 * (t₁ - 2) + t₂) * p ^ 2 := by rw [hcard_rest]
        _ = zpSqAlpha2 p t₁ t₂ := by
            rw [← pow_add, zpSqAlpha2_def]
            congr 1
            have : 1 ≤ t₁ - 1 := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) i₀.isLt)
            omega
    · push Not at he0
      have hc'0 : c' = 0 := by
        ext i
        obtain ⟨q, hq⟩ := (mem_mul_p_iff_mod_eq_zero (e i)).mpr (he0 i)
        rw [he i, hq, ← mul_assoc]
        have hp2 : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by
          have h := ZMod.natCast_self (p ^ 2); push_cast at h; simpa [sq] using h
        rw [hp2, zero_mul]
        rfl
      by_cases hd0 : d = 0
      · have hk₀_nmod : k₀.val % p ≠ 0 := by
          intro hmod
          apply hnot
          refine ⟨(Coding.pAryHigh p k₀ : ZMod p), ?_, hc'0, hd0⟩
          have hdecomp := Coding.pAryLow_add_mul_p hp.pos k₀
          have hlow0 : Coding.pAryLow p k₀ = 0 := by rw [Coding.pAryLow_def]; exact hmod
          rw [hlow0, Nat.cast_zero, zero_add] at hdecomp
          rw [liftMulP_apply, ZMod.val_natCast_of_lt (Coding.pAryHigh_lt hp.pos k₀), mul_comm]
          exact hdecomp.symm
        have hnmem : ¬ ∃ y : ZMod (p ^ 2), k₀ - 0 = (p : ZMod (p ^ 2)) * y := by
          rintro ⟨y, hy⟩
          rw [sub_zero] at hy
          exact hk₀_nmod ((mem_mul_p_iff_mod_eq_zero k₀).mp ⟨y, hy⟩)
        have hper_col : ∀ (x : Fin (t₁ - 1) → ZMod (p ^ 2)) (y : Fin t₂ → ZMod p),
            (∑ j : Fin p,
              if Coding.carletGrayMap p (k₀ + (∑ i, c' i * x i) +
                ∑ j, liftMulP p (d j) * (y j).val) j = a then 1 else 0) = 1 := by
          intro x y
          simp only [hc'0, hd0, Pi.zero_apply, zero_mul, liftMulP_zero, Finset.sum_const_zero,
            add_zero]
          have h1 := (grayMap_diff_dichotomy k₀ 0).2 hnmem a
          simp only [Coding.carletGrayMap_zero, Pi.zero_apply, sub_zero] at h1
          rw [← Finset.card_filter]
          exact h1
        simp_rw [hper_col, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          ZMod.card, smul_eq_mul, mul_one, ← pow_mul, ← pow_add, zpSqAlpha2_def]
        congr 1; omega
      · have hd_ex : ∃ j₀ : Fin t₂, d j₀ ≠ 0 := by
          by_contra h; push Not at h; exact hd0 (funext h)
        obtain ⟨j₀, hj₀⟩ := hd_ex
        have ht2_pos : 0 < t₂ := Nat.lt_of_le_of_lt (Nat.zero_le _) j₀.isLt
        let splitY : (Fin t₂ → ZMod p) ≃ ZMod p × {y : Fin t₂ → ZMod p // y j₀ = 0} :=
          { toFun := fun y ↦ (y j₀, ⟨Function.update y j₀ 0, Function.update_self _ _ _⟩)
            invFun := fun q ↦ Function.update q.2.1 j₀ q.1
            left_inv := fun y ↦ by ext k; by_cases hk : k = j₀ <;> simp [hk]
            right_inv := fun ⟨b, ⟨y, hy⟩⟩ ↦ by
              refine Prod.ext (Function.update_self _ _ _) (Subtype.ext ?_)
              ext k; by_cases hk : k = j₀
              · subst hk; simp only [Function.update_self, hy]
              · simp only [Function.update_of_ne hk] }
        have hcard_y : Fintype.card {y : Fin t₂ → ZMod p // y j₀ = 0} = p ^ (t₂ - 1) := by
          have htot := Fintype.card_congr splitY
          rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card] at htot
          have hpow : p ^ t₂ = p * p ^ (t₂ - 1) := by
            conv_lhs => rw [show t₂ = (t₂ - 1) + 1 by omega, pow_succ']
          rw [hpow] at htot
          exact Nat.eq_of_mul_eq_mul_left hp.pos htot.symm
        have hinner : ∀ (x : Fin (t₁ - 1) → ZMod (p ^ 2))
            (yrest : {y : Fin t₂ → ZMod p // y j₀ = 0}),
            (∑ z : ZMod p, ∑ j : Fin p,
              if Coding.carletGrayMap p (k₀ + (∑ i, c' i * x i) +
                ∑ k, liftMulP p (d k) * (Function.update yrest.1 j₀ z k).val) j = a
              then 1 else 0) = p := by
          intro x yrest
          let rest : ZMod (p ^ 2) :=
            k₀ + (∑ i, c' i * x i) + ∑ k, liftMulP p (d k) * (yrest.1 k).val
          have heq_z : ∀ z : ZMod p,
              k₀ + (∑ i, c' i * x i) +
                  ∑ k, liftMulP p (d k) * (Function.update yrest.1 j₀ z k).val =
                rest + ((d j₀ * z).val : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) := by
            intro z
            have hsum_upd :
                (∑ k : Fin t₂, liftMulP p (d k) * (Function.update yrest.1 j₀ z k).val) =
                  (∑ k : Fin t₂, liftMulP p (d k) * (yrest.1 k).val) +
                    liftMulP p (d j₀) * (z.val : ZMod (p ^ 2)) := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
                ← Finset.add_sum_erase _ (fun k ↦ liftMulP p (d k) * (yrest.1 k).val)
                  (Finset.mem_univ j₀)]
              simp only [Function.update_self, yrest.2, ZMod.val_zero, Nat.cast_zero, mul_zero,
                zero_add]
              rw [add_comm]
              congr 1
              refine Finset.sum_congr rfl fun k hk ↦ ?_
              rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
            rw [hsum_upd]
            have hmul : liftMulP p (d j₀) * (z.val : ZMod (p ^ 2)) =
                ((d j₀ * z).val : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) := by
              rw [liftMulP_apply]
              have hval : (d j₀ * z).val = ((d j₀).val * z.val) % p := ZMod.val_mul _ _
              have hdiv := Nat.div_add_mod ((d j₀).val * z.val) p
              have hp2 : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by
                have h := ZMod.natCast_self (p ^ 2); push_cast at h; simpa [sq] using h
              have hc : ((d j₀).val : ZMod (p ^ 2)) * (z.val : ZMod (p ^ 2)) =
                  (p : ZMod (p ^ 2)) * (((d j₀).val * z.val / p : ℕ) : ZMod (p ^ 2)) +
                    (((d j₀ * z).val : ℕ) : ZMod (p ^ 2)) := by
                norm_cast
                conv_lhs => rw [← hdiv, ← hval]
              calc (p : ZMod (p ^ 2)) * ((d j₀).val : ZMod (p ^ 2)) * (z.val : ZMod (p ^ 2))
                  = (p : ZMod (p ^ 2)) *
                      (((d j₀).val : ZMod (p ^ 2)) * (z.val : ZMod (p ^ 2))) := by
                      ring
                _ = (p : ZMod (p ^ 2)) *
                      ((p : ZMod (p ^ 2)) * (((d j₀).val * z.val / p : ℕ) : ZMod (p ^ 2)) +
                        (((d j₀ * z).val : ℕ) : ZMod (p ^ 2))) := by rw [hc]
                _ = ((p : ZMod (p ^ 2)) * p) * (((d j₀).val * z.val / p : ℕ) : ZMod (p ^ 2)) +
                      ((d j₀ * z).val : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) := by ring
                _ = ((d j₀ * z).val : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) := by
                      rw [hp2, zero_mul, zero_add]
            rw [hmul]; simp only [rest]; ring
          simp_rw [heq_z, Coding.carletGrayMap_add_mul_p, Pi.add_apply]
          rw [Finset.sum_comm]
          have hper_j : ∀ j : Fin p,
              (∑ z : ZMod p, if Coding.carletGrayMap p rest j + d j₀ * z = a then 1 else 0) =
                1 := fun j ↦ sum_ite_mul_add_zmod hj₀ (Coding.carletGrayMap p rest j) a
          simp only [hper_j, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
            mul_one]
        have hper_x : ∀ x : Fin (t₁ - 1) → ZMod (p ^ 2),
            (∑ y : Fin t₂ → ZMod p, ∑ j : Fin p,
              if Coding.carletGrayMap p (k₀ + (∑ i, c' i * x i) +
                ∑ k, liftMulP p (d k) * (y k).val) j = a
              then 1 else 0) = p ^ t₂ := by
          intro x
          rw [← Equiv.sum_comp splitY.symm, Fintype.sum_prod_type, Finset.sum_comm]
          calc (∑ yrest : {y : Fin t₂ → ZMod p // y j₀ = 0}, ∑ z : ZMod p, ∑ j : Fin p,
                  if Coding.carletGrayMap p (k₀ + (∑ i, c' i * x i) +
                    ∑ k, liftMulP p (d k) * ((splitY.symm (z, yrest)) k).val) j = a
                  then 1 else 0)
              = ∑ _yrest : {y : Fin t₂ → ZMod p // y j₀ = 0}, p :=
                  Finset.sum_congr rfl fun yrest _ ↦ hinner x yrest
            _ = Fintype.card {y : Fin t₂ → ZMod p // y j₀ = 0} * p := by
                  simp [Finset.sum_const, smul_eq_mul]
            _ = p ^ (t₂ - 1) * p := by rw [hcard_y]
            _ = p ^ t₂ := by conv_rhs => rw [show t₂ = (t₂ - 1) + 1 by omega, pow_succ]
        calc (∑ x : Fin (t₁ - 1) → ZMod (p ^ 2), ∑ y : Fin t₂ → ZMod p, ∑ j : Fin p,
                if Coding.carletGrayMap p (k₀ + (∑ i, c' i * x i) +
                  ∑ k, liftMulP p (d k) * (y k).val) j = a then 1 else 0)
            = ∑ _x : Fin (t₁ - 1) → ZMod (p ^ 2), p ^ t₂ :=
                Finset.sum_congr rfl fun x _ ↦ hper_x x
          _ = zpSqAlpha2 p t₁ t₂ := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
                  ZMod.card, smul_eq_mul, ← pow_mul, ← pow_add, zpSqAlpha2_def]
                congr 1; omega

/-- For every prime $p$ and $t_1 \ge 1, t_2 \ge 0$, `zpSqAdditiveGHCode p t₁ t₂ ht₁` is a
$\mathbb{Z}_p\mathbb{Z}_{p^2}$-additive GH code of type $(0, p^{2 t_1 + t_2 - 2}; t_1, t_2)$. -/
theorem isZpZp2AdditiveGHCodeOfType_zpSqAdditiveGHCode (p t₁ t₂ : ℕ) [Fact p.Prime]
    (ht₁ : 1 ≤ t₁) :
    IsZpZp2AdditiveGHCodeOfType p 0 (zpSqAlpha2 p t₁ t₂) t₁ t₂
      (zpSqAdditiveGHCode p t₁ t₂ ht₁) := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  rw [isZpZp2AdditiveGHCodeOfType_def]
  refine ⟨hasCodeType_zpSqAdditiveGHCode p t₁ t₂ ht₁, ?_⟩
  rw [isZpZp2AdditiveGHCode_def]
  change Coding.IsGenHadamardCode p (zpSqLinearGHCode p t₁ t₂ ht₁)
  let lam := zpSqAlpha2 p t₁ t₂
  have hlen : 0 + p * zpSqAlpha2 p t₁ t₂ = p * lam := by simp [lam]
  let eIdx : Fin (p * lam) ≃ Fin (0 + p * zpSqAlpha2 p t₁ t₂) := finCongr hlen.symm
  let RowIdx : Type := ZMod p × (Fin (t₁ - 1) → ZMod (p ^ 2)) × (Fin t₂ → ZMod p)
  have hcard_row : Fintype.card RowIdx = p * lam := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fun, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin, ZMod.card, ZMod.card, ← pow_mul, ← pow_add]
    dsimp only [lam]
    rw [zpSqAlpha2_def]
    congr 2; omega
  let eRow₀ := (Fintype.equivFin RowIdx).trans (finCongr hcard_row)
  have hlam_pos : 0 < p * lam := by
    rw [← hcard_row]; exact Fintype.card_pos
  let zeroFin : Fin (p * lam) := ⟨0, hlam_pos⟩
  let eRow : Fin (p * lam) ≃ RowIdx := (eRow₀.trans (Equiv.swap (eRow₀ 0) zeroFin)).symm
  have heRow_zero : eRow zeroFin = (0, 0, 0) := by
    dsimp only [eRow]
    rw [Equiv.symm_apply_eq, Equiv.trans_apply]
    symm
    exact Equiv.swap_apply_left (eRow₀ 0) zeroFin
  let rowToCombo : RowIdx → (Fin t₁ → ZMod (p ^ 2)) × (Fin t₂ → ZMod p) :=
    fun q ↦
      (fun i ↦ if h0 : i.val = 0 then (q.1.val : ZMod (p ^ 2))
        else q.2.1 ⟨i.val - 1, by have := i.isLt; omega⟩, q.2.2)
  let H : Matrix (Fin (p * lam)) (Fin (p * lam)) (ZMod p) :=
    Matrix.of fun i s ↦
      Coding.mixedGrayMap p 0 (zpSqAlpha2 p t₁ t₂)
        (zpSqComboHom p t₁ t₂ ht₁ (rowToCombo (eRow i))) (eIdx s)
  have hH_row0 : ∀ i j : Fin (p * lam), i.val = 0 → H i j = 0 := by
    intro i j hi
    have hi0 : i = zeroFin := Fin.ext hi
    rw [hi0]
    dsimp only [H, Matrix.of_apply]
    rw [heRow_zero]
    have hrc : rowToCombo (0, 0, 0) = 0 := by
      ext k
      · dsimp only [rowToCombo]
        split_ifs <;> simp
      · rfl
    rw [hrc, map_zero, Coding.mixedGrayMap_zero, Pi.zero_apply]
  have hH_col0 : ∀ i j : Fin (p * lam), j.val = 0 → H i j = 0 := by
    intro i j hj
    dsimp only [H, Matrix.of_apply]
    let zcol : Fin (zpSqAlpha2 p t₁ t₂) :=
      ⟨0, by rw [zpSqAlpha2_def]; exact pow_pos hp.pos _⟩
    have hj_eq : eIdx j = Coding.mixedGrayIndexEquiv p 0 (zpSqAlpha2 p t₁ t₂)
        (Sum.inr (zcol, ⟨0, hp.pos⟩)) := by
      apply Fin.ext
      simp [eIdx, zcol, hj, Coding.mixedGrayIndexEquiv_inr]
    rw [hj_eq, Coding.mixedGrayMap_inr, zpSqComboHom_apply_snd, zpSqColEquiv_zero]
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, ZMod.val_zero, Nat.cast_zero,
      add_zero, rowToCombo, ↓reduceDIte]
    have hlt2 : (eRow i).1.val < p ^ 2 :=
      lt_trans (ZMod.val_lt _) (by rw [sq]; exact lt_mul_of_one_lt_right hp.pos hp.one_lt)
    rw [Coding.carletGrayMap_apply, Coding.pAryHigh_def, ZMod.val_natCast_of_lt hlt2,
      Nat.div_eq_of_lt (ZMod.val_lt _)]
    simp
  have hH_gh : H.IsGenHadamard p lam := by
    rw [Matrix.isGenHadamard_def]
    refine ⟨by simp, fun i₁ i₂ hij a ↦ ?_⟩
    let q₁ := eRow i₁
    let q₂ := eRow i₂
    have hq_ne : q₁ ≠ q₂ := fun h ↦ hij (eRow.injective h)
    let k₀ : ZMod (p ^ 2) := (q₁.1.val : ZMod (p ^ 2)) - (q₂.1.val : ZMod (p ^ 2))
    let c' := q₁.2.1 - q₂.2.1
    let d := q₁.2.2 - q₂.2.2
    have hnot : ¬ ∃ l : ZMod p, k₀ = liftMulP p l ∧ c' = 0 ∧ d = 0 := by
      rintro ⟨l, hk, hc', hd⟩
      have hcastp : q₁.1 = q₂.1 := by
        have hdvd : p ∣ p ^ 2 := dvd_pow_self p (by decide : 2 ≠ 0)
        have h1 := congrArg (ZMod.castHom hdvd (ZMod p)) hk
        have hp0 : ZMod.castHom hdvd (ZMod p) (p : ZMod (p ^ 2)) = 0 := by
          rw [map_natCast, ZMod.natCast_self]
        simp only [k₀, map_sub, map_natCast, ZMod.natCast_zmod_val, liftMulP_apply,
          map_mul, hp0, zero_mul] at h1
        exact sub_eq_zero.mp h1
      exact hq_ne (Prod.ext hcastp (Prod.ext (sub_eq_zero.mp hc') (sub_eq_zero.mp hd)))
    let w₁ := zpSqComboHom p t₁ t₂ ht₁ (rowToCombo q₁)
    let w₂ := zpSqComboHom p t₁ t₂ ht₁ (rowToCombo q₂)
    let wdiff := zpSqComboHom p t₁ t₂ ht₁
      (fun i ↦ if h0 : i.val = 0 then k₀ else c' ⟨i.val - 1, by have := i.isLt; omega⟩, d)
    have hw_sub : w₁ - w₂ = wdiff := by
      rw [← map_sub]
      congr 1
      ext i
      · simp only [Prod.fst_sub, Pi.sub_apply, rowToCombo]
        split_ifs <;> rfl
      · rfl
    have hsplit : #{s : Fin (p * lam) | H i₁ s - H i₂ s = a} =
        ∑ col : Fin (zpSqAlpha2 p t₁ t₂),
          #{j : Fin p | Coding.carletGrayMap p (wdiff.2 col) j = a} := by
      let eAll : Fin (p * lam) ≃ Fin (zpSqAlpha2 p t₁ t₂) × Fin p :=
        eIdx.trans (zpSqLenEquiv p (zpSqAlpha2 p t₁ t₂))
      rw [Finset.card_filter, ← Equiv.sum_comp eAll.symm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun col _ ↦ ?_
      have hpt : ∀ j : Fin p,
          (if H i₁ (eAll.symm (col, j)) - H i₂ (eAll.symm (col, j)) = a then 1 else 0) =
            if Coding.carletGrayMap p (w₁.2 col) j - Coding.carletGrayMap p (w₂.2 col) j = a
            then 1 else 0 := by
        intro j
        have h1 : H i₁ (eAll.symm (col, j)) = Coding.carletGrayMap p (w₁.2 col) j := by
          dsimp only [H, Matrix.of_apply, eAll, Equiv.symm_trans_apply]
          rw [Equiv.apply_symm_apply, zpSqLenEquiv_symm_apply, Coding.mixedGrayMap_inr]
        have h2 : H i₂ (eAll.symm (col, j)) = Coding.carletGrayMap p (w₂.2 col) j := by
          dsimp only [H, Matrix.of_apply, eAll, Equiv.symm_trans_apply]
          rw [Equiv.apply_symm_apply, zpSqLenEquiv_symm_apply, Coding.mixedGrayMap_inr]
        rw [h1, h2]
      simp_rw [hpt, ← Finset.card_filter]
      rw [Coding.count_sub_carletGrayMap (w₁.2 col) (w₂.2 col) a, ← hw_sub, Prod.snd_sub,
        Pi.sub_apply]
    rw [hsplit]
    exact count_carletGrayMap_zpSqComboHom t₁ t₂ ht₁ k₀ c' d hnot a
  rw [Coding.isGenHadamardCode_def]
  refine ⟨lam, H.submatrix eIdx.symm eIdx.symm, hlen, hH_gh.submatrix_equiv eIdx.symm eIdx.symm,
    ?_, ?_, ?_⟩
  · intro i j hi; exact hH_row0 (eIdx.symm i) (eIdx.symm j) (by simp [eIdx, hi])
  · intro i j hj; exact hH_col0 (eIdx.symm i) (eIdx.symm j) (by simp [eIdx, hj])
  · rw [zpSqLinearGHCode_eq_range]
    ext w
    simp only [Set.mem_range, Function.comp_apply, Coding.genHadamardCode_def,
      Set.mem_ofPred_eq, Matrix.submatrix_apply]
    constructor
    · rintro ⟨cd, rfl⟩
      let l₀ : ZMod p := (Coding.pAryHigh p (cd.1 ⟨0, by omega⟩) : ZMod p)
      let a₀ : ZMod p := (Coding.pAryLow p (cd.1 ⟨0, by omega⟩) : ZMod p)
      let q : RowIdx := (a₀, fun i ↦ cd.1 ⟨i.val + 1, by omega⟩, cd.2)
      refine ⟨eIdx (eRow.symm q), l₀, ?_⟩
      ext s
      dsimp only [H, Matrix.of_apply]
      rw [eIdx.symm_apply_apply, eRow.apply_symm_apply]
      let shift : MixedWord p 0 (zpSqAlpha2 p t₁ t₂) :=
        (fun _ ↦ l₀, fun _ ↦ (l₀.val : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)))
      have hcd_eq : zpSqComboHom p t₁ t₂ ht₁ cd =
          zpSqComboHom p t₁ t₂ ht₁ (rowToCombo q) + shift := by
        ext col
        · exact Fin.elim0 col
        · have hc0 : cd.1 ⟨0, by omega⟩ =
              (a₀.val : ZMod (p ^ 2)) + (l₀.val : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) := by
            have ha0_val : a₀.val = Coding.pAryLow p (cd.1 ⟨0, by omega⟩) :=
              ZMod.val_natCast_of_lt (by rw [Coding.pAryLow_def]; exact Nat.mod_lt _ hp.pos)
            have hl0_val : l₀.val = Coding.pAryHigh p (cd.1 ⟨0, by omega⟩) :=
              ZMod.val_natCast_of_lt (Coding.pAryHigh_lt hp.pos _)
            rw [ha0_val, hl0_val]
            exact (Coding.pAryLow_add_mul_p hp.pos _).symm
          simp only [Prod.snd_add, Pi.add_apply, zpSqComboHom_apply_snd, rowToCombo, q, shift,
            ↓reduceDIte, Nat.succ_ne_zero, Nat.add_sub_cancel]
          rw [hc0]
          ring
      rw [hcd_eq, Coding.mixedGrayMap_add_const_shift, Pi.add_apply, eIdx.apply_symm_apply]
    · rintro ⟨i, l₀, rfl⟩
      let q := eRow (eIdx.symm i)
      refine ⟨(fun k ↦ if hk : k.val = 0 then
          (rowToCombo q).1 ⟨0, by omega⟩ + (l₀.val : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))
        else (rowToCombo q).1 k, q.2.2), ?_⟩
      ext s
      dsimp only [H, Matrix.of_apply]
      let shift : MixedWord p 0 (zpSqAlpha2 p t₁ t₂) :=
        (fun _ ↦ l₀, fun _ ↦ (l₀.val : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)))
      have hcd_eq : zpSqComboHom p t₁ t₂ ht₁
          (fun k ↦ if hk : k.val = 0 then
            (rowToCombo q).1 ⟨0, by omega⟩ + (l₀.val : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))
          else (rowToCombo q).1 k, q.2.2) =
          zpSqComboHom p t₁ t₂ ht₁ (rowToCombo q) + shift := by
        ext col
        · exact Fin.elim0 col
        · simp only [Prod.snd_add, Pi.add_apply, zpSqComboHom_apply_snd, shift, ↓reduceDIte,
            Nat.succ_ne_zero]
          ring
      rw [hcd_eq, Coding.mixedGrayMap_add_const_shift, Pi.add_apply, eIdx.apply_symm_apply]

end ZpSqCodesDef

end Papers.arxiv_2203_15657
