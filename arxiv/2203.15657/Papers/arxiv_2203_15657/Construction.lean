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

public import PaperLib.InformationTheory.Coding.GeneralizedHadamard.Kernel
public import Papers.arxiv_2203_15657.AdditiveType
public import Papers.arxiv_2203_15657.GrayMap

import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring

/-!
# Generalized Hadamard Construction, Parameters, and Minimum Distance

Uniform coordinate frequency of `rowComboHomWith` for any valid generator tuple `a`, normalized
generalized Hadamard core matrix `ghCoreMatrixWith`, and the generalized Hadamard code, parameter,
and minimum-distance results of Sections 3 and 4 (`arXiv:2203.15657v1`).
-/

public section

namespace Papers.arxiv_2203_15657

open Finset Function Matrix

section GrayCounting

private lemma sum_fin_const (n c : ℕ) : (∑ _ : Fin n, c) = n * c := by
  simp [Finset.sum_const, smul_eq_mul]

private lemma card_filter_const {α : Type*} [Fintype α] (P : Prop) [Decidable P] :
    #{_x : α | P} = if P then Fintype.card α else 0 := by split_ifs with hP <;> simp [hP]

private lemma card_filter_mixedGrayMap {p α₁ α₂ : ℕ} (w : MixedWord p α₁ α₂) (x : ZMod p) :
    #{idx : Fin (α₁ + p * α₂) | Coding.mixedGrayMap p α₁ α₂ w idx = x} = #{i : Fin α₁ | w.1 i = x} +
      ∑ k : Fin α₂, #{j : Fin p | Coding.carletGrayMap p (w.2 k) j = x} := by
  rw [Finset.card_filter, ← Equiv.sum_comp (Coding.mixedGrayIndexEquiv p α₁ α₂)
    (fun idx ↦ if Coding.mixedGrayMap p α₁ α₂ w idx = x then 1 else 0),
    Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [Coding.mixedGrayMap_inl, Coding.mixedGrayMap_inr, Finset.card_filter]

private lemma zmod_sq_val_natCast_cast {p : ℕ} [Fact p.Prime] (n : ℕ) :
    ((n : ZMod (p ^ 2)).val : ZMod p) = (n : ZMod p) := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 (Fact.out : p.Prime).ne_zero⟩
  rw [ZMod.val_natCast, ← ZMod.natCast_mod _ p,
    Nat.mod_mod_of_dvd _ (dvd_pow_self p (by decide : 2 ≠ 0)), ZMod.natCast_mod]

private lemma zmod_sq_val_mul_cast {p : ℕ} [Fact p.Prime] (u v : ZMod (p ^ 2)) :
    ((u * v).val : ZMod p) = (u.val : ZMod p) * (v.val : ZMod p) := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 (Fact.out : p.Prime).ne_zero⟩
  have h := congrArg (fun z : ZMod (p ^ 2) ↦ (z.val : ZMod p))
    (show u * v = ((u.val * v.val : ℕ) : ZMod (p ^ 2)) by
      push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val])
  rw [zmod_sq_val_natCast_cast, Nat.cast_mul] at h; exact h

private lemma zmod_sq_val_add_cast {p : ℕ} [Fact p.Prime] (u v : ZMod (p ^ 2)) :
    ((u + v).val : ZMod p) = (u.val : ZMod p) + (v.val : ZMod p) := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 (Fact.out : p.Prime).ne_zero⟩
  have h := congrArg (fun z : ZMod (p ^ 2) ↦ (z.val : ZMod p))
    (show u + v = ((u.val + v.val : ℕ) : ZMod (p ^ 2)) by
      push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val])
  rw [zmod_sq_val_natCast_cast, Nat.cast_add] at h; exact h

private lemma zmod_sq_eq_mul_p_of_mod_zero {p : ℕ} [Fact p.Prime] {c : ZMod (p ^ 2)}
    (hc : c.val % p = 0) : ∃ μ : ZMod p, c = (μ.val : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) := by
  have hp : p.Prime := Fact.out; have : NeZero p := ⟨hp.ne_zero⟩
  refine ⟨(Coding.pAryHigh p c : ZMod p), ?_⟩
  have hval := ZMod.val_natCast_of_lt (Coding.pAryHigh_lt hp.pos c)
  have hdecomp := Coding.pAryLow_add_mul_p hp.pos c
  rw [Coding.pAryLow_def, hc, Nat.cast_zero, zero_add, ← hval] at hdecomp; exact hdecomp.symm

private lemma zmod_val_mul_p_mul_nat {p : ℕ} [Fact p.Prime] (μ : ZMod p) (n : ℕ) :
    (μ.val : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * (n : ZMod (p ^ 2)) =
      (((μ * (n : ZMod p)).val : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hdiv : μ.val * n = p * ((μ.val * n) / p) + ((μ.val * n : ℕ) : ZMod p).val := by
    rw [ZMod.val_natCast]; exact (Nat.div_add_mod _ p).symm
  have hp2 : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by
    have hp' := ZMod.natCast_self (p ^ 2); push_cast at hp'; simpa [sq] using hp'
  have h1 : (μ.val : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * (n : ZMod (p ^ 2)) =
      ((μ.val * n : ℕ) : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) := by push_cast; ring
  rw [h1]; conv_lhs => rw [hdiv]
  push_cast
  have hring : ((p : ZMod (p ^ 2)) * (((μ.val * n) / p : ℕ) : ZMod (p ^ 2)) +
      (((μ.val : ZMod p) * (n : ZMod p)).val : ZMod (p ^ 2))) * (p : ZMod (p ^ 2)) =
      ((p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) * (((μ.val * n) / p : ℕ) : ZMod (p ^ 2)) +
        (((μ.val : ZMod p) * (n : ZMod p)).val : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) := by ring
  rw [hring, hp2, zero_mul, zero_add, ZMod.natCast_zmod_val]

private lemma card_filter_eq_one_of_bijective {α β : Type*} [Fintype α] [DecidableEq β]
    {f : α → β} (hf : Function.Bijective f) (y : β) : #{x : α | f x = y} = 1 := by
  obtain ⟨x₀, rfl⟩ := hf.surjective y
  rw [show (Finset.univ.filter fun x : α ↦ f x = f x₀) = {x₀} by ext x; simp [hf.injective.eq_iff],
    Finset.card_singleton]

private lemma sum_ite_zmod_mul_fin {p : ℕ} [Fact p.Prime] (x₀ x : ZMod p) {μ : ZMod p}
    (hμ : μ ≠ 0) : (∑ b : Fin p, if x₀ + μ * (b.val : ZMod p) = x then 1 else 0) = 1 := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hinj : Function.Injective (fun b : Fin p ↦ x₀ + μ * (b.val : ZMod p)) := fun b₁ b₂ hb ↦ by
    have h1 := mul_left_cancel₀ hμ (add_left_cancel hb)
    exact Fin.ext (by rw [← ZMod.val_natCast_of_lt b₁.isLt, ← ZMod.val_natCast_of_lt b₂.isLt, h1])
  rw [← Finset.card_filter]
  exact card_filter_eq_one_of_bijective
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by rw [Fintype.card_fin, ZMod.card]⟩) x

private lemma sum_ite_add_zero {p α : ℕ} [Fact p.Prime] (f : Fin α → ZMod p) (x : ZMod p) :
    (∑ col : Fin α, ∑ b : Fin p, if f col + (0 : ZMod p) * (b.val : ZMod p) = x then 1 else 0) =
      p * #{col : Fin α | f col = x} := by
  simp only [zero_mul, add_zero, sum_fin_const, ← Finset.mul_sum, Finset.card_filter]

private lemma sum_ite_add_mul_ne {p α : ℕ} [Fact p.Prime] (f : Fin α → ZMod p) {μ : ZMod p}
    (hμ : μ ≠ 0) (x : ZMod p) :
    (∑ col : Fin α, ∑ b : Fin p, if f col + μ * (b.val : ZMod p) = x then 1 else 0) = α := by
  simp_rw [sum_ite_zmod_mul_fin _ x hμ, sum_fin_const, mul_one]

private lemma card_filter_carletGrayMap_one {p : ℕ} [Fact p.Prime] {u : ZMod (p ^ 2)}
    (hu : u.val % p ≠ 0) (x : ZMod p) : #{j : Fin p | Coding.carletGrayMap p u j = x} = 1 := by
  have hndvd : (u - 0).val % p ≠ 0 := by simpa using hu
  have hbij : Function.Bijective (fun j : Fin p ↦ Coding.carletGrayMap p u j) := by
    simpa [Coding.carletGrayMap_zero] using Coding.bijective_sub_carletGrayMap_of_not_dvd hndvd
  exact card_filter_eq_one_of_bijective hbij x

private lemma card_filter_carletGrayMap_eq {p : ℕ} [Fact p.Prime] (j : Fin p) (x : ZMod p) :
    #{u : ZMod (p ^ 2) | Coding.carletGrayMap p u j = x} = p := by
  have hp : p.Prime := Fact.out; have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  let toZ : Fin p × Fin p → ZMod (p ^ 2) := fun u₀₁ ↦
    (u₀₁.1.val : ZMod (p ^ 2)) + (u₀₁.2.val : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))
  have hlt : ∀ a₀ a₁ : Fin p, a₀.val + a₁.val * p < p ^ 2 := fun a₀ a₁ ↦ by
    have h1 : a₀.val + a₁.val * p < (a₁.val + 1) * p := by
      have := a₀.isLt; linarith [show (a₁.val + 1) * p = p + a₁.val * p by ring]
    rw [sq]; exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right p a₁.isLt)
  have hinj : Function.Injective toZ := by
    rintro ⟨a₀, a₁⟩ ⟨b₀, b₁⟩ h
    have hnat := congrArg ZMod.val (show ((a₀.val + a₁.val * p : ℕ) : ZMod (p ^ 2)) =
      ((b₀.val + b₁.val * p : ℕ) : ZMod (p ^ 2)) by push_cast; exact h)
    rw [ZMod.val_natCast_of_lt (hlt a₀ a₁), ZMod.val_natCast_of_lt (hlt b₀ b₁)] at hnat
    have hm := congrArg (· % p) hnat; have hd := congrArg (· / p) hnat
    rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt a₀.isLt, Nat.mod_eq_of_lt b₀.isLt] at hm
    rw [Nat.add_mul_div_right _ _ hp.pos, Nat.add_mul_div_right _ _ hp.pos,
      Nat.div_eq_of_lt a₀.isLt, Nat.div_eq_of_lt b₀.isLt, zero_add, zero_add] at hd
    exact Prod.ext (Fin.ext hm) (Fin.ext hd)
  let e : Fin p × Fin p ≃ ZMod (p ^ 2) := Equiv.ofBijective toZ
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨hinj, by rw [Fintype.card_prod, Fintype.card_fin, ZMod.card, sq]⟩)
  rw [Finset.card_filter,
    ← Equiv.sum_comp e (fun u : ZMod (p ^ 2) ↦ if Coding.carletGrayMap p u j = x then 1 else 0),
    Fintype.sum_prod_type]
  have hsum : (∑ u₀ : Fin p, ∑ u₁ : Fin p,
      if Coding.carletGrayMap p (e (u₀, u₁)) j = x then 1 else 0) = ∑ _ : Fin p, 1 := by
    refine Finset.sum_congr rfl fun u₀ _ ↦ ?_
    have hinner : ∀ u₁ : Fin p, Coding.carletGrayMap p (e (u₀, u₁)) j =
        Coding.carletGrayMap p (u₀.val : ZMod (p ^ 2)) j + 1 * (u₁.val : ZMod p) := fun u₁ ↦ by
      have he : e (u₀, u₁) = (u₀.val : ZMod (p ^ 2)) +
          ((u₁.val : ZMod p).val : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) := by
        change toZ (u₀, u₁) = _; rw [ZMod.val_natCast_of_lt u₁.isLt]
      rw [he, Coding.carletGrayMap_add_nat_mul_p, one_mul]
    simp_rw [hinner]; exact sum_ite_zmod_mul_fin _ x one_ne_zero
  rw [hsum, sum_fin_const, mul_one]

private lemma zmod_sq_add_mul_bijective {p : ℕ} [Fact p.Prime] (u₀ : ZMod (p ^ 2))
    {c : ZMod (p ^ 2)} (hc : c.val % p ≠ 0) :
    Function.Bijective (fun b : Fin (p ^ 2) ↦ u₀ + c * (b.val : ZMod (p ^ 2))) := by
  have hp : p.Prime := Fact.out; have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have hunit : IsUnit c := by
    have hcop := (hp.coprime_iff_not_dvd.mpr (Nat.dvd_iff_mod_eq_zero.not.mpr hc)).symm.pow_right 2
    simpa using (ZMod.isUnit_iff_coprime c.val (p ^ 2)).mpr hcop
  have hinj : Function.Injective (fun b : Fin (p ^ 2) ↦ u₀ + c * (b.val : ZMod (p ^ 2))) :=
    fun b₁ b₂ hb ↦ by
      have hval := congrArg ZMod.val (hunit.mul_left_cancel (add_left_cancel hb))
      rw [ZMod.val_natCast_of_lt b₁.isLt, ZMod.val_natCast_of_lt b₂.isLt] at hval
      exact Fin.ext hval
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by rw [Fintype.card_fin, ZMod.card]⟩

private lemma count_rowComboHomWith_base {p : ℕ} [Fact p.Prime]
    {a : Fin (p - 1) → ZMod (p ^ 2)} (ha : IsValidGenTuple p a)
    (cd : (Fin 1 → ZMod (p ^ 2)) × (Fin 1 → ZMod p))
    (hd0 : cd.2 ⟨0, by decide⟩ = 0) (hne : cd ≠ 0) (x : ZMod p) :
    #{idx : Fin (alpha1 p 1 1 + p * alpha2 p 1 1) |
      Coding.mixedGrayMap p (alpha1 p 1 1) (alpha2 p 1 1)
        (rowComboHomWith 1 1 a le_rfl le_rfl cd) idx = x} = p := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩; have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  let c₀ : ZMod (p ^ 2) := cd.1 0; have hd0' : cd.2 0 = 0 := hd0
  have hc₀ : c₀ ≠ 0 := fun h0 ↦ hne (by
    ext i <;> (have hi : i = 0 := Subsingleton.elim i 0; subst hi; first | exact h0 | exact hd0'))
  let w := rowComboHomWith 1 1 a le_rfl le_rfl cd
  have hw1 : ∀ i : Fin (alpha1 p 1 1), w.1 i = (c₀.val : ZMod p) * (i.val : ZMod p) := fun i ↦ by
    rw [rowComboHomWith_fst]; simp [c₀, hd0']
  have hw2 : ∀ k : Fin (alpha2 p 1 1), w.2 k = c₀ * a (finCongr (alpha2_one_one p) k) := fun k ↦ by
    rw [rowComboHomWith_snd]; simp [c₀, hd0']
  rw [card_filter_mixedGrayMap, ← Equiv.sum_comp (finCongr (alpha2_one_one p)).symm]
  have hsum_r : (∑ k : Fin (p - 1),
      #{j : Fin p | Coding.carletGrayMap p (w.2 ((finCongr (alpha2_one_one p)).symm k)) j = x}) =
      ∑ k : Fin (p - 1), #{j : Fin p | Coding.carletGrayMap p (c₀ * a k) j = x} :=
    Finset.sum_congr rfl fun k _ ↦ by rw [hw2]; simp
  rw [hsum_r]
  by_cases hmod : c₀.val % p = 0
  · obtain ⟨μ, hμ⟩ := zmod_sq_eq_mul_p_of_mod_zero hmod
    have hμ_ne : μ ≠ 0 := by
      rintro rfl; simp only [ZMod.val_zero, Nat.cast_zero, zero_mul] at hμ; exact hc₀ hμ
    have hc₀_cast : (c₀.val : ZMod p) = 0 := by rw [← ZMod.natCast_mod, hmod, Nat.cast_zero]
    have hL : #{i : Fin (alpha1 p 1 1) | w.1 i = x} = if (0 : ZMod p) = x then p else 0 := by
      have hconst : ∀ i : Fin (alpha1 p 1 1), w.1 i = 0 := fun i ↦ by rw [hw1 i, hc₀_cast, zero_mul]
      simp_rw [hconst, card_filter_const, Fintype.card_fin, alpha1_one_one]
    let f : Fin (p - 1) → ZMod p := fun k ↦ μ * ((a k).val : ZMod p)
    have hgray_k : ∀ k : Fin (p - 1), Coding.carletGrayMap p (c₀ * a k) = fun _ ↦ f k := fun k ↦ by
      rw [hμ, ← ZMod.natCast_zmod_val (a k), zmod_val_mul_p_mul_nat, carletGrayMap_mul_p_cast]
    have hf_inj : Function.Injective f := fun k₁ k₂ hk ↦ by
      have hv := congrArg ZMod.val (mul_left_cancel₀ hμ_ne hk)
      rw [ZMod.val_natCast, ZMod.val_natCast] at hv; exact ha.inj_low hv
    have hf_nz : ∀ k : Fin (p - 1), f k ≠ 0 := fun k hk ↦ by
      rcases mul_eq_zero.mp hk with h0 | h0
      · exact hμ_ne h0
      · have hv := congrArg ZMod.val h0
        rw [ZMod.val_natCast, ZMod.val_zero] at hv; exact ha.not_dvd_entry k hv
    have hR : (∑ k : Fin (p - 1), #{j : Fin p | Coding.carletGrayMap p (c₀ * a k) j = x}) =
        if (0 : ZMod p) = x then 0 else p := by
      have hterm : ∀ k : Fin (p - 1),
          #{j : Fin p | Coding.carletGrayMap p (c₀ * a k) j = x} = if f k = x then p else 0 :=
        fun k ↦ by simp_rw [congrFun (hgray_k k), card_filter_const, Fintype.card_fin]
      simp_rw [hterm]
      split_ifs with h0x
      · exact Finset.sum_eq_zero fun k _ ↦ by
          have : f k ≠ x := by rw [← h0x]; exact hf_nz k
          simp [this]
      · have hcard_nz : Fintype.card {z : ZMod p // z ≠ 0} = p - 1 := by
          rw [Fintype.card_subtype_compl, ZMod.card, Fintype.card_unique]
        let g : Fin (p - 1) → {z : ZMod p // z ≠ 0} := fun k ↦ ⟨f k, hf_nz k⟩
        obtain ⟨k₀, hk₀⟩ := ((Fintype.bijective_iff_injective_and_card g).mpr
          ⟨fun k₁ k₂ h ↦ hf_inj (congrArg Subtype.val h),
            by rw [Fintype.card_fin, hcard_nz]⟩).surjective ⟨x, Ne.symm h0x⟩
        have hk₀_eq : f k₀ = x := congrArg Subtype.val hk₀
        rw [Finset.sum_eq_single k₀]
        · simp [hk₀_eq]
        · intro k _ hk; have : f k ≠ x := fun h ↦ hk (hf_inj (h.trans hk₀_eq.symm)); simp [this]
        · intro hk; exact absurd (Finset.mem_univ k₀) hk
    rw [hL, hR]; split_ifs <;> simp
  · have hc₀_cast : (c₀.val : ZMod p) ≠ 0 := fun h0 ↦
      hmod (by rw [← ZMod.val_natCast p c₀.val, h0, ZMod.val_zero])
    have hL_bij : Function.Bijective (fun i : Fin (alpha1 p 1 1) ↦ w.1 i) := by
      have hinj : Function.Injective (fun i : Fin (alpha1 p 1 1) ↦ w.1 i) := fun i₁ i₂ hi ↦ by
        dsimp only at hi; rw [hw1 i₁, hw1 i₂] at hi
        have hcast := mul_left_cancel₀ hc₀_cast hi
        have h1 := lt_of_lt_of_eq i₁.isLt (alpha1_one_one p)
        have h2 := lt_of_lt_of_eq i₂.isLt (alpha1_one_one p)
        exact Fin.ext (by rw [← ZMod.val_natCast_of_lt h1, ← ZMod.val_natCast_of_lt h2, hcast])
      exact (Fintype.bijective_iff_injective_and_card _).mpr
        ⟨hinj, by rw [Fintype.card_fin, alpha1_one_one, ZMod.card]⟩
    have hR : (∑ k : Fin (p - 1), #{j : Fin p | Coding.carletGrayMap p (c₀ * a k) j = x}) =
        p - 1 := by
      have hterm : ∀ k : Fin (p - 1),
          #{j : Fin p | Coding.carletGrayMap p (c₀ * a k) j = x} = 1 := fun k ↦
        card_filter_carletGrayMap_one (fun hdiv ↦ by
          have h0 : ((c₀ * a k).val : ZMod p) = 0 := by rw [← ZMod.natCast_mod, hdiv, Nat.cast_zero]
          rw [zmod_sq_val_mul_cast] at h0
          rcases mul_eq_zero.mp h0 with h1 | h2
          · exact hc₀_cast h1
          · have hv := congrArg ZMod.val h2
            rw [ZMod.val_natCast, ZMod.val_zero] at hv; exact ha.not_dvd_entry k hv) x
      simp_rw [hterm, sum_fin_const, mul_one]
    have hp1 : 1 ≤ p := hp.pos
    rw [card_filter_eq_one_of_bijective hL_bij x, hR]; omega

private lemma sum_col_carletGrayMap_sq {p α₂ : ℕ} [Fact p.Prime]
    (v : Fin α₂ → ZMod (p ^ 2)) (c : ZMod (p ^ 2)) (hc : c ≠ 0) (x : ZMod p) :
    (∑ b : Fin (p ^ 2), ∑ col : Fin α₂,
      #{j : Fin p | Coding.carletGrayMap p (v col + c * (b.val : ZMod (p ^ 2))) j = x}) =
        p * (p * α₂) := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩; have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  rw [Finset.sum_comm]
  have hcol : ∀ col : Fin α₂,
      (∑ b : Fin (p ^ 2), #{j : Fin p | Coding.carletGrayMap p (v col +
        c * (b.val : ZMod (p ^ 2))) j = x}) = p ^ 2 := fun col ↦ by
    by_cases hmod : c.val % p = 0
    · obtain ⟨μ, hμ⟩ := zmod_sq_eq_mul_p_of_mod_zero hmod
      have hμ_ne : μ ≠ 0 := by
        rintro rfl; simp only [ZMod.val_zero, Nat.cast_zero, zero_mul] at hμ; exact hc hμ
      let eSq : Fin p × Fin p ≃ Fin (p ^ 2) := finProdFinEquiv.trans (finCongr (sq p).symm)
      have hgray : ∀ b : Fin (p ^ 2), ∀ j : Fin p,
          Coding.carletGrayMap p (v col + c * (b.val : ZMod (p ^ 2))) j =
            Coding.carletGrayMap p (v col) j + μ * (b.val : ZMod p) := fun b j ↦ by
        rw [hμ, zmod_val_mul_p_mul_nat, Coding.carletGrayMap_add_nat_mul_p]
      simp_rw [Finset.card_filter, hgray]; rw [← Equiv.sum_comp eSq, Fintype.sum_prod_type]
      have hstep : ∀ b₁ : Fin p, (∑ b₂ : Fin p, ∑ j : Fin p,
          if Coding.carletGrayMap p (v col) j + μ * ((eSq (b₁, b₂)).val : ZMod p) = x
          then 1 else 0) = p := fun b₁ ↦ by
        rw [Finset.sum_comm]
        have hj : ∀ j : Fin p, (∑ b₂ : Fin p,
            if Coding.carletGrayMap p (v col) j + μ * ((eSq (b₁, b₂)).val : ZMod p) = x
            then 1 else 0) = 1 := fun j ↦ by
          have hcast : ∀ b₂ : Fin p, ((eSq (b₁, b₂)).val : ZMod p) = (b₂.val : ZMod p) :=
            fun b₂ ↦ by
              have hv : (eSq (b₁, b₂)).val = p * b₁.val + b₂.val := by simp [eSq, Nat.add_comm]
              rw [hv]; push_cast; rw [ZMod.natCast_self, zero_mul, zero_add]
          simp_rw [hcast]; exact sum_ite_zmod_mul_fin _ x hμ_ne
        simp_rw [hj, sum_fin_const, mul_one]
      simp_rw [hstep, sum_fin_const, sq]
    · let e : Fin (p ^ 2) ≃ ZMod (p ^ 2) :=
        Equiv.ofBijective _ (zmod_sq_add_mul_bijective (v col) hmod)
      simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
      have hj : ∀ j : Fin p, (∑ b : Fin (p ^ 2),
          if Coding.carletGrayMap p (v col + c * (b.val : ZMod (p ^ 2))) j = x
          then 1 else 0) = p := fun j ↦ by
        have he : ∀ b : Fin (p ^ 2), v col + c * (b.val : ZMod (p ^ 2)) = e b := fun _ ↦ rfl
        simp_rw [he]
        rw [Equiv.sum_comp e (fun u : ZMod (p ^ 2) ↦
          if Coding.carletGrayMap p u j = x then 1 else 0), ← Finset.card_filter]
        exact card_filter_carletGrayMap_eq j x
      simp_rw [hj, sum_fin_const, sq]
  simp_rw [hcol, sum_fin_const]; ring

private lemma sum_left_right_stepOne {p α : ℕ} [Fact p.Prime]
    (u : Fin α → ZMod p) (c : ZMod (p ^ 2)) (hc : c ≠ 0) (x : ZMod p) :
    (∑ col : Fin α, ∑ b : Fin p, if u col + (c.val : ZMod p) * (b.val : ZMod p) = x then 1 else 0) +
      (∑ b : Fin (p - 1), ∑ col : Fin α,
        #{j : Fin p | Coding.carletGrayMap p
          (liftMulP p (u col) + c * ((b.val + 1 : ℕ) : ZMod (p ^ 2))) j = x}) = p * α := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩; have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  by_cases hmod : c.val % p = 0
  · obtain ⟨μ, hμ⟩ := zmod_sq_eq_mul_p_of_mod_zero hmod
    have hμ_ne : μ ≠ 0 := by
      rintro rfl; simp only [ZMod.val_zero, Nat.cast_zero, zero_mul] at hμ; exact hc hμ
    have hc_cast : (c.val : ZMod p) = 0 := by rw [← ZMod.natCast_mod, hmod, Nat.cast_zero]
    have hL : (∑ col : Fin α, ∑ b : Fin p,
        if u col + (c.val : ZMod p) * (b.val : ZMod p) = x then 1 else 0) =
        ∑ col : Fin α, if u col = x then p else 0 := by
      refine Finset.sum_congr rfl fun col _ ↦ ?_
      simp only [hc_cast, zero_mul, add_zero, sum_fin_const]; split_ifs <;> simp
    have hR : (∑ b : Fin (p - 1), ∑ col : Fin α,
        #{j : Fin p | Coding.carletGrayMap p
          (liftMulP p (u col) + c * ((b.val + 1 : ℕ) : ZMod (p ^ 2))) j = x}) =
        ∑ col : Fin α, ∑ b : Fin (p - 1),
          if u col + μ * ((b.val + 1 : ℕ) : ZMod p) = x then p else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun col _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      have hm : liftMulP p (u col) + c * ((b.val + 1 : ℕ) : ZMod (p ^ 2)) =
          (((u col).val + μ.val * (b.val + 1) : ℕ) : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) := by
        rw [liftMulP_apply, hμ]; push_cast; ring
      have hc' : (((u col).val + μ.val * (b.val + 1) : ℕ) : ZMod p) =
          u col + μ * ((b.val + 1 : ℕ) : ZMod p) := by
        push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      rw [hm, carletGrayMap_nat_mul_p]; simp_rw [hc', card_filter_const, Fintype.card_fin]
    have hp1 : 1 ≤ p := hp.pos
    let eS : Fin 1 ⊕ Fin (p - 1) ≃ Fin p := finSumFinEquiv.trans (finCongr (by omega))
    rw [hL, hR, ← Finset.sum_add_distrib]
    have hcol : ∀ col : Fin α, (if u col = x then p else 0) + (∑ b : Fin (p - 1),
        if u col + μ * ((b.val + 1 : ℕ) : ZMod p) = x then p else 0) = p := fun col ↦ by
      have hs : (∑ r : Fin p, if u col + μ * (r.val : ZMod p) = x then p else 0) =
          (if u col = x then p else 0) + (∑ b : Fin (p - 1),
            if u col + μ * ((b.val + 1 : ℕ) : ZMod p) = x then p else 0) := by
        rw [← Equiv.sum_comp eS, Fintype.sum_sum_type, Finset.univ_unique,
          Fin.default_eq_zero, Finset.sum_singleton]
        refine congrArg₂ _ (by simp [eS]) (Finset.sum_congr rfl fun b _ ↦ ?_)
        have hv : (eS (Sum.inr b)).val = b.val + 1 := by simp [eS, Nat.add_comm]
        simp [hv]
      have hite : (∑ r : Fin p, if u col + μ * (r.val : ZMod p) = x then p else 0) =
          p * ∑ r : Fin p, if u col + μ * (r.val : ZMod p) = x then 1 else 0 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by split_ifs <;> simp
      rw [← hs, hite, sum_ite_zmod_mul_fin _ x hμ_ne, mul_one]
    simp_rw [hcol, sum_fin_const, Nat.mul_comm]
  · have hc_cast : (c.val : ZMod p) ≠ 0 := fun h0 ↦
      hmod (by rw [← ZMod.val_natCast p c.val, h0, ZMod.val_zero])
    have hR : (∑ b : Fin (p - 1), ∑ col : Fin α,
        #{j : Fin p | Coding.carletGrayMap p
          (liftMulP p (u col) + c * ((b.val + 1 : ℕ) : ZMod (p ^ 2))) j = x}) = (p - 1) * α := by
      have hterm : ∀ (b : Fin (p - 1)) (col : Fin α),
          #{j : Fin p | Coding.carletGrayMap p
            (liftMulP p (u col) + c * ((b.val + 1 : ℕ) : ZMod (p ^ 2))) j = x} = 1 := fun b col ↦
        card_filter_carletGrayMap_one (fun hdiv ↦ by
          have h0 : ((liftMulP p (u col) + c * ((b.val + 1 : ℕ) : ZMod (p ^ 2))).val : ZMod p) =
            0 := by rw [← ZMod.natCast_mod, hdiv, Nat.cast_zero]
          simp only [zmod_sq_val_add_cast, zmod_sq_val_mul_cast, zmod_sq_val_natCast_cast,
            liftMulP_apply, ZMod.natCast_self, zero_mul, zero_add] at h0
          rcases mul_eq_zero.mp h0 with h1 | h2
          · exact hc_cast h1
          · have hv := congrArg ZMod.val h2
            rw [ZMod.val_natCast_of_lt (by omega : b.val + 1 < p), ZMod.val_zero] at hv; omega) x
      simp_rw [hterm, sum_fin_const, mul_one]
    rw [sum_ite_add_mul_ne _ hc_cast x, hR]
    have hr : α + (p - 1) * α = (1 + (p - 1)) * α := by ring
    rw [hr, Nat.add_sub_cancel' hp.pos]

private lemma count_rowComboHomWith_stepLeft {p : ℕ} [Fact p.Prime] (t₁ : ℕ)
    (a : Fin (p - 1) → ZMod (p ^ 2)) (ht₁ : 1 ≤ t₁)
    (cd : (Fin (t₁ + 1) → ZMod (p ^ 2)) × (Fin 1 → ZMod p))
    (hd0 : cd.2 ⟨0, by decide⟩ = 0) (hne : cd ≠ 0) (x : ZMod p)
    (ih : ∀ (cd' : (Fin t₁ → ZMod (p ^ 2)) × (Fin 1 → ZMod p)),
      cd'.2 ⟨0, by decide⟩ = 0 → cd' ≠ 0 →
      #{idx : Fin (alpha1 p t₁ 1 + p * alpha2 p t₁ 1) |
        Coding.mixedGrayMap p (alpha1 p t₁ 1) (alpha2 p t₁ 1)
          (rowComboHomWith t₁ 1 a ht₁ le_rfl cd') idx = x} = p ^ (2 * t₁ - 1)) :
    #{idx : Fin (alpha1 p (t₁ + 1) 1 + p * alpha2 p (t₁ + 1) 1) |
      Coding.mixedGrayMap p (alpha1 p (t₁ + 1) 1) (alpha2 p (t₁ + 1) 1)
        (rowComboHomWith (t₁ + 1) 1 a (by omega) le_rfl cd) idx = x} = p ^ (2 * (t₁ + 1) - 1) := by
  have hp : p.Prime := Fact.out
  let c_prev : Fin t₁ → ZMod (p ^ 2) := fun i ↦ cd.1 i.castSucc
  let c_last : ZMod (p ^ 2) := cd.1 (Fin.last t₁)
  let w_prev := rowComboHomWith t₁ 1 a ht₁ le_rfl (c_prev, cd.2)
  let w := rowComboHomWith (t₁ + 1) 1 a (by omega) le_rfl cd
  let eL : Fin p × Fin (alpha1 p t₁ 1) ≃ Fin (alpha1 p (t₁ + 1) 1) :=
    (stepOneLeftEquiv p (alpha1 p t₁ 1)).trans (finCongr (alpha1_succ_left p t₁ 1 ht₁ le_rfl).symm)
  let eR : (Fin (p - 1) × Fin (alpha1 p t₁ 1)) ⊕ (Fin (p ^ 2) × Fin (alpha2 p t₁ 1)) ≃
      Fin (alpha2 p (t₁ + 1) 1) :=
    (stepOneRightEquiv p (alpha1 p t₁ 1) (alpha2 p t₁ 1)).trans
      (finCongr (alpha2_succ_left p t₁ 1 ht₁ le_rfl).symm)
  have hL_eq : #{col : Fin (alpha1 p (t₁ + 1) 1) | w.1 col = x} =
      ∑ col : Fin (alpha1 p t₁ 1), ∑ b : Fin p,
        if w_prev.1 col + (c_last.val : ZMod p) * (b.val : ZMod p) = x then 1 else 0 := by
    rw [Finset.card_filter, ← Equiv.sum_comp eL, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun col _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    change (if w.1 (finCongr (alpha1_succ_left p t₁ 1 ht₁ le_rfl).symm
      (stepOneLeftEquiv p (alpha1 p t₁ 1) (b, col))) = x then 1 else 0) = _
    rw [rowComboHomWith_succ_left_one_fst (ht₁ := ht₁)]
  have hR_eq :
      (∑ k : Fin (alpha2 p (t₁ + 1) 1), #{j : Fin p | Coding.carletGrayMap p (w.2 k) j = x}) =
        (∑ b : Fin (p - 1), ∑ col : Fin (alpha1 p t₁ 1),
          #{j : Fin p | Coding.carletGrayMap p (liftMulP p (w_prev.1 col) +
            c_last * ((b.val + 1 : ℕ) : ZMod (p ^ 2))) j = x}) +
        (∑ b : Fin (p ^ 2), ∑ col : Fin (alpha2 p t₁ 1),
          #{j : Fin p | Coding.carletGrayMap p (w_prev.2 col +
            c_last * (b.val : ZMod (p ^ 2))) j = x}) := by
    rw [← Equiv.sum_comp eR, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
    congr 1
    · refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun col _ ↦ ?_
      change #{j : Fin p | Coding.carletGrayMap p (w.2 (finCongr (alpha2_succ_left p t₁ 1 ht₁
        le_rfl).symm (stepOneRightEquiv _ _ _ (Sum.inl (b, col))))) j = x} = _
      rw [rowComboHomWith_succ_left_one_snd_inl (ht₁ := ht₁)]
    · refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun col _ ↦ ?_
      change #{j : Fin p | Coding.carletGrayMap p (w.2 (finCongr (alpha2_succ_left p t₁ 1 ht₁
        le_rfl).symm (stepOneRightEquiv _ _ _ (Sum.inr (b, col))))) j = x} = _
      rw [rowComboHomWith_succ_left_one_snd_inr (ht₁ := ht₁)]
  rw [card_filter_mixedGrayMap, hL_eq, hR_eq]
  by_cases hcl0 : c_last = 0
  · have hprev_ne : (c_prev, cd.2) ≠ 0 := fun h0 ↦ hne (by
      ext i
      · exact Fin.lastCases hcl0 (fun i' ↦ congrFun (congrArg Prod.fst h0) i') i
      · exact congrFun (congrArg Prod.snd h0) i)
    have hih := ih (c_prev, cd.2) hd0 hprev_ne; rw [card_filter_mixedGrayMap] at hih
    have hR1' : (∑ b : Fin (p - 1), ∑ col : Fin (alpha1 p t₁ 1),
        #{j : Fin p | Coding.carletGrayMap p (liftMulP p (w_prev.1 col) +
          c_last * ((b.val + 1 : ℕ) : ZMod (p ^ 2))) j = x}) =
        (p - 1) * (p * #{col : Fin (alpha1 p t₁ 1) | w_prev.1 col = x}) := by
      have hterm : ∀ (b : Fin (p - 1)) (col : Fin (alpha1 p t₁ 1)),
          #{j : Fin p | Coding.carletGrayMap p (liftMulP p (w_prev.1 col) +
            c_last * ((b.val + 1 : ℕ) : ZMod (p ^ 2))) j = x} =
            if w_prev.1 col = x then p else 0 := fun b col ↦ by
        have hlift : liftMulP p (w_prev.1 col) + c_last * ((b.val + 1 : ℕ) : ZMod (p ^ 2)) =
            ((w_prev.1 col).val : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) := by
          rw [hcl0, zero_mul, add_zero, liftMulP_apply, mul_comm]
        simp_rw [hlift, carletGrayMap_mul_p_cast, card_filter_const, Fintype.card_fin]
      have hcol : (∑ col : Fin (alpha1 p t₁ 1), if w_prev.1 col = x then p else 0) =
          p * #{col : Fin (alpha1 p t₁ 1) | w_prev.1 col = x} := by
        simp_rw [Finset.card_filter, Finset.mul_sum]
        exact Finset.sum_congr rfl fun col _ ↦ by split_ifs <;> simp
      simp_rw [hterm]; rw [Finset.sum_congr rfl (fun _ _ ↦ hcol), sum_fin_const]
    have hR2' : (∑ b : Fin (p ^ 2), ∑ col : Fin (alpha2 p t₁ 1),
        #{j : Fin p | Coding.carletGrayMap p (w_prev.2 col +
          c_last * (b.val : ZMod (p ^ 2))) j = x}) =
        p ^ 2 * ∑ col : Fin (alpha2 p t₁ 1),
          #{j : Fin p | Coding.carletGrayMap p (w_prev.2 col) j = x} := by
      simp only [hcl0, zero_mul, add_zero, sum_fin_const]
    rw [← add_assoc, hR1', hR2', hcl0, ZMod.val_zero, Nat.cast_zero, sum_ite_add_zero]
    have hcomb : p * #{col : Fin (alpha1 p t₁ 1) | w_prev.1 col = x} +
        (p - 1) * (p * #{col : Fin (alpha1 p t₁ 1) | w_prev.1 col = x}) =
        p ^ 2 * #{col : Fin (alpha1 p t₁ 1) | w_prev.1 col = x} := by
      have hring : p * #{col : Fin (alpha1 p t₁ 1) | w_prev.1 col = x} +
          (p - 1) * (p * #{col : Fin (alpha1 p t₁ 1) | w_prev.1 col = x}) =
          (1 + (p - 1)) * p * #{col : Fin (alpha1 p t₁ 1) | w_prev.1 col = x} := by ring
      rw [hring, Nat.add_sub_cancel' hp.pos, ← sq]
    rw [hcomb, ← mul_add, hih, show 2 * (t₁ + 1) - 1 = 2 + (2 * t₁ - 1) by omega, pow_add]
  · rw [← add_assoc, sum_left_right_stepOne w_prev.1 c_last hcl0 x,
      sum_col_carletGrayMap_sq w_prev.2 c_last hcl0 x, ← mul_add,
      alpha1_add_p_mul_alpha2 p t₁ 1 ht₁ le_rfl,
      show 2 * (t₁ + 1) - 1 = 1 + (2 * t₁ + 1 - 1) by omega, pow_add, pow_one]

private lemma count_rowComboHomWith_stepRight {p : ℕ} [Fact p.Prime] (t₁ t₂ : ℕ)
    (a : Fin (p - 1) → ZMod (p ^ 2)) (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂)
    (cd : (Fin t₁ → ZMod (p ^ 2)) × (Fin (t₂ + 1) → ZMod p))
    (hd0 : cd.2 ⟨0, by omega⟩ = 0) (hne : cd ≠ 0) (x : ZMod p)
    (ih : ∀ (cd' : (Fin t₁ → ZMod (p ^ 2)) × (Fin t₂ → ZMod p)),
      cd'.2 ⟨0, by omega⟩ = 0 → cd' ≠ 0 →
      #{idx : Fin (alpha1 p t₁ t₂ + p * alpha2 p t₁ t₂) |
        Coding.mixedGrayMap p (alpha1 p t₁ t₂) (alpha2 p t₁ t₂)
          (rowComboHomWith t₁ t₂ a ht₁ ht₂ cd') idx = x} = p ^ (2 * t₁ + t₂ - 2)) :
    #{idx : Fin (alpha1 p t₁ (t₂ + 1) + p * alpha2 p t₁ (t₂ + 1)) |
      Coding.mixedGrayMap p (alpha1 p t₁ (t₂ + 1)) (alpha2 p t₁ (t₂ + 1))
        (rowComboHomWith t₁ (t₂ + 1) a ht₁ (by omega) cd) idx = x} =
      p ^ (2 * t₁ + (t₂ + 1) - 2) := by
  let d_prev : Fin t₂ → ZMod p := fun j ↦ cd.2 j.castSucc
  let d_last : ZMod p := cd.2 (Fin.last t₂)
  let w_prev := rowComboHomWith t₁ t₂ a ht₁ ht₂ (cd.1, d_prev)
  let w := rowComboHomWith t₁ (t₂ + 1) a ht₁ (by omega) cd
  let eL : Fin p × Fin (alpha1 p t₁ t₂) ≃ Fin (alpha1 p t₁ (t₂ + 1)) :=
    (stepTwoLeftEquiv p (alpha1 p t₁ t₂)).trans (finCongr (alpha1_succ_right p t₁ t₂ ht₁ ht₂).symm)
  let eR : Fin p × Fin (alpha2 p t₁ t₂) ≃ Fin (alpha2 p t₁ (t₂ + 1)) :=
    (stepTwoRightEquiv p (alpha2 p t₁ t₂)).trans (finCongr (alpha2_succ_right p t₁ t₂ ht₁ ht₂).symm)
  have hL_eq : #{col : Fin (alpha1 p t₁ (t₂ + 1)) | w.1 col = x} =
      ∑ col : Fin (alpha1 p t₁ t₂), ∑ b : Fin p,
        if w_prev.1 col + d_last * (b.val : ZMod p) = x then 1 else 0 := by
    rw [Finset.card_filter, ← Equiv.sum_comp eL, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun col _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    change (if w.1 (finCongr (alpha1_succ_right p t₁ t₂ ht₁ ht₂).symm
      (stepTwoLeftEquiv p (alpha1 p t₁ t₂) (b, col))) = x then 1 else 0) = _
    rw [rowComboHomWith_succ_right_fst (ht₁ := ht₁) (ht₂ := ht₂)]
  have hR_eq :
      (∑ k : Fin (alpha2 p t₁ (t₂ + 1)), #{j : Fin p | Coding.carletGrayMap p (w.2 k) j = x}) =
        ∑ col : Fin (alpha2 p t₁ t₂), ∑ j : Fin p, ∑ b : Fin p,
          if Coding.carletGrayMap p (w_prev.2 col) j + d_last * (b.val : ZMod p) = x
          then 1 else 0 := by
    rw [← Equiv.sum_comp eR, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun col _ ↦ ?_
    simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    change (if Coding.carletGrayMap p (w.2 (finCongr (alpha2_succ_right p t₁ t₂ ht₁ ht₂).symm
      (stepTwoRightEquiv p (alpha2 p t₁ t₂) (b, col)))) j = x then 1 else 0) = _
    rw [rowComboHomWith_succ_right_snd (ht₁ := ht₁) (ht₂ := ht₂),
      ← mul_assoc, zmod_val_mul_p_mul_nat, Coding.carletGrayMap_add_nat_mul_p]
  rw [card_filter_mixedGrayMap, hL_eq, hR_eq]
  by_cases hdl0 : d_last = 0
  · have hprev_ne : (cd.1, d_prev) ≠ 0 := fun h0 ↦ hne (by
      ext i
      · exact congrFun (congrArg Prod.fst h0) i
      · exact Fin.lastCases hdl0 (fun i' ↦ congrFun (congrArg Prod.snd h0) i') i)
    have hih := ih (cd.1, d_prev) (by simpa [d_prev] using hd0) hprev_ne
    rw [card_filter_mixedGrayMap] at hih
    have hR' : (∑ col : Fin (alpha2 p t₁ t₂), ∑ j : Fin p, ∑ b : Fin p,
        if Coding.carletGrayMap p (w_prev.2 col) j + d_last * (b.val : ZMod p) = x
        then 1 else 0) =
        p * ∑ col : Fin (alpha2 p t₁ t₂),
          #{j : Fin p | Coding.carletGrayMap p (w_prev.2 col) j = x} := by
      simp only [hdl0, zero_mul, add_zero, sum_fin_const, ← Finset.mul_sum, Finset.card_filter]
    rw [hR', hdl0, sum_ite_add_zero, ← mul_add, hih,
      show 2 * t₁ + (t₂ + 1) - 2 = 1 + (2 * t₁ + t₂ - 2) by omega, pow_add, pow_one]
  · have hR' : (∑ col : Fin (alpha2 p t₁ t₂), ∑ j : Fin p, ∑ b : Fin p,
        if Coding.carletGrayMap p (w_prev.2 col) j + d_last * (b.val : ZMod p) = x
        then 1 else 0) = p * alpha2 p t₁ t₂ := by
      have hcol : ∀ col : Fin (alpha2 p t₁ t₂), (∑ j : Fin p, ∑ b : Fin p,
          if Coding.carletGrayMap p (w_prev.2 col) j + d_last * (b.val : ZMod p) = x
          then 1 else 0) = p := fun col ↦ by
        simpa using sum_ite_add_mul_ne (fun j ↦ Coding.carletGrayMap p (w_prev.2 col) j) hdl0 x
      simp_rw [hcol, sum_fin_const, Nat.mul_comm]
    rw [sum_ite_add_mul_ne _ hdl0 x, hR', alpha1_add_p_mul_alpha2 p t₁ t₂ ht₁ ht₂]; congr 1

/-- Uniform coordinate frequency for `rowComboHomWith` for any valid generator tuple `a`. -/
theorem count_mixedGrayMap_rowComboHomWith {p : ℕ} [Fact p.Prime] (t₁ t₂ : ℕ)
    {a : Fin (p - 1) → ZMod (p ^ 2)} (ha : IsValidGenTuple p a) (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂)
    (cd : (Fin t₁ → ZMod (p ^ 2)) × (Fin t₂ → ZMod p))
    (hd0 : cd.2 ⟨0, by omega⟩ = 0) (hne : cd ≠ 0) (x : ZMod p) :
    #{idx : Fin (alpha1 p t₁ t₂ + p * alpha2 p t₁ t₂) |
      Coding.mixedGrayMap p (alpha1 p t₁ t₂) (alpha2 p t₁ t₂)
        (rowComboHomWith t₁ t₂ a ht₁ ht₂ cd) idx = x} = p ^ (2 * t₁ + t₂ - 2) := by
  induction t₂, ht₂ using Nat.le_induction with
  | base =>
    have h1 : ∀ (s₁ : ℕ) (hs₁ : 1 ≤ s₁) (cd' : (Fin s₁ → ZMod (p ^ 2)) × (Fin 1 → ZMod p)),
        cd'.2 ⟨0, by decide⟩ = 0 → cd' ≠ 0 →
        #{idx : Fin (alpha1 p s₁ 1 + p * alpha2 p s₁ 1) |
          Coding.mixedGrayMap p (alpha1 p s₁ 1) (alpha2 p s₁ 1)
            (rowComboHomWith s₁ 1 a hs₁ le_rfl cd') idx = x} = p ^ (2 * s₁ - 1) := by
      intro s₁ hs₁; induction s₁, hs₁ using Nat.le_induction with
      | base => intro cd' hd' hne'; simpa using count_rowComboHomWith_base ha cd' hd' hne' x
      | succ s₁ hs₁ ih₁ =>
        intro cd' hd' hne'; exact count_rowComboHomWith_stepLeft s₁ a hs₁ cd' hd' hne' x ih₁
    simpa using h1 t₁ ht₁ cd hd0 hne
  | succ t₂ ht₂ ih₂ => exact count_rowComboHomWith_stepRight t₁ t₂ a ht₁ ht₂ cd hd0 hne x ih₂

end GrayCounting

section GHConstruction

/-- Embedding into `(Fin t₁ → ZMod (p ^ 2)) × (Fin t₂ → ZMod p)` inserting `0` at `j = 0`. -/
def coreToCombo (p t₁ t₂ : ℕ) :
    (Fin t₁ → ZMod (p ^ 2)) × (Fin (t₂ - 1) → ZMod p) →+
      (Fin t₁ → ZMod (p ^ 2)) × (Fin t₂ → ZMod p) where
  toFun uv := (uv.1, fun j ↦ if hj : j.val = 0 then 0 else uv.2 ⟨j.val - 1, by omega⟩)
  map_zero' := by ext i <;> simp
  map_add' uv₁ uv₂ := by
    ext i
    · rfl
    · simp only [Prod.snd_add, Pi.add_apply]; split_ifs <;> simp

@[simp, grind =]
theorem coreToCombo_fst (p t₁ t₂ : ℕ) (uv : (Fin t₁ → ZMod (p ^ 2)) × (Fin (t₂ - 1) → ZMod p)) :
    (coreToCombo p t₁ t₂ uv).1 = uv.1 := (rfl)

@[simp, grind =]
theorem coreToCombo_snd (p t₁ t₂ : ℕ) (uv : (Fin t₁ → ZMod (p ^ 2)) × (Fin (t₂ - 1) → ZMod p))
    (j : Fin t₂) : (coreToCombo p t₁ t₂ uv).2 j =
      if hj : j.val = 0 then 0 else uv.2 ⟨j.val - 1, by omega⟩ := (rfl)

theorem coreToCombo_snd_zero (p t₁ t₂ : ℕ) (ht₂ : 1 ≤ t₂)
    (uv : (Fin t₁ → ZMod (p ^ 2)) × (Fin (t₂ - 1) → ZMod p)) :
    (coreToCombo p t₁ t₂ uv).2 ⟨0, by omega⟩ = 0 := by simp

theorem coreToCombo_injective (p t₁ t₂ : ℕ) : Function.Injective (coreToCombo p t₁ t₂) := by
  intro uv₁ uv₂ h; ext i
  · exact congrFun (congrArg Prod.fst h) i
  · have h1 := congrFun (congrArg Prod.snd h) ⟨i.val + 1, by omega⟩
    simp only [coreToCombo_snd, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte] at h1
    simpa using h1

/-- Canonical bijection indexing the rows of `ghCoreMatrixWith`, mapping index `0` to `(0, 0)`. -/
noncomputable def coreRowEquiv (p t₁ t₂ : ℕ) [Fact p.Prime] (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) :
    Fin (alpha1 p t₁ t₂ + p * alpha2 p t₁ t₂) ≃
      (Fin t₁ → ZMod (p ^ 2)) × (Fin (t₂ - 1) → ZMod p) :=
  let hp : p.Prime := Fact.out
  let _ : NeZero p := ⟨hp.ne_zero⟩; let _ : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  let hcard : Fintype.card ((Fin t₁ → ZMod (p ^ 2)) × (Fin (t₂ - 1) → ZMod p)) =
      alpha1 p t₁ t₂ + p * alpha2 p t₁ t₂ := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_fin, ZMod.card, ZMod.card, ← pow_mul, ← pow_add,
      alpha1_add_p_mul_alpha2 p t₁ t₂ ht₁ ht₂]
    congr 1; omega
  let e₀ := (Fintype.equivFin _).trans (finCongr hcard)
  let z : Fin (alpha1 p t₁ t₂ + p * alpha2 p t₁ t₂) :=
    ⟨0, by rw [alpha1_add_p_mul_alpha2 p t₁ t₂ ht₁ ht₂]; exact pow_pos hp.pos _⟩
  (e₀.trans (Equiv.swap (e₀ 0) z)).symm

/-- `coreRowEquiv` maps row index `0` to `(0, 0)`. -/
theorem coreRowEquiv_zero (p t₁ t₂ : ℕ) [Fact p.Prime] (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂)
    (i : Fin (alpha1 p t₁ t₂ + p * alpha2 p t₁ t₂)) (hi : i.val = 0) :
    coreRowEquiv p t₁ t₂ ht₁ ht₂ i = 0 := by
  let hp : p.Prime := Fact.out
  let _ : NeZero p := ⟨hp.ne_zero⟩; let _ : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have hpos : 0 < alpha1 p t₁ t₂ + p * alpha2 p t₁ t₂ := by
    rw [alpha1_add_p_mul_alpha2 p t₁ t₂ ht₁ ht₂]; exact pow_pos hp.pos _
  rw [show i = ⟨0, hpos⟩ from Fin.ext hi]; dsimp only [coreRowEquiv]
  rw [Equiv.symm_apply_eq, Equiv.trans_apply, Equiv.swap_apply_left]

/-- Factoring the code length `α₁ + p * α₂ = p * p ^ (2 * t₁ + t₂ - 2)` for `t₁, t₂ ≥ 1`. -/
theorem alpha1_add_p_mul_alpha2_eq (p t₁ t₂ : ℕ) (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) :
    alpha1 p t₁ t₂ + p * alpha2 p t₁ t₂ = p * p ^ (2 * t₁ + t₂ - 2) := by
  rw [alpha1_add_p_mul_alpha2 p t₁ t₂ ht₁ ht₂,
    show 2 * t₁ + t₂ - 1 = (2 * t₁ + t₂ - 2) + 1 by omega, pow_succ']

/-- Normalized generalized Hadamard core matrix associated with `ghAdditiveCodeWith p t₁ t₂ a`. -/
noncomputable def ghCoreMatrixWith (p t₁ t₂ : ℕ) [Fact p.Prime]
    (a : Fin (p - 1) → ZMod (p ^ 2)) (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) :
    Matrix (Fin (alpha1 p t₁ t₂ + p * alpha2 p t₁ t₂))
      (Fin (alpha1 p t₁ t₂ + p * alpha2 p t₁ t₂)) (ZMod p) :=
  Matrix.of fun i j ↦
    Coding.mixedGrayMap p (alpha1 p t₁ t₂) (alpha2 p t₁ t₂)
      (rowComboHomWith t₁ t₂ a ht₁ ht₂ (coreToCombo p t₁ t₂ (coreRowEquiv p t₁ t₂ ht₁ ht₂ i))) j

/-- Definitional expansion of `ghCoreMatrixWith`. -/
theorem ghCoreMatrixWith_def (p t₁ t₂ : ℕ) [Fact p.Prime]
    (a : Fin (p - 1) → ZMod (p ^ 2)) (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) :
    ghCoreMatrixWith p t₁ t₂ a ht₁ ht₂ = Matrix.of fun i j ↦
      Coding.mixedGrayMap p (alpha1 p t₁ t₂) (alpha2 p t₁ t₂)
        (rowComboHomWith t₁ t₂ a ht₁ ht₂
          (coreToCombo p t₁ t₂ (coreRowEquiv p t₁ t₂ ht₁ ht₂ i))) j := (rfl)

@[simp, grind =]
theorem ghCoreMatrixWith_apply (p t₁ t₂ : ℕ) [Fact p.Prime]
    (a : Fin (p - 1) → ZMod (p ^ 2)) (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂)
    (i j : Fin (alpha1 p t₁ t₂ + p * alpha2 p t₁ t₂)) :
    ghCoreMatrixWith p t₁ t₂ a ht₁ ht₂ i j =
      Coding.mixedGrayMap p (alpha1 p t₁ t₂) (alpha2 p t₁ t₂)
        (rowComboHomWith t₁ t₂ a ht₁ ht₂
          (coreToCombo p t₁ t₂ (coreRowEquiv p t₁ t₂ ht₁ ht₂ i))) j := (rfl)

private lemma ghCoreMatrixWith_row_zero {p : ℕ} [Fact p.Prime] (t₁ t₂ : ℕ)
    (a : Fin (p - 1) → ZMod (p ^ 2)) (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂)
    (i j : Fin (alpha1 p t₁ t₂ + p * alpha2 p t₁ t₂)) (hi : i.val = 0) :
    ghCoreMatrixWith p t₁ t₂ a ht₁ ht₂ i j = 0 := by
  rw [ghCoreMatrixWith_apply, coreRowEquiv_zero p t₁ t₂ ht₁ ht₂ i hi, map_zero, map_zero,
    Coding.mixedGrayMap_zero, Pi.zero_apply]

private lemma ghCoreMatrixWith_col_zero {p : ℕ} [Fact p.Prime] (t₁ t₂ : ℕ)
    (a : Fin (p - 1) → ZMod (p ^ 2)) (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂)
    (i j : Fin (alpha1 p t₁ t₂ + p * alpha2 p t₁ t₂)) (hj : j.val = 0) :
    ghCoreMatrixWith p t₁ t₂ a ht₁ ht₂ i j = 0 := by
  have hp : p.Prime := Fact.out
  let col0 : Fin (alpha1 p t₁ t₂) := ⟨0, alpha1_pos p t₁ t₂ hp.two_le⟩
  have hj_eq : j = Coding.mixedGrayIndexEquiv p (alpha1 p t₁ t₂) (alpha2 p t₁ t₂) (Sum.inl col0) :=
    Fin.ext (by simp [hj, col0])
  rw [ghCoreMatrixWith_apply, hj_eq, Coding.mixedGrayMap_inl, rowComboHomWith_fst]
  have h1 : (∑ k : Fin t₁,
      (((coreToCombo p t₁ t₂ (coreRowEquiv p t₁ t₂ ht₁ ht₂ i)).1 k).val : ZMod p) *
        genMatrixLeftWith p t₁ t₂ a ⟨k.val + 1, by omega⟩ col0) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by
      rw [genMatrixLeftWith_col_zero p t₁ t₂ a hp.two_le ht₁ ht₂ ⟨k.val + 1, by omega⟩ col0 rfl]
      simp
  have h2 : (∑ r : Fin t₂,
      (coreToCombo p t₁ t₂ (coreRowEquiv p t₁ t₂ ht₁ ht₂ i)).2 r *
        genMatrixLeftWith p t₁ t₂ a
          (if r.val = 0 then ⟨0, by omega⟩ else ⟨t₁ + r.val, by omega⟩) col0) = 0 :=
    Finset.sum_eq_zero fun r _ ↦ by
      by_cases hr : r.val = 0
      · rw [show r = ⟨0, by omega⟩ from Fin.ext hr, coreToCombo_snd_zero p t₁ t₂ ht₂, zero_mul]
      · have hrow :
            (if r.val = 0 then (⟨0, by omega⟩ : Fin (t₁ + t₂)) else ⟨t₁ + r.val, by omega⟩) =
              ⟨t₁ + r.val, by omega⟩ := ite_eq_right_iff.mpr fun h ↦ absurd h hr
        rw [hrow,
          genMatrixLeftWith_col_zero p t₁ t₂ a hp.two_le ht₁ ht₂ ⟨t₁ + r.val, by omega⟩ col0 rfl]
        simp only [show t₁ + r.val ≠ 0 by omega, ↓reduceIte, mul_zero]
  rw [h1, h2, add_zero]

private lemma isGenHadamard_ghCoreMatrixWith {p : ℕ} [Fact p.Prime] (t₁ t₂ : ℕ)
    {a : Fin (p - 1) → ZMod (p ^ 2)} (ha : IsValidGenTuple p a) (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) :
    Matrix.IsGenHadamard p (p ^ (2 * t₁ + t₂ - 2)) (ghCoreMatrixWith p t₁ t₂ a ht₁ ht₂) := by
  rw [Matrix.isGenHadamard_def]
  refine ⟨by rw [Fintype.card_fin, alpha1_add_p_mul_alpha2_eq p t₁ t₂ ht₁ ht₂], ?_⟩
  intro i₁ i₂ hij x
  let cd₁ := coreToCombo p t₁ t₂ (coreRowEquiv p t₁ t₂ ht₁ ht₂ i₁)
  let cd₂ := coreToCombo p t₁ t₂ (coreRowEquiv p t₁ t₂ ht₁ ht₂ i₂)
  let w₁ := rowComboHomWith t₁ t₂ a ht₁ ht₂ cd₁; let w₂ := rowComboHomWith t₁ t₂ a ht₁ ht₂ cd₂
  have hsplit : #{s : Fin (alpha1 p t₁ t₂ + p * alpha2 p t₁ t₂) |
      ghCoreMatrixWith p t₁ t₂ a ht₁ ht₂ i₁ s - ghCoreMatrixWith p t₁ t₂ a ht₁ ht₂ i₂ s = x} =
      #{s : Fin (alpha1 p t₁ t₂ + p * alpha2 p t₁ t₂) |
        Coding.mixedGrayMap p (alpha1 p t₁ t₂) (alpha2 p t₁ t₂) (w₁ - w₂) s = x} := by
    simp only [ghCoreMatrixWith_apply]
    rw [Finset.card_filter,
      ← Equiv.sum_comp (Coding.mixedGrayIndexEquiv p (alpha1 p t₁ t₂) (alpha2 p t₁ t₂))
        (fun s ↦ if Coding.mixedGrayMap p _ _ w₁ s - Coding.mixedGrayMap p _ _ w₂ s = x
          then 1 else 0),
      Fintype.sum_sum_type, Fintype.sum_prod_type, card_filter_mixedGrayMap]
    simp only [Coding.mixedGrayMap_inl, Coding.mixedGrayMap_inr]
    congr 1
    · rw [Finset.card_filter]; rfl
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.card_filter]; exact Coding.count_sub_carletGrayMap (w₁.2 k) (w₂.2 k) x
  have hd0 : (cd₁ - cd₂).2 ⟨0, by omega⟩ = 0 := by
    simp [cd₁, cd₂, coreToCombo_snd_zero p t₁ t₂ ht₂]
  have hne : cd₁ - cd₂ ≠ 0 := fun h0 ↦ hij
    ((coreRowEquiv p t₁ t₂ ht₁ ht₂).injective (coreToCombo_injective p t₁ t₂ (sub_eq_zero.mp h0)))
  rw [hsplit, show w₁ - w₂ = rowComboHomWith t₁ t₂ a ht₁ ht₂ (cd₁ - cd₂) from
    (map_sub (rowComboHomWith t₁ t₂ a ht₁ ht₂) cd₁ cd₂).symm]
  exact count_mixedGrayMap_rowComboHomWith t₁ t₂ ha ht₁ ht₂ (cd₁ - cd₂) hd0 hne x

/-- Reindexing `ghCoreMatrixWith` to `Fin (p * p ^ (2 * t₁ + t₂ - 2))` yields a normalized
generalized Hadamard matrix `H(p, p ^ (2 * t₁ + t₂ - 2))`. -/
theorem isNormalizedGenHadamard_ghCoreMatrixWith {p : ℕ} [Fact p.Prime] (t₁ t₂ : ℕ)
    {a : Fin (p - 1) → ZMod (p ^ 2)} (ha : IsValidGenTuple p a) (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) :
    Matrix.IsNormalizedGenHadamard p (p ^ (2 * t₁ + t₂ - 2))
      ((ghCoreMatrixWith p t₁ t₂ a ht₁ ht₂).submatrix
        (finCongr (alpha1_add_p_mul_alpha2_eq p t₁ t₂ ht₁ ht₂).symm)
        (finCongr (alpha1_add_p_mul_alpha2_eq p t₁ t₂ ht₁ ht₂).symm)) := by
  rw [Matrix.isNormalizedGenHadamard_def]
  exact ⟨(isGenHadamard_ghCoreMatrixWith t₁ t₂ ha ht₁ ht₂).submatrix_equiv _ _,
    fun _ _ hi ↦ ghCoreMatrixWith_row_zero t₁ t₂ a ht₁ ht₂ _ _ hi,
    fun _ _ hj ↦ ghCoreMatrixWith_col_zero t₁ t₂ a ht₁ ht₂ _ _ hj⟩

private lemma rowComboHomWith_single_zero {p : ℕ} [Fact p.Prime] (t₁ t₂ : ℕ)
    (a : Fin (p - 1) → ZMod (p ^ 2)) (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) (lam : ZMod p) :
    rowComboHomWith t₁ t₂ a ht₁ ht₂ (0, Pi.single ⟨0, by omega⟩ lam) =
      (fun _ ↦ lam, fun _ ↦ (lam.val : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) := by
  ext col
  · rw [rowComboHomWith_fst]
    simp only [Pi.zero_apply, ZMod.val_zero, Nat.cast_zero, zero_mul, Finset.sum_const_zero,
      zero_add]
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · simp [genMatrixLeftWith_row_zero p t₁ t₂ a ht₁ ht₂ ⟨0, by omega⟩ rfl col]
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · intro hj; exact absurd (Finset.mem_univ _) hj
  · rw [rowComboHomWith_snd]
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add]
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · simp [genMatrixRightWith_row_zero t₁ t₂ a ht₁ ht₂ ⟨0, by omega⟩ rfl col]
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · intro hj; exact absurd (Finset.mem_univ _) hj

/-- Exact description of `ghLinearCodeWith p t₁ t₂ a` as `Coding.genHadamardCode`. -/
theorem ghLinearCodeWith_eq_genHadamardCode {p : ℕ} [Fact p.Prime] (t₁ t₂ : ℕ)
    (a : Fin (p - 1) → ZMod (p ^ 2)) (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) :
    ghLinearCodeWith p t₁ t₂ a = Coding.genHadamardCode (ghCoreMatrixWith p t₁ t₂ a ht₁ ht₂) := by
  ext c; rw [ghLinearCodeWith_def, Coding.mem_genHadamardCode_iff, Set.mem_image]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [SetLike.mem_coe, ← range_rowComboHomWith t₁ t₂ a ht₁ ht₂] at hw; obtain ⟨cd, rfl⟩ := hw
    let lam : ZMod p := cd.2 ⟨0, by omega⟩
    let i := (coreRowEquiv p t₁ t₂ ht₁ ht₂).symm (cd.1, fun j ↦ cd.2 ⟨j.val + 1, by omega⟩)
    have hcd : cd = coreToCombo p t₁ t₂ (coreRowEquiv p t₁ t₂ ht₁ ht₂ i) +
        (0, Pi.single ⟨0, by omega⟩ lam) := by
      rw [Equiv.apply_symm_apply]; ext k
      · simp
      · simp only [Prod.snd_add, Pi.add_apply, coreToCombo_snd]
        by_cases hk : k.val = 0
        · rw [show k = ⟨0, by omega⟩ from Fin.ext hk]; simp [lam]
        · have hne0 : k ≠ ⟨0, by omega⟩ := fun h ↦ hk (congrArg Fin.val h)
          simp only [hk, ↓reduceDIte, Pi.single_eq_of_ne hne0, add_zero]
          exact congrArg cd.2 (Fin.ext (by dsimp only; omega))
    refine ⟨i, lam, ?_⟩
    rw [hcd, map_add, rowComboHomWith_single_zero t₁ t₂ a ht₁ ht₂ lam,
      Coding.mixedGrayMap_add_const_shift]
    ext col; simp [ghCoreMatrixWith_apply]
  · rintro ⟨i, lam, rfl⟩
    let cd := coreToCombo p t₁ t₂ (coreRowEquiv p t₁ t₂ ht₁ ht₂ i) +
      (0, Pi.single ⟨0, by omega⟩ lam)
    refine ⟨rowComboHomWith t₁ t₂ a ht₁ ht₂ cd, ?_, ?_⟩
    · rw [SetLike.mem_coe, ← range_rowComboHomWith t₁ t₂ a ht₁ ht₂]; exact ⟨cd, rfl⟩
    · rw [map_add, rowComboHomWith_single_zero t₁ t₂ a ht₁ ht₂ lam,
        Coding.mixedGrayMap_add_const_shift]
      ext col; simp [ghCoreMatrixWith_apply]

/-- For any valid tuple `a`, `ghLinearCodeWith p t₁ t₂ a` is a generalized Hadamard code. -/
theorem isGenHadamardCode_ghLinearCodeWith {p : ℕ} [Fact p.Prime] (t₁ t₂ : ℕ)
    {a : Fin (p - 1) → ZMod (p ^ 2)} (ha : IsValidGenTuple p a) (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) :
    Coding.IsGenHadamardCode p (ghLinearCodeWith p t₁ t₂ a) := by
  rw [Coding.isGenHadamardCode_def]
  exact ⟨p ^ (2 * t₁ + t₂ - 2), ghCoreMatrixWith p t₁ t₂ a ht₁ ht₂,
    alpha1_add_p_mul_alpha2_eq p t₁ t₂ ht₁ ht₂, isGenHadamard_ghCoreMatrixWith t₁ t₂ ha ht₁ ht₂,
    ghCoreMatrixWith_row_zero t₁ t₂ a ht₁ ht₂, ghCoreMatrixWith_col_zero t₁ t₂ a ht₁ ht₂,
    ghLinearCodeWith_eq_genHadamardCode t₁ t₂ a ht₁ ht₂⟩

/-- For any valid tuple `a`, `ghAdditiveCodeWith p t₁ t₂ a` is a $\mathbb{Z}_p\mathbb{Z}_{p^2}$
additive GH code. -/
theorem isZpZp2AdditiveGHCode_ghAdditiveCodeWith {p : ℕ} [Fact p.Prime] (t₁ t₂ : ℕ)
    {a : Fin (p - 1) → ZMod (p ^ 2)} (ha : IsValidGenTuple p a) (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) :
    IsZpZp2AdditiveGHCode p (alpha1 p t₁ t₂) (alpha2 p t₁ t₂) (ghAdditiveCodeWith p t₁ t₂ a) := by
  rw [isZpZp2AdditiveGHCode_def, ← ghLinearCodeWith_def]
  exact isGenHadamardCode_ghLinearCodeWith t₁ t₂ ha ht₁ ht₂

/-- For any valid tuple `a`, `ghAdditiveCodeWith p t₁ t₂ a` has additive GH type
`(α₁, α₂; t₁, t₂)`. -/
theorem isZpZp2AdditiveGHCodeOfType_ghAdditiveCodeWith {p : ℕ} [Fact p.Prime] (t₁ t₂ : ℕ)
    {a : Fin (p - 1) → ZMod (p ^ 2)} (ha : IsValidGenTuple p a) (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) :
    IsZpZp2AdditiveGHCodeOfType p (alpha1 p t₁ t₂) (alpha2 p t₁ t₂) t₁ t₂
      (ghAdditiveCodeWith p t₁ t₂ a) := by
  rw [isZpZp2AdditiveGHCodeOfType_def]
  exact ⟨hasCodeType_ghAdditiveCodeWith t₁ t₂ ha ht₁ ht₂,
    isZpZp2AdditiveGHCode_ghAdditiveCodeWith t₁ t₂ ha ht₁ ht₂⟩

/-- Theorem 3.1 (`main.tex:393-403`): $\mathcal{H}_p^{1,1}$ is a
$\mathbb{Z}_p\mathbb{Z}_{p^2}$-additive GH code. -/
theorem isZpZp2AdditiveGHCode_one_one {p : ℕ} [Fact p.Prime] :
    IsZpZp2AdditiveGHCode p (alpha1 p 1 1) (alpha2 p 1 1) (ghAdditiveCode p 1 1) := by
  rw [ghAdditiveCode_def]
  exact isZpZp2AdditiveGHCode_ghAdditiveCodeWith 1 1 (isValidGenTuple_standardGenTuple p)
    le_rfl le_rfl

/-- Theorem 3.1 (`main.tex:393-403`): $\mathcal{H}_p^{1,1}$ has additive GH type
`(p, p - 1; 1, 1)`. -/
theorem isZpZp2AdditiveGHCodeOfType_one_one {p : ℕ} [Fact p.Prime] :
    IsZpZp2AdditiveGHCodeOfType p (alpha1 p 1 1) (alpha2 p 1 1) 1 1 (ghAdditiveCode p 1 1) := by
  rw [ghAdditiveCode_def]
  exact isZpZp2AdditiveGHCodeOfType_ghAdditiveCodeWith 1 1 (isValidGenTuple_standardGenTuple p)
    le_rfl le_rfl

/-- Theorem 3.2 (`main.tex:440-442`): for `t₁, t₂ ≥ 1`, $H_p^{t_1, t_2}$ is a generalized Hadamard
code. -/
theorem isGenHadamardCode_ghLinearCode {p : ℕ} [Fact p.Prime] (t₁ t₂ : ℕ)
    (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) : Coding.IsGenHadamardCode p (ghLinearCode p t₁ t₂) := by
  rw [ghLinearCode_def]
  exact isGenHadamardCode_ghLinearCodeWith t₁ t₂ (isValidGenTuple_standardGenTuple p) ht₁ ht₂

/-- Theorem 3.2 (`main.tex:440-442`): $\mathcal{H}_p^{t_1, t_2}$ is a
$\mathbb{Z}_p\mathbb{Z}_{p^2}$-additive GH code. -/
theorem isZpZp2AdditiveGHCode_ghAdditiveCode {p : ℕ} [Fact p.Prime] (t₁ t₂ : ℕ)
    (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) :
    IsZpZp2AdditiveGHCode p (alpha1 p t₁ t₂) (alpha2 p t₁ t₂) (ghAdditiveCode p t₁ t₂) := by
  rw [ghAdditiveCode_def]
  exact isZpZp2AdditiveGHCode_ghAdditiveCodeWith t₁ t₂ (isValidGenTuple_standardGenTuple p) ht₁ ht₂

/-- Theorem 3.2 (`main.tex:440-442`): $\mathcal{H}_p^{t_1, t_2}$ has additive GH type
`(α₁, α₂; t₁, t₂)`. -/
theorem isZpZp2AdditiveGHCodeOfType_ghAdditiveCode {p : ℕ} [Fact p.Prime] (t₁ t₂ : ℕ)
    (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) :
    IsZpZp2AdditiveGHCodeOfType p (alpha1 p t₁ t₂) (alpha2 p t₁ t₂) t₁ t₂
      (ghAdditiveCode p t₁ t₂) := by
  rw [isZpZp2AdditiveGHCodeOfType_def]
  exact ⟨hasCodeType_ghAdditiveCode t₁ t₂ ht₁ ht₂,
    isZpZp2AdditiveGHCode_ghAdditiveCode t₁ t₂ ht₁ ht₂⟩

end GHConstruction

section ParametersAndRemarks

/-- Proposition 3.2 (Section 3, `main.tex:447-449`): parameters `(t, α₁, α₂)` of
$H_p^{t_1, t_2}$ of length `p ^ t`. -/
theorem params_of_ghLinearCode_length_eq_pow {p : ℕ} [Fact p.Prime] (t₁ t₂ t : ℕ)
    (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) (ht : 2 ≤ t)
    (hlen : alpha1 p t₁ t₂ + p * alpha2 p t₁ t₂ = p ^ t) :
    t = 2 * t₁ + t₂ - 1 ∧
      alpha1 p t₁ t₂ = p ^ (t - t₁) ∧ alpha2 p t₁ t₂ = p ^ (t - 1) - p ^ (t - t₁ - 1) := by
  have hp : p.Prime := Fact.out
  have hcard1 : Nat.card (ghLinearCode p t₁ t₂) = p * p ^ t := by
    simpa [hlen] using (isGenHadamardCode_ghLinearCode t₁ t₂ ht₁ ht₂).natCard_eq hp.two_le
  have hpow : p ^ (2 * t₁ + t₂) = p ^ (t + 1) := by
    rw [← natCard_ghLinearCode t₁ t₂ ht₁ ht₂, hcard1, pow_succ']
  have he := Nat.pow_right_injective hp.one_lt hpow
  exact ⟨by omega, (params_of_length_eq_pow p t₁ t₂ t ht₁ ht₂ ht hlen).2⟩

/-- Minimum Hamming distance `(p - 1) * ((α₁ + p * α₂) / p)` of `ghLinearCode p t₁ t₂`. -/
theorem hammingMinDist_ghLinearCode {p : ℕ} [Fact p.Prime] (t₁ t₂ : ℕ)
    (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) :
    Set.hammingMinDist (ghLinearCode p t₁ t₂) =
      (p - 1) * ((alpha1 p t₁ t₂ + p * alpha2 p t₁ t₂) / p) :=
  (isGenHadamardCode_ghLinearCode t₁ t₂ ht₁ ht₂).hammingMinDist_eq (Fact.out : p.Prime).two_le

/-- Remark 3.2 (`main.tex:475-477`): minimum Hamming distance `p * (p - 1)` of
$H_p^{1,1}$. -/
theorem hammingMinDist_ghLinearCode_one_one {p : ℕ} [Fact p.Prime] :
    Set.hammingMinDist (ghLinearCode p 1 1) = p * (p - 1) := by
  have hp : p.Prime := Fact.out
  have hlen : alpha1 p 1 1 + p * alpha2 p 1 1 = p * p := by
    rw [alpha1_add_p_mul_alpha2 p 1 1 le_rfl le_rfl, sq]
  rw [(isGenHadamardCode_ghLinearCode 1 1 le_rfl le_rfl).hammingMinDist_eq_of_eq hp.two_le hlen,
    Nat.mul_comm]

/-- Remark 3.3 (`main.tex:479-481`): `0 < α₂(p, t₁, t₂)` for `t₁, t₂ ≥ 1`. -/
theorem ghLinearCode_alpha2_pos (p t₁ t₂ : ℕ) [Fact p.Prime] (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) :
    0 < alpha2 p t₁ t₂ :=
  alpha2_pos p t₁ t₂ (Fact.out : p.Prime).two_le ht₁ ht₂

/-- Remark 3.3 (`main.tex:479-481`): any $\mathbb{Z}_p\mathbb{Z}_{p^2}$-additive code with
`α₂ = 0` yields $\mathbb{Z}_p$-linear codes on its left projection and under `mixedGrayMap`. -/
theorem isLinearCode_of_alpha2_zero (p α₁ : ℕ) (C : ZpZp2AdditiveCode p α₁ 0) :
    Coding.IsLinearCode (ZMod p) (Prod.fst '' (C : Set (MixedWord p α₁ 0))) ∧
      Coding.IsLinearCode (ZMod p)
        (Coding.mixedGrayMap p α₁ 0 '' (C : Set (MixedWord p α₁ 0))) := by
  rw [Coding.isLinearCode_def, Coding.isLinearCode_def]
  refine ⟨⟨AddSubgroup.toZModSubmodule p (C.map (AddMonoidHom.fst _ _)), by ext x; simp⟩, ?_⟩
  let phiHom : MixedWord p α₁ 0 →+ (Fin (α₁ + p * 0) → ZMod p) :=
    { toFun := Coding.mixedGrayMap p α₁ 0
      map_zero' := Coding.mixedGrayMap_zero p α₁ 0
      map_add' := fun u v ↦ by
        ext idx; obtain ⟨x, rfl⟩ := (Coding.mixedGrayIndexEquiv p α₁ 0).surjective idx
        rcases x with i | ⟨k, _⟩
        · simp only [Coding.mixedGrayMap_inl, Prod.fst_add, Pi.add_apply]
        · exact Fin.elim0 k }
  exact ⟨AddSubgroup.toZModSubmodule p (C.map phiHom), by ext x; simp [phiHom]⟩

end ParametersAndRemarks

end Papers.arxiv_2203_15657
