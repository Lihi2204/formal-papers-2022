module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minjia Shi, Shukai Wang, Xiaoxiao Li,
   "$\mathbb{Z}_p\mathbb{Z}_{p^2}$-linear codes: rank and kernel", arXiv:2205.13981 (v1),
   https://arxiv.org/abs/2205.13981. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2205_13981.StandardForm

import PaperLib.InformationTheory.Coding.PrimePowerCodes
import TauCeti.Data.ZMod.MulCastHom

/-!
# Type of the Dual Code $\mathcal{C}^\bot$

This module proves the dual-code type formula from Section 2 of Minjia Shi, Shukai Wang, and
Xiaoxiao Li, *$\mathbb{Z}_p\mathbb{Z}_{p^2}$-linear codes: rank and kernel*
(`arXiv:2205.13981v1`): if $\mathcal{C}$ is a $\mathbb{Z}_p\mathbb{Z}_{p^2}$-additive code of
type $(\alpha, \beta; \gamma, \delta; \kappa)$, then its dual code $\mathcal{C}^\bot$ has type
$(\alpha, \beta; \bar{\gamma}, \bar{\delta}; \bar{\kappa})$ with
$\bar{\gamma} = \alpha + \gamma - 2\kappa$, $\bar{\delta} = \beta + \kappa - \gamma - \delta$,
and $\bar{\kappa} = \alpha - \kappa$.

It also records the specialization $\alpha = 0$ connecting `dualCode` to the standard Euclidean
dual of a $\mathbb{Z}_{p^2}$-linear code from Section 1 (`lines 150–154`).

## Main declarations

* `Papers.arxiv_2205_13981.mem_dualCode_zero_left_iff`.
* `Papers.arxiv_2205_13981.dualCode_mixedReindex`,
  `Papers.arxiv_2205_13981.IsMixedPermEquiv.dualCode`.
* `Papers.arxiv_2205_13981.dualCode_standardCode_isType`,
  `Papers.arxiv_2205_13981.IsType.dualCode`.

## Source correspondence

* `main.tex` (`arXiv:2205.13981v1`):
  * Section 1 (lines 150–154): `mem_dualCode_zero_left_iff`.
  * Section 2 (lines 256–263): `IsType.dualCode`.

## Formalization Notes

None for the declarations in this file.
-/

public section

namespace Papers.arxiv_2205_13981

open Finset

private lemma mixedInnerProd_zero_right {p α β : ℕ} (u : ZpZp2Word p α β) :
    mixedInnerProd u 0 = 0 := by
  simp [mixedInnerProd_def]

private lemma mixedInnerProd_add_right {p α β : ℕ} (u v w : ZpZp2Word p α β) :
    mixedInnerProd u (v + w) = mixedInnerProd u v + mixedInnerProd u w := by
  simp only [mixedInnerProd_def, Prod.fst_add, Prod.snd_add, dotProduct_add, map_add]
  abel

private lemma mixedInnerProd_neg_right {p α β : ℕ} (u v : ZpZp2Word p α β) :
    mixedInnerProd u (-v) = -mixedInnerProd u v := by
  simp only [mixedInnerProd_def, Prod.fst_neg, Prod.snd_neg, dotProduct_neg, map_neg]
  abel

private lemma mixedInnerProd_nsmul_right {p α β : ℕ} (u v : ZpZp2Word p α β) (n : ℕ) :
    mixedInnerProd u (n • v) = n • mixedInnerProd u v := by
  induction n with
  | zero => simp [mixedInnerProd_zero_right]
  | succ n ih => rw [succ_nsmul, succ_nsmul, mixedInnerProd_add_right, ih]

private lemma mixedInnerProd_sum_right {p α β : ℕ} {ι : Type*} (u : ZpZp2Word p α β)
    (s : Finset ι) (f : ι → ZpZp2Word p α β) :
    mixedInnerProd u (∑ i ∈ s, f i) = ∑ i ∈ s, mixedInnerProd u (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mixedInnerProd_zero_right]
  | @insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has, mixedInnerProd_add_right, ih]

/-- When $\alpha = 0$, `dualCode` coincides with the Euclidean orthogonal complement in
$\mathbb{Z}_{p^2}^\beta$. -/
theorem mem_dualCode_zero_left_iff {p β : ℕ} (C : ZpZp2AdditiveCode p 0 β)
    (y : Fin β → ZMod (p ^ 2)) :
    ((0, y) : ZpZp2Word p 0 β) ∈ dualCode C ↔
      ∀ c ∈ C, y ⬝ᵥ c.2 = 0 := by
  rw [mem_dualCode_iff]
  refine forall₂_congr fun c _ ↦ ?_
  simp only [mixedInnerProd_def]
  have hdot : (0 : Fin 0 → ZMod p) ⬝ᵥ c.1 = 0 := by simp
  rw [hdot, map_zero, zero_add]

/-- Duality commutes with mixed coordinate permutations. -/
theorem dualCode_mixedReindex {p α β : ℕ} (C : ZpZp2AdditiveCode p α β)
    (eX : Equiv.Perm (Fin α)) (eY : Equiv.Perm (Fin β)) :
    dualCode (mixedReindex C eX eY) = mixedReindex (dualCode C) eX eY := by
  ext z
  rw [mem_dualCode_iff, mem_mixedReindex_iff, mem_dualCode_iff]
  have hinner : ∀ (a b : ZpZp2Word p α β),
      mixedInnerProd a (b.1 ∘ eX, b.2 ∘ eY) =
        mixedInnerProd (a.1 ∘ eX.symm, a.2 ∘ eY.symm) b := by
    intro a b
    simp only [mixedInnerProd_def, dotProduct]
    congr 1
    · congr 1
      calc ∑ i : Fin α, a.1 i * b.1 (eX i)
          = ∑ j : Fin α, a.1 (eX.symm j) * b.1 (eX (eX.symm j)) :=
            (Equiv.sum_comp eX.symm _).symm
        _ = ∑ j : Fin α, a.1 (eX.symm j) * b.1 j := by simp
    · calc ∑ j : Fin β, a.2 j * b.2 (eY j)
          = ∑ k : Fin β, a.2 (eY.symm k) * b.2 (eY (eY.symm k)) :=
            (Equiv.sum_comp eY.symm _).symm
        _ = ∑ k : Fin β, a.2 (eY.symm k) * b.2 k := by simp
  constructor
  · intro h c hc
    rw [← hinner z c]
    exact h (c.1 ∘ eX, c.2 ∘ eY) (by
      rw [mem_mixedReindex_iff]
      convert hc using 1
      ext i <;> simp)
  · intro h c hc
    rw [mem_mixedReindex_iff] at hc
    calc mixedInnerProd z c
        = mixedInnerProd z ((c.1 ∘ eX.symm) ∘ eX, (c.2 ∘ eY.symm) ∘ eY) := by
          congr 1; ext i <;> simp
      _ = mixedInnerProd (z.1 ∘ eX.symm, z.2 ∘ eY.symm) (c.1 ∘ eX.symm, c.2 ∘ eY.symm) :=
          hinner z (c.1 ∘ eX.symm, c.2 ∘ eY.symm)
      _ = 0 := h _ hc

/-- Mixed permutation equivalence is preserved under taking dual codes. -/
theorem IsMixedPermEquiv.dualCode {p α β : ℕ} {C D : ZpZp2AdditiveCode p α β}
    (h : IsMixedPermEquiv C D) :
    IsMixedPermEquiv (dualCode C) (dualCode D) := by
  rw [isMixedPermEquiv_def] at h ⊢
  obtain ⟨eX, eY, rfl⟩ := h
  exact ⟨eX, eY, (dualCode_mixedReindex C eX eY).symm⟩

private lemma mul_primePowMulHom_eq {p : ℕ} (y : ZMod (p ^ 2)) (a : ZMod p) :
    y * ZMod.primePowMulHom p 2 (by decide) a =
      ZMod.primePowMulHom p 2 (by decide)
        (ZMod.castHom (dvd_pow_self p (by decide)) (ZMod p) y * a) := by
  rw [ZMod.primePowMulHom_def, ZMod.mulCastHom_castHom_mul]

private lemma castHom_natCast_val_zmod {p : ℕ} [Fact p.Prime] (a : ZMod p) :
    ZMod.castHom (dvd_pow_self p (by decide)) (ZMod p) (a.val : ZMod (p ^ 2)) = a := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [map_natCast, ZMod.natCast_zmod_val]

/-- The dual of a standard-form code of type $(\alpha, \beta; \gamma, \delta; \kappa)$ has type
$(\alpha, \beta; \alpha + \gamma - 2\kappa, \beta + \kappa - \gamma - \delta; \alpha - \kappa)$.
-/
theorem dualCode_standardCode_isType {p α β γ δ κ : ℕ} [Fact p.Prime]
    (hκα : κ ≤ α) (hκγ : κ ≤ γ) (hβ : δ + γ ≤ β + κ)
    (T' : Matrix (Fin κ) (Fin (α - κ)) (ZMod p))
    (T₂ : Matrix (Fin κ) (Fin (β - (γ - κ) - δ)) (ZMod p))
    (T₁ : Matrix (Fin (γ - κ)) (Fin (β - (γ - κ) - δ)) (ZMod p))
    (S' : Matrix (Fin δ) (Fin (α - κ)) (ZMod p))
    (S : Matrix (Fin δ) (Fin (β - (γ - κ) - δ)) (ZMod (p ^ 2)))
    (R : Matrix (Fin δ) (Fin (γ - κ)) (ZMod p)) :
    IsType (dualCode (standardCode hκα hκγ hβ T' T₂ T₁ S' S R))
      (α + γ - 2 * κ) (β + κ - γ - δ) (α - κ) := by
  classical
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  let C := standardCode hκα hκγ hβ T' T₂ T₁ S' S R
  let u := standardGenU hκα hκγ hβ T' T₂ T₁
  let v := standardGenV hκα hκγ hβ S' S R
  let castY : ZMod (p ^ 2) →+* ZMod p := ZMod.castHom (dvd_pow_self p (by decide)) (ZMod p)
  have hu_mem : ∀ r : Fin γ, u r ∈ C := fun r ↦
    (mem_standardCode_iff_exists_evalGen hκα hκγ hβ T' T₂ T₁ S' S R _).mpr
      ⟨(Pi.single r 1, 0), by
        rw [evalGen_def]
        simp only [Pi.zero_apply, ZMod.val_zero, zero_smul, Finset.sum_const_zero, add_zero]
        rw [Finset.sum_eq_single r (fun k _ hk ↦ by simp [hk])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp only [Pi.single_eq_same, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hp.one_lt,
          one_smul]
        rfl⟩
  have hv_mem : ∀ k : Fin δ, v k ∈ C := fun k ↦
    (mem_standardCode_iff_exists_evalGen hκα hκγ hβ T' T₂ T₁ S' S R _).mpr
      ⟨(0, Pi.single k 1), by
        have hp2 : 1 < p ^ 2 := one_lt_pow₀ hp.one_lt (by decide)
        rw [evalGen_def]
        simp only [Pi.zero_apply, ZMod.val_zero, zero_smul, Finset.sum_const_zero, zero_add]
        rw [Finset.sum_eq_single k (fun j _ hj ↦ by simp [hj])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp only [Pi.single_eq_same, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hp2, one_smul]
        rfl⟩
  have hdual_mem : ∀ z : ZpZp2Word p α β,
      z ∈ dualCode C ↔
        (∀ i₁ : Fin κ, mixedInnerProd z (u (splitRowEquiv hκγ (Sum.inl i₁))) = 0) ∧
        (∀ i₂ : Fin (γ - κ), mixedInnerProd z (u (splitRowEquiv hκγ (Sum.inr i₂))) = 0) ∧
        (∀ k : Fin δ, mixedInnerProd z (v k) = 0) := by
    intro z
    rw [mem_dualCode_iff]
    constructor
    · intro h
      exact ⟨fun i₁ ↦ h _ (hu_mem _), fun i₂ ↦ h _ (hu_mem _), fun k ↦ h _ (hv_mem _)⟩
    · rintro ⟨hu1, hu2, hv⟩ c hc
      rw [mem_standardCode_iff_exists_evalGen] at hc
      obtain ⟨d, rfl⟩ := hc
      rw [evalGen_def, mixedInnerProd_add_right, mixedInnerProd_sum_right,
        mixedInnerProd_sum_right]
      have h1 : ∑ i : Fin γ, mixedInnerProd z ((d.1 i).val • u i) = 0 :=
        Finset.sum_eq_zero fun r _ ↦ by
          rw [mixedInnerProd_nsmul_right]
          obtain ⟨i₁ | i₂, rfl⟩ := (splitRowEquiv hκγ).surjective r
          · rw [hu1 i₁, smul_zero]
          · rw [hu2 i₂, smul_zero]
      have h2 : ∑ j : Fin δ, mixedInnerProd z ((d.2 j).val • v j) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by rw [mixedInnerProd_nsmul_right, hv k, smul_zero]
      rw [h1, h2, add_zero]
  have hu1_eq : ∀ (z : ZpZp2Word p α β) (i₁ : Fin κ),
      mixedInnerProd z (u (splitRowEquiv hκγ (Sum.inl i₁))) =
        ZMod.primePowMulHom p 2 (by decide)
          (z.1 (splitXEquiv hκα (Sum.inl i₁)) +
            (∑ x₂ : Fin (α - κ), z.1 (splitXEquiv hκα (Sum.inr x₂)) * T' i₁ x₂) +
            ∑ y₁ : Fin (β - (γ - κ) - δ),
              castY (z.2 (splitYEquiv hκγ hβ (Sum.inl (Sum.inl y₁)))) * T₂ i₁ y₁) := by
    intro z i₁
    rw [mixedInnerProd_def]
    have hdotX : z.1 ⬝ᵥ (u (splitRowEquiv hκγ (Sum.inl i₁))).1 =
        z.1 (splitXEquiv hκα (Sum.inl i₁)) +
          ∑ x₂ : Fin (α - κ), z.1 (splitXEquiv hκα (Sum.inr x₂)) * T' i₁ x₂ := by
      rw [dotProduct, ← Equiv.sum_comp (splitXEquiv hκα), Fintype.sum_sum_type]
      congr 1
      · dsimp only [u]
        simp_rw [standardGenU_inl_x_inl]
        rw [Finset.sum_eq_single i₁
          (fun x₁ _ hx ↦ by simp only [hx.symm, ↓reduceIte, mul_zero])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp only [↓reduceIte, mul_one]
      · refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
        dsimp only [u]
        rw [standardGenU_inl_x_inr]
    have hdotY : z.2 ⬝ᵥ (u (splitRowEquiv hκγ (Sum.inl i₁))).2 =
        ZMod.primePowMulHom p 2 (by decide)
          (∑ y₁ : Fin (β - (γ - κ) - δ),
            castY (z.2 (splitYEquiv hκγ hβ (Sum.inl (Sum.inl y₁)))) * T₂ i₁ y₁) := by
      rw [dotProduct, ← Equiv.sum_comp (splitYEquiv hκγ hβ), Fintype.sum_sum_type,
        Fintype.sum_sum_type]
      have hY₂ : ∑ y₂ : Fin (γ - κ),
          z.2 (splitYEquiv hκγ hβ (Sum.inl (Sum.inr y₂))) *
            (u (splitRowEquiv hκγ (Sum.inl i₁))).2
              (splitYEquiv hκγ hβ (Sum.inl (Sum.inr y₂))) = 0 :=
        Finset.sum_eq_zero fun y₂ _ ↦ by
          dsimp only [u]
          rw [standardGenU_inl_y_inl_inr, mul_zero]
      have hY₃ : ∑ y₃ : Fin δ,
          z.2 (splitYEquiv hκγ hβ (Sum.inr y₃)) *
            (u (splitRowEquiv hκγ (Sum.inl i₁))).2 (splitYEquiv hκγ hβ (Sum.inr y₃)) = 0 :=
        Finset.sum_eq_zero fun y₃ _ ↦ by
          dsimp only [u]
          rw [standardGenU_inl_y_inr, mul_zero]
      rw [hY₂, hY₃, add_zero, add_zero, map_sum]
      refine Finset.sum_congr rfl fun y₁ _ ↦ ?_
      dsimp only [u]
      rw [standardGenU_inl_y_inl_inl, mul_primePowMulHom_eq]
    rw [hdotX, hdotY, ← map_add, add_assoc]
  have hu2_eq : ∀ (z : ZpZp2Word p α β) (i₂ : Fin (γ - κ)),
      mixedInnerProd z (u (splitRowEquiv hκγ (Sum.inr i₂))) =
        ZMod.primePowMulHom p 2 (by decide)
          ((∑ y₁ : Fin (β - (γ - κ) - δ),
              castY (z.2 (splitYEquiv hκγ hβ (Sum.inl (Sum.inl y₁)))) * T₁ i₂ y₁) +
            castY (z.2 (splitYEquiv hκγ hβ (Sum.inl (Sum.inr i₂))))) := by
    intro z i₂
    rw [mixedInnerProd_def]
    have hdotX : z.1 ⬝ᵥ (u (splitRowEquiv hκγ (Sum.inr i₂))).1 = 0 := by
      dsimp only [u]
      rw [standardGenU_inr_x, dotProduct_zero]
    have hdotY : z.2 ⬝ᵥ (u (splitRowEquiv hκγ (Sum.inr i₂))).2 =
        ZMod.primePowMulHom p 2 (by decide)
          ((∑ y₁ : Fin (β - (γ - κ) - δ),
              castY (z.2 (splitYEquiv hκγ hβ (Sum.inl (Sum.inl y₁)))) * T₁ i₂ y₁) +
            castY (z.2 (splitYEquiv hκγ hβ (Sum.inl (Sum.inr i₂))))) := by
      rw [dotProduct, ← Equiv.sum_comp (splitYEquiv hκγ hβ), Fintype.sum_sum_type,
        Fintype.sum_sum_type]
      have hY₃ : ∑ y₃ : Fin δ,
          z.2 (splitYEquiv hκγ hβ (Sum.inr y₃)) *
            (u (splitRowEquiv hκγ (Sum.inr i₂))).2 (splitYEquiv hκγ hβ (Sum.inr y₃)) = 0 :=
        Finset.sum_eq_zero fun y₃ _ ↦ by
          dsimp only [u]
          rw [standardGenU_inr_y_inr, mul_zero]
      rw [hY₃, add_zero, map_add, map_sum]
      congr 1
      · refine Finset.sum_congr rfl fun y₁ _ ↦ ?_
        dsimp only [u]
        rw [standardGenU_inr_y_inl_inl, mul_primePowMulHom_eq]
      · dsimp only [u]
        simp_rw [standardGenU_inr_y_inl_inr]
        rw [Finset.sum_eq_single i₂
          (fun y₂ _ hy ↦ by simp only [hy.symm, ↓reduceIte, mul_zero])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp only [↓reduceIte]
        rw [mul_primePowMulHom_eq, mul_one]
    rw [hdotX, map_zero, zero_add, hdotY]
  have hv_eq : ∀ (z : ZpZp2Word p α β) (k : Fin δ),
      mixedInnerProd z (v k) =
        ZMod.primePowMulHom p 2 (by decide)
          (∑ x₂ : Fin (α - κ), z.1 (splitXEquiv hκα (Sum.inr x₂)) * S' k x₂) +
          (∑ y₁ : Fin (β - (γ - κ) - δ),
              z.2 (splitYEquiv hκγ hβ (Sum.inl (Sum.inl y₁))) * S k y₁) +
          (∑ y₂ : Fin (γ - κ),
              z.2 (splitYEquiv hκγ hβ (Sum.inl (Sum.inr y₂))) * ((R k y₂).val : ZMod (p ^ 2))) +
          z.2 (splitYEquiv hκγ hβ (Sum.inr k)) := by
    intro z k
    rw [mixedInnerProd_def]
    have hdotX : z.1 ⬝ᵥ (v k).1 =
        ∑ x₂ : Fin (α - κ), z.1 (splitXEquiv hκα (Sum.inr x₂)) * S' k x₂ := by
      rw [dotProduct, ← Equiv.sum_comp (splitXEquiv hκα), Fintype.sum_sum_type]
      have hX₁ : ∑ x₁ : Fin κ,
          z.1 (splitXEquiv hκα (Sum.inl x₁)) * (v k).1 (splitXEquiv hκα (Sum.inl x₁)) = 0 :=
        Finset.sum_eq_zero fun x₁ _ ↦ by dsimp only [v]; rw [standardGenV_x_inl, mul_zero]
      rw [hX₁, zero_add]
      refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
      dsimp only [v]
      rw [standardGenV_x_inr]
    have hdotY : z.2 ⬝ᵥ (v k).2 =
        (∑ y₁ : Fin (β - (γ - κ) - δ),
            z.2 (splitYEquiv hκγ hβ (Sum.inl (Sum.inl y₁))) * S k y₁) +
          (∑ y₂ : Fin (γ - κ),
            z.2 (splitYEquiv hκγ hβ (Sum.inl (Sum.inr y₂))) * ((R k y₂).val : ZMod (p ^ 2))) +
          z.2 (splitYEquiv hκγ hβ (Sum.inr k)) := by
      rw [dotProduct, ← Equiv.sum_comp (splitYEquiv hκγ hβ), Fintype.sum_sum_type,
        Fintype.sum_sum_type]
      congr 1
      · congr 1
        · refine Finset.sum_congr rfl fun y₁ _ ↦ ?_
          dsimp only [v]; rw [standardGenV_y_inl_inl]
        · refine Finset.sum_congr rfl fun y₂ _ ↦ ?_
          dsimp only [v]; rw [standardGenV_y_inl_inr]
      · dsimp only [v]
        simp_rw [standardGenV_y_inr]
        rw [Finset.sum_eq_single k
          (fun y₃ _ hy ↦ by simp only [hy.symm, ↓reduceIte, mul_zero])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp only [↓reduceIte, mul_one]
    rw [hdotX, hdotY]
    abel
  -- Explicit additive parametrization `(x₂, r₂, y₁) ↦ z ∈ dualCode C`.
  let mkY₂ : (Fin (γ - κ) → ZMod p) → (Fin (β - (γ - κ) - δ) → ZMod (p ^ 2)) →
      Fin (γ - κ) → ZMod (p ^ 2) := fun r₂ y₁ i₂ ↦
    ZMod.primePowMulHom p 2 (by decide) (r₂ i₂) -
      ∑ y₁idx : Fin (β - (γ - κ) - δ),
        ((T₁ i₂ y₁idx).val : ZMod (p ^ 2)) * y₁ y₁idx
  let mkX₁ : (Fin (α - κ) → ZMod p) → (Fin (β - (γ - κ) - δ) → ZMod (p ^ 2)) →
      Fin κ → ZMod p := fun x₂ y₁ i₁ ↦
    -(∑ x₂idx : Fin (α - κ), x₂ x₂idx * T' i₁ x₂idx) -
      ∑ y₁idx : Fin (β - (γ - κ) - δ), castY (y₁ y₁idx) * T₂ i₁ y₁idx
  let mkY₃ : (Fin (α - κ) → ZMod p) → (Fin (γ - κ) → ZMod p) →
      (Fin (β - (γ - κ) - δ) → ZMod (p ^ 2)) → Fin δ → ZMod (p ^ 2) := fun x₂ r₂ y₁ k ↦
    -(ZMod.primePowMulHom p 2 (by decide) (∑ x₂idx : Fin (α - κ), x₂ x₂idx * S' k x₂idx) +
      (∑ y₁idx : Fin (β - (γ - κ) - δ), y₁ y₁idx * S k y₁idx) +
      ∑ y₂idx : Fin (γ - κ), mkY₂ r₂ y₁ y₂idx * ((R k y₂idx).val : ZMod (p ^ 2)))
  let mkWord : ((Fin (α - κ) → ZMod p) × (Fin (γ - κ) → ZMod p)) ×
      (Fin (β - (γ - κ) - δ) → ZMod (p ^ 2)) → ZpZp2Word p α β :=
    fun ⟨⟨x₂, r₂⟩, y₁⟩ ↦
      (fun x ↦ match (splitXEquiv hκα).symm x with
        | Sum.inl i₁ => mkX₁ x₂ y₁ i₁
        | Sum.inr x₂idx => x₂ x₂idx,
       fun y ↦ match (splitYEquiv hκγ hβ).symm y with
        | Sum.inl (Sum.inl y₁idx) => y₁ y₁idx
        | Sum.inl (Sum.inr y₂idx) => mkY₂ r₂ y₁ y₂idx
        | Sum.inr k => mkY₃ x₂ r₂ y₁ k)
  have hmkWord_mem : ∀ c, mkWord c ∈ dualCode C := by
    rintro ⟨⟨x₂, r₂⟩, y₁⟩
    rw [hdual_mem]
    refine ⟨?_, ?_, ?_⟩
    · intro i₁
      rw [hu1_eq]
      have harg : (mkWord ((x₂, r₂), y₁)).1 (splitXEquiv hκα (Sum.inl i₁)) +
          (∑ x₂idx : Fin (α - κ),
            (mkWord ((x₂, r₂), y₁)).1 (splitXEquiv hκα (Sum.inr x₂idx)) * T' i₁ x₂idx) +
          ∑ y₁idx : Fin (β - (γ - κ) - δ),
            castY ((mkWord ((x₂, r₂), y₁)).2 (splitYEquiv hκγ hβ (Sum.inl (Sum.inl y₁idx)))) *
              T₂ i₁ y₁idx = 0 := by
        dsimp only [mkWord]
        simp only [Equiv.symm_apply_apply]
        dsimp only [mkX₁]
        abel
      rw [harg, map_zero]
    · intro i₂
      rw [hu2_eq]
      have hzero_term : castY (ZMod.primePowMulHom p 2 (by decide) (r₂ i₂)) = 0 := by
        rw [ZMod.primePowMulHom_apply, Nat.add_one_sub_one, pow_one, map_mul, map_natCast,
          ZMod.natCast_self, mul_zero]
      have hcast : castY (mkY₂ r₂ y₁ i₂) =
          -(∑ y₁idx : Fin (β - (γ - κ) - δ), castY (y₁ y₁idx) * T₁ i₂ y₁idx) := by
        dsimp only [mkY₂]
        rw [map_sub, hzero_term, zero_sub, map_sum]
        congr 1
        refine Finset.sum_congr rfl fun y₁idx _ ↦ ?_
        rw [map_mul, castHom_natCast_val_zmod, mul_comm]
      have harg : (∑ y₁idx : Fin (β - (γ - κ) - δ),
            castY ((mkWord ((x₂, r₂), y₁)).2 (splitYEquiv hκγ hβ (Sum.inl (Sum.inl y₁idx)))) *
              T₁ i₂ y₁idx) +
          castY ((mkWord ((x₂, r₂), y₁)).2 (splitYEquiv hκγ hβ (Sum.inl (Sum.inr i₂)))) = 0 := by
        dsimp only [mkWord]
        simp only [Equiv.symm_apply_apply]
        rw [hcast, add_neg_cancel]
      rw [harg, map_zero]
    · intro k
      rw [hv_eq]
      dsimp only [mkWord]
      simp only [Equiv.symm_apply_apply]
      dsimp only [mkY₃]
      abel
  let mkHom :
      ((Fin (α - κ) → ZMod p) × (Fin (γ - κ) → ZMod p)) ×
        (Fin (β - (γ - κ) - δ) → ZMod (p ^ 2)) →+ ↥(dualCode C) :=
    { toFun := fun c ↦ ⟨mkWord c, hmkWord_mem c⟩
      map_zero' := by
        apply Subtype.ext
        ext c
        · obtain ⟨i₁ | x₂idx, rfl⟩ := (splitXEquiv hκα).surjective c
          · dsimp only [mkWord]
            rw [Equiv.symm_apply_apply]
            simp [mkX₁]
          · dsimp only [mkWord]
            rw [Equiv.symm_apply_apply]
            rfl
        · obtain ⟨⟨y₁idx | y₂idx⟩ | k, rfl⟩ := (splitYEquiv hκγ hβ).surjective c
          · dsimp only [mkWord]
            rw [Equiv.symm_apply_apply]
            rfl
          · dsimp only [mkWord]
            rw [Equiv.symm_apply_apply]
            simp [mkY₂]
          · dsimp only [mkWord]
            rw [Equiv.symm_apply_apply]
            simp [mkY₃, mkY₂]
      map_add' := fun ⟨⟨x₂, r₂⟩, y₁⟩ ⟨⟨x₂', r₂'⟩, y₁'⟩ ↦ by
        apply Subtype.ext
        have hY₂ : ∀ i₂, mkY₂ (r₂ + r₂') (y₁ + y₁') i₂ = mkY₂ r₂ y₁ i₂ + mkY₂ r₂' y₁' i₂ :=
          fun i₂ ↦ by
            simp only [mkY₂, Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]
            abel
        have hX₁ : ∀ i₁, mkX₁ (x₂ + x₂') (y₁ + y₁') i₁ = mkX₁ x₂ y₁ i₁ + mkX₁ x₂' y₁' i₁ :=
          fun i₁ ↦ by
            simp only [mkX₁, Pi.add_apply, add_mul, map_add, Finset.sum_add_distrib]
            abel
        have hY₃ : ∀ k, mkY₃ (x₂ + x₂') (r₂ + r₂') (y₁ + y₁') k =
            mkY₃ x₂ r₂ y₁ k + mkY₃ x₂' r₂' y₁' k := fun k ↦ by
          simp only [mkY₃, Pi.add_apply, add_mul, hY₂, map_add, Finset.sum_add_distrib]
          abel
        ext c
        · rw [AddSubgroup.coe_add, Prod.fst_add, Pi.add_apply]
          obtain ⟨i₁ | x₂idx, rfl⟩ := (splitXEquiv hκα).surjective c
          · dsimp only [mkWord]
            rw [Equiv.symm_apply_apply]
            exact hX₁ i₁
          · dsimp only [mkWord]
            rw [Equiv.symm_apply_apply]
            rfl
        · rw [AddSubgroup.coe_add, Prod.snd_add, Pi.add_apply]
          obtain ⟨⟨y₁idx | y₂idx⟩ | k, rfl⟩ := (splitYEquiv hκγ hβ).surjective c
          · dsimp only [mkWord]
            rw [Equiv.symm_apply_apply]
            rfl
          · dsimp only [mkWord]
            rw [Equiv.symm_apply_apply]
            exact hY₂ y₂idx
          · dsimp only [mkWord]
            rw [Equiv.symm_apply_apply]
            exact hY₃ k }
  have hmkHom_inj : Function.Injective mkHom := by
    rintro ⟨⟨x₂, r₂⟩, y₁⟩ ⟨⟨x₂', r₂'⟩, y₁'⟩ h
    have hw := congrArg Subtype.val h
    have hx₂ : x₂ = x₂' := funext fun x₂idx ↦ by
      have h1 := congrFun (congrArg Prod.fst hw) (splitXEquiv hκα (Sum.inr x₂idx))
      dsimp only [mkHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, mkWord] at h1
      rw [Equiv.symm_apply_apply] at h1
      exact h1
    have hy₁ : y₁ = y₁' := funext fun y₁idx ↦ by
      have h1 := congrFun (congrArg Prod.snd hw) (splitYEquiv hκγ hβ (Sum.inl (Sum.inl y₁idx)))
      dsimp only [mkHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, mkWord] at h1
      rw [Equiv.symm_apply_apply] at h1
      exact h1
    have hr₂ : r₂ = r₂' := funext fun i₂ ↦ by
      have h1 := congrFun (congrArg Prod.snd hw) (splitYEquiv hκγ hβ (Sum.inl (Sum.inr i₂)))
      dsimp only [mkHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, mkWord] at h1
      rw [Equiv.symm_apply_apply] at h1
      dsimp only at h1
      dsimp only [mkY₂] at h1
      rw [hy₁] at h1
      have h2 : ZMod.primePowMulHom p 2 (by decide) (r₂ i₂) =
          ZMod.primePowMulHom p 2 (by decide) (r₂' i₂) :=
        sub_left_injective h1
      exact ZMod.primePowMulHom_injective (p := p) (t := 2) (by decide) hp.ne_zero h2
    subst hx₂; subst hy₁; subst hr₂; rfl
  have hmkHom_surj : Function.Surjective mkHom := by
    intro ⟨z, hz⟩
    let x₂ : Fin (α - κ) → ZMod p := fun x₂idx ↦ z.1 (splitXEquiv hκα (Sum.inr x₂idx))
    let y₁ : Fin (β - (γ - κ) - δ) → ZMod (p ^ 2) :=
      fun y₁idx ↦ z.2 (splitYEquiv hκγ hβ (Sum.inl (Sum.inl y₁idx)))
    have hr₂_mem : ∀ i₂ : Fin (γ - κ),
        z.2 (splitYEquiv hκγ hβ (Sum.inl (Sum.inr i₂))) +
            ∑ y₁idx : Fin (β - (γ - κ) - δ),
              ((T₁ i₂ y₁idx).val : ZMod (p ^ 2)) * y₁ y₁idx ∈
          Set.range (ZMod.primePowMulHom p 2 (by decide)) := fun i₂ ↦ by
      rw [ZMod.mem_range_primePowMulHom_iff (p := p) (t := 2) (by decide) hp.ne_zero,
        ZMod.natCast_mul_eq_zero_iff p (sq p).symm hp.ne_zero]
      have hu2 := ((hdual_mem z).mp hz).2.1 i₂
      rw [hu2_eq] at hu2
      have hzero := ZMod.primePowMulHom_injective (p := p) (t := 2) (by decide) hp.ne_zero
        (hu2.trans (map_zero _).symm)
      change castY _ = 0
      rw [map_add, map_sum, add_comm]
      have hsum : ∑ y₁idx : Fin (β - (γ - κ) - δ),
          castY (((T₁ i₂ y₁idx).val : ZMod (p ^ 2)) * y₁ y₁idx) =
          ∑ y₁idx : Fin (β - (γ - κ) - δ),
            castY (z.2 (splitYEquiv hκγ hβ (Sum.inl (Sum.inl y₁idx)))) * T₁ i₂ y₁idx := by
        refine Finset.sum_congr rfl fun y₁idx _ ↦ ?_
        rw [map_mul, castHom_natCast_val_zmod, mul_comm]
      rw [hsum]
      exact hzero
    let r₂ : Fin (γ - κ) → ZMod p := fun i₂ ↦ Classical.choose (hr₂_mem i₂)
    refine ⟨((x₂, r₂), y₁), Subtype.ext ?_⟩
    have hz_Y₂ : ∀ i₂ : Fin (γ - κ),
        mkY₂ r₂ y₁ i₂ = z.2 (splitYEquiv hκγ hβ (Sum.inl (Sum.inr i₂))) := fun i₂ ↦ by
      have hspec : ZMod.primePowMulHom p 2 (by decide) (r₂ i₂) =
          z.2 (splitYEquiv hκγ hβ (Sum.inl (Sum.inr i₂))) +
            ∑ y₁idx : Fin (β - (γ - κ) - δ),
              ((T₁ i₂ y₁idx).val : ZMod (p ^ 2)) * y₁ y₁idx :=
        Classical.choose_spec (hr₂_mem i₂)
      dsimp only [mkY₂]
      rw [hspec, add_sub_cancel_right]
    have hz_X₁ : ∀ i₁ : Fin κ,
        mkX₁ x₂ y₁ i₁ = z.1 (splitXEquiv hκα (Sum.inl i₁)) := fun i₁ ↦ by
      have hu1 := ((hdual_mem z).mp hz).1 i₁
      rw [hu1_eq] at hu1
      have hzero := ZMod.primePowMulHom_injective (p := p) (t := 2) (by decide) hp.ne_zero
        (hu1.trans (map_zero _).symm)
      have hdiff : mkX₁ x₂ y₁ i₁ - z.1 (splitXEquiv hκα (Sum.inl i₁)) =
          -(z.1 (splitXEquiv hκα (Sum.inl i₁)) +
            (∑ x₂idx : Fin (α - κ), z.1 (splitXEquiv hκα (Sum.inr x₂idx)) * T' i₁ x₂idx) +
            ∑ y₁idx : Fin (β - (γ - κ) - δ),
              castY (z.2 (splitYEquiv hκγ hβ (Sum.inl (Sum.inl y₁idx)))) * T₂ i₁ y₁idx) := by
        dsimp only [mkX₁, x₂, y₁]
        abel
      rw [hzero, neg_zero] at hdiff
      exact sub_eq_zero.mp hdiff
    have hz_Y₃ : ∀ k : Fin δ,
        mkY₃ x₂ r₂ y₁ k = z.2 (splitYEquiv hκγ hβ (Sum.inr k)) := fun k ↦ by
      have hv := ((hdual_mem z).mp hz).2.2 k
      rw [hv_eq] at hv
      have hdiff : mkY₃ x₂ r₂ y₁ k - z.2 (splitYEquiv hκγ hβ (Sum.inr k)) =
          -(ZMod.primePowMulHom p 2 (by decide)
            (∑ x₂idx : Fin (α - κ), z.1 (splitXEquiv hκα (Sum.inr x₂idx)) * S' k x₂idx) +
            (∑ y₁idx : Fin (β - (γ - κ) - δ),
              z.2 (splitYEquiv hκγ hβ (Sum.inl (Sum.inl y₁idx))) * S k y₁idx) +
            (∑ y₂idx : Fin (γ - κ),
              z.2 (splitYEquiv hκγ hβ (Sum.inl (Sum.inr y₂idx))) *
                ((R k y₂idx).val : ZMod (p ^ 2))) +
            z.2 (splitYEquiv hκγ hβ (Sum.inr k))) := by
        dsimp only [mkY₃]
        simp_rw [hz_Y₂]
        dsimp only [x₂, y₁]
        abel
      rw [hv, neg_zero] at hdiff
      exact sub_eq_zero.mp hdiff
    ext c
    · obtain ⟨i₁ | x₂idx, rfl⟩ := (splitXEquiv hκα).surjective c
      · dsimp only [mkHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, mkWord]
        rw [Equiv.symm_apply_apply]
        exact hz_X₁ i₁
      · dsimp only [mkHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, mkWord]
        rw [Equiv.symm_apply_apply]
    · obtain ⟨⟨y₁idx | y₂idx⟩ | k, rfl⟩ := (splitYEquiv hκγ hβ).surjective c
      · dsimp only [mkHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, mkWord]
        rw [Equiv.symm_apply_apply]
      · dsimp only [mkHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, mkWord]
        rw [Equiv.symm_apply_apply]
        exact hz_Y₂ y₂idx
      · dsimp only [mkHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, mkWord]
        rw [Equiv.symm_apply_apply]
        exact hz_Y₃ k
  have hmkHom_bij : Function.Bijective mkHom := ⟨hmkHom_inj, hmkHom_surj⟩
  let eSum : Fin (α - κ) ⊕ Fin (γ - κ) ≃ Fin (α + γ - 2 * κ) :=
    finSumFinEquiv.trans (finCongr (by omega))
  let eY₁ : Fin (β - (γ - κ) - δ) ≃ Fin (β + κ - γ - δ) := finCongr (by omega)
  let eOut :
      ((Fin (α - κ) → ZMod p) × (Fin (γ - κ) → ZMod p)) ×
        (Fin (β - (γ - κ) - δ) → ZMod (p ^ 2)) ≃+
      (Fin (α + γ - 2 * κ) → ZMod p) × (Fin (β + κ - γ - δ) → ZMod (p ^ 2)) :=
    { toFun := fun ⟨⟨x₂, r₂⟩, y₁⟩ ↦ (Sum.elim x₂ r₂ ∘ eSum.symm, y₁ ∘ eY₁.symm)
      invFun := fun ⟨g, h⟩ ↦
        ((fun i ↦ g (eSum (Sum.inl i)), fun j ↦ g (eSum (Sum.inr j))), fun k ↦ h (eY₁ k))
      left_inv := fun ⟨⟨x₂, r₂⟩, y₁⟩ ↦ by
        ext i <;> simp
      right_inv := fun ⟨g, h⟩ ↦ by
        ext k
        · obtain ⟨i | j, rfl⟩ := eSum.surjective k <;> simp
        · simp
      map_add' := fun ⟨⟨x₂, r₂⟩, y₁⟩ ⟨⟨x₂', r₂'⟩, y₁'⟩ ↦ by
        ext k
        · obtain ⟨i | j, rfl⟩ := eSum.surjective k <;> simp
        · rfl }
  let iso : ↥(dualCode C) ≃+
      (Fin (α + γ - 2 * κ) → ZMod p) × (Fin (β + κ - γ - δ) → ZMod (p ^ 2)) :=
    (AddEquiv.ofBijective mkHom hmkHom_bij).symm.trans eOut
  rw [isType_iff]
  refine ⟨⟨iso⟩, ?_⟩
  let L : (Fin (α - κ) → ZMod p) →ₗ[ZMod p] (Fin α → ZMod p) :=
    { toFun := fun a x ↦ match (splitXEquiv hκα).symm x with
        | Sum.inl i₁ => -(∑ x₂idx : Fin (α - κ), a x₂idx * T' i₁ x₂idx)
        | Sum.inr x₂idx => a x₂idx
      map_add' := fun a₁ a₂ ↦ funext fun x ↦ by
        rw [Pi.add_apply]
        rcases (splitXEquiv hκα).symm x with i₁ | x₂idx
        · simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
          abel
        · rfl
      map_smul' := fun c a ↦ funext fun x ↦ by
        rw [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
        rcases (splitXEquiv hκα).symm x with i₁ | x₂idx
        · simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, mul_neg]
        · rfl }
  have hL_inj : Function.Injective L := fun a₁ a₂ h ↦ funext fun x₂idx ↦ by
    have hi := congrFun h (splitXEquiv hκα (Sum.inr x₂idx))
    simpa [L] using hi
  have hrange : pTorsionProjX (dualCode C) = LinearMap.range L := by
    ext x
    rw [mem_pTorsionProjX_iff, LinearMap.mem_range]
    constructor
    · rintro ⟨y, hy⟩
      rw [mem_pTorsionSubgroup_iff] at hy
      have hy_cast : ∀ j : Fin β, castY (y j) = 0 := fun j ↦ by
        have hpy : (p : ZMod (p ^ 2)) * y j = 0 := by
          have h := congrFun (congrArg Prod.snd hy.2) j
          change p • y j = 0 at h
          rwa [nsmul_eq_mul] at h
        exact (ZMod.natCast_mul_eq_zero_iff p (sq p).symm hp.ne_zero (y j)).mp hpy
      refine ⟨fun x₂idx ↦ x (splitXEquiv hκα (Sum.inr x₂idx)), funext fun col ↦ ?_⟩
      obtain ⟨i₁ | x₂idx, rfl⟩ := (splitXEquiv hκα).surjective col
      · simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply]
        have hu1 := ((hdual_mem (x, y)).mp hy.1).1 i₁
        rw [hu1_eq] at hu1
        have hzero := ZMod.primePowMulHom_injective (p := p) (t := 2) (by decide) hp.ne_zero
          (hu1.trans (map_zero _).symm)
        have hY0 : ∑ y₁idx : Fin (β - (γ - κ) - δ),
            castY ((x, y).2 (splitYEquiv hκγ hβ (Sum.inl (Sum.inl y₁idx)))) * T₂ i₁ y₁idx = 0 :=
          Finset.sum_eq_zero fun y₁idx _ ↦ by
            rw [hy_cast, zero_mul]
        rw [hY0, add_zero] at hzero
        dsimp only at hzero
        exact (eq_neg_of_add_eq_zero_left hzero).symm
      · simp [L]
    · rintro ⟨a, rfl⟩
      let w : ZpZp2Word p α β := mkWord ((a, 0), 0)
      have hw_mem : w ∈ dualCode C := hmkWord_mem ((a, 0), 0)
      have hw_kill : p • w = 0 := by
        ext c
        · change p • w.1 c = 0
          rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
        · change p • w.2 c = 0
          rw [nsmul_eq_mul]
          obtain ⟨⟨y₁idx | y₂idx⟩ | k, rfl⟩ := (splitYEquiv hκγ hβ).surjective c
          · dsimp only [w, mkWord]
            rw [Equiv.symm_apply_apply]
            dsimp only
            rw [Pi.zero_apply, mul_zero]
          · dsimp only [w, mkWord]
            rw [Equiv.symm_apply_apply]
            simp [mkY₂]
          · dsimp only [w, mkWord]
            rw [Equiv.symm_apply_apply]
            simp only [mkY₃, mkY₂, Pi.zero_apply, map_zero, mul_zero, zero_mul,
              Finset.sum_const_zero, sub_zero, add_zero]
            rw [mul_neg, neg_eq_zero, ← ZMod.mem_range_primePowMulHom_iff (p := p) (t := 2)
              (by decide) hp.ne_zero]
            exact ⟨_, rfl⟩
      have hx_eq : L a = w.1 := by
        ext col
        obtain ⟨i₁ | x₂idx, rfl⟩ := (splitXEquiv hκα).surjective col
        · dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk, w, mkWord]
          rw [Equiv.symm_apply_apply]
          simp [mkX₁]
        · dsimp only [L, LinearMap.coe_mk, AddHom.coe_mk, w, mkWord]
          rw [Equiv.symm_apply_apply]
      refine ⟨w.2, mem_pTorsionSubgroup_iff.mpr ?_⟩
      rw [hx_eq]
      exact ⟨hw_mem, hw_kill⟩
  rw [hrange, LinearMap.finrank_range_of_inj hL_inj, Module.finrank_fintype_fun_eq_card,
    Fintype.card_fin]

/-- **Dual Code Type Theorem** (Section 2, lines 256–262): if $\mathcal{C}$ is a
$\mathbb{Z}_p\mathbb{Z}_{p^2}$-additive code of type $(\alpha, \beta; \gamma, \delta; \kappa)$,
then its dual code $\mathcal{C}^\bot$ has type $(\alpha, \beta; \alpha + \gamma - 2\kappa,
\beta + \kappa - \gamma - \delta; \alpha - \kappa)$. -/
theorem IsType.dualCode {p α β γ δ κ : ℕ} [Fact p.Prime]
    {C : ZpZp2AdditiveCode p α β} (hC : IsType C γ δ κ) :
    IsType (dualCode C) (α + γ - 2 * κ) (β + κ - γ - δ) (α - κ) := by
  obtain ⟨hκα, hκγ, hβ, T', T₂, T₁, S', S, R, hperm⟩ :=
    hC.exists_isMixedPermEquiv_standardCode
  exact (hperm.dualCode.isType_iff _ _ _).mpr
    (dualCode_standardCode_isType hκα hκγ hβ T' T₂ T₁ S' S R)

end Papers.arxiv_2205_13981
