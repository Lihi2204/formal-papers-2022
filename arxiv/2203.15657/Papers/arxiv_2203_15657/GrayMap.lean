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

public import PaperLib.InformationTheory.Coding.GeneralizedHadamard.GrayMap
public import Papers.arxiv_2203_15657.Defs

import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Ring

/-!
# Section 2 Gray Map Identities and Homogeneous Isometry

This module formalizes the Section 2 preliminary results on Carlet's $p$-ary Gray map
$\phi \colon \mathbb{Z}_{p^2} \to \mathbb{Z}_p^p$, its mixed-alphabet extension
$\Phi \colon \mathbb{Z}_p^{\alpha_1} \times \mathbb{Z}_{p^2}^{\alpha_2} \to
\mathbb{Z}_p^{\alpha_1 + p\alpha_2}$, the carry operation $\odot_p$, difference distribution
properties, homogeneous metric, and distance invariance of $\mathbb{Z}_p\mathbb{Z}_{p^2}$-linear
codes.

## Main declarations

* `mem_mul_p_iff_mod_eq_zero`, `carletGrayMap_nat_mul_p`, `carletGrayMap_mul_p_cast`.
* `grayMap_matrix_repr`, `grayMap_add_mul_p`, `grayMap_mul_mul_p_chain`, `grayMap_add_carry`,
  `mixedGrayMap_add_carry`, `grayMap_p_mul_add`, `grayMap_add_carry0`,
  `grayMap_diff_dichotomy`, `grayMap_dist_eq_norm_sub`.
* `mixedGrayMap_isometry`, `mixedGrayMap_distance_invariant`, `mixedGrayMap_minDist_eq_sInf`.

## Source correspondence

* `arXiv:2203.15657v1`:
  * Section 2: `grayMap_matrix_repr`.
  * Section 2: `grayMap_add_mul_p`.
  * Section 2: `grayMap_mul_mul_p_chain`.
  * Section 2: `grayMap_add_carry`, `mixedGrayMap_add_carry`.
  * Section 2: `grayMap_p_mul_add`.
  * Section 2: `grayMap_add_carry0`.
  * Section 2: `grayMap_diff_dichotomy`.
  * Section 2: `grayMap_dist_eq_norm_sub`.
  * Section 2:
    `mixedGrayMap_isometry`, `mixedGrayMap_distance_invariant`, `mixedGrayMap_minDist_eq_sInf`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2203_15657

open Finset Matrix

section GrayMapPrelims

/-- An element $w \in \mathbb{Z}_{p^2}$ belongs to $p\mathbb{Z}_{p^2}$ if and only if
$w.\mathrm{val} \bmod p = 0$ (for $p$ prime). -/
theorem mem_mul_p_iff_mod_eq_zero {p : ℕ} [Fact p.Prime] (w : ZMod (p ^ 2)) :
    (∃ y : ZMod (p ^ 2), w = (p : ZMod (p ^ 2)) * y) ↔ w.val % p = 0 := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  constructor
  · rintro ⟨y, rfl⟩
    have hmul : (p : ZMod (p ^ 2)) * y = ((p * y.val : ℕ) : ZMod (p ^ 2)) := by
      push_cast; rw [ZMod.natCast_zmod_val]
    rw [hmul, ZMod.val_natCast, Nat.mod_mod_of_dvd _ (dvd_pow_self p (by decide : 2 ≠ 0)),
      Nat.mul_mod_right]
  · intro hmod
    have hdvd : p ∣ w.val := Nat.dvd_of_mod_eq_zero hmod
    obtain ⟨q, hq⟩ := hdvd
    refine ⟨(q : ZMod (p ^ 2)), ?_⟩
    have hw : w = ((p * q : ℕ) : ZMod (p ^ 2)) := by
      rw [← hq, ZMod.natCast_zmod_val]
    simpa [Nat.cast_mul] using hw

/-- Evaluating Carlet's Gray map on `(k : ZMod (p ^ 2)) * p` yields the constant vector
`(k : ZMod p)`. -/
theorem carletGrayMap_nat_mul_p {p : ℕ} [Fact p.Prime] (k : ℕ) :
    Coding.carletGrayMap p ((k : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) = fun _ ↦ (k : ZMod p) := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  have hmod : ((k : ZMod p).val : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) =
      (k : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) := by
    have hdiv : k = p * (k / p) + k % p := (Nat.div_add_mod k p).symm
    have hp2 : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by
      have h := ZMod.natCast_self (p ^ 2)
      push_cast at h
      simpa [sq] using h
    rw [ZMod.val_natCast]
    conv_rhs => rw [hdiv]
    push_cast
    calc ((k % p : ℕ) : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))
        = (0 * (k / p : ℕ) : ZMod (p ^ 2)) + ((k % p : ℕ) : ZMod (p ^ 2)) * p := by ring
      _ = ((p : ZMod (p ^ 2)) * p) * (k / p : ℕ) + ((k % p : ℕ) : ZMod (p ^ 2)) * p := by
          rw [hp2]
      _ = ((p : ZMod (p ^ 2)) * (k / p : ℕ) + (k % p : ℕ)) * p := by ring
  rw [← hmod]
  simpa using Coding.carletGrayMap_add_mul_p (p := p) 0 (k : ZMod p)

/-- Evaluating Carlet's Gray map on `((x : ZMod p).val : ZMod (p ^ 2)) * p` yields the constant
vector `x`. -/
theorem carletGrayMap_mul_p_cast {p : ℕ} [Fact p.Prime] (x : ZMod p) :
    Coding.carletGrayMap p ((x.val : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) = fun _ ↦ x := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  simpa using Coding.carletGrayMap_add_mul_p (p := p) 0 x

/-- Matrix representation `\phi(u) = (u_0, u_1) M` of Carlet's $p$-ary Gray map. -/
theorem grayMap_matrix_repr (p : ℕ) (u : ZMod (p ^ 2)) :
    Coding.carletGrayMap p u =
      ![(Coding.pAryLow p u : ZMod p), (Coding.pAryHigh p u : ZMod p)] ᵥ*
        Coding.carletGrayMatrix p :=
  Coding.carletGrayMap_eq_vecMul p u

/-- Shift property `\phi(u + \lambda p) = \phi(u) + (\lambda, \dots, \lambda)`. -/
theorem grayMap_add_mul_p {p : ℕ} [Fact p.Prime] (u : ZMod (p ^ 2)) (lam : ZMod p) :
    Coding.carletGrayMap p (u + (lam.val : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) =
      Coding.carletGrayMap p u + fun _ ↦ lam :=
  Coding.carletGrayMap_add_mul_p u lam

/-- Scalar linearity along $p\mathbb{Z}_{p^2}$:
`\phi(\lambda \mu p) = \lambda \phi(\mu p) = \lambda \mu \phi(p)`. -/
theorem grayMap_mul_mul_p_chain {p : ℕ} [Fact p.Prime] (lam mu : ZMod p) :
    Coding.carletGrayMap p ((lam.val * mu.val : ℕ) * (p : ZMod (p ^ 2))) =
        lam • Coding.carletGrayMap p ((mu.val : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) ∧
      Coding.carletGrayMap p ((lam.val * mu.val : ℕ) * (p : ZMod (p ^ 2))) =
        (lam * mu) • Coding.carletGrayMap p (p : ZMod (p ^ 2)) :=
  ⟨Coding.carletGrayMap_mul_mul_p_eq_smul lam mu,
    Coding.carletGrayMap_mul_mul_p_eq_mul_smul lam mu⟩

/-- Addition with carry subtraction: `\phi(u) + \phi(v) = \phi(u + v - p(u \odot_p v))`. -/
theorem grayMap_add_carry {p : ℕ} [Fact p.Prime] (u v : ZMod (p ^ 2)) :
    Coding.carletGrayMap p u + Coding.carletGrayMap p v =
      Coding.carletGrayMap p (u + v - (p : ZMod (p ^ 2)) * Coding.pAryCarry p u v) :=
  Coding.carletGrayMap_add_eq_sub_carry u v

/-- Mixed-alphabet extension of the carry addition identity:
`\Phi(u) + \Phi(v) = \Phi(u + v - p(u \odot_p v))`. -/
theorem mixedGrayMap_add_carry {p α₁ α₂ : ℕ} [Fact p.Prime]
    (u v : MixedWord p α₁ α₂) :
    Coding.mixedGrayMap p α₁ α₂ u + Coding.mixedGrayMap p α₁ α₂ v =
      Coding.mixedGrayMap p α₁ α₂
        (u + v - (0, fun k ↦ (p : ZMod (p ^ 2)) * (Coding.mixedCarry p α₁ α₂ u v).2 k)) := by
  ext idx
  obtain ⟨x, rfl⟩ := (Coding.mixedGrayIndexEquiv p α₁ α₂).surjective idx
  rcases x with i | ⟨k, j⟩
  · simp [sub_zero]
  · simp only [Pi.add_apply, Coding.mixedGrayMap_inr, Prod.snd_sub, Prod.snd_add,
      Coding.mixedCarry_snd]
    exact congrFun (Coding.carletGrayMap_add_eq_sub_carry (u.2 k) (v.2 k)) j

/-- Linearity on $p$-multiples: `\phi(pu + v) = \phi(pu) + \phi(v)`. -/
theorem grayMap_p_mul_add {p : ℕ} [Fact p.Prime] (u v : ZMod (p ^ 2)) :
    Coding.carletGrayMap p ((p : ZMod (p ^ 2)) * u + v) =
      Coding.carletGrayMap p ((p : ZMod (p ^ 2)) * u) + Coding.carletGrayMap p v :=
  Coding.carletGrayMap_p_mul_add u v

/-- Addition with low-digit carry vector `(t_0, \dots, t_0)`. -/
theorem grayMap_add_carry0 {p : ℕ} [Fact p.Prime] (u v : ZMod (p ^ 2)) :
    Coding.carletGrayMap p (u + v) =
      Coding.carletGrayMap p u + Coding.carletGrayMap p v +
        fun _ ↦ if p ≤ Coding.pAryLow p u + Coding.pAryLow p v then 1 else 0 :=
  Coding.carletGrayMap_add u v

/-- Difference distribution dichotomy for Carlet's Gray map on elements $u, v \in \mathbb{Z}_{p^2}$
(in particular for $u \neq v$): constant `(\lambda, \dots, \lambda)` when
$u - v = \lambda p \in p\mathbb{Z}_{p^2}$, and a coordinatewise bijection hitting every element of
$\mathbb{Z}_p$ once when $u - v \notin p\mathbb{Z}_{p^2}$. -/
theorem grayMap_diff_dichotomy {p : ℕ} [Fact p.Prime] (u v : ZMod (p ^ 2)) :
    ((∃ y : ZMod (p ^ 2), u - v = (p : ZMod (p ^ 2)) * y) →
        ∃ lam : ZMod p,
          u - v = (lam.val : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) ∧
            Coding.carletGrayMap p u - Coding.carletGrayMap p v = Coding.carletGrayMap p (u - v) ∧
            Coding.carletGrayMap p (u - v) = fun _ ↦ lam) ∧
      ((¬ ∃ y : ZMod (p ^ 2), u - v = (p : ZMod (p ^ 2)) * y) →
        ∀ a : ZMod p,
          #{j : Fin p | Coding.carletGrayMap p u j - Coding.carletGrayMap p v j = a} = 1) := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  constructor
  · intro hmem
    have hmod : (u - v).val % p = 0 := (mem_mul_p_iff_mod_eq_zero (u - v)).mp hmem
    let lam : ZMod p := (Coding.pAryHigh p (u - v) : ZMod p)
    have hlam_val : lam.val = Coding.pAryHigh p (u - v) :=
      ZMod.val_natCast_of_lt (Coding.pAryHigh_lt hp.pos (u - v))
    have hdecomp := Coding.pAryLow_add_mul_p hp.pos (u - v)
    have hlow0 : Coding.pAryLow p (u - v) = 0 := by
      rw [Coding.pAryLow_def]; exact hmod
    rw [hlow0, Nat.cast_zero, zero_add] at hdecomp
    have hmul : u - v = (lam.val : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) := by
      rw [hlam_val]
      exact hdecomp.symm
    exact ⟨lam, hmul, Coding.carletGrayMap_sub_eq_of_eq_mul_p hmul, by
      rw [hmul]; exact carletGrayMap_mul_p_cast lam⟩
  · intro hnmem a
    have hmod : (u - v).val % p ≠ 0 := fun h ↦ hnmem ((mem_mul_p_iff_mod_eq_zero (u - v)).mpr h)
    let f : Fin p → ZMod p := fun j ↦ Coding.carletGrayMap p u j - Coding.carletGrayMap p v j
    have hbij : Function.Bijective f := Coding.bijective_sub_carletGrayMap_of_not_dvd hmod
    obtain ⟨j₀, rfl⟩ := hbij.surjective a
    have hfilt : (Finset.univ.filter fun j : Fin p ↦ f j = f j₀) = {j₀} := by
      ext j
      simp [hbij.injective.eq_iff]
    change (Finset.univ.filter fun j : Fin p ↦ f j = f j₀).card = 1
    rw [hfilt, Finset.card_singleton]

/-- Hamming distance of Gray images equals the Hamming weight of the Gray image of the difference:
`d_H(\phi(u), \phi(v)) = wt_H(\phi(u - v))`. -/
theorem grayMap_dist_eq_norm_sub {p : ℕ} [Fact p.Prime] (u v : ZMod (p ^ 2)) :
    hammingDist (Coding.carletGrayMap p u) (Coding.carletGrayMap p v) =
      hammingNorm (Coding.carletGrayMap p (u - v)) :=
  Coding.hammingDist_carletGrayMap u v

/-- The mixed-alphabet Gray map $\Phi$ is an isometry from
$(\mathbb{Z}_p^{\alpha_1} \times \mathbb{Z}_{p^2}^{\alpha_2}, d^*)$ to
$(\mathbb{Z}_p^{\alpha_1 + p\alpha_2}, d_{\mathrm{H}})$. -/
theorem mixedGrayMap_isometry {p α₁ α₂ : ℕ} [Fact p.Prime] (u v : MixedWord p α₁ α₂) :
    hammingDist (Coding.mixedGrayMap p α₁ α₂ u) (Coding.mixedGrayMap p α₁ α₂ v) =
      Coding.mixedHomogeneousDist p α₁ α₂ u v :=
  Coding.hammingDist_mixedGrayMap u v

/-- Distance invariance for the mixed-alphabet Gray image of a
$\mathbb{Z}_p\mathbb{Z}_{p^2}$-additive code: for `u, v ∈ C`, `u - v ∈ C` and
`d_H(\Phi(u), \Phi(v)) = wt_H(\Phi(u - v))`. -/
theorem mixedGrayMap_distance_invariant {p α₁ α₂ : ℕ} [Fact p.Prime]
    (C : ZpZp2AdditiveCode p α₁ α₂) {u v : MixedWord p α₁ α₂} (hu : u ∈ C) (hv : v ∈ C) :
    u - v ∈ C ∧
      hammingDist (Coding.mixedGrayMap p α₁ α₂ u) (Coding.mixedGrayMap p α₁ α₂ v) =
        hammingNorm (Coding.mixedGrayMap p α₁ α₂ (u - v)) :=
  ⟨C.sub_mem hu hv, Coding.hammingDist_mixedGrayMap_mem_sub C hu hv⟩

/-- Minimum Hamming distance of a nontrivial $\mathbb{Z}_p\mathbb{Z}_{p^2}$-linear code
$\Phi(\mathcal{C})$ equals the minimum nonzero homogeneous weight in $\mathcal{C}$. -/
theorem mixedGrayMap_minDist_eq_sInf {p α₁ α₂ : ℕ} [Fact p.Prime]
    (C : ZpZp2AdditiveCode p α₁ α₂) (hC : (C : Set (MixedWord p α₁ α₂)).Nontrivial) :
    Set.hammingMinDist
        (Coding.mixedGrayMap p α₁ α₂ '' (C : Set (MixedWord p α₁ α₂))) =
      sInf {d | ∃ w ∈ C, w ≠ 0 ∧ Coding.mixedHomogeneousWeight p α₁ α₂ w = d} :=
  Coding.hammingMinDist_image_mixedGrayMap C hC

end GrayMapPrelims

end Papers.arxiv_2203_15657
