module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faruk Göloğlu, Lukas Kölsch, "Counting the
   number of non-isotopic Taniguchi semifields", arXiv:2207.13497,
   https://arxiv.org/abs/2207.13497. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Data.Nat.PowGcd
public import Papers.arxiv_2207_13497.MonomialReduction

import Mathlib.Data.Nat.GCD.Basic

/-!
# Diagonal Monomial Isotopism Criterion (`Proposition prop:2`)

Formalization of the monomial isotopism parameter criterion in Proposition `\label{prop:2}` from
Section 4 of Faruk Göloğlu and Lukas Kölsch, *Counting the number of
non-isotopic Taniguchi semifields* (`arXiv:2207.13497v1`):

For Taniguchi pre-semifields $T(q_1, \alpha, a, b)$ and $T(q_2, \alpha', a', b')$ with
$0 < k_1 < m/2$ and $0 < k_2 \le m/2$, an Albert isotopism whose nonzero subfunctions of $L$ and
$M$ are monomials of the same degree exists if and only if $k_1 = k_2$ ($q = p^{k_1}$) and, for
some $0 \le t < m$, either:
- $a = a' = 0$, $\alpha^{p^t}/\alpha'$ is a $(q-1)$-st power in $\mathbb{F}_{p^m}^*$, and
  $b^{p^t}/b'$ is a $(q+1)$-st power in $\mathbb{F}_{p^m}^*$, or
- $a = a' = 1$, $\alpha^{p^t}/\alpha'$ is a $(q-1)$-st power in $\mathbb{F}_{p^m}^*$, and
  $b' = b^{p^t}$.

## Main declarations

- `diagMonomialProdEquiv`, `diagMonomialTaniguchiEquiv`: diagonal Frobenius monomial `ZMod p`-linear
  equivalences.
- `taniguchi_diagonal_eight_eqs`, `taniguchi_isotopy_of_eight_eqs`,
  `taniguchi_diagonal_isotopy_imp`, `taniguchi_diagonal_isotopy_of_params`,
  `taniguchi_diagonal_isotopy_iff`: parameter criterion of Proposition `\label{prop:2}`.

## Source correspondence

- `taniguchi_sf_final_faruk.tex`:
  - Proposition `\label{prop:2}` (parameter criterion and Eqs. (476)–(488)):
    `taniguchi_diagonal_eight_eqs`, `taniguchi_isotopy_of_eight_eqs`,
    `taniguchi_diagonal_isotopy_iff`.

## Formalization notes

- In `Proposition prop:2` (`taniguchi_sf_final_faruk.tex`, lines 437–438, 512, 527) and
  `Theorem thm:tani_isotopy` (lines 550–551), the printed statement writes $b'^{p^t}/b$ is a
  $(q+1)$-st power and $b = b'^{p^t}$ for the same $0 \le t \le m-1$ as $\alpha^{p^t}/\alpha'$,
  whereas Eq. (484) and line 506 of the proof give $b'^{p^{m-t}}/b$, i.e., $b^{p^t}/b'$ is a
  $(q+1)$-st power and $b' = b^{p^t}$. Formalized with $b^{p^t}/b'$ and $b' = b^{p^t}$ (see
  `Papers/arxiv_2207_13497/README.md` under `## Formalization Notes`).
- Equations (477) and (479) print $\alpha^{q^2 + p^t}$ and $\alpha^{q + p^t}$ in place of
  $\alpha^{q^2 p^t}$ and $\alpha^{q p^t}$; `taniguchi_diagonal_eight_eqs` formalizes the exact
  exponents `2 * k + t.val` and `k + t.val`.
-/

@[expose] public section

namespace Papers.arxiv_2207_13497

section DiagonalMonomialEquiv

/-- Diagonal Frobenius monomial `ZMod p`-linear equivalence `(x, y) ↦ (c₁ * x^(p^s), c₂ * y^(p^s))`
on `F × F` for `c₁, c₂ ≠ 0` over a finite field `F` of cardinality `p ^ m`. -/
def diagMonomialProdEquiv {p m : ℕ} [Fact (Nat.Prime p)] (F : Type*) [Field F] [Fintype F]
    [CharP F p] [Algebra (ZMod p) F] (hcard : Fintype.card F = p ^ m) (hm : 0 < m)
    (c₁ c₂ : F) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (s : ℕ) :
    (F × F) ≃ₗ[ZMod p] (F × F) :=
  let r := s % m
  let r' := m - r
  let d₁ := c₁⁻¹ ^ (p ^ r')
  let d₂ := c₂⁻¹ ^ (p ^ r')
  have hpow_m : ∀ z : F, z ^ (p ^ m) = z := fun z ↦ by
    rw [← hcard]; exact FiniteField.pow_card z
  have hpow_sr : ∀ z : F, z ^ (p ^ (s + r')) = z := fun z ↦ by
    have hr_lt : r < m := Nat.mod_lt s hm
    have hsum : s + r' = m * (s / m + 1) := by
      have hdiv := Nat.div_add_mod s m
      dsimp [r, r']
      rw [Nat.mul_add, Nat.mul_one]
      omega
    rw [hsum]
    have hmul : ∀ n : ℕ, z ^ (p ^ (m * n)) = z := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih => rw [Nat.mul_succ, pow_add, pow_mul, ih, hpow_m]
    exact hmul (s / m + 1)
  { blockLinearMap (monomialLinearMap p F c₁ s) 0 0 (monomialLinearMap p F c₂ s) with
    invFun := blockLinearMap (monomialLinearMap p F d₁ r') 0 0 (monomialLinearMap p F d₂ r')
    left_inv := fun ⟨x, y⟩ ↦ by
      simp only [LinearMap.toFun_eq_coe, blockLinearMap_apply, LinearMap.zero_apply, add_zero,
        zero_add, monomialLinearMap_apply, d₁, d₂]
      refine Prod.ext ?_ ?_ <;> dsimp only
      · rw [mul_pow, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hc₁, one_pow, one_mul,
          ← pow_mul, ← pow_add, hpow_sr]
      · rw [mul_pow, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hc₂, one_pow, one_mul,
          ← pow_mul, ← pow_add, hpow_sr]
    right_inv := fun ⟨x, y⟩ ↦ by
      simp only [LinearMap.toFun_eq_coe, blockLinearMap_apply, LinearMap.zero_apply, add_zero,
        zero_add, monomialLinearMap_apply, d₁, d₂]
      refine Prod.ext ?_ ?_ <;> dsimp only
      · rw [mul_pow, ← mul_assoc, ← pow_mul, ← pow_add, add_comm r' s, hpow_sr,
          mul_inv_cancel₀ hc₁, one_mul, ← pow_mul, ← pow_add, add_comm r' s, hpow_sr]
      · rw [mul_pow, ← mul_assoc, ← pow_mul, ← pow_add, add_comm r' s, hpow_sr,
          mul_inv_cancel₀ hc₂, one_mul, ← pow_mul, ← pow_add, add_comm r' s, hpow_sr] }

@[simp] theorem diagMonomialProdEquiv_apply {p m : ℕ} [Fact (Nat.Prime p)] (F : Type*) [Field F]
    [Fintype F] [CharP F p] [Algebra (ZMod p) F] (hcard : Fintype.card F = p ^ m) (hm : 0 < m)
    (c₁ c₂ : F) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (s : ℕ) (x y : F) :
    diagMonomialProdEquiv F hcard hm c₁ c₂ hc₁ hc₂ s (x, y) =
      (c₁ * x ^ (p ^ s), c₂ * y ^ (p ^ s)) := by
  simp [diagMonomialProdEquiv]

/-- Transport `diagMonomialProdEquiv` across `TaniguchiMul.toProdLinearEquiv` to obtain a
`ZMod p`-linear equivalence between Taniguchi pre-semifields. -/
def diagMonomialTaniguchiEquiv {p m k₁ k₂ : ℕ} [Fact (Nat.Prime p)] {F : Type*} [Field F]
    [Fintype F] [CharP F p] [Algebra (ZMod p) F] {α a b α' a' b' : F}
    (hcard : Fintype.card F = p ^ m) (hm : 0 < m)
    (c₁ c₂ : F) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (s : ℕ) :
    TaniguchiMul F p k₁ α a b ≃ₗ[ZMod p] TaniguchiMul F p k₂ α' a' b' :=
  (TaniguchiMul.toProdLinearEquiv (ZMod p)).trans
    ((diagMonomialProdEquiv F hcard hm c₁ c₂ hc₁ hc₂ s).trans
      (TaniguchiMul.toProdLinearEquiv (ZMod p)).symm)

@[simp] theorem diagMonomialTaniguchiEquiv_apply_toProd {p m k₁ k₂ : ℕ} [Fact (Nat.Prime p)]
    {F : Type*} [Field F] [Fintype F] [CharP F p] [Algebra (ZMod p) F] {α a b α' a' b' : F}
    (hcard : Fintype.card F = p ^ m) (hm : 0 < m)
    (c₁ c₂ : F) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (s : ℕ) (z : TaniguchiMul F p k₁ α a b) :
    (diagMonomialTaniguchiEquiv (k₁ := k₁) (k₂ := k₂) (α := α) (a := a) (b := b)
      (α' := α') (a' := a') (b' := b') hcard hm c₁ c₂ hc₁ hc₂ s z).toProd =
      (c₁ * z.toProd.1 ^ (p ^ s), c₂ * z.toProd.2 ^ (p ^ s)) := by
  rcases z with ⟨⟨x, y⟩⟩
  simp [diagMonomialTaniguchiEquiv, diagMonomialProdEquiv_apply]

theorem conjByToProd_diagMonomialTaniguchiEquiv {p m k₁ k₂ : ℕ} [Fact (Nat.Prime p)]
    {F : Type*} [Field F] [Fintype F] [CharP F p] [Algebra (ZMod p) F] {α a b α' a' b' : F}
    (hcard : Fintype.card F = p ^ m) (hm : 0 < m)
    (c₁ c₂ : F) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (s : ℕ) :
    conjByToProd (diagMonomialTaniguchiEquiv (k₁ := k₁) (k₂ := k₂) (α := α) (a := a) (b := b)
      (α' := α') (a' := a') (b' := b') hcard hm c₁ c₂ hc₁ hc₂ s).toLinearMap =
      blockLinearMap (monomialLinearMap p F c₁ s) 0 0 (monomialLinearMap p F c₂ s) := by
  refine LinearMap.ext fun ⟨x, y⟩ ↦ ?_
  simp [conjByToProd_apply, blockLinearMap_apply, monomialLinearMap_apply]

end DiagonalMonomialEquiv

section DiagonalIsotopy

/-- Extracting the eight coefficient equations (Eqs. (476)–(488) in `Proposition prop:2`) from a
diagonal Frobenius monomial isotopism between `T(p^k, α, a, b)` and `T(p^k, α', a', b')`. -/
theorem taniguchi_diagonal_eight_eqs {p m k : ℕ} [Fact (Nat.Prime p)] {F : Type*}
    [Field F] [Fintype F] [CharP F p] [Algebra (ZMod p) F] {α a b α' a' b' : F}
    (hp₁ : IsTaniguchiParam p m k F α a b) (hk : 2 * k < m)
    (γ : NonAssocRing.Isotopy (ZMod p) (TaniguchiMul F p k α a b)
      (TaniguchiMul F p k α' a' b'))
    (a₁ d₁ a₂ d₂ a₃ d₃ : F) (t : Fin m)
    (hN : conjByToProd γ.out.toLinearMap =
      blockLinearMap (monomialLinearMap p F a₁ t.val) 0 0 (monomialLinearMap p F d₁ t.val))
    (hL : conjByToProd γ.left.toLinearMap =
      blockLinearMap (monomialLinearMap p F a₂ t.val) 0 0 (monomialLinearMap p F d₂ t.val))
    (hM : conjByToProd γ.right.toLinearMap =
      blockLinearMap (monomialLinearMap p F a₃ t.val) 0 0 (monomialLinearMap p F d₃ t.val)) :
    a₁ = a₂ ^ (p ^ k) * a₃ ∧
    a₁ * α ^ (p ^ (2 * k + t.val)) = α' ^ (p ^ (2 * k)) * a₂ * a₃ ^ (p ^ k) ∧
    a₁ * a ^ (p ^ t.val) = a' * a₂ * d₃ ^ (p ^ k) ∧
    a₁ * a ^ (p ^ t.val) * α ^ (p ^ (k + t.val)) = a' * α' ^ (p ^ k) * a₃ * d₂ ^ (p ^ k) ∧
    a₁ * b ^ (p ^ t.val) = b' * d₂ ^ (p ^ k) * d₃ ∧
    a₁ * b ^ (p ^ t.val) * α ^ (p ^ t.val) = b' * α' * d₂ * d₃ ^ (p ^ k) ∧
    d₁ = a₂ * d₃ ^ (p ^ (2 * k)) ∧
    d₁ = a₃ * d₂ ^ (p ^ (2 * k)) := by
  have hm : 0 < m := hp₁.pos_m
  have hcard : Fintype.card F = p ^ m := hp₁.card_eq
  have hp_ne : p ^ t.val ≠ 0 := pow_ne_zero _ (Fact.out : Nat.Prime p).ne_zero
  have hp2_ne : p ^ (2 * k) ≠ 0 := pow_ne_zero _ (Fact.out : Nat.Prime p).ne_zero
  have hq_ne : p ^ k ≠ 0 := pow_ne_zero _ (Fact.out : Nat.Prime p).ne_zero
  have ht_self : frobMod m t.val hm = t := Fin.ext (Nat.mod_eq_of_lt t.isLt)
  have hN_eval : ∀ z : F × F, (γ.out ⟨z⟩).toProd =
      (a₁ * z.1 ^ (p ^ t.val), d₁ * z.2 ^ (p ^ t.val)) := fun ⟨x, y⟩ ↦ by
    have h := DFunLike.congr_fun hN (x, y)
    simp only [conjByToProd_apply, LinearEquiv.coe_toLinearMap, blockLinearMap_apply,
      LinearMap.zero_apply, add_zero, zero_add, monomialLinearMap_apply] at h
    exact h
  have hL_eval : ∀ z : F × F, (γ.left ⟨z⟩).toProd =
      (a₂ * z.1 ^ (p ^ t.val), d₂ * z.2 ^ (p ^ t.val)) := fun ⟨x, y⟩ ↦ by
    have h := DFunLike.congr_fun hL (x, y)
    simp only [conjByToProd_apply, LinearEquiv.coe_toLinearMap, blockLinearMap_apply,
      LinearMap.zero_apply, add_zero, zero_add, monomialLinearMap_apply] at h
    exact h
  have hM_eval : ∀ z : F × F, (γ.right ⟨z⟩).toProd =
      (a₃ * z.1 ^ (p ^ t.val), d₃ * z.2 ^ (p ^ t.val)) := fun ⟨x, y⟩ ↦ by
    have h := DFunLike.congr_fun hM (x, y)
    simp only [conjByToProd_apply, LinearEquiv.coe_toLinearMap, blockLinearMap_apply,
      LinearMap.zero_apply, add_zero, zero_add, monomialLinearMap_apply] at h
    exact h
  have hiso_fst : ∀ x y u v : F,
      a₁ * (x ^ (p ^ k) * u + α ^ (p ^ (2 * k)) * x * u ^ (p ^ k) -
        a * (x * v ^ (p ^ k) - α ^ (p ^ k) * u * y ^ (p ^ k)) -
        b * (y ^ (p ^ k) * v + α * y * v ^ (p ^ k))) ^ (p ^ t.val) =
      (a₂ * x ^ (p ^ t.val)) ^ (p ^ k) * (a₃ * u ^ (p ^ t.val)) +
        α' ^ (p ^ (2 * k)) * (a₂ * x ^ (p ^ t.val)) * (a₃ * u ^ (p ^ t.val)) ^ (p ^ k) -
        a' * ((a₂ * x ^ (p ^ t.val)) * (d₃ * v ^ (p ^ t.val)) ^ (p ^ k) -
          α' ^ (p ^ k) * (a₃ * u ^ (p ^ t.val)) * (d₂ * y ^ (p ^ t.val)) ^ (p ^ k)) -
        b' * ((d₂ * y ^ (p ^ t.val)) ^ (p ^ k) * (d₃ * v ^ (p ^ t.val)) +
          α' * (d₂ * y ^ (p ^ t.val)) * (d₃ * v ^ (p ^ t.val)) ^ (p ^ k)) := by
    intro x y u v
    have h := congrArg (fun w : TaniguchiMul F p k α' a' b' ↦ w.toProd.1)
      (γ.map_mul' ⟨(x, y)⟩ ⟨(u, v)⟩)
    simp only [TaniguchiMul.toProd_mul_fst] at h
    rw [hN_eval, hL_eval, hM_eval] at h
    exact h
  have hiso_snd : ∀ x y u v : F,
      d₁ * (x * v ^ (p ^ (2 * k)) + y ^ (p ^ (2 * k)) * u) ^ (p ^ t.val) =
      (a₂ * x ^ (p ^ t.val)) * (d₃ * v ^ (p ^ t.val)) ^ (p ^ (2 * k)) +
        (d₂ * y ^ (p ^ t.val)) ^ (p ^ (2 * k)) * (a₃ * u ^ (p ^ t.val)) := by
    intro x y u v
    have h := congrArg (fun w : TaniguchiMul F p k α' a' b' ↦ w.toProd.2)
      (γ.map_mul' ⟨(x, y)⟩ ⟨(u, v)⟩)
    simp only [TaniguchiMul.toProd_mul_snd] at h
    rw [hN_eval, hL_eval, hM_eval] at h
    exact h
  have hneq_kt : frobMod m (k + t.val) hm ≠ t := by
    intro heq
    have hv := congrArg Fin.val heq
    simp only [frobMod_val] at hv
    have hdvd : m ∣ (k + t.val) - t.val := dvd_sub_of_mod_eq_val (by omega) t.isLt hv
    have hsub : k + t.val - t.val = k := by omega
    rw [hsub] at hdvd
    have hk1 : 1 ≤ k := hp₁.one_le_k
    have hle := Nat.le_of_dvd hk1 hdvd
    omega
  have h_xu_mat :
      frob2Mono m (k + t.val) t.val hm a₁ +
        frob2Mono m t.val (k + t.val) hm (a₁ * α ^ (p ^ (2 * k + t.val))) =
      frob2Mono m (k + t.val) t.val hm (a₂ ^ (p ^ k) * a₃) +
        frob2Mono m t.val (k + t.val) hm (α' ^ (p ^ (2 * k)) * a₂ * a₃ ^ (p ^ k)) := by
    refine frob2_eq_of_eval_eq hcard _ _ fun x u ↦ ?_
    rw [evalFrob2_add, evalFrob2_add, evalFrob2_frob2Mono hcard hm, evalFrob2_frob2Mono hcard hm,
      evalFrob2_frob2Mono hcard hm, evalFrob2_frob2Mono hcard hm]
    have h0 := hiso_fst x 0 u 0
    simp only [zero_pow hp_ne, zero_pow hq_ne, mul_zero, sub_zero, add_zero,
      add_pow_char_pow, mul_pow, ← pow_mul, ← pow_add] at h0
    convert h0 using 1 <;> ring
  have eq_l1 : a₁ = a₂ ^ (p ^ k) * a₃ := by
    have hf := congrFun (congrFun h_xu_mat (frobMod m (k + t.val) hm)) t
    simp only [Pi.add_apply, frob2Mono_apply, ht_self, and_self, ↓reduceIte, hneq_kt,
      false_and, add_zero] at hf
    exact hf
  have eq_l2 :
      a₁ * α ^ (p ^ (2 * k + t.val)) = α' ^ (p ^ (2 * k)) * a₂ * a₃ ^ (p ^ k) := by
    have hf := congrFun (congrFun h_xu_mat t) (frobMod m (k + t.val) hm)
    simp only [Pi.add_apply, frob2Mono_apply, ht_self, and_self, ↓reduceIte, hneq_kt.symm,
      false_and, zero_add] at hf
    exact hf
  have eq_l3 : a₁ * a ^ (p ^ t.val) = a' * a₂ * d₃ ^ (p ^ k) := by
    have h0 := hiso_fst 1 0 0 1
    simp only [one_pow, zero_pow hp_ne, zero_pow hq_ne, mul_one, mul_zero,
      sub_zero, add_zero, sub_pow_char_pow] at h0
    linear_combination -h0
  have eq_l4 :
      a₁ * a ^ (p ^ t.val) * α ^ (p ^ (k + t.val)) = a' * α' ^ (p ^ k) * a₃ * d₂ ^ (p ^ k) := by
    have h0 := hiso_fst 0 1 1 0
    simp only [one_pow, zero_pow hp_ne, zero_pow hq_ne, mul_one, mul_zero,
      sub_zero, add_zero, sub_pow_char_pow, mul_pow, ← pow_mul, ← pow_add] at h0
    convert h0 using 1 <;> ring
  have h_yv_mat :
      frob2Mono m (k + t.val) t.val hm (-(a₁ * b ^ (p ^ t.val))) +
        frob2Mono m t.val (k + t.val) hm (-(a₁ * b ^ (p ^ t.val) * α ^ (p ^ t.val))) =
      frob2Mono m (k + t.val) t.val hm (-(b' * d₂ ^ (p ^ k) * d₃)) +
        frob2Mono m t.val (k + t.val) hm (-(b' * α' * d₂ * d₃ ^ (p ^ k))) := by
    refine frob2_eq_of_eval_eq hcard _ _ fun y v ↦ ?_
    rw [evalFrob2_add, evalFrob2_add, evalFrob2_frob2Mono hcard hm, evalFrob2_frob2Mono hcard hm,
      evalFrob2_frob2Mono hcard hm, evalFrob2_frob2Mono hcard hm]
    have h0 := hiso_fst 0 y 0 v
    simp only [zero_pow hp_ne, zero_pow hq_ne, mul_zero, zero_mul, sub_zero, zero_sub, zero_add,
      hp₁.neg_pow_prime_pow, add_pow_char_pow, mul_pow, ← pow_mul, ← pow_add] at h0
    convert h0 using 1 <;> ring
  have eq_r1 : a₁ * b ^ (p ^ t.val) = b' * d₂ ^ (p ^ k) * d₃ := by
    have hf := congrFun (congrFun h_yv_mat (frobMod m (k + t.val) hm)) t
    simp only [Pi.add_apply, frob2Mono_apply, ht_self, and_self, ↓reduceIte, hneq_kt,
      false_and, add_zero] at hf
    exact neg_inj.mp hf
  have eq_r2 :
      a₁ * b ^ (p ^ t.val) * α ^ (p ^ t.val) = b' * α' * d₂ * d₃ ^ (p ^ k) := by
    have hf := congrFun (congrFun h_yv_mat t) (frobMod m (k + t.val) hm)
    simp only [Pi.add_apply, frob2Mono_apply, ht_self, and_self, ↓reduceIte, hneq_kt.symm,
      false_and, zero_add] at hf
    exact neg_inj.mp hf
  have eq_r3 : d₁ = a₂ * d₃ ^ (p ^ (2 * k)) := by
    have h0 := hiso_snd 1 0 0 1
    simp only [one_pow, zero_pow hp_ne, zero_pow hp2_ne, mul_one, mul_zero, add_zero] at h0
    exact h0
  have eq_r4 : d₁ = a₃ * d₂ ^ (p ^ (2 * k)) := by
    have h0 := hiso_snd 0 1 1 0
    simp only [one_pow, zero_pow hp_ne, zero_pow hp2_ne, mul_one, mul_zero, zero_add] at h0
    exact h0.trans (mul_comm _ _)
  exact ⟨eq_l1, eq_l2, eq_l3, eq_l4, eq_r1, eq_r2, eq_r3, eq_r4⟩

/-- Converse construction for `Proposition prop:2`: six nonzero coefficients satisfying the eight
equations (Eqs. (476)–(488)) induce an Albert isotopism with diagonal monomial subfunctions of
degree `p ^ t.val`. -/
def taniguchi_isotopy_of_eight_eqs {p m k : ℕ} [Fact (Nat.Prime p)] {F : Type*}
    [Field F] [Fintype F] [CharP F p] [Algebra (ZMod p) F] {α a b α' a' b' : F}
    (hp₁ : IsTaniguchiParam p m k F α a b)
    (a₁ d₁ a₂ d₂ a₃ d₃ : F) (ha₁ : a₁ ≠ 0) (hd₁ : d₁ ≠ 0) (ha₂ : a₂ ≠ 0) (hd₂ : d₂ ≠ 0)
    (ha₃ : a₃ ≠ 0) (hd₃ : d₃ ≠ 0) (t : Fin m)
    (eq_l1 : a₁ = a₂ ^ (p ^ k) * a₃)
    (eq_l2 : a₁ * α ^ (p ^ (2 * k + t.val)) = α' ^ (p ^ (2 * k)) * a₂ * a₃ ^ (p ^ k))
    (eq_l3 : a₁ * a ^ (p ^ t.val) = a' * a₂ * d₃ ^ (p ^ k))
    (eq_l4 : a₁ * a ^ (p ^ t.val) * α ^ (p ^ (k + t.val)) = a' * α' ^ (p ^ k) * a₃ * d₂ ^ (p ^ k))
    (eq_r1 : a₁ * b ^ (p ^ t.val) = b' * d₂ ^ (p ^ k) * d₃)
    (eq_r2 : a₁ * b ^ (p ^ t.val) * α ^ (p ^ t.val) = b' * α' * d₂ * d₃ ^ (p ^ k))
    (eq_r3 : d₁ = a₂ * d₃ ^ (p ^ (2 * k)))
    (eq_r4 : d₁ = a₃ * d₂ ^ (p ^ (2 * k))) :
    NonAssocRing.Isotopy (ZMod p) (TaniguchiMul F p k α a b)
      (TaniguchiMul F p k α' a' b') where
  left := diagMonomialTaniguchiEquiv hp₁.card_eq hp₁.pos_m a₂ d₂ ha₂ hd₂ t.val
  right := diagMonomialTaniguchiEquiv hp₁.card_eq hp₁.pos_m a₃ d₃ ha₃ hd₃ t.val
  out := diagMonomialTaniguchiEquiv hp₁.card_eq hp₁.pos_m a₁ d₁ ha₁ hd₁ t.val
  map_mul' z₁ z₂ := by
    rcases z₁ with ⟨⟨x, y⟩⟩
    rcases z₂ with ⟨⟨u, v⟩⟩
    ext
    · simp only [TaniguchiMul.toProd_mul_fst, diagMonomialTaniguchiEquiv_apply_toProd,
        add_pow_char_pow, sub_pow_char_pow, mul_pow, ← pow_mul]
      have hl1 : a₁ * (x ^ (p ^ k * p ^ t.val) * u ^ (p ^ t.val)) =
          (a₂ * x ^ (p ^ t.val)) ^ (p ^ k) * (a₃ * u ^ (p ^ t.val)) := by
        rw [eq_l1]; simp only [mul_pow, ← pow_mul]; ring
      have hl2 : a₁ * (α ^ (p ^ (2 * k) * p ^ t.val) * x ^ (p ^ t.val) * u ^ (p ^ k * p ^ t.val)) =
          α' ^ (p ^ (2 * k)) * (a₂ * x ^ (p ^ t.val)) * (a₃ * u ^ (p ^ t.val)) ^ (p ^ k) := by
        have h := congrArg (· * (x ^ (p ^ t.val) * u ^ (p ^ k * p ^ t.val))) eq_l2
        rw [pow_add] at h
        simp only [mul_pow, ← pow_mul] at h ⊢
        convert h using 1 <;> ring
      have hl3 : a₁ * (a ^ (p ^ t.val) * (x ^ (p ^ t.val) * v ^ (p ^ k * p ^ t.val))) =
          a' * ((a₂ * x ^ (p ^ t.val)) * (d₃ * v ^ (p ^ t.val)) ^ (p ^ k)) := by
        have h := congrArg (· * (x ^ (p ^ t.val) * v ^ (p ^ k * p ^ t.val))) eq_l3
        simp only [mul_pow, ← pow_mul] at h ⊢
        convert h using 1 <;> ring
      have hl4 : a₁ * (a ^ (p ^ t.val) *
            (α ^ (p ^ k * p ^ t.val) * u ^ (p ^ t.val) * y ^ (p ^ k * p ^ t.val))) =
          a' * (α' ^ (p ^ k) * (a₃ * u ^ (p ^ t.val)) * (d₂ * y ^ (p ^ t.val)) ^ (p ^ k)) := by
        have h := congrArg (· * (u ^ (p ^ t.val) * y ^ (p ^ k * p ^ t.val))) eq_l4
        rw [pow_add] at h
        simp only [mul_pow, ← pow_mul] at h ⊢
        convert h using 1 <;> ring
      have hr1 : a₁ * (b ^ (p ^ t.val) * (y ^ (p ^ k * p ^ t.val) * v ^ (p ^ t.val))) =
          b' * ((d₂ * y ^ (p ^ t.val)) ^ (p ^ k) * (d₃ * v ^ (p ^ t.val))) := by
        have h := congrArg (· * (y ^ (p ^ k * p ^ t.val) * v ^ (p ^ t.val))) eq_r1
        simp only [mul_pow, ← pow_mul] at h ⊢
        convert h using 1 <;> ring
      have hr2 : a₁ * (b ^ (p ^ t.val) *
            (α ^ (p ^ t.val) * y ^ (p ^ t.val) * v ^ (p ^ k * p ^ t.val))) =
          b' * (α' * (d₂ * y ^ (p ^ t.val)) * (d₃ * v ^ (p ^ t.val)) ^ (p ^ k)) := by
        have h := congrArg (· * (y ^ (p ^ t.val) * v ^ (p ^ k * p ^ t.val))) eq_r2
        simp only [mul_pow, ← pow_mul] at h ⊢
        convert h using 1 <;> ring
      calc
        a₁ * (x ^ (p ^ k * p ^ t.val) * u ^ (p ^ t.val) +
              α ^ (p ^ (2 * k) * p ^ t.val) * x ^ (p ^ t.val) * u ^ (p ^ k * p ^ t.val) -
              a ^ (p ^ t.val) * (x ^ (p ^ t.val) * v ^ (p ^ k * p ^ t.val) -
                α ^ (p ^ k * p ^ t.val) * u ^ (p ^ t.val) * y ^ (p ^ k * p ^ t.val)) -
              b ^ (p ^ t.val) * (y ^ (p ^ k * p ^ t.val) * v ^ (p ^ t.val) +
                α ^ (p ^ t.val) * y ^ (p ^ t.val) * v ^ (p ^ k * p ^ t.val)))
          = a₁ * (x ^ (p ^ k * p ^ t.val) * u ^ (p ^ t.val)) +
              a₁ * (α ^ (p ^ (2 * k) * p ^ t.val) * x ^ (p ^ t.val) * u ^ (p ^ k * p ^ t.val)) -
              a₁ * (a ^ (p ^ t.val) * (x ^ (p ^ t.val) * v ^ (p ^ k * p ^ t.val))) +
              a₁ * (a ^ (p ^ t.val) *
                (α ^ (p ^ k * p ^ t.val) * u ^ (p ^ t.val) * y ^ (p ^ k * p ^ t.val))) -
              a₁ * (b ^ (p ^ t.val) * (y ^ (p ^ k * p ^ t.val) * v ^ (p ^ t.val))) -
              a₁ * (b ^ (p ^ t.val) *
                (α ^ (p ^ t.val) * y ^ (p ^ t.val) * v ^ (p ^ k * p ^ t.val))) := by ring
        _ = (a₂ * x ^ (p ^ t.val)) ^ (p ^ k) * (a₃ * u ^ (p ^ t.val)) +
              α' ^ (p ^ (2 * k)) * (a₂ * x ^ (p ^ t.val)) * (a₃ * u ^ (p ^ t.val)) ^ (p ^ k) -
              a' * ((a₂ * x ^ (p ^ t.val)) * (d₃ * v ^ (p ^ t.val)) ^ (p ^ k)) +
              a' * (α' ^ (p ^ k) * (a₃ * u ^ (p ^ t.val)) * (d₂ * y ^ (p ^ t.val)) ^ (p ^ k)) -
              b' * ((d₂ * y ^ (p ^ t.val)) ^ (p ^ k) * (d₃ * v ^ (p ^ t.val))) -
              b' * (α' * (d₂ * y ^ (p ^ t.val)) * (d₃ * v ^ (p ^ t.val)) ^ (p ^ k)) := by
            rw [hl1, hl2, hl3, hl4, hr1, hr2]
        _ = a₂ ^ (p ^ k) * x ^ (p ^ t.val * p ^ k) * (a₃ * u ^ (p ^ t.val)) +
              α' ^ (p ^ (2 * k)) * (a₂ * x ^ (p ^ t.val)) *
                (a₃ ^ (p ^ k) * u ^ (p ^ t.val * p ^ k)) -
              a' * (a₂ * x ^ (p ^ t.val) * (d₃ ^ (p ^ k) * v ^ (p ^ t.val * p ^ k)) -
                α' ^ (p ^ k) * (a₃ * u ^ (p ^ t.val)) * (d₂ ^ (p ^ k) * y ^ (p ^ t.val * p ^ k))) -
              b' * (d₂ ^ (p ^ k) * y ^ (p ^ t.val * p ^ k) * (d₃ * v ^ (p ^ t.val)) +
                α' * (d₂ * y ^ (p ^ t.val)) * (d₃ ^ (p ^ k) * v ^ (p ^ t.val * p ^ k))) := by
            simp only [mul_pow, ← pow_mul]; ring
    · simp only [TaniguchiMul.toProd_mul_snd, diagMonomialTaniguchiEquiv_apply_toProd,
        add_pow_char_pow, mul_pow, ← pow_mul]
      have hs1 : d₁ * (x ^ (p ^ t.val) * v ^ (p ^ (2 * k) * p ^ t.val)) =
          (a₂ * x ^ (p ^ t.val)) * (d₃ * v ^ (p ^ t.val)) ^ (p ^ (2 * k)) := by
        rw [eq_r3]; simp only [mul_pow, ← pow_mul, mul_comm (p ^ (2 * k))]; ac_rfl
      have hs2 : d₁ * (y ^ (p ^ (2 * k) * p ^ t.val) * u ^ (p ^ t.val)) =
          (d₂ * y ^ (p ^ t.val)) ^ (p ^ (2 * k)) * (a₃ * u ^ (p ^ t.val)) := by
        rw [eq_r4]; simp only [mul_pow, ← pow_mul, mul_comm (p ^ (2 * k))]; ac_rfl
      calc
        d₁ * (x ^ (p ^ t.val) * v ^ (p ^ (2 * k) * p ^ t.val) +
              y ^ (p ^ (2 * k) * p ^ t.val) * u ^ (p ^ t.val))
          = d₁ * (x ^ (p ^ t.val) * v ^ (p ^ (2 * k) * p ^ t.val)) +
              d₁ * (y ^ (p ^ (2 * k) * p ^ t.val) * u ^ (p ^ t.val)) := by ring
        _ = (a₂ * x ^ (p ^ t.val)) * (d₃ * v ^ (p ^ t.val)) ^ (p ^ (2 * k)) +
              (d₂ * y ^ (p ^ t.val)) ^ (p ^ (2 * k)) * (a₃ * u ^ (p ^ t.val)) := by
            rw [hs1, hs2]
        _ = a₂ * x ^ (p ^ t.val) * (d₃ ^ (p ^ (2 * k)) * v ^ (p ^ t.val * p ^ (2 * k))) +
              d₂ ^ (p ^ (2 * k)) * y ^ (p ^ t.val * p ^ (2 * k)) * (a₃ * u ^ (p ^ t.val)) := by
            simp only [mul_pow, ← pow_mul]

@[simp, grind =] theorem taniguchi_isotopy_of_eight_eqs_left {p m k : ℕ} [Fact (Nat.Prime p)]
    {F : Type*} [Field F] [Fintype F] [CharP F p] [Algebra (ZMod p) F] {α a b α' a' b' : F}
    (hp₁ : IsTaniguchiParam p m k F α a b)
    (a₁ d₁ a₂ d₂ a₃ d₃ : F) (ha₁ : a₁ ≠ 0) (hd₁ : d₁ ≠ 0) (ha₂ : a₂ ≠ 0) (hd₂ : d₂ ≠ 0)
    (ha₃ : a₃ ≠ 0) (hd₃ : d₃ ≠ 0) (t : Fin m)
    (eq_l1 : a₁ = a₂ ^ (p ^ k) * a₃)
    (eq_l2 : a₁ * α ^ (p ^ (2 * k + t.val)) = α' ^ (p ^ (2 * k)) * a₂ * a₃ ^ (p ^ k))
    (eq_l3 : a₁ * a ^ (p ^ t.val) = a' * a₂ * d₃ ^ (p ^ k))
    (eq_l4 : a₁ * a ^ (p ^ t.val) * α ^ (p ^ (k + t.val)) = a' * α' ^ (p ^ k) * a₃ * d₂ ^ (p ^ k))
    (eq_r1 : a₁ * b ^ (p ^ t.val) = b' * d₂ ^ (p ^ k) * d₃)
    (eq_r2 : a₁ * b ^ (p ^ t.val) * α ^ (p ^ t.val) = b' * α' * d₂ * d₃ ^ (p ^ k))
    (eq_r3 : d₁ = a₂ * d₃ ^ (p ^ (2 * k)))
    (eq_r4 : d₁ = a₃ * d₂ ^ (p ^ (2 * k))) :
    (taniguchi_isotopy_of_eight_eqs hp₁ a₁ d₁ a₂ d₂ a₃ d₃ ha₁ hd₁ ha₂ hd₂ ha₃ hd₃ t
      eq_l1 eq_l2 eq_l3 eq_l4 eq_r1 eq_r2 eq_r3 eq_r4).left =
      diagMonomialTaniguchiEquiv hp₁.card_eq hp₁.pos_m a₂ d₂ ha₂ hd₂ t.val := rfl

@[simp, grind =] theorem taniguchi_isotopy_of_eight_eqs_right {p m k : ℕ} [Fact (Nat.Prime p)]
    {F : Type*} [Field F] [Fintype F] [CharP F p] [Algebra (ZMod p) F] {α a b α' a' b' : F}
    (hp₁ : IsTaniguchiParam p m k F α a b)
    (a₁ d₁ a₂ d₂ a₃ d₃ : F) (ha₁ : a₁ ≠ 0) (hd₁ : d₁ ≠ 0) (ha₂ : a₂ ≠ 0) (hd₂ : d₂ ≠ 0)
    (ha₃ : a₃ ≠ 0) (hd₃ : d₃ ≠ 0) (t : Fin m)
    (eq_l1 : a₁ = a₂ ^ (p ^ k) * a₃)
    (eq_l2 : a₁ * α ^ (p ^ (2 * k + t.val)) = α' ^ (p ^ (2 * k)) * a₂ * a₃ ^ (p ^ k))
    (eq_l3 : a₁ * a ^ (p ^ t.val) = a' * a₂ * d₃ ^ (p ^ k))
    (eq_l4 : a₁ * a ^ (p ^ t.val) * α ^ (p ^ (k + t.val)) = a' * α' ^ (p ^ k) * a₃ * d₂ ^ (p ^ k))
    (eq_r1 : a₁ * b ^ (p ^ t.val) = b' * d₂ ^ (p ^ k) * d₃)
    (eq_r2 : a₁ * b ^ (p ^ t.val) * α ^ (p ^ t.val) = b' * α' * d₂ * d₃ ^ (p ^ k))
    (eq_r3 : d₁ = a₂ * d₃ ^ (p ^ (2 * k)))
    (eq_r4 : d₁ = a₃ * d₂ ^ (p ^ (2 * k))) :
    (taniguchi_isotopy_of_eight_eqs hp₁ a₁ d₁ a₂ d₂ a₃ d₃ ha₁ hd₁ ha₂ hd₂ ha₃ hd₃ t
      eq_l1 eq_l2 eq_l3 eq_l4 eq_r1 eq_r2 eq_r3 eq_r4).right =
      diagMonomialTaniguchiEquiv hp₁.card_eq hp₁.pos_m a₃ d₃ ha₃ hd₃ t.val := rfl

@[simp, grind =] theorem taniguchi_isotopy_of_eight_eqs_out {p m k : ℕ} [Fact (Nat.Prime p)]
    {F : Type*} [Field F] [Fintype F] [CharP F p] [Algebra (ZMod p) F] {α a b α' a' b' : F}
    (hp₁ : IsTaniguchiParam p m k F α a b)
    (a₁ d₁ a₂ d₂ a₃ d₃ : F) (ha₁ : a₁ ≠ 0) (hd₁ : d₁ ≠ 0) (ha₂ : a₂ ≠ 0) (hd₂ : d₂ ≠ 0)
    (ha₃ : a₃ ≠ 0) (hd₃ : d₃ ≠ 0) (t : Fin m)
    (eq_l1 : a₁ = a₂ ^ (p ^ k) * a₃)
    (eq_l2 : a₁ * α ^ (p ^ (2 * k + t.val)) = α' ^ (p ^ (2 * k)) * a₂ * a₃ ^ (p ^ k))
    (eq_l3 : a₁ * a ^ (p ^ t.val) = a' * a₂ * d₃ ^ (p ^ k))
    (eq_l4 : a₁ * a ^ (p ^ t.val) * α ^ (p ^ (k + t.val)) = a' * α' ^ (p ^ k) * a₃ * d₂ ^ (p ^ k))
    (eq_r1 : a₁ * b ^ (p ^ t.val) = b' * d₂ ^ (p ^ k) * d₃)
    (eq_r2 : a₁ * b ^ (p ^ t.val) * α ^ (p ^ t.val) = b' * α' * d₂ * d₃ ^ (p ^ k))
    (eq_r3 : d₁ = a₂ * d₃ ^ (p ^ (2 * k)))
    (eq_r4 : d₁ = a₃ * d₂ ^ (p ^ (2 * k))) :
    (taniguchi_isotopy_of_eight_eqs hp₁ a₁ d₁ a₂ d₂ a₃ d₃ ha₁ hd₁ ha₂ hd₂ ha₃ hd₃ t
      eq_l1 eq_l2 eq_l3 eq_l4 eq_r1 eq_r2 eq_r3 eq_r4).out =
      diagMonomialTaniguchiEquiv hp₁.card_eq hp₁.pos_m a₁ d₁ ha₁ hd₁ t.val := rfl

/-- Forward implication of `Proposition prop:2`: if `(N, L, M)` is an isotopism between
`T(q₁, α, a, b)` and `T(q₂, α', a', b')` (`0 < k₁ < m / 2`, `0 < k₂ ≤ m / 2`, `a, a' ∈ {0, 1}`)
whose nonzero subfunctions of `L` and `M` are monomials of the same degree, then `k₁ = k₂` and
the parameter relation holds for some `t : Fin m`. -/
theorem taniguchi_diagonal_isotopy_imp {p m k₁ k₂ : ℕ} [Fact (Nat.Prime p)] {F : Type*}
    [Field F] [Fintype F] [CharP F p] [Algebra (ZMod p) F] {α a b α' a' b' : F}
    (hp₁ : IsTaniguchiParam p m k₁ F α a b) (hp₂ : IsTaniguchiParam p m k₂ F α' a' b')
    (hk₁ : 2 * k₁ < m) (hk₂ : 2 * k₂ ≤ m)
    (ha : a = 0 ∨ a = 1) (ha' : a' = 0 ∨ a' = 1)
    (γ : NonAssocRing.Isotopy (ZMod p) (TaniguchiMul F p k₁ α a b)
      (TaniguchiMul F p k₂ α' a' b'))
    (hL : HasSameDegreeMonomialSubfns (p := p) (m := m) F (conjByToProd γ.left.toLinearMap))
    (hM : HasSameDegreeMonomialSubfns (p := p) (m := m) F (conjByToProd γ.right.toLinearMap)) :
    k₁ = k₂ ∧ ∃ t : Fin m,
      (a = 0 ∧ a' = 0 ∧
        (∃ u : Fˣ, (u : F) ^ (p ^ k₁ - 1) = α ^ (p ^ t.val) / α') ∧
        (∃ w : Fˣ, (w : F) ^ (p ^ k₁ + 1) = b ^ (p ^ t.val) / b')) ∨
      (a = 1 ∧ a' = 1 ∧
        (∃ u : Fˣ, (u : F) ^ (p ^ k₁ - 1) = α ^ (p ^ t.val) / α') ∧
        b' = b ^ (p ^ t.val)) := by
  have hm : 0 < m := hp₁.pos_m
  have hcard : Fintype.card F = p ^ m := hp₁.card_eq
  have hα : α ≠ 0 := hp₁.alpha_ne_zero
  have hα' : α' ≠ 0 := hp₂.alpha_ne_zero
  have hb : b ≠ 0 := hp₁.b_ne_zero
  have hb' : b' ≠ 0 := hp₂.b_ne_zero
  have hq_ge1 : 1 ≤ p ^ k₁ := Nat.one_le_pow k₁ p (Fact.out : Nat.Prime p).pos
  have hpow_sub : ∀ z : F, z ≠ 0 → z ^ (p ^ k₁ - 1) * z = z ^ (p ^ k₁) := fun z _ ↦ by
    rw [← pow_succ, Nat.sub_add_cancel hq_ge1]
  have hpow_sub_sq : ∀ z : F, z ≠ 0 → z ^ (p ^ (2 * k₁) - 1) * z = z ^ (p ^ (2 * k₁)) :=
    fun z _ ↦ by
    have h1 : 1 ≤ p ^ (2 * k₁) := Nat.one_le_pow (2 * k₁) p (Fact.out : Nat.Prime p).pos
    rw [← pow_succ, Nat.sub_add_cancel h1]
  obtain ⟨hk_eq, hdiag | hswap⟩ :=
    isotopy_monomial_reduction_firststep hp₁ hp₂ hk₁ hk₂ γ hL hM
  · subst hk_eq
    obtain ⟨a₁, d₁, a₂, d₂, a₃, d₃, t, ha₁, _, ha₂, hd₂, ha₃, hd₃, hN, hL', hM'⟩ := hdiag
    refine ⟨rfl, t, ?_⟩
    obtain ⟨eq_l1, eq_l2, eq_l3, _, eq_r1, eq_r2, eq_r3, eq_r4⟩ :=
      taniguchi_diagonal_eight_eqs hp₁ hk₁ γ a₁ d₁ a₂ d₂ a₃ d₃ t hN hL' hM'
    let A₂ := a₂
    let A₃ := a₃
    let D₂ := d₂
    let D₃ := d₃
    let B := α ^ (p ^ t.val)
    let C := b ^ (p ^ t.val)
    have hA₂ : A₂ ≠ 0 := ha₂
    have hA₃ : A₃ ≠ 0 := ha₃
    have hD₂ : D₂ ≠ 0 := hd₂
    have hD₃ : D₃ ≠ 0 := hd₃
    have hB : B ≠ 0 := pow_ne_zero _ hα
    have hq_rel2 : (D₃ / D₂) ^ (p ^ k₁ - 1) = B / α' := by
      have h1 : D₂ ^ (p ^ k₁) * D₃ * B = α' * (D₂ * D₃ ^ (p ^ k₁)) := by
        have he := eq_r2
        rw [eq_r1] at he
        dsimp [D₂, D₃, B]
        have hmul' : b' * (d₂ ^ (p ^ k₁) * d₃ * α ^ (p ^ t.val)) =
            b' * (α' * (d₂ * d₃ ^ (p ^ k₁))) := by
          calc
            b' * (d₂ ^ (p ^ k₁) * d₃ * α ^ (p ^ t.val))
              = b' * d₂ ^ (p ^ k₁) * d₃ * α ^ (p ^ t.val) := by ring
            _ = b' * α' * d₂ * d₃ ^ (p ^ k₁) := he
            _ = b' * (α' * (d₂ * d₃ ^ (p ^ k₁))) := by ring
        exact mul_left_cancel₀ hb' hmul'
      rw [← hpow_sub D₂ hD₂, ← hpow_sub D₃ hD₃] at h1
      rw [div_pow]
      field_simp [hD₂, hD₃, hα']
      apply mul_left_cancel₀ (mul_ne_zero hD₂ hD₃)
      calc
        (D₂ * D₃) * (D₃ ^ (p ^ k₁ - 1) * α')
          = α' * (D₂ * (D₃ ^ (p ^ k₁ - 1) * D₃)) := by ring
        _ = (D₂ ^ (p ^ k₁ - 1) * D₂) * D₃ * B := h1.symm
        _ = (D₂ * D₃) * (D₂ ^ (p ^ k₁ - 1) * B) := by ring
    have hA_eq_D : A₃ / A₂ = (D₃ / D₂) ^ (p ^ (2 * k₁)) := by
      have he := eq_r3.symm.trans eq_r4
      rw [div_pow]
      field_simp [hA₂, hD₂]
      exact he.symm
    have hu_ex : ∃ u : Fˣ, (u : F) ^ (p ^ k₁ - 1) = B / α' := by
      let u₀ := (D₃ / D₂) ^ (p ^ m)
      have hu₀_ne : u₀ ≠ 0 := pow_ne_zero _ (div_ne_zero hD₃ hD₂)
      refine ⟨Units.mk0 u₀ hu₀_ne, ?_⟩
      simp only [Units.val_mk0]
      dsimp [u₀]
      rw [← pow_mul, mul_comm (p ^ m), pow_mul, hq_rel2]
      exact hp₁.pow_prime_pow_m (B / α')
    have h1_r : (A₂ ^ (p ^ k₁) * A₃) * C = b' * (D₂ ^ (p ^ k₁) * D₃) := by
      have he := eq_r1
      rw [eq_l1] at he
      dsimp [A₂, A₃, D₂, D₃, C]
      calc
        (a₂ ^ (p ^ k₁) * a₃) * b ^ (p ^ t.val) = b' * d₂ ^ (p ^ k₁) * d₃ := he
        _ = b' * (d₂ ^ (p ^ k₁) * d₃) := by ring
    have hD_sq : (D₃ / D₂) ^ (p ^ (2 * k₁) - 1) = (B / α') ^ (p ^ k₁ + 1) := by
      have hfac : p ^ (2 * k₁) - 1 = (p ^ k₁ - 1) * (p ^ k₁ + 1) := by
        have h2k : (p : ℤ) ^ (2 * k₁) = (p : ℤ) ^ k₁ * (p : ℤ) ^ k₁ := by
          rw [two_mul, pow_add]
        zify [hq_ge1, show 1 ≤ p ^ (2 * k₁) from
          Nat.one_le_pow (2 * k₁) p (Fact.out : Nat.Prime p).pos]
        rw [h2k]
        ring
      rw [hfac, pow_mul, hq_rel2]
    have hA2D3 : A₂ * D₃ = (α' / B) ^ (p ^ k₁ + 1) * (A₃ * D₂) := by
      have hsub := hpow_sub_sq (D₃ / D₂) (div_ne_zero hD₃ hD₂)
      rw [hD_sq, ← hA_eq_D] at hsub
      have hinv : (B / α') ^ (p ^ k₁ + 1) * (α' / B) ^ (p ^ k₁ + 1) = 1 := by
        rw [← mul_pow, div_mul_div_cancel₀ hα', div_self hB, one_pow]
      have hstep : (D₃ / D₂) = (α' / B) ^ (p ^ k₁ + 1) * (A₃ / A₂) := by
        calc
          D₃ / D₂ = ((B / α') ^ (p ^ k₁ + 1) * (α' / B) ^ (p ^ k₁ + 1)) * (D₃ / D₂) := by
            rw [hinv, one_mul]
          _ = (α' / B) ^ (p ^ k₁ + 1) * ((B / α') ^ (p ^ k₁ + 1) * (D₃ / D₂)) := by ring
          _ = (α' / B) ^ (p ^ k₁ + 1) * (A₃ / A₂) := by rw [hsub]
      field_simp [hA₂, hD₂] at hstep
      convert hstep using 1 <;> ring
    have hb_rel : C / b' = ((D₂ / A₂) * (α' / B)) ^ (p ^ k₁ + 1) := by
      have hmul : (A₂ ^ (p ^ k₁ + 1) * A₃) * C =
          ((α' / B) ^ (p ^ k₁ + 1) * D₂ ^ (p ^ k₁ + 1) * A₃) * b' := by
        calc
          (A₂ ^ (p ^ k₁ + 1) * A₃) * C = A₂ * ((A₂ ^ (p ^ k₁) * A₃) * C) := by
            rw [pow_succ]; ring
          _ = A₂ * (b' * (D₂ ^ (p ^ k₁) * D₃)) := by rw [h1_r]
          _ = (A₂ * D₃) * D₂ ^ (p ^ k₁) * b' := by ring
          _ = ((α' / B) ^ (p ^ k₁ + 1) * (A₃ * D₂)) * D₂ ^ (p ^ k₁) * b' := by rw [hA2D3]
          _ = ((α' / B) ^ (p ^ k₁ + 1) * D₂ ^ (p ^ k₁ + 1) * A₃) * b' := by
            rw [pow_succ D₂]; ring
      rw [mul_pow, div_pow, div_mul_eq_mul_div, div_eq_div_iff hb' (pow_ne_zero _ hA₂)]
      apply mul_right_cancel₀ hA₃
      calc
        C * A₂ ^ (p ^ k₁ + 1) * A₃
          = (A₂ ^ (p ^ k₁ + 1) * A₃) * C := by ring
        _ = ((α' / B) ^ (p ^ k₁ + 1) * D₂ ^ (p ^ k₁ + 1) * A₃) * b' := hmul
        _ = D₂ ^ (p ^ k₁ + 1) * (α' / B) ^ (p ^ k₁ + 1) * b' * A₃ := by ring
    rcases ha with rfl | rfl <;> rcases ha' with rfl | rfl
    · refine Or.inl ⟨rfl, rfl, hu_ex, ?_⟩
      let w₀ := (D₂ / A₂) * (α' / B)
      have hw₀ : w₀ ≠ 0 := mul_ne_zero (div_ne_zero hD₂ hA₂) (div_ne_zero hα' hB)
      exact ⟨Units.mk0 w₀ hw₀, hb_rel.symm⟩
    · exfalso
      have he := eq_l3
      rw [zero_pow (pow_ne_zero _ (Fact.out : Nat.Prime p).ne_zero)] at he
      simp only [mul_zero, one_mul] at he
      have hne : a₂ * d₃ ^ (p ^ k₁) ≠ 0 := mul_ne_zero ha₂ (pow_ne_zero _ hd₃)
      exact hne he.symm
    · exfalso
      have he := eq_l3
      simp only [one_pow, mul_one, zero_mul] at he
      exact ha₁ he
    · refine Or.inr ⟨rfl, rfl, hu_ex, ?_⟩
      have he := eq_l3
      rw [eq_l1] at he
      simp only [one_pow, mul_one, one_mul] at he
      have hA_eq : A₂ ^ (p ^ k₁) * A₃ = A₂ * D₃ ^ (p ^ k₁) := he
      have hpow2k : p ^ (2 * k₁) = p ^ k₁ + (p ^ k₁ - 1) * p ^ k₁ := by
        have h2k : p ^ (2 * k₁) = p ^ k₁ * p ^ k₁ := by rw [two_mul, pow_add]
        have h1 : 1 + (p ^ k₁ - 1) = p ^ k₁ := by omega
        calc
          p ^ (2 * k₁) = p ^ k₁ * (1 + (p ^ k₁ - 1)) := by rw [h2k, h1]
          _ = p ^ k₁ + (p ^ k₁ - 1) * p ^ k₁ := by ring
      have hD2A2_pow : (D₂ / A₂) ^ (p ^ k₁) = (B / α') ^ (p ^ k₁) := by
        have hstep : (A₂ / D₂) ^ (p ^ k₁) * (A₃ / A₂) = (D₃ / D₂) ^ (p ^ k₁) := by
          rw [div_pow, div_pow]
          field_simp [hA₂, hD₂]
          convert hA_eq using 1
        rw [hA_eq_D, hpow2k, pow_add, pow_mul, hq_rel2] at hstep
        have hD32_pow : (D₃ / D₂) ^ (p ^ k₁) ≠ 0 := pow_ne_zero _ (div_ne_zero hD₃ hD₂)
        have h1' : (A₂ / D₂) ^ (p ^ k₁) * (B / α') ^ (p ^ k₁) = 1 := by
          apply mul_right_cancel₀ hD32_pow
          calc
            (A₂ / D₂) ^ (p ^ k₁) * (B / α') ^ (p ^ k₁) * (D₃ / D₂) ^ (p ^ k₁)
              = (A₂ / D₂) ^ (p ^ k₁) * ((D₃ / D₂) ^ (p ^ k₁) * (B / α') ^ (p ^ k₁)) := by ring
            _ = (D₃ / D₂) ^ (p ^ k₁) := hstep
            _ = 1 * (D₃ / D₂) ^ (p ^ k₁) := by ring
        rw [div_pow, div_pow] at h1' ⊢
        field_simp [hA₂, hD₂, hα', hB] at h1' ⊢
        exact h1'.symm
      have hD2A2_eq : D₂ / A₂ = B / α' := by
        have hpow_m := congrArg (fun z : F ↦ z ^ (p ^ (m - k₁))) hD2A2_pow
        simp only [← pow_mul, ← pow_add] at hpow_m
        have hsum : k₁ + (m - k₁) = m := by omega
        rw [hsum, hp₁.pow_prime_pow_m, hp₁.pow_prime_pow_m] at hpow_m
        exact hpow_m
      have h1_ratio : (D₂ / A₂) * (α' / B) = 1 := by
        rw [hD2A2_eq, div_mul_div_cancel₀ hα', div_self hB]
      rw [h1_ratio, one_pow] at hb_rel
      dsimp [C] at hb_rel
      exact ((div_eq_one_iff_eq hb').mp hb_rel).symm
  · subst hk_eq
    rcases hswap with
      ⟨_, ha0, ha'0, a₁, d₁, b₂, c₂, b₃, c₃, t, ha₁, _, hb₂, hc₂, hb₃, hc₃, hN, hL', hM'⟩
    let t' : Fin m := frobMod m (t.val + k₁) hm
    have hp_ne : p ^ t.val ≠ 0 := pow_ne_zero _ (Fact.out : Nat.Prime p).ne_zero
    have hq_ne : p ^ k₁ ≠ 0 := pow_ne_zero _ (Fact.out : Nat.Prime p).ne_zero
    have hp2_ne : p ^ (2 * k₁) ≠ 0 := pow_ne_zero _ (Fact.out : Nat.Prime p).ne_zero
    have ht_self : frobMod m t.val hm = t := Fin.ext (Nat.mod_eq_of_lt t.isLt)
    have hneq_kt : frobMod m (k₁ + t.val) hm ≠ t := by
      intro h
      rw [frobMod_eq_fin_iff] at h
      have hdvd : m ∣ (k₁ + t.val) - t.val := dvd_sub_of_mod_eq_val (by omega) t.isLt h
      have hs : k₁ + t.val - t.val = k₁ := by omega
      rw [hs] at hdvd
      have := Nat.le_of_dvd hp₁.one_le_k hdvd; omega
    have hN_eval : ∀ z : F × F, (γ.out ⟨z⟩).toProd =
        (a₁ * z.1 ^ (p ^ t.val), d₁ * z.2 ^ (p ^ (t.val + 2 * k₁))) := fun ⟨x, y⟩ ↦ by
      have h := DFunLike.congr_fun hN (x, y)
      simp only [conjByToProd_apply, LinearEquiv.coe_toLinearMap, blockLinearMap_apply,
        LinearMap.zero_apply, add_zero, zero_add, monomialLinearMap_apply] at h
      exact h
    have hL_eval : ∀ z : F × F, (γ.left ⟨z⟩).toProd =
        (b₂ * z.2 ^ (p ^ t.val), c₂ * z.1 ^ (p ^ t.val)) := fun ⟨x, y⟩ ↦ by
      have h := DFunLike.congr_fun hL' (x, y)
      simp only [conjByToProd_apply, LinearEquiv.coe_toLinearMap, blockLinearMap_apply,
        LinearMap.zero_apply, add_zero, zero_add, monomialLinearMap_apply] at h
      exact h
    have hM_eval : ∀ z : F × F, (γ.right ⟨z⟩).toProd =
        (b₃ * z.2 ^ (p ^ t.val), c₃ * z.1 ^ (p ^ t.val)) := fun ⟨x, y⟩ ↦ by
      have h := DFunLike.congr_fun hM' (x, y)
      simp only [conjByToProd_apply, LinearEquiv.coe_toLinearMap, blockLinearMap_apply,
        LinearMap.zero_apply, add_zero, zero_add, monomialLinearMap_apply] at h
      exact h
    have h_xu_mat :
        frob2Mono m (k₁ + t.val) t.val hm a₁ +
          frob2Mono m t.val (k₁ + t.val) hm (a₁ * α ^ (p ^ (2 * k₁ + t.val))) =
        frob2Mono m (k₁ + t.val) t.val hm (-b' * c₂ ^ (p ^ k₁) * c₃) +
          frob2Mono m t.val (k₁ + t.val) hm (-b' * α' * c₂ * c₃ ^ (p ^ k₁)) := by
      refine frob2_eq_of_eval_eq hcard _ _ fun x u ↦ ?_
      rw [evalFrob2_add, evalFrob2_add, evalFrob2_frob2Mono hcard hm,
        evalFrob2_frob2Mono hcard hm, evalFrob2_frob2Mono hcard hm, evalFrob2_frob2Mono hcard hm]
      have h0 := congrArg (fun w : TaniguchiMul F p k₁ α' a' b' ↦ w.toProd.1)
        (γ.map_mul' ⟨(x, 0)⟩ ⟨(u, 0)⟩)
      simp only [TaniguchiMul.toProd_mul_fst] at h0
      rw [hN_eval, hL_eval, hM_eval] at h0
      simp only [TaniguchiMul.toProd_mul_fst, ha'0, zero_pow hp_ne, zero_pow hq_ne, mul_zero,
        zero_mul, sub_zero, add_zero, add_pow_char_pow, mul_pow, ← pow_mul, ← pow_add] at h0
      convert h0 using 1 <;> ring
    have eq_s1 : a₁ = -b' * c₂ ^ (p ^ k₁) * c₃ := by
      have hf := congrFun (congrFun h_xu_mat (frobMod m (k₁ + t.val) hm)) t
      simp only [Pi.add_apply, frob2Mono_apply, ht_self, and_self, ↓reduceIte, hneq_kt,
        false_and, add_zero] at hf
      exact hf
    have eq_s2 : a₁ * α ^ (p ^ (2 * k₁ + t.val)) = -b' * α' * c₂ * c₃ ^ (p ^ k₁) := by
      have hf := congrFun (congrFun h_xu_mat t) (frobMod m (k₁ + t.val) hm)
      simp only [Pi.add_apply, frob2Mono_apply, ht_self, and_self, ↓reduceIte, hneq_kt.symm,
        false_and, zero_add] at hf
      exact hf
    refine ⟨rfl, t', Or.inl ⟨ha0, ha'0, ?_, ?_⟩⟩
    · have hα_2k : (c₃ / c₂) ^ (p ^ k₁ - 1) = α ^ (p ^ (2 * k₁ + t.val)) / α' := by
        have h1 : c₂ ^ (p ^ k₁) * c₃ * α ^ (p ^ (2 * k₁ + t.val)) =
            α' * (c₂ * c₃ ^ (p ^ k₁)) := by
          have he := eq_s2
          rw [eq_s1] at he
          have h2 : (-b') * (c₂ ^ (p ^ k₁) * c₃ * α ^ (p ^ (2 * k₁ + t.val))) =
              (-b') * (α' * (c₂ * c₃ ^ (p ^ k₁))) := by
            calc
              (-b') * (c₂ ^ (p ^ k₁) * c₃ * α ^ (p ^ (2 * k₁ + t.val)))
                = -b' * c₂ ^ (p ^ k₁) * c₃ * α ^ (p ^ (2 * k₁ + t.val)) := by ring
              _ = -b' * α' * c₂ * c₃ ^ (p ^ k₁) := he
              _ = (-b') * (α' * (c₂ * c₃ ^ (p ^ k₁))) := by ring
          exact mul_left_cancel₀ (neg_ne_zero.mpr hb') h2
        rw [← hpow_sub c₂ hc₂, ← hpow_sub c₃ hc₃] at h1
        rw [div_pow]
        field_simp [hc₂, hc₃, hα']
        apply mul_left_cancel₀ (mul_ne_zero hc₂ hc₃)
        calc
          (c₂ * c₃) * (c₃ ^ (p ^ k₁ - 1) * α')
            = α' * (c₂ * (c₃ ^ (p ^ k₁ - 1) * c₃)) := by ring
          _ = (c₂ ^ (p ^ k₁ - 1) * c₂) * c₃ * α ^ (p ^ (2 * k₁ + t.val)) := h1.symm
          _ = (c₂ * c₃) * (c₂ ^ (p ^ k₁ - 1) * α ^ (p ^ (2 * k₁ + t.val))) := by ring
      have hα_t' : (α ^ (p ^ t'.val)) ^ (p ^ k₁) = α ^ (p ^ (2 * k₁ + t.val)) := by
        rw [pow_prime_pow_frobMod hcard hm, ← pow_mul, ← pow_add,
          show t.val + k₁ + k₁ = 2 * k₁ + t.val by omega]
      let u₁ := (c₃ / c₂) / α ^ (p ^ t'.val)
      have hu₁_ne : u₁ ≠ 0 := div_ne_zero (div_ne_zero hc₃ hc₂) (pow_ne_zero _ hα)
      refine ⟨Units.mk0 u₁ hu₁_ne, ?_⟩
      dsimp [u₁]
      rw [div_pow, hα_2k, ← hα_t', ← hpow_sub _ (pow_ne_zero _ hα)]
      field_simp [hα', pow_ne_zero _ hα]
    · have eq_s3 : -(a₁ * b ^ (p ^ t.val)) = b₂ ^ (p ^ k₁) * b₃ := by
        have h_yv_mat :
            frob2Mono m (k₁ + t.val) t.val hm (-(a₁ * b ^ (p ^ t.val))) +
              frob2Mono m t.val (k₁ + t.val) hm (-(a₁ * b ^ (p ^ t.val) * α ^ (p ^ t.val))) =
            frob2Mono m (k₁ + t.val) t.val hm (b₂ ^ (p ^ k₁) * b₃) +
              frob2Mono m t.val (k₁ + t.val) hm (α' ^ (p ^ (2 * k₁)) * b₂ * b₃ ^ (p ^ k₁)) := by
          refine frob2_eq_of_eval_eq hcard _ _ fun y v ↦ ?_
          rw [evalFrob2_add, evalFrob2_add, evalFrob2_frob2Mono hcard hm,
            evalFrob2_frob2Mono hcard hm, evalFrob2_frob2Mono hcard hm,
            evalFrob2_frob2Mono hcard hm]
          have h0 := congrArg (fun w : TaniguchiMul F p k₁ α' a' b' ↦ w.toProd.1)
            (γ.map_mul' ⟨(0, y)⟩ ⟨(0, v)⟩)
          simp only [TaniguchiMul.toProd_mul_fst] at h0
          rw [hN_eval, hL_eval, hM_eval] at h0
          simp only [TaniguchiMul.toProd_mul_fst, ha'0, zero_pow hp_ne, zero_pow hq_ne, mul_zero,
            sub_zero, zero_add, add_pow_char_pow, sub_pow_char_pow, mul_pow, ← pow_mul,
            ← pow_add] at h0
          convert h0 using 1 <;> ring
        have hf := congrFun (congrFun h_yv_mat (frobMod m (k₁ + t.val) hm)) t
        simp only [Pi.add_apply, frob2Mono_apply, ht_self, and_self, ↓reduceIte, hneq_kt,
          false_and, add_zero] at hf
        exact hf
      have eq_s4 : d₁ = c₂ ^ (p ^ (2 * k₁)) * b₃ := by
        have h0 := congrArg (fun w : TaniguchiMul F p k₁ α' a' b' ↦ w.toProd.2)
          (γ.map_mul' ⟨(1, 0)⟩ ⟨(0, 1)⟩)
        simp only [TaniguchiMul.toProd_mul_snd] at h0
        rw [hN_eval, hL_eval, hM_eval] at h0
        simp only [TaniguchiMul.toProd_mul_snd, one_pow, zero_pow hp_ne, zero_pow hp2_ne,
          mul_one, mul_zero, zero_add, add_zero] at h0
        exact h0
      have eq_s5 : d₁ = b₂ * c₃ ^ (p ^ (2 * k₁)) := by
        have h0 := congrArg (fun w : TaniguchiMul F p k₁ α' a' b' ↦ w.toProd.2)
          (γ.map_mul' ⟨(0, 1)⟩ ⟨(1, 0)⟩)
        simp only [TaniguchiMul.toProd_mul_snd] at h0
        rw [hN_eval, hL_eval, hM_eval] at h0
        simp only [TaniguchiMul.toProd_mul_snd, one_pow, zero_pow hp_ne, zero_pow hp2_ne,
          mul_one, mul_zero, zero_add, add_zero] at h0
        exact h0
      have hb3_eq : b₃ = b₂ * (c₃ / c₂) ^ (p ^ (2 * k₁)) := by
        have he := eq_s4.symm.trans eq_s5
        rw [div_pow]
        field_simp [hc₂]
        convert he using 1; ring
      have hpow2k : p ^ (2 * k₁) = (p ^ k₁ - 1) * (p ^ k₁ + 1) + 1 := by
        have h2k : (p ^ (2 * k₁) : ℤ) = (p ^ k₁ : ℤ) * (p ^ k₁ : ℤ) := by
          exact_mod_cast (show p ^ (2 * k₁) = p ^ k₁ * p ^ k₁ by rw [two_mul, pow_add])
        zify [hq_ge1, show 1 ≤ p ^ (2 * k₁) from
          Nat.one_le_pow (2 * k₁) p (Fact.out : Nat.Prime p).pos]
        rw [h2k]; ring
      let w₀ := b₂ * c₃ ^ (p ^ k₁ - 1) / c₂ ^ (p ^ k₁)
      have hw₀_ne : w₀ ≠ 0 :=
        div_ne_zero (mul_ne_zero hb₂ (pow_ne_zero _ hc₃)) (pow_ne_zero _ hc₂)
      have hbt_rel : b' * b ^ (p ^ t.val) = w₀ ^ (p ^ k₁ + 1) := by
        have he := eq_s3
        rw [eq_s1, hb3_eq, div_pow] at he
        have hc₃_exp : c₃ ^ (p ^ (2 * k₁)) = (c₃ ^ (p ^ k₁ - 1)) ^ (p ^ k₁ + 1) * c₃ := by
          rw [← pow_mul, ← pow_succ, ← hpow2k]
        have hc₂_exp : (c₂ ^ (p ^ k₁)) ^ (p ^ k₁ + 1) = c₂ ^ (p ^ (2 * k₁)) * c₂ ^ (p ^ k₁) := by
          rw [pow_succ, ← pow_mul, ← pow_add p k₁ k₁, ← two_mul]
        dsimp [w₀]
        rw [div_pow, mul_pow, hc₂_exp, pow_succ]
        rw [hc₃_exp] at he
        field_simp [hc₂, hc₃] at he ⊢
        linear_combination he
      have hb_t' : b ^ (p ^ t'.val) = (b ^ (p ^ t.val)) ^ (p ^ k₁) := by
        rw [pow_prime_pow_frobMod hcard hm, ← pow_mul, ← pow_add]
      let w₁ := w₀ ^ (p ^ k₁) / b'
      have hw₁_ne : w₁ ≠ 0 := div_ne_zero (pow_ne_zero _ hw₀_ne) hb'
      refine ⟨Units.mk0 w₁ hw₁_ne, ?_⟩
      dsimp [w₁]
      rw [div_pow, ← pow_mul, mul_comm (p ^ k₁), pow_mul, ← hbt_rel, mul_pow, ← hb_t', pow_succ]
      field_simp [hb']

/-- Backward implication of `Proposition prop:2`: if `k₁ = k₂` and the parameter relation holds for
some `t : Fin m`, then there exists an isotopism between `T(q, α, a, b)` and `T(q, α', a', b')`
whose nonzero subfunctions of `L` and `M` are monomials of degree `p ^ t.val`. -/
theorem taniguchi_diagonal_isotopy_of_params {p m k : ℕ} [Fact (Nat.Prime p)] {F : Type*}
    [Field F] [Fintype F] [CharP F p] [Algebra (ZMod p) F] {α a b α' a' b' : F}
    (hp₁ : IsTaniguchiParam p m k F α a b) (hp₂ : IsTaniguchiParam p m k F α' a' b')
    (t : Fin m)
    (hcond :
      (a = 0 ∧ a' = 0 ∧
        (∃ u : Fˣ, (u : F) ^ (p ^ k - 1) = α ^ (p ^ t.val) / α') ∧
        (∃ w : Fˣ, (w : F) ^ (p ^ k + 1) = b ^ (p ^ t.val) / b')) ∨
      (a = 1 ∧ a' = 1 ∧
        (∃ u : Fˣ, (u : F) ^ (p ^ k - 1) = α ^ (p ^ t.val) / α') ∧
        b' = b ^ (p ^ t.val))) :
    ∃ γ : NonAssocRing.Isotopy (ZMod p) (TaniguchiMul F p k α a b)
      (TaniguchiMul F p k α' a' b'),
      HasSameDegreeMonomialSubfns (p := p) (m := m) F (conjByToProd γ.left.toLinearMap) ∧
      HasSameDegreeMonomialSubfns (p := p) (m := m) F (conjByToProd γ.right.toLinearMap) := by
  have hm : 0 < m := hp₁.pos_m
  have hα : α ≠ 0 := hp₁.alpha_ne_zero
  have hα' : α' ≠ 0 := hp₂.alpha_ne_zero
  have hb : b ≠ 0 := hp₁.b_ne_zero
  have hb' : b' ≠ 0 := hp₂.b_ne_zero
  have hq_ge1 : 1 ≤ p ^ k := Nat.one_le_pow k p (Fact.out : Nat.Prime p).pos
  have hpow_sub : ∀ z : F, z ≠ 0 → z ^ (p ^ k - 1) * z = z ^ (p ^ k) := fun z _ ↦ by
    rw [← pow_succ, Nat.sub_add_cancel hq_ge1]
  have hpow_sub_sq : ∀ z : F, z ≠ 0 → z ^ (p ^ (2 * k) - 1) * z = z ^ (p ^ (2 * k)) := fun z _ ↦ by
    have h1 : 1 ≤ p ^ (2 * k) := Nat.one_le_pow (2 * k) p (Fact.out : Nat.Prime p).pos
    rw [← pow_succ, Nat.sub_add_cancel h1]
  let B := α ^ (p ^ t.val)
  let C := b ^ (p ^ t.val)
  have hB : B ≠ 0 := pow_ne_zero _ hα
  have ha_pow : a ^ (p ^ t.val) = a := by
    rcases hcond with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact zero_pow (pow_ne_zero _ (Fact.out : Nat.Prime p).ne_zero)
    · exact one_pow _
  obtain ⟨u, D₂, hu, hD₂, hD₂_rel, ha_eq_l3⟩ :
      ∃ (u : Fˣ) (D₂ : F), (u : F) ^ (p ^ k - 1) = B / α' ∧ D₂ ≠ 0 ∧
        (D₂ * (α' / B)) ^ (p ^ k + 1) = C / b' ∧
        (a * (u : F) ^ (p ^ (2 * k)) = a' * (D₂ * (u : F)) ^ (p ^ k) ∧
         a * α ^ (p ^ (k + t.val)) * (u : F) ^ (p ^ (2 * k)) =
           a' * α' ^ (p ^ k) * (u : F) ^ (p ^ (2 * k)) * D₂ ^ (p ^ k)) := by
    rcases hcond with ⟨rfl, rfl, ⟨u, hu⟩, ⟨w, hw⟩⟩ | ⟨rfl, rfl, ⟨u, hu⟩, hb'_eq⟩
    · refine ⟨u, (w : F) * (B / α'), hu,
        mul_ne_zero w.ne_zero (div_ne_zero hB hα'), ?_, by simp⟩
      have h1 : (w : F) * (B / α') * (α' / B) = (w : F) := by
        rw [mul_assoc, div_mul_div_cancel₀ hα', div_self hB, mul_one]
      rw [h1, hw]
    · refine ⟨u, B / α', hu, div_ne_zero hB hα', ?_, ?_⟩
      · rw [div_mul_div_cancel₀ hα', div_self hB, one_pow, hb'_eq, div_self (pow_ne_zero _ hb)]
      · simp only [one_mul]
        have hfac : p ^ (2 * k) = p ^ k + (p ^ k - 1) * p ^ k := by
          have h2k : p ^ (2 * k) = p ^ k * p ^ k := by rw [two_mul, pow_add]
          have h1 : 1 + (p ^ k - 1) = p ^ k := by omega
          calc
            p ^ (2 * k) = p ^ k * (1 + (p ^ k - 1)) := by rw [h2k, h1]
            _ = p ^ k + (p ^ k - 1) * p ^ k := by ring
        have hu2k : (u : F) ^ (p ^ (2 * k)) = (u : F) ^ (p ^ k) * (B / α') ^ (p ^ k) := by
          rw [hfac, pow_add, pow_mul, hu]
        constructor
        · rw [hu2k, mul_pow]
          field_simp [hα']
        · have hB_pow : α ^ (p ^ (k + t.val)) = B ^ (p ^ k) := by
            dsimp [B]; rw [← pow_mul, mul_comm (p ^ t.val), ← pow_add]
          rw [hB_pow]
          field_simp [hα']
          rw [← mul_pow, mul_div_cancel₀ _ hα']
  let a₂ : F := 1
  let a₃ : F := (u : F) ^ (p ^ (2 * k))
  let d₂ : F := D₂
  let d₃ : F := D₂ * (u : F)
  let a₁ : F := a₂ ^ (p ^ k) * a₃
  let d₁ : F := a₂ * d₃ ^ (p ^ (2 * k))
  have ha₂ : a₂ ≠ 0 := one_ne_zero
  have ha₃ : a₃ ≠ 0 := pow_ne_zero _ u.ne_zero
  have hd₂ : d₂ ≠ 0 := hD₂
  have hd₃ : d₃ ≠ 0 := mul_ne_zero hD₂ u.ne_zero
  have ha₁ : a₁ ≠ 0 := mul_ne_zero (pow_ne_zero _ ha₂) ha₃
  have hd₁ : d₁ ≠ 0 := mul_ne_zero ha₂ (pow_ne_zero _ hd₃)
  have huB : (u : F) * B = (u : F) ^ (p ^ k) * α' := by
    have h1 : (u : F) * (B / α') = (u : F) ^ (p ^ k) := by
      rw [← hu, mul_comm, hpow_sub (u : F) u.ne_zero]
    calc
      (u : F) * B = ((u : F) * (B / α')) * α' := by
        rw [mul_assoc, div_mul_cancel₀ _ hα']
      _ = (u : F) ^ (p ^ k) * α' := by rw [h1]
  have hr1 : a₁ * b ^ (p ^ t.val) = b' * d₂ ^ (p ^ k) * d₃ := by
    have hfac : p ^ (2 * k) - 1 = (p ^ k - 1) * (p ^ k + 1) := by
      have h2k : (p ^ (2 * k) : ℤ) = (p ^ k : ℤ) * (p ^ k : ℤ) := by
        exact_mod_cast (show p ^ (2 * k) = p ^ k * p ^ k by rw [two_mul, pow_add])
      zify [hq_ge1, show 1 ≤ p ^ (2 * k) from
        Nat.one_le_pow (2 * k) p (Fact.out : Nat.Prime p).pos]
      rw [h2k]; ring
    have hu2k : (u : F) ^ (p ^ (2 * k)) = (B / α') ^ (p ^ k + 1) * (u : F) := by
      rw [← hpow_sub_sq (u : F) u.ne_zero, hfac, pow_mul, hu]
    have hinv : (B / α') ^ (p ^ k + 1) * (α' / B) ^ (p ^ k + 1) = 1 := by
      rw [← mul_pow, div_mul_div_cancel₀ hα', div_self hB, one_pow]
    have hD_mul : D₂ ^ (p ^ k + 1) * b' = (B / α') ^ (p ^ k + 1) * C := by
      have h1 : (D₂ * (α' / B)) ^ (p ^ k + 1) * b' = C := by
        rw [hD₂_rel, div_mul_cancel₀ _ hb']
      calc
        D₂ ^ (p ^ k + 1) * b'
          = (B / α') ^ (p ^ k + 1) * ((D₂ * (α' / B)) ^ (p ^ k + 1) * b') := by
            rw [mul_pow]; linear_combination (D₂ ^ (p ^ k + 1) * b') * hinv.symm
        _ = (B / α') ^ (p ^ k + 1) * C := by rw [h1]
    dsimp [a₁, a₂, a₃, d₂, d₃]
    rw [one_pow, one_mul, hu2k]
    calc
      (B / α') ^ (p ^ k + 1) * ↑u * b ^ p ^ t.val
        = ↑u * ((B / α') ^ (p ^ k + 1) * C) := by dsimp [C]; ring
      _ = ↑u * (D₂ ^ (p ^ k + 1) * b') := by rw [hD_mul]
      _ = b' * D₂ ^ (p ^ k) * (D₂ * ↑u) := by rw [pow_succ D₂]; ring
  refine ⟨taniguchi_isotopy_of_eight_eqs hp₁ a₁ d₁ a₂ d₂ a₃ d₃ ha₁ hd₁ ha₂ hd₂ ha₃ hd₃ t
    rfl ?_ ?_ ?_ hr1 ?_ rfl ?_, ?_, ?_⟩
  · have hB2k : α ^ (p ^ (2 * k + t.val)) = B ^ (p ^ (2 * k)) := by
      dsimp [B]; rw [← pow_mul, mul_comm (p ^ t.val), ← pow_add]
    dsimp [a₁, a₂, a₃]
    rw [one_pow, one_mul, mul_one, hB2k, ← mul_pow, huB, mul_pow, ← pow_mul,
      mul_comm (p ^ k) (p ^ (2 * k)), pow_mul, mul_comm]
  · dsimp [a₁, a₂, a₃, d₃]
    rw [one_pow, one_mul, mul_one, ha_pow, mul_comm _ a]
    exact ha_eq_l3.1
  · dsimp [a₁, a₂, a₃, d₂]
    rw [one_pow, one_mul, ha_pow]
    convert ha_eq_l3.2 using 1
    ring
  · rw [hr1]
    dsimp [d₂, d₃, B]
    rw [mul_pow, ← hpow_sub (u : F) u.ne_zero, hu]
    have hα_cancel : α' * (B / α') = B := mul_div_cancel₀ _ hα'
    calc
      b' * D₂ ^ p ^ k * (D₂ * ↑u) * B
        = b' * D₂ ^ p ^ k * D₂ * ↑u * (α' * (B / α')) := by rw [hα_cancel]; ring
      _ = b' * α' * D₂ * (D₂ ^ p ^ k * (B / α' * ↑u)) := by ring
  · dsimp [d₁, a₂, a₃, d₂, d₃]
    rw [one_mul, mul_pow, mul_comm]
  · refine ⟨a₂, 0, 0, d₂, t, ?_⟩
    dsimp [taniguchi_isotopy_of_eight_eqs]
    rw [conjByToProd_diagMonomialTaniguchiEquiv]
    ext
    all_goals simp [blockLinearMap_apply, monomialLinearMap_apply]
  · refine ⟨a₃, 0, 0, d₃, t, ?_⟩
    dsimp [taniguchi_isotopy_of_eight_eqs]
    rw [conjByToProd_diagMonomialTaniguchiEquiv]
    ext
    all_goals simp [blockLinearMap_apply, monomialLinearMap_apply]

/-- Complete diagonal monomial isotopism criterion of `Proposition prop:2`. -/
theorem taniguchi_diagonal_isotopy_iff {p m k₁ k₂ : ℕ} [Fact (Nat.Prime p)] {F : Type*}
    [Field F] [Fintype F] [CharP F p] [Algebra (ZMod p) F] {α a b α' a' b' : F}
    (hp₁ : IsTaniguchiParam p m k₁ F α a b) (hp₂ : IsTaniguchiParam p m k₂ F α' a' b')
    (hk₁ : 2 * k₁ < m) (hk₂ : 2 * k₂ ≤ m)
    (ha : a = 0 ∨ a = 1) (ha' : a' = 0 ∨ a' = 1) :
    (∃ γ : NonAssocRing.Isotopy (ZMod p) (TaniguchiMul F p k₁ α a b)
        (TaniguchiMul F p k₂ α' a' b'),
        HasSameDegreeMonomialSubfns (p := p) (m := m) F (conjByToProd γ.left.toLinearMap) ∧
        HasSameDegreeMonomialSubfns (p := p) (m := m) F (conjByToProd γ.right.toLinearMap)) ↔
      (k₁ = k₂ ∧ ∃ t : Fin m,
        (a = 0 ∧ a' = 0 ∧
          (∃ u : Fˣ, (u : F) ^ (p ^ k₁ - 1) = α ^ (p ^ t.val) / α') ∧
          (∃ w : Fˣ, (w : F) ^ (p ^ k₁ + 1) = b ^ (p ^ t.val) / b')) ∨
        (a = 1 ∧ a' = 1 ∧
          (∃ u : Fˣ, (u : F) ^ (p ^ k₁ - 1) = α ^ (p ^ t.val) / α') ∧
          b' = b ^ (p ^ t.val))) := by
  constructor
  · rintro ⟨γ, hL, hM⟩
    exact taniguchi_diagonal_isotopy_imp hp₁ hp₂ hk₁ hk₂ ha ha' γ hL hM
  · rintro ⟨rfl, t, hcond⟩
    exact taniguchi_diagonal_isotopy_of_params hp₁ hp₂ t hcond

end DiagonalIsotopy

end Papers.arxiv_2207_13497
