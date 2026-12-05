module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolay Kolomeec, Denis Bykov, "On the
   image of an affine subspace under the inverse function within a finite field",
   arXiv:2206.14980 (v1), https://arxiv.org/abs/2206.14980. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_14980.ScalarInversion

import Mathlib.Tactic.LinearCombination
import TauCeti.FieldTheory.Finite.EulerCriterion

/-!
# Composite-Degree Subspace Images Under Scalar Inversion (`arXiv:2206.14980v1`)

This module formalizes the concluding observation of Section 3 (`main.tex:452`) of
Nikolay Kolomeec and Denis Bykov, *On the image of an affine subspace under the inverse function
within a finite field* (`arXiv:2206.14980v1`) and resolves its Case-1 erratum:

1. **Affine images of subfield cosets (`image_sigmaScalar_frobeniusPow`,
   `image_sigmaScalar_smulSet_frobeniusPow_of_eq_sq`)**:
   when $\alpha = q^2$ ($q \neq 0$) or when $p = 2$, $L = q \mathbb{F}_{p^k}$ maps under
   $\sigma_{\alpha, b}$ to $b +ᵥ L$, giving nontrivial proper $L$ whenever $n > 1$ is composite
   (`exists_submodule_image_sigmaScalar_vaddSet_of_eq_sq`,
   `exists_submodule_image_sigmaScalar_vaddSet_char_two`).
2. **Sharp composite-degree criterion and Case-1 erratum (`main.tex:452`)**:
   while $\sigma_{\alpha, b}(u +ᵥ \bot) = \sigma_{\alpha, b}(u) +ᵥ \bot$ holds trivially for all
   $n$ (`image_sigmaScalar_bot`), a nontrivial proper linear subspace $L \neq \bot, \top$ satisfies
   $\sigma_{\alpha, b}(u +ᵥ L) = v +ᵥ L$ for some $u, v \in F$ if and only if $p = 2$, or $\alpha$
   is a square in $F$, or $n$ is not a power of $2$
   (`exists_submodule_image_sigmaScalar_vaddSet_iff_of_composite`). When $p$ is odd, $n = 2^m$
   ($m \ge 2$), and $\alpha$ is a non-square, no such nontrivial proper $L$ exists
   (`sigmaScalar_composite_counterexample_galoisField_three_four` on `GaloisField 3 4`).

## Main declarations

* `Papers.arxiv_2206_14980.image_sigmaScalar_frobeniusPow`,
  `Papers.arxiv_2206_14980.image_sigmaScalar_smulSet_frobeniusPow_of_eq_sq`: explicit images of
  $\mathbb{F}_{p^k}$ and $q \mathbb{F}_{p^k}$ under $\sigma_{\alpha, b}$.
* `Papers.arxiv_2206_14980.exists_submodule_image_sigmaScalar_vaddSet_of_eq_sq`,
  `Papers.arxiv_2206_14980.exists_submodule_image_sigmaScalar_vaddSet_char_two`: sufficient
  existence results when $\alpha$ is a square or $p = 2$.
* `Papers.arxiv_2206_14980.image_sigmaScalar_bot`: trivial $L = \bot$ case.
* `Papers.arxiv_2206_14980.exists_submodule_image_sigmaScalar_vaddSet_iff_of_composite`: sharp
  composite-degree criterion for nontrivial proper $L \neq \bot, \top$.
* `Papers.arxiv_2206_14980.sigmaScalar_composite_counterexample_galoisField_three_four`: Case-1
  counterexample on `GaloisField 3 4`.

## Source correspondence

* `main.tex` (`arXiv:2206.14980v1`, Section 3, line 452):
  all declarations in this module.

## Formalization Notes

* `main.tex:452` (Case-1 erratum): claims that whenever $n$ is not prime there exists a linear
  subspace $L \neq \mathbb{F}_{p^n}$ with $\sigma_{\alpha, b}(u + L) = v + L$. For $L = \bot$
  this holds trivially for all $n$ (`image_sigmaScalar_bot`), while for nontrivial proper
  subspaces $L \neq \bot, \top$ it fails when $p \neq 2$, $n = 2^m$ ($m \ge 2$), and $\alpha$ is a
  non-square (`sigmaScalar_composite_counterexample_galoisField_three_four`).
  See `README.md#formalization-notes`.
-/

public section

open scoped Pointwise

namespace Papers.arxiv_2206_14980

/-! ### Composite-Degree Criterion (`main.tex:452`) and Case-1 Counterexample -/

section Helpers

private def mulLeftLinearEquiv' (p : ℕ) [Fact p.Prime] {F : Type*} [Field F] [Algebra (ZMod p) F]
    {α : F} (hα : α ≠ 0) : F ≃ₗ[ZMod p] F where
  toLinearMap := LinearMap.mulLeft (ZMod p) α
  invFun y := α⁻¹ * y
  left_inv x := inv_mul_cancel_left₀ hα x
  right_inv y := mul_inv_cancel_left₀ hα y

private lemma geom_sum_mul_nat (x r : ℕ) (hx : 1 ≤ x) :
    (∑ j ∈ Finset.range r, x ^ j) * (x - 1) = x ^ r - 1 := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hx_pos : 0 < x := by omega
    have hx_pow : 1 ≤ x ^ r := Nat.one_le_pow r x hx_pos
    have hx_pow_succ : 1 ≤ x ^ (r + 1) := Nat.one_le_pow (r + 1) x hx_pos
    rw [Finset.sum_range_succ, add_mul, ih]
    zify [hx, hx_pow, hx_pow_succ]
    rw [pow_succ]
    ring

private lemma exists_odd_prime_dvd_of_not_pow_two :
    ∀ n : ℕ, 1 < n → (¬ ∃ m : ℕ, n = 2 ^ m) → ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ∣ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn hnot2
    by_cases hr2 : n.minFac = 2
    · have h2dvd : 2 ∣ n := hr2 ▸ Nat.minFac_dvd n
      rcases h2dvd with ⟨k, hk⟩
      have hk_gt1 : 1 < k := by
        by_contra hle
        rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
        · omega
        · exact hnot2 ⟨1, by omega⟩
      have hk_not2 : ¬ ∃ m : ℕ, k = 2 ^ m := by
        rintro ⟨m, rfl⟩
        exact hnot2 ⟨m + 1, by rw [hk, pow_succ']⟩
      rcases ih k (by omega) hk_gt1 hk_not2 with ⟨r, hrp, hr2', hrk⟩
      exact ⟨r, hrp, hr2', dvd_trans hrk ⟨2, by rw [hk, mul_comm]⟩⟩
    · exact ⟨n.minFac, Nat.minFac_prime (by omega), hr2, Nat.minFac_dvd n⟩

private lemma exists_nonSquare_of_ne_two {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {E : Type*} [Field E]
    [Finite E] [Algebra (ZMod p) E] :
    ∃ c : E, c ≠ 0 ∧ ¬ IsSquare c := by
  have h1ne : (1 : E) ≠ -1 := by
    intro h
    have h2 : (2 : E) = 0 := by linear_combination h
    have h2z : ((2 : ℕ) : ZMod p) = 0 :=
      (algebraMap (ZMod p) E).injective (by rw [map_natCast, Nat.cast_two, h2, map_zero])
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2z
    have hp_ge : 2 ≤ p := (Fact.out : p.Prime).two_le
    have hp_le : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  have hnot_inj : ¬ Function.Injective (fun x : E ↦ x ^ 2) := by
    intro hinj
    exact h1ne (hinj (by simp))
  have hnot_surj : ¬ Function.Surjective (fun x : E ↦ x ^ 2) :=
    fun hsurj ↦ hnot_inj ((Finite.injective_iff_surjective).mpr hsurj)
  dsimp only [Function.Surjective] at hnot_surj
  push Not at hnot_surj
  rcases hnot_surj with ⟨c, hc⟩
  have hnsq : ¬ IsSquare c := by
    rw [isSquare_iff_exists_sq]
    rintro ⟨y, hy⟩
    exact hc y (by simpa [sq] using hy.symm)
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hnsq ⟨0, by simp⟩
  exact ⟨c, hc0, hnsq⟩

private lemma two_mul_natCard_sub_one_dvd_of_even_quot (p k r : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    (hk : 0 < k) (heven : Even r) :
    2 * (p ^ k - 1) ∣ p ^ (k * r) - 1 := by
  have hp_odd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp
  have hp1 : (p : ZMod 2) = 1 := by
    rcases hp_odd with ⟨t, ht⟩
    rw [ht, Nat.cast_add, Nat.cast_mul, Nat.cast_two, show (2 : ZMod 2) = 0 by rfl,
      zero_mul, zero_add, Nat.cast_one]
  have hpk_ge : 3 ≤ p ^ k := by
    have hp_ge : 3 ≤ p := by
      have h2 : 2 ≤ p := (Fact.out : p.Prime).two_le
      omega
    calc
      3 ≤ p ^ 1 := by simpa using hp_ge
      _ ≤ p ^ k := Nat.pow_le_pow_right (by omega) hk
  have hgeom : (∑ j ∈ Finset.range r, (p ^ k) ^ j) * (p ^ k - 1) = (p ^ k) ^ r - 1 :=
    geom_sum_mul_nat (p ^ k) r (by omega)
  have heven_sum : 2 ∣ ∑ j ∈ Finset.range r, (p ^ k) ^ j := by
    rcases heven with ⟨s, hs⟩
    have hsum_odd : ∀ j ∈ Finset.range r, (((p ^ k) ^ j : ℕ) : ZMod 2) = 1 := fun j _ ↦ by
      push_cast
      rw [hp1, one_pow, one_pow]
    have hz : ((∑ j ∈ Finset.range r, (p ^ k) ^ j : ℕ) : ZMod 2) = 0 := by
      rw [Nat.cast_sum, Finset.sum_congr rfl hsum_odd, Finset.sum_const, Finset.card_range,
        nsmul_one, hs, Nat.cast_add, ← two_mul, show (2 : ZMod 2) = 0 by rfl, zero_mul]
    exact (ZMod.natCast_eq_zero_iff _ 2).mp hz
  rcases heven_sum with ⟨t, ht⟩
  refine ⟨t, ?_⟩
  rw [pow_mul, ← hgeom, ht]
  ring

end Helpers

section CompositeDegree

variable {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Algebra (ZMod p) F]

/-- For every divisor $k$ of $[F : \mathbb{F}_p]$, $\sigma_{\alpha, b}$ maps $\mathbb{F}_{p^k}$
to the affine subspace $b +ᵥ \alpha \cdot \mathbb{F}_{p^k}$. -/
theorem image_sigmaScalar_frobeniusPow (α b : F) (k : ℕ) :
    sigmaScalar α b '' (IntermediateField.frobeniusPow (ZMod p) F k : Set F) =
      b +ᵥ (α • (IntermediateField.frobeniusPow (ZMod p) F k : Set F)) := by
  rw [sigmaScalar_eq_sigmaAffine, image_sigmaAffine, image_sigmaInv_intermediateField]
  rfl

/-- Whenever $\alpha = q^2$ ($q \neq 0$), the linear subspace $L = q \cdot \mathbb{F}_{p^k}$
satisfies $\sigma_{\alpha, b}(0 +ᵥ L) = b +ᵥ L$. -/
theorem image_sigmaScalar_smulSet_frobeniusPow_of_eq_sq {α b q : F} (hq : q ≠ 0)
    (hα : α = q ^ 2) (k : ℕ) :
    sigmaScalar α b ''
        ((0 : F) +ᵥ (q • (IntermediateField.frobeniusPow (ZMod p) F k : Set F))) =
      b +ᵥ (q • (IntermediateField.frobeniusPow (ZMod p) F k : Set F)) := by
  rw [zero_vadd, sigmaScalar_eq_sigmaAffine, image_sigmaAffine, image_sigmaInv_smul_set,
    image_sigmaInv_intermediateField]
  have himg : (fun x ↦ α * x) '' (q⁻¹ • (IntermediateField.frobeniusPow (ZMod p) F k : Set F)) =
      α • (q⁻¹ • (IntermediateField.frobeniusPow (ZMod p) F k : Set F)) := rfl
  rw [himg, smul_smul, hα, sq, mul_assoc, mul_inv_cancel₀ hq, mul_one]

/-- When $n = [F : \mathbb{F}_p] > 1$ is composite and $\alpha = q^2 \in F^\times$ is a square,
there exists a nontrivial proper submodule $L$ ($2 < |L| < |F|$) with
$\sigma_{\alpha, b}(0 +ᵥ L) = b +ᵥ L$. -/
theorem exists_submodule_image_sigmaScalar_vaddSet_of_eq_sq [Finite F]
    (hn : 1 < Module.finrank (ZMod p) F) (hnot_prime : ¬ (Module.finrank (ZMod p) F).Prime)
    {q : F} (hq : q ≠ 0) (b : F) :
    ∃ (L : Submodule (ZMod p) F) (u v : F),
      2 < Nat.card L ∧
        Nat.card L < Nat.card F ∧
        sigmaScalar (q ^ 2) b '' (u +ᵥ (L : Set F)) = v +ᵥ (L : Set F) := by
  set n := Module.finrank (ZMod p) F
  set k := n.minFac
  have hkd : k ∣ n := Nat.minFac_dvd n
  have hk_prime : k.Prime := Nat.minFac_prime (by omega)
  have hk_gt1 : 1 < k := hk_prime.one_lt
  have hk_lt : k < n :=
    lt_of_le_of_ne (Nat.minFac_le (by omega)) fun heq ↦ hnot_prime (heq ▸ hk_prime)
  set E := IntermediateField.frobeniusPow (ZMod p) F k
  set L : Submodule (ZMod p) F := E.toSubmodule.map (LinearMap.mulLeft (ZMod p) q)
  have hLcoe : (L : Set F) = q • (E : Set F) := coe_map_mulLeft q E.toSubmodule
  have hcardL : Nat.card L = p ^ k := by
    change Nat.card ↥(L : Set F) = p ^ k
    rw [hLcoe, natCard_smul_set_of_ne_zero hq]
    have hsub : Nat.card (E : Set F) = Nat.card ↥E := rfl
    rw [hsub, IntermediateField.natCard_frobeniusPow_of_dvd hkd, Nat.card_zmod]
  have hcardF : Nat.card F = p ^ n := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p) (V := F), Nat.card_zmod]
  have hp_ge2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hgt2 : 2 < p ^ k := by
    calc
      2 ≤ p ^ 1 := by simpa using hp_ge2
      _ < p ^ k := Nat.pow_lt_pow_right (by omega) hk_gt1
  have hltF : p ^ k < p ^ n := Nat.pow_lt_pow_right (by omega) hk_lt
  refine ⟨L, 0, b, by omega, by omega, ?_⟩
  rw [hLcoe]
  exact image_sigmaScalar_smulSet_frobeniusPow_of_eq_sq hq rfl k

/-- In characteristic $p = 2$, when $n = [K : \mathbb{F}_2] > 1$ is composite, for every
$\alpha \in K^\times$ and $b \in K$ there exists a nontrivial proper submodule $L$
($2 < |L| < |K|$) with $\sigma_{\alpha, b}(u +ᵥ L) = v +ᵥ L$. -/
theorem exists_submodule_image_sigmaScalar_vaddSet_char_two {K : Type*} [Field K] [Finite K]
    [Algebra (ZMod 2) K] (hn : 1 < Module.finrank (ZMod 2) K)
    (hnot_prime : ¬ (Module.finrank (ZMod 2) K).Prime) {α : K} (hα : α ≠ 0) (b : K) :
    ∃ (L : Submodule (ZMod 2) K) (u v : K),
      2 < Nat.card L ∧
        Nat.card L < Nat.card K ∧
        sigmaScalar α b '' (u +ᵥ (L : Set K)) = v +ᵥ (L : Set K) := by
  have h2zero : (2 : K) = 0 := by
    rw [← Nat.cast_two, ← map_natCast (algebraMap (ZMod 2) K), ZMod.natCast_self, map_zero]
  have hsq_inj : Function.Injective (fun x : K ↦ x ^ 2) := fun x y hxy ↦ by
    dsimp only at hxy
    have hsub : (x - y) ^ 2 = 0 := by
      calc
        (x - y) ^ 2 = (x ^ 2 - y ^ 2) + (2 : K) * (y ^ 2 - x * y) := by ring
        _ = 0 := by rw [hxy, sub_self, h2zero, zero_mul, add_zero]
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsub)
  rcases Finite.surjective_of_injective hsq_inj α with ⟨q, rfl⟩
  have hq0 : q ≠ 0 := by
    rintro rfl
    exact hα (zero_pow (by decide : 2 ≠ 0))
  exact exists_submodule_image_sigmaScalar_vaddSet_of_eq_sq hn hnot_prime hq0 b

/-- For the trivial submodule $L = \bot$, $\sigma_{\alpha, b}(u +ᵥ L) = \sigma_{\alpha, b}(u) +ᵥ L$
always holds regardless of $p$, $n$, $\alpha$, or $b$. -/
theorem image_sigmaScalar_bot (α b u : F) :
    sigmaScalar α b '' (u +ᵥ ((⊥ : Submodule (ZMod p) F) : Set F)) =
      sigmaScalar α b u +ᵥ ((⊥ : Submodule (ZMod p) F) : Set F) := by
  have hbot : ((⊥ : Submodule (ZMod p) F) : Set F) = {0} := by simp
  rw [hbot]
  ext y
  simp [vadd_eq_add]

/-- **Section 3 (`main.tex:452`, sharp composite-degree criterion)**: when
$n = [F : \mathbb{F}_p] > 1$ is composite and $\alpha \in F^\times$, $b \in F$, there exists a
nontrivial proper linear subspace $L \neq \bot, \top$ and $u, v \in F$ with
$\sigma_{\alpha, b}(u +ᵥ L) = v +ᵥ L$ if and only if $p = 2$, or $\alpha$ is a square in $F$,
or $n$ is not a power of $2$. -/
theorem exists_submodule_image_sigmaScalar_vaddSet_iff_of_composite [Finite F]
    (hn : 1 < Module.finrank (ZMod p) F) (hnot_prime : ¬ (Module.finrank (ZMod p) F).Prime)
    {α : F} (hα : α ≠ 0) (b : F) :
    (∃ (L : Submodule (ZMod p) F) (u v : F),
        L ≠ ⊥ ∧ L ≠ ⊤ ∧ sigmaScalar α b '' (u +ᵥ (L : Set F)) = v +ᵥ (L : Set F)) ↔
      p = 2 ∨ IsSquare α ∨ ¬ ∃ m : ℕ, Module.finrank (ZMod p) F = 2 ^ m := by
  set n := Module.finrank (ZMod p) F
  have hdiv2 : ∀ x : ℕ, (2 * x) / 2 = x := fun x ↦ by omega
  refine ⟨fun ⟨L, u, v, hLbot, hLtop, himg⟩ ↦ ?_, ?_⟩
  · by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hp2, hnsq, ⟨m, hm⟩⟩
    have hp3 : 3 ≤ p := by
      have h2 : 2 ≤ p := (Fact.out : p.Prime).two_le
      omega
    have hdimL : 0 < Module.finrank (ZMod p) L := by
      by_contra h0
      have hfin0 : Module.finrank (ZMod p) L = 0 := Nat.eq_zero_of_not_pos h0
      exact hLbot ((Submodule.finrank_eq_zero.mp hfin0))
    have hcardL : 2 < Nat.card L := by
      rw [Module.natCard_eq_pow_finrank (K := ZMod p) (V := L), Nat.card_zmod]
      calc
        2 < 3 := by decide
        _ ≤ p ^ 1 := by simpa using hp3
        _ ≤ p ^ Module.finrank (ZMod p) L := Nat.pow_le_pow_right (by omega) hdimL
    let U : AffineSubspace (ZMod p) F := AffineSubspace.mk' u L
    have hUcoe : (U : Set F) = u +ᵥ (L : Set F) := coe_mk'_eq_vaddSet u L
    have huU : u ∈ (U : Set F) := by
      rw [hUcoe, Set.mem_vadd_set]
      exact ⟨0, L.zero_mem, by simp⟩
    have hcardU : 2 < Nat.card U := by
      rw [AffineSubspace.natCard_eq_natCard_direction ⟨u, huU⟩]
      simpa [U] using hcardL
    have hsigmaU : ∃ V : AffineSubspace (ZMod p) F, (V : Set F) = sigmaInv '' (U : Set F) := by
      have himg' : sigmaScalar α b '' (U : Set F) = v +ᵥ (L : Set F) := by rw [hUcoe, himg]
      have hV' : ∃ V : AffineSubspace (ZMod p) F,
          (V : Set F) = b +ᵥ (mulLeftLinearEquiv' p hα '' (sigmaInv '' (U : Set F))) := by
        refine ⟨AffineSubspace.mk' v L, ?_⟩
        rw [coe_mk'_eq_vaddSet, ← himg', sigmaScalar_eq_sigmaAffine, image_sigmaAffine]
        rfl
      exact (exists_affineSubspace_image_linearEquiv_iff (mulLeftLinearEquiv' p hα) _).mp
        ((exists_affineSubspace_vaddSet_iff b _).mp hV')
    have h0U : (0 : F) ∈ U := zero_mem_of_affine_image_sigmaInv hcardU hsigmaU
    have hUeqL : (U : Set F) = (L : Set F) := by
      rw [coe_affineSubspace_eq_vaddSet h0U, zero_vadd, AffineSubspace.direction_mk']
    rcases (th_stableSubspaces U hcardU).mp hsigmaU with ⟨k, hkd, q, hq0, hUq⟩
    set E := IntermediateField.frobeniusPow (ZMod p) F k
    have hk_pos : 0 < k := Nat.pos_of_dvd_of_pos hkd (by omega)
    have hk_lt : k < n := by
      by_contra hle
      have hkn : k = n := Nat.le_antisymm (Nat.le_of_dvd (by omega) hkd) (not_lt.mp hle)
      have hcardE : Nat.card E = Nat.card F := by
        rw [IntermediateField.natCard_frobeniusPow_of_dvd hkd, hkn,
          Module.natCard_eq_pow_finrank (K := ZMod p) (V := F)]
      have hcardL_eq : Nat.card L = Nat.card F := by
        change Nat.card (L : Set F) = Nat.card F
        rw [← hUeqL, hUq, natCard_smul_set_of_ne_zero hq0]
        exact hcardE
      have hLtop' : L = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        have hLpow : Nat.card L = p ^ Module.finrank (ZMod p) L := by
          rw [Module.natCard_eq_pow_finrank (K := ZMod p) (V := L), Nat.card_zmod]
        have hFpow : Nat.card F = p ^ Module.finrank (ZMod p) F := by
          rw [Module.natCard_eq_pow_finrank (K := ZMod p) (V := F), Nat.card_zmod]
        have hpow : p ^ Module.finrank (ZMod p) L = p ^ Module.finrank (ZMod p) F := by
          rw [← hLpow, ← hFpow, hcardL_eq]
        exact Nat.pow_right_injective (Fact.out : p.Prime).two_le hpow
      exact hLtop hLtop'
    have hkd2 : k ∣ 2 ^ m := hm ▸ (hkd : k ∣ n)
    rcases (Nat.dvd_prime_pow Nat.prime_two).mp hkd2 with ⟨j, hjm, rfl⟩
    have hj_lt : j < m := lt_of_le_of_ne hjm fun heq ↦ by
      rw [heq, ← hm] at hk_lt
      exact lt_irrefl _ hk_lt
    rcases Nat.exists_eq_add_of_lt hj_lt with ⟨t, ht⟩
    have hkr : 2 ^ j * (2 ^ (t + 1)) = n := by
      rw [hm, ht, ← pow_add, add_assoc]
    have heven_r : Even (2 ^ (t + 1)) := ⟨2 ^ t, by rw [pow_succ', two_mul]⟩
    have hL_eq : (L : Set F) = q • (E : Set F) := by rw [← hUeqL, hUq]
    have huL_eq : u +ᵥ (L : Set F) = q • (E : Set F) := by rw [← hUcoe, hUq]
    have himg_eq : b +ᵥ ((α * q⁻¹) • (E : Set F)) = v +ᵥ (q • (E : Set F)) := by
      calc
        b +ᵥ ((α * q⁻¹) • (E : Set F))
            = b +ᵥ (α • (q⁻¹ • (E : Set F))) := by rw [smul_smul]
        _ = b +ᵥ ((fun x ↦ α * x) '' (q⁻¹ • (E : Set F))) := rfl
        _ = b +ᵥ ((fun x ↦ α * x) '' (sigmaInv '' (q • (E : Set F)))) := by
          rw [image_sigmaInv_smul_set, image_sigmaInv_intermediateField]
        _ = b +ᵥ ((fun x ↦ α * x) '' (sigmaInv '' (u +ᵥ (L : Set F)))) := by
          rw [huL_eq]
        _ = sigmaScalar α b '' (u +ᵥ (L : Set F)) := by
          rw [sigmaScalar_eq_sigmaAffine, image_sigmaAffine]
        _ = v +ᵥ (q • (E : Set F)) := by rw [himg, hL_eq]
    have hdir_eq : E.toSubmodule.map (LinearMap.mulLeft (ZMod p) (α * q⁻¹)) =
        E.toSubmodule.map (LinearMap.mulLeft (ZMod p) q) := by
      apply submodule_eq_of_vaddSet_eq (w₁ := b) (w₂ := v)
      rwa [coe_map_mulLeft, coe_map_mulLeft]
    have hmem_mul : α * q⁻¹ ∈ q • (E : Set F) := by
      change α * q⁻¹ ∈ q • (E.toSubmodule : Set F)
      rw [← coe_map_mulLeft q E.toSubmodule, ← hdir_eq, coe_map_mulLeft, Set.mem_smul_set]
      exact ⟨1, E.one_mem, by simp⟩
    rcases Set.mem_smul_set.mp hmem_mul with ⟨e, heE, heq⟩
    rw [smul_eq_mul] at heq
    have he_eq : α * (q ^ 2)⁻¹ = e := by
      calc
        α * (q ^ 2)⁻¹ = q⁻¹ * (α * q⁻¹) := by ring
        _ = q⁻¹ * (q * e) := by rw [heq]
        _ = e := inv_mul_cancel_left₀ hq0 e
    have he_pow : e ^ (p ^ (2 ^ j)) = e := by
      simpa [Nat.card_zmod] using IntermediateField.mem_frobeniusPow.mp heE
    have he_pow' : (α * (q ^ 2)⁻¹) ^ (p ^ (2 ^ j)) = α * (q ^ 2)⁻¹ := by
      rw [he_eq, he_pow]
    have hne0 : α * (q ^ 2)⁻¹ ≠ 0 := mul_ne_zero hα (inv_ne_zero (pow_ne_zero 2 hq0))
    have he_sub_one : (α * (q ^ 2)⁻¹) ^ (p ^ (2 ^ j) - 1) = 1 := by
      have hp_pos : 1 ≤ p ^ (2 ^ j) := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
      have hmul : (α * (q ^ 2)⁻¹) ^ (p ^ (2 ^ j) - 1) * (α * (q ^ 2)⁻¹) =
          1 * (α * (q ^ 2)⁻¹) := by
        rw [← pow_succ, Nat.sub_add_cancel hp_pos, he_pow', one_mul]
      exact mul_right_cancel₀ hne0 hmul
    have hdvd_full : 2 * (p ^ (2 ^ j) - 1) ∣ p ^ n - 1 := by
      rw [← hkr]
      exact two_mul_natCard_sub_one_dvd_of_even_quot p (2 ^ j) (2 ^ (t + 1)) hp2
        (pow_pos (by decide) j) heven_r
    have hcardF : Nat.card F = p ^ n := by
      rw [Module.natCard_eq_pow_finrank (K := ZMod p) (V := F), Nat.card_zmod]
    have hdvd_half : (p ^ (2 ^ j) - 1) ∣ (Nat.card F - 1) / 2 := by
      rcases hdvd_full with ⟨s, hs⟩
      refine ⟨s, ?_⟩
      rw [hcardF, hs, mul_assoc, hdiv2]
    have hexp_half : (α * (q ^ 2)⁻¹) ^ ((Nat.card F - 1) / 2) = 1 := by
      rcases hdvd_half with ⟨s, hs⟩
      rw [hs, pow_mul, he_sub_one, one_pow]
    have hodd_F : Odd (Nat.card F) :=
      hcardF ▸ ((Fact.out : p.Prime).odd_of_ne_two hp2).pow
    have h2dvdF : 2 ∣ Nat.card F - 1 := by rcases hodd_F with ⟨s, hs⟩; omega
    rcases (TauCeti.FiniteField.exists_pow_eq_iff_pow_card_sub_one_div_eq_one h2dvdF hne0).mpr
        hexp_half with ⟨y, hy⟩
    refine hnsq ⟨q * y, ?_⟩
    calc
      α = q ^ 2 * (α * (q ^ 2)⁻¹) := by
        rw [mul_comm α, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hq0), one_mul]
      _ = q ^ 2 * y ^ 2 := by rw [hy]
      _ = (q * y) * (q * y) := by ring
  · rintro (rfl | hsq | hnot2)
    · rcases exists_submodule_image_sigmaScalar_vaddSet_char_two hn hnot_prime hα b with
        ⟨L, u, v, hgt2, hltF, himg⟩
      refine ⟨L, u, v, fun hbot ↦ ?_, fun htop ↦ ?_, himg⟩
      · have h1 : Nat.card L = 1 := by rw [hbot]; simp
        omega
      · have heq : Nat.card L = Nat.card F := by rw [htop]; simp
        omega
    · rcases hsq with ⟨q, hq⟩
      have hαeq : α = q ^ 2 := by rw [hq, sq]
      have hq0 : q ≠ 0 := by
        rintro rfl
        exact hα (by simpa using hαeq)
      rcases exists_submodule_image_sigmaScalar_vaddSet_of_eq_sq hn hnot_prime hq0 b with
        ⟨L, u, v, hgt2, hltF, himg⟩
      refine ⟨L, u, v, fun hbot ↦ ?_, fun htop ↦ ?_, hαeq ▸ himg⟩
      · have h1 : Nat.card L = 1 := by rw [hbot]; simp
        omega
      · have heq : Nat.card L = Nat.card F := by rw [htop]; simp
        omega
    · by_cases hp2 : p = 2
      · subst hp2
        rcases exists_submodule_image_sigmaScalar_vaddSet_char_two hn hnot_prime hα b with
          ⟨L, u, v, hgt2, hltF, himg⟩
        refine ⟨L, u, v, fun hbot ↦ ?_, fun htop ↦ ?_, himg⟩
        · have h1 : Nat.card L = 1 := by rw [hbot]; simp
          omega
        · have heq : Nat.card L = Nat.card F := by rw [htop]; simp
          omega
      · by_cases hαsq : IsSquare α
        · rcases hαsq with ⟨q, hq⟩
          have hαeq : α = q ^ 2 := by rw [hq, sq]
          have hq0 : q ≠ 0 := by
            rintro rfl
            exact hα (by simpa using hαeq)
          rcases exists_submodule_image_sigmaScalar_vaddSet_of_eq_sq hn hnot_prime hq0 b with
            ⟨L, u, v, hgt2, hltF, himg⟩
          refine ⟨L, u, v, fun hbot ↦ ?_, fun htop ↦ ?_, hαeq ▸ himg⟩
          · have h1 : Nat.card L = 1 := by rw [hbot]; simp
            omega
          · have heq : Nat.card L = Nat.card F := by rw [htop]; simp
            omega
        · rcases exists_odd_prime_dvd_of_not_pow_two n hn hnot2 with ⟨r, hrp, hr2, hrn⟩
          rcases hrn with ⟨k, hkr⟩
          have hk_pos : 0 < k := by
            by_contra hk0
            have hk_zero : k = 0 := Nat.eq_zero_of_not_pos hk0
            rw [hk_zero, mul_zero] at hkr
            omega
          have hk_lt : k < n := by
            have hr_gt1 : 1 < r := hrp.one_lt
            nlinarith
          have hkd : k ∣ n := ⟨r, by rw [hkr, mul_comm]⟩
          set E := IntermediateField.frobeniusPow (ZMod p) F k
          rcases exists_nonSquare_of_ne_two hp2 (E := E) with ⟨cE, hcE0, hcE_nsq⟩
          have hodd_p : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp2
          have hp1 : (p : ZMod 2) = 1 := by
            rcases hodd_p with ⟨t, ht⟩
            rw [ht, Nat.cast_add, Nat.cast_mul, Nat.cast_two, show (2 : ZMod 2) = 0 by rfl,
              zero_mul, zero_add, Nat.cast_one]
          have hpk_odd : Odd (p ^ k) := hodd_p.pow
          have hcardE : Nat.card E = p ^ k := by
            rw [IntermediateField.natCard_frobeniusPow_of_dvd hkd, Nat.card_zmod]
          have hdivE : Nat.card E / 2 = (p ^ k - 1) / 2 := by
            rcases hpk_odd with ⟨t, ht⟩
            rw [hcardE, ht]
            omega
          have hpow_cE : cE ^ ((p ^ k - 1) / 2) = -1 := by
            rw [← hdivE]
            exact TauCeti.FiniteField.pow_card_div_two_eq_neg_one hcE_nsq
          have hcF_pow : (cE : F) ^ ((p ^ k - 1) / 2) = -1 := by
            have h := congrArg (algebraMap E F) hpow_cE
            simpa using h
          have hcF0 : (cE : F) ≠ 0 := fun h ↦ hcE0 (by exact_mod_cast h)
          have hcardF : Nat.card F = p ^ n := by
            rw [Module.natCard_eq_pow_finrank (K := ZMod p) (V := F), Nat.card_zmod]
          have hodd_F : Odd (Nat.card F) := hcardF ▸ hodd_p.pow
          have hdivF : Nat.card F / 2 = (Nat.card F - 1) / 2 := by
            rcases hodd_F with ⟨s, hs⟩
            omega
          have hpk_ge1 : 1 ≤ p ^ k := Nat.one_le_pow k p (Fact.out : p.Prime).pos
          have hgeom : (∑ j ∈ Finset.range r, (p ^ k) ^ j) * (p ^ k - 1) = (p ^ k) ^ r - 1 :=
            geom_sum_mul_nat (p ^ k) r hpk_ge1
          have h2dvd_pk : 2 ∣ p ^ k - 1 := by rcases hpk_odd with ⟨t, ht⟩; omega
          have hm_odd : Odd (∑ j ∈ Finset.range r, (p ^ k) ^ j) := by
            have hodd_r : Odd r := hrp.odd_of_ne_two hr2
            have hsum_odd : ∀ j ∈ Finset.range r, (((p ^ k) ^ j : ℕ) : ZMod 2) = 1 := fun j _ ↦ by
              push_cast
              rw [hp1, one_pow, one_pow]
            have hz : ((∑ j ∈ Finset.range r, (p ^ k) ^ j : ℕ) : ZMod 2) = 1 := by
              rw [Nat.cast_sum, Finset.sum_congr rfl hsum_odd, Finset.sum_const, Finset.card_range,
                nsmul_one]
              rcases hodd_r with ⟨s, hs⟩
              rw [hs, Nat.cast_add, Nat.cast_mul, Nat.cast_two, show (2 : ZMod 2) = 0 by rfl,
                zero_mul, zero_add, Nat.cast_one]
            have hnot0 : ((∑ j ∈ Finset.range r, (p ^ k) ^ j : ℕ) : ZMod 2) ≠ 0 := by
              rw [hz]
              exact one_ne_zero
            have hnot_even : ¬ 2 ∣ ∑ j ∈ Finset.range r, (p ^ k) ^ j := by
              rwa [← ZMod.natCast_eq_zero_iff]
            exact Nat.not_even_iff_odd.mp (fun h ↦ hnot_even (even_iff_two_dvd.mp h))
          have hexp_F : (Nat.card F - 1) / 2 =
              ((p ^ k - 1) / 2) * ∑ j ∈ Finset.range r, (p ^ k) ^ j := by
            rcases h2dvd_pk with ⟨t, ht⟩
            have h1 : (p ^ k - 1) / 2 = t := by omega
            have h2 : Nat.card F - 1 = 2 * (t * ∑ j ∈ Finset.range r, (p ^ k) ^ j) := by
              rw [hcardF, hkr, mul_comm r k, pow_mul, ← hgeom, ht]
              ring
            rw [h1, h2, hdiv2]
          have hcF_powF : (cE : F) ^ ((Nat.card F - 1) / 2) = -1 := by
            rw [hexp_F, pow_mul, hcF_pow, hm_odd.neg_one_pow]
          have hq_exists : ∃ q : F, q ^ 2 = α * (cE : F)⁻¹ := by
            have h2dvdF : 2 ∣ Nat.card F - 1 := by rcases hodd_F with ⟨s, hs⟩; omega
            rw [TauCeti.FiniteField.exists_pow_eq_iff_pow_card_sub_one_div_eq_one h2dvdF
              (mul_ne_zero hα (inv_ne_zero hcF0))]
            have hα_exp : α ^ ((Nat.card F - 1) / 2) = -1 := by
              rw [← hdivF]
              exact TauCeti.FiniteField.pow_card_div_two_eq_neg_one hαsq
            have hc_inv_exp : ((cE : F)⁻¹) ^ ((Nat.card F - 1) / 2) = -1 := by
              rw [inv_pow, hcF_powF, inv_neg, inv_one]
            rw [mul_pow, hα_exp, hc_inv_exp]
            ring
          rcases hq_exists with ⟨q, hq⟩
          have hq0 : q ≠ 0 := by
            rintro rfl
            rw [zero_pow (by decide : 2 ≠ 0)] at hq
            exact mul_ne_zero hα (inv_ne_zero hcF0) hq.symm
          have hα_eq : α = q ^ 2 * (cE : F) := by
            rw [hq, mul_assoc, inv_mul_cancel₀ hcF0, mul_one]
          set L : Submodule (ZMod p) F := E.toSubmodule.map (LinearMap.mulLeft (ZMod p) q)
          have hLcoe : (L : Set F) = q • (E : Set F) := coe_map_mulLeft q E.toSubmodule
          have hcardL : Nat.card L = p ^ k := by
            change Nat.card ↥(L : Set F) = p ^ k
            rw [hLcoe, natCard_smul_set_of_ne_zero hq0]
            have hsub : Nat.card (E : Set F) = Nat.card ↥E := rfl
            rw [hsub, hcardE]
          have hp_ge2 : 2 ≤ p := (Fact.out : p.Prime).two_le
          have h1L : 1 < Nat.card L := by
            rw [hcardL]
            calc
              1 < p ^ 1 := by rw [pow_one]; omega
              _ ≤ p ^ k := Nat.pow_le_pow_right (by omega) hk_pos
          have hLF : Nat.card L < Nat.card F := by
            rw [hcardL, hcardF]
            exact Nat.pow_lt_pow_right (by omega) hk_lt
          refine ⟨L, 0, b, fun hbot ↦ ?_, fun htop ↦ ?_, ?_⟩
          · have h1 : Nat.card L = 1 := by rw [hbot]; simp
            omega
          · have heq : Nat.card L = Nat.card F := by rw [htop]; simp
            omega
          · rw [hLcoe, zero_vadd, sigmaScalar_eq_sigmaAffine, image_sigmaAffine,
              image_sigmaInv_smul_set, image_sigmaInv_intermediateField]
            have himg' : (fun x ↦ α * x) '' (q⁻¹ • (E : Set F)) = α • (q⁻¹ • (E : Set F)) := rfl
            rw [himg', smul_smul, hα_eq, show q ^ 2 * (cE : F) * q⁻¹ = q * (cE : F) by
              field_simp]
            have hce_smul : (cE : F) • (E : Set F) = (E : Set F) := by
              ext x
              simp only [Set.mem_smul_set, smul_eq_mul, SetLike.mem_coe]
              refine ⟨?_, fun hx ↦ ⟨(cE : F)⁻¹ * x, E.mul_mem (E.inv_mem cE.2) hx,
                by simp [mul_inv_cancel_left₀ hcF0]⟩⟩
              rintro ⟨y, hy, rfl⟩
              exact E.mul_mem cE.2 hy
            rw [← smul_smul, hce_smul]

/-- **Section 3 (`main.tex:452`, Case-1 counterexample)**: over $\mathbb{F}_{3^4}$ (where
$n = 4 > 1$ is composite), choosing any non-square $\alpha \in \mathbb{F}_{3^4}^\times$ and
$b = 1 \neq 0$, there is *no* nontrivial proper linear subspace $L \neq \bot, \top$ and $u, v$ with
$\sigma_{\alpha, b}(u +ᵥ L) = v +ᵥ L$. -/
theorem sigmaScalar_composite_counterexample_galoisField_three_four :
    ∃ (α b : GaloisField 3 4),
      1 < Module.finrank (ZMod 3) (GaloisField 3 4) ∧
        ¬ (Module.finrank (ZMod 3) (GaloisField 3 4)).Prime ∧
        α ≠ 0 ∧
        b ≠ 0 ∧
        ¬ ∃ (L : Submodule (ZMod 3) (GaloisField 3 4)) (u v : GaloisField 3 4),
            L ≠ ⊥ ∧ L ≠ ⊤ ∧
            sigmaScalar α b '' (u +ᵥ (L : Set (GaloisField 3 4))) =
              v +ᵥ (L : Set (GaloisField 3 4)) := by
  have hfin4 : Module.finrank (ZMod 3) (GaloisField 3 4) = 4 :=
    GaloisField.finrank 3 (by decide : 4 ≠ 0)
  have hn : 1 < Module.finrank (ZMod 3) (GaloisField 3 4) := by rw [hfin4]; decide
  have hnot_prime : ¬ (Module.finrank (ZMod 3) (GaloisField 3 4)).Prime := by rw [hfin4]; decide
  rcases exists_nonSquare_of_ne_two (by decide : (3 : ℕ) ≠ 2) (E := GaloisField 3 4) with
    ⟨α, hα0, hα_nsq⟩
  refine ⟨α, 1, hn, hnot_prime, hα0, one_ne_zero, ?_⟩
  rw [exists_submodule_image_sigmaScalar_vaddSet_iff_of_composite hn hnot_prime hα0 1]
  push Not
  refine ⟨by decide, hα_nsq, 2, ?_⟩
  rw [hfin4]
  decide

end CompositeDegree

end Papers.arxiv_2206_14980
