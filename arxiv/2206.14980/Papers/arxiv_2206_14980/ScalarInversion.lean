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

public import Papers.arxiv_2206_14980.InvariantSubspaces

import Mathlib.FieldTheory.Finite.Trace
import Mathlib.Tactic.LinearCombination

/-!
# Scalar-Inversion Permutations Without Proper Invariant Subspaces (`arXiv:2206.14980v1`)

This module formalizes the scalar-inversion criterion (Theorem 4, `main.tex:339-433`) of
Nikolay Kolomeec and Denis Bykov, *On the image of an affine subspace under the inverse function
within a finite field* (`arXiv:2206.14980v1`) on canonical `AffineSubspace (ZMod p) F`,
`Set.MapsTo`, `Algebra.trace`, and `IsSquare` (see `ScalarInversionBounds` for Remark 4 and
`CompositeInversion` for `main.tex:452`):

1. **The scalar-inversion map $\sigma_{\alpha, b}(x) = \alpha \sigma(x) + b$ (`sigmaScalar`)**:
   its affine equivalence to $\sigma$ (`sigmaScalar_eq_sigmaAffine`), bijectivity when
   $\alpha \neq 0$, and the invariant-set subsets
   `setM2 K = {x ∈ properSubfieldCompl 2 K | Algebra.trace (ZMod 2) K x = 1}` and
   `setMp p F = {x ∈ properSubfieldCompl p F | ¬ IsSquare x}`.
2. **Exact criterion for no proper invariant affine subspaces (Theorem 4)**:
   for $\alpha, b \in F^\times$, every nonempty `U : AffineSubspace (ZMod p) F` satisfying
   `Set.MapsTo (sigmaScalar α b) (U : Set F) (U : Set F)` equals `⊤` if and only if
   $\alpha b^{-2} \in M_2$ when $p = 2$ (`th_invAlphaB_two`) and
   $\alpha b^{-2} + 4^{-1} \in M_p$ when $p \neq 2$ (`th_invAlphaB_ne_two`, `th_invAlphaB`).

## Main declarations

* `Papers.arxiv_2206_14980.sigmaScalar`, `Papers.arxiv_2206_14980.setM2`,
  `Papers.arxiv_2206_14980.setMp`: $\sigma_{\alpha, b}$ and the sets $M_2$ and $M_p$.
* `Papers.arxiv_2206_14980.th_invAlphaB_two`, `Papers.arxiv_2206_14980.th_invAlphaB_ne_two`,
  `Papers.arxiv_2206_14980.th_invAlphaB`: Theorem 4 characterizing when $\sigma_{\alpha, b}$
  has no proper invariant affine subspaces.

## Source correspondence

* `main.tex` (`arXiv:2206.14980v1`, Section 3, lines 339–433):
  * Equations (4)–(7) & Theorem 4 (`\label{th:invAlphaB}`, lines 339–433):
    `sigmaScalar`, `setM2`, `setMp`, `mem_setM2_iff_sum_pow`, `mem_setMp_iff_forall_ne_sq`,
    `sigmaScalar_eq_self_iff`, `sigmaScalar_sigmaScalar_eq_self_iff`,
    `th_invAlphaB_two`, `th_invAlphaB_ne_two`, `th_invAlphaB`

## Formalization Notes

* `main.tex:359` (minor proof typo): states $U = b^{-1} K$ instead of $U = b K$ when $q = b^{-1}$
  in $U = q^{-1} K$; `exists_proper_invariant_affineSubspace_of_not_mem_properSubfieldCompl` uses
  `b • (K : Set F)`. See `README.md#formalization-notes`.
-/

public section

open scoped Pointwise

namespace Papers.arxiv_2206_14980

/-! ### 1. Scalar-Inversion Maps $\sigma_{\alpha, b}$ and Sets $M_2, M_p$ -/

section SigmaScalarDefs

/-- The scalar-inversion map $\sigma_{\alpha, b}(x) = \alpha \sigma(x) + b = \alpha x^{-1} + b$. -/
def sigmaScalar {K : Type*} [Inv K] [Mul K] [Add K] (α b x : K) : K :=
  α * sigmaInv x + b

/-- Definitional unfolding of `sigmaScalar`. -/
theorem sigmaScalar_def {K : Type*} [Inv K] [Mul K] [Add K] (α b x : K) :
    sigmaScalar α b x = α * sigmaInv x + b := by rfl

/-- Pointwise evaluation of `sigmaScalar`. -/
@[simp, grind =]
theorem sigmaScalar_apply {K : Type*} [Inv K] [Mul K] [Add K] (α b x : K) :
    sigmaScalar α b x = α * x⁻¹ + b := by
  rw [sigmaScalar_def, sigmaInv_apply]

/-- `sigmaScalar α b` coincides with `sigmaAffine (α * ·) b`. -/
theorem sigmaScalar_eq_sigmaAffine {K : Type*} [Inv K] [Mul K] [Add K] (α b : K) :
    sigmaScalar α b = sigmaAffine (fun x ↦ α * x) b := by
  funext x
  rw [sigmaScalar_apply, sigmaAffine_apply]

private def mulLeftLinearEquiv (p : ℕ) [Fact p.Prime] {F : Type*} [Field F] [Algebra (ZMod p) F]
    {α : F} (hα : α ≠ 0) : F ≃ₗ[ZMod p] F where
  toLinearMap := LinearMap.mulLeft (ZMod p) α
  invFun y := α⁻¹ * y
  left_inv x := inv_mul_cancel_left₀ hα x
  right_inv y := mul_inv_cancel_left₀ hα y

/-- For $\alpha \neq 0$ in a field $K$, $\sigma_{\alpha, b}$ is injective. -/
theorem sigmaScalar_injective {K : Type*} [Field K] {α : K} (hα : α ≠ 0) (b : K) :
    Function.Injective (sigmaScalar α b) := by
  rw [sigmaScalar_eq_sigmaAffine]
  exact sigmaAffine_injective_of_injective (mul_right_injective₀ hα) b

/-- For $\alpha \neq 0$ in a field $K$, $\sigma_{\alpha, b}$ is surjective. -/
theorem sigmaScalar_surjective {K : Type*} [Field K] {α : K} (hα : α ≠ 0) (b : K) :
    Function.Surjective (sigmaScalar α b) := by
  rw [sigmaScalar_eq_sigmaAffine]
  exact sigmaAffine_surjective_of_surjective (fun y ↦ ⟨α⁻¹ * y, mul_inv_cancel_left₀ hα y⟩) b

/-- For $\alpha \neq 0$ in a field $K$, $\sigma_{\alpha, b}$ is bijective. -/
theorem sigmaScalar_bijective {K : Type*} [Field K] {α : K} (hα : α ≠ 0) (b : K) :
    Function.Bijective (sigmaScalar α b) :=
  ⟨sigmaScalar_injective hα b, sigmaScalar_surjective hα b⟩

/-- Equation (4):
$M_2 = \{x \in \mathcal{S}(K) : \mathrm{tr}_{K / \mathbb{F}_2}(x) = 1\}$ using canonical
`Algebra.trace (ZMod 2) K`. -/
def setM2 (K : Type*) [Field K] [Algebra (ZMod 2) K] : Set K :=
  {x ∈ properSubfieldCompl 2 K | Algebra.trace (ZMod 2) K x = 1}

/-- Definitional unfolding of `setM2`. -/
theorem setM2_def (K : Type*) [Field K] [Algebra (ZMod 2) K] :
    setM2 K = {x ∈ properSubfieldCompl 2 K | Algebra.trace (ZMod 2) K x = 1} := by rfl

/-- Membership in `setM2 K`. -/
@[simp, grind =]
theorem mem_setM2_iff {K : Type*} [Field K] [Algebra (ZMod 2) K] {x : K} :
    x ∈ setM2 K ↔ x ∈ properSubfieldCompl 2 K ∧ Algebra.trace (ZMod 2) K x = 1 := by rfl

/-- Characterization of `setM2 K` matching `\label{eq:M2}` ($\sum_{i=0}^{n-1} x^{2^i} = 1$). -/
theorem mem_setM2_iff_sum_pow {K : Type*} [Field K] [Finite K] [Algebra (ZMod 2) K] {x : K} :
    x ∈ setM2 K ↔
      x ∈ properSubfieldCompl 2 K ∧
        ∑ i ∈ Finset.range (Module.finrank (ZMod 2) K), x ^ (2 ^ i) = 1 := by
  rw [mem_setM2_iff]
  refine and_congr_right fun _ ↦ ?_
  rw [← (algebraMap (ZMod 2) K).injective.eq_iff, FiniteField.algebraMap_trace_eq_sum_pow,
    Nat.card_zmod, map_one]

/-- Equation (5):
$M_p = \{x \in \mathcal{S}(F) : \neg \mathrm{IsSquare}\ x\}$ using canonical `IsSquare`. -/
def setMp (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Algebra (ZMod p) F] : Set F :=
  {x ∈ properSubfieldCompl p F | ¬ IsSquare x}

/-- Definitional unfolding of `setMp`. -/
theorem setMp_def (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Algebra (ZMod p) F] :
    setMp p F = {x ∈ properSubfieldCompl p F | ¬ IsSquare x} := by rfl

/-- Membership in `setMp p F`. -/
@[simp, grind =]
theorem mem_setMp_iff {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Algebra (ZMod p) F]
    {x : F} :
    x ∈ setMp p F ↔ x ∈ properSubfieldCompl p F ∧ ¬ IsSquare x := by rfl

/-- Characterization of `setMp p F` matching `\label{eq:Mp}` ($\forall y \in F,\ x \neq y^2$). -/
theorem mem_setMp_iff_forall_ne_sq {p : ℕ} [Fact p.Prime] {F : Type*} [Field F]
    [Algebra (ZMod p) F] {x : F} :
    x ∈ setMp p F ↔ x ∈ properSubfieldCompl p F ∧ ∀ y : F, x ≠ y ^ 2 := by
  rw [mem_setMp_iff, isSquare_iff_exists_sq]
  push Not
  rfl

end SigmaScalarDefs

/-! ### 2. Proof Steps and Theorem 4 -/

section Theorem4

variable {p : ℕ} [Fact p.Prime] {F : Type*} [Field F] [Algebra (ZMod p) F]

/-- When $\alpha b^{-2} \in K$ for a subfield $K \le F$ and $b \neq 0$, the scaled subfield $b K$
is invariant under $\sigma_{\alpha, b}$. -/
theorem mapsTo_sigmaScalar_smulSet_subfield {α b : F} (hb : b ≠ 0) {K : Subfield F}
    (hmem : α * (b ^ 2)⁻¹ ∈ K) :
    Set.MapsTo (sigmaScalar α b) (b • (K : Set F)) (b • (K : Set F)) := by
  intro y hy
  rcases Set.mem_smul_set.mp hy with ⟨x, hx, rfl⟩
  rw [Set.mem_smul_set]
  refine ⟨α * (b ^ 2)⁻¹ * x⁻¹ + 1, K.add_mem (K.mul_mem hmem (K.inv_mem hx)) K.one_mem, ?_⟩
  rw [smul_eq_mul, smul_eq_mul, sigmaScalar_apply, mul_inv]
  calc
    b * (α * (b ^ 2)⁻¹ * x⁻¹ + 1) = α * ((b * b⁻¹) * b⁻¹ * x⁻¹) + b := by ring
    _ = α * (b⁻¹ * x⁻¹) + b := by rw [mul_inv_cancel₀ hb, one_mul]

/-- If $\alpha b^{-2} \notin \mathcal{S}(F)$ and $b \neq 0$, there exists a proper nonempty affine
subspace $U \neq \top$ (`U = b K`) invariant under $\sigma_{\alpha, b}$. -/
theorem exists_proper_invariant_affineSubspace_of_not_mem_properSubfieldCompl [Finite F]
    {α b : F} (hb : b ≠ 0) (hnot : α * (b ^ 2)⁻¹ ∉ properSubfieldCompl p F) :
    ∃ U : AffineSubspace (ZMod p) F,
      (U : Set F).Nonempty ∧ Set.MapsTo (sigmaScalar α b) (U : Set F) (U : Set F) ∧ U ≠ ⊤ := by
  rw [mem_properSubfieldCompl_iff_forall_subfield] at hnot
  push Not at hnot
  rcases hnot with ⟨K, hK, hmem⟩
  rcases exists_submodule_smul_subfield (p := p) b K with ⟨L, hL⟩
  refine ⟨L.toAffineSubspace, ?_, ?_, fun htop ↦ hK ?_⟩
  · change (L : Set F).Nonempty
    rw [hL]
    exact ⟨0, Set.mem_smul_set.mpr ⟨0, K.zero_mem, by simp⟩⟩
  · have hcoe : (L.toAffineSubspace : Set F) = b • (K : Set F) := hL
    rw [hcoe]
    exact mapsTo_sigmaScalar_smulSet_subfield hb hmem
  · have huniv : (L.toAffineSubspace : Set F) = Set.univ := congrArg SetLike.coe htop
    change (L : Set F) = Set.univ at huniv
    rw [hL] at huniv
    ext x
    simp only [Subfield.mem_top, iff_true]
    have hbx : b * x ∈ b • (K : Set F) := huniv ▸ Set.mem_univ _
    rcases Set.mem_smul_set.mp hbx with ⟨y, hy, hby⟩
    rw [smul_eq_mul] at hby
    rwa [← mul_left_cancel₀ hb hby]

/-- Fixed-point equation (`\label{eq:fixedPoint}`, `main.tex:370`): for $\alpha, b \neq 0$,
$\sigma_{\alpha, b}(x) = x \iff (x b^{-1})^2 - (x b^{-1}) - \alpha b^{-2} = 0$. -/
theorem sigmaScalar_eq_self_iff {α b x : F} (hα : α ≠ 0) (hb : b ≠ 0) :
    sigmaScalar α b x = x ↔ (x * b⁻¹) ^ 2 - (x * b⁻¹) - α * (b ^ 2)⁻¹ = 0 := by
  by_cases hx0 : x = 0
  · subst hx0
    have hne : α * (b ^ 2)⁻¹ ≠ 0 := mul_ne_zero hα (inv_ne_zero (pow_ne_zero 2 hb))
    refine ⟨fun h ↦ (hb (by simpa using h)).elim, fun h ↦ ?_⟩
    exact (hne (by linear_combination -h)).elim
  · rw [sigmaScalar_apply]
    have hfactor : (x * b⁻¹) ^ 2 - (x * b⁻¹) - α * (b ^ 2)⁻¹ =
        x * (b ^ 2)⁻¹ * (x - (α * x⁻¹ + b)) := by
      field_simp
      ring
    have hxb : x * (b ^ 2)⁻¹ ≠ 0 := mul_ne_zero hx0 (inv_ne_zero (pow_ne_zero 2 hb))
    rw [hfactor, mul_eq_zero, or_iff_right hxb, sub_eq_zero, eq_comm]

/-- $\sigma_{\alpha, b}$ ($\alpha, b \neq 0$) has a fixed point iff
$y^2 - y - \alpha b^{-2} = 0$ has a solution $y \in F$. -/
theorem exists_fixedPoint_sigmaScalar_iff {α b : F} (hα : α ≠ 0) (hb : b ≠ 0) :
    (∃ x : F, sigmaScalar α b x = x) ↔ ∃ y : F, y ^ 2 - y - α * (b ^ 2)⁻¹ = 0 := by
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨x * b⁻¹, (sigmaScalar_eq_self_iff hα hb).mp hx⟩, fun ⟨y, hy⟩ ↦ ?_⟩
  refine ⟨y * b, (sigmaScalar_eq_self_iff hα hb).mpr ?_⟩
  simpa [mul_inv_cancel_right₀ hb] using hy

/-- In characteristic $p = 2$, $\sigma_{\alpha, b}$ ($\alpha, b \neq 0$) has a fixed point iff
$\mathrm{tr}(\alpha b^{-2}) = 0$. -/
theorem exists_fixedPoint_sigmaScalar_char_two_iff {K : Type*} [Field K] [Finite K]
    [Algebra (ZMod 2) K] {α b : K} (hα : α ≠ 0) (hb : b ≠ 0) :
    (∃ x : K, sigmaScalar α b x = x) ↔ Algebra.trace (ZMod 2) K (α * (b ^ 2)⁻¹) = 0 := by
  rw [exists_fixedPoint_sigmaScalar_iff hα hb]
  have heq : (∃ y : K, y ^ 2 - y - α * (b ^ 2)⁻¹ = 0) ↔
      ∃ y : K, y ^ Nat.card (ZMod 2) - y = α * (b ^ 2)⁻¹ := by
    rw [Nat.card_zmod]
    exact exists_congr fun y ↦ sub_eq_zero
  rw [heq, ← FiniteField.trace_eq_zero_iff_exists_pow_natCard_sub (K := ZMod 2) (L := K)]

private lemma two_ne_zero_of_prime_ne_two (hp : p ≠ 2) : (2 : F) ≠ 0 := by
  intro h2
  have h2z : ((2 : ℕ) : ZMod p) = 0 :=
    (algebraMap (ZMod p) F).injective (by rw [map_natCast, Nat.cast_two, h2, map_zero])
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2z
  have hp_ge : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hp_le : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  omega

/-- In characteristic $p \neq 2$, $\sigma_{\alpha, b}$ ($\alpha, b \neq 0$) has a fixed point iff
$\alpha b^{-2} + 4^{-1}$ is a square in $F$. -/
theorem exists_fixedPoint_sigmaScalar_ne_two_iff (hp : p ≠ 2) {α b : F}
    (hα : α ≠ 0) (hb : b ≠ 0) :
    (∃ x : F, sigmaScalar α b x = x) ↔ IsSquare (α * (b ^ 2)⁻¹ + (4 : F)⁻¹) := by
  rw [exists_fixedPoint_sigmaScalar_iff hα hb, isSquare_iff_exists_sq]
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_prime_ne_two hp
  have h4 : (4 : F)⁻¹ = (2 : F)⁻¹ ^ 2 := by
    have h4eq : (4 : F) = (2 : F) ^ 2 := by norm_num
    rw [h4eq, inv_pow]
  have hid : ∀ y : F, y ^ 2 - y - α * (b ^ 2)⁻¹ =
      (y - (2 : F)⁻¹) ^ 2 - (α * (b ^ 2)⁻¹ + (4 : F)⁻¹) := fun y ↦ by
    rw [h4]
    calc
      y ^ 2 - y - α * (b ^ 2)⁻¹ = y ^ 2 - (2 : F) * (2 : F)⁻¹ * y - α * (b ^ 2)⁻¹ := by
        rw [mul_inv_cancel₀ h2, one_mul]
      _ = (y - (2 : F)⁻¹) ^ 2 - (α * (b ^ 2)⁻¹ + (2 : F)⁻¹ ^ 2) := by ring
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨y - (2 : F)⁻¹, ?_⟩, fun ⟨z, hz⟩ ↦ ⟨z + (2 : F)⁻¹, ?_⟩⟩
  · rw [hid] at hy
    rw [← sub_eq_zero.mp hy, sq]
  · rw [hid, add_sub_cancel_right, ← hz, sq, sub_self]

/-- Two-cycle analysis (`\label{eq:invDim2Condition}`, `main.tex:382-396`): if
$\sigma_{\alpha, b}(\sigma_{\alpha, b}(x)) = x$ with $\alpha, b \neq 0$, then either
$x \in \{0, b\}$ and $\alpha b^{-2} = -1$, or $x$ is a fixed point of $\sigma_{\alpha, b}$. -/
theorem sigmaScalar_sigmaScalar_eq_self_iff {K : Type*} [Field K] {α b x : K}
    (hα : α ≠ 0) (hb : b ≠ 0) (h2 : sigmaScalar α b (sigmaScalar α b x) = x) :
    ((x = 0 ∨ x = b) ∧ α * (b ^ 2)⁻¹ = -1) ∨ sigmaScalar α b x = x := by
  by_cases hx0 : x = 0
  · left
    refine ⟨Or.inl hx0, ?_⟩
    subst hx0
    simp only [sigmaScalar_apply, inv_zero, mul_zero, zero_add] at h2
    have hmul : b⁻¹ * (α * b⁻¹ + b) = b⁻¹ * 0 := congrArg (b⁻¹ * ·) h2
    have hring : b⁻¹ * (α * b⁻¹ + b) = α * (b ^ 2)⁻¹ + 1 := by
      calc
        b⁻¹ * (α * b⁻¹ + b) = α * (b ^ 2)⁻¹ + b⁻¹ * b := by ring
        _ = α * (b ^ 2)⁻¹ + 1 := by rw [inv_mul_cancel₀ hb]
    rw [hring, mul_zero] at hmul
    exact eq_neg_of_add_eq_zero_left hmul
  by_cases hxb : x = b
  · left
    refine ⟨Or.inr hxb, ?_⟩
    rw [hxb] at h2
    set y : K := sigmaScalar α b b
    have hy0 : y = 0 := by
      by_contra hy_ne
      have hy_eq : α * y⁻¹ + b = b := by simpa only [sigmaScalar_apply] using h2
      have hαy : α * y⁻¹ = 0 := by linear_combination hy_eq
      exact mul_ne_zero hα (inv_ne_zero hy_ne) hαy
    have hy_exp : α * b⁻¹ + b = 0 := by simpa only [y, sigmaScalar_apply] using hy0
    have hmul : b⁻¹ * (α * b⁻¹ + b) = b⁻¹ * 0 := congrArg (b⁻¹ * ·) hy_exp
    have hring : b⁻¹ * (α * b⁻¹ + b) = α * (b ^ 2)⁻¹ + 1 := by
      calc
        b⁻¹ * (α * b⁻¹ + b) = α * (b ^ 2)⁻¹ + b⁻¹ * b := by ring
        _ = α * (b ^ 2)⁻¹ + 1 := by rw [inv_mul_cancel₀ hb]
    rw [hring, mul_zero] at hmul
    exact eq_neg_of_add_eq_zero_left hmul
  · right
    set y : K := sigmaScalar α b x
    have hy0 : y ≠ 0 := fun hy_zero ↦ hxb (by
      rw [← h2, hy_zero, sigmaScalar_apply, inv_zero, mul_zero, zero_add])
    have h2_exp : α * y⁻¹ + b = x := by simpa only [sigmaScalar_apply] using h2
    have hy_inv : α * y⁻¹ = x - b := eq_sub_of_add_eq h2_exp
    have hxb_ne : x - b ≠ 0 := sub_ne_zero.mpr hxb
    have hy_eq : y = α * (x - b)⁻¹ := by
      have h1 := congrArg (fun z ↦ y * (x - b)⁻¹ * z) hy_inv
      have h2' : y * (x - b)⁻¹ * (α * y⁻¹) = α * (x - b)⁻¹ * (y * y⁻¹) := by ring
      rw [h2', mul_inv_cancel₀ hy0, mul_one, inv_mul_cancel_right₀ hxb_ne] at h1
      exact h1.symm
    have hprod : x * (x - b) * y = x * (x - b) * (α * (x - b)⁻¹) :=
      congrArg (x * (x - b) * ·) hy_eq
    have hLHS : x * (x - b) * y = (α * (x * x⁻¹) + b * x) * (x - b) := by
      dsimp only [y]
      rw [sigmaScalar_apply]
      ring
    have hRHS : x * (x - b) * (α * (x - b)⁻¹) = α * x * ((x - b) * (x - b)⁻¹) := by ring
    rw [hLHS, hRHS, mul_inv_cancel₀ hx0, mul_one, mul_inv_cancel₀ hxb_ne, mul_one] at hprod
    have hquad : b * (x ^ 2 - b * x - α) = 0 := by linear_combination hprod
    have hquad0 : x ^ 2 - b * x - α = 0 := (mul_eq_zero.mp hquad).resolve_left hb
    rw [sigmaScalar_eq_self_iff hα hb]
    have hfactor : (x * b⁻¹) ^ 2 - (x * b⁻¹) - α * (b ^ 2)⁻¹ =
        (b ^ 2)⁻¹ * (x ^ 2 - b * x - α) := by field_simp
    rw [hfactor, hquad0, mul_zero]

private lemma singleton_ne_top [Finite F] (x : F) :
    affineSpan (ZMod p) ({x} : Set F) ≠ ⊤ := by
  intro h
  have h1 : Nat.card (affineSpan (ZMod p) ({x} : Set F) : Set F) = 1 := by
    rw [(isFlatOfDim_zero_of_natCard_eq_one p (Nat.card_unique : Nat.card ({x} : Set F) = 1)).1]
    exact Nat.card_unique
  have htop : (affineSpan (ZMod p) ({x} : Set F) : Set F) = Set.univ := congrArg SetLike.coe h
  rw [htop, Nat.card_congr (Equiv.Set.univ F)] at h1
  have hgt : 1 < Nat.card F := Finite.one_lt_card
  omega

private lemma affineSubspace_trichotomy [Finite F] (U : AffineSubspace (ZMod p) F)
    (hne : (U : Set F).Nonempty) :
    (∃ x : F, (U : Set F) = {x}) ∨
      (∃ u v : F, u ≠ v ∧ (U : Set F) = {u, v}) ∨
      (2 < Nat.card U ∧ Nat.card U < Nat.card F) ∨
      U = ⊤ := by
  let _ := Fintype.ofFinite F
  classical
  rcases hne with ⟨u, hu⟩
  by_cases h1 : (U : Set F) = {u}
  · exact Or.inl ⟨u, h1⟩
  have hex_v : ∃ v ∈ U, v ≠ u := by
    by_contra hall
    push Not at hall
    exact h1 (Set.ext fun x ↦ ⟨fun hx ↦ Set.mem_singleton_iff.mpr (hall x hx),
      fun hx ↦ (Set.mem_singleton_iff.mp hx) ▸ hu⟩)
  rcases hex_v with ⟨v, hv, hvu⟩
  by_cases h2 : (U : Set F) = {u, v}
  · exact Or.inr (Or.inl ⟨u, v, hvu.symm, h2⟩)
  have hex_w : ∃ w ∈ U, w ≠ u ∧ w ≠ v := by
    by_contra hall
    push Not at hall
    apply h2
    ext x
    simp only [SetLike.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun hx ↦ if hxu : x = u then Or.inl hxu else Or.inr (hall x hx hxu), ?_⟩
    rintro (rfl | rfl) <;> assumption
  rcases hex_w with ⟨w, hw, hwu, hwv⟩
  have hgt2 : 2 < Nat.card U := by
    have hsub : ({u, v, w} : Finset F) ⊆ (Set.toFinite (U : Set F)).toFinset := fun x hx ↦ by
      rw [Set.Finite.mem_toFinset, SetLike.mem_coe]
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hu
      · rcases Finset.mem_insert.mp hx' with rfl | hx''
        · exact hv
        · exact (Finset.mem_singleton.mp hx'') ▸ hw
    have hcard3 : ({u, v, w} : Finset F).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hwv.symm]
      · simp [hvu.symm, hwu.symm]
    have hle3 : 3 ≤ (Set.toFinite (U : Set F)).toFinset.card := hcard3 ▸ Finset.card_le_card hsub
    rw [Set.Finite.card_toFinset, ← Nat.card_eq_fintype_card] at hle3
    exact Nat.lt_of_lt_of_le (by decide) hle3
  by_cases hlt : Nat.card U < Nat.card F
  · exact Or.inr (Or.inr (Or.inl ⟨hgt2, hlt⟩))
  · refine Or.inr (Or.inr (Or.inr ?_))
    have hcard_le : Nat.card U ≤ Nat.card F := by
      change Nat.card ↥(U : Set F) ≤ Nat.card F
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      exact Fintype.card_subtype_le _
    have hcard_eq : Nat.card (U : Set F) = Nat.card F := by
      change Nat.card U = Nat.card F
      omega
    have htop := (affineSpan_eq_top_of_natCard_eq p hcard_eq).2
    rwa [AffineSubspace.affineSpan_coe] at htop

/-- **Theorem 4 (`\label{th:invAlphaB}`, characteristic $2$)**: for $\alpha, b \in K^\times$,
every nonempty `U : AffineSubspace (ZMod 2) K` invariant under $\sigma_{\alpha, b}$ equals
`⊤` if and only if $\alpha b^{-2} \in M_2$. -/
theorem th_invAlphaB_two {K : Type*} [Field K] [Finite K] [Algebra (ZMod 2) K]
    {α b : K} (hα : α ≠ 0) (hb : b ≠ 0) :
    (∀ U : AffineSubspace (ZMod 2) K, (U : Set K).Nonempty →
        Set.MapsTo (sigmaScalar α b) (U : Set K) (U : Set K) → U = ⊤) ↔
      α * (b ^ 2)⁻¹ ∈ setM2 K := by
  have hz2_ne : ∀ t : ZMod 2, t ≠ 0 ↔ t = 1 := by decide
  rw [mem_setM2_iff]
  refine ⟨fun hall ↦ ⟨?_, ?_⟩, fun ⟨hcompl, htr⟩ U hne hinv ↦ ?_⟩
  · by_contra hnot
    rcases exists_proper_invariant_affineSubspace_of_not_mem_properSubfieldCompl (p := 2) hb hnot
      with ⟨U, hne, hinv, htop⟩
    exact htop (hall U hne hinv)
  · rw [← hz2_ne, Ne, ← exists_fixedPoint_sigmaScalar_char_two_iff hα hb]
    rintro ⟨x, hx⟩
    apply singleton_ne_top (p := 2) x
    refine hall (affineSpan (ZMod 2) {x}) ⟨x, subset_affineSpan (ZMod 2) _ (Set.mem_singleton x)⟩
      ?_
    rw [(isFlatOfDim_zero_of_natCard_eq_one 2 (Nat.card_unique : Nat.card ({x} : Set K) = 1)).1]
    simpa [Set.MapsTo] using hx
  · have hno_fp : ¬ ∃ x : K, sigmaScalar α b x = x := by
      rw [exists_fixedPoint_sigmaScalar_char_two_iff hα hb]
      exact (hz2_ne _).mpr htr
    rcases affineSubspace_trichotomy U hne with
      ⟨x, hU⟩ | ⟨u, v, huv, hU⟩ | ⟨hgt, hlt⟩ | htop
    · rw [hU] at hinv
      exact False.elim (hno_fp ⟨x, by simpa [Set.MapsTo] using hinv⟩)
    · by_contra hne_top
      have hcard_lt : 2 < Nat.card K := by
        let _ := Fintype.ofFinite K
        classical
        have hsub : ({u, v} : Finset K) ⊂ Finset.univ := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.subset_univ _, fun heq ↦ hne_top (AffineSubspace.coe_injective ?_)⟩
          rw [hU, AffineSubspace.top_coe]
          ext x
          simpa [Finset.mem_insert, Finset.mem_singleton] using Finset.ext_iff.mp heq x
        have hlt := Finset.card_lt_card hsub
        rw [Finset.card_pair huv, Finset.card_univ, ← Nat.card_eq_fintype_card] at hlt
        exact hlt
      have hn : 1 < Module.finrank (ZMod 2) K := by
        have hpow : Nat.card K = 2 ^ Module.finrank (ZMod 2) K := by
          rw [Module.natCard_eq_pow_finrank (K := ZMod 2) (V := K), Nat.card_zmod]
        by_contra hle
        have h1 : Module.finrank (ZMod 2) K ≤ 1 := not_lt.mp hle
        have hpos : 0 < Module.finrank (ZMod 2) K := Module.finrank_pos
        have heq1 : Module.finrank (ZMod 2) K = 1 := by omega
        rw [heq1, pow_one] at hpow
        omega
      rw [hU] at hinv
      have hswap : (sigmaScalar α b u = u ∧ sigmaScalar α b v = v) ∨
          (sigmaScalar α b u = v ∧ sigmaScalar α b v = u) := by
        have hpair : Set.MapsTo (sigmaScalar α b) ({u, v} : Set K) ({u, v} : Set K) := hinv
        simp only [Set.MapsTo, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
          forall_eq] at hpair
        rcases hpair with ⟨hu | hu, hv | hv⟩
        · exact False.elim (huv (sigmaScalar_injective hα b (hu.trans hv.symm)))
        · exact Or.inl ⟨hu, hv⟩
        · exact Or.inr ⟨hu, hv⟩
        · exact False.elim (huv (sigmaScalar_injective hα b (hu.trans hv.symm)))
      rcases hswap with ⟨hu, _⟩ | ⟨hu, hv⟩
      · exact hno_fp ⟨u, hu⟩
      · have h2u : sigmaScalar α b (sigmaScalar α b u) = u := by rw [hu, hv]
        rcases sigmaScalar_sigmaScalar_eq_self_iff hα hb h2u with ⟨_, hneg1⟩ | hfp
        · exact neg_one_not_mem_properSubfieldCompl_of_one_lt_finrank (p := 2) hn
            (hneg1 ▸ hcompl)
        · exact hno_fp ⟨u, hfp⟩
    · exfalso
      have hcond : b⁻¹ * mulLeftLinearEquiv 2 hα b⁻¹ ∈ properSubfieldCompl 2 K := by
        change b⁻¹ * (α * b⁻¹) ∈ properSubfieldCompl 2 K
        have hring : b⁻¹ * (α * b⁻¹) = α * (b ^ 2)⁻¹ := by ring
        rwa [hring]
      have hinv' :
          Set.MapsTo (sigmaAffine (mulLeftLinearEquiv 2 hα) b) (U : Set K) (U : Set K) := by
        have heq : sigmaAffine (mulLeftLinearEquiv 2 hα) b = sigmaScalar α b := by
          funext x
          rw [sigmaAffine_apply, sigmaScalar_apply]
          rfl
        rwa [heq]
      exact th_invatiantSuffCondition (mulLeftLinearEquiv 2 hα) hb hcond hgt hlt hinv'
    · exact htop

/-- **Theorem 4 (`\label{th:invAlphaB}`, characteristic $p \neq 2$)**: for $\alpha, b \in F^\times$,
every nonempty `U : AffineSubspace (ZMod p) F` invariant under $\sigma_{\alpha, b}$ equals
`⊤` if and only if $\alpha b^{-2} + 4^{-1} \in M_p$. -/
theorem th_invAlphaB_ne_two [Finite F] (hp : p ≠ 2) {α b : F} (hα : α ≠ 0) (hb : b ≠ 0) :
    (∀ U : AffineSubspace (ZMod p) F, (U : Set F).Nonempty →
        Set.MapsTo (sigmaScalar α b) (U : Set F) (U : Set F) → U = ⊤) ↔
      α * (b ^ 2)⁻¹ + (4 : F)⁻¹ ∈ setMp p F := by
  have h4shift : α * (b ^ 2)⁻¹ + (4 : F)⁻¹ ∈ properSubfieldCompl p F ↔
      α * (b ^ 2)⁻¹ ∈ properSubfieldCompl p F := by
    have h4alg : (4 : F)⁻¹ = algebraMap (ZMod p) F ((4 : ZMod p)⁻¹) := by
      rw [map_inv₀, map_ofNat]
    rw [h4alg, add_algebraMap_mem_properSubfieldCompl_iff]
  rw [mem_setMp_iff, h4shift]
  refine ⟨fun hall ↦ ⟨?_, ?_⟩, fun ⟨hcompl, hnsq⟩ U hne hinv ↦ ?_⟩
  · by_contra hnot
    rcases exists_proper_invariant_affineSubspace_of_not_mem_properSubfieldCompl hb hnot
      with ⟨U, hne, hinv, htop⟩
    exact htop (hall U hne hinv)
  · intro hsq
    rcases (exists_fixedPoint_sigmaScalar_ne_two_iff hp hα hb).mpr hsq with ⟨x, hx⟩
    apply singleton_ne_top (p := p) x
    refine hall (affineSpan (ZMod p) {x}) ⟨x, subset_affineSpan (ZMod p) _ (Set.mem_singleton x)⟩
      ?_
    rw [(isFlatOfDim_zero_of_natCard_eq_one p (Nat.card_unique : Nat.card ({x} : Set F) = 1)).1]
    simpa [Set.MapsTo] using hx
  · have hno_fp : ¬ ∃ x : F, sigmaScalar α b x = x := by
      rw [exists_fixedPoint_sigmaScalar_ne_two_iff hp hα hb]
      exact hnsq
    rcases affineSubspace_trichotomy U hne with
      ⟨x, hU⟩ | ⟨u, v, huv, hU⟩ | ⟨hgt, hlt⟩ | htop
    · rw [hU] at hinv
      exact False.elim (hno_fp ⟨x, by simpa [Set.MapsTo] using hinv⟩)
    · exact False.elim (hp ((pair_isAffineSubspace_iff_char_two p huv).mp ⟨U, hU⟩))
    · exfalso
      have hcond : b⁻¹ * mulLeftLinearEquiv p hα b⁻¹ ∈ properSubfieldCompl p F := by
        change b⁻¹ * (α * b⁻¹) ∈ properSubfieldCompl p F
        have hring : b⁻¹ * (α * b⁻¹) = α * (b ^ 2)⁻¹ := by ring
        rwa [hring]
      have hinv' :
          Set.MapsTo (sigmaAffine (mulLeftLinearEquiv p hα) b) (U : Set F) (U : Set F) := by
        have heq : sigmaAffine (mulLeftLinearEquiv p hα) b = sigmaScalar α b := by
          funext x
          rw [sigmaAffine_apply, sigmaScalar_apply]
          rfl
        rwa [heq]
      exact th_invatiantSuffCondition (mulLeftLinearEquiv p hα) hb hcond hgt hlt hinv'
    · exact htop

/-- **Theorem 4 (`\label{th:invAlphaB}`, unified statement)**: for $\alpha, b \in F^\times$ over
a finite field $F$ of prime characteristic $p$, every nonempty `U : AffineSubspace (ZMod p) F`
invariant under $\sigma_{\alpha, b}$ equals `⊤` if and only if either $p = 2$ and
$\alpha b^{-2} \in M_2$, or $p \neq 2$ and $\alpha b^{-2} + 4^{-1} \in M_p$. -/
theorem th_invAlphaB [Finite F] {α b : F} (hα : α ≠ 0) (hb : b ≠ 0) :
    (∀ U : AffineSubspace (ZMod p) F, (U : Set F).Nonempty →
        Set.MapsTo (sigmaScalar α b) (U : Set F) (U : Set F) → U = ⊤) ↔
      ((p = 2 ∧ α * (b ^ 2)⁻¹ ∈ properSubfieldCompl p F ∧
          Algebra.trace (ZMod p) F (α * (b ^ 2)⁻¹) = 1) ∨
        (p ≠ 2 ∧ α * (b ^ 2)⁻¹ + (4 : F)⁻¹ ∈ setMp p F)) := by
  by_cases hp2 : p = 2
  · subst hp2
    rw [th_invAlphaB_two hα hb, mem_setM2_iff]
    simp
  · rw [th_invAlphaB_ne_two hp2 hα hb]
    simp [hp2]

end Theorem4

end Papers.arxiv_2206_14980
