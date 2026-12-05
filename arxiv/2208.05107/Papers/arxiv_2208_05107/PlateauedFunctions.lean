module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiwang Cao, Gaojun Luo, "Fractional revival
   on abelian Cayley graphs", arXiv:2208.05107 (v1), https://arxiv.org/abs/2208.05107. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Nat.PadicValNat
public import Papers.arxiv_2208_05107.Defs

import PaperLib.Analysis.Fourier.CyclicPlancherel
import PaperLib.NumberTheory.Cyclotomic.RamanujanSum
import PaperLib.NumberTheory.DirichletCharacter.RamanujanSum
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Plateaued Functions over Abelian Groups and Fractional Revival

Formalizes Section 3 (`\label{S3}`, `main.tex:719-880`) of Xiwang Cao and Gaojun Luo,
*"Fractional revival on abelian Cayley graphs"*, `arXiv:2208.05107v1`, under standard Lean axioms
on canonical `Mathlib` and `PaperLib` spectral-graph, finite-abelian Fourier, and Ramanujan-sum
carriers.

## Main declarations & source correspondence

- `main.tex:721-758` (Definitions 3.1–3.2): `dft_eq_sum_mul_star`, `fourier_inversion_apply`,
  `IsAbelianBent.sum_norm_sq`.
- Definition 3.3 & Lemma 3.4 (`\label{lem-3.3}`, `main.tex:759-780`):
  `IsClassFunctionOver.dft_mem_range_intCast`, `neg_mem_of_coprime_nsmul_mem`,
  `isClassFunctionOver_indicator_of_coprime_nsmul_mem`.
- Definition 3.5 (`\label{defn-3.4}`, `main.tex:782-786`): `IsPlateauedOver.dft_sub_dft`,
  `IsPlateauedOver.exists_dft_ne_dft_zero`, `IsPlateauedOver.nonempty_of_indicator`.
- Example 3.6 (`main.tex:788-800`): `example35Set`, `isPlateauedOver_example35Set`.
- Theorem 3.7 (`\label{thm-3.6}`, `main.tex:803-840`): `thm36Set`,
  `one_le_min_padicValNat_of_isPlateauedOver`, `isIntegral_addCayley_thm36Set`,
  `hasFractionalRevivalAt_thm36Set`, `hasProperFractionalRevivalAt_thm36Set`,
  `hasProperFractionalRevival_thm36Set`, `counterexample36S1`, `counterexample_thm36_two`.
- Example 3.8 (`main.tex:842-879`): `example37S1`, `isPlateauedOver_example37S1`,
  `connected_addCayley_example37S1`, `hasProperFractionalRevivalAt_example37S1`,
  `quantumWalk_example37S1_pi_div_three`, `not_hasFractionalRevivalAt_example37S1_neg_half`.

## Mathematical Discrepancies and Repairs

1. Note that `\newtheorem{defn}[thm]` shares the `[thm]` counter in `main.tex:62-69`, so
   `\label{lem-3.3}` compiles as Lemma 3.4, `\label{defn-3.4}` as Definition 3.5, the two unlabelled
   examples as Examples 3.6 and 3.8, and `\label{thm-3.6}` as Theorem 3.7.
2. In Theorem 3.7 (`\label{thm-3.6}`, `main.tex:803-810`), under the standing convention `α ≠ 0`
   (`main.tex:268`, `HasProperFractionalRevivalAt`), the boundary `p ^ r₀ = 2` (`p = 2, r₀ = 1`)
   yields `t = π / 2` with `(α, β) = (0, i)` (perfect state transfer). Generalized FR holds
   unconditionally (`hasFractionalRevivalAt_thm36Set`), proper FR holds when `p ^ r₀ ≠ 2`
   (`hasProperFractionalRevivalAt_thm36Set`), and `counterexample_thm36_two` gives a connected
   `p = 2, r = 1` counterexample on `ZMod 2 × ZMod 2`.
3. In Example 3.8 (`main.tex:863-879`), the displayed `2 × 2` blocks list `(-1/2, √3/2)` instead
   of the exact `t = π / 3` amplitudes `(cos(π / 3), i sin(π / 3)) = (1 / 2, i √3 / 2)`
   (`quantumWalk_example37S1_pi_div_three`, `not_hasFractionalRevivalAt_example37S1_neg_half`).
-/

public section

open scoped Matrix Polynomial Pointwise

namespace Papers.arxiv_2208_05107

section FourierAndBent
variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Scalar discrete Fourier transform via conjugate character inner products. -/
theorem dft_eq_sum_mul_star (f : G → ℂ) (χ : AddChar G ℂ) :
    AddChar.dft f χ = ∑ x : G, f x * star (χ x) := by
  rw [AddChar.dft_apply]; exact Finset.sum_congr rfl fun x _ ↦ by
    rw [smul_eq_mul, χ.map_neg_eq_inv, AddChar.inv_apply_eq_conj, RCLike.star_def, mul_comm]

/-- Pointwise Fourier inversion expansion of `f : G → ℂ` over complex additive characters. -/
theorem fourier_inversion_apply (f : G → ℂ) (x : G) :
    f x = (Fintype.card G : ℂ)⁻¹ * ∑ χ : AddChar G ℂ, AddChar.dft f χ * χ x := by
  have h := AddChar.dftInv_dft_apply f x; rw [AddChar.dftInv_apply, smul_eq_mul] at h
  exact h.symm.trans (congrArg _ (Finset.sum_congr rfl fun χ _ ↦ mul_comm (χ x) _))

/-- Parseval norm-square identity for an abelian bent function `f : G → ℂ`. -/
theorem IsAbelianBent.sum_norm_sq {f : G → ℂ} (hf : IsAbelianBent f) :
    ∑ x : G, ‖f x‖ ^ 2 = Fintype.card G := by
  rw [isAbelianBent_def] at hf
  have hp := AddChar.sum_norm_dft_sq_eq f
  have ht (χ : AddChar G ℂ) : ‖AddChar.dft f χ‖ ^ 2 = (Fintype.card G : ℝ) := by
    rw [hf χ, Real.sq_sqrt (Nat.cast_nonneg _)]
  simp_rw [ht, Finset.sum_const, Finset.card_univ, AddChar.card_eq, nsmul_eq_mul] at hp
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) hp.symm

end FourierAndBent

private lemma mod_exponent_nsmul {G : Type*} [AddCommGroup G] (m : ℕ) (x : G) :
    (m % AddMonoid.exponent G) • x = m • x := by
  conv_rhs => rw [← Nat.div_add_mod m (AddMonoid.exponent G), add_nsmul, mul_comm, mul_nsmul,
    AddMonoid.exponent_nsmul_eq_zero, zero_add]

private lemma exists_coprime_nsmul_inv {G : Type*} [AddCommGroup G] [Finite G] {a : ℕ}
    (ha : a.Coprime (AddMonoid.exponent G)) :
    ∃ b : ℕ, b.Coprime (AddMonoid.exponent G) ∧
      (∀ x : G, b • (a • x) = x) ∧ ∀ x : G, a • (b • x) = x := by
  cases nonempty_fintype G
  let e := AddMonoid.exponent G
  have he : 0 < e :=
    AddMonoid.exponent_pos_of_exists (Fintype.card G) Fintype.card_pos fun _ ↦ card_nsmul_eq_zero
  let _ : NeZero e := ⟨he.ne'⟩
  let u : (ZMod e)ˣ := ZMod.unitOfCoprime a ha
  let b : ℕ := ((u⁻¹ : (ZMod e)ˣ) : ZMod e).val
  have hba_mod : (b * a) % e = 1 % e := by
    have hcast : ((b * a : ℕ) : ZMod e) = ((1 : ℕ) : ZMod e) := by
      rw [Nat.cast_mul, Nat.cast_one, ZMod.natCast_zmod_val, ← ZMod.coe_unitOfCoprime a ha,
        ← Units.val_mul, inv_mul_cancel, Units.val_one]
    simpa only [ZMod.val_natCast] using congrArg ZMod.val hcast
  have hr (x : G) : a • (b • x) = x := by
    rw [← mul_nsmul x b a, ← mod_exponent_nsmul (b * a) x, hba_mod, mod_exponent_nsmul 1 x,
      one_nsmul]
  exact ⟨b, ZMod.val_coe_unit_coprime u⁻¹,
    fun x ↦ by rw [← mul_nsmul x a b, mul_comm a b, mul_nsmul, hr x], hr⟩

/-- Every complex Fourier coefficient `AddChar.dft f χ` of a class function `f : G → ℂ` on a
finite abelian group `G` is a rational integer (`∈ (Int.castRingHom ℂ).range`). -/
theorem IsClassFunctionOver.dft_mem_range_intCast {G : Type*} [AddCommGroup G] [Fintype G]
    {f : G → ℂ} (hf : IsClassFunctionOver f) (χ : AddChar G ℂ) :
    AddChar.dft f χ ∈ (Int.castRingHom ℂ).range := by
  obtain ⟨hf_int, hf_inv⟩ := (isClassFunctionOver_def f).mp hf
  set e := AddMonoid.exponent G
  have he : 0 < e :=
    AddMonoid.exponent_pos_of_exists (Fintype.card G) Fintype.card_pos fun _ ↦ card_nsmul_eq_zero
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (e : ℂ))
  have hprim : IsPrimitiveRoot ζ e := Complex.isPrimitiveRoot_exp e he.ne'
  have hexp1 (x : G) : χ (-x) ^ e = 1 := by
    rw [← χ.map_nsmul_eq_pow, AddMonoid.exponent_nsmul_eq_zero, χ.map_zero_eq_one]
  choose k hk using fun x : G ↦
    (⟨_, (hprim.eq_pow_of_pow_eq_one (hexp1 x)).choose_spec.2⟩ : ∃ k : ℕ, ζ ^ k = χ (-x))
  choose g hg using fun x ↦ by simpa [RingHom.mem_range] using hf_int x
  refine PaperLib.Complex.mem_range_intCast_of_forall_coprime_aeval_exp_pow_eq he
    (P := ∑ x : G, Polynomial.C (g x) * Polynomial.X ^ k x) fun a _ ha ↦ ?_
  obtain ⟨b, -, hba, hab⟩ := exists_coprime_nsmul_inv (G := G) ha
  let σ : Equiv.Perm G := ⟨(a • ·), (b • ·), hba, hab⟩
  rw [map_sum, AddChar.dft_apply, Finset.sum_congr rfl fun x _ ↦ show
      Polynomial.aeval (ζ ^ a) (Polynomial.C (g x) * Polynomial.X ^ k x) = χ (-(σ x)) • f (σ x) by
    change _ = χ (-(a • x)) • f (a • x)
    rw [map_mul, Polynomial.aeval_C, eq_intCast, hg x, map_pow, Polynomial.aeval_X, ← pow_mul,
      mul_comm a (k x), pow_mul, hk x, ← χ.map_nsmul_eq_pow, smul_neg, ← hf_inv a ha x,
      smul_eq_mul, mul_comm]]
  exact Equiv.sum_comp σ (fun y : G ↦ χ (-y) • f y)

/-- Any subset `S₁ : Finset H` of a finite abelian group `H` closed under multiplication by
naturals coprime to `AddMonoid.exponent H` is symmetric (`x ∈ S₁ → -x ∈ S₁`). -/
theorem neg_mem_of_coprime_nsmul_mem {H : Type*} [AddCommGroup H] [Finite H] {S₁ : Finset H}
    (hInv : ∀ ℓ : ℕ, ℓ.Coprime (AddMonoid.exponent H) → ∀ x ∈ S₁, ℓ • x ∈ S₁)
    {x : H} (hx : x ∈ S₁) : -x ∈ S₁ := by
  cases nonempty_fintype H
  set e := AddMonoid.exponent H
  have he : 0 < e :=
    AddMonoid.exponent_pos_of_exists (Fintype.card H) Fintype.card_pos fun _ ↦ card_nsmul_eq_zero
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt he) with he1 | he2
  · have hx0 : x = 0 := by
      have h0 : e • x = 0 := AddMonoid.exponent_nsmul_eq_zero x
      simpa [← he1] using h0
    simpa [hx0] using hx
  · have hsub : e - 1 + 1 = e := Nat.sub_add_cancel he2.le
    have hcop : (e - 1).Coprime e :=
      hsub ▸ (Nat.coprime_self_add_right (m := e - 1) (n := 1)).mpr (Nat.coprime_one_right _)
    have hneg : (e - 1) • x = -x := eq_neg_of_add_eq_zero_left <| by
      rw [← succ_nsmul, hsub, AddMonoid.exponent_nsmul_eq_zero]
    exact hneg ▸ hInv (e - 1) hcop x hx

/-- The `{0, 1}`-indicator of a coprime-invariant subset `S ⊆ H` is a class function over `H`. -/
theorem isClassFunctionOver_indicator_of_coprime_nsmul_mem {H : Type*} [AddCommGroup H] [Finite H]
    {S : Set H} (hInv : ∀ ℓ : ℕ, ℓ.Coprime (AddMonoid.exponent H) → ∀ x ∈ S, ℓ • x ∈ S) :
    IsClassFunctionOver (S.indicator (1 : H → ℂ)) := by
  cases nonempty_fintype H; rw [isClassFunctionOver_def]
  refine ⟨fun x ↦ by by_cases hx : x ∈ S <;> [exact ⟨1, by simp [hx]⟩; exact ⟨0, by simp [hx]⟩],
    fun ℓ hcop x ↦ ?_⟩
  obtain ⟨b, hb_cop, hba, -⟩ := exists_coprime_nsmul_inv (G := H) hcop
  have hiff : ℓ • x ∈ S ↔ x ∈ S :=
    ⟨fun hℓx ↦ hba x ▸ hInv b hb_cop (ℓ • x) hℓx, fun hx ↦ hInv ℓ hcop x hx⟩
  by_cases hx : x ∈ S <;> simp [hx, hiff.mpr, mt hiff.mp]

section PlateauedProperties
variable {G : Type*} [AddCommGroup G] [Fintype G]

private lemma dft_indicator_finset (S : Finset G) (χ : AddChar G ℂ) :
    AddChar.dft ((S : Set G).indicator (1 : G → ℂ)) χ = ∑ x ∈ S, χ (-x) := by
  rw [AddChar.dft_apply, ← Finset.sum_subset (Finset.subset_univ S)]
  · exact Finset.sum_congr rfl fun x hx ↦ by
      rw [Set.indicator_of_mem (Finset.mem_coe.mpr hx), Pi.one_apply, smul_eq_mul, mul_one]
  · exact fun x _ hx ↦ by rw [Set.indicator_of_notMem (Finset.mem_coe.not.mpr hx), smul_zero]

private lemma dft_sub_dft_of_isPlateauedMod {p r : ℕ} {f : G → ℂ} (hf : IsPlateauedMod p r f)
    (χ₁ χ₂ : AddChar G ℂ) :
    ∃ m : ℤ, AddChar.dft f χ₁ - AddChar.dft f χ₂ = ((p : ℂ) ^ r) * (m : ℂ) := by
  obtain ⟨k, hk⟩ := (isPlateauedMod_def p r f).mp hf
  obtain ⟨m₁, hm₁⟩ := hk χ₁; obtain ⟨m₂, hm₂⟩ := hk χ₂
  exact ⟨m₁ - m₂, by rw [hm₁, hm₂]; push_cast; ring⟩

/-- Under `IsPlateauedOver p r f`, any two Fourier values of `f` differ by a multiple of `p ^ r`.
-/
theorem IsPlateauedOver.dft_sub_dft {p r : ℕ} {f : G → ℂ} (hf : IsPlateauedOver p r f)
    (χ₁ χ₂ : AddChar G ℂ) :
    ∃ m : ℤ, AddChar.dft f χ₁ - AddChar.dft f χ₂ = ((p : ℂ) ^ r) * (m : ℂ) :=
  dft_sub_dft_of_isPlateauedMod ((isPlateauedOver_def p r f).mp hf).2.2.1 χ₁ χ₂

private lemma isPlateauedMod_iff_forall_dvd_sub {p s : ℕ} (hp : 0 < p) {f : G → ℂ}
    {w : AddChar G ℂ → ℤ} (hw : ∀ χ : AddChar G ℂ, AddChar.dft f χ = (w χ : ℂ)) :
    IsPlateauedMod p s f ↔ ∀ χ : AddChar G ℂ, ((p : ℤ) ^ s) ∣ (w χ - w 0) := by
  refine ⟨fun h χ ↦ ?_, fun hdvd ↦ ?_⟩
  · obtain ⟨m, hm⟩ := dft_sub_dft_of_isPlateauedMod h χ 0
    rw [hw χ, hw 0] at hm; exact ⟨m, by exact_mod_cast hm⟩
  · rw [isPlateauedMod_def]; let q : ℤ := (p : ℤ) ^ s
    have hq : 0 < q := pow_pos (Nat.cast_pos.mpr hp) s
    refine ⟨(w 0 % q).toNat, fun χ ↦ ?_⟩; obtain ⟨t, ht⟩ := hdvd χ
    have hk : ((w 0 % q).toNat : ℤ) = w 0 % q := Int.toNat_of_nonneg (Int.emod_nonneg _ hq.ne')
    have hdiv : q * (w 0 / q) + w 0 % q = w 0 := Int.mul_ediv_add_emod (w 0) q
    refine ⟨w 0 / q + t, ?_⟩; rw [hw χ]
    exact_mod_cast (show w χ = _ + q * (w 0 / q + t) by linarith)

private lemma isPlateauedOver_of_int_dft {p r : ℕ} (hp : p.Prime) {f : G → ℂ}
    (hclass : IsClassFunctionOver f) {w : AddChar G ℂ → ℤ}
    (hw : ∀ χ : AddChar G ℂ, AddChar.dft f χ = (w χ : ℂ))
    (hdvd : ∀ χ : AddChar G ℂ, ((p : ℤ) ^ r) ∣ (w χ - w 0))
    (hndvd : ∃ χ : AddChar G ℂ, ¬ (((p : ℤ) ^ (r + 1)) ∣ (w χ - w 0))) :
    IsPlateauedOver p r f := by
  rw [isPlateauedOver_def, isPlateauedMod_iff_forall_dvd_sub hp.pos hw,
    isPlateauedMod_iff_forall_dvd_sub hp.pos hw]; push Not; exact ⟨hp, hclass, hdvd, hndvd⟩

/-- A `p ^ r`-plateaued function has a nonconstant Fourier transform (`∃ χ, dft f χ ≠ dft f 0`).
-/
theorem IsPlateauedOver.exists_dft_ne_dft_zero {p r : ℕ} {f : G → ℂ}
    (hf : IsPlateauedOver p r f) : ∃ χ : AddChar G ℂ, AddChar.dft f χ ≠ AddChar.dft f 0 := by
  obtain ⟨hp, hclass, -, hnmod⟩ := (isPlateauedOver_def p r f).mp hf
  by_contra hconst; push Not at hconst
  obtain ⟨z, hz⟩ := hclass.dft_mem_range_intCast 0; rw [Int.coe_castRingHom] at hz
  have hw : ∀ χ : AddChar G ℂ, AddChar.dft f χ = (z : ℂ) := fun χ ↦ (hconst χ).trans hz.symm
  exact hnmod ((isPlateauedMod_iff_forall_dvd_sub hp.pos (w := fun _ ↦ z) hw).mpr fun _ ↦ by simp)

/-- If the `{0, 1}`-indicator of `S₁ : Finset G` is `p ^ r`-plateaued, then `S₁` is nonempty. -/
theorem IsPlateauedOver.nonempty_of_indicator {p r : ℕ} {S₁ : Finset G}
    (hf : IsPlateauedOver p r ((S₁ : Set G).indicator (1 : G → ℂ))) : S₁.Nonempty := by
  by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty; subst hempty
  obtain ⟨χ, hne⟩ := hf.exists_dft_ne_dft_zero; simp at hne

end PlateauedProperties

private noncomputable def fstStdAddChar (N : ℕ) [NeZero N] (H : Type*) [AddCommGroup H] :
    AddChar (ZMod N × H) ℂ :=
  ⟨fun g ↦ ZMod.stdAddChar g.1, ZMod.stdAddChar.map_zero_eq_one,
    fun a b ↦ ZMod.stdAddChar.map_add_eq_mul a.1 b.1⟩

private lemma fstStdAddChar_one_zero_ne_one {N : ℕ} [NeZero N] (hN : (1 : ZMod N) ≠ 0)
    (H : Type*) [AddCommGroup H] : fstStdAddChar N H (1, 0) ≠ 1 :=
  fun h1 ↦ hN (ZMod.injective_stdAddChar (h1.trans ZMod.stdAddChar.map_zero_eq_one.symm))

private lemma zmodTwo_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide
private lemma zmodTwo_add_one_add_one (x : ZMod 2) : x + 1 + 1 = x := by revert x; decide
private lemma zmodTwo_add_one_ne (x : ZMod 2) : x + 1 ≠ x := by revert x; decide

private lemma prime_exponent_eq {G : Type*} [AddCommGroup G] {p : ℕ} (hp : p.Prime)
    (hnsmul : ∀ g : G, p • g = 0) {g₀ : G} (hg₀ : g₀ ≠ 0) : AddMonoid.exponent G = p := by
  have hdvd := AddMonoid.exponent_dvd_of_forall_nsmul_eq_zero hnsmul
  rcases (Nat.dvd_prime hp).mp hdvd with h1 | hp'
  · exact absurd (by simpa [h1] using AddMonoid.exponent_nsmul_eq_zero g₀) hg₀
  · exact hp'

/-- The four-element cross subset `{(1, 0), (2, 0), (0, 1), (0, 2)}` of `ZMod 3 × ZMod 3`. -/
def example35Set : Set (ZMod 3 × ZMod 3) := {(1, 0), (2, 0), (0, 1), (0, 2)}

theorem example35Set_def :
    example35Set = ({(1, 0), (2, 0), (0, 1), (0, 2)} : Set (ZMod 3 × ZMod 3)) := by rfl

@[simp, grind =]
theorem mem_example35Set_iff (g : ZMod 3 × ZMod 3) :
    g ∈ example35Set ↔ g = (1, 0) ∨ g = (2, 0) ∨ g = (0, 1) ∨ g = (0, 2) := by
  simp [example35Set_def]

private lemma addChar_add_two_nsmul_of_three_nsmul {G : Type*} [AddCommGroup G] {a : G}
    (ha : 3 • a = 0) (χ : AddChar G ℂ) [Decidable (χ a = 1)] :
    χ a + χ (2 • a) = ((if χ a = 1 then (2 : ℤ) else -1 : ℤ) : ℂ) := by
  have hcube : χ a ^ 3 = 1 := by rw [← χ.map_nsmul_eq_pow, ha, χ.map_zero_eq_one]
  rw [χ.map_nsmul_eq_pow]; by_cases h1 : χ a = 1
  · simp [h1]; norm_num
  · simp only [h1, ↓reduceIte, Int.cast_neg, Int.cast_one]
    rcases mul_eq_zero.mp (show (χ a - 1) * (χ a ^ 2 + χ a + 1) = 0 by linear_combination hcube)
      with hsub | hquad
    · exact absurd (sub_eq_zero.mp hsub) h1
    · linear_combination hquad

/-- The `{0, 1}`-indicator of `example35Set` is `3 ^ 1`-plateaued over `ZMod 3 × ZMod 3`. -/
theorem isPlateauedOver_example35Set :
    IsPlateauedOver 3 1 (example35Set.indicator (1 : ZMod 3 × ZMod 3 → ℂ)) := by
  have h3nsmul : ∀ g : ZMod 3 × ZMod 3, 3 • g = 0 := by decide
  have hexp : AddMonoid.exponent (ZMod 3 × ZMod 3) = 3 :=
    prime_exponent_eq Nat.prime_three h3nsmul (g₀ := (1, 0)) (by decide)
  have hclass : IsClassFunctionOver (example35Set.indicator (1 : ZMod 3 × ZMod 3 → ℂ)) := by
    refine isClassFunctionOver_indicator_of_coprime_nsmul_mem fun ℓ hcop x hx ↦ ?_
    rw [← mod_exponent_nsmul, hexp]; rw [hexp] at hcop
    have hne0 : ℓ % 3 ≠ 0 := fun h0 ↦ by
      have h1 : 3 ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) (dvd_refl 3)
      omega
    rcases (by omega : ℓ % 3 = 1 ∨ ℓ % 3 = 2) with h1 | h2
    · simpa [h1] using hx
    · rw [h2]; rcases (mem_example35Set_iff x).mp hx with rfl | rfl | rfl | rfl <;>
        (rw [mem_example35Set_iff]; decide)
  classical
  let w : AddChar (ZMod 3 × ZMod 3) ℂ → ℤ := fun χ ↦
    (if χ (1, 0) = 1 then 2 else -1) + (if χ (0, 1) = 1 then 2 else -1)
  have hw (χ : AddChar (ZMod 3 × ZMod 3) ℂ) :
      AddChar.dft (example35Set.indicator (1 : ZMod 3 × ZMod 3 → ℂ)) χ = (w χ : ℂ) := by
    let F : Finset (ZMod 3 × ZMod 3) := {(1, 0), (2, 0), (0, 1), (0, 2)}
    have hF : (F : Set (ZMod 3 × ZMod 3)) = example35Set := by ext g; simp [F, example35Set_def]
    rw [← hF, dft_indicator_finset]
    have hexpand : ∑ x ∈ F, χ (-x) = (χ (1, 0) + χ (2 • ((1, 0) : ZMod 3 × ZMod 3))) +
        (χ (0, 1) + χ (2 • ((0, 1) : ZMod 3 × ZMod 3))) := by
      change ∑ x ∈ insert (1, 0) (insert (2, 0) (insert (0, 1) {(0, 2)})), χ (-x) = _
      repeat rw [Finset.sum_insert (by decide)]
      rw [Finset.sum_singleton,
        show -((1, 0) : ZMod 3 × ZMod 3) = 2 • ((1, 0) : ZMod 3 × ZMod 3) by decide,
        show -((2, 0) : ZMod 3 × ZMod 3) = (1, 0) by decide,
        show -((0, 1) : ZMod 3 × ZMod 3) = 2 • ((0, 1) : ZMod 3 × ZMod 3) by decide,
        show -((0, 2) : ZMod 3 × ZMod 3) = (0, 1) by decide]; ring
    rw [hexpand, addChar_add_two_nsmul_of_three_nsmul (h3nsmul (1, 0)) χ,
      addChar_add_two_nsmul_of_three_nsmul (h3nsmul (0, 1)) χ]; simp [w]
  refine isPlateauedOver_of_int_dft Nat.prime_three hclass hw (fun χ ↦ ?_) ?_
  · rw [show w 0 = 4 by simp [w]]
    by_cases h1 : χ (1, 0) = 1 <;> by_cases h2 : χ (0, 1) = 1 <;> simp [w, h1, h2]
  · refine ⟨fstStdAddChar 3 (ZMod 3), ?_⟩
    have hne : fstStdAddChar 3 (ZMod 3) (1, 0) ≠ 1 :=
      fstStdAddChar_one_zero_ne_one (by decide) (ZMod 3)
    have h01 : fstStdAddChar 3 (ZMod 3) (0, 1) = 1 := ZMod.stdAddChar.map_zero_eq_one
    rw [show w (fstStdAddChar 3 (ZMod 3)) - w 0 = -3 by simp [w, hne, h01]]; omega

/-- Given `S₁ : Finset H`, the connection set `({1} × S₁) ∪ ({0} × S₁) ∪ {(1, 0)}` in `ZMod 2 × H`.
-/
def thm36Set {H : Type*} [Zero H] (S₁ : Finset H) : Set (ZMod 2 × H) :=
  {g : ZMod 2 × H | (g.1 = 1 ∧ g.2 ∈ S₁) ∨ (g.1 = 0 ∧ g.2 ∈ S₁) ∨ g = (1, 0)}

theorem thm36Set_def {H : Type*} [Zero H] (S₁ : Finset H) : thm36Set S₁ =
    {g : ZMod 2 × H | (g.1 = 1 ∧ g.2 ∈ S₁) ∨ (g.1 = 0 ∧ g.2 ∈ S₁) ∨ g = (1, 0)} := by rfl

@[simp, grind =]
theorem mem_thm36Set_iff {H : Type*} [Zero H] (S₁ : Finset H) (g : ZMod 2 × H) :
    g ∈ thm36Set S₁ ↔ (g.1 = 1 ∧ g.2 ∈ S₁) ∨ (g.1 = 0 ∧ g.2 ∈ S₁) ∨ g = (1, 0) := by rfl

/-- Decidable membership in `thm36Set S₁` when `H` has decidable equality. -/
instance instDecidableMemThm36Set {H : Type*} [Zero H] [DecidableEq H] (S₁ : Finset H) :
    DecidablePred (· ∈ thm36Set S₁) := fun g ↦ decidable_of_iff _ (mem_thm36Set_iff S₁ g).symm

private lemma neg_thm36Set {H : Type*} [AddCommGroup H] {S₁ : Finset H}
    (hSymm : ∀ z ∈ S₁, -z ∈ S₁) : -(thm36Set S₁) = thm36Set S₁ := by
  have hmem : ∀ g ∈ thm36Set S₁, -g ∈ thm36Set S₁ := by
    rintro ⟨x, y⟩ hg; have h1 : (-1 : ZMod 2) = 1 := by decide
    rcases (mem_thm36Set_iff S₁ (x, y)).mp hg with ⟨rfl, hy⟩ | ⟨rfl, hy⟩ | hxy
    · exact Or.inl ⟨h1, hSymm y hy⟩
    · exact Or.inr (Or.inl ⟨by simp, hSymm y hy⟩)
    · rcases Prod.mk.inj hxy with ⟨rfl, rfl⟩
      exact Or.inr (Or.inr (Prod.ext h1 neg_zero))
  ext g; exact ⟨fun hg ↦ by simpa using hmem (-g) (Set.mem_neg.mp hg),
    fun hg ↦ Set.mem_neg.mpr (by simpa using hmem g hg)⟩

/-- Positivity `1 ≤ min r (padicValNat p S₁.card)` when `1 ≤ r`, `p ∣ |S₁|`, and `1_{S₁}` is
`p ^ r`-plateaued. -/
theorem one_le_min_padicValNat_of_isPlateauedOver {H : Type*} [AddCommGroup H] [Fintype H]
    {p r : ℕ} {S₁ : Finset H} (hdvd : p ∣ S₁.card) (hr : 1 ≤ r)
    (hPlat : IsPlateauedOver p r ((S₁ : Set H).indicator (1 : H → ℂ))) :
    1 ≤ min r (padicValNat p S₁.card) := by
  let _ : Fact p.Prime := ⟨((isPlateauedOver_def p r _).mp hPlat).1⟩
  exact le_min hr (Nat.padicValNat_def.symm ▸
    one_le_multiplicity_of_dvd (Finset.card_ne_zero.mpr hPlat.nonempty_of_indicator) hdvd)

private def inrAddChar {H : Type*} [AddCommGroup H] (χ : AddChar (ZMod 2 × H) ℂ) : AddChar H ℂ :=
  ⟨fun h ↦ χ (0, h), χ.map_zero_eq_one, fun a b ↦ by
    rw [show ((0, a + b) : ZMod 2 × H) = (0, a) + (0, b) from Prod.ext (zero_add 0).symm rfl,
      χ.map_add_eq_mul]⟩

private lemma ofReal_addCayleyAdjEig_thm36Set {H : Type*} [AddCommGroup H] [Fintype H]
    {S₁ : Finset H} (h0 : (0 : H) ∉ S₁) (hSymm : ∀ z ∈ S₁, -z ∈ S₁)
    (χ : AddChar (ZMod 2 × H) ℂ) :
    (SimpleGraph.addCayleyAdjEig (thm36Set S₁) χ : ℂ) = χ (1, 0) + (χ (1, 0) + 1) *
      AddChar.dft ((S₁ : Set H).indicator (1 : H → ℂ)) (inrAddChar χ) := by
  classical
  let T : Finset (ZMod 2 × H) :=
    (({1} : Finset (ZMod 2)) ×ˢ S₁) ∪ (({0} : Finset (ZMod 2)) ×ˢ S₁) ∪ {(1, 0)}
  have hTc : (T : Set (ZMod 2 × H)) = thm36Set S₁ := by
    ext ⟨x, y⟩; simp only [T, Finset.coe_union, Finset.coe_product, Finset.coe_singleton,
      Set.mem_union, Set.mem_prod, Set.mem_singleton_iff, mem_thm36Set_iff]; tauto
  have hTs : ∀ s ∈ T, -s ∈ T := fun s hs ↦ by
    rw [← Finset.mem_coe, hTc] at hs ⊢; rw [← neg_thm36Set hSymm]; exact Set.neg_mem_neg.mpr hs
  have hT0 : ((0, 0) : ZMod 2 × H) ∉ T := by rw [← Finset.mem_coe, hTc]; simp [mem_thm36Set_iff, h0]
  have hdisj : Disjoint (({1} : Finset (ZMod 2)) ×ˢ S₁) (({0} : Finset (ZMod 2)) ×ˢ S₁) := by
    rw [Finset.disjoint_left]; intro g hg1 hg0
    have h1 := (Finset.mem_product.mp hg1).1; have h0' := (Finset.mem_product.mp hg0).1
    simp only [Finset.mem_singleton] at h1 h0'; exact absurd (h1.symm.trans h0') (by decide)
  rw [← hTc, SimpleGraph.ofReal_addCayleyAdjEig_finset hTs hT0,
    Finset.sum_union (Finset.disjoint_singleton_right.mpr (by simp [h0])), Finset.sum_singleton,
    Finset.sum_union hdisj, Finset.sum_product, Finset.sum_singleton, Finset.sum_product,
    Finset.sum_singleton]
  have hs1 : ∑ z ∈ S₁, χ (1, z) = χ (1, 0) * ∑ z ∈ S₁, inrAddChar χ z := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ ↦ by
      rw [show ((1, z) : ZMod 2 × H) = (1, 0) + (0, z) by simp, χ.map_add_eq_mul]; rfl
  have hdft : AddChar.dft ((S₁ : Set H).indicator (1 : H → ℂ)) (inrAddChar χ) =
      ∑ z ∈ S₁, inrAddChar χ z := by
    rw [dft_indicator_finset]; exact Finset.sum_bij (fun z _ ↦ -z) (fun z hz ↦ hSymm z hz)
      (fun _ _ _ _ hab ↦ neg_inj.mp hab) (fun b hb ↦ ⟨-b, hSymm b hb, neg_neg b⟩) fun _ _ ↦ rfl
  change (∑ z ∈ S₁, χ (1, z)) + (∑ z ∈ S₁, inrAddChar χ z) + χ (1, 0) = _
  rw [hs1, hdft]; ring

/-- Every Cayley graph `SimpleGraph.addCayley (thm36Set S₁)` built from a loopless coprime-invariant
set `S₁ : Finset H` is integral (`SimpleGraph.IsIntegral`). -/
theorem isIntegral_addCayley_thm36Set {H : Type*} [AddCommGroup H] [Fintype H]
    [DecidableEq H] {S₁ : Finset H} (h0 : (0 : H) ∉ S₁)
    (hInv : ∀ ℓ : ℕ, ℓ.Coprime (AddMonoid.exponent H) → ∀ x ∈ S₁, ℓ • x ∈ S₁) :
    (SimpleGraph.addCayley (thm36Set S₁)).IsIntegral := by
  rw [SimpleGraph.isIntegral_addCayley_iff]; intro χ
  obtain ⟨m, hm⟩ := (isClassFunctionOver_indicator_of_coprime_nsmul_mem
    (S := (S₁ : Set H)) hInv).dft_mem_range_intCast (inrAddChar χ)
  rw [Int.coe_castRingHom] at hm
  have heig :=
    ofReal_addCayleyAdjEig_thm36Set h0 (fun _ hz ↦ neg_mem_of_coprime_nsmul_mem hInv hz) χ
  have h2zero : 2 • ((1, 0) : ZMod 2 × H) = 0 :=
    Prod.ext (by change 2 • (1 : ZMod 2) = 0; decide) (nsmul_zero (M := H) 2)
  rcases addChar_apply_eq_one_or_neg_one_of_two_nsmul h2zero χ with h1 | hm1
  · exact ⟨1 + 2 * m, Complex.ofReal_injective (by rw [heig, h1, ← hm]; push_cast; ring)⟩
  · exact ⟨-1, Complex.ofReal_injective (by rw [hm1] at heig; push_cast; linear_combination -heig)⟩

private lemma quantumWalk_diag_and_shift_of_charFinset_exp {G : Type*} [AddCommGroup G]
    [Fintype G] [DecidableEq G] {S : Set G} [DecidableRel (SimpleGraph.addCayley S).Adj]
    {a : G} (ha : addOrderOf a = 2) {t : ℝ} {γ₀ γ₁ : ℂ}
    (h0 : ∀ χ ∈ charFinset0 a,
      Complex.exp (Complex.I * (t : ℂ) * (SimpleGraph.addCayleyAdjEig S χ : ℂ)) = γ₀)
    (h1 : ∀ χ ∈ charFinset1 a,
      Complex.exp (Complex.I * (t : ℂ) * (SimpleGraph.addCayleyAdjEig S χ : ℂ)) = γ₁) (u : G) :
    (SimpleGraph.addCayley S).quantumWalk t u u = (γ₀ + γ₁) / 2 ∧
      (SimpleGraph.addCayley S).quantumWalk t u (u + a) = (γ₀ - γ₁) / 2 := by
  classical
  obtain ⟨_, h2nsmul⟩ := addOrderOf_eq_two_iff.mp ha
  obtain ⟨hc0, hc1, ⟨k, hk⟩, -⟩ := card_charFinset0_and_charFinset1_of_addOrderOf_eq_two ha
  have hunion := charFinset0_union_charFinset1_of_two_nsmul h2nsmul
  have hdisj := disjoint_charFinset0_charFinset1 a
  have hk_ne : (k : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by have := Fintype.card_pos (α := G); omega : k ≠ 0)
  have hc0_eq : (charFinset0 a).card = k := by omega
  have hc1_eq : (charFinset1 a).card = k := by omega
  have hcard_c : (Fintype.card G : ℂ) = 2 * (k : ℂ) := by exact_mod_cast hk
  refine ⟨?_, ?_⟩
  · rw [SimpleGraph.addCayley_quantumWalk_apply, sub_self]
    simp_rw [AddChar.map_zero_eq_one, mul_one]
    rw [← hunion, Finset.sum_union hdisj]
    have hs0 : ∑ χ ∈ charFinset0 a,
        Complex.exp (Complex.I * (t : ℂ) * (SimpleGraph.addCayleyAdjEig S χ : ℂ)) =
          (k : ℂ) * γ₀ := by
      rw [Finset.sum_congr rfl fun χ hχ ↦ h0 χ hχ, Finset.sum_const, hc0_eq, nsmul_eq_mul]
    have hs1 : ∑ χ ∈ charFinset1 a,
        Complex.exp (Complex.I * (t : ℂ) * (SimpleGraph.addCayleyAdjEig S χ : ℂ)) =
          (k : ℂ) * γ₁ := by
      rw [Finset.sum_congr rfl fun χ hχ ↦ h1 χ hχ, Finset.sum_const, hc1_eq, nsmul_eq_mul]
    rw [hs0, hs1, hcard_c]; field_simp [hk_ne]
  · rw [SimpleGraph.addCayley_quantumWalk_apply', add_sub_cancel_left, ← hunion,
      Finset.sum_union hdisj]
    have hs0 : ∑ χ ∈ charFinset0 a,
        Complex.exp (Complex.I * (t : ℂ) * (SimpleGraph.addCayleyAdjEig S χ : ℂ)) * χ a =
          (k : ℂ) * γ₀ := by
      rw [Finset.sum_congr rfl fun χ hχ ↦ by
        rw [h0 χ hχ, (mem_charFinset0_iff a χ).mp hχ, mul_one],
        Finset.sum_const, hc0_eq, nsmul_eq_mul]
    have hs1 : ∑ χ ∈ charFinset1 a,
        Complex.exp (Complex.I * (t : ℂ) * (SimpleGraph.addCayleyAdjEig S χ : ℂ)) * χ a =
          -((k : ℂ) * γ₁) := by
      rw [Finset.sum_congr rfl fun χ hχ ↦ by
        rw [h1 χ hχ, (mem_charFinset1_iff a χ).mp hχ, mul_neg_one],
        Finset.sum_const, hc1_eq, nsmul_eq_mul, mul_neg]
    rw [hs0, hs1, hcard_c]; field_simp [hk_ne]; ring

/-- Unconditional generalized fractional revival (`SimpleGraph.HasFractionalRevivalAt`) on
`SimpleGraph.addCayley (thm36Set S₁)` at `t = π / p ^ min(r, v_p(|S₁|))` between `(x + 1, y)` and
`(x, y)` for every `(x, y) : ZMod 2 × H`. -/
theorem hasFractionalRevivalAt_thm36Set {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H]
    {p r : ℕ} {S₁ : Finset H} (h0 : (0 : H) ∉ S₁)
    (hInv : ∀ ℓ : ℕ, ℓ.Coprime (AddMonoid.exponent H) → ∀ x ∈ S₁, ℓ • x ∈ S₁)
    (hdvd : p ∣ S₁.card) (hr : 1 ≤ r)
    (hPlat : IsPlateauedOver p r ((S₁ : Set H).indicator (1 : H → ℂ))) (x : ZMod 2) (y : H) :
    let r₀ := min r (padicValNat p S₁.card)
    (SimpleGraph.addCayley (thm36Set S₁)).HasFractionalRevivalAt
      (Complex.cos (Real.pi / (p ^ r₀ : ℕ))) (Complex.I * Complex.sin (Real.pi / (p ^ r₀ : ℕ)))
      (x + 1, y) (x, y) (Real.pi / (p ^ r₀ : ℕ)) := by
  intro r₀
  have hr0 : 1 ≤ r₀ := one_le_min_padicValNat_of_isPlateauedOver hdvd hr hPlat
  have hp : p.Prime := ((isPlateauedOver_def p r _).mp hPlat).1
  have hSymm : ∀ z ∈ S₁, -z ∈ S₁ := fun _ hz ↦ neg_mem_of_coprime_nsmul_mem hInv hz
  set q : ℕ := p ^ r₀
  have hq2 : 2 ≤ q := le_trans hp.two_le (Nat.le_self_pow (by omega : r₀ ≠ 0) p)
  set t : ℝ := Real.pi / (q : ℝ); have htc : (t : ℂ) = Real.pi / (q : ℂ) := by simp [t]
  have ha : addOrderOf ((1, 0) : ZMod 2 × H) = 2 := addOrderOf_eq_two_iff.mpr
    ⟨fun h ↦ absurd (show (1 : ZMod 2) = 0 from congrArg Prod.fst h) (by decide),
      Prod.ext (by change 2 • (1 : ZMod 2) = 0; decide) (nsmul_zero (M := H) 2)⟩
  have hexp0 : ∀ χ ∈ charFinset0 ((1, 0) : ZMod 2 × H),
      Complex.exp (Complex.I * (t : ℂ) * (SimpleGraph.addCayleyAdjEig (thm36Set S₁) χ : ℂ)) =
        Complex.exp (Complex.I * (t : ℂ)) := fun χ hχ ↦ by
    have heig := ofReal_addCayleyAdjEig_thm36Set h0 hSymm χ
    rw [(mem_charFinset0_iff (1, 0) χ).mp hχ] at heig
    obtain ⟨m₁, hm₁⟩ := hPlat.dft_sub_dft (inrAddChar χ) 0
    have hdft0 : AddChar.dft ((S₁ : Set H).indicator (1 : H → ℂ)) 0 = (S₁.card : ℂ) := by
      rw [dft_indicator_finset S₁ 0, Finset.sum_congr rfl fun _ _ ↦ AddChar.zero_apply _,
        Finset.sum_const, nsmul_one]
    rw [hdft0] at hm₁
    obtain ⟨u₁, hu₁⟩ : (q : ℤ) ∣ (p : ℤ) ^ r := by
      exact_mod_cast Nat.pow_dvd_pow p (min_le_left _ _)
    obtain ⟨u₂, hu₂⟩ : (q : ℤ) ∣ (S₁.card : ℤ) := by
      exact_mod_cast dvd_trans (Nat.pow_dvd_pow p (min_le_right r _))
        ⟨Nat.divMaxPow S₁.card p,
          (Nat.divMaxPow_mul_pow_padicValNat p S₁.card).symm.trans (mul_comm _ _)⟩
    have hu1_c : ((p : ℂ) ^ r) = (q : ℂ) * (u₁ : ℂ) := by exact_mod_cast hu₁
    have hu2_c : (S₁.card : ℂ) = (q : ℂ) * (u₂ : ℂ) := by exact_mod_cast hu₂
    have heig_eq : (SimpleGraph.addCayleyAdjEig (thm36Set S₁) χ : ℂ) =
        1 + 2 * (q : ℂ) * ((u₁ * m₁ + u₂ : ℤ) : ℂ) := by
      rw [heig, eq_add_of_sub_eq hm₁, hu1_c, hu2_c]; push_cast; ring
    have hq_c_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [show Complex.I * (t : ℂ) * (SimpleGraph.addCayleyAdjEig (thm36Set S₁) χ : ℂ) =
        Complex.I * (t : ℂ) + ((u₁ * m₁ + u₂ : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
          rw [heig_eq, htc]; field_simp [hq_c_ne],
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hexp1 : ∀ χ ∈ charFinset1 ((1, 0) : ZMod 2 × H),
      Complex.exp (Complex.I * (t : ℂ) * (SimpleGraph.addCayleyAdjEig (thm36Set S₁) χ : ℂ)) =
        Complex.exp (-(Complex.I * (t : ℂ))) := fun χ hχ ↦ by
    have heig := ofReal_addCayleyAdjEig_thm36Set h0 hSymm χ
    rw [(mem_charFinset1_iff (1, 0) χ).mp hχ] at heig
    rw [show (SimpleGraph.addCayleyAdjEig (thm36Set S₁) χ : ℂ) = -1 by linear_combination heig,
      mul_neg_one]
  obtain ⟨hdiag, hshift⟩ :=
    quantumWalk_diag_and_shift_of_charFinset_exp ha hexp0 hexp1 (x + 1, y)
  have hpair : ((x + 1, y) + ((1, 0) : ZMod 2 × H)) = (x, y) :=
    Prod.ext (zmodTwo_add_one_add_one x) (add_zero y)
  rw [hpair] at hshift
  have htrig : (Complex.exp (Complex.I * (t : ℂ)) + Complex.exp (-(Complex.I * (t : ℂ)))) / 2 =
      Complex.cos (t : ℂ) ∧
      (Complex.exp (Complex.I * (t : ℂ)) - Complex.exp (-(Complex.I * (t : ℂ)))) / 2 =
      Complex.I * Complex.sin (t : ℂ) := by
    rw [mul_comm Complex.I (t : ℂ), Complex.exp_mul_I,
      show -((t : ℂ) * Complex.I) = (-(t : ℂ)) * Complex.I by ring, Complex.exp_mul_I,
      Complex.cos_neg, Complex.sin_neg]; exact ⟨by ring, by ring⟩
  rw [htrig.1] at hdiag; rw [htrig.2] at hshift; rw [SimpleGraph.hasFractionalRevivalAt_iff_entries]
  have hsin_pos : 0 < Real.sin t :=
    Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos (by positivity))
      (div_lt_self Real.pi_pos (by exact_mod_cast (by omega : 1 < q)))
  refine ⟨fun heq ↦ zmodTwo_add_one_ne x (congrArg Prod.fst heq), ?_, ?_,
    by simpa [htc] using hdiag, by simpa [htc] using hshift⟩
  · rw [← htc, ← Complex.ofReal_sin]
    exact mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hsin_pos.ne')
  · rw [← htc, ← Complex.ofReal_cos, ← Complex.ofReal_sin, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
      Real.cos_sq_add_sin_sq]

/-- Repaired proper fractional revival (`HasProperFractionalRevivalAt`, `α ≠ 0` and `β ≠ 0`) on
`SimpleGraph.addCayley (thm36Set S₁)` at `t = π / p ^ min(r, v_p(|S₁|))` when `p ^ r₀ ≠ 2`. -/
theorem hasProperFractionalRevivalAt_thm36Set {H : Type*} [AddCommGroup H] [Fintype H]
    [DecidableEq H] {p r : ℕ} {S₁ : Finset H} (h0 : (0 : H) ∉ S₁)
    (hInv : ∀ ℓ : ℕ, ℓ.Coprime (AddMonoid.exponent H) → ∀ x ∈ S₁, ℓ • x ∈ S₁)
    (hdvd : p ∣ S₁.card) (hr : 1 ≤ r)
    (hPlat : IsPlateauedOver p r ((S₁ : Set H).indicator (1 : H → ℂ)))
    (hne2 : p ^ min r (padicValNat p S₁.card) ≠ 2) (x : ZMod 2) (y : H) :
    let r₀ := min r (padicValNat p S₁.card)
    HasProperFractionalRevivalAt (SimpleGraph.addCayley (thm36Set S₁))
      (Complex.cos (Real.pi / (p ^ r₀ : ℕ))) (Complex.I * Complex.sin (Real.pi / (p ^ r₀ : ℕ)))
      (x + 1, y) (x, y) (Real.pi / (p ^ r₀ : ℕ)) := by
  intro r₀; rw [hasProperFractionalRevivalAt_def]
  refine ⟨?_, hasFractionalRevivalAt_thm36Set h0 hInv hdvd hr hPlat x y⟩
  have hr0 : 1 ≤ r₀ := one_le_min_padicValNat_of_isPlateauedOver hdvd hr hPlat
  have hp : p.Prime := ((isPlateauedOver_def p r _).mp hPlat).1
  have h2lt : 2 < p ^ r₀ := Nat.lt_of_le_of_ne
    (le_trans hp.two_le (Nat.le_self_pow (by omega : r₀ ≠ 0) p)) (Ne.symm hne2)
  set t : ℝ := Real.pi / ((p ^ r₀ : ℕ) : ℝ)
  have hcos_pos : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos, div_pos Real.pi_pos (show (0 : ℝ) < (p ^ r₀ : ℕ) by positivity)],
      div_lt_div_of_pos_left Real.pi_pos zero_lt_two (by exact_mod_cast h2lt)⟩
  rw [← show (t : ℂ) = Real.pi / ((p ^ r₀ : ℕ) : ℂ) by simp [t], ← Complex.ofReal_cos]
  exact Complex.ofReal_ne_zero.mpr hcos_pos.ne'

/-- Existence of positive-time proper fractional revival (`HasProperFractionalRevival`) between
`(x + 1, y)` and `(x, y)` on `SimpleGraph.addCayley (thm36Set S₁)` when `p ^ min(r, v_p(|S₁|)) ≠ 2`.
-/
theorem hasProperFractionalRevival_thm36Set {H : Type*} [AddCommGroup H] [Fintype H]
    [DecidableEq H] {p r : ℕ} {S₁ : Finset H} (h0 : (0 : H) ∉ S₁)
    (hInv : ∀ ℓ : ℕ, ℓ.Coprime (AddMonoid.exponent H) → ∀ x ∈ S₁, ℓ • x ∈ S₁)
    (hdvd : p ∣ S₁.card) (hr : 1 ≤ r)
    (hPlat : IsPlateauedOver p r ((S₁ : Set H).indicator (1 : H → ℂ)))
    (hne2 : p ^ min r (padicValNat p S₁.card) ≠ 2) (x : ZMod 2) (y : H) :
    HasProperFractionalRevival (SimpleGraph.addCayley (thm36Set S₁)) (x + 1, y) (x, y) := by
  rw [hasProperFractionalRevival_def]
  have hp : p.Prime := ((isPlateauedOver_def p r _).mp hPlat).1
  exact ⟨_, div_pos Real.pi_pos (Nat.cast_pos.mpr (pow_pos hp.pos _)), _, _,
    hasProperFractionalRevivalAt_thm36Set h0 hInv hdvd hr hPlat hne2 x y⟩

private lemma addCayley_thm36Set_connected {H : Type*} [AddCommGroup H] {S₁ : Finset H}
    (hreachH : ∀ y : H, (SimpleGraph.addCayley (S₁ : Set H)).Reachable 0 y) :
    (SimpleGraph.addCayley (thm36Set S₁)).Connected := by
  let Γ := SimpleGraph.addCayley (thm36Set S₁)
  have hadj {u s : ZMod 2 × H} (hs : s ∈ thm36Set S₁) (hs0 : s ≠ 0) : Γ.Adj u (u + s) := by
    rw [SimpleGraph.addCayley_adj_iff_sub_mem_addCayleyAdjSet, add_sub_cancel_left,
      SimpleGraph.mem_addCayleyAdjSet_iff]; exact ⟨Or.inl hs, hs0⟩
  have hlift {a b : H} (h : (SimpleGraph.addCayley (S₁ : Set H)).Adj a b) (x : ZMod 2) :
      Γ.Adj (x, a) (x, b) := by
    rw [SimpleGraph.addCayley_adj_iff_sub_mem_addCayleyAdjSet,
      SimpleGraph.mem_addCayleyAdjSet_iff] at h ⊢
    refine ⟨?_, fun heq ↦ h.2 (congrArg Prod.snd heq)⟩
    rcases h.1 with hs | hns
    · exact Or.inl (Or.inr (Or.inl ⟨sub_self x, hs⟩))
    · exact Or.inr (Or.inr (Or.inl (by simpa using hns)))
  have hwalk (x : ZMod 2) {a b : H}
      (hr : (SimpleGraph.addCayley (S₁ : Set H)).Reachable a b) : Γ.Reachable (x, a) (x, b) := by
    obtain ⟨w⟩ := hr; induction w with
    | nil => rfl
    | cons hadj_ab _ ih => exact (hlift hadj_ab x).reachable.trans ih
  rw [SimpleGraph.connected_iff_exists_forall_reachable]; refine ⟨(0, 0), fun ⟨x, y⟩ ↦ ?_⟩
  refine (?_ : Γ.Reachable (0, 0) (x, 0)).trans (hwalk x (hreachH y))
  rcases zmodTwo_eq_zero_or_one x with rfl | rfl
  · rfl
  · simpa using (hadj (u := (0, 0)) (s := (1, 0)) (Or.inr (Or.inr rfl))
      (fun h ↦ absurd (show (1 : ZMod 2) = 0 from congrArg Prod.fst h) (by decide))).reachable

/-- Two-element subset `{(1, 0), (0, 1)}` of `ZMod 2 × ZMod 2` witnessing the `p ^ r₀ = 2`
perfect-state-transfer boundary. -/
def counterexample36S1 : Finset (ZMod 2 × ZMod 2) := {(1, 0), (0, 1)}

theorem counterexample36S1_def :
    counterexample36S1 = ({(1, 0), (0, 1)} : Finset (ZMod 2 × ZMod 2)) := by rfl

@[simp, grind =]
theorem mem_counterexample36S1_iff (z : ZMod 2 × ZMod 2) :
    z ∈ counterexample36S1 ↔ z = (1, 0) ∨ z = (0, 1) := by simp [counterexample36S1_def]

/-- Connected boundary counterexample at `p = 2, r = 1` (`p ^ r₀ = 2`) on `H = ZMod 2 × ZMod 2`:
`counterexample36S1` satisfies all standing hypotheses, yet at `t = π / 2` exhibits perfect state
transfer (`α = 0`) rather than `HasProperFractionalRevivalAt`. -/
theorem counterexample_thm36_two :
    ((0, 0) : ZMod 2 × ZMod 2) ∉ counterexample36S1 ∧
      (∀ ℓ : ℕ, ℓ.Coprime (AddMonoid.exponent (ZMod 2 × ZMod 2)) →
        ∀ z ∈ counterexample36S1, ℓ • z ∈ counterexample36S1) ∧
      2 ∣ counterexample36S1.card ∧
      IsPlateauedOver 2 1
        ((counterexample36S1 : Set (ZMod 2 × ZMod 2)).indicator (1 : ZMod 2 × ZMod 2 → ℂ)) ∧
      min 1 (padicValNat 2 counterexample36S1.card) = 1 ∧
      (SimpleGraph.addCayley (thm36Set counterexample36S1)).Connected ∧
      (SimpleGraph.addCayley (thm36Set counterexample36S1)).HasPerfectStateTransferAt
        (1, (0, 0)) (0, (0, 0)) (Real.pi / 2) ∧
      ∀ α β : ℂ, ¬ HasProperFractionalRevivalAt
        (SimpleGraph.addCayley (thm36Set counterexample36S1)) α β
        (1, (0, 0)) (0, (0, 0)) (Real.pi / 2) := by
  have h0 : ((0, 0) : ZMod 2 × ZMod 2) ∉ counterexample36S1 := by decide
  have h2nsmul : ∀ z : ZMod 2 × ZMod 2, 2 • z = 0 := by decide
  have hexp : AddMonoid.exponent (ZMod 2 × ZMod 2) = 2 :=
    prime_exponent_eq Nat.prime_two h2nsmul (g₀ := (1, 0)) (by decide)
  have hInv : ∀ ℓ : ℕ, ℓ.Coprime (AddMonoid.exponent (ZMod 2 × ZMod 2)) →
      ∀ z ∈ counterexample36S1, ℓ • z ∈ counterexample36S1 := fun ℓ hcop z hz ↦ by
    rw [← mod_exponent_nsmul, hexp]; rw [hexp] at hcop
    have hne0 : ℓ % 2 ≠ 0 := fun hm0 ↦ by
      have h1 : 2 ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hm0) (dvd_refl 2)
      omega
    simpa [show ℓ % 2 = 1 by omega] using hz
  have hdvd : 2 ∣ counterexample36S1.card := by decide
  have hPlat : IsPlateauedOver 2 1
      ((counterexample36S1 : Set (ZMod 2 × ZMod 2)).indicator (1 : ZMod 2 × ZMod 2 → ℂ)) := by
    classical
    let w : AddChar (ZMod 2 × ZMod 2) ℂ → ℤ := fun χ ↦
      (if χ (1, 0) = 1 then 1 else -1) + (if χ (0, 1) = 1 then 1 else -1)
    have hw (χ : AddChar (ZMod 2 × ZMod 2) ℂ) : AddChar.dft
        ((counterexample36S1 : Set (ZMod 2 × ZMod 2)).indicator (1 : ZMod 2 × ZMod 2 → ℂ)) χ =
          (w χ : ℂ) := by
      rw [dft_indicator_finset]; change ∑ z ∈ insert (1, 0) {(0, 1)}, χ (-z) = (w χ : ℂ)
      rw [Finset.sum_insert (by decide), Finset.sum_singleton,
        show -((1, 0) : ZMod 2 × ZMod 2) = (1, 0) by decide,
        show -((0, 1) : ZMod 2 × ZMod 2) = (0, 1) by decide]
      obtain (h1 | h1) := addChar_apply_eq_one_or_neg_one_of_two_nsmul (h2nsmul (1, 0)) χ <;>
        obtain (h2 | h2) := addChar_apply_eq_one_or_neg_one_of_two_nsmul (h2nsmul (0, 1)) χ <;>
        dsimp only [w] <;> simp [h1, h2] <;> norm_num
    refine isPlateauedOver_of_int_dft Nat.prime_two
      (isClassFunctionOver_indicator_of_coprime_nsmul_mem hInv) hw (fun χ ↦ ?_) ?_
    · rw [show w 0 = 2 by simp [w]]
      by_cases h1 : χ (1, 0) = 1 <;> by_cases h2 : χ (0, 1) = 1 <;> simp [w, h1, h2]
    · refine ⟨fstStdAddChar 2 (ZMod 2), ?_⟩
      have hne : fstStdAddChar 2 (ZMod 2) (1, 0) ≠ 1 :=
        fstStdAddChar_one_zero_ne_one (by decide) (ZMod 2)
      have h01 : fstStdAddChar 2 (ZMod 2) (0, 1) = 1 := ZMod.stdAddChar.map_zero_eq_one
      rw [show w (fstStdAddChar 2 (ZMod 2)) - w 0 = -2 by simp [w, hne, h01]]; omega
  have hr0 : min 1 (padicValNat 2 counterexample36S1.card) = 1 :=
    le_antisymm (min_le_left _ _) (one_le_min_padicValNat_of_isPlateauedOver hdvd le_rfl hPlat)
  have hConn : (SimpleGraph.addCayley (thm36Set counterexample36S1)).Connected := by
    refine addCayley_thm36Set_connected ?_
    let HΓ := SimpleGraph.addCayley (counterexample36S1 : Set (ZMod 2 × ZMod 2))
    have hadj {u v : ZMod 2 × ZMod 2} (h : v - u ∈ counterexample36S1) (hne : v - u ≠ 0) :
        HΓ.Adj u v := by
      rw [SimpleGraph.addCayley_adj_iff_sub_mem_addCayleyAdjSet,
        SimpleGraph.mem_addCayleyAdjSet_iff]; exact ⟨Or.inl h, hne⟩
    rintro ⟨a, b⟩
    rcases zmodTwo_eq_zero_or_one a with rfl | rfl <;>
      rcases zmodTwo_eq_zero_or_one b with rfl | rfl
    · rfl
    · exact (hadj (by decide) (by decide)).reachable
    · exact (hadj (by decide) (by decide)).reachable
    · exact (hadj (v := (1, 0)) (by decide) (by decide)).reachable.trans
        (hadj (by decide) (by decide)).reachable
  have hFR := hasFractionalRevivalAt_thm36Set h0 hInv hdvd le_rfl hPlat 0 (0, 0)
  dsimp only at hFR; rw [hr0] at hFR
  let Γ := SimpleGraph.addCayley (thm36Set counterexample36S1)
  have hFR2 : Γ.HasFractionalRevivalAt 0 Complex.I (1, (0, 0)) (0, (0, 0)) (Real.pi / 2) := by
    have hc : (Real.pi / ((2 ^ 1 : ℕ) : ℂ)) = ((Real.pi / 2 : ℝ) : ℂ) := by push_cast; ring
    have hcos0 : Complex.cos (Real.pi / ((2 ^ 1 : ℕ) : ℂ)) = 0 := by
      rw [hc, ← Complex.ofReal_cos, Real.cos_pi_div_two, Complex.ofReal_zero]
    have hsin1 : Complex.I * Complex.sin (Real.pi / ((2 ^ 1 : ℕ) : ℂ)) = Complex.I := by
      rw [hc, ← Complex.ofReal_sin, Real.sin_pi_div_two, Complex.ofReal_one, mul_one]
    simpa [show ((2 ^ 1 : ℕ) : ℝ) = 2 by norm_num, hcos0, hsin1] using hFR
  have hPST : Γ.HasPerfectStateTransferAt (1, (0, 0)) (0, (0, 0)) (Real.pi / 2) :=
    (Γ.hasFractionalRevivalAt_zero_iff_hasPerfectStateTransferAt
      (div_pos Real.pi_pos zero_lt_two)).mp ⟨Complex.I, hFR2⟩
  refine ⟨h0, hInv, hdvd, hPlat, hr0, hConn, hPST, fun α β hprop ↦ ?_⟩
  obtain ⟨-, hα, -, -, hwalk, -⟩ := (hasProperFractionalRevivalAt_iff_entries _ _ _ _ _ _).mp hprop
  obtain ⟨-, -, -, hdiag0, -⟩ :=
    (Γ.hasFractionalRevivalAt_iff_entries 0 Complex.I (1, (0, 0)) (0, (0, 0)) (Real.pi / 2)).mp hFR2
  exact hα (hwalk.symm.trans hdiag0)

/-- The six-element unit subset `{1, 2, 4, 5, 7, 8}` of `ZMod 9`. -/
def example37S1 : Finset (ZMod 9) := {1, 2, 4, 5, 7, 8}

theorem example37S1_def : example37S1 = ({1, 2, 4, 5, 7, 8} : Finset (ZMod 9)) := by rfl

@[simp, grind =]
theorem mem_example37S1_iff (y : ZMod 9) :
    y ∈ example37S1 ↔ y = 1 ∨ y = 2 ∨ y = 4 ∨ y = 5 ∨ y = 7 ∨ y = 8 := by simp [example37S1_def]

private lemma mem_example37S1_iff_isUnit (y : ZMod 9) : y ∈ example37S1 ↔ IsUnit y := by
  rw [← ZMod.natCast_zmod_val y, ZMod.isUnit_iff_coprime, Nat.Coprime, ZMod.natCast_zmod_val]
  revert y; decide

private lemma dft_indicator_example37S1_eq (y : ZMod 9) :
    AddChar.dft ((example37S1 : Set (ZMod 9)).indicator (1 : ZMod 9 → ℂ))
      (ZMod.stdAddCharEquiv 9 y) =
        ((if y = 0 then (6 : ℤ) else if y = 3 ∨ y = 6 then -3 else 0 : ℤ) : ℂ) := by
  have hdft : AddChar.dft ((example37S1 : Set (ZMod 9)).indicator (1 : ZMod 9 → ℂ))
      (ZMod.stdAddCharEquiv 9 y) = ZMod.ramanujanSum 9 y := by
    rw [AddChar.dft_apply, ← ZMod.ramanujanSum_neg y, ZMod.ramanujanSum_eq_sum_ite_isUnit]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [ZMod.stdAddCharEquiv_apply, ZMod.stdAddCharHom_apply, smul_eq_mul,
      show (-x) * y = (-y) * x by ring]
    by_cases hx : IsUnit x
    · simp [hx, Set.indicator_of_mem (Finset.mem_coe.mpr ((mem_example37S1_iff_isUnit x).mpr hx))]
    · simp [hx, Set.indicator_of_notMem
        (fun hm ↦ hx ((mem_example37S1_iff_isUnit x).mp (Finset.mem_coe.mp hm)))]
  have hnsq : ¬ Squarefree 9 := fun h ↦ absurd (Nat.isUnit_iff.mp (h 3 ⟨1, rfl⟩)) (by decide)
  have hunit {z : ZMod 9} (hz : z ∈ example37S1) : ZMod.ramanujanSum 9 z = 0 := by
    rw [ZMod.ramanujanSum_of_isUnit ((mem_example37S1_iff_isUnit z).mp hz),
      ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]; simp
  have h0 : ZMod.ramanujanSum 9 0 = 6 := by
    rw [ZMod.ramanujanSum_zero, show Nat.totient 9 = 6 by decide]; norm_num
  have h63 : ZMod.ramanujanSum 9 6 = ZMod.ramanujanSum 9 3 := by
    simpa [show (-(3 : ZMod 9)) = 6 by decide] using ZMod.ramanujanSum_neg (3 : ZMod 9)
  have h3 : ZMod.ramanujanSum 9 3 = -3 := by
    have hsum := ZMod.sum_ramanujanSum 9
    rw [show (Finset.univ : Finset (ZMod 9)) = insert 0 (insert 3 (insert 6 example37S1)) by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_eq_zero fun z hz ↦ hunit hz, h0, h63, ite_eq_right_iff.mpr (by decide)] at hsum
    linear_combination hsum / 2
  rw [hdft]
  rcases (show ∀ z : ZMod 9, z = 0 ∨ z = 3 ∨ z = 6 ∨ z ∈ example37S1 by decide) y with
    rfl | rfl | rfl | hy
  · simp [h0]
  · rw [h3]; simp [show (3 : ZMod 9) ≠ 0 by decide]
  · rw [h63, h3]; simp [show (6 : ZMod 9) ≠ 0 by decide]
  · rw [hunit hy]
    have hy0 : y ≠ 0 := by rintro rfl; revert hy; decide
    have hy36 : ¬ (y = 3 ∨ y = 6) := by rintro (rfl | rfl) <;> revert hy <;> decide
    simp [hy0, hy36]

private lemma example37S1_coprime_nsmul_mem :
    ∀ ℓ : ℕ, ℓ.Coprime (AddMonoid.exponent (ZMod 9)) → ∀ x ∈ example37S1, ℓ • x ∈ example37S1 := by
  have hexp : AddMonoid.exponent (ZMod 9) = 9 :=
    Nat.dvd_antisymm (AddMonoid.exponent_dvd_of_forall_nsmul_eq_zero (by decide))
      ((ZMod.natCast_eq_zero_iff _ 9).mp
        (by simpa using AddMonoid.exponent_nsmul_eq_zero (1 : ZMod 9)))
  intro ℓ hcop x hx; rw [hexp] at hcop; rw [mem_example37S1_iff_isUnit] at hx ⊢; rw [nsmul_eq_mul]
  exact ((ZMod.isUnit_iff_coprime ℓ 9).mpr hcop).mul hx

/-- The `{0, 1}`-indicator of `example37S1` is `3 ^ 1`-plateaued over `ZMod 9`. -/
theorem isPlateauedOver_example37S1 :
    IsPlateauedOver 3 1 ((example37S1 : Set (ZMod 9)).indicator (1 : ZMod 9 → ℂ)) := by
  let valFn : ZMod 9 → ℤ := fun y ↦ if y = 0 then 6 else if y = 3 ∨ y = 6 then -3 else 0
  let w : AddChar (ZMod 9) ℂ → ℤ := fun χ ↦ valFn ((ZMod.stdAddCharEquiv 9).symm χ)
  have hw (χ : AddChar (ZMod 9) ℂ) :
      AddChar.dft ((example37S1 : Set (ZMod 9)).indicator (1 : ZMod 9 → ℂ)) χ = (w χ : ℂ) := by
    conv_lhs => rw [← (ZMod.stdAddCharEquiv 9).apply_symm_apply χ]
    exact dft_indicator_example37S1_eq _
  have hw0 : w 0 = 6 := by dsimp only [w, valFn]; simp
  refine isPlateauedOver_of_int_dft Nat.prime_three
    (isClassFunctionOver_indicator_of_coprime_nsmul_mem example37S1_coprime_nsmul_mem) hw
    (fun χ ↦ ?_) ⟨ZMod.stdAddCharEquiv 9 1, ?_⟩
  · rw [hw0]; dsimp only [w, valFn]
    generalize (ZMod.stdAddCharEquiv 9).symm χ = y; revert y; decide
  · rw [hw0]; dsimp only [w]; rw [(ZMod.stdAddCharEquiv 9).symm_apply_apply 1]
    dsimp only [valFn]; decide

/-- The Cayley graph `SimpleGraph.addCayley (thm36Set example37S1)` on `ZMod 2 × ZMod 9` is
connected. -/
theorem connected_addCayley_example37S1 :
    (SimpleGraph.addCayley (thm36Set example37S1)).Connected := by
  refine addCayley_thm36Set_connected ?_
  let HΓ := SimpleGraph.addCayley (example37S1 : Set (ZMod 9))
  have hnat : ∀ k : ℕ, HΓ.Reachable 0 (k : ZMod 9) := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      refine ih.trans (SimpleGraph.Adj.reachable ?_)
      rw [SimpleGraph.addCayley_adj_iff_sub_mem_addCayleyAdjSet,
        SimpleGraph.mem_addCayleyAdjSet_iff, Nat.cast_add_one, add_sub_cancel_left]
      exact ⟨Or.inl (by decide), by decide⟩
  exact fun y ↦ by simpa [ZMod.natCast_zmod_val] using hnat y.val

/-- Proper fractional revival (`HasProperFractionalRevivalAt`) on
`SimpleGraph.addCayley (thm36Set example37S1)` at `t = π / 3` with amplitudes `(1 / 2, i √3 / 2)`.
-/
theorem hasProperFractionalRevivalAt_example37S1 (x : ZMod 2) (y : ZMod 9) :
    HasProperFractionalRevivalAt (SimpleGraph.addCayley (thm36Set example37S1))
      (1 / 2) (Complex.I * (Real.sqrt 3 / 2)) (x + 1, y) (x, y) (Real.pi / 3) := by
  have hdvd : 3 ∣ example37S1.card := by decide
  have hr0 : min 1 (padicValNat 3 example37S1.card) = 1 :=
    le_antisymm (min_le_left _ _)
      (one_le_min_padicValNat_of_isPlateauedOver hdvd le_rfl isPlateauedOver_example37S1)
  have hFR := hasProperFractionalRevivalAt_thm36Set (by decide) example37S1_coprime_nsmul_mem hdvd
    le_rfl isPlateauedOver_example37S1 (by rw [hr0]; decide) x y
  dsimp only at hFR; rw [hr0] at hFR
  have hc : (Real.pi / ((3 ^ 1 : ℕ) : ℂ)) = ((Real.pi / 3 : ℝ) : ℂ) := by push_cast; ring
  have hcos : Complex.cos (Real.pi / ((3 ^ 1 : ℕ) : ℂ)) = (1 / 2 : ℂ) := by
    rw [hc, ← Complex.ofReal_cos, Real.cos_pi_div_three]; push_cast; ring
  have hsin : Complex.I * Complex.sin (Real.pi / ((3 ^ 1 : ℕ) : ℂ)) =
      Complex.I * (Real.sqrt 3 / 2) := by
    rw [hc, ← Complex.ofReal_sin, Real.sin_pi_div_three]; push_cast; ring
  have htr : Real.pi / ((3 ^ 1 : ℕ) : ℝ) = Real.pi / 3 := by norm_num
  rwa [hcos, hsin, htr] at hFR

/-- Complete block-diagonal evaluation of the quantum walk transition matrix
`(SimpleGraph.addCayley (thm36Set example37S1)).quantumWalk (Real.pi / 3)`. -/
theorem quantumWalk_example37S1_pi_div_three (u v : ZMod 2 × ZMod 9) :
    (SimpleGraph.addCayley (thm36Set example37S1)).quantumWalk (Real.pi / 3) u v =
      if v = u then (1 / 2 : ℂ)
      else if v = (u.1 + 1, u.2) then Complex.I * (Real.sqrt 3 / 2) else 0 := by
  let Γ := SimpleGraph.addCayley (thm36Set example37S1)
  have hprop := hasProperFractionalRevivalAt_example37S1 (u.1 + 1) u.2
  rw [show (u.1 + 1 + 1, u.2) = u from Prod.ext (zmodTwo_add_one_add_one u.1) rfl] at hprop
  have hcol := congrArg (fun f : ZMod 2 × ZMod 9 → ℂ ↦ f v)
    ((Γ.hasFractionalRevivalAt_def (1 / 2) (Complex.I * (Real.sqrt 3 / 2))
      u (u.1 + 1, u.2) (Real.pi / 3)).mp hprop.hasFractionalRevivalAt).2.2.2
  rw [Matrix.mulVec_single_one, Matrix.col_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul, ← SimpleGraph.quantumWalk_apply_comm] at hcol
  rw [hcol]
  by_cases hvu : v = u
  · subst hvu
    simp [Pi.single_eq_same, Pi.single_eq_of_ne
      (fun heq : v = (v.1 + 1, v.2) ↦ zmodTwo_add_one_ne v.1 (congrArg Prod.fst heq).symm)]
  · by_cases hv1 : v = (u.1 + 1, u.2)
    · subst hv1; simp [hvu, Pi.single_eq_same]
    · simp [hvu, hv1]

/-- Refutation of the `(-1 / 2, √3 / 2)` amplitude pair on
`SimpleGraph.addCayley (thm36Set example37S1)` at `t = π / 3`. -/
theorem not_hasFractionalRevivalAt_example37S1_neg_half :
    ¬ (SimpleGraph.addCayley (thm36Set example37S1)).HasFractionalRevivalAt
      (-1 / 2) (Real.sqrt 3 / 2) (0, 0) (1, 0) (Real.pi / 3) := by
  intro hfr
  obtain ⟨-, -, -, hdiag, -⟩ :=
    ((SimpleGraph.addCayley (thm36Set example37S1)).hasFractionalRevivalAt_iff_entries
      (-1 / 2) (Real.sqrt 3 / 2) (0, 0) (1, 0) (Real.pi / 3)).mp hfr
  have hwalk := quantumWalk_example37S1_pi_div_three (0, 0) (0, 0)
  rw [ite_eq_left rfl] at hwalk
  have heq : (1 / 2 : ℂ) = (-1 / 2 : ℂ) := hwalk.symm.trans hdiag
  norm_num at heq

end Papers.arxiv_2208_05107
