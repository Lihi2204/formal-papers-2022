module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Michael E. Zieve,
"A note on the paper arXiv:2207.13335", arXiv:2208.01601 (v1),
https://arxiv.org/abs/2208.01601. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.FieldTheory.Finite.PermutationPolynomial
public import TauCeti.FieldTheory.Finite.RootsOfUnity

/-!
# Multiplicative Subgroup Reduction for Niho-Type Permutation Polynomials

This module formalizes the multiplicative-subgroup reduction infrastructure for permutation
polynomials of the form $f(X) = X^r A(X^{q - 1})$ over a quadratic finite field $F$ of cardinality
$q^2$, reducing bijectivity on $F$ to bijectivity of the associated polynomial
$g(X) = X^r A(X)^{q - 1}$ on the unit-circle subgroup $\mu_{q + 1} = \{u \in F \mid u^{q + 1} = 1\}$
together with the coprimality condition $\gcd(r, q - 1) = 1$:

1. **Quadratic finite-field and $\mu_{q + 1}$ infrastructure**: prime-power order $q \ge 2$ whenever
   $|F| = q^2$, identification of $\{u \in F \mid u^n = 1\}$ ($n \neq 0$) with the image of
   `rootsOfUnity n F`, exact cardinality $|\{u \in F \mid u^{q + 1} = 1\}| = q + 1$, surjectivity of
   $x \mapsto x^{q - 1}$ from $F \setminus \{0\}$ onto $\mu_{q + 1}$, and Laurent-polynomial unit
   evaluation for $T^r A(T)^n$.
2. **Niho-type permutation polynomial class $\mathcal{F}_q$**: the set
   `Papers.arxiv_2208_01601.nihoPermClass` of permutation polynomials over $F$ expressible as
   $X^r A(X^{q - 1})$ with $r > 0$.
3. **Multiplicative subgroup criterion (Zieve's lemma)**: for $|F| = q^2$ and $r > 0$,
   $X^r A(X^{q - 1})$ permutes $F$ if and only if $\gcd(r, q - 1) = 1$ and $X^r A(X)^{q - 1}$
   permutes $\{u \in F \mid u^{q + 1} = 1\}$, both over an arbitrary finite field of cardinality
   $q^2$ and specialized to `GaloisField p (2 * k)`.
4. **Right-composition monomial reduction modulo $X^n - X$**: if $f$ permutes a finite field $F$ of
   cardinality $n$ and $e > 0$ satisfies $\gcd(e, n - 1) = 1$, then $(f(X^e)) \bmod (X^n - X)$
   permutes $F$.
5. **Hypothesis-sharpness counterexamples**: explicit counterexamples over `GaloisField 2 4` and
   `GaloisField 2 2` demonstrating that neither $\gcd(r, q - 1) = 1$ nor bijectivity of
   $X^r A(X)^{q - 1}$ on $\mu_{q + 1}$ can be omitted.

## Main declarations

- `Papers.arxiv_2208_01601.two_le_of_natCard_eq_sq`,
  `Papers.arxiv_2208_01601.isPrimePow_of_natCard_eq_sq`: arithmetic properties $2 \le q$ and
  `IsPrimePow q` from `Nat.card F = q ^ 2`.
- `Papers.arxiv_2208_01601.coe_image_rootsOfUnity_eq`,
  `Papers.arxiv_2208_01601.natCard_pow_add_one_eq_one`,
  `Papers.arxiv_2208_01601.surjOn_pow_sub_one_unitCircle`,
  `Papers.arxiv_2208_01601.smeval_T_zpow_mul_toLaurent_pow`: unit-circle carrier, exact
  cardinality $q + 1$, surjectivity of $x \mapsto x^{q - 1}$ onto $\mu_{q + 1}$, and Laurent
  monomial-power unit evaluation.
- `Papers.arxiv_2208_01601.nihoPermClass`, `Papers.arxiv_2208_01601.nihoPermClass_def`,
  `Papers.arxiv_2208_01601.mem_nihoPermClass_iff`,
  `Papers.arxiv_2208_01601.X_pow_mul_comp_X_pow_sub_one_mem_nihoPermClass_iff`: the class
  $\mathcal{F}_q$ of permutation polynomials of the form $X^r A(X^{q - 1})$ ($r > 0$).
- `Papers.arxiv_2208_01601.isPermutation_X_pow_mul_comp_X_pow_sub_one_iff`,
  `Papers.arxiv_2208_01601.isPermutation_X_pow_mul_comp_X_pow_sub_one_iff_galoisField`:
  reduction of permutation polynomials $X^r A(X^{q - 1})$ over $\mathbb{F}_{q^2}$ to permutations
  of $\mu_{q + 1}$.
- `Papers.arxiv_2208_01601.isPermutation_comp_X_pow_modByMonic`: right-composition with $X^e$
  ($\gcd(e, n - 1) = 1$) reduced modulo $X^n - X$ preserves `Polynomial.IsPermutation`.
- `Papers.arxiv_2208_01601.bijOn_and_not_coprime_and_not_isPermutation_galoisField_two_four`,
  `Papers.arxiv_2208_01601.coprime_and_not_bijOn_and_not_isPermutation_galoisField_two_two`:
  concrete sharpness counterexamples on `GaloisField 2 4` and `GaloisField 2 2`.

## Source correspondence

- `main.tex`:
  - Line 91 (inline definition of the class $\mathcal{F}_q$):
    `Papers.arxiv_2208_01601.nihoPermClass`, `Papers.arxiv_2208_01601.nihoPermClass_def`,
    `Papers.arxiv_2208_01601.mem_nihoPermClass_iff`,
    `Papers.arxiv_2208_01601.X_pow_mul_comp_X_pow_sub_one_mem_nihoPermClass_iff`.
  -  (lines 98–100, Zieve's subgroup reduction lemma):
    `Papers.arxiv_2208_01601.two_le_of_natCard_eq_sq`,
    `Papers.arxiv_2208_01601.isPrimePow_of_natCard_eq_sq`,
    `Papers.arxiv_2208_01601.coe_image_rootsOfUnity_eq`,
    `Papers.arxiv_2208_01601.natCard_pow_add_one_eq_one`,
    `Papers.arxiv_2208_01601.surjOn_pow_sub_one_unitCircle`,
    `Papers.arxiv_2208_01601.smeval_T_zpow_mul_toLaurent_pow`,
    `Papers.arxiv_2208_01601.isPermutation_X_pow_mul_comp_X_pow_sub_one_iff`,
    `Papers.arxiv_2208_01601.isPermutation_X_pow_mul_comp_X_pow_sub_one_iff_galoisField`,
    `Papers.arxiv_2208_01601.bijOn_and_not_coprime_and_not_isPermutation_galoisField_two_four`,
    `Papers.arxiv_2208_01601.coprime_and_not_bijOn_and_not_isPermutation_galoisField_two_two`.
  - Line 157 (right-composition with $X^e$ for $\gcd(e, q^2 - 1) = 1$ reduced modulo $X^{q^2} - X$):
    `Papers.arxiv_2208_01601.isPermutation_comp_X_pow_modByMonic`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_01601

open Polynomial

section UnitCircleInfrastructure

/-- If a finite field $F$ has cardinality $q^2$, then $2 \le q$. -/
theorem two_le_of_natCard_eq_sq {F : Type*} [Field F] [Finite F] {q : ℕ}
    (hq : Nat.card F = q ^ 2) : 2 ≤ q := by
  have hcard : 1 < Nat.card F := Finite.one_lt_card
  rw [hq] at hcard
  rcases q with _ | _ | q
  · simp at hcard
  · simp at hcard
  · omega

/-- If a finite field $F$ has cardinality $q^2$, then $q$ is a prime power. -/
theorem isPrimePow_of_natCard_eq_sq {F : Type*} [Field F] [Finite F] {q : ℕ}
    (hq : Nat.card F = q ^ 2) : IsPrimePow q := by
  let := Fintype.ofFinite F
  have hcard : IsPrimePow (q ^ 2) := by
    rw [← hq, Nat.card_eq_fintype_card]
    exact FiniteField.isPrimePow_card F
  have hq2 : 2 ≤ q := two_le_of_natCard_eq_sq hq
  exact hcard.dvd ⟨q, sq q⟩ (by omega)

/-- Over any field $F$ and nonzero $n \in \mathbb{N}$, the coercion image of `rootsOfUnity n F` in
$F$ is precisely $\{u \in F \mid u^n = 1\}$. -/
theorem coe_image_rootsOfUnity_eq (F : Type*) [Field F] (n : ℕ) [NeZero n] :
    ((↑) : Fˣ → F) '' (rootsOfUnity n F : Set Fˣ) = {u : F | u ^ n = 1} := by
  ext u
  simp only [Set.mem_image, SetLike.mem_coe, mem_rootsOfUnity, Set.mem_ofPred_eq]
  refine ⟨?_, fun hu ↦ ?_⟩
  · rintro ⟨v, hv, rfl⟩
    rw [← Units.val_pow_eq_pow_val, hv, Units.val_one]
  · have hu0 : u ≠ 0 := by
      rintro rfl
      rw [zero_pow (NeZero.ne n)] at hu
      exact zero_ne_one hu
    exact ⟨Units.mk0 u hu0, Units.ext (by simpa using hu), rfl⟩

/-- In a finite field $F$ of cardinality $q^2$, the unit-circle subgroup
$\{u \in F \mid u^{q + 1} = 1\}$ has cardinality $q + 1$. -/
theorem natCard_pow_add_one_eq_one {F : Type*} [Field F] [Finite F] {q : ℕ}
    (hq : Nat.card F = q ^ 2) : Nat.card {u : F | u ^ (q + 1) = 1} = q + 1 := by
  have hdvd : q + 1 ∣ Nat.card F - 1 := by
    rw [hq, show q ^ 2 - 1 = (q + 1) * (q - 1) from Nat.sq_sub_sq q 1]
    exact dvd_mul_right (q + 1) (q - 1)
  have : HasEnoughRootsOfUnity F (q + 1) :=
    TauCeti.hasEnoughRootsOfUnity_of_dvd_natCard_sub_one hdvd
  rw [← coe_image_rootsOfUnity_eq F (q + 1)]
  exact (Nat.card_congr (Equiv.Set.image ((↑) : Fˣ → F) (rootsOfUnity (q + 1) F : Set Fˣ)
    Units.val_injective).symm).trans (HasEnoughRootsOfUnity.natCard_rootsOfUnity F (q + 1))

private lemma pow_sub_one_mem_unitCircle {F : Type*} [Field F] [Finite F] {q : ℕ}
    (hq : Nat.card F = q ^ 2) {x : F} (hx : x ≠ 0) :
    (x ^ (q - 1)) ^ (q + 1) = 1 := by
  let := Fintype.ofFinite F
  rw [← pow_mul, mul_comm, ← Nat.sq_sub_sq q 1, Nat.one_pow, ← hq, Nat.card_eq_fintype_card]
  exact FiniteField.pow_card_sub_one_eq_one x hx

/-- Over a finite field $F$ of cardinality $q^2$, the $(q - 1)$-st power map $x \mapsto x^{q - 1}$
maps $F \setminus \{0\}$ surjectively onto $\{u \in F \mid u^{q + 1} = 1\}$. -/
theorem surjOn_pow_sub_one_unitCircle {F : Type*} [Field F] [Finite F] {q : ℕ}
    (hq : Nat.card F = q ^ 2) :
    Set.SurjOn (fun x : F ↦ x ^ (q - 1)) {x : F | x ≠ 0} {u : F | u ^ (q + 1) = 1} := by
  intro u hu
  simp only [Set.mem_ofPred_eq] at hu
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [zero_pow (Nat.succ_ne_zero q)] at hu
    exact zero_ne_one hu
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic Fˣ)
  let v : Fˣ := Units.mk0 u hu0
  have hv_mem : v ∈ Subgroup.zpowers g := hg.symm ▸ Subgroup.mem_top v
  obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp hv_mem
  have hord : orderOf g = (q - 1) * (q + 1) := by
    rw [orderOf_eq_card_of_zpowers_eq_top hg, Nat.card_units, hq, mul_comm]
    exact Nat.sq_sub_sq q 1
  have hzpow : g ^ (z * ((q + 1 : ℕ) : ℤ)) = 1 := by
    rw [zpow_mul, hz, zpow_natCast]
    exact Units.ext (by simpa [v] using hu)
  have hdvd_prod : (((q - 1 : ℕ) : ℤ) * ((q + 1 : ℕ) : ℤ)) ∣ z * ((q + 1 : ℕ) : ℤ) := by
    have hd := orderOf_dvd_iff_zpow_eq_one.mpr hzpow
    rwa [hord, Nat.cast_mul] at hd
  have hdvd : ((q - 1 : ℕ) : ℤ) ∣ z :=
    (mul_dvd_mul_iff_right (by positivity : ((q + 1 : ℕ) : ℤ) ≠ 0)).mp hdvd_prod
  rcases hdvd with ⟨k, rfl⟩
  let w : Fˣ := g ^ k
  refine ⟨(w : F), w.ne_zero, ?_⟩
  have hw : w ^ (q - 1) = v := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, hz]
  exact congrArg Units.val hw

/-- Evaluating the Laurent polynomial $T^r \cdot A(T)^n$ ($r \in \mathbb{Z}$, $n \in \mathbb{N}$)
at a unit $u \in R^\times$ over a commutative semiring $R$ yields $u^r \cdot A(u)^n$. -/
theorem smeval_T_zpow_mul_toLaurent_pow {R : Type*} [CommSemiring R] (r : ℤ) (n : ℕ) (A : R[X])
    (u : Rˣ) :
    (LaurentPolynomial.T r * A.toLaurent ^ n).smeval u = (u ^ r).val * (A.eval u.val) ^ n := by
  rw [← LaurentPolynomial.eval₂_eq_smeval (R := R) (S := R), map_mul, map_pow,
    LaurentPolynomial.eval₂_T, LaurentPolynomial.eval₂_toLaurent]
  rfl

end UnitCircleInfrastructure

section NihoPermClass

/-- The class $\mathcal{F}_q$ of permutation polynomials over a semiring $F$ expressible in the form
$X^r A(X^{q - 1})$ with $r > 0$ and $A \in F[X]$. -/
def nihoPermClass (F : Type*) [Semiring F] (q : ℕ) : Set F[X] :=
  {f : F[X] | f.IsPermutation ∧ ∃ r > 0, ∃ A : F[X], f = X ^ r * A.comp (X ^ (q - 1))}

/-- Definitional unfolding of `Papers.arxiv_2208_01601.nihoPermClass`. -/
theorem nihoPermClass_def (F : Type*) [Semiring F] (q : ℕ) :
    nihoPermClass F q =
      {f : F[X] | f.IsPermutation ∧ ∃ r > 0, ∃ A : F[X], f = X ^ r * A.comp (X ^ (q - 1))} := by
  rfl

/-- Membership characterization for `Papers.arxiv_2208_01601.nihoPermClass`. -/
@[simp, grind =]
theorem mem_nihoPermClass_iff {F : Type*} [Semiring F] {q : ℕ} {f : F[X]} :
    f ∈ nihoPermClass F q ↔
      f.IsPermutation ∧ ∃ r > 0, ∃ A : F[X], f = X ^ r * A.comp (X ^ (q - 1)) := by
  rfl

end NihoPermClass

section SubgroupReduction

private lemma eval_X_pow_mul_comp_pow_sub_one {R : Type*} [CommSemiring R] (r m : ℕ) (A : R[X])
    (x : R) :
    ((X ^ r * A.comp (X ^ m)).eval x) ^ m = (X ^ r * A ^ m).eval (x ^ m) := by
  simp only [eval_mul, eval_pow, eval_X, eval_comp]
  rw [mul_pow, ← pow_mul, mul_comm r m, pow_mul]

private lemma bijOn_of_mapsTo_of_surjOn {α : Type*} [Finite α] {s : Set α} {φ : α → α}
    (hmaps : Set.MapsTo φ s s) (hsurj : Set.SurjOn φ s s) : Set.BijOn φ s s := by
  have hrestrict_surj : Function.Surjective (hmaps.restrict φ s s) := by
    rintro ⟨v, hv⟩
    obtain ⟨u, hu, huv⟩ := hsurj hv
    exact ⟨⟨u, hu⟩, Subtype.ext huv⟩
  have hrestrict_inj : Function.Injective (hmaps.restrict φ s s) :=
    (Finite.surjective_iff_bijective.mp hrestrict_surj).1
  exact ⟨hmaps, fun u₁ hu₁ u₂ hu₂ heq ↦
    congrArg Subtype.val (@hrestrict_inj ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ (Subtype.ext heq)), hsurj⟩

/-- Over a finite field $F$ of cardinality $q^2$ and for any positive integer $r > 0$ and
$A \in F[X]$, the polynomial $X^r A(X^{q - 1})$ permutes $F$ if and only if $\gcd(r, q - 1) = 1$
and $X^r A(X)^{q - 1}$ permutes $\{u \in F \mid u^{q + 1} = 1\}$. -/
theorem isPermutation_X_pow_mul_comp_X_pow_sub_one_iff
    {F : Type*} [Field F] [Finite F] {q r : ℕ} (hq : Nat.card F = q ^ 2) (hr : 0 < r)
    (A : F[X]) :
    (X ^ r * A.comp (X ^ (q - 1))).IsPermutation ↔
      r.Coprime (q - 1) ∧
        Set.BijOn (fun u : F ↦ (X ^ r * A ^ (q - 1)).eval u)
          {u : F | u ^ (q + 1) = 1} {u : F | u ^ (q + 1) = 1} := by
  set f : F[X] := X ^ r * A.comp (X ^ (q - 1))
  set g : F[X] := X ^ r * A ^ (q - 1)
  set U : Set F := {u : F | u ^ (q + 1) = 1}
  have hq2 : 2 ≤ q := two_le_of_natCard_eq_sq hq
  have hqm1_ne : q - 1 ≠ 0 := by omega
  have hf0 : f.eval 0 = 0 := by simp [f, zero_pow hr.ne']
  have hfg : ∀ x : F, (f.eval x) ^ (q - 1) = g.eval (x ^ (q - 1)) :=
    eval_X_pow_mul_comp_pow_sub_one r (q - 1) A
  refine ⟨fun hf ↦ ?_, fun ⟨hcop, hbij⟩ ↦ ?_⟩
  · rw [Polynomial.isPermutation_iff] at hf
    have hf_ne0 : ∀ {x : F}, x ≠ 0 → f.eval x ≠ 0 := fun hx hfx0 ↦
      hx (hf.1 (hfx0.trans hf0.symm))
    refine ⟨?_, ?_⟩
    · by_contra hnotcop
      let d : ℕ := r.gcd (q - 1)
      have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left (q - 1) hr
      have hd_ne1 : d ≠ 1 := hnotcop
      have hd_gt1 : 1 < d := by omega
      have hd_dvd_card : d ∣ Nat.card F - 1 := by
        rw [hq, show q ^ 2 - 1 = (q + 1) * (q - 1) from Nat.sq_sub_sq q 1]
        exact (Nat.gcd_dvd_right r (q - 1)).trans (dvd_mul_left (q - 1) (q + 1))
      obtain ⟨ζ, hζ⟩ := TauCeti.exists_isPrimitiveRoot_of_dvd_natCard_sub_one hd_dvd_card
      have hζ_ne1 : ζ ≠ 1 := hζ.ne_one hd_gt1
      have hζ_r : ζ ^ r = 1 := (hζ.pow_eq_one_iff_dvd r).mpr (Nat.gcd_dvd_left r (q - 1))
      have hζ_q : ζ ^ (q - 1) = 1 :=
        (hζ.pow_eq_one_iff_dvd (q - 1)).mpr (Nat.gcd_dvd_right r (q - 1))
      have heval_eq : f.eval ζ = f.eval 1 := by
        simp [f, hζ_r, hζ_q]
      exact hζ_ne1 (hf.1 heval_eq)
    · refine bijOn_of_mapsTo_of_surjOn (fun u hu ↦ ?_) (fun v hv ↦ ?_)
      · obtain ⟨x, hx0, rfl⟩ := surjOn_pow_sub_one_unitCircle hq hu
        dsimp only
        rw [← hfg x]
        exact pow_sub_one_mem_unitCircle hq (hf_ne0 hx0)
      · obtain ⟨y, hy0, rfl⟩ := surjOn_pow_sub_one_unitCircle hq hv
        obtain ⟨x, hx⟩ := hf.2 y
        have hx0 : x ≠ 0 := by
          rintro rfl
          exact hy0 (hx.symm.trans hf0)
        refine ⟨x ^ (q - 1), pow_sub_one_mem_unitCircle hq hx0, ?_⟩
        dsimp only at hx ⊢
        rw [← hfg x, hx]
  · rw [Polynomial.isPermutation_iff_injective]
    have h0_notMem : (0 : F) ∉ U := by
      simp [U, zero_pow (Nat.succ_ne_zero q)]
    have hA_ne0 : ∀ {u : F}, u ∈ U → A.eval u ≠ 0 := by
      intro u hu hAu
      have hg0 : g.eval u = 0 := by
        simp [g, hAu, zero_pow hqm1_ne]
      exact h0_notMem (hg0 ▸ hbij.mapsTo hu)
    have hf_ne0 : ∀ {x : F}, x ≠ 0 → f.eval x ≠ 0 := by
      intro x hx
      have hu : x ^ (q - 1) ∈ U := pow_sub_one_mem_unitCircle hq hx
      simp only [f, eval_mul, eval_pow, eval_X, eval_comp]
      exact mul_ne_zero (pow_ne_zero r hx) (hA_ne0 hu)
    intro x₁ x₂ hfeq
    have hfeq' : f.eval x₁ = f.eval x₂ := hfeq
    by_cases hx₁ : x₁ = 0
    · subst hx₁
      symm
      by_contra hx₂
      exact hf_ne0 hx₂ (hfeq'.symm.trans hf0)
    · have hx₂ : x₂ ≠ 0 := by
        rintro rfl
        exact hf_ne0 hx₁ (hfeq'.trans hf0)
      have hu₁ : x₁ ^ (q - 1) ∈ U := pow_sub_one_mem_unitCircle hq hx₁
      have hu₂ : x₂ ^ (q - 1) ∈ U := pow_sub_one_mem_unitCircle hq hx₂
      have hgeq : g.eval (x₁ ^ (q - 1)) = g.eval (x₂ ^ (q - 1)) := by
        rw [← hfg x₁, ← hfg x₂, hfeq']
      have hueq : x₁ ^ (q - 1) = x₂ ^ (q - 1) := hbij.injOn hu₁ hu₂ hgeq
      have hpow_r : x₁ ^ r = x₂ ^ r := by
        have hmul : x₁ ^ r * A.eval (x₁ ^ (q - 1)) = x₂ ^ r * A.eval (x₁ ^ (q - 1)) := by
          simpa [f, hueq] using hfeq'
        exact mul_right_cancel₀ (hA_ne0 hu₁) hmul
      let w : Fˣ := Units.mk0 x₁ hx₁ * (Units.mk0 x₂ hx₂)⁻¹
      have hw_r : w ^ r = 1 := by
        ext
        simp [w, mul_pow, inv_pow, hpow_r, pow_ne_zero r hx₂]
      have hw_q : w ^ (q - 1) = 1 := by
        ext
        simp [w, mul_pow, inv_pow, hueq, pow_ne_zero (q - 1) hx₂]
      have hord_dvd : orderOf w ∣ 1 := by
        rw [← hcop.gcd_eq_one]
        exact Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hw_r) (orderOf_dvd_of_pow_eq_one hw_q)
      have hw1 : w = 1 := orderOf_eq_one_iff.mp (Nat.dvd_one.mp hord_dvd)
      exact congrArg Units.val (mul_inv_eq_one.mp hw1)

/-- Over a finite field $F$ of cardinality $q^2$ and for $r > 0$, the polynomial
$X^r A(X^{q - 1})$ belongs to `Papers.arxiv_2208_01601.nihoPermClass F q` if and only if
$\gcd(r, q - 1) = 1$ and $X^r A(X)^{q - 1}$ permutes $\{u \in F \mid u^{q + 1} = 1\}$. -/
theorem X_pow_mul_comp_X_pow_sub_one_mem_nihoPermClass_iff
    {F : Type*} [Field F] [Finite F] {q r : ℕ} (hq : Nat.card F = q ^ 2) (hr : 0 < r)
    (A : F[X]) :
    X ^ r * A.comp (X ^ (q - 1)) ∈ nihoPermClass F q ↔
      r.Coprime (q - 1) ∧
        Set.BijOn (fun u : F ↦ (X ^ r * A ^ (q - 1)).eval u)
          {u : F | u ^ (q + 1) = 1} {u : F | u ^ (q + 1) = 1} := by
  rw [mem_nihoPermClass_iff, isPermutation_X_pow_mul_comp_X_pow_sub_one_iff hq hr A]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, r, hr, A, rfl⟩⟩

end SubgroupReduction

section RightCompositionReduction

/-- If $f \in F[X]$ permutes a finite field $F$ of cardinality $n$ and $e > 0$ satisfies
$\gcd(e, n - 1) = 1$, then the Euclidean remainder $(f(X^e)) \bmod (X^n - X)$ permutes $F$. -/
theorem isPermutation_comp_X_pow_modByMonic
    {F : Type*} [Field F] [Finite F] {n e : ℕ} (hn : Nat.card F = n) (he : 0 < e)
    (hecop : e.Coprime (n - 1)) {f : F[X]} (hf : f.IsPermutation) :
    ((f.comp (X ^ e)) %ₘ (X ^ n - X)).IsPermutation := by
  let := Fintype.ofFinite F
  have hXe : (X ^ e : F[X]).IsPermutation :=
    (FiniteField.isPermutation_X_pow_iff he).mpr (hn.symm ▸ hecop)
  have hcomp : (f.comp (X ^ e)).IsPermutation := hf.comp hXe
  have heval : ∀ x : F, ((f.comp (X ^ e)) %ₘ (X ^ n - X)).eval x = (f.comp (X ^ e)).eval x := by
    intro x
    have hdiv := congrArg (eval x) (modByMonic_add_div (f.comp (X ^ e)) (X ^ n - X))
    have hxn : (X ^ n - X : F[X]).eval x = 0 := by
      rw [← hn, Nat.card_eq_fintype_card]
      simp [FiniteField.pow_card]
    simpa [hxn] using hdiv
  rw [Polynomial.isPermutation_iff] at hcomp ⊢
  simpa [funext heval] using hcomp

end RightCompositionReduction

/-- Specialization of the multiplicative-subgroup permutation criterion to `GaloisField p (2 * k)`
($k > 0$, $r > 0$): $X^r A(X^{p^k - 1})$ permutes $\mathbb{F}_{p^{2k}}$ if and only if
$\gcd(r, p^k - 1) = 1$ and $X^r A(X)^{p^k - 1}$ permutes
$\{u \in \mathbb{F}_{p^{2k}} \mid u^{p^k + 1} = 1\}$. -/
theorem isPermutation_X_pow_mul_comp_X_pow_sub_one_iff_galoisField
    {p k r : ℕ} [Fact p.Prime] (hk : 0 < k) (hr : 0 < r)
    (A : (GaloisField p (2 * k))[X]) :
    (X ^ r * A.comp (X ^ (p ^ k - 1))).IsPermutation ↔
      r.Coprime (p ^ k - 1) ∧
        Set.BijOn (fun u : GaloisField p (2 * k) ↦ (X ^ r * A ^ (p ^ k - 1)).eval u)
          {u : GaloisField p (2 * k) | u ^ (p ^ k + 1) = 1}
          {u : GaloisField p (2 * k) | u ^ (p ^ k + 1) = 1} := by
  have hcard : Nat.card (GaloisField p (2 * k)) = (p ^ k) ^ 2 := by
    rw [GaloisField.card p (2 * k) (by omega), mul_comm, pow_mul]
  exact isPermutation_X_pow_mul_comp_X_pow_sub_one_iff hcard hr A

/-- Sharpness of $\gcd(r, q - 1) = 1$ over `GaloisField 2 4` ($q = 4$, $r = 3$, $A = 1$):
$g(X) = X^3 \cdot 1^3$ permutes $\{u \in \mathbb{F}_{16} \mid u^5 = 1\}$, yet $\gcd(3, 3) \neq 1$
and $f(X) = X^3 \cdot 1(X^3)$ does not permute `GaloisField 2 4`. -/
theorem bijOn_and_not_coprime_and_not_isPermutation_galoisField_two_four :
    Set.BijOn
        (fun u : GaloisField 2 4 ↦ (X ^ 3 * (1 : (GaloisField 2 4)[X]) ^ (4 - 1)).eval u)
        {u : GaloisField 2 4 | u ^ (4 + 1) = 1}
        {u : GaloisField 2 4 | u ^ (4 + 1) = 1} ∧
      ¬ Nat.Coprime 3 (4 - 1) ∧
      ¬ (X ^ 3 * (1 : (GaloisField 2 4)[X]).comp (X ^ (4 - 1))).IsPermutation := by
  have hnotcop : ¬ Nat.Coprime 3 (4 - 1) := by decide
  refine ⟨⟨fun u hu ↦ ?_, fun u₁ hu₁ u₂ hu₂ heq ↦ ?_, fun v hv ↦ ?_⟩, hnotcop, fun hperm ↦ ?_⟩
  · simp only [Set.mem_ofPred_eq, one_pow, mul_one, eval_pow, eval_X] at hu ⊢
    rw [← pow_mul, mul_comm, pow_mul, hu, one_pow]
  · simp only [Set.mem_ofPred_eq, one_pow, mul_one, eval_pow, eval_X] at hu₁ hu₂ heq
    have hsq := congrArg (fun x : GaloisField 2 4 ↦ x ^ 2) heq
    simpa only [← pow_mul, show 3 * 2 = 5 + 1 by rfl, pow_add, pow_one, hu₁, hu₂, one_mul]
      using hsq
  · simp only [Set.mem_ofPred_eq] at hv
    refine ⟨v ^ 2, ?_, ?_⟩
    · simp only [Set.mem_ofPred_eq]
      rw [← pow_mul, mul_comm, pow_mul, hv, one_pow]
    · simp only [one_pow, mul_one, eval_pow, eval_X]
      rw [← pow_mul, show 2 * 3 = 5 + 1 by rfl, pow_add, pow_one, hv, one_mul]
  · have hcard : Nat.card (GaloisField 2 4) = 4 ^ 2 := by
      rw [GaloisField.card 2 4 (by omega)]
      norm_num
    exact hnotcop
      ((isPermutation_X_pow_mul_comp_X_pow_sub_one_iff hcard (by omega) 1).mp hperm).1

/-- Sharpness of the subgroup bijection hypothesis over `GaloisField 2 2` ($q = 2$, $r = 1$,
$A = X + 1$): $\gcd(1, 2 - 1) = 1$ holds, yet $g(X) = X(X + 1)$ does not permute
$\{u \in \mathbb{F}_4 \mid u^3 = 1\}$ and $f(X) = X(X + 1)$ does not permute `GaloisField 2 2`. -/
theorem coprime_and_not_bijOn_and_not_isPermutation_galoisField_two_two :
    Nat.Coprime 1 (2 - 1) ∧
      ¬ Set.BijOn
        (fun u : GaloisField 2 2 ↦ (X ^ 1 * (X + 1 : (GaloisField 2 2)[X]) ^ (2 - 1)).eval u)
        {u : GaloisField 2 2 | u ^ (2 + 1) = 1}
        {u : GaloisField 2 2 | u ^ (2 + 1) = 1} ∧
      ¬ (X ^ 1 * (X + 1 : (GaloisField 2 2)[X]).comp (X ^ (2 - 1))).IsPermutation := by
  have htwo : (1 + 1 : GaloisField 2 2) = 0 := by
    rw [one_add_one_eq_two]
    exact CharP.cast_eq_zero (GaloisField 2 2) 2
  refine ⟨Nat.coprime_one_left _, fun hbij ↦ ?_, fun hperm ↦ ?_⟩
  · have h1 : (1 : GaloisField 2 2) ∈ {u : GaloisField 2 2 | u ^ (2 + 1) = 1} := by simp
    have hmem : ((X ^ 1 * (X + 1 : (GaloisField 2 2)[X]) ^ 1).eval 1) ^ 3 = 1 := hbij.mapsTo h1
    simp [htwo] at hmem
  · rw [Polynomial.isPermutation_iff] at hperm
    have heval : (X ^ 1 * (X + 1 : (GaloisField 2 2)[X]).comp (X ^ (2 - 1))).eval 0 =
        (X ^ 1 * (X + 1 : (GaloisField 2 2)[X]).comp (X ^ (2 - 1))).eval 1 := by
      simp [htwo]
    exact zero_ne_one (hperm.1 heval)

end Papers.arxiv_2208_01601
