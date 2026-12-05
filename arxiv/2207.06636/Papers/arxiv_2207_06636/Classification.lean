module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre-Olivier Parisé, "Involutions of
   Bicomplex Numbers", arXiv:2207.06636, https://arxiv.org/abs/2207.06636. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_06636.Algebra
public import Mathlib.GroupTheory.Perm.Fin

import Mathlib.SetTheory.Cardinal.Finite

/-!
# Classification of Bicomplex Involutions and $n$-Involutions

Classifies all real-linear multiplicative involutions and $n$-involutions of `Bicomplex`:

- `IsRealLinearMul`, `IsInvolution`, `IsNInvolution`, `IsRealLinearMul.toAlgEquiv`.
- `sq_eq_neg_one_iff`, `eq_on_bicomplex_of_eq_on_units`, `signedImagUnits`, `signedHypUnits`,
  `map_signedImagUnits`, `map_signedHypUnits`.
- Conjugates `conj0..conj5` (`†₀..†₅`), pseudo-conjugates `pseudoConj6`, `pseudoConj7` (`‡₆`,
  `‡₇`), `@[simp]` evaluation lemmas, idempotent forms `conj0_idem..pseudoConj7_idem`, and
  `Bicomplex ≃ₐ[ℝ] Bicomplex` equivalences `conj0Equiv..pseudoConj7Equiv`.
- `bijective_realLinearMul_iff`, `card_bijective_realLinearMul` (`= 8`), `isInvolution_iff`,
  `card_isInvolution` (`= 6`), `permOfBijective`, `permOfBijective_injective`,
  `permOfBijective_pow_eq_one`, `nInvolutionEmbedding`, `eq_id_of_isNInvolution_prime`,
  `errata_not_all_nonPowTwo_nInvolution_trivial`, `eq_id_of_isNInvolution_odd`,
  `order_of_primitive_isNInvolution`, `primitive_isNInvolution_witness`,
  `isNInvolution_iff_of_*`, `isNInvolution_four_iff`, and `card_isNInvolution_four` (`= 8`).

## Source correspondence

Formalizes Theorem `\ref{T:MainOne}` and Section 3 of Pierre-Olivier
Parisé, *Involutions of Bicomplex Numbers* (`comm_Alg.tex`).

## Formalization Notes

1. Section 3's idempotent table (lines 331–332) swaps the complex conjugates in items (5)–(6)
   for `†₄` and `†₅` (`s^{†₄}` conjugates `z_{e₂}` and `s^{†₅}` conjugates `z_{e₁}`, matching
   Section 4 lines 412–413): `errata_idem_conj4_conj5_counterexample`, repaired in
   `conj4_idem` and `conj5_idem`.
2. Section 3 (line 339) misprints the `$n$-involution` equation in $S_4$ as `σ^n = σ` instead of
   `σ^n = \mathrm{Id}`: `errata_s4_n_involution_counterexample`, repaired in
   `permOfBijective_pow_eq_one`.
3. Section 3 (lines 370–372) claims no `n ≥ 2` other than a power of `2` admits a nontrivial
   `$n$-involution`: `errata_six_involution_counterexample` (`conj1` is a `6`-involution),
   repaired in `eq_id_of_isNInvolution_odd`, `order_of_primitive_isNInvolution`, and
   `isNInvolution_iff_of_*`.
-/

@[expose] public section

namespace Papers.arxiv_2207_06636

section RealLinearMulAndInvolutions

/-- A self-map of `Bicomplex` that is `ℝ`-linear and multiplicative. -/
structure IsRealLinearMul (f : Bicomplex → Bicomplex) : Prop where
  /-- Additivity of `f`. -/
  map_add' : ∀ s t, f (s + t) = f s + f t
  /-- Real scalar homogeneity of `f`. -/
  map_smul' : ∀ (r : ℝ) s, f (r • s) = r • f s
  /-- Multiplicativity of `f`. -/
  map_mul' : ∀ s t, f (s * t) = f s * f t

/-- Additivity of a real-linear multiplicative map. -/
theorem IsRealLinearMul.map_add {f : Bicomplex → Bicomplex} (hf : IsRealLinearMul f)
    (s t : Bicomplex) : f (s + t) = f s + f t := hf.map_add' s t

/-- Real scalar homogeneity of a real-linear multiplicative map. -/
theorem IsRealLinearMul.map_smul {f : Bicomplex → Bicomplex} (hf : IsRealLinearMul f)
    (r : ℝ) (s : Bicomplex) : f (r • s) = r • f s := hf.map_smul' r s

/-- Multiplicativity of a real-linear multiplicative map. -/
theorem IsRealLinearMul.map_mul {f : Bicomplex → Bicomplex} (hf : IsRealLinearMul f)
    (s t : Bicomplex) : f (s * t) = f s * f t := hf.map_mul' s t

/-- A real-linear multiplicative map sends `0` to `0`. -/
theorem IsRealLinearMul.map_zero {f : Bicomplex → Bicomplex} (hf : IsRealLinearMul f) :
    f 0 = 0 := by
  simpa using hf.map_smul 0 0

/-- A real-linear multiplicative map commutes with negation. -/
theorem IsRealLinearMul.map_neg {f : Bicomplex → Bicomplex} (hf : IsRealLinearMul f)
    (s : Bicomplex) : f (-s) = -f s := by
  simpa using hf.map_smul (-1) s

/-- A real-linear multiplicative map preserves differences. -/
theorem IsRealLinearMul.map_sub {f : Bicomplex → Bicomplex} (hf : IsRealLinearMul f)
    (s t : Bicomplex) : f (s - t) = f s - f t := by
  rw [sub_eq_add_neg, hf.map_add, hf.map_neg, sub_eq_add_neg]

/-- A real-linear multiplicative map preserves squares. -/
theorem IsRealLinearMul.map_sq {f : Bicomplex → Bicomplex} (hf : IsRealLinearMul f)
    (s : Bicomplex) : f (s ^ 2) = f s ^ 2 := by rw [sq, sq, hf.map_mul]

/-- Any surjective real-linear multiplicative self-map of `Bicomplex` fixes `1`. -/
theorem IsRealLinearMul.map_one_of_surjective {f : Bicomplex → Bicomplex}
    (hf : IsRealLinearMul f) (hsurj : Function.Surjective f) : f 1 = 1 := by
  obtain ⟨y, hy⟩ := hsurj 1
  calc f 1 = f 1 * 1 := (mul_one (f 1)).symm
    _ = f 1 * f y := by rw [hy]
    _ = f (1 * y) := (hf.map_mul 1 y).symm
    _ = f y := by rw [one_mul]
    _ = 1 := hy

/-- Any surjective real-linear multiplicative self-map of `Bicomplex` fixes real scalars. -/
theorem IsRealLinearMul.map_algebraMap_real_of_surjective {f : Bicomplex → Bicomplex}
    (hf : IsRealLinearMul f) (hsurj : Function.Surjective f) (r : ℝ) :
    f (algebraMap ℝ Bicomplex r) = algebraMap ℝ Bicomplex r := by
  rw [Algebra.algebraMap_eq_smul_one, hf.map_smul, hf.map_one_of_surjective hsurj]

/-- A bicomplex involution: an involutive `ℝ`-linear multiplicative self-map of `Bicomplex`. -/
def IsInvolution (f : Bicomplex → Bicomplex) : Prop :=
  Function.Involutive f ∧ IsRealLinearMul f

/-- A bicomplex `n`-involution: an `ℝ`-linear multiplicative self-map satisfying `f^[n] = id`. -/
def IsNInvolution (n : ℕ) (f : Bicomplex → Bicomplex) : Prop :=
  (∀ s, f^[n] s = s) ∧ IsRealLinearMul f

/-- Equivalence between `IsInvolution f` and `IsNInvolution 2 f`. -/
theorem isInvolution_iff_isNInvolution_two (f : Bicomplex → Bicomplex) :
    IsInvolution f ↔ IsNInvolution 2 f := Iff.rfl

/-- Every `n`-involution with `n ≥ 1` is bijective. -/
theorem IsNInvolution.bijective {n : ℕ} (hn : 1 ≤ n) {f : Bicomplex → Bicomplex}
    (hf : IsNInvolution n f) : Function.Bijective f := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
  refine Function.bijective_iff_has_inverse.mpr ⟨f^[m], ?_, ?_⟩
  · intro s; simpa [Function.iterate_succ_apply] using hf.1 s
  · intro s; simpa [Function.iterate_succ_apply'] using hf.1 s

/-- Every bicomplex involution is bijective. -/
theorem IsInvolution.bijective {f : Bicomplex → Bicomplex} (hf : IsInvolution f) :
    Function.Bijective f := hf.1.bijective

/-- Every `n`-involution with `n ≥ 1` fixes `1`. -/
theorem IsNInvolution.map_one {n : ℕ} (hn : 1 ≤ n) {f : Bicomplex → Bicomplex}
    (hf : IsNInvolution n f) : f 1 = 1 :=
  hf.2.map_one_of_surjective (hf.bijective hn).surjective

/-- Every bicomplex involution fixes `1`. -/
theorem IsInvolution.map_one {f : Bicomplex → Bicomplex} (hf : IsInvolution f) : f 1 = 1 :=
  hf.2.map_one_of_surjective hf.bijective.surjective

/-- Bundles a bijective `IsRealLinearMul` map as an `ℝ`-algebra automorphism of `Bicomplex`. -/
noncomputable def IsRealLinearMul.toAlgEquiv {f : Bicomplex → Bicomplex}
    (hf : IsRealLinearMul f) (hbij : Function.Bijective f) : Bicomplex ≃ₐ[ℝ] Bicomplex :=
  AlgEquiv.ofBijective
    { toFun := f
      map_one' := hf.map_one_of_surjective hbij.surjective
      map_mul' := hf.map_mul
      map_zero' := hf.map_zero
      map_add' := hf.map_add
      commutes' := hf.map_algebraMap_real_of_surjective hbij.surjective }
    hbij

/-- Evaluation of `IsRealLinearMul.toAlgEquiv` agrees with `f`. -/
@[simp] theorem IsRealLinearMul.toAlgEquiv_apply {f : Bicomplex → Bicomplex}
    (hf : IsRealLinearMul f) (hbij : Function.Bijective f) (s : Bicomplex) :
    hf.toAlgEquiv hbij s = f s := rfl

end RealLinearMulAndInvolutions

section UnitsAndDetermination

private lemma complex_sq_eq_neg_one_iff (z : ℂ) :
    z ^ 2 = -1 ↔ z = Complex.I ∨ z = -Complex.I := by
  have hid : z ^ 2 - -1 = (z - Complex.I) * (z + Complex.I) := by
    ring_nf; rw [Complex.I_sq]; ring
  rw [← sub_eq_zero, hid, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]

private lemma idem_sq_eq_iff (s : Bicomplex) (c : ℂ) :
    s ^ 2 = mkIdem c c ↔ idemComp₁ s ^ 2 = c ∧ idemComp₂ s ^ 2 = c := by
  constructor
  · intro h
    have c1 := congrArg idemComp₁ h
    have c2 := congrArg idemComp₂ h
    rw [sq, idemComp₁_mul, ← sq, idemComp₁_mkIdem] at c1
    rw [sq, idemComp₂_mul, ← sq, idemComp₂_mkIdem] at c2
    exact ⟨c1, c2⟩
  · rintro ⟨c1, c2⟩
    apply ext_idemComp
    · rw [sq, idemComp₁_mul, ← sq, idemComp₁_mkIdem]; exact c1
    · rw [sq, idemComp₂_mul, ← sq, idemComp₂_mkIdem]; exact c2

/-- The only bicomplex numbers squaring to `-1` are `i₁`, `-i₁`, `i₂`, and `-i₂`. -/
theorem sq_eq_neg_one_iff (s : Bicomplex) :
    s ^ 2 = -1 ↔ s = i₁ ∨ s = -i₁ ∨ s = i₂ ∨ s = -i₂ := by
  have hm1 : mkIdem (-1) (-1) = -1 := by apply ext_idemComp <;> simp
  rw [← hm1, idem_sq_eq_iff, complex_sq_eq_neg_one_iff, complex_sq_eq_neg_one_iff]
  constructor
  · rintro ⟨h1 | h1, h2 | h2⟩
    · exact Or.inl (ext_idemComp (by simp [h1]) (by simp [h2]))
    · exact Or.inr (Or.inr (Or.inr (ext_idemComp (by simp [h1]) (by simp [h2]))))
    · exact Or.inr (Or.inr (Or.inl (ext_idemComp (by simp [h1]) (by simp [h2]))))
    · exact Or.inr (Or.inl (ext_idemComp (by simp [h1]) (by simp [h2])))
  · rintro (rfl | rfl | rfl | rfl) <;> simp

/-- The only bicomplex numbers squaring to `1` are `1`, `-1`, `j₁`, and `-j₁`. -/
theorem sq_eq_one_iff (s : Bicomplex) :
    s ^ 2 = 1 ↔ s = 1 ∨ s = -1 ∨ s = j₁ ∨ s = -j₁ := by
  have h1 : mkIdem 1 1 = 1 := by apply ext_idemComp <;> simp
  rw [← h1, idem_sq_eq_iff, _root_.sq_eq_one_iff, _root_.sq_eq_one_iff]
  constructor
  · rintro ⟨h1 | h1, h2 | h2⟩
    · exact Or.inl (ext_idemComp (by simp [h1]) (by simp [h2]))
    · exact Or.inr (Or.inr (Or.inl (ext_idemComp (by simp [h1]) (by simp [h2]))))
    · exact Or.inr (Or.inr (Or.inr (ext_idemComp (by simp [h1]) (by simp [h2]))))
    · exact Or.inr (Or.inl (ext_idemComp (by simp [h1]) (by simp [h2])))
  · rintro (rfl | rfl | rfl | rfl) <;> simp

private lemma mkReal_eq_linear (x₁ xi₁ xi₂ xj₁ : ℝ) :
    mkReal x₁ xi₁ xi₂ xj₁ = x₁ • 1 + xi₁ • i₁ + xi₂ • i₂ + xj₁ • j₁ := by
  apply ext_realCoords; ext k; fin_cases k <;> simp

/-- Any bijective real-linear multiplicative map on `Bicomplex` is uniquely determined by its
values on `i₁` and `i₂`. -/
theorem eq_on_bicomplex_of_eq_on_units {f g : Bicomplex → Bicomplex}
    (hf : IsRealLinearMul f) (hg : IsRealLinearMul g)
    (hfb : Function.Bijective f) (hgb : Function.Bijective g)
    (h₁ : f i₁ = g i₁) (h₂ : f i₂ = g i₂) : f = g := by
  have h0 : f 1 = g 1 := by
    rw [hf.map_one_of_surjective hfb.surjective, hg.map_one_of_surjective hgb.surjective]
  have hj : f j₁ = g j₁ := by rw [← i₁_mul_i₂, hf.map_mul, hg.map_mul, h₁, h₂]
  funext s
  rw [← mkReal_realCoords s, mkReal_eq_linear]
  simp only [hf.map_add, hg.map_add, hf.map_smul, hg.map_smul, h0, h₁, h₂, hj]

/-- The set `{i₁, -i₁, i₂, -i₂}` of signed imaginary units of `Bicomplex`. -/
def signedImagUnits : Set Bicomplex := {i₁, -i₁, i₂, -i₂}

/-- The set `{j₁, -j₁}` of signed hyperbolic units of `Bicomplex`. -/
def signedHypUnits : Set Bicomplex := {j₁, -j₁}

/-- Every bijective real-linear multiplicative map preserves `signedImagUnits`. -/
theorem map_signedImagUnits {f : Bicomplex → Bicomplex}
    (hf : IsRealLinearMul f) (hfb : Function.Bijective f)
    {u : Bicomplex} (hu : u ∈ signedImagUnits) : f u ∈ signedImagUnits := by
  have hu2 : u ^ 2 = -1 := by rcases hu with rfl | rfl | rfl | rfl <;> simp
  have hfu2 : f u ^ 2 = -1 := by
    rw [← hf.map_sq, hu2, hf.map_neg, hf.map_one_of_surjective hfb.surjective]
  simpa [signedImagUnits, or_assoc] using (sq_eq_neg_one_iff (f u)).mp hfu2

/-- Every bijective real-linear multiplicative map preserves `signedHypUnits`. -/
theorem map_signedHypUnits {f : Bicomplex → Bicomplex}
    (hf : IsRealLinearMul f) (hfb : Function.Bijective f)
    {v : Bicomplex} (hv : v ∈ signedHypUnits) : f v ∈ signedHypUnits := by
  have hv2 : v ^ 2 = 1 := by rcases hv with rfl | rfl <;> simp
  have hfv2 : f v ^ 2 = 1 := by
    rw [← hf.map_sq, hv2, hf.map_one_of_surjective hfb.surjective]
  have h1 : f 1 = 1 := hf.map_one_of_surjective hfb.surjective
  have hm1 : f (-1) = -1 := by rw [hf.map_neg, h1]
  have hne1 : f v ≠ 1 := h1 ▸ hfb.injective.ne
    (by rcases hv with rfl | rfl <;> [exact j₁_ne_one; exact neg_j₁_ne_one])
  have hnem1 : f v ≠ -1 := hm1 ▸ hfb.injective.ne
    (by rcases hv with rfl | rfl <;> [exact j₁_ne_neg_one; exact neg_j₁_ne_neg_one])
  rcases (sq_eq_one_iff (f v)).mp hfv2 with h | h | h | h
  · exact absurd h hne1
  · exact absurd h hnem1
  · simp [signedHypUnits, h]
  · simp [signedHypUnits, h]

end UnitsAndDetermination

section ConjugatesAndPseudoConjugates

/-- The trivial bicomplex conjugate `†₀` (identity map). -/
def conj0 (s : Bicomplex) : Bicomplex := s

/-- The first nontrivial bicomplex conjugate `(z₁ + z₂ i₂)^†₁ = z₁ - z₂ i₂`. -/
noncomputable def conj1 (s : Bicomplex) : Bicomplex :=
  mkComplex (fstComplex s) (-sndComplex s)

/-- The second nontrivial bicomplex conjugate `(z₁ + z₂ i₂)^†₂ = star z₁ + star z₂ i₂`. -/
noncomputable def conj2 (s : Bicomplex) : Bicomplex :=
  mkComplex (star (fstComplex s)) (star (sndComplex s))

/-- The third nontrivial bicomplex conjugate `(z₁ + z₂ i₂)^†₃ = star z₁ - star z₂ i₂`. -/
noncomputable def conj3 (s : Bicomplex) : Bicomplex :=
  mkComplex (star (fstComplex s)) (-star (sndComplex s))

/-- The fourth nontrivial bicomplex conjugate
`(z₁ + z₂ i₂)^†₄ = (Re z₁ - Re z₂ i₁) + (-Im z₁ + Im z₂ i₁) i₂`. -/
noncomputable def conj4 (s : Bicomplex) : Bicomplex :=
  mkComplex ⟨(fstComplex s).re, -(sndComplex s).re⟩ ⟨-(fstComplex s).im, (sndComplex s).im⟩

/-- The fifth nontrivial bicomplex conjugate
`(z₁ + z₂ i₂)^†₅ = (Re z₁ + Re z₂ i₁) + (Im z₁ + Im z₂ i₁) i₂`. -/
noncomputable def conj5 (s : Bicomplex) : Bicomplex :=
  mkComplex ⟨(fstComplex s).re, (sndComplex s).re⟩ ⟨(fstComplex s).im, (sndComplex s).im⟩

/-- The first bicomplex pseudo-conjugate
`(z₁ + z₂ i₂)^‡₆ = (Re z₁ - Re z₂ i₁) + (Im z₁ - Im z₂ i₁) i₂`. -/
noncomputable def pseudoConj6 (s : Bicomplex) : Bicomplex :=
  mkComplex ⟨(fstComplex s).re, -(sndComplex s).re⟩ ⟨(fstComplex s).im, -(sndComplex s).im⟩

/-- The second bicomplex pseudo-conjugate
`(z₁ + z₂ i₂)^‡₇ = (Re z₁ + Re z₂ i₁) + (-Im z₁ - Im z₂ i₁) i₂`. -/
noncomputable def pseudoConj7 (s : Bicomplex) : Bicomplex :=
  mkComplex ⟨(fstComplex s).re, (sndComplex s).re⟩ ⟨-(fstComplex s).im, -(sndComplex s).im⟩

/-- Unfolding equation for `conj0`. -/
theorem conj0_apply (s : Bicomplex) : conj0 s = s := rfl

private lemma i₁_eq_mkComplex : i₁ = mkComplex Complex.I 0 := by ext <;> simp
private lemma i₂_eq_mkComplex : i₂ = mkComplex 0 1 := by ext <;> simp
private lemma j₁_eq_mkComplex : j₁ = mkComplex 0 Complex.I := by ext <;> simp
private lemma e₁_eq_mkIdem : e₁ = mkIdem 1 0 := by apply ext_idemComp <;> simp
private lemma e₂_eq_mkIdem : e₂ = mkIdem 0 1 := by apply ext_idemComp <;> simp

private lemma idemComp₁_eq (s : Bicomplex) :
    idemComp₁ s = fstComplex s - sndComplex s * Complex.I := by
  conv_lhs => rw [← mkComplex_fst_snd s]
  exact idemComp₁_mkComplex (fstComplex s) (sndComplex s)

private lemma idemComp₂_eq (s : Bicomplex) :
    idemComp₂ s = fstComplex s + sndComplex s * Complex.I := by
  conv_lhs => rw [← mkComplex_fst_snd s]
  exact idemComp₂_mkComplex (fstComplex s) (sndComplex s)

private lemma idem_of_complex {s : Bicomplex} {z₁ z₂ w₁ w₂ : ℂ} (hs : s = mkComplex z₁ z₂)
    (h1 : z₁ - z₂ * Complex.I = w₁) (h2 : z₁ + z₂ * Complex.I = w₂) :
    s = mkIdem w₁ w₂ := by
  subst hs
  apply ext_idemComp <;> simp [h1, h2]

/-- Action of `conj0` on `mkComplex z₁ z₂`. -/
@[simp] theorem conj0_mkComplex (z₁ z₂ : ℂ) : conj0 (mkComplex z₁ z₂) = mkComplex z₁ z₂ := rfl

/-- Action of `conj1` on `mkComplex z₁ z₂`. -/
@[simp] theorem conj1_mkComplex (z₁ z₂ : ℂ) : conj1 (mkComplex z₁ z₂) = mkComplex z₁ (-z₂) := by
  rw [conj1, fstComplex_mkComplex, sndComplex_mkComplex]

/-- Action of `conj2` on `mkComplex z₁ z₂`. -/
@[simp] theorem conj2_mkComplex (z₁ z₂ : ℂ) :
    conj2 (mkComplex z₁ z₂) = mkComplex (star z₁) (star z₂) := by
  rw [conj2, fstComplex_mkComplex, sndComplex_mkComplex]

/-- Action of `conj3` on `mkComplex z₁ z₂`. -/
@[simp] theorem conj3_mkComplex (z₁ z₂ : ℂ) :
    conj3 (mkComplex z₁ z₂) = mkComplex (star z₁) (-star z₂) := by
  rw [conj3, fstComplex_mkComplex, sndComplex_mkComplex]

/-- Action of `conj4` on `mkComplex z₁ z₂`. -/
@[simp] theorem conj4_mkComplex (z₁ z₂ : ℂ) :
    conj4 (mkComplex z₁ z₂) = mkComplex ⟨z₁.re, -z₂.re⟩ ⟨-z₁.im, z₂.im⟩ := by
  rw [conj4, fstComplex_mkComplex, sndComplex_mkComplex]

/-- Action of `conj5` on `mkComplex z₁ z₂`. -/
@[simp] theorem conj5_mkComplex (z₁ z₂ : ℂ) :
    conj5 (mkComplex z₁ z₂) = mkComplex ⟨z₁.re, z₂.re⟩ ⟨z₁.im, z₂.im⟩ := by
  rw [conj5, fstComplex_mkComplex, sndComplex_mkComplex]

/-- Action of `pseudoConj6` on `mkComplex z₁ z₂`. -/
@[simp] theorem pseudoConj6_mkComplex (z₁ z₂ : ℂ) :
    pseudoConj6 (mkComplex z₁ z₂) = mkComplex ⟨z₁.re, -z₂.re⟩ ⟨z₁.im, -z₂.im⟩ := by
  rw [pseudoConj6, fstComplex_mkComplex, sndComplex_mkComplex]

/-- Action of `pseudoConj7` on `mkComplex z₁ z₂`. -/
@[simp] theorem pseudoConj7_mkComplex (z₁ z₂ : ℂ) :
    pseudoConj7 (mkComplex z₁ z₂) = mkComplex ⟨z₁.re, z₂.re⟩ ⟨-z₁.im, -z₂.im⟩ := by
  rw [pseudoConj7, fstComplex_mkComplex, sndComplex_mkComplex]

/-- Action of `conj0` on `i₁`. -/
@[simp] theorem conj0_i₁ : conj0 i₁ = i₁ := rfl
/-- Action of `conj0` on `i₂`. -/
@[simp] theorem conj0_i₂ : conj0 i₂ = i₂ := rfl
/-- Action of `conj0` on `j₁`. -/
@[simp] theorem conj0_j₁ : conj0 j₁ = j₁ := rfl

/-- Action of `conj1` on `i₁`. -/
@[simp] theorem conj1_i₁ : conj1 i₁ = i₁ := by rw [i₁_eq_mkComplex, conj1_mkComplex, neg_zero]
/-- Action of `conj1` on `i₂`. -/
@[simp] theorem conj1_i₂ : conj1 i₂ = -i₂ := by
  rw [i₂_eq_mkComplex, conj1_mkComplex, mkComplex_neg, neg_zero]
/-- Action of `conj1` on `j₁`. -/
@[simp] theorem conj1_j₁ : conj1 j₁ = -j₁ := by
  rw [j₁_eq_mkComplex, conj1_mkComplex, mkComplex_neg, neg_zero]

/-- Action of `conj2` on `i₁`. -/
@[simp] theorem conj2_i₁ : conj2 i₁ = -i₁ := by
  rw [i₁_eq_mkComplex, conj2_mkComplex, mkComplex_neg]; ext <;> simp
/-- Action of `conj2` on `i₂`. -/
@[simp] theorem conj2_i₂ : conj2 i₂ = i₂ := by rw [i₂_eq_mkComplex, conj2_mkComplex]; ext <;> simp
/-- Action of `conj2` on `j₁`. -/
@[simp] theorem conj2_j₁ : conj2 j₁ = -j₁ := by
  rw [j₁_eq_mkComplex, conj2_mkComplex, mkComplex_neg]; ext <;> simp

/-- Action of `conj3` on `i₁`. -/
@[simp] theorem conj3_i₁ : conj3 i₁ = -i₁ := by
  rw [i₁_eq_mkComplex, conj3_mkComplex, mkComplex_neg]; ext <;> simp
/-- Action of `conj3` on `i₂`. -/
@[simp] theorem conj3_i₂ : conj3 i₂ = -i₂ := by
  rw [i₂_eq_mkComplex, conj3_mkComplex, mkComplex_neg]; ext <;> simp
/-- Action of `conj3` on `j₁`. -/
@[simp] theorem conj3_j₁ : conj3 j₁ = j₁ := by rw [j₁_eq_mkComplex, conj3_mkComplex]; ext <;> simp

private lemma mkComplex_eq {z₁ z₂ w₁ w₂ : ℂ}
    (h1r : z₁.re = w₁.re := by simp) (h1i : z₁.im = w₁.im := by simp)
    (h2r : z₂.re = w₂.re := by simp) (h2i : z₂.im = w₂.im := by simp) :
    mkComplex z₁ z₂ = mkComplex w₁ w₂ := by
  rw [Complex.ext h1r h1i, Complex.ext h2r h2i]

/-- Action of `conj4` on `i₁`. -/
@[simp] theorem conj4_i₁ : conj4 i₁ = -i₂ := by
  rw [i₁_eq_mkComplex, i₂_eq_mkComplex, conj4_mkComplex, mkComplex_neg]; exact mkComplex_eq
/-- Action of `conj4` on `i₂`. -/
@[simp] theorem conj4_i₂ : conj4 i₂ = -i₁ := by
  rw [i₂_eq_mkComplex, i₁_eq_mkComplex, conj4_mkComplex, mkComplex_neg]; exact mkComplex_eq
/-- Action of `conj4` on `j₁`. -/
@[simp] theorem conj4_j₁ : conj4 j₁ = j₁ := by
  rw [j₁_eq_mkComplex, conj4_mkComplex]; exact mkComplex_eq

/-- Action of `conj5` on `i₁`. -/
@[simp] theorem conj5_i₁ : conj5 i₁ = i₂ := by
  rw [i₁_eq_mkComplex, i₂_eq_mkComplex, conj5_mkComplex]; exact mkComplex_eq
/-- Action of `conj5` on `i₂`. -/
@[simp] theorem conj5_i₂ : conj5 i₂ = i₁ := by
  rw [i₂_eq_mkComplex, i₁_eq_mkComplex, conj5_mkComplex]; exact mkComplex_eq
/-- Action of `conj5` on `j₁`. -/
@[simp] theorem conj5_j₁ : conj5 j₁ = j₁ := by
  rw [j₁_eq_mkComplex, conj5_mkComplex]; exact mkComplex_eq

/-- Action of `pseudoConj6` on `i₁`. -/
@[simp] theorem pseudoConj6_i₁ : pseudoConj6 i₁ = i₂ := by
  rw [i₁_eq_mkComplex, i₂_eq_mkComplex, pseudoConj6_mkComplex]; exact mkComplex_eq
/-- Action of `pseudoConj6` on `i₂`. -/
@[simp] theorem pseudoConj6_i₂ : pseudoConj6 i₂ = -i₁ := by
  rw [i₂_eq_mkComplex, i₁_eq_mkComplex, pseudoConj6_mkComplex, mkComplex_neg]; exact mkComplex_eq
/-- Action of `pseudoConj6` on `j₁`. -/
@[simp] theorem pseudoConj6_j₁ : pseudoConj6 j₁ = -j₁ := by
  rw [j₁_eq_mkComplex, pseudoConj6_mkComplex, mkComplex_neg]; exact mkComplex_eq

/-- Action of `pseudoConj7` on `i₁`. -/
@[simp] theorem pseudoConj7_i₁ : pseudoConj7 i₁ = -i₂ := by
  rw [i₁_eq_mkComplex, i₂_eq_mkComplex, pseudoConj7_mkComplex, mkComplex_neg]; exact mkComplex_eq
/-- Action of `pseudoConj7` on `i₂`. -/
@[simp] theorem pseudoConj7_i₂ : pseudoConj7 i₂ = i₁ := by
  rw [i₂_eq_mkComplex, i₁_eq_mkComplex, pseudoConj7_mkComplex]; exact mkComplex_eq
/-- Action of `pseudoConj7` on `j₁`. -/
@[simp] theorem pseudoConj7_j₁ : pseudoConj7 j₁ = -j₁ := by
  rw [j₁_eq_mkComplex, pseudoConj7_mkComplex, mkComplex_neg]; exact mkComplex_eq

/-- Idempotent representation of `conj0`. -/
theorem conj0_idem (s : Bicomplex) : conj0 s = mkIdem (idemComp₁ s) (idemComp₂ s) :=
  (mkIdem_idemComp s).symm

/-- Idempotent representation of `conj1`. -/
theorem conj1_idem (s : Bicomplex) : conj1 s = mkIdem (idemComp₂ s) (idemComp₁ s) := by
  refine idem_of_complex (by rw [← mkComplex_fst_snd s, conj1_mkComplex]) ?_ ?_ <;>
    [rw [idemComp₂_eq]; rw [idemComp₁_eq]] <;> ring

/-- Idempotent representation of `conj2`. -/
theorem conj2_idem (s : Bicomplex) :
    conj2 s = mkIdem (star (idemComp₂ s)) (star (idemComp₁ s)) := by
  refine idem_of_complex (by rw [← mkComplex_fst_snd s, conj2_mkComplex]) ?_ ?_ <;>
    [rw [idemComp₂_eq]; rw [idemComp₁_eq]] <;> (apply Complex.ext <;> simp; all_goals ring)

/-- Idempotent representation of `conj3`. -/
theorem conj3_idem (s : Bicomplex) :
    conj3 s = mkIdem (star (idemComp₁ s)) (star (idemComp₂ s)) := by
  refine idem_of_complex (by rw [← mkComplex_fst_snd s, conj3_mkComplex]) ?_ ?_ <;>
    [rw [idemComp₁_eq]; rw [idemComp₂_eq]] <;> (apply Complex.ext <;> simp)

/-- Idempotent representation of `conj4`. -/
theorem conj4_idem (s : Bicomplex) :
    conj4 s = mkIdem (idemComp₁ s) (star (idemComp₂ s)) := by
  refine idem_of_complex (by rw [← mkComplex_fst_snd s, conj4_mkComplex]) ?_ ?_ <;>
    [rw [idemComp₁_eq]; rw [idemComp₂_eq]] <;> (apply Complex.ext <;> simp; ring)

/-- Idempotent representation of `conj5`. -/
theorem conj5_idem (s : Bicomplex) :
    conj5 s = mkIdem (star (idemComp₁ s)) (idemComp₂ s) := by
  refine idem_of_complex (by rw [← mkComplex_fst_snd s, conj5_mkComplex]) ?_ ?_ <;>
    [rw [idemComp₁_eq]; rw [idemComp₂_eq]] <;> (apply Complex.ext <;> simp; ring)

/-- Idempotent representation of `pseudoConj6`. -/
theorem pseudoConj6_idem (s : Bicomplex) :
    pseudoConj6 s = mkIdem (star (idemComp₂ s)) (idemComp₁ s) := by
  refine idem_of_complex (by rw [← mkComplex_fst_snd s, pseudoConj6_mkComplex]) ?_ ?_ <;>
    [rw [idemComp₂_eq]; rw [idemComp₁_eq]] <;> (apply Complex.ext <;> simp; all_goals ring)

/-- Idempotent representation of `pseudoConj7`. -/
theorem pseudoConj7_idem (s : Bicomplex) :
    pseudoConj7 s = mkIdem (idemComp₂ s) (star (idemComp₁ s)) := by
  refine idem_of_complex (by rw [← mkComplex_fst_snd s, pseudoConj7_mkComplex]) ?_ ?_ <;>
    [rw [idemComp₂_eq]; rw [idemComp₁_eq]] <;> (apply Complex.ext <;> simp; all_goals ring)

private noncomputable def idemMap (σ₁ σ₂ : ℂ ≃ₐ[ℝ] ℂ) (swap : Bool) (s : Bicomplex) :
    Bicomplex :=
  if swap then mkIdem (σ₁ (idemComp₂ s)) (σ₂ (idemComp₁ s))
  else mkIdem (σ₁ (idemComp₁ s)) (σ₂ (idemComp₂ s))

private lemma idemMap_isRealLinearMul (σ₁ σ₂ : ℂ ≃ₐ[ℝ] ℂ) (swap : Bool) :
    IsRealLinearMul (idemMap σ₁ σ₂ swap) := by
  cases swap <;>
    exact
      { map_add' := fun s t ↦ by simp [idemMap]
        map_smul' := fun r s ↦ by simp [idemMap, ← Complex.coe_algebraMap]
        map_mul' := fun s t ↦ by simp [idemMap] }

private lemma idemMap_bijective (σ₁ σ₂ : ℂ ≃ₐ[ℝ] ℂ) (swap : Bool) :
    Function.Bijective (idemMap σ₁ σ₂ swap) := by
  cases swap
  · refine Function.bijective_iff_has_inverse.mpr ⟨idemMap σ₁.symm σ₂.symm false, ?_, ?_⟩ <;>
      intro s <;> simp [idemMap]
  · refine Function.bijective_iff_has_inverse.mpr ⟨idemMap σ₂.symm σ₁.symm true, ?_, ?_⟩ <;>
      intro s <;> simp [idemMap]

private lemma idemMap_involutive_false (σ₁ σ₂ : ℂ ≃ₐ[ℝ] ℂ)
    (h1 : Function.Involutive σ₁) (h2 : Function.Involutive σ₂) :
    Function.Involutive (idemMap σ₁ σ₂ false) :=
  fun s ↦ by simp [idemMap, h1 (idemComp₁ s), h2 (idemComp₂ s)]

private lemma idemMap_involutive_true (σ : ℂ ≃ₐ[ℝ] ℂ) (h : Function.Involutive σ) :
    Function.Involutive (idemMap σ σ true) :=
  fun s ↦ by simp [idemMap, h (idemComp₁ s), h (idemComp₂ s)]

private lemma idemMap_iterate_four_true (σ₁ σ₂ : ℂ ≃ₐ[ℝ] ℂ)
    (h12 : ∀ z, σ₁ (σ₂ z) = star z) (h21 : ∀ z, σ₂ (σ₁ z) = star z) (s : Bicomplex) :
    (idemMap σ₁ σ₂ true)^[4] s = s := by
  have h2 : ∀ t, (idemMap σ₁ σ₂ true)^[2] t = mkIdem (star (idemComp₁ t)) (star (idemComp₂ t)) :=
    fun t ↦ by simp [Function.iterate_succ_apply', idemMap, h12, h21]
  change (idemMap σ₁ σ₂ true)^[2] ((idemMap σ₁ σ₂ true)^[2] s) = s
  rw [h2 s, h2]
  simp

private noncomputable abbrev idAe : ℂ ≃ₐ[ℝ] ℂ := AlgEquiv.refl
private noncomputable abbrev conjAe : ℂ ≃ₐ[ℝ] ℂ := Complex.conjAe

private lemma conj0_eq_idemMap : conj0 = idemMap idAe idAe false := by
  funext s; simp [conj0, idemMap]
private lemma conj1_eq_idemMap : conj1 = idemMap idAe idAe true := by
  funext s; rw [conj1_idem]; simp [idemMap]
private lemma conj2_eq_idemMap : conj2 = idemMap conjAe conjAe true := by
  funext s; rw [conj2_idem]; simp [idemMap]
private lemma conj3_eq_idemMap : conj3 = idemMap conjAe conjAe false := by
  funext s; rw [conj3_idem]; simp [idemMap]
private lemma conj4_eq_idemMap : conj4 = idemMap idAe conjAe false := by
  funext s; rw [conj4_idem]; simp [idemMap]
private lemma conj5_eq_idemMap : conj5 = idemMap conjAe idAe false := by
  funext s; rw [conj5_idem]; simp [idemMap]
private lemma pseudoConj6_eq_idemMap : pseudoConj6 = idemMap conjAe idAe true := by
  funext s; rw [pseudoConj6_idem]; simp [idemMap]
private lemma pseudoConj7_eq_idemMap : pseudoConj7 = idemMap idAe conjAe true := by
  funext s; rw [pseudoConj7_idem]; simp [idemMap]

/-- `conj0` is real-linear and multiplicative. -/
theorem conj0_isRealLinearMul : IsRealLinearMul conj0 :=
  conj0_eq_idemMap ▸ idemMap_isRealLinearMul idAe idAe false
/-- `conj1` is real-linear and multiplicative. -/
theorem conj1_isRealLinearMul : IsRealLinearMul conj1 :=
  conj1_eq_idemMap ▸ idemMap_isRealLinearMul idAe idAe true
/-- `conj2` is real-linear and multiplicative. -/
theorem conj2_isRealLinearMul : IsRealLinearMul conj2 :=
  conj2_eq_idemMap ▸ idemMap_isRealLinearMul conjAe conjAe true
/-- `conj3` is real-linear and multiplicative. -/
theorem conj3_isRealLinearMul : IsRealLinearMul conj3 :=
  conj3_eq_idemMap ▸ idemMap_isRealLinearMul conjAe conjAe false
/-- `conj4` is real-linear and multiplicative. -/
theorem conj4_isRealLinearMul : IsRealLinearMul conj4 :=
  conj4_eq_idemMap ▸ idemMap_isRealLinearMul idAe conjAe false
/-- `conj5` is real-linear and multiplicative. -/
theorem conj5_isRealLinearMul : IsRealLinearMul conj5 :=
  conj5_eq_idemMap ▸ idemMap_isRealLinearMul conjAe idAe false
/-- `pseudoConj6` is real-linear and multiplicative. -/
theorem pseudoConj6_isRealLinearMul : IsRealLinearMul pseudoConj6 :=
  pseudoConj6_eq_idemMap ▸ idemMap_isRealLinearMul conjAe idAe true
/-- `pseudoConj7` is real-linear and multiplicative. -/
theorem pseudoConj7_isRealLinearMul : IsRealLinearMul pseudoConj7 :=
  pseudoConj7_eq_idemMap ▸ idemMap_isRealLinearMul idAe conjAe true

/-- `conj0` is bijective. -/
theorem conj0_bijective : Function.Bijective conj0 :=
  conj0_eq_idemMap ▸ idemMap_bijective idAe idAe false
/-- `conj1` is bijective. -/
theorem conj1_bijective : Function.Bijective conj1 :=
  conj1_eq_idemMap ▸ idemMap_bijective idAe idAe true
/-- `conj2` is bijective. -/
theorem conj2_bijective : Function.Bijective conj2 :=
  conj2_eq_idemMap ▸ idemMap_bijective conjAe conjAe true
/-- `conj3` is bijective. -/
theorem conj3_bijective : Function.Bijective conj3 :=
  conj3_eq_idemMap ▸ idemMap_bijective conjAe conjAe false
/-- `conj4` is bijective. -/
theorem conj4_bijective : Function.Bijective conj4 :=
  conj4_eq_idemMap ▸ idemMap_bijective idAe conjAe false
/-- `conj5` is bijective. -/
theorem conj5_bijective : Function.Bijective conj5 :=
  conj5_eq_idemMap ▸ idemMap_bijective conjAe idAe false
/-- `pseudoConj6` is bijective. -/
theorem pseudoConj6_bijective : Function.Bijective pseudoConj6 :=
  pseudoConj6_eq_idemMap ▸ idemMap_bijective conjAe idAe true
/-- `pseudoConj7` is bijective. -/
theorem pseudoConj7_bijective : Function.Bijective pseudoConj7 :=
  pseudoConj7_eq_idemMap ▸ idemMap_bijective idAe conjAe true

/-- `conj0` is an involution of `Bicomplex`. -/
theorem conj0_isInvolution : IsInvolution conj0 := ⟨fun _ ↦ rfl, conj0_isRealLinearMul⟩
/-- `conj1` is an involution of `Bicomplex`. -/
theorem conj1_isInvolution : IsInvolution conj1 :=
  ⟨conj1_eq_idemMap ▸ idemMap_involutive_true idAe (fun _ ↦ rfl), conj1_isRealLinearMul⟩
/-- `conj2` is an involution of `Bicomplex`. -/
theorem conj2_isInvolution : IsInvolution conj2 :=
  ⟨conj2_eq_idemMap ▸ idemMap_involutive_true conjAe Complex.conj_conj, conj2_isRealLinearMul⟩
/-- `conj3` is an involution of `Bicomplex`. -/
theorem conj3_isInvolution : IsInvolution conj3 :=
  ⟨conj3_eq_idemMap ▸ idemMap_involutive_false conjAe conjAe Complex.conj_conj Complex.conj_conj,
    conj3_isRealLinearMul⟩
/-- `conj4` is an involution of `Bicomplex`. -/
theorem conj4_isInvolution : IsInvolution conj4 :=
  ⟨conj4_eq_idemMap ▸ idemMap_involutive_false idAe conjAe (fun _ ↦ rfl) Complex.conj_conj,
    conj4_isRealLinearMul⟩
/-- `conj5` is an involution of `Bicomplex`. -/
theorem conj5_isInvolution : IsInvolution conj5 :=
  ⟨conj5_eq_idemMap ▸ idemMap_involutive_false conjAe idAe Complex.conj_conj (fun _ ↦ rfl),
    conj5_isRealLinearMul⟩

/-- `pseudoConj6` is a `4`-involution of `Bicomplex`. -/
theorem pseudoConj6_isNInvolution_four : IsNInvolution 4 pseudoConj6 :=
  ⟨pseudoConj6_eq_idemMap ▸ idemMap_iterate_four_true conjAe idAe (fun _ ↦ rfl) (fun _ ↦ rfl),
    pseudoConj6_isRealLinearMul⟩
/-- `pseudoConj7` is a `4`-involution of `Bicomplex`. -/
theorem pseudoConj7_isNInvolution_four : IsNInvolution 4 pseudoConj7 :=
  ⟨pseudoConj7_eq_idemMap ▸ idemMap_iterate_four_true idAe conjAe (fun _ ↦ rfl) (fun _ ↦ rfl),
    pseudoConj7_isRealLinearMul⟩

/-- `pseudoConj6` is not a `2`-involution (`pseudoConj6 (pseudoConj6 i₁) = -i₁ ≠ i₁`). -/
theorem not_isInvolution_pseudoConj6 : ¬ IsInvolution pseudoConj6 := by
  rintro ⟨hinv, _⟩
  have h := hinv i₁
  simp only [pseudoConj6_i₁, pseudoConj6_i₂] at h
  exact i₁_ne_neg_i₁ h.symm

/-- `pseudoConj7` is not a `2`-involution (`pseudoConj7 (pseudoConj7 i₁) = -i₁ ≠ i₁`). -/
theorem not_isInvolution_pseudoConj7 : ¬ IsInvolution pseudoConj7 := by
  rintro ⟨hinv, _⟩
  have h := hinv i₁
  simp only [pseudoConj7_i₁] at h
  have hneg : pseudoConj7 (-i₂) = -pseudoConj7 i₂ := pseudoConj7_isRealLinearMul.map_neg i₂
  rw [hneg, pseudoConj7_i₂] at h
  exact i₁_ne_neg_i₁ h.symm

/-- Action of `conj0` on `mkIdem w₁ w₂`. -/
@[simp] theorem conj0_mkIdem (w₁ w₂ : ℂ) : conj0 (mkIdem w₁ w₂) = mkIdem w₁ w₂ := rfl
/-- Action of `conj1` on `mkIdem w₁ w₂`. -/
@[simp] theorem conj1_mkIdem (w₁ w₂ : ℂ) : conj1 (mkIdem w₁ w₂) = mkIdem w₂ w₁ := by
  rw [conj1_idem, idemComp₁_mkIdem, idemComp₂_mkIdem]
/-- Action of `conj2` on `mkIdem w₁ w₂`. -/
@[simp] theorem conj2_mkIdem (w₁ w₂ : ℂ) :
    conj2 (mkIdem w₁ w₂) = mkIdem (star w₂) (star w₁) := by
  rw [conj2_idem, idemComp₁_mkIdem, idemComp₂_mkIdem]
/-- Action of `conj3` on `mkIdem w₁ w₂`. -/
@[simp] theorem conj3_mkIdem (w₁ w₂ : ℂ) :
    conj3 (mkIdem w₁ w₂) = mkIdem (star w₁) (star w₂) := by
  rw [conj3_idem, idemComp₁_mkIdem, idemComp₂_mkIdem]
/-- Action of `conj4` on `mkIdem w₁ w₂`. -/
@[simp] theorem conj4_mkIdem (w₁ w₂ : ℂ) : conj4 (mkIdem w₁ w₂) = mkIdem w₁ (star w₂) := by
  rw [conj4_idem, idemComp₁_mkIdem, idemComp₂_mkIdem]
/-- Action of `conj5` on `mkIdem w₁ w₂`. -/
@[simp] theorem conj5_mkIdem (w₁ w₂ : ℂ) : conj5 (mkIdem w₁ w₂) = mkIdem (star w₁) w₂ := by
  rw [conj5_idem, idemComp₁_mkIdem, idemComp₂_mkIdem]
/-- Action of `pseudoConj6` on `mkIdem w₁ w₂`. -/
@[simp] theorem pseudoConj6_mkIdem (w₁ w₂ : ℂ) :
    pseudoConj6 (mkIdem w₁ w₂) = mkIdem (star w₂) w₁ := by
  rw [pseudoConj6_idem, idemComp₁_mkIdem, idemComp₂_mkIdem]
/-- Action of `pseudoConj7` on `mkIdem w₁ w₂`. -/
@[simp] theorem pseudoConj7_mkIdem (w₁ w₂ : ℂ) :
    pseudoConj7 (mkIdem w₁ w₂) = mkIdem w₂ (star w₁) := by
  rw [pseudoConj7_idem, idemComp₁_mkIdem, idemComp₂_mkIdem]

/-- Action of `conj0` on `e₁`. -/
@[simp] theorem conj0_e₁ : conj0 e₁ = e₁ := rfl
/-- Action of `conj0` on `e₂`. -/
@[simp] theorem conj0_e₂ : conj0 e₂ = e₂ := rfl
/-- Action of `conj1` on `e₁`. -/
@[simp] theorem conj1_e₁ : conj1 e₁ = e₂ := by rw [e₁_eq_mkIdem, e₂_eq_mkIdem, conj1_mkIdem]
/-- Action of `conj1` on `e₂`. -/
@[simp] theorem conj1_e₂ : conj1 e₂ = e₁ := by rw [e₁_eq_mkIdem, e₂_eq_mkIdem, conj1_mkIdem]
/-- Action of `conj2` on `e₁`. -/
@[simp] theorem conj2_e₁ : conj2 e₁ = e₂ := by
  simp only [e₁_eq_mkIdem, e₂_eq_mkIdem, conj2_mkIdem, star_one, star_zero]
/-- Action of `conj2` on `e₂`. -/
@[simp] theorem conj2_e₂ : conj2 e₂ = e₁ := by
  simp only [e₁_eq_mkIdem, e₂_eq_mkIdem, conj2_mkIdem, star_one, star_zero]
/-- Action of `conj3` on `e₁`. -/
@[simp] theorem conj3_e₁ : conj3 e₁ = e₁ := by
  simp only [e₁_eq_mkIdem, conj3_mkIdem, star_one, star_zero]
/-- Action of `conj3` on `e₂`. -/
@[simp] theorem conj3_e₂ : conj3 e₂ = e₂ := by
  simp only [e₂_eq_mkIdem, conj3_mkIdem, star_one, star_zero]
/-- Action of `conj4` on `e₁`. -/
@[simp] theorem conj4_e₁ : conj4 e₁ = e₁ := by rw [e₁_eq_mkIdem, conj4_mkIdem, star_zero]
/-- Action of `conj4` on `e₂`. -/
@[simp] theorem conj4_e₂ : conj4 e₂ = e₂ := by rw [e₂_eq_mkIdem, conj4_mkIdem, star_one]
/-- Action of `conj5` on `e₁`. -/
@[simp] theorem conj5_e₁ : conj5 e₁ = e₁ := by rw [e₁_eq_mkIdem, conj5_mkIdem, star_one]
/-- Action of `conj5` on `e₂`. -/
@[simp] theorem conj5_e₂ : conj5 e₂ = e₂ := by rw [e₂_eq_mkIdem, conj5_mkIdem, star_zero]
/-- Action of `pseudoConj6` on `e₁`. -/
@[simp] theorem pseudoConj6_e₁ : pseudoConj6 e₁ = e₂ := by
  simp only [e₁_eq_mkIdem, e₂_eq_mkIdem, pseudoConj6_mkIdem, star_zero]
/-- Action of `pseudoConj6` on `e₂`. -/
@[simp] theorem pseudoConj6_e₂ : pseudoConj6 e₂ = e₁ := by
  simp only [e₁_eq_mkIdem, e₂_eq_mkIdem, pseudoConj6_mkIdem, star_one]
/-- Action of `pseudoConj7` on `e₁`. -/
@[simp] theorem pseudoConj7_e₁ : pseudoConj7 e₁ = e₂ := by
  simp only [e₁_eq_mkIdem, e₂_eq_mkIdem, pseudoConj7_mkIdem, star_one]
/-- Action of `pseudoConj7` on `e₂`. -/
@[simp] theorem pseudoConj7_e₂ : pseudoConj7 e₂ = e₁ := by
  simp only [e₁_eq_mkIdem, e₂_eq_mkIdem, pseudoConj7_mkIdem, star_zero]

/-- `conj0` preserves `1`. -/
@[simp] theorem conj0_one : conj0 1 = 1 := rfl
/-- `conj0` preserves `0`. -/
@[simp] theorem conj0_zero : conj0 0 = 0 := rfl
/-- `conj0` distributes over addition. -/
@[simp] theorem conj0_add (s t : Bicomplex) : conj0 (s + t) = conj0 s + conj0 t := rfl
/-- `conj0` commutes with negation. -/
@[simp] theorem conj0_neg (s : Bicomplex) : conj0 (-s) = -conj0 s := rfl
/-- `conj0` preserves differences. -/
@[simp] theorem conj0_sub (s t : Bicomplex) : conj0 (s - t) = conj0 s - conj0 t := rfl
/-- `conj0` commutes with real scalar multiplication. -/
@[simp] theorem conj0_smul (r : ℝ) (s : Bicomplex) : conj0 (r • s) = r • conj0 s := rfl
/-- `conj0` distributes over multiplication. -/
@[simp] theorem conj0_mul (s t : Bicomplex) : conj0 (s * t) = conj0 s * conj0 t := rfl
/-- `conj0` is involutive. -/
@[simp] theorem conj0_conj0 (s : Bicomplex) : conj0 (conj0 s) = s := rfl

private lemma c1h : IsRealLinearMul conj1 := conj1_isRealLinearMul
private lemma c2h : IsRealLinearMul conj2 := conj2_isRealLinearMul
private lemma c3h : IsRealLinearMul conj3 := conj3_isRealLinearMul
private lemma c4h : IsRealLinearMul conj4 := conj4_isRealLinearMul
private lemma c5h : IsRealLinearMul conj5 := conj5_isRealLinearMul

/-- `conj1` preserves `1`. -/
@[simp] theorem conj1_one : conj1 1 = 1 := conj1_isInvolution.map_one
/-- `conj1` preserves `0`. -/
@[simp] theorem conj1_zero : conj1 0 = 0 := c1h.map_zero
/-- `conj1` distributes over addition. -/
@[simp] theorem conj1_add (s t : Bicomplex) : conj1 (s + t) = conj1 s + conj1 t := c1h.map_add s t
/-- `conj1` commutes with negation. -/
@[simp] theorem conj1_neg (s : Bicomplex) : conj1 (-s) = -conj1 s := c1h.map_neg s
/-- `conj1` preserves differences. -/
@[simp] theorem conj1_sub (s t : Bicomplex) : conj1 (s - t) = conj1 s - conj1 t := c1h.map_sub s t
/-- `conj1` commutes with real scalar multiplication. -/
@[simp] theorem conj1_smul (r : ℝ) (s : Bicomplex) : conj1 (r • s) = r • conj1 s := c1h.map_smul r s
/-- `conj1` distributes over multiplication. -/
@[simp] theorem conj1_mul (s t : Bicomplex) : conj1 (s * t) = conj1 s * conj1 t := c1h.map_mul s t
/-- `conj1` is involutive. -/
@[simp] theorem conj1_conj1 (s : Bicomplex) : conj1 (conj1 s) = s := conj1_isInvolution.1 s

/-- `conj2` preserves `1`. -/
@[simp] theorem conj2_one : conj2 1 = 1 := conj2_isInvolution.map_one
/-- `conj2` preserves `0`. -/
@[simp] theorem conj2_zero : conj2 0 = 0 := c2h.map_zero
/-- `conj2` distributes over addition. -/
@[simp] theorem conj2_add (s t : Bicomplex) : conj2 (s + t) = conj2 s + conj2 t := c2h.map_add s t
/-- `conj2` commutes with negation. -/
@[simp] theorem conj2_neg (s : Bicomplex) : conj2 (-s) = -conj2 s := c2h.map_neg s
/-- `conj2` preserves differences. -/
@[simp] theorem conj2_sub (s t : Bicomplex) : conj2 (s - t) = conj2 s - conj2 t := c2h.map_sub s t
/-- `conj2` commutes with real scalar multiplication. -/
@[simp] theorem conj2_smul (r : ℝ) (s : Bicomplex) : conj2 (r • s) = r • conj2 s := c2h.map_smul r s
/-- `conj2` distributes over multiplication. -/
@[simp] theorem conj2_mul (s t : Bicomplex) : conj2 (s * t) = conj2 s * conj2 t := c2h.map_mul s t
/-- `conj2` is involutive. -/
@[simp] theorem conj2_conj2 (s : Bicomplex) : conj2 (conj2 s) = s := conj2_isInvolution.1 s

/-- `conj3` preserves `1`. -/
@[simp] theorem conj3_one : conj3 1 = 1 := conj3_isInvolution.map_one
/-- `conj3` preserves `0`. -/
@[simp] theorem conj3_zero : conj3 0 = 0 := c3h.map_zero
/-- `conj3` distributes over addition. -/
@[simp] theorem conj3_add (s t : Bicomplex) : conj3 (s + t) = conj3 s + conj3 t := c3h.map_add s t
/-- `conj3` commutes with negation. -/
@[simp] theorem conj3_neg (s : Bicomplex) : conj3 (-s) = -conj3 s := c3h.map_neg s
/-- `conj3` preserves differences. -/
@[simp] theorem conj3_sub (s t : Bicomplex) : conj3 (s - t) = conj3 s - conj3 t := c3h.map_sub s t
/-- `conj3` commutes with real scalar multiplication. -/
@[simp] theorem conj3_smul (r : ℝ) (s : Bicomplex) : conj3 (r • s) = r • conj3 s := c3h.map_smul r s
/-- `conj3` distributes over multiplication. -/
@[simp] theorem conj3_mul (s t : Bicomplex) : conj3 (s * t) = conj3 s * conj3 t := c3h.map_mul s t
/-- `conj3` is involutive. -/
@[simp] theorem conj3_conj3 (s : Bicomplex) : conj3 (conj3 s) = s := conj3_isInvolution.1 s

/-- `conj4` preserves `1`. -/
@[simp] theorem conj4_one : conj4 1 = 1 := conj4_isInvolution.map_one
/-- `conj4` preserves `0`. -/
@[simp] theorem conj4_zero : conj4 0 = 0 := c4h.map_zero
/-- `conj4` distributes over addition. -/
@[simp] theorem conj4_add (s t : Bicomplex) : conj4 (s + t) = conj4 s + conj4 t := c4h.map_add s t
/-- `conj4` commutes with negation. -/
@[simp] theorem conj4_neg (s : Bicomplex) : conj4 (-s) = -conj4 s := c4h.map_neg s
/-- `conj4` preserves differences. -/
@[simp] theorem conj4_sub (s t : Bicomplex) : conj4 (s - t) = conj4 s - conj4 t := c4h.map_sub s t
/-- `conj4` commutes with real scalar multiplication. -/
@[simp] theorem conj4_smul (r : ℝ) (s : Bicomplex) : conj4 (r • s) = r • conj4 s := c4h.map_smul r s
/-- `conj4` distributes over multiplication. -/
@[simp] theorem conj4_mul (s t : Bicomplex) : conj4 (s * t) = conj4 s * conj4 t := c4h.map_mul s t
/-- `conj4` is involutive. -/
@[simp] theorem conj4_conj4 (s : Bicomplex) : conj4 (conj4 s) = s := conj4_isInvolution.1 s

/-- `conj5` preserves `1`. -/
@[simp] theorem conj5_one : conj5 1 = 1 := conj5_isInvolution.map_one
/-- `conj5` preserves `0`. -/
@[simp] theorem conj5_zero : conj5 0 = 0 := c5h.map_zero
/-- `conj5` distributes over addition. -/
@[simp] theorem conj5_add (s t : Bicomplex) : conj5 (s + t) = conj5 s + conj5 t := c5h.map_add s t
/-- `conj5` commutes with negation. -/
@[simp] theorem conj5_neg (s : Bicomplex) : conj5 (-s) = -conj5 s := c5h.map_neg s
/-- `conj5` preserves differences. -/
@[simp] theorem conj5_sub (s t : Bicomplex) : conj5 (s - t) = conj5 s - conj5 t := c5h.map_sub s t
/-- `conj5` commutes with real scalar multiplication. -/
@[simp] theorem conj5_smul (r : ℝ) (s : Bicomplex) : conj5 (r • s) = r • conj5 s := c5h.map_smul r s
/-- `conj5` distributes over multiplication. -/
@[simp] theorem conj5_mul (s t : Bicomplex) : conj5 (s * t) = conj5 s * conj5 t := c5h.map_mul s t
/-- `conj5` is involutive. -/
@[simp] theorem conj5_conj5 (s : Bicomplex) : conj5 (conj5 s) = s := conj5_isInvolution.1 s

private lemma p6h : IsRealLinearMul pseudoConj6 := pseudoConj6_isRealLinearMul
private lemma p7h : IsRealLinearMul pseudoConj7 := pseudoConj7_isRealLinearMul

/-- `pseudoConj6` preserves `1`. -/
@[simp] theorem pseudoConj6_one : pseudoConj6 1 = 1 :=
  pseudoConj6_isNInvolution_four.map_one (by decide)
/-- `pseudoConj6` preserves `0`. -/
@[simp] theorem pseudoConj6_zero : pseudoConj6 0 = 0 := p6h.map_zero
/-- `pseudoConj6` distributes over addition. -/
@[simp] theorem pseudoConj6_add (s t : Bicomplex) :
    pseudoConj6 (s + t) = pseudoConj6 s + pseudoConj6 t := p6h.map_add s t
/-- `pseudoConj6` commutes with negation. -/
@[simp] theorem pseudoConj6_neg (s : Bicomplex) : pseudoConj6 (-s) = -pseudoConj6 s := p6h.map_neg s
/-- `pseudoConj6` preserves differences. -/
@[simp] theorem pseudoConj6_sub (s t : Bicomplex) :
    pseudoConj6 (s - t) = pseudoConj6 s - pseudoConj6 t := p6h.map_sub s t
/-- `pseudoConj6` commutes with real scalar multiplication. -/
@[simp] theorem pseudoConj6_smul (r : ℝ) (s : Bicomplex) :
    pseudoConj6 (r • s) = r • pseudoConj6 s := p6h.map_smul r s
/-- `pseudoConj6` distributes over multiplication. -/
@[simp] theorem pseudoConj6_mul (s t : Bicomplex) :
    pseudoConj6 (s * t) = pseudoConj6 s * pseudoConj6 t := p6h.map_mul s t

/-- `pseudoConj7` preserves `1`. -/
@[simp] theorem pseudoConj7_one : pseudoConj7 1 = 1 :=
  pseudoConj7_isNInvolution_four.map_one (by decide)
/-- `pseudoConj7` preserves `0`. -/
@[simp] theorem pseudoConj7_zero : pseudoConj7 0 = 0 := p7h.map_zero
/-- `pseudoConj7` distributes over addition. -/
@[simp] theorem pseudoConj7_add (s t : Bicomplex) :
    pseudoConj7 (s + t) = pseudoConj7 s + pseudoConj7 t := p7h.map_add s t
/-- `pseudoConj7` commutes with negation. -/
@[simp] theorem pseudoConj7_neg (s : Bicomplex) : pseudoConj7 (-s) = -pseudoConj7 s := p7h.map_neg s
/-- `pseudoConj7` preserves differences. -/
@[simp] theorem pseudoConj7_sub (s t : Bicomplex) :
    pseudoConj7 (s - t) = pseudoConj7 s - pseudoConj7 t := p7h.map_sub s t
/-- `pseudoConj7` commutes with real scalar multiplication. -/
@[simp] theorem pseudoConj7_smul (r : ℝ) (s : Bicomplex) :
    pseudoConj7 (r • s) = r • pseudoConj7 s := p7h.map_smul r s
/-- `pseudoConj7` distributes over multiplication. -/
@[simp] theorem pseudoConj7_mul (s t : Bicomplex) :
    pseudoConj7 (s * t) = pseudoConj7 s * pseudoConj7 t := p7h.map_mul s t

/-- `conj0` bundled as an `ℝ`-algebra automorphism of `Bicomplex`. -/
noncomputable def conj0Equiv : Bicomplex ≃ₐ[ℝ] Bicomplex :=
  conj0_isRealLinearMul.toAlgEquiv conj0_bijective
/-- `conj1` bundled as an `ℝ`-algebra automorphism of `Bicomplex`. -/
noncomputable def conj1Equiv : Bicomplex ≃ₐ[ℝ] Bicomplex :=
  conj1_isRealLinearMul.toAlgEquiv conj1_bijective
/-- `conj2` bundled as an `ℝ`-algebra automorphism of `Bicomplex`. -/
noncomputable def conj2Equiv : Bicomplex ≃ₐ[ℝ] Bicomplex :=
  conj2_isRealLinearMul.toAlgEquiv conj2_bijective
/-- `conj3` bundled as an `ℝ`-algebra automorphism of `Bicomplex`. -/
noncomputable def conj3Equiv : Bicomplex ≃ₐ[ℝ] Bicomplex :=
  conj3_isRealLinearMul.toAlgEquiv conj3_bijective
/-- `conj4` bundled as an `ℝ`-algebra automorphism of `Bicomplex`. -/
noncomputable def conj4Equiv : Bicomplex ≃ₐ[ℝ] Bicomplex :=
  conj4_isRealLinearMul.toAlgEquiv conj4_bijective
/-- `conj5` bundled as an `ℝ`-algebra automorphism of `Bicomplex`. -/
noncomputable def conj5Equiv : Bicomplex ≃ₐ[ℝ] Bicomplex :=
  conj5_isRealLinearMul.toAlgEquiv conj5_bijective
/-- `pseudoConj6` bundled as an `ℝ`-algebra automorphism of `Bicomplex`. -/
noncomputable def pseudoConj6Equiv : Bicomplex ≃ₐ[ℝ] Bicomplex :=
  pseudoConj6_isRealLinearMul.toAlgEquiv pseudoConj6_bijective
/-- `pseudoConj7` bundled as an `ℝ`-algebra automorphism of `Bicomplex`. -/
noncomputable def pseudoConj7Equiv : Bicomplex ≃ₐ[ℝ] Bicomplex :=
  pseudoConj7_isRealLinearMul.toAlgEquiv pseudoConj7_bijective

/-- Evaluation of `conj0Equiv`. -/
@[simp] theorem conj0Equiv_apply (s : Bicomplex) : conj0Equiv s = conj0 s := rfl
/-- Evaluation of `conj1Equiv`. -/
@[simp] theorem conj1Equiv_apply (s : Bicomplex) : conj1Equiv s = conj1 s := rfl
/-- Evaluation of `conj2Equiv`. -/
@[simp] theorem conj2Equiv_apply (s : Bicomplex) : conj2Equiv s = conj2 s := rfl
/-- Evaluation of `conj3Equiv`. -/
@[simp] theorem conj3Equiv_apply (s : Bicomplex) : conj3Equiv s = conj3 s := rfl
/-- Evaluation of `conj4Equiv`. -/
@[simp] theorem conj4Equiv_apply (s : Bicomplex) : conj4Equiv s = conj4 s := rfl
/-- Evaluation of `conj5Equiv`. -/
@[simp] theorem conj5Equiv_apply (s : Bicomplex) : conj5Equiv s = conj5 s := rfl
/-- Evaluation of `pseudoConj6Equiv`. -/
@[simp] theorem pseudoConj6Equiv_apply (s : Bicomplex) : pseudoConj6Equiv s = pseudoConj6 s := rfl
/-- Evaluation of `pseudoConj7Equiv`. -/
@[simp] theorem pseudoConj7Equiv_apply (s : Bicomplex) : pseudoConj7Equiv s = pseudoConj7 s := rfl

end ConjugatesAndPseudoConjugates

section ClassificationOfInvolutions

/-- Indexed tuple `(i₁, -i₁, i₂, -i₂)` of the four signed imaginary units of `Bicomplex`. -/
def imagUnitVec : Fin 4 → Bicomplex := ![i₁, -i₁, i₂, -i₂]

/-- The indexed tuple `imagUnitVec` is injective. -/
theorem imagUnitVec_injective : Function.Injective imagUnitVec := by
  intro a b hab
  fin_cases a <;> fin_cases b <;>
    first
    | rfl
    | exact absurd hab i₁_ne_neg_i₁
    | exact absurd hab i₁_ne_i₂
    | exact absurd hab i₁_ne_neg_i₂
    | exact absurd hab.symm i₁_ne_neg_i₁
    | exact absurd hab neg_i₁_ne_i₂
    | exact absurd hab neg_i₁_ne_neg_i₂
    | exact absurd hab.symm i₁_ne_i₂
    | exact absurd hab.symm neg_i₁_ne_i₂
    | exact absurd hab i₂_ne_neg_i₂
    | exact absurd hab.symm i₁_ne_neg_i₂
    | exact absurd hab.symm neg_i₁_ne_neg_i₂
    | exact absurd hab.symm i₂_ne_neg_i₂

/-- Every element of `signedImagUnits` appears in `imagUnitVec`. -/
theorem exists_imagUnitVec_eq {u : Bicomplex} (hu : u ∈ signedImagUnits) :
    ∃ k : Fin 4, imagUnitVec k = u := by
  rcases hu with rfl | rfl | rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨3, rfl⟩

/-- Every entry of `imagUnitVec` belongs to `signedImagUnits`. -/
theorem imagUnitVec_mem (k : Fin 4) : imagUnitVec k ∈ signedImagUnits := by
  fin_cases k <;> simp [imagUnitVec, signedImagUnits]

private noncomputable def conjSeq : Fin 8 → Bicomplex → Bicomplex :=
  ![conj0, conj1, conj2, conj3, conj4, conj5, pseudoConj6, pseudoConj7]

private def conjUnitTags : Fin 8 → Fin 4 × Fin 4 :=
  ![(0, 2), (0, 3), (1, 2), (1, 3), (3, 1), (2, 0), (2, 1), (3, 0)]

private lemma conjUnitTags_injective : Function.Injective conjUnitTags := by
  intro a b h; revert a b h; decide

private lemma conjSeq_apply_units (k : Fin 8) :
    (conjSeq k i₁, conjSeq k i₂) =
      (imagUnitVec (conjUnitTags k).1, imagUnitVec (conjUnitTags k).2) := by
  fin_cases k <;> simp [conjSeq, conjUnitTags, imagUnitVec]

private lemma conjSeq_injective : Function.Injective conjSeq := by
  intro a b hab
  have hu : (conjSeq a i₁, conjSeq a i₂) = (conjSeq b i₁, conjSeq b i₂) := by rw [hab]
  rw [conjSeq_apply_units a, conjSeq_apply_units b] at hu
  obtain ⟨h1, h2⟩ := Prod.mk.inj hu
  exact conjUnitTags_injective (Prod.ext (imagUnitVec_injective h1) (imagUnitVec_injective h2))

private lemma mem_conjSeq (k : Fin 8) :
    conjSeq k = conj0 ∨ conjSeq k = conj1 ∨ conjSeq k = conj2 ∨ conjSeq k = conj3 ∨
      conjSeq k = conj4 ∨ conjSeq k = conj5 ∨ conjSeq k = pseudoConj6 ∨
      conjSeq k = pseudoConj7 := by
  fin_cases k <;> simp [conjSeq]

private lemma exists_conjSeq_eq {f : Bicomplex → Bicomplex}
    (hf : f = conj0 ∨ f = conj1 ∨ f = conj2 ∨ f = conj3 ∨
      f = conj4 ∨ f = conj5 ∨ f = pseudoConj6 ∨ f = pseudoConj7) :
    ∃ k : Fin 8, conjSeq k = f := by
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩ |
      exact ⟨4, rfl⟩ | exact ⟨5, rfl⟩ | exact ⟨6, rfl⟩ | exact ⟨7, rfl⟩

/-- The eight conjugates and pseudo-conjugates are pairwise distinct. -/
theorem conjList_nodup :
    ([conj0, conj1, conj2, conj3, conj4, conj5, pseudoConj6, pseudoConj7] :
      List (Bicomplex → Bicomplex)).Nodup := by
  have hlist :
      ([conj0, conj1, conj2, conj3, conj4, conj5, pseudoConj6, pseudoConj7] :
        List (Bicomplex → Bicomplex)) = (List.finRange 8).map conjSeq := by
    simp [List.finRange, conjSeq]
  rw [hlist]
  exact (List.nodup_finRange 8).map conjSeq_injective

/-- Pairwise distinctness of the eight conjugates and pseudo-conjugates. -/
theorem conjList_pairwise_ne :
    ([conj0, conj1, conj2, conj3, conj4, conj5, pseudoConj6, pseudoConj7] :
      List (Bicomplex → Bicomplex)).Pairwise (· ≠ ·) :=
  List.nodup_iff_pairwise_ne.mp conjList_nodup

/-- Characterization of all bijective `ℝ`-linear multiplicative self-maps of `Bicomplex`. -/
theorem bijective_realLinearMul_iff (f : Bicomplex → Bicomplex) :
    (Function.Bijective f ∧ IsRealLinearMul f) ↔
      f = conj0 ∨ f = conj1 ∨ f = conj2 ∨ f = conj3 ∨
        f = conj4 ∨ f = conj5 ∨ f = pseudoConj6 ∨ f = pseudoConj7 := by
  constructor
  · rintro ⟨hbij, hf⟩
    have hi1 : f i₁ = i₁ ∨ f i₁ = -i₁ ∨ f i₁ = i₂ ∨ f i₁ = -i₂ := by
      simpa [signedImagUnits, or_assoc] using
        map_signedImagUnits hf hbij (by simp [signedImagUnits] : i₁ ∈ signedImagUnits)
    have hi2 : f i₂ = i₁ ∨ f i₂ = -i₁ ∨ f i₂ = i₂ ∨ f i₂ = -i₂ := by
      simpa [signedImagUnits, or_assoc] using
        map_signedImagUnits hf hbij (by simp [signedImagUnits] : i₂ ∈ signedImagUnits)
    have hneq : f i₂ ≠ f i₁ := fun h ↦ i₁_ne_i₂ (hbij.injective h).symm
    have hneneg : f i₂ ≠ -f i₁ := by
      intro h; rw [← hf.map_neg] at h; exact neg_i₁_ne_i₂ (hbij.injective h).symm
    let mk {g : Bicomplex → Bicomplex} (hg : IsRealLinearMul g) (hgb : Function.Bijective g)
        (e1 : f i₁ = g i₁) (e2 : f i₂ = g i₂) : f = g :=
      eq_on_bicomplex_of_eq_on_units hf hg hbij hgb e1 e2
    rcases hi1 with h1 | h1 | h1 | h1 <;> rcases hi2 with h2 | h2 | h2 | h2
    · exact absurd (by simp [h1, h2]) hneq
    · exact absurd (by simp [h1, h2]) hneneg
    · exact Or.inl (mk conj0_isRealLinearMul conj0_bijective (by simp [h1]) (by simp [h2]))
    · exact Or.inr (Or.inl (mk c1h conj1_bijective (by simp [h1]) (by simp [h2])))
    · exact absurd (by simp [h1, h2]) hneneg
    · exact absurd (by simp [h1, h2]) hneq
    · exact Or.inr (Or.inr (Or.inl (mk c2h conj2_bijective (by simp [h1]) (by simp [h2]))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl
        (mk c3h conj3_bijective (by simp [h1]) (by simp [h2])))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (mk c5h conj5_bijective (by simp [h1]) (by simp [h2])))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (mk p6h pseudoConj6_bijective (by simp [h1]) (by simp [h2]))))))))
    · exact absurd (by simp [h1, h2]) hneq
    · exact absurd (by simp [h1, h2]) hneneg
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (mk p7h pseudoConj7_bijective (by simp [h1]) (by simp [h2]))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (mk c4h conj4_bijective (by simp [h1]) (by simp [h2]))))))
    · exact absurd (by simp [h1, h2]) hneneg
    · exact absurd (by simp [h1, h2]) hneq
  · rintro h
    obtain ⟨k, rfl⟩ := exists_conjSeq_eq h
    fin_cases k <;> simp [conjSeq, conj0_bijective, conj1_bijective, conj2_bijective,
      conj3_bijective, conj4_bijective, conj5_bijective, pseudoConj6_bijective,
      pseudoConj7_bijective, conj0_isRealLinearMul, c1h, c2h, c3h, c4h, c5h,
      pseudoConj6_isRealLinearMul, pseudoConj7_isRealLinearMul]

/-- There are exactly `8` bijective `ℝ`-linear multiplicative self-maps of `Bicomplex`. -/
theorem card_bijective_realLinearMul :
    Nat.card { f : Bicomplex → Bicomplex // Function.Bijective f ∧ IsRealLinearMul f } = 8 := by
  have hbij : Function.Bijective
      (fun k : Fin 8 ↦
        (⟨conjSeq k, (bijective_realLinearMul_iff (conjSeq k)).mpr (mem_conjSeq k)⟩ :
          { f : Bicomplex → Bicomplex // Function.Bijective f ∧ IsRealLinearMul f })) :=
    ⟨fun a b hab ↦ conjSeq_injective (congrArg Subtype.val hab),
      fun ⟨f, hf⟩ ↦ let ⟨k, hk⟩ := exists_conjSeq_eq ((bijective_realLinearMul_iff f).mp hf)
        ⟨k, Subtype.ext hk⟩⟩
  exact (Nat.card_congr (Equiv.ofBijective _ hbij)).symm.trans (Nat.card_fin 8)

/-- Classification of bicomplex involutions: `IsInvolution f` holds iff `f` is one of `conj0`
through `conj5`. -/
theorem isInvolution_iff (f : Bicomplex → Bicomplex) :
    IsInvolution f ↔
      f = conj0 ∨ f = conj1 ∨ f = conj2 ∨ f = conj3 ∨ f = conj4 ∨ f = conj5 := by
  constructor
  · intro hf
    rcases (bijective_realLinearMul_iff f).mp ⟨hf.bijective, hf.2⟩ with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    · exact absurd hf not_isInvolution_pseudoConj6
    · exact absurd hf not_isInvolution_pseudoConj7
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact conj0_isInvolution
    · exact conj1_isInvolution
    · exact conj2_isInvolution
    · exact conj3_isInvolution
    · exact conj4_isInvolution
    · exact conj5_isInvolution

/-- There are exactly `6` bicomplex involutions. -/
theorem card_isInvolution : Nat.card { f : Bicomplex → Bicomplex // IsInvolution f } = 6 := by
  let seq6 : Fin 6 → Bicomplex → Bicomplex := ![conj0, conj1, conj2, conj3, conj4, conj5]
  have hinj6 : Function.Injective seq6 := fun a b hab ↦
    Fin.castSucc_injective 6 (Fin.castSucc_injective 7 (conjSeq_injective
      (by fin_cases a <;> fin_cases b <;> simp only [seq6, conjSeq] at hab ⊢ <;> exact hab)))
  have hbij : Function.Bijective
      (fun k : Fin 6 ↦
        (⟨seq6 k, (isInvolution_iff (seq6 k)).mpr (by fin_cases k <;> simp [seq6])⟩ :
          { f : Bicomplex → Bicomplex // IsInvolution f })) := by
    refine ⟨fun a b hab ↦ hinj6 (congrArg Subtype.val hab), ?_⟩
    rintro ⟨f, hf⟩
    rcases (isInvolution_iff f).mp hf with rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ |
        exact ⟨3, rfl⟩ | exact ⟨4, rfl⟩ | exact ⟨5, rfl⟩
  exact (Nat.card_congr (Equiv.ofBijective _ hbij)).symm.trans (Nat.card_fin 6)

/-- Counterexample at `i₁` disproving the swapped idempotent formulas for `conj4` and `conj5`
in the paper's idempotent table. -/
theorem errata_idem_conj4_conj5_counterexample :
    conj4 i₁ ≠ mkIdem (star (idemComp₁ i₁)) (idemComp₂ i₁) ∧
      conj5 i₁ ≠ mkIdem (idemComp₁ i₁) (star (idemComp₂ i₁)) := by
  constructor <;>
    · intro h; have c := congrArg idemComp₁ h; simp [Complex.ext_iff] at c; norm_num at c

end ClassificationOfInvolutions

section PermutationEmbeddingAndNInvolutions

/-- Permutation of `(i₁, -i₁, i₂, -i₂)` induced by a bijective `ℝ`-linear multiplicative map. -/
noncomputable def permOfBijective
    (f : { f : Bicomplex → Bicomplex // Function.Bijective f ∧ IsRealLinearMul f }) :
    Equiv.Perm (Fin 4) :=
  let toFun : Fin 4 → Fin 4 := fun k ↦
    Classical.choose (exists_imagUnitVec_eq (map_signedImagUnits f.2.2 f.2.1 (imagUnitVec_mem k)))
  have hspec : ∀ k : Fin 4, imagUnitVec (toFun k) = f.1 (imagUnitVec k) := fun k ↦
    Classical.choose_spec
      (exists_imagUnitVec_eq (map_signedImagUnits f.2.2 f.2.1 (imagUnitVec_mem k)))
  have hinj : Function.Injective toFun := fun a b hab ↦
    imagUnitVec_injective (f.2.1.injective (by rw [← hspec a, ← hspec b, hab]))
  Equiv.ofBijective toFun ((Fintype.bijective_iff_injective_and_card toFun).mpr ⟨hinj, rfl⟩)

/-- Characterizing action of `permOfBijective f` on the indexed tuple `(i₁, -i₁, i₂, -i₂)`. -/
theorem imagUnitVec_permOfBijective
    (f : { f : Bicomplex → Bicomplex // Function.Bijective f ∧ IsRealLinearMul f })
    (k : Fin 4) :
    imagUnitVec (permOfBijective f k) = f.1 (imagUnitVec k) :=
  Classical.choose_spec
    (exists_imagUnitVec_eq (map_signedImagUnits f.2.2 f.2.1 (imagUnitVec_mem k)))

/-- The embedding `permOfBijective` into `Equiv.Perm (Fin 4)` is injective. -/
theorem permOfBijective_injective : Function.Injective permOfBijective := by
  intro f g hfg
  ext1
  apply eq_on_bicomplex_of_eq_on_units f.2.2 g.2.2 f.2.1 g.2.1
  · have h0 := congrArg (fun σ : Equiv.Perm (Fin 4) ↦ imagUnitVec (σ 0)) hfg
    rwa [imagUnitVec_permOfBijective, imagUnitVec_permOfBijective] at h0
  · have h2 := congrArg (fun σ : Equiv.Perm (Fin 4) ↦ imagUnitVec (σ 2)) hfg
    rwa [imagUnitVec_permOfBijective, imagUnitVec_permOfBijective] at h2

private lemma imagUnitVec_permOfBijective_pow
    (f : { f : Bicomplex → Bicomplex // Function.Bijective f ∧ IsRealLinearMul f })
    (m : ℕ) (k : Fin 4) :
    imagUnitVec ((permOfBijective f ^ m) k) = (f.1^[m]) (imagUnitVec k) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, imagUnitVec_permOfBijective, ih,
      Function.iterate_succ_apply']

/-- If `f` is an `n`-involution (`n ≥ 1`), then `permOfBijective f ^ n = 1` in
`Equiv.Perm (Fin 4)`. -/
theorem permOfBijective_pow_eq_one {n : ℕ} (hn : 1 ≤ n)
    (f : { f : Bicomplex → Bicomplex // Function.Bijective f ∧ IsRealLinearMul f })
    (hf : IsNInvolution n f.1) : permOfBijective f ^ n = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
  refine Equiv.ext fun k ↦ imagUnitVec_injective ?_
  rw [imagUnitVec_permOfBijective_pow, hf.1 (imagUnitVec k)]
  rfl

/-- Explicit injective embedding of the `n`-involutions of `Bicomplex` into the `n`-involutions
`{ σ : Equiv.Perm (Fin 4) // σ ^ n = 1 }` of `S₄` (`n ≥ 1`), formalizing Lemma 10. -/
noncomputable def nInvolutionEmbedding {n : ℕ} (hn : 1 ≤ n) :
    { f : Bicomplex → Bicomplex // IsNInvolution n f } ↪
      { σ : Equiv.Perm (Fin 4) // σ ^ n = 1 } where
  toFun f :=
    ⟨permOfBijective ⟨f.1, f.2.bijective hn, f.2.2⟩,
      permOfBijective_pow_eq_one hn ⟨f.1, f.2.bijective hn, f.2.2⟩ f.2⟩
  inj' f g h := by
    have hval := congrArg Subtype.val h
    exact Subtype.ext (congrArg (fun x ↦ x.1) (permOfBijective_injective hval))

/-- Counterexample showing `permOfBijective f ^ 2 ≠ permOfBijective f` for `f = conj1`, disproving
the misprinted `σ^n = σ` condition for `n`-involutions in `S₄`. -/
theorem errata_s4_n_involution_counterexample :
    ∃ f : { f : Bicomplex → Bicomplex // Function.Bijective f ∧ IsRealLinearMul f },
      IsNInvolution 2 f.1 ∧ permOfBijective f ^ 2 ≠ permOfBijective f := by
  refine ⟨⟨conj1, conj1_bijective, conj1_isRealLinearMul⟩,
    (isInvolution_iff_isNInvolution_two conj1).mp conj1_isInvolution, ?_⟩
  intro h
  have hpow : permOfBijective ⟨conj1, conj1_bijective, conj1_isRealLinearMul⟩ ^ 2 = 1 :=
    permOfBijective_pow_eq_one (by decide) _
      ((isInvolution_iff_isNInvolution_two conj1).mp conj1_isInvolution)
  rw [hpow] at h
  have h2 := congrArg (fun σ : Equiv.Perm (Fin 4) ↦ imagUnitVec (σ 2)) h
  rw [Equiv.Perm.one_apply, imagUnitVec_permOfBijective] at h2
  exact i₂_ne_neg_i₂ (by simpa [imagUnitVec] using h2)

private lemma ne_of_apply_ne {f g : Bicomplex → Bicomplex} (x : Bicomplex) (h : f x ≠ g x) :
    f ≠ g := fun hfg ↦ h (congrArg (fun φ ↦ φ x) hfg)

private lemma iterate_two_mul {α : Type*} {g : α → α} (hg : Function.Involutive g)
    (k : ℕ) (s : α) : g^[2 * k] s = s := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ, Function.iterate_add_apply, Function.iterate_succ_apply',
      Function.iterate_one, hg, ih]

private lemma iterate_eq_self_iff_two_dvd {g : Bicomplex → Bicomplex}
    (hg : Function.Involutive g) (hne : g ≠ conj0) (n : ℕ) :
    (∀ s, g^[n] s = s) ↔ 2 ∣ n := by
  constructor
  · intro h
    by_contra hnot
    have hmod : n % 2 = 1 := Nat.mod_two_ne_zero.mp (Nat.dvd_iff_mod_eq_zero.not.mp hnot)
    apply hne
    funext s
    have hs := h s
    rw [show n = 2 * (n / 2) + 1 by omega, Function.iterate_add_apply, Function.iterate_one,
      iterate_two_mul hg] at hs
    exact hs
  · rintro ⟨k, rfl⟩ s
    exact iterate_two_mul hg k s

private lemma iterate_four_mul {α : Type*} {g : α → α} (hg : ∀ s, g^[4] s = s)
    (k : ℕ) (s : α) : g^[4 * k] s = s := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.mul_succ, Function.iterate_add_apply, hg, ih]

private lemma iterate_four_eq_self_iff_four_dvd {g : Bicomplex → Bicomplex}
    (hg4 : ∀ s, g^[4] s = s) (h1 : g^[1] i₁ ≠ i₁) (h2 : g^[2] i₁ ≠ i₁) (h3 : g^[3] i₁ ≠ i₁)
    (n : ℕ) : (∀ s, g^[n] s = s) ↔ 4 ∣ n := by
  constructor
  · intro h
    by_contra hnot
    have hlt : n % 4 < 4 := Nat.mod_lt n (by decide)
    have hne0 : n % 4 ≠ 0 := Nat.dvd_iff_mod_eq_zero.not.mp hnot
    have hi1 : g^[n] i₁ = g^[n % 4] i₁ := by
      conv_lhs => rw [← Nat.div_add_mod n 4]
      rw [Function.iterate_add_apply, iterate_four_mul hg4]
    have hfix := h i₁
    rw [hi1] at hfix
    rcases (by omega : n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3) with r | r | r <;> rw [r] at hfix
    · exact h1 hfix
    · exact h2 hfix
    · exact h3 hfix
  · rintro ⟨k, rfl⟩ s
    exact iterate_four_mul hg4 k s

private lemma pseudoConj6_iterate_iff_four_dvd (n : ℕ) :
    (∀ s, pseudoConj6^[n] s = s) ↔ 4 ∣ n :=
  iterate_four_eq_self_iff_four_dvd pseudoConj6_isNInvolution_four.1 (by simp [i₁_ne_i₂.symm])
    (by simp [Function.iterate_succ_apply', i₁_ne_neg_i₁.symm])
    (by simp [Function.iterate_succ_apply', i₁_ne_neg_i₂.symm]) n

private lemma pseudoConj7_iterate_iff_four_dvd (n : ℕ) :
    (∀ s, pseudoConj7^[n] s = s) ↔ 4 ∣ n :=
  iterate_four_eq_self_iff_four_dvd pseudoConj7_isNInvolution_four.1 (by simp [i₁_ne_neg_i₂.symm])
    (by simp [Function.iterate_succ_apply', i₁_ne_neg_i₁.symm])
    (by simp [Function.iterate_succ_apply', i₁_ne_i₂.symm]) n

private lemma conj0_iterate (n : ℕ) (s : Bicomplex) : conj0^[n] s = s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, conj0_apply]

private lemma conj1_ne_conj0 : conj1 ≠ conj0 := ne_of_apply_ne i₂ (by simp [i₂_ne_neg_i₂.symm])
private lemma conj2_ne_conj0 : conj2 ≠ conj0 := ne_of_apply_ne i₁ (by simp [i₁_ne_neg_i₁.symm])
private lemma conj3_ne_conj0 : conj3 ≠ conj0 := ne_of_apply_ne i₁ (by simp [i₁_ne_neg_i₁.symm])
private lemma conj4_ne_conj0 : conj4 ≠ conj0 := ne_of_apply_ne i₁ (by simp [i₁_ne_neg_i₂.symm])
private lemma conj5_ne_conj0 : conj5 ≠ conj0 := ne_of_apply_ne i₁ (by simp [i₁_ne_i₂.symm])

private lemma not_isNInv_of_not_two {n : ℕ} (hn : ¬ 2 ∣ n) {g : Bicomplex → Bicomplex}
    (hg : IsInvolution g) (hne : g ≠ conj0) (hf : IsNInvolution n g) : False :=
  hn ((iterate_eq_self_iff_two_dvd hg.1 hne n).mp hf.1)

private lemma isNInvolution_of_two_dvd {n : ℕ} (hn2 : 2 ∣ n) {g : Bicomplex → Bicomplex}
    (hg : IsInvolution g) (hne : g ≠ conj0) : IsNInvolution n g :=
  ⟨(iterate_eq_self_iff_two_dvd hg.1 hne n).mpr hn2, hg.2⟩

private lemma isNInvolution_of_conj_mem {n : ℕ} (hn2 : 2 ∣ n) {f : Bicomplex → Bicomplex}
    (hf : f = conj0 ∨ f = conj1 ∨ f = conj2 ∨ f = conj3 ∨ f = conj4 ∨ f = conj5) :
    IsNInvolution n f := by
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨conj0_iterate n, conj0_isRealLinearMul⟩
  · exact isNInvolution_of_two_dvd hn2 conj1_isInvolution conj1_ne_conj0
  · exact isNInvolution_of_two_dvd hn2 conj2_isInvolution conj2_ne_conj0
  · exact isNInvolution_of_two_dvd hn2 conj3_isInvolution conj3_ne_conj0
  · exact isNInvolution_of_two_dvd hn2 conj4_isInvolution conj4_ne_conj0
  · exact isNInvolution_of_two_dvd hn2 conj5_isInvolution conj5_ne_conj0

/-- Complete classification of `IsNInvolution n f` when `n` is not divisible by `2`. -/
theorem isNInvolution_iff_of_not_even {n : ℕ} (hn : ¬ 2 ∣ n) (f : Bicomplex → Bicomplex) :
    IsNInvolution n f ↔ f = conj0 := by
  constructor
  · intro hf
    have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (fun h0 ↦ hn ⟨0, h0⟩)
    rcases (bijective_realLinearMul_iff f).mp ⟨hf.bijective hn1, hf.2⟩ with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rfl
    · exact absurd hf (not_isNInv_of_not_two hn conj1_isInvolution conj1_ne_conj0)
    · exact absurd hf (not_isNInv_of_not_two hn conj2_isInvolution conj2_ne_conj0)
    · exact absurd hf (not_isNInv_of_not_two hn conj3_isInvolution conj3_ne_conj0)
    · exact absurd hf (not_isNInv_of_not_two hn conj4_isInvolution conj4_ne_conj0)
    · exact absurd hf (not_isNInv_of_not_two hn conj5_isInvolution conj5_ne_conj0)
    · exact absurd (dvd_trans (by decide : 2 ∣ 4)
        ((pseudoConj6_iterate_iff_four_dvd n).mp hf.1)) hn
    · exact absurd (dvd_trans (by decide : 2 ∣ 4)
        ((pseudoConj7_iterate_iff_four_dvd n).mp hf.1)) hn
  · rintro rfl
    exact ⟨conj0_iterate n, conj0_isRealLinearMul⟩

/-- Complete classification of `IsNInvolution n f` when `2 ∣ n` and `¬ 4 ∣ n`. -/
theorem isNInvolution_iff_of_two_dvd_not_four_dvd {n : ℕ} (hn2 : 2 ∣ n) (hn4 : ¬ 4 ∣ n)
    (f : Bicomplex → Bicomplex) :
    IsNInvolution n f ↔
      f = conj0 ∨ f = conj1 ∨ f = conj2 ∨ f = conj3 ∨ f = conj4 ∨ f = conj5 := by
  constructor
  · intro hf
    have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (fun h0 ↦ hn4 ⟨0, h0⟩)
    rcases (bijective_realLinearMul_iff f).mp ⟨hf.bijective hn1, hf.2⟩ with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    · exact absurd ((pseudoConj6_iterate_iff_four_dvd n).mp hf.1) hn4
    · exact absurd ((pseudoConj7_iterate_iff_four_dvd n).mp hf.1) hn4
  · exact isNInvolution_of_conj_mem hn2

/-- Complete classification of `IsNInvolution n f` when `1 ≤ n` and `4 ∣ n`. -/
theorem isNInvolution_iff_of_four_dvd {n : ℕ} (hn : 1 ≤ n) (hn4 : 4 ∣ n)
    (f : Bicomplex → Bicomplex) :
    IsNInvolution n f ↔
      f = conj0 ∨ f = conj1 ∨ f = conj2 ∨ f = conj3 ∨
        f = conj4 ∨ f = conj5 ∨ f = pseudoConj6 ∨ f = pseudoConj7 := by
  constructor
  · exact fun hf ↦ (bijective_realLinearMul_iff f).mp ⟨hf.bijective hn, hf.2⟩
  · have hn2 : 2 ∣ n := dvd_trans (by decide : 2 ∣ 4) hn4
    rintro (h | h | h | h | h | h | rfl | rfl)
    · exact isNInvolution_of_conj_mem hn2 (Or.inl h)
    · exact isNInvolution_of_conj_mem hn2 (Or.inr (Or.inl h))
    · exact isNInvolution_of_conj_mem hn2 (Or.inr (Or.inr (Or.inl h)))
    · exact isNInvolution_of_conj_mem hn2 (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact isNInvolution_of_conj_mem hn2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · exact isNInvolution_of_conj_mem hn2 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
    · exact ⟨(pseudoConj6_iterate_iff_four_dvd n).mpr hn4, pseudoConj6_isRealLinearMul⟩
    · exact ⟨(pseudoConj7_iterate_iff_four_dvd n).mpr hn4, pseudoConj7_isRealLinearMul⟩

/-- For any prime `p ≥ 3`, the only `p`-involution of `Bicomplex` is `conj0`. -/
theorem eq_id_of_isNInvolution_prime {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p)
    {f : Bicomplex → Bicomplex} (hf : IsNInvolution p f) : f = conj0 :=
  (isNInvolution_iff_of_not_even
    (fun h2 ↦ by rcases hp.eq_one_or_self_of_dvd 2 h2 with h | h <;> omega) f).mp hf

/-- Counterexample showing `conj1` is a nontrivial `6`-involution of `Bicomplex`, disproving the
claim that no integer `n ≥ 2` other than a power of `2` admits a nontrivial `n`-involution. -/
theorem errata_six_involution_counterexample : IsNInvolution 6 conj1 ∧ conj1 ≠ conj0 :=
  ⟨⟨iterate_two_mul conj1_isInvolution.1 3, conj1_isRealLinearMul⟩, conj1_ne_conj0⟩

/-- Direct refutation of the literal universal statement of Theorem 12 (`comm_Alg.tex:370-372`):
`n = 6 ≥ 2` is not a power of `2`, yet `conj1 ≠ conj0` is a `6`-involution. -/
theorem errata_not_all_nonPowTwo_nInvolution_trivial :
    ¬ (∀ n : ℕ, 2 ≤ n → (∀ k : ℕ, n ≠ 2 ^ k) →
      ∀ f : Bicomplex → Bicomplex, IsNInvolution n f → f = conj0) := by
  intro hall
  have hnotpow : ∀ k : ℕ, 6 ≠ 2 ^ k := by
    intro k
    rcases k with _ | _ | _ | k
    · norm_num
    · norm_num
    · norm_num
    · have hpow : 2 ^ 3 ≤ 2 ^ (k + 3) :=
        Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 3 ≤ k + 3)
      omega
  exact errata_six_involution_counterexample.2
    (hall 6 (by decide) hnotpow conj1 errata_six_involution_counterexample.1)

/-- For any odd natural number `n`, the only `n`-involution of `Bicomplex` is `conj0`. -/
theorem eq_id_of_isNInvolution_odd {n : ℕ} (hn : Odd n)
    {f : Bicomplex → Bicomplex} (hf : IsNInvolution n f) : f = conj0 :=
  (isNInvolution_iff_of_not_even
    (by rintro ⟨k, rfl⟩; obtain ⟨m, hm⟩ := hn; omega) f).mp hf

/-- Every primitive `n`-involution (`n ≥ 2`) of `Bicomplex` has `n = 2` or `n = 4`. -/
theorem order_of_primitive_isNInvolution {n : ℕ} (hn : 2 ≤ n)
    {f : Bicomplex → Bicomplex} (hf : IsNInvolution n f)
    (hmin : ∀ k, 1 ≤ k → k < n → ∃ s, f^[k] s ≠ s) : n = 2 ∨ n = 4 := by
  by_cases h2 : 2 ∣ n
  · by_cases h4 : 4 ∣ n
    · right; by_contra hne
      obtain ⟨s, hs⟩ := hmin 4 (by decide)
        (Nat.lt_of_le_of_ne (Nat.le_of_dvd (by omega) h4) (Ne.symm hne))
      exact hs (((isNInvolution_iff_of_four_dvd (n := 4) (by decide) (by decide) f).mpr
        ((isNInvolution_iff_of_four_dvd (by omega) h4 f).mp hf)).1 s)
    · left; by_contra hne
      obtain ⟨s, hs⟩ := hmin 2 (by decide) (Nat.lt_of_le_of_ne hn (Ne.symm hne))
      exact hs (((isNInvolution_iff_of_two_dvd_not_four_dvd (n := 2) (by decide) (by decide) f).mpr
        ((isNInvolution_iff_of_two_dvd_not_four_dvd h2 h4 f).mp hf)).1 s)
  · exfalso
    obtain ⟨s, hs⟩ := hmin 1 (by decide) (by omega)
    exact hs (by rw [(isNInvolution_iff_of_not_even h2 f).mp hf]; rfl)

/-- Unconditional joint-hypothesis non-vacuity witness for `order_of_primitive_isNInvolution`:
both `n = 2` (`conj1`) and `n = 4` (`pseudoConj6`) are realized by primitive `n`-involutions. -/
theorem primitive_isNInvolution_witness :
    (2 ≤ 2 ∧ IsNInvolution 2 conj1 ∧ ∀ k, 1 ≤ k → k < 2 → ∃ s, conj1^[k] s ≠ s) ∧
      (2 ≤ 4 ∧ IsNInvolution 4 pseudoConj6 ∧
        ∀ k, 1 ≤ k → k < 4 → ∃ s, pseudoConj6^[k] s ≠ s) := by
  refine ⟨⟨le_rfl, (isInvolution_iff_isNInvolution_two conj1).mp conj1_isInvolution, ?_⟩,
    ⟨by decide, pseudoConj6_isNInvolution_four, ?_⟩⟩
  · intro k hk1 hk2
    have hk : k = 1 := by omega
    subst hk
    exact ⟨i₂, by simp [i₂_ne_neg_i₂.symm]⟩
  · intro k hk1 hk4
    by_cases hfix : ∀ s, pseudoConj6^[k] s = s
    · have hdvd : 4 ∣ k := (pseudoConj6_iterate_iff_four_dvd k).mp hfix
      omega
    · push Not at hfix
      exact hfix

/-- Classification of `4`-involutions of `Bicomplex`: `IsNInvolution 4 f` holds iff `f` is one
of `conj0`..`conj5`, `pseudoConj6`, or `pseudoConj7`. -/
theorem isNInvolution_four_iff (f : Bicomplex → Bicomplex) :
    IsNInvolution 4 f ↔
      f = conj0 ∨ f = conj1 ∨ f = conj2 ∨ f = conj3 ∨
        f = conj4 ∨ f = conj5 ∨ f = pseudoConj6 ∨ f = pseudoConj7 :=
  isNInvolution_iff_of_four_dvd (by decide) (by decide) f

/-- There are exactly `8` `4`-involutions of `Bicomplex`. -/
theorem card_isNInvolution_four :
    Nat.card { f : Bicomplex → Bicomplex // IsNInvolution 4 f } = 8 := by
  have hbij : Function.Bijective
      (fun k : Fin 8 ↦
        (⟨conjSeq k, (isNInvolution_four_iff (conjSeq k)).mpr (mem_conjSeq k)⟩ :
          { f : Bicomplex → Bicomplex // IsNInvolution 4 f })) :=
    ⟨fun a b hab ↦ conjSeq_injective (congrArg Subtype.val hab),
      fun ⟨f, hf⟩ ↦ let ⟨k, hk⟩ := exists_conjSeq_eq ((isNInvolution_four_iff f).mp hf)
        ⟨k, Subtype.ext hk⟩⟩
  exact (Nat.card_congr (Equiv.ofBijective _ hbij)).symm.trans (Nat.card_fin 8)

end PermutationEmbeddingAndNInvolutions

end Papers.arxiv_2207_06636
