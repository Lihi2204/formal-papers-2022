module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayed Kossentini,
   "Radix form in Hyperbolic and Dual numbers", arXiv:2207.00355 (v1),
   https://arxiv.org/abs/2207.00355. Original paper copyright (c) 2022
   Sayed Kossentini, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized
   in Lean 4; no endorsement by the original author is implied.
   See README.md. -/

public import Papers.arxiv_2207_00355.HyperbolicAlgebra

/-!
# Hyperbolic Integers and Hyperbolic Gaussian Integers

This module formalizes the ring of hyperbolic integers $\mathcal{Z}_h = \mathbb{Z}\mathbf{e}_1 +
\mathbb{Z}\mathbf{e}_2$ (`hyperbolicInts`) and the subring of hyperbolic Gaussian integers
$\mathcal{G}_{\mathbb{D}} = \mathbb{Z}[\mathbf{j}]$ (`hyperbolicGaussianSubring`,
`gaussInHyperbolicInts`) from Sayed Kossentini, *Radix form in Hyperbolic and Dual numbers*
(`arXiv:2207.00355v1`), Section 2.1 (lines 133–157, equations (2.4)–(2.7)) together with the
closedness and fundamental parallelepiped bounds used in Section 5 (lines 371, 407–410), proved
under standard Lean axioms. All declarations live strictly inside
`namespace Papers.arxiv_2207_00355.Hyperbolic`, with `scoped instance` order/lattice structures
and `@[scoped simp, scoped grind =]` lattice lemmas on `hyperbolicInts`.

## Main declarations

- `Papers.arxiv_2207_00355.Hyperbolic.hyperbolicInts`, `pi1Int`, `pi2Int`, `pi1IntRingHom`,
  `pi2IntRingHom`, `hyperbolicIntsEquivProd`, `e₁Int`, `e₂Int`, `omegaInt`, `conjInt`, `intNorm`,
  `twoIm`: ring of hyperbolic integers $\mathcal{Z}_h \simeq \mathbb{Z} \times \mathbb{Z}$,
  idempotent and split-imaginary basis, conjugation, norm, and twice-imaginary functional.
- `Papers.arxiv_2207_00355.Hyperbolic.instLatticeHyperbolicInts`,
  `instIsOrderedAddMonoidHyperbolicInts`, `instZeroLEOneClassHyperbolicInts`,
  `isUnit_hyperbolicInts_iff`, `sq_sub_trace_zsmul_add_intNorm`, `dvd_hyperbolicInts_iff`,
  `existsUnique_div_mod_hyperbolicInts`, `card_quotient_span_singleton`: scoped lattice order,
  units $\{\pm 1, \pm \mathbf{j}\}$, quadratic identity, divisibility, Euclidean division, and
  $|\mathcal{Z}_h / \omega\mathcal{Z}_h| = N_{\mathbb{D}}(|\omega|)$.
- `Papers.arxiv_2207_00355.Hyperbolic.castSplitComplexIntRingHom`, `hyperbolicGaussianSubring`,
  `splitComplexIntEquivGaussian`, `gaussInHyperbolicInts`,
  `splitComplexIntEquivGaussInHyperbolic`, `mem_gaussInHyperbolicInts_iff_mod_two`,
  `card_quotient_span_two`, `univ_quotient_span_two`, `isClosed_hyperbolicInts`,
  `isClosed_hyperbolicGaussianSubring`,
  `exists_mem_hyperbolicInts_and_sub_mem_Icc_and_norm_le_one`,
  `exists_mem_hyperbolicGaussianSubring_and_norm_sub_le`: hyperbolic Gaussian integers
  $\mathcal{G}_{\mathbb{D}}$, modulo-$2$ characterization and four binary classes, closedness in
  `SplitComplex ℝ`, and fundamental parallelepiped bounds.

## Source correspondence

Source: `main.tex` (`arXiv:2207.00355v1`), Section 2.1
(lines 133–157, equations (2.4)–(2.7)) and Section 5 lattice preliminaries (lines 371, 407–410):
-  (eq. 2.4, lines 133–137): `hyperbolicInts`, `hyperbolicIntsEquivProd`,
  `e₁Int_add_e₂Int`, `isUnit_hyperbolicInts_iff`, `isUnit_hyperbolicInts_iff_intNorm`,
  `dvd_hyperbolicInts_iff`.
-  (eq. 2.5, lines 137–140): `coe_sq_sub_two_mul_re_smul_add_norm`,
  `sq_sub_trace_zsmul_add_intNorm`.
-  (eq. 2.6, lines 141–144): `instLatticeHyperbolicInts`,
  `existsUnique_div_mod_hyperbolicInts`.
-  (eq. 2.7, lines 145–148): `finite_Icc_abs_sub_one`,
  `ncard_Icc_abs_sub_one`, `quotientSpanSingletonEquiv`, `finite_quotient_span_singleton`,
  `card_quotient_span_singleton`.
- Hyperbolic Gaussian integers, binary classes, and lattice bounds (lines 149–157, 371, 407–410):
  `castSplitComplexIntRingHom`, `hyperbolicGaussianSubring`, `splitComplexIntEquivGaussian`,
  `gaussianSubringLeHyperbolicInts`, `gaussInHyperbolicInts`,
  `splitComplexIntEquivGaussInHyperbolic`, `mem_gaussInHyperbolicInts_iff_emod_eq`,
  `mem_gaussInHyperbolicInts_iff_mod_two`, `card_quotient_span_two`, `univ_quotient_span_two`,
  `isClosed_hyperbolicInts`, `isClosed_hyperbolicGaussianSubring`,
  `norm_le_one_of_nonneg_of_le_one`, `exists_mem_hyperbolicInts_and_sub_mem_Icc`,
  `exists_mem_hyperbolicInts_and_sub_mem_Icc_and_norm_le_one`,
  `exists_mem_hyperbolicGaussianSubring_and_norm_sub_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_00355.Hyperbolic

open SplitComplex
open scoped Papers.arxiv_2207_00355.Hyperbolic

/-! ### 1. Ring of hyperbolic integers $\mathcal{Z}_h$ (–) -/

section HyperbolicIntegers

private lemma exists_smul_ePlus_add_smul_eMinus_int_iff (z : SplitComplex ℝ) :
    (∃ a b : ℤ, z = (a : ℝ) • ePlus + (b : ℝ) • eMinus) ↔
      ∃ a b : ℤ, pi1RingHom z = a ∧ pi2RingHom z = b := by
  refine ⟨fun ⟨a, b, hz⟩ ↦ ⟨a, b, ?_, ?_⟩, fun ⟨a, b, ha, hb⟩ ↦ ⟨a, b, ?_⟩⟩
  · subst hz; simp
  · subst hz; simp
  · simpa [ha, hb] using eq_pi1_smul_ePlus_add_pi2_smul_eMinus z

/-- The subring $\mathcal{Z}_h = \mathbb{Z}\mathbf{e}_1 + \mathbb{Z}\mathbf{e}_2$ of hyperbolic
integers inside `SplitComplex ℝ`. -/
noncomputable def hyperbolicInts : Subring (SplitComplex ℝ) where
  carrier := {z : SplitComplex ℝ | ∃ a b : ℤ, z = (a : ℝ) • ePlus + (b : ℝ) • eMinus}
  mul_mem' {x y} hx hy := by
    rw [Set.mem_ofPred_eq, exists_smul_ePlus_add_smul_eMinus_int_iff] at hx hy ⊢
    rcases hx with ⟨a₁, b₁, ha₁, hb₁⟩; rcases hy with ⟨a₂, b₂, ha₂, hb₂⟩
    exact ⟨a₁ * a₂, b₁ * b₂, by simp [ha₁, ha₂], by simp [hb₁, hb₂]⟩
  one_mem' := by
    rw [Set.mem_ofPred_eq, exists_smul_ePlus_add_smul_eMinus_int_iff]
    exact ⟨1, 1, by simp, by simp⟩
  add_mem' {x y} hx hy := by
    rw [Set.mem_ofPred_eq, exists_smul_ePlus_add_smul_eMinus_int_iff] at hx hy ⊢
    rcases hx with ⟨a₁, b₁, ha₁, hb₁⟩; rcases hy with ⟨a₂, b₂, ha₂, hb₂⟩
    exact ⟨a₁ + a₂, b₁ + b₂, by simp [ha₁, ha₂], by simp [hb₁, hb₂]⟩
  zero_mem' := by
    rw [Set.mem_ofPred_eq, exists_smul_ePlus_add_smul_eMinus_int_iff]
    exact ⟨0, 0, by simp, by simp⟩
  neg_mem' {x} hx := by
    rw [Set.mem_ofPred_eq, exists_smul_ePlus_add_smul_eMinus_int_iff] at hx ⊢
    rcases hx with ⟨a, b, ha, hb⟩
    exact ⟨-a, -b, by simp [ha], by simp [hb]⟩

/-- Underlying carrier definition of `hyperbolicInts`. -/
lemma hyperbolicInts_def :
    (hyperbolicInts : Set (SplitComplex ℝ)) =
      {z : SplitComplex ℝ | ∃ a b : ℤ, z = (a : ℝ) • ePlus + (b : ℝ) • eMinus} := by rfl

lemma mem_hyperbolicInts_iff_exists_smul (z : SplitComplex ℝ) :
    z ∈ hyperbolicInts ↔ ∃ a b : ℤ, z = (a : ℝ) • ePlus + (b : ℝ) • eMinus := by rfl

/-- Membership characterization for `hyperbolicInts` via integer spectral coordinates. -/
@[simp, grind =] theorem mem_hyperbolicInts_iff (z : SplitComplex ℝ) :
    z ∈ hyperbolicInts ↔ ∃ a b : ℤ, pi1RingHom z = a ∧ pi2RingHom z = b :=
  exists_smul_ePlus_add_smul_eMinus_int_iff z

/-- First integer spectral coordinate $\pi_1(\upsilon) \in \mathbb{Z}$ on $\mathcal{Z}_h$. -/
noncomputable def pi1Int (υ : hyperbolicInts) : ℤ := ⌊pi1RingHom (υ : SplitComplex ℝ)⌋

/-- Second integer spectral coordinate $\pi_2(\upsilon) \in \mathbb{Z}$ on $\mathcal{Z}_h$. -/
noncomputable def pi2Int (υ : hyperbolicInts) : ℤ := ⌊pi2RingHom (υ : SplitComplex ℝ)⌋

lemma pi1Int_def (υ : hyperbolicInts) : pi1Int υ = ⌊pi1RingHom (υ : SplitComplex ℝ)⌋ := by rfl
lemma pi2Int_def (υ : hyperbolicInts) : pi2Int υ = ⌊pi2RingHom (υ : SplitComplex ℝ)⌋ := by rfl

@[simp, grind =] lemma cast_pi1Int (υ : hyperbolicInts) :
    ((pi1Int υ : ℤ) : ℝ) = pi1RingHom (υ : SplitComplex ℝ) := by
  obtain ⟨a, _, ha, _⟩ := (mem_hyperbolicInts_iff (υ : SplitComplex ℝ)).mp υ.2
  rw [pi1Int_def, ha, Int.floor_intCast]

@[simp, grind =] lemma cast_pi2Int (υ : hyperbolicInts) :
    ((pi2Int υ : ℤ) : ℝ) = pi2RingHom (υ : SplitComplex ℝ) := by
  obtain ⟨_, b, _, hb⟩ := (mem_hyperbolicInts_iff (υ : SplitComplex ℝ)).mp υ.2
  rw [pi2Int_def, hb, Int.floor_intCast]

/-- Two hyperbolic integers are equal when their integer spectral coordinates agree. -/
theorem ext_pi1Int_pi2Int {υ ω : hyperbolicInts} (h1 : pi1Int υ = pi1Int ω)
    (h2 : pi2Int υ = pi2Int ω) : υ = ω :=
  Subtype.ext <| ext_pi1_pi2 (by rw [← cast_pi1Int, ← cast_pi1Int, h1])
    (by rw [← cast_pi2Int, ← cast_pi2Int, h2])

@[simp, grind =] lemma pi1Int_zero : pi1Int 0 = 0 := Int.cast_injective (α := ℝ) (by simp)
@[simp, grind =] lemma pi2Int_zero : pi2Int 0 = 0 := Int.cast_injective (α := ℝ) (by simp)
@[simp, grind =] lemma pi1Int_one : pi1Int 1 = 1 := Int.cast_injective (α := ℝ) (by simp)
@[simp, grind =] lemma pi2Int_one : pi2Int 1 = 1 := Int.cast_injective (α := ℝ) (by simp)
@[simp, grind =] lemma pi1Int_add (υ ω : hyperbolicInts) : pi1Int (υ + ω) = pi1Int υ + pi1Int ω :=
  Int.cast_injective (α := ℝ) (by simp)
@[simp, grind =] lemma pi2Int_add (υ ω : hyperbolicInts) : pi2Int (υ + ω) = pi2Int υ + pi2Int ω :=
  Int.cast_injective (α := ℝ) (by simp)
@[simp, grind =] lemma pi1Int_neg (υ : hyperbolicInts) : pi1Int (-υ) = -pi1Int υ :=
  Int.cast_injective (α := ℝ) (by simp)
@[simp, grind =] lemma pi2Int_neg (υ : hyperbolicInts) : pi2Int (-υ) = -pi2Int υ :=
  Int.cast_injective (α := ℝ) (by simp)
@[simp, grind =] lemma pi1Int_sub (υ ω : hyperbolicInts) : pi1Int (υ - ω) = pi1Int υ - pi1Int ω :=
  Int.cast_injective (α := ℝ) (by simp)
@[simp, grind =] lemma pi2Int_sub (υ ω : hyperbolicInts) : pi2Int (υ - ω) = pi2Int υ - pi2Int ω :=
  Int.cast_injective (α := ℝ) (by simp)
@[simp, grind =] lemma pi1Int_mul (υ ω : hyperbolicInts) : pi1Int (υ * ω) = pi1Int υ * pi1Int ω :=
  Int.cast_injective (α := ℝ) (by simp)
@[simp, grind =] lemma pi2Int_mul (υ ω : hyperbolicInts) : pi2Int (υ * ω) = pi2Int υ * pi2Int ω :=
  Int.cast_injective (α := ℝ) (by simp)

/-- Bundled ring homomorphism $\pi_1 : \mathcal{Z}_h \to \mathbb{Z}$. -/
noncomputable def pi1IntRingHom : hyperbolicInts →+* ℤ where
  toFun := pi1Int
  map_one' := pi1Int_one
  map_mul' := pi1Int_mul
  map_zero' := pi1Int_zero
  map_add' := pi1Int_add

/-- Bundled ring homomorphism $\pi_2 : \mathcal{Z}_h \to \mathbb{Z}$. -/
noncomputable def pi2IntRingHom : hyperbolicInts →+* ℤ where
  toFun := pi2Int
  map_one' := pi2Int_one
  map_mul' := pi2Int_mul
  map_zero' := pi2Int_zero
  map_add' := pi2Int_add

lemma pi1IntRingHom_def (υ : hyperbolicInts) : pi1IntRingHom υ = pi1Int υ := by rfl
lemma pi2IntRingHom_def (υ : hyperbolicInts) : pi2IntRingHom υ = pi2Int υ := by rfl
@[simp, grind =] lemma pi1IntRingHom_apply (υ : hyperbolicInts) :
    pi1IntRingHom υ = pi1Int υ := by rfl
@[simp, grind =] lemma pi2IntRingHom_apply (υ : hyperbolicInts) :
    pi2IntRingHom υ = pi2Int υ := by rfl
@[simp, grind =] lemma pi1Int_pow (υ : hyperbolicInts) (n : ℕ) : pi1Int (υ ^ n) = pi1Int υ ^ n :=
  map_pow pi1IntRingHom υ n
@[simp, grind =] lemma pi2Int_pow (υ : hyperbolicInts) (n : ℕ) : pi2Int (υ ^ n) = pi2Int υ ^ n :=
  map_pow pi2IntRingHom υ n
@[simp, grind =] lemma pi1Int_natCast (n : ℕ) : pi1Int (n : hyperbolicInts) = n :=
  map_natCast pi1IntRingHom n
@[simp, grind =] lemma pi2Int_natCast (n : ℕ) : pi2Int (n : hyperbolicInts) = n :=
  map_natCast pi2IntRingHom n
@[simp, grind =] lemma pi1Int_intCast (k : ℤ) : pi1Int (k : hyperbolicInts) = k :=
  map_intCast pi1IntRingHom k
@[simp, grind =] lemma pi2Int_intCast (k : ℤ) : pi2Int (k : hyperbolicInts) = k :=
  map_intCast pi2IntRingHom k
@[grind =] lemma pi1Int_zsmul (k : ℤ) (υ : hyperbolicInts) :
    pi1Int (k • υ) = k * pi1Int υ := by rw [zsmul_eq_mul, pi1Int_mul, pi1Int_intCast]
@[grind =] lemma pi2Int_zsmul (k : ℤ) (υ : hyperbolicInts) :
    pi2Int (k • υ) = k * pi2Int υ := by rw [zsmul_eq_mul, pi2Int_mul, pi2Int_intCast]

/-- Explicit ring isomorphism $\mathcal{Z}_h \simeq \mathbb{Z} \times \mathbb{Z}$ sending
$\upsilon \mapsto (\pi_1(\upsilon), \pi_2(\upsilon))$ with inverse
$(a, b) \mapsto a\mathbf{e}_1 + b\mathbf{e}_2$. -/
noncomputable def hyperbolicIntsEquivProd : hyperbolicInts ≃+* ℤ × ℤ where
  toFun υ := (pi1Int υ, pi2Int υ)
  invFun p := ⟨(p.1 : ℝ) • ePlus + (p.2 : ℝ) • eMinus, ⟨p.1, p.2, rfl⟩⟩
  left_inv υ := Subtype.ext <| by
    simpa [cast_pi1Int, cast_pi2Int] using
      (eq_pi1_smul_ePlus_add_pi2_smul_eMinus (υ : SplitComplex ℝ)).symm
  right_inv p := Prod.ext (Int.cast_injective (α := ℝ) (by simp))
    (Int.cast_injective (α := ℝ) (by simp))
  map_mul' _ _ := by ext <;> simp
  map_add' _ _ := by ext <;> simp

lemma hyperbolicIntsEquivProd_def (υ : hyperbolicInts) :
    hyperbolicIntsEquivProd υ = (pi1Int υ, pi2Int υ) := by rfl
@[simp, grind =] lemma hyperbolicIntsEquivProd_apply (υ : hyperbolicInts) :
    hyperbolicIntsEquivProd υ = (pi1Int υ, pi2Int υ) := by rfl
@[simp, grind =] lemma coe_hyperbolicIntsEquivProd_symm_apply (p : ℤ × ℤ) :
    (hyperbolicIntsEquivProd.symm p : SplitComplex ℝ) =
      (p.1 : ℝ) • ePlus + (p.2 : ℝ) • eMinus := by rfl
@[simp, grind =] lemma pi1Int_hyperbolicIntsEquivProd_symm (p : ℤ × ℤ) :
    pi1Int (hyperbolicIntsEquivProd.symm p) = p.1 :=
  congrArg Prod.fst (hyperbolicIntsEquivProd.apply_symm_apply p)
@[simp, grind =] lemma pi2Int_hyperbolicIntsEquivProd_symm (p : ℤ × ℤ) :
    pi2Int (hyperbolicIntsEquivProd.symm p) = p.2 :=
  congrArg Prod.snd (hyperbolicIntsEquivProd.apply_symm_apply p)

/-- The positive idempotent $\mathbf{e}_1 = \frac{1 + \omega}{2}$ in `hyperbolicInts`. -/
noncomputable def e₁Int : hyperbolicInts := ⟨ePlus, ⟨1, 0, by simp⟩⟩

/-- The negative idempotent $\mathbf{e}_2 = \frac{1 - \omega}{2}$ in `hyperbolicInts`. -/
noncomputable def e₂Int : hyperbolicInts := ⟨eMinus, ⟨0, 1, by simp⟩⟩

/-- The split-imaginary unit $\mathbf{j} = \omega$ in `hyperbolicInts`. -/
noncomputable def omegaInt : hyperbolicInts :=
  ⟨QuadraticAlgebra.omega, (mem_hyperbolicInts_iff _).mpr ⟨1, -1, by simp, by simp⟩⟩

lemma e₁Int_def : (e₁Int : SplitComplex ℝ) = ePlus := by rfl
lemma e₂Int_def : (e₂Int : SplitComplex ℝ) = eMinus := by rfl
lemma omegaInt_def : (omegaInt : SplitComplex ℝ) = QuadraticAlgebra.omega := by rfl
@[simp, grind =] lemma coe_e₁Int : (e₁Int : SplitComplex ℝ) = ePlus := by rfl
@[simp, grind =] lemma coe_e₂Int : (e₂Int : SplitComplex ℝ) = eMinus := by rfl
@[simp, grind =] lemma coe_omegaInt : (omegaInt : SplitComplex ℝ) = QuadraticAlgebra.omega := by rfl
@[simp, grind =] lemma pi1Int_e₁Int : pi1Int e₁Int = 1 := Int.cast_injective (α := ℝ) (by simp)
@[simp, grind =] lemma pi2Int_e₁Int : pi2Int e₁Int = 0 := Int.cast_injective (α := ℝ) (by simp)
@[simp, grind =] lemma pi1Int_e₂Int : pi1Int e₂Int = 0 := Int.cast_injective (α := ℝ) (by simp)
@[simp, grind =] lemma pi2Int_e₂Int : pi2Int e₂Int = 1 := Int.cast_injective (α := ℝ) (by simp)
@[simp, grind =] lemma pi1Int_omegaInt : pi1Int omegaInt = 1 :=
  Int.cast_injective (α := ℝ) (by simp)
@[simp, grind =] lemma pi2Int_omegaInt : pi2Int omegaInt = -1 :=
  Int.cast_injective (α := ℝ) (by simp)
@[simp, grind =] lemma e₁Int_sq : e₁Int ^ 2 = e₁Int := Subtype.ext (ePlus_sq (R := ℝ))
@[simp, grind =] lemma e₂Int_sq : e₂Int ^ 2 = e₂Int := Subtype.ext (eMinus_sq (R := ℝ))

/-- The idempotents in $\mathcal{Z}_h$ sum to $1$: $\mathbf{e}_1 + \mathbf{e}_2 = 1$. -/
theorem e₁Int_add_e₂Int : e₁Int + e₂Int = 1 := Subtype.ext (ePlus_add_eMinus (R := ℝ))

@[simp, grind =] lemma e₁Int_mul_e₂Int : e₁Int * e₂Int = 0 :=
  Subtype.ext (ePlus_mul_eMinus (R := ℝ))
@[simp, grind =] lemma omegaInt_sq : omegaInt ^ 2 = 1 := Subtype.ext (omega_sq (R := ℝ))
lemma e₁Int_sub_e₂Int : e₁Int - e₂Int = omegaInt := by apply ext_pi1Int_pi2Int <;> simp

/-- Every hyperbolic integer $\upsilon \in \mathcal{Z}_h$ decomposes as
$\upsilon = \pi_1(\upsilon)\mathbf{e}_1 + \pi_2(\upsilon)\mathbf{e}_2$. -/
theorem eq_pi1Int_zsmul_e₁Int_add_pi2Int_zsmul_e₂Int (υ : hyperbolicInts) :
    υ = pi1Int υ • e₁Int + pi2Int υ • e₂Int := by apply ext_pi1Int_pi2Int <;> simp

lemma star_mem_hyperbolicInts {z : SplitComplex ℝ} (hz : z ∈ hyperbolicInts) :
    star z ∈ hyperbolicInts := by
  rw [mem_hyperbolicInts_iff] at hz ⊢
  rcases hz with ⟨a, b, ha, hb⟩
  exact ⟨b, a, by simp [hb], by simp [ha]⟩

/-- Conjugation ring automorphism $\upsilon \mapsto \bar{\upsilon}$ on `hyperbolicInts`. -/
noncomputable def conjInt : hyperbolicInts ≃+* hyperbolicInts where
  toFun υ := ⟨star (υ : SplitComplex ℝ), star_mem_hyperbolicInts υ.2⟩
  invFun υ := ⟨star (υ : SplitComplex ℝ), star_mem_hyperbolicInts υ.2⟩
  left_inv υ := Subtype.ext (star_star (υ : SplitComplex ℝ))
  right_inv υ := Subtype.ext (star_star (υ : SplitComplex ℝ))
  map_mul' _ _ := Subtype.ext (by simp)
  map_add' _ _ := Subtype.ext (by simp)

lemma conjInt_def (υ : hyperbolicInts) :
    (conjInt υ : SplitComplex ℝ) = star (υ : SplitComplex ℝ) := by rfl
@[simp, grind =] lemma coe_conjInt (υ : hyperbolicInts) :
    (conjInt υ : SplitComplex ℝ) = star (υ : SplitComplex ℝ) := by rfl
@[simp, grind =] lemma conjInt_symm : conjInt.symm = conjInt := by rfl
@[simp, grind =] lemma conjInt_conjInt (υ : hyperbolicInts) : conjInt (conjInt υ) = υ :=
  Subtype.ext (star_star (υ : SplitComplex ℝ))
@[simp, grind =] lemma pi1Int_conjInt (υ : hyperbolicInts) : pi1Int (conjInt υ) = pi2Int υ :=
  Int.cast_injective (α := ℝ) (by simp)
@[simp, grind =] lemma pi2Int_conjInt (υ : hyperbolicInts) : pi2Int (conjInt υ) = pi1Int υ :=
  Int.cast_injective (α := ℝ) (by simp)

/-- Integer quadratic norm $N_{\mathbb{D}}(\upsilon) = \pi_1(\upsilon)\,\pi_2(\upsilon)$ on
`hyperbolicInts`. -/
noncomputable def intNorm (υ : hyperbolicInts) : ℤ := pi1Int υ * pi2Int υ

lemma intNorm_def (υ : hyperbolicInts) : intNorm υ = pi1Int υ * pi2Int υ := by rfl
@[grind =] lemma intNorm_eq_pi1Int_mul_pi2Int (υ : hyperbolicInts) :
    intNorm υ = pi1Int υ * pi2Int υ := by rfl
@[simp, grind =] lemma cast_intNorm (υ : hyperbolicInts) :
    ((intNorm υ : ℤ) : ℝ) = QuadraticAlgebra.norm (υ : SplitComplex ℝ) := by
  rw [intNorm_def, Int.cast_mul, cast_pi1Int, cast_pi2Int, norm_eq_pi1_mul_pi2]
@[simp, grind =] lemma intNorm_zero : intNorm 0 = 0 := by simp [intNorm_def]
@[simp, grind =] lemma intNorm_one : intNorm 1 = 1 := by simp [intNorm_def]
@[simp, grind =] lemma intNorm_neg (υ : hyperbolicInts) : intNorm (-υ) = intNorm υ := by
  simp [intNorm_def]
@[simp, grind =] lemma intNorm_mul (υ ω : hyperbolicInts) :
    intNorm (υ * ω) = intNorm υ * intNorm ω := by
  simp only [intNorm_def, pi1Int_mul, pi2Int_mul]; ring
@[simp, grind =] lemma intNorm_pow (υ : hyperbolicInts) (n : ℕ) :
    intNorm (υ ^ n) = intNorm υ ^ n := by simp only [intNorm_def, pi1Int_pow, pi2Int_pow, mul_pow]
@[simp, grind =] lemma intNorm_conjInt (υ : hyperbolicInts) : intNorm (conjInt υ) = intNorm υ := by
  simp only [intNorm_def, pi1Int_conjInt, pi2Int_conjInt, mul_comm]
@[simp, grind =] lemma intNorm_omegaInt : intNorm omegaInt = -1 := by simp [intNorm_def]

lemma mul_conjInt_eq_intNorm (υ : hyperbolicInts) :
    υ * conjInt υ = (intNorm υ : hyperbolicInts) := by
  apply ext_pi1Int_pi2Int <;> simp [intNorm_def, mul_comm]

/-- Integer twice-imaginary functional $2\,\mathrm{Im}(\upsilon) = \pi_1(\upsilon) -
\pi_2(\upsilon)$ on `hyperbolicInts`. -/
noncomputable def twoIm (υ : hyperbolicInts) : ℤ := pi1Int υ - pi2Int υ

lemma twoIm_def (υ : hyperbolicInts) : twoIm υ = pi1Int υ - pi2Int υ := by rfl
@[grind =] lemma twoIm_eq_pi1Int_sub_pi2Int (υ : hyperbolicInts) :
    twoIm υ = pi1Int υ - pi2Int υ := by rfl
@[simp, grind =] lemma cast_twoIm (υ : hyperbolicInts) :
    ((twoIm υ : ℤ) : ℝ) = 2 * (υ : SplitComplex ℝ).im := by
  rw [twoIm_def, Int.cast_sub, cast_pi1Int, cast_pi2Int, two_mul_im_eq_pi1_sub_pi2]
@[simp, grind =] lemma twoIm_zero : twoIm 0 = 0 := by simp [twoIm_def]
@[simp, grind =] lemma twoIm_one : twoIm 1 = 0 := by simp [twoIm_def]
@[simp, grind =] lemma twoIm_natCast (n : ℕ) : twoIm (n : hyperbolicInts) = 0 := by simp [twoIm_def]
@[simp, grind =] lemma twoIm_intCast (k : ℤ) : twoIm (k : hyperbolicInts) = 0 := by simp [twoIm_def]
@[simp, grind =] lemma twoIm_add (υ ω : hyperbolicInts) : twoIm (υ + ω) = twoIm υ + twoIm ω := by
  simp only [twoIm_def, pi1Int_add, pi2Int_add]; ring
@[simp, grind =] lemma twoIm_neg (υ : hyperbolicInts) : twoIm (-υ) = -twoIm υ := by
  simp only [twoIm_def, pi1Int_neg, pi2Int_neg]; ring
@[simp, grind =] lemma twoIm_sub (υ ω : hyperbolicInts) : twoIm (υ - ω) = twoIm υ - twoIm ω := by
  simp only [twoIm_def, pi1Int_sub, pi2Int_sub]; ring
@[simp, grind =] lemma twoIm_e₁Int : twoIm e₁Int = 1 := by simp [twoIm_def]
@[simp, grind =] lemma twoIm_e₂Int : twoIm e₂Int = -1 := by simp [twoIm_def]
@[simp, grind =] lemma twoIm_omegaInt : twoIm omegaInt = 2 := by simp [twoIm_def]

/-- Power formula $2\,\mathrm{Im}(\upsilon^n) = \pi_1(\upsilon)^n - \pi_2(\upsilon)^n$ in
`hyperbolicInts`. -/
theorem twoIm_pow (υ : hyperbolicInts) (n : ℕ) :
    twoIm (υ ^ n) = pi1Int υ ^ n - pi2Int υ ^ n := by rw [twoIm_def, pi1Int_pow, pi2Int_pow]

/-- Divisibility $2\,\mathrm{Im}(\upsilon) \mid 2\,\mathrm{Im}(\upsilon^n)$ in
`hyperbolicInts`. -/
theorem twoIm_dvd_twoIm_pow (υ : hyperbolicInts) (n : ℕ) : twoIm υ ∣ twoIm (υ ^ n) := by
  rw [twoIm_def, twoIm_pow]; exact sub_dvd_pow_sub_pow (pi1Int υ) (pi2Int υ) n

lemma sup_mem_hyperbolicInts {z w : SplitComplex ℝ} (hz : z ∈ hyperbolicInts)
    (hw : w ∈ hyperbolicInts) : z ⊔ w ∈ hyperbolicInts := by
  rw [mem_hyperbolicInts_iff] at hz hw ⊢
  rcases hz with ⟨a₁, b₁, ha₁, hb₁⟩; rcases hw with ⟨a₂, b₂, ha₂, hb₂⟩
  exact ⟨max a₁ a₂, max b₁ b₂, by simp [ha₁, ha₂, Int.cast_max], by simp [hb₁, hb₂, Int.cast_max]⟩

lemma inf_mem_hyperbolicInts {z w : SplitComplex ℝ} (hz : z ∈ hyperbolicInts)
    (hw : w ∈ hyperbolicInts) : z ⊓ w ∈ hyperbolicInts := by
  rw [mem_hyperbolicInts_iff] at hz hw ⊢
  rcases hz with ⟨a₁, b₁, ha₁, hb₁⟩; rcases hw with ⟨a₂, b₂, ha₂, hb₂⟩
  exact ⟨min a₁ a₂, min b₁ b₂, by simp [ha₁, ha₂, Int.cast_min], by simp [hb₁, hb₂, Int.cast_min]⟩

/-- Scoped lattice structure on `hyperbolicInts` restricted from `SplitComplex ℝ`, preserving the
subtype `PartialOrder` definitionally. -/
noncomputable scoped instance instLatticeHyperbolicInts : Lattice hyperbolicInts where
  __ := (inferInstance : PartialOrder hyperbolicInts)
  sup υ ω := ⟨(υ : SplitComplex ℝ) ⊔ (ω : SplitComplex ℝ), sup_mem_hyperbolicInts υ.2 ω.2⟩
  le_sup_left _ _ := le_sup_left (α := SplitComplex ℝ)
  le_sup_right _ _ := le_sup_right (α := SplitComplex ℝ)
  sup_le _ _ _ h1 h2 := sup_le (α := SplitComplex ℝ) h1 h2
  inf υ ω := ⟨(υ : SplitComplex ℝ) ⊓ (ω : SplitComplex ℝ), inf_mem_hyperbolicInts υ.2 ω.2⟩
  inf_le_left _ _ := inf_le_left (α := SplitComplex ℝ)
  inf_le_right _ _ := inf_le_right (α := SplitComplex ℝ)
  le_inf _ _ _ h1 h2 := le_inf (α := SplitComplex ℝ) h1 h2

lemma le_hyperbolicInts_iff_coe (υ ω : hyperbolicInts) :
    υ ≤ ω ↔ (υ : SplitComplex ℝ) ≤ (ω : SplitComplex ℝ) := by rfl

@[scoped simp, scoped grind =] theorem le_hyperbolicInts_iff_pi1Int_and_pi2Int
    (υ ω : hyperbolicInts) : υ ≤ ω ↔ pi1Int υ ≤ pi1Int ω ∧ pi2Int υ ≤ pi2Int ω := by
  rw [le_hyperbolicInts_iff_coe, le_iff_pi1_le_and_pi2_le, ← cast_pi1Int, ← cast_pi1Int,
    ← cast_pi2Int, ← cast_pi2Int, Int.cast_le, Int.cast_le]

@[scoped simp, scoped grind =] lemma coe_sup_hyperbolicInts (υ ω : hyperbolicInts) :
    ((υ ⊔ ω : hyperbolicInts) : SplitComplex ℝ) =
      (υ : SplitComplex ℝ) ⊔ (ω : SplitComplex ℝ) := by rfl
@[scoped simp, scoped grind =] lemma coe_inf_hyperbolicInts (υ ω : hyperbolicInts) :
    ((υ ⊓ ω : hyperbolicInts) : SplitComplex ℝ) =
      (υ : SplitComplex ℝ) ⊓ (ω : SplitComplex ℝ) := by rfl
@[scoped simp, scoped grind =] lemma pi1Int_sup (υ ω : hyperbolicInts) :
    pi1Int (υ ⊔ ω) = max (pi1Int υ) (pi1Int ω) :=
  Int.cast_injective (α := ℝ) (by simp [Int.cast_max])
@[scoped simp, scoped grind =] lemma pi2Int_sup (υ ω : hyperbolicInts) :
    pi2Int (υ ⊔ ω) = max (pi2Int υ) (pi2Int ω) :=
  Int.cast_injective (α := ℝ) (by simp [Int.cast_max])
@[scoped simp, scoped grind =] lemma pi1Int_inf (υ ω : hyperbolicInts) :
    pi1Int (υ ⊓ ω) = min (pi1Int υ) (pi1Int ω) :=
  Int.cast_injective (α := ℝ) (by simp [Int.cast_min])
@[scoped simp, scoped grind =] lemma pi2Int_inf (υ ω : hyperbolicInts) :
    pi2Int (υ ⊓ ω) = min (pi2Int υ) (pi2Int ω) :=
  Int.cast_injective (α := ℝ) (by simp [Int.cast_min])

/-- Translation-invariance of the induced lattice order on `hyperbolicInts`. -/
scoped instance instIsOrderedAddMonoidHyperbolicInts : IsOrderedAddMonoid hyperbolicInts where
  add_le_add_left _ _ h c := add_le_add_left (α := SplitComplex ℝ) h (c : SplitComplex ℝ)

/-- In `hyperbolicInts`, $0 \le 1$. -/
scoped instance instZeroLEOneClassHyperbolicInts : ZeroLEOneClass hyperbolicInts where
  zero_le_one := zero_le_one (α := SplitComplex ℝ)

/-- Coercion from `hyperbolicInts` to `SplitComplex ℝ` preserves lattice absolute values. -/
@[scoped simp, scoped grind =] theorem coe_abs_hyperbolicInts (υ : hyperbolicInts) :
    ((|υ| : hyperbolicInts) : SplitComplex ℝ) = |(υ : SplitComplex ℝ)| := by rfl
@[scoped simp, scoped grind =] lemma pi1Int_abs (υ : hyperbolicInts) : pi1Int |υ| = |pi1Int υ| :=
  Int.cast_injective (α := ℝ) (by simp)
@[scoped simp, scoped grind =] lemma pi2Int_abs (υ : hyperbolicInts) : pi2Int |υ| = |pi2Int υ| :=
  Int.cast_injective (α := ℝ) (by simp)

/-- In `hyperbolicInts`, $N_{\mathbb{D}}(|\upsilon|) = |N_{\mathbb{D}}(\upsilon)|$. -/
@[scoped simp, scoped grind =] theorem intNorm_abs (υ : hyperbolicInts) :
    intNorm |υ| = |intNorm υ| := by
  rw [intNorm_def, pi1Int_abs, pi2Int_abs, ← _root_.abs_mul, ← intNorm_def]

/-- The group of units of $\mathcal{Z}_h$ is $\{1, -1, \mathbf{j}, -\mathbf{j}\}$. -/
theorem isUnit_hyperbolicInts_iff (υ : hyperbolicInts) :
    IsUnit υ ↔ υ = 1 ∨ υ = -1 ∨ υ = omegaInt ∨ υ = -omegaInt := by
  rw [← MulEquiv.isUnit_map (f := hyperbolicIntsEquivProd.toMulEquiv)]
  change IsUnit (pi1Int υ, pi2Int υ) ↔ _
  rw [Prod.isUnit_iff, Int.isUnit_iff, Int.isUnit_iff]
  constructor
  · rintro ⟨h1 | h1, h2 | h2⟩ <;> dsimp only at h1 h2
    · exact Or.inl (ext_pi1Int_pi2Int (by simp [h1]) (by simp [h2]))
    · exact Or.inr (Or.inr (Or.inl (ext_pi1Int_pi2Int (by simp [h1]) (by simp [h2]))))
    · exact Or.inr (Or.inr (Or.inr (ext_pi1Int_pi2Int (by simp [h1]) (by simp [h2]))))
    · exact Or.inr (Or.inl (ext_pi1Int_pi2Int (by simp [h1]) (by simp [h2])))
  · rintro (rfl | rfl | rfl | rfl) <;> simp

/-- Norm criterion for units in $\mathcal{Z}_h$: $\upsilon$ is a unit iff
$N_{\mathbb{D}}(\upsilon) = \pm 1$. -/
theorem isUnit_hyperbolicInts_iff_intNorm (υ : hyperbolicInts) :
    IsUnit υ ↔ intNorm υ = 1 ∨ intNorm υ = -1 := by
  rw [← MulEquiv.isUnit_map (f := hyperbolicIntsEquivProd.toMulEquiv)]
  change IsUnit (pi1Int υ, pi2Int υ) ↔ _
  rw [Prod.isUnit_iff, ← IsUnit.mul_iff, ← intNorm_def, Int.isUnit_iff]

/-- Characteristic quadratic identity $\upsilon^2 - 2\,\mathrm{Re}(\upsilon)\,\upsilon +
N_{\mathbb{D}}(\upsilon) = 0$ evaluated in `SplitComplex ℝ` on $\upsilon \in \mathcal{Z}_h$. -/
theorem coe_sq_sub_two_mul_re_smul_add_norm (υ : hyperbolicInts) :
    (υ : SplitComplex ℝ) ^ 2 - (2 * (υ : SplitComplex ℝ).re) • (υ : SplitComplex ℝ) +
      algebraMap ℝ (SplitComplex ℝ) (QuadraticAlgebra.norm (υ : SplitComplex ℝ)) = 0 :=
  sq_sub_two_mul_re_smul_add_norm (υ : SplitComplex ℝ)

/-- Characteristic quadratic identity $\upsilon^2 - (\pi_1(\upsilon) + \pi_2(\upsilon))\upsilon +
N_{\mathbb{D}}(\upsilon) = 0$ inside `hyperbolicInts`. -/
theorem sq_sub_trace_zsmul_add_intNorm (υ : hyperbolicInts) :
    υ ^ 2 - (pi1Int υ + pi2Int υ) • υ + (intNorm υ : hyperbolicInts) = 0 := by
  apply ext_pi1Int_pi2Int <;> simp [intNorm_def] <;> ring

/-- Componentwise divisibility in `hyperbolicInts`:
$\upsilon \mid \omega \iff \pi_1(\upsilon) \mid \pi_1(\omega) \land \pi_2(\upsilon) \mid
\pi_2(\omega)$. -/
theorem dvd_hyperbolicInts_iff (υ ω : hyperbolicInts) :
    υ ∣ ω ↔ pi1Int υ ∣ pi1Int ω ∧ pi2Int υ ∣ pi2Int ω := by
  refine ⟨fun ⟨q, hq⟩ ↦ ⟨⟨pi1Int q, by simpa using congrArg pi1Int hq⟩,
    ⟨pi2Int q, by simpa using congrArg pi2Int hq⟩⟩, ?_⟩
  rintro ⟨⟨q₁, hq₁⟩, ⟨q₂, hq₂⟩⟩
  exact ⟨hyperbolicIntsEquivProd.symm (q₁, q₂), ext_pi1Int_pi2Int (by simp [hq₁]) (by simp [hq₂])⟩

/-- Canonical Euclidean remainder of $\upsilon$ modulo $\omega$ in `hyperbolicInts`. -/
noncomputable def hyperbolicMod (υ ω : hyperbolicInts) : hyperbolicInts :=
  hyperbolicIntsEquivProd.symm (pi1Int υ % pi1Int ω, pi2Int υ % pi2Int ω)

/-- Canonical Euclidean quotient of $\upsilon$ by $\omega$ in `hyperbolicInts`. -/
noncomputable def hyperbolicDiv (υ ω : hyperbolicInts) : hyperbolicInts :=
  hyperbolicIntsEquivProd.symm (pi1Int υ / pi1Int ω, pi2Int υ / pi2Int ω)

lemma hyperbolicMod_def (υ ω : hyperbolicInts) :
    hyperbolicMod υ ω =
      hyperbolicIntsEquivProd.symm (pi1Int υ % pi1Int ω, pi2Int υ % pi2Int ω) := by rfl
lemma hyperbolicDiv_def (υ ω : hyperbolicInts) :
    hyperbolicDiv υ ω =
      hyperbolicIntsEquivProd.symm (pi1Int υ / pi1Int ω, pi2Int υ / pi2Int ω) := by rfl
@[simp, grind =] lemma pi1Int_hyperbolicMod (υ ω : hyperbolicInts) :
    pi1Int (hyperbolicMod υ ω) = pi1Int υ % pi1Int ω := pi1Int_hyperbolicIntsEquivProd_symm _
@[simp, grind =] lemma pi2Int_hyperbolicMod (υ ω : hyperbolicInts) :
    pi2Int (hyperbolicMod υ ω) = pi2Int υ % pi2Int ω := pi2Int_hyperbolicIntsEquivProd_symm _
@[simp, grind =] lemma pi1Int_hyperbolicDiv (υ ω : hyperbolicInts) :
    pi1Int (hyperbolicDiv υ ω) = pi1Int υ / pi1Int ω := pi1Int_hyperbolicIntsEquivProd_symm _
@[simp, grind =] lemma pi2Int_hyperbolicDiv (υ ω : hyperbolicInts) :
    pi2Int (hyperbolicDiv υ ω) = pi2Int υ / pi2Int ω := pi2Int_hyperbolicIntsEquivProd_symm _

private lemma int_div_mod_spec {b : ℤ} (hb : b ≠ 0) (a : ℤ) :
    a = a % b + (a / b) * b ∧ 0 ≤ a % b ∧ a % b ≤ |b| - 1 := by
  have hlt_mod : a % b < |b| := by simpa [Int.natCast_natAbs] using Int.emod_lt a hb
  have hdiv : b * (a / b) + a % b = a := Int.mul_ediv_add_emod a b
  exact ⟨by linarith, Int.emod_nonneg a hb, by omega⟩

private lemma int_div_mod_unique {b : ℤ} (hb : b ≠ 0) (a r q : ℤ)
    (heq : a = r + q * b) (hr0 : 0 ≤ r) (hrb : r ≤ |b| - 1) :
    r = a % b ∧ q = a / b := by
  have hlt_mod : a % b < |b| := by simpa [Int.natCast_natAbs] using Int.emod_lt a hb
  have hmod0 : 0 ≤ a % b := Int.emod_nonneg a hb
  have hdiv : b * (a / b) + a % b = a := Int.mul_ediv_add_emod a b
  have hdiff : r - a % b = (a / b - q) * b := by linarith
  have habs_lt : |r - a % b| < |b| := abs_lt.mpr ⟨by omega, by omega⟩
  have hq_eq : a / b - q = 0 := by
    by_contra hne
    have hge1 : 1 ≤ |a / b - q| := Int.one_le_abs hne
    have hge_b : |b| ≤ |(a / b - q) * b| := by
      rw [_root_.abs_mul]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hge1 (abs_nonneg b)
    rw [← hdiff] at hge_b
    omega
  exact ⟨by rw [hq_eq, zero_mul] at hdiff; omega, by omega⟩

/-- **Euclidean division algorithm in $\mathcal{Z}_h$**: for every $\omega \in \mathcal{Z}_h$ with
$N_{\mathbb{D}}(\omega) \neq 0$ and every $\upsilon \in \mathcal{Z}_h$, there exists a unique pair
$(\tau, \phi) \in \mathcal{Z}_h \times \mathcal{Z}_h$ such that $\upsilon = \tau + \phi\omega$ and
$0 \le \tau \le |\omega| - 1$. -/
theorem existsUnique_div_mod_hyperbolicInts {ω : hyperbolicInts} (hω : intNorm ω ≠ 0)
    (υ : hyperbolicInts) :
    ∃! p : hyperbolicInts × hyperbolicInts,
      υ = p.1 + p.2 * ω ∧ 0 ≤ p.1 ∧ p.1 ≤ |ω| - 1 := by
  have hb₁ : pi1Int ω ≠ 0 := left_ne_zero_of_mul (intNorm_def ω ▸ hω)
  have hb₂ : pi2Int ω ≠ 0 := right_ne_zero_of_mul (intNorm_def ω ▸ hω)
  obtain ⟨h1_eq, h1_0, h1_le⟩ := int_div_mod_spec hb₁ (pi1Int υ)
  obtain ⟨h2_eq, h2_0, h2_le⟩ := int_div_mod_spec hb₂ (pi2Int υ)
  refine ⟨(hyperbolicMod υ ω, hyperbolicDiv υ ω), ?_, ?_⟩
  · refine ⟨ext_pi1Int_pi2Int (by simpa using h1_eq) (by simpa using h2_eq), ?_, ?_⟩
    · rw [le_hyperbolicInts_iff_pi1Int_and_pi2Int]
      exact ⟨by simpa using h1_0, by simpa using h2_0⟩
    · rw [le_hyperbolicInts_iff_pi1Int_and_pi2Int]
      exact ⟨by simpa using h1_le, by simpa using h2_le⟩
  · rintro ⟨τ, φ⟩ ⟨heq, hτ0, hτle⟩
    dsimp only at heq hτ0 hτle
    rw [le_hyperbolicInts_iff_pi1Int_and_pi2Int] at hτ0 hτle
    obtain ⟨hr1, hq1⟩ := int_div_mod_unique hb₁ (pi1Int υ) (pi1Int τ) (pi1Int φ)
      (by simpa using congrArg pi1Int heq) (by simpa using hτ0.1) (by simpa using hτle.1)
    obtain ⟨hr2, hq2⟩ := int_div_mod_unique hb₂ (pi2Int υ) (pi2Int τ) (pi2Int φ)
      (by simpa using congrArg pi2Int heq) (by simpa using hτ0.2) (by simpa using hτle.2)
    exact Prod.ext
      (ext_pi1Int_pi2Int (by simpa using hr1) (by simpa using hr2))
      (ext_pi1Int_pi2Int (by simpa using hq1) (by simpa using hq2))

/-- When $N_{\mathbb{D}}(\omega) \neq 0$, the absolute norm $N_{\mathbb{D}}(|\omega|)$ is strictly
positive. -/
theorem intNorm_abs_pos {ω : hyperbolicInts} (hω : intNorm ω ≠ 0) : 0 < intNorm |ω| := by
  rw [intNorm_abs]; exact abs_pos.mpr hω

/-- For any upper bound $u \in \mathcal{Z}_h$, the order interval
$\{\nu \in \mathcal{Z}_h : 0 \le \nu \le u\}$ is finite. -/
theorem finite_Icc_zero_hyperbolicInts (u : hyperbolicInts) :
    {ν : hyperbolicInts | 0 ≤ ν ∧ ν ≤ u}.Finite := by
  let s : Finset (ℤ × ℤ) := Finset.Icc 0 (pi1Int u) ×ˢ Finset.Icc 0 (pi2Int u)
  refine (s.finite_toSet.image hyperbolicIntsEquivProd.symm).subset fun ν hν ↦ ?_
  rw [Set.mem_ofPred_eq, le_hyperbolicInts_iff_pi1Int_and_pi2Int,
    le_hyperbolicInts_iff_pi1Int_and_pi2Int, pi1Int_zero, pi2Int_zero] at hν
  refine ⟨(pi1Int ν, pi2Int ν), ?_, hyperbolicIntsEquivProd.symm_apply_apply ν⟩
  simp only [s, Finset.mem_coe, Finset.mem_product, Finset.mem_Icc]
  exact ⟨⟨hν.1.1, hν.2.1⟩, ⟨hν.1.2, hν.2.2⟩⟩

/-- For any $\omega \in \mathcal{Z}_h$, the canonical residue box
$\{\nu \in \mathcal{Z}_h : 0 \le \nu \le |\omega| - 1\}$ is finite. -/
theorem finite_Icc_abs_sub_one (ω : hyperbolicInts) :
    {ν : hyperbolicInts | 0 ≤ ν ∧ ν ≤ |ω| - 1}.Finite :=
  finite_Icc_zero_hyperbolicInts (|ω| - 1)

/-- For $\omega \in \mathcal{Z}_h$ with $N_{\mathbb{D}}(\omega) \neq 0$, the cardinality of
$\{\nu \in \mathcal{Z}_h : 0 \le \nu \le |\omega| - 1\}$ equals $N_{\mathbb{D}}(|\omega|)$. -/
theorem ncard_Icc_abs_sub_one {ω : hyperbolicInts} (hω : intNorm ω ≠ 0) :
    {ν : hyperbolicInts | 0 ≤ ν ∧ ν ≤ |ω| - 1}.ncard = (intNorm |ω|).toNat := by
  have hb₁ : 1 ≤ |pi1Int ω| := Int.one_le_abs (left_ne_zero_of_mul (intNorm_def ω ▸ hω))
  have hb₂ : 1 ≤ |pi2Int ω| := Int.one_le_abs (right_ne_zero_of_mul (intNorm_def ω ▸ hω))
  let s : Finset (ℤ × ℤ) := Finset.Icc 0 (|pi1Int ω| - 1) ×ˢ Finset.Icc 0 (|pi2Int ω| - 1)
  have hset : {ν : hyperbolicInts | 0 ≤ ν ∧ ν ≤ |ω| - 1} =
      hyperbolicIntsEquivProd.symm '' (s : Set (ℤ × ℤ)) := by
    ext ν; constructor
    · intro hν
      rw [Set.mem_ofPred_eq, le_hyperbolicInts_iff_pi1Int_and_pi2Int,
        le_hyperbolicInts_iff_pi1Int_and_pi2Int] at hν
      refine ⟨(pi1Int ν, pi2Int ν), ?_, hyperbolicIntsEquivProd.symm_apply_apply ν⟩
      simp only [s, Finset.mem_coe, Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨by simpa using hν.1.1, by simpa using hν.2.1⟩,
        ⟨by simpa using hν.1.2, by simpa using hν.2.2⟩⟩
    · rintro ⟨p, hp, rfl⟩
      simp only [s, Finset.mem_coe, Finset.mem_product, Finset.mem_Icc] at hp
      rw [Set.mem_ofPred_eq, le_hyperbolicInts_iff_pi1Int_and_pi2Int,
        le_hyperbolicInts_iff_pi1Int_and_pi2Int]
      exact ⟨⟨by simpa using hp.1.1, by simpa using hp.2.1⟩,
        ⟨by simpa using hp.1.2, by simpa using hp.2.2⟩⟩
  rw [hset, Set.ncard_image_of_injective _ hyperbolicIntsEquivProd.symm.injective,
    Set.ncard_coe_finset]
  simp only [s, Finset.card_product, Int.card_Icc]
  have hc1 : (|pi1Int ω| - 1 + 1 - 0).toNat = |pi1Int ω|.toNat := by omega
  have hc2 : (|pi2Int ω| - 1 + 1 - 0).toNat = |pi2Int ω|.toNat := by omega
  rw [hc1, hc2, ← Int.toNat_mul (abs_nonneg _) (abs_nonneg _), ← pi1Int_abs, ← pi2Int_abs,
    ← intNorm_def]

/-- Explicit bijection between the canonical residue box
$\{\nu \in \mathcal{Z}_h : 0 \le \nu \le |\omega| - 1\}$ and the quotient ring
$\mathcal{Z}_h / \omega\mathcal{Z}_h$ when $N_{\mathbb{D}}(\omega) \neq 0$. -/
noncomputable def quotientSpanSingletonEquiv {ω : hyperbolicInts} (hω : intNorm ω ≠ 0) :
    {ν : hyperbolicInts | 0 ≤ ν ∧ ν ≤ |ω| - 1} ≃ (hyperbolicInts ⧸ Ideal.span {ω}) :=
  Equiv.ofBijective (fun ν ↦ Ideal.Quotient.mk (Ideal.span {ω}) ν.1) ⟨by
    intro ⟨ν₁, hν₁⟩ ⟨ν₂, hν₂⟩ heq
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at heq
    rcases heq with ⟨q, hq⟩
    have hdiv1 : ν₁ = ν₁ + 0 * ω := by ring
    have hdiv2 : ν₁ = ν₂ + q * ω := by linear_combination hq
    have huniq := (existsUnique_div_mod_hyperbolicInts hω ν₁).unique
      (y₁ := (ν₁, 0)) (y₂ := (ν₂, q)) ⟨hdiv1, hν₁.1, hν₁.2⟩ ⟨hdiv2, hν₂.1, hν₂.2⟩
    exact Subtype.ext (congrArg Prod.fst huniq),
  by
    intro x
    obtain ⟨υ, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨⟨τ, φ⟩, ⟨hdiv, hτ0, hτle⟩, _⟩ := existsUnique_div_mod_hyperbolicInts hω υ
    dsimp only at hdiv hτ0 hτle
    refine ⟨⟨τ, hτ0, hτle⟩, ?_⟩
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
    exact ⟨-φ, by linear_combination -hdiv⟩⟩

lemma quotientSpanSingletonEquiv_def {ω : hyperbolicInts} (hω : intNorm ω ≠ 0)
    (ν : {ν : hyperbolicInts | 0 ≤ ν ∧ ν ≤ |ω| - 1}) :
    quotientSpanSingletonEquiv hω ν = Ideal.Quotient.mk (Ideal.span {ω}) ν.1 := by rfl
@[simp, grind =] lemma quotientSpanSingletonEquiv_apply {ω : hyperbolicInts} (hω : intNorm ω ≠ 0)
    (ν : {ν : hyperbolicInts | 0 ≤ ν ∧ ν ≤ |ω| - 1}) :
    quotientSpanSingletonEquiv hω ν = Ideal.Quotient.mk (Ideal.span {ω}) ν.1 := by rfl

/-- When $N_{\mathbb{D}}(\omega) \neq 0$, the quotient ring $\mathcal{Z}_h / \omega\mathcal{Z}_h$
is finite. -/
theorem finite_quotient_span_singleton {ω : hyperbolicInts} (hω : intNorm ω ≠ 0) :
    Finite (hyperbolicInts ⧸ Ideal.span {ω}) := by
  let _ : Finite {ν : hyperbolicInts | 0 ≤ ν ∧ ν ≤ |ω| - 1} :=
    (finite_Icc_abs_sub_one ω).to_subtype
  exact Finite.of_equiv _ (quotientSpanSingletonEquiv hω)

/-- **Size of $\mathcal{Z}_h / \omega\mathcal{Z}_h$**: when $N_{\mathbb{D}}(\omega) \neq 0$,
$|\mathcal{Z}_h / \omega\mathcal{Z}_h| = N_{\mathbb{D}}(|\omega|)$. -/
theorem card_quotient_span_singleton {ω : hyperbolicInts} (hω : intNorm ω ≠ 0) :
    Nat.card (hyperbolicInts ⧸ Ideal.span {ω}) = (intNorm |ω|).toNat := by
  rw [← Nat.card_congr (quotientSpanSingletonEquiv hω), Nat.card_coe_set_eq,
    ncard_Icc_abs_sub_one hω]

end HyperbolicIntegers

/-! ### 2. Hyperbolic Gaussian integers $\mathcal{G}_{\mathbb{D}}$ and topological lattice -/

section HyperbolicGaussianIntegers

open scoped QuadraticAlgebra

/-- Canonical ring embedding $\mathbb{Z}[\omega] = \mathrm{SplitComplex}\,\mathbb{Z} \hookrightarrow
\mathrm{SplitComplex}\,\mathbb{R}$. -/
def castSplitComplexIntRingHom : SplitComplex ℤ →+* SplitComplex ℝ where
  toFun z := ⟨(z.re : ℝ), (z.im : ℝ)⟩
  map_one' := by ext <;> simp
  map_mul' _ _ := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' _ _ := by ext <;> simp

lemma castSplitComplexIntRingHom_def (z : SplitComplex ℤ) :
    castSplitComplexIntRingHom z = ⟨(z.re : ℝ), (z.im : ℝ)⟩ := by rfl
@[simp, grind =] lemma re_castSplitComplexIntRingHom (z : SplitComplex ℤ) :
    (castSplitComplexIntRingHom z).re = (z.re : ℝ) := by rfl
@[simp, grind =] lemma im_castSplitComplexIntRingHom (z : SplitComplex ℤ) :
    (castSplitComplexIntRingHom z).im = (z.im : ℝ) := by rfl

theorem castSplitComplexIntRingHom_injective : Function.Injective castSplitComplexIntRingHom := by
  intro z w h; ext
  · exact Int.cast_injective (congrArg QuadraticAlgebra.re h)
  · exact Int.cast_injective (congrArg QuadraticAlgebra.im h)

@[simp, grind =] lemma castSplitComplexIntRingHom_omega :
    castSplitComplexIntRingHom QuadraticAlgebra.omega = QuadraticAlgebra.omega := by ext <;> simp
@[simp, grind =] lemma castSplitComplexIntRingHom_star (z : SplitComplex ℤ) :
    castSplitComplexIntRingHom (star z) = star (castSplitComplexIntRingHom z) := by ext <;> simp
@[simp, grind =] lemma norm_castSplitComplexIntRingHom (z : SplitComplex ℤ) :
    QuadraticAlgebra.norm (castSplitComplexIntRingHom z) =
      ((QuadraticAlgebra.norm z : ℤ) : ℝ) := by
  simp [norm_eq_re_sq_sub_im_sq]
@[simp, grind =] lemma pi1RingHom_castSplitComplexIntRingHom (z : SplitComplex ℤ) :
    pi1RingHom (castSplitComplexIntRingHom z) = ((pi1RingHom z : ℤ) : ℝ) := by simp [pi1_def]
@[simp, grind =] lemma pi2RingHom_castSplitComplexIntRingHom (z : SplitComplex ℤ) :
    pi2RingHom (castSplitComplexIntRingHom z) = ((pi2RingHom z : ℤ) : ℝ) := by simp [pi2_def]

/-- The subring $\mathcal{G}_{\mathbb{D}} = \mathbb{Z}[\mathbf{j}] =
\{x + \mathbf{j}y : x, y \in \mathbb{Z}\}$ of hyperbolic Gaussian integers in `SplitComplex ℝ`. -/
def hyperbolicGaussianSubring : Subring (SplitComplex ℝ) := castSplitComplexIntRingHom.range

lemma hyperbolicGaussianSubring_def :
    hyperbolicGaussianSubring = castSplitComplexIntRingHom.range := by rfl

lemma mem_hyperbolicGaussianSubring_iff_exists_int (z : SplitComplex ℝ) :
    z ∈ hyperbolicGaussianSubring ↔
      ∃ w : SplitComplex ℤ, castSplitComplexIntRingHom w = z := by rfl

@[simp, grind =] theorem mem_hyperbolicGaussianSubring_iff (z : SplitComplex ℝ) :
    z ∈ hyperbolicGaussianSubring ↔ ∃ a b : ℤ, z.re = a ∧ z.im = b := by
  rw [mem_hyperbolicGaussianSubring_iff_exists_int]
  refine ⟨fun ⟨w, hw⟩ ↦ ⟨w.re, w.im, (congrArg QuadraticAlgebra.re hw).symm,
    (congrArg QuadraticAlgebra.im hw).symm⟩,
    fun ⟨a, b, ha, hb⟩ ↦ ⟨⟨a, b⟩, QuadraticAlgebra.ext ha.symm hb.symm⟩⟩

/-- Explicit ring isomorphism between `SplitComplex ℤ` and `hyperbolicGaussianSubring`. -/
noncomputable def splitComplexIntEquivGaussian :
    SplitComplex ℤ ≃+* hyperbolicGaussianSubring where
  toFun z := ⟨castSplitComplexIntRingHom z, ⟨z, rfl⟩⟩
  invFun u := ⟨⌊(u : SplitComplex ℝ).re⌋, ⌊(u : SplitComplex ℝ).im⌋⟩
  left_inv _ := by ext <;> simp
  right_inv u := by
    obtain ⟨w, hw⟩ := u.2; apply Subtype.ext; dsimp only; rw [← hw]
    exact QuadraticAlgebra.ext (by simp) (by simp)
  map_mul' z w := Subtype.ext (map_mul castSplitComplexIntRingHom z w)
  map_add' z w := Subtype.ext (map_add castSplitComplexIntRingHom z w)

lemma splitComplexIntEquivGaussian_def (z : SplitComplex ℤ) :
    (splitComplexIntEquivGaussian z : SplitComplex ℝ) = castSplitComplexIntRingHom z := by rfl
@[simp, grind =] lemma coe_splitComplexIntEquivGaussian (z : SplitComplex ℤ) :
    (splitComplexIntEquivGaussian z : SplitComplex ℝ) = castSplitComplexIntRingHom z := by rfl
@[simp, grind =] lemma re_splitComplexIntEquivGaussian_symm (u : hyperbolicGaussianSubring) :
    (splitComplexIntEquivGaussian.symm u).re = ⌊(u : SplitComplex ℝ).re⌋ := by rfl
@[simp, grind =] lemma im_splitComplexIntEquivGaussian_symm (u : hyperbolicGaussianSubring) :
    (splitComplexIntEquivGaussian.symm u).im = ⌊(u : SplitComplex ℝ).im⌋ := by rfl

/-- Every hyperbolic Gaussian integer $x + \mathbf{j}y$ ($x, y \in \mathbb{Z}$) is a hyperbolic
integer in $\mathcal{Z}_h$. -/
theorem gaussianSubringLeHyperbolicInts : hyperbolicGaussianSubring ≤ hyperbolicInts := by
  rintro z ⟨w, rfl⟩
  rw [mem_hyperbolicInts_iff]
  exact ⟨pi1RingHom w, pi2RingHom w, by simp, by simp⟩

/-- The subring $\mathcal{G}_{\mathbb{D}}$ viewed inside `hyperbolicInts`. -/
noncomputable def gaussInHyperbolicInts : Subring hyperbolicInts :=
  hyperbolicGaussianSubring.comap hyperbolicInts.subtype

lemma gaussInHyperbolicInts_def :
    gaussInHyperbolicInts = hyperbolicGaussianSubring.comap hyperbolicInts.subtype := by rfl

@[simp, grind =] theorem mem_gaussInHyperbolicInts_iff (υ : hyperbolicInts) :
    υ ∈ gaussInHyperbolicInts ↔ (υ : SplitComplex ℝ) ∈ hyperbolicGaussianSubring := by rfl

/-- Explicit ring isomorphism between `SplitComplex ℤ` and `gaussInHyperbolicInts`. -/
noncomputable def splitComplexIntEquivGaussInHyperbolic :
    SplitComplex ℤ ≃+* gaussInHyperbolicInts where
  toFun z := ⟨⟨castSplitComplexIntRingHom z, gaussianSubringLeHyperbolicInts ⟨z, rfl⟩⟩, ⟨z, rfl⟩⟩
  invFun u := ⟨⌊((u : hyperbolicInts) : SplitComplex ℝ).re⌋,
    ⌊((u : hyperbolicInts) : SplitComplex ℝ).im⌋⟩
  left_inv _ := by ext <;> simp
  right_inv u := by
    obtain ⟨w, hw⟩ := u.2
    change castSplitComplexIntRingHom w = ((u : hyperbolicInts) : SplitComplex ℝ) at hw
    apply Subtype.ext; apply Subtype.ext
    change castSplitComplexIntRingHom ⟨⌊((u : hyperbolicInts) : SplitComplex ℝ).re⌋,
      ⌊((u : hyperbolicInts) : SplitComplex ℝ).im⌋⟩ = ((u : hyperbolicInts) : SplitComplex ℝ)
    rw [← hw]
    exact QuadraticAlgebra.ext (by simp) (by simp)
  map_mul' z w := Subtype.ext (Subtype.ext (map_mul castSplitComplexIntRingHom z w))
  map_add' z w := Subtype.ext (Subtype.ext (map_add castSplitComplexIntRingHom z w))

lemma splitComplexIntEquivGaussInHyperbolic_def (z : SplitComplex ℤ) :
    (((splitComplexIntEquivGaussInHyperbolic z : gaussInHyperbolicInts) : hyperbolicInts) :
      SplitComplex ℝ) = castSplitComplexIntRingHom z := by rfl
@[simp, grind =] lemma coe_coe_splitComplexIntEquivGaussInHyperbolic (z : SplitComplex ℤ) :
    (((splitComplexIntEquivGaussInHyperbolic z : gaussInHyperbolicInts) : hyperbolicInts) :
      SplitComplex ℝ) = castSplitComplexIntRingHom z := by rfl
@[simp, grind =] lemma re_splitComplexIntEquivGaussInHyperbolic_symm (u : gaussInHyperbolicInts) :
    (splitComplexIntEquivGaussInHyperbolic.symm u).re =
      ⌊((u : hyperbolicInts) : SplitComplex ℝ).re⌋ := by rfl
@[simp, grind =] lemma im_splitComplexIntEquivGaussInHyperbolic_symm (u : gaussInHyperbolicInts) :
    (splitComplexIntEquivGaussInHyperbolic.symm u).im =
      ⌊((u : hyperbolicInts) : SplitComplex ℝ).im⌋ := by rfl

/-- Parity characterization of $\mathcal{G}_{\mathbb{D}}$ inside $\mathcal{Z}_h$:
$\upsilon \in \mathcal{G}_{\mathbb{D}} \iff \pi_1(\upsilon) \bmod 2 = \pi_2(\upsilon) \bmod 2$. -/
theorem mem_gaussInHyperbolicInts_iff_emod_eq (υ : hyperbolicInts) :
    υ ∈ gaussInHyperbolicInts ↔ pi1Int υ % 2 = pi2Int υ % 2 := by
  rw [mem_gaussInHyperbolicInts_iff, mem_hyperbolicGaussianSubring_iff]
  constructor
  · rintro ⟨x, y, hx, hy⟩
    have h1 : pi1Int υ = x + y :=
      Int.cast_injective (α := ℝ) (by rw [cast_pi1Int, pi1_def, hx, hy, Int.cast_add])
    have h2 : pi2Int υ = x - y :=
      Int.cast_injective (α := ℝ) (by rw [cast_pi2Int, pi2_def, hx, hy, Int.cast_sub])
    omega
  · intro hmod
    have hdvd : (2 : ℤ) ∣ pi1Int υ - pi2Int υ := by omega
    rcases hdvd with ⟨y, hy⟩
    refine ⟨pi2Int υ + y, y, ?_, ?_⟩
    · have hre := two_mul_re_eq_pi1_add_pi2 (υ : SplitComplex ℝ)
      rw [← cast_pi1Int, ← cast_pi2Int] at hre
      have hsum : pi1Int υ + pi2Int υ = 2 * (pi2Int υ + y) := by omega
      have hsumR : (pi1Int υ : ℝ) + (pi2Int υ : ℝ) = 2 * ((pi2Int υ + y : ℤ) : ℝ) := by
        exact_mod_cast hsum
      linarith
    · have him := two_mul_im_eq_pi1_sub_pi2 (υ : SplitComplex ℝ)
      rw [← cast_pi1Int, ← cast_pi2Int] at him
      have hsubR : (pi1Int υ : ℝ) - (pi2Int υ : ℝ) = 2 * (y : ℝ) := by exact_mod_cast hy
      linarith

/-- Binary congruence characterization of $\mathcal{G}_{\mathbb{D}}$ inside $\mathcal{Z}_h$:
$\upsilon \in \mathcal{G}_{\mathbb{D}} \iff 2 \mid \upsilon \lor 2 \mid (\upsilon - 1)$. -/
theorem mem_gaussInHyperbolicInts_iff_mod_two (υ : hyperbolicInts) :
    υ ∈ gaussInHyperbolicInts ↔ (2 : hyperbolicInts) ∣ υ ∨ (2 : hyperbolicInts) ∣ υ - 1 := by
  rw [mem_gaussInHyperbolicInts_iff_emod_eq, dvd_hyperbolicInts_iff, dvd_hyperbolicInts_iff]
  have hpi1_2 : pi1Int (2 : hyperbolicInts) = 2 := by exact_mod_cast pi1Int_natCast 2
  have hpi2_2 : pi2Int (2 : hyperbolicInts) = 2 := by exact_mod_cast pi2Int_natCast 2
  rw [hpi1_2, hpi2_2, pi1Int_sub, pi2Int_sub, pi1Int_one, pi2Int_one]
  omega

/-- The quotient ring $\mathcal{Z}_h / 2\mathcal{Z}_h$ has cardinality $4$. -/
theorem card_quotient_span_two :
    Nat.card (hyperbolicInts ⧸ Ideal.span {(2 : hyperbolicInts)}) = 4 := by
  have hpi1 : pi1Int (2 : hyperbolicInts) = 2 := by exact_mod_cast pi1Int_natCast 2
  have hpi2 : pi2Int (2 : hyperbolicInts) = 2 := by exact_mod_cast pi2Int_natCast 2
  have h2 : intNorm (2 : hyperbolicInts) ≠ 0 := by rw [intNorm_def, hpi1, hpi2]; decide
  rw [card_quotient_span_singleton h2, intNorm_abs, intNorm_def, hpi1, hpi2]
  decide

/-- The four residue classes of $\mathcal{Z}_h / 2\mathcal{Z}_h$ are precisely
$\{\hat{0}, \hat{1}, \widehat{\mathbf{e}_1}, \widehat{\mathbf{e}_2}\}$. -/
theorem univ_quotient_span_two :
    (Set.univ : Set (hyperbolicInts ⧸ Ideal.span {(2 : hyperbolicInts)})) =
      {0, 1, Ideal.Quotient.mk (Ideal.span {(2 : hyperbolicInts)}) e₁Int,
        Ideal.Quotient.mk (Ideal.span {(2 : hyperbolicInts)}) e₂Int} := by
  ext x
  simp only [Set.mem_univ, Set.mem_insert_iff, Set.mem_singleton_iff, true_iff]
  obtain ⟨υ, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hpi1_2 : pi1Int (2 : hyperbolicInts) = 2 := by exact_mod_cast pi1Int_natCast 2
  have hpi2_2 : pi2Int (2 : hyperbolicInts) = 2 := by exact_mod_cast pi2Int_natCast 2
  have h2 : intNorm (2 : hyperbolicInts) ≠ 0 := by rw [intNorm_def, hpi1_2, hpi2_2]; decide
  obtain ⟨⟨τ, φ⟩, ⟨hdiv, hτ0, hτle⟩, _⟩ := existsUnique_div_mod_hyperbolicInts h2 υ
  dsimp only at hdiv hτ0 hτle
  have hmk : Ideal.Quotient.mk (Ideal.span {(2 : hyperbolicInts)}) υ =
      Ideal.Quotient.mk (Ideal.span {(2 : hyperbolicInts)}) τ := by
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]; exact ⟨φ, by linear_combination hdiv⟩
  rw [hmk]
  rw [le_hyperbolicInts_iff_pi1Int_and_pi2Int, pi1Int_zero, pi2Int_zero] at hτ0
  have habs2 : |(2 : ℤ)| = 2 := rfl
  rw [le_hyperbolicInts_iff_pi1Int_and_pi2Int, pi1Int_sub, pi2Int_sub, pi1Int_abs, pi2Int_abs,
    pi1Int_one, pi2Int_one, hpi1_2, hpi2_2, habs2] at hτle
  have h1cases : pi1Int τ = 0 ∨ pi1Int τ = 1 := by omega
  have h2cases : pi2Int τ = 0 ∨ pi2Int τ = 1 := by omega
  rcases h1cases with h1 | h1 <;> rcases h2cases with h2' | h2'
  · left
    have hτ : τ = 0 := ext_pi1Int_pi2Int (by simpa using h1) (by simpa using h2')
    rw [hτ]; simp
  · right; right; right
    have hτ : τ = e₂Int := ext_pi1Int_pi2Int (by simpa using h1) (by simpa using h2')
    rw [hτ]
  · right; right; left
    have hτ : τ = e₁Int := ext_pi1Int_pi2Int (by simpa using h1) (by simpa using h2')
    rw [hτ]
  · right; left
    have hτ : τ = 1 := ext_pi1Int_pi2Int (by simpa using h1) (by simpa using h2')
    rw [hτ]; simp

private lemma isClosed_range_intCast_real : IsClosed (Set.range (Int.cast : ℤ → ℝ)) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  have hlt1 : (⌊x⌋ : ℝ) < x := lt_of_le_of_ne (Int.floor_le x) fun heq ↦ hx ⟨⌊x⌋, heq⟩
  have hlt2 : x < (⌊x⌋ : ℝ) + 1 := Int.lt_floor_add_one x
  refine mem_nhds_iff.mpr ⟨Set.Ioo (⌊x⌋ : ℝ) ((⌊x⌋ : ℝ) + 1), ?_, isOpen_Ioo, ⟨hlt1, hlt2⟩⟩
  rintro y ⟨hy1, hy2⟩ ⟨n, rfl⟩
  have hn1 : ⌊x⌋ < n := by exact_mod_cast hy1
  have hn2 : n < ⌊x⌋ + 1 := by exact_mod_cast hy2
  omega

/-- The hyperbolic integers $\mathcal{Z}_h$ form a closed subset of `SplitComplex ℝ`. -/
theorem isClosed_hyperbolicInts : IsClosed (hyperbolicInts : Set (SplitComplex ℝ)) := by
  have hset : (hyperbolicInts : Set (SplitComplex ℝ)) =
      PaperLib.SplitComplex.toNullCoordsCLE ⁻¹'
        (Set.range (Int.cast : ℤ → ℝ) ×ˢ Set.range (Int.cast : ℤ → ℝ)) := by
    ext z
    simp only [SetLike.mem_coe, mem_hyperbolicInts_iff, Set.mem_preimage, Set.mem_prod,
      Set.mem_range, PaperLib.SplitComplex.toNullCoordsCLE_apply, pi1_def, pi2_def]
    exact ⟨fun ⟨a, b, ha, hb⟩ ↦ ⟨⟨b, hb.symm⟩, ⟨a, ha.symm⟩⟩,
      fun ⟨⟨b, hb⟩, ⟨a, ha⟩⟩ ↦ ⟨a, b, ha.symm, hb.symm⟩⟩
  rw [hset]
  exact (isClosed_range_intCast_real.prod isClosed_range_intCast_real).preimage
    PaperLib.SplitComplex.continuous_toNullCoordsCLE

/-- The hyperbolic Gaussian integers $\mathcal{G}_{\mathbb{D}}$ form a closed subset of
`SplitComplex ℝ`. -/
theorem isClosed_hyperbolicGaussianSubring :
    IsClosed (hyperbolicGaussianSubring : Set (SplitComplex ℝ)) := by
  have hset : (hyperbolicGaussianSubring : Set (SplitComplex ℝ)) =
      (QuadraticAlgebra.re ⁻¹' Set.range (Int.cast : ℤ → ℝ)) ∩
        (QuadraticAlgebra.im ⁻¹' Set.range (Int.cast : ℤ → ℝ)) := by
    ext z
    simp only [SetLike.mem_coe, mem_hyperbolicGaussianSubring_iff, Set.mem_inter_iff,
      Set.mem_preimage, Set.mem_range]
    exact ⟨fun ⟨a, b, ha, hb⟩ ↦ ⟨⟨a, ha.symm⟩, ⟨b, hb.symm⟩⟩,
      fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦ ⟨a, b, ha.symm, hb.symm⟩⟩
  rw [hset]
  exact (isClosed_range_intCast_real.preimage PaperLib.SplitComplex.continuous_re).inter
    (isClosed_range_intCast_real.preimage PaperLib.SplitComplex.continuous_im)

/-- Every element $\delta \in \mathrm{SplitComplex}\,\mathbb{R}$ in the unit order interval
$0 \le \delta \le 1$ satisfies $\|\delta\|_{\mathbb{D}} \le 1$. -/
theorem norm_le_one_of_nonneg_of_le_one {δ : SplitComplex ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    hyperbolicNorm δ ≤ 1 := by
  have habs : |δ| ≤ |(1 : SplitComplex ℝ)| := by
    rw [abs_of_nonneg h0, abs_of_nonneg zero_le_one]; exact h1
  exact (hyperbolicNorm_mono_of_abs_le habs).trans_eq hyperbolicNorm_one

/-- Fundamental parallelepiped decomposition for $\mathcal{Z}_h$: every
$z \in \mathrm{SplitComplex}\,\mathbb{R}$ splits as $z = \upsilon + (z - \upsilon)$ with
$\upsilon \in \mathcal{Z}_h$ and $0 \le z - \upsilon \le 1$. -/
theorem exists_mem_hyperbolicInts_and_sub_mem_Icc (z : SplitComplex ℝ) :
    ∃ υ ∈ hyperbolicInts, 0 ≤ z - υ ∧ z - υ ≤ 1 := by
  refine ⟨(⌊pi1RingHom z⌋ : ℝ) • ePlus + (⌊pi2RingHom z⌋ : ℝ) • eMinus,
    ⟨⌊pi1RingHom z⌋, ⌊pi2RingHom z⌋, rfl⟩, ?_, ?_⟩
  · rw [le_iff_pi1_le_and_pi2_le]
    simp only [map_zero, map_sub, map_add, pi1RingHom_smul, pi2RingHom_smul, pi1RingHom_ePlus,
      pi2RingHom_ePlus, pi1RingHom_eMinus, pi2RingHom_eMinus, mul_one, mul_zero, add_zero, zero_add]
    exact ⟨sub_nonneg.mpr (Int.floor_le _), sub_nonneg.mpr (Int.floor_le _)⟩
  · rw [le_iff_pi1_le_and_pi2_le]
    simp only [map_one, map_sub, map_add, pi1RingHom_smul, pi2RingHom_smul, pi1RingHom_ePlus,
      pi2RingHom_ePlus, pi1RingHom_eMinus, pi2RingHom_eMinus, mul_one, mul_zero, add_zero, zero_add]
    exact ⟨by linarith [Int.lt_floor_add_one (pi1RingHom z)],
      by linarith [Int.lt_floor_add_one (pi2RingHom z)]⟩

/-- Fundamental parallelepiped decomposition for $\mathcal{Z}_h$ together with the norm bound
$\|z - \upsilon\|_{\mathbb{D}} \le 1$. -/
theorem exists_mem_hyperbolicInts_and_sub_mem_Icc_and_norm_le_one (z : SplitComplex ℝ) :
    ∃ υ ∈ hyperbolicInts, 0 ≤ z - υ ∧ z - υ ≤ 1 ∧ hyperbolicNorm (z - υ) ≤ 1 := by
  obtain ⟨υ, hυ, h0, h1⟩ := exists_mem_hyperbolicInts_and_sub_mem_Icc z
  exact ⟨υ, hυ, h0, h1, norm_le_one_of_nonneg_of_le_one h0 h1⟩

/-- Bounded lattice approximation for $\mathcal{G}_{\mathbb{D}}$: for every
$z \in \mathrm{SplitComplex}\,\mathbb{R}$, there exists $\upsilon \in \mathcal{G}_{\mathbb{D}}$
with $\|z - \upsilon\|_{\mathbb{D}} \le 2$. -/
theorem exists_mem_hyperbolicGaussianSubring_and_norm_sub_le (z : SplitComplex ℝ) :
    ∃ υ ∈ hyperbolicGaussianSubring, hyperbolicNorm (z - υ) ≤ 2 := by
  let w : SplitComplex ℤ := ⟨⌊z.re⌋, ⌊z.im⌋⟩
  refine ⟨castSplitComplexIntRingHom w, ⟨w, rfl⟩, ?_⟩
  rw [hyperbolicNorm_def_max, QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub,
    re_castSplitComplexIntRingHom, im_castSplitComplexIntRingHom]
  have hre0 : 0 ≤ z.re - (⌊z.re⌋ : ℝ) := sub_nonneg.mpr (Int.floor_le z.re)
  have hre1 : z.re - (⌊z.re⌋ : ℝ) ≤ 1 := by linarith [Int.lt_floor_add_one z.re]
  have him0 : 0 ≤ z.im - (⌊z.im⌋ : ℝ) := sub_nonneg.mpr (Int.floor_le z.im)
  have him1 : z.im - (⌊z.im⌋ : ℝ) ≤ 1 := by linarith [Int.lt_floor_add_one z.im]
  exact max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩)

end HyperbolicGaussianIntegers

end Papers.arxiv_2207_00355.Hyperbolic
