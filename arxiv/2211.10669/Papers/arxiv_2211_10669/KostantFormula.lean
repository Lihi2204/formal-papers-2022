module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sagar Shrivastava, "Littlewood-Richardson
   coefficients as a signed sum of Kostka numbers", arXiv:2211.10669,
   https://arxiv.org/abs/2211.10669. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_10669.Defs
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.Base
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.Datum
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.Staircase
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.WeylGroup
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootDatum.WeylGroup
public import TauCeti.LinearAlgebra.RootSystem.KostantPartition.Basic
public import TauCeti.LinearAlgebra.RootSystem.KostantPartition.Multiplicity
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Denominator.Basic
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Sign
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Alternant
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Bialternant
import TauCeti.LinearAlgebra.RootSystem.KostantPartition.Inverse
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Symmetric

/-!
# Kostant Partition Function and Kostka–Kostant Formula for `GL_{n+1}` (`arXiv:2211.10669`, §2)

This module bridges the multivariate polynomial realization of Schur polynomials in
`MvPolynomial (Fin (n + 1)) ℤ` with the integral group algebra
`AddMonoidAlgebra ℤ (ULift.{0} (Fin (n + 1)) →₀ ℤ)` of the canonical `GL_{n + 1}` root datum
`TauCeti.GeneralLinear.diagonalRootDatum.{0} (n + 1)`, proving the Kostant weight multiplicity
formula for Schur polynomials and Kostka numbers (`main.tex:204–213, 295`) under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2211_10669.glKostantPartition`: the Kostant partition function `𝔓` for the
  positive roots of `GL_{n + 1}`.
- `Papers.arxiv_2211_10669.permEquivGLWeylGroup`: the explicit group isomorphism
  `Equiv.Perm (Fin (n + 1)) ≃* (diagonalRootDatum.{0} (n + 1)).weylGroup`, together with its
  coordinate action (`permEquivGLWeylGroup_smul_apply`) and sign compatibility
  (`weylSign_permEquivGLWeylGroup`).
- `Papers.arxiv_2211_10669.mvToGLChar`: the ring homomorphism embedding
  `MvPolynomial (Fin (n + 1)) ℤ` into the character algebra
  `AddMonoidAlgebra ℤ (ULift.{0} (Fin (n + 1)) →₀ ℤ)`.
- `Papers.arxiv_2211_10669.glKostantPartition_generating_relation`: the formal inversion
  identity of the Kostant partition function (`main.tex:207`).
- `Papers.arxiv_2211_10669.mvToGLChar_diagramSchurPoly_coeff_eq_kostant`: Kostant's weight
  multiplicity formula for any Schur polynomial and any integral weight `ω`.
- `Papers.arxiv_2211_10669.kostkaNumber_eq_signed_sum_kostantPartition`: the Kostka–Kostant
  formula `K_{λ μ} = ∑_{σ ∈ S_{n+1}} (-1)^σ 𝔓(σ(λ + ρ) - (μ + ρ))` (`main.tex:211, 295`).
- `Papers.arxiv_2211_10669.mvToGLChar_diagramSchurPoly_coeff_perm_invariant`: Weyl-group
  invariance of Schur weight multiplicities (used for unordered weights in `main.tex:297–303`).
-/

public section

namespace Papers.arxiv_2211_10669

open Finset MvPolynomial TauCeti TauCeti.GeneralLinear YoungDiagram

/-! ### `GL_{n+1}` Kostant partition function and Weyl group isomorphism -/

/-- The Kostant partition function `𝔓` for the positive roots of the canonical `GL_{n + 1}` root
datum (`main.tex:204–211`). -/
noncomputable def glKostantPartition (n : ℕ) (ω : ULift.{0} (Fin (n + 1)) →₀ ℤ) : ℕ :=
  kostantPartition (diagonalRootDatum.{0} (n + 1)) (diagonalRootBase.{0} n) ω

/-- Unfolding lemma for `glKostantPartition`. -/
theorem glKostantPartition_def (n : ℕ) (ω : ULift.{0} (Fin (n + 1)) →₀ ℤ) :
    glKostantPartition n ω =
      kostantPartition (diagonalRootDatum.{0} (n + 1)) (diagonalRootBase.{0} n) ω := by
  rfl

/-- **Generating relation for the `GL_{n + 1}` Kostant partition function** (`main.tex:207`):
expanding the formal identity `(∏_{α ∈ Φ⁺} (1 - e^α)) · (∑_ω 𝔓(ω) e^ω) = 1` at each weight `ω`
gives `∑_{T ⊆ Φ⁺} (-1)^|T| 𝔓(ω - ∑_{α ∈ T} α) = δ_{ω, 0}`. -/
theorem glKostantPartition_generating_relation (n : ℕ) (ω : ULift.{0} (Fin (n + 1)) →₀ ℤ) :
    ∑ T ∈ (posRootsFinset (diagonalRootDatum.{0} (n + 1))
        (diagonalRootBase.{0} n)).powerset,
      (-1 : ℤ) ^ T.card *
        (glKostantPartition n
          (ω - ∑ i ∈ T, (diagonalRootDatum.{0} (n + 1)).root i) : ℤ) =
      if ω = 0 then 1 else 0 := by
  classical
  simp only [glKostantPartition_def]
  convert sum_powerset_neg_one_pow_mul_kostantPartition
    (diagonalRootDatum.{0} (n + 1)) (diagonalRootBase.{0} n) ω

/-- **Division by the `GL_{n + 1}` Weyl denominator**: pairing `f · Δ` against the Kostant
partition function recovers the coefficient of `f` at `ω`. -/
theorem sum_coeff_mul_glWeylDenominator_mul_kostantPartition (n : ℕ)
    (f : AddMonoidAlgebra ℤ (ULift.{0} (Fin (n + 1)) →₀ ℤ))
    (ω : ULift.{0} (Fin (n + 1)) →₀ ℤ) :
    (((f * weylDenominator (diagonalRootDatum.{0} (n + 1)) (diagonalRootBase.{0} n)).coeff).sum
        fun x c => c * (glKostantPartition n (x - ω) : ℤ)) =
      f.coeff ω := by
  simpa only [glKostantPartition_def] using
    RootPairing.sum_coeff_mul_weylDenominator_mul_kostantPartition
      (diagonalRootDatum.{0} (n + 1)) (diagonalRootBase.{0} n) f ω

/-- The canonical group isomorphism between `Equiv.Perm (Fin (n + 1))` and the Weyl group of the
diagonal `GL_{n + 1}` root datum. -/
noncomputable def permEquivGLWeylGroup (n : ℕ) :
    Equiv.Perm (Fin (n + 1)) ≃* (diagonalRootDatum.{0} (n + 1)).weylGroup :=
  (Equiv.ulift.{0, 0}.symm.permCongrHom).trans
    ((SplitTorus.coordinatePermMulEquivWeylGroup (σ := ULift.{0} (Fin (n + 1)))).trans
      (diagonalWeylGroupMulEquivCoordinateWeylGroup.{0} (n + 1)).symm)

/-- Coordinate formula for the action of `permEquivGLWeylGroup n σ` on the `GL_{n + 1}` weight
lattice: `(σ • x)(a) = x(σ⁻¹(a))`. -/
@[simp, grind =]
theorem permEquivGLWeylGroup_smul_apply (n : ℕ) (σ : Equiv.Perm (Fin (n + 1)))
    (x : ULift.{0} (Fin (n + 1)) →₀ ℤ) (a : ULift.{0} (Fin (n + 1))) :
    (permEquivGLWeylGroup n σ • x) a = x (ULift.up (σ.symm a.down)) := by
  let _ : Nontrivial ℤˣ := ⟨⟨1, -1, by decide⟩⟩
  have hq :
      permEquivGLWeylGroup n σ =
        diagonalNormalizerQuotientMulEquivWeylGroup.{0} ℤ (n + 1)
          (⟨permutationGL (k := ℤ) σ, permutationGL_mem_normalizer σ⟩ :
            Subgroup.normalizer (TauCeti.diagonalTorus ℤ (n + 1) : Set (GL (Fin (n + 1)) ℤ))) := by
    rw [diagonalNormalizerQuotientMulEquivWeylGroup_permutationGL]
    rfl
  rw [hq, diagonalNormalizerQuotientMulEquivWeylGroup_smul_apply,
    diagonalNormalizerQuotientMulEquivPerm_mk, diagonalNormalizerPerm_permutationGL]

/-- A transposition in `S_{n + 1}` maps under `permEquivGLWeylGroup n` to the corresponding
diagonal-root reflection in the `GL_{n + 1}` Weyl group. -/
theorem permEquivGLWeylGroup_swap (n : ℕ) {i j : Fin (n + 1)} (hij : i ≠ j) :
    permEquivGLWeylGroup n (Equiv.swap i j) =
      RootPairing.weylGroup.ofIdx (diagonalRootDatum.{0} (n + 1))
        (⟨(ULift.up i, ULift.up j), fun h => hij (congrArg ULift.down h)⟩ :
          DiagonalRootIndex.{0} (n + 1)) := by
  let _ : Nontrivial ℤˣ := ⟨⟨1, -1, by decide⟩⟩
  have hq :
      permEquivGLWeylGroup n (Equiv.swap i j) =
        diagonalNormalizerQuotientMulEquivWeylGroup.{0} ℤ (n + 1)
          (⟨permutationGL (k := ℤ) (Equiv.swap i j),
            permutationGL_mem_normalizer (Equiv.swap i j)⟩ :
            Subgroup.normalizer (TauCeti.diagonalTorus ℤ (n + 1) : Set (GL (Fin (n + 1)) ℤ))) := by
    rw [diagonalNormalizerQuotientMulEquivWeylGroup_permutationGL]
    rfl
  rw [hq, diagonalNormalizerQuotientMulEquivWeylGroup_permutationGL_swap i j hij]

/-- **Sign compatibility**: the Weyl group sign character on `GL_{n + 1}` pulls back along
`permEquivGLWeylGroup n` to the permutation sign `Equiv.Perm.sign`. -/
@[simp, grind =]
theorem weylSign_permEquivGLWeylGroup (n : ℕ) (σ : Equiv.Perm (Fin (n + 1))) :
    weylSign (diagonalRootDatum.{0} (n + 1)) (diagonalRootBase.{0} n)
        (permEquivGLWeylGroup n σ) =
      Equiv.Perm.sign σ := by
  let f : (diagonalRootDatum.{0} (n + 1)).weylGroup →* ℤˣ :=
    Equiv.Perm.sign.comp (permEquivGLWeylGroup n).symm.toMonoidHom
  have hf : f = weylSign (diagonalRootDatum.{0} (n + 1)) (diagonalRootBase.{0} n) := by
    refine eq_weylSign_of_forall_ofIdx (diagonalRootDatum.{0} (n + 1))
      (diagonalRootBase.{0} n) fun p => ?_
    rcases p with ⟨⟨⟨i⟩, ⟨j⟩⟩, hij⟩
    have hij' : i ≠ j := fun h => hij (congrArg ULift.up h)
    have hsymm : (permEquivGLWeylGroup n).symm
        (RootPairing.weylGroup.ofIdx (diagonalRootDatum.{0} (n + 1))
          ⟨(ULift.up i, ULift.up j), hij⟩) = Equiv.swap i j := by
      apply (permEquivGLWeylGroup n).injective
      rw [MulEquiv.apply_symm_apply, permEquivGLWeylGroup_swap n hij']
    change Equiv.Perm.sign ((permEquivGLWeylGroup n).symm _) = -1
    rw [hsymm, Equiv.Perm.sign_swap hij']
  have hval := congrArg (fun g => g (permEquivGLWeylGroup n σ)) hf.symm
  simpa [f] using hval

/-- The staircase-shifted Weyl action on `GL_{n + 1}` weights equals the root-inversion shift
`w • x - ∑_{α > 0, w⁻¹ α < 0} α`, matching the dot action without leaving the integral lattice. -/
theorem smul_add_diagonalStaircase_sub_permEquivGLWeylGroup (n : ℕ)
    (σ : Equiv.Perm (Fin (n + 1))) (x : ULift.{0} (Fin (n + 1)) →₀ ℤ) :
    permEquivGLWeylGroup n σ • (x + diagonalStaircase.{0} n) - diagonalStaircase.{0} n =
      permEquivGLWeylGroup n σ • x -
        ∑ i ∈ inversionsFinset (diagonalRootDatum.{0} (n + 1)) (diagonalRootBase.{0} n)
            (permEquivGLWeylGroup n σ)⁻¹,
          (diagonalRootDatum.{0} (n + 1)).root i :=
  smul_add_diagonalStaircase_sub_diagonalStaircase n (permEquivGLWeylGroup n σ) x

/-! ### Weight embeddings and the character ring homomorphism `mvToGLChar` -/

/-- Embed a nonnegative exponent tuple `d : Fin (n + 1) →₀ ℕ` into the `GL_{n + 1}` integral
weight lattice `ULift.{0} (Fin (n + 1)) →₀ ℤ`. -/
noncomputable def natWeightToGLWeight (n : ℕ) (d : Fin (n + 1) →₀ ℕ) :
    ULift.{0} (Fin (n + 1)) →₀ ℤ :=
  Finsupp.equivFunOnFinite.symm fun a => (d a.down : ℤ)

/-- Coordinate evaluation of `natWeightToGLWeight`. -/
@[simp, grind =]
theorem natWeightToGLWeight_apply (n : ℕ) (d : Fin (n + 1) →₀ ℕ)
    (a : ULift.{0} (Fin (n + 1))) :
    natWeightToGLWeight n d a = (d a.down : ℤ) := by
  rfl

/-- `natWeightToGLWeight n` is injective. -/
theorem natWeightToGLWeight_injective (n : ℕ) :
    Function.Injective (natWeightToGLWeight n) := by
  intro d₁ d₂ h
  ext i
  have hi := congrArg (fun x => x (ULift.up i)) h
  simp only [natWeightToGLWeight_apply, Nat.cast_inj] at hi
  exact hi

/-- `natWeightToGLWeight n` preserves addition. -/
@[simp]
theorem natWeightToGLWeight_add (n : ℕ) (d₁ d₂ : Fin (n + 1) →₀ ℕ) :
    natWeightToGLWeight n (d₁ + d₂) =
      natWeightToGLWeight n d₁ + natWeightToGLWeight n d₂ := by
  ext a
  simp

/-- `natWeightToGLWeight n` preserves zero. -/
@[simp]
theorem natWeightToGLWeight_zero (n : ℕ) :
    natWeightToGLWeight n 0 = 0 := by
  ext a
  simp

/-- `natWeightToGLWeight n` maps a basis vector `Finsupp.single i k` to
`Finsupp.single (ULift.up i) (k : ℤ)`. -/
@[simp]
theorem natWeightToGLWeight_single (n : ℕ) (i : Fin (n + 1)) (k : ℕ) :
    natWeightToGLWeight n (Finsupp.single i k) = Finsupp.single (ULift.up i) (k : ℤ) := by
  ext ⟨j⟩
  by_cases h : i = j
  · subst h; simp
  · have h' : (ULift.up i : ULift.{0} (Fin (n + 1))) ≠ ULift.up j :=
      fun heq => h (congrArg ULift.down heq)
    simp [h, h']

/-- The `GL_{n + 1}` dominant weight `ULift.{0} (Fin (n + 1)) →₀ ℤ` of a Young diagram `μ`,
whose `i`-th coordinate is the row length `μ.rowLen i`. -/
noncomputable def diagramWeight (n : ℕ) (μ : YoungDiagram) :
    ULift.{0} (Fin (n + 1)) →₀ ℤ :=
  Finsupp.equivFunOnFinite.symm fun a => (μ.rowLen a.down : ℤ)

/-- Coordinate evaluation of `diagramWeight`. -/
@[simp, grind =]
theorem diagramWeight_apply (n : ℕ) (μ : YoungDiagram) (a : ULift.{0} (Fin (n + 1))) :
    diagramWeight n μ a = (μ.rowLen a.down : ℤ) := by
  rfl

/-- `diagramWeight n μ` is the image of `rowLenWeight (n + 1) μ` under `natWeightToGLWeight n`. -/
theorem natWeightToGLWeight_rowLenWeight (n : ℕ) (μ : YoungDiagram) :
    natWeightToGLWeight n (rowLenWeight (n + 1) μ) = diagramWeight n μ := by
  ext a
  simp [rowLenWeight_apply]

/-- The shifted dominant weight `diagramWeight n μ + diagonalStaircase n` evaluates at `ULift.up j`
to the beta-number `μ.betaNumber (n + 1) j`. -/
theorem diagramWeight_add_diagonalStaircase_apply (n : ℕ) (μ : YoungDiagram) (j : Fin (n + 1)) :
    (diagramWeight n μ + diagonalStaircase.{0} n) (ULift.up j) =
      (μ.betaNumber (n + 1) j : ℤ) := by
  have hj : (j : ℕ) ≤ n := Nat.lt_succ_iff.mp j.isLt
  rw [Finsupp.add_apply, diagramWeight_apply, diagonalStaircase_apply,
    betaNumber_eq_rowLen_add_staircaseVec, staircaseVec_apply]
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_sub hj]

/-- Ring homomorphism embedding `MvPolynomial (Fin (n + 1)) ℤ` into the character algebra
`AddMonoidAlgebra ℤ (ULift.{0} (Fin (n + 1)) →₀ ℤ)` by `X i ↦ e^{ε_i}`. -/
noncomputable def mvToGLChar (n : ℕ) :
    MvPolynomial (Fin (n + 1)) ℤ →+*
      AddMonoidAlgebra ℤ (ULift.{0} (Fin (n + 1)) →₀ ℤ) :=
  MvPolynomial.eval₂Hom (AddMonoidAlgebra.singleZeroRingHom (R := ℤ))
    fun i : Fin (n + 1) =>
      AddMonoidAlgebra.single (Finsupp.single (ULift.up i) (1 : ℤ)) (1 : ℤ)

/-- Image of a variable `X i` under `mvToGLChar n`. -/
@[simp, grind =]
theorem mvToGLChar_X (n : ℕ) (i : Fin (n + 1)) :
    mvToGLChar n (X i) =
      AddMonoidAlgebra.single (Finsupp.single (ULift.up i) (1 : ℤ)) (1 : ℤ) := by
  simp [mvToGLChar]

/-- Image of a constant `C c` under `mvToGLChar n`. -/
theorem mvToGLChar_C (n : ℕ) (c : ℤ) :
    mvToGLChar n (C c) = AddMonoidAlgebra.single 0 c := by
  rw [mvToGLChar, eval₂Hom_C]
  rfl

/-- Image of a variable power `X i ^ k` under `mvToGLChar n`. -/
theorem mvToGLChar_X_pow (n : ℕ) (i : Fin (n + 1)) (k : ℕ) :
    mvToGLChar n ((X i : MvPolynomial (Fin (n + 1)) ℤ) ^ k) =
      AddMonoidAlgebra.single (Finsupp.single (ULift.up i) (k : ℤ)) (1 : ℤ) := by
  rw [map_pow, mvToGLChar_X, AddMonoidAlgebra.single_pow, one_pow, Finsupp.smul_single,
    nsmul_eq_mul, mul_one]

private theorem finsupp_sum_apply_eq {ι α M : Type*} [AddCommMonoid M]
    (s : Finset ι) (f : ι → α →₀ M) (x : α) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x :=
  map_sum (Finsupp.applyAddHom x) f s

/-- Image of a monomial `monomial d c` under `mvToGLChar n`. -/
theorem mvToGLChar_monomial (n : ℕ) (d : Fin (n + 1) →₀ ℕ) (c : ℤ) :
    mvToGLChar n (monomial d c) =
      AddMonoidAlgebra.single (natWeightToGLWeight n d) c := by
  rw [monomial_eq, map_mul, mvToGLChar_C, Finsupp.prod, map_prod]
  have hprod :
      ∏ x ∈ d.support, mvToGLChar n ((X x : MvPolynomial (Fin (n + 1)) ℤ) ^ d x) =
        AddMonoidAlgebra.single (natWeightToGLWeight n d) (1 : ℤ) := by
    have h1 :
        ∏ x ∈ d.support, mvToGLChar n ((X x : MvPolynomial (Fin (n + 1)) ℤ) ^ d x) =
          ∏ x ∈ d.support,
            AddMonoidAlgebra.single (Finsupp.single (ULift.up x) (d x : ℤ)) (1 : ℤ) :=
      Finset.prod_congr rfl fun x _ => mvToGLChar_X_pow n x (d x)
    rw [h1, AddMonoidAlgebra.prod_single]
    simp only [Finset.prod_const_one]
    congr 1
    ext ⟨j⟩
    rw [finsupp_sum_apply_eq, natWeightToGLWeight_apply]
    by_cases hj : j ∈ d.support
    · rw [Finset.sum_eq_single j]
      · simp
      · intro x _ hxj
        have h' : (ULift.up x : ULift.{0} (Fin (n + 1))) ≠ ULift.up j :=
          fun heq => hxj (congrArg ULift.down heq)
        simp [h']
      · intro hnot; exact absurd hj hnot
    · have hzero : d j = 0 := Finsupp.notMem_support_iff.mp hj
      rw [hzero, Nat.cast_zero]
      refine Finset.sum_eq_zero fun x hx => ?_
      have hxj : x ≠ j := fun heq => hj (heq ▸ hx)
      have h' : (ULift.up x : ULift.{0} (Fin (n + 1))) ≠ ULift.up j :=
        fun heq => hxj (congrArg ULift.down heq)
      simp [h']
  rw [hprod, AddMonoidAlgebra.single_mul_single, zero_add, mul_one]

/-- Support expansion of `mvToGLChar n f` as a finite sum of `AddMonoidAlgebra.single` terms. -/
theorem mvToGLChar_eq_sum (n : ℕ) (f : MvPolynomial (Fin (n + 1)) ℤ) :
    mvToGLChar n f =
      ∑ d ∈ f.support, AddMonoidAlgebra.single (natWeightToGLWeight n d) (f.coeff d) := by
  conv_lhs => rw [f.as_sum]
  rw [map_sum]
  exact Finset.sum_congr rfl fun d _ => mvToGLChar_monomial n d (f.coeff d)

private theorem addMonoidAlgebra_coeff_finset_sum {ι : Type*} {n : ℕ} (s : Finset ι)
    (g : ι → AddMonoidAlgebra ℤ (ULift.{0} (Fin (n + 1)) →₀ ℤ))
    (x : ULift.{0} (Fin (n + 1)) →₀ ℤ) :
    (∑ i ∈ s, g i).coeff x = ∑ i ∈ s, (g i).coeff x := by
  have h : (∑ i ∈ s, g i).coeff = ∑ i ∈ s, (g i).coeff :=
    map_sum AddMonoidAlgebra.coeffAddEquiv g s
  rw [h, finsupp_sum_apply_eq]

/-- `mvToGLChar n` preserves coefficients at nonnegative weights `natWeightToGLWeight n d`. -/
@[simp]
theorem mvToGLChar_coeff_natWeight (n : ℕ) (f : MvPolynomial (Fin (n + 1)) ℤ)
    (d : Fin (n + 1) →₀ ℕ) :
    (mvToGLChar n f).coeff (natWeightToGLWeight n d) = f.coeff d := by
  classical
  rw [mvToGLChar_eq_sum, addMonoidAlgebra_coeff_finset_sum]
  have hterm :
      ∑ e ∈ f.support,
          (AddMonoidAlgebra.single (natWeightToGLWeight n e) (f.coeff e)).coeff
            (natWeightToGLWeight n d) =
        ∑ e ∈ f.support, if e = d then f.coeff e else 0 := by
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [AddMonoidAlgebra.coeff_single]
    by_cases hed : e = d
    · subst hed; simp
    · have hne : natWeightToGLWeight n e ≠ natWeightToGLWeight n d :=
        (natWeightToGLWeight_injective n).ne hed
      simp [hed, hne]
  rw [hterm, Finset.sum_ite_eq']
  split_ifs with hd
  · rfl
  · exact (MvPolynomial.notMem_support_iff.mp hd).symm

/-- Every coefficient of `mvToGLChar n f` at a weight with a negative coordinate vanishes. -/
theorem mvToGLChar_coeff_eq_zero_of_exists_neg (n : ℕ) (f : MvPolynomial (Fin (n + 1)) ℤ)
    {ω : ULift.{0} (Fin (n + 1)) →₀ ℤ} (hω : ∃ i : Fin (n + 1), ω (ULift.up i) < 0) :
    (mvToGLChar n f).coeff ω = 0 := by
  classical
  obtain ⟨i, hi⟩ := hω
  rw [mvToGLChar_eq_sum, addMonoidAlgebra_coeff_finset_sum]
  refine Finset.sum_eq_zero fun d _ => ?_
  rw [AddMonoidAlgebra.coeff_single]
  have hne : natWeightToGLWeight n d ≠ ω := by
    intro heq
    have hval : (d i : ℤ) = ω (ULift.up i) := by
      simpa only [natWeightToGLWeight_apply] using congrArg (fun x => x (ULift.up i)) heq
    omega
  simp [hne]

/-- Equivariance of `mvToGLChar n` under variable renaming and the Weyl group action. -/
theorem mvToGLChar_rename_coeff (n : ℕ) (τ : Equiv.Perm (Fin (n + 1)))
    (f : MvPolynomial (Fin (n + 1)) ℤ) (ω : ULift.{0} (Fin (n + 1)) →₀ ℤ) :
    (mvToGLChar n (rename τ f)).coeff (permEquivGLWeylGroup n τ • ω) =
      (mvToGLChar n f).coeff ω := by
  classical
  have hrename_mon : ∀ (d : Fin (n + 1) →₀ ℕ) (c : ℤ),
      mvToGLChar n (rename τ (monomial d c)) =
        AddMonoidAlgebra.single (permEquivGLWeylGroup n τ • natWeightToGLWeight n d) c := by
    intro d c
    rw [rename_monomial, mvToGLChar_monomial]
    congr 1
    ext ⟨j⟩
    rw [natWeightToGLWeight_apply, permEquivGLWeylGroup_smul_apply, natWeightToGLWeight_apply]
    have hmap : Finsupp.mapDomain (⇑τ) d j = d (τ.symm j) := by
      simp [Finsupp.mapDomain_equiv_apply]
    rw [hmap]
  have hsum : mvToGLChar n (rename τ f) =
      ∑ d ∈ f.support,
        AddMonoidAlgebra.single (permEquivGLWeylGroup n τ • natWeightToGLWeight n d)
          (f.coeff d) := by
    conv_lhs => rw [f.as_sum, map_sum, map_sum]
    exact Finset.sum_congr rfl fun d _ => hrename_mon d (f.coeff d)
  rw [hsum, mvToGLChar_eq_sum, addMonoidAlgebra_coeff_finset_sum,
    addMonoidAlgebra_coeff_finset_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single]
  by_cases hed : natWeightToGLWeight n d = ω
  · rw [hed]; simp
  · have hne : permEquivGLWeylGroup n τ • natWeightToGLWeight n d ≠
        permEquivGLWeylGroup n τ • ω :=
      (MulAction.injective (permEquivGLWeylGroup n τ)).ne hed
    simp [hed, hne]

/-- **Weyl-group invariance of Schur polynomial weight multiplicities** (`main.tex:297–303`):
permuting the coordinates of any integral weight `ω` leaves the `ω`-coefficient of
`mvToGLChar n (diagramSchurPoly (n + 1) ℤ μ)` unchanged. -/
theorem mvToGLChar_diagramSchurPoly_coeff_perm_invariant (n : ℕ) (μ : YoungDiagram)
    (τ : Equiv.Perm (Fin (n + 1))) (ω : ULift.{0} (Fin (n + 1)) →₀ ℤ) :
    (mvToGLChar n (diagramSchurPoly (n + 1) ℤ μ)).coeff (permEquivGLWeylGroup n τ • ω) =
      (mvToGLChar n (diagramSchurPoly (n + 1) ℤ μ)).coeff ω := by
  have hsym := mvToGLChar_rename_coeff n τ (diagramSchurPoly (n + 1) ℤ μ) ω
  rwa [rename_diagramSchurPoly μ τ] at hsym

/-! ### Weyl denominator and Weyl numerator identities for `GL_{n+1}` -/

private theorem alternant_staircaseVec_eq_prod_lt (n : ℕ) :
    alternant (Fin (n + 1)) ℤ (staircaseVec (n + 1)) =
      ∏ p ∈ (Finset.univ : Finset (Fin (n + 1) × Fin (n + 1))).filter (fun p => p.1 < p.2),
        ((X p.1 : MvPolynomial (Fin (n + 1)) ℤ) - X p.2) := by
  have hrev_comp : (fun j : Fin (n + 1) => (j : ℕ)) ∘ Fin.revPerm = staircaseVec (n + 1) := by
    funext j
    simp only [Function.comp_apply, Fin.revPerm_apply, Fin.val_rev, staircaseVec_apply]
    omega
  have hEq : alternant (Fin (n + 1)) ℤ (staircaseVec (n + 1)) =
      rename Fin.revPerm (alternant (Fin (n + 1)) ℤ (fun j : Fin (n + 1) => (j : ℕ))) := by
    rw [← hrev_comp, alternant_comp_perm, rename_alternant]
  rw [hEq, alternant_fin_val_eq_vandermonde, map_prod]
  have hinner :
      (∏ i : Fin (n + 1),
          rename Fin.revPerm
            (∏ j ∈ Finset.Ioi i, ((X j : MvPolynomial (Fin (n + 1)) ℤ) - X i))) =
        ∏ p ∈ (Finset.univ : Finset (Fin (n + 1) × Fin (n + 1))).filter (fun p => p.1 < p.2),
          ((X (Fin.rev p.2) : MvPolynomial (Fin (n + 1)) ℤ) - X (Fin.rev p.1)) := by
    have h1 :
        (∏ i : Fin (n + 1),
            rename Fin.revPerm
              (∏ j ∈ Finset.Ioi i, ((X j : MvPolynomial (Fin (n + 1)) ℤ) - X i))) =
          ∏ i : Fin (n + 1), ∏ j ∈ Finset.Ioi i,
            ((X (Fin.rev j) : MvPolynomial (Fin (n + 1)) ℤ) - X (Fin.rev i)) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [map_prod]
      refine Finset.prod_congr rfl fun j _ => ?_
      simp [Fin.revPerm_apply]
    rw [h1, Finset.prod_sigma']
    refine Finset.prod_nbij (fun s => (s.1, s.2)) ?_ ?_ ?_ ?_
    · intro s hs
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Ioi, true_and] at hs
      simp [hs]
    · intro s₁ _ s₂ _ h
      cases s₁; cases s₂
      simp only [Prod.mk.injEq] at h
      cases h.1; cases h.2; rfl
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact ⟨⟨p.1, p.2⟩,
        Finset.mem_coe.mpr (Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_Ioi.mpr hp⟩), rfl⟩
    · intro s _; rfl
  rw [hinner]
  refine Finset.prod_nbij (fun p => (Fin.rev p.2, Fin.rev p.1)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact Fin.rev_lt_rev.mpr hp
  · intro p₁ _ p₂ _ h
    simp only [Prod.mk.injEq, Fin.rev_inj] at h
    exact Prod.ext h.2 h.1
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact ⟨(Fin.rev p.2, Fin.rev p.1),
      Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.rev_lt_rev.mpr hp⟩),
      Prod.ext (Fin.rev_rev _) (Fin.rev_rev _)⟩
  · intro p _; rfl

/-- **Weyl denominator identity in the `GL_{n + 1}` character algebra**:
the Vandermonde alternant `alternant (staircaseVec (n + 1))` maps under `mvToGLChar n` to
`e^ρ · Δ`, where `ρ = diagonalStaircase n` and `Δ = weylDenominator`. -/
theorem mvToGLChar_alternant_staircase (n : ℕ) :
    mvToGLChar n (alternant (Fin (n + 1)) ℤ (staircaseVec (n + 1))) =
      AddMonoidAlgebra.single (diagonalStaircase.{0} n) (1 : ℤ) *
        weylDenominator (diagonalRootDatum.{0} (n + 1)) (diagonalRootBase.{0} n) := by
  let S : Finset (Fin (n + 1) × Fin (n + 1)) :=
    (Finset.univ : Finset (Fin (n + 1) × Fin (n + 1))).filter (fun p => p.1 < p.2)
  rw [alternant_staircaseVec_eq_prod_lt, map_prod]
  have hfactor : ∀ p ∈ S,
      mvToGLChar n ((X p.1 : MvPolynomial (Fin (n + 1)) ℤ) - X p.2) =
        AddMonoidAlgebra.single (Finsupp.single (ULift.up p.1) (1 : ℤ)) (1 : ℤ) *
          (1 - AddMonoidAlgebra.single
            (Finsupp.single (ULift.up p.2) (1 : ℤ) -
              Finsupp.single (ULift.up p.1) (1 : ℤ)) (1 : ℤ)) := by
    intro p _
    rw [map_sub, mvToGLChar_X, mvToGLChar_X, mul_sub, mul_one,
      AddMonoidAlgebra.single_mul_single, one_mul, add_sub_cancel]
  rw [Finset.prod_congr rfl hfactor, Finset.prod_mul_distrib]
  congr 1
  · rw [AddMonoidAlgebra.prod_single]
    simp only [Finset.prod_const_one]
    congr 1
    ext ⟨a⟩
    rw [finsupp_sum_apply_eq, diagonalStaircase_apply]
    have hsum_eq :
        ∑ p ∈ S, (Finsupp.single (ULift.up p.1) (1 : ℤ)) (ULift.up a) =
          ((S.filter (fun p => p.1 = a)).card : ℤ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hpa : p.1 = a
      · subst hpa; simp
      · simp [hpa]
    rw [hsum_eq]
    have hcard : (S.filter (fun p => p.1 = a)).card = n - (a : ℕ) := by
      have hbij : (S.filter (fun p => p.1 = a)).card = (Finset.Ioi a).card := by
        refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
        · intro p hp
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          simp [← hp.2, hp.1]
        · intro p₁ hp₁ p₂ hp₂ h2
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
          exact Prod.ext (hp₁.2.trans hp₂.2.symm) h2
        · intro j hj
          simp only [Finset.mem_Ioi] at hj
          exact ⟨(a, j), by simp [S, hj], rfl⟩
      rw [hbij, Fin.card_Ioi]
      omega
    have ha : (a : ℕ) ≤ n := Nat.lt_succ_iff.mp a.isLt
    rw [hcard, Nat.cast_sub ha]
  · rw [weylDenominator_def]
    refine Finset.prod_bij
      (fun p hp =>
        (⟨(ULift.up p.1, ULift.up p.2), by
          have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
          exact fun heq => (ne_of_lt hlt) (congrArg ULift.down heq)⟩ :
          DiagonalRootIndex.{0} (n + 1))) ?_ ?_ ?_ ?_
    · intro p hp
      have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      rw [mem_posRootsFinset, mem_posRoots, diagonalRootBase_isPos_iff]
      exact hlt
    · intro p₁ _ p₂ _ h
      have h1 : p₁.1 = p₂.1 := congrArg (fun q : DiagonalRootIndex.{0} (n + 1) => q.1.1.down) h
      have h2 : p₁.2 = p₂.2 := congrArg (fun q : DiagonalRootIndex.{0} (n + 1) => q.1.2.down) h
      exact Prod.ext h1 h2
    · intro q hq
      rw [mem_posRootsFinset, mem_posRoots, diagonalRootBase_isPos_iff] at hq
      refine ⟨(q.1.1.down, q.1.2.down), ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩
      · rcases q with ⟨⟨⟨i⟩, ⟨j⟩⟩, hij⟩
        rfl
    · intro p _
      congr 2
      ext ⟨a⟩
      rw [Finsupp.neg_apply, diagonalRootDatum_root, diagonalRoot_apply, Finsupp.sub_apply]
      by_cases h1 : a = p.1 <;> by_cases h2 : a = p.2 <;>
        simp [Finsupp.single_apply, h1, h2, eq_comm]

/-- **Weyl numerator identity in the `GL_{n + 1}` character algebra**:
the alternant of the beta-numbers of `μ` maps under `mvToGLChar n` to `e^ρ` times the signed
Weyl-orbit sum `∑_{σ ∈ S_{n+1}} (-1)^σ e^{σ(μ + ρ) - ρ}`. -/
theorem mvToGLChar_alternant_betaNumber (n : ℕ) (μ : YoungDiagram) :
    mvToGLChar n (alternant (Fin (n + 1)) ℤ (fun j => μ.betaNumber (n + 1) j)) =
      AddMonoidAlgebra.single (diagonalStaircase.{0} n) (1 : ℤ) *
        ∑ σ : Equiv.Perm (Fin (n + 1)),
          AddMonoidAlgebra.single
            (permEquivGLWeylGroup n σ • (diagramWeight n μ + diagonalStaircase.{0} n) -
              diagonalStaircase.{0} n)
            (Equiv.Perm.sign σ : ℤ) := by
  rw [alternant_eq_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [AddMonoidAlgebra.single_mul_single, one_mul, add_sub_cancel]
  have hsmul :
      mvToGLChar n
          (Equiv.Perm.sign σ •
            ∏ j : Fin (n + 1),
              (X (σ j) : MvPolynomial (Fin (n + 1)) ℤ) ^ μ.betaNumber (n + 1) j) =
        (Equiv.Perm.sign σ : ℤ) •
          mvToGLChar n
            (∏ j : Fin (n + 1),
              (X (σ j) : MvPolynomial (Fin (n + 1)) ℤ) ^ μ.betaNumber (n + 1) j) := by
    rw [Units.smul_def, map_zsmul]
  rw [hsmul, map_prod]
  have hprod :
      ∏ j : Fin (n + 1),
          mvToGLChar n
            ((X (σ j) : MvPolynomial (Fin (n + 1)) ℤ) ^ μ.betaNumber (n + 1) j) =
        AddMonoidAlgebra.single
          (permEquivGLWeylGroup n σ • (diagramWeight n μ + diagonalStaircase.{0} n))
          (1 : ℤ) := by
    have h1 :
        ∏ j : Fin (n + 1),
            mvToGLChar n
              ((X (σ j) : MvPolynomial (Fin (n + 1)) ℤ) ^ μ.betaNumber (n + 1) j) =
          ∏ j : Fin (n + 1),
            AddMonoidAlgebra.single
              (Finsupp.single (ULift.up (σ j)) (μ.betaNumber (n + 1) j : ℤ)) (1 : ℤ) :=
      Finset.prod_congr rfl fun j _ => mvToGLChar_X_pow n (σ j) (μ.betaNumber (n + 1) j)
    rw [h1, AddMonoidAlgebra.prod_single]
    simp only [Finset.prod_const_one]
    congr 1
    ext ⟨i⟩
    rw [finsupp_sum_apply_eq, permEquivGLWeylGroup_smul_apply,
      diagramWeight_add_diagonalStaircase_apply]
    rw [Finset.sum_eq_single (σ.symm i)]
    · simp
    · intro j _ hj
      have hne : (ULift.up (σ j) : ULift.{0} (Fin (n + 1))) ≠ ULift.up i := by
        intro heq
        apply hj
        have hσ : σ j = i := congrArg ULift.down heq
        exact (Equiv.eq_symm_apply σ).mpr hσ
      simp [hne]
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  rw [hprod, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]

/-- **Weyl character formula for `diagramSchurPoly` in the `GL_{n + 1}` character algebra**:
multiplying `mvToGLChar n (diagramSchurPoly (n + 1) ℤ μ)` by the `GL_{n + 1}` Weyl denominator
yields the signed Weyl-orbit sum `∑_{σ ∈ S_{n+1}} (-1)^σ e^{σ(μ + ρ) - ρ}`. -/
theorem mvToGLChar_diagramSchurPoly_mul_weylDenominator (n : ℕ) (μ : YoungDiagram)
    (hμ : μ.colLen 0 ≤ n + 1) :
    mvToGLChar n (diagramSchurPoly (n + 1) ℤ μ) *
        weylDenominator (diagonalRootDatum.{0} (n + 1)) (diagonalRootBase.{0} n) =
      ∑ σ : Equiv.Perm (Fin (n + 1)),
        AddMonoidAlgebra.single
          (permEquivGLWeylGroup n σ • (diagramWeight n μ + diagonalStaircase.{0} n) -
            diagonalStaircase.{0} n)
          (Equiv.Perm.sign σ : ℤ) := by
  have hbi :
      mvToGLChar n
          (diagramSchurPoly (n + 1) ℤ μ *
            alternant (Fin (n + 1)) ℤ (staircaseVec (n + 1))) =
        mvToGLChar n
          (alternant (Fin (n + 1)) ℤ (fun j => μ.betaNumber (n + 1) j)) := by
    congr 1
    simpa only [staircaseVec_def] using
      diagramSchurPoly_mul_alternant (R := ℤ) (n + 1) μ hμ
  rw [map_mul, mvToGLChar_alternant_staircase, mvToGLChar_alternant_betaNumber] at hbi
  have hcomm :
      mvToGLChar n (diagramSchurPoly (n + 1) ℤ μ) *
          (AddMonoidAlgebra.single (diagonalStaircase.{0} n) (1 : ℤ) *
            weylDenominator (diagonalRootDatum.{0} (n + 1)) (diagonalRootBase.{0} n)) =
        AddMonoidAlgebra.single (diagonalStaircase.{0} n) (1 : ℤ) *
          (mvToGLChar n (diagramSchurPoly (n + 1) ℤ μ) *
            weylDenominator (diagonalRootDatum.{0} (n + 1)) (diagonalRootBase.{0} n)) := by
    ring
  rw [hcomm] at hbi
  have hcancel :=
    congrArg (AddMonoidAlgebra.single (-diagonalStaircase.{0} n) (1 : ℤ) * ·) hbi
  simpa only [← mul_assoc, AddMonoidAlgebra.single_mul_single, neg_add_cancel, one_mul,
    ← AddMonoidAlgebra.one_def] using hcancel

/-! ### Kostant weight multiplicity formula for Schur polynomials and Kostka numbers -/

private noncomputable def glKostantPairing (n : ℕ) (ω : ULift.{0} (Fin (n + 1)) →₀ ℤ) :
    AddMonoidAlgebra ℤ (ULift.{0} (Fin (n + 1)) →₀ ℤ) →+ ℤ :=
  (Finsupp.linearCombination ℤ fun x => (glKostantPartition n (x - ω) : ℤ)).toAddMonoidHom.comp
    AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom

private theorem glKostantPairing_apply (n : ℕ) (ω : ULift.{0} (Fin (n + 1)) →₀ ℤ)
    (g : AddMonoidAlgebra ℤ (ULift.{0} (Fin (n + 1)) →₀ ℤ)) :
    glKostantPairing n ω g =
      g.coeff.sum fun x c => c * (glKostantPartition n (x - ω) : ℤ) := by
  simp [glKostantPairing, Finsupp.linearCombination_apply]

private theorem glKostantPairing_single (n : ℕ) (ω x : ULift.{0} (Fin (n + 1)) →₀ ℤ) (c : ℤ) :
    glKostantPairing n ω (AddMonoidAlgebra.single x c) =
      c * (glKostantPartition n (x - ω) : ℤ) := by
  simp [glKostantPairing, AddMonoidAlgebra.coeff_single]

/-- **Kostant weight multiplicity formula for Schur polynomials** (`main.tex:211, 295`):
for any Young diagram `μ` with at most `n + 1` rows and any integral weight `ω` (including
unordered or partially negative weights), the `ω`-coefficient of `mvToGLChar n (S_μ)` equals the
signed sum of `GL_{n + 1}` Kostant partition values over `S_{n + 1}`. -/
theorem mvToGLChar_diagramSchurPoly_coeff_eq_kostant (n : ℕ) (μ : YoungDiagram)
    (hμ : μ.colLen 0 ≤ n + 1) (ω : ULift.{0} (Fin (n + 1)) →₀ ℤ) :
    (mvToGLChar n (diagramSchurPoly (n + 1) ℤ μ)).coeff ω =
      ∑ σ : Equiv.Perm (Fin (n + 1)),
        (Equiv.Perm.sign σ : ℤ) *
          (glKostantPartition n
            (permEquivGLWeylGroup n σ • (diagramWeight n μ + diagonalStaircase.{0} n) -
              (ω + diagonalStaircase.{0} n)) : ℤ) := by
  rw [← sum_coeff_mul_glWeylDenominator_mul_kostantPartition n
      (mvToGLChar n (diagramSchurPoly (n + 1) ℤ μ)) ω,
    ← glKostantPairing_apply,
    mvToGLChar_diagramSchurPoly_mul_weylDenominator n μ hμ,
    map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [glKostantPairing_single]
  have hsub :
      permEquivGLWeylGroup n σ • (diagramWeight n μ + diagonalStaircase.{0} n) -
          diagonalStaircase.{0} n - ω =
        permEquivGLWeylGroup n σ • (diagramWeight n μ + diagonalStaircase.{0} n) -
          (ω + diagonalStaircase.{0} n) := by
    abel
  rw [hsub]

/-- **Kostka numbers as a signed sum of Kostant partition values** (`main.tex:211, 295`):
for partitions `lam, mu` of `m` with at most `n + 1` parts,
`K_{λ μ} = ∑_{σ ∈ S_{n + 1}} (-1)^σ 𝔓(σ(λ + ρ) - (μ + ρ))`. -/
theorem kostkaNumber_eq_signed_sum_kostantPartition (n : ℕ) {m : ℕ}
    (lam mu : m.Partition)
    (hlam : (ofPartition lam).colLen 0 ≤ n + 1)
    (hmu : (ofPartition mu).colLen 0 ≤ n + 1) :
    (kostkaNumber lam mu : ℤ) =
      ∑ σ : Equiv.Perm (Fin (n + 1)),
        (Equiv.Perm.sign σ : ℤ) *
          (glKostantPartition n
            (permEquivGLWeylGroup n σ •
                (diagramWeight n (ofPartition lam) + diagonalStaircase.{0} n) -
              (diagramWeight n (ofPartition mu) + diagonalStaircase.{0} n)) : ℤ) := by
  have hcoeff :
      (mvToGLChar n (diagramSchurPoly (n + 1) ℤ (ofPartition lam))).coeff
          (diagramWeight n (ofPartition mu)) =
        (kostkaNumber lam mu : ℤ) := by
    rw [← natWeightToGLWeight_rowLenWeight n (ofPartition mu), mvToGLChar_coeff_natWeight,
      coeff_diagramSchurPoly_ofPartition (R := ℤ) (N := n + 1) lam mu hmu]
  rw [← hcoeff]
  exact mvToGLChar_diagramSchurPoly_coeff_eq_kostant n (ofPartition lam) hlam
    (diagramWeight n (ofPartition mu))

/-- Unordered-weight version of the Kostka–Kostant formula (`main.tex:295–297`):
for any Young diagram `μ` with at most `n + 1` rows and any nonnegative content tuple
`d : Fin (n + 1) →₀ ℕ`, the diagram Kostka number equals the signed Kostant sum at
`natWeightToGLWeight n d`. -/
theorem diagramKostkaNumber_eq_signed_sum_kostantPartition (n : ℕ) (μ : YoungDiagram)
    (hμ : μ.colLen 0 ≤ n + 1) (d : Fin (n + 1) →₀ ℕ) :
    (diagramKostkaNumber μ (Finsupp.mapDomain Fin.val d) : ℤ) =
      ∑ σ : Equiv.Perm (Fin (n + 1)),
        (Equiv.Perm.sign σ : ℤ) *
          (glKostantPartition n
            (permEquivGLWeylGroup n σ • (diagramWeight n μ + diagonalStaircase.{0} n) -
              (natWeightToGLWeight n d + diagonalStaircase.{0} n)) : ℤ) := by
  rw [← coeff_diagramSchurPoly (R := ℤ), ← mvToGLChar_coeff_natWeight]
  exact mvToGLChar_diagramSchurPoly_coeff_eq_kostant n μ hμ (natWeightToGLWeight n d)

end Papers.arxiv_2211_10669
