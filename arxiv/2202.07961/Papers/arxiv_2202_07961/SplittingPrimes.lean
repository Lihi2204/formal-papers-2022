module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikhil Balaji, Klara Nosan, Mahsa
   Shirmohammadi, James Worrell, "Identity Testing for Radical Expressions", arXiv:2202.07961,
   https://arxiv.org/abs/2202.07961. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.SplittingField.IsSplittingField
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.RingHoms
public import Papers.arxiv_2202_07961.Defs

import Mathlib.Data.ZMod.QuotientRing
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import TauCeti.FieldTheory.Normal.Embeddings
import TauCeti.NumberTheory.NumberField.AutomorphismAction
import TauCeti.NumberTheory.NumberField.SplitsCompletely.Basic
import TauCeti.NumberTheory.Padics.RingHoms

/-!
# Hensel's Lemma, Radical Splitting Fields, and Completely Split Primes (`arXiv:2202.07961`)

This module formalizes the splitting-field structure and completely-split-prime criteria of
Section 3 and Appendix B.4 of N. Balaji, K. Nosan, M. Shirmohammadi, and J. Worrell, *"Identity
Testing for Radical Expressions"* (`arXiv:2202.07961`):

- `hensels_lemma_int` (`lem:hensel`): lifting simple roots of integer polynomials from `ZMod p` to
  `ℤ_[p]`.
- `radicalSplittingField_isSplittingField`, `radicalSplittingField_numberField`,
  `radicalSplittingField_isGalois`, `finrank_realRadicalField_le`,
  `finrank_radicalSplittingField_le`: Galois and degree properties of the radical splitting field
  `K = ℚ(a₁^(1/d₁), ..., a_k^(1/d_k), ζ_d)`.
- `splitsCompletely_of_family_splits_nodup`, `splitsCompletely_of_splits_nodup_mod`
  (`prop:split_primes_qp`), and `splitsCompletely_radicalSplittingField_of_roots`: complete
  splitting of rational primes from distinct linear factors modulo `p`.
- Concrete examples `example_sqrt5_mod11_and_mod5` (`conp.tex`) and `example_sqrt2_zeta8_mod17`
  (`ex:generalisation`).

All declarations live in `namespace Papers.arxiv_2202_07961` under standard Lean axioms.
-/

public section

open Polynomial NumberField
open scoped IntermediateField NumberField Pointwise

namespace Papers.arxiv_2202_07961

/-! ### 1. Hensel's Lemma (`lem:hensel`) -/

/-- **Hensel's lemma (`lem:hensel`, `app_preliminaries.tex`)**: if `f ∈ ℤ[X]` has a simple root
`a ∈ 𝔽_p` (`f(a) = 0` and `f'(a) ≠ 0`), then `a` lifts to a root `x ∈ ℤ_[p]` of `f` with
`x ≡ a (mod p)`. -/
theorem hensels_lemma_int {p : ℕ} [Fact p.Prime] (f : Polynomial ℤ) {a : ZMod p}
    (hroot : Polynomial.aeval a f = 0) (hderiv : Polynomial.aeval a f.derivative ≠ 0) :
    ∃ x : ℤ_[p], Polynomial.aeval x f = 0 ∧ PadicInt.toZMod x = a := by
  let a₀ : ℤ_[p] := (a.val : ℤ_[p])
  have ha₀_mod : PadicInt.toZMod a₀ = a := by
    simp [a₀]
  have hmap : ∀ g : Polynomial ℤ,
      PadicInt.toZMod (Polynomial.aeval a₀ g) = Polynomial.aeval a g := by
    intro g
    rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂]
    have hcomp : PadicInt.toZMod.comp (algebraMap ℤ ℤ_[p]) = algebraMap ℤ (ZMod p) :=
      RingHom.ext_int _ _
    rw [hcomp, ha₀_mod]
  have hf_mod : PadicInt.toZMod (Polynomial.aeval a₀ f) = 0 := by
    rw [hmap f, hroot]
  have hf'_mod : PadicInt.toZMod (Polynomial.aeval a₀ f.derivative) ≠ 0 := by
    rw [hmap f.derivative]
    exact hderiv
  have hf_lt : ‖Polynomial.aeval a₀ f‖ < 1 := by
    rw [PadicInt.norm_lt_one_iff_dvd]
    exact (PadicInt.toZMod_eq_zero_iff_dvd _).mp hf_mod
  have hf'_eq : ‖Polynomial.aeval a₀ f.derivative‖ = 1 := by
    apply le_antisymm (PadicInt.norm_le_one _)
    by_contra hlt
    push Not at hlt
    rw [PadicInt.norm_lt_one_iff_dvd] at hlt
    exact hf'_mod ((PadicInt.toZMod_eq_zero_iff_dvd _).mpr hlt)
  have hnorm : ‖Polynomial.aeval a₀ f‖ < ‖Polynomial.aeval a₀ f.derivative‖ ^ 2 := by
    rw [hf'_eq, one_pow]
    exact hf_lt
  obtain ⟨z, hz_root, hz_dist, -, -⟩ := hensels_lemma hnorm
  have hz_lt : ‖z - a₀‖ < 1 := by simpa [hf'_eq] using hz_dist
  have hdvd : (p : ℤ_[p]) ∣ z - a₀ := (PadicInt.norm_lt_one_iff_dvd (z - a₀)).mp hz_lt
  have hsub0 : PadicInt.toZMod (z - a₀) = 0 := (PadicInt.toZMod_eq_zero_iff_dvd _).mpr hdvd
  rw [map_sub, sub_eq_zero] at hsub0
  exact ⟨z, hz_root, hsub0.trans ha₀_mod⟩

/-! ### 2. Splitting field structure of `radicalSplittingField` -/

/-- `radicalComplex (d i) (a i)` lies in `radicalSplittingField d a`. -/
theorem radicalComplex_mem_radicalSplittingField {k : ℕ} (d a : Fin k → ℕ) (i : Fin k) :
    radicalComplex (d i) (a i) ∈ radicalSplittingField d a :=
  IntermediateField.subset_adjoin ℚ _ (Or.inl ⟨i, rfl⟩)

/-- `primitiveRootOfUnityC (radicalLcm d)` lies in `radicalSplittingField d a`. -/
theorem primitiveRootOfUnityC_mem_radicalSplittingField {k : ℕ} (d a : Fin k → ℕ) :
    primitiveRootOfUnityC (radicalLcm d) ∈ radicalSplittingField d a :=
  IntermediateField.subset_adjoin ℚ _ (Or.inr rfl)

/-- The `i`-th real radical generator `a_i^(1/d_i)` as an element of `radicalSplittingField d a`. -/
@[expose] noncomputable def radicalGen {k : ℕ} (d a : Fin k → ℕ) (i : Fin k) :
    radicalSplittingField d a :=
  ⟨radicalComplex (d i) (a i), radicalComplex_mem_radicalSplittingField d a i⟩

/-- The primitive `d`-th root of unity `ζ_d` as an element of `radicalSplittingField d a`. -/
@[expose] noncomputable def zetaGen {k : ℕ} (d a : Fin k → ℕ) : radicalSplittingField d a :=
  ⟨primitiveRootOfUnityC (radicalLcm d), primitiveRootOfUnityC_mem_radicalSplittingField d a⟩

/-- `(radicalGen d a i) ^ d i = a i` in `radicalSplittingField d a` when `d i > 0`. -/
theorem radicalGen_pow {k : ℕ} {d a : Fin k → ℕ} {i : Fin k} (hd : 0 < d i) :
    (radicalGen d a i) ^ d i = (a i : radicalSplittingField d a) := by
  ext
  change (radicalComplex (d i) (a i)) ^ d i = (a i : ℂ)
  exact radicalComplex_pow hd (a i)

/-- `zetaGen d a` is a primitive `radicalLcm d`-th root of unity in `radicalSplittingField d a`. -/
theorem isPrimitiveRoot_zetaGen {k : ℕ} {d a : Fin k → ℕ} (hd : ∀ i, 0 < d i) :
    IsPrimitiveRoot (zetaGen d a) (radicalLcm d) := by
  have hprim := isPrimitiveRoot_primitiveRootOfUnityC (radicalLcm_pos hd).ne'
  exact hprim.of_map_of_injective (algebraMap (radicalSplittingField d a) ℂ).injective

/-- `radicalGen d a i` is integral over `ℤ` whenever `d i > 0`. -/
theorem isIntegral_radicalGen {k : ℕ} {d a : Fin k → ℕ} {i : Fin k} (hd : 0 < d i) :
    IsIntegral ℤ (radicalGen d a i) := by
  refine ⟨Polynomial.X ^ d i - Polynomial.C (a i : ℤ),
    Polynomial.monic_X_pow_sub_C _ hd.ne', ?_⟩
  simp [radicalGen_pow hd]

/-- `zetaGen d a` is integral over `ℤ` whenever all exponents are positive. -/
theorem isIntegral_zetaGen {k : ℕ} {d a : Fin k → ℕ} (hd : ∀ i, 0 < d i) :
    IsIntegral ℤ (zetaGen d a) := by
  refine ⟨Polynomial.X ^ radicalLcm d - 1,
    Polynomial.monic_X_pow_sub_C _ (radicalLcm_pos hd).ne', ?_⟩
  simp [(isPrimitiveRoot_zetaGen hd).pow_eq_one]

/-- Over a field, if `ζ` is a primitive `n`-th root of unity (`n > 0`) and `r ^ n = c`, then
`X ^ n - C c` splits into linear factors `∏ j : Fin n, (X - C (r * ζ ^ j.val))`. -/
theorem X_pow_sub_C_eq_prod_of_isPrimitiveRoot {F : Type*} [Field F] {n : ℕ} (hn : 0 < n)
    {ζ r c : F} (hζ : IsPrimitiveRoot ζ n) (hr : r ^ n = c) :
    Polynomial.X ^ n - Polynomial.C c =
      ∏ j : Fin n, (Polynomial.X - Polynomial.C (r * ζ ^ j.val)) := by
  by_cases hr0 : r = 0
  · subst hr0
    have hc0 : c = 0 := by rw [← hr, zero_pow hn.ne']
    subst hc0
    simp
  · have hmonL : (Polynomial.X ^ n - Polynomial.C c).Monic :=
      Polynomial.monic_X_pow_sub_C c hn.ne'
    have hmonR : (∏ j : Fin n, (Polynomial.X - Polynomial.C (r * ζ ^ j.val))).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C _
    have hdegL : (Polynomial.X ^ n - Polynomial.C c).natDegree = n :=
      Polynomial.natDegree_X_pow_sub_C c
    have hdegR : (∏ j : Fin n, (Polynomial.X - Polynomial.C (r * ζ ^ j.val))).natDegree = n := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C _]
      simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_one]
    have hinj : Function.Injective (fun j : Fin n => r * ζ ^ j.val) := by
      intro i j hij
      have hpow : ζ ^ i.val = ζ ^ j.val := mul_left_cancel₀ hr0 hij
      exact Fin.ext (hζ.injOn_pow (Finset.mem_coe.mpr (Finset.mem_range.mpr i.isLt))
        (Finset.mem_coe.mpr (Finset.mem_range.mpr j.isLt)) hpow)
    have hdvd : (∏ j : Fin n, (Polynomial.X - Polynomial.C (r * ζ ^ j.val))) ∣
        (Polynomial.X ^ n - Polynomial.C c) := by
      refine Finset.prod_dvd_of_coprime ?_ ?_
      · intro i _ j _ hij
        exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
          (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (hinj.ne hij)))
      · intro j _
        rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
          Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, mul_pow, ← pow_mul,
          mul_comm j.val n, pow_mul, hζ.pow_eq_one, one_pow, mul_one, hr, sub_self]
    rcases hdvd with ⟨q, hq⟩
    have hq_ne : q ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hq
      exact hmonL.ne_zero hq
    have hq_deg : q.natDegree = 0 := by
      have := congrArg Polynomial.natDegree hq
      rw [hdegL, Polynomial.natDegree_mul hmonR.ne_zero hq_ne, hdegR] at this
      omega
    have hq_mon : q.Monic := by
      have := congrArg Polynomial.leadingCoeff hq
      rw [hmonL.leadingCoeff, Polynomial.leadingCoeff_mul, hmonR.leadingCoeff, one_mul] at this
      exact this.symm
    have hq1 : q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hq_mon hq_deg
    rw [hq, hq1, mul_one]

/-- `radicalSplittingField d a` is a splitting field of `(X ^ d - 1) * ∏ i, (X ^ d_i - a_i)` over
`ℚ`, where `d = lcm(d₁, ..., d_k)`. -/
theorem radicalSplittingField_isSplittingField {k : ℕ} {d a : Fin k → ℕ} (hd : ∀ i, 0 < d i) :
    ((Polynomial.X ^ radicalLcm d - 1) * radicalProdPoly d a).IsSplittingField ℚ
      (radicalSplittingField d a) := by
  let K := radicalSplittingField d a
  let D := radicalLcm d
  have hD : 0 < D := radicalLcm_pos hd
  have hζ : IsPrimitiveRoot (zetaGen d a) D := isPrimitiveRoot_zetaGen hd
  have hsplit_cyc :
      ((Polynomial.X ^ D - 1 : Polynomial ℚ).map (algebraMap ℚ K)).Splits := by
    have heq : (Polynomial.X ^ D - 1 : Polynomial ℚ).map (algebraMap ℚ K) =
        ∏ j : Fin D, (Polynomial.X - Polynomial.C (1 * (zetaGen d a) ^ j.val)) := by
      have h1 := X_pow_sub_C_eq_prod_of_isPrimitiveRoot hD hζ (one_pow D)
      simpa using h1
    rw [heq]
    exact Polynomial.Splits.prod fun j _ => Polynomial.Splits.X_sub_C _
  have hsplit_rad : ∀ i : Fin k,
      ((Polynomial.X ^ d i - Polynomial.C (a i : ℚ)).map (algebraMap ℚ K)).Splits := by
    intro i
    have hdvd : d i ∣ D := dvd_radicalLcm d i
    rcases hdvd with ⟨q, hq⟩
    have hq0 : q ≠ 0 := by intro h0; rw [h0, mul_zero] at hq; exact hD.ne' hq
    have hq_mul : q * d i = D := by rw [mul_comm, ← hq]
    have hζi : IsPrimitiveRoot ((zetaGen d a) ^ q) (d i) := by
      have h1 := hζ.pow_of_dvd hq0 (dvd_of_mul_right_eq (d i) hq_mul)
      have hdiv : D / q = d i := by
        rw [← hq_mul, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hq0)]
      rwa [hdiv] at h1
    have heq : (Polynomial.X ^ d i - Polynomial.C (a i : ℚ)).map (algebraMap ℚ K) =
        ∏ j : Fin (d i),
          (Polynomial.X - Polynomial.C (radicalGen d a i * ((zetaGen d a) ^ q) ^ j.val)) := by
      have h1 := X_pow_sub_C_eq_prod_of_isPrimitiveRoot (hd i) hζi (radicalGen_pow (hd i))
      simpa using h1
    rw [heq]
    exact Polynomial.Splits.prod fun j _ => Polynomial.Splits.X_sub_C _
  have hsplit_all :
      (((Polynomial.X ^ D - 1) * radicalProdPoly d a).map (algebraMap ℚ K)).Splits := by
    rw [Polynomial.map_mul]
    refine hsplit_cyc.mul ?_
    change ((∏ i : Fin k, (Polynomial.X ^ d i - Polynomial.C (a i : ℚ))).map
      (algebraMap ℚ K)).Splits
    rw [Polynomial.map_prod]
    exact Polynomial.Splits.prod fun i _ => hsplit_rad i
  refine ⟨hsplit_all, ?_⟩
  rw [eq_top_iff]
  intro x _
  have hne_all : ((Polynomial.X ^ D - 1) * radicalProdPoly d a : Polynomial ℚ) ≠ 0 := by
    have hne1 : (Polynomial.X ^ D - 1 : Polynomial ℚ) ≠ 0 :=
      (Polynomial.monic_X_pow_sub_C 1 hD.ne').ne_zero
    have hne2 : radicalProdPoly d a ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => (Polynomial.monic_X_pow_sub_C _ (hd i).ne').ne_zero
    exact mul_ne_zero hne1 hne2
  have hsub : Algebra.adjoin ℚ
      (Set.range (fun i : Fin k => radicalGen d a i) ∪ {zetaGen d a}) ≤
      Algebra.adjoin ℚ (((Polynomial.X ^ D - 1) * radicalProdPoly d a).rootSet K) := by
    refine Algebra.adjoin_le ?_
    rintro y (⟨i, rfl⟩ | rfl)
    · refine Algebra.subset_adjoin ?_
      rw [Polynomial.mem_rootSet_of_ne hne_all, Polynomial.aeval_mul]
      have hprod0 : Polynomial.aeval (radicalGen d a i) (radicalProdPoly d a) = 0 := by
        change Polynomial.aeval (radicalGen d a i)
          (∏ j : Fin k, (Polynomial.X ^ d j - Polynomial.C (a j : ℚ))) = 0
        rw [map_prod]
        refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
        simp [radicalGen_pow (hd i)]
      rw [hprod0, mul_zero]
    · refine Algebra.subset_adjoin ?_
      rw [Polynomial.mem_rootSet_of_ne hne_all, Polynomial.aeval_mul]
      simp [hζ.pow_eq_one]
  have htop : Algebra.adjoin ℚ
      (Set.range (fun i : Fin k => radicalGen d a i) ∪ {zetaGen d a}) = ⊤ := by
    have hint : IntermediateField.adjoin ℚ
        (Set.range (fun i : Fin k => radicalGen d a i) ∪ {zetaGen d a}) = ⊤ := by
      have hmap : IntermediateField.map (IntermediateField.val K)
          (IntermediateField.adjoin ℚ
            (Set.range (fun i : Fin k => radicalGen d a i) ∪ {zetaGen d a})) = K := by
        rw [IntermediateField.adjoin_map]
        change IntermediateField.adjoin ℚ _ = IntermediateField.adjoin ℚ _
        congr 1
        ext z
        simp [radicalGen, zetaGen]
      ext z
      constructor
      · intro _; trivial
      · intro _
        have hz : (z : ℂ) ∈ IntermediateField.map (IntermediateField.val K)
            (IntermediateField.adjoin ℚ
              (Set.range (fun i : Fin k => radicalGen d a i) ∪ {zetaGen d a})) := by
          rw [hmap]; exact z.2
        rcases hz with ⟨w, hw, hwk⟩
        have hzw : w = z := Subtype.ext hwk
        rwa [← hzw]
    have halg : ∀ y ∈ Set.range (fun i : Fin k => radicalGen d a i) ∪ {zetaGen d a},
        IsAlgebraic ℚ y := by
      rintro y (⟨i, rfl⟩ | rfl)
      · exact (isIntegral_radicalGen (hd i)).tower_top.isAlgebraic
      · exact (isIntegral_zetaGen hd).tower_top.isAlgebraic
    have hsub_eq := IntermediateField.adjoin_toSubalgebra_of_isAlgebraic halg
    rw [eq_top_iff]
    intro z _
    have hz : z ∈ (IntermediateField.adjoin ℚ
        (Set.range (fun i : Fin k => radicalGen d a i) ∪ {zetaGen d a})).toSubalgebra := by
      rw [hint]; trivial
    rwa [hsub_eq] at hz
  exact hsub (by rw [htop]; trivial)

/-- `radicalSplittingField d a` is finite-dimensional over `ℚ`. -/
theorem radicalSplittingField_finiteDimensional {k : ℕ} {d a : Fin k → ℕ}
    (hd : ∀ i, 0 < d i) : FiniteDimensional ℚ (radicalSplittingField d a) := by
  have := radicalSplittingField_isSplittingField (a := a) hd
  exact Polynomial.IsSplittingField.finiteDimensional
    (radicalSplittingField d a) ((Polynomial.X ^ radicalLcm d - 1) * radicalProdPoly d a)

/-- `radicalSplittingField d a` is a `NumberField`. -/
theorem radicalSplittingField_numberField {k : ℕ} {d a : Fin k → ℕ} (hd : ∀ i, 0 < d i) :
    NumberField (radicalSplittingField d a) := by
  have := radicalSplittingField_finiteDimensional (a := a) hd
  exact { to_charZero := inferInstance, to_finiteDimensional := inferInstance }

/-- `radicalSplittingField d a` is Galois over `ℚ`. -/
theorem radicalSplittingField_isGalois {k : ℕ} {d a : Fin k → ℕ} (hd : ∀ i, 0 < d i) :
    IsGalois ℚ (radicalSplittingField d a) := by
  have := radicalSplittingField_isSplittingField (a := a) hd
  have : Normal ℚ (radicalSplittingField d a) :=
    Normal.of_isSplittingField ((Polynomial.X ^ radicalLcm d - 1) * radicalProdPoly d a)
  exact ⟨⟩

/-- Degree bound for adjoining a single root of `X ^ n - C c` to an intermediate field. -/
private lemma finrank_adjoin_simple_le_of_pow_mem {F E : Type*} [Field F] [Field E]
    [Algebra F E] (K : IntermediateField F E) (x : E) {n : ℕ} (hn : 0 < n)
    (hx : x ^ n ∈ K) : Module.finrank K (K⟮x⟯) ≤ n := by
  have hint : IsIntegral K x := by
    refine ⟨Polynomial.X ^ n - Polynomial.C ⟨x ^ n, hx⟩,
      Polynomial.monic_X_pow_sub_C _ hn.ne', ?_⟩
    simp [IntermediateField.algebraMap_apply]
  rw [IntermediateField.adjoin.finrank hint]
  have hdvd : minpoly K x ∣ Polynomial.X ^ n - Polynomial.C ⟨x ^ n, hx⟩ :=
    minpoly.dvd K x (by simp [IntermediateField.algebraMap_apply])
  have hne : (Polynomial.X ^ n - Polynomial.C ⟨x ^ n, hx⟩ : Polynomial K) ≠ 0 :=
    (Polynomial.monic_X_pow_sub_C _ hn.ne').ne_zero
  calc (minpoly K x).natDegree
      ≤ (Polynomial.X ^ n - Polynomial.C ⟨x ^ n, hx⟩ : Polynomial K).natDegree :=
        Polynomial.natDegree_le_of_dvd hdvd hne
    _ = n := Polynomial.natDegree_X_pow_sub_C _

/-- Degree bound on the real radical tower:
`[ℚ(a₁^(1/d₁), ..., a_k^(1/d_k)) : ℚ] ≤ ∏ i, d i`. -/
theorem finrank_realRadicalField_le {k : ℕ} {d a : Fin k → ℕ} (hd : ∀ i, 0 < d i) :
    Module.finrank ℚ (realRadicalField d a) ≤ ∏ i : Fin k, d i := by
  induction k with
  | zero =>
      have hbot : realRadicalField d a = ⊥ := by
        rw [realRadicalField_eq_adjoin]; simp
      rw [hbot, IntermediateField.finrank_bot]
      simp
  | succ k ih =>
      let d' : Fin k → ℕ := fun i => d i.castSucc
      let a' : Fin k → ℕ := fun i => a i.castSucc
      have hd' : ∀ i, 0 < d' i := fun i => hd i.castSucc
      let L' := realRadicalField d' a'
      let x := realRadical (d (Fin.last k)) (a (Fin.last k))
      have hL : realRadicalField d a = L'⟮x⟯.restrictScalars ℚ := by
        have hset : Set.range (fun i : Fin (k + 1) => realRadical (d i) (a i)) =
            Set.range (fun i : Fin k => realRadical (d' i) (a' i)) ∪ {x} := by
          ext y
          simp only [Set.mem_range, Set.mem_union, Set.mem_singleton_iff]
          constructor
          · rintro ⟨i, rfl⟩
            refine Fin.lastCases (Or.inr rfl) (fun j => Or.inl ⟨j, rfl⟩) i
          · rintro (⟨j, rfl⟩ | rfl)
            · exact ⟨j.castSucc, rfl⟩
            · exact ⟨Fin.last k, rfl⟩
        change IntermediateField.adjoin ℚ _ = _
        rw [hset, ← IntermediateField.adjoin_adjoin_left]
        rfl
      have hx_mem : x ^ d (Fin.last k) ∈ L' := by
        rw [realRadical_pow (hd (Fin.last k))]
        exact natCast_mem L' (a (Fin.last k))
      have : FiniteDimensional ℚ L' := by
        refine IntermediateField.finiteDimensional_adjoin fun y hy => ?_
        rcases hy with ⟨i, rfl⟩
        refine ⟨Polynomial.X ^ d' i - Polynomial.C (a' i : ℚ),
          Polynomial.monic_X_pow_sub_C _ (hd' i).ne', ?_⟩
        simp [realRadical_pow (hd' i)]
      have : FiniteDimensional L' L'⟮x⟯ := by
        refine IntermediateField.adjoin.finiteDimensional ?_
        refine ⟨Polynomial.X ^ d (Fin.last k) - Polynomial.C ⟨x ^ d (Fin.last k), hx_mem⟩,
          Polynomial.monic_X_pow_sub_C _ (hd (Fin.last k)).ne', ?_⟩
        simp [IntermediateField.algebraMap_apply]
      have hstep : Module.finrank L' L'⟮x⟯ ≤ d (Fin.last k) :=
        finrank_adjoin_simple_le_of_pow_mem L' x (hd (Fin.last k)) hx_mem
      have hmul : Module.finrank ℚ (realRadicalField d a) =
          Module.finrank ℚ L' * Module.finrank L' L'⟮x⟯ := by
        rw [hL]
        exact (Module.finrank_mul_finrank ℚ L' L'⟮x⟯).symm
      rw [hmul, Fin.prod_univ_castSucc]
      exact Nat.mul_le_mul (ih hd') hstep

/-- Degree bound on the radical splitting field:
`[K : ℚ] ≤ radicalLcm d * ∏ i, d i`. -/
theorem finrank_radicalSplittingField_le {k : ℕ} {d a : Fin k → ℕ} (hd : ∀ i, 0 < d i) :
    Module.finrank ℚ (radicalSplittingField d a) ≤ radicalLcm d * ∏ i : Fin k, d i := by
  let Rsub : IntermediateField ℚ ℂ :=
    IntermediateField.adjoin ℚ (Set.range fun i : Fin k => radicalComplex (d i) (a i))
  have hR_iso : realRadicalField d a ≃ₐ[ℚ] Rsub := by
    let φ : ℝ →ₐ[ℚ] ℂ :=
      { Complex.ofRealHom with commutes' := fun q => by simp }
    have hmap : IntermediateField.map φ (realRadicalField d a) = Rsub := by
      change IntermediateField.map φ (IntermediateField.adjoin ℚ _) = _
      rw [IntermediateField.adjoin_map]
      congr 1
      ext z
      simp [φ, radicalComplex_eq_ofReal]
    exact ((realRadicalField d a).equivMap φ).trans (IntermediateField.equivOfEq hmap)
  have hR_le : Module.finrank ℚ Rsub ≤ ∏ i : Fin k, d i := by
    rw [← LinearEquiv.finrank_eq hR_iso.toLinearEquiv]
    exact finrank_realRadicalField_le hd
  let ζ := primitiveRootOfUnityC (radicalLcm d)
  have hK : radicalSplittingField d a = Rsub⟮ζ⟯.restrictScalars ℚ := by
    change IntermediateField.adjoin ℚ _ = _
    rw [← IntermediateField.adjoin_adjoin_left]
  have hζ_pow : ζ ^ radicalLcm d ∈ Rsub := by
    rw [(isPrimitiveRoot_primitiveRootOfUnityC (radicalLcm_pos hd).ne').pow_eq_one]
    exact Rsub.one_mem
  have : FiniteDimensional ℚ Rsub := by
    refine IntermediateField.finiteDimensional_adjoin fun y hy => ?_
    rcases hy with ⟨i, rfl⟩
    refine ⟨Polynomial.X ^ d i - Polynomial.C (a i : ℚ),
      Polynomial.monic_X_pow_sub_C _ (hd i).ne', ?_⟩
    simp [radicalComplex_pow (hd i)]
  have : FiniteDimensional Rsub Rsub⟮ζ⟯ := by
    refine IntermediateField.adjoin.finiteDimensional ?_
    refine ⟨Polynomial.X ^ radicalLcm d - Polynomial.C ⟨ζ ^ radicalLcm d, hζ_pow⟩,
      Polynomial.monic_X_pow_sub_C _ (radicalLcm_pos hd).ne', ?_⟩
    simp [IntermediateField.algebraMap_apply]
  have hstep : Module.finrank Rsub Rsub⟮ζ⟯ ≤ radicalLcm d :=
    finrank_adjoin_simple_le_of_pow_mem Rsub ζ (radicalLcm_pos hd) hζ_pow
  have hmul : Module.finrank ℚ (radicalSplittingField d a) =
      Module.finrank ℚ Rsub * Module.finrank Rsub Rsub⟮ζ⟯ := by
    rw [hK]
    exact (Module.finrank_mul_finrank ℚ Rsub Rsub⟮ζ⟯).symm
  rw [hmul, mul_comm]
  exact Nat.mul_le_mul hstep hR_le

/-! ### 3. Complete splitting from distinct linear factors modulo `p` (`prop:split_primes_qp`) -/

/-- If `f` is a polynomial over an integral domain `R` and `a ≠ b` are two distinct roots of `f`,
then `(X - C a) * (X - C b)` divides `f`. -/
private lemma mul_X_sub_C_dvd_of_roots_ne {R : Type*} [CommRing R] [IsDomain R]
    {f : Polynomial R} {a b : R} (ha : f.eval a = 0) (hb : f.eval b = 0) (hab : a ≠ b) :
    (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b) ∣ f := by
  have hdvd1 : Polynomial.X - Polynomial.C a ∣ f := Polynomial.dvd_iff_isRoot.mpr ha
  rcases hdvd1 with ⟨h, hh⟩
  have hb' : (b - a) * h.eval b = 0 := by
    have := congrArg (Polynomial.eval b) hh
    simpa [hb] using this.symm
  have hhb : h.eval b = 0 := (mul_eq_zero.mp hb').resolve_left (sub_ne_zero.mpr hab.symm)
  have hdvd2 : Polynomial.X - Polynomial.C b ∣ h := Polynomial.dvd_iff_isRoot.mpr hhb
  rcases hdvd2 with ⟨q, hq⟩
  exact ⟨q, by rw [hh, hq]; ring⟩

/-- A separable polynomial over a field cannot be divisible by `(X - C c) ^ 2`. -/
private lemma not_sq_X_sub_C_dvd_of_separable {F : Type*} [Field F] {f : Polynomial F}
    (hsep : f.Separable) (c : F) : ¬ (Polynomial.X - Polynomial.C c) ^ 2 ∣ f := by
  intro hdvd
  rcases hdvd with ⟨q, hq⟩
  have hderiv : f.derivative =
      2 * (Polynomial.X - Polynomial.C c) * q +
        (Polynomial.X - Polynomial.C c) ^ 2 * q.derivative := by
    rw [hq, Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_X_sub_C]
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one, map_ofNat]
  have hd1 : Polynomial.X - Polynomial.C c ∣ f :=
    dvd_trans (dvd_pow_self _ (by omega)) ⟨q, hq⟩
  have hd2 : Polynomial.X - Polynomial.C c ∣ f.derivative := by
    rw [hderiv]
    refine dvd_add ?_ ?_
    · exact ⟨2 * q, by ring⟩
    · exact dvd_trans (dvd_pow_self _ (by omega)) (dvd_mul_right _ _)
  have hunit : IsUnit (Polynomial.X - Polynomial.C c) := hsep.isUnit_of_dvd' hd1 hd2
  exact Polynomial.not_isUnit_X_sub_C c hunit

/-- Multi-polynomial complete-splitting criterion: if a Galois number field `K` is generated over
`ℚ` by integral elements `r j ∈ 𝓞 K`, each annihilated by a monic integer polynomial `g (idx j)`
whose reduction modulo `p` splits into distinct linear factors in `ZMod p`, then `p` splits
completely in `K`. -/
theorem splitsCompletely_of_family_splits_nodup {K : Type*} [Field K] [NumberField K]
    [IsGalois ℚ K] {p : ℕ} [Fact p.Prime] {ι σ : Type*}
    (g : ι → Polynomial ℤ) (idx : σ → ι) (r : σ → 𝓞 K)
    (hgen : IntermediateField.adjoin ℚ (Set.range fun j : σ => (r j : K)) = ⊤)
    (hroot : ∀ j : σ, Polynomial.aeval (r j) (g (idx j)) = 0)
    (hsplit : ∀ i : ι, ((g i).map (Int.castRingHom (ZMod p))).Splits)
    (hsep : ∀ i : ι, ((g i).map (Int.castRingHom (ZMod p))).Separable) :
    SplitsCompletelyIn K p := by
  refine ⟨Fact.out, ?_⟩
  have hp_prime : (Ideal.span {(p : ℤ)}).IsPrime := by
    rw [Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)]
    exact Nat.prime_iff_prime_int.mp Fact.out
  have hp_ne_bot : (Ideal.span {(p : ℤ)}) ≠ ⊥ := by
    simp [(Fact.out : p.Prime).ne_zero]
  obtain ⟨Q, hQ_prime, hQ_under⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := 𝓞 K) (Ideal.span {(p : ℤ)})
      (fun x hx => by
        rw [RingHom.mem_ker] at hx
        have h0 : x = 0 := FaithfulSMul.algebraMap_injective ℤ (𝓞 K) (by simpa using hx)
        rw [h0]; exact Ideal.zero_mem _)
  have hQ_over : Q.LiesOver (Ideal.span {(p : ℤ)}) := ⟨hQ_under.symm⟩
  have : Q.IsPrime := hQ_prime
  have : Q.LiesOver (Ideal.span {(p : ℤ)}) := hQ_over
  have : Q.IsMaximal := hQ_prime.isMaximal (by
    intro hbot
    have hmem : (p : ℤ) ∈ Ideal.under ℤ Q := by
      rw [hQ_under]; exact Ideal.subset_span rfl
    rw [hbot, Ideal.mem_comap, Ideal.mem_bot] at hmem
    have h0 : (p : ℤ) = 0 := FaithfulSMul.algebraMap_injective ℤ (𝓞 K) (by simpa using hmem)
    exact (Fact.out : p.Prime).ne_zero (Int.natCast_eq_zero.mp h0))
  let _ : Field (𝓞 K ⧸ Q) := Ideal.Quotient.field Q
  rw [NumberField.ncard_primesOver_eq_finrank_iff_stabilizer_eq_bot ℚ K (Ideal.span {(p : ℤ)}) Q]
  rw [Subgroup.eq_bot_iff_forall]
  intro τ hτ
  have hker_int : Ideal.span {(p : ℤ)} ≤
      RingHom.ker ((Ideal.Quotient.mk Q).comp (algebraMap ℤ (𝓞 K))) := by
    intro z hz
    rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
    have hcom : Ideal.comap (algebraMap ℤ (𝓞 K)) Q = Ideal.span {(p : ℤ)} := hQ_over.over.symm
    rw [← hcom] at hz
    exact hz
  let ψ₀ : ℤ ⧸ Ideal.span {(p : ℤ)} →+* 𝓞 K ⧸ Q :=
    Ideal.Quotient.lift (Ideal.span {(p : ℤ)})
      ((Ideal.Quotient.mk Q).comp (algebraMap ℤ (𝓞 K))) hker_int
  let ψ : ZMod p →+* 𝓞 K ⧸ Q := ψ₀.comp (Int.quotientSpanNatEquivZMod p).symm.toRingHom
  have hψ_comp : ψ.comp (Int.castRingHom (ZMod p)) =
      (Ideal.Quotient.mk Q).comp (algebraMap ℤ (𝓞 K)) := RingHom.ext_int _ _
  let τO : 𝓞 K →+* 𝓞 K := MulSemiringAction.toRingHom Gal(K/ℚ) (𝓞 K) τ
  have hτ_ker : Q ≤ RingHom.ker ((Ideal.Quotient.mk Q).comp τO) := by
    intro x hx
    rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
    have hmem : τ • x ∈ τ • Q := Ideal.mem_map_of_mem τO hx
    have hfix : τ • Q = Q := hτ
    rwa [hfix] at hmem
  let τbar : 𝓞 K ⧸ Q →+* 𝓞 K ⧸ Q :=
    Ideal.Quotient.lift Q ((Ideal.Quotient.mk Q).comp τO) hτ_ker
  have hτbar_mk : ∀ x : 𝓞 K, τbar (Ideal.Quotient.mk Q x) = Ideal.Quotient.mk Q (τ • x) :=
    fun _ => rfl
  have hτbar_ψ : ∀ u : ZMod p, τbar (ψ u) = ψ u := by
    have hcomp : τbar.comp ψ = ψ := by
      have hint_eq : (τbar.comp ψ).comp (Int.castRingHom (ZMod p)) =
          ψ.comp (Int.castRingHom (ZMod p)) := RingHom.ext_int _ _
      ext u
      obtain ⟨n, rfl⟩ := ZMod.intCast_surjective u
      exact congrArg (fun f => f n) hint_eq
    exact fun u => congrArg (fun f => f u) hcomp
  have hfix_gen : ∀ j : σ, τ (r j : K) = (r j : K) := by
    intro j
    let f := g (idx j)
    let fbar := f.map (Int.castRingHom (ZMod p))
    let fQ := f.map ((Ideal.Quotient.mk Q).comp (algebraMap ℤ (𝓞 K)))
    have hfQ_eq : fQ = fbar.map ψ := by
      dsimp only [fQ, fbar]
      rw [Polynomial.map_map, hψ_comp]
    have hmk_root : fQ.eval (Ideal.Quotient.mk Q (r j)) = 0 := by
      have h0 := hroot j
      rw [Polynomial.aeval_def] at h0
      have h1 := congrArg (Ideal.Quotient.mk Q) h0
      rw [Polynomial.hom_eval₂, map_zero] at h1
      simpa [fQ, Polynomial.eval_map] using h1
    have hmk_in_range : ∃ u : ZMod p, ψ u = Ideal.Quotient.mk Q (r j) := by
      have hsp : fbar.Splits := hsplit (idx j)
      have hfbar_ne : fbar ≠ 0 := (hsep (idx j)).ne_zero
      have hfac := Polynomial.Splits.eq_prod_roots hsp
      have hmap_fac : fQ = Polynomial.C (ψ fbar.leadingCoeff) *
          (fbar.roots.map fun u => Polynomial.X - Polynomial.C (ψ u)).prod := by
        rw [hfQ_eq]
        conv_lhs => rw [hfac]
        rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_multiset_prod]
        simp [Multiset.map_map]
      rw [hmap_fac, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_multiset_prod] at hmk_root
      have hlc_ne : ψ fbar.leadingCoeff ≠ 0 := by
        have hlc : fbar.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hfbar_ne
        exact (map_ne_zero ψ).mpr hlc
      have hprod0 : ((fbar.roots.map fun u => Polynomial.X - Polynomial.C (ψ u)).map
          (Polynomial.eval (Ideal.Quotient.mk Q (r j)))).prod = 0 :=
        (mul_eq_zero.mp hmk_root).resolve_left hlc_ne
      rw [Multiset.prod_eq_zero_iff] at hprod0
      simp only [Multiset.mem_map] at hprod0
      rcases hprod0 with ⟨_, ⟨u, _, rfl⟩, hu⟩
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hu
      exact ⟨u, hu.symm⟩
    rcases hmk_in_range with ⟨u, hu⟩
    have hmk_eq : Ideal.Quotient.mk Q (τ • r j) = Ideal.Quotient.mk Q (r j) := by
      rw [← hτbar_mk, ← hu, hτbar_ψ]
    have hτ_eq_r : τ • r j = r j := by
      by_contra hne
      have hroot1 : (f.map (algebraMap ℤ (𝓞 K))).eval (r j) = 0 := by
        simpa [Polynomial.aeval_def, Polynomial.eval_map] using hroot j
      have hroot2 : (f.map (algebraMap ℤ (𝓞 K))).eval (τ • r j) = 0 := by
        have h0 := congrArg τO (hroot j)
        rw [Polynomial.aeval_def, Polynomial.hom_eval₂, map_zero] at h0
        have hcomp : τO.comp (algebraMap ℤ (𝓞 K)) = algebraMap ℤ (𝓞 K) := RingHom.ext_int _ _
        rw [hcomp] at h0
        simpa [Polynomial.eval_map, τO] using h0
      have hdvd : (Polynomial.X - Polynomial.C (r j)) * (Polynomial.X - Polynomial.C (τ • r j)) ∣
          f.map (algebraMap ℤ (𝓞 K)) :=
        mul_X_sub_C_dvd_of_roots_ne hroot1 hroot2 (Ne.symm hne)
      have hdvdQ : (Polynomial.X - Polynomial.C (Ideal.Quotient.mk Q (r j))) ^ 2 ∣ fQ := by
        have hmap := Polynomial.map_dvd (Ideal.Quotient.mk Q) hdvd
        rw [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
          Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, hmk_eq, ← sq,
          Polynomial.map_map] at hmap
        exact hmap
      have hfQ_sep : fQ.Separable := by
        rw [hfQ_eq]
        exact (hsep (idx j)).map
      exact not_sq_X_sub_C_dvd_of_separable (F := 𝓞 K ⧸ Q) hfQ_sep
        (Ideal.Quotient.mk Q (r j)) hdvdQ
    have hact := NumberField.algebraMap_smul_eq_apply τ (r j)
    rw [hτ_eq_r] at hact
    exact hact.symm
  let E : IntermediateField ℚ K :=
    { carrier := {x : K | τ x = x}
      add_mem' := fun {a b} (ha : τ a = a) (hb : τ b = b) =>
        show τ (a + b) = a + b by rw [map_add, ha, hb]
      zero_mem' := map_zero τ
      mul_mem' := fun {a b} (ha : τ a = a) (hb : τ b = b) =>
        show τ (a * b) = a * b by rw [map_mul, ha, hb]
      one_mem' := map_one τ
      inv_mem' := fun a (ha : τ a = a) =>
        show τ a⁻¹ = a⁻¹ by rw [map_inv₀, ha]
      algebraMap_mem' := fun q => τ.commutes q }
  have hE : IntermediateField.adjoin ℚ (Set.range fun j => (r j : K)) ≤ E := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    exact hfix_gen j
  ext x
  exact hE (by rw [hgen]; trivial)

/-- **Proposition `prop:split_primes_qp` (`conp.tex`)**: given a monic integer polynomial `g ∈ ℤ[X]`
and a splitting field `L` of `g` over `ℚ`, a rational prime `q` splits completely in `L` whenever
`g` splits into distinct linear factors in `𝔽_q`. -/
theorem splitsCompletely_of_splits_nodup_mod {L : Type*} [Field L] [NumberField L]
    (g : Polynomial ℤ) (hg : g.Monic) [Polynomial.IsSplittingField ℚ L (g.map (Int.castRingHom ℚ))]
    {q : ℕ} [Fact q.Prime]
    (hsplit : (g.map (Int.castRingHom (ZMod q))).Splits)
    (hsep : (g.map (Int.castRingHom (ZMod q))).Separable) :
    SplitsCompletelyIn L q := by
  have : Normal ℚ L := Normal.of_isSplittingField (g.map (Int.castRingHom ℚ))
  have : IsGalois ℚ L := ⟨⟩
  let S : Set L := (g.map (Int.castRingHom ℚ)).rootSet L
  have hS_int : ∀ x : S, IsIntegral ℤ (x : L) := by
    intro ⟨x, hx⟩
    refine ⟨g, hg, ?_⟩
    have hroot : Polynomial.aeval x (g.map (Int.castRingHom ℚ)) = 0 :=
      (Polynomial.mem_rootSet.mp hx).2
    have hmap : Polynomial.aeval x (g.map (Int.castRingHom ℚ)) = Polynomial.aeval x g := by
      rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_map]
      congr 1
      exact RingHom.ext_int _ _
    rw [← Polynomial.aeval_def, ← hmap, hroot]
  let r : S → 𝓞 L := fun x => ⟨x.1, hS_int x⟩
  have hgen : IntermediateField.adjoin ℚ (Set.range fun j : S => (r j : L)) = ⊤ := by
    have hrange : Set.range (fun j : S => (r j : L)) = S := by
      ext y
      simp only [Set.mem_range, r, Subtype.exists]
      exact ⟨fun ⟨a, ha, h⟩ => h ▸ ha, fun hy => ⟨y, hy, rfl⟩⟩
    rw [hrange]
    have htop := Polynomial.IsSplittingField.adjoin_rootSet (K := ℚ) (L := L)
      (f := g.map (Int.castRingHom ℚ))
    rw [eq_top_iff]
    intro y _
    have hy : y ∈ Algebra.adjoin ℚ S := by rw [htop]; trivial
    exact IntermediateField.algebra_adjoin_le_adjoin ℚ S hy
  have hroot : ∀ j : S, Polynomial.aeval (r j) g = 0 := by
    intro ⟨x, hx⟩
    apply Subtype.ext
    have h0 : Polynomial.aeval x (g.map (Int.castRingHom ℚ)) = 0 :=
      (Polynomial.mem_rootSet.mp hx).2
    have h1 : algebraMap (𝓞 L) L (Polynomial.aeval (r ⟨x, hx⟩) g) =
        Polynomial.aeval x (g.map (Int.castRingHom ℚ)) := by
      rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂, Polynomial.eval₂_map]
      congr 1
      exact RingHom.ext_int _ _
    change algebraMap (𝓞 L) L (Polynomial.aeval (r ⟨x, hx⟩) g) = 0
    rw [h1, h0]
  exact splitsCompletely_of_family_splits_nodup (fun _ : Unit => g) (fun _ => ()) r hgen hroot
    (fun _ => hsplit) (fun _ => hsep)

/-- A prime `p` with `d_i ∣ p - 1`, `p ∤ a_i`, and `∃ α : ZMod p, α ^ d_i = a_i` for every `i`
splits completely in `radicalSplittingField d a`. -/
theorem splitsCompletely_radicalSplittingField_of_roots {k : ℕ} {d a : Fin k → ℕ}
    (hd : ∀ i, 0 < d i) {p : ℕ} (hp : p.Prime)
    (hdvd : ∀ i, d i ∣ p - 1) (hndvd : ∀ i, ¬ p ∣ a i)
    (hroots : ∀ i, ∃ α : ZMod p, α ^ d i = (a i : ZMod p)) :
    let _ := radicalSplittingField_numberField (a := a) hd
    SplitsCompletelyIn (radicalSplittingField d a) p := by
  let _ := radicalSplittingField_numberField (a := a) hd
  have := radicalSplittingField_isGalois (a := a) hd
  have : Fact p.Prime := ⟨hp⟩
  let K := radicalSplittingField d a
  let D := radicalLcm d
  have hD : 0 < D := radicalLcm_pos hd
  have hD_dvd : D ∣ p - 1 := Finset.lcm_dvd fun i _ => hdvd i
  have hD_ndvd_p : ¬ p ∣ D := by
    intro h
    have hle : p ≤ p - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) (dvd_trans h hD_dvd)
    have hp1 : 1 ≤ p := hp.one_le
    omega
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hcard : Fintype.card (ZMod p)ˣ = p - 1 := ZMod.card_units p
  have hord_g : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hcard]
  rcases hD_dvd with ⟨m, hm⟩
  have hm0 : m ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hm; exact (Nat.sub_pos_of_lt hp.one_lt).ne' hm
  have hprim_g : IsPrimitiveRoot g (p - 1) := by
    rw [← hord_g]
    exact IsPrimitiveRoot.orderOf g
  have hprim_u : IsPrimitiveRoot (g ^ m) D := by
    have hm_mul : m * D = p - 1 := by rw [mul_comm, ← hm]
    have h1 := hprim_g.pow_of_dvd hm0 (dvd_of_mul_right_eq D hm_mul)
    have hdiv : (p - 1) / m = D := by
      rw [← hm_mul, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hm0)]
    rwa [hdiv] at h1
  have hprim_zp : IsPrimitiveRoot ((g ^ m : (ZMod p)ˣ) : ZMod p) D :=
    hprim_u.map_of_injective (f := Units.coeHom (ZMod p)) Units.val_injective
  let polys : Option (Fin k) → Polynomial ℤ
    | none => Polynomial.X ^ D - 1
    | some i => Polynomial.X ^ d i - Polynomial.C (a i : ℤ)
  let gens : Option (Fin k) → 𝓞 K
    | none => ⟨zetaGen d a, (mem_integralClosure_iff ℤ K).mpr (isIntegral_zetaGen hd)⟩
    | some i => ⟨radicalGen d a i, (mem_integralClosure_iff ℤ K).mpr (isIntegral_radicalGen (hd i))⟩
  have hgen : IntermediateField.adjoin ℚ (Set.range fun j => (gens j : K)) = ⊤ := by
    have hmap : IntermediateField.map (IntermediateField.val K)
        (IntermediateField.adjoin ℚ (Set.range fun j => (gens j : K))) = K := by
      rw [IntermediateField.adjoin_map]
      change IntermediateField.adjoin ℚ _ = IntermediateField.adjoin ℚ _
      congr 1
      ext z
      simp only [Set.mem_image, Set.mem_range, Set.mem_union, Set.mem_singleton_iff]
      constructor
      · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
        cases j with
        | none => exact Or.inr rfl
        | some i => exact Or.inl ⟨i, rfl⟩
      · rintro (⟨i, rfl⟩ | rfl)
        · exact ⟨radicalGen d a i, ⟨some i, rfl⟩, rfl⟩
        · exact ⟨zetaGen d a, ⟨none, rfl⟩, rfl⟩
    ext z
    constructor
    · intro _; trivial
    · intro _
      have hz : (z : ℂ) ∈ IntermediateField.map (IntermediateField.val K)
          (IntermediateField.adjoin ℚ (Set.range fun j => (gens j : K))) := by
        rw [hmap]; exact z.2
      rcases hz with ⟨w, hw, hwk⟩
      have hzw : w = z := Subtype.ext hwk
      rwa [← hzw]
  have hroot : ∀ j, Polynomial.aeval (gens j) (polys j) = 0 := by
    intro j
    cases j with
    | none =>
        dsimp only [polys]
        rw [map_sub, map_pow, map_one, Polynomial.aeval_X]
        apply Subtype.ext
        exact sub_eq_zero.mpr (isPrimitiveRoot_zetaGen hd).pow_eq_one
    | some i =>
        dsimp only [polys]
        rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
        apply Subtype.ext
        push_cast
        exact sub_eq_zero.mpr (radicalGen_pow (hd i))
  have hsplit : ∀ j, ((polys j).map (Int.castRingHom (ZMod p))).Splits := by
    intro j
    cases j with
    | none =>
        have heq : ((polys none).map (Int.castRingHom (ZMod p))) =
            ∏ t : Fin D,
              (Polynomial.X - Polynomial.C (1 * ((g ^ m : (ZMod p)ˣ) : ZMod p) ^ t.val)) := by
          simpa [polys] using X_pow_sub_C_eq_prod_of_isPrimitiveRoot hD hprim_zp (one_pow D)
        rw [heq]
        exact Polynomial.Splits.prod fun t _ => Polynomial.Splits.X_sub_C _
    | some i =>
        rcases hroots i with ⟨α, hα⟩
        rcases dvd_radicalLcm d i with ⟨q, hq⟩
        have hq0 : q ≠ 0 := by intro h0; rw [h0, mul_zero] at hq; exact hD.ne' hq
        have hq_mul : q * d i = D := by rw [mul_comm, ← hq]
        have hprim_i : IsPrimitiveRoot (((g ^ m : (ZMod p)ˣ) : ZMod p) ^ q) (d i) := by
          have h1 := hprim_zp.pow_of_dvd hq0 (dvd_of_mul_right_eq (d i) hq_mul)
          have hdiv : D / q = d i := by
            rw [← hq_mul, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hq0)]
          rwa [hdiv] at h1
        have heq : ((polys (some i)).map (Int.castRingHom (ZMod p))) =
            ∏ t : Fin (d i), (Polynomial.X -
              Polynomial.C (α * (((g ^ m : (ZMod p)ˣ) : ZMod p) ^ q) ^ t.val)) := by
          simpa [polys] using X_pow_sub_C_eq_prod_of_isPrimitiveRoot (hd i) hprim_i hα
        rw [heq]
        exact Polynomial.Splits.prod fun t _ => Polynomial.Splits.X_sub_C _
  have hsep : ∀ j, ((polys j).map (Int.castRingHom (ZMod p))).Separable := by
    intro j
    cases j with
    | none =>
        have hD_ne : (D : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
        simpa [polys] using
          Polynomial.separable_X_pow_sub_C (F := ZMod p) (1 : ZMod p) hD_ne one_ne_zero
    | some i =>
        have hdi_ne : (d i : ZMod p) ≠ 0 := by
          rw [Ne, ZMod.natCast_eq_zero_iff]
          intro h
          exact hD_ndvd_p (dvd_trans h (dvd_radicalLcm d i))
        have hai_ne : (a i : ZMod p) ≠ 0 := by
          rw [Ne, ZMod.natCast_eq_zero_iff]
          exact hndvd i
        simpa [polys] using
          Polynomial.separable_X_pow_sub_C (F := ZMod p) (a i : ZMod p) hdi_ne hai_ne
  exact splitsCompletely_of_family_splits_nodup polys id gens hgen hroot hsplit hsep

/-! ### 4. Concrete examples from Section 3 (`conp.tex`) -/

/-- **Example 1 (`conp.tex:52-61`)**: for `f(x) = x ^ 2 - 10` evaluated at `√5`,
`x ^ 2 - 5` splits as `(x - 4)(x + 4)` in `𝔽_11` where `f(4) = 6 ≠ 0` (true negative), while in
`𝔽_5`, `x ^ 2 - 5 = x ^ 2` has repeated root `0` where `f(0) = 0` (false positive). -/
theorem example_sqrt5_mod11_and_mod5 :
    (Real.sqrt 5 ^ 2 - 10 ≠ 0) ∧
    ((4 : ZMod 11) ^ 2 = 5 ∧ (4 : ZMod 11) ^ 2 - 10 = 6 ∧ (6 : ZMod 11) ≠ 0) ∧
    ((0 : ZMod 5) ^ 2 = 5 ∧ (0 : ZMod 5) ^ 2 - 10 = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    norm_num
  · decide
  · decide

/-- **Example `ex:generalisation` (`conp.tex:196-203`)**: for `f(x₁, x₂) = x₂ ^ 2 - x₁ * x₂ + 1`
at `(√2, ζ_8)`, we have `f(√2, ζ_8) = 0`, yet over `𝔽_17` where `x ^ 2 - 2 = (x - 6)(x + 6)` and
`x ^ 4 + 1 = (x - 2)(x + 2)(x - 8)(x + 8)`, evaluating at `(6, 2)` gives `2 ^ 2 - 6 * 2 + 1 = 10`,
which is nonzero, demonstrating why joint transitivity fails when mixing radicals with roots of
unity. -/
theorem example_sqrt2_zeta8_mod17 :
    let ζ₈ : ℂ := primitiveRootOfUnityC 8
    (ζ₈ ^ 2 - (Real.sqrt 2 : ℂ) * ζ₈ + 1 = 0) ∧
    ((6 : ZMod 17) ^ 2 = 2 ∧ (2 : ZMod 17) ^ 4 + 1 = 0 ∧
      (2 : ZMod 17) ^ 2 - 6 * 2 + 1 = 10 ∧ (10 : ZMod 17) ≠ 0) := by
  refine ⟨?_, ?_⟩
  · change (Complex.exp (2 * Real.pi * Complex.I / (8 : ℂ))) ^ 2 -
        (Real.sqrt 2 : ℂ) * Complex.exp (2 * Real.pi * Complex.I / (8 : ℂ)) + 1 = 0
    have harg : (2 * Real.pi * Complex.I / (8 : ℂ)) = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_mul_I]
    have hcos : Complex.cos ((Real.pi / 4 : ℝ) : ℂ) = ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_cos, Real.cos_pi_div_four]
    have hsin : Complex.sin ((Real.pi / 4 : ℝ) : ℂ) = ((Real.sqrt 2 / 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_sin, Real.sin_pi_div_four]
    rw [hcos, hsin]
    have hsq : ((Real.sqrt 2 : ℂ)) ^ 2 = 2 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    push_cast
    linear_combination (1 / 4 * Complex.I ^ 2 - 1 / 4) * hsq + (1 / 2) * hI2
  · decide

end Papers.arxiv_2202_07961

end
