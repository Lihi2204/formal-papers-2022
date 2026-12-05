module
/- Source paper attribution (adapted work):
   Adapted from: Xavier Buff and Sarah Koch, "Totally real points in the Mandelbrot set",
   arXiv:2211.15725 (v1), https://arxiv.org/abs/2211.15725v1.
   Copyright (c) 2022 Xavier Buff, Sarah Koch, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (CC BY 4.0
   Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied.
-/

public import PaperLib.Dynamics.Complex.MandelbrotSet
public import Papers.arxiv_2211_15725.Defs

import Mathlib.NumberTheory.Real.Irrational
import TauCeti.FieldTheory.IsAlgClosed.Automorphism

/-!
# Totally Real Algebraic Numbers and Mandelbrot Closed-Disk Criterion

This module develops the foundational algebraic number theory and Mandelbrot-set characterization
used in Xavier Buff and Sarah Koch, *"Totally real points in the Mandelbrot set"*
(`arXiv:2211.15725v1`), building on `Papers.arxiv_2211_15725.Defs` under standard Lean axioms:

- **Closed-disk criterion (`totallyreal.tex:169`)**:
  `mem_mandelbrotSet_iff_forall_one_le_mem_closedBall`.
- **Galois conjugation and six-way characterization of Definition 3 (`totallyreal.tex:188-190`)**:
  `exists_algEquiv_algebraicClosure_of_mem_rootSet`, `exists_ringEquiv_complex_of_mem_rootSet`,
  `isTotallyRealElem_iff_forall_mem_rootSet_algebraicClosure`,
  `isTotallyRealElem_iff_forall_mem_rootSet_im_eq_zero`,
  `isTotallyRealElem_iff_forall_algEquiv_range_ofReal`,
  `isTotallyRealElem_iff_mem_maximalRealSubfield`, `isTotallyRealElem_iff_isTotallyReal_adjoin`,
  `isTotallyRealElem_tfae`, `isTotallyRealElem_of_isTotallyReal_embedding`.
- **Subfield closure, benchmarks, and quadratic witnesses (`totallyreal.tex:253-264`)**:
  subfield closure laws on `IsTotallyRealElem`, rational and imaginary-unit benchmarks
  (`not_isTotallyRealElem_I`), and minimal polynomials and total reality of `(±√5 - 13) / 8`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2211_15725

open Polynomial
open scoped ComplexConjugate

/-! ### Closed-Disk Criterion for the Mandelbrot Set -/

section MandelbrotCriterion

/-- Characterization of `Complex.mandelbrotSet` by the positive-iterate closed-disk condition
$\forall n \ge 1,\; q_c^{[n]}(0) \in \overline{D}(0, 2)$. -/
theorem mem_mandelbrotSet_iff_forall_one_le_mem_closedBall {c : ℂ} :
    c ∈ Complex.mandelbrotSet ↔
      ∀ n ≥ 1, (Complex.quadraticMap c)^[n] 0 ∈ Metric.closedBall 0 2 := by
  rw [Complex.mem_mandelbrotSet_iff_forall_norm_iterate_le_two]
  constructor
  · intro hc n _
    simpa [Metric.mem_closedBall, dist_zero_right] using hc n
  · intro hc n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · simpa [Metric.mem_closedBall, dist_zero_right] using hc n hn

end MandelbrotCriterion

/-! ### Galois Conjugation and Six-Way Characterization of Totally Real Elements -/

section GaloisCharacterizations

private lemma ringHom_aeval_rat_eq {F R S : Type*} [Ring R] [Ring S] [Algebra ℚ R] [Algebra ℚ S]
    [FunLike F R S] [RingHomClass F R S] (φ : F) (p : ℚ[X]) (x : R) :
    p.aeval (φ x) = φ (p.aeval x) := by
  let ψ : R →+* S := RingHomClass.toRingHom φ
  have hcomp : ψ.comp (algebraMap ℚ R) = algebraMap ℚ S := Subsingleton.elim _ _
  change p.aeval (ψ x) = ψ (p.aeval x)
  rw [aeval_def, aeval_def, ← hcomp, ← hom_eval₂]

private lemma mem_rootSet_algebraicClosure_iff {p : ℚ[X]} (w : algebraicClosure ℚ ℂ) :
    w ∈ p.rootSet (algebraicClosure ℚ ℂ) ↔ (w : ℂ) ∈ p.rootSet ℂ := by
  rw [mem_rootSet, mem_rootSet]
  refine and_congr_right fun _ ↦ ?_
  have hval : p.aeval (w : ℂ) = ((p.aeval w : algebraicClosure ℚ ℂ) : ℂ) :=
    ringHom_aeval_rat_eq (algebraicClosure ℚ ℂ).val p w
  rw [hval]
  exact ⟨fun h ↦ by rw [h, ZeroMemClass.coe_zero], fun h ↦ Subtype.ext h⟩

/-- Every root $w \in \overline{\mathbb{Q}}$ of $\mathrm{minpoly}_{\mathbb{Q}}(c)$ is the image
of $c$ under a $\mathbb{Q}$-algebra automorphism
$\sigma : \overline{\mathbb{Q}} \simeq_{\mathbb{Q}} \overline{\mathbb{Q}}$. -/
theorem exists_algEquiv_algebraicClosure_of_mem_rootSet (c : algebraicClosure ℚ ℂ)
    {w : algebraicClosure ℚ ℂ} (hw : w ∈ (minpoly ℚ c).rootSet (algebraicClosure ℚ ℂ)) :
    ∃ σ : algebraicClosure ℚ ℂ ≃ₐ[ℚ] algebraicClosure ℚ ℂ, σ c = w := by
  let A := algebraicClosure ℚ ℂ
  have hc_int : IsIntegral ℚ c := Algebra.IsIntegral.isIntegral c
  have hw_int : IsIntegral ℚ w := Algebra.IsIntegral.isIntegral w
  have hmin : minpoly ℚ c = minpoly ℚ w :=
    minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hc_int) (mem_rootSet.mp hw).2
      (minpoly.monic hc_int)
  let e₁ := IntermediateField.adjoinRootEquivAdjoin ℚ hc_int
  obtain ⟨e₂, he₂⟩ : ∃ f : AdjoinRoot (minpoly ℚ c) ≃ₐ[ℚ]
      IntermediateField.adjoin ℚ ({w} : Set A),
      f (AdjoinRoot.root (minpoly ℚ c)) = IntermediateField.AdjoinSimple.gen ℚ w := by
    rw [hmin]
    exact ⟨IntermediateField.adjoinRootEquivAdjoin ℚ hw_int,
      IntermediateField.adjoinRootEquivAdjoin_apply_root ℚ hw_int⟩
  let χ : IntermediateField.adjoin ℚ ({c} : Set A) ≃ₐ[ℚ]
      IntermediateField.adjoin ℚ ({w} : Set A) :=
    e₁.symm.trans e₂
  have hχ_gen : χ (IntermediateField.AdjoinSimple.gen ℚ c) =
      IntermediateField.AdjoinSimple.gen ℚ w := by
    change e₂ (e₁.symm (IntermediateField.AdjoinSimple.gen ℚ c)) = _
    rw [IntermediateField.adjoinRootEquivAdjoin_symm_apply_gen ℚ hc_int, he₂]
  let σ₀ : A ≃ₐ[ℚ] A := χ.liftNormal A
  exact ⟨σ₀, by
    simpa [σ₀] using (χ.liftNormal_commutes A (IntermediateField.AdjoinSimple.gen ℚ c)).trans
      (congrArg (algebraMap _ A) hχ_gen)⟩

/-- Every complex root $z$ of $\mathrm{minpoly}_{\mathbb{Q}}(c)$ is the image of $(c : \mathbb{C})$
under a field automorphism $\sigma : \mathbb{C} \simeq_{+\cdot} \mathbb{C}$. -/
theorem exists_ringEquiv_complex_of_mem_rootSet (c : algebraicClosure ℚ ℂ) {z : ℂ}
    (hz : z ∈ (minpoly ℚ c).rootSet ℂ) :
    ∃ σ : ℂ ≃+* ℂ, σ (c : ℂ) = z := by
  let A := algebraicClosure ℚ ℂ
  let w : A := ⟨z, mem_algebraicClosure_iff.mpr (isAlgebraic_of_mem_rootSet hz)⟩
  have hw_root : w ∈ (minpoly ℚ c).rootSet A := (mem_rootSet_algebraicClosure_iff w).mpr hz
  obtain ⟨σ₀, hσ₀⟩ := exists_algEquiv_algebraicClosure_of_mem_rootSet c hw_root
  obtain ⟨τ, hτ⟩ := σ₀.exists_algEquiv_apply_algebraMap (R := A) (Ω := ℂ)
  exact ⟨τ.toRingEquiv, by simpa [hσ₀, w] using hτ c⟩

/-- Equivalence between `IsTotallyRealElem c` and real-range membership of all roots of
`minpoly ℚ c` inside `algebraicClosure ℚ ℂ`. -/
theorem isTotallyRealElem_iff_forall_mem_rootSet_algebraicClosure (c : algebraicClosure ℚ ℂ) :
    IsTotallyRealElem c ↔
      ∀ w ∈ (minpoly ℚ c).rootSet (algebraicClosure ℚ ℂ),
        ((w : algebraicClosure ℚ ℂ) : ℂ) ∈ Set.range Complex.ofReal := by
  rw [isTotallyRealElem_iff]
  constructor
  · exact fun hc w hw ↦ hc (w : ℂ) ((mem_rootSet_algebraicClosure_iff w).mp hw)
  · intro hc z hz
    let w : algebraicClosure ℚ ℂ :=
      ⟨z, mem_algebraicClosure_iff.mpr (isAlgebraic_of_mem_rootSet hz)⟩
    exact hc w ((mem_rootSet_algebraicClosure_iff w).mpr hz)

/-- Equivalence between `IsTotallyRealElem c` and vanishing imaginary part of every complex root
of `minpoly ℚ (c : ℂ)`. -/
theorem isTotallyRealElem_iff_forall_mem_rootSet_im_eq_zero (c : algebraicClosure ℚ ℂ) :
    IsTotallyRealElem c ↔ ∀ z ∈ (minpoly ℚ (c : ℂ)).rootSet ℂ, z.im = 0 := by
  rw [isTotallyRealElem_iff, minpoly_rat_coe_algebraicClosure]
  refine forall₂_congr fun z _ ↦ ?_
  exact ⟨fun ⟨r, hr⟩ ↦ hr ▸ Complex.ofReal_im r, fun him ↦ ⟨z.re, Complex.ext rfl him.symm⟩⟩

/-- Equivalence between `IsTotallyRealElem c` and every $\mathbb{Q}$-algebra automorphism of
`algebraicClosure ℚ ℂ` mapping $c$ into `Set.range Complex.ofReal`. -/
theorem isTotallyRealElem_iff_forall_algEquiv_range_ofReal (c : algebraicClosure ℚ ℂ) :
    IsTotallyRealElem c ↔
      ∀ σ : algebraicClosure ℚ ℂ ≃ₐ[ℚ] algebraicClosure ℚ ℂ,
        ((σ c : algebraicClosure ℚ ℂ) : ℂ) ∈ Set.range Complex.ofReal := by
  rw [isTotallyRealElem_iff_forall_mem_rootSet_algebraicClosure]
  constructor
  · intro hc σ
    apply hc (σ c)
    rw [mem_rootSet]
    refine ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral c), ?_⟩
    rw [ringHom_aeval_rat_eq σ (minpoly ℚ c) c, minpoly.aeval ℚ c, map_zero]
  · intro hσ w hw
    obtain ⟨σ, rfl⟩ := exists_algEquiv_algebraicClosure_of_mem_rootSet c hw
    exact hσ σ

/-- Equivalence between `IsTotallyRealElem c` and membership in
`NumberField.maximalRealSubfield (algebraicClosure ℚ ℂ)`. -/
theorem isTotallyRealElem_iff_mem_maximalRealSubfield (c : algebraicClosure ℚ ℂ) :
    IsTotallyRealElem c ↔ c ∈ NumberField.maximalRealSubfield (algebraicClosure ℚ ℂ) := by
  rw [isTotallyRealElem_iff_forall_mem_rootSet_im_eq_zero,
    NumberField.mem_maximalRealSubfield_iff, minpoly_rat_coe_algebraicClosure]
  constructor
  · intro hc φ
    have hmem : φ c ∈ (minpoly ℚ c).rootSet ℂ := by
      rw [mem_rootSet]
      refine ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral c), ?_⟩
      rw [ringHom_aeval_rat_eq φ (minpoly ℚ c) c, minpoly.aeval ℚ c, map_zero]
    rw [RCLike.star_def, Complex.conj_eq_iff_im]
    exact hc (φ c) hmem
  · intro hφ z hz
    obtain ⟨σ, hσ⟩ := exists_ringEquiv_complex_of_mem_rootSet c hz
    let φ : algebraicClosure ℚ ℂ →+* ℂ :=
      (σ : ℂ →+* ℂ).comp (algebraicClosure ℚ ℂ).val.toRingHom
    have hstar : star z = z := by simpa [φ, hσ] using hφ φ
    rwa [RCLike.star_def, Complex.conj_eq_iff_im] at hstar

/-- Equivalence between `IsTotallyRealElem c` and total reality of the simple number field
`ℚ⟮c⟯` inside `algebraicClosure ℚ ℂ`. -/
theorem isTotallyRealElem_iff_isTotallyReal_adjoin (c : algebraicClosure ℚ ℂ) :
    IsTotallyRealElem c ↔
      NumberField.IsTotallyReal
        (IntermediateField.adjoin ℚ ({c} : Set (algebraicClosure ℚ ℂ))) := by
  rw [isTotallyRealElem_iff_mem_maximalRealSubfield]
  let L := IntermediateField.adjoin ℚ ({c} : Set (algebraicClosure ℚ ℂ))
  have htr : NumberField.IsTotallyReal L ↔ NumberField.IsTotallyReal L.toSubfield :=
    NumberField.isTotallyReal_iff_ofRingEquiv (RingEquiv.refl L)
  rw [htr, NumberField.isTotallyReal_iff_le_maximalRealSubfield]
  constructor
  · intro hc
    let M : IntermediateField ℚ (algebraicClosure ℚ ℂ) :=
      { (NumberField.maximalRealSubfield (algebraicClosure ℚ ℂ)) with
        algebraMap_mem' := fun q ↦ by simp }
    exact (IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hc) : L ≤ M)
  · exact fun hle ↦ hle (IntermediateField.mem_adjoin_simple_self ℚ c)

/-- Six-way characterization of totally real algebraic numbers $c \in \overline{\mathbb{Q}}$:
1. `IsTotallyRealElem c`;
2. every root of `minpoly ℚ c` in `algebraicClosure ℚ ℂ` coerces into `Set.range Complex.ofReal`;
3. every root of `minpoly ℚ (c : ℂ)` in `ℂ` has imaginary part `0`;
4. every $\mathbb{Q}$-algebra automorphism of `algebraicClosure ℚ ℂ` sends $c$ into
   `Set.range Complex.ofReal`;
5. `c ∈ NumberField.maximalRealSubfield (algebraicClosure ℚ ℂ)`;
6. `NumberField.IsTotallyReal (IntermediateField.adjoin ℚ {c})`. -/
theorem isTotallyRealElem_tfae (c : algebraicClosure ℚ ℂ) :
    List.TFAE
      [ IsTotallyRealElem c,
        ∀ w ∈ (minpoly ℚ c).rootSet (algebraicClosure ℚ ℂ),
          ((w : algebraicClosure ℚ ℂ) : ℂ) ∈ Set.range Complex.ofReal,
        ∀ z ∈ (minpoly ℚ (c : ℂ)).rootSet ℂ, z.im = 0,
        ∀ σ : algebraicClosure ℚ ℂ ≃ₐ[ℚ] algebraicClosure ℚ ℂ,
          ((σ c : algebraicClosure ℚ ℂ) : ℂ) ∈ Set.range Complex.ofReal,
        c ∈ NumberField.maximalRealSubfield (algebraicClosure ℚ ℂ),
        NumberField.IsTotallyReal
          (IntermediateField.adjoin ℚ ({c} : Set (algebraicClosure ℚ ℂ))) ] := by
  tfae_have 1 ↔ 2 := isTotallyRealElem_iff_forall_mem_rootSet_algebraicClosure c
  tfae_have 1 ↔ 3 := isTotallyRealElem_iff_forall_mem_rootSet_im_eq_zero c
  tfae_have 1 ↔ 4 := isTotallyRealElem_iff_forall_algEquiv_range_ofReal c
  tfae_have 1 ↔ 5 := isTotallyRealElem_iff_mem_maximalRealSubfield c
  tfae_have 1 ↔ 6 := isTotallyRealElem_iff_isTotallyReal_adjoin c
  tfae_finish

/-- For any number field $K$, complex embedding $\varphi : K \hookrightarrow \mathbb{C}$, and
element $x \in K$, the image $\varphi(x)$ belongs to `algebraicClosure ℚ ℂ`. -/
theorem embedding_mem_algebraicClosure {K : Type*} [Field K] [NumberField K]
    (φ : K →+* ℂ) (x : K) : φ x ∈ algebraicClosure ℚ ℂ := by
  let φA : K →ₐ[ℚ] ℂ := { φ with commutes' := fun q ↦ by simp }
  exact mem_algebraicClosure_iff'.mpr ((Algebra.IsIntegral.isIntegral (R := ℚ) x).map φA)

/-- Every element of a totally real number field $K$, embedded into $\mathbb{C}$ via any field
embedding $\varphi : K \hookrightarrow \mathbb{C}$, defines a totally real element of
`algebraicClosure ℚ ℂ`. -/
theorem isTotallyRealElem_of_isTotallyReal_embedding {K : Type*} [Field K] [NumberField K]
    [NumberField.IsTotallyReal K] (φ : K →+* ℂ) (x : K) :
    IsTotallyRealElem ⟨φ x, embedding_mem_algebraicClosure φ x⟩ := by
  let w : algebraicClosure ℚ ℂ := ⟨φ x, embedding_mem_algebraicClosure φ x⟩
  rw [isTotallyRealElem_iff_forall_mem_rootSet_im_eq_zero]
  intro z hz
  rw [minpoly_rat_coe_algebraicClosure] at hz
  obtain ⟨σ, hσ⟩ := exists_ringEquiv_complex_of_mem_rootSet w hz
  let ψ : K →+* ℂ := (σ : ℂ →+* ℂ).comp φ
  have hx_mem : x ∈ NumberField.maximalRealSubfield K := by
    rw [NumberField.IsTotallyReal.maximalRealSubfield_eq_top]
    trivial
  have hstar : star (ψ x) = ψ x := (NumberField.mem_maximalRealSubfield_iff x).mp hx_mem ψ
  have hψx : ψ x = z := hσ
  rw [hψx, RCLike.star_def, Complex.conj_eq_iff_im] at hstar
  exact hstar

end GaloisCharacterizations

/-! ### Subfield Closure and Rational / Imaginary-Unit Benchmarks -/

section ClosureAndBenchmarks

/-- `0` is a totally real algebraic number. -/
theorem isTotallyRealElem_zero : IsTotallyRealElem 0 :=
  (isTotallyRealElem_iff_mem_maximalRealSubfield 0).mpr (zero_mem _)

/-- `1` is a totally real algebraic number. -/
theorem isTotallyRealElem_one : IsTotallyRealElem 1 :=
  (isTotallyRealElem_iff_mem_maximalRealSubfield 1).mpr (one_mem _)

/-- Negation preserves `IsTotallyRealElem`. -/
theorem IsTotallyRealElem.neg {c : algebraicClosure ℚ ℂ} (hc : IsTotallyRealElem c) :
    IsTotallyRealElem (-c) :=
  (isTotallyRealElem_iff_mem_maximalRealSubfield (-c)).mpr
    (neg_mem ((isTotallyRealElem_iff_mem_maximalRealSubfield c).mp hc))

/-- Negation equivalence for `IsTotallyRealElem`. -/
theorem isTotallyRealElem_neg {c : algebraicClosure ℚ ℂ} :
    IsTotallyRealElem (-c) ↔ IsTotallyRealElem c :=
  ⟨fun h ↦ neg_neg c ▸ h.neg, IsTotallyRealElem.neg⟩

/-- Addition preserves `IsTotallyRealElem`. -/
theorem IsTotallyRealElem.add {a b : algebraicClosure ℚ ℂ} (ha : IsTotallyRealElem a)
    (hb : IsTotallyRealElem b) : IsTotallyRealElem (a + b) :=
  (isTotallyRealElem_iff_mem_maximalRealSubfield (a + b)).mpr
    (add_mem ((isTotallyRealElem_iff_mem_maximalRealSubfield a).mp ha)
      ((isTotallyRealElem_iff_mem_maximalRealSubfield b).mp hb))

/-- Subtraction preserves `IsTotallyRealElem`. -/
theorem IsTotallyRealElem.sub {a b : algebraicClosure ℚ ℂ} (ha : IsTotallyRealElem a)
    (hb : IsTotallyRealElem b) : IsTotallyRealElem (a - b) :=
  (isTotallyRealElem_iff_mem_maximalRealSubfield (a - b)).mpr
    (sub_mem ((isTotallyRealElem_iff_mem_maximalRealSubfield a).mp ha)
      ((isTotallyRealElem_iff_mem_maximalRealSubfield b).mp hb))

/-- Multiplication preserves `IsTotallyRealElem`. -/
theorem IsTotallyRealElem.mul {a b : algebraicClosure ℚ ℂ} (ha : IsTotallyRealElem a)
    (hb : IsTotallyRealElem b) : IsTotallyRealElem (a * b) :=
  (isTotallyRealElem_iff_mem_maximalRealSubfield (a * b)).mpr
    (mul_mem ((isTotallyRealElem_iff_mem_maximalRealSubfield a).mp ha)
      ((isTotallyRealElem_iff_mem_maximalRealSubfield b).mp hb))

/-- Inversion preserves `IsTotallyRealElem`. -/
theorem IsTotallyRealElem.inv {c : algebraicClosure ℚ ℂ} (hc : IsTotallyRealElem c) :
    IsTotallyRealElem c⁻¹ :=
  (isTotallyRealElem_iff_mem_maximalRealSubfield c⁻¹).mpr
    (inv_mem ((isTotallyRealElem_iff_mem_maximalRealSubfield c).mp hc))

/-- Division preserves `IsTotallyRealElem`. -/
theorem IsTotallyRealElem.div {a b : algebraicClosure ℚ ℂ} (ha : IsTotallyRealElem a)
    (hb : IsTotallyRealElem b) : IsTotallyRealElem (a / b) :=
  (isTotallyRealElem_iff_mem_maximalRealSubfield (a / b)).mpr
    (div_mem ((isTotallyRealElem_iff_mem_maximalRealSubfield a).mp ha)
      ((isTotallyRealElem_iff_mem_maximalRealSubfield b).mp hb))

/-- Natural-number powers preserve `IsTotallyRealElem`. -/
theorem IsTotallyRealElem.pow {c : algebraicClosure ℚ ℂ} (hc : IsTotallyRealElem c) (n : ℕ) :
    IsTotallyRealElem (c ^ n) :=
  (isTotallyRealElem_iff_mem_maximalRealSubfield (c ^ n)).mpr
    (pow_mem ((isTotallyRealElem_iff_mem_maximalRealSubfield c).mp hc) n)

/-- Every natural-number cast in `algebraicClosure ℚ ℂ` is totally real. -/
theorem isTotallyRealElem_natCast (n : ℕ) : IsTotallyRealElem (n : algebraicClosure ℚ ℂ) :=
  (isTotallyRealElem_iff_mem_maximalRealSubfield n).mpr (natCast_mem _ n)

/-- Every integer cast in `algebraicClosure ℚ ℂ` is totally real. -/
theorem isTotallyRealElem_intCast (n : ℤ) : IsTotallyRealElem (n : algebraicClosure ℚ ℂ) :=
  (isTotallyRealElem_iff_mem_maximalRealSubfield n).mpr (intCast_mem _ n)

/-- Every rational number cast into `algebraicClosure ℚ ℂ` is totally real. -/
theorem isTotallyRealElem_ratCast (q : ℚ) : IsTotallyRealElem (q : algebraicClosure ℚ ℂ) :=
  Rat.cast_def (K := algebraicClosure ℚ ℂ) q ▸
    (isTotallyRealElem_intCast q.num).div (isTotallyRealElem_natCast q.den)

/-- `-1` is a totally real algebraic number. -/
theorem isTotallyRealElem_neg_one : IsTotallyRealElem (-1 : algebraicClosure ℚ ℂ) :=
  isTotallyRealElem_one.neg

/-- `-2` is a totally real algebraic number. -/
theorem isTotallyRealElem_neg_two : IsTotallyRealElem (-2 : algebraicClosure ℚ ℂ) := by
  convert isTotallyRealElem_intCast (-2); norm_num

/-- `1 / 4` is a totally real algebraic number. -/
theorem isTotallyRealElem_one_div_four : IsTotallyRealElem (1 / 4 : algebraicClosure ℚ ℂ) := by
  convert isTotallyRealElem_ratCast (1 / 4); norm_num

/-- `-3 / 4` is a totally real algebraic number. -/
theorem isTotallyRealElem_neg_three_div_four :
    IsTotallyRealElem (-3 / 4 : algebraicClosure ℚ ℂ) := by
  convert isTotallyRealElem_ratCast (-3 / 4); norm_num

/-- `-5 / 4` is a totally real algebraic number. -/
theorem isTotallyRealElem_neg_five_div_four :
    IsTotallyRealElem (-5 / 4 : algebraicClosure ℚ ℂ) := by
  convert isTotallyRealElem_ratCast (-5 / 4); norm_num

/-- `-7 / 4` is a totally real algebraic number. -/
theorem isTotallyRealElem_neg_seven_div_four :
    IsTotallyRealElem (-7 / 4 : algebraicClosure ℚ ℂ) := by
  convert isTotallyRealElem_ratCast (-7 / 4); norm_num

/-- `-3 / 2` is a totally real algebraic number. -/
theorem isTotallyRealElem_neg_three_div_two :
    IsTotallyRealElem (-3 / 2 : algebraicClosure ℚ ℂ) := by
  convert isTotallyRealElem_ratCast (-3 / 2); norm_num

/-- The imaginary unit $\mathrm{i} \in \mathbb{C}$ belongs to `algebraicClosure ℚ ℂ`. -/
theorem I_mem_algebraicClosure : Complex.I ∈ algebraicClosure ℚ ℂ :=
  mem_algebraicClosure_iff'.mpr ⟨X ^ 2 + 1, monic_X_pow_add_C 1 two_ne_zero, by simp⟩

/-- Negative benchmark: $\mathrm{i} \in \overline{\mathbb{Q}}$ is not totally real. -/
theorem not_isTotallyRealElem_I : ¬ IsTotallyRealElem ⟨Complex.I, I_mem_algebraicClosure⟩ := by
  intro hI
  have him := hI.im_coe_eq_zero
  simp at him

end ClosureAndBenchmarks

/-! ### Minimal Polynomials and Total Reality of $(\pm\sqrt{5} - 13) / 8$ -/

section QuadraticWitnesses

private lemma monic_X_sq_add_C_mul_X_add_C {F : Type*} [CommRing F] (a b : F) :
    (X ^ 2 + C a * X + C b : F[X]).Monic := by
  rw [add_assoc]; exact monic_X_pow_add (by compute_degree!)

private lemma irreducible_quadratic_rat_of_forall_eval_ne_zero {a b : ℚ}
    (hnoroot : ∀ q : ℚ, q ^ 2 + a * q + b ≠ 0) :
    Irreducible (X ^ 2 + C a * X + C b : ℚ[X]) := by
  set P : ℚ[X] := X ^ 2 + C a * X + C b
  have hmon : P.Monic := monic_X_sq_add_C_mul_X_add_C a b
  have hdeg : P.natDegree = 2 := by dsimp [P]; compute_degree!
  refine Irreducible.mk (fun hu ↦ by have := natDegree_eq_zero_of_isUnit hu; omega)
    fun f g hfg ↦ ?_
  by_contra! hnot
  obtain ⟨hfu, hgu⟩ := hnot
  have hf0 : f ≠ 0 := left_ne_zero_of_mul (hfg ▸ hmon.ne_zero)
  have hg0 : g ≠ 0 := right_ne_zero_of_mul (hfg ▸ hmon.ne_zero)
  have hsum : f.natDegree + g.natDegree = 2 := by rw [← natDegree_mul hf0 hg0, ← hfg, hdeg]
  have hf_pos : 0 < f.natDegree := Nat.pos_of_ne_zero fun h0 ↦
    hfu (isUnit_iff_degree_eq_zero.mpr (degree_eq_iff_natDegree_eq hf0 |>.mpr h0))
  have hg_pos : 0 < g.natDegree := Nat.pos_of_ne_zero fun h0 ↦
    hgu (isUnit_iff_degree_eq_zero.mpr (degree_eq_iff_natDegree_eq hg0 |>.mpr h0))
  have hf1 : f.natDegree = 1 := by omega
  have hc1 : f.coeff 1 ≠ 0 := by rw [← hf1]; exact leadingCoeff_ne_zero.mpr hf0
  let q : ℚ := -f.coeff 0 / f.coeff 1
  have hfeval : f.eval q = 0 := by
    rw [eq_X_add_C_of_natDegree_le_one hf1.le]
    simp [q]; field_simp [hc1]; ring
  have hPeval : P.eval q = 0 := by rw [hfg, eval_mul, hfeval, zero_mul]
  exact hnoroot q (by simpa [P] using hPeval)

private lemma aeval_parabolic_five_poly {s : ℝ} (hs : s ^ 2 = 5) :
    (X ^ 2 + C (13 / 4 : ℚ) * X + C (41 / 16 : ℚ) : ℚ[X]).aeval (((s - 13) / 8 : ℝ) : ℂ) = 0 := by
  have hsC : (s : ℂ) ^ 2 = 5 := by exact_mod_cast hs
  simp only [map_add, map_mul, map_pow, aeval_X, aeval_C, eq_ratCast]
  push_cast
  linear_combination hsC / 64

private lemma irreducible_parabolic_five_poly :
    Irreducible (X ^ 2 + C (13 / 4 : ℚ) * X + C (41 / 16 : ℚ) : ℚ[X]) := by
  have hirr : Irrational (Real.sqrt 5) := Nat.Prime.irrational_sqrt (by decide : Nat.Prime 5)
  refine irreducible_quadratic_rat_of_forall_eval_ne_zero fun q hq ↦ ?_
  have hqr : (q : ℝ) ^ 2 + (13 / 4 : ℝ) * (q : ℝ) + 41 / 16 = 0 := by
    have hc := congrArg (Rat.cast (K := ℝ)) hq
    push_cast at hc; exact hc
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hfac : ((q : ℝ) - (Real.sqrt 5 - 13) / 8) * ((q : ℝ) - (-Real.sqrt 5 - 13) / 8) = 0 := by
    linear_combination hqr - h5 / 64
  rcases mul_eq_zero.mp hfac with hpos | hneg
  · exact hirr.ne_rat (8 * q + 13) (by push_cast; linarith)
  · exact hirr.ne_rat (-8 * q - 13) (by push_cast; linarith)

/-- Minimal polynomial of $(\sqrt{5} - 13) / 8$ over $\mathbb{Q}$. -/
theorem minpoly_sqrtFiveMinusThirteenDivEight :
    minpoly ℚ sqrtFiveMinusThirteenDivEight =
      X ^ 2 + C (13 / 4 : ℚ) * X + C (41 / 16 : ℚ) := by
  rw [← minpoly_rat_coe_algebraicClosure, coe_sqrtFiveMinusThirteenDivEight]
  exact (minpoly.eq_of_irreducible_of_monic irreducible_parabolic_five_poly
    (aeval_parabolic_five_poly (Real.sq_sqrt (by norm_num)))
    (monic_X_sq_add_C_mul_X_add_C _ _)).symm

/-- Minimal polynomial of $(-\sqrt{5} - 13) / 8$ over $\mathbb{Q}$. -/
theorem minpoly_negSqrtFiveMinusThirteenDivEight :
    minpoly ℚ negSqrtFiveMinusThirteenDivEight =
      X ^ 2 + C (13 / 4 : ℚ) * X + C (41 / 16 : ℚ) := by
  rw [← minpoly_rat_coe_algebraicClosure, coe_negSqrtFiveMinusThirteenDivEight]
  have h5 : (-Real.sqrt 5) ^ 2 = 5 := by rw [neg_sq]; exact Real.sq_sqrt (by norm_num)
  exact (minpoly.eq_of_irreducible_of_monic irreducible_parabolic_five_poly
    (aeval_parabolic_five_poly h5) (monic_X_sq_add_C_mul_X_add_C _ _)).symm

private lemma mem_range_ofReal_of_rootSet_parabolic_five_poly {z : ℂ}
    (hz : z ∈ (X ^ 2 + C (13 / 4 : ℚ) * X + C (41 / 16 : ℚ) : ℚ[X]).rootSet ℂ) :
    z ∈ Set.range Complex.ofReal := by
  have hzaeval : (X ^ 2 + C (13 / 4 : ℚ) * X + C (41 / 16 : ℚ) : ℚ[X]).aeval z = 0 :=
    (mem_rootSet.mp hz).2
  simp only [map_add, map_mul, map_pow, aeval_X, aeval_C, eq_ratCast] at hzaeval
  have h5 : ((Real.sqrt 5 : ℝ) : ℂ) ^ 2 = 5 := by norm_cast; exact Real.sq_sqrt (by norm_num)
  have hfac :
      (z - (((Real.sqrt 5 - 13) / 8 : ℝ) : ℂ)) *
        (z - (((-Real.sqrt 5 - 13) / 8 : ℝ) : ℂ)) = 0 := by
    push_cast
    linear_combination hzaeval - h5 / 64
  rcases mul_eq_zero.mp hfac with hpos | hneg
  · exact ⟨(Real.sqrt 5 - 13) / 8, (sub_eq_zero.mp hpos).symm⟩
  · exact ⟨(-Real.sqrt 5 - 13) / 8, (sub_eq_zero.mp hneg).symm⟩

/-- $(\sqrt{5} - 13) / 8 \in \overline{\mathbb{Q}}$ is totally real. -/
theorem isTotallyRealElem_sqrtFiveMinusThirteenDivEight :
    IsTotallyRealElem sqrtFiveMinusThirteenDivEight := by
  rw [isTotallyRealElem_iff, minpoly_sqrtFiveMinusThirteenDivEight]
  exact fun _ hz ↦ mem_range_ofReal_of_rootSet_parabolic_five_poly hz

/-- $(-\sqrt{5} - 13) / 8 \in \overline{\mathbb{Q}}$ is totally real. -/
theorem isTotallyRealElem_negSqrtFiveMinusThirteenDivEight :
    IsTotallyRealElem negSqrtFiveMinusThirteenDivEight := by
  rw [isTotallyRealElem_iff, minpoly_negSqrtFiveMinusThirteenDivEight]
  exact fun _ hz ↦ mem_range_ofReal_of_rootSet_parabolic_five_poly hz

/-- $((\sqrt{5} - 13) / 8 : \mathbb{C})$ is a Galois conjugate of
$(-\sqrt{5} - 13) / 8 \in \overline{\mathbb{Q}}$. -/
theorem coe_sqrtFive_mem_rootSet_negSqrtFiveMinusThirteenDivEight :
    (((Real.sqrt 5 - 13) / 8 : ℝ) : ℂ) ∈
      (minpoly ℚ negSqrtFiveMinusThirteenDivEight).rootSet ℂ := by
  rw [minpoly_negSqrtFiveMinusThirteenDivEight, mem_rootSet]
  exact ⟨(monic_X_sq_add_C_mul_X_add_C _ _).ne_zero,
    aeval_parabolic_five_poly (Real.sq_sqrt (by norm_num))⟩

end QuadraticWitnesses

end Papers.arxiv_2211_15725
