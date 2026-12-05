module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Fullwood, Arthur J. Parzygnat, "On
   quantum states over time", arXiv:2202.03607 (v1), https://arxiv.org/abs/2202.03607, DOI:
   https://doi.org/10.1098/rspa.2022.0104. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Star.VeryProper
public import PaperLib.Analysis.VonNeumannAlgebra.BasicConstruction
public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import Mathlib.Analysis.CStarAlgebra.CompletelyPositiveMap
public import TauCeti.Analysis.CStarAlgebra.ConditionalExpectation.Basic
public import Papers.arxiv_2202_03607.FiniteDimCStar
public import Papers.arxiv_2202_03607.Positivity
public import Papers.arxiv_2202_03607.TensorCStar
public import Papers.arxiv_2202_03607.HSAdjoint
public import Papers.arxiv_2202_03607.ChannelState

import PaperLib.Algebra.Star.Structure

/-!
# Classical Models, Conditional Expectations, and $C^*$-Algebra Bridges

This module connects `FiniteDimCStarAlg` to canonical `Mathlib`, `TauCeti`, and `PaperLib`
carriers (`CStarAlgebra`, `PositiveLinearMap`, `CompletelyPositiveMap`, `Matrix.IsDensityMatrix`,
`TauCeti.CStarConditionalExpectation`, `StarSubalgebra.IsConditionalExpectation`) and formalizes
commutative $C^*$-subalgebras, conditional expectations, their spectral projection decomposition
and bimodule property, classical models (Definition 2.7 and Notation 4.2), composition of classical
models (Proposition 3.2), and the classical-limit bloom commutation theorem from Fullwood and
Parzygnat, *On quantum states over time* (`arXiv:2202.03607v1`).

## Main declarations

* `Papers.arxiv_2202_03607.FiniteDimCStarAlg.ofCStarAlgebra`,
  `Papers.arxiv_2202_03607.isPositive_iff_nonneg_of_cstarAlgebra`,
  `Papers.arxiv_2202_03607.isState_matrix_iff_isDensityMatrix`: canonical $C^*$-algebra and
  density-matrix bridges.
* `Papers.arxiv_2202_03607.IsCommutativeStarSubalgebra`,
  `Papers.arxiv_2202_03607.exists_starAlgEquiv_pi_complex_of_isCommutativeStarSubalgebra`:
  spectral isomorphism $S \simeq_{\star} \mathbb{C}^k$ for commutative $C^*$-subalgebras.
* `Papers.arxiv_2202_03607.IsConditionalExpectation`,
  `Papers.arxiv_2202_03607.IsConditionalExpectation.map_mul_left_of_isCommutativeStarSubalgebra`,
  `Papers.arxiv_2202_03607.IsConditionalExpectation.map_mul_right_of_isCommutativeStarSubalgebra`,
  `Papers.arxiv_2202_03607.IsConditionalExpectation.starSubalgebra_isConditionalExpectation`,
  `Papers.arxiv_2202_03607.IsConditionalExpectation.toCStarConditionalExpectation`:
  conditional expectations onto commutative $C^*$-subalgebras, their projection decomposition,
  Tomiyama bimodule identities, and bridges to `StarSubalgebra.IsConditionalExpectation` and
  `TauCeti.CStarConditionalExpectation`.
* `Papers.arxiv_2202_03607.ClassicalModel`,
  `Papers.arxiv_2202_03607.ClassicalModel.ofFactor`,
  `Papers.arxiv_2202_03607.IsEffectivelyClassical`,
  `Papers.arxiv_2202_03607.ClassicalModel.comp`,
  `Papers.arxiv_2202_03607.counterexample_classicalModel_comp_reversed`,
  `Papers.arxiv_2202_03607.comp_swappedBloom_eq_comp_bloom_of_isEffectivelyClassical`:
  classical models, compositionality, reversed-order counterexample, and classical-limit bloom
  commutation.

## Source correspondence

* Definition 2.7 (, lines 817–834) and Footnote 3:
  `IsCommutativeStarSubalgebra`, `IsConditionalExpectation`, `ClassicalModel`,
  `IsEffectivelyClassical`.
* Proposition 3.2 (, lines 1247–1266) and Remark 3.3:
  `ClassicalModel.comp`, `IsEffectivelyClassical.comp`,
  `counterexample_classicalModel_comp_reversed`.
* Notation 4.2 and Footnote 6 (lines 2581–2594): general codomain `Z` in `ClassicalModel` and
  `ClassicalModel.ofFactor`.
* Proof of Theorem 2.13(c) and Proposition 4.3 (lines 1557, 2694–2697):
  `comp_swappedBloom_eq_comp_bloom_of_isEffectivelyClassical`.

## Formalization notes

In Proposition 3.2 (`mainv3.tex`, line 1249), the composite of `G : C → B` and `F : B → A` is
printed as `G \circ F` in the statement, while its own proof (lines 1261–1263) correctly uses
`F \circ G`; `ClassicalModel.comp` formalizes the well-typed composite `F ∘ₗ G`, and
`counterexample_classicalModel_comp_reversed` shows that the literal reversed composite `G ∘ₗ F`
fails even when $\mathcal{A} = \mathcal{B} = \mathcal{C} = \mathbb{M}_2(\mathbb{C})$.
-/

public section

noncomputable section

open scoped Matrix TensorProduct ComplexOrder CStarAlgebra
open PaperLib (IsVeryProperStar isVeryProperStar_iff_of_starAlgEquiv
  isVeryProperStar_of_injective_starRingHom)

namespace Papers.arxiv_2202_03607

/-! ### Canonical $C^*$-algebra and density-matrix bridges -/

section CStarBridge

/-- Every finite-dimensional unital complex $C^*$-algebra in Mathlib's `CStarAlgebra` hierarchy
inherits a `FiniteDimCStarAlg` structure via the Wedderburn–Artin / Davidson III.1.1
multi-matrix decomposition `StarAlgebra.exists_starAlgEquiv_pi_matrix_complex`. -/
@[instance_reducible]
def FiniteDimCStarAlg.ofCStarAlgebra (A : Type*) [CStarAlgebra A] [FiniteDimensional ℂ A] :
    FiniteDimCStarAlg A :=
  let _ : IsVeryProperStar A := by
    let _ : PartialOrder A := CStarAlgebra.spectralOrder A
    have _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
    refine ⟨fun {n} a ha i ↦ ?_⟩
    have hi_le : star (a i) * a i ≤ ∑ k : Fin n, star (a k) * a k :=
      Finset.single_le_sum (fun k _ ↦ star_mul_self_nonneg (a k)) (Finset.mem_univ i)
    rw [ha] at hi_le
    exact star_mul_self_eq_zero.mp (le_antisymm hi_le (star_mul_self_nonneg (a i)))
  let hex := StarAlgebra.exists_starAlgEquiv_pi_matrix_complex A
  { numBlocks := hex.choose
    blockDim := hex.choose_spec.choose
    equivMultiMatrix := Classical.choice hex.choose_spec.choose_spec.2 }

/-- Every `FiniteDimCStarAlg` is a very proper $^*$-algebra. -/
theorem isVeryProperStar_of_finiteDimCStarAlg (A : Type*)
    [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [FiniteDimCStarAlg A] :
    IsVeryProperStar A :=
  (isVeryProperStar_iff_of_starAlgEquiv (FiniteDimCStarAlg.equivMultiMatrix (A := A))).mpr
    inferInstance

/-- Every `FiniteDimCStarAlg` is finite-dimensional over $\mathbb{C}$. -/
theorem finiteDimensional_of_finiteDimCStarAlg (A : Type*)
    [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [FiniteDimCStarAlg A] :
    FiniteDimensional ℂ A :=
  Module.Finite.equiv
    (FiniteDimCStarAlg.equivMultiMatrix (A := A)).symm.toAlgEquiv.toLinearEquiv

/-- On any Mathlib `CStarAlgebra` equipped with its canonical star order, `IsPositive a` coincides
with `0 ≤ a`. -/
theorem isPositive_iff_nonneg_of_cstarAlgebra {A : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] (a : A) :
    IsPositive a ↔ 0 ≤ a :=
  (CStarAlgebra.nonneg_iff_eq_star_mul_self (a := a)).symm

/-- Every Mathlib `PositiveLinearMap` between `CStarAlgebra`s satisfies `IsPositiveMap`. -/
theorem isPositiveMap_of_positiveLinearMap {A B : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (G : B →ₚ[ℂ] A) : IsPositiveMap G.toLinearMap := by
  intro b hb
  rw [isPositive_iff_nonneg_of_cstarAlgebra] at hb ⊢
  exact G.map_nonneg hb

/-- Every Mathlib `CompletelyPositiveMap` between `CStarAlgebra`s satisfies `IsPositiveMap`. -/
theorem isPositiveMap_of_completelyPositiveMap {A B : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (Φ : B →CP A) : IsPositiveMap Φ.toLinearMap := by
  intro b hb
  rw [isPositive_iff_nonneg_of_cstarAlgebra] at hb ⊢
  change 0 ≤ Φ b
  rw [← map_zero Φ]
  exact OrderHomClass.mono Φ hb

/-- On a complex matrix algebra, `Matrix.IsDensityMatrix ρ` holds if and only if `ρ` is positive
with unit canonical trace. -/
theorem isDensityMatrix_iff_isPositive_and_algTrace {m : Type*} [Fintype m] [DecidableEq m]
    (ρ : Matrix m m ℂ) :
    ρ.IsDensityMatrix ↔ IsPositive ρ ∧ algTrace ρ = 1 := by
  rw [Matrix.isDensityMatrix_iff, isPositive_matrix_iff, algTrace_matrix_apply]

/-- A linear functional $\omega : \mathbb{M}_m(\mathbb{C}) \to \mathbb{C}$ is a state if and only
if its associated density matrix $\mathscr{D}[\omega]$ satisfies `Matrix.IsDensityMatrix`. -/
theorem isState_matrix_iff_isDensityMatrix {m : Type*} [Fintype m] [DecidableEq m]
    (ω : Matrix m m ℂ →ₗ[ℂ] ℂ) :
    IsState ω ↔ (functionalDensity ω).IsDensityMatrix := by
  rw [isState_iff_functionalDensity, isDensityMatrix_iff_isPositive_and_algTrace]

end CStarBridge

/-! ### Commutative $C^*$-subalgebras and spectral projection decomposition -/

section CommutativeSubalgebra

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]

/-- A $^*$-subalgebra $S \subseteq \mathcal{A}$ is commutative if all its elements pairwise
commute. -/
def IsCommutativeStarSubalgebra (S : StarSubalgebra ℂ A) : Prop :=
  ∀ x y : S, x * y = y * x

/-- Characterization of `IsCommutativeStarSubalgebra`. -/
theorem isCommutativeStarSubalgebra_iff (S : StarSubalgebra ℂ A) :
    IsCommutativeStarSubalgebra S ↔ ∀ x y : S, x * y = y * x := by exact Iff.rfl

/-- Commutativity of multiplication for elements in a commutative $^*$-subalgebra. -/
theorem IsCommutativeStarSubalgebra.mul_comm {S : StarSubalgebra ℂ A}
    (hS : IsCommutativeStarSubalgebra S) {x y : A} (hx : x ∈ S) (hy : y ∈ S) :
    x * y = y * x := by
  exact congrArg Subtype.val (hS ⟨x, hx⟩ ⟨y, hy⟩)

/-- An element of `Fin k → ℂ` is positive if and only if each coordinate is a nonnegative real
number. -/
theorem isPositive_pi_complex_iff {k : ℕ} (f : Fin k → ℂ) :
    IsPositive f ↔ ∀ i : Fin k, 0 ≤ (f i).re ∧ (f i).im = 0 := by
  constructor
  · rintro ⟨g, rfl⟩ i
    exact (isPositive_complex_iff (star (g i) * g i)).mp ⟨g i, rfl⟩
  · intro h
    refine ⟨fun i ↦ (Real.sqrt (f i).re : ℂ), funext fun i ↦ ?_⟩
    rw [Pi.mul_apply, Pi.star_apply, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (h i).1]
    exact Complex.ext rfl (by simp [(h i).2])

omit [StarModule ℂ A] in
/-- A $^*$-algebra equivalence preserves `IsPositive`. -/
theorem isPositive_map_iff_of_starAlgEquiv {B : Type*}
    [Ring B] [StarRing B] [Algebra ℂ B] (e : A ≃⋆ₐ[ℂ] B) (a : A) :
    IsPositive (e a) ↔ IsPositive a := by
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨e.symm b, ?_⟩
    apply e.toEquiv.injective
    change e a = e (star (e.symm b) * e.symm b)
    rw [map_mul, map_star, e.apply_symm_apply, hb]
  · rintro ⟨b, rfl⟩
    exact ⟨e b, by rw [map_mul, map_star]⟩

/-- Every commutative $^*$-subalgebra $S$ of a finite-dimensional $C^*$-algebra $\mathcal{A}$ is
$^*$-isomorphic to $\mathbb{C}^k$ for some $k \in \mathbb{N}$. -/
theorem exists_starAlgEquiv_pi_complex_of_isCommutativeStarSubalgebra [FiniteDimCStarAlg A]
    (S : StarSubalgebra ℂ A) (hS : IsCommutativeStarSubalgebra S) :
    ∃ k : ℕ, Nonempty (S ≃⋆ₐ[ℂ] (Fin k → ℂ)) := by
  let _ : IsVeryProperStar A := isVeryProperStar_of_finiteDimCStarAlg A
  let _ : IsVeryProperStar S := isVeryProperStar_of_injective_starRingHom S.subtype
    Subtype.val_injective
  let _ : FiniteDimensional ℂ A := finiteDimensional_of_finiteDimCStarAlg A
  let _ : FiniteDimensional ℂ S := Submodule.finiteDimensional_of_le (le_top : S.toSubmodule ≤ ⊤)
  let _ : CommRing S := { (inferInstance : Ring S) with mul_comm := hS }
  exact StarAlgebra.exists_starAlgEquiv_pi_complex_of_comm S

/-- The $i$-th minimal projection $P_i \in \mathcal{A}$ associated with a $^*$-isomorphism
$\psi : S \simeq_{\star} \mathbb{C}^k$. -/
def projOfEquiv {S : StarSubalgebra ℂ A} {k : ℕ} (ψ : S ≃⋆ₐ[ℂ] (Fin k → ℂ)) (i : Fin k) : A :=
  (ψ.symm (Pi.single i 1) : A)

/-- Unfolding lemma for `projOfEquiv`. -/
theorem projOfEquiv_def {S : StarSubalgebra ℂ A} {k : ℕ} (ψ : S ≃⋆ₐ[ℂ] (Fin k → ℂ)) (i : Fin k) :
    projOfEquiv ψ i = (ψ.symm (Pi.single i 1) : A) := by rfl

/-- Each minimal projection `projOfEquiv ψ i` belongs to `S`. -/
theorem projOfEquiv_mem {S : StarSubalgebra ℂ A} {k : ℕ} (ψ : S ≃⋆ₐ[ℂ] (Fin k → ℂ)) (i : Fin k) :
    projOfEquiv ψ i ∈ S := by
  exact (ψ.symm (Pi.single i 1)).2

/-- Each minimal projection `projOfEquiv ψ i` is self-adjoint. -/
@[simp]
theorem star_projOfEquiv {S : StarSubalgebra ℂ A} {k : ℕ} (ψ : S ≃⋆ₐ[ℂ] (Fin k → ℂ)) (i : Fin k) :
    star (projOfEquiv ψ i) = projOfEquiv ψ i := by
  rw [projOfEquiv_def]
  have h1 : star (Pi.single i (1 : ℂ) : Fin k → ℂ) = Pi.single i 1 := by
    ext j; by_cases hji : j = i <;> simp [hji]
  have h2 : star (ψ.symm (Pi.single i 1)) = ψ.symm (Pi.single i 1) := by
    rw [← map_star, h1]
  exact congrArg Subtype.val h2

/-- Each minimal projection `projOfEquiv ψ i` is idempotent: $P_i^2 = P_i$. -/
@[simp]
theorem projOfEquiv_mul_same {S : StarSubalgebra ℂ A} {k : ℕ}
    (ψ : S ≃⋆ₐ[ℂ] (Fin k → ℂ)) (i : Fin k) :
    projOfEquiv ψ i * projOfEquiv ψ i = projOfEquiv ψ i := by
  have h1 : (Pi.single i (1 : ℂ) : Fin k → ℂ) * Pi.single i 1 = Pi.single i 1 := by
    ext j; by_cases hji : j = i <;> simp [hji]
  have h2 : ψ.symm (Pi.single i 1) * ψ.symm (Pi.single i 1) = ψ.symm (Pi.single i 1) := by
    rw [← map_mul, h1]
  exact congrArg Subtype.val h2

/-- Distinct minimal projections are mutually orthogonal: $P_i P_j = 0$ for $i \ne j$. -/
theorem projOfEquiv_mul_of_ne {S : StarSubalgebra ℂ A} {k : ℕ}
    (ψ : S ≃⋆ₐ[ℂ] (Fin k → ℂ)) {i j : Fin k} (hij : i ≠ j) :
    projOfEquiv ψ i * projOfEquiv ψ j = 0 := by
  have h1 : (Pi.single i (1 : ℂ) : Fin k → ℂ) * Pi.single j 1 = 0 := by
    ext r
    by_cases hri : r = i
    · subst hri; simp [hij]
    · simp [hri]
  have h2 : ψ.symm (Pi.single i 1) * ψ.symm (Pi.single j 1) = 0 := by
    rw [← map_mul, h1, map_zero]
  exact congrArg Subtype.val h2

/-- The minimal projections sum to the unit $1_{\mathcal{A}}$: $\sum_i P_i = 1$. -/
theorem sum_projOfEquiv {S : StarSubalgebra ℂ A} {k : ℕ} (ψ : S ≃⋆ₐ[ℂ] (Fin k → ℂ)) :
    ∑ i : Fin k, projOfEquiv ψ i = 1 := by
  have h1 : ∑ i : Fin k, (Pi.single i (1 : ℂ) : Fin k → ℂ) = 1 := by
    ext j; simp
  have h2 : ∑ i : Fin k, ψ.symm (Pi.single i 1) = 1 := by
    rw [← map_sum, h1, map_one]
  simpa [projOfEquiv_def] using congrArg Subtype.val h2

/-- Each minimal projection `projOfEquiv ψ i` is nonzero. -/
theorem projOfEquiv_ne_zero {S : StarSubalgebra ℂ A} {k : ℕ}
    (ψ : S ≃⋆ₐ[ℂ] (Fin k → ℂ)) (i : Fin k) : projOfEquiv ψ i ≠ 0 := by
  intro h0
  have hsub : ψ.symm (Pi.single i 1) = 0 := Subtype.ext h0
  have hpi : (Pi.single i (1 : ℂ) : Fin k → ℂ) = 0 := by
    have h := congrArg ψ hsub
    rwa [ψ.apply_symm_apply, map_zero] at h
  have h1 : (1 : ℂ) = 0 := by simpa using congrFun hpi i
  exact one_ne_zero h1

/-- Each minimal projection `projOfEquiv ψ i` is positive in `A`. -/
theorem isPositive_projOfEquiv {S : StarSubalgebra ℂ A} {k : ℕ}
    (ψ : S ≃⋆ₐ[ℂ] (Fin k → ℂ)) (i : Fin k) : IsPositive (projOfEquiv ψ i) :=
  ⟨projOfEquiv ψ i, by rw [star_projOfEquiv, projOfEquiv_mul_same]⟩

/-- Spectral expansion of any element $s \in S$ in the minimal projection basis:
$s = \sum_i \psi(s)_i P_i$. -/
theorem coe_eq_sum_projOfEquiv {S : StarSubalgebra ℂ A} {k : ℕ}
    (ψ : S ≃⋆ₐ[ℂ] (Fin k → ℂ)) (s : S) :
    (s : A) = ∑ i : Fin k, ψ s i • projOfEquiv ψ i := by
  have h1 : ψ s = ∑ i : Fin k, ψ s i • (Pi.single i (1 : ℂ) : Fin k → ℂ) := by
    ext j; simp [Pi.single_apply]
  have h2 : s = ∑ i : Fin k, ψ s i • ψ.symm (Pi.single i 1) := by
    apply (ψ : S ≃ (Fin k → ℂ)).injective
    change ψ s = ψ (∑ i : Fin k, ψ s i • ψ.symm (Pi.single i 1))
    rw [map_sum]
    conv_lhs => rw [h1]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, ψ.apply_symm_apply]
  simpa [projOfEquiv_def] using congrArg Subtype.val h2

/-- Multiplying an element $s \in S$ by $P_i$ extracts its $i$-th eigenvalue $\psi(s)_i$. -/
theorem projOfEquiv_mul_coe {S : StarSubalgebra ℂ A} {k : ℕ}
    (ψ : S ≃⋆ₐ[ℂ] (Fin k → ℂ)) (i : Fin k) (s : S) :
    projOfEquiv ψ i * (s : A) = ψ s i • projOfEquiv ψ i := by
  rw [coe_eq_sum_projOfEquiv ψ s, Finset.mul_sum, Finset.sum_eq_single i]
  · rw [Algebra.mul_smul_comm, projOfEquiv_mul_same]
  · intro j _ hji
    rw [Algebra.mul_smul_comm, projOfEquiv_mul_of_ne ψ (Ne.symm hji), smul_zero]
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

/-- For a nonzero positive element $a$ of a `FiniteDimCStarAlg`, $\mathrm{Re}(\mathrm{tr}(a)) > 0$.
-/
theorem algTrace_re_pos_of_isPositive_ne_zero [FiniteDimCStarAlg A] {a : A}
    (ha : IsPositive a) (hne : a ≠ 0) : 0 < (algTrace a).re := by
  rcases ha with ⟨b, rfl⟩
  have hnonneg := (isPositive_star_mul_self b).algTrace_nonneg
  refine lt_of_le_of_ne hnonneg.1 fun heq ↦ hne ?_
  have htr0 : algTrace (star b * b) = 0 := Complex.ext heq.symm hnonneg.2
  have hb0 : b = 0 := by
    have hvp : IsVeryProperStar A := isVeryProperStar_of_finiteDimCStarAlg A
    have hsum : ∀ k : Fin (FiniteDimCStarAlg.numBlocks A),
        (FiniteDimCStarAlg.equivMultiMatrix b k)ᴴ * FiniteDimCStarAlg.equivMultiMatrix b k = 0 := by
      have htrm : multiMatrixTrace (FiniteDimCStarAlg.equivMultiMatrix (star b * b)) = 0 := htr0
      rw [map_mul, map_star, multiMatrixTrace_apply] at htrm
      have hre : ∑ k, ((FiniteDimCStarAlg.equivMultiMatrix b k)ᴴ *
          FiniteDimCStarAlg.equivMultiMatrix b k).trace.re = 0 := by
        have h := congrArg Complex.re htrm
        change (∑ k, ((FiniteDimCStarAlg.equivMultiMatrix b k)ᴴ *
          FiniteDimCStarAlg.equivMultiMatrix b k).trace).re = Complex.re 0 at h
        rw [Complex.re_sum, Complex.zero_re] at h
        exact h
      have hnonneg_k : ∀ k ∈ Finset.univ,
          0 ≤ ((FiniteDimCStarAlg.equivMultiMatrix b k)ᴴ *
            FiniteDimCStarAlg.equivMultiMatrix b k).trace.re := fun k _ ↦ by
        have hpsd : ((FiniteDimCStarAlg.equivMultiMatrix b k)ᴴ *
            FiniteDimCStarAlg.equivMultiMatrix b k).PosSemidef :=
          Matrix.posSemidef_conjTranspose_mul_self _
        have htrp := (isPositive_matrix_iff _ |>.mpr hpsd).algTrace_nonneg.1
        rwa [algTrace_matrix_apply] at htrp
      have hzero_k := (Finset.sum_eq_zero_iff_of_nonneg hnonneg_k).mp hre
      intro k
      have hk := hzero_k k (Finset.mem_univ k)
      set M := FiniteDimCStarAlg.equivMultiMatrix b k
      have hentry : ∀ r s, M r s = 0 := by
        have hdiag : ∑ j, ∑ i, (star (M i j) * M i j).re = 0 := by
          simpa [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
            Complex.re_sum] using hk
        have hge : ∀ j ∈ Finset.univ, 0 ≤ ∑ i, (star (M i j) * M i j).re := fun j _ ↦
          Finset.sum_nonneg fun i _ ↦ (isPositive_complex_iff _).mp ⟨M i j, rfl⟩ |>.1
        have hcol := (Finset.sum_eq_zero_iff_of_nonneg hge).mp hdiag
        intro r s
        have hcol_s := hcol s (Finset.mem_univ s)
        have hge_i : ∀ i ∈ Finset.univ, 0 ≤ (star (M i s) * M i s).re := fun i _ ↦
          (isPositive_complex_iff _).mp ⟨M i s, rfl⟩ |>.1
        have hrs := (Finset.sum_eq_zero_iff_of_nonneg hge_i).mp hcol_s r (Finset.mem_univ r)
        have hsq : (M r s).re ^ 2 + (M r s).im ^ 2 = 0 := by
          simpa [Complex.star_def, Complex.mul_re, sq] using hrs
        have hre0 : (M r s).re = 0 := by
          have h1 : (M r s).re ^ 2 ≤ 0 := by linarith [sq_nonneg (M r s).im]
          exact sq_eq_zero_iff.mp (le_antisymm h1 (sq_nonneg _))
        have him0 : (M r s).im = 0 := by
          have h1 : (M r s).im ^ 2 ≤ 0 := by linarith [sq_nonneg (M r s).re]
          exact sq_eq_zero_iff.mp (le_antisymm h1 (sq_nonneg _))
        exact Complex.ext hre0 him0
      have hM0 : M = 0 := Matrix.ext hentry
      simp [M, hM0]
    have hbb : star b * b = 0 := by
      apply (FiniteDimCStarAlg.equivMultiMatrix (A := A)).toEquiv.injective
      change FiniteDimCStarAlg.equivMultiMatrix (star b * b) =
        FiniteDimCStarAlg.equivMultiMatrix 0
      ext k i j
      rw [map_mul, map_star, map_zero]
      exact congrFun (congrFun (hsum k) i) j
    exact hvp.eq_zero_of_finset_sum_star_mul_self_eq_zero {0} (fun _ ↦ b) (by simpa using hbb)
      0 (Finset.mem_singleton_self 0)
  simp [hb0]

/-- In a commutative $^*$-subalgebra $S$ of a `FiniteDimCStarAlg`, an element $s \in S$ is
positive in $S$ if and only if its coercion $(s : \mathcal{A})$ is positive in $\mathcal{A}$. -/
theorem isPositive_coe_iff_of_isCommutativeStarSubalgebra [FiniteDimCStarAlg A]
    {S : StarSubalgebra ℂ A} (hS : IsCommutativeStarSubalgebra S) (s : S) :
    IsPositive (s : A) ↔ IsPositive s := by
  constructor
  · intro hsA
    obtain ⟨k, ⟨ψ⟩⟩ := exists_starAlgEquiv_pi_complex_of_isCommutativeStarSubalgebra S hS
    rw [← isPositive_map_iff_of_starAlgEquiv ψ, isPositive_pi_complex_iff]
    intro i
    have hPpos := isPositive_projOfEquiv ψ i
    have hPne := projOfEquiv_ne_zero ψ i
    have htrP : 0 < (algTrace (projOfEquiv ψ i)).re ∧ (algTrace (projOfEquiv ψ i)).im = 0 :=
      ⟨algTrace_re_pos_of_isPositive_ne_zero hPpos hPne, hPpos.algTrace_nonneg.2⟩
    have htr := (isPositive_iff_forall_algTrace_nonneg (s : A)).mp hsA (projOfEquiv ψ i) hPpos
    rw [projOfEquiv_mul_coe ψ i s, map_smul, smul_eq_mul] at htr
    have hre : (ψ s i * algTrace (projOfEquiv ψ i)).re =
        (ψ s i).re * (algTrace (projOfEquiv ψ i)).re := by
      rw [Complex.mul_re, htrP.2, mul_zero, sub_zero]
    have him : (ψ s i * algTrace (projOfEquiv ψ i)).im =
        (ψ s i).im * (algTrace (projOfEquiv ψ i)).re := by
      rw [Complex.mul_im, htrP.2, mul_zero, zero_add]
    rw [hre, him] at htr
    exact ⟨nonneg_of_mul_nonneg_left htr.1 htrP.1,
      (mul_eq_zero.mp htr.2).resolve_right htrP.1.ne'⟩
  · rintro ⟨t, rfl⟩
    exact ⟨(t : A), rfl⟩

end CommutativeSubalgebra

/-! ### Conditional expectations, spectral decomposition, and Tomiyama bimodule identities -/

section ConditionalExpectation

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]

/-- A conditional expectation $E : \mathcal{A} \to S$ onto a $^*$-subalgebra $S \subseteq
\mathcal{A}$ is a positive unital linear map satisfying $E \circ j_S = \mathrm{id}_S$. -/
def IsConditionalExpectation (S : StarSubalgebra ℂ A) (E : A →ₗ[ℂ] S) : Prop :=
  IsPositiveMap E ∧ IsUnitalMap E ∧ ∀ s : S, E (S.subtype s) = s

/-- Characterization of `IsConditionalExpectation`. -/
theorem isConditionalExpectation_iff (S : StarSubalgebra ℂ A) (E : A →ₗ[ℂ] S) :
    IsConditionalExpectation S E ↔
      IsPositiveMap E ∧ IsUnitalMap E ∧ ∀ s : S, E (S.subtype s) = s := by exact Iff.rfl

/-- Every `TauCeti.CStarConditionalExpectation` onto a $^*$-subalgebra inclusion `S.subtype`
satisfies `IsConditionalExpectation`. -/
theorem isConditionalExpectation_of_cstarConditionalExpectation {B : Type*}
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (S : StarSubalgebra ℂ B) [IsClosed (S : Set B)] [PartialOrder S] [StarOrderedRing S]
    (E : TauCeti.CStarConditionalExpectation S.subtype) :
    IsConditionalExpectation S E.toLinearMap := by
  exact ⟨isPositiveMap_of_positiveLinearMap E.toPositiveLinearMap, E.map_one', E.map_inclusion⟩

/-- Cauchy–Schwarz kernel vanishing for positive linear functionals: if $\varphi : \mathcal{A} \to
\mathbb{C}$ is positive and $\varphi(b^\dagger b) = 0$, then $\varphi(a b) = 0$ for every
$a \in \mathcal{A}$. -/
theorem apply_mul_eq_zero_of_apply_star_mul_self_eq_zero {φ : A →ₗ[ℂ] ℂ} (hφ : IsPositiveMap φ)
    {b : A} (hb : φ (star b * b) = 0) (a : A) : φ (a * b) = 0 := by
  have hsa : IsSelfAdjointMap φ := hφ.isSelfAdjointMap
  set z : ℂ := φ (a * b)
  have hba : φ (star b * star a) = star z := by
    simpa [z, star_mul] using hsa (a * b)
  have hlin : ∀ r : ℝ, 0 ≤ (φ (star (star a) * star a)).re - 2 * r * (z.re ^ 2 + z.im ^ 2) := by
    intro r
    let t : ℂ := -(r : ℂ) * star z
    have hpos := (isPositive_complex_iff _).mp
      (hφ _ (isPositive_star_mul_self (star a + t • b)))
    have hexp : star (star a + t • b) * (star a + t • b) =
        star (star a) * star a + star t • (star b * star a) + t • (a * b) +
          (star t * t) • (star b * b) := by
      simp only [star_add, star_smul, star_star, add_mul, mul_add, Algebra.smul_mul_assoc,
        Algebra.mul_smul_comm]
      rw [smul_add, smul_smul, mul_comm t (star t)]
      abel
    rw [hexp, map_add, map_add, map_add, map_smul, map_smul, map_smul, hb, smul_zero, add_zero,
      hba] at hpos
    have hre : (φ (star (star a) * star a) + star t • star z + t • z).re =
        (φ (star (star a) * star a)).re - 2 * r * (z.re ^ 2 + z.im ^ 2) := by
      have hts : star t * star z = -(r : ℂ) * (z * star z) := by
        simp only [t, star_mul', star_neg, Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
        ring
      have htz : t * z = -(r : ℂ) * (z * star z) := by
        simp only [t, Complex.star_def]
        ring
      have hzz : z * star z = ((z.re ^ 2 + z.im ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj]
        norm_cast
        simp [Complex.normSq_apply, sq]
      change (φ (star (star a) * star a) + star t * star z + t * z).re = _
      rw [hts, htz, hzz]
      simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
        Complex.ofReal_im]
      ring
    linarith [hpos.1]
  have hsq : z.re ^ 2 + z.im ^ 2 = 0 := by
    by_contra hne
    have hpos : 0 < z.re ^ 2 + z.im ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hne)
    let r : ℝ := ((φ (star (star a) * star a)).re + 1) / (2 * (z.re ^ 2 + z.im ^ 2))
    have h1 := hlin r
    have hmul : 2 * r * (z.re ^ 2 + z.im ^ 2) = (φ (star (star a) * star a)).re + 1 := by
      dsimp [r]; field_simp [hpos.ne']
    linarith
  have hre0 : z.re = 0 := by
    have h1 : z.re ^ 2 ≤ 0 := by linarith [sq_nonneg z.im]
    exact sq_eq_zero_iff.mp (le_antisymm h1 (sq_nonneg _))
  have him0 : z.im = 0 := by
    have h1 : z.im ^ 2 ≤ 0 := by linarith [sq_nonneg z.re]
    exact sq_eq_zero_iff.mp (le_antisymm h1 (sq_nonneg _))
  exact Complex.ext hre0 him0

/-- Left Cauchy–Schwarz kernel vanishing for positive linear functionals: if $\varphi(b^\dagger b)
= 0$, then $\varphi(b^\dagger a) = 0$ for every $a \in \mathcal{A}$. -/
theorem apply_star_mul_eq_zero_of_apply_star_mul_self_eq_zero {φ : A →ₗ[ℂ] ℂ}
    (hφ : IsPositiveMap φ) {b : A} (hb : φ (star b * b) = 0) (a : A) : φ (star b * a) = 0 := by
  have h1 := apply_mul_eq_zero_of_apply_star_mul_self_eq_zero hφ hb (star a)
  have h2 := hφ.isSelfAdjointMap (star a * b)
  rw [star_mul, star_star, h1, star_zero] at h2
  exact h2

/-- The $i$-th coordinate functional $\varphi_i : \mathcal{A} \to \mathbb{C}$ of a conditional
expectation $E : \mathcal{A} \to S$ relative to $\psi : S \simeq_{\star} \mathbb{C}^k$. -/
def coordFuncOfEquiv {S : StarSubalgebra ℂ A} {k : ℕ} (ψ : S ≃⋆ₐ[ℂ] (Fin k → ℂ))
    (E : A →ₗ[ℂ] S) (i : Fin k) : A →ₗ[ℂ] ℂ :=
  LinearMap.proj i ∘ₗ ψ.toAlgEquiv.toLinearMap ∘ₗ E

/-- Evaluating `coordFuncOfEquiv ψ E i` at $a$ yields $(\psi(E(a)))_i$. -/
theorem coordFuncOfEquiv_apply {S : StarSubalgebra ℂ A} {k : ℕ} (ψ : S ≃⋆ₐ[ℂ] (Fin k → ℂ))
    (E : A →ₗ[ℂ] S) (i : Fin k) (a : A) :
    coordFuncOfEquiv ψ E i a = ψ (E a) i := by rfl

/-- Each coordinate functional $\varphi_i$ of a conditional expectation is a state. -/
theorem isState_coordFuncOfEquiv {S : StarSubalgebra ℂ A} {k : ℕ} (ψ : S ≃⋆ₐ[ℂ] (Fin k → ℂ))
    {E : A →ₗ[ℂ] S} (hE : IsConditionalExpectation S E) (i : Fin k) :
    IsState (coordFuncOfEquiv ψ E i) := by
  refine ⟨fun a ha ↦ ?_, ?_⟩
  · have hpos : IsPositive (ψ (E a)) := (isPositive_map_iff_of_starAlgEquiv ψ (E a)).mpr (hE.1 a ha)
    rw [coordFuncOfEquiv_apply]
    exact (isPositive_complex_iff _).mpr ((isPositive_pi_complex_iff _).mp hpos i)
  · rw [isUnitalMap_iff, coordFuncOfEquiv_apply, hE.2.1, map_one, Pi.one_apply]

/-- Evaluating $\varphi_i$ on the minimal projection $P_j$ gives $\delta_{ij}$. -/
theorem coordFuncOfEquiv_projOfEquiv {S : StarSubalgebra ℂ A} {k : ℕ} (ψ : S ≃⋆ₐ[ℂ] (Fin k → ℂ))
    {E : A →ₗ[ℂ] S} (hE : IsConditionalExpectation S E) (i j : Fin k) :
    coordFuncOfEquiv ψ E i (projOfEquiv ψ j) = if i = j then 1 else 0 := by
  rw [coordFuncOfEquiv_apply, projOfEquiv_def]
  have hret := hE.2.2 (ψ.symm (Pi.single j 1))
  change ψ (E (S.subtype (ψ.symm (Pi.single j 1)))) i = _
  rw [hret, ψ.apply_symm_apply, Pi.single_apply]

/-- Support localization of $\varphi_i$: $\varphi_i(a P_i) = \varphi_i(a)$. -/
theorem coordFuncOfEquiv_mul_proj {S : StarSubalgebra ℂ A} {k : ℕ} (ψ : S ≃⋆ₐ[ℂ] (Fin k → ℂ))
    {E : A →ₗ[ℂ] S} (hE : IsConditionalExpectation S E) (i : Fin k) (a : A) :
    coordFuncOfEquiv ψ E i (a * projOfEquiv ψ i) = coordFuncOfEquiv ψ E i a := by
  let q : A := 1 - projOfEquiv ψ i
  have hq : star q * q = q := by
    simp only [q, star_sub, star_one, star_projOfEquiv, sub_mul, mul_sub, one_mul, mul_one,
      projOfEquiv_mul_same]
    abel
  have hφq : coordFuncOfEquiv ψ E i (star q * q) = 0 := by
    rw [hq, map_sub, (isState_coordFuncOfEquiv ψ hE i).2, coordFuncOfEquiv_projOfEquiv ψ hE,
      ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl), sub_self]
  have h0 := apply_mul_eq_zero_of_apply_star_mul_self_eq_zero
    (isState_coordFuncOfEquiv ψ hE i).1 hφq a
  rw [show a * q = a - a * projOfEquiv ψ i by simp [q, mul_sub], map_sub, sub_eq_zero] at h0
  exact h0.symm

/-- Left support localization of $\varphi_i$: $\varphi_i(P_i a) = \varphi_i(a)$. -/
theorem coordFuncOfEquiv_proj_mul {S : StarSubalgebra ℂ A} {k : ℕ} (ψ : S ≃⋆ₐ[ℂ] (Fin k → ℂ))
    {E : A →ₗ[ℂ] S} (hE : IsConditionalExpectation S E) (i : Fin k) (a : A) :
    coordFuncOfEquiv ψ E i (projOfEquiv ψ i * a) = coordFuncOfEquiv ψ E i a := by
  let q : A := 1 - projOfEquiv ψ i
  have hqstar : star q = q := by simp [q]
  have hq : star q * q = q := by
    rw [hqstar]; simp only [q, sub_mul, mul_sub, one_mul, mul_one, projOfEquiv_mul_same]; abel
  have hφq : coordFuncOfEquiv ψ E i (star q * q) = 0 := by
    rw [hq, map_sub, (isState_coordFuncOfEquiv ψ hE i).2, coordFuncOfEquiv_projOfEquiv ψ hE,
      ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl), sub_self]
  have h0 := apply_star_mul_eq_zero_of_apply_star_mul_self_eq_zero
    (isState_coordFuncOfEquiv ψ hE i).1 hφq a
  rw [hqstar, show q * a = a - projOfEquiv ψ i * a by simp [q, sub_mul], map_sub,
    sub_eq_zero] at h0
  exact h0.symm

/-- Two-sided support localization of $\varphi_i$: $\varphi_i(P_i a P_i) = \varphi_i(a)$. -/
theorem coordFuncOfEquiv_proj_mul_proj {S : StarSubalgebra ℂ A} {k : ℕ} (ψ : S ≃⋆ₐ[ℂ] (Fin k → ℂ))
    {E : A →ₗ[ℂ] S} (hE : IsConditionalExpectation S E) (i : Fin k) (a : A) :
    coordFuncOfEquiv ψ E i (projOfEquiv ψ i * a * projOfEquiv ψ i) =
      coordFuncOfEquiv ψ E i a := by
  rw [coordFuncOfEquiv_mul_proj ψ hE i, coordFuncOfEquiv_proj_mul ψ hE i]

/-- Explicit projection-support expansion of a conditional expectation into a commutative
$C^*$-subalgebra: $E(a) = \sum_i \varphi_i(P_i a P_i) P_i$. -/
theorem coe_apply_eq_sum_coordFuncOfEquiv {S : StarSubalgebra ℂ A} {k : ℕ}
    (ψ : S ≃⋆ₐ[ℂ] (Fin k → ℂ)) {E : A →ₗ[ℂ] S} (hE : IsConditionalExpectation S E) (a : A) :
    (E a : A) = ∑ i : Fin k,
      coordFuncOfEquiv ψ E i (projOfEquiv ψ i * a * projOfEquiv ψ i) • projOfEquiv ψ i := by
  rw [coe_eq_sum_projOfEquiv ψ (E a)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [coordFuncOfEquiv_proj_mul_proj ψ hE i a, coordFuncOfEquiv_apply]

/-- Density-matrix support properties of $\sigma_i := \mathscr{D}[\varphi_i]$: $\sigma_i$ is
positive, unit-trace, and supported on $P_i \mathcal{A} P_i$. -/
theorem functionalDensity_coordFuncOfEquiv_spec [FiniteDimCStarAlg A]
    {S : StarSubalgebra ℂ A} {k : ℕ} (ψ : S ≃⋆ₐ[ℂ] (Fin k → ℂ))
    {E : A →ₗ[ℂ] S} (hE : IsConditionalExpectation S E) (i : Fin k) :
    let σ := functionalDensity (coordFuncOfEquiv ψ E i)
    IsPositive σ ∧ algTrace σ = 1 ∧ projOfEquiv ψ i * σ = σ ∧ σ * projOfEquiv ψ i = σ ∧
      projOfEquiv ψ i * σ * projOfEquiv ψ i = σ := by
  intro σ
  have hst := (isState_iff_functionalDensity _).mp (isState_coordFuncOfEquiv ψ hE i)
  have hL : projOfEquiv ψ i * σ = σ := by
    apply eq_of_forall_algTrace_mul_right_eq
    intro a
    rw [mul_assoc, algTrace_mul_comm (projOfEquiv ψ i), mul_assoc, algTrace_functionalDensity_mul,
      algTrace_functionalDensity_mul, coordFuncOfEquiv_mul_proj ψ hE i]
  have hR : σ * projOfEquiv ψ i = σ := by
    apply eq_of_forall_algTrace_mul_right_eq
    intro a
    rw [mul_assoc, algTrace_functionalDensity_mul, algTrace_functionalDensity_mul,
      coordFuncOfEquiv_proj_mul ψ hE i]
  exact ⟨hst.1, hst.2, hL, hR, by rw [hL, hR]⟩

/-- Density expansion of a conditional expectation into a commutative $C^*$-subalgebra:
$E(a) = \sum_i \mathrm{tr}(\sigma_i a) P_i$. -/
theorem coe_apply_eq_sum_algTrace_density [FiniteDimCStarAlg A]
    {S : StarSubalgebra ℂ A} {k : ℕ} (ψ : S ≃⋆ₐ[ℂ] (Fin k → ℂ))
    (E : A →ₗ[ℂ] S) (a : A) :
    (E a : A) = ∑ i : Fin k,
      algTrace (functionalDensity (coordFuncOfEquiv ψ E i) * a) • projOfEquiv ψ i := by
  rw [coe_eq_sum_projOfEquiv ψ (E a)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [algTrace_functionalDensity_mul, coordFuncOfEquiv_apply]

/-- Elementary Tomiyama right bimodule identity: every conditional expectation $E : \mathcal{A}
\to S$ onto a commutative $^*$-subalgebra of a `FiniteDimCStarAlg` satisfies
$E(a s) = E(a) s$ for all $a \in \mathcal{A}$ and $s \in S$. -/
theorem IsConditionalExpectation.map_mul_right_of_isCommutativeStarSubalgebra [FiniteDimCStarAlg A]
    {S : StarSubalgebra ℂ A} (hS : IsCommutativeStarSubalgebra S) {E : A →ₗ[ℂ] S}
    (hE : IsConditionalExpectation S E) (a : A) (s : S) :
    E (a * (s : A)) = E a * s := by
  obtain ⟨k, ⟨ψ⟩⟩ := exists_starAlgEquiv_pi_complex_of_isCommutativeStarSubalgebra S hS
  apply Subtype.ext
  change (E (a * (s : A)) : A) = (E a : A) * (s : A)
  rw [coe_eq_sum_projOfEquiv ψ (E (a * (s : A))), coe_eq_sum_projOfEquiv ψ (E a), Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Algebra.smul_mul_assoc, projOfEquiv_mul_coe ψ i s, smul_smul, mul_comm]
  congr 1
  rw [← coordFuncOfEquiv_apply ψ E i (a * (s : A)), ← coordFuncOfEquiv_apply ψ E i a,
    ← coordFuncOfEquiv_mul_proj ψ hE i (a * (s : A)), mul_assoc,
    show (s : A) * projOfEquiv ψ i = projOfEquiv ψ i * (s : A) from
      hS.mul_comm s.2 (projOfEquiv_mem ψ i),
    projOfEquiv_mul_coe ψ i s, Algebra.mul_smul_comm, map_smul, smul_eq_mul,
    coordFuncOfEquiv_mul_proj ψ hE i]

/-- Elementary Tomiyama left bimodule identity: every conditional expectation $E : \mathcal{A}
\to S$ onto a commutative $^*$-subalgebra of a `FiniteDimCStarAlg` satisfies
$E(s a) = s E(a)$ for all $a \in \mathcal{A}$ and $s \in S$. -/
theorem IsConditionalExpectation.map_mul_left_of_isCommutativeStarSubalgebra [FiniteDimCStarAlg A]
    {S : StarSubalgebra ℂ A} (hS : IsCommutativeStarSubalgebra S) {E : A →ₗ[ℂ] S}
    (hE : IsConditionalExpectation S E) (s : S) (a : A) :
    E ((s : A) * a) = s * E a := by
  have hsa : IsSelfAdjointMap E := hE.1.isSelfAdjointMap
  apply star_injective
  rw [← hsa, star_mul, show star (s : A) = ((star s : S) : A) from rfl,
    hE.map_mul_right_of_isCommutativeStarSubalgebra hS (star a) (star s),
    hsa a, star_mul]

/-- Bridge to `PaperLib`'s `StarSubalgebra.IsConditionalExpectation`: every conditional
expectation onto a commutative $^*$-subalgebra of a `FiniteDimCStarAlg` yields an algebraic
bimodular conditional expectation `S.IsConditionalExpectation (S.subtype.toLinearMap ∘ₗ E)`. -/
theorem IsConditionalExpectation.starSubalgebra_isConditionalExpectation [FiniteDimCStarAlg A]
    {S : StarSubalgebra ℂ A} (hS : IsCommutativeStarSubalgebra S) {E : A →ₗ[ℂ] S}
    (hE : IsConditionalExpectation S E) :
    S.IsConditionalExpectation (S.subtype.toAlgHom.toLinearMap ∘ₗ E) := by
  refine ⟨?_, fun x ↦ (E x).2, fun x ↦ ?_, ?_⟩
  · simp [show E 1 = 1 from hE.2.1]
  · simp [hE.1.isSelfAdjointMap x]
  · intro a ha x b hb
    have hL := hE.map_mul_left_of_isCommutativeStarSubalgebra hS ⟨a, ha⟩ (x * b)
    have hR := hE.map_mul_right_of_isCommutativeStarSubalgebra hS x ⟨b, hb⟩
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, StarAlgHom.coe_toAlgHom]
    change S.subtype (E (a * x * b)) = a * S.subtype (E x) * b
    have hassoc : a * x * b = ((⟨a, ha⟩ : S) : A) * (x * ((⟨b, hb⟩ : S) : A)) := by
      simp [mul_assoc]
    rw [hassoc, hL, hR]
    simp only [StarSubalgebra.coe_subtype, S.coe_mul, mul_assoc]

/-- Bridge to `TauCeti.CStarConditionalExpectation`: on a finite-dimensional Mathlib
`CStarAlgebra`, any `IsConditionalExpectation` onto a commutative $^*$-subalgebra defines a
`TauCeti.CStarConditionalExpectation S.subtype`. -/
def IsConditionalExpectation.toCStarConditionalExpectation {B : Type*}
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [FiniteDimensional ℂ B]
    ⦃S : StarSubalgebra ℂ B⦄ [IsClosed (SetLike.coe S)] [PartialOrder S] [StarOrderedRing S]
    (hS : IsCommutativeStarSubalgebra S) {E : B →ₗ[ℂ] S} (hE : IsConditionalExpectation S E) :
    TauCeti.CStarConditionalExpectation S.subtype :=
  let _ : FiniteDimCStarAlg B := FiniteDimCStarAlg.ofCStarAlgebra B
  { toPositiveLinearMap := PositiveLinearMap.mk₀ E fun b hb ↦ by
      rw [← isPositive_iff_nonneg_of_cstarAlgebra] at hb ⊢
      exact hE.1 b hb
    map_one' := hE.2.1
    map_mul_left' := fun s b ↦ hE.map_mul_left_of_isCommutativeStarSubalgebra hS s b
    map_mul_right' := fun b s ↦ hE.map_mul_right_of_isCommutativeStarSubalgebra hS b s }

end ConditionalExpectation

/-! ### Classical models, compositionality, and the classical-limit theorem -/

section ClassicalModelSection

variable {A B C Z : Type*}
  [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
  [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  [Ring C] [StarRing C] [Algebra ℂ C] [StarModule ℂ C]
  [Ring Z] [Algebra ℂ Z]

/-- A classical model for a pair $(F, \omega)$ with $F : \mathcal{B} \to \mathcal{A}$ and
$\omega : \mathcal{A} \to \mathcal{Z}$. -/
structure ClassicalModel (F : B →ₗ[ℂ] A) (ω : A →ₗ[ℂ] Z) where
  /-- Commutative $C^*$-subalgebra $\mathcal{A}_{\mathrm{cl}} \subseteq \mathcal{A}$. -/
  A_cl : StarSubalgebra ℂ A
  /-- Commutative $C^*$-subalgebra $\mathcal{B}_{\mathrm{cl}} \subseteq \mathcal{B}$. -/
  B_cl : StarSubalgebra ℂ B
  /-- Commutativity of $\mathcal{A}_{\mathrm{cl}}$. -/
  hA_comm : IsCommutativeStarSubalgebra A_cl
  /-- Commutativity of $\mathcal{B}_{\mathrm{cl}}$. -/
  hB_comm : IsCommutativeStarSubalgebra B_cl
  /-- Classical channel $F_{\mathrm{cl}} : \mathcal{B}_{\mathrm{cl}} \to
  \mathcal{A}_{\mathrm{cl}}$. -/
  F_cl : B_cl →ₗ[ℂ] A_cl
  /-- Conditional expectation $E_{\mathcal{A}} : \mathcal{A} \to \mathcal{A}_{\mathrm{cl}}$. -/
  E_A : A →ₗ[ℂ] A_cl
  /-- Conditional expectation $E_{\mathcal{B}} : \mathcal{B} \to \mathcal{B}_{\mathrm{cl}}$. -/
  E_B : B →ₗ[ℂ] B_cl
  /-- $E_{\mathcal{A}}$ is a conditional expectation onto $\mathcal{A}_{\mathrm{cl}}$. -/
  hEA : IsConditionalExpectation A_cl E_A
  /-- $E_{\mathcal{B}}$ is a conditional expectation onto $\mathcal{B}_{\mathrm{cl}}$. -/
  hEB : IsConditionalExpectation B_cl E_B
  /-- State/channel preservation on $\mathcal{A}$: $\omega_{\restriction} \circ E_{\mathcal{A}}
  = \omega$. -/
  omega_eq : (ω ∘ₗ A_cl.subtype.toAlgHom.toLinearMap) ∘ₗ E_A = ω
  /-- State/channel preservation on $\mathcal{B}$: $(\omega \circ F)_{\restriction} \circ
  E_{\mathcal{B}} = \omega \circ F$. -/
  omega_comp_F_eq : ((ω ∘ₗ F) ∘ₗ B_cl.subtype.toAlgHom.toLinearMap) ∘ₗ E_B = ω ∘ₗ F
  /-- Factorization of $F$ through the classical channel:
  $F = j_{\mathcal{A}} \circ F_{\mathrm{cl}} \circ E_{\mathcal{B}}$. -/
  F_eq : A_cl.subtype.toAlgHom.toLinearMap ∘ₗ F_cl ∘ₗ E_B = F

/-- Construct a `ClassicalModel F ω` without supplying the redundant compatibility equation
$(\omega \circ F)_{\restriction} \circ E_{\mathcal{B}} = \omega \circ F$, which follows
automatically from $F = j_{\mathcal{A}} \circ F_{\mathrm{cl}} \circ E_{\mathcal{B}}$ and the
retraction property
$E_{\mathcal{B}} \circ j_{\mathcal{B}} = \mathrm{id}_{\mathcal{B}_{\mathrm{cl}}}$. -/
@[expose]
def ClassicalModel.ofFactor {F : B →ₗ[ℂ] A} {ω : A →ₗ[ℂ] Z}
    (A_cl : StarSubalgebra ℂ A) (B_cl : StarSubalgebra ℂ B)
    (hA_comm : IsCommutativeStarSubalgebra A_cl) (hB_comm : IsCommutativeStarSubalgebra B_cl)
    (F_cl : B_cl →ₗ[ℂ] A_cl) (E_A : A →ₗ[ℂ] A_cl) (E_B : B →ₗ[ℂ] B_cl)
    (hEA : IsConditionalExpectation A_cl E_A) (hEB : IsConditionalExpectation B_cl E_B)
    (hω : (ω ∘ₗ A_cl.subtype.toAlgHom.toLinearMap) ∘ₗ E_A = ω)
    (hF : A_cl.subtype.toAlgHom.toLinearMap ∘ₗ F_cl ∘ₗ E_B = F) :
    ClassicalModel F ω where
  A_cl := A_cl
  B_cl := B_cl
  hA_comm := hA_comm
  hB_comm := hB_comm
  F_cl := F_cl
  E_A := E_A
  E_B := E_B
  hEA := hEA
  hEB := hEB
  omega_eq := hω
  omega_comp_F_eq := by
    ext b
    change ω (F (B_cl.subtype (E_B b))) = ω (F b)
    have hFb : F (B_cl.subtype (E_B b)) = F b := by
      have h1 := congrArg (fun f : B →ₗ[ℂ] A ↦ f (B_cl.subtype (E_B b))) hF
      have h2 := congrArg (fun f : B →ₗ[ℂ] A ↦ f b) hF
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, StarAlgHom.coe_toAlgHom] at h1 h2
      rw [← h1, ← h2, hEB.2.2 (E_B b)]
    rw [hFb]
  F_eq := hF

/-- A pair $(F, \omega)$ is *effectively classical* (or *has a classical model*) if there exists a
`ClassicalModel F ω`. -/
def IsEffectivelyClassical (F : B →ₗ[ℂ] A) (ω : A →ₗ[ℂ] Z) : Prop :=
  Nonempty (ClassicalModel F ω)

/-- Characterization of `IsEffectivelyClassical`. -/
theorem isEffectivelyClassical_iff (F : B →ₗ[ℂ] A) (ω : A →ₗ[ℂ] Z) :
    IsEffectivelyClassical F ω ↔ Nonempty (ClassicalModel F ω) := by exact Iff.rfl

/-- Composition of classical models: if $(F, \omega)$ and $(G, \omega \circ F)$ have classical
models sharing the same intermediate commutative subalgebra $\mathcal{B}_{\mathrm{cl}}$ (with
possibly distinct conditional expectations $E_{\mathcal{B}}$ and $E'_{\mathcal{B}}$), then
$(F \circ G, \omega)$ has a classical model with classical map
$F_{\mathrm{cl}} \circ G_{\mathrm{cl}}$ and conditional expectations
$(E_{\mathcal{A}}, E_{\mathcal{C}})$. -/
@[expose]
def ClassicalModel.comp {F : B →ₗ[ℂ] A} {G : C →ₗ[ℂ] B} {ω : A →ₗ[ℂ] Z}
    (M₁ : ClassicalModel F ω) (M₂ : ClassicalModel G (ω ∘ₗ F))
    (hB : M₂.A_cl = M₁.B_cl) : ClassicalModel (F ∘ₗ G) ω :=
  let isoB : (M₂.A_cl : Type _) ≃ₗ[ℂ] (M₁.B_cl : Type _) :=
    { toFun := fun x ↦ ⟨x.1, hB ▸ x.2⟩
      invFun := fun y ↦ ⟨y.1, hB.symm ▸ y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  ClassicalModel.ofFactor M₁.A_cl M₂.B_cl M₁.hA_comm M₂.hB_comm
    (M₁.F_cl ∘ₗ isoB.toLinearMap ∘ₗ M₂.F_cl)
    M₁.E_A M₂.E_B M₁.hEA M₂.hEB M₁.omega_eq <| by
      ext c
      have hG : G c = M₂.A_cl.subtype (M₂.F_cl (M₂.E_B c)) := by
        simpa using congrArg (fun f : C →ₗ[ℂ] B ↦ f c) M₂.F_eq.symm
      have hF : ∀ b : B, F b = M₁.A_cl.subtype (M₁.F_cl (M₁.E_B b)) := fun b ↦ by
        simpa using congrArg (fun f : B →ₗ[ℂ] A ↦ f b) M₁.F_eq.symm
      have hsub : M₁.B_cl.subtype (isoB (M₂.F_cl (M₂.E_B c))) = G c := by
        rw [hG]
        rfl
      have hEB_id : M₁.E_B (G c) = isoB (M₂.F_cl (M₂.E_B c)) := by
        have := M₁.hEB.2.2 (isoB (M₂.F_cl (M₂.E_B c)))
        rwa [hsub] at this
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, StarAlgHom.coe_toAlgHom,
        LinearEquiv.coe_toLinearMap]
      rw [← hEB_id, ← hF (G c)]

/-- Existence form of composition of classical models: if $(F, \omega)$ and $(G, \omega \circ F)$
have classical models with a common intermediate commutative subalgebra, then $(F \circ G, \omega)$
is effectively classical. -/
theorem IsEffectivelyClassical.comp {F : B →ₗ[ℂ] A} {G : C →ₗ[ℂ] B} {ω : A →ₗ[ℂ] Z}
    (M₁ : ClassicalModel F ω) (M₂ : ClassicalModel G (ω ∘ₗ F))
    (hB : M₂.A_cl = M₁.B_cl) : IsEffectivelyClassical (F ∘ₗ G) ω := by
  exact ⟨M₁.comp M₂ hB⟩

/-- Classical-limit bloom commutation: if $(F, \omega)$ is effectively classical, then
$\omega \circ \overline{\mathrm{bloom}}_F = \omega \circ \mathrm{bloom}_F$. -/
theorem comp_swappedBloom_eq_comp_bloom_of_isEffectivelyClassical [FiniteDimCStarAlg A]
    {F : B →ₗ[ℂ] A} {ω : A →ₗ[ℂ] Z} (h : IsEffectivelyClassical F ω) :
    ω ∘ₗ swappedBloom F = ω ∘ₗ bloom F := by
  rcases h with ⟨M⟩
  apply TensorProduct.ext'
  intro a b
  simp only [LinearMap.comp_apply, swappedBloom_tmul, bloom_tmul]
  let x : M.A_cl := M.F_cl (M.E_B b)
  have hFb : F b = (x : A) := by
    simpa [x] using congrArg (fun f : B →ₗ[ℂ] A ↦ f b) M.F_eq.symm
  have hω : ∀ y : A, ω y = ω (M.A_cl.subtype (M.E_A y)) := fun y ↦ by
    simpa using congrArg (fun f : A →ₗ[ℂ] Z ↦ f y) M.omega_eq.symm
  rw [hFb, hω ((x : A) * a), hω (a * (x : A))]
  have hL := M.hEA.map_mul_left_of_isCommutativeStarSubalgebra M.hA_comm x a
  have hR := M.hEA.map_mul_right_of_isCommutativeStarSubalgebra M.hA_comm a x
  change ω (M.A_cl.subtype (M.E_A ((x : A) * a))) = ω (M.A_cl.subtype (M.E_A (a * (x : A))))
  rw [hL, hR, M.hA_comm x (M.E_A a)]

end ClassicalModelSection

private def diagSubalg2 : StarSubalgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ) where
  carrier := {M | ∀ i j : Fin 2, i ≠ j → M i j = 0}
  mul_mem' := fun {a b} ha hb i j hij ↦ by
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp_all
  one_mem' := fun _ _ hij ↦ Matrix.one_apply_ne hij
  add_mem' := fun {a b} ha hb i j hij ↦ by simp [ha i j hij, hb i j hij]
  zero_mem' := fun _ _ _ ↦ rfl
  algebraMap_mem' := fun _ _ _ hij ↦ by simp [Algebra.algebraMap_eq_smul_one, hij]
  star_mem' := fun {a} ha i j hij ↦ by
    change star (a j i) = 0
    rw [ha j i hij.symm, star_zero]

private def diagPinch2 : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] diagSubalg2 where
  toFun M :=
    ⟨Matrix.diagonal (Matrix.diag M), fun _ _ hij ↦ Matrix.diagonal_apply_ne _ hij⟩
  map_add' _ _ := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_smul' _ _ := by ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma diagPinch2_isConditionalExpectation :
    IsConditionalExpectation diagSubalg2 diagPinch2 := by
  refine ⟨?_, ?_, ?_⟩
  · rintro _ ⟨A, rfl⟩
    let r0 : ℝ := Complex.normSq (A 0 0) + Complex.normSq (A 1 0)
    let r1 : ℝ := Complex.normSq (A 0 1) + Complex.normSq (A 1 1)
    have hr0 : 0 ≤ r0 := add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
    have hr1 : 0 ≤ r1 := add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
    let d : diagSubalg2 :=
      ⟨Matrix.diagonal ![(Real.sqrt r0 : ℂ), (Real.sqrt r1 : ℂ)],
        fun _ _ hij ↦ Matrix.diagonal_apply_ne _ hij⟩
    refine ⟨d, ?_⟩
    ext i j
    change Matrix.diagonal (Matrix.diag (Aᴴ * A)) i j = (d.1ᴴ * d.1) i j
    have hns : ∀ z : ℂ, (starRingEnd ℂ) z * z = (Complex.normSq z : ℂ) := fun z ↦ by
      rw [mul_comm, Complex.mul_conj]
    fin_cases i <;> fin_cases j
    · change (Aᴴ * A) 0 0 = (d.1ᴴ * d.1) 0 0
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, d,
        Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne _ (by decide : (1 : Fin 2) ≠ 0),
        Matrix.cons_val_zero, Complex.star_def, hns, Complex.normSq_ofReal, Complex.normSq_zero,
        Real.mul_self_sqrt hr0, r0, Complex.ofReal_add, Complex.ofReal_zero, add_zero]
    · change (0 : ℂ) = (d.1ᴴ * d.1) 0 1
      simp [d, Matrix.mul_apply, Fin.sum_univ_two]
    · change (0 : ℂ) = (d.1ᴴ * d.1) 1 0
      simp [d, Matrix.mul_apply, Fin.sum_univ_two]
    · change (Aᴴ * A) 1 1 = (d.1ᴴ * d.1) 1 1
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, d,
        Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 2) ≠ 1),
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Complex.star_def, hns,
        Complex.normSq_ofReal, Complex.normSq_zero, Real.mul_self_sqrt hr1, r1,
        Complex.ofReal_add, Complex.ofReal_zero, zero_add]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [diagPinch2]
  · intro x
    ext i j
    change Matrix.diagonal (Matrix.diag x.1) i j = x.1 i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.diagonal_apply_ne _ hij, x.2 i j hij]

private def constDiagChannel2 : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun M := Matrix.diagonal ![M 0 0, M 0 0]
  map_add' _ _ := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_smul' _ _ := by ext i j; fin_cases i <;> fin_cases j <;> simp

private def swapDiagChannel2 : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun M := Matrix.diagonal ![M 1 1, M 0 0]
  map_add' _ _ := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_smul' _ _ := by ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma isPositive_conj_matrix2 (K M : Matrix (Fin 2) (Fin 2) ℂ) (hM : IsPositive M) :
    IsPositive (Kᴴ * M * K) := by
  rcases hM with ⟨A, rfl⟩
  refine ⟨A * K, ?_⟩
  change Kᴴ * (Aᴴ * A) * K = (A * K)ᴴ * (A * K)
  rw [Matrix.conjTranspose_mul]
  simp [Matrix.mul_assoc]

/-- Counterexample to the reversed composition order $(G \circ F, \omega)$ on
$\mathcal{A} = \mathcal{B} = \mathcal{C} = \mathbb{M}_2(\mathbb{C})$: there exist a faithful
state $\omega$, positive unital maps
$F, G : \mathbb{M}_2(\mathbb{C}) \to \mathbb{M}_2(\mathbb{C})$, and classical models $M_1$ of
$(F, \omega)$ and $M_2$ of $(G, \omega \circ F)$ sharing the same commutative $C^*$-subalgebra and
conditional expectation such that
$j_{\mathcal{A}} \circ (F_{\mathrm{cl}} \circ G_{\mathrm{cl}}) \circ E_{\mathcal{C}} = F \circ G
\ne G \circ F$; hence $(F_{\mathrm{cl}} \circ G_{\mathrm{cl}}, E_{\mathcal{A}}, E_{\mathcal{C}})$
is not a classical model of $(G \circ F, \omega)$. -/
theorem counterexample_classicalModel_comp_reversed :
    ∃ (F G : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
      (ω : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] ℂ)
      (M₁ : ClassicalModel F ω) (M₂ : ClassicalModel G (ω ∘ₗ F))
      (hB : M₂.A_cl = M₁.B_cl),
      IsState ω ∧ IsPositiveMap F ∧ IsUnitalMap F ∧ IsPositiveMap G ∧ IsUnitalMap G ∧
      M₁.A_cl.subtype.toAlgHom.toLinearMap ∘ₗ (M₁.comp M₂ hB).F_cl ∘ₗ M₂.E_B = F ∘ₗ G ∧
      M₁.A_cl.subtype.toAlgHom.toLinearMap ∘ₗ (M₁.comp M₂ hB).F_cl ∘ₗ M₂.E_B ≠ G ∘ₗ F := by
  have hD_comm : IsCommutativeStarSubalgebra diagSubalg2 := by
    intro a b
    ext i j
    change (a.1 * b.1) i j = (b.1 * a.1) i j
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      simp [a.2 0 1 (by decide), a.2 1 0 (by decide), b.2 0 1 (by decide), b.2 1 0 (by decide),
        mul_comm]
  have hF_pos : IsPositiveMap constDiagChannel2 := fun M hM ↦ by
    have hdecomp : constDiagChannel2 M =
        (Matrix.single 0 0 (1 : ℂ))ᴴ * M * Matrix.single 0 0 1 +
        (Matrix.single 0 1 (1 : ℂ))ᴴ * M * Matrix.single 0 1 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [constDiagChannel2, Matrix.mul_apply, Matrix.single]
    rw [hdecomp]
    exact (isPositive_conj_matrix2 _ M hM).add (isPositive_conj_matrix2 _ M hM)
  have hG_pos : IsPositiveMap swapDiagChannel2 := fun M hM ↦ by
    have hdecomp : swapDiagChannel2 M =
        (Matrix.single 1 0 (1 : ℂ))ᴴ * M * Matrix.single 1 0 1 +
        (Matrix.single 0 1 (1 : ℂ))ᴴ * M * Matrix.single 0 1 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [swapDiagChannel2, Matrix.mul_apply, Matrix.single]
    rw [hdecomp]
    exact (isPositive_conj_matrix2 _ M hM).add (isPositive_conj_matrix2 _ M hM)
  have hF_unital : IsUnitalMap constDiagChannel2 := by
    rw [isUnitalMap_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [constDiagChannel2]
  have hG_unital : IsUnitalMap swapDiagChannel2 := by
    rw [isUnitalMap_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [swapDiagChannel2]
  let ω : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] ℂ :=
    (2 : ℂ)⁻¹ • algTrace (A := Matrix (Fin 2) (Fin 2) ℂ)
  have hω_state : IsState ω := by
    refine ⟨?_, ?_⟩
    · intro M hM
      rw [isPositive_complex_iff]
      obtain ⟨hre, him⟩ := hM.algTrace_nonneg
      rw [algTrace_matrix_apply] at him
      have hval : ω M = (((algTrace M).re / 2 : ℝ) : ℂ) := by
        change (2 : ℂ)⁻¹ * algTrace M = _
        apply Complex.ext
        · simp [Complex.mul_re, div_eq_inv_mul]
        · rw [algTrace_matrix_apply]
          simp [Complex.mul_im, him]
      rw [hval, Complex.ofReal_re, Complex.ofReal_im]
      exact ⟨by positivity, rfl⟩
    · rw [isUnitalMap_iff]
      change (2 : ℂ)⁻¹ * algTrace (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1
      rw [algTrace_matrix_apply, Matrix.trace_one, Fintype.card_fin]
      norm_num
  let F_cl : diagSubalg2 →ₗ[ℂ] diagSubalg2 :=
    { toFun := fun x ↦ ⟨constDiagChannel2 x.1, fun _ _ hij ↦ Matrix.diagonal_apply_ne _ hij⟩
      map_add' := fun x y ↦ by
        ext i j; exact congrArg (fun M ↦ M i j) (constDiagChannel2.map_add x.1 y.1)
      map_smul' := fun c x ↦ by
        ext i j; exact congrArg (fun M ↦ M i j) (constDiagChannel2.map_smul c x.1) }
  let G_cl : diagSubalg2 →ₗ[ℂ] diagSubalg2 :=
    { toFun := fun x ↦ ⟨swapDiagChannel2 x.1, fun _ _ hij ↦ Matrix.diagonal_apply_ne _ hij⟩
      map_add' := fun x y ↦ by
        ext i j; exact congrArg (fun M ↦ M i j) (swapDiagChannel2.map_add x.1 y.1)
      map_smul' := fun c x ↦ by
        ext i j; exact congrArg (fun M ↦ M i j) (swapDiagChannel2.map_smul c x.1) }
  have hω_eq : (ω ∘ₗ diagSubalg2.subtype.toAlgHom.toLinearMap) ∘ₗ diagPinch2 = ω := by
    ext M
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, StarAlgHom.coe_toAlgHom, ω,
      LinearMap.smul_apply, smul_eq_mul, algTrace_matrix_apply]
    change (2 : ℂ)⁻¹ * (Matrix.diagonal (Matrix.diag M)).trace = (2 : ℂ)⁻¹ * M.trace
    rw [Matrix.trace_diagonal, Matrix.trace]
  have hF_eq : diagSubalg2.subtype.toAlgHom.toLinearMap ∘ₗ F_cl ∘ₗ diagPinch2 =
      constDiagChannel2 := by
    ext M i j
    fin_cases i <;> fin_cases j <;> simp [F_cl, constDiagChannel2, diagPinch2]
  have hG_eq : diagSubalg2.subtype.toAlgHom.toLinearMap ∘ₗ G_cl ∘ₗ diagPinch2 =
      swapDiagChannel2 := by
    ext M i j
    fin_cases i <;> fin_cases j <;> simp [G_cl, swapDiagChannel2, diagPinch2]
  have hωF_eq : ((ω ∘ₗ constDiagChannel2) ∘ₗ diagSubalg2.subtype.toAlgHom.toLinearMap) ∘ₗ
      diagPinch2 = ω ∘ₗ constDiagChannel2 := by
    ext M
    change ω (constDiagChannel2 (diagPinch2 M : Matrix (Fin 2) (Fin 2) ℂ)) =
      ω (constDiagChannel2 M)
    have hFE : constDiagChannel2 (diagPinch2 M : Matrix (Fin 2) (Fin 2) ℂ) =
        constDiagChannel2 M := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [constDiagChannel2, diagPinch2]
    rw [hFE]
  let M₁ : ClassicalModel constDiagChannel2 ω :=
    ClassicalModel.ofFactor diagSubalg2 diagSubalg2 hD_comm hD_comm F_cl diagPinch2 diagPinch2
      diagPinch2_isConditionalExpectation diagPinch2_isConditionalExpectation hω_eq hF_eq
  let M₂ : ClassicalModel swapDiagChannel2 (ω ∘ₗ constDiagChannel2) :=
    ClassicalModel.ofFactor diagSubalg2 diagSubalg2 hD_comm hD_comm G_cl diagPinch2 diagPinch2
      diagPinch2_isConditionalExpectation diagPinch2_isConditionalExpectation hωF_eq hG_eq
  have hB : M₂.A_cl = M₁.B_cl := rfl
  have hcomp_eq :
      M₁.A_cl.subtype.toAlgHom.toLinearMap ∘ₗ (M₁.comp M₂ hB).F_cl ∘ₗ M₂.E_B =
        constDiagChannel2 ∘ₗ swapDiagChannel2 :=
    (M₁.comp M₂ hB).F_eq
  have hFG_ne_GF : constDiagChannel2 ∘ₗ swapDiagChannel2 ≠
      swapDiagChannel2 ∘ₗ constDiagChannel2 := by
    intro hrev
    have h00 := congrArg (fun T : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ ↦
      (T (Matrix.single 0 0 1)) 0 0) hrev
    simp [constDiagChannel2, swapDiagChannel2, Matrix.single] at h00
  exact ⟨constDiagChannel2, swapDiagChannel2, ω, M₁, M₂, hB, hω_state, hF_pos, hF_unital, hG_pos,
    hG_unital, hcomp_eq, by rw [hcomp_eq]; exact hFG_ne_GF⟩

end Papers.arxiv_2202_03607
