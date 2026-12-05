module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arghya Datta, "On the distribution of
   polynomials having a given number of irreducible factors over finite fields",
   arXiv:2206.12743, https://arxiv.org/abs/2206.12743, DOI:
   https://doi.org/10.1007/s40993-022-00423-9. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Finite.IrreducibleCount
public import PaperLib.NumberTheory.FunctionField.PolyArith

import Mathlib.Data.Sym.NatCard
import TauCeti.RingTheory.Polynomial.Factors
import TauCeti.RingTheory.UniqueFactorizationDomain.NormalizedFactors

/-!
# Polynomial Irreducible-Factor Counting Definitions and Odd–Even Split (`arxiv-2206.12743`)

Foundational polynomial sets, total irreducible-factor multiplicity `polyBigOmega` ($\Omega(f)$),
fixed-degree $\Omega$-level counting functions `monicOmegaCount` ($N(n, k)$),
`rootFreeMonicOmegaCount` ($N'(n, k)$), and `degGeMonicOmegaCount`, together with the split-monic
family `splitMonicPolysOfDegree` ($\mathcal{S}(j)$), the odd–even convolution identity, and the
$\mathbb{F}_2$ quadratic-factor decomposition from Arghya Datta's
*On the distribution of polynomials having a given number of irreducible factors over finite fields*
(`arXiv:2206.12743`, `main-6.tex`).

Degree-sliced monic polynomials (`Polynomial.monicPolysOfNatDegree`) and monic irreducibles
(`Polynomial.monicIrreduciblesOfDegree`, `Polynomial.monicIrreduciblesFinset`,
`Polynomial.monicIrreducibleCount`) are imported directly from `PaperLib` under standard Lean
axioms.

## Main declarations

* `monicPolys`, `rootFreeMonicPolys`, `monicIrreducibles`, `monicIrreduciblesDegGe`: sets
  $\mathcal{M}$, $\widetilde{\mathcal{M}}$, $\mathcal{P}$, and $\mathcal{P}_{\geqslant j}$, with
  `mem_rootFreeMonicPolys_iff_irreducible_natDegree` and `monicIrreduciblesDegGe_eq_iUnion`.
* `rootFreeMonicPolysOfDegree`, `degGeMonicPolysOfDegree`: finite sets $\widetilde{\mathcal{M}}_n$
  and minimum-factor-degree monic degree slices over a finite field.
* `polyBigOmega`: total number $\Omega(f)$ of irreducible factors counted with multiplicity (`0` at
  `f = 0`), with complete additivity on nonzero products (`polyBigOmega_mul`, `polyBigOmega_pow`,
  `polyBigOmega_prod`, `polyBigOmega_multiset_prod`), degree bounds
  (`mul_polyBigOmega_le_natDegree_of_degGe`, `polyBigOmega_le_natDegree`), and linear-factor
  equality characterization (`polyBigOmega_eq_natDegree_iff`,
  `polyBigOmega_eq_natDegree_iff_of_monic`).
* `monicOmegaCount`, `rootFreeMonicOmegaCount`, `degGeMonicOmegaCount`: fixed-degree $\Omega$-level
  counts $N(n, k)$, $N'(n, k)$, and their minimum-factor-degree generalization, with boundary
  evaluations, fiberwise degree-slice partition sums, and $k = 1$ irreducible-count specializations.
* `splitMonicPolysOfDegree`, `card_splitMonicPolysOfDegree`: the set $\mathcal{S}(j)$ of monic
  degree-$j$ polynomials whose irreducible factors all have degree $1$, with
  `#S(j) = (j + q - 1).choose (q - 1)`.
* `monicOmegaCount_eq_sum_range`, `monicOmegaCount_eq_sum_rootFreeMonicOmegaCount`: general and
  $1 \le k \le n / 2$ odd–even convolution decompositions expressing $N(n, k)$ in terms of
  $N'(\cdot, \cdot)$.
* `irreducible_X_sq_add_X_add_one_zmod_two`, `monicIrreduciblesFinset_zmod_two_two`,
  `rootFreeMonicOmegaCount_zmod_two_eq_sum_degGe_three`: uniqueness of the quadratic irreducible
  $X^2 + X + 1$ over `ZMod 2`, exact degree-$\ge 3$ multiplicity split for
  `rootFreeMonicOmegaCount (ZMod 2) n j`, and concrete `ZMod 2` / `ZMod 3` benchmark evaluations.

## Source correspondence

* `main-6.tex` (`arXiv:2206.12743`):
  * `\label{lc}` (Section 1.1, lines 147–155): `monicPolys`, `rootFreeMonicPolys`,
    `monicIrreducibles`, `monicIrreduciblesDegGe`, `rootFreeMonicPolysOfDegree`,
    `degGeMonicPolysOfDegree`, `polyBigOmega`, `monicOmegaCount`, `rootFreeMonicOmegaCount`,
    `degGeMonicOmegaCount`.
  * `\label{led}` (Section 4.1, lines 459–468): `splitMonicPolysOfDegree`,
    `card_splitMonicPolysOfDegree`, `monicOmegaCount_eq_sum_range`,
    `monicOmegaCount_eq_sum_rootFreeMonicOmegaCount`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_12743

open Polynomial

/-! ### 1. Sets of Monic, Root-Free Monic, and Monic Irreducible Polynomials -/

section SemiringSets

variable (R : Type*) [Semiring R]

/-- The set `𝓜` of all monic polynomials in `R[X]`. -/
def monicPolys : Set R[X] :=
  {f : R[X] | f.Monic}

/-- Definitional unfolding of `monicPolys`. -/
theorem monicPolys_def : monicPolys R = {f : R[X] | f.Monic} := by
  rfl

variable {R} in
@[simp, grind =]
theorem mem_monicPolys {f : R[X]} : f ∈ monicPolys R ↔ f.Monic :=
  Iff.rfl

/-- The set `𝓟` of all monic irreducible polynomials in `R[X]`. -/
def monicIrreducibles : Set R[X] :=
  {f : R[X] | f.Monic ∧ Irreducible f}

/-- Definitional unfolding of `monicIrreducibles`. -/
theorem monicIrreducibles_def : monicIrreducibles R = {f : R[X] | f.Monic ∧ Irreducible f} := by
  rfl

variable {R} in
@[simp, grind =]
theorem mem_monicIrreducibles {f : R[X]} :
    f ∈ monicIrreducibles R ↔ f.Monic ∧ Irreducible f :=
  Iff.rfl

/-- The set `𝓟_{≥ j}` of all monic irreducible polynomials in `R[X]` of `natDegree` at least `j`. -/
def monicIrreduciblesDegGe (j : ℕ) : Set R[X] :=
  {p : R[X] | p.Monic ∧ Irreducible p ∧ j ≤ p.natDegree}

/-- Definitional unfolding of `monicIrreduciblesDegGe`. -/
theorem monicIrreduciblesDegGe_def (j : ℕ) :
    monicIrreduciblesDegGe R j = {p : R[X] | p.Monic ∧ Irreducible p ∧ j ≤ p.natDegree} := by
  rfl

variable {R} in
@[simp, grind =]
theorem mem_monicIrreduciblesDegGe {j : ℕ} {p : R[X]} :
    p ∈ monicIrreduciblesDegGe R j ↔ p.Monic ∧ Irreducible p ∧ j ≤ p.natDegree :=
  Iff.rfl

@[simp, grind =]
theorem monicIrreduciblesDegGe_zero : monicIrreduciblesDegGe R 0 = monicIrreducibles R := by
  ext p
  simp

@[simp, grind =]
theorem monicIrreduciblesDegGe_one : monicIrreduciblesDegGe R 1 = monicIrreducibles R := by
  ext p
  simp only [mem_monicIrreduciblesDegGe, mem_monicIrreducibles, and_congr_right_iff]
  intro hmon
  refine and_iff_left_of_imp fun hirr ↦ ?_
  by_contra hlt
  have hdeg0 : p.natDegree = 0 := by omega
  have hp1 : p = 1 := by
    rw [eq_C_of_natDegree_eq_zero hdeg0, ← hdeg0, ← leadingCoeff, hmon.leadingCoeff, map_one]
  exact hirr.not_isUnit (hp1 ▸ isUnit_one)

/-- Over any semiring `R`, `monicIrreduciblesDegGe R j` is the indexed union of
`monicIrreduciblesOfDegree R d` over all degrees `d ≥ j`. -/
theorem monicIrreduciblesDegGe_eq_iUnion (j : ℕ) :
    monicIrreduciblesDegGe R j = ⋃ d ∈ Set.Ici j, monicIrreduciblesOfDegree R d := by
  ext p
  simp only [mem_monicIrreduciblesDegGe, Set.mem_iUnion, Set.mem_Ici,
    mem_monicIrreduciblesOfDegree_iff]
  exact ⟨fun ⟨hm, hi, hj⟩ ↦ ⟨p.natDegree, hj, hm, hi, rfl⟩,
    fun ⟨_, hd, hm, hi, hdeg⟩ ↦ ⟨hm, hi, hdeg ▸ hd⟩⟩

end SemiringSets

section RootFreeSets

variable (R : Type*) [CommSemiring R]

/-- The set `𝓜̃` of all monic polynomials in `R[X]` having no root in `R`. -/
def rootFreeMonicPolys : Set R[X] :=
  {f : R[X] | f.Monic ∧ ∀ a : R, ¬ f.IsRoot a}

/-- Definitional unfolding of `rootFreeMonicPolys`. -/
theorem rootFreeMonicPolys_def :
    rootFreeMonicPolys R = {f : R[X] | f.Monic ∧ ∀ a : R, ¬ f.IsRoot a} := by
  rfl

variable {R} in
@[simp, grind =]
theorem mem_rootFreeMonicPolys {f : R[X]} :
    f ∈ rootFreeMonicPolys R ↔ f.Monic ∧ ∀ a : R, ¬ f.IsRoot a :=
  Iff.rfl

end RootFreeSets

section RootFreeField

private lemma not_isRoot_iff_irreducible_natDegree {F : Type*} [Field F] {f : F[X]} :
    (∀ a : F, ¬ f.IsRoot a) ↔ ∀ p : F[X], Irreducible p → p ∣ f → 2 ≤ p.natDegree := by
  refine ⟨fun hroot p hp hdvd ↦ ?_, fun hdeg a ha ↦ ?_⟩
  · have hpos : 0 < p.natDegree := hp.natDegree_pos
    by_contra hlt
    have hp1 : p.degree = 1 :=
      (degree_eq_iff_natDegree_eq_of_pos one_pos).mpr (by omega)
    obtain ⟨a, ha⟩ := exists_root_of_degree_eq_one hp1
    exact hroot a (eval_eq_zero_of_dvd_of_eval_eq_zero hdvd ha)
  · have hdvd : X - C a ∣ f := dvd_iff_isRoot.mpr ha
    have h2 : 2 ≤ (X - C a).natDegree := hdeg (X - C a) (irreducible_X_sub_C a) hdvd
    rw [natDegree_X_sub_C] at h2
    omega

/-- Over a field `F`, a polynomial belongs to `rootFreeMonicPolys F` if and only if it is monic and
every irreducible divisor in `F[X]` has `natDegree` at least `2`. -/
theorem mem_rootFreeMonicPolys_iff_irreducible_natDegree {F : Type*} [Field F] {f : F[X]} :
    f ∈ rootFreeMonicPolys F ↔
      f.Monic ∧ ∀ p : F[X], Irreducible p → p ∣ f → 2 ≤ p.natDegree := by
  rw [mem_rootFreeMonicPolys]
  exact and_congr_right fun _ ↦ not_isRoot_iff_irreducible_natDegree

end RootFreeField

/-! ### 2. Degree-Sliced Root-Free and Minimum-Factor-Degree Monic Finsets -/

section DegreeSlicedMonicFinsets

/-- Over a finite field `F`, the only monic polynomial of `natDegree` `0` is `1`. -/
@[simp, grind =]
theorem monicPolysOfNatDegree_zero {F : Type*} [Field F] [Finite F] :
    monicPolysOfNatDegree F 0 = {1} := by
  ext f
  simp only [mem_monicPolysOfNatDegree, Finset.mem_singleton]
  refine ⟨fun ⟨hm, hdeg⟩ ↦ ?_, fun h ↦ h ▸ ⟨monic_one, natDegree_one⟩⟩
  rw [eq_C_of_natDegree_eq_zero hdeg, ← hdeg, ← leadingCoeff, hm.leadingCoeff, map_one]

/-- The finite set `𝓜̃_n` of root-free monic polynomials in `F[X]` of degree `n`. -/
noncomputable def rootFreeMonicPolysOfDegree (F : Type*) [Field F] [Finite F] (n : ℕ) :
    Finset F[X] := by
  classical exact (monicPolysOfNatDegree F n).filter fun f ↦ ∀ a : F, ¬ f.IsRoot a

/-- Definitional unfolding of `rootFreeMonicPolysOfDegree`. -/
theorem rootFreeMonicPolysOfDegree_def (F : Type*) [Field F] [Finite F] (n : ℕ)
    [DecidablePred fun f : F[X] ↦ ∀ a : F, ¬ f.IsRoot a] :
    rootFreeMonicPolysOfDegree F n =
      (monicPolysOfNatDegree F n).filter fun f ↦ ∀ a : F, ¬ f.IsRoot a := by
  unfold rootFreeMonicPolysOfDegree
  ext f
  simp

@[simp, grind =]
theorem mem_rootFreeMonicPolysOfDegree {F : Type*} [Field F] [Finite F] {n : ℕ} {f : F[X]} :
    f ∈ rootFreeMonicPolysOfDegree F n ↔
      f.Monic ∧ f.natDegree = n ∧ ∀ a : F, ¬ f.IsRoot a := by
  unfold rootFreeMonicPolysOfDegree
  classical
  simp [and_assoc]

/-- Coercing `rootFreeMonicPolysOfDegree F n` to `Set F[X]` yields the degree-`n` slice of
`rootFreeMonicPolys F`. -/
@[simp]
theorem coe_rootFreeMonicPolysOfDegree (F : Type*) [Field F] [Finite F] (n : ℕ) :
    (rootFreeMonicPolysOfDegree F n : Set F[X]) =
      {f ∈ rootFreeMonicPolys F | f.natDegree = n} := by
  ext f
  simp only [Finset.mem_coe, mem_rootFreeMonicPolysOfDegree, Set.mem_ofPred_eq,
    mem_rootFreeMonicPolys]
  tauto

@[simp, grind =]
theorem rootFreeMonicPolysOfDegree_zero {F : Type*} [Field F] [Finite F] :
    rootFreeMonicPolysOfDegree F 0 = {1} := by
  ext f
  simp only [mem_rootFreeMonicPolysOfDegree, Finset.mem_singleton]
  refine ⟨fun ⟨hm, hdeg, _⟩ ↦ ?_, fun h ↦ ?_⟩
  · rw [eq_C_of_natDegree_eq_zero hdeg, ← hdeg, ← leadingCoeff, hm.leadingCoeff, map_one]
  · subst h
    exact ⟨monic_one, natDegree_one, fun a ↦ by simp⟩

@[simp, grind =]
theorem rootFreeMonicPolysOfDegree_one {F : Type*} [Field F] [Finite F] :
    rootFreeMonicPolysOfDegree F 1 = ∅ := by
  ext f
  simp only [mem_rootFreeMonicPolysOfDegree, Finset.notMem_empty, iff_false, not_and]
  intro hm hdeg hroot
  refine hroot (-f.coeff 0) ?_
  rw [hm.eq_X_add_C hdeg]
  simp [IsRoot.def]

/-- The finite set of monic polynomials in `F[X]` of degree `n` all of whose irreducible divisors
have `natDegree` at least `d₀`. -/
noncomputable def degGeMonicPolysOfDegree (F : Type*) [Field F] [Finite F] (d₀ n : ℕ) :
    Finset F[X] := by
  classical
  exact (monicPolysOfNatDegree F n).filter
    fun f ↦ ∀ p : F[X], Irreducible p → p ∣ f → d₀ ≤ p.natDegree

/-- Definitional unfolding of `degGeMonicPolysOfDegree`. -/
theorem degGeMonicPolysOfDegree_def (F : Type*) [Field F] [Finite F] (d₀ n : ℕ)
    [DecidablePred fun f : F[X] ↦ ∀ p : F[X], Irreducible p → p ∣ f → d₀ ≤ p.natDegree] :
    degGeMonicPolysOfDegree F d₀ n =
      (monicPolysOfNatDegree F n).filter
        fun f ↦ ∀ p : F[X], Irreducible p → p ∣ f → d₀ ≤ p.natDegree := by
  unfold degGeMonicPolysOfDegree
  ext f
  simp

@[simp, grind =]
theorem mem_degGeMonicPolysOfDegree {F : Type*} [Field F] [Finite F] {d₀ n : ℕ} {f : F[X]} :
    f ∈ degGeMonicPolysOfDegree F d₀ n ↔
      f.Monic ∧ f.natDegree = n ∧ ∀ p : F[X], Irreducible p → p ∣ f → d₀ ≤ p.natDegree := by
  unfold degGeMonicPolysOfDegree
  classical
  simp [and_assoc]

@[simp]
theorem degGeMonicPolysOfDegree_zero {F : Type*} [Field F] [Finite F] (n : ℕ) :
    degGeMonicPolysOfDegree F 0 n = monicPolysOfNatDegree F n := by
  ext f
  simp

@[simp]
theorem degGeMonicPolysOfDegree_one {F : Type*} [Field F] [Finite F] (n : ℕ) :
    degGeMonicPolysOfDegree F 1 n = monicPolysOfNatDegree F n := by
  ext f
  simp only [mem_degGeMonicPolysOfDegree, mem_monicPolysOfNatDegree, and_congr_right_iff]
  intro _
  exact and_iff_left_of_imp fun _ _ hp _ ↦ hp.natDegree_pos

@[simp]
theorem degGeMonicPolysOfDegree_two {F : Type*} [Field F] [Finite F] (n : ℕ) :
    degGeMonicPolysOfDegree F 2 n = rootFreeMonicPolysOfDegree F n := by
  ext f
  simp only [mem_degGeMonicPolysOfDegree, mem_rootFreeMonicPolysOfDegree, and_congr_right_iff]
  intro _ _
  exact (not_isRoot_iff_irreducible_natDegree (F := F) (f := f)).symm

@[simp]
theorem degGeMonicPolysOfDegree_degree_zero {F : Type*} [Field F] [Finite F] (d₀ : ℕ) :
    degGeMonicPolysOfDegree F d₀ 0 = {1} := by
  ext f
  simp only [mem_degGeMonicPolysOfDegree, Finset.mem_singleton]
  refine ⟨fun ⟨hm, hdeg, _⟩ ↦ ?_, fun h ↦ ?_⟩
  · rw [eq_C_of_natDegree_eq_zero hdeg, ← hdeg, ← leadingCoeff, hm.leadingCoeff, map_one]
  · subst h
    exact ⟨monic_one, natDegree_one, fun _ hp hdvd ↦ (hp.not_isUnit (isUnit_of_dvd_one hdvd)).elim⟩

/-- For `1 ≤ n < d₀`, no monic polynomial of degree `n` can have all irreducible divisors of degree
at least `d₀`. -/
theorem degGeMonicPolysOfDegree_eq_empty_of_lt {F : Type*} [Field F] [Finite F] {d₀ n : ℕ}
    (hn : 1 ≤ n) (hlt : n < d₀) :
    degGeMonicPolysOfDegree F d₀ n = ∅ := by
  ext f
  simp only [mem_degGeMonicPolysOfDegree, Finset.notMem_empty, iff_false, not_and]
  intro hm hdeg hge
  have hnu : ¬ IsUnit f := not_isUnit_of_natDegree_pos f (by omega)
  obtain ⟨p, _, hp_irr, hp_dvd⟩ := f.exists_monic_irreducible_factor hnu
  have hle : p.natDegree ≤ n := hdeg ▸ natDegree_le_of_dvd hp_dvd hm.ne_zero
  have hd₀ : d₀ ≤ p.natDegree := hge p hp_irr hp_dvd
  omega

end DegreeSlicedMonicFinsets

/-! ### 3. Total Irreducible Factor Count `polyBigOmega` (`Ω(f)`) -/

section PolyBigOmega

variable {F : Type*} [Field F]

/-- Total number `Ω(f)` of irreducible factors of `f : F[X]` counted with multiplicity
(`0` at `f = 0`). -/
noncomputable def polyBigOmega (f : F[X]) : ℕ := by
  classical exact (UniqueFactorizationMonoid.normalizedFactors f).card

/-- Definitional characterization of `polyBigOmega` as the cardinality of
`UniqueFactorizationMonoid.factors f`. -/
theorem polyBigOmega_def (f : F[X]) :
    polyBigOmega f = (UniqueFactorizationMonoid.factors f).card := by
  unfold polyBigOmega
  classical
  simp [UniqueFactorizationMonoid.normalizedFactors]

/-- Under any `NormalizationMonoid F[X]` instance, `polyBigOmega f` equals the cardinality of
`UniqueFactorizationMonoid.normalizedFactors f`. -/
theorem polyBigOmega_eq_card_normalizedFactors [NormalizationMonoid F[X]] (f : F[X]) :
    polyBigOmega f = (UniqueFactorizationMonoid.normalizedFactors f).card := by
  rw [polyBigOmega_def, UniqueFactorizationMonoid.normalizedFactors, Multiset.card_map]

@[simp, grind =]
theorem polyBigOmega_zero : polyBigOmega (0 : F[X]) = 0 := by
  classical simp [polyBigOmega_eq_card_normalizedFactors]

@[simp, grind =]
theorem polyBigOmega_one : polyBigOmega (1 : F[X]) = 0 := by
  classical simp [polyBigOmega_eq_card_normalizedFactors]

/-- Associated polynomials have the same `polyBigOmega`. -/
theorem polyBigOmega_associated {f g : F[X]} (h : Associated f g) :
    polyBigOmega f = polyBigOmega g := by
  by_cases hf : f = 0
  · rw [hf, h.eq_zero_iff.mp hf]
  · have hg : g ≠ 0 := fun hg0 ↦ hf (h.eq_zero_iff.mpr hg0)
    classical
    rw [polyBigOmega_eq_card_normalizedFactors, polyBigOmega_eq_card_normalizedFactors,
      (UniqueFactorizationMonoid.associated_iff_normalizedFactors_eq_normalizedFactors hf hg).mp h]

/-- Every unit in `F[X]` has `polyBigOmega` equal to `0`. -/
theorem polyBigOmega_of_isUnit {u : F[X]} (hu : IsUnit u) : polyBigOmega u = 0 :=
  (polyBigOmega_associated (associated_one_iff_isUnit.mpr hu)).trans polyBigOmega_one

/-- Nonzero constant polynomials in `F[X]` have `polyBigOmega` equal to `0`. -/
theorem polyBigOmega_C_of_ne_zero {c : F} (hc : c ≠ 0) : polyBigOmega (C c) = 0 :=
  polyBigOmega_of_isUnit ((IsUnit.mk0 c hc).map C)

/-- Scaling by a nonzero constant preserves `polyBigOmega`. -/
theorem polyBigOmega_C_mul {c : F} (hc : c ≠ 0) (f : F[X]) :
    polyBigOmega (C c * f) = polyBigOmega f :=
  polyBigOmega_associated (associated_unit_mul_left f _ ((IsUnit.mk0 c hc).map C))

/-- Every irreducible polynomial in `F[X]` has `polyBigOmega` equal to `1`. -/
theorem polyBigOmega_irreducible {p : F[X]} (hp : Irreducible p) : polyBigOmega p = 1 := by
  classical
  rw [polyBigOmega_eq_card_normalizedFactors,
    UniqueFactorizationMonoid.normalizedFactors_irreducible hp, Multiset.card_singleton]

@[simp, grind =]
theorem polyBigOmega_X : polyBigOmega (X : F[X]) = 1 :=
  polyBigOmega_irreducible irreducible_X

@[simp, grind =]
theorem polyBigOmega_X_sub_C (a : F) : polyBigOmega (X - C a) = 1 :=
  polyBigOmega_irreducible (irreducible_X_sub_C a)

@[simp, grind =]
theorem polyBigOmega_X_add_C (a : F) : polyBigOmega (X + C a) = 1 := by
  simpa [sub_neg_eq_add] using polyBigOmega_X_sub_C (-a)

/-- Characterization `polyBigOmega f = 1 ↔ Irreducible f` on `F[X]`. -/
@[simp, grind =]
theorem polyBigOmega_eq_one_iff {f : F[X]} : polyBigOmega f = 1 ↔ Irreducible f := by
  classical
  rw [polyBigOmega_eq_card_normalizedFactors,
    UniqueFactorizationMonoid.card_normalizedFactors_eq_one_iff]

/-- For nonzero `f : F[X]`, `polyBigOmega f = 0` if and only if `IsUnit f`. -/
theorem polyBigOmega_eq_zero_iff_isUnit {f : F[X]} (hf : f ≠ 0) :
    polyBigOmega f = 0 ↔ IsUnit f := by
  classical
  rw [polyBigOmega_eq_card_normalizedFactors, Multiset.card_eq_zero,
    UniqueFactorizationMonoid.normalizedFactors_eq_zero_iff]
  simp [hf]

/-- Complete additivity of `polyBigOmega` on nonzero polynomials in `F[X]`. -/
theorem polyBigOmega_mul {f g : F[X]} (hf : f ≠ 0) (hg : g ≠ 0) :
    polyBigOmega (f * g) = polyBigOmega f + polyBigOmega g := by
  classical
  rw [polyBigOmega_eq_card_normalizedFactors, polyBigOmega_eq_card_normalizedFactors,
    polyBigOmega_eq_card_normalizedFactors, UniqueFactorizationMonoid.normalizedFactors_mul hf hg,
    Multiset.card_add]

/-- Power law `polyBigOmega (f ^ m) = m * polyBigOmega f` for nonzero `f : F[X]`. -/
theorem polyBigOmega_pow {f : F[X]} (hf : f ≠ 0) (m : ℕ) :
    polyBigOmega (f ^ m) = m * polyBigOmega f := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', polyBigOmega_mul hf (pow_ne_zero k hf), ih, Nat.succ_mul, add_comm]

/-- Additivity of `polyBigOmega` over a multiset product of nonzero polynomials. -/
theorem polyBigOmega_multiset_prod {s : Multiset F[X]} (hs : (0 : F[X]) ∉ s) :
    polyBigOmega s.prod = (s.map polyBigOmega).sum := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a t ih =>
    have ha : a ≠ 0 := fun h ↦ hs (h ▸ Multiset.mem_cons_self _ _)
    have ht : (0 : F[X]) ∉ t := fun h ↦ hs (Multiset.mem_cons_of_mem h)
    have ht_prod : t.prod ≠ 0 := Multiset.prod_ne_zero ht
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons, polyBigOmega_mul ha ht_prod,
      ih ht]

/-- Additivity of `polyBigOmega` over a `Finset` product of nonzero polynomials. -/
theorem polyBigOmega_prod {ι : Type*} {s : Finset ι} {g : ι → F[X]}
    (hg : ∀ i ∈ s, g i ≠ 0) :
    polyBigOmega (∏ i ∈ s, g i) = ∑ i ∈ s, polyBigOmega (g i) := by
  rw [Finset.prod_eq_multiset_prod, polyBigOmega_multiset_prod, Multiset.map_map]
  · rfl
  · rw [Multiset.mem_map]
    rintro ⟨i, hi, h0⟩
    exact hg i hi h0

/-- If `f ≠ 0` and every irreducible divisor of `f` has `natDegree ≥ d₀`, then
`d₀ * polyBigOmega f ≤ f.natDegree`. -/
theorem mul_polyBigOmega_le_natDegree_of_degGe {d₀ : ℕ} {f : F[X]} (hf : f ≠ 0)
    (hdeg : ∀ p : F[X], Irreducible p → p ∣ f → d₀ ≤ p.natDegree) :
    d₀ * polyBigOmega f ≤ f.natDegree := by
  classical
  rw [polyBigOmega_eq_card_normalizedFactors, ← sum_natDegree_normalizedFactors f, mul_comm]
  have hle : (UniqueFactorizationMonoid.normalizedFactors f).card • d₀ ≤
      ((UniqueFactorizationMonoid.normalizedFactors f).map natDegree).sum := by
    rw [← Multiset.card_map natDegree (UniqueFactorizationMonoid.normalizedFactors f)]
    refine Multiset.card_nsmul_le_sum fun d hd ↦ ?_
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp hd
    obtain ⟨hp_irr, _, hp_dvd⟩ := (Polynomial.mem_normalizedFactors_iff hf).mp hp
    exact hdeg p hp_irr hp_dvd
  simpa only [smul_eq_mul] using hle

/-- For every nonzero polynomial `f : F[X]`, `polyBigOmega f ≤ f.natDegree`. -/
theorem polyBigOmega_le_natDegree {f : F[X]} (hf : f ≠ 0) : polyBigOmega f ≤ f.natDegree := by
  simpa using
    mul_polyBigOmega_le_natDegree_of_degGe (d₀ := 1) hf (fun _ hp _ ↦ hp.natDegree_pos)

private lemma multiset_card_eq_sum_map_natDegree_iff {t : Multiset F[X]}
    (hpos : ∀ q ∈ t, 1 ≤ q.natDegree) :
    t.card = (t.map natDegree).sum ↔ ∀ q ∈ t, q.natDegree = 1 := by
  induction t using Multiset.induction with
  | empty => simp
  | cons a u ih =>
    have ha : 1 ≤ a.natDegree := hpos a (Multiset.mem_cons_self a u)
    have hu : ∀ q ∈ u, 1 ≤ q.natDegree := fun q hq ↦ hpos q (Multiset.mem_cons_of_mem hq)
    have hle : u.card ≤ (u.map natDegree).sum := by
      have h1 : u.card • 1 ≤ (u.map natDegree).sum := by
        rw [← Multiset.card_map natDegree u]
        refine Multiset.card_nsmul_le_sum fun d hd ↦ ?_
        obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp hd
        exact hu q hq
      simpa using h1
    rw [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.forall_mem_cons,
      ← ih hu]
    omega

/-- For nonzero `f : F[X]`, `polyBigOmega f = f.natDegree` holds if and only if every irreducible
divisor of `f` has `natDegree` equal to `1`. -/
theorem polyBigOmega_eq_natDegree_iff {f : F[X]} (hf : f ≠ 0) :
    polyBigOmega f = f.natDegree ↔
      ∀ p : F[X], Irreducible p → p ∣ f → p.natDegree = 1 := by
  classical
  set s := UniqueFactorizationMonoid.normalizedFactors f
  have hpos : ∀ q ∈ s, 1 ≤ q.natDegree := fun q hq ↦
    ((Polynomial.mem_normalizedFactors_iff hf).mp hq).1.natDegree_pos
  rw [polyBigOmega_eq_card_normalizedFactors, ← sum_natDegree_normalizedFactors f,
    multiset_card_eq_sum_map_natDegree_iff hpos]
  refine ⟨fun hall p hp hdvd ↦ ?_, fun h1 q hq ↦ ?_⟩
  · have hlc : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp.ne_zero
    let p₀ : F[X] := C p.leadingCoeff⁻¹ * p
    have hassoc : Associated p p₀ :=
      (associated_unit_mul_left p _ ((IsUnit.mk0 _ (inv_ne_zero hlc)).map C)).symm
    have hp₀_mon : p₀.Monic := by
      rw [Monic.def, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hlc]
    have hp₀_mem : p₀ ∈ s := (Polynomial.mem_normalizedFactors_iff hf).mpr
      ⟨hassoc.irreducible_iff.mp hp, hp₀_mon, hassoc.dvd_iff_dvd_left.mp hdvd⟩
    rw [natDegree_eq_of_degree_eq (degree_eq_degree_of_associated hassoc), hall p₀ hp₀_mem]
  · obtain ⟨hq_irr, _, hq_dvd⟩ := (Polynomial.mem_normalizedFactors_iff hf).mp hq
    exact h1 q hq_irr hq_dvd

/-- For monic `f : F[X]`, `polyBigOmega f = f.natDegree` holds if and only if every irreducible
divisor of `f` has `natDegree` equal to `1`. -/
theorem polyBigOmega_eq_natDegree_iff_of_monic {f : F[X]} (hf : f.Monic) :
    polyBigOmega f = f.natDegree ↔
      ∀ p : F[X], Irreducible p → p ∣ f → p.natDegree = 1 :=
  polyBigOmega_eq_natDegree_iff hf.ne_zero

end PolyBigOmega

/-! ### 4. Fixed-Degree `Ω`-Level Counting Functions (`N(n, k)`, `N'(n, k)`) -/

section OmegaCounts

/-- Count `N(n, k)` of monic polynomials `f ∈ F[X]` of degree `n` with `polyBigOmega f = k`. -/
noncomputable def monicOmegaCount (F : Type*) [Field F] [Finite F] (n k : ℕ) : ℕ :=
  ((monicPolysOfNatDegree F n).filter fun f ↦ polyBigOmega f = k).card

/-- Definitional unfolding of `monicOmegaCount`. -/
theorem monicOmegaCount_def (F : Type*) [Field F] [Finite F] (n k : ℕ) :
    monicOmegaCount F n k =
      ((monicPolysOfNatDegree F n).filter fun f ↦ polyBigOmega f = k).card := by
  rfl

/-- Count `N'(n, k)` of root-free monic polynomials `f ∈ F[X]` of degree `n` with
`polyBigOmega f = k`. -/
noncomputable def rootFreeMonicOmegaCount (F : Type*) [Field F] [Finite F] (n k : ℕ) : ℕ :=
  ((rootFreeMonicPolysOfDegree F n).filter fun f ↦ polyBigOmega f = k).card

/-- Definitional unfolding of `rootFreeMonicOmegaCount`. -/
theorem rootFreeMonicOmegaCount_def (F : Type*) [Field F] [Finite F] (n k : ℕ) :
    rootFreeMonicOmegaCount F n k =
      ((rootFreeMonicPolysOfDegree F n).filter fun f ↦ polyBigOmega f = k).card := by
  rfl

/-- Count of monic polynomials `f ∈ F[X]` of degree `n` whose irreducible divisors all have
`natDegree ≥ d₀` and with `polyBigOmega f = k`. -/
noncomputable def degGeMonicOmegaCount (F : Type*) [Field F] [Finite F] (d₀ n k : ℕ) : ℕ :=
  ((degGeMonicPolysOfDegree F d₀ n).filter fun f ↦ polyBigOmega f = k).card

/-- Definitional unfolding of `degGeMonicOmegaCount`. -/
theorem degGeMonicOmegaCount_def (F : Type*) [Field F] [Finite F] (d₀ n k : ℕ) :
    degGeMonicOmegaCount F d₀ n k =
      ((degGeMonicPolysOfDegree F d₀ n).filter fun f ↦ polyBigOmega f = k).card := by
  rfl

variable {F : Type*} [Field F] [Finite F]

@[simp]
theorem degGeMonicOmegaCount_zero (n k : ℕ) :
    degGeMonicOmegaCount F 0 n k = monicOmegaCount F n k := by
  rw [degGeMonicOmegaCount_def, degGeMonicPolysOfDegree_zero, monicOmegaCount_def]

@[simp]
theorem degGeMonicOmegaCount_one (n k : ℕ) :
    degGeMonicOmegaCount F 1 n k = monicOmegaCount F n k := by
  rw [degGeMonicOmegaCount_def, degGeMonicPolysOfDegree_one, monicOmegaCount_def]

@[simp]
theorem degGeMonicOmegaCount_two (n k : ℕ) :
    degGeMonicOmegaCount F 2 n k = rootFreeMonicOmegaCount F n k := by
  rw [degGeMonicOmegaCount_def, degGeMonicPolysOfDegree_two, rootFreeMonicOmegaCount_def]

@[simp, grind =]
theorem monicOmegaCount_zero_zero : monicOmegaCount F 0 0 = 1 := by
  rw [monicOmegaCount_def, monicPolysOfNatDegree_zero, Finset.filter_singleton]
  simp

@[simp, grind =]
theorem monicOmegaCount_zero_succ (k : ℕ) : monicOmegaCount F 0 (k + 1) = 0 := by
  rw [monicOmegaCount_def, monicPolysOfNatDegree_zero, Finset.filter_singleton]
  simp

@[simp, grind =]
theorem rootFreeMonicOmegaCount_zero_zero : rootFreeMonicOmegaCount F 0 0 = 1 := by
  rw [rootFreeMonicOmegaCount_def, rootFreeMonicPolysOfDegree_zero, Finset.filter_singleton]
  simp

@[simp, grind =]
theorem rootFreeMonicOmegaCount_zero_succ (k : ℕ) : rootFreeMonicOmegaCount F 0 (k + 1) = 0 := by
  rw [rootFreeMonicOmegaCount_def, rootFreeMonicPolysOfDegree_zero, Finset.filter_singleton]
  simp

@[simp, grind =]
theorem rootFreeMonicOmegaCount_one_left (k : ℕ) : rootFreeMonicOmegaCount F 1 k = 0 := by
  rw [rootFreeMonicOmegaCount_def, rootFreeMonicPolysOfDegree_one]
  simp

@[simp, grind =]
theorem degGeMonicOmegaCount_zero_zero (d₀ : ℕ) : degGeMonicOmegaCount F d₀ 0 0 = 1 := by
  rw [degGeMonicOmegaCount_def, degGeMonicPolysOfDegree_degree_zero, Finset.filter_singleton]
  simp

@[simp, grind =]
theorem degGeMonicOmegaCount_zero_succ (d₀ k : ℕ) : degGeMonicOmegaCount F d₀ 0 (k + 1) = 0 := by
  rw [degGeMonicOmegaCount_def, degGeMonicPolysOfDegree_degree_zero, Finset.filter_singleton]
  simp

/-- A monic polynomial of positive degree `n ≥ 1` is not a unit and hence cannot have
`polyBigOmega f = 0`. -/
theorem degGeMonicOmegaCount_eq_zero_of_pos_of_zero {d₀ n : ℕ} (hn : 1 ≤ n) :
    degGeMonicOmegaCount F d₀ n 0 = 0 := by
  rw [degGeMonicOmegaCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro f hf h0
  obtain ⟨hm, hdeg, _⟩ := mem_degGeMonicPolysOfDegree.mp hf
  have hu : IsUnit f := (polyBigOmega_eq_zero_iff_isUnit hm.ne_zero).mp h0
  exact not_isUnit_of_natDegree_pos f (by omega) hu

@[simp, grind =]
theorem degGeMonicOmegaCount_succ_zero (d₀ n : ℕ) : degGeMonicOmegaCount F d₀ (n + 1) 0 = 0 :=
  degGeMonicOmegaCount_eq_zero_of_pos_of_zero (Nat.succ_pos n)

/-- For `1 ≤ n`, `monicOmegaCount F n 0 = 0`. -/
theorem monicOmegaCount_eq_zero_of_pos_of_zero {n : ℕ} (hn : 1 ≤ n) :
    monicOmegaCount F n 0 = 0 := by
  rw [← degGeMonicOmegaCount_one]
  exact degGeMonicOmegaCount_eq_zero_of_pos_of_zero hn

@[simp, grind =]
theorem monicOmegaCount_succ_zero (n : ℕ) : monicOmegaCount F (n + 1) 0 = 0 :=
  monicOmegaCount_eq_zero_of_pos_of_zero (Nat.succ_pos n)

/-- For `1 ≤ n`, `rootFreeMonicOmegaCount F n 0 = 0`. -/
theorem rootFreeMonicOmegaCount_eq_zero_of_pos_of_zero {n : ℕ} (hn : 1 ≤ n) :
    rootFreeMonicOmegaCount F n 0 = 0 := by
  rw [← degGeMonicOmegaCount_two]
  exact degGeMonicOmegaCount_eq_zero_of_pos_of_zero hn

@[simp, grind =]
theorem rootFreeMonicOmegaCount_succ_zero (n : ℕ) : rootFreeMonicOmegaCount F (n + 1) 0 = 0 :=
  rootFreeMonicOmegaCount_eq_zero_of_pos_of_zero (Nat.succ_pos n)

/-- When `n < d₀ * k`, `degGeMonicOmegaCount F d₀ n k = 0`. -/
theorem degGeMonicOmegaCount_eq_zero_of_lt {d₀ n k : ℕ} (h : n < d₀ * k) :
    degGeMonicOmegaCount F d₀ n k = 0 := by
  rw [degGeMonicOmegaCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro f hf hk
  obtain ⟨hm, hdeg, hge⟩ := mem_degGeMonicPolysOfDegree.mp hf
  have hle := mul_polyBigOmega_le_natDegree_of_degGe hm.ne_zero hge
  rw [hk, hdeg] at hle
  omega

/-- When `n < k`, `monicOmegaCount F n k = 0`. -/
theorem monicOmegaCount_eq_zero_of_lt {n k : ℕ} (h : n < k) :
    monicOmegaCount F n k = 0 := by
  rw [← degGeMonicOmegaCount_one]
  exact degGeMonicOmegaCount_eq_zero_of_lt (by omega)

/-- When `n < 2 * k`, `rootFreeMonicOmegaCount F n k = 0`. -/
theorem rootFreeMonicOmegaCount_eq_zero_of_lt {n k : ℕ} (h : n < 2 * k) :
    rootFreeMonicOmegaCount F n k = 0 := by
  rw [← degGeMonicOmegaCount_two]
  exact degGeMonicOmegaCount_eq_zero_of_lt h

variable (F) in
/-- Fiberwise partition of `degGeMonicPolysOfDegree F d₀ n` by `polyBigOmega`. -/
theorem sum_range_degGeMonicOmegaCount (d₀ n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), degGeMonicOmegaCount F d₀ n k =
      (degGeMonicPolysOfDegree F d₀ n).card := by
  simp only [degGeMonicOmegaCount_def]
  refine (Finset.card_eq_sum_card_fiberwise (f := polyBigOmega)
    (t := Finset.range (n + 1)) fun f hf ↦ ?_).symm
  rw [Finset.mem_coe] at hf ⊢
  obtain ⟨hm, hdeg, _⟩ := mem_degGeMonicPolysOfDegree.mp hf
  rw [Finset.mem_range]
  have hle := polyBigOmega_le_natDegree hm.ne_zero
  omega

variable (F) in
/-- Partition identity `∑_{k=0}^n N(n, k) = q ^ n` over `monicPolysOfNatDegree F n`. -/
theorem sum_range_monicOmegaCount (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), monicOmegaCount F n k = Nat.card F ^ n := by
  simp_rw [← degGeMonicOmegaCount_one]
  rw [sum_range_degGeMonicOmegaCount, degGeMonicPolysOfDegree_one, card_monicPolysOfNatDegree]

variable (F) in
/-- Partition identity `∑_{k=0}^n N'(n, k) = #(rootFreeMonicPolysOfDegree F n)`. -/
theorem sum_range_rootFreeMonicOmegaCount (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), rootFreeMonicOmegaCount F n k =
      (rootFreeMonicPolysOfDegree F n).card := by
  simp_rw [← degGeMonicOmegaCount_two]
  rw [sum_range_degGeMonicOmegaCount, degGeMonicPolysOfDegree_two]

/-- At `k = 1`, `monicOmegaCount F n 1` counts monic irreducibles of degree `n`. -/
@[simp]
theorem monicOmegaCount_one_right (n : ℕ) :
    monicOmegaCount F n 1 = monicIrreducibleCount F n := by
  rw [monicOmegaCount_def, ← card_monicIrreduciblesFinset]
  congr 1
  ext f
  simp only [Finset.mem_filter, mem_monicPolysOfNatDegree, polyBigOmega_eq_one_iff,
    mem_monicIrreduciblesFinset]
  tauto

/-- For `d₀ ≤ n`, `degGeMonicOmegaCount F d₀ n 1` equals `monicIrreducibleCount F n`. -/
theorem degGeMonicOmegaCount_one_right {d₀ n : ℕ} (hdn : d₀ ≤ n) :
    degGeMonicOmegaCount F d₀ n 1 = monicIrreducibleCount F n := by
  rw [degGeMonicOmegaCount_def, ← card_monicIrreduciblesFinset]
  congr 1
  ext f
  simp only [Finset.mem_filter, mem_degGeMonicPolysOfDegree, polyBigOmega_eq_one_iff,
    mem_monicIrreduciblesFinset]
  refine ⟨fun ⟨⟨hm, hdeg, _⟩, hirr⟩ ↦ ⟨hm, hirr, hdeg⟩,
    fun ⟨hm, hirr, hdeg⟩ ↦ ⟨⟨hm, hdeg, fun p hp hdvd ↦ ?_⟩, hirr⟩⟩
  have hassoc : Associated p f := hp.associated_of_dvd hirr hdvd
  rw [natDegree_eq_of_degree_eq (degree_eq_degree_of_associated hassoc), hdeg]
  exact hdn

/-- For `2 ≤ n`, `rootFreeMonicOmegaCount F n 1` equals `monicIrreducibleCount F n`. -/
theorem rootFreeMonicOmegaCount_one_right {n : ℕ} (hn : 2 ≤ n) :
    rootFreeMonicOmegaCount F n 1 = monicIrreducibleCount F n := by
  rw [← degGeMonicOmegaCount_two]
  exact degGeMonicOmegaCount_one_right hn

end OmegaCounts

/-! ### 5. Split Monic Polynomials `𝓢(j)` and Odd–Even Convolution -/

section SplitMonicAndConvolution

/-- Finite set `𝓢(j)` of monic polynomials in `F[X]` of degree `j` all of whose irreducible
divisors have `natDegree` equal to `1`. -/
noncomputable def splitMonicPolysOfDegree (F : Type*) [Field F] [Finite F] (j : ℕ) :
    Finset F[X] := by
  classical
  exact (monicPolysOfNatDegree F j).filter
    fun f ↦ ∀ p : F[X], Irreducible p → p ∣ f → p.natDegree = 1

/-- Definitional unfolding of `splitMonicPolysOfDegree`. -/
theorem splitMonicPolysOfDegree_def (F : Type*) [Field F] [Finite F] (j : ℕ)
    [DecidablePred fun f : F[X] ↦ ∀ p : F[X], Irreducible p → p ∣ f → p.natDegree = 1] :
    splitMonicPolysOfDegree F j =
      (monicPolysOfNatDegree F j).filter
        fun f ↦ ∀ p : F[X], Irreducible p → p ∣ f → p.natDegree = 1 := by
  unfold splitMonicPolysOfDegree
  ext f
  simp

@[simp, grind =]
theorem mem_splitMonicPolysOfDegree {F : Type*} [Field F] [Finite F] {j : ℕ} {f : F[X]} :
    f ∈ splitMonicPolysOfDegree F j ↔
      f.Monic ∧ f.natDegree = j ∧ ∀ p : F[X], Irreducible p → p ∣ f → p.natDegree = 1 := by
  unfold splitMonicPolysOfDegree
  classical
  simp [and_assoc]

/-- Membership in `splitMonicPolysOfDegree F j` is equivalent to `f.Monic ∧ f.natDegree = j ∧
polyBigOmega f = j`. -/
theorem mem_splitMonicPolysOfDegree_iff_polyBigOmega
    {F : Type*} [Field F] [Finite F] {j : ℕ} {f : F[X]} :
    f ∈ splitMonicPolysOfDegree F j ↔
      f.Monic ∧ f.natDegree = j ∧ polyBigOmega f = j := by
  rw [mem_splitMonicPolysOfDegree]
  refine ⟨fun ⟨hm, hd, h1⟩ ↦ ⟨hm, hd, hd ▸ (polyBigOmega_eq_natDegree_iff_of_monic hm).mpr h1⟩,
    fun ⟨hm, hd, hΩ⟩ ↦ ⟨hm, hd, (polyBigOmega_eq_natDegree_iff_of_monic hm).mp (hd.symm ▸ hΩ)⟩⟩

@[simp]
theorem splitMonicPolysOfDegree_zero {F : Type*} [Field F] [Finite F] :
    splitMonicPolysOfDegree F 0 = {1} := by
  ext f
  simp only [mem_splitMonicPolysOfDegree_iff_polyBigOmega, Finset.mem_singleton]
  refine ⟨fun ⟨hm, hdeg, _⟩ ↦ ?_, fun h ↦ ?_⟩
  · rw [eq_C_of_natDegree_eq_zero hdeg, ← hdeg, ← leadingCoeff, hm.leadingCoeff, map_one]
  · subst h
    exact ⟨monic_one, natDegree_one, polyBigOmega_one⟩

private lemma splits_iff_irreducible_natDegree_eq_one {F : Type*} [Field F] {f : F[X]}
    (hf : f ≠ 0) :
    f.Splits ↔ ∀ p : F[X], Irreducible p → p ∣ f → p.natDegree = 1 := by
  refine ⟨fun hsp p hp hdvd ↦ (hsp.of_dvd hf hdvd).natDegree_eq_one_of_irreducible hp,
    fun h1 ↦ ?_⟩
  classical
  have hassoc := UniqueFactorizationMonoid.prod_normalizedFactors hf
  obtain ⟨u, hu⟩ := hassoc
  have hprod_sp : (UniqueFactorizationMonoid.normalizedFactors f).prod.Splits := by
    refine Splits.multisetProd fun p hp ↦ ?_
    obtain ⟨hp_irr, _, hp_dvd⟩ := (Polynomial.mem_normalizedFactors_iff hf).mp hp
    exact Splits.of_natDegree_eq_one (h1 p hp_irr hp_dvd)
  rw [← hu]
  exact hprod_sp.mul u.isUnit.splits

private noncomputable def splitMonicEquivSym (F : Type*) [Field F] [Finite F] (j : ℕ) :
    {f : F[X] // f ∈ splitMonicPolysOfDegree F j} ≃ Sym F j where
  toFun f :=
    have ⟨hm, hdeg, h1⟩ := mem_splitMonicPolysOfDegree.mp f.2
    have hsp : f.1.Splits := (splits_iff_irreducible_natDegree_eq_one hm.ne_zero).mpr h1
    ⟨f.1.roots, hsp.natDegree_eq_card_roots.symm.trans hdeg⟩
  invFun s :=
    ⟨((s : Multiset F).map (X - C ·)).prod, by
      have hm : (((s : Multiset F).map (X - C ·)).prod).Monic :=
        monic_multiset_prod_of_monic _ _ fun a _ ↦ monic_X_sub_C a
      have hsp : (((s : Multiset F).map (X - C ·)).prod).Splits :=
        Splits.multisetProd fun g hg ↦ by
          obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hg
          exact Splits.X_sub_C a
      exact mem_splitMonicPolysOfDegree.mpr
        ⟨hm, (natDegree_multiset_prod_X_sub_C_eq_card (s : Multiset F)).trans s.2,
          (splits_iff_irreducible_natDegree_eq_one hm.ne_zero).mp hsp⟩⟩
  left_inv f := by
    obtain ⟨hm, _, h1⟩ := mem_splitMonicPolysOfDegree.mp f.2
    have hsp : f.1.Splits := (splits_iff_irreducible_natDegree_eq_one hm.ne_zero).mpr h1
    exact Subtype.ext (hsp.eq_prod_roots_of_monic hm).symm
  right_inv s := Subtype.ext (roots_multiset_prod_X_sub_C (s : Multiset F))

/-- Over a finite field `F` of cardinality `q = Nat.card F`, the number of split monic polynomials
of degree `j` equals `(j + q - 1).choose (q - 1)`. -/
theorem card_splitMonicPolysOfDegree (F : Type*) [Field F] [Finite F] (j : ℕ) :
    (splitMonicPolysOfDegree F j).card = (j + Nat.card F - 1).choose (Nat.card F - 1) := by
  have hq : 1 ≤ Nat.card F := Nat.card_pos
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, Nat.card_congr (splitMonicEquivSym F j),
    Sym.natCard_sym_eq_choose]
  have hsum : Nat.card F + j - 1 = j + (Nat.card F - 1) := by omega
  have hsum' : j + Nat.card F - 1 = j + (Nat.card F - 1) := by omega
  rw [hsum, hsum', Nat.choose_symm_add]

/-- At `k = n`, `monicOmegaCount F n n` counts split monic polynomials of degree `n` and equals
`(n + Nat.card F - 1).choose (Nat.card F - 1)`. -/
theorem monicOmegaCount_self (F : Type*) [Field F] [Finite F] (n : ℕ) :
    monicOmegaCount F n n = (n + Nat.card F - 1).choose (Nat.card F - 1) := by
  rw [← card_splitMonicPolysOfDegree, monicOmegaCount_def]
  congr 1
  ext f
  rw [Finset.mem_filter, mem_monicPolysOfNatDegree, mem_splitMonicPolysOfDegree_iff_polyBigOmega,
    and_assoc]

private lemma roots_eq_zero_of_rootFree {F : Type*} [Field F] {g : F[X]} (hg : g ≠ 0)
    (hroot : ∀ a : F, ¬ g.IsRoot a) : g.roots = 0 := by
  rw [Multiset.eq_zero_iff_forall_notMem]
  intro a ha
  exact hroot a ((mem_roots hg).mp ha)

private lemma monic_of_mul_monic_left {F : Type*} [Field F] {h g : F[X]}
    (hh : h.Monic) (hhg : (h * g).Monic) : g.Monic := by
  rw [Monic.def] at hh hhg ⊢
  have hlc := leadingCoeff_mul h g
  rwa [hhg, hh, one_mul, eq_comm] at hlc

/-- General odd–even convolution identity valid for all `n, k : ℕ`: decomposing every monic
degree-`n` polynomial `f = h * g` uniquely into its split monic part `h ∈ 𝓢(j)` and its root-free
monic part `g ∈ 𝓜̃_{n - j}` expresses `N(n, k)` as a sum over `0 ≤ j ≤ min n k`. -/
theorem monicOmegaCount_eq_sum_range (F : Type*) [Field F] [Finite F] (n k : ℕ) :
    monicOmegaCount F n k =
      ∑ j ∈ Finset.range (min n k + 1),
        (j + Nat.card F - 1).choose (Nat.card F - 1) *
          rootFreeMonicOmegaCount F (n - j) (k - j) := by
  classical
  let fiber (j : ℕ) : Finset (F[X] × F[X]) :=
    splitMonicPolysOfDegree F j ×ˢ
      ((rootFreeMonicPolysOfDegree F (n - j)).filter fun g ↦ polyBigOmega g = k - j)
  have hrhs : ∑ j ∈ Finset.range (min n k + 1),
      (j + Nat.card F - 1).choose (Nat.card F - 1) *
        rootFreeMonicOmegaCount F (n - j) (k - j) =
      ((Finset.range (min n k + 1)).sigma fiber).card := by
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.card_product, card_splitMonicPolysOfDegree, rootFreeMonicOmegaCount_def]
  rw [hrhs, monicOmegaCount_def]
  symm
  refine Finset.card_bij (fun p _ ↦ p.2.1 * p.2.2) ?_ ?_ ?_
  · rintro ⟨j, h, g⟩ hp
    simp only [fiber, Finset.mem_sigma, Finset.mem_range, Finset.mem_product, Finset.mem_filter,
      mem_splitMonicPolysOfDegree_iff_polyBigOmega, mem_rootFreeMonicPolysOfDegree] at hp
    obtain ⟨hj_lt, ⟨hhm, hhdeg, hhΩ⟩, ⟨hgm, hgdeg, _⟩, hgΩ⟩ := hp
    have hjn : j ≤ n := by omega
    have hjk : j ≤ k := by omega
    rw [Finset.mem_filter, mem_monicPolysOfNatDegree]
    refine ⟨⟨hhm.mul hgm, ?_⟩, ?_⟩
    · rw [hhm.natDegree_mul hgm, hhdeg, hgdeg]
      omega
    · rw [polyBigOmega_mul hhm.ne_zero hgm.ne_zero, hhΩ, hgΩ]
      omega
  · rintro ⟨j₁, h₁, g₁⟩ hp₁ ⟨j₂, h₂, g₂⟩ hp₂ (heq : h₁ * g₁ = h₂ * g₂)
    simp only [fiber, Finset.mem_sigma, Finset.mem_product, Finset.mem_filter,
      mem_splitMonicPolysOfDegree, mem_rootFreeMonicPolysOfDegree] at hp₁ hp₂
    obtain ⟨_, ⟨hh₁m, hh₁deg, hh₁sp⟩, ⟨hg₁m, _, hg₁rf⟩, _⟩ := hp₁
    obtain ⟨_, ⟨hh₂m, hh₂deg, hh₂sp⟩, ⟨hg₂m, _, hg₂rf⟩, _⟩ := hp₂
    have hsp₁ : h₁.Splits := (splits_iff_irreducible_natDegree_eq_one hh₁m.ne_zero).mpr hh₁sp
    have hsp₂ : h₂.Splits := (splits_iff_irreducible_natDegree_eq_one hh₂m.ne_zero).mpr hh₂sp
    have hroots : h₁.roots = h₂.roots := by
      have hr₁ : (h₁ * g₁).roots = h₁.roots := by
        rw [roots_mul (mul_ne_zero hh₁m.ne_zero hg₁m.ne_zero),
          roots_eq_zero_of_rootFree hg₁m.ne_zero hg₁rf, add_zero]
      have hr₂ : (h₂ * g₂).roots = h₂.roots := by
        rw [roots_mul (mul_ne_zero hh₂m.ne_zero hg₂m.ne_zero),
          roots_eq_zero_of_rootFree hg₂m.ne_zero hg₂rf, add_zero]
      rw [← hr₁, heq, hr₂]
    obtain rfl : h₁ = h₂ := by
      rw [hsp₁.eq_prod_roots_of_monic hh₁m, hsp₂.eq_prod_roots_of_monic hh₂m, hroots]
    obtain rfl : j₁ = j₂ := hh₁deg.symm.trans hh₂deg
    obtain rfl : g₁ = g₂ := mul_left_cancel₀ hh₁m.ne_zero heq
    rfl
  · intro f hf
    rw [Finset.mem_filter, mem_monicPolysOfNatDegree] at hf
    obtain ⟨⟨hfm, hfdeg⟩, hfΩ⟩ := hf
    let h : F[X] := (f.roots.map (X - C ·)).prod
    have hhm : h.Monic := monic_multiset_prod_of_monic _ _ fun a _ ↦ monic_X_sub_C a
    have hhsp : h.Splits := Splits.multisetProd fun q hq ↦ by
      obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hq
      exact Splits.X_sub_C a
    have hhdvd : h ∣ f := (Multiset.prod_X_sub_C_dvd_iff_le_roots hfm.ne_zero f.roots).mpr le_rfl
    obtain ⟨g, hfg⟩ := hhdvd
    have hgm : g.Monic := monic_of_mul_monic_left hhm (hfg ▸ hfm)
    have hgroots : g.roots = 0 := by
      have hmul_roots : f.roots = h.roots + g.roots := by
        conv_lhs => rw [hfg]
        exact roots_mul (hfg ▸ hfm.ne_zero)
      have hhroots : h.roots = f.roots := roots_multiset_prod_X_sub_C f.roots
      rw [hhroots] at hmul_roots
      have hcard := congrArg Multiset.card hmul_roots
      rw [Multiset.card_add] at hcard
      exact Multiset.card_eq_zero.mp (by omega)
    have hgrf : ∀ a : F, ¬ g.IsRoot a := fun a ha ↦ by
      have hmem : a ∈ g.roots := (mem_roots hgm.ne_zero).mpr ha
      rw [hgroots] at hmem
      exact Multiset.notMem_zero a hmem
    set j := h.natDegree
    have hh_mem : h ∈ splitMonicPolysOfDegree F j :=
      mem_splitMonicPolysOfDegree.mpr
        ⟨hhm, rfl, (splits_iff_irreducible_natDegree_eq_one hhm.ne_zero).mp hhsp⟩
    have hhΩ : polyBigOmega h = j :=
      (mem_splitMonicPolysOfDegree_iff_polyBigOmega.mp hh_mem).2.2
    have hdeg_add : j + g.natDegree = n := by
      rw [← hhm.natDegree_mul hgm, ← hfg, hfdeg]
    have hΩ_add : j + polyBigOmega g = k := by
      rw [← hhΩ, ← polyBigOmega_mul hhm.ne_zero hgm.ne_zero, ← hfg, hfΩ]
    refine ⟨⟨j, h, g⟩, ?_, hfg.symm⟩
    simp only [fiber, Finset.mem_sigma, Finset.mem_range, Finset.mem_product, Finset.mem_filter,
      mem_rootFreeMonicPolysOfDegree]
    exact ⟨by omega, hh_mem, ⟨hgm, by omega, hgrf⟩, by omega⟩

/-- Odd–even decomposition of `monicOmegaCount F n k` for `1 ≤ k ≤ n / 2`: factoring each
`f ∈ 𝓜_n` into its split and root-free parts and reindexing `j ↦ k - j` expresses `N(n, k)` as
`∑ j ∈ Icc 1 k, (k - j + q - 1).choose (q - 1) * N'(n + j - k, j)`. -/
theorem monicOmegaCount_eq_sum_rootFreeMonicOmegaCount
    (F : Type*) [Field F] [Finite F] {n k : ℕ}
    (hk1 : 1 ≤ k) (hkn : (k : ℝ) ≤ (n : ℝ) / 2) :
    monicOmegaCount F n k =
      ∑ j ∈ Finset.Icc 1 k,
        (k - j + Nat.card F - 1).choose (Nat.card F - 1) *
          rootFreeMonicOmegaCount F (n + j - k) j := by
  have h2k_real : (2 * k : ℕ) ≤ (n : ℝ) := by push_cast; linarith
  have h2k : 2 * k ≤ n := Nat.cast_le.mp h2k_real
  have hmin : min n k = k := Nat.min_eq_right (by omega)
  rw [monicOmegaCount_eq_sum_range, hmin, Finset.sum_range_succ, Nat.sub_self,
    rootFreeMonicOmegaCount_eq_zero_of_pos_of_zero (by omega : 1 ≤ n - k), mul_zero, add_zero]
  refine Finset.sum_bij (fun i _ ↦ k - i) ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_range] at hi
    rw [Finset.mem_Icc]
    omega
  · intro i₁ hi₁ i₂ hi₂ heq
    rw [Finset.mem_range] at hi₁ hi₂
    omega
  · intro j hj
    rw [Finset.mem_Icc] at hj
    exact ⟨k - j, Finset.mem_range.mpr (by omega), by omega⟩
  · intro i hi
    rw [Finset.mem_range] at hi
    have hi_eq : k - (k - i) = i := by omega
    have hn_eq : n - i = n + (k - i) - k := by omega
    rw [hi_eq, hn_eq]

end SplitMonicAndConvolution

/-! ### 6. `ZMod 2` Quadratic Irreducible Uniqueness, Degree-`≥ 3` Split & Benchmark Witnesses -/

section ZModTwoAndWitnesses

private lemma monic_and_natDegree_X_sq_add_X_add_one :
    (X ^ 2 + X + 1 : (ZMod 2)[X]).Monic ∧ (X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree = 2 := by
  have hlt : (X + 1 : (ZMod 2)[X]).degree < (X ^ 2 : (ZMod 2)[X]).degree := by
    rw [degree_X_pow]
    exact (degree_add_le X 1).trans_lt (max_lt (by simp) (by simp))
  rw [add_assoc]
  exact ⟨(monic_X_pow 2).add_of_left hlt, by
    rw [natDegree_eq_of_degree_eq (degree_add_eq_left_of_degree_lt hlt), natDegree_X_pow]⟩

/-- Over `ZMod 2`, the quadratic polynomial `X ^ 2 + X + 1` is irreducible. -/
theorem irreducible_X_sq_add_X_add_one_zmod_two :
    Irreducible (X ^ 2 + X + 1 : (ZMod 2)[X]) := by
  have hdeg := monic_and_natDegree_X_sq_add_X_add_one.2
  refine irreducible_of_degree_le_three_of_not_isRoot (by rw [hdeg]; decide) fun x ↦ ?_
  rw [IsRoot.def, eval_add, eval_add, eval_pow, eval_X, eval_one]
  fin_cases x <;> decide

/-- Over `ZMod 2`, `X ^ 2 + X + 1` is the unique monic irreducible polynomial of degree `2`. -/
theorem monicIrreduciblesFinset_zmod_two_two :
    monicIrreduciblesFinset (ZMod 2) 2 = {X ^ 2 + X + 1} := by
  have hcard : (monicIrreduciblesFinset (ZMod 2) 2).card = 1 := by
    rw [card_monicIrreduciblesFinset, monicIrreducibleCount_two, Nat.card_zmod]
    decide
  obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hcard
  have hmem : (X ^ 2 + X + 1 : (ZMod 2)[X]) ∈ monicIrreduciblesFinset (ZMod 2) 2 :=
    mem_monicIrreduciblesFinset.mpr
      ⟨monic_and_natDegree_X_sq_add_X_add_one.1, irreducible_X_sq_add_X_add_one_zmod_two,
        monic_and_natDegree_X_sq_add_X_add_one.2⟩
  rw [hq, Finset.mem_singleton] at hmem
  rw [hq, ← hmem]

private lemma exists_pow_X_sq_add_X_add_one_mul :
    ∀ d : ℕ, ∀ {f : (ZMod 2)[X]}, f.Monic → f.natDegree = d →
      ∃ m : ℕ, ∃ h : (ZMod 2)[X],
        h.Monic ∧ ¬ (X ^ 2 + X + 1 : (ZMod 2)[X]) ∣ h ∧ f = (X ^ 2 + X + 1) ^ m * h := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro f hfm hfdeg
    set P : (ZMod 2)[X] := X ^ 2 + X + 1
    have hPm : P.Monic := monic_and_natDegree_X_sq_add_X_add_one.1
    have hPdeg : P.natDegree = 2 := monic_and_natDegree_X_sq_add_X_add_one.2
    by_cases hdvd : P ∣ f
    · obtain ⟨f', rfl⟩ := hdvd
      have hf'm : f'.Monic := monic_of_mul_monic_left hPm hfm
      have hdeg_eq : P.natDegree + f'.natDegree = d := by
        rw [← hPm.natDegree_mul hf'm, hfdeg]
      rw [hPdeg] at hdeg_eq
      obtain ⟨m', h, hhm, hndvd, hf'eq⟩ := ih f'.natDegree (by omega) hf'm rfl
      refine ⟨m' + 1, h, hhm, hndvd, ?_⟩
      rw [pow_succ', mul_assoc, ← hf'eq]
    · exact ⟨0, f, hfm, hdvd, by simp⟩

/-- Over `ZMod 2`, factoring out the multiplicity `j - r` of the unique degree-`2` irreducible
`X ^ 2 + X + 1` decomposes `rootFreeMonicOmegaCount (ZMod 2) n j` in terms of
`degGeMonicOmegaCount (ZMod 2) 3`. -/
theorem rootFreeMonicOmegaCount_zmod_two_eq_sum_degGe_three (n j : ℕ) :
    rootFreeMonicOmegaCount (ZMod 2) n j =
      ∑ r ∈ Finset.range (j + 1),
        if 2 * (j - r) ≤ n then
          degGeMonicOmegaCount (ZMod 2) 3 (n - 2 * (j - r)) r
        else 0 := by
  classical
  set P : (ZMod 2)[X] := X ^ 2 + X + 1
  have hPm : P.Monic := monic_and_natDegree_X_sq_add_X_add_one.1
  have hPdeg : P.natDegree = 2 := monic_and_natDegree_X_sq_add_X_add_one.2
  have hPirr : Irreducible P := irreducible_X_sq_add_X_add_one_zmod_two
  let fiber (r : ℕ) : Finset (ZMod 2)[X] :=
    if 2 * (j - r) ≤ n then
      (degGeMonicPolysOfDegree (ZMod 2) 3 (n - 2 * (j - r))).filter fun h ↦ polyBigOmega h = r
    else ∅
  have hrhs : (∑ r ∈ Finset.range (j + 1),
      if 2 * (j - r) ≤ n then
        degGeMonicOmegaCount (ZMod 2) 3 (n - 2 * (j - r)) r
      else 0) = ((Finset.range (j + 1)).sigma fiber).card := by
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    dsimp only [fiber]
    split_ifs with hle
    · rw [degGeMonicOmegaCount_def]
    · simp
  rw [hrhs, rootFreeMonicOmegaCount_def]
  symm
  refine Finset.card_bij (fun p _ ↦ P ^ (j - p.1) * p.2) ?_ ?_ ?_
  · rintro ⟨r, h⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp
    obtain ⟨hr_lt, hmem⟩ := hp
    dsimp only [fiber] at hmem
    split_ifs at hmem with hle
    · rw [Finset.mem_filter, mem_degGeMonicPolysOfDegree] at hmem
      obtain ⟨⟨hhm, hhdeg, hhge⟩, hhΩ⟩ := hmem
      rw [Finset.mem_filter, mem_rootFreeMonicPolysOfDegree]
      have hPpow_m : (P ^ (j - r)).Monic := hPm.pow (j - r)
      refine ⟨⟨hPpow_m.mul hhm, ?_, ?_⟩, ?_⟩
      · rw [hPpow_m.natDegree_mul hhm, hPm.natDegree_pow, hPdeg, mul_comm, hhdeg]
        omega
      · rw [not_isRoot_iff_irreducible_natDegree]
        intro q hq hdvd
        rcases hq.prime.dvd_or_dvd hdvd with hdvdP | hdvdh
        · have hassoc : Associated q P := hq.associated_of_dvd hPirr (hq.prime.dvd_of_dvd_pow hdvdP)
          rw [natDegree_eq_of_degree_eq (degree_eq_degree_of_associated hassoc), hPdeg]
        · exact le_trans (by decide : 2 ≤ 3) (hhge q hq hdvdh)
      · rw [polyBigOmega_mul hPpow_m.ne_zero hhm.ne_zero, polyBigOmega_pow hPm.ne_zero,
          polyBigOmega_irreducible hPirr, mul_one, hhΩ]
        omega
    · exact (Finset.notMem_empty h hmem).elim
  · rintro ⟨r₁, h₁⟩ hp₁ ⟨r₂, h₂⟩ hp₂ (heq : P ^ (j - r₁) * h₁ = P ^ (j - r₂) * h₂)
    simp only [Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
    obtain ⟨hr₁_lt, hm₁⟩ := hp₁
    obtain ⟨hr₂_lt, hm₂⟩ := hp₂
    dsimp only [fiber] at hm₁ hm₂
    split_ifs at hm₁ with hle₁; swap; · exact (Finset.notMem_empty _ hm₁).elim
    split_ifs at hm₂ with hle₂; swap; · exact (Finset.notMem_empty _ hm₂).elim
    rw [Finset.mem_filter, mem_degGeMonicPolysOfDegree] at hm₁ hm₂
    have hndvd₁ : ¬ P ∣ h₁ := fun hdvd ↦ by
      have := hm₁.1.2.2 P hPirr hdvd; omega
    have hndvd₂ : ¬ P ∣ h₂ := fun hdvd ↦ by
      have := hm₂.1.2.2 P hPirr hdvd; omega
    have hm_eq : j - r₁ = j - r₂ := by
      rcases lt_trichotomy (j - r₁) (j - r₂) with hlt | heqm | hgt
      · exfalso
        have hsplit : j - r₂ = (j - r₁) + ((j - r₂) - (j - r₁)) := by omega
        rw [hsplit, pow_add, mul_assoc] at heq
        have h1 : h₁ = P ^ ((j - r₂) - (j - r₁)) * h₂ :=
          mul_left_cancel₀ (pow_ne_zero _ hPm.ne_zero) heq
        have hdvdP : P ∣ P ^ ((j - r₂) - (j - r₁)) := dvd_pow_self P (by omega)
        exact hndvd₁ (h1 ▸ dvd_mul_of_dvd_left hdvdP h₂)
      · exact heqm
      · exfalso
        have hsplit : j - r₁ = (j - r₂) + ((j - r₁) - (j - r₂)) := by omega
        rw [hsplit, pow_add, mul_assoc] at heq
        have h2 : P ^ ((j - r₁) - (j - r₂)) * h₁ = h₂ :=
          mul_left_cancel₀ (pow_ne_zero _ hPm.ne_zero) heq
        have hdvdP : P ∣ P ^ ((j - r₁) - (j - r₂)) := dvd_pow_self P (by omega)
        exact hndvd₂ (h2 ▸ dvd_mul_of_dvd_left hdvdP h₁)
    obtain rfl : r₁ = r₂ := by omega
    obtain rfl : h₁ = h₂ := mul_left_cancel₀ (pow_ne_zero _ hPm.ne_zero) heq
    rfl
  · intro f hf
    rw [Finset.mem_filter, mem_rootFreeMonicPolysOfDegree] at hf
    obtain ⟨⟨hfm, hfdeg, hfrf⟩, hfΩ⟩ := hf
    obtain ⟨m, h, hhm, hndvd, hfeq⟩ := exists_pow_X_sq_add_X_add_one_mul n hfm hfdeg
    have hPpow_m : (P ^ m).Monic := hPm.pow m
    have hΩ_eq : m + polyBigOmega h = j := by
      rw [← hfΩ, hfeq, polyBigOmega_mul hPpow_m.ne_zero hhm.ne_zero,
        polyBigOmega_pow hPm.ne_zero, polyBigOmega_irreducible hPirr, mul_one]
    have hdeg_eq : 2 * m + h.natDegree = n := by
      rw [← hfdeg, hfeq, hPpow_m.natDegree_mul hhm, hPm.natDegree_pow, hPdeg, mul_comm]
    have hh_deg3 : ∀ q : (ZMod 2)[X], Irreducible q → q ∣ h → 3 ≤ q.natDegree := by
      intro q hq hqdvd
      have hq_ge2 : 2 ≤ q.natDegree :=
        not_isRoot_iff_irreducible_natDegree.mp hfrf q hq
          (hfeq ▸ dvd_mul_of_dvd_right hqdvd _)
      by_contra hlt3
      have hq2 : q.natDegree = 2 := by omega
      have hlc : q.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hq.ne_zero
      let q₀ : (ZMod 2)[X] := C q.leadingCoeff⁻¹ * q
      have hassoc : Associated q q₀ :=
        (associated_unit_mul_left q _ ((IsUnit.mk0 _ (inv_ne_zero hlc)).map C)).symm
      have hq₀_mon : q₀.Monic := by
        rw [Monic.def, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ hlc]
      have hq₀_mem : q₀ ∈ monicIrreduciblesFinset (ZMod 2) 2 :=
        mem_monicIrreduciblesFinset.mpr
          ⟨hq₀_mon, hassoc.irreducible_iff.mp hq,
            by rw [natDegree_C_mul (inv_ne_zero hlc), hq2]⟩
      rw [monicIrreduciblesFinset_zmod_two_two, Finset.mem_singleton] at hq₀_mem
      exact hndvd (hq₀_mem ▸ hassoc.dvd_iff_dvd_left.mp hqdvd)
    set r := j - m
    have hmr : j - r = m := by omega
    refine ⟨⟨r, h⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      dsimp only [fiber]
      have hle_mr : 2 * (j - r) ≤ n := by omega
      simp only [hle_mr, ↓reduceIte, Finset.mem_filter, mem_degGeMonicPolysOfDegree]
      exact ⟨⟨hhm, by omega, hh_deg3⟩, by omega⟩
    · dsimp only
      rw [hmr, ← hfeq]

/-- Benchmark evaluation: `N'(2, 1) = 1` over `ZMod 2` (the single irreducible `X ^ 2 + X + 1`). -/
theorem rootFreeMonicOmegaCount_zmod_two_two_one :
    rootFreeMonicOmegaCount (ZMod 2) 2 1 = 1 := by
  rw [rootFreeMonicOmegaCount_one_right (by decide), monicIrreducibleCount_two, Nat.card_zmod]
  decide

/-- Benchmark evaluation: `N'(2, 1) = 3` over `ZMod 3`. -/
theorem rootFreeMonicOmegaCount_zmod_three_two_one :
    rootFreeMonicOmegaCount (ZMod 3) 2 1 = 3 := by
  rw [rootFreeMonicOmegaCount_one_right (by decide), monicIrreducibleCount_two, Nat.card_zmod]
  decide

/-- Benchmark evaluation: `N'(3, 1) = 2` over `ZMod 2` (`X ^ 3 + X + 1` and `X ^ 3 + X ^ 2 + 1`). -/
theorem rootFreeMonicOmegaCount_zmod_two_three_one :
    rootFreeMonicOmegaCount (ZMod 2) 3 1 = 2 := by
  rw [rootFreeMonicOmegaCount_one_right (by decide),
    monicIrreducibleCount_prime (ZMod 2) Nat.prime_three, Nat.card_zmod]
  decide

/-- Benchmark evaluation: `N'(4, 2) = 1` over `ZMod 2` (namely `(X ^ 2 + X + 1) ^ 2`), exercising
`rootFreeMonicOmegaCount_zmod_two_eq_sum_degGe_three`. -/
theorem rootFreeMonicOmegaCount_zmod_two_four_two :
    rootFreeMonicOmegaCount (ZMod 2) 4 2 = 1 := by
  rw [rootFreeMonicOmegaCount_zmod_two_eq_sum_degGe_three]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    show 2 * (2 - 0) ≤ 4 by decide, show 2 * (2 - 1) ≤ 4 by decide,
    show 2 * (2 - 2) ≤ 4 by decide, ↓reduceIte]
  change degGeMonicOmegaCount (ZMod 2) 3 0 0 + degGeMonicOmegaCount (ZMod 2) 3 2 1 +
    degGeMonicOmegaCount (ZMod 2) 3 4 2 = 1
  rw [degGeMonicOmegaCount_zero_zero,
    degGeMonicOmegaCount_eq_zero_of_lt (by decide),
    degGeMonicOmegaCount_eq_zero_of_lt (by decide)]

/-- Benchmark evaluation: `N(4, 2) = 5` over `ZMod 2` (`4` products of linear × cubic irreducibles
plus `(X ^ 2 + X + 1) ^ 2`), instantiating `monicOmegaCount_eq_sum_rootFreeMonicOmegaCount` at
`n = 4`, `k = 2`. -/
theorem monicOmegaCount_zmod_two_four_two :
    monicOmegaCount (ZMod 2) 4 2 = 5 := by
  rw [monicOmegaCount_eq_sum_rootFreeMonicOmegaCount (ZMod 2) (by decide) (by norm_num),
    show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide,
    Finset.sum_pair (by decide), Nat.card_zmod]
  change (2 - 1 + 2 - 1).choose (2 - 1) * rootFreeMonicOmegaCount (ZMod 2) 3 1 +
    (2 - 2 + 2 - 1).choose (2 - 1) * rootFreeMonicOmegaCount (ZMod 2) 4 2 = 5
  rw [rootFreeMonicOmegaCount_zmod_two_three_one, rootFreeMonicOmegaCount_zmod_two_four_two]
  decide

/-- Benchmark evaluation over `ZMod 3` (`q = 3 > 2`): `#𝓢(2) = 6`. -/
theorem card_splitMonicPolysOfDegree_zmod_three_two :
    (splitMonicPolysOfDegree (ZMod 3) 2).card = 6 := by
  rw [card_splitMonicPolysOfDegree, Nat.card_zmod]
  decide

/-- Benchmark evaluation over `ZMod 3` (`q = 3 > 2`): `N(3, 1) = 8`, instantiating
`monicOmegaCount_eq_sum_rootFreeMonicOmegaCount` at `n = 3`, `k = 1`. -/
theorem monicOmegaCount_zmod_three_three_one :
    monicOmegaCount (ZMod 3) 3 1 = 8 := by
  rw [monicOmegaCount_eq_sum_rootFreeMonicOmegaCount (ZMod 3) (by decide) (by norm_num),
    Finset.Icc_self, Finset.sum_singleton, Nat.card_zmod]
  change (1 - 1 + 3 - 1).choose (3 - 1) * rootFreeMonicOmegaCount (ZMod 3) 3 1 = 8
  rw [rootFreeMonicOmegaCount_one_right (by decide),
    monicIrreducibleCount_prime (ZMod 3) Nat.prime_three, Nat.card_zmod]
  decide

end ZModTwoAndWitnesses

end Papers.arxiv_2206_12743
