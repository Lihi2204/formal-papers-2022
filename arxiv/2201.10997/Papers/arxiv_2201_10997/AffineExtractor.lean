module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Svyatoslav Gryaznov, Pavel Pudlák, Navid
   Talebanfard, "Linear Branching Programs and Directional Affine Extractors", arXiv:2201.10997v1,
   https://arxiv.org/abs/2201.10997, DOI: https://doi.org/10.4230/LIPIcs.CCC.2022.4. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.Finite.Trace
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.RingTheory.Trace.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Trace Maps, Affine Extractors, Bent Functions, and Directional Affine Extractors

This module formalizes finite-field trace duality, affine extractors and dispersers,
Fourier analysis of bent functions over `ZMod 2`-vector spaces, and the explicit
cubic trace construction of directional affine extractors from Gryaznov, Pudlák, and
Talebanfard, "Linear Branching Programs and Directional Affine Extractors"
(`arXiv:2201.10997v1`).

All definitions and theorems are formulated over a finite `ZMod 2`-vector space `E`,
with Boolean functions modeled as `E → ZMod 2`, affine subspaces as
`AffineSubspace (ZMod 2) E`, and linear forms as `Module.Dual (ZMod 2) E`.

## Main declarations

- `traceDualEquiv`: the `ZMod p`-linear equivalence identifying a finite field `F` with its
  dual `Module.Dual (ZMod p) F` via `μ ↦ (x ↦ Tr(μ * x))`.
- `exists_eq_trace_mul`: every `ZMod p`-linear functional on a finite field `F` is uniquely
  of the form `x ↦ Tr(μ * x)` and vanishes iff `μ = 0`.
- `exists_eq_trace_mul_comp`: characterization of `ZMod 2`-linear Boolean functions on `E`
  via trace after fixing `φ : E ≃ₗ[ZMod 2] F`.
- `pmOne`, `bias`, `biasOn`, `card_affineSubspace_eq_two_pow`: `±1` encoding, global and
  subspace biases, and cardinality of affine subspaces.
- `IsAffineDisperser`, `IsAffineExtractor`, `isAffineExtractor_iff_eq_dim`: affine dispersers,
  affine extractors, and equivalence of the "dimension `≥ d`" and "dimension `= d`" formulations.
- `directionalDeriv`, `IsDirectionalAffineExtractor`, `IsDirectionalAffineDisperser`:
  directional derivatives and directional affine extractors/dispersers.
- `fourierCoeff`, `IsBent`, `sum_fourierCoeff_sq`, `IsBent.even_finrank`,
  `IsBent.isAffineExtractor`, `IsBent.isAffineDisperser`: Fourier coefficients, Parseval's
  identity, and the bent-function affine extractor bound.
- `traceQuad`, `traceQuad_isBent`, `traceQuad_isAffineExtractor`,
  `traceQuad_isAffineDisperser`: quadratic trace bent functions.
- `traceTriple`, `traceTriple_isDirectionalAffineExtractor`,
  `traceTriple_isDirectionalAffineDisperser`: explicit cubic trace directional affine extractor.
- `finEquivGaloisField`, `finThreeMulEquiv`, `traceTripleFin`,
  `traceTripleFin_isDirectionalAffineExtractor`, `traceTripleFin_isDirectionalAffineDisperser`:
  concrete instantiation on `Fin (3 * k) → ZMod 2` via `GaloisField 2 k`.

## Source correspondence

Corresponds to `mixedness.tex` (`arXiv:2201.10997v1`):
- Section 2.1 (Proposition 4, `mixedness.tex:245-251`; Proposition 5, `mixedness.tex:255-257`):
  `traceDualEquiv`, `exists_eq_trace_mul`, `exists_eq_trace_mul_comp`.
- Section 2.2 (`mixedness.tex:261-277`): `bias`, `biasOn`, `IsAffineDisperser`,
  `IsAffineExtractor`, `isAffineExtractor_iff_eq_dim`, `IsAffineExtractor.isAffineDisperser`.
- Section 4 (Definition 11, `mixedness.tex:334-338`; Lemma 12, `mixedness.tex:370-373`; Lemma 13,
  `mixedness.tex:376-383`; Theorem 14, `mixedness.tex:415-422`):
  `directionalDeriv`, `IsDirectionalAffineExtractor`, `IsDirectionalAffineDisperser`,
  `fourierCoeff`, `IsBent`, `IsBent.isAffineExtractor`, `IsBent.isAffineDisperser`,
  `traceQuad_isBent`, `traceQuad_isAffineExtractor`, `traceQuad_isAffineDisperser`,
  `traceTriple_isDirectionalAffineExtractor`, `traceTriple_isDirectionalAffineDisperser`,
  and `traceTripleFin_isDirectionalAffineExtractor`.
-/

public section

namespace Papers.arxiv_2201_10997

/-! ### Section 2.1: The trace map -/

section TraceMap

/-- The `ZMod p`-linear equivalence `F ≃ₗ[ZMod p] Module.Dual (ZMod p) F` sending `μ`
to the linear functional `x ↦ Algebra.trace (ZMod p) F (μ * x)`. -/
noncomputable def traceDualEquiv (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Finite F]
    [Algebra (ZMod p) F] : F ≃ₗ[ZMod p] Module.Dual (ZMod p) F :=
  LinearEquiv.ofBijective (Algebra.traceForm (ZMod p) F) <| by
    have : FiniteDimensional (ZMod p) F := Module.Finite.of_finite
    have hinj : Function.Injective (Algebra.traceForm (ZMod p) F) := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro μ hμ
      have hnondeg := traceForm_nondegenerate (ZMod p) F
      refine hnondeg.1 μ fun x ↦ ?_
      exact DFunLike.congr_fun hμ x
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).mp hinj⟩

@[simp]
theorem traceDualEquiv_apply (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Finite F]
    [Algebra (ZMod p) F] (μ x : F) :
    traceDualEquiv p F μ x = Algebra.trace (ZMod p) F (μ * x) := by
  change Algebra.traceForm (ZMod p) F μ x = _
  simp [Algebra.traceForm_apply]

@[simp]
theorem trace_mul_traceDualEquiv_symm (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [Finite F]
    [Algebra (ZMod p) F] (π : Module.Dual (ZMod p) F) (x : F) :
    Algebra.trace (ZMod p) F ((traceDualEquiv p F).symm π * x) = π x := by
  rw [← traceDualEquiv_apply p F, (traceDualEquiv p F).apply_symm_apply]

/-- Every `ZMod p`-linear functional `π` on a finite field `F` is uniquely represented as
`x ↦ Algebra.trace (ZMod p) F (μ * x)` for some `μ : F`, and `π = 0` iff `μ = 0`. -/
theorem exists_eq_trace_mul (p : ℕ) [Fact p.Prime] {F : Type*} [Field F] [Finite F]
    [Algebra (ZMod p) F] (π : Module.Dual (ZMod p) F) :
    ∃! μ : F, (∀ x : F, π x = Algebra.trace (ZMod p) F (μ * x)) ∧ (π = 0 ↔ μ = 0) := by
  refine ⟨(traceDualEquiv p F).symm π, ⟨fun x ↦ (trace_mul_traceDualEquiv_symm p F π x).symm,
    ?_⟩, ?_⟩
  · rw [LinearEquiv.map_eq_zero_iff]
  · rintro μ ⟨hμ, -⟩
    apply (traceDualEquiv p F).injective
    ext x
    rw [traceDualEquiv_apply, (traceDualEquiv p F).apply_symm_apply]
    exact (hμ x).symm

/-- Given a `ZMod 2`-linear isomorphism `φ : E ≃ₗ[ZMod 2] F` to a finite field `F`, every
`ZMod 2`-linear functional on `E` is uniquely of the form `x ↦ Algebra.trace (ZMod 2) F (μ * φ x)`.
-/
theorem exists_eq_trace_mul_comp {E F : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [Field F] [Finite F] [Algebra (ZMod 2) F] (φ : E ≃ₗ[ZMod 2] F)
    (π : Module.Dual (ZMod 2) E) :
    ∃! μ : F, ∀ x : E, π x = Algebra.trace (ZMod 2) F (μ * φ x) := by
  let π' : Module.Dual (ZMod 2) F := π.comp φ.symm.toLinearMap
  obtain ⟨μ, ⟨hμ, -⟩, huniq⟩ := exists_eq_trace_mul 2 π'
  refine ⟨μ, fun x ↦ ?_, fun μ' hμ' ↦ huniq μ' ⟨fun y ↦ ?_, ?_⟩⟩
  · have h := hμ (φ x)
    simpa [π'] using h
  · have h := hμ' (φ.symm y)
    simpa [π'] using h
  · constructor
    · intro h0
      apply (traceDualEquiv 2 F).injective
      ext y
      rw [traceDualEquiv_apply, map_zero, LinearMap.zero_apply]
      have h := hμ' (φ.symm y)
      simp only [LinearEquiv.apply_symm_apply] at h
      have hy : π' y = 0 := by rw [h0]; rfl
      simpa [π', ← h] using hy
    · intro h0
      ext y
      have h := hμ' (φ.symm y)
      simp only [h0, zero_mul, map_zero, LinearEquiv.apply_symm_apply] at h
      simpa [π'] using h

end TraceMap

/-! ### Section 2.2: `±1` encoding, biases, affine extractors and dispersers -/

section PmOne

/-- The `±1` encoding `b ↦ (-1 : ℝ) ^ b.val` of an element of `ZMod 2`. -/
def pmOne (b : ZMod 2) : ℝ := (-1 : ℝ) ^ b.val

/-- Definitional unfolding of `pmOne`. -/
theorem pmOne_def (b : ZMod 2) : pmOne b = (-1 : ℝ) ^ b.val := by rfl

@[simp]
theorem pmOne_zero : pmOne 0 = 1 := by
  simp [pmOne]

@[simp]
theorem pmOne_one : pmOne 1 = -1 := by
  simp [pmOne, ZMod.val_one]

private lemma zmod2_eq_zero_or_one (b : ZMod 2) : b = 0 ∨ b = 1 := by
  fin_cases b
  · left; rfl
  · right; rfl

private lemma zmod2_one_add_one : (1 + 1 : ZMod 2) = 0 := rfl

private lemma zmod2_eq_one_of_ne_zero {b : ZMod 2} (hb : b ≠ 0) : b = 1 :=
  (zmod2_eq_zero_or_one b).resolve_left hb

@[simp]
theorem pmOne_add (a b : ZMod 2) : pmOne (a + b) = pmOne a * pmOne b := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
    simp [zmod2_one_add_one]

@[simp]
theorem abs_pmOne (b : ZMod 2) : |pmOne b| = 1 := by
  rcases zmod2_eq_zero_or_one b with rfl | rfl <;> simp

@[simp]
theorem pmOne_sq (b : ZMod 2) : pmOne b ^ 2 = 1 := by
  rcases zmod2_eq_zero_or_one b with rfl | rfl <;> simp

@[simp]
theorem pmOne_eq_pmOne_iff (a b : ZMod 2) : pmOne a = pmOne b ↔ a = b := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
    norm_num

/-- Every value of `pmOne` is nonzero. -/
theorem pmOne_ne_zero (b : ZMod 2) : pmOne b ≠ 0 := by
  rcases zmod2_eq_zero_or_one b with rfl | rfl <;> norm_num

/-- Upper bound `pmOne b ≤ 1`. -/
theorem pmOne_le_one (b : ZMod 2) : pmOne b ≤ 1 := by
  rcases zmod2_eq_zero_or_one b with rfl | rfl <;> norm_num

/-- Lower bound `-1 ≤ pmOne b`. -/
theorem neg_one_le_pmOne (b : ZMod 2) : -1 ≤ pmOne b := by
  rcases zmod2_eq_zero_or_one b with rfl | rfl <;> norm_num

/-- `pmOne b = 1` if and only if `b = 0`. -/
theorem pmOne_eq_one_iff (b : ZMod 2) : pmOne b = 1 ↔ b = 0 := by
  rcases zmod2_eq_zero_or_one b with rfl | rfl <;> norm_num

/-- `pmOne b = -1` if and only if `b = 1`. -/
theorem pmOne_eq_neg_one_iff (b : ZMod 2) : pmOne b = -1 ↔ b = 1 := by
  rcases zmod2_eq_zero_or_one b with rfl | rfl <;> norm_num

end PmOne

section ZMod2Helpers

variable {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]

private lemma add_self_zmod2 (x : E) : x + x = 0 := by
  have h : (2 : ZMod 2) • x = 0 := by
    have h2 : (2 : ZMod 2) = 0 := rfl
    rw [h2, zero_smul]
  simpa [two_smul] using h

private lemma neg_eq_self_zmod2 (x : E) : -x = x :=
  neg_eq_of_add_eq_zero_left (add_self_zmod2 x)

private lemma sub_eq_add_zmod2 (x y : E) : x - y = x + y := by
  rw [sub_eq_add_neg, neg_eq_self_zmod2]

end ZMod2Helpers

section GlobalBias

variable {E : Type*} [Fintype E]

/-- The global bias `|E_{x}[(-1)^{f(x)}]|` of a Boolean function `f : E → ZMod 2`. -/
noncomputable def bias (f : E → ZMod 2) : ℝ :=
  |(∑ x : E, pmOne (f x)) / (Fintype.card E : ℝ)|

/-- Definitional unfolding of `bias`. -/
theorem bias_def (f : E → ZMod 2) :
    bias f = |(∑ x : E, pmOne (f x)) / (Fintype.card E : ℝ)| := by rfl

/-- `bias` is nonnegative. -/
theorem bias_nonneg (f : E → ZMod 2) : 0 ≤ bias f :=
  abs_nonneg _

/-- The global bias of `f` is at most `1`. -/
theorem bias_le_one (f : E → ZMod 2) : bias f ≤ 1 := by
  rw [bias_def]
  by_cases hc : Fintype.card E = 0
  · simp [hc]
  · have hpos : (0 : ℝ) < (Fintype.card E : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc)
    rw [abs_div, abs_of_pos hpos, div_le_one hpos]
    calc
      |∑ x : E, pmOne (f x)| ≤ ∑ x : E, |pmOne (f x)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ _x : E, (1 : ℝ) := by simp
      _ = (Fintype.card E : ℝ) := by simp

end GlobalBias

section AffineDisperserDefs

variable {E E' : Type*} [AddCommGroup E] [Module (ZMod 2) E]
  [AddCommGroup E'] [Module (ZMod 2) E']

/-- `f : E → ZMod 2` is an affine disperser for dimension `d` if `f` is nonconstant on every
nonempty affine subspace of dimension at least `d`. -/
@[expose]
def IsAffineDisperser (d : ℕ) (f : E → ZMod 2) : Prop :=
  ∀ S : AffineSubspace (ZMod 2) E,
    (S : Set E).Nonempty → d ≤ Module.finrank (ZMod 2) S.direction →
    ¬ ∃ c : ZMod 2, ∀ x ∈ S, f x = c

/-- Monotonicity of `IsAffineDisperser` in dimension. -/
theorem IsAffineDisperser.mono {d₁ d₂ : ℕ} {f : E → ZMod 2}
    (hf : IsAffineDisperser d₁ f) (hd : d₁ ≤ d₂) :
    IsAffineDisperser d₂ f :=
  fun S hS hdim ↦ hf S hS (hd.trans hdim)

/-- Transport of `IsAffineDisperser` along a `ZMod 2`-linear equivalence. -/
theorem IsAffineDisperser.comp_linearEquiv (e : E ≃ₗ[ZMod 2] E') {d : ℕ}
    {f : E' → ZMod 2} (hf : IsAffineDisperser d f) :
    IsAffineDisperser d (f ∘ e) := by
  intro S hS hdim ⟨c, hc⟩
  have hS' : ((S.map e.toAffineMap : AffineSubspace (ZMod 2) E') : Set E').Nonempty := by
    obtain ⟨p, hp⟩ := hS
    exact ⟨e p, AffineSubspace.mem_map.mpr ⟨p, hp, rfl⟩⟩
  have hdim' : d ≤ Module.finrank (ZMod 2) (S.map e.toAffineMap).direction := by
    rw [AffineSubspace.map_direction, LinearMap.toAffineMap_linear,
      LinearEquiv.finrank_map_eq e S.direction]
    exact hdim
  refine hf (S.map e.toAffineMap) hS' hdim' ⟨c, fun y hy ↦ ?_⟩
  obtain ⟨x, hx, rfl⟩ := AffineSubspace.mem_map.mp hy
  exact hc x hx

/-- Equivalence characterization of `IsAffineDisperser` under precomposition with a linear
equivalence. -/
theorem isAffineDisperser_comp_linearEquiv_iff (e : E ≃ₗ[ZMod 2] E') {d : ℕ}
    {f : E' → ZMod 2} :
    IsAffineDisperser d (f ∘ e) ↔ IsAffineDisperser d f := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_linearEquiv e⟩
  have h' := h.comp_linearEquiv e.symm
  have hcomp : (f ∘ e) ∘ e.symm = f := by
    ext x
    simp
  rwa [hcomp] at h'

end AffineDisperserDefs

section BiasAndExtractors

variable {E E' : Type*} [AddCommGroup E] [Module (ZMod 2) E] [Fintype E]
  [AddCommGroup E'] [Module (ZMod 2) E'] [Fintype E']

private lemma card_space_eq_two_pow : Fintype.card E = 2 ^ Module.finrank (ZMod 2) E := by
  simpa [ZMod.card] using (Module.card_eq_pow_finrank (K := ZMod 2) (V := E))

/-- The cardinality of a nonempty affine subspace `S` of a finite `ZMod 2`-vector space equals
`2 ^ Module.finrank (ZMod 2) S.direction`. -/
theorem card_affineSubspace_eq_two_pow {S : AffineSubspace (ZMod 2) E}
    (hS : (S : Set E).Nonempty) [DecidablePred (· ∈ S)] :
    (Finset.univ.filter (· ∈ S)).card = 2 ^ Module.finrank (ZMod 2) S.direction := by
  classical
  obtain ⟨p, hp⟩ := hS
  let e : S.direction ≃ {x : E // x ∈ S} :=
    { toFun := fun v ↦ ⟨(v : E) + p, AffineSubspace.vadd_mem_of_mem_direction v.2 hp⟩
      invFun := fun x ↦ ⟨(x : E) - p, AffineSubspace.vsub_mem_direction x.2 hp⟩
      left_inv := fun v ↦ by ext; simp
      right_inv := fun x ↦ by ext; simp }
  have h1 : (Finset.univ.filter (· ∈ S)).card = Fintype.card {x : E // x ∈ S} := by
    rw [Fintype.card_subtype]
  rw [h1, ← Fintype.card_congr e]
  simpa [ZMod.card] using (Module.card_eq_pow_finrank (K := ZMod 2) (V := S.direction))

/-- The bias `|E_{x ∈ S}[(-1)^{f(x)}]|` of `f : E → ZMod 2` restricted to an affine subspace `S`.
-/
noncomputable def biasOn (f : E → ZMod 2) (S : AffineSubspace (ZMod 2) E) : ℝ := by
  classical
  exact |(∑ x ∈ Finset.univ.filter (· ∈ S), pmOne (f x)) /
    ((Finset.univ.filter (· ∈ S)).card : ℝ)|

/-- Definitional unfolding of `biasOn` for any decidability instance on membership in `S`. -/
theorem biasOn_def (f : E → ZMod 2) (S : AffineSubspace (ZMod 2) E) [DecidablePred (· ∈ S)] :
    biasOn f S =
      |(∑ x ∈ Finset.univ.filter (· ∈ S), pmOne (f x)) /
        ((Finset.univ.filter (· ∈ S)).card : ℝ)| := by
  unfold biasOn
  congr!

/-- `biasOn` is nonnegative. -/
theorem biasOn_nonneg (f : E → ZMod 2) (S : AffineSubspace (ZMod 2) E) : 0 ≤ biasOn f S := by
  classical
  rw [biasOn_def]
  exact abs_nonneg _

@[simp]
theorem biasOn_top (f : E → ZMod 2) : biasOn f ⊤ = bias f := by
  classical
  rw [biasOn_def, bias_def]
  have hfilt : Finset.univ.filter (· ∈ (⊤ : AffineSubspace (ZMod 2) E)) = Finset.univ := by
    ext x
    simp
  rw [hfilt, Finset.card_univ]

/-- The bias of `f` on any affine subspace `S` is at most `1`. -/
theorem biasOn_le_one (f : E → ZMod 2) (S : AffineSubspace (ZMod 2) E) : biasOn f S ≤ 1 := by
  classical
  rw [biasOn_def]
  set s := Finset.univ.filter (· ∈ S)
  by_cases hs : s.card = 0
  · simp [hs]
  · have hpos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs)
    rw [abs_div, abs_of_pos hpos, div_le_one hpos]
    calc
      |∑ x ∈ s, pmOne (f x)| ≤ ∑ x ∈ s, |pmOne (f x)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ _x ∈ s, (1 : ℝ) := by simp
      _ = (s.card : ℝ) := by simp

/-- On a nonempty affine subspace `S`, `biasOn f S = 1` if and only if `f` is constant on `S`. -/
theorem biasOn_eq_one_iff_const (f : E → ZMod 2) {S : AffineSubspace (ZMod 2) E}
    (hS : (S : Set E).Nonempty) :
    biasOn f S = 1 ↔ ∃ c : ZMod 2, ∀ x ∈ S, f x = c := by
  classical
  rw [biasOn_def]
  set s := Finset.univ.filter (· ∈ S)
  have hs_ne : s.Nonempty := by
    obtain ⟨p, hp⟩ := hS
    exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩⟩
  have hpos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs_ne.card_pos
  rw [abs_div, abs_of_pos hpos, div_eq_one_iff_eq hpos.ne', abs_eq hpos.le]
  constructor
  · rintro (h | h)
    · refine ⟨0, fun x hx ↦ ?_⟩
      have hsum : ∑ y ∈ s, pmOne (f y) = ∑ _y ∈ s, (1 : ℝ) := by simpa using h
      have hmem : x ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
      have hpt := (Finset.sum_eq_sum_iff_of_le (fun y _ ↦ pmOne_le_one (f y))).mp hsum x hmem
      exact (pmOne_eq_one_iff (f x)).mp hpt
    · refine ⟨1, fun x hx ↦ ?_⟩
      have hsum : ∑ y ∈ s, (-pmOne (f y)) = ∑ _y ∈ s, (1 : ℝ) := by
        rw [Finset.sum_neg_distrib, h, neg_neg]
        simp
      have hmem : x ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
      have hpt := (Finset.sum_eq_sum_iff_of_le
        (fun y _ ↦ by linarith [neg_one_le_pmOne (f y)])).mp hsum x hmem
      exact (pmOne_eq_neg_one_iff (f x)).mp (by linarith)
  · rintro ⟨c, hc⟩
    have hsum : ∑ x ∈ s, pmOne (f x) = (s.card : ℝ) * pmOne c := by
      calc
        ∑ x ∈ s, pmOne (f x) = ∑ _x ∈ s, pmOne c := by
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          rw [hc x (Finset.mem_filter.mp hx).2]
        _ = (s.card : ℝ) * pmOne c := by simp
    rw [hsum]
    rcases zmod2_eq_zero_or_one c with rfl | rfl
    · left; simp
    · right; simp

/-- Global `bias f = 1` if and only if `f` is constant. -/
theorem bias_eq_one_iff_const (f : E → ZMod 2) :
    bias f = 1 ↔ ∃ c : ZMod 2, ∀ x : E, f x = c := by
  rw [← biasOn_top, biasOn_eq_one_iff_const f ⟨0, AffineSubspace.mem_top _ _ _⟩]
  simp

/-- `biasOn` is invariant under pushing an affine subspace forward along a linear equivalence. -/
theorem biasOn_map (e : E ≃ₗ[ZMod 2] E') (f : E' → ZMod 2) (S : AffineSubspace (ZMod 2) E) :
    biasOn f (S.map e.toAffineMap) = biasOn (f ∘ e) S := by
  classical
  rw [biasOn_def, biasOn_def]
  have hfilt : Finset.univ.filter (· ∈ S.map e.toAffineMap) =
      (Finset.univ.filter (· ∈ S)).map e.toEquiv.toEmbedding := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.coe_toEmbedding, LinearEquiv.coe_toEquiv, AffineSubspace.mem_map,
      LinearMap.coe_toAffineMap]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, rfl⟩
  rw [hfilt, Finset.sum_map, Finset.card_map]
  rfl

/-- `f : E → ZMod 2` is an affine extractor for dimension `d` with bias `ε` if `biasOn f S ≤ ε`
for every nonempty affine subspace `S` of dimension at least `d`. -/
@[expose]
def IsAffineExtractor (d : ℕ) (ε : ℝ) (f : E → ZMod 2) : Prop :=
  ∀ S : AffineSubspace (ZMod 2) E,
    (S : Set E).Nonempty → d ≤ Module.finrank (ZMod 2) S.direction →
    biasOn f S ≤ ε

/-- Monotonicity of `IsAffineExtractor` in dimension and bias. -/
theorem IsAffineExtractor.mono {d₁ d₂ : ℕ} {ε₁ ε₂ : ℝ} {f : E → ZMod 2}
    (hf : IsAffineExtractor d₁ ε₁ f) (hd : d₁ ≤ d₂) (hε : ε₁ ≤ ε₂) :
    IsAffineExtractor d₂ ε₂ f :=
  fun S hS hdim ↦ (hf S hS (hd.trans hdim)).trans hε

/-- An affine extractor for dimension `d` with bias `ε < 1` is an affine disperser for
dimension `d`. -/
theorem IsAffineExtractor.isAffineDisperser {d : ℕ} {ε : ℝ} {f : E → ZMod 2}
    (hf : IsAffineExtractor d ε f) (hε : ε < 1) : IsAffineDisperser d f := by
  intro S hS hdim hconst
  have h1 := (biasOn_eq_one_iff_const f hS).mpr hconst
  have h2 := hf S hS hdim
  linarith

/-- Equivalence between requiring bias `≤ ε` on all affine subspaces of dimension `≥ d` and on
all affine subspaces of dimension `= d`. -/
theorem isAffineExtractor_iff_eq_dim {d : ℕ} {ε : ℝ} {f : E → ZMod 2} :
    IsAffineExtractor d ε f ↔
      ∀ S : AffineSubspace (ZMod 2) E,
        (S : Set E).Nonempty → Module.finrank (ZMod 2) S.direction = d →
        biasOn f S ≤ ε := by
  classical
  constructor
  · intro hf S hS hdim
    exact hf S hS hdim.ge
  · intro hf S hS hdim
    obtain ⟨p, hp⟩ := hS
    set m := Module.finrank (ZMod 2) S.direction
    have hfin : Module.finrank (ZMod 2) ((Fin d → ZMod 2) × (Fin (m - d) → ZMod 2)) =
        Module.finrank (ZMod 2) S.direction := by
      rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun]
      omega
    let e : ((Fin d → ZMod 2) × (Fin (m - d) → ZMod 2)) ≃ₗ[ZMod 2] S.direction :=
      LinearEquiv.ofFinrankEq _ _ hfin
    let ι₁ : (Fin d → ZMod 2) →ₗ[ZMod 2] E :=
      S.direction.subtype.comp (e.toLinearMap.comp (LinearMap.inl (ZMod 2) _ _))
    have hι₁_inj : Function.Injective ι₁ :=
      Subtype.val_injective.comp (e.injective.comp (LinearMap.inl_injective))
    let W : Submodule (ZMod 2) E := LinearMap.range ι₁
    have hW_dim : Module.finrank (ZMod 2) W = d := by
      rw [LinearMap.finrank_range_of_inj hι₁_inj, Module.finrank_fin_fun]
    let q : (Fin (m - d) → ZMod 2) → E := fun u ↦ (e (0, u) : E) + p
    let Su : (Fin (m - d) → ZMod 2) → AffineSubspace (ZMod 2) E :=
      fun u ↦ AffineSubspace.mk' (q u) W
    have hSu_sum : ∀ u : Fin (m - d) → ZMod 2,
        ∑ x ∈ Finset.univ.filter (· ∈ Su u), pmOne (f x) =
          ∑ w : Fin d → ZMod 2, pmOne (f ((e (w, u) : E) + p)) := by
      intro u
      have hbij : Finset.univ.filter (· ∈ Su u) =
          Finset.univ.image (fun w : Fin d → ZMod 2 ↦ (e (w, u) : E) + p) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Su,
          AffineSubspace.mem_mk', vsub_eq_sub, W, LinearMap.mem_range]
        constructor
        · rintro ⟨w, hw⟩
          refine ⟨w, ?_⟩
          have hw' : (e (w, 0) : E) = x - q u := hw
          have he : (e (w, u) : E) = (e (w, 0) : E) + (e (0, u) : E) := by
            have hadd : ((w, u) : (Fin d → ZMod 2) × (Fin (m - d) → ZMod 2)) =
                (w, 0) + (0, u) := by
              ext <;> simp
            rw [hadd, map_add, Submodule.coe_add]
          rw [he, hw']
          dsimp only [q]
          abel
        · rintro ⟨w, rfl⟩
          refine ⟨w, ?_⟩
          have he : (e (w, u) : E) = (e (w, 0) : E) + (e (0, u) : E) := by
            have hadd : ((w, u) : (Fin d → ZMod 2) × (Fin (m - d) → ZMod 2)) =
                (w, 0) + (0, u) := by
              ext <;> simp
            rw [hadd, map_add, Submodule.coe_add]
          simp [ι₁, q, he]
      rw [hbij, Finset.sum_image]
      intro w₁ _ w₂ _ h
      have h' : e (w₁, u) = e (w₂, u) := Subtype.ext (add_right_cancel h)
      exact congrArg Prod.fst (e.injective h')
    have hS_sum : ∑ x ∈ Finset.univ.filter (· ∈ S), pmOne (f x) =
        ∑ u : Fin (m - d) → ZMod 2, ∑ x ∈ Finset.univ.filter (· ∈ Su u), pmOne (f x) := by
      have hbij : Finset.univ.filter (· ∈ S) =
          Finset.univ.image (fun z : (Fin d → ZMod 2) × (Fin (m - d) → ZMod 2) ↦
            (e z : E) + p) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hx
          refine ⟨e.symm ⟨x - p, AffineSubspace.vsub_mem_direction hx hp⟩, ?_⟩
          simp
        · rintro ⟨z, rfl⟩
          exact AffineSubspace.vadd_mem_of_mem_direction (e z).2 hp
      rw [hbij, Finset.sum_image]
      · simp_rw [hSu_sum]
        rw [Fintype.sum_prod_type_right]
      · intro z₁ _ z₂ _ h
        exact e.injective (Subtype.ext (add_right_cancel h))
    have hSu_bound : ∀ u : Fin (m - d) → ZMod 2,
        |∑ x ∈ Finset.univ.filter (· ∈ Su u), pmOne (f x)| ≤ ε * (2 : ℝ) ^ d := by
      intro u
      have hne : (Su u : Set E).Nonempty := ⟨q u, AffineSubspace.self_mem_mk' (q u) W⟩
      have hdir : Module.finrank (ZMod 2) (Su u).direction = d := by
        rw [AffineSubspace.direction_mk', hW_dim]
      have hle := hf (Su u) hne hdir
      rw [biasOn_def, card_affineSubspace_eq_two_pow hne, hdir, Nat.cast_pow, Nat.cast_ofNat] at hle
      have hpos : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
      rwa [abs_div, abs_of_pos hpos, div_le_iff₀ hpos] at hle
    rw [biasOn_def, card_affineSubspace_eq_two_pow ⟨p, hp⟩, Nat.cast_pow, Nat.cast_ofNat]
    have hpos_m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    rw [abs_div, abs_of_pos hpos_m, div_le_iff₀ hpos_m, hS_sum]
    calc
      |∑ u : Fin (m - d) → ZMod 2, ∑ x ∈ Finset.univ.filter (· ∈ Su u), pmOne (f x)|
          ≤ ∑ u : Fin (m - d) → ZMod 2,
              |∑ x ∈ Finset.univ.filter (· ∈ Su u), pmOne (f x)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _u : Fin (m - d) → ZMod 2, (ε * (2 : ℝ) ^ d) :=
            Finset.sum_le_sum fun u _ ↦ hSu_bound u
      _ = (Fintype.card (Fin (m - d) → ZMod 2) : ℝ) * (ε * (2 : ℝ) ^ d) := by simp
      _ = (2 : ℝ) ^ (m - d) * (ε * (2 : ℝ) ^ d) := by simp [ZMod.card]
      _ = ε * (2 : ℝ) ^ ((m - d) + d) := by rw [pow_add]; ring
      _ = ε * (2 : ℝ) ^ m := by rw [Nat.sub_add_cancel hdim]

/-- Transport of `IsAffineExtractor` along a `ZMod 2`-linear equivalence. -/
theorem IsAffineExtractor.comp_linearEquiv (e : E ≃ₗ[ZMod 2] E') {d : ℕ} {ε : ℝ}
    {f : E' → ZMod 2} (hf : IsAffineExtractor d ε f) :
    IsAffineExtractor d ε (f ∘ e) := by
  intro S hS hdim
  rw [← biasOn_map e f S]
  have hS' : ((S.map e.toAffineMap : AffineSubspace (ZMod 2) E') : Set E').Nonempty := by
    obtain ⟨p, hp⟩ := hS
    exact ⟨e p, AffineSubspace.mem_map.mpr ⟨p, hp, rfl⟩⟩
  have hdim' : d ≤ Module.finrank (ZMod 2) (S.map e.toAffineMap).direction := by
    rw [AffineSubspace.map_direction, LinearMap.toAffineMap_linear,
      LinearEquiv.finrank_map_eq e S.direction]
    exact hdim
  exact hf (S.map e.toAffineMap) hS' hdim'

/-- Equivalence characterization of `IsAffineExtractor` under precomposition with a linear
equivalence. -/
theorem isAffineExtractor_comp_linearEquiv_iff (e : E ≃ₗ[ZMod 2] E') {d : ℕ} {ε : ℝ}
    {f : E' → ZMod 2} :
    IsAffineExtractor d ε (f ∘ e) ↔ IsAffineExtractor d ε f := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_linearEquiv e⟩
  have h' := h.comp_linearEquiv e.symm
  have hcomp : (f ∘ e) ∘ e.symm = f := by
    ext x
    simp
  rwa [hcomp] at h'

end BiasAndExtractors

/-! ### Section 4: Directional derivatives, bent functions, and explicit construction -/

section DirectionalDeriv

/-- The directional derivative `D_a f(x) = f(x + a) + f(x)` of a Boolean function `f` in
direction `a`. -/
@[expose]
def directionalDeriv {E : Type*} [Add E] (a : E) (f : E → ZMod 2) (x : E) : ZMod 2 :=
  f (x + a) + f x

@[simp]
theorem directionalDeriv_apply {E : Type*} [Add E] (a : E) (f : E → ZMod 2) (x : E) :
    directionalDeriv a f x = f (x + a) + f x := rfl

/-- Directional derivatives commute with precomposition by a linear equivalence. -/
theorem directionalDeriv_comp_linearEquiv {E E' : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    [AddCommGroup E'] [Module (ZMod 2) E'] (e : E ≃ₗ[ZMod 2] E') (a : E) (f : E' → ZMod 2) :
    directionalDeriv a (f ∘ e) = directionalDeriv (e a) f ∘ e := by
  ext x
  simp [directionalDeriv, map_add]

/-- `f : E → ZMod 2` is a directional affine disperser for dimension `d` if every directional
derivative `directionalDeriv a f` (`a ≠ 0`) is an affine disperser for dimension `d`. -/
@[expose]
def IsDirectionalAffineDisperser {E : Type*} [AddCommGroup E] [Module (ZMod 2) E]
    (d : ℕ) (f : E → ZMod 2) : Prop :=
  ∀ a : E, a ≠ 0 → IsAffineDisperser d (directionalDeriv a f)

/-- Transport of `IsDirectionalAffineDisperser` along a `ZMod 2`-linear equivalence. -/
theorem IsDirectionalAffineDisperser.comp_linearEquiv {E E' : Type*}
    [AddCommGroup E] [Module (ZMod 2) E] [AddCommGroup E'] [Module (ZMod 2) E']
    (e : E ≃ₗ[ZMod 2] E') {d : ℕ} {f : E' → ZMod 2} (hf : IsDirectionalAffineDisperser d f) :
    IsDirectionalAffineDisperser d (f ∘ e) := by
  intro a ha
  rw [directionalDeriv_comp_linearEquiv]
  exact (hf (e a) (by rwa [map_ne_zero_iff e e.injective])).comp_linearEquiv e

end DirectionalDeriv

section DirectionalAndBent

variable {E E' : Type*} [AddCommGroup E] [Module (ZMod 2) E] [Fintype E]
  [AddCommGroup E'] [Module (ZMod 2) E'] [Fintype E']

/-- `f : E → ZMod 2` is a directional affine extractor for dimension `d` with bias `ε` if
every directional derivative `directionalDeriv a f` (`a ≠ 0`) is an affine extractor for
dimension `d` with bias `ε`. -/
@[expose]
def IsDirectionalAffineExtractor (d : ℕ) (ε : ℝ) (f : E → ZMod 2) : Prop :=
  ∀ a : E, a ≠ 0 → IsAffineExtractor d ε (directionalDeriv a f)

/-- A directional affine extractor for dimension `d` with bias `ε < 1` is a directional affine
disperser for dimension `d`. -/
theorem IsDirectionalAffineExtractor.isDirectionalAffineDisperser {d : ℕ} {ε : ℝ}
    {f : E → ZMod 2} (hf : IsDirectionalAffineExtractor d ε f) (hε : ε < 1) :
    IsDirectionalAffineDisperser d f :=
  fun a ha ↦ (hf a ha).isAffineDisperser hε

/-- Transport of `IsDirectionalAffineExtractor` along a `ZMod 2`-linear equivalence. -/
theorem IsDirectionalAffineExtractor.comp_linearEquiv (e : E ≃ₗ[ZMod 2] E') {d : ℕ} {ε : ℝ}
    {f : E' → ZMod 2} (hf : IsDirectionalAffineExtractor d ε f) :
    IsDirectionalAffineExtractor d ε (f ∘ e) := by
  intro a ha
  rw [directionalDeriv_comp_linearEquiv]
  exact (hf (e a) (by rwa [map_ne_zero_iff e e.injective])).comp_linearEquiv e

/-- Normalized Fourier coefficient `E_x[(-1)^{f(x)} (-1)^{α(x)}]` of a Boolean function `f`
at a linear form `α : Module.Dual (ZMod 2) E`. -/
noncomputable def fourierCoeff (f : E → ZMod 2) (α : Module.Dual (ZMod 2) E) : ℝ :=
  (∑ x : E, pmOne (f x) * pmOne (α x)) / (Fintype.card E : ℝ)

/-- Definitional unfolding of `fourierCoeff`. -/
theorem fourierCoeff_def (f : E → ZMod 2) (α : Module.Dual (ZMod 2) E) :
    fourierCoeff f α = (∑ x : E, pmOne (f x) * pmOne (α x)) / (Fintype.card E : ℝ) := by rfl

/-- A Boolean function `f : E → ZMod 2` is bent if all its Fourier coefficients have the same
absolute value. -/
def IsBent (f : E → ZMod 2) : Prop :=
  ∀ α β : Module.Dual (ZMod 2) E, |fourierCoeff f α| = |fourierCoeff f β|

private lemma finite_dual (V : Type*) [AddCommGroup V] [Module (ZMod 2) V] [Finite V] :
    Finite (Module.Dual (ZMod 2) V) :=
  Finite.of_injective (fun α : Module.Dual (ZMod 2) V ↦ (α : V → ZMod 2)) DFunLike.coe_injective

private lemma card_dual_eq_card [Fintype (Module.Dual (ZMod 2) E)] :
    Fintype.card (Module.Dual (ZMod 2) E) = Fintype.card E := by
  have : FiniteDimensional (ZMod 2) E := Module.Finite.of_finite
  rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := Module.Dual (ZMod 2) E),
    Module.card_eq_pow_finrank (K := ZMod 2) (V := E), Subspace.dual_finrank_eq]

private lemma sum_pmOne_dual_eval [Fintype (Module.Dual (ZMod 2) E)] [DecidableEq E] (x : E) :
    ∑ α : Module.Dual (ZMod 2) E, pmOne (α x) = if x = 0 then (Fintype.card E : ℝ) else 0 := by
  by_cases hx : x = 0
  · subst hx
    simp [card_dual_eq_card]
  · simp only [hx, ↓reduceIte]
    have hex : ∃ β : Module.Dual (ZMod 2) E, β x ≠ 0 := by
      by_contra h
      push Not at h
      have heval : Module.Dual.eval (ZMod 2) E x = 0 := LinearMap.ext h
      exact hx ((Module.eval_apply_eq_zero_iff (K := ZMod 2) (V := E) x).mp heval)
    obtain ⟨β, hβ⟩ := hex
    have hβ1 : β x = 1 := zmod2_eq_one_of_ne_zero hβ
    have hshift : ∑ α : Module.Dual (ZMod 2) E, pmOne (α x) =
        ∑ α : Module.Dual (ZMod 2) E, pmOne ((α + β) x) :=
      (Equiv.sum_comp (Equiv.addRight β) (fun α : Module.Dual (ZMod 2) E ↦ pmOne (α x))).symm
    have hneg : ∑ α : Module.Dual (ZMod 2) E, pmOne ((α + β) x) =
        - ∑ α : Module.Dual (ZMod 2) E, pmOne (α x) := by
      calc
        ∑ α : Module.Dual (ZMod 2) E, pmOne ((α + β) x) =
            ∑ α : Module.Dual (ZMod 2) E, (pmOne (α x) * (-1)) := by
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          rw [LinearMap.add_apply, pmOne_add, hβ1, pmOne_one]
        _ = - ∑ α : Module.Dual (ZMod 2) E, pmOne (α x) := by
          rw [← Finset.sum_mul]
          ring
    linarith

/-- Parseval's identity for Boolean functions on a finite `ZMod 2`-vector space `E`. -/
theorem sum_fourierCoeff_sq [Fintype (Module.Dual (ZMod 2) E)] (f : E → ZMod 2) :
    ∑ α : Module.Dual (ZMod 2) E, fourierCoeff f α ^ 2 = 1 := by
  classical
  have hcard_pos : (0 : ℝ) < (Fintype.card E : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hcard_ne : (Fintype.card E : ℝ) ≠ 0 := hcard_pos.ne'
  have h1 : ∑ α : Module.Dual (ZMod 2) E, fourierCoeff f α ^ 2 =
      (∑ α : Module.Dual (ZMod 2) E,
        (∑ x : E, pmOne (f x) * pmOne (α x)) * (∑ y : E, pmOne (f y) * pmOne (α y))) /
        ((Fintype.card E : ℝ) ^ 2) := by
    rw [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [fourierCoeff_def]
    ring
  rw [h1]
  have hnum : ∑ α : Module.Dual (ZMod 2) E,
        (∑ x : E, pmOne (f x) * pmOne (α x)) * (∑ y : E, pmOne (f y) * pmOne (α y)) =
      (Fintype.card E : ℝ) ^ 2 := by
    calc
      ∑ α : Module.Dual (ZMod 2) E,
          (∑ x : E, pmOne (f x) * pmOne (α x)) * (∑ y : E, pmOne (f y) * pmOne (α y))
          = ∑ α : Module.Dual (ZMod 2) E, ∑ x : E, ∑ y : E,
              (pmOne (f x) * pmOne (f y)) * pmOne (α (x + y)) := by
            refine Finset.sum_congr rfl fun α _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            rw [map_add, pmOne_add]
            ring
      _ = ∑ x : E, ∑ y : E, (pmOne (f x) * pmOne (f y)) *
            ∑ α : Module.Dual (ZMod 2) E, pmOne (α (x + y)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            rw [Finset.mul_sum]
      _ = ∑ x : E, ∑ y : E, (pmOne (f x) * pmOne (f y)) *
            (if x + y = 0 then (Fintype.card E : ℝ) else 0) := by
            simp_rw [sum_pmOne_dual_eval]
      _ = ∑ x : E, (Fintype.card E : ℝ) := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            have hiff : ∀ y : E, x + y = 0 ↔ y = x := fun y ↦ by
              constructor
              · intro h
                have : y = -x := eq_neg_of_add_eq_zero_right h
                rwa [neg_eq_self_zmod2] at this
              · intro hy
                rw [hy]
                exact add_self_zmod2 x
            simp_rw [hiff]
            rw [Finset.sum_eq_single x]
            · simp only [↓reduceIte, ← sq, pmOne_sq, one_mul]
            · intro y _ hyx
              simp [hyx]
            · intro hx
              exact absurd (Finset.mem_univ x) hx
      _ = (Fintype.card E : ℝ) ^ 2 := by
            simp [sq]
  rw [hnum, div_self (pow_ne_zero 2 hcard_ne)]

/-- Every Fourier coefficient of a bent function satisfies
`|fourierCoeff f α| ^ 2 = ((2 : ℝ) ^ Module.finrank (ZMod 2) E)⁻¹`. -/
theorem IsBent.abs_fourierCoeff_sq {f : E → ZMod 2} (hf : IsBent f)
    (α : Module.Dual (ZMod 2) E) :
    |fourierCoeff f α| ^ 2 = ((2 : ℝ) ^ Module.finrank (ZMod 2) E)⁻¹ := by
  let _ : Fintype (Module.Dual (ZMod 2) E) := @Fintype.ofFinite _ (finite_dual E)
  have hparseval := sum_fourierCoeff_sq f
  have hconst : ∑ β : Module.Dual (ZMod 2) E, fourierCoeff f β ^ 2 =
      (Fintype.card (Module.Dual (ZMod 2) E) : ℝ) * |fourierCoeff f α| ^ 2 := by
    calc
      ∑ β : Module.Dual (ZMod 2) E, fourierCoeff f β ^ 2
          = ∑ β : Module.Dual (ZMod 2) E, |fourierCoeff f β| ^ 2 := by
            simp_rw [sq_abs]
      _ = ∑ _β : Module.Dual (ZMod 2) E, |fourierCoeff f α| ^ 2 := by
            refine Finset.sum_congr rfl fun β _ ↦ ?_
            rw [hf β α]
      _ = (Fintype.card (Module.Dual (ZMod 2) E) : ℝ) * |fourierCoeff f α| ^ 2 := by simp
  rw [hconst, card_dual_eq_card, card_space_eq_two_pow, Nat.cast_pow, Nat.cast_ofNat] at hparseval
  exact eq_inv_of_mul_eq_one_right hparseval

/-- Any finite `ZMod 2`-vector space supporting a bent function has even dimension. -/
theorem IsBent.even_finrank {f : E → ZMod 2} (hf : IsBent f) :
    Even (Module.finrank (ZMod 2) E) := by
  set n := Module.finrank (ZMod 2) E
  have hsq := hf.abs_fourierCoeff_sq 0
  rw [sq_abs, fourierCoeff_def, card_space_eq_two_pow, Nat.cast_pow, Nat.cast_ofNat] at hsq
  simp only [LinearMap.zero_apply, pmOne_zero, mul_one] at hsq
  let s : ℤ := ∑ x : E, (-1 : ℤ) ^ (f x).val
  have hs_cast : (s : ℝ) = ∑ x : E, pmOne (f x) := by
    simp [s, pmOne_def]
  rw [← hs_cast] at hsq
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hreal : (s : ℝ) ^ 2 = (2 : ℝ) ^ n := by
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hpos.ne')] at hsq
    calc
      (s : ℝ) ^ 2 = ((2 : ℝ) ^ n)⁻¹ * ((2 : ℝ) ^ n) ^ 2 := hsq
      _ = (2 : ℝ) ^ n := by field_simp
  have hnat_real : ((s.natAbs ^ 2 : ℕ) : ℝ) = ((2 ^ n : ℕ) : ℝ) := by
    have hsq_int : ((s.natAbs ^ 2 : ℕ) : ℤ) = s ^ 2 := by
      rw [Nat.cast_pow, Int.natAbs_sq]
    have hcast : ((s.natAbs ^ 2 : ℕ) : ℝ) = (((s.natAbs ^ 2 : ℕ) : ℤ) : ℝ) := by norm_cast
    rw [hcast, hsq_int, Int.cast_pow, hreal]
    norm_cast
  have hnat : s.natAbs ^ 2 = 2 ^ n := Nat.cast_injective hnat_real
  have hfac := congrArg (fun m : ℕ ↦ m.factorization 2) hnat
  simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    Nat.Prime.factorization_self Nat.prime_two, mul_one] at hfac
  exact ⟨s.natAbs.factorization 2, by omega⟩

/-- Every Fourier coefficient of a bent function satisfies
`|fourierCoeff f α| = 2 ^ (-(finrank E / 2))`. -/
theorem IsBent.abs_fourierCoeff {f : E → ZMod 2} (hf : IsBent f)
    (α : Module.Dual (ZMod 2) E) :
    |fourierCoeff f α| = (2 : ℝ) ^ (-((Module.finrank (ZMod 2) E / 2 : ℕ) : ℤ)) := by
  set n := Module.finrank (ZMod 2) E
  obtain ⟨m, hm⟩ := hf.even_finrank
  have hhalf : n / 2 = m := by omega
  have hsq := hf.abs_fourierCoeff_sq α
  have hrhs : ((2 : ℝ) ^ n)⁻¹ = ((2 : ℝ) ^ (-(m : ℤ))) ^ 2 := by
    rw [zpow_neg, zpow_natCast, inv_pow, ← pow_mul]
    congr 2
    omega
  rw [hrhs] at hsq
  have hnn₁ : 0 ≤ |fourierCoeff f α| := abs_nonneg _
  have hnn₂ : 0 ≤ (2 : ℝ) ^ (-(m : ℤ)) := zpow_nonneg (by norm_num) _
  rw [hhalf]
  nlinarith

omit [Fintype E] in
private lemma sum_pmOne_dualAnnihilator [Fintype (Module.Dual (ZMod 2) E)]
    (S : AffineSubspace (ZMod 2) E) [DecidablePred (· ∈ S)]
    [DecidablePred (· ∈ S.direction.dualAnnihilator)] {a : E} (ha : a ∈ S) (x : E) :
    ∑ α ∈ Finset.univ.filter (· ∈ S.direction.dualAnnihilator), pmOne (α (x + a)) =
      if x ∈ S then (2 : ℝ) ^ Module.finrank (ZMod 2) S.direction.dualAnnihilator else 0 := by
  have hmem_iff : x + a ∈ S.direction ↔ x ∈ S := by
    rw [← sub_eq_add_zmod2]
    exact AffineSubspace.vsub_right_mem_direction_iff_mem ha x
  by_cases hx : x ∈ S
  · simp only [hx, ↓reduceIte]
    have hdir : x + a ∈ S.direction := hmem_iff.mpr hx
    have hsum : ∑ α ∈ Finset.univ.filter (· ∈ S.direction.dualAnnihilator), pmOne (α (x + a)) =
        ((Finset.univ.filter (· ∈ S.direction.dualAnnihilator)).card : ℝ) := by
      calc
        ∑ α ∈ Finset.univ.filter (· ∈ S.direction.dualAnnihilator), pmOne (α (x + a))
            = ∑ _α ∈ Finset.univ.filter (· ∈ S.direction.dualAnnihilator), (1 : ℝ) := by
              refine Finset.sum_congr rfl fun α hα ↦ ?_
              have h0 : α (x + a) = 0 :=
                (Submodule.mem_dualAnnihilator α).mp (Finset.mem_filter.mp hα).2 (x + a) hdir
              rw [h0, pmOne_zero]
        _ = ((Finset.univ.filter (· ∈ S.direction.dualAnnihilator)).card : ℝ) := by simp
    rw [hsum]
    have hcard : (Finset.univ.filter (· ∈ S.direction.dualAnnihilator)).card =
        2 ^ Module.finrank (ZMod 2) S.direction.dualAnnihilator := by
      rw [← Fintype.card_subtype]
      simpa [ZMod.card] using
        (Module.card_eq_pow_finrank (K := ZMod 2) (V := S.direction.dualAnnihilator))
    rw [hcard, Nat.cast_pow, Nat.cast_ofNat]
  · simp only [hx, ↓reduceIte]
    have hnotdir : x + a ∉ S.direction := mt hmem_iff.mp hx
    have hex : ∃ β ∈ S.direction.dualAnnihilator, β (x + a) ≠ 0 := by
      by_contra h
      push Not at h
      exact hnotdir ((Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff
        S.direction (x + a)).mp h)
    obtain ⟨β, hβmem, hβne⟩ := hex
    have hβ1 : β (x + a) = 1 := zmod2_eq_one_of_ne_zero hβne
    set T := Finset.univ.filter (· ∈ S.direction.dualAnnihilator)
    have hshift : ∑ α ∈ T, pmOne (α (x + a)) = ∑ α ∈ T, pmOne ((α + β) (x + a)) := by
      refine Finset.sum_bij (fun α _ ↦ α + β) ?_ ?_ ?_ ?_
      · intro α hα
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hα ⊢
        exact S.direction.dualAnnihilator.add_mem hα hβmem
      · intro α₁ _ α₂ _ h
        exact add_right_cancel h
      · intro γ hγ
        refine ⟨γ + β, ?_, ?_⟩
        · simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hγ ⊢
          exact S.direction.dualAnnihilator.add_mem hγ hβmem
        · rw [add_assoc, add_self_zmod2, add_zero]
      · intro α _
        rw [add_assoc, add_self_zmod2, add_zero]
    have hneg : ∑ α ∈ T, pmOne ((α + β) (x + a)) = - ∑ α ∈ T, pmOne (α (x + a)) := by
      calc
        ∑ α ∈ T, pmOne ((α + β) (x + a)) = ∑ α ∈ T, (pmOne (α (x + a)) * (-1)) := by
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          rw [LinearMap.add_apply, pmOne_add, hβ1, pmOne_one]
        _ = - ∑ α ∈ T, pmOne (α (x + a)) := by
          rw [← Finset.sum_mul]
          ring
    linarith

private lemma biasOn_eq_abs_sum_dualAnnihilator [Fintype (Module.Dual (ZMod 2) E)]
    (f : E → ZMod 2) {S : AffineSubspace (ZMod 2) E}
    [DecidablePred (· ∈ S.direction.dualAnnihilator)] {a : E} (ha : a ∈ S) :
    biasOn f S =
      |∑ α ∈ Finset.univ.filter (· ∈ S.direction.dualAnnihilator),
        pmOne (α a) * fourierCoeff f α| := by
  classical
  have : FiniteDimensional (ZMod 2) E := Module.Finite.of_finite
  set k := Module.finrank (ZMod 2) S.direction
  set m := Module.finrank (ZMod 2) S.direction.dualAnnihilator
  set n := Module.finrank (ZMod 2) E
  have hkm : k + m = n := Subspace.finrank_add_finrank_dualAnnihilator_eq S.direction
  set T := Finset.univ.filter (· ∈ S.direction.dualAnnihilator)
  have hidentity : (2 : ℝ) ^ m * (∑ x ∈ Finset.univ.filter (· ∈ S), pmOne (f x)) =
      (2 : ℝ) ^ n * ∑ α ∈ T, pmOne (α a) * fourierCoeff f α := by
    have hcardE : (Fintype.card E : ℝ) = (2 : ℝ) ^ n := by
      rw [card_space_eq_two_pow, Nat.cast_pow, Nat.cast_ofNat]
    calc
      (2 : ℝ) ^ m * (∑ x ∈ Finset.univ.filter (· ∈ S), pmOne (f x))
          = ∑ x : E, pmOne (f x) * (if x ∈ S then (2 : ℝ) ^ m else 0) := by
            rw [Finset.mul_sum, Finset.sum_filter]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            split_ifs <;> ring
      _ = ∑ x : E, pmOne (f x) * ∑ α ∈ T, pmOne (α (x + a)) := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [sum_pmOne_dualAnnihilator S ha x]
      _ = ∑ α ∈ T, pmOne (α a) * ∑ x : E, pmOne (f x) * pmOne (α x) := by
            calc
              ∑ x : E, pmOne (f x) * ∑ α ∈ T, pmOne (α (x + a))
                  = ∑ x : E, ∑ α ∈ T, pmOne (f x) * pmOne (α (x + a)) := by
                    refine Finset.sum_congr rfl fun x _ ↦ Finset.mul_sum _ _ _
              _ = ∑ α ∈ T, ∑ x : E, pmOne (f x) * pmOne (α (x + a)) := Finset.sum_comm
              _ = ∑ α ∈ T, pmOne (α a) * ∑ x : E, pmOne (f x) * pmOne (α x) := by
                    refine Finset.sum_congr rfl fun α _ ↦ ?_
                    rw [Finset.mul_sum]
                    refine Finset.sum_congr rfl fun x _ ↦ ?_
                    rw [map_add, pmOne_add]
                    ring
      _ = (2 : ℝ) ^ n * ∑ α ∈ T, pmOne (α a) * fourierCoeff f α := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun α _ ↦ ?_
            rw [fourierCoeff_def, hcardE]
            have hne : ((2 : ℝ) ^ n) ≠ 0 := by positivity
            field_simp
  rw [biasOn_def, card_affineSubspace_eq_two_pow ⟨a, ha⟩, Nat.cast_pow, Nat.cast_ofNat]
  congr 1
  have hpos_m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hpos_k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  rw [div_eq_iff hpos_k.ne']
  have hpow : (2 : ℝ) ^ n = (2 : ℝ) ^ k * (2 : ℝ) ^ m := by
    rw [← pow_add, hkm]
  rw [hpow] at hidentity
  nlinarith

/-- Every bent function on a finite `ZMod 2`-vector space `E` is an affine extractor for
dimension `Module.finrank (ZMod 2) E / 2 + c` with bias at most `2 ^ (-c)`. -/
theorem IsBent.isAffineExtractor {f : E → ZMod 2} (hf : IsBent f) (c : ℕ) :
    IsAffineExtractor (Module.finrank (ZMod 2) E / 2 + c) ((2 : ℝ) ^ (-(c : ℤ))) f := by
  classical
  have : FiniteDimensional (ZMod 2) E := Module.Finite.of_finite
  let _ : Fintype (Module.Dual (ZMod 2) E) := @Fintype.ofFinite _ (finite_dual E)
  intro S hS hdim
  obtain ⟨a, ha⟩ := hS
  obtain ⟨r, hr⟩ := hf.even_finrank
  set k := Module.finrank (ZMod 2) S.direction
  set m := Module.finrank (ZMod 2) S.direction.dualAnnihilator
  set n := Module.finrank (ZMod 2) E
  have hkm : k + m = n := Subspace.finrank_add_finrank_dualAnnihilator_eq S.direction
  have hhalf : n / 2 = r := by omega
  have hmc : m + c ≤ r := by omega
  set T := Finset.univ.filter (· ∈ S.direction.dualAnnihilator)
  have hT_card : (T.card : ℝ) = (2 : ℝ) ^ m := by
    have hcard : T.card = 2 ^ m := by
      dsimp only [T]
      rw [← Fintype.card_subtype]
      simpa [ZMod.card] using
        (Module.card_eq_pow_finrank (K := ZMod 2) (V := S.direction.dualAnnihilator))
    rw [hcard, Nat.cast_pow, Nat.cast_ofNat]
  rw [biasOn_eq_abs_sum_dualAnnihilator f ha]
  calc
    |∑ α ∈ T, pmOne (α a) * fourierCoeff f α|
        ≤ ∑ α ∈ T, |pmOne (α a) * fourierCoeff f α| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ α ∈ T, |fourierCoeff f α| := by
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          rw [abs_mul, abs_pmOne, one_mul]
    _ = ∑ _α ∈ T, (2 : ℝ) ^ (-(r : ℤ)) := by
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          rw [hf.abs_fourierCoeff α, hhalf]
    _ = (2 : ℝ) ^ m * (2 : ℝ) ^ (-(r : ℤ)) := by
          simp [hT_card]
    _ ≤ (2 : ℝ) ^ (-(c : ℤ)) := by
          rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast]
          have hpos_r : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
          have hpos_c : (0 : ℝ) < (2 : ℝ) ^ c := by positivity
          rw [mul_inv_le_iff₀ hpos_r, inv_mul_eq_div, le_div_iff₀ hpos_c]
          rw [← pow_add]
          exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hmc

/-- Every bent function on a finite `ZMod 2`-vector space `E` is an affine disperser for
dimension `Module.finrank (ZMod 2) E / 2 + 1`. -/
theorem IsBent.isAffineDisperser {f : E → ZMod 2} (hf : IsBent f) :
    IsAffineDisperser (Module.finrank (ZMod 2) E / 2 + 1) f :=
  (hf.isAffineExtractor 1).isAffineDisperser (by norm_num)

end DirectionalAndBent

/-! ### Quadratic trace bent functions and cubic trace directional affine extractors -/

section TraceConstructions

variable {E F : Type*} [AddCommGroup E] [Module (ZMod 2) E]
  [Field F] [Algebra (ZMod 2) F]

/-- The quadratic trace function
`(x, y) ↦ Tr(a₀ * φ x * φ y + a₁ * φ x + a₂ * φ y + a₃)` on `E × E`. -/
noncomputable def traceQuad (φ : E ≃ₗ[ZMod 2] F) (a₀ a₁ a₂ a₃ : F) (p : E × E) : ZMod 2 :=
  Algebra.trace (ZMod 2) F (a₀ * φ p.1 * φ p.2 + a₁ * φ p.1 + a₂ * φ p.2 + a₃)

/-- Definitional unfolding of `traceQuad`. -/
theorem traceQuad_def (φ : E ≃ₗ[ZMod 2] F) (a₀ a₁ a₂ a₃ : F) (p : E × E) :
    traceQuad φ a₀ a₁ a₂ a₃ p =
      Algebra.trace (ZMod 2) F (a₀ * φ p.1 * φ p.2 + a₁ * φ p.1 + a₂ * φ p.2 + a₃) := by rfl

private lemma two_eq_zero_of_algebra_zmod2 : (2 : F) = 0 := by
  have h : algebraMap (ZMod 2) F (2 : ZMod 2) = 0 := by
    rw [show (2 : ZMod 2) = 0 from rfl, map_zero]
  rwa [map_ofNat] at h

/-- For `a₀ ≠ 0`, `traceQuad φ a₀ a₁ a₂ a₃` is a bent function on `E × E`. -/
theorem traceQuad_isBent [Fintype E] [Finite F] (φ : E ≃ₗ[ZMod 2] F)
    {a₀ : F} (ha₀ : a₀ ≠ 0) (a₁ a₂ a₃ : F) :
    IsBent (traceQuad φ a₀ a₁ a₂ a₃) := by
  let _ : Fintype F := Fintype.ofFinite F
  have hchar2 : (2 : F) = 0 := two_eq_zero_of_algebra_zmod2
  have hcoeff : ∀ α : Module.Dual (ZMod 2) (E × E),
      |fourierCoeff (traceQuad φ a₀ a₁ a₂ a₃) α| =
        |(∑ u : F, ∑ v : F, pmOne (Algebra.trace (ZMod 2) F (u * v))) /
          (Fintype.card (E × E) : ℝ)| := by
    intro α
    let α₁ : Module.Dual (ZMod 2) E := α.comp (LinearMap.inl (ZMod 2) E E)
    let α₂ : Module.Dual (ZMod 2) E := α.comp (LinearMap.inr (ZMod 2) E E)
    obtain ⟨μ₁, hμ₁, -⟩ := exists_eq_trace_mul_comp φ α₁
    obtain ⟨μ₂, hμ₂, -⟩ := exists_eq_trace_mul_comp φ α₂
    let b₁ : F := a₀⁻¹ * (a₁ + μ₁)
    let b₂ : F := a₀⁻¹ * (a₂ + μ₂)
    let b₃ : F := a₃ + a₀⁻¹ * (a₁ + μ₁) * (a₂ + μ₂)
    have halg : ∀ x y : F,
        a₀ * x * y + a₁ * x + a₂ * y + a₃ + μ₁ * x + μ₂ * y =
          a₀ * (x + b₂) * (y + b₁) + b₃ := by
      intro x y
      have ha₀_mul : a₀ * a₀⁻¹ = 1 := mul_inv_cancel₀ ha₀
      have hdiff : (a₀ * x * y + a₁ * x + a₂ * y + a₃ + μ₁ * x + μ₂ * y) -
          (a₀ * (x + b₂) * (y + b₁) + b₃) = 0 := by
        simp only [b₁, b₂, b₃]
        linear_combination
          -(x * (a₁ + μ₁) + y * (a₂ + μ₂) + a₀⁻¹ * (a₁ + μ₁) * (a₂ + μ₂)) * ha₀_mul -
            (a₀⁻¹ * (a₁ + μ₁) * (a₂ + μ₂)) * hchar2
      exact sub_eq_zero.mp hdiff
    have hsum : ∑ p : E × E, pmOne (traceQuad φ a₀ a₁ a₂ a₃ p) * pmOne (α p) =
        pmOne (Algebra.trace (ZMod 2) F b₃) *
          ∑ u : F, ∑ v : F, pmOne (Algebra.trace (ZMod 2) F (u * v)) := by
      rw [Fintype.sum_prod_type]
      have hstep : ∑ x : E, ∑ y : E,
            pmOne (traceQuad φ a₀ a₁ a₂ a₃ (x, y)) * pmOne (α (x, y)) =
          pmOne (Algebra.trace (ZMod 2) F b₃) *
            ∑ x : E, ∑ y : E,
              pmOne (Algebra.trace (ZMod 2) F (a₀ * (φ x + b₂) * (φ y + b₁))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        have hαxy : α (x, y) = α₁ x + α₂ y := by
          have hpair : ((x, y) : E × E) = (x, 0) + (0, y) := by simp
          rw [hpair, map_add]
          rfl
        rw [traceQuad_def, hαxy, hμ₁ x, hμ₂ y, ← pmOne_add, ← pmOne_add, ← map_add, ← map_add,
          ← add_assoc, halg (φ x) (φ y), add_comm _ b₃, map_add, pmOne_add]
      rw [hstep]
      congr 1
      let e₁ : E ≃ F := φ.toEquiv.trans ((Equiv.addRight b₂).trans (Equiv.mulLeft₀ a₀ ha₀))
      let e₂ : E ≃ F := φ.toEquiv.trans (Equiv.addRight b₁)
      calc
        ∑ x : E, ∑ y : E, pmOne (Algebra.trace (ZMod 2) F (a₀ * (φ x + b₂) * (φ y + b₁)))
            = ∑ x : E, ∑ v : F, pmOne (Algebra.trace (ZMod 2) F (e₁ x * v)) := by
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              exact Equiv.sum_comp e₂ (fun v ↦ pmOne (Algebra.trace (ZMod 2) F (e₁ x * v)))
        _ = ∑ u : F, ∑ v : F, pmOne (Algebra.trace (ZMod 2) F (u * v)) :=
              Equiv.sum_comp e₁ (fun u ↦ ∑ v : F, pmOne (Algebra.trace (ZMod 2) F (u * v)))
    rw [fourierCoeff_def, hsum, mul_div_assoc, abs_mul, abs_pmOne, one_mul]
  intro α β
  rw [hcoeff α, hcoeff β]

/-- For `a₀ ≠ 0`, `traceQuad φ a₀ a₁ a₂ a₃` is an affine extractor for dimension
`Module.finrank (ZMod 2) F + c` with bias at most `2 ^ (-c)`. -/
theorem traceQuad_isAffineExtractor [Fintype E] [Finite F] (φ : E ≃ₗ[ZMod 2] F)
    {a₀ : F} (ha₀ : a₀ ≠ 0) (a₁ a₂ a₃ : F) (c : ℕ) :
    IsAffineExtractor (Module.finrank (ZMod 2) F + c) ((2 : ℝ) ^ (-(c : ℤ)))
      (traceQuad φ a₀ a₁ a₂ a₃) := by
  have : FiniteDimensional (ZMod 2) E := Module.Finite.of_finite
  have hdim : Module.finrank (ZMod 2) (E × E) / 2 = Module.finrank (ZMod 2) F := by
    rw [Module.finrank_prod, φ.finrank_eq]
    omega
  rw [← hdim]
  exact (traceQuad_isBent φ ha₀ a₁ a₂ a₃).isAffineExtractor c

/-- For `a₀ ≠ 0`, `traceQuad φ a₀ a₁ a₂ a₃` is an affine disperser for dimension
`Module.finrank (ZMod 2) F + 1`. -/
theorem traceQuad_isAffineDisperser [Finite F] (φ : E ≃ₗ[ZMod 2] F)
    {a₀ : F} (ha₀ : a₀ ≠ 0) (a₁ a₂ a₃ : F) :
    IsAffineDisperser (Module.finrank (ZMod 2) F + 1) (traceQuad φ a₀ a₁ a₂ a₃) := by
  let _ : Fintype E := @Fintype.ofFinite E (Finite.of_equiv F φ.symm.toEquiv)
  exact (traceQuad_isAffineExtractor φ ha₀ a₁ a₂ a₃ 1).isAffineDisperser (by norm_num)

/-- The cubic trace function `(x, y, z) ↦ Tr(φ x * φ y * φ z)` on `E × E × E`. -/
noncomputable def traceTriple (φ : E ≃ₗ[ZMod 2] F) (p : E × E × E) : ZMod 2 :=
  Algebra.trace (ZMod 2) F (φ p.1 * φ p.2.1 * φ p.2.2)

/-- Definitional unfolding of `traceTriple`. -/
theorem traceTriple_def (φ : E ≃ₗ[ZMod 2] F) (p : E × E × E) :
    traceTriple φ p = Algebra.trace (ZMod 2) F (φ p.1 * φ p.2.1 * φ p.2.2) := by rfl

private lemma traceTriple_deriv_eq_traceQuad (φ : E ≃ₗ[ZMod 2] F)
    (a : E × E × E) (z₀ : E) (p : E × E) :
    directionalDeriv a (traceTriple φ) (p.1, p.2, z₀) =
      traceQuad φ (φ a.2.2) (φ a.2.1 * (φ z₀ + φ a.2.2))
        (φ a.1 * (φ z₀ + φ a.2.2)) (φ a.1 * φ a.2.1 * (φ z₀ + φ a.2.2)) p := by
  have hchar2 : (2 : F) = 0 := two_eq_zero_of_algebra_zmod2
  rw [directionalDeriv_apply, traceTriple_def, traceTriple_def, traceQuad_def, ← map_add]
  congr 1
  simp only [Prod.fst_add, Prod.snd_add, map_add]
  apply sub_eq_zero.mp
  linear_combination (φ p.1 * φ p.2 * φ z₀) * hchar2

private lemma traceTriple_isAffineExtractor_of_third_ne_zero [Fintype E] [Finite F]
    (φ : E ≃ₗ[ZMod 2] F) (c : ℕ) {a : E × E × E} (ha₃ : a.2.2 ≠ 0) :
    IsAffineExtractor (2 * Module.finrank (ZMod 2) F + c) ((2 : ℝ) ^ (-(c : ℤ)))
      (directionalDeriv a (traceTriple φ)) := by
  classical
  have : FiniteDimensional (ZMod 2) E := Module.Finite.of_finite
  set k := Module.finrank (ZMod 2) F
  have hE_dim : Module.finrank (ZMod 2) E = k := φ.finrank_eq
  intro S hS hdim
  let ι : E → (E × E) →ᵃ[ZMod 2] (E × E × E) := fun z₀ ↦
    { toFun := fun p ↦ (p.1, p.2, z₀)
      linear :=
        { toFun := fun p ↦ (p.1, p.2, 0)
          map_add' := fun p q ↦ by simp
          map_smul' := fun r p ↦ by simp }
      map_vadd' := fun p q ↦ by simp }
  let slice : E → AffineSubspace (ZMod 2) (E × E) := fun z₀ ↦ S.comap (ι z₀)
  have hslice_mem : ∀ z₀ (p : E × E), p ∈ slice z₀ ↔ (p.1, p.2, z₀) ∈ S :=
    fun _ _ ↦ Iff.rfl
  have hslice_dim : ∀ z₀ : E, (slice z₀ : Set (E × E)).Nonempty →
      k + c ≤ Module.finrank (ZMod 2) (slice z₀).direction := by
    intro z₀ hne
    have hne_bot : slice z₀ ≠ ⊥ := by
      intro hbot
      rw [hbot, AffineSubspace.bot_coe] at hne
      exact hne.ne_empty rfl
    have hdir : (slice z₀).direction = S.direction.comap (ι z₀).linear :=
      AffineSubspace.direction_comap hne_bot
    let π₃ : (E × E × E) →ₗ[ZMod 2] E := (LinearMap.snd (ZMod 2) E E).comp
      (LinearMap.snd (ZMod 2) E (E × E))
    let r : S.direction →ₗ[ZMod 2] E := π₃.comp S.direction.subtype
    let eker : (slice z₀).direction ≃ₗ[ZMod 2] LinearMap.ker r :=
      { toFun := fun p ↦ ⟨⟨(p.1.1, p.1.2, 0), by
          have hp : p.1 ∈ S.direction.comap (ι z₀).linear := hdir ▸ p.2
          exact hp⟩, rfl⟩
        invFun := fun q ↦ ⟨(q.1.1.1, q.1.1.2.1), by
          rw [hdir, Submodule.mem_comap]
          have hq0 : q.1.1.2.2 = 0 := q.2
          change (q.1.1.1, q.1.1.2.1, 0) ∈ S.direction
          rw [← hq0]
          exact q.1.2⟩
        map_add' := fun p q ↦ by ext <;> simp
        map_smul' := fun s p ↦ by ext <;> simp
        left_inv := fun p ↦ by ext <;> rfl
        right_inv := fun q ↦ by
          have hq0 : q.1.1.2.2 = 0 := q.2
          ext
          · rfl
          · rfl
          · exact hq0.symm }
    have hker_dim : Module.finrank (ZMod 2) (slice z₀).direction =
        Module.finrank (ZMod 2) (LinearMap.ker r) := eker.finrank_eq
    have hrk := LinearMap.finrank_range_add_finrank_ker r
    have hrange_le : Module.finrank (ZMod 2) (LinearMap.range r) ≤ k := by
      rw [← hE_dim]
      exact Submodule.finrank_le _
    omega
  have hslice_bound : ∀ z₀ : E,
      |∑ p ∈ Finset.univ.filter (· ∈ slice z₀),
          pmOne (directionalDeriv a (traceTriple φ) (p.1, p.2, z₀))| ≤
        (2 : ℝ) ^ (-(c : ℤ)) * ((Finset.univ.filter (· ∈ slice z₀)).card : ℝ) := by
    intro z₀
    by_cases hne : (slice z₀ : Set (E × E)).Nonempty
    · have ha₃' : φ a.2.2 ≠ 0 := (map_ne_zero_iff φ φ.injective).mpr ha₃
      have hextr := traceQuad_isAffineExtractor φ ha₃'
        (φ a.2.1 * (φ z₀ + φ a.2.2)) (φ a.1 * (φ z₀ + φ a.2.2))
        (φ a.1 * φ a.2.1 * (φ z₀ + φ a.2.2)) c
      have hbias := hextr (slice z₀) hne (hslice_dim z₀ hne)
      rw [biasOn_def] at hbias
      have hcard_pos : (0 : ℝ) < ((Finset.univ.filter (· ∈ slice z₀)).card : ℝ) := by
        obtain ⟨p, hp⟩ := hne
        exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr
          ⟨Finset.mem_univ p, hp⟩⟩)
      rw [abs_div, abs_of_pos hcard_pos, div_le_iff₀ hcard_pos] at hbias
      have hfun : ∑ p ∈ Finset.univ.filter (· ∈ slice z₀),
            pmOne (directionalDeriv a (traceTriple φ) (p.1, p.2, z₀)) =
          ∑ p ∈ Finset.univ.filter (· ∈ slice z₀),
            pmOne (traceQuad φ (φ a.2.2) (φ a.2.1 * (φ z₀ + φ a.2.2))
              (φ a.1 * (φ z₀ + φ a.2.2)) (φ a.1 * φ a.2.1 * (φ z₀ + φ a.2.2)) p) := by
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [traceTriple_deriv_eq_traceQuad]
      rwa [hfun]
    · have hempty : Finset.univ.filter (· ∈ slice z₀) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro p _ hp
        exact hne ⟨p, hp⟩
      simp [hempty]
  let reidx : (E × E × E) ≃ (E × E) × E :=
    { toFun := fun p ↦ ((p.1, p.2.1), p.2.2)
      invFun := fun q ↦ (q.1.1, q.1.2, q.2)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hsum_split : ∑ p ∈ Finset.univ.filter (· ∈ S),
        pmOne (directionalDeriv a (traceTriple φ) p) =
      ∑ z₀ : E, ∑ p ∈ Finset.univ.filter (· ∈ slice z₀),
        pmOne (directionalDeriv a (traceTriple φ) (p.1, p.2, z₀)) := by
    rw [Finset.sum_filter]
    have h1 := Equiv.sum_comp reidx.symm (fun p : E × E × E ↦
      if p ∈ S then pmOne (directionalDeriv a (traceTriple φ) p) else 0)
    rw [← h1, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun z₀ _ ↦ ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp [reidx, hslice_mem]
  have hcard_split : ((Finset.univ.filter (· ∈ S)).card : ℝ) =
      ∑ z₀ : E, ((Finset.univ.filter (· ∈ slice z₀)).card : ℝ) := by
    have hnat : (Finset.univ.filter (· ∈ S)).card =
        ∑ z₀ : E, (Finset.univ.filter (· ∈ slice z₀)).card := by
      simp_rw [Finset.card_filter]
      have h1 := Equiv.sum_comp reidx.symm (fun p : E × E × E ↦ if p ∈ S then 1 else 0)
      rw [← h1, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun z₀ _ ↦ ?_
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp [reidx, hslice_mem]
    exact_mod_cast hnat
  rw [biasOn_def]
  have hS_card_pos : (0 : ℝ) < ((Finset.univ.filter (· ∈ S)).card : ℝ) := by
    obtain ⟨p, hp⟩ := hS
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨p, Finset.mem_filter.mpr
      ⟨Finset.mem_univ p, hp⟩⟩)
  rw [abs_div, abs_of_pos hS_card_pos, div_le_iff₀ hS_card_pos, hsum_split]
  calc
    |∑ z₀ : E, ∑ p ∈ Finset.univ.filter (· ∈ slice z₀),
        pmOne (directionalDeriv a (traceTriple φ) (p.1, p.2, z₀))|
        ≤ ∑ z₀ : E, |∑ p ∈ Finset.univ.filter (· ∈ slice z₀),
            pmOne (directionalDeriv a (traceTriple φ) (p.1, p.2, z₀))| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ z₀ : E, (2 : ℝ) ^ (-(c : ℤ)) * ((Finset.univ.filter (· ∈ slice z₀)).card : ℝ) :=
          Finset.sum_le_sum fun z₀ _ ↦ hslice_bound z₀
    _ = (2 : ℝ) ^ (-(c : ℤ)) * ∑ z₀ : E, ((Finset.univ.filter (· ∈ slice z₀)).card : ℝ) := by
          rw [Finset.mul_sum]
    _ = (2 : ℝ) ^ (-(c : ℤ)) * ((Finset.univ.filter (· ∈ S)).card : ℝ) := by
          rw [hcard_split]

/-- The cubic trace function `(x, y, z) ↦ Tr(φ x * φ y * φ z)` is a directional affine
extractor for dimension `2 * Module.finrank (ZMod 2) F + c` with bias at most `2 ^ (-c)`. -/
theorem traceTriple_isDirectionalAffineExtractor [Fintype E] [Finite F]
    (φ : E ≃ₗ[ZMod 2] F) (c : ℕ) :
    IsDirectionalAffineExtractor (2 * Module.finrank (ZMod 2) F + c) ((2 : ℝ) ^ (-(c : ℤ)))
      (traceTriple φ) := by
  intro a ha
  by_cases ha₃ : a.2.2 ≠ 0
  · exact traceTriple_isAffineExtractor_of_third_ne_zero φ c ha₃
  · push Not at ha₃
    by_cases ha₂ : a.2.1 ≠ 0
    · let swap23 : (E × E × E) ≃ₗ[ZMod 2] (E × E × E) :=
        { toFun := fun p ↦ (p.1, p.2.2, p.2.1)
          invFun := fun p ↦ (p.1, p.2.2, p.2.1)
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      have hinv : traceTriple φ ∘ swap23 = traceTriple φ := by
        ext p
        simp only [Function.comp_apply, traceTriple_def, swap23, LinearEquiv.coe_mk,
          LinearMap.coe_mk, AddHom.coe_mk]
        congr 1
        ring
      have hderiv : directionalDeriv a (traceTriple φ) =
          directionalDeriv (swap23 a) (traceTriple φ) ∘ swap23 := by
        rw [← directionalDeriv_comp_linearEquiv swap23 a (traceTriple φ), hinv]
      rw [hderiv]
      exact (traceTriple_isAffineExtractor_of_third_ne_zero φ c
        (a := swap23 a) ha₂).comp_linearEquiv swap23
    · push Not at ha₂
      have ha₁ : a.1 ≠ 0 := by
        intro h1
        apply ha
        ext
        · exact h1
        · exact ha₂
        · exact ha₃
      let swap13 : (E × E × E) ≃ₗ[ZMod 2] (E × E × E) :=
        { toFun := fun p ↦ (p.2.2, p.2.1, p.1)
          invFun := fun p ↦ (p.2.2, p.2.1, p.1)
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      have hinv : traceTriple φ ∘ swap13 = traceTriple φ := by
        ext p
        simp only [Function.comp_apply, traceTriple_def, swap13, LinearEquiv.coe_mk,
          LinearMap.coe_mk, AddHom.coe_mk]
        congr 1
        ring
      have hderiv : directionalDeriv a (traceTriple φ) =
          directionalDeriv (swap13 a) (traceTriple φ) ∘ swap13 := by
        rw [← directionalDeriv_comp_linearEquiv swap13 a (traceTriple φ), hinv]
      rw [hderiv]
      exact (traceTriple_isAffineExtractor_of_third_ne_zero φ c
        (a := swap13 a) ha₁).comp_linearEquiv swap13

/-- The cubic trace function `(x, y, z) ↦ Tr(φ x * φ y * φ z)` is a directional affine
disperser for dimension `2 * Module.finrank (ZMod 2) F + 1`. -/
theorem traceTriple_isDirectionalAffineDisperser [Finite F]
    (φ : E ≃ₗ[ZMod 2] F) :
    IsDirectionalAffineDisperser (2 * Module.finrank (ZMod 2) F + 1) (traceTriple φ) := by
  let _ : Fintype E := @Fintype.ofFinite E (Finite.of_equiv F φ.symm.toEquiv)
  exact (traceTriple_isDirectionalAffineExtractor φ 1).isDirectionalAffineDisperser (by norm_num)

end TraceConstructions

/-! ### Explicit finite-field realization on `Fin (3 * k) → ZMod 2` -/

section ConcreteConstruction

/-- A `ZMod 2`-linear equivalence between `Fin k → ZMod 2` and `GaloisField 2 k` for `k ≠ 0`. -/
noncomputable def finEquivGaloisField (k : ℕ) [NeZero k] :
    (Fin k → ZMod 2) ≃ₗ[ZMod 2] GaloisField 2 k :=
  LinearEquiv.ofFinrankEq _ _ (by
    rw [Module.finrank_fin_fun, GaloisField.finrank 2 (NeZero.ne k)])

/-- Splitting `Fin (3 * k) → ZMod 2` into three blocks of length `k`. -/
def finThreeMulEquiv (k : ℕ) :
    (Fin (3 * k) → ZMod 2) ≃ₗ[ZMod 2]
      (Fin k → ZMod 2) × (Fin k → ZMod 2) × (Fin k → ZMod 2) where
  toFun v :=
    (fun i ↦ v ⟨i.1, by omega⟩,
     fun i ↦ v ⟨k + i.1, by omega⟩,
     fun i ↦ v ⟨2 * k + i.1, by omega⟩)
  invFun p j :=
    if h₁ : j.1 < k then p.1 ⟨j.1, h₁⟩
    else if h₂ : j.1 < 2 * k then p.2.1 ⟨j.1 - k, by omega⟩
    else p.2.2 ⟨j.1 - 2 * k, by omega⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv v := by
    funext j
    dsimp only
    split_ifs with h₁ h₂
    · rfl
    · congr 1
      ext
      dsimp only
      omega
    · congr 1
      ext
      dsimp only
      omega
  right_inv p := by
    rcases p with ⟨x, y, z⟩
    ext i
    · have hi : i.1 < k := i.2
      simp [hi]
    · have hi₁ : ¬ k + i.1 < k := by omega
      have hi₂ : k + i.1 < 2 * k := by omega
      simp [hi₁, hi₂]
    · have hi₁ : ¬ 2 * k + i.1 < k := by omega
      have hi₂ : ¬ 2 * k + i.1 < 2 * k := by omega
      simp [hi₁, hi₂]

@[simp]
theorem finThreeMulEquiv_apply_fst (k : ℕ) (v : Fin (3 * k) → ZMod 2) (i : Fin k) :
    (finThreeMulEquiv k v).1 i = v ⟨i.1, by omega⟩ := by rfl

@[simp]
theorem finThreeMulEquiv_apply_snd_fst (k : ℕ) (v : Fin (3 * k) → ZMod 2) (i : Fin k) :
    (finThreeMulEquiv k v).2.1 i = v ⟨k + i.1, by omega⟩ := by rfl

@[simp]
theorem finThreeMulEquiv_apply_snd_snd (k : ℕ) (v : Fin (3 * k) → ZMod 2) (i : Fin k) :
    (finThreeMulEquiv k v).2.2 i = v ⟨2 * k + i.1, by omega⟩ := by rfl

/-- Explicit cubic trace function on `Fin (3 * k) → ZMod 2` realized via `GaloisField 2 k`. -/
noncomputable def traceTripleFin (k : ℕ) [NeZero k] : (Fin (3 * k) → ZMod 2) → ZMod 2 :=
  traceTriple (finEquivGaloisField k) ∘ finThreeMulEquiv k

/-- Definitional unfolding of `traceTripleFin`. -/
theorem traceTripleFin_def (k : ℕ) [NeZero k] (v : Fin (3 * k) → ZMod 2) :
    traceTripleFin k v = traceTriple (finEquivGaloisField k) (finThreeMulEquiv k v) := by rfl

/-- `traceTripleFin k` on `Fin (3 * k) → ZMod 2` is a directional affine extractor for
dimension `2 * k + c` with bias at most `2 ^ (-c)`. -/
theorem traceTripleFin_isDirectionalAffineExtractor (k : ℕ) [NeZero k] (c : ℕ) :
    IsDirectionalAffineExtractor (2 * k + c) ((2 : ℝ) ^ (-(c : ℤ))) (traceTripleFin k) := by
  have h := traceTriple_isDirectionalAffineExtractor (finEquivGaloisField k) c
  rw [GaloisField.finrank 2 (NeZero.ne k)] at h
  exact h.comp_linearEquiv (finThreeMulEquiv k)

/-- `traceTripleFin k` on `Fin (3 * k) → ZMod 2` is a directional affine disperser for
dimension `2 * k + 1`. -/
theorem traceTripleFin_isDirectionalAffineDisperser (k : ℕ) [NeZero k] :
    IsDirectionalAffineDisperser (2 * k + 1) (traceTripleFin k) :=
  (traceTripleFin_isDirectionalAffineExtractor k 1).isDirectionalAffineDisperser (by norm_num)

end ConcreteConstruction

attribute [nolint defsWithUnderscore]
  traceDualEquiv pmOne bias IsAffineDisperser biasOn IsAffineExtractor directionalDeriv
  IsDirectionalAffineDisperser IsDirectionalAffineExtractor fourierCoeff IsBent traceQuad
  traceTriple finEquivGaloisField finThreeMulEquiv traceTripleFin

end Papers.arxiv_2201_10997
