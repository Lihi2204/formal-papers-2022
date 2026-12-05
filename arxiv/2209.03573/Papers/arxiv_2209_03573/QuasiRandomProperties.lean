module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fan Chung, Nicholas Sieger, "Quasi-Random
   Influences of Boolean Functions", arXiv:2209.03573 (v1), https://arxiv.org/abs/2209.03573v1.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_03573.GraphModels

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quasi-Random Properties and Implication Relations for Boolean Functions

This module formalizes the eight quasi-random properties (`INF`, `SD`, `RF`, `RC`, `RI`, `LSR`,
`DTH`, `RAIN`), their bounded-pattern and all-maps variants, rank/error monotonicity, and the
uniform and asymptotic Chung–Graham–Wilson implication and equivalence relations from Section 3 of
`arXiv:2209.03573v1` (*Quasi-Random Influences of Boolean Functions* by Fan Chung and Nicholas
Sieger), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2209_03573.cayleyP`, `Papers.arxiv_2209_03573.cayleyQ`: bipartite Cayley
  common-neighbor and single-vertex neighbor densities.
- `Papers.arxiv_2209_03573.HasBalancedInfluences`,
  `Papers.arxiv_2209_03573.HasExactBalancedInfluences`,
  `Papers.arxiv_2209_03573.HasSpectralDiscrepancy`,
  `Papers.arxiv_2209_03573.HasRestrictionFourier`,
  `Papers.arxiv_2209_03573.HasRestrictionConvolution`,
  `Papers.arxiv_2209_03573.HasRestrictionInfluences`,
  `Papers.arxiv_2209_03573.HasLocalStrongRegularity`,
  `Papers.arxiv_2209_03573.HasDegTwoHom`,
  `Papers.arxiv_2209_03573.HasRainbowEmbeddings`: the eight quasi-random properties of Section 3.
- `Papers.arxiv_2209_03573.HasUnrestrictedLSR`,
  `Papers.arxiv_2209_03573.HasBoundedDegTwoHom`,
  `Papers.arxiv_2209_03573.HasAllMapsDegTwoHom`,
  `Papers.arxiv_2209_03573.HasBoundedRainbowEmbeddings`,
  `Papers.arxiv_2209_03573.HasAllMapsRainbowEmbeddings`: literal and repaired pattern-counting
  variants.
- `Papers.arxiv_2209_03573.QuasiRandomImplies`, `Papers.arxiv_2209_03573.QuasiRandomEquiv`,
  `Papers.arxiv_2209_03573.AsymptoticQRImplies`,
  `Papers.arxiv_2209_03573.AsymptoticQREquiv`: uniform and asymptotic quasi-random implication
  and equivalence relations.

## Source correspondence

`booleanqr-v1.tex` (`arXiv:2209.03573v1`):

- `\label{property directional influences}` (L402–408): `HasBalancedInfluences`,
  `HasExactBalancedInfluences`, `hasExactBalancedInfluences_innerProdBool`.
- `\label{property spectral discrepancy}` (L412–418): `HasSpectralDiscrepancy`.
- `\label{property restriction fourier}` (L423–428): `HasRestrictionFourier`.
- `\label{property restriction convolutions}` (L431–436): `HasRestrictionConvolution`.
- `\label{property restriction influences}` (L440–445): `HasRestrictionInfluences`.
- `\label{property local strong regularity}` (L449–455): `HasLocalStrongRegularity`,
  `HasUnrestrictedLSR`.
- `\label{property local embeddings}` (L460–465): `cayleyP`, `cayleyQ`, `HasDegTwoHom`,
  `HasBoundedDegTwoHom`, `HasAllMapsDegTwoHom`.
- `\label{property rainbow mebeddings}` (L472–477): `HasRainbowEmbeddings`,
  `HasBoundedRainbowEmbeddings`, `HasAllMapsRainbowEmbeddings`.
- Uniform quasi-random implication/equivalence and rank monotonicity (L483–496, L526):
  `QuasiRandomImplies`, `QuasiRandomEquiv`, `AsymptoticQRImplies`, `AsymptoticQREquiv`.

## Formalization Notes

- Property 6 (`LSR`, L449–454) omits `u ≠ v` (`0 < hammingDist u v ≤ k`), which is explicitly used
  in the proofs of L818 and L840; both `HasLocalStrongRegularity` (`u ≠ v`) and
  `HasUnrestrictedLSR` (literal) are defined here, and `HasUnrestrictedLSR` is refuted in
  `AnalyticEquivalence.lean`.
- Properties 7 and 8 (`DTH` and `RAIN`, L460–477): literal injective counting up to
  $|V(G)| \le 2^{n/2}$ (or arbitrary $G$) fails on bent functions due to non-collision terms;
  both literal (`HasDegTwoHom`, `HasRainbowEmbeddings`) and repaired (`HasAllMapsDegTwoHom`,
  `HasBoundedDegTwoHom`, `HasAllMapsRainbowEmbeddings`, `HasBoundedRainbowEmbeddings`) predicates
  are formalized here, with counterexamples and equivalence proofs in
  `CombinatorialEquivalence.lean`.
-/

public section

namespace Papers.arxiv_2209_03573

open scoped BigOperators SimpleGraph

section QuasirandomProperties
variable {n : ℕ}

/-- Bipartite Cayley common-neighbor density `p = 1 / 4 - fourierCoeff f 0 / 2`. -/
noncomputable def cayleyP (f : (Fin n → ZMod 2) → ℝ) : ℝ := 1 / 4 - fourierCoeff f 0 / 2
theorem cayleyP_def : @cayleyP n = fun f ↦ 1 / 4 - fourierCoeff f 0 / 2 := by rfl
@[simp, grind =] theorem cayleyP_apply (f : (Fin n → ZMod 2) → ℝ) :
    cayleyP f = 1 / 4 - fourierCoeff f 0 / 2 := by rfl

/-- Bipartite Cayley single-vertex neighbor density `q = 1 / 2 - fourierCoeff f 0 / 2`. -/
noncomputable def cayleyQ (f : (Fin n → ZMod 2) → ℝ) : ℝ := 1 / 2 - fourierCoeff f 0 / 2
theorem cayleyQ_def : @cayleyQ n = fun f ↦ 1 / 2 - fourierCoeff f 0 / 2 := by rfl
@[simp, grind =] theorem cayleyQ_apply (f : (Fin n → ZMod 2) → ℝ) :
    cayleyQ f = 1 / 2 - fourierCoeff f 0 / 2 := by rfl

/-- `0 < cayleyP f` whenever `|fourierCoeff f 0| < 1 / 2`. -/
theorem cayleyP_pos_of_abs_lt_half {f : (Fin n → ZMod 2) → ℝ} (h : |fourierCoeff f 0| < 1 / 2) :
    0 < cayleyP f := by rw [cayleyP_apply]; linarith [(abs_lt.mp h).2]

/-- `cayleyP f < 1 / 2` whenever `|fourierCoeff f 0| < 1 / 2`. -/
theorem cayleyP_lt_half_of_abs_lt_half {f : (Fin n → ZMod 2) → ℝ}
    (h : |fourierCoeff f 0| < 1 / 2) : cayleyP f < 1 / 2 := by
  rw [cayleyP_apply]; linarith [(abs_lt.mp h).1]

/-- `0 < cayleyQ f` whenever `|fourierCoeff f 0| < 1 / 2`. -/
theorem cayleyQ_pos_of_abs_lt_half {f : (Fin n → ZMod 2) → ℝ} (h : |fourierCoeff f 0| < 1 / 2) :
    0 < cayleyQ f := by rw [cayleyQ_apply]; linarith [(abs_lt.mp h).2]

/-- Algebraic identity `1 + 2 * cayleyQ f + 2 * cayleyP f = 5 / 2 - 2 * fourierCoeff f 0`. -/
theorem one_add_two_cayleyQ_add_two_cayleyP (f : (Fin n → ZMod 2) → ℝ) :
    1 + 2 * cayleyQ f + 2 * cayleyP f = 5 / 2 - 2 * fourierCoeff f 0 := by
  rw [cayleyP_apply, cayleyQ_apply]; ring

private lemma mul_cayleyPQ_mono {ε₁ ε₂ : ℝ} {f : (Fin n → ZMod 2) → ℝ} (hε : ε₁ ≤ ε₂)
    (hf0 : |fourierCoeff f 0| < 1 / 2) (r₂ r₁ : ℕ) :
    ε₁ * (cayleyP f) ^ r₂ * (cayleyQ f) ^ r₁ ≤ ε₂ * (cayleyP f) ^ r₂ * (cayleyQ f) ^ r₁ := by
  have hp := (cayleyP_pos_of_abs_lt_half hf0).le; have hq := (cayleyQ_pos_of_abs_lt_half hf0).le
  rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right hε (by positivity)

private lemma range_equivFin_trans {U : Type*} [Fintype U] (ψ : U ↪ (Fin n → ZMod 2)) :
    Set.range ((Fintype.equivFin U).symm.toEmbedding.trans ψ) = Set.range ψ := by
  ext x; simp [(Fintype.equivFin U).symm.surjective.exists]

/-- Balanced Influences Property $INF(k, \varepsilon)$. -/
def HasBalancedInfluences (k : ℕ) (ε : ℝ) (f : (Fin n → ZMod 2) → ℝ) : Prop :=
  IsBoolPM f ∧ |fourierCoeff f 0| < 1 / 2 ∧
    ∀ γ : Fin n → ZMod 2, γ ≠ 0 → hammingNorm γ ≤ k → |dirInfluence γ f - 1 / 2| < ε
theorem hasBalancedInfluences_def (k : ℕ) (ε : ℝ) (f : (Fin n → ZMod 2) → ℝ) :
    HasBalancedInfluences k ε f = (IsBoolPM f ∧ |fourierCoeff f 0| < 1 / 2 ∧
      ∀ γ, γ ≠ 0 → hammingNorm γ ≤ k → |dirInfluence γ f - 1 / 2| < ε) := by rfl
@[simp, grind =] theorem hasBalancedInfluences_iff {k : ℕ} {ε : ℝ} {f : (Fin n → ZMod 2) → ℝ} :
    HasBalancedInfluences k ε f ↔ IsBoolPM f ∧ |fourierCoeff f 0| < 1 / 2 ∧
      ∀ γ, γ ≠ 0 → hammingNorm γ ≤ k → |dirInfluence γ f - 1 / 2| < ε := by exact Iff.rfl

/-- Rank monotonicity of `HasBalancedInfluences`. -/
theorem HasBalancedInfluences.mono_rank {k₁ k₂ : ℕ} {ε : ℝ} {f : (Fin n → ZMod 2) → ℝ}
    (hk : k₁ ≤ k₂) (h : HasBalancedInfluences k₂ ε f) : HasBalancedInfluences k₁ ε f :=
  ⟨h.1, h.2.1, fun γ h0 hγ ↦ h.2.2 γ h0 (hγ.trans hk)⟩

/-- Error monotonicity of `HasBalancedInfluences`. -/
theorem HasBalancedInfluences.mono_eps {k : ℕ} {ε₁ ε₂ : ℝ} {f : (Fin n → ZMod 2) → ℝ}
    (hε : ε₁ ≤ ε₂) (h : HasBalancedInfluences k ε₁ f) : HasBalancedInfluences k ε₂ f :=
  ⟨h.1, h.2.1, fun γ h0 hγ ↦ (h.2.2 γ h0 hγ).trans_le hε⟩

/-- Exact Balanced Influences Property ($k$th-order strict avalanche criterion). -/
def HasExactBalancedInfluences (k : ℕ) (f : (Fin n → ZMod 2) → ℝ) : Prop :=
  IsBoolPM f ∧ |fourierCoeff f 0| < 1 / 2 ∧
    ∀ γ : Fin n → ZMod 2, γ ≠ 0 → hammingNorm γ ≤ k → dirInfluence γ f = 1 / 2
theorem hasExactBalancedInfluences_def (k : ℕ) (f : (Fin n → ZMod 2) → ℝ) :
    HasExactBalancedInfluences k f = (IsBoolPM f ∧ |fourierCoeff f 0| < 1 / 2 ∧
      ∀ γ, γ ≠ 0 → hammingNorm γ ≤ k → dirInfluence γ f = 1 / 2) := by rfl
@[simp, grind =] theorem hasExactBalancedInfluences_iff {k : ℕ} {f : (Fin n → ZMod 2) → ℝ} :
    HasExactBalancedInfluences k f ↔ IsBoolPM f ∧ |fourierCoeff f 0| < 1 / 2 ∧
      ∀ γ, γ ≠ 0 → hammingNorm γ ≤ k → dirInfluence γ f = 1 / 2 := by exact Iff.rfl

/-- `HasExactBalancedInfluences k f` holds iff `HasBalancedInfluences k ε f` holds for all `ε > 0`.
-/
theorem hasExactBalancedInfluences_iff_forall_pos {k : ℕ} {f : (Fin n → ZMod 2) → ℝ} :
    HasExactBalancedInfluences k f ↔ ∀ ε > 0, HasBalancedInfluences k ε f := by
  refine ⟨fun h ε hε ↦ ⟨h.1, h.2.1, fun γ h0 hγ ↦ ?_⟩,
    fun h ↦ ⟨(h 1 zero_lt_one).1, (h 1 zero_lt_one).2.1, fun γ h0 hγ ↦ ?_⟩⟩
  · rw [h.2.2 γ h0 hγ, sub_self, abs_zero]; exact hε
  · by_contra hne; exact lt_irrefl _ ((h _ (abs_pos.mpr (sub_ne_zero.mpr hne))).2.2 γ h0 hγ)

/-- Spectral Discrepancy Property $SD(k, \varepsilon)$. -/
def HasSpectralDiscrepancy (k : ℕ) (ε : ℝ) (f : (Fin n → ZMod 2) → ℝ) : Prop :=
  IsBoolPM f ∧ |fourierCoeff f 0| < 1 / 2 ∧ ∀ (S : Finset (Fin n)) (z : ↥Sᶜ → ZMod 2),
    n - k ≤ S.card → |spectralMass f (subcube S z) - (2 : ℝ) ^ ((S.card : ℤ) - (n : ℤ))| < ε
theorem hasSpectralDiscrepancy_def (k : ℕ) (ε : ℝ) (f : (Fin n → ZMod 2) → ℝ) :
    HasSpectralDiscrepancy k ε f = (IsBoolPM f ∧ |fourierCoeff f 0| < 1 / 2 ∧ ∀ S z,
      n - k ≤ S.card → |spectralMass f (subcube S z) - (2 : ℝ) ^ ((S.card : ℤ) - (n : ℤ))| < ε) :=
  by rfl
@[simp, grind =] theorem hasSpectralDiscrepancy_iff {k : ℕ} {ε : ℝ} {f : (Fin n → ZMod 2) → ℝ} :
    HasSpectralDiscrepancy k ε f ↔ IsBoolPM f ∧ |fourierCoeff f 0| < 1 / 2 ∧ ∀ S z,
      n - k ≤ S.card → |spectralMass f (subcube S z) - (2 : ℝ) ^ ((S.card : ℤ) - (n : ℤ))| < ε :=
  by exact Iff.rfl

/-- Rank monotonicity of `HasSpectralDiscrepancy`. -/
theorem HasSpectralDiscrepancy.mono_rank {k₁ k₂ : ℕ} {ε : ℝ} {f : (Fin n → ZMod 2) → ℝ}
    (hk : k₁ ≤ k₂) (h : HasSpectralDiscrepancy k₂ ε f) : HasSpectralDiscrepancy k₁ ε f :=
  ⟨h.1, h.2.1, fun S z hS ↦ h.2.2 S z ((Nat.sub_le_sub_left hk n).trans hS)⟩

/-- Error monotonicity of `HasSpectralDiscrepancy`. -/
theorem HasSpectralDiscrepancy.mono_eps {k : ℕ} {ε₁ ε₂ : ℝ} {f : (Fin n → ZMod 2) → ℝ}
    (hε : ε₁ ≤ ε₂) (h : HasSpectralDiscrepancy k ε₁ f) : HasSpectralDiscrepancy k ε₂ f :=
  ⟨h.1, h.2.1, fun S z hS ↦ (h.2.2 S z hS).trans_le hε⟩

/-- Restriction Fourier Property $RF(k, \varepsilon)$. -/
def HasRestrictionFourier (k : ℕ) (ε : ℝ) (f : (Fin n → ZMod 2) → ℝ) : Prop :=
  IsBoolPM f ∧ |fourierCoeff f 0| < 1 / 2 ∧ ∀ (S : Finset (Fin n)), S.card ≤ k →
    ∀ γ : ↥S → ZMod 2,
      |(𝔼 z : ↥Sᶜ → ZMod 2, (fourierCoeff (restrictSubcube f S z) γ) ^ 2) -
        ((2 : ℝ) ^ S.card)⁻¹| < ε
theorem hasRestrictionFourier_def (k : ℕ) (ε : ℝ) (f : (Fin n → ZMod 2) → ℝ) :
    HasRestrictionFourier k ε f = (IsBoolPM f ∧ |fourierCoeff f 0| < 1 / 2 ∧ ∀ S, S.card ≤ k →
      ∀ γ, |(𝔼 z, (fourierCoeff (restrictSubcube f S z) γ) ^ 2) - ((2 : ℝ) ^ S.card)⁻¹| < ε) :=
  by rfl
@[simp, grind =] theorem hasRestrictionFourier_iff {k : ℕ} {ε : ℝ} {f : (Fin n → ZMod 2) → ℝ} :
    HasRestrictionFourier k ε f ↔ IsBoolPM f ∧ |fourierCoeff f 0| < 1 / 2 ∧ ∀ S, S.card ≤ k →
      ∀ γ, |(𝔼 z, (fourierCoeff (restrictSubcube f S z) γ) ^ 2) - ((2 : ℝ) ^ S.card)⁻¹| < ε :=
  by exact Iff.rfl

/-- Rank monotonicity of `HasRestrictionFourier`. -/
theorem HasRestrictionFourier.mono_rank {k₁ k₂ : ℕ} {ε : ℝ} {f : (Fin n → ZMod 2) → ℝ}
    (hk : k₁ ≤ k₂) (h : HasRestrictionFourier k₂ ε f) : HasRestrictionFourier k₁ ε f :=
  ⟨h.1, h.2.1, fun S hS γ ↦ h.2.2 S (hS.trans hk) γ⟩

/-- Error monotonicity of `HasRestrictionFourier`. -/
theorem HasRestrictionFourier.mono_eps {k : ℕ} {ε₁ ε₂ : ℝ} {f : (Fin n → ZMod 2) → ℝ}
    (hε : ε₁ ≤ ε₂) (h : HasRestrictionFourier k ε₁ f) : HasRestrictionFourier k ε₂ f :=
  ⟨h.1, h.2.1, fun S hS γ ↦ (h.2.2 S hS γ).trans_le hε⟩

/-- Restriction Convolution Property $RC(k, \varepsilon)$. -/
def HasRestrictionConvolution (k : ℕ) (ε : ℝ) (f : (Fin n → ZMod 2) → ℝ) : Prop :=
  IsBoolPM f ∧ |fourierCoeff f 0| < 1 / 2 ∧ ∀ (S : Finset (Fin n)), S.card ≤ k →
    ∀ x : ↥S → ZMod 2,
      |(𝔼 z : ↥Sᶜ → ZMod 2, boolConv (restrictSubcube f S z) (restrictSubcube f S z) x) -
        (if x = 0 then 1 else 0)| < ε
theorem hasRestrictionConvolution_def (k : ℕ) (ε : ℝ) (f : (Fin n → ZMod 2) → ℝ) :
    HasRestrictionConvolution k ε f = (IsBoolPM f ∧ |fourierCoeff f 0| < 1 / 2 ∧
      ∀ S, S.card ≤ k → ∀ x, |(𝔼 z, boolConv (restrictSubcube f S z) (restrictSubcube f S z) x) -
        (if x = 0 then 1 else 0)| < ε) := by rfl
@[simp, grind =] theorem hasRestrictionConvolution_iff {k : ℕ} {ε : ℝ}
    {f : (Fin n → ZMod 2) → ℝ} :
    HasRestrictionConvolution k ε f ↔ IsBoolPM f ∧ |fourierCoeff f 0| < 1 / 2 ∧
      ∀ S, S.card ≤ k → ∀ x, |(𝔼 z, boolConv (restrictSubcube f S z) (restrictSubcube f S z) x) -
        (if x = 0 then 1 else 0)| < ε := by exact Iff.rfl

/-- Rank monotonicity of `HasRestrictionConvolution`. -/
theorem HasRestrictionConvolution.mono_rank {k₁ k₂ : ℕ} {ε : ℝ} {f : (Fin n → ZMod 2) → ℝ}
    (hk : k₁ ≤ k₂) (h : HasRestrictionConvolution k₂ ε f) : HasRestrictionConvolution k₁ ε f :=
  ⟨h.1, h.2.1, fun S hS x ↦ h.2.2 S (hS.trans hk) x⟩

/-- Error monotonicity of `HasRestrictionConvolution`. -/
theorem HasRestrictionConvolution.mono_eps {k : ℕ} {ε₁ ε₂ : ℝ} {f : (Fin n → ZMod 2) → ℝ}
    (hε : ε₁ ≤ ε₂) (h : HasRestrictionConvolution k ε₁ f) : HasRestrictionConvolution k ε₂ f :=
  ⟨h.1, h.2.1, fun S hS x ↦ (h.2.2 S hS x).trans_le hε⟩

/-- Restriction Influences Property $RI(k, \varepsilon)$. -/
def HasRestrictionInfluences (k : ℕ) (ε : ℝ) (f : (Fin n → ZMod 2) → ℝ) : Prop :=
  IsBoolPM f ∧ |fourierCoeff f 0| < 1 / 2 ∧ ∀ (S : Finset (Fin n)), S.card ≤ k →
    ∀ γ : ↥S → ZMod 2, γ ≠ 0 →
      |(𝔼 z : ↥Sᶜ → ZMod 2, dirInfluence γ (restrictSubcube f S z)) - 1 / 2| < ε
theorem hasRestrictionInfluences_def (k : ℕ) (ε : ℝ) (f : (Fin n → ZMod 2) → ℝ) :
    HasRestrictionInfluences k ε f = (IsBoolPM f ∧ |fourierCoeff f 0| < 1 / 2 ∧ ∀ S, S.card ≤ k →
      ∀ γ, γ ≠ 0 → |(𝔼 z, dirInfluence γ (restrictSubcube f S z)) - 1 / 2| < ε) := by rfl
@[simp, grind =] theorem hasRestrictionInfluences_iff {k : ℕ} {ε : ℝ}
    {f : (Fin n → ZMod 2) → ℝ} :
    HasRestrictionInfluences k ε f ↔ IsBoolPM f ∧ |fourierCoeff f 0| < 1 / 2 ∧ ∀ S, S.card ≤ k →
      ∀ γ, γ ≠ 0 → |(𝔼 z, dirInfluence γ (restrictSubcube f S z)) - 1 / 2| < ε := by exact Iff.rfl

/-- Rank monotonicity of `HasRestrictionInfluences`. -/
theorem HasRestrictionInfluences.mono_rank {k₁ k₂ : ℕ} {ε : ℝ} {f : (Fin n → ZMod 2) → ℝ}
    (hk : k₁ ≤ k₂) (h : HasRestrictionInfluences k₂ ε f) : HasRestrictionInfluences k₁ ε f :=
  ⟨h.1, h.2.1, fun S hS γ hγ ↦ h.2.2 S (hS.trans hk) γ hγ⟩

/-- Error monotonicity of `HasRestrictionInfluences`. -/
theorem HasRestrictionInfluences.mono_eps {k : ℕ} {ε₁ ε₂ : ℝ} {f : (Fin n → ZMod 2) → ℝ}
    (hε : ε₁ ≤ ε₂) (h : HasRestrictionInfluences k ε₁ f) : HasRestrictionInfluences k ε₂ f :=
  ⟨h.1, h.2.1, fun S hS γ hγ ↦ (h.2.2 S hS γ hγ).trans_le hε⟩

/-- Local Strong Regularity Property $LSR(k, \varepsilon)$. -/
def HasLocalStrongRegularity (k : ℕ) (ε : ℝ) (f : (Fin n → ZMod 2) → ℝ) : Prop :=
  IsBoolPM f ∧ |fourierCoeff f 0| < 1 / 2 ∧ ∀ u v : Fin n → ZMod 2, u ≠ v → hammingDist u v ≤ k →
    |(((bipartiteCayleyGraph f).neighborFinset (Sum.inl u) ∩
        (bipartiteCayleyGraph f).neighborFinset (Sum.inl v)).card : ℝ) / (2 : ℝ) ^ n - cayleyP f| <
      ε
theorem hasLocalStrongRegularity_def (k : ℕ) (ε : ℝ) (f : (Fin n → ZMod 2) → ℝ) :
    HasLocalStrongRegularity k ε f = (IsBoolPM f ∧ |fourierCoeff f 0| < 1 / 2 ∧
      ∀ u v, u ≠ v → hammingDist u v ≤ k →
        |(((bipartiteCayleyGraph f).neighborFinset (Sum.inl u) ∩
            (bipartiteCayleyGraph f).neighborFinset (Sum.inl v)).card : ℝ) /
          (2 : ℝ) ^ n - cayleyP f| < ε) := by rfl
@[simp, grind =] theorem hasLocalStrongRegularity_iff {k : ℕ} {ε : ℝ}
    {f : (Fin n → ZMod 2) → ℝ} :
    HasLocalStrongRegularity k ε f ↔ IsBoolPM f ∧ |fourierCoeff f 0| < 1 / 2 ∧
      ∀ u v, u ≠ v → hammingDist u v ≤ k →
        |(((bipartiteCayleyGraph f).neighborFinset (Sum.inl u) ∩
            (bipartiteCayleyGraph f).neighborFinset (Sum.inl v)).card : ℝ) /
          (2 : ℝ) ^ n - cayleyP f| < ε := by exact Iff.rfl

/-- Rank monotonicity of `HasLocalStrongRegularity`. -/
theorem HasLocalStrongRegularity.mono_rank {k₁ k₂ : ℕ} {ε : ℝ} {f : (Fin n → ZMod 2) → ℝ}
    (hk : k₁ ≤ k₂) (h : HasLocalStrongRegularity k₂ ε f) : HasLocalStrongRegularity k₁ ε f :=
  ⟨h.1, h.2.1, fun u v huv hd ↦ h.2.2 u v huv (hd.trans hk)⟩

/-- Error monotonicity of `HasLocalStrongRegularity`. -/
theorem HasLocalStrongRegularity.mono_eps {k : ℕ} {ε₁ ε₂ : ℝ} {f : (Fin n → ZMod 2) → ℝ}
    (hε : ε₁ ≤ ε₂) (h : HasLocalStrongRegularity k ε₁ f) : HasLocalStrongRegularity k ε₂ f :=
  ⟨h.1, h.2.1, fun u v huv hd ↦ (h.2.2 u v huv hd).trans_le hε⟩

/-- Unrestricted Local Strong Regularity predicate omitting `u ≠ v`. -/
def HasUnrestrictedLSR (k : ℕ) (ε : ℝ) (f : (Fin n → ZMod 2) → ℝ) : Prop :=
  IsBoolPM f ∧ |fourierCoeff f 0| < 1 / 2 ∧ ∀ u v : Fin n → ZMod 2, hammingDist u v ≤ k →
    |(((bipartiteCayleyGraph f).neighborFinset (Sum.inl u) ∩
        (bipartiteCayleyGraph f).neighborFinset (Sum.inl v)).card : ℝ) / (2 : ℝ) ^ n - cayleyP f| <
      ε
theorem hasUnrestrictedLSR_def (k : ℕ) (ε : ℝ) (f : (Fin n → ZMod 2) → ℝ) :
    HasUnrestrictedLSR k ε f = (IsBoolPM f ∧ |fourierCoeff f 0| < 1 / 2 ∧
      ∀ u v, hammingDist u v ≤ k →
        |(((bipartiteCayleyGraph f).neighborFinset (Sum.inl u) ∩
            (bipartiteCayleyGraph f).neighborFinset (Sum.inl v)).card : ℝ) /
          (2 : ℝ) ^ n - cayleyP f| < ε) := by rfl
@[simp, grind =] theorem hasUnrestrictedLSR_iff {k : ℕ} {ε : ℝ} {f : (Fin n → ZMod 2) → ℝ} :
    HasUnrestrictedLSR k ε f ↔ IsBoolPM f ∧ |fourierCoeff f 0| < 1 / 2 ∧
      ∀ u v, hammingDist u v ≤ k →
        |(((bipartiteCayleyGraph f).neighborFinset (Sum.inl u) ∩
            (bipartiteCayleyGraph f).neighborFinset (Sum.inl v)).card : ℝ) /
          (2 : ℝ) ^ n - cayleyP f| < ε := by exact Iff.rfl

/-- Degree-2 Homomorphisms Property $DTH(k, \varepsilon)$. -/
def HasDegTwoHom (k : ℕ) (ε : ℝ) (f : (Fin n → ZMod 2) → ℝ) : Prop :=
  IsBoolPM f ∧ |fourierCoeff f 0| < 1 / 2 ∧
    ∀ (uCard vCard : ℕ) (G : BipartiteGraph (Fin uCard) (Fin vCard)),
      HasMaxRightDegLE 2 G → (vCard : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / 2) →
      ∀ ψ : Fin uCard ↪ (Fin n → ZMod 2), HasDiamLE k (Set.range ψ) →
        |bhomFixedLeft G (bipartiteCayleyBip f) ψ -
          (cayleyP f) ^ (bipRightDegFinset G 2).card *
            (cayleyQ f) ^ (bipRightDegFinset G 1).card| <
          ε * (cayleyP f) ^ (bipRightDegFinset G 2).card *
            (cayleyQ f) ^ (bipRightDegFinset G 1).card
theorem hasDegTwoHom_def (k : ℕ) (ε : ℝ) (f : (Fin n → ZMod 2) → ℝ) : HasDegTwoHom k ε f =
    (IsBoolPM f ∧ |fourierCoeff f 0| < 1 / 2 ∧ ∀ uCard vCard
      (G : BipartiteGraph (Fin uCard) (Fin vCard)), HasMaxRightDegLE 2 G →
      (vCard : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / 2) → ∀ ψ : Fin uCard ↪ (Fin n → ZMod 2),
      HasDiamLE k (Set.range ψ) → |bhomFixedLeft G (bipartiteCayleyBip f) ψ -
        (cayleyP f) ^ (bipRightDegFinset G 2).card *
          (cayleyQ f) ^ (bipRightDegFinset G 1).card| <
        ε * (cayleyP f) ^ (bipRightDegFinset G 2).card *
          (cayleyQ f) ^ (bipRightDegFinset G 1).card) :=
  by rfl
@[simp, grind =] theorem hasDegTwoHom_iff {k : ℕ} {ε : ℝ} {f : (Fin n → ZMod 2) → ℝ} :
    HasDegTwoHom k ε f ↔ IsBoolPM f ∧ |fourierCoeff f 0| < 1 / 2 ∧ ∀ uCard vCard
      (G : BipartiteGraph (Fin uCard) (Fin vCard)), HasMaxRightDegLE 2 G →
      (vCard : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / 2) → ∀ ψ : Fin uCard ↪ (Fin n → ZMod 2),
      HasDiamLE k (Set.range ψ) → |bhomFixedLeft G (bipartiteCayleyBip f) ψ -
        (cayleyP f) ^ (bipRightDegFinset G 2).card *
          (cayleyQ f) ^ (bipRightDegFinset G 1).card| <
        ε * (cayleyP f) ^ (bipRightDegFinset G 2).card *
          (cayleyQ f) ^ (bipRightDegFinset G 1).card :=
  by exact Iff.rfl

/-- Rank monotonicity of `HasDegTwoHom`. -/
theorem HasDegTwoHom.mono_rank {k₁ k₂ : ℕ} {ε : ℝ} {f : (Fin n → ZMod 2) → ℝ}
    (hk : k₁ ≤ k₂) (h : HasDegTwoHom k₂ ε f) : HasDegTwoHom k₁ ε f :=
  ⟨h.1, h.2.1, fun u v G hG hv ψ hψ ↦ h.2.2 u v G hG hv ψ (hψ.mono hk)⟩

/-- Error monotonicity of `HasDegTwoHom`. -/
theorem HasDegTwoHom.mono_eps {k : ℕ} {ε₁ ε₂ : ℝ} {f : (Fin n → ZMod 2) → ℝ}
    (hε : ε₁ ≤ ε₂) (h : HasDegTwoHom k ε₁ f) : HasDegTwoHom k ε₂ f :=
  ⟨h.1, h.2.1, fun u v G hG hv ψ hψ ↦
    (h.2.2 u v G hG hv ψ hψ).trans_le (mul_cayleyPQ_mono hε h.2.1 _ _)⟩

/-- Instantiation of `HasDegTwoHom` on arbitrary finite vertex types `U, V`. -/
theorem HasDegTwoHom.apply_fintype {k : ℕ} {ε : ℝ} {f : (Fin n → ZMod 2) → ℝ}
    (h : HasDegTwoHom k ε f) {U V : Type*} [Fintype U] [Fintype V]
    (G : BipartiteGraph U V) (hG : HasMaxRightDegLE 2 G)
    (hv : (Fintype.card V : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / 2))
    (ψ : U ↪ (Fin n → ZMod 2)) (hψ : HasDiamLE k (Set.range ψ)) :
    |bhomFixedLeft G (bipartiteCayleyBip f) ψ -
      (cayleyP f) ^ (bipRightDegFinset G 2).card *
        (cayleyQ f) ^ (bipRightDegFinset G 1).card| <
      ε * (cayleyP f) ^ (bipRightDegFinset G 2).card *
        (cayleyQ f) ^ (bipRightDegFinset G 1).card := by
  let eU := (Fintype.equivFin U).symm; let eV := (Fintype.equivFin V).symm
  simpa [bhomFixedLeft_comap_left] using h.2.2 (Fintype.card U) (Fintype.card V)
    (G.comap (⇑eU) (⇑eV)) ((hasMaxRightDegLE_comap_iff eU eV G 2).mpr hG) hv
    (eU.toEmbedding.trans ψ) (range_equivFin_trans ψ ▸ hψ)

/-- Bounded-Pattern Degree-2 Homomorphisms Property (`vCard ≤ M`). -/
def HasBoundedDegTwoHom (M k : ℕ) (ε : ℝ) (f : (Fin n → ZMod 2) → ℝ) : Prop :=
  IsBoolPM f ∧ |fourierCoeff f 0| < 1 / 2 ∧ ∀ (uCard vCard : ℕ)
    (G : BipartiteGraph (Fin uCard) (Fin vCard)), HasMaxRightDegLE 2 G → vCard ≤ M →
    ∀ ψ : Fin uCard ↪ (Fin n → ZMod 2), HasDiamLE k (Set.range ψ) →
      |bhomFixedLeft G (bipartiteCayleyBip f) ψ -
        (cayleyP f) ^ (bipRightDegFinset G 2).card *
          (cayleyQ f) ^ (bipRightDegFinset G 1).card| <
        ε * (cayleyP f) ^ (bipRightDegFinset G 2).card *
          (cayleyQ f) ^ (bipRightDegFinset G 1).card
theorem hasBoundedDegTwoHom_def (M k : ℕ) (ε : ℝ) (f : (Fin n → ZMod 2) → ℝ) :
    HasBoundedDegTwoHom M k ε f = (IsBoolPM f ∧ |fourierCoeff f 0| < 1 / 2 ∧ ∀ uCard vCard
      (G : BipartiteGraph (Fin uCard) (Fin vCard)), HasMaxRightDegLE 2 G → vCard ≤ M →
      ∀ ψ : Fin uCard ↪ (Fin n → ZMod 2), HasDiamLE k (Set.range ψ) →
        |bhomFixedLeft G (bipartiteCayleyBip f) ψ -
          (cayleyP f) ^ (bipRightDegFinset G 2).card *
            (cayleyQ f) ^ (bipRightDegFinset G 1).card| <
        ε * (cayleyP f) ^ (bipRightDegFinset G 2).card *
          (cayleyQ f) ^ (bipRightDegFinset G 1).card) :=
  by rfl
@[simp, grind =] theorem hasBoundedDegTwoHom_iff {M k : ℕ} {ε : ℝ} {f : (Fin n → ZMod 2) → ℝ} :
    HasBoundedDegTwoHom M k ε f ↔ IsBoolPM f ∧ |fourierCoeff f 0| < 1 / 2 ∧ ∀ uCard vCard
      (G : BipartiteGraph (Fin uCard) (Fin vCard)), HasMaxRightDegLE 2 G → vCard ≤ M →
      ∀ ψ : Fin uCard ↪ (Fin n → ZMod 2), HasDiamLE k (Set.range ψ) →
        |bhomFixedLeft G (bipartiteCayleyBip f) ψ -
          (cayleyP f) ^ (bipRightDegFinset G 2).card *
            (cayleyQ f) ^ (bipRightDegFinset G 1).card| <
        ε * (cayleyP f) ^ (bipRightDegFinset G 2).card *
          (cayleyQ f) ^ (bipRightDegFinset G 1).card :=
  by exact Iff.rfl

/-- Rank monotonicity of `HasBoundedDegTwoHom`. -/
theorem HasBoundedDegTwoHom.mono_rank {M k₁ k₂ : ℕ} {ε : ℝ} {f : (Fin n → ZMod 2) → ℝ}
    (hk : k₁ ≤ k₂) (h : HasBoundedDegTwoHom M k₂ ε f) : HasBoundedDegTwoHom M k₁ ε f :=
  ⟨h.1, h.2.1, fun u v G hG hv ψ hψ ↦ h.2.2 u v G hG hv ψ (hψ.mono hk)⟩

/-- Error monotonicity of `HasBoundedDegTwoHom`. -/
theorem HasBoundedDegTwoHom.mono_eps {M k : ℕ} {ε₁ ε₂ : ℝ} {f : (Fin n → ZMod 2) → ℝ}
    (hε : ε₁ ≤ ε₂) (h : HasBoundedDegTwoHom M k ε₁ f) : HasBoundedDegTwoHom M k ε₂ f :=
  ⟨h.1, h.2.1, fun u v G hG hv ψ hψ ↦
    (h.2.2 u v G hG hv ψ hψ).trans_le (mul_cayleyPQ_mono hε h.2.1 _ _)⟩

/-- Instantiation of `HasBoundedDegTwoHom` on arbitrary finite vertex types `U, V`. -/
theorem HasBoundedDegTwoHom.apply_fintype {M k : ℕ} {ε : ℝ} {f : (Fin n → ZMod 2) → ℝ}
    (h : HasBoundedDegTwoHom M k ε f) {U V : Type*} [Fintype U] [Fintype V]
    (G : BipartiteGraph U V) (hG : HasMaxRightDegLE 2 G) (hv : Fintype.card V ≤ M)
    (ψ : U ↪ (Fin n → ZMod 2)) (hψ : HasDiamLE k (Set.range ψ)) :
    |bhomFixedLeft G (bipartiteCayleyBip f) ψ -
      (cayleyP f) ^ (bipRightDegFinset G 2).card *
        (cayleyQ f) ^ (bipRightDegFinset G 1).card| <
      ε * (cayleyP f) ^ (bipRightDegFinset G 2).card *
        (cayleyQ f) ^ (bipRightDegFinset G 1).card := by
  let eU := (Fintype.equivFin U).symm; let eV := (Fintype.equivFin V).symm
  simpa [bhomFixedLeft_comap_left] using h.2.2 (Fintype.card U) (Fintype.card V)
    (G.comap (⇑eU) (⇑eV)) ((hasMaxRightDegLE_comap_iff eU eV G 2).mpr hG) hv
    (eU.toEmbedding.trans ψ) (range_equivFin_trans ψ ▸ hψ)

/-- All-Maps Degree-2 Homomorphisms Property using `homFixedLeft`. -/
def HasAllMapsDegTwoHom (k : ℕ) (ε : ℝ) (f : (Fin n → ZMod 2) → ℝ) : Prop :=
  IsBoolPM f ∧ |fourierCoeff f 0| < 1 / 2 ∧ ∀ (uCard vCard : ℕ)
    (G : BipartiteGraph (Fin uCard) (Fin vCard)), HasMaxRightDegLE 2 G →
    (vCard : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / 2) → ∀ ψ : Fin uCard ↪ (Fin n → ZMod 2),
    HasDiamLE k (Set.range ψ) → |homFixedLeft G (bipartiteCayleyBip f) ψ -
      (cayleyP f) ^ (bipRightDegFinset G 2).card *
        (cayleyQ f) ^ (bipRightDegFinset G 1).card| <
      ε * (cayleyP f) ^ (bipRightDegFinset G 2).card *
        (cayleyQ f) ^ (bipRightDegFinset G 1).card
theorem hasAllMapsDegTwoHom_def (k : ℕ) (ε : ℝ) (f : (Fin n → ZMod 2) → ℝ) :
    HasAllMapsDegTwoHom k ε f = (IsBoolPM f ∧ |fourierCoeff f 0| < 1 / 2 ∧ ∀ uCard vCard
      (G : BipartiteGraph (Fin uCard) (Fin vCard)), HasMaxRightDegLE 2 G →
      (vCard : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / 2) → ∀ ψ : Fin uCard ↪ (Fin n → ZMod 2),
      HasDiamLE k (Set.range ψ) → |homFixedLeft G (bipartiteCayleyBip f) ψ -
        (cayleyP f) ^ (bipRightDegFinset G 2).card *
          (cayleyQ f) ^ (bipRightDegFinset G 1).card| <
        ε * (cayleyP f) ^ (bipRightDegFinset G 2).card *
          (cayleyQ f) ^ (bipRightDegFinset G 1).card) :=
  by rfl
@[simp, grind =] theorem hasAllMapsDegTwoHom_iff {k : ℕ} {ε : ℝ} {f : (Fin n → ZMod 2) → ℝ} :
    HasAllMapsDegTwoHom k ε f ↔ IsBoolPM f ∧ |fourierCoeff f 0| < 1 / 2 ∧ ∀ uCard vCard
      (G : BipartiteGraph (Fin uCard) (Fin vCard)), HasMaxRightDegLE 2 G →
      (vCard : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / 2) → ∀ ψ : Fin uCard ↪ (Fin n → ZMod 2),
      HasDiamLE k (Set.range ψ) → |homFixedLeft G (bipartiteCayleyBip f) ψ -
        (cayleyP f) ^ (bipRightDegFinset G 2).card *
          (cayleyQ f) ^ (bipRightDegFinset G 1).card| <
        ε * (cayleyP f) ^ (bipRightDegFinset G 2).card *
          (cayleyQ f) ^ (bipRightDegFinset G 1).card :=
  by exact Iff.rfl

/-- Rank monotonicity of `HasAllMapsDegTwoHom`. -/
theorem HasAllMapsDegTwoHom.mono_rank {k₁ k₂ : ℕ} {ε : ℝ} {f : (Fin n → ZMod 2) → ℝ}
    (hk : k₁ ≤ k₂) (h : HasAllMapsDegTwoHom k₂ ε f) : HasAllMapsDegTwoHom k₁ ε f :=
  ⟨h.1, h.2.1, fun u v G hG hv ψ hψ ↦ h.2.2 u v G hG hv ψ (hψ.mono hk)⟩

/-- Error monotonicity of `HasAllMapsDegTwoHom`. -/
theorem HasAllMapsDegTwoHom.mono_eps {k : ℕ} {ε₁ ε₂ : ℝ} {f : (Fin n → ZMod 2) → ℝ}
    (hε : ε₁ ≤ ε₂) (h : HasAllMapsDegTwoHom k ε₁ f) : HasAllMapsDegTwoHom k ε₂ f :=
  ⟨h.1, h.2.1, fun u v G hG hv ψ hψ ↦
    (h.2.2 u v G hG hv ψ hψ).trans_le (mul_cayleyPQ_mono hε h.2.1 _ _)⟩

/-- Instantiation of `HasAllMapsDegTwoHom` on arbitrary finite vertex types `U, V`. -/
theorem HasAllMapsDegTwoHom.apply_fintype {k : ℕ} {ε : ℝ} {f : (Fin n → ZMod 2) → ℝ}
    (h : HasAllMapsDegTwoHom k ε f) {U V : Type*} [Fintype U] [Fintype V]
    (G : BipartiteGraph U V) (hG : HasMaxRightDegLE 2 G)
    (hv : (Fintype.card V : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / 2))
    (ψ : U ↪ (Fin n → ZMod 2)) (hψ : HasDiamLE k (Set.range ψ)) :
    |homFixedLeft G (bipartiteCayleyBip f) ψ -
      (cayleyP f) ^ (bipRightDegFinset G 2).card *
        (cayleyQ f) ^ (bipRightDegFinset G 1).card| <
      ε * (cayleyP f) ^ (bipRightDegFinset G 2).card *
        (cayleyQ f) ^ (bipRightDegFinset G 1).card := by
  let eU := (Fintype.equivFin U).symm; let eV := (Fintype.equivFin V).symm
  simpa [homFixedLeft_comap_left] using h.2.2 (Fintype.card U) (Fintype.card V)
    (G.comap (⇑eU) (⇑eV)) ((hasMaxRightDegLE_comap_iff eU eV G 2).mpr hG) hv
    (eU.toEmbedding.trans ψ) (range_equivFin_trans ψ ▸ hψ)

/-- Rainbow Embeddings Property $RAIN(d, \varepsilon)$. -/
def HasRainbowEmbeddings (d : ℕ) (ε : ℝ) (f : (Fin n → ZMod 2) → ℝ) : Prop :=
  IsBoolPM f ∧ |fourierCoeff f 0| < 1 / 2 ∧ ∀ (m : ℕ) (G : SimpleGraph (Fin m))
    (φ : Fin m ↪ ↥(TauCeti.hammingBall (0 : Fin n → ZMod 2) d)),
    HasDiamLE d (Subtype.val '' Set.range φ) →
      |rainbowEmbFixedVert G (rainbowHammingGraph d f) φ -
        ((2 : ℝ) ^ Nat.card ↥G.edgeSet)⁻¹| < ε
theorem hasRainbowEmbeddings_def (d : ℕ) (ε : ℝ) (f : (Fin n → ZMod 2) → ℝ) :
    HasRainbowEmbeddings d ε f = (IsBoolPM f ∧ |fourierCoeff f 0| < 1 / 2 ∧
      ∀ m (G : SimpleGraph (Fin m))
        (φ : Fin m ↪ ↥(TauCeti.hammingBall (0 : Fin n → ZMod 2) d)),
        HasDiamLE d (Subtype.val '' Set.range φ) →
          |rainbowEmbFixedVert G (rainbowHammingGraph d f) φ -
            ((2 : ℝ) ^ Nat.card ↥G.edgeSet)⁻¹| < ε) := by rfl
@[simp, grind =] theorem hasRainbowEmbeddings_iff {d : ℕ} {ε : ℝ} {f : (Fin n → ZMod 2) → ℝ} :
    HasRainbowEmbeddings d ε f ↔ IsBoolPM f ∧ |fourierCoeff f 0| < 1 / 2 ∧
      ∀ m (G : SimpleGraph (Fin m))
        (φ : Fin m ↪ ↥(TauCeti.hammingBall (0 : Fin n → ZMod 2) d)),
        HasDiamLE d (Subtype.val '' Set.range φ) →
          |rainbowEmbFixedVert G (rainbowHammingGraph d f) φ -
            ((2 : ℝ) ^ Nat.card ↥G.edgeSet)⁻¹| < ε := by exact Iff.rfl

private def hammingBallInclusion {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) (x : Fin n → ZMod 2) :
    ↥(TauCeti.hammingBall x d₁) ↪ ↥(TauCeti.hammingBall x d₂) :=
  ⟨fun u ↦ ⟨u.1, hammingBall_mono hd x u.2⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
@[simp] private lemma coe_hammingBallInclusion {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂)
    (x : Fin n → ZMod 2) (u : ↥(TauCeti.hammingBall x d₁)) :
    (hammingBallInclusion hd x u : Fin n → ZMod 2) = u.1 := by rfl
private lemma hasDiamLE_image_hammingBallInclusion {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) {W : Type*}
    (φ : W ↪ ↥(TauCeti.hammingBall (0 : Fin n → ZMod 2) d₁))
    (hφ : HasDiamLE d₁ (Subtype.val '' Set.range φ)) :
    HasDiamLE d₂ (Subtype.val '' Set.range (φ.trans (hammingBallInclusion hd 0))) := by
  have hset : Subtype.val '' Set.range (φ.trans (hammingBallInclusion hd 0)) =
      Subtype.val '' Set.range φ := by ext x; simp
  exact hset ▸ hφ.mono hd
private lemma rainbowEmbFixedVert_hammingBallInclusion {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂)
    (f : (Fin n → ZMod 2) → ℝ) {W : Type*} [Fintype W] (G : SimpleGraph W)
    (φ : W ↪ ↥(TauCeti.hammingBall (0 : Fin n → ZMod 2) d₁)) :
    rainbowEmbFixedVert G (rainbowHammingGraph d₂ f) (φ.trans (hammingBallInclusion hd 0)) =
      rainbowEmbFixedVert G (rainbowHammingGraph d₁ f) φ := by
  classical rw [rainbowEmbFixedVert_def, rainbowEmbFixedVert_def]
  congr 1; ext χ; congr 1
  exact propext (by simp only [isRainbowEmbedding_iff_forall_adj, rainbowHammingGraph_hasEdge,
    Function.Embedding.trans_apply, coe_hammingBallInclusion])
private lemma homRainbowEmbFixedVert_hammingBallInclusion {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂)
    (f : (Fin n → ZMod 2) → ℝ) {W : Type*} [Fintype W] (G : SimpleGraph W)
    (φ : W ↪ ↥(TauCeti.hammingBall (0 : Fin n → ZMod 2) d₁)) :
    homRainbowEmbFixedVert G (rainbowHammingGraph d₂ f) (φ.trans (hammingBallInclusion hd 0)) =
      homRainbowEmbFixedVert G (rainbowHammingGraph d₁ f) φ := by
  classical rw [homRainbowEmbFixedVert_def, homRainbowEmbFixedVert_def]
  congr 1; ext χ; congr 1; apply propext; refine forall_congr' fun e ↦ ?_
  rcases e with ⟨e, _⟩; induction e using Sym2.ind with | _ u v => simp

/-- Rank monotonicity of `HasRainbowEmbeddings`. -/
theorem HasRainbowEmbeddings.mono_rank {d₁ d₂ : ℕ} {ε : ℝ} {f : (Fin n → ZMod 2) → ℝ}
    (hd : d₁ ≤ d₂) (h : HasRainbowEmbeddings d₂ ε f) : HasRainbowEmbeddings d₁ ε f :=
  ⟨h.1, h.2.1, fun m G φ hφ ↦ by
    rw [← rainbowEmbFixedVert_hammingBallInclusion hd f G φ]
    exact h.2.2 m G _ (hasDiamLE_image_hammingBallInclusion hd φ hφ)⟩

/-- Error monotonicity of `HasRainbowEmbeddings`. -/
theorem HasRainbowEmbeddings.mono_eps {d : ℕ} {ε₁ ε₂ : ℝ} {f : (Fin n → ZMod 2) → ℝ}
    (hε : ε₁ ≤ ε₂) (h : HasRainbowEmbeddings d ε₁ f) : HasRainbowEmbeddings d ε₂ f :=
  ⟨h.1, h.2.1, fun m G φ hφ ↦ (h.2.2 m G φ hφ).trans_le hε⟩

/-- Bounded-Pattern Rainbow Embeddings Property (`m ≤ M`, `Nat.card ↥G.edgeSet ≤ 2 ^ n`). -/
def HasBoundedRainbowEmbeddings (M d : ℕ) (ε : ℝ) (f : (Fin n → ZMod 2) → ℝ) : Prop :=
  IsBoolPM f ∧ |fourierCoeff f 0| < 1 / 2 ∧ ∀ (m : ℕ) (G : SimpleGraph (Fin m)),
    m ≤ M → Nat.card ↥G.edgeSet ≤ 2 ^ n →
    ∀ φ : Fin m ↪ ↥(TauCeti.hammingBall (0 : Fin n → ZMod 2) d),
      HasDiamLE d (Subtype.val '' Set.range φ) →
        |rainbowEmbFixedVert G (rainbowHammingGraph d f) φ -
          ((2 : ℝ) ^ Nat.card ↥G.edgeSet)⁻¹| < ε
theorem hasBoundedRainbowEmbeddings_def (M d : ℕ) (ε : ℝ) (f : (Fin n → ZMod 2) → ℝ) :
    HasBoundedRainbowEmbeddings M d ε f = (IsBoolPM f ∧ |fourierCoeff f 0| < 1 / 2 ∧
      ∀ m (G : SimpleGraph (Fin m)), m ≤ M → Nat.card ↥G.edgeSet ≤ 2 ^ n →
        ∀ (φ : Fin m ↪ ↥(TauCeti.hammingBall (0 : Fin n → ZMod 2) d)),
          HasDiamLE d (Subtype.val '' Set.range φ) →
            |rainbowEmbFixedVert G (rainbowHammingGraph d f) φ -
              ((2 : ℝ) ^ Nat.card ↥G.edgeSet)⁻¹| < ε) := by rfl
@[simp, grind =] theorem hasBoundedRainbowEmbeddings_iff {M d : ℕ} {ε : ℝ}
    {f : (Fin n → ZMod 2) → ℝ} :
    HasBoundedRainbowEmbeddings M d ε f ↔ IsBoolPM f ∧ |fourierCoeff f 0| < 1 / 2 ∧
      ∀ m (G : SimpleGraph (Fin m)), m ≤ M → Nat.card ↥G.edgeSet ≤ 2 ^ n →
        ∀ (φ : Fin m ↪ ↥(TauCeti.hammingBall (0 : Fin n → ZMod 2) d)),
          HasDiamLE d (Subtype.val '' Set.range φ) →
            |rainbowEmbFixedVert G (rainbowHammingGraph d f) φ -
              ((2 : ℝ) ^ Nat.card ↥G.edgeSet)⁻¹| < ε := by exact Iff.rfl

/-- Rank monotonicity of `HasBoundedRainbowEmbeddings`. -/
theorem HasBoundedRainbowEmbeddings.mono_rank {M d₁ d₂ : ℕ} {ε : ℝ}
    {f : (Fin n → ZMod 2) → ℝ} (hd : d₁ ≤ d₂) (h : HasBoundedRainbowEmbeddings M d₂ ε f) :
    HasBoundedRainbowEmbeddings M d₁ ε f :=
  ⟨h.1, h.2.1, fun m G hm he φ hφ ↦ by
    rw [← rainbowEmbFixedVert_hammingBallInclusion hd f G φ]
    exact h.2.2 m G hm he _ (hasDiamLE_image_hammingBallInclusion hd φ hφ)⟩

/-- Error monotonicity of `HasBoundedRainbowEmbeddings`. -/
theorem HasBoundedRainbowEmbeddings.mono_eps {M d : ℕ} {ε₁ ε₂ : ℝ}
    {f : (Fin n → ZMod 2) → ℝ} (hε : ε₁ ≤ ε₂) (h : HasBoundedRainbowEmbeddings M d ε₁ f) :
    HasBoundedRainbowEmbeddings M d ε₂ f :=
  ⟨h.1, h.2.1, fun m G hm he φ hφ ↦ (h.2.2 m G hm he φ hφ).trans_le hε⟩

/-- All-Maps Rainbow Embeddings Property using `homRainbowEmbFixedVert` (`|E(G)| ≤ 2^(n/2)`). -/
def HasAllMapsRainbowEmbeddings (d : ℕ) (ε : ℝ) (f : (Fin n → ZMod 2) → ℝ) : Prop :=
  IsBoolPM f ∧ |fourierCoeff f 0| < 1 / 2 ∧ ∀ (m : ℕ) (G : SimpleGraph (Fin m)),
    (Nat.card ↥G.edgeSet : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / 2) →
    ∀ (φ : Fin m ↪ ↥(TauCeti.hammingBall (0 : Fin n → ZMod 2) d)),
      HasDiamLE d (Subtype.val '' Set.range φ) →
        |homRainbowEmbFixedVert G (rainbowHammingGraph d f) φ -
          ((2 : ℝ) ^ Nat.card ↥G.edgeSet)⁻¹| < ε
theorem hasAllMapsRainbowEmbeddings_def (d : ℕ) (ε : ℝ) (f : (Fin n → ZMod 2) → ℝ) :
    HasAllMapsRainbowEmbeddings d ε f = (IsBoolPM f ∧ |fourierCoeff f 0| < 1 / 2 ∧
      ∀ m (G : SimpleGraph (Fin m)), (Nat.card ↥G.edgeSet : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / 2) →
        ∀ (φ : Fin m ↪ ↥(TauCeti.hammingBall (0 : Fin n → ZMod 2) d)),
          HasDiamLE d (Subtype.val '' Set.range φ) →
            |homRainbowEmbFixedVert G (rainbowHammingGraph d f) φ -
              ((2 : ℝ) ^ Nat.card ↥G.edgeSet)⁻¹| < ε) := by rfl
@[simp, grind =] theorem hasAllMapsRainbowEmbeddings_iff {d : ℕ} {ε : ℝ}
    {f : (Fin n → ZMod 2) → ℝ} :
    HasAllMapsRainbowEmbeddings d ε f ↔ IsBoolPM f ∧ |fourierCoeff f 0| < 1 / 2 ∧
      ∀ m (G : SimpleGraph (Fin m)), (Nat.card ↥G.edgeSet : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / 2) →
        ∀ (φ : Fin m ↪ ↥(TauCeti.hammingBall (0 : Fin n → ZMod 2) d)),
          HasDiamLE d (Subtype.val '' Set.range φ) →
            |homRainbowEmbFixedVert G (rainbowHammingGraph d f) φ -
              ((2 : ℝ) ^ Nat.card ↥G.edgeSet)⁻¹| < ε := by exact Iff.rfl

/-- Rank monotonicity of `HasAllMapsRainbowEmbeddings`. -/
theorem HasAllMapsRainbowEmbeddings.mono_rank {d₁ d₂ : ℕ} {ε : ℝ}
    {f : (Fin n → ZMod 2) → ℝ} (hd : d₁ ≤ d₂) (h : HasAllMapsRainbowEmbeddings d₂ ε f) :
    HasAllMapsRainbowEmbeddings d₁ ε f :=
  ⟨h.1, h.2.1, fun m G he φ hφ ↦ by
    rw [← homRainbowEmbFixedVert_hammingBallInclusion hd f G φ]
    exact h.2.2 m G he _ (hasDiamLE_image_hammingBallInclusion hd φ hφ)⟩

/-- Error monotonicity of `HasAllMapsRainbowEmbeddings`. -/
theorem HasAllMapsRainbowEmbeddings.mono_eps {d : ℕ} {ε₁ ε₂ : ℝ}
    {f : (Fin n → ZMod 2) → ℝ} (hε : ε₁ ≤ ε₂) (h : HasAllMapsRainbowEmbeddings d ε₁ f) :
    HasAllMapsRainbowEmbeddings d ε₂ f :=
  ⟨h.1, h.2.1, fun m G he φ hφ ↦ (h.2.2 m G he φ hφ).trans_le hε⟩

end QuasirandomProperties

/-- For `2 ≤ m`, `innerProdBool m` satisfies `HasExactBalancedInfluences k` for every `k`. -/
theorem hasExactBalancedInfluences_innerProdBool {m : ℕ} (hm : 2 ≤ m) (k : ℕ) :
    HasExactBalancedInfluences k (innerProdBool m) :=
  ⟨isBoolPM_innerProdBool m, abs_fourierCoeff_innerProdBool_zero_lt_half hm,
    fun _ hγ0 _ ↦ (isBent_innerProdBool m).dirInfluence_eq_half hγ0⟩

/-! ### Uniform and Asymptotic Quasi-Random Implication & Equivalence -/

/-- Family of Dimension-Indexed Boolean Quasi-Random Properties `P n d ε f`. -/
abbrev QRPropertyFamily : Type := ∀ ⦃n : ℕ⦄, ℕ → ℝ → ((Fin n → ZMod 2) → ℝ) → Prop

/-- Uniform quasi-random implication $P \implies Q$: for every $d \ge 1$ and $\varepsilon > 0$,
there exists $\delta > 0$ independent of $n$ such that $P_n(d, \delta, f) \implies
Q_n(d, \varepsilon, f)$ for all $n$ and $f$. -/
def QuasiRandomImplies (P Q : QRPropertyFamily) : Prop :=
  ∀ ⦃d : ℕ⦄, 1 ≤ d → ∀ ⦃ε : ℝ⦄, 0 < ε → ∃ δ > 0, ∀ ⦃n : ℕ⦄ (f : (Fin n → ZMod 2) → ℝ),
    P d δ f → Q d ε f
theorem quasiRandomImplies_def (P Q : QRPropertyFamily) :
    QuasiRandomImplies P Q = (∀ ⦃d : ℕ⦄, 1 ≤ d → ∀ ⦃ε : ℝ⦄, 0 < ε → ∃ δ > 0,
      ∀ ⦃n : ℕ⦄ (f : (Fin n → ZMod 2) → ℝ), P d δ f → Q d ε f) := by rfl

/-- Uniform quasi-random equivalence $P \iff Q$. -/
def QuasiRandomEquiv (P Q : QRPropertyFamily) : Prop :=
  QuasiRandomImplies P Q ∧ QuasiRandomImplies Q P
theorem quasiRandomEquiv_def (P Q : QRPropertyFamily) :
    QuasiRandomEquiv P Q = (QuasiRandomImplies P Q ∧ QuasiRandomImplies Q P) := by rfl

/-- Reflexivity of `QuasiRandomImplies`. -/
theorem QuasiRandomImplies.refl (P : QRPropertyFamily) : QuasiRandomImplies P P :=
  fun _ _ ε hε ↦ ⟨ε, hε, fun _ _ h ↦ h⟩

/-- Transitivity of `QuasiRandomImplies`. -/
theorem QuasiRandomImplies.trans {P Q R : QRPropertyFamily}
    (hPQ : QuasiRandomImplies P Q) (hQR : QuasiRandomImplies Q R) : QuasiRandomImplies P R := by
  intro d hd ε hε
  obtain ⟨δ₁, hδ₁, h1⟩ := hQR hd hε
  obtain ⟨δ₂, hδ₂, h2⟩ := hPQ hd hδ₁
  exact ⟨δ₂, hδ₂, fun _ f hf ↦ h1 f (h2 f hf)⟩

/-- Reflexivity of `QuasiRandomEquiv`. -/
theorem QuasiRandomEquiv.refl (P : QRPropertyFamily) : QuasiRandomEquiv P P :=
  ⟨.refl P, .refl P⟩

/-- Symmetry of `QuasiRandomEquiv`. -/
theorem QuasiRandomEquiv.symm {P Q : QRPropertyFamily} (h : QuasiRandomEquiv P Q) :
    QuasiRandomEquiv Q P := ⟨h.2, h.1⟩

/-- Transitivity of `QuasiRandomEquiv`. -/
theorem QuasiRandomEquiv.trans {P Q R : QRPropertyFamily}
    (hPQ : QuasiRandomEquiv P Q) (hQR : QuasiRandomEquiv Q R) : QuasiRandomEquiv P R :=
  ⟨hPQ.1.trans hQR.1, hQR.2.trans hPQ.2⟩

/-- Asymptotic quasi-random implication in the Chung–Graham–Wilson regime (for any bias margin
$\eta > 0$ with $|\widehat{f}(0)| \le 1 / 2 - \eta$, there exist $\delta > 0$ and $N_0 \in
\mathbb{N}$ such that $P_n(d, \delta, f) \implies Q_n(d, \varepsilon, f)$ for all $n \ge N_0$). -/
def AsymptoticQRImplies (P Q : QRPropertyFamily) : Prop :=
  ∀ ⦃d : ℕ⦄, 1 ≤ d → ∀ ⦃ε : ℝ⦄, 0 < ε → ∀ ⦃η : ℝ⦄, 0 < η →
    ∃ (δ : ℝ) (N₀ : ℕ), 0 < δ ∧ ∀ ⦃n : ℕ⦄, N₀ ≤ n → ∀ (f : (Fin n → ZMod 2) → ℝ),
      |fourierCoeff f 0| ≤ 1 / 2 - η → P d δ f → Q d ε f
theorem asymptoticQRImplies_def (P Q : QRPropertyFamily) :
    AsymptoticQRImplies P Q = (∀ ⦃d : ℕ⦄, 1 ≤ d → ∀ ⦃ε : ℝ⦄, 0 < ε → ∀ ⦃η : ℝ⦄, 0 < η →
      ∃ (δ : ℝ) (N₀ : ℕ), 0 < δ ∧ ∀ ⦃n : ℕ⦄, N₀ ≤ n → ∀ (f : (Fin n → ZMod 2) → ℝ),
        |fourierCoeff f 0| ≤ 1 / 2 - η → P d δ f → Q d ε f) := by rfl

/-- Asymptotic quasi-random equivalence $P \iff_{\mathrm{asymp}} Q$. -/
def AsymptoticQREquiv (P Q : QRPropertyFamily) : Prop :=
  AsymptoticQRImplies P Q ∧ AsymptoticQRImplies Q P
theorem asymptoticQREquiv_def (P Q : QRPropertyFamily) :
    AsymptoticQREquiv P Q = (AsymptoticQRImplies P Q ∧ AsymptoticQRImplies Q P) := by rfl

/-- Every uniform `QuasiRandomImplies` induces `AsymptoticQRImplies` with threshold `N₀ = 0`. -/
theorem QuasiRandomImplies.toAsymptotic {P Q : QRPropertyFamily} (h : QuasiRandomImplies P Q) :
    AsymptoticQRImplies P Q := by
  intro d hd ε hε _ _
  obtain ⟨δ, hδ, hPQ⟩ := h hd hε
  exact ⟨δ, 0, hδ, fun _ _ f _ hf ↦ hPQ f hf⟩

/-- Transitivity of `AsymptoticQRImplies`. -/
theorem AsymptoticQRImplies.trans {P Q R : QRPropertyFamily}
    (hPQ : AsymptoticQRImplies P Q) (hQR : AsymptoticQRImplies Q R) :
    AsymptoticQRImplies P R := by
  intro d hd ε hε η hη
  obtain ⟨δ₁, N₁, hδ₁, h1⟩ := hQR hd hε hη
  obtain ⟨δ₂, N₂, hδ₂, h2⟩ := hPQ hd hδ₁ hη
  exact ⟨δ₂, max N₁ N₂, hδ₂, fun _ hn f hf0 hf ↦
    h1 (le_of_max_le_left hn) f hf0 (h2 (le_of_max_le_right hn) f hf0 hf)⟩

/-- Reflexivity of `AsymptoticQREquiv`. -/
theorem AsymptoticQREquiv.refl (P : QRPropertyFamily) : AsymptoticQREquiv P P :=
  ⟨(QuasiRandomImplies.refl P).toAsymptotic, (QuasiRandomImplies.refl P).toAsymptotic⟩

/-- Symmetry of `AsymptoticQREquiv`. -/
theorem AsymptoticQREquiv.symm {P Q : QRPropertyFamily} (h : AsymptoticQREquiv P Q) :
    AsymptoticQREquiv Q P := ⟨h.2, h.1⟩

/-- Transitivity of `AsymptoticQREquiv`. -/
theorem AsymptoticQREquiv.trans {P Q R : QRPropertyFamily}
    (hPQ : AsymptoticQREquiv P Q) (hQR : AsymptoticQREquiv Q R) : AsymptoticQREquiv P R :=
  ⟨hPQ.1.trans hQR.1, hQR.2.trans hPQ.2⟩

end Papers.arxiv_2209_03573
