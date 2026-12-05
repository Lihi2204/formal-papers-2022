module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Hickman, James Wright, "A
   non-archimedean variant of Littlewood--Paley theory for curves", arXiv:2203.13644v1,
   https://arxiv.org/abs/2203.13644v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_13644.MainProposition
public import PaperLib.NumberTheory.LocalField.FourierPlancherel

import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Topology.Algebra.Group.Quotient

/-!
# Non-Archimedean Square Function Estimate for the Moment Curve

This module formalizes Section 1.1 (`\eqref{eq: padic ex op}`, `\eqref{eq: ex dec}`, Theorem 1.2)
and Section 4 (`\label{sec: Cordoba Fefferman}`) of Hickman–Wright (`arXiv:2203.13644`):

1. **Extension operator & ball decomposition (`extensionOp`, `extensionOpBall`)**: for a
   nonarchimedean local field `K`, an additive character `e : AddChar K ℂ` trivial on `𝒪[K]` and
   non-principal on `π_K⁻¹ 𝒪[K]`, and `f : K → ℂ`,
   `Ef(x) = ∫ t in 𝒪[K], e(∑_{j=1}^n x_j t^j) f(t) dμ(t)` decomposes as
   `Ef = ∑_{I ∈ ℐ(q_K^{-α})} E_I f` over the `q_K^α` disjoint balls of radius `q_K^{-α}` in
   `𝒪[K]`.
2. **Córdoba–Fefferman off-diagonal orthogonality (`cordoba_fefferman_orthogonality`)**: if
   `residueChar K > n ≥ 2`, `1 ≤ m ≤ n`, and `I_1, …, I_m, J_1, …, J_m ∈ ℐ(q_K^{-α})` are not
   permutations of one another, then for all `s_k ∈ I_k` and `t_k ∈ J_k`, the oscillatory phase
   integral over `B(0, q_K^{α n}) ⊆ K^n` vanishes by Proposition 1.3 (`main_proposition`).
3. **Theorem 1.2 (`square_function_estimate`)**: for all `1 ≤ m ≤ n`, `α : ℕ`, `x₀ : Fin n → K`,
   and `f : K → ℂ` integrable on `𝒪[K]`,
   `‖Ef‖_{L^{2m}(B(x₀, q_K^{α n}))} ≤ (m!)^{1/(2m)} ‖(∑_I |E_I f|^2)^{1/2}‖_{L^{2m}(B)}`.

## Main declarations

- `Papers.«arxiv-2203.13644».momentCurve`: the moment curve `t ↦ (t, t^2, …, t^n)` on `K`.
- `Papers.«arxiv-2203.13644».extensionOp`: the moment-curve Fourier extension operator
  (`\eqref{eq: padic ex op}`).
- `Papers.«arxiv-2203.13644».BallIndex`, `Papers.«arxiv-2203.13644».ballPiece`,
  `Papers.«arxiv-2203.13644».extensionOpBall`: ball decomposition `ℐ(q_K^{-α})`
  (`\eqref{eq: ex dec}`), together with `ballPiece_eq_inter_closedBall`, `ballPiece_eq_closedBall`,
  and `card_ballIndex`.
- `Papers.«arxiv-2203.13644».cordoba_fefferman_orthogonality`: Córdoba–Fefferman off-diagonal
  vanishing via `main_proposition`.
- `Papers.«arxiv-2203.13644».square_function_estimate`: Theorem 1.2 (`\label{thm: sf}`).
- `Papers.«arxiv-2203.13644».exists_smoothUnitaryAddChar_padic`,
  `Papers.«arxiv-2203.13644».square_function_estimate_witness_three`: explicit `ℚ_[3]` witness.

## Source correspondence

- Section 1.1 (`\eqref{eq: padic ex op}`, `\eqref{eq: ex dec}`, `\label{thm: sf}`): `extensionOp`,
  `BallIndex`, `ballPiece`, `ballPiece_eq_inter_closedBall`, `card_ballIndex`, `extensionOpBall`,
  `extensionOp_eq_sum_extensionOpBall`, `square_function_estimate`.
- Section 4 (`\label{sec: Cordoba Fefferman}`, `\eqref{eq: CF 1}`, `\eqref{eq: CF 2}`):
  `cordoba_fefferman_orthogonality`, `square_function_estimate`.
-/

@[expose] public section

namespace Papers.arxiv_2203_13644

noncomputable section

open MeasureTheory Set Topology ValuativeRel IsLocalRing IsNonarchimedeanLocalField TauCeti
open scoped ENNReal NNReal Pointwise

section MomentCurve

variable {K : Type*} [Monoid K]

/-- The moment curve `γ(t) = (t, t^2, …, t^n) ∈ K^n` for `t : K`. -/
def momentCurve (n : ℕ) (t : K) : Fin n → K :=
  fun j ↦ t ^ ((j : ℕ) + 1)

/-- Unfolding identity for `momentCurve`. -/
theorem momentCurve_def (n : ℕ) (t : K) (j : Fin n) :
    momentCurve n t j = t ^ ((j : ℕ) + 1) := rfl

end MomentCurve

section BallDecomposition

/-- The additive subgroup `{t ∈ 𝒪[K] : |t|_K ≤ q_K^{-α}}` of `𝒪[K]`. -/
def integerBallSubgroup (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (α : ℕ) : AddSubgroup 𝒪[K] :=
  (valuationBallAddSubgroup K (α : ℤ)).comap 𝒪[K].subtype

/-- Unfolding identity for `integerBallSubgroup`. -/
theorem integerBallSubgroup_def (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (α : ℕ) :
    integerBallSubgroup K α = (valuationBallAddSubgroup K (α : ℤ)).comap 𝒪[K].subtype := rfl

/-- The finite index type `ℐ(q_K^{-α}) = 𝒪[K] / {t ∈ 𝒪[K] : |t|_K ≤ q_K^{-α}}` of closed balls of
radius `q_K^{-α}` partitioning `𝒪[K]`. -/
abbrev BallIndex (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (α : ℕ) :=
  𝒪[K] ⧸ integerBallSubgroup K α

/-- The closed ball `I ⊆ 𝒪[K]` of radius `q_K^{-α}` indexed by `I : BallIndex K α`. -/
def ballPiece (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (α : ℕ) (I : BallIndex K α) : Set K :=
  {t : K | ∃ (ht : t ∈ 𝒪[K]), (QuotientAddGroup.mk ⟨t, ht⟩ : BallIndex K α) = I}

/-- Unfolding identity for `ballPiece`. -/
theorem ballPiece_def (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (α : ℕ) (I : BallIndex K α) :
    ballPiece K α I =
      {t : K | ∃ (ht : t ∈ 𝒪[K]), (QuotientAddGroup.mk ⟨t, ht⟩ : BallIndex K α) = I} := rfl

end BallDecomposition

section ExtensionOperator

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- Openness of `valuationBall K m` in `K`. -/
lemma isOpen_valuationBall_of_isNonarchimedeanLocalField (m : ℤ) :
    IsOpen (valuationBall K m) := by
  have h1 : IsOpen (localLatticeBox K 1 m : Set (Fin 1 → K)) :=
    isOpen_localLatticeBox (F := K) 1 m
  have hpre :
      (fun t : K ↦ fun _ : Fin 1 ↦ t) ⁻¹' (localLatticeBox K 1 m : Set (Fin 1 → K)) =
        valuationBall K m := by
    ext t
    simp [mem_localLatticeBox_iff]
  rw [← hpre]
  exact h1.preimage (continuous_pi fun _ ↦ continuous_id)

/-- Finiteness of the ball partition index `BallIndex K α`. -/
instance instFiniteBallIndex (α : ℕ) : Finite (BallIndex K α) := by
  have hopen : IsOpen (integerBallSubgroup K α : Set 𝒪[K]) :=
    (isOpen_valuationBall_of_isNonarchimedeanLocalField (K := K) (α : ℤ)).preimage
      continuous_subtype_val
  have : DiscreteTopology (BallIndex K α) := QuotientAddGroup.discreteTopology hopen
  exact finite_of_compact_of_discrete

/-- Every `ballPiece K α I` is contained in `𝒪[K]`. -/
theorem ballPiece_subset_integer (α : ℕ) (I : BallIndex K α) :
    ballPiece K α I ⊆ (𝒪[K] : Set K) :=
  fun _ ⟨ht, _⟩ ↦ ht

/-- Every `ballPiece K α I` is nonempty. -/
theorem ballPiece_nonempty (α : ℕ) (I : BallIndex K α) :
    (ballPiece K α I).Nonempty := by
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective I
  exact ⟨(a : K), a.2, rfl⟩

/-- Distinct indices in `BallIndex K α` yield disjoint balls in `𝒪[K]`. -/
theorem pairwiseDisjoint_ballPiece (α : ℕ) :
    (Set.univ : Set (BallIndex K α)).PairwiseDisjoint (ballPiece K α) := by
  intro I _ J _ hIJ
  change Disjoint (ballPiece K α I) (ballPiece K α J)
  rw [Set.disjoint_left]
  intro t ⟨ht₁, h1⟩ ⟨_, h2⟩
  exact hIJ (h1.symm.trans h2)

/-- Two points in `ballPiece K α I` are at normalized distance at most `q_K^{-α}`. -/
theorem normalizedAbsoluteValue_sub_le_of_mem_ballPiece {α : ℕ} {I : BallIndex K α} {t₁ t₂ : K}
    (ht₁ : t₁ ∈ ballPiece K α I) (ht₂ : t₂ ∈ ballPiece K α I) :
    normalizedAbsoluteValue K (t₁ - t₂) ≤ (Nat.card 𝓀[K] : ℚ≥0) ^ (-(α : ℤ)) := by
  obtain ⟨h1, hq1⟩ := ht₁
  obtain ⟨h2, hq2⟩ := ht₂
  have heq :
      (QuotientAddGroup.mk ⟨t₁, h1⟩ : BallIndex K α) = QuotientAddGroup.mk ⟨t₂, h2⟩ :=
    hq1.trans hq2.symm
  rw [QuotientAddGroup.eq] at heq
  have hmem : t₁ - t₂ ∈ valuationBall K (α : ℤ) := by
    have hneg : -t₁ + t₂ ∈ valuationBall K (α : ℤ) := heq
    simpa [sub_eq_add_neg, add_comm] using (valuationBallAddSubgroup K (α : ℤ)).neg_mem hneg
  exact mem_valuationBall_iff_normalizedAbsoluteValue_le.mp hmem

/-- Coset translation description of `ballPiece K α (QuotientAddGroup.mk a)`. -/
theorem ballPiece_mk_eq_vadd_valuationBall (α : ℕ) (a : 𝒪[K]) :
    ballPiece K α (QuotientAddGroup.mk a) = (a : K) +ᵥ valuationBall K (α : ℤ) := by
  ext t
  simp only [ballPiece, Set.mem_ofPred_eq, mem_vadd_set, vadd_eq_add]
  refine ⟨fun ⟨ht, hq⟩ ↦ ?_, fun ⟨v, hv, htv⟩ ↦ ?_⟩
  · rw [QuotientAddGroup.eq] at hq
    have hmem : -(a : K) + t ∈ valuationBall K (α : ℤ) := by
      have hneg : -t + (a : K) ∈ valuationBall K (α : ℤ) := hq
      simpa [add_comm] using (valuationBallAddSubgroup K (α : ℤ)).neg_mem hneg
    exact ⟨-(a : K) + t, hmem, by ring⟩
  · subst htv
    have ht_mem : (a : K) + v ∈ 𝒪[K] := by
      have hv_int : v ∈ 𝒪[K] := by
        rw [mem_integer_iff_normalizedAbsoluteValue_le_one]
        have h1 := mem_valuationBall_iff_normalizedAbsoluteValue_le.mp hv
        have hq_ge : (1 : ℚ≥0) ≤ (Nat.card 𝓀[K] : ℚ≥0) := by
          have hq2 : 1 < Nat.card 𝓀[K] := Finite.one_lt_card
          exact_mod_cast hq2.le
        exact h1.trans (zpow_le_one_of_nonpos₀ hq_ge (by omega))
      exact 𝒪[K].add_mem a.2 hv_int
    refine ⟨ht_mem, ?_⟩
    rw [QuotientAddGroup.eq, integerBallSubgroup, AddSubgroup.mem_comap]
    change -((a : K) + v) + (a : K) ∈ valuationBall K (α : ℤ)
    rw [show -((a : K) + v) + (a : K) = -v by ring]
    exact (valuationBallAddSubgroup K (α : ℤ)).neg_mem hv

/-- Characterization of `ballPiece K α I` as `{t ∈ 𝒪[K] | |t - a|_K ≤ q_K^{-α}}` for any center
`a ∈ ballPiece K α I`. -/
theorem ballPiece_eq_setOf_normalizedAbsoluteValue_le {α : ℕ} {I : BallIndex K α} {a : K}
    (ha : a ∈ ballPiece K α I) :
    ballPiece K α I =
      {t ∈ (𝒪[K] : Set K) |
        (normalizedAbsoluteValue K (t - a) : ℝ) ≤ (Nat.card 𝓀[K] : ℝ) ^ (-(α : ℤ))} := by
  obtain ⟨haO, rfl⟩ := ha
  rw [ballPiece_mk_eq_vadd_valuationBall]
  ext t
  simp only [mem_vadd_set, vadd_eq_add, Set.mem_ofPred_eq, SetLike.mem_coe]
  refine ⟨fun ⟨v, hv, hvt⟩ ↦ ?_, fun ⟨_, hle⟩ ↦ ?_⟩
  · have htv : t - a = v := by linear_combination -hvt
    have hvO : v ∈ 𝒪[K] := by
      rw [mem_integer_iff_normalizedAbsoluteValue_le_one]
      have h1 := mem_valuationBall_iff_normalizedAbsoluteValue_le.mp hv
      have hq_ge : (1 : ℚ≥0) ≤ (Nat.card 𝓀[K] : ℚ≥0) := by
        have hq2 : 1 < Nat.card 𝓀[K] := Finite.one_lt_card
        exact_mod_cast hq2.le
      exact h1.trans (zpow_le_one_of_nonpos₀ hq_ge (by omega))
    have htO : t ∈ 𝒪[K] := by
      rw [← hvt]
      exact 𝒪[K].add_mem haO hvO
    refine ⟨htO, ?_⟩
    rw [htv]
    have hq_le := mem_valuationBall_iff_normalizedAbsoluteValue_le.mp hv
    simpa only [NNRat.cast_zpow, NNRat.cast_natCast] using NNRat.cast_le (K := ℝ).mpr hq_le
  · refine ⟨t - a, ?_, by ring⟩
    rw [mem_valuationBall_iff_normalizedAbsoluteValue_le]
    exact NNRat.cast_le (K := ℝ).mp
      (by simpa only [NNRat.cast_zpow, NNRat.cast_natCast] using hle)

/-- `ballPiece K α I` equals the intersection of `𝒪[K]` with the closed metric ball of radius
`q_K^{-α}` under `normalizedNormedField K`. -/
theorem ballPiece_eq_inter_closedBall {α : ℕ} {I : BallIndex K α} {a : K}
    (ha : a ∈ ballPiece K α I) :
    let _ := normalizedNormedField K
    ballPiece K α I =
      (𝒪[K] : Set K) ∩ Metric.closedBall a ((Nat.card 𝓀[K] : ℝ) ^ (-(α : ℤ))) := by
  let _ := normalizedNormedField K
  rw [ballPiece_eq_setOf_normalizedAbsoluteValue_le ha]
  ext t
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, SetLike.mem_coe, Metric.mem_closedBall,
    dist_eq_norm, normalizedNormedField_norm_def]

/-- Since `a ∈ 𝒪[K]` and `q_K^{-α} ≤ 1`, `ballPiece K α I` equals the closed metric ball of radius
`q_K^{-α}` under `normalizedNormedField K`. -/
theorem ballPiece_eq_closedBall {α : ℕ} {I : BallIndex K α} {a : K}
    (ha : a ∈ ballPiece K α I) :
    let _ := normalizedNormedField K
    ballPiece K α I = Metric.closedBall a ((Nat.card 𝓀[K] : ℝ) ^ (-(α : ℤ))) := by
  let _ := normalizedNormedField K
  rw [ballPiece_eq_inter_closedBall ha]
  ext t
  refine ⟨fun ⟨_, ht⟩ ↦ ht, fun ht ↦ ⟨?_, ht⟩⟩
  have haO : a ∈ 𝒪[K] := ballPiece_subset_integer α I ha
  rw [Metric.mem_closedBall, dist_eq_norm, normalizedNormedField_norm_def] at ht
  have hsub : t - a ∈ valuationBall K (α : ℤ) := by
    rw [mem_valuationBall_iff_normalizedAbsoluteValue_le]
    exact NNRat.cast_le (K := ℝ).mp
      (by simpa only [NNRat.cast_zpow, NNRat.cast_natCast] using ht)
  have hsub_le := mem_valuationBall_iff_normalizedAbsoluteValue_le.mp hsub
  have hq_ge : (1 : ℚ≥0) ≤ (Nat.card 𝓀[K] : ℚ≥0) := by
    have hq2 : 1 < Nat.card 𝓀[K] := Finite.one_lt_card
    exact_mod_cast hq2.le
  have hsubO : t - a ∈ 𝒪[K] := by
    rw [mem_integer_iff_normalizedAbsoluteValue_le_one]
    exact hsub_le.trans (zpow_le_one_of_nonpos₀ hq_ge (by omega))
  simpa using 𝒪[K].add_mem hsubO haO

/-- `ballPiece K α I` is open and closed (hence measurable) in `K`. -/
theorem isOpen_ballPiece (α : ℕ) (I : BallIndex K α) : IsOpen (ballPiece K α I) := by
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective I
  rw [ballPiece_mk_eq_vadd_valuationBall]
  exact (isOpen_valuationBall_of_isNonarchimedeanLocalField (K := K) (α : ℤ)).vadd (a : K)

/-- `𝒪[K]` is the disjoint union of `ballPiece K α I` over `I : BallIndex K α`. -/
theorem iUnion_ballPiece_eq_integer (α : ℕ) :
    (⋃ I : BallIndex K α, ballPiece K α I) = (𝒪[K] : Set K) := by
  ext t
  simp only [Set.mem_iUnion, ballPiece, Set.mem_ofPred_eq, SetLike.mem_coe]
  exact ⟨fun ⟨_, ht, _⟩ ↦ ht, fun ht ↦ ⟨QuotientAddGroup.mk ⟨t, ht⟩, ht, rfl⟩⟩

/-- Cardinality of `BallIndex K α`: `Nat.card (BallIndex K α) = Nat.card 𝓀[K] ^ α`. -/
theorem card_ballIndex (α : ℕ) :
    Nat.card (BallIndex K α) = Nat.card 𝓀[K] ^ α := by
  let _ : Fintype (BallIndex K α) := Fintype.ofFinite (BallIndex K α)
  let _ : MeasurableSpace K := borel K
  have _ : BorelSpace K := ⟨rfl⟩
  have hvol : ∀ I : BallIndex K α,
      localAddHaar K (ballPiece K α I) = (Nat.card 𝓀[K] : ℝ≥0∞) ^ (-(α : ℤ)) := by
    intro I
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective I
    rw [ballPiece_mk_eq_vadd_valuationBall, measure_vadd, localAddHaar_valuationBall]
  have hunion :
      (𝒪[K] : Set K) = ⋃ I ∈ (Finset.univ : Finset (BallIndex K α)), ballPiece K α I := by
    simp [iUnion_ballPiece_eq_integer]
  have hone : (1 : ℝ≥0∞) =
      (Fintype.card (BallIndex K α) : ℝ≥0∞) * (Nat.card 𝓀[K] : ℝ≥0∞) ^ (-(α : ℤ)) := by
    calc (1 : ℝ≥0∞)
        = localAddHaar K (𝒪[K] : Set K) := (localAddHaar_integer K).symm
      _ = localAddHaar K (⋃ I ∈ (Finset.univ : Finset (BallIndex K α)), ballPiece K α I) := by
          rw [hunion]
      _ = ∑ I : BallIndex K α, localAddHaar K (ballPiece K α I) :=
          measure_biUnion_finset
            (fun I _ J _ hIJ ↦ pairwiseDisjoint_ballPiece (K := K) α
              (Set.mem_univ I) (Set.mem_univ J) hIJ)
            (fun I _ ↦ (isOpen_ballPiece (K := K) α I).measurableSet)
      _ = ∑ _I : BallIndex K α, (Nat.card 𝓀[K] : ℝ≥0∞) ^ (-(α : ℤ)) :=
          Finset.sum_congr rfl fun I _ ↦ hvol I
      _ = (Fintype.card (BallIndex K α) : ℝ≥0∞) * (Nat.card 𝓀[K] : ℝ≥0∞) ^ (-(α : ℤ)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hq0 : (Nat.card 𝓀[K] : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hq_top : (Nat.card 𝓀[K] : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hmul := congrArg (· * (Nat.card 𝓀[K] : ℝ≥0∞) ^ (α : ℤ)) hone
  rw [one_mul, mul_assoc, ← ENNReal.zpow_add hq0 hq_top, neg_add_cancel, zpow_zero, mul_one,
    zpow_natCast] at hmul
  have hcard : Fintype.card (BallIndex K α) = Nat.card 𝓀[K] ^ α := by
    rw [← Nat.cast_pow] at hmul
    exact_mod_cast hmul.symm
  rw [Nat.card_eq_fintype_card, hcard]

/-- **Extension operator (`\eqref{eq: padic ex op}`)**: for an additive character `e : AddChar K ℂ`,
`n : ℕ`, `f : K → ℂ`, and `x : Fin n → K`,
`Ef(x) = ∫ t in 𝒪[K], e(∑_{j=1}^n x_j t^j) f(t) dμ(t)` with respect to the normalized Haar
measure `localAddHaar K`. -/
def extensionOp [MeasurableSpace K] [BorelSpace K] (e : AddChar K ℂ) (n : ℕ) (f : K → ℂ)
    (x : Fin n → K) : ℂ :=
  ∫ t in (𝒪[K] : Set K), e (∑ j : Fin n, x j * momentCurve n t j) * f t ∂(localAddHaar K)

/-- Unfolding identity for `extensionOp`. -/
theorem extensionOp_def [MeasurableSpace K] [BorelSpace K] (e : AddChar K ℂ) (n : ℕ) (f : K → ℂ)
    (x : Fin n → K) :
    extensionOp e n f x =
      ∫ t in (𝒪[K] : Set K), e (∑ j : Fin n, x j * t ^ ((j : ℕ) + 1)) * f t ∂(localAddHaar K) :=
  rfl

/-- Localized extension operator `E_I f := E(f · χ_I)` for `I ∈ ℐ(q_K^{-α})`
(`\eqref{eq: ex dec}`). -/
def extensionOpBall [MeasurableSpace K] [BorelSpace K] (e : AddChar K ℂ) (n α : ℕ)
    (I : BallIndex K α) (f : K → ℂ) (x : Fin n → K) : ℂ :=
  extensionOp e n ((ballPiece K α I).indicator f) x

/-- Unfolding identity for `extensionOpBall`. -/
theorem extensionOpBall_def [MeasurableSpace K] [BorelSpace K] (e : AddChar K ℂ) (n α : ℕ)
    (I : BallIndex K α) (f : K → ℂ) (x : Fin n → K) :
    extensionOpBall e n α I f x =
      extensionOp e n ((ballPiece K α I).indicator f) x := rfl

/-- **Decomposition `\eqref{eq: ex dec}`**: `Ef = ∑_{I ∈ ℐ(q_K^{-α})} E_I f` for any `f : K → ℂ`
integrable on `𝒪[K]`. -/
theorem extensionOp_eq_sum_extensionOpBall [MeasurableSpace K] [BorelSpace K]
    {e : AddChar K ℂ} (he : IsSmoothUnitaryAddChar e) (n α : ℕ) {f : K → ℂ}
    (hf : IntegrableOn f (𝒪[K] : Set K) (localAddHaar K)) (x : Fin n → K) :
    let _ : Fintype (BallIndex K α) := Fintype.ofFinite (BallIndex K α)
    extensionOp e n f x = ∑ I : BallIndex K α, extensionOpBall e n α I f x := by
  intro _
  let g : K → ℂ := fun t ↦ e (∑ j : Fin n, x j * momentCurve n t j) * f t
  have hphase_cont : Continuous fun t : K ↦ e (∑ j : Fin n, x j * momentCurve n t j) := by
    refine he.1.comp (continuous_finsetSum Finset.univ fun j _ ↦ ?_)
    exact continuous_const.mul (continuous_pow ((j : ℕ) + 1))
  have hg_int : IntegrableOn g (𝒪[K] : Set K) (localAddHaar K) :=
    hf.bdd_mul hphase_cont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun t ↦ by rw [he.2.1])
  have hunion :
      (𝒪[K] : Set K) = ⋃ I ∈ (Finset.univ : Finset (BallIndex K α)), ballPiece K α I := by
    simp [iUnion_ballPiece_eq_integer]
  rw [extensionOp, hunion]
  rw [integral_biUnion_finset Finset.univ
    (fun I _ ↦ (isOpen_ballPiece (K := K) α I).measurableSet)
    (fun I _ J _ hIJ ↦ pairwiseDisjoint_ballPiece (K := K) α
      (Set.mem_univ I) (Set.mem_univ J) hIJ)
    (fun I _ ↦ hg_int.mono_set (ballPiece_subset_integer α I))]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [extensionOpBall, extensionOp,
    ← integral_indicator (isOpen_ballPiece (K := K) α I).measurableSet,
    ← integral_indicator Valuation.isOpen_integer.measurableSet]
  congr 1
  ext t
  by_cases ht : t ∈ ballPiece K α I
  · have htO : t ∈ (𝒪[K] : Set K) := ballPiece_subset_integer α I ht
    simp [g, ht, htO]
  · by_cases htO : t ∈ (𝒪[K] : Set K) <;> simp [g, ht, htO]

private lemma continuous_extensionOp [MeasurableSpace K] [BorelSpace K]
    {e : AddChar K ℂ} (he : IsSmoothUnitaryAddChar e) (n : ℕ) {f : K → ℂ}
    (hf : IntegrableOn f (𝒪[K] : Set K) (localAddHaar K)) :
    Continuous (extensionOp e n f) := by
  rw [continuous_iff_seqContinuous]
  intro u y huy
  refine tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖f t‖)
    (Filter.Eventually.of_forall fun k ↦ ?_)
    (Filter.Eventually.of_forall fun k ↦ Filter.Eventually.of_forall fun t ↦ ?_)
    hf.norm
    (Filter.Eventually.of_forall fun t ↦ ?_)
  · have hphase_cont_k : Continuous fun t : K ↦
        e (∑ j : Fin n, u k j * momentCurve n t j) := by
      refine he.1.comp (continuous_finsetSum Finset.univ fun j _ ↦ ?_)
      exact continuous_const.mul (continuous_pow ((j : ℕ) + 1))
    exact (hf.bdd_mul hphase_cont_k.aestronglyMeasurable
      (Filter.Eventually.of_forall fun t ↦ by rw [he.2.1])).aestronglyMeasurable
  · simp [he.2.1]
  · have hlim : Filter.Tendsto (fun k ↦ e (∑ j : Fin n, u k j * momentCurve n t j))
        Filter.atTop (𝓝 (e (∑ j : Fin n, y j * momentCurve n t j))) :=
      (he.1.comp (continuous_finsetSum Finset.univ fun j _ ↦
        (continuous_apply j).mul continuous_const)).continuousAt.tendsto.comp huy
    exact hlim.mul tendsto_const_nhds

private lemma norm_extensionOp_le [MeasurableSpace K] [BorelSpace K]
    {e : AddChar K ℂ} (he : IsSmoothUnitaryAddChar e) (n : ℕ) {f : K → ℂ}
    (hf : IntegrableOn f (𝒪[K] : Set K) (localAddHaar K)) (x : Fin n → K) :
    ‖extensionOp e n f x‖ ≤ ∫ t in (𝒪[K] : Set K), ‖f t‖ ∂(localAddHaar K) := by
  rw [extensionOp]
  refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on ?_ hf.norm
    Valuation.isOpen_integer.measurableSet fun t _ ↦ by simp [he.2.1])
  have hphase_cont : Continuous fun t : K ↦ e (∑ j : Fin n, x j * momentCurve n t j) := by
    refine he.1.comp (continuous_finsetSum Finset.univ fun j _ ↦ ?_)
    exact continuous_const.mul (continuous_pow ((j : ℕ) + 1))
  exact (hf.bdd_mul hphase_cont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t ↦ by rw [he.2.1])).norm

end ExtensionOperator

/-! ### 2. Character orthogonality on `B(0, q_K^{α n}) ⊆ K^n` -/

section CharacterOrthogonality

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

private lemma addChar_map_sum {A M ι : Type*} [AddCommMonoid A] [CommMonoid M]
    (ψ : AddChar A M) (s : Finset ι) (f : ι → A) :
    ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    simp [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

/-- One-dimensional character orthogonality on `valuationBall K (-M)`: for an additive character `e`
trivial on `𝒪[K]` and nontrivial on `valuationBall K (-1)`,
`∫ y in valuationBall K (-M), e(y * w) dμ(y)` vanishes unless `w ∈ valuationBall K M`. -/
theorem integral_valuationBall_neg_addChar_mul [MeasurableSpace K] [BorelSpace K]
    {e : AddChar K ℂ} (htriv : ∀ t ∈ (𝒪[K] : Set K), e t = 1)
    (hnontriv : ∃ t₀ ∈ valuationBall K (-1), e t₀ ≠ 1) (M : ℤ) (w : K)
    [Decidable (w ∈ valuationBall K M)] :
    ∫ y in valuationBall K (-M), e (y * w) ∂(localAddHaar K) =
      if w ∈ valuationBall K M then
        ((localAddHaar K).real (valuationBall K (-M)) : ℂ)
      else 0 := by
  have hO0 : (𝒪[K] : Set K) = valuationBall K 0 := valuationBall_zero.symm
  split_ifs with hw
  · have hcongr :
        Set.EqOn (fun y : K ↦ e (y * w)) (fun _ ↦ (1 : ℂ)) (valuationBall K (-M)) := by
      intro y hy
      have hyw : y * w ∈ valuationBall K (-M + M) := mul_mem_valuationBall hy hw
      rw [neg_add_cancel, ← hO0] at hyw
      exact htriv (y * w) hyw
    rw [setIntegral_congr_fun
      (isOpen_valuationBall_of_isNonarchimedeanLocalField (K := K) (-M)).measurableSet hcongr,
      setIntegral_const, Complex.real_smul, mul_one]
  · have hw0 : w ≠ 0 := fun h0 ↦ hw (h0 ▸ zero_mem_valuationBall M)
    set k : ℤ := (normalizedValuation K (Units.mk0 w hw0)).toAdd
    have hk_lt : k < M := by
      by_contra hge
      push Not at hge
      refine hw (Or.inr ?_)
      have hc := normalizedValuationWithZero_coe (Units.mk0 w hw0)
      rw [Units.val_mk0] at hc
      rw [hc, ← ofAdd_toAdd (normalizedValuation K (Units.mk0 w hw0)),
        ← WithZero.exp_eq_coe_ofAdd]
      exact WithZero.exp_le_exp.mpr hge
    obtain ⟨t₀, ht₀_mem, ht₀_ne⟩ := hnontriv
    set u : K := t₀ * ((Units.mk0 w hw0)⁻¹ : Kˣ)
    have hinv_mem : (((Units.mk0 w hw0)⁻¹ : Kˣ) : K) ∈ valuationBall K (-k) := by
      rw [mem_valuationBall_iff]
      right
      rw [normalizedValuationWithZero_coe, map_inv, ← ofAdd_toAdd (normalizedValuation K _),
        ← ofAdd_neg, ← WithZero.exp_eq_coe_ofAdd]
    have hu_mem : u ∈ valuationBall K (-M) := by
      have h1 := mul_mem_valuationBall ht₀_mem hinv_mem
      have hle : -M ≤ (-1) + (-k) := by omega
      exact h1.imp id (WithZero.exp_le_exp.mpr hle).trans
    set I : ℂ := ∫ y in valuationBall K (-M), e (y * w) ∂(localAddHaar K)
    have hshift : e (u * w) * I = I := by
      dsimp only [I]
      rw [← integral_const_mul]
      simp_rw [show ∀ y : K, e (u * w) * e (y * w) = e ((y + u) * w) from fun y ↦ by
        rw [add_mul, add_comm (y * w), AddChar.map_add_eq_mul]]
      have hB_meas : MeasurableSet (valuationBall K (-M)) :=
        (isOpen_valuationBall_of_isNonarchimedeanLocalField (K := K) (-M)).measurableSet
      rw [← integral_indicator hB_meas, ← integral_indicator hB_meas]
      have hind_shift (y : K) :
          (valuationBall K (-M)).indicator (fun z ↦ e ((z + u) * w)) y =
            (valuationBall K (-M)).indicator (fun z ↦ e (z * w)) (y + u) := by
        have hmem_iff : y ∈ valuationBall K (-M) ↔ y + u ∈ valuationBall K (-M) := by
          change y ∈ valuationBallAddSubgroup K (-M) ↔ y + u ∈ valuationBallAddSubgroup K (-M)
          have hu_sub : u ∈ valuationBallAddSubgroup K (-M) := hu_mem
          exact ⟨fun hy ↦ (valuationBallAddSubgroup K (-M)).add_mem hy hu_sub,
            fun hyu ↦ by simpa using (valuationBallAddSubgroup K (-M)).sub_mem hyu hu_sub⟩
        by_cases hy : y ∈ valuationBall K (-M) <;> simp [hy, hmem_iff.mp, mt hmem_iff.mpr]
      simp_rw [hind_shift]
      exact integral_add_right_eq_self ((valuationBall K (-M)).indicator fun z ↦ e (z * w)) u
    have huw_eq : e (u * w) = e t₀ := by
      congr 1
      dsimp only [u]
      rw [mul_assoc]
      change t₀ * (((Units.mk0 w hw0)⁻¹ : Kˣ) * (Units.mk0 w hw0 : Kˣ) : K) = t₀
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]
    rw [huw_eq] at hshift
    exact (mul_eq_zero.mp (show (e t₀ - 1) * I = 0 by linear_combination hshift)).resolve_left
      (sub_ne_zero.mpr ht₀_ne)

/-- `n`-dimensional character orthogonality on `localLatticeBox K n (-M)`: the integral of
`y ↦ e(∑_{j=1}^n y_j u_j)` over `localLatticeBox K n (-M)` vanishes whenever
`u ∉ localLatticeBox K n M`. -/
theorem integral_localLatticeBox_neg_addChar_dot [MeasurableSpace K] [BorelSpace K]
    {e : AddChar K ℂ} (htriv : ∀ t ∈ (𝒪[K] : Set K), e t = 1)
    (hnontriv : ∃ t₀ ∈ valuationBall K (-1), e t₀ ≠ 1) (n : ℕ) (M : ℤ) (u : Fin n → K)
    (hu : u ∉ (localLatticeBox K n M : Set (Fin n → K))) :
    ∫ y in (localLatticeBox K n (-M) : Set (Fin n → K)),
      e (∑ j : Fin n, y j * u j) ∂(Measure.pi fun _ : Fin n ↦ localAddHaar K) = 0 := by
  classical
  have hbox_eq : (localLatticeBox K n (-M) : Set (Fin n → K)) =
      (Set.univ : Set (Fin n)).pi fun _ ↦ valuationBall K (-M) := by
    ext y
    simp [mem_localLatticeBox_iff]
  rw [hbox_eq, Measure.restrict_pi_pi]
  simp_rw [show ∀ y : Fin n → K, e (∑ j : Fin n, y j * u j) = ∏ j : Fin n, e (y j * u j) from
    fun y ↦ addChar_map_sum e Finset.univ (fun j ↦ y j * u j)]
  have hfin_ball : (localAddHaar K) (valuationBall K (-M)) < ⊤ := by
    rw [localAddHaar_valuationBall]
    exact ENNReal.zpow_lt_top (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
      (ENNReal.natCast_ne_top _) _
  have : Fact ((localAddHaar K) (valuationBall K (-M)) < ⊤) := ⟨hfin_ball⟩
  rw [integral_fintype_prod_eq_prod (fun _ (yj : K) ↦ e (yj * u _))]
  rw [SetLike.mem_coe, mem_localLatticeBox_iff, not_forall] at hu
  obtain ⟨j₀, hj₀⟩ := hu
  refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
  rw [integral_valuationBall_neg_addChar_mul htriv hnontriv M (u j₀),
    ite_eq_right_iff.mpr fun h ↦ False.elim (hj₀ h)]

end CharacterOrthogonality

/-! ### 3. Córdoba–Fefferman orthogonality and Theorem 1.2 -/

section SquareFunctionTheorem

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- **Córdoba–Fefferman off-diagonal orthogonality (Section 4)**: if `residueChar K > n ≥ 2`,
`m ≤ n`, and `I, J : Fin m → BallIndex K α` are not permutations of one another, then for all
`s_k ∈ I_k` and `t_k ∈ J_k`, the oscillatory phase integral over `B(0, q_K^{α n}) ⊆ K^n`
vanishes. -/
theorem cordoba_fefferman_orthogonality [MeasurableSpace K] [BorelSpace K]
    {n m α : ℕ} (hn2 : 2 ≤ n) (hn_char : n < residueChar K) (hmn : m ≤ n)
    {e : AddChar K ℂ} (he : IsSmoothUnitaryAddChar e)
    (htriv : ∀ t ∈ (𝒪[K] : Set K), e t = 1)
    (hnontriv : ∃ t₀ ∈ valuationBall K (-1), e t₀ ≠ 1)
    {I J : Fin m → BallIndex K α} (hnot_perm : ¬ ∃ τ : Equiv.Perm (Fin m), J = I ∘ τ)
    {s t : Fin m → K} (hs : ∀ k : Fin m, s k ∈ ballPiece K α (I k))
    (ht : ∀ k : Fin m, t k ∈ ballPiece K α (J k)) :
    ∫ y in (localLatticeBox K n (-((α * n : ℕ) : ℤ)) : Set (Fin n → K)),
      (∏ k : Fin m, e (∑ j : Fin n, y j * momentCurve n (s k) j)) *
        star (∏ k : Fin m, e (∑ j : Fin n, y j * momentCurve n (t k) j))
      ∂(Measure.pi fun _ : Fin n ↦ localAddHaar K) = 0 := by
  by_contra hne
  let u : Fin n → K := fun j ↦
    (∑ k : Fin m, s k ^ ((j : ℕ) + 1)) - (∑ k : Fin m, t k ^ ((j : ℕ) + 1))
  have hphase_eq : ∀ y : Fin n → K,
      (∏ k : Fin m, e (∑ j : Fin n, y j * momentCurve n (s k) j)) *
        star (∏ k : Fin m, e (∑ j : Fin n, y j * momentCurve n (t k) j)) =
          e (∑ j : Fin n, y j * u j) := by
    intro y
    rw [← addChar_map_sum e Finset.univ, ← addChar_map_sum e Finset.univ, ← he.apply_neg,
      ← AddChar.map_add_eq_mul]
    congr 1
    simp only [u, momentCurve, Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun k j ↦ y j * s k ^ ((j : ℕ) + 1))]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun k j ↦ y j * t k ^ ((j : ℕ) + 1))]
    ring
  simp_rw [hphase_eq] at hne
  have hu_mem : u ∈ (localLatticeBox K n ((α * n : ℕ) : ℤ) : Set (Fin n → K)) := by
    by_contra hu_not
    exact hne (integral_localLatticeBox_neg_addChar_dot htriv hnontriv n
      ((α * n : ℕ) : ℤ) u hu_not)
  -- Pad `s` and `t` with `n - m` zeros to apply Proposition 1.3 (`main_proposition`).
  let s' : Fin n → K := fun i ↦ if hi : (i : ℕ) < m then s ⟨i, hi⟩ else 0
  let t' : Fin n → K := fun i ↦ if hi : (i : ℕ) < m then t ⟨i, hi⟩ else 0
  have hs'_int : ∀ i : Fin n, s' i ∈ 𝒪[K] := fun i ↦ by
    dsimp only [s']
    split_ifs with hi
    · exact ballPiece_subset_integer α (I ⟨i, hi⟩) (hs ⟨i, hi⟩)
    · exact 𝒪[K].zero_mem
  have ht'_int : ∀ i : Fin n, t' i ∈ 𝒪[K] := fun i ↦ by
    dsimp only [t']
    split_ifs with hi
    · exact ballPiece_subset_integer α (J ⟨i, hi⟩) (ht ⟨i, hi⟩)
    · exact 𝒪[K].zero_mem
  have hsum_pad : ∀ (w : Fin m → K) (j : Fin n),
      (∑ i : Fin n, (if hi : (i : ℕ) < m then w ⟨i, hi⟩ else 0) ^ ((j : ℕ) + 1)) =
        ∑ k : Fin m, w k ^ ((j : ℕ) + 1) := by
    intro w j
    have hsplit :
        (∑ i : Fin n, (if hi : (i : ℕ) < m then w ⟨i, hi⟩ else 0) ^ ((j : ℕ) + 1)) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < m),
            (if hi : (i : ℕ) < m then w ⟨i, hi⟩ else 0) ^ ((j : ℕ) + 1) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ (i : ℕ) < m)]
      have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ (i : ℕ) < m),
          (if hi : (i : ℕ) < m then w ⟨i, hi⟩ else 0) ^ ((j : ℕ) + 1) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          simp [(Finset.mem_filter.mp hi).2, zero_pow (Nat.succ_ne_zero (j : ℕ))]
      rw [h0, add_zero]
    rw [hsplit]
    symm
    refine Finset.sum_bij (fun (k : Fin m) _ ↦ (⟨k, lt_of_lt_of_le k.2 hmn⟩ : Fin n))
      (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩)
      (fun k₁ _ k₂ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun i hi ↦ ⟨⟨i, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun k _ ↦ by dsimp only; rw [dite_eq_left k.2])
  have hpsum : ∀ j : Fin n,
      (normalizedAbsoluteValue K
        ((∑ i : Fin n, s' i ^ ((j : ℕ) + 1)) - (∑ i : Fin n, t' i ^ ((j : ℕ) + 1))) : ℝ) ≤
          (Nat.card 𝓀[K] : ℝ) ^ (-(n * α : ℤ)) := by
    intro j
    rw [hsum_pad s j, hsum_pad t j]
    have huj := mem_localLatticeBox_iff.mp hu_mem j
    have h1 := mem_valuationBall_iff_normalizedAbsoluteValue_le.mp huj
    have h1' : (normalizedAbsoluteValue K (u j) : ℝ) ≤
        (Nat.card 𝓀[K] : ℝ) ^ (-((α * n : ℕ) : ℤ)) := by
      simpa only [NNRat.cast_zpow, NNRat.cast_natCast] using NNRat.cast_le (K := ℝ).mpr h1
    refine h1'.trans_eq ?_
    congr 1
    push_cast
    ring
  obtain ⟨σ, hσ⟩ := main_proposition hn2 hn_char α hs'_int ht'_int hpsum
  -- Match balls `I k` and `J ℓ` using `σ` and the zero ball `I₀ = mk 0`.
  let I₀ : BallIndex K α := QuotientAddGroup.mk 0
  have hball_eq_of_le : ∀ {a b : K} {Ia Ib : BallIndex K α},
      a ∈ ballPiece K α Ia → b ∈ ballPiece K α Ib →
      (normalizedAbsoluteValue K (a - b) : ℝ) ≤ (Nat.card 𝓀[K] : ℝ) ^ (-(α : ℤ)) →
      Ia = Ib := by
    intro a b Ia Ib ha hb hle
    obtain ⟨haO, rfl⟩ := ha
    obtain ⟨hbO, rfl⟩ := hb
    rw [QuotientAddGroup.eq]
    have hmem : a - b ∈ valuationBall K (α : ℤ) :=
      mem_valuationBall_iff_normalizedAbsoluteValue_le.mpr
        (NNRat.cast_le (K := ℝ).mp (by simpa only [NNRat.cast_zpow, NNRat.cast_natCast] using hle))
    have hmem' : -a + b ∈ valuationBall K (α : ℤ) := by
      simpa [sub_eq_add_neg, add_comm] using (valuationBallAddSubgroup K (α : ℤ)).neg_mem hmem
    exact hmem'
  have h0_piece : (0 : K) ∈ ballPiece K α I₀ := ⟨𝒪[K].zero_mem, rfl⟩
  let emb : Fin m ↪ Fin n :=
    ⟨fun k ↦ ⟨k, lt_of_lt_of_le k.2 hmn⟩, fun k₁ k₂ h ↦ Fin.ext (Fin.mk.inj h)⟩
  have hnon0_maps : ∀ k : Fin m, I k ≠ I₀ →
      ∃ (hσk : (σ (emb k) : ℕ) < m), J ⟨σ (emb k), hσk⟩ = I k := by
    intro k hkI
    have hstep := hσ (emb k)
    have hs_eq : s' (emb k) = s k := by
      change (if hi : (k : ℕ) < m then s ⟨k, hi⟩ else 0) = s k
      exact dite_eq_left k.2
    rw [hs_eq] at hstep
    by_cases hlt : (σ (emb k) : ℕ) < m
    · refine ⟨hlt, ?_⟩
      have ht_eq : t' (σ (emb k)) = t ⟨σ (emb k), hlt⟩ := dite_eq_left hlt
      rw [ht_eq] at hstep
      exact (hball_eq_of_le (hs k) (ht ⟨σ (emb k), hlt⟩) hstep).symm
    · have ht_eq : t' (σ (emb k)) = 0 := dite_eq_right hlt
      rw [ht_eq] at hstep
      exact False.elim (hkI (hball_eq_of_le (hs k) h0_piece (by simpa only [sub_zero] using hstep)))
  have hnon0_maps_inv : ∀ ℓ : Fin m, J ℓ ≠ I₀ →
      ∃ (hσℓ : (σ.symm (emb ℓ) : ℕ) < m), I ⟨σ.symm (emb ℓ), hσℓ⟩ = J ℓ := by
    intro ℓ hℓJ
    have hstep := hσ (σ.symm (emb ℓ))
    rw [Equiv.apply_symm_apply] at hstep
    have ht_eq : t' (emb ℓ) = t ℓ := by
      change (if hi : (ℓ : ℕ) < m then t ⟨ℓ, hi⟩ else 0) = t ℓ
      exact dite_eq_left ℓ.2
    rw [ht_eq] at hstep
    by_cases hlt : (σ.symm (emb ℓ) : ℕ) < m
    · refine ⟨hlt, ?_⟩
      have hs_eq : s' (σ.symm (emb ℓ)) = s ⟨σ.symm (emb ℓ), hlt⟩ := dite_eq_left hlt
      rw [hs_eq] at hstep
      exact hball_eq_of_le (hs ⟨σ.symm (emb ℓ), hlt⟩) (ht ℓ) hstep
    · have hs_eq : s' (σ.symm (emb ℓ)) = 0 := dite_eq_right hlt
      rw [hs_eq, zero_sub] at hstep
      have ht_neg : -t ℓ ∈ valuationBall K (α : ℤ) :=
        mem_valuationBall_iff_normalizedAbsoluteValue_le.mpr
          (NNRat.cast_le (K := ℝ).mp
            (by simpa only [NNRat.cast_zpow, NNRat.cast_natCast] using hstep))
      have ht_pos : t ℓ ∈ valuationBall K (α : ℤ) := by
        simpa using neg_mem_valuationBall ht_neg
      have hstep' :
          (normalizedAbsoluteValue K (t ℓ - 0) : ℝ) ≤ (Nat.card 𝓀[K] : ℝ) ^ (-(α : ℤ)) := by
        rw [sub_zero]
        simpa only [NNRat.cast_zpow, NNRat.cast_natCast] using
          NNRat.cast_le (K := ℝ).mpr (mem_valuationBall_iff_normalizedAbsoluteValue_le.mp ht_pos)
      exact False.elim (hℓJ (hball_eq_of_le (ht ℓ) h0_piece hstep'))
  -- Build a bijection `τ : Equiv.Perm (Fin m)` with `J (τ k) = I k` for all `k : Fin m`.
  classical
  let SX : Finset (Fin m) := Finset.univ.filter fun k ↦ I k ≠ I₀
  let SY : Finset (Fin m) := Finset.univ.filter fun ℓ ↦ J ℓ ≠ I₀
  have hcard_S : SX.card = SY.card := by
    refine Finset.card_bij
      (fun k hk ↦ (⟨σ (emb k), (hnon0_maps k (Finset.mem_filter.mp hk).2).1⟩ : Fin m))
      (fun k hk ↦ ?_)
      (fun k₁ _ k₂ _ h ↦ ?_)
      (fun ℓ hℓ ↦ ?_)
    · rw [Finset.mem_filter] at hk ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [(hnon0_maps k hk.2).2]
      exact hk.2
    · have h1 : σ (emb k₁) = σ (emb k₂) := Fin.ext (Fin.mk.inj h)
      exact emb.injective (σ.injective h1)
    · rw [Finset.mem_filter] at hℓ
      obtain ⟨hlt, heqI⟩ := hnon0_maps_inv ℓ hℓ.2
      refine ⟨⟨σ.symm (emb ℓ), hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heqI ▸ hℓ.2⟩, ?_⟩
      have heq : emb ⟨(σ.symm (emb ℓ) : ℕ), hlt⟩ = σ.symm (emb ℓ) := Fin.ext rfl
      ext
      simp only [heq, Equiv.apply_symm_apply]
      rfl
  have hcard_compl : (Finset.univ \ SX).card = (Finset.univ \ SY).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ SX),
      Finset.card_sdiff_of_subset (Finset.subset_univ SY), hcard_S]
  let e_compl : {k : Fin m // k ∈ Finset.univ \ SX} ≃ {ℓ : Fin m // ℓ ∈ Finset.univ \ SY} :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_coe, hcard_compl])
  let τ_fun : Fin m → Fin m := fun k ↦
    if hk : k ∈ SX then ⟨σ (emb k), (hnon0_maps k (Finset.mem_filter.mp hk).2).1⟩
    else (e_compl ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hk⟩⟩).1
  have hcompl_eq : ∀ (k : Fin m) (hk : k ∉ SX),
      J (e_compl ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hk⟩⟩).1 = I₀ := by
    intro k hk
    have hℓ_not : (e_compl ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hk⟩⟩).1 ∉ SY :=
      (Finset.mem_sdiff.mp (e_compl ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hk⟩⟩).2).2
    by_contra hneJ
    exact hℓ_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hneJ⟩)
  have hτ_spec : ∀ k : Fin m, J (τ_fun k) = I k := fun k ↦ by
    dsimp only [τ_fun]
    split_ifs with hk
    · exact (hnon0_maps k (Finset.mem_filter.mp hk).2).2
    · have hk0 : I k = I₀ := by
        by_contra hneI
        exact hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hneI⟩)
      rw [hcompl_eq k hk, hk0]
  have hτ_inj : Function.Injective τ_fun := by
    intro k₁ k₂ hfeq
    dsimp only [τ_fun] at hfeq
    split_ifs at hfeq with hk₁ hk₂ hk₂
    · exact emb.injective (σ.injective (Fin.ext (Fin.mk.inj hfeq)))
    · exfalso
      have h1 := (hnon0_maps k₁ (Finset.mem_filter.mp hk₁).2).2
      have h2 := hcompl_eq k₂ hk₂
      rw [← hfeq] at h2
      exact (Finset.mem_filter.mp hk₁).2 (h1.symm.trans h2)
    · exfalso
      have h2 := (hnon0_maps k₂ (Finset.mem_filter.mp hk₂).2).2
      have h1 := hcompl_eq k₁ hk₁
      rw [hfeq] at h1
      exact (Finset.mem_filter.mp hk₂).2 (h2.symm.trans h1)
    · have hsub : (⟨k₁, Finset.mem_sdiff.mpr ⟨Finset.mem_univ k₁, hk₁⟩⟩ :
          {k : Fin m // k ∈ Finset.univ \ SX}) =
          ⟨k₂, Finset.mem_sdiff.mpr ⟨Finset.mem_univ k₂, hk₂⟩⟩ :=
        e_compl.injective (Subtype.ext hfeq)
      exact congrArg Subtype.val hsub
  let τ : Equiv.Perm (Fin m) :=
    Equiv.ofBijective τ_fun ((Fintype.bijective_iff_injective_and_card τ_fun).mpr ⟨hτ_inj, rfl⟩)
  refine hnot_perm ⟨τ.symm, ?_⟩
  ext k
  exact ((hτ_spec (τ.symm k)).symm.trans (congrArg J (Equiv.apply_symm_apply τ k))).symm

/-- **Theorem 1.2 (`\label{thm: sf}`)**: let `(K, |·|_K)` be a nonarchimedean local field with
`residueChar K > n ≥ 2`, `1 ≤ m ≤ n`, `α : ℕ`, and `e : AddChar K ℂ` a smooth unitary additive
character trivial on `𝒪[K]` and nontrivial on `π_K⁻¹ 𝒪[K]`. Then for every `f : K → ℂ` integrable
on `𝒪[K]` and every `x₀ : Fin n → K`,
`‖Ef‖_{L^{2m}(B(x₀, q_K^{α n}))} ≤`
`(m!)^{1 / (2m)} ‖(∑ |E_I f|^2)^{1/2}‖_{L^{2m}(B(x₀, q_K^{α n}))}`.
-/
theorem square_function_estimate [MeasurableSpace K] [BorelSpace K]
    {n m α : ℕ} (hn2 : 2 ≤ n) (hn_char : n < residueChar K) (hm1 : 1 ≤ m) (hmn : m ≤ n)
    {e : AddChar K ℂ} (he : IsSmoothUnitaryAddChar e)
    (htriv : ∀ t ∈ (𝒪[K] : Set K), e t = 1)
    (hnontriv : ∃ t₀ ∈ valuationBall K (-1), e t₀ ≠ 1)
    {f : K → ℂ} (hf : IntegrableOn f (𝒪[K] : Set K) (localAddHaar K)) (x₀ : Fin n → K) :
    let _ : Fintype (BallIndex K α) := Fintype.ofFinite (BallIndex K α)
    let μn : Measure (Fin n → K) := Measure.pi fun _ : Fin n ↦ localAddHaar K
    let B : Set (Fin n → K) := x₀ +ᵥ (localLatticeBox K n (-((α * n : ℕ) : ℤ)) : Set (Fin n → K))
    (∫ x in B, ‖extensionOp e n f x‖ ^ (2 * m) ∂μn) ^ ((2 * m : ℝ)⁻¹) ≤
      (m.factorial : ℝ) ^ ((2 * m : ℝ)⁻¹) *
        (∫ x in B,
          ((∑ I : BallIndex K α, ‖extensionOpBall e n α I f x‖ ^ 2) ^ ((2 : ℝ)⁻¹)) ^ (2 * m)
            ∂μn) ^ ((2 * m : ℝ)⁻¹) := by
  intro _ μn B
  classical
  -- Reduce to `x₀ = 0` by modulating `f` by the phase `t ↦ e(∑ j, x₀ j * t^{j+1})`.
  let g : K → ℂ := fun t ↦ e (∑ j : Fin n, x₀ j * momentCurve n t j) * f t
  have hphase_cont : Continuous fun t : K ↦ e (∑ j : Fin n, x₀ j * momentCurve n t j) := by
    refine he.1.comp (continuous_finsetSum Finset.univ fun j _ ↦ ?_)
    exact continuous_const.mul (continuous_pow ((j : ℕ) + 1))
  have hg_int : IntegrableOn g (𝒪[K] : Set K) (localAddHaar K) :=
    hf.bdd_mul hphase_cont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun t ↦ by rw [he.2.1])
  have hex_shift : ∀ y : Fin n → K, extensionOp e n f (x₀ + y) = extensionOp e n g y := by
    intro y
    rw [extensionOp, extensionOp]
    refine setIntegral_congr_fun Valuation.isOpen_integer.measurableSet ?_
    intro t _
    dsimp only [g]
    have hlin : (∑ j : Fin n, (x₀ + y) j * momentCurve n t j) =
        (∑ j : Fin n, y j * momentCurve n t j) + (∑ j : Fin n, x₀ j * momentCurve n t j) := by
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      ring
    rw [hlin, AddChar.map_add_eq_mul, mul_assoc]
  have hexBall_shift : ∀ (I : BallIndex K α) (y : Fin n → K),
      extensionOpBall e n α I f (x₀ + y) = extensionOpBall e n α I g y := by
    intro I y
    rw [extensionOpBall, extensionOpBall, extensionOp, extensionOp]
    refine setIntegral_congr_fun Valuation.isOpen_integer.measurableSet ?_
    intro t _
    by_cases ht : t ∈ ballPiece K α I
    · simp only [Set.indicator_of_mem ht, g]
      have hlin : (∑ j : Fin n, (x₀ + y) j * momentCurve n t j) =
          (∑ j : Fin n, y j * momentCurve n t j) + (∑ j : Fin n, x₀ j * momentCurve n t j) := by
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
        ring
      rw [hlin, AddChar.map_add_eq_mul, mul_assoc]
    · simp [ht]
  let B₀ : Set (Fin n → K) := (localLatticeBox K n (-((α * n : ℕ) : ℤ)) : Set (Fin n → K))
  have htrans_int : ∀ φ : (Fin n → K) → ℝ,
      ∫ x in B, φ x ∂μn = ∫ y in B₀, φ (x₀ + y) ∂μn := by
    intro φ
    have hB₀_meas : MeasurableSet B₀ :=
      (isOpen_localLatticeBox (F := K) n (-((α * n : ℕ) : ℤ))).measurableSet
    rw [← integral_indicator (hB₀_meas.const_vadd x₀), ← integral_indicator hB₀_meas]
    have hind : ∀ y : Fin n → K, B.indicator φ (x₀ + y) = B₀.indicator (fun z ↦ φ (x₀ + z)) y := by
      intro y
      have hmem : x₀ + y ∈ B ↔ y ∈ B₀ := by
        simp only [B, B₀, mem_vadd_set, vadd_eq_add]
        exact ⟨fun ⟨z, hz, hxz⟩ ↦ (add_left_cancel hxz) ▸ hz, fun hy ↦ ⟨y, hy, rfl⟩⟩
      by_cases hy : y ∈ B₀
      · simp [hy, hmem.mpr hy]
      · simp [hy, mt hmem.mp hy]
    have hadd := integral_add_left_eq_self (μ := μn) (B.indicator φ) x₀
    rw [← hadd]
    simp_rw [hind]
  -- Prove the `2m`-th power bound at `x₀ = 0` for `g`.
  suffices h0_pow :
      ∫ y in B₀, ‖extensionOp e n g y‖ ^ (2 * m) ∂μn ≤
        (m.factorial : ℝ) *
          ∫ y in B₀, (∑ I : BallIndex K α, ‖extensionOpBall e n α I g y‖ ^ 2) ^ m ∂μn by
    have hLHS_trans : ∫ x in B, ‖extensionOp e n f x‖ ^ (2 * m) ∂μn =
        ∫ y in B₀, ‖extensionOp e n g y‖ ^ (2 * m) ∂μn := by
      rw [htrans_int]
      simp_rw [hex_shift]
    have hRHS_trans :
        ∫ x in B,
          ((∑ I : BallIndex K α, ‖extensionOpBall e n α I f x‖ ^ 2) ^ ((2 : ℝ)⁻¹)) ^ (2 * m)
            ∂μn =
        ∫ y in B₀, (∑ I : BallIndex K α, ‖extensionOpBall e n α I g y‖ ^ 2) ^ m ∂μn := by
      rw [htrans_int]
      refine setIntegral_congr_fun
        (isOpen_localLatticeBox (F := K) n (-((α * n : ℕ) : ℤ))).measurableSet fun y _ ↦ ?_
      simp_rw [hexBall_shift]
      have hnonneg : 0 ≤ ∑ I : BallIndex K α, ‖extensionOpBall e n α I g y‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have h2m : ((2 * m : ℕ) : ℝ) = (2 : ℝ) * (m : ℝ) := by push_cast; ring
      rw [← Real.rpow_natCast, h2m, ← Real.rpow_mul hnonneg,
        inv_mul_cancel_left₀ (by norm_num : (2 : ℝ) ≠ 0), Real.rpow_natCast]
    rw [hLHS_trans, hRHS_trans]
    have hnonneg_L : 0 ≤ ∫ y in B₀, ‖extensionOp e n g y‖ ^ (2 * m) ∂μn :=
      setIntegral_nonneg
        (isOpen_localLatticeBox (F := K) n _).measurableSet fun _ _ ↦ by positivity
    have h2m_pos : (0 : ℝ) < 2 * m := by
      have hm_pos : (1 : ℝ) ≤ m := by exact_mod_cast hm1
      linarith
    have hinv_pos : (0 : ℝ) < (2 * m : ℝ)⁻¹ := inv_pos.mpr h2m_pos
    have hrpow := Real.rpow_le_rpow hnonneg_L h0_pow hinv_pos.le
    rwa [Real.mul_rpow (Nat.cast_nonneg _)
      (setIntegral_nonneg (isOpen_localLatticeBox (F := K) n _).measurableSet fun _ _ ↦
        pow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) m)] at hrpow
  -- Expand `‖Eg(y)‖^(2m) = (Eg(y))^m * star (Eg(y))^m` as a sum over `m`-tuples `(I, J)`.
  have hB₀_fin : μn B₀ < ⊤ := (isCompact_localLatticeBox (F := K) n _).measure_lt_top
  have : Fact (μn B₀ < ⊤) := ⟨hB₀_fin⟩
  let E : BallIndex K α → (Fin n → K) → ℂ := fun I y ↦ extensionOpBall e n α I g y
  let Cg : ℝ := ∫ t in (𝒪[K] : Set K), ‖g t‖ ∂(localAddHaar K)
  have hCg_nonneg : 0 ≤ Cg :=
    setIntegral_nonneg Valuation.isOpen_integer.measurableSet fun _ _ ↦ norm_nonneg _
  have hcoeff_bound : ∀ (I : BallIndex K α) (y : Fin n → K), ‖E I y‖ ≤ Cg := by
    intro I y
    refine (norm_extensionOp_le he n (hg_int.indicator
      (isOpen_ballPiece (K := K) α I).measurableSet) y).trans ?_
    refine setIntegral_mono_on
      (hg_int.indicator (isOpen_ballPiece (K := K) α I).measurableSet).norm
      hg_int.norm Valuation.isOpen_integer.measurableSet fun t _ ↦ ?_
    by_cases ht : t ∈ ballPiece K α I <;> simp [ht]
  have hterm_cont : ∀ (I : BallIndex K α), Continuous (E I) := fun I ↦
    continuous_extensionOp he n (hg_int.indicator (isOpen_ballPiece (K := K) α I).measurableSet)
  let T : (Fin m → BallIndex K α) → (Fin m → BallIndex K α) → (Fin n → K) → ℂ :=
    fun I J y ↦ (∏ k : Fin m, E (I k) y) * star (∏ k : Fin m, E (J k) y)
  have hT_int : ∀ I J : Fin m → BallIndex K α, IntegrableOn (T I J) B₀ μn := by
    intro I J
    have hcont : Continuous (T I J) :=
      (continuous_finsetProd Finset.univ fun k _ ↦ hterm_cont (I k)).mul
        (continuous_star.comp (continuous_finsetProd Finset.univ fun k _ ↦ hterm_cont (J k)))
    refine IntegrableOn.of_bound hB₀_fin hcont.aestronglyMeasurable (Cg ^ (2 * m)) ?_
    refine Filter.Eventually.of_forall fun y ↦ ?_
    dsimp only [T]
    rw [norm_mul, norm_star, norm_prod, norm_prod]
    have hprod_le : ∀ K₀ : Fin m → BallIndex K α, (∏ k : Fin m, ‖E (K₀ k) y‖) ≤ Cg ^ m := by
      intro K₀
      calc ∏ k : Fin m, ‖E (K₀ k) y‖
          ≤ ∏ _k : Fin m, Cg := Finset.prod_le_prod₀ (fun k _ ↦ norm_nonneg _)
            fun k _ ↦ hcoeff_bound (K₀ k) y
        _ = Cg ^ m := by simp
    calc (∏ k : Fin m, ‖E (I k) y‖) * (∏ k : Fin m, ‖E (J k) y‖)
        ≤ Cg ^ m * Cg ^ m := mul_le_mul (hprod_le I) (hprod_le J)
          (Finset.prod_nonneg fun k _ ↦ norm_nonneg _) (pow_nonneg hCg_nonneg m)
      _ = Cg ^ (2 * m) := by rw [← pow_add, two_mul]
  have hpt_expand : ∀ y : Fin n → K,
      ((‖extensionOp e n g y‖ ^ (2 * m) : ℝ) : ℂ) =
        ∑ I : Fin m → BallIndex K α, ∑ J : Fin m → BallIndex K α, T I J y := by
    intro y
    have hsumE : extensionOp e n g y = ∑ I : BallIndex K α, E I y :=
      extensionOp_eq_sum_extensionOpBall he n α hg_int y
    have hmul_conj : ((‖extensionOp e n g y‖ ^ (2 * m) : ℝ) : ℂ) =
        (extensionOp e n g y) ^ m * star ((extensionOp e n g y) ^ m) := by
      have hnorm : ‖extensionOp e n g y‖ ^ (2 * m) = ‖(extensionOp e n g y) ^ m‖ ^ 2 := by
        rw [norm_pow, ← pow_mul, mul_comm m 2]
      rw [hnorm, Complex.ofReal_pow, ← Complex.mul_conj', Complex.star_def]
    rw [hmul_conj, hsumE, Fintype.sum_pow, Complex.star_def, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    simp_rw [← Complex.star_def]
    rw [Finset.mul_sum]
  have hoffdiag_zero : ∀ I J : Fin m → BallIndex K α,
      (¬ ∃ τ : Equiv.Perm (Fin m), J = I ∘ τ) → ∫ y in B₀, T I J y ∂μn = 0 := by
    intro I J hnot_perm
    let μO : Measure K := (localAddHaar K).restrict (𝒪[K] : Set K)
    have hμO_prob : IsProbabilityMeasure μO :=
      ⟨by rw [Measure.restrict_apply_univ, localAddHaar_integer]⟩
    let μm : Measure (Fin m → K) := Measure.pi fun _ : Fin m ↦ μO
    let G : (Fin m → BallIndex K α) → (Fin m → K) → ℂ :=
      fun K₀ s ↦ ∏ k : Fin m, (ballPiece K α (K₀ k)).indicator g (s k)
    let Φ : (Fin n → K) → (Fin m → K) → ℂ :=
      fun y s ↦ ∏ k : Fin m, e (∑ j : Fin n, y j * momentCurve n (s k) j)
    have hprod_eq : ∀ (K₀ : Fin m → BallIndex K α) (y : Fin n → K),
        (∏ k : Fin m, E (K₀ k) y) = ∫ s : Fin m → K, Φ y s * G K₀ s ∂μm := by
      intro K₀ y
      symm
      calc ∫ s : Fin m → K, Φ y s * G K₀ s ∂μm
          = ∫ s : Fin m → K, ∏ k : Fin m,
              (e (∑ j : Fin n, y j * momentCurve n (s k) j) *
                (ballPiece K α (K₀ k)).indicator g (s k)) ∂μm := by
            congr 1; ext s; dsimp only [Φ, G]; rw [← Finset.prod_mul_distrib]
        _ = ∏ k : Fin m, ∫ sk : K,
              e (∑ j : Fin n, y j * momentCurve n sk j) *
                (ballPiece K α (K₀ k)).indicator g sk ∂μO :=
            integral_fintype_prod_eq_prod (E := fun _ : Fin m ↦ K)
              (fun k sk ↦ e (∑ j : Fin n, y j * momentCurve n sk j) *
                (ballPiece K α (K₀ k)).indicator g sk)
        _ = ∏ k : Fin m, E (K₀ k) y := rfl
    have hT_eq : ∀ y : Fin n → K,
        T I J y = ∫ p : (Fin m → K) × (Fin m → K),
          (Φ y p.1 * star (Φ y p.2)) * (G I p.1 * star (G J p.2)) ∂(μm.prod μm) := by
      intro y
      have hconj : star (∏ k : Fin m, E (J k) y) =
          ∫ t : Fin m → K, star (Φ y t) * star (G J t) ∂μm := by
        rw [hprod_eq J y, Complex.star_def, ← integral_conj]
        congr 1; ext t; rw [← Complex.star_def, star_mul, mul_comm]
      dsimp only [T]
      rw [hprod_eq I y, hconj, ← integral_prod_mul]
      congr 1; ext p; ring
    have hΦ1_cont : Continuous fun z : (Fin n → K) × (Fin m → K) ↦ Φ z.1 z.2 := by
      refine continuous_finsetProd Finset.univ fun k _ ↦ ?_
      refine he.1.comp (continuous_finsetSum Finset.univ fun j _ ↦ ?_)
      exact (continuous_apply j |>.comp continuous_fst).mul
        (((continuous_apply k |>.comp continuous_snd).pow ((j : ℕ) + 1)))
    have hΦ_cont : Continuous fun z : (Fin n → K) × ((Fin m → K) × (Fin m → K)) ↦
        Φ z.1 z.2.1 * star (Φ z.1 z.2.2) :=
      (hΦ1_cont.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).mul
        (continuous_star.comp
          (hΦ1_cont.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))
    have hΦ_norm : ∀ z : (Fin n → K) × ((Fin m → K) × (Fin m → K)),
        ‖Φ z.1 z.2.1 * star (Φ z.1 z.2.2)‖ ≤ 1 := by
      intro z
      rw [norm_mul, norm_star, norm_prod, norm_prod]
      simp [he.2.1]
    have hG_int : ∀ K₀ : Fin m → BallIndex K α, Integrable (G K₀) μm := fun K₀ ↦
      Integrable.fintype_prod fun k ↦
        hg_int.indicator (isOpen_ballPiece (K := K) α (K₀ k)).measurableSet
    have hG_prod_int :
        Integrable (fun p : (Fin m → K) × (Fin m → K) ↦ G I p.1 * star (G J p.2))
          (μm.prod μm) :=
      (hG_int I).mul_prod (Complex.conjCLE.toContinuousLinearMap.integrable_comp (hG_int J))
    let H : (Fin n → K) → ((Fin m → K) × (Fin m → K)) → ℂ :=
      fun y p ↦ (Φ y p.1 * star (Φ y p.2)) * (G I p.1 * star (G J p.2))
    have hH_int : Integrable (Function.uncurry H) ((μn.restrict B₀).prod (μm.prod μm)) :=
      (hG_prod_int.comp_snd (μn.restrict B₀)).bdd_mul hΦ_cont.aestronglyMeasurable
        (Filter.Eventually.of_forall hΦ_norm)
    calc ∫ y in B₀, T I J y ∂μn
        = ∫ y, (∫ p, H y p ∂(μm.prod μm)) ∂(μn.restrict B₀) := by
          simp_rw [hT_eq]; rfl
      _ = ∫ p, (∫ y, H y p ∂(μn.restrict B₀)) ∂(μm.prod μm) :=
          integral_integral_swap hH_int
      _ = ∫ _p : (Fin m → K) × (Fin m → K), (0 : ℂ) ∂(μm.prod μm) := by
          congr 1; ext ⟨s, t⟩
          dsimp only [H]
          rw [integral_mul_const]
          by_cases hs : ∀ k : Fin m, s k ∈ ballPiece K α (I k)
          · by_cases ht : ∀ k : Fin m, t k ∈ ballPiece K α (J k)
            · dsimp only [B₀, Φ, μn]
              rw [cordoba_fefferman_orthogonality hn2 hn_char hmn he htriv hnontriv
                hnot_perm hs ht, zero_mul]
            · push Not at ht
              obtain ⟨k, hk⟩ := ht
              have hG0 : G J t = 0 :=
                Finset.prod_eq_zero (Finset.mem_univ k) (Set.indicator_of_notMem hk g)
              simp [hG0]
          · push Not at hs
            obtain ⟨k, hk⟩ := hs
            have hG0 : G I s = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ k) (Set.indicator_of_notMem hk g)
            simp [hG0]
      _ = 0 := integral_zero _ _
  have hdiag_eq : ∀ (I J : Fin m → BallIndex K α),
      (∃ τ : Equiv.Perm (Fin m), J = I ∘ τ) →
      ∫ y in B₀, T I J y ∂μn =
        ((∫ y in B₀, ∏ k : Fin m, ‖E (I k) y‖ ^ 2 ∂μn : ℝ) : ℂ) := by
    intro I J ⟨τ, hJ⟩
    have hT_diag : ∀ y : Fin n → K,
        T I J y = ((∏ k : Fin m, ‖E (I k) y‖ ^ 2 : ℝ) : ℂ) := by
      intro y
      have hprodJ : ∏ k : Fin m, E (J k) y = ∏ k : Fin m, E (I k) y := by
        rw [hJ]
        exact Fintype.prod_equiv τ (fun k ↦ E (I (τ k)) y) (fun k ↦ E (I k) y) (fun _ ↦ rfl)
      dsimp only [T]
      rw [hprodJ, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, norm_prod,
        Finset.prod_pow]
    simp_rw [hT_diag]
    exact integral_complex_ofReal
  let orbit : (Fin m → BallIndex K α) → Finset (Fin m → BallIndex K α) :=
    fun I ↦ Finset.univ.image fun τ : Equiv.Perm (Fin m) ↦ I ∘ τ
  have hmem_orbit : ∀ I J : Fin m → BallIndex K α,
      J ∈ orbit I ↔ ∃ τ : Equiv.Perm (Fin m), J = I ∘ τ := by
    intro I J
    dsimp only [orbit]
    rw [Finset.mem_image]
    exact ⟨fun ⟨τ, _, h⟩ ↦ ⟨τ, h.symm⟩, fun ⟨τ, h⟩ ↦ ⟨τ, Finset.mem_univ _, h.symm⟩⟩
  have hexp_C : ((∫ y in B₀, ‖extensionOp e n g y‖ ^ (2 * m) ∂μn : ℝ) : ℂ) =
      ∑ I : Fin m → BallIndex K α,
        ((orbit I).card : ℂ) * ((∫ y in B₀, ∏ k : Fin m, ‖E (I k) y‖ ^ 2 ∂μn : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    simp_rw [hpt_expand]
    rw [integral_finsetSum Finset.univ
      fun I _ ↦ integrable_finsetSum Finset.univ fun J _ ↦ hT_int I J]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun J _ ↦ hT_int I J]
    calc ∑ J : Fin m → BallIndex K α, ∫ y in B₀, T I J y ∂μn
        = ∑ J ∈ orbit I, ∫ y in B₀, T I J y ∂μn := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun J _ hJ ↦ ?_
          exact hoffdiag_zero I J (by rwa [← hmem_orbit])
      _ = ∑ _J ∈ orbit I, ((∫ y in B₀, ∏ k : Fin m, ‖E (I k) y‖ ^ 2 ∂μn : ℝ) : ℂ) := by
          refine Finset.sum_congr rfl fun J hJ ↦ hdiag_eq I J ((hmem_orbit I J).mp hJ)
      _ = ((orbit I).card : ℂ) *
            ((∫ y in B₀, ∏ k : Fin m, ‖E (I k) y‖ ^ 2 ∂μn : ℝ) : ℂ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hexp_R : ∫ y in B₀, ‖extensionOp e n g y‖ ^ (2 * m) ∂μn =
      ∑ I : Fin m → BallIndex K α,
        ((orbit I).card : ℝ) * ∫ y in B₀, ∏ k : Fin m, ‖E (I k) y‖ ^ 2 ∂μn := by
    have hre := congrArg Complex.re hexp_C
    simpa only [Complex.ofReal_re, Complex.re_sum, Complex.mul_re, Complex.natCast_re,
      Complex.natCast_im, Complex.ofReal_im, mul_zero, sub_zero] using hre
  have hnorm_sq_int : ∀ I : Fin m → BallIndex K α,
      IntegrableOn (fun y ↦ ∏ k : Fin m, ‖E (I k) y‖ ^ 2) B₀ μn := by
    intro I
    have hcont : Continuous fun y : Fin n → K ↦ ∏ k : Fin m, ‖E (I k) y‖ ^ 2 :=
      continuous_finsetProd Finset.univ fun k _ ↦ ((hterm_cont (I k)).norm).pow 2
    refine IntegrableOn.of_bound hB₀_fin hcont.aestronglyMeasurable (Cg ^ (2 * m)) ?_
    refine Filter.Eventually.of_forall fun y ↦ ?_
    have hnonneg : 0 ≤ ∏ k : Fin m, ‖E (I k) y‖ ^ 2 :=
      Finset.prod_nonneg fun k _ ↦ sq_nonneg _
    rw [Real.norm_of_nonneg hnonneg]
    calc ∏ k : Fin m, ‖E (I k) y‖ ^ 2
        ≤ ∏ _k : Fin m, Cg ^ 2 := Finset.prod_le_prod₀ (fun k _ ↦ sq_nonneg _)
          fun k _ ↦ sq_le_sq' (by linarith [norm_nonneg (E (I k) y), hcoeff_bound (I k) y])
            (hcoeff_bound (I k) y)
      _ = (Cg ^ 2) ^ m := by simp
      _ = Cg ^ (2 * m) := by rw [← pow_mul]
  rw [hexp_R]
  calc ∑ I : Fin m → BallIndex K α,
        ((orbit I).card : ℝ) * ∫ y in B₀, ∏ k : Fin m, ‖E (I k) y‖ ^ 2 ∂μn
      ≤ ∑ I : Fin m → BallIndex K α,
          (m.factorial : ℝ) * ∫ y in B₀, ∏ k : Fin m, ‖E (I k) y‖ ^ 2 ∂μn := by
        refine Finset.sum_le_sum fun I _ ↦ ?_
        have hcard : (orbit I).card ≤ m.factorial := by
          dsimp only [orbit]
          exact Finset.card_image_le.trans (by simp [Fintype.card_perm])
        have hint_nn : 0 ≤ ∫ y in B₀, ∏ k : Fin m, ‖E (I k) y‖ ^ 2 ∂μn :=
          setIntegral_nonneg (isOpen_localLatticeBox (F := K) n _).measurableSet
            fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ sq_nonneg _
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hint_nn
    _ = (m.factorial : ℝ) *
          ∑ I : Fin m → BallIndex K α, ∫ y in B₀, ∏ k : Fin m, ‖E (I k) y‖ ^ 2 ∂μn := by
        rw [Finset.mul_sum]
    _ = (m.factorial : ℝ) *
          ∫ y in B₀, (∑ I : Fin m → BallIndex K α, ∏ k : Fin m, ‖E (I k) y‖ ^ 2) ∂μn := by
        rw [integral_finsetSum Finset.univ fun I _ ↦ hnorm_sq_int I]
    _ = (m.factorial : ℝ) *
          ∫ y in B₀, (∑ I : BallIndex K α, ‖E I y‖ ^ 2) ^ m ∂μn := by
        congr 2; ext y; exact (Fintype.sum_pow (fun I : BallIndex K α ↦ ‖E I y‖ ^ 2) m).symm

end SquareFunctionTheorem

/-! ### 4. Explicit `ℚ_[3]` witness (non-vacuity) -/

section PadicWitness

private def unitAddCircleChar : AddChar UnitAddCircle ℂ :=
  let φ : ℝ →+ Additive ℂ :=
    { toFun := fun r ↦ Additive.ofMul (Complex.exp (↑(2 * Real.pi * r) * Complex.I))
      map_zero' := by simp
      map_add' := fun a b ↦ by
        rw [← ofMul_mul, ← Complex.exp_add]
        congr 2
        simp only [mul_add, Complex.ofReal_add, Complex.ofReal_mul]
        ring }
  have hker : AddSubgroup.zmultiples (1 : ℝ) ≤ φ.ker := by
    intro x hx
    rw [AddSubgroup.mem_zmultiples_iff] at hx
    obtain ⟨n, rfl⟩ := hx
    rw [AddMonoidHom.mem_ker]
    change Additive.ofMul (Complex.exp (↑(2 * Real.pi * (n • (1 : ℝ))) * Complex.I)) = 0
    rw [zsmul_eq_mul, mul_one,
      show (↑(2 * Real.pi * (n : ℝ)) * Complex.I : ℂ) = ↑n * (2 * ↑Real.pi * Complex.I) by
        simp only [Complex.ofReal_mul, Complex.ofReal_intCast, Complex.ofReal_ofNat]; ring,
      Complex.exp_int_mul_two_pi_mul_I]
    rfl
  AddChar.toAddMonoidHomEquiv.symm
    (QuotientAddGroup.lift (AddSubgroup.zmultiples (1 : ℝ)) φ hker)

private lemma unitAddCircleChar_apply_coe (r : ℝ) :
    unitAddCircleChar (r : UnitAddCircle) = Complex.exp (↑(2 * Real.pi * r) * Complex.I) := by
  dsimp only [unitAddCircleChar]
  rw [AddChar.toAddMonoidHomEquiv_symm_apply, QuotientAddGroup.lift_mk']
  rfl

private lemma norm_unitAddCircleChar (z : UnitAddCircle) : ‖unitAddCircleChar z‖ = 1 := by
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective z
  rw [unitAddCircleChar_apply_coe, Complex.norm_exp]
  simp

private lemma unitAddCircleChar_eq_one_iff (z : UnitAddCircle) :
    unitAddCircleChar z = 1 ↔ z = 0 := by
  refine ⟨fun hz ↦ ?_, fun hz ↦ hz ▸ AddChar.map_zero_eq_one _⟩
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective z
  rw [unitAddCircleChar_apply_coe, Complex.exp_eq_one_iff] at hz
  obtain ⟨n, hn⟩ := hz
  rw [show (↑n * (2 * ↑Real.pi * Complex.I) : ℂ) =
      ↑((n : ℝ) * (2 * Real.pi)) * Complex.I by
    simp only [Complex.ofReal_mul, Complex.ofReal_intCast, Complex.ofReal_ofNat]; ring] at hn
  have him := congrArg Complex.im hn
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_one, mul_zero, add_zero] at him
  have hr : r = n := mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero) (by linarith)
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
  exact ⟨n, by simp [hr]⟩

/-- Existence of a smooth unitary additive character `e : AddChar ℚ_[p] ℂ` trivial on
`𝒪[ℚ_[p]]` and nontrivial on `valuationBall ℚ_[p] (-1)` for every prime `p`. -/
theorem exists_smoothUnitaryAddChar_padic (p : ℕ) [Fact p.Prime] :
    ∃ e : AddChar ℚ_[p] ℂ,
      IsSmoothUnitaryAddChar e ∧
      (∀ t ∈ (𝒪[ℚ_[p]] : Set ℚ_[p]), e t = 1) ∧
      (∃ t₀ ∈ valuationBall ℚ_[p] (-1), e t₀ ≠ 1) := by
  have hp_prime : p.Prime := Fact.out
  have : NeZero p := ⟨hp_prime.ne_zero⟩
  have : Fact (1 < p) := ⟨hp_prime.one_lt⟩
  let H₁ : AddSubgroup ℚ_[p] := valuationBallAddSubgroup ℚ_[p] (-1)
  have hmul_mem : ∀ x ∈ H₁, (p : ℚ_[p]) * x ∈ 𝒪[ℚ_[p]] := by
    intro x hx
    have h1 : normalizedAbsoluteValue ℚ_[p] x ≤
        (Nat.card 𝓀[ℚ_[p]] : ℚ≥0) ^ (-(-1 : ℤ)) :=
      mem_valuationBall_iff_normalizedAbsoluteValue_le.mp hx
    rw [_root_.Padic.natCard_residueField, neg_neg, zpow_one] at h1
    have hx_norm : ‖x‖ ≤ (p : ℝ) := by
      have h1' : (((normalizedAbsoluteValue ℚ_[p] x : ℚ≥0) : ℝ≥0) : ℝ) ≤ (p : ℝ) := by
        exact_mod_cast h1
      rwa [_root_.Padic.normalizedAbsoluteValue_eq_nnnorm p x, coe_nnNorm] at h1'
    rw [_root_.Padic.integerRing_eq_subring, PadicInt.mem_subring_iff, norm_mul,
      _root_.Padic.norm_p]
    have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
    calc (p : ℝ)⁻¹ * ‖x‖ ≤ (p : ℝ)⁻¹ * (p : ℝ) := by gcongr
      _ = 1 := inv_mul_cancel₀ hp0
  let mulP : H₁ →+ 𝒪[ℚ_[p]] :=
    { toFun := fun x ↦ ⟨(p : ℚ_[p]) * x.1, hmul_mem x.1 x.2⟩
      map_zero' := Subtype.ext (by simp)
      map_add' := fun x y ↦ Subtype.ext (by simp [mul_add]) }
  let φ₀ : H₁ →+ UnitAddCircle :=
    ZMod.toAddCircle.comp (PadicInt.toZMod.toAddMonoidHom.comp
      ((_root_.Padic.integerRingEquiv p).toAddMonoidHom.comp mulP))
  obtain ⟨ψ_add, hψ_ext⟩ :=
    (Module.Baer.of_divisible UnitAddCircle).extension_property_addMonoidHom
      H₁.subtype H₁.subtype_injective φ₀
  let e : AddChar ℚ_[p] ℂ := unitAddCircleChar.compAddMonoidHom ψ_add
  have htriv : ∀ t ∈ (𝒪[ℚ_[p]] : Set ℚ_[p]), e t = 1 := by
    intro t ht
    have ht_val0 : t ∈ valuationBall ℚ_[p] 0 := by rwa [valuationBall_zero]
    have ht_H1 : t ∈ H₁ := ht_val0.imp id (WithZero.exp_le_exp.mpr (by omega)).trans
    have he_eq : e t = unitAddCircleChar (φ₀ ⟨t, ht_H1⟩) := by
      change unitAddCircleChar (ψ_add (H₁.subtype ⟨t, ht_H1⟩)) = _
      rw [← AddMonoidHom.comp_apply, hψ_ext]
    have hmul_eq : _root_.Padic.integerRingEquiv p (mulP ⟨t, ht_H1⟩) =
        (p : ℤ_[p]) * _root_.Padic.integerRingEquiv p ⟨t, ht⟩ := by
      apply PadicInt.coe_inj.mp
      simp only [PadicInt.coe_mul, PadicInt.coe_natCast, _root_.Padic.coe_integerRingEquiv_apply]
      rfl
    have hzmod : PadicInt.toZMod (_root_.Padic.integerRingEquiv p (mulP ⟨t, ht_H1⟩)) = 0 := by
      rw [hmul_eq, map_mul, map_natCast, ZMod.natCast_self, zero_mul]
    rw [he_eq]
    simp [φ₀, hzmod]
  have ht₀_H1 : (p : ℚ_[p])⁻¹ ∈ valuationBall ℚ_[p] (-1) := by
    rw [mem_valuationBall_iff_normalizedAbsoluteValue_le, _root_.Padic.natCard_residueField]
    have hle : (((normalizedAbsoluteValue ℚ_[p] (p : ℚ_[p])⁻¹ : ℚ≥0) : ℝ≥0) : ℝ) ≤
        ((((p : ℚ≥0) ^ (-(-1 : ℤ)) : ℚ≥0) : ℝ≥0) : ℝ) := by
      rw [_root_.Padic.normalizedAbsoluteValue_eq_nnnorm p _, coe_nnNorm, norm_inv,
        _root_.Padic.norm_p, inv_inv]
      norm_num
    exact_mod_cast hle
  have hmul_one : _root_.Padic.integerRingEquiv p (mulP ⟨(p : ℚ_[p])⁻¹, ht₀_H1⟩) = 1 := by
    apply PadicInt.coe_inj.mp
    rw [_root_.Padic.coe_integerRingEquiv_apply, PadicInt.coe_one]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hp_prime.ne_zero)
  have hnontriv : ∃ t₀ ∈ valuationBall ℚ_[p] (-1), e t₀ ≠ 1 := by
    refine ⟨(p : ℚ_[p])⁻¹, ht₀_H1, ?_⟩
    have he_eq : e (p : ℚ_[p])⁻¹ = unitAddCircleChar (φ₀ ⟨(p : ℚ_[p])⁻¹, ht₀_H1⟩) := by
      change unitAddCircleChar (ψ_add (H₁.subtype ⟨(p : ℚ_[p])⁻¹, ht₀_H1⟩)) = _
      rw [← AddMonoidHom.comp_apply, hψ_ext]
    rw [he_eq]
    dsimp only [φ₀, AddMonoidHom.comp_apply]
    change unitAddCircleChar (ZMod.toAddCircle (PadicInt.toZMod
      (_root_.Padic.integerRingEquiv p (mulP ⟨(p : ℚ_[p])⁻¹, ht₀_H1⟩)))) ≠ 1
    rw [hmul_one, map_one, ne_eq, unitAddCircleChar_eq_one_iff, ZMod.toAddCircle_eq_zero]
    exact one_ne_zero
  have he_cont : Continuous e := by
    refine IsLocallyConstant.continuous ((IsLocallyConstant.iff_exists_open e).mpr fun x ↦ ?_)
    refine ⟨x +ᵥ (𝒪[ℚ_[p]] : Set ℚ_[p]), Valuation.isOpen_integer.vadd x, ?_, ?_⟩
    · exact ⟨0, 𝒪[ℚ_[p]].zero_mem, by simp⟩
    · intro y ⟨u, hu, hy⟩
      subst hy
      change e (x + u) = e x
      rw [AddChar.map_add_eq_mul, htriv u hu, mul_one]
  obtain ⟨t₀, ht₀_mem, ht₀⟩ := hnontriv
  exact ⟨e, ⟨he_cont, fun x ↦ norm_unitAddCircleChar _, ⟨t₀, ht₀⟩⟩, htriv,
    ⟨t₀, ht₀_mem, ht₀⟩⟩

/-- Non-vacuity witness on `ℚ_[3]` (`n = 2`, `m = 2`, `α = 1`, `x₀ = 0`): exhibits a smooth
unitary additive character `e : AddChar ℚ_[3] ℂ` trivial on `𝒪[ℚ_[3]]` and nontrivial on
`valuationBall ℚ_[3] (-1)`, together with the nonzero indicator `f = 1_{𝒪[ℚ_[3]]}`, verifying
that `Nat.card (BallIndex ℚ_[3] 1) = 3`, `square_function_estimate` holds non-vacuously, and
the `L^4` extension norm on `B(0, 3^2)` is at least `1`. -/
theorem square_function_estimate_witness_three :
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    let _ : MeasurableSpace ℚ_[3] := borel ℚ_[3]
    let _ : BorelSpace ℚ_[3] := ⟨rfl⟩
    let _ : MeasurableSpace (Fin 2 → ℚ_[3]) := MeasurableSpace.pi
    let _ : BorelSpace (Fin 2 → ℚ_[3]) := inferInstance
    ∃ (e : AddChar ℚ_[3] ℂ) (f : ℚ_[3] → ℂ),
      IsSmoothUnitaryAddChar e ∧
      (∀ t ∈ (𝒪[ℚ_[3]] : Set ℚ_[3]), e t = 1) ∧
      (∃ t₀ ∈ valuationBall ℚ_[3] (-1), e t₀ ≠ 1) ∧
      f 0 ≠ 0 ∧
      Nat.card (BallIndex ℚ_[3] 1) = 3 ∧
      let _ : Fintype (BallIndex ℚ_[3] 1) := Fintype.ofFinite (BallIndex ℚ_[3] 1)
      let μ2 : Measure (Fin 2 → ℚ_[3]) := Measure.pi fun _ : Fin 2 ↦ localAddHaar ℚ_[3]
      let B : Set (Fin 2 → ℚ_[3]) :=
        (0 : Fin 2 → ℚ_[3]) +ᵥ (localLatticeBox ℚ_[3] 2 (-((1 * 2 : ℕ) : ℤ)) :
          Set (Fin 2 → ℚ_[3]))
      1 ≤ (∫ x in B, ‖extensionOp e 2 f x‖ ^ (2 * 2) ∂μ2) ^ ((2 * 2 : ℝ)⁻¹) ∧
        (∫ x in B, ‖extensionOp e 2 f x‖ ^ (2 * 2) ∂μ2) ^ ((2 * 2 : ℝ)⁻¹) ≤
          ((2 : ℕ).factorial : ℝ) ^ ((2 * 2 : ℝ)⁻¹) *
            (∫ x in B,
              ((∑ I : BallIndex ℚ_[3] 1, ‖extensionOpBall e 2 1 I f x‖ ^ 2) ^ ((2 : ℝ)⁻¹)) ^
                (2 * 2) ∂μ2) ^ ((2 * 2 : ℝ)⁻¹) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let _ : MeasurableSpace ℚ_[3] := borel ℚ_[3]
  have _ : BorelSpace ℚ_[3] := ⟨rfl⟩
  let _ : MeasurableSpace (Fin 2 → ℚ_[3]) := MeasurableSpace.pi
  have _ : BorelSpace (Fin 2 → ℚ_[3]) := inferInstance
  obtain ⟨e, he, htriv, hnontriv⟩ := exists_smoothUnitaryAddChar_padic 3
  let f : ℚ_[3] → ℂ := (𝒪[ℚ_[3]] : Set ℚ_[3]).indicator fun _ ↦ 1
  have hf_int : IntegrableOn f (𝒪[ℚ_[3]] : Set ℚ_[3]) (localAddHaar ℚ_[3]) := by
    have h1 : IntegrableOn (fun _ : ℚ_[3] ↦ (1 : ℂ)) (𝒪[ℚ_[3]] : Set ℚ_[3]) (localAddHaar ℚ_[3]) :=
      integrableOn_const (by rw [localAddHaar_integer]; exact ENNReal.one_ne_top)
    refine h1.congr_fun (fun t ht ↦ ?_) Valuation.isOpen_integer.measurableSet
    simp [f, ht]
  have hf0 : f 0 ≠ 0 := by simp [f, 𝒪[ℚ_[3]].zero_mem]
  have hcard : Nat.card (BallIndex ℚ_[3] 1) = 3 := by
    rw [card_ballIndex, _root_.Padic.natCard_residueField, pow_one]
  have hp_res : residueChar ℚ_[3] = 3 := by
    have h1 := natCard_residueField_eq_pow_absoluteInertiaDegree ℚ_[3]
    rw [_root_.Padic.natCard_residueField 3] at h1
    have hdvd : (residueChar ℚ_[3]) ∣ 3 := by
      conv_rhs => rw [h1]
      exact dvd_pow_self _ (absoluteInertiaDegree_pos ℚ_[3]).ne'
    exact (Nat.prime_three.eq_one_or_self_of_dvd _ hdvd).resolve_left
      (prime_residueChar ℚ_[3]).ne_one
  have hsf := square_function_estimate (K := ℚ_[3]) (n := 2) (m := 2) (α := 1)
    (by decide) (by omega) (by decide) (by decide) he htriv hnontriv hf_int 0
  let μ2 : Measure (Fin 2 → ℚ_[3]) := Measure.pi fun _ : Fin 2 ↦ localAddHaar ℚ_[3]
  let B : Set (Fin 2 → ℚ_[3]) :=
    (0 : Fin 2 → ℚ_[3]) +ᵥ (localLatticeBox ℚ_[3] 2 (-((1 * 2 : ℕ) : ℤ)) :
      Set (Fin 2 → ℚ_[3]))
  have hlower : 1 ≤ (∫ x in B, ‖extensionOp e 2 f x‖ ^ (2 * 2) ∂μ2) ^ ((2 * 2 : ℝ)⁻¹) := by
    let B₀0 : Set (Fin 2 → ℚ_[3]) := (localLatticeBox ℚ_[3] 2 0 : Set (Fin 2 → ℚ_[3]))
    have hB00_sub : B₀0 ⊆ B := by
      intro x hx
      exact ⟨x, localLatticeBox_antitone 2 (by decide : (-((1 * 2 : ℕ) : ℤ)) ≤ 0) hx, by simp⟩
    have hex_one : ∀ x ∈ B₀0, extensionOp e 2 f x = 1 := by
      intro x hx
      have hbox : ∀ j : Fin 2, x j ∈ 𝒪[ℚ_[3]] := fun j ↦ by
        have hv := mem_localLatticeBox_iff.mp hx j
        rwa [valuationBall_zero] at hv
      have hcongr : Set.EqOn (fun t ↦ e (∑ j : Fin 2, x j * momentCurve 2 t j) * f t)
          (fun _ ↦ (1 : ℂ)) (𝒪[ℚ_[3]] : Set ℚ_[3]) := by
        intro t ht
        have harg : ∑ j : Fin 2, x j * momentCurve 2 t j ∈ 𝒪[ℚ_[3]] :=
          𝒪[ℚ_[3]].sum_mem fun j _ ↦ 𝒪[ℚ_[3]].mul_mem (hbox j)
            (𝒪[ℚ_[3]].pow_mem ht ((j : ℕ) + 1))
        simp only [f, Set.indicator_of_mem ht, mul_one]
        exact htriv _ harg
      rw [extensionOp, setIntegral_congr_fun Valuation.isOpen_integer.measurableSet hcongr,
        setIntegral_const, Measure.real, localAddHaar_integer, ENNReal.toReal_one, one_smul]
    have hμB₀0 : μ2 B₀0 = 1 := by
      have hpi : B₀0 = (Set.univ : Set (Fin 2)).pi fun _ ↦ (𝒪[ℚ_[3]] : Set ℚ_[3]) := by
        ext x
        simp [B₀0, mem_localLatticeBox_iff, valuationBall_zero]
      rw [hpi, Measure.pi_pi]
      simp [localAddHaar_integer]
    have hB_fin : μ2 B < ⊤ := by
      have hB_eq : B = (localLatticeBox ℚ_[3] 2 (-((1 * 2 : ℕ) : ℤ)) : Set (Fin 2 → ℚ_[3])) := by
        simp [B]
      rw [hB_eq]
      exact (isCompact_localLatticeBox (F := ℚ_[3]) 2 _).measure_lt_top
    have hint_B : IntegrableOn (fun x ↦ ‖extensionOp e 2 f x‖ ^ (2 * 2)) B μ2 := by
      have hcont : Continuous fun x ↦ ‖extensionOp e 2 f x‖ ^ (2 * 2) :=
        ((continuous_extensionOp he 2 hf_int).norm).pow (2 * 2)
      refine IntegrableOn.of_bound hB_fin hcont.aestronglyMeasurable 1 ?_
      refine Filter.Eventually.of_forall fun x ↦ ?_
      have h1 : ‖extensionOp e 2 f x‖ ≤ 1 := by
        refine (norm_extensionOp_le he 2 hf_int x).trans ?_
        have hcongr : Set.EqOn (fun t ↦ ‖f t‖) (fun _ ↦ (1 : ℝ)) (𝒪[ℚ_[3]] : Set ℚ_[3]) := by
          intro t ht; simp [f, ht]
        rw [setIntegral_congr_fun Valuation.isOpen_integer.measurableSet hcongr,
          setIntegral_const, Measure.real, localAddHaar_integer, ENNReal.toReal_one, smul_eq_mul,
          mul_one]
      rw [Real.norm_of_nonneg (by positivity)]
      calc ‖extensionOp e 2 f x‖ ^ (2 * 2) ≤ (1 : ℝ) ^ (2 * 2) :=
            pow_le_pow_left₀ (norm_nonneg _) h1 _
        _ = 1 := one_pow _
    have hpow_ge : 1 ≤ ∫ x in B, ‖extensionOp e 2 f x‖ ^ (2 * 2) ∂μ2 := by
      have h_eq1 : ∫ x in B₀0, ‖extensionOp e 2 f x‖ ^ (2 * 2) ∂μ2 = 1 := by
        have hcongr : Set.EqOn (fun x ↦ ‖extensionOp e 2 f x‖ ^ (2 * 2)) (fun _ ↦ (1 : ℝ)) B₀0 :=
          fun x hx ↦ by dsimp only; rw [hex_one x hx, norm_one, one_pow]
        rw [setIntegral_congr_fun (isOpen_localLatticeBox (F := ℚ_[3]) 2 0).measurableSet hcongr,
          setIntegral_const, Measure.real, hμB₀0, ENNReal.toReal_one, smul_eq_mul, mul_one]
      rw [← h_eq1]
      exact setIntegral_mono_set hint_B (Filter.Eventually.of_forall fun _ ↦ by positivity)
        (Filter.Eventually.of_forall fun _ hx ↦ hB00_sub hx)
    calc (1 : ℝ) = (1 : ℝ) ^ ((2 * 2 : ℝ)⁻¹) := (Real.one_rpow _).symm
      _ ≤ (∫ x in B, ‖extensionOp e 2 f x‖ ^ (2 * 2) ∂μ2) ^ ((2 * 2 : ℝ)⁻¹) :=
          Real.rpow_le_rpow zero_le_one hpow_ge (by norm_num)
  exact ⟨e, f, he, htriv, hnontriv, hf0, hcard, hlower, hsf⟩

end PadicWitness

end

end Papers.arxiv_2203_13644
