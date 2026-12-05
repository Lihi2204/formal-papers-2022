module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bibhash Mondal, Ripan Saha, "Cohomology of
   modified Rota-Baxter Leibniz algebra of weight $\lambda$", arXiv:2211.07944,
   https://arxiv.org/abs/2211.07944. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_07944.Deformation

import TauCeti.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.Module

/-!
# Trivial Deformations and Cohomological Rigidity

This module formalizes Definition 5.6 and Theorem 5.7 (`\label{sec5}`, lines 456–474) of Bibhash
Mondal and Ripan Saha, *"Cohomology of modified Rota-Baxter Leibniz algebra of weight $\lambda$"*
(`arXiv:2211.07944`): the trivial one-parameter formal deformation `(μ_0, T_0) = ([·, ·], T)`,
the rigidity predicate `IsMRBRigid`, and the cohomological rigidity criterion showing that
`H^2_{mRBLA}(𝔤, 𝔤) = 0` implies every one-parameter formal deformation is formally isomorphic to
the trivial deformation.

## Main declarations

- `Papers.arxiv_2211_07944.trivialBracketSeries`, `Papers.arxiv_2211_07944.trivialOpSeries`,
  `Papers.arxiv_2211_07944.mrBFormalDeformation_trivial`: the trivial formal deformation.
- `Papers.arxiv_2211_07944.IsMRBRigid`: rigidity predicate (Definition 5.6).
- `Papers.arxiv_2211_07944.isMRBRigid_of_subsingleton_mrbCohomology`: cohomological rigidity
  theorem (Theorem 5.7).

## Source correspondence

- `main.tex`, Section 5 (`\label{sec5}`, lines 456–474):
  - Definition 5.6 (lines 456–459): `trivialBracketSeries`, `trivialOpSeries`,
    `mrBFormalDeformation_trivial`, `IsMRBRigid`.
  - Theorem 5.7 (lines 461–474): `isMRBRigid_of_subsingleton_mrbCohomology`.
-/

@[expose] public section

namespace Papers.arxiv_2211_07944

open scoped PowerSeries

universe u v

noncomputable section

/-! ### Definition 5.6 and Theorem 5.7: Trivial Deformation and Cohomological Rigidity -/

section Rigidity

/-- The trivial formal bracket series `μ_0 = [·, ·]`, `μ_n = 0` for `n ≥ 1`. -/
def trivialBracketSeries (K : Type u) (𝔤 : Type v)
    [CommRing K] [LeftLeibnizRing 𝔤] [LeftLeibnizAlgebra K 𝔤] :
    ℕ → (𝔤 →ₗ[K] 𝔤 →ₗ[K] 𝔤)
  | 0 => LeftLeibnizAlgebra.bracketBil K 𝔤
  | _ + 1 => 0

variable {K : Type u} {𝔤 : Type v} [CommRing K] [LeftLeibnizRing 𝔤] [LeftLeibnizAlgebra K 𝔤]

/-- The trivial formal operator series `T_0 = T`, `T_n = 0` for `n ≥ 1`. -/
def trivialOpSeries (T : 𝔤 →ₗ[K] 𝔤) : ℕ → (𝔤 →ₗ[K] 𝔤)
  | 0 => T
  | _ + 1 => 0

/-- The trivial pair `(trivialBracketSeries K 𝔤, trivialOpSeries T)` is a one-parameter formal
deformation whenever `T` is a modified Rota–Baxter operator of weight `lam`. -/
theorem mrBFormalDeformation_trivial (lam : K) (T : 𝔤 →ₗ[K] 𝔤) [hT : IsModifiedRotaBaxterOp lam T] :
    MRBFormalDeformation lam T (trivialBracketSeries K 𝔤) (trivialOpSeries T) := by
  rw [mrBFormalDeformation_iff_coeff]
  refine ⟨fun _ _ ↦ rfl, rfl, fun n a b c ↦ ?_, fun n a b ↦ ?_⟩
  · cases n with
    | zero =>
      simp only [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_one,
        Nat.sub_zero, trivialBracketSeries, LeftLeibnizAlgebra.bracketBil_apply]
      rw [LeftLeibnizRing.leibniz_lie]
    | succ m =>
      have hzero : ∀ (f : ℕ → ℕ → 𝔤) (hf : ∀ i j, i + j = m + 1 → f i j = 0),
          ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal (m + 1), f ij.1 ij.2 = 0 :=
        fun f hf ↦ Finset.sum_eq_zero fun ij hij ↦
          hf ij.1 ij.2 (Finset.HasAntidiagonal.mem_antidiagonal.mp hij)
      rw [hzero (fun i j ↦ trivialBracketSeries K 𝔤 i a
            (trivialBracketSeries K 𝔤 j b c))
          (fun i j hij ↦ by
            cases i with
            | zero =>
              cases j with
              | zero => omega
              | succ j => simp only [trivialBracketSeries, LinearMap.zero_apply, map_zero]
            | succ i => simp only [trivialBracketSeries, LinearMap.zero_apply]),
        hzero (fun i j ↦ trivialBracketSeries K 𝔤 i
            (trivialBracketSeries K 𝔤 j a b) c)
          (fun i j hij ↦ by
            cases i with
            | zero =>
              cases j with
              | zero => omega
              | succ j => simp only [trivialBracketSeries, LinearMap.zero_apply, map_zero]
            | succ i => simp only [trivialBracketSeries, LinearMap.zero_apply]),
        hzero (fun i j ↦ trivialBracketSeries K 𝔤 i b
            (trivialBracketSeries K 𝔤 j a c))
          (fun i j hij ↦ by
            cases i with
            | zero =>
              cases j with
              | zero => omega
              | succ j => simp only [trivialBracketSeries, LinearMap.zero_apply, map_zero]
            | succ i => simp only [trivialBracketSeries, LinearMap.zero_apply]),
        add_zero]
  · cases n with
    | zero =>
      simp only [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_one,
        Nat.sub_zero, trivialBracketSeries, trivialOpSeries, LeftLeibnizAlgebra.bracketBil_apply]
      rw [hT.map_lie_mrb, add_comm ⁅a, T b⁆ ⁅T a, b⁆, map_add]
    | succ m =>
      have hzero3 : ∀ (f : ℕ → ℕ → ℕ → 𝔤)
          (hf : ∀ i j k, i + j + k = m + 1 → f i j k = 0),
          ∑ ijk ∈ Finset.HasAntidiagonal.antidiagonal (m + 1),
            ∑ jk ∈ Finset.HasAntidiagonal.antidiagonal ijk.2, f ijk.1 jk.1 jk.2 = 0 :=
        fun f hf ↦ Finset.sum_eq_zero fun ijk hijk ↦ Finset.sum_eq_zero fun jk hjk ↦ by
          have h1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hijk
          have h2 := Finset.HasAntidiagonal.mem_antidiagonal.mp hjk
          exact hf ijk.1 jk.1 jk.2 (by omega)
      rw [hzero3 (fun i j k ↦ trivialBracketSeries K 𝔤 i
          (trivialOpSeries T j a) (trivialOpSeries T k b))
          (fun i j k hsum ↦ by
            cases i with
            | zero =>
              cases j with
              | zero =>
                cases k with
                | zero => omega
                | succ k => simp only [trivialOpSeries, LinearMap.zero_apply, map_zero]
              | succ j => simp only [trivialOpSeries, LinearMap.zero_apply, map_zero]
            | succ i => simp only [trivialBracketSeries, LinearMap.zero_apply]),
        hzero3 (fun i j k ↦ trivialOpSeries T i
          (trivialBracketSeries K 𝔤 j (trivialOpSeries T k a) b))
          (fun i j k hsum ↦ by
            cases i with
            | zero =>
              cases j with
              | zero =>
                cases k with
                | zero => omega
                | succ k =>
                  simp only [trivialOpSeries, trivialBracketSeries, LinearMap.zero_apply, map_zero]
              | succ j => simp only [trivialBracketSeries, LinearMap.zero_apply, map_zero]
            | succ i => simp only [trivialOpSeries, LinearMap.zero_apply]),
        hzero3 (fun i j k ↦ trivialOpSeries T i
          (trivialBracketSeries K 𝔤 j a (trivialOpSeries T k b)))
          (fun i j k hsum ↦ by
            cases i with
            | zero =>
              cases j with
              | zero =>
                cases k with
                | zero => omega
                | succ k =>
                  simp only [trivialOpSeries, trivialBracketSeries, LinearMap.zero_apply, map_zero]
              | succ j => simp only [trivialBracketSeries, LinearMap.zero_apply, map_zero]
            | succ i => simp only [trivialOpSeries, LinearMap.zero_apply])]
      simp only [trivialBracketSeries, LinearMap.zero_apply, smul_zero, add_zero]

/-- Definition 5.6: a modified Rota–Baxter Leibniz algebra `(𝔤, [·, ·], T)` of weight `lam` is
rigid if every formal deformation is formally isomorphic to the trivial deformation. -/
def IsMRBRigid (lam : K) (T : 𝔤 →ₗ[K] 𝔤) : Prop :=
  ∀ (μ : ℕ → (𝔤 →ₗ[K] 𝔤 →ₗ[K] 𝔤)) (T_ser : ℕ → (𝔤 →ₗ[K] 𝔤)),
    MRBFormalDeformation lam T μ T_ser →
      ∃ ψ : ℕ → (𝔤 →ₗ[K] 𝔤),
        MRBFormalIso lam T μ T_ser (trivialBracketSeries K 𝔤) (trivialOpSeries T) ψ

/-! #### Constructive induction helpers for Theorem 5.7 -/

private def idSeries : ℕ → (𝔤 →ₗ[K] 𝔤)
  | 0 => LinearMap.id
  | _ + 1 => 0

private def seriesComp (φ ψ : ℕ → (𝔤 →ₗ[K] 𝔤)) : ℕ → (𝔤 →ₗ[K] 𝔤) :=
  fun n ↦ ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, φ ij.1 ∘ₗ ψ ij.2

private lemma seriesLinearMap_idSeries :
    FormalSeriesModule.seriesLinearMap (idSeries (K := K) (𝔤 := 𝔤)) = LinearMap.id := by
  refine LinearMap.ext fun x ↦ FormalSeriesModule.ext fun n ↦ ?_
  rw [FormalSeriesModule.coeff_seriesLinearMap,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ idSeries i (x.coeff j)) n,
    Finset.sum_eq_single 0]
  · simp only [idSeries, LinearMap.id_apply, Nat.sub_zero]
  · intro k _ hk
    cases k with
    | zero => exact (hk rfl).elim
    | succ m => simp only [idSeries, LinearMap.zero_apply]
  · simp

private lemma seriesLinearMap_comp (φ ψ : ℕ → (𝔤 →ₗ[K] 𝔤)) :
    (FormalSeriesModule.seriesLinearMap φ).comp (FormalSeriesModule.seriesLinearMap ψ) =
      FormalSeriesModule.seriesLinearMap (seriesComp φ ψ) := by
  refine LinearMap.ext fun x ↦ FormalSeriesModule.ext fun n ↦ ?_
  simp only [LinearMap.comp_apply, FormalSeriesModule.coeff_seriesLinearMap, seriesComp,
    LinearMap.sum_apply, map_sum]
  exact (Finset.Nat.sum_antidiagonal_sum_antidiagonal_fst n
    (fun i j k ↦ φ i (ψ j (x.coeff k)))).symm

private lemma seriesComp_eq_of_eq_id_lt (φ ψ : ℕ → (𝔤 →ₗ[K] 𝔤))
    (h0 : ψ 0 = LinearMap.id) {m : ℕ} (hvan : ∀ i, 1 ≤ i → i < m → ψ i = 0)
    {n : ℕ} (hn : n < m) :
    seriesComp φ ψ n = φ n := by
  rw [seriesComp, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ φ i ∘ₗ ψ j) n,
    Finset.sum_eq_single n]
  · simp only [Nat.sub_self, h0, LinearMap.comp_id]
  · intro k hk hkn
    have hsub1 : 1 ≤ n - k := by rw [Finset.mem_range_succ_iff] at hk; omega
    have hsub2 : n - k < m := by omega
    rw [hvan (n - k) hsub1 hsub2, LinearMap.comp_zero]
  · intro hn'; exact (hn' (Finset.mem_range.mpr (by omega))).elim

private lemma formalIso_refl (lam : K) (T : 𝔤 →ₗ[K] 𝔤)
    (μ : ℕ → (𝔤 →ₗ[K] 𝔤 →ₗ[K] 𝔤)) (T_ser : ℕ → (𝔤 →ₗ[K] 𝔤)) :
    MRBFormalIso lam T μ T_ser μ T_ser idSeries where
  zero_id := rfl
  map_bracket_series x y := by simp only [seriesLinearMap_idSeries, LinearMap.id_apply]
  map_op_series := by simp only [seriesLinearMap_idSeries, LinearMap.id_comp, LinearMap.comp_id]

private lemma formalIso_trans {lam : K} {T : 𝔤 →ₗ[K] 𝔤}
    {μ₁ μ₂ μ₃ : ℕ → (𝔤 →ₗ[K] 𝔤 →ₗ[K] 𝔤)}
    {T₁ T₂ T₃ : ℕ → (𝔤 →ₗ[K] 𝔤)}
    {φ ψ : ℕ → (𝔤 →ₗ[K] 𝔤)}
    (h12 : MRBFormalIso lam T μ₁ T₁ μ₂ T₂ φ)
    (h23 : MRBFormalIso lam T μ₂ T₂ μ₃ T₃ ψ) :
    MRBFormalIso lam T μ₁ T₁ μ₃ T₃ (seriesComp φ ψ) where
  zero_id := by
    rw [seriesComp, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ φ i ∘ₗ ψ j) 0,
      Finset.sum_range_one]
    simp only [Nat.sub_zero, h12.zero_id, h23.zero_id, LinearMap.id_comp]
  map_bracket_series x y := by
    simp only [← seriesLinearMap_comp, LinearMap.comp_apply, h23.map_bracket_series,
      h12.map_bracket_series]
  map_op_series := by
    rw [← seriesLinearMap_comp, LinearMap.comp_assoc, h23.map_op_series, ← LinearMap.comp_assoc,
      h12.map_op_series, LinearMap.comp_assoc]

private def subMonomialSeries (m : ℕ) (f : 𝔤 →ₗ[K] 𝔤) : ℕ → (𝔤 →ₗ[K] 𝔤) :=
  fun n ↦ if n = 0 then LinearMap.id else if n = m then -f else 0

private def geomMonomialSeries (m : ℕ) (f : 𝔤 →ₗ[K] 𝔤) : ℕ → (𝔤 →ₗ[K] 𝔤) :=
  fun n ↦ if m ∣ n then f ^ (n / m) else 0

private lemma subMonomialSeries_zero (m : ℕ) (f : 𝔤 →ₗ[K] 𝔤) :
    subMonomialSeries m f 0 = LinearMap.id := rfl

private lemma geomMonomialSeries_zero (m : ℕ) (f : 𝔤 →ₗ[K] 𝔤) :
    geomMonomialSeries m f 0 = LinearMap.id := by
  simp only [geomMonomialSeries, dvd_zero, ↓reduceIte, Nat.zero_div, pow_zero, Module.End.one_eq_id]

private lemma seriesComp_sub_geom {m : ℕ} (hm : 1 ≤ m) (f : 𝔤 →ₗ[K] 𝔤) :
    seriesComp (subMonomialSeries m f) (geomMonomialSeries m f) = idSeries := by
  ext n a
  cases n with
  | zero =>
    simp only [seriesComp, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_one,
      Nat.sub_zero, LinearMap.comp_apply, subMonomialSeries_zero,
      geomMonomialSeries_zero, LinearMap.id_apply, idSeries]
  | succ k =>
    rw [seriesComp, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ subMonomialSeries m f i ∘ₗ geomMonomialSeries m f j) (k + 1)]
    by_cases hlt : k + 1 < m
    · rw [Finset.sum_eq_single 0]
      · simp only [subMonomialSeries, ↓reduceIte, Nat.sub_zero, LinearMap.id_comp,
          geomMonomialSeries, idSeries, LinearMap.zero_apply,
          Nat.not_dvd_of_pos_of_lt (Nat.succ_pos k) hlt]
      · intro i hi hi0
        have him : i ≠ m := by rw [Finset.mem_range_succ_iff] at hi; omega
        simp only [subMonomialSeries, hi0, him, ↓reduceIte, LinearMap.zero_comp]
      · simp
    · have hle : m ≤ k + 1 := Nat.not_lt.mp hlt
      have hm0 : m ≠ 0 := by omega
      rw [Finset.sum_eq_add 0 m hm0.symm
        (fun i _ hi0m ↦ by simp only [subMonomialSeries, hi0m.1, hi0m.2, ↓reduceIte,
          LinearMap.zero_comp])
        (fun h0 ↦ (h0 (Finset.mem_range.mpr (by omega))).elim)
        (fun hm' ↦ (hm' (Finset.mem_range.mpr (by omega))).elim)]
      set r := k + 1 - m
      have hkr : k + 1 = m + r := by omega
      simp only [subMonomialSeries, ↓reduceIte, hm0, Nat.sub_zero, LinearMap.add_apply,
        LinearMap.comp_apply, LinearMap.id_apply, LinearMap.neg_apply, geomMonomialSeries,
        idSeries, hkr, Nat.dvd_add_self_left]
      split_ifs with hdvd
      · rw [Nat.add_div_left r hm, pow_succ', mul_apply_eq_comp, add_neg_cancel,
          LinearMap.zero_apply]
      · simp only [LinearMap.zero_apply, map_zero, neg_zero, add_zero]

private lemma seriesComp_geom_sub {m : ℕ} (hm : 1 ≤ m) (f : 𝔤 →ₗ[K] 𝔤) :
    seriesComp (geomMonomialSeries m f) (subMonomialSeries m f) = idSeries := by
  ext n a
  cases n with
  | zero =>
    simp only [seriesComp, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_one,
      Nat.sub_zero, LinearMap.comp_apply, subMonomialSeries_zero,
      geomMonomialSeries_zero, LinearMap.id_apply, idSeries]
  | succ k =>
    rw [seriesComp, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ geomMonomialSeries m f i ∘ₗ subMonomialSeries m f j) (k + 1)]
    by_cases hlt : k + 1 < m
    · rw [Finset.sum_eq_single (k + 1)]
      · simp only [Nat.sub_self, subMonomialSeries, ↓reduceIte, LinearMap.comp_id,
          geomMonomialSeries, idSeries, LinearMap.zero_apply,
          Nat.not_dvd_of_pos_of_lt (Nat.succ_pos k) hlt]
      · intro i hi hik
        have hsub0 : k + 1 - i ≠ 0 := by rw [Finset.mem_range_succ_iff] at hi; omega
        have hsubm : k + 1 - i ≠ m := by omega
        simp only [subMonomialSeries, hsub0, hsubm, ↓reduceIte, LinearMap.comp_zero]
      · intro hk'; exact (hk' (Finset.mem_range.mpr (by omega))).elim
    · have hle : m ≤ k + 1 := Nat.not_lt.mp hlt
      have hm0 : m ≠ 0 := by omega
      set r := k + 1 - m
      have hkr : k + 1 = m + r := by omega
      have hrk : r ≠ k + 1 := by omega
      rw [Finset.sum_eq_add r (k + 1) hrk
        (fun i hi hirk ↦ by
          have hsub0 : k + 1 - i ≠ 0 := by rw [Finset.mem_range_succ_iff] at hi; omega
          have hsubm : k + 1 - i ≠ m := by omega
          simp only [subMonomialSeries, hsub0, hsubm, ↓reduceIte, LinearMap.comp_zero])
        (fun hr' ↦ (hr' (Finset.mem_range.mpr (by omega))).elim)
        (fun hk' ↦ (hk' (Finset.mem_range.mpr (by omega))).elim)]
      simp only [Nat.sub_self, subMonomialSeries, hm0, ↓reduceIte, LinearMap.add_apply,
        LinearMap.comp_apply, LinearMap.id_apply, geomMonomialSeries,
        idSeries, hkr, Nat.add_sub_cancel, Nat.dvd_add_self_left]
      split_ifs with hdvd
      · rw [Nat.add_div_left r hm, pow_succ, mul_apply_eq_comp, LinearMap.neg_apply, map_neg,
          neg_add_cancel, LinearMap.zero_apply]
      · simp only [LinearMap.zero_apply, add_zero]

private def conjBracketSeries (η θ : ℕ → (𝔤 →ₗ[K] 𝔤))
    (μ : ℕ → (𝔤 →ₗ[K] 𝔤 →ₗ[K] 𝔤)) (n : ℕ) : 𝔤 →ₗ[K] 𝔤 →ₗ[K] 𝔤 :=
  ∑ ijk ∈ Finset.HasAntidiagonal.antidiagonal n,
    ∑ jk ∈ Finset.HasAntidiagonal.antidiagonal ijk.2,
      ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal jk.2,
        LinearMap.mk₂ K
          (fun a b ↦ η ijk.1 (μ jk.1 (θ kl.1 a) (θ kl.2 b)))
          (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply])
          (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply])
          (fun _ _ _ ↦ by simp only [map_add])
          (fun _ _ _ ↦ by simp only [map_smul])

private def conjOpSeries (η θ : ℕ → (𝔤 →ₗ[K] 𝔤)) (T_ser : ℕ → (𝔤 →ₗ[K] 𝔤)) :
    ℕ → (𝔤 →ₗ[K] 𝔤) :=
  seriesComp η (seriesComp T_ser θ)

private lemma formalBracket_conjBracketSeries (η θ : ℕ → (𝔤 →ₗ[K] 𝔤))
    (μ : ℕ → (𝔤 →ₗ[K] 𝔤 →ₗ[K] 𝔤)) (x y : FormalSeriesModule K 𝔤) :
    FormalSeriesModule.formalBracket (conjBracketSeries η θ μ) x y =
      FormalSeriesModule.seriesLinearMap η
        (FormalSeriesModule.formalBracket μ
          (FormalSeriesModule.seriesLinearMap θ x)
          (FormalSeriesModule.seriesLinearMap θ y)) := by
  let L₂ : FormalSeriesModule K 𝔤 →ₗ[K⟦X⟧] FormalSeriesModule K 𝔤 →ₗ[K⟦X⟧]
      FormalSeriesModule K 𝔤 :=
    FormalSeriesModule.formalBracket (conjBracketSeries η θ μ)
  let R₂ : FormalSeriesModule K 𝔤 →ₗ[K⟦X⟧] FormalSeriesModule K 𝔤 →ₗ[K⟦X⟧]
      FormalSeriesModule K 𝔤 :=
    { toFun u :=
        (FormalSeriesModule.seriesLinearMap η).comp
          ((FormalSeriesModule.formalBracket μ (FormalSeriesModule.seriesLinearMap θ u)).comp
            (FormalSeriesModule.seriesLinearMap θ))
      map_add' u₁ u₂ := by ext v; simp only [map_add, LinearMap.add_apply, LinearMap.comp_apply]
      map_smul' r u := by ext v; simp only [map_smul, LinearMap.smul_apply, LinearMap.comp_apply,
        RingHom.id_apply] }
  have hcongrθ : ∀ {N n : ℕ} (hn : n ≤ N) (u : FormalSeriesModule K 𝔤),
      (FormalSeriesModule.seriesLinearMap θ u).coeff n =
        (FormalSeriesModule.seriesLinearMap θ (FormalSeriesModule.trunc N u)).coeff n :=
    fun hn u ↦ coeff_seriesLinearMap_congr_of_le θ hn
      (fun k hk ↦ (FormalSeriesModule.coeff_trunc_of_le hk u).symm)
  exact series_bilinear_eq_of_inl (F := L₂) (G := R₂)
    (fun a b ↦ FormalSeriesModule.ext fun n ↦ by
      dsimp only [L₂, R₂, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply]
      rw [FormalSeriesModule.coeff_formalBracket_inl, FormalSeriesModule.coeff_seriesLinearMap,
        conjBracketSeries]
      simp only [LinearMap.sum_apply, LinearMap.mk₂_apply]
      refine Finset.sum_congr rfl fun ijk _ ↦ ?_
      rw [FormalSeriesModule.coeff_formalBracket, map_sum]
      simp_rw [FormalSeriesModule.coeff_seriesLinearMap_inl, map_sum]
      exact (Finset.Nat.sum_antidiagonal_sum_antidiagonal_fst ijk.2
        (fun i j k ↦ η ijk.1 (μ i (θ j a) (θ k b)))).symm)
    (fun n u v ↦
      ⟨FormalSeriesModule.coeff_formalBracket_congr_of_le le_rfl
          (fun k hk ↦ (FormalSeriesModule.coeff_trunc_of_le hk u).symm)
          (fun k hk ↦ (FormalSeriesModule.coeff_trunc_of_le hk v).symm),
        by
          dsimp only [R₂, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply]
          exact coeff_seriesLinearMap_congr_of_le η le_rfl fun k hk ↦
            FormalSeriesModule.coeff_formalBracket_congr_of_le (N := n) hk
              (fun j hj ↦ hcongrθ hj u) (fun j hj ↦ hcongrθ hj v)⟩) x y

private lemma conj_formalIso_and_deformation {lam : K} {T : 𝔤 →ₗ[K] 𝔤}
    {μ : ℕ → (𝔤 →ₗ[K] 𝔤 →ₗ[K] 𝔤)} {T_ser : ℕ → (𝔤 →ₗ[K] 𝔤)}
    {θ η : ℕ → (𝔤 →ₗ[K] 𝔤)}
    (hdef : MRBFormalDeformation lam T μ T_ser)
    (hθ0 : θ 0 = LinearMap.id) (hη0 : η 0 = LinearMap.id)
    (hθη : seriesComp θ η = idSeries) (_hηθ : seriesComp η θ = idSeries) :
    MRBFormalIso lam T μ T_ser (conjBracketSeries η θ μ) (conjOpSeries η θ T_ser) θ ∧
      MRBFormalDeformation lam T (conjBracketSeries η θ μ) (conjOpSeries η θ T_ser) := by
  have hθ_η : ∀ z : FormalSeriesModule K 𝔤,
      FormalSeriesModule.seriesLinearMap θ (FormalSeriesModule.seriesLinearMap η z) = z := by
    intro z
    calc
      FormalSeriesModule.seriesLinearMap θ (FormalSeriesModule.seriesLinearMap η z)
        = FormalSeriesModule.seriesLinearMap (seriesComp θ η) z := by
            rw [← seriesLinearMap_comp]; rfl
      _ = z := by rw [hθη, seriesLinearMap_idSeries]; rfl
  refine ⟨?_, ?_⟩
  · refine ⟨hθ0, fun x y ↦ ?_, ?_⟩
    · rw [formalBracket_conjBracketSeries, hθ_η]
    · simp only [conjOpSeries, ← seriesLinearMap_comp, ← LinearMap.comp_assoc]
      have h1 : (FormalSeriesModule.seriesLinearMap θ).comp
          (FormalSeriesModule.seriesLinearMap η) = LinearMap.id := by
        rw [seriesLinearMap_comp, hθη, seriesLinearMap_idSeries]
      rw [h1, LinearMap.id_comp]
  · refine ⟨fun a b ↦ ?_, ?_, fun x y z ↦ ?_, fun x y ↦ ?_⟩
    · simp only [conjBracketSeries, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.sum_range_one, Nat.sub_zero, LinearMap.mk₂_apply,
        hη0, hθ0, LinearMap.id_apply, hdef.zero_bracket]
    · ext a
      simp only [conjOpSeries, seriesComp, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.sum_range_one, Nat.sub_zero, LinearMap.comp_apply,
        hη0, hθ0, LinearMap.id_apply, hdef.zero_op]
    · simp only [formalBracket_conjBracketSeries, hθ_η]
      rw [hdef.leibniz_series, map_add]
    · have hop : ∀ u : FormalSeriesModule K 𝔤,
          FormalSeriesModule.seriesLinearMap (conjOpSeries η θ T_ser) u =
            FormalSeriesModule.seriesLinearMap η
              (FormalSeriesModule.seriesLinearMap T_ser
                (FormalSeriesModule.seriesLinearMap θ u)) := by
        intro u; simp only [conjOpSeries, ← seriesLinearMap_comp, LinearMap.comp_apply]
      calc
        FormalSeriesModule.formalBracket (conjBracketSeries η θ μ)
            (FormalSeriesModule.seriesLinearMap (conjOpSeries η θ T_ser) x)
            (FormalSeriesModule.seriesLinearMap (conjOpSeries η θ T_ser) y)
          = FormalSeriesModule.seriesLinearMap η
              (FormalSeriesModule.formalBracket μ
                (FormalSeriesModule.seriesLinearMap T_ser
                  (FormalSeriesModule.seriesLinearMap θ x))
                (FormalSeriesModule.seriesLinearMap T_ser
                  (FormalSeriesModule.seriesLinearMap θ y))) := by
              rw [hop x, hop y, formalBracket_conjBracketSeries, hθ_η, hθ_η]
        _ = FormalSeriesModule.seriesLinearMap η
              (FormalSeriesModule.seriesLinearMap T_ser
                (FormalSeriesModule.formalBracket μ
                    (FormalSeriesModule.seriesLinearMap θ x)
                    (FormalSeriesModule.seriesLinearMap T_ser
                      (FormalSeriesModule.seriesLinearMap θ y)) +
                  FormalSeriesModule.formalBracket μ
                    (FormalSeriesModule.seriesLinearMap T_ser
                      (FormalSeriesModule.seriesLinearMap θ x))
                    (FormalSeriesModule.seriesLinearMap θ y)) +
                PowerSeries.C lam •
                  FormalSeriesModule.formalBracket μ
                    (FormalSeriesModule.seriesLinearMap θ x)
                    (FormalSeriesModule.seriesLinearMap θ y)) := by
              rw [hdef.mrb_series]
        _ = FormalSeriesModule.seriesLinearMap (conjOpSeries η θ T_ser)
              (FormalSeriesModule.formalBracket (conjBracketSeries η θ μ) x
                  (FormalSeriesModule.seriesLinearMap (conjOpSeries η θ T_ser) y) +
                FormalSeriesModule.formalBracket (conjBracketSeries η θ μ)
                  (FormalSeriesModule.seriesLinearMap (conjOpSeries η θ T_ser) x) y) +
              PowerSeries.C lam •
                FormalSeriesModule.formalBracket (conjBracketSeries η θ μ) x y := by
              conv_rhs => rw [hop, map_add]
              rw [map_add, map_smul, hop x, hop y, formalBracket_conjBracketSeries,
                formalBracket_conjBracketSeries, formalBracket_conjBracketSeries,
                hθ_η, hθ_η, hθ_η, hθ_η]

private lemma sum_antidiagonal_subMonomialSeries {m : ℕ} (hm : 1 ≤ m) (f : 𝔤 →ₗ[K] 𝔤)
    (g : ℕ → 𝔤) {i : ℕ} (him : i ≤ m) :
    ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal i, subMonomialSeries m f ij.1 (g ij.2) =
      g i + if i = m then -f (g 0) else 0 := by
  have h0m : (0 : ℕ) ≠ m := by omega
  by_cases him' : i = m
  · rcases him' with rfl
    simp only [↓reduceIte]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun r s ↦ subMonomialSeries i f r (g s)) i,
      Finset.sum_eq_add 0 i h0m
        (fun r _ hr0i ↦ by simp only [subMonomialSeries, hr0i.1, hr0i.2, ↓reduceIte,
          LinearMap.zero_apply])
        (fun h0 ↦ (h0 (Finset.mem_range.mpr (by omega))).elim)
        (fun hi' ↦ (hi' (Finset.mem_range.mpr (by omega))).elim),
      Nat.sub_zero, Nat.sub_self]
    simp only [subMonomialSeries, h0m.symm, ↓reduceIte, LinearMap.id_apply, LinearMap.neg_apply]
  · simp only [him', ↓reduceIte, add_zero]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun r s ↦ subMonomialSeries m f r (g s)) i,
      Finset.sum_eq_single 0]
    · simp only [subMonomialSeries, ↓reduceIte, Nat.sub_zero, LinearMap.id_apply]
    · intro r hr hr0
      have hrm : r ≠ m := by rw [Finset.mem_range_succ_iff] at hr; omega
      simp only [subMonomialSeries, hr0, hrm, ↓reduceIte, LinearMap.zero_apply]
    · intro h0; exact (h0 (Finset.mem_range.mpr (by omega))).elim

private lemma conj_vanish_le {lam : K} {T : 𝔤 →ₗ[K] 𝔤}
    {μ : ℕ → (𝔤 →ₗ[K] 𝔤 →ₗ[K] 𝔤)} {T_ser : ℕ → (𝔤 →ₗ[K] 𝔤)}
    (hdef : MRBFormalDeformation lam T μ T_ser)
    {m : ℕ} (hm : 1 ≤ m) (f : 𝔤 →ₗ[K] 𝔤)
    (hvan : ∀ i, 1 ≤ i → i < m → μ i = 0 ∧ T_ser i = 0)
    (hμm : ∀ a b : 𝔤, μ m a b = ⁅a, f b⁆ + ⁅f a, b⁆ - f ⁅a, b⁆)
    (hTm : ∀ a : 𝔤, T_ser m a = T (f a) - f (T a)) :
    let θ := subMonomialSeries m f
    let η := geomMonomialSeries m f
    let μ' := conjBracketSeries η θ μ
    let T_ser' := conjOpSeries η θ T_ser
    ∀ i, 1 ≤ i → i ≤ m → μ' i = 0 ∧ T_ser' i = 0 := by
  intro θ η μ' T_ser'
  have h0m : (0 : ℕ) ≠ m := by omega
  obtain ⟨hiso, hdef'⟩ := conj_formalIso_and_deformation hdef (subMonomialSeries_zero m f)
    (geomMonomialSeries_zero m f) (seriesComp_sub_geom hm f) (seriesComp_geom_sub hm f)
  have h0μ' : ∀ a b : 𝔤, μ' 0 a b = ⁅a, b⁆ := hdef'.zero_bracket
  have h0T' : T_ser' 0 = T := hdef'.zero_op
  obtain ⟨_, h55, h56⟩ := (mrBFormalIso_iff_coeff lam T μ T_ser μ' T_ser' θ).mp hiso
  intro i hi1 him
  refine ⟨LinearMap.ext fun a ↦ LinearMap.ext fun b ↦ ?_, LinearMap.ext fun a ↦ ?_⟩
  · have hdeg := h55 i a b
    rw [sum_antidiagonal_subMonomialSeries hm f (fun s ↦ μ' s a b) him] at hdeg
    by_cases him' : i = m
    · rcases him' with rfl
      have hrhs : ∑ ijk ∈ Finset.HasAntidiagonal.antidiagonal i,
          ∑ jk ∈ Finset.HasAntidiagonal.antidiagonal ijk.2, μ ijk.1 (θ jk.1 a) (θ jk.2 b) =
          μ i a b + μ 0 (θ i a) (θ 0 b) + μ 0 (θ 0 a) (θ i b) := by
        rw [sum_triple_antidiagonal_eq_corners (fun p q r ↦ μ p (θ q a) (θ r b)) hm]
        · simp only [θ, subMonomialSeries, ↓reduceIte, LinearMap.id_apply]
        · intro p q r hsum hn1 hn2 hn3
          by_cases hp0 : p = 0
          · by_cases hq0 : q = 0
            · have hr0 : r ≠ 0 := by omega
              have hri : r ≠ i := fun h ↦ hn3 ⟨hp0, hq0, h⟩
              simp only [θ, subMonomialSeries, hr0, hri, ↓reduceIte, LinearMap.zero_apply,
                map_zero]
            · by_cases hqi : q = i
              · exact False.elim (hn2 ⟨hp0, hqi, by omega⟩)
              · simp only [θ, subMonomialSeries, hq0, hqi, ↓reduceIte, LinearMap.zero_apply,
                  map_zero, LinearMap.zero_apply]
          · by_cases hpi : p = i
            · exact False.elim (hn1 ⟨hpi, by omega, by omega⟩)
            · rw [(hvan p (Nat.one_le_iff_ne_zero.mpr hp0) (by omega)).1]
              simp only [LinearMap.zero_apply]
      rw [hrhs] at hdeg
      simp only [↓reduceIte, h0μ', hdef.zero_bracket, θ, subMonomialSeries, h0m.symm,
        LinearMap.neg_apply, LinearMap.id_apply, hμm,
        LeftLeibnizRing.neg_lie, LeftLeibnizRing.lie_neg] at hdeg
      have h1 : μ' i a b - f ⁅a, b⁆ = -f ⁅a, b⁆ := by
        calc
          μ' i a b - f ⁅a, b⁆ = μ' i a b + -f ⁅a, b⁆ := sub_eq_add_neg _ _
          _ = (⁅a, f b⁆ + ⁅f a, b⁆ - f ⁅a, b⁆) + -⁅f a, b⁆ + -⁅a, f b⁆ := hdeg
          _ = -f ⁅a, b⁆ := by abel
      exact sub_eq_neg_self.mp h1
    · have hrhs : ∑ ijk ∈ Finset.HasAntidiagonal.antidiagonal i,
          ∑ jk ∈ Finset.HasAntidiagonal.antidiagonal ijk.2, μ ijk.1 (θ jk.1 a) (θ jk.2 b) = 0 := by
        refine Finset.sum_eq_zero fun ijk hijk ↦ Finset.sum_eq_zero fun jk hjk ↦ ?_
        have h1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hijk
        have h2 := Finset.HasAntidiagonal.mem_antidiagonal.mp hjk
        by_cases hp0 : ijk.1 = 0
        · by_cases hq0 : jk.1 = 0
          · have hr0 : jk.2 ≠ 0 := by omega
            have hrm : jk.2 ≠ m := by omega
            simp only [θ, subMonomialSeries, hr0, hrm, ↓reduceIte, LinearMap.zero_apply, map_zero]
          · have hqm : jk.1 ≠ m := by omega
            simp only [θ, subMonomialSeries, hq0, hqm, ↓reduceIte, LinearMap.zero_apply,
              map_zero, LinearMap.zero_apply]
        · rw [(hvan ijk.1 (Nat.one_le_iff_ne_zero.mpr hp0) (by omega)).1]
          simp only [LinearMap.zero_apply]
      simp only [him', ↓reduceIte, add_zero, hrhs] at hdeg
      exact hdeg
  · have hdeg := h56 i a
    rw [sum_antidiagonal_subMonomialSeries hm f (fun s ↦ T_ser' s a) him] at hdeg
    by_cases him' : i = m
    · rcases him' with rfl
      have hrhs : ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal i, T_ser ij.1 (θ ij.2 a) =
          T_ser 0 (θ i a) + T_ser i (θ 0 a) := by
        rw [sum_antidiagonal_eq_endpoints (fun r s ↦ T_ser r (θ s a)) hm]
        intro r s hrs hr0 hs0
        rw [(hvan r (Nat.one_le_iff_ne_zero.mpr hr0) (by omega)).2]
        simp only [LinearMap.zero_apply]
      rw [hrhs] at hdeg
      simp only [↓reduceIte, h0T', hdef.zero_op, θ, subMonomialSeries, h0m.symm,
        LinearMap.neg_apply, LinearMap.id_apply, map_neg, hTm] at hdeg
      have h1 : T_ser' i a - f (T a) = -f (T a) := by
        calc
          T_ser' i a - f (T a) = T_ser' i a + -f (T a) := sub_eq_add_neg _ _
          _ = -T (f a) + (T (f a) - f (T a)) := hdeg
          _ = -f (T a) := by abel
      exact sub_eq_neg_self.mp h1
    · have hrhs : ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal i, T_ser ij.1 (θ ij.2 a) = 0 := by
        refine Finset.sum_eq_zero fun ij hij ↦ ?_
        have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
        by_cases hr0 : ij.1 = 0
        · have hs0 : ij.2 ≠ 0 := by omega
          have hsm : ij.2 ≠ m := by omega
          simp only [θ, subMonomialSeries, hs0, hsm, ↓reduceIte, LinearMap.zero_apply, map_zero]
        · rw [(hvan ij.1 (Nat.one_le_iff_ne_zero.mpr hr0) (by omega)).2]
          simp only [LinearMap.zero_apply]
      simp only [him', ↓reduceIte, add_zero, hrhs] at hdeg
      exact hdeg

private structure RigidityStep (lam : K) (T : 𝔤 →ₗ[K] 𝔤)
    (μ : ℕ → (𝔤 →ₗ[K] 𝔤 →ₗ[K] 𝔤)) (T_ser : ℕ → (𝔤 →ₗ[K] 𝔤)) (k : ℕ) where
  μ_cur : ℕ → (𝔤 →ₗ[K] 𝔤 →ₗ[K] 𝔤)
  T_cur : ℕ → (𝔤 →ₗ[K] 𝔤)
  Φ : ℕ → (𝔤 →ₗ[K] 𝔤)
  hdef_cur : MRBFormalDeformation lam T μ_cur T_cur
  hiso_cur : MRBFormalIso lam T μ T_ser μ_cur T_cur Φ
  hvan : ∀ i, 1 ≤ i → i ≤ k → μ_cur i = 0 ∧ T_cur i = 0

private def nextRigidityStep {lam : K} {T : 𝔤 →ₗ[K] 𝔤} [IsModifiedRotaBaxterOp lam T]
    [Subsingleton (MRBCohomology lam T (LeibnizBimodule.adjoint K 𝔤) T 2)]
    {μ : ℕ → (𝔤 →ₗ[K] 𝔤 →ₗ[K] 𝔤)} {T_ser : ℕ → (𝔤 →ₗ[K] 𝔤)}
    {k : ℕ} (s : RigidityStep lam T μ T_ser k) :
    RigidityStep lam T μ T_ser (k + 1) := by
  let m := k + 1
  have hm : 1 ≤ m := Nat.succ_pos k
  let c : MRBCochain K lam T 𝔤 2 :=
    ((LeibnizBimodule.cochainTwoEquiv K 𝔤 𝔤).symm (s.μ_cur m),
      (LeibnizBimodule.cochainOneEquiv K (InducedMRBLeibniz lam T) 𝔤).symm
        (toInducedLinearMap lam T (s.T_cur m)))
  have hc : c ∈ MRBCocycle lam T (LeibnizBimodule.adjoint K 𝔤) T 2 :=
    mem_mrbCocycle_two_of_vanish_lt s.hdef_cur hm
      (fun i hi1 him ↦ s.hvan i hi1 (Nat.lt_succ_iff.mp him))
  have hmem : c ∈ MRBCoboundary lam T (LeibnizBimodule.adjoint K 𝔤) T 2 := by
    have hq : (Submodule.Quotient.mk ⟨c, hc⟩ :
        MRBCohomology lam T (LeibnizBimodule.adjoint K 𝔤) T 2) = 0 :=
      Subsingleton.elim _ _
    exact (Submodule.Quotient.mk_eq_zero
      ((MRBCoboundary lam T (LeibnizBimodule.adjoint K 𝔤) T 2).comap
        (MRBCocycle lam T (LeibnizBimodule.adjoint K 𝔤) T 2).subtype)).mp hq
  let α : MultilinearMap (RingHom.id K) (fun _ : Fin 1 ↦ 𝔤) 𝔤 := (Classical.choose hmem).1
  let x : MultilinearMap (RingHom.id K) (fun _ : Fin 0 ↦ InducedMRBLeibniz lam T) 𝔤 :=
    (Classical.choose hmem).2
  have hd : mrbDifferential lam T (LeibnizBimodule.adjoint K 𝔤) T 1 (α, x) = c :=
    Classical.choose_spec hmem
  let x₀ : MultilinearMap (RingHom.id K) (fun _ : Fin 0 ↦ 𝔤) 𝔤 :=
    (LeibnizBimodule.cochainZeroEquiv K 𝔤 𝔤).symm (x 0)
  let ψm : 𝔤 →ₗ[K] 𝔤 :=
    LeibnizBimodule.cochainOneEquiv K 𝔤 𝔤
      (α + (LeibnizBimodule.adjoint K 𝔤).coboundary 0 x₀)
  have hd0 : mrbDifferential lam T (LeibnizBimodule.adjoint K 𝔤) T 1
      ((LeibnizBimodule.cochainOneEquiv K 𝔤 𝔤).symm ψm, 0) = c := by
    have hred := mrbDifferential_one_eq_zero_snd lam T (LeibnizBimodule.adjoint K 𝔤) T α x
    have hsymm : (LeibnizBimodule.cochainOneEquiv K 𝔤 𝔤).symm ψm =
        α + (LeibnizBimodule.adjoint K 𝔤).coboundary 0 x₀ :=
      (LeibnizBimodule.cochainOneEquiv K 𝔤 𝔤).symm_apply_apply _
    rw [hsymm, ← hred]
    exact hd
  have hμm : ∀ a b : 𝔤, s.μ_cur m a b = ⁅a, ψm b⁆ + ⁅ψm a, b⁆ - ψm ⁅a, b⁆ := by
    intro a b
    have h1 := congrArg (fun p : MRBCochain K lam T 𝔤 2 ↦ p.1 ![a, b]) hd0
    have hd1 := congrFun (congrArg DFunLike.coe
      (LeibnizBimodule.cochainTwoEquiv_coboundary_one (LeibnizBimodule.adjoint K 𝔤)
        ((LeibnizBimodule.cochainOneEquiv K 𝔤 𝔤).symm ψm))) a
    have hd1' := congrArg (fun f : 𝔤 →ₗ[K] 𝔤 ↦ f b) hd1
    simp only [LeibnizBimodule.cochainTwoEquiv_apply, LeibnizBimodule.d1_apply,
      LeibnizBimodule.adjoint_lact_apply, LeibnizBimodule.adjoint_ract_apply] at hd1'
    rw [LinearEquiv.apply_symm_apply] at hd1'
    have h1' := h1.symm
    simp only [c] at h1'
    rw [LeibnizBimodule.cochainTwoEquiv_symm_apply] at h1'
    simpa only [mrbDifferential_succ, hd1', Matrix.cons_val_zero, Matrix.cons_val_one] using h1'
  have hTm : ∀ a : 𝔤, s.T_cur m a = T (ψm a) - ψm (T a) := by
    intro a
    have h2 := congrArg (fun p : MRBCochain K lam T 𝔤 2 ↦
      p.2 (fun _ ↦ InducedMRBLeibniz.ofInduced lam T a)) hd0
    simp only [c, mrbDifferential_succ, map_zero, neg_zero, zero_sub, neg_apply,
      LeibnizBimodule.cochainOneEquiv_symm_apply, toInducedLinearMap_apply,
      Equiv.symm_apply_apply] at h2
    rw [mrbChainMap_one] at h2
    calc
      s.T_cur m a = -(ψm (T a) - T (ψm a)) := h2.symm
      _ = T (ψm a) - ψm (T a) := by abel
  let θ := subMonomialSeries m ψm
  let η := geomMonomialSeries m ψm
  obtain ⟨hiso_step, hdef_next⟩ := conj_formalIso_and_deformation s.hdef_cur
    (subMonomialSeries_zero m ψm) (geomMonomialSeries_zero m ψm)
    (seriesComp_sub_geom hm ψm) (seriesComp_geom_sub hm ψm)
  exact
    { μ_cur := conjBracketSeries η θ s.μ_cur
      T_cur := conjOpSeries η θ s.T_cur
      Φ := seriesComp s.Φ θ
      hdef_cur := hdef_next
      hiso_cur := formalIso_trans s.hiso_cur hiso_step
      hvan := conj_vanish_le s.hdef_cur hm ψm
        (fun i hi1 him ↦ s.hvan i hi1 (Nat.lt_succ_iff.mp him)) hμm hTm }

private def rigidityStepSeq {lam : K} {T : 𝔤 →ₗ[K] 𝔤} [IsModifiedRotaBaxterOp lam T]
    [Subsingleton (MRBCohomology lam T (LeibnizBimodule.adjoint K 𝔤) T 2)]
    {μ : ℕ → (𝔤 →ₗ[K] 𝔤 →ₗ[K] 𝔤)} {T_ser : ℕ → (𝔤 →ₗ[K] 𝔤)}
    (hdef : MRBFormalDeformation lam T μ T_ser) :
    (k : ℕ) → RigidityStep lam T μ T_ser k
  | 0 =>
    { μ_cur := μ
      T_cur := T_ser
      Φ := idSeries
      hdef_cur := hdef
      hiso_cur := formalIso_refl lam T μ T_ser
      hvan := fun _ hi1 hi0 ↦ by omega }
  | k + 1 => nextRigidityStep (rigidityStepSeq hdef k)

/-- Theorem 5.7: if `H^2_{mRBLA}(𝔤, 𝔤) = 0`, then `(𝔤, [·, ·], T)` is rigid. -/
theorem isMRBRigid_of_subsingleton_mrbCohomology (lam : K) (T : 𝔤 →ₗ[K] 𝔤)
    [IsModifiedRotaBaxterOp lam T]
    [Subsingleton (MRBCohomology lam T (LeibnizBimodule.adjoint K 𝔤) T 2)] :
    IsMRBRigid lam T := by
  intro μ T_ser hdef
  let step := rigidityStepSeq hdef
  have hstab : ∀ {N n : ℕ}, n ≤ N → (step N).Φ n = (step n).Φ n := by
    intro N
    induction N with
    | zero =>
      intro n hn
      have hn0 : n = 0 := Nat.eq_zero_of_le_zero hn
      subst hn0; rfl
    | succ M ih =>
      intro n hn
      by_cases hnm : n = M + 1
      · subst hnm; rfl
      · have hnM : n ≤ M := by omega
        have hlt : n < M + 1 := by omega
        have hstep_eq : (step (M + 1)).Φ n = (step M).Φ n := by
          change (nextRigidityStep (step M)).Φ n = (step M).Φ n
          refine seriesComp_eq_of_eq_id_lt (step M).Φ (subMonomialSeries (M + 1) _) rfl
            (fun i hi1 him ↦ ?_) hlt
          simp only [subMonomialSeries, show i ≠ 0 by omega, show i ≠ M + 1 by omega, ↓reduceIte]
        exact hstep_eq.trans (ih hnM)
  let Φ_inf : ℕ → (𝔤 →ₗ[K] 𝔤) := fun n ↦ (step n).Φ n
  refine ⟨Φ_inf, ?_⟩
  rw [mrBFormalIso_iff_coeff]
  refine ⟨rfl, fun n a b ↦ ?_, fun n a ↦ ?_⟩
  · obtain ⟨_, h55, _⟩ :=
      (mrBFormalIso_iff_coeff lam T μ T_ser (step n).μ_cur (step n).T_cur (step n).Φ).mp
        (step n).hiso_cur
    have hμ_eq : ∀ j ≤ n, trivialBracketSeries K 𝔤 j = (step n).μ_cur j := by
      intro j hj
      cases j with
      | zero =>
        ext u v
        simp only [trivialBracketSeries, LeftLeibnizAlgebra.bracketBil_apply,
          (step n).hdef_cur.zero_bracket]
      | succ k =>
        exact ((step n).hvan (k + 1) (Nat.succ_pos k) hj).1.symm
    have hΦ_eq : ∀ i ≤ n, Φ_inf i = (step n).Φ i := fun i hi ↦ (hstab hi).symm
    calc
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
          Φ_inf ij.1 (trivialBracketSeries K 𝔤 ij.2 a b)
        = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
            (step n).Φ ij.1 ((step n).μ_cur ij.2 a b) := by
          refine Finset.sum_congr rfl fun ij hij ↦ ?_
          have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
          rw [hΦ_eq ij.1 (by omega), hμ_eq ij.2 (by omega)]
      _ = ∑ ijk ∈ Finset.HasAntidiagonal.antidiagonal n,
            ∑ jk ∈ Finset.HasAntidiagonal.antidiagonal ijk.2,
              μ ijk.1 ((step n).Φ jk.1 a) ((step n).Φ jk.2 b) := h55 n a b
      _ = ∑ ijk ∈ Finset.HasAntidiagonal.antidiagonal n,
            ∑ jk ∈ Finset.HasAntidiagonal.antidiagonal ijk.2,
              μ ijk.1 (Φ_inf jk.1 a) (Φ_inf jk.2 b) := by
          refine Finset.sum_congr rfl fun ijk hijk ↦ Finset.sum_congr rfl fun jk hjk ↦ ?_
          have h1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hijk
          have h2 := Finset.HasAntidiagonal.mem_antidiagonal.mp hjk
          rw [hΦ_eq jk.1 (by omega), hΦ_eq jk.2 (by omega)]
  · obtain ⟨_, _, h56⟩ :=
      (mrBFormalIso_iff_coeff lam T μ T_ser (step n).μ_cur (step n).T_cur (step n).Φ).mp
        (step n).hiso_cur
    have hT_eq : ∀ j ≤ n, trivialOpSeries T j = (step n).T_cur j := by
      intro j hj
      cases j with
      | zero => simp only [trivialOpSeries, (step n).hdef_cur.zero_op]
      | succ k => exact ((step n).hvan (k + 1) (Nat.succ_pos k) hj).2.symm
    have hΦ_eq : ∀ i ≤ n, Φ_inf i = (step n).Φ i := fun i hi ↦ (hstab hi).symm
    calc
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, Φ_inf ij.1 (trivialOpSeries T ij.2 a)
        = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
            (step n).Φ ij.1 ((step n).T_cur ij.2 a) := by
          refine Finset.sum_congr rfl fun ij hij ↦ ?_
          have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
          rw [hΦ_eq ij.1 (by omega), hT_eq ij.2 (by omega)]
      _ = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, T_ser ij.1 ((step n).Φ ij.2 a) := h56 n a
      _ = ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, T_ser ij.1 (Φ_inf ij.2 a) := by
          refine Finset.sum_congr rfl fun ij hij ↦ ?_
          have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
          rw [hΦ_eq ij.2 (by omega)]

end Rigidity

end

end Papers.arxiv_2211_07944
