module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John T. Griesmer, Anh N. Le, Thái Hoàng Lê,
   "Bohr sets in sumsets II: countable abelian groups", arXiv:2207.04150 (v1),
   https://arxiv.org/abs/2207.04150, DOI: https://doi.org/10.1017/fms.2023.49. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Papers.arxiv_2207_04150.DensitySumsets
public import Papers.arxiv_2207_04150.PartitionSumsets

/-!
# Algebraic Number Field Corollaries (§1.3 `cor:numberfields`)

Formalization of Corollary 1.6 (`\label{cor:numberfields}`, parts (i) and (ii)) of
Griesmer–Le–Lê, *Bohr sets in sumsets II: countable abelian groups* (`arXiv:2207.04150v1`;
`main.tex` lines 452–458): for any algebraic number field `K` with
ring of integers `𝓞 K` and nonzero `s₁, s₂, s₃ ∈ 𝓞 K` with `s₁ + s₂ + s₃ = 0`:

1. (`cor_numberfields_i`): for every `A ⊆ 𝓞 K` with `upperBanachDensity A ≥ δ > 0`,
   `s₁ · A + s₂ · A + s₃ · A` contains a Bohr-`(k, η)` set whose rank `k` and radius `η` depend
   only on `δ` and the ideal norms `|N_{K/ℚ}(s_1)|, |N_{K/ℚ}(s_2)|, |N_{K/ℚ}(s_3)|`.
2. (`cor_numberfields_ii`): for every finite cover `𝓞 K = ⋃ i : Fin r, A i`, there exists `i`
   such that `s₁ · A i + s₂ · A i - s₂ · A i` contains a Bohr-`(k, η)` set whose rank `k` and
   radius `η` depend only on `r` and `|N_{K/ℚ}(s_1)|, |N_{K/ℚ}(s_2)|`.

## Source correspondence
`main.tex` lines 452–458.
-/

public section
noncomputable section

namespace Papers.arxiv_2207_04150

open NumberField Set TopologicalAddGroup TopologicalSpace
open scoped NumberField Pointwise

universe u

section NumberFields

private lemma range_mulLeft_ringOfIntegers_eq {K : Type*} [Field K] (s : 𝓞 K) :
    (AddMonoidHom.mulLeft s).range = (Ideal.span ({s} : Set (𝓞 K))).toAddSubgroup := by
  ext x
  simp only [AddMonoidHom.mem_range, Submodule.mem_toAddSubgroup,
    Ideal.mem_span_singleton, dvd_def]
  exact ⟨fun ⟨y, hy⟩ ↦ ⟨y, hy.symm⟩, fun ⟨y, hy⟩ ↦ ⟨y, hy.symm⟩⟩

private lemma finiteIndex_and_index_mulLeft_ringOfIntegers {K : Type*} [Field K] [NumberField K]
    {s : 𝓞 K} (hs : s ≠ 0) :
    (AddMonoidHom.mulLeft s).range.FiniteIndex ∧
      (AddMonoidHom.mulLeft s).range.index = (Algebra.norm ℤ s).natAbs := by
  have hspan_ne : Ideal.span ({s} : Set (𝓞 K)) ≠ ⊥ := by
    rwa [Ne, Ideal.span_singleton_eq_bot]
  have habs_ne : Ideal.absNorm (Ideal.span ({s} : Set (𝓞 K))) ≠ 0 := by
    rwa [Ne, Ideal.absNorm_eq_zero_iff]
  have hidx : (AddMonoidHom.mulLeft s).range.index = (Algebra.norm ℤ s).natAbs := by
    rw [range_mulLeft_ringOfIntegers_eq s, ← Ideal.absNorm_eq_index,
      Ideal.absNorm_span_singleton]
  refine ⟨⟨?_⟩, hidx⟩
  rw [range_mulLeft_ringOfIntegers_eq s, ← Ideal.absNorm_eq_index]
  exact habs_ne

/-- **Corollary 1.6 (i)** (`\label{cor:numberfields}`, `main.tex:452–455`): for any density
threshold `δ > 0` and norm bounds `N₁, N₂, N₃ > 0`, there exist `k : ℕ` and `η > 0` such that for
every algebraic number field `K`, nonzero `s₁, s₂, s₃ : 𝓞 K` with `s₁ + s₂ + s₃ = 0` and
`|N_{K/ℚ}(s_j)| ≤ N_j`, and every `A ⊆ 𝓞 K` with `δ ≤ upperBanachDensity A`, the sumset
`s₁ · A + s₂ · A + s₃ · A` contains a Bohr-`(k, η)` set. -/
theorem cor_numberfields_i {δ : ℝ} (hδ : 0 < δ) {N₁ N₂ N₃ : ℕ}
    (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hN₃ : 0 < N₃) :
    ∃ (k : ℕ) (η : ℝ), 0 < η ∧
      ∀ {K : Type u} [Field K] [NumberField K] [TopologicalSpace (𝓞 K)] [DiscreteTopology (𝓞 K)]
        (s₁ s₂ s₃ : 𝓞 K),
        s₁ ≠ 0 → s₂ ≠ 0 → s₃ ≠ 0 →
        (Algebra.norm ℤ s₁).natAbs ≤ N₁ →
        (Algebra.norm ℤ s₂).natAbs ≤ N₂ →
        (Algebra.norm ℤ s₃).natAbs ≤ N₃ →
        s₁ + s₂ + s₃ = 0 →
        ∀ {A : Set (𝓞 K)}, δ ≤ upperBanachDensity A →
          ContainsBohrSetOfRank k η
            ((fun x : 𝓞 K ↦ s₁ * x) '' A + (fun x : 𝓞 K ↦ s₂ * x) '' A +
              (fun x : 𝓞 K ↦ s₃ * x) '' A) := by
  obtain ⟨k, η, hη, hmain⟩ := th_main_density.{u} hδ hN₁ hN₂ hN₃
  refine ⟨k, η, hη, fun {K} _ _ _ _ s₁ s₂ s₃ hs₁ hs₂ hs₃ hn₁ hn₂ hn₃ hsum A hA ↦ ?_⟩
  obtain ⟨hfi₁, hidx₁⟩ := finiteIndex_and_index_mulLeft_ringOfIntegers hs₁
  obtain ⟨hfi₂, hidx₂⟩ := finiteIndex_and_index_mulLeft_ringOfIntegers hs₂
  obtain ⟨hfi₃, hidx₃⟩ := finiteIndex_and_index_mulLeft_ringOfIntegers hs₃
  have : Countable (𝓞 K) :=
    (NumberField.RingOfIntegers.basis K).equivFun.toEquiv.countable_iff.mpr inferInstance
  exact hmain (AddMonoidHom.mulLeft s₁) (AddMonoidHom.mulLeft s₂) (AddMonoidHom.mulLeft s₃)
    (hidx₁.trans_le hn₁) (hidx₂.trans_le hn₂) (hidx₃.trans_le hn₃)
    (fun x ↦ by
      change s₁ * x + s₂ * x + s₃ * x = 0
      rw [← add_mul, ← add_mul, hsum, zero_mul])
    (AddMonoidHom.ext fun x ↦ by
      change s₂ * (s₃ * x) = s₃ * (s₂ * x)
      exact mul_left_comm s₂ s₃ x)
    hA

/-- **Corollary 1.6 (ii)** (`\label{cor:numberfields}`, `main.tex:452–457`): for any color count
`r > 0` and norm bounds `N₁, N₂ > 0`, there exist `k : ℕ` and `η > 0` such that for every algebraic
number field `K`, nonzero `s₁, s₂ : 𝓞 K` with `|N_{K/ℚ}(s_1)| ≤ N_1` and `|N_{K/ℚ}(s_2)| ≤ N_2`,
and every finite cover `𝓞 K = ⋃ i : Fin r, A i`, there exists `i : Fin r` such that
`s₁ · A i + s₂ · A i - s₂ · A i` contains a Bohr-`(k, η)` set. -/
theorem cor_numberfields_ii {r N₁ N₂ : ℕ} (hr : 0 < r) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) :
    ∃ (k : ℕ) (η : ℝ), 0 < η ∧
      ∀ {K : Type u} [Field K] [NumberField K] [TopologicalSpace (𝓞 K)] [DiscreteTopology (𝓞 K)]
        (s₁ s₂ : 𝓞 K),
        s₁ ≠ 0 → s₂ ≠ 0 →
        (Algebra.norm ℤ s₁).natAbs ≤ N₁ →
        (Algebra.norm ℤ s₂).natAbs ≤ N₂ →
        ∀ (A : Fin r → Set (𝓞 K)), (⋃ i, A i) = Set.univ →
          ∃ i : Fin r, ContainsBohrSetOfRank k η
            ((fun x : 𝓞 K ↦ s₁ * x) '' A i + (fun x : 𝓞 K ↦ s₂ * x) '' A i -
              (fun x : 𝓞 K ↦ s₂ * x) '' A i) := by
  obtain ⟨k, η, hη, hmain⟩ := th_main_partition.{u} hr hN₁ hN₂
  refine ⟨k, η, hη, fun {K} _ _ _ _ s₁ s₂ hs₁ hs₂ hn₁ hn₂ A hcov ↦ ?_⟩
  obtain ⟨hfi₁, hidx₁⟩ := finiteIndex_and_index_mulLeft_ringOfIntegers hs₁
  obtain ⟨hfi₂, hidx₂⟩ := finiteIndex_and_index_mulLeft_ringOfIntegers hs₂
  exact hmain (AddMonoidHom.mulLeft s₁) (AddMonoidHom.mulLeft s₂)
    (AddMonoidHom.ext fun x ↦ by
      change s₁ * (s₂ * x) = s₂ * (s₁ * x)
      exact mul_left_comm s₁ s₂ x)
    (hidx₁.trans_le hn₁) (hidx₂.trans_le hn₂) A hcov

end NumberFields

end Papers.arxiv_2207_04150
end
