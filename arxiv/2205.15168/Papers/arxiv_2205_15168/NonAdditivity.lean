module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harm Derksen, Visu Makam, Jeroen Zuiddam,
   "Subrank and optimal reduction of scalar multiplications to generic tensors",
   arXiv:2205.15168, https://arxiv.org/abs/2205.15168, DOI: https://doi.org/10.1112/jlms.12963.
   Original paper copyright (c) 2022–2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_15168.DirectSum
public import Papers.arxiv_2205_15168.UpperBounds

import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Non-Additivity of Subrank under Direct Sum

Non-additivity of tensor subrank and bilinear-map subrank under direct sums from Section 1.2 and
Section 5 of Harm Derksen, Visu Makam, and Jeroen Zuiddam, *Subrank and optimal reduction of
scalar multiplications to generic tensors* (`main-arxiv.tex`,
`arXiv:2205.15168`), formalized under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2205.15168».isOpen_sub_mem_affineZariski`,
  `Papers.«arxiv-2205.15168».exists_mem_and_sub_mem_of_isOpen_affineZariski`,
  `Papers.«arxiv-2205.15168».exists_coordSubrank_le_genericSubrank_and_le_directSum`,
  `Papers.«arxiv-2205.15168».exists_coordSubrank_eq_genericSubrank_and_le_directSum`:
  Zariski-open reflection `T ↦ I₀ - T`, nonempty intersection `U ∩ (I₀ - U)`, and generic-subrank
  additive decompositions of `diagCoord K ι m`.
- `Papers.«arxiv-2205.15168».exists_coordSubrank_three_le_sqrt_and_le_directSum`,
  `Papers.«arxiv-2205.15168».exists_coordSubrank_three_le_floor_sqrt_and_le_directSum`,
  `Papers.«arxiv-2205.15168».exists_bilinSubrank_le_sqrt_and_le_directSum`,
  `Papers.«arxiv-2205.15168».exists_bilinSubrank_eq_genericSubrank3_and_le_directSum`:
  order-3 coordinate tensor and bilinear-map direct-sum gap bounds.
- `Papers.«arxiv-2205.15168».exists_coordSubrank_add_lt_directSum`,
  `Papers.«arxiv-2205.15168».exists_bilinSubrank_add_lt_directSum`,
  `Papers.«arxiv-2205.15168».exists_subrank_add_lt_tensorDirectSum`:
  strict non-additivity `subrank(T) + subrank(S) < subrank(T ⊕ S)` for all `11 ≤ n`.
- `Papers.«arxiv-2205.15168».exists_coordSubrank_le_rpow_and_le_directSum`,
  `Papers.«arxiv-2205.15168».exists_coordSubrank_eq_genericSubrankK_and_le_directSum`,
  `Papers.«arxiv-2205.15168».exists_coordSubrank_higher_add_lt_directSum`:
  higher-order `k`-tensor direct-sum non-additivity.

## Source correspondence

`main-arxiv.tex` (`arXiv:2205.15168`):
- Section 1.2, lines 238–239 (bilinear-map direct-sum non-additivity):
  `exists_bilinSubrank_le_sqrt_and_le_directSum`,
  `exists_bilinSubrank_eq_genericSubrank3_and_le_directSum`,
  `exists_bilinSubrank_add_lt_directSum`, `exists_bilinSubrank_add_lt_directSum_complex`.
- Section 5 (`\label{sec:not-additive}`), line 1130 and Theorem 5.1 (`\label{thm:non-add}`,
  lines 1132–1138): `isOpen_sub_mem_affineZariski`,
  `exists_mem_and_sub_mem_of_isOpen_affineZariski`,
  `exists_isOpen_nonempty_coordSubrank_le_genericSubrank`,
  `exists_coordSubrank_le_genericSubrank_and_le_directSum`,
  `exists_isOpen_nonempty_coordSubrank_three_le_sqrt`,
  `exists_coordSubrank_three_le_sqrt_and_le_directSum`,
  `exists_coordSubrank_three_le_floor_sqrt_and_le_directSum`,
  `exists_coordSubrank_add_lt_directSum`, `exists_subrank_add_lt_tensorDirectSum`,
  `exists_coordSubrank_add_lt_directSum_rat`.
- Section 5 (`\label{sec:not-additive}`), Theorem 5.2 (lines 1142–1145):
  `exists_coordSubrank_le_rpow_and_le_directSum`,
  `exists_coordSubrank_le_floor_rpow_and_le_directSum`,
  `exists_coordSubrank_eq_genericSubrankK_and_le_directSum`,
  `exists_coordSubrank_higher_add_lt_directSum`, `exists_coordSubrank_four_add_lt_directSum_rat`.

-/

public section

open scoped Matrix TensorProduct

namespace Papers.arxiv_2205_15168

open PiTensorProduct AlgebraicGeometry

/-! ### Zariski-open reflection and generic-subrank additive decompositions -/

section ZariskiReflection

/-- For any Zariski-open subset `U ⊆ (σ → K)` and `I₀ : σ → K`, `{T | I₀ - T ∈ U}` is open in
`affineZariskiTopology K σ`. -/
theorem isOpen_sub_mem_affineZariski {K σ : Type*} [Field K] (I₀ : σ → K) {U : Set (σ → K)}
    (hU : @IsOpen _ (affineZariskiTopology K σ) U) :
    @IsOpen _ (affineZariskiTopology K σ) {T : σ → K | I₀ - T ∈ U} := by
  let _ : TopologicalSpace (σ → K) := affineZariskiTopology K σ
  let p : σ → MvPolynomial σ K := fun j ↦ MvPolynomial.C (I₀ j) - MvPolynomial.X j
  have hcont : Continuous fun T : σ → K ↦ I₀ - T := by
    have heq : (fun T j ↦ MvPolynomial.aeval T (p j)) = fun T : σ → K ↦ I₀ - T := by
      ext T j; simp [p]
    rw [← heq]; exact continuous_polynomialMap_affineZariski p
  exact hU.preimage hcont

/-- If `U ⊆ (σ → K)` is nonempty, then `{T | I₀ - T ∈ U}` is nonempty for every `I₀ : σ → K`. -/
theorem nonempty_sub_mem_affineZariski {K σ : Type*} [Ring K] (I₀ : σ → K) {U : Set (σ → K)}
    (hne : U.Nonempty) : ({T : σ → K | I₀ - T ∈ U}).Nonempty :=
  let ⟨T₀, hT₀⟩ := hne; ⟨I₀ - T₀, by simpa [sub_sub_cancel] using hT₀⟩

/-- Over an infinite field `K`, any nonempty Zariski-open `U ⊆ (σ → K)` intersects `I₀ - U`. -/
theorem exists_mem_and_sub_mem_of_isOpen_affineZariski {K σ : Type*} [Field K] [Infinite K]
    {U : Set (σ → K)} (hU : @IsOpen _ (affineZariskiTopology K σ) U) (hne : U.Nonempty)
    (I₀ : σ → K) : ∃ T ∈ U, I₀ - T ∈ U := by
  have hU' := isOpen_sub_mem_affineZariski I₀ hU
  have hne' := nonempty_sub_mem_affineZariski I₀ hne
  let _ : TopologicalSpace (σ → K) := affineZariskiTopology K σ
  have hirr : IsIrreducible (Set.univ : Set (σ → K)) := by
    simpa using isIrreducible_affineZariski_submodule (K := K) (⊤ : Submodule K (σ → K))
  obtain ⟨T, _, hTU, hSU⟩ := hirr.isPreirreducible U {T | I₀ - T ∈ U} hU hU'
    (by simpa using hne) (by simpa using hne')
  exact ⟨T, hTU, hSU⟩

/-- Over an infinite field `K`, every `I₀ : σ → K` decomposes as `T + S = I₀` with `S, T ∈ U`. -/
theorem exists_add_eq_of_isOpen_affineZariski {K σ : Type*} [Field K] [Infinite K]
    {U : Set (σ → K)} (hU : @IsOpen _ (affineZariskiTopology K σ) U) (hne : U.Nonempty)
    (I₀ : σ → K) : ∃ S ∈ U, ∃ T ∈ U, T + S = I₀ :=
  let ⟨T, hTU, hSU⟩ := exists_mem_and_sub_mem_of_isOpen_affineZariski hU hne I₀
  ⟨I₀ - T, hSU, T, hTU, add_sub_cancel T I₀⟩

/-- For any field `K` and `2 ≤ Fintype.card ι`, some nonempty Zariski-open subset of
`(∀ i, Fin (n i)) → K` has `coordSubrank K T ≤ genericSubrank K n` everywhere. -/
theorem exists_isOpen_nonempty_coordSubrank_le_genericSubrank {K ι : Type*} [Field K] [Fintype ι]
    (hι : 2 ≤ Fintype.card ι) (n : ι → ℕ) :
    ∃ U : Set ((∀ i, Fin (n i)) → K),
      @IsOpen _ (affineZariskiTopology K (∀ i, Fin (n i))) U ∧ U.Nonempty ∧
        ∀ T ∈ U, coordSubrank K T ≤ genericSubrank K n := by
  let _ : TopologicalSpace ((∀ i, Fin (n i)) → K) := affineZariskiTopology K (∀ i, Fin (n i))
  set t := genericSubrank K n
  have hnd : ¬ Dense (coordSubrankLocus K n (t + 1)) :=
    (le_genericSubrank_iff hι n).not.mp (by omega)
  refine ⟨(closure (coordSubrankLocus K n (t + 1)))ᶜ, isClosed_closure.isOpen_compl,
    Set.nonempty_compl.mpr (fun hcl ↦ hnd (dense_iff_closure_eq.mpr hcl)), fun T hT ↦ ?_⟩
  have hnot : T ∉ coordSubrankLocus K n (t + 1) := fun hm ↦ hT (subset_closure hm)
  rw [mem_coordSubrankLocus_iff] at hnot; omega

/-- Over an infinite field `K` and `2 ≤ Fintype.card ι`, every `I₀` decomposes as `T + S = I₀`
with `coordSubrank K T ≤ genericSubrank K n` and `coordSubrank K S ≤ genericSubrank K n`. -/
theorem exists_coordSubrank_le_genericSubrank_and_add_eq {K ι : Type*} [Field K] [Infinite K]
    [Fintype ι] (hι : 2 ≤ Fintype.card ι) {n : ι → ℕ} (I₀ : (∀ i, Fin (n i)) → K) :
    ∃ S T : (∀ i, Fin (n i)) → K,
      coordSubrank K T ≤ genericSubrank K n ∧
        coordSubrank K S ≤ genericSubrank K n ∧ T + S = I₀ := by
  obtain ⟨U, hU, hne, hle⟩ :=
    exists_isOpen_nonempty_coordSubrank_le_genericSubrank (K := K) hι n
  obtain ⟨S, hSU, T, hTU, hTS⟩ := exists_add_eq_of_isOpen_affineZariski hU hne I₀
  exact ⟨S, T, hle T hTU, hle S hSU, hTS⟩

/-- Over an infinite field `K` and `2 ≤ Fintype.card ι`, `diagCoord K ι m` decomposes as `T + S`
with `T, S` of subrank `≤ genericSubrank K (fun _ ↦ m)` and `m ≤ coordSubrank K (T ⊕ S)`. -/
theorem exists_coordSubrank_le_genericSubrank_and_le_directSum {K ι : Type*} [Field K]
    [Infinite K] [Fintype ι] (hι : 2 ≤ Fintype.card ι) (m : ℕ) :
    ∃ S T : (ι → Fin m) → K,
      coordSubrank K T ≤ genericSubrank K (fun _ : ι ↦ m) ∧
        coordSubrank K S ≤ genericSubrank K (fun _ : ι ↦ m) ∧
          T + S = diagCoord K ι m ∧ m ≤ coordSubrank K (coordDirectSum T S) := by
  obtain ⟨S, T, hT, hS, hTS⟩ :=
    exists_coordSubrank_le_genericSubrank_and_add_eq hι (diagCoord K ι m)
  refine ⟨S, T, hT, hS, hTS, ?_⟩
  exact (hTS ▸ coordSubrank_diagCoord (K := K) hι m).symm.trans_le
    (coordSubrank_add_le_coordDirectSum hι T S)

/-- Over an algebraically closed field `K` and `2 ≤ Fintype.card ι`, every `I₀` decomposes as
`T + S = I₀` with `coordSubrank K T = coordSubrank K S = genericSubrank K n`. -/
theorem exists_coordSubrank_eq_genericSubrank_and_add_eq {K ι : Type*} [Field K] [IsAlgClosed K]
    [Fintype ι] (hι : 2 ≤ Fintype.card ι) {n : ι → ℕ} (I₀ : (∀ i, Fin (n i)) → K) :
    ∃ S T : (∀ i, Fin (n i)) → K,
      coordSubrank K T = genericSubrank K n ∧
        coordSubrank K S = genericSubrank K n ∧ T + S = I₀ := by
  obtain ⟨U, hU, hne, heq⟩ :=
    exists_isOpen_nonempty_coordSubrank_eq_genericSubrank (K := K) hι n
  obtain ⟨S, hSU, T, hTU, hTS⟩ := exists_add_eq_of_isOpen_affineZariski hU hne I₀
  exact ⟨S, T, heq T hTU, heq S hSU, hTS⟩

/-- Over an algebraically closed field `K` and `2 ≤ Fintype.card ι`, `diagCoord K ι m` decomposes
as `T + S` with `coordSubrank K T = coordSubrank K S = genericSubrank K (fun _ ↦ m)` and
`m ≤ coordSubrank K (coordDirectSum T S)`. -/
theorem exists_coordSubrank_eq_genericSubrank_and_le_directSum {K ι : Type*} [Field K]
    [IsAlgClosed K] [Fintype ι] (hι : 2 ≤ Fintype.card ι) (m : ℕ) :
    ∃ S T : (ι → Fin m) → K,
      coordSubrank K T = genericSubrank K (fun _ : ι ↦ m) ∧
        coordSubrank K S = genericSubrank K (fun _ : ι ↦ m) ∧
          T + S = diagCoord K ι m ∧ m ≤ coordSubrank K (coordDirectSum T S) := by
  obtain ⟨S, T, hT, hS, hTS⟩ :=
    exists_coordSubrank_eq_genericSubrank_and_add_eq hι (diagCoord K ι m)
  refine ⟨S, T, hT, hS, hTS, ?_⟩
  exact (hTS ▸ coordSubrank_diagCoord (K := K) hι m).symm.trans_le
    (coordSubrank_add_le_coordDirectSum hι T S)

end ZariskiReflection

/-! ### Order-3 tensor, bilinear-map, and strict non-additivity -/

section OrderThreeNonAdditivity

/-- Over an infinite field `K` and `1 ≤ n`, some nonempty Zariski-open `U ⊆ K^{n, n, n}` has
`(coordSubrank K T : ℝ) ≤ √(3n - 2)` for all `T ∈ U`. -/
theorem exists_isOpen_nonempty_coordSubrank_three_le_sqrt {K : Type*} [Field K] [Infinite K]
    {n : ℕ} (hn : 1 ≤ n) :
    ∃ U : Set ((Fin 3 → Fin n) → K),
      @IsOpen _ (affineZariskiTopology K (Fin 3 → Fin n)) U ∧ U.Nonempty ∧
        ∀ T ∈ U, (coordSubrank K T : ℝ) ≤ Real.sqrt (3 * (n : ℝ) - 2) := by
  obtain ⟨U, hU, hne, hle⟩ := exists_isOpen_nonempty_coordSubrank_le_genericSubrank
    (K := K) (by decide : 2 ≤ Fintype.card (Fin 3)) (fun _ : Fin 3 ↦ n)
  have hgen := genericSubrank3_le_sqrt_real (K := K) hn
  rw [genericSubrank3_def] at hgen
  exact ⟨U, hU, hne, fun T hT ↦ (Nat.cast_le.mpr (hle T hT)).trans hgen⟩

/-- Over an infinite field `K` and `1 ≤ n`, there exist `S, T : (Fin 3 → Fin n) → K` with
`coordSubrank K T, coordSubrank K S ≤ √(3n - 2)` and `n ≤ coordSubrank K (coordDirectSum T S)`. -/
theorem exists_coordSubrank_three_le_sqrt_and_le_directSum {K : Type*} [Field K] [Infinite K]
    {n : ℕ} (hn : 1 ≤ n) :
    ∃ S T : (Fin 3 → Fin n) → K,
      (coordSubrank K T : ℝ) ≤ Real.sqrt (3 * (n : ℝ) - 2) ∧
        (coordSubrank K S : ℝ) ≤ Real.sqrt (3 * (n : ℝ) - 2) ∧
          n ≤ coordSubrank K (coordDirectSum T S) := by
  obtain ⟨S, T, hT, hS, _, hn_le⟩ := exists_coordSubrank_le_genericSubrank_and_le_directSum
    (K := K) (by decide : 2 ≤ Fintype.card (Fin 3)) n
  have hgen := genericSubrank3_le_sqrt_real (K := K) hn
  rw [genericSubrank3_def] at hgen
  exact ⟨S, T, (Nat.cast_le.mpr hT).trans hgen, (Nat.cast_le.mpr hS).trans hgen, hn_le⟩

/-- Integer floor form of order-3 subrank non-additivity for `1 ≤ n`. -/
theorem exists_coordSubrank_three_le_floor_sqrt_and_le_directSum {K : Type*} [Field K]
    [Infinite K] {n : ℕ} (hn : 1 ≤ n) :
    ∃ S T : (Fin 3 → Fin n) → K,
      (coordSubrank K T : ℤ) ≤ ⌊Real.sqrt (3 * (n : ℝ) - 2)⌋ ∧
        (coordSubrank K S : ℤ) ≤ ⌊Real.sqrt (3 * (n : ℝ) - 2)⌋ ∧
          n ≤ coordSubrank K (coordDirectSum T S) := by
  obtain ⟨S, T, hT, hS, hn_le⟩ := exists_coordSubrank_three_le_sqrt_and_le_directSum (K := K) hn
  exact ⟨S, T, Int.le_floor.mpr (by exact_mod_cast hT),
    Int.le_floor.mpr (by exact_mod_cast hS), hn_le⟩

/-- Bilinear-map formulation of order-3 subrank non-additivity for `1 ≤ n`. -/
theorem exists_bilinSubrank_le_sqrt_and_le_directSum {K : Type*} [Field K] [Infinite K]
    {n : ℕ} (hn : 1 ≤ n) :
    ∃ S T : (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] (Fin n → K),
      (bilinSubrank K T : ℝ) ≤ Real.sqrt (3 * (n : ℝ) - 2) ∧
        (bilinSubrank K S : ℝ) ≤ Real.sqrt (3 * (n : ℝ) - 2) ∧
          n ≤ bilinSubrank K (bilinDirectSum T S) := by
  obtain ⟨S₀, T₀, hT₀, hS₀, hn_le⟩ :=
    exists_coordSubrank_three_le_sqrt_and_le_directSum (K := K) hn
  refine ⟨coordTensorToBilin (n := fun _ ↦ n) S₀, coordTensorToBilin (n := fun _ ↦ n) T₀,
    ?_, ?_, ?_⟩
  · rwa [bilinSubrank_coordTensorToBilin]
  · rwa [bilinSubrank_coordTensorToBilin]
  · rwa [bilinSubrank_bilinDirectSum_coordTensorToBilin]

/-- Over an algebraically closed field `K`, there exist `S, T : (Fin 3 → Fin n) → K` with exact
generic subrank `genericSubrank3 K n` and `n ≤ coordSubrank K (coordDirectSum T S)`. -/
theorem exists_coordSubrank_eq_genericSubrank3_and_le_directSum {K : Type*} [Field K]
    [IsAlgClosed K] (n : ℕ) :
    ∃ S T : (Fin 3 → Fin n) → K,
      coordSubrank K T = genericSubrank3 K n ∧
        coordSubrank K S = genericSubrank3 K n ∧
          n ≤ coordSubrank K (coordDirectSum T S) := by
  obtain ⟨S, T, hT, hS, _, hn_le⟩ := exists_coordSubrank_eq_genericSubrank_and_le_directSum
    (K := K) (by decide : 2 ≤ Fintype.card (Fin 3)) n
  rw [← genericSubrank3_def] at hT hS
  exact ⟨S, T, hT, hS, hn_le⟩

/-- Over an algebraically closed field `K`, there exist bilinear maps `S, T` on `K^n` with exact
generic subrank `genericSubrank3 K n` and `n ≤ bilinSubrank K (bilinDirectSum T S)`. -/
theorem exists_bilinSubrank_eq_genericSubrank3_and_le_directSum {K : Type*} [Field K]
    [IsAlgClosed K] (n : ℕ) :
    ∃ S T : (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] (Fin n → K),
      bilinSubrank K T = genericSubrank3 K n ∧
        bilinSubrank K S = genericSubrank3 K n ∧
          n ≤ bilinSubrank K (bilinDirectSum T S) := by
  obtain ⟨S₀, T₀, hT₀, hS₀, hn_le⟩ :=
    exists_coordSubrank_eq_genericSubrank3_and_le_directSum (K := K) n
  refine ⟨coordTensorToBilin (n := fun _ ↦ n) S₀, coordTensorToBilin (n := fun _ ↦ n) T₀,
    ?_, ?_, ?_⟩
  · rwa [bilinSubrank_coordTensorToBilin]
  · rwa [bilinSubrank_coordTensorToBilin]
  · rwa [bilinSubrank_bilinDirectSum_coordTensorToBilin]

private lemma two_mul_genericSubrank3_lt {K : Type*} [Field K] [Infinite K] {n : ℕ}
    (hn : 11 ≤ n) : 2 * genericSubrank3 K n < n := by
  have hsq := genericSubrank3_sq_add_two_le (K := K) (by omega : 1 ≤ n)
  set r := genericSubrank3 K n
  by_contra hge
  push Not at hge
  rcases eq_or_lt_of_le hn with rfl | hn12
  · have : 6 ≤ r := by omega
    nlinarith
  · nlinarith

/-- Strict coordinate-subrank non-additivity `coordSubrank K T + coordSubrank K S <
coordSubrank K (coordDirectSum T S)` for `11 ≤ n`. -/
theorem exists_coordSubrank_add_lt_directSum {K : Type*} [Field K] [Infinite K] {n : ℕ}
    (hn : 11 ≤ n) :
    ∃ S T : (Fin 3 → Fin n) → K,
      coordSubrank K T + coordSubrank K S < coordSubrank K (coordDirectSum T S) := by
  obtain ⟨S, T, hT, hS, _, hn_le⟩ := exists_coordSubrank_le_genericSubrank_and_le_directSum
    (K := K) (by decide : 2 ≤ Fintype.card (Fin 3)) n
  rw [← genericSubrank3_def] at hT hS
  have hlt := two_mul_genericSubrank3_lt (K := K) hn
  exact ⟨S, T, by omega⟩

/-- Strict bilinear-subrank non-additivity `bilinSubrank K T + bilinSubrank K S <
bilinSubrank K (bilinDirectSum T S)` for `11 ≤ n`. -/
theorem exists_bilinSubrank_add_lt_directSum {K : Type*} [Field K] [Infinite K] {n : ℕ}
    (hn : 11 ≤ n) :
    ∃ S T : (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] (Fin n → K),
      bilinSubrank K T + bilinSubrank K S < bilinSubrank K (bilinDirectSum T S) := by
  obtain ⟨S₀, T₀, hlt⟩ := exists_coordSubrank_add_lt_directSum (K := K) hn
  refine ⟨coordTensorToBilin (n := fun _ ↦ n) S₀, coordTensorToBilin (n := fun _ ↦ n) T₀, ?_⟩
  rwa [bilinSubrank_coordTensorToBilin, bilinSubrank_coordTensorToBilin,
    bilinSubrank_bilinDirectSum_coordTensorToBilin]

/-- Strict `PiTensorProduct` subrank non-additivity on `⨂[K] _ : Fin 3, (Fin n → K)` for
`11 ≤ n`. -/
theorem exists_subrank_add_lt_tensorDirectSum {K : Type*} [Field K] [Infinite K] {n : ℕ}
    (hn : 11 ≤ n) :
    ∃ S T : ⨂[K] _ : Fin 3, (Fin n → K),
      subrank K T + subrank K S < subrank K (tensorDirectSum T S) := by
  have hι : 2 ≤ Fintype.card (Fin 3) := by decide
  obtain ⟨S₀, T₀, hT₀, hS₀, hsum, _⟩ :=
    exists_coordSubrank_le_genericSubrank_and_le_directSum (K := K) hι n
  rw [← genericSubrank3_def] at hT₀ hS₀
  have hlt := two_mul_genericSubrank3_lt (K := K) hn
  let e := piFunEquiv (R := K) (fun _ : Fin 3 ↦ Fin n)
  have hsubT : subrank K (e.symm T₀) = coordSubrank K T₀ := (coordSubrank_def K T₀).symm
  have hsubS : subrank K (e.symm S₀) = coordSubrank K S₀ := (coordSubrank_def K S₀).symm
  have hn_le : n ≤ subrank K (tensorDirectSum (e.symm T₀) (e.symm S₀)) := by
    calc
      n = subrank K (diagTensor K (Fin 3) n) := (subrank_diagTensor hι n).symm
      _ = subrank K (e.symm (diagCoord K (Fin 3) n)) := by
        rw [diagCoord_def, LinearEquiv.symm_apply_apply]
      _ = subrank K (e.symm T₀ + e.symm S₀) := by rw [← hsum, map_add]
      _ ≤ subrank K (tensorDirectSum (e.symm T₀) (e.symm S₀)) :=
        subrank_add_le_subrank_tensorDirectSum hι _ _
  exact ⟨e.symm S₀, e.symm T₀, by omega⟩

end OrderThreeNonAdditivity

/-! ### Higher-order tensor non-additivity -/

section HigherOrderNonAdditivity

/-- Higher-order subrank non-additivity: for `2 ≤ k` and `1 ≤ n` over an infinite field `K`, there
exist `k`-tensors `S, T : (Fin k → Fin n) → K` with
`(coordSubrank K T : ℝ), (coordSubrank K S : ℝ) ≤ (kn - (k - 1))^{1 / (k - 1)}` and
`n ≤ coordSubrank K (coordDirectSum T S)`. -/
theorem exists_coordSubrank_le_rpow_and_le_directSum {K : Type*} [Field K] [Infinite K]
    {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    ∃ S T : (Fin k → Fin n) → K,
      (coordSubrank K T : ℝ) ≤ ((k : ℝ) * (n : ℝ) - ((k : ℝ) - 1)) ^ (1 / ((k : ℝ) - 1)) ∧
        (coordSubrank K S : ℝ) ≤ ((k : ℝ) * (n : ℝ) - ((k : ℝ) - 1)) ^ (1 / ((k : ℝ) - 1)) ∧
          n ≤ coordSubrank K (coordDirectSum T S) := by
  have hι : 2 ≤ Fintype.card (Fin k) := by simpa using hk
  obtain ⟨S, T, hT, hS, _, hn_le⟩ :=
    exists_coordSubrank_le_genericSubrank_and_le_directSum (K := K) hι n
  have hgen := genericSubrankK_le_rpow (K := K) hk hn
  rw [genericSubrankK_def] at hgen
  exact ⟨S, T, (Nat.cast_le.mpr hT).trans hgen, (Nat.cast_le.mpr hS).trans hgen, hn_le⟩

/-- Integer floor form of higher-order subrank non-additivity for `2 ≤ k` and `1 ≤ n`. -/
theorem exists_coordSubrank_le_floor_rpow_and_le_directSum {K : Type*} [Field K] [Infinite K]
    {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    ∃ S T : (Fin k → Fin n) → K,
      (coordSubrank K T : ℤ) ≤ ⌊((k : ℝ) * (n : ℝ) - ((k : ℝ) - 1)) ^ (1 / ((k : ℝ) - 1))⌋ ∧
        (coordSubrank K S : ℤ) ≤ ⌊((k : ℝ) * (n : ℝ) - ((k : ℝ) - 1)) ^ (1 / ((k : ℝ) - 1))⌋ ∧
          n ≤ coordSubrank K (coordDirectSum T S) := by
  obtain ⟨S, T, hT, hS, hn_le⟩ := exists_coordSubrank_le_rpow_and_le_directSum (K := K) hk hn
  exact ⟨S, T, Int.le_floor.mpr (by exact_mod_cast hT),
    Int.le_floor.mpr (by exact_mod_cast hS), hn_le⟩

/-- Over an algebraically closed field `K` and `2 ≤ k`, there exist `S, T : (Fin k → Fin n) → K`
with exact generic subrank `genericSubrankK K k n` and
`n ≤ coordSubrank K (coordDirectSum T S)`. -/
theorem exists_coordSubrank_eq_genericSubrankK_and_le_directSum {K : Type*} [Field K]
    [IsAlgClosed K] {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    ∃ S T : (Fin k → Fin n) → K,
      coordSubrank K T = genericSubrankK K k n ∧
        coordSubrank K S = genericSubrankK K k n ∧
          n ≤ coordSubrank K (coordDirectSum T S) := by
  have hι : 2 ≤ Fintype.card (Fin k) := by simpa using hk
  obtain ⟨S, T, hT, hS, _, hn_le⟩ :=
    exists_coordSubrank_eq_genericSubrank_and_le_directSum (K := K) hι n
  rw [← genericSubrankK_def] at hT hS
  exact ⟨S, T, hT, hS, hn_le⟩

/-- Strict higher-order subrank non-additivity for `3 ≤ k` and `2 ^ (k - 1) * k ≤ n ^ (k - 2)`. -/
theorem exists_coordSubrank_higher_add_lt_directSum {K : Type*} [Field K] [Infinite K]
    {k n : ℕ} (hk : 3 ≤ k) (hn : 2 ^ (k - 1) * k ≤ n ^ (k - 2)) :
    ∃ S T : (Fin k → Fin n) → K,
      coordSubrank K T + coordSubrank K S < coordSubrank K (coordDirectSum T S) := by
  have hk2 : 2 ≤ k := by omega
  have hι : 2 ≤ Fintype.card (Fin k) := by simpa using hk2
  have hn1 : 1 ≤ n := by
    by_contra h0
    rw [show n = 0 by omega, Nat.zero_pow (by omega : 0 < k - 2)] at hn
    exact (Nat.not_le.mpr (Nat.mul_pos (Nat.pow_pos (by decide)) (by omega))) hn
  obtain ⟨S, T, hT, hS, _, hn_le⟩ :=
    exists_coordSubrank_le_genericSubrank_and_le_directSum (K := K) hι n
  set r := genericSubrank K (fun _ : Fin k ↦ n)
  have hr1 : 1 ≤ r := genericSubrank_pos_of_pos (K := K) hι (fun _ ↦ hn1)
  have hpow : r ^ (k - 1) + (k - 1) ≤ k * n := by
    simpa [Finset.sum_const, smul_eq_mul] using
      genericSubrank_pow_add_le_sum (K := K) (n := fun _ : Fin k ↦ n) hk2 hr1
  have hr_lt : r ^ (k - 1) < k * n := by omega
  have h2r_pow : (2 * r) ^ (k - 1) < n ^ (k - 1) := by
    calc
      (2 * r) ^ (k - 1) = 2 ^ (k - 1) * r ^ (k - 1) := Nat.mul_pow 2 r (k - 1)
      _ < 2 ^ (k - 1) * (k * n) := Nat.mul_lt_mul_of_pos_left hr_lt (Nat.pow_pos (by decide))
      _ = (2 ^ (k - 1) * k) * n := (Nat.mul_assoc _ _ _).symm
      _ ≤ n ^ (k - 2) * n := Nat.mul_le_mul_right n hn
      _ = n ^ (k - 1) := by rw [← pow_succ, show k - 2 + 1 = k - 1 by omega]
  have h2r_lt : 2 * r < n := by
    by_contra hge; push Not at hge
    exact (Nat.not_lt.mpr (Nat.pow_le_pow_left hge (k - 1))) h2r_pow
  exact ⟨S, T, by omega⟩

end HigherOrderNonAdditivity

/-! ### Concrete specializations over `ℚ` and `ℂ` -/

section ConcreteSpecializations

/-- Concrete specialization over `ℚ` at `n = 11` witnessing strict coordinate-subrank
non-additivity. -/
theorem exists_coordSubrank_add_lt_directSum_rat :
    ∃ S T : (Fin 3 → Fin 11) → ℚ,
      coordSubrank ℚ T + coordSubrank ℚ S < coordSubrank ℚ (coordDirectSum T S) :=
  exists_coordSubrank_add_lt_directSum (by decide : 11 ≤ 11)

/-- Concrete specialization over `ℂ` at `n = 11` witnessing strict bilinear-subrank
non-additivity. -/
theorem exists_bilinSubrank_add_lt_directSum_complex :
    ∃ S T : (Fin 11 → ℂ) →ₗ[ℂ] (Fin 11 → ℂ) →ₗ[ℂ] (Fin 11 → ℂ),
      bilinSubrank ℂ T + bilinSubrank ℂ S < bilinSubrank ℂ (bilinDirectSum T S) :=
  exists_bilinSubrank_add_lt_directSum (by decide : 11 ≤ 11)

/-- Concrete specialization over `ℂ` at `n = 11` with exact generic bilinear subrank. -/
theorem exists_bilinSubrank_eq_genericSubrank3_and_lt_directSum_complex :
    ∃ S T : (Fin 11 → ℂ) →ₗ[ℂ] (Fin 11 → ℂ) →ₗ[ℂ] (Fin 11 → ℂ),
      bilinSubrank ℂ T = genericSubrank3 ℂ 11 ∧
        bilinSubrank ℂ S = genericSubrank3 ℂ 11 ∧
          11 ≤ bilinSubrank ℂ (bilinDirectSum T S) ∧
            bilinSubrank ℂ T + bilinSubrank ℂ S < bilinSubrank ℂ (bilinDirectSum T S) := by
  obtain ⟨S, T, hT, hS, h11⟩ :=
    exists_bilinSubrank_eq_genericSubrank3_and_le_directSum (K := ℂ) 11
  have hlt := two_mul_genericSubrank3_lt (K := ℂ) (by decide : 11 ≤ 11)
  exact ⟨S, T, hT, hS, h11, by omega⟩

/-- Concrete order-4 specialization over `ℚ` at `n = 6` witnessing strict higher-order
non-additivity. -/
theorem exists_coordSubrank_four_add_lt_directSum_rat :
    ∃ S T : (Fin 4 → Fin 6) → ℚ,
      coordSubrank ℚ T + coordSubrank ℚ S < coordSubrank ℚ (coordDirectSum T S) :=
  exists_coordSubrank_higher_add_lt_directSum (by decide : 3 ≤ 4) (by decide : 2 ^ 3 * 4 ≤ 6 ^ 2)

end ConcreteSpecializations

end Papers.arxiv_2205_15168
