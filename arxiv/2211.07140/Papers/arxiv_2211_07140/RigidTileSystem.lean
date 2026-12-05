module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Meyerovitch, Shrey Sanadhya, Yaar
   Solomon, "A note on reduction of tiling problems", arXiv:2211.07140,
   https://arxiv.org/abs/2211.07140. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_07140.Defs

import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rigid Tile System Interface, Dimension $d = 0$, and 1D Master Tile

Defines the bundled `RigidTileSystem` structure (Lemma 2.1 of Meyerovitch, Sanadhya, and Solomon,
*A note on reduction of tiling problems*, `arXiv:2211.07140`), proves permutation invariance
(Remark 2.1(ii)), constructs `RigidTileSystem 0 s L`, and establishes rigidity of the 1D master
tile $T^{(1)}_N = \{0, 1, \dots, N - 1\} \subset \mathbb{Z}$.

## Main declarations

- `Papers.arxiv_2211_07140.RigidTileSystem`: bundled $(N, T, T_1, \dots, T_s)$ satisfying
  properties (a), (b), (c) of Lemma 2.1.
- `Papers.arxiv_2211_07140.RigidTileSystem.perm_mem_tileZero`: permutation invariance of
  $\mathrm{Tile}_0(T_1, \dots, T_s; \mathbb{Z}^d)$ (Remark 2.1(ii)).
- `Papers.arxiv_2211_07140.rigidTileSystemZero`: rigid tile system in dimension $d = 0$.
- `Papers.arxiv_2211_07140.oneDimMasterSet`,
  `Papers.arxiv_2211_07140.oneDimMasterSet_isFundamentalDomain`,
  `Papers.arxiv_2211_07140.oneDimMasterSet_tileZero_eq`: 1D master tile and its rigidity.

## Source correspondence

- `reduction_paper.tex` (`arXiv:2211.07140`):
  -  (lines 208–220): `RigidTileSystem`, `rigidTileSystemZero`.
  - Remark 2.1(ii) (line 228): `RigidTileSystem.perm_mem_tileZero`.

## Formalization Notes

None.
-/

@[expose] public section

open Function Set
open scoped Pointwise

namespace Papers.arxiv_2211_07140

/-! ### Rigid Tile System Structure and Remark 2.1(ii) -/

section Structure

/-- Bundled rigid tile system $(N, T, T_1, \dots, T_s)$ for a subgroup $L \le \mathbb{Z}^d$,
realizing Lemma 2.1. -/
structure RigidTileSystem (d s : ℕ) (L : AddSubgroup (Fin d → ℤ)) where
  /-- Scaling modulus $N \ge 1$. -/
  N : ℕ
  /-- Positivity of $N$. -/
  N_pos : 0 < N
  /-- Rigid master tile $T \subset \mathbb{Z}^d$. -/
  T : Finset (Fin d → ℤ)
  /-- Origin belongs to $T$. -/
  zero_mem_T : (0 : Fin d → ℤ) ∈ T
  /-- Auxiliary rigid tiles $T_1, \dots, T_s \subset \mathbb{Z}^d$. -/
  T_tuple : Fin s → Finset (Fin d → ℤ)
  /-- Origin belongs to every $T_j$. -/
  zero_mem_T_tuple : ∀ j : Fin s, (0 : Fin d → ℤ) ∈ T_tuple j
  /-- Property (a): $\mathrm{Tile}_0(T; \mathbb{Z}^d) = \{N \mathbb{Z}^d\}$. -/
  tileZero_T_eq :
    TileZero (fun _ : Fin 1 ↦ (T : Set (Fin d → ℤ))) Set.univ =
      {fun _ : Fin 1 ↦
        (scaleSubgroup N (⊤ : AddSubgroup (Fin d → ℤ)) : Set (Fin d → ℤ))}
  /-- Property (b): $T_j \oplus N L = T \oplus N L$ for all $1 \le j \le s$. -/
  directSum_T_tuple_eq :
    ∀ j : Fin s,
      IsDirectSum (T_tuple j : Set (Fin d → ℤ)) (scaleSubgroup N L : Set (Fin d → ℤ))
        ((T : Set (Fin d → ℤ)) + (scaleSubgroup N L : Set (Fin d → ℤ)))
  /-- Property (c):
  $(\tilde C_1, \dots, \tilde C_s) \in \mathrm{Tile}_0(T_1, \dots, T_s; \mathbb{Z}^d)$ iff
  $\biguplus_{j=1}^s \tilde C_j = N \mathbb{Z}^d$ and each $\tilde C_j$ is $N L$-periodic. -/
  mem_tileZero_T_tuple_iff :
    ∀ C_tilde : Fin s → Set (Fin d → ℤ),
      C_tilde ∈ TileZero (fun j ↦ (T_tuple j : Set (Fin d → ℤ))) Set.univ ↔
        Pairwise (Disjoint on C_tilde) ∧
        (⋃ j, C_tilde j) =
          (scaleSubgroup N (⊤ : AddSubgroup (Fin d → ℤ)) : Set (Fin d → ℤ)) ∧
        ∀ j, IsSubgroupPeriodic (scaleSubgroup N L) (C_tilde j)

/-- **Remark 2.1(ii)**: any permutation of $(\tilde C_1, \dots, \tilde C_s)$ in
$\mathrm{Tile}_0(T_1, \dots, T_s; \mathbb{Z}^d)$ remains in
$\mathrm{Tile}_0(T_1, \dots, T_s; \mathbb{Z}^d)$. -/
theorem RigidTileSystem.perm_mem_tileZero {d s : ℕ} {L : AddSubgroup (Fin d → ℤ)}
    (R : RigidTileSystem d s L) {C_tilde : Fin s → Set (Fin d → ℤ)}
    (hC : C_tilde ∈ TileZero (fun j ↦ (R.T_tuple j : Set (Fin d → ℤ))) Set.univ)
    (σ : Equiv.Perm (Fin s)) :
    (fun j ↦ C_tilde (σ j)) ∈ TileZero (fun j ↦ (R.T_tuple j : Set (Fin d → ℤ))) Set.univ := by
  rw [R.mem_tileZero_T_tuple_iff] at hC ⊢
  obtain ⟨hdisj, hunion, hper⟩ := hC
  refine ⟨fun i j hij ↦ hdisj (σ.injective.ne hij), ?_, fun j ↦ hper (σ j)⟩
  rw [← hunion]
  ext x
  simp only [Set.mem_iUnion]
  exact ⟨fun ⟨j, hj⟩ ↦ ⟨σ j, hj⟩, fun ⟨j, hj⟩ ↦ ⟨σ.symm j, by simpa using hj⟩⟩

end Structure

/-! ### Dimension $d = 0$ -/

section DimZero

/-- Rigid tile system in dimension $d = 0$. -/
def rigidTileSystemZero (s : ℕ) (L : AddSubgroup (Fin 0 → ℤ)) :
    RigidTileSystem 0 s L where
  N := 1
  N_pos := Nat.one_pos
  T := {0}
  zero_mem_T := Finset.mem_singleton_self 0
  T_tuple _ := {0}
  zero_mem_T_tuple _ := Finset.mem_singleton_self 0
  tileZero_T_eq := by
    have huniv0 : ∀ A : Set (Fin 0 → ℤ), (0 : Fin 0 → ℤ) ∈ A → A = Set.univ := by
      intro A h0; ext x; rw [Subsingleton.elim x 0]; exact ⟨fun _ ↦ trivial, fun _ ↦ h0⟩
    ext C
    simp only [mem_tileZero_iff, mem_tile_iff, Finset.coe_singleton, Set.mem_singleton_iff]
    constructor
    · rintro ⟨_, _, h0mem⟩
      rw [Set.mem_iUnion, Fin.exists_fin_one] at h0mem
      ext j x
      fin_cases j
      change x ∈ C 0 ↔ x ∈ (scaleSubgroup 1 (⊤ : AddSubgroup (Fin 0 → ℤ)) : Set (Fin 0 → ℤ))
      have hC0 : C 0 = Set.univ := huniv0 (C 0) h0mem
      have htop0 : (scaleSubgroup 1 (⊤ : AddSubgroup (Fin 0 → ℤ)) : Set (Fin 0 → ℤ)) = Set.univ :=
        huniv0 _ (scaleSubgroup 1 ⊤).zero_mem
      rw [hC0, htop0]
    · rintro rfl
      have htop0 : (scaleSubgroup 1 (⊤ : AddSubgroup (Fin 0 → ℤ)) : Set (Fin 0 → ℤ)) = Set.univ :=
        huniv0 _ (scaleSubgroup 1 ⊤).zero_mem
      refine ⟨⟨fun j ↦ ?_, fun i j hij ↦ absurd (Subsingleton.elim i j) hij, ?_⟩,
        fun i j hij ↦ absurd (Subsingleton.elim i j) hij, ?_⟩
      · fin_cases j
        simp only [Set.singleton_add, zero_add, Set.image_id']
        exact isDirectSum_zero_left _
      · ext x; simp [htop0]
      · simp [htop0]
  directSum_T_tuple_eq j := by
    simp only [Finset.coe_singleton, Set.singleton_add, zero_add, Set.image_id']
    exact isDirectSum_zero_left _
  mem_tileZero_T_tuple_iff C_tilde := by
    have huniv0 : ∀ A : Set (Fin 0 → ℤ), (0 : Fin 0 → ℤ) ∈ A → A = Set.univ := by
      intro A h0; ext x; rw [Subsingleton.elim x 0]; exact ⟨fun _ ↦ trivial, fun _ ↦ h0⟩
    have htop0 : (scaleSubgroup 1 (⊤ : AddSubgroup (Fin 0 → ℤ)) : Set (Fin 0 → ℤ)) = Set.univ :=
      huniv0 _ (scaleSubgroup 1 ⊤).zero_mem
    simp only [mem_tileZero_iff, mem_tile_iff, Finset.coe_singleton, Set.singleton_add,
      zero_add, Set.image_id', htop0]
    refine ⟨fun ⟨⟨_, hdisj, hunion⟩, _, _⟩ ↦ ⟨hdisj, hunion, fun j h _ a ha ↦ ?_⟩,
      fun ⟨hdisj, hunion, _⟩ ↦ ⟨⟨fun _ ↦ isDirectSum_zero_left _, hdisj, hunion⟩, hdisj, ?_⟩⟩
    · rw [Subsingleton.elim h 0, add_zero]; exact ha
    · rw [hunion]; trivial

end DimZero

/-! ### 1D Master Tile -/

section DimOneMaster

/-- Auxiliary 1D master tile $T^{(1)}_N = \{0, 1, \dots, N - 1\} \subset \mathbb{Z}$ ($N \ge 4$). -/
def oneDimMasterSet (N : ℕ) : Finset ℤ :=
  (Finset.range N).map ⟨Nat.cast, Nat.cast_injective⟩

theorem mem_oneDimMasterSet_iff {N : ℕ} {x : ℤ} :
    x ∈ oneDimMasterSet N ↔ 0 ≤ x ∧ x ≤ (N : ℤ) - 1 := by
  simp only [oneDimMasterSet, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
  refine ⟨?_, fun ⟨hx0, hxN⟩ ↦ ⟨x.toNat, by omega, Int.toNat_of_nonneg hx0⟩⟩
  rintro ⟨k, hk, rfl⟩
  exact ⟨Nat.cast_nonneg k, by omega⟩

theorem zero_mem_oneDimMasterSet {N : ℕ} (hN : 4 ≤ N) : (0 : ℤ) ∈ oneDimMasterSet N := by
  rw [mem_oneDimMasterSet_iff]; omega

/-- The 1D master tile $T^{(1)}_N$ is a fundamental domain for $N \mathbb{Z}$ ($N \ge 4$). -/
theorem oneDimMasterSet_isFundamentalDomain {N : ℕ} (hN : 4 ≤ N) :
    IsFundamentalDomain (oneDimMasterSet N : Set ℤ) (scaleSubgroup N ⊤) := by
  rw [isFundamentalDomain_def, isDirectSum_iff]
  have hNpos : (0 : ℤ) < N := by omega
  refine ⟨fun _ _ _ _ ↦ Set.mem_univ _, ?_, ?_⟩
  · rintro t₁ ht₁ _ ⟨q₁, _, rfl⟩ t₂ ht₂ _ ⟨q₂, _, rfl⟩ heq
    rw [Finset.mem_coe, mem_oneDimMasterSet_iff] at ht₁ ht₂
    have heq' : t₁ + (N : ℤ) * q₁ = t₂ + (N : ℤ) * q₂ := heq
    have hq : q₁ = q₂ := by
      have hdiff : t₁ - t₂ = (N : ℤ) * (q₂ - q₁) := by linarith
      have : q₂ - q₁ ≤ -1 ∨ q₂ - q₁ = 0 ∨ 1 ≤ q₂ - q₁ := by omega
      rcases this with hlt | heq0 | hgt
      · nlinarith
      · omega
      · nlinarith
    subst hq
    exact ⟨add_right_cancel heq, rfl⟩
  · intro z _
    let q : ℤ := z / (N : ℤ)
    let r : ℤ := z % (N : ℤ)
    have hr0 : 0 ≤ r := Int.emod_nonneg z hNpos.ne'
    have hrN : r < (N : ℤ) := Int.emod_lt_of_pos z hNpos
    have hdiv : r + (N : ℤ) * q = z := Int.emod_add_mul_ediv z (N : ℤ)
    refine ⟨r, ?_, (N : ℤ) * q, ⟨q, trivial, by simp⟩, hdiv⟩
    rw [Finset.mem_coe, mem_oneDimMasterSet_iff]; omega

/-- Rigidity of the 1D master tile: $\mathrm{Tile}_0(T^{(1)}_N; \mathbb{Z}) = \{N \mathbb{Z}\}$
for $N \ge 4$. -/
theorem oneDimMasterSet_tileZero_eq {N : ℕ} (hN : 4 ≤ N) :
    TileZero (fun _ : Fin 1 ↦ (oneDimMasterSet N : Set ℤ)) Set.univ =
      {fun _ : Fin 1 ↦ (scaleSubgroup N (⊤ : AddSubgroup ℤ) : Set ℤ)} := by
  ext C
  constructor
  · intro hC
    rw [mem_tileZero_iff, mem_tile_iff] at hC
    obtain ⟨⟨hds, _, hunion⟩, _, h0mem⟩ := hC
    rw [Set.mem_iUnion, Fin.exists_fin_one] at h0mem
    have huniv : (oneDimMasterSet N : Set ℤ) + C 0 = Set.univ := by
      ext z
      have hz : z ∈ ⋃ j, (oneDimMasterSet N : Set ℤ) + C j := hunion ▸ Set.mem_univ z
      rw [Set.mem_iUnion, Fin.exists_fin_one] at hz
      exact ⟨fun _ ↦ trivial, fun _ ↦ hz⟩
    have hds0 : IsDirectSum (oneDimMasterSet N : Set ℤ) (C 0) Set.univ := by
      rw [← huniv]; exact hds 0
    have huniq := (isDirectSum_iff.mp hds0).2.1
    have h0 : (0 : ℤ) ∈ (oneDimMasterSet N : Set ℤ) := by
      rw [Finset.mem_coe]; exact zero_mem_oneDimMasterSet hN
    have htop : (N : ℤ) - 1 ∈ (oneDimMasterSet N : Set ℤ) := by
      rw [Finset.mem_coe, mem_oneDimMasterSet_iff]; omega
    have hstep_back : ∀ c ∈ C 0, c - (N : ℤ) ∈ C 0 := by
      intro c hc
      have hcov : c - 1 ∈ (oneDimMasterSet N : Set ℤ) + C 0 := by
        rw [huniv]; exact Set.mem_univ _
      obtain ⟨t, ht, d, hd, htd⟩ := hcov
      rw [Finset.mem_coe, mem_oneDimMasterSet_iff] at ht
      by_cases htop_t : t = (N : ℤ) - 1
      · have : d = c - (N : ℤ) := by linarith
        rwa [← this]
      · exfalso
        have htp1 : t + 1 ∈ (oneDimMasterSet N : Set ℤ) := by
          rw [Finset.mem_coe, mem_oneDimMasterSet_iff]; omega
        have heq' : (0 : ℤ) + c = (t + 1) + d := by linarith
        have := (huniq 0 h0 c hc (t + 1) htp1 d hd heq').1
        omega
    have hstep_fwd : ∀ c ∈ C 0, c + (N : ℤ) ∈ C 0 := by
      intro c hc
      have hcov : c + (N : ℤ) ∈ (oneDimMasterSet N : Set ℤ) + C 0 := by
        rw [huniv]; exact Set.mem_univ _
      obtain ⟨t, ht, d, hd, htd⟩ := hcov
      rw [Finset.mem_coe, mem_oneDimMasterSet_iff] at ht
      by_cases ht0 : t = 0
      · have : d = c + (N : ℤ) := by linarith
        rwa [← this]
      · exfalso
        have htm1 : t - 1 ∈ (oneDimMasterSet N : Set ℤ) := by
          rw [Finset.mem_coe, mem_oneDimMasterSet_iff]; omega
        have heq' : ((N : ℤ) - 1) + c = (t - 1) + d := by linarith
        have := (huniq ((N : ℤ) - 1) htop c hc (t - 1) htm1 d hd heq').1
        omega
    have hper : IsSubgroupPeriodic (scaleSubgroup N ⊤) (C 0) := by
      rintro _ ⟨q, -, rfl⟩ c hc
      change c + (N : ℤ) * q ∈ C 0
      induction q using Int.induction_on generalizing c with
      | zero => simpa using hc
      | succ n ih =>
        have h1 : c + (N : ℤ) * (n + 1) = (c + (N : ℤ) * n) + (N : ℤ) := by ring
        rw [h1]; exact hstep_fwd _ (ih c hc)
      | pred n ih =>
        have h1 : c + (N : ℤ) * (-↑n - 1) = (c + (N : ℤ) * (-↑n)) - (N : ℤ) := by ring
        rw [h1]; exact hstep_back _ (ih c hc)
    have hC0 : C 0 = (scaleSubgroup N (⊤ : AddSubgroup ℤ) : Set ℤ) := by
      ext x
      constructor
      · intro hx
        obtain ⟨t, ht, y, hy, hty⟩ :=
          (isDirectSum_iff.mp (oneDimMasterSet_isFundamentalDomain hN)).2.2 x (Set.mem_univ x)
        have hx' : t + y ∈ C 0 := hty ▸ hx
        have hy' : y ∈ (scaleSubgroup N (⊤ : AddSubgroup ℤ) : Set ℤ) := hy
        have hyneg : -y ∈ (scaleSubgroup N (⊤ : AddSubgroup ℤ) : Set ℤ) :=
          (scaleSubgroup N (⊤ : AddSubgroup ℤ)).neg_mem hy'
        have htC : t ∈ C 0 := by simpa using hper (-y) hyneg (t + y) hx'
        have hty' : t + 0 = 0 + t := by ring
        have heq := ((isDirectSum_iff.mp hds0).2.1 t ht 0 h0mem 0 h0 t htC hty').1
        subst heq
        rw [← hty]
        simpa using hy'
      · intro hx
        simpa using hper x hx 0 h0mem
    rw [Set.mem_singleton_iff]
    ext j x
    fin_cases j
    simp [hC0]
  · rintro rfl
    rw [mem_tileZero_iff, mem_tile_iff]
    have hfd := oneDimMasterSet_isFundamentalDomain hN
    refine ⟨⟨fun j ↦ ?_, fun i j hij ↦ absurd (Subsingleton.elim i j) hij, ?_⟩,
      fun i j hij ↦ absurd (Subsingleton.elim i j) hij, ?_⟩
    · fin_cases j
      rw [hfd.add_eq]
      exact hfd
    · ext x
      simp only [Set.mem_iUnion, Fin.exists_fin_one, Set.mem_univ, iff_true]
      have h := hfd.add_eq
      rw [h]
      exact Set.mem_univ x
    · simp only [Set.mem_iUnion, Fin.exists_fin_one]
      exact (scaleSubgroup N ⊤).zero_mem

end DimOneMaster

end Papers.arxiv_2211_07140
