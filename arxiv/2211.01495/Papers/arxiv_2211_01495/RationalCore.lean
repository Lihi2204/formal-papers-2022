/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Connor Albright, Kimberly P. Hadaway, Ari
   Holcombe Pomerance, Joel Jeffries, Kate J. Lorenzen, Abigail K. Nix, "On the Edge Derivative
   of the Normalized Laplacian with Applications to Kemeny's Constant", arXiv:2211.01495v2,
   https://arxiv.org/abs/2211.01495. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SpectralPseudoinverse
public import PaperLib.Combinatorics.ElectricalNetwork.KemenyPerturbation

import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.Data.Rat.Cast.Defs
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Integer-Core Verification Helpers for Concrete Graph Spectra and Kemeny Derivatives

Paper-internal verification utilities for concrete finite simple graphs in `arXiv:2211.01495v2`:

1. `simple_spectrum_of_eigenvectors`: deduces orthogonality, simplicity (`finrank = 1`),
   exact sorted eigenvalue indexing `eigenvalues₀`, and full spectrum characterization from `n`
   strictly decreasing eigenvalues with explicit nonzero eigenvectors of `G.normLapMatrix`.
2. `hermitianPseudoInverse_normLapMatrix_eq_of_intCore`, `kemenyConstant_eq_of_intCore`,
   `kbounds_lower_eq_of_intCore`, and `kemenyEdgeDeriv_singleton_eq_of_intCore`: verify exact
   Moore–Penrose pseudoinverses, Kemeny constants, Theorem `kbounds` lower bounds, and
   singleton Kemeny edge derivatives purely via exact integer matrix identities, avoiding
   irrational degree square roots and eigenvalue root-finding on large concrete examples.

## Main declarations

- `Papers.arxiv_2211_01495.simple_spectrum_of_eigenvectors`
- `Papers.arxiv_2211_01495.hermitianPseudoInverse_normLapMatrix_eq_of_intCore`
- `Papers.arxiv_2211_01495.kemenyConstant_eq_of_intCore`
- `Papers.arxiv_2211_01495.kbounds_lower_eq_of_intCore`
- `Papers.arxiv_2211_01495.kemenyEdgeDeriv_singleton_eq_of_intCore`
-/

public section

noncomputable section

open Finset Matrix
open scoped InnerProductSpace

namespace Papers.arxiv_2211_01495

/-! ### 1. Finite Simple-Spectrum Verification from Explicit Antitone Eigenvectors -/

private lemma strictMono_fin_eq_id {n : ℕ} {g : Fin n → Fin n} (hg : StrictMono g) :
    ∀ i : Fin n, g i = i := by
  have hge : ∀ (m : ℕ) (hm : m < n), m ≤ (g ⟨m, hm⟩).1 := by
    intro m
    induction m with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have hk' : k < n := Nat.lt_of_succ_lt hk
      have hlt : (g ⟨k, hk'⟩).1 < (g ⟨k + 1, hk⟩).1 :=
        hg (show (⟨k, hk'⟩ : Fin n) < ⟨k + 1, hk⟩ by simp)
      exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (ih hk') hlt)
  have hle : ∀ (d m : ℕ) (hm : m < n), n - 1 - m = d → (g ⟨m, hm⟩).1 ≤ m := by
    intro d
    induction d with
    | zero =>
      intro m hm hd
      have hm_eq : m = n - 1 := by omega
      have hlt := (g ⟨m, hm⟩).2
      omega
    | succ d ih =>
      intro m hm hd
      have hm1 : m + 1 < n := by omega
      have h1 : (g ⟨m + 1, hm1⟩).1 ≤ m + 1 := ih (m + 1) hm1 (by omega)
      have hlt : (g ⟨m, hm⟩).1 < (g ⟨m + 1, hm1⟩).1 :=
        hg (show (⟨m, hm⟩ : Fin n) < ⟨m + 1, hm1⟩ by simp)
      omega
  intro i
  exact Fin.ext (Nat.le_antisymm (hle (n - 1 - i.1) i.1 i.2 rfl) (hge i.1 i.2))

/-- Certifies orthogonality, simplicity (`finrank = 1`), exact sorted `eigenvalues₀`, and the
complete spectrum of `G.normLapMatrix` from `n` strictly decreasing eigenvalues with explicit
nonzero eigenvectors. -/
theorem simple_spectrum_of_eigenvectors {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (μ : Fin n → ℝ) (hanti : StrictAnti μ)
    (v : Fin n → EuclideanSpace ℝ (Fin n)) (hv_ne : ∀ i, v i ≠ 0)
    (hv_eig : ∀ i, G.normLapMatrix.toEuclideanLin (v i) = μ i • v i) :
    (∀ i j : Fin n, i ≠ j → ⟪v i, v j⟫_ℝ = 0) ∧
    (∀ i : Fin n,
      Module.finrank ℝ (Module.End.eigenspace G.normLapMatrix.toEuclideanLin (μ i)) = 1) ∧
    (∀ i : Fin n,
      G.isHermitian_normLapMatrix.eigenvalues₀ (finCongr (Fintype.card_fin n).symm i) = μ i) ∧
    (∀ x : ℝ, Module.End.eigenspace G.normLapMatrix.toEuclideanLin x ≠ ⊥ ↔
      x ∈ Set.range μ) := by
  let hH := G.isHermitian_normLapMatrix
  let T := G.normLapMatrix.toEuclideanLin
  have hsymm := Matrix.isSymmetric_toEuclideanLin_iff.mpr hH
  have horth : ∀ i j : Fin n, i ≠ j → ⟪v i, v j⟫_ℝ = 0 := by
    intro i j hij
    have hmul : (μ i - μ j) * ⟪v i, v j⟫_ℝ = 0 := by
      calc (μ i - μ j) * ⟪v i, v j⟫_ℝ
          = ⟪μ i • v i, v j⟫_ℝ - ⟪v i, μ j • v j⟫_ℝ := by
              rw [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]; ring
        _ = ⟪T (v i), v j⟫_ℝ - ⟪v i, T (v j)⟫_ℝ := by rw [hv_eig i, hv_eig j]
        _ = 0 := by rw [hsymm (v i) (v j), sub_self]
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr (hanti.injective.ne hij))
  let F : Fin n → Finset (Fin (Fintype.card (Fin n))) := fun i ↦
    Finset.univ.filter fun k ↦ hH.eigenvalues₀ k = μ i
  have hF_eq : ∀ i : Fin n,
      (F i).card = Module.finrank ℝ (Module.End.eigenspace T (μ i)) := fun i ↦
    G.card_filter_eigenvalues₀_normLapMatrix_eq_finrank_eigenspace (μ i)
  have hF_ge : ∀ i : Fin n, 1 ≤ (F i).card := by
    intro i
    rw [hF_eq i]
    have hmem : v i ∈ Module.End.eigenspace T (μ i) :=
      Module.End.mem_eigenspace_iff.mpr (hv_eig i)
    have hne_bot : Module.End.eigenspace T (μ i) ≠ ⊥ :=
      (Submodule.ne_bot_iff _).mpr ⟨v i, hmem, hv_ne i⟩
    exact Nat.pos_of_ne_zero fun h0 ↦ hne_bot (Submodule.finrank_eq_zero.mp h0)
  have hdisj : ∀ i ∈ (Finset.univ : Finset (Fin n)), ∀ j ∈ (Finset.univ : Finset (Fin n)),
      i ≠ j → Disjoint (F i) (F j) := by
    intro i _ j _ hij
    exact Finset.disjoint_left.mpr fun k hki hkj ↦ hanti.injective.ne hij
      ((Finset.mem_filter.mp hki).2.symm.trans (Finset.mem_filter.mp hkj).2)
  have hsum_le : ∑ i : Fin n, (F i).card ≤ n := by
    rw [← Finset.card_biUnion hdisj]
    exact (Finset.card_le_univ _).trans (by simp)
  have hF_one : ∀ i : Fin n, (F i).card = 1 := by
    intro i
    by_contra hne
    have hgt : 1 < (F i).card := Nat.lt_of_le_of_ne (hF_ge i) (Ne.symm hne)
    have hsum_lt : ∑ _j : Fin n, 1 < ∑ j : Fin n, (F j).card :=
      Finset.sum_lt_sum (fun j _ ↦ hF_ge j) ⟨i, Finset.mem_univ i, hgt⟩
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
      at hsum_lt
    omega
  have hfinrank : ∀ i : Fin n, Module.finrank ℝ (Module.End.eigenspace T (μ i)) = 1 :=
    fun i ↦ (hF_eq i).symm.trans (hF_one i)
  let c : Fin n ≃ Fin (Fintype.card (Fin n)) := finCongr (Fintype.card_fin n).symm
  have hex_k : ∀ i : Fin n, ∃ k : Fin (Fintype.card (Fin n)), k ∈ F i := fun i ↦
    Finset.card_pos.mp (by rw [hF_one i]; omega)
  let g : Fin n → Fin n := fun i ↦ c.symm (Classical.choose (hex_k i))
  have hg_ev : ∀ i : Fin n, hH.eigenvalues₀ (c (g i)) = μ i := by
    intro i
    have hmem := Classical.choose_spec (hex_k i)
    simpa [g, F] using (Finset.mem_filter.mp hmem).2
  have hg_mono : StrictMono g := by
    intro i j hij
    have hlt : hH.eigenvalues₀ (c (g j)) < hH.eigenvalues₀ (c (g i)) := by
      rw [hg_ev i, hg_ev j]; exact hanti hij
    by_contra hle
    have hle' : c (g j) ≤ c (g i) := by
      rw [Fin.le_iff_val_le_val]
      simpa [c] using not_lt.mp hle
    linarith [hH.eigenvalues₀_antitone hle']
  have hev₀ : ∀ i : Fin n, hH.eigenvalues₀ (c i) = μ i := by
    intro i
    have hgi : g i = i := strictMono_fin_eq_id hg_mono i
    simpa [hgi] using hg_ev i
  have hspec : ∀ x : ℝ, Module.End.eigenspace T x ≠ ⊥ ↔ x ∈ Set.range μ := by
    intro x
    constructor
    · intro hne_bot
      have hpos : 0 < (Finset.univ.filter fun k ↦ hH.eigenvalues₀ k = x).card := by
        rw [G.card_filter_eigenvalues₀_normLapMatrix_eq_finrank_eigenspace x]
        exact Nat.pos_of_ne_zero fun h0 ↦ hne_bot (Submodule.finrank_eq_zero.mp h0)
      obtain ⟨k, hk⟩ := Finset.card_pos.mp hpos
      have hkx : hH.eigenvalues₀ k = x := (Finset.mem_filter.mp hk).2
      refine ⟨c.symm k, ?_⟩
      rw [← hev₀ (c.symm k), c.apply_symm_apply, hkx]
    · rintro ⟨i, rfl⟩
      intro hbot
      have h0 : Module.finrank ℝ (Module.End.eigenspace T (μ i)) = 0 := by simp [hbot]
      linarith [hfinrank i]
  exact ⟨horth, hfinrank, hev₀, hspec⟩

/-! ### 2. Integer-Core Moore–Penrose Pseudoinverse, Kemeny Constant, and Derivatives -/

section IntCore

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
private lemma degree_pos_of_connected_nontrivial {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) [Nontrivial V] (u : V) : 0 < G.degree u := by
  obtain ⟨v, huv⟩ := exists_ne u
  obtain ⟨w⟩ := hconn.preconnected u v
  cases w with
  | nil => exact absurd rfl huv
  | @cons _ w' _ hadj _ =>
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨w', (G.mem_neighborFinset u w').mpr hadj⟩

private lemma sqrtDeg_identities (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ u : V, 0 < G.degree u) :
    G.sqrtDegMatrix * G.invSqrtDegMatrix = 1 ∧
    G.invSqrtDegMatrix * G.sqrtDegMatrix = 1 ∧
    G.sqrtDegMatrix * G.sqrtDegMatrix = Matrix.diagonal (fun u ↦ (G.degree u : ℝ)) := by
  have hd_ne : ∀ u : V, G.degree u ≠ 0 := fun u ↦ (hdeg u).ne'
  refine ⟨?_, ?_, ?_⟩
  · rw [G.sqrtDegMatrix_mul_invSqrtDegMatrix]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [hd_ne i]
    · simp [hij]
  · rw [G.invSqrtDegMatrix_mul_sqrtDegMatrix]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [hd_ne i]
    · simp [hij]
  · rw [G.sqrtDegMatrix_def, Matrix.diagonal_mul_diagonal]
    congr 1; ext u; exact Real.mul_self_sqrt (Nat.cast_nonneg _)

/-- Certifies `G.normLapMatrix.hermitianPseudoInverse` from a scaled symmetric integer matrix `M`
(`q⁻¹ • M`) satisfying `M *ᵥ d = 0` and `(L * M) * Sdeg = q * (Sdeg • I - P_d)`.
-/
theorem hermitianPseudoInverse_normLapMatrix_eq_of_intCore
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ u : V, 0 < G.degree u)
    (M : Matrix V V ℤ) (q : ℕ) (hq : 0 < q) (hMsymm : M.IsSymm)
    (hMdeg : ∀ u : V, ∑ w : V, M u w * (G.degree w : ℤ) = 0)
    (hLM : ∀ u v : V,
      ((G.degree u : ℤ) * M u v - ∑ w ∈ G.neighborFinset u, M w v) *
        (∑ w : V, (G.degree w : ℤ)) =
      (q : ℤ) * ((if u = v then ∑ w : V, (G.degree w : ℤ) else 0) - (G.degree u : ℤ))) :
    G.normLapMatrix.hermitianPseudoInverse =
      (q : ℝ)⁻¹ • (G.sqrtDegMatrix * M.map Int.cast * G.sqrtDegMatrix) := by
  by_cases hne : IsEmpty V
  · exact Subsingleton.elim _ _
  rw [not_isEmpty_iff] at hne
  obtain ⟨hSSinv, hSinvS, _⟩ := sqrtDeg_identities G hdeg
  let S := G.sqrtDegMatrix
  let Sinv := G.invSqrtDegMatrix
  let L := G.lapMatrix ℝ
  let X : Matrix V V ℝ := (q : ℝ)⁻¹ • M.map Int.cast
  let D := S * X * S
  let sumDeg : ℝ := ∑ w : V, (G.degree w : ℝ)
  have hsum_pos : 0 < sumDeg := by
    obtain ⟨v₀⟩ := hne
    exact Finset.sum_pos' (fun w _ ↦ Nat.cast_nonneg _)
      ⟨v₀, Finset.mem_univ v₀, Nat.cast_pos.mpr (hdeg v₀)⟩
  have hsum_ne : sumDeg ≠ 0 := hsum_pos.ne'
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  let P : Matrix V V ℝ := Matrix.of fun u _ ↦ (G.degree u : ℝ) / sumDeg
  have hA : G.normLapMatrix = Sinv * L * Sinv :=
    G.normLapMatrix_eq_invSqrtDegMatrix_mul_lapMatrix_mul
  have hLX : L * X = 1 - P := by
    ext u v
    have hmul : (L * X) u v =
        (q : ℝ)⁻¹ * ((G.degree u : ℝ) * (M u v : ℝ) -
          ∑ w ∈ G.neighborFinset u, (M w v : ℝ)) := by
      rw [Matrix.mul_apply]
      calc ∑ w : V, L u w * ((q : ℝ)⁻¹ * (M w v : ℝ))
          = (q : ℝ)⁻¹ * ∑ w : V, L u w * (M w v : ℝ) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ ↦ by ring
        _ = (q : ℝ)⁻¹ * ((G.lapMatrix ℝ *ᵥ fun w ↦ (M w v : ℝ)) u) := rfl
        _ = (q : ℝ)⁻¹ * ((G.degree u : ℝ) * (M u v : ℝ) -
              ∑ w ∈ G.neighborFinset u, (M w v : ℝ)) := by
              rw [G.lapMatrix_mulVec_apply]
    have hLM_r : ((G.degree u : ℝ) * (M u v : ℝ) -
        ∑ w ∈ G.neighborFinset u, (M w v : ℝ)) * sumDeg =
        (q : ℝ) * ((if u = v then sumDeg else 0) - (G.degree u : ℝ)) := by
      have hc := congrArg (Int.cast (R := ℝ)) (hLM u v)
      simpa [sumDeg] using hc
    dsimp only [P]
    rw [hmul, Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply]
    by_cases huv : u = v
    · simp only [huv, ↓reduceIte] at hLM_r ⊢
      field_simp [hq_ne, hsum_ne]
      nlinarith [hLM_r]
    · simp only [huv, ↓reduceIte] at hLM_r ⊢
      field_simp [hq_ne, hsum_ne]
      nlinarith [hLM_r]
  have hPL : P * L = 0 := by
    ext u v
    rw [Matrix.mul_apply, Matrix.zero_apply]
    have hcol : ∑ w : V, L w v = 0 := by
      have hsym : ∀ w : V, L w v = L v w := fun w ↦ by
        dsimp only [L]
        exact (congrFun (congrFun (SimpleGraph.isSymm_lapMatrix ℝ G).eq w) v).symm
      simp_rw [hsym]
      have hone := congrFun (G.lapMatrix_mulVec_one_eq_zero (R := ℝ)) v
      simpa [Matrix.mulVec, dotProduct] using hone
    calc ∑ w : V, ((G.degree u : ℝ) / sumDeg) * L w v
        = ((G.degree u : ℝ) / sumDeg) * ∑ w : V, L w v := (Finset.mul_sum _ _ _).symm
      _ = 0 := by rw [hcol, mul_zero]
  have hLXL : L * X * L = L := by
    rw [hLX, Matrix.sub_mul, Matrix.one_mul, hPL, sub_zero]
  have hXP : X * P = 0 := by
    ext u v
    rw [Matrix.mul_apply, Matrix.zero_apply]
    have hMdeg_r : ∑ w : V, (M u w : ℝ) * (G.degree w : ℝ) = 0 := by
      have hc := congrArg (Int.cast (R := ℝ)) (hMdeg u)
      simpa using hc
    calc ∑ w : V, ((q : ℝ)⁻¹ * (M u w : ℝ)) * ((G.degree w : ℝ) / sumDeg)
        = ((q : ℝ)⁻¹ / sumDeg) * ∑ w : V, (M u w : ℝ) * (G.degree w : ℝ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ ↦ by ring
      _ = 0 := by rw [hMdeg_r, mul_zero]
  have hXLX : X * L * X = X := by
    rw [Matrix.mul_assoc, hLX, Matrix.mul_sub, Matrix.mul_one, hXP, sub_zero]
  have h1 : G.normLapMatrix * D * G.normLapMatrix = G.normLapMatrix := by
    calc G.normLapMatrix * D * G.normLapMatrix
        = Sinv * L * (Sinv * S) * X * (S * Sinv) * L * Sinv := by
            rw [hA]; dsimp only [D]; simp only [Matrix.mul_assoc]
      _ = Sinv * (L * X * L) * Sinv := by
            rw [hSinvS, hSSinv]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = G.normLapMatrix := by rw [hLXL, ← hA]
  have h2 : D * G.normLapMatrix * D = D := by
    calc D * G.normLapMatrix * D
        = S * X * (S * Sinv) * L * (Sinv * S) * X * S := by
            rw [hA]; dsimp only [D]; simp only [Matrix.mul_assoc]
      _ = S * (X * L * X) * S := by
            rw [hSSinv, hSinvS]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = D := by rw [hXLX]
  have hAD_symm_entry : ∀ u v : V,
      (G.normLapMatrix * D) u v =
        (if u = v then 1 else 0) -
          Real.sqrt (G.degree u) * Real.sqrt (G.degree v) / sumDeg := by
    intro u v
    have hmul : G.normLapMatrix * D = Sinv * (1 - P) * S := by
      calc G.normLapMatrix * D
          = Sinv * L * (Sinv * S) * X * S := by
              rw [hA]; dsimp only [D]; simp only [Matrix.mul_assoc]
        _ = Sinv * (L * X) * S := by rw [hSinvS]; simp only [Matrix.mul_one, Matrix.mul_assoc]
        _ = Sinv * (1 - P) * S := by rw [hLX]
    rw [hmul]
    dsimp only [Sinv, S, P]
    rw [G.invSqrtDegMatrix_def, G.sqrtDegMatrix_def, Matrix.mul_diagonal, Matrix.diagonal_mul]
    rw [Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply]
    have hdu : 0 < (G.degree u : ℝ) := Nat.cast_pos.mpr (hdeg u)
    have hsu_ne : Real.sqrt (G.degree u) ≠ 0 := (Real.sqrt_pos.mpr hdu).ne'
    have hsu_sq' : Real.sqrt (G.degree u) ^ 2 = (G.degree u : ℝ) := Real.sq_sqrt hdu.le
    by_cases huv : u = v
    · subst huv
      simp only [↓reduceIte]
      field_simp [hsu_ne, hsum_ne]
      rw [hsu_sq']
    · simp only [huv, ↓reduceIte, zero_sub]
      field_simp [hsu_ne, hsum_ne]
      rw [hsu_sq']
  have hAD_isSymm : (G.normLapMatrix * D).IsSymm := by
    ext u v
    rw [Matrix.transpose_apply, hAD_symm_entry v u, hAD_symm_entry u v]
    simp only [eq_comm, mul_comm (Real.sqrt (G.degree v))]
  have hX_isSymm : X.IsSymm := by
    ext u v
    simp only [X, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply]
    have hmuv : M v u = M u v := congrFun (congrFun hMsymm.eq u) v
    rw [hmuv]
  have hD_isSymm : D.IsSymm := by
    ext u v
    rw [Matrix.transpose_apply]
    have htr : D.transpose = D := by
      dsimp only [D, S]
      rw [Matrix.transpose_mul, Matrix.transpose_mul, G.isSymm_sqrtDegMatrix.eq,
        hX_isSymm.eq, Matrix.mul_assoc]
    exact congrFun (congrFun htr u) v
  have hDA_eq_AD : D * G.normLapMatrix = G.normLapMatrix * D := by
    have h1' : (G.normLapMatrix * D).transpose = D * G.normLapMatrix := by
      rw [Matrix.transpose_mul, hD_isSymm.eq, G.isSymm_normLapMatrix.eq]
    rw [← h1', hAD_isSymm.eq]
  have hAD_herm : (G.normLapMatrix * D).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hAD_isSymm.eq]
  have hDA_herm : (D * G.normLapMatrix).IsHermitian := by rwa [hDA_eq_AD]
  have hpinv := Matrix.eq_hermitianPseudoInverse_of_penrose G.isHermitian_normLapMatrix
    h1 h2 hAD_herm hDA_herm
  have hD_eq : D = (q : ℝ)⁻¹ • (S * M.map Int.cast * S) := by
    dsimp only [D, X]
    rw [Matrix.mul_smul, Matrix.smul_mul]
  exact hD_eq ▸ hpinv.symm

/-- Evaluates `G.kemenyConstant = (k : ℝ)` via the trace `∑ u, deg(u) * M_{uu} / q`. -/
theorem kemenyConstant_eq_of_intCore
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) [Nontrivial V]
    (M : Matrix V V ℤ) (q : ℕ) (hq : 0 < q) (hMsymm : M.IsSymm)
    (hMdeg : ∀ u : V, ∑ w : V, M u w * (G.degree w : ℤ) = 0)
    (hLM : ∀ u v : V,
      ((G.degree u : ℤ) * M u v - ∑ w ∈ G.neighborFinset u, M w v) *
        (∑ w : V, (G.degree w : ℤ)) =
      (q : ℤ) * ((if u = v then ∑ w : V, (G.degree w : ℤ) else 0) - (G.degree u : ℤ)))
    (k : ℚ) (hk : (∑ u : V, (G.degree u : ℤ) * M u u) * (k.den : ℤ) = k.num * (q : ℤ)) :
    G.kemenyConstant = (k : ℝ) := by
  have hdeg := degree_pos_of_connected_nontrivial hconn
  obtain ⟨_, _, hSS⟩ := sqrtDeg_identities G hdeg
  have hpinv := hermitianPseudoInverse_normLapMatrix_eq_of_intCore G hdeg M q hq hMsymm hMdeg hLM
  have htr_diag : (Matrix.diagonal (fun u : V ↦ (G.degree u : ℝ)) * M.map Int.cast).trace =
      ∑ u : V, (G.degree u : ℝ) * (M u u : ℝ) := by
    rw [Matrix.trace]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.diagonal_mul, Matrix.map_apply]
  rw [G.kemenyConstant_eq_trace_hermitianPseudoInverse_normLapMatrix hconn, hpinv,
    Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm _ G.sqrtDegMatrix,
    ← Matrix.mul_assoc, hSS, htr_diag]
  have htr_r : (∑ u : V, (G.degree u : ℝ) * (M u u : ℝ)) * (k.den : ℝ) = (k.num : ℝ) * (q : ℝ) := by
    have hc := congrArg (Int.cast (R := ℝ)) hk
    simpa using hc
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hden_ne : (k.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.den_nz
  rw [← Rat.num_div_den k, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
  field_simp [hq_ne, hden_ne]
  linarith [htr_r]

/-- Evaluates the Theorem `kbounds` spectral lower bound
`(∑_{λ ≠ 0} -2 / λ^2) + G.kemenyConstant = (lb : ℝ)` via the integer Frobenius core
`tr((D * M)^2)`. -/
theorem kbounds_lower_eq_of_intCore
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) [Nontrivial V]
    (M : Matrix V V ℤ) (q : ℕ) (hq : 0 < q) (hMsymm : M.IsSymm)
    (hMdeg : ∀ u : V, ∑ w : V, M u w * (G.degree w : ℤ) = 0)
    (hLM : ∀ u v : V,
      ((G.degree u : ℤ) * M u v - ∑ w ∈ G.neighborFinset u, M w v) *
        (∑ w : V, (G.degree w : ℤ)) =
      (q : ℤ) * ((if u = v then ∑ w : V, (G.degree w : ℤ) else 0) - (G.degree u : ℤ)))
    (lb : ℚ)
    (hlb : ((q : ℤ) * ∑ u : V, (G.degree u : ℤ) * M u u -
        2 * ∑ u : V, ∑ v : V, (G.degree u : ℤ) * (G.degree v : ℤ) * M u v ^ 2) * (lb.den : ℤ) =
      lb.num * (q : ℤ) ^ 2) :
    (∑ i ∈ Finset.univ.filter
        (fun i : Fin (Fintype.card V) ↦ G.isHermitian_normLapMatrix.eigenvalues₀ i ≠ 0),
      (-2 : ℝ) / (G.isHermitian_normLapMatrix.eigenvalues₀ i) ^ 2) + G.kemenyConstant =
      (lb : ℝ) := by
  have hdeg := degree_pos_of_connected_nontrivial hconn
  obtain ⟨_, _, hSS⟩ := sqrtDeg_identities G hdeg
  have hpinv := hermitianPseudoInverse_normLapMatrix_eq_of_intCore G hdeg M q hq hMsymm hMdeg hLM
  let hH := G.isHermitian_normLapMatrix
  have hcont : ContinuousOn (fun x : ℝ ↦ x⁻¹) (spectrum ℝ G.normLapMatrix) :=
    G.normLapMatrix.finite_real_spectrum.continuousOn _
  have hcfc_sq : cfc (fun x : ℝ ↦ x⁻¹ ^ 2) G.normLapMatrix =
      G.normLapMatrix.hermitianPseudoInverse ^ 2 := by
    rw [sq, Matrix.hermitianPseudoInverse_def,
      ← cfc_mul (fun x : ℝ ↦ x⁻¹) (fun x : ℝ ↦ x⁻¹) G.normLapMatrix hcont hcont]
    exact cfc_congr fun x _ ↦ by ring
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  have hsum_sq : (∑ i ∈ Finset.univ.filter (fun i : Fin (Fintype.card V) ↦ hH.eigenvalues₀ i ≠ 0),
      (-2 : ℝ) / (hH.eigenvalues₀ i) ^ 2) =
      (-2 : ℝ) * (G.normLapMatrix.hermitianPseudoInverse ^ 2).trace := by
    rw [← hcfc_sq, hH.trace_cfc, Finset.mul_sum, Finset.sum_filter]
    have heq := Fintype.sum_equiv e.symm
      (fun j ↦ (-2 : ℝ) * (hH.eigenvalues j)⁻¹ ^ 2)
      (fun i ↦ if hH.eigenvalues₀ i ≠ 0 then (-2 : ℝ) / (hH.eigenvalues₀ i) ^ 2 else 0)
      fun j ↦ by
        have hv := hH.eigenvalues_apply_equivOfCardEq (e.symm j)
        rw [e.apply_symm_apply] at hv
        rw [hv]
        by_cases h0 : hH.eigenvalues₀ (e.symm j) = 0
        · simp [h0]
        · simp only [h0, ne_eq, not_false_eq_true, ↓reduceIte]; ring
    exact heq.symm
  have htr_sq : (G.normLapMatrix.hermitianPseudoInverse ^ 2).trace =
      ((q : ℝ) ^ 2)⁻¹ *
        ∑ u : V, ∑ v : V, (G.degree u : ℝ) * (G.degree v : ℝ) * (M u v : ℝ) ^ 2 := by
    rw [sq, hpinv, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul,
      ← mul_inv, ← sq]
    congr 1
    let S := G.sqrtDegMatrix
    let MR : Matrix V V ℝ := M.map Int.cast
    let Dg : Matrix V V ℝ := Matrix.diagonal fun u ↦ (G.degree u : ℝ)
    have hcyc : ((S * MR * S) * (S * MR * S)).trace = ((Dg * MR) * (Dg * MR)).trace := by
      calc ((S * MR * S) * (S * MR * S)).trace
          = (S * ((MR * (S * S) * MR) * S)).trace := by simp only [Matrix.mul_assoc]
        _ = ((MR * (S * S) * MR) * (S * S)).trace := by
            rw [Matrix.trace_mul_comm S]; simp only [Matrix.mul_assoc]
        _ = ((MR * Dg * MR) * Dg).trace := by rw [hSS]
        _ = ((Dg * MR) * (Dg * MR)).trace := by
            rw [Matrix.trace_mul_comm (MR * Dg * MR) Dg]; simp only [Matrix.mul_assoc]
    rw [hcyc, Matrix.trace]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hDuv : (Dg * MR) u v = (G.degree u : ℝ) * (M u v : ℝ) := by
      simp [Dg, MR, Matrix.diagonal_mul]
    have hDvu : (Dg * MR) v u = (G.degree v : ℝ) * (M u v : ℝ) := by
      simp [Dg, MR, Matrix.diagonal_mul, (congrFun (congrFun hMsymm.eq v) u).symm]
    rw [hDuv, hDvu]; ring
  have htr_r : (∑ u : V, (G.degree u : ℝ) * (M u u : ℝ)) =
      (q : ℝ) * G.kemenyConstant := by
    have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
    rw [G.kemenyConstant_eq_trace_hermitianPseudoInverse_normLapMatrix hconn, hpinv,
      Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm _ G.sqrtDegMatrix,
      ← Matrix.mul_assoc, hSS]
    have htr_diag : (Matrix.diagonal (fun u : V ↦ (G.degree u : ℝ)) * M.map Int.cast).trace =
        ∑ u : V, (G.degree u : ℝ) * (M u u : ℝ) := by
      rw [Matrix.trace]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Matrix.diag_apply, Matrix.diagonal_mul, Matrix.map_apply]
    rw [htr_diag, ← mul_assoc, mul_inv_cancel₀ hq_ne, one_mul]
  rw [hsum_sq, htr_sq]
  have hlb_r :
      ((q : ℝ) * ∑ u : V, (G.degree u : ℝ) * (M u u : ℝ) -
        2 * ∑ u : V, ∑ v : V, (G.degree u : ℝ) * (G.degree v : ℝ) * (M u v : ℝ) ^ 2) *
          (lb.den : ℝ) =
        (lb.num : ℝ) * (q : ℝ) ^ 2 := by
    have hc := congrArg (Int.cast (R := ℝ)) hlb
    simpa using hc
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hden_ne : (lb.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr lb.den_nz
  rw [← Rat.num_div_den lb, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
  field_simp [hq_ne, hden_ne]
  have hq_k : (q : ℝ) ^ 2 * G.kemenyConstant =
      (q : ℝ) * ∑ u : V, (G.degree u : ℝ) * (M u u : ℝ) := by
    rw [htr_r]; ring
  rw [hq_k]
  linarith [hlb_r]

/-- Evaluates `G.kemenyEdgeDeriv {s(x, y)} = (c : ℝ)` via the integer core `M` and local
neighbor sums of `Y = M * diag(deg) * M` around `x` and `y`. -/
theorem kemenyEdgeDeriv_singleton_eq_of_intCore
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ u : V, 0 < G.degree u)
    (M : Matrix V V ℤ) (q : ℕ) (hq : 0 < q) (hMsymm : M.IsSymm)
    (hMdeg : ∀ u : V, ∑ w : V, M u w * (G.degree w : ℤ) = 0)
    (hLM : ∀ u v : V,
      ((G.degree u : ℤ) * M u v - ∑ w ∈ G.neighborFinset u, M w v) *
        (∑ w : V, (G.degree w : ℤ)) =
      (q : ℤ) * ((if u = v then ∑ w : V, (G.degree w : ℤ) else 0) - (G.degree u : ℤ)))
    {x y : V} (hxy : x ≠ y) (c : ℚ)
    (hval : (2 * (G.degree x : ℤ) * (G.degree y : ℤ) *
          (∑ w : V, M x w * (G.degree w : ℤ) * M w y) -
        (G.degree y : ℤ) * ∑ u ∈ G.neighborFinset x, ∑ w : V, M u w * (G.degree w : ℤ) * M w x -
        (G.degree x : ℤ) * ∑ u ∈ G.neighborFinset y, ∑ w : V, M u w * (G.degree w : ℤ) * M w y) *
          (c.den : ℤ) =
      c.num * (q : ℤ) ^ 2 * (G.degree x : ℤ) * (G.degree y : ℤ)) :
    G.kemenyEdgeDeriv {s(x, y)} = (c : ℝ) := by
  obtain ⟨_, _, hSS⟩ := sqrtDeg_identities G hdeg
  have hpinv := hermitianPseudoInverse_normLapMatrix_eq_of_intCore G hdeg M q hq hMsymm hMdeg hLM
  let S := G.sqrtDegMatrix
  let MR : Matrix V V ℝ := M.map Int.cast
  let Dg : Matrix V V ℝ := Matrix.diagonal fun u ↦ (G.degree u : ℝ)
  let Y : Matrix V V ℝ := MR * Dg * MR
  let C : Matrix V V ℝ := S * G.normLapDeriv {s(x, y)} * S
  have hY_entry : ∀ u v : V, Y u v = ∑ w : V, (M u w : ℝ) * (G.degree w : ℝ) * (M w v : ℝ) := by
    intro u v
    dsimp only [Y, MR, Dg]
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [Matrix.diagonal_mul, Matrix.map_apply, Matrix.map_apply, mul_assoc]
  have hY_symm : ∀ u v : V, Y u v = Y v u := fun u v ↦ by
    rw [hY_entry u v, hY_entry v u]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have huw : M u w = M w u := (congrFun (congrFun hMsymm.eq u) w).symm
    have hwv : M w v = M v w := (congrFun (congrFun hMsymm.eq w) v).symm
    rw [huw, hwv]; ring
  have hC_entry : ∀ u v : V,
      C u v = (1 / 2 : ℝ) *
          ((SimpleGraph.pairDeg {s(x, y)} u : ℝ) / (G.degree u : ℝ) +
            (SimpleGraph.pairDeg {s(x, y)} v : ℝ) / (G.degree v : ℝ)) *
          (if G.Adj u v then 1 else 0) -
        (if u ≠ v ∧ s(u, v) ∈ ({s(x, y)} : Finset (Sym2 V)) then 1 else 0) := by
    intro u v
    dsimp only [C, S]
    rw [G.sqrtDegMatrix_def, Matrix.mul_diagonal, Matrix.diagonal_mul, G.normLapDeriv_apply]
    by_cases huv : u = v
    · subst huv
      simp
    · simp only [huv, ↓reduceIte, SimpleGraph.pairAdjMatrix_apply, ne_eq, not_false_eq_true,
        true_and]
      have hsu : Real.sqrt (G.degree u) ≠ 0 :=
        (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hdeg u))).ne'
      have hsv : Real.sqrt (G.degree v) ≠ 0 :=
        (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (hdeg v))).ne'
      field_simp [hsu, hsv]
  have htr : ((G.normLapMatrix.hermitianPseudoInverse ^ 2) * G.normLapDeriv {s(x, y)}).trace =
      ((q : ℝ) ^ 2)⁻¹ * (Y * C).trace := by
    rw [sq, hpinv, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.smul_mul, Matrix.trace_smul,
      smul_eq_mul, ← mul_inv, ← sq]
    congr 1
    have hmul : (S * MR * S) * (S * MR * S) * G.normLapDeriv {s(x, y)} =
        S * ((MR * (S * S) * MR) * (S * G.normLapDeriv {s(x, y)})) := by
      simp only [Matrix.mul_assoc]
    rw [hmul, Matrix.trace_mul_comm S, ← Matrix.mul_assoc, hSS]
    simp only [Y, C, Dg, Matrix.mul_assoc]
  let f : V → ℝ := fun v ↦ (SimpleGraph.pairDeg {s(x, y)} v : ℝ) / (G.degree v : ℝ)
  have htr_YC : (Y * C).trace =
      (G.degree x : ℝ)⁻¹ * (∑ u ∈ G.neighborFinset x, Y u x) +
        (G.degree y : ℝ)⁻¹ * (∑ u ∈ G.neighborFinset y, Y u y) - 2 * Y x y := by
    rw [Matrix.trace]
    simp_rw [Matrix.diag_apply, Matrix.mul_apply, hC_entry, mul_sub, Finset.sum_sub_distrib]
    have hsub1 : (∑ u : V, ∑ v : V,
        Y u v * ((1 / 2 : ℝ) * (f v + f u) * (if G.Adj v u then 1 else 0))) =
        (G.degree x : ℝ)⁻¹ * (∑ u ∈ G.neighborFinset x, Y u x) +
          (G.degree y : ℝ)⁻¹ * (∑ u ∈ G.neighborFinset y, Y u y) := by
      have hsplit : ∀ u v : V,
          Y u v * ((1 / 2 : ℝ) * (f v + f u) * (if G.Adj v u then 1 else 0)) =
            (1 / 2 : ℝ) * (f v * (if G.Adj v u then Y u v else 0)) +
              (1 / 2 : ℝ) * (f u * (if G.Adj u v then Y v u else 0)) := fun u v ↦ by
        by_cases hadj : G.Adj v u
        · have hadj' : G.Adj u v := hadj.symm
          simp [hadj, hadj', hY_symm u v]; ring
        · have hadj' : ¬ G.Adj u v := fun h ↦ hadj h.symm
          simp [hadj, hadj']
      simp_rw [hsplit, Finset.sum_add_distrib]
      have hsym_sum :
          (∑ u : V, ∑ v : V, (1 / 2 : ℝ) * (f u * (if G.Adj u v then Y v u else 0))) =
            ∑ u : V, ∑ v : V, (1 / 2 : ℝ) * (f v * (if G.Adj v u then Y u v else 0)) :=
        Finset.sum_comm
      rw [hsym_sum, ← two_mul]
      calc (2 : ℝ) * ∑ u : V, ∑ v : V, (1 / 2 : ℝ) * (f v * (if G.Adj v u then Y u v else 0))
          = ∑ u : V, ∑ v : V, f v * (if G.Adj v u then Y u v else 0) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ ↦ ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ ↦ by ring
        _ = ∑ v : V, ∑ u : V, f v * (if G.Adj v u then Y u v else 0) := Finset.sum_comm
        _ = ∑ v : V, f v * (∑ u ∈ G.neighborFinset v, Y u v) := by
              refine Finset.sum_congr rfl fun v _ ↦ ?_
              rw [← Finset.mul_sum]
              congr 1
              rw [← Finset.sum_filter]
              refine Finset.sum_congr ?_ fun _ _ ↦ rfl
              ext u; simp [G.mem_neighborFinset]
        _ = (G.degree x : ℝ)⁻¹ * (∑ u ∈ G.neighborFinset x, Y u x) +
              (G.degree y : ℝ)⁻¹ * (∑ u ∈ G.neighborFinset y, Y u y) := by
              have hfx : f x = (G.degree x : ℝ)⁻¹ := by
                simp [f, SimpleGraph.pairDeg_singleton_of_ne hxy, one_div]
              have hfy : f y = (G.degree y : ℝ)⁻¹ := by
                simp [f, SimpleGraph.pairDeg_singleton_of_ne hxy, one_div]
              have hf0 : ∀ v : V, v ≠ x → v ≠ y → f v = 0 := fun v hvx hvy ↦ by
                simp [f, SimpleGraph.pairDeg_singleton_of_ne hxy, hvx, hvy]
              have hzero :
                  ∑ v ∈ (Finset.univ.erase x).erase y,
                    f v * (∑ u ∈ G.neighborFinset v, Y u v) = 0 :=
                Finset.sum_eq_zero fun v hv ↦ by
                  have h1 := Finset.mem_erase.mp hv
                  have h2 := Finset.mem_erase.mp h1.2
                  rw [hf0 v h2.1 h1.1, zero_mul]
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x),
                ← Finset.add_sum_erase (Finset.univ.erase x) _
                  (Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩),
                hzero, add_zero, hfx, hfy]
    have hsub2 : (∑ u : V, ∑ v : V,
        Y u v * (if v ≠ u ∧ s(v, u) ∈ ({s(x, y)} : Finset (Sym2 V)) then 1 else 0)) =
        2 * Y x y := by
      have hterm : ∀ u v : V,
          (Y u v * (if v ≠ u ∧ s(v, u) ∈ ({s(x, y)} : Finset (Sym2 V)) then 1 else 0)) =
            (if u = x ∧ v = y then Y x y else 0) +
              (if u = y ∧ v = x then Y y x else 0) := by
        intro u v
        have hcond : (v ≠ u ∧ s(v, u) ∈ ({s(x, y)} : Finset (Sym2 V))) ↔
            (u = x ∧ v = y) ∨ (u = y ∧ v = x) := by
          simp only [Finset.mem_singleton, Sym2.eq_iff]
          constructor
          · rintro ⟨hvu, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> tauto
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact ⟨hxy.symm, Or.inr ⟨rfl, rfl⟩⟩
            · exact ⟨hxy, Or.inl ⟨rfl, rfl⟩⟩
        split_ifs with h1 h2 h3 <;> simp_all
      simp_rw [hterm, Finset.sum_add_distrib]
      have hs1 : (∑ u : V, ∑ v : V, if u = x ∧ v = y then Y x y else 0) = Y x y := by
        simp [ite_and]
      have hs2 : (∑ u : V, ∑ v : V, if u = y ∧ v = x then Y y x else 0) = Y y x := by
        simp [ite_and]
      rw [hs1, hs2, hY_symm y x]; ring
    exact congrArg₂ (· - ·) hsub1 hsub2
  rw [G.kemenyEdgeDeriv_eq_neg_trace_sq_hermitianPseudoInverse_mul, htr, htr_YC]
  have hy_xy : Y x y = ∑ w : V, (M x w : ℝ) * (G.degree w : ℝ) * (M w y : ℝ) := hY_entry x y
  have hy_nx : ∑ u ∈ G.neighborFinset x, Y u x =
      ∑ u ∈ G.neighborFinset x, ∑ w : V, (M u w : ℝ) * (G.degree w : ℝ) * (M w x : ℝ) :=
    Finset.sum_congr rfl fun u _ ↦ hY_entry u x
  have hy_ny : ∑ u ∈ G.neighborFinset y, Y u y =
      ∑ u ∈ G.neighborFinset y, ∑ w : V, (M u w : ℝ) * (G.degree w : ℝ) * (M w y : ℝ) :=
    Finset.sum_congr rfl fun u _ ↦ hY_entry u y
  rw [hy_xy, hy_nx, hy_ny]
  have hval_r :
      (2 * (G.degree x : ℝ) * (G.degree y : ℝ) *
            (∑ w : V, (M x w : ℝ) * (G.degree w : ℝ) * (M w y : ℝ)) -
          (G.degree y : ℝ) *
            ∑ u ∈ G.neighborFinset x, ∑ w : V, (M u w : ℝ) * (G.degree w : ℝ) * (M w x : ℝ) -
          (G.degree x : ℝ) *
            ∑ u ∈ G.neighborFinset y, ∑ w : V, (M u w : ℝ) * (G.degree w : ℝ) * (M w y : ℝ)) *
            (c.den : ℝ) =
        (c.num : ℝ) * (q : ℝ) ^ 2 * (G.degree x : ℝ) * (G.degree y : ℝ) := by
    have hc := congrArg (Int.cast (R := ℝ)) hval
    simpa using hc
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hdx_ne : (G.degree x : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hdeg x).ne'
  have hdy_ne : (G.degree y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hdeg y).ne'
  have hden_ne : (c.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr c.den_nz
  rw [← Rat.num_div_den c, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
  field_simp [hq_ne, hdx_ne, hdy_ne, hden_ne]
  linarith [hval_r]

/-- Convenience wrapper for `kemenyEdgeDeriv_singleton_eq_of_intCore` on a connected nontrivial
graph. -/
theorem kemenyEdgeDeriv_singleton_eq_of_intCore_connected
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) [Nontrivial V]
    (M : Matrix V V ℤ) (q : ℕ) (hq : 0 < q) (hMsymm : M.IsSymm)
    (hMdeg : ∀ u : V, ∑ w : V, M u w * (G.degree w : ℤ) = 0)
    (hLM : ∀ u v : V,
      ((G.degree u : ℤ) * M u v - ∑ w ∈ G.neighborFinset u, M w v) *
        (∑ w : V, (G.degree w : ℤ)) =
      (q : ℤ) * ((if u = v then ∑ w : V, (G.degree w : ℤ) else 0) - (G.degree u : ℤ)))
    {x y : V} (hxy : x ≠ y) (c : ℚ)
    (hval : (2 * (G.degree x : ℤ) * (G.degree y : ℤ) *
          (∑ w : V, M x w * (G.degree w : ℤ) * M w y) -
        (G.degree y : ℤ) * ∑ u ∈ G.neighborFinset x, ∑ w : V, M u w * (G.degree w : ℤ) * M w x -
        (G.degree x : ℤ) * ∑ u ∈ G.neighborFinset y, ∑ w : V, M u w * (G.degree w : ℤ) * M w y) *
          (c.den : ℤ) =
      c.num * (q : ℤ) ^ 2 * (G.degree x : ℤ) * (G.degree y : ℤ)) :
    G.kemenyEdgeDeriv {s(x, y)} = (c : ℝ) :=
  kemenyEdgeDeriv_singleton_eq_of_intCore G (degree_pos_of_connected_nontrivial hconn)
    M q hq hMsymm hMdeg hLM hxy c hval

end IntCore

end Papers.arxiv_2211_01495
