module

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Julia Lindberg and Jose Israel Rodriguez, "Invariants of SDP exactness in quadratic programming",
arXiv:2211.05645 (v1), https://arxiv.org/abs/2211.05645. Original paper copyright (c) 2022 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Regular.RegularSequence
public import Papers.arxiv_2211_05645.IdealGenerators

import PaperLib.AlgebraicGeometry.BrillNoetherModuli.ArtinTowerKoszul
import PaperLib.RingTheory.CohenMacaulay.HomogeneousSpecialization
import Mathlib.Algebra.Order.Antidiag.Finsupp
import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.KrullDimension.Polynomial
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.RingTheory.MvPolynomial.Homogenization
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Generator Invariance of Quadratic SDP Exact Regions (Section 2.5–2.7)

This module formalizes the second half of Section 2 of Julia Lindberg and Jose Israel Rodriguez,
"Invariants of SDP exactness in quadratic programming" (`arXiv:2211.05645v1`), under standard Lean
axioms:

1. **Theorem 2.4 (`\label{cor:sdp_welldefined}`)**: regular-sequence and Koszul-syzygy degree
   descent (`isRegular_homogeneousComponent_two_of_dim`,
   `mem_span_of_mem_polyIdeal_of_topDegree_dim`), projective homogenization height lifting
   (`complexVarietyDim_eq_of_topDegree_dim`), and generator invariance of quadratic SDP exact
   regions (`span_eq_of_polyIdeal_eq_of_topDegree_dim`,
   `spectrahedralShadow_invariant_of_topDegree_dim`,
   `sdpExactRegion_invariant_of_topDegree_dim`).
2. **Corollary 2.5**: Zariski-open density in the coefficient space of quadratic systems with full
   monomial support whose SDP exact region is invariant under arbitrary quadratic generator changes
   (`exists_zariskiOpen_dense_fullSupport_topDegree_dim` and
   `exists_zariskiOpen_dense_fullSupport_sdpExactRegion_invariant`).
3. **Example 2.6 (`\label{ex:Rf_diff}`)**: non-invariance of $\mathcal{R}_F$ when a generator has
   degree $1$ (`ex26_polyIdeal_eq`, `ex26_posDef_of_mem_sdpExactRegion_F`, `ex26_not_posDef_C`,
   `ex26_mem_sdpExactRegion_G`, `ex26_sdpExactRegion_ne`), together with the stationarity check on
   the printed witness (`ex26_printed_witness_erratum`).

## Main declarations

- `Papers.«arxiv-2211.05645».isRegular_homogeneousComponent_two_of_dim`,
  `Papers.«arxiv-2211.05645».mem_span_of_mem_polyIdeal_of_topDegree_dim`,
  `Papers.«arxiv-2211.05645».complexVarietyDim_eq_of_topDegree_dim`,
  `Papers.«arxiv-2211.05645».span_eq_of_polyIdeal_eq_of_topDegree_dim`,
  `Papers.«arxiv-2211.05645».spectrahedralShadow_invariant_of_topDegree_dim`,
  `Papers.«arxiv-2211.05645».sdpExactRegion_invariant_of_topDegree_dim`.
- `Papers.«arxiv-2211.05645».QuadMonom`, `Papers.«arxiv-2211.05645».quadPolyOfCoeff`,
  `Papers.«arxiv-2211.05645».quadSystemOfCoeff`, `Papers.«arxiv-2211.05645».quadSystemOfCoeffEquiv`,
  `Papers.«arxiv-2211.05645».HasFullQuadraticSupport`,
  `Papers.«arxiv-2211.05645».exists_zariskiOpen_dense_fullSupport_topDegree_dim`,
  `Papers.«arxiv-2211.05645».exists_zariskiOpen_dense_fullSupport_sdpExactRegion_invariant`.
- `Papers.«arxiv-2211.05645».ex26F`, `Papers.«arxiv-2211.05645».ex26G`,
  `Papers.«arxiv-2211.05645».ex26C`, `Papers.«arxiv-2211.05645».ex26c`,
  `Papers.«arxiv-2211.05645».ex26_polyIdeal_eq`,
  `Papers.«arxiv-2211.05645».ex26_posDef_of_mem_sdpExactRegion_F`,
  `Papers.«arxiv-2211.05645».ex26_not_mem_sdpExactRegion_F`,
  `Papers.«arxiv-2211.05645».ex26_printed_witness_erratum`,
  `Papers.«arxiv-2211.05645».ex26_mem_sdpExactRegion_G`,
  `Papers.«arxiv-2211.05645».ex26_sdpExactRegion_ne`.

## Source correspondence

Compiled source: `arXiv:2211.05645v1` (`revision1-arxiv.tex`):
- `\label{cor:sdp_welldefined}` (Theorem 2.4, Section 2, lines 451–513):
  `isRegular_homogeneousComponent_two_of_dim`, `mem_span_of_mem_polyIdeal_of_topDegree_dim`,
  `complexVarietyDim_eq_of_topDegree_dim`, `span_eq_of_polyIdeal_eq_of_topDegree_dim`,
  `spectrahedralShadow_invariant_of_topDegree_dim`, `sdpExactRegion_invariant_of_topDegree_dim`.
- Corollary 2.5 (Section 2, lines 517–520): `QuadMonom`, `quadPolyOfCoeff`, `quadSystemOfCoeff`,
  `quadSystemOfCoeffEquiv`, `HasFullQuadraticSupport`,
  `exists_zariskiOpen_dense_fullSupport_topDegree_dim`,
  `exists_zariskiOpen_dense_fullSupport_sdpExactRegion_invariant`.
- `\label{ex:Rf_diff}` (Example 2.6, Section 2, lines 529–536): `ex26F`, `ex26G`, `ex26C`, `ex26c`,
  `ex26_polyIdeal_eq`, `ex26_posDef_of_mem_sdpExactRegion_F`, `ex26_not_mem_sdpExactRegion_F`,
  `ex26_printed_witness_erratum`, `ex26_mem_sdpExactRegion_G`, `ex26_sdpExactRegion_ne`.

## Formalization notes

- In `\label{ex:Rf_diff}` (Example 2.6, `revision1-arxiv.tex` line 533), $\mathcal{R}_F \ne
  \mathcal{R}_G$ holds for $(C, c)$ (`ex26_sdpExactRegion_ne`), but at the printed witness
  $(\lambda_1, \lambda_2) = (-31/5, -1)$ and $x = (-4/5, -4/5)$ the stationarity vector equals
  $(32/5, -22/5) \ne 0$ and $(C, c) \notin S_{(-4/5, -4/5)}$ (`ex26_printed_witness_erratum`);
  $(\lambda_1, \lambda_2) = (41/5, -1)$ and $x = (-8/5, -8/5)$ certify
  $(C, c) \in S_{(-8/5, -8/5)} \subseteq \mathcal{R}_G$ (`ex26_mem_sdpExactRegion_G`).
-/

public section

open scoped Matrix

namespace Papers.arxiv_2211_05645

/-! ### 1. Theorem 2.4 (`\label{cor:sdp_welldefined}`) -/

section Theorem24

attribute [local instance] MvPolynomial.gradedAlgebra

private lemma totalDegree_le_of_forall_coeff_eq_zero {σ R : Type*} [CommSemiring R]
    {p : MvPolynomial σ R} {d : ℕ} (h : ∀ s : σ →₀ ℕ, d < s.degree → p.coeff s = 0) :
    p.totalDegree ≤ d := by
  rw [MvPolynomial.totalDegree]; refine Finset.sup_le fun s hs ↦ ?_
  by_contra hlt; exact (MvPolynomial.mem_support_iff.mp hs) (h s (not_le.mp hlt))

private lemma coeff_eq_zero_of_totalDegree_lt {σ R : Type*} [CommSemiring R]
    {p : MvPolynomial σ R} {s : σ →₀ ℕ} (h : p.totalDegree < s.degree) : p.coeff s = 0 := by
  by_contra hne
  exact not_le_of_gt h (Finset.le_sup (f := fun m : σ →₀ ℕ ↦ m.sum fun _ e ↦ e)
    (MvPolynomial.mem_support_iff.mpr hne))

private lemma totalDegree_homogeneousComponent_le {σ R : Type*} [CommSemiring R]
    (d : ℕ) (p : MvPolynomial σ R) : (MvPolynomial.homogeneousComponent d p).totalDegree ≤ d :=
  totalDegree_le_of_forall_coeff_eq_zero fun s hs ↦ by
    rw [MvPolynomial.coeff_homogeneousComponent, ite_eq_right hs.ne']

private lemma totalDegree_sub_homogeneousComponent_le {σ R : Type*} [CommRing R]
    {p : MvPolynomial σ R} {d : ℕ} (hd : 1 ≤ d) (hp : p.totalDegree ≤ d) :
    (p - MvPolynomial.homogeneousComponent d p).totalDegree ≤ d - 1 :=
  totalDegree_le_of_forall_coeff_eq_zero fun s hs ↦ by
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_homogeneousComponent]
    by_cases hsd : s.degree = d
    · simp [hsd]
    · rw [ite_eq_right hsd, sub_zero]
      exact coeff_eq_zero_of_totalDegree_lt (hp.trans_lt (by omega))

private lemma homogeneousComponent_eq_self_of_isHomogeneous {σ R : Type*} [CommSemiring R]
    {p : MvPolynomial σ R} {d : ℕ} (hp : p.IsHomogeneous d) :
    MvPolynomial.homogeneousComponent d p = p := by
  have hmem : p ∈ MvPolynomial.homogeneousSubmodule σ R d := hp
  simpa using MvPolynomial.homogeneousComponent_of_mem (m := d) hmem

private lemma homogeneousComponent_add_two_mul_of_le_two {n : ℕ}
    {a f : MvPolynomial (Fin n) ℝ} {d : ℕ} (ha : a.totalDegree ≤ d) (hf : f.totalDegree ≤ 2) :
    MvPolynomial.homogeneousComponent (d + 2) (a * f) =
      MvPolynomial.homogeneousComponent d a * MvPolynomial.homogeneousComponent 2 f := by
  let q := MvPolynomial.homogeneousComponent 2 f
  let p := f - q
  have hq_hom : q.IsHomogeneous 2 := MvPolynomial.homogeneousComponent_isHomogeneous 2 f
  have hp_deg : p.totalDegree ≤ 1 := totalDegree_sub_homogeneousComponent_le (by decide) hf
  have hsplit : a * f = a * q + a * p := by simp [p]; ring
  have hap_zero : MvPolynomial.homogeneousComponent (d + 2) (a * p) = 0 :=
    MvPolynomial.homogeneousComponent_eq_zero (d + 2) (a * p) <|
      (MvPolynomial.totalDegree_mul _ _).trans_lt
        (Nat.lt_succ_of_le (Nat.add_le_add ha hp_deg))
  rw [hsplit, map_add, hap_zero, add_zero, hq_hom.homogeneousComponent_mul_right a (d + 2),
    ite_eq_left (by omega), Nat.add_sub_cancel]

/-- Under `m ≤ n` and `complexVarietyDim (fun i ↦ homogeneousComponent 2 (F i)) = n - m`, the
degree-two homogeneous parts `q i = homogeneousComponent 2 (F i)` form a regular sequence in
`MvPolynomial (Fin n) ℝ`. -/
theorem isRegular_homogeneousComponent_two_of_dim {n m : ℕ}
    {F : Fin m → MvPolynomial (Fin n) ℝ} (hmn : m ≤ n)
    (hdim : complexVarietyDim (fun i ↦ MvPolynomial.homogeneousComponent 2 (F i)) =
      ((n - m : ℕ) : WithBot ℕ∞)) :
    RingTheory.Sequence.IsRegular (MvPolynomial (Fin n) ℝ)
      (List.ofFn fun i ↦ MvPolynomial.homogeneousComponent 2 (F i)) := by
  let q : Fin m → MvPolynomial (Fin n) ℝ := fun i ↦ MvPolynomial.homogeneousComponent 2 (F i)
  obtain ⟨hqC_ne, _⟩ := complexPolyIdeal_ne_top_and_height_eq_of_complexVarietyDim_eq hmn hdim
  have hqR_ne : polyIdeal q ≠ ⊤ := fun htop ↦
    hqC_ne (by rw [complexPolyIdeal_def, htop, Ideal.map_top])
  have hkrullR :
      ringKrullDim (MvPolynomial (Fin n) ℝ ⧸ polyIdeal q) = ((n - m : ℕ) : WithBot ℕ∞) := by
    rwa [← ringKrullDim_quotient_complexPolyIdeal, ← complexVarietyDim_eq_ringKrullDim_quotient]
  have hsumR := mvPolynomial_height_add_ringKrullDim_quotient hqR_ne
  let d : ℕ := n - m
  rw [hkrullR, show ((n - m : ℕ) : WithBot ℕ∞) = (d : WithBot ℕ∞) from rfl] at hsumR
  obtain ⟨h, hh⟩ := ENat.ne_top_iff_exists.mp (Ideal.height_ne_top hqR_ne)
  rw [← hh] at hsumR
  have h_nat : h + d = n := by exact_mod_cast hsumR
  have hq_ht : (polyIdeal q).height = (m : ℕ∞) := by
    rw [← hh]; exact_mod_cast (by omega : h = m)
  have hofList : Ideal.ofList (List.ofFn q) = polyIdeal q := by
    rw [Ideal.ofList, polyIdeal_def]; congr 1; ext x; simp
  refine MvPolynomial.isRegular_of_isWeightedHomogeneous_of_le_height
    (w := fun _ : Fin n ↦ 1) (fun _ ↦ Nat.zero_lt_one) ?_ ?_
  · rintro f hf; rw [List.mem_ofFn] at hf; obtain ⟨i, rfl⟩ := hf
    exact ⟨2, by decide, MvPolynomial.homogeneousComponent_isHomogeneous 2 (F i)⟩
  · rw [List.length_ofFn, hofList, hq_ht]

private lemma exists_skewMatrix_of_mem_koszulSubmodule {A : Type*} [CommRing A] {m : ℕ}
    {q v : Fin m → A} (hv : v ∈ TauCeti.AlgebraicGeometry.koszulSubmodule q) :
    ∃ M : Matrix (Fin m) (Fin m) A,
      (∀ i j, M j i = -M i j) ∧ (∀ i, M i i = 0) ∧ ∀ k, v k = ∑ j, M k j * q j := by
  classical
  have hv' : v ∈ Submodule.span A
      {w | ∃ i j : Fin m, w = q j • Pi.single i (1 : A) - q i • Pi.single j (1 : A)} := hv
  clear hv; induction hv' using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨i, j, rfl⟩ := hw
    refine ⟨Matrix.of fun a b ↦ (if a = i then (1 : A) else 0) * (if b = j then 1 else 0) -
        (if a = j then 1 else 0) * (if b = i then 1 else 0),
      fun a b ↦ by simp only [Matrix.of_apply]; ring,
      fun a ↦ by simp only [Matrix.of_apply]; ring, fun k ↦ ?_⟩
    simp only [Matrix.of_apply, sub_mul, Finset.sum_sub_distrib, Pi.sub_apply, Pi.smul_apply,
      Pi.single_apply, smul_eq_mul]; by_cases hki : k = i <;> by_cases hkj : k = j <;>
      simp [hki, hkj]
  | zero => exact ⟨0, fun _ _ ↦ by simp, fun _ ↦ rfl, fun _ ↦ by simp⟩
  | add _ _ _ _ ihx ihy =>
    obtain ⟨Mx, hMx_s, hMx_d, hMx_eq⟩ := ihx; obtain ⟨My, hMy_s, hMy_d, hMy_eq⟩ := ihy
    exact ⟨Mx + My, fun i j ↦ by simp [hMx_s i j, hMy_s i j, add_comm],
      fun i ↦ by simp [hMx_d i, hMy_d i],
      fun k ↦ by simp [Pi.add_apply, hMx_eq k, hMy_eq k, add_mul, Finset.sum_add_distrib]⟩
  | smul r _ _ ihx =>
    obtain ⟨Mx, hMx_s, hMx_d, hMx_eq⟩ := ihx
    exact ⟨r • Mx, fun i j ↦ by simp [hMx_s i j], fun i ↦ by simp [hMx_d i],
      fun k ↦ by simp [Pi.smul_apply, hMx_eq k, smul_eq_mul, Finset.mul_sum, mul_assoc]⟩

private lemma skew_quadForm_eq_zero {n m : ℕ}
    (M : Matrix (Fin m) (Fin m) (MvPolynomial (Fin n) ℝ))
    (hskew : ∀ i j, M j i = -M i j) (F : Fin m → MvPolynomial (Fin n) ℝ) :
    (∑ i : Fin m, ∑ j : Fin m, M i j * F j * F i) = 0 := by
  let S := ∑ i : Fin m, ∑ j : Fin m, M i j * F j * F i
  have hneg : S = -S := by
    calc S = ∑ j : Fin m, ∑ i : Fin m, M i j * F j * F i := Finset.sum_comm
      _ = ∑ j : Fin m, ∑ i : Fin m, -(M j i * F i * F j) :=
          Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by rw [hskew j i]; ring
      _ = -S := by simp [S, Finset.sum_neg_distrib]
  have h2 : (2 : MvPolynomial (Fin n) ℝ) * S = 0 := by
    calc (2 : MvPolynomial (Fin n) ℝ) * S = S + S := two_mul S
      _ = S + (-S) := by conv_rhs => rw [← hneg]
      _ = 0 := add_neg_cancel S
  rcases mul_eq_zero.mp h2 with h20 | hS0
  · exfalso; have hc := congrArg MvPolynomial.constantCoeff h20
    simp only [map_ofNat, map_zero] at hc; norm_num at hc
  · exact hS0

/-- Koszul degree-descent theorem: if `∀ i, (F i).totalDegree ≤ 2`, `m ≤ n`, and the degree-two
homogeneous parts of `F` cut out a complex variety of dimension `n - m`, then every quadratic
polynomial `g ∈ polyIdeal F` lies in `Submodule.span ℝ (Set.range F)`. -/
theorem mem_span_of_mem_polyIdeal_of_topDegree_dim {n m : ℕ}
    {F : Fin m → MvPolynomial (Fin n) ℝ}
    (hF : ∀ i : Fin m, (F i).totalDegree ≤ 2) (hmn : m ≤ n)
    (hdim : complexVarietyDim (fun i ↦ MvPolynomial.homogeneousComponent 2 (F i)) =
      ((n - m : ℕ) : WithBot ℕ∞))
    {g : MvPolynomial (Fin n) ℝ} (hg_mem : g ∈ polyIdeal F) (hg_deg : g.totalDegree ≤ 2) :
    g ∈ Submodule.span ℝ (Set.range F) := by
  let q : Fin m → MvPolynomial (Fin n) ℝ := fun i ↦ MvPolynomial.homogeneousComponent 2 (F i)
  let p : Fin m → MvPolynomial (Fin n) ℝ := fun i ↦ F i - q i
  have hq_hom : ∀ i : Fin m, (q i).IsHomogeneous 2 := fun i ↦
    MvPolynomial.homogeneousComponent_isHomogeneous 2 (F i)
  have hp_deg : ∀ i : Fin m, (p i).totalDegree ≤ 1 := fun i ↦
    totalDegree_sub_homogeneousComponent_le (by decide) (hF i)
  have hreg : RingTheory.Sequence.IsWeaklyRegular (MvPolynomial (Fin n) ℝ) (List.ofFn q) :=
    (isRegular_homogeneousComponent_two_of_dim hmn hdim).toIsWeaklyRegular
  have hdescent : ∀ d : ℕ,
      (∃ a : Fin m → MvPolynomial (Fin n) ℝ,
        (∀ i, (a i).totalDegree ≤ d) ∧ g = ∑ i : Fin m, a i * F i) →
      ∃ a₀ : Fin m → MvPolynomial (Fin n) ℝ,
        (∀ i, (a₀ i).totalDegree ≤ 0) ∧ g = ∑ i : Fin m, a₀ i * F i := by
    intro d; induction d with
    | zero => exact id
    | succ d ih =>
      rintro ⟨a, ha_deg, hg_eq⟩
      let a_top : Fin m → MvPolynomial (Fin n) ℝ :=
        fun i ↦ MvPolynomial.homogeneousComponent (d + 1) (a i)
      let a_rem : Fin m → MvPolynomial (Fin n) ℝ := fun i ↦ a i - a_top i
      have ha_rem_deg : ∀ i : Fin m, (a_rem i).totalDegree ≤ d := fun i ↦ by
        simpa using totalDegree_sub_homogeneousComponent_le (Nat.succ_pos d) (ha_deg i)
      have hrel : ∑ i : Fin m, a_top i * q i = 0 := by
        have hcomp_g : MvPolynomial.homogeneousComponent (d + 3) g = 0 :=
          MvPolynomial.homogeneousComponent_eq_zero (d + 3) g (by omega)
        rw [hg_eq, map_sum] at hcomp_g
        have hterm : ∀ i : Fin m,
            MvPolynomial.homogeneousComponent (d + 3) (a i * F i) = a_top i * q i := fun i ↦
          homogeneousComponent_add_two_mul_of_le_two (d := d + 1) (ha_deg i) (hF i)
        simpa only [hterm] using hcomp_g
      obtain ⟨M, hM_skew, _, hM_eq⟩ := exists_skewMatrix_of_mem_koszulSubmodule
        (TauCeti.AlgebraicGeometry.mem_koszul_of_isWeaklyRegular hreg a_top hrel)
      by_cases hd0 : d = 0
      · subst hd0
        have ha_top_zero : ∀ i : Fin m, a_top i = 0 := fun i ↦ by
          have hself : MvPolynomial.homogeneousComponent 1 (a_top i) = a_top i :=
            homogeneousComponent_eq_self_of_isHomogeneous
              (MvPolynomial.homogeneousComponent_isHomogeneous 1 (a i))
          rw [← hself, hM_eq i, map_sum]; exact Finset.sum_eq_zero fun j _ ↦ by
            rw [(hq_hom j).homogeneousComponent_mul_right (M i j) 1, ite_eq_right (by decide)]
        refine ih ⟨a_rem, ha_rem_deg, ?_⟩
        rw [hg_eq]; exact Finset.sum_congr rfl fun i _ ↦ by simp [a_rem, ha_top_zero i]
      · have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
        let M' : Matrix (Fin m) (Fin m) (MvPolynomial (Fin n) ℝ) :=
          Matrix.of fun i j ↦ MvPolynomial.homogeneousComponent (d - 1) (M i j)
        have hM'_skew : ∀ i j : Fin m, M' j i = -M' i j := fun i j ↦ by simp [M', hM_skew i j]
        have hM'_deg : ∀ i j : Fin m, (M' i j).totalDegree ≤ d - 1 := fun i j ↦
          totalDegree_homogeneousComponent_le (d - 1) (M i j)
        have ha_top_M' : ∀ i : Fin m, a_top i = ∑ j : Fin m, M' i j * q j := fun i ↦ by
          have hself : MvPolynomial.homogeneousComponent (d + 1) (a_top i) = a_top i :=
            homogeneousComponent_eq_self_of_isHomogeneous
              (MvPolynomial.homogeneousComponent_isHomogeneous (d + 1) (a i))
          rw [← hself, hM_eq i, map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [(hq_hom j).homogeneousComponent_mul_right (M i j) (d + 1), ite_eq_left (by omega)]
          rw [show d + 1 - 2 = d - 1 by omega]; rfl
        let a'' : Fin m → MvPolynomial (Fin n) ℝ := fun i ↦ a_rem i - ∑ j : Fin m, M' i j * p j
        have ha''_deg : ∀ i : Fin m, (a'' i).totalDegree ≤ d := fun i ↦ by
          refine (MvPolynomial.totalDegree_sub _ _).trans (max_le (ha_rem_deg i) ?_)
          refine totalDegree_le_of_forall_coeff_eq_zero fun s hs ↦ ?_
          rw [MvPolynomial.coeff_sum]
          refine Finset.sum_eq_zero fun j _ ↦ coeff_eq_zero_of_totalDegree_lt ?_
          exact (MvPolynomial.totalDegree_mul _ _).trans_lt
            ((Nat.add_le_add (hM'_deg i j) (hp_deg j)).trans_lt (by omega))
        have ha''_eq : ∀ i : Fin m, a'' i = a i - ∑ j : Fin m, M' i j * F j := fun i ↦ by
          have hFp : ∀ j : Fin m, q j + p j = F j := fun j ↦ by simp [p]
          calc a'' i = a i - (a_top i + ∑ j : Fin m, M' i j * p j) := by
                simp only [a'', a_rem]; ring
            _ = a i - ∑ j : Fin m, M' i j * (q j + p j) := by
                rw [ha_top_M' i, ← Finset.sum_add_distrib]; congr 1
                exact Finset.sum_congr rfl fun j _ ↦ (mul_add _ _ _).symm
            _ = a i - ∑ j : Fin m, M' i j * F j := by simp_rw [hFp]
        refine ih ⟨a'', ha''_deg, ?_⟩
        have hsum_eq : (∑ i : Fin m, a'' i * F i) =
            (∑ i : Fin m, a i * F i) - ∑ i : Fin m, ∑ j : Fin m, M' i j * F j * F i := by
          simp_rw [ha''_eq, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
        rw [hsum_eq, skew_quadForm_eq_zero M' hM'_skew F, sub_zero, hg_eq]
  obtain ⟨a_init, hg_init⟩ := mem_polyIdeal_iff_exists_fin.mp hg_mem
  let d_init : ℕ := Finset.univ.sup fun i : Fin m ↦ (a_init i).totalDegree
  obtain ⟨a₀, ha₀_deg, hg_a₀⟩ := hdescent d_init
    ⟨a_init, fun i ↦ Finset.le_sup (f := fun k ↦ (a_init k).totalDegree) (Finset.mem_univ i),
      hg_init⟩
  rw [Submodule.mem_span_range_iff_exists_fun]
  refine ⟨fun i ↦ MvPolynomial.constantCoeff (a₀ i), ?_⟩
  rw [hg_a₀]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hc : a₀ i = MvPolynomial.C (MvPolynomial.constantCoeff (a₀ i)) := by
    ext s; by_cases hs0 : s = 0
    · subst hs0; simp [MvPolynomial.constantCoeff_eq]
    · obtain ⟨k, hk⟩ := Finsupp.support_nonempty_iff.mpr hs0
      have hk_le : s k ≤ s.degree := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hk
      have hk0 : s k ≠ 0 := Finsupp.mem_support_iff.mp hk
      rw [MvPolynomial.coeff_C, ite_eq_right (Ne.symm hs0),
        coeff_eq_zero_of_totalDegree_lt ((ha₀_deg i).trans_lt (by omega))]
  rw [MvPolynomial.smul_eq_C_mul, ← hc]

/-! #### Projective homogenization and height lifting -/

private noncomputable def quadHomogenize {R : Type*} [CommSemiring R] {n : ℕ}
    (f : MvPolynomial (Fin n) R) : MvPolynomial (Fin (n + 1)) R :=
  MvPolynomial.rename Fin.succ (MvPolynomial.homogeneousComponent 2 f) +
    MvPolynomial.X 0 * MvPolynomial.rename Fin.succ (MvPolynomial.homogeneousComponent 1 f) +
    MvPolynomial.X 0 ^ 2 * MvPolynomial.rename Fin.succ (MvPolynomial.homogeneousComponent 0 f)

private lemma isHomogeneous_quadHomogenize {R : Type*} [CommSemiring R] {n : ℕ}
    (f : MvPolynomial (Fin n) R) : (quadHomogenize f).IsHomogeneous 2 := by
  have h2 := (MvPolynomial.homogeneousComponent_isHomogeneous 2 f).rename_isHomogeneous
    (f := (Fin.succ : Fin n → Fin (n + 1)))
  have h1 := (MvPolynomial.isHomogeneous_X R (0 : Fin (n + 1))).mul
    ((MvPolynomial.homogeneousComponent_isHomogeneous 1 f).rename_isHomogeneous
      (f := (Fin.succ : Fin n → Fin (n + 1))))
  have hX2 : (MvPolynomial.X (0 : Fin (n + 1)) ^ 2 : MvPolynomial (Fin (n + 1)) R).IsHomogeneous
      2 := by
    simpa [pow_two] using (MvPolynomial.isHomogeneous_X R (0 : Fin (n + 1))).mul
      (MvPolynomial.isHomogeneous_X R (0 : Fin (n + 1)))
  have h0 : (MvPolynomial.X 0 ^ 2 * MvPolynomial.rename (Fin.succ : Fin n → Fin (n + 1))
      (MvPolynomial.homogeneousComponent 0 f)).IsHomogeneous 2 := by
    simpa using hX2.mul ((MvPolynomial.homogeneousComponent_isHomogeneous 0 f).rename_isHomogeneous
      (f := (Fin.succ : Fin n → Fin (n + 1))))
  exact (h2.add h1).add h0

private lemma dehomogenize_quadHomogenize {R : Type*} [CommRing R] {n : ℕ}
    {f : MvPolynomial (Fin n) R} (hf : f.totalDegree ≤ 2) :
    TauCeti.dehomogenize 0 (quadHomogenize f) = f := by
  have hsucc : (Fin.succ : Fin n → Fin (n + 1)) = (0 : Fin (n + 1)).succAbove := by ext j; simp
  simp only [quadHomogenize, map_add, map_mul, map_pow, hsucc,
    TauCeti.dehomogenize_rename_succAbove, TauCeti.dehomogenize_X, Fin.insertNth_apply_same,
    one_mul, one_pow]
  have hsum := MvPolynomial.sum_homogeneousComponent f
  by_cases hd0 : f.totalDegree = 0
  · rw [hd0, Finset.sum_range_one] at hsum
    rw [MvPolynomial.homogeneousComponent_eq_zero 1 f (by omega),
      MvPolynomial.homogeneousComponent_eq_zero 2 f (by omega)]; (conv_rhs => rw [← hsum]); ring
  · by_cases hd1 : f.totalDegree = 1
    · rw [hd1, Finset.sum_range_succ, Finset.sum_range_one] at hsum
      rw [MvPolynomial.homogeneousComponent_eq_zero 2 f (by omega)]; (conv_rhs => rw [← hsum]); ring
    · rw [show f.totalDegree = 2 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_one] at hsum; (conv_rhs => rw [← hsum]); ring

private lemma isPrime_homogenization_zero {K : Type*} [Field K] {n : ℕ}
    {P : Ideal (MvPolynomial (Fin n) K)} (hP : P.IsPrime) :
    (P.homogenization 0).toIdeal.IsPrime ∧
      (MvPolynomial.X 0 : MvPolynomial (Fin (n + 1)) K) ∉ (P.homogenization 0).toIdeal := by
  have hX0 : (MvPolynomial.X 0 : MvPolynomial (Fin (n + 1)) K) ∉ (P.homogenization 0).toIdeal := by
    intro hmem; have hmem' : MvPolynomial.X 0 ∈ P.homogenization 0 := hmem
    rw [Ideal.mem_homogenization_iff_of_isHomogeneous (MvPolynomial.isHomogeneous_X K 0),
      TauCeti.dehomogenize_X, Fin.insertNth_apply_same] at hmem'
    exact hP.ne_top (Ideal.eq_top_of_isUnit_mem P hmem' isUnit_one)
  refine ⟨(P.homogenization 0).isHomogeneous.isPrime_iff.mpr ⟨fun htop ↦
    hX0 (htop ▸ Submodule.mem_top), ?_⟩, hX0⟩
  rintro x y ⟨dx, hdx⟩ ⟨dy, hdy⟩ hxy; have hxy' : x * y ∈ P.homogenization 0 := hxy
  rw [Ideal.mem_homogenization_iff_of_isHomogeneous (hdx.mul hdy), map_mul] at hxy'
  exact (hP.mem_or_mem hxy').imp (Ideal.mem_homogenization_iff_of_isHomogeneous hdx).mpr
    (Ideal.mem_homogenization_iff_of_isHomogeneous hdy).mpr

private lemma ker_constantCoeff_isMaximal {σ K : Type*} [Field K] :
    (RingHom.ker (MvPolynomial.constantCoeff : MvPolynomial σ K →+* K)).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ fun c ↦ ⟨MvPolynomial.C c, by simp⟩

private lemma exists_nat_height_and_krullDim {K : Type*} [Field K] {n : ℕ}
    {I : Ideal (MvPolynomial (Fin n) K)} (hI : I ≠ ⊤) :
    ∃ h d : ℕ, I.height = (h : ℕ∞) ∧
      ringKrullDim (MvPolynomial (Fin n) K ⧸ I) = (d : WithBot ℕ∞) ∧ h + d = n := by
  have hcat := mvPolynomial_height_add_ringKrullDim_quotient hI
  obtain ⟨h, hh⟩ := ENat.ne_top_iff_exists.mp (Ideal.height_ne_top hI)
  have : Nontrivial (MvPolynomial (Fin n) K ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
  obtain ⟨u, hu⟩ := WithBot.ne_bot_iff_exists.mp (ne_bot_of_le_ne_bot WithBot.zero_ne_bot
    (ringKrullDim_nonneg_of_nontrivial (R := MvPolynomial (Fin n) K ⧸ I)))
  have hu_top : u ≠ ⊤ := fun ht ↦ by
    rw [← hh, ← hu, ht, ← WithBot.coe_add, add_top] at hcat
    exact (ENat.natCast_lt_top n).ne (WithBot.coe_inj.mp hcat).symm
  obtain ⟨d, rfl⟩ := ENat.ne_top_iff_exists.mp hu_top; rw [← hh, ← hu] at hcat
  exact ⟨h, d, hh.symm, hu.symm, by exact_mod_cast hcat⟩

private lemma height_span_range_le {σ K : Type*} [Finite σ] [Field K] {m : ℕ}
    {f : Fin m → MvPolynomial σ K} (hne : Ideal.span (Set.range f) ≠ ⊤) :
    (Ideal.span (Set.range f)).height ≤ (m : ℕ∞) := by
  classical
  have hncard := Ideal.height_span_le_ncard_of_span_ne_top (Set.finite_range f) hne
  let s : Finset (MvPolynomial σ K) := Finset.univ.image f
  have hm_le : (Set.range f).ncard ≤ m := by
    rw [show Set.range f = (s : Set (MvPolynomial σ K)) by simp [s], Set.ncard_coe_finset]
    exact Finset.card_image_le.trans_eq (Finset.card_fin m)
  exact hncard.trans (by exact_mod_cast hm_le)

private lemma height_homogenization_zero_le {K : Type*} [Field K] {n : ℕ}
    {P : Ideal (MvPolynomial (Fin n) K)} (hP : P.IsPrime) :
    ((P.homogenization 0).toIdeal).height ≤ P.height := by
  let A := MvPolynomial (Fin n) K; let B := MvPolynomial (Fin (n + 1)) K
  obtain ⟨hPhom_prime, _⟩ := isPrime_homogenization_zero hP
  obtain ⟨hp, d, hP_ht, hdim_P, hp_sum⟩ := exists_nat_height_and_krullDim hP.ne_top
  obtain ⟨hph, dB, hPhom_ht, hdim_B, hph_sum⟩ := exists_nat_height_and_krullDim hPhom_prime.ne_top
  obtain ⟨c, hc_len⟩ := Order.le_krullDim_iff.mp (hdim_P.ge : (d : WithBot ℕ∞) ≤ _)
  let Q : Fin (c.length + 1) → Ideal A := fun k ↦ (c k).asIdeal.comap (Ideal.Quotient.mk P)
  have hQ_prime : ∀ k, (Q k).IsPrime := fun k ↦ Ideal.comap_isPrime _ _
  have hQ_ge : ∀ k, P ≤ Q k := fun k ↦ Ideal.mk_ker.symm.trans_le (Ideal.ker_le_comap _)
  have hQ_strict : StrictMono Q := fun a b hab ↦ by
    have hc_lt : (c a).asIdeal < (c b).asIdeal := c.strictMono hab
    refine lt_of_le_of_ne (Ideal.comap_mono hc_lt.le) fun heq ↦ hc_lt.ne ?_
    have hmap := congrArg (Ideal.map (Ideal.Quotient.mk P)) heq
    rw [Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective,
      Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective] at hmap
    exact congrArg PrimeSpectrum.asIdeal (PrimeSpectrum.ext hmap)
  let M_vars : Ideal B := RingHom.ker MvPolynomial.constantCoeff
  have hM_max : M_vars.IsMaximal := ker_constantCoeff_isMaximal
  let R_chain : Fin (c.length + 2) → Ideal B :=
    Fin.snoc (fun k : Fin (c.length + 1) ↦ ((Q k).homogenization 0).toIdeal) M_vars
  have hR_prime : ∀ k : Fin (c.length + 2), (R_chain k).IsPrime :=
    Fin.lastCases (by simpa [R_chain, M_vars] using hM_max.isPrime) fun k ↦ by
      simpa [R_chain] using (isPrime_homogenization_zero (hQ_prime k)).1
  have hPhom_le_Q : ∀ k : Fin (c.length + 1),
      (P.homogenization 0).toIdeal ≤ ((Q k).homogenization 0).toIdeal := fun k ↦ by
    change P.homogenization 0 ≤ (Q k).homogenization 0
    rw [Ideal.le_homogenization_iff, Ideal.map_dehomogenize_homogenization]; exact hQ_ge k
  have hQ_lt_M : ∀ k : Fin (c.length + 1), ((Q k).homogenization 0).toIdeal < M_vars := fun k ↦ by
    obtain ⟨hQk_prime, hQk_X0⟩ := isPrime_homogenization_zero (hQ_prime k)
    refine lt_of_le_of_ne (((Q k).homogenization 0).isHomogeneous.le_ker_constantCoeff_of_ne_top
      (fun _ ↦ Nat.zero_lt_one) hQk_prime.ne_top) fun heq ↦ hQk_X0 ?_
    rw [heq]; exact RingHom.mem_ker.mpr (by simp)
  have hR_ge : ∀ k : Fin (c.length + 2), (P.homogenization 0).toIdeal ≤ R_chain k :=
    Fin.lastCases (by simpa [R_chain] using (hPhom_le_Q 0).trans (hQ_lt_M 0).le) fun k ↦ by
      simpa [R_chain] using hPhom_le_Q k
  have hR_step : ∀ k : Fin (c.length + 1), R_chain k.castSucc < R_chain k.succ := fun k ↦ by
    by_cases hk : k.1 < c.length
    · let k' : Fin c.length := ⟨k.1, hk⟩
      rw [show k.succ = k'.succ.castSucc by ext; rfl, show k = k'.castSucc from rfl]
      simp only [R_chain, Fin.snoc_castSucc]
      have hlt : Q k'.castSucc < Q k'.succ := hQ_strict Fin.castSucc_lt_succ
      have hle : ((Q k'.castSucc).homogenization 0).toIdeal ≤
          ((Q k'.succ).homogenization 0).toIdeal := by
        change (Q k'.castSucc).homogenization 0 ≤ (Q k'.succ).homogenization 0
        rw [Ideal.le_homogenization_iff, Ideal.map_dehomogenize_homogenization]; exact hlt.le
      refine lt_of_le_of_ne hle fun heq ↦ hlt.ne ?_
      simpa only [Ideal.map_dehomogenize_homogenization] using
        congrArg (Ideal.map (TauCeti.dehomogenize (R := K) 0)) heq
    · have hk_last : k = Fin.last c.length := by ext; simp; omega
      subst hk_last; rw [show (Fin.last c.length).succ = Fin.last (c.length + 1) by ext; simp]
      simpa [R_chain] using hQ_lt_M (Fin.last c.length)
  let cB : LTSeries (PrimeSpectrum (B ⧸ (P.homogenization 0).toIdeal)) :=
    ⟨c.length + 1, fun k ↦ ⟨(R_chain k).map (Ideal.Quotient.mk (P.homogenization 0).toIdeal),
        by have := hR_prime k; exact Ideal.isPrime_map_quotientMk_of_isPrime (hR_ge k)⟩,
      fun k ↦ by
        change (R_chain k.castSucc).map (Ideal.Quotient.mk (P.homogenization 0).toIdeal) <
          (R_chain k.succ).map (Ideal.Quotient.mk (P.homogenization 0).toIdeal)
        have hlt := hR_step k
        refine lt_of_le_of_ne (Ideal.map_mono hlt.le) fun heq ↦ hlt.ne ?_
        have hpre := congrArg (Ideal.comap (Ideal.Quotient.mk (P.homogenization 0).toIdeal)) heq
        rwa [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
          Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
          ← RingHom.ker_eq_comap_bot, Ideal.mk_ker,
          sup_eq_left.mpr (hR_ge k.castSucc), sup_eq_left.mpr (hR_ge k.succ)] at hpre⟩
  have hdim_Phom_ge : ((d + 1 : ℕ) : WithBot ℕ∞) ≤ (dB : WithBot ℕ∞) := by
    rw [← hdim_B, show d + 1 = c.length + 1 by omega]; exact Order.LTSeries.length_le_krullDim cB
  have hdB_ge : d + 1 ≤ dB := by exact_mod_cast hdim_Phom_ge
  rw [hPhom_ht, hP_ht]; exact_mod_cast (by omega : hph ≤ hp)

private lemma ideal_X0_sup_rename_succ_height {n m : ℕ}
    {q : Fin m → MvPolynomial (Fin n) ℝ} (hmn : m ≤ n)
    (hdim : complexVarietyDim q = ((n - m : ℕ) : WithBot ℕ∞)) :
    let qC : Fin m → MvPolynomial (Fin n) ℂ := fun i ↦ MvPolynomial.map (algebraMap ℝ ℂ) (q i)
    let I_inf : Ideal (MvPolynomial (Fin (n + 1)) ℂ) :=
      Ideal.span (Set.range fun i ↦ MvPolynomial.rename Fin.succ (qC i)) ⊔
        Ideal.span {MvPolynomial.X 0}
    I_inf ≠ ⊤ ∧ I_inf.height = ((m + 1 : ℕ) : ℕ∞) := by
  intro qC I_inf
  obtain ⟨hqC_ne, _⟩ := complexPolyIdeal_ne_top_and_height_eq_of_complexVarietyDim_eq hmn hdim
  let φ : MvPolynomial (Fin (n + 1)) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ :=
    MvPolynomial.aeval (Fin.cons 0 MvPolynomial.X)
  let incl : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin (n + 1)) ℂ :=
    MvPolynomial.rename Fin.succ
  have hcomp : φ.comp incl = AlgHom.id ℂ (MvPolynomial (Fin n) ℂ) := by
    apply MvPolynomial.algHom_ext; intro j; simp [φ, incl]
  have hsurj : Function.Surjective φ.toRingHom := fun p ↦ ⟨incl p, DFunLike.congr_fun hcomp p⟩
  have hdiff : ∀ p : MvPolynomial (Fin (n + 1)) ℂ,
      p - incl (φ p) ∈ Ideal.span {(MvPolynomial.X 0 : MvPolynomial (Fin (n + 1)) ℂ)} := by
    intro p; induction p using MvPolynomial.induction_on with
    | C a => simp [φ, incl]
    | add f g hf hg => simpa only [map_add, add_sub_add_comm] using Ideal.add_mem _ hf hg
    | mul_X f k hf =>
      refine Fin.cases ?_ (fun j ↦ ?_) k
      · rw [show f * MvPolynomial.X 0 - incl (φ (f * MvPolynomial.X 0)) = f * MvPolynomial.X 0 by
          simp [φ]]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))
      · rw [show f * MvPolynomial.X j.succ - incl (φ (f * MvPolynomial.X j.succ)) =
            (f - incl (φ f)) * MvPolynomial.X j.succ by simp [φ, incl, sub_mul]]
        exact Ideal.mul_mem_right _ _ hf
  have hker_φ : RingHom.ker φ.toRingHom = Ideal.span {MvPolynomial.X 0} := by
    refine le_antisymm (fun p hp ↦ ?_) (Ideal.span_le.mpr ?_)
    · have hp0 : φ p = 0 := RingHom.mem_ker.mp hp; simpa [hp0] using hdiff p
    · rw [Set.singleton_subset_iff]; simp [φ]
  let ψ : MvPolynomial (Fin (n + 1)) ℂ →+* (MvPolynomial (Fin n) ℂ ⧸ complexPolyIdeal q) :=
    (Ideal.Quotient.mk (complexPolyIdeal q)).comp φ.toRingHom
  have hψ_surj : Function.Surjective ψ := Ideal.Quotient.mk_surjective.comp hsurj
  have hψ_ker : RingHom.ker ψ = I_inf := by
    rw [← RingHom.comap_ker, Ideal.mk_ker]
    have hmap_eq : complexPolyIdeal q =
        (Ideal.span (Set.range fun i ↦ incl (qC i))).map φ.toRingHom := by
      rw [complexPolyIdeal_eq_span_range, Ideal.map_span]; congr 1; ext p
      simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, by rw [← hi]; exact DFunLike.congr_fun hcomp (qC i)⟩,
        fun ⟨i, hi⟩ ↦ ⟨i, by rw [← hi]; exact (DFunLike.congr_fun hcomp (qC i)).symm⟩⟩
    rw [hmap_eq, Ideal.comap_map_of_surjective' φ.toRingHom hsurj, hker_φ]
  let e : (MvPolynomial (Fin (n + 1)) ℂ ⧸ I_inf) ≃+*
      (MvPolynomial (Fin n) ℂ ⧸ complexPolyIdeal q) :=
    (Ideal.quotEquivOfEq hψ_ker.symm).trans (RingHom.quotientKerEquivOfSurjective hψ_surj)
  have hI_ne : I_inf ≠ ⊤ := fun htop ↦ by
    have : Subsingleton (MvPolynomial (Fin (n + 1)) ℂ ⧸ I_inf) :=
      Ideal.Quotient.subsingleton_iff.mpr htop
    exact hqC_ne (Ideal.Quotient.subsingleton_iff.mp e.symm.subsingleton)
  refine ⟨hI_ne, ?_⟩
  have hdim_I : ringKrullDim (MvPolynomial (Fin (n + 1)) ℂ ⧸ I_inf) =
      ((n - m : ℕ) : WithBot ℕ∞) := by
    rw [ringKrullDim_eq_of_ringEquiv e, ← complexVarietyDim_eq_ringKrullDim_quotient, hdim]
  have hsum := mvPolynomial_height_add_ringKrullDim_quotient hI_ne
  let d : ℕ := n - m
  rw [hdim_I, show ((n - m : ℕ) : WithBot ℕ∞) = (d : WithBot ℕ∞) from rfl] at hsum
  lift I_inf.height to ℕ using Ideal.height_ne_top hI_ne with h
  have h_nat : h + d = n + 1 := by exact_mod_cast hsum
  exact_mod_cast (by omega : h = m + 1)

/-- If `∀ i, (F i).totalDegree ≤ 2`, `m ≤ n`, and
`complexVarietyDim (fun i ↦ homogeneousComponent 2 (F i)) = n - m`, then the inhomogeneous system
`F` itself satisfies `complexVarietyDim F = n - m`. -/
theorem complexVarietyDim_eq_of_topDegree_dim {n m : ℕ} {F : Fin m → MvPolynomial (Fin n) ℝ}
    (hF : ∀ i : Fin m, (F i).totalDegree ≤ 2) (hmn : m ≤ n)
    (hdim : complexVarietyDim (fun i ↦ MvPolynomial.homogeneousComponent 2 (F i)) =
      ((n - m : ℕ) : WithBot ℕ∞)) : complexVarietyDim F = ((n - m : ℕ) : WithBot ℕ∞) := by
  let q : Fin m → MvPolynomial (Fin n) ℝ := fun i ↦ MvPolynomial.homogeneousComponent 2 (F i)
  let FC : Fin m → MvPolynomial (Fin n) ℂ := fun i ↦ MvPolynomial.map (algebraMap ℝ ℂ) (F i)
  let qC : Fin m → MvPolynomial (Fin n) ℂ := fun i ↦ MvPolynomial.map (algebraMap ℝ ℂ) (q i)
  have hFC_deg : ∀ i : Fin m, (FC i).totalDegree ≤ 2 := fun i ↦
    totalDegree_le_of_forall_coeff_eq_zero fun s hs ↦ by
      rw [MvPolynomial.coeff_map, coeff_eq_zero_of_totalDegree_lt ((hF i).trans_lt hs), map_zero]
  have hqC_eq : ∀ i : Fin m, qC i = MvPolynomial.homogeneousComponent 2 (FC i) := fun i ↦ by
    ext s; by_cases hs : s.degree = 2 <;>
      simp [qC, q, FC, MvPolynomial.coeff_map, MvPolynomial.coeff_homogeneousComponent, hs]
  let f_hom : Fin m → MvPolynomial (Fin (n + 1)) ℂ := fun i ↦ quadHomogenize (FC i)
  let I_inf : Ideal (MvPolynomial (Fin (n + 1)) ℂ) :=
    Ideal.span (Set.range fun i ↦ MvPolynomial.rename Fin.succ (qC i)) ⊔
      Ideal.span {MvPolynomial.X 0}
  obtain ⟨hI_inf_ne, hI_inf_ht⟩ := ideal_X0_sup_rename_succ_height hmn hdim
  have hI_inf_le : I_inf ≤ Ideal.span (Set.range f_hom) ⊔ Ideal.span {MvPolynomial.X 0} := by
    refine sup_le (Ideal.span_le.mpr (Set.range_subset_iff.mpr fun i ↦ ?_)) le_sup_right
    rw [hqC_eq i, show MvPolynomial.rename Fin.succ (MvPolynomial.homogeneousComponent 2 (FC i)) =
      f_hom i - MvPolynomial.X 0 *
        (MvPolynomial.rename Fin.succ (MvPolynomial.homogeneousComponent 1 (FC i)) +
          MvPolynomial.X 0 *
            MvPolynomial.rename Fin.succ (MvPolynomial.homogeneousComponent 0 (FC i))) by
      simp only [f_hom, quadHomogenize]; ring]
    exact Ideal.sub_mem _ (Ideal.mem_sup_left (Ideal.subset_span ⟨i, rfl⟩))
      (Ideal.mem_sup_right (Ideal.mul_mem_right _ _
        (Ideal.subset_span (Set.mem_singleton (MvPolynomial.X 0)))))
  have hM_max : (RingHom.ker (MvPolynomial.constantCoeff :
      MvPolynomial (Fin (n + 1)) ℂ →+* ℂ)).IsMaximal := ker_constantCoeff_isMaximal
  have hf_hom_vars : Ideal.span (Set.range f_hom) ≤ RingHom.ker MvPolynomial.constantCoeff := by
    rw [Ideal.span_le, Set.range_subset_iff]; intro i
    exact RingHom.mem_ker.mpr ((isHomogeneous_quadHomogenize (FC i)).constantCoeff_eq_zero
      (by decide))
  have hf_hom_ht_le : (Ideal.span (Set.range f_hom)).height ≤ (m : ℕ∞) :=
    height_span_range_le (ne_top_of_le_ne_top hM_max.ne_top hf_hom_vars)
  have hCF_ne_top : complexPolyIdeal F ≠ ⊤ := fun htop ↦ by
    have h1 : (1 : MvPolynomial (Fin n) ℂ) ∈ Ideal.span (Set.range FC) := by
      rw [← complexPolyIdeal_eq_span_range, htop]; exact Submodule.mem_top
    obtain ⟨a, ha⟩ := Ideal.mem_span_range_iff_exists_fun.mp h1
    let K : ℕ := Finset.univ.sup fun i : Fin m ↦ (a i).totalDegree
    choose A hA_hom hA_dehom using fun i : Fin m ↦
      TauCeti.exists_isHomogeneous_dehomogenize_eq 0
        (Finset.le_sup (f := fun k : Fin m ↦ (a k).totalDegree) (Finset.mem_univ i))
    let H : MvPolynomial (Fin (n + 1)) ℂ := ∑ i : Fin m, A i * f_hom i
    have hH_hom : H.IsHomogeneous (K + 2) :=
      (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ (K + 2)).sum_mem fun i _ ↦
        (hA_hom i).mul (isHomogeneous_quadHomogenize (FC i))
    have hX_hom : (MvPolynomial.X 0 ^ (K + 2) : MvPolynomial (Fin (n + 1)) ℂ).IsHomogeneous
        (K + 2) := by simpa using (MvPolynomial.isHomogeneous_X ℂ (0 : Fin (n + 1))).pow (K + 2)
    have hH_eq : H = MvPolynomial.X 0 ^ (K + 2) :=
      TauCeti.dehomogenize_injOn 0 (K + 2) hH_hom hX_hom <| by
        simp only [H, map_sum, map_mul, map_pow, hA_dehom, TauCeti.dehomogenize_X,
          Fin.insertNth_apply_same, one_pow]
        have hf_dehom : ∀ i : Fin m, TauCeti.dehomogenize 0 (f_hom i) = FC i := fun i ↦
          dehomogenize_quadHomogenize (hFC_deg i)
        simp_rw [hf_dehom, ← smul_eq_mul]; exact ha
    have hX_rad : (MvPolynomial.X 0 : MvPolynomial (Fin (n + 1)) ℂ) ∈
        (Ideal.span (Set.range f_hom)).radical := Ideal.mem_radical_iff.mpr ⟨K + 2, by
      rw [← hH_eq]; exact Ideal.sum_mem _ fun i _ ↦
        Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)⟩
    have hI_le_rad : I_inf ≤ (Ideal.span (Set.range f_hom)).radical := hI_inf_le.trans
      (sup_le Ideal.le_radical (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hX_rad)))
    have hmin_rad : (Ideal.span (Set.range f_hom)).radical.minimalPrimes =
        (Ideal.span (Set.range f_hom)).minimalPrimes := by
      ext P; exact ⟨fun ⟨⟨hP, hle⟩, hmin⟩ ↦ ⟨⟨hP, Ideal.le_radical.trans hle⟩,
          fun Q ⟨hQ, hQle⟩ hQP ↦ hmin ⟨hQ, hQ.radical_le_iff.mpr hQle⟩ hQP⟩,
        fun ⟨⟨hP, hle⟩, hmin⟩ ↦ ⟨⟨hP, hP.radical_le_iff.mpr hle⟩,
          fun Q ⟨hQ, hQle⟩ hQP ↦ hmin ⟨hQ, Ideal.le_radical.trans hQle⟩ hQP⟩⟩
    have hrad_ht : (Ideal.span (Set.range f_hom)).radical.height =
        (Ideal.span (Set.range f_hom)).height := by
      rw [Ideal.height_eq_inf_minimalPrimes, Ideal.height_eq_inf_minimalPrimes, hmin_rad]
    have hbad : ((m + 1 : ℕ) : ℕ∞) ≤ (m : ℕ∞) :=
      hI_inf_ht.symm.trans_le ((Ideal.height_mono hI_le_rad).trans (hrad_ht.trans_le hf_hom_ht_le))
    have : m + 1 ≤ m := by exact_mod_cast hbad
    omega
  have hCF_ht_le : (complexPolyIdeal F).height ≤ (m : ℕ∞) := by
    rw [complexPolyIdeal_eq_span_range]
    exact height_span_range_le (complexPolyIdeal_eq_span_range F ▸ hCF_ne_top)
  have hCF_ht_ge : (m : ℕ∞) ≤ (complexPolyIdeal F).height := by
    rw [(complexPolyIdeal F).height_eq_inf_minimalPrimes]; refine le_iInf₂ fun P hP ↦ ?_
    have hP_prime : P.IsPrime := hP.1.1
    obtain ⟨hPhom_prime, _⟩ := isPrime_homogenization_zero hP_prime
    have hPhom_ht_le := height_homogenization_zero_le hP_prime
    have hf_in_Phom : Ideal.span (Set.range f_hom) ≤ (P.homogenization 0).toIdeal := by
      rw [Ideal.span_le, Set.range_subset_iff]; intro i; change f_hom i ∈ P.homogenization 0
      rw [Ideal.mem_homogenization_iff_of_isHomogeneous (isHomogeneous_quadHomogenize (FC i)),
        dehomogenize_quadHomogenize (hFC_deg i)]
      exact hP.1.2 (by rw [complexPolyIdeal_eq_span_range]; exact Ideal.subset_span ⟨i, rfl⟩)
    have hsup_ne_top : (P.homogenization 0).toIdeal ⊔ Ideal.span {MvPolynomial.X 0} ≠ ⊤ :=
      ne_top_of_le_ne_top hM_max.ne_top <| sup_le
        ((P.homogenization 0).isHomogeneous.le_ker_constantCoeff_of_ne_top
          (fun _ ↦ Nat.zero_lt_one) hPhom_prime.ne_top)
        (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (RingHom.mem_ker.mpr (by simp))))
    obtain ⟨Q, hQ⟩ := Ideal.nonempty_minimalPrimes hsup_ne_top
    have hQ_prime : Q.IsPrime := hQ.1.1
    have hPhom_le_Q : (P.homogenization 0).toIdeal ≤ Q := le_sup_left.trans hQ.1.2
    have hX0_in_Q : (MvPolynomial.X 0 : MvPolynomial (Fin (n + 1)) ℂ) ∈ Q :=
      (le_sup_right.trans hQ.1.2) (Ideal.subset_span (Set.mem_singleton _))
    have hm1_le_Q : ((m + 1 : ℕ) : ℕ∞) ≤ Q.height :=
      hI_inf_ht.symm.trans_le <| Ideal.height_mono <| hI_inf_le.trans
        (sup_le (hf_in_Phom.trans hPhom_le_Q)
          (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hX0_in_Q)))
    let B := MvPolynomial (Fin (n + 1)) ℂ; let Phom : Ideal B := (P.homogenization 0).toIdeal
    let Qbar : Ideal (B ⧸ Phom) := Q.map (Ideal.Quotient.mk Phom)
    have : IsDomain (B ⧸ Phom) := (Ideal.Quotient.isDomain_iff_prime Phom).mpr hPhom_prime
    have hQbar_prime : Qbar.IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime hPhom_le_Q
    let Jbar : Ideal (B ⧸ Phom) := Ideal.span {Ideal.Quotient.mk Phom (MvPolynomial.X 0)}
    have hQbar_min : Qbar ∈ Jbar.minimalPrimes := by
      have hJbar_eq : Jbar = (Ideal.span {MvPolynomial.X 0}).map (Ideal.Quotient.mk Phom) := by
        rw [Ideal.map_span, Set.image_singleton]
      refine ⟨⟨hQbar_prime, Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
        (Ideal.mem_map_of_mem _ hX0_in_Q))⟩, fun R ⟨hR_prime, hR_ge⟩ hRQ ↦ ?_⟩
      have hR_pre_ge : Phom ⊔ Ideal.span {MvPolynomial.X 0} ≤ R.comap (Ideal.Quotient.mk Phom) := by
        rw [hJbar_eq] at hR_ge; have hcomap := Ideal.comap_mono (f := Ideal.Quotient.mk Phom) hR_ge
        rwa [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker,
          sup_comm] at hcomap
      have hR_pre_le_Q : R.comap (Ideal.Quotient.mk Phom) ≤ Q := by
        have hmono := Ideal.comap_mono (f := Ideal.Quotient.mk Phom) hRQ
        rw [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker] at hmono
        exact hmono.trans (sup_le le_rfl hPhom_le_Q)
      have hpre_eq : R.comap (Ideal.Quotient.mk Phom) = Q :=
        le_antisymm hR_pre_le_Q (hQ.2 ⟨Ideal.comap_isPrime _ R, hR_pre_ge⟩ hR_pre_le_Q)
      have hmap := congrArg (Ideal.map (Ideal.Quotient.mk Phom)) hpre_eq
      rw [Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective] at hmap; exact hmap.symm.le
    have hQbar_ht_le : Qbar.height ≤ 1 :=
      Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes Jbar Qbar hQbar_min
    have : Algebra.FiniteType ℂ (B ⧸ Phom) :=
      Algebra.FiniteType.of_surjective _ (Ideal.Quotient.mkₐ_surjective ℂ _)
    have hcat_Qbar := Ideal.height_add_ringKrullDim_quotient_of_finiteType ℂ Qbar
    have hquot_eq : ringKrullDim ((B ⧸ Phom) ⧸ Qbar) = ringKrullDim (B ⧸ Q) :=
      ringKrullDim_eq_of_ringEquiv (DoubleQuot.quotQuotEquivQuotOfLE hPhom_le_Q)
    obtain ⟨hph, dPhom, hPhom_ht, hdim_Phom, hsum1⟩ :=
      exists_nat_height_and_krullDim hPhom_prime.ne_top
    obtain ⟨hq_nat, dQ, hQ_ht, hdQ, hsum2⟩ := exists_nat_height_and_krullDim hQ_prime.ne_top
    obtain ⟨hp_nat, _, hP_ht, _, _⟩ := exists_nat_height_and_krullDim hP_prime.ne_top
    obtain ⟨hqb, hqb_eq⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (by decide) hQbar_ht_le)
    rw [← hqb_eq, hquot_eq, hdQ] at hcat_Qbar
    have hdPhom_eq : hqb + dQ = dPhom := by exact_mod_cast hcat_Qbar.trans hdim_Phom
    rw [← hqb_eq] at hQbar_ht_le; rw [hPhom_ht, hP_ht] at hPhom_ht_le; rw [hQ_ht] at hm1_le_Q
    have hqb_le : hqb ≤ 1 := by exact_mod_cast hQbar_ht_le
    have hph_le : hph ≤ hp_nat := by exact_mod_cast hPhom_ht_le
    have hm1_le : m + 1 ≤ hq_nat := by exact_mod_cast hm1_le_Q
    rw [hP_ht]; exact_mod_cast (by omega : m ≤ hp_nat)
  have hCF_ht : (complexPolyIdeal F).height = (m : ℕ∞) := le_antisymm hCF_ht_le hCF_ht_ge
  obtain ⟨hF_nat, dF, hCF_ht', hdF, hdF_sum⟩ := exists_nat_height_and_krullDim hCF_ne_top
  have hm_eq : hF_nat = m := by exact_mod_cast hCF_ht'.symm.trans hCF_ht
  let d_sub : ℕ := n - m
  rw [complexVarietyDim_eq_ringKrullDim_quotient, hdF,
    show ((n - m : ℕ) : WithBot ℕ∞) = (d_sub : WithBot ℕ∞) from rfl]
  exact_mod_cast (by omega : dF = d_sub)

/-- Under `∀ i, (F i).totalDegree ≤ 2`, `∀ j, (G j).totalDegree ≤ 2`, `m ≤ n`,
`complexVarietyDim (fun i ↦ homogeneousComponent 2 (F i)) = n - m`, and `polyIdeal G = polyIdeal F`,
the `ℝ`-linear spans of `F` and `G` coincide. -/
theorem span_eq_of_polyIdeal_eq_of_topDegree_dim {n m N : ℕ}
    {F : Fin m → MvPolynomial (Fin n) ℝ} {G : Fin N → MvPolynomial (Fin n) ℝ}
    (hF : ∀ i : Fin m, (F i).totalDegree ≤ 2) (hG : ∀ j : Fin N, (G j).totalDegree ≤ 2)
    (hmn : m ≤ n)
    (hdim : complexVarietyDim (fun i ↦ MvPolynomial.homogeneousComponent 2 (F i)) =
      ((n - m : ℕ) : WithBot ℕ∞))
    (hId : polyIdeal G = polyIdeal F) :
    Submodule.span ℝ (Set.range F) = Submodule.span ℝ (Set.range G) :=
  (span_eq_of_subset_span_of_polyIdeal_eq hmn (complexVarietyDim_eq_of_topDegree_dim hF hmn hdim)
    (fun j ↦ mem_span_of_mem_polyIdeal_of_topDegree_dim hF hmn hdim
      (hId ▸ mem_polyIdeal_self G j) (hG j)) hId.symm).1

/-- Under `∀ i, (F i).totalDegree ≤ 2`, `∀ j, (G j).totalDegree ≤ 2`, `m ≤ n`,
`complexVarietyDim (fun i ↦ homogeneousComponent 2 (F i)) = n - m`, and `polyIdeal G = polyIdeal F`,
`spectrahedralShadow F x = spectrahedralShadow G x` for every `x : Fin n → ℝ`. -/
theorem spectrahedralShadow_invariant_of_topDegree_dim {n m N : ℕ}
    {F : Fin m → MvPolynomial (Fin n) ℝ} {G : Fin N → MvPolynomial (Fin n) ℝ}
    (hF : ∀ i : Fin m, (F i).totalDegree ≤ 2) (hG : ∀ j : Fin N, (G j).totalDegree ≤ 2)
    (hmn : m ≤ n)
    (hdim : complexVarietyDim (fun i ↦ MvPolynomial.homogeneousComponent 2 (F i)) =
      ((n - m : ℕ) : WithBot ℕ∞))
    (hId : polyIdeal G = polyIdeal F) (x : Fin n → ℝ) :
    spectrahedralShadow F x = spectrahedralShadow G x :=
  spectrahedralShadow_eq_of_span_eq (span_eq_of_polyIdeal_eq_of_topDegree_dim hF hG hmn hdim hId) x

/-- Let $F = (f_1, \dots, f_m)$ with $f_i \in \mathbb{R}[x_1, \dots, x_n]_{\le 2}$ and $m \le n$,
and let $q_i$ denote the homogeneous degree-two part of $f_i$. If
$\dim(\mathcal{V}_{\mathbb{C}}(q_1, \dots, q_m)) = n - m$, then $\mathcal{R}_F = \mathcal{R}_G$ for
every quadratic generator system $G = (g_1, \dots, g_N)$ in $\mathbb{R}[x_1, \dots, x_n]_{\le 2}$
satisfying $\mathcal{I}(G) = \mathcal{I}(F)$. -/
theorem sdpExactRegion_invariant_of_topDegree_dim {n m N : ℕ}
    {F : Fin m → MvPolynomial (Fin n) ℝ} {G : Fin N → MvPolynomial (Fin n) ℝ}
    (hF : ∀ i : Fin m, (F i).totalDegree ≤ 2) (hG : ∀ j : Fin N, (G j).totalDegree ≤ 2)
    (hmn : m ≤ n)
    (hdim : complexVarietyDim (fun i ↦ MvPolynomial.homogeneousComponent 2 (F i)) =
      ((n - m : ℕ) : WithBot ℕ∞))
    (hId : polyIdeal G = polyIdeal F) : sdpExactRegion F = sdpExactRegion G :=
  sdpExactRegion_eq_of_span_eq (span_eq_of_polyIdeal_eq_of_topDegree_dim hF hG hmn hdim hId)

end Theorem24

/-! ### 2. Corollary 2.5 (`revision1-arxiv.tex`, lines 517–520) -/

section Corollary25

attribute [local instance] MvPolynomial.weightedGradedAlgebra

private lemma degree_eq_sum_univ {r : ℕ} (d : Fin r →₀ ℕ) : d.degree = ∑ i : Fin r, d i := by
  change (∑ i ∈ d.support, d i) = ∑ i : Fin r, d i
  refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
  by_contra hne; exact hi (Finsupp.mem_support_iff.mpr hne)

/-- Monomial exponent vectors in `n` variables of total degree at most `2`, indexing the standard
monomial basis of $\mathbb{R}[x_1, \dots, x_n]_{\le 2}$. -/
abbrev QuadMonom (n : ℕ) : Type := { d : Fin n →₀ ℕ // d.degree ≤ 2 }

/-- Scoped `Fintype` instance on `QuadMonom n`. -/
scoped instance instFintypeQuadMonom (n : ℕ) : Fintype (QuadMonom n) :=
  Fintype.subtype ((Finset.range 3).biUnion (Finset.univ : Finset (Fin n)).finsuppAntidiag)
    fun d ↦ by
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_finsuppAntidiag,
        Finset.subset_univ, and_true, ← degree_eq_sum_univ]
      exact ⟨fun ⟨k, hk, hdk⟩ ↦ by omega, fun hd ↦ ⟨d.degree, by omega, rfl⟩⟩

/-- The quadratic polynomial in $\mathbb{R}[x_1, \dots, x_n]_{\le 2}$ with prescribed coefficients
`c : QuadMonom n → ℝ`. -/
noncomputable def quadPolyOfCoeff {n : ℕ} (c : QuadMonom n → ℝ) : MvPolynomial (Fin n) ℝ :=
  ∑ d : QuadMonom n, MvPolynomial.monomial d.1 (c d)

/-- Definitional expansion of `quadPolyOfCoeff`. -/
theorem quadPolyOfCoeff_def {n : ℕ} (c : QuadMonom n → ℝ) :
    quadPolyOfCoeff c = ∑ d : QuadMonom n, MvPolynomial.monomial d.1 (c d) := (rfl)

/-- Coefficient of `quadPolyOfCoeff c` at a monomial of degree `≤ 2`. -/
@[simp] theorem coeff_quadPolyOfCoeff_of_le {n : ℕ} (c : QuadMonom n → ℝ)
    {s : Fin n →₀ ℕ} (hs : s.degree ≤ 2) : (quadPolyOfCoeff c).coeff s = c ⟨s, hs⟩ := by
  rw [quadPolyOfCoeff_def, MvPolynomial.coeff_sum]
  have hfun : ∀ d : QuadMonom n,
      (MvPolynomial.monomial d.1 (c d)).coeff s = if d = ⟨s, hs⟩ then c ⟨s, hs⟩ else 0 := fun d ↦ by
    rw [MvPolynomial.coeff_monomial]
    by_cases hd : d = ⟨s, hs⟩
    · subst hd; simp
    · rw [ite_eq_right fun h ↦ hd (Subtype.ext h), ite_eq_right hd]
  simp_rw [hfun]; simp

/-- Coefficient of `quadPolyOfCoeff c` vanishes above total degree `2`. -/
@[simp] theorem coeff_quadPolyOfCoeff_of_gt {n : ℕ} (c : QuadMonom n → ℝ)
    {s : Fin n →₀ ℕ} (hs : 2 < s.degree) : (quadPolyOfCoeff c).coeff s = 0 := by
  rw [quadPolyOfCoeff_def, MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun d _ ↦ ?_
  rw [MvPolynomial.coeff_monomial, ite_eq_right]
  intro hds; have := d.2; rw [hds] at this; omega

/-- Every `quadPolyOfCoeff c` has total degree at most `2`. -/
theorem totalDegree_quadPolyOfCoeff_le {n : ℕ} (c : QuadMonom n → ℝ) :
    (quadPolyOfCoeff c).totalDegree ≤ 2 :=
  totalDegree_le_of_forall_coeff_eq_zero fun _ hs ↦ coeff_quadPolyOfCoeff_of_gt c hs

/-- The `m`-tuple of quadratic polynomials in $\mathbb{R}[x_1, \dots, x_n]_{\le 2}$ parameterized
by `c : Fin m × QuadMonom n → ℝ`. -/
noncomputable def quadSystemOfCoeff {n m : ℕ} (c : Fin m × QuadMonom n → ℝ) :
    Fin m → MvPolynomial (Fin n) ℝ := fun i ↦ quadPolyOfCoeff fun d ↦ c (i, d)

/-- Definitional expansion of `quadSystemOfCoeff`. -/
theorem quadSystemOfCoeff_def {n m : ℕ} (c : Fin m × QuadMonom n → ℝ) :
    quadSystemOfCoeff c = fun i ↦ quadPolyOfCoeff fun d ↦ c (i, d) := (rfl)

/-- Coordinatewise evaluation of `quadSystemOfCoeff`. -/
@[simp] theorem quadSystemOfCoeff_apply {n m : ℕ} (c : Fin m × QuadMonom n → ℝ) (i : Fin m) :
    quadSystemOfCoeff c i = quadPolyOfCoeff fun d ↦ c (i, d) := (rfl)

/-- Every polynomial in `quadSystemOfCoeff c` has total degree at most `2`. -/
theorem totalDegree_quadSystemOfCoeff_le {n m : ℕ} (c : Fin m × QuadMonom n → ℝ) (i : Fin m) :
    (quadSystemOfCoeff c i).totalDegree ≤ 2 := totalDegree_quadPolyOfCoeff_le _

/-- Canonical bijection between the coefficient space `Fin m × QuadMonom n → ℝ` and `m`-tuples of
polynomials in $\mathbb{R}[x_1, \dots, x_n]_{\le 2}$. -/
noncomputable def quadSystemOfCoeffEquiv (n m : ℕ) :
    (Fin m × QuadMonom n → ℝ) ≃
      { F : Fin m → MvPolynomial (Fin n) ℝ // ∀ i, (F i).totalDegree ≤ 2 } where
  toFun c := ⟨quadSystemOfCoeff c, totalDegree_quadSystemOfCoeff_le c⟩
  invFun F p := (F.1 p.1).coeff p.2.1
  left_inv c := by ext ⟨i, d⟩; exact coeff_quadPolyOfCoeff_of_le (fun d' ↦ c (i, d')) d.2
  right_inv F := by
    ext i s; dsimp only; by_cases hs : s.degree ≤ 2
    · rw [quadSystemOfCoeff_apply, coeff_quadPolyOfCoeff_of_le _ hs]
    · rw [quadSystemOfCoeff_apply, coeff_quadPolyOfCoeff_of_gt _ (not_le.mp hs),
        coeff_eq_zero_of_totalDegree_lt ((F.2 i).trans_lt (not_le.mp hs))]

/-- A polynomial $f \in \mathbb{R}[x_1, \dots, x_n]$ has degree `2` and full quadratic monomial
support: $\deg(f) = 2$ and every monomial of degree at most `2` appears with a nonzero
coefficient. -/
def HasFullQuadraticSupport {n : ℕ} (f : MvPolynomial (Fin n) ℝ) : Prop :=
  f.totalDegree = 2 ∧ ∀ d : Fin n →₀ ℕ, d.degree ≤ 2 → f.coeff d ≠ 0

/-- Unfolding characterization of `HasFullQuadraticSupport`. -/
@[simp] theorem hasFullQuadraticSupport_iff {n : ℕ} {f : MvPolynomial (Fin n) ℝ} :
    HasFullQuadraticSupport f ↔
      f.totalDegree = 2 ∧ ∀ d : Fin n →₀ ℕ, d.degree ≤ 2 → f.coeff d ≠ 0 := Iff.rfl

private lemma quadPolyOfCoeff_indicator {n : ℕ} {s₀ : Fin n →₀ ℕ} (hs₀ : s₀.degree ≤ 2) :
    quadPolyOfCoeff (fun d : QuadMonom n ↦ if d.1 = s₀ then (1 : ℝ) else 0) =
      MvPolynomial.monomial s₀ 1 := by
  ext s; rw [MvPolynomial.coeff_monomial]
  by_cases hs : s.degree ≤ 2
  · rw [coeff_quadPolyOfCoeff_of_le _ hs]; simp [eq_comm]
  · simp [coeff_quadPolyOfCoeff_of_gt _ (not_le.mp hs), show s₀ ≠ s from fun h ↦ hs (h ▸ hs₀)]

private lemma hasFullQuadraticSupport_quadPolyOfCoeff {n : ℕ} (hn : 1 ≤ n)
    {c : QuadMonom n → ℝ} (hc : ∀ d : QuadMonom n, c d ≠ 0) :
    HasFullQuadraticSupport (quadPolyOfCoeff c) := by
  rw [hasFullQuadraticSupport_iff]
  refine ⟨le_antisymm (totalDegree_quadPolyOfCoeff_le c) ?_, fun d hd ↦ ?_⟩
  · let s₂ : Fin n →₀ ℕ := Finsupp.single ⟨0, hn⟩ 2
    have hs₂_deg : s₂.degree = 2 := Finsupp.degree_single _ 2
    have hcoeff : (quadPolyOfCoeff c).coeff s₂ ≠ 0 := by
      rw [coeff_quadPolyOfCoeff_of_le c hs₂_deg.le]; exact hc ⟨s₂, hs₂_deg.le⟩
    exact hs₂_deg.symm.trans_le (Finset.le_sup (f := fun m : Fin n →₀ ℕ ↦ m.sum fun _ e ↦ e)
      (MvPolynomial.mem_support_iff.mpr hcoeff))
  · rw [coeff_quadPolyOfCoeff_of_le c hd]; exact hc ⟨d, hd⟩

private lemma basicOpen_zariskiOpen_dense_nonempty {σ : Type*}
    {P : MvPolynomial σ ℝ} (hP : P ≠ 0) :
    @IsOpen (σ → ℝ) (AlgebraicGeometry.affineZariskiTopology ℝ σ)
        { c | MvPolynomial.eval c P ≠ 0 } ∧
      @Dense (σ → ℝ) (AlgebraicGeometry.affineZariskiTopology ℝ σ)
        { c | MvPolynomial.eval c P ≠ 0 } ∧
      { c : σ → ℝ | MvPolynomial.eval c P ≠ 0 }.Nonempty := by
  let U : Set (σ → ℝ) := { c | MvPolynomial.eval c P ≠ 0 }
  have hopen : @IsOpen (σ → ℝ) (AlgebraicGeometry.affineZariskiTopology ℝ σ) U := by
    rw [AlgebraicGeometry.isOpen_affineZariski_iff]; refine ⟨Ideal.span {P}, ?_⟩; ext c
    simp only [MvPolynomial.mem_zeroLocus_iff, Set.mem_compl_iff, Set.mem_ofPred_eq, not_not, U]
    exact ⟨fun h ↦ by simpa using h P (Ideal.subset_span (Set.mem_singleton P)),
      fun h0 q hq ↦ by obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hq; simp [map_mul, h0]⟩
  have hvan : MvPolynomial.vanishingIdeal ℝ U = ⊥ := by
    refine le_antisymm (fun Q hQ ↦ ?_) bot_le
    have hPQ_univ : P * Q ∈ MvPolynomial.vanishingIdeal ℝ (Set.univ : Set (σ → ℝ)) := fun c _ ↦ by
      simp only [map_mul]; by_cases hc : MvPolynomial.eval c P = 0
      · simp [hc]
      · have hQc : MvPolynomial.aeval c Q = 0 := hQ c hc
        simp [hQc]
    rw [MvPolynomial.vanishingIdeal_univ, Submodule.mem_bot] at hPQ_univ
    exact (mul_eq_zero.mp hPQ_univ).resolve_left hP
  refine ⟨hopen, AlgebraicGeometry.dense_affineZariski_of_vanishingIdeal_eq_bot hvan, ?_⟩
  rw [Set.nonempty_iff_ne_empty]; intro hemp
  have h1 : (1 : MvPolynomial σ ℝ) ∈ MvPolynomial.vanishingIdeal ℝ U := by simp [U, hemp]
  rw [hvan, Submodule.mem_bot] at h1; exact one_ne_zero h1

/-! #### Square Macaulay matrix in degree `r + 1` on `Fin r` -/

private abbrev DegMonom (r d : ℕ) : Type := { α : Fin r →₀ ℕ // α.degree = d }
private instance instDecidableEqDegMonom (r d : ℕ) : DecidableEq (DegMonom r d) :=
  inferInstanceAs (DecidableEq { α : Fin r →₀ ℕ // α.degree = d })
private instance instFintypeDegMonom (r d : ℕ) : Fintype (DegMonom r d) :=
  Fintype.subtype ((Finset.univ : Finset (Fin r)).finsuppAntidiag d) fun α ↦ by
    simp [Finset.mem_finsuppAntidiag, ← degree_eq_sum_univ]

private lemma exists_two_le_of_degMonom {r : ℕ} (α : DegMonom r (r + 1)) :
    ∃ i : Fin r, 2 ≤ α.1 i := by
  by_contra hall; push Not at hall
  have hle : ∑ i : Fin r, α.1 i ≤ ∑ _i : Fin r, 1 :=
    Finset.sum_le_sum fun i _ ↦ Nat.lt_succ_iff.mp (hall i)
  have hdeg := α.2; rw [degree_eq_sum_univ] at hdeg
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hle
  omega

private noncomputable def macIdx {r : ℕ} (α : DegMonom r (r + 1)) : Fin r :=
  Classical.choose (exists_two_le_of_degMonom α)
private lemma two_le_macIdx {r : ℕ} (α : DegMonom r (r + 1)) : 2 ≤ α.1 (macIdx α) :=
  Classical.choose_spec (exists_two_le_of_degMonom α)
private noncomputable def macShift {r : ℕ} (α : DegMonom r (r + 1)) : Fin r →₀ ℕ :=
  α.1 - Finsupp.single (macIdx α) 2

private lemma macShift_add_single {r : ℕ} (α : DegMonom r (r + 1)) :
    macShift α + Finsupp.single (macIdx α) 2 = α.1 := by
  ext k; simp only [macShift, Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_apply]
  by_cases hk : k = macIdx α
  · subst hk; simp only [ite_true]; have := two_le_macIdx α; omega
  · rw [ite_eq_right (Ne.symm hk)]; omega

private lemma degree_macShift {r : ℕ} (α : DegMonom r (r + 1)) :
    (macShift α).degree + 2 = r + 1 := by
  have h := congrArg Finsupp.degree (macShift_add_single α)
  rwa [map_add, Finsupp.degree_single, α.2] at h

private noncomputable def macPoly {r : ℕ} {R : Type*} [CommRing R]
    (Q : Fin r → MvPolynomial (Fin r) R) (α : DegMonom r (r + 1)) : MvPolynomial (Fin r) R :=
  MvPolynomial.monomial (macShift α) 1 * Q (macIdx α)
private noncomputable def macMatrix {r : ℕ} {R : Type*} [CommRing R]
    (Q : Fin r → MvPolynomial (Fin r) R) : Matrix (DegMonom r (r + 1)) (DegMonom r (r + 1)) R :=
  Matrix.of fun α' α ↦ (macPoly Q α).coeff α'.1

private lemma map_macMatrix {r : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (Q : Fin r → MvPolynomial (Fin r) R) :
    φ.mapMatrix (macMatrix Q) = macMatrix (fun i ↦ MvPolynomial.map φ (Q i)) := by
  ext α' α; simp only [RingHom.mapMatrix_apply, Matrix.map_apply, macMatrix, Matrix.of_apply]
  rw [← MvPolynomial.coeff_map, macPoly, macPoly, map_mul, MvPolynomial.map_monomial, map_one]

private lemma macMatrix_X_sq {r : ℕ} {R : Type*} [CommRing R] :
    macMatrix (fun i : Fin r ↦ (MvPolynomial.X i ^ 2 : MvPolynomial (Fin r) R)) = 1 := by
  ext α' α; simp only [macMatrix, macPoly, Matrix.of_apply, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul_monomial, mul_one, macShift_add_single, MvPolynomial.coeff_monomial,
    Matrix.one_apply]
  rcases eq_or_ne α' α with rfl | h
  · simp
  · simp [h, show α.1 ≠ α'.1 from fun heq ↦ h (Subtype.ext heq.symm)]

private lemma macPoly_eq_sum_monomial {r : ℕ} {R : Type*} [CommRing R]
    {Q : Fin r → MvPolynomial (Fin r) R} (hQ : ∀ i : Fin r, (Q i).IsHomogeneous 2)
    (α : DegMonom r (r + 1)) :
    macPoly Q α = ∑ α' : DegMonom r (r + 1), MvPolynomial.monomial α'.1 (macMatrix Q α' α) := by
  have hhom : (macPoly Q α).IsHomogeneous (r + 1) :=
    degree_macShift α ▸ (MvPolynomial.isHomogeneous_monomial (1 : R) rfl).mul (hQ (macIdx α))
  ext s; rw [MvPolynomial.coeff_sum]; by_cases hs : s.degree = r + 1
  · let α₀ : DegMonom r (r + 1) := ⟨s, hs⟩
    have hfun : ∀ α' : DegMonom r (r + 1),
        (MvPolynomial.monomial α'.1 (macMatrix Q α' α)).coeff s =
          if α' = α₀ then (macPoly Q α).coeff s else 0 := fun α' ↦ by
      rw [MvPolynomial.coeff_monomial]; rcases eq_or_ne α' α₀ with rfl | hα
      · simp [macMatrix, α₀]
      · simp [hα, show α'.1 ≠ s from fun heq ↦ hα (Subtype.ext heq)]
    simp_rw [hfun]; simp
  · rw [← homogeneousComponent_eq_self_of_isHomogeneous hhom,
      MvPolynomial.coeff_homogeneousComponent, ite_eq_right hs]
    symm; refine Finset.sum_eq_zero fun α' _ ↦ ?_
    rw [MvPolynomial.coeff_monomial, ite_eq_right]; exact fun heq ↦ hs (heq ▸ α'.2)

private lemma X_pow_mem_span_of_isUnit_det_macMatrix {r : ℕ} {R : Type*} [CommRing R]
    {Q : Fin r → MvPolynomial (Fin r) R} (hQ : ∀ i : Fin r, (Q i).IsHomogeneous 2)
    (hu : IsUnit (macMatrix Q).det) (j : Fin r) :
    (MvPolynomial.X j ^ (r + 1) : MvPolynomial (Fin r) R) ∈ Ideal.span (Set.range Q) := by
  let M := macMatrix Q; let N := M⁻¹
  have hMN : M * N = 1 := Matrix.mul_nonsing_inv M hu
  let γ : DegMonom r (r + 1) := ⟨Finsupp.single j (r + 1), Finsupp.degree_single j (r + 1)⟩
  have hmem : (∑ α : DegMonom r (r + 1), MvPolynomial.C (N α γ) * macPoly Q α) ∈
      Ideal.span (Set.range Q) := Ideal.sum_mem _ fun α _ ↦ Ideal.mul_mem_left _ _
    (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨macIdx α, rfl⟩))
  have heq : (∑ α : DegMonom r (r + 1), MvPolynomial.C (N α γ) * macPoly Q α) =
      MvPolynomial.X j ^ (r + 1) := by
    simp_rw [macPoly_eq_sum_monomial hQ, Finset.mul_sum, MvPolynomial.C_mul_monomial]
    rw [Finset.sum_comm]
    have hinner : ∀ α' : DegMonom r (r + 1),
        (∑ α : DegMonom r (r + 1), MvPolynomial.monomial α'.1 (N α γ * M α' α)) =
          MvPolynomial.monomial α'.1 ((M * N) α' γ) := fun α' ↦ by
      rw [← map_sum, Matrix.mul_apply]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [Finset.sum_congr rfl fun α' _ ↦ hinner α', hMN]
    have hite : ∀ α' : DegMonom r (r + 1),
        MvPolynomial.monomial α'.1 ((1 : Matrix _ _ R) α' γ) =
          if α' = γ then MvPolynomial.monomial γ.1 (1 : R) else 0 := fun α' ↦ by
      rcases eq_or_ne α' γ with rfl | h
      · simp
      · simp [h]
    simp_rw [hite]; simp [γ, MvPolynomial.X_pow_eq_monomial]
  rwa [← heq]

/-! #### Universal quadratic family and Zariski-open density -/

private noncomputable def univQuadSys (n m : ℕ) :
    Fin m → MvPolynomial (Fin n) (MvPolynomial (Fin m × QuadMonom n) ℝ) :=
  fun i ↦ ∑ d : QuadMonom n, MvPolynomial.monomial d.1 (MvPolynomial.X (i, d))
private lemma map_eval_univQuadSys {n m : ℕ} (c : Fin m × QuadMonom n → ℝ) (i : Fin m) :
    MvPolynomial.map (MvPolynomial.eval c) (univQuadSys n m i) = quadSystemOfCoeff c i := by
  simp [univQuadSys, quadSystemOfCoeff_apply, quadPolyOfCoeff_def, MvPolynomial.map_monomial]
private lemma map_homogeneousComponent_comm {σ R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (k : ℕ) (p : MvPolynomial σ R) :
    MvPolynomial.map φ (MvPolynomial.homogeneousComponent k p) =
      MvPolynomial.homogeneousComponent k (MvPolynomial.map φ p) := by
  ext s; by_cases hs : s.degree = k <;>
    simp [MvPolynomial.coeff_map, MvPolynomial.coeff_homogeneousComponent, hs]
private lemma map_quadHomogenize_comm {n : ℕ} {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (p : MvPolynomial (Fin n) R) :
    MvPolynomial.map φ (quadHomogenize p) = quadHomogenize (MvPolynomial.map φ p) := by
  simp [quadHomogenize, MvPolynomial.map_rename, map_homogeneousComponent_comm,
    MvPolynomial.coeff_map]

private noncomputable def specVarHom {n : ℕ} (m : ℕ) (R : Type*) [CommSemiring R] :
    MvPolynomial (Fin n) R →+* MvPolynomial (Fin m) R :=
  (MvPolynomial.aeval fun k : Fin n ↦
    if hk : k.1 < m then (MvPolynomial.X ⟨k.1, hk⟩ : MvPolynomial (Fin m) R) else 0).toRingHom

private lemma map_specVarHom_comm {n : ℕ} (m : ℕ) {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (p : MvPolynomial (Fin n) R) :
    MvPolynomial.map φ (specVarHom m R p) = specVarHom m S (MvPolynomial.map φ p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [specVarHom]
  | add f g hf hg => rw [map_add, map_add, map_add, map_add, hf, hg]
  | mul_X f k hf =>
    rw [map_mul, map_mul, map_mul, hf]; by_cases hk : k.1 < m <;> simp [specVarHom, hk]

private lemma isHomogeneous_specVarHom {n : ℕ} (m : ℕ) {d : ℕ} {R : Type*} [CommSemiring R]
    {p : MvPolynomial (Fin n) R} (hp : p.IsHomogeneous d) : (specVarHom m R p).IsHomogeneous d := by
  conv_lhs => rw [← MvPolynomial.support_sum_monomial_coeff p]
  rw [map_sum]; refine (MvPolynomial.homogeneousSubmodule (Fin m) R d).sum_mem fun s hs ↦ ?_
  have hs_deg : (∑ k ∈ s.support, s k) = d := by
    simpa [Finsupp.weight_apply, Finsupp.sum] using hp (MvPolynomial.mem_support_iff.mp hs)
  have hmon_eq : specVarHom m R (MvPolynomial.monomial s (p.coeff s)) = MvPolynomial.C (p.coeff s) *
      ∏ k ∈ s.support, (if hk : k.1 < m then
        (MvPolynomial.X ⟨k.1, hk⟩ : MvPolynomial (Fin m) R) else 0) ^ s k := by
    change MvPolynomial.aeval _ (MvPolynomial.monomial s (p.coeff s)) = _
    rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod]
  rw [hmon_eq, ← hs_deg]
  have hprod : (∏ k ∈ s.support, (if hk : k.1 < m then
      (MvPolynomial.X ⟨k.1, hk⟩ : MvPolynomial (Fin m) R) else 0) ^ s k).IsHomogeneous
        (∑ k ∈ s.support, s k) := by
    induction s.support using Finset.cons_induction with
    | empty => simpa using MvPolynomial.isHomogeneous_one (Fin m) R
    | cons k t hkt ih =>
      rw [Finset.prod_cons, Finset.sum_cons]
      have hk1 : (if hk : k.1 < m then (MvPolynomial.X ⟨k.1, hk⟩ : MvPolynomial (Fin m) R)
          else 0).IsHomogeneous 1 := by
        split_ifs with hk
        · exact MvPolynomial.isHomogeneous_X R _
        · exact MvPolynomial.isHomogeneous_zero _ R 1
      exact (one_mul (s k) ▸ hk1.pow (s k)).mul ih
  simpa using (MvPolynomial.isHomogeneous_C _ (p.coeff s)).mul hprod

private lemma homogeneousComponent_eq_zero_of_isHomogeneous_ne {σ R : Type*} [CommSemiring R]
    {p : MvPolynomial σ R} {d k : ℕ} (hp : p.IsHomogeneous d) (hne : k ≠ d) :
    MvPolynomial.homogeneousComponent k p = 0 := by
  ext s; change (MvPolynomial.homogeneousComponent k p).coeff s = 0
  rw [← homogeneousComponent_eq_self_of_isHomogeneous hp,
    MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_homogeneousComponent]
  by_cases hs : s.degree = k
  · rw [ite_eq_left hs, ite_eq_right fun h ↦ hne (hs.symm.trans h)]
  · rw [ite_eq_right hs]

private noncomputable def suppPoly (n m : ℕ) : MvPolynomial (Fin m × QuadMonom n) ℝ :=
  ∏ p : Fin m × QuadMonom n, MvPolynomial.X p
private lemma suppPoly_ne_zero (n m : ℕ) : suppPoly n m ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun p _ ↦ MvPolynomial.X_ne_zero p
private lemma eval_suppPoly_ne_zero_iff {n m : ℕ} (c : Fin m × QuadMonom n → ℝ) :
    MvPolynomial.eval c (suppPoly n m) ≠ 0 ↔ ∀ p : Fin m × QuadMonom n, c p ≠ 0 := by
  simp [suppPoly, Finset.prod_ne_zero_iff]

private lemma exists_zariskiOpen_dense_of_detPoly_ne_zero {n m : ℕ} (hn : 1 ≤ n)
    {detPoly : MvPolynomial (Fin m × QuadMonom n) ℝ} (hdet : detPoly ≠ 0) :
    ∃ U : Set (Fin m × QuadMonom n → ℝ),
      @IsOpen _ (AlgebraicGeometry.affineZariskiTopology ℝ (Fin m × QuadMonom n)) U ∧
      @Dense _ (AlgebraicGeometry.affineZariskiTopology ℝ (Fin m × QuadMonom n)) U ∧
      U.Nonempty ∧
      ∀ c ∈ U, (∀ i : Fin m, HasFullQuadraticSupport (quadSystemOfCoeff c i)) ∧
        MvPolynomial.eval c detPoly ≠ 0 := by
  obtain ⟨hopen, hdense, hne⟩ :=
    basicOpen_zariskiOpen_dense_nonempty (mul_ne_zero (suppPoly_ne_zero n m) hdet)
  refine ⟨{ c | MvPolynomial.eval c (suppPoly n m * detPoly) ≠ 0 }, hopen, hdense, hne,
    fun c hc ↦ ?_⟩
  rw [Set.mem_ofPred_eq, map_mul, mul_ne_zero_iff] at hc
  exact ⟨fun i ↦ hasFullQuadraticSupport_quadPolyOfCoeff hn
    fun d ↦ (eval_suppPoly_ne_zero_iff c).mp hc.1 (i, d), hc.2⟩

/-- For `1 ≤ n` and `m ≤ n`, there exists a Zariski-open, Zariski-dense, nonempty subset `U` of
the quadratic coefficient space `Fin m × QuadMonom n → ℝ` on which every `F := quadSystemOfCoeff c`
has full quadratic monomial support, satisfies `complexVarietyDim q = n - m` on its degree-two
homogeneous part `q`, and has generator-invariant SDP exact region $\mathcal{R}_F$. -/
theorem exists_zariskiOpen_dense_fullSupport_topDegree_dim {n m : ℕ} (hn : 1 ≤ n) (hmn : m ≤ n) :
    ∃ U : Set (Fin m × QuadMonom n → ℝ),
      @IsOpen _ (AlgebraicGeometry.affineZariskiTopology ℝ (Fin m × QuadMonom n)) U ∧
      @Dense _ (AlgebraicGeometry.affineZariskiTopology ℝ (Fin m × QuadMonom n)) U ∧
      U.Nonempty ∧
      ∀ c ∈ U,
        (∀ i : Fin m, HasFullQuadraticSupport (quadSystemOfCoeff c i)) ∧
        complexVarietyDim (fun i ↦ MvPolynomial.homogeneousComponent 2 (quadSystemOfCoeff c i)) =
          ((n - m : ℕ) : WithBot ℕ∞) ∧
        ∀ {N : ℕ} (G : Fin N → MvPolynomial (Fin n) ℝ),
          (∀ j : Fin N, (G j).totalDegree ≤ 2) → polyIdeal G = polyIdeal (quadSystemOfCoeff c) →
          sdpExactRegion (quadSystemOfCoeff c) = sdpExactRegion G := by
  let Q_univ : Fin m → MvPolynomial (Fin m) (MvPolynomial (Fin m × QuadMonom n) ℝ) := fun i ↦
    specVarHom m _ (MvPolynomial.homogeneousComponent 2 (univQuadSys n m i))
  let detPoly : MvPolynomial (Fin m × QuadMonom n) ℝ :=
    if m = 0 then 1 else (macMatrix Q_univ).det
  have hdet_ne : detPoly ≠ 0 := by
    by_cases hm0 : m = 0
    · simp [detPoly, hm0]
    · simp only [detPoly, ite_eq_right hm0]
      let c₀ : Fin m × QuadMonom n → ℝ := fun ⟨i, d⟩ ↦
        if d.1 = Finsupp.single (Fin.castLE hmn i) 2 then 1 else 0
      have hspec_c₀ : ∀ i : Fin m, MvPolynomial.map (MvPolynomial.eval c₀) (Q_univ i) =
          (MvPolynomial.X i ^ 2 : MvPolynomial (Fin m) ℝ) := fun i ↦ by
        change MvPolynomial.map (MvPolynomial.eval c₀)
          (specVarHom m _ (MvPolynomial.homogeneousComponent 2 (univQuadSys n m i))) = _
        rw [map_specVarHom_comm, map_homogeneousComponent_comm, map_eval_univQuadSys]
        have hF₀ : quadSystemOfCoeff c₀ i = MvPolynomial.X (Fin.castLE hmn i) ^ 2 := by
          rw [quadSystemOfCoeff_apply, quadPolyOfCoeff_indicator (Finsupp.degree_single _ 2).le,
            MvPolynomial.X_pow_eq_monomial]
        rw [hF₀, homogeneousComponent_eq_self_of_isHomogeneous]
        · simp [specVarHom]
        · simpa [pow_two] using (MvPolynomial.isHomogeneous_X ℝ (Fin.castLE hmn i)).mul
            (MvPolynomial.isHomogeneous_X ℝ (Fin.castLE hmn i))
      intro hzero; have hev := congrArg (MvPolynomial.eval c₀) hzero
      rw [map_zero, RingHom.map_det, map_macMatrix] at hev; simp_rw [hspec_c₀] at hev
      rw [macMatrix_X_sq, Matrix.det_one] at hev; exact one_ne_zero hev
  obtain ⟨U, hopen, hdense, hne, hU⟩ := exists_zariskiOpen_dense_of_detPoly_ne_zero hn hdet_ne
  refine ⟨U, hopen, hdense, hne, fun c hc ↦ ?_⟩; obtain ⟨hfull, hdet_c⟩ := hU c hc
  have hdim :
      complexVarietyDim (fun i ↦ MvPolynomial.homogeneousComponent 2 (quadSystemOfCoeff c i)) =
        ((n - m : ℕ) : WithBot ℕ∞) := by
    let q : Fin m → MvPolynomial (Fin n) ℝ :=
      fun i ↦ MvPolynomial.homogeneousComponent 2 (quadSystemOfCoeff c i)
    let qC : Fin m → MvPolynomial (Fin n) ℂ := fun i ↦ MvPolynomial.map (algebraMap ℝ ℂ) (q i)
    have hqC_hom : ∀ i : Fin m, (qC i).IsHomogeneous 2 := fun i ↦ by
      rw [show qC i = MvPolynomial.homogeneousComponent 2
          (MvPolynomial.map (algebraMap ℝ ℂ) (quadSystemOfCoeff c i)) from
        map_homogeneousComponent_comm (algebraMap ℝ ℂ) 2 _]
      exact MvPolynomial.homogeneousComponent_isHomogeneous 2 _
    have hqC_vars : complexPolyIdeal q ≤ RingHom.ker MvPolynomial.constantCoeff := by
      rw [complexPolyIdeal_eq_span_range, Ideal.span_le, Set.range_subset_iff]; intro i
      exact RingHom.mem_ker.mpr ((hqC_hom i).constantCoeff_eq_zero (by decide))
    have hqC_ne_top : complexPolyIdeal q ≠ ⊤ :=
      ne_top_of_le_ne_top (ker_constantCoeff_isMaximal (σ := Fin n) (K := ℂ)).ne_top hqC_vars
    have hht_le : (complexPolyIdeal q).height ≤ (m : ℕ∞) := by
      rw [complexPolyIdeal_eq_span_range]
      exact height_span_range_le (complexPolyIdeal_eq_span_range q ▸ hqC_ne_top)
    have hht_ge : (m : ℕ∞) ≤ (complexPolyIdeal q).height := by
      by_cases hm0 : m = 0
      · subst hm0; simp
      · simp only [detPoly, ite_eq_right hm0] at hdet_c
        let qC_spec : Fin m → MvPolynomial (Fin m) ℂ := fun i ↦ specVarHom m ℂ (qC i)
        have hqC_spec_hom : ∀ i : Fin m, (qC_spec i).IsHomogeneous 2 := fun i ↦
          isHomogeneous_specVarHom m (hqC_hom i)
        have hdet_qC : (macMatrix qC_spec).det ≠ 0 := by
          have h1 : algebraMap ℝ ℂ (MvPolynomial.eval c (macMatrix Q_univ).det) ≠ 0 :=
            (map_ne_zero (algebraMap ℝ ℂ)).mpr hdet_c
          rw [RingHom.map_det, map_macMatrix, RingHom.map_det, map_macMatrix] at h1
          have hfun : (fun i : Fin m ↦ MvPolynomial.map (algebraMap ℝ ℂ)
              (MvPolynomial.map (MvPolynomial.eval c) (Q_univ i))) = qC_spec := by
            ext i : 1
            change MvPolynomial.map (algebraMap ℝ ℂ) (MvPolynomial.map (MvPolynomial.eval c)
              (specVarHom m _ (MvPolynomial.homogeneousComponent 2 (univQuadSys n m i)))) =
              specVarHom m ℂ (MvPolynomial.map (algebraMap ℝ ℂ)
                (MvPolynomial.homogeneousComponent 2 (quadSystemOfCoeff c i)))
            rw [map_specVarHom_comm, map_homogeneousComponent_comm, map_eval_univQuadSys,
              map_specVarHom_comm]
          rwa [hfun] at h1
        have hX_pow : ∀ j : Fin m, (MvPolynomial.X j ^ (m + 1) : MvPolynomial (Fin m) ℂ) ∈
            Ideal.span (Set.range qC_spec) :=
          X_pow_mem_span_of_isUnit_det_macMatrix hqC_spec_hom (IsUnit.mk0 _ hdet_qC)
        have hI_hom : (complexPolyIdeal q).IsHomogeneous
            (MvPolynomial.weightedHomogeneousSubmodule ℂ fun _ : Fin n ↦ 1) := by
          rw [complexPolyIdeal_eq_span_range]
          exact Ideal.isHomogeneous_span_weightedHomogeneous _ fun _ ⟨i, h⟩ ↦ ⟨2, h ▸ hqC_hom i⟩
        let g : Fin n → MvPolynomial (Fin m) ℂ := fun k ↦
          if hk : k.1 < m then MvPolynomial.X ⟨k.1, hk⟩ else 0
        have hmap_eq : Ideal.span (Set.range qC_spec) =
            (complexPolyIdeal q).map (MvPolynomial.aeval g).toRingHom := by
          rw [complexPolyIdeal_eq_span_range, Ideal.map_span]; congr 1; ext p
          simp only [Set.mem_range, Set.mem_image, exists_exists_eq_and]; rfl
        simpa using hI_hom.card_le_height_of_aeval_injection_prime
          (fun _ ↦ Nat.zero_lt_one) (Fin.castLEEmb hmn) g
          (fun j ↦ by simp [g, j.2]) (fun k ↦ by dsimp only [g]; split_ifs <;> simp)
          (fun R hR_prime hR_ge j ↦ hR_prime.mem_of_pow_mem (m + 1) (hR_ge (hmap_eq ▸ hX_pow j)))
    have hht_eq : (complexPolyIdeal q).height = (m : ℕ∞) := le_antisymm hht_le hht_ge
    obtain ⟨hq_nat, dq, hq_ht', hdq, hdq_sum⟩ := exists_nat_height_and_krullDim hqC_ne_top
    have hm_eq : hq_nat = m := by exact_mod_cast hq_ht'.symm.trans hht_eq
    let d_sub : ℕ := n - m
    rw [complexVarietyDim_eq_ringKrullDim_quotient, hdq,
      show ((n - m : ℕ) : WithBot ℕ∞) = (d_sub : WithBot ℕ∞) from rfl]
    exact_mod_cast (by omega : dq = d_sub)
  exact ⟨hfull, hdim, fun G hG hId ↦
    sdpExactRegion_invariant_of_topDegree_dim (totalDegree_quadSystemOfCoeff_le c) hG hmn hdim hId⟩

/-- For `1 ≤ n` and any number of polynomials `m : ℕ`, there exists a Zariski-open, Zariski-dense,
nonempty subset `U` of the quadratic coefficient space `Fin m × QuadMonom n → ℝ` such that for
every `c ∈ U`, the system `F := quadSystemOfCoeff c` consists of degree-`2` polynomials with full
quadratic monomial support and its SDP exact region $\mathcal{R}_F$ is invariant under every
quadratic generator change preserving $\mathcal{I}(F)$. -/
theorem exists_zariskiOpen_dense_fullSupport_sdpExactRegion_invariant {n m : ℕ} (hn : 1 ≤ n) :
    ∃ U : Set (Fin m × QuadMonom n → ℝ),
      @IsOpen _ (AlgebraicGeometry.affineZariskiTopology ℝ (Fin m × QuadMonom n)) U ∧
      @Dense _ (AlgebraicGeometry.affineZariskiTopology ℝ (Fin m × QuadMonom n)) U ∧
      U.Nonempty ∧
      ∀ c ∈ U,
        (∀ i : Fin m, HasFullQuadraticSupport (quadSystemOfCoeff c i)) ∧
        ∀ {N : ℕ} (G : Fin N → MvPolynomial (Fin n) ℝ),
          (∀ j : Fin N, (G j).totalDegree ≤ 2) → polyIdeal G = polyIdeal (quadSystemOfCoeff c) →
          sdpExactRegion (quadSystemOfCoeff c) = sdpExactRegion G := by
  rcases le_or_gt m n with hmn | hnm
  · obtain ⟨U, hopen, hdense, hne, hU⟩ :=
      exists_zariskiOpen_dense_fullSupport_topDegree_dim hn hmn
    exact ⟨U, hopen, hdense, hne, fun c hc ↦ ⟨(hU c hc).1, (hU c hc).2.2⟩⟩
  · have hnm' : n + 1 ≤ m := hnm
    let Q_univ : Fin (n + 1) →
        MvPolynomial (Fin (n + 1)) (MvPolynomial (Fin m × QuadMonom n) ℝ) :=
      fun i ↦ quadHomogenize (univQuadSys n m (Fin.castLE hnm' i))
    let detPoly : MvPolynomial (Fin m × QuadMonom n) ℝ := (macMatrix Q_univ).det
    have hdet_ne : detPoly ≠ 0 := by
      let c₁ : Fin m × QuadMonom n → ℝ := fun ⟨k, d⟩ ↦
        if k.1 = 0 then (if d.1 = 0 then 1 else 0)
        else if hk : k.1 - 1 < n then (if d.1 = Finsupp.single ⟨k.1 - 1, hk⟩ 2 then 1 else 0)
        else 0
      have hspec_c₁ : ∀ i : Fin (n + 1), MvPolynomial.map (MvPolynomial.eval c₁) (Q_univ i) =
          (MvPolynomial.X i ^ 2 : MvPolynomial (Fin (n + 1)) ℝ) := by
        refine Fin.cases ?_ (fun j ↦ ?_)
        · simp only [Q_univ, map_quadHomogenize_comm, map_eval_univQuadSys]
          have hF0 : quadSystemOfCoeff c₁ (Fin.castLE hnm' 0) = 1 := by
            simpa [quadSystemOfCoeff_apply, c₁] using
              quadPolyOfCoeff_indicator (s₀ := (0 : Fin n →₀ ℕ)) (by simp)
          have h10 := MvPolynomial.isHomogeneous_one (Fin n) ℝ
          rw [hF0]; simp [quadHomogenize, homogeneousComponent_eq_self_of_isHomogeneous h10,
            homogeneousComponent_eq_zero_of_isHomogeneous_ne h10 (by decide : 1 ≠ 0),
            homogeneousComponent_eq_zero_of_isHomogeneous_ne h10 (by decide : 2 ≠ 0)]
        · simp only [Q_univ, map_quadHomogenize_comm, map_eval_univQuadSys]
          have hFj : quadSystemOfCoeff c₁ (Fin.castLE hnm' j.succ) = MvPolynomial.X j ^ 2 := by
            simpa [quadSystemOfCoeff_apply, c₁, j.2, MvPolynomial.X_pow_eq_monomial] using
              quadPolyOfCoeff_indicator (Finsupp.degree_single j 2).le
          have hX2_hom : (MvPolynomial.X j ^ 2 : MvPolynomial (Fin n) ℝ).IsHomogeneous 2 := by
            simpa [pow_two] using (MvPolynomial.isHomogeneous_X ℝ j).mul
              (MvPolynomial.isHomogeneous_X ℝ j)
          rw [hFj]; simp [quadHomogenize, homogeneousComponent_eq_self_of_isHomogeneous hX2_hom,
            homogeneousComponent_eq_zero_of_isHomogeneous_ne hX2_hom (by decide : 1 ≠ 2),
            homogeneousComponent_eq_zero_of_isHomogeneous_ne hX2_hom (by decide : 0 ≠ 2)]
      intro hzero; have hev := congrArg (MvPolynomial.eval c₁) hzero
      rw [map_zero, RingHom.map_det, map_macMatrix] at hev; simp_rw [hspec_c₁] at hev
      rw [macMatrix_X_sq, Matrix.det_one] at hev; exact one_ne_zero hev
    obtain ⟨U, hopen, hdense, hne, hU⟩ := exists_zariskiOpen_dense_of_detPoly_ne_zero hn hdet_ne
    refine ⟨U, hopen, hdense, hne, fun c hc ↦ ?_⟩; obtain ⟨hfull, hdet_c⟩ := hU c hc
    refine ⟨hfull, fun G _ hId ↦ ?_⟩
    let F := quadSystemOfCoeff c
    let Q_c : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℝ :=
      fun i ↦ quadHomogenize (F (Fin.castLE hnm' i))
    have hdet_Qc : (macMatrix Q_c).det ≠ 0 := by
      have heq : MvPolynomial.eval c detPoly = (macMatrix Q_c).det := by
        simp only [detPoly, RingHom.map_det, map_macMatrix]; congr 1; ext i : 1
        simp [Q_univ, Q_c, F, map_quadHomogenize_comm, map_eval_univQuadSys]
      rwa [← heq]
    have hX0_mem : (MvPolynomial.X 0 ^ (n + 2) : MvPolynomial (Fin (n + 1)) ℝ) ∈
        Ideal.span (Set.range Q_c) :=
      X_pow_mem_span_of_isUnit_det_macMatrix (fun _ ↦ isHomogeneous_quadHomogenize _)
        (IsUnit.mk0 _ hdet_Qc) 0
    have h1_mem : (1 : MvPolynomial (Fin n) ℝ) ∈ polyIdeal F := by
      have hmap_le : (Ideal.span (Set.range Q_c)).map (TauCeti.dehomogenize (R := ℝ) 0) ≤
          polyIdeal F := by
        rw [Ideal.map_span, Ideal.span_le]; rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
        change TauCeti.dehomogenize 0 (quadHomogenize (F (Fin.castLE hnm' i))) ∈ polyIdeal F
        rw [dehomogenize_quadHomogenize (totalDegree_quadSystemOfCoeff_le c _)]
        exact mem_polyIdeal_self F _
      refine hmap_le ?_
      rw [show (1 : MvPolynomial (Fin n) ℝ) = TauCeti.dehomogenize (R := ℝ) 0
          (MvPolynomial.X 0 ^ (n + 2) : MvPolynomial (Fin (n + 1)) ℝ) by
        simp [TauCeti.dehomogenize_X]]
      exact Ideal.mem_map_of_mem _ hX0_mem
    have hVF : realVariety F = ∅ := by
      ext x; simp only [Set.mem_empty_iff_false, iff_false]; intro hx
      obtain ⟨a, ha⟩ := mem_polyIdeal_iff_exists_fin.mp h1_mem
      have h0 : MvPolynomial.eval x (1 : MvPolynomial (Fin n) ℝ) = 0 := by
        rw [ha, map_sum]; exact Finset.sum_eq_zero fun i _ ↦ by
          rw [map_mul, (mem_realVariety_iff.mp hx) i, mul_zero]
      rw [map_one] at h0; exact one_ne_zero h0
    have hVG : realVariety G = ∅ := by rw [realVariety_eq_of_polyIdeal_eq hId, hVF]
    rw [(sdpExactRegion_eq_empty_iff F).mpr hVF, (sdpExactRegion_eq_empty_iff G).mpr hVG]

end Corollary25

/-! ### 3. Example 2.6 (`\label{ex:Rf_diff}`, `revision1-arxiv.tex`, lines 529–536) -/

section Example26

open MvPolynomial

/-- Single-generator linear polynomial system $F = (x_1 - x_2)$ in $\mathbb{R}[x_1, x_2]$. -/
noncomputable def ex26F : Fin 1 → MvPolynomial (Fin 2) ℝ := ![X 0 - X 1]

/-- Definitional formula for `ex26F`. -/
theorem ex26F_def : ex26F = ![X 0 - X 1] := (rfl)

/-- Two-generator polynomial system $G = (x_1 - x_2, x_1^2 - x_1 x_2 + x_1 - x_2)$ in
$\mathbb{R}[x_1, x_2]$. -/
noncomputable def ex26G : Fin 2 → MvPolynomial (Fin 2) ℝ :=
  ![X 0 - X 1, X 0 ^ 2 - X 0 * X 1 + X 0 - X 1]

/-- Definitional formula for `ex26G`. -/
theorem ex26G_def : ex26G = ![X 0 - X 1, X 0 ^ 2 - X 0 * X 1 + X 0 - X 1] := (rfl)

/-- Symmetric $2 \times 2$ objective matrix
$C = \begin{bmatrix} -1/2 & -1 \\ -1 & 5 \end{bmatrix}$. -/
noncomputable def ex26C : Matrix.SymmFrobenius (Fin 2) :=
  Matrix.SymmFrobenius.ofIsSymm !![(-1 / 2 : ℝ), -1; -1, 5]
    (by ext i j; fin_cases i <;> fin_cases j <;> rfl)

/-- Matrix expansion of `ex26C.toMatrix`. -/
@[simp] theorem ex26C_toMatrix : ex26C.toMatrix = !![(-1 / 2 : ℝ), -1; -1, 5] :=
  Matrix.SymmFrobenius.toMatrix_ofIsSymm _ _

/-- Linear objective vector $c = (2, 2)^\top \in \mathbb{R}^2$. -/
def ex26c : Fin 2 → ℝ := ![2, 2]

/-- Definitional formula for `ex26c`. -/
theorem ex26c_def : ex26c = ![2, 2] := (rfl)

/-- The generator systems `ex26F` and `ex26G` span the same polynomial ideal because
$x_1^2 - x_1 x_2 + x_1 - x_2 = (x_1 + 1)(x_1 - x_2)$. -/
theorem ex26_polyIdeal_eq : polyIdeal ex26F = polyIdeal ex26G := by
  refine le_antisymm (polyIdeal_le_iff.mpr fun i ↦ ?_) (polyIdeal_le_iff.mpr fun i ↦ ?_)
  · have h0 : ex26F 0 = ex26G 0 := by rw [ex26F_def, ex26G_def]; rfl
    rw [Subsingleton.elim i 0, h0]; exact mem_polyIdeal_self ex26G 0
  · revert i; rw [Fin.forall_fin_two]; refine ⟨?_, ?_⟩
    · have h0 : ex26G 0 = ex26F 0 := by rw [ex26F_def, ex26G_def]; rfl
      rw [h0]; exact mem_polyIdeal_self ex26F 0
    · have h1 : ex26G 1 = (X 0 + 1) * ex26F 0 := by rw [ex26G_def, ex26F_def]; simp; ring
      rw [h1]; exact Ideal.mul_mem_left _ _ (mem_polyIdeal_self ex26F 0)

private lemma ex26_lin_eq_quadPoly :
    (X 0 - X 1 : MvPolynomial (Fin 2) ℝ) = quadPoly 0 ![1 / 2, -1 / 2] 0 := by
  rw [quadPoly_def]; simp only [Fin.sum_univ_two, Matrix.zero_apply, map_zero, zero_mul, add_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one]; norm_num [← map_mul]; ring

private lemma ex26G1_eq_quadPoly :
    ex26G 1 = quadPoly !![(1 : ℝ), -1 / 2; -1 / 2, 0] ![1 / 2, -1 / 2] 0 := by
  have hC : (C (1 / 2 : ℝ) : MvPolynomial (Fin 2) ℝ) * 2 = 1 := by
    rw [← map_ofNat C 2, ← map_mul]; norm_num
  rw [ex26G_def, quadPoly_def]
  simp only [Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]; norm_num [← map_mul]
  calc X 0 ^ 2 - X 0 * X 1 + X 0 - X 1
    _ = X 0 ^ 2 - X 0 * X 1 * ((C (1 / 2 : ℝ) : MvPolynomial (Fin 2) ℝ) * 2) + X 0 - X 1 := by
      rw [hC]; ring
    _ = _ := by ring

private lemma ex26F_quadMatrix_zero : (quadMatrix (ex26F 0)).toMatrix = 0 := by
  have h0 : ex26F 0 = quadPoly (0 : Matrix.SymmFrobenius (Fin 2)).toMatrix ![1 / 2, -1 / 2] 0 := by
    simpa [ex26F_def] using ex26_lin_eq_quadPoly
  rw [h0, quadMatrix_quadPoly]; rfl

private lemma ex26G_quadMatrix_zero : (quadMatrix (ex26G 0)).toMatrix = 0 := by
  have h0 : ex26G 0 = ex26F 0 := by rw [ex26G_def, ex26F_def]; rfl
  rw [h0, ex26F_quadMatrix_zero]

private lemma ex26G_quadMatrix_one :
    (quadMatrix (ex26G 1)).toMatrix = !![(1 : ℝ), -1 / 2; -1 / 2, 0] := by
  let A : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.ofIsSymm
    !![(1 : ℝ), -1 / 2; -1 / 2, 0] (by ext i j; fin_cases i <;> fin_cases j <;> rfl)
  change (quadMatrix (ex26G 1)).toMatrix = A.toMatrix; rw [ex26G1_eq_quadPoly]
  exact congrArg Matrix.SymmFrobenius.toMatrix (quadMatrix_quadPoly A ![1 / 2, -1 / 2] 0)

private lemma ex26G_quadLinear (i : Fin 2) : quadLinear (ex26G i) = ![1 / 2, -1 / 2] := by
  revert i; rw [Fin.forall_fin_two]; refine ⟨?_, ?_⟩
  · have h0 : ex26G 0 = quadPoly 0 ![1 / 2, -1 / 2] 0 := by
      simpa [ex26G_def] using ex26_lin_eq_quadPoly
    rw [h0, quadLinear_quadPoly]
  · rw [ex26G1_eq_quadPoly, quadLinear_quadPoly]

private lemma ex26G_hessian_eq (lam : Fin 2 → ℝ) :
    lagrangianHessian ex26G ex26C lam = !![-1 / 2 - lam 1, -1 + lam 1 / 2; -1 + lam 1 / 2, 5] := by
  ext i j; rw [lagrangianHessian_apply, Fin.sum_univ_two, ex26C_toMatrix, ex26G_quadMatrix_zero,
    ex26G_quadMatrix_one]; fin_cases i <;> fin_cases j <;> simp <;> ring

private lemma ex26_hessian_neg_one_posDef (l₀ : ℝ) :
    (lagrangianHessian ex26G ex26C ![l₀, -1]).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  have hHerm : (lagrangianHessian ex26G ex26C ![l₀, -1]).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact isSymm_lagrangianHessian ex26G ex26C ![l₀, -1]
  refine ⟨hHerm, fun v hv ↦ ?_⟩; rw [ex26G_hessian_eq]
  have hquad : star v ⬝ᵥ !![-1 / 2 - (![l₀, -1] : Fin 2 → ℝ) 1, -1 + (![l₀, -1] : Fin 2 → ℝ) 1 / 2;
      -1 + (![l₀, -1] : Fin 2 → ℝ) 1 / 2, 5] *ᵥ v =
      (1 / 2 : ℝ) * (v 0 - 3 * v 1) ^ 2 + (1 / 2 : ℝ) * v 1 ^ 2 := by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
  rw [hquad]; by_cases hv1 : v 1 = 0
  · have hv0 : v 0 ≠ 0 := fun hv0 ↦ hv (by ext i; fin_cases i <;> assumption)
    rw [hv1]; simp only [mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero]; positivity
  · have : 0 < v 1 ^ 2 := sq_pos_of_ne_zero hv1
    have : 0 ≤ (v 0 - 3 * v 1) ^ 2 := sq_nonneg _; linarith

/-- Since `ex26F` is linear, its Lagrangian Hessian equals `C`, so every `(C, c)` in
`sdpExactRegion ex26F` satisfies `C.toMatrix.PosDef`. -/
theorem ex26_posDef_of_mem_sdpExactRegion_F (C : Matrix.SymmFrobenius (Fin 2)) (c : Fin 2 → ℝ)
    (h : (C, c) ∈ sdpExactRegion ex26F) : C.toMatrix.PosDef := by
  rw [mem_sdpExactRegion_iff] at h; obtain ⟨_, _, lam, hpos, _⟩ := h
  have hH : lagrangianHessian ex26F C lam = C.toMatrix := by
    ext i j; rw [lagrangianHessian_apply, Fin.sum_univ_one, ex26F_quadMatrix_zero]; simp
  rwa [hH] at hpos

/-- The matrix `ex26C` is not positive definite because its `(0, 0)` diagonal entry is $-1/2$. -/
theorem ex26_not_posDef_C : ¬ ex26C.toMatrix.PosDef := fun hpos ↦ by
  have hd := hpos.diag_pos (i := 0); simp [ex26C_toMatrix] at hd; linarith

/-- Consequently `(ex26C, ex26c)` does not lie in `sdpExactRegion ex26F`. -/
theorem ex26_not_mem_sdpExactRegion_F : (ex26C, ex26c) ∉ sdpExactRegion ex26F :=
  fun h ↦ ex26_not_posDef_C (ex26_posDef_of_mem_sdpExactRegion_F ex26C ex26c h)

/-- At $x = (-4/5, -4/5)$ and multipliers $(\lambda_1, \lambda_2) = (-31/5, -1)$, feasibility
$x \in \mathcal{V}_{\mathbb{R}}(G)$ and Hessian positive definiteness $H(\lambda) \succ 0$ hold,
whereas the Lagrangian stationarity vector equals $(32/5, -22/5) \ne 0$ and no multiplier vector
certifies `(ex26C, ex26c)` in `spectrahedralShadow ex26G ![-4 / 5, -4 / 5]`. -/
theorem ex26_printed_witness_erratum :
    let x_p : Fin 2 → ℝ := ![-4 / 5, -4 / 5]; let lam_p : Fin 2 → ℝ := ![-31 / 5, -1]
    x_p ∈ realVariety ex26G ∧ (lagrangianHessian ex26G ex26C lam_p).PosDef ∧
      ex26c - ∑ i : Fin 2, lam_p i • quadLinear (ex26G i) +
        (lagrangianHessian ex26G ex26C lam_p).mulVec x_p = ![32 / 5, -22 / 5] ∧
      (ex26C, ex26c) ∉ spectrahedralShadow ex26G x_p := by
  intro x_p lam_p; refine ⟨?_, ex26_hessian_neg_one_posDef (-31 / 5), ?_, ?_⟩
  · rw [mem_realVariety_iff]; intro i; revert i; rw [Fin.forall_fin_two]
    exact ⟨by simp [ex26G_def, x_p], by simp [ex26G_def, x_p]; ring⟩
  · rw [Fin.sum_univ_two, ex26G_quadLinear 0, ex26G_quadLinear 1, ex26G_hessian_eq]
    ext k; fin_cases k <;> simp [ex26c_def, lam_p, x_p] <;> norm_num
  · rw [mem_spectrahedralShadow_iff]; rintro ⟨_, lam, _, hstat⟩
    rw [Fin.sum_univ_two, ex26G_quadLinear 0, ex26G_quadLinear 1, ex26G_hessian_eq] at hstat
    have h0 := congrFun hstat 0; have h1 := congrFun hstat 1
    simp [ex26c_def, x_p] at h0 h1; linarith

/-- Taking $(\lambda_1, \lambda_2) = (41/5, -1)$ and $x = (-8/5, -8/5)$ certifies
`(ex26C, ex26c) ∈ spectrahedralShadow ex26G ![-8 / 5, -8 / 5] ⊆ sdpExactRegion ex26G`. -/
theorem ex26_mem_sdpExactRegion_G :
    (ex26C, ex26c) ∈ spectrahedralShadow ex26G ![-8 / 5, -8 / 5] ∧
      (ex26C, ex26c) ∈ sdpExactRegion ex26G := by
  have hmem : (ex26C, ex26c) ∈ spectrahedralShadow ex26G ![-8 / 5, -8 / 5] := by
    rw [mem_spectrahedralShadow_iff]
    refine ⟨?_, ![41 / 5, -1], ex26_hessian_neg_one_posDef (41 / 5), ?_⟩
    · rw [mem_realVariety_iff]; intro i; revert i; rw [Fin.forall_fin_two]
      exact ⟨by simp [ex26G_def], by simp [ex26G_def]; ring⟩
    · rw [Fin.sum_univ_two, ex26G_quadLinear 0, ex26G_quadLinear 1, ex26G_hessian_eq]
      ext k; fin_cases k <;> simp [ex26c_def] <;> norm_num
  refine ⟨hmem, ?_⟩; rw [sdpExactRegion_eq_iUnion_spectrahedralShadow]
  exact Set.mem_biUnion (mem_spectrahedralShadow_iff.mp hmem).1 hmem

/-- Although `polyIdeal ex26F = polyIdeal ex26G`, the SDP exact regions `sdpExactRegion ex26F` and
`sdpExactRegion ex26G` are distinct because `(ex26C, ex26c)` lies in
`sdpExactRegion ex26G \ sdpExactRegion ex26F`. -/
theorem ex26_sdpExactRegion_ne : sdpExactRegion ex26F ≠ sdpExactRegion ex26G := fun heq ↦
  ex26_not_mem_sdpExactRegion_F (heq ▸ ex26_mem_sdpExactRegion_G.2)

end Example26

end Papers.arxiv_2211_05645
