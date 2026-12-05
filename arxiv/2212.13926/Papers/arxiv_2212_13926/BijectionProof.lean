module

/- Source paper attribution (adapted work):
   Adapted from: Darlison Nyirenda, "A note on Andrews-MacMahon theorem",
   arXiv:2212.13926, https://arxiv.org/abs/2212.13926.
   Copyright (c) 2022 Darlison Nyirenda, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization;
   no endorsement by the original author is implied.
-/

public import Papers.arxiv_2212_13926.WeightPreservation

import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.Enumerative.Partition.Basic

/-!
# Inverse Map and Bijectivity Proof for Section 3 of Nyirenda's Paper

This module completes Section 3 (`lines 212–243`) of Darlison Nyirenda's *A note on
Andrews-MacMahon theorem* (`arXiv:2212.13926`), building on `WeightPreservation.lean`
(`lines 135–210`) to construct the inverse mapping `ψ` and prove that `φ` is a bijection
between `nyirendaMulSet a p r n` ($\tilde{A}(n)$) and `nyirendaPartSet a p r n` ($\tilde{B}(n)$):

- **Inverse multiplicity sequence and map (`lines 212–243`)**:
  `nyirendaInverseK`, `nyirendaInverseG`, `nyirendaInverseMult`, `nyirendaInverse`,
  together with `nyirendaInverse_nyirendaForward`, `nyirendaForward_nyirendaInverse`, and the
  bundled equivalence `nyirendaEquiv`.
- **Line 214 counterexample**: `inverse_line214_counterexample` exhibits `λ = (1²)` at
  `(a, p, r, n) = (1, 2, 1, 2)` showing why the inverse formula in `main.tex` line 214
  requires the scaled index `p * j` matching line 109.

## Main declarations

- `Papers.arxiv_2212_13926.nyirendaInverseK`, `Papers.arxiv_2212_13926.nyirendaInverseG`,
  `Papers.arxiv_2212_13926.nyirendaInverseMult`,
  `Papers.arxiv_2212_13926.sum_Icc_nyirendaInverseMult_eq`,
  `Papers.arxiv_2212_13926.nyirendaInverse`
- `Papers.arxiv_2212_13926.nyirendaInverse_nyirendaForward`,
  `Papers.arxiv_2212_13926.nyirendaForward_nyirendaInverse`,
  `Papers.arxiv_2212_13926.nyirendaEquiv`, `Papers.arxiv_2212_13926.nyirendaEquiv_apply`,
  `Papers.arxiv_2212_13926.nyirendaEquiv_symm_apply`
- `Papers.arxiv_2212_13926.inverse_line214_counterexample`

## Source correspondence

Source file: `main.tex`:

- Lines 212–243: `nyirendaInverseK`, `nyirendaInverseG`, `nyirendaInverseMult`,
  `nyirendaInverseG_mul_add`, `nyirendaInverseG_mul_sub`, `nyirendaInverseK_mul_sub`,
  `sum_Icc_nyirendaInverseMult_eq`, `nyirendaInverse`, `nyirendaInverse_nyirendaForward`,
  `nyirendaForward_nyirendaInverse`, and `nyirendaEquiv`.
  (Lines 133, 135–210 are formalized in `WeightPreservation.lean`.)

## Formalization Notes

- Section 3, line 214 (`main.tex`): the inverse formula is printed as
  `g_{(pr + a)t + j} = p d_{(p^2 r + pa)t + j}` rather than
  `g_{(pr + a)t + j} = p d_{(p^2 r + pa)t + pj}` needed to invert line 109. Recorded in
  `inverse_line214_counterexample` and implemented in corrected form in `nyirendaInverseG`.
-/

public section

namespace Papers.arxiv_2212_13926

/-! ### Inverse Map `ψ` and Bijectivity (`lines 212–243`) -/

/-- The `(p * r + a)`-multiple component `k_i` reconstructed by the inverse map. -/
def nyirendaInverseK (a p r : ℕ) (d : ℕ → ℕ) (i : ℕ) : ℕ :=
  (p * r + a) * (d ((p * r + a) * i) % p)

/-- Definitional unfolding of `nyirendaInverseK`. -/
theorem nyirendaInverseK_def (a p r : ℕ) (d : ℕ → ℕ) (i : ℕ) :
    nyirendaInverseK a p r d i = (p * r + a) * (d ((p * r + a) * i) % p) :=
  by rfl

/-- The `p`-divisible component `g_m` reconstructed by the inverse map, scaling non-multiple
indices by `p` to invert the forward map. -/
def nyirendaInverseG (a p r : ℕ) (d : ℕ → ℕ) (m : ℕ) : ℕ :=
  if p * r + a ∣ m then d m - d m % p else p * d (p * m)

/-- Definitional unfolding of `nyirendaInverseG`. -/
theorem nyirendaInverseG_def (a p r : ℕ) (d : ℕ → ℕ) (m : ℕ) :
    nyirendaInverseG a p r d m = if p * r + a ∣ m then d m - d m % p else p * d (p * m) :=
  by rfl

/-- Total reconstructed multiplicity `h_i = k_i + g_i`. -/
def nyirendaInverseMult (a p r : ℕ) (d : ℕ → ℕ) (i : ℕ) : ℕ :=
  nyirendaInverseK a p r d i + nyirendaInverseG a p r d i

/-- Definitional unfolding of `nyirendaInverseMult`. -/
theorem nyirendaInverseMult_def (a p r : ℕ) (d : ℕ → ℕ) (i : ℕ) :
    nyirendaInverseMult a p r d i = nyirendaInverseK a p r d i + nyirendaInverseG a p r d i :=
  by rfl

/-- Evaluation of `nyirendaInverseG` on indices `(p * r + a) * t + j` with
`1 ≤ j ≤ p * r + a - 1`. -/
theorem nyirendaInverseG_mul_add (a p r : ℕ) (d : ℕ → ℕ) {t j : ℕ}
    (hj : j ∈ Finset.Icc 1 (p * r + a - 1)) :
    nyirendaInverseG a p r d ((p * r + a) * t + j) = p * d ((p ^ 2 * r + p * a) * t + p * j) := by
  have hj_bounds : 1 ≤ j ∧ j ≤ p * r + a - 1 := Finset.mem_Icc.mp hj
  have hj_lt : j < p * r + a := by omega
  have hndvd : ¬ p * r + a ∣ (p * r + a) * t + j := by
    intro hdvd
    have hdvd_j : p * r + a ∣ j := (Nat.dvd_add_right (dvd_mul_right _ _)).mp hdvd
    exact absurd (Nat.le_of_dvd hj_bounds.1 hdvd_j) (not_le_of_gt hj_lt)
  rw [nyirendaInverseG_def, ite_eq_right_of_eq_false _ _ (eq_false hndvd)]
  ring_nf

/-- Evaluation of `nyirendaInverseG` on multiples of `p * r + a` parameterized as
`(p ^ 2 * r + p * a) * t + (p * r + a) * (p - j)`. -/
theorem nyirendaInverseG_mul_sub (a p r : ℕ) (d : ℕ → ℕ) (t j : ℕ) :
    nyirendaInverseG a p r d ((p ^ 2 * r + p * a) * t + (p * r + a) * (p - j)) =
      d ((p ^ 2 * r + p * a) * t + (p * r + a) * (p - j)) -
        d ((p ^ 2 * r + p * a) * t + (p * r + a) * (p - j)) % p := by
  have hdvd : p * r + a ∣ (p ^ 2 * r + p * a) * t + (p * r + a) * (p - j) :=
    ⟨p * t + (p - j), by ring⟩
  rw [nyirendaInverseG_def, ite_eq_left_of_eq_true _ _ (eq_true hdvd)]

/-- Evaluation of `nyirendaInverseK` on indices `p * t + (p - j)`. -/
theorem nyirendaInverseK_mul_sub (a p r : ℕ) (d : ℕ → ℕ) (t j : ℕ) :
    nyirendaInverseK a p r d (p * t + (p - j)) =
      (p * r + a) * (d ((p ^ 2 * r + p * a) * t + (p * r + a) * (p - j)) % p) := by
  rw [nyirendaInverseK_def]
  ring_nf

/-- Weight preservation for `nyirendaInverseMult` on `μ ∈ nyirendaPartSet a p r n`. -/
theorem sum_Icc_nyirendaInverseMult_eq {a p r n : ℕ} (ha : 0 < a) (hcop : Nat.Coprime a p)
    (hlt : a < p) {μ : n.Partition} (hμ : μ ∈ nyirendaPartSet a p r n) :
    ∑ i ∈ Finset.Icc 1 n, i * nyirendaInverseMult a p r (fun f ↦ μ.parts.count f) i = n := by
  set Q : ℕ := p * r + a
  set d : ℕ → ℕ := fun f ↦ μ.parts.count f
  have hp_pos : 0 < p := ha.trans hlt
  have hQ_pos : 0 < Q := by positivity
  have hzero_gt : ∀ f, n < f → d f = 0 := fun f hf ↦
    Multiset.count_eq_zero.mpr fun hmem ↦ (lt_of_le_of_lt (μ.le_of_mem_parts hmem) hf).false
  have hmod_dvd : ∀ f, 1 ≤ f → ¬ Q ∣ f → ¬ p ∣ f → d f = 0 := by
    intro f _ hnotQ hnotp
    by_contra hne0
    have hmem : f ∈ μ.parts := Multiset.count_pos.mp (Nat.pos_of_ne_zero hne0)
    exact hnotQ ((mem_nyirendaPartSet_iff_dvd hcop hlt).mp hμ f hmem hnotp)
  have hK_sum :
      ∑ i ∈ Finset.Icc 1 n, i * nyirendaInverseK a p r d i =
        ∑ m ∈ (Finset.Icc 1 n).filter (Q ∣ ·), m * (d m % p) := by
    have hsub :
        ∑ i ∈ Finset.Icc 1 n, (Q * i) * (d (Q * i) % p) =
          ∑ m ∈ (Finset.Icc 1 n).filter (Q ∣ ·), m * (d m % p) := by
      have h1 :
          ∑ i ∈ Finset.Icc 1 n, (Q * i) * (d (Q * i) % p) =
            ∑ i ∈ (Finset.Icc 1 n).filter (fun i ↦ Q * i ≤ n), (Q * i) * (d (Q * i) % p) := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro i hi hni
        simp only [Finset.mem_filter, Finset.mem_Icc, not_and, not_le] at hi hni
        have hgt : n < Q * i := hni hi
        simp [hzero_gt (Q * i) hgt]
      rw [h1]
      refine Finset.sum_bij (fun i _ ↦ Q * i) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_Icc] at hi ⊢
        exact ⟨⟨Nat.mul_pos hQ_pos hi.1.1, hi.2⟩, dvd_mul_right _ _⟩
      · intro i₁ _ i₂ _ heq
        exact Nat.mul_left_cancel hQ_pos heq
      · intro m hm
        simp only [Finset.mem_filter, Finset.mem_Icc] at hm
        obtain ⟨⟨hm1, hmn⟩, ⟨i, rfl⟩⟩ := hm
        have hi1 : 1 ≤ i := Nat.pos_of_ne_zero fun hi0 ↦ by simp [hi0] at hm1
        have hi_le : i ≤ n := le_trans (Nat.le_mul_of_pos_left i hQ_pos) hmn
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hi1, hi_le⟩, hmn⟩, rfl⟩
      · intro _ _
        rfl
    rw [← hsub]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [nyirendaInverseK_def]
    change i * (Q * (d (Q * i) % p)) = (Q * i) * (d (Q * i) % p)
    ring
  have hG_Q :
      ∑ m ∈ (Finset.Icc 1 n).filter (Q ∣ ·), m * nyirendaInverseG a p r d m =
        ∑ m ∈ (Finset.Icc 1 n).filter (Q ∣ ·), m * (d m - d m % p) := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [nyirendaInverseG_def, ite_eq_left_of_eq_true _ _ (eq_true (Finset.mem_filter.mp hm).2)]
  have hG_notQ :
      ∑ m ∈ (Finset.Icc 1 n).filter (fun m ↦ ¬ Q ∣ m), m * nyirendaInverseG a p r d m =
        ∑ f ∈ (Finset.Icc 1 n).filter (fun f ↦ ¬ Q ∣ f ∧ p ∣ f), f * d f := by
    have h1 :
        ∑ m ∈ (Finset.Icc 1 n).filter (fun m ↦ ¬ Q ∣ m), m * nyirendaInverseG a p r d m =
          ∑ m ∈ (Finset.Icc 1 n).filter (fun m ↦ ¬ Q ∣ m ∧ p * m ≤ n), (p * m) * d (p * m) := by
      calc
        ∑ m ∈ (Finset.Icc 1 n).filter (fun m ↦ ¬ Q ∣ m), m * nyirendaInverseG a p r d m
          = ∑ m ∈ (Finset.Icc 1 n).filter (fun m ↦ ¬ Q ∣ m), (p * m) * d (p * m) := by
              refine Finset.sum_congr rfl fun m hm ↦ ?_
              have hnotQ : ¬ Q ∣ m := (Finset.mem_filter.mp hm).2
              rw [nyirendaInverseG_def, ite_eq_right_of_eq_false _ _ (eq_false hnotQ)]
              ring
        _ = ∑ m ∈ (Finset.Icc 1 n).filter (fun m ↦ ¬ Q ∣ m ∧ p * m ≤ n), (p * m) * d (p * m) := by
              symm
              apply Finset.sum_subset
              · intro m hm
                simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
                exact ⟨hm.1, hm.2.1⟩
              · intro m hm hnm
                simp only [Finset.mem_filter, Finset.mem_Icc, not_and, not_le] at hm hnm
                have hgt : n < p * m := hnm hm.1 hm.2
                simp [hzero_gt (p * m) hgt]
    rw [h1]
    refine Finset.sum_bij (fun m _ ↦ p * m) ?_ ?_ ?_ ?_
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
      have hcopPQ : Nat.Coprime p Q := by
        rw [Nat.coprime_comm]
        simpa [Q, Nat.coprime_add_mul_left_right] using hcop
      exact ⟨⟨Nat.mul_pos hp_pos hm.1.1, hm.2.2⟩,
        fun hQpm ↦ hm.2.1 (hcopPQ.symm.dvd_of_dvd_mul_left hQpm), dvd_mul_right _ _⟩
    · intro m₁ _ m₂ _ heq
      exact Nat.mul_left_cancel hp_pos heq
    · intro f hf
      simp only [Finset.mem_filter, Finset.mem_Icc] at hf
      obtain ⟨⟨hf1, hfn⟩, ⟨hnotQ, ⟨m, rfl⟩⟩⟩ := hf
      have hm1 : 1 ≤ m := Nat.pos_of_ne_zero fun hm0 ↦ by simp [hm0] at hf1
      have hm_le : m ≤ n := le_trans (Nat.le_mul_of_pos_left m hp_pos) hfn
      have hnotQm : ¬ Q ∣ m := fun hQm ↦ hnotQ (dvd_mul_of_dvd_right hQm p)
      exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, hm_le⟩, hnotQm, hfn⟩, rfl⟩
    · intro _ _
      rfl
  have hQ_comb :
      ∑ m ∈ (Finset.Icc 1 n).filter (Q ∣ ·), m * (d m % p) +
        ∑ m ∈ (Finset.Icc 1 n).filter (Q ∣ ·), m * (d m - d m % p) =
        ∑ m ∈ (Finset.Icc 1 n).filter (Q ∣ ·), m * d m := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hle : d m % p ≤ d m := Nat.mod_le (d m) p
    rw [← mul_add, Nat.add_sub_cancel' hle]
  have hnot_zero :
      ∑ f ∈ (Finset.Icc 1 n).filter (fun f ↦ ¬ Q ∣ f ∧ ¬ p ∣ f), f * d f = 0 := by
    apply Finset.sum_eq_zero
    intro f hf
    simp only [Finset.mem_filter, Finset.mem_Icc] at hf
    rw [hmod_dvd f hf.1.1 hf.2.1 hf.2.2, mul_zero]
  have hnotQ_split :
      ∑ f ∈ (Finset.Icc 1 n).filter (fun f ↦ ¬ Q ∣ f ∧ p ∣ f), f * d f +
        ∑ f ∈ (Finset.Icc 1 n).filter (fun f ↦ ¬ Q ∣ f ∧ ¬ p ∣ f), f * d f =
        ∑ f ∈ (Finset.Icc 1 n).filter (fun f ↦ ¬ Q ∣ f), f * d f := by
    have h := Finset.sum_filter_add_sum_filter_not ((Finset.Icc 1 n).filter (fun f ↦ ¬ Q ∣ f))
      (fun f ↦ p ∣ f) (fun f ↦ f * d f)
    simpa [Finset.filter_filter] using h
  calc
    ∑ i ∈ Finset.Icc 1 n, i * nyirendaInverseMult a p r d i
      = ∑ i ∈ Finset.Icc 1 n,
          (i * nyirendaInverseK a p r d i + i * nyirendaInverseG a p r d i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [nyirendaInverseMult_def, mul_add]
    _ = ∑ i ∈ Finset.Icc 1 n, i * nyirendaInverseK a p r d i +
          ∑ m ∈ Finset.Icc 1 n, m * nyirendaInverseG a p r d m := Finset.sum_add_distrib
    _ = ∑ m ∈ (Finset.Icc 1 n).filter (Q ∣ ·), m * (d m % p) +
          (∑ m ∈ (Finset.Icc 1 n).filter (Q ∣ ·), m * nyirendaInverseG a p r d m +
           ∑ m ∈ (Finset.Icc 1 n).filter (fun m ↦ ¬ Q ∣ m),
             m * nyirendaInverseG a p r d m) := by
          rw [hK_sum, ← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 n) (Q ∣ ·)]
    _ = (∑ m ∈ (Finset.Icc 1 n).filter (Q ∣ ·), m * (d m % p) +
          ∑ m ∈ (Finset.Icc 1 n).filter (Q ∣ ·), m * (d m - d m % p)) +
          ∑ f ∈ (Finset.Icc 1 n).filter (fun f ↦ ¬ Q ∣ f ∧ p ∣ f), f * d f := by
          rw [hG_Q, hG_notQ, add_assoc]
    _ = ∑ m ∈ (Finset.Icc 1 n).filter (Q ∣ ·), m * d m +
          (∑ f ∈ (Finset.Icc 1 n).filter (fun f ↦ ¬ Q ∣ f ∧ p ∣ f), f * d f +
           ∑ f ∈ (Finset.Icc 1 n).filter (fun f ↦ ¬ Q ∣ f ∧ ¬ p ∣ f), f * d f) := by
          rw [hQ_comb, hnot_zero, add_zero]
    _ = ∑ m ∈ (Finset.Icc 1 n).filter (Q ∣ ·), m * d m +
          ∑ f ∈ (Finset.Icc 1 n).filter (fun f ↦ ¬ Q ∣ f), f * d f := by
          rw [hnotQ_split]
    _ = ∑ f ∈ Finset.Icc 1 n, f * d f :=
          Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 n) (Q ∣ ·) (fun f ↦ f * d f)
    _ = n := sum_Icc_count_mul_eq μ le_rfl

/-- Any partition constructed from `nyirendaInverseMult` lies in `nyirendaMulSet a p r n`. -/
theorem mem_nyirendaMulSet_of_count_eq_nyirendaInverseMult {a p r n : ℕ} (ha : 0 < a)
    (hcop : Nat.Coprime a p) (hlt : a < p) (d : ℕ → ℕ) {l : n.Partition}
    (hcount : ∀ i, 1 ≤ i → l.parts.count i = nyirendaInverseMult a p r d i) :
    l ∈ nyirendaMulSet a p r n := by
  have hp_pos : 0 < p := ha.trans hlt
  rw [mem_nyirendaMulSet]
  intro i hi j hj hmod
  have hi1 : 1 ≤ i := l.parts_pos hi
  have hjlt : j < p := Finset.mem_range.mp hj
  rw [hcount i hi1, nyirendaInverseMult_def, nyirendaInverseK_def, nyirendaInverseG_def] at hmod ⊢
  set v : ℕ := d ((p * r + a) * i) % p
  have hvlt : v < p := Nat.mod_lt _ hp_pos
  have hpdvdG : p ∣ (if p * r + a ∣ i then d i - d i % p else p * d (p * i)) := by
    split_ifs
    · rw [← Nat.modEq_iff_dvd' (Nat.mod_le _ _)]
      exact Nat.mod_modEq (d i) p
    · exact dvd_mul_right _ _
  have hmod_va : v * a ≡ j * a [MOD p] := by
    have h1 : (p * r + a) * v ≡ v * a [MOD p] := by
      rw [Nat.ModEq, add_mul, mul_assoc, Nat.mul_add_mod, mul_comm a v]
    have h2 : (p * r + a) * v + (if p * r + a ∣ i then d i - d i % p else p * d (p * i)) ≡
        (p * r + a) * v [MOD p] := by
      obtain ⟨t, ht⟩ := hpdvdG
      rw [ht, Nat.ModEq, add_comm, Nat.mul_add_mod]
    exact h1.symm.trans (h2.symm.trans hmod)
  have hzv : (v : ZMod p) = (j : ZMod p) := by
    have hz := (ZMod.natCast_eq_natCast_iff (v * a) (j * a) p).mpr hmod_va
    have hz' : ((v : ZMod p) * (a : ZMod p)) * (a : ZMod p)⁻¹ =
        ((j : ZMod p) * (a : ZMod p)) * (a : ZMod p)⁻¹ := by
      simpa [Nat.cast_mul] using congrArg (· * (a : ZMod p)⁻¹) hz
    simpa [mul_assoc, ZMod.coe_mul_inv_eq_one a hcop] using hz'
  have hvj : v = j := by
    have := (ZMod.natCast_eq_natCast_iff v j p).mp hzv
    rwa [Nat.ModEq, Nat.mod_eq_of_lt hvlt, Nat.mod_eq_of_lt hjlt] at this
  rw [hvj, mul_comm j (p * r + a)]
  exact Nat.le_add_right _ _

/-- The inverse map `ψ : nyirendaPartSet a p r n → nyirendaMulSet a p r n`, using the scaled
index `p * j` so `ψ` is a two-sided inverse to `nyirendaForward`. -/
def nyirendaInverse {a p r n : ℕ} (ha : 0 < a) (hcop : Nat.Coprime a p) (hlt : a < p)
    (μ : nyirendaPartSet a p r n) : nyirendaMulSet a p r n :=
  ⟨ofCount n n (nyirendaInverseMult a p r (fun f ↦ μ.1.parts.count f))
      (sum_Icc_nyirendaInverseMult_eq ha hcop hlt μ.2),
    by
      refine mem_nyirendaMulSet_of_count_eq_nyirendaInverseMult ha hcop hlt
        (fun f ↦ μ.1.parts.count f) ?_
      intro i hi1
      by_cases hin : i ≤ n
      · exact count_ofCount_of_mem _ hi1 hin
      · have hgt : n < i := lt_of_not_ge hin
        have hzero : ∀ f, n < f → μ.1.parts.count f = 0 := fun f hf ↦
          Multiset.count_eq_zero.mpr fun hmem ↦ (lt_of_le_of_lt (μ.1.le_of_mem_parts hmem) hf).false
        have hp_pos : 0 < p := ha.trans hlt
        have hQ_pos : 0 < p * r + a := by positivity
        simp only [count_ofCount, Finset.mem_Icc, hin, and_false, ↓reduceIte]
        rw [nyirendaInverseMult_def, nyirendaInverseK_def, nyirendaInverseG_def]
        have hQi : n < (p * r + a) * i := lt_of_lt_of_le hgt (Nat.le_mul_of_pos_left i hQ_pos)
        have hpi : n < p * i := lt_of_lt_of_le hgt (Nat.le_mul_of_pos_left i hp_pos)
        rw [hzero _ hQi, hzero i hgt, hzero _ hpi]
        simp⟩

/-- Multiplicity formula for `nyirendaInverse`. -/
@[simp]
theorem count_nyirendaInverse {a p r n : ℕ} (ha : 0 < a) (hcop : Nat.Coprime a p) (hlt : a < p)
    (μ : nyirendaPartSet a p r n) {i : ℕ} (hi : 1 ≤ i) :
    (nyirendaInverse ha hcop hlt μ).1.parts.count i =
      nyirendaInverseMult a p r (fun f ↦ μ.1.parts.count f) i := by
  dsimp [nyirendaInverse]
  by_cases hin : i ≤ n
  · exact count_ofCount_of_mem _ hi hin
  · have hgt : n < i := lt_of_not_ge hin
    have hzero : ∀ f, n < f → μ.1.parts.count f = 0 := fun f hf ↦
      Multiset.count_eq_zero.mpr fun hmem ↦ (lt_of_le_of_lt (μ.1.le_of_mem_parts hmem) hf).false
    have hp_pos : 0 < p := ha.trans hlt
    have hQ_pos : 0 < p * r + a := by positivity
    simp only [count_ofCount, Finset.mem_Icc, hin, and_false, ↓reduceIte]
    rw [nyirendaInverseMult_def, nyirendaInverseK_def, nyirendaInverseG_def]
    have hQi : n < (p * r + a) * i := lt_of_lt_of_le hgt (Nat.le_mul_of_pos_left i hQ_pos)
    have hpi : n < p * i := lt_of_lt_of_le hgt (Nat.le_mul_of_pos_left i hp_pos)
    rw [hzero _ hQi, hzero i hgt, hzero _ hpi]
    simp

/-- `nyirendaInverse` is a left inverse to `nyirendaForward`. -/
theorem nyirendaInverse_nyirendaForward {a p r n : ℕ} (ha : 0 < a) (hcop : Nat.Coprime a p)
    (hlt : a < p) (l : nyirendaMulSet a p r n) :
    nyirendaInverse ha hcop hlt (nyirendaForward ha hcop hlt l) = l := by
  apply Subtype.ext
  apply Nat.Partition.ext
  apply Nat.Partition.parts_eq_of_count_succ
  intro idx
  set i := idx + 1
  have hi1 : 1 ≤ i := Nat.succ_pos idx
  have hp_pos : 0 < p := ha.trans hlt
  have hQ_pos : 0 < p * r + a := by positivity
  set h : ℕ → ℕ := fun m ↦ l.1.parts.count m
  have hcond : ∀ m, ∀ j ∈ Finset.range p, h m ≡ j * a [MOD p] → j * (p * r + a) ≤ h m :=
    (mem_nyirendaMulSet_iff_forall hcop).mp l.2
  have hkle : ∀ m, nyirendaK a p r (h m) ≤ h m := fun m ↦
    nyirendaK_le_of_cond hp_pos hcop (hcond m)
  have hsplit : ∀ m, nyirendaK a p r (h m) + nyirendaG a p r (h m) = h m := fun m ↦
    nyirendaK_add_nyirendaG (hkle m)
  have hpdvd : ∀ m, p ∣ nyirendaG a p r (h m) := fun m ↦ p_dvd_nyirendaG hp_pos hcop (hkle m)
  have hQi_pos : 1 ≤ (p * r + a) * i := Nat.mul_pos hQ_pos hi1
  have hpi_pos : 1 ≤ p * i := Nat.mul_pos hp_pos hi1
  rw [count_nyirendaInverse ha hcop hlt _ hi1, nyirendaInverseMult_def, nyirendaInverseK_def,
    nyirendaInverseG_def]
  rw [count_nyirendaForward ha hcop hlt l hQi_pos, nyirendaForwardMult_of_Q_dvd _ _ _ _ hQi_pos
    (dvd_mul_right _ _), Nat.mul_div_cancel_left _ hQ_pos]
  have hK_eq : nyirendaK a p r (h i) / (p * r + a) = nyirendaSplitV a p (h i) := by
    rw [nyirendaK_def, Nat.mul_div_cancel_left _ hQ_pos]
  have hmod_Qi : (nyirendaK a p r (h i) / (p * r + a) + nyirendaG a p r (h ((p * r + a) * i))) % p =
      nyirendaSplitV a p (h i) := by
    rw [hK_eq]
    obtain ⟨m, hm⟩ := hpdvd ((p * r + a) * i)
    rw [hm, mul_comm p m, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (nyirendaSplitV_lt hp_pos _)]
  rw [hmod_Qi, ← nyirendaK_def]
  by_cases hQi_dvd : p * r + a ∣ i
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hQi_dvd), count_nyirendaForward ha hcop hlt l hi1,
      nyirendaForwardMult_of_Q_dvd _ _ _ _ hi1 hQi_dvd]
    have hK_div : nyirendaK a p r (h (i / (p * r + a))) / (p * r + a) =
        nyirendaSplitV a p (h (i / (p * r + a))) := by
      rw [nyirendaK_def, Nat.mul_div_cancel_left _ hQ_pos]
    have hmod_i :
        (nyirendaK a p r (h (i / (p * r + a))) / (p * r + a) + nyirendaG a p r (h i)) % p =
          nyirendaSplitV a p (h (i / (p * r + a))) := by
      rw [hK_div]
      obtain ⟨m, hm⟩ := hpdvd i
      rw [hm, mul_comm p m, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt (nyirendaSplitV_lt hp_pos _)]
    rw [hmod_i]
    have hsub : nyirendaK a p r (h (i / (p * r + a))) / (p * r + a) + nyirendaG a p r (h i) -
        nyirendaSplitV a p (h (i / (p * r + a))) = nyirendaG a p r (h i) := by
      rw [hK_div]
      omega
    rw [hsub, hsplit i]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hQi_dvd),
      count_nyirendaForward ha hcop hlt l hpi_pos]
    have hcopPQ : Nat.Coprime p (p * r + a) := by
      rw [Nat.coprime_comm]
      simpa [Nat.coprime_add_mul_left_right] using hcop
    have hnotQpi : ¬ p * r + a ∣ p * i := fun hQ ↦
      hQi_dvd (hcopPQ.symm.dvd_of_dvd_mul_left hQ)
    rw [nyirendaForwardMult_of_p_dvd _ _ _ _ hpi_pos hnotQpi (dvd_mul_right _ _),
      Nat.mul_div_cancel_left _ hp_pos, Nat.mul_div_cancel' (hpdvd i), hsplit i]

/-- `nyirendaInverse` is a right inverse to `nyirendaForward`. -/
theorem nyirendaForward_nyirendaInverse {a p r n : ℕ} (ha : 0 < a) (hcop : Nat.Coprime a p)
    (hlt : a < p) (μ : nyirendaPartSet a p r n) :
    nyirendaForward ha hcop hlt (nyirendaInverse ha hcop hlt μ) = μ := by
  apply Subtype.ext
  apply Nat.Partition.ext
  apply Nat.Partition.parts_eq_of_count_succ
  intro idx
  set f := idx + 1
  have hf1 : 1 ≤ f := Nat.succ_pos idx
  have hp_pos : 0 < p := ha.trans hlt
  have hQ_pos : 0 < p * r + a := by positivity
  set d : ℕ → ℕ := fun m ↦ μ.1.parts.count m
  have hinv_split : ∀ m, 1 ≤ m →
      nyirendaK a p r ((nyirendaInverse ha hcop hlt μ).1.parts.count m) =
        nyirendaInverseK a p r d m ∧
      nyirendaG a p r ((nyirendaInverse ha hcop hlt μ).1.parts.count m) =
        nyirendaInverseG a p r d m := by
    intro m hm1
    have hpdvdG : p ∣ (if p * r + a ∣ m then d m - d m % p else p * d (p * m)) := by
      split_ifs
      · rw [← Nat.modEq_iff_dvd' (Nat.mod_le _ _)]
        exact Nat.mod_modEq (d m) p
      · exact dvd_mul_right _ _
    have heq : (p * r + a) * (d ((p * r + a) * m) % p) +
        (if p * r + a ∣ m then d m - d m % p else p * d (p * m)) =
        (nyirendaInverse ha hcop hlt μ).1.parts.count m := by
      rw [count_nyirendaInverse ha hcop hlt μ hm1, nyirendaInverseMult_def, nyirendaInverseK_def,
        nyirendaInverseG_def]
    have huniq := nyirendaSplit_unique hp_pos hcop (Nat.mod_lt _ hp_pos) hpdvdG heq
    rw [nyirendaInverseK_def, nyirendaInverseG_def]
    exact ⟨huniq.2.1.symm, huniq.2.2.symm⟩
  rw [count_nyirendaForward ha hcop hlt _ hf1]
  by_cases hQf : p * r + a ∣ f
  · rw [nyirendaForwardMult_of_Q_dvd _ _ _ _ hf1 hQf]
    have hfdiv1 : 1 ≤ f / (p * r + a) := by
      obtain ⟨k, hk⟩ := hQf
      have hk_pos : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦ by simp [hk0] at hk
      rw [hk, Nat.mul_div_cancel_left _ hQ_pos]
      exact hk_pos
    rw [(hinv_split _ hfdiv1).1, (hinv_split f hf1).2, nyirendaInverseK_def, nyirendaInverseG_def]
    rw [Nat.mul_div_cancel' hQf, ite_eq_left_of_eq_true _ _ (eq_true hQf),
      Nat.mul_div_cancel_left _ hQ_pos, Nat.add_sub_cancel' (Nat.mod_le _ _)]
  · by_cases hpf : p ∣ f
    · rw [nyirendaForwardMult_of_p_dvd _ _ _ _ hf1 hQf hpf]
      have hfdiv1 : 1 ≤ f / p := by
        obtain ⟨m, hm⟩ := hpf
        have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ by simp [hm0] at hm
        rw [hm, Nat.mul_div_cancel_left _ hp_pos]
        exact hm_pos
      have hnotQ_div : ¬ p * r + a ∣ f / p := fun hQ ↦
        hQf (dvd_trans hQ (Nat.div_dvd_of_dvd hpf))
      rw [(hinv_split _ hfdiv1).2, nyirendaInverseG_def,
        ite_eq_right_of_eq_false _ _ (eq_false hnotQ_div), Nat.mul_div_cancel' hpf,
        Nat.mul_div_cancel_left _ hp_pos]
    · rw [nyirendaForwardMult_of_not_dvd _ _ _ _ hQf hpf]
      symm
      rw [Multiset.count_eq_zero]
      intro hmem
      exact hQf ((mem_nyirendaPartSet_iff_dvd hcop hlt).mp μ.2 f hmem hpf)

/-- The generalized Andrews–MacMahon bijection `nyirendaMulSet a p r n ≃ nyirendaPartSet a p r n`
for `0 < a < p` with `Nat.Coprime a p` and `r : ℕ`. -/
def nyirendaEquiv {a p r n : ℕ} (ha : 0 < a) (hcop : Nat.Coprime a p) (hlt : a < p) :
    nyirendaMulSet a p r n ≃ nyirendaPartSet a p r n where
  toFun := nyirendaForward ha hcop hlt
  invFun := nyirendaInverse ha hcop hlt
  left_inv := nyirendaInverse_nyirendaForward ha hcop hlt
  right_inv := nyirendaForward_nyirendaInverse ha hcop hlt

/-- Forward evaluation of `nyirendaEquiv`. -/
@[simp]
theorem nyirendaEquiv_apply {a p r n : ℕ} (ha : 0 < a) (hcop : Nat.Coprime a p) (hlt : a < p)
    (l : nyirendaMulSet a p r n) :
    nyirendaEquiv ha hcop hlt l = nyirendaForward ha hcop hlt l :=
  by rfl

/-- Inverse evaluation of `nyirendaEquiv`. -/
@[simp]
theorem nyirendaEquiv_symm_apply {a p r n : ℕ} (ha : 0 < a) (hcop : Nat.Coprime a p) (hlt : a < p)
    (μ : nyirendaPartSet a p r n) :
    (nyirendaEquiv ha hcop hlt).symm μ = nyirendaInverse ha hcop hlt μ :=
  by rfl

/-! ### Counterexample for the Unscaled Index in Line 214 (`README.md#formalization-notes`) -/

/-- The unscaled inverse formula `p * d_{(p^2 r + pa)t + j}` in place of
`p * d_{(p^2 r + pa)t + pj}` does not invert `nyirendaForward`: for `(a, p, r, n) = (1, 2, 1, 2)`
and `λ = (1²) ∈ nyirendaMulSet 1 2 1 2`, `nyirendaForward` yields `μ = (2¹)`, whereas evaluating
`p * d_{(p^2 r + pa)t + j}` at `t = 0, j = 1` gives `0` instead of `g_1 = 2`. -/
theorem inverse_line214_counterexample :
    ∃ (l : nyirendaMulSet 1 2 1 2),
      let μ := nyirendaForward (a := 1) (p := 2) (r := 1) (n := 2)
        (by decide) (by decide) (by decide) l
      l.1.parts.count 1 = 2 ∧
      μ.1.parts.count 2 = 1 ∧
      2 * μ.1.parts.count ((2 ^ 2 * 1 + 2 * 1) * 0 + 1) ≠ nyirendaG 1 2 1 (l.1.parts.count 1) := by
  have hsum : ∑ i ∈ Finset.Icc 1 2, i * (if i = 1 then 2 else 0) = 2 := by decide
  let l0 : (2 : ℕ).Partition := ofCount 2 2 (fun i ↦ if i = 1 then 2 else 0) hsum
  have hl0 : l0 ∈ nyirendaMulSet 1 2 1 2 := by
    rw [mem_nyirendaMulSet]
    intro i hi j hj hmod
    have hi1 : i = 1 := by
      have hmem := (mem_ofCount_parts hsum).mp hi
      by_contra hne
      have h2 : i = 2 := by omega
      simp [h2] at hmem
    subst hi1
    have hj01 : j = 0 ∨ j = 1 := by
      have hjlt : j < 2 := Finset.mem_range.mp hj
      omega
    rcases hj01 with rfl | rfl
    · simp
    · simp only [l0, count_ofCount_of_mem hsum (m := 1) (by decide) (by decide), ↓reduceIte] at hmod
      norm_num [Nat.ModEq] at hmod
  refine ⟨⟨l0, hl0⟩, ?_⟩
  dsimp only
  have hc1 : l0.parts.count 1 = 2 := by simp [l0]
  have hG2 : nyirendaG 1 2 1 2 = 2 :=
    (nyirendaSplit_unique (a := 1) (p := 2) (r := 1) (h := 2) (v := 0) (g := 2)
      (by decide) (by decide) (by decide) (dvd_refl 2) rfl).2.2.symm
  have hc2 : (nyirendaForward (a := 1) (p := 2) (r := 1) (n := 2)
      (by decide) (by decide) (by decide) ⟨l0, hl0⟩).1.parts.count 2 = 1 := by
    rw [count_nyirendaForward (by decide) (by decide) (by decide) ⟨l0, hl0⟩ (by decide)]
    have hmul := nyirendaForwardMult_mul_p_add (a := 1) (p := 2) (r := 1)
      (by decide) (by decide) (by decide) (fun i ↦ l0.parts.count i) (t := 0) (j := 1) (by decide)
    have heq2 : (2 ^ 2 * 1 + 2 * 1) * 0 + 2 * 1 = 2 := by decide
    have heq1 : (2 * 1 + 1) * 0 + 1 = 1 := by decide
    rw [heq2, heq1] at hmul
    rw [hmul, hc1, hG2]
  have hc1_mu : (nyirendaForward (a := 1) (p := 2) (r := 1) (n := 2)
      (by decide) (by decide) (by decide) ⟨l0, hl0⟩).1.parts.count 1 = 0 := by
    rw [count_nyirendaForward (by decide) (by decide) (by decide) ⟨l0, hl0⟩ (by decide)]
    exact nyirendaForwardMult_of_not_dvd 1 2 1 _ (by decide) (by decide)
  refine ⟨hc1, hc2, ?_⟩
  have hidx : (2 ^ 2 * 1 + 2 * 1) * 0 + 1 = 1 := by decide
  rw [hidx, hc1_mu, hc1, hG2]
  omega

end Papers.arxiv_2212_13926
