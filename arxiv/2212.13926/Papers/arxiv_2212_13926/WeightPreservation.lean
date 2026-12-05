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

public import Papers.arxiv_2212_13926.GeneralizedBijection

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weight Preservation and Forward Map for Section 3 of Nyirenda's Paper

This module formalizes the weight-preservation argument in Section 3 (lines 135–210) of
Darlison Nyirenda's *A note on Andrews-MacMahon theorem* (`arXiv:2212.13926`), showing that the
forward mapping `φ` maps `nyirendaMulSet a p r n` ($\tilde{A}(n)$) into
`nyirendaPartSet a p r n` ($\tilde{B}(n)$) using standard Lean axioms:

- **Summation operators and residue-set identities (`lines 166–201`)**:
  `nyirendaSumG`, `nyirendaSumK`, `image_add_mul_Q_eq_range`, `image_add_mul_p_eq_range`,
  together with the arithmetic-progression splitting and residue-reindexing identities
  `nyirendaSumG_split`, `nyirendaSumK_split`, `sum_nyirendaSumG_add_mul_Q_eq`,
  `sum_nyirendaSumK_add_mul_p_eq`, and `sum_nyirendaSumG_add_nyirendaSumK_eq`.
- **Weight preservation and forward map (`lines 135–210`)**:
  `sum_Icc_nyirendaForwardMult_eq`, `nyirendaForward`, and `count_nyirendaForward`.

## Main declarations

- `Papers.arxiv_2212_13926.nyirendaSumG`, `Papers.arxiv_2212_13926.nyirendaSumG_def`,
  `Papers.arxiv_2212_13926.nyirendaSumK`, `Papers.arxiv_2212_13926.nyirendaSumK_def`
- `Papers.arxiv_2212_13926.image_add_mul_Q_eq_range`,
  `Papers.arxiv_2212_13926.image_add_mul_p_eq_range`
- `Papers.arxiv_2212_13926.nyirendaSumG_split`,
  `Papers.arxiv_2212_13926.nyirendaSumK_split`,
  `Papers.arxiv_2212_13926.sum_nyirendaSumG_add_mul_Q_eq`,
  `Papers.arxiv_2212_13926.sum_nyirendaSumK_add_mul_p_eq`,
  `Papers.arxiv_2212_13926.sum_nyirendaSumG_add_nyirendaSumK_eq`
- `Papers.arxiv_2212_13926.sum_Icc_nyirendaForwardMult_eq`,
  `Papers.arxiv_2212_13926.nyirendaForward`,
  `Papers.arxiv_2212_13926.count_nyirendaForward`

## Source correspondence

Source file: `main.tex`:

- Lines 166–170: `nyirendaSumG` ($G(x, y)$) and `nyirendaSumK` ($K(x, y)$).
- Lines 174–180: `nyirendaSumG_split` and `nyirendaSumK_split`.
- Lines 191–203: `image_add_mul_Q_eq_range`, `image_add_mul_p_eq_range`,
  `sum_nyirendaSumG_add_mul_Q_eq`, and `sum_nyirendaSumK_add_mul_p_eq`.
- Lines 203–210: `sum_nyirendaSumG_add_nyirendaSumK_eq`, `sum_Icc_nyirendaForwardMult_eq`,
  `nyirendaForward`, and `count_nyirendaForward`.

## Formalization Notes

None in the weight-preservation argument (lines 135–210).
-/

public section

namespace Papers.arxiv_2212_13926

/-! ### Summation Operators and Residue-Set Identities -/

/-- Truncated residue-class weighted sum `G(x, y)`. -/
def nyirendaSumG (g : ℕ → ℕ) (N x y : ℕ) : ℕ :=
  ∑ t ∈ Finset.range (N + 1), (x * t + y) * g (x * t + y)

/-- Definitional unfolding of `nyirendaSumG`. -/
theorem nyirendaSumG_def (g : ℕ → ℕ) (N x y : ℕ) :
    nyirendaSumG g N x y = ∑ t ∈ Finset.range (N + 1), (x * t + y) * g (x * t + y) := by
  rfl

/-- Truncated residue-class weighted sum `K(x, y)`. -/
def nyirendaSumK (k : ℕ → ℕ) (N x y : ℕ) : ℕ :=
  ∑ t ∈ Finset.range (N + 1), (x * t + y) * k (x * t + y)

/-- Definitional unfolding of `nyirendaSumK`. -/
theorem nyirendaSumK_def (k : ℕ → ℕ) (N x y : ℕ) :
    nyirendaSumK k N x y = ∑ t ∈ Finset.range (N + 1), (x * t + y) * k (x * t + y) := by
  rfl

/-- The residue-class image `{j + (p * r + a) * l | j < p * r + a, l < p}` equals
`Finset.range (p ^ 2 * r + p * a)`. -/
theorem image_add_mul_Q_eq_range {a p r : ℕ} (ha : 0 < a) (hp : 0 < p) :
    (Finset.range (p * r + a) ×ˢ Finset.range p).image (fun z ↦ z.1 + (p * r + a) * z.2) =
      Finset.range (p ^ 2 * r + p * a) := by
  have hQ_pos : 0 < p * r + a := by positivity
  have hM : p ^ 2 * r + p * a = (p * r + a) * p := by ring
  ext m
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
  constructor
  · rintro ⟨j, l, ⟨hj, hl⟩, rfl⟩
    nlinarith
  · intro hm
    rw [hM] at hm
    refine ⟨m % (p * r + a), m / (p * r + a), ⟨Nat.mod_lt m hQ_pos, ?_⟩, ?_⟩
    · exact Nat.div_lt_of_lt_mul (by linarith)
    · rw [add_comm, Nat.div_add_mod m (p * r + a)]

/-- The residue-class image `{j + p * l | j < p, l < p * r + a}` equals
`Finset.range (p ^ 2 * r + p * a)`. -/
theorem image_add_mul_p_eq_range {a p r : ℕ} (ha : 0 < a) (hp : 0 < p) :
    (Finset.range p ×ˢ Finset.range (p * r + a)).image (fun z ↦ z.1 + p * z.2) =
      Finset.range (p ^ 2 * r + p * a) := by
  have hQ_pos : 0 < p * r + a := by positivity
  have hM : p ^ 2 * r + p * a = p * (p * r + a) := by ring
  ext m
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
  constructor
  · rintro ⟨j, l, ⟨hj, hl⟩, rfl⟩
    nlinarith
  · intro hm
    rw [hM] at hm
    refine ⟨m % p, m / p, ⟨Nat.mod_lt m hp, ?_⟩, ?_⟩
    · exact Nat.div_lt_of_lt_mul (by linarith)
    · rw [add_comm, Nat.div_add_mod m p]

/-! ### Summation-Operator Splitting and Reindexing Identities -/

private lemma sum_range_mul_eq (f : ℕ → ℕ) {q N : ℕ} (hq : 0 < q) :
    ∑ i ∈ Finset.range (q * N), f i =
      ∑ r ∈ Finset.range q, ∑ t ∈ Finset.range N, f (q * t + r) := by
  rw [Finset.sum_comm, ← Finset.sum_product']
  refine (Finset.sum_bij (fun z _ ↦ q * z.1 + z.2) ?_ ?_ ?_ ?_).symm
  · intro z hz
    simp only [Finset.mem_product, Finset.mem_range] at hz ⊢
    nlinarith
  · intro z₁ hz₁ z₂ hz₂ heq
    simp only [Finset.mem_product, Finset.mem_range] at hz₁ hz₂
    have hr : z₁.2 = z₂.2 := by
      have hmod := congrArg (· % q) heq
      rwa [Nat.mul_add_mod, Nat.mul_add_mod,
        Nat.mod_eq_of_lt hz₁.2, Nat.mod_eq_of_lt hz₂.2] at hmod
    exact Prod.ext (Nat.mul_left_cancel hq (by omega)) hr
  · intro i hi
    simp only [Finset.mem_range] at hi
    exact ⟨(i / q, i % q), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.div_lt_of_lt_mul hi),
      Finset.mem_range.mpr (Nat.mod_lt i hq)⟩, Nat.div_add_mod i q⟩
  · intro _ _
    rfl

private lemma sum_range_affine_split {f : ℕ → ℕ} {n x q y : ℕ}
    (hx : 0 < x) (hq : 0 < q) (hf : ∀ m, n < m → f m = 0) :
    ∑ t ∈ Finset.range (n + 1), (x * t + y) * f (x * t + y) =
      ∑ l ∈ Finset.range q,
        ∑ t ∈ Finset.range (n + 1),
          ((q * x) * t + (y + x * l)) * f ((q * x) * t + (y + x * l)) := by
  have htrunc :
      ∑ u ∈ Finset.range (n + 1), (x * u + y) * f (x * u + y) =
        ∑ u ∈ Finset.range (q * (n + 1)), (x * u + y) * f (x * u + y) := by
    apply Finset.sum_subset (Finset.range_mono (Nat.le_mul_of_pos_left (n + 1) hq))
    intro u _ hu
    simp only [Finset.mem_range, not_lt] at hu
    have hgt : n < x * u + y := by
      have hle : u ≤ x * u := Nat.le_mul_of_pos_left u hx
      omega
    simp [hf _ hgt]
  rw [htrunc, sum_range_mul_eq (fun u ↦ (x * u + y) * f (x * u + y)) hq]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
  have hlin : x * (q * t + l) + y = (q * x) * t + (y + x * l) := by ring
  rw [hlin]

/-- Splitting the operator `nyirendaSumG` of step `p * r + a` into `p` residue progressions of
step `p ^ 2 * r + p * a`. -/
theorem nyirendaSumG_split {a p r n : ℕ} (ha : 0 < a) (hp : 0 < p)
    (g : ℕ → ℕ) (hg_gt : ∀ m, n < m → g m = 0) (j : ℕ) :
    nyirendaSumG g n (p * r + a) j =
      ∑ l ∈ Finset.range p, nyirendaSumG g n (p ^ 2 * r + p * a) (j + (p * r + a) * l) := by
  have hQ_pos : 0 < p * r + a := by positivity
  have hM : p * (p * r + a) = p ^ 2 * r + p * a := by ring
  simp only [nyirendaSumG_def]
  rw [sum_range_affine_split hQ_pos hp hg_gt]
  simp only [hM]

/-- Splitting the operator `nyirendaSumK` of step `p` into `p * r + a` residue progressions of
step `p ^ 2 * r + p * a`. -/
theorem nyirendaSumK_split {a p r n : ℕ} (ha : 0 < a) (hp : 0 < p)
    (k : ℕ → ℕ) (hk_gt : ∀ m, n < m → k m = 0) (j : ℕ) :
    nyirendaSumK k n p j =
      ∑ l ∈ Finset.range (p * r + a), nyirendaSumK k n (p ^ 2 * r + p * a) (j + p * l) := by
  have hQ_pos : 0 < p * r + a := by positivity
  have hM : (p * r + a) * p = p ^ 2 * r + p * a := by ring
  simp only [nyirendaSumK_def]
  rw [sum_range_affine_split hp hQ_pos hk_gt]
  simp only [hM]

/-- Reindexing the double sum of `nyirendaSumG` over `(j, l) ∈ range (p * r + a) ×ˢ range p`
via `image_add_mul_Q_eq_range`. -/
theorem sum_nyirendaSumG_add_mul_Q_eq {a p r n : ℕ} (ha : 0 < a) (hp : 0 < p) (g : ℕ → ℕ) :
    ∑ j ∈ Finset.range (p * r + a), ∑ l ∈ Finset.range p,
        nyirendaSumG g n (p ^ 2 * r + p * a) (j + (p * r + a) * l) =
      ∑ m ∈ Finset.range (p ^ 2 * r + p * a), nyirendaSumG g n (p ^ 2 * r + p * a) m := by
  have hQ_pos : 0 < p * r + a := by positivity
  rw [← image_add_mul_Q_eq_range ha hp, Finset.sum_image]
  · rw [Finset.sum_product]
  · intro z₁ hz₁ z₂ hz₂ heq
    dsimp only at heq
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at hz₁ hz₂
    have hj : z₁.1 = z₂.1 := by
      have hmod := congrArg (· % (p * r + a)) heq
      rwa [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hz₁.1, Nat.mod_eq_of_lt hz₂.1] at hmod
    have hl : z₁.2 = z₂.2 := Nat.mul_left_cancel hQ_pos (by omega)
    exact Prod.ext hj hl

/-- Reindexing the double sum of `nyirendaSumK` over `(j, l) ∈ range p ×ˢ range (p * r + a)`
via `image_add_mul_p_eq_range`. -/
theorem sum_nyirendaSumK_add_mul_p_eq {a p r n : ℕ} (ha : 0 < a) (hp : 0 < p) (k : ℕ → ℕ) :
    ∑ j ∈ Finset.range p, ∑ l ∈ Finset.range (p * r + a),
        nyirendaSumK k n (p ^ 2 * r + p * a) (j + p * l) =
      ∑ m ∈ Finset.range (p ^ 2 * r + p * a), nyirendaSumK k n (p ^ 2 * r + p * a) m := by
  rw [← image_add_mul_p_eq_range ha hp, Finset.sum_image]
  · rw [Finset.sum_product]
  · intro z₁ hz₁ z₂ hz₂ heq
    dsimp only at heq
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at hz₁ hz₂
    have hj : z₁.1 = z₂.1 := by
      have hmod := congrArg (· % p) heq
      rwa [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hz₁.1, Nat.mod_eq_of_lt hz₂.1] at hmod
    have hl : z₁.2 = z₂.2 := Nat.mul_left_cancel hp (by omega)
    exact Prod.ext hj hl

/-- Recombining the full residue-class sums of `nyirendaSumG` and `nyirendaSumK` modulo `M`
recovers the weighted sum `∑ i ∈ Finset.Icc 1 n, i * h i`. -/
theorem sum_nyirendaSumG_add_nyirendaSumK_eq {M n : ℕ} (hM : 0 < M)
    {g k h : ℕ → ℕ} (hsplit : ∀ m, k m + g m = h m) (hh_gt : ∀ m, n < m → h m = 0) :
    ∑ m ∈ Finset.range M, nyirendaSumG g n M m + ∑ m ∈ Finset.range M, nyirendaSumK k n M m =
      ∑ i ∈ Finset.Icc 1 n, i * h i := by
  have hcombine :
      ∑ m ∈ Finset.range M, (nyirendaSumG g n M m + nyirendaSumK k n M m) =
        ∑ m ∈ Finset.range M, ∑ t ∈ Finset.range (n + 1), (M * t + m) * h (M * t + m) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [nyirendaSumG_def, nyirendaSumK_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [← mul_add, add_comm (g _), hsplit]
  have hcollapse :
      ∑ i ∈ Finset.range (M * (n + 1)), i * h i = ∑ i ∈ Finset.Icc 1 n, i * h i := by
    symm
    apply Finset.sum_subset
    · intro i hi
      simp only [Finset.mem_Icc, Finset.mem_range] at hi ⊢
      have hle : n + 1 ≤ M * (n + 1) := Nat.le_mul_of_pos_left (n + 1) hM
      omega
    · intro i _ hi
      simp only [Finset.mem_Icc, not_and, not_le] at hi
      by_cases hi1 : 1 ≤ i
      · simp [hh_gt i (hi hi1)]
      · have hi0 : i = 0 := by omega
        simp [hi0]
  calc
    ∑ m ∈ Finset.range M, nyirendaSumG g n M m + ∑ m ∈ Finset.range M, nyirendaSumK k n M m
      = ∑ m ∈ Finset.range M, (nyirendaSumG g n M m + nyirendaSumK k n M m) :=
          (Finset.sum_add_distrib).symm
    _ = ∑ m ∈ Finset.range M, ∑ t ∈ Finset.range (n + 1), (M * t + m) * h (M * t + m) := hcombine
    _ = ∑ i ∈ Finset.range (M * (n + 1)), i * h i :=
          (sum_range_mul_eq (fun i ↦ i * h i) hM).symm
    _ = ∑ i ∈ Finset.Icc 1 n, i * h i := hcollapse

/-! ### Weight Preservation and Forward Map -/

private lemma sum_filter_not_Q_dvd_and_p_dvd_eq_sum_G {a p r n : ℕ} (ha : 0 < a)
    (hcop : Nat.Coprime a p) (hlt : a < p) (h : ℕ → ℕ) (hh_gt : ∀ m, n < m → h m = 0)
    (hpdvdg : ∀ m, p ∣ nyirendaG a p r (h m)) :
    ∑ f ∈ (Finset.Icc 1 ((p ^ 2 * r + p * a) * n)).filter
        (fun f ↦ ¬ p * r + a ∣ f ∧ p ∣ f), f * nyirendaForwardMult a p r h f =
      ∑ j ∈ Finset.Icc 1 (p * r + a - 1), ∑ l ∈ Finset.range p,
        nyirendaSumG (fun i ↦ nyirendaG a p r (h i)) n (p ^ 2 * r + p * a)
          (j + (p * r + a) * l) := by
  set Q : ℕ := p * r + a
  set M : ℕ := p ^ 2 * r + p * a
  set g : ℕ → ℕ := fun i ↦ nyirendaG a p r (h i)
  have hp_pos : 0 < p := ha.trans hlt
  have hQ_pos : 0 < Q := by positivity
  have hM_eq : M = p * Q := by dsimp [M, Q]; ring
  have hcopPQ : Nat.Coprime p Q := by
    rw [Nat.coprime_comm]
    simpa [Q, Nat.coprime_add_mul_left_right] using hcop
  have hg_gt : ∀ m, n < m → g m = 0 := fun m hm ↦ by simp [g, hh_gt m hm]
  have hstep1 :
      ∑ f ∈ (Finset.Icc 1 (M * n)).filter (fun f ↦ ¬ Q ∣ f ∧ p ∣ f),
          f * nyirendaForwardMult a p r h f =
        ∑ j ∈ Finset.Icc 1 (Q - 1), ∑ t ∈ Finset.range n, (Q * t + j) * g (Q * t + j) := by
    rw [← Finset.sum_product']
    refine (Finset.sum_bij (fun z _ ↦ M * z.2 + p * z.1) ?_ ?_ ?_ ?_).symm
    · intro z hz
      simp only [Finset.mem_product, Finset.mem_Icc, Finset.mem_range, Finset.mem_filter] at hz ⊢
      have hj_lt : z.1 < Q := by omega
      have hfac : M * z.2 + p * z.1 = p * (Q * z.2 + z.1) := by rw [hM_eq]; ring
      have hQt : Q * z.2 + z.1 ≤ Q * n := by nlinarith
      refine ⟨⟨by rw [hfac]; exact Nat.mul_pos hp_pos (Nat.add_pos_right _ hz.1.1), ?_⟩, ?_, ?_⟩
      · rw [hfac, hM_eq, mul_assoc]
        exact Nat.mul_le_mul_left p hQt
      · rw [hfac]
        intro hdvd
        have hdvd' : Q ∣ Q * z.2 + z.1 := hcopPQ.symm.dvd_of_dvd_mul_left hdvd
        have hdvd_j : Q ∣ z.1 := (Nat.dvd_add_right (dvd_mul_right _ _)).mp hdvd'
        exact absurd (Nat.le_of_dvd hz.1.1 hdvd_j) (not_le_of_gt hj_lt)
      · exact ⟨Q * z.2 + z.1, hfac⟩
    · intro z₁ hz₁ z₂ hz₂ heq
      simp only [Finset.mem_product, Finset.mem_Icc, Finset.mem_range] at hz₁ hz₂
      have hj₁ : z₁.1 < Q := by omega
      have hj₂ : z₂.1 < Q := by omega
      have hfac₁ : M * z₁.2 + p * z₁.1 = p * (Q * z₁.2 + z₁.1) := by rw [hM_eq]; ring
      have hfac₂ : M * z₂.2 + p * z₂.1 = p * (Q * z₂.2 + z₂.1) := by rw [hM_eq]; ring
      rw [hfac₁, hfac₂] at heq
      have hinner : Q * z₁.2 + z₁.1 = Q * z₂.2 + z₂.1 := Nat.mul_left_cancel hp_pos heq
      have hj : z₁.1 = z₂.1 := by
        have hmod := congrArg (· % Q) hinner
        rwa [Nat.mul_add_mod, Nat.mul_add_mod,
          Nat.mod_eq_of_lt hj₁, Nat.mod_eq_of_lt hj₂] at hmod
      exact Prod.ext hj (Nat.mul_left_cancel hQ_pos (by omega))
    · intro f hf
      simp only [Finset.mem_filter, Finset.mem_Icc] at hf
      obtain ⟨⟨hf1, hfMn⟩, ⟨hnotQ, ⟨m, rfl⟩⟩⟩ := hf
      have hmQn : m ≤ Q * n := by
        rw [hM_eq, mul_assoc] at hfMn
        exact Nat.le_of_mul_le_mul_left hfMn hp_pos
      have hnotQm : ¬ Q ∣ m := fun hQm ↦ hnotQ (dvd_mul_of_dvd_right hQm p)
      have hj_pos : 1 ≤ m % Q := Nat.pos_of_ne_zero fun h0 ↦ hnotQm (Nat.dvd_of_mod_eq_zero h0)
      have hj_lt : m % Q < Q := Nat.mod_lt m hQ_pos
      have hdiv : Q * (m / Q) + m % Q = m := Nat.div_add_mod m Q
      have ht_lt : m / Q < n := Nat.lt_of_mul_lt_mul_left (a := Q) (by omega)
      refine ⟨(m % Q, m / Q), Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨hj_pos, by omega⟩, Finset.mem_range.mpr ht_lt⟩, ?_⟩
      calc
        M * (m / Q) + p * (m % Q) = p * (Q * (m / Q) + m % Q) := by rw [hM_eq]; ring
        _ = p * m := by rw [hdiv]
    · intro z hz
      simp only [Finset.mem_product] at hz
      rw [nyirendaForwardMult_mul_p_add ha hcop hlt h hz.1]
      have hfac : M * z.2 + p * z.1 = (Q * z.2 + z.1) * p := by rw [hM_eq]; ring
      change (Q * z.2 + z.1) * g (Q * z.2 + z.1) =
        (M * z.2 + p * z.1) * (g (Q * z.2 + z.1) / p)
      rw [hfac, mul_assoc, Nat.mul_div_cancel' (hpdvdg _)]
  have hstep2 :
      ∑ j ∈ Finset.Icc 1 (Q - 1), ∑ t ∈ Finset.range n, (Q * t + j) * g (Q * t + j) =
        ∑ j ∈ Finset.Icc 1 (Q - 1), nyirendaSumG g n Q j := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    rw [nyirendaSumG_def, Finset.sum_range_succ]
    have hgt : n < Q * n + j := by nlinarith
    simp [hg_gt _ hgt]
  rw [hstep1, hstep2]
  refine Finset.sum_congr rfl fun j _ ↦ nyirendaSumG_split ha hp_pos g hg_gt j

private lemma sum_Icc_eq_sum_range_mul {f : ℕ → ℕ} {p n : ℕ} (hp : 0 < p)
    (hf0 : f 0 = 0) (hf_gt : ∀ u, p * n < u → f u = 0) :
    ∑ u ∈ Finset.Icc 1 (p * n), f u = ∑ u ∈ Finset.range (p * (n + 1)), f u := by
  apply Finset.sum_subset
  · intro u hu
    simp only [Finset.mem_Icc, Finset.mem_range] at hu ⊢
    nlinarith
  · intro u _ hu
    simp only [Finset.mem_Icc, not_and, not_le] at hu
    by_cases hu1 : 1 ≤ u
    · exact hf_gt u (hu hu1)
    · have hu0 : u = 0 := by omega
      exact hu0 ▸ hf0

private lemma sum_filter_Q_dvd_eq_sum_K_add_sum_G {a p r n : ℕ} (ha : 0 < a) (hlt : a < p)
    (h : ℕ → ℕ) (hh_gt : ∀ m, n < m → h m = 0) :
    ∑ f ∈ (Finset.Icc 1 ((p ^ 2 * r + p * a) * n)).filter (p * r + a ∣ ·),
        f * nyirendaForwardMult a p r h f =
      ∑ j ∈ Finset.range p, ∑ l ∈ Finset.range (p * r + a),
          nyirendaSumK (fun i ↦ nyirendaK a p r (h i)) n (p ^ 2 * r + p * a) (j + p * l) +
        ∑ l ∈ Finset.range p,
          nyirendaSumG (fun i ↦ nyirendaG a p r (h i)) n (p ^ 2 * r + p * a)
            ((p * r + a) * l) := by
  set Q : ℕ := p * r + a
  set M : ℕ := p ^ 2 * r + p * a
  set k : ℕ → ℕ := fun i ↦ nyirendaK a p r (h i)
  set g : ℕ → ℕ := fun i ↦ nyirendaG a p r (h i)
  have hp_pos : 0 < p := ha.trans hlt
  have hQ_pos : 0 < Q := by positivity
  have hM_eq : M = p * Q := by dsimp [M, Q]; ring
  have hQdvd_k : ∀ m, Q ∣ k m := fun m ↦ by
    rw [show k m = nyirendaK a p r (h m) from rfl, nyirendaK_def]
    exact dvd_mul_right _ _
  have hk_gt : ∀ m, n < m → k m = 0 := fun m hm ↦ by simp [k, hh_gt m hm]
  have hg_gt : ∀ m, n < m → g m = 0 := fun m hm ↦ by simp [g, hh_gt m hm]
  have hS1 :
      ∑ f ∈ (Finset.Icc 1 (M * n)).filter (Q ∣ ·), f * nyirendaForwardMult a p r h f =
        ∑ u ∈ Finset.Icc 1 (p * n), (u * k u + (Q * u) * g (Q * u)) := by
    refine (Finset.sum_bij (fun u _ ↦ Q * u) ?_ ?_ ?_ ?_).symm
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_Icc] at hu ⊢
      refine ⟨⟨Nat.mul_pos hQ_pos hu.1, ?_⟩, dvd_mul_right _ _⟩
      calc
        Q * u ≤ Q * (p * n) := Nat.mul_le_mul_left Q hu.2
        _ = M * n := by rw [hM_eq]; ring
    · intro u₁ _ u₂ _ heq
      exact Nat.mul_left_cancel hQ_pos heq
    · intro f hf
      simp only [Finset.mem_filter, Finset.mem_Icc] at hf
      obtain ⟨⟨hf1, hfMn⟩, ⟨u, rfl⟩⟩ := hf
      refine ⟨u, Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero fun hu0 ↦ by simp [hu0] at hf1, ?_⟩, rfl⟩
      rw [hM_eq, mul_comm p Q, mul_assoc] at hfMn
      exact Nat.le_of_mul_le_mul_left hfMn hQ_pos
    · intro u hu
      have hu1 : 1 ≤ u := (Finset.mem_Icc.mp hu).1
      have hQu_pos : 0 < Q * u := Nat.mul_pos hQ_pos hu1
      rw [nyirendaForwardMult_of_Q_dvd a p r h hQu_pos (dvd_mul_right _ _),
        Nat.mul_div_cancel_left _ hQ_pos]
      change u * k u + (Q * u) * g (Q * u) = (Q * u) * (k u / Q + g (Q * u))
      rw [mul_add, mul_comm Q u, mul_assoc u Q (k u / Q),
        Nat.mul_div_cancel' (hQdvd_k u), mul_comm u Q]
  have hk_sum :
      ∑ u ∈ Finset.Icc 1 (p * n), u * k u =
        ∑ j ∈ Finset.range p, ∑ l ∈ Finset.range Q, nyirendaSumK k n M (j + p * l) := by
    rw [sum_Icc_eq_sum_range_mul hp_pos (by simp)
      (fun u hu ↦ by simp [hk_gt u (by nlinarith)]),
      sum_range_mul_eq (fun u ↦ u * k u) hp_pos]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← nyirendaSumK_def]
    exact nyirendaSumK_split ha hp_pos k hk_gt j
  have hg_sum :
      ∑ u ∈ Finset.Icc 1 (p * n), (Q * u) * g (Q * u) =
        ∑ l ∈ Finset.range p, nyirendaSumG g n M (Q * l) := by
    rw [sum_Icc_eq_sum_range_mul hp_pos (by simp)
      (fun u hu ↦ by simp [hg_gt (Q * u) (by nlinarith)]),
      sum_range_mul_eq (fun u ↦ (Q * u) * g (Q * u)) hp_pos]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [nyirendaSumG_def]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hlin : Q * (p * t + l) = M * t + Q * l := by rw [hM_eq]; ring
    rw [hlin]
  rw [hS1, Finset.sum_add_distrib, hk_sum, hg_sum]

/-- Weight preservation for `nyirendaForwardMult` on `l ∈ nyirendaMulSet a p r n`. -/
theorem sum_Icc_nyirendaForwardMult_eq {a p r n : ℕ} (ha : 0 < a) (hcop : Nat.Coprime a p)
    (hlt : a < p) {l : n.Partition} (hl : l ∈ nyirendaMulSet a p r n) :
    ∑ f ∈ Finset.Icc 1 ((p ^ 2 * r + p * a) * n),
      f * nyirendaForwardMult a p r (fun i ↦ l.parts.count i) f = n := by
  set Q : ℕ := p * r + a
  set M : ℕ := p ^ 2 * r + p * a
  set h : ℕ → ℕ := fun i ↦ l.parts.count i
  set k : ℕ → ℕ := fun i ↦ nyirendaK a p r (h i)
  set g : ℕ → ℕ := fun i ↦ nyirendaG a p r (h i)
  have hp_pos : 0 < p := ha.trans hlt
  have hQ_pos : 0 < Q := by positivity
  have hM_pos : 0 < M := by positivity
  have hcond : ∀ m, ∀ j ∈ Finset.range p, h m ≡ j * a [MOD p] → j * Q ≤ h m :=
    (mem_nyirendaMulSet_iff_forall hcop).mp hl
  have hkle : ∀ m, nyirendaK a p r (h m) ≤ h m := fun m ↦
    nyirendaK_le_of_cond hp_pos hcop (hcond m)
  have hsplit : ∀ m, k m + g m = h m := fun m ↦ nyirendaK_add_nyirendaG (hkle m)
  have hpdvdg : ∀ m, p ∣ nyirendaG a p r (h m) := fun m ↦ p_dvd_nyirendaG hp_pos hcop (hkle m)
  have hzero_gt : ∀ m, n < m → h m = 0 := fun m hm ↦
    Multiset.count_eq_zero.mpr fun hmem ↦ (lt_of_le_of_lt (l.le_of_mem_parts hmem) hm).false
  have hS1 := sum_filter_Q_dvd_eq_sum_K_add_sum_G (r := r) ha hlt h hzero_gt
  have hS2 := sum_filter_not_Q_dvd_and_p_dvd_eq_sum_G (r := r) ha hcop hlt h hzero_gt hpdvdg
  have hS3 :
      ∑ f ∈ (Finset.Icc 1 (M * n)).filter (fun f ↦ ¬ Q ∣ f ∧ ¬ p ∣ f),
        f * nyirendaForwardMult a p r h f = 0 := by
    apply Finset.sum_eq_zero
    intro f hf
    have hf' := (Finset.mem_filter.mp hf).2
    rw [nyirendaForwardMult_of_not_dvd a p r h hf'.1 hf'.2, mul_zero]
  have hpartM :
      ∑ f ∈ Finset.Icc 1 (M * n), f * nyirendaForwardMult a p r h f =
        ∑ f ∈ (Finset.Icc 1 (M * n)).filter (Q ∣ ·), f * nyirendaForwardMult a p r h f +
        (∑ f ∈ (Finset.Icc 1 (M * n)).filter (fun f ↦ ¬ Q ∣ f ∧ p ∣ f),
          f * nyirendaForwardMult a p r h f +
         ∑ f ∈ (Finset.Icc 1 (M * n)).filter (fun f ↦ ¬ Q ∣ f ∧ ¬ p ∣ f),
          f * nyirendaForwardMult a p r h f) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (M * n)) (Q ∣ ·)]
    congr 1
    rw [← Finset.sum_filter_add_sum_filter_not ((Finset.Icc 1 (M * n)).filter (¬ Q ∣ ·)) (p ∣ ·)]
    simp [Finset.filter_filter]
  have hrangeQ : Finset.range Q = insert 0 (Finset.Icc 1 (Q - 1)) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have hG_merge :
      ∑ l ∈ Finset.range p, nyirendaSumG g n M (Q * l) +
          ∑ j ∈ Finset.Icc 1 (Q - 1), ∑ l ∈ Finset.range p, nyirendaSumG g n M (j + Q * l) =
        ∑ j ∈ Finset.range Q, ∑ l ∈ Finset.range p, nyirendaSumG g n M (j + Q * l) := by
    rw [hrangeQ, Finset.sum_insert (by simp)]
    simp only [zero_add]
  calc
    ∑ f ∈ Finset.Icc 1 (M * n), f * nyirendaForwardMult a p r h f
      = ∑ j ∈ Finset.range p, ∑ l ∈ Finset.range Q, nyirendaSumK k n M (j + p * l) +
          (∑ l ∈ Finset.range p, nyirendaSumG g n M (Q * l) +
            ∑ j ∈ Finset.Icc 1 (Q - 1),
              ∑ l ∈ Finset.range p, nyirendaSumG g n M (j + Q * l)) := by
          rw [hpartM, hS1, hS2, hS3, add_zero, add_assoc]
    _ = ∑ j ∈ Finset.range p, ∑ l ∈ Finset.range Q, nyirendaSumK k n M (j + p * l) +
          ∑ j ∈ Finset.range Q, ∑ l ∈ Finset.range p, nyirendaSumG g n M (j + Q * l) := by
          rw [hG_merge]
    _ = ∑ j ∈ Finset.range Q, ∑ l ∈ Finset.range p, nyirendaSumG g n M (j + Q * l) +
          ∑ j ∈ Finset.range p, ∑ l ∈ Finset.range Q, nyirendaSumK k n M (j + p * l) :=
          add_comm _ _
    _ = ∑ m ∈ Finset.range M, nyirendaSumG g n M m +
          ∑ m ∈ Finset.range M, nyirendaSumK k n M m := by
          rw [sum_nyirendaSumG_add_mul_Q_eq ha hp_pos g,
            sum_nyirendaSumK_add_mul_p_eq ha hp_pos k]
    _ = ∑ i ∈ Finset.Icc 1 n, i * h i :=
          sum_nyirendaSumG_add_nyirendaSumK_eq hM_pos hsplit hzero_gt
    _ = n := sum_Icc_count_mul_eq l le_rfl

/-- The forward map `φ : nyirendaMulSet a p r n → nyirendaPartSet a p r n`. -/
def nyirendaForward {a p r n : ℕ} (ha : 0 < a) (hcop : Nat.Coprime a p) (hlt : a < p)
    (l : nyirendaMulSet a p r n) : nyirendaPartSet a p r n :=
  ⟨ofCount n ((p ^ 2 * r + p * a) * n) (nyirendaForwardMult a p r (fun i ↦ l.1.parts.count i))
      (sum_Icc_nyirendaForwardMult_eq ha hcop hlt l.2),
    by
      refine mem_nyirendaPartSet_of_count_eq_nyirendaForwardMult hcop hlt
        (fun i ↦ l.1.parts.count i) ?_
      intro f hf1
      by_cases hfN : f ≤ (p ^ 2 * r + p * a) * n
      · exact count_ofCount_of_mem _ hf1 hfN
      · have hf_gt : (p ^ 2 * r + p * a) * n < f := lt_of_not_ge hfN
        have hzero : ∀ m, n < m → l.1.parts.count m = 0 := fun m hm ↦
          Multiset.count_eq_zero.mpr fun hmem ↦ (lt_of_le_of_lt (l.1.le_of_mem_parts hmem) hm).false
        simp only [count_ofCount, Finset.mem_Icc, hfN, and_false, ↓reduceIte]
        exact (nyirendaForwardMult_eq_zero_of_gt ha hlt hzero hf_gt).symm⟩

/-- Multiplicity formula for `nyirendaForward`. -/
@[simp]
theorem count_nyirendaForward {a p r n : ℕ} (ha : 0 < a) (hcop : Nat.Coprime a p) (hlt : a < p)
    (l : nyirendaMulSet a p r n) {f : ℕ} (hf : 1 ≤ f) :
    (nyirendaForward ha hcop hlt l).1.parts.count f =
      nyirendaForwardMult a p r (fun i ↦ l.1.parts.count i) f := by
  dsimp [nyirendaForward]
  by_cases hfN : f ≤ (p ^ 2 * r + p * a) * n
  · exact count_ofCount_of_mem _ hf hfN
  · have hf_gt : (p ^ 2 * r + p * a) * n < f := lt_of_not_ge hfN
    have hzero : ∀ m, n < m → l.1.parts.count m = 0 := fun m hm ↦
      Multiset.count_eq_zero.mpr fun hmem ↦ (lt_of_le_of_lt (l.1.le_of_mem_parts hmem) hm).false
    simp only [count_ofCount, Finset.mem_Icc, hfN, and_false, ↓reduceIte]
    exact (nyirendaForwardMult_eq_zero_of_gt ha hlt hzero hf_gt).symm

end Papers.arxiv_2212_13926
