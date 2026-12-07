module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alessandro Podo and Filippo Revello, "Integer solutions to the anomaly equations for a class of
chiral gauge theories", arXiv:2205.03428 (v3), https://arxiv.org/abs/2205.03428. Original paper
copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2205_03428.ThreeFlavor

/-!
# Tangent-Plane Ruling Lines and Complete Chiral Classification (`n_f = 3`)

Formalizes the tangent-plane ruling-line parametrization completing Section 3.2.1
(`\label{ssc:n3}`, eqs. (263)–(289)) of Podo and Revello (`arXiv:2205.03428v3`), under standard
Lean axioms:

1. `IsThreeFlavorRulingDir`: tangent-plane ruling-line condition at the base point `(0, 1, 1)` on
   the nondegenerate `n_f = 3` quadric (`k d₂ D₃₁ + ℓ d₃ D₁₂ = 0` and quadratic vanishing along
   `(k, ℓ, m)`).
2. `threeFlavorNondegenRulingRaw*`, `threeFlavorNondegenRulingMu₃`,
   `threeFlavorNondegenRulingSol*`: rational and gcd-normalized integer parametrizations along any
   ruling line, with soundness `isAnomalyCancelled_threeFlavorNondegenRulingRaw` and
   `isAnomalyCancelled_threeFlavorNondegenRulingSol`.
3. `threeFlavorNondegen_chiral_completeness`: complete classification of all chiral solutions
   (`p₁ + q₁ ≠ 0`, `D₂₃ ≠ 0`) into either the affine secant parametrization
   `threeFlavorNondegenSol*` or the tangent-plane ruling-line parametrization
   `threeFlavorNondegenRulingSol*`.

## Source correspondence

- `integers.tex`, Section 3.2.1 (`\label{ssc:n3}`, lines 250–290).

## Formalization Notes

- Section 3.2.1, eqs. (263)–(285): points on the quadric lying in the tangent plane at `(0, 1, 1)`
  (`k d₂ D₃₁ + ℓ d₃ D₁₂ = 0`) are excluded by `threeFlavorNondegenSol*`
  (`tangentPlane_not_in_threeFlavorNondegenSol`) and captured here by
  `threeFlavorNondegenRulingSol*`. See `Papers/arxiv_2205_03428/README.md`
  (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2205_03428

open scoped BigOperators

private lemma int_sign_mul_natAbs_rul (s : ℤ) : s.sign * (s.natAbs : ℤ) = s := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · rw [Int.sign_eq_neg_one_of_neg hs, Int.ofNat_natAbs_of_nonpos hs.le]; ring
  · simp
  · rw [Int.sign_eq_one_of_pos hs, Int.natAbs_of_nonneg hs.le]; ring

private lemma int_sign_sq_of_ne_zero_rul {s : ℤ} (hs : s ≠ 0) : s.sign * s.sign = 1 := by
  rcases lt_or_gt_of_ne hs with h | h
  · rw [Int.sign_eq_neg_one_of_neg h]; ring
  · rw [Int.sign_eq_one_of_pos h]; ring

private lemma finset_gcd_natAbs_dvd_rul {ι : Type*} [Fintype ι] (f : ι → ℤ) (i : ι) :
    ((Finset.univ.gcd fun j : ι ↦ (f j).natAbs : ℕ) : ℤ) ∣ f i :=
  Int.ofNat_dvd_left.mpr (Finset.gcd_dvd (Finset.mem_univ i))

private lemma gcd_rescale_recover_rul {ι : Type*} [Fintype ι] (f : ι → ℤ) (s : ℤ)
    (hs : s ≠ 0) (hf : ∃ i, f i ≠ 0) :
    let g : ℕ := Finset.univ.gcd fun j : ι ↦ (f j).natAbs
    let gs : ℕ := Finset.univ.gcd fun j : ι ↦ (s * f j).natAbs
    ∀ i : ι, (s.sign * (g : ℤ)) * ((s * f i) / (gs : ℤ)) = f i := by
  intro g gs i
  have hgs : gs = s.natAbs * g := by
    have hfun : (fun j : ι ↦ (s * f j).natAbs) = (fun j : ι ↦ s.natAbs * (f j).natAbs) := by
      ext j; exact Int.natAbs_mul s (f j)
    dsimp only [gs, g]
    rw [hfun, Finset.gcd_mul_left, normalize_eq]
  have hg_ne : g ≠ 0 := by
    rcases hf with ⟨i₀, hi₀⟩
    intro hg0
    have hd : g ∣ (f i₀).natAbs := Finset.gcd_dvd (Finset.mem_univ i₀)
    rw [hg0, zero_dvd_iff, Int.natAbs_eq_zero] at hd
    exact hi₀ hd
  have hgs_pos : (0 : ℤ) < (gs : ℤ) := by
    rw [hgs]
    exact Nat.cast_pos.mpr (Nat.mul_pos (Int.natAbs_pos.mpr hs) (Nat.pos_of_ne_zero hg_ne))
  rcases finset_gcd_natAbs_dvd_rul f i with ⟨q, hq⟩
  have hmul : s * f i = (gs : ℤ) * (s.sign * q) := by
    rw [hq, hgs, Nat.cast_mul]
    calc
      s * ((g : ℤ) * q) = (s.sign * (s.natAbs : ℤ)) * ((g : ℤ) * q) := by
        rw [int_sign_mul_natAbs_rul]
      _ = (s.natAbs : ℤ) * (g : ℤ) * (s.sign * q) := by ring
  rw [hmul, Int.mul_ediv_cancel_left _ hgs_pos.ne']
  calc
    s.sign * (g : ℤ) * (s.sign * q) = (s.sign * s.sign) * ((g : ℤ) * q) := by ring
    _ = 1 * f i := by rw [int_sign_sq_of_ne_zero_rul hs, ← hq]
    _ = f i := one_mul _

private lemma fin6_gcd_eq_rul {a₀ a₁ a₂ a₃ a₄ a₅ : ℤ} {f : Fin 6 → ℤ}
    (h0 : a₀ = f 0) (h1 : a₁ = f 1) (h2 : a₂ = f 2)
    (h3 : a₃ = f 3) (h4 : a₄ = f 4) (h5 : a₅ = f 5) :
    (Finset.univ.gcd fun j : Fin 6 ↦ (f j).natAbs) =
      Nat.gcd a₀.natAbs (Nat.gcd a₁.natAbs (Nat.gcd a₂.natAbs
        (Nat.gcd a₃.natAbs (Nat.gcd a₄.natAbs a₅.natAbs)))) := by
  apply Nat.dvd_antisymm
  · refine Nat.dvd_gcd ?_ (Nat.dvd_gcd ?_ (Nat.dvd_gcd ?_
        (Nat.dvd_gcd ?_ (Nat.dvd_gcd ?_ ?_))))
    · rw [h0]; exact Finset.gcd_dvd (Finset.mem_univ (0 : Fin 6))
    · rw [h1]; exact Finset.gcd_dvd (Finset.mem_univ (1 : Fin 6))
    · rw [h2]; exact Finset.gcd_dvd (Finset.mem_univ (2 : Fin 6))
    · rw [h3]; exact Finset.gcd_dvd (Finset.mem_univ (3 : Fin 6))
    · rw [h4]; exact Finset.gcd_dvd (Finset.mem_univ (4 : Fin 6))
    · rw [h5]; exact Finset.gcd_dvd (Finset.mem_univ (5 : Fin 6))
  · refine Finset.dvd_gcd fun i _ ↦ ?_
    fin_cases i
    · change _ ∣ (f 0).natAbs; rw [← h0]; exact Nat.gcd_dvd_left _ _
    · change _ ∣ (f 1).natAbs; rw [← h1]
      exact dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)
    · change _ ∣ (f 2).natAbs; rw [← h2]
      exact dvd_trans (Nat.gcd_dvd_right _ _)
        (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))
    · change _ ∣ (f 3).natAbs; rw [← h3]
      exact dvd_trans (Nat.gcd_dvd_right _ _) (dvd_trans (Nat.gcd_dvd_right _ _)
        (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)))
    · change _ ∣ (f 4).natAbs; rw [← h4]
      exact dvd_trans (Nat.gcd_dvd_right _ _) (dvd_trans (Nat.gcd_dvd_right _ _)
        (dvd_trans (Nat.gcd_dvd_right _ _)
          (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))))
    · change _ ∣ (f 5).natAbs; rw [← h5]
      exact dvd_trans (Nat.gcd_dvd_right _ _) (dvd_trans (Nat.gcd_dvd_right _ _)
        (dvd_trans (Nat.gcd_dvd_right _ _)
          (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _))))

private lemma cubic_sum_quadric_id_rul (d₁ d₂ d₃ T₁ T₂ T₃ p₁ p₂ p₃ q₁ q₂ q₃ : ℤ)
    (h2 : (p₂ + q₂) * dynkinDet d₂ T₂ d₃ T₃ = dynkinDet d₃ T₃ d₁ T₁ * (p₁ + q₁))
    (h3 : (p₃ + q₃) * dynkinDet d₂ T₂ d₃ T₃ = dynkinDet d₁ T₁ d₂ T₂ * (p₁ + q₁)) :
    4 * dynkinDet d₂ T₂ d₃ T₃ ^ 3 *
        ((p₁ ^ 3 + q₁ ^ 3) * d₁ + (p₂ ^ 3 + q₂ ^ 3) * d₂ + (p₃ ^ 3 + q₃ ^ 3) * d₃) =
      (p₁ + q₁) * threeFlavorQuadricForm d₁ d₂ d₃ T₁ T₂ T₃
        (p₁ + q₁) (p₂ - q₂) (p₃ - q₃) (p₁ - q₁) := by
  set D₁₂ := dynkinDet d₁ T₁ d₂ T₂
  set D₂₃ := dynkinDet d₂ T₂ d₃ T₃
  set D₃₁ := dynkinDet d₃ T₃ d₁ T₁
  have ht2 : 4 * D₂₃ ^ 3 * (p₂ ^ 3 + q₂ ^ 3) * d₂ =
      (p₁ + q₁) * (d₂ * D₃₁ ^ 3 * (p₁ + q₁) ^ 2 +
        3 * D₂₃ ^ 2 * d₂ * D₃₁ * (p₂ - q₂) ^ 2) := by
    calc
      4 * D₂₃ ^ 3 * (p₂ ^ 3 + q₂ ^ 3) * d₂ =
          d₂ * ((p₂ + q₂) * D₂₃) * (((p₂ + q₂) * D₂₃) ^ 2 + 3 * D₂₃ ^ 2 * (p₂ - q₂) ^ 2) := by
        ring
      _ = d₂ * (D₃₁ * (p₁ + q₁)) *
            ((D₃₁ * (p₁ + q₁)) ^ 2 + 3 * D₂₃ ^ 2 * (p₂ - q₂) ^ 2) := by rw [h2]
      _ = _ := by ring
  have ht3 : 4 * D₂₃ ^ 3 * (p₃ ^ 3 + q₃ ^ 3) * d₃ =
      (p₁ + q₁) * (d₃ * D₁₂ ^ 3 * (p₁ + q₁) ^ 2 +
        3 * D₂₃ ^ 2 * d₃ * D₁₂ * (p₃ - q₃) ^ 2) := by
    calc
      4 * D₂₃ ^ 3 * (p₃ ^ 3 + q₃ ^ 3) * d₃ =
          d₃ * ((p₃ + q₃) * D₂₃) * (((p₃ + q₃) * D₂₃) ^ 2 + 3 * D₂₃ ^ 2 * (p₃ - q₃) ^ 2) := by
        ring
      _ = d₃ * (D₁₂ * (p₁ + q₁)) *
            ((D₁₂ * (p₁ + q₁)) ^ 2 + 3 * D₂₃ ^ 2 * (p₃ - q₃) ^ 2) := by rw [h3]
      _ = _ := by ring
  calc
    4 * D₂₃ ^ 3 * ((p₁ ^ 3 + q₁ ^ 3) * d₁ + (p₂ ^ 3 + q₂ ^ 3) * d₂ + (p₃ ^ 3 + q₃ ^ 3) * d₃) =
        4 * D₂₃ ^ 3 * (p₁ ^ 3 + q₁ ^ 3) * d₁ + 4 * D₂₃ ^ 3 * (p₂ ^ 3 + q₂ ^ 3) * d₂ +
          4 * D₂₃ ^ 3 * (p₃ ^ 3 + q₃ ^ 3) * d₃ := by ring
    _ = (p₁ + q₁) * threeFlavorQuadricForm d₁ d₂ d₃ T₁ T₂ T₃
          (p₁ + q₁) (p₂ - q₂) (p₃ - q₃) (p₁ - q₁) := by
      rw [ht2, ht3, threeFlavorQuadricForm_apply]
      dsimp only [D₁₂, D₂₃, D₃₁]
      ring

section ThreeFlavorRulingParam

/-- Tangent-plane ruling-line condition for a direction `(k, ℓ, m)` through `(0, 1, 1)` on the
nondegenerate `n_f = 3` quadric: `k d₂ D₃₁ + ℓ d₃ D₁₂ = 0` and
`m² (d₁ D₂₃³ + d₂ D₃₁³ + d₃ D₁₂³) + 3 D₂₃² (k² d₂ D₃₁ + ℓ² d₃ D₁₂) = 0`. -/
def IsThreeFlavorRulingDir (d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m : ℤ) : Prop :=
  k * d₂ * dynkinDet d₃ T₃ d₁ T₁ + ℓ * d₃ * dynkinDet d₁ T₁ d₂ T₂ = 0 ∧
  m ^ 2 * (d₁ * dynkinDet d₂ T₂ d₃ T₃ ^ 3 + d₂ * dynkinDet d₃ T₃ d₁ T₁ ^ 3 +
      d₃ * dynkinDet d₁ T₁ d₂ T₂ ^ 3) +
    3 * dynkinDet d₂ T₂ d₃ T₃ ^ 2 *
      (k ^ 2 * d₂ * dynkinDet d₃ T₃ d₁ T₁ + ℓ ^ 2 * d₃ * dynkinDet d₁ T₁ d₂ T₂) = 0

@[simp, grind =]
theorem isThreeFlavorRulingDir_iff (d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m : ℤ) :
    IsThreeFlavorRulingDir d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m ↔
      k * d₂ * dynkinDet d₃ T₃ d₁ T₁ + ℓ * d₃ * dynkinDet d₁ T₁ d₂ T₂ = 0 ∧
      m ^ 2 * (d₁ * dynkinDet d₂ T₂ d₃ T₃ ^ 3 + d₂ * dynkinDet d₃ T₃ d₁ T₁ ^ 3 +
          d₃ * dynkinDet d₁ T₁ d₂ T₂ ^ 3) +
        3 * dynkinDet d₂ T₂ d₃ T₃ ^ 2 *
          (k ^ 2 * d₂ * dynkinDet d₃ T₃ d₁ T₁ + ℓ ^ 2 * d₃ * dynkinDet d₁ T₁ d₂ T₂) = 0 :=
  Iff.rfl

/-- Raw ruling-line charge `\tilde{p}_1 = D₂₃ (s m + r)`. -/
def threeFlavorNondegenRulingRawP₁ (d₂ d₃ T₂ T₃ m r s : ℤ) : ℤ :=
  dynkinDet d₂ T₂ d₃ T₃ * (s * m + r)

/-- Raw ruling-line charge `\tilde{q}_1 = D₂₃ (s m - r)`. -/
def threeFlavorNondegenRulingRawQ₁ (d₂ d₃ T₂ T₃ m r s : ℤ) : ℤ :=
  dynkinDet d₂ T₂ d₃ T₃ * (s * m - r)

/-- Raw ruling-line charge `\tilde{p}_2 = D₃₁ (s m) + D₂₃ (r + s k)`. -/
def threeFlavorNondegenRulingRawP₂ (d₁ d₂ d₃ T₁ T₂ T₃ k m r s : ℤ) : ℤ :=
  dynkinDet d₃ T₃ d₁ T₁ * (s * m) + dynkinDet d₂ T₂ d₃ T₃ * (r + s * k)

/-- Raw ruling-line charge `\tilde{q}_2 = D₃₁ (s m) - D₂₃ (r + s k)`. -/
def threeFlavorNondegenRulingRawQ₂ (d₁ d₂ d₃ T₁ T₂ T₃ k m r s : ℤ) : ℤ :=
  dynkinDet d₃ T₃ d₁ T₁ * (s * m) - dynkinDet d₂ T₂ d₃ T₃ * (r + s * k)

/-- Raw ruling-line charge `\tilde{p}_3 = D₁₂ (s m) + D₂₃ (r + s ℓ)`. -/
def threeFlavorNondegenRulingRawP₃ (d₁ d₂ d₃ T₁ T₂ T₃ ℓ m r s : ℤ) : ℤ :=
  dynkinDet d₁ T₁ d₂ T₂ * (s * m) + dynkinDet d₂ T₂ d₃ T₃ * (r + s * ℓ)

/-- Raw ruling-line charge `\tilde{q}_3 = D₁₂ (s m) - D₂₃ (r + s ℓ)`. -/
def threeFlavorNondegenRulingRawQ₃ (d₁ d₂ d₃ T₁ T₂ T₃ ℓ m r s : ℤ) : ℤ :=
  dynkinDet d₁ T₁ d₂ T₂ * (s * m) - dynkinDet d₂ T₂ d₃ T₃ * (r + s * ℓ)

@[simp, grind =]
theorem threeFlavorNondegenRulingRawP₁_apply (d₂ d₃ T₂ T₃ m r s : ℤ) :
    threeFlavorNondegenRulingRawP₁ d₂ d₃ T₂ T₃ m r s = dynkinDet d₂ T₂ d₃ T₃ * (s * m + r) := by
  rw [threeFlavorNondegenRulingRawP₁]

@[simp, grind =]
theorem threeFlavorNondegenRulingRawQ₁_apply (d₂ d₃ T₂ T₃ m r s : ℤ) :
    threeFlavorNondegenRulingRawQ₁ d₂ d₃ T₂ T₃ m r s = dynkinDet d₂ T₂ d₃ T₃ * (s * m - r) := by
  rw [threeFlavorNondegenRulingRawQ₁]

@[simp, grind =]
theorem threeFlavorNondegenRulingRawP₂_apply (d₁ d₂ d₃ T₁ T₂ T₃ k m r s : ℤ) :
    threeFlavorNondegenRulingRawP₂ d₁ d₂ d₃ T₁ T₂ T₃ k m r s =
      dynkinDet d₃ T₃ d₁ T₁ * (s * m) + dynkinDet d₂ T₂ d₃ T₃ * (r + s * k) := by
  rw [threeFlavorNondegenRulingRawP₂]

@[simp, grind =]
theorem threeFlavorNondegenRulingRawQ₂_apply (d₁ d₂ d₃ T₁ T₂ T₃ k m r s : ℤ) :
    threeFlavorNondegenRulingRawQ₂ d₁ d₂ d₃ T₁ T₂ T₃ k m r s =
      dynkinDet d₃ T₃ d₁ T₁ * (s * m) - dynkinDet d₂ T₂ d₃ T₃ * (r + s * k) := by
  rw [threeFlavorNondegenRulingRawQ₂]

@[simp, grind =]
theorem threeFlavorNondegenRulingRawP₃_apply (d₁ d₂ d₃ T₁ T₂ T₃ ℓ m r s : ℤ) :
    threeFlavorNondegenRulingRawP₃ d₁ d₂ d₃ T₁ T₂ T₃ ℓ m r s =
      dynkinDet d₁ T₁ d₂ T₂ * (s * m) + dynkinDet d₂ T₂ d₃ T₃ * (r + s * ℓ) := by
  rw [threeFlavorNondegenRulingRawP₃]

@[simp, grind =]
theorem threeFlavorNondegenRulingRawQ₃_apply (d₁ d₂ d₃ T₁ T₂ T₃ ℓ m r s : ℤ) :
    threeFlavorNondegenRulingRawQ₃ d₁ d₂ d₃ T₁ T₂ T₃ ℓ m r s =
      dynkinDet d₁ T₁ d₂ T₂ * (s * m) - dynkinDet d₂ T₂ d₃ T₃ * (r + s * ℓ) := by
  rw [threeFlavorNondegenRulingRawQ₃]

/-- Normalization constant `μ_{ruling}` for the ruling-line charges. -/
def threeFlavorNondegenRulingMu₃ (d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m r s : ℤ) : ℤ :=
  ((Nat.gcd (threeFlavorNondegenRulingRawP₁ d₂ d₃ T₂ T₃ m r s).natAbs
      (Nat.gcd (threeFlavorNondegenRulingRawP₂ d₁ d₂ d₃ T₁ T₂ T₃ k m r s).natAbs
        (Nat.gcd (threeFlavorNondegenRulingRawP₃ d₁ d₂ d₃ T₁ T₂ T₃ ℓ m r s).natAbs
          (Nat.gcd (threeFlavorNondegenRulingRawQ₁ d₂ d₃ T₂ T₃ m r s).natAbs
            (Nat.gcd (threeFlavorNondegenRulingRawQ₂ d₁ d₂ d₃ T₁ T₂ T₃ k m r s).natAbs
              (threeFlavorNondegenRulingRawQ₃ d₁ d₂ d₃ T₁ T₂ T₃ ℓ m r s).natAbs)))) : ℕ) : ℤ)

@[simp, grind =]
theorem threeFlavorNondegenRulingMu₃_apply (d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m r s : ℤ) :
    threeFlavorNondegenRulingMu₃ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m r s =
      ((Nat.gcd (threeFlavorNondegenRulingRawP₁ d₂ d₃ T₂ T₃ m r s).natAbs
          (Nat.gcd (threeFlavorNondegenRulingRawP₂ d₁ d₂ d₃ T₁ T₂ T₃ k m r s).natAbs
            (Nat.gcd (threeFlavorNondegenRulingRawP₃ d₁ d₂ d₃ T₁ T₂ T₃ ℓ m r s).natAbs
              (Nat.gcd (threeFlavorNondegenRulingRawQ₁ d₂ d₃ T₂ T₃ m r s).natAbs
                (Nat.gcd (threeFlavorNondegenRulingRawQ₂ d₁ d₂ d₃ T₁ T₂ T₃ k m r s).natAbs
                  (threeFlavorNondegenRulingRawQ₃
                    d₁ d₂ d₃ T₁ T₂ T₃ ℓ m r s).natAbs)))) : ℕ) : ℤ) := by
  rw [threeFlavorNondegenRulingMu₃]

private lemma threeFlavorNondegenRulingMu₃_dvd_raw (d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m r s : ℤ) :
    let μ := threeFlavorNondegenRulingMu₃ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m r s
    μ ∣ threeFlavorNondegenRulingRawP₁ d₂ d₃ T₂ T₃ m r s ∧
    μ ∣ threeFlavorNondegenRulingRawP₂ d₁ d₂ d₃ T₁ T₂ T₃ k m r s ∧
    μ ∣ threeFlavorNondegenRulingRawP₃ d₁ d₂ d₃ T₁ T₂ T₃ ℓ m r s ∧
    μ ∣ threeFlavorNondegenRulingRawQ₁ d₂ d₃ T₂ T₃ m r s ∧
    μ ∣ threeFlavorNondegenRulingRawQ₂ d₁ d₂ d₃ T₁ T₂ T₃ k m r s ∧
    μ ∣ threeFlavorNondegenRulingRawQ₃ d₁ d₂ d₃ T₁ T₂ T₃ ℓ m r s := by
  intro μ
  dsimp only [μ]; rw [threeFlavorNondegenRulingMu₃_apply]
  refine ⟨Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _),
    Int.ofNat_dvd_left.mpr (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)),
    Int.ofNat_dvd_left.mpr (dvd_trans (Nat.gcd_dvd_right _ _)
      (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))),
    Int.ofNat_dvd_left.mpr (dvd_trans (Nat.gcd_dvd_right _ _)
      (dvd_trans (Nat.gcd_dvd_right _ _)
        (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _)))),
    Int.ofNat_dvd_left.mpr (dvd_trans (Nat.gcd_dvd_right _ _)
      (dvd_trans (Nat.gcd_dvd_right _ _) (dvd_trans (Nat.gcd_dvd_right _ _)
        (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_left _ _))))),
    Int.ofNat_dvd_left.mpr (dvd_trans (Nat.gcd_dvd_right _ _)
      (dvd_trans (Nat.gcd_dvd_right _ _) (dvd_trans (Nat.gcd_dvd_right _ _)
        (dvd_trans (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)))))⟩

/-- Normalized ruling-line integer charge `p₁`. -/
def threeFlavorNondegenRulingSolP₁ (d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m r s n : ℤ) : ℤ :=
  n * (threeFlavorNondegenRulingRawP₁ d₂ d₃ T₂ T₃ m r s /
    threeFlavorNondegenRulingMu₃ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m r s)

/-- Normalized ruling-line integer charge `q₁`. -/
def threeFlavorNondegenRulingSolQ₁ (d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m r s n : ℤ) : ℤ :=
  n * (threeFlavorNondegenRulingRawQ₁ d₂ d₃ T₂ T₃ m r s /
    threeFlavorNondegenRulingMu₃ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m r s)

/-- Normalized ruling-line integer charge `p₂`. -/
def threeFlavorNondegenRulingSolP₂ (d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m r s n : ℤ) : ℤ :=
  n * (threeFlavorNondegenRulingRawP₂ d₁ d₂ d₃ T₁ T₂ T₃ k m r s /
    threeFlavorNondegenRulingMu₃ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m r s)

/-- Normalized ruling-line integer charge `q₂`. -/
def threeFlavorNondegenRulingSolQ₂ (d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m r s n : ℤ) : ℤ :=
  n * (threeFlavorNondegenRulingRawQ₂ d₁ d₂ d₃ T₁ T₂ T₃ k m r s /
    threeFlavorNondegenRulingMu₃ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m r s)

/-- Normalized ruling-line integer charge `p₃`. -/
def threeFlavorNondegenRulingSolP₃ (d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m r s n : ℤ) : ℤ :=
  n * (threeFlavorNondegenRulingRawP₃ d₁ d₂ d₃ T₁ T₂ T₃ ℓ m r s /
    threeFlavorNondegenRulingMu₃ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m r s)

/-- Normalized ruling-line integer charge `q₃`. -/
def threeFlavorNondegenRulingSolQ₃ (d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m r s n : ℤ) : ℤ :=
  n * (threeFlavorNondegenRulingRawQ₃ d₁ d₂ d₃ T₁ T₂ T₃ ℓ m r s /
    threeFlavorNondegenRulingMu₃ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m r s)

@[simp, grind =]
theorem threeFlavorNondegenRulingSolP₁_apply (d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m r s n : ℤ) :
    threeFlavorNondegenRulingSolP₁ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m r s n =
      n * (threeFlavorNondegenRulingRawP₁ d₂ d₃ T₂ T₃ m r s /
        threeFlavorNondegenRulingMu₃ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m r s) := by
  rw [threeFlavorNondegenRulingSolP₁]

@[simp, grind =]
theorem threeFlavorNondegenRulingSolQ₁_apply (d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m r s n : ℤ) :
    threeFlavorNondegenRulingSolQ₁ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m r s n =
      n * (threeFlavorNondegenRulingRawQ₁ d₂ d₃ T₂ T₃ m r s /
        threeFlavorNondegenRulingMu₃ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m r s) := by
  rw [threeFlavorNondegenRulingSolQ₁]

@[simp, grind =]
theorem threeFlavorNondegenRulingSolP₂_apply (d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m r s n : ℤ) :
    threeFlavorNondegenRulingSolP₂ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m r s n =
      n * (threeFlavorNondegenRulingRawP₂ d₁ d₂ d₃ T₁ T₂ T₃ k m r s /
        threeFlavorNondegenRulingMu₃ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m r s) := by
  rw [threeFlavorNondegenRulingSolP₂]

@[simp, grind =]
theorem threeFlavorNondegenRulingSolQ₂_apply (d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m r s n : ℤ) :
    threeFlavorNondegenRulingSolQ₂ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m r s n =
      n * (threeFlavorNondegenRulingRawQ₂ d₁ d₂ d₃ T₁ T₂ T₃ k m r s /
        threeFlavorNondegenRulingMu₃ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m r s) := by
  rw [threeFlavorNondegenRulingSolQ₂]

@[simp, grind =]
theorem threeFlavorNondegenRulingSolP₃_apply (d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m r s n : ℤ) :
    threeFlavorNondegenRulingSolP₃ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m r s n =
      n * (threeFlavorNondegenRulingRawP₃ d₁ d₂ d₃ T₁ T₂ T₃ ℓ m r s /
        threeFlavorNondegenRulingMu₃ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m r s) := by
  rw [threeFlavorNondegenRulingSolP₃]

@[simp, grind =]
theorem threeFlavorNondegenRulingSolQ₃_apply (d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m r s n : ℤ) :
    threeFlavorNondegenRulingSolQ₃ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m r s n =
      n * (threeFlavorNondegenRulingRawQ₃ d₁ d₂ d₃ T₁ T₂ T₃ ℓ m r s /
        threeFlavorNondegenRulingMu₃ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m r s) := by
  rw [threeFlavorNondegenRulingSolQ₃]

/-- Soundness of the raw ruling-line parametrization: whenever `IsThreeFlavorRulingDir` holds
for `(k, ℓ, m)`, `threeFlavorNondegenRulingRaw*` satisfies `IsAnomalyCancelled` for all `r, s`. -/
theorem isAnomalyCancelled_threeFlavorNondegenRulingRaw {d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m : ℤ}
    (hrul : IsThreeFlavorRulingDir d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m) (r s : ℤ) :
    IsAnomalyCancelled ![d₁, d₂, d₃] ![T₁, T₂, T₃]
      ![threeFlavorNondegenRulingRawP₁ d₂ d₃ T₂ T₃ m r s,
        threeFlavorNondegenRulingRawP₂ d₁ d₂ d₃ T₁ T₂ T₃ k m r s,
        threeFlavorNondegenRulingRawP₃ d₁ d₂ d₃ T₁ T₂ T₃ ℓ m r s]
      ![threeFlavorNondegenRulingRawQ₁ d₂ d₃ T₂ T₃ m r s,
        threeFlavorNondegenRulingRawQ₂ d₁ d₂ d₃ T₁ T₂ T₃ k m r s,
        threeFlavorNondegenRulingRawQ₃ d₁ d₂ d₃ T₁ T₂ T₃ ℓ m r s] := by
  rw [isThreeFlavorRulingDir_iff] at hrul
  rcases hrul with ⟨htan, hquad⟩
  rw [isAnomalyCancelled_three_iff]
  have hlinT : (threeFlavorNondegenRulingRawP₁ d₂ d₃ T₂ T₃ m r s +
        threeFlavorNondegenRulingRawQ₁ d₂ d₃ T₂ T₃ m r s) * T₁ +
      (threeFlavorNondegenRulingRawP₂ d₁ d₂ d₃ T₁ T₂ T₃ k m r s +
        threeFlavorNondegenRulingRawQ₂ d₁ d₂ d₃ T₁ T₂ T₃ k m r s) * T₂ +
      (threeFlavorNondegenRulingRawP₃ d₁ d₂ d₃ T₁ T₂ T₃ ℓ m r s +
        threeFlavorNondegenRulingRawQ₃ d₁ d₂ d₃ T₁ T₂ T₃ ℓ m r s) * T₃ = 0 := by
    calc
      _ = 2 * s * m * (T₁ * dynkinDet d₂ T₂ d₃ T₃ + T₂ * dynkinDet d₃ T₃ d₁ T₁ +
            T₃ * dynkinDet d₁ T₁ d₂ T₂) := by
        simp only [threeFlavorNondegenRulingRawP₁_apply, threeFlavorNondegenRulingRawP₂_apply,
          threeFlavorNondegenRulingRawP₃_apply, threeFlavorNondegenRulingRawQ₁_apply,
          threeFlavorNondegenRulingRawQ₂_apply, threeFlavorNondegenRulingRawQ₃_apply]
        ring
      _ = 0 := by rw [dynkinDet_cyclic_T, mul_zero]
  have hlind : (threeFlavorNondegenRulingRawP₁ d₂ d₃ T₂ T₃ m r s +
        threeFlavorNondegenRulingRawQ₁ d₂ d₃ T₂ T₃ m r s) * d₁ +
      (threeFlavorNondegenRulingRawP₂ d₁ d₂ d₃ T₁ T₂ T₃ k m r s +
        threeFlavorNondegenRulingRawQ₂ d₁ d₂ d₃ T₁ T₂ T₃ k m r s) * d₂ +
      (threeFlavorNondegenRulingRawP₃ d₁ d₂ d₃ T₁ T₂ T₃ ℓ m r s +
        threeFlavorNondegenRulingRawQ₃ d₁ d₂ d₃ T₁ T₂ T₃ ℓ m r s) * d₃ = 0 := by
    calc
      _ = 2 * s * m * (d₁ * dynkinDet d₂ T₂ d₃ T₃ + d₂ * dynkinDet d₃ T₃ d₁ T₁ +
            d₃ * dynkinDet d₁ T₁ d₂ T₂) := by
        simp only [threeFlavorNondegenRulingRawP₁_apply, threeFlavorNondegenRulingRawP₂_apply,
          threeFlavorNondegenRulingRawP₃_apply, threeFlavorNondegenRulingRawQ₁_apply,
          threeFlavorNondegenRulingRawQ₂_apply, threeFlavorNondegenRulingRawQ₃_apply]
        ring
      _ = 0 := by rw [dynkinDet_cyclic, mul_zero]
  refine ⟨hlinT, hlind, ?_⟩
  by_cases hD23 : dynkinDet d₂ T₂ d₃ T₃ = 0
  · simp only [threeFlavorNondegenRulingRawP₁_apply, threeFlavorNondegenRulingRawP₂_apply,
      threeFlavorNondegenRulingRawP₃_apply, threeFlavorNondegenRulingRawQ₁_apply,
      threeFlavorNondegenRulingRawQ₂_apply, threeFlavorNondegenRulingRawQ₃_apply, hD23]
    rw [hD23] at hquad
    calc
      _ = 2 * s ^ 3 * m * (m ^ 2 * (d₁ * 0 ^ 3 + d₂ * dynkinDet d₃ T₃ d₁ T₁ ^ 3 +
            d₃ * dynkinDet d₁ T₁ d₂ T₂ ^ 3) + 3 * 0 ^ 2 * (k ^ 2 * d₂ * dynkinDet d₃ T₃ d₁ T₁ +
              ℓ ^ 2 * d₃ * dynkinDet d₁ T₁ d₂ T₂)) := by ring
      _ = 0 := by rw [hquad, mul_zero]
  · have h2 : (threeFlavorNondegenRulingRawP₂ d₁ d₂ d₃ T₁ T₂ T₃ k m r s +
        threeFlavorNondegenRulingRawQ₂ d₁ d₂ d₃ T₁ T₂ T₃ k m r s) * dynkinDet d₂ T₂ d₃ T₃ =
        dynkinDet d₃ T₃ d₁ T₁ * (threeFlavorNondegenRulingRawP₁ d₂ d₃ T₂ T₃ m r s +
          threeFlavorNondegenRulingRawQ₁ d₂ d₃ T₂ T₃ m r s) := by
      simp only [threeFlavorNondegenRulingRawP₁_apply, threeFlavorNondegenRulingRawP₂_apply,
        threeFlavorNondegenRulingRawQ₁_apply, threeFlavorNondegenRulingRawQ₂_apply]; ring
    have h3 : (threeFlavorNondegenRulingRawP₃ d₁ d₂ d₃ T₁ T₂ T₃ ℓ m r s +
        threeFlavorNondegenRulingRawQ₃ d₁ d₂ d₃ T₁ T₂ T₃ ℓ m r s) * dynkinDet d₂ T₂ d₃ T₃ =
        dynkinDet d₁ T₁ d₂ T₂ * (threeFlavorNondegenRulingRawP₁ d₂ d₃ T₂ T₃ m r s +
          threeFlavorNondegenRulingRawQ₁ d₂ d₃ T₂ T₃ m r s) := by
      simp only [threeFlavorNondegenRulingRawP₁_apply, threeFlavorNondegenRulingRawP₃_apply,
        threeFlavorNondegenRulingRawQ₁_apply, threeFlavorNondegenRulingRawQ₃_apply]; ring
    have hQ : threeFlavorQuadricForm d₁ d₂ d₃ T₁ T₂ T₃
        (threeFlavorNondegenRulingRawP₁ d₂ d₃ T₂ T₃ m r s +
          threeFlavorNondegenRulingRawQ₁ d₂ d₃ T₂ T₃ m r s)
        (threeFlavorNondegenRulingRawP₂ d₁ d₂ d₃ T₁ T₂ T₃ k m r s -
          threeFlavorNondegenRulingRawQ₂ d₁ d₂ d₃ T₁ T₂ T₃ k m r s)
        (threeFlavorNondegenRulingRawP₃ d₁ d₂ d₃ T₁ T₂ T₃ ℓ m r s -
          threeFlavorNondegenRulingRawQ₃ d₁ d₂ d₃ T₁ T₂ T₃ ℓ m r s)
        (threeFlavorNondegenRulingRawP₁ d₂ d₃ T₂ T₃ m r s -
          threeFlavorNondegenRulingRawQ₁ d₂ d₃ T₂ T₃ m r s) = 0 := by
      have hid : threeFlavorQuadricForm d₁ d₂ d₃ T₁ T₂ T₃
          (threeFlavorNondegenRulingRawP₁ d₂ d₃ T₂ T₃ m r s +
            threeFlavorNondegenRulingRawQ₁ d₂ d₃ T₂ T₃ m r s)
          (threeFlavorNondegenRulingRawP₂ d₁ d₂ d₃ T₁ T₂ T₃ k m r s -
            threeFlavorNondegenRulingRawQ₂ d₁ d₂ d₃ T₁ T₂ T₃ k m r s)
          (threeFlavorNondegenRulingRawP₃ d₁ d₂ d₃ T₁ T₂ T₃ ℓ m r s -
            threeFlavorNondegenRulingRawQ₃ d₁ d₂ d₃ T₁ T₂ T₃ ℓ m r s)
          (threeFlavorNondegenRulingRawP₁ d₂ d₃ T₂ T₃ m r s -
            threeFlavorNondegenRulingRawQ₁ d₂ d₃ T₂ T₃ m r s) =
          4 * dynkinDet d₂ T₂ d₃ T₃ ^ 2 * (s ^ 2 * (m ^ 2 * (d₁ * dynkinDet d₂ T₂ d₃ T₃ ^ 3 +
              d₂ * dynkinDet d₃ T₃ d₁ T₁ ^ 3 + d₃ * dynkinDet d₁ T₁ d₂ T₂ ^ 3) +
              3 * dynkinDet d₂ T₂ d₃ T₃ ^ 2 * (k ^ 2 * d₂ * dynkinDet d₃ T₃ d₁ T₁ +
                ℓ ^ 2 * d₃ * dynkinDet d₁ T₁ d₂ T₂)) +
            6 * r * s * dynkinDet d₂ T₂ d₃ T₃ ^ 2 * (k * d₂ * dynkinDet d₃ T₃ d₁ T₁ +
              ℓ * d₃ * dynkinDet d₁ T₁ d₂ T₂) +
            3 * r ^ 2 * dynkinDet d₂ T₂ d₃ T₃ ^ 2 * (d₁ * dynkinDet d₂ T₂ d₃ T₃ +
              d₂ * dynkinDet d₃ T₃ d₁ T₁ + d₃ * dynkinDet d₁ T₁ d₂ T₂)) := by
        simp only [threeFlavorQuadricForm_apply, threeFlavorNondegenRulingRawP₁_apply,
          threeFlavorNondegenRulingRawP₂_apply, threeFlavorNondegenRulingRawP₃_apply,
          threeFlavorNondegenRulingRawQ₁_apply, threeFlavorNondegenRulingRawQ₂_apply,
          threeFlavorNondegenRulingRawQ₃_apply]
        ring
      rw [hid, hquad, htan, dynkinDet_cyclic]
      ring
    have hmul := cubic_sum_quadric_id_rul d₁ d₂ d₃ T₁ T₂ T₃
      (threeFlavorNondegenRulingRawP₁ d₂ d₃ T₂ T₃ m r s)
      (threeFlavorNondegenRulingRawP₂ d₁ d₂ d₃ T₁ T₂ T₃ k m r s)
      (threeFlavorNondegenRulingRawP₃ d₁ d₂ d₃ T₁ T₂ T₃ ℓ m r s)
      (threeFlavorNondegenRulingRawQ₁ d₂ d₃ T₂ T₃ m r s)
      (threeFlavorNondegenRulingRawQ₂ d₁ d₂ d₃ T₁ T₂ T₃ k m r s)
      (threeFlavorNondegenRulingRawQ₃ d₁ d₂ d₃ T₁ T₂ T₃ ℓ m r s) h2 h3
    rw [hQ, mul_zero] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 3 hD23))

/-- Soundness of the gcd-normalized ruling-line parametrization: whenever
`IsThreeFlavorRulingDir` holds, `threeFlavorNondegenRulingSol*` satisfies `IsAnomalyCancelled`
for all `r, s, n ∈ ℤ`. -/
theorem isAnomalyCancelled_threeFlavorNondegenRulingSol {d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m : ℤ}
    (hrul : IsThreeFlavorRulingDir d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m) (r s n : ℤ) :
    IsAnomalyCancelled ![d₁, d₂, d₃] ![T₁, T₂, T₃]
      ![threeFlavorNondegenRulingSolP₁ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m r s n,
        threeFlavorNondegenRulingSolP₂ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m r s n,
        threeFlavorNondegenRulingSolP₃ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m r s n]
      ![threeFlavorNondegenRulingSolQ₁ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m r s n,
        threeFlavorNondegenRulingSolQ₂ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m r s n,
        threeFlavorNondegenRulingSolQ₃ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m r s n] := by
  have hraw := isAnomalyCancelled_threeFlavorNondegenRulingRaw hrul r s
  set μ := threeFlavorNondegenRulingMu₃ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m r s
  by_cases hμ : μ = 0
  · apply isAnomalyCancelled_of_vectorlike
    intro i; fin_cases i
    · change threeFlavorNondegenRulingSolP₁ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m r s n +
          threeFlavorNondegenRulingSolQ₁ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m r s n = 0
      rw [threeFlavorNondegenRulingSolP₁_apply, threeFlavorNondegenRulingSolQ₁_apply]
      change n * (_ / μ) + n * (_ / μ) = 0
      rw [hμ, Int.ediv_zero, Int.ediv_zero, mul_zero, add_zero]
    · change threeFlavorNondegenRulingSolP₂ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m r s n +
          threeFlavorNondegenRulingSolQ₂ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m r s n = 0
      rw [threeFlavorNondegenRulingSolP₂_apply, threeFlavorNondegenRulingSolQ₂_apply]
      change n * (_ / μ) + n * (_ / μ) = 0
      rw [hμ, Int.ediv_zero, Int.ediv_zero, mul_zero, add_zero]
    · change threeFlavorNondegenRulingSolP₃ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m r s n +
          threeFlavorNondegenRulingSolQ₃ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m r s n = 0
      rw [threeFlavorNondegenRulingSolP₃_apply, threeFlavorNondegenRulingSolQ₃_apply]
      change n * (_ / μ) + n * (_ / μ) = 0
      rw [hμ, Int.ediv_zero, Int.ediv_zero, mul_zero, add_zero]
  · obtain ⟨dP1, dP2, dP3, dQ1, dQ2, dQ3⟩ :=
      threeFlavorNondegenRulingMu₃_dvd_raw d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m r s
    have hprim := isAnomalyCancelled_ediv hraw hμ
      (fun i ↦ by fin_cases i <;> [exact dP1; exact dP2; exact dP3])
      (fun i ↦ by fin_cases i <;> [exact dQ1; exact dQ2; exact dQ3])
    have hsmul := isAnomalyCancelled_smul hprim n
    have heqP : (fun i : Fin 3 ↦
        n * (![threeFlavorNondegenRulingRawP₁ d₂ d₃ T₂ T₃ m r s,
          threeFlavorNondegenRulingRawP₂ d₁ d₂ d₃ T₁ T₂ T₃ k m r s,
          threeFlavorNondegenRulingRawP₃ d₁ d₂ d₃ T₁ T₂ T₃ ℓ m r s] i / μ)) =
        ![threeFlavorNondegenRulingSolP₁ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m r s n,
          threeFlavorNondegenRulingSolP₂ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m r s n,
          threeFlavorNondegenRulingSolP₃ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m r s n] := by
      ext i; fin_cases i <;> rfl
    have heqQ : (fun i : Fin 3 ↦
        n * (![threeFlavorNondegenRulingRawQ₁ d₂ d₃ T₂ T₃ m r s,
          threeFlavorNondegenRulingRawQ₂ d₁ d₂ d₃ T₁ T₂ T₃ k m r s,
          threeFlavorNondegenRulingRawQ₃ d₁ d₂ d₃ T₁ T₂ T₃ ℓ m r s] i / μ)) =
        ![threeFlavorNondegenRulingSolQ₁ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m r s n,
          threeFlavorNondegenRulingSolQ₂ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m r s n,
          threeFlavorNondegenRulingSolQ₃ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m r s n] := by
      ext i; fin_cases i <;> rfl
    rwa [heqP, heqQ] at hsmul

/-- Complete chiral classification for nondegenerate `n_f = 3`: for any `D₂₃ ≠ 0` and any
solution `(p, q)` of `IsAnomalyCancelled` with `p₁ + q₁ ≠ 0`, setting `k = (p₂ - q₂) - (p₁ - q₁)`,
`ℓ = (p₃ - q₃) - (p₁ - q₁)`, `m = p₁ + q₁`, either `k d₂ D₃₁ + ℓ d₃ D₁₂ ≠ 0` and `(p, q)` arises
from `threeFlavorNondegenSol*`, or `IsThreeFlavorRulingDir d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m` holds and
`(p, q)` lies on a rational ruling line through `(0, 1, 1)` realized by
`threeFlavorNondegenRulingSol*`. -/
theorem threeFlavorNondegen_chiral_completeness (d₁ d₂ d₃ T₁ T₂ T₃ p₁ p₂ p₃ q₁ q₂ q₃ : ℤ)
    (hD23 : dynkinDet d₂ T₂ d₃ T₃ ≠ 0)
    (hsol : IsAnomalyCancelled ![d₁, d₂, d₃] ![T₁, T₂, T₃] ![p₁, p₂, p₃] ![q₁, q₂, q₃])
    (hX : p₁ + q₁ ≠ 0) :
    let k := (p₂ - q₂) - (p₁ - q₁)
    let ℓ := (p₃ - q₃) - (p₁ - q₁)
    let m := p₁ + q₁
    (k * d₂ * dynkinDet d₃ T₃ d₁ T₁ + ℓ * d₃ * dynkinDet d₁ T₁ d₂ T₂ ≠ 0 ∧
      ∃ n : ℤ,
        threeFlavorNondegenSolP₁ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m n = p₁ ∧
        threeFlavorNondegenSolQ₁ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m n = q₁ ∧
        threeFlavorNondegenSolP₂ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m n = p₂ ∧
        threeFlavorNondegenSolQ₂ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m n = q₂ ∧
        threeFlavorNondegenSolP₃ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m n = p₃ ∧
        threeFlavorNondegenSolQ₃ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m n = q₃) ∨
    (IsThreeFlavorRulingDir d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m ∧
      ∃ r s n : ℤ,
        threeFlavorNondegenRulingSolP₁ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m r s n = p₁ ∧
        threeFlavorNondegenRulingSolQ₁ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m r s n = q₁ ∧
        threeFlavorNondegenRulingSolP₂ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m r s n = p₂ ∧
        threeFlavorNondegenRulingSolQ₂ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m r s n = q₂ ∧
        threeFlavorNondegenRulingSolP₃ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m r s n = p₃ ∧
        threeFlavorNondegenRulingSolQ₃ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m r s n = q₃) := by
  intro k ℓ m
  by_cases hnondeg : k * d₂ * dynkinDet d₃ T₃ d₁ T₁ + ℓ * d₃ * dynkinDet d₁ T₁ d₂ T₂ ≠ 0
  · exact Or.inl ⟨hnondeg,
      threeFlavorNondegen_affine_completeness d₁ d₂ d₃ T₁ T₂ T₃ p₁ p₂ p₃ q₁ q₂ q₃
        hD23 hsol hX hnondeg⟩
  · push Not at hnondeg
    right
    rcases (threeFlavor_quadric_reduction d₁ d₂ d₃ T₁ T₂ T₃ p₁ p₂ p₃ q₁ q₂ q₃ hD23 hX).mp hsol
      with ⟨h2, h3, hQ⟩
    have hquad := threeFlavorNondegenQuad_zero_of_secant d₁ d₂ d₃ T₁ T₂ T₃ p₁ p₂ p₃ q₁ q₂ q₃ hQ
    dsimp only at hquad
    rw [hnondeg, mul_zero] at hquad
    have hquad' : m ^ 2 * (d₁ * dynkinDet d₂ T₂ d₃ T₃ ^ 3 + d₂ * dynkinDet d₃ T₃ d₁ T₁ ^ 3 +
          d₃ * dynkinDet d₁ T₁ d₂ T₂ ^ 3) +
        3 * dynkinDet d₂ T₂ d₃ T₃ ^ 2 *
          (k ^ 2 * d₂ * dynkinDet d₃ T₃ d₁ T₁ + ℓ ^ 2 * d₃ * dynkinDet d₁ T₁ d₂ T₂) = 0 := by
      linear_combination hquad
    refine ⟨⟨hnondeg, hquad'⟩, ?_⟩
    set r := p₁ - q₁
    set s₀ := 2 * dynkinDet d₂ T₂ d₃ T₃
    have hs₀ : s₀ ≠ 0 := mul_ne_zero (by norm_num) hD23
    have hp1 : threeFlavorNondegenRulingRawP₁ d₂ d₃ T₂ T₃ m r 1 = s₀ * p₁ := by
      rw [threeFlavorNondegenRulingRawP₁_apply]; dsimp only [m, r, s₀]; ring
    have hq1 : threeFlavorNondegenRulingRawQ₁ d₂ d₃ T₂ T₃ m r 1 = s₀ * q₁ := by
      rw [threeFlavorNondegenRulingRawQ₁_apply]; dsimp only [m, r, s₀]; ring
    have hp2 : threeFlavorNondegenRulingRawP₂ d₁ d₂ d₃ T₁ T₂ T₃ k m r 1 = s₀ * p₂ := by
      rw [threeFlavorNondegenRulingRawP₂_apply]
      calc
        dynkinDet d₃ T₃ d₁ T₁ * (1 * m) + dynkinDet d₂ T₂ d₃ T₃ * (r + 1 * k) =
            dynkinDet d₃ T₃ d₁ T₁ * (p₁ + q₁) + dynkinDet d₂ T₂ d₃ T₃ * (p₂ - q₂) := by
          dsimp only [m, r, k]; ring
        _ = s₀ * p₂ := by rw [← h2]; dsimp only [s₀]; ring
    have hq2 : threeFlavorNondegenRulingRawQ₂ d₁ d₂ d₃ T₁ T₂ T₃ k m r 1 = s₀ * q₂ := by
      rw [threeFlavorNondegenRulingRawQ₂_apply]
      calc
        dynkinDet d₃ T₃ d₁ T₁ * (1 * m) - dynkinDet d₂ T₂ d₃ T₃ * (r + 1 * k) =
            dynkinDet d₃ T₃ d₁ T₁ * (p₁ + q₁) - dynkinDet d₂ T₂ d₃ T₃ * (p₂ - q₂) := by
          dsimp only [m, r, k]; ring
        _ = s₀ * q₂ := by rw [← h2]; dsimp only [s₀]; ring
    have hp3 : threeFlavorNondegenRulingRawP₃ d₁ d₂ d₃ T₁ T₂ T₃ ℓ m r 1 = s₀ * p₃ := by
      rw [threeFlavorNondegenRulingRawP₃_apply]
      calc
        dynkinDet d₁ T₁ d₂ T₂ * (1 * m) + dynkinDet d₂ T₂ d₃ T₃ * (r + 1 * ℓ) =
            dynkinDet d₁ T₁ d₂ T₂ * (p₁ + q₁) + dynkinDet d₂ T₂ d₃ T₃ * (p₃ - q₃) := by
          dsimp only [m, r, ℓ]; ring
        _ = s₀ * p₃ := by rw [← h3]; dsimp only [s₀]; ring
    have hq3 : threeFlavorNondegenRulingRawQ₃ d₁ d₂ d₃ T₁ T₂ T₃ ℓ m r 1 = s₀ * q₃ := by
      rw [threeFlavorNondegenRulingRawQ₃_apply]
      calc
        dynkinDet d₁ T₁ d₂ T₂ * (1 * m) - dynkinDet d₂ T₂ d₃ T₃ * (r + 1 * ℓ) =
            dynkinDet d₁ T₁ d₂ T₂ * (p₁ + q₁) - dynkinDet d₂ T₂ d₃ T₃ * (p₃ - q₃) := by
          dsimp only [m, r, ℓ]; ring
        _ = s₀ * q₃ := by rw [← h3]; dsimp only [s₀]; ring
    let f : Fin 6 → ℤ := ![p₁, p₂, p₃, q₁, q₂, q₃]
    have hf : ∃ i : Fin 6, f i ≠ 0 := by
      by_cases hp1_0 : p₁ = 0
      · refine ⟨3, fun hq1_0 ↦ hX ?_⟩
        simp [f] at hp1_0 hq1_0; omega
      · exact ⟨0, hp1_0⟩
    have hrec := gcd_rescale_recover_rul f s₀ hs₀ hf
    set g : ℕ := Finset.univ.gcd fun j : Fin 6 ↦ (f j).natAbs
    set gs : ℕ := Finset.univ.gcd fun j : Fin 6 ↦ (s₀ * f j).natAbs
    have hgs_eq : (gs : ℤ) = threeFlavorNondegenRulingMu₃ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m r 1 := by
      rw [threeFlavorNondegenRulingMu₃_apply]
      exact congrArg Nat.cast (fin6_gcd_eq_rul
        (f := fun j : Fin 6 ↦ s₀ * f j) hp1 hp2 hp3 hq1 hq2 hq3)
    refine ⟨r, 1, s₀.sign * (g : ℤ), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hi := hrec 0; change s₀.sign * (g : ℤ) * (s₀ * p₁ / (gs : ℤ)) = p₁ at hi
      rw [← hp1, hgs_eq] at hi; exact hi
    · have hi := hrec 3; change s₀.sign * (g : ℤ) * (s₀ * q₁ / (gs : ℤ)) = q₁ at hi
      rw [← hq1, hgs_eq] at hi; exact hi
    · have hi := hrec 1; change s₀.sign * (g : ℤ) * (s₀ * p₂ / (gs : ℤ)) = p₂ at hi
      rw [← hp2, hgs_eq] at hi; exact hi
    · have hi := hrec 4; change s₀.sign * (g : ℤ) * (s₀ * q₂ / (gs : ℤ)) = q₂ at hi
      rw [← hq2, hgs_eq] at hi; exact hi
    · have hi := hrec 2; change s₀.sign * (g : ℤ) * (s₀ * p₃ / (gs : ℤ)) = p₃ at hi
      rw [← hp3, hgs_eq] at hi; exact hi
    · have hi := hrec 5; change s₀.sign * (g : ℤ) * (s₀ * q₃ / (gs : ℤ)) = q₃ at hi
      rw [← hq3, hgs_eq] at hi; exact hi

end ThreeFlavorRulingParam

end Papers.arxiv_2205_03428
