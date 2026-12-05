module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alessandro Podo and Filippo Revello, "Integer solutions to the anomaly equations for a class of
chiral gauge theories", arXiv:2205.03428 (v1), https://arxiv.org/abs/2205.03428. Original paper
copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2205_03428.AnomalySystem

/-!
# Three-Flavor Nondegenerate Anomaly Solutions (`n_f = 3`)

Formalizes the nondegenerate `n_f = 3` theory from Section 3.2 (`\label{ssc:n3}`, lines 200–290)
of Podo and Revello (`arXiv:2205.03428v1`), under standard Lean axioms (see `ThreeFlavorRuling.lean`
for the tangent-plane ruling-line parametrization and complete chiral theorem, `GeneralFlavor.lean`
for the degenerate `D_{ij} = 0` and general `ν = n_f` singular cubic parametrization, and
`PointsAtInfinity.lean` for `W = 0` points at infinity):

1. **Antisymmetric Dynkin-dimension determinant** `dynkinDet`, its cyclic
   identities, `dynkinDet_not_all_same_sign`,
   `exists_perm_dynkinDet_opposite_sign`, and partial degeneracy equivalence
   `threeFlavor_partial_degeneracy_iff` when `D_{12} = 0` and `D_{23} ≠ 0`.
2. **Nondegenerate `n_f = 3` quadric reduction** (`\label{eq:slin}`, eqs. (247)–(258)):
`threeFlavorQuadricForm`, base point
   `(0, 1, 1)`, exact equivalence `threeFlavor_quadric_reduction`, and the non-degenerate witness
   `threeFlavor_quadric_reduction_witness`.
3. **Secant rational parametrization** (eqs. (263)–(289)): `gcd`-normalized secant solution
   `threeFlavorNondegenSol*`, completeness away from the tangent plane
   `threeFlavorNondegen_affine_completeness`, and impossibility of tangent-plane points under
   `threeFlavorNondegenSol*` (`tangentPlane_not_in_threeFlavorNondegenSol`).

## Source correspondence

- `integers.tex`, Section 3.2 (`\label{ssc:n3}`, lines 200–290).

## Formalization Notes

- Section 3.2.1, eqs. (263)–(285): `threeFlavorNondegen_affine_completeness` requires the
  non-tangent-plane condition `k d₂ D₃₁ + ℓ d₃ D₁₂ ≠ 0`; points on rational ruling lines through
  `(0, 1, 1)` require `threeFlavorNondegenRulingSol*`. See `Papers/arxiv_2205_03428/README.md`
  (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2205_03428

open scoped BigOperators

/-! ### Helpers for gcd rescaling and divisibility -/

private lemma int_sign_mul_natAbs (s : ℤ) : s.sign * (s.natAbs : ℤ) = s := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · rw [Int.sign_eq_neg_one_of_neg hs, Int.ofNat_natAbs_of_nonpos hs.le]; ring
  · simp
  · rw [Int.sign_eq_one_of_pos hs, Int.natAbs_of_nonneg hs.le]; ring

private lemma int_sign_sq_of_ne_zero {s : ℤ} (hs : s ≠ 0) : s.sign * s.sign = 1 := by
  rcases lt_or_gt_of_ne hs with h | h
  · rw [Int.sign_eq_neg_one_of_neg h]; ring
  · rw [Int.sign_eq_one_of_pos h]; ring

private lemma finset_gcd_natAbs_dvd {ι : Type*} [Fintype ι] (f : ι → ℤ) (i : ι) :
    ((Finset.univ.gcd fun j : ι ↦ (f j).natAbs : ℕ) : ℤ) ∣ f i :=
  Int.ofNat_dvd_left.mpr (Finset.gcd_dvd (Finset.mem_univ i))

private lemma gcd_rescale_recover {ι : Type*} [Fintype ι] (f : ι → ℤ) (s : ℤ)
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
  rcases finset_gcd_natAbs_dvd f i with ⟨q, hq⟩
  have hmul : s * f i = (gs : ℤ) * (s.sign * q) := by
    rw [hq, hgs, Nat.cast_mul]
    calc
      s * ((g : ℤ) * q) = (s.sign * (s.natAbs : ℤ)) * ((g : ℤ) * q) := by
        rw [int_sign_mul_natAbs]
      _ = (s.natAbs : ℤ) * (g : ℤ) * (s.sign * q) := by ring
  rw [hmul, Int.mul_ediv_cancel_left _ hgs_pos.ne']
  calc
    s.sign * (g : ℤ) * (s.sign * q) = (s.sign * s.sign) * ((g : ℤ) * q) := by ring
    _ = 1 * f i := by rw [int_sign_sq_of_ne_zero hs, ← hq]
    _ = f i := one_mul _

/-- Dividing anomaly-cancelled integer charges `(p, q)` by a nonzero common divisor `μ` preserves
`IsAnomalyCancelled`. -/
theorem isAnomalyCancelled_ediv {ν : ℕ} {d T p q : Fin ν → ℤ} {μ : ℤ}
    (h : IsAnomalyCancelled d T p q) (hμ : μ ≠ 0)
    (hp : ∀ i, μ ∣ p i) (hq : ∀ i, μ ∣ q i) :
    IsAnomalyCancelled d T (fun i ↦ p i / μ) (fun i ↦ q i / μ) := by
  rw [isAnomalyCancelled_def] at h ⊢
  rcases h with ⟨h1, h2, h3⟩
  refine ⟨?_, ?_, ?_⟩
  · apply mul_right_injective₀ hμ
    dsimp only
    rw [mul_zero, ← h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hpi := Int.mul_ediv_cancel' (hp i)
    have hqi := Int.mul_ediv_cancel' (hq i)
    calc
      μ * ((p i / μ + q i / μ) * T i) = (μ * (p i / μ) + μ * (q i / μ)) * T i := by ring
      _ = (p i + q i) * T i := by rw [hpi, hqi]
  · apply mul_right_injective₀ hμ
    dsimp only
    rw [mul_zero, ← h2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hpi := Int.mul_ediv_cancel' (hp i)
    have hqi := Int.mul_ediv_cancel' (hq i)
    calc
      μ * ((p i / μ + q i / μ) * d i) = (μ * (p i / μ) + μ * (q i / μ)) * d i := by ring
      _ = (p i + q i) * d i := by rw [hpi, hqi]
  · apply mul_right_injective₀ (pow_ne_zero 3 hμ)
    dsimp only
    rw [mul_zero, ← h3, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hpi := Int.mul_ediv_cancel' (hp i)
    have hqi := Int.mul_ediv_cancel' (hq i)
    calc
      μ ^ 3 * (((p i / μ) ^ 3 + (q i / μ) ^ 3) * d i) =
          ((μ * (p i / μ)) ^ 3 + (μ * (q i / μ)) ^ 3) * d i := by ring
      _ = (p i ^ 3 + q i ^ 3) * d i := by rw [hpi, hqi]

private lemma fin6_gcd_eq {a₀ a₁ a₂ a₃ a₄ a₅ : ℤ} {f : Fin 6 → ℤ}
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

/-! ### Antisymmetric Dynkin-dimension determinant -/

section DynkinDet

/-- Antisymmetric determinant `D_{ij} = d_i T_j - d_j T_i` built from the
representation dimensions `d_i` and normalized Dynkin indices `T_i`. -/
def dynkinDet (d₁ T₁ d₂ T₂ : ℤ) : ℤ :=
  d₁ * T₂ - d₂ * T₁

@[simp, grind =]
theorem dynkinDet_apply (d₁ T₁ d₂ T₂ : ℤ) :
    dynkinDet d₁ T₁ d₂ T₂ = d₁ * T₂ - d₂ * T₁ := by
  rw [dynkinDet]

theorem dynkinDet_self (d T : ℤ) : dynkinDet d T d T = 0 := by
  rw [dynkinDet_apply, sub_self]

/-- Antisymmetry `D_{ji} = -D_{ij}`. -/
theorem dynkinDet_antisymm (d₁ T₁ d₂ T₂ : ℤ) :
    dynkinDet d₂ T₂ d₁ T₁ = -dynkinDet d₁ T₁ d₂ T₂ := by
  rw [dynkinDet_apply, dynkinDet_apply]
  ring

/-- Cyclic Jacobi-type identity `d₁ D₂₃ + d₂ D₃₁ + d₃ D₁₂ = 0`. -/
theorem dynkinDet_cyclic (d₁ d₂ d₃ T₁ T₂ T₃ : ℤ) :
    d₁ * dynkinDet d₂ T₂ d₃ T₃ + d₂ * dynkinDet d₃ T₃ d₁ T₁ +
      d₃ * dynkinDet d₁ T₁ d₂ T₂ = 0 := by
  simp only [dynkinDet_apply]
  ring

/-- Companion cyclic identity `T₁ D₂₃ + T₂ D₃₁ + T₃ D₁₂ = 0` on Dynkin indices. -/
theorem dynkinDet_cyclic_T (d₁ d₂ d₃ T₁ T₂ T₃ : ℤ) :
    T₁ * dynkinDet d₂ T₂ d₃ T₃ + T₂ * dynkinDet d₃ T₃ d₁ T₁ +
      T₃ * dynkinDet d₁ T₁ d₂ T₂ = 0 := by
  simp only [dynkinDet_apply]
  ring

/-- From the cyclic identity `d₁ D₂₃ + d₂ D₃₁ + d₃ D₁₂ = 0`, when `d₁, d₂, d₃ > 0`, the three
invariants `D₂₃`, `D₃₁`, `D₁₂` cannot all have the same strict sign. -/
theorem dynkinDet_not_all_same_sign {d₁ d₂ d₃ T₁ T₂ T₃ : ℤ}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hd₃ : 0 < d₃) :
    ¬ (0 < dynkinDet d₂ T₂ d₃ T₃ ∧ 0 < dynkinDet d₃ T₃ d₁ T₁ ∧
        0 < dynkinDet d₁ T₁ d₂ T₂) ∧
    ¬ (dynkinDet d₂ T₂ d₃ T₃ < 0 ∧ dynkinDet d₃ T₃ d₁ T₁ < 0 ∧
        dynkinDet d₁ T₁ d₂ T₂ < 0) := by
  have hcyc := dynkinDet_cyclic d₁ d₂ d₃ T₁ T₂ T₃
  exact ⟨fun ⟨h1, h2, h3⟩ ↦ by nlinarith [hd₁, hd₂, hd₃, h1, h2, h3],
    fun ⟨h1, h2, h3⟩ ↦ by nlinarith [hd₁, hd₂, hd₃, h1, h2, h3]⟩

/-- Cyclic flavor permutation placing the opposite-sign invariant into `D₂₃` when
`d₁, d₂, d₃ > 0` and `D₂₃, D₃₁, D₁₂ ≠ 0`, yielding `sgn(D₂₃') = -sgn(D₁₂') = -sgn(D₃₁')`. -/
theorem exists_perm_dynkinDet_opposite_sign {d₁ d₂ d₃ T₁ T₂ T₃ : ℤ}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hd₃ : 0 < d₃)
    (hD23 : dynkinDet d₂ T₂ d₃ T₃ ≠ 0) (hD31 : dynkinDet d₃ T₃ d₁ T₁ ≠ 0)
    (hD12 : dynkinDet d₁ T₁ d₂ T₂ ≠ 0) :
    ∃ a₁ b₁ a₂ b₂ a₃ b₃ : ℤ,
      ((a₁ = d₁ ∧ b₁ = T₁ ∧ a₂ = d₂ ∧ b₂ = T₂ ∧ a₃ = d₃ ∧ b₃ = T₃) ∨
       (a₁ = d₂ ∧ b₁ = T₂ ∧ a₂ = d₃ ∧ b₂ = T₃ ∧ a₃ = d₁ ∧ b₃ = T₁) ∨
       (a₁ = d₃ ∧ b₁ = T₃ ∧ a₂ = d₁ ∧ b₂ = T₁ ∧ a₃ = d₂ ∧ b₃ = T₂)) ∧
      0 < a₁ ∧ 0 < a₂ ∧ 0 < a₃ ∧
      dynkinDet a₂ b₂ a₃ b₃ ≠ 0 ∧ dynkinDet a₃ b₃ a₁ b₁ ≠ 0 ∧ dynkinDet a₁ b₁ a₂ b₂ ≠ 0 ∧
      Int.sign (dynkinDet a₂ b₂ a₃ b₃) = -Int.sign (dynkinDet a₁ b₁ a₂ b₂) ∧
      Int.sign (dynkinDet a₂ b₂ a₃ b₃) = -Int.sign (dynkinDet a₃ b₃ a₁ b₁) := by
  obtain ⟨hpos, hneg⟩ :=
    dynkinDet_not_all_same_sign hd₁ hd₂ hd₃ (T₁ := T₁) (T₂ := T₂) (T₃ := T₃)
  rcases lt_or_gt_of_ne hD23 with h23n | h23p <;>
  rcases lt_or_gt_of_ne hD31 with h31n | h31p <;>
  rcases lt_or_gt_of_ne hD12 with h12n | h12p
  · exact absurd ⟨h23n, h31n, h12n⟩ hneg
  · refine ⟨d₃, T₃, d₁, T₁, d₂, T₂, Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩),
      hd₃, hd₁, hd₂, hD12, hD23, hD31, ?_, ?_⟩
    · rw [Int.sign_eq_one_of_pos h12p, Int.sign_eq_neg_one_of_neg h31n]; rfl
    · rw [Int.sign_eq_one_of_pos h12p, Int.sign_eq_neg_one_of_neg h23n]; rfl
  · refine ⟨d₂, T₂, d₃, T₃, d₁, T₁, Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩),
      hd₂, hd₃, hd₁, hD31, hD12, hD23, ?_, ?_⟩
    · rw [Int.sign_eq_one_of_pos h31p, Int.sign_eq_neg_one_of_neg h23n]; rfl
    · rw [Int.sign_eq_one_of_pos h31p, Int.sign_eq_neg_one_of_neg h12n]; rfl
  · refine ⟨d₁, T₁, d₂, T₂, d₃, T₃, Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
      hd₁, hd₂, hd₃, hD23, hD31, hD12, ?_, ?_⟩
    · rw [Int.sign_eq_neg_one_of_neg h23n, Int.sign_eq_one_of_pos h12p]
    · rw [Int.sign_eq_neg_one_of_neg h23n, Int.sign_eq_one_of_pos h31p]
  · refine ⟨d₁, T₁, d₂, T₂, d₃, T₃, Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
      hd₁, hd₂, hd₃, hD23, hD31, hD12, ?_, ?_⟩
    · rw [Int.sign_eq_one_of_pos h23p, Int.sign_eq_neg_one_of_neg h12n]; rfl
    · rw [Int.sign_eq_one_of_pos h23p, Int.sign_eq_neg_one_of_neg h31n]; rfl
  · refine ⟨d₂, T₂, d₃, T₃, d₁, T₁, Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩),
      hd₂, hd₃, hd₁, hD31, hD12, hD23, ?_, ?_⟩
    · rw [Int.sign_eq_neg_one_of_neg h31n, Int.sign_eq_one_of_pos h23p]
    · rw [Int.sign_eq_neg_one_of_neg h31n, Int.sign_eq_one_of_pos h12p]
  · refine ⟨d₃, T₃, d₁, T₁, d₂, T₂, Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩),
      hd₃, hd₁, hd₂, hD12, hD23, hD31, ?_, ?_⟩
    · rw [Int.sign_eq_neg_one_of_neg h12n, Int.sign_eq_one_of_pos h31p]
    · rw [Int.sign_eq_neg_one_of_neg h12n, Int.sign_eq_one_of_pos h23p]
  · exact absurd ⟨h23p, h31p, h12p⟩ hpos

/-- Expanded 3-flavor form of `IsAnomalyCancelled`. -/
theorem isAnomalyCancelled_three_iff (d₁ d₂ d₃ T₁ T₂ T₃ p₁ p₂ p₃ q₁ q₂ q₃ : ℤ) :
    IsAnomalyCancelled ![d₁, d₂, d₃] ![T₁, T₂, T₃] ![p₁, p₂, p₃] ![q₁, q₂, q₃] ↔
      (p₁ + q₁) * T₁ + (p₂ + q₂) * T₂ + (p₃ + q₃) * T₃ = 0 ∧
      (p₁ + q₁) * d₁ + (p₂ + q₂) * d₂ + (p₃ + q₃) * d₃ = 0 ∧
      (p₁ ^ 3 + q₁ ^ 3) * d₁ + (p₂ ^ 3 + q₂ ^ 3) * d₂ + (p₃ ^ 3 + q₃ ^ 3) * d₃ = 0 := by
  rw [isAnomalyCancelled_def]
  simp [Fin.sum_univ_three, add_assoc]

/-- Partial degeneracy reduction for `n_f = 3`: if `D₁₂ = 0`, `D₂₃ ≠ 0`, and the two linear
anomaly cancellation equations hold, then the third fermion pair is
vectorlike (`p₃ + q₃ = 0`), reducing the system to `n_f = 2`. -/
theorem threeFlavor_partial_degeneracy (d₁ d₂ d₃ T₁ T₂ T₃ p₁ p₂ p₃ q₁ q₂ q₃ : ℤ)
    (hD12 : dynkinDet d₁ T₁ d₂ T₂ = 0) (hD23 : dynkinDet d₂ T₂ d₃ T₃ ≠ 0)
    (hlinT : (p₁ + q₁) * T₁ + (p₂ + q₂) * T₂ + (p₃ + q₃) * T₃ = 0)
    (hlind : (p₁ + q₁) * d₁ + (p₂ + q₂) * d₂ + (p₃ + q₃) * d₃ = 0) :
    p₃ + q₃ = 0 := by
  have hprod : (p₃ + q₃) * dynkinDet d₂ T₂ d₃ T₃ = 0 := by
    have hid : (p₃ + q₃) * dynkinDet d₂ T₂ d₃ T₃ =
        ((p₁ + q₁) * T₁ + (p₂ + q₂) * T₂ + (p₃ + q₃) * T₃) * d₂ -
        ((p₁ + q₁) * d₁ + (p₂ + q₂) * d₂ + (p₃ + q₃) * d₃) * T₂ +
        (p₁ + q₁) * dynkinDet d₁ T₁ d₂ T₂ := by
      simp only [dynkinDet_apply]
      ring
    rw [hid, hlinT, hlind, hD12]
    ring
  exact (mul_eq_zero.mp hprod).resolve_right hD23

/-- Exact partial degeneracy equivalence for `n_f = 3`: when `D₁₂ = 0` and `D₂₃ ≠ 0`,
`IsAnomalyCancelled` reduces to `q₃ = -p₃` together with two-flavor `IsAnomalyCancelled` on the
remaining two pairs. -/
theorem threeFlavor_partial_degeneracy_iff (d₁ d₂ d₃ T₁ T₂ T₃ p₁ p₂ p₃ q₁ q₂ q₃ : ℤ)
    (hD12 : dynkinDet d₁ T₁ d₂ T₂ = 0) (hD23 : dynkinDet d₂ T₂ d₃ T₃ ≠ 0) :
    IsAnomalyCancelled ![d₁, d₂, d₃] ![T₁, T₂, T₃] ![p₁, p₂, p₃] ![q₁, q₂, q₃] ↔
      q₃ = -p₃ ∧ IsAnomalyCancelled ![d₁, d₂] ![T₁, T₂] ![p₁, p₂] ![q₁, q₂] := by
  rw [isAnomalyCancelled_three_iff, isAnomalyCancelled_def]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hpq3 : p₃ + q₃ = 0 :=
      threeFlavor_partial_degeneracy d₁ d₂ d₃ T₁ T₂ T₃ p₁ p₂ p₃ q₁ q₂ q₃ hD12 hD23 h1 h2
    have hq3 : q₃ = -p₃ := eq_neg_of_add_eq_zero_right hpq3
    refine ⟨hq3, ?_, ?_, ?_⟩
    · linear_combination h1 - T₃ * hpq3
    · linear_combination h2 - d₃ * hpq3
    · have hcub3 : p₃ ^ 3 + q₃ ^ 3 = 0 := by rw [hq3]; ring
      linear_combination h3 - d₃ * hcub3
  · rintro ⟨rfl, h1, h2, h3⟩
    exact ⟨by linear_combination h1, by linear_combination h2, by linear_combination h3⟩

end DynkinDet

/-! ### Nondegenerate `n_f = 3` quadric reduction -/

section ThreeFlavorQuadric

/-- Homogeneous quadratic form `Q(X, Y, Z, W)` on `ℙℚ³`
governing the nondegenerate `n_f = 3` system (`D_{ij} ≠ 0`), where `X = p₁ + q₁`, `W = p₁ - q₁`,
`Y = p₂ - q₂`, `Z = p₃ - q₃`. -/
def threeFlavorQuadricForm (d₁ d₂ d₃ T₁ T₂ T₃ X Y Z W : ℤ) : ℤ :=
  X ^ 2 * (d₁ * dynkinDet d₂ T₂ d₃ T₃ ^ 3 + d₂ * dynkinDet d₃ T₃ d₁ T₁ ^ 3 +
      d₃ * dynkinDet d₁ T₁ d₂ T₂ ^ 3) +
    3 * dynkinDet d₂ T₂ d₃ T₃ ^ 2 *
      (d₁ * dynkinDet d₂ T₂ d₃ T₃ * W ^ 2 + d₂ * dynkinDet d₃ T₃ d₁ T₁ * Y ^ 2 +
        d₃ * dynkinDet d₁ T₁ d₂ T₂ * Z ^ 2)

@[simp, grind =]
theorem threeFlavorQuadricForm_apply (d₁ d₂ d₃ T₁ T₂ T₃ X Y Z W : ℤ) :
    threeFlavorQuadricForm d₁ d₂ d₃ T₁ T₂ T₃ X Y Z W =
      X ^ 2 * (d₁ * dynkinDet d₂ T₂ d₃ T₃ ^ 3 + d₂ * dynkinDet d₃ T₃ d₁ T₁ ^ 3 +
          d₃ * dynkinDet d₁ T₁ d₂ T₂ ^ 3) +
        3 * dynkinDet d₂ T₂ d₃ T₃ ^ 2 *
          (d₁ * dynkinDet d₂ T₂ d₃ T₃ * W ^ 2 + d₂ * dynkinDet d₃ T₃ d₁ T₁ * Y ^ 2 +
            d₃ * dynkinDet d₁ T₁ d₂ T₂ * Z ^ 2) := by
  rw [threeFlavorQuadricForm]

/-- The affine rational base point `(x₀, y₀, z₀) = (0, 1, 1)` (i.e. `[0 : 1 : 1 : 1]`) lies on
the quadric `Q = 0` by the cyclic identity `\label{eq:cyc}`. -/
theorem threeFlavorQuadricForm_basePoint (d₁ d₂ d₃ T₁ T₂ T₃ : ℤ) :
    threeFlavorQuadricForm d₁ d₂ d₃ T₁ T₂ T₃ 0 1 1 1 = 0 := by
  have hcyc := dynkinDet_cyclic d₁ d₂ d₃ T₁ T₂ T₃
  rw [threeFlavorQuadricForm_apply]
  calc
    _ = 3 * dynkinDet d₂ T₂ d₃ T₃ ^ 2 *
          (d₁ * dynkinDet d₂ T₂ d₃ T₃ + d₂ * dynkinDet d₃ T₃ d₁ T₁ +
            d₃ * dynkinDet d₁ T₁ d₂ T₂) := by ring
    _ = 0 := by rw [hcyc, mul_zero]

private lemma cubic_sum_quadric_identity (d₁ d₂ d₃ T₁ T₂ T₃ p₁ p₂ p₃ q₁ q₂ q₃ : ℤ)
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

/-- Exact equivalence between the 3-flavor anomaly cancellation system `IsAnomalyCancelled` and
the linear elimination equations `\label{eq:slin}` together with `threeFlavorQuadricForm = 0` when
`D₂₃ ≠ 0` and `X = p₁ + q₁ ≠ 0`. -/
theorem threeFlavor_quadric_reduction (d₁ d₂ d₃ T₁ T₂ T₃ p₁ p₂ p₃ q₁ q₂ q₃ : ℤ)
    (hD23 : dynkinDet d₂ T₂ d₃ T₃ ≠ 0) (hX : p₁ + q₁ ≠ 0) :
    IsAnomalyCancelled ![d₁, d₂, d₃] ![T₁, T₂, T₃] ![p₁, p₂, p₃] ![q₁, q₂, q₃] ↔
      (p₂ + q₂) * dynkinDet d₂ T₂ d₃ T₃ = dynkinDet d₃ T₃ d₁ T₁ * (p₁ + q₁) ∧
      (p₃ + q₃) * dynkinDet d₂ T₂ d₃ T₃ = dynkinDet d₁ T₁ d₂ T₂ * (p₁ + q₁) ∧
      threeFlavorQuadricForm d₁ d₂ d₃ T₁ T₂ T₃
        (p₁ + q₁) (p₂ - q₂) (p₃ - q₃) (p₁ - q₁) = 0 := by
  rw [isAnomalyCancelled_three_iff]
  constructor
  · rintro ⟨hlinT, hlind, hcub⟩
    have h2 : (p₂ + q₂) * dynkinDet d₂ T₂ d₃ T₃ = dynkinDet d₃ T₃ d₁ T₁ * (p₁ + q₁) := by
      have hid : (p₂ + q₂) * dynkinDet d₂ T₂ d₃ T₃ - dynkinDet d₃ T₃ d₁ T₁ * (p₁ + q₁) =
          ((p₁ + q₁) * d₁ + (p₂ + q₂) * d₂ + (p₃ + q₃) * d₃) * T₃ -
          ((p₁ + q₁) * T₁ + (p₂ + q₂) * T₂ + (p₃ + q₃) * T₃) * d₃ := by
        simp only [dynkinDet_apply]; ring
      rw [hlind, hlinT] at hid
      linarith
    have h3 : (p₃ + q₃) * dynkinDet d₂ T₂ d₃ T₃ = dynkinDet d₁ T₁ d₂ T₂ * (p₁ + q₁) := by
      have hid : (p₃ + q₃) * dynkinDet d₂ T₂ d₃ T₃ - dynkinDet d₁ T₁ d₂ T₂ * (p₁ + q₁) =
          ((p₁ + q₁) * T₁ + (p₂ + q₂) * T₂ + (p₃ + q₃) * T₃) * d₂ -
          ((p₁ + q₁) * d₁ + (p₂ + q₂) * d₂ + (p₃ + q₃) * d₃) * T₂ := by
        simp only [dynkinDet_apply]; ring
      rw [hlinT, hlind] at hid
      linarith
    refine ⟨h2, h3, ?_⟩
    have hmul := cubic_sum_quadric_identity d₁ d₂ d₃ T₁ T₂ T₃ p₁ p₂ p₃ q₁ q₂ q₃ h2 h3
    rw [hcub, mul_zero] at hmul
    exact (mul_eq_zero.mp hmul.symm).resolve_left hX
  · rintro ⟨h2, h3, hQ⟩
    have hlinT : (p₁ + q₁) * T₁ + (p₂ + q₂) * T₂ + (p₃ + q₃) * T₃ = 0 := by
      have hmul : ((p₁ + q₁) * T₁ + (p₂ + q₂) * T₂ + (p₃ + q₃) * T₃) *
          dynkinDet d₂ T₂ d₃ T₃ = 0 := by
        calc
          _ = (p₁ + q₁) * T₁ * dynkinDet d₂ T₂ d₃ T₃ +
                ((p₂ + q₂) * dynkinDet d₂ T₂ d₃ T₃) * T₂ +
                ((p₃ + q₃) * dynkinDet d₂ T₂ d₃ T₃) * T₃ := by ring
          _ = (p₁ + q₁) * (T₁ * dynkinDet d₂ T₂ d₃ T₃ + T₂ * dynkinDet d₃ T₃ d₁ T₁ +
                T₃ * dynkinDet d₁ T₁ d₂ T₂) := by rw [h2, h3]; ring
          _ = 0 := by rw [dynkinDet_cyclic_T, mul_zero]
      exact (mul_eq_zero.mp hmul).resolve_right hD23
    have hlind : (p₁ + q₁) * d₁ + (p₂ + q₂) * d₂ + (p₃ + q₃) * d₃ = 0 := by
      have hmul : ((p₁ + q₁) * d₁ + (p₂ + q₂) * d₂ + (p₃ + q₃) * d₃) *
          dynkinDet d₂ T₂ d₃ T₃ = 0 := by
        calc
          _ = (p₁ + q₁) * d₁ * dynkinDet d₂ T₂ d₃ T₃ +
                ((p₂ + q₂) * dynkinDet d₂ T₂ d₃ T₃) * d₂ +
                ((p₃ + q₃) * dynkinDet d₂ T₂ d₃ T₃) * d₃ := by ring
          _ = (p₁ + q₁) * (d₁ * dynkinDet d₂ T₂ d₃ T₃ + d₂ * dynkinDet d₃ T₃ d₁ T₁ +
                d₃ * dynkinDet d₁ T₁ d₂ T₂) := by rw [h2, h3]; ring
          _ = 0 := by rw [dynkinDet_cyclic, mul_zero]
      exact (mul_eq_zero.mp hmul).resolve_right hD23
    have hcub : (p₁ ^ 3 + q₁ ^ 3) * d₁ + (p₂ ^ 3 + q₂ ^ 3) * d₂ +
        (p₃ ^ 3 + q₃ ^ 3) * d₃ = 0 := by
      have hmul := cubic_sum_quadric_identity d₁ d₂ d₃ T₁ T₂ T₃ p₁ p₂ p₃ q₁ q₂ q₃ h2 h3
      rw [hQ, mul_zero] at hmul
      exact (mul_eq_zero.mp hmul).resolve_left
        (mul_ne_zero (by norm_num) (pow_ne_zero 3 hD23))
    exact ⟨hlinT, hlind, hcub⟩

end ThreeFlavorQuadric

/-! ### Nondegenerate `n_f = 3` secant parametrization -/

section ThreeFlavorNondegenParam

/-- Raw integer charge `\tilde{p}_1` in the nondegenerate `n_f = 3` affine parametrization. -/
def threeFlavorNondegenRawP₁ (d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m : ℤ) : ℤ :=
  m ^ 2 * (d₁ * dynkinDet d₂ T₂ d₃ T₃ ^ 3 + d₂ * dynkinDet d₃ T₃ d₁ T₁ ^ 3 +
      d₃ * dynkinDet d₁ T₁ d₂ T₂ ^ 3) -
    6 * m * dynkinDet d₂ T₂ d₃ T₃ ^ 2 *
      (k * d₂ * dynkinDet d₃ T₃ d₁ T₁ + ℓ * d₃ * dynkinDet d₁ T₁ d₂ T₂) +
    dynkinDet d₂ T₂ d₃ T₃ ^ 2 *
      (3 * ℓ ^ 2 * d₃ * dynkinDet d₁ T₁ d₂ T₂ + 3 * k ^ 2 * d₂ * dynkinDet d₃ T₃ d₁ T₁)

/-- Raw integer charge `\tilde{q}_1` in the nondegenerate `n_f = 3` affine parametrization. -/
def threeFlavorNondegenRawQ₁ (d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m : ℤ) : ℤ :=
  -m ^ 2 * (d₁ * dynkinDet d₂ T₂ d₃ T₃ ^ 3 + d₂ * dynkinDet d₃ T₃ d₁ T₁ ^ 3 +
      d₃ * dynkinDet d₁ T₁ d₂ T₂ ^ 3) -
    6 * m * dynkinDet d₂ T₂ d₃ T₃ ^ 2 *
      (k * d₂ * dynkinDet d₃ T₃ d₁ T₁ + ℓ * d₃ * dynkinDet d₁ T₁ d₂ T₂) -
    dynkinDet d₂ T₂ d₃ T₃ ^ 2 *
      (3 * ℓ ^ 2 * d₃ * dynkinDet d₁ T₁ d₂ T₂ + 3 * k ^ 2 * d₂ * dynkinDet d₃ T₃ d₁ T₁)

/-- Raw integer charge `\tilde{p}_2` in the nondegenerate `n_f = 3` affine parametrization. -/
def threeFlavorNondegenRawP₂ (d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m : ℤ) : ℤ :=
  m ^ 2 * (d₁ * dynkinDet d₂ T₂ d₃ T₃ ^ 3 + d₂ * dynkinDet d₃ T₃ d₁ T₁ ^ 3 +
      d₃ * dynkinDet d₁ T₁ d₂ T₂ ^ 3) -
    6 * m * dynkinDet d₃ T₃ d₁ T₁ * dynkinDet d₂ T₂ d₃ T₃ *
      (k * d₂ * dynkinDet d₃ T₃ d₁ T₁ + ℓ * d₃ * dynkinDet d₁ T₁ d₂ T₂) -
    6 * k * dynkinDet d₂ T₂ d₃ T₃ ^ 2 *
      (k * d₂ * dynkinDet d₃ T₃ d₁ T₁ + ℓ * d₃ * dynkinDet d₁ T₁ d₂ T₂) +
    dynkinDet d₂ T₂ d₃ T₃ ^ 2 *
      (3 * ℓ ^ 2 * d₃ * dynkinDet d₁ T₁ d₂ T₂ + 3 * k ^ 2 * d₂ * dynkinDet d₃ T₃ d₁ T₁)

/-- Raw integer charge `\tilde{q}_2` in the nondegenerate `n_f = 3` affine parametrization. -/
def threeFlavorNondegenRawQ₂ (d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m : ℤ) : ℤ :=
  -m ^ 2 * (d₁ * dynkinDet d₂ T₂ d₃ T₃ ^ 3 + d₂ * dynkinDet d₃ T₃ d₁ T₁ ^ 3 +
      d₃ * dynkinDet d₁ T₁ d₂ T₂ ^ 3) -
    6 * m * dynkinDet d₃ T₃ d₁ T₁ * dynkinDet d₂ T₂ d₃ T₃ *
      (k * d₂ * dynkinDet d₃ T₃ d₁ T₁ + ℓ * d₃ * dynkinDet d₁ T₁ d₂ T₂) +
    6 * k * dynkinDet d₂ T₂ d₃ T₃ ^ 2 *
      (k * d₂ * dynkinDet d₃ T₃ d₁ T₁ + ℓ * d₃ * dynkinDet d₁ T₁ d₂ T₂) -
    dynkinDet d₂ T₂ d₃ T₃ ^ 2 *
      (3 * ℓ ^ 2 * d₃ * dynkinDet d₁ T₁ d₂ T₂ + 3 * k ^ 2 * d₂ * dynkinDet d₃ T₃ d₁ T₁)

/-- Raw integer charge `\tilde{p}_3` in the nondegenerate `n_f = 3` affine parametrization. -/
def threeFlavorNondegenRawP₃ (d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m : ℤ) : ℤ :=
  m ^ 2 * (d₁ * dynkinDet d₂ T₂ d₃ T₃ ^ 3 + d₂ * dynkinDet d₃ T₃ d₁ T₁ ^ 3 +
      d₃ * dynkinDet d₁ T₁ d₂ T₂ ^ 3) -
    6 * m * dynkinDet d₁ T₁ d₂ T₂ * dynkinDet d₂ T₂ d₃ T₃ *
      (k * d₂ * dynkinDet d₃ T₃ d₁ T₁ + ℓ * d₃ * dynkinDet d₁ T₁ d₂ T₂) -
    6 * ℓ * dynkinDet d₂ T₂ d₃ T₃ ^ 2 *
      (k * d₂ * dynkinDet d₃ T₃ d₁ T₁ + ℓ * d₃ * dynkinDet d₁ T₁ d₂ T₂) +
    dynkinDet d₂ T₂ d₃ T₃ ^ 2 *
      (3 * ℓ ^ 2 * d₃ * dynkinDet d₁ T₁ d₂ T₂ + 3 * k ^ 2 * d₂ * dynkinDet d₃ T₃ d₁ T₁)

/-- Raw integer charge `\tilde{q}_3` in the nondegenerate `n_f = 3` affine parametrization. -/
def threeFlavorNondegenRawQ₃ (d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m : ℤ) : ℤ :=
  -m ^ 2 * (d₁ * dynkinDet d₂ T₂ d₃ T₃ ^ 3 + d₂ * dynkinDet d₃ T₃ d₁ T₁ ^ 3 +
      d₃ * dynkinDet d₁ T₁ d₂ T₂ ^ 3) -
    6 * m * dynkinDet d₁ T₁ d₂ T₂ * dynkinDet d₂ T₂ d₃ T₃ *
      (k * d₂ * dynkinDet d₃ T₃ d₁ T₁ + ℓ * d₃ * dynkinDet d₁ T₁ d₂ T₂) +
    6 * ℓ * dynkinDet d₂ T₂ d₃ T₃ ^ 2 *
      (k * d₂ * dynkinDet d₃ T₃ d₁ T₁ + ℓ * d₃ * dynkinDet d₁ T₁ d₂ T₂) -
    dynkinDet d₂ T₂ d₃ T₃ ^ 2 *
      (3 * ℓ ^ 2 * d₃ * dynkinDet d₁ T₁ d₂ T₂ + 3 * k ^ 2 * d₂ * dynkinDet d₃ T₃ d₁ T₁)

@[simp, grind =]
theorem threeFlavorNondegenRawP₁_apply (d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m : ℤ) :
    threeFlavorNondegenRawP₁ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m =
      m ^ 2 * (d₁ * dynkinDet d₂ T₂ d₃ T₃ ^ 3 + d₂ * dynkinDet d₃ T₃ d₁ T₁ ^ 3 +
          d₃ * dynkinDet d₁ T₁ d₂ T₂ ^ 3) -
        6 * m * dynkinDet d₂ T₂ d₃ T₃ ^ 2 *
          (k * d₂ * dynkinDet d₃ T₃ d₁ T₁ + ℓ * d₃ * dynkinDet d₁ T₁ d₂ T₂) +
        dynkinDet d₂ T₂ d₃ T₃ ^ 2 *
          (3 * ℓ ^ 2 * d₃ * dynkinDet d₁ T₁ d₂ T₂ + 3 * k ^ 2 * d₂ * dynkinDet d₃ T₃ d₁ T₁) := by
  rw [threeFlavorNondegenRawP₁]

@[simp, grind =]
theorem threeFlavorNondegenRawQ₁_apply (d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m : ℤ) :
    threeFlavorNondegenRawQ₁ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m =
      -m ^ 2 * (d₁ * dynkinDet d₂ T₂ d₃ T₃ ^ 3 + d₂ * dynkinDet d₃ T₃ d₁ T₁ ^ 3 +
          d₃ * dynkinDet d₁ T₁ d₂ T₂ ^ 3) -
        6 * m * dynkinDet d₂ T₂ d₃ T₃ ^ 2 *
          (k * d₂ * dynkinDet d₃ T₃ d₁ T₁ + ℓ * d₃ * dynkinDet d₁ T₁ d₂ T₂) -
        dynkinDet d₂ T₂ d₃ T₃ ^ 2 *
          (3 * ℓ ^ 2 * d₃ * dynkinDet d₁ T₁ d₂ T₂ + 3 * k ^ 2 * d₂ * dynkinDet d₃ T₃ d₁ T₁) := by
  rw [threeFlavorNondegenRawQ₁]

@[simp, grind =]
theorem threeFlavorNondegenRawP₂_apply (d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m : ℤ) :
    threeFlavorNondegenRawP₂ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m =
      m ^ 2 * (d₁ * dynkinDet d₂ T₂ d₃ T₃ ^ 3 + d₂ * dynkinDet d₃ T₃ d₁ T₁ ^ 3 +
          d₃ * dynkinDet d₁ T₁ d₂ T₂ ^ 3) -
        6 * m * dynkinDet d₃ T₃ d₁ T₁ * dynkinDet d₂ T₂ d₃ T₃ *
          (k * d₂ * dynkinDet d₃ T₃ d₁ T₁ + ℓ * d₃ * dynkinDet d₁ T₁ d₂ T₂) -
        6 * k * dynkinDet d₂ T₂ d₃ T₃ ^ 2 *
          (k * d₂ * dynkinDet d₃ T₃ d₁ T₁ + ℓ * d₃ * dynkinDet d₁ T₁ d₂ T₂) +
        dynkinDet d₂ T₂ d₃ T₃ ^ 2 *
          (3 * ℓ ^ 2 * d₃ * dynkinDet d₁ T₁ d₂ T₂ + 3 * k ^ 2 * d₂ * dynkinDet d₃ T₃ d₁ T₁) := by
  rw [threeFlavorNondegenRawP₂]

@[simp, grind =]
theorem threeFlavorNondegenRawQ₂_apply (d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m : ℤ) :
    threeFlavorNondegenRawQ₂ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m =
      -m ^ 2 * (d₁ * dynkinDet d₂ T₂ d₃ T₃ ^ 3 + d₂ * dynkinDet d₃ T₃ d₁ T₁ ^ 3 +
          d₃ * dynkinDet d₁ T₁ d₂ T₂ ^ 3) -
        6 * m * dynkinDet d₃ T₃ d₁ T₁ * dynkinDet d₂ T₂ d₃ T₃ *
          (k * d₂ * dynkinDet d₃ T₃ d₁ T₁ + ℓ * d₃ * dynkinDet d₁ T₁ d₂ T₂) +
        6 * k * dynkinDet d₂ T₂ d₃ T₃ ^ 2 *
          (k * d₂ * dynkinDet d₃ T₃ d₁ T₁ + ℓ * d₃ * dynkinDet d₁ T₁ d₂ T₂) -
        dynkinDet d₂ T₂ d₃ T₃ ^ 2 *
          (3 * ℓ ^ 2 * d₃ * dynkinDet d₁ T₁ d₂ T₂ + 3 * k ^ 2 * d₂ * dynkinDet d₃ T₃ d₁ T₁) := by
  rw [threeFlavorNondegenRawQ₂]

@[simp, grind =]
theorem threeFlavorNondegenRawP₃_apply (d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m : ℤ) :
    threeFlavorNondegenRawP₃ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m =
      m ^ 2 * (d₁ * dynkinDet d₂ T₂ d₃ T₃ ^ 3 + d₂ * dynkinDet d₃ T₃ d₁ T₁ ^ 3 +
          d₃ * dynkinDet d₁ T₁ d₂ T₂ ^ 3) -
        6 * m * dynkinDet d₁ T₁ d₂ T₂ * dynkinDet d₂ T₂ d₃ T₃ *
          (k * d₂ * dynkinDet d₃ T₃ d₁ T₁ + ℓ * d₃ * dynkinDet d₁ T₁ d₂ T₂) -
        6 * ℓ * dynkinDet d₂ T₂ d₃ T₃ ^ 2 *
          (k * d₂ * dynkinDet d₃ T₃ d₁ T₁ + ℓ * d₃ * dynkinDet d₁ T₁ d₂ T₂) +
        dynkinDet d₂ T₂ d₃ T₃ ^ 2 *
          (3 * ℓ ^ 2 * d₃ * dynkinDet d₁ T₁ d₂ T₂ + 3 * k ^ 2 * d₂ * dynkinDet d₃ T₃ d₁ T₁) := by
  rw [threeFlavorNondegenRawP₃]

@[simp, grind =]
theorem threeFlavorNondegenRawQ₃_apply (d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m : ℤ) :
    threeFlavorNondegenRawQ₃ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m =
      -m ^ 2 * (d₁ * dynkinDet d₂ T₂ d₃ T₃ ^ 3 + d₂ * dynkinDet d₃ T₃ d₁ T₁ ^ 3 +
          d₃ * dynkinDet d₁ T₁ d₂ T₂ ^ 3) -
        6 * m * dynkinDet d₁ T₁ d₂ T₂ * dynkinDet d₂ T₂ d₃ T₃ *
          (k * d₂ * dynkinDet d₃ T₃ d₁ T₁ + ℓ * d₃ * dynkinDet d₁ T₁ d₂ T₂) +
        6 * ℓ * dynkinDet d₂ T₂ d₃ T₃ ^ 2 *
          (k * d₂ * dynkinDet d₃ T₃ d₁ T₁ + ℓ * d₃ * dynkinDet d₁ T₁ d₂ T₂) -
        dynkinDet d₂ T₂ d₃ T₃ ^ 2 *
          (3 * ℓ ^ 2 * d₃ * dynkinDet d₁ T₁ d₂ T₂ + 3 * k ^ 2 * d₂ * dynkinDet d₃ T₃ d₁ T₁) := by
  rw [threeFlavorNondegenRawQ₃]

/-- Normalization constant `μ₃ = gcd(\tilde{p}_1, \tilde{p}_2, \tilde{p}_3, \tilde{q}_1,
\tilde{q}_2, \tilde{q}_3)`. -/
def threeFlavorNondegenMu₃ (d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m : ℤ) : ℤ :=
  ((Nat.gcd (threeFlavorNondegenRawP₁ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m).natAbs
      (Nat.gcd (threeFlavorNondegenRawP₂ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m).natAbs
        (Nat.gcd (threeFlavorNondegenRawP₃ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m).natAbs
          (Nat.gcd (threeFlavorNondegenRawQ₁ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m).natAbs
            (Nat.gcd (threeFlavorNondegenRawQ₂ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m).natAbs
              (threeFlavorNondegenRawQ₃ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m).natAbs)))) : ℕ) : ℤ)

@[simp, grind =]
theorem threeFlavorNondegenMu₃_apply (d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m : ℤ) :
    threeFlavorNondegenMu₃ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m =
      ((Nat.gcd (threeFlavorNondegenRawP₁ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m).natAbs
          (Nat.gcd (threeFlavorNondegenRawP₂ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m).natAbs
            (Nat.gcd (threeFlavorNondegenRawP₃ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m).natAbs
              (Nat.gcd (threeFlavorNondegenRawQ₁ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m).natAbs
                (Nat.gcd (threeFlavorNondegenRawQ₂ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m).natAbs
                  (threeFlavorNondegenRawQ₃ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m).natAbs)))) : ℕ) : ℤ) := by
  rw [threeFlavorNondegenMu₃]

private lemma threeFlavorNondegenMu₃_dvd_raw (d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m : ℤ) :
    let μ := threeFlavorNondegenMu₃ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m
    μ ∣ threeFlavorNondegenRawP₁ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m ∧
    μ ∣ threeFlavorNondegenRawP₂ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m ∧
    μ ∣ threeFlavorNondegenRawP₃ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m ∧
    μ ∣ threeFlavorNondegenRawQ₁ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m ∧
    μ ∣ threeFlavorNondegenRawQ₂ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m ∧
    μ ∣ threeFlavorNondegenRawQ₃ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m := by
  intro μ
  dsimp only [μ]; rw [threeFlavorNondegenMu₃_apply]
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

/-- Normalized integer charge `p₁ = (n / μ₃) \tilde{p}_1`. -/
def threeFlavorNondegenSolP₁ (d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m n : ℤ) : ℤ :=
  n * (threeFlavorNondegenRawP₁ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m /
    threeFlavorNondegenMu₃ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m)

/-- Normalized integer charge `q₁ = (n / μ₃) \tilde{q}_1`. -/
def threeFlavorNondegenSolQ₁ (d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m n : ℤ) : ℤ :=
  n * (threeFlavorNondegenRawQ₁ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m /
    threeFlavorNondegenMu₃ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m)

/-- Normalized integer charge `p₂ = (n / μ₃) \tilde{p}_2`. -/
def threeFlavorNondegenSolP₂ (d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m n : ℤ) : ℤ :=
  n * (threeFlavorNondegenRawP₂ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m /
    threeFlavorNondegenMu₃ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m)

/-- Normalized integer charge `q₂ = (n / μ₃) \tilde{q}_2`. -/
def threeFlavorNondegenSolQ₂ (d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m n : ℤ) : ℤ :=
  n * (threeFlavorNondegenRawQ₂ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m /
    threeFlavorNondegenMu₃ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m)

/-- Normalized integer charge `p₃ = (n / μ₃) \tilde{p}_3`. -/
def threeFlavorNondegenSolP₃ (d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m n : ℤ) : ℤ :=
  n * (threeFlavorNondegenRawP₃ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m /
    threeFlavorNondegenMu₃ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m)

/-- Normalized integer charge `q₃ = (n / μ₃) \tilde{q}_3`. -/
def threeFlavorNondegenSolQ₃ (d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m n : ℤ) : ℤ :=
  n * (threeFlavorNondegenRawQ₃ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m /
    threeFlavorNondegenMu₃ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m)

@[simp, grind =]
theorem threeFlavorNondegenSolP₁_apply (d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m n : ℤ) :
    threeFlavorNondegenSolP₁ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m n =
      n * (threeFlavorNondegenRawP₁ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m /
        threeFlavorNondegenMu₃ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m) := by
  rw [threeFlavorNondegenSolP₁]

@[simp, grind =]
theorem threeFlavorNondegenSolQ₁_apply (d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m n : ℤ) :
    threeFlavorNondegenSolQ₁ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m n =
      n * (threeFlavorNondegenRawQ₁ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m /
        threeFlavorNondegenMu₃ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m) := by
  rw [threeFlavorNondegenSolQ₁]

@[simp, grind =]
theorem threeFlavorNondegenSolP₂_apply (d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m n : ℤ) :
    threeFlavorNondegenSolP₂ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m n =
      n * (threeFlavorNondegenRawP₂ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m /
        threeFlavorNondegenMu₃ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m) := by
  rw [threeFlavorNondegenSolP₂]

@[simp, grind =]
theorem threeFlavorNondegenSolQ₂_apply (d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m n : ℤ) :
    threeFlavorNondegenSolQ₂ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m n =
      n * (threeFlavorNondegenRawQ₂ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m /
        threeFlavorNondegenMu₃ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m) := by
  rw [threeFlavorNondegenSolQ₂]

@[simp, grind =]
theorem threeFlavorNondegenSolP₃_apply (d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m n : ℤ) :
    threeFlavorNondegenSolP₃ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m n =
      n * (threeFlavorNondegenRawP₃ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m /
        threeFlavorNondegenMu₃ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m) := by
  rw [threeFlavorNondegenSolP₃]

@[simp, grind =]
theorem threeFlavorNondegenSolQ₃_apply (d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m n : ℤ) :
    threeFlavorNondegenSolQ₃ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m n =
      n * (threeFlavorNondegenRawQ₃ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m /
        threeFlavorNondegenMu₃ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m) := by
  rw [threeFlavorNondegenSolQ₃]

private lemma threeFlavorQuadricForm_raw_eq_zero (d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m : ℤ) :
    threeFlavorQuadricForm d₁ d₂ d₃ T₁ T₂ T₃
      (threeFlavorNondegenRawP₁ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m +
        threeFlavorNondegenRawQ₁ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m)
      (threeFlavorNondegenRawP₂ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m -
        threeFlavorNondegenRawQ₂ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m)
      (threeFlavorNondegenRawP₃ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m -
        threeFlavorNondegenRawQ₃ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m)
      (threeFlavorNondegenRawP₁ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m -
        threeFlavorNondegenRawQ₁ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m) = 0 := by
  calc
    _ = 3 * dynkinDet d₂ T₂ d₃ T₃ ^ 2 *
          (threeFlavorNondegenRawP₁ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m -
            threeFlavorNondegenRawQ₁ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m) ^ 2 *
          (d₁ * dynkinDet d₂ T₂ d₃ T₃ + d₂ * dynkinDet d₃ T₃ d₁ T₁ +
            d₃ * dynkinDet d₁ T₁ d₂ T₂) := by
      simp only [threeFlavorQuadricForm_apply, threeFlavorNondegenRawP₁_apply,
        threeFlavorNondegenRawP₂_apply, threeFlavorNondegenRawP₃_apply,
        threeFlavorNondegenRawQ₁_apply, threeFlavorNondegenRawQ₂_apply,
        threeFlavorNondegenRawQ₃_apply]
      ring
    _ = 0 := by rw [dynkinDet_cyclic, mul_zero]

/-- Soundness of the raw integer parametrization (`\tilde{p}_i, \tilde{q}_i`): for all
`k, ℓ, m ∈ ℤ`, the raw charges satisfy `IsAnomalyCancelled`. -/
theorem isAnomalyCancelled_threeFlavorNondegenRaw (d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m : ℤ) :
    IsAnomalyCancelled ![d₁, d₂, d₃] ![T₁, T₂, T₃]
      ![threeFlavorNondegenRawP₁ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m,
        threeFlavorNondegenRawP₂ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m,
        threeFlavorNondegenRawP₃ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m]
      ![threeFlavorNondegenRawQ₁ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m,
        threeFlavorNondegenRawQ₂ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m,
        threeFlavorNondegenRawQ₃ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m] := by
  rw [isAnomalyCancelled_three_iff]
  have hlinT : (threeFlavorNondegenRawP₁ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m +
        threeFlavorNondegenRawQ₁ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m) * T₁ +
      (threeFlavorNondegenRawP₂ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m +
        threeFlavorNondegenRawQ₂ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m) * T₂ +
      (threeFlavorNondegenRawP₃ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m +
        threeFlavorNondegenRawQ₃ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m) * T₃ = 0 := by
    calc
      _ = -12 * m * dynkinDet d₂ T₂ d₃ T₃ *
            (k * d₂ * dynkinDet d₃ T₃ d₁ T₁ + ℓ * d₃ * dynkinDet d₁ T₁ d₂ T₂) *
            (T₁ * dynkinDet d₂ T₂ d₃ T₃ + T₂ * dynkinDet d₃ T₃ d₁ T₁ +
              T₃ * dynkinDet d₁ T₁ d₂ T₂) := by
        simp only [threeFlavorNondegenRawP₁_apply, threeFlavorNondegenRawP₂_apply,
          threeFlavorNondegenRawP₃_apply, threeFlavorNondegenRawQ₁_apply,
          threeFlavorNondegenRawQ₂_apply, threeFlavorNondegenRawQ₃_apply]
        ring
      _ = 0 := by rw [dynkinDet_cyclic_T, mul_zero]
  have hlind : (threeFlavorNondegenRawP₁ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m +
        threeFlavorNondegenRawQ₁ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m) * d₁ +
      (threeFlavorNondegenRawP₂ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m +
        threeFlavorNondegenRawQ₂ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m) * d₂ +
      (threeFlavorNondegenRawP₃ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m +
        threeFlavorNondegenRawQ₃ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m) * d₃ = 0 := by
    calc
      _ = -12 * m * dynkinDet d₂ T₂ d₃ T₃ *
            (k * d₂ * dynkinDet d₃ T₃ d₁ T₁ + ℓ * d₃ * dynkinDet d₁ T₁ d₂ T₂) *
            (d₁ * dynkinDet d₂ T₂ d₃ T₃ + d₂ * dynkinDet d₃ T₃ d₁ T₁ +
              d₃ * dynkinDet d₁ T₁ d₂ T₂) := by
        simp only [threeFlavorNondegenRawP₁_apply, threeFlavorNondegenRawP₂_apply,
          threeFlavorNondegenRawP₃_apply, threeFlavorNondegenRawQ₁_apply,
          threeFlavorNondegenRawQ₂_apply, threeFlavorNondegenRawQ₃_apply]
        ring
      _ = 0 := by rw [dynkinDet_cyclic, mul_zero]
  refine ⟨hlinT, hlind, ?_⟩
  by_cases hD23 : dynkinDet d₂ T₂ d₃ T₃ = 0
  · simp only [threeFlavorNondegenRawP₁_apply, threeFlavorNondegenRawP₂_apply,
      threeFlavorNondegenRawP₃_apply, threeFlavorNondegenRawQ₁_apply,
      threeFlavorNondegenRawQ₂_apply, threeFlavorNondegenRawQ₃_apply, hD23]
    ring
  · have h2 : (threeFlavorNondegenRawP₂ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m +
        threeFlavorNondegenRawQ₂ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m) * dynkinDet d₂ T₂ d₃ T₃ =
        dynkinDet d₃ T₃ d₁ T₁ * (threeFlavorNondegenRawP₁ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m +
          threeFlavorNondegenRawQ₁ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m) := by
      simp only [threeFlavorNondegenRawP₁_apply, threeFlavorNondegenRawP₂_apply,
        threeFlavorNondegenRawQ₁_apply, threeFlavorNondegenRawQ₂_apply]
      ring
    have h3 : (threeFlavorNondegenRawP₃ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m +
        threeFlavorNondegenRawQ₃ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m) * dynkinDet d₂ T₂ d₃ T₃ =
        dynkinDet d₁ T₁ d₂ T₂ * (threeFlavorNondegenRawP₁ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m +
          threeFlavorNondegenRawQ₁ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m) := by
      simp only [threeFlavorNondegenRawP₁_apply, threeFlavorNondegenRawP₃_apply,
        threeFlavorNondegenRawQ₁_apply, threeFlavorNondegenRawQ₃_apply]
      ring
    have hmul := cubic_sum_quadric_identity d₁ d₂ d₃ T₁ T₂ T₃
      (threeFlavorNondegenRawP₁ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m)
      (threeFlavorNondegenRawP₂ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m)
      (threeFlavorNondegenRawP₃ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m)
      (threeFlavorNondegenRawQ₁ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m)
      (threeFlavorNondegenRawQ₂ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m)
      (threeFlavorNondegenRawQ₃ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m) h2 h3
    rw [threeFlavorQuadricForm_raw_eq_zero, mul_zero] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left
      (mul_ne_zero (by norm_num) (pow_ne_zero 3 hD23))

/-- Soundness of the gcd-normalized integer parametrization (`p_i, q_i`): for all
`k, ℓ, m, n ∈ ℤ`, the normalized charges satisfy `IsAnomalyCancelled`. -/
theorem isAnomalyCancelled_threeFlavorNondegenSol (d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m n : ℤ) :
    IsAnomalyCancelled ![d₁, d₂, d₃] ![T₁, T₂, T₃]
      ![threeFlavorNondegenSolP₁ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m n,
        threeFlavorNondegenSolP₂ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m n,
        threeFlavorNondegenSolP₃ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m n]
      ![threeFlavorNondegenSolQ₁ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m n,
        threeFlavorNondegenSolQ₂ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m n,
        threeFlavorNondegenSolQ₃ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m n] := by
  have hraw := isAnomalyCancelled_threeFlavorNondegenRaw d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m
  set μ := threeFlavorNondegenMu₃ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m
  by_cases hμ : μ = 0
  · apply isAnomalyCancelled_of_vectorlike
    intro i; fin_cases i
    · change threeFlavorNondegenSolP₁ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m n +
          threeFlavorNondegenSolQ₁ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m n = 0
      rw [threeFlavorNondegenSolP₁_apply, threeFlavorNondegenSolQ₁_apply]
      change n * (_ / μ) + n * (_ / μ) = 0
      rw [hμ, Int.ediv_zero, Int.ediv_zero, mul_zero, add_zero]
    · change threeFlavorNondegenSolP₂ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m n +
          threeFlavorNondegenSolQ₂ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m n = 0
      rw [threeFlavorNondegenSolP₂_apply, threeFlavorNondegenSolQ₂_apply]
      change n * (_ / μ) + n * (_ / μ) = 0
      rw [hμ, Int.ediv_zero, Int.ediv_zero, mul_zero, add_zero]
    · change threeFlavorNondegenSolP₃ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m n +
          threeFlavorNondegenSolQ₃ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m n = 0
      rw [threeFlavorNondegenSolP₃_apply, threeFlavorNondegenSolQ₃_apply]
      change n * (_ / μ) + n * (_ / μ) = 0
      rw [hμ, Int.ediv_zero, Int.ediv_zero, mul_zero, add_zero]
  · obtain ⟨dP1, dP2, dP3, dQ1, dQ2, dQ3⟩ :=
      threeFlavorNondegenMu₃_dvd_raw d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m
    have hprim := isAnomalyCancelled_ediv hraw hμ
      (fun i ↦ by fin_cases i <;> [exact dP1; exact dP2; exact dP3])
      (fun i ↦ by fin_cases i <;> [exact dQ1; exact dQ2; exact dQ3])
    have hsmul := isAnomalyCancelled_smul hprim n
    have heqP : (fun i : Fin 3 ↦
        n * (![threeFlavorNondegenRawP₁ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m,
          threeFlavorNondegenRawP₂ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m,
          threeFlavorNondegenRawP₃ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m] i / μ)) =
        ![threeFlavorNondegenSolP₁ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m n,
          threeFlavorNondegenSolP₂ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m n,
          threeFlavorNondegenSolP₃ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m n] := by
      ext i; fin_cases i <;> rfl
    have heqQ : (fun i : Fin 3 ↦
        n * (![threeFlavorNondegenRawQ₁ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m,
          threeFlavorNondegenRawQ₂ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m,
          threeFlavorNondegenRawQ₃ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m] i / μ)) =
        ![threeFlavorNondegenSolQ₁ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m n,
          threeFlavorNondegenSolQ₂ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m n,
          threeFlavorNondegenSolQ₃ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m n] := by
      ext i; fin_cases i <;> rfl
    rwa [heqP, heqQ] at hsmul

/-- Quadric-vanishing identity along the secant direction `(k, ℓ, m)` through `(0, 1, 1)`. -/
theorem threeFlavorNondegenQuad_zero_of_secant (d₁ d₂ d₃ T₁ T₂ T₃ p₁ p₂ p₃ q₁ q₂ q₃ : ℤ)
    (hQ : threeFlavorQuadricForm d₁ d₂ d₃ T₁ T₂ T₃
      (p₁ + q₁) (p₂ - q₂) (p₃ - q₃) (p₁ - q₁) = 0) :
    let k := (p₂ - q₂) - (p₁ - q₁)
    let ℓ := (p₃ - q₃) - (p₁ - q₁)
    let m := p₁ + q₁
    m ^ 2 * (d₁ * dynkinDet d₂ T₂ d₃ T₃ ^ 3 + d₂ * dynkinDet d₃ T₃ d₁ T₁ ^ 3 +
        d₃ * dynkinDet d₁ T₁ d₂ T₂ ^ 3) +
      dynkinDet d₂ T₂ d₃ T₃ ^ 2 *
        (3 * ℓ ^ 2 * d₃ * dynkinDet d₁ T₁ d₂ T₂ + 3 * k ^ 2 * d₂ * dynkinDet d₃ T₃ d₁ T₁) =
      -6 * dynkinDet d₂ T₂ d₃ T₃ ^ 2 * (p₁ - q₁) *
        (k * d₂ * dynkinDet d₃ T₃ d₁ T₁ + ℓ * d₃ * dynkinDet d₁ T₁ d₂ T₂) := by
  intro k ℓ m
  have hcyc := dynkinDet_cyclic d₁ d₂ d₃ T₁ T₂ T₃
  have hL : k * d₂ * dynkinDet d₃ T₃ d₁ T₁ + ℓ * d₃ * dynkinDet d₁ T₁ d₂ T₂ =
      d₁ * dynkinDet d₂ T₂ d₃ T₃ * (p₁ - q₁) + d₂ * dynkinDet d₃ T₃ d₁ T₁ * (p₂ - q₂) +
        d₃ * dynkinDet d₁ T₁ d₂ T₂ * (p₃ - q₃) := by
    calc
      _ = d₂ * dynkinDet d₃ T₃ d₁ T₁ * (p₂ - q₂) + d₃ * dynkinDet d₁ T₁ d₂ T₂ * (p₃ - q₃) -
            (d₁ * dynkinDet d₂ T₂ d₃ T₃ + d₂ * dynkinDet d₃ T₃ d₁ T₁ +
              d₃ * dynkinDet d₁ T₁ d₂ T₂) * (p₁ - q₁) +
            d₁ * dynkinDet d₂ T₂ d₃ T₃ * (p₁ - q₁) := by dsimp only [k, ℓ]; ring
      _ = _ := by rw [hcyc]; ring
  have hS : 3 * ℓ ^ 2 * d₃ * dynkinDet d₁ T₁ d₂ T₂ + 3 * k ^ 2 * d₂ * dynkinDet d₃ T₃ d₁ T₁ =
      3 * (d₁ * dynkinDet d₂ T₂ d₃ T₃ * (p₁ - q₁) ^ 2 +
        d₂ * dynkinDet d₃ T₃ d₁ T₁ * (p₂ - q₂) ^ 2 +
        d₃ * dynkinDet d₁ T₁ d₂ T₂ * (p₃ - q₃) ^ 2) -
        6 * (p₁ - q₁) * (k * d₂ * dynkinDet d₃ T₃ d₁ T₁ + ℓ * d₃ * dynkinDet d₁ T₁ d₂ T₂) := by
    rw [hL]
    calc
      _ = 3 * (d₁ * dynkinDet d₂ T₂ d₃ T₃ * (p₁ - q₁) ^ 2 +
            d₂ * dynkinDet d₃ T₃ d₁ T₁ * (p₂ - q₂) ^ 2 +
            d₃ * dynkinDet d₁ T₁ d₂ T₂ * (p₃ - q₃) ^ 2) -
            6 * (p₁ - q₁) * (d₁ * dynkinDet d₂ T₂ d₃ T₃ * (p₁ - q₁) +
              d₂ * dynkinDet d₃ T₃ d₁ T₁ * (p₂ - q₂) +
              d₃ * dynkinDet d₁ T₁ d₂ T₂ * (p₃ - q₃)) +
            3 * (p₁ - q₁) ^ 2 * (d₁ * dynkinDet d₂ T₂ d₃ T₃ + d₂ * dynkinDet d₃ T₃ d₁ T₁ +
              d₃ * dynkinDet d₁ T₁ d₂ T₂) := by dsimp only [k, ℓ]; ring
      _ = _ := by rw [hcyc]; ring
  calc
    _ = threeFlavorQuadricForm d₁ d₂ d₃ T₁ T₂ T₃
          (p₁ + q₁) (p₂ - q₂) (p₃ - q₃) (p₁ - q₁) -
          6 * dynkinDet d₂ T₂ d₃ T₃ ^ 2 * (p₁ - q₁) *
            (k * d₂ * dynkinDet d₃ T₃ d₁ T₁ + ℓ * d₃ * dynkinDet d₁ T₁ d₂ T₂) := by
      rw [hS, threeFlavorQuadricForm_apply]; dsimp only [m]; ring
    _ = _ := by rw [hQ, zero_sub]; ring

private lemma threeFlavorNondegenRaw_proportional (d₁ d₂ d₃ T₁ T₂ T₃ p₁ p₂ p₃ q₁ q₂ q₃ : ℤ)
    (h2 : (p₂ + q₂) * dynkinDet d₂ T₂ d₃ T₃ = dynkinDet d₃ T₃ d₁ T₁ * (p₁ + q₁))
    (h3 : (p₃ + q₃) * dynkinDet d₂ T₂ d₃ T₃ = dynkinDet d₁ T₁ d₂ T₂ * (p₁ + q₁))
    (hQ : threeFlavorQuadricForm d₁ d₂ d₃ T₁ T₂ T₃
      (p₁ + q₁) (p₂ - q₂) (p₃ - q₃) (p₁ - q₁) = 0) :
    let k := (p₂ - q₂) - (p₁ - q₁)
    let ℓ := (p₃ - q₃) - (p₁ - q₁)
    let m := p₁ + q₁
    let s := -12 * dynkinDet d₂ T₂ d₃ T₃ ^ 2 *
      (k * d₂ * dynkinDet d₃ T₃ d₁ T₁ + ℓ * d₃ * dynkinDet d₁ T₁ d₂ T₂)
    threeFlavorNondegenRawP₁ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m = s * p₁ ∧
    threeFlavorNondegenRawQ₁ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m = s * q₁ ∧
    threeFlavorNondegenRawP₂ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m = s * p₂ ∧
    threeFlavorNondegenRawQ₂ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m = s * q₂ ∧
    threeFlavorNondegenRawP₃ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m = s * p₃ ∧
    threeFlavorNondegenRawQ₃ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m = s * q₃ := by
  intro k ℓ m s
  have hquad := threeFlavorNondegenQuad_zero_of_secant d₁ d₂ d₃ T₁ T₂ T₃ p₁ p₂ p₃ q₁ q₂ q₃ hQ
  dsimp only at hquad
  set D₁₂ := dynkinDet d₁ T₁ d₂ T₂
  set D₂₃ := dynkinDet d₂ T₂ d₃ T₃
  set D₃₁ := dynkinDet d₃ T₃ d₁ T₁
  set L := k * d₂ * D₃₁ + ℓ * d₃ * D₁₂
  set Q₀ := m ^ 2 * (d₁ * D₂₃ ^ 3 + d₂ * D₃₁ ^ 3 + d₃ * D₁₂ ^ 3) +
    D₂₃ ^ 2 * (3 * ℓ ^ 2 * d₃ * D₁₂ + 3 * k ^ 2 * d₂ * D₃₁)
  change Q₀ = -6 * D₂₃ ^ 2 * (p₁ - q₁) * L at hquad
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hd : threeFlavorNondegenRawP₁ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m =
        Q₀ - 6 * m * D₂₃ ^ 2 * L := by
      rw [threeFlavorNondegenRawP₁_apply]; dsimp only [Q₀, L, D₁₂, D₂₃, D₃₁]; ring
    rw [hd, hquad]; dsimp only [s, m, L, D₂₃]; ring
  · have hd : threeFlavorNondegenRawQ₁ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m =
        -Q₀ - 6 * m * D₂₃ ^ 2 * L := by
      rw [threeFlavorNondegenRawQ₁_apply]; dsimp only [Q₀, L, D₁₂, D₂₃, D₃₁]; ring
    rw [hd, hquad]; dsimp only [s, m, L, D₂₃]; ring
  · have hd : threeFlavorNondegenRawP₂ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m =
        Q₀ - 6 * m * D₃₁ * D₂₃ * L - 6 * k * D₂₃ ^ 2 * L := by
      rw [threeFlavorNondegenRawP₂_apply]; dsimp only [Q₀, L, D₁₂, D₂₃, D₃₁]; ring
    rw [hd, hquad]
    calc
      -6 * D₂₃ ^ 2 * (p₁ - q₁) * L - 6 * m * D₃₁ * D₂₃ * L - 6 * k * D₂₃ ^ 2 * L =
          -6 * D₂₃ * L * (D₃₁ * (p₁ + q₁) + D₂₃ * (p₂ - q₂)) := by dsimp only [m, k]; ring
      _ = s * p₂ := by rw [← h2]; dsimp only [s, L, D₂₃]; ring
  · have hd : threeFlavorNondegenRawQ₂ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m =
        -Q₀ - 6 * m * D₃₁ * D₂₃ * L + 6 * k * D₂₃ ^ 2 * L := by
      rw [threeFlavorNondegenRawQ₂_apply]; dsimp only [Q₀, L, D₁₂, D₂₃, D₃₁]; ring
    rw [hd, hquad]
    calc
      -(-6 * D₂₃ ^ 2 * (p₁ - q₁) * L) - 6 * m * D₃₁ * D₂₃ * L + 6 * k * D₂₃ ^ 2 * L =
          -6 * D₂₃ * L * (D₃₁ * (p₁ + q₁) - D₂₃ * (p₂ - q₂)) := by dsimp only [m, k]; ring
      _ = s * q₂ := by rw [← h2]; dsimp only [s, L, D₂₃]; ring
  · have hd : threeFlavorNondegenRawP₃ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m =
        Q₀ - 6 * m * D₁₂ * D₂₃ * L - 6 * ℓ * D₂₃ ^ 2 * L := by
      rw [threeFlavorNondegenRawP₃_apply]; dsimp only [Q₀, L, D₁₂, D₂₃, D₃₁]; ring
    rw [hd, hquad]
    calc
      -6 * D₂₃ ^ 2 * (p₁ - q₁) * L - 6 * m * D₁₂ * D₂₃ * L - 6 * ℓ * D₂₃ ^ 2 * L =
          -6 * D₂₃ * L * (D₁₂ * (p₁ + q₁) + D₂₃ * (p₃ - q₃)) := by dsimp only [m, ℓ]; ring
      _ = s * p₃ := by rw [← h3]; dsimp only [s, L, D₁₂, D₂₃]; ring
  · have hd : threeFlavorNondegenRawQ₃ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m =
        -Q₀ - 6 * m * D₁₂ * D₂₃ * L + 6 * ℓ * D₂₃ ^ 2 * L := by
      rw [threeFlavorNondegenRawQ₃_apply]; dsimp only [Q₀, L, D₁₂, D₂₃, D₃₁]; ring
    rw [hd, hquad]
    calc
      -(-6 * D₂₃ ^ 2 * (p₁ - q₁) * L) - 6 * m * D₁₂ * D₂₃ * L + 6 * ℓ * D₂₃ ^ 2 * L =
          -6 * D₂₃ * L * (D₁₂ * (p₁ + q₁) - D₂₃ * (p₃ - q₃)) := by dsimp only [m, ℓ]; ring
      _ = s * q₃ := by rw [← h3]; dsimp only [s, L, D₁₂, D₂₃]; ring

/-- Completeness of the nondegenerate `n_f = 3` secant parametrization away from the tangent plane
at `(0, 1, 1)`: for any `D₂₃ ≠ 0` and any solution `(p, q)` with `p₁ + q₁ ≠ 0` and
`k d₂ D₃₁ + ℓ d₃ D₁₂ ≠ 0` (where `k = (p₂ - q₂) - (p₁ - q₁)`, `ℓ = (p₃ - q₃) - (p₁ - q₁)`,
`m = p₁ + q₁`), there exists `n : ℤ` realizing `(p, q)` via `threeFlavorNondegenSol`. -/
theorem threeFlavorNondegen_affine_completeness (d₁ d₂ d₃ T₁ T₂ T₃ p₁ p₂ p₃ q₁ q₂ q₃ : ℤ)
    (hD23 : dynkinDet d₂ T₂ d₃ T₃ ≠ 0)
    (hsol : IsAnomalyCancelled ![d₁, d₂, d₃] ![T₁, T₂, T₃] ![p₁, p₂, p₃] ![q₁, q₂, q₃])
    (hX : p₁ + q₁ ≠ 0)
    (hnondeg :
      ((p₂ - q₂) - (p₁ - q₁)) * d₂ * dynkinDet d₃ T₃ d₁ T₁ +
        ((p₃ - q₃) - (p₁ - q₁)) * d₃ * dynkinDet d₁ T₁ d₂ T₂ ≠ 0) :
    let k := (p₂ - q₂) - (p₁ - q₁)
    let ℓ := (p₃ - q₃) - (p₁ - q₁)
    let m := p₁ + q₁
    ∃ n : ℤ,
      threeFlavorNondegenSolP₁ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m n = p₁ ∧
      threeFlavorNondegenSolQ₁ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m n = q₁ ∧
      threeFlavorNondegenSolP₂ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m n = p₂ ∧
      threeFlavorNondegenSolQ₂ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m n = q₂ ∧
      threeFlavorNondegenSolP₃ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m n = p₃ ∧
      threeFlavorNondegenSolQ₃ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m n = q₃ := by
  intro k ℓ m
  rcases (threeFlavor_quadric_reduction d₁ d₂ d₃ T₁ T₂ T₃ p₁ p₂ p₃ q₁ q₂ q₃ hD23 hX).mp hsol
    with ⟨h2, h3, hQ⟩
  rcases threeFlavorNondegenRaw_proportional d₁ d₂ d₃ T₁ T₂ T₃ p₁ p₂ p₃ q₁ q₂ q₃ h2 h3 hQ
    with ⟨hp1, hq1, hp2, hq2, hp3, hq3⟩
  set s := -12 * dynkinDet d₂ T₂ d₃ T₃ ^ 2 *
    (k * d₂ * dynkinDet d₃ T₃ d₁ T₁ + ℓ * d₃ * dynkinDet d₁ T₁ d₂ T₂)
  have hs : s ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hD23)) hnondeg
  let f : Fin 6 → ℤ := ![p₁, p₂, p₃, q₁, q₂, q₃]
  have hf : ∃ i : Fin 6, f i ≠ 0 := by
    by_cases hp1_0 : p₁ = 0
    · refine ⟨3, fun hq1_0 ↦ hX ?_⟩
      simp [f] at hp1_0 hq1_0
      omega
    · exact ⟨0, hp1_0⟩
  have hrec := gcd_rescale_recover f s hs hf
  set g : ℕ := Finset.univ.gcd fun j : Fin 6 ↦ (f j).natAbs
  set gs : ℕ := Finset.univ.gcd fun j : Fin 6 ↦ (s * f j).natAbs
  have hgs_eq : (gs : ℤ) = threeFlavorNondegenMu₃ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m := by
    rw [threeFlavorNondegenMu₃_apply]
    exact congrArg Nat.cast (fin6_gcd_eq
      (f := fun j : Fin 6 ↦ s * f j) hp1 hp2 hp3 hq1 hq2 hq3)
  refine ⟨s.sign * (g : ℤ), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hi := hrec 0; change s.sign * (g : ℤ) * (s * p₁ / (gs : ℤ)) = p₁ at hi
    rw [← hp1, hgs_eq] at hi; exact hi
  · have hi := hrec 3; change s.sign * (g : ℤ) * (s * q₁ / (gs : ℤ)) = q₁ at hi
    rw [← hq1, hgs_eq] at hi; exact hi
  · have hi := hrec 1; change s.sign * (g : ℤ) * (s * p₂ / (gs : ℤ)) = p₂ at hi
    rw [← hp2, hgs_eq] at hi; exact hi
  · have hi := hrec 4; change s.sign * (g : ℤ) * (s * q₂ / (gs : ℤ)) = q₂ at hi
    rw [← hq2, hgs_eq] at hi; exact hi
  · have hi := hrec 2; change s.sign * (g : ℤ) * (s * p₃ / (gs : ℤ)) = p₃ at hi
    rw [← hp3, hgs_eq] at hi; exact hi
  · have hi := hrec 5; change s.sign * (g : ℤ) * (s * q₃ / (gs : ℤ)) = q₃ at hi
    rw [← hq3, hgs_eq] at hi; exact hi

/-- No chiral solution `(p, q)` (`p₁ + q₁ ≠ 0`) satisfying the tangent-plane relation
`((p₂ - q₂) - (p₁ - q₁)) d₂ D₃₁ + ((p₃ - q₃) - (p₁ - q₁)) d₃ D₁₂ = 0` can be obtained from
`threeFlavorNondegenSol*` when `D₂₃ ≠ 0`. -/
theorem tangentPlane_not_in_threeFlavorNondegenSol {d₁ d₂ d₃ T₁ T₂ T₃ p₁ p₂ p₃ q₁ q₂ q₃ : ℤ}
    (hD23 : dynkinDet d₂ T₂ d₃ T₃ ≠ 0) (hpq₁ : p₁ + q₁ ≠ 0)
    (htan : ((p₂ - q₂) - (p₁ - q₁)) * d₂ * dynkinDet d₃ T₃ d₁ T₁ +
      ((p₃ - q₃) - (p₁ - q₁)) * d₃ * dynkinDet d₁ T₁ d₂ T₂ = 0) :
    ¬ ∃ n k ℓ m : ℤ,
      threeFlavorNondegenSolP₁ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m n = p₁ ∧
      threeFlavorNondegenSolQ₁ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m n = q₁ ∧
      threeFlavorNondegenSolP₂ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m n = p₂ ∧
      threeFlavorNondegenSolQ₂ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m n = q₂ ∧
      threeFlavorNondegenSolP₃ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m n = p₃ ∧
      threeFlavorNondegenSolQ₃ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m n = q₃ := by
  rintro ⟨n, k, ℓ, m, hp1, hq1, hp2, hq2, hp3, hq3⟩
  set μ := threeFlavorNondegenMu₃ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m
  have hμ : μ ≠ 0 := by
    intro hμ0
    rw [← hp1, ← hq1, threeFlavorNondegenSolP₁_apply, threeFlavorNondegenSolQ₁_apply] at hpq₁
    change n * (_ / μ) + n * (_ / μ) ≠ 0 at hpq₁
    rw [hμ0] at hpq₁
    simp only [Int.ediv_zero, mul_zero, add_zero] at hpq₁
    exact hpq₁ rfl
  obtain ⟨dP1, dP2, dP3, dQ1, dQ2, dQ3⟩ :=
    threeFlavorNondegenMu₃_dvd_raw d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m
  have hmulP₁ : μ * p₁ = n * threeFlavorNondegenRawP₁ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m := by
    rw [← hp1, threeFlavorNondegenSolP₁_apply, mul_left_comm]
    exact congrArg (n * ·) (Int.mul_ediv_cancel' dP1)
  have hmulQ₁ : μ * q₁ = n * threeFlavorNondegenRawQ₁ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m := by
    rw [← hq1, threeFlavorNondegenSolQ₁_apply, mul_left_comm]
    exact congrArg (n * ·) (Int.mul_ediv_cancel' dQ1)
  have hmulP₂ : μ * p₂ = n * threeFlavorNondegenRawP₂ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m := by
    rw [← hp2, threeFlavorNondegenSolP₂_apply, mul_left_comm]
    exact congrArg (n * ·) (Int.mul_ediv_cancel' dP2)
  have hmulQ₂ : μ * q₂ = n * threeFlavorNondegenRawQ₂ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m := by
    rw [← hq2, threeFlavorNondegenSolQ₂_apply, mul_left_comm]
    exact congrArg (n * ·) (Int.mul_ediv_cancel' dQ2)
  have hmulP₃ : μ * p₃ = n * threeFlavorNondegenRawP₃ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m := by
    rw [← hp3, threeFlavorNondegenSolP₃_apply, mul_left_comm]
    exact congrArg (n * ·) (Int.mul_ediv_cancel' dP3)
  have hmulQ₃ : μ * q₃ = n * threeFlavorNondegenRawQ₃ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m := by
    rw [← hq3, threeFlavorNondegenSolQ₃_apply, mul_left_comm]
    exact congrArg (n * ·) (Int.mul_ediv_cancel' dQ3)
  set D₂₃ := dynkinDet d₂ T₂ d₃ T₃; set D₃₁ := dynkinDet d₃ T₃ d₁ T₁
  set D₁₂ := dynkinDet d₁ T₁ d₂ T₂; set L := k * d₂ * D₃₁ + ℓ * d₃ * D₁₂
  have hXeq : μ * (p₁ + q₁) = -12 * n * m * D₂₃ ^ 2 * L := by
    have hs1 : μ * (p₁ + q₁) = n * (threeFlavorNondegenRawP₁ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m +
        threeFlavorNondegenRawQ₁ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m) := by linarith [hmulP₁, hmulQ₁]
    rw [hs1, threeFlavorNondegenRawP₁_apply, threeFlavorNondegenRawQ₁_apply]
    dsimp only [D₂₃, D₃₁, D₁₂, L]; ring
  have hL_ne : L ≠ 0 := fun hL0 ↦ by
    rw [hL0, mul_zero] at hXeq; exact mul_ne_zero hμ hpq₁ hXeq
  have hn_ne : n ≠ 0 := fun hn0 ↦ by
    rw [hn0, mul_zero, zero_mul, zero_mul, zero_mul] at hXeq; exact mul_ne_zero hμ hpq₁ hXeq
  have hd21 : μ * ((p₂ - q₂) - (p₁ - q₁)) = -12 * n * k * D₂₃ ^ 2 * L := by
    have hs : μ * ((p₂ - q₂) - (p₁ - q₁)) = n *
        ((threeFlavorNondegenRawP₂ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m -
          threeFlavorNondegenRawQ₂ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m) -
        (threeFlavorNondegenRawP₁ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m -
          threeFlavorNondegenRawQ₁ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m)) := by
      linarith [hmulP₁, hmulQ₁, hmulP₂, hmulQ₂]
    rw [hs, threeFlavorNondegenRawP₂_apply, threeFlavorNondegenRawQ₂_apply,
      threeFlavorNondegenRawP₁_apply, threeFlavorNondegenRawQ₁_apply]
    dsimp only [D₂₃, D₃₁, D₁₂, L]; ring
  have hd31 : μ * ((p₃ - q₃) - (p₁ - q₁)) = -12 * n * ℓ * D₂₃ ^ 2 * L := by
    have hs : μ * ((p₃ - q₃) - (p₁ - q₁)) = n *
        ((threeFlavorNondegenRawP₃ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m -
          threeFlavorNondegenRawQ₃ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m) -
        (threeFlavorNondegenRawP₁ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m -
          threeFlavorNondegenRawQ₁ d₁ d₂ d₃ T₁ T₂ T₃ k ℓ m)) := by
      linarith [hmulP₁, hmulQ₁, hmulP₃, hmulQ₃]
    rw [hs, threeFlavorNondegenRawP₃_apply, threeFlavorNondegenRawQ₃_apply,
      threeFlavorNondegenRawP₁_apply, threeFlavorNondegenRawQ₁_apply]
    dsimp only [D₂₃, D₃₁, D₁₂, L]; ring
  have hzero : -12 * n * D₂₃ ^ 2 * L ^ 2 = 0 := calc
    -12 * n * D₂₃ ^ 2 * L ^ 2 =
        (-12 * n * k * D₂₃ ^ 2 * L) * d₂ * D₃₁ + (-12 * n * ℓ * D₂₃ ^ 2 * L) * d₃ * D₁₂ := by
      dsimp only [L]; ring
    _ = μ * (((p₂ - q₂) - (p₁ - q₁)) * d₂ * D₃₁ + ((p₃ - q₃) - (p₁ - q₁)) * d₃ * D₁₂) := by
      rw [← hd21, ← hd31]; ring
    _ = 0 := by dsimp only [D₃₁, D₁₂]; rw [htan, mul_zero]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hn_ne)
    (pow_ne_zero 2 hD23)) (pow_ne_zero 2 hL_ne) hzero

end ThreeFlavorNondegenParam

/-- Non-degenerate witness instantiating `threeFlavor_quadric_reduction` and
`threeFlavorNondegen_affine_completeness` for `(d₁, d₂, d₃) = (1, 5, 10)`,
`(T₁, T₂, T₃) = (0, 1, 3)` (`D₂₃ = 5 ≠ 0`), with chiral charges `p = ![6, -5, 4]` and
`q = ![-1, 2, -3]` (`p₁ + q₁ = 5 ≠ 0`). -/
theorem threeFlavor_quadric_reduction_witness :
    let d : Fin 3 → ℤ := ![1, 5, 10]
    let T : Fin 3 → ℤ := ![0, 1, 3]
    let p : Fin 3 → ℤ := ![6, -5, 4]
    let q : Fin 3 → ℤ := ![-1, 2, -3]
    dynkinDet (d 1) (T 1) (d 2) (T 2) = 5 ∧
    dynkinDet (d 1) (T 1) (d 2) (T 2) ≠ 0 ∧
    p 0 + q 0 ≠ 0 ∧
    IsAnomalyCancelled d T p q ∧
    (p 1 + q 1) * dynkinDet (d 1) (T 1) (d 2) (T 2) =
      dynkinDet (d 2) (T 2) (d 0) (T 0) * (p 0 + q 0) ∧
    (p 2 + q 2) * dynkinDet (d 1) (T 1) (d 2) (T 2) =
      dynkinDet (d 0) (T 0) (d 1) (T 1) * (p 0 + q 0) ∧
    threeFlavorQuadricForm (d 0) (d 1) (d 2) (T 0) (T 1) (T 2)
      (p 0 + q 0) (p 1 - q 1) (p 2 - q 2) (p 0 - q 0) = 0 ∧
    (∃ n : ℤ,
      let k := (p 1 - q 1) - (p 0 - q 0)
      let ℓ := (p 2 - q 2) - (p 0 - q 0)
      let m := p 0 + q 0
      threeFlavorNondegenSolP₁ (d 0) (d 1) (d 2) (T 0) (T 1) (T 2) k ℓ m n = p 0 ∧
      threeFlavorNondegenSolQ₁ (d 0) (d 1) (d 2) (T 0) (T 1) (T 2) k ℓ m n = q 0 ∧
      threeFlavorNondegenSolP₂ (d 0) (d 1) (d 2) (T 0) (T 1) (T 2) k ℓ m n = p 1 ∧
      threeFlavorNondegenSolQ₂ (d 0) (d 1) (d 2) (T 0) (T 1) (T 2) k ℓ m n = q 1 ∧
      threeFlavorNondegenSolP₃ (d 0) (d 1) (d 2) (T 0) (T 1) (T 2) k ℓ m n = p 2 ∧
      threeFlavorNondegenSolQ₃ (d 0) (d 1) (d 2) (T 0) (T 1) (T 2) k ℓ m n = q 2) := by
  intro d T p q
  have hD23_eq : dynkinDet 5 1 10 3 = 5 := by simp [dynkinDet_apply]
  have hD23 : dynkinDet 5 1 10 3 ≠ 0 := by rw [hD23_eq]; norm_num
  have hX : (6 : ℤ) + (-1) ≠ 0 := by norm_num
  have hcan : IsAnomalyCancelled ![1, 5, 10] ![0, 1, 3] ![6, -5, 4] ![-1, 2, -3] := by
    rw [isAnomalyCancelled_three_iff]
    norm_num
  have hred := (threeFlavor_quadric_reduction 1 5 10 0 1 3 6 (-5) 4 (-1) 2 (-3)
    hD23 hX).mp hcan
  have hnondeg :
      ((-5 - 2) - (6 - -1)) * 5 * dynkinDet 10 3 1 0 +
        ((4 - -3) - (6 - -1)) * 10 * dynkinDet 1 0 5 1 ≠ 0 := by
    simp [dynkinDet_apply]
  have hcomp := threeFlavorNondegen_affine_completeness 1 5 10 0 1 3 6 (-5) 4 (-1) 2 (-3)
    hD23 hcan hX hnondeg
  exact ⟨hD23_eq, hD23, hX, hcan, hred.1, hred.2.1, hred.2.2, hcomp⟩

end Papers.arxiv_2205_03428
