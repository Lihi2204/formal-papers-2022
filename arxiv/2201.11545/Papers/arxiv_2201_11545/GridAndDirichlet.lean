module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamás Keleti, Stephen Lacina, Changshuo
   Liu, Mengzhen Liu, José Ramón Tuirán Rangel, "Tiling of rectangles with squares via
   Diophantine approximation", arXiv:2201.11545, https://arxiv.org/abs/2201.11545. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_11545.Defs
import PaperLib.NumberTheory.DiophantineApproximation.SimultaneousDirichlet
import PaperLib.NumberTheory.DiophantineApproximation.VariedSimultaneousDirichlet
import Mathlib.Tactic

/-!
# Half-Shifted Grid Counting and Simultaneous Dirichlet Approximation

Nearest-integer counting lemmas for `1/2`-shifted grid intervals and recalls of the standard and
varied simultaneous Dirichlet approximation theorems from `PaperLib` for `arXiv:2201.11545`.
-/

namespace Papers.arxiv_2201_11545

public section

/-- Any real number `x` with `Real.distToInt x < 1 / 2` does not have fractional part `1 / 2`. -/
theorem fract_ne_half_of_distToInt_lt_half {x : ℝ} (hx : Real.distToInt x < 1 / 2) :
    Int.fract x ≠ 1 / 2 := by
  intro h
  rw [Real.distToInt_eq_min_fract, h] at hx
  norm_num at hx

/-- A real number `x` has fractional part different from `1/2` iff no integer `k` satisfies
`x = k + 1/2`. -/
theorem fract_ne_half_iff_forall_ne_add_half {x : ℝ} :
    Int.fract x ≠ 1 / 2 ↔ ∀ k : ℤ, x ≠ (k : ℝ) + 1 / 2 := by
  constructor
  · intro h k hk
    apply h
    rw [hk, show (k : ℝ) + 1 / 2 = 1 / 2 + (k : ℤ) by ring, Int.fract_add_intCast]
    norm_num [Int.fract]
  · intro h hf
    have hfl : (⌊x⌋ : ℝ) + Int.fract x = x := Int.floor_add_fract x
    exact h ⌊x⌋ (by linarith)

/-- If `Int.fract x ≠ 1/2`, then `x < k + 1/2` iff `round x ≤ k`. -/
theorem lt_add_half_iff_round_le {x : ℝ} (hx : Int.fract x ≠ 1 / 2) (k : ℤ) :
    x < (k : ℝ) + 1 / 2 ↔ round x ≤ k := by
  have hne : ∀ m : ℤ, x ≠ (m : ℝ) + 1 / 2 := fract_ne_half_iff_forall_ne_add_half.mp hx
  rw [round_eq]
  constructor
  · intro h
    have hlt : x + 1 / 2 < (k + 1 : ℤ) := by push_cast; linarith
    have hfl : ⌊x + 1 / 2⌋ < k + 1 := Int.floor_lt.mpr hlt
    omega
  · intro h
    have h1 : (⌊x + 1 / 2⌋ : ℝ) ≤ (k : ℝ) := by exact_mod_cast h
    have h2 : x + 1 / 2 < (⌊x + 1 / 2⌋ : ℝ) + 1 := Int.lt_floor_add_one (x + 1 / 2)
    have h3 : x ≤ (k : ℝ) + 1 / 2 := by linarith
    exact lt_of_le_of_ne h3 (hne k)

/-- If `Int.fract x ≠ 1/2`, then `k + 1/2 < x` iff `k < round x`. -/
theorem add_half_lt_iff_lt_round {x : ℝ} (hx : Int.fract x ≠ 1 / 2) (k : ℤ) :
    (k : ℝ) + 1 / 2 < x ↔ k < round x := by
  have hne : ∀ m : ℤ, x ≠ (m : ℝ) + 1 / 2 := fract_ne_half_iff_forall_ne_add_half.mp hx
  rw [round_eq]
  constructor
  · intro h
    have hle : ((k + 1 : ℤ) : ℝ) ≤ x + 1 / 2 := by push_cast; linarith
    have hfl : k + 1 ≤ ⌊x + 1 / 2⌋ := Int.le_floor.mpr hle
    omega
  · intro h
    have hle_int : k + 1 ≤ ⌊x + 1 / 2⌋ := by omega
    have h1 : ((k + 1 : ℤ) : ℝ) ≤ (⌊x + 1 / 2⌋ : ℝ) := by exact_mod_cast hle_int
    have h2 : (⌊x + 1 / 2⌋ : ℝ) ≤ x + 1 / 2 := Int.floor_le (x + 1 / 2)
    push_cast at h1
    have h3 : (k : ℝ) + 1 / 2 ≤ x := by linarith
    exact lt_of_le_of_ne h3 (Ne.symm (hne k))

/-- When neither endpoint has fractional part `1/2`, `halfIntOpenSet a b` equals the integer
interval `Ico (round a) (round b)`. -/
theorem halfIntOpenSet_eq_Ico {a b : ℝ} (ha : Int.fract a ≠ 1 / 2) (hb : Int.fract b ≠ 1 / 2) :
    halfIntOpenSet a b = (Finset.Ico (round a) (round b) : Set ℤ) := by
  ext k
  rw [mem_halfIntOpenSet, Finset.mem_coe, Finset.mem_Ico,
    lt_add_half_iff_round_le ha, add_half_lt_iff_lt_round hb]

/-- When neither endpoint has fractional part `1/2`, `halfIntClosedSet a b` equals
`halfIntOpenSet a b`. -/
theorem halfIntClosedSet_eq_open {a b : ℝ} (ha : Int.fract a ≠ 1 / 2) (hb : Int.fract b ≠ 1 / 2) :
    halfIntClosedSet a b = halfIntOpenSet a b := by
  have hna := fract_ne_half_iff_forall_ne_add_half.mp ha
  have hnb := fract_ne_half_iff_forall_ne_add_half.mp hb
  ext k
  simp only [mem_halfIntClosedSet, mem_halfIntOpenSet]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨lt_of_le_of_ne h1 (hna k), lt_of_le_of_ne h2 (Ne.symm (hnb k))⟩,
    fun ⟨h1, h2⟩ ↦ ⟨h1.le, h2.le⟩⟩

/-- When `a ≤ b` and neither endpoint has fractional part `1/2`, the strict-interior count of
`1/2`-shifted integers in `(a, b)` equals `round b - round a`. -/
theorem halfIntOpenCount_eq_round_sub {a b : ℝ} (hab : a ≤ b)
    (ha : Int.fract a ≠ 1 / 2) (hb : Int.fract b ≠ 1 / 2) :
    (halfIntOpenCount a b : ℤ) = round b - round a := by
  have hle : round a ≤ round b := by
    rw [round_eq, round_eq]
    exact Int.floor_mono (by linarith)
  rw [halfIntOpenCount_def, halfIntOpenSet_eq_Ico ha hb, Set.ncard_coe_finset, Int.card_Ico]
  omega

/-- When `a ≤ b` and neither endpoint has fractional part `1/2`, the closed-interval count of
`1/2`-shifted integers in `[a, b]` equals `round b - round a`. -/
theorem halfIntClosedCount_eq_round_sub {a b : ℝ} (hab : a ≤ b)
    (ha : Int.fract a ≠ 1 / 2) (hb : Int.fract b ≠ 1 / 2) :
    (halfIntClosedCount a b : ℤ) = round b - round a := by
  rw [halfIntClosedCount_def, halfIntClosedSet_eq_open ha hb, ← halfIntOpenCount_def]
  exact halfIntOpenCount_eq_round_sub hab ha hb

/-- Core arithmetic identity behind Observations `keylemma` and `obstriangle`: if four real numbers
all have distance strictly less than `1/4` to the integers and `a₂ - a₁ = a₄ - a₃`, then
`round a₂ - round a₁ = round a₄ - round a₃`. -/
theorem round_sub_eq_of_distToInt_lt_quarter {a₁ a₂ a₃ a₄ : ℝ}
    (h₁ : Real.distToInt a₁ < 1 / 4) (h₂ : Real.distToInt a₂ < 1 / 4)
    (h₃ : Real.distToInt a₃ < 1 / 4) (h₄ : Real.distToInt a₄ < 1 / 4)
    (heq : a₂ - a₁ = a₄ - a₃) :
    round a₂ - round a₁ = round a₄ - round a₃ := by
  rw [Real.distToInt_def] at h₁ h₂ h₃ h₄
  rw [abs_lt] at h₁ h₂ h₃ h₄
  have hd : ((round a₄ - round a₃ - (round a₂ - round a₁) : ℤ) : ℝ) =
      (a₂ - round a₂) - (a₁ - round a₁) - (a₄ - round a₄) + (a₃ - round a₃) := by
    push_cast; linarith
  have hlt1 : ((round a₄ - round a₃ - (round a₂ - round a₁) : ℤ) : ℝ) < 1 := by linarith
  have hgt1 : (-1 : ℝ) < ((round a₄ - round a₃ - (round a₂ - round a₁) : ℤ) : ℝ) := by linarith
  have hi1 : round a₄ - round a₃ - (round a₂ - round a₁) < 1 := by exact_mod_cast hlt1
  have hi2 : -1 < round a₄ - round a₃ - (round a₂ - round a₁) := by exact_mod_cast hgt1
  omega

/-- Varied Simultaneous Version of Dirichlet's Approximation Theorem (repaired statement of
Theorem `varieddirichlet`), instantiated from
`Real.exists_nat_int_abs_mul_sub_lt_grouped`. -/
theorem dirichlet_simultaneous_varied {ι : Type*} [Fintype ι]
    (S : ι → Finset ℝ) (m : ι → ℕ) (hm : ∀ i, 0 < m i) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ ∏ i, m i ^ (S i).card ∧
      ∀ i, ∀ a ∈ S i, Real.distToInt ((q : ℝ) * a) < 1 / (m i : ℝ) := by
  obtain ⟨q, hq1, hq_le, hq⟩ := PaperLib.Real.exists_nat_int_abs_mul_sub_lt_grouped S m hm
  refine ⟨q, hq1, hq_le, fun i a ha ↦ ?_⟩
  obtain ⟨l, hl⟩ := hq i a ha
  rw [Real.distToInt_def]
  exact lt_of_le_of_lt (round_le ((q : ℝ) * a) l) hl

/-- Simultaneous Version of Dirichlet's Approximation Theorem (Theorem `approximation`),
instantiated from `Real.exists_nat_int_abs_mul_sub_lt`. -/
theorem dirichlet_simultaneous (S : Finset ℝ) {N : ℕ} (hN : 0 < N) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ N ^ S.card ∧ ∀ a ∈ S, Real.distToInt ((q : ℝ) * a) < 1 / (N : ℝ) := by
  obtain ⟨q, l, hq1, hq_le, hq⟩ :=
    Real.exists_nat_int_abs_mul_sub_lt (fun a : S ↦ (a : ℝ)) hN
  refine ⟨q, hq1, by simpa using hq_le, fun a ha ↦ ?_⟩
  rw [Real.distToInt_def]
  exact lt_of_le_of_lt (round_le ((q : ℝ) * a) (l ⟨a, ha⟩)) (hq ⟨a, ha⟩)

end

end Papers.arxiv_2201_11545
