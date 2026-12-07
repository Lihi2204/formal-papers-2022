module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdulrahman Alajmi, Sayok Chakravarty,
   Zachary Kaplan, Jenya Soprunova, "Lattice Size in Higher Dimension", arXiv:2209.00712 (v2),
   https://arxiv.org/abs/2209.00712, DOI: https://doi.org/10.2140/involve.2024.17.153. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_00712.Defs

/-!
# Lower-Bound Width and Classification Lemmas for $T_{p_1 \dots p_d}$

Key directional-width constraints, unimodular matrix column normalization, extreme-point and
segment-length transport lemmas, and two-dimensional subcase classifications used to establish
the exact formulas for $\mathrm{ls}_\Delta(T_{p_1 \dots p_d})$ and
$\mathrm{ls}_\square(T_{p_1 \dots p_d})$.

## Main declarations

- `Papers.arxiv_2209_00712.lemma1_entry_mem`: any integer direction $h$ with
  $\mathrm{w}_h(T_{p_1 \dots p_d}) \le k + 2$ satisfies $h_d \in \{0, 1, -1\}$.
- `Papers.arxiv_2209_00712.lemma2_dirLatticeWidth_eq`: any integer direction $h$ with
  $h_d = \pm 1$ and $\mathrm{w}_h(T_{p_1 \dots p_d}) \le k + 2$ satisfies
  $\mathrm{w}_h(T_{p_1 \dots p_d}) = k + 2$.
- `Papers.arxiv_2209_00712.entry_eq_zero_of_dirLatticeWidth_lt`: strict inequality
  $\mathrm{w}_h(T_{p_1 \dots p_d}) < k + 2$ forces $h_d = 0$.
- `Papers.arxiv_2209_00712.exists_normMatrix_l1Size_le_and_col_eq`: unimodular row operations
  preserve $l_1(A T_{p_1 \dots p_d}) \le k + 2$ while normalizing column $d$ of $A$ to $e_{d+1}$.
- `Papers.arxiv_2209_00712.pi_single_mem_extremePoints_of_subset_smul_coordinateSimplex`,
  `Papers.arxiv_2209_00712.zero_mem_extremePoints_of_subset_smul_coordinateSimplex`,
  `Papers.arxiv_2209_00712.latticeSegmentLength_image_affineEquiv`: extreme-point certification
  inside $l \Delta$ and unimodular invariance of segment lattice lengths.
- `Papers.arxiv_2209_00712.dir_eq_of_simplexT_sq_le`,
  `Papers.arxiv_2209_00712.coord_zero_of_simplexT_sq_sub_lt`: two-dimensional direction
  classifications for the quadratic subcases $p_2 = p_1^2$ and $p_2 = p_1^2 - p_1$.

## Source correspondence

- `main.tex`:
  - Lemma `L:Lemma1` (lines 369–390): `Papers.arxiv_2209_00712.lemma1_entry_mem` (generalizes
    the source statement by dropping the unused primitivity hypothesis on $h$).
  - Lemma `L:Lemma2` (lines 392–409): `Papers.arxiv_2209_00712.lemma2_dirLatticeWidth_eq`
    (generalizes the source statement by omitting the redundant primitivity hypothesis).
  - Proof of `T:Main1` (lines 417–470):
    `Papers.arxiv_2209_00712.exists_normMatrix_l1Size_le_and_col_eq`,
    `Papers.arxiv_2209_00712.dir_eq_of_simplexT_sq_le`,
    `Papers.arxiv_2209_00712.coord_zero_of_simplexT_sq_sub_lt`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_00712

open LatticePolytope
open scoped Matrix Pointwise

section WidthLemmas

private lemma apexDot_sub_last_eq {d : ℕ} (hd : 1 ≤ d) (p : Fin d → ℕ) (h : Fin (d + 1) → ℤ) :
    simplexTApexDot p h - h (Fin.last d) =
      ∑ i ∈ Finset.univ.erase ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩, h i.castSucc * (p i : ℤ) +
        h (⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ : Fin d).castSucc *
          (p ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ : ℤ) := by
  rw [simplexTApexDot_def, add_sub_cancel_right,
    ← Finset.sum_erase_add (Finset.univ : Finset (Fin d))
      (fun i ↦ h i.castSucc * (p i : ℤ)) (Finset.mem_univ ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩)]

private lemma sum_erase_last_natCast {d : ℕ} (hd : 1 ≤ d) (p : Fin d → ℕ) :
    ∑ i ∈ Finset.univ.erase ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩, (p i : ℤ) =
      (simplexTAlpha p : ℤ) := by
  have hZ : (simplexTAlpha p : ℤ) + (p ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ : ℤ) =
      ∑ i : Fin d, (p i : ℤ) := by exact_mod_cast simplexTAlpha_add_last hd p
  rw [← Finset.sum_erase_add (Finset.univ : Finset (Fin d)) (fun i ↦ (p i : ℤ))
    (Finset.mem_univ ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩)] at hZ
  linarith

/-- If an integer direction $h \in \mathbb{Z}^{d+1}$ satisfies
$\mathrm{w}_h(T_{p_1 \dots p_d}) \le k + 2$ with $p_d \ge 2$, then $h_d \in \{0, 1, -1\}$.
This generalizes `L:Lemma1` by dropping the unused primitivity assumption on $h$. -/
theorem lemma1_entry_mem {d : ℕ} (hd : 1 ≤ d) {p : Fin d → ℕ}
    (hpd : 2 ≤ p ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩)
    {h : Fin (d + 1) → ℤ}
    (hw : dirLatticeWidth h (simplexT p) ≤ ((simplexTK hd p + 2 : ℕ) : ℝ)) :
    h (⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ : Fin d).castSucc = 0 ∨
      h (⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ : Fin d).castSucc = 1 ∨
      h (⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ : Fin d).castSucc = -1 := by
  let lastIdx : Fin d := ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩
  by_contra hnot
  have hnot' : ¬(h lastIdx.castSucc = 0 ∨ h lastIdx.castSucc = 1 ∨ h lastIdx.castSucc = -1) := hnot
  have hge2 : 2 ≤ h lastIdx.castSucc ∨ 2 ≤ -h lastIdx.castSucc := by omega
  let h' : Fin (d + 1) → ℤ := if 2 ≤ h lastIdx.castSucc then h else -h
  have hw' : dirLatticeWidth h' (simplexT p) ≤ (((simplexTK hd p : ℤ) + 2 : ℤ) : ℝ) := by
    by_cases hpos : 2 ≤ h lastIdx.castSucc
    · simpa [h', hpos] using hw
    · simpa [h', hpos, dirLatticeWidth_neg] using hw
  have h'ge : 2 ≤ h' lastIdx.castSucc := by
    by_cases hpos : 2 ≤ h lastIdx.castSucc
    · simp [h', hpos]
    · simp only [h', hpos, ↓reduceIte, Pi.neg_apply]
      omega
  rw [dirLatticeWidth_simplexT_le_iff] at hw'
  have hapex : ∑ i ∈ Finset.univ.erase lastIdx, h' i.castSucc * (p i : ℤ) +
      h' lastIdx.castSucc * (p lastIdx : ℤ) ≤ (simplexTK hd p : ℤ) + 2 := by
    simpa only [apexDot_sub_last_eq hd p h'] using hw'.2.1 (Fin.last d)
  have hlow_sum : -(simplexTK hd p : ℤ) * (simplexTAlpha p : ℤ) ≤
      ∑ i ∈ Finset.univ.erase lastIdx, h' i.castSucc * (p i : ℤ) := by
    calc -(simplexTK hd p : ℤ) * (simplexTAlpha p : ℤ)
        = ∑ i ∈ Finset.univ.erase lastIdx, (-(simplexTK hd p : ℤ)) * (p i : ℤ) := by
          rw [← Finset.mul_sum, sum_erase_last_natCast hd p]
      _ ≤ ∑ i ∈ Finset.univ.erase lastIdx, h' i.castSucc * (p i : ℤ) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hpair := hw'.1 lastIdx.castSucc i.castSucc
          have hhi : -(simplexTK hd p : ℤ) ≤ h' i.castSucc := by linarith
          exact mul_le_mul_of_nonneg_right hhi (Int.natCast_nonneg _)
  have h2pd : (2 : ℤ) * (p lastIdx : ℤ) ≤
      h' lastIdx.castSucc * (p lastIdx : ℤ) :=
    mul_le_mul_of_nonneg_right h'ge (Int.natCast_nonneg _)
  have hcomb : (2 : ℤ) * (p lastIdx : ℤ) ≤
      (simplexTK hd p : ℤ) * ((simplexTAlpha p : ℤ) + 1) + 2 := by linarith
  have hk_le : ((simplexTK hd p * (simplexTAlpha p + 1) + 2 : ℕ) : ℤ) ≤
      (p lastIdx : ℤ) := Int.ofNat_le.mpr (simplexTK_mul_add_two_le hd hpd)
  push_cast at hk_le
  have hpdZ : (2 : ℤ) ≤ (p lastIdx : ℤ) := Int.ofNat_le.mpr hpd
  linarith

/-- If an integer direction $h \in \mathbb{Z}^{d+1}$ satisfies $h_d = \pm 1$ and
$\mathrm{w}_h(T_{p_1 \dots p_d}) \le k + 2$ with $p_d \ge 2$, then
$\mathrm{w}_h(T_{p_1 \dots p_d}) = k + 2$. This generalizes `L:Lemma2` by omitting the
redundant primitivity assumption on $h$. -/
theorem lemma2_dirLatticeWidth_eq {d : ℕ} (hd : 1 ≤ d) {p : Fin d → ℕ}
    (hpd : 2 ≤ p ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩)
    {h : Fin (d + 1) → ℤ}
    (had : h (⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ : Fin d).castSucc = 1 ∨
      h (⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ : Fin d).castSucc = -1)
    (hw : dirLatticeWidth h (simplexT p) ≤ ((simplexTK hd p + 2 : ℕ) : ℝ)) :
    dirLatticeWidth h (simplexT p) = ((simplexTK hd p + 2 : ℕ) : ℝ) := by
  let lastIdx : Fin d := ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩
  refine le_antisymm hw ?_
  by_contra hlt
  push Not at hlt
  let h' : Fin (d + 1) → ℤ := if h lastIdx.castSucc = 1 then h else -h
  have hlt' : dirLatticeWidth h' (simplexT p) < ((simplexTK hd p + 2 : ℕ) : ℝ) := by
    by_cases h1 : h lastIdx.castSucc = 1
    · simpa [h', h1] using hlt
    · simpa [h', h1, dirLatticeWidth_neg] using hlt
  have h'1 : h' lastIdx.castSucc = 1 := by
    rcases had with h1 | hm1
    · have h1' : h lastIdx.castSucc = 1 := h1
      simp [h', h1']
    · have hm1' : h lastIdx.castSucc = -1 := hm1
      simp [h', hm1']
  have hapexZ : ∑ i ∈ Finset.univ.erase lastIdx, h' i.castSucc * (p i : ℤ) +
      (p lastIdx : ℤ) ≤ (simplexTK hd p : ℤ) + 1 := by
    have : ((∑ i ∈ Finset.univ.erase lastIdx, h' i.castSucc * (p i : ℤ) +
        (p lastIdx : ℤ) : ℤ) : ℝ) < (((simplexTK hd p : ℤ) + 2 : ℤ) : ℝ) := by
      have hh' : h' lastIdx.castSucc * (p lastIdx : ℤ) = (p lastIdx : ℤ) := by
        rw [h'1, one_mul]
      have hap := apexDot_sub_last_eq hd p h'
      change simplexTApexDot p h' - h' (Fin.last d) =
        ∑ i ∈ Finset.univ.erase lastIdx, h' i.castSucc * (p i : ℤ) +
          h' lastIdx.castSucc * (p lastIdx : ℤ) at hap
      rw [hh'] at hap
      have hlt_apex := (apexDot_sub_le_dirLatticeWidth_simplexT p h' (Fin.last d)).trans_lt hlt'
      rw [hap] at hlt_apex
      push_cast at hlt_apex ⊢
      exact hlt_apex
    have hltZ := (Int.cast_lt (R := ℝ)).mp this
    omega
  have hlow_sum : -(simplexTK hd p : ℤ) * (simplexTAlpha p : ℤ) ≤
      ∑ i ∈ Finset.univ.erase lastIdx, h' i.castSucc * (p i : ℤ) := by
    calc -(simplexTK hd p : ℤ) * (simplexTAlpha p : ℤ)
        = ∑ i ∈ Finset.univ.erase lastIdx, (-(simplexTK hd p : ℤ)) * (p i : ℤ) := by
          rw [← Finset.mul_sum, sum_erase_last_natCast hd p]
      _ ≤ ∑ i ∈ Finset.univ.erase lastIdx, h' i.castSucc * (p i : ℤ) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hpairR := (sub_le_dirLatticeWidth_simplexT p h' lastIdx.castSucc i.castSucc).trans_lt
            hlt'
          have hpairZ : h' lastIdx.castSucc - h' i.castSucc < (simplexTK hd p : ℤ) + 2 := by
            exact_mod_cast hpairR
          have hhi : -(simplexTK hd p : ℤ) ≤ h' i.castSucc := by omega
          exact mul_le_mul_of_nonneg_right hhi (Int.natCast_nonneg _)
  have hk_le : ((simplexTK hd p * (simplexTAlpha p + 1) + 2 : ℕ) : ℤ) ≤ (p lastIdx : ℤ) :=
    Int.ofNat_le.mpr (simplexTK_mul_add_two_le hd hpd)
  push_cast at hk_le
  linarith

/-- Any integer direction with directional lattice width strictly below $k + 2$ on
$T_{p_1 \dots p_d}$ (with $p_d \ge 2$) has $h_d = 0$. -/
theorem entry_eq_zero_of_dirLatticeWidth_lt {d : ℕ} (hd : 1 ≤ d) {p : Fin d → ℕ}
    (hpd : 2 ≤ p ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩)
    {h : Fin (d + 1) → ℤ}
    (hlt : dirLatticeWidth h (simplexT p) < ((simplexTK hd p + 2 : ℕ) : ℝ)) :
    h (⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ : Fin d).castSucc = 0 := by
  rcases lemma1_entry_mem hd hpd hlt.le with h0 | h1 | hm1
  · exact h0
  · exact False.elim (hlt.ne (lemma2_dirLatticeWidth_eq hd hpd (Or.inl h1) hlt.le))
  · exact False.elim (hlt.ne (lemma2_dirLatticeWidth_eq hd hpd (Or.inr hm1) hlt.le))

end WidthLemmas

section MatrixNormalization

private lemma int_col_cases {n : ℕ} {c : Fin n → ℤ} (hne : c ≠ 0)
    (hsub : ∀ S : Finset (Fin n), S.Nonempty →
      (∑ r ∈ S, c r) = 0 ∨ (∑ r ∈ S, c r) = 1 ∨ (∑ r ∈ S, c r) = -1) :
    (∃ r₁, c r₁ = 1 ∧ ∀ r, r ≠ r₁ → c r = 0) ∨
      (∃ r₂, c r₂ = -1 ∧ ∀ r, r ≠ r₂ → c r = 0) ∨
      (∃ r₁ r₂, r₁ ≠ r₂ ∧ c r₁ = 1 ∧ c r₂ = -1 ∧
        ∀ r, r ≠ r₁ → r ≠ r₂ → c r = 0) := by
  have hsingle : ∀ r, c r = 0 ∨ c r = 1 ∨ c r = -1 := fun r ↦ by
    simpa using hsub {r} ⟨r, Finset.mem_singleton_self r⟩
  have hno_two_pos : ∀ r₁ r₂, r₁ ≠ r₂ → c r₁ = 1 → c r₂ ≠ 1 := fun r₁ r₂ hne12 hr₁ hr₂ ↦ by
    have h2 := hsub {r₁, r₂} ⟨r₁, Finset.mem_insert_self _ _⟩
    rw [Finset.sum_pair hne12, hr₁, hr₂] at h2
    omega
  have hno_two_neg : ∀ r₁ r₂, r₁ ≠ r₂ → c r₁ = -1 → c r₂ ≠ -1 := fun r₁ r₂ hne12 hr₁ hr₂ ↦ by
    have h2 := hsub {r₁, r₂} ⟨r₁, Finset.mem_insert_self _ _⟩
    rw [Finset.sum_pair hne12, hr₁, hr₂] at h2
    omega
  have hex : ∃ r₀, c r₀ ≠ 0 := by
    by_contra h0; push Not at h0; exact hne (funext h0)
  rcases hex with ⟨r₀, hr₀⟩
  rcases hsingle r₀ with h0 | h1 | hm1
  · exact False.elim (hr₀ h0)
  · by_cases hall : ∀ r, r ≠ r₀ → c r = 0
    · exact Or.inl ⟨r₀, h1, hall⟩
    · push Not at hall
      rcases hall with ⟨r₂, hr₂0, hcr₂⟩
      have hcr₂m : c r₂ = -1 := by
        rcases hsingle r₂ with h0 | h1' | hm1
        · exact False.elim (hcr₂ h0)
        · exact False.elim (hno_two_pos r₀ r₂ hr₂0.symm h1 h1')
        · exact hm1
      refine Or.inr (Or.inr ⟨r₀, r₂, hr₂0.symm, h1, hcr₂m, fun r hr0 hr2 ↦ ?_⟩)
      rcases hsingle r with h0 | h1' | hm1
      · exact h0
      · exact False.elim (hno_two_pos r₀ r hr0.symm h1 h1')
      · exact False.elim (hno_two_neg r₂ r hr2.symm hcr₂m hm1)
  · by_cases hall : ∀ r, r ≠ r₀ → c r = 0
    · exact Or.inr (Or.inl ⟨r₀, hm1, hall⟩)
    · push Not at hall
      rcases hall with ⟨r₁, hr₁0, hcr₁⟩
      have hcr₁p : c r₁ = 1 := by
        rcases hsingle r₁ with h0 | h1 | hm1'
        · exact False.elim (hcr₁ h0)
        · exact h1
        · exact False.elim (hno_two_neg r₀ r₁ hr₁0.symm hm1 hm1')
      refine Or.inr (Or.inr ⟨r₁, r₀, hr₁0, hcr₁p, hm1, fun r hr1 hr0 ↦ ?_⟩)
      rcases hsingle r with h0 | h1 | hm1'
      · exact h0
      · exact False.elim (hno_two_pos r₁ r hr1.symm hcr₁p h1)
      · exact False.elim (hno_two_neg r₀ r hr0.symm hm1 hm1')

/-- Normalizes column $d$ of a unimodular matrix $A_0 \in \mathrm{GL}(d + 1, \mathbb{Z})$ with
$l_1(A_0 T_{p_1 \dots p_d}) \le k + 2$ into $(0, \dots, 0, 1)^T$ using row permutations and
row-sum replacement, preserving $l_1(A T_{p_1 \dots p_d}) \le k + 2$. -/
theorem exists_normMatrix_l1Size_le_and_col_eq {d : ℕ} (hd : 1 ≤ d) {p : Fin d → ℕ}
    (hpd : 2 ≤ p ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩)
    (A₀ : Matrix.GeneralLinearGroup (Fin (d + 1)) ℤ)
    (hl1 : l1Size (matrixAffineEquiv A₀ 0 '' simplexT p) ≤ ((simplexTK hd p + 2 : ℕ) : ℝ)) :
    ∃ A : Matrix.GeneralLinearGroup (Fin (d + 1)) ℤ,
      l1Size (matrixAffineEquiv A 0 '' simplexT p) ≤ ((simplexTK hd p + 2 : ℕ) : ℝ) ∧
        ∀ r : Fin (d + 1),
          (A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ) r
              (⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ : Fin d).castSucc =
            if r = Fin.last d then 1 else 0 := by
  let dIdx : Fin (d + 1) := (⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ : Fin d).castSucc
  let c : Fin (d + 1) → ℤ := fun r ↦ (A₀ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ) r dIdx
  have hc_ne : c ≠ 0 := by
    intro hc0
    have hmul := congrArg (fun M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ ↦ M dIdx dIdx)
      (Units.inv_mul A₀)
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at hmul
    have h0 : ∑ r : Fin (d + 1),
        ((A₀⁻¹ : Matrix.GeneralLinearGroup (Fin (d + 1)) ℤ) :
          Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ) dIdx r * c r = 0 :=
      Finset.sum_eq_zero fun r _ ↦ by simp [congrFun hc0 r]
    change ∑ r : Fin (d + 1), _ * c r = 1 at hmul
    omega
  have hc_sub : ∀ S : Finset (Fin (d + 1)), S.Nonempty →
      (∑ r ∈ S, c r) = 0 ∨ (∑ r ∈ S, c r) = 1 ∨ (∑ r ∈ S, c r) = -1 := fun S _ ↦ by
    have hw := (dirLatticeWidth_sum_rows_le_l1Size A₀ 0 (simplexT_isBounded p) S).trans hl1
    exact lemma1_entry_mem hd hpd hw
  rcases int_col_cases hc_ne hc_sub with
    ⟨r₁, hr₁, hzero⟩ | ⟨r₂, hr₂, hzero⟩ | ⟨r₁, r₂, hr₁₂, hr₁, hr₂, hzero⟩
  · refine ⟨permMatrixGL (Equiv.swap r₁ (Fin.last d)) * A₀, ?_, fun r ↦ ?_⟩
    · rw [l1Size_permRows _ A₀ 0 (simplexT_isBounded p)]
      exact hl1
    · rw [permMatrixGL_mul_apply]
      by_cases hr : r = Fin.last d
      · simp only [hr, ↓reduceIte, Equiv.swap_apply_right]
        exact hr₁
      · simp only [hr, ↓reduceIte]
        have hsw : Equiv.swap r₁ (Fin.last d) r ≠ r₁ := by
          intro h
          apply hr
          simpa using congrArg (Equiv.swap r₁ (Fin.last d)) h
        exact hzero _ hsw
  · let B := rowReplaceNegSum A₀ r₂
    have hB_col : ∀ r : Fin (d + 1),
        (B : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ) r dIdx = if r = r₂ then 1 else 0 := by
      intro r
      by_cases hr : r = r₂
      · simp only [hr, ↓reduceIte]
        rw [rowReplaceNegSum_apply_self, ← Finset.add_sum_erase _ _ (Finset.mem_univ r₂)]
        have hrest : ∑ s ∈ Finset.univ.erase r₂,
            (A₀ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ) s dIdx = 0 :=
          Finset.sum_eq_zero fun s hs ↦ hzero s (Finset.mem_erase.mp hs).1
        have hr₂' : (A₀ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ) r₂ dIdx = -1 := hr₂
        rw [hrest, hr₂', add_zero]
        norm_num
      · simp only [hr, ↓reduceIte]
        rw [rowReplaceNegSum_apply_of_ne A₀ hr dIdx]
        exact hzero r hr
    refine ⟨permMatrixGL (Equiv.swap r₂ (Fin.last d)) * B, ?_, fun r ↦ ?_⟩
    · rw [l1Size_permRows _ B 0 (simplexT_isBounded p),
        l1Size_rowReplaceNegSum A₀ r₂ 0 (simplexT_isBounded p)]
      exact hl1
    · rw [permMatrixGL_mul_apply, hB_col]
      by_cases hr : r = Fin.last d
      · subst hr; simp
      · have hsw : Equiv.swap r₂ (Fin.last d) r ≠ r₂ := fun h ↦ hr (by
          simpa using congrArg (Equiv.swap r₂ (Fin.last d)) h)
        simp [hr, hsw]
  · let B := rowReplaceNegSum A₀ r₂
    have hB_col : ∀ r : Fin (d + 1),
        (B : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ) r dIdx = if r = r₁ then 1 else 0 := by
      intro r
      by_cases hr : r = r₂
      · simp only [hr, hr₁₂.symm, ↓reduceIte]
        rw [rowReplaceNegSum_apply_self,
          ← Finset.add_sum_erase _ _ (Finset.mem_univ r₂),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hr₁₂, Finset.mem_univ r₁⟩)]
        have hrest : ∑ s ∈ (Finset.univ.erase r₂).erase r₁,
            (A₀ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ) s dIdx = 0 :=
          Finset.sum_eq_zero fun s hs ↦ by
            have hs1 := (Finset.mem_erase.mp hs).1
            have hs2 := (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1
            exact hzero s hs1 hs2
        have hr₁' : (A₀ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ) r₁ dIdx = 1 := hr₁
        have hr₂' : (A₀ : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ) r₂ dIdx = -1 := hr₂
        rw [hrest, hr₁', hr₂', add_zero]
        norm_num
      · rw [rowReplaceNegSum_apply_of_ne A₀ hr dIdx]
        by_cases hr' : r = r₁
        · simp only [hr', ↓reduceIte]
          exact hr₁
        · simp only [hr', ↓reduceIte]
          exact hzero r hr' hr
    refine ⟨permMatrixGL (Equiv.swap r₁ (Fin.last d)) * B, ?_, fun r ↦ ?_⟩
    · rw [l1Size_permRows _ B 0 (simplexT_isBounded p),
        l1Size_rowReplaceNegSum A₀ r₂ 0 (simplexT_isBounded p)]
      exact hl1
    · rw [permMatrixGL_mul_apply, hB_col]
      by_cases hr : r = Fin.last d
      · subst hr; simp
      · have hsw : Equiv.swap r₁ (Fin.last d) r ≠ r₁ := fun h ↦ hr (by
          simpa using congrArg (Equiv.swap r₁ (Fin.last d)) h)
        simp [hr, hsw]

end MatrixNormalization

section ExtremeAndSegmentTransport

/-- Any coordinate vertex $l e_i$ contained in $Q \subseteq l \Delta$ is an extreme point of
$Q$. -/
theorem pi_single_mem_extremePoints_of_subset_smul_coordinateSimplex {ι : Type*} [Fintype ι]
    [DecidableEq ι] {Q : Set (ι → ℝ)} {l : ℝ} (hl : 0 ≤ l)
    (hsub : Q ⊆ l • TauCeti.coordinateSimplex ι) (i : ι) (hmem : Pi.single i l ∈ Q) :
    Pi.single i l ∈ Q.extremePoints ℝ := by
  rw [mem_extremePoints_iff_left]
  refine ⟨hmem, fun a ha b hb hab ↦ ?_⟩
  rcases hab with ⟨u, v, hu, hv, huv, hconv⟩
  have haΔ := (mem_smul_coordinateSimplex_iff hl).mp (hsub ha)
  have hbΔ := (mem_smul_coordinateSimplex_iff hl).mp (hsub hb)
  have hai_le : a i ≤ l := (Finset.single_le_sum (fun j _ ↦ haΔ.1 j) (Finset.mem_univ i)).trans
    haΔ.2
  have hbi_le : b i ≤ l := (Finset.single_le_sum (fun j _ ↦ hbΔ.1 j) (Finset.mem_univ i)).trans
    hbΔ.2
  have hi_eq : u * a i + v * b i = l := by
    have := congrFun hconv i
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same] using this
  have hai_eq : a i = l := by nlinarith
  funext j
  by_cases hji : j = i
  · subst hji; simp [hai_eq]
  · rw [Pi.single_eq_of_ne hji]
    have hpair : a i + a j ≤ ∑ k, a k := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      exact add_le_add le_rfl
        (Finset.single_le_sum (fun k _ ↦ haΔ.1 k) (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩))
    linarith [haΔ.1 j, haΔ.2, hai_eq]

/-- The origin $0$ contained in $Q \subseteq l \Delta$ ($l \ge 0$) is an extreme point of $Q$.
-/
theorem zero_mem_extremePoints_of_subset_smul_coordinateSimplex {ι : Type*} [Fintype ι]
    {Q : Set (ι → ℝ)} {l : ℝ} (hl : 0 ≤ l) (hsub : Q ⊆ l • TauCeti.coordinateSimplex ι)
    (hmem : (0 : ι → ℝ) ∈ Q) :
    (0 : ι → ℝ) ∈ Q.extremePoints ℝ := by
  rw [mem_extremePoints_iff_left]
  refine ⟨hmem, fun a ha b hb hab ↦ ?_⟩
  rcases hab with ⟨u, v, hu, hv, _, hconv⟩
  have haΔ := (mem_smul_coordinateSimplex_iff hl).mp (hsub ha)
  have hbΔ := (mem_smul_coordinateSimplex_iff hl).mp (hsub hb)
  funext j
  have hj : u * a j + v * b j = 0 := by
    have := congrFun hconv j
    simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using this
  dsimp only [Pi.zero_apply]
  nlinarith [haΔ.1 j, hbΔ.1 j]

/-- Unimodular affine equivalences preserve the lattice length of lattice segments. -/
theorem latticeSegmentLength_image_affineEquiv {ι : Type*} [Finite ι]
    {f : (ι → ℝ) ≃ᵃ[ℝ] (ι → ℝ)} (hf : IsUnimodularAffineEquiv f)
    {u v u' v' : ι → ℤ} (hu : f (intCast u) = intCast u') (hv : f (intCast v) = intCast v') :
    latticeSegmentLength u' v' = latticeSegmentLength u v := by
  let _ := Fintype.ofFinite ι
  rw [isUnimodularAffineEquiv_iff] at hf
  let S : Set (ι → ℤ) := {z | intCast z ∈ segment ℝ (intCast u) (intCast v)}
  let T : Set (ι → ℤ) := {w | intCast w ∈ segment ℝ (intCast u') (intCast v')}
  let e : S ≃ T :=
    { toFun := fun ⟨z, hz⟩ ↦ ⟨(hf.1 z).choose, by
        have hmem : f (intCast z) ∈ f.toAffineMap '' segment ℝ (intCast u) (intCast v) :=
          ⟨intCast z, hz, rfl⟩
        rw [image_segment ℝ f.toAffineMap, AffineEquiv.coe_toAffineMap, hu, hv] at hmem
        simpa [T, ← (hf.1 z).choose_spec] using hmem⟩
      invFun := fun ⟨w, hw⟩ ↦ ⟨(hf.2 w).choose, by
        have hmem : f.symm (intCast w) ∈
            f.symm.toAffineMap '' segment ℝ (intCast u') (intCast v') :=
          ⟨intCast w, hw, rfl⟩
        rw [image_segment ℝ f.symm.toAffineMap, AffineEquiv.coe_toAffineMap, ← hu, ← hv,
          AffineEquiv.symm_apply_apply, AffineEquiv.symm_apply_apply] at hmem
        simpa [S, ← (hf.2 w).choose_spec] using hmem⟩
      left_inv := fun ⟨z, _⟩ ↦ by
        refine Subtype.ext (intCast_injective (f.injective ?_))
        dsimp only
        have h1 : f (intCast z) = intCast (hf.1 z).choose := (hf.1 z).choose_spec
        have h2 : f.symm (intCast (hf.1 z).choose) =
            intCast (hf.2 (hf.1 z).choose).choose := (hf.2 (hf.1 z).choose).choose_spec
        calc f (intCast (hf.2 (hf.1 z).choose).choose)
            = f (f.symm (intCast (hf.1 z).choose)) := by rw [← h2]
          _ = intCast (hf.1 z).choose := f.apply_symm_apply _
          _ = f (intCast z) := h1.symm
      right_inv := fun ⟨w, _⟩ ↦ by
        refine Subtype.ext (intCast_injective ?_)
        dsimp only
        have h1 : f.symm (intCast w) = intCast (hf.2 w).choose := (hf.2 w).choose_spec
        have h2 : f (intCast (hf.2 w).choose) =
            intCast (hf.1 (hf.2 w).choose).choose := (hf.1 (hf.2 w).choose).choose_spec
        calc intCast (hf.1 (hf.2 w).choose).choose
            = f (intCast (hf.2 w).choose) := h2.symm
          _ = f (f.symm (intCast w)) := congrArg f h1.symm
          _ = intCast w := f.apply_symm_apply _ }
  rw [latticeSegmentLength_def, latticeSegmentLength_def]
  exact congrArg (· - 1) (Set.ncard_congr' e.symm)

end ExtremeAndSegmentTransport

section DimTwoClassification

/-- Two-dimensional direction uniqueness for $p = (a, a^2)$ and $h = (h_1, h_2, h_3)$:
if $a \ge 1$, $h_2 = 1$, and $\mathrm{w}_h(T_{a, a^2}) \le a$, then
$h = (1 - a, 1, 1 - a)$. -/
theorem dir_eq_of_simplexT_sq_le {a : ℕ} (ha : 1 ≤ a) {h : Fin 3 → ℤ} (hh1 : h 1 = 1)
    (hw : dirLatticeWidth h (simplexT ![a, a ^ 2]) ≤ (a : ℝ)) :
    h = ![1 - (a : ℤ), 1, 1 - (a : ℤ)] := by
  have hwZ : dirLatticeWidth h (simplexT ![a, a ^ 2]) ≤ ((a : ℤ) : ℝ) := by simpa using hw
  rw [dirLatticeWidth_simplexT_le_iff] at hwZ
  have hlast : (Fin.last 2 : Fin 3) = 2 := rfl
  have hapex : simplexTApexDot ![a, a ^ 2] h = h 0 * (a : ℤ) + (a : ℤ) ^ 2 + h 2 := by
    rw [simplexTApexDot_def, Fin.sum_univ_two]
    simp only [Fin.castSucc_zero, Fin.castSucc_one, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, hh1, one_mul, Nat.cast_pow]
    change h 0 * (a : ℤ) + (a : ℤ) ^ 2 + h 2 = _
    rfl
  have h0_lo : 1 - (a : ℤ) ≤ h 0 := by
    have := hwZ.1 1 0
    omega
  have h0_hi : h 0 ≤ 1 - (a : ℤ) := by
    have hsub := hwZ.2.1 2
    rw [hapex] at hsub
    have haZ : (1 : ℤ) ≤ (a : ℤ) := Int.ofNat_le.mpr ha
    nlinarith
  have h0_eq : h 0 = 1 - (a : ℤ) := le_antisymm h0_hi h0_lo
  have h2_lo : 1 - (a : ℤ) ≤ h 2 := by
    have := hwZ.1 1 2
    omega
  have h2_hi : h 2 ≤ 1 - (a : ℤ) := by
    have hsub := hwZ.2.1 0
    rw [hapex, h0_eq] at hsub
    linarith
  have h2_eq : h 2 = 1 - (a : ℤ) := le_antisymm h2_hi h2_lo
  ext i
  fin_cases i <;> simp [h0_eq, hh1, h2_eq]

/-- Two-dimensional sub-width direction constraint for $p = (a, a^2 - a)$ ($a \ge 2$) and
$h = (h_1, h_2, h_3) \in \mathbb{Z}^3$: if $h_2 = 0$ and $\mathrm{w}_h(T_{a, a^2 - a}) < a$, then
$h_1 = 0$. -/
theorem coord_zero_of_simplexT_sq_sub_lt {a : ℕ} (ha : 2 ≤ a) {h : Fin 3 → ℤ} (hh1 : h 1 = 0)
    (hw : dirLatticeWidth h (simplexT ![a, a ^ 2 - a]) < (a : ℝ)) : h 0 = 0 := by
  have hapex : simplexTApexDot ![a, a ^ 2 - a] h = h 0 * (a : ℤ) + h 2 := by
    rw [simplexTApexDot_def, Fin.sum_univ_two]
    simp only [Fin.castSucc_zero, Fin.castSucc_one, Fin.isValue, Matrix.cons_val_zero,
      hh1, zero_mul, add_zero]
    change h 0 * (a : ℤ) + h 2 = _
    rfl
  have hlt1 : ((simplexTApexDot ![a, a ^ 2 - a] h - h 2 : ℤ) : ℝ) < (a : ℝ) :=
    (apexDot_sub_le_dirLatticeWidth_simplexT ![a, a ^ 2 - a] h 2).trans_lt hw
  have hlt2 : ((h 2 - simplexTApexDot ![a, a ^ 2 - a] h : ℤ) : ℝ) < (a : ℝ) :=
    (sub_apexDot_le_dirLatticeWidth_simplexT ![a, a ^ 2 - a] h 2).trans_lt hw
  have hz1 : h 0 * (a : ℤ) < (a : ℤ) := by
    have : ((h 0 * (a : ℤ) : ℤ) : ℝ) < ((a : ℤ) : ℝ) := by
      simpa [hapex] using hlt1
    exact Int.cast_lt.mp this
  have hz2 : -(h 0 * (a : ℤ)) < (a : ℤ) := by
    have : ((-(h 0 * (a : ℤ)) : ℤ) : ℝ) < ((a : ℤ) : ℝ) := by
      simpa [hapex] using hlt2
    exact Int.cast_lt.mp this
  have haZ : (2 : ℤ) ≤ (a : ℤ) := Int.ofNat_le.mpr ha
  nlinarith

end DimTwoClassification

end Papers.arxiv_2209_00712
