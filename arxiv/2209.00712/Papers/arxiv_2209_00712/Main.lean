module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdulrahman Alajmi, Sayok Chakravarty,
   Zachary Kaplan, Jenya Soprunova, "Lattice Size in Higher Dimension", arXiv:2209.00712 (v1),
   https://arxiv.org/abs/2209.00712, DOI: https://doi.org/10.2140/involve.2024.17.153. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_00712.SimplexGeometry
public import Papers.arxiv_2209_00712.LowerBoundLemmas
public import Papers.arxiv_2209_00712.UpperBound

/-!
# Main Lattice-Size Theorems for $T_{p_1 \dots p_d}$

Complete formalization of the main exact formulas for both the simplex lattice size
$\mathrm{ls}_\Delta(T_{p_1 \dots p_d})$ in dimension $d \ge 2$ and the unit-cube lattice size
$\mathrm{ls}_\square(T_{p_1 \dots p_d})$ in dimension $d \ge 1$, together with the simultaneous
attainment matrix observation, proved under standard Lean axioms. (The $d = 1$ simplex formula,
source discrepancy disproofs, and intended-domain witnesses live in
`Papers.arxiv_2209_00712.ErrataAndWitnesses`.)

## Main declarations

- `Papers.arxiv_2209_00712.latticeSizeCube_simplexT_eq`: exact unit-cube lattice size
  $\mathrm{ls}_\square(T_{p_1 \dots p_d}) = \lfloor (p_d - 2) / (\alpha + 1) \rfloor + 2$
  for $d \ge 1$, $p_d \ge 2$, and $p_d \ge \alpha^2 - \alpha$.
- `Papers.arxiv_2209_00712.latticeSizeSimplex_simplexT_eq`: exact simplex lattice size
  $\mathrm{ls}_\Delta(T_{p_1 \dots p_d}) = \lfloor (p_d - 2) / (\alpha + 1) \rfloor + 3$
  for $d \ge 2$, $p_i > 0$, $p_d \ge 2$, and $p_d \ge \alpha^2 - \alpha$.
- `Papers.arxiv_2209_00712.exists_matrix_simultaneous_latticeSize_simplexT`: simultaneous
  attainment of $\mathrm{ls}_\Delta(T_{p_1 \dots p_d})$ and
  $\mathrm{ls}_\square(T_{p_1 \dots p_d})$ by the explicit unimodular matrix
  `Papers.arxiv_2209_00712.upperBoundMatrix`.

## Source correspondence

- `arXiv:2209.00712v1` (`main.tex`):
  - Theorem `T:Main1` (lines 411–470): `Papers.arxiv_2209_00712.latticeSizeSimplex_simplexT_eq`
    (with the repaired explicit hypothesis $d \ge 2$).
  - Theorem `T:Main2` (lines 474–486): `Papers.arxiv_2209_00712.latticeSizeCube_simplexT_eq`
    (generalizing the source statement by holding for all $d \ge 1$ and omitting the unused
    positivity assumption on $p_1, \dots, p_d$).
  - Remark following `T:Main2` (line 488):
    `Papers.arxiv_2209_00712.exists_matrix_simultaneous_latticeSize_simplexT`.

## Formalization Notes

- `T:Main1` (lines 411–414) omits the dimension requirement $d \ge 2$; see
  `Papers.arxiv_2209_00712.erratum_main1_dim_one` and
  `Papers.arxiv_2209_00712.latticeSizeSimplex_simplexT_finOne` in
  `Papers.arxiv_2209_00712.ErrataAndWitnesses`.
-/

public section

namespace Papers.arxiv_2209_00712

open LatticePolytope
open scoped Matrix Pointwise

section PrivateHelpers

private lemma latticeSegmentLength_symm {ι : Type*} [Finite ι] (u v : ι → ℤ) :
    latticeSegmentLength u v = latticeSegmentLength v u := by
  let _ := Fintype.ofFinite ι
  simp only [latticeSegmentLength_eq_gcd]
  exact Finset.gcd_congr rfl fun i _ ↦ by rw [← Int.natAbs_neg, neg_sub]

private lemma latticeSegmentLength_zero_pi_single_nat {ι : Type*} [Finite ι] [DecidableEq ι]
    (j : ι) (m : ℕ) :
    latticeSegmentLength (0 : ι → ℤ) (Pi.single j (m : ℤ)) = m := by
  let _ := Fintype.ofFinite ι
  rw [latticeSegmentLength_eq_gcd]
  refine Nat.dvd_antisymm ?_ (Finset.dvd_gcd fun i _ ↦ ?_)
  · simpa using Finset.gcd_dvd (f := fun i ↦
      (Pi.single (M := fun _ ↦ ℤ) j (m : ℤ) i - (0 : ι → ℤ) i).natAbs) (Finset.mem_univ j)
  · by_cases hij : i = j <;> simp [hij]

private lemma simplexTVertexInt_pair_eq_of_latticeSegmentLength_ge_two {d : ℕ} {p : Fin d → ℕ}
    {u v : Fin (d + 1) → ℤ} (hu : u ∈ simplexTVertexInt p) (hv : v ∈ simplexTVertexInt p)
    (huv : u ≠ v) (hlen : 2 ≤ latticeSegmentLength u v) :
    ((u = Pi.single (Fin.last d) (1 : ℤ) ∧ v = simplexTApexInt p) ∨
        (u = simplexTApexInt p ∧ v = Pi.single (Fin.last d) (1 : ℤ))) ∧
      latticeSegmentLength u v = Finset.univ.gcd p := by
  have hdecomp : ∀ k : Fin (d + 1), k = Fin.last d ∨ ∃ i : Fin d, k = i.castSucc :=
    Fin.lastCases (Or.inl rfl) fun i ↦ Or.inr ⟨i, rfl⟩
  rw [mem_simplexTVertexInt_iff] at hu hv
  rcases hu with rfl | ⟨j, rfl⟩ <;> rcases hv with rfl | ⟨j', rfl⟩
  · exact False.elim (huv rfl)
  · rcases hdecomp j' with rfl | ⟨i, rfl⟩
    · exact ⟨Or.inr ⟨rfl, rfl⟩,
        (latticeSegmentLength_symm _ _).trans (latticeSegmentLength_pi_single_last_apex p)⟩
    · have h1 : latticeSegmentLength (simplexTApexInt p) (Pi.single i.castSucc (1 : ℤ)) = 1 :=
        (latticeSegmentLength_symm _ _).trans (latticeSegmentLength_pi_single_castSucc_apex p i)
      omega
  · rcases hdecomp j with rfl | ⟨i, rfl⟩
    · exact ⟨Or.inl ⟨rfl, rfl⟩, latticeSegmentLength_pi_single_last_apex p⟩
    · have h1 := latticeSegmentLength_pi_single_castSucc_apex p i
      omega
  · have hjj : j ≠ j' := fun h ↦ huv (congrArg (fun k ↦ Pi.single k (1 : ℤ)) h)
    have h1 := latticeSegmentLength_pi_single_eq_one hjj
    omega

private lemma exists_normMatrix_vadd_subset_of_latticeSizeSimplex_le {d : ℕ} (hd : 1 ≤ d)
    {p : Fin d → ℕ} (hpd : 2 ≤ p ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩)
    (hls : latticeSizeSimplex (simplexT p) ≤ simplexTK hd p + 2) :
    ∃ (A : Matrix.GeneralLinearGroup (Fin (d + 1)) ℤ) (v : Fin (d + 1) → ℤ),
      matrixAffineEquiv A v '' simplexT p ⊆
        ((simplexTK hd p + 2 : ℕ) : ℝ) • TauCeti.coordinateSimplex (Fin (d + 1)) ∧
      (∀ r : Fin (d + 1),
        (A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ) r
            (⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ : Fin d).castSucc =
          if r = Fin.last d then 1 else 0) := by
  obtain ⟨A₀, hA₀⟩ := exists_matrix_l1Size_eq_latticeSizeSimplex
    (simplexT_isLatticePolytope p) (simplexT_nonempty p)
  have hl1₀ :
      l1Size (matrixAffineEquiv A₀ 0 '' simplexT p) ≤ ((simplexTK hd p + 2 : ℕ) : ℝ) := by
    rw [hA₀]
    exact_mod_cast hls
  obtain ⟨A, hl1A, hcol⟩ := exists_normMatrix_l1Size_le_and_col_eq hd hpd A₀ hl1₀
  have hP₀ := (simplexT_isLatticePolytope p).image_affineEquiv
    (isUnimodularAffineEquiv_matrixAffineEquiv A 0)
  obtain ⟨v, hv⟩ := exists_vadd_subset_l1Size_smul_coordinateSimplex hP₀
    ((simplexT_nonempty p).image _)
  refine ⟨A, v, ?_, hcol⟩
  rintro _ ⟨x, hx, rfl⟩
  have hmem : intCast v +ᵥ matrixAffineEquiv A 0 x ∈
      l1Size (matrixAffineEquiv A 0 '' simplexT p) • TauCeti.coordinateSimplex (Fin (d + 1)) :=
    hv (Set.mem_vadd_set.mpr ⟨_, ⟨x, hx, rfl⟩, rfl⟩)
  have heq : matrixAffineEquiv A v x = intCast v +ᵥ matrixAffineEquiv A 0 x := by
    ext i
    simp [matrixAffineEquiv_apply, vadd_eq_add, intCast_apply, add_comm]
  rw [heq]
  have hΔ := (mem_smul_coordinateSimplex_iff (l1Size_nonneg hP₀.isBounded)).mp hmem
  exact (mem_smul_coordinateSimplex_iff (Nat.cast_nonneg _)).mpr ⟨hΔ.1, hΔ.2.trans hl1A⟩

private lemma simplexT_extremePoints_pullback_eq {d : ℕ} {p : Fin d → ℕ} (hp : p ≠ 0)
    (A : Matrix.GeneralLinearGroup (Fin (d + 1)) ℤ) (v w : Fin (d + 1) → ℤ)
    (hw : intCast w ∈ (matrixAffineEquiv A v '' simplexT p).extremePoints ℝ) :
    ∃ u ∈ simplexTVertexInt p, matrixAffineEquiv A v (intCast u) = intCast w := by
  let f := matrixAffineEquiv A v
  change intCast w ∈ (f '' simplexT p).extremePoints ℝ at hw
  rw [← affineEquiv_image_extremePoints f (simplexT p)] at hw
  rcases hw with ⟨y, hy, hyw⟩
  rw [extremePoints_simplexT_of_ne_zero hp] at hy
  rcases hy with ⟨u, hu, rfl⟩
  exact ⟨u, hu, hyw⟩

private lemma simplexT_fin2_sq_false {a : ℕ} (ha : 2 ≤ a)
    (hls : latticeSizeSimplex (simplexT ![a, a ^ 2]) ≤ a) : False := by
  have hpd :
      2 ≤ (![a, a ^ 2] : Fin 2 → ℕ) ⟨2 - 1, Nat.sub_lt (by omega) zero_lt_one⟩ := by
    simpa using (by nlinarith : 2 ≤ a ^ 2)
  have hk : simplexTK (by omega : 1 ≤ 2) ![a, a ^ 2] + 2 = a := by
    rw [simplexTK_def, simplexTAlpha_two]
    have h2 : 2 ≤ a ^ 2 := by nlinarith
    have hnum : a ^ 2 - 2 = (a + 1) * (a - 2) + a := by
      zify [ha, h2]
      ring
    change (a ^ 2 - 2) / (a + 1) + 2 = a
    rw [hnum, Nat.mul_add_div (Nat.succ_pos a), Nat.div_eq_of_lt (by omega), add_zero]
    omega
  have hls' : latticeSizeSimplex (simplexT ![a, a ^ 2]) ≤
      simplexTK (by omega : 1 ≤ 2) ![a, a ^ 2] + 2 := by
    omega
  obtain ⟨A, v, hsub, hcol⟩ :=
    exists_normMatrix_vadd_subset_of_latticeSizeSimplex_le (by omega : 1 ≤ 2) hpd hls'
  have hl1 : l1Size (matrixAffineEquiv A v '' simplexT ![a, a ^ 2]) ≤ (a : ℝ) := by
    have h := l1Size_le_of_subset_smul_coordinateSimplex ((simplexT_nonempty _).image _)
      (Nat.cast_nonneg _) hsub
    simpa [hk] using h
  let h₂ : Fin 3 → ℤ := fun j ↦ (A : Matrix (Fin 3) (Fin 3) ℤ) 2 j
  have hh₂_1 : h₂ 1 = 1 := by simpa [h₂] using hcol 2
  have hw₂ : dirLatticeWidth h₂ (simplexT ![a, a ^ 2]) ≤ (a : ℝ) :=
    (dirLatticeWidth_row_le_l1Size A v (simplexT_isBounded _) 2).trans hl1
  have h₂_eq := dir_eq_of_simplexT_sq_le (by omega) hh₂_1 hw₂
  let h₀₂ : Fin 3 → ℤ := fun j ↦ ∑ r ∈ ({0, 2} : Finset (Fin 3)),
    (A : Matrix (Fin 3) (Fin 3) ℤ) r j
  have hh₀₂_1 : h₀₂ 1 = 1 := by
    simp only [h₀₂, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2)]
    have h0 := hcol 0
    have h2 := hcol 2
    change (A : Matrix (Fin 3) (Fin 3) ℤ) 0 1 = 0 at h0
    change (A : Matrix (Fin 3) (Fin 3) ℤ) 2 1 = 1 at h2
    omega
  have hw₀₂ : dirLatticeWidth h₀₂ (simplexT ![a, a ^ 2]) ≤ (a : ℝ) :=
    (dirLatticeWidth_sum_rows_le_l1Size A v (simplexT_isBounded _) {0, 2}).trans hl1
  have h₀₂_eq := dir_eq_of_simplexT_sq_le (by omega) hh₀₂_1 hw₀₂
  have hrow0 : (fun j ↦ (A : Matrix (Fin 3) (Fin 3) ℤ) 0 j) = 0 := by
    funext j
    have he := congrFun (h₀₂_eq.trans h₂_eq.symm) j
    simp only [h₀₂, h₂, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2), Pi.zero_apply] at he ⊢
    omega
  exact (isPrimitiveVec_row_of_gl A 0).ne_zero hrow0

private lemma simplexT_fin2_sq_sub_false {a : ℕ} (ha : 2 ≤ a)
    (hls : latticeSizeSimplex (simplexT ![a, a ^ 2 - a]) ≤ a) : False := by
  have hpd :
      2 ≤ (![a, a ^ 2 - a] : Fin 2 → ℕ) ⟨2 - 1, Nat.sub_lt (by omega) zero_lt_one⟩ := by
    have : a ≤ a ^ 2 := by nlinarith
    change 2 ≤ a ^ 2 - a
    zify [this]
    nlinarith
  have hk : simplexTK (by omega : 1 ≤ 2) ![a, a ^ 2 - a] + 2 = a := by
    rw [simplexTK_def, simplexTAlpha_two]
    have hle : a ≤ a ^ 2 := by nlinarith
    have h2le : 2 ≤ a ^ 2 - a := by zify [hle]; nlinarith
    have hnum : a ^ 2 - a - 2 = (a - 2) * (a + 1) := by
      zify [ha, hle, h2le]
      ring
    change (a ^ 2 - a - 2) / (a + 1) + 2 = a
    rw [hnum, Nat.mul_div_cancel _ (Nat.succ_pos a)]
    omega
  have hls' : latticeSizeSimplex (simplexT ![a, a ^ 2 - a]) ≤
      simplexTK (by omega : 1 ≤ 2) ![a, a ^ 2 - a] + 2 := by
    omega
  obtain ⟨A, v, hsub, hcol⟩ :=
    exists_normMatrix_vadd_subset_of_latticeSizeSimplex_le (by omega : 1 ≤ 2) hpd hls'
  have hsub_a : matrixAffineEquiv A v '' simplexT ![a, a ^ 2 - a] ⊆
      (a : ℝ) • TauCeti.coordinateSimplex (Fin 3) := by
    simpa [hk] using hsub
  have hl1 : l1Size (matrixAffineEquiv A v '' simplexT ![a, a ^ 2 - a]) ≤ (a : ℝ) :=
    l1Size_le_of_subset_smul_coordinateSimplex ((simplexT_nonempty _).image _)
      (Nat.cast_nonneg _) hsub_a
  have hbdd := simplexT_isBounded ![a, a ^ 2 - a]
  have hQ_cpct : IsCompact (matrixAffineEquiv A v '' simplexT ![a, a ^ 2 - a]) :=
    ((simplexT_isLatticePolytope _).image_affineEquiv
      (isUnimodularAffineEquiv_matrixAffineEquiv A v)).isCompact
  have hQ_ne := (simplexT_nonempty ![a, a ^ 2 - a]).image (matrixAffineEquiv A v)
  have hcol' : ∀ r : Fin 3, (A : Matrix (Fin 3) (Fin 3) ℤ) r 1 = if r = 2 then 1 else 0 :=
    fun r ↦ by simpa using hcol r
  have hex_r : ∃ r₀ : Fin 3, r₀ ≠ 2 ∧
      dirLatticeWidth (fun j ↦ (A : Matrix (Fin 3) (Fin 3) ℤ) r₀ j)
        (simplexT ![a, a ^ 2 - a]) = (a : ℝ) := by
    by_contra hlt_all
    push Not at hlt_all
    have hlt0 : dirLatticeWidth (fun j ↦ (A : Matrix (Fin 3) (Fin 3) ℤ) 0 j)
        (simplexT ![a, a ^ 2 - a]) < (a : ℝ) :=
      lt_of_le_of_ne ((dirLatticeWidth_row_le_l1Size A v hbdd 0).trans hl1) (hlt_all 0 (by decide))
    have hlt1 : dirLatticeWidth (fun j ↦ (A : Matrix (Fin 3) (Fin 3) ℤ) 1 j)
        (simplexT ![a, a ^ 2 - a]) < (a : ℝ) :=
      lt_of_le_of_ne ((dirLatticeWidth_row_le_l1Size A v hbdd 1).trans hl1) (hlt_all 1 (by decide))
    have h01 : (A : Matrix (Fin 3) (Fin 3) ℤ) 0 1 = 0 := hcol' 0
    have h11 : (A : Matrix (Fin 3) (Fin 3) ℤ) 1 1 = 0 := hcol' 1
    have h00 := coord_zero_of_simplexT_sq_sub_lt ha h01 hlt0
    have h10 := coord_zero_of_simplexT_sq_sub_lt ha h11 hlt1
    have hmul00 : (A : Matrix (Fin 3) (Fin 3) ℤ) 0 2 *
        ((A⁻¹ : Matrix.GeneralLinearGroup (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ) 2 0 = 1 := by
      have h := congrFun (congrFun (Units.mul_inv A) 0) 0
      rw [Matrix.mul_apply, Fin.sum_univ_three, h00, h01, zero_mul, zero_mul, zero_add, zero_add,
        Matrix.one_apply_eq] at h
      exact h
    have hmul01 : (A : Matrix (Fin 3) (Fin 3) ℤ) 0 2 *
        ((A⁻¹ : Matrix.GeneralLinearGroup (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ) 2 1 = 0 := by
      have h := congrFun (congrFun (Units.mul_inv A) 0) 1
      rw [Matrix.mul_apply, Fin.sum_univ_three, h00, h01, zero_mul, zero_mul, zero_add, zero_add,
        Matrix.one_apply_ne (by decide : (0 : Fin 3) ≠ 1)] at h
      exact h
    have hmul11 : (A : Matrix (Fin 3) (Fin 3) ℤ) 1 2 *
        ((A⁻¹ : Matrix.GeneralLinearGroup (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ) 2 1 = 1 := by
      have h := congrFun (congrFun (Units.mul_inv A) 1) 1
      rw [Matrix.mul_apply, Fin.sum_univ_three, h10, h11, zero_mul, zero_mul, zero_add, zero_add,
        Matrix.one_apply_eq] at h
      exact h
    have hA02_ne : (A : Matrix (Fin 3) (Fin 3) ℤ) 0 2 ≠ 0 := fun h ↦ by simp [h] at hmul00
    have hinv21 : ((A⁻¹ : Matrix.GeneralLinearGroup (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ) 2 1 =
        0 :=
      (mul_eq_zero.mp hmul01).resolve_left hA02_ne
    simp [hinv21] at hmul11
  rcases hex_r with ⟨r₀, hr₀, hwr₀⟩
  have hQ_r₀ : dirLatticeWidth (Pi.single r₀ (1 : ℤ))
      (matrixAffineEquiv A v '' simplexT ![a, a ^ 2 - a]) = (a : ℝ) := by
    rw [dirLatticeWidth_pi_single_matrixAffineEquiv A v hbdd r₀, hwr₀]
  have hQ_2 : dirLatticeWidth (Pi.single (2 : Fin 3) (1 : ℤ))
      (matrixAffineEquiv A v '' simplexT ![a, a ^ 2 - a]) = (a : ℝ) := by
    rw [dirLatticeWidth_pi_single_matrixAffineEquiv A v hbdd 2]
    have hw2 := lemma2_dirLatticeWidth_eq (by omega : 1 ≤ 2) hpd
      (Or.inl (by simpa using hcol' 2))
      ((dirLatticeWidth_row_le_l1Size A v hbdd 2).trans (by simpa [hk] using hl1))
    simpa [hk] using hw2
  have hQ_ones : dirLatticeWidth (fun _ : Fin 3 ↦ (1 : ℤ))
      (matrixAffineEquiv A v '' simplexT ![a, a ^ 2 - a]) = (a : ℝ) := by
    rw [dirLatticeWidth_matrixAffineEquiv _ A v hbdd]
    have htr : (A : Matrix (Fin 3) (Fin 3) ℤ)ᵀ *ᵥ (fun _ ↦ (1 : ℤ)) =
        fun j ↦ ∑ r ∈ (Finset.univ : Finset (Fin 3)), (A : Matrix (Fin 3) (Fin 3) ℤ) r j := by
      funext j; simp [Matrix.mulVec, dotProduct]
    rw [htr]
    have hle : dirLatticeWidth (fun j ↦ ∑ r : Fin 3, (A : Matrix (Fin 3) (Fin 3) ℤ) r j)
        (simplexT ![a, a ^ 2 - a]) ≤
        ((simplexTK (by omega : 1 ≤ 2) ![a, a ^ 2 - a] + 2 : ℕ) : ℝ) := by
      have h := (dirLatticeWidth_sum_rows_le_l1Size A v hbdd Finset.univ).trans hl1
      simpa [hk] using h
    have hcol_sum : (∑ r : Fin 3, (A : Matrix (Fin 3) (Fin 3) ℤ) r 1) = 1 := by
      rw [Fin.sum_univ_three, hcol' 0, hcol' 1, hcol' 2]
      norm_num
    have hw_ones := lemma2_dirLatticeWidth_eq (by omega : 1 ≤ 2) hpd
      (h := fun j ↦ ∑ r : Fin 3, (A : Matrix (Fin 3) (Fin 3) ℤ) r j)
      (Or.inl (by simpa using hcol_sum)) hle
    simpa [hk] using hw_ones
  have hex0 : (0 : Fin 3 → ℝ) ∈
      (matrixAffineEquiv A v '' simplexT ![a, a ^ 2 - a]).extremePoints ℝ :=
    zero_mem_extremePoints_of_subset_smul_coordinateSimplex (Nat.cast_nonneg a) hsub_a
      (zero_mem_of_subset_smul_coordinateSimplex_of_dirLatticeWidth_ones_eq hQ_cpct hQ_ne
        (Nat.cast_nonneg a) hsub_a hQ_ones)
  have hex_r₀ : Pi.single r₀ (a : ℝ) ∈
      (matrixAffineEquiv A v '' simplexT ![a, a ^ 2 - a]).extremePoints ℝ :=
    pi_single_mem_extremePoints_of_subset_smul_coordinateSimplex (Nat.cast_nonneg a) hsub_a r₀
      (pi_single_mem_of_subset_smul_coordinateSimplex_of_dirLatticeWidth_eq hQ_cpct hQ_ne
        (Nat.cast_nonneg a) hsub_a r₀ hQ_r₀)
  have hex_2 : Pi.single (2 : Fin 3) (a : ℝ) ∈
      (matrixAffineEquiv A v '' simplexT ![a, a ^ 2 - a]).extremePoints ℝ :=
    pi_single_mem_extremePoints_of_subset_smul_coordinateSimplex (Nat.cast_nonneg a) hsub_a 2
      (pi_single_mem_of_subset_smul_coordinateSimplex_of_dirLatticeWidth_eq hQ_cpct hQ_ne
        (Nat.cast_nonneg a) hsub_a 2 hQ_2)
  have hp_ne0 : (![a, a ^ 2 - a] : Fin 2 → ℕ) ≠ 0 := fun h ↦ by
    have := congrFun h 0; simp at this; omega
  have hcast_single : ∀ j : Fin 3, intCast (Pi.single j (a : ℤ)) = Pi.single j (a : ℝ) := by
    intro j; funext i; by_cases hij : i = j <;> simp [intCast_apply, hij]
  obtain ⟨z₀, hz₀, hfz₀⟩ := simplexT_extremePoints_pullback_eq hp_ne0 A v 0
    (by simpa [intCast_zero] using hex0)
  obtain ⟨z₁, hz₁, hfz₁⟩ := simplexT_extremePoints_pullback_eq hp_ne0 A v (Pi.single r₀ (a : ℤ))
    (by simpa [hcast_single r₀] using hex_r₀)
  obtain ⟨z₂, hz₂, hfz₂⟩ := simplexT_extremePoints_pullback_eq hp_ne0 A v (Pi.single 2 (a : ℤ))
    (by simpa [hcast_single 2] using hex_2)
  have hf_unim := isUnimodularAffineEquiv_matrixAffineEquiv A v
  have hz₀₁_ne : z₀ ≠ z₁ := fun h ↦ by
    have h0 := congrFun (hfz₀.symm.trans ((congrArg (matrixAffineEquiv A v)
      (congrArg intCast h)).trans hfz₁)) r₀
    simp only [intCast_apply, Pi.zero_apply, Pi.single_eq_same, Int.cast_zero,
      Int.cast_natCast] at h0
    have : (0 : ℤ) = (a : ℤ) := by exact_mod_cast h0
    omega
  have hz₀₂_ne : z₀ ≠ z₂ := fun h ↦ by
    have h0 := congrFun (hfz₀.symm.trans ((congrArg (matrixAffineEquiv A v)
      (congrArg intCast h)).trans hfz₂)) 2
    simp only [intCast_apply, Pi.zero_apply, Pi.single_eq_same, Int.cast_zero,
      Int.cast_natCast] at h0
    have : (0 : ℤ) = (a : ℤ) := by exact_mod_cast h0
    omega
  have hz₁₂_ne : z₁ ≠ z₂ := fun h ↦ by
    have h0 := congrFun (hfz₁.symm.trans ((congrArg (matrixAffineEquiv A v)
      (congrArg intCast h)).trans hfz₂)) 2
    simp only [intCast_apply, Pi.single_eq_of_ne hr₀.symm, Pi.single_eq_same, Int.cast_zero,
      Int.cast_natCast] at h0
    have : (0 : ℤ) = (a : ℤ) := by exact_mod_cast h0
    omega
  have hlen₀₁ : latticeSegmentLength z₀ z₁ = a := by
    rw [← latticeSegmentLength_image_affineEquiv hf_unim hfz₀ hfz₁]
    exact latticeSegmentLength_zero_pi_single_nat r₀ a
  have hlen₀₂ : latticeSegmentLength z₀ z₂ = a := by
    rw [← latticeSegmentLength_image_affineEquiv hf_unim hfz₀ hfz₂]
    exact latticeSegmentLength_zero_pi_single_nat 2 a
  have hc01 := (simplexTVertexInt_pair_eq_of_latticeSegmentLength_ge_two hz₀ hz₁ hz₀₁_ne
    (hlen₀₁ ▸ ha)).1
  have hc02 := (simplexTVertexInt_pair_eq_of_latticeSegmentLength_ge_two hz₀ hz₂ hz₀₂_ne
    (hlen₀₂ ▸ ha)).1
  have hfalse : Pi.single (Fin.last 2) (1 : ℤ) = simplexTApexInt ![a, a ^ 2 - a] → False :=
    fun h ↦ by
      have h0 := congrFun h (0 : Fin 2).castSucc
      rw [Pi.single_eq_of_ne (Fin.castSucc_ne_last 0), simplexTApexInt_castSucc] at h0
      simp only [Matrix.cons_val_zero] at h0
      omega
  rcases hc01 with ⟨hz0, hz1⟩ | ⟨hz0, hz1⟩ <;> rcases hc02 with ⟨hz0', hz2⟩ | ⟨hz0', hz2⟩
  · exact hz₁₂_ne (hz1.trans hz2.symm)
  · exact hfalse (hz0.symm.trans hz0')
  · exact hfalse (hz0'.symm.trans hz0)
  · exact hz₁₂_ne (hz1.trans hz2.symm)

private lemma simplexT_fin2_false {d : ℕ} (hd2 : d = 2) {p : Fin d → ℕ}
    (hpd : 2 ≤ p ⟨d - 1, Nat.sub_lt (by omega) zero_lt_one⟩)
    (halpha : simplexTAlpha p ^ 2 - simplexTAlpha p ≤
      p ⟨d - 1, Nat.sub_lt (by omega) zero_lt_one⟩)
    (hp0_eq : p ⟨0, by omega⟩ = simplexTK (by omega) p + 2)
    (hdvd : p ⟨0, by omega⟩ ∣ p ⟨d - 1, Nat.sub_lt (by omega) zero_lt_one⟩)
    (hls : latticeSizeSimplex (simplexT p) ≤ simplexTK (by omega) p + 2) : False := by
  subst hd2
  let a := p 0
  let b := p 1
  have hp0' : a = simplexTK (by omega : 1 ≤ 2) p + 2 := hp0_eq
  have ha : 2 ≤ a := by omega
  have ha1 : 1 ≤ a := by omega
  have hp_eq : p = ![a, b] := by
    ext i
    fin_cases i <;> rfl
  have hk : simplexTK (by omega : 1 ≤ 2) p = a - 2 := by omega
  have hb_lt : b < (a - 1) * (a + 1) + 2 := by
    have hlt := lt_simplexTK_succ_mul_add_two (by omega : 1 ≤ 2) hpd
    rw [hk, simplexTAlpha_two] at hlt
    have hk_eq : a - 2 + 1 = a - 1 := by omega
    rwa [hk_eq] at hlt
  have hb_le : b ≤ a ^ 2 := by
    have h1 : 1 ≤ a ^ 2 := by nlinarith
    have hmul : (a - 1) * (a + 1) + 2 = a ^ 2 + 1 := by
      zify [ha1, h1]
      ring
    omega
  have hb_ge : a ^ 2 - a ≤ b := by
    simpa [a, b, simplexTAlpha_two] using halpha
  have hdvd' : a ∣ b := hdvd
  rcases hdvd' with ⟨m, hm⟩
  have ha_le_sq : a ≤ a ^ 2 := by nlinarith
  have hmul_le : a * m ≤ a * a := by
    have : a * a = a ^ 2 := by ring
    omega
  have hmul_ge : a * (a - 1) ≤ a * m := by
    have : a * (a - 1) = a ^ 2 - a := by
      zify [ha1, ha_le_sq]
      ring
    omega
  have hm_le : m ≤ a := Nat.le_of_mul_le_mul_left hmul_le (by omega)
  have hm_ge : a - 1 ≤ m := Nat.le_of_mul_le_mul_left hmul_ge (by omega)
  have hls_a : latticeSizeSimplex (simplexT p) ≤ a := by omega
  rcases (by omega : m = a ∨ m = a - 1) with rfl | rfl
  · have hbeq : b = a ^ 2 := by rw [hm]; ring
    rw [hp_eq, hbeq] at hls_a
    exact simplexT_fin2_sq_false ha hls_a
  · have hbeq : b = a ^ 2 - a := by
      rw [hm]
      zify [ha1, ha_le_sq]
      ring
    rw [hp_eq, hbeq] at hls_a
    exact simplexT_fin2_sq_sub_false ha hls_a

end PrivateHelpers

section MainTheorems

/-- **Theorem `T:Main2`**: For $d \ge 1$, $p_d \ge 2$, and $p_d \ge \alpha^2 - \alpha$, the
unit-cube lattice size of $T_{p_1 \dots p_d}$ is
$\mathrm{ls}_\square(T_{p_1 \dots p_d}) = \lfloor (p_d - 2)/(\alpha + 1) \rfloor + 2$.
This generalizes the source statement by holding for all $d \ge 1$ and omitting the unused
positivity assumption on $p_1, \dots, p_d$. -/
theorem latticeSizeCube_simplexT_eq {d : ℕ} (hd : 1 ≤ d) {p : Fin d → ℕ}
    (hpd : 2 ≤ p ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩)
    (halpha : simplexTAlpha p ^ 2 - simplexTAlpha p ≤
      p ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩) :
    latticeSizeCube (simplexT p) = simplexTK hd p + 2 := by
  refine le_antisymm (latticeSizeCube_simplexT_le hd hpd halpha) ?_
  refine le_latticeSizeCube_of_forall_matrix
    (simplexT_isBounded p) (simplexTK hd p + 2) fun A ↦ ?_
  by_contra hlt
  push Not at hlt
  let dIdx : Fin (d + 1) := (⟨d - 1, Nat.sub_lt hd zero_lt_one⟩ : Fin d).castSucc
  have hcol0 : ∀ i : Fin (d + 1), (A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ) i dIdx = 0 :=
    fun i ↦ entry_eq_zero_of_dirLatticeWidth_lt hd hpd (hlt i)
  have hmul := congrFun (congrFun (Units.inv_mul A) dIdx) dIdx
  simp only [Matrix.mul_apply, Matrix.one_apply_eq] at hmul
  have hzero : ∑ i : Fin (d + 1),
      ((A⁻¹ : Matrix.GeneralLinearGroup (Fin (d + 1)) ℤ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ)
        dIdx i * (A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ) i dIdx = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by simp [hcol0 i]
  omega

/-- **Theorem `T:Main1`** (repaired with $d \ge 2$): For $d \ge 2$, $p_i > 0$ for all $i$,
$p_d \ge 2$, and $p_d \ge \alpha^2 - \alpha$, the simplex lattice size of $T_{p_1 \dots p_d}$ is
$\mathrm{ls}_\Delta(T_{p_1 \dots p_d}) = \lfloor (p_d - 2)/(\alpha + 1) \rfloor + 3$. -/
theorem latticeSizeSimplex_simplexT_eq {d : ℕ} (hd : 2 ≤ d) {p : Fin d → ℕ}
    (hp : ∀ i : Fin d, 0 < p i)
    (hpd : 2 ≤ p ⟨d - 1, Nat.sub_lt (by omega) zero_lt_one⟩)
    (halpha : simplexTAlpha p ^ 2 - simplexTAlpha p ≤
      p ⟨d - 1, Nat.sub_lt (by omega) zero_lt_one⟩) :
    latticeSizeSimplex (simplexT p) = simplexTK (by omega) p + 3 := by
  have hd1 : 1 ≤ d := by omega
  refine le_antisymm (latticeSizeSimplex_simplexT_le hd1 hpd halpha) ?_
  by_contra hlt
  have hls : latticeSizeSimplex (simplexT p) ≤ simplexTK hd1 p + 2 := by omega
  obtain ⟨A, v, hsub, hcol⟩ := exists_normMatrix_vadd_subset_of_latticeSizeSimplex_le hd1 hpd hls
  have hQ_cpct : IsCompact (matrixAffineEquiv A v '' simplexT p) :=
    ((simplexT_isLatticePolytope p).image_affineEquiv
      (isUnimodularAffineEquiv_matrixAffineEquiv A v)).isCompact
  have hQ_ne := (simplexT_nonempty p).image (matrixAffineEquiv A v)
  have hl1 :
      l1Size (matrixAffineEquiv A v '' simplexT p) ≤ ((simplexTK hd1 p + 2 : ℕ) : ℝ) :=
    l1Size_le_of_subset_smul_coordinateSimplex hQ_ne (Nat.cast_nonneg _) hsub
  have hQ_last : dirLatticeWidth (Pi.single (Fin.last d) (1 : ℤ))
      (matrixAffineEquiv A v '' simplexT p) = ((simplexTK hd1 p + 2 : ℕ) : ℝ) := by
    rw [dirLatticeWidth_pi_single_matrixAffineEquiv A v (simplexT_isBounded p) (Fin.last d)]
    exact lemma2_dirLatticeWidth_eq hd1 hpd (Or.inl (by simpa using hcol (Fin.last d)))
      ((dirLatticeWidth_row_le_l1Size A v (simplexT_isBounded p) (Fin.last d)).trans hl1)
  have hQ_ones : dirLatticeWidth (fun _ : Fin (d + 1) ↦ (1 : ℤ))
      (matrixAffineEquiv A v '' simplexT p) = ((simplexTK hd1 p + 2 : ℕ) : ℝ) := by
    rw [dirLatticeWidth_matrixAffineEquiv _ A v (simplexT_isBounded p)]
    have htr : (A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ)ᵀ *ᵥ (fun _ ↦ (1 : ℤ)) =
        fun j ↦ ∑ r ∈ (Finset.univ : Finset (Fin (d + 1))),
          (A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ) r j := by
      funext j; simp [Matrix.mulVec, dotProduct]
    rw [htr]
    have hcol_sum : ∑ r : Fin (d + 1), (A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ) r
        (⟨d - 1, Nat.sub_lt hd1 zero_lt_one⟩ : Fin d).castSucc = 1 := by
      simp_rw [hcol]
      simp
    exact lemma2_dirLatticeWidth_eq hd1 hpd (Or.inl hcol_sum)
      ((dirLatticeWidth_sum_rows_le_l1Size A v (simplexT_isBounded p) Finset.univ).trans hl1)
  have hex_0 : (0 : Fin (d + 1) → ℝ) ∈ (matrixAffineEquiv A v '' simplexT p).extremePoints ℝ :=
    zero_mem_extremePoints_of_subset_smul_coordinateSimplex (Nat.cast_nonneg _) hsub
      (zero_mem_of_subset_smul_coordinateSimplex_of_dirLatticeWidth_ones_eq hQ_cpct hQ_ne
        (Nat.cast_nonneg _) hsub hQ_ones)
  have hex_last : Pi.single (Fin.last d) ((simplexTK hd1 p + 2 : ℕ) : ℝ) ∈
      (matrixAffineEquiv A v '' simplexT p).extremePoints ℝ :=
    pi_single_mem_extremePoints_of_subset_smul_coordinateSimplex (Nat.cast_nonneg _) hsub
      (Fin.last d) (pi_single_mem_of_subset_smul_coordinateSimplex_of_dirLatticeWidth_eq
        hQ_cpct hQ_ne (Nat.cast_nonneg _) hsub (Fin.last d) hQ_last)
  have hp_ne0 : p ≠ 0 := fun h ↦ by
    have h0 : p ⟨0, by omega⟩ = 0 := by simp [h]
    have := hp ⟨0, by omega⟩
    omega
  have hcast_last : intCast (Pi.single (Fin.last d) ((simplexTK hd1 p + 2 : ℕ) : ℤ)) =
      Pi.single (Fin.last d) ((simplexTK hd1 p + 2 : ℕ) : ℝ) := by
    funext i; by_cases hi : i = Fin.last d <;> simp [intCast_apply, hi]
  obtain ⟨u₀, hu₀, hfu₀⟩ := simplexT_extremePoints_pullback_eq hp_ne0 A v 0
    (by simpa [intCast_zero] using hex_0)
  obtain ⟨u₁, hu₁, hfu₁⟩ := simplexT_extremePoints_pullback_eq hp_ne0 A v
    (Pi.single (Fin.last d) ((simplexTK hd1 p + 2 : ℕ) : ℤ))
    (hcast_last.symm ▸ hex_last)
  have hu_ne : u₀ ≠ u₁ := fun h ↦ by
    have h0 := congrFun (hfu₀.symm.trans ((congrArg (matrixAffineEquiv A v)
      (congrArg intCast h)).trans hfu₁)) (Fin.last d)
    simp only [intCast_apply, Pi.zero_apply, Pi.single_eq_same, Int.cast_zero,
      Int.cast_natCast] at h0
    have hZ : (0 : ℤ) = (simplexTK hd1 p + 2 : ℕ) := by exact_mod_cast h0
    omega
  have hlen : latticeSegmentLength u₀ u₁ = simplexTK hd1 p + 2 := by
    rw [← latticeSegmentLength_image_affineEquiv
      (isUnimodularAffineEquiv_matrixAffineEquiv A v) hfu₀ hfu₁]
    exact latticeSegmentLength_zero_pi_single_nat (Fin.last d) (simplexTK hd1 p + 2)
  have hgcd : Finset.univ.gcd p = simplexTK hd1 p + 2 :=
    ((simplexTVertexInt_pair_eq_of_latticeSegmentLength_ge_two hu₀ hu₁ hu_ne
      (by omega : 2 ≤ latticeSegmentLength u₀ u₁)).2.symm).trans hlen
  let i₀ : Fin d := ⟨0, by omega⟩
  have hi₀_lt : i₀.val + 1 < d := by simp [i₀]; omega
  have hgcd_le : Finset.univ.gcd p ≤ p i₀ :=
    Nat.le_of_dvd (hp i₀) (Finset.gcd_dvd (Finset.mem_univ i₀))
  have hp_le_alpha : p i₀ ≤ simplexTAlpha p := apply_le_simplexTAlpha p hi₀_lt
  have halpha_le : simplexTAlpha p ≤ simplexTK hd1 p + 2 :=
    simplexTAlpha_le_simplexTK_add_two hd1 hpd halpha
  have hp0_eq : p i₀ = simplexTK hd1 p + 2 := by omega
  have hd2 : d = 2 := by
    by_contra hne2
    have hd3 : 3 ≤ d := by omega
    let i₁ : Fin d := ⟨1, by omega⟩
    have hi₁₀ : i₁ ≠ i₀ := fun h ↦ by have := congrArg Fin.val h; simp [i₀, i₁] at this
    have hi₁_lt : i₁.val + 1 < d := by simp [i₁]; omega
    have hsum_ge : p i₀ + p i₁ ≤ simplexTAlpha p := by
      rw [simplexTAlpha_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      have hterm0 : (if i₀.val + 1 < d then p i₀ else 0) = p i₀ := by simp [hi₀_lt]
      have hterm1 : p i₁ ≤ ∑ i ∈ Finset.univ.erase i₀, if i.val + 1 < d then p i else 0 := by
        calc p i₁ = if i₁.val + 1 < d then p i₁ else 0 := by simp [hi₁_lt]
          _ ≤ ∑ i ∈ Finset.univ.erase i₀, if i.val + 1 < d then p i else 0 :=
            Finset.single_le_sum (f := fun i : Fin d ↦ if i.val + 1 < d then p i else 0)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_erase.mpr ⟨hi₁₀, Finset.mem_univ _⟩)
      rw [hterm0]
      omega
    have := hp i₁
    omega
  have hdvd : p i₀ ∣ p ⟨d - 1, Nat.sub_lt hd1 zero_lt_one⟩ := by
    rw [hp0_eq, ← hgcd]
    exact Finset.gcd_dvd (Finset.mem_univ _)
  exact simplexT_fin2_false hd2 hpd halpha hp0_eq hdvd hls

/-- **Simultaneous matrix observation** (following `T:Main2`): under the hypotheses of `T:Main1`,
the single explicit unimodular matrix `Papers.arxiv_2209_00712.upperBoundMatrix` (with
translation `Pi.single (Fin.last d) 1`) simultaneously achieves both
$\mathrm{ls}_\Delta(T_{p_1 \dots p_d})$ and $\mathrm{ls}_\square(T_{p_1 \dots p_d})$. -/
theorem exists_matrix_simultaneous_latticeSize_simplexT {d : ℕ} (hd : 2 ≤ d) {p : Fin d → ℕ}
    (hp : ∀ i : Fin d, 0 < p i)
    (hpd : 2 ≤ p ⟨d - 1, Nat.sub_lt (by omega) zero_lt_one⟩)
    (halpha : simplexTAlpha p ^ 2 - simplexTAlpha p ≤
      p ⟨d - 1, Nat.sub_lt (by omega) zero_lt_one⟩) :
    ∃ (A : Matrix.GeneralLinearGroup (Fin (d + 1)) ℤ) (v : Fin (d + 1) → ℤ),
      matrixAffineEquiv A v '' simplexT p ⊆
        (latticeSizeSimplex (simplexT p) : ℝ) • TauCeti.coordinateSimplex (Fin (d + 1)) ∧
      matrixAffineEquiv A v '' simplexT p ⊆
        (latticeSizeCube (simplexT p) : ℝ) • Set.Icc (0 : Fin (d + 1) → ℝ) 1 ∧
      l1Size (matrixAffineEquiv A 0 '' simplexT p) = (latticeSizeSimplex (simplexT p) : ℝ) ∧
      ∀ i : Fin (d + 1),
        dirLatticeWidth
          (fun j ↦ (A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ) i j) (simplexT p) ≤
          (latticeSizeCube (simplexT p) : ℝ) := by
  have hd1 : 1 ≤ d := by omega
  let A := upperBoundMatrix hd1 p
  let v : Fin (d + 1) → ℤ := Pi.single (Fin.last d) 1
  have hlsS := latticeSizeSimplex_simplexT_eq hd hp hpd halpha
  have hlsC := latticeSizeCube_simplexT_eq hd1 hpd halpha
  have hsubS : matrixAffineEquiv A v '' simplexT p ⊆
      (latticeSizeSimplex (simplexT p) : ℝ) • TauCeti.coordinateSimplex (Fin (d + 1)) := by
    rw [hlsS]
    exact upperBoundMatrix_simplexT_subset_smul_coordinateSimplex hd1 hpd halpha
  have hsubC : matrixAffineEquiv A v '' simplexT p ⊆
      (latticeSizeCube (simplexT p) : ℝ) • Set.Icc (0 : Fin (d + 1) → ℝ) 1 := by
    rw [hlsC]
    exact upperBoundMatrix_simplexT_subset_smul_unitCube hd1 hpd halpha
  have hl1_eq : l1Size (matrixAffineEquiv A 0 '' simplexT p) =
      (latticeSizeSimplex (simplexT p) : ℝ) := by
    refine le_antisymm ?_ (l1Size_ge_latticeSizeSimplex_of_isLatticePolytope
      (simplexT_isLatticePolytope p) (simplexT_nonempty p)
      (isUnimodularAffineEquiv_matrixAffineEquiv A 0))
    rw [hlsS]
    exact l1Size_upperBoundMatrix_simplexT_le hd1 hpd halpha
  refine ⟨A, v, hsubS, hsubC, hl1_eq, fun i ↦ ?_⟩
  exact dirLatticeWidth_row_le_of_subset_smul_unitCube (simplexT_nonempty p) A v hsubC i

end MainTheorems

end Papers.arxiv_2209_00712
