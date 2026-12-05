module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdulrahman Alajmi, Sayok Chakravarty,
   Zachary Kaplan, Jenya Soprunova, "Lattice Size in Higher Dimension", arXiv:2209.00712 (v2),
   https://arxiv.org/abs/2209.00712, DOI: https://doi.org/10.2140/involve.2024.17.153. Original
   paper copyright (c) 2022–2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_00712.Main

/-!
# Dimension-One Formula, Edge-Case Counterexamples, and Witnesses

Exact $d = 1$ simplex lattice-size formula $\mathrm{ls}_\Delta(T_{p_1}) = p_1$, compiling
counterexamples for the two missing-hypothesis edge cases in `arXiv:2209.00712v2`, and joint
intended-domain non-vacuity witnesses in dimensions $d = 2$ and $d = 3$, proved under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2209_00712.latticeSizeSimplex_simplexT_finOne`: exact $d = 1$ formula
  $\mathrm{ls}_\Delta(T_{p_1}) = p_1$ for $p_1 \ge 2$.
- `Papers.arxiv_2209_00712.erratum_main1_dim_one`: disproof of Theorem 3.4 at $d = 1$
  and $p = [2]$, where all explicit hypotheses hold yet $\mathrm{ls}_\Delta(T_2) = 2 \neq 3 = k +
  3$.
- `Papers.arxiv_2209_00712.erratum_intro_latticeWidth_zero`: disproof of the introductory
  lattice-width-$1$ claim at $p = 0$ in arbitrary dimension $d$.
- `Papers.arxiv_2209_00712.erratum_intro_emptiness_zero`: disproof of the introductory
  emptiness equivalence at $p = 0$ in arbitrary dimension $d$.
- `Papers.arxiv_2209_00712.witness_simplexT_one_two_seven`,
  `Papers.arxiv_2209_00712.witness_simplexT_two_two`,
  `Papers.arxiv_2209_00712.witness_simplexT_two_four`: joint intended-domain non-vacuity
  witnesses in dimensions $d = 3$ and $d = 2$.

## Source correspondence

- `arXiv:2209.00712v2` (`ls-dim-d.tex`):
  - Introduction width and emptiness claims (lines 285–286):
    `Papers.arxiv_2209_00712.erratum_intro_latticeWidth_zero`,
    `Papers.arxiv_2209_00712.erratum_intro_emptiness_zero`.
  - Theorem 3.4 (lines 449–509):
    `Papers.arxiv_2209_00712.latticeSizeSimplex_simplexT_finOne`,
    `Papers.arxiv_2209_00712.erratum_main1_dim_one`.
  - Theorems 3.4 and 3.5 (lines 449–525):
    `Papers.arxiv_2209_00712.witness_simplexT_one_two_seven`,
    `Papers.arxiv_2209_00712.witness_simplexT_two_two`,
    `Papers.arxiv_2209_00712.witness_simplexT_two_four`.
-/

public section

namespace Papers.arxiv_2209_00712

open LatticePolytope
open scoped Matrix Pointwise

section PrivateHelpers

private lemma latticeSegmentLength_le_of_mem_smul_coordinateSimplex {ι : Type*} [Fintype ι]
    {u v : ι → ℤ} {l : ℕ}
    (hu : intCast u ∈ (l : ℝ) • TauCeti.coordinateSimplex ι)
    (hv : intCast v ∈ (l : ℝ) • TauCeti.coordinateSimplex ι) (huv : u ≠ v) :
    latticeSegmentLength u v ≤ l := by
  have hcoord : ∃ i : ι, u i ≠ v i := by
    by_contra h0; push Not at h0; exact huv (funext h0)
  rcases hcoord with ⟨i, hi⟩
  have huΔ := (mem_smul_coordinateSimplex_iff (Nat.cast_nonneg l)).mp hu
  have hvΔ := (mem_smul_coordinateSimplex_iff (Nat.cast_nonneg l)).mp hv
  have hui0 : 0 ≤ u i := by
    have := huΔ.1 i; rw [intCast_apply] at this; exact_mod_cast this
  have hvi0 : 0 ≤ v i := by
    have := hvΔ.1 i; rw [intCast_apply] at this; exact_mod_cast this
  have hui_le : u i ≤ (l : ℤ) := by
    have h1 := (Finset.single_le_sum (fun j _ ↦ huΔ.1 j) (Finset.mem_univ i)).trans huΔ.2
    rw [intCast_apply] at h1; exact_mod_cast h1
  have hvi_le : v i ≤ (l : ℤ) := by
    have h1 := (Finset.single_le_sum (fun j _ ↦ hvΔ.1 j) (Finset.mem_univ i)).trans hvΔ.2
    rw [intCast_apply] at h1; exact_mod_cast h1
  have hpos : 0 < (v i - u i).natAbs := Int.natAbs_pos.mpr (sub_ne_zero.mpr hi.symm)
  have hle_abs : (v i - u i).natAbs ≤ l := by omega
  rw [latticeSegmentLength_eq_gcd]
  exact (Nat.le_of_dvd hpos
    (Finset.gcd_dvd (f := fun j ↦ (v j - u j).natAbs) (Finset.mem_univ i))).trans hle_abs

end PrivateHelpers

section DimOneAndErrata

/-- Exact simplex lattice size in dimension $d = 1$: for $p : \mathrm{Fin}\ 1 \to \mathbb{N}$
with $p_1 \ge 2$, $\mathrm{ls}_\Delta(T_{p_1}) = p_1$ (whereas
`Papers.arxiv_2209_00712.simplexTK + 3` equals $p_1 + 1$). -/
theorem latticeSizeSimplex_simplexT_finOne {p : Fin 1 → ℕ} (hp : 2 ≤ p 0) :
    latticeSizeSimplex (simplexT p) = p 0 := by
  refine le_antisymm ?_ ?_
  · let A : Matrix.GeneralLinearGroup (Fin 2) ℤ := negRowGL 1
    let v : Fin 2 → ℤ := ![0, 1]
    refine latticeSizeSimplex_le (isUnimodularAffineEquiv_matrixAffineEquiv A v) ?_
    have hA_mul : A = negRowGL 1 * 1 := (mul_one A).symm
    have hA00 : (A : Matrix (Fin 2) (Fin 2) ℤ) 0 0 = 1 := by
      rw [hA_mul, negRowGL_mul_apply_of_ne (by decide : (0 : Fin 2) ≠ 1)]; simp
    have hA01 : (A : Matrix (Fin 2) (Fin 2) ℤ) 0 1 = 0 := by
      rw [hA_mul, negRowGL_mul_apply_of_ne (by decide : (0 : Fin 2) ≠ 1)]; simp
    have hA10 : (A : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0 := by
      rw [hA_mul, negRowGL_mul_apply_self]; simp
    have hA11 : (A : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = -1 := by
      rw [hA_mul, negRowGL_mul_apply_self]; simp
    have himg : matrixAffineEquiv A v '' simplexT p =
        convexHull ℝ ((matrixAffineEquiv A v).toAffineMap ''
          (intCast '' (simplexTVertexInt p : Set (Fin 2 → ℤ)))) := by
      rw [simplexT_def, ← AffineMap.image_convexHull]
      rfl
    rw [himg]
    refine convexHull_min ?_ ((TauCeti.convex_coordinateSimplex (Fin 2)).smul (p 0 : ℝ))
    have hfx : ∀ (z : Fin 2 → ℤ) (i : Fin 2), matrixAffineEquiv A v (intCast z) i =
        if i = 0 then (z 0 : ℝ) else 1 - (z 1 : ℝ) := fun z i ↦ by
      fin_cases i
      · simp [matrixAffineEquiv_apply, Matrix.mulVec, dotProduct, intCast_apply, v, hA00, hA01]
      · simp [matrixAffineEquiv_apply, Matrix.mulVec, dotProduct, intCast_apply, v, hA10, hA11]
        ring
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    rw [AffineEquiv.coe_toAffineMap, mem_smul_coordinateSimplex_iff (Nat.cast_nonneg _)]
    rw [Finset.mem_coe, mem_simplexTVertexInt_iff] at hz
    rcases hz with rfl | ⟨j, rfl⟩
    · have hpR : (2 : ℝ) ≤ (p 0 : ℝ) := by exact_mod_cast hp
      have ha0 : simplexTApexInt p 0 = (p 0 : ℤ) := by
        rw [← Fin.castSucc_zero, simplexTApexInt_castSucc]
      have ha1 : simplexTApexInt p 1 = 1 := by
        simpa using simplexTApexInt_last p
      refine ⟨fun i ↦ ?_, ?_⟩
      · fin_cases i
        · simp [hfx, ha0]
        · simp [hfx, ha1]
      · simp [hfx, ha0, ha1]
    · fin_cases j
      · refine ⟨fun i ↦ ?_, ?_⟩
        · fin_cases i <;> simp [hfx]
        · suffices (2 : ℝ) ≤ (p 0 : ℝ) by simpa [Fin.sum_univ_two, hfx] using this
          exact_mod_cast hp
      · refine ⟨fun i ↦ ?_, ?_⟩
        · fin_cases i <;> simp [hfx]
        · simp [hfx]
  · rw [le_latticeSizeSimplex_iff (simplexT_isBounded p)]
    intro l f hf hsub
    have hf_int := isUnimodularAffineEquiv_iff.mp hf
    let u : Fin 2 → ℤ := Pi.single (Fin.last 1) 1
    let w : Fin 2 → ℤ := simplexTApexInt p
    obtain ⟨u', hu'⟩ := hf_int.1 u
    obtain ⟨w', hw'⟩ := hf_int.1 w
    have hu_cast : intCast u = Pi.single (Fin.last 1) (1 : ℝ) := by
      funext i; by_cases hi : i = 1 <;> simp [u, intCast_apply, hi]
    have hu'_mem : intCast u' ∈ (l : ℝ) • TauCeti.coordinateSimplex (Fin 2) := by
      rw [← hu', hu_cast]
      exact hsub ⟨Pi.single (Fin.last 1) (1 : ℝ), pi_single_one_mem_simplexT p (Fin.last 1), rfl⟩
    have hw'_mem : intCast w' ∈ (l : ℝ) • TauCeti.coordinateSimplex (Fin 2) := by
      rw [← hw']
      exact hsub ⟨intCast w, intCast_simplexTApexInt_mem_simplexT p, rfl⟩
    have huw_ne : u ≠ w := fun h ↦ by
      have h0 := congrFun h (0 : Fin 1).castSucc
      dsimp only [u, w] at h0
      rw [Pi.single_eq_of_ne (Fin.castSucc_ne_last 0), simplexTApexInt_castSucc] at h0
      omega
    have huw'_ne : u' ≠ w' := fun h ↦ huw_ne (intCast_injective (f.injective (by
      rw [hu', hw', h])))
    have hlen_eq : latticeSegmentLength u' w' = p 0 := by
      rw [latticeSegmentLength_image_affineEquiv hf hu' hw']
      have hgcd := latticeSegmentLength_pi_single_last_apex p
      simpa [u, w] using hgcd
    rw [← hlen_eq]
    exact latticeSegmentLength_le_of_mem_smul_coordinateSimplex hu'_mem hw'_mem huw'_ne

/-- Compiling counterexample for Theorem 3.4 at $d = 1$: at $p = [2]$, all explicit hypotheses
of Theorem 3.4 hold ($\alpha = 0$, $p_1 = 2 \ge \alpha^2 - \alpha$), yet
$\mathrm{ls}_\Delta(T_2) = 2 \neq 3 = k + 3$. -/
theorem erratum_main1_dim_one :
    ∃ p : Fin 1 → ℕ, (∀ i : Fin 1, 0 < p i) ∧
      2 ≤ p ⟨1 - 1, Nat.sub_lt (le_refl 1) zero_lt_one⟩ ∧
      simplexTAlpha p ^ 2 - simplexTAlpha p ≤
        p ⟨1 - 1, Nat.sub_lt (le_refl 1) zero_lt_one⟩ ∧
      latticeSizeSimplex (simplexT p) ≠ simplexTK (le_refl 1) p + 3 := by
  refine ⟨![2], fun i ↦ by fin_cases i; norm_num, by norm_num, by simp, ?_⟩
  rw [latticeSizeSimplex_simplexT_finOne (by norm_num)]
  simp [simplexTK_def, simplexTAlpha_one]

/-- Compiling counterexample for the introductory claim (lines 285–286) at $p = 0$ in
arbitrary dimension $d$: $\mathrm{w}(T_{0 \dots 0}) = 0 \neq 1$. -/
theorem erratum_intro_latticeWidth_zero (d : ℕ) :
    latticeWidth (simplexT (0 : Fin d → ℕ)) ≠ 1 := by
  rw [latticeWidth_simplexT_zero]
  norm_num

/-- Compiling counterexample for the introductory emptiness claim (lines 285–286) at $p = 0$ in
arbitrary dimension $d$: $T_{0 \dots 0}$ is an empty lattice polytope even though
$\gcd(0, \dots, 0) = 0 \neq 1$. -/
theorem erratum_intro_emptiness_zero (d : ℕ) :
    IsEmptyLatticePolytope (simplexT (0 : Fin d → ℕ)) ∧
      Finset.univ.gcd (0 : Fin d → ℕ) ≠ 1 := by
  refine ⟨isEmptyLatticePolytope_simplexT_zero, ?_⟩
  have hgcd : Finset.univ.gcd (0 : Fin d → ℕ) = 0 :=
    Finset.gcd_eq_zero_iff.mpr fun _ _ ↦ rfl
  rw [hgcd]
  norm_num

end DimOneAndErrata

section Witnesses

/-- Joint intended-domain witness in dimension $d = 3$ with $p = (1, 2, 7)$ ($\alpha = 3$,
$k = 1$, $p_3 = 7 \ge 3^2 - 3 = 6$): satisfies all hypotheses of Theorems 3.4 and 3.5,
is empty of lattice width $1$, and attains $\mathrm{ls}_\Delta(T_{1,2,7}) = 4$ and
$\mathrm{ls}_\square(T_{1,2,7}) = 3$. -/
theorem witness_simplexT_one_two_seven :
    let p : Fin 3 → ℕ := ![1, 2, 7]
    (∀ i : Fin 3, 0 < p i) ∧ 2 ≤ p ⟨2, by omega⟩ ∧
      simplexTAlpha p ^ 2 - simplexTAlpha p ≤ p ⟨2, by omega⟩ ∧
      latticeWidth (simplexT p) = 1 ∧ IsEmptyLatticePolytope (simplexT p) ∧
      latticeSizeSimplex (simplexT p) = 4 ∧ latticeSizeCube (simplexT p) = 3 := by
  intro p
  have hp : ∀ i : Fin 3, 0 < p i := by intro i; fin_cases i <;> decide
  have hpd : 2 ≤ p ⟨2, by omega⟩ := by decide
  have halpha_eq : simplexTAlpha p = 3 := by
    rw [simplexTAlpha_def, Fin.sum_univ_three]
    decide
  have halpha : simplexTAlpha p ^ 2 - simplexTAlpha p ≤ p ⟨2, by omega⟩ := by
    rw [halpha_eq]; decide
  have hk_eq : simplexTK (by omega : 1 ≤ 3) p = 1 := by
    rw [simplexTK_def, halpha_eq]; decide
  have hp_ne0 : p ≠ 0 := by decide
  have hgcd : Finset.univ.gcd p = 1 := by decide
  refine ⟨hp, hpd, halpha, latticeWidth_simplexT_eq_one hp_ne0,
    (isEmptyLatticePolytope_simplexT_iff hp_ne0).mpr hgcd, ?_, ?_⟩
  · simpa [hk_eq] using latticeSizeSimplex_simplexT_eq (by omega : 2 ≤ 3) hp hpd halpha
  · simpa [hk_eq] using latticeSizeCube_simplexT_eq (by omega : 1 ≤ 3) hpd halpha

/-- Joint intended-domain witness on the $p_2 = a^2 - a$ boundary in dimension $d = 2$ with
$p = (2, 2)$ ($\alpha = 2$, $k = 0$, $p_2 = 2^2 - 2 = 2$): attains
$\mathrm{ls}_\Delta(T_{2,2}) = 3$ and $\mathrm{ls}_\square(T_{2,2}) = 2$. -/
theorem witness_simplexT_two_two :
    let p : Fin 2 → ℕ := ![2, 2]
    (∀ i : Fin 2, 0 < p i) ∧ 2 ≤ p ⟨1, by omega⟩ ∧
      simplexTAlpha p ^ 2 - simplexTAlpha p ≤ p ⟨1, by omega⟩ ∧
      latticeSizeSimplex (simplexT p) = 3 ∧ latticeSizeCube (simplexT p) = 2 := by
  intro p
  have hp : ∀ i : Fin 2, 0 < p i := by intro i; fin_cases i <;> decide
  have hpd : 2 ≤ p ⟨1, by omega⟩ := by decide
  have halpha_eq : simplexTAlpha p = 2 := by rw [simplexTAlpha_two]; decide
  have halpha : simplexTAlpha p ^ 2 - simplexTAlpha p ≤ p ⟨1, by omega⟩ := by
    rw [halpha_eq]; decide
  have hk_eq : simplexTK (by omega : 1 ≤ 2) p = 0 := by
    rw [simplexTK_def, halpha_eq]; decide
  refine ⟨hp, hpd, halpha, ?_, ?_⟩
  · simpa [hk_eq] using latticeSizeSimplex_simplexT_eq (by omega : 2 ≤ 2) hp hpd halpha
  · simpa [hk_eq] using latticeSizeCube_simplexT_eq (by omega : 1 ≤ 2) hpd halpha

/-- Joint intended-domain witness on the $p_2 = a^2$ boundary in dimension $d = 2$ with
$p = (2, 4)$ ($\alpha = 2$, $k = 0$, $p_2 = 2^2 = 4$): attains
$\mathrm{ls}_\Delta(T_{2,4}) = 3$ and $\mathrm{ls}_\square(T_{2,4}) = 2$. -/
theorem witness_simplexT_two_four :
    let p : Fin 2 → ℕ := ![2, 4]
    (∀ i : Fin 2, 0 < p i) ∧ 2 ≤ p ⟨1, by omega⟩ ∧
      simplexTAlpha p ^ 2 - simplexTAlpha p ≤ p ⟨1, by omega⟩ ∧
      latticeSizeSimplex (simplexT p) = 3 ∧ latticeSizeCube (simplexT p) = 2 := by
  intro p
  have hp : ∀ i : Fin 2, 0 < p i := by intro i; fin_cases i <;> decide
  have hpd : 2 ≤ p ⟨1, by omega⟩ := by decide
  have halpha_eq : simplexTAlpha p = 2 := by rw [simplexTAlpha_two]; decide
  have halpha : simplexTAlpha p ^ 2 - simplexTAlpha p ≤ p ⟨1, by omega⟩ := by
    rw [halpha_eq]; decide
  have hk_eq : simplexTK (by omega : 1 ≤ 2) p = 0 := by
    rw [simplexTK_def, halpha_eq]; decide
  refine ⟨hp, hpd, halpha, ?_, ?_⟩
  · simpa [hk_eq] using latticeSizeSimplex_simplexT_eq (by omega : 2 ≤ 2) hp hpd halpha
  · simpa [hk_eq] using latticeSizeCube_simplexT_eq (by omega : 1 ≤ 2) hpd halpha

end Witnesses

end Papers.arxiv_2209_00712
