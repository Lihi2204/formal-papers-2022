module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gypsy Akhyar, Yifan Guo, Lihexuan Yuan,
   "From boxes to polynomials: a story of generalisation", arXiv:2203.00223,
   https://arxiv.org/abs/2203.00223. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_00223.PolynomialVersion

import Mathlib.Tactic.Ring

/-!
# Elliptic Hook-Content Identity and Combinatorial Cancellation Proof (Section 3)

This module formalizes Section 3 (*The second upgrade: elliptic version*) of Akhyar, Guo, and
Yuan (*From Boxes to Polynomials: A story of generalisation*, `arXiv:2203.00223`):

1. **Four-step combinatorial cancellation proof
   (–)**:
   - *Step 1 (Reindexing, `fig:RHS`)*: `prod_range_Ico_range_eq_prod_cells` exchanges `(i, j, r)`
     over `0 ≤ i < j < n` and `0 ≤ r < μ_i - μ_j` with `(b, j)` over `b ∈ μ.cells` and
     `μ.colLen b.2 ≤ j < n`, setting `r = μ.armLength b`.
   - *Step 2 (Column-tail telescoping, `fig:RHScancel` & `fig:addmissingfactors`)*:
     `cell_elliptic_telescope` proves denominator-free telescoping over `j ∈ [μ.colLen b.2, n)`,
     cleanly accommodating columns reaching `n` where the interval is empty.
   - *Step 3 (Row-wise numerator reversal, `fig:reverseorder`)*:
     `prod_cells_arm_eq_prod_cells_coarm` reverses `μ.armLength b ↔ μ.coarmLength b` along each
     row via `Finset.prod_range_reflect`.
   - *Step 4*: combining Steps 1–3 yields `ellipticVersion_cross_mul` over any `[CommRing R]`.
2. **Theorem (Elliptic version, , eq. (E))**: `ellipticVersion` establishes the
   field-quotient identity
   $\prod_{b \in \mu} \frac{1 - q^{\mathrm{coarm}_\mu(b)} t^{n - \mathrm{coleg}_\mu(b)}}
   {1 - q^{\mathrm{arm}_\mu(b)} t^{\mathrm{leg}_\mu(b) + 1}} =
   \prod_{0 \le i < j < n} \prod_{r=0}^{\mu_i - \mu_j - 1}
   \frac{1 - q^r t^{j - i + 1}}{1 - q^r t^{j - i}}$ under exact denominator nonvanishing.
3. **Specialization `q = t` recovering Polynomial version II (L1289–1297)**:
   `prod_range_q_eq_t_telescope` and `ellipticVersion_self_implies_polynomialVersionII` prove the
   right-hand side telescoping back to `polynomialVersionII` when `q = t`, alongside concrete
   evaluations on `lambda54432` and `n = 5`.

## Source correspondence

Source file: `AkhyarGuoYuan.tex` (`arXiv:2203.00223`):
- Section 3, Figure : `prod_range_Ico_range_eq_prod_cells`.
- Section 3, Figures  and :
  `cell_elliptic_telescope`.
- Section 3, Figure : `prod_cells_arm_eq_prod_cells_coarm`.
- Theorem (, eq. (E)): `ellipticVersion_cross_mul`, `ellipticVersion`.
- Specialization `q = t` (L1289–1297): `prod_range_q_eq_t_telescope_cross_mul`,
  `prod_range_q_eq_t_telescope`, `ellipticVersion_self_implies_polynomialVersionII`.
- Section 3 `(5, 4, 4, 3, 2)` examples (L1372–1377, `fig:RHS`–`fig:addmissingfactors`):
  `lambda54432_cell_0_4_cancel_witness`, `lambda54432_cell_0_4_printed_counterexample`,
  `ellipticVersion_fiveFourFourThreeTwo_witness`.
-/

public section

namespace Papers.arxiv_2203_00223

open Finset

/-! ### Four-Step Combinatorial Cancellation Proof -/

section CombinatorialProof

/-- **Step 1 (Reindexing, Figure )**: for any commutative monoid `M`,
`μ : YoungDiagram` with `μ.colLen 0 ≤ n`, and ternary factor `F r i j`,
`∏_{0 ≤ i < j < n} ∏_{0 ≤ r < μ_i - μ_j} F r i j =
 ∏_{b ∈ μ} ∏_{μ'_c ≤ j < n} F (arm_\mu(b)) b.1 j`. -/
theorem prod_range_Ico_range_eq_prod_cells {M : Type*} [CommMonoid M]
    {μ : YoungDiagram} {n : ℕ} (hμ : μ.colLen 0 ≤ n) (F : ℕ → ℕ → ℕ → M) :
    (∏ i ∈ Finset.range n, ∏ j ∈ Finset.Ico (i + 1) n,
        ∏ r ∈ Finset.range (μ.rowLen i - μ.rowLen j), F r i j) =
      ∏ b ∈ μ.cells, ∏ j ∈ Finset.Ico (μ.colLen b.2) n, F (μ.armLength b) b.1 j := by
  rw [YoungDiagram.prod_cells_eq_prod_range μ hμ
    (fun b ↦ ∏ j ∈ Finset.Ico (μ.colLen b.2) n, F (μ.armLength b) b.1 j)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Finset.prod_sigma', Finset.prod_sigma']
  refine Finset.prod_bij (fun p _ ↦ (⟨μ.rowLen i - 1 - p.2, p.1⟩ : Σ _ : ℕ, ℕ))
    ?_ ?_ ?_ ?_
  · rintro ⟨j, r⟩ hp
    dsimp only at hp ⊢
    rw [Finset.mem_sigma, Finset.mem_Ico, Finset.mem_range] at hp ⊢
    dsimp only at hp ⊢
    obtain ⟨⟨_, hjn⟩, hr⟩ := hp
    have hc_lt : μ.rowLen i - 1 - r < μ.rowLen i := by omega
    have hrow_j : μ.rowLen j ≤ μ.rowLen i - 1 - r := by omega
    have hnmem : (j, μ.rowLen i - 1 - r) ∉ μ := by
      rw [YoungDiagram.mem_iff_lt_rowLen]
      omega
    have hcol : μ.colLen (μ.rowLen i - 1 - r) ≤ j := by
      rw [← not_lt, ← YoungDiagram.mem_iff_lt_colLen]
      exact hnmem
    exact ⟨hc_lt, hcol, hjn⟩
  · rintro ⟨j₁, r₁⟩ hp₁ ⟨j₂, r₂⟩ hp₂ hEq
    dsimp only at hEq hp₁ hp₂
    rw [Finset.mem_sigma, Finset.mem_Ico, Finset.mem_range] at hp₁ hp₂
    dsimp only at hp₁ hp₂
    have hj : j₁ = j₂ := congrArg Sigma.snd hEq
    have hc : μ.rowLen i - 1 - r₁ = μ.rowLen i - 1 - r₂ := congrArg Sigma.fst hEq
    subst hj
    have hr1 : r₁ < μ.rowLen i := by omega
    have hr2 : r₂ < μ.rowLen i := by omega
    have hr : r₁ = r₂ := by omega
    subst hr
    rfl
  · rintro ⟨c, j⟩ hq
    dsimp only at hq
    rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hq
    dsimp only at hq
    obtain ⟨hc, hcol, hjn⟩ := hq
    have hic : (i, c) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr hc
    have hicol : i < μ.colLen c := YoungDiagram.mem_iff_lt_colLen.mp hic
    have hnmem : (j, c) ∉ μ := by
      rw [YoungDiagram.mem_iff_lt_colLen]
      omega
    have hjrow : μ.rowLen j ≤ c := by
      rw [← not_lt, ← YoungDiagram.mem_iff_lt_rowLen]
      exact hnmem
    refine ⟨⟨j, μ.armLength (i, c)⟩, ?_, ?_⟩
    · rw [Finset.mem_sigma, Finset.mem_Ico, Finset.mem_range, YoungDiagram.armLength_def]
      dsimp only
      exact ⟨⟨by omega, hjn⟩, by omega⟩
    · rw [YoungDiagram.armLength_def]
      dsimp only
      have hback : μ.rowLen i - 1 - (μ.rowLen i - c - 1) = c := by omega
      rw [hback]
  · rintro ⟨j, r⟩ hp
    dsimp only at hp ⊢
    rw [Finset.mem_sigma, Finset.mem_Ico, Finset.mem_range] at hp
    dsimp only at hp
    have hr : r < μ.rowLen i := by omega
    rw [YoungDiagram.armLength_def]
    dsimp only
    have hback : μ.rowLen i - (μ.rowLen i - 1 - r) - 1 = r := by omega
    rw [hback]

private theorem prod_Ico_telescope {R : Type*} [CommRing R] (g : ℕ → R) {a n : ℕ}
    (han : a ≤ n) :
    g n * ∏ j ∈ Finset.Ico a n, g j = g a * ∏ j ∈ Finset.Ico a n, g (j + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le han
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, Finset.prod_Ico_succ_top (Nat.le_add_right a k),
      Finset.prod_Ico_succ_top (Nat.le_add_right a k)]
    calc
      g (a + k + 1) * ((∏ j ∈ Finset.Ico a (a + k), g j) * g (a + k))
        = g (a + k + 1) * (g (a + k) * ∏ j ∈ Finset.Ico a (a + k), g j) := by ring
      _ = g (a + k + 1) * (g a * ∏ j ∈ Finset.Ico a (a + k), g (j + 1)) := by
          rw [ih (Nat.le_add_right a k)]
      _ = g a * ((∏ j ∈ Finset.Ico a (a + k), g (j + 1)) * g (a + k + 1)) := by ring

/-- **Step 2 (Cell-wise telescoping, Figures  and
)**: denominator-free telescoping identity along column `b.2` from
`μ.colLen b.2` up to `n`, valid for every cell `b ∈ μ` with `μ.colLen 0 ≤ n`. -/
theorem cell_elliptic_telescope {R : Type*} [CommRing R] {μ : YoungDiagram} {n : ℕ}
    (hμ : μ.colLen 0 ≤ n) (q t : R) {b : ℕ × ℕ} (hb : b ∈ μ) :
    (1 - q ^ μ.armLength b * t ^ (n - μ.colegLength b)) *
        (∏ j ∈ Finset.Ico (μ.colLen b.2) n, (1 - q ^ μ.armLength b * t ^ (j - b.1))) =
      (1 - q ^ μ.armLength b * t ^ (μ.legLength b + 1)) *
        (∏ j ∈ Finset.Ico (μ.colLen b.2) n, (1 - q ^ μ.armLength b * t ^ (j - b.1 + 1))) := by
  have han : μ.colLen b.2 ≤ n := (μ.colLen_anti 0 b.2 (Nat.zero_le b.2)).trans hμ
  have hlt : b.1 < μ.colLen b.2 := YoungDiagram.mem_iff_lt_colLen.mp hb
  have htel := prod_Ico_telescope
    (fun m ↦ (1 : R) - q ^ μ.armLength b * t ^ (m - b.1)) han
  rw [YoungDiagram.colegLength_eq_fst hb]
  have hleg : μ.colLen b.2 - b.1 = μ.legLength b + 1 := by
    rw [YoungDiagram.legLength_def]
    omega
  rw [hleg] at htel
  refine htel.trans (congrArg _ (Finset.prod_congr rfl fun j hj ↦ ?_))
  have hbj : b.1 ≤ j := hlt.le.trans (Finset.mem_Ico.mp hj).1
  rw [show j + 1 - b.1 = j - b.1 + 1 by omega]

/-- **Step 3 (Row-wise reversal, Figure )**: along every row `i`,
reversing the column index swaps `μ.armLength` and `μ.coarmLength` while leaving `μ.colegLength`
constant (`= i`). -/
theorem prod_cells_arm_eq_prod_cells_coarm {M : Type*} [CommMonoid M]
    {μ : YoungDiagram} {n : ℕ} (hμ : μ.colLen 0 ≤ n) (f : ℕ → ℕ → M) :
    (∏ b ∈ μ.cells, f (μ.armLength b) (n - μ.colegLength b)) =
      ∏ b ∈ μ.cells, f (μ.coarmLength b) (n - μ.colegLength b) := by
  rw [YoungDiagram.prod_cells_eq_prod_range μ hμ
      (fun b ↦ f (μ.armLength b) (n - μ.colegLength b)),
    YoungDiagram.prod_cells_eq_prod_range μ hμ
      (fun b ↦ f (μ.coarmLength b) (n - μ.colegLength b))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hL : ∏ c ∈ Finset.range (μ.rowLen i), f (μ.armLength (i, c)) (n - μ.colegLength (i, c)) =
      ∏ c ∈ Finset.range (μ.rowLen i), f (μ.rowLen i - 1 - c) (n - i) := by
    refine Finset.prod_congr rfl fun c hc ↦ ?_
    have hic : (i, c) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr (Finset.mem_range.mp hc)
    rw [YoungDiagram.armLength_def, YoungDiagram.colegLength_eq_fst hic]
    dsimp only
    rw [show μ.rowLen i - c - 1 = μ.rowLen i - 1 - c by omega]
  have hR : ∏ c ∈ Finset.range (μ.rowLen i),
        f (μ.coarmLength (i, c)) (n - μ.colegLength (i, c)) =
      ∏ c ∈ Finset.range (μ.rowLen i), f c (n - i) := by
    refine Finset.prod_congr rfl fun c hc ↦ ?_
    have hic : (i, c) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr (Finset.mem_range.mp hc)
    rw [YoungDiagram.coarmLength_eq_snd hic, YoungDiagram.colegLength_eq_fst hic]
  rw [hL, hR, Finset.prod_range_reflect (fun c ↦ f c (n - i)) (μ.rowLen i)]

end CombinatorialProof

/-! ### Theorem (Elliptic Version) -/

section EllipticVersion

/-- **Theorem (Elliptic version, cross-multiplied form)** (, eq. (E)) over
any commutative ring `R`: for any `μ : YoungDiagram` with `μ.colLen 0 ≤ n` and `q, t : R`,
`(∏ b ∈ μ, (1 - q ^ coarm(b) * t ^ (n - coleg(b)))) *
 ∏_{0 ≤ i < j < n} ∏_{0 ≤ r < μ_i - μ_j} (1 - q ^ r * t ^ (j - i)) =
 (∏ b ∈ μ, (1 - q ^ arm(b) * t ^ (leg(b) + 1))) *
 ∏_{0 ≤ i < j < n} ∏_{0 ≤ r < μ_i - μ_j} (1 - q ^ r * t ^ (j - i + 1))`. -/
theorem ellipticVersion_cross_mul {R : Type*} [CommRing R] {μ : YoungDiagram} {n : ℕ}
    (hμ : μ.colLen 0 ≤ n) (q t : R) :
    (∏ b ∈ μ.cells, (1 - q ^ μ.coarmLength b * t ^ (n - μ.colegLength b))) *
        (∏ i ∈ Finset.range n, ∏ j ∈ Finset.Ico (i + 1) n,
          ∏ r ∈ Finset.range (μ.rowLen i - μ.rowLen j), (1 - q ^ r * t ^ (j - i))) =
      (∏ b ∈ μ.cells, (1 - q ^ μ.armLength b * t ^ (μ.legLength b + 1))) *
        (∏ i ∈ Finset.range n, ∏ j ∈ Finset.Ico (i + 1) n,
          ∏ r ∈ Finset.range (μ.rowLen i - μ.rowLen j), (1 - q ^ r * t ^ (j - i + 1))) := by
  have hrev : ∏ b ∈ μ.cells, ((1 : R) - q ^ μ.coarmLength b * t ^ (n - μ.colegLength b)) =
      ∏ b ∈ μ.cells, ((1 : R) - q ^ μ.armLength b * t ^ (n - μ.colegLength b)) :=
    (prod_cells_arm_eq_prod_cells_coarm hμ
      (fun a e ↦ (1 : R) - q ^ a * t ^ e)).symm
  have hreidx_den :
      (∏ i ∈ Finset.range n, ∏ j ∈ Finset.Ico (i + 1) n,
          ∏ r ∈ Finset.range (μ.rowLen i - μ.rowLen j), ((1 : R) - q ^ r * t ^ (j - i))) =
        ∏ b ∈ μ.cells, ∏ j ∈ Finset.Ico (μ.colLen b.2) n,
          ((1 : R) - q ^ μ.armLength b * t ^ (j - b.1)) :=
    prod_range_Ico_range_eq_prod_cells hμ (fun r i j ↦ (1 : R) - q ^ r * t ^ (j - i))
  have hreidx_num :
      (∏ i ∈ Finset.range n, ∏ j ∈ Finset.Ico (i + 1) n,
          ∏ r ∈ Finset.range (μ.rowLen i - μ.rowLen j), ((1 : R) - q ^ r * t ^ (j - i + 1))) =
        ∏ b ∈ μ.cells, ∏ j ∈ Finset.Ico (μ.colLen b.2) n,
          ((1 : R) - q ^ μ.armLength b * t ^ (j - b.1 + 1)) :=
    prod_range_Ico_range_eq_prod_cells hμ (fun r i j ↦ (1 : R) - q ^ r * t ^ (j - i + 1))
  calc
    (∏ b ∈ μ.cells, (1 - q ^ μ.coarmLength b * t ^ (n - μ.colegLength b))) *
        (∏ i ∈ Finset.range n, ∏ j ∈ Finset.Ico (i + 1) n,
          ∏ r ∈ Finset.range (μ.rowLen i - μ.rowLen j), (1 - q ^ r * t ^ (j - i)))
      = (∏ b ∈ μ.cells, (1 - q ^ μ.armLength b * t ^ (n - μ.colegLength b))) *
          (∏ b ∈ μ.cells, ∏ j ∈ Finset.Ico (μ.colLen b.2) n,
            (1 - q ^ μ.armLength b * t ^ (j - b.1))) := by rw [hrev, hreidx_den]
    _ = ∏ b ∈ μ.cells,
          ((1 - q ^ μ.armLength b * t ^ (n - μ.colegLength b)) *
            ∏ j ∈ Finset.Ico (μ.colLen b.2) n, (1 - q ^ μ.armLength b * t ^ (j - b.1))) :=
        (Finset.prod_mul_distrib).symm
    _ = ∏ b ∈ μ.cells,
          ((1 - q ^ μ.armLength b * t ^ (μ.legLength b + 1)) *
            ∏ j ∈ Finset.Ico (μ.colLen b.2) n, (1 - q ^ μ.armLength b * t ^ (j - b.1 + 1))) :=
        Finset.prod_congr rfl fun b hb ↦
          cell_elliptic_telescope hμ q t ((YoungDiagram.mem_cells _).mp hb)
    _ = (∏ b ∈ μ.cells, (1 - q ^ μ.armLength b * t ^ (μ.legLength b + 1))) *
          (∏ b ∈ μ.cells, ∏ j ∈ Finset.Ico (μ.colLen b.2) n,
            (1 - q ^ μ.armLength b * t ^ (j - b.1 + 1))) :=
        Finset.prod_mul_distrib
    _ = (∏ b ∈ μ.cells, (1 - q ^ μ.armLength b * t ^ (μ.legLength b + 1))) *
          (∏ i ∈ Finset.range n, ∏ j ∈ Finset.Ico (i + 1) n,
            ∏ r ∈ Finset.range (μ.rowLen i - μ.rowLen j),
              (1 - q ^ r * t ^ (j - i + 1))) := by rw [hreidx_num]

/-- **Theorem (Elliptic version)** (, eq. (E)) over any field `K`:
$\prod_{b \in \mu} \frac{1 - q^{\mathrm{coarm}_\mu(b)} t^{n - \mathrm{coleg}_\mu(b)}}
{1 - q^{\mathrm{arm}_\mu(b)} t^{\mathrm{leg}_\mu(b) + 1}} =
\prod_{0 \le i < j < n} \prod_{r=0}^{\mu_i - \mu_j - 1}
\frac{1 - q^r t^{j - i + 1}}{1 - q^r t^{j - i}}$. -/
theorem ellipticVersion {K : Type*} [Field K] {μ : YoungDiagram} {n : ℕ}
    (hμ : μ.colLen 0 ≤ n) {q t : K}
    (hhook : ∀ b ∈ μ.cells, 1 - q ^ μ.armLength b * t ^ (μ.legLength b + 1) ≠ 0)
    (hrhs : ∀ i ∈ Finset.range n, ∀ j ∈ Finset.Ico (i + 1) n,
      ∀ r ∈ Finset.range (μ.rowLen i - μ.rowLen j), 1 - q ^ r * t ^ (j - i) ≠ 0) :
    ∏ b ∈ μ.cells,
        ((1 - q ^ μ.coarmLength b * t ^ (n - μ.colegLength b)) /
          (1 - q ^ μ.armLength b * t ^ (μ.legLength b + 1))) =
      ∏ i ∈ Finset.range n, ∏ j ∈ Finset.Ico (i + 1) n,
        ∏ r ∈ Finset.range (μ.rowLen i - μ.rowLen j),
          ((1 - q ^ r * t ^ (j - i + 1)) / (1 - q ^ r * t ^ (j - i))) := by
  have hhook_ne :
      (∏ b ∈ μ.cells, (1 - q ^ μ.armLength b * t ^ (μ.legLength b + 1))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr hhook
  have hrhs_ne : (∏ i ∈ Finset.range n, ∏ j ∈ Finset.Ico (i + 1) n,
      ∏ r ∈ Finset.range (μ.rowLen i - μ.rowLen j), (1 - q ^ r * t ^ (j - i))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i hi ↦
      Finset.prod_ne_zero_iff.mpr fun j hj ↦
        Finset.prod_ne_zero_iff.mpr fun r hr ↦ hrhs i hi j hj r hr
  rw [Finset.prod_div_distrib]
  have hR : (∏ i ∈ Finset.range n, ∏ j ∈ Finset.Ico (i + 1) n,
        ∏ r ∈ Finset.range (μ.rowLen i - μ.rowLen j),
          ((1 - q ^ r * t ^ (j - i + 1)) / (1 - q ^ r * t ^ (j - i)))) =
      (∏ i ∈ Finset.range n, ∏ j ∈ Finset.Ico (i + 1) n,
          ∏ r ∈ Finset.range (μ.rowLen i - μ.rowLen j), (1 - q ^ r * t ^ (j - i + 1))) /
        (∏ i ∈ Finset.range n, ∏ j ∈ Finset.Ico (i + 1) n,
          ∏ r ∈ Finset.range (μ.rowLen i - μ.rowLen j), (1 - q ^ r * t ^ (j - i))) := by
    simp only [Finset.prod_div_distrib]
  rw [hR, div_eq_div_iff hhook_ne hrhs_ne, mul_comm (∏ i ∈ Finset.range n, _)]
  exact ellipticVersion_cross_mul hμ q t

end EllipticVersion

/-! ### Specialization `q = t` Recovering Polynomial Version II -/

section SelfSpecialization

/-- Denominator-free telescoping along `r ∈ [0, d)` when `q = t`:
`(1 - t ^ (d + m)) * ∏ r < d, (1 - t ^ r * t ^ m) =
 (1 - t ^ m) * ∏ r < d, (1 - t ^ r * t ^ (m + 1))`. -/
theorem prod_range_q_eq_t_telescope_cross_mul {R : Type*} [CommRing R] (t : R) (d m : ℕ) :
    (1 - t ^ (d + m)) * (∏ r ∈ Finset.range d, (1 - t ^ r * t ^ m)) =
      (1 - t ^ m) * (∏ r ∈ Finset.range d, (1 - t ^ r * t ^ (m + 1))) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Nat.succ_add]
    have hpow : t ^ d * t ^ (m + 1) = t ^ (d + m + 1) := by
      rw [← pow_add, add_assoc]
    have hstep : t ^ d * t ^ m = t ^ (d + m) := (pow_add t d m).symm
    calc
      (1 - t ^ (d + m + 1)) * ((∏ r ∈ Finset.range d, (1 - t ^ r * t ^ m)) * (1 - t ^ d * t ^ m))
        = (1 - t ^ (d + m + 1)) *
            ((1 - t ^ (d + m)) * (∏ r ∈ Finset.range d, (1 - t ^ r * t ^ m))) := by
          rw [hstep]; ring
      _ = (1 - t ^ (d + m + 1)) *
            ((1 - t ^ m) * (∏ r ∈ Finset.range d, (1 - t ^ r * t ^ (m + 1)))) := by rw [ih]
      _ = (1 - t ^ m) *
            ((∏ r ∈ Finset.range d, (1 - t ^ r * t ^ (m + 1))) * (1 - t ^ d * t ^ (m + 1))) := by
          rw [hpow]; ring

/-- Quotient form of the `q = t` right-hand side telescoping (L1291–1297). -/
theorem prod_range_q_eq_t_telescope {K : Type*} [Field K] {t : K} {d m : ℕ}
    (hm : 1 - t ^ m ≠ 0) (hr : ∀ r ∈ Finset.range d, 1 - t ^ r * t ^ m ≠ 0) :
    ∏ r ∈ Finset.range d, ((1 - t ^ r * t ^ (m + 1)) / (1 - t ^ r * t ^ m)) =
      (1 - t ^ (d + m)) / (1 - t ^ m) := by
  have hden : (∏ r ∈ Finset.range d, (1 - t ^ r * t ^ m)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr hr
  rw [Finset.prod_div_distrib, div_eq_div_iff hden hm, mul_comm]
  exact (prod_range_q_eq_t_telescope_cross_mul t d m).symm

/-- **Reduction `q = t`**: specializing `ellipticVersion` at `q = t` reduces the LHS powers to
`t ^ (n + coarm(b) - coleg(b))` and `t ^ (arm(b) + leg(b) + 1)` and telescopes the RHS product to
recover `polynomialVersionII` (L1289–1297). -/
theorem ellipticVersion_self_implies_polynomialVersionII {K : Type*} [Field K]
    {μ : YoungDiagram} {n : ℕ} (hμ : μ.colLen 0 ≤ n) {t : K}
    (hhook : ∀ b ∈ μ.cells, 1 - t ^ (μ.armLength b + μ.legLength b + 1) ≠ 0)
    (hdiff : ∀ i ∈ Finset.range n, ∀ j ∈ Finset.Ico (i + 1) n, 1 - t ^ (j - i) ≠ 0)
    (hrhs : ∀ i ∈ Finset.range n, ∀ j ∈ Finset.Ico (i + 1) n,
      ∀ r ∈ Finset.range (μ.rowLen i - μ.rowLen j), 1 - t ^ r * t ^ (j - i) ≠ 0) :
    ∏ b ∈ μ.cells,
        ((1 - t ^ (n + μ.coarmLength b - μ.colegLength b)) /
          (1 - t ^ (μ.armLength b + μ.legLength b + 1))) =
      ∏ i ∈ Finset.range n, ∏ j ∈ Finset.Ico (i + 1) n,
        ((1 - t ^ (μ.rowLen i - μ.rowLen j + (j - i))) / (1 - t ^ (j - i))) := by
  have hhook_e : ∀ b ∈ μ.cells,
      1 - t ^ μ.armLength b * t ^ (μ.legLength b + 1) ≠ 0 := by
    intro b hb
    rw [← pow_add, ← add_assoc]
    exact hhook b hb
  have hell := ellipticVersion hμ hhook_e hrhs
  have hL : ∏ b ∈ μ.cells,
        ((1 - t ^ (n + μ.coarmLength b - μ.colegLength b)) /
          (1 - t ^ (μ.armLength b + μ.legLength b + 1))) =
      ∏ b ∈ μ.cells,
        ((1 - t ^ μ.coarmLength b * t ^ (n - μ.colegLength b)) /
          (1 - t ^ μ.armLength b * t ^ (μ.legLength b + 1))) := by
    refine Finset.prod_congr rfl fun b hb ↦ ?_
    have hb_mem : b ∈ μ := (YoungDiagram.mem_cells _).mp hb
    have hcoleg : μ.colegLength b ≤ n := by
      rw [YoungDiagram.colegLength_eq_fst hb_mem]
      exact ((YoungDiagram.lt_colLen_zero_of_mem hb_mem).trans_le hμ).le
    rw [← pow_add, ← pow_add, ← add_assoc, show μ.coarmLength b + (n - μ.colegLength b) =
      n + μ.coarmLength b - μ.colegLength b by omega]
  have hR : (∏ i ∈ Finset.range n, ∏ j ∈ Finset.Ico (i + 1) n,
        ∏ r ∈ Finset.range (μ.rowLen i - μ.rowLen j),
          ((1 - t ^ r * t ^ (j - i + 1)) / (1 - t ^ r * t ^ (j - i)))) =
      ∏ i ∈ Finset.range n, ∏ j ∈ Finset.Ico (i + 1) n,
        ((1 - t ^ (μ.rowLen i - μ.rowLen j + (j - i))) / (1 - t ^ (j - i))) :=
    Finset.prod_congr rfl fun i hi ↦ Finset.prod_congr rfl fun j hj ↦
      prod_range_q_eq_t_telescope (hdiff i hi j hj) (hrhs i hi j hj)
  exact hL.trans (hell.trans hR)

end SelfSpecialization

/-! ### Concrete `(5, 4, 4, 3, 2)` Elliptic Examples (`fig:RHS`–`fig:addmissingfactors`) -/

section Witnesses

/-- Concrete cell-wise cancellation witness (L1372–1377) on `lambda54432` with `n = 5` at
0-indexed box `(0, 4)` (1-indexed `(1, 5)`): the column-tail product telescopes cleanly to
`(1 - q^0 * t^5) / (1 - q^0 * t^1)` over `ℚ` when `(q, t) = (2, 3)`. -/
theorem lambda54432_cell_0_4_cancel_witness :
    lambda54432.armLength (0, 4) = 0 ∧
      lambda54432.legLength (0, 4) = 0 ∧
      lambda54432.colegLength (0, 4) = 0 ∧
      lambda54432.colLen 4 = 1 ∧
      (∏ j ∈ Finset.Ico (lambda54432.colLen 4) 5,
          ((1 - (2 : ℚ) ^ lambda54432.armLength (0, 4) * (3 : ℚ) ^ (j - 0 + 1)) /
            (1 - (2 : ℚ) ^ lambda54432.armLength (0, 4) * (3 : ℚ) ^ (j - 0)))) =
        (1 - (2 : ℚ) ^ 0 * (3 : ℚ) ^ 5) / (1 - (2 : ℚ) ^ 0 * (3 : ℚ) ^ 1) := by
  have hrow0 : lambda54432.rowLen 0 = 5 := rowLen_lambda54432 0
  have hrow1 : lambda54432.rowLen 1 = 4 := rowLen_lambda54432 1
  have hmem : (0, 4) ∈ lambda54432 := by
    rw [YoungDiagram.mem_iff_lt_rowLen, hrow0]
    decide
  have hcol4 : lambda54432.colLen 4 = 1 := by
    have hlt0 : 0 < lambda54432.colLen 4 := YoungDiagram.mem_iff_lt_colLen.mp hmem
    have hnot1 : ¬ 1 < lambda54432.colLen 4 := by
      rw [← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen, hrow1]
      decide
    omega
  have harm : lambda54432.armLength (0, 4) = 0 := by
    rw [YoungDiagram.armLength_def]
    dsimp only
    rw [hrow0]
  have hleg : lambda54432.legLength (0, 4) = 0 := by
    rw [YoungDiagram.legLength_def]
    dsimp only
    rw [hcol4]
  have hcoleg : lambda54432.colegLength (0, 4) = 0 := YoungDiagram.colegLength_eq_fst hmem
  have hprod : (∏ j ∈ Finset.Ico (lambda54432.colLen 4) 5,
      ((1 - (2 : ℚ) ^ lambda54432.armLength (0, 4) * (3 : ℚ) ^ (j - 0 + 1)) /
        (1 - (2 : ℚ) ^ lambda54432.armLength (0, 4) * (3 : ℚ) ^ (j - 0)))) =
      (1 - (2 : ℚ) ^ 0 * (3 : ℚ) ^ 5) / (1 - (2 : ℚ) ^ 0 * (3 : ℚ) ^ 1) := by
    rw [hcol4, harm]
    norm_num [Finset.prod_Ico_succ_top]
  exact ⟨harm, hleg, hcoleg, hcol4, hprod⟩

/-- Counterexample to the literal printed denominator in `AkhyarGuoYuan.tex:1372–1376`
(`arXiv:2203.00223v1`, Section 3): in the `(1, 5)` cell display, `α_{14}` is misprinted at L1373
as `(1 - q^0 t^4)/(1 - q^0 t^4)` rather than `(1 - q^0 t^4)/(1 - q^0 t^3)`. At `(q, t) = (2, 3)`
over `ℚ`, the printed product evaluates to `1573 / 40 ≠ 121 = (1 - 2^0 * 3^5)/(1 - 2^0 * 3^1)`. -/
theorem lambda54432_cell_0_4_printed_counterexample :
    ((1 - (2 : ℚ) ^ 0 * (3 : ℚ) ^ 5) / (1 - (2 : ℚ) ^ 0 * (3 : ℚ) ^ 4)) *
        ((1 - (2 : ℚ) ^ 0 * (3 : ℚ) ^ 4) / (1 - (2 : ℚ) ^ 0 * (3 : ℚ) ^ 4)) *
        ((1 - (2 : ℚ) ^ 0 * (3 : ℚ) ^ 3) / (1 - (2 : ℚ) ^ 0 * (3 : ℚ) ^ 2)) *
        ((1 - (2 : ℚ) ^ 0 * (3 : ℚ) ^ 2) / (1 - (2 : ℚ) ^ 0 * (3 : ℚ) ^ 1)) =
      1573 / 40 ∧
    ((1 - (2 : ℚ) ^ 0 * (3 : ℚ) ^ 5) / (1 - (2 : ℚ) ^ 0 * (3 : ℚ) ^ 4)) *
        ((1 - (2 : ℚ) ^ 0 * (3 : ℚ) ^ 4) / (1 - (2 : ℚ) ^ 0 * (3 : ℚ) ^ 4)) *
        ((1 - (2 : ℚ) ^ 0 * (3 : ℚ) ^ 3) / (1 - (2 : ℚ) ^ 0 * (3 : ℚ) ^ 2)) *
        ((1 - (2 : ℚ) ^ 0 * (3 : ℚ) ^ 2) / (1 - (2 : ℚ) ^ 0 * (3 : ℚ) ^ 1)) ≠
      (1 - (2 : ℚ) ^ 0 * (3 : ℚ) ^ 5) / (1 - (2 : ℚ) ^ 0 * (3 : ℚ) ^ 1) := by
  norm_num

/-- Concrete non-vacuity witness over `ℚ` at `(q, t) = (2, 3)` for `ellipticVersion` on
`lambda54432` and `n = 5` (Figures –). -/
theorem ellipticVersion_fiveFourFourThreeTwo_witness :
    (∀ b ∈ lambda54432.cells,
        1 - (2 : ℚ) ^ lambda54432.armLength b * (3 : ℚ) ^ (lambda54432.legLength b + 1) ≠ 0) ∧
      ∏ b ∈ lambda54432.cells,
          ((1 - (2 : ℚ) ^ lambda54432.coarmLength b *
              (3 : ℚ) ^ (5 - lambda54432.colegLength b)) /
            (1 - (2 : ℚ) ^ lambda54432.armLength b *
              (3 : ℚ) ^ (lambda54432.legLength b + 1))) =
        ∏ i ∈ Finset.range 5, ∏ j ∈ Finset.Ico (i + 1) 5,
          ∏ r ∈ Finset.range (lambda54432.rowLen i - lambda54432.rowLen j),
            ((1 - (2 : ℚ) ^ r * (3 : ℚ) ^ (j - i + 1)) /
              (1 - (2 : ℚ) ^ r * (3 : ℚ) ^ (j - i))) := by
  have hcol0 : lambda54432.colLen 0 ≤ 5 := lambda54432_witness.2.2.2.2.2.2.1.le
  have hterm_ne : ∀ (a b : ℕ), 1 ≤ b → 1 - (2 : ℚ) ^ a * (3 : ℚ) ^ b ≠ 0 := by
    intro a b hb
    have h2 : (1 : ℚ) ≤ (2 : ℚ) ^ a := one_le_pow₀ (by norm_num)
    have h3 : (3 : ℚ) ≤ (3 : ℚ) ^ b := le_self_pow₀ (by norm_num) (by omega)
    have hmul : (3 : ℚ) ≤ (2 : ℚ) ^ a * (3 : ℚ) ^ b := by nlinarith
    linarith
  have hhook : ∀ b ∈ lambda54432.cells,
      1 - (2 : ℚ) ^ lambda54432.armLength b * (3 : ℚ) ^ (lambda54432.legLength b + 1) ≠ 0 :=
    fun b _ ↦ hterm_ne _ _ (Nat.succ_le_succ (Nat.zero_le _))
  have hrhs : ∀ i ∈ Finset.range 5, ∀ j ∈ Finset.Ico (i + 1) 5,
      ∀ r ∈ Finset.range (lambda54432.rowLen i - lambda54432.rowLen j),
        1 - (2 : ℚ) ^ r * (3 : ℚ) ^ (j - i) ≠ 0 :=
    fun i _ j hj r _ ↦ hterm_ne _ _ (by have := Finset.mem_Ico.mp hj; omega)
  exact ⟨hhook, ellipticVersion hcol0 hhook hrhs⟩

end Witnesses

end Papers.arxiv_2203_00223
