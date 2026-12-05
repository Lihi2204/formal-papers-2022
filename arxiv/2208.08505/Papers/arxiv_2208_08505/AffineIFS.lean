module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kiko Kawamura, Tobey Mathis,
   "$\Delta$-revolving sequences and self-similar sets in the plane", arXiv:2208.08505,
   https://arxiv.org/abs/2208.08505. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.IteratedFunctionSystem.PostCriticallyFinite

/-!
# Complex Affine Iterated Function Systems and Series Coding Representations

This module formalizes finite complex affine iterated function systems (IFSs) on $\mathbb{C}$ and
their infinite series coding representations from Section 1 (Eq. (1.1)) and Section 3 (Lemma 3.1)
of Kawamura and Mathis (`arXiv:2208.08505v1`), building on `Dynamics.IsHyperbolicIFS`,
`Dynamics.IsHyperbolicIFS.attractor`, `Dynamics.IsContractingSimilarity`, `Dynamics.wordMap`,
`Dynamics.seqRestrict`, and `Dynamics.IsCodingMap`:
1. **Complex affine IFS and attractors**: `Papers.arxiv_2208_08505.complexAffineIFS`,
   hyperbolicity `Papers.arxiv_2208_08505.isHyperbolicIFSWith_complexAffineIFS` and
   `Papers.arxiv_2208_08505.isHyperbolicIFS_complexAffineIFS`, contracting similarity
   `Papers.arxiv_2208_08505.isContractingSimilarity_complexAffineIFS`, and the compact attractor
   `Papers.arxiv_2208_08505.complexAffineAttractor` with self-similarity
   `Papers.arxiv_2208_08505.iUnion_image_complexAffineAttractor` and fixed-point uniqueness
   `Papers.arxiv_2208_08505.eq_complexAffineAttractor_of_iUnion_image_eq`.
2. **Digit counts**: `Papers.arxiv_2208_08505.digitCount` counting occurrences of a digit
   $k \in \mathrm{Fin}\,m$ in the first $n$ terms of $x : \mathbb{N} \to \mathrm{Fin}\,m$,
   together with its recurrence (`digitCount_zero`, `digitCount_succ_eq`, `digitCount_succ_ne`),
   total sum `Papers.arxiv_2208_08505.sum_digitCount`, and product-to-power identity
   `Papers.arxiv_2208_08505.prod_pow_digitCount_eq_prod_range`.
3. **Series coding map and attractor characterizations**:
   `Papers.arxiv_2208_08505.complexAffineSeries`, summability
   `Papers.arxiv_2208_08505.summable_complexAffineSeries`, exact finite-prefix iteration
   `Papers.arxiv_2208_08505.wordMap_complexAffineIFS_seqRestrict_zero`, limit convergence
   `Papers.arxiv_2208_08505.tendsto_wordMap_complexAffineIFS_zero`, prepend equivariance
   `Papers.arxiv_2208_08505.complexAffineSeries_seqPrepend`, continuity
   `Papers.arxiv_2208_08505.continuous_complexAffineSeries`, the coding map theorem
   `Papers.arxiv_2208_08505.isCodingMap_complexAffineSeries`, the limit coding formula
   `Papers.arxiv_2208_08505.complexAffineAttractor_eq_range_limit`, and the series coding
   formula `Papers.arxiv_2208_08505.complexAffineAttractor_eq_range_series` and
   `Papers.arxiv_2208_08505.complexAffineAttractor_eq_series_set`.
4. **Concrete witnesses on $\mathbb{C}$**: positive contracting witness
   `Papers.arxiv_2208_08505.halfAffineTwo`
   (`Papers.arxiv_2208_08505.isHyperbolicIFS_halfAffineTwo`,
   `Papers.arxiv_2208_08505.zero_mem_complexAffineAttractor_halfAffineTwo`,
   `Papers.arxiv_2208_08505.one_mem_complexAffineAttractor_halfAffineTwo`) and negative
   non-contracting witness `Papers.arxiv_2208_08505.idAffineTwo`
   (`Papers.arxiv_2208_08505.not_isHyperbolicIFS_idAffineTwo`).

## Main declarations

- `Papers.arxiv_2208_08505.complexAffineIFS`,
  `Papers.arxiv_2208_08505.isContractingSimilarity_complexAffineIFS`,
  `Papers.arxiv_2208_08505.isHyperbolicIFSWith_complexAffineIFS`,
  `Papers.arxiv_2208_08505.isHyperbolicIFS_complexAffineIFS`,
  `Papers.arxiv_2208_08505.complexAffineAttractor`,
  `Papers.arxiv_2208_08505.iUnion_image_complexAffineAttractor`,
  `Papers.arxiv_2208_08505.eq_complexAffineAttractor_of_iUnion_image_eq`:
  complex affine IFS maps, hyperbolicity, and the Hutchinson–Barnsley attractor.
- `Papers.arxiv_2208_08505.digitCount`, `Papers.arxiv_2208_08505.digitCount_succ_eq`,
  `Papers.arxiv_2208_08505.digitCount_succ_ne`, `Papers.arxiv_2208_08505.sum_digitCount`,
  `Papers.arxiv_2208_08505.prod_pow_digitCount_eq_prod_range`: finite-prefix digit multiplicity
  API.
- `Papers.arxiv_2208_08505.complexAffineSeries`,
  `Papers.arxiv_2208_08505.summable_complexAffineSeries`,
  `Papers.arxiv_2208_08505.wordMap_complexAffineIFS_seqRestrict_zero`,
  `Papers.arxiv_2208_08505.tendsto_wordMap_complexAffineIFS_zero`,
  `Papers.arxiv_2208_08505.complexAffineSeries_seqPrepend`,
  `Papers.arxiv_2208_08505.continuous_complexAffineSeries`,
  `Papers.arxiv_2208_08505.isCodingMap_complexAffineSeries`,
  `Papers.arxiv_2208_08505.complexAffineAttractor_eq_range_limit`,
  `Papers.arxiv_2208_08505.complexAffineAttractor_eq_range_series`,
  `Papers.arxiv_2208_08505.complexAffineAttractor_eq_series_set`: series coding map and
  limit/series characterizations of the attractor.
- `Papers.arxiv_2208_08505.halfAffineTwo`,
  `Papers.arxiv_2208_08505.halfAffineTwo_norm_lt_one`,
  `Papers.arxiv_2208_08505.isHyperbolicIFS_halfAffineTwo`,
  `Papers.arxiv_2208_08505.zero_mem_complexAffineAttractor_halfAffineTwo`,
  `Papers.arxiv_2208_08505.one_mem_complexAffineAttractor_halfAffineTwo`,
  `Papers.arxiv_2208_08505.idAffineTwo`,
  `Papers.arxiv_2208_08505.not_isHyperbolicIFS_idAffineTwo`: concrete positive and negative
  witnesses on $\mathbb{C}$.

## Source correspondence

- `8-16-2022-delta-revolving.tex` (`arXiv:2208.08505v1`):
  - Section 1 (Eq. (1.1)):
    `Papers.arxiv_2208_08505.iUnion_image_complexAffineAttractor`,
    `Papers.arxiv_2208_08505.wordMap_complexAffineIFS_seqRestrict_zero`,
    `Papers.arxiv_2208_08505.tendsto_wordMap_complexAffineIFS_zero`,
    `Papers.arxiv_2208_08505.complexAffineAttractor_eq_range_limit`.
  - Section 3 (Lemma 3.1, Eqs. (3.1)–(3.2)):
    `Papers.arxiv_2208_08505.complexAffineIFS`,
    `Papers.arxiv_2208_08505.isHyperbolicIFSWith_complexAffineIFS`,
    `Papers.arxiv_2208_08505.isHyperbolicIFS_complexAffineIFS`,
    `Papers.arxiv_2208_08505.complexAffineAttractor`, `Papers.arxiv_2208_08505.digitCount`,
    `Papers.arxiv_2208_08505.sum_digitCount`,
    `Papers.arxiv_2208_08505.prod_pow_digitCount_eq_prod_range`,
    `Papers.arxiv_2208_08505.complexAffineSeries`,
    `Papers.arxiv_2208_08505.summable_complexAffineSeries`,
    `Papers.arxiv_2208_08505.complexAffineSeries_seqPrepend`,
    `Papers.arxiv_2208_08505.continuous_complexAffineSeries`,
    `Papers.arxiv_2208_08505.isCodingMap_complexAffineSeries`,
    `Papers.arxiv_2208_08505.complexAffineAttractor_eq_range_series`,
    `Papers.arxiv_2208_08505.complexAffineAttractor_eq_series_set`.
-/

public section

namespace Papers.arxiv_2208_08505

open Dynamics Set TopologicalSpace Filter
open scoped NNReal Topology

section ComplexAffineIFS

/-- The $m$-branch complex affine iterated function system $\psi_k(z) = \alpha_k z + c_k$ on
$\mathbb{C}$ for $k \in \mathrm{Fin}\,m$. -/
def complexAffineIFS {m : ℕ} (α c : Fin m → ℂ) (k : Fin m) (z : ℂ) : ℂ :=
  α k * z + c k

/-- Definitional equality for `Papers.arxiv_2208_08505.complexAffineIFS`. -/
lemma complexAffineIFS_def {m : ℕ} (α c : Fin m → ℂ) :
    complexAffineIFS α c = fun k z ↦ α k * z + c k := by
  ext k z
  exact complexAffineIFS.eq_1 α c k z

/-- Pointwise evaluation of `Papers.arxiv_2208_08505.complexAffineIFS`. -/
@[simp, grind =]
lemma complexAffineIFS_apply {m : ℕ} (α c : Fin m → ℂ) (k : Fin m) (z : ℂ) :
    complexAffineIFS α c k z = α k * z + c k :=
  complexAffineIFS.eq_1 α c k z

private lemma dist_complexAffineIFS {m : ℕ} (α c : Fin m → ℂ) (k : Fin m) (z₁ z₂ : ℂ) :
    dist (complexAffineIFS α c k z₁) (complexAffineIFS α c k z₂) = ‖α k‖ * dist z₁ z₂ := by
  simp only [complexAffineIFS_apply, dist_eq_norm, add_sub_add_right_eq_sub, ← mul_sub, norm_mul]

/-- Each branch $\psi_k(z) = \alpha_k z + c_k$ with $0 < \|\alpha_k\| < 1$ is a contracting
similarity on $\mathbb{C}$ with ratio $\|\alpha_k\|$. -/
theorem isContractingSimilarity_complexAffineIFS {m : ℕ} {α : Fin m → ℂ} {k : Fin m}
    (hα₀ : 0 < ‖α k‖) (hα₁ : ‖α k‖ < 1) (c : Fin m → ℂ) :
    IsContractingSimilarity ‖α k‖ (complexAffineIFS α c k) :=
  ⟨hα₀, hα₁, fun z₁ z₂ ↦ dist_complexAffineIFS α c k z₁ z₂⟩

/-- A nonempty finite family of complex affine contractions $\psi_k(z) = \alpha_k z + c_k$ with
$\|\alpha_k\| < 1$ is hyperbolic with contraction factor $\max_k \|\alpha_k\|$. -/
theorem isHyperbolicIFSWith_complexAffineIFS {m : ℕ} [NeZero m] {α : Fin m → ℂ}
    (hα : ∀ k, ‖α k‖ < 1) (c : Fin m → ℂ) :
    IsHyperbolicIFSWith (Finset.univ.sup' Finset.univ_nonempty fun k : Fin m ↦ ‖α k‖₊)
      (complexAffineIFS α c) := by
  refine ⟨(Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun k _ ↦ ?_, fun k ↦ ?_⟩
  · exact NNReal.coe_lt_coe.mp (by simpa using hα k)
  · refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
    rw [dist_complexAffineIFS]
    refine mul_le_mul_of_nonneg_right ?_ dist_nonneg
    exact NNReal.coe_le_coe.mpr
      (Finset.le_sup' (fun j : Fin m ↦ ‖α j‖₊) (Finset.mem_univ k))

/-- Any finite family of complex affine contractions $\psi_k(z) = \alpha_k z + c_k$ with
$\|\alpha_k\| < 1$ is a hyperbolic IFS on $\mathbb{C}$. -/
theorem isHyperbolicIFS_complexAffineIFS {m : ℕ} {α : Fin m → ℂ}
    (hα : ∀ k, ‖α k‖ < 1) (c : Fin m → ℂ) :
    IsHyperbolicIFS (complexAffineIFS α c) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨0, zero_lt_one, fun k ↦ Fin.elim0 k⟩
  · have : NeZero m := ⟨hm.ne'⟩
    exact (isHyperbolicIFSWith_complexAffineIFS hα c).isHyperbolicIFS

/-- The unique nonempty compact attractor in $\mathbb{C}$ generated by the complex affine IFS
`Papers.arxiv_2208_08505.complexAffineIFS α c` when $m \ge 1$ and $\|\alpha_k\| < 1$ for all
$k$. -/
noncomputable def complexAffineAttractor {m : ℕ} [NeZero m] {α : Fin m → ℂ}
    (hα : ∀ k, ‖α k‖ < 1) (c : Fin m → ℂ) : TopologicalSpace.NonemptyCompacts ℂ :=
  (isHyperbolicIFS_complexAffineIFS hα c).attractor

/-- Definitional equality for `Papers.arxiv_2208_08505.complexAffineAttractor`. -/
lemma complexAffineAttractor_def {m : ℕ} [NeZero m] {α : Fin m → ℂ}
    (hα : ∀ k, ‖α k‖ < 1) (c : Fin m → ℂ) :
    complexAffineAttractor hα c = (isHyperbolicIFS_complexAffineIFS hα c).attractor :=
  complexAffineAttractor.eq_1 hα c

/-- Self-similarity equation $\bigcup_{k \in \mathrm{Fin}\,m} \psi_k(E) = E$ for
`Papers.arxiv_2208_08505.complexAffineAttractor hα c`. -/
theorem iUnion_image_complexAffineAttractor {m : ℕ} [NeZero m] {α : Fin m → ℂ}
    (hα : ∀ k, ‖α k‖ < 1) (c : Fin m → ℂ) :
    (⋃ k : Fin m, complexAffineIFS α c k '' (complexAffineAttractor hα c : Set ℂ)) =
      (complexAffineAttractor hα c : Set ℂ) :=
  iUnion_image_attractor (isHyperbolicIFS_complexAffineIFS hα c)

/-- Any nonempty compact subset $B \subseteq \mathbb{C}$ satisfying
$\bigcup_{k} \psi_k(B) = B$ equals `Papers.arxiv_2208_08505.complexAffineAttractor hα c`. -/
theorem eq_complexAffineAttractor_of_iUnion_image_eq {m : ℕ} [NeZero m] {α : Fin m → ℂ}
    (hα : ∀ k, ‖α k‖ < 1) (c : Fin m → ℂ) {B : TopologicalSpace.NonemptyCompacts ℂ}
    (hB : (⋃ k : Fin m, complexAffineIFS α c k '' (B : Set ℂ)) = (B : Set ℂ)) :
    B = complexAffineAttractor hα c :=
  eq_attractor_of_iUnion_image_eq (isHyperbolicIFS_complexAffineIFS hα c) hB

end ComplexAffineIFS

section DigitCount

/-- The number $I_k(x, n)$ of occurrences of digit $k \in \mathrm{Fin}\,m$ among the first $n$
terms $x_0, \dots, x_{n - 1}$ of $x : \mathbb{N} \to \mathrm{Fin}\,m$. -/
def digitCount {m : ℕ} (k : Fin m) (x : ℕ → Fin m) (n : ℕ) : ℕ :=
  (Finset.filter (fun j ↦ x j = k) (Finset.range n)).card

/-- Definitional equality for `Papers.arxiv_2208_08505.digitCount`. -/
lemma digitCount_def {m : ℕ} (k : Fin m) (x : ℕ → Fin m) (n : ℕ) :
    digitCount k x n = (Finset.filter (fun j ↦ x j = k) (Finset.range n)).card :=
  digitCount.eq_1 k x n

/-- At prefix length $0$, every digit count vanishes. -/
@[simp, grind =]
lemma digitCount_zero {m : ℕ} (k : Fin m) (x : ℕ → Fin m) :
    digitCount k x 0 = 0 := by
  simp [digitCount]

/-- When $x_n = k$, `Papers.arxiv_2208_08505.digitCount k x (n + 1)` increments by $1$. -/
lemma digitCount_succ_eq {m : ℕ} {k : Fin m} {x : ℕ → Fin m} {n : ℕ} (h : x n = k) :
    digitCount k x (n + 1) = digitCount k x n + 1 := by
  rw [digitCount_def, Finset.range_add_one, Finset.filter_insert]
  simp [h, digitCount_def]

/-- When $x_n \ne k$, `Papers.arxiv_2208_08505.digitCount k x (n + 1)` equals
`Papers.arxiv_2208_08505.digitCount k x n`. -/
lemma digitCount_succ_ne {m : ℕ} {k : Fin m} {x : ℕ → Fin m} {n : ℕ} (h : x n ≠ k) :
    digitCount k x (n + 1) = digitCount k x n := by
  rw [digitCount_def, Finset.range_add_one, Finset.filter_insert]
  simp [h, digitCount_def]

/-- Total count identity: $\sum_{k \in \mathrm{Fin}\,m} \mathrm{digitCount}\,k\,x\,n = n$. -/
theorem sum_digitCount {m : ℕ} (x : ℕ → Fin m) (n : ℕ) :
    ∑ k : Fin m, digitCount k x n = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hpart : ∀ k : Fin m,
        digitCount k x (n + 1) = digitCount k x n + if x n = k then 1 else 0 := fun k ↦ by
      by_cases h : x n = k
      · simp [digitCount_succ_eq h, h]
      · simp [digitCount_succ_ne h, h]
    simp_rw [hpart, Finset.sum_add_distrib, ih, Finset.sum_ite_eq, Finset.mem_univ]
    simp

/-- Product-to-power identity in any commutative monoid:
$\prod_{k \in \mathrm{Fin}\,m} f(k)^{\mathrm{digitCount}\,k\,x\,n} = \prod_{j < n} f(x_j)$. -/
theorem prod_pow_digitCount_eq_prod_range {M : Type*} [CommMonoid M] {m : ℕ}
    (f : Fin m → M) (x : ℕ → Fin m) (n : ℕ) :
    ∏ k : Fin m, (f k) ^ digitCount k x n = ∏ j ∈ Finset.range n, f (x j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ← ih]
    rw [← Finset.mul_prod_erase Finset.univ
      (fun k : Fin m ↦ (f k) ^ digitCount k x (n + 1)) (Finset.mem_univ (x n))]
    rw [digitCount_succ_eq rfl, pow_succ']
    have herase :
        ∏ k ∈ Finset.univ.erase (x n), (f k) ^ digitCount k x (n + 1) =
          ∏ k ∈ Finset.univ.erase (x n), (f k) ^ digitCount k x n :=
      Finset.prod_congr rfl fun k hk ↦ by
        rw [digitCount_succ_ne (Finset.ne_of_mem_erase hk).symm]
    rw [herase, mul_assoc,
      Finset.mul_prod_erase Finset.univ (fun k : Fin m ↦ (f k) ^ digitCount k x n)
        (Finset.mem_univ (x n)),
      mul_comm]

end DigitCount

section SeriesCoding

/-- The complex affine coding series
$\pi(x) = \sum_{n = 0}^{\infty} c_{x_n} \prod_{k \in \mathrm{Fin}\,m} \alpha_k^{I_k(x, n)}$. -/
noncomputable def complexAffineSeries {m : ℕ} (α c : Fin m → ℂ) (x : ℕ → Fin m) : ℂ :=
  ∑' n : ℕ, c (x n) * ∏ k : Fin m, (α k) ^ digitCount k x n

/-- Definitional equality for `Papers.arxiv_2208_08505.complexAffineSeries`. -/
lemma complexAffineSeries_def {m : ℕ} (α c : Fin m → ℂ) :
    complexAffineSeries α c =
      fun x : ℕ → Fin m ↦ ∑' n : ℕ, c (x n) * ∏ k : Fin m, (α k) ^ digitCount k x n := by
  ext x
  exact complexAffineSeries.eq_1 α c x

/-- Pointwise series expansion of `Papers.arxiv_2208_08505.complexAffineSeries`. -/
lemma complexAffineSeries_apply {m : ℕ} (α c : Fin m → ℂ) (x : ℕ → Fin m) :
    complexAffineSeries α c x =
      ∑' n : ℕ, c (x n) * ∏ k : Fin m, (α k) ^ digitCount k x n :=
  complexAffineSeries.eq_1 α c x

private lemma sup_nnnorm_lt_one {m : ℕ} {α : Fin m → ℂ} (hα : ∀ k, ‖α k‖ < 1) :
    ((Finset.univ.sup fun k : Fin m ↦ ‖α k‖₊ : ℝ≥0) : ℝ) < 1 :=
  NNReal.coe_lt_one.mpr <| (Finset.sup_lt_iff (bot_lt_iff_ne_bot.mpr one_ne_zero)).mpr
    fun k _ ↦ NNReal.coe_lt_coe.mp (by simpa using hα k)

private lemma norm_complexAffineSeries_term_le {m : ℕ} (α c : Fin m → ℂ) (x : ℕ → Fin m)
    (n : ℕ) :
    ‖c (x n) * ∏ k : Fin m, (α k) ^ digitCount k x n‖ ≤
      (∑ k : Fin m, ‖c k‖) * ((Finset.univ.sup fun k : Fin m ↦ ‖α k‖₊ : ℝ≥0) : ℝ) ^ n := by
  let ρ : ℝ := ((Finset.univ.sup fun k : Fin m ↦ ‖α k‖₊ : ℝ≥0) : ℝ)
  have hle : ∀ k : Fin m, ‖α k‖ ≤ ρ := fun k ↦
    NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun j : Fin m ↦ ‖α j‖₊) (Finset.mem_univ k))
  rw [prod_pow_digitCount_eq_prod_range, norm_mul, norm_prod]
  refine mul_le_mul
    (Finset.single_le_sum (fun k _ ↦ norm_nonneg (c k)) (Finset.mem_univ (x n))) ?_
    (Finset.prod_nonneg fun j _ ↦ norm_nonneg (α (x j)))
    (Finset.sum_nonneg fun k _ ↦ norm_nonneg (c k))
  calc ∏ j ∈ Finset.range n, ‖α (x j)‖
      ≤ ∏ _j ∈ Finset.range n, ρ :=
        Finset.prod_le_prod₀ (fun j _ ↦ norm_nonneg (α (x j))) fun j _ ↦ hle (x j)
    _ = ρ ^ n := by simp

/-- When $\|\alpha_k\| < 1$ for all $k \in \mathrm{Fin}\,m$, the coding series
$\sum_{n = 0}^\infty c_{x_n} \prod_k \alpha_k^{\mathrm{digitCount}\,k\,x\,n}$ is summable. -/
theorem summable_complexAffineSeries {m : ℕ} {α : Fin m → ℂ}
    (hα : ∀ k, ‖α k‖ < 1) (c : Fin m → ℂ) (x : ℕ → Fin m) :
    Summable (fun n : ℕ ↦ c (x n) * ∏ k : Fin m, (α k) ^ digitCount k x n) :=
  Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (NNReal.coe_nonneg _) (sup_nnnorm_lt_one hα)).mul_left _)
    (norm_complexAffineSeries_term_le α c x)

private lemma wordMap_complexAffineIFS {m : ℕ} (α c : Fin m → ℂ) (w : Word (Fin m)) (z : ℂ) :
    wordMap (complexAffineIFS α c) w z =
      wordProd α w * z + wordMap (complexAffineIFS α c) w 0 := by
  induction w with
  | nil => simp
  | cons k u ih =>
    simp only [wordMap_cons, Function.comp_apply, complexAffineIFS_apply, wordProd_cons, ih]
    ring

/-- Finite-prefix iteration of `Papers.arxiv_2208_08505.complexAffineIFS` starting from $0$
equals the $n$-th partial sum of `Papers.arxiv_2208_08505.complexAffineSeries`. -/
theorem wordMap_complexAffineIFS_seqRestrict_zero {m : ℕ} (α c : Fin m → ℂ)
    (x : ℕ → Fin m) (n : ℕ) :
    wordMap (complexAffineIFS α c) (seqRestrict x n) 0 =
      ∑ j ∈ Finset.range n, c (x j) * ∏ k : Fin m, (α k) ^ digitCount k x j := by
  suffices h : wordMap (complexAffineIFS α c) (seqRestrict x n) 0 =
      ∑ j ∈ Finset.range n, c (x j) * ∏ l ∈ Finset.range j, α (x l) by
    rw [h]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [prod_pow_digitCount_eq_prod_range]
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [seqRestrict_succ, wordMap_cons, Function.comp_apply, complexAffineIFS_apply, ih,
      Finset.sum_range_succ', Finset.prod_range_zero, mul_one, Finset.mul_sum]
    refine congrArg (· + c (x 0)) (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [Finset.prod_range_succ']
    simp only [seqShift_apply]
    ring

/-- The finite-prefix iterates $\psi_{x_0} \circ \cdots \circ \psi_{x_{n-1}}(0)$ converge to
`Papers.arxiv_2208_08505.complexAffineSeries α c x`. -/
theorem tendsto_wordMap_complexAffineIFS_zero {m : ℕ} {α : Fin m → ℂ}
    (hα : ∀ k, ‖α k‖ < 1) (c : Fin m → ℂ) (x : ℕ → Fin m) :
    Tendsto (fun n ↦ wordMap (complexAffineIFS α c) (seqRestrict x n) 0) atTop
      (𝓝 (complexAffineSeries α c x)) := by
  simp_rw [wordMap_complexAffineIFS_seqRestrict_zero]
  exact (summable_complexAffineSeries hα c x).hasSum.tendsto_sum_nat

/-- Symbolic shift equivariance: $\pi(k \cdot x) = \psi_k(\pi(x))$. -/
theorem complexAffineSeries_seqPrepend {m : ℕ} {α : Fin m → ℂ}
    (hα : ∀ k, ‖α k‖ < 1) (c : Fin m → ℂ) (k : Fin m) (x : ℕ → Fin m) :
    complexAffineSeries α c (seqPrepend k x) =
      complexAffineIFS α c k (complexAffineSeries α c x) := by
  rw [complexAffineSeries_apply,
    (summable_complexAffineSeries hα c (seqPrepend k x)).tsum_eq_zero_add]
  simp only [seqPrepend_zero, digitCount_zero, pow_zero, Finset.prod_const_one, mul_one,
    seqPrepend_succ, complexAffineIFS_apply]
  have htail :
      (∑' n : ℕ, c (x n) * ∏ j : Fin m, (α j) ^ digitCount j (seqPrepend k x) (n + 1)) =
        α k * complexAffineSeries α c x := by
    rw [complexAffineSeries_apply, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [prod_pow_digitCount_eq_prod_range, prod_pow_digitCount_eq_prod_range,
      Finset.prod_range_succ']
    simp only [seqPrepend_zero, seqPrepend_succ]
    ring
  rw [htail, add_comm]

private lemma complexAffineSeries_seqAppendWord {m : ℕ} {α : Fin m → ℂ}
    (hα : ∀ k, ‖α k‖ < 1) (c : Fin m → ℂ) (w : Word (Fin m)) (x : ℕ → Fin m) :
    complexAffineSeries α c (seqAppendWord w x) =
      wordMap (complexAffineIFS α c) w (complexAffineSeries α c x) := by
  induction w with
  | nil => rfl
  | cons k w ih => simp [complexAffineSeries_seqPrepend hα c, ih]

/-- Continuity of `Papers.arxiv_2208_08505.complexAffineSeries α c` on the product space
$\mathbb{N} \to \mathrm{Fin}\,m$ when $\|\alpha_k\| < 1$ for all $k$. -/
theorem continuous_complexAffineSeries {m : ℕ} {α : Fin m → ℂ}
    (hα : ∀ k, ‖α k‖ < 1) (c : Fin m → ℂ) :
    Continuous (complexAffineSeries α c) := by
  have hterm : ∀ n : ℕ, Continuous
      (fun x : ℕ → Fin m ↦ c (x n) * ∏ k : Fin m, (α k) ^ digitCount k x n) := fun n ↦ by
    have heq :
        (fun x : ℕ → Fin m ↦ c (x n) * ∏ k : Fin m, (α k) ^ digitCount k x n) =
          fun x : ℕ → Fin m ↦ c (x n) * ∏ j ∈ Finset.range n, α (x j) := by
      ext x
      rw [prod_pow_digitCount_eq_prod_range]
    rw [heq]
    exact (continuous_of_discreteTopology.comp (continuous_apply n)).mul
      (continuous_finsetProd _ fun j _ ↦
        continuous_of_discreteTopology.comp (continuous_apply j))
  exact continuous_tsum hterm
    ((summable_geometric_of_lt_one (NNReal.coe_nonneg _) (sup_nnnorm_lt_one hα)).mul_left _)
    (fun n x ↦ norm_complexAffineSeries_term_le α c x n)

/-- Series coding characterization of the attractor: for $m \ge 1$ and $\|\alpha_k\| < 1$,
the attractor of `Papers.arxiv_2208_08505.complexAffineIFS α c` equals
`Set.range (complexAffineSeries α c)`. -/
theorem complexAffineAttractor_eq_range_series {m : ℕ} [NeZero m] {α : Fin m → ℂ}
    (hα : ∀ k, ‖α k‖ < 1) (c : Fin m → ℂ) :
    (complexAffineAttractor hα c : Set ℂ) = Set.range (complexAffineSeries α c) := by
  let B : NonemptyCompacts ℂ :=
    ⟨⟨Set.range (complexAffineSeries α c),
        isCompact_range (continuous_complexAffineSeries hα c)⟩,
      Set.range_nonempty _⟩
  have hfix : (⋃ k : Fin m, complexAffineIFS α c k '' (B : Set ℂ)) = (B : Set ℂ) := by
    ext z
    simp only [B, NonemptyCompacts.coe_mk, SetLike.mem_coe, mem_iUnion, mem_image]
    constructor
    · rintro ⟨k, _, ⟨x, rfl⟩, rfl⟩
      exact ⟨seqPrepend k x, complexAffineSeries_seqPrepend hα c k x⟩
    · rintro ⟨x, rfl⟩
      refine ⟨x 0, complexAffineSeries α c (seqShift x), ⟨seqShift x, rfl⟩, ?_⟩
      rw [← complexAffineSeries_seqPrepend hα c, seqPrepend_zero_seqShift]
  exact congrArg SetLike.coe (eq_complexAffineAttractor_of_iUnion_image_eq hα c hfix).symm

/-- `Papers.arxiv_2208_08505.complexAffineSeries α c` is a symbolic coding map onto
`Papers.arxiv_2208_08505.complexAffineAttractor hα c`. -/
theorem isCodingMap_complexAffineSeries {m : ℕ} [NeZero m] {α : Fin m → ℂ}
    (hα : ∀ k, ‖α k‖ < 1) (c : Fin m → ℂ) :
    IsCodingMap (complexAffineIFS α c) (complexAffineAttractor hα c : Set ℂ)
      (complexAffineSeries α c) := by
  have hrange : Set.range (complexAffineSeries α c) = (complexAffineAttractor hα c : Set ℂ) :=
    (complexAffineAttractor_eq_range_series hα c).symm
  refine ⟨hrange, complexAffineSeries_seqPrepend hα c, fun x ↦ ?_⟩
  let hhyp := isHyperbolicIFSWith_complexAffineIFS hα c
  let K : Set ℂ := (complexAffineAttractor hα c : Set ℂ)
  have hK_comp : IsCompact K := (complexAffineAttractor hα c).isCompact
  have hmem : ∀ n : ℕ, complexAffineSeries α c x ∈
      ifsCell (complexAffineIFS α c) K (seqRestrict x n) := fun n ↦
    ⟨complexAffineSeries α c (seqShift^[n] x),
      by dsimp [K]; rw [← hrange]; exact mem_range_self _,
      by rw [← complexAffineSeries_seqAppendWord hα c, seqAppendWord_seqRestrict_seqShift]⟩
  refine Subset.antisymm (fun z hz ↦ ?_) (fun z hz ↦ hz ▸ mem_iInter.mpr hmem)
  let r : ℝ≥0 := Finset.univ.sup' Finset.univ_nonempty fun k : Fin m ↦ ‖α k‖₊
  have htend : Tendsto (fun n : ℕ ↦ (r : ℝ) ^ n * Metric.diam K) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (NNReal.coe_nonneg r)
      (NNReal.coe_lt_one.mpr hhyp.lt_one)).mul_const (Metric.diam K)
  have hle : ∀ n : ℕ, dist z (complexAffineSeries α c x) ≤ (r : ℝ) ^ n * Metric.diam K := by
    intro n
    calc dist z (complexAffineSeries α c x)
        ≤ Metric.diam (ifsCell (complexAffineIFS α c) K (seqRestrict x n)) :=
          Metric.dist_le_diam_of_mem (isCompact_ifsCell hhyp.continuous hK_comp _).isBounded
            (mem_iInter.mp hz n) (hmem n)
      _ ≤ (r : ℝ) ^ (seqRestrict x n).length * Metric.diam K :=
          diam_ifsCell_le hhyp hK_comp.isBounded (seqRestrict x n)
      _ = (r : ℝ) ^ n * Metric.diam K := by rw [length_seqRestrict]
  exact mem_singleton_iff.mpr (dist_le_zero.mp (ge_of_tendsto' htend hle))

/-- Limit coding characterization of the attractor: for $m \ge 1$ and $\|\alpha_k\| < 1$, the
attractor equals the set of limits
$\lim_{n \to \infty} (\psi_{x_0} \circ \cdots \circ \psi_{x_{n-1}})(0)$ over infinite sequences
$x : \mathbb{N} \to \mathrm{Fin}\,m$. -/
theorem complexAffineAttractor_eq_range_limit {m : ℕ} [NeZero m] {α : Fin m → ℂ}
    (hα : ∀ k, ‖α k‖ < 1) (c : Fin m → ℂ) :
    (complexAffineAttractor hα c : Set ℂ) =
      { z : ℂ | ∃ x : ℕ → Fin m,
        Tendsto (fun n ↦ wordMap (complexAffineIFS α c) (seqRestrict x n) 0) atTop (𝓝 z) } := by
  rw [complexAffineAttractor_eq_range_series hα c]
  ext z
  simp only [mem_range, mem_ofPred]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x, tendsto_wordMap_complexAffineIFS_zero hα c x⟩
  · rintro ⟨x, hx⟩
    exact ⟨x, tendsto_nhds_unique (tendsto_wordMap_complexAffineIFS_zero hα c x) hx⟩

/-- Explicit set-builder series representation of
`Papers.arxiv_2208_08505.complexAffineAttractor hα c` for $m \ge 1$ and $\|\alpha_k\| < 1$. -/
theorem complexAffineAttractor_eq_series_set {m : ℕ} [NeZero m] {α : Fin m → ℂ}
    (hα : ∀ k, ‖α k‖ < 1) (c : Fin m → ℂ) :
    (complexAffineAttractor hα c : Set ℂ) =
      { z : ℂ | ∃ x : ℕ → Fin m,
        z = ∑' n : ℕ, c (x n) * ∏ k : Fin m, (α k) ^ digitCount k x n } := by
  rw [complexAffineAttractor_eq_range_series hα c]
  ext z
  simp [complexAffineSeries_apply, eq_comm]

end SeriesCoding

section ConcreteWitnesses

/-- Concrete two-branch complex affine IFS $\psi_0(z) = \frac{1}{2} z$,
$\psi_1(z) = \frac{1}{2} z + \frac{1}{2}$ on $\mathbb{C}$. -/
noncomputable def halfAffineTwo : Fin 2 → ℂ → ℂ :=
  complexAffineIFS ![((1 / 2 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ)] ![0, ((1 / 2 : ℝ) : ℂ)]

/-- Definitional equality for `Papers.arxiv_2208_08505.halfAffineTwo`. -/
lemma halfAffineTwo_def :
    halfAffineTwo =
      complexAffineIFS ![((1 / 2 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ)] ![0, ((1 / 2 : ℝ) : ℂ)] :=
  halfAffineTwo.eq_1

/-- Pointwise evaluation of `Papers.arxiv_2208_08505.halfAffineTwo`. -/
@[simp, grind =]
lemma halfAffineTwo_apply (k : Fin 2) (z : ℂ) :
    halfAffineTwo k z = (2 : ℂ)⁻¹ * z + (k : ℂ) * (2 : ℂ)⁻¹ := by
  fin_cases k <;> simp [halfAffineTwo]

/-- Both contraction ratios of `Papers.arxiv_2208_08505.halfAffineTwo` have norm $1/2 < 1$. -/
lemma halfAffineTwo_norm_lt_one :
    ∀ k : Fin 2, ‖![((1 / 2 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ)] k‖ < 1 := by
  intro k
  fin_cases k <;> norm_num

/-- Positive witness: `Papers.arxiv_2208_08505.halfAffineTwo` is a hyperbolic IFS on
$\mathbb{C}$. -/
theorem isHyperbolicIFS_halfAffineTwo : IsHyperbolicIFS halfAffineTwo :=
  isHyperbolicIFS_complexAffineIFS halfAffineTwo_norm_lt_one ![0, ((1 / 2 : ℝ) : ℂ)]

/-- Positive witness: $0 \in \mathbb{C}$ lies in the attractor of
`Papers.arxiv_2208_08505.halfAffineTwo`. -/
theorem zero_mem_complexAffineAttractor_halfAffineTwo :
    (0 : ℂ) ∈
      (complexAffineAttractor halfAffineTwo_norm_lt_one ![0, ((1 / 2 : ℝ) : ℂ)] : Set ℂ) := by
  rw [complexAffineAttractor_eq_range_series]
  refine ⟨fun _ ↦ 0, ?_⟩
  simp [complexAffineSeries_apply]

/-- Positive witness: $1 \in \mathbb{C}$ lies in the attractor of
`Papers.arxiv_2208_08505.halfAffineTwo`. -/
theorem one_mem_complexAffineAttractor_halfAffineTwo :
    (1 : ℂ) ∈
      (complexAffineAttractor halfAffineTwo_norm_lt_one ![0, ((1 / 2 : ℝ) : ℂ)] : Set ℂ) := by
  rw [complexAffineAttractor_eq_range_series]
  refine ⟨fun _ ↦ 1, ?_⟩
  rw [complexAffineSeries_apply]
  have hterm : ∀ n : ℕ,
      (![0, ((1 / 2 : ℝ) : ℂ)] (1 : Fin 2)) *
        ∏ k : Fin 2, (![((1 / 2 : ℝ) : ℂ), ((1 / 2 : ℝ) : ℂ)] k) ^
          digitCount k (fun _ ↦ (1 : Fin 2)) n =
      ((1 / 2 : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ) ^ n := fun n ↦ by
    rw [prod_pow_digitCount_eq_prod_range]
    simp [Finset.prod_const]
  simp_rw [hterm, tsum_mul_left,
    tsum_geometric_of_norm_lt_one (by norm_num : ‖((1 / 2 : ℝ) : ℂ)‖ < 1)]
  norm_num

/-- Concrete two-branch identity IFS $\psi_0(z) = \psi_1(z) = z$ on $\mathbb{C}$. -/
def idAffineTwo : Fin 2 → ℂ → ℂ :=
  complexAffineIFS ![1, 1] ![0, 0]

/-- Definitional equality for `Papers.arxiv_2208_08505.idAffineTwo`. -/
lemma idAffineTwo_def : idAffineTwo = complexAffineIFS ![1, 1] ![0, 0] :=
  idAffineTwo.eq_1

/-- Pointwise evaluation of `Papers.arxiv_2208_08505.idAffineTwo`. -/
@[simp, grind =]
lemma idAffineTwo_apply (k : Fin 2) (z : ℂ) : idAffineTwo k z = z := by
  fin_cases k <;> simp [idAffineTwo]

/-- Negative witness: `Papers.arxiv_2208_08505.idAffineTwo` is not a hyperbolic IFS on
$\mathbb{C}$. -/
theorem not_isHyperbolicIFS_idAffineTwo : ¬ IsHyperbolicIFS idAffineTwo := by
  rintro ⟨r, hr⟩
  have hdist := hr.dist_le_mul 0 (1 : ℂ) (0 : ℂ)
  simp only [idAffineTwo_apply, dist_zero_right, norm_one, mul_one] at hdist
  exact (NNReal.coe_lt_one.mpr hr.lt_one).not_ge hdist

end ConcreteWitnesses

end Papers.arxiv_2208_08505
