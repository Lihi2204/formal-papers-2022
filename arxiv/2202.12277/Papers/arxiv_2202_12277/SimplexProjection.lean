module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Grand-Clément, Christian Kroer,
   "Solving Optimization Problems with Blackwell Approachability", arXiv:2202.12277,
   https://arxiv.org/abs/2202.12277, DOI: https://doi.org/10.1287/moor.2023.1376. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.Optimization.Conic.PolarDistance
public import PaperLib.Optimization.FirstOrder.SemismoothSimplex

/-!
# Simplex Lifted Cone Polar Characterization and Exact $O(n \log n)$ Projection

This module formalizes the simplex specialization of the conic lifting projection problem for the
Conic Blackwell Algorithm (`CBA` and `CBA+`), establishing the closed-form polar cone, the reduced
one-dimensional optimization and KKT threshold equation, and an exact sorting-based projection
algorithm onto both the polar cone and the lifted simplex cone via Moreau's orthogonal
decomposition:

1. **Simplex Euclidean norm radius and lifted cone**:
   - `Papers.«arxiv-2202.12277».norm_le_one_of_mem_stdSimplex` and
     `Papers.«arxiv-2202.12277».sSup_norm_stdSimplex`:
     every vector in `Optimization.stdSimplex ι` has Euclidean norm at most `1`, and the supremum
     norm over `Optimization.stdSimplex ι` equals `1` whenever `[Nonempty ι]`.
   - `Papers.«arxiv-2202.12277».simplexLiftedCone`: perspective conic lifting of
     `Optimization.stdSimplex ι`
     at height `κ = 1` via `ProperCone.liftedCone`, together with `simplexLiftedCone_def`,
     `mem_simplexLiftedCone_iff`, and the coordinate characterization
     `mem_simplexLiftedCone_iff_coords`.
2. **Closed-form polar cone**:
   - `Papers.«arxiv-2202.12277».mem_polar_simplexLiftedCone_iff` and
     `Papers.«arxiv-2202.12277».mem_polar_simplexLiftedCone_iff_sup'`:
     `y ∈ (simplexLiftedCone ι).polar ↔ ∀ i, y.snd i ≤ -y.fst` (and equivalently
     `Finset.univ.sup' Finset.univ_nonempty (fun i ↦ y.snd i) ≤ -y.fst` for `[Nonempty ι]`).
3. **Reduced one-dimensional objective and KKT equation**:
   - `Papers.«arxiv-2202.12277».simplexPolarSnd`,
     `Papers.«arxiv-2202.12277».simplexPolarSnd_sub_eq_posPart`, and
     `Papers.«arxiv-2202.12277».simplexPolarSnd_optimal`: optimal second component
     `i ↦ min (-yTilde) (uHat i)` minimizing `‖yHat - uHat‖ ^ 2` subject to `∀ i, yHat i ≤ -yTilde`.
   - `Papers.«arxiv-2202.12277».simplexDualObj` and `Papers.«arxiv-2202.12277».simplexRootEq`: the
     reduced objective
     `φ(yTilde) = (yTilde - u.fst) ^ 2 + ∑ i, max (u.snd i + yTilde) 0 ^ 2` and the strictly
     increasing continuous KKT map `yTilde ↦ yTilde + ∑ i, max (u.snd i + yTilde) 0`, with unique
     root `Papers.«arxiv-2202.12277».existsUnique_simplexRootEq`.
   - `Papers.«arxiv-2202.12277».simplexPolar_proj_eq_of_mem_polar` and
     `Papers.«arxiv-2202.12277».simplexPolar_proj_eq_of_root`: exact characterization of both
     `(simplexLiftedCone ι).polar.proj u` and `(simplexLiftedCone ι).proj u` (as well as global
     minimality of `simplexDualObj u` at the KKT root).
4. **Exact sorting-based $O(n \log n)$ algorithm on `Fin n`**:
   - `Papers.«arxiv-2202.12277».simplexActiveCount`,
     `Papers.«arxiv-2202.12277».simplexThresholdFast`,
     `Papers.«arxiv-2202.12277».simplexPolarProjFast`, and
     `Papers.«arxiv-2202.12277».simplexConeProjFast`: explicit
     descending-sort prefix-sum algorithm using `Tuple.sortDesc`.
   - `Papers.«arxiv-2202.12277».simplexRootEq_simplexThresholdFast`,
     `Papers.«arxiv-2202.12277».simplexPolarProjFast_eq_polar_proj`, and
     `Papers.«arxiv-2202.12277».simplexConeProjFast_eq_proj`: exact equality with the Hilbert
     projections
     `(simplexLiftedCone (Fin n)).polar.proj` and `(simplexLiftedCone (Fin n)).proj` for all `u`.
5. **Nontrivial witnesses**:
   - Concrete evaluations on `Fin 2` (both inside and outside the polar cone) and on `Fin 3`
     (unsorted input with partial active set `k = 2`).

## Main declarations

- `Papers.«arxiv-2202.12277».norm_le_one_of_mem_stdSimplex`,
  `Papers.«arxiv-2202.12277».sSup_norm_stdSimplex`,
  `Papers.«arxiv-2202.12277».simplexLiftedCone`, `Papers.«arxiv-2202.12277».simplexLiftedCone_def`,
  `Papers.«arxiv-2202.12277».mem_simplexLiftedCone_iff`,
  `Papers.«arxiv-2202.12277».mem_simplexLiftedCone_iff_coords`.
- `Papers.«arxiv-2202.12277».mem_polar_simplexLiftedCone_iff`,
  `Papers.«arxiv-2202.12277».mem_polar_simplexLiftedCone_iff_sup'`.
- `Papers.«arxiv-2202.12277».simplexPolarSnd`, `Papers.«arxiv-2202.12277».simplexPolarSnd_def`,
  `Papers.«arxiv-2202.12277».simplexPolarSnd_apply`,
  `Papers.«arxiv-2202.12277».simplexPolarSnd_sub_eq_posPart`,
  `Papers.«arxiv-2202.12277».simplexPolarSnd_optimal`, `Papers.«arxiv-2202.12277».simplexDualObj`,
  `Papers.«arxiv-2202.12277».simplexDualObj_def`, `Papers.«arxiv-2202.12277».simplexDualObj_apply`,
  `Papers.«arxiv-2202.12277».norm_sub_toLp_simplexPolarSnd_sq`,
  `Papers.«arxiv-2202.12277».simplexRootEq`,
  `Papers.«arxiv-2202.12277».simplexRootEq_def`, `Papers.«arxiv-2202.12277».simplexRootEq_apply`,
  `Papers.«arxiv-2202.12277».strictMono_simplexRootEq`,
  `Papers.«arxiv-2202.12277».continuous_simplexRootEq`,
  `Papers.«arxiv-2202.12277».existsUnique_simplexRootEq`,
  `Papers.«arxiv-2202.12277».simplexPolar_proj_eq_of_mem_polar`,
  `Papers.«arxiv-2202.12277».simplexPolar_proj_eq_of_root`.
- `Papers.«arxiv-2202.12277».simplexActiveCount`,
  `Papers.«arxiv-2202.12277».simplexActiveCount_def`,
  `Papers.«arxiv-2202.12277».simplexActiveCount_apply`,
  `Papers.«arxiv-2202.12277».simplexThresholdFast`,
  `Papers.«arxiv-2202.12277».simplexThresholdFast_def`,
  `Papers.«arxiv-2202.12277».simplexThresholdFast_apply`,
  `Papers.«arxiv-2202.12277».simplexRootEq_simplexThresholdFast`,
  `Papers.«arxiv-2202.12277».simplexPolarProjFast`,
  `Papers.«arxiv-2202.12277».simplexPolarProjFast_def`,
  `Papers.«arxiv-2202.12277».simplexPolarProjFast_apply`,
  `Papers.«arxiv-2202.12277».simplexPolarProjFast_of_mem_polar`,
  `Papers.«arxiv-2202.12277».simplexPolarProjFast_of_not_mem_polar`,
  `Papers.«arxiv-2202.12277».simplexConeProjFast`,
  `Papers.«arxiv-2202.12277».simplexConeProjFast_def`,
  `Papers.«arxiv-2202.12277».simplexConeProjFast_apply`,
  `Papers.«arxiv-2202.12277».simplexPolarProjFast_eq_polar_proj`,
  `Papers.«arxiv-2202.12277».simplexConeProjFast_eq_proj`.
- `Papers.«arxiv-2202.12277».simplexLiftedCone_fin2_mem_polar_proj_witness`,
  `Papers.«arxiv-2202.12277».simplexLiftedCone_fin2_not_mem_polar_proj_witness`,
  `Papers.«arxiv-2202.12277».simplexLiftedCone_fin3_sorting_proj_witness`.

## Source correspondence

Anchored to `arXiv:2202.12277`:

- `\label{lem:simplex-C-polar}` (`efficient-implementation.tex:17-19`,
  `appendices.tex:204-213`):
  `Papers.«arxiv-2202.12277».norm_le_one_of_mem_stdSimplex`,
  `Papers.«arxiv-2202.12277».sSup_norm_stdSimplex`,
  `Papers.«arxiv-2202.12277».simplexLiftedCone`,
  `Papers.«arxiv-2202.12277».mem_simplexLiftedCone_iff_coords`,
  `Papers.«arxiv-2202.12277».mem_polar_simplexLiftedCone_iff`,
  `Papers.«arxiv-2202.12277».mem_polar_simplexLiftedCone_iff_sup'`.
- `\label{eq:projection-onto-C-polar-simplex}`, `\label{eq:y-hat-of-y-tilde}`,
  `\label{eq:function-phi}`, `\label{eq:simple-eq-y-tilde}`
  (`efficient-implementation.tex:22-24`, `appendices.tex:216-239`):
  `Papers.«arxiv-2202.12277».simplexPolarSnd`,
  `Papers.«arxiv-2202.12277».simplexPolarSnd_sub_eq_posPart`,
  `Papers.«arxiv-2202.12277».simplexPolarSnd_optimal`, `Papers.«arxiv-2202.12277».simplexDualObj`,
  `Papers.«arxiv-2202.12277».norm_sub_toLp_simplexPolarSnd_sq`,
  `Papers.«arxiv-2202.12277».simplexRootEq`,
  `Papers.«arxiv-2202.12277».existsUnique_simplexRootEq`,
  `Papers.«arxiv-2202.12277».simplexPolar_proj_eq_of_mem_polar`,
  `Papers.«arxiv-2202.12277».simplexPolar_proj_eq_of_root`.
- `\label{prop:proj-simplex}` (`efficient-implementation.tex:26-29`,
  `appendices.tex:214-241`):
  `Papers.«arxiv-2202.12277».simplexActiveCount`, `Papers.«arxiv-2202.12277».simplexThresholdFast`,
  `Papers.«arxiv-2202.12277».simplexPolarProjFast`, `Papers.«arxiv-2202.12277».simplexConeProjFast`,
  `Papers.«arxiv-2202.12277».simplexPolarProjFast_eq_polar_proj`,
  `Papers.«arxiv-2202.12277».simplexConeProjFast_eq_proj`.
-/

@[expose] public section

namespace Papers.arxiv_2202_12277

/-! ### 1. Simplex norm radius and lifted cone -/

section LiftedCone

private lemma single_one_mem_stdSimplex {ι : Type*} [Fintype ι] [DecidableEq ι] (i₀ : ι) :
    EuclideanSpace.single i₀ (1 : ℝ) ∈ Optimization.stdSimplex ι := by
  rw [Optimization.mem_stdSimplex_iff]
  refine ⟨fun i ↦ ?_, ?_⟩
  · rcases eq_or_ne i i₀ with rfl | hne <;> simp [*]
  · rw [Finset.sum_eq_single i₀]
    · simp
    · intro j _ hji
      simp [hji]
    · intro hi
      exact absurd (Finset.mem_univ i₀) hi

/-- Every point in the standard probability simplex `Optimization.stdSimplex ι` has Euclidean
norm at most `1`. -/
theorem norm_le_one_of_mem_stdSimplex {ι : Type*} [Fintype ι]
    {x : EuclideanSpace ℝ ι} (hx : x ∈ Optimization.stdSimplex ι) : ‖x‖ ≤ 1 := by
  obtain ⟨hnn, hsum⟩ := Optimization.mem_stdSimplex_iff.mp hx
  refine (sq_le_sq₀ (norm_nonneg x) zero_le_one).mp ?_
  rw [EuclideanSpace.norm_sq_eq, one_pow]
  calc
    ∑ i : ι, ‖x i‖ ^ 2 = ∑ i : ι, x i ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs]
    _ ≤ ∑ i : ι, x i := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hle : x i ≤ 1 := hsum ▸ Finset.single_le_sum (fun j _ ↦ hnn j) (Finset.mem_univ i)
      nlinarith [hnn i]
    _ = 1 := hsum

/-- On any nonempty finite index type `ι`, the supremum Euclidean norm over the standard
probability simplex `Optimization.stdSimplex ι` equals `1`, attained at any coordinate basis
vector `EuclideanSpace.single i₀ 1`. -/
theorem sSup_norm_stdSimplex (ι : Type*) [Fintype ι] [Nonempty ι] :
    sSup (norm '' Optimization.stdSimplex ι) = 1 := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let e : EuclideanSpace ℝ ι := EuclideanSpace.single i₀ 1
  have he_mem : e ∈ Optimization.stdSimplex ι := single_one_mem_stdSimplex i₀
  have he_norm : ‖e‖ = 1 := by simp [e]
  have hbdd : BddAbove (norm '' Optimization.stdSimplex ι) :=
    ⟨1, by rintro _ ⟨x, hx, rfl⟩; exact norm_le_one_of_mem_stdSimplex hx⟩
  have hne : (norm '' Optimization.stdSimplex ι).Nonempty := ⟨‖e‖, e, he_mem, rfl⟩
  refine le_antisymm (csSup_le hne ?_) ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact norm_le_one_of_mem_stdSimplex hx
  · rw [← he_norm]
    exact le_csSup hbdd ⟨e, he_mem, rfl⟩

/-- The perspective conic lifting of the standard probability simplex `Optimization.stdSimplex ι`
at height `1` inside `WithLp 2 (ℝ × EuclideanSpace ℝ ι)`. -/
noncomputable def simplexLiftedCone (ι : Type*) [Fintype ι] :
    ProperCone ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ ι)) :=
  ProperCone.liftedCone 1 zero_lt_one Optimization.convex_stdSimplex
    Optimization.isClosed_stdSimplex Optimization.isCompact_stdSimplex.isBounded

/-- Definitional equality for `simplexLiftedCone`. -/
lemma simplexLiftedCone_def (ι : Type*) [Fintype ι] :
    simplexLiftedCone ι =
      ProperCone.liftedCone 1 zero_lt_one Optimization.convex_stdSimplex
        Optimization.isClosed_stdSimplex Optimization.isCompact_stdSimplex.isBounded :=
  rfl

/-- Membership characterization for `simplexLiftedCone`. -/
@[simp, grind =]
lemma mem_simplexLiftedCone_iff {ι : Type*} [Fintype ι]
    {z : WithLp 2 (ℝ × EuclideanSpace ℝ ι)} :
    z ∈ simplexLiftedCone ι ↔
      (z.fst = 0 ∧ z.snd = 0) ∨
        (0 < z.fst ∧ (1 / z.fst) • z.snd ∈ Optimization.stdSimplex ι) := by
  rw [simplexLiftedCone_def]
  exact ProperCone.mem_liftedCone_iff

/-- Coordinatewise membership characterization of `simplexLiftedCone ι`: a vector `z` lies in the
lifted simplex cone if and only if every coordinate of `z.snd` is nonnegative and their sum equals
`z.fst`. -/
theorem mem_simplexLiftedCone_iff_coords {ι : Type*} [Fintype ι]
    {z : WithLp 2 (ℝ × EuclideanSpace ℝ ι)} :
    z ∈ simplexLiftedCone ι ↔ (∀ i, 0 ≤ z.snd i) ∧ ∑ i, z.snd i = z.fst := by
  constructor
  · intro hz
    rcases mem_simplexLiftedCone_iff.mp hz with ⟨h0, h1⟩ | ⟨hpos, hmem⟩
    · simp [h0, h1]
    · obtain ⟨hnn, hsum⟩ := Optimization.mem_stdSimplex_iff.mp hmem
      refine ⟨fun i ↦ ?_, ?_⟩
      · have hi := hnn i
        simp only [PiLp.smul_apply, smul_eq_mul, one_div] at hi
        exact nonneg_of_mul_nonneg_right hi (inv_pos.mpr hpos)
      · simp only [PiLp.smul_apply, smul_eq_mul, one_div, ← Finset.mul_sum] at hsum
        calc
          ∑ i, z.snd i = z.fst * (z.fst⁻¹ * ∑ i, z.snd i) := by field_simp [hpos.ne']
          _ = z.fst := by rw [hsum, mul_one]
  · rintro ⟨hnn, hsum⟩
    rw [mem_simplexLiftedCone_iff]
    have hfst_nn : 0 ≤ z.fst := hsum ▸ Finset.sum_nonneg fun i _ ↦ hnn i
    rcases eq_or_lt_of_le hfst_nn with h0 | hpos
    · refine Or.inl ⟨h0.symm, ?_⟩
      ext i
      have hsum0 : ∑ j, z.snd j = 0 := hsum.trans h0.symm
      exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hnn j).mp hsum0 i (Finset.mem_univ i)
    · refine Or.inr ⟨hpos, Optimization.mem_stdSimplex_iff.mpr ⟨fun i ↦ ?_, ?_⟩⟩
      · simp only [PiLp.smul_apply, smul_eq_mul]
        exact mul_nonneg (div_nonneg zero_le_one hpos.le) (hnn i)
      · simp only [PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum, hsum]
        exact div_mul_cancel₀ 1 hpos.ne'

end LiftedCone

/-! ### 2. Polar cone characterization -/

section PolarCone

/-- Closed-form polar cone characterization for `simplexLiftedCone ι`: a vector `y` belongs to the
polar cone if and only if every coordinate `y.snd i` is at most `-y.fst`. -/
theorem mem_polar_simplexLiftedCone_iff {ι : Type*} [Fintype ι]
    {y : WithLp 2 (ℝ × EuclideanSpace ℝ ι)} :
    y ∈ (simplexLiftedCone ι).polar ↔ ∀ i, y.snd i ≤ -y.fst := by
  rw [simplexLiftedCone_def, ProperCone.mem_polar_liftedCone_iff]
  constructor
  · intro h i
    classical
    have hi := h (EuclideanSpace.single i 1) (single_one_mem_stdSimplex i)
    rw [one_mul, PiLp.inner_apply] at hi
    have hinner : ∑ j : ι, inner ℝ ((EuclideanSpace.single i (1 : ℝ)) j) (y.snd j) = y.snd i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [hji]
      · intro hi_not
        exact absurd (Finset.mem_univ i) hi_not
    rw [hinner] at hi
    linarith
  · intro h x hx
    obtain ⟨hnn, hsum⟩ := Optimization.mem_stdSimplex_iff.mp hx
    have hinner_le : inner ℝ x y.snd ≤ -y.fst := by
      rw [PiLp.inner_apply]
      calc
        ∑ i : ι, inner ℝ (x i) (y.snd i) = ∑ i : ι, y.snd i * x i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [RCLike.inner_apply, conj_trivial]
        _ ≤ ∑ i : ι, (-y.fst) * x i :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (h i) (hnn i)
        _ = (-y.fst) * ∑ i : ι, x i := (Finset.mul_sum _ _ _).symm
        _ = -y.fst := by rw [hsum, mul_one]
    linarith

/-- Finite-maximum form of the polar cone characterization on any nonempty finite index type `ι`. -/
theorem mem_polar_simplexLiftedCone_iff_sup' {ι : Type*} [Fintype ι] [Nonempty ι]
    {y : WithLp 2 (ℝ × EuclideanSpace ℝ ι)} :
    y ∈ (simplexLiftedCone ι).polar ↔
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ y.snd i) ≤ -y.fst := by
  rw [mem_polar_simplexLiftedCone_iff, Finset.sup'_le_iff]
  simp

end PolarCone

/-! ### 3. Reduced one-dimensional objective and KKT equation -/

section ReducedOptimization

/-- Optimal second component `i ↦ min (-yTilde) (uHat i)` for the polar simplex projection at
fixed first coordinate `yTilde`. -/
def simplexPolarSnd {ι : Type*} (uHat : EuclideanSpace ℝ ι) (yTilde : ℝ) :
    EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (fun i ↦ min (-yTilde) (uHat i))

/-- Definitional equality for `simplexPolarSnd`. -/
lemma simplexPolarSnd_def {ι : Type*} (uHat : EuclideanSpace ℝ ι) (yTilde : ℝ) :
    simplexPolarSnd uHat yTilde = WithLp.toLp 2 (fun i ↦ min (-yTilde) (uHat i)) :=
  rfl

/-- Coordinatewise evaluation of `simplexPolarSnd`. -/
@[simp, grind =]
lemma simplexPolarSnd_apply {ι : Type*} (uHat : EuclideanSpace ℝ ι) (yTilde : ℝ) (i : ι) :
    simplexPolarSnd uHat yTilde i = min (-yTilde) (uHat i) :=
  rfl

/-- Residual identity `(uHat - simplexPolarSnd uHat yTilde) i = max (uHat i + yTilde) 0`. -/
theorem simplexPolarSnd_sub_eq_posPart {ι : Type*} (uHat : EuclideanSpace ℝ ι) (yTilde : ℝ)
    (i : ι) :
    (uHat - simplexPolarSnd uHat yTilde) i = max (uHat i + yTilde) 0 := by
  simp only [PiLp.sub_apply, simplexPolarSnd_apply]
  rcases le_total (-yTilde) (uHat i) with h | h
  · rw [min_eq_left h, max_eq_left (by linarith)]
    ring
  · rw [min_eq_right h, sub_self, max_eq_right (by linarith)]

/-- Optimality of `simplexPolarSnd uHat yTilde` among all vectors `yHat` satisfying
`∀ i, yHat i ≤ -yTilde`. -/
theorem simplexPolarSnd_optimal {ι : Type*} [Fintype ι] (uHat : EuclideanSpace ℝ ι) (yTilde : ℝ)
    {yHat : EuclideanSpace ℝ ι} (hy : ∀ i, yHat i ≤ -yTilde) :
    ‖simplexPolarSnd uHat yTilde - uHat‖ ^ 2 ≤ ‖yHat - uHat‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [PiLp.sub_apply, simplexPolarSnd_apply, Real.norm_eq_abs, sq_abs]
  rcases le_total (-yTilde) (uHat i) with h | h
  · rw [min_eq_left h]
    have hyi := hy i
    nlinarith
  · rw [min_eq_right h, sub_self, zero_pow two_ne_zero]
    exact sq_nonneg _

/-- Reduced one-dimensional objective
`yTilde ↦ (yTilde - u.fst) ^ 2 + ∑ i, max (u.snd i + yTilde) 0 ^ 2` for projection onto
`(simplexLiftedCone ι).polar`. -/
def simplexDualObj {ι : Type*} [Fintype ι]
    (u : WithLp 2 (ℝ × EuclideanSpace ℝ ι)) (yTilde : ℝ) : ℝ :=
  (yTilde - u.fst) ^ 2 + ∑ i, (max (u.snd i + yTilde) 0) ^ 2

/-- Unapplied definitional equality for `simplexDualObj`. -/
lemma simplexDualObj_def {ι : Type*} [Fintype ι] (u : WithLp 2 (ℝ × EuclideanSpace ℝ ι)) :
    simplexDualObj u = fun yTilde ↦ (yTilde - u.fst) ^ 2 + ∑ i, (max (u.snd i + yTilde) 0) ^ 2 :=
  rfl

/-- Evaluation formula for `simplexDualObj`. -/
@[simp, grind =]
lemma simplexDualObj_apply {ι : Type*} [Fintype ι]
    (u : WithLp 2 (ℝ × EuclideanSpace ℝ ι)) (yTilde : ℝ) :
    simplexDualObj u yTilde = (yTilde - u.fst) ^ 2 + ∑ i, (max (u.snd i + yTilde) 0) ^ 2 :=
  rfl

/-- Squared Euclidean distance from `u` to `WithLp.toLp 2 (yTilde, simplexPolarSnd u.snd yTilde)`
equals `simplexDualObj u yTilde`. -/
theorem norm_sub_toLp_simplexPolarSnd_sq {ι : Type*} [Fintype ι]
    (u : WithLp 2 (ℝ × EuclideanSpace ℝ ι)) (yTilde : ℝ) :
    ‖WithLp.toLp 2 (yTilde, simplexPolarSnd u.snd yTilde) - u‖ ^ 2 = simplexDualObj u yTilde := by
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.sub_fst, WithLp.sub_snd, WithLp.toLp_fst,
    WithLp.toLp_snd, Real.norm_eq_abs, sq_abs, EuclideanSpace.norm_sq_eq, simplexDualObj_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsub := simplexPolarSnd_sub_eq_posPart u.snd yTilde i
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs] at hsub ⊢
  change (simplexPolarSnd u.snd yTilde i - u.snd i) ^ 2 = max (u.snd i + yTilde) 0 ^ 2
  rw [← hsub]
  ring

/-- Strictly increasing KKT threshold map `yTilde ↦ yTilde + ∑ i, max (u.snd i + yTilde) 0`
characterizing the optimal first coordinate `yStar` of the polar simplex projection. -/
def simplexRootEq {ι : Type*} [Fintype ι]
    (u : WithLp 2 (ℝ × EuclideanSpace ℝ ι)) (yTilde : ℝ) : ℝ :=
  yTilde + ∑ i, max (u.snd i + yTilde) 0

/-- Unapplied definitional equality for `simplexRootEq`. -/
lemma simplexRootEq_def {ι : Type*} [Fintype ι] (u : WithLp 2 (ℝ × EuclideanSpace ℝ ι)) :
    simplexRootEq u = fun yTilde ↦ yTilde + ∑ i, max (u.snd i + yTilde) 0 :=
  rfl

/-- Evaluation formula for `simplexRootEq`. -/
@[simp, grind =]
lemma simplexRootEq_apply {ι : Type*} [Fintype ι]
    (u : WithLp 2 (ℝ × EuclideanSpace ℝ ι)) (yTilde : ℝ) :
    simplexRootEq u yTilde = yTilde + ∑ i, max (u.snd i + yTilde) 0 :=
  rfl

/-- The KKT threshold map `simplexRootEq u` is strictly increasing on `ℝ`. -/
theorem strictMono_simplexRootEq {ι : Type*} [Fintype ι]
    (u : WithLp 2 (ℝ × EuclideanSpace ℝ ι)) : StrictMono (simplexRootEq u) := by
  intro a b hab
  simp only [simplexRootEq_apply]
  have hsum : ∑ i : ι, max (u.snd i + a) 0 ≤ ∑ i : ι, max (u.snd i + b) 0 :=
    Finset.sum_le_sum fun i _ ↦ max_le_max_right 0 (by linarith)
  linarith

/-- The KKT threshold map `simplexRootEq u` is continuous on `ℝ`. -/
theorem continuous_simplexRootEq {ι : Type*} [Fintype ι]
    (u : WithLp 2 (ℝ × EuclideanSpace ℝ ι)) : Continuous (simplexRootEq u) := by
  rw [simplexRootEq_def]
  exact continuous_id.add
    (continuous_finsetSum Finset.univ fun i _ ↦ (continuous_const.add continuous_id).max
      continuous_const)

/-- For every `u : WithLp 2 (ℝ × EuclideanSpace ℝ ι)`, the KKT equation
`simplexRootEq u yStar = u.fst` admits a unique real solution `yStar`. -/
theorem existsUnique_simplexRootEq {ι : Type*} [Fintype ι]
    (u : WithLp 2 (ℝ × EuclideanSpace ℝ ι)) :
    ∃! yStar : ℝ, simplexRootEq u yStar = u.fst := by
  let S : ℝ := ∑ i : ι, max (u.snd i + u.fst) 0
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ le_max_right _ _
  have hab : u.fst - S ≤ u.fst := by linarith
  have hfa : simplexRootEq u (u.fst - S) ≤ u.fst := by
    rw [simplexRootEq_apply]
    have hsum : ∑ i : ι, max (u.snd i + (u.fst - S)) 0 ≤ S :=
      Finset.sum_le_sum fun i _ ↦ max_le_max_right 0 (by linarith)
    linarith
  have hfb : u.fst ≤ simplexRootEq u u.fst := by
    rw [simplexRootEq_apply]
    linarith
  obtain ⟨yStar, -, hyStar⟩ :=
    intermediate_value_Icc hab (continuous_simplexRootEq u).continuousOn ⟨hfa, hfb⟩
  exact ⟨yStar, hyStar, fun y hy ↦ (strictMono_simplexRootEq u).injective (hy.trans hyStar.symm)⟩

/-- When `u` already belongs to `(simplexLiftedCone ι).polar`, the polar projection fixes `u` and
the primal lifted-cone projection vanishes. -/
theorem simplexPolar_proj_eq_of_mem_polar {ι : Type*} [Fintype ι]
    {u : WithLp 2 (ℝ × EuclideanSpace ℝ ι)} (hu : u ∈ (simplexLiftedCone ι).polar) :
    (simplexLiftedCone ι).polar.proj u = u ∧ (simplexLiftedCone ι).proj u = 0 :=
  ⟨ProperCone.proj_of_mem hu, ProperCone.proj_eq_zero_iff.mpr hu⟩

/-- Exact KKT characterization of the projections onto `(simplexLiftedCone ι).polar` and
`simplexLiftedCone ι` outside the polar cone: if `u ∉ (simplexLiftedCone ι).polar` and
`simplexRootEq u yStar = u.fst`, then `yStar < u.fst`,
`WithLp.toLp 2 (yStar, simplexPolarSnd u.snd yStar)` is the polar projection, its residual is the
primal projection, and `yStar` globally minimizes `simplexDualObj u`. -/
theorem simplexPolar_proj_eq_of_root {ι : Type*} [Fintype ι]
    {u : WithLp 2 (ℝ × EuclideanSpace ℝ ι)} (hu : u ∉ (simplexLiftedCone ι).polar)
    {yStar : ℝ} (hroot : simplexRootEq u yStar = u.fst) :
    yStar < u.fst ∧
      WithLp.toLp 2 (yStar, simplexPolarSnd u.snd yStar) = (simplexLiftedCone ι).polar.proj u ∧
      u - WithLp.toLp 2 (yStar, simplexPolarSnd u.snd yStar) = (simplexLiftedCone ι).proj u ∧
      ∀ y : ℝ, simplexDualObj u yStar ≤ simplexDualObj u y := by
  have hlt : yStar < u.fst := by
    by_contra hge
    push Not at hge
    rw [mem_polar_simplexLiftedCone_iff] at hu
    push Not at hu
    obtain ⟨i₀, hi₀⟩ := hu
    have hpos_i₀ : 0 < max (u.snd i₀ + yStar) 0 := lt_max_of_lt_left (by linarith)
    have hpos_sum : 0 < ∑ i : ι, max (u.snd i + yStar) 0 :=
      lt_of_lt_of_le hpos_i₀
        (Finset.single_le_sum (f := fun i : ι ↦ max (u.snd i + yStar) 0)
          (fun i _ ↦ le_max_right _ _) (Finset.mem_univ i₀))
    rw [simplexRootEq_apply] at hroot
    linarith
  let p : WithLp 2 (ℝ × EuclideanSpace ℝ ι) := WithLp.toLp 2 (yStar, simplexPolarSnd u.snd yStar)
  let x : WithLp 2 (ℝ × EuclideanSpace ℝ ι) := u - p
  have hx_snd : ∀ i, x.snd i = max (u.snd i + yStar) 0 := fun i ↦ by
    simpa only [x, p, WithLp.sub_snd, WithLp.toLp_snd] using
      simplexPolarSnd_sub_eq_posPart u.snd yStar i
  have hx_sum : ∑ i : ι, x.snd i = x.fst := by
    simp only [hx_snd, x, p, WithLp.sub_fst, WithLp.toLp_fst]
    rw [simplexRootEq_apply] at hroot
    linarith
  have hx_mem : x ∈ simplexLiftedCone ι :=
    mem_simplexLiftedCone_iff_coords.mpr
      ⟨fun i ↦ by rw [hx_snd i]; exact le_max_right _ _, hx_sum⟩
  have hp_mem : p ∈ (simplexLiftedCone ι).polar :=
    mem_polar_simplexLiftedCone_iff.mpr fun i ↦ by
      simp only [p, WithLp.toLp_fst, WithLp.toLp_snd, simplexPolarSnd_apply]
      exact min_le_left _ _
  have horth : inner ℝ x p = 0 := by
    rw [WithLp.prod_inner_apply]
    change inner ℝ x.fst p.fst + inner ℝ x.snd p.snd = 0
    rw [RCLike.inner_apply, conj_trivial, PiLp.inner_apply]
    have hsum_inner : ∑ i : ι, inner ℝ (x.snd i) (p.snd i) = (-yStar) * x.fst := by
      have hterm : ∀ i : ι, inner ℝ (x.snd i) (p.snd i) = (-yStar) * x.snd i := fun i ↦ by
        rw [RCLike.inner_apply, conj_trivial, hx_snd i]
        simp only [p, WithLp.toLp_snd, simplexPolarSnd_apply]
        rcases le_total (-yStar) (u.snd i) with h | h
        · rw [min_eq_left h]
        · rw [max_eq_right (by linarith), mul_zero, mul_zero]
      simp_rw [hterm]
      rw [← Finset.mul_sum, hx_sum]
    rw [hsum_inner]
    simp only [p, WithLp.toLp_fst]
    ring
  have hmoreau : x = (simplexLiftedCone ι).proj u ∧ p = (simplexLiftedCone ι).polar.proj u :=
    ProperCone.eq_proj_and_polar_proj_iff.mpr ⟨hx_mem, hp_mem, horth, (sub_add_cancel u p).symm⟩
  refine ⟨hlt, hmoreau.2, hmoreau.1, fun y ↦ ?_⟩
  let q : WithLp 2 (ℝ × EuclideanSpace ℝ ι) := WithLp.toLp 2 (y, simplexPolarSnd u.snd y)
  have hq_mem : q ∈ (simplexLiftedCone ι).polar :=
    mem_polar_simplexLiftedCone_iff.mpr fun i ↦ by
      simp only [q, WithLp.toLp_fst, WithLp.toLp_snd, simplexPolarSnd_apply]
      exact min_le_left _ _
  have hvi : inner ℝ (u - p) (q - p) ≤ 0 := by
    rw [hmoreau.2]
    exact ProperCone.inner_sub_proj_le_zero hq_mem
  have hnorm_le : ‖p - u‖ ^ 2 ≤ ‖q - u‖ ^ 2 := by
    rw [norm_sub_rev p u, norm_sub_rev q u]
    have hdecomp : u - q = (u - p) + (p - q) := by abel
    rw [hdecomp, norm_add_sq_real]
    have hinner_nn : 0 ≤ inner ℝ (u - p) (p - q) := by
      rw [show p - q = -(q - p) by abel, inner_neg_right, neg_nonneg]
      exact hvi
    linarith [sq_nonneg ‖p - q‖]
  rwa [norm_sub_toLp_simplexPolarSnd_sq u yStar, norm_sub_toLp_simplexPolarSnd_sq u y] at hnorm_le

end ReducedOptimization

/-! ### 4. Constructive exact sorting algorithm on `Fin n` -/

section SortingAlgorithm

private lemma card_filter_val_lt {n k : ℕ} (hk : k ≤ n) :
    (Finset.univ.filter (fun r : Fin n ↦ r.val < k)).card = k := by
  rcases eq_or_lt_of_le hk with rfl | hlt
  · have hEq : Finset.univ.filter (fun r : Fin k ↦ r.val < k) = Finset.univ := by
      ext r
      simp
    rw [hEq, Finset.card_univ, Fintype.card_fin]
  · have hEq : Finset.univ.filter (fun r : Fin n ↦ r.val < k) = Finset.Iio ⟨k, hlt⟩ := by
      ext r
      simp [Fin.lt_def]
    rw [hEq, Fin.card_Iio]

/-- Active-set size computed from the descending sort `σ = Tuple.sortDesc (fun i ↦ u.snd i)` by
counting sorted indices `j : Fin n` whose breakpoint value
`(∑ r ∈ Finset.Iio j, u.snd (σ r)) - (j.val + 1) * u.snd (σ j)` is at most `u.fst`. -/
noncomputable def simplexActiveCount {n : ℕ}
    (u : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))) : ℕ :=
  let σ := Tuple.sortDesc (fun i : Fin n ↦ u.snd i)
  (Finset.univ.filter (fun j : Fin n ↦
    (∑ r ∈ Finset.Iio j, u.snd (σ r)) - ((j.val : ℝ) + 1) * u.snd (σ j) ≤ u.fst)).card

/-- Unapplied definitional equality for `simplexActiveCount`. -/
lemma simplexActiveCount_def (n : ℕ) :
    simplexActiveCount (n := n) = fun u ↦
      let σ := Tuple.sortDesc (fun i : Fin n ↦ u.snd i)
      (Finset.univ.filter (fun j : Fin n ↦
        (∑ r ∈ Finset.Iio j, u.snd (σ r)) - ((j.val : ℝ) + 1) * u.snd (σ j) ≤ u.fst)).card :=
  rfl

/-- Evaluation formula for `simplexActiveCount`. -/
@[simp, grind =]
lemma simplexActiveCount_apply {n : ℕ} (u : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))) :
    simplexActiveCount u =
      let σ := Tuple.sortDesc (fun i : Fin n ↦ u.snd i)
      (Finset.univ.filter (fun j : Fin n ↦
        (∑ r ∈ Finset.Iio j, u.snd (σ r)) - ((j.val : ℝ) + 1) * u.snd (σ j) ≤ u.fst)).card :=
  rfl

/-- Closed-form KKT threshold `yStar` computed from the descending sort and active-set count
`k = simplexActiveCount u`: `(u.fst - ∑_{j < k} u.snd (σ j)) / (k + 1)`. -/
noncomputable def simplexThresholdFast {n : ℕ}
    (u : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))) : ℝ :=
  let σ := Tuple.sortDesc (fun i : Fin n ↦ u.snd i)
  let k := simplexActiveCount u
  (u.fst - ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < k), u.snd (σ j)) / ((k : ℝ) + 1)

/-- Unapplied definitional equality for `simplexThresholdFast`. -/
lemma simplexThresholdFast_def (n : ℕ) :
    simplexThresholdFast (n := n) = fun u ↦
      let σ := Tuple.sortDesc (fun i : Fin n ↦ u.snd i)
      let k := simplexActiveCount u
      (u.fst - ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < k), u.snd (σ j)) /
        ((k : ℝ) + 1) :=
  rfl

/-- Evaluation formula for `simplexThresholdFast`. -/
@[simp, grind =]
lemma simplexThresholdFast_apply {n : ℕ} (u : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))) :
    simplexThresholdFast u =
      let σ := Tuple.sortDesc (fun i : Fin n ↦ u.snd i)
      let k := simplexActiveCount u
      (u.fst - ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < k), u.snd (σ j)) /
        ((k : ℝ) + 1) :=
  rfl

private lemma simplexRootEq_neg_sorted {n : ℕ}
    (u : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))) (j : Fin n) :
    let σ := Tuple.sortDesc (fun i : Fin n ↦ u.snd i)
    simplexRootEq u (-u.snd (σ j)) =
      (∑ r ∈ Finset.Iio j, u.snd (σ r)) - ((j.val : ℝ) + 1) * u.snd (σ j) := by
  dsimp only
  set σ := Tuple.sortDesc (fun i : Fin n ↦ u.snd i)
  set s : Fin n → ℝ := fun r ↦ u.snd (σ r)
  have hs_anti : Antitone s := Tuple.antitone_sortDesc (fun i : Fin n ↦ u.snd i)
  rw [simplexRootEq_apply]
  have hreindex :
      ∑ i : Fin n, max (u.snd i + -s j) 0 = ∑ r : Fin n, max (s r + -s j) 0 :=
    (Equiv.sum_comp σ fun i ↦ max (u.snd i + -s j) 0).symm
  rw [hreindex]
  have hsum_iio : ∑ r : Fin n, max (s r + -s j) 0 = ∑ r ∈ Finset.Iio j, (s r - s j) := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.Iio j))]
    · refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hle : s j ≤ s r := hs_anti (Finset.mem_Iio.mp hr).le
      rw [max_eq_left (by linarith)]
      ring
    · intro r _ hr
      have hge : j ≤ r := not_lt.mp (by simpa [Finset.mem_Iio] using hr)
      have hle : s r ≤ s j := hs_anti hge
      exact max_eq_right (by linarith)
  rw [hsum_iio, Finset.sum_sub_distrib, Finset.sum_const, Fin.card_Iio, nsmul_eq_mul]
  ring

/-- Outside the polar cone `(simplexLiftedCone (Fin n)).polar`, the sorting-based closed-form
threshold `simplexThresholdFast u` is the exact root of `simplexRootEq u y = u.fst`. -/
theorem simplexRootEq_simplexThresholdFast {n : ℕ}
    {u : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))} (hu : u ∉ (simplexLiftedCone (Fin n)).polar) :
    simplexRootEq u (simplexThresholdFast u) = u.fst := by
  set σ := Tuple.sortDesc (fun i : Fin n ↦ u.snd i)
  set s : Fin n → ℝ := fun r ↦ u.snd (σ r)
  have hs_anti : Antitone s := Tuple.antitone_sortDesc (fun i : Fin n ↦ u.snd i)
  set f : Fin n → ℝ := fun j ↦ (∑ r ∈ Finset.Iio j, s r) - ((j.val : ℝ) + 1) * s j
  have hf_eq : ∀ j : Fin n, f j = simplexRootEq u (-s j) :=
    fun j ↦ (simplexRootEq_neg_sorted u j).symm
  have hf_mono : Monotone f := by
    intro a b hab
    rw [hf_eq a, hf_eq b]
    exact (strictMono_simplexRootEq u).monotone (neg_le_neg (hs_anti hab))
  set k : ℕ := simplexActiveCount u
  have hk_def : k = (Finset.univ.filter (fun j : Fin n ↦ f j ≤ u.fst)).card := rfl
  have hk_le_n : k ≤ n := by
    rw [hk_def]
    exact (Finset.card_filter_le _ _).trans (by simp)
  have hk_iff : ∀ j : Fin n, j.val < k ↔ f j ≤ u.fst := fun j ↦ by
    rw [hk_def]
    exact Tuple.lt_card_le_iff_apply_le_of_monotone hf_mono
  have hk_pos : 1 ≤ k := by
    rw [mem_polar_simplexLiftedCone_iff] at hu
    push Not at hu
    obtain ⟨i₀, hi₀⟩ := hu
    have hn_pos : 0 < n := Nat.pos_of_ne_zero (fun h0 ↦ by subst h0; exact Fin.elim0 i₀)
    let j₀ : Fin n := ⟨0, hn_pos⟩
    have hj₀_ge : u.snd i₀ ≤ s j₀ := by
      have hle : j₀ ≤ σ.symm i₀ := Nat.zero_le _
      simpa [s] using hs_anti hle
    have hfj₀ : f j₀ ≤ u.fst := by
      have h0 : Finset.Iio j₀ = ∅ := by
        ext r
        simp [j₀, Fin.lt_def]
      simp only [f, h0, Finset.sum_empty, j₀, Nat.cast_zero, zero_add, one_mul, zero_sub]
      linarith
    exact (hk_iff j₀).mpr hfj₀
  set S : Finset (Fin n) := Finset.univ.filter (fun r : Fin n ↦ r.val < k)
  set P : ℝ := ∑ r ∈ S, s r
  set yStar : ℝ := simplexThresholdFast u
  have hyStar_eq : yStar = (u.fst - P) / ((k : ℝ) + 1) := rfl
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hact_ge : ∀ r : Fin n, r.val < k → 0 ≤ s r + yStar := by
    intro r hr
    let jLast : Fin n := ⟨k - 1, by omega⟩
    have hjLast_lt : jLast.val < k := by simp only [jLast]; omega
    have hfLast : f jLast ≤ u.fst := (hk_iff jLast).mp hjLast_lt
    have hS_eq : S = insert jLast (Finset.Iio jLast) := by
      ext m
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_Iio, Fin.ext_iff, Fin.lt_def, jLast]
      omega
    have hP_eq : P = s jLast + ∑ m ∈ Finset.Iio jLast, s m := by
      rw [show P = ∑ m ∈ S, s m from rfl, hS_eq, Finset.sum_insert (by simp)]
    have hcast : ((jLast.val : ℝ) + 1) = (k : ℝ) := by
      have hnat : jLast.val + 1 = k := by simp only [jLast]; omega
      exact_mod_cast hnat
    have hfLast_rewrite : P - ((k : ℝ) + 1) * s jLast = f jLast := by
      simp only [f, hP_eq, hcast]
      ring
    have hyLast : -s jLast ≤ yStar := by
      rw [hyStar_eq, le_div_iff₀ hk1_pos]
      linarith
    have hr_le : r ≤ jLast := by
      change r.val ≤ jLast.val
      simp only [jLast]
      omega
    have hsr : s jLast ≤ s r := hs_anti hr_le
    linarith
  have hinact_lt : ∀ r : Fin n, k ≤ r.val → s r + yStar < 0 := by
    intro r hr
    let jNext : Fin n := ⟨k, lt_of_le_of_lt hr r.isLt⟩
    have hfNext : u.fst < f jNext := by
      have hnot : ¬ jNext.val < k := by simp [jNext]
      exact lt_of_not_ge (fun hle ↦ hnot ((hk_iff jNext).mpr hle))
    have hS_eq : S = Finset.Iio jNext := by
      ext m
      simp [S, jNext, Fin.lt_def]
    have hfNext_rewrite : P - ((k : ℝ) + 1) * s jNext = f jNext := by
      simp only [f, P, hS_eq, jNext]
    have hyNext : yStar < -s jNext := by
      rw [hyStar_eq, div_lt_iff₀ hk1_pos]
      linarith
    have hle : jNext ≤ r := hr
    have hsr : s r ≤ s jNext := hs_anti hle
    linarith
  rw [simplexRootEq_apply]
  have hreindex :
      ∑ i : Fin n, max (u.snd i + yStar) 0 = ∑ r : Fin n, max (s r + yStar) 0 :=
    (Equiv.sum_comp σ fun i ↦ max (u.snd i + yStar) 0).symm
  rw [hreindex]
  have hsum_S : ∑ r : Fin n, max (s r + yStar) 0 = ∑ r ∈ S, (s r + yStar) := by
    rw [← Finset.sum_subset (Finset.subset_univ S)]
    · refine Finset.sum_congr rfl fun r hr ↦ ?_
      exact max_eq_left (hact_ge r (Finset.mem_filter.mp hr).2)
    · intro r _ hr
      have hge : k ≤ r.val := not_lt.mp (by simpa [S] using hr)
      exact max_eq_right (hinact_lt r hge).le
  rw [hsum_S, Finset.sum_add_distrib, Finset.sum_const, card_filter_val_lt hk_le_n, nsmul_eq_mul]
  have hmul : ((k : ℝ) + 1) * yStar = u.fst - P := by
    rw [hyStar_eq]
    exact mul_div_cancel₀ _ hk1_pos.ne'
  linarith

/-- Exact $O(n \log n)$ sorting-based projection onto `(simplexLiftedCone (Fin n)).polar`. -/
noncomputable def simplexPolarProjFast {n : ℕ}
    (u : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))) :
    WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n)) :=
  if ∀ i : Fin n, u.snd i ≤ -u.fst then u
  else WithLp.toLp 2 (simplexThresholdFast u, simplexPolarSnd u.snd (simplexThresholdFast u))

/-- Unapplied definitional equality for `simplexPolarProjFast`. -/
lemma simplexPolarProjFast_def (n : ℕ) :
    simplexPolarProjFast (n := n) = fun u ↦
      if ∀ i : Fin n, u.snd i ≤ -u.fst then u
      else WithLp.toLp 2 (simplexThresholdFast u, simplexPolarSnd u.snd (simplexThresholdFast u)) :=
  rfl

/-- Evaluation formula for `simplexPolarProjFast`. -/
@[simp, grind =]
lemma simplexPolarProjFast_apply {n : ℕ} (u : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))) :
    simplexPolarProjFast u =
      if ∀ i : Fin n, u.snd i ≤ -u.fst then u
      else WithLp.toLp 2 (simplexThresholdFast u, simplexPolarSnd u.snd (simplexThresholdFast u)) :=
  rfl

/-- `simplexPolarProjFast u` returns `u` whenever `u ∈ (simplexLiftedCone (Fin n)).polar`. -/
theorem simplexPolarProjFast_of_mem_polar {n : ℕ}
    {u : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))} (hu : u ∈ (simplexLiftedCone (Fin n)).polar) :
    simplexPolarProjFast u = u := by
  rw [simplexPolarProjFast_apply]
  split_ifs with h
  · rfl
  · exact absurd (mem_polar_simplexLiftedCone_iff.mp hu) h

/-- `simplexPolarProjFast u` evaluates the closed-form threshold formula whenever
`u ∉ (simplexLiftedCone (Fin n)).polar`. -/
theorem simplexPolarProjFast_of_not_mem_polar {n : ℕ}
    {u : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))} (hu : u ∉ (simplexLiftedCone (Fin n)).polar) :
    simplexPolarProjFast u =
      WithLp.toLp 2 (simplexThresholdFast u, simplexPolarSnd u.snd (simplexThresholdFast u)) := by
  rw [simplexPolarProjFast_apply]
  split_ifs with h
  · exact absurd (mem_polar_simplexLiftedCone_iff.mpr h) hu
  · rfl

/-- Exact $O(n \log n)$ sorting-based projection onto `simplexLiftedCone (Fin n)`, obtained from
`simplexPolarProjFast` via Moreau's orthogonal decomposition `u - simplexPolarProjFast u`. -/
noncomputable def simplexConeProjFast {n : ℕ}
    (u : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))) :
    WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n)) :=
  u - simplexPolarProjFast u

/-- Unapplied definitional equality for `simplexConeProjFast`. -/
lemma simplexConeProjFast_def (n : ℕ) :
    simplexConeProjFast (n := n) = fun u ↦ u - simplexPolarProjFast u :=
  rfl

/-- Evaluation formula for `simplexConeProjFast`. -/
@[simp, grind =]
lemma simplexConeProjFast_apply {n : ℕ} (u : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))) :
    simplexConeProjFast u = u - simplexPolarProjFast u :=
  rfl

/-- Exact correctness of `simplexPolarProjFast`: for every
`u : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))`, the sorting algorithm produces
`(simplexLiftedCone (Fin n)).polar.proj u`. -/
theorem simplexPolarProjFast_eq_polar_proj {n : ℕ}
    (u : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))) :
    simplexPolarProjFast u = (simplexLiftedCone (Fin n)).polar.proj u := by
  by_cases hu : u ∈ (simplexLiftedCone (Fin n)).polar
  · rw [simplexPolarProjFast_of_mem_polar hu, (simplexPolar_proj_eq_of_mem_polar hu).1]
  · rw [simplexPolarProjFast_of_not_mem_polar hu]
    exact (simplexPolar_proj_eq_of_root hu (simplexRootEq_simplexThresholdFast hu)).2.1

/-- Exact correctness of `simplexConeProjFast`: for every
`u : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))`, `simplexConeProjFast u` equals
`(simplexLiftedCone (Fin n)).proj u`. -/
theorem simplexConeProjFast_eq_proj {n : ℕ}
    (u : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin n))) :
    simplexConeProjFast u = (simplexLiftedCone (Fin n)).proj u := by
  rw [simplexConeProjFast_apply, simplexPolarProjFast_eq_polar_proj u]
  exact (eq_sub_of_add_eq ((simplexLiftedCone (Fin n)).add_polar_proj_eq_self u)).symm

end SortingAlgorithm

/-! ### 5. Concrete `[Nontrivial]` witnesses -/

section Witnesses

private lemma toLp_prod_ext {α β : Type*} {x y : WithLp 2 (α × β)}
    (h₁ : x.fst = y.fst) (h₂ : x.snd = y.snd) : x = y :=
  (WithLp.equiv 2 (α × β)).injective (Prod.ext h₁ h₂)

/-- Concrete witness on `Fin 2` for a nonzero vector inside `(simplexLiftedCone (Fin 2)).polar`:
the polar projection fixes `u`, the lifted-cone projection vanishes, and the sorting algorithm
reproduces both values. -/
theorem simplexLiftedCone_fin2_mem_polar_proj_witness :
    let u : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) := WithLp.toLp 2 (-2, !₂[1, -3])
    u ∈ (simplexLiftedCone (Fin 2)).polar ∧
      u ≠ 0 ∧
      (simplexLiftedCone (Fin 2)).polar.proj u = u ∧
      (simplexLiftedCone (Fin 2)).proj u = 0 ∧
      simplexPolarProjFast u = u ∧
      simplexConeProjFast u = 0 := by
  intro u
  have hu_mem : u ∈ (simplexLiftedCone (Fin 2)).polar := by
    rw [mem_polar_simplexLiftedCone_iff]
    intro i
    fin_cases i <;> (simp only [u, WithLp.toLp_fst, WithLp.toLp_snd]; norm_num)
  have hu_ne : u ≠ 0 := by
    intro h0
    have hfst := congrArg (fun z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) ↦ z.fst) h0
    simp [u] at hfst
  have hproj := simplexPolar_proj_eq_of_mem_polar hu_mem
  refine ⟨hu_mem, hu_ne, hproj.1, hproj.2, ?_, ?_⟩
  · rw [simplexPolarProjFast_eq_polar_proj, hproj.1]
  · rw [simplexConeProjFast_eq_proj, hproj.2]

/-- Concrete witness on `Fin 2` for a vector outside `(simplexLiftedCone (Fin 2)).polar` with
single-coordinate active set (`k = 1`): exact polar projection, lifted-cone projection, and
agreement with `simplexPolarProjFast` and `simplexConeProjFast`. -/
theorem simplexLiftedCone_fin2_not_mem_polar_proj_witness :
    let u : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) := WithLp.toLp 2 (1, !₂[3, -4])
    let p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) := WithLp.toLp 2 (-1, !₂[1, -4])
    let x : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) := WithLp.toLp 2 (2, !₂[2, 0])
    u ∉ (simplexLiftedCone (Fin 2)).polar ∧
      (simplexLiftedCone (Fin 2)).polar.proj u = p ∧
      (simplexLiftedCone (Fin 2)).proj u = x ∧
      simplexPolarProjFast u = p ∧
      simplexConeProjFast u = x := by
  intro u p x
  have hu_not : u ∉ (simplexLiftedCone (Fin 2)).polar := by
    rw [mem_polar_simplexLiftedCone_iff]
    intro h
    have h0 := h 0
    simp only [u, WithLp.toLp_fst, WithLp.toLp_snd, Fin.isValue, Matrix.cons_val_zero] at h0
    norm_num at h0
  have hroot : simplexRootEq u (-1) = u.fst := by
    simp only [simplexRootEq_apply, Fin.sum_univ_two, u, WithLp.toLp_fst, WithLp.toLp_snd,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hkkt := simplexPolar_proj_eq_of_root hu_not hroot
  have hp_eq : WithLp.toLp 2 ((-1 : ℝ), simplexPolarSnd u.snd (-1)) = p := by
    refine toLp_prod_ext rfl ?_
    ext i
    fin_cases i <;> (simp only [u, p, WithLp.toLp_snd, simplexPolarSnd_apply]; norm_num)
  have hx_eq : u - WithLp.toLp 2 ((-1 : ℝ), simplexPolarSnd u.snd (-1)) = x := by
    rw [hp_eq]
    refine toLp_prod_ext (by simp only [u, p, x, WithLp.sub_fst, WithLp.toLp_fst]; norm_num) ?_
    ext i
    fin_cases i <;> (simp only [u, p, x, WithLp.sub_snd, WithLp.toLp_snd, PiLp.sub_apply]; norm_num)
  have hpol : (simplexLiftedCone (Fin 2)).polar.proj u = p := hkkt.2.1.symm.trans hp_eq
  have hpri : (simplexLiftedCone (Fin 2)).proj u = x := hkkt.2.2.1.symm.trans hx_eq
  refine ⟨hu_not, hpol, hpri, ?_, ?_⟩
  · rw [simplexPolarProjFast_eq_polar_proj, hpol]
  · rw [simplexConeProjFast_eq_proj, hpri]

/-- Concrete witness on `Fin 3` for an unsorted vector outside `(simplexLiftedCone (Fin 3)).polar`
with partial active set (`k = 2`), verifying exact polar and lifted-cone projections alongside the
sorting-based algorithms. -/
theorem simplexLiftedCone_fin3_sorting_proj_witness :
    let u : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 3)) := WithLp.toLp 2 (4, !₂[-3, 2, 5])
    let p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 3)) := WithLp.toLp 2 (-1, !₂[-3, 1, 1])
    let x : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 3)) := WithLp.toLp 2 (5, !₂[0, 1, 4])
    u ∉ (simplexLiftedCone (Fin 3)).polar ∧
      (simplexLiftedCone (Fin 3)).polar.proj u = p ∧
      (simplexLiftedCone (Fin 3)).proj u = x ∧
      simplexPolarProjFast u = p ∧
      simplexConeProjFast u = x := by
  intro u p x
  have hu_not : u ∉ (simplexLiftedCone (Fin 3)).polar := by
    rw [mem_polar_simplexLiftedCone_iff]
    intro h
    have h2 := h 2
    simp only [u, WithLp.toLp_fst, WithLp.toLp_snd, Fin.isValue, Matrix.cons_val_two] at h2
    norm_num at h2
  have hroot : simplexRootEq u (-1) = u.fst := by
    simp only [simplexRootEq_apply, Fin.sum_univ_three, u, WithLp.toLp_fst, WithLp.toLp_snd,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    norm_num
  have hkkt := simplexPolar_proj_eq_of_root hu_not hroot
  have hp_eq : WithLp.toLp 2 ((-1 : ℝ), simplexPolarSnd u.snd (-1)) = p := by
    refine toLp_prod_ext rfl ?_
    ext i
    fin_cases i <;> (simp only [u, p, WithLp.toLp_snd, simplexPolarSnd_apply]; norm_num)
  have hx_eq : u - WithLp.toLp 2 ((-1 : ℝ), simplexPolarSnd u.snd (-1)) = x := by
    rw [hp_eq]
    refine toLp_prod_ext (by simp only [u, p, x, WithLp.sub_fst, WithLp.toLp_fst]; norm_num) ?_
    ext i
    fin_cases i <;> (simp only [u, p, x, WithLp.sub_snd, WithLp.toLp_snd, PiLp.sub_apply]; norm_num)
  have hpol : (simplexLiftedCone (Fin 3)).polar.proj u = p := hkkt.2.1.symm.trans hp_eq
  have hpri : (simplexLiftedCone (Fin 3)).proj u = x := hkkt.2.2.1.symm.trans hx_eq
  refine ⟨hu_not, hpol, hpri, ?_, ?_⟩
  · rw [simplexPolarProjFast_eq_polar_proj, hpol]
  · rw [simplexConeProjFast_eq_proj, hpri]

end Witnesses

end Papers.arxiv_2202_12277
