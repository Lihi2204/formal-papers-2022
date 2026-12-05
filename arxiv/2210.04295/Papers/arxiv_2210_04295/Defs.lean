module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergiy Borodachov, "Absolute Minima of
   Potentials of Certain Regular Spherical Configurations", arXiv:2210.04295,
   https://arxiv.org/abs/2210.04295, DOI: https://doi.org/10.1016/j.jat.2023.105930. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerPositivity
public import PaperLib.Geometry.Sphere.SphericalCode
public import PaperLib.NumericalAnalysis.SphericalDesign.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.EReal.BigOperators
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Shared Definitions for `arxiv-2210.04295`

Defines the paper-level concepts for Sergiy Borodachov, *Absolute Minima of Potentials of Certain
Regular Spherical Configurations* (`arXiv:2210.04295`, J. Approx. Theory 2023):

* Normalized spherical Gegenbauer polynomials `gegenbauerPoly d n`, weight `gegenbauerWeight d t`,
  and `[-1, 1]` inner product `gegenbauerInner d P Q`.
* Configuration invariants on `Quadrature.UnitSphere d`: `indexSet`, `dotProductSet`,
  `dotProductSetFinset`, `IsAntipodal`, `potential`, `potentialFinset`, `minPotentialSet`.
* Explicit regular spherical configurations: the regular icosahedron `icosahedronSet`
  ($\overline{\omega}_{12} \subset S^2$), dual regular dodecahedron `dodecahedronSet`
  ($\overline{\omega}_{20} \subset S^2$), coordinate lattice `e8CoordLattice`, normalized $E_8$
  minimal vectors `e8Set` ($\overline{\omega}_{240} = \widetilde{\omega}_{112} \cup
  \widetilde{\omega}_{128} \subset S^7$), and dual configuration `e8DualSet`
  ($\overline{\omega}_{2160} \subset S^7$).
-/

public section

noncomputable section

open Finset MeasureTheory Polynomial Quadrature Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2210_04295

/-! ### 1. Gegenbauer Polynomials, Weight, and Inner Product -/

/-- Normalized Gegenbauer polynomial $P_n^{(d)}(t)$ corresponding to the unit sphere
$S^d \subset \mathbb{R}^{d+1}$ (ambient dimension $D = d + 1$), normalized so that
$P_n^{(d)}(1) = 1$. -/
def gegenbauerPoly (d n : ℕ) : ℝ[X] :=
  Polynomial.sphericalGegenbauerPoly ℝ (d + 1) n

/-- Definitional unfolding of `gegenbauerPoly`. -/
theorem gegenbauerPoly_def (d n : ℕ) :
    gegenbauerPoly d n = Polynomial.sphericalGegenbauerPoly ℝ (d + 1) n := by
  rfl

@[simp]
theorem gegenbauerPoly_zero (d : ℕ) : gegenbauerPoly d 0 = 1 := by
  rfl

@[simp]
theorem gegenbauerPoly_one (d : ℕ) : gegenbauerPoly d 1 = X := by
  rfl

@[simp]
theorem gegenbauerPoly_eval_one {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    (gegenbauerPoly d n).eval 1 = 1 :=
  Polynomial.eval_one_sphericalGegenbauerPoly ℝ (D := d + 1) (by omega) n

theorem gegenbauerPoly_eval_neg (d n : ℕ) (t : ℝ) :
    (gegenbauerPoly d n).eval (-t) = (-1 : ℝ) ^ n * (gegenbauerPoly d n).eval t :=
  Polynomial.sphericalGegenbauerPoly_eval_neg ℝ (d + 1) n t

/-- Unnormalized Gegenbauer weight $(1 - t^2)^{d/2 - 1}$ on $[-1, 1]$. -/
def gegenbauerWeightRaw (d : ℕ) (t : ℝ) : ℝ :=
  (1 - t ^ 2) ^ (((d : ℝ) - 2) / 2)

/-- Definitional unfolding of `gegenbauerWeightRaw`. -/
theorem gegenbauerWeightRaw_def (d : ℕ) (t : ℝ) :
    gegenbauerWeightRaw d t = (1 - t ^ 2) ^ (((d : ℝ) - 2) / 2) := by
  rfl

/-- Probability normalization constant $\gamma_d = (\int_{-1}^1 (1 - t^2)^{d/2 - 1}\,dt)^{-1}$. -/
def gegenbauerNormConst (d : ℕ) : ℝ :=
  (∫ t in (-1 : ℝ)..1, gegenbauerWeightRaw d t)⁻¹

/-- Definitional unfolding of `gegenbauerNormConst`. -/
theorem gegenbauerNormConst_def (d : ℕ) :
    gegenbauerNormConst d = (∫ t in (-1 : ℝ)..1, gegenbauerWeightRaw d t)⁻¹ := by
  rfl

/-- Probability Gegenbauer weight function $w_d(t) = \gamma_d (1 - t^2)^{d/2 - 1}$ on $[-1, 1]$. -/
def gegenbauerWeight (d : ℕ) (t : ℝ) : ℝ :=
  gegenbauerNormConst d * gegenbauerWeightRaw d t

/-- Definitional unfolding of `gegenbauerWeight`. -/
theorem gegenbauerWeight_def (d : ℕ) (t : ℝ) :
    gegenbauerWeight d t = gegenbauerNormConst d * gegenbauerWeightRaw d t := by
  rfl

/-- Gegenbauer weighted inner product
$\langle P, Q \rangle_d = \int_{-1}^1 P(t) Q(t) w_d(t)\,dt$. -/
def gegenbauerInner (d : ℕ) (P Q : ℝ[X]) : ℝ :=
  ∫ t in (-1 : ℝ)..1, P.eval t * Q.eval t * gegenbauerWeight d t

/-- Definitional unfolding of `gegenbauerInner`. -/
theorem gegenbauerInner_def (d : ℕ) (P Q : ℝ[X]) :
    gegenbauerInner d P Q = ∫ t in (-1 : ℝ)..1, P.eval t * Q.eval t * gegenbauerWeight d t := by
  rfl

theorem gegenbauerNormConst_pos {d : ℕ} (hd : 1 ≤ d) : 0 < gegenbauerNormConst d := by
  rw [gegenbauerNormConst_def, inv_pos]
  have hfn : gegenbauerWeightRaw d =
      fun r : ℝ ↦ (1 - r ^ 2) ^ ((((d + 1 : ℕ) : ℝ) - 3) / 2) * (1 : ℝ[X]).eval r := by
    funext r
    simp [gegenbauerWeightRaw_def]
    congr 1
    ring
  have hint : IntervalIntegrable (gegenbauerWeightRaw d) volume (-1) 1 := by
    rw [hfn]
    exact Polynomial.intervalIntegrable_sphericalGegenbauerWeight_mul (D := d + 1) (by omega) 1
  have hsub : IntervalIntegrable (gegenbauerWeightRaw d) volume (-1 / 2) (1 / 2) :=
    hint.mono_set (Set.uIcc_subset_uIcc (by constructor <;> norm_num) (by constructor <;> norm_num))
  have hpos_mid : 0 < ∫ t in (-1 / 2 : ℝ)..(1 / 2), gegenbauerWeightRaw d t := by
    refine intervalIntegral.integral_pos (by norm_num) ?_ (fun t ht ↦ ?_) ⟨0, by norm_num, ?_⟩
    · refine ContinuousOn.rpow (by fun_prop) continuousOn_const fun t ht ↦ Or.inl ?_
      have h1 : -1 / 2 ≤ t := ht.1
      have h2 : t ≤ 1 / 2 := ht.2
      nlinarith
    · rw [gegenbauerWeightRaw_def]
      refine Real.rpow_nonneg ?_ _
      have h1 : -1 / 2 ≤ t := ht.1.le
      have h2 : t ≤ 1 / 2 := ht.2
      nlinarith
    · simp [gegenbauerWeightRaw_def]
  have hle1 : 0 ≤ ∫ t in (-1 : ℝ)..(-1 / 2), gegenbauerWeightRaw d t := by
    refine intervalIntegral.integral_nonneg (by norm_num) fun t ht ↦ ?_
    rw [gegenbauerWeightRaw_def]
    exact Real.rpow_nonneg (by nlinarith [ht.1, ht.2]) _
  have hle2 : 0 ≤ ∫ t in (1 / 2 : ℝ)..1, gegenbauerWeightRaw d t := by
    refine intervalIntegral.integral_nonneg (by norm_num) fun t ht ↦ ?_
    rw [gegenbauerWeightRaw_def]
    exact Real.rpow_nonneg (by nlinarith [ht.1, ht.2]) _
  have hsplit1 : (∫ t in (-1 : ℝ)..1, gegenbauerWeightRaw d t) =
      (∫ t in (-1 : ℝ)..(-1 / 2), gegenbauerWeightRaw d t) +
      ∫ t in (-1 / 2 : ℝ)..1, gegenbauerWeightRaw d t :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hint.mono_set (Set.uIcc_subset_uIcc (by constructor <;> norm_num)
        (by constructor <;> norm_num)))
      (hint.mono_set (Set.uIcc_subset_uIcc (by constructor <;> norm_num)
        (by constructor <;> norm_num)))).symm
  have hsplit2 : (∫ t in (-1 / 2 : ℝ)..1, gegenbauerWeightRaw d t) =
      (∫ t in (-1 / 2 : ℝ)..(1 / 2), gegenbauerWeightRaw d t) +
      ∫ t in (1 / 2 : ℝ)..1, gegenbauerWeightRaw d t :=
    (intervalIntegral.integral_add_adjacent_intervals hsub
      (hint.mono_set (Set.uIcc_subset_uIcc (by constructor <;> norm_num)
        (by constructor <;> norm_num)))).symm
  linarith

/-! ### 2. Index Sets, Dot Product Sets, Antipodality, and Potentials -/

/-- The index set $\mathcal{I}_d(\omega_N)$: positive integers $n \ge 1$ such that
$\sum_{i=1}^N \sum_{j=1}^N P_n^{(d)}(x_i \cdot x_j) = 0$. -/
def indexSet (d : ℕ) {N : ℕ} (ω : Fin N → UnitSphere d) : Set ℕ :=
  {n : ℕ | 1 ≤ n ∧
    ∑ i : Fin N, ∑ j : Fin N,
      (gegenbauerPoly d n).eval ⟪(ω i : EuclideanSpace ℝ (Fin (d + 1))),
        (ω j : EuclideanSpace ℝ (Fin (d + 1)))⟫ = 0}

/-- Definitional unfolding of `indexSet`. -/
theorem indexSet_def (d : ℕ) {N : ℕ} (ω : Fin N → UnitSphere d) :
    indexSet d ω = {n : ℕ | 1 ≤ n ∧
      ∑ i : Fin N, ∑ j : Fin N,
        (gegenbauerPoly d n).eval ⟪(ω i : EuclideanSpace ℝ (Fin (d + 1))),
          (ω j : EuclideanSpace ℝ (Fin (d + 1)))⟫ = 0} := by
  rfl

@[simp]
theorem mem_indexSet_iff (d : ℕ) {N : ℕ} (ω : Fin N → UnitSphere d) (n : ℕ) :
    n ∈ indexSet d ω ↔ 1 ≤ n ∧
      ∑ i : Fin N, ∑ j : Fin N,
        (gegenbauerPoly d n).eval ⟪(ω i : EuclideanSpace ℝ (Fin (d + 1))),
          (ω j : EuclideanSpace ℝ (Fin (d + 1)))⟫ = 0 := by
  rfl

/-- Index set $\mathcal{I}_d(S)$ for a finite subset $S \subset S^d$. -/
def indexSetFinset (d : ℕ) (S : Finset (UnitSphere d)) : Set ℕ :=
  {n : ℕ | 1 ≤ n ∧
    ∑ x ∈ S, ∑ y ∈ S,
      (gegenbauerPoly d n).eval ⟪(x : EuclideanSpace ℝ (Fin (d + 1))),
        (y : EuclideanSpace ℝ (Fin (d + 1)))⟫ = 0}

/-- Definitional unfolding of `indexSetFinset`. -/
theorem indexSetFinset_def (d : ℕ) (S : Finset (UnitSphere d)) :
    indexSetFinset d S = {n : ℕ | 1 ≤ n ∧
      ∑ x ∈ S, ∑ y ∈ S,
        (gegenbauerPoly d n).eval ⟪(x : EuclideanSpace ℝ (Fin (d + 1))),
          (y : EuclideanSpace ℝ (Fin (d + 1)))⟫ = 0} := by
  rfl

@[simp]
theorem mem_indexSetFinset_iff (d : ℕ) (S : Finset (UnitSphere d)) (n : ℕ) :
    n ∈ indexSetFinset d S ↔ 1 ≤ n ∧
      ∑ x ∈ S, ∑ y ∈ S,
        (gegenbauerPoly d n).eval ⟪(x : EuclideanSpace ℝ (Fin (d + 1))),
          (y : EuclideanSpace ℝ (Fin (d + 1)))⟫ = 0 := by
  rfl

/-- The set $D(x, \omega_N) = \{x \cdot x_i \mid 1 \le i \le N\}$ of dot products of $x \in S^d$
with the configuration $\omega_N$. -/
def dotProductSet {d N : ℕ} (x : UnitSphere d) (ω : Fin N → UnitSphere d) : Set ℝ :=
  Set.range fun i : Fin N ↦
    ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), (ω i : EuclideanSpace ℝ (Fin (d + 1)))⟫

/-- Definitional unfolding of `dotProductSet`. -/
theorem dotProductSet_def {d N : ℕ} (x : UnitSphere d) (ω : Fin N → UnitSphere d) :
    dotProductSet x ω = Set.range fun i : Fin N ↦
      ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), (ω i : EuclideanSpace ℝ (Fin (d + 1)))⟫ := by
  rfl

@[simp]
theorem mem_dotProductSet_iff {d N : ℕ} (x : UnitSphere d) (ω : Fin N → UnitSphere d) (t : ℝ) :
    t ∈ dotProductSet x ω ↔
      ∃ i : Fin N,
        ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), (ω i : EuclideanSpace ℝ (Fin (d + 1)))⟫ = t := by
  rfl

/-- The set $D(x, S) = \{x \cdot y \mid y \in S\}$ of dot products of $x \in S^d$ with a finite
subset $S \subset S^d$. -/
def dotProductSetFinset {d : ℕ} (x : UnitSphere d) (S : Finset (UnitSphere d)) : Set ℝ :=
  {t : ℝ | ∃ y ∈ S,
    ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), (y : EuclideanSpace ℝ (Fin (d + 1)))⟫ = t}

/-- Definitional unfolding of `dotProductSetFinset`. -/
theorem dotProductSetFinset_def {d : ℕ} (x : UnitSphere d) (S : Finset (UnitSphere d)) :
    dotProductSetFinset x S = {t : ℝ | ∃ y ∈ S,
      ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), (y : EuclideanSpace ℝ (Fin (d + 1)))⟫ = t} := by
  rfl

@[simp]
theorem mem_dotProductSetFinset_iff {d : ℕ} (x : UnitSphere d) (S : Finset (UnitSphere d))
    (t : ℝ) :
    t ∈ dotProductSetFinset x S ↔
      ∃ y ∈ S,
        ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), (y : EuclideanSpace ℝ (Fin (d + 1)))⟫ = t := by
  rfl

/-- Antipodality of a configuration $\omega : \mathrm{Fin}\,N \to S^d$: every $z \in \omega_N$
has $-z \in \omega_N$. -/
def IsAntipodal {d N : ℕ} (ω : Fin N → UnitSphere d) : Prop :=
  ∀ i : Fin N, ∃ j : Fin N,
    (ω j : EuclideanSpace ℝ (Fin (d + 1))) = -(ω i : EuclideanSpace ℝ (Fin (d + 1)))

/-- Definitional unfolding of `IsAntipodal`. -/
theorem isAntipodal_def {d N : ℕ} (ω : Fin N → UnitSphere d) :
    IsAntipodal ω ↔ ∀ i : Fin N, ∃ j : Fin N,
      (ω j : EuclideanSpace ℝ (Fin (d + 1))) = -(ω i : EuclideanSpace ℝ (Fin (d + 1))) := by
  rfl

@[simp]
theorem isAntipodal_iff {d N : ℕ} (ω : Fin N → UnitSphere d) :
    IsAntipodal ω ↔ ∀ i : Fin N, ∃ j : Fin N,
      (ω j : EuclideanSpace ℝ (Fin (d + 1))) = -(ω i : EuclideanSpace ℝ (Fin (d + 1))) := by
  rfl

/-- The $f$-potential $p_f(x, \omega_N) = \sum_{i=1}^N f(x \cdot x_i)$ at $x \in S^d$. -/
def potential {d N : ℕ} (f : ℝ → EReal) (x : UnitSphere d) (ω : Fin N → UnitSphere d) : EReal :=
  ∑ i : Fin N, f ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), (ω i : EuclideanSpace ℝ (Fin (d + 1)))⟫

/-- Definitional unfolding of `potential`. -/
theorem potential_def {d N : ℕ} (f : ℝ → EReal) (x : UnitSphere d) (ω : Fin N → UnitSphere d) :
    potential f x ω =
      ∑ i : Fin N,
        f ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), (ω i : EuclideanSpace ℝ (Fin (d + 1)))⟫ := by
  rfl

@[simp]
theorem potential_apply {d N : ℕ} (f : ℝ → EReal) (x : UnitSphere d) (ω : Fin N → UnitSphere d) :
    potential f x ω =
      ∑ i : Fin N,
        f ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), (ω i : EuclideanSpace ℝ (Fin (d + 1)))⟫ := by
  rfl

/-- The $f$-potential $p_f(x; S) = \sum_{y \in S} f(x \cdot y)$ of a finite subset
$S \subset S^d$. -/
def potentialFinset {d : ℕ} (f : ℝ → EReal) (x : UnitSphere d) (S : Finset (UnitSphere d)) :
    EReal :=
  ∑ y ∈ S, f ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), (y : EuclideanSpace ℝ (Fin (d + 1)))⟫

/-- Definitional unfolding of `potentialFinset`. -/
theorem potentialFinset_def {d : ℕ} (f : ℝ → EReal) (x : UnitSphere d)
    (S : Finset (UnitSphere d)) :
    potentialFinset f x S =
      ∑ y ∈ S,
        f ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), (y : EuclideanSpace ℝ (Fin (d + 1)))⟫ := by
  rfl

@[simp]
theorem potentialFinset_apply {d : ℕ} (f : ℝ → EReal) (x : UnitSphere d)
    (S : Finset (UnitSphere d)) :
    potentialFinset f x S =
      ∑ y ∈ S,
        f ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), (y : EuclideanSpace ℝ (Fin (d + 1)))⟫ := by
  rfl

/-- The set $\mathcal{D} = \{x^\ast \in S^d \mid D(x^\ast, \omega_N) \subseteq \{t_1,\dots,t_m\}\}$
of candidate minimizing points. -/
def minPotentialSet {d m N : ℕ} (t : Fin m → ℝ) (ω : Fin N → UnitSphere d) :
    Set (UnitSphere d) :=
  {x : UnitSphere d | dotProductSet x ω ⊆ Set.range t}

/-- Definitional unfolding of `minPotentialSet`. -/
theorem minPotentialSet_def {d m N : ℕ} (t : Fin m → ℝ) (ω : Fin N → UnitSphere d) :
    minPotentialSet t ω = {x : UnitSphere d | dotProductSet x ω ⊆ Set.range t} := by
  rfl

@[simp]
theorem mem_minPotentialSet_iff {d m N : ℕ} (t : Fin m → ℝ) (ω : Fin N → UnitSphere d)
    (x : UnitSphere d) :
    x ∈ minPotentialSet t ω ↔ dotProductSet x ω ⊆ Set.range t := by
  rfl

/-- Bridge from `potentialFinset` to `potential` along an equivalence `Fin N ≃ S`. -/
theorem potentialFinset_eq_potential {d N : ℕ} (f : ℝ → EReal) (x : UnitSphere d)
    (S : Finset (UnitSphere d)) (e : Fin N ≃ S) :
    potentialFinset f x S = potential f x (fun i ↦ (e i).1) := by
  rw [potentialFinset_def, potential_def, ← Finset.sum_coe_sort S]
  exact (Equiv.sum_comp e fun y : S ↦
    f ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), (y.1 : EuclideanSpace ℝ (Fin (d + 1)))⟫).symm

/-- Bridge from `indexSetFinset` to `indexSet` along an equivalence `Fin N ≃ S`. -/
theorem indexSetFinset_eq_indexSet {d N : ℕ} (S : Finset (UnitSphere d)) (e : Fin N ≃ S) :
    indexSetFinset d S = indexSet d (fun i ↦ (e i).1) := by
  ext n
  simp only [mem_indexSetFinset_iff, mem_indexSet_iff]
  refine and_congr_right fun _ ↦ ?_
  have hrew :
      (∑ x ∈ S, ∑ y ∈ S,
        (gegenbauerPoly d n).eval
          ⟪(x : EuclideanSpace ℝ (Fin (d + 1))), (y : EuclideanSpace ℝ (Fin (d + 1)))⟫) =
      ∑ i : Fin N, ∑ j : Fin N,
        (gegenbauerPoly d n).eval
          ⟪((e i).1 : EuclideanSpace ℝ (Fin (d + 1))),
            ((e j).1 : EuclideanSpace ℝ (Fin (d + 1)))⟫ := by
    rw [← Finset.sum_coe_sort S]
    symm
    refine (Equiv.sum_comp e fun x : S ↦ ∑ j : Fin N, (gegenbauerPoly d n).eval
      ⟪(x.1 : EuclideanSpace ℝ (Fin (d + 1))),
        ((e j).1 : EuclideanSpace ℝ (Fin (d + 1)))⟫).trans ?_
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.sum_coe_sort S]
    exact Equiv.sum_comp e fun y : S ↦ (gegenbauerPoly d n).eval
      ⟪(x.1 : EuclideanSpace ℝ (Fin (d + 1))), (y.1 : EuclideanSpace ℝ (Fin (d + 1)))⟫
  rw [hrew]

/-! ### 3. Regular Icosahedron ($\overline{\omega}_{12}$) and Dodecahedron
($\overline{\omega}_{20}$) -/

/-- The golden ratio $\varphi = \frac{1 + \sqrt{5}}{2}$. -/
abbrev phi : ℝ := Real.goldenRatio

private def signReal (b : Bool) : ℝ := if b then -1 else 1

private lemma signReal_sq (b : Bool) : signReal b ^ 2 = 1 := by
  cases b <;> norm_num [signReal]

private lemma signReal_ne_zero (b : Bool) : signReal b ≠ 0 := by
  cases b <;> norm_num [signReal]

private lemma signReal_eq_iff {a b : Bool} : signReal a = signReal b ↔ a = b := by
  cases a <;> cases b <;> simp [signReal] <;> norm_num

private lemma signReal_mul_phi_ne_zero (b : Bool) : signReal b * phi ≠ 0 :=
  mul_ne_zero (signReal_ne_zero b) Real.goldenRatio_ne_zero

private lemma signReal_mul_phi_eq_iff {a b : Bool} :
    signReal a * phi = signReal b * phi ↔ a = b := by
  constructor
  · intro h
    exact signReal_eq_iff.mp (mul_right_cancel₀ Real.goldenRatio_ne_zero h)
  · rintro rfl; rfl

private lemma signReal_div_phi_ne_zero (b : Bool) : signReal b / phi ≠ 0 :=
  div_ne_zero (signReal_ne_zero b) Real.goldenRatio_ne_zero

private lemma signReal_div_phi_eq_iff {a b : Bool} :
    signReal a / phi = signReal b / phi ↔ a = b := by
  constructor
  · intro h
    rw [div_eq_mul_inv, div_eq_mul_inv] at h
    exact signReal_eq_iff.mp (mul_right_cancel₀ (inv_ne_zero Real.goldenRatio_ne_zero) h)
  · rintro rfl; rfl

private lemma signReal_mul_phi_ne_signReal (a b : Bool) : signReal a * phi ≠ signReal b := by
  intro h
  have h1 : 1 < phi := Real.one_lt_goldenRatio
  cases a <;> cases b <;> simp [signReal] at h <;> linarith

private lemma signReal_mul_phi_ne_div_phi (a b : Bool) :
    signReal a * phi ≠ signReal b / phi := by
  intro h
  have h1 : 1 < phi := Real.one_lt_goldenRatio
  have hsq : phi ^ 2 = phi + 1 := Real.goldenRatio_sq
  have hmul := congrArg (· * phi) h
  rw [div_mul_cancel₀ _ Real.goldenRatio_ne_zero] at hmul
  cases a <;> cases b <;> dsimp [signReal] at hmul <;> nlinarith

private def euclid3 (a b c : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![a, b, c]

private lemma norm_euclid3_sq (a b c : ℝ) : ‖euclid3 a b c‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [euclid3, Fin.sum_univ_three]

private def mkSphere3 (v : EuclideanSpace ℝ (Fin 3)) (hv : ‖v‖ ^ 2 = 1) : UnitSphere 2 :=
  ⟨v, mem_sphere_zero_iff_norm.mpr (by nlinarith [norm_nonneg v])⟩

private lemma phi_add_two_sq : (phi + 2) ^ 2 = 5 * phi ^ 2 := by
  have hsq : phi ^ 2 = phi + 1 := Real.goldenRatio_sq
  nlinarith [hsq]

private lemma inv_sqrt_five_eq : phi / (phi + 2) = 1 / Real.sqrt 5 := by
  have hpos : 0 < phi := Real.goldenRatio_pos
  have hpos2 : 0 < phi + 2 := by linarith
  have h5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  rw [div_eq_div_iff hpos2.ne' (Real.sqrt_ne_zero'.mpr (by norm_num)), one_mul]
  have hsq : (phi * Real.sqrt 5) ^ 2 = (phi + 2) ^ 2 := by
    calc (phi * Real.sqrt 5) ^ 2 = 5 * phi ^ 2 := by rw [mul_pow, h5]; ring
      _ = (phi + 2) ^ 2 := phi_add_two_sq.symm
  nlinarith [mul_pos hpos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5))]

/-- Raw unnormalized icosahedron vectors $(0, \pm 1, \pm \varphi)$ and cyclic shifts. -/
def icosahedronRawVec (k : Fin 3) (b₁ b₂ : Bool) : EuclideanSpace ℝ (Fin 3) :=
  match k with
  | 0 => euclid3 0 (signReal b₁) (signReal b₂ * phi)
  | 1 => euclid3 (signReal b₁) (signReal b₂ * phi) 0
  | 2 => euclid3 (signReal b₂ * phi) 0 (signReal b₁)

/-- Explicit 12-point parametrization of the regular icosahedron
$\overline{\omega}_{12} \subset S^2$. -/
def icosahedronPoint (p : Fin 3 × Bool × Bool) : UnitSphere 2 :=
  let v := (1 / Real.sqrt (phi + 2)) • icosahedronRawVec p.1 p.2.1 p.2.2
  mkSphere3 v (by
    have hnorm : ‖icosahedronRawVec p.1 p.2.1 p.2.2‖ ^ 2 = phi + 2 := by
      rcases p with ⟨k, b₁, b₂⟩
      fin_cases k <;>
        simp [icosahedronRawVec, norm_euclid3_sq, mul_pow, signReal_sq, Real.goldenRatio_sq] <;>
        ring
    have hpos : 0 < phi + 2 := by linarith [Real.goldenRatio_pos]
    rw [norm_smul, mul_pow, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_pow, one_pow,
      Real.sq_sqrt hpos.le, hnorm, div_mul_cancel₀ _ hpos.ne'])

/-- The regular icosahedron $\overline{\omega}_{12} \subset S^2$. -/
def icosahedronSet : Finset (UnitSphere 2) :=
  Finset.univ.image icosahedronPoint

/-- Definitional unfolding of `icosahedronSet`. -/
theorem icosahedronSet_def : icosahedronSet = Finset.univ.image icosahedronPoint := by
  rfl

theorem icosahedronPoint_injective : Function.Injective icosahedronPoint := by
  intro ⟨k₁, a₁, b₁⟩ ⟨k₂, a₂, b₂⟩ h
  have hv := congrArg
    (fun u : UnitSphere 2 ↦ Real.sqrt (phi + 2) • (u : EuclideanSpace ℝ (Fin 3))) h
  have hpos : 0 < phi + 2 := by linarith [Real.goldenRatio_pos]
  have hs : Real.sqrt (phi + 2) ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
  have hraw : icosahedronRawVec k₁ a₁ b₁ = icosahedronRawVec k₂ a₂ b₂ := by
    simpa [icosahedronPoint, mkSphere3, smul_smul, hs] using hv
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hraw
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hraw
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hraw
  fin_cases k₁ <;> fin_cases k₂ <;> dsimp [icosahedronRawVec, euclid3] at h0 h1 h2
  · obtain rfl := signReal_eq_iff.mp h1
    obtain rfl := signReal_mul_phi_eq_iff.mp h2
    rfl
  · exact absurd h0.symm (signReal_ne_zero a₂)
  · exact absurd h0.symm (signReal_mul_phi_ne_zero b₂)
  · exact absurd h0 (signReal_ne_zero a₁)
  · obtain rfl := signReal_eq_iff.mp h0
    obtain rfl := signReal_mul_phi_eq_iff.mp h1
    rfl
  · exact absurd h2.symm (signReal_ne_zero a₂)
  · exact absurd h0 (signReal_mul_phi_ne_zero b₁)
  · exact absurd h2 (signReal_ne_zero a₁)
  · obtain rfl := signReal_eq_iff.mp h2
    obtain rfl := signReal_mul_phi_eq_iff.mp h0
    rfl

@[simp]
theorem card_icosahedronSet : icosahedronSet.card = 12 := by
  rw [icosahedronSet_def, Finset.card_image_of_injective _ icosahedronPoint_injective]
  simp

/-- Raw unnormalized dodecahedron vectors $(\pm 1, \pm 1, \pm 1)$ and cyclic shifts of
$(0, \pm \varphi, \pm 1/\varphi)$. -/
def dodecahedronRawVec : (Bool × Bool × Bool) ⊕ (Fin 3 × Bool × Bool) →
    EuclideanSpace ℝ (Fin 3)
  | .inl (b₁, b₂, b₃) => euclid3 (signReal b₁) (signReal b₂) (signReal b₃)
  | .inr (0, b₁, b₂) => euclid3 0 (signReal b₁ * phi) (signReal b₂ / phi)
  | .inr (1, b₁, b₂) => euclid3 (signReal b₁ * phi) (signReal b₂ / phi) 0
  | .inr (2, b₁, b₂) => euclid3 (signReal b₂ / phi) 0 (signReal b₁ * phi)

/-- Explicit 20-point parametrization of the regular dodecahedron
$\overline{\omega}_{20} \subset S^2$. -/
def dodecahedronPoint (p : (Bool × Bool × Bool) ⊕ (Fin 3 × Bool × Bool)) : UnitSphere 2 :=
  let v := (1 / Real.sqrt 3) • dodecahedronRawVec p
  mkSphere3 v (by
    have hphi_inv : 1 / phi = phi - 1 := by
      rw [one_div, Real.inv_goldenRatio]
      linarith [Real.one_sub_goldenConj]
    have hphi2 : phi ^ 2 + (1 / phi) ^ 2 = 3 := by
      rw [hphi_inv]
      nlinarith [Real.goldenRatio_sq]
    have hmulsq (b : Bool) : (signReal b * phi) ^ 2 = phi ^ 2 := by
      rw [mul_pow, signReal_sq, one_mul]
    have hdivsq (b : Bool) : (signReal b / phi) ^ 2 = (1 / phi) ^ 2 := by
      rw [div_pow, signReal_sq, one_div, one_div, inv_pow]
    have hnorm : ‖dodecahedronRawVec p‖ ^ 2 = 3 := by
      rcases p with ⟨b₁, b₂, b₃⟩ | ⟨k, b₁, b₂⟩
      · dsimp [dodecahedronRawVec]
        rw [norm_euclid3_sq, signReal_sq, signReal_sq, signReal_sq]
        norm_num
      · fin_cases k <;>
          (dsimp [dodecahedronRawVec]
           rw [norm_euclid3_sq, hmulsq, hdivsq]
           linarith [hphi2])
    rw [norm_smul, mul_pow, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_pow, one_pow,
      Real.sq_sqrt (by norm_num), hnorm]
    norm_num)

/-- The regular dodecahedron $\overline{\omega}_{20} \subset S^2$. -/
def dodecahedronSet : Finset (UnitSphere 2) :=
  Finset.univ.image dodecahedronPoint

/-- Definitional unfolding of `dodecahedronSet`. -/
theorem dodecahedronSet_def : dodecahedronSet = Finset.univ.image dodecahedronPoint := by
  rfl

theorem dodecahedronPoint_injective : Function.Injective dodecahedronPoint := by
  intro p q h
  have hv := congrArg (fun u : UnitSphere 2 ↦ Real.sqrt 3 • (u : EuclideanSpace ℝ (Fin 3))) h
  have hs : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hraw : dodecahedronRawVec p = dodecahedronRawVec q := by
    simpa [dodecahedronPoint, mkSphere3, smul_smul, hs] using hv
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hraw
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hraw
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hraw
  rcases p with ⟨a₁, a₂, a₃⟩ | ⟨k₁, a₁, a₂⟩ <;> rcases q with ⟨b₁, b₂, b₃⟩ | ⟨k₂, b₁, b₂⟩
  · dsimp [dodecahedronRawVec, euclid3] at h0 h1 h2
    obtain rfl := signReal_eq_iff.mp h0
    obtain rfl := signReal_eq_iff.mp h1
    obtain rfl := signReal_eq_iff.mp h2
    rfl
  · fin_cases k₂ <;> dsimp [dodecahedronRawVec, euclid3] at h0 h1 h2
    · exact absurd h0 (signReal_ne_zero a₁)
    · exact absurd h2 (signReal_ne_zero a₃)
    · exact absurd h1 (signReal_ne_zero a₂)
  · fin_cases k₁ <;> dsimp [dodecahedronRawVec, euclid3] at h0 h1 h2
    · exact absurd h0.symm (signReal_ne_zero b₁)
    · exact absurd h2.symm (signReal_ne_zero b₃)
    · exact absurd h1.symm (signReal_ne_zero b₂)
  · fin_cases k₁ <;> fin_cases k₂ <;> dsimp [dodecahedronRawVec, euclid3] at h0 h1 h2
    · obtain rfl := signReal_mul_phi_eq_iff.mp h1
      obtain rfl := signReal_div_phi_eq_iff.mp h2
      rfl
    · exact absurd h0.symm (signReal_mul_phi_ne_zero b₁)
    · exact absurd h0.symm (signReal_div_phi_ne_zero b₂)
    · exact absurd h0 (signReal_mul_phi_ne_zero a₁)
    · obtain rfl := signReal_mul_phi_eq_iff.mp h0
      obtain rfl := signReal_div_phi_eq_iff.mp h1
      rfl
    · exact absurd h2.symm (signReal_mul_phi_ne_zero b₁)
    · exact absurd h0 (signReal_div_phi_ne_zero a₂)
    · exact absurd h2 (signReal_mul_phi_ne_zero a₁)
    · obtain rfl := signReal_mul_phi_eq_iff.mp h2
      obtain rfl := signReal_div_phi_eq_iff.mp h0
      rfl

@[simp]
theorem card_dodecahedronSet : dodecahedronSet.card = 20 := by
  rw [dodecahedronSet_def, Finset.card_image_of_injective _ dodecahedronPoint_injective]
  simp

/-! ### 4. The $E_8$ Lattice, Minimal Vectors ($\overline{\omega}_{240}$), and
$\overline{\omega}_{2160}$ -/

/-- The coordinate $E_8$ lattice in $\mathbb{R}^8$: vectors in
$\mathbb{Z}^8 \cup (\mathbb{Z} + 1/2)^8$ whose coordinates sum to an even integer. -/
def e8CoordLattice : Set (EuclideanSpace ℝ (Fin 8)) :=
  {v | ((∀ i : Fin 8, ∃ k : ℤ, v i = (k : ℝ)) ∨
      (∀ i : Fin 8, ∃ k : ℤ, v i = (k : ℝ) + 1 / 2)) ∧
    ∃ m : ℤ, (∑ i : Fin 8, v i) = 2 * (m : ℝ)}

/-- Definitional unfolding of `e8CoordLattice`. -/
theorem e8CoordLattice_def :
    e8CoordLattice = {v | ((∀ i : Fin 8, ∃ k : ℤ, v i = (k : ℝ)) ∨
      (∀ i : Fin 8, ∃ k : ℤ, v i = (k : ℝ) + 1 / 2)) ∧
      ∃ m : ℤ, (∑ i : Fin 8, v i) = 2 * (m : ℝ)} := by
  rfl

@[simp]
theorem mem_e8CoordLattice_iff (v : EuclideanSpace ℝ (Fin 8)) :
    v ∈ e8CoordLattice ↔
      (((∀ i : Fin 8, ∃ k : ℤ, v i = (k : ℝ)) ∨
        (∀ i : Fin 8, ∃ k : ℤ, v i = (k : ℝ) + 1 / 2)) ∧
        ∃ m : ℤ, (∑ i : Fin 8, v i) = 2 * (m : ℝ)) := by
  rfl

private def mkSphere7 (v : EuclideanSpace ℝ (Fin 8)) (hv : ‖v‖ ^ 2 = 1) : UnitSphere 7 :=
  ⟨v, mem_sphere_zero_iff_norm.mpr (by nlinarith [norm_nonneg v])⟩

/-- The $112$ vectors of $\widetilde{\omega}_{112} \subset S^7$ having $6$ zero coordinates and
$2$ coordinates equal to $\pm 1 / \sqrt{2}$. -/
def e8Type1Point (p : {q : Fin 8 × Fin 8 // q.1 < q.2} × Bool × Bool) : UnitSphere 7 :=
  let i := p.1.1.1
  let j := p.1.1.2
  let c := 1 / Real.sqrt 2
  let v : EuclideanSpace ℝ (Fin 8) := WithLp.toLp 2 fun k : Fin 8 ↦
    if k = i then signReal p.2.1 * c else if k = j then signReal p.2.2 * c else 0
  mkSphere7 v (by
    have hij : i ≠ j := p.1.2.ne
    have hnorm (k : Fin 8) : ‖v k‖ ^ 2 =
        (if k = i then (1 / 2 : ℝ) else 0) + (if k = j then (1 / 2 : ℝ) else 0) := by
      have hcs : c ^ 2 = 1 / 2 := by simp [c]
      by_cases h1 : k = i
      · simp [v, h1, hij, Real.norm_eq_abs, sq_abs, mul_pow, signReal_sq, hcs]
      · by_cases h2 : k = j
        · simp [v, h2, hij.symm, Real.norm_eq_abs, sq_abs, mul_pow, signReal_sq, hcs]
        · simp [v, h1, h2]
    rw [EuclideanSpace.norm_sq_eq]
    simp_rw [hnorm, Finset.sum_add_distrib]
    simp
    norm_num)

/-- Even-parity Boolean vectors of length $8$ (indexing signs in $\widetilde{\omega}_{128}$). -/
abbrev EvenBoolVec8 : Type :=
  {f : Fin 8 → Bool // Even (Finset.univ.filter fun i : Fin 8 ↦ f i = true).card}

/-- The $128$ vectors of $\widetilde{\omega}_{128} \subset S^7$ with all coordinates
$\pm \frac{1}{2\sqrt{2}}$ and an even number of negative coordinates. -/
def e8Type2Point (f : EvenBoolVec8) : UnitSphere 7 :=
  let c := 1 / (2 * Real.sqrt 2)
  let v : EuclideanSpace ℝ (Fin 8) :=
    WithLp.toLp 2 (fun i : Fin 8 ↦ signReal (f.1 i) * c)
  mkSphere7 v (by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm (i : Fin 8) : ‖v i‖ ^ 2 = 1 / 8 := by
      change |signReal (f.1 i) * c| ^ 2 = 1 / 8
      rw [sq_abs, mul_pow, signReal_sq, one_mul]
      simp [c, mul_pow]
      norm_num
    have hsum : ∑ i : Fin 8, ‖v i‖ ^ 2 = ∑ _i : Fin 8, (1 / 8 : ℝ) :=
      Finset.sum_congr rfl fun i _ ↦ hterm i
    rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    norm_num)

/-- Subset $\widetilde{\omega}_{112} \subset S^7$. -/
def e8Type1Set : Finset (UnitSphere 7) :=
  Finset.univ.image e8Type1Point

/-- Subset $\widetilde{\omega}_{128} \subset S^7$. -/
def e8Type2Set : Finset (UnitSphere 7) :=
  Finset.univ.image e8Type2Point

/-- Configuration $\overline{\omega}_{240} = \widetilde{\omega}_{112} \cup \widetilde{\omega}_{128}
\subset S^7$ of normalized minimal vectors of the $E_8$ lattice. -/
def e8Set : Finset (UnitSphere 7) :=
  e8Type1Set ∪ e8Type2Set

theorem e8Set_def : e8Set = e8Type1Set ∪ e8Type2Set := by
  rfl

theorem e8Type1Point_injective : Function.Injective e8Type1Point := by
  intro ⟨⟨⟨i₁, j₁⟩, hij₁⟩, a₁, b₁⟩ ⟨⟨⟨i₂, j₂⟩, hij₂⟩, a₂, b₂⟩ h
  have hv := congrArg (fun u : UnitSphere 7 ↦ (u : EuclideanSpace ℝ (Fin 8))) h
  have hval (k : Fin 8) :
      ((e8Type1Point (⟨(i₁, j₁), hij₁⟩, a₁, b₁) : UnitSphere 7) :
        EuclideanSpace ℝ (Fin 8)) k =
      ((e8Type1Point (⟨(i₂, j₂), hij₂⟩, a₂, b₂) : UnitSphere 7) :
        EuclideanSpace ℝ (Fin 8)) k :=
    congrArg (fun w : EuclideanSpace ℝ (Fin 8) ↦ w k) hv
  have hc_pos : 0 < 1 / Real.sqrt 2 := one_div_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  have h_in₁ : i₁ = i₂ ∨ i₁ = j₂ := by
    have hk := hval i₁
    dsimp [e8Type1Point, mkSphere7] at hk
    by_contra! hnot
    have h0 : signReal a₁ * (1 / Real.sqrt 2) = 0 := by
      calc signReal a₁ * (1 / Real.sqrt 2) =
          (if i₁ = i₁ then signReal a₁ * (1 / Real.sqrt 2)
           else if i₁ = j₁ then signReal b₁ * (1 / Real.sqrt 2) else 0) := by simp
        _ = (if i₁ = i₂ then signReal a₂ * (1 / Real.sqrt 2)
             else if i₁ = j₂ then signReal b₂ * (1 / Real.sqrt 2) else 0) := hk
        _ = 0 := by simp [hnot.1, hnot.2]
    exact mul_ne_zero (signReal_ne_zero a₁) hc_pos.ne' h0
  have h_in₂ : j₁ = i₂ ∨ j₁ = j₂ := by
    have hk := hval j₁
    dsimp [e8Type1Point, mkSphere7] at hk
    by_contra! hnot
    have h0 : signReal b₁ * (1 / Real.sqrt 2) = 0 := by
      calc signReal b₁ * (1 / Real.sqrt 2) =
          (if j₁ = i₁ then signReal a₁ * (1 / Real.sqrt 2)
           else if j₁ = j₁ then signReal b₁ * (1 / Real.sqrt 2) else 0) := by
            simp [hij₁.ne.symm]
        _ = (if j₁ = i₂ then signReal a₂ * (1 / Real.sqrt 2)
             else if j₁ = j₂ then signReal b₂ * (1 / Real.sqrt 2) else 0) := hk
        _ = 0 := by simp [hnot.1, hnot.2]
    exact mul_ne_zero (signReal_ne_zero b₁) hc_pos.ne' h0
  have hij_eq : i₁ = i₂ ∧ j₁ = j₂ := by
    rcases h_in₁ with rfl | rfl <;> rcases h_in₂ with h2 | h2
    · exact absurd h2 hij₁.ne.symm
    · exact ⟨rfl, h2⟩
    · rw [h2] at hij₁; exact absurd hij₁ (lt_asymm hij₂)
    · exact absurd h2 hij₁.ne.symm
  rcases hij_eq with ⟨rfl, rfl⟩
  have hi := hval i₁
  have hj := hval j₁
  dsimp [e8Type1Point, mkSphere7] at hi hj
  simp only [↓reduceIte] at hi
  simp only [hij₁.ne.symm, ↓reduceIte] at hj
  have ha : a₁ = a₂ := signReal_eq_iff.mp (mul_right_cancel₀ hc_pos.ne' hi)
  have hb : b₁ = b₂ := signReal_eq_iff.mp (mul_right_cancel₀ hc_pos.ne' hj)
  subst ha hb; rfl

theorem e8Type2Point_injective : Function.Injective e8Type2Point := by
  intro f₁ f₂ h
  have hv := congrArg (fun u : UnitSphere 7 ↦ (u : EuclideanSpace ℝ (Fin 8))) h
  ext1; funext i
  have hi := congrArg (fun w : EuclideanSpace ℝ (Fin 8) ↦ w i) hv
  dsimp [e8Type2Point, mkSphere7] at hi
  have hc : 0 < 1 / (2 * Real.sqrt 2) := one_div_pos.mpr (by positivity)
  exact signReal_eq_iff.mp (mul_right_cancel₀ hc.ne' hi)

theorem disjoint_e8Type1Set_e8Type2Set : Disjoint e8Type1Set e8Type2Set := by
  rw [Finset.disjoint_left]
  intro u hu1 hu2
  rcases Finset.mem_image.mp hu1 with ⟨⟨⟨⟨i, j⟩, hij⟩, a, b⟩, -, rfl⟩
  rcases Finset.mem_image.mp hu2 with ⟨f, -, hf⟩
  have hv := congrArg (fun w : UnitSphere 7 ↦ (w : EuclideanSpace ℝ (Fin 8))) hf
  let k : Fin 8 :=
    if i.val ≠ 0 ∧ j.val ≠ 0 then 0
    else if i.val ≠ 1 ∧ j.val ≠ 1 then 1
    else 2
  have hki : k ≠ i := by
    intro heq
    have hv' := congrArg Fin.val heq
    dsimp [k] at hv'
    split_ifs at hv' <;> omega
  have hkj : k ≠ j := by
    intro heq
    have hv' := congrArg Fin.val heq
    dsimp [k] at hv'
    split_ifs at hv' <;> omega
  have hk := congrArg (fun w : EuclideanSpace ℝ (Fin 8) ↦ w k) hv
  dsimp [e8Type1Point, e8Type2Point, mkSphere7] at hk
  have h0 : signReal (f.1 k) * (1 / (2 * Real.sqrt 2)) = 0 := by
    calc signReal (f.1 k) * (1 / (2 * Real.sqrt 2)) =
        (if k = i then signReal a * (1 / Real.sqrt 2)
         else if k = j then signReal b * (1 / Real.sqrt 2) else 0) := hk
      _ = 0 := by simp [hki, hkj]
  have hc : 0 < 1 / (2 * Real.sqrt 2) := one_div_pos.mpr (by positivity)
  exact mul_ne_zero (signReal_ne_zero (f.1 k)) hc.ne' h0

/-- Odd-parity Boolean vectors of length $8$ (used in Type 3 of $\overline{\omega}_{2160}$). -/
abbrev OddBoolVec8 : Type :=
  {f : Fin 8 → Bool // Odd (Finset.univ.filter fun i : Fin 8 ↦ f i = true).card}

/-- Type 1 ($1120$) points of $\overline{\omega}_{2160}$: $4$ zeros and $4$ entries $\pm 1/2$. -/
def e8DualType1Point (p : Σ S : {S : Finset (Fin 8) // S.card = 4}, (S.1 → Bool)) :
    UnitSphere 7 :=
  let v : EuclideanSpace ℝ (Fin 8) := WithLp.toLp 2 fun i : Fin 8 ↦
    if hi : i ∈ p.1.1 then signReal (p.2 ⟨i, hi⟩) / 2 else 0
  mkSphere7 v (by
    rw [EuclideanSpace.norm_sq_eq]
    have hsum : ∑ i : Fin 8, ‖v i‖ ^ 2 = ∑ _i ∈ p.1.1, (1 / 4 : ℝ) := by
      rw [← Finset.sum_subset (Finset.subset_univ p.1.1)]
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp [v, hi, Real.norm_eq_abs, div_pow, signReal_sq]; norm_num
      · intro i _ hi
        simp [v, hi]
    rw [hsum, Finset.sum_const, p.1.2]
    norm_num)

/-- Type 2 ($16$) points of $\overline{\omega}_{2160}$: $\pm e_i$. -/
def e8DualType2Point (p : Fin 8 × Bool) : UnitSphere 7 :=
  let v : EuclideanSpace ℝ (Fin 8) :=
    WithLp.toLp 2 fun i : Fin 8 ↦ if i = p.1 then signReal p.2 else 0
  mkSphere7 v (by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm (i : Fin 8) : ‖v i‖ ^ 2 = if i = p.1 then (1 : ℝ) else 0 := by
      by_cases h : i = p.1
      · simp [v, h, Real.norm_eq_abs, sq_abs, signReal_sq]
      · simp [v, h]
    simp_rw [hterm]
    simp)

/-- Type 3 ($1024$) points of $\overline{\omega}_{2160}$: one entry $\pm 3/4$, seven entries
$\pm 1/4$, odd number of negative entries. -/
def e8DualType3Point (p : Fin 8 × OddBoolVec8) : UnitSphere 7 :=
  let v : EuclideanSpace ℝ (Fin 8) := WithLp.toLp 2 fun i : Fin 8 ↦
    signReal (p.2.1 i) * (if i = p.1 then (3 / 4 : ℝ) else 1 / 4)
  mkSphere7 v (by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm (i : Fin 8) :
        ‖v i‖ ^ 2 = (if i = p.1 then (1 / 2 : ℝ) else 0) + (1 / 16 : ℝ) := by
      change |signReal (p.2.1 i) * (if i = p.1 then (3 / 4 : ℝ) else 1 / 4)| ^ 2 = _
      rw [sq_abs, mul_pow, signReal_sq, one_mul]
      by_cases h : i = p.1 <;> simp [h] <;> norm_num
    simp_rw [hterm, Finset.sum_add_distrib]
    simp
    norm_num)

/-- Subset of $1120$ points in $\overline{\omega}_{2160}$. -/
def e8DualType1Set : Finset (UnitSphere 7) := Finset.univ.image e8DualType1Point

/-- Subset of $16$ points in $\overline{\omega}_{2160}$. -/
def e8DualType2Set : Finset (UnitSphere 7) := Finset.univ.image e8DualType2Point

/-- Subset of $1024$ points in $\overline{\omega}_{2160}$. -/
def e8DualType3Set : Finset (UnitSphere 7) := Finset.univ.image e8DualType3Point

/-- The $2160$-point dual configuration $\overline{\omega}_{2160} \subset S^7$. -/
def e8DualSet : Finset (UnitSphere 7) :=
  e8DualType1Set ∪ e8DualType2Set ∪ e8DualType3Set

/-- Definitional unfolding of `e8DualSet`. -/
theorem e8DualSet_def : e8DualSet = e8DualType1Set ∪ e8DualType2Set ∪ e8DualType3Set := by
  rfl

/-- Coordinate form of `icosahedronRawVec`. -/
theorem icosahedronRawVec_eq (k : Fin 3) (b₁ b₂ : Bool) :
    icosahedronRawVec k b₁ b₂ = match k with
      | 0 => WithLp.toLp 2
          ![0, (if b₁ then (-1 : ℝ) else 1), (if b₂ then (-1 : ℝ) else 1) * phi]
      | 1 => WithLp.toLp 2
          ![(if b₁ then (-1 : ℝ) else 1), (if b₂ then (-1 : ℝ) else 1) * phi, 0]
      | 2 => WithLp.toLp 2
          ![(if b₂ then (-1 : ℝ) else 1) * phi, 0, (if b₁ then (-1 : ℝ) else 1)] := by
  fin_cases k <;> rfl

/-- Ambient Euclidean vector of `icosahedronPoint`. -/
theorem icosahedronPoint_coe (p : Fin 3 × Bool × Bool) :
    ((icosahedronPoint p : UnitSphere 2) : EuclideanSpace ℝ (Fin 3)) =
      (1 / Real.sqrt (phi + 2)) • icosahedronRawVec p.1 p.2.1 p.2.2 := by
  rfl

/-- Coordinate form of `dodecahedronRawVec` on `.inl`. -/
theorem dodecahedronRawVec_inl (b₁ b₂ b₃ : Bool) :
    dodecahedronRawVec (.inl (b₁, b₂, b₃)) = WithLp.toLp 2
      ![(if b₁ then (-1 : ℝ) else 1), (if b₂ then (-1 : ℝ) else 1),
        (if b₃ then (-1 : ℝ) else 1)] := by
  rfl

/-- Coordinate form of `dodecahedronRawVec` on `.inr`. -/
theorem dodecahedronRawVec_inr (k : Fin 3) (b₁ b₂ : Bool) :
    dodecahedronRawVec (.inr (k, b₁, b₂)) = match k with
      | 0 => WithLp.toLp 2
          ![0, (if b₁ then (-1 : ℝ) else 1) * phi, (if b₂ then (-1 : ℝ) else 1) / phi]
      | 1 => WithLp.toLp 2
          ![(if b₁ then (-1 : ℝ) else 1) * phi, (if b₂ then (-1 : ℝ) else 1) / phi, 0]
      | 2 => WithLp.toLp 2
          ![(if b₂ then (-1 : ℝ) else 1) / phi, 0, (if b₁ then (-1 : ℝ) else 1) * phi] := by
  fin_cases k <;> rfl

/-- Ambient Euclidean vector of `dodecahedronPoint`. -/
theorem dodecahedronPoint_coe (p : (Bool × Bool × Bool) ⊕ (Fin 3 × Bool × Bool)) :
    ((dodecahedronPoint p : UnitSphere 2) : EuclideanSpace ℝ (Fin 3)) =
      (1 / Real.sqrt 3) • dodecahedronRawVec p := by
  rfl

/-- Definitional unfolding of `e8Type1Set`. -/
theorem e8Type1Set_def : e8Type1Set = Finset.univ.image e8Type1Point := by rfl

/-- Definitional unfolding of `e8Type2Set`. -/
theorem e8Type2Set_def : e8Type2Set = Finset.univ.image e8Type2Point := by rfl

/-- Definitional unfolding of `e8DualType1Set`. -/
theorem e8DualType1Set_def : e8DualType1Set = Finset.univ.image e8DualType1Point := by rfl

/-- Definitional unfolding of `e8DualType2Set`. -/
theorem e8DualType2Set_def : e8DualType2Set = Finset.univ.image e8DualType2Point := by rfl

/-- Definitional unfolding of `e8DualType3Set`. -/
theorem e8DualType3Set_def : e8DualType3Set = Finset.univ.image e8DualType3Point := by rfl

/-- Coordinate evaluation of `e8Type1Point`. -/
theorem e8Type1Point_apply (p : {q : Fin 8 × Fin 8 // q.1 < q.2} × Bool × Bool) (k : Fin 8) :
    ((e8Type1Point p : UnitSphere 7) : EuclideanSpace ℝ (Fin 8)) k =
      if k = p.1.1.1 then (if p.2.1 then (-1 : ℝ) else 1) * (1 / Real.sqrt 2)
      else if k = p.1.1.2 then (if p.2.2 then (-1 : ℝ) else 1) * (1 / Real.sqrt 2) else 0 := by
  rfl

/-- Coordinate evaluation of `e8Type2Point`. -/
theorem e8Type2Point_apply (f : EvenBoolVec8) (i : Fin 8) :
    ((e8Type2Point f : UnitSphere 7) : EuclideanSpace ℝ (Fin 8)) i =
      (if f.1 i then (-1 : ℝ) else 1) * (1 / (2 * Real.sqrt 2)) := by
  rfl

/-- Coordinate evaluation of `e8DualType1Point`. -/
theorem e8DualType1Point_apply
    (p : Σ S : {S : Finset (Fin 8) // S.card = 4}, (S.1 → Bool)) (i : Fin 8) :
    ((e8DualType1Point p : UnitSphere 7) : EuclideanSpace ℝ (Fin 8)) i =
      if hi : i ∈ p.1.1 then (if p.2 ⟨i, hi⟩ then (-1 : ℝ) else 1) / 2 else 0 := by
  rfl

/-- Coordinate evaluation of `e8DualType2Point`. -/
theorem e8DualType2Point_apply (p : Fin 8 × Bool) (i : Fin 8) :
    ((e8DualType2Point p : UnitSphere 7) : EuclideanSpace ℝ (Fin 8)) i =
      if i = p.1 then (if p.2 then (-1 : ℝ) else 1) else 0 := by
  rfl

/-- Coordinate evaluation of `e8DualType3Point`. -/
theorem e8DualType3Point_apply (p : Fin 8 × OddBoolVec8) (i : Fin 8) :
    ((e8DualType3Point p : UnitSphere 7) : EuclideanSpace ℝ (Fin 8)) i =
      (if p.2.1 i then (-1 : ℝ) else 1) * (if i = p.1 then (3 / 4 : ℝ) else 1 / 4) := by
  rfl

end Papers.arxiv_2210_04295
