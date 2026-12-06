module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jayadev S. Athreya, Cristian Cobeli,
   Alexandru Zaharescu, "Visibility phenomena in hypercubes", arXiv:2204.03147v1,
   https://arxiv.org/abs/2204.03147v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.Interval

/-!
# Core Definitions for Visibility Phenomena in Hypercubes

This module defines the fundamental geometric, arithmetic, and asymptotic objects studied in
*Visibility phenomena in hypercubes* (`arXiv:2204.03147`): the integer hypercube lattice
$\mathcal{W} = [0, N]^d \cap \mathbb{Z}^d$, the Euclidean embedding into
`EuclideanSpace ℝ (Fin d)`, normalized distances, mutual visibility of lattice points (together
with the equivalence between $\gcd = 1$ and the absence of interior lattice points on the line
segment), the sets $\Omega$, $\Omega_K$, and $\Psi$, visual spectra $\sigma(\mathscr{M}',
\mathscr{M}'')$, the empirical moments $A_{\mathrm{vis}}(d, N)$ and
$\mathfrak{M}_{2,\mathrm{vis}}(d, N)$, the distinguished polytopes $\mathscr{C}$, $\mathscr{G}$,
and $\mathscr{B}$, and the self-visibility constants $\Lambda_{d,K}$ and $C_{\mathrm{FT}}$.

## Main declarations

- `hypercubeLattice`: the finite set $\mathcal{W} = [0, N]^d \cap \mathbb{Z}^d$.
- `toEuclidean`, `eucDist`, `normDist`: canonical Euclidean embedding and distances.
- `IsVisible`, `isVisible_iff_no_interior_lattice_point`: visibility predicate and geometric
  equivalence.
- `visiblePairs`, `selfVisiblePolytopes`, `visibleRayPairs`: $\Omega$, $\Omega_K$, and $\Psi$.
- `raySin`, `visualSpectrum`, `visualSpectrumSelf`: ray sines and visual spectra.
- `avgSqDist`, `secondMomentVis`: $A_{\mathrm{vis}}(d, N)$ and
  $\mathfrak{M}_{2,\mathrm{vis}}(d, N)$.
- `IsLimitSet`: Kuratowski/Hausdorff limit set predicate along a filter.
- `pointC`, `polytopeC`, `modInvRep`, `pointG`, `polytopeG`, `pointB`, `polytopeB`,
  `polytopeNormDist`: the three distinguished polytopes $\mathscr{C}$, $\mathscr{G}$, $\mathscr{B}$.
- `realZeta`, `selfVisibleConst`, `fellerTornierConst`: $\zeta(d)$, $\Lambda_{d, K}$,
  $C_{\mathrm{FT}}$.

## Source correspondence

- `main.tex` (`arXiv:2204.03147`):
  - Section 1 (`eqgcd`, `eqSines`, `eqSymmetryMatrixC`, `eqSymmetryMatrixG`):
    `hypercubeLattice`, `eucDist`, `normDist`, `IsVisible`, `visiblePairs`,
    `selfVisiblePolytopes`, `visibleRayPairs`, `visualSpectrum`, `pointC`, `pointG`,
    `selfVisibleConst`, `fellerTornierConst`.
  - Section 2.5 (`eqPointdh`): `pointB`, `polytopeB`.
  - Sections 4–5 (`eqAv110`, `eqM221`): `avgSqDist`, `secondMomentVis`.
-/

public section

namespace Papers.arxiv_2204_03147

open scoped RealInnerProductSpace

/-! ### Hypercube lattice and Euclidean distances -/

/-- The lattice $\mathcal{W} = [0, N]^d \cap \mathbb{Z}^d$ of $(N + 1)^d$ integer points in the
$d$-dimensional hypercube of side length $N$. -/
def hypercubeLattice (d N : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (0 : ℤ) (N : ℤ)

theorem hypercubeLattice_def (d N : ℕ) :
    hypercubeLattice d N = Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (0 : ℤ) (N : ℤ) := by rfl

@[simp]
theorem mem_hypercubeLattice {d N : ℕ} {v : Fin d → ℤ} :
    v ∈ hypercubeLattice d N ↔ ∀ i : Fin d, 0 ≤ v i ∧ v i ≤ (N : ℤ) := by
  simp [hypercubeLattice, Fintype.mem_piFinset, Finset.mem_Icc]

@[simp]
theorem card_hypercubeLattice (d N : ℕ) :
    (hypercubeLattice d N).card = (N + 1) ^ d := by
  simp only [hypercubeLattice, Fintype.card_piFinset, Int.card_Icc, sub_zero]
  have h : ((N : ℤ) + 1).toNat = N + 1 := by omega
  simp [h]

theorem zero_mem_hypercubeLattice (d N : ℕ) : (0 : Fin d → ℤ) ∈ hypercubeLattice d N := by
  simp

/-- Canonical embedding of an integer vector $\mathbf{v} \in \mathbb{Z}^d$ into
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def toEuclidean {d : ℕ} (v : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm fun i ↦ (v i : ℝ)

theorem toEuclidean_def {d : ℕ} (v : Fin d → ℤ) :
    toEuclidean v = (EuclideanSpace.equiv (Fin d) ℝ).symm (fun i ↦ (v i : ℝ)) := by rfl

@[simp]
theorem toEuclidean_apply {d : ℕ} (v : Fin d → ℤ) (i : Fin d) :
    toEuclidean v i = (v i : ℝ) := by rfl

@[simp]
theorem toEuclidean_zero (d : ℕ) : toEuclidean (0 : Fin d → ℤ) = 0 := by
  ext i; simp

theorem toEuclidean_injective (d : ℕ) : Function.Injective (@toEuclidean d) := by
  intro v w h
  funext i
  have hi := congr_arg (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) h
  simpa using hi

@[simp]
theorem toEuclidean_eq_zero_iff {d : ℕ} {v : Fin d → ℤ} : toEuclidean v = 0 ↔ v = 0 := by
  constructor
  · intro h; exact toEuclidean_injective d (by simpa using h)
  · rintro rfl; simp

@[simp]
theorem toEuclidean_sub {d : ℕ} (v w : Fin d → ℤ) :
    toEuclidean (v - w) = toEuclidean v - toEuclidean w := by
  ext i; simp

theorem norm_sq_toEuclidean {d : ℕ} (v : Fin d → ℤ) :
    ‖toEuclidean v‖ ^ 2 = ∑ i : Fin d, ((v i : ℝ) ^ 2) := by
  rw [EuclideanSpace.norm_sq_eq]
  simp

theorem inner_toEuclidean {d : ℕ} (v w : Fin d → ℤ) :
    ⟪toEuclidean v, toEuclidean w⟫ = ∑ i : Fin d, (v i : ℝ) * (w i : ℝ) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, mul_comm]

/-- The Euclidean distance $\mathfrak{d}(\mathbf{v}, \mathbf{w})$ between two lattice points
$\mathbf{v}, \mathbf{w} \in \mathbb{Z}^d$. -/
noncomputable def eucDist {d : ℕ} (v w : Fin d → ℤ) : ℝ :=
  dist (toEuclidean v) (toEuclidean w)

theorem eucDist_def {d : ℕ} (v w : Fin d → ℤ) :
    eucDist v w = dist (toEuclidean v) (toEuclidean w) := by rfl

@[simp]
theorem eucDist_self {d : ℕ} (v : Fin d → ℤ) : eucDist v v = 0 :=
  dist_self _

theorem eucDist_comm {d : ℕ} (v w : Fin d → ℤ) : eucDist v w = eucDist w v :=
  dist_comm _ _

theorem eucDist_nonneg {d : ℕ} (v w : Fin d → ℤ) : 0 ≤ eucDist v w :=
  dist_nonneg

theorem eucDist_sq {d : ℕ} (v w : Fin d → ℤ) :
    eucDist v w ^ 2 = ∑ i : Fin d, ((w i : ℝ) - (v i : ℝ)) ^ 2 := by
  rw [eucDist, EuclideanSpace.dist_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [toEuclidean_apply, toEuclidean_apply, Real.dist_eq, sq_abs]
  ring

theorem eucDist_eq_sqrt {d : ℕ} (v w : Fin d → ℤ) :
    eucDist v w = Real.sqrt (∑ i : Fin d, ((w i : ℝ) - (v i : ℝ)) ^ 2) := by
  rw [← eucDist_sq, Real.sqrt_sq (eucDist_nonneg v w)]

theorem eucDist_zero_left {d : ℕ} (v : Fin d → ℤ) :
    eucDist 0 v = ‖toEuclidean v‖ := by
  rw [eucDist, toEuclidean_zero, dist_zero_left]

/-- The normalized Euclidean distance
$\mathfrak{d}_d(\mathbf{v}, \mathbf{w}) = \frac{1}{N \sqrt{d}} \mathfrak{d}(\mathbf{v}, \mathbf{w})$
on the $d$-dimensional hypercube $[0, N]^d$. -/
noncomputable def normDist (d N : ℕ) (v w : Fin d → ℤ) : ℝ :=
  eucDist v w / ((N : ℝ) * Real.sqrt d)

theorem normDist_def (d N : ℕ) (v w : Fin d → ℤ) :
    normDist d N v w = eucDist v w / ((N : ℝ) * Real.sqrt d) := by rfl

theorem normDist_nonneg (d N : ℕ) (v w : Fin d → ℤ) : 0 ≤ normDist d N v w :=
  div_nonneg (eucDist_nonneg v w) (by positivity)

theorem normDist_comm (d N : ℕ) (v w : Fin d → ℤ) : normDist d N v w = normDist d N w v := by
  simp [normDist, eucDist_comm]

theorem normDist_sq {d N : ℕ} (v w : Fin d → ℤ) :
    normDist d N v w ^ 2 =
      (∑ i : Fin d, ((w i : ℝ) - (v i : ℝ)) ^ 2) / ((N : ℝ) ^ 2 * (d : ℝ)) := by
  rw [normDist, div_pow, eucDist_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]

theorem eucDist_sq_le_of_mem_hypercubeLattice {d N : ℕ} {v w : Fin d → ℤ}
    (hv : v ∈ hypercubeLattice d N) (hw : w ∈ hypercubeLattice d N) :
    eucDist v w ^ 2 ≤ (d : ℝ) * (N : ℝ) ^ 2 := by
  rw [eucDist_sq]
  have hle : ∀ i : Fin d, ((w i : ℝ) - (v i : ℝ)) ^ 2 ≤ (N : ℝ) ^ 2 := by
    intro i
    have hvi := (mem_hypercubeLattice.mp hv) i
    have hwi := (mem_hypercubeLattice.mp hw) i
    have hv0 : (0 : ℝ) ≤ v i := by exact_mod_cast hvi.1
    have hvN : (v i : ℝ) ≤ N := by exact_mod_cast hvi.2
    have hw0 : (0 : ℝ) ≤ w i := by exact_mod_cast hwi.1
    have hwN : (w i : ℝ) ≤ N := by exact_mod_cast hwi.2
    nlinarith
  calc ∑ i : Fin d, ((w i : ℝ) - (v i : ℝ)) ^ 2
      ≤ ∑ _i : Fin d, (N : ℝ) ^ 2 := Finset.sum_le_sum fun i _ ↦ hle i
    _ = (d : ℝ) * (N : ℝ) ^ 2 := by simp

theorem normDist_le_one {d N : ℕ} {v w : Fin d → ℤ}
    (hv : v ∈ hypercubeLattice d N) (hw : w ∈ hypercubeLattice d N) :
    normDist d N v w ≤ 1 := by
  by_cases hN : N = 0
  · subst hN; simp [normDist]
  · by_cases hd : d = 0
    · subst hd; simp [normDist]
    · have hpos : (0 : ℝ) < (N : ℝ) * Real.sqrt d := by
        have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
        have hd' : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
        positivity
      rw [normDist, div_le_one hpos]
      have hsq : eucDist v w ^ 2 ≤ ((N : ℝ) * Real.sqrt d) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d), mul_comm]
        exact eucDist_sq_le_of_mem_hypercubeLattice hv hw
      nlinarith [eucDist_nonneg v w]

/-! ### Mutual visibility and geometric equivalence -/

/-- Two integer lattice points $\mathbf{v}, \mathbf{w} \in \mathbb{Z}^d$ are *visible from each
other* if $\gcd(v_1 - w_1, \dots, v_d - w_d) = 1$. -/
@[expose] def IsVisible {d : ℕ} (v w : Fin d → ℤ) : Prop :=
  (Finset.univ : Finset (Fin d)).gcd (fun i ↦ Int.natAbs (v i - w i)) = 1

theorem isVisible_def {d : ℕ} (v w : Fin d → ℤ) :
    IsVisible v w ↔ (Finset.univ : Finset (Fin d)).gcd (fun i ↦ Int.natAbs (v i - w i)) = 1 :=
  Iff.rfl

instance instDecidableIsVisible {d : ℕ} (v w : Fin d → ℤ) :
    Decidable (IsVisible v w) :=
  inferInstanceAs
    (Decidable ((Finset.univ : Finset (Fin d)).gcd (fun i ↦ Int.natAbs (v i - w i)) = 1))

theorem isVisible_symm {d : ℕ} {v w : Fin d → ℤ} (h : IsVisible v w) : IsVisible w v := by
  rw [IsVisible] at h ⊢
  have heq : (fun i : Fin d ↦ Int.natAbs (w i - v i)) = fun i ↦ Int.natAbs (v i - w i) := by
    funext i
    rw [← Int.natAbs_neg, neg_sub]
  rwa [heq]

theorem isVisible_comm {d : ℕ} (v w : Fin d → ℤ) : IsVisible v w ↔ IsVisible w v :=
  ⟨isVisible_symm, isVisible_symm⟩

theorem not_isVisible_self {d : ℕ} (v : Fin d → ℤ) : ¬ IsVisible v v := by
  rw [IsVisible]
  have h0 : (Finset.univ : Finset (Fin d)).gcd (fun i ↦ Int.natAbs (v i - v i)) = 0 := by
    rw [← zero_dvd_iff, Finset.dvd_gcd_iff]
    intro i _
    simp
  rw [h0]
  norm_num

theorem ne_of_isVisible {d : ℕ} {v w : Fin d → ℤ} (h : IsVisible v w) : v ≠ w := by
  rintro rfl
  exact not_isVisible_self v h

theorem isVisible_zero_iff {d : ℕ} (v : Fin d → ℤ) :
    IsVisible 0 v ↔ (Finset.univ : Finset (Fin d)).gcd (fun i ↦ Int.natAbs (v i)) = 1 := by
  simp [IsVisible]

theorem isVisible_iff_forall_dvd {d : ℕ} {v w : Fin d → ℤ} :
    IsVisible v w ↔ v ≠ w ∧ ∀ b : ℕ, 2 ≤ b → ¬ ∀ i : Fin d, (b : ℤ) ∣ v i - w i := by
  set g : ℕ := (Finset.univ : Finset (Fin d)).gcd (fun i ↦ Int.natAbs (v i - w i))
  have hg_dvd : ∀ b : ℕ, b ∣ g ↔ ∀ i : Fin d, (b : ℤ) ∣ v i - w i := by
    intro b
    rw [Finset.dvd_gcd_iff]
    constructor
    · intro h i
      exact Int.natCast_dvd.mpr (h i (Finset.mem_univ i))
    · intro h i _
      exact Int.natCast_dvd.mp (h i)
  constructor
  · intro hg
    refine ⟨ne_of_isVisible hg, fun b hb hdiv ↦ ?_⟩
    have hbg : b ∣ g := (hg_dvd b).mpr hdiv
    rw [show g = 1 from hg] at hbg
    have := Nat.le_of_dvd one_pos hbg
    omega
  · rintro ⟨hne, hndvd⟩
    change g = 1
    by_cases hg0 : g = 0
    · exfalso
      apply hne
      funext i
      have h0 : g ∣ Int.natAbs (v i - w i) := Finset.gcd_dvd (Finset.mem_univ i)
      rw [hg0, zero_dvd_iff, Int.natAbs_eq_zero, sub_eq_zero] at h0
      exact h0
    · by_contra hg1
      have hg2 : 2 ≤ g := by omega
      exact hndvd g hg2 ((hg_dvd g).mp dvd_rfl)

/-- Geometric characterization of visibility: two lattice points $\mathbf{v}, \mathbf{w} \in
\mathbb{Z}^d$ satisfy $\gcd(v_1 - w_1, \dots, v_d - w_d) = 1$ if and only if they are distinct
and no integer lattice point lies strictly between them on the Euclidean line segment connecting
`toEuclidean v` and `toEuclidean w`. -/
theorem isVisible_iff_no_interior_lattice_point {d : ℕ} (v w : Fin d → ℤ) :
    IsVisible v w ↔
      v ≠ w ∧ ∀ u : Fin d → ℤ, ∀ t : ℝ, 0 < t → t < 1 →
        toEuclidean u ≠ (1 - t) • toEuclidean v + t • toEuclidean w := by
  rw [isVisible_iff_forall_dvd]
  refine and_congr_right fun hne ↦ ⟨?_, ?_⟩
  · intro hndvd u t ht0 ht1 hu
    have hcoord : ∀ i : Fin d, (u i - v i : ℝ) = t * ((w i - v i : ℤ) : ℝ) := by
      intro i
      have hi := congr_arg (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) hu
      simp only [toEuclidean_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi
      push_cast
      linarith
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin d, w i₀ - v i₀ ≠ 0 := by
      by_contra! hall
      exact hne (funext fun i ↦ (sub_eq_zero.mp (hall i)).symm)
    have ht_rat : ∃ q : ℚ, (q : ℝ) = t := by
      refine ⟨((u i₀ - v i₀ : ℤ) : ℚ) / ((w i₀ - v i₀ : ℤ) : ℚ), ?_⟩
      have hneR : ((w i₀ - v i₀ : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hi₀
      rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast, div_eq_iff hneR]
      simpa using hcoord i₀
    obtain ⟨q, hq⟩ := ht_rat
    have hq0 : (0 : ℚ) < q := by exact_mod_cast hq.symm ▸ ht0
    have hq1 : q < 1 := by exact_mod_cast hq.symm ▸ ht1
    have hden2 : 2 ≤ q.den := by
      by_contra hlt
      have hden1 : q.den = 1 := by have := q.den_pos; omega
      have hnum_gt : 0 < q.num := Rat.num_pos.mpr hq0
      have hnum_lt : q.num < (q.den : ℤ) := by
        have hqdiv : (q.num : ℚ) / (q.den : ℚ) < 1 := by
          simpa [Rat.num_div_den] using hq1
        have hdp : (0 : ℚ) < (q.den : ℚ) := Nat.cast_pos.mpr q.den_pos
        rw [div_lt_one hdp] at hqdiv
        exact_mod_cast hqdiv
      omega
    apply hndvd q.den hden2
    intro i
    have hci : (q.num : ℤ) * (w i - v i) = (q.den : ℤ) * (u i - v i) := by
      have h1 : ((u i - v i : ℤ) : ℝ) = ((q.num : ℤ) : ℝ) / ((q.den : ℕ) : ℝ) *
          ((w i - v i : ℤ) : ℝ) := by
        rw [← Rat.cast_def, hq]
        simpa using hcoord i
      have hdne : ((q.den : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
      have h2 : ((q.den : ℕ) : ℝ) * ((u i - v i : ℤ) : ℝ) =
          ((q.num : ℤ) : ℝ) * ((w i - v i : ℤ) : ℝ) := by
        field_simp [hdne] at h1
        linarith
      exact_mod_cast h2.symm
    have hcop : IsCoprime (q.den : ℤ) q.num := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      simpa [Int.gcd] using q.reduced.symm
    have hdvd : (q.den : ℤ) ∣ w i - v i :=
      hcop.dvd_of_dvd_mul_left ⟨u i - v i, by linarith⟩
    simpa [neg_sub] using dvd_neg.mpr hdvd
  · intro hno b hb hdiv
    let u : Fin d → ℤ := fun i ↦ v i + (w i - v i) / (b : ℤ)
    apply hno u ((1 : ℝ) / (b : ℝ)) (by positivity)
      (by rw [div_lt_one (by positivity)]; exact_mod_cast (by omega : 1 < b))
    ext i
    simp only [toEuclidean_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, u]
    have hbi : (b : ℤ) ∣ w i - v i := by
      simpa [neg_sub] using dvd_neg.mpr (hdiv i)
    obtain ⟨k, hk⟩ := hbi
    have hbne : (b : ℤ) ≠ 0 := by omega
    have hbneR : (b : ℝ) ≠ 0 := by positivity
    rw [hk, Int.mul_ediv_cancel_left k hbne]
    have hkR : (w i : ℝ) - (v i : ℝ) = (b : ℝ) * (k : ℝ) := by exact_mod_cast hk
    push_cast
    field_simp [hbneR]
    linarith

/-! ### Sets $\Omega$, $\Omega_K$, $\Psi$, and visual spectra -/

/-- The set $\Omega \subset \mathcal{W} \times \mathcal{W}$ of ordered pairs of mutually visible
lattice points in $[0, N]^d$. -/
@[expose] def visiblePairs (d N : ℕ) : Finset ((Fin d → ℤ) × (Fin d → ℤ)) :=
  (hypercubeLattice d N ×ˢ hypercubeLattice d N).filter fun p ↦ IsVisible p.1 p.2

theorem visiblePairs_def (d N : ℕ) :
    visiblePairs d N =
      (hypercubeLattice d N ×ˢ hypercubeLattice d N).filter fun p ↦ IsVisible p.1 p.2 := by rfl

@[simp]
theorem mem_visiblePairs {d N : ℕ} {p : (Fin d → ℤ) × (Fin d → ℤ)} :
    p ∈ visiblePairs d N ↔
      p.1 ∈ hypercubeLattice d N ∧ p.2 ∈ hypercubeLattice d N ∧ IsVisible p.1 p.2 := by
  simp [visiblePairs, and_assoc]

theorem visiblePairs_nonempty {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N) :
    (visiblePairs d N).Nonempty := by
  let e : Fin d → ℤ := fun i ↦ if i.val = 0 then 1 else 0
  refine ⟨(0, e), mem_visiblePairs.mpr ⟨zero_mem_hypercubeLattice d N, ?_, ?_⟩⟩
  · rw [mem_hypercubeLattice]
    intro i
    dsimp only [e]
    split_ifs <;> omega
  · rw [isVisible_zero_iff]
    refine Nat.dvd_one.mp ?_
    have h := Finset.gcd_dvd (s := Finset.univ) (f := fun i : Fin d ↦ Int.natAbs (e i))
      (Finset.mem_univ ⟨0, hd⟩)
    simpa [e] using h

theorem card_visiblePairs_pos {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N) :
    0 < (visiblePairs d N).card :=
  Finset.card_pos.mpr (visiblePairs_nonempty hd hN)

/-- The set $\Omega_K \subset \mathcal{W}^K$ of ordered self-visible $K$-polytopes whose vertices
are pairwise mutually visible. -/
def selfVisiblePolytopes (d N K : ℕ) : Finset (Fin K → Fin d → ℤ) :=
  (Fintype.piFinset fun _ : Fin K ↦ hypercubeLattice d N).filter fun P ↦
    ∀ i j : Fin K, i ≠ j → IsVisible (P i) (P j)

theorem selfVisiblePolytopes_def (d N K : ℕ) :
    selfVisiblePolytopes d N K =
      (Fintype.piFinset fun _ : Fin K ↦ hypercubeLattice d N).filter fun P ↦
        ∀ i j : Fin K, i ≠ j → IsVisible (P i) (P j) := by rfl

@[simp]
theorem mem_selfVisiblePolytopes {d N K : ℕ} {P : Fin K → Fin d → ℤ} :
    P ∈ selfVisiblePolytopes d N K ↔
      (∀ i : Fin K, P i ∈ hypercubeLattice d N) ∧
        ∀ i j : Fin K, i ≠ j → IsVisible (P i) (P j) := by
  simp [selfVisiblePolytopes, Fintype.mem_piFinset]

theorem selfVisiblePolytopes_nonempty {d N K : ℕ} (hN : 1 ≤ N) (hK : K ≤ 2 ^ d) :
    (selfVisiblePolytopes d N K).Nonempty := by
  have hcard : Fintype.card (Fin d → Bool) = 2 ^ d := by simp
  let e : Fin (2 ^ d) ≃ (Fin d → Bool) := (Fintype.equivFinOfCardEq hcard).symm
  let P : Fin K → Fin d → ℤ := fun k i ↦ if e ⟨k.val, lt_of_lt_of_le k.isLt hK⟩ i then 1 else 0
  refine ⟨P, mem_selfVisiblePolytopes.mpr ⟨fun k ↦ ?_, fun k₁ k₂ hne ↦ ?_⟩⟩
  · rw [mem_hypercubeLattice]
    intro i
    dsimp only [P]
    split_ifs <;> omega
  · have hne' : e ⟨k₁.val, lt_of_lt_of_le k₁.isLt hK⟩ ≠ e ⟨k₂.val, lt_of_lt_of_le k₂.isLt hK⟩ := by
      intro heq
      have hfin := e.injective heq
      exact hne (Fin.ext (Fin.mk.inj hfin))
    obtain ⟨i, hi⟩ : ∃ i : Fin d,
        e ⟨k₁.val, lt_of_lt_of_le k₁.isLt hK⟩ i ≠ e ⟨k₂.val, lt_of_lt_of_le k₂.isLt hK⟩ i := by
      by_contra! hall
      exact hne' (funext hall)
    rw [isVisible_def]
    refine Nat.dvd_one.mp ?_
    have hdvd := Finset.gcd_dvd (s := Finset.univ)
      (f := fun j : Fin d ↦ Int.natAbs (P k₁ j - P k₂ j)) (Finset.mem_univ i)
    have habs : Int.natAbs (P k₁ i - P k₂ i) = 1 := by
      dsimp only [P]
      cases h1 : e ⟨k₁.val, lt_of_lt_of_le k₁.isLt hK⟩ i <;>
        cases h2 : e ⟨k₂.val, lt_of_lt_of_le k₂.isLt hK⟩ i <;> simp_all
    rwa [habs] at hdvd

theorem selfVisiblePolytopes_eq_empty_of_gt {d N K : ℕ} (hK : 2 ^ d < K) :
    selfVisiblePolytopes d N K = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro P hP
  rw [mem_selfVisiblePolytopes] at hP
  let parity : Fin K → (Fin d → ZMod 2) := fun k i ↦ (P k i : ZMod 2)
  have hlt : Fintype.card (Fin d → ZMod 2) < Fintype.card (Fin K) := by
    simpa [ZMod.card] using hK
  obtain ⟨k₁, k₂, hne, hpar⟩ := Fintype.exists_ne_map_eq_of_card_lt parity hlt
  have hvis := hP.2 k₁ k₂ hne
  have h2dvd : ∀ i : Fin d, (2 : ℤ) ∣ P k₁ i - P k₂ i := by
    intro i
    have hi : ((P k₁ i - P k₂ i : ℤ) : ZMod 2) = 0 := by
      have := congr_fun hpar i
      simp only [parity] at this
      rw [Int.cast_sub, sub_eq_zero]
      exact this
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hi
  exact (isVisible_iff_forall_dvd.mp hvis).2 2 le_rfl h2dvd

/-- The sine of the unoriented angle between the rays from the origin through
$\mathbf{v}, \mathbf{w} \in \mathbb{Z}^d$. -/
noncomputable def raySin {d : ℕ} (v w : Fin d → ℤ) : ℝ :=
  Real.sin (InnerProductGeometry.angle (toEuclidean v) (toEuclidean w))

theorem raySin_def {d : ℕ} (v w : Fin d → ℤ) :
    raySin v w = Real.sin (InnerProductGeometry.angle (toEuclidean v) (toEuclidean w)) := by rfl

theorem raySin_comm {d : ℕ} (v w : Fin d → ℤ) : raySin v w = raySin w v := by
  simp [raySin, InnerProductGeometry.angle_comm]

theorem raySin_nonneg {d : ℕ} (v w : Fin d → ℤ) : 0 ≤ raySin v w :=
  InnerProductGeometry.sin_angle_nonneg _ _

theorem raySin_le_one {d : ℕ} (v w : Fin d → ℤ) : raySin v w ≤ 1 :=
  Real.sin_le_one _

/-- Unit direction vector representing the ray $\vec{\mathbf{v}}$ from the origin through a
nonzero lattice point $\mathbf{v} \in \mathbb{Z}^d$. -/
noncomputable def unitDirection {d : ℕ} (v : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  (‖toEuclidean v‖)⁻¹ • toEuclidean v

theorem unitDirection_def {d : ℕ} (v : Fin d → ℤ) :
    unitDirection v = (‖toEuclidean v‖)⁻¹ • toEuclidean v := by rfl

theorem angle_unitDirection {d : ℕ} {v w : Fin d → ℤ} (hv : v ≠ 0) (hw : w ≠ 0) :
    InnerProductGeometry.angle (unitDirection v) (unitDirection w) =
      InnerProductGeometry.angle (toEuclidean v) (toEuclidean w) := by
  have hvpos : 0 < (‖toEuclidean v‖)⁻¹ :=
    inv_pos.mpr (norm_pos_iff.mpr (mt toEuclidean_eq_zero_iff.mp hv))
  have hwpos : 0 < (‖toEuclidean w‖)⁻¹ :=
    inv_pos.mpr (norm_pos_iff.mpr (mt toEuclidean_eq_zero_iff.mp hw))
  rw [unitDirection, unitDirection,
    InnerProductGeometry.angle_smul_left_of_pos _ _ hvpos,
    InnerProductGeometry.angle_smul_right_of_pos _ _ hwpos]

/-- The finite set $\Psi$ of pairs of distinct rays $(\vec{\mathbf{v}}, \vec{\mathbf{w}})$
(represented by their canonical unit direction vectors) arising from pairs
$(\mathbf{v}, \mathbf{w}) \in \Omega$ with $\mathbf{v}, \mathbf{w} \neq \mathbf{0}$. -/
noncomputable def visibleRayPairs (d N : ℕ) :
    Finset (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) := by
  classical
  exact ((visiblePairs d N).filter fun p ↦ p.1 ≠ 0 ∧ p.2 ≠ 0).image
    fun p ↦ (unitDirection p.1, unitDirection p.2)

@[simp]
theorem mem_visibleRayPairs {d N : ℕ}
    {r : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)} :
    r ∈ visibleRayPairs d N ↔
      ∃ v w : Fin d → ℤ, (v, w) ∈ visiblePairs d N ∧ v ≠ 0 ∧ w ≠ 0 ∧
        (unitDirection v, unitDirection w) = r := by
  classical
  simp [visibleRayPairs, and_assoc]

/-- The visual spectrum $\sigma(\mathscr{M}', \mathscr{M}'')$ of sines of angles between rays
from the origin to distinct points $\mathfrak{m}' \in \mathscr{M}'$ and
$\mathfrak{m}'' \in \mathscr{M}''$. -/
@[expose] def visualSpectrum {d : ℕ} (M₁ M₂ : Set (Fin d → ℤ)) : Set ℝ :=
  {s : ℝ | ∃ m₁ ∈ M₁, ∃ m₂ ∈ M₂, m₁ ≠ m₂ ∧ s = raySin m₁ m₂}

theorem visualSpectrum_def {d : ℕ} (M₁ M₂ : Set (Fin d → ℤ)) :
    visualSpectrum M₁ M₂ = {s : ℝ | ∃ m₁ ∈ M₁, ∃ m₂ ∈ M₂, m₁ ≠ m₂ ∧ s = raySin m₁ m₂} := by rfl

/-- The visual spectrum $\sigma(\mathscr{M}) := \sigma(\mathscr{M}, \mathscr{M})$ of a single
point set $\mathscr{M} \subseteq \mathbb{Z}^d$. -/
@[expose] def visualSpectrumSelf {d : ℕ} (M : Set (Fin d → ℤ)) : Set ℝ :=
  visualSpectrum M M

theorem visualSpectrumSelf_def {d : ℕ} (M : Set (Fin d → ℤ)) :
    visualSpectrumSelf M = visualSpectrum M M := by rfl

/-! ### Empirical moments on $\Omega$ -/

/-- The average squared Euclidean distance $A_{\mathrm{vis}}(d, N)$ between mutually visible pairs
in $\mathcal{W} = [0, N]^d \cap \mathbb{Z}^d$. -/
noncomputable def avgSqDist (d N : ℕ) : ℝ :=
  ((visiblePairs d N).card : ℝ)⁻¹ * ∑ p ∈ visiblePairs d N, eucDist p.1 p.2 ^ 2

theorem avgSqDist_def (d N : ℕ) :
    avgSqDist d N =
      ((visiblePairs d N).card : ℝ)⁻¹ * ∑ p ∈ visiblePairs d N, eucDist p.1 p.2 ^ 2 := by rfl

/-- The second moment about the mean $\mathfrak{M}_{2,\mathrm{vis}}(d, N)$ of the squared
Euclidean distance between mutually visible pairs in $\mathcal{W}$. -/
noncomputable def secondMomentVis (d N : ℕ) : ℝ :=
  ((visiblePairs d N).card : ℝ)⁻¹ *
    ∑ p ∈ visiblePairs d N, (eucDist p.1 p.2 ^ 2 - avgSqDist d N) ^ 2

theorem secondMomentVis_def (d N : ℕ) :
    secondMomentVis d N =
      ((visiblePairs d N).card : ℝ)⁻¹ *
        ∑ p ∈ visiblePairs d N, (eucDist p.1 p.2 ^ 2 - avgSqDist d N) ^ 2 := by rfl

/-! ### Limit sets of families of real subsets -/

/-- A family of real sets $S_i \subseteq \mathbb{R}$ has *limit set* $L \subseteq \mathbb{R}$
along a filter `l` if every element of $S_i$ eventually lies arbitrarily close to $L$ and every
point of $L$ is eventually approximated arbitrarily closely by elements of $S_i$ (equivalent to
Hausdorff convergence when $L$ is compact). -/
def IsLimitSet {ι : Type*} (l : Filter ι) (S : ι → Set ℝ) (L : Set ℝ) : Prop :=
  (∀ ε > 0, ∀ᶠ i in l, ∀ x ∈ S i, ∃ y ∈ L, |x - y| < ε) ∧
    (∀ y ∈ L, ∀ ε > 0, ∀ᶠ i in l, ∃ x ∈ S i, |x - y| < ε)

theorem isLimitSet_def {ι : Type*} (l : Filter ι) (S : ι → Set ℝ) (L : Set ℝ) :
    IsLimitSet l S L ↔
      (∀ ε > 0, ∀ᶠ i in l, ∀ x ∈ S i, ∃ y ∈ L, |x - y| < ε) ∧
        (∀ y ∈ L, ∀ ε > 0, ∀ᶠ i in l, ∃ x ∈ S i, |x - y| < ε) :=
  Iff.rfl

theorem isLimitSet_singleton_iff {ι : Type*} (l : Filter ι) (S : ι → Set ℝ) (a : ℝ) :
    IsLimitSet l S {a} ↔
      (∀ ε > 0, ∀ᶠ i in l, ∀ x ∈ S i, |x - a| < ε) ∧
        (∀ᶠ i in l, (S i).Nonempty) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun ε hε ↦ (h1 ε hε).mono fun i hi x hx ↦ ?_, ?_⟩
    · obtain ⟨y, rfl, hxy⟩ := hi x hx
      exact hxy
    · exact (h2 a rfl 1 one_pos).mono fun i ⟨x, hx, _⟩ ↦ ⟨x, hx⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun ε hε ↦ (h1 ε hε).mono fun i hi x hx ↦ ⟨a, rfl, hi x hx⟩, ?_⟩
    intro y hy ε hε
    rw [Set.mem_singleton_iff] at hy
    subst hy
    exact ((h1 ε hε).and h2).mono fun i ⟨hi, ⟨x, hx⟩⟩ ↦ ⟨x, hx, hi x hx⟩

/-! ### Distinguished polytopes $\mathscr{C}$, $\mathscr{G}$, and $\mathscr{B}$ -/

/-- The $k$-th vertex $\mathfrak{c}_k \in \{0, \dots, d\}^{d+1}$ of the circular polytope
$\mathscr{C}$ (row $k$ of the matrix $M_{\mathscr{C}}$). -/
def pointC (d : ℕ) (k : Fin (d + 1)) : Fin (d + 1) → ℤ :=
  fun j ↦ (((k.val + j.val) % (d + 1) : ℕ) : ℤ)

theorem pointC_def (d : ℕ) (k : Fin (d + 1)) (j : Fin (d + 1)) :
    pointC d k j = (((k.val + j.val) % (d + 1) : ℕ) : ℤ) := by rfl

/-- The polytope $\mathscr{C} = \{\mathfrak{c}_0, \dots, \mathfrak{c}_d\}$. -/
@[expose] def polytopeC (d : ℕ) : Finset (Fin (d + 1) → ℤ) :=
  Finset.univ.image (pointC d)

theorem polytopeC_def (d : ℕ) : polytopeC d = Finset.univ.image (pointC d) := by rfl

theorem pointC_mem_hypercubeLattice (d : ℕ) (k : Fin (d + 1)) :
    pointC d k ∈ hypercubeLattice (d + 1) d := by
  rw [mem_hypercubeLattice]
  intro j
  rw [pointC_def]
  have hlt : (k.val + j.val) % (d + 1) < d + 1 := Nat.mod_lt _ (Nat.succ_pos d)
  omega

/-- Canonical representative in $\{0, 1, \dots, p - 1\}$ of the modular inverse $n^{-1} \bmod p$,
with the convention that the inverse of $0 \bmod p$ is $0$. -/
def modInvRep (p n : ℕ) : ℕ :=
  ((n : ZMod p)⁻¹).val

theorem modInvRep_def (p n : ℕ) : modInvRep p n = ((n : ZMod p)⁻¹).val := by rfl

@[simp]
theorem modInvRep_zero (p : ℕ) : modInvRep p 0 = 0 := by
  simp [modInvRep, ZMod.inv_zero]

theorem modInvRep_lt {p : ℕ} [NeZero p] (n : ℕ) : modInvRep p n < p :=
  ZMod.val_lt _

/-- The $k$-th vertex $\mathfrak{g}_k \in \{0, \dots, p - 1\}^p$ of the modular-inverse polytope
$\mathscr{G}$ (row $k$ of the matrix $M_{\mathscr{G}}$). -/
def pointG (p : ℕ) (k : Fin p) : Fin p → ℤ :=
  fun j ↦ (modInvRep p (k.val + j.val) : ℤ)

theorem pointG_def (p : ℕ) (k j : Fin p) :
    pointG p k j = (modInvRep p (k.val + j.val) : ℤ) := by rfl

/-- The polytope $\mathscr{G} = \{\mathfrak{g}_0, \dots, \mathfrak{g}_{p-1}\}$. -/
@[expose] def polytopeG (p : ℕ) : Finset (Fin p → ℤ) :=
  Finset.univ.image (pointG p)

theorem polytopeG_def (p : ℕ) : polytopeG p = Finset.univ.image (pointG p) := by rfl

theorem pointG_mem_hypercubeLattice {p : ℕ} (hp : 1 ≤ p) (k : Fin p) :
    pointG p k ∈ hypercubeLattice p (p - 1) := by
  have : NeZero p := ⟨by omega⟩
  rw [mem_hypercubeLattice]
  intro j
  rw [pointG_def]
  have hlt : modInvRep p (k.val + j.val) < p := modInvRep_lt _
  omega

/-- The $h$-th vertex $\mathfrak{b}_h \in \{0, \dots, d\}^{d+1}$ of the diagonal-flanking
polytope $\mathscr{B}$: all entries equal $h$ except the $(h - 1)$-th and $(h + 1)$-th entries
(modulo $d + 1$), which equal $(h - 1) \bmod (d + 1)$ and $(h + 1) \bmod (d + 1)$, respectively. -/
@[expose] def pointB (d : ℕ) (h : Fin (d + 1)) : Fin (d + 1) → ℤ :=
  fun j ↦
    if j.val = (h.val + d) % (d + 1) then (((h.val + d) % (d + 1) : ℕ) : ℤ)
    else if j.val = (h.val + 1) % (d + 1) then (((h.val + 1) % (d + 1) : ℕ) : ℤ)
    else (h.val : ℤ)

theorem pointB_def (d : ℕ) (h j : Fin (d + 1)) :
    pointB d h j =
      if j.val = (h.val + d) % (d + 1) then (((h.val + d) % (d + 1) : ℕ) : ℤ)
      else if j.val = (h.val + 1) % (d + 1) then (((h.val + 1) % (d + 1) : ℕ) : ℤ)
      else (h.val : ℤ) := by rfl

/-- The polytope $\mathscr{B} = \{\mathfrak{b}_0, \dots, \mathfrak{b}_d\}$. -/
def polytopeB (d : ℕ) : Finset (Fin (d + 1) → ℤ) :=
  Finset.univ.image (pointB d)

theorem polytopeB_def (d : ℕ) : polytopeB d = Finset.univ.image (pointB d) := by rfl

theorem pointB_mem_hypercubeLattice (d : ℕ) (h : Fin (d + 1)) :
    pointB d h ∈ hypercubeLattice (d + 1) d := by
  rw [mem_hypercubeLattice]
  intro j
  rw [pointB_def]
  split_ifs
  · have hlt := Nat.mod_lt (h.val + d) (Nat.succ_pos d); omega
  · have hlt := Nat.mod_lt (h.val + 1) (Nat.succ_pos d); omega
  · have hlt := h.isLt; omega

/-- The normalized Euclidean distance $\mathfrak{d}_d(\mathbf{v}, \mathbf{w}) =
\mathfrak{d}(\mathbf{v}, \mathbf{w}) / d^{3/2}$ used in Section 2 for the polytopes
$\mathscr{C}$, $\mathscr{G}$ (with $d = p - 1$), and $\mathscr{B}$ in $\{0, \dots, d\}^{d+1}$. -/
noncomputable def polytopeNormDist (d : ℕ) (v w : Fin (d + 1) → ℤ) : ℝ :=
  eucDist v w / ((d : ℝ) * Real.sqrt d)

theorem polytopeNormDist_def (d : ℕ) (v w : Fin (d + 1) → ℤ) :
    polytopeNormDist d v w = eucDist v w / ((d : ℝ) * Real.sqrt d) := by rfl

theorem polytopeNormDist_nonneg (d : ℕ) (v w : Fin (d + 1) → ℤ) :
    0 ≤ polytopeNormDist d v w :=
  div_nonneg (eucDist_nonneg v w) (by positivity)

theorem polytopeNormDist_comm (d : ℕ) (v w : Fin (d + 1) → ℤ) :
    polytopeNormDist d v w = polytopeNormDist d w v := by
  simp [polytopeNormDist, eucDist_comm]

/-! ### Zeta values and self-visibility constants $\Lambda_{d,K}$ and $C_{\mathrm{FT}}$ -/

/-- The real Riemann zeta value $\zeta(d) = \mathrm{Re}(\zeta(d : \mathbb{C}))$ for
$d \in \mathbb{N}$. -/
noncomputable def realZeta (d : ℕ) : ℝ :=
  (riemannZeta (d : ℂ)).re

theorem realZeta_def (d : ℕ) : realZeta d = (riemannZeta (d : ℂ)).re := by rfl

/-- The limiting self-visibility constant
$\Lambda_{d, K} := \prod_{p \text{ prime}} \prod_{k = 1}^{K - 1} \left(1 - \frac{k}{p^d}\right)$
for $d$-dimensional $K$-polytopes. -/
noncomputable def selfVisibleConst (d K : ℕ) : ℝ :=
  ∏' p : Nat.Primes, ∏ k ∈ Finset.Ico 1 K, (1 - (k : ℝ) / ((p : ℕ) : ℝ) ^ d)

theorem selfVisibleConst_def (d K : ℕ) :
    selfVisibleConst d K =
      ∏' p : Nat.Primes, ∏ k ∈ Finset.Ico 1 K, (1 - (k : ℝ) / ((p : ℕ) : ℝ) ^ d) := by rfl

/-- The Feller–Tornier constant
$C_{\mathrm{FT}} := \frac{1}{2} \left(1 + \frac{1}{\zeta(2)} \prod_{p}
\left(1 - \frac{1}{p^2 - 1}\right)\right)$. -/
noncomputable def fellerTornierConst : ℝ :=
  (1 + (realZeta 2)⁻¹ * ∏' p : Nat.Primes, (1 - 1 / (((p : ℕ) : ℝ) ^ 2 - 1))) / 2

theorem fellerTornierConst_def :
    fellerTornierConst =
      (1 + (realZeta 2)⁻¹ * ∏' p : Nat.Primes, (1 - 1 / (((p : ℕ) : ℝ) ^ 2 - 1))) / 2 := by rfl

end Papers.arxiv_2204_03147

end
