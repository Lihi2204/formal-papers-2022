module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Herbert Edelsbrunner, Alexey Garber,
   Mohadese Ghafari, Teresa Heiss, Morteza Saghafian, Mathijs Wintraecken, "Brillouin Zones of
   Integer Lattices and Their Perturbations", arXiv:2204.01077,
   https://arxiv.org/abs/2204.01077, DOI: https://doi.org/10.1137/22m1489071. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_01077.PlaneArrangements
public import Papers.arxiv_2204_01077.WidthBounds

import Mathlib.Basic.Real.Basic

/-!
# Brillouin Chambers in Higher Dimensions via Inversion and $k$-Sets (`arXiv:2204.01077`, §5.2)

Formalization of $k$-near points, the $O(k)$ upper bound on $k$-near lattice points of $0$ in
$\mathbb{Z}^d$, and the $k$-set upper bound on the number of chambers in the $k$-th Brillouin
zone of $0 \in \mathbb{Z}^d$ via unit-sphere inversion.

## Main declarations

- `IsKNear`, `kNearPoints`, `isKNear_iff_mem_brillouinDom`, `isKNear_iff_ncard`,
  `kNearPoints_one_eq_empty`
- `norm_le_zoneMaxDist_of_mem_brillouinDom`, `zoneMaxDist_intLattice_lt_ballRadius_add`,
  `norm_lt_two_mul_zoneMaxDist_of_mem_kNearPoints`, `norm_lt_of_mem_kNearPoints`,
  `finite_kNearPoints`, `ncard_kNearPoints_lt`, `exists_ncard_kNearPoints_le_mul`, `near_points`
- `subset_kNearPoints_of_mem_openChamberOfCloserSet`, `finite_brillouinChambers_intLattice`,
  `chambers_for_integer_lattices`

## Source correspondence

- `Brillouin_20240318.tex`, Section 5.2 (lines 849 and 876–926):
  - : `finite_kNearPoints`, `ncard_kNearPoints_lt`,
    `exists_ncard_kNearPoints_le_mul`, `near_points`.
  - : `chambers_for_integer_lattices`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_01077

open scoped Asymptotics Finset RealInnerProductSpace

/-! ### Section 5.2: $k$-Near Points and Lemma `near_points` -/

section NearPoints

/-- A point `a ∈ A` is `k`-near to `a₀` relative to `A` if there exists an `a₀`-anchored ball
$B(x, \mathrm{dist}(x, a_0))$ whose open interior contains `a` and at most `k - 1` points of
`A \ {a₀}`. -/
def IsKNear {d : ℕ} (k : ℕ) (a₀ : EuclideanSpace ℝ (Fin d))
    (A : Set (EuclideanSpace ℝ (Fin d))) (a : EuclideanSpace ℝ (Fin d)) : Prop :=
  a ∈ A ∧ ∃ x : EuclideanSpace ℝ (Fin d), dist x a < dist x a₀ ∧
    ∀ S : Finset (EuclideanSpace ℝ (Fin d)),
      (S : Set (EuclideanSpace ℝ (Fin d))) ⊆ {b ∈ A \ {a₀} | dist x b < dist x a₀} →
      S.card ≤ k - 1

/-- Definitional unfolding of `IsKNear`. -/
lemma isKNear_def {d : ℕ} (k : ℕ) (a₀ : EuclideanSpace ℝ (Fin d))
    (A : Set (EuclideanSpace ℝ (Fin d))) (a : EuclideanSpace ℝ (Fin d)) :
    IsKNear k a₀ A a =
      (a ∈ A ∧ ∃ x : EuclideanSpace ℝ (Fin d), dist x a < dist x a₀ ∧
        ∀ S : Finset (EuclideanSpace ℝ (Fin d)),
          (S : Set (EuclideanSpace ℝ (Fin d))) ⊆ {b ∈ A \ {a₀} | dist x b < dist x a₀} →
          S.card ≤ k - 1) := by rfl

/-- Characterization of `IsKNear` via bounded finite subsets in an `a₀`-anchored open ball. -/
@[simp, grind =]
theorem isKNear_iff {d k : ℕ} {a₀ : EuclideanSpace ℝ (Fin d)}
    {A : Set (EuclideanSpace ℝ (Fin d))} {a : EuclideanSpace ℝ (Fin d)} :
    IsKNear k a₀ A a ↔
      a ∈ A ∧ ∃ x : EuclideanSpace ℝ (Fin d), dist x a < dist x a₀ ∧
        ∀ S : Finset (EuclideanSpace ℝ (Fin d)),
          (S : Set (EuclideanSpace ℝ (Fin d))) ⊆ {b ∈ A \ {a₀} | dist x b < dist x a₀} →
          S.card ≤ k - 1 := by rfl

/-- The set of all `k`-near points to `a₀` relative to `A`. -/
def kNearPoints {d : ℕ} (k : ℕ) (a₀ : EuclideanSpace ℝ (Fin d))
    (A : Set (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d)) :=
  {a | IsKNear k a₀ A a}

/-- Definitional unfolding of `kNearPoints`. -/
lemma kNearPoints_def {d : ℕ} (k : ℕ) (a₀ : EuclideanSpace ℝ (Fin d))
    (A : Set (EuclideanSpace ℝ (Fin d))) :
    kNearPoints k a₀ A = {a | IsKNear k a₀ A a} := by rfl

/-- Membership characterization for `kNearPoints`. -/
@[simp, grind =]
theorem mem_kNearPoints_iff {d k : ℕ} {a₀ : EuclideanSpace ℝ (Fin d)}
    {A : Set (EuclideanSpace ℝ (Fin d))} {a : EuclideanSpace ℝ (Fin d)} :
    a ∈ kNearPoints k a₀ A ↔
      a ∈ A ∧ ∃ x : EuclideanSpace ℝ (Fin d), dist x a < dist x a₀ ∧
        ∀ S : Finset (EuclideanSpace ℝ (Fin d)),
          (S : Set (EuclideanSpace ℝ (Fin d))) ⊆ {b ∈ A \ {a₀} | dist x b < dist x a₀} →
          S.card ≤ k - 1 := by rfl

/-- For `1 ≤ k`, a point `a ∈ A` is `k`-near to `a₀` iff there exists `x ∈ brillouinDom k a₀ A`
with `dist x a < dist x a₀`. -/
theorem isKNear_iff_mem_brillouinDom {d k : ℕ} (hk : 1 ≤ k) {a₀ : EuclideanSpace ℝ (Fin d)}
    {A : Set (EuclideanSpace ℝ (Fin d))} {a : EuclideanSpace ℝ (Fin d)} :
    IsKNear k a₀ A a ↔ a ∈ A ∧ ∃ x ∈ brillouinDom k a₀ A, dist x a < dist x a₀ := by
  rw [isKNear_iff]
  refine and_congr_right fun _ ↦ exists_congr fun x ↦ ?_
  rw [mem_brillouinDom_iff]
  constructor
  · rintro ⟨hx, hS⟩
    exact ⟨fun S hSA ↦ Nat.lt_of_le_pred hk (hS S hSA), hx⟩
  · rintro ⟨hS, hx⟩
    exact ⟨hx, fun S hSA ↦ Nat.le_pred_of_lt (hS S hSA)⟩

/-- For a locally finite point set `A`, `IsKNear k a₀ A a` holds iff some `a₀`-anchored open
ball `B(x, dist x a₀)` contains `a` and has `ncard` at most `k - 1` in `A`. -/
theorem isKNear_iff_ncard {d k : ℕ} {a₀ : EuclideanSpace ℝ (Fin d)}
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : IsLocallyFinitePointSet A)
    {a : EuclideanSpace ℝ (Fin d)} :
    IsKNear k a₀ A a ↔ a ∈ A ∧ ∃ x : EuclideanSpace ℝ (Fin d),
      dist x a < dist x a₀ ∧ ({b ∈ A | dist x b < dist x a₀}).ncard ≤ k - 1 := by
  rw [isKNear_iff]
  refine and_congr_right fun _ ↦ exists_congr fun x ↦ ?_
  have heq : {b ∈ A \ {a₀} | dist x b < dist x a₀} = {b ∈ A | dist x b < dist x a₀} := by
    ext b
    exact ⟨fun ⟨⟨hbA, _⟩, hlt⟩ ↦ ⟨hbA, hlt⟩,
      fun ⟨hbA, hlt⟩ ↦ ⟨⟨hbA, fun h ↦ hlt.ne (by rw [h])⟩, hlt⟩⟩
  have hfin : ({b ∈ A | dist x b < dist x a₀}).Finite :=
    (hA x (dist x a₀)).subset fun b ⟨hbA, hlt⟩ ↦
      ⟨hbA, Metric.mem_closedBall.2 (dist_comm x b ▸ hlt.le)⟩
  rw [heq]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h S hS ↦ ?_⟩
  · rw [Set.ncard_eq_toFinset_card _ hfin]
    exact h hfin.toFinset (by rw [hfin.coe_toFinset])
  · exact ((Set.ncard_coe_finset S).symm.trans_le (Set.ncard_le_ncard hS hfin)).trans h

/-- Any `k`-near point to `a₀` is distinct from `a₀`. -/
theorem ne_of_mem_kNearPoints {d k : ℕ} {a₀ : EuclideanSpace ℝ (Fin d)}
    {A : Set (EuclideanSpace ℝ (Fin d))} {a : EuclideanSpace ℝ (Fin d)}
    (ha : a ∈ kNearPoints k a₀ A) : a ≠ a₀ := by
  obtain ⟨_, x, hlt, _⟩ := mem_kNearPoints_iff.mp ha
  exact fun h ↦ hlt.ne (by rw [h])

/-- Every `k`-near point to `a₀` in `A` belongs to `A \ {a₀}`. -/
theorem kNearPoints_subset {d k : ℕ} (a₀ : EuclideanSpace ℝ (Fin d))
    (A : Set (EuclideanSpace ℝ (Fin d))) : kNearPoints k a₀ A ⊆ A \ {a₀} :=
  fun _ ha ↦ ⟨(mem_kNearPoints_iff.mp ha).1, ne_of_mem_kNearPoints ha⟩

/-- The center `a₀` is never `k`-near to itself. -/
theorem self_notMem_kNearPoints {d k : ℕ} (a₀ : EuclideanSpace ℝ (Fin d))
    (A : Set (EuclideanSpace ℝ (Fin d))) : a₀ ∉ kNearPoints k a₀ A :=
  fun h ↦ ne_of_mem_kNearPoints h rfl

private lemma kNearPoints_eq_empty_of_le_one {d k : ℕ} (hk : k ≤ 1)
    (a₀ : EuclideanSpace ℝ (Fin d)) (A : Set (EuclideanSpace ℝ (Fin d))) :
    kNearPoints k a₀ A = ∅ := by
  ext a
  simp only [Set.mem_empty_iff_false, iff_false]
  intro ha
  have ha0 : a ≠ a₀ := ne_of_mem_kNearPoints ha
  obtain ⟨haA, x, hlt, hS⟩ := mem_kNearPoints_iff.mp ha
  have h1 := hS {a} (by simp [haA, ha0, hlt])
  simp only [Finset.card_singleton] at h1
  omega

/-- No point is `1`-near to `a₀`, because any `a ∈ B(x, dist x a₀) ∩ A` forces at least one
point inside the open ball. -/
@[simp]
theorem kNearPoints_one_eq_empty {d : ℕ} (a₀ : EuclideanSpace ℝ (Fin d))
    (A : Set (EuclideanSpace ℝ (Fin d))) : kNearPoints 1 a₀ A = ∅ :=
  kNearPoints_eq_empty_of_le_one le_rfl a₀ A

/-- No point is `0`-near to `a₀`. -/
@[simp]
theorem kNearPoints_zero_eq_empty {d : ℕ} (a₀ : EuclideanSpace ℝ (Fin d))
    (A : Set (EuclideanSpace ℝ (Fin d))) : kNearPoints 0 a₀ A = ∅ :=
  kNearPoints_eq_empty_of_le_one (Nat.zero_le 1) a₀ A

/-- Every point in `brillouinDom k 0 (intLattice d)` (`1 ≤ d`, `1 ≤ k`) has norm at most
`zoneMaxDist k 0 (intLattice d)`. -/
theorem norm_le_zoneMaxDist_of_mem_brillouinDom {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ brillouinDom k 0 (intLattice d)) :
    ‖x‖ ≤ zoneMaxDist k 0 (intLattice d) := by
  rcases eq_or_ne x 0 with rfl | hx0
  · obtain ⟨y, _, hy⟩ := exists_norm_eq_zoneMaxDist hd hk (isBoundedPerturbation_intVec d)
    rw [range_intVec] at hy
    simp [← hy]
  · have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx0
    let u : EuclideanSpace ℝ (Fin d) := ‖x‖⁻¹ • x
    have hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.2 hxn.le), inv_mul_cancel₀ hxn.ne']
    have hu_norm : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu
    have hx_eq : x = ‖x‖ • u := by dsimp [u]; rw [smul_smul, mul_inv_cancel₀ hxn.ne', one_smul]
    have hle := (mem_brillouinDom_smul_iff isCoarselyDense_intLattice hk hu hxn.le).1
      (hx_eq ▸ hx)
    have hr_pos := domRayRadius_pos isLocallyFinitePointSet_intLattice isCoarselyDense_intLattice
      zero_mem_intLattice hk hu
    have hR := dist_le_zoneMaxDist hd hk (isBoundedPerturbation_intVec d)
      (mem_brillouinZone_at_domRayRadius hk (isBoundedPerturbation_intVec d) hu)
    rw [range_intVec, dist_zero_right, norm_smul, Real.norm_of_nonneg hr_pos.le, hu_norm,
      mul_one] at hR
    exact hle.trans hR

/-- Upper bound `R_k < (k / ν_d)^(1/d) + √d / 2` for all `1 ≤ d` and `1 ≤ k`. -/
theorem zoneMaxDist_intLattice_lt_ballRadius_add {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) :
    zoneMaxDist k 0 (intLattice d) <
      ((k : ℝ) / unitBallVolume d) ^ (1 / (d : ℝ)) + Real.sqrt d / 2 := by
  rcases eq_or_lt_of_le hd with rfl | hd2
  · rw [zoneMaxDist_intLattice_one hk, unitBallVolume_one, Nat.cast_one, div_one,
      Real.rpow_one, Real.sqrt_one]
    linarith
  · exact zoneMaxDist_lt_ballRadius_add hd2 hk

/-- Every `k`-near point to `0` in `ℤᵈ` (`1 ≤ d`, `1 ≤ k`) lies strictly inside the open ball
of radius `2 * zoneMaxDist k 0 (intLattice d)`. -/
theorem norm_lt_two_mul_zoneMaxDist_of_mem_kNearPoints {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    {a : EuclideanSpace ℝ (Fin d)} (ha : a ∈ kNearPoints k 0 (intLattice d)) :
    ‖a‖ < 2 * zoneMaxDist k 0 (intLattice d) := by
  rw [mem_kNearPoints_iff, ← isKNear_iff, isKNear_iff_mem_brillouinDom hk] at ha
  obtain ⟨_, x, hx_dom, hx_lt⟩ := ha
  have hx_le := norm_le_zoneMaxDist_of_mem_brillouinDom hd hk hx_dom
  have htri : dist a 0 ≤ dist a x + dist x 0 := dist_triangle a x 0
  rw [dist_zero_right, dist_comm a x] at htri
  rw [dist_zero_right] at hx_lt htri
  linarith

/-- Every `k`-near point to `0` in `ℤᵈ` (`1 ≤ d`, `1 ≤ k`) satisfies
`‖a‖ < 2 * ((k / ν_d)^(1/d) + √d / 2)`. -/
theorem norm_lt_of_mem_kNearPoints {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    {a : EuclideanSpace ℝ (Fin d)} (ha : a ∈ kNearPoints k 0 (intLattice d)) :
    ‖a‖ < 2 * (((k : ℝ) / unitBallVolume d) ^ (1 / (d : ℝ)) + Real.sqrt d / 2) :=
  (norm_lt_two_mul_zoneMaxDist_of_mem_kNearPoints hd hk ha).trans
    (mul_lt_mul_of_pos_left (zoneMaxDist_intLattice_lt_ballRadius_add hd hk) zero_lt_two)

/-- The set of `k`-near points to `0` in `ℤᵈ` is always finite. -/
theorem finite_kNearPoints {d k : ℕ} : (kNearPoints k 0 (intLattice d)).Finite := by
  by_cases hd : 1 ≤ d
  · by_cases hk : 1 ≤ k
    · refine (isLocallyFinitePointSet_intLattice 0
          (2 * zoneMaxDist k 0 (intLattice d))).subset fun a ha ↦
        ⟨(kNearPoints_subset 0 (intLattice d) ha).1, Metric.mem_closedBall.2 ?_⟩
      rw [dist_zero_right]
      exact (norm_lt_two_mul_zoneMaxDist_of_mem_kNearPoints hd hk ha).le
    · have hk0 : k = 0 := by omega
      subst hk0; rw [kNearPoints_zero_eq_empty]; exact Set.finite_empty
  · have hd0 : d = 0 := by omega
    subst hd0; exact Set.toFinite _

/-- Explicit volume upper bound for `kNearPoints k 0 (intLattice d)` (`1 ≤ d`, `1 ≤ k`):
`#(kNearPoints k 0 ℤᵈ) < ν_d * (2 * (k / ν_d)^(1/d) + (3/2) * √d)^d`. -/
theorem ncard_kNearPoints_lt {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) :
    ((kNearPoints k 0 (intLattice d)).ncard : ℝ) <
      unitBallVolume d *
        (2 * ((k : ℝ) / unitBallVolume d) ^ (1 / (d : ℝ)) + (3 / 2 : ℝ) * Real.sqrt d) ^ d := by
  let R : ℝ := 2 * zoneMaxDist k 0 (intLattice d)
  have hR_nonneg : 0 ≤ R := by
    obtain ⟨y, _, hy⟩ := exists_norm_eq_zoneMaxDist hd hk (isBoundedPerturbation_intVec d)
    rw [range_intVec] at hy; dsimp [R]; linarith [norm_nonneg y]
  have hsub_ball : kNearPoints k 0 (intLattice d) ⊆ intLattice d ∩ Metric.closedBall 0 R :=
    fun a ha ↦ ⟨(kNearPoints_subset 0 (intLattice d) ha).1, Metric.mem_closedBall.2 (by
      rw [dist_zero_right]; exact (norm_lt_two_mul_zoneMaxDist_of_mem_kNearPoints hd hk ha).le)⟩
  have hnc_le : ((kNearPoints k 0 (intLattice d)).ncard : ℝ) ≤
      ((intLattice d ∩ Metric.closedBall 0 R).ncard : ℝ) :=
    Nat.cast_le.2 (Set.ncard_le_ncard hsub_ball (isLocallyFinitePointSet_intLattice 0 R))
  have hvol_le := hnc_le.trans (card_intLattice_inter_closedBall_le hd 0 hR_nonneg)
  have hrad_lt : R + Real.sqrt d / 2 <
      2 * ((k : ℝ) / unitBallVolume d) ^ (1 / (d : ℝ)) + (3 / 2 : ℝ) * Real.sqrt d := by
    dsimp [R]; linarith [zoneMaxDist_intLattice_lt_ballRadius_add hd hk]
  exact hvol_le.trans_lt (mul_lt_mul_of_pos_left
    (pow_lt_pow_left₀ hrad_lt (by positivity) (by omega)) (unitBallVolume_pos d))

/-- Explicit linear upper bound on the number of `k`-near points of `0` in `ℤᵈ`: there exists
`C > 0` depending only on `d` such that `#(kNearPoints k 0 ℤᵈ) ≤ C * k` for all `k ≥ 1`. -/
theorem exists_ncard_kNearPoints_le_mul {d : ℕ} :
    ∃ C : ℕ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → (kNearPoints k 0 (intLattice d)).ncard ≤ C * k := by
  by_cases hd : 1 ≤ d
  · have hν : 0 < unitBallVolume d := unitBallVolume_pos d
    let α : ℝ := 2 / (unitBallVolume d) ^ (1 / (d : ℝ)) + (3 / 2 : ℝ) * Real.sqrt d
    have hα_pos : 0 < α := by positivity
    let M : ℝ := unitBallVolume d * α ^ d
    refine ⟨Nat.ceil M + 1, Nat.succ_pos _, fun k hk ↦ ?_⟩
    have hpow_ge_one : (1 : ℝ) ≤ (k : ℝ) ^ (1 / (d : ℝ)) :=
      Real.one_le_rpow (by exact_mod_cast hk) (by positivity)
    have hlin : 2 * ((k : ℝ) / unitBallVolume d) ^ (1 / (d : ℝ)) + (3 / 2 : ℝ) * Real.sqrt d ≤
        α * (k : ℝ) ^ (1 / (d : ℝ)) := by
      rw [Real.div_rpow (Nat.cast_nonneg k) hν.le _]
      calc 2 * ((k : ℝ) ^ (1 / (d : ℝ)) / (unitBallVolume d) ^ (1 / (d : ℝ))) +
            (3 / 2 : ℝ) * Real.sqrt d
          = (2 / (unitBallVolume d) ^ (1 / (d : ℝ))) * (k : ℝ) ^ (1 / (d : ℝ)) +
              (3 / 2 : ℝ) * Real.sqrt d * 1 := by ring
        _ ≤ (2 / (unitBallVolume d) ^ (1 / (d : ℝ))) * (k : ℝ) ^ (1 / (d : ℝ)) +
              (3 / 2 : ℝ) * Real.sqrt d * (k : ℝ) ^ (1 / (d : ℝ)) := by gcongr
        _ = α * (k : ℝ) ^ (1 / (d : ℝ)) := by dsimp [α]; ring
    have hrpow : ((k : ℝ) ^ (1 / (d : ℝ))) ^ d = (k : ℝ) := by
      rw [one_div, Real.rpow_inv_natCast_pow (Nat.cast_nonneg k) (by omega)]
    have hreal : ((kNearPoints k 0 (intLattice d)).ncard : ℝ) ≤
        ((Nat.ceil M + 1 : ℕ) : ℝ) * (k : ℝ) := by
      calc ((kNearPoints k 0 (intLattice d)).ncard : ℝ)
          ≤ unitBallVolume d * (2 * ((k : ℝ) / unitBallVolume d) ^ (1 / (d : ℝ)) +
              (3 / 2 : ℝ) * Real.sqrt d) ^ d := (ncard_kNearPoints_lt hd hk).le
        _ ≤ unitBallVolume d * (α * (k : ℝ) ^ (1 / (d : ℝ))) ^ d := by gcongr
        _ = M * (k : ℝ) := by rw [mul_pow, hrpow]; dsimp [M]; ring
        _ ≤ ((Nat.ceil M + 1 : ℕ) : ℝ) * (k : ℝ) := by
            gcongr; exact (Nat.le_ceil M).trans (by push_cast; linarith)
    exact_mod_cast hreal
  · have hd0 : d = 0 := by omega
    subst hd0
    refine ⟨1, one_pos, fun k _ ↦ ?_⟩
    have hemp : kNearPoints k 0 (intLattice 0) = ∅ := by
      ext a; simp only [Set.mem_empty_iff_false, iff_false]
      exact fun ha ↦ ne_of_mem_kNearPoints ha (Subsingleton.elim a 0)
    rw [hemp, Set.ncard_empty]; exact Nat.zero_le _

/-- **Lemma (#Near Points)**: for fixed dimension `d`, the number of
`k`-near points of `0 ∈ ℤᵈ` is `O(k)` as `k → ∞`. -/
theorem near_points {d : ℕ} :
    (fun k : ℕ ↦ ((kNearPoints k 0 (intLattice d)).ncard : ℝ)) =O[Filter.atTop]
      (fun k : ℕ ↦ (k : ℝ)) := by
  obtain ⟨C, _, hC⟩ := exists_ncard_kNearPoints_le_mul (d := d)
  rw [Asymptotics.isBigO_iff]
  refine ⟨(C : ℝ), (Filter.eventually_ge_atTop 1).mono fun k hk ↦ ?_⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast hC k hk

end NearPoints

/-! ### Section 5.2: Bounding Higher-Dimensional Chambers via Inversion and $k$-Sets -/

section ChambersHighDim

/-- Any closer set `S ⊆ A \ {a₀}` of size `k - 1` whose open chamber is nonempty consists
entirely of `k`-near points to `a₀`. -/
theorem subset_kNearPoints_of_mem_openChamberOfCloserSet {d k : ℕ}
    {a₀ : EuclideanSpace ℝ (Fin d)} {A : Set (EuclideanSpace ℝ (Fin d))}
    {S : Finset (EuclideanSpace ℝ (Fin d))}
    (hSA : (S : Set (EuclideanSpace ℝ (Fin d))) ⊆ A \ {a₀})
    (hScard : S.card = k - 1) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ openChamberOfCloserSet a₀ A (S : Set (EuclideanSpace ℝ (Fin d)))) :
    (S : Set (EuclideanSpace ℝ (Fin d))) ⊆ kNearPoints k a₀ A := by
  intro a haS; rw [mem_kNearPoints_iff]
  refine ⟨(hSA haS).1, x, hx.1 a haS, fun T hT ↦ ?_⟩
  have hTS : T ⊆ S := fun b hbT ↦ by
    by_contra hbS; exact (hT hbT).2.not_gt (hx.2 b ⟨(hT hbT).1, hbS⟩)
  exact (Finset.card_le_card hTS).trans hScard.le

/-- In dimension `1 ≤ d`, every nonempty open chamber contains a nonzero point. -/
theorem exists_ne_zero_mem_openChamberOfCloserSet {d : ℕ} (hd : 1 ≤ d)
    {a₀ : EuclideanSpace ℝ (Fin d)} {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : IsLocallyFinitePointSet A) {S : Finset (EuclideanSpace ℝ (Fin d))}
    (hne : (openChamberOfCloserSet a₀ A (S : Set (EuclideanSpace ℝ (Fin d)))).Nonempty) :
    ∃ x ∈ openChamberOfCloserSet a₀ A (S : Set (EuclideanSpace ℝ (Fin d))), x ≠ 0 := by
  obtain ⟨x₀, hx₀⟩ := hne
  by_cases hx0 : x₀ = 0
  · subst hx0
    have hopen := isOpen_openChamberOfCloserSet (a₀ := a₀) hA S.finite_toSet
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen 0 hx₀
    let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
    have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
    let x : EuclideanSpace ℝ (Fin d) := (δ / 2) • e₀
    have hx_norm : ‖x‖ = δ / 2 := by
      dsimp [x]; rw [norm_smul, Real.norm_of_nonneg (half_pos hδ).le, he₀_norm, mul_one]
    exact ⟨x, hball (Metric.mem_ball.2 (by rw [dist_zero_right, hx_norm]; linarith)),
      norm_ne_zero_iff.1 (by rw [hx_norm]; linarith)⟩
  · exact ⟨x₀, hx₀, hx0⟩

private lemma image_unitSphereInv_injective {d : ℕ} :
    Function.Injective (Finset.image (unitSphereInv (d := d))) := by
  intro S₁ S₂ h; ext a
  have ha : unitSphereInv a ∈ S₁.image unitSphereInv ↔
      unitSphereInv a ∈ S₂.image unitSphereInv := by rw [h]
  simpa [Finset.mem_image, unitSphereInv_injective.eq_iff] using ha

private noncomputable def chamberCloserFinsets (d k : ℕ) :
    Finset (Finset (EuclideanSpace ℝ (Fin d))) := by
  classical
  exact ((finite_kNearPoints (d := d) (k := k)).toFinset.powersetCard (k - 1)).filter fun S ↦
    (openChamberOfCloserSet 0 (intLattice d)
      (S : Set (EuclideanSpace ℝ (Fin d)))).Nonempty

private lemma mem_chamberCloserFinsets_iff {d k : ℕ} {S : Finset (EuclideanSpace ℝ (Fin d))} :
    S ∈ chamberCloserFinsets d k ↔
      S ⊆ (finite_kNearPoints (d := d) (k := k)).toFinset ∧
        S.card = k - 1 ∧
        (openChamberOfCloserSet 0 (intLattice d)
          (S : Set (EuclideanSpace ℝ (Fin d)))).Nonempty := by
  classical
  simp [chamberCloserFinsets, Finset.mem_filter, Finset.mem_powersetCard, and_assoc]

private lemma injOn_closure_openChamber_intLattice (d k : ℕ) :
    Set.InjOn
      (fun S : Finset (EuclideanSpace ℝ (Fin d)) ↦
        closure (openChamberOfCloserSet 0 (intLattice d) (S : Set (EuclideanSpace ℝ (Fin d)))))
      (chamberCloserFinsets d k : Set (Finset (EuclideanSpace ℝ (Fin d)))) := by
  intro S₁ hS₁ S₂ hS₂ heq
  obtain ⟨hS₁F, _, hne₁⟩ := mem_chamberCloserFinsets_iff.mp (Finset.mem_coe.mp hS₁)
  obtain ⟨hS₂F, _, hne₂⟩ := mem_chamberCloserFinsets_iff.mp (Finset.mem_coe.mp hS₂)
  have hint := congrArg interior heq
  rw [interior_closure_openChamberOfCloserSet isLocallyFinitePointSet_intLattice S₁.finite_toSet
      hne₁,
    interior_closure_openChamberOfCloserSet isLocallyFinitePointSet_intLattice S₂.finite_toSet
      hne₂] at hint
  obtain ⟨x, hx₁⟩ := hne₁
  have hx₂ : x ∈ openChamberOfCloserSet 0 (intLattice d) (S₂ : Set _) := hint ▸ hx₁
  have hsub1 : (S₁ : Set (EuclideanSpace ℝ (Fin d))) ⊆ intLattice d \ {0} := fun a ha ↦
    kNearPoints_subset 0 (intLattice d)
      ((finite_kNearPoints (d := d) (k := k)).mem_toFinset.1 (hS₁F ha))
  have hsub2 : (S₂ : Set (EuclideanSpace ℝ (Fin d))) ⊆ intLattice d \ {0} := fun a ha ↦
    kNearPoints_subset 0 (intLattice d)
      ((finite_kNearPoints (d := d) (k := k)).mem_toFinset.1 (hS₂F ha))
  ext a
  exact ⟨fun ha₁ ↦ by by_contra ha₂; exact (hx₁.1 a ha₁).not_gt (hx₂.2 a ⟨hsub1 ha₁, ha₂⟩),
    fun ha₂ ↦ by by_contra ha₁; exact (hx₂.1 a ha₂).not_gt (hx₁.2 a ⟨hsub2 ha₂, ha₁⟩)⟩

private theorem brillouinChambers_intLattice_eq_image (d k : ℕ) :
    brillouinChambers k 0 (intLattice d) =
      (fun S : Finset (EuclideanSpace ℝ (Fin d)) ↦
        closure (openChamberOfCloserSet 0 (intLattice d) (S : Set (EuclideanSpace ℝ (Fin d))))) ''
          (chamberCloserFinsets d k : Set (Finset (EuclideanSpace ℝ (Fin d)))) := by
  ext C
  simp only [mem_brillouinChambers_iff, isBrillouinChamber_iff, Set.mem_image, Finset.mem_coe,
    mem_chamberCloserFinsets_iff]
  constructor
  · rintro ⟨S, hSA, hScard, ⟨x, hx⟩, rfl⟩
    refine ⟨S, ⟨fun a ha ↦ (finite_kNearPoints (d := d) (k := k)).mem_toFinset.2
      (subset_kNearPoints_of_mem_openChamberOfCloserSet hSA hScard hx ha),
      hScard, ⟨x, hx⟩⟩, rfl⟩
  · rintro ⟨S, ⟨hSF, hScard, hne⟩, rfl⟩
    exact ⟨S, fun a ha ↦ kNearPoints_subset 0 (intLattice d)
      ((finite_kNearPoints (d := d) (k := k)).mem_toFinset.1 (hSF ha)), hScard, hne, rfl⟩

/-- For all `d, k : ℕ`, the `k`-th Brillouin zone of `0 ∈ ℤᵈ` has finitely many chambers. -/
theorem finite_brillouinChambers_intLattice (d k : ℕ) :
    (brillouinChambers k 0 (intLattice d)).Finite := by
  rw [brillouinChambers_intLattice_eq_image]
  exact (chamberCloserFinsets d k).finite_toSet.image _

/-- **Theorem (#Chambers for Integer Lattices)**:
for every dimension `d ≥ 1`, there exists a constant `C > 0` depending only on `d` such that for
every `k ≥ 1`, the number of chambers in the `k`-th Brillouin zone of `0 ∈ ℤᵈ` is at most
`maxKSets (k - 1) d (C * k)`. -/
theorem chambers_for_integer_lattices {d : ℕ} (hd : 1 ≤ d) :
    ∃ C : ℕ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k →
      (brillouinChambers k 0 (intLattice d)).ncard ≤ maxKSets (k - 1) d (C * k) := by
  classical
  obtain ⟨C, hC_pos, hC_le⟩ := exists_ncard_kNearPoints_le_mul (d := d)
  refine ⟨C, hC_pos, fun k hk ↦ ?_⟩
  let F : Finset (EuclideanSpace ℝ (Fin d)) := (finite_kNearPoints (d := d) (k := k)).toFinset
  have hF_card : F.card ≤ C * k := by
    rw [← Set.ncard_eq_toFinset_card _ (finite_kNearPoints (d := d) (k := k))]
    exact hC_le k hk
  have hF_sub : (F : Set (EuclideanSpace ℝ (Fin d))) ⊆ intLattice d \ {0} := fun a ha ↦
    kNearPoints_subset 0 (intLattice d)
      ((finite_kNearPoints (d := d) (k := k)).mem_toFinset.1 ha)
  have h0F : (0 : EuclideanSpace ℝ (Fin d)) ∉ F := fun h ↦ (hF_sub h).2 rfl
  let A : Finset (EuclideanSpace ℝ (Fin d)) := F.image unitSphereInv
  have hA_card : A.card ≤ C * k := by
    simpa [A, Finset.card_image_of_injective _ unitSphereInv_injective] using hF_card
  let ℱ : Finset (Finset (EuclideanSpace ℝ (Fin d))) :=
    (chamberCloserFinsets d k).image fun S ↦ S.image unitSphereInv
  have hℱ_card : ℱ.card = (chamberCloserFinsets d k).card :=
    Finset.card_image_of_injective _ image_unitSphereInv_injective
  have hℱ_spec : ∀ T ∈ ℱ, T ⊆ A ∧ T.card = k - 1 ∧
      ∃ (u : EuclideanSpace ℝ (Fin d)) (c : ℝ),
        u ≠ 0 ∧ 0 < c ∧ T = A.filter (fun z ↦ c < inner ℝ u z) := by
    intro T hT
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hT
    obtain ⟨hSF, hScard, hne⟩ := mem_chamberCloserFinsets_iff.mp hS
    obtain ⟨x, hx_ch, hx0⟩ :=
      exists_ne_zero_mem_openChamberOfCloserSet hd isLocallyFinitePointSet_intLattice hne
    have hfilter : F.filter (fun a ↦ dist x a < ‖x‖) = S := by
      ext a; simp only [Finset.mem_filter]
      refine ⟨fun ⟨haF, hlt⟩ ↦ ?_,
        fun haS ↦ ⟨hSF haS, by simpa [dist_zero_right] using hx_ch.1 a haS⟩⟩
      by_contra haS
      have hgt := hx_ch.2 a ⟨hF_sub haF, haS⟩
      rw [dist_zero_right] at hgt; linarith
    have hkset := isKSet_image_unitSphereInv_filter_dist_lt h0F hx0
    rw [hfilter, hScard] at hkset
    refine ⟨hkset.1, hkset.2.1, x, 1 / 2, hx0, by norm_num, ?_⟩
    rw [← hfilter]; ext z; simp only [A, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨a, ⟨haF, hlt⟩, rfl⟩
      have h2 := (dist_lt_norm_iff_one_lt_two_mul_inner_unitSphereInv
        (fun h ↦ h0F (h ▸ haF))).mp hlt
      exact ⟨⟨a, haF, rfl⟩, by linarith⟩
    · rintro ⟨⟨a, haF, rfl⟩, hgt⟩
      have h2 := (dist_lt_norm_iff_one_lt_two_mul_inner_unitSphereInv
        (fun h ↦ h0F (h ▸ haF))).mpr (by linarith)
      exact ⟨a, ⟨haF, h2⟩, rfl⟩
  obtain ⟨A', -, hA'card, hℱ_sub⟩ :=
    exists_superset_card_eq_subset_kSetFinset_of_pos hd hA_card ℱ hℱ_spec
  have hnc_ch :
      (brillouinChambers k 0 (intLattice d)).ncard = (chamberCloserFinsets d k).card := by
    rw [brillouinChambers_intLattice_eq_image,
      (injOn_closure_openChamber_intLattice d k).ncard_image, Set.ncard_coe_finset]
  rw [hnc_ch, ← hℱ_card]
  exact (Finset.card_le_card hℱ_sub).trans (card_kSetFinset_le_maxKSets hA'card)

end ChambersHighDim

end Papers.arxiv_2204_01077

end
