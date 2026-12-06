module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reza Aghazadeh Ayoubi, Umberto Spagnolini,
   "Performance of dense wireless networks in 5G and beyond using stochastic geometry",
   arXiv:2202.10363 (v1), https://arxiv.org/abs/2202.10363. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2202_10363.CampbellCharacteristic

/-!
# UcylA Cell-Grid Characteristic Function (`arXiv:2202.10363v1`, Section 3.1)

This module formalizes the cell-discretized UcylA characteristic-function derivations of Section
3.1 (`Content/CF.tex`, `subsec:UcylA`) for Reza Aghazadeh Ayoubi and Umberto Spagnolini,
*Performance of dense wireless networks in 5G and beyond using stochastic geometry*
(`arXiv:2202.10363v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2202_10363.sectorLower`, `Papers.arxiv_2202_10363.cellGridGain`:
  azimuth-ring polar grid partition and piecewise-constant directional gain on `ℂ`.
- `Papers.arxiv_2202_10363.pgUcylACell`, `Papers.arxiv_2202_10363.psiUcylACell`,
  `Papers.arxiv_2202_10363.cellGrid_polar_exponent_eq`,
  `Papers.arxiv_2202_10363.charFun_losInterference_cellGrid_eq_general`,
  `Papers.arxiv_2202_10363.charFun_losInterference_cellGrid_eq_psiUcylACell`: repaired
  cell-discretized UcylA characteristic function identities (`eq:CFUcylA`, `eq:PgUcylA`) for
  general positive fading distributions and constant fading `Measure.dirac βSq`.

## Source correspondence (`arXiv:2202.10363v1`)

- `Content/CF.tex`, `subsec:UcylA`: `eq:CFUcylA`, `eq:PgUcylA`.


## Formalization Notes

- Section 3.1 errata counterexamples (`G̃` vs `G̃²`, `-2π λ R_max²`, `|ω|` vs `ω`, `eq:PgUcylA`
  bisector/shifted-gain mismatch, and non-Dirac fading moment separation) are formalized in
  `Papers.arxiv_2202_10363.UcylAErrata`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability Real Set Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2202_10363

/-! ### Cell-discretized polar grid and repaired UcylA characteristic functions -/

/-- Sector endpoint `-π + 2π k / K` partitioning `(-π, π]` into `K` equal sectors. -/
def sectorLower (K : ℕ) (k : ℕ) : ℝ :=
  -Real.pi + 2 * Real.pi * (k : ℝ) / (K : ℝ)

theorem sectorLower_def (K k : ℕ) :
    sectorLower K k = -Real.pi + 2 * Real.pi * (k : ℝ) / (K : ℝ) := by
  rfl

theorem sectorLower_zero (K : ℕ) : sectorLower K 0 = -Real.pi := by
  simp [sectorLower_def]

theorem sectorLower_self {K : ℕ} (hK : 0 < K) : sectorLower K K = Real.pi := by
  rw [sectorLower_def]
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  field_simp [hK0]
  ring

theorem sectorLower_strictMono {K : ℕ} (hK : 0 < K) : StrictMono (sectorLower K) := by
  intro a b hab
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  simp only [sectorLower_def]
  gcongr

/-- Piecewise-constant cell-discretized array gain on `K` equal azimuth sectors in `(-π, π]` and
`M` radial rings `Ioc (ρ m) (ρ (m + 1))`. -/
def cellGridGain {K M : ℕ} (ρ : Fin (M + 1) → ℝ) (Gcell : Fin K → Fin M → ℝ) (z : ℂ) : ℝ :=
  ∑ k : Fin K, ∑ m : Fin M,
    if Complex.arg z ∈ Ioc (sectorLower K k) (sectorLower K (k + 1)) ∧
        ‖z‖ ∈ Ioc (ρ m.castSucc) (ρ m.succ)
    then Gcell k m else 0

theorem cellGridGain_def {K M : ℕ} (ρ : Fin (M + 1) → ℝ) (Gcell : Fin K → Fin M → ℝ) (z : ℂ) :
    cellGridGain ρ Gcell z =
      ∑ k : Fin K, ∑ m : Fin M,
        if Complex.arg z ∈ Ioc (sectorLower K k) (sectorLower K (k + 1)) ∧
            ‖z‖ ∈ Ioc (ρ m.castSucc) (ρ m.succ)
        then Gcell k m else 0 := by
  rfl

@[fun_prop]
theorem measurable_cellGridGain {K M : ℕ} (ρ : Fin (M + 1) → ℝ) (Gcell : Fin K → Fin M → ℝ) :
    Measurable (cellGridGain ρ Gcell) := by
  have heq : cellGridGain ρ Gcell =
      fun z ↦ ∑ k : Fin K, ∑ m : Fin M,
        if Complex.arg z ∈ Ioc (sectorLower K k) (sectorLower K (k + 1)) ∧
            ‖z‖ ∈ Ioc (ρ m.castSucc) (ρ m.succ)
        then Gcell k m else 0 := rfl
  rw [heq]
  refine Finset.measurable_sum _ fun k _ ↦ Finset.measurable_sum _ fun m _ ↦ ?_
  have hs : MeasurableSet {z : ℂ |
      Complex.arg z ∈ Ioc (sectorLower K k) (sectorLower K (k + 1)) ∧
        ‖z‖ ∈ Ioc (ρ m.castSucc) (ρ m.succ)} :=
    (measurableSet_Ioc.preimage Complex.measurable_arg).inter
      (measurableSet_Ioc.preimage continuous_norm.measurable)
  exact Measurable.ite hs measurable_const measurable_const

theorem abs_cellGridGain_le {K M : ℕ} (ρ : Fin (M + 1) → ℝ)
    (Gcell : Fin K → Fin M → ℝ) (z : ℂ) :
    |cellGridGain ρ Gcell z| ≤ ∑ k : Fin K, ∑ m : Fin M, |Gcell k m| := by
  rw [cellGridGain_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ ↦ ?_)
  split_ifs <;> simp [abs_nonneg]

private lemma cellGridGain_on_cell {K M : ℕ} {ρ : Fin (M + 1) → ℝ} (hρ : StrictMono ρ)
    (hK : 0 < K) (Gcell : Fin K → Fin M → ℝ) (k : Fin K) (m : Fin M) {r φ : ℝ}
    (hr_pos : 0 < r) (hr : r ∈ Ioc (ρ m.castSucc) (ρ m.succ))
    (hφ : φ ∈ Ioc (sectorLower K k) (sectorLower K (k + 1))) :
    cellGridGain ρ Gcell (circleMap 0 r φ) = Gcell k m := by
  have hφ_range : φ ∈ Ioc (-Real.pi) Real.pi := by
    have hs := sectorLower_strictMono hK
    refine ⟨(sectorLower_zero K ▸ hs.monotone (Nat.zero_le k)).trans_lt hφ.1,
      hφ.2.trans (sectorLower_self hK ▸ hs.monotone (Nat.succ_le_of_lt k.isLt))⟩
  have harg : Complex.arg (circleMap 0 r φ) = φ := by
    simpa [circleMap, Complex.exp_mul_I] using Complex.arg_mul_cos_add_sin_mul_I hr_pos hφ_range
  have hnorm : ‖circleMap 0 r φ‖ = r := by
    simp [norm_circleMap_zero, abs_of_pos hr_pos]
  rw [cellGridGain_def, harg, hnorm]
  rw [Finset.sum_eq_single k, Finset.sum_eq_single m]
  · simp [hr, hφ]
  · intro m' _ hm'
    rw [ite_eq_right]
    rintro ⟨_, hm'_mem⟩
    rcases lt_or_gt_of_ne hm' with hlt | hgt
    · have hle : ρ m'.succ ≤ ρ m.castSucc := hρ.monotone (Nat.succ_le_of_lt (Fin.lt_def.mp hlt))
      linarith [hm'_mem.2, hr.1]
    · have hle : ρ m.succ ≤ ρ m'.castSucc := hρ.monotone (Nat.succ_le_of_lt (Fin.lt_def.mp hgt))
      linarith [hr.2, hm'_mem.1]
  · simp
  · intro k' _ hk'
    refine Finset.sum_eq_zero fun m' _ ↦ ?_
    rw [ite_eq_right]
    rintro ⟨hk'_mem, _⟩
    have hs := sectorLower_strictMono hK
    rcases lt_or_gt_of_ne hk' with hlt | hgt
    · have hle : sectorLower K (k' + 1) ≤ sectorLower K k :=
        hs.monotone (Nat.succ_le_of_lt (Fin.lt_def.mp hlt))
      linarith [hk'_mem.2, hφ.1]
    · have hle : sectorLower K (k + 1) ≤ sectorLower K k' :=
        hs.monotone (Nat.succ_le_of_lt (Fin.lt_def.mp hgt))
      linarith [hφ.2, hk'_mem.1]
  · simp

/-- Repaired `P_G(ω)` (`CF.tex:48`, `eq:PgUcylA`) for the cell-discretized array gain `Gcell`
using `ω` (rather than `|ω|`) inside `P(-α, -i ω ξ)`. -/
def pgUcylACell {K M : ℕ} (α b h βSq : ℝ) (ρ : Fin (M + 1) → ℝ)
    (Gcell : Fin K → Fin M → ℝ) (ω : ℝ) : ℂ :=
  ((βSq ^ α / K : ℝ) : ℂ) *
    ∑ k : Fin K, ∑ m : Fin M,
      ((|Gcell k m| ^ (2 * α) : ℝ) : ℂ) *
        (regularizedLowerGamma (-α)
            (-Complex.I * (ω : ℂ) * (βSq : ℂ) * ((Gcell k m ^ 2 : ℝ) : ℂ) /
              (((h ^ 2 + ρ m.castSucc ^ 2) ^ b : ℝ) : ℂ)) -
          regularizedLowerGamma (-α)
            (-Complex.I * (ω : ℂ) * (βSq : ℂ) * ((Gcell k m ^ 2 : ℝ) : ℂ) /
              (((h ^ 2 + ρ m.succ ^ 2) ^ b : ℝ) : ℂ)))

theorem pgUcylACell_def {K M : ℕ} (α b h βSq : ℝ) (ρ : Fin (M + 1) → ℝ)
    (Gcell : Fin K → Fin M → ℝ) (ω : ℝ) :
    pgUcylACell α b h βSq ρ Gcell ω =
      ((βSq ^ α / K : ℝ) : ℂ) *
        ∑ k : Fin K, ∑ m : Fin M,
          ((|Gcell k m| ^ (2 * α) : ℝ) : ℂ) *
            (regularizedLowerGamma (-α)
                (-Complex.I * (ω : ℂ) * (βSq : ℂ) * ((Gcell k m ^ 2 : ℝ) : ℂ) /
                  (((h ^ 2 + ρ m.castSucc ^ 2) ^ b : ℝ) : ℂ)) -
              regularizedLowerGamma (-α)
                (-Complex.I * (ω : ℂ) * (βSq : ℂ) * ((Gcell k m ^ 2 : ℝ) : ℂ) /
                  (((h ^ 2 + ρ m.succ ^ 2) ^ b : ℝ) : ℂ))) := by
  rfl

/-- Repaired cell-discretized UcylA characteristic function (`CF.tex:44`, `eq:CFUcylA`) with
prefactor `exp(-π λ R_max²)` and `pgUcylACell` using `ω`. -/
def psiUcylACell {K M : ℕ} (lam α b h βSq : ℝ) (ρ : Fin (M + 1) → ℝ)
    (Gcell : Fin K → Fin M → ℝ) (ω : ℝ) : ℂ :=
  if ω = 0 then 1 else
    Complex.exp (-((Real.pi * lam * (ρ (Fin.last M)) ^ 2 : ℝ) : ℂ)) *
      Complex.exp
        (-((Real.pi * lam / cAlpha α * |ω| ^ α : ℝ) : ℂ) *
          (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ)) *
          pgUcylACell α b h βSq ρ Gcell ω)

theorem psiUcylACell_def {K M : ℕ} (lam α b h βSq : ℝ) (ρ : Fin (M + 1) → ℝ)
    (Gcell : Fin K → Fin M → ℝ) (ω : ℝ) :
    psiUcylACell lam α b h βSq ρ Gcell ω =
      if ω = 0 then 1 else
        Complex.exp (-((Real.pi * lam * (ρ (Fin.last M)) ^ 2 : ℝ) : ℂ)) *
          Complex.exp
            (-((Real.pi * lam / cAlpha α * |ω| ^ α : ℝ) : ℂ) *
              (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ)) *
              pgUcylACell α b h βSq ρ Gcell ω) := by
  rfl

private lemma intervalIntegrable_polar_cell {K M : ℕ} (ρ : Fin (M + 1) → ℝ)
    (Gcell : Fin K → Fin M → ℝ) (b h βSq ω r₀ r₁ φ₀ φ₁ : ℝ) :
    IntervalIntegrable (fun r : ℝ ↦ (r : ℂ) * ∫ φ in φ₀..φ₁,
      (Complex.exp (Complex.I * (ω : ℂ) *
        ((βSq * cellGridGain ρ Gcell (circleMap 0 r φ) ^ 2 / (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ)) -
        1))
      volume r₀ r₁ := by
  have hG_meas := measurable_cellGridGain ρ Gcell
  have hf_meas : Measurable fun p : ℝ × ℝ ↦
      Complex.exp (Complex.I * (ω : ℂ) *
        ((βSq * cellGridGain ρ Gcell (circleMap 0 p.1 p.2) ^ 2 / (p.1 ^ 2 + h ^ 2) ^ b : ℝ) :
          ℂ)) - 1 := by
    have hm_circ : Measurable fun p : ℝ × ℝ ↦ circleMap 0 p.1 p.2 := by
      simp only [circleMap]
      fun_prop
    exact (measurable_const.mul ((measurable_const.mul ((hG_meas.comp hm_circ).pow_const 2)).div
      (((measurable_fst.pow_const 2).add measurable_const).pow_const b)).complex_ofReal).cexp.sub
      measurable_const
  have hm_base : Measurable fun r : ℝ ↦ ∫ φ in Set.uIoc φ₀ φ₁,
      (Complex.exp (Complex.I * (ω : ℂ) *
        ((βSq * cellGridGain ρ Gcell (circleMap 0 r φ) ^ 2 / (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ)) -
        1) :=
    hf_meas.stronglyMeasurable.integral_prod_right.measurable
  have hm_int : Measurable fun r : ℝ ↦ (r : ℂ) * ∫ φ in φ₀..φ₁,
      (Complex.exp (Complex.I * (ω : ℂ) *
        ((βSq * cellGridGain ρ Gcell (circleMap 0 r φ) ^ 2 / (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ)) -
        1) := by
    refine Complex.continuous_ofReal.measurable.mul ?_
    by_cases hφ : φ₀ ≤ φ₁
    · have heq : (fun r : ℝ ↦ ∫ φ in φ₀..φ₁,
          (Complex.exp (Complex.I * (ω : ℂ) *
            ((βSq * cellGridGain ρ Gcell (circleMap 0 r φ) ^ 2 /
              (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ)) - 1)) =
          fun r : ℝ ↦ ∫ φ in Set.uIoc φ₀ φ₁,
            (Complex.exp (Complex.I * (ω : ℂ) *
              ((βSq * cellGridGain ρ Gcell (circleMap 0 r φ) ^ 2 /
                (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ)) - 1) := by
        ext r
        rw [intervalIntegral.integral_of_le hφ, Set.uIoc_of_le hφ]
      rw [heq]
      exact hm_base
    · have hle : φ₁ ≤ φ₀ := le_of_not_ge hφ
      have heq : (fun r : ℝ ↦ ∫ φ in φ₀..φ₁,
          (Complex.exp (Complex.I * (ω : ℂ) *
            ((βSq * cellGridGain ρ Gcell (circleMap 0 r φ) ^ 2 /
              (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ)) - 1)) =
          fun r : ℝ ↦ -(∫ φ in Set.uIoc φ₀ φ₁,
            (Complex.exp (Complex.I * (ω : ℂ) *
              ((βSq * cellGridGain ρ Gcell (circleMap 0 r φ) ^ 2 /
                (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ)) - 1)) := by
        ext r
        rw [intervalIntegral.integral_symm φ₁ φ₀, intervalIntegral.integral_of_le hle,
          Set.uIoc_comm, Set.uIoc_of_le hle]
      rw [heq]
      exact hm_base.neg
  refine IntervalIntegrable.mono_fun'
    ((continuous_abs.mul_const (2 * |φ₁ - φ₀|)).intervalIntegrable r₀ r₁)
    hm_int.aestronglyMeasurable ?_
  filter_upwards with r
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h_ang_bd : ‖∫ φ in φ₀..φ₁,
      (Complex.exp (Complex.I * (ω : ℂ) *
        ((βSq * cellGridGain ρ Gcell (circleMap 0 r φ) ^ 2 / (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ)) -
        1)‖ ≤ 2 * |φ₁ - φ₀| := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 2) fun φ _ ↦ ?_).trans_eq
      (by ring)
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one]
    have h1 : ‖Complex.exp (Complex.I * (ω : ℂ) *
        ((βSq * cellGridGain ρ Gcell (circleMap 0 r φ) ^ 2 / (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ))‖ =
        1 := by
      rw [show Complex.I * (ω : ℂ) *
            ((βSq * cellGridGain ρ Gcell (circleMap 0 r φ) ^ 2 /
              (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ) =
          ((ω * (βSq * cellGridGain ρ Gcell (circleMap 0 r φ) ^ 2 /
            (r ^ 2 + h ^ 2) ^ b) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    linarith
  exact mul_le_mul_of_nonneg_left h_ang_bd (abs_nonneg r)

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  have h_both : ∀ t : Finset ι, (∀ i ∈ t, IntervalIntegrable (f i) volume a b) →
      IntervalIntegrable (fun x ↦ ∑ i ∈ t, f i x) volume a b ∧
        ∫ x in a..b, ∑ i ∈ t, f i x = ∑ i ∈ t, ∫ x in a..b, f i x := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro _
      simp [intervalIntegral.integral_zero]
    | insert i t hi ih =>
      intro ht
      have hfi := ht i (Finset.mem_insert_self i t)
      obtain ⟨ht_int, ht_eq⟩ := ih fun j hj ↦ ht j (Finset.mem_insert_of_mem hj)
      have h_add_int : IntervalIntegrable (fun x ↦ f i x + ∑ j ∈ t, f j x) volume a b :=
        hfi.add ht_int
      have h_fun : (fun x ↦ ∑ j ∈ insert i t, f j x) = fun x ↦ f i x + ∑ j ∈ t, f j x := by
        ext x; exact Finset.sum_insert hi
      refine ⟨h_fun ▸ h_add_int, ?_⟩
      simp_rw [Finset.sum_insert hi]
      rw [intervalIntegral.integral_add hfi ht_int, ht_eq]
  exact (h_both s hf).2

private lemma sum_fin_telescoping {M : ℕ} (f : Fin (M + 1) → ℝ) :
    ∑ m : Fin M, (f m.succ - f m.castSucc) = f (Fin.last M) - f 0 := by
  let g : ℕ → ℝ := fun j ↦ if hj : j ≤ M then f ⟨j, Nat.lt_succ_of_le hj⟩ else 0
  have h_sub := Finset.sum_range_sub g M
  have h_cast : (fun m : Fin M ↦ f m.succ - f m.castSucc) =
      fun m : Fin M ↦ g ((m : ℕ) + 1) - g (m : ℕ) := by
    ext m
    simp only [g, m.isLt.le, ↓reduceDIte, Nat.succ_le_of_lt m.isLt]
    rfl
  rw [h_cast, Fin.sum_univ_eq_sum_range (fun j ↦ g (j + 1) - g j) M, h_sub]
  simp only [g, le_rfl, ↓reduceDIte, Nat.zero_le]
  rfl

private lemma polar_cell_annulus_eval {b h βSq ω g ρ₁ ρ₂ : ℝ} (hb : 1 < b) (hh : h ≠ 0)
    (hβ : 0 < βSq) (hω : ω ≠ 0) (hg : g ≠ 0) (hρ₁ : 0 ≤ ρ₁) (hρ : ρ₁ ≤ ρ₂) :
    (∫ r in ρ₁..ρ₂,
      (r : ℂ) * (Complex.exp (Complex.I * (ω : ℂ) *
        ((βSq * g ^ 2 / (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ)) - 1)) =
      -((1 / 2 * (ρ₂ ^ 2 - ρ₁ ^ 2) : ℝ) : ℂ) -
        ((1 / (2 * cAlpha b⁻¹) * |ω| ^ b⁻¹ * βSq ^ b⁻¹ * |g| ^ (2 * b⁻¹) : ℝ) : ℂ) *
          (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * b⁻¹ / 2) : ℂ)) *
          (regularizedLowerGamma (-b⁻¹)
              (-Complex.I * (ω : ℂ) * (βSq : ℂ) * ((g ^ 2 : ℝ) : ℂ) /
                (((h ^ 2 + ρ₁ ^ 2) ^ b : ℝ) : ℂ)) -
            regularizedLowerGamma (-b⁻¹)
              (-Complex.I * (ω : ℂ) * (βSq : ℂ) * ((g ^ 2 : ℝ) : ℂ) /
                (((h ^ 2 + ρ₂ ^ 2) ^ b : ℝ) : ℂ))) := by
  have hb0 : 0 < b := zero_lt_one.trans hb
  set α : ℝ := b⁻¹
  have hα0 : 0 < α := inv_pos.mpr hb0
  have hα1 : α < 1 := inv_lt_one_of_one_lt₀ hb
  let μ : ℝ := Real.sign ω * βSq * g ^ 2
  have hμ_ne : μ ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero ?_ hβ.ne') (pow_ne_zero 2 hg)
    rcases lt_or_gt_of_ne hω with h | h
    · simp [Real.sign_of_neg h]
    · simp [Real.sign_of_pos h]
  have h_rw_integrand : ∀ r : ℝ,
      (r : ℂ) * (Complex.exp (Complex.I * (ω : ℂ) *
        ((βSq * g ^ 2 / (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ)) - 1) =
      -((r : ℂ) * (1 - Complex.exp (((μ * (|ω| / (r ^ 2 + h ^ 2) ^ b) : ℝ) : ℂ) *
        Complex.I))) := by
    intro r
    have h_sign : Real.sign ω * |ω| = ω := by
      rcases lt_or_gt_of_ne hω with h | h
      · rw [Real.sign_of_neg h, abs_of_neg h]; ring
      · rw [Real.sign_of_pos h, abs_of_pos h]; ring
    have hid : ω * (βSq * g ^ 2 / (r ^ 2 + h ^ 2) ^ b) =
        μ * (|ω| / (r ^ 2 + h ^ 2) ^ b) := by
      dsimp only [μ]
      calc
        ω * (βSq * g ^ 2 / (r ^ 2 + h ^ 2) ^ b)
            = (Real.sign ω * |ω|) * (βSq * g ^ 2 / (r ^ 2 + h ^ 2) ^ b) := by
          rw [h_sign]
        _ = Real.sign ω * βSq * g ^ 2 * (|ω| / (r ^ 2 + h ^ 2) ^ b) := by ring
    have hexp_eq : Complex.I * (ω : ℂ) *
        ((βSq * g ^ 2 / (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ) =
        ((μ * (|ω| / (r ^ 2 + h ^ 2) ^ b) : ℝ) : ℂ) * Complex.I := by
      calc
        Complex.I * (ω : ℂ) * ((βSq * g ^ 2 / (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ)
            = ((ω * (βSq * g ^ 2 / (r ^ 2 + h ^ 2) ^ b) : ℝ) : ℂ) * Complex.I := by
              push_cast; ring
        _ = ((μ * (|ω| / (r ^ 2 + h ^ 2) ^ b) : ℝ) : ℂ) * Complex.I := by rw [hid]
    rw [hexp_eq]
    ring
  simp_rw [h_rw_integrand, intervalIntegral.integral_neg]
  rw [radial_substitution_annulus hb hω hρ₁ hρ (Or.inl hh)
    (fun t ↦ 1 - Complex.exp (((μ * t : ℝ) : ℂ) * Complex.I))]
  set τ₁ : ℝ := |ω| / (ρ₁ ^ 2 + h ^ 2) ^ b
  set τ₂ : ℝ := |ω| / (ρ₂ ^ 2 + h ^ 2) ^ b
  have hτ₁_pos : 0 < τ₁ := div_pos (abs_pos.mpr hω) (Real.rpow_pos_of_pos (by positivity) _)
  have hτ₂_pos : 0 < τ₂ := div_pos (abs_pos.mpr hω) (Real.rpow_pos_of_pos (by positivity) _)
  have hi₁ := intervalIntegrable_one_sub_exp_div_rpow hα1 μ hτ₁_pos.le
  have hi₂ := intervalIntegrable_one_sub_exp_div_rpow hα1 μ hτ₂_pos.le
  have h_split_t :
      (∫ t in τ₂..τ₁, (1 - Complex.exp (((μ * t : ℝ) : ℂ) * Complex.I)) /
        (t : ℂ) ^ (α + 1 : ℂ)) =
      (∫ t in (0 : ℝ)..τ₁, (1 - Complex.exp (((μ * t : ℝ) : ℂ) * Complex.I)) /
        (t : ℂ) ^ (α + 1 : ℂ)) -
      ∫ t in (0 : ℝ)..τ₂, (1 - Complex.exp (((μ * t : ℝ) : ℂ) * Complex.I)) /
        (t : ℂ) ^ (α + 1 : ℂ) := by
    symm
    exact intervalIntegral.integral_interval_sub_left hi₁ hi₂
  have h_re_split :
      -(( ((α / 2 * |ω| ^ α : ℝ) : ℂ) *
          ∫ t in τ₂..τ₁, (1 - Complex.exp (((μ * t : ℝ) : ℂ) * Complex.I)) /
            (t : ℂ) ^ (b⁻¹ + 1 : ℂ) )) =
      -(((α / 2 * |ω| ^ α : ℝ) : ℂ) *
        ((∫ t in (0 : ℝ)..τ₁, (1 - Complex.exp (((μ * t : ℝ) : ℂ) * Complex.I)) /
            (t : ℂ) ^ (α + 1 : ℂ)) -
          ∫ t in (0 : ℝ)..τ₂, (1 - Complex.exp (((μ * t : ℝ) : ℂ) * Complex.I)) /
            (t : ℂ) ^ (α + 1 : ℂ))) := by
    rw [← h_split_t]
  rw [h_re_split,
    integral_one_sub_exp_div_rpow_eq_regularizedLowerGamma hα0 hα1 hμ_ne hτ₁_pos,
    integral_one_sub_exp_div_rpow_eq_regularizedLowerGamma hα0 hα1 hμ_ne hτ₂_pos]
  have h_neg_γ := neg_I_mul_cpow_mul_gamma_neg hα0 hα1 hμ_ne
  have h_abs_μ : |μ| ^ α = βSq ^ α * |g| ^ (2 * α) := by
    dsimp only [μ]
    rw [abs_mul, abs_mul, abs_of_pos hβ, abs_sq]
    have hsign_abs : |Real.sign ω| = 1 := by
      rcases lt_or_gt_of_ne hω with h | h
      · simp [Real.sign_of_neg h]
      · simp [Real.sign_of_pos h]
    rw [hsign_abs, one_mul, Real.mul_rpow hβ.le (sq_nonneg _), ← sq_abs g,
      ← Real.rpow_natCast |g| 2, ← Real.rpow_mul (abs_nonneg _)]
    congr 2
  have h_sign_μ : Real.sign μ = Real.sign ω := by
    dsimp only [μ]
    have hpos : 0 < βSq * g ^ 2 := mul_pos hβ (sq_pos_of_ne_zero hg)
    rw [mul_assoc]
    rcases lt_or_gt_of_ne hω with h | h
    · rw [Real.sign_of_neg h, neg_one_mul, Real.sign_of_neg (neg_lt_zero.mpr hpos)]
    · rw [Real.sign_of_pos h, one_mul, Real.sign_of_pos hpos]
  have h_arg₁ : -Complex.I * (μ : ℂ) * (τ₁ : ℂ) =
      -Complex.I * (ω : ℂ) * (βSq : ℂ) * ((g ^ 2 : ℝ) : ℂ) /
        (((h ^ 2 + ρ₁ ^ 2) ^ b : ℝ) : ℂ) := by
    have h_sign : Real.sign ω * |ω| = ω := by
      rcases lt_or_gt_of_ne hω with h | h
      · rw [Real.sign_of_neg h, abs_of_neg h]; ring
      · rw [Real.sign_of_pos h, abs_of_pos h]; ring
    dsimp only [μ, τ₁]
    rw [add_comm (h ^ 2) (ρ₁ ^ 2)]
    calc
      -Complex.I * ((Real.sign ω * βSq * g ^ 2 : ℝ) : ℂ) *
          (((|ω| / (ρ₁ ^ 2 + h ^ 2) ^ b : ℝ) : ℂ))
          = -Complex.I * (((Real.sign ω * |ω| : ℝ) : ℂ)) * (βSq : ℂ) *
              ((g ^ 2 : ℝ) : ℂ) / (((ρ₁ ^ 2 + h ^ 2) ^ b : ℝ) : ℂ) := by
            push_cast; ring
      _ = -Complex.I * (ω : ℂ) * (βSq : ℂ) * ((g ^ 2 : ℝ) : ℂ) /
            (((ρ₁ ^ 2 + h ^ 2) ^ b : ℝ) : ℂ) := by rw [h_sign]
  have h_arg₂ : -Complex.I * (μ : ℂ) * (τ₂ : ℂ) =
      -Complex.I * (ω : ℂ) * (βSq : ℂ) * ((g ^ 2 : ℝ) : ℂ) /
        (((h ^ 2 + ρ₂ ^ 2) ^ b : ℝ) : ℂ) := by
    have h_sign : Real.sign ω * |ω| = ω := by
      rcases lt_or_gt_of_ne hω with h | h
      · rw [Real.sign_of_neg h, abs_of_neg h]; ring
      · rw [Real.sign_of_pos h, abs_of_pos h]; ring
    dsimp only [μ, τ₂]
    rw [add_comm (h ^ 2) (ρ₂ ^ 2)]
    calc
      -Complex.I * ((Real.sign ω * βSq * g ^ 2 : ℝ) : ℂ) *
          (((|ω| / (ρ₂ ^ 2 + h ^ 2) ^ b : ℝ) : ℂ))
          = -Complex.I * (((Real.sign ω * |ω| : ℝ) : ℂ)) * (βSq : ℂ) *
              ((g ^ 2 : ℝ) : ℂ) / (((ρ₂ ^ 2 + h ^ 2) ^ b : ℝ) : ℂ) := by
            push_cast; ring
      _ = -Complex.I * (ω : ℂ) * (βSq : ℂ) * ((g ^ 2 : ℝ) : ℂ) /
            (((ρ₂ ^ 2 + h ^ 2) ^ b : ℝ) : ℂ) := by rw [h_sign]
  have h_τ₁_pow : (α / 2 * |ω| ^ α) * (1 / (α * τ₁ ^ α)) = (ρ₁ ^ 2 + h ^ 2) / 2 := by
    dsimp only [τ₁]
    rw [Real.div_rpow (abs_nonneg ω) (Real.rpow_nonneg (by positivity) _),
      ← Real.rpow_mul (by positivity : 0 ≤ ρ₁ ^ 2 + h ^ 2),
      show b * α = 1 by dsimp [α]; exact mul_inv_cancel₀ hb0.ne', Real.rpow_one]
    have hω_ne : |ω| ^ α ≠ 0 := (Real.rpow_pos_of_pos (abs_pos.mpr hω) α).ne'
    field_simp [hα0.ne', hω_ne]
  have h_τ₂_pow : (α / 2 * |ω| ^ α) * (1 / (α * τ₂ ^ α)) = (ρ₂ ^ 2 + h ^ 2) / 2 := by
    dsimp only [τ₂]
    rw [Real.div_rpow (abs_nonneg ω) (Real.rpow_nonneg (by positivity) _),
      ← Real.rpow_mul (by positivity : 0 ≤ ρ₂ ^ 2 + h ^ 2),
      show b * α = 1 by dsimp [α]; exact mul_inv_cancel₀ hb0.ne', Real.rpow_one]
    have hω_ne : |ω| ^ α ≠ 0 := (Real.rpow_pos_of_pos (abs_pos.mpr hω) α).ne'
    field_simp [hα0.ne', hω_ne]
  have h_τ₁_C : ((α / 2 * |ω| ^ α : ℝ) : ℂ) * (1 / ((α : ℂ) * (τ₁ : ℂ) ^ (α : ℂ))) =
      (((ρ₁ ^ 2 + h ^ 2) / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_cpow hτ₁_pos.le]
    exact_mod_cast h_τ₁_pow
  have h_τ₂_C : ((α / 2 * |ω| ^ α : ℝ) : ℂ) * (1 / ((α : ℂ) * (τ₂ : ℂ) ^ (α : ℂ))) =
      (((ρ₂ ^ 2 + h ^ 2) / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_cpow hτ₂_pos.le]
    exact_mod_cast h_τ₂_pow
  have h_diff_P :
      (-((-Complex.I * (μ : ℂ)) ^ (α : ℂ) * Complex.Gamma (-(α : ℂ)) *
          regularizedLowerGamma (-(α : ℂ)) (-Complex.I * (μ : ℂ) * (τ₁ : ℂ))) -
        1 / ((α : ℂ) * (τ₁ : ℂ) ^ (α : ℂ))) -
      (-((-Complex.I * (μ : ℂ)) ^ (α : ℂ) * Complex.Gamma (-(α : ℂ)) *
          regularizedLowerGamma (-(α : ℂ)) (-Complex.I * (μ : ℂ) * (τ₂ : ℂ))) -
        1 / ((α : ℂ) * (τ₂ : ℂ) ^ (α : ℂ))) =
      (-((-Complex.I * (μ : ℂ)) ^ (α : ℂ) * Complex.Gamma (-(α : ℂ)))) *
        (regularizedLowerGamma (-(α : ℂ)) (-Complex.I * (μ : ℂ) * (τ₁ : ℂ)) -
          regularizedLowerGamma (-(α : ℂ)) (-Complex.I * (μ : ℂ) * (τ₂ : ℂ))) +
        (1 / ((α : ℂ) * (τ₂ : ℂ) ^ (α : ℂ)) - 1 / ((α : ℂ) * (τ₁ : ℂ) ^ (α : ℂ))) := by
    ring
  rw [h_diff_P, mul_add, neg_add, h_neg_γ, h_abs_μ, h_sign_μ, h_arg₁, h_arg₂,
    mul_sub ((α / 2 * |ω| ^ α : ℝ) : ℂ), h_τ₁_C, h_τ₂_C]
  have h_pref :
      ((α / 2 * |ω| ^ α : ℝ) : ℂ) *
        (((βSq ^ α * |g| ^ (2 * α) / (α * cAlpha α) : ℝ) : ℂ) *
          (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ))) =
      ((1 / (2 * cAlpha α) * |ω| ^ α * βSq ^ α * |g| ^ (2 * α) : ℝ) : ℂ) *
        (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ)) := by
    rw [← mul_assoc, ← Complex.ofReal_mul]
    congr 2
    field_simp [hα0.ne']
  have h_tail :
      -(((ρ₂ ^ 2 + h ^ 2) / 2 : ℝ) : ℂ) + (((ρ₁ ^ 2 + h ^ 2) / 2 : ℝ) : ℂ) =
        -((1 / 2 * (ρ₂ ^ 2 - ρ₁ ^ 2) : ℝ) : ℂ) := by
    push_cast
    ring
  have h_neg_c : -(α : ℂ) = -b⁻¹ := by simp only [α, Complex.ofReal_inv]
  calc
    -(((α / 2 * |ω| ^ α : ℝ) : ℂ) *
        ((((βSq ^ α * |g| ^ (2 * α) / (α * cAlpha α) : ℝ) : ℂ) *
            (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ))) *
          (regularizedLowerGamma (-↑α)
              (-Complex.I * ↑ω * ↑βSq * ↑(g ^ 2) / ↑((h ^ 2 + ρ₁ ^ 2) ^ b)) -
            regularizedLowerGamma (-↑α)
              (-Complex.I * ↑ω * ↑βSq * ↑(g ^ 2) / ↑((h ^ 2 + ρ₂ ^ 2) ^ b))))) +
      -((((ρ₂ ^ 2 + h ^ 2) / 2 : ℝ) : ℂ) - (((ρ₁ ^ 2 + h ^ 2) / 2 : ℝ) : ℂ))
        = -((1 / (2 * cAlpha α) * |ω| ^ α * βSq ^ α * |g| ^ (2 * α) : ℝ) : ℂ) *
              (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ)) *
              (regularizedLowerGamma (-↑α)
                  (-Complex.I * ↑ω * ↑βSq * ↑(g ^ 2) / ↑((h ^ 2 + ρ₁ ^ 2) ^ b)) -
                regularizedLowerGamma (-↑α)
                  (-Complex.I * ↑ω * ↑βSq * ↑(g ^ 2) / ↑((h ^ 2 + ρ₂ ^ 2) ^ b))) +
            (-(((ρ₂ ^ 2 + h ^ 2) / 2 : ℝ) : ℂ) + (((ρ₁ ^ 2 + h ^ 2) / 2 : ℝ) : ℂ)) := by
        rw [← mul_assoc, h_pref]
        ring
    _ = -((1 / 2 * (ρ₂ ^ 2 - ρ₁ ^ 2) : ℝ) : ℂ) -
          ((1 / (2 * cAlpha α) * |ω| ^ α * βSq ^ α * |g| ^ (2 * α) : ℝ) : ℂ) *
            (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ)) *
            (regularizedLowerGamma (-↑α)
                (-Complex.I * ↑ω * ↑βSq * ↑(g ^ 2) / ↑((h ^ 2 + ρ₁ ^ 2) ^ b)) -
              regularizedLowerGamma (-↑α)
                (-Complex.I * ↑ω * ↑βSq * ↑(g ^ 2) / ↑((h ^ 2 + ρ₂ ^ 2) ^ b))) := by
        rw [h_tail]
        ring
    _ = _ := by
        simp only [α, Complex.ofReal_inv]

private lemma cellGrid_polar_integral_eq_of_pos {K M : ℕ} (hK : 0 < K)
    {b h u : ℝ} (hb : 1 < b) (hh : h ≠ 0) (hu : 0 < u)
    {ρ : Fin (M + 1) → ℝ} (hρ0 : ρ 0 = 0) (hρ : StrictMono ρ)
    (Gcell : Fin K → Fin M → ℝ) {ω : ℝ} (hω : ω ≠ 0) :
    (∫ r in (0 : ℝ)..(ρ (Fin.last M)),
        (r : ℂ) * ∫ φ in (-Real.pi)..Real.pi,
          (Complex.exp (Complex.I * (ω : ℂ) *
            ((u * cellGridGain ρ Gcell (circleMap 0 r φ) ^ 2 /
              (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ)) - 1)) =
      ((2 * Real.pi / K : ℝ) : ℂ) * ∑ k : Fin K, ∑ m : Fin M,
        (if Gcell k m = 0 then (0 : ℂ) else
          -((1 / 2 * (ρ m.succ ^ 2 - ρ m.castSucc ^ 2) : ℝ) : ℂ) -
            ((1 / (2 * cAlpha b⁻¹) * |ω| ^ b⁻¹ * u ^ b⁻¹ * |Gcell k m| ^ (2 * b⁻¹) : ℝ) : ℂ) *
              (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * b⁻¹ / 2) : ℂ)) *
              (regularizedLowerGamma (-(b⁻¹ : ℂ))
                  (-Complex.I * (ω : ℂ) * (u : ℂ) * ((Gcell k m ^ 2 : ℝ) : ℂ) /
                    (((h ^ 2 + ρ m.castSucc ^ 2) ^ b : ℝ) : ℂ)) -
                regularizedLowerGamma (-(b⁻¹ : ℂ))
                  (-Complex.I * (ω : ℂ) * (u : ℂ) * ((Gcell k m ^ 2 : ℝ) : ℂ) /
                    (((h ^ 2 + ρ m.succ ^ 2) ^ b : ℝ) : ℂ)))) := by
  have hG_meas : Measurable (cellGridGain ρ Gcell) := measurable_cellGridGain ρ Gcell
  let rf : ℝ → ℂ := fun r ↦ (r : ℂ) * ∫ φ in (-Real.pi)..Real.pi,
    (Complex.exp (Complex.I * (ω : ℂ) *
      ((u * cellGridGain ρ Gcell (circleMap 0 r φ) ^ 2 /
        (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ)) - 1)
  have h_rad_split :
      (∫ r in (0 : ℝ)..(ρ (Fin.last M)), rf r) =
      ∑ m : Fin M, ∫ r in (ρ m.castSucc)..(ρ m.succ), rf r := by
    let g_r : ℕ → ℝ := fun m ↦ if hm : m ≤ M then ρ ⟨m, Nat.lt_succ_of_le hm⟩ else 0
    have h_sum_rng := intervalIntegral.sum_integral_adjacent_intervals (a := g_r) (n := M)
      (f := rf) (fun m _ ↦ intervalIntegrable_polar_cell ρ Gcell b h u ω _ _ _ _)
    have h_cast :
        (fun m : Fin M ↦ ∫ r in (ρ m.castSucc)..(ρ m.succ), rf r) =
        fun m : Fin M ↦ ∫ r in (g_r (m : ℕ))..(g_r ((m : ℕ) + 1)), rf r := by
      ext m
      simp only [g_r, m.isLt.le, ↓reduceDIte, Nat.succ_le_of_lt m.isLt]
      rfl
    rw [h_cast, Fin.sum_univ_eq_sum_range (fun j ↦ ∫ r in (g_r j)..(g_r (j + 1)), rf r) M,
      h_sum_rng]
    simp only [g_r, Nat.zero_le, le_rfl, ↓reduceDIte]
    rw [show ρ ⟨0, Nat.zero_lt_succ M⟩ = 0 from hρ0,
      show ρ ⟨M, Nat.lt_succ_self M⟩ = ρ (Fin.last M) from rfl]
  have h_ring_eval : ∀ m : Fin M,
      (∫ r in (ρ m.castSucc)..(ρ m.succ), rf r) =
        ((2 * Real.pi / K : ℝ) : ℂ) * ∑ k : Fin K,
          (if Gcell k m = 0 then (0 : ℂ) else
            -((1 / 2 * (ρ m.succ ^ 2 - ρ m.castSucc ^ 2) : ℝ) : ℂ) -
              ((1 / (2 * cAlpha b⁻¹) * |ω| ^ b⁻¹ * u ^ b⁻¹ * |Gcell k m| ^ (2 * b⁻¹) : ℝ) : ℂ) *
                (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * b⁻¹ / 2) : ℂ)) *
                (regularizedLowerGamma (-(b⁻¹ : ℂ))
                    (-Complex.I * (ω : ℂ) * (u : ℂ) * ((Gcell k m ^ 2 : ℝ) : ℂ) /
                      (((h ^ 2 + ρ m.castSucc ^ 2) ^ b : ℝ) : ℂ)) -
                  regularizedLowerGamma (-(b⁻¹ : ℂ))
                    (-Complex.I * (ω : ℂ) * (u : ℂ) * ((Gcell k m ^ 2 : ℝ) : ℂ) /
                      (((h ^ 2 + ρ m.succ ^ 2) ^ b : ℝ) : ℂ)))) := by
    intro m
    have hm_le : ρ m.castSucc ≤ ρ m.succ := (hρ Fin.castSucc_lt_succ).le
    have hm0 : 0 ≤ ρ m.castSucc := hρ0 ▸ hρ.monotone (Fin.zero_le _)
    have h_cell_r : EqOn rf
        (fun r : ℝ ↦ ((2 * Real.pi / K : ℝ) : ℂ) * ∑ k : Fin K,
          (r : ℂ) * (Complex.exp (Complex.I * (ω : ℂ) *
            ((u * Gcell k m ^ 2 / (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ)) - 1))
        (Ioc (ρ m.castSucc) (ρ m.succ)) := by
      intro r hr
      dsimp only [rf]
      have hr_pos : 0 < r := hm0.trans_lt hr.1
      have h_ang_int : ∀ k : ℕ, k < K →
          IntervalIntegrable (fun φ : ℝ ↦ Complex.exp (Complex.I * (ω : ℂ) *
            ((u * cellGridGain ρ Gcell (circleMap 0 r φ) ^ 2 /
              (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ)) - 1)
            volume (sectorLower K k) (sectorLower K (k + 1)) := by
        intro k _
        refine IntervalIntegrable.mono_fun' (intervalIntegrable_const (c := (2 : ℝ)))
          (Measurable.aestronglyMeasurable ?_) (ae_of_all _ fun φ ↦ ?_)
        · exact (measurable_const.mul ((measurable_const.mul ((hG_meas.comp
            (measurable_circleMap 0 r)).pow_const 2)).div
            measurable_const).complex_ofReal).cexp.sub measurable_const
        · refine (norm_sub_le _ _).trans ?_
          rw [norm_one]
          have h1 : ‖Complex.exp (Complex.I * (ω : ℂ) *
              ((u * cellGridGain ρ Gcell (circleMap 0 r φ) ^ 2 /
                (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ))‖ = 1 := by
            rw [show Complex.I * (ω : ℂ) *
                  ((u * cellGridGain ρ Gcell (circleMap 0 r φ) ^ 2 /
                    (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ) =
                ((ω * (u * cellGridGain ρ Gcell (circleMap 0 r φ) ^ 2 /
                  (r ^ 2 + h ^ 2) ^ b) : ℝ) : ℂ) * Complex.I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I]
          linarith
      have h_ang_sum :
          (∫ φ in (-Real.pi)..Real.pi,
            (Complex.exp (Complex.I * (ω : ℂ) *
              ((u * cellGridGain ρ Gcell (circleMap 0 r φ) ^ 2 /
                (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ)) - 1)) =
          ∑ k : Fin K, ∫ φ in (sectorLower K k)..(sectorLower K (k + 1)),
            (Complex.exp (Complex.I * (ω : ℂ) *
              ((u * Gcell k m ^ 2 / (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ)) - 1) := by
        rw [← sectorLower_zero K, ← sectorLower_self hK,
          ← intervalIntegral.sum_integral_adjacent_intervals h_ang_int,
          ← Fin.sum_univ_eq_sum_range _ K]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have h_sl : sectorLower K k ≤ sectorLower K (k + 1) :=
          (sectorLower_strictMono hK (Nat.lt_succ_self k)).le
        refine intervalIntegral.integral_congr_ae (ae_of_all _ fun φ hφ ↦ ?_)
        rw [uIoc_of_le h_sl] at hφ
        rw [cellGridGain_on_cell hρ hK Gcell k m hr_pos hr hφ]
      rw [h_ang_sum]
      have h_len : ∀ k : Fin K,
          (∫ _ in (sectorLower K k)..(sectorLower K (k + 1)),
            (Complex.exp (Complex.I * (ω : ℂ) *
              ((u * Gcell k m ^ 2 / (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ)) - 1)) =
          ((2 * Real.pi / K : ℝ) : ℂ) *
            (Complex.exp (Complex.I * (ω : ℂ) *
              ((u * Gcell k m ^ 2 / (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ)) - 1) := fun k ↦ by
        rw [intervalIntegral.integral_const, Complex.real_smul]
        congr 1
        rw [sectorLower_def, sectorLower_def]
        push_cast
        ring
      simp_rw [h_len, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    have h_ring_congr :
        (∫ r in (ρ m.castSucc)..(ρ m.succ), rf r) =
        ((2 * Real.pi / K : ℝ) : ℂ) * ∑ k : Fin K,
          ∫ r in (ρ m.castSucc)..(ρ m.succ),
            (r : ℂ) * (Complex.exp (Complex.I * (ω : ℂ) *
              ((u * Gcell k m ^ 2 / (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ)) - 1) := by
      have h_ae_r :
          (∫ r in (ρ m.castSucc)..(ρ m.succ), rf r) =
          ∫ r in (ρ m.castSucc)..(ρ m.succ),
            ((2 * Real.pi / K : ℝ) : ℂ) * ∑ k : Fin K,
              (r : ℂ) * (Complex.exp (Complex.I * (ω : ℂ) *
                ((u * Gcell k m ^ 2 / (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ)) - 1) := by
        refine intervalIntegral.integral_congr_ae (ae_of_all _ fun r hr ↦ ?_)
        rw [uIoc_of_le hm_le] at hr
        exact h_cell_r hr
      rw [h_ae_r, intervalIntegral.integral_const_mul, intervalIntegral_finset_sum]
      intro k _
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hm_le]
      refine ContinuousOn.mul Complex.continuous_ofReal.continuousOn
        (ContinuousOn.sub (ContinuousOn.cexp (continuousOn_const.mul ?_)) continuousOn_const)
      refine Complex.continuous_ofReal.continuousOn.comp
        (ContinuousOn.div continuousOn_const ?_ ?_) (Set.mapsTo_univ _ _)
      · exact ((continuousOn_pow 2).add continuousOn_const).rpow continuousOn_const
          fun r _ ↦ Or.inl (by positivity : r ^ 2 + h ^ 2 ≠ 0)
      · intro r _
        exact (Real.rpow_pos_of_pos (by positivity : 0 < r ^ 2 + h ^ 2) b).ne'
    rw [h_ring_congr]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hg : Gcell k m = 0
    · simp [hg]
    · rw [ite_eq_right hg]
      simpa only [Complex.ofReal_inv] using polar_cell_annulus_eval hb hh hu hω hg hm0 hm_le
  change (∫ r in (0 : ℝ)..(ρ (Fin.last M)), rf r) = _
  rw [h_rad_split]
  simp_rw [h_ring_eval, ← Finset.mul_sum]
  rw [Finset.sum_comm]

/-- Exact complex exponent identity matching the cell-discretized polar integral to `pgUcylACell`
and `-π λ R_max²` (`CF.tex:44, 48`). -/
theorem cellGrid_polar_exponent_eq {K M : ℕ} (hK : 0 < K)
    {lam b h βSq : ℝ} (hb : 1 < b) (hh : h ≠ 0) (hβ : 0 < βSq)
    {ρ : Fin (M + 1) → ℝ} (hρ0 : ρ 0 = 0) (hρ : StrictMono ρ)
    {Gcell : Fin K → Fin M → ℝ} (hG_ne : ∀ k m, Gcell k m ≠ 0) {ω : ℝ} (hω : ω ≠ 0) :
    (lam : ℂ) * (∫ r in (0 : ℝ)..(ρ (Fin.last M)),
        (r : ℂ) * ∫ φ in (-Real.pi)..Real.pi,
          (Complex.exp (Complex.I * (ω : ℂ) *
            ((βSq * cellGridGain ρ Gcell (circleMap 0 r φ) ^ 2 / (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ)) -
            1)) =
      -((Real.pi * lam * (ρ (Fin.last M)) ^ 2 : ℝ) : ℂ) -
        ((Real.pi * lam / cAlpha b⁻¹ * |ω| ^ b⁻¹ : ℝ) : ℂ) *
          (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * b⁻¹ / 2) : ℂ)) *
          pgUcylACell b⁻¹ b h βSq ρ Gcell ω := by
  rw [cellGrid_polar_integral_eq_of_pos hK hb hh hβ hρ0 hρ Gcell hω]
  have h_sum_eq :
      (∑ k : Fin K, ∑ m : Fin M,
        (if Gcell k m = 0 then (0 : ℂ) else
          -((1 / 2 * (ρ m.succ ^ 2 - ρ m.castSucc ^ 2) : ℝ) : ℂ) -
            ((1 / (2 * cAlpha b⁻¹) * |ω| ^ b⁻¹ * βSq ^ b⁻¹ * |Gcell k m| ^ (2 * b⁻¹) : ℝ) : ℂ) *
              (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * b⁻¹ / 2) : ℂ)) *
              (regularizedLowerGamma (-(b⁻¹ : ℂ))
                  (-Complex.I * (ω : ℂ) * (βSq : ℂ) * ((Gcell k m ^ 2 : ℝ) : ℂ) /
                    (((h ^ 2 + ρ m.castSucc ^ 2) ^ b : ℝ) : ℂ)) -
                regularizedLowerGamma (-(b⁻¹ : ℂ))
                  (-Complex.I * (ω : ℂ) * (βSq : ℂ) * ((Gcell k m ^ 2 : ℝ) : ℂ) /
                    (((h ^ 2 + ρ m.succ ^ 2) ^ b : ℝ) : ℂ))))) =
      ∑ k : Fin K, ∑ m : Fin M,
        (-((1 / 2 * (ρ m.succ ^ 2 - ρ m.castSucc ^ 2) : ℝ) : ℂ) -
          ((1 / (2 * cAlpha b⁻¹) * |ω| ^ b⁻¹ * βSq ^ b⁻¹ * |Gcell k m| ^ (2 * b⁻¹) : ℝ) : ℂ) *
            (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * b⁻¹ / 2) : ℂ)) *
            (regularizedLowerGamma (-(b⁻¹ : ℂ))
                (-Complex.I * (ω : ℂ) * (βSq : ℂ) * ((Gcell k m ^ 2 : ℝ) : ℂ) /
                  (((h ^ 2 + ρ m.castSucc ^ 2) ^ b : ℝ) : ℂ)) -
              regularizedLowerGamma (-(b⁻¹ : ℂ))
                (-Complex.I * (ω : ℂ) * (βSq : ℂ) * ((Gcell k m ^ 2 : ℝ) : ℂ) /
                  (((h ^ 2 + ρ m.succ ^ 2) ^ b : ℝ) : ℂ)))) := by
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    simp [hG_ne k m]
  rw [h_sum_eq]
  simp only [Finset.sum_sub_distrib]
  rw [mul_sub, mul_sub]
  have h_tele :
      (∑ _k : Fin K, ∑ m : Fin M, -((1 / 2 * (ρ m.succ ^ 2 - ρ m.castSucc ^ 2) : ℝ) : ℂ)) =
        -((K : ℂ) * ((1 / 2 * (ρ (Fin.last M)) ^ 2 : ℝ) : ℂ)) := by
    have h_rng := sum_fin_telescoping (fun j ↦ (ρ j) ^ 2)
    rw [hρ0, zero_pow two_ne_zero, sub_zero] at h_rng
    have hm : (∑ m : Fin M, -((1 / 2 * (ρ m.succ ^ 2 - ρ m.castSucc ^ 2) : ℝ) : ℂ)) =
        -((1 / 2 * (ρ (Fin.last M)) ^ 2 : ℝ) : ℂ) := by
      simp only [Finset.sum_neg_distrib, ← Complex.ofReal_sum, ← Finset.mul_sum]
      rw [h_rng]
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hm, mul_neg]
  rw [h_tele, pgUcylACell_def]
  have hK_ne : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  simp_rw [Finset.mul_sum]
  congr 1
  · push_cast
    field_simp [hK_ne]
  · refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    push_cast
    field_simp [hK_ne]

private lemma integrable_cell_rpow_regularizedLowerGamma_diff {b h ω g ρ₁ ρ₂ : ℝ}
    (hb : 1 < b) (hh : h ≠ 0) (hω : ω ≠ 0) (hg : g ≠ 0) (hρ₁ : 0 ≤ ρ₁) (hρ : ρ₁ ≤ ρ₂)
    {μβ : Measure ℝ} [IsProbabilityMeasure μβ] (hμβ : ∀ᵐ u ∂μβ, 0 < u) :
    Integrable (fun u : ℝ ↦ ((u ^ b⁻¹ : ℝ) : ℂ) *
      (regularizedLowerGamma (-(b⁻¹ : ℂ))
          (-Complex.I * (ω : ℂ) * (u : ℂ) * ((g ^ 2 : ℝ) : ℂ) /
            (((h ^ 2 + ρ₁ ^ 2) ^ b : ℝ) : ℂ)) -
        regularizedLowerGamma (-(b⁻¹ : ℂ))
          (-Complex.I * (ω : ℂ) * (u : ℂ) * ((g ^ 2 : ℝ) : ℂ) /
            (((h ^ 2 + ρ₂ ^ 2) ^ b : ℝ) : ℂ)))) μβ := by
  have hb0 : 0 < b := zero_lt_one.trans hb
  set α : ℝ := b⁻¹
  have hα0 : 0 < α := inv_pos.mpr hb0
  have hα1 : α < 1 := inv_lt_one_of_one_lt₀ hb
  let F : ℝ × ℝ → ℂ := fun p ↦ (p.2 : ℂ) *
    (Complex.exp (Complex.I * (ω : ℂ) *
      ((max p.1 0 * g ^ 2 / (p.2 ^ 2 + h ^ 2) ^ b : ℝ) : ℂ)) - 1)
  have hF_meas : Measurable F := by
    refine (Complex.continuous_ofReal.measurable.comp measurable_snd).mul ?_
    have hm1 : Measurable fun p : ℝ × ℝ ↦
        max p.1 0 * g ^ 2 / (p.2 ^ 2 + h ^ 2) ^ b :=
      ((measurable_fst.max measurable_const).mul measurable_const).div
        (((measurable_snd.pow_const 2).add measurable_const).pow_const b)
    exact (measurable_const.mul (Complex.continuous_ofReal.measurable.comp hm1)).cexp.sub
      measurable_const
  have hint_u : Integrable (fun u : ℝ ↦ ∫ r in ρ₁..ρ₂, F (u, r)) μβ := by
    have heq_Ioc : (fun u : ℝ ↦ ∫ r in ρ₁..ρ₂, F (u, r)) =
        fun u : ℝ ↦ ∫ r in Ioc ρ₁ ρ₂, F (u, r) := by
      ext u
      exact intervalIntegral.integral_of_le hρ
    rw [heq_Ioc]
    refine (integrable_const (2 * ρ₂ * (ρ₂ - ρ₁))).mono' ?_ ?_
    · exact (hF_meas.stronglyMeasurable :
        StronglyMeasurable (Function.uncurry fun u r ↦ F (u, r))).integral_prod_right
          |>.aestronglyMeasurable
    · filter_upwards with u
      rw [← intervalIntegral.integral_of_le hρ]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 2 * ρ₂)
        fun r hr ↦ ?_).trans_eq ?_
      · rw [uIoc_of_le hρ] at hr
        have hr0 : 0 ≤ r := hρ₁.trans hr.1.le
        dsimp only [F]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0]
        have h_sub : ‖Complex.exp (Complex.I * (ω : ℂ) *
            ((max u 0 * g ^ 2 / (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ)) - 1‖ ≤ 2 := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_one, show Complex.I * (ω : ℂ) *
                ((max u 0 * g ^ 2 / (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ) =
              ((ω * (max u 0 * g ^ 2 / (r ^ 2 + h ^ 2) ^ b) : ℝ) : ℂ) * Complex.I by
                push_cast; ring,
            Complex.norm_exp_ofReal_mul_I]
          norm_num
        exact (mul_le_mul_of_nonneg_left h_sub hr0).trans (by nlinarith [hr.2])
      · rw [abs_of_nonneg (sub_nonneg.mpr hρ)]
  let c₀ : ℂ := -((1 / 2 * (ρ₂ ^ 2 - ρ₁ ^ 2) : ℝ) : ℂ)
  let c₁ : ℂ := ((1 / (2 * cAlpha α) * |ω| ^ α * |g| ^ (2 * α) : ℝ) : ℂ) *
    (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ))
  have hc₁_ne : c₁ ≠ 0 := by
    have ha : ((1 / (2 * cAlpha α) * |ω| ^ α * |g| ^ (2 * α) : ℝ) : ℂ) ≠ 0 := by
      refine Complex.ofReal_ne_zero.mpr (mul_ne_zero (mul_ne_zero ?_ ?_) ?_)
      · exact div_ne_zero one_ne_zero (mul_ne_zero two_ne_zero (cAlpha_ne_zero hα0 hα1))
      · exact (Real.rpow_pos_of_pos (abs_pos.mpr hω) α).ne'
      · exact (Real.rpow_pos_of_pos (abs_pos.mpr hg) (2 * α)).ne'
    have hb_im : 1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ) ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, Complex.zero_re] at hre
      norm_num at hre
    exact mul_ne_zero ha hb_im
  have h_ae : ∀ᵐ u ∂μβ,
      (∫ r in ρ₁..ρ₂, F (u, r)) =
      c₀ - c₁ * (((u ^ b⁻¹ : ℝ) : ℂ) *
        (regularizedLowerGamma (-(b⁻¹ : ℂ))
            (-Complex.I * (ω : ℂ) * (u : ℂ) * ((g ^ 2 : ℝ) : ℂ) /
              (((h ^ 2 + ρ₁ ^ 2) ^ b : ℝ) : ℂ)) -
          regularizedLowerGamma (-(b⁻¹ : ℂ))
            (-Complex.I * (ω : ℂ) * (u : ℂ) * ((g ^ 2 : ℝ) : ℂ) /
              (((h ^ 2 + ρ₂ ^ 2) ^ b : ℝ) : ℂ)))) := by
    filter_upwards [hμβ] with u hu
    have hcongr : (fun r : ℝ ↦ F (u, r)) = fun r : ℝ ↦ (r : ℂ) *
        (Complex.exp (Complex.I * (ω : ℂ) *
          ((u * g ^ 2 / (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ)) - 1) := by
      ext r
      simp [F, max_eq_left hu.le]
    rw [hcongr, polar_cell_annulus_eval hb hh hω hg hρ₁ hρ (hβ := hu)]
    dsimp only [c₀, c₁]
    simp only [α, Complex.ofReal_inv]
    push_cast
    ring
  have hint_sub : Integrable (fun u : ℝ ↦ c₁ * (((u ^ b⁻¹ : ℝ) : ℂ) *
      (regularizedLowerGamma (-(b⁻¹ : ℂ))
          (-Complex.I * (ω : ℂ) * (u : ℂ) * ((g ^ 2 : ℝ) : ℂ) /
            (((h ^ 2 + ρ₁ ^ 2) ^ b : ℝ) : ℂ)) -
        regularizedLowerGamma (-(b⁻¹ : ℂ))
          (-Complex.I * (ω : ℂ) * (u : ℂ) * ((g ^ 2 : ℝ) : ℂ) /
            (((h ^ 2 + ρ₂ ^ 2) ^ b : ℝ) : ℂ))))) μβ := by
    have hdiff := (integrable_const c₀).sub (hint_u.congr h_ae)
    exact hdiff.congr (ae_of_all _ fun u ↦ by dsimp only [Pi.sub_apply]; ring)
  refine (hint_sub.const_mul c₁⁻¹).congr (ae_of_all _ fun u ↦ ?_)
  dsimp only
  rw [inv_mul_cancel_left₀ hc₁_ne]

/-- Repaired general-fading cell-discretized UcylA characteristic function identity
(`CF.tex:44, 48`) under any fading distribution `μβ` supported on `(0, ∞)` with finite
`b⁻¹`-moment. -/
theorem charFun_losInterference_cellGrid_eq_general {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M_ppp : Ω → Measure (ℂ × ℝ)} {K M : ℕ} (hK : 0 < K)
    {lam b h : ℝ} (hlam : 0 ≤ lam) (hb : 1 < b) (hh : h ≠ 0)
    {μβ : Measure ℝ} [IsProbabilityMeasure μβ] (hμβ : ∀ᵐ u ∂μβ, 0 < u)
    (hint_β : Integrable (fun u : ℝ ↦ (max u 0) ^ b⁻¹) μβ)
    {ρ : Fin (M + 1) → ℝ} (hρ0 : ρ 0 = 0) (hρ : StrictMono ρ)
    {Gcell : Fin K → Fin M → ℝ} (hG_ne : ∀ k m, Gcell k m ≠ 0)
    (hP : IsPoissonRandomMeasure P M_ppp (planarMarkedIntensity lam μβ))
    {ω : ℝ} (hω : ω ≠ 0) :
    MeasureTheory.charFun
        (P.map (losInterference M_ppp b h (cellGridGain ρ Gcell)
          (ENNReal.ofReal (ρ (Fin.last M))))) ω =
      Complex.exp (-((Real.pi * lam * (ρ (Fin.last M)) ^ 2 : ℝ) : ℂ)) *
        Complex.exp
          (-((Real.pi * lam / cAlpha b⁻¹ * |ω| ^ b⁻¹ : ℝ) : ℂ) *
            (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * b⁻¹ / 2) : ℂ)) *
            (((K : ℝ)⁻¹ : ℝ) : ℂ) *
            ∑ k : Fin K, ∑ m : Fin M, ((|Gcell k m| ^ (2 * b⁻¹) : ℝ) : ℂ) *
              ∫ u : ℝ, ((u ^ b⁻¹ : ℝ) : ℂ) *
                (regularizedLowerGamma (-(b⁻¹ : ℂ))
                    (-Complex.I * (ω : ℂ) * (u : ℂ) * ((Gcell k m ^ 2 : ℝ) : ℂ) /
                      (((h ^ 2 + ρ m.castSucc ^ 2) ^ b : ℝ) : ℂ)) -
                  regularizedLowerGamma (-(b⁻¹ : ℂ))
                    (-Complex.I * (ω : ℂ) * (u : ℂ) * ((Gcell k m ^ 2 : ℝ) : ℂ) /
                      (((h ^ 2 + ρ m.succ ^ 2) ^ b : ℝ) : ℂ))) ∂μβ) := by
  let _ := hP.isProbabilityMeasure
  have hb0 : 0 < b := zero_lt_one.trans hb
  set α : ℝ := b⁻¹
  have hR_nonneg : 0 ≤ ρ (Fin.last M) := hρ0 ▸ hρ.monotone (Fin.zero_le _)
  have hG_meas : Measurable (cellGridGain ρ Gcell) := measurable_cellGridGain ρ Gcell
  have hG_bd : ∀ z, |cellGridGain ρ Gcell z| ≤ ∑ k : Fin K, ∑ m : Fin M, |Gcell k m| :=
    abs_cellGridGain_le ρ Gcell
  rw [charFun_losInterference_disk_eq_polar hlam hb hP hint_β h hG_meas hG_bd hR_nonneg ω,
    ← Complex.exp_add]
  rcases eq_or_lt_of_le hlam with rfl | _
  · simp
  congr 1
  let A : ℂ := -((Real.pi * lam / cAlpha α * |ω| ^ α : ℝ) : ℂ) *
    (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ)) *
    (((K : ℝ)⁻¹ : ℝ) : ℂ)
  let T : Fin K → Fin M → ℝ → ℂ := fun k m u ↦
    ((|Gcell k m| ^ (2 * α) : ℝ) : ℂ) * (((u ^ α : ℝ) : ℂ) *
      (regularizedLowerGamma (-α)
          (-Complex.I * (ω : ℂ) * (u : ℂ) * ((Gcell k m ^ 2 : ℝ) : ℂ) /
            (((h ^ 2 + ρ m.castSucc ^ 2) ^ b : ℝ) : ℂ)) -
        regularizedLowerGamma (-α)
          (-Complex.I * (ω : ℂ) * (u : ℂ) * ((Gcell k m ^ 2 : ℝ) : ℂ) /
            (((h ^ 2 + ρ m.succ ^ 2) ^ b : ℝ) : ℂ))))
  have hint_T : ∀ k : Fin K, ∀ m : Fin M, Integrable (T k m) μβ := fun k m ↦ by
    have hm0 : 0 ≤ ρ m.castSucc := hρ0 ▸ hρ.monotone (Fin.zero_le _)
    have hm_le : ρ m.castSucc ≤ ρ m.succ := (hρ Fin.castSucc_lt_succ).le
    have h1 := integrable_cell_rpow_regularizedLowerGamma_diff hb hh hω (hG_ne k m) hm0 hm_le hμβ
    refine (h1.const_mul ((|Gcell k m| ^ (2 * α) : ℝ) : ℂ)).congr (ae_of_all _ fun u ↦ ?_)
    simp [T, α, Complex.ofReal_inv]
  have hint_sum : Integrable (fun u : ℝ ↦ A * ∑ k : Fin K, ∑ m : Fin M, T k m u) μβ := by
    refine Integrable.const_mul ?_ A
    exact integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun m _ ↦ hint_T k m
  have h_ae : ∀ᵐ u ∂μβ,
      (lam : ℂ) * (∫ r in (0 : ℝ)..(ρ (Fin.last M)),
        (r : ℂ) * ∫ φ in (-Real.pi)..Real.pi,
          (Complex.exp (Complex.I * (ω : ℂ) *
            ((max u 0 * cellGridGain ρ Gcell (circleMap 0 r φ) ^ 2 /
              (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ)) - 1)) =
      -((Real.pi * lam * (ρ (Fin.last M)) ^ 2 : ℝ) : ℂ) +
        A * ∑ k : Fin K, ∑ m : Fin M, T k m u := by
    filter_upwards [hμβ] with u hu
    rw [max_eq_left hu.le, cellGrid_polar_exponent_eq hK hb hh hu hρ0 hρ hG_ne hω, pgUcylACell_def]
    dsimp only [A, T]
    have h_push :
        -((Real.pi * lam / cAlpha α * |ω| ^ α : ℝ) : ℂ) *
            (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ)) *
            (((u ^ α / K : ℝ) : ℂ) * ∑ k : Fin K, ∑ m : Fin M,
              ((|Gcell k m| ^ (2 * α) : ℝ) : ℂ) *
                (regularizedLowerGamma (-α)
                    (-Complex.I * (ω : ℂ) * (u : ℂ) * ((Gcell k m ^ 2 : ℝ) : ℂ) /
                      (((h ^ 2 + ρ m.castSucc ^ 2) ^ b : ℝ) : ℂ)) -
                  regularizedLowerGamma (-α)
                    (-Complex.I * (ω : ℂ) * (u : ℂ) * ((Gcell k m ^ 2 : ℝ) : ℂ) /
                      (((h ^ 2 + ρ m.succ ^ 2) ^ b : ℝ) : ℂ)))) =
          A * ∑ k : Fin K, ∑ m : Fin M,
            ((|Gcell k m| ^ (2 * α) : ℝ) : ℂ) * (((u ^ α : ℝ) : ℂ) *
              (regularizedLowerGamma (-α)
                  (-Complex.I * (ω : ℂ) * (u : ℂ) * ((Gcell k m ^ 2 : ℝ) : ℂ) /
                    (((h ^ 2 + ρ m.castSucc ^ 2) ^ b : ℝ) : ℂ)) -
                regularizedLowerGamma (-α)
                  (-Complex.I * (ω : ℂ) * (u : ℂ) * ((Gcell k m ^ 2 : ℝ) : ℂ) /
                    (((h ^ 2 + ρ m.succ ^ 2) ^ b : ℝ) : ℂ)))) := by
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
      dsimp only [A]
      push_cast
      ring
    simp only [α] at h_push ⊢
    calc
      -((Real.pi * lam * ρ (Fin.last M) ^ 2 : ℝ) : ℂ) -
            ((Real.pi * lam / cAlpha b⁻¹ * |ω| ^ b⁻¹ : ℝ) : ℂ) *
              (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * b⁻¹ / 2) : ℂ)) *
              (((u ^ b⁻¹ / ↑K : ℝ) : ℂ) * ∑ k : Fin K, ∑ m : Fin M,
                ((|Gcell k m| ^ (2 * b⁻¹) : ℝ) : ℂ) * _)
          = -((Real.pi * lam * ρ (Fin.last M) ^ 2 : ℝ) : ℂ) +
              (-((Real.pi * lam / cAlpha b⁻¹ * |ω| ^ b⁻¹ : ℝ) : ℂ) *
                (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * b⁻¹ / 2) : ℂ)) *
                (((u ^ b⁻¹ / ↑K : ℝ) : ℂ) * ∑ k : Fin K, ∑ m : Fin M,
                  ((|Gcell k m| ^ (2 * b⁻¹) : ℝ) : ℂ) * _)) := by ring
      _ = _ := by rw [h_push]
  rw [← integral_const_mul, integral_congr_ae h_ae,
    integral_add (integrable_const _) hint_sum, integral_const, Complex.real_smul, measureReal_def,
    measure_univ, ENNReal.toReal_one, Complex.ofReal_one, one_mul, integral_const_mul,
    integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun m _ ↦ hint_T k m]
  have h_push2 : ∀ k : Fin K, ∀ m : Fin M,
      (∫ u : ℝ, T k m u ∂μβ) =
        ((|Gcell k m| ^ (2 * α) : ℝ) : ℂ) *
          ∫ u : ℝ, ((u ^ α : ℝ) : ℂ) *
            (regularizedLowerGamma (-α)
                (-Complex.I * (ω : ℂ) * (u : ℂ) * ((Gcell k m ^ 2 : ℝ) : ℂ) /
                  (((h ^ 2 + ρ m.castSucc ^ 2) ^ b : ℝ) : ℂ)) -
              regularizedLowerGamma (-α)
                (-Complex.I * (ω : ℂ) * (u : ℂ) * ((Gcell k m ^ 2 : ℝ) : ℂ) /
                  (((h ^ 2 + ρ m.succ ^ 2) ^ b : ℝ) : ℂ))) ∂μβ := by
    intro k m
    simpa only [T] using integral_const_mul _ _
  have h_sum_swap :
      (∑ k : Fin K, ∫ u : ℝ, ∑ m : Fin M, T k m u ∂μβ) =
        ∑ k : Fin K, ∑ m : Fin M, ∫ u : ℝ, T k m u ∂μβ := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact integral_finsetSum _ fun m _ ↦ hint_T k m
  rw [h_sum_swap]
  simp_rw [h_push2]
  dsimp only [A]
  simp only [α, Complex.ofReal_inv]

/-- Exact characteristic function identity (`CF.tex:44, 48`, repaired) for the cell-discretized
UcylA interference with constant fading `|β|² = βSq > 0` and nonzero cell gains. -/
theorem charFun_losInterference_cellGrid_eq_psiUcylACell {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M_ppp : Ω → Measure (ℂ × ℝ)} {K M : ℕ} (hK : 0 < K)
    {lam b h βSq : ℝ} (hlam : 0 ≤ lam) (hb : 1 < b) (hh : h ≠ 0) (hβ : 0 < βSq)
    {ρ : Fin (M + 1) → ℝ} (hρ0 : ρ 0 = 0) (hρ : StrictMono ρ)
    {Gcell : Fin K → Fin M → ℝ} (hG_ne : ∀ k m, Gcell k m ≠ 0)
    (hP : IsPoissonRandomMeasure P M_ppp (planarMarkedIntensity lam (Measure.dirac βSq)))
    (ω : ℝ) :
    MeasureTheory.charFun
        (P.map (losInterference M_ppp b h (cellGridGain ρ Gcell)
          (ENNReal.ofReal (ρ (Fin.last M))))) ω =
      psiUcylACell lam b⁻¹ b h βSq ρ Gcell ω := by
  let _ := hP.isProbabilityMeasure
  have hb0 : 0 < b := zero_lt_one.trans hb
  set α : ℝ := b⁻¹
  have hR_nonneg : 0 ≤ ρ (Fin.last M) := hρ0 ▸ hρ.monotone (Fin.zero_le _)
  have hint_β : Integrable (fun u : ℝ ↦ (max u 0) ^ α) (Measure.dirac βSq) :=
    integrable_dirac (by simp)
  have hG_meas : Measurable (cellGridGain ρ Gcell) := measurable_cellGridGain ρ Gcell
  have hG_bd : ∀ z, |cellGridGain ρ Gcell z| ≤ ∑ k : Fin K, ∑ m : Fin M, |Gcell k m| :=
    abs_cellGridGain_le ρ Gcell
  rcases eq_or_ne ω 0 with rfl | hω
  · rw [MeasureTheory.charFun_zero, measureReal_def, Measure.map_apply
      (measurable_losInterference hP.measurable b h hG_meas _) MeasurableSet.univ,
      Set.preimage_univ, measure_univ, ENNReal.toReal_one, psiUcylACell_def, ite_eq_left rfl]
    simp
  · rw [charFun_losInterference_disk_eq_polar hlam hb hP hint_β h hG_meas hG_bd hR_nonneg ω,
      psiUcylACell_def, ite_eq_right hω]
    rw [← Complex.exp_add]
    congr 1
    rw [integral_dirac _ βSq, max_eq_left hβ.le,
      cellGrid_polar_exponent_eq hK hb hh hβ hρ0 hρ hG_ne hω]
    ring

private lemma integrable_cell_rpow_regularizedLowerGamma_diff_of_nonneg {b h ω g ρ₁ ρ₂ : ℝ}
    (hb : 1 < b) (hh : h ≠ 0) (hω : ω ≠ 0) (hg : g ≠ 0) (hρ₁ : 0 ≤ ρ₁) (hρ : ρ₁ ≤ ρ₂)
    {μβ : Measure ℝ} [IsProbabilityMeasure μβ] :
    IntegrableOn (fun u : ℝ ↦ ((u ^ b⁻¹ : ℝ) : ℂ) *
      (regularizedLowerGamma (-(b⁻¹ : ℂ))
          (-Complex.I * (ω : ℂ) * (u : ℂ) * ((g ^ 2 : ℝ) : ℂ) /
            (((h ^ 2 + ρ₁ ^ 2) ^ b : ℝ) : ℂ)) -
        regularizedLowerGamma (-(b⁻¹ : ℂ))
          (-Complex.I * (ω : ℂ) * (u : ℂ) * ((g ^ 2 : ℝ) : ℂ) /
            (((h ^ 2 + ρ₂ ^ 2) ^ b : ℝ) : ℂ)))) (Ioi (0 : ℝ)) μβ := by
  by_cases hc : μβ (Ioi (0 : ℝ)) = 0
  · rw [IntegrableOn, Measure.restrict_eq_zero.mpr hc]
    exact integrable_zero_measure
  · have hc_top : μβ (Ioi (0 : ℝ)) ≠ ⊤ := measure_ne_top μβ _
    let μ' : Measure ℝ := (μβ (Ioi (0 : ℝ)))⁻¹ • (μβ.restrict (Ioi (0 : ℝ)))
    have hμ'_prob : IsProbabilityMeasure μ' := ⟨by
      simp only [μ', smul_apply, smul_eq_mul,
        Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
      exact ENNReal.inv_mul_cancel hc hc_top⟩
    have hμ'_pos : ∀ᵐ u ∂μ', 0 < u := by
      rw [ae_iff]
      have hms : MeasurableSet {a : ℝ | a ≤ 0} := measurableSet_Iic
      have hempty : {a : ℝ | a ≤ 0} ∩ Ioi 0 = ∅ := by ext x; simp
      simp only [not_lt, μ', smul_apply, smul_eq_mul, Measure.restrict_apply hms, hempty,
        measure_empty, mul_zero]
    have h_int_μ' := integrable_cell_rpow_regularizedLowerGamma_diff hb hh hω hg hρ₁ hρ hμ'_pos
    have hsm := h_int_μ'.smul_measure hc_top
    have heq : μβ (Ioi (0 : ℝ)) • μ' = μβ.restrict (Ioi (0 : ℝ)) := by
      simp only [μ', smul_smul, ENNReal.mul_inv_cancel hc hc_top, one_smul]
    rwa [heq] at hsm

/-- Repaired general-fading cell-discretized UcylA characteristic function identity
(`CF.tex:44, 48`) valid for **any** nonnegative fading distribution `μβ` (including `u = 0` atoms,
with no `b⁻¹`-moment needed on a finite disk) and **arbitrary** cell gains `Gcell` (possibly
vanishing on some cells). All `regularizedLowerGamma (-(b⁻¹ : ℂ))` terms are restricted strictly
to active cells (`Gcell k m ≠ 0`) and positive fading (`u ∈ Ioi 0`), avoiding the `0 ^ (-b⁻¹)`
singularity at `0`. -/
theorem charFun_losInterference_cellGrid_eq_general_of_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M_ppp : Ω → Measure (ℂ × ℝ)} {K M : ℕ} (hK : 0 < K)
    {lam b h : ℝ} (hlam : 0 ≤ lam) (hb : 1 < b) (hh : h ≠ 0)
    {μβ : Measure ℝ} [IsProbabilityMeasure μβ] (hμβ : ∀ᵐ u ∂μβ, 0 ≤ u)
    {ρ : Fin (M + 1) → ℝ} (hρ0 : ρ 0 = 0) (hρ : StrictMono ρ)
    (Gcell : Fin K → Fin M → ℝ)
    (hP : IsPoissonRandomMeasure P M_ppp (planarMarkedIntensity lam μβ))
    {ω : ℝ} (hω : ω ≠ 0) :
    MeasureTheory.charFun
        (P.map (losInterference M_ppp b h (cellGridGain ρ Gcell)
          (ENNReal.ofReal (ρ (Fin.last M))))) ω =
      Complex.exp
        (-((Real.pi * lam * μβ.real (Ioi (0 : ℝ)) / K *
            ∑ k : Fin K, ∑ m : Fin M,
              if Gcell k m = 0 then 0 else ρ m.succ ^ 2 - ρ m.castSucc ^ 2 : ℝ) : ℂ)) *
        Complex.exp
          (-((Real.pi * lam / cAlpha b⁻¹ * |ω| ^ b⁻¹ : ℝ) : ℂ) *
            (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * b⁻¹ / 2) : ℂ)) *
            (((K : ℝ)⁻¹ : ℝ) : ℂ) *
            ∑ k : Fin K, ∑ m : Fin M,
              if Gcell k m = 0 then (0 : ℂ) else
                ((|Gcell k m| ^ (2 * b⁻¹) : ℝ) : ℂ) *
                  ∫ u in Ioi (0 : ℝ), ((u ^ b⁻¹ : ℝ) : ℂ) *
                    (regularizedLowerGamma (-(b⁻¹ : ℂ))
                        (-Complex.I * (ω : ℂ) * (u : ℂ) * ((Gcell k m ^ 2 : ℝ) : ℂ) /
                          (((h ^ 2 + ρ m.castSucc ^ 2) ^ b : ℝ) : ℂ)) -
                      regularizedLowerGamma (-(b⁻¹ : ℂ))
                        (-Complex.I * (ω : ℂ) * (u : ℂ) * ((Gcell k m ^ 2 : ℝ) : ℂ) /
                          (((h ^ 2 + ρ m.succ ^ 2) ^ b : ℝ) : ℂ))) ∂μβ) := by
  let _ := hP.isProbabilityMeasure
  have hb0 : 0 < b := zero_lt_one.trans hb
  set α : ℝ := b⁻¹
  have hR_nonneg : 0 ≤ ρ (Fin.last M) := hρ0 ▸ hρ.monotone (Fin.zero_le _)
  have hG_meas : Measurable (cellGridGain ρ Gcell) := measurable_cellGridGain ρ Gcell
  rw [charFun_losInterference_disk_eq_polar_of_finiteDisk hlam b h hP hG_meas hR_nonneg ω,
    ← Complex.exp_add]
  rcases eq_or_lt_of_le hlam with rfl | _
  · simp
  congr 1
  let Bsum : ℝ := ∑ k : Fin K, ∑ m : Fin M,
    if Gcell k m = 0 then 0 else ρ m.succ ^ 2 - ρ m.castSucc ^ 2
  let A : ℂ := -((Real.pi * lam / cAlpha α * |ω| ^ α : ℝ) : ℂ) *
    (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ)) *
    (((K : ℝ)⁻¹ : ℝ) : ℂ)
  let T : Fin K → Fin M → ℝ → ℂ := fun k m u ↦
    if Gcell k m = 0 then (0 : ℂ) else
      ((|Gcell k m| ^ (2 * α) : ℝ) : ℂ) * (((u ^ α : ℝ) : ℂ) *
        (regularizedLowerGamma (-α)
            (-Complex.I * (ω : ℂ) * (u : ℂ) * ((Gcell k m ^ 2 : ℝ) : ℂ) /
              (((h ^ 2 + ρ m.castSucc ^ 2) ^ b : ℝ) : ℂ)) -
          regularizedLowerGamma (-α)
            (-Complex.I * (ω : ℂ) * (u : ℂ) * ((Gcell k m ^ 2 : ℝ) : ℂ) /
              (((h ^ 2 + ρ m.succ ^ 2) ^ b : ℝ) : ℂ))))
  have hint_T : ∀ k : Fin K, ∀ m : Fin M,
      Integrable (T k m) (μβ.restrict (Ioi (0 : ℝ))) := fun k m ↦ by
    by_cases hg : Gcell k m = 0
    · have h0 : T k m = 0 := by ext u; simp [T, hg]
      rw [h0]
      exact integrable_zero _ _ _
    · have hm0 : 0 ≤ ρ m.castSucc := hρ0 ▸ hρ.monotone (Fin.zero_le _)
      have hm_le : ρ m.castSucc ≤ ρ m.succ := (hρ Fin.castSucc_lt_succ).le
      have h1 := integrable_cell_rpow_regularizedLowerGamma_diff_of_nonneg
        hb hh hω hg hm0 hm_le (μβ := μβ)
      refine (h1.const_mul ((|Gcell k m| ^ (2 * α) : ℝ) : ℂ)).congr (ae_of_all _ fun u ↦ ?_)
      simp [T, hg, α, Complex.ofReal_inv]
  have hint_sum : Integrable (fun u : ℝ ↦ A * ∑ k : Fin K, ∑ m : Fin M, T k m u)
      (μβ.restrict (Ioi (0 : ℝ))) :=
    Integrable.const_mul
      (integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun m _ ↦ hint_T k m) A
  let F : ℝ → ℂ := fun u ↦ (lam : ℂ) * (∫ r in (0 : ℝ)..(ρ (Fin.last M)),
    (r : ℂ) * ∫ φ in (-Real.pi)..Real.pi,
      (Complex.exp (Complex.I * (ω : ℂ) *
        ((max u 0 * cellGridGain ρ Gcell (circleMap 0 r φ) ^ 2 /
          (r ^ 2 + h ^ 2) ^ b : ℝ) : ℂ)) - 1))
  have hF_ind : ∀ᵐ u ∂μβ, F u = (Ioi (0 : ℝ)).indicator F u := by
    filter_upwards [hμβ] with u hu
    by_cases hpos : 0 < u
    · simp [Set.indicator_of_mem (mem_Ioi.mpr hpos)]
    · have hu0 : u = 0 := le_antisymm (not_lt.mp hpos) hu
      rw [Set.indicator_of_notMem (mem_Ioi.not.mpr hpos)]
      simp [F, hu0]
  have h_ae : ∀ᵐ u ∂(μβ.restrict (Ioi (0 : ℝ))),
      F u = -((Real.pi * lam / K * Bsum : ℝ) : ℂ) + A * ∑ k : Fin K, ∑ m : Fin M, T k m u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hupos : 0 < u)
    dsimp only [F]
    rw [max_eq_left hupos.le,
      cellGrid_polar_integral_eq_of_pos hK hb hh hupos hρ0 hρ Gcell hω]
    have h_split_sum :
        (lam : ℂ) * (((2 * Real.pi / K : ℝ) : ℂ) * ∑ k : Fin K, ∑ m : Fin M,
          (if Gcell k m = 0 then (0 : ℂ) else
            -((1 / 2 * (ρ m.succ ^ 2 - ρ m.castSucc ^ 2) : ℝ) : ℂ) -
              ((1 / (2 * cAlpha α) * |ω| ^ α * u ^ α * |Gcell k m| ^ (2 * α) : ℝ) : ℂ) *
                (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * α / 2) : ℂ)) *
                (regularizedLowerGamma (-α)
                    (-Complex.I * (ω : ℂ) * (u : ℂ) * ((Gcell k m ^ 2 : ℝ) : ℂ) /
                      (((h ^ 2 + ρ m.castSucc ^ 2) ^ b : ℝ) : ℂ)) -
                  regularizedLowerGamma (-α)
                    (-Complex.I * (ω : ℂ) * (u : ℂ) * ((Gcell k m ^ 2 : ℝ) : ℂ) /
                      (((h ^ 2 + ρ m.succ ^ 2) ^ b : ℝ) : ℂ))))) =
        ∑ k : Fin K, ∑ m : Fin M,
          ((if Gcell k m = 0 then (0 : ℂ) else
            -((Real.pi * lam / K * (ρ m.succ ^ 2 - ρ m.castSucc ^ 2) : ℝ) : ℂ)) +
            A * T k m u) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      by_cases hg : Gcell k m = 0
      · simp [hg, T]
      · simp only [hg, ↓reduceIte, A, T]
        have hK_ne : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
        push_cast
        field_simp [hK_ne]
        ring
    simp only [α, Complex.ofReal_inv] at h_split_sum
    rw [h_split_sum]
    simp_rw [Finset.sum_add_distrib]
    congr 1
    · dsimp only [Bsum]
      rw [Finset.mul_sum, Complex.ofReal_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum, Complex.ofReal_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      split_ifs
      · simp
      · push_cast; ring
    · simp_rw [Finset.mul_sum]
  rw [← integral_const_mul]
  change (∫ u : ℝ, F u ∂μβ) = _
  rw [integral_congr_ae hF_ind, integral_indicator measurableSet_Ioi, integral_congr_ae h_ae,
    integral_add (integrable_const _) hint_sum, setIntegral_const, Complex.real_smul,
    integral_const_mul,
    integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun m _ ↦ hint_T k m]
  have h_push2 : ∀ k : Fin K, ∀ m : Fin M,
      (∫ u in Ioi (0 : ℝ), T k m u ∂μβ) =
        if Gcell k m = 0 then (0 : ℂ) else
          ((|Gcell k m| ^ (2 * α) : ℝ) : ℂ) *
            ∫ u in Ioi (0 : ℝ), ((u ^ α : ℝ) : ℂ) *
              (regularizedLowerGamma (-α)
                  (-Complex.I * (ω : ℂ) * (u : ℂ) * ((Gcell k m ^ 2 : ℝ) : ℂ) /
                    (((h ^ 2 + ρ m.castSucc ^ 2) ^ b : ℝ) : ℂ)) -
                regularizedLowerGamma (-α)
                  (-Complex.I * (ω : ℂ) * (u : ℂ) * ((Gcell k m ^ 2 : ℝ) : ℂ) /
                    (((h ^ 2 + ρ m.succ ^ 2) ^ b : ℝ) : ℂ))) ∂μβ := fun k m ↦ by
    by_cases hg : Gcell k m = 0
    · simp [T, hg]
    · simp only [T, hg, ↓reduceIte]
      exact integral_const_mul _ _
  have h_sum_swap :
      (∑ k : Fin K, ∫ u in Ioi (0 : ℝ), ∑ m : Fin M, T k m u ∂μβ) =
        ∑ k : Fin K, ∑ m : Fin M, ∫ u in Ioi (0 : ℝ), T k m u ∂μβ :=
    Finset.sum_congr rfl fun k _ ↦ integral_finsetSum _ fun m _ ↦ hint_T k m
  rw [h_sum_swap]
  simp_rw [h_push2]
  dsimp only [A, Bsum]
  simp only [α, Complex.ofReal_inv]
  congr 1
  push_cast
  ring

/-- Exact characteristic function identity (`CF.tex:44, 48`, repaired) for the cell-discretized
UcylA interference with nonnegative constant fading `|β|² = βSq ≥ 0` and arbitrary cell gains
`Gcell` (possibly vanishing on some cells). Sums are restricted strictly to active cells
`Gcell k m ≠ 0` so `regularizedLowerGamma (-(b⁻¹ : ℂ))` is never evaluated at `0`. -/
theorem charFun_losInterference_cellGrid_eq_psiUcylACell_of_nonneg {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {M_ppp : Ω → Measure (ℂ × ℝ)} {K M : ℕ} (hK : 0 < K)
    {lam b h βSq : ℝ} (hlam : 0 ≤ lam) (hb : 1 < b) (hh : h ≠ 0) (hβ : 0 ≤ βSq)
    {ρ : Fin (M + 1) → ℝ} (hρ0 : ρ 0 = 0) (hρ : StrictMono ρ)
    (Gcell : Fin K → Fin M → ℝ)
    (hP : IsPoissonRandomMeasure P M_ppp (planarMarkedIntensity lam (Measure.dirac βSq)))
    (ω : ℝ) :
    MeasureTheory.charFun
        (P.map (losInterference M_ppp b h (cellGridGain ρ Gcell)
          (ENNReal.ofReal (ρ (Fin.last M))))) ω =
      if ω = 0 ∨ βSq = 0 then 1 else
        Complex.exp
          (-((Real.pi * lam / K * ∑ k : Fin K, ∑ m : Fin M,
              if Gcell k m = 0 then 0 else ρ m.succ ^ 2 - ρ m.castSucc ^ 2 : ℝ) : ℂ)) *
          Complex.exp
            (-((Real.pi * lam / cAlpha b⁻¹ * |ω| ^ b⁻¹ : ℝ) : ℂ) *
              (1 - Complex.I * (Real.sign ω : ℂ) * (Real.tan (Real.pi * b⁻¹ / 2) : ℂ)) *
              (((βSq ^ b⁻¹ / K : ℝ) : ℂ) *
                ∑ k : Fin K, ∑ m : Fin M,
                  if Gcell k m = 0 then (0 : ℂ) else
                    ((|Gcell k m| ^ (2 * b⁻¹) : ℝ) : ℂ) *
                      (regularizedLowerGamma (-(b⁻¹ : ℂ))
                          (-Complex.I * (ω : ℂ) * (βSq : ℂ) * ((Gcell k m ^ 2 : ℝ) : ℂ) /
                            (((h ^ 2 + ρ m.castSucc ^ 2) ^ b : ℝ) : ℂ)) -
                        regularizedLowerGamma (-(b⁻¹ : ℂ))
                          (-Complex.I * (ω : ℂ) * (βSq : ℂ) * ((Gcell k m ^ 2 : ℝ) : ℂ) /
                            (((h ^ 2 + ρ m.succ ^ 2) ^ b : ℝ) : ℂ))))) := by
  let _ := hP.isProbabilityMeasure
  have hb0 : 0 < b := zero_lt_one.trans hb
  have hG_meas : Measurable (cellGridGain ρ Gcell) := measurable_cellGridGain ρ Gcell
  rcases eq_or_ne ω 0 with rfl | hω
  · rw [MeasureTheory.charFun_zero, measureReal_def, Measure.map_apply
      (measurable_losInterference hP.measurable b h hG_meas _) MeasurableSet.univ,
      Set.preimage_univ, measure_univ, ENNReal.toReal_one]
    simp
  · have hμβ : ∀ᵐ u ∂Measure.dirac βSq, 0 ≤ u := by
      rw [ae_dirac_iff (measurableSet_Ici : MeasurableSet (Ici (0 : ℝ)))]
      exact hβ
    rw [charFun_losInterference_cellGrid_eq_general_of_nonneg hK hlam hb hh hμβ hρ0 hρ Gcell hP hω]
    rcases eq_or_lt_of_le hβ with rfl | hβpos
    · have hreal0 : (Measure.dirac (0 : ℝ)).real (Ioi 0) = 0 := by
        simp [measureReal_def, Measure.dirac_apply' _ measurableSet_Ioi]
      have h_restr0 : (Measure.dirac (0 : ℝ)).restrict (Ioi (0 : ℝ)) = 0 := by
        rw [Measure.restrict_eq_zero]
        simp [Measure.dirac_apply' _ measurableSet_Ioi]
      simp [hω, hreal0, h_restr0]
    · have hreal1 : (Measure.dirac βSq).real (Ioi 0) = 1 := by
        simp [measureReal_def, Measure.dirac_apply' _ measurableSet_Ioi, hβpos]
      have hne : ¬ (ω = 0 ∨ βSq = 0) := by
        rintro (rfl | rfl)
        · exact hω rfl
        · exact hβpos.ne' rfl
      rw [ite_eq_right hne, hreal1, mul_one]
      congr 1
      have hdir : ∀ k : Fin K, ∀ m : Fin M,
          (∫ u in Ioi (0 : ℝ), ((u ^ b⁻¹ : ℝ) : ℂ) *
            (regularizedLowerGamma (-(b⁻¹ : ℂ))
                (-Complex.I * (ω : ℂ) * (u : ℂ) * ((Gcell k m ^ 2 : ℝ) : ℂ) /
                  (((h ^ 2 + ρ m.castSucc ^ 2) ^ b : ℝ) : ℂ)) -
              regularizedLowerGamma (-(b⁻¹ : ℂ))
                (-Complex.I * (ω : ℂ) * (u : ℂ) * ((Gcell k m ^ 2 : ℝ) : ℂ) /
                  (((h ^ 2 + ρ m.succ ^ 2) ^ b : ℝ) : ℂ))) ∂Measure.dirac βSq) =
            ((βSq ^ b⁻¹ : ℝ) : ℂ) *
              (regularizedLowerGamma (-(b⁻¹ : ℂ))
                  (-Complex.I * (ω : ℂ) * (βSq : ℂ) * ((Gcell k m ^ 2 : ℝ) : ℂ) /
                    (((h ^ 2 + ρ m.castSucc ^ 2) ^ b : ℝ) : ℂ)) -
                regularizedLowerGamma (-(b⁻¹ : ℂ))
                  (-Complex.I * (ω : ℂ) * (βSq : ℂ) * ((Gcell k m ^ 2 : ℝ) : ℂ) /
                    (((h ^ 2 + ρ m.succ ^ 2) ^ b : ℝ) : ℂ))) := fun k m ↦ by
        rw [← integral_indicator measurableSet_Ioi, integral_dirac,
          Set.indicator_of_mem (mem_Ioi.mpr hβpos)]
      simp_rw [hdir]
      congr 1
      rw [mul_assoc]
      congr 1
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
      split_ifs
      · simp
      · push_cast
        ring

end Papers.arxiv_2202_10363
