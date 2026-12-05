module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.Algebra
public import Mathlib.Topology.Instances.CantorSet
public import Papers.arxiv_2201_07405.Basic

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Pöschel's Limit-Periodic Banach Algebra and Distal Sequences

Formalization of Pöschel's limit-periodic sequence Banach algebra `𝔏`, the dyadic-periodic
subalgebra `𝒫`, Pöschel's characteristic sets `A_v`, and the two limit-periodic distal sequences
`d''` and `d'''` whose range closures are `[0, 1]` and the ternary Cantor set of Lebesgue measure
zero.

## Main declarations

- **Dyadic-periodic and limit-periodic sequence algebras (`𝒫` and `𝔏`)**:
  `Papers.arxiv_2201_07405.IsDyadicPeriodic`,
  `Papers.arxiv_2201_07405.dyadicPeriodicSubalgebra`,
  `Papers.arxiv_2201_07405.limitPeriodicSubalgebra`, `Papers.arxiv_2201_07405.LimitPeriodicSeq`,
  `Papers.arxiv_2201_07405.instTransInvSeqBanachAlgebraLimitPeriodicSeq`,
  `Papers.arxiv_2201_07405.inv_mem_limitPeriodicSubalgebra_of_lower_bound`,
  `Papers.arxiv_2201_07405.exists_limitPeriodicSubalgebra_witnesses_fin1`.
- **Pöschel's characteristic sets and sequences (`A_v`, `d''`, `d'''`)**:
  `Papers.arxiv_2201_07405.poschelSet`, `Papers.arxiv_2201_07405.mem_poschelSet_iff_emod`,
  `Papers.arxiv_2201_07405.poschelChar`, `Papers.arxiv_2201_07405.poschelDenseSeq`,
  `Papers.arxiv_2201_07405.poschelCantorSeq`,
  `Papers.arxiv_2201_07405.poschelDenseSeq_mem_limitPeriodic`,
  `Papers.arxiv_2201_07405.poschelCantorSeq_mem_limitPeriodic`.
- **Distality of `d''` and `d'''`**:
  `Papers.arxiv_2201_07405.isDistalSeq_poschelDenseSeq`,
  `Papers.arxiv_2201_07405.isDistalSeq_poschelCantorSeq`,
  `Papers.arxiv_2201_07405.isDistalSeq_poschelDenseSeq_common`,
  `Papers.arxiv_2201_07405.isDistalSeq_poschelCantorSeq_common`.
- **Range closures and Lebesgue measure**:
  `Papers.arxiv_2201_07405.closure_range_poschelDenseSeq`,
  `Papers.arxiv_2201_07405.closure_range_poschelCantorSeq`,
  `Papers.arxiv_2201_07405.volume_cantorSet`.

## Source correspondence

- `main.tex`:
  - Section 2.6, Example 2.5 and Corollary 2.6 (lines 473–511):
    `IsDyadicPeriodic`, `dyadicPeriodicSubalgebra`, `limitPeriodicSubalgebra`,
    `LimitPeriodicSeq`, `instTransInvSeqBanachAlgebraLimitPeriodicSeq`,
    `poschelSet`, `poschelChar`, `poschelDenseSeq`, `poschelCantorSeq`,
    `poschelDenseSeq_mem_limitPeriodic`, `poschelCantorSeq_mem_limitPeriodic`,
    `isDistalSeq_poschelDenseSeq`, `isDistalSeq_poschelCantorSeq`,
    `isDistalSeq_poschelDenseSeq_common`, `isDistalSeq_poschelCantorSeq_common`,
    `closure_range_poschelDenseSeq`, `closure_range_poschelCantorSeq`, `volume_cantorSet`.
-/

@[expose] public section

open scoped BoundedContinuousFunction
open MeasureTheory

namespace Papers.arxiv_2201_07405

/-! ### 1. Dyadic-periodic sequences `𝒫` and the limit-periodic Banach algebra `𝔏` -/

section LimitPeriodicAlgebra

/-- A sequence `a : (Fin d → ℤ) → ℂ` is dyadic-periodic (`a ∈ 𝒫`) if there exists `n : ℕ` such
that `a` is invariant under shifts in `2^n ℤ^d`. -/
def IsDyadicPeriodic {d : ℕ} (a : (Fin d → ℤ) → ℂ) : Prop :=
  ∃ n : ℕ, ∀ i j : Fin d → ℤ, (∀ v : Fin d, (2 ^ n : ℤ) ∣ i v - j v) → a i = a j

theorem isDyadicPeriodic_def {d : ℕ} (a : (Fin d → ℤ) → ℂ) :
    IsDyadicPeriodic a =
      ∃ n : ℕ, ∀ i j : Fin d → ℤ, (∀ v : Fin d, (2 ^ n : ℤ) ∣ i v - j v) → a i = a j := rfl

@[simp, grind =] theorem isDyadicPeriodic_iff {d : ℕ} (a : (Fin d → ℤ) → ℂ) :
    IsDyadicPeriodic a ↔
      ∃ n : ℕ, ∀ i j : Fin d → ℤ, (∀ v : Fin d, (2 ^ n : ℤ) ∣ i v - j v) → a i = a j := Iff.rfl

private lemma dvd_two_pow_of_le {m n : ℕ} {x : ℤ} (hmn : m ≤ n) (h : (2 ^ n : ℤ) ∣ x) :
    (2 ^ m : ℤ) ∣ x :=
  dvd_trans (pow_dvd_pow (2 : ℤ) hmn) h

theorem isDyadicPeriodic_const {d : ℕ} (c : ℂ) :
    IsDyadicPeriodic (fun _ : Fin d → ℤ ↦ c) :=
  ⟨0, fun _ _ _ ↦ rfl⟩

theorem IsDyadicPeriodic.add {d : ℕ} {a b : (Fin d → ℤ) → ℂ}
    (ha : IsDyadicPeriodic a) (hb : IsDyadicPeriodic b) : IsDyadicPeriodic (a + b) := by
  obtain ⟨m, hm⟩ := ha; obtain ⟨n, hn⟩ := hb
  refine ⟨max m n, fun i j hij ↦ ?_⟩
  simp only [Pi.add_apply]
  rw [hm i j fun v ↦ dvd_two_pow_of_le (le_max_left m n) (hij v),
    hn i j fun v ↦ dvd_two_pow_of_le (le_max_right m n) (hij v)]

theorem IsDyadicPeriodic.neg {d : ℕ} {a : (Fin d → ℤ) → ℂ} (ha : IsDyadicPeriodic a) :
    IsDyadicPeriodic (-a) :=
  let ⟨n, hn⟩ := ha; ⟨n, fun i j hij ↦ by simp only [Pi.neg_apply]; rw [hn i j hij]⟩

theorem IsDyadicPeriodic.sub {d : ℕ} {a b : (Fin d → ℤ) → ℂ}
    (ha : IsDyadicPeriodic a) (hb : IsDyadicPeriodic b) : IsDyadicPeriodic (a - b) := by
  rw [sub_eq_add_neg]; exact ha.add hb.neg

theorem IsDyadicPeriodic.mul {d : ℕ} {a b : (Fin d → ℤ) → ℂ}
    (ha : IsDyadicPeriodic a) (hb : IsDyadicPeriodic b) : IsDyadicPeriodic (a * b) := by
  obtain ⟨m, hm⟩ := ha; obtain ⟨n, hn⟩ := hb
  refine ⟨max m n, fun i j hij ↦ ?_⟩
  simp only [Pi.mul_apply]
  rw [hm i j fun v ↦ dvd_two_pow_of_le (le_max_left m n) (hij v),
    hn i j fun v ↦ dvd_two_pow_of_le (le_max_right m n) (hij v)]

theorem IsDyadicPeriodic.smul {d : ℕ} (c : ℂ) {a : (Fin d → ℤ) → ℂ} (ha : IsDyadicPeriodic a) :
    IsDyadicPeriodic (c • a) :=
  let ⟨n, hn⟩ := ha; ⟨n, fun i j hij ↦ by simp only [Pi.smul_apply]; rw [hn i j hij]⟩

theorem IsDyadicPeriodic.shift {d : ℕ} (j : Fin d → ℤ) {a : (Fin d → ℤ) → ℂ}
    (ha : IsDyadicPeriodic a) : IsDyadicPeriodic (fun i ↦ a (i - j)) :=
  let ⟨n, hn⟩ := ha
  ⟨n, fun i₁ i₂ h ↦ hn (i₁ - j) (i₂ - j) fun v ↦ by
    simpa only [Pi.sub_apply, sub_sub_sub_cancel_right] using h v⟩

theorem IsDyadicPeriodic.inv {d : ℕ} {a : (Fin d → ℤ) → ℂ} (ha : IsDyadicPeriodic a) :
    IsDyadicPeriodic (fun i ↦ (a i)⁻¹) :=
  let ⟨n, hn⟩ := ha; ⟨n, fun i j hij ↦ congrArg Inv.inv (hn i j hij)⟩

/-- Every dyadic-periodic sequence takes only finitely many values and is therefore bounded. -/
theorem IsDyadicPeriodic.exists_bound {d : ℕ} {a : (Fin d → ℤ) → ℂ} (ha : IsDyadicPeriodic a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i : Fin d → ℤ, ‖a i‖ ≤ C := by
  obtain ⟨n, hn⟩ := ha
  let S : Finset (Fin d → ℤ) :=
    Fintype.piFinset fun _ : Fin d ↦ Finset.Ico (0 : ℤ) (2 ^ n : ℤ)
  have hS_ne : S.Nonempty :=
    ⟨0, Fintype.mem_piFinset.mpr fun _ ↦ Finset.mem_Ico.mpr ⟨le_rfl, by positivity⟩⟩
  refine ⟨S.sup' hS_ne (fun r ↦ ‖a r‖), le_trans (norm_nonneg _)
    (Finset.le_sup' (fun r ↦ ‖a r‖) hS_ne.choose_spec), fun i ↦ ?_⟩
  let r : Fin d → ℤ := fun v ↦ i v % (2 ^ n : ℤ)
  have hr_mem : r ∈ S := Fintype.mem_piFinset.mpr fun v ↦ Finset.mem_Ico.mpr
    ⟨Int.emod_nonneg _ (by positivity : (2 ^ n : ℤ) ≠ 0), Int.emod_lt_of_pos _ (by positivity)⟩
  have hEq : a i = a r := hn i r fun v ↦
    ⟨i v / (2 ^ n : ℤ), by dsimp only [r]; linarith [Int.mul_ediv_add_emod (i v) (2 ^ n : ℤ)]⟩
  rw [hEq]; exact Finset.le_sup' (fun x ↦ ‖a x‖) hr_mem

/-- Lift a dyadic-periodic sequence to a bounded continuous function on `Fin d → ℤ`. -/
noncomputable def IsDyadicPeriodic.toBCF {d : ℕ} {a : (Fin d → ℤ) → ℂ} (ha : IsDyadicPeriodic a) :
    (Fin d → ℤ) →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup a continuous_of_discreteTopology
    ha.exists_bound.choose ha.exists_bound.choose_spec.2

@[simp, grind =] theorem IsDyadicPeriodic.toBCF_apply {d : ℕ} {a : (Fin d → ℤ) → ℂ}
    (ha : IsDyadicPeriodic a) (i : Fin d → ℤ) : ha.toBCF i = a i := rfl

/-- The complex subalgebra `𝒫` of dyadic-periodic bounded sequences on `Fin d → ℤ`. -/
def dyadicPeriodicSubalgebra (d : ℕ) : Subalgebra ℂ ((Fin d → ℤ) →ᵇ ℂ) where
  carrier := {f : (Fin d → ℤ) →ᵇ ℂ | IsDyadicPeriodic f}
  mul_mem' ha hb := ha.mul hb
  one_mem' := isDyadicPeriodic_const 1
  add_mem' ha hb := ha.add hb
  zero_mem' := isDyadicPeriodic_const 0
  algebraMap_mem' c := isDyadicPeriodic_const c

theorem dyadicPeriodicSubalgebra_def (d : ℕ) :
    (dyadicPeriodicSubalgebra d : Set ((Fin d → ℤ) →ᵇ ℂ)) =
      {f : (Fin d → ℤ) →ᵇ ℂ | IsDyadicPeriodic f} := rfl

@[simp, grind =] theorem mem_dyadicPeriodicSubalgebra_iff {d : ℕ} {f : (Fin d → ℤ) →ᵇ ℂ} :
    f ∈ dyadicPeriodicSubalgebra d ↔ IsDyadicPeriodic f := Iff.rfl

/-- Pöschel's limit-periodic Banach algebra `𝔏`, defined as the uniform (`ℓ^∞`) closure of `𝒫`. -/
noncomputable def limitPeriodicSubalgebra (d : ℕ) : Subalgebra ℂ ((Fin d → ℤ) →ᵇ ℂ) :=
  (dyadicPeriodicSubalgebra d).topologicalClosure

theorem limitPeriodicSubalgebra_def (d : ℕ) :
    limitPeriodicSubalgebra d = (dyadicPeriodicSubalgebra d).topologicalClosure := rfl

theorem mem_limitPeriodicSubalgebra_iff {d : ℕ} {f : (Fin d → ℤ) →ᵇ ℂ} :
    f ∈ limitPeriodicSubalgebra d ↔ f ∈ closure (dyadicPeriodicSubalgebra d : Set _) := Iff.rfl

theorem isClosed_limitPeriodicSubalgebra (d : ℕ) :
    IsClosed (limitPeriodicSubalgebra d : Set ((Fin d → ℤ) →ᵇ ℂ)) :=
  (dyadicPeriodicSubalgebra d).isClosed_topologicalClosure

/-- Carrier type of Pöschel's limit-periodic Banach algebra `𝔏` on `Fin d → ℤ`. -/
noncomputable abbrev LimitPeriodicSeq (d : ℕ) := limitPeriodicSubalgebra d

/-- Pöschel's limit-periodic algebra `LimitPeriodicSeq d` is complete as a closed subalgebra. -/
noncomputable instance instCompleteSpaceLimitPeriodicSeq (d : ℕ) :
    CompleteSpace (LimitPeriodicSeq d) :=
  (isClosed_limitPeriodicSubalgebra d).completeSpace_coe

/-- Translation invariance of `dyadicPeriodicSubalgebra d` under shifts `σ_j`. -/
theorem shift_mem_dyadicPeriodicSubalgebra {d : ℕ} (j : Fin d → ℤ) {f : (Fin d → ℤ) →ᵇ ℂ}
    (hf : f ∈ dyadicPeriodicSubalgebra d) :
    TransInvSeqBanachAlgebra.shift j f ∈ dyadicPeriodicSubalgebra d :=
  hf.shift j

/-- Translation invariance of `limitPeriodicSubalgebra d` under shifts `σ_j`. -/
theorem shift_mem_limitPeriodicSubalgebra {d : ℕ} (j : Fin d → ℤ) {f : (Fin d → ℤ) →ᵇ ℂ}
    (hf : f ∈ limitPeriodicSubalgebra d) :
    TransInvSeqBanachAlgebra.shift j f ∈ limitPeriodicSubalgebra d := by
  have hcont : Continuous (fun g : (Fin d → ℤ) →ᵇ ℂ ↦ TransInvSeqBanachAlgebra.shift j g) := by
    refine Isometry.continuous (isometry_iff_dist_eq.mpr fun g₁ g₂ ↦ ?_)
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, norm_shift_eq]
  have hmem : TransInvSeqBanachAlgebra.shift j f ∈
      closure ((fun g : (Fin d → ℤ) →ᵇ ℂ ↦ TransInvSeqBanachAlgebra.shift j g) ''
        (dyadicPeriodicSubalgebra d : Set _)) :=
    image_closure_subset_closure_image hcont ⟨f, hf, rfl⟩
  refine closure_mono ?_ hmem
  rintro _ ⟨g, hg, rfl⟩
  exact shift_mem_dyadicPeriodicSubalgebra j hg

/-- Pöschel's limit-periodic algebra `𝔏` is a translation-invariant sequence Banach algebra. -/
noncomputable instance instTransInvSeqBanachAlgebraLimitPeriodicSeq (d : ℕ) :
    TransInvSeqBanachAlgebra d (LimitPeriodicSeq d) where
  toSeq := (TransInvSeqBanachAlgebra.toSeq (d := d) (B := (Fin d → ℤ) →ᵇ ℂ)).comp
    (limitPeriodicSubalgebra d).val
  toSeq_inj h := Subtype.ext (TransInvSeqBanachAlgebra.toSeq_inj h)
  shift j :=
    { toFun := fun a ↦ ⟨TransInvSeqBanachAlgebra.shift j a.1,
        shift_mem_limitPeriodicSubalgebra j a.2⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
      commutes' := fun c ↦ Subtype.ext ((TransInvSeqBanachAlgebra.shift j).commutes c) }
  toSeq_shift j a i := TransInvSeqBanachAlgebra.toSeq_shift j a.1 i
  norm_shift j a := TransInvSeqBanachAlgebra.norm_shift j a.1

@[simp, grind =] theorem toSeq_limitPeriodicSeq_apply {d : ℕ} (a : LimitPeriodicSeq d)
    (i : Fin d → ℤ) : TransInvSeqBanachAlgebra.toSeq a i = a.1 i := rfl

/-- If `a ∈ 𝔏` is bounded away from zero by `c > 0`, then its pointwise reciprocal lies in `𝔏`
with `ℓ^∞` norm at most `c⁻¹`. -/
theorem inv_mem_limitPeriodicSubalgebra_of_lower_bound {d : ℕ} {a : (Fin d → ℤ) →ᵇ ℂ}
    (ha : a ∈ limitPeriodicSubalgebra d) {c : ℝ} (hc : 0 < c)
    (hlow : ∀ i : Fin d → ℤ, c ≤ ‖a i‖) :
    ∃ b : (Fin d → ℤ) →ᵇ ℂ, b ∈ limitPeriodicSubalgebra d ∧
      (∀ i : Fin d → ℤ, b i = (a i)⁻¹) ∧ ‖b‖ ≤ c⁻¹ := by
  let b : (Fin d → ℤ) →ᵇ ℂ :=
    BoundedContinuousFunction.ofNormedAddCommGroup (fun i ↦ (a i)⁻¹)
      continuous_of_discreteTopology c⁻¹ fun i ↦ by
        rw [norm_inv]; exact inv_anti₀ hc (hlow i)
  have hb_norm : ‖b‖ ≤ c⁻¹ := (BoundedContinuousFunction.norm_le (inv_nonneg.mpr hc.le)).mpr
    fun i ↦ by change ‖(a i)⁻¹‖ ≤ c⁻¹; rw [norm_inv]; exact inv_anti₀ hc (hlow i)
  refine ⟨b, ?_, fun _ ↦ rfl, hb_norm⟩
  rw [mem_limitPeriodicSubalgebra_iff, Metric.mem_closure_iff]
  intro ε hε
  let δ : ℝ := min (c / 2) (c ^ 2 * ε / 4)
  obtain ⟨p, hp, hdist⟩ := Metric.mem_closure_iff.mp ha δ (lt_min (by positivity) (by positivity))
  have hp_low : ∀ i : Fin d → ℤ, c / 2 ≤ ‖p i‖ := fun i ↦ by
    have hdiff : ‖a i - p i‖ < c / 2 := calc
      ‖a i - p i‖ ≤ ‖a - p‖ := (a - p).norm_coe_le_norm i
      _ = dist a p := (dist_eq_norm a p).symm
      _ < δ := hdist
      _ ≤ c / 2 := min_le_left _ _
    linarith [norm_sub_norm_le (a i) (p i), hlow i]
  have hp_inv : IsDyadicPeriodic (fun i ↦ (p i)⁻¹) := (mem_dyadicPeriodicSubalgebra_iff.mp hp).inv
  refine ⟨hp_inv.toBCF, hp_inv, ?_⟩
  rw [dist_eq_norm]
  have hle : ‖b - hp_inv.toBCF‖ ≤ c ^ 2 * ε / 4 / (c * (c / 2)) := by
    refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun i ↦ ?_
    change ‖(a i)⁻¹ - (p i)⁻¹‖ ≤ _
    have hai : a i ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hc (hlow i))
    have hpi : p i ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (hp_low i))
    rw [show (a i)⁻¹ - (p i)⁻¹ = (p i - a i) / (a i * p i) by field_simp, norm_div, norm_mul,
      norm_sub_rev]
    have hnum : ‖a i - p i‖ ≤ c ^ 2 * ε / 4 :=
      ((a - p).norm_coe_le_norm i).trans
        (by rw [← dist_eq_norm a p]; exact hdist.le.trans (min_le_right _ _))
    exact div_le_div₀ (by positivity) hnum (by positivity)
      (mul_le_mul (hlow i) (hp_low i) (by positivity) (norm_nonneg _))
  have heq : c ^ 2 * ε / 4 / (c * (c / 2)) = ε / 2 := by field_simp; ring
  linarith

/-- `[Nontrivial]` separation witnesses for `𝒫` and `𝔏` in dimension `d = 1`:
the `2`-periodic sequence `i ↦ (-1)^(i 0)` lies in `𝒫 ⊆ 𝔏`, while the indicator of `{0}` does
not lie in `𝔏`. -/
theorem exists_limitPeriodicSubalgebra_witnesses_fin1 :
    (∃ f : (Fin 1 → ℤ) →ᵇ ℂ, f ∈ limitPeriodicSubalgebra 1 ∧ f 0 ≠ f (fun _ ↦ 1)) ∧
    (∃ g : (Fin 1 → ℤ) →ᵇ ℂ, g ∉ limitPeriodicSubalgebra 1) := by
  let alt : (Fin 1 → ℤ) → ℂ := fun i ↦ if Even (i 0) then 1 else -1
  have halt : IsDyadicPeriodic alt := by
    refine ⟨1, fun i j hij ↦ ?_⟩
    obtain ⟨k, hk⟩ := show (2 : ℤ) ∣ i 0 - j 0 by simpa using hij 0
    have hev : Even (i 0) ↔ Even (j 0) :=
      ⟨fun ⟨m, hm⟩ ↦ ⟨m - k, by linarith⟩, fun ⟨m, hm⟩ ↦ ⟨m + k, by linarith⟩⟩
    simp only [alt, hev]
  let delta0 : (Fin 1 → ℤ) →ᵇ ℂ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun i : Fin 1 → ℤ ↦ if i = 0 then (1 : ℂ) else 0)
    continuous_of_discreteTopology 1 fun i ↦ by split_ifs <;> simp
  refine ⟨⟨halt.toBCF, Subalgebra.le_topologicalClosure _ halt, ?_⟩, ⟨delta0, fun hmem ↦ ?_⟩⟩
  · change alt 0 ≠ alt (fun _ ↦ 1)
    simp only [alt, Pi.zero_apply, Even.zero, ↓reduceIte, Int.not_even_one]; norm_num
  · obtain ⟨p, hp, hdist⟩ := Metric.mem_closure_iff.mp hmem (1 / 2) (by norm_num)
    obtain ⟨n, hn⟩ := mem_dyadicPeriodicSubalgebra_iff.mp hp
    let j : Fin 1 → ℤ := fun _ ↦ (2 ^ n : ℤ)
    have hp_eq : p j = p 0 := hn j 0 fun v ↦ by simp [j]
    have hj_ne : j ≠ 0 := fun h0 ↦
      pow_ne_zero n (by norm_num : (2 : ℤ) ≠ 0) (congrFun h0 0)
    have hpt : ∀ x, ‖delta0 x - p x‖ < 1 / 2 := fun x ↦ by
      have hle : ‖delta0 x - p x‖ ≤ ‖delta0 - p‖ := (delta0 - p).norm_coe_le_norm x
      rw [← dist_eq_norm delta0 p] at hle; exact lt_of_le_of_lt hle hdist
    have h0 := hpt 0; have hj := hpt j
    rw [show delta0 0 = 1 by simp [delta0]] at h0
    rw [show delta0 j = 0 by simp [delta0, hj_ne], hp_eq, zero_sub, norm_neg] at hj
    have h1 : (1 : ℝ) ≤ ‖(1 : ℂ) - p 0‖ + ‖p 0‖ := by simpa using norm_add_le ((1 : ℂ) - p 0) (p 0)
    linarith

end LimitPeriodicAlgebra

/-! ### 2. Pöschel's characteristic sets `A_v` and limit-periodic sequences `d''`, `d'''` -/

section PoschelSequences

/-- Pöschel's dyadic set `A_v ⊆ ℤ` (`v ≥ 1`): union of `[n 2^v, n 2^v + 2^{v-1})` when `v` is
even, and `[n 2^v + 2^{v-1}, n 2^v + 2^v)` when `v` is odd (`∅` for `v = 0`). -/
def poschelSet (v : ℕ) : Set ℤ :=
  if v = 0 then ∅
  else if Even v then
    ⋃ n : ℤ, Set.Ico (n * (2 ^ v : ℤ)) (n * (2 ^ v : ℤ) + (2 ^ (v - 1) : ℤ))
  else
    ⋃ n : ℤ, Set.Ico (n * (2 ^ v : ℤ) + (2 ^ (v - 1) : ℤ)) (n * (2 ^ v : ℤ) + (2 ^ v : ℤ))

theorem poschelSet_def (v : ℕ) :
    poschelSet v =
      if v = 0 then ∅
      else if Even v then
        ⋃ n : ℤ, Set.Ico (n * (2 ^ v : ℤ)) (n * (2 ^ v : ℤ) + (2 ^ (v - 1) : ℤ))
      else
        ⋃ n : ℤ, Set.Ico (n * (2 ^ v : ℤ) + (2 ^ (v - 1) : ℤ))
          (n * (2 ^ v : ℤ) + (2 ^ v : ℤ)) := rfl

@[simp, grind =] theorem poschelSet_zero : poschelSet 0 = ∅ := rfl

/-- Remainder characterization of `poschelSet v` for `1 ≤ v`: membership depends only on
`m % 2^v` relative to `2^(v-1)`. -/
theorem mem_poschelSet_iff_emod {v : ℕ} (hv : 1 ≤ v) (m : ℤ) :
    m ∈ poschelSet v ↔
      if Even v then m % (2 ^ v : ℤ) < (2 ^ (v - 1) : ℤ)
      else (2 ^ (v - 1) : ℤ) ≤ m % (2 ^ v : ℤ) := by
  have hv0 : v ≠ 0 := Nat.one_le_iff_ne_zero.mp hv
  have hpow_pos : (0 : ℤ) < 2 ^ v := by positivity
  have hpow_half : (2 ^ v : ℤ) = 2 * (2 ^ (v - 1) : ℤ) := by
    obtain ⟨w, rfl⟩ := Nat.exists_eq_add_of_le' hv
    simp [pow_succ]; ring
  have hrem0 : 0 ≤ m % (2 ^ v : ℤ) := Int.emod_nonneg m hpow_pos.ne'
  have hrem_lt : m % (2 ^ v : ℤ) < (2 ^ v : ℤ) := Int.emod_lt_of_pos m hpow_pos
  have hdiv : (m / (2 ^ v : ℤ)) * (2 ^ v : ℤ) + m % (2 ^ v : ℤ) = m := by
    linarith [Int.mul_ediv_add_emod m (2 ^ v : ℤ)]
  have hq_uniq : ∀ n : ℤ, n * (2 ^ v : ℤ) ≤ m → m < (n + 1) * (2 ^ v : ℤ) →
      m / (2 ^ v : ℤ) = n := fun n hlo hhi ↦ by nlinarith
  simp only [poschelSet_def, hv0, ↓reduceIte]
  by_cases hev : Even v
  · simp only [hev, ↓reduceIte, Set.mem_iUnion, Set.mem_Ico]
    refine ⟨?_, fun hlt ↦ ⟨m / (2 ^ v : ℤ), by linarith, by linarith⟩⟩
    rintro ⟨n, hlo, hhi⟩
    have hqn := hq_uniq n hlo (by linarith); rw [hqn] at hdiv; linarith
  · simp only [hev, ↓reduceIte, Set.mem_iUnion, Set.mem_Ico]
    refine ⟨?_, fun hge ↦ ⟨m / (2 ^ v : ℤ), by linarith, by linarith⟩⟩
    rintro ⟨n, hlo, hhi⟩
    have hhalf_nn : (0 : ℤ) ≤ (2 ^ (v - 1) : ℤ) := by positivity
    have hqn := hq_uniq n (by linarith) (by linarith); rw [hqn] at hdiv; linarith

/-- Parity-quotient characterization of `poschelSet (v + 1)`: membership is determined by the
parity of `⌊m / 2^v⌋` (even when `v` is odd, odd when `v` is even). -/
theorem mem_poschelSet_succ_iff_ediv_emod (v : ℕ) (m : ℤ) :
    m ∈ poschelSet (v + 1) ↔
      if Even v then (m / (2 ^ v : ℤ)) % 2 = 1 else (m / (2 ^ v : ℤ)) % 2 = 0 := by
  rw [mem_poschelSet_iff_emod (Nat.succ_pos v) m]
  have hpow : (2 ^ (v + 1) : ℤ) = (2 ^ v : ℤ) * 2 := by rw [pow_succ]
  have h2v : (0 : ℤ) < 2 ^ v := by positivity
  have hmod_eq : m % ((2 ^ v : ℤ) * 2) =
      (m / (2 ^ v : ℤ) % 2) * (2 ^ v : ℤ) + m % (2 ^ v : ℤ) := by
    have h1 := Int.mul_ediv_add_emod m (2 ^ v : ℤ)
    have h2 := Int.mul_ediv_add_emod (m / (2 ^ v : ℤ)) 2
    have h3 : m = ((2 ^ v : ℤ) * 2) * (m / (2 ^ v : ℤ) / 2) +
        ((m / (2 ^ v : ℤ) % 2) * (2 ^ v : ℤ) + m % (2 ^ v : ℤ)) := by
      have hmul : (2 ^ v : ℤ) * (m / (2 ^ v : ℤ)) =
          (2 ^ v : ℤ) * (2 * (m / (2 ^ v : ℤ) / 2) + m / (2 ^ v : ℤ) % 2) := by rw [h2]
      linarith
    have hrem_lo : 0 ≤ (m / (2 ^ v : ℤ) % 2) * (2 ^ v : ℤ) + m % (2 ^ v : ℤ) := by
      have ha : 0 ≤ m / (2 ^ v : ℤ) % 2 := Int.emod_nonneg _ (by norm_num)
      have hb : 0 ≤ m % (2 ^ v : ℤ) := Int.emod_nonneg _ h2v.ne'
      nlinarith
    have hrem_hi : (m / (2 ^ v : ℤ) % 2) * (2 ^ v : ℤ) + m % (2 ^ v : ℤ) < (2 ^ v : ℤ) * 2 := by
      have ha : m / (2 ^ v : ℤ) % 2 ≤ 1 := by omega
      have hb : m % (2 ^ v : ℤ) < (2 ^ v : ℤ) := Int.emod_lt_of_pos _ h2v
      nlinarith
    conv_lhs => rw [h3]
    rw [Int.mul_add_emod_self_left, Int.emod_eq_of_lt hrem_lo hrem_hi]
  have hbit : m / (2 ^ v : ℤ) % 2 = 0 ∨ m / (2 ^ v : ℤ) % 2 = 1 := by omega
  have hrm0 : 0 ≤ m % (2 ^ v : ℤ) := Int.emod_nonneg _ h2v.ne'
  have hrm1 : m % (2 ^ v : ℤ) < (2 ^ v : ℤ) := Int.emod_lt_of_pos _ h2v
  have hev_iff : Even (v + 1) ↔ ¬ Even v := Nat.even_add_one
  simp only [hpow, hmod_eq, hev_iff, Nat.succ_sub_one]
  by_cases hev : Even v
  · simp only [hev, not_true_eq_false, ↓reduceIte]
    rcases hbit with hbit0 | hbit1
    · simp only [hbit0, zero_mul, zero_add, zero_ne_one, iff_false, not_le]; exact hrm1
    · simp only [hbit1, one_mul, iff_true]; linarith
  · simp only [hev, not_false_eq_true, ↓reduceIte]
    rcases hbit with hbit0 | hbit1
    · simp only [hbit0, zero_mul, zero_add, iff_true]; exact hrm1
    · simp only [hbit1, one_mul, one_ne_zero, iff_false, not_lt]; linarith

/-- Characteristic function `χ_{A_v} : ℤ → ℝ` taking values in `{0, 1}`. -/
noncomputable def poschelChar (v : ℕ) (m : ℤ) : ℝ := by
  classical
  exact if m ∈ poschelSet v then 1 else 0

theorem poschelChar_def (v : ℕ) (m : ℤ) :
    poschelChar v m = @ite ℝ (m ∈ poschelSet v) (Classical.propDecidable _) 1 0 := rfl

theorem poschelChar_eq_one_iff (v : ℕ) (m : ℤ) : poschelChar v m = 1 ↔ m ∈ poschelSet v := by
  classical
  rw [poschelChar_def]; split_ifs <;> simp_all

theorem poschelChar_eq_zero_iff (v : ℕ) (m : ℤ) : poschelChar v m = 0 ↔ m ∉ poschelSet v := by
  classical
  rw [poschelChar_def]; split_ifs <;> simp_all

theorem poschelChar_nonneg (v : ℕ) (m : ℤ) : 0 ≤ poschelChar v m := by
  classical
  rw [poschelChar_def]; split_ifs <;> norm_num

theorem poschelChar_le_one (v : ℕ) (m : ℤ) : poschelChar v m ≤ 1 := by
  classical
  rw [poschelChar_def]; split_ifs <;> norm_num

theorem poschelChar_eq_zero_or_one (v : ℕ) (m : ℤ) :
    poschelChar v m = 0 ∨ poschelChar v m = 1 := by
  classical
  rw [poschelChar_def]; split_ifs <;> simp

/-- Periodicity of `poschelChar v`: `m ≡ m' [ZMOD 2^v]` implies `χ_{A_v}(m) = χ_{A_v}(m')`. -/
theorem poschelChar_eq_of_dvd {v : ℕ} {m m' : ℤ} (h : (2 ^ v : ℤ) ∣ m - m') :
    poschelChar v m = poschelChar v m' := by
  by_cases hv : v = 0
  · subst hv; simp [poschelChar_def]
  · have hv1 : 1 ≤ v := Nat.one_le_iff_ne_zero.mpr hv
    have hmod : m % (2 ^ v : ℤ) = m' % (2 ^ v : ℤ) := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
      (Int.emod_eq_zero_of_dvd h)
    have hiff : m ∈ poschelSet v ↔ m' ∈ poschelSet v := by
      rw [mem_poschelSet_iff_emod hv1 m, mem_poschelSet_iff_emod hv1 m', hmod]
    classical
    simp only [poschelChar_def, hiff]

/-- Opposite values under an odd multiple of `2^v`: if `2^v ∣ k` and `¬ 2^(v+1) ∣ k`, then
`χ_{A_{v+1}}(m) + χ_{A_{v+1}}(m - k) = 1`. -/
theorem poschelChar_succ_add_sub_eq_one {v : ℕ} {m k : ℤ}
    (hdvd : (2 ^ v : ℤ) ∣ k) (hndvd : ¬ (2 ^ (v + 1) : ℤ) ∣ k) :
    poschelChar (v + 1) m + poschelChar (v + 1) (m - k) = 1 := by
  obtain ⟨q, rfl⟩ := hdvd
  have hq_odd : ¬ (2 : ℤ) ∣ q := fun ⟨r, hr⟩ ↦ hndvd ⟨r, by rw [hr, pow_succ]; ring⟩
  have hdiv : (m - (2 ^ v : ℤ) * q) / (2 ^ v : ℤ) = m / (2 ^ v : ℤ) - q := by
    have h2v : (2 ^ v : ℤ) ≠ 0 := by positivity
    rw [show m - (2 ^ v : ℤ) * q = m + (-q) * (2 ^ v : ℤ) by ring,
      Int.add_mul_ediv_right _ _ h2v]
    ring
  have hpar : (m / (2 ^ v : ℤ) - q) % 2 ≠ (m / (2 ^ v : ℤ)) % 2 := by omega
  have hmem_iff : m - (2 ^ v : ℤ) * q ∈ poschelSet (v + 1) ↔ m ∉ poschelSet (v + 1) := by
    rw [mem_poschelSet_succ_iff_ediv_emod, mem_poschelSet_succ_iff_ediv_emod, hdiv]
    by_cases hev : Even v <;> simp only [hev, ↓reduceIte] <;> omega
  classical
  simp only [poschelChar_def, hmem_iff]
  by_cases hm : m ∈ poschelSet (v + 1) <;> simp [hm]

/-- Pöschel's first limit-periodic distal sequence `d''` (dense in `[0, 1]`). -/
noncomputable def poschelDenseSeq {d : ℕ} (i : Fin d → ℤ) : ℝ :=
  ∑' v : ℕ, ∑ u : Fin d, poschelChar (v + 1) (i u) * (2 : ℝ) ^ (-((v * d + u.val + 1 : ℕ) : ℤ))

/-- Pöschel's second limit-periodic distal sequence `d'''` (dense in the ternary Cantor set). -/
noncomputable def poschelCantorSeq {d : ℕ} (i : Fin d → ℤ) : ℝ :=
  2 * ∑' v : ℕ, ∑ u : Fin d, poschelChar (v + 1) (i u) * (3 : ℝ) ^ (-((v * d + u.val + 1 : ℕ) : ℤ))

theorem poschelDenseSeq_def {d : ℕ} (i : Fin d → ℤ) :
    poschelDenseSeq i =
      ∑' v : ℕ, ∑ u : Fin d,
        poschelChar (v + 1) (i u) * (2 : ℝ) ^ (-((v * d + u.val + 1 : ℕ) : ℤ)) := rfl

theorem poschelCantorSeq_def {d : ℕ} (i : Fin d → ℤ) :
    poschelCantorSeq i =
      2 * ∑' v : ℕ, ∑ u : Fin d,
        poschelChar (v + 1) (i u) * (3 : ℝ) ^ (-((v * d + u.val + 1 : ℕ) : ℤ)) := rfl

/-- Generic base-`b` Pöschel block term at shell `v : ℕ` (used to unify `d''` and `d'''`). -/
private noncomputable def poschelShell {d : ℕ} (b : ℝ) (i : Fin d → ℤ) (v : ℕ) : ℝ :=
  ∑ u : Fin d, poschelChar (v + 1) (i u) * b ^ (-((v * d + u.val + 1 : ℕ) : ℤ))

private lemma zpow_neg_nat_eq_inv_pow (b : ℝ) (n : ℕ) : b ^ (-(n : ℤ)) = (b ^ n)⁻¹ := by
  rw [zpow_neg, zpow_natCast]

private lemma poschelShell_nonneg {d : ℕ} {b : ℝ} (hb : 0 < b) (i : Fin d → ℤ) (v : ℕ) :
    0 ≤ poschelShell b i v :=
  Finset.sum_nonneg fun u _ ↦ mul_nonneg (poschelChar_nonneg _ _) (by positivity)

private lemma poschelShell_le_diff {d : ℕ} {b : ℝ} (hb : 1 < b) (i : Fin d → ℤ) (v : ℕ) :
    poschelShell b i v ≤ (b - 1)⁻¹ * ((b⁻¹ ^ d) ^ v - (b⁻¹ ^ d) ^ (v + 1)) := by
  have hb0 : 0 < b := by linarith
  have hb1 : 0 < b - 1 := by linarith
  have hstep : ∀ u : Fin d,
      b ^ (-((v * d + u.val + 1 : ℕ) : ℤ)) = (b⁻¹ ^ d) ^ v * (b⁻¹ * b⁻¹ ^ u.val) := fun u ↦ by
    rw [zpow_neg_nat_eq_inv_pow, ← inv_pow, ← pow_mul, pow_add, pow_add, pow_one, mul_comm d v]
    ring
  have hgeom : (∑ u : Fin d, b ^ (-((v * d + u.val + 1 : ℕ) : ℤ))) =
      (b - 1)⁻¹ * ((b⁻¹ ^ d) ^ v - (b⁻¹ ^ d) ^ (v + 1)) := by
    simp_rw [hstep, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range,
      geom_sum_eq (ne_of_lt (inv_lt_one_of_one_lt₀ hb))]
    have hsub : b⁻¹ * ((b⁻¹ ^ d - 1) / (b⁻¹ - 1)) = (b - 1)⁻¹ * (1 - b⁻¹ ^ d) := by
      have hbne : b ≠ 0 := hb0.ne'
      have hb1ne : b - 1 ≠ 0 := hb1.ne'
      have hbi : 1 - b⁻¹ ≠ 0 := (sub_pos.mpr (inv_lt_one_of_one_lt₀ hb)).ne'
      have h1 : b⁻¹ * ((b⁻¹ ^ d - 1) / (b⁻¹ - 1)) = b⁻¹ * ((1 - b⁻¹ ^ d) / (1 - b⁻¹)) := by
        congr 1; rw [← neg_div_neg_eq]; ring_nf
      have h2 : b⁻¹ / (1 - b⁻¹) = (b - 1)⁻¹ := by field_simp
      rw [h1, mul_div_left_comm, h2, mul_comm]
    rw [hsub, pow_succ]; ring
  rw [← hgeom]
  exact Finset.sum_le_sum fun u _ ↦ mul_le_of_le_one_left (by positivity) (poschelChar_le_one _ _)

private lemma poschelShell_le {d : ℕ} {b : ℝ} (hb : 1 < b) (i : Fin d → ℤ) (v : ℕ) :
    poschelShell b i v ≤ (b - 1)⁻¹ * (b⁻¹ ^ d) ^ v :=
  (poschelShell_le_diff hb i v).trans (mul_le_mul_of_nonneg_left
    (sub_le_self _ (by positivity)) (inv_nonneg.mpr (by linarith)))

private lemma summable_poschelShell {d : ℕ} {b : ℝ} (hb : 1 < b) (i : Fin d → ℤ) :
    Summable (poschelShell b i) := by
  by_cases hd : d = 0
  · subst hd
    have h0 : poschelShell b i = 0 := by ext v; simp [poschelShell]
    rw [h0]; exact summable_zero
  · have hlt : b⁻¹ ^ d < 1 := pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hb) hd
    exact Summable.of_nonneg_of_le (poschelShell_nonneg (by linarith) i)
      (poschelShell_le hb i) ((summable_geometric_of_lt_one (by positivity) hlt).mul_left _)

private lemma tsum_poschelShell_tail_le {d : ℕ} {b : ℝ} (hb : 1 < b) (i : Fin d → ℤ) (N : ℕ) :
    (∑' k : ℕ, poschelShell b i (k + N)) ≤ (b - 1)⁻¹ * (b⁻¹ ^ d) ^ N := by
  by_cases hd : d = 0
  · subst hd
    have h0 : ∀ k, poschelShell b i (k + N) = 0 := fun k ↦ by simp [poschelShell]
    simp_rw [h0, tsum_zero]; exact mul_nonneg (inv_nonneg.mpr (by linarith)) (by positivity)
  · have hlt : b⁻¹ ^ d < 1 := pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hb) hd
    have h1 := (summable_geometric_of_lt_one (by positivity) hlt).mul_right ((b⁻¹ ^ d) ^ N)
    have h1' : Summable fun k : ℕ ↦ (b⁻¹ ^ d) ^ (k + N) :=
      h1.congr fun k ↦ (pow_add _ _ _).symm
    have h2' : Summable fun k : ℕ ↦ (b⁻¹ ^ d) ^ (k + N + 1) :=
      (h1'.mul_right (b⁻¹ ^ d)).congr fun k ↦ (pow_succ _ _).symm
    have hsum_bd : Summable fun k : ℕ ↦
        (b - 1)⁻¹ * ((b⁻¹ ^ d) ^ (k + N) - (b⁻¹ ^ d) ^ (k + N + 1)) := (h1'.sub h2').mul_left _
    calc (∑' k : ℕ, poschelShell b i (k + N))
        ≤ ∑' k : ℕ, (b - 1)⁻¹ * ((b⁻¹ ^ d) ^ (k + N) - (b⁻¹ ^ d) ^ (k + N + 1)) :=
          Summable.tsum_le_tsum (fun k ↦ poschelShell_le_diff hb i (k + N))
            ((summable_poschelShell hb i).comp_injective (add_left_injective N)) hsum_bd
      _ = (b - 1)⁻¹ * ((∑' k : ℕ, (b⁻¹ ^ d) ^ (k + N)) - ∑' k : ℕ, (b⁻¹ ^ d) ^ (k + N + 1)) := by
          rw [tsum_mul_left, h1'.tsum_sub h2']
      _ = (b - 1)⁻¹ * ((1 - b⁻¹ ^ d)⁻¹ * (b⁻¹ ^ d) ^ N -
            (b⁻¹ ^ d) * ((1 - b⁻¹ ^ d)⁻¹ * (b⁻¹ ^ d) ^ N)) := by
          have hA : (∑' k : ℕ, (b⁻¹ ^ d) ^ (k + N)) = (1 - b⁻¹ ^ d)⁻¹ * (b⁻¹ ^ d) ^ N := by
            simp_rw [pow_add]; rw [tsum_mul_right, tsum_geometric_of_lt_one (by positivity) hlt]
          have hB : (∑' k : ℕ, (b⁻¹ ^ d) ^ (k + N + 1)) =
              (b⁻¹ ^ d) * ((1 - b⁻¹ ^ d)⁻¹ * (b⁻¹ ^ d) ^ N) := by
            simp_rw [pow_succ']; rw [tsum_mul_left, hA]
          rw [hA, hB]
      _ = (b - 1)⁻¹ * (b⁻¹ ^ d) ^ N := by
          have hne : 1 - b⁻¹ ^ d ≠ 0 := (sub_pos.mpr hlt).ne'
          have hfac : (1 - b⁻¹ ^ d)⁻¹ * (b⁻¹ ^ d) ^ N -
              (b⁻¹ ^ d) * ((1 - b⁻¹ ^ d)⁻¹ * (b⁻¹ ^ d) ^ N) =
              ((1 - b⁻¹ ^ d) * (1 - b⁻¹ ^ d)⁻¹) * (b⁻¹ ^ d) ^ N := by ring
          rw [hfac, mul_inv_cancel₀ hne, one_mul]

private lemma poschelShell_mem_limitPeriodic {d : ℕ} {b : ℝ} (hb : 1 < b) (c : ℝ) :
    ∃ f : (Fin d → ℤ) →ᵇ ℂ, f ∈ limitPeriodicSubalgebra d ∧
      ∀ i : Fin d → ℤ, f i = ((c * ∑' v : ℕ, poschelShell b i v : ℝ) : ℂ) := by
  have hb0 : 0 < b := by linarith
  have hbound : ∀ i : Fin d → ℤ, ‖((c * ∑' v : ℕ, poschelShell b i v : ℝ) : ℂ)‖ ≤
      |c| * (b - 1)⁻¹ := fun i ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (tsum_nonneg (poschelShell_nonneg hb0 i))]
    have h0 : (∑' v : ℕ, poschelShell b i v) ≤ (b - 1)⁻¹ := by
      simpa using tsum_poschelShell_tail_le hb i 0
    exact mul_le_mul_of_nonneg_left h0 (abs_nonneg c)
  let f : (Fin d → ℤ) →ᵇ ℂ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun i ↦ ((c * ∑' v : ℕ, poschelShell b i v : ℝ) : ℂ))
    continuous_of_discreteTopology (|c| * (b - 1)⁻¹) hbound
  refine ⟨f, ?_, fun _ ↦ rfl⟩
  by_cases hd : d = 0
  · subst hd
    have hf0 : f = 0 := by
      ext i; change ((c * ∑' v : ℕ, poschelShell b i v : ℝ) : ℂ) = 0
      have h0 : poschelShell b i = 0 := by ext v; simp [poschelShell]
      simp [h0]
    rw [hf0]; exact zero_mem _
  · rw [mem_limitPeriodicSubalgebra_iff, Metric.mem_closure_iff]
    intro ε hε
    have hlt : b⁻¹ ^ d < 1 := pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hb) hd
    have hb1 : 0 < b - 1 := by linarith
    have htend : Filter.Tendsto (fun N : ℕ ↦ (|c| * (b - 1)⁻¹) * (b⁻¹ ^ d) ^ N)
        Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hlt).const_mul
        (|c| * (b - 1)⁻¹)
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend ε hε
    have hN_lt : (|c| * (b - 1)⁻¹) * (b⁻¹ ^ d) ^ N < ε := by
      have h1 := hN N le_rfl; rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
      exact h1
    let pFun : (Fin d → ℤ) → ℂ := fun i ↦
      ((c * ∑ v ∈ Finset.range N, poschelShell b i v : ℝ) : ℂ)
    have hp_per : IsDyadicPeriodic pFun := by
      refine ⟨N, fun i j hij ↦ ?_⟩; dsimp only [pFun]; congr 1; congr 1
      refine Finset.sum_congr rfl fun v hv ↦ Finset.sum_congr rfl fun u _ ↦ ?_
      rw [poschelChar_eq_of_dvd (dvd_two_pow_of_le (Finset.mem_range.mp hv) (hij u))]
    refine ⟨hp_per.toBCF, hp_per, ?_⟩
    rw [dist_eq_norm]
    have hnorm_le : ‖f - hp_per.toBCF‖ ≤ (|c| * (b - 1)⁻¹) * (b⁻¹ ^ d) ^ N := by
      refine (BoundedContinuousFunction.norm_le (by positivity)).mpr fun i ↦ ?_
      change ‖((c * ∑' v : ℕ, poschelShell b i v : ℝ) : ℂ) -
        ((c * ∑ v ∈ Finset.range N, poschelShell b i v : ℝ) : ℂ)‖ ≤ _
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← mul_sub, abs_mul]
      have htail : (∑' v : ℕ, poschelShell b i v) - ∑ v ∈ Finset.range N, poschelShell b i v =
          ∑' k : ℕ, poschelShell b i (k + N) := by
        linarith [(summable_poschelShell hb i).sum_add_tsum_nat_add N]
      rw [htail, abs_of_nonneg (tsum_nonneg fun k ↦ poschelShell_nonneg hb0 i (k + N)), mul_assoc]
      exact mul_le_mul_of_nonneg_left (tsum_poschelShell_tail_le hb i N) (abs_nonneg c)
    exact lt_of_le_of_lt hnorm_le hN_lt

/-- Pöschel's dense sequence `d''` lifts to an element of `LimitPeriodicSeq d`. -/
theorem poschelDenseSeq_mem_limitPeriodic (d : ℕ) :
    ∃ f : LimitPeriodicSeq d,
      ∀ i : Fin d → ℤ, TransInvSeqBanachAlgebra.toSeq f i = (poschelDenseSeq i : ℂ) := by
  obtain ⟨f, hf, hval⟩ := poschelShell_mem_limitPeriodic (d := d) (b := 2) (by norm_num) 1
  refine ⟨⟨f, hf⟩, fun i ↦ ?_⟩
  simpa [poschelDenseSeq, poschelShell] using hval i

/-- Pöschel's Cantor sequence `d'''` lifts to an element of `LimitPeriodicSeq d`. -/
theorem poschelCantorSeq_mem_limitPeriodic (d : ℕ) :
    ∃ f : LimitPeriodicSeq d,
      ∀ i : Fin d → ℤ, TransInvSeqBanachAlgebra.toSeq f i = (poschelCantorSeq i : ℂ) := by
  obtain ⟨f, hf, hval⟩ := poschelShell_mem_limitPeriodic (d := d) (b := 3) (by norm_num) 2
  refine ⟨⟨f, hf⟩, fun i ↦ ?_⟩
  simpa [poschelCantorSeq, poschelShell] using hval i

end PoschelSequences

/-! ### 3. Distality of `d''` and `d'''` -/

section Distality

private lemma poschelShell_flatten {d : ℕ} (hd : 0 < d) {b : ℝ} (hb : 1 < b) (i : Fin d → ℤ) :
    (∑' v : ℕ, poschelShell b i v) =
      ∑' n : ℕ,
        poschelChar (n / d + 1) (i ⟨n % d, Nat.mod_lt n hd⟩) * b ^ (-((n + 1 : ℕ) : ℤ)) := by
  let g : ℕ → ℝ := fun n ↦
    poschelChar (n / d + 1) (i ⟨n % d, Nat.mod_lt n hd⟩) * b ^ (-((n + 1 : ℕ) : ℤ))
  have hb0 : 0 < b := by linarith
  have hg_nn : ∀ n : ℕ, 0 ≤ g n := fun n ↦
    mul_nonneg (poschelChar_nonneg _ _) (by positivity)
  have hg_le : ∀ n : ℕ, g n ≤ b⁻¹ * b⁻¹ ^ n := fun n ↦ by
    dsimp only [g]
    rw [zpow_neg_nat_eq_inv_pow, ← inv_pow, pow_succ']
    exact mul_le_of_le_one_left (by positivity) (poschelChar_le_one _ _)
  have hg_sum : Summable g := Summable.of_nonneg_of_le hg_nn hg_le
    ((summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hb)).mul_left _)
  have heq_block : ∀ v : ℕ, poschelShell b i v =
      ∑ u : Fin d, g (v * d + u.val) := fun v ↦ by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    dsimp only [g]
    have hdiv : (v * d + u.val) / d = v := by
      rw [mul_comm v d, Nat.mul_add_div hd, Nat.div_eq_of_lt u.isLt, add_zero]
    have hmod : (v * d + u.val) % d = u.val := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt u.isLt]
    have hfin : (⟨(v * d + u.val) % d, Nat.mod_lt _ hd⟩ : Fin d) = u := Fin.ext hmod
    rw [hdiv, hfin]
  have hpartial : ∀ N : ℕ, (∑ v ∈ Finset.range N, poschelShell b i v) =
      ∑ n ∈ Finset.range (N * d), g n := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, Nat.succ_mul, Finset.sum_range_add, heq_block N]
      congr 1
      exact Fin.sum_univ_eq_sum_range (fun x ↦ g (N * d + x)) d
  have ht1 : Filter.Tendsto (fun N : ℕ ↦ ∑ v ∈ Finset.range N, poschelShell b i v)
      Filter.atTop (nhds (∑' v : ℕ, poschelShell b i v)) :=
    (summable_poschelShell hb i).hasSum.tendsto_sum_nat
  have ht2 : Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range (N * d), g n)
      Filter.atTop (nhds (∑' n : ℕ, g n)) := by
    have hmul : Filter.Tendsto (fun N : ℕ ↦ N * d) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.mpr fun M ↦ ⟨M, fun N hN ↦
        le_trans hN (Nat.le_mul_of_pos_right N hd)⟩
    exact hg_sum.hasSum.tendsto_sum_nat.comp hmul
  exact tendsto_nhds_unique ht1 (by simpa only [hpartial] using ht2)

private lemma exists_two_adic_min {d : ℕ} {k : Fin d → ℤ} (hk : k ≠ 0) :
    ∃ v₀ : ℕ, ∃ u₀ : Fin d,
      (∀ v : ℕ, v < v₀ → ∀ u : Fin d, (2 ^ (v + 1) : ℤ) ∣ k u) ∧
      (∀ u : Fin d, (2 ^ v₀ : ℤ) ∣ k u) ∧
      (∀ u : Fin d, u < u₀ → (2 ^ (v₀ + 1) : ℤ) ∣ k u) ∧
      ¬ (2 ^ (v₀ + 1) : ℤ) ∣ k u₀ := by
  let S : Finset (Fin d) := Finset.univ.filter fun u ↦ k u ≠ 0
  have hS : S.Nonempty := let ⟨u, hu⟩ := Function.ne_iff.mp hk
    ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩⟩
  let ord2 : Fin d → ℕ := fun u ↦ (k u).natAbs.factorization 2
  let v₀ : ℕ := S.inf' hS ord2
  have hv₀_dvd : ∀ u : Fin d, (2 ^ v₀ : ℤ) ∣ k u := fun u ↦ by
    by_cases hu : k u = 0
    · rw [hu]; exact dvd_zero _
    · exact Int.natCast_dvd.mpr (dvd_trans (Nat.pow_dvd_pow 2
        (Finset.inf'_le ord2 (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩)))
        (Nat.ordProj_dvd _ 2))
  let T : Finset (Fin d) := S.filter fun u ↦ ord2 u = v₀
  have hT : T.Nonempty := let ⟨u, huS, hu_eq⟩ := Finset.exists_mem_eq_inf' hS ord2
    ⟨u, Finset.mem_filter.mpr ⟨huS, hu_eq.symm⟩⟩
  let u₀ : Fin d := T.min' hT
  have hu₀_mem : u₀ ∈ T := Finset.min'_mem T hT
  have hu₀_ne : k u₀ ≠ 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hu₀_mem).1).2
  have hu₀_ord : (k u₀).natAbs.factorization 2 = v₀ := (Finset.mem_filter.mp hu₀_mem).2
  have hndvd : ¬ (2 ^ (v₀ + 1) : ℤ) ∣ k u₀ := fun hdvd ↦ by
    have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two
      (Int.natAbs_ne_zero.mpr hu₀_ne)).mp (Int.natCast_dvd.mp hdvd)
    omega
  refine ⟨v₀, u₀, fun v hv u ↦ dvd_two_pow_of_le hv (hv₀_dvd u), hv₀_dvd, fun u hu ↦ ?_, hndvd⟩
  by_cases hku : k u = 0
  · rw [hku]; exact dvd_zero _
  · have huS : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hku⟩
    have hle : v₀ ≤ ord2 u := Finset.inf'_le ord2 huS
    have hne : ord2 u ≠ v₀ := fun heq ↦
      absurd (Finset.min'_le T u (Finset.mem_filter.mpr ⟨huS, heq⟩)) (not_le_of_gt hu)
    exact Int.natCast_dvd.mpr
      (dvd_trans (Nat.pow_dvd_pow 2 (by omega : v₀ + 1 ≤ ord2 u)) (Nat.ordProj_dvd _ 2))

private lemma two_pow_le_norm_of_two_adic {d : ℕ} {k : Fin d → ℤ} {v₀ : ℕ} {u₀ : Fin d}
    (hdvd : (2 ^ v₀ : ℤ) ∣ k u₀) (hndvd : ¬ (2 ^ (v₀ + 1) : ℤ) ∣ k u₀) :
    ((2 : ℝ) ^ v₀) ≤ ‖k‖ := by
  have hku_ne : k u₀ ≠ 0 := fun h0 ↦ hndvd (h0 ▸ dvd_zero _)
  have hle_nat : 2 ^ v₀ ≤ (k u₀).natAbs :=
    Nat.le_of_dvd (Int.natAbs_pos.mpr hku_ne) (Int.natCast_dvd.mp hdvd)
  have hle_real : ((2 : ℝ) ^ v₀) ≤ ‖k u₀‖ := by
    rw [Int.norm_eq_abs, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    exact_mod_cast hle_nat
  exact hle_real.trans (norm_le_pi_norm k u₀)

/-- Helper for `d''`: for `|k| < 2^N`, the three consecutive parity-alternating differences
`χ_{A_{v+1}}(m) - χ_{A_{v+1}}(m - k)` at `v = N, N + 1, N + 2` cannot all equal `s ∈ {-1, 1}`. -/
private lemma exists_non_neg_char_diff_triple {N : ℕ} {m k : ℤ} {s : ℝ}
    (hs : s = 1 ∨ s = -1) (hk : |k| < (2 ^ N : ℤ)) :
    ∃ j : Fin 3, 0 ≤ s * (poschelChar (N + j.val + 1) m - poschelChar (N + j.val + 1) (m - k)) := by
  have h2N : (0 : ℤ) < 2 ^ N := by positivity
  let q : ℤ := m / (2 ^ N : ℤ); let q' : ℤ := (m - k) / (2 ^ N : ℤ)
  have hq_diff : q - q' = -1 ∨ q - q' = 0 ∨ q - q' = 1 := by
    have h1 := Int.mul_ediv_add_emod m (2 ^ N : ℤ)
    have h2 := Int.mul_ediv_add_emod (m - k) (2 ^ N : ℤ)
    have hr1_lo : 0 ≤ m % (2 ^ N : ℤ) := Int.emod_nonneg _ h2N.ne'
    have hr1_hi : m % (2 ^ N : ℤ) < (2 ^ N : ℤ) := Int.emod_lt_of_pos _ h2N
    have hr2_lo : 0 ≤ (m - k) % (2 ^ N : ℤ) := Int.emod_nonneg _ h2N.ne'
    have hr2_hi : (m - k) % (2 ^ N : ℤ) < (2 ^ N : ℤ) := Int.emod_lt_of_pos _ h2N
    have hkl : -(2 ^ N : ℤ) < k ∧ k < (2 ^ N : ℤ) := abs_lt.mp hk
    have hlt2 : q - q' < 2 := by
      have : (q - q') * (2 ^ N : ℤ) < 2 * (2 ^ N : ℤ) := by dsimp only [q, q']; linarith
      nlinarith
    have hgt2 : -2 < q - q' := by
      have : (-2) * (2 ^ N : ℤ) < (q - q') * (2 ^ N : ℤ) := by dsimp only [q, q']; linarith
      nlinarith
    omega
  have hbit_eq : ∀ (x : ℤ) (j : ℕ), x ∈ poschelSet (N + j + 1) ↔
      if Even (N + j) then ((x / (2 ^ N : ℤ)) / (2 ^ j : ℤ)) % 2 = 1
      else ((x / (2 ^ N : ℤ)) / (2 ^ j : ℤ)) % 2 = 0 := fun x j ↦ by
    rw [mem_poschelSet_succ_iff_ediv_emod, pow_add, Int.ediv_ediv_of_nonneg (by positivity)]
  by_contra hAll
  push Not at hAll
  have hmem_pair : ∀ j : Fin 3,
      (s = -1 → m ∈ poschelSet (N + j.val + 1) ∧ m - k ∉ poschelSet (N + j.val + 1)) ∧
      (s = 1 → m ∉ poschelSet (N + j.val + 1) ∧ m - k ∈ poschelSet (N + j.val + 1)) := fun j ↦ by
    have hj := hAll j
    rcases poschelChar_eq_zero_or_one (N + j.val + 1) m with hm0 | hm1 <;>
      rcases poschelChar_eq_zero_or_one (N + j.val + 1) (m - k) with hmk0 | hmk1 <;>
      rcases hs with rfl | rfl
    all_goals try linarith
    · exact ⟨fun h ↦ by linarith, fun _ ↦
        ⟨(poschelChar_eq_zero_iff _ _).mp hm0, (poschelChar_eq_one_iff _ _).mp hmk1⟩⟩
    · exact ⟨fun _ ↦ ⟨(poschelChar_eq_one_iff _ _).mp hm1, (poschelChar_eq_zero_iff _ _).mp hmk0⟩,
        fun h ↦ by linarith⟩
  have hev0 : Even (N + 0) ↔ Even N := by simp
  have hev1 : Even (N + 1) ↔ ¬ Even N := Nat.even_add_one
  have hev2 : Even (N + 2) ↔ Even N := by
    rw [show N + 2 = (N + 1) + 1 by rfl, Nat.even_add_one, Nat.even_add_one, not_not]
  have hbit0 : ∀ x : ℤ, x ∈ poschelSet (N + 0 + 1) ↔
      if Even N then (x / (2 ^ N : ℤ)) % 2 = 1 else (x / (2 ^ N : ℤ)) % 2 = 0 :=
    fun x ↦ by simpa [hev0] using hbit_eq x 0
  have hbit1 : ∀ x : ℤ, x ∈ poschelSet (N + 1 + 1) ↔
      if ¬ Even N then ((x / (2 ^ N : ℤ)) / 2) % 2 = 1
      else ((x / (2 ^ N : ℤ)) / 2) % 2 = 0 :=
    fun x ↦ by simpa [hev1] using hbit_eq x 1
  have hbit2 : ∀ x : ℤ, x ∈ poschelSet (N + 2 + 1) ↔
      if Even N then ((x / (2 ^ N : ℤ)) / 4) % 2 = 1
      else ((x / (2 ^ N : ℤ)) / 4) % 2 = 0 := fun x ↦ by
    have h4 : (2 ^ 2 : ℤ) = 4 := by norm_num
    simpa [hev2, h4] using hbit_eq x 2
  have h0 := hmem_pair 0; have h1 := hmem_pair 1; have h2 := hmem_pair 2
  rcases hs with rfl | rfl
  · have hm0 := (not_congr (hbit0 m)).mp (h0.2 rfl).1
    have hmk0 := (hbit0 (m - k)).mp (h0.2 rfl).2
    have hm1 := (not_congr (hbit1 m)).mp (h1.2 rfl).1
    have hmk1 := (hbit1 (m - k)).mp (h1.2 rfl).2
    have hm2 := (not_congr (hbit2 m)).mp (h2.2 rfl).1
    have hmk2 := (hbit2 (m - k)).mp (h2.2 rfl).2
    by_cases hev : Even N <;> simp only [hev, ↓reduceIte, not_true_eq_false,
      not_false_eq_true] at hm0 hmk0 hm1 hmk1 hm2 hmk2 <;> omega
  · have hm0 := (hbit0 m).mp (h0.1 rfl).1
    have hmk0 := (not_congr (hbit0 (m - k))).mp (h0.1 rfl).2
    have hm1 := (hbit1 m).mp (h1.1 rfl).1
    have hmk1 := (not_congr (hbit1 (m - k))).mp (h1.1 rfl).2
    have hm2 := (hbit2 m).mp (h2.1 rfl).1
    have hmk2 := (not_congr (hbit2 (m - k))).mp (h2.1 rfl).2
    by_cases hev : Even N <;> simp only [hev, ↓reduceIte, not_true_eq_false,
      not_false_eq_true] at hm0 hmk0 hm1 hmk1 hm2 hmk2 <;> omega

/-- Binary-series lower bound: if `δ : ℕ → ℝ` takes values in `[-1, 1]`, vanishes below `n₁`, has
`s * δ n₁ = 1`, and has a later index `m > n₁` with `s * δ m ≥ 0`, then
`|∑' n, δ n * 2^{-(n+1)}| ≥ 2^{-(m+1)}`. -/
private lemma abs_tsum_binary_diff_ge {δ : ℕ → ℝ} {s : ℝ} {n₁ m : ℕ}
    (hs : s = 1 ∨ s = -1) (habs : ∀ n : ℕ, |δ n| ≤ 1)
    (hzero : ∀ n : ℕ, n < n₁ → δ n = 0) (hlead : s * δ n₁ = 1)
    (hnm : n₁ < m) (hnonneg : 0 ≤ s * δ m) :
    (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) ≤ |∑' n : ℕ, δ n * (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ))| := by
  let f : ℕ → ℝ := fun n ↦ δ n * (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ))
  have hg_sum : Summable (fun n : ℕ ↦ (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ))) :=
    ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (1 / 2 : ℝ)).congr
      fun n ↦ by rw [zpow_neg_nat_eq_inv_pow, ← inv_pow, pow_succ', one_div]
  have hf_sum : Summable f := Summable.of_norm_bounded hg_sum fun n ↦ by
    dsimp only [f]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) _)]
    exact mul_le_of_le_one_left (by positivity) (habs n)
  let w : ℕ → ℝ := fun n ↦
    (if n = n₁ then (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) else 0) +
    (if n = m then (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) else 0) -
    (if n₁ < n then (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) else 0)
  have hs1 : Summable (fun n : ℕ ↦ if n = n₁ then (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) else 0) :=
    summable_of_ne_finset_zero (s := {n₁}) fun n hn ↦ by simp_all
  have hs2 : Summable (fun n : ℕ ↦ if n = m then (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) else 0) :=
    summable_of_ne_finset_zero (s := {m}) fun n hn ↦ by simp_all
  have hs3 : Summable (fun n : ℕ ↦ if n₁ < n then (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) else 0) :=
    Summable.of_nonneg_of_le (fun n ↦ by split_ifs <;> positivity)
      (fun n ↦ by split_ifs <;> [exact le_rfl; positivity]) hg_sum
  have hw_le : ∀ n : ℕ, w n ≤ s * f n := fun n ↦ by
    dsimp only [w, f]
    by_cases h1 : n = n₁
    · subst h1; simp only [↓reduceIte, hnm.ne, lt_self_iff_false, add_zero, sub_zero]
      rw [← mul_assoc, hlead, one_mul]
    · by_cases h2 : n < n₁
      · have h3 : n ≠ m := by omega
        have h4 : ¬ n₁ < n := by omega
        simp only [h1, h3, h4, ↓reduceIte, hzero n h2, zero_mul, mul_zero, add_zero, sub_self,
          le_rfl]
      · have h4 : n₁ < n := by omega
        by_cases h3 : n = m
        · subst h3; simp only [h1, h4, ↓reduceIte, zero_add, sub_self]
          rw [← mul_assoc]; exact mul_nonneg hnonneg (by positivity)
        · simp only [h1, h3, h4, ↓reduceIte, add_zero, zero_sub]; rw [← mul_assoc]
          have hge : -1 ≤ s * δ n := by
            have hab := abs_le.mp (habs n); rcases hs with rfl | rfl <;> linarith
          have hpos2 : (0 : ℝ) ≤ (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) := by positivity
          linarith [mul_le_mul_of_nonneg_right hge hpos2]
  have htsum_tail : (∑' n : ℕ, if n₁ < n then (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) else 0) =
      (2 : ℝ) ^ (-((n₁ + 1 : ℕ) : ℤ)) := by
    rw [← hs3.sum_add_tsum_nat_add (n₁ + 1)]
    have hinit : (∑ n ∈ Finset.range (n₁ + 1),
        if n₁ < n then (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) else 0) = 0 :=
      Finset.sum_eq_zero fun n hn ↦ by
        have hle : ¬ n₁ < n := by have := Finset.mem_range.mp hn; omega
        simp [hle]
    rw [hinit, zero_add]
    have hshift : (fun k : ℕ ↦ if n₁ < k + (n₁ + 1) then
        (2 : ℝ) ^ (-((k + (n₁ + 1) + 1 : ℕ) : ℤ)) else 0) =
        fun k : ℕ ↦ ((2 : ℝ) ^ (-((n₁ + 1 : ℕ) : ℤ)) * (1 / 2 : ℝ)) * (1 / 2 : ℝ) ^ k := by
      ext k; have hgt : n₁ < k + (n₁ + 1) := by omega
      simp only [hgt, ↓reduceIte, zpow_neg_nat_eq_inv_pow, ← inv_pow, one_div]
      rw [show k + (n₁ + 1) + 1 = (n₁ + 1) + 1 + k by omega, pow_add, pow_add, pow_one]
    rw [hshift, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
  have htsum_w : (∑' n : ℕ, w n) = (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) := by
    rw [(hs1.add hs2).tsum_sub hs3, hs1.tsum_add hs2, tsum_ite_eq, tsum_ite_eq, htsum_tail]; ring
  have hle : (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) ≤ s * ∑' n : ℕ, f n := by
    rw [← htsum_w, ← tsum_mul_left]
    exact Summable.tsum_le_tsum hw_le ((hs1.add hs2).sub hs3) (hf_sum.mul_left s)
  have habs_s : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  calc (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) ≤ s * ∑' n : ℕ, f n := hle
    _ ≤ |s * ∑' n : ℕ, f n| := le_abs_self _
    _ = |∑' n : ℕ, f n| := by rw [abs_mul, habs_s, one_mul]

/-- Common helper for flattened Pöschel differences: `|δ n| ≤ 1`, `δ n = 0` for `n < n₁`, and
`δ n₁ ∈ {-1, 1}`. -/
private lemma poschel_flat_diff_props {d : ℕ} (hd : 0 < d) {k : Fin d → ℤ} (hk : k ≠ 0)
    (i : Fin d → ℤ) :
    ∃ v₀ : ℕ, ∃ u₀ : Fin d,
      (∀ u : Fin d, (2 ^ v₀ : ℤ) ∣ k u) ∧ ¬ (2 ^ (v₀ + 1) : ℤ) ∣ k u₀ ∧
      let n₁ : ℕ := v₀ * d + u₀.val
      let δ : ℕ → ℝ := fun n ↦
        poschelChar (n / d + 1) (i ⟨n % d, Nat.mod_lt n hd⟩) -
        poschelChar (n / d + 1) ((i - k) ⟨n % d, Nat.mod_lt n hd⟩)
      (∀ n : ℕ, |δ n| ≤ 1) ∧ (∀ n : ℕ, n < n₁ → δ n = 0) ∧ (δ n₁ = 1 ∨ δ n₁ = -1) := by
  obtain ⟨v₀, u₀, hlt_v₀, hv₀_dvd, hlt_u₀, hndvd⟩ := exists_two_adic_min hk
  refine ⟨v₀, u₀, hv₀_dvd, hndvd, ?_, ?_, ?_⟩
  · intro n; rw [abs_le]
    have h1 := poschelChar_nonneg (n / d + 1) (i ⟨n % d, Nat.mod_lt n hd⟩)
    have h2 := poschelChar_le_one (n / d + 1) (i ⟨n % d, Nat.mod_lt n hd⟩)
    have h3 := poschelChar_nonneg (n / d + 1) ((i - k) ⟨n % d, Nat.mod_lt n hd⟩)
    have h4 := poschelChar_le_one (n / d + 1) ((i - k) ⟨n % d, Nat.mod_lt n hd⟩)
    constructor <;> linarith
  · intro n hn
    let u : Fin d := ⟨n % d, Nat.mod_lt n hd⟩
    have hsub : i u - (i - k) u = k u := by simp [Pi.sub_apply]
    have hdvd : (2 ^ (n / d + 1) : ℤ) ∣ i u - (i - k) u := by
      rw [hsub]
      have hdiv_le : n / d ≤ v₀ := by
        have h1 : (n / d) * d ≤ n := Nat.div_mul_le_self n d
        have h2 : n < (v₀ + 1) * d := by have := u₀.isLt; nlinarith
        nlinarith
      rcases hdiv_le.lt_or_eq with hlt | heq
      · exact hlt_v₀ (n / d) hlt u
      · have hmod_lt : u < u₀ := by
          change n % d < u₀.val
          have hdivmod := Nat.div_add_mod n d; rw [heq] at hdivmod; nlinarith
        rw [heq]; exact hlt_u₀ u hmod_lt
    exact sub_eq_zero.mpr (poschelChar_eq_of_dvd hdvd)
  · have hdiv : (v₀ * d + u₀.val) / d = v₀ := by
      rw [mul_comm v₀ d, Nat.mul_add_div hd, Nat.div_eq_of_lt u₀.isLt, add_zero]
    have hmod : (v₀ * d + u₀.val) % d = u₀.val := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt u₀.isLt]
    have hfin : (⟨(v₀ * d + u₀.val) % d, Nat.mod_lt _ hd⟩ : Fin d) = u₀ := Fin.ext hmod
    dsimp only; rw [hdiv, hfin]
    have hsum1 := poschelChar_succ_add_sub_eq_one (m := i u₀) (hv₀_dvd u₀) hndvd
    rcases poschelChar_eq_zero_or_one (v₀ + 1) (i u₀) with h0 | h1
    · right; change poschelChar (v₀ + 1) (i u₀) - poschelChar (v₀ + 1) (i u₀ - k u₀) = -1; linarith
    · left; change poschelChar (v₀ + 1) (i u₀) - poschelChar (v₀ + 1) (i u₀ - k u₀) = 1; linarith

private lemma summable_poschel_flat {d : ℕ} (hd : 0 < d) {b : ℝ} (hb : 1 < b) (i : Fin d → ℤ) :
    Summable fun n : ℕ ↦
      poschelChar (n / d + 1) (i ⟨n % d, Nat.mod_lt n hd⟩) * b ^ (-((n + 1 : ℕ) : ℤ)) := by
  have hb0 : 0 < b := by linarith
  refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (poschelChar_nonneg _ _) (by positivity))
    (fun n ↦ ?_) ((summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hb)).mul_left
      b⁻¹)
  rw [zpow_neg_nat_eq_inv_pow, ← inv_pow, pow_succ']
  exact mul_le_of_le_one_left (by positivity) (poschelChar_le_one _ _)

private lemma isDistalSeq_of_limitPeriodic_diff_ge {d : ℕ} {τ γ : ℝ} (hτ : 0 < τ) (hγ : 0 < γ)
    {seq : (Fin d → ℤ) → ℝ}
    (hmem : ∃ f : LimitPeriodicSeq d,
      ∀ i : Fin d → ℤ, TransInvSeqBanachAlgebra.toSeq f i = (seq i : ℂ))
    (hge : ∀ {k : Fin d → ℤ}, k ≠ 0 → ∀ i : Fin d → ℤ,
      γ * ‖k‖ ^ (-τ) ≤ |seq i - seq (i - k)|) :
    IsDistalSeq (LimitPeriodicSeq d) τ γ (fun i : Fin d → ℤ ↦ (seq i : ℂ)) := by
  obtain ⟨f, hf⟩ := hmem
  refine ⟨hτ, hγ, fun k hk ↦ ?_⟩
  let diffBCF : (Fin d → ℤ) →ᵇ ℂ := f.1 - TransInvSeqBanachAlgebra.shift k f.1
  have hdiff_mem : diffBCF ∈ limitPeriodicSubalgebra d :=
    sub_mem f.2 (shift_mem_limitPeriodicSubalgebra k f.2)
  have hdiff_val : ∀ i : Fin d → ℤ, diffBCF i = (seq i : ℂ) - (seq (i - k) : ℂ) := fun i ↦ by
    change f.1 i - TransInvSeqBanachAlgebra.toSeq (TransInvSeqBanachAlgebra.shift k f.1) i = _
    rw [TransInvSeqBanachAlgebra.toSeq_shift, toSeq_boundedContinuousFunction_apply,
      ← toSeq_limitPeriodicSeq_apply f i, ← toSeq_limitPeriodicSeq_apply f (i - k), hf i,
      hf (i - k)]
  let c : ℝ := γ * ‖k‖ ^ (-τ)
  have hc : 0 < c := by
    have hk_pos : 0 < ‖k‖ := lt_of_lt_of_le zero_lt_one (one_le_norm_of_ne_zero hk)
    positivity
  have hlow : ∀ i : Fin d → ℤ, c ≤ ‖diffBCF i‖ := fun i ↦ by
    rw [hdiff_val i, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact hge hk i
  obtain ⟨b, hb_mem, hb_val, hb_norm⟩ :=
    inv_mem_limitPeriodicSubalgebra_of_lower_bound hdiff_mem hc hlow
  refine ⟨fun i ↦ ?_, ⟨b, hb_mem⟩, fun i ↦ ?_, ?_⟩
  · rw [← hdiff_val i]; exact norm_pos_iff.mp (lt_of_lt_of_le hc (hlow i))
  · change b i = _; rw [hb_val i, hdiff_val i]
  · change ‖b‖ ≤ γ⁻¹ * ‖k‖ ^ τ
    have hcinv : c⁻¹ = γ⁻¹ * ‖k‖ ^ τ := by
      dsimp only [c]; rw [mul_inv, Real.rpow_neg (norm_nonneg k), inv_inv]
    rwa [← hcinv]

/-- Lower bound on `|d''_i - d''_{i-k}|` for `1 ≤ d` and `k ≠ 0`:
`16^{-d} ‖k‖^{-d} ≤ |poschelDenseSeq i - poschelDenseSeq (i - k)|`. -/
theorem poschelDenseSeq_diff_ge {d : ℕ} (hd : 1 ≤ d) {k : Fin d → ℤ} (hk : k ≠ 0)
    (i : Fin d → ℤ) :
    (16 : ℝ) ^ (-(d : ℤ)) * ‖k‖ ^ (-(d : ℝ)) ≤ |poschelDenseSeq i - poschelDenseSeq (i - k)| := by
  have hd0 : 0 < d := hd
  obtain ⟨v₀, u₀, hv₀_dvd, hndvd, hδ_abs, hδ_zero, hδ_n1⟩ := poschel_flat_diff_props hd0 hk i
  let n₁ : ℕ := v₀ * d + u₀.val
  let δ : ℕ → ℝ := fun n ↦
    poschelChar (n / d + 1) (i ⟨n % d, Nat.mod_lt n hd0⟩) -
    poschelChar (n / d + 1) ((i - k) ⟨n % d, Nat.mod_lt n hd0⟩)
  have hdiff_eq : poschelDenseSeq i - poschelDenseSeq (i - k) =
      ∑' n : ℕ, δ n * (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) := by
    have hb : (1 : ℝ) < 2 := by norm_num
    rw [poschelDenseSeq_def, poschelDenseSeq_def]
    change (∑' v : ℕ, poschelShell 2 i v) - (∑' v : ℕ, poschelShell 2 (i - k) v) = _
    rw [poschelShell_flatten hd0 hb i, poschelShell_flatten hd0 hb (i - k),
      ← (summable_poschel_flat hd0 hb i).tsum_sub (summable_poschel_flat hd0 hb (i - k))]
    exact tsum_congr fun n ↦ by dsimp only [δ]; ring
  let s : ℝ := δ n₁
  have hs : s = 1 ∨ s = -1 := hδ_n1
  have hlead : s * δ n₁ = 1 := by change s * s = 1; rcases hs with h | h <;> rw [h] <;> norm_num
  let K : ℕ := ⌊‖k‖⌋₊
  have hK_pos : 1 ≤ K := Nat.floor_pos.mpr (one_le_norm_of_ne_zero hk)
  have hK_eq : (K : ℝ) = ‖k‖ := by
    have huniv : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd0⟩, Finset.mem_univ _⟩
    obtain ⟨v, _, hv⟩ := Finset.exists_mem_eq_sup' huniv (fun u : Fin d ↦ ‖k u‖₊)
    have hint : ‖k‖ = ((k v).natAbs : ℝ) := by
      have hnorm_eq : ‖k‖ = ‖k v‖ := by rw [Pi.norm_def, ← Finset.sup'_eq_sup huniv, hv]; rfl
      rw [hnorm_eq, Int.norm_eq_abs, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    dsimp only [K]; rw [hint, Nat.floor_natCast]
  let N : ℕ := Nat.log 2 K + 1
  have h2N_gt : K < 2 ^ N := Nat.lt_pow_succ_log_self (by norm_num) K
  have h2Nm1_le : 2 ^ (N - 1) ≤ K := by
    dsimp only [N]; rw [Nat.add_sub_cancel]; exact Nat.pow_log_le_self 2 (by omega)
  have hv₀_lt_N : v₀ < N := by
    have hle_nat : 2 ^ v₀ ≤ K := by
      exact_mod_cast (two_pow_le_norm_of_two_adic (hv₀_dvd u₀) hndvd).trans_eq hK_eq.symm
    exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp (lt_of_le_of_lt hle_nat h2N_gt)
  let u1 : Fin d := ⟨0, hd0⟩
  have hku1_lt : |k u1| < (2 ^ N : ℤ) := by
    have hle : ‖k u1‖ ≤ (K : ℝ) := by rw [hK_eq]; exact norm_le_pi_norm k u1
    rw [Int.norm_eq_abs] at hle
    exact lt_of_le_of_lt (by exact_mod_cast hle : |k u1| ≤ (K : ℤ)) (by exact_mod_cast h2N_gt)
  obtain ⟨j, hj⟩ := exists_non_neg_char_diff_triple (N := N) (m := i u1) hs hku1_lt
  let m : ℕ := (N + j.val) * d
  have hnm : n₁ < m := by have := u₀.isLt; dsimp only [n₁, m]; nlinarith
  have hm_nonneg : 0 ≤ s * δ m := by
    dsimp only [δ, m]
    have hfin : (⟨((N + j.val) * d) % d, Nat.mod_lt _ hd0⟩ : Fin d) = u1 :=
      Fin.ext (Nat.mul_mod_left _ _)
    rw [Nat.mul_div_cancel _ hd0, hfin]; exact hj
  have hge_pow := abs_tsum_binary_diff_ge hs hδ_abs hδ_zero hlead hnm hm_nonneg
  rw [← hdiff_eq] at hge_pow
  have hpow_le :
      (2 : ℝ) ^ (-(((N - 1) * d + 4 * d : ℕ) : ℤ)) ≤ (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) := by
    rw [zpow_neg_nat_eq_inv_pow, zpow_neg_nat_eq_inv_pow]
    have hm_le : m + 1 ≤ (N - 1) * d + 4 * d := by
      have hjle : j.val ≤ 2 := by omega
      have hN1 : N = (N - 1) + 1 := by omega
      dsimp only [m]; nlinarith
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hm_le)
  have hnorm_bound : (16 : ℝ) ^ (-(d : ℤ)) * ‖k‖ ^ (-(d : ℝ)) ≤
      (2 : ℝ) ^ (-(((N - 1) * d + 4 * d : ℕ) : ℤ)) := by
    have h2Nm1_real : ((2 : ℝ) ^ (N - 1)) ≤ ‖k‖ := by rw [← hK_eq]; exact_mod_cast h2Nm1_le
    have h16 : (16 : ℝ) ^ (-(d : ℤ)) = (2 : ℝ) ^ (-((4 * d : ℕ) : ℤ)) := by
      rw [zpow_neg_nat_eq_inv_pow, zpow_neg_nat_eq_inv_pow,
        show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, ← pow_mul]
    rw [h16, zpow_neg_nat_eq_inv_pow, zpow_neg_nat_eq_inv_pow, Real.rpow_neg (norm_nonneg k),
      Real.rpow_natCast, ← mul_inv, mul_comm ((2 : ℝ) ^ (4 * d)), pow_add]
    refine inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_right ?_ (by positivity))
    rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) h2Nm1_real d
  exact (hnorm_bound.trans hpow_le).trans hge_pow

/-- Pöschel's dense limit-periodic sequence `d''` is `(d, 16^{-d})`-distal for `LimitPeriodicSeq d`
for every dimension `1 ≤ d`. -/
theorem isDistalSeq_poschelDenseSeq {d : ℕ} (hd : 1 ≤ d) :
    IsDistalSeq (LimitPeriodicSeq d) (d : ℝ) ((16 : ℝ) ^ (-(d : ℤ)))
      (fun i : Fin d → ℤ ↦ (poschelDenseSeq i : ℂ)) :=
  isDistalSeq_of_limitPeriodic_diff_ge (by positivity) (by positivity)
    (poschelDenseSeq_mem_limitPeriodic d) fun hk i ↦ poschelDenseSeq_diff_ge hd hk i

/-- Lower bound on `|d'''_i - d'''_{i-k}|` for `1 ≤ d` and `k ≠ 0`:
`3^{-d} ‖k‖^{-d log_2 3} ≤ |poschelCantorSeq i - poschelCantorSeq (i - k)|`. -/
theorem poschelCantorSeq_diff_ge {d : ℕ} (hd : 1 ≤ d) {k : Fin d → ℤ} (hk : k ≠ 0)
    (i : Fin d → ℤ) :
    (3 : ℝ) ^ (-(d : ℤ)) * ‖k‖ ^ (-((d : ℝ) * Real.log 3 / Real.log 2)) ≤
      |poschelCantorSeq i - poschelCantorSeq (i - k)| := by
  have hd0 : 0 < d := hd
  obtain ⟨v₀, u₀, hv₀_dvd, hndvd, hδ_abs, hδ_zero, hδ_n1_or⟩ := poschel_flat_diff_props hd0 hk i
  let n₁ : ℕ := v₀ * d + u₀.val
  let δ : ℕ → ℝ := fun n ↦
    poschelChar (n / d + 1) (i ⟨n % d, Nat.mod_lt n hd0⟩) -
    poschelChar (n / d + 1) ((i - k) ⟨n % d, Nat.mod_lt n hd0⟩)
  have hb : (1 : ℝ) < 3 := by norm_num
  have hsum1 := summable_poschel_flat hd0 hb i
  have hsum2 := summable_poschel_flat hd0 hb (i - k)
  have hdiff_eq : poschelCantorSeq i - poschelCantorSeq (i - k) =
      2 * ∑' n : ℕ, δ n * (3 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) := by
    rw [poschelCantorSeq_def, poschelCantorSeq_def, ← mul_sub]
    change 2 * ((∑' v : ℕ, poschelShell 3 i v) - (∑' v : ℕ, poschelShell 3 (i - k) v)) = _
    rw [poschelShell_flatten hd0 hb i, poschelShell_flatten hd0 hb (i - k), ← hsum1.tsum_sub hsum2]
    congr 1; exact tsum_congr fun n ↦ by dsimp only [δ]; ring
  have hδ_n1 : |δ n₁| = 1 := by
    have h1 : δ n₁ = 1 ∨ δ n₁ = -1 := hδ_n1_or
    rcases h1 with h | h <;> rw [h] <;> norm_num
  let f : ℕ → ℝ := fun n ↦ δ n * (3 : ℝ) ^ (-((n + 1 : ℕ) : ℤ))
  have hf_sum : Summable f := (hsum1.sub hsum2).congr fun n ↦ by dsimp only [f, δ]; ring
  have hsplit : (∑' n : ℕ, f n) = f n₁ + ∑' m : ℕ, f (m + (n₁ + 1)) := by
    rw [← hf_sum.sum_add_tsum_nat_add (n₁ + 1), Finset.sum_range_succ]
    have hinit : (∑ n ∈ Finset.range n₁, f n) = 0 :=
      Finset.sum_eq_zero fun n hn ↦ by
        have hzn : δ n = 0 := hδ_zero n (Finset.mem_range.mp hn)
        dsimp only [f]; rw [hzn, zero_mul]
    rw [hinit, zero_add]
  have htail_le : |∑' m : ℕ, f (m + (n₁ + 1))| ≤ (1 / 2 : ℝ) * (3 : ℝ) ^ (-((n₁ + 1 : ℕ) : ℤ)) := by
    have hg_shift : Summable fun m : ℕ ↦
        ((3 : ℝ) ^ (-((n₁ + 1 : ℕ) : ℤ)) * (1 / 3 : ℝ)) * (1 / 3 : ℝ) ^ m :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hpt : ∀ m : ℕ, ‖f (m + (n₁ + 1))‖ ≤
        ((3 : ℝ) ^ (-((n₁ + 1 : ℕ) : ℤ)) * (1 / 3 : ℝ)) * (1 / 3 : ℝ) ^ m := fun m ↦ by
      dsimp only [f]
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 3) _)]
      have hpow : (3 : ℝ) ^ (-((m + (n₁ + 1) + 1 : ℕ) : ℤ)) =
          (3 : ℝ) ^ (-((n₁ + 1 : ℕ) : ℤ)) * (1 / 3 : ℝ) * (1 / 3 : ℝ) ^ m := by
        rw [zpow_neg_nat_eq_inv_pow, zpow_neg_nat_eq_inv_pow, ← inv_pow, ← inv_pow, one_div,
          show m + (n₁ + 1) + 1 = (n₁ + 1) + 1 + m by omega, pow_add, pow_add, pow_one]
      rw [hpow]
      exact mul_le_of_le_one_left (mul_nonneg (mul_nonneg (zpow_nonneg (by norm_num) _)
        (by norm_num)) (by positivity)) (hδ_abs _)
    have hnorm_sum := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpt hg_shift
    have hnorm_abs : |∑' m : ℕ, f (m + (n₁ + 1))| ≤ ∑' m : ℕ, ‖f (m + (n₁ + 1))‖ := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hnorm_sum
    calc |∑' m : ℕ, f (m + (n₁ + 1))| ≤ ∑' m : ℕ, ‖f (m + (n₁ + 1))‖ := hnorm_abs
      _ ≤ ∑' m : ℕ, ((3 : ℝ) ^ (-((n₁ + 1 : ℕ) : ℤ)) * (1 / 3 : ℝ)) * (1 / 3 : ℝ) ^ m :=
        Summable.tsum_le_tsum hpt hnorm_sum hg_shift
      _ = ((3 : ℝ) ^ (-((n₁ + 1 : ℕ) : ℤ)) * (1 / 3 : ℝ)) * (1 - 1 / 3 : ℝ)⁻¹ := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      _ = (1 / 2 : ℝ) * (3 : ℝ) ^ (-((n₁ + 1 : ℕ) : ℤ)) := by ring
  have hlead_abs : |f n₁| = (3 : ℝ) ^ (-((n₁ + 1 : ℕ) : ℤ)) := by
    dsimp only [f]
    rw [abs_mul, hδ_n1, one_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 3) _)]
  have hge_n1 :
      (3 : ℝ) ^ (-((n₁ + 1 : ℕ) : ℤ)) ≤ |poschelCantorSeq i - poschelCantorSeq (i - k)| := by
    rw [hdiff_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), hsplit]
    have htri : |f n₁| - |∑' m : ℕ, f (m + (n₁ + 1))| ≤ |f n₁ + ∑' m : ℕ, f (m + (n₁ + 1))| := by
      simpa only [abs_neg, sub_neg_eq_add] using
        abs_sub_abs_le_abs_sub (f n₁) (-(∑' m : ℕ, f (m + (n₁ + 1))))
    linarith
  have hpow_mono : (3 : ℝ) ^ (-((v₀ * d + d : ℕ) : ℤ)) ≤ (3 : ℝ) ^ (-((n₁ + 1 : ℕ) : ℤ)) := by
    rw [zpow_neg_nat_eq_inv_pow, zpow_neg_nat_eq_inv_pow]
    exact inv_anti₀ (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by have := u₀.isLt; dsimp only [n₁]; omega))
  have hnorm_bound : (3 : ℝ) ^ (-(d : ℤ)) * ‖k‖ ^ (-((d : ℝ) * Real.log 3 / Real.log 2)) ≤
      (3 : ℝ) ^ (-((v₀ * d + d : ℕ) : ℤ)) := by
    have h2v₀_le : (2 : ℝ) ^ v₀ ≤ ‖k‖ := two_pow_le_norm_of_two_adic (hv₀_dvd u₀) hndvd
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have h3pow : (3 : ℝ) ^ (v₀ * d) = ((2 : ℝ) ^ v₀) ^ ((d : ℝ) * Real.log 3 / Real.log 2) := by
      rw [← Real.rpow_natCast (3 : ℝ), ← Real.rpow_natCast (2 : ℝ),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3),
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      congr 1; have hne : Real.log 2 ≠ 0 := hlog2_pos.ne'; push_cast; field_simp
    have h3_le : (3 : ℝ) ^ (v₀ * d) ≤ ‖k‖ ^ ((d : ℝ) * Real.log 3 / Real.log 2) := by
      rw [h3pow]; exact Real.rpow_le_rpow (by positivity) h2v₀_le (by positivity)
    rw [zpow_neg_nat_eq_inv_pow, zpow_neg_nat_eq_inv_pow, Real.rpow_neg (norm_nonneg k),
      ← mul_inv, pow_add, mul_comm ((3 : ℝ) ^ (v₀ * d))]
    exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left h3_le (by positivity))
  exact (hnorm_bound.trans hpow_mono).trans hge_n1

/-- Pöschel's Cantor limit-periodic sequence `d'''` is `(d log_2 3, 3^{-d})`-distal for
`LimitPeriodicSeq d` for every dimension `1 ≤ d`. -/
theorem isDistalSeq_poschelCantorSeq {d : ℕ} (hd : 1 ≤ d) :
    IsDistalSeq (LimitPeriodicSeq d) ((d : ℝ) * Real.log 3 / Real.log 2) ((3 : ℝ) ^ (-(d : ℤ)))
      (fun i : Fin d → ℤ ↦ (poschelCantorSeq i : ℂ)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  exact isDistalSeq_of_limitPeriodic_diff_ge (by positivity) (by positivity)
    (poschelCantorSeq_mem_limitPeriodic d) fun hk i ↦ poschelCantorSeq_diff_ge hd hk i

/-- Monotonicity of `IsDistalSeq` in the Diophantine parameters (`τ₁ ≤ τ₂`, `γ₂ ≤ γ₁`). -/
theorem IsDistalSeq.mono_params {d : ℕ} {B : Type*} [NormedCommRing B] [NormedAlgebra ℂ B]
    [CompleteSpace B] [NormOneClass B] [TransInvSeqBanachAlgebra d B]
    {τ₁ τ₂ γ₁ γ₂ : ℝ} {p : (Fin d → ℤ) → ℂ} (hp : IsDistalSeq B τ₁ γ₁ p)
    (hτ : τ₁ ≤ τ₂) (hγ_pos : 0 < γ₂) (hγ : γ₂ ≤ γ₁) :
    IsDistalSeq B τ₂ γ₂ p := by
  refine ⟨lt_of_lt_of_le hp.tau_pos hτ, hγ_pos, fun k hk ↦ ?_⟩
  refine ⟨hp.diff_ne_zero hk, hp.invElem hk, hp.toSeq_invElem_apply hk, ?_⟩
  have h1 := hp.norm_invElem_le hk
  have hγ_inv : γ₁⁻¹ ≤ γ₂⁻¹ := inv_anti₀ hγ_pos hγ
  have hk1 : (1 : ℝ) ≤ ‖k‖ := one_le_norm_of_ne_zero hk
  have hpow : ‖k‖ ^ τ₁ ≤ ‖k‖ ^ τ₂ := Real.rpow_le_rpow_of_exponent_le hk1 hτ
  exact h1.trans (mul_le_mul hγ_inv hpow (by positivity) (by positivity))

/-- Common-parameter distality of `d''` at `(τ, γ) = (d log_2 3, 16^{-d})` for `1 ≤ d`. -/
theorem isDistalSeq_poschelDenseSeq_common {d : ℕ} (hd : 1 ≤ d) :
    IsDistalSeq (LimitPeriodicSeq d) ((d : ℝ) * Real.log 3 / Real.log 2) ((16 : ℝ) ^ (-(d : ℤ)))
      (fun i : Fin d → ℤ ↦ (poschelDenseSeq i : ℂ)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_le : Real.log 2 ≤ Real.log 3 := Real.log_le_log (by norm_num) (by norm_num)
  have hτ : (d : ℝ) ≤ (d : ℝ) * Real.log 3 / Real.log 2 := by
    rw [le_div_iff₀ hlog2]
    exact mul_le_mul_of_nonneg_left hlog_le (Nat.cast_nonneg d)
  exact (isDistalSeq_poschelDenseSeq hd).mono_params hτ (by positivity) le_rfl

/-- Common-parameter distality of `d'''` at `(τ, γ) = (d log_2 3, 16^{-d})` for `1 ≤ d`. -/
theorem isDistalSeq_poschelCantorSeq_common {d : ℕ} (hd : 1 ≤ d) :
    IsDistalSeq (LimitPeriodicSeq d) ((d : ℝ) * Real.log 3 / Real.log 2) ((16 : ℝ) ^ (-(d : ℤ)))
      (fun i : Fin d → ℤ ↦ (poschelCantorSeq i : ℂ)) := by
  have hγ : (16 : ℝ) ^ (-(d : ℤ)) ≤ (3 : ℝ) ^ (-(d : ℤ)) := by
    rw [zpow_neg_nat_eq_inv_pow, zpow_neg_nat_eq_inv_pow]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) (by norm_num) d)
  exact (isDistalSeq_poschelCantorSeq hd).mono_params le_rfl (by positivity) hγ

end Distality

/-! ### 4. Range closures and Lebesgue measure of the ternary Cantor set -/

section RangeClosures

/-- Given any finite bit vector `f : Fin N → Bool`, there exists `m : ℤ` whose first `N`
Pöschel indicators `χ_{A_{v+1}}(m)` match `f v`. -/
private lemma exists_int_poschelChar_eq (N : ℕ) (f : Fin N → Bool) :
    ∃ m : ℤ, ∀ v : Fin N, poschelChar (v.val + 1) m = if f v then 1 else 0 := by
  let a : ℕ → ℕ := fun v ↦
    if h : v < N then
      if Even v then (if f ⟨v, h⟩ then 1 else 0) else (if f ⟨v, h⟩ then 0 else 1)
    else 0
  let mNat : ℕ := ∑ v ∈ Finset.range N, a v * 2 ^ v
  refine ⟨(mNat : ℤ), fun v ↦ ?_⟩
  have hdiv_mod : (mNat / 2 ^ v.val) % 2 = a v.val := by
    have hsplit : mNat = (∑ j ∈ Finset.range v.val, a j * 2 ^ j) +
        2 ^ v.val * a v.val +
        2 ^ (v.val + 1) * (∑ j ∈ Finset.range (N - (v.val + 1)), a (v.val + 1 + j) * 2 ^ j) := by
      have h1 : N = (v.val + 1) + (N - (v.val + 1)) := by omega
      dsimp only [mNat]
      conv_lhs => rw [h1]
      rw [Finset.sum_range_add, Finset.sum_range_succ, mul_comm (a v.val), Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [pow_add]; ring
    have hlow_lt : (∑ j ∈ Finset.range v.val, a j * 2 ^ j) < 2 ^ v.val := by
      have hle : (∑ j ∈ Finset.range v.val, a j * 2 ^ j) ≤ ∑ j ∈ Finset.range v.val, 2 ^ j :=
        Finset.sum_le_sum fun j _ ↦ by
          have ha_le : a j ≤ 1 := by dsimp only [a]; split_ifs <;> omega
          simpa only [one_mul] using Nat.mul_le_mul_right (2 ^ j) ha_le
      have hgeom : (∑ j ∈ Finset.range v.val, 2 ^ j) + 1 = 2 ^ v.val := by
        induction v.val with
        | zero => simp
        | succ k ih => rw [Finset.sum_range_succ, pow_succ]; omega
      omega
    have h2v : 0 < 2 ^ v.val := by positivity
    have hdiv_eq : mNat / 2 ^ v.val =
        a v.val + 2 * (∑ j ∈ Finset.range (N - (v.val + 1)), a (v.val + 1 + j) * 2 ^ j) := by
      rw [hsplit, show 2 ^ (v.val + 1) = 2 ^ v.val * 2 by rw [pow_succ], mul_assoc, add_assoc,
        ← mul_add, Nat.add_mul_div_left _ _ h2v, Nat.div_eq_of_lt hlow_lt, zero_add]
    have ha_lt : a v.val < 2 := by dsimp only [a]; split_ifs <;> omega
    rw [hdiv_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha_lt]
  have hmem : (mNat : ℤ) ∈ poschelSet (v.val + 1) ↔ f v = true := by
    have hint_div : ((mNat : ℤ) / (2 ^ v.val : ℤ)) % 2 = (a v.val : ℤ) := by
      rw [show (mNat : ℤ) / (2 ^ v.val : ℤ) = ((mNat / 2 ^ v.val : ℕ) : ℤ) by
        exact_mod_cast (Int.natCast_ediv mNat (2 ^ v.val)).symm]
      simpa only [Nat.cast_ofNat, hdiv_mod] using (Int.natCast_mod (mNat / 2 ^ v.val) 2).symm
    rw [mem_poschelSet_succ_iff_ediv_emod, hint_div]
    dsimp only [a]; simp only [v.isLt, ↓reduceDIte]
    by_cases hev : Even v.val <;> cases hfv : f v <;> simp [hev]
  classical
  rw [poschelChar_def]
  cases hfv : f v <;> simp [hmem, hfv]

/-- Matching the first `N * d` binary digits in `Fin d → ℤ` simultaneously across coordinates. -/
private lemma exists_idx_poschelChar_eq {d : ℕ} (hd : 0 < d) (N : ℕ) (bits : ℕ → Bool) :
    ∃ i : Fin d → ℤ, ∀ n < N * d,
      poschelChar (n / d + 1) (i ⟨n % d, Nat.mod_lt n hd⟩) = if bits n then 1 else 0 := by
  have hex : ∀ u : Fin d, ∃ m : ℤ, ∀ v : Fin N,
      poschelChar (v.val + 1) m = if bits (v.val * d + u.val) then 1 else 0 := fun u ↦
    exists_int_poschelChar_eq N fun v ↦ bits (v.val * d + u.val)
  choose i hi using hex
  refine ⟨i, fun n hn ↦ ?_⟩
  have hdiv_lt : n / d < N := (Nat.div_lt_iff_lt_mul hd).mpr hn
  have hrec := hi ⟨n % d, Nat.mod_lt n hd⟩ ⟨n / d, hdiv_lt⟩
  have heq : (n / d) * d + n % d = n := by rw [mul_comm]; exact Nat.div_add_mod n d
  simpa only [heq] using hrec

/-- Binary digit sequence of `poschelDenseSeq i` in base `2`. -/
private noncomputable def poschelBinDigits {d : ℕ} (hd : 0 < d) (i : Fin d → ℤ) (n : ℕ) : Fin 2 :=
  by classical
  exact if i ⟨n % d, Nat.mod_lt n hd⟩ ∈ poschelSet (n / d + 1) then 1 else 0

/-- Ternary digit sequence of `poschelCantorSeq i` in base `3` using only `{0, 2}`. -/
private noncomputable def poschelTerDigits {d : ℕ} (hd : 0 < d) (i : Fin d → ℤ) (n : ℕ) : Fin 3 :=
  by classical
  exact if i ⟨n % d, Nat.mod_lt n hd⟩ ∈ poschelSet (n / d + 1) then 2 else 0

private lemma poschelDenseSeq_eq_ofDigits {d : ℕ} (hd : 0 < d) (i : Fin d → ℤ) :
    poschelDenseSeq i = Real.ofDigits (poschelBinDigits hd i) := by
  rw [poschelDenseSeq_def, Real.ofDigits]
  change (∑' v : ℕ, poschelShell 2 i v) = _
  rw [poschelShell_flatten hd (by norm_num : (1 : ℝ) < 2) i]
  refine tsum_congr fun n ↦ ?_
  classical
  simp only [poschelChar_def, poschelBinDigits, Real.ofDigitsTerm, zpow_neg_nat_eq_inv_pow]
  split_ifs <;> simp

private lemma poschelCantorSeq_eq_ofDigits {d : ℕ} (hd : 0 < d) (i : Fin d → ℤ) :
    poschelCantorSeq i = Real.ofDigits (poschelTerDigits hd i) := by
  rw [poschelCantorSeq_def, Real.ofDigits]
  change 2 * (∑' v : ℕ, poschelShell 3 i v) = _
  rw [poschelShell_flatten hd (by norm_num : (1 : ℝ) < 3) i, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  classical
  simp only [poschelChar_def, poschelTerDigits, Real.ofDigitsTerm, zpow_neg_nat_eq_inv_pow]
  split_ifs <;> simp

private lemma exists_pow_inv_lt {d : ℕ} (hd : 1 ≤ d) {b : ℝ} (hb : 1 < b) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, (b ^ (N * d))⁻¹ < ε := by
  have htend : Filter.Tendsto (fun N : ℕ ↦ (b ^ (N * d))⁻¹) Filter.atTop (nhds 0) := by
    have hpow : (fun N : ℕ ↦ (b ^ (N * d))⁻¹) = fun N : ℕ ↦ (b⁻¹ ^ d) ^ N := by
      ext N; rw [← inv_pow, ← pow_mul, mul_comm d N]
    rw [hpow]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hb) (Nat.one_le_iff_ne_zero.mp hd))
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend ε hε
  refine ⟨N, ?_⟩
  have h1 := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at h1; exact h1

/-- Closure of the range of `d''` is `[0, 1]` for every dimension `1 ≤ d`. -/
theorem closure_range_poschelDenseSeq {d : ℕ} (hd : 1 ≤ d) :
    closure (Set.range (poschelDenseSeq (d := d))) = Set.Icc (0 : ℝ) 1 := by
  have hd0 : 0 < d := hd
  refine Set.Subset.antisymm ?_ ?_
  · refine closure_minimal ?_ isClosed_Icc
    rintro _ ⟨i, rfl⟩
    rw [poschelDenseSeq_eq_ofDigits hd0 i]
    exact ⟨Real.ofDigits_nonneg _, Real.ofDigits_le_one _⟩
  · intro x hx
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨N, hN_lt⟩ := exists_pow_inv_lt hd (by norm_num : (1 : ℝ) < 2) hε
    have hex_digs : ∃ digs : ℕ → Fin 2, Real.ofDigits digs = x := by
      by_cases hx1 : x = 1
      · refine ⟨fun _ ↦ 1, ?_⟩
        rw [hx1, Real.ofDigits]
        have hterm : ∀ n : ℕ, Real.ofDigitsTerm (fun _ : ℕ ↦ (1 : Fin 2)) n =
            (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := fun n ↦ by
          simp only [Real.ofDigitsTerm, Fin.val_one, Nat.cast_one, one_mul, pow_succ', mul_inv,
            ← inv_pow, one_div, Nat.cast_ofNat]
        simp_rw [hterm]
        rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
      · exact ⟨Real.digits x 2, Real.ofDigits_digits (by norm_num) ⟨hx.1, lt_of_le_of_ne hx.2 hx1⟩⟩
    obtain ⟨digs, hof⟩ := hex_digs
    obtain ⟨i, hi⟩ := exists_idx_poschelChar_eq hd0 N fun n ↦ decide (digs n = 1)
    refine ⟨poschelDenseSeq i, ⟨i, rfl⟩, ?_⟩
    rw [Real.dist_eq, ← hof, poschelDenseSeq_eq_ofDigits hd0 i]
    refine lt_of_le_of_lt (Real.abs_ofDigits_sub_ofDigits_le (n := N * d) fun n hn ↦ ?_) hN_lt
    have hchar := hi n hn
    have hor : (digs n).val = 0 ∨ (digs n).val = 1 := by have := (digs n).isLt; omega
    classical
    rcases hor with h0 | h1
    · have hd0' : digs n = 0 := Fin.ext h0
      have hnot : i ⟨n % d, Nat.mod_lt n hd0⟩ ∉ poschelSet (n / d + 1) :=
        (poschelChar_eq_zero_iff _ _).mp (by simpa [hd0'] using hchar)
      simp [poschelBinDigits, hd0', hnot]
    · have hd1' : digs n = 1 := Fin.ext h1
      have hyes : i ⟨n % d, Nat.mod_lt n hd0⟩ ∈ poschelSet (n / d + 1) :=
        (poschelChar_eq_one_iff _ _).mp (by simpa [hd1'] using hchar)
      simp [poschelBinDigits, hd1', hyes]

/-- Closure of the range of `d'''` is the ternary Cantor set `cantorSet` for every `1 ≤ d`. -/
theorem closure_range_poschelCantorSeq {d : ℕ} (hd : 1 ≤ d) :
    closure (Set.range (poschelCantorSeq (d := d))) = cantorSet := by
  have hd0 : 0 < d := hd
  refine Set.Subset.antisymm ?_ ?_
  · refine closure_minimal ?_ isClosed_cantorSet
    rintro _ ⟨i, rfl⟩
    rw [poschelCantorSeq_eq_ofDigits hd0 i]
    refine ofDigits_zero_two_sequence_mem_cantorSet fun n ↦ ?_
    classical
    dsimp only [poschelTerDigits]; split_ifs <;> decide
  · intro x hx
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨N, hN_lt⟩ := exists_pow_inv_lt hd (by norm_num : (1 : ℝ) < 3) hε
    let a : ℕ → Fin 3 := (cantorToTernary x).get
    obtain ⟨i, hi⟩ := exists_idx_poschelChar_eq hd0 N fun n ↦ decide (a n = 2)
    refine ⟨poschelCantorSeq i, ⟨i, rfl⟩, ?_⟩
    have hof : Real.ofDigits a = x := ofDigits_cantorToTernary hx
    rw [Real.dist_eq, ← hof, poschelCantorSeq_eq_ofDigits hd0 i]
    refine lt_of_le_of_lt (Real.abs_ofDigits_sub_ofDigits_le (n := N * d) fun n hn ↦ ?_) hN_lt
    have hchar := hi n hn
    have hor : (a n).val = 0 ∨ (a n).val = 2 := by
      have hlt := (a n).isLt
      have hne : (a n).val ≠ 1 := fun h ↦ cantorToTernary_ne_one (x := x) (n := n) (Fin.ext h)
      omega
    classical
    rcases hor with h0 | h2
    · have ha0 : a n = 0 := Fin.ext h0
      have hnot : i ⟨n % d, Nat.mod_lt n hd0⟩ ∉ poschelSet (n / d + 1) :=
        (poschelChar_eq_zero_iff _ _).mp (by simpa [ha0] using hchar)
      simp [poschelTerDigits, ha0, hnot]
    · have ha2 : a n = 2 := Fin.ext h2
      have hyes : i ⟨n % d, Nat.mod_lt n hd0⟩ ∈ poschelSet (n / d + 1) :=
        (poschelChar_eq_one_iff _ _).mp (by simpa [ha2] using hchar)
      simp [poschelTerDigits, ha2, hyes]

/-- Volume bound for the `n`-th pre-Cantor set: `volume (preCantorSet n) ≤ (2 / 3)^n`. -/
private lemma volume_preCantorSet_le (n : ℕ) :
    volume (preCantorSet n) ≤ ENNReal.ofReal ((2 / 3 : ℝ) ^ n) := by
  induction n with
  | zero => simp [Real.volume_Icc]
  | succ n ih =>
    rw [preCantorSet_succ]
    have hscale1 : volume ((· / 3) '' preCantorSet n) =
        ENNReal.ofReal (1 / 3 : ℝ) * volume (preCantorSet n) := by
      have hpre : ((· / 3) '' preCantorSet n) = (fun x : ℝ ↦ (3 : ℝ) * x) ⁻¹' preCantorSet n := by
        ext z; simp only [Set.mem_image, Set.mem_preimage]
        exact ⟨fun ⟨x, hx, hxz⟩ ↦ by rwa [← hxz, mul_div_cancel₀ _ (by norm_num)],
          fun hz ↦ ⟨3 * z, hz, by ring⟩⟩
      rw [hpre, Real.volume_preimage_mul_left (by norm_num : (3 : ℝ) ≠ 0),
        abs_of_pos (by norm_num : (0 : ℝ) < (3 : ℝ)⁻¹), one_div]
    have hscale2 : volume ((fun x : ℝ ↦ (2 + x) / 3) '' preCantorSet n) =
        ENNReal.ofReal (1 / 3 : ℝ) * volume (preCantorSet n) := by
      have hpre : ((fun x : ℝ ↦ (2 + x) / 3) '' preCantorSet n) =
          (fun x : ℝ ↦ (-2 / 3 : ℝ) + x) ⁻¹' ((· / 3) '' preCantorSet n) := by
        ext z; simp only [Set.mem_image, Set.mem_preimage]
        exact ⟨fun ⟨x, hx, hxz⟩ ↦ ⟨x, hx, by linarith⟩, fun ⟨x, hx, hxz⟩ ↦ ⟨x, hx, by linarith⟩⟩
      rw [hpre, measure_preimage_add, hscale1]
    calc
      volume ((· / 3) '' preCantorSet n ∪ (fun x : ℝ ↦ (2 + x) / 3) '' preCantorSet n)
          ≤ volume ((· / 3) '' preCantorSet n) +
            volume ((fun x : ℝ ↦ (2 + x) / 3) '' preCantorSet n) := measure_union_le _ _
      _ = ENNReal.ofReal (1 / 3 : ℝ) * volume (preCantorSet n) +
            ENNReal.ofReal (1 / 3 : ℝ) * volume (preCantorSet n) := by rw [hscale1, hscale2]
      _ = ENNReal.ofReal (2 / 3 : ℝ) * volume (preCantorSet n) := by
        rw [← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
      _ ≤ ENNReal.ofReal (2 / 3 : ℝ) * ENNReal.ofReal ((2 / 3 : ℝ) ^ n) := mul_le_mul_right ih _
      _ = ENNReal.ofReal ((2 / 3 : ℝ) ^ (n + 1)) := by
        rw [← ENNReal.ofReal_mul (by norm_num), pow_succ']

/-- The ternary Cantor set `cantorSet` has Lebesgue measure zero. -/
theorem volume_cantorSet : volume cantorSet = 0 := by
  refine le_antisymm ?_ (bot_le : (0 : ENNReal) ≤ volume cantorSet)
  have hle : ∀ n : ℕ, volume cantorSet ≤ ENNReal.ofReal ((2 / 3 : ℝ) ^ n) := fun n ↦
    (measure_mono (Set.iInter_subset preCantorSet n)).trans (volume_preCantorSet_le n)
  have htend : Filter.Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((2 / 3 : ℝ) ^ n))
      Filter.atTop (nhds (ENNReal.ofReal 0)) :=
    (ENNReal.continuous_ofReal.tendsto 0).comp
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  rw [ENNReal.ofReal_zero] at htend
  exact ge_of_tendsto htend (Filter.Eventually.of_forall hle)

end RangeClosures

end Papers.arxiv_2201_07405
end
