module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. Chaouchi, M. Kostić, D. Velinov,
   "Metrical almost periodicity: Levitan and Bebutov concepts", arXiv:2209.13576,
   https://arxiv.org/abs/2209.13576. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_13576.Defs

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.Real.Irrational
import Papers.arxiv_2209_13576.MultiDimLevitan
import TauCeti.Analysis.Fourier.Kronecker

/-!
# Classical Almost Periodicity Bridges, Global Restriction, and Metrical Embeddings

Formalization of classical Bohr almost periodicity and uniform recurrence bridges
(`main.tex:83–94`, `344–345`), global-to-compact pseudometric restriction specialization
(`main.tex:338–342`), and continuous/super embeddings, `arctan` metrics, and Levitan's unbounded
reciprocal function from Example 2.10(i)–(ii) (`main.tex:404–421`) of B. Chaouchi, M. Kostić,
and D. Velinov (`arXiv:2209.13576v1`).

## Main declarations

- `IsBohrAlmostPeriodicEuclid`, `IsUniformlyRecurrentEuclid`,
  `IsBohrAlmostPeriodicEuclid.isUniformlyRecurrentEuclid`,
  `IsLevitanPreAlmostPeriodic.isUniformlyPoissonStable`,
  `IsLevitanNAlmostPeriodic.isUniformlyPoissonStable`: classical Bohr/uniform recurrence bridges.
- `restrictToCompact`, `globalWeightedPhiDiff`, `pseudonorm_restrictToCompact_le`,
  `isLevitanAlmostPeriodic_of_global`, `isBebutovUniformlyRecurrent_of_global`,
  `isLevitanNormal_of_global`: global-to-compact pseudometric restriction specialization.
- `levitanAlmostPeriodic_of_continuous_embedding`,
  `bebutovUniformlyRecurrent_of_continuous_embedding`, `levitanReciprocalFun`,
  `unbounded_levitanReciprocalFun`, `isLevitanNAlmostPeriodic_levitanReciprocalFun`,
  `levitanAlmostPeriodic_of_continuous_super_embedding`,
  `bebutovUniformlyRecurrent_of_continuous_super_embedding`,
  `arctanContinuousMetric_pseudonorm_le_supBounded`, `arctanContinuousMetric_approx`:
  Example 2.10(i)–(ii).

## Source correspondence

- `main.tex` lines 83–94, 338–345, and 404–421.
-/

public section

namespace Papers.arxiv_2209_13576

open Filter Metric Set Topology
open scoped ENNReal NNReal

private lemma pseudonorm_congr {α : Type*} (P : NonnegPseudometricSpace α) {g₁ g₂ : α → ℝ≥0}
    (h : g₁ = g₂) (hg₁ : g₁ ∈ P.carrier) (hg₂ : g₂ ∈ P.carrier) :
    pseudonorm P g₁ hg₁ = pseudonorm P g₂ hg₂ := by subst h; rfl

/-! ### 1. Classical Bohr Almost Periodicity, Uniform Recurrence, and Bridges (`main.tex:83–94`)
-/

section ClassicalAPAndBridges
variable {n : ℕ} {Y : Type*} [NormedAddCommGroup Y] {F : EuclideanSpace ℝ (Fin n) → Y}

/-- Classical Bohr almost periodicity of `F : ℝ^n → Y` (`main.tex:83–88`). -/
def IsBohrAlmostPeriodicEuclid (F : EuclideanSpace ℝ (Fin n) → Y) : Prop :=
  Continuous F ∧ ∀ ε : ℝ, 0 < ε →
    AlmostPeriodic.IsRelativelyDenseEuclid {τ | ∀ t, ‖F (t + τ) - F t‖ ≤ ε}

theorem isBohrAlmostPeriodicEuclid_iff : IsBohrAlmostPeriodicEuclid F ↔
    Continuous F ∧ ∀ ε : ℝ, 0 < ε →
      AlmostPeriodic.IsRelativelyDenseEuclid {τ | ∀ t, ‖F (t + τ) - F t‖ ≤ ε} := by rfl

theorem IsBohrAlmostPeriodicEuclid.isLevitanPreAlmostPeriodic
    (hF : IsBohrAlmostPeriodicEuclid F) : IsLevitanPreAlmostPeriodic F := by
  rcases isBohrAlmostPeriodicEuclid_iff.mp hF with ⟨hcont, hap⟩
  exact isLevitanPreAlmostPeriodic_iff.mpr ⟨hcont, fun _ _ ε hε ↦
    (hap ε hε).mono fun _ hτ ↦ mem_almostPeriodSet_iff.mpr fun t _ ↦ hτ t⟩

theorem IsBohrAlmostPeriodicEuclid.isLevitanNAlmostPeriodic
    (hF : IsBohrAlmostPeriodicEuclid F) : IsLevitanNAlmostPeriodic F := by
  rcases isBohrAlmostPeriodicEuclid_iff.mp hF with ⟨_, hap⟩
  refine isLevitanNAlmostPeriodic_iff.mpr ⟨hF.isLevitanPreAlmostPeriodic,
    fun ε _ ↦ {τ | ∀ t, ‖F (t + τ) - F t‖ ≤ ε}, fun _ _ ε hε ↦ ?_⟩
  refine ⟨hap ε hε, fun _ hτ ↦ mem_almostPeriodSet_iff.mpr fun t _ ↦ hτ t, ε / 2, half_pos hε,
    fun a ha b hb ↦ ⟨fun t ↦ ?_, fun t ↦ ?_⟩⟩
  · rw [show t + (a + b) = (t + a) + b by abel]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (F (t + a)) _).trans
      (by linarith [hb (t + a), ha t])
  · have hb' : ‖F (t + a - b) - F (t + a)‖ ≤ ε / 2 := by
      rw [norm_sub_rev]; simpa [sub_eq_add_neg, add_assoc] using hb (t + a - b)
    rw [show t + (a - b) = t + a - b by abel]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (F (t + a)) _).trans (by linarith [hb', ha t])

/-- Classical uniform recurrence of `F : ℝ^n → Y` (`main.tex:92–93`). -/
def IsUniformlyRecurrentEuclid (F : EuclideanSpace ℝ (Fin n) → Y) : Prop :=
  Continuous F ∧ ∃ τ : ℕ → EuclideanSpace ℝ (Fin n), Tendsto (fun k ↦ ‖τ k‖) atTop atTop ∧
    ∀ ε : ℝ, 0 < ε → ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ t, ‖F (t + τ k) - F t‖ ≤ ε

theorem isUniformlyRecurrentEuclid_iff : IsUniformlyRecurrentEuclid F ↔
    Continuous F ∧ ∃ τ : ℕ → EuclideanSpace ℝ (Fin n), Tendsto (fun k ↦ ‖τ k‖) atTop atTop ∧
      ∀ ε : ℝ, 0 < ε → ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ t, ‖F (t + τ k) - F t‖ ≤ ε := by rfl

/-- When `n ≥ 1`, every classical Bohr almost periodic function on `ℝ^n` is uniformly
recurrent (`main.tex:93`). -/
theorem IsBohrAlmostPeriodicEuclid.isUniformlyRecurrentEuclid [NeZero n]
    (hF : IsBohrAlmostPeriodicEuclid F) : IsUniformlyRecurrentEuclid F := by
  rcases isBohrAlmostPeriodicEuclid_iff.mp hF with ⟨hcont, hap⟩
  have hex : ∀ m : ℕ, ∃ τ : EuclideanSpace ℝ (Fin n), (m : ℝ) ≤ ‖τ‖ ∧
      ∀ t, ‖F (t + τ) - F t‖ ≤ 1 / ((m : ℝ) + 1) := fun m ↦ by
    rcases AlmostPeriodic.isRelativelyDenseEuclid_iff.mp
      (hap (1 / ((m : ℝ) + 1)) (by positivity)) with ⟨l, _, hball⟩
    let i₀ : Fin n := ⟨0, NeZero.pos n⟩
    let t₀ : EuclideanSpace ℝ (Fin n) := (l + m) • EuclideanSpace.single i₀ (1 : ℝ)
    rcases hball t₀ with ⟨τ, hτmem, hτball⟩
    have ht₀ : ‖t₀‖ = l + m := by
      rw [norm_smul, (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin n)).1 i₀, mul_one,
        Real.norm_of_nonneg (by positivity)]
    have hd : ‖τ - t₀‖ ≤ l := by simpa [dist_eq_norm] using mem_closedBall.mp hτball
    have htri : ‖t₀‖ ≤ ‖τ‖ + ‖τ - t₀‖ := by
      have := norm_add_le τ (t₀ - τ); rwa [add_sub_cancel, norm_sub_rev] at this
    exact ⟨τ, by linarith, hτmem⟩
  choose τ hnorm hmem using hex
  refine isUniformlyRecurrentEuclid_iff.mpr
    ⟨hcont, τ, tendsto_atTop_mono hnorm tendsto_natCast_atTop_atTop, fun ε hε ↦ ?_⟩
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt (1 / ε)
  refine ⟨k₀, fun k hk t ↦ (hmem k t).trans ?_⟩
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
  nlinarith [(div_lt_iff₀ hε).mp hk₀, show (k₀ : ℝ) ≤ k from Nat.cast_le.mpr hk]

theorem IsUniformlyRecurrentEuclid.isUniformlyPoissonStable
    (hF : IsUniformlyRecurrentEuclid F) : IsUniformlyPoissonStable F := by
  rcases isUniformlyRecurrentEuclid_iff.mp hF with ⟨hcont, τ, hnorm, hconv⟩
  refine isUniformlyPoissonStable_iff.mpr ⟨hcont, τ, hnorm, fun _ _ ε hε ↦ ?_⟩
  rcases hconv ε hε with ⟨k₀, hk₀⟩; exact ⟨k₀, fun k hk t _ ↦ hk₀ k hk t⟩

/-- When `n ≥ 1`, every Levitan pre-almost periodic function on `ℝ^n` is uniformly Poisson
stable. -/
theorem IsLevitanPreAlmostPeriodic.isUniformlyPoissonStable [NeZero n]
    (hF : IsLevitanPreAlmostPeriodic F) : IsUniformlyPoissonStable F := by
  rcases isLevitanPreAlmostPeriodic_iff.mp hF with ⟨hcont, hpre⟩
  have hex : ∀ m : ℕ, ∃ τ : EuclideanSpace ℝ (Fin n), (m : ℝ) ≤ ‖τ‖ ∧
      τ ∈ almostPeriodSet F (1 / ((m : ℝ) + 1)) ((m : ℝ) + 1) := fun m ↦ by
    rcases AlmostPeriodic.isRelativelyDenseEuclid_iff.mp
      (hpre ((m : ℝ) + 1) (by positivity) (1 / ((m : ℝ) + 1)) (by positivity)) with ⟨l, _, hball⟩
    let i₀ : Fin n := ⟨0, NeZero.pos n⟩
    let t₀ : EuclideanSpace ℝ (Fin n) := (l + m) • EuclideanSpace.single i₀ (1 : ℝ)
    rcases hball t₀ with ⟨τ, hτmem, hτball⟩
    have ht₀ : ‖t₀‖ = l + m := by
      rw [norm_smul, (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin n)).1 i₀, mul_one,
        Real.norm_of_nonneg (by positivity)]
    have hd : ‖τ - t₀‖ ≤ l := by simpa [dist_eq_norm] using mem_closedBall.mp hτball
    have htri : ‖t₀‖ ≤ ‖τ‖ + ‖τ - t₀‖ := by
      have := norm_add_le τ (t₀ - τ); rwa [add_sub_cancel, norm_sub_rev] at this
    exact ⟨τ, by linarith, hτmem⟩
  choose τ hnorm hmem using hex
  refine isUniformlyPoissonStable_iff.mpr
    ⟨hcont, τ, tendsto_atTop_mono hnorm tendsto_natCast_atTop_atTop, fun K hK ε hε ↦ ?_⟩
  rcases hK.isBounded.subset_closedBall 0 with ⟨R, hR⟩
  obtain ⟨m₁, hm₁⟩ := exists_nat_gt R; obtain ⟨m₂, hm₂⟩ := exists_nat_gt (1 / ε)
  refine ⟨max m₁ m₂, fun k hk t ht ↦ ?_⟩
  have htn : ‖t‖ ≤ (k : ℝ) + 1 := by
    have := mem_closedBall_zero_iff.mp (hR ht)
    have : (m₁ : ℝ) ≤ k := Nat.cast_le.mpr ((le_max_left m₁ m₂).trans hk)
    linarith
  refine (mem_almostPeriodSet_iff.mp (hmem k) t htn).trans ?_
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
  nlinarith [(div_lt_iff₀ hε).mp hm₂,
    show (m₂ : ℝ) ≤ k from Nat.cast_le.mpr ((le_max_right m₁ m₂).trans hk)]

/-- When `n ≥ 1`, every multi-dimensional Levitan `N`-almost periodic function on `ℝ^n` is
uniformly Poisson stable (`main.tex:344–345`). -/
theorem IsLevitanNAlmostPeriodic.isUniformlyPoissonStable [NeZero n]
    (hF : IsLevitanNAlmostPeriodic F) : IsUniformlyPoissonStable F := by
  have hstrong : IsStronglyLevitanNAlmostPeriodic F :=
    isLevitanNAlmostPeriodicType1_iff_isStronglyLevitanNAlmostPeriodic.mp
      (isLevitanNAlmostPeriodic_iff_type1.mp hF)
  have hpre : IsLevitanPreAlmostPeriodic F :=
    (isStronglyLevitanNAlmostPeriodic_iff.mp hstrong).1
  simpa only [isUniformlyPoissonStable_iff] using hpre.isUniformlyPoissonStable

end ClassicalAPAndBridges

/-! ### 2. Global-to-Compact Pseudometric Restriction Specialization (`main.tex:338–342`) -/

section GlobalRestriction
variable {n : ℕ} {X Y : Type*} [NormedAddCommGroup Y] {Λ Λ' : Set (EuclideanSpace ℝ (Fin n))}
  {φ : ℝ≥0 → ℝ≥0} {𝔽_glob : ↥Λ → ℝ≥0} {𝔽 : CompactWeightFamily Λ} {ℬ : Set (Set X)}
  {ρ : Set (Y × Y)} {P_glob : NonnegPseudometricSpace ↥Λ} {P : CompactMetricFamily Λ}
  {F : EuclideanSpace ℝ (Fin n) → X → Y}

/-- Restriction of `f : ↥Λ → ℝ≥0` to `↥(K ∩ Λ)`. -/
def restrictToCompact (Λ K : Set (EuclideanSpace ℝ (Fin n))) (f : ↥Λ → ℝ≥0) :
    ↥(K ∩ Λ) → ℝ≥0 := fun t ↦ f ⟨t.1, t.2.2⟩

theorem restrictToCompact_def (Λ K : Set (EuclideanSpace ℝ (Fin n))) (f : ↥Λ → ℝ≥0) :
    restrictToCompact Λ K f = fun t ↦ f ⟨t.1, t.2.2⟩ := by rfl

@[simp] theorem restrictToCompact_apply (Λ K : Set (EuclideanSpace ℝ (Fin n))) (f : ↥Λ → ℝ≥0)
    (t : ↥(K ∩ Λ)) : restrictToCompact Λ K f t = f ⟨t.1, t.2.2⟩ := by rfl

/-- Global weighted `φ`-difference on `↥Λ`. -/
def globalWeightedPhiDiff (Λ : Set (EuclideanSpace ℝ (Fin n))) (φ : ℝ≥0 → ℝ≥0)
    (𝔽_glob : ↥Λ → ℝ≥0) (f g : EuclideanSpace ℝ (Fin n) → Y) : ↥Λ → ℝ≥0 :=
  fun t ↦ 𝔽_glob t * φ ‖f t.1 - g t.1‖₊

theorem globalWeightedPhiDiff_def (Λ : Set (EuclideanSpace ℝ (Fin n))) (φ : ℝ≥0 → ℝ≥0)
    (𝔽_glob : ↥Λ → ℝ≥0) (f g : EuclideanSpace ℝ (Fin n) → Y) :
    globalWeightedPhiDiff Λ φ 𝔽_glob f g = fun t ↦ 𝔽_glob t * φ ‖f t.1 - g t.1‖₊ := by rfl

@[simp] theorem globalWeightedPhiDiff_apply (Λ : Set (EuclideanSpace ℝ (Fin n))) (φ : ℝ≥0 → ℝ≥0)
    (𝔽_glob : ↥Λ → ℝ≥0) (f g : EuclideanSpace ℝ (Fin n) → Y) (t : ↥Λ) :
    globalWeightedPhiDiff Λ φ 𝔽_glob f g t = 𝔽_glob t * φ ‖f t.1 - g t.1‖₊ := by rfl

private lemma restrictToCompact_globalWeightedPhiDiff
    (h𝔽 : ∀ K (hK : IsCompactInter Λ K) (t : ↥(K ∩ Λ)), 𝔽 K hK t = 𝔽_glob ⟨t.1, t.2.2⟩)
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompactInter Λ K)
    (f g : EuclideanSpace ℝ (Fin n) → Y) :
    weightedPhiDiff φ (𝔽 K hK) f g =
      restrictToCompact Λ K (globalWeightedPhiDiff Λ φ 𝔽_glob f g) := by
  ext t; simp [h𝔽 K hK t]

/-- Pseudonorm bound induced by `d_K(res_K f, res_K g) ≤ c_K d_glob(f, g)` (`main.tex:339`). -/
theorem pseudonorm_restrictToCompact_le
    (hmem : ∀ K (hK : IsCompactInter Λ K) {f : ↥Λ → ℝ≥0},
      f ∈ P_glob.carrier → restrictToCompact Λ K f ∈ (P K hK).carrier)
    (hdist : ∀ K (hK : IsCompactInter Λ K), ∃ cK : ℝ, 0 < cK ∧
      ∀ (f g : ↥Λ → ℝ≥0) (hf : f ∈ P_glob.carrier) (hg : g ∈ P_glob.carrier),
        @dist _ (P K hK).instPseudoMetric.toDist
          ⟨restrictToCompact Λ K f, hmem K hK hf⟩ ⟨restrictToCompact Λ K g, hmem K hK hg⟩ ≤
          cK * @dist _ P_glob.instPseudoMetric.toDist ⟨f, hf⟩ ⟨g, hg⟩)
    (K : Set (EuclideanSpace ℝ (Fin n))) (hK : IsCompactInter Λ K) :
    ∃ cK : ℝ, 0 < cK ∧ ∀ {f : ↥Λ → ℝ≥0} (hf : f ∈ P_glob.carrier),
      pseudonorm (P K hK) (restrictToCompact Λ K f) (hmem K hK hf) ≤
        cK * pseudonorm P_glob f hf := by
  rcases hdist K hK with ⟨cK, hcK, hd⟩; refine ⟨cK, hcK, fun {f} hf ↦ ?_⟩
  rw [pseudonorm_def, pseudonorm_def]
  have hz := hd f 0 hf P_glob.zero_mem
  have hsub : (⟨restrictToCompact Λ K 0, hmem K hK P_glob.zero_mem⟩ : (P K hK).carrier) =
      ⟨0, (P K hK).zero_mem⟩ := Subtype.ext (by ext; rfl)
  rwa [hsub] at hz

/-- Global metrical Levitan almost periodicity implies `IsLevitanAlmostPeriodic`
(`main.tex:338–342`). -/
theorem isLevitanAlmostPeriodic_of_global
    (h𝔽 : ∀ K (hK : IsCompactInter Λ K) (t : ↥(K ∩ Λ)), 𝔽 K hK t = 𝔽_glob ⟨t.1, t.2.2⟩)
    (hmem : ∀ K (hK : IsCompactInter Λ K) {f : ↥Λ → ℝ≥0},
      f ∈ P_glob.carrier → restrictToCompact Λ K f ∈ (P K hK).carrier)
    (hdist : ∀ K (hK : IsCompactInter Λ K), ∃ cK : ℝ, 0 < cK ∧
      ∀ (f g : ↥Λ → ℝ≥0) (hf : f ∈ P_glob.carrier) (hg : g ∈ P_glob.carrier),
        @dist _ (P K hK).instPseudoMetric.toDist
          ⟨restrictToCompact Λ K f, hmem K hK hf⟩ ⟨restrictToCompact Λ K g, hmem K hK hg⟩ ≤
          cK * @dist _ P_glob.instPseudoMetric.toDist ⟨f, hf⟩ ⟨g, hg⟩)
    (hglob : ∀ B ∈ ℬ, ∀ ε : ℝ, 0 < ε → ∃ l : ℝ, 0 < l ∧ ∀ t₀ ∈ Λ',
      ∃ τ ∈ closedBall t₀ l ∩ Λ', ∃ y : EuclideanSpace ℝ (Fin n) → X → Y,
        (∀ t ∈ Λ, ∀ x ∈ B, y t x ∈ relImage ρ (F t x)) ∧
        ∃ hm : ∀ x ∈ B, globalWeightedPhiDiff Λ φ 𝔽_glob (fun t ↦ F (t + τ) x) (y · x) ∈
            P_glob.carrier,
          supPseudonormOn P_glob B
            (fun x ↦ globalWeightedPhiDiff Λ φ 𝔽_glob (fun t ↦ F (t + τ) x) (y · x)) hm ≤
            ENNReal.ofReal ε) :
    IsLevitanAlmostPeriodic Λ Λ' φ 𝔽 ℬ ρ P F := by
  refine isLevitanAlmostPeriodic_iff.mpr fun B hB ε hε K hK ↦ ?_
  rcases pseudonorm_restrictToCompact_le hmem hdist K hK with ⟨cK, hcK, hpn⟩
  rcases hglob B hB (ε / cK) (div_pos hε hcK) with ⟨l, hl, hτ⟩
  refine ⟨l, hl, fun t₀ ht₀ ↦ ?_⟩; rcases hτ t₀ ht₀ with ⟨τ, hτmem, y, hy, hm, hsup⟩
  have hmK : ∀ x ∈ B, weightedPhiDiff φ (𝔽 K hK) (fun t ↦ F (t + τ) x) (y · x) ∈
      (P K hK).carrier := fun x hx ↦ by
    rw [restrictToCompact_globalWeightedPhiDiff h𝔽 K hK]; exact hmem K hK (hm x hx)
  refine ⟨τ, hτmem, y, hy, hmK, (supPseudonormOn_le_ofReal_iff hε.le).mpr fun x hx ↦ ?_⟩
  have hle := hpn (hm x hx)
  rw [pseudonorm_congr (P K hK) (restrictToCompact_globalWeightedPhiDiff h𝔽 K hK _ _).symm
    (hmem K hK (hm x hx)) (hmK x hx)] at hle
  have hpx := (supPseudonormOn_le_ofReal_iff (div_pos hε hcK).le).mp hsup x hx
  exact hle.trans ((mul_le_mul_of_nonneg_left hpx hcK.le).trans_eq (mul_div_cancel₀ ε hcK.ne'))

/-- Global Bebutov uniform recurrence implies `IsBebutovUniformlyRecurrent`
(`main.tex:338–342`). -/
theorem isBebutovUniformlyRecurrent_of_global
    (h𝔽 : ∀ K (hK : IsCompactInter Λ K) (t : ↥(K ∩ Λ)), 𝔽 K hK t = 𝔽_glob ⟨t.1, t.2.2⟩)
    (hmem : ∀ K (hK : IsCompactInter Λ K) {f : ↥Λ → ℝ≥0},
      f ∈ P_glob.carrier → restrictToCompact Λ K f ∈ (P K hK).carrier)
    (hdist : ∀ K (hK : IsCompactInter Λ K), ∃ cK : ℝ, 0 < cK ∧
      ∀ (f g : ↥Λ → ℝ≥0) (hf : f ∈ P_glob.carrier) (hg : g ∈ P_glob.carrier),
        @dist _ (P K hK).instPseudoMetric.toDist
          ⟨restrictToCompact Λ K f, hmem K hK hf⟩ ⟨restrictToCompact Λ K g, hmem K hK hg⟩ ≤
          cK * @dist _ P_glob.instPseudoMetric.toDist ⟨f, hf⟩ ⟨g, hg⟩)
    (hglob : ∀ B ∈ ℬ, ∃ τ : ℕ → EuclideanSpace ℝ (Fin n),
      (∀ k, τ k ∈ Λ') ∧ Tendsto (fun k ↦ ‖τ k‖) atTop atTop ∧
      ∃ y : EuclideanSpace ℝ (Fin n) → X → Y, (∀ t ∈ Λ, ∀ x ∈ B, y t x ∈ relImage ρ (F t x)) ∧
        ∃ hm : ∀ k, ∀ x ∈ B, globalWeightedPhiDiff Λ φ 𝔽_glob (fun t ↦ F (t + τ k) x) (y · x) ∈
            P_glob.carrier,
          Tendsto (fun k ↦ supPseudonormOn P_glob B
            (fun x ↦ globalWeightedPhiDiff Λ φ 𝔽_glob (fun t ↦ F (t + τ k) x) (y · x)) (hm k))
            atTop (nhds 0)) :
    IsBebutovUniformlyRecurrent Λ Λ' φ 𝔽 ℬ ρ P F := by
  refine isBebutovUniformlyRecurrent_iff.mpr fun B hB K hK ↦ ?_
  rcases hglob B hB with ⟨τ, hτ, hnorm, y, hy, hm, htend⟩
  rcases pseudonorm_restrictToCompact_le hmem hdist K hK with ⟨cK, hcK, hpn⟩
  have hmK : ∀ k, ∀ x ∈ B, weightedPhiDiff φ (𝔽 K hK) (fun t ↦ F (t + τ k) x) (y · x) ∈
      (P K hK).carrier := fun k x hx ↦ by
    rw [restrictToCompact_globalWeightedPhiDiff h𝔽 K hK]; exact hmem K hK (hm k x hx)
  refine ⟨τ, hτ, hnorm, y, bebutovConvergesOn_iff.mpr ⟨fun _ ↦ hy, hmK,
    tendsto_supPseudonormOn_zero_iff.mpr fun ε hε ↦ ?_⟩⟩
  rcases (tendsto_supPseudonormOn_zero_iff.mp htend) (ε / cK) (div_pos hε hcK) with ⟨k₀, hk₀⟩
  refine ⟨k₀, fun k hk x hx ↦ ?_⟩
  have hle := hpn (hm k x hx)
  rw [pseudonorm_congr (P K hK) (restrictToCompact_globalWeightedPhiDiff h𝔽 K hK _ _).symm
    (hmem K hK (hm k x hx)) (hmK k x hx)] at hle
  exact hle.trans_lt (by
    simpa [mul_div_cancel₀ ε hcK.ne'] using mul_lt_mul_of_pos_left (hk₀ k hk x hx) hcK)

/-- Global Levitan normality implies `IsLevitanNormal` (`main.tex:338–342`). -/
theorem isLevitanNormal_of_global {R : Set (ℕ → EuclideanSpace ℝ (Fin n))}
    (h𝔽 : ∀ K (hK : IsCompactInter Λ K) (t : ↥(K ∩ Λ)), 𝔽 K hK t = 𝔽_glob ⟨t.1, t.2.2⟩)
    (hmem : ∀ K (hK : IsCompactInter Λ K) {f : ↥Λ → ℝ≥0},
      f ∈ P_glob.carrier → restrictToCompact Λ K f ∈ (P K hK).carrier)
    (hdist : ∀ K (hK : IsCompactInter Λ K), ∃ cK : ℝ, 0 < cK ∧
      ∀ (f g : ↥Λ → ℝ≥0) (hf : f ∈ P_glob.carrier) (hg : g ∈ P_glob.carrier),
        @dist _ (P K hK).instPseudoMetric.toDist
          ⟨restrictToCompact Λ K f, hmem K hK hf⟩ ⟨restrictToCompact Λ K g, hmem K hK hg⟩ ≤
          cK * @dist _ P_glob.instPseudoMetric.toDist ⟨f, hf⟩ ⟨g, hg⟩)
    (hglob : ∀ B ∈ ℬ, ∀ b ∈ R, ∃ sub : ℕ → ℕ, StrictMono sub ∧ ∀ ε : ℝ, 0 < ε → ∃ m₀ : ℕ,
      ∀ m ≥ m₀, ∀ m' ≥ m₀, ∃ hm : ∀ x, globalWeightedPhiDiff Λ φ 𝔽_glob
          (fun t ↦ F (t + b (sub m)) x) (fun t ↦ F (t + b (sub m')) x) ∈ P_glob.carrier,
        supPseudonormOn P_glob B (fun x ↦ globalWeightedPhiDiff Λ φ 𝔽_glob
          (fun t ↦ F (t + b (sub m)) x) (fun t ↦ F (t + b (sub m')) x)) (fun x _ ↦ hm x) <
          ENNReal.ofReal ε) :
    IsLevitanNormal Λ φ R ℬ 𝔽 P F := by
  refine isLevitanNormal_iff.mpr fun B hB K hK b hb ↦ ?_
  rcases hglob B hB b hb with ⟨sub, hsub, htend⟩
  rcases pseudonorm_restrictToCompact_le hmem hdist K hK with ⟨cK, hcK, hpn⟩
  refine ⟨sub, hsub, fun ε hε ↦ ?_⟩
  rcases htend (ε / (2 * cK)) (div_pos hε (by positivity)) with ⟨m₀, hm₀⟩
  refine ⟨m₀, fun m hm m' hm' ↦ ?_⟩
  rcases hm₀ m hm m' hm' with ⟨hmg, hsup⟩
  have hmK : ∀ x, weightedPhiDiff φ (𝔽 K hK) (fun t ↦ F (t + b (sub m)) x)
      (fun t ↦ F (t + b (sub m')) x) ∈ (P K hK).carrier := fun x ↦ by
    rw [restrictToCompact_globalWeightedPhiDiff h𝔽 K hK]; exact hmem K hK (hmg x)
  refine ⟨hmK, supPseudonormOn_lt_ofReal_of_le (half_pos hε).le (half_lt_self hε) fun x hx ↦ ?_⟩
  have hle := hpn (hmg x)
  rw [pseudonorm_congr (P K hK) (restrictToCompact_globalWeightedPhiDiff h𝔽 K hK _ _).symm
    (hmem K hK (hmg x)) (hmK x)] at hle
  have hpx := le_of_supPseudonormOn_lt_ofReal hsup hx
  exact hle.trans ((mul_le_mul_of_nonneg_left hpx.le hcK.le).trans_eq (by field_simp [hcK.ne']))

end GlobalRestriction

/-! ### 3. Example 2.10(i)–(ii): Embeddings, Reciprocal Function, and `arctan` Metric -/

section EmbeddingsAndReciprocal
variable {n : ℕ} {X Y : Type*} [NormedAddCommGroup Y] {Λ Λ' : Set (EuclideanSpace ℝ (Fin n))}
  {φ : ℝ≥0 → ℝ≥0} {𝔽 : CompactWeightFamily Λ} {ℬ : Set (Set X)} {ρ : Set (Y × Y)}
  {P : CompactMetricFamily Λ} {F : EuclideanSpace ℝ (Fin n) → X → Y}

/-- Part (i): continuous embedding `P_K ↪ C(K)` transfers `IsLevitanAlmostPeriodic`
(`main.tex:405–406`). -/
theorem levitanAlmostPeriodic_of_continuous_embedding
    (hsub : ∀ K (hK : IsCompactInter Λ K) {g : ↥(K ∩ Λ) → ℝ≥0},
      g ∈ (P K hK).carrier → g ∈ (supContinuousPseudometric Λ K).carrier)
    (hbound : ∀ K (hK : IsCompactInter Λ K), ∃ cK : ℝ, 0 < cK ∧
      ∀ {g : ↥(K ∩ Λ) → ℝ≥0} (hg : g ∈ (P K hK).carrier),
        pseudonorm (supContinuousPseudometric Λ K) g (hsub K hK hg) ≤
          cK * pseudonorm (P K hK) g hg)
    (hF : IsLevitanAlmostPeriodic Λ Λ' φ 𝔽 ℬ ρ P F) :
    IsLevitanAlmostPeriodic Λ Λ' φ 𝔽 ℬ ρ (fun K _ ↦ supContinuousPseudometric Λ K) F := by
  refine isLevitanAlmostPeriodic_iff.mpr fun B hB ε hε K hK ↦ ?_
  rcases hbound K hK with ⟨cK, hcK, hle⟩
  rcases isLevitanAlmostPeriodic_iff.mp hF B hB (ε / cK) (div_pos hε hcK) K hK with ⟨l, hl, hτ⟩
  refine ⟨l, hl, fun t₀ ht₀ ↦ ?_⟩; rcases hτ t₀ ht₀ with ⟨τ, hτmem, y, hy, hmem, hsup⟩
  refine ⟨τ, hτmem, y, hy, fun x hx ↦ hsub K hK (hmem x hx),
    (supPseudonormOn_le_ofReal_iff hε.le).mpr fun x hx ↦ ?_⟩
  have hpx := (supPseudonormOn_le_ofReal_iff (div_pos hε hcK).le).mp hsup x hx
  exact (hle (hmem x hx)).trans ((mul_le_mul_of_nonneg_left hpx hcK.le).trans_eq
    (mul_div_cancel₀ ε hcK.ne'))

/-- Part (i): continuous embedding `P_K ↪ C(K)` transfers `IsBebutovUniformlyRecurrent`
(`main.tex:405–406`). -/
theorem bebutovUniformlyRecurrent_of_continuous_embedding
    (hsub : ∀ K (hK : IsCompactInter Λ K) {g : ↥(K ∩ Λ) → ℝ≥0},
      g ∈ (P K hK).carrier → g ∈ (supContinuousPseudometric Λ K).carrier)
    (hbound : ∀ K (hK : IsCompactInter Λ K), ∃ cK : ℝ, 0 < cK ∧
      ∀ {g : ↥(K ∩ Λ) → ℝ≥0} (hg : g ∈ (P K hK).carrier),
        pseudonorm (supContinuousPseudometric Λ K) g (hsub K hK hg) ≤
          cK * pseudonorm (P K hK) g hg)
    (hF : IsBebutovUniformlyRecurrent Λ Λ' φ 𝔽 ℬ ρ P F) :
    IsBebutovUniformlyRecurrent Λ Λ' φ 𝔽 ℬ ρ (fun K _ ↦ supContinuousPseudometric Λ K) F := by
  refine isBebutovUniformlyRecurrent_iff.mpr fun B hB K hK ↦ ?_
  rcases hbound K hK with ⟨cK, hcK, hle⟩
  rcases isBebutovUniformlyRecurrent_iff.mp hF B hB K hK with ⟨τ, hτ, hnorm, y, hc⟩
  rcases bebutovConvergesOn_iff.mp hc with ⟨hy, hm, htend⟩
  refine ⟨τ, hτ, hnorm, y, bebutovConvergesOn_iff.mpr
    ⟨hy, fun k x hx ↦ hsub K hK (hm k x hx), tendsto_supPseudonormOn_zero_iff.mpr fun ε hε ↦ ?_⟩⟩
  rcases (tendsto_supPseudonormOn_zero_iff.mp htend) (ε / cK) (div_pos hε hcK) with ⟨k₀, hk₀⟩
  refine ⟨k₀, fun k hk x hx ↦ (hle (hm k x hx)).trans_lt ?_⟩
  simpa [mul_div_cancel₀ ε hcK.ne'] using mul_lt_mul_of_pos_left (hk₀ k hk x hx) hcK

/-- Levitan's unbounded continuous reciprocal function `1 / (2 + cos t + cos (√2 t))`
(`Example 2.10(i)`, `main.tex:406–407`). -/
noncomputable def levitanReciprocalFun (t : ℝ) : ℝ :=
  1 / (2 + Real.cos t + Real.cos (Real.sqrt 2 * t))

theorem levitanReciprocalFun_def :
    levitanReciprocalFun = fun t ↦ 1 / (2 + Real.cos t + Real.cos (Real.sqrt 2 * t)) := by rfl

@[simp] theorem levitanReciprocalFun_apply (t : ℝ) :
    levitanReciprocalFun t = 1 / (2 + Real.cos t + Real.cos (Real.sqrt 2 * t)) := by rfl

theorem two_add_cos_add_cos_sqrt_two_pos (t : ℝ) :
    0 < 2 + Real.cos t + Real.cos (Real.sqrt 2 * t) := by
  have h1 := Real.neg_one_le_cos t; have h2 := Real.neg_one_le_cos (Real.sqrt 2 * t)
  refine lt_of_le_of_ne (by linarith) fun hzero ↦ ?_
  have hc1 : Real.cos t = -1 := by linarith
  have hc2 : Real.cos (Real.sqrt 2 * t) = -1 := by linarith
  rcases Real.cos_eq_neg_one_iff.mp hc1 with ⟨k₁, hk₁⟩
  rcases Real.cos_eq_neg_one_iff.mp hc2 with ⟨k₂, hk₂⟩
  have hk1_ne : (2 * k₁ + 1 : ℤ) ≠ 0 := by omega
  have hratio : Real.sqrt 2 = (((2 * k₂ + 1 : ℤ) / (2 * k₁ + 1 : ℤ) : ℚ) : ℝ) := by
    have hmul : Real.sqrt 2 * t = Real.pi * (2 * (k₂ : ℝ) + 1) := by linarith [hk₂]
    have ht_eq : t = Real.pi * (2 * (k₁ : ℝ) + 1) := by linarith [hk₁]
    rw [ht_eq] at hmul
    push_cast; rw [eq_div_iff (by exact_mod_cast hk1_ne : (2 * (k₁ : ℝ) + 1) ≠ 0)]
    exact mul_right_cancel₀ Real.pi_ne_zero (by linarith)
  exact irrational_sqrt_two.ne_rat ((2 * k₂ + 1 : ℤ) / (2 * k₁ + 1 : ℤ)) hratio

theorem continuous_levitanReciprocalFun : Continuous levitanReciprocalFun :=
  continuous_const.div (by fun_prop) fun t ↦ (two_add_cos_add_cos_sqrt_two_pos t).ne'

theorem unbounded_levitanReciprocalFun : ∀ M : ℝ, ∃ t : ℝ, M < levitanReciprocalFun t := by
  intro M
  let ν : Fin 2 → ℝ := ![1, Real.sqrt 2]
  have hnonres : ∀ k : Fin 2 → ℤ, ∑ i, (k i : ℝ) * ν i = 0 → k = 0 := by
    intro k hk; rw [Fin.sum_univ_two] at hk; dsimp [ν] at hk
    have hk1 : k 1 = 0 := by
      by_contra h1
      exact irrational_sqrt_two.ne_rat (-(k 0) / k 1) (by
        push_cast; field_simp [(Int.cast_ne_zero.mpr h1 : (k 1 : ℝ) ≠ 0)]; linarith)
    have hk0 : k 0 = 0 := by simpa [hk1] using hk
    ext i; fin_cases i <;> assumption
  have hdense := (TauCeti.AddCircle.denseRange_coe_add_mul_iff
    (by positivity : 2 * Real.pi ≠ 0) (fun _ ↦ 0) ν).mpr hnonres
  let g : (Fin 2 → AddCircle (2 * Real.pi)) → ℝ := fun u ↦
    2 + ((AddCircle.toCircle (u 0) : Circle) : ℂ).re +
      ((AddCircle.toCircle (u 1) : Circle) : ℂ).re
  have hg_cont : Continuous g :=
    (continuous_const.add (Complex.continuous_re.comp (continuous_subtype_val.comp
      (AddCircle.continuous_toCircle.comp (continuous_apply (0 : Fin 2)))))).add
      (Complex.continuous_re.comp (continuous_subtype_val.comp
        (AddCircle.continuous_toCircle.comp (continuous_apply (1 : Fin 2)))))
  have hcos_circle : ∀ x : ℝ,
      ((AddCircle.toCircle ((x : ℝ) : AddCircle (2 * Real.pi)) : Circle) : ℂ).re = Real.cos x :=
    fun x ↦ by
      rw [AddCircle.toCircle_apply_mk, div_self (by positivity : 2 * Real.pi ≠ 0), one_mul,
        Circle.coe_exp, Complex.exp_mul_I]
      simp [Complex.cos_ofReal_re]
  let u₀ : Fin 2 → AddCircle (2 * Real.pi) := fun _ ↦ ((Real.pi : ℝ) : AddCircle (2 * Real.pi))
  have hu₀ : g u₀ = 0 := by simp [g, u₀, hcos_circle]; norm_num
  let ε : ℝ := 1 / (max M 0 + 1)
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  rcases hdense.exists_mem_open ((isOpen_ball : IsOpen (ball (0 : ℝ) ε)).preimage hg_cont)
    ⟨u₀, by rw [mem_preimage, mem_ball_zero_iff, hu₀, norm_zero]; exact hε_pos⟩ with ⟨t, ht⟩
  refine ⟨t, ?_⟩
  have hgt : 2 + Real.cos t + Real.cos (Real.sqrt 2 * t) < ε := by
    have := (abs_lt.mp (by simpa [Real.norm_eq_abs] using mem_ball_zero_iff.mp ht)).2
    simpa [g, ν, hcos_circle] using this
  have hinv := one_div_lt_one_div_of_lt (two_add_cos_add_cos_sqrt_two_pos t) hgt
  have hM : M < 1 / ε := by simp only [ε, one_div_div]; linarith [le_max_left M 0]
  exact hM.trans hinv

theorem isLevitanNAlmostPeriodic_levitanReciprocalFun :
    IsLevitanNAlmostPeriodic (fun t : EuclideanSpace ℝ (Fin 1) ↦ levitanReciprocalFun (t 0)) := by
  refine isLevitanNAlmostPeriodic_iff_type1.mpr (isLevitanNAlmostPeriodicType1_iff.mpr
    ⟨continuous_levitanReciprocalFun.comp (PiLp.continuous_apply 2 _ 0),
      fun _ l ↦ if l = 0 then 1 else if l = 1 then Real.sqrt 2 else 0, fun N hN ε hε ↦ ?_⟩)
  let D : ℝ → ℝ := fun s ↦ 2 + Real.cos s + Real.cos (Real.sqrt 2 * s)
  rcases (isCompact_Icc (a := -N) (b := N)).exists_isMinOn ⟨0, by linarith, hN.le⟩
    (by fun_prop : Continuous D).continuousOn with ⟨s₀, _, hs₀⟩
  have hc : 0 < D s₀ := two_add_cos_add_cos_sqrt_two_pos s₀
  let δ : ℝ := min (D s₀ / 4) (ε * (D s₀) ^ 2 / 4)
  refine ⟨2, by norm_num, δ, lt_min (by positivity) (by positivity), fun τ hτ ↦
    mem_almostPeriodSet_iff.mpr fun t ht ↦ ?_⟩
  rcases hτ 0 0 (by norm_num) with ⟨m₀, hm₀⟩; rcases hτ 0 1 (by norm_num) with ⟨m₁, hm₁⟩
  simp only [ite_true, one_mul] at hm₀; simp only [one_ne_zero, ite_false, ite_true] at hm₁
  have hcos1 : |Real.cos (t 0 + τ 0) - Real.cos (t 0)| ≤ δ := by
    have harg :
        t 0 + (τ 0 - (m₀ : ℝ) * (2 * Real.pi)) + (m₀ : ℝ) * (2 * Real.pi) = t 0 + τ 0 := by
      ring
    rw [← harg, Real.cos_add_int_mul_two_pi]
    refine (Real.abs_cos_sub_cos_le _ _).trans ?_
    simpa [add_sub_cancel_left, mul_comm (2 * Real.pi) (m₀ : ℝ)] using hm₀
  have hcos2 : |Real.cos (Real.sqrt 2 * (t 0 + τ 0)) - Real.cos (Real.sqrt 2 * t 0)| ≤ δ := by
    have harg : Real.sqrt 2 * t 0 + (Real.sqrt 2 * τ 0 - (m₁ : ℝ) * (2 * Real.pi)) +
        (m₁ : ℝ) * (2 * Real.pi) = Real.sqrt 2 * (t 0 + τ 0) := by ring
    rw [← harg, Real.cos_add_int_mul_two_pi]
    refine (Real.abs_cos_sub_cos_le _ _).trans ?_
    simpa [add_sub_cancel_left, mul_comm (2 * Real.pi) (m₁ : ℝ)] using hm₁
  have hD_t : D s₀ ≤ D (t 0) :=
    hs₀ (abs_le.mp (by simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le t 0).trans ht))
  have hD_diff : |D (t 0 + τ 0) - D (t 0)| ≤ 2 * δ := by
    rw [show D (t 0 + τ 0) - D (t 0) = (Real.cos (t 0 + τ 0) - Real.cos (t 0)) +
      (Real.cos (Real.sqrt 2 * (t 0 + τ 0)) - Real.cos (Real.sqrt 2 * t 0)) by dsimp [D]; ring]
    exact (abs_add_le _ _).trans (by linarith)
  have hD_shift : D s₀ / 2 ≤ D (t 0 + τ 0) := by
    linarith [min_le_left (D s₀ / 4) (ε * (D s₀) ^ 2 / 4), (abs_le.mp hD_diff).1]
  have hD_sp : 0 < D (t 0 + τ 0) := by linarith
  have hD_tp : 0 < D (t 0) := by linarith
  change |levitanReciprocalFun (t 0 + τ 0) - levitanReciprocalFun (t 0)| ≤ ε
  rw [levitanReciprocalFun_apply, levitanReciprocalFun_apply, one_div, one_div,
    inv_sub_inv hD_sp.ne' hD_tp.ne', abs_div, abs_of_pos (mul_pos hD_sp hD_tp), abs_sub_comm]
  calc |D (t 0 + τ 0) - D (t 0)| / (D (t 0 + τ 0) * D (t 0)) ≤ (2 * δ) / ((D s₀) ^ 2 / 2) :=
        div_le_div₀ (by positivity) hD_diff (by positivity) (by nlinarith)
    _ = 4 * δ / (D s₀) ^ 2 := by ring
    _ ≤ ε := by
        rw [div_le_iff₀ (by positivity)]
        linarith [min_le_right (D s₀ / 4) (ε * (D s₀) ^ 2 / 4)]

theorem isUniformlyPoissonStable_levitanReciprocalFun :
    IsUniformlyPoissonStable (fun t : EuclideanSpace ℝ (Fin 1) ↦ levitanReciprocalFun (t 0)) :=
  isLevitanNAlmostPeriodic_levitanReciprocalFun.isUniformlyPoissonStable

/-- Part (ii): reverse continuous embedding `C(K) ↪ P_K` transfers `IsLevitanAlmostPeriodic`
(`main.tex:415–416`). -/
theorem levitanAlmostPeriodic_of_continuous_super_embedding
    (hsub : ∀ K (hK : IsCompactInter Λ K) {g : ↥(K ∩ Λ) → ℝ≥0},
      g ∈ (supContinuousPseudometric Λ K).carrier → g ∈ (P K hK).carrier)
    (hbound : ∀ K (hK : IsCompactInter Λ K), ∃ cK : ℝ, 0 < cK ∧
      ∀ {g : ↥(K ∩ Λ) → ℝ≥0} (hg : g ∈ (supContinuousPseudometric Λ K).carrier),
        pseudonorm (P K hK) g (hsub K hK hg) ≤
          cK * pseudonorm (supContinuousPseudometric Λ K) g hg)
    (hF : IsLevitanAlmostPeriodic Λ Λ' φ 𝔽 ℬ ρ (fun K _ ↦ supContinuousPseudometric Λ K) F) :
    IsLevitanAlmostPeriodic Λ Λ' φ 𝔽 ℬ ρ P F := by
  refine isLevitanAlmostPeriodic_iff.mpr fun B hB ε hε K hK ↦ ?_
  rcases hbound K hK with ⟨cK, hcK, hle⟩
  rcases isLevitanAlmostPeriodic_iff.mp hF B hB (ε / cK) (div_pos hε hcK) K hK with ⟨l, hl, hτ⟩
  refine ⟨l, hl, fun t₀ ht₀ ↦ ?_⟩; rcases hτ t₀ ht₀ with ⟨τ, hτmem, y, hy, hmem, hsup⟩
  refine ⟨τ, hτmem, y, hy, fun x hx ↦ hsub K hK (hmem x hx),
    (supPseudonormOn_le_ofReal_iff hε.le).mpr fun x hx ↦ ?_⟩
  have hpx := (supPseudonormOn_le_ofReal_iff (div_pos hε hcK).le).mp hsup x hx
  exact (hle (hmem x hx)).trans ((mul_le_mul_of_nonneg_left hpx hcK.le).trans_eq
    (mul_div_cancel₀ ε hcK.ne'))

/-- Part (ii): reverse continuous embedding `C(K) ↪ P_K` transfers
`IsBebutovUniformlyRecurrent` (`main.tex:415–416`). -/
theorem bebutovUniformlyRecurrent_of_continuous_super_embedding
    (hsub : ∀ K (hK : IsCompactInter Λ K) {g : ↥(K ∩ Λ) → ℝ≥0},
      g ∈ (supContinuousPseudometric Λ K).carrier → g ∈ (P K hK).carrier)
    (hbound : ∀ K (hK : IsCompactInter Λ K), ∃ cK : ℝ, 0 < cK ∧
      ∀ {g : ↥(K ∩ Λ) → ℝ≥0} (hg : g ∈ (supContinuousPseudometric Λ K).carrier),
        pseudonorm (P K hK) g (hsub K hK hg) ≤
          cK * pseudonorm (supContinuousPseudometric Λ K) g hg)
    (hF : IsBebutovUniformlyRecurrent Λ Λ' φ 𝔽 ℬ ρ (fun K _ ↦ supContinuousPseudometric Λ K) F) :
    IsBebutovUniformlyRecurrent Λ Λ' φ 𝔽 ℬ ρ P F := by
  refine isBebutovUniformlyRecurrent_iff.mpr fun B hB K hK ↦ ?_
  rcases hbound K hK with ⟨cK, hcK, hle⟩
  rcases isBebutovUniformlyRecurrent_iff.mp hF B hB K hK with ⟨τ, hτ, hnorm, y, hc⟩
  rcases bebutovConvergesOn_iff.mp hc with ⟨hy, hm, htend⟩
  refine ⟨τ, hτ, hnorm, y, bebutovConvergesOn_iff.mpr
    ⟨hy, fun k x hx ↦ hsub K hK (hm k x hx), tendsto_supPseudonormOn_zero_iff.mpr fun ε hε ↦ ?_⟩⟩
  rcases (tendsto_supPseudonormOn_zero_iff.mp htend) (ε / cK) (div_pos hε hcK) with ⟨k₀, hk₀⟩
  refine ⟨k₀, fun k hk x hx ↦ (hle (hm k x hx)).trans_lt ?_⟩
  simpa [mul_div_cancel₀ ε hcK.ne'] using mul_lt_mul_of_pos_left (hk₀ k hk x hx) hcK

/-- Continuous embedding of `supBoundedPseudometric ℝ^n` into `arctanContinuousMetric n`
(`Example 2.10(ii)`, `main.tex:416–420`). -/
theorem arctanContinuousMetric_pseudonorm_le_supBounded
    {g : EuclideanSpace ℝ (Fin n) → ℝ≥0}
    (hg : g ∈ (supBoundedPseudometric (EuclideanSpace ℝ (Fin n))).carrier) :
    g ∈ (arctanContinuousMetric n).carrier ∧
      pseudonorm (arctanContinuousMetric n) g
          (mem_arctanContinuousMetric_iff.mpr (mem_supBoundedPseudometric_iff.mp hg).1) ≤
        pseudonorm (supBoundedPseudometric (EuclideanSpace ℝ (Fin n))) g hg := by
  have hg_cont : Continuous g := (mem_supBoundedPseudometric_iff.mp hg).1
  have hnn := pseudonorm_nonneg (supBoundedPseudometric (EuclideanSpace ℝ (Fin n))) g hg
  refine ⟨mem_arctanContinuousMetric_iff.mpr hg_cont,
    (pseudonorm_arctanContinuousMetric_le_iff
      (mem_arctanContinuousMetric_iff.mpr hg_cont) hnn).mpr fun x ↦ ?_⟩
  exact (Real.arctan_le_self (g x).2).trans
    ((pseudonorm_supBoundedPseudometric_le_iff hg hnn).mp le_rfl x)

/-- Approximation in `arctanContinuousMetric n` (`Example 2.10(ii)`, `main.tex:416–421`). -/
theorem arctanContinuousMetric_approx {B : Set X} {𝔽_glob : EuclideanSpace ℝ (Fin n) → ℝ≥0}
    {seq : ℕ → EuclideanSpace ℝ (Fin n) → X → Y} {F : EuclideanSpace ℝ (Fin n) → X → Y}
    (hcont : ∀ k x, Continuous (fun t ↦ 𝔽_glob t * φ ‖seq k t x - F t x‖₊))
    (hconv : ∀ ε : ℝ, 0 < ε → ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ x ∈ B, ∀ t : EuclideanSpace ℝ (Fin n),
      Real.arctan ((𝔽_glob t * φ ‖seq k t x - F t x‖₊ : ℝ≥0) : ℝ) ≤ ε) :
    ∃ hm : ∀ k, ∀ x ∈ B, (fun t ↦ 𝔽_glob t * φ ‖seq k t x - F t x‖₊) ∈
        (arctanContinuousMetric n).carrier,
      Tendsto (fun k ↦ supPseudonormOn (arctanContinuousMetric n) B
        (fun x t ↦ 𝔽_glob t * φ ‖seq k t x - F t x‖₊) (hm k)) atTop (nhds 0) := by
  refine ⟨fun k x _ ↦ mem_arctanContinuousMetric_iff.mpr (hcont k x),
    tendsto_supPseudonormOn_zero_iff.mpr fun ε hε ↦ ?_⟩
  rcases hconv (ε / 2) (half_pos hε) with ⟨k₀, hk₀⟩
  refine ⟨k₀, fun k hk x hx ↦ ((pseudonorm_arctanContinuousMetric_le_iff
    (mem_arctanContinuousMetric_iff.mpr (hcont k x)) (half_pos hε).le).mpr
    (hk₀ k hk x hx)).trans_lt (half_lt_self hε)⟩

end EmbeddingsAndReciprocal
end Papers.arxiv_2209_13576
