module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. L. Rebenko, "Virial Expansions for
   Correlation Functions in Canonical Ensemble", arXiv:2205.07095 (v1),
   https://arxiv.org/abs/2205.07095v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.PointProcess.EuclideanPointConfig
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Order.WithBot

/-!
# Pair Potentials, Stability, and Canonical Correlation Equations

Formalizes Section 3 of A. L. Rebenko, *Virial Expansions for Correlation Functions in Canonical
Ensemble* (`arXiv:2205.07095v1`), under standard Lean axioms: Boltzmann weights, symmetric and
radial pair potentials, configuration and cross energies, Condition (A) (stability, Ruelle's
`-2 * B` peeling bound, regularity), Mayer `K`-kernel expansions, finite-volume canonical
correlation equations, the thermodynamic-limit nonlinear Kirkwood–Salsburg system, and Euclidean
hard-core fluid witnesses.
-/

public section
noncomputable section

open Filter Finset Function MeasureTheory ProbabilityTheory Set WithLp
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_2205_07095

/-! ### 1. Boltzmann weights and symmetric / radial pair potentials -/

/-- Boltzmann weight `exp(-β u)` on `WithTop ℝ`, sending `⊤` to `0` and `(r : ℝ)` to `exp(-β r)`. -/
def boltzmannExp (β : ℝ) (u : WithTop ℝ) : ℝ := u.recTopCoe 0 fun r ↦ Real.exp (-β * r)
theorem boltzmannExp_def (β : ℝ) (u : WithTop ℝ) :
    boltzmannExp β u = u.recTopCoe 0 fun r ↦ Real.exp (-β * r) := by rfl
@[simp, grind =] theorem boltzmannExp_top (β : ℝ) : boltzmannExp β ⊤ = 0 := by rfl
@[simp, grind =] theorem boltzmannExp_coe (β r : ℝ) :
    boltzmannExp β (r : WithTop ℝ) = Real.exp (-β * r) := by rfl
@[simp, grind =] theorem boltzmannExp_zero (β : ℝ) : boltzmannExp β 0 = 1 := by
  rw [← WithTop.coe_zero, boltzmannExp_coe, mul_zero, Real.exp_zero]
theorem boltzmannExp_nonneg (β : ℝ) (u : WithTop ℝ) : 0 ≤ boltzmannExp β u := by
  induction u using WithTop.recTopCoe with | top => simp | coe _ => exact Real.exp_nonneg _
theorem boltzmannExp_add (β : ℝ) (u v : WithTop ℝ) :
    boltzmannExp β (u + v) = boltzmannExp β u * boltzmannExp β v := by
  induction u using WithTop.recTopCoe with | top => simp | coe r =>
    induction v using WithTop.recTopCoe with | top => simp | coe s =>
      rw [← WithTop.coe_add, boltzmannExp_coe, boltzmannExp_coe, boltzmannExp_coe, mul_add,
        Real.exp_add]
theorem boltzmannExp_finset_sum {ι : Type*} (β : ℝ) (s : Finset ι) (f : ι → WithTop ℝ) :
    boltzmannExp β (∑ i ∈ s, f i) = ∏ i ∈ s, boltzmannExp β (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, boltzmannExp_add, Finset.prod_insert ha, ih]
theorem boltzmannExp_anti_of_nonneg {β : ℝ} (hβ : 0 ≤ β) {u v : WithTop ℝ} (huv : u ≤ v) :
    boltzmannExp β v ≤ boltzmannExp β u := by
  induction u using WithTop.recTopCoe with | top => rw [top_le_iff.mp huv] | coe r =>
    induction v using WithTop.recTopCoe with
    | top => exact boltzmannExp_nonneg β _
    | coe s => simp only [boltzmannExp_coe, Real.exp_le_exp]; nlinarith [WithTop.coe_le_coe.mp huv]

/-- Radial pair potential `(x, y) ↦ φ (dist x y)` on `EuclideanSpace ℝ (Fin d)`. -/
def radialPotential {d : ℕ} (φ : ℝ → WithTop ℝ) (x y : EuclideanSpace ℝ (Fin d)) : WithTop ℝ :=
  φ (dist x y)
theorem radialPotential_def {d : ℕ} (φ : ℝ → WithTop ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    radialPotential φ x y = φ (dist x y) := by rfl
@[simp, grind =] theorem radialPotential_apply {d : ℕ} (φ : ℝ → WithTop ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : radialPotential φ x y = φ (dist x y) := by rfl

/-- Symmetry predicate `Φ x y = Φ y x` for a pair interaction potential. -/
def IsSymmetricPotential {S : Type*} (Φ : S → S → WithTop ℝ) : Prop := ∀ x y, Φ x y = Φ y x
theorem isSymmetricPotential_def {S : Type*} (Φ : S → S → WithTop ℝ) :
    IsSymmetricPotential Φ = ∀ x y, Φ x y = Φ y x := by rfl
@[simp, grind =] theorem isSymmetricPotential_iff {S : Type*} {Φ : S → S → WithTop ℝ} :
    IsSymmetricPotential Φ ↔ ∀ x y, Φ x y = Φ y x := by rfl
theorem isSymmetricPotential_radialPotential {d : ℕ} (φ : ℝ → WithTop ℝ) :
    IsSymmetricPotential (radialPotential (d := d) φ) := fun x y ↦ by simp [dist_comm]

/-! ### 2. Cross interaction energy `W(η; γ)` and configuration energy `U(γ)` -/

/-- Cross interaction energy `W(η; γ) = ∑_{x ∈ η} ∑_{y ∈ γ} Φ(x, y)` between `η` and `γ`. -/
def crossEnergy {S : Type*} (Φ : S → S → WithTop ℝ) (η γ : Finset S) : WithTop ℝ :=
  ∑ x ∈ η, ∑ y ∈ γ, Φ x y
theorem crossEnergy_def {S : Type*} (Φ : S → S → WithTop ℝ) (η γ : Finset S) :
    crossEnergy Φ η γ = ∑ x ∈ η, ∑ y ∈ γ, Φ x y := by rfl
@[simp, grind =] theorem crossEnergy_empty_left {S : Type*} (Φ : S → S → WithTop ℝ)
    (γ : Finset S) : crossEnergy Φ ∅ γ = 0 := by simp [crossEnergy_def]
@[simp, grind =] theorem crossEnergy_empty_right {S : Type*} (Φ : S → S → WithTop ℝ)
    (η : Finset S) : crossEnergy Φ η ∅ = 0 := by simp [crossEnergy_def]
@[simp, grind =] theorem crossEnergy_singleton_left {S : Type*} (Φ : S → S → WithTop ℝ) (x : S)
    (γ : Finset S) : crossEnergy Φ {x} γ = ∑ y ∈ γ, Φ x y := by simp [crossEnergy_def]
@[simp, grind =] theorem crossEnergy_singleton_right {S : Type*} (Φ : S → S → WithTop ℝ)
    (η : Finset S) (y : S) : crossEnergy Φ η {y} = ∑ x ∈ η, Φ x y := by simp [crossEnergy_def]
theorem crossEnergy_insert_left {S : Type*} [DecidableEq S] (Φ : S → S → WithTop ℝ) {x : S}
    {η : Finset S} (hx : x ∉ η) (γ : Finset S) :
    crossEnergy Φ (insert x η) γ = crossEnergy Φ {x} γ + crossEnergy Φ η γ := by
  rw [crossEnergy_def, Finset.sum_insert hx, ← crossEnergy_singleton_left, ← crossEnergy_def]
theorem crossEnergy_insert_right {S : Type*} [DecidableEq S] (Φ : S → S → WithTop ℝ) (η : Finset S)
    {y : S} {γ : Finset S} (hy : y ∉ γ) :
    crossEnergy Φ η (insert y γ) = crossEnergy Φ η {y} + crossEnergy Φ η γ := by
  rw [crossEnergy_def, crossEnergy_singleton_right, crossEnergy_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_insert hy
theorem crossEnergy_union_right {S : Type*} [DecidableEq S] (Φ : S → S → WithTop ℝ) (η : Finset S)
    {γ₁ γ₂ : Finset S} (h : Disjoint γ₁ γ₂) :
    crossEnergy Φ η (γ₁ ∪ γ₂) = crossEnergy Φ η γ₁ + crossEnergy Φ η γ₂ := by
  simp only [crossEnergy_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_union h

private def unorderedPairEnergy {S : Type*} (Φ : S → S → WithTop ℝ) (p : Finset S) : WithTop ℝ :=
  if hp : p.offDiag.Nonempty then Φ hp.choose.1 hp.choose.2 else 0
private lemma unorderedPairEnergy_pair {S : Type*} [DecidableEq S] {Φ : S → S → WithTop ℝ}
    (hΦ : IsSymmetricPotential Φ) {x y : S} (hxy : x ≠ y) :
    unorderedPairEnergy Φ {x, y} = Φ x y := by
  dsimp only [unorderedPairEnergy]; split_ifs with hp
  · have hmem := Finset.mem_offDiag.mp hp.choose_spec
    rcases Finset.mem_insert.mp hmem.1 with hx1 | hx1 <;>
      rcases Finset.mem_insert.mp hmem.2.1 with hy2 | hy2
    · exact absurd (hx1.trans hy2.symm) hmem.2.2
    · rw [hx1, Finset.mem_singleton.mp hy2]
    · rw [Finset.mem_singleton.mp hx1, hy2, hΦ y x]
    · exact absurd ((Finset.mem_singleton.mp hx1).trans (Finset.mem_singleton.mp hy2).symm) hmem.2.2
  · exact absurd ⟨(x, y), Finset.mem_offDiag.mpr ⟨by simp, by simp, hxy⟩⟩ hp

/-- Total pair interaction energy `U(γ) = ∑_{{x, y} ⊂ γ} Φ(x, y)` of a finite configuration `γ`. -/
def configEnergy {S : Type*} (Φ : S → S → WithTop ℝ) (γ : Finset S) : WithTop ℝ :=
  ∑ p ∈ γ.powersetCard 2, unorderedPairEnergy Φ p
theorem configEnergy_def {S : Type*} (Φ : S → S → WithTop ℝ) (γ : Finset S) :
    configEnergy Φ γ = ∑ p ∈ γ.powersetCard 2,
      (if hp : p.offDiag.Nonempty then Φ hp.choose.1 hp.choose.2 else 0) := by rfl
@[simp, grind =] theorem configEnergy_empty {S : Type*} (Φ : S → S → WithTop ℝ) :
    configEnergy Φ ∅ = 0 := by
  rw [configEnergy, Finset.powersetCard_eq_empty.mpr (by simp), Finset.sum_empty]
@[simp, grind =] theorem configEnergy_singleton {S : Type*}
    (Φ : S → S → WithTop ℝ) (x : S) : configEnergy Φ {x} = 0 := by
  rw [configEnergy, Finset.powersetCard_eq_empty.mpr (by simp), Finset.sum_empty]
theorem configEnergy_insert {S : Type*} [DecidableEq S] {Φ : S → S → WithTop ℝ}
    (hΦ : IsSymmetricPotential Φ) {x : S} {γ : Finset S} (hx : x ∉ γ) :
    configEnergy Φ (insert x γ) = crossEnergy Φ {x} γ + configEnergy Φ γ := by
  rw [configEnergy, configEnergy, Finset.powersetCard_succ_insert hx 1]
  have hdisj : Disjoint (γ.powersetCard 2) ((γ.powersetCard 1).image (insert x)) := by
    rw [Finset.disjoint_left]; intro p hp2 hp1; rcases Finset.mem_image.mp hp1 with ⟨q, _, rfl⟩
    exact hx ((Finset.mem_powersetCard.mp hp2).1 (Finset.mem_insert_self x q))
  rw [Finset.sum_union hdisj, add_comm]; congr 1
  have himg : (γ.powersetCard 1).image (insert x) = γ.image (fun y ↦ ({x, y} : Finset S)) := by
    ext p; simp only [Finset.mem_image, Finset.mem_powersetCard, Finset.card_eq_one]
    exact ⟨fun ⟨_, ⟨hqγ, y, hq⟩, hp⟩ ↦ ⟨y, hqγ (hq ▸ Finset.mem_singleton_self y), hq ▸ hp⟩,
      fun ⟨y, hyγ, hp⟩ ↦ ⟨{y}, ⟨Finset.singleton_subset_iff.mpr hyγ, y, rfl⟩, hp⟩⟩
  have hinj : Set.InjOn (fun y ↦ ({x, y} : Finset S)) γ := fun y₁ hy₁ y₂ _ hpair ↦ by
    have hmem : y₁ ∈ ({x, y₂} : Finset S) := by
      rw [← show ({x, y₁} : Finset S) = {x, y₂} from hpair]; simp
    exact (Finset.mem_insert.mp hmem).resolve_left (fun h ↦ hx (h ▸ hy₁)) |> Finset.mem_singleton.mp
  rw [himg, Finset.sum_image hinj, crossEnergy_singleton_left]
  exact Finset.sum_congr rfl fun y hy ↦ unorderedPairEnergy_pair hΦ (fun hxy ↦ hx (hxy ▸ hy))

theorem configEnergy_pair {S : Type*} [DecidableEq S] {Φ : S → S → WithTop ℝ}
    (hΦ : IsSymmetricPotential Φ) {x y : S} (hxy : x ≠ y) : configEnergy Φ {x, y} = Φ x y := by
  rw [configEnergy_insert hΦ (Finset.notMem_singleton.mpr hxy), configEnergy_singleton, add_zero,
    crossEnergy_singleton_left, Finset.sum_singleton]
theorem configEnergy_union_disjoint {S : Type*} [DecidableEq S] {Φ : S → S → WithTop ℝ}
    (hΦ : IsSymmetricPotential Φ) {η γ : Finset S} (hdisj : Disjoint η γ) :
    configEnergy Φ (η ∪ γ) = configEnergy Φ η + configEnergy Φ γ + crossEnergy Φ η γ := by
  induction η using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have hxγ : x ∉ γ := Finset.disjoint_left.mp hdisj (Finset.mem_insert_self x s)
    have hsγ : Disjoint s γ := hdisj.mono_left (Finset.subset_insert x s)
    rw [Finset.insert_union, configEnergy_insert hΦ (Finset.notMem_union.mpr ⟨hx, hxγ⟩),
      crossEnergy_union_right Φ {x} hsγ, ih hsγ, configEnergy_insert hΦ hx,
      crossEnergy_insert_left Φ hx γ]; abel

/-- Energy decomposition `U(η ∪ γ) = W(x₁; η \ {x₁}) + W(x₁; γ) + U((η \ {x₁}) ∪ γ)`. -/
theorem configEnergy_insert_union_eq {S : Type*} [DecidableEq S] {Φ : S → S → WithTop ℝ}
    (hΦ : IsSymmetricPotential Φ) {η γ : Finset S} {x₁ : S} (hx₁ : x₁ ∈ η)
    (hdisj : Disjoint η γ) : configEnergy Φ (η ∪ γ) =
      crossEnergy Φ {x₁} (η.erase x₁) + crossEnergy Φ {x₁} γ + configEnergy Φ (η.erase x₁ ∪ γ) := by
  have hx₁_not : x₁ ∉ η.erase x₁ ∪ γ :=
    Finset.notMem_union.mpr ⟨Finset.notMem_erase x₁ η, Finset.disjoint_left.mp hdisj hx₁⟩
  have hunion : η ∪ γ = insert x₁ (η.erase x₁ ∪ γ) := by
    rw [← Finset.insert_union, Finset.insert_erase hx₁]
  rw [hunion, configEnergy_insert hΦ hx₁_not,
    crossEnergy_union_right Φ {x₁} (hdisj.mono_left (Finset.erase_subset x₁ η)), add_assoc]

theorem two_nsmul_configEnergy_eq_sum_erase {S : Type*} [DecidableEq S] {Φ : S → S → WithTop ℝ}
    (hΦ : IsSymmetricPotential Φ) (η : Finset S) :
    2 • configEnergy Φ η = ∑ x ∈ η, crossEnergy Φ {x} (η.erase x) := by
  induction η using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [configEnergy_insert hΦ ha, two_nsmul, Finset.sum_insert ha, Finset.erase_insert ha]
    have hsum : ∑ x ∈ s, crossEnergy Φ {x} ((insert a s).erase x) =
        crossEnergy Φ {a} s + ∑ x ∈ s, crossEnergy Φ {x} (s.erase x) := by
      rw [Finset.sum_congr rfl fun x hx ↦ by
        have hxa : x ≠ a := fun h ↦ ha (h ▸ hx)
        have ha_not : a ∉ s.erase x := fun h ↦ ha (Finset.mem_of_mem_erase h)
        rw [Finset.erase_insert_of_ne hxa.symm, crossEnergy_insert_right Φ {x} ha_not,
          crossEnergy_singleton_left, Finset.sum_singleton, hΦ x a],
        Finset.sum_add_distrib, crossEnergy_singleton_left]
    rw [hsum, ← ih, two_nsmul]; abel

/-! ### 3. Condition (A): stability, Ruelle peeling bound, and regularity -/

/-- Stability condition `U(γ) ≥ -B |γ|` (`B ≥ 0`) on a pair potential `Φ`. -/
def IsStablePotential {S : Type*} (Φ : S → S → WithTop ℝ) (B : ℝ) : Prop :=
  0 ≤ B ∧ ∀ γ : Finset S, ((-B * (γ.card : ℝ) : ℝ) : WithTop ℝ) ≤ configEnergy Φ γ
theorem isStablePotential_def {S : Type*} (Φ : S → S → WithTop ℝ) (B : ℝ) :
    IsStablePotential Φ B =
      (0 ≤ B ∧ ∀ γ : Finset S, ((-B * (γ.card : ℝ) : ℝ) : WithTop ℝ) ≤ configEnergy Φ γ) := by rfl
@[simp, grind =] theorem isStablePotential_iff {S : Type*}
    {Φ : S → S → WithTop ℝ} {B : ℝ} : IsStablePotential Φ B ↔
      0 ≤ B ∧ ∀ γ : Finset S, ((-B * (γ.card : ℝ) : ℝ) : WithTop ℝ) ≤ configEnergy Φ γ := by rfl
private lemma two_mul_neg_le_potential_of_ne {S : Type*} {Φ : S → S → WithTop ℝ}
    {B : ℝ} (hΦ_symm : IsSymmetricPotential Φ) (hΦ_stab : IsStablePotential Φ B) {x y : S}
    (hxy : x ≠ y) : ((-2 * B : ℝ) : WithTop ℝ) ≤ Φ x y := by
  classical
  have hpair := hΦ_stab.2 {x, y}
  rw [configEnergy_pair hΦ_symm hxy, Finset.card_pair hxy] at hpair; convert hpair using 2; ring

/-- **Ruelle's stability peeling lemma**: for symmetric `Φ` with `IsStablePotential Φ B` and
`η.Nonempty`, there exists `x₁ ∈ η` such that `W(x₁; η \ {x₁}) ≥ -2 B`. -/
theorem exists_peeling_point_ge_neg_two_mul {S : Type*} [DecidableEq S] {Φ : S → S → WithTop ℝ}
    {B : ℝ} (hΦ_symm : IsSymmetricPotential Φ) (hΦ_stab : IsStablePotential Φ B) {η : Finset S}
    (hη : η.Nonempty) :
    ∃ x₁ ∈ η, ((-2 * B : ℝ) : WithTop ℝ) ≤ crossEnergy Φ {x₁} (η.erase x₁) := by
  by_cases htop : ∃ x₁ ∈ η, crossEnergy Φ {x₁} (η.erase x₁) = ⊤
  · rcases htop with ⟨x₁, hx₁, htop₁⟩; exact ⟨x₁, hx₁, htop₁ ▸ le_top⟩
  · push Not at htop; let w : S → ℝ := fun x ↦
      if hx : x ∈ η then (crossEnergy Φ {x} (η.erase x)).untop (htop x hx) else 0
    have hw_coe : ∀ x ∈ η, ((w x : ℝ) : WithTop ℝ) = crossEnergy Φ {x} (η.erase x) := fun x hx ↦ by
      dsimp only [w]; split_ifs; exact WithTop.coe_untop _ _
    have hsum_coe : ((∑ x ∈ η, w x : ℝ) : WithTop ℝ) = 2 • configEnergy Φ η := by
      rw [WithTop.coe_sum, Finset.sum_congr rfl hw_coe,
        ← two_nsmul_configEnergy_eq_sum_erase hΦ_symm]
    have hadd := add_le_add (hΦ_stab.2 η) (hΦ_stab.2 η)
    rw [← WithTop.coe_add, ← two_nsmul (configEnergy Φ η), ← hsum_coe] at hadd; by_contra! hlt
    have hsum_lt : ∑ x ∈ η, w x < ∑ _x ∈ η, (-2 * B : ℝ) := Finset.sum_lt_sum_of_nonempty hη
      fun x hx ↦ WithTop.coe_lt_coe.mp (by rw [hw_coe x hx]; exact hlt x hx)
    rw [Finset.sum_const, nsmul_eq_mul] at hsum_lt; linarith [WithTop.coe_le_coe.mp hadd]

/-- Regularity condition `∫ |exp(-β Φ(x, y)) - 1| dσ(y) ≤ C` (`C ≥ 0`) at temperature `β`. -/
def IsRegularPotential {S : Type*} [MeasurableSpace S] (σ : Measure S) (Φ : S → S → WithTop ℝ)
    (β C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ x : S, Integrable (fun y ↦ boltzmannExp β (Φ x y) - 1) σ ∧
    ∫ y, |boltzmannExp β (Φ x y) - 1| ∂σ ≤ C
theorem isRegularPotential_def {S : Type*} [MeasurableSpace S] (σ : Measure S)
    (Φ : S → S → WithTop ℝ) (β C : ℝ) : IsRegularPotential σ Φ β C =
      (0 ≤ C ∧ ∀ x : S, Integrable (fun y ↦ boltzmannExp β (Φ x y) - 1) σ ∧
        ∫ y, |boltzmannExp β (Φ x y) - 1| ∂σ ≤ C) := by rfl
@[simp, grind =] theorem isRegularPotential_iff {S : Type*} [MeasurableSpace S] {σ : Measure S}
    {Φ : S → S → WithTop ℝ} {β C : ℝ} : IsRegularPotential σ Φ β C ↔
      0 ≤ C ∧ ∀ x : S, Integrable (fun y ↦ boltzmannExp β (Φ x y) - 1) σ ∧
        ∫ y, |boltzmannExp β (Φ x y) - 1| ∂σ ≤ C := by rfl

/-! ### 4. Mayer `K`-kernel and finite subset expansion -/

/-- Mayer kernel `K(x; ξ) = ∏_{y ∈ ξ} (exp(-β Φ(x, y)) - 1)` for `x : S` and `ξ : Finset S`. -/
def mayerK {S : Type*} (Φ : S → S → WithTop ℝ) (β : ℝ) (x : S) (ξ : Finset S) : ℝ :=
  ∏ y ∈ ξ, (boltzmannExp β (Φ x y) - 1)
theorem mayerK_def {S : Type*} (Φ : S → S → WithTop ℝ) (β : ℝ) (x : S) (ξ : Finset S) :
    mayerK Φ β x ξ = ∏ y ∈ ξ, (boltzmannExp β (Φ x y) - 1) := by rfl
@[simp, grind =] theorem mayerK_empty {S : Type*} (Φ : S → S → WithTop ℝ) (β : ℝ) (x : S) :
    mayerK Φ β x ∅ = 1 := by simp [mayerK_def]
@[simp, grind =] theorem mayerK_singleton {S : Type*} (Φ : S → S → WithTop ℝ) (β : ℝ) (x y : S) :
    mayerK Φ β x {y} = boltzmannExp β (Φ x y) - 1 := by simp [mayerK_def]
theorem mayerK_insert {S : Type*} [DecidableEq S] (Φ : S → S → WithTop ℝ) (β : ℝ) (x : S) {y : S}
    {ξ : Finset S} (hy : y ∉ ξ) :
    mayerK Φ β x (insert y ξ) = (boltzmannExp β (Φ x y) - 1) * mayerK Φ β x ξ := by
  rw [mayerK_def, Finset.prod_insert hy, ← mayerK_def]

/-- **Mayer subset expansion**: `exp(-β W({x₁}; γ)) = ∑_{ξ ⊆ γ} K(x₁; ξ)`. -/
theorem boltzmannExp_crossEnergy_singleton_eq_sum_mayerK {S : Type*} (Φ : S → S → WithTop ℝ)
    (β : ℝ) (x₁ : S) (γ : Finset S) :
    boltzmannExp β (crossEnergy Φ {x₁} γ) = ∑ ξ ∈ γ.powerset, mayerK Φ β x₁ ξ := by
  classical
  induction γ using Finset.induction_on with
  | empty => simp
  | @insert y s hy ih =>
    rw [crossEnergy_insert_right Φ {x₁} hy, crossEnergy_singleton_left, Finset.sum_singleton,
      boltzmannExp_add, ih, Finset.powerset_insert]
    have hdisj : Disjoint s.powerset (s.powerset.image (insert y)) := by
      rw [Finset.disjoint_left]; intro ξ hξ hξi; rcases Finset.mem_image.mp hξi with ⟨ζ, _, rfl⟩
      exact hy (Finset.mem_powerset.mp hξ (Finset.mem_insert_self y ζ))
    have hinj : Set.InjOn (insert y) (s.powerset : Set (Finset S)) := fun ξ₁ hξ₁ ξ₂ hξ₂ hins ↦ by
      have hy₁ : y ∉ ξ₁ := fun h ↦ hy (Finset.mem_powerset.mp (Finset.mem_coe.mp hξ₁) h)
      have hy₂ : y ∉ ξ₂ := fun h ↦ hy (Finset.mem_powerset.mp (Finset.mem_coe.mp hξ₂) h)
      simpa [Finset.erase_insert hy₁, Finset.erase_insert hy₂] using
        congrArg (fun t : Finset S ↦ t.erase y) hins
    rw [Finset.sum_union hdisj, Finset.sum_image hinj,
      show ∑ ξ ∈ s.powerset, mayerK Φ β x₁ (insert y ξ) =
        (boltzmannExp β (Φ x₁ y) - 1) * ∑ ξ ∈ s.powerset, mayerK Φ β x₁ ξ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ξ hξ ↦
            mayerK_insert Φ β x₁ fun h ↦ hy (Finset.mem_powerset.mp hξ h)]; ring

/-! ### 5. Product-measure helpers for atomless configurations -/

private lemma ae_ne_coord_pi {S : Type*} [MeasurableSpace S] [MeasurableEq S] (σ : Measure S)
    [SigmaFinite σ] [NullSingletonClass σ] {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    ∀ᵐ x ∂Measure.pi (fun _ : Fin n ↦ σ), x i ≠ x j := by
  rw [ae_iff]; classical
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n ↦ S) (· ≠ i)
  have mp := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin n ↦ σ) (· ≠ i)
  let E : Set (({k : Fin n // k ≠ i} → S) × ({k : Fin n // ¬k ≠ i} → S)) :=
    {p | p.2 ⟨i, not_not.mpr rfl⟩ = p.1 ⟨j, hij.symm⟩}
  have hE : MeasurableSet E := measurableSet_eq_fun
    ((measurable_pi_apply _).comp measurable_snd) ((measurable_pi_apply _).comp measurable_fst)
  rw [show {x : Fin n → S | ¬x i ≠ x j} = e ⁻¹' E by ext x; simp [e, E, eq_comm],
    mp.measure_preimage hE.nullMeasurableSet, Measure.prod_apply hE]
  have hzero (z : {k : Fin n // k ≠ i} → S) :
      (Measure.pi fun _ : {k : Fin n // ¬k ≠ i} ↦ σ) (Prod.mk z ⁻¹' E) = 0 := by
    rw [show Prod.mk z ⁻¹' E = Set.univ.pi fun _ : {k : Fin n // ¬k ≠ i} ↦ {z ⟨j, hij.symm⟩} by
      ext y; simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_singleton_iff, E]
      exact ⟨fun h ⟨_, hk⟩ ↦ (congrArg y (Subtype.ext (not_not.mp hk))).trans h,
        fun h ↦ h ⟨i, not_not.mpr rfl⟩⟩, Measure.pi_pi]
    exact Finset.prod_eq_zero (Finset.mem_univ ⟨i, not_not.mpr rfl⟩) (measure_singleton _)
  simp [hzero]
private lemma ae_injective_pi {S : Type*} [MeasurableSpace S] [MeasurableEq S] (σ : Measure S)
    [SigmaFinite σ] [NullSingletonClass σ] (n : ℕ) :
    ∀ᵐ x ∂Measure.pi (fun _ : Fin n ↦ σ), Function.Injective x := by
  have hall : ∀ p : Fin n × Fin n,
      ∀ᵐ x ∂Measure.pi (fun _ : Fin n ↦ σ), p.1 ≠ p.2 → x p.1 ≠ x p.2 := fun ⟨i, j⟩ ↦
    if hij : i = j then Eventually.of_forall fun _ hne ↦ absurd hij hne
    else (ae_ne_coord_pi σ hij).mono fun _ hne _ ↦ hne
  exact (eventually_all.mpr hall).mono fun _ hx i j hij ↦ by by_contra hne; exact hx (i, j) hne hij
private lemma ae_disjoint_finset_image_pi {S : Type*} [MeasurableSpace S]
    [DecidableEq S] (σ : Measure S) [SigmaFinite σ]
    [NullSingletonClass σ] (A : Finset S) (n : ℕ) :
    ∀ᵐ x ∂Measure.pi (fun _ : Fin n ↦ σ), Disjoint A (Finset.univ.image x) := by
  refine (eventually_all.mpr fun i : Fin n ↦
    (Measure.quasiMeasurePreserving_eval (fun _ : Fin n ↦ σ) i).ae
      (A.finite_toSet.countable.ae_notMem σ)).mono fun x hx ↦
    Finset.disjoint_right.mpr fun _ hy ↦ ?_
  rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩; exact hx i

/-- Ordered-pair formula `U({x_0, ..., x_{n-1}}) = ∑_{i < j} Φ(x_i, x_j)` for injective tuples. -/
theorem configEnergy_image_fin_of_injective {S : Type*} [DecidableEq S]
    {Φ : S → S → WithTop ℝ} (hΦ : IsSymmetricPotential Φ) {n : ℕ} {x : Fin n → S}
    (hx : Function.Injective x) : configEnergy Φ (Finset.univ.image x) =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (i < ·), Φ (x i) (x j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have himg : (Finset.univ : Finset (Fin (n + 1))).image x =
        insert (x 0) ((Finset.univ : Finset (Fin n)).image (x ∘ Fin.succ)) := by
      ext z; simp [Fin.exists_fin_succ, eq_comm]
    have hx0 : x 0 ∉ (Finset.univ : Finset (Fin n)).image (x ∘ Fin.succ) := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
      exact fun ⟨k, hk⟩ ↦ Fin.succ_ne_zero k (hx hk)
    have hinj_succ : Function.Injective (x ∘ Fin.succ) := hx.comp (Fin.succ_injective n)
    rw [himg, configEnergy_insert hΦ hx0, ih hinj_succ, crossEnergy_singleton_left,
      Finset.sum_image (fun i _ j _ hij ↦ hinj_succ hij), Fin.sum_univ_succ]; congr 1
    · rw [show (Finset.univ : Finset (Fin (n + 1))).filter ((0 : Fin (n + 1)) < ·) =
          (Finset.univ : Finset (Fin n)).map ⟨Fin.succ, Fin.succ_injective n⟩ by
        ext j; refine Fin.cases ?_ ?_ j <;> simp, Finset.sum_map]; rfl
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show (Finset.univ : Finset (Fin (n + 1))).filter (i.succ < ·) =
          ((Finset.univ : Finset (Fin n)).filter (i < ·)).map ⟨Fin.succ, Fin.succ_injective n⟩ by
        ext j; refine Fin.cases ?_ ?_ j <;> simp [Fin.succ_lt_succ_iff], Finset.sum_map]; rfl

private lemma aestronglyMeasurable_mayerK_mul_boltzmannExp {S : Type*} [MeasurableSpace S]
    [MeasurableEq S] [DecidableEq S] (σ : Measure S) [SigmaFinite σ] [NullSingletonClass σ]
    {Φ : S → S → WithTop ℝ} (hΦ_symm : IsSymmetricPotential Φ) {β : ℝ}
    (hΦ_meas : Measurable fun p : S × S ↦ boltzmannExp β (Φ p.1 p.2)) (ζ : Finset S) (x₁ : S)
    {M : ℕ} (I : Finset (Fin M)) : AEStronglyMeasurable (fun x : Fin M → S ↦
      mayerK Φ β x₁ (I.image x) * boltzmannExp β (configEnergy Φ (ζ ∪ Finset.univ.image x)))
      (Measure.pi fun _ : Fin M ↦ σ) := by
  have hp (a b : (Fin M → S) → S) (ha : Measurable a) (hb : Measurable b) :
      Measurable fun x : Fin M → S ↦ boltzmannExp β (Φ (a x) (b x)) := hΦ_meas.comp (ha.prodMk hb)
  let g : (Fin M → S) → ℝ := fun x ↦ (∏ i ∈ I, (boltzmannExp β (Φ x₁ (x i)) - 1)) *
    (boltzmannExp β (configEnergy Φ ζ) *
      (∏ i : Fin M, ∏ j ∈ Finset.univ.filter (i < ·), boltzmannExp β (Φ (x i) (x j))) *
      ∏ z ∈ ζ, ∏ i : Fin M, boltzmannExp β (Φ z (x i)))
  have hg_meas : Measurable g := Measurable.mul (Finset.measurable_prod I fun i _ ↦
      (hp _ _ measurable_const (measurable_pi_apply i)).sub measurable_const)
    (Measurable.mul (Measurable.mul measurable_const (Finset.measurable_prod Finset.univ fun i _ ↦
        Finset.measurable_prod (Finset.univ.filter (i < ·)) fun j _ ↦
          hp _ _ (measurable_pi_apply i) (measurable_pi_apply j)))
      (Finset.measurable_prod ζ fun z _ ↦ Finset.measurable_prod Finset.univ fun i _ ↦
        hp _ _ measurable_const (measurable_pi_apply i)))
  refine hg_meas.aestronglyMeasurable.congr ?_
  filter_upwards [ae_injective_pi σ M, ae_disjoint_finset_image_pi σ ζ M] with x hx_inj hx_disj
  simp only [g]; rw [mayerK_def, Finset.prod_image fun i _ j _ hij ↦ hx_inj hij,
    configEnergy_union_disjoint hΦ_symm hx_disj, boltzmannExp_add, boltzmannExp_add,
    configEnergy_image_fin_of_injective hΦ_symm hx_inj, boltzmannExp_finset_sum]
  congr 1; congr 1
  · congr 1; exact (Finset.prod_congr rfl fun i _ ↦ boltzmannExp_finset_sum β _ _).symm
  · rw [crossEnergy_def, boltzmannExp_finset_sum]; refine (Finset.prod_congr rfl fun z _ ↦ ?_).symm
    rw [Finset.sum_image (fun i _ j _ hij ↦ hx_inj hij), boltzmannExp_finset_sum]

/-- Bochner integrability of Mayer-weighted finite-volume Boltzmann factors for stable symmetric
potentials at `β ≥ 0` on finite-measure windows `Λ`. -/
theorem integrable_indicator_mayerK_mul_boltzmannExp {S : Type*} [MeasurableSpace S]
    [MeasurableEq S] [DecidableEq S] (σ : Measure S) [SigmaFinite σ] [NullSingletonClass σ]
    {Φ : S → S → WithTop ℝ} {B β : ℝ} (hΦ_symm : IsSymmetricPotential Φ)
    (hΦ_stab : IsStablePotential Φ B) (hβ : 0 ≤ β)
    (hΦ_meas : Measurable fun p : S × S ↦ boltzmannExp β (Φ p.1 p.2))
    {Λ : Set S} (hΛ : MeasurableSet Λ) (hΛ_fin : σ Λ ≠ ∞)
    (ζ : Finset S) (x₁ : S) {M : ℕ} (I : Finset (Fin M)) :
    Integrable (fun x : Fin M → S ↦ (Set.univ.pi fun _ ↦ Λ).indicator
      (fun x ↦ mayerK Φ β x₁ (I.image x) *
        boltzmannExp β (configEnergy Φ (ζ ∪ Finset.univ.image x))) x)
      (Measure.pi fun _ : Fin M ↦ σ) := by
  have hbox_meas : MeasurableSet (Set.univ.pi fun _ : Fin M ↦ Λ) := MeasurableSet.univ_pi fun _ ↦ hΛ
  have hbox_fin : (Measure.pi fun _ : Fin M ↦ σ) (Set.univ.pi fun _ ↦ Λ) < ∞ := by
    rw [Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact ENNReal.pow_lt_top hΛ_fin.lt_top
  let Kbound : ℝ := (Real.exp (2 * β * B) + 1) ^ I.card * Real.exp (β * B * ((ζ.card + M : ℕ) : ℝ))
  refine ((integrable_indicator_iff hbox_meas).mpr (integrableOn_const hbox_fin.ne) :
    Integrable ((Set.univ.pi fun _ : Fin M ↦ Λ).indicator fun _ ↦ Kbound) _).mono'
      ((aestronglyMeasurable_mayerK_mul_boltzmannExp σ hΦ_symm hΦ_meas ζ x₁ I).indicator
        hbox_meas) ?_
  filter_upwards [ae_injective_pi σ M, ae_disjoint_finset_image_pi σ {x₁} M] with x hx_inj hx_x₁
  by_cases hx_box : x ∈ Set.univ.pi fun _ : Fin M ↦ Λ
  · rw [Set.indicator_of_mem hx_box, Set.indicator_of_mem hx_box, Real.norm_eq_abs, abs_mul]
    have hmayer_le : |mayerK Φ β x₁ (I.image x)| ≤ (Real.exp (2 * β * B) + 1) ^ I.card := by
      rw [mayerK_def, Finset.abs_prod, Finset.prod_image fun i _ j _ hij ↦ hx_inj hij,
        ← Finset.prod_const (s := I) (Real.exp (2 * β * B) + 1)]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ ?_
      have hne : x₁ ≠ x i := fun h ↦ Finset.disjoint_left.mp hx_x₁ (Finset.mem_singleton_self x₁)
        (h ▸ Finset.mem_image_of_mem x (Finset.mem_univ i))
      have hboltz := boltzmannExp_anti_of_nonneg hβ
        (two_mul_neg_le_potential_of_ne hΦ_symm hΦ_stab hne)
      rw [boltzmannExp_coe, show -β * (-2 * B) = 2 * β * B by ring] at hboltz
      exact (abs_sub _ _).trans
        (by rw [abs_of_nonneg (boltzmannExp_nonneg β (Φ x₁ (x i))), abs_one]; linarith)
    have henergy_le : |boltzmannExp β (configEnergy Φ (ζ ∪ Finset.univ.image x))| ≤
        Real.exp (β * B * ((ζ.card + M : ℕ) : ℝ)) := by
      rw [abs_of_nonneg (boltzmannExp_nonneg _ _)]
      have hstab := boltzmannExp_anti_of_nonneg hβ (hΦ_stab.2 (ζ ∪ Finset.univ.image x))
      rw [boltzmannExp_coe, show -β * (-B * ((ζ ∪ Finset.univ.image x).card : ℝ)) =
          β * B * ((ζ ∪ Finset.univ.image x).card : ℝ) by ring] at hstab
      refine hstab.trans (Real.exp_le_exp.mpr ?_)
      have hcard : ((ζ ∪ Finset.univ.image x).card : ℝ) ≤ ((ζ.card + M : ℕ) : ℝ) := by
        exact_mod_cast (Finset.card_union_le ζ (Finset.univ.image x)).trans
          (Nat.add_le_add_left (Finset.card_image_le.trans (by simp)) _)
      exact mul_le_mul_of_nonneg_left hcard (mul_nonneg hβ hΦ_stab.1)
    exact mul_le_mul hmayer_le henergy_le (abs_nonneg _) (by positivity)
  · simp [Set.indicator_of_notMem hx_box]

private lemma integral_pi_split_subset {S : Type*} [MeasurableSpace S] [DecidableEq S]
    (σ : Measure S) [SigmaFinite σ] {Λ : Set S} {M k : ℕ} (I : Finset (Fin M)) (hI : I.card = k)
    (F : Finset S → Finset S → ℝ) (hInt : Integrable (fun x : Fin M → S ↦
      (Set.univ.pi fun _ ↦ Λ).indicator (fun x ↦ F (I.image x) (Iᶜ.image x)) x)
      (Measure.pi fun _ : Fin M ↦ σ)) :
    ∫ x : Fin M → S, (Set.univ.pi fun _ ↦ Λ).indicator (fun x ↦ F (I.image x) (Iᶜ.image x)) x
        ∂Measure.pi (fun _ : Fin M ↦ σ) = ∫ y : Fin k → S, (Set.univ.pi fun _ ↦ Λ).indicator
        (fun y ↦ ∫ z : Fin (M - k) → S, (Set.univ.pi fun _ ↦ Λ).indicator
          (fun z ↦ F (Finset.univ.image y) (Finset.univ.image z)) z
          ∂Measure.pi (fun _ : Fin (M - k) ↦ σ)) y ∂Measure.pi (fun _ : Fin k ↦ σ) := by
  let e₁ : Fin k ≃ {i : Fin M // i ∈ I} := (I.equivFin.trans (finCongr hI)).symm
  let e₂ : Fin (M - k) ≃ {i : Fin M // i ∉ I} :=
    ((Equiv.subtypeEquivRight fun i : Fin M ↦ Finset.mem_compl.symm).trans
      (Iᶜ.equivFin.trans (finCongr (by rw [Finset.card_compl, Fintype.card_fin, hI])))).symm
  let πI : Fin k ⊕ Fin (M - k) ≃ Fin M := (Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl (· ∈ I))
  let ΦI : ((Fin k → S) × (Fin (M - k) → S)) ≃ᵐ (Fin M → S) :=
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin k ⊕ Fin (M - k) ↦ S)).symm.trans
      (MeasurableEquiv.piCongrLeft (fun _ : Fin M ↦ S) πI)
  have mpI := (measurePreserving_piCongrLeft (fun _ : Fin M ↦ σ) πI).comp
    (measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin k ⊕ Fin (M - k) ↦ σ))
  have hΦ_inl (y : Fin k → S) (z : Fin (M - k) → S) (a : Fin k) : ΦI (y, z) (e₁ a).1 = y a := by
    change Equiv.piCongrLeft (fun _ : Fin M ↦ S) πI
      ((Equiv.sumPiEquivProdPi (fun _ : Fin k ⊕ Fin (M - k) ↦ S)).symm (y, z))
      (πI (Sum.inl a)) = y a; rw [Equiv.piCongrLeft_apply_apply]; rfl
  have hΦ_inr (y : Fin k → S) (z : Fin (M - k) → S) (b : Fin (M - k)) :
      ΦI (y, z) (e₂ b).1 = z b := by
    change Equiv.piCongrLeft (fun _ : Fin M ↦ S) πI
      ((Equiv.sumPiEquivProdPi (fun _ : Fin k ⊕ Fin (M - k) ↦ S)).symm (y, z))
      (πI (Sum.inr b)) = z b; rw [Equiv.piCongrLeft_apply_apply]; rfl
  have himg_I (y : Fin k → S) (z : Fin (M - k) → S) :
      I.image (ΦI (y, z)) = Finset.univ.image y := by
    ext u; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨m, hm, hmu⟩ ↦ ⟨e₁.symm ⟨m, hm⟩,
        by rw [← hΦ_inl y z (e₁.symm ⟨m, hm⟩), e₁.apply_symm_apply, hmu]⟩,
      fun ⟨a, hau⟩ ↦ ⟨(e₁ a).1, (e₁ a).2, (hΦ_inl y z a).trans hau⟩⟩
  have himg_Ic (y : Fin k → S) (z : Fin (M - k) → S) :
      Iᶜ.image (ΦI (y, z)) = Finset.univ.image z := by
    ext u; simp only [Finset.mem_image, Finset.mem_compl, Finset.mem_univ, true_and]
    exact ⟨fun ⟨m, hm, hmu⟩ ↦ ⟨e₂.symm ⟨m, hm⟩,
        by rw [← hΦ_inr y z (e₂.symm ⟨m, hm⟩), e₂.apply_symm_apply, hmu]⟩,
      fun ⟨b, hbu⟩ ↦ ⟨(e₂ b).1, (e₂ b).2, (hΦ_inr y z b).trans hbu⟩⟩
  have hbox_iff (y : Fin k → S) (z : Fin (M - k) → S) :
      ΦI (y, z) ∈ (Set.univ.pi fun _ : Fin M ↦ Λ) ↔
        y ∈ (Set.univ.pi fun _ : Fin k ↦ Λ) ∧ z ∈ (Set.univ.pi fun _ : Fin (M - k) ↦ Λ) := by
    simp only [Set.mem_univ_pi]
    refine ⟨fun hx ↦ ⟨fun a ↦ hΦ_inl y z a ▸ hx (e₁ a).1, fun b ↦ hΦ_inr y z b ▸ hx (e₂ b).1⟩,
      fun ⟨hy, hz⟩ m ↦ ?_⟩; by_cases hm : m ∈ I
    · have h := hΦ_inl y z (e₁.symm ⟨m, hm⟩); rw [e₁.apply_symm_apply] at h; exact h.symm ▸ hy _
    · have h := hΦ_inr y z (e₂.symm ⟨m, hm⟩); rw [e₂.apply_symm_apply] at h; exact h.symm ▸ hz _
  let g := fun x : Fin M → S ↦
    (Set.univ.pi fun _ ↦ Λ).indicator (fun x ↦ F (I.image x) (Iᶜ.image x)) x
  rw [show (∫ x : Fin M → S, g x ∂Measure.pi fun _ : Fin M ↦ σ) =
      ∫ p, g (ΦI p) ∂(Measure.pi fun _ : Fin k ↦ σ).prod (Measure.pi fun _ : Fin (M - k) ↦ σ) from
        (mpI.integral_comp' g).symm, MeasureTheory.integral_prod (fun p ↦ g (ΦI p))
      ((mpI.integrable_comp_emb ΦI.measurableEmbedding).mpr hInt)]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  by_cases hy : y ∈ Set.univ.pi fun _ : Fin k ↦ Λ
  · rw [Set.indicator_of_mem hy]; refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    by_cases hz : z ∈ Set.univ.pi fun _ : Fin (M - k) ↦ Λ
    · simp [g, Set.indicator_of_mem ((hbox_iff y z).mpr ⟨hy, hz⟩), Set.indicator_of_mem hz,
        himg_I, himg_Ic]
    · simp [g, Set.indicator_of_notMem (fun h ↦ hz ((hbox_iff y z).mp h).2),
        Set.indicator_of_notMem hz]
  · rw [Set.indicator_of_notMem hy]; have hzero (z : Fin (M - k) → S) : g (ΦI (y, z)) = 0 :=
      Set.indicator_of_notMem (fun h ↦ hy ((hbox_iff y z).mp h).1) _; simp [hzero]

/-! ### 6. Canonical partition function, correlation functions, and finite-volume recurrence -/

private lemma integral_fin_zero_pi {S : Type*} [MeasurableSpace S] (σ : Measure S)
    (f : (Fin 0 → S) → ℝ) : ∫ x : Fin 0 → S, f x ∂Measure.pi (fun _ : Fin 0 ↦ σ) = f ![] := by
  have hf : f = fun _ : Fin 0 → S ↦ f ![] := funext fun x ↦ congrArg f (Subsingleton.elim x ![])
  have hpi : (Measure.pi fun _ : Fin 0 ↦ σ) Set.univ = 1 := by
    simp [@Measure.pi_univ (Fin 0) (fun _ ↦ S) _ _ (fun _ ↦ σ) (fun i ↦ i.elim0)]
  rw [hf, integral_const, measureReal_def, hpi, ENNReal.toReal_one, one_smul]

/-- Canonical partition function `Z_Λ(β, N) = (1 / N!) ∫_{Λ^N} exp(-β U({x})) dσ^N(x)`. -/
def canonicalPartitionFun {S : Type*} [MeasurableSpace S] [DecidableEq S] (σ : Measure S)
    (Φ : S → S → WithTop ℝ) (β : ℝ) (Λ : Set S) (N : ℕ) : ℝ :=
  (1 / (N.factorial : ℝ)) * ∫ x : Fin N → S, (Set.univ.pi fun _ ↦ Λ).indicator
    (fun x ↦ boltzmannExp β (configEnergy Φ (Finset.univ.image x))) x
    ∂Measure.pi (fun _ : Fin N ↦ σ)
theorem canonicalPartitionFun_def {S : Type*} [MeasurableSpace S] [DecidableEq S] (σ : Measure S)
    (Φ : S → S → WithTop ℝ) (β : ℝ) (Λ : Set S) (N : ℕ) :
    canonicalPartitionFun σ Φ β Λ N = (1 / (N.factorial : ℝ)) * ∫ x : Fin N → S,
      (Set.univ.pi fun _ ↦ Λ).indicator
        (fun x ↦ boltzmannExp β (configEnergy Φ (Finset.univ.image x))) x
      ∂Measure.pi (fun _ : Fin N ↦ σ) := by rfl
@[simp, grind =] theorem canonicalPartitionFun_zero {S : Type*} [MeasurableSpace S] [DecidableEq S]
    (σ : Measure S) (Φ : S → S → WithTop ℝ) (β : ℝ) (Λ : Set S) :
    canonicalPartitionFun σ Φ β Λ 0 = 1 := by
  rw [canonicalPartitionFun_def, integral_fin_zero_pi]; simp
theorem canonicalPartitionFun_nonneg {S : Type*} [MeasurableSpace S] [DecidableEq S] (σ : Measure S)
    (Φ : S → S → WithTop ℝ) (β : ℝ) (Λ : Set S) (N : ℕ) : 0 ≤ canonicalPartitionFun σ Φ β Λ N :=
  mul_nonneg (by positivity)
    (integral_nonneg fun x ↦ Set.indicator_nonneg (fun _ _ ↦ boltzmannExp_nonneg _ _) x)

/-- Finite-volume canonical correlation function `ρ_Λ^{(N)}(η)` (`0` when `|η| > N`). -/
def canonicalCorrelation {S : Type*} [MeasurableSpace S] [DecidableEq S] (σ : Measure S)
    (Φ : S → S → WithTop ℝ) (β : ℝ) (Λ : Set S) (N : ℕ) (η : Finset S) : ℝ :=
  if η.card ≤ N then (1 / (canonicalPartitionFun σ Φ β Λ N * ((N - η.card).factorial : ℝ))) *
    ∫ x : Fin (N - η.card) → S, (Set.univ.pi fun _ ↦ Λ).indicator
      (fun x ↦ boltzmannExp β (configEnergy Φ (η ∪ Finset.univ.image x))) x
      ∂Measure.pi (fun _ : Fin (N - η.card) ↦ σ) else 0
theorem canonicalCorrelation_def {S : Type*} [MeasurableSpace S] [DecidableEq S] (σ : Measure S)
    (Φ : S → S → WithTop ℝ) (β : ℝ) (Λ : Set S) (N : ℕ) (η : Finset S) :
    canonicalCorrelation σ Φ β Λ N η =
      if η.card ≤ N then (1 / (canonicalPartitionFun σ Φ β Λ N * ((N - η.card).factorial : ℝ))) *
        ∫ x : Fin (N - η.card) → S, (Set.univ.pi fun _ ↦ Λ).indicator
          (fun x ↦ boltzmannExp β (configEnergy Φ (η ∪ Finset.univ.image x))) x
          ∂Measure.pi (fun _ : Fin (N - η.card) ↦ σ) else 0 := by rfl
theorem canonicalCorrelation_empty {S : Type*} [MeasurableSpace S] [DecidableEq S] (σ : Measure S)
    (Φ : S → S → WithTop ℝ) (β : ℝ) (Λ : Set S) (N : ℕ)
    (hZ : canonicalPartitionFun σ Φ β Λ N ≠ 0) : canonicalCorrelation σ Φ β Λ N ∅ = 1 := by
  rw [canonicalCorrelation_def]
  change (if 0 ≤ N then (1 / (canonicalPartitionFun σ Φ β Λ N * (N.factorial : ℝ))) *
    ∫ x : Fin N → S, (Set.univ.pi fun _ ↦ Λ).indicator
      (fun x ↦ boltzmannExp β (configEnergy Φ (∅ ∪ Finset.univ.image x))) x
      ∂Measure.pi (fun _ : Fin N ↦ σ) else 0) = 1
  rw [ite_eq_left_iff.mpr fun h ↦ absurd (Nat.zero_le N) h]; simp only [Finset.empty_union]
  have hfac : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  have hZ_eq : canonicalPartitionFun σ Φ β Λ N * (N.factorial : ℝ) =
      ∫ x : Fin N → S, (Set.univ.pi fun _ ↦ Λ).indicator
        (fun x ↦ boltzmannExp β (configEnergy Φ (Finset.univ.image x))) x
        ∂Measure.pi (fun _ : Fin N ↦ σ) := by rw [canonicalPartitionFun_def]; field_simp [hfac]
  rw [← hZ_eq]; exact one_div_mul_cancel (mul_ne_zero hZ hfac)
theorem canonicalCorrelation_of_card_gt {S : Type*} [MeasurableSpace S] [DecidableEq S]
    (σ : Measure S) (Φ : S → S → WithTop ℝ) (β : ℝ) (Λ : Set S) (N : ℕ) {η : Finset S}
    (hgt : N < η.card) : canonicalCorrelation σ Φ β Λ N η = 0 := by
  rw [canonicalCorrelation_def, ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le_of_gt hgt)]

/-- Finite-volume activity ratio `a_N^Λ = Z_Λ(β, N - 1) / Z_Λ(β, N)`. -/
def canonicalActivityRatio {S : Type*} [MeasurableSpace S] [DecidableEq S] (σ : Measure S)
    (Φ : S → S → WithTop ℝ) (β : ℝ) (Λ : Set S) (N : ℕ) : ℝ :=
  canonicalPartitionFun σ Φ β Λ (N - 1) / canonicalPartitionFun σ Φ β Λ N
theorem canonicalActivityRatio_def {S : Type*} [MeasurableSpace S] [DecidableEq S] (σ : Measure S)
    (Φ : S → S → WithTop ℝ) (β : ℝ) (Λ : Set S) (N : ℕ) : canonicalActivityRatio σ Φ β Λ N =
      canonicalPartitionFun σ Φ β Λ (N - 1) / canonicalPartitionFun σ Φ β Λ N := by rfl

private lemma configEnergy_zero_potential {S : Type*} (γ : Finset S) :
    configEnergy (0 : S → S → WithTop ℝ) γ = 0 := by
  rw [configEnergy]; exact Finset.sum_eq_zero fun _ _ ↦ by simp [unorderedPairEnergy]

/-- Ideal-gas partition function `Z_Λ(β, N) = (1 / N!) (σ.real Λ)^N` when `Φ = 0`. -/
theorem canonicalPartitionFun_zero_potential {S : Type*} [MeasurableSpace S] [DecidableEq S]
    (σ : Measure S) [SigmaFinite σ] (β : ℝ) {Λ : Set S} (hΛ : MeasurableSet Λ) (N : ℕ) :
    canonicalPartitionFun σ 0 β Λ N = (1 / (N.factorial : ℝ)) * (σ.real Λ) ^ N := by
  rw [canonicalPartitionFun_def]; congr 1
  have hind : (Set.univ.pi fun _ : Fin N ↦ Λ).indicator
      (fun x : Fin N → S ↦ boltzmannExp β (configEnergy (0 : S → S → WithTop ℝ)
        (Finset.univ.image x))) = (Set.univ.pi fun _ : Fin N ↦ Λ).indicator (fun _ ↦ (1 : ℝ)) := by
    ext x; by_cases hx : x ∈ Set.univ.pi fun _ : Fin N ↦ Λ <;>
      simp [hx, configEnergy_zero_potential]
  rw [hind, integral_indicator_const _ (MeasurableSet.univ_pi fun _ ↦ hΛ), smul_eq_mul, mul_one,
    measureReal_def, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ENNReal.toReal_pow, ← measureReal_def]

/-- Ideal-gas 1-point canonical correlation `ρ_Λ^{(N)}({x₁}) = N / σ.real Λ` when `Φ = 0`. -/
theorem canonicalCorrelation_singleton_zero_potential {S : Type*} [MeasurableSpace S]
    [DecidableEq S] (σ : Measure S) [SigmaFinite σ] (β : ℝ) {Λ : Set S} (hΛ : MeasurableSet Λ)
    (hΛ_pos : 0 < σ.real Λ) {N : ℕ} (hN : 1 ≤ N) (x₁ : S) :
    canonicalCorrelation σ 0 β Λ N {x₁} = (N : ℝ) / σ.real Λ := by
  rw [canonicalCorrelation_def, ite_eq_left_iff.mpr fun h ↦ absurd (by simpa using hN) h,
    Finset.card_singleton, canonicalPartitionFun_zero_potential σ β hΛ N]
  have hind : (Set.univ.pi fun _ : Fin (N - 1) ↦ Λ).indicator
      (fun x : Fin (N - 1) → S ↦ boltzmannExp β (configEnergy (0 : S → S → WithTop ℝ)
        ({x₁} ∪ Finset.univ.image x))) =
      (Set.univ.pi fun _ : Fin (N - 1) ↦ Λ).indicator (fun _ ↦ (1 : ℝ)) := by
    ext x; by_cases hx : x ∈ Set.univ.pi fun _ : Fin (N - 1) ↦ Λ <;>
      simp [hx, configEnergy_zero_potential]
  rw [hind, integral_indicator_const _ (MeasurableSet.univ_pi fun _ ↦ hΛ), smul_eq_mul, mul_one,
    show (Measure.pi fun _ : Fin (N - 1) ↦ σ).real (Set.univ.pi fun _ ↦ Λ) =
        (σ.real Λ) ^ (N - 1) by
      rw [measureReal_def, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ENNReal.toReal_pow, ← measureReal_def]]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hN)
  simp only [Nat.succ_sub_one, Nat.succ_eq_add_one, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_add, Nat.cast_one, pow_succ]
  have hfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hfac, hm1, hΛ_pos.ne']

/-- **Finite-volume Kirkwood–Salsburg recurrence** for the canonical correlation functions on an
atomless `σ`-finite space `(S, σ)` with symmetric stable potential `Φ` at `β ≥ 0`. -/
theorem canonicalCorrelation_kirkwoodSalsburg {S : Type*} [MeasurableSpace S] [MeasurableEq S]
    [DecidableEq S] (σ : Measure S) [SigmaFinite σ] [NullSingletonClass σ]
    {Φ : S → S → WithTop ℝ} {B β : ℝ} (hΦ_symm : IsSymmetricPotential Φ)
    (hΦ_stab : IsStablePotential Φ B) (hβ : 0 ≤ β)
    (hΦ_meas : Measurable fun p : S × S ↦ boltzmannExp β (Φ p.1 p.2))
    {Λ : Set S} (hΛ : MeasurableSet Λ) (hΛ_fin : σ Λ ≠ ∞)
    {N : ℕ} {η : Finset S} {x₁ : S} (hx₁ : x₁ ∈ η) (hηN : η.card ≤ N)
    (hZN : canonicalPartitionFun σ Φ β Λ N ≠ 0)
    (hZN1 : canonicalPartitionFun σ Φ β Λ (N - 1) ≠ 0) : canonicalCorrelation σ Φ β Λ N η =
      boltzmannExp β (crossEnergy Φ {x₁} (η.erase x₁)) * canonicalActivityRatio σ Φ β Λ N *
        ∑' k : ℕ, (1 / (k.factorial : ℝ)) * ∫ y : Fin k → S, (Set.univ.pi fun _ ↦ Λ).indicator
          (fun y ↦ mayerK Φ β x₁ (Finset.univ.image y) *
            canonicalCorrelation σ Φ β Λ (N - 1) ((η.erase x₁) ∪ Finset.univ.image y)) y
          ∂Measure.pi (fun _ : Fin k ↦ σ) := by
  have hη_pos : 1 ≤ η.card := Finset.card_pos.mpr ⟨x₁, hx₁⟩
  have herase_card : (η.erase x₁).card = η.card - 1 := Finset.card_erase_of_mem hx₁
  set M := N - η.card; rw [canonicalCorrelation_def, ite_eq_left_iff.mpr fun h ↦ absurd hηN h]
  let termI : Finset (Fin M) → (Fin M → S) → ℝ := fun I x ↦ (Set.univ.pi fun _ ↦ Λ).indicator
    (fun x ↦ mayerK Φ β x₁ (I.image x) *
      boltzmannExp β (configEnergy Φ ((η.erase x₁) ∪ Finset.univ.image x))) x
  have hae_split : ∀ᵐ x ∂Measure.pi (fun _ : Fin M ↦ σ), (Set.univ.pi fun _ : Fin M ↦ Λ).indicator
      (fun x ↦ boltzmannExp β (configEnergy Φ (η ∪ Finset.univ.image x))) x =
        boltzmannExp β (crossEnergy Φ {x₁} (η.erase x₁)) *
          ∑ I ∈ (Finset.univ : Finset (Fin M)).powerset, termI I x := by
    filter_upwards [ae_injective_pi σ M, ae_disjoint_finset_image_pi σ η M] with x hx_inj hx_disj
    by_cases hx : x ∈ Set.univ.pi fun _ : Fin M ↦ Λ
    · simp only [termI, Set.indicator_of_mem hx]
      rw [configEnergy_insert_union_eq hΦ_symm hx₁ hx_disj, boltzmannExp_add, boltzmannExp_add,
        boltzmannExp_crossEnergy_singleton_eq_sum_mayerK Φ β x₁ (Finset.univ.image x), mul_assoc]
      congr 1; have hpow : (Finset.univ.image x).powerset =
          (Finset.univ : Finset (Fin M)).powerset.image fun I ↦ I.image x := by
        ext ξ; simp only [Finset.mem_powerset, Finset.mem_image]
        refine ⟨fun hξ ↦ ⟨Finset.univ.filter (fun i ↦ x i ∈ ξ), Finset.subset_univ _, ?_⟩,
          fun ⟨I, _, hI⟩ ↦ hI ▸ Finset.image_subset_image (Finset.subset_univ I)⟩
        ext u; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨_, hi, hiu⟩ ↦ hiu ▸ hi, fun hu ↦
          let ⟨i, _, hi⟩ := Finset.mem_image.mp (hξ hu); ⟨i, hi.symm ▸ hu, hi⟩⟩
      have hinj_pow : Set.InjOn (fun I : Finset (Fin M) ↦ I.image x)
          (Finset.univ : Finset (Fin M)).powerset := fun I₁ _ I₂ _ h_eq ↦ by
        ext i; simp only [← hx_inj.mem_finset_image (s := I₁),
          ← hx_inj.mem_finset_image (s := I₂), h_eq]
      rw [hpow, Finset.sum_image hinj_pow, Finset.sum_mul]
    · simp [termI, Set.indicator_of_notMem hx]
  have hInt_I (I : Finset (Fin M)) : Integrable (termI I) (Measure.pi fun _ : Fin M ↦ σ) :=
    integrable_indicator_mayerK_mul_boltzmannExp σ hΦ_symm hΦ_stab hβ hΦ_meas hΛ hΛ_fin
      (η.erase x₁) x₁ I
  have hpow_sum : (∑ I ∈ (Finset.univ : Finset (Fin M)).powerset,
        ∫ x : Fin M → S, termI I x ∂Measure.pi (fun _ : Fin M ↦ σ)) =
      ∑ k ∈ Finset.range (M + 1), ∑ I ∈ (Finset.univ : Finset (Fin M)).powersetCard k,
        ∫ x : Fin M → S, termI I x ∂Measure.pi (fun _ : Fin M ↦ σ) := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range (M + 1)) (g := Finset.card)
      fun I _ ↦ Finset.mem_range.mpr
        (Nat.lt_succ_of_le (I.card_le_univ.trans_eq (Fintype.card_fin M)))]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [← Finset.powersetCard_eq_filter]
  rw [integral_congr_ae hae_split, integral_const_mul,
    integral_finsetSum _ fun I _ ↦ hInt_I I, hpow_sum]
  let kTerm : ℕ → ℝ := fun k ↦ (1 / (k.factorial : ℝ)) *
    ∫ y : Fin k → S, (Set.univ.pi fun _ ↦ Λ).indicator
      (fun y ↦ mayerK Φ β x₁ (Finset.univ.image y) *
        canonicalCorrelation σ Φ β Λ (N - 1) ((η.erase x₁) ∪ Finset.univ.image y)) y
      ∂Measure.pi (fun _ : Fin k ↦ σ)
  have hk_gt (k : ℕ) (hk : k ∉ Finset.range (M + 1)) : kTerm k = 0 := by
    have hk_gt_M : M < k := Nat.lt_of_succ_le (not_lt.mp (Finset.mem_range.not.mp hk))
    simp only [kTerm]; have hae0 : ∀ᵐ y ∂Measure.pi (fun _ : Fin k ↦ σ),
        (Set.univ.pi fun _ : Fin k ↦ Λ).indicator (fun y ↦ mayerK Φ β x₁ (Finset.univ.image y) *
            canonicalCorrelation σ Φ β Λ (N - 1) ((η.erase x₁) ∪ Finset.univ.image y)) y = 0 := by
      filter_upwards [ae_injective_pi σ k, ae_disjoint_finset_image_pi σ (η.erase x₁) k]
        with y hy_inj hy_disj
      have hcard : N - 1 < ((η.erase x₁) ∪ Finset.univ.image y).card := by
        rw [Finset.card_union_of_disjoint hy_disj, herase_card,
          Finset.card_image_of_injective _ hy_inj, Finset.card_univ, Fintype.card_fin]; omega
      by_cases hy : y ∈ Set.univ.pi fun _ : Fin k ↦ Λ <;>
        simp [hy, canonicalCorrelation_of_card_gt σ Φ β Λ (N - 1) hcard]
    rw [integral_congr_ae hae0, integral_zero, mul_zero]
  rw [tsum_eq_sum hk_gt]
  have hk_le : ∀ k ∈ Finset.range (M + 1), (∑ I ∈ (Finset.univ : Finset (Fin M)).powersetCard k,
        ∫ x : Fin M → S, termI I x ∂Measure.pi (fun _ : Fin M ↦ σ)) =
        canonicalPartitionFun σ Φ β Λ (N - 1) * (M.factorial : ℝ) * kTerm k := fun k hk ↦ by
    have hkM : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    let F : Finset S → Finset S → ℝ := fun ξ ζ ↦
      mayerK Φ β x₁ ξ * boltzmannExp β (configEnergy Φ ((η.erase x₁) ∪ (ξ ∪ ζ)))
    have hsplit : ∀ I ∈ (Finset.univ : Finset (Fin M)).powersetCard k,
        ∫ x : Fin M → S, termI I x ∂Measure.pi (fun _ : Fin M ↦ σ) =
          ∫ y : Fin k → S, (Set.univ.pi fun _ ↦ Λ).indicator
            (fun y ↦ ∫ z : Fin (M - k) → S, (Set.univ.pi fun _ ↦ Λ).indicator
              (fun z ↦ F (Finset.univ.image y) (Finset.univ.image z)) z
              ∂Measure.pi (fun _ : Fin (M - k) ↦ σ)) y
            ∂Measure.pi (fun _ : Fin k ↦ σ) := fun I hI ↦ by
      have hterm_eq : termI I = fun x : Fin M → S ↦
          (Set.univ.pi fun _ ↦ Λ).indicator (fun x ↦ F (I.image x) (Iᶜ.image x)) x := by
        ext x; simp [termI, F, ← Finset.image_union]
      rw [hterm_eq]
      exact integral_pi_split_subset σ I (Finset.mem_powersetCard.mp hI).2 F (hterm_eq ▸ hInt_I I)
    rw [Finset.sum_congr rfl hsplit, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hinner : ∀ᵐ y ∂Measure.pi (fun _ : Fin k ↦ σ), (Set.univ.pi fun _ : Fin k ↦ Λ).indicator
          (fun y ↦ ∫ z : Fin (M - k) → S, (Set.univ.pi fun _ : Fin (M - k) ↦ Λ).indicator
            (fun z ↦ F (Finset.univ.image y) (Finset.univ.image z)) z
            ∂Measure.pi (fun _ : Fin (M - k) ↦ σ)) y =
        (canonicalPartitionFun σ Φ β Λ (N - 1) * ((M - k).factorial : ℝ)) *
          (Set.univ.pi fun _ : Fin k ↦ Λ).indicator (fun y ↦ mayerK Φ β x₁ (Finset.univ.image y) *
              canonicalCorrelation σ Φ β Λ (N - 1) ((η.erase x₁) ∪ Finset.univ.image y)) y := by
      filter_upwards [ae_injective_pi σ k, ae_disjoint_finset_image_pi σ (η.erase x₁) k]
        with y hy_inj hy_disj; by_cases hy : y ∈ Set.univ.pi fun _ : Fin k ↦ Λ
      · simp only [Set.indicator_of_mem hy]
        have hcard_eq : ((η.erase x₁) ∪ Finset.univ.image y).card = η.card - 1 + k := by
          rw [Finset.card_union_of_disjoint hy_disj, herase_card,
            Finset.card_image_of_injective _ hy_inj, Finset.card_univ, Fintype.card_fin]
        have hcard_le : ((η.erase x₁) ∪ Finset.univ.image y).card ≤ N - 1 := by omega
        have hsub_eq : N - 1 - ((η.erase x₁) ∪ Finset.univ.image y).card = M - k := by omega
        let θ := (η.erase x₁) ∪ Finset.univ.image y
        have hcorr : canonicalCorrelation σ Φ β Λ (N - 1) θ =
            (1 / (canonicalPartitionFun σ Φ β Λ (N - 1) * ((M - k).factorial : ℝ))) *
              ∫ z : Fin (M - k) → S, (Set.univ.pi fun _ ↦ Λ).indicator
                (fun z ↦ boltzmannExp β (configEnergy Φ (θ ∪ Finset.univ.image z))) z
                ∂Measure.pi (fun _ : Fin (M - k) ↦ σ) := by
          rw [canonicalCorrelation_def, ite_eq_left_iff.mpr fun h ↦ absurd hcard_le h]
          revert hsub_eq; generalize N - 1 - θ.card = L; rintro rfl; rfl
        have hpull : ∫ z : Fin (M - k) → S, (Set.univ.pi fun _ ↦ Λ).indicator
            (fun z ↦ F (Finset.univ.image y) (Finset.univ.image z)) z
            ∂Measure.pi (fun _ : Fin (M - k) ↦ σ) = mayerK Φ β x₁ (Finset.univ.image y) *
              ∫ z : Fin (M - k) → S, (Set.univ.pi fun _ ↦ Λ).indicator
                (fun z ↦ boltzmannExp β (configEnergy Φ (θ ∪ Finset.univ.image z))) z
                ∂Measure.pi (fun _ : Fin (M - k) ↦ σ) := by
          rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
          by_cases hz : z ∈ Set.univ.pi fun _ : Fin (M - k) ↦ Λ
          · simp [F, θ, Set.indicator_of_mem hz, Finset.union_assoc]
          · simp [Set.indicator_of_notMem hz]
        have hZprod_ne : canonicalPartitionFun σ Φ β Λ (N - 1) * ((M - k).factorial : ℝ) ≠ 0 :=
          mul_ne_zero hZN1 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
        rw [hpull, hcorr]; field_simp [hZprod_ne]
      · simp [Set.indicator_of_notMem hy]
    rw [integral_congr_ae hinner, integral_const_mul]; simp only [kTerm]
    have hreal : (M.choose k : ℝ) * (k.factorial : ℝ) * ((M - k).factorial : ℝ) =
        (M.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkM
    have hkfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    rw [← hreal]; field_simp [hkfac]
  rw [Finset.sum_congr rfl hk_le, ← Finset.mul_sum, canonicalActivityRatio_def]
  have hMfac : (M.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero M)
  field_simp [hZN, hMfac]; dsimp only [M]; ring

/-! ### 7. Thermodynamic-limit nonlinear Kirkwood–Salsburg system -/

/-- Thermodynamic-limit normalization functional `Q(ρ, x) = ∫_{Γ₀} K(x; ξ) ρ(ξ) dλ_σ(ξ)`. -/
def canonicalNormQ {S : Type*} [MeasurableSpace S] [DecidableEq S] (σ : Measure S)
    (Φ : S → S → WithTop ℝ) (β : ℝ) (x : S) (ρ : Finset S → ℝ) : ℝ :=
  ∑' k : ℕ, (1 / (k.factorial : ℝ)) * ∫ y : Fin k → S,
    mayerK Φ β x (Finset.univ.image y) * ρ (Finset.univ.image y) ∂Measure.pi (fun _ : Fin k ↦ σ)
theorem canonicalNormQ_def {S : Type*} [MeasurableSpace S] [DecidableEq S] (σ : Measure S)
    (Φ : S → S → WithTop ℝ) (β : ℝ) (x : S) (ρ : Finset S → ℝ) :
    canonicalNormQ σ Φ β x ρ = ∑' k : ℕ, (1 / (k.factorial : ℝ)) * ∫ y : Fin k → S,
      mayerK Φ β x (Finset.univ.image y) * ρ (Finset.univ.image y)
        ∂Measure.pi (fun _ : Fin k ↦ σ) := by rfl

/-- Thermodynamic-limit nonlinear canonical Kirkwood–Salsburg system at density `ϱ` and inverse
temperature `β`: `ρ(∅) = 1`, `Q(ρ, x) = Q(ρ, x₀) ≠ 0` is independent of `x`, and `ρ(η)` satisfies
the nonlinear Mayer–Kirkwood–Salsburg equation for every `x₁ ∈ η`. -/
def SatisfiesCanonicalKS {S : Type*} [MeasurableSpace S] [DecidableEq S] (σ : Measure S)
    (Φ : S → S → WithTop ℝ) (β ϱ : ℝ) (x₀ : S) (ρ : Finset S → ℝ) : Prop :=
  ρ ∅ = 1 ∧ canonicalNormQ σ Φ β x₀ ρ ≠ 0 ∧
  (∀ x : S, canonicalNormQ σ Φ β x ρ = canonicalNormQ σ Φ β x₀ ρ) ∧
  ∀ (η : Finset S), ∀ x₁ ∈ η, ρ η = ϱ * (1 / canonicalNormQ σ Φ β x₀ ρ) *
    boltzmannExp β (crossEnergy Φ {x₁} (η.erase x₁)) * ∑' k : ℕ, (1 / (k.factorial : ℝ)) *
      ∫ y : Fin k → S, mayerK Φ β x₁ (Finset.univ.image y) *
        ρ ((η.erase x₁) ∪ Finset.univ.image y) ∂Measure.pi (fun _ : Fin k ↦ σ)
theorem satisfiesCanonicalKS_def {S : Type*} [MeasurableSpace S] [DecidableEq S] (σ : Measure S)
    (Φ : S → S → WithTop ℝ) (β ϱ : ℝ) (x₀ : S) (ρ : Finset S → ℝ) :
    SatisfiesCanonicalKS σ Φ β ϱ x₀ ρ = (ρ ∅ = 1 ∧ canonicalNormQ σ Φ β x₀ ρ ≠ 0 ∧
      (∀ x : S, canonicalNormQ σ Φ β x ρ = canonicalNormQ σ Φ β x₀ ρ) ∧
      ∀ (η : Finset S), ∀ x₁ ∈ η, ρ η = ϱ * (1 / canonicalNormQ σ Φ β x₀ ρ) *
        boltzmannExp β (crossEnergy Φ {x₁} (η.erase x₁)) * ∑' k : ℕ, (1 / (k.factorial : ℝ)) *
          ∫ y : Fin k → S, mayerK Φ β x₁ (Finset.univ.image y) *
            ρ ((η.erase x₁) ∪ Finset.univ.image y) ∂Measure.pi (fun _ : Fin k ↦ σ)) := by rfl
@[simp] theorem satisfiesCanonicalKS_iff {S : Type*} [MeasurableSpace S] [DecidableEq S]
    {σ : Measure S} {Φ : S → S → WithTop ℝ} {β ϱ : ℝ} {x₀ : S} {ρ : Finset S → ℝ} :
    SatisfiesCanonicalKS σ Φ β ϱ x₀ ρ ↔ ρ ∅ = 1 ∧ canonicalNormQ σ Φ β x₀ ρ ≠ 0 ∧
      (∀ x : S, canonicalNormQ σ Φ β x ρ = canonicalNormQ σ Φ β x₀ ρ) ∧
      ∀ (η : Finset S), ∀ x₁ ∈ η, ρ η = ϱ * (1 / canonicalNormQ σ Φ β x₀ ρ) *
        boltzmannExp β (crossEnergy Φ {x₁} (η.erase x₁)) * ∑' k : ℕ, (1 / (k.factorial : ℝ)) *
          ∫ y : Fin k → S, mayerK Φ β x₁ (Finset.univ.image y) *
            ρ ((η.erase x₁) ∪ Finset.univ.image y) ∂Measure.pi (fun _ : Fin k ↦ σ) := by rfl

/-- Ideal-gas solution `ρ(η) = ϱ ^ |η|` of the nonlinear canonical Kirkwood–Salsburg system. -/
theorem satisfiesCanonicalKS_zero_potential {S : Type*} [MeasurableSpace S] [DecidableEq S]
    (σ : Measure S) (β ϱ : ℝ) (x₀ : S) :
    SatisfiesCanonicalKS σ 0 β ϱ x₀ (fun η ↦ ϱ ^ η.card) := by
  have hmayer_zero (x : S) {k : ℕ} (hk : k ≠ 0) (y : Fin k → S) :
      mayerK (0 : S → S → WithTop ℝ) β x (Finset.univ.image y) = 0 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk; rw [mayerK_def]
    exact Finset.prod_eq_zero (Finset.mem_image_of_mem y (Finset.mem_univ 0)) (by simp)
  have hnorm (x : S) : canonicalNormQ σ 0 β x (fun η ↦ ϱ ^ η.card) = 1 := by
    rw [canonicalNormQ_def, tsum_eq_single 0]
    · rw [integral_fin_zero_pi]; simp
    · intro k hk; simp [hmayer_zero x hk]
  refine ⟨by simp, by rw [hnorm]; exact one_ne_zero, fun x ↦ by rw [hnorm, hnorm],
    fun η x₁ hx₁ ↦ ?_⟩
  rw [hnorm, one_div_one, mul_one,
    show crossEnergy (0 : S → S → WithTop ℝ) {x₁} (η.erase x₁) = 0 by simp [crossEnergy_def],
    boltzmannExp_zero, mul_one, tsum_eq_single 0]
  · rw [integral_fin_zero_pi]
    simp only [Nat.factorial_zero, Nat.cast_one, div_one, one_mul, Finset.univ_eq_empty,
      Finset.image_empty, mayerK_empty, Finset.union_empty, Finset.card_erase_of_mem hx₁]
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.mpr ⟨x₁, hx₁⟩).ne'
    rw [hm, Nat.succ_sub_one, pow_succ']
  · intro k hk; simp [hmayer_zero x₁ hk]

/-! ### 8. Genuine Euclidean hard-core fluid witnesses -/

/-- Hard-core radial pair potential of diameter `r₀` on `EuclideanSpace ℝ (Fin d)`. -/
def hardCorePotential (d : ℕ) (r₀ : ℝ) :
    EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → WithTop ℝ :=
  radialPotential fun r ↦ if r ≤ r₀ then ⊤ else 0
theorem hardCorePotential_def (d : ℕ) (r₀ : ℝ) :
    hardCorePotential d r₀ = radialPotential fun r ↦ if r ≤ r₀ then ⊤ else 0 := by rfl
theorem isSymmetricPotential_hardCorePotential (d : ℕ) (r₀ : ℝ) :
    IsSymmetricPotential (hardCorePotential d r₀) := isSymmetricPotential_radialPotential _
theorem isStablePotential_hardCorePotential (d : ℕ) (r₀ : ℝ) :
    IsStablePotential (hardCorePotential d r₀) 0 := by
  refine ⟨le_rfl, fun γ ↦ ?_⟩; simp only [neg_zero, zero_mul, WithTop.coe_zero, configEnergy_def]
  refine Finset.sum_nonneg fun p _ ↦ ?_; split_ifs with hp
  · simp only [hardCorePotential_def, radialPotential_apply]; split_ifs <;> simp
  · exact le_rfl

theorem measurable_boltzmannExp_hardCorePotential (d : ℕ) (r₀ β : ℝ) :
    Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      boltzmannExp β (hardCorePotential d r₀ p.1 p.2) := by
  let U : Set (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) := {p | r₀ < dist p.1 p.2}
  have heq : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      boltzmannExp β (hardCorePotential d r₀ p.1 p.2)) = U.indicator fun _ ↦ (1 : ℝ) := by
    ext p; simp only [hardCorePotential_def, radialPotential_apply]; split_ifs with h
    · simp [Set.indicator_of_notMem (show p ∉ U from not_lt.mpr h)]
    · simp [Set.indicator_of_mem (show p ∈ U from not_le.mp h)]
  rw [heq]
  exact measurable_const.indicator (isOpen_lt continuous_const continuous_dist).measurableSet

theorem isRegularPotential_hardCorePotential (d : ℕ) (r₀ β : ℝ) :
    IsRegularPotential (volume : Measure (EuclideanSpace ℝ (Fin d))) (hardCorePotential d r₀) β
      (volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r₀)) := by
  refine ⟨measureReal_nonneg, fun x ↦ ?_⟩
  have hball_fin : volume (Metric.closedBall x r₀) < ∞ :=
    (ProperSpace.isCompact_closedBall x r₀).measure_lt_top
  have heq : (fun y : EuclideanSpace ℝ (Fin d) ↦
      boltzmannExp β (hardCorePotential d r₀ x y) - 1) =
      (Metric.closedBall x r₀).indicator fun _ ↦ (-1 : ℝ) := by
    ext y; simp only [hardCorePotential_def, radialPotential_apply, dist_comm x y]; split_ifs with h
    · simp [Set.indicator_of_mem (Metric.mem_closedBall.mpr h)]
    · simp [Set.indicator_of_notMem (mt Metric.mem_closedBall.mp h)]
  have habs : (fun y : EuclideanSpace ℝ (Fin d) ↦
      |boltzmannExp β (hardCorePotential d r₀ x y) - 1|) =
      (Metric.closedBall x r₀).indicator fun _ ↦ (1 : ℝ) := by
    ext y; rw [congrFun heq y]; by_cases hy : y ∈ Metric.closedBall x r₀ <;> simp [hy]
  refine ⟨heq ▸ (integrable_indicator_iff measurableSet_closedBall).mpr
    (integrableOn_const hball_fin.ne), ?_⟩
  rw [habs, integral_indicator_const _ measurableSet_closedBall, smul_eq_mul, mul_one,
    show Metric.closedBall x r₀ = x +ᵥ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r₀ by
      ext y; rw [Metric.mem_closedBall, Set.mem_vadd_set]
      exact ⟨fun h ↦ ⟨y - x, by simpa [dist_eq_norm] using h, by simp⟩, fun ⟨z, hz, hzy⟩ ↦ by
        rw [← hzy, vadd_eq_add]; simpa [dist_eq_norm] using Metric.mem_closedBall.mp hz⟩,
    measureReal_def, measure_vadd, ← measureReal_def]

/-- Concrete non-vacuity witness in `ℝ¹`: on `Λ = closedCube 1 4 = [-4, 4]`, the hard-core
potential of unit diameter satisfies Condition (A) and has `Z_Λ(β, N) > 0` for all `N ≤ 3`. -/
theorem canonicalPartitionFun_hardCore_pos_fin3 {β : ℝ} (hβ : 0 ≤ β) {N : ℕ} (hN : N ≤ 3) :
    0 < canonicalPartitionFun (volume : Measure (EuclideanSpace ℝ (Fin 1)))
          (hardCorePotential 1 1) β (closedCube 1 4) N := by
  have : Nontrivial (EuclideanSpace ℝ (Fin 1)) := ⟨⟨0, toLp 2 fun _ ↦ 1, fun h ↦ by
    simpa using congrArg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) h⟩⟩
  rw [canonicalPartitionFun_def]; refine mul_pos (by positivity) ?_
  let Sbox : Set (Fin N → EuclideanSpace ℝ (Fin 1)) :=
    Set.univ.pi fun i ↦ latticeCube 1 fun _ ↦ -3 + 3 * (i : ℤ)
  have hSm : MeasurableSet Sbox := MeasurableSet.univ_pi fun _ ↦ measurableSet_latticeCube 1 _
  have hSv : (Measure.pi fun _ : Fin N ↦ (volume : Measure (EuclideanSpace ℝ (Fin 1)))) Sbox = 1 :=
    by rw [Measure.pi_pi]; simp [volume_latticeCube]
  have hSs : Sbox ⊆ Set.univ.pi fun _ : Fin N ↦ closedCube 1 4 := fun x hx i _ ↦ by
    rw [mem_closedCube]; intro k; have hxi := (mem_latticeCube.mp (hx i trivial)) k
    have : (i : ℕ) < 3 := lt_of_lt_of_le i.isLt hN
    have hlo : (-4 : ℝ) ≤ ((-3 + 3 * (i : ℤ) : ℤ) : ℝ) := by exact_mod_cast (by omega)
    have hhi : ((-3 + 3 * (i : ℤ) : ℤ) : ℝ) + 1 ≤ (4 : ℝ) := by exact_mod_cast (by omega)
    exact ⟨hlo.trans hxi.1, hxi.2.le.trans hhi⟩
  have hInt : Integrable (fun x : Fin N → EuclideanSpace ℝ (Fin 1) ↦
      (Set.univ.pi fun _ ↦ closedCube 1 4).indicator (fun x ↦ boltzmannExp β
        (configEnergy (hardCorePotential 1 1) (univ.image x))) x) (Measure.pi fun _ ↦ volume) := by
    simpa only [Finset.image_empty, mayerK_empty, one_mul, Finset.empty_union] using
      integrable_indicator_mayerK_mul_boltzmannExp (volume : Measure (EuclideanSpace ℝ (Fin 1)))
        (isSymmetricPotential_hardCorePotential 1 1) (isStablePotential_hardCorePotential 1 1) hβ
        (measurable_boltzmannExp_hardCorePotential 1 1 β) (measurableSet_closedCube 1 4)
        (by rw [volume_closedCube]; exact ENNReal.ofReal_ne_top) ∅ 0 (∅ : Finset (Fin N))
  have hInt_S : Integrable (Sbox.indicator fun _ ↦ (1 : ℝ)) (Measure.pi fun _ : Fin N ↦ volume) :=
    (integrable_indicator_iff hSm).mpr (integrableOn_const (by rw [hSv]; exact ENNReal.one_ne_top))
  have hle (x : Fin N → EuclideanSpace ℝ (Fin 1)) : Sbox.indicator (fun _ ↦ (1 : ℝ)) x ≤
      (Set.univ.pi fun _ ↦ closedCube 1 4).indicator
        (fun x ↦ boltzmannExp β (configEnergy (hardCorePotential 1 1) (univ.image x))) x := by
    by_cases hx : x ∈ Sbox
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hSs hx)]
      have hdist (i j : Fin N) (hij : i ≠ j) : (2 : ℝ) ≤ dist (x i) (x j) := by
        have hxi := (mem_latticeCube.mp (hx i trivial)) 0
        have hxj := (mem_latticeCube.mp (hx j trivial)) 0
        have hcoord : |x i 0 - x j 0| ≤ dist (x i) (x j) := by
          simpa [dist_eq_norm, Real.norm_eq_abs] using PiLp.norm_apply_le (x i - x j) 0
        rcases le_or_gt (i : ℕ) (j : ℕ) with hle_ij | hgt_ij
        · have : (i : ℕ) < (j : ℕ) := lt_of_le_of_ne hle_ij (Fin.val_ne_of_ne hij)
          have : ((-3 + 3 * (i : ℤ) : ℤ) : ℝ) + 3 ≤ ((-3 + 3 * (j : ℤ) : ℤ) : ℝ) := by
            exact_mod_cast (by omega)
          rw [abs_sub_comm] at hcoord
          exact ((show (2 : ℝ) ≤ x j 0 - x i 0 by linarith).trans (le_abs_self _)).trans hcoord
        · have : ((-3 + 3 * (j : ℤ) : ℤ) : ℝ) + 3 ≤ ((-3 + 3 * (i : ℤ) : ℤ) : ℝ) := by
            exact_mod_cast (by omega)
          exact ((show (2 : ℝ) ≤ x i 0 - x j 0 by linarith).trans (le_abs_self _)).trans hcoord
      have hinj : Function.Injective x := fun i j hij_eq ↦ by
        by_contra hij_ne; have hd := hdist i j hij_ne; rw [hij_eq, dist_self] at hd; linarith
      have henergy0 : configEnergy (hardCorePotential 1 1) (univ.image x) = 0 := by
        rw [configEnergy_image_fin_of_injective (isSymmetricPotential_hardCorePotential 1 1) hinj]
        refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j hj ↦ ?_
        have hd : ¬dist (x i) (x j) ≤ 1 := by
          linarith [hdist i j (ne_of_lt (Finset.mem_filter.mp hj).2)]
        simp [hardCorePotential_def, hd]
      rw [henergy0, boltzmannExp_zero]
    · rw [indicator_of_notMem hx]; exact indicator_nonneg (fun _ _ ↦ boltzmannExp_nonneg _ _) x
  have hint_le := integral_mono hInt_S hInt hle
  rw [integral_indicator_const _ hSm, smul_eq_mul, mul_one, measureReal_def, hSv,
    ENNReal.toReal_one] at hint_le; exact lt_of_lt_of_le zero_lt_one hint_le

end Papers.arxiv_2205_07095
