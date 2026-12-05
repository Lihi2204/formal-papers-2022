module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhruv Bhasin, Sayar Karmakar, Moumanti
   Podder, Souvik Roy, "Ergodicity of a generalized probabilistic cellular automaton with
   parity-based neighbourhoods", arXiv:2212.01753, https://arxiv.org/abs/2212.01753. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_01753.Basic
public import Papers.arxiv_2212_01753.GameErgodicity
public import Papers.arxiv_2212_01753.OrderCoupling
public import Papers.arxiv_2212_01753.PercolationGame

/-!
# General `d`-Dimensional GPCA and Infinite-Horizon Game Recursion

General `d`-dimensional generalized probabilistic cellular automaton (GPCA) on `A^(ℤ^d)` with
vertex-dependent neighbourhoods of arity `m` and local stochastic matrix `φ`, specialization to the
one-dimensional parity-based GPCAs `E_{p,q}` and `Ê_{p,q}`, and the infinite-horizon `W`/`L`/`D`
game outcome configuration on horizontal lines `H_k` together with its exact `Ê_{p,q}` law.

## Main declarations

- `Papers.arxiv_2212_01753.IsStochasticRule`, `Papers.arxiv_2212_01753.genGpcaKernel`,
  `Papers.arxiv_2212_01753.genGpcaKernel_singleton`: general `d`-dimensional GPCA transition
  kernel and single-site conditional update law.
- `Papers.arxiv_2212_01753.parityNbrOffset`,
  `Papers.arxiv_2212_01753.map_genGpcaKernel_gpcaRule`,
  `Papers.arxiv_2212_01753.map_genGpcaKernel_envRule`: specialization of the general `d = 1`
  GPCA with parity-based offsets `{0, 1}` and `{1, 2}` to `gpcaKernel` and `envKernel`.
- `Papers.arxiv_2212_01753.gameOutcome`,
  `Papers.arxiv_2212_01753.gameOutcome_eq_localUpdate`,
  `Papers.arxiv_2212_01753.map_gameOutcome_boardMeasure`,
  `Papers.arxiv_2212_01753.map_gameOutcome_row_step`: infinite-horizon `{0, ?, 1}` outcome map
  identifying `W ↦ 0`, `L ↦ 1`, `D ↦ ?`, its deterministic horizontal-line recursion
  `H_{k+1} ↦ H_k`, and its distributional law under `boardMeasure`.

## Source correspondence

- `mainTCS.tex` (`arXiv:2212.01753`, Section 2.2 and Section 2.4):
  - `\ref{general_update_rule_eq}`: `IsStochasticRule`, `genGpcaKernel`,
    `genGpcaKernel_singleton`, `map_genGpcaKernel_gpcaRule`, `map_genGpcaKernel_envRule`.
  - Section 2.4 horizontal-line recursion `H_{k+1} ↦ H_k` for `W`, `L`, `D`:
    `not_hasWinningStrategyP1_and_P2`, `gameOutcome`, `gameOutcome_eq_localUpdate`,
    `map_gameOutcome_boardMeasure`, `map_gameOutcome_row_step`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2212_01753

/-! ### General `d`-Dimensional GPCA -/

section GeneralGPCA

/-- Stochastic-matrix condition on an `m`-ary local update rule `φ : (Fin m → A) → A → ℝ`:
nonnegativity and unit row sums across a finite alphabet `A`. -/
def IsStochasticRule {A : Type*} [Fintype A] {m : ℕ} (φ : (Fin m → A) → A → ℝ) : Prop :=
  (∀ (a : Fin m → A) (b : A), 0 ≤ φ a b) ∧ ∀ a : Fin m → A, ∑ b : A, φ a b = 1

theorem isStochasticRule_def {A : Type*} [Fintype A] {m : ℕ} (φ : (Fin m → A) → A → ℝ) :
    IsStochasticRule φ =
      ((∀ (a : Fin m → A) (b : A), 0 ≤ φ a b) ∧ ∀ a : Fin m → A, ∑ b : A, φ a b = 1) := by rfl

@[simp]
theorem isStochasticRule_iff {A : Type*} [Fintype A] {m : ℕ} {φ : (Fin m → A) → A → ℝ} :
    IsStochasticRule φ ↔
      (∀ (a : Fin m → A) (b : A), 0 ≤ φ a b) ∧ ∀ a : Fin m → A, ∑ b : A, φ a b = 1 := by rfl

/-- Single-site probability mass function induced by a stochastic local rule `φ`. -/
noncomputable def genGpcaSitePMF {A : Type*} [Fintype A] {m : ℕ}
    (φ : (Fin m → A) → A → ℝ) (hφ : IsStochasticRule φ) (a : Fin m → A) : PMF A :=
  ⟨fun b ↦ ENNReal.ofReal (φ a b), by
    have hsum : ∑ b : A, ENNReal.ofReal (φ a b) = 1 := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun b _ ↦ hφ.1 a b), hφ.2 a, ENNReal.ofReal_one]
    exact hsum ▸ hasSum_fintype _⟩

@[simp]
theorem genGpcaSitePMF_apply {A : Type*} [Fintype A] {m : ℕ}
    (φ : (Fin m → A) → A → ℝ) (hφ : IsStochasticRule φ) (a : Fin m → A) (b : A) :
    genGpcaSitePMF φ hφ a b = ENNReal.ofReal (φ a b) := by rfl

/-- One-step product distribution on `(Fin d → ℤ) → A` for a `d`-dimensional GPCA with
vertex-dependent neighbourhood offsets `nbrOffset` and local stochastic rule `φ`. -/
noncomputable def genGpcaStepMeasure {A : Type*} [Fintype A] [MeasurableSpace A] {d m : ℕ}
    (nbrOffset : (Fin d → ℤ) → Fin m → (Fin d → ℤ))
    (φ : (Fin m → A) → A → ℝ) (hφ : IsStochasticRule φ)
    (η : (Fin d → ℤ) → A) : Measure ((Fin d → ℤ) → A) :=
  Measure.infinitePi fun x ↦
    (genGpcaSitePMF φ hφ (fun i ↦ η (x + nbrOffset x i))).toMeasure

theorem genGpcaStepMeasure_def {A : Type*} [Fintype A] [MeasurableSpace A] {d m : ℕ}
    (nbrOffset : (Fin d → ℤ) → Fin m → (Fin d → ℤ))
    (φ : (Fin m → A) → A → ℝ) (hφ : IsStochasticRule φ)
    (η : (Fin d → ℤ) → A) :
    genGpcaStepMeasure nbrOffset φ hφ η =
      Measure.infinitePi fun x ↦
        (genGpcaSitePMF φ hφ (fun i ↦ η (x + nbrOffset x i))).toMeasure := by rfl

instance {A : Type*} [Fintype A] [MeasurableSpace A] {d m : ℕ}
    (nbrOffset : (Fin d → ℤ) → Fin m → (Fin d → ℤ))
    (φ : (Fin m → A) → A → ℝ) (hφ : IsStochasticRule φ) (η : (Fin d → ℤ) → A) :
    IsProbabilityMeasure (genGpcaStepMeasure nbrOffset φ hφ η) := by
  rw [genGpcaStepMeasure_def]
  infer_instance

private lemma measurable_genGpcaStepMeasure {A : Type*} [Fintype A]
    [MeasurableSpace A] [DiscreteMeasurableSpace A] {d m : ℕ}
    (nbrOffset : (Fin d → ℤ) → Fin m → (Fin d → ℤ))
    (φ : (Fin m → A) → A → ℝ) (hφ : IsStochasticRule φ) :
    Measurable (genGpcaStepMeasure nbrOffset φ hφ) := by
  classical
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    generateFrom_measurableCylinders.symm isSetSemiring_measurableCylinders.isPiSystem
    (fun s hs ↦ ?_)
  obtain ⟨I, S, hS, rfl⟩ := (mem_measurableCylinders s).1 hs
  have hS_eq : S = ⋃ x ∈ Finset.univ.filter (· ∈ S), ({x} : Set (Π v : I, A)) := by
    ext x; simp
  have hpi : ∀ η : (Fin d → ℤ) → A,
      genGpcaStepMeasure nbrOffset φ hφ η (cylinder I S) =
        ∑ x ∈ Finset.univ.filter (· ∈ S),
          ∏ v : I, (genGpcaSitePMF φ hφ (fun i ↦ η (v.1 + nbrOffset v.1 i))).toMeasure
            {x v} := by
    intro η
    rw [genGpcaStepMeasure_def, Measure.infinitePi_cylinder _ hS]
    conv_lhs => rw [hS_eq]
    rw [measure_biUnion_finset (fun _ _ _ _ hne ↦ disjoint_singleton.2 hne)
      (fun x _ ↦ measurableSet_singleton x)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp
  simp_rw [hpi]
  refine Finset.measurable_sum _ fun x _ ↦ Finset.measurable_prod _ fun v _ ↦ ?_
  have htuple : Measurable fun η : (Fin d → ℤ) → A ↦ fun i : Fin m ↦ η (v.1 + nbrOffset v.1 i) :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (v.1 + nbrOffset v.1 i)
  intro u _
  exact htuple (MeasurableSet.of_discrete
    (s := {a : Fin m → A | (genGpcaSitePMF φ hφ a).toMeasure {x v} ∈ u}))

/-- Markov transition kernel of a general `d`-dimensional GPCA on `(Fin d → ℤ) → A`. -/
noncomputable def genGpcaKernel {A : Type*} [Fintype A]
    [MeasurableSpace A] [DiscreteMeasurableSpace A] {d m : ℕ}
    (nbrOffset : (Fin d → ℤ) → Fin m → (Fin d → ℤ))
    (φ : (Fin m → A) → A → ℝ) (hφ : IsStochasticRule φ) :
    Kernel ((Fin d → ℤ) → A) ((Fin d → ℤ) → A) where
  toFun := genGpcaStepMeasure nbrOffset φ hφ
  measurable' := measurable_genGpcaStepMeasure nbrOffset φ hφ

@[simp]
theorem genGpcaKernel_apply {A : Type*} [Fintype A]
    [MeasurableSpace A] [DiscreteMeasurableSpace A] {d m : ℕ}
    (nbrOffset : (Fin d → ℤ) → Fin m → (Fin d → ℤ))
    (φ : (Fin m → A) → A → ℝ) (hφ : IsStochasticRule φ) (η : (Fin d → ℤ) → A) :
    genGpcaKernel nbrOffset φ hφ η = genGpcaStepMeasure nbrOffset φ hφ η := by rfl

instance {A : Type*} [Fintype A] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    {d m : ℕ} (nbrOffset : (Fin d → ℤ) → Fin m → (Fin d → ℤ))
    (φ : (Fin m → A) → A → ℝ) (hφ : IsStochasticRule φ) :
    IsMarkovKernel (genGpcaKernel nbrOffset φ hφ) :=
  ⟨fun η ↦ inferInstanceAs (IsProbabilityMeasure (genGpcaStepMeasure nbrOffset φ hφ η))⟩

/-- Single-site conditional update law of a `d`-dimensional GPCA: given configuration `η`, site `x`
updates to `b` with probability `φ (fun i ↦ η (x + nbrOffset x i)) b`. -/
theorem genGpcaKernel_singleton {A : Type*} [Fintype A]
    [MeasurableSpace A] [DiscreteMeasurableSpace A] {d m : ℕ}
    (nbrOffset : (Fin d → ℤ) → Fin m → (Fin d → ℤ))
    (φ : (Fin m → A) → A → ℝ) (hφ : IsStochasticRule φ)
    (η : (Fin d → ℤ) → A) (x : Fin d → ℤ) (b : A) :
    genGpcaKernel nbrOffset φ hφ η {ζ | ζ x = b} =
      ENNReal.ofReal (φ (fun i ↦ η (x + nbrOffset x i)) b) := by
  have hset : {ζ : (Fin d → ℤ) → A | ζ x = b} =
      (({x} : Finset (Fin d → ℤ)) : Set (Fin d → ℤ)).pi (fun _ ↦ {b}) := by
    ext ζ; simp
  rw [hset, genGpcaKernel_apply, genGpcaStepMeasure_def,
    Measure.infinitePi_pi _ (fun _ _ ↦ MeasurableSet.of_discrete), Finset.prod_singleton,
    PMF.toMeasure_apply_singleton _ _ MeasurableSet.of_discrete, genGpcaSitePMF_apply]

/-- Measurable equivalence between `1`-dimensional lattice configurations `(Fin 1 → ℤ) → A` and
`ℤ → A`. -/
def config1MeasurableEquiv (A : Type*) [MeasurableSpace A] : ((Fin 1 → ℤ) → A) ≃ᵐ (ℤ → A) where
  toFun η x := η (fun _ ↦ x)
  invFun ζ v := ζ (v 0)
  left_inv η := by funext v; dsimp only; congr 1; funext i; fin_cases i; rfl
  right_inv _ := rfl
  measurable_toFun := measurable_pi_iff.mpr fun x ↦ measurable_pi_apply (fun _ ↦ x)
  measurable_invFun := measurable_pi_iff.mpr fun v ↦ measurable_pi_apply (v 0)

/-- Parity-based neighbourhood offsets on `Fin 1 → ℤ`: `{0, 1}` when `x` is even and `{1, 2}` when
`x` is odd. -/
def parityNbrOffset (v : Fin 1 → ℤ) : Fin 2 → (Fin 1 → ℤ) :=
  if Even (v 0) then ![fun _ ↦ 0, fun _ ↦ 1] else ![fun _ ↦ 1, fun _ ↦ 2]

private lemma parityNbrOffset_zero_coord (x : ℤ) :
    ((fun _ : Fin 1 ↦ x) + parityNbrOffset (fun _ ↦ x) 0) 0 = (nbrPair x).1 := by
  by_cases hx : Even x <;> simp [parityNbrOffset, hx]

private lemma parityNbrOffset_one_coord (x : ℤ) :
    ((fun _ : Fin 1 ↦ x) + parityNbrOffset (fun _ ↦ x) 1) 0 = (nbrPair x).2 := by
  by_cases hx : Even x <;> simp [parityNbrOffset, hx]

/-- The binary local rule `gpcaRule p q` satisfies `IsStochasticRule` for `p, q ∈ [0, 1]`. -/
theorem isStochasticRule_gpcaRule {p q : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hq : 0 ≤ q) (hq1 : q ≤ 1) :
    IsStochasticRule (fun (a : Fin 2 → Fin 2) (b : Fin 2) ↦ gpcaRule p q (a 0) (a 1) b) :=
  ⟨fun a b ↦ gpcaRule_nonneg hp hp1 hq hq1 (a 0) (a 1) b,
    fun a ↦ sum_gpcaRule_eq_one p q (a 0) (a 1)⟩

/-- The envelope local rule `envRule p q` satisfies `IsStochasticRule` when `0 ≤ p`, `0 ≤ q`, and
`p + q ≤ 1`. -/
theorem isStochasticRule_envRule {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1) :
    IsStochasticRule (fun (a : Fin 2 → EnvSymbol) (b : EnvSymbol) ↦ envRule p q (a 0) (a 1) b) :=
  ⟨fun a b ↦ envRule_nonneg hp hq hpq (a 0) (a 1) b,
    fun a ↦ sum_envRule_eq_one p q (a 0) (a 1)⟩

/-- `gpcaKernel` is the `d = 1` specialization of `genGpcaKernel` with `parityNbrOffset` and
`gpcaRule`. -/
theorem map_genGpcaKernel_gpcaRule {p q : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hq : 0 ≤ q) (hq1 : q ≤ 1) (η : ℤ → Fin 2) :
    (genGpcaKernel parityNbrOffset
      (fun (a : Fin 2 → Fin 2) b ↦ gpcaRule p q (a 0) (a 1) b)
      (isStochasticRule_gpcaRule hp hp1 hq hq1)
      ((config1MeasurableEquiv (Fin 2)).symm η)).map (config1MeasurableEquiv (Fin 2)) =
      gpcaKernel p q hp hp1 hq hq1 η := by
  rw [genGpcaKernel_apply, genGpcaStepMeasure_def, gpcaKernel_apply]
  apply Measure.eq_infinitePi
  intro s t _
  rw [Measure.map_apply (config1MeasurableEquiv (Fin 2)).measurable
    (.pi s.countable_toSet fun _ _ ↦ .of_discrete)]
  let emb : ℤ ↪ (Fin 1 → ℤ) := ⟨fun x _ ↦ x, fun x₁ x₂ h ↦ congrFun h 0⟩
  have hpre : (config1MeasurableEquiv (Fin 2)) ⁻¹' ((s : Set ℤ).pi t) =
      ((s.map emb : Finset (Fin 1 → ℤ)) : Set (Fin 1 → ℤ)).pi (fun v ↦ t (v 0)) := by
    ext ζ
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_map,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    rfl
  rw [hpre, Measure.infinitePi_pi _ (fun _ _ ↦ .of_discrete), Finset.prod_map]
  refine Finset.prod_congr rfl fun x _ ↦ ?_
  have heq_pmf : genGpcaSitePMF (fun (a : Fin 2 → Fin 2) b ↦ gpcaRule p q (a 0) (a 1) b)
      (isStochasticRule_gpcaRule hp hp1 hq hq1)
      (fun i ↦ ((config1MeasurableEquiv (Fin 2)).symm η) (emb x + parityNbrOffset (emb x) i)) =
      gpcaSitePMF p q hp hp1 hq hq1 (η (nbrPair x).1) (η (nbrPair x).2) := by
    ext b
    change ENNReal.ofReal (gpcaRule p q
        (η (((fun _ : Fin 1 ↦ x) + parityNbrOffset (fun _ ↦ x) 0) 0))
        (η (((fun _ : Fin 1 ↦ x) + parityNbrOffset (fun _ ↦ x) 1) 0)) b) =
      ENNReal.ofReal (gpcaRule p q (η (nbrPair x).1) (η (nbrPair x).2) b)
    rw [parityNbrOffset_zero_coord, parityNbrOffset_one_coord]
  rw [heq_pmf]; rfl

/-- `envKernel` is the `d = 1` specialization of `genGpcaKernel` with `parityNbrOffset` and
`envRule`. -/
theorem map_genGpcaKernel_envRule {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1)
    (η : ℤ → EnvSymbol) :
    (genGpcaKernel parityNbrOffset
      (fun (a : Fin 2 → EnvSymbol) b ↦ envRule p q (a 0) (a 1) b)
      (isStochasticRule_envRule hp hq hpq)
      ((config1MeasurableEquiv EnvSymbol).symm η)).map (config1MeasurableEquiv EnvSymbol) =
      envKernel p q hp hq hpq η := by
  rw [genGpcaKernel_apply, genGpcaStepMeasure_def, envKernel_apply]
  apply Measure.eq_infinitePi
  intro s t _
  rw [Measure.map_apply (config1MeasurableEquiv EnvSymbol).measurable
    (.pi s.countable_toSet fun _ _ ↦ .of_discrete)]
  let emb : ℤ ↪ (Fin 1 → ℤ) := ⟨fun x _ ↦ x, fun x₁ x₂ h ↦ congrFun h 0⟩
  have hpre : (config1MeasurableEquiv EnvSymbol) ⁻¹' ((s : Set ℤ).pi t) =
      ((s.map emb : Finset (Fin 1 → ℤ)) : Set (Fin 1 → ℤ)).pi (fun v ↦ t (v 0)) := by
    ext ζ
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_map,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    rfl
  rw [hpre, Measure.infinitePi_pi _ (fun _ _ ↦ .of_discrete), Finset.prod_map]
  refine Finset.prod_congr rfl fun x _ ↦ ?_
  have heq_pmf : genGpcaSitePMF (fun (a : Fin 2 → EnvSymbol) b ↦ envRule p q (a 0) (a 1) b)
      (isStochasticRule_envRule hp hq hpq)
      (fun i ↦ ((config1MeasurableEquiv EnvSymbol).symm η) (emb x + parityNbrOffset (emb x) i)) =
      envSitePMF p q hp hq hpq (η (nbrPair x).1) (η (nbrPair x).2) := by
    ext b
    change ENNReal.ofReal (envRule p q
        (η (((fun _ : Fin 1 ↦ x) + parityNbrOffset (fun _ ↦ x) 0) 0))
        (η (((fun _ : Fin 1 ↦ x) + parityNbrOffset (fun _ ↦ x) 1) 0)) b) =
      ENNReal.ofReal (envRule p q (η (nbrPair x).1) (η (nbrPair x).2) b)
    rw [parityNbrOffset_zero_coord, parityNbrOffset_one_coord]
  rw [heq_pmf]; rfl

end GeneralGPCA

/-! ### Infinite-Horizon Game Outcome `W`, `L`, `D` and Horizontal-Line Recursion -/

section InfiniteHorizonGameOutcome

/-- Players 1 and 2 cannot simultaneously possess winning strategies from `(x, y)` on `ω`. -/
theorem not_hasWinningStrategyP1_and_P2 (ω : Board) (x y : ℤ) :
    ¬ (HasWinningStrategyP1 ω x y ∧ HasWinningStrategyP2 ω x y) := by
  rintro ⟨h1, h2⟩
  obtain ⟨N₁, hN₁⟩ := (exists_gameState_zero_iff ω x y).2 h1
  obtain ⟨N₂, hN₂⟩ := (exists_gameState_one_iff ω x y).2 h2
  have h0 := gameState_eq_zero_of_le ω (le_max_left N₁ N₂) (x, y) hN₁
  have h1' := gameState_eq_one_of_le ω (le_max_right N₁ N₂) (x, y) hN₂
  exact absurd (h0.symm.trans h1') (by decide)

/-- Infinite-horizon outcome symbol on `ℤ²` identifying `W` (`HasWinningStrategyP1`) with `0`,
`L` (`HasWinningStrategyP2`) with `1`, and `D` (`GameIsDraw`) with `?`. -/
noncomputable def gameOutcome (ω : Board) (v : ℤ × ℤ) : EnvSymbol := by
  classical
  exact if HasWinningStrategyP1 ω v.1 v.2 then EnvSymbol.zero
    else if HasWinningStrategyP2 ω v.1 v.2 then EnvSymbol.one
    else EnvSymbol.qmark

theorem gameOutcome_def (ω : Board) (v : ℤ × ℤ) :
    gameOutcome ω v = by
      classical
      exact if HasWinningStrategyP1 ω v.1 v.2 then EnvSymbol.zero
        else if HasWinningStrategyP2 ω v.1 v.2 then EnvSymbol.one
        else EnvSymbol.qmark := by rfl

@[simp]
theorem gameOutcome_eq_zero_iff {ω : Board} {x y : ℤ} :
    gameOutcome ω (x, y) = EnvSymbol.zero ↔ HasWinningStrategyP1 ω x y := by
  classical
  rw [gameOutcome_def]
  split_ifs with h1 h2
  · exact ⟨fun _ ↦ h1, fun _ ↦ rfl⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h h1⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h h1⟩

@[simp]
theorem gameOutcome_eq_one_iff {ω : Board} {x y : ℤ} :
    gameOutcome ω (x, y) = EnvSymbol.one ↔ HasWinningStrategyP2 ω x y := by
  classical
  rw [gameOutcome_def]
  split_ifs with h1 h2
  · exact ⟨fun h ↦ absurd h (by decide),
      fun h2 ↦ not_hasWinningStrategyP1_and_P2 ω x y ⟨h1, h2⟩⟩
  · exact ⟨fun _ ↦ h2, fun _ ↦ rfl⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h h2⟩

@[simp]
theorem gameOutcome_eq_qmark_iff {ω : Board} {x y : ℤ} :
    gameOutcome ω (x, y) = EnvSymbol.qmark ↔ GameIsDraw ω x y := by
  classical
  rw [gameOutcome_def, gameIsDraw_iff]
  split_ifs with h1 h2
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h1 h.1⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h2 h.2⟩
  · exact ⟨fun _ ↦ ⟨h1, h2⟩, fun _ ↦ rfl⟩

/-- At every vertex `v`, the finite-horizon state `gameState ω N v` stabilizes to `gameOutcome ω v`
for all sufficiently large horizons `N`. -/
theorem eventually_gameState_eq_gameOutcome (ω : Board) (v : ℤ × ℤ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, gameState ω N v = gameOutcome ω v := by
  rcases v with ⟨x, y⟩
  by_cases h1 : HasWinningStrategyP1 ω x y
  · obtain ⟨N₀, hN₀⟩ := (exists_gameState_zero_iff ω x y).2 h1
    exact ⟨N₀, fun N hN ↦ (gameState_eq_zero_of_le ω hN (x, y) hN₀).trans
      (gameOutcome_eq_zero_iff.2 h1).symm⟩
  · by_cases h2 : HasWinningStrategyP2 ω x y
    · obtain ⟨N₀, hN₀⟩ := (exists_gameState_one_iff ω x y).2 h2
      exact ⟨N₀, fun N hN ↦ (gameState_eq_one_of_le ω hN (x, y) hN₀).trans
        (gameOutcome_eq_one_iff.2 h2).symm⟩
    · have hd : GameIsDraw ω x y := ⟨h1, h2⟩
      exact ⟨0, fun N _ ↦ ((gameIsDraw_iff_forall_gameState_qmark ω x y).1 hd N).trans
        (gameOutcome_eq_qmark_iff.2 hd).symm⟩

/-- Exact infinite-horizon recursion on `ℤ²`: the `{0, ?, 1}` game outcome at `(x, y)` is
determined by `ω (x, y)` and the game outcomes at `((nbrPair x).1, y + 1)` and
`((nbrPair x).2, y + 1)` via `localUpdate`. -/
theorem gameOutcome_eq_localUpdate (ω : Board) (x y : ℤ) :
    gameOutcome ω (x, y) =
      localUpdate (ω (x, y))
        (gameOutcome ω ((nbrPair x).1, y + 1))
        (gameOutcome ω ((nbrPair x).2, y + 1)) := by
  obtain ⟨N₀, hN₀⟩ := eventually_gameState_eq_gameOutcome ω (x, y)
  obtain ⟨N₁, hN₁⟩ := eventually_gameState_eq_gameOutcome ω ((nbrPair x).1, y + 1)
  obtain ⟨N₂, hN₂⟩ := eventually_gameState_eq_gameOutcome ω ((nbrPair x).2, y + 1)
  let M := max N₀ (max N₁ N₂)
  have hM0 : N₀ ≤ M + 1 := le_trans (le_max_left _ _) (Nat.le_succ M)
  have hM1 : N₁ ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have hM2 : N₂ ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  rw [← hN₀ (M + 1) hM0, ← hN₁ M hM1, ← hN₂ M hM2, gameState_succ]

/-- Row-level form of the horizontal-line recursion `H_{y+1} ↦ H_y`: the outcome configuration on
`H_y` equals `rowStep` applied to the site labels on `H_y` and the outcome configuration on
`H_{y+1}`. -/
theorem gameOutcome_row_eq_rowStep (ω : Board) (y : ℤ) :
    (fun x : ℤ ↦ gameOutcome ω (x, y)) =
      rowStep (fun x : ℤ ↦ ω (x, y)) (fun x : ℤ ↦ gameOutcome ω (x, y + 1)) := by
  funext x
  exact gameOutcome_eq_localUpdate ω x y

private lemma tendsto_gameState_gameOutcome (ω : Board) (y : ℤ) :
    Tendsto (fun N (x : ℤ) ↦ gameState ω N (x, y)) atTop
      (𝓝 (fun x : ℤ ↦ gameOutcome ω (x, y))) := by
  rw [tendsto_pi_nhds]
  intro x
  obtain ⟨N₀, hN₀⟩ := eventually_gameState_eq_gameOutcome ω (x, y)
  exact tendsto_const_nhds.congr' (eventually_atTop.2 ⟨N₀, fun N hN ↦ (hN₀ N hN).symm⟩)

@[fun_prop]
theorem measurable_gameOutcome (v : ℤ × ℤ) : Measurable fun ω : Board ↦ gameOutcome ω v := by
  refine measurable_of_tendsto_metrizable (fun N ↦ measurable_gameState N v) ?_
  rw [tendsto_pi_nhds]
  intro ω
  obtain ⟨N₀, hN₀⟩ := eventually_gameState_eq_gameOutcome ω v
  exact tendsto_const_nhds.congr' (eventually_atTop.2 ⟨N₀, fun N hN ↦ (hN₀ N hN).symm⟩)

/-- Under `boardMeasure`, the infinite-horizon game outcome configuration on any horizontal line
`H_y` has distribution `envTopLimit`. -/
theorem map_gameOutcome_boardMeasure {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1)
    (y : ℤ) :
    (boardMeasure p q hp hq hpq).map (fun ω (x : ℤ) ↦ gameOutcome ω (x, y)) =
      (envTopLimit p q hp hq hpq : Measure (ℤ → EnvSymbol)) := by
  have hm_out : Measurable fun ω : Board ↦ fun x : ℤ ↦ gameOutcome ω (x, y) :=
    measurable_pi_iff.mpr fun x ↦ measurable_gameOutcome (x, y)
  have hm_N : ∀ N : ℕ, Measurable fun ω : Board ↦ fun x : ℤ ↦ gameState ω N (x, y) :=
    fun N ↦ measurable_pi_iff.mpr fun x ↦ measurable_gameState N (x, y)
  let μOut : ProbabilityMeasure (ℤ → EnvSymbol) :=
    ⟨(boardMeasure p q hp hq hpq).map (fun ω (x : ℤ) ↦ gameOutcome ω (x, y)),
      ⟨by rw [Measure.map_apply hm_out MeasurableSet.univ, preimage_univ, measure_univ]⟩⟩
  let μs : ℕ → ProbabilityMeasure (ℤ → EnvSymbol) :=
    fun N ↦ kernelIter (envKernel p q hp hq hpq) N (diracPM (fun _ ↦ EnvSymbol.qmark))
  have ht_cyl : Tendsto μs atTop (𝓝 μOut) := by
    rw [tendsto_envPM_iff_forall_cyl]
    intro i k w
    have ht_ind : ∀ ω : Board,
        Tendsto (fun N : ℕ ↦ ((cyl i w).indicator (fun _ ↦ (1 : ℝ))
          (fun x ↦ gameState ω N (x, y)))) atTop
          (𝓝 ((cyl i w).indicator (fun _ ↦ (1 : ℝ)) (fun x ↦ gameOutcome ω (x, y)))) := by
      intro ω
      have hcont : Continuous ((cyl i w).indicator (fun _ ↦ (1 : ℝ))) := by
        rw [continuous_iff_continuousAt]; intro η; by_cases hη : η ∈ cyl i w
        · exact (continuousAt_const : ContinuousAt (fun _ ↦ (1 : ℝ)) η).congr
            (Filter.eventuallyEq_of_mem ((isOpen_cyl i w).mem_nhds hη) fun ζ hζ ↦
              (Set.indicator_of_mem hζ (fun _ ↦ (1 : ℝ))).symm)
        · exact (continuousAt_const : ContinuousAt (fun _ ↦ (0 : ℝ)) η).congr
            (Filter.eventuallyEq_of_mem ((isClosed_cyl i w).isOpen_compl.mem_nhds hη) fun ζ hζ ↦
              (Set.indicator_of_notMem hζ (fun _ ↦ (1 : ℝ))).symm)
      exact (hcont.tendsto _).comp (tendsto_gameState_gameOutcome ω y)
    have hint := tendsto_integral_of_dominated_convergence (fun _ : Board ↦ (1 : ℝ))
      (fun N ↦ ((measurable_const.indicator (measurableSet_cyl i w)).comp (hm_N N))
        |>.aestronglyMeasurable)
      (integrable_const (1 : ℝ) (μ := boardMeasure p q hp hq hpq))
      (fun N ↦ ae_of_all _ fun ω ↦ by
        by_cases h : (fun x ↦ gameState ω N (x, y)) ∈ cyl i w <;> simp [h])
      (ae_of_all _ ht_ind)
    have heval_N : ∀ N : ℕ,
        ∫ ω, (cyl i w).indicator (fun _ ↦ (1 : ℝ)) (fun x ↦ gameState ω N (x, y))
          ∂boardMeasure p q hp hq hpq =
          ((μs N : Measure (ℤ → EnvSymbol)) (cyl i w)).toReal := by
      intro N
      have h1 : (fun ω : Board ↦ (cyl i w).indicator (fun _ ↦ (1 : ℝ))
          (fun x ↦ gameState ω N (x, y))) =
          ((fun ω (x : ℤ) ↦ gameState ω N (x, y)) ⁻¹' cyl i w).indicator (1 : Board → ℝ) := by
        ext ω; rfl
      rw [h1, integral_indicator_one ((hm_N N) (measurableSet_cyl i w)), Measure.real_def,
        ← Measure.map_apply (hm_N N) (measurableSet_cyl i w), map_gameState_boardMeasure]
    have heval_out :
        ∫ ω, (cyl i w).indicator (fun _ ↦ (1 : ℝ)) (fun x ↦ gameOutcome ω (x, y))
          ∂boardMeasure p q hp hq hpq =
          ((μOut : Measure (ℤ → EnvSymbol)) (cyl i w)).toReal := by
      have h1 : (fun ω : Board ↦ (cyl i w).indicator (fun _ ↦ (1 : ℝ))
          (fun x ↦ gameOutcome ω (x, y))) =
          ((fun ω (x : ℤ) ↦ gameOutcome ω (x, y)) ⁻¹' cyl i w).indicator (1 : Board → ℝ) := by
        ext ω; rfl
      rw [h1, integral_indicator_one (hm_out (measurableSet_cyl i w)), Measure.real_def]
      change ((boardMeasure p q hp hq hpq)
          ((fun ω (x : ℤ) ↦ gameOutcome ω (x, y)) ⁻¹' cyl i w)).toReal =
        (((boardMeasure p q hp hq hpq).map (fun ω (x : ℤ) ↦ gameOutcome ω (x, y)))
          (cyl i w)).toReal
      rw [Measure.map_apply hm_out (measurableSet_cyl i w)]
    dsimp only [Function.comp_apply] at hint
    simp_rw [heval_N, heval_out] at hint
    exact (ENNReal.tendsto_toReal_iff (fun _ ↦ measure_ne_top _ _) (measure_ne_top _ _)).1 hint
  have heq_pm : μOut = envTopLimit p q hp hq hpq :=
    tendsto_nhds_unique ht_cyl (tendsto_kernelIter_topQmark hp hq hpq)
  exact congrArg (fun ν : ProbabilityMeasure (ℤ → EnvSymbol) ↦ (ν : Measure (ℤ → EnvSymbol)))
    heq_pm

/-- Distributional recursion between horizontal lines: the law of `gameOutcome` on `H_y` equals
one step of `envKernel` applied to the law of `gameOutcome` on `H_{y+1}`. -/
theorem map_gameOutcome_row_step {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q ≤ 1)
    (y : ℤ) :
    (boardMeasure p q hp hq hpq).map (fun ω (x : ℤ) ↦ gameOutcome ω (x, y)) =
      envKernel p q hp hq hpq ∘ₘ
        ((boardMeasure p q hp hq hpq).map (fun ω (x : ℤ) ↦ gameOutcome ω (x, y + 1))) := by
  rw [map_gameOutcome_boardMeasure hp hq hpq y, map_gameOutcome_boardMeasure hp hq hpq (y + 1)]
  have hstat := isStationary_envTopLimit hp hq hpq
  exact (congrArg (fun ν : ProbabilityMeasure (ℤ → EnvSymbol) ↦ (ν : Measure (ℤ → EnvSymbol)))
    hstat).symm

end InfiniteHorizonGameOutcome

end Papers.arxiv_2212_01753
