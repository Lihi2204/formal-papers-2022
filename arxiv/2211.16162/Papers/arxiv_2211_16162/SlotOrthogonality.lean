module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyed Mohammad Azimi-Abarghouyi, Viktoria
   Fodor, "Scalable Hierarchical Over-the-Air Federated Learning", arXiv:2211.16162 (v3),
   https://arxiv.org/abs/2211.16162. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2211_16162.NoisyDynamics
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Chronological Slot Adaptivity, Orthogonality, and Iterate $L^2$ Regularity

Chronological slot indexing, Fubini-and-independence orthogonality and variance bounds for sums
over `MultiAirFedSlot`, and recursive $L^2$ and adaptivity guarantees for all intermediate
`stochasticMultiAirFed` iterates under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2211.16162».slotTime`, `isActiveSetSlot`, `AdaptedBefore`, `RegVec`:
  chronological schedule of random draws and square-integrable adapted vector bundles.
* `Papers.«arxiv-2211.16162».trajIntra`, `trajLocal`, `trajPreRef`, `slotNoiseKernel`,
  `slotNoiseVal`, `slotVarBound`: sample-wise trajectory stages and centered noise slots.
* `Papers.«arxiv-2211.16162».weighted_slot_noise_sum_bound`, `trajectory_regularity`: master
  variance/orthogonality inequality for adapted-coefficient slot sums and $L^2$/adaptivity
  regularity across all intra-cluster, local, pre-downlink, and round-boundary iterates.

## Source correspondence

* `MultiServerFL_Revised_arXiv.tex` (`arXiv:2211.16162v3`), Appendix A (`\label{lipexp}`,
  `\label{diffnorm}`, `\label{RHS2}`, `\label{2RHS2}`, `\label{2RHS22}`, `\label{new_var}`).

## Formalization notes

* Independence and orthogonality across stochastic gradient draws and over-the-air error slots
  hold after conditioning on the chronological slot history (including future active-set draws),
  requiring separation of adapted drift from centered noise (see
  `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2211_16162

open MeasureTheory ProbabilityTheory BigOperators
open scoped RealInnerProductSpace

universe u₁ u₂ u₃

private noncomputable def finsetMemInd {α : Type*} (a : α) (s : Finset α) : ℝ :=
  by classical exact if a ∈ s then 1 else 0

private theorem measurable_finsetMemInd {α : Type*} (a : α) : Measurable (finsetMemInd a) :=
  Measurable.ite (measurableSet_mem_finset a) measurable_const measurable_const

private theorem abs_finsetMemInd_le_one {α : Type*} (a : α) (s : Finset α) :
    |finsetMemInd a s| ≤ 1 := by classical dsimp only [finsetMemInd]; split_ifs <;> norm_num

private theorem sum_mem_eq_univ_finsetMemInd {α M : Type*} [Fintype α] [AddCommMonoid M]
    [Module ℝ M] (s : Finset α) (v : α → M) :
    ∑ a ∈ s, v a = ∑ a : α, finsetMemInd a s • v a := by
  classical simp [finsetMemInd, Finset.sum_ite_mem]

private theorem measurable_finset_card {α : Type*} [Finite α] :
    Measurable fun s : Finset α ↦ (s.card : ℝ) := by
  classical let _inst := Fintype.ofFinite α; let _instDec := Classical.decEq α
  rw [show (fun s : Finset α ↦ (s.card : ℝ)) = fun s ↦ ∑ a : α, finsetMemInd a s from
    funext fun s ↦ by simp [finsetMemInd, Finset.sum_ite_mem]]
  exact Finset.measurable_sum Finset.univ fun a _ ↦ measurable_finsetMemInd a

private theorem inv_natCast_le_one (n : ℕ) : ((n : ℝ)⁻¹) ≤ 1 := by
  rcases n with _ | n
  · norm_num
  · exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_pos n)

private theorem norm_add_sq_le_two {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (a b : E) : ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  linarith [norm_add_sq_real a b, norm_sub_sq_real a b, sq_nonneg ‖a - b‖]

private theorem memLp_bdd_smul {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {c : Ω → ℝ} (hc : Measurable c) {M : ℝ} (hcBdd : ∀ ω, |c ω| ≤ M)
    {v : Ω → EuclideanSpace ℝ (Fin d)} (hv : MemLp v 2 P) :
    MemLp (fun ω ↦ c ω • v ω) 2 P := by
  have hASM : AEStronglyMeasurable (fun ω ↦ c ω • v ω) P :=
    hc.aestronglyMeasurable.smul hv.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hASM]
  refine Integrable.mono' ((hv.integrable_norm_pow (by norm_num)).const_mul (M ^ 2))
    (hASM.norm.pow 2) (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  exact mul_le_mul_of_nonneg_right
    (by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hcBdd ω) 2) (sq_nonneg _)

/-- Composition of an `L²` iterate with an `L`-Lipschitz gradient map remains `L²`. -/
theorem memLp_grad_comp {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {L : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hLip : TauCeti.HasLipschitzGrad L F gradF) {u : Ω → EuclideanSpace ℝ (Fin d)}
    (hu : MemLp u 2 P) : MemLp (fun ω ↦ gradF (u ω)) 2 P := by
  have hASM := hLip.continuous_grad.comp_aestronglyMeasurable hu.aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hASM]
  refine Integrable.mono' (((hu.integrable_norm_pow (by norm_num)).const_mul (2 * L ^ 2)).add
      (integrable_const (2 * ‖gradF 0‖ ^ 2)))
    (hASM.norm.pow 2) (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have h1 := norm_add_sq_le_two (gradF (u ω) - gradF 0) (gradF 0)
  have h2 : ‖gradF (u ω) - gradF 0‖ ^ 2 ≤ L ^ 2 * ‖u ω‖ ^ 2 := by
    have hL : ‖gradF (u ω) - gradF 0‖ ≤ L * ‖u ω‖ := by simpa using hLip.lipschitz (u ω) 0
    simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hL 2
  rw [sub_add_cancel] at h1; change ‖gradF (u ω)‖ ^ 2 ≤ 2 * L ^ 2 * ‖u ω‖ ^ 2 + 2 * ‖gradF 0‖ ^ 2
  linarith

/-- Composition of an `L²` iterate with a smooth objective `F` is integrable. -/
theorem integrable_obj_comp {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {L : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hLip : TauCeti.HasLipschitzGrad L F gradF) {u : Ω → EuclideanSpace ℝ (Fin d)}
    (hu : MemLp u 2 P) : Integrable (fun ω ↦ F (u ω)) P := by
  have hASM := hLip.continuous.comp_aestronglyMeasurable hu.aestronglyMeasurable
  refine Integrable.mono'
    (((integrable_const |F 0|).add ((hu.integrable one_le_two).norm.const_mul ‖gradF 0‖)).add
      ((hu.integrable_norm_pow (by norm_num)).const_mul (L / 2)))
    hASM (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  have h1 := hLip.abs_sub_sub_inner_le 0 (u ω); simp only [sub_zero] at h1
  have h2 := abs_real_inner_le_norm (gradF 0) (u ω)
  calc |F (u ω)| = |F 0 + (⟪gradF 0, u ω⟫ + (F (u ω) - F 0 - ⟪gradF 0, u ω⟫))| := by ring_nf
    _ ≤ |F 0| + |⟪gradF 0, u ω⟫ + (F (u ω) - F 0 - ⟪gradF 0, u ω⟫)| := abs_add_le _ _
    _ ≤ |F 0| + |⟪gradF 0, u ω⟫| + |F (u ω) - F 0 - ⟪gradF 0, u ω⟫| := by
        linarith [abs_add_le ⟪gradF 0, u ω⟫ (F (u ω) - F 0 - ⟪gradF 0, u ω⟫)]
    _ ≤ |F 0| + ‖gradF 0‖ * ‖u ω‖ + L / 2 * ‖u ω‖ ^ 2 := by linarith

private theorem fresh_noise_memLp_var_and_orth {d : ℕ} {Ω α β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → α} {Z : Ω → β} (hX : Measurable X) (hZ : Measurable Z) (hind : IndepFun X Z P)
    {c : α → ℝ} (hc : Measurable c) {M : ℝ} (hcBound : ∀ a, |c a| ≤ M)
    {η : α → β → EuclideanSpace ℝ (Fin d)} (hη : Measurable (Function.uncurry η))
    {V : ℝ} (hV : 0 ≤ V) (hηLp : ∀ a, MemLp (η a) 2 (P.map Z))
    (hηInt : ∀ a, Integrable (η a) (P.map Z)) (hηZero : ∀ a, ∫ b, η a b ∂(P.map Z) = 0)
    (hηVar : ∀ a, ∫ b, ‖η a b‖ ^ 2 ∂(P.map Z) ≤ V)
    {φ : α → EuclideanSpace ℝ (Fin d)} (hφ : Measurable φ) (hφLp : MemLp (fun ω ↦ φ (X ω)) 2 P) :
    MemLp (fun ω ↦ c (X ω) • η (X ω) (Z ω)) 2 P ∧
      ∫ ω, ‖c (X ω) • η (X ω) (Z ω)‖ ^ 2 ∂P ≤ V * ∫ ω, (c (X ω)) ^ 2 ∂P ∧
      ∫ ω, ⟪φ (X ω), c (X ω) • η (X ω) (Z ω)⟫ ∂P = 0 := by
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (P.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).mpr inferInstance
  have hprod : P.map (fun ω ↦ (X ω, Z ω)) = (P.map X).prod (P.map Z) :=
    (indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hZ.aemeasurable).mp hind
  let ψ : α × β → EuclideanSpace ℝ (Fin d) := fun p ↦ c p.1 • η p.1 p.2
  have hψMeas : Measurable ψ := (hc.comp measurable_fst).smul hη
  have hPairMeas : Measurable (fun ω ↦ (X ω, Z ω)) := hX.prodMk hZ
  have hrew : ∀ a, (fun b ↦ ‖ψ (a, b)‖ ^ 2) = fun b ↦ (c a) ^ 2 * ‖η a b‖ ^ 2 := fun a ↦ by
    ext b; simp [ψ, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have hSlice : ∀ a : α, ∫ b, ‖ψ (a, b)‖ ^ 2 ∂(P.map Z) ≤ (c a) ^ 2 * V := fun a ↦ by
    rw [hrew a, integral_const_mul]; exact mul_le_mul_of_nonneg_left (hηVar a) (sq_nonneg _)
  have hcSqBound : ∀ a, (c a) ^ 2 ≤ M ^ 2 := fun a ↦ by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hcBound a) 2
  have hintProd : Integrable (fun p ↦ ‖ψ p‖ ^ 2) ((P.map X).prod (P.map Z)) := by
    rw [integrable_prod_iff (hψMeas.norm.pow_const 2).aestronglyMeasurable]
    refine ⟨Filter.Eventually.of_forall fun a ↦
        hrew a ▸ ((hηLp a).integrable_norm_pow (by norm_num)).const_mul ((c a) ^ 2),
      Integrable.of_bound (hψMeas.norm.pow_const
        2).norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable (M ^ 2 * V)
        (Filter.Eventually.of_forall fun a ↦ ?_)⟩
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
      show (fun b ↦ ‖‖ψ (a, b)‖ ^ 2‖) = fun b ↦ ‖ψ (a, b)‖ ^ 2 from
        funext fun b ↦ Real.norm_of_nonneg (sq_nonneg _)]
    exact (hSlice a).trans (mul_le_mul_of_nonneg_right (hcSqBound a) hV)
  have hψLp : MemLp (fun ω ↦ c (X ω) • η (X ω) (Z ω)) 2 P :=
    (memLp_map_measure_iff hψMeas.aestronglyMeasurable hPairMeas.aemeasurable).mp
      (hprod ▸ (memLp_two_iff_integrable_sq_norm hψMeas.aestronglyMeasurable).mpr hintProd)
  have hcInt : Integrable (fun a ↦ (c a) ^ 2 * V) (P.map X) :=
    Integrable.of_bound ((hc.pow_const 2).mul_const V).aestronglyMeasurable (M ^ 2 * V)
      (Filter.Eventually.of_forall fun a ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hV)]
        exact mul_le_mul_of_nonneg_right (hcSqBound a) hV)
  refine ⟨hψLp, ?_, ?_⟩
  · rw [← integral_map hPairMeas.aemeasurable (hψMeas.norm.pow_const 2).aestronglyMeasurable,
      hprod, integral_prod _ hintProd]
    calc ∫ a, (∫ b, ‖ψ (a, b)‖ ^ 2 ∂(P.map Z)) ∂(P.map X)
      _ ≤ ∫ a, (c a) ^ 2 * V ∂(P.map X) := integral_mono hintProd.integral_prod_left hcInt hSlice
      _ = V * ∫ ω, (c (X ω)) ^ 2 ∂P := by
        simp_rw [mul_comm _ V, integral_const_mul]
        rw [integral_map hX.aemeasurable (hc.pow_const 2).aestronglyMeasurable]
  · let H : α × β → ℝ := fun p ↦ ⟪φ p.1, ψ p⟫
    have hHMeas : Measurable H :=
      Continuous.measurable2 continuous_inner (hφ.comp measurable_fst) hψMeas
    have hintH : Integrable H ((P.map X).prod (P.map Z)) :=
      hprod ▸ (integrable_map_measure hHMeas.aestronglyMeasurable hPairMeas.aemeasurable).mpr
        (hφLp.integrable_inner hψLp)
    rw [← integral_map hPairMeas.aemeasurable hHMeas.aestronglyMeasurable, hprod,
      integral_prod H hintH]
    calc ∫ a, (∫ b, ⟪φ a, c a • η a b⟫ ∂(P.map Z)) ∂(P.map X)
      _ = ∫ _a, (0 : ℝ) ∂(P.map X) := integral_congr_ae (Filter.Eventually.of_forall fun a ↦ by
          change ∫ b, ⟪φ a, c a • η a b⟫ ∂(P.map Z) = 0
          simp_rw [real_inner_smul_right]; rw [integral_const_mul]
          rw [show (fun b ↦ ⟪φ a, η a b⟫) = fun b ↦ ⟪η a b, φ a⟫ from
            funext fun b ↦ real_inner_comm _ _]
          rw [integral_inner_left (hηInt a) (φ a), hηZero a, inner_zero_left, mul_zero])
      _ = 0 := integral_zero _ _

private theorem memLp_and_integral_norm_sq_sum_of_orth {d : ℕ} {Ω ι : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} (s : Finset ι)
    {u : ι → Ω → EuclideanSpace ℝ (Fin d)} (hu : ∀ i ∈ s, MemLp (u i) 2 P)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∫ ω, ⟪u i ω, u j ω⟫ ∂P = 0) :
    MemLp (fun ω ↦ ∑ i ∈ s, u i ω) 2 P ∧
      ∫ ω, ‖∑ i ∈ s, u i ω‖ ^ 2 ∂P = ∑ i ∈ s, ∫ ω, ‖u i ω‖ ^ 2 ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact ⟨MemLp.zero, by simp⟩
  | @insert a s ha ih =>
    have hua := hu a (Finset.mem_insert_self a s)
    have hus := fun i (hi : i ∈ s) ↦ hu i (Finset.mem_insert_of_mem hi)
    rcases ih hus (fun i hi j hj hij ↦ horth i (Finset.mem_insert_of_mem hi)
      j (Finset.mem_insert_of_mem hj) hij) with ⟨hSumLp, hSumEq⟩
    simp_rw [Finset.sum_insert ha]; refine ⟨hua.add hSumLp, ?_⟩
    have hintA := hua.integrable_norm_pow (by norm_num)
    have hintS := hSumLp.integrable_norm_pow (by norm_num)
    have hcross : ∫ ω, ⟪u a ω, ∑ i ∈ s, u i ω⟫ ∂P = 0 := by
      simp_rw [inner_sum]; rw [integral_finsetSum s (fun i hi ↦ hua.integrable_inner (hus i hi))]
      exact Finset.sum_eq_zero fun i hi ↦ horth a (Finset.mem_insert_self a s)
        i (Finset.mem_insert_of_mem hi) (fun hEq ↦ ha (hEq ▸ hi))
    have hexp : (fun ω ↦ ‖u a ω + ∑ i ∈ s, u i ω‖ ^ 2) =
        fun ω ↦ (‖u a ω‖ ^ 2 + ‖∑ i ∈ s, u i ω‖ ^ 2) + 2 * ⟪u a ω, ∑ i ∈ s, u i ω⟫ := by
      ext ω; rw [norm_add_sq_real]; ring
    have hSumInt : Integrable (fun ω ↦ ‖u a ω‖ ^ 2 + ‖∑ i ∈ s, u i ω‖ ^ 2) P := hintA.add hintS
    rw [hexp, integral_add hSumInt ((hua.integrable_inner hSumLp).const_mul 2),
      integral_add hintA hintS, integral_const_mul, hcross, mul_zero, add_zero, hSumEq]

/-! ### Chronological Slot Scheduling and Adaptivity -/

/-- Chronological integer timestamp of each primitive slot in `MultiAirFedSlot`. -/
@[expose]
def slotTime {Cluster : Type u₁} {Device : Type u₂} (τ γ : ℕ) :
    MultiAirFedSlot Cluster Device → ℕ
  | .aIntra r i _ => r * (2 * τ + γ + 3) + 2 * i
  | .xiIntra r i _ _ | .errUIntra r i _ | .errDIntra r i _ _ => r * (2 * τ + γ + 3) + 2 * i + 1
  | .xiLocal r k _ _ => r * (2 * τ + γ + 3) + 2 * τ + k
  | .aInter r => r * (2 * τ + γ + 3) + 2 * τ + γ
  | .errUInter r => r * (2 * τ + γ + 3) + 2 * τ + γ + 1
  | .errDInter r _ _ => r * (2 * τ + γ + 3) + 2 * τ + γ + 2

/-- Indicator selecting active-device-set slots (`aIntra`, `aInter`) that are independent of
all stochastic gradient and channel-error draws. -/
@[expose]
def isActiveSetSlot {Cluster : Type u₁} {Device : Type u₂} :
    MultiAirFedSlot Cluster Device → Bool
  | .aIntra _ _ _ | .aInter _ => true
  | _ => false

section SlotAdaptivity
variable {Cluster : Type u₁} {Device : Type u₂} {Ω : Type*}
  {β : MultiAirFedSlot Cluster Device → Type*} [∀ s, MeasurableSpace (β s)]

/-- `f` depends measurably on a finite set of slots preceding timestamp `T` (plus optional
active-set slots when `allowActive = true`). -/
def AdaptedBefore {α : Type*} [MeasurableSpace α]
    (Z : ∀ s, Ω → β s) (τ γ T : ℕ) (allowActive : Bool) (f : Ω → α) : Prop :=
  ∃ S : Finset (MultiAirFedSlot Cluster Device),
    (∀ s ∈ S, slotTime τ γ s < T ∨ (allowActive = true ∧ isActiveSetSlot s = true)) ∧
    ∃ g : (∀ s : S, β s) → α, Measurable g ∧ ∀ ω, f ω = g (fun s ↦ Z s.1 ω)

/-- Any constant random variable is adapted before timestamp `T`. -/
theorem adaptedBefore_const {α : Type*} [MeasurableSpace α]
    (Z : ∀ s, Ω → β s) (τ γ T : ℕ) (allow : Bool) (c : α) :
    AdaptedBefore Z τ γ T allow (fun _ ↦ c) :=
  ⟨∅, by simp, fun _ ↦ c, measurable_const, fun _ ↦ rfl⟩

/-- Monotonicity of `AdaptedBefore` in timestamp `T` and active-set permission `allow`. -/
theorem adaptedBefore_mono {α : Type*} [MeasurableSpace α] {Z : ∀ s, Ω → β s}
    {τ γ T₁ T₂ : ℕ} {a₁ a₂ : Bool} (hT : T₁ ≤ T₂) (ha : a₁ = true → a₂ = true) {f : Ω → α}
    (hf : AdaptedBefore Z τ γ T₁ a₁ f) : AdaptedBefore Z τ γ T₂ a₂ f := by
  rcases hf with ⟨S, hS, g, hg, hfg⟩
  exact ⟨S, fun s hs ↦ (hS s hs).imp (fun hlt ↦ lt_of_lt_of_le hlt hT) fun ⟨h1, h2⟩ ↦ ⟨ha h1, h2⟩,
    g, hg, hfg⟩

/-- Any single slot `Z s` with `slotTime τ γ s < T` is adapted before `T`. -/
theorem adaptedBefore_slot_lt (Z : ∀ s, Ω → β s) {τ γ T : ℕ} (allow : Bool)
    {s : MultiAirFedSlot Cluster Device} (hs : slotTime τ γ s < T) :
    AdaptedBefore Z τ γ T allow (Z s) := by
  classical exact ⟨{s}, by simp [hs], fun p ↦ p ⟨s, Finset.mem_singleton_self s⟩,
    measurable_pi_apply (⟨s, Finset.mem_singleton_self s⟩ : ({s} : Finset _)), fun _ ↦ rfl⟩

/-- Any active-set slot (`isActiveSetSlot s = true`) is adapted when `allow = true`. -/
theorem adaptedBefore_active_slot (Z : ∀ s, Ω → β s) (τ γ T : ℕ)
    {s : MultiAirFedSlot Cluster Device} (hs : isActiveSetSlot s = true) :
    AdaptedBefore Z τ γ T true (Z s) := by
  classical exact ⟨{s}, by simp [hs], fun p ↦ p ⟨s, Finset.mem_singleton_self s⟩,
    measurable_pi_apply (⟨s, Finset.mem_singleton_self s⟩ : ({s} : Finset _)), fun _ ↦ rfl⟩

/-- Post-composition by a measurable unary map preserves `AdaptedBefore`. -/
theorem adaptedBefore_comp {α δ : Type*} [MeasurableSpace α] [MeasurableSpace δ]
    {Z : ∀ s, Ω → β s} {τ γ T : ℕ} {allow : Bool} {h : α → δ} (hh : Measurable h)
    {f : Ω → α} (hf : AdaptedBefore Z τ γ T allow f) :
    AdaptedBefore Z τ γ T allow (fun ω ↦ h (f ω)) := by
  rcases hf with ⟨S, hS, g, hg, hfg⟩
  exact ⟨S, hS, fun p ↦ h (g p), hh.comp hg, fun ω ↦ by simp [hfg ω]⟩

/-- Post-composition by a measurable binary map preserves `AdaptedBefore`. -/
theorem adaptedBefore_comp₂ {α₁ α₂ δ : Type*} [MeasurableSpace α₁] [MeasurableSpace α₂]
    [MeasurableSpace δ] {Z : ∀ s, Ω → β s} {τ γ T : ℕ} {allow : Bool} {h : α₁ → α₂ → δ}
    (hh : Measurable (Function.uncurry h)) {f₁ : Ω → α₁} {f₂ : Ω → α₂}
    (hf₁ : AdaptedBefore Z τ γ T allow f₁) (hf₂ : AdaptedBefore Z τ γ T allow f₂) :
    AdaptedBefore Z τ γ T allow (fun ω ↦ h (f₁ ω) (f₂ ω)) := by
  classical
  rcases hf₁ with ⟨S₁, hS₁, g₁, hg₁, hfg₁⟩; rcases hf₂ with ⟨S₂, hS₂, g₂, hg₂, hfg₂⟩
  refine ⟨S₁ ∪ S₂, fun s hs ↦ (Finset.mem_union.mp hs).elim (hS₁ s) (hS₂ s),
    fun p ↦ h (g₁ (Finset.restrict₂ Finset.subset_union_left p))
      (g₂ (Finset.restrict₂ Finset.subset_union_right p)),
    hh.comp ((hg₁.comp (Finset.measurable_restrict₂ _)).prodMk
      (hg₂.comp (Finset.measurable_restrict₂ _))),
    fun ω ↦ by dsimp only; rw [hfg₁ ω, hfg₂ ω]; rfl⟩

/-- A non-active slot at timestamp `≥ T` is excluded from the dependency set of any `f` adapted
before `T`. -/
theorem notMem_of_adaptedBefore {α : Type*} [MeasurableSpace α] {Z : ∀ s, Ω → β s}
    {τ γ T : ℕ} {allow : Bool} {s₀ : MultiAirFedSlot Cluster Device}
    (hs₀ : isActiveSetSlot s₀ = false) (hTs₀ : T ≤ slotTime τ γ s₀) {f : Ω → α}
    (hf : AdaptedBefore Z τ γ T allow f) :
    ∃ S : Finset (MultiAirFedSlot Cluster Device), s₀ ∉ S ∧
      ∃ g : (∀ s : S, β s) → α, Measurable g ∧ ∀ ω, f ω = g (fun s ↦ Z s.1 ω) := by
  rcases hf with ⟨S, hS, g, hg, hfg⟩; refine ⟨S, fun hmem ↦ ?_, g, hg, hfg⟩
  rcases hS s₀ hmem with hlt | ⟨_, hact⟩ <;> [omega; exact Bool.false_ne_true (hs₀ ▸ hact)]

/-- Square-integrable random vector in `EuclideanSpace ℝ (Fin d)` adapted strictly before `T`. -/
def RegVec {d : ℕ} [MeasurableSpace Ω] (P : Measure Ω) (Z : ∀ s, Ω → β s)
    (τ γ T : ℕ) (u : Ω → EuclideanSpace ℝ (Fin d)) : Prop :=
  AdaptedBefore Z τ γ T false u ∧ MemLp u 2 P

/-- Monotonicity of `RegVec` in timestamp `T`. -/
theorem regVec_mono {d : ℕ} [MeasurableSpace Ω] {P : Measure Ω} {Z : ∀ s, Ω → β s}
    {τ γ T₁ T₂ : ℕ} (hT : T₁ ≤ T₂) {u : Ω → EuclideanSpace ℝ (Fin d)}
    (hu : RegVec P Z τ γ T₁ u) : RegVec P Z τ γ T₂ u := ⟨adaptedBefore_mono hT id hu.1, hu.2⟩

/-- Pointwise sum preserves `RegVec`. -/
theorem regVec_add {d : ℕ} [MeasurableSpace Ω] {P : Measure Ω} {Z : ∀ s, Ω → β s}
    {τ γ T : ℕ} {u v : Ω → EuclideanSpace ℝ (Fin d)}
    (hu : RegVec P Z τ γ T u) (hv : RegVec P Z τ γ T v) :
    RegVec P Z τ γ T (fun ω ↦ u ω + v ω) :=
  ⟨adaptedBefore_comp₂ continuous_add.measurable hu.1 hv.1, hu.2.add hv.2⟩

/-- Constant-scaled difference `u - a • v` preserves `RegVec`. -/
theorem regVec_sub_smul {d : ℕ} [MeasurableSpace Ω] {P : Measure Ω} {Z : ∀ s, Ω → β s}
    {τ γ T : ℕ} {u v : Ω → EuclideanSpace ℝ (Fin d)} (a : ℝ)
    (hu : RegVec P Z τ γ T u) (hv : RegVec P Z τ γ T v) :
    RegVec P Z τ γ T (fun ω ↦ u ω - a • v ω) :=
  ⟨adaptedBefore_comp₂ continuous_sub.measurable hu.1
    (adaptedBefore_comp (continuous_const_smul a).measurable hv.1), hu.2.sub (hv.2.const_smul a)⟩

/-- Scaling by a bounded adapted scalar preserves `RegVec`. -/
theorem regVec_bdd_smul {d : ℕ} [MeasurableSpace Ω] {P : Measure Ω} {Z : ∀ s, Ω → β s}
    (hZ : ∀ s, Measurable (Z s)) {τ γ T : ℕ} {c : Ω → ℝ} (hc : AdaptedBefore Z τ γ T false c)
    {M : ℝ} (hcBdd : ∀ ω, |c ω| ≤ M) {u : Ω → EuclideanSpace ℝ (Fin d)}
    (hu : RegVec P Z τ γ T u) : RegVec P Z τ γ T (fun ω ↦ c ω • u ω) :=
  ⟨adaptedBefore_comp₂ continuous_smul.measurable hc hu.1,
    memLp_bdd_smul (by rcases hc with ⟨_, _, g, hg, hfg⟩; rw [show c = fun ω ↦ g (fun s ↦ Z s.1 ω)
      from funext hfg]; exact hg.comp (Measurable.of_eval fun s ↦ hZ s.1)) hcBdd hu.2⟩

/-- Finite sums preserve `RegVec`. -/
theorem regVec_sum {d : ℕ} {κ : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : ∀ s, Ω → β s} {τ γ T : ℕ} (I : Finset κ) {u : κ → Ω → EuclideanSpace ℝ (Fin d)}
    (hu : ∀ k ∈ I, RegVec P Z τ γ T (u k)) : RegVec P Z τ γ T (fun ω ↦ ∑ k ∈ I, u k ω) := by
  classical induction I using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact ⟨adaptedBefore_const Z τ γ T false 0, MemLp.zero⟩
  | @insert a I ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact regVec_add (hu a (Finset.mem_insert_self a I))
      (ih fun k hk ↦ hu k (Finset.mem_insert_of_mem hk))

/-- Extract chronological adaptivity from `RegVec`. -/
theorem RegVec.adaptedBefore {d : ℕ} [MeasurableSpace Ω] {P : Measure Ω} {Z : ∀ s, Ω → β s}
    {τ γ T : ℕ} {u : Ω → EuclideanSpace ℝ (Fin d)} (hu : RegVec P Z τ γ T u) :
    AdaptedBefore Z τ γ T false u := hu.1

/-- Extract `L²` integrability from `RegVec`. -/
theorem RegVec.memLp {d : ℕ} [MeasurableSpace Ω] {P : Measure Ω} {Z : ∀ s, Ω → β s}
    {τ γ T : ℕ} {u : Ω → EuclideanSpace ℝ (Fin d)} (hu : RegVec P Z τ γ T u) :
    MemLp u 2 P := hu.2

/-- Dot-notation monotonicity of `AdaptedBefore`. -/
theorem AdaptedBefore.mono {α : Type*} [MeasurableSpace α] {Z : ∀ s, Ω → β s}
    {τ γ T₁ T₂ : ℕ} {a₁ a₂ : Bool} {f : Ω → α} (hf : AdaptedBefore Z τ γ T₁ a₁ f)
    (hT : T₁ ≤ T₂) (ha : a₁ = true → a₂ = true) : AdaptedBefore Z τ γ T₂ a₂ f :=
  adaptedBefore_mono hT ha hf

/-- Lift `AdaptedBefore ... false` to `AdaptedBefore ... true`. -/
theorem AdaptedBefore.allowTrue {α : Type*} [MeasurableSpace α] {Z : ∀ s, Ω → β s}
    {τ γ T : ℕ} {f : Ω → α} (hf : AdaptedBefore Z τ γ T false f) :
    AdaptedBefore Z τ γ T true f :=
  hf.mono le_rfl (fun h ↦ False.elim (Bool.false_ne_true h))

/-- Finite sums in `EuclideanSpace ℝ (Fin d)` preserve `AdaptedBefore`. -/
theorem adaptedBefore_finset_sum {d : ℕ} {κ : Type*} {Z : ∀ s, Ω → β s}
    {τ γ T : ℕ} {allow : Bool} (I : Finset κ) {u : κ → Ω → EuclideanSpace ℝ (Fin d)}
    (hu : ∀ k ∈ I, AdaptedBefore Z τ γ T allow (u k)) :
    AdaptedBefore Z τ γ T allow (fun ω ↦ ∑ k ∈ I, u k ω) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact adaptedBefore_const Z τ γ T allow 0
  | @insert a I ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact adaptedBefore_comp₂ continuous_add.measurable (hu a (Finset.mem_insert_self a I))
      (ih fun k hk ↦ hu k (Finset.mem_insert_of_mem hk))

end SlotAdaptivity

/-! ### Trajectory Stages, Slot Noise Kernels, and Master Orthogonality Bound -/

section StochasticBridges
variable {d : ℕ} {Cluster : Type u₁} {Device : Type u₂} {Ξ : Type u₃} {Ω : Type*}
  (C : Finset Cluster) (μ : ℝ) (τ γ : ℕ)
  (gradF : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (gLoc : Cluster → Device → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
  (AIntra : ℕ → ℕ → Cluster → Ω → Finset Device) (AInter : ℕ → Cluster → Ω → Finset Device)
  (ξIntra ξLocal : ℕ → ℕ → Cluster → Device → Ω → Ξ)
  (εuIntra : ℕ → ℕ → Cluster → Ω → EuclideanSpace ℝ (Fin d))
  (εdIntra : ℕ → ℕ → Cluster → Device → Ω → EuclideanSpace ℝ (Fin d))
  (εuInter : ℕ → Ω → EuclideanSpace ℝ (Fin d))
  (εdInter : ℕ → Cluster → Device → Ω → EuclideanSpace ℝ (Fin d))
  (wInit : EuclideanSpace ℝ (Fin d))

/-- Sample-wise intra-cluster iterate `i` during global round `r` of `stochasticMultiAirFed`. -/
@[expose]
noncomputable def trajIntra (r i : ℕ) (x : Cluster) (y : Device) (ω : Ω) :
    EuclideanSpace ℝ (Fin d) :=
  noisyIntraIter μ (fun j x' ↦ AIntra r j x' ω)
    (fun j x' y' v ↦ gLoc x' y' v (ξIntra r j x' y' ω))
    (fun j x' ↦ εuIntra r j x' ω) (fun j x' y' ↦ εdIntra r j x' y' ω)
    (fun x' y' ↦ stochasticMultiAirFed C μ τ γ gLoc AIntra AInter ξIntra ξLocal
      εuIntra εdIntra εuInter εdInter wInit r x' y' ω) i x y

/-- Sample-wise local SGD iterate `k` during global round `r` of `stochasticMultiAirFed`. -/
@[expose]
noncomputable def trajLocal (r k : ℕ) (x : Cluster) (y : Device) (ω : Ω) :
    EuclideanSpace ℝ (Fin d) :=
  localDescentIter μ (fun m v ↦ gLoc x y v (ξLocal r m x y ω))
    (trajIntra C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter
      εdInter wInit r τ x y ω) k

/-- Pre-downlink global aggregate at the end of global round `r` before adding `εdInter r`. -/
@[expose]
noncomputable def trajPreRef (r : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  coreModelAvg C (fun x ↦ AInter r x ω)
    (fun x ↦ edgeModelAvg (AInter r x ω) (fun y ↦ trajLocal C μ τ γ gLoc AIntra AInter
      ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit r γ x y ω)) +
    (totalActiveDevices C (fun x ↦ AInter r x ω) : ℝ)⁻¹ • εuInter r ω

/-- Iterate vector evaluated at slot `s` for stochastic gradient slots. -/
@[expose]
noncomputable def slotIterVec :
    MultiAirFedSlot Cluster Device → Ω → EuclideanSpace ℝ (Fin d)
  | .xiIntra r i x y => trajIntra C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra
      εuInter εdInter wInit r i x y
  | .xiLocal r k x y => trajLocal C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra
      εuInter εdInter wInit r k x y
  | _ => fun _ ↦ 0

/-- Centered noise kernel mapping `(iterate, slot draw)` to the zero-mean noise vector. -/
@[expose]
noncomputable def slotNoiseKernel :
    (s : MultiAirFedSlot Cluster Device) → EuclideanSpace ℝ (Fin d) →
      MultiAirFedSlotCodomain d Cluster Device Ξ s → EuclideanSpace ℝ (Fin d)
  | .xiIntra _ _ x y | .xiLocal _ _ x y => fun v b ↦ gLoc x y v b.down - gradF v
  | .errUIntra _ _ _ | .errDIntra _ _ _ _ | .errUInter _ | .errDInter _ _ _ => fun _ b ↦ b.down
  | .aIntra _ _ _ | .aInter _ => fun _ _ ↦ 0

/-- Realized zero-mean noise vector at primitive slot `s` along the `stochasticMultiAirFed`
trajectory. -/
@[expose]
noncomputable def slotNoiseVal (s : MultiAirFedSlot Cluster Device) (ω : Ω) :
    EuclideanSpace ℝ (Fin d) :=
  slotNoiseKernel gradF gLoc s
    (slotIterVec C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter
      εdInter wInit s ω)
    (multiAirFedPrimitiveDraw AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter s ω)

/-- Second-moment variance bound associated with each slot type. -/
@[expose]
noncomputable def slotVarBound (σ B vuo vdo vu vd : ℝ) :
    MultiAirFedSlot Cluster Device → ℝ
  | .xiIntra _ _ _ _ | .xiLocal _ _ _ _ => σ ^ 2 / B
  | .errUIntra _ _ _ => vuo | .errDIntra _ _ _ _ => vdo
  | .errUInter _ => vu | .errDInter _ _ _ => vd
  | _ => 0

section WithHypotheses
variable [MeasurableSpace Ξ] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {L σ B vuo vdo vu vd : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
  {μΞ : Cluster → Device → Measure Ξ}
  (hLip : TauCeti.HasLipschitzGrad L F gradF)
  (hgMeas : ∀ x y, Measurable (Function.uncurry (gLoc x y)))
  (hind : iIndepFun (multiAirFedPrimitiveDraw AIntra AInter ξIntra ξLocal
    εuIntra εdIntra εuInter εdInter) P)
  (hMeas : ∀ s, Measurable (multiAirFedPrimitiveDraw AIntra AInter ξIntra ξLocal
    εuIntra εdIntra εuInter εdInter s))
  (hB : 0 < B) (hVuo : 0 ≤ vuo) (hVdo : 0 ≤ vdo) (hVu : 0 ≤ vu) (hVd : 0 ≤ vd)
  (hξIntra : ∀ r i x y, P.map (ξIntra r i x y) = μΞ x y)
  (hξLocal : ∀ r k x y, P.map (ξLocal r k x y) = μΞ x y)
  (hgLp : ∀ x y w, MemLp (gLoc x y w) 2 (μΞ x y))
  (hgMean : ∀ x y w, ∫ z, gLoc x y w z ∂(μΞ x y) = gradF w)
  (hgVar : ∀ x y w, ∫ z, ‖gLoc x y w z - gradF w‖ ^ 2 ∂(μΞ x y) ≤ σ ^ 2 / B)
  (hErrUIntra : ∀ r i x, MemLp (εuIntra r i x) 2 P ∧ ∫ ω, εuIntra r i x ω ∂P = 0 ∧
    ∫ ω, ‖εuIntra r i x ω‖ ^ 2 ∂P ≤ vuo)
  (hErrDIntra : ∀ r i x y, MemLp (εdIntra r i x y) 2 P ∧ ∫ ω, εdIntra r i x y ω ∂P = 0 ∧
    ∫ ω, ‖εdIntra r i x y ω‖ ^ 2 ∂P ≤ vdo)
  (hErrUInter : ∀ r, MemLp (εuInter r) 2 P ∧ ∫ ω, εuInter r ω ∂P = 0 ∧
    ∫ ω, ‖εuInter r ω‖ ^ 2 ∂P ≤ vu)
  (hErrDInter : ∀ r x y, MemLp (εdInter r x y) 2 P ∧ ∫ ω, εdInter r x y ω ∂P = 0 ∧
    ∫ ω, ‖εdInter r x y ω‖ ^ 2 ∂P ≤ vd)

include hLip hgMeas in
private theorem slotNoiseKernel_measurable (s : MultiAirFedSlot Cluster Device) :
    Measurable (Function.uncurry (slotNoiseKernel gradF gLoc s)) := by
  cases s <;> simp only [slotNoiseKernel]
  all_goals first
    | exact measurable_const | exact measurable_down.comp measurable_snd
    | exact ((hgMeas _ _).comp (measurable_fst.prodMk (measurable_down.comp measurable_snd))).sub
        (hLip.continuous_grad.measurable.comp measurable_fst)

include hgMeas hMeas hB hVuo hVdo hVu hVd hξIntra hξLocal hgLp hgMean hgVar
  hErrUIntra hErrDIntra hErrUInter hErrDInter in
private theorem slotNoiseKernel_props {s : MultiAirFedSlot Cluster Device}
    (hs : isActiveSetSlot s = false) :
    let Z := multiAirFedPrimitiveDraw AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter
    let η := slotNoiseKernel gradF gLoc s
    0 ≤ slotVarBound σ B vuo vdo vu vd s ∧ (∀ v, MemLp (η v) 2 (P.map (Z s))) ∧
      (∀ v, Integrable (η v) (P.map (Z s))) ∧ (∀ v, ∫ b, η v b ∂(P.map (Z s)) = 0) ∧
      (∀ v, ∫ b, ‖η v b‖ ^ 2 ∂(P.map (Z s)) ≤ slotVarBound σ B vuo vdo vu vd s) := by
  have hG : ∀ x y {ξf : Ω → Ξ} (hMξ : Measurable (fun ω ↦ ULift.up.{max u₁ u₂} (ξf ω)))
      (hLaw : P.map ξf = μΞ x y), 0 ≤ σ ^ 2 / B ∧
        (∀ v, MemLp (fun b : ULift.{max u₁ u₂} Ξ ↦ gLoc x y v b.down - gradF v) 2
          (P.map fun ω ↦ ULift.up (ξf ω))) ∧
        (∀ v, Integrable (fun b : ULift.{max u₁ u₂} Ξ ↦ gLoc x y v b.down - gradF v)
          (P.map fun ω ↦ ULift.up (ξf ω))) ∧
        (∀ v, ∫ b : ULift.{max u₁ u₂} Ξ, (gLoc x y v b.down - gradF v)
          ∂(P.map fun ω ↦ ULift.up (ξf ω)) = 0) ∧
        (∀ v, ∫ b : ULift.{max u₁ u₂} Ξ, ‖gLoc x y v b.down - gradF v‖ ^ 2
          ∂(P.map fun ω ↦ ULift.up (ξf ω)) ≤ σ ^ 2 / B) := by
    intro x y ξf hMξ hLaw
    have hMap : (P.map fun ω ↦ ULift.up.{max u₁ u₂} (ξf ω)).map ULift.down = μΞ x y := by
      rw [Measure.map_map measurable_down hMξ]; exact hLaw
    have : IsProbabilityMeasure (P.map fun ω ↦ ULift.up.{max u₁ u₂} (ξf ω)) :=
      (Measure.isProbabilityMeasure_map_iff hMξ.aemeasurable).mpr inferInstance
    have : IsProbabilityMeasure (μΞ x y) :=
      hMap ▸ (Measure.isProbabilityMeasure_map_iff measurable_down.aemeasurable).mpr inferInstance
    have hM : ∀ v, Measurable (fun z : Ξ ↦ gLoc x y v z - gradF v) := fun v ↦
      ((hgMeas x y).comp (measurable_const.prodMk measurable_id)).sub measurable_const
    have hLp : ∀ v, MemLp (fun b : ULift.{max u₁ u₂} Ξ ↦ gLoc x y v b.down - gradF v) 2
        (P.map fun ω ↦ ULift.up (ξf ω)) := fun v ↦
      (memLp_map_measure_iff (hM v).aestronglyMeasurable measurable_down.aemeasurable).mp
        (hMap.symm ▸ (hgLp x y v).sub (memLp_const (gradF v)))
    refine ⟨div_nonneg (sq_nonneg σ) hB.le, hLp, fun v ↦ (hLp v).integrable one_le_two,
      fun v ↦ ?_, fun v ↦ ?_⟩
    · rw [← integral_map measurable_down.aemeasurable (hM v).aestronglyMeasurable, hMap,
        integral_sub ((hgLp x y v).integrable one_le_two) (integrable_const _), hgMean x y v,
        integral_const, probReal_univ, one_smul, sub_self]
    · rw [← integral_map measurable_down.aemeasurable
        ((hM v).norm.pow_const 2).aestronglyMeasurable, hMap]; exact hgVar x y v
  have hE : ∀ {εf : Ω → EuclideanSpace ℝ (Fin d)} {V : ℝ}
      (hMε : Measurable (fun ω ↦ ULift.up.{max u₁ u₂ u₃} (εf ω))) (hV : 0 ≤ V)
      (h : MemLp εf 2 P ∧ ∫ ω, εf ω ∂P = 0 ∧ ∫ ω, ‖εf ω‖ ^ 2 ∂P ≤ V), 0 ≤ V ∧
        (∀ _v : EuclideanSpace ℝ (Fin d), MemLp
          (fun b : ULift.{max u₁ u₂ u₃} (EuclideanSpace ℝ (Fin d)) ↦ b.down) 2
          (P.map fun ω ↦ ULift.up (εf ω))) ∧
        (∀ _v : EuclideanSpace ℝ (Fin d), Integrable
          (fun b : ULift.{max u₁ u₂ u₃} (EuclideanSpace ℝ (Fin d)) ↦ b.down)
          (P.map fun ω ↦ ULift.up (εf ω))) ∧
        (∀ _v : EuclideanSpace ℝ (Fin d), ∫ b : ULift.{max u₁ u₂ u₃} (EuclideanSpace ℝ (Fin d)),
          b.down ∂(P.map fun ω ↦ ULift.up (εf ω)) = 0) ∧
        (∀ _v : EuclideanSpace ℝ (Fin d), ∫ b : ULift.{max u₁ u₂ u₃} (EuclideanSpace ℝ (Fin d)),
          ‖b.down‖ ^ 2 ∂(P.map fun ω ↦ ULift.up (εf ω)) ≤ V) := by
    intro εf V hMε hV ⟨hLp, hZ0, hVar⟩
    have hDLp : MemLp (fun b : ULift.{max u₁ u₂ u₃} (EuclideanSpace ℝ (Fin d)) ↦ b.down) 2
        (P.map fun ω ↦ ULift.up (εf ω)) :=
      (memLp_map_measure_iff measurable_down.aestronglyMeasurable hMε.aemeasurable).mpr hLp
    refine ⟨hV, fun _ ↦ hDLp, fun _ ↦ hDLp.integrable one_le_two,
      fun _ ↦ (integral_map hMε.aemeasurable measurable_down.aestronglyMeasurable).trans hZ0,
      fun _ ↦ (integral_map hMε.aemeasurable
        (measurable_down.norm.pow_const 2).aestronglyMeasurable).trans_le hVar⟩
  cases s with
  | aIntra _ _ _ | aInter _ => simp [isActiveSetSlot] at hs
  | xiIntra r i x y => exact hG x y (hMeas (.xiIntra r i x y)) (hξIntra r i x y)
  | xiLocal r k x y => exact hG x y (hMeas (.xiLocal r k x y)) (hξLocal r k x y)
  | errUIntra r i x => exact hE (hMeas (.errUIntra r i x)) hVuo (hErrUIntra r i x)
  | errDIntra r i x y => exact hE (hMeas (.errDIntra r i x y)) hVdo (hErrDIntra r i x y)
  | errUInter r => exact hE (hMeas (.errUInter r)) hVu (hErrUInter r)
  | errDInter r x y => exact hE (hMeas (.errDInter r x y)) hVd (hErrDInter r x y)

include hLip hgMeas hind hMeas hB hVuo hVdo hVu hVd hξIntra hξLocal hgLp hgMean hgVar
  hErrUIntra hErrDIntra hErrUInter hErrDInter in
private theorem single_slot_noise_props {s : MultiAirFedSlot Cluster Device}
    (hs : isActiveSetSlot s = false)
    (hIter : AdaptedBefore (multiAirFedPrimitiveDraw AIntra AInter ξIntra ξLocal
      εuIntra εdIntra εuInter εdInter) τ γ (slotTime τ γ s) false
      (slotIterVec C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter
        εdInter wInit s))
    {c : Ω → ℝ}
    (hc : AdaptedBefore (multiAirFedPrimitiveDraw AIntra AInter ξIntra ξLocal
      εuIntra εdIntra εuInter εdInter) τ γ (slotTime τ γ s) true c)
    {M : ℝ} (hcBdd : ∀ ω, |c ω| ≤ M)
    {φ : Ω → EuclideanSpace ℝ (Fin d)} (hφLp : MemLp φ 2 P)
    (hφDep : ∃ Sφ : Finset (MultiAirFedSlot Cluster Device), s ∉ Sφ ∧
      ∃ φ₁ : (∀ q : Sφ, MultiAirFedSlotCodomain d Cluster Device Ξ q.1) →
        EuclideanSpace ℝ (Fin d), Measurable φ₁ ∧
      ∀ ω, φ ω = φ₁ (fun q : Sφ ↦ multiAirFedPrimitiveDraw AIntra AInter ξIntra ξLocal
        εuIntra εdIntra εuInter εdInter q.1 ω)) :
    let nv := slotNoiseVal C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra
      εdIntra εuInter εdInter wInit
    MemLp (fun ω ↦ c ω • nv s ω) 2 P ∧
      ∫ ω, ‖c ω • nv s ω‖ ^ 2 ∂P ≤ slotVarBound σ B vuo vdo vu vd s * ∫ ω, (c ω) ^ 2 ∂P ∧
      ∫ ω, ⟪φ ω, c ω • nv s ω⟫ ∂P = 0 := by
  classical
  intro nv; have _instΩ := nonempty_of_isProbabilityMeasure P
  let Z := multiAirFedPrimitiveDraw (d := d) (Ξ := Ξ) AIntra AInter ξIntra ξLocal εuIntra εdIntra
    εuInter εdInter
  rcases slotNoiseKernel_props gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter
    εdInter (hB := hB) (hVuo := hVuo) (hVdo := hVdo) (hVu := hVu) (hVd := hVd)
    hgMeas hMeas hξIntra hξLocal hgLp hgMean hgVar hErrUIntra hErrDIntra hErrUInter hErrDInter
    hs with ⟨hV, hηLp, hηInt, hηZero, hηVar⟩
  rcases notMem_of_adaptedBefore hs le_rfl hIter with ⟨Su, hsSu, u₀, hu₀, hfu₀⟩
  rcases notMem_of_adaptedBefore hs le_rfl hc with ⟨Sc, hsSc, g₀, hg₀, hfg₀⟩
  rcases hφDep with ⟨Sφ, hsSφ, φ₀, hφ₀, hfφ₀⟩
  let S := Su ∪ Sc ∪ Sφ
  have hsS : s ∉ S := by simp [S, hsSu, hsSc, hsSφ]
  let u₁ := u₀ ∘ Finset.restrict₂ (π := MultiAirFedSlotCodomain d Cluster Device Ξ)
    (Finset.subset_union_left.trans (Finset.subset_union_left : Su ∪ Sc ⊆ S))
  let g₁ := fun a : ∀ q : S, MultiAirFedSlotCodomain d Cluster Device Ξ q.1 ↦
    max (-M) (min M (g₀ (Finset.restrict₂
      (Finset.subset_union_right.trans (Finset.subset_union_left : Su ∪ Sc ⊆ S)) a)))
  let φ₁ := φ₀ ∘ Finset.restrict₂ (Finset.subset_union_right : Sφ ⊆ S)
  have hg₁Meas : Measurable g₁ := measurable_const.max (measurable_const.min
    (hg₀.comp (Finset.measurable_restrict₂ _)))
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hcBdd (Classical.arbitrary Ω))
  have hg₁Bdd : ∀ a, |g₁ a| ≤ M := fun a ↦ abs_le.mpr
    ⟨le_max_left (-M) _, max_le (by linarith) (min_le_left M _)⟩
  have hg₁Eq : ∀ ω, g₁ (fun q : S ↦ Z q.1 ω) = c ω := fun ω ↦ by
    have hb := abs_le.mp (hcBdd ω); dsimp only [g₁]
    change max (-M) (min M (g₀ fun s ↦ Z s.1 ω)) = c ω
    rw [← hfg₀ ω, min_eq_right hb.2, max_eq_right hb.1]
  let X : Ω → ∀ q : S, MultiAirFedSlotCodomain d Cluster Device Ξ q.1 := fun ω q ↦ Z q.1 ω
  have hInd : IndepFun X (Z s) P := by
    simpa [X, Function.comp_def] using (hind.indepFun_finset S {s}
      (Finset.disjoint_singleton_right.mpr hsS) hMeas).comp measurable_id
      (measurable_pi_apply (a := ⟨s, Finset.mem_singleton_self s⟩))
  have hη₁Meas : Measurable (Function.uncurry
      fun (a : ∀ q : S, MultiAirFedSlotCodomain d Cluster Device Ξ q.1)
        (b : MultiAirFedSlotCodomain d Cluster Device Ξ s) ↦
        slotNoiseKernel gradF gLoc s (u₁ a) b) :=
    (slotNoiseKernel_measurable gradF gLoc hLip hgMeas s).comp
      (((hu₀.comp (Finset.measurable_restrict₂ _)).comp measurable_fst).prodMk measurable_snd)
  have hTermPt : ∀ ω, c ω • nv s ω =
      g₁ (X ω) • slotNoiseKernel gradF gLoc s (u₁ (X ω)) (Z s ω) := fun ω ↦ by
    dsimp only [X, nv, slotNoiseVal, Z, u₁, Function.comp_def]; rw [hfu₀ ω, hg₁Eq ω]; rfl
  have hφLp' : MemLp (fun ω ↦ φ₁ (X ω)) 2 P := by
    convert hφLp using 1; funext ω; dsimp only [φ₁, X, Function.comp_def]; exact (hfφ₀ ω).symm
  have hRes := fresh_noise_memLp_var_and_orth (Measurable.of_eval fun q : S ↦ hMeas q.1)
    (hMeas s) hInd hg₁Meas hg₁Bdd hη₁Meas hV (fun a ↦ hηLp (u₁ a)) (fun a ↦ hηInt (u₁ a))
    (fun a ↦ hηZero (u₁ a)) (fun a ↦ hηVar (u₁ a)) (hφ₀.comp (Finset.measurable_restrict₂ _))
    hφLp'
  refine ⟨(funext hTermPt) ▸ hRes.1, ?_, ?_⟩
  · have hNormEq : (fun ω ↦ ‖c ω • nv s ω‖ ^ 2) = fun ω ↦
        ‖g₁ (X ω) • slotNoiseKernel gradF gLoc s (u₁ (X ω)) (Z s ω)‖ ^ 2 := funext fun ω ↦ by
      rw [hTermPt ω]
    have hCEq : (fun ω ↦ (c ω) ^ 2) = fun ω ↦ (g₁ (X ω)) ^ 2 := funext fun ω ↦
      congrArg (· ^ 2) (hg₁Eq ω).symm
    simpa [hNormEq, hCEq] using hRes.2.1
  · have hInnerEq : (fun ω ↦ ⟪φ ω, c ω • nv s ω⟫) = fun ω ↦
        ⟪(φ₀ ∘ Finset.restrict₂ (Finset.subset_union_right : Sφ ⊆ S)) (X ω),
          g₁ (X ω) • slotNoiseKernel gradF gLoc s (u₁ (X ω)) (Z s ω)⟫ :=
        funext fun ω ↦ by rw [hfφ₀ ω, hTermPt ω]; rfl
    simpa [hInnerEq] using hRes.2.2

include hLip hgMeas hind hMeas hB hVuo hVdo hVu hVd hξIntra hξLocal hgLp hgMean hgVar
  hErrUIntra hErrDIntra hErrUInter hErrDInter in
/-- Master `L²` bound and orthogonality theorem for finite weighted sums over noise slots with
chronologically adapted scalar weights. -/
theorem weighted_slot_noise_sum_bound
    (I : Finset (MultiAirFedSlot Cluster Device)) (hIAct : ∀ s ∈ I, isActiveSetSlot s = false)
    (hIIter : ∀ s ∈ I, AdaptedBefore (multiAirFedPrimitiveDraw AIntra AInter ξIntra ξLocal
      εuIntra εdIntra εuInter εdInter) τ γ (slotTime τ γ s) false
      (slotIterVec C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter
        εdInter wInit s))
    (c : MultiAirFedSlot Cluster Device → Ω → ℝ)
    (hc : ∀ s ∈ I, AdaptedBefore (multiAirFedPrimitiveDraw AIntra AInter ξIntra ξLocal
      εuIntra εdIntra εuInter εdInter) τ γ (slotTime τ γ s) true (c s))
    {M : ℝ} (hcBdd : ∀ s ∈ I, ∀ ω, |c s ω| ≤ M) :
    let Z := multiAirFedPrimitiveDraw (d := d) (Ξ := Ξ) AIntra AInter ξIntra ξLocal εuIntra
      εdIntra εuInter εdInter
    let nv := slotNoiseVal C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra
      εdIntra εuInter εdInter wInit
    MemLp (fun ω ↦ ∑ s ∈ I, c s ω • nv s ω) 2 P ∧
      ∫ ω, ‖∑ s ∈ I, c s ω • nv s ω‖ ^ 2 ∂P ≤
        ∑ s ∈ I, slotVarBound σ B vuo vdo vu vd s * ∫ ω, (c s ω) ^ 2 ∂P ∧
      (∀ {φ : Ω → EuclideanSpace ℝ (Fin d)}, MemLp φ 2 P →
        (∀ s ∈ I, ∃ Sφ : Finset (MultiAirFedSlot Cluster Device), s ∉ Sφ ∧
          ∃ φ₁ : (∀ q : Sφ, MultiAirFedSlotCodomain d Cluster Device Ξ q.1) →
            EuclideanSpace ℝ (Fin d), Measurable φ₁ ∧ ∀ ω, φ ω = φ₁ (fun q : Sφ ↦ Z q.1 ω)) →
        ∫ ω, ⟪φ ω, ∑ s ∈ I, c s ω • nv s ω⟫ ∂P = 0) := by
  classical
  intro Z nv
  have hBase := fun s (hs : s ∈ I) ↦ single_slot_noise_props C μ τ γ gradF gLoc AIntra AInter
    ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit hLip hgMeas hind hMeas hB hVuo hVdo hVu
    hVd hξIntra hξLocal hgLp hgMean hgVar hErrUIntra hErrDIntra hErrUInter hErrDInter
    (hIAct s hs) (hIIter s hs) (hc s hs) (hcBdd s hs) MemLp.zero
    ⟨∅, by simp, fun _ ↦ 0, measurable_const, fun _ ↦ rfl⟩
  have hNotMem : ∀ s₁ ∈ I, ∀ s₂ ∈ I, s₁ ≠ s₂ → slotTime τ γ s₁ ≤ slotTime τ γ s₂ →
      ∃ S₁ : Finset (MultiAirFedSlot Cluster Device), s₂ ∉ S₁ ∧
        ∃ g₁ : (∀ q : S₁, MultiAirFedSlotCodomain d Cluster Device Ξ q.1) →
          EuclideanSpace ℝ (Fin d), Measurable g₁ ∧
        ∀ ω, c s₁ ω • nv s₁ ω = g₁ (fun q : S₁ ↦ Z q.1 ω) := by
    intro s₁ hs₁ s₂ hs₂ hne hle
    rcases notMem_of_adaptedBefore (hIAct s₂ hs₂) hle (hc s₁ hs₁)
      with ⟨Sc₁, hs₂Sc₁, gC, hgC, hC⟩
    rcases notMem_of_adaptedBefore (hIAct s₂ hs₂) hle (hIIter s₁ hs₁)
      with ⟨Su₁, hs₂Su₁, gU, hgU, hU⟩
    refine ⟨Sc₁ ∪ (Su₁ ∪ {s₁}), by simp [hs₂Sc₁, hs₂Su₁, Ne.symm hne],
      fun p ↦ gC (Finset.restrict₂ Finset.subset_union_left p) •
        slotNoiseKernel gradF gLoc s₁
          (gU (Finset.restrict₂ (Finset.subset_union_left.trans Finset.subset_union_right) p))
          (p ⟨s₁, Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_singleton_self s₁))⟩),
      (hgC.comp (Finset.measurable_restrict₂ _)).smul
        ((slotNoiseKernel_measurable gradF gLoc hLip hgMeas s₁).comp
          ((hgU.comp (Finset.measurable_restrict₂ _)).prodMk (measurable_pi_apply _))),
      fun ω ↦ by dsimp only [nv, slotNoiseVal]; rw [hC ω, hU ω]; rfl⟩
  have hOrth : ∀ s₁ ∈ I, ∀ s₂ ∈ I, s₁ ≠ s₂ →
      ∫ ω, ⟪c s₁ ω • nv s₁ ω, c s₂ ω • nv s₂ ω⟫ ∂P = 0 := by
    intro s₁ hs₁ s₂ hs₂ hne
    rcases le_total (slotTime τ γ s₁) (slotTime τ γ s₂) with hle | hle
    · exact (single_slot_noise_props C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra
        εdIntra εuInter εdInter wInit hLip hgMeas hind hMeas hB hVuo hVdo hVu hVd hξIntra hξLocal
        hgLp hgMean hgVar hErrUIntra hErrDIntra hErrUInter hErrDInter (hIAct s₂ hs₂)
        (hIIter s₂ hs₂) (hc s₂ hs₂) (hcBdd s₂ hs₂) (hBase s₁ hs₁).1
        (hNotMem s₁ hs₁ s₂ hs₂ hne hle)).2.2
    · rw [show (fun ω ↦ ⟪c s₁ ω • nv s₁ ω, c s₂ ω • nv s₂ ω⟫) =
          fun ω ↦ ⟪c s₂ ω • nv s₂ ω, c s₁ ω • nv s₁ ω⟫ from funext fun ω ↦ real_inner_comm _ _]
      exact (single_slot_noise_props C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra
        εdIntra εuInter εdInter wInit hLip hgMeas hind hMeas hB hVuo hVdo hVu hVd hξIntra hξLocal
        hgLp hgMean hgVar hErrUIntra hErrDIntra hErrUInter hErrDInter (hIAct s₁ hs₁)
        (hIIter s₁ hs₁) (hc s₁ hs₁) (hcBdd s₁ hs₁) (hBase s₂ hs₂).1
        (hNotMem s₂ hs₂ s₁ hs₁ hne.symm hle)).2.2
  rcases memLp_and_integral_norm_sq_sum_of_orth I (fun s hs ↦ (hBase s hs).1) hOrth with
    ⟨hSumLp, hSumEq⟩
  refine ⟨hSumLp, hSumEq ▸ Finset.sum_le_sum fun s hs ↦ (hBase s hs).2.1, fun hφLp hφNM ↦ ?_⟩
  simp_rw [inner_sum]; rw [integral_finsetSum I fun s hs ↦ hφLp.integrable_inner (hBase s hs).1]
  exact Finset.sum_eq_zero fun s hs ↦ (single_slot_noise_props C μ τ γ gradF gLoc AIntra AInter
    ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit hLip hgMeas hind hMeas hB hVuo hVdo hVu
    hVd hξIntra hξLocal hgLp hgMean hgVar hErrUIntra hErrDIntra hErrUInter hErrDInter
    (hIAct s hs) (hIIter s hs) (hc s hs) (hcBdd s hs) hφLp (hφNM s hs)).2.2

include hLip hgMeas hind hMeas hB hVuo hVdo hVu hVd hξIntra hξLocal hgLp hgMean hgVar
  hErrUIntra hErrDIntra hErrUInter hErrDInter in
/-- Recursive `RegVec` regularity (`AdaptedBefore` + `MemLp · 2 P`) for all global, intra-cluster,
local, and pre-downlink iterates in round `r`. -/
theorem trajectory_regularity [Finite Cluster] [Finite Device] (r : ℕ) :
    let Z := multiAirFedPrimitiveDraw (d := d) (Ξ := Ξ) AIntra AInter ξIntra ξLocal εuIntra
      εdIntra εuInter εdInter
    let w := stochasticMultiAirFed C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra
      εdIntra εuInter εdInter wInit
    let wIntra := trajIntra C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra
      εuInter εdInter wInit
    let wLoc := trajLocal C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra
      εuInter εdInter wInit
    let wPre := trajPreRef C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra
      εuInter εdInter wInit
    (∀ x y, RegVec P Z τ γ (r * (2 * τ + γ + 3)) (w r x y)) ∧
    (∀ i ≤ τ, ∀ x y, RegVec P Z τ γ (r * (2 * τ + γ + 3) + 2 * i) (wIntra r i x y)) ∧
    (∀ k ≤ γ, ∀ x y, RegVec P Z τ γ (r * (2 * τ + γ + 3) + 2 * τ + k) (wLoc r k x y)) ∧
    RegVec P Z τ γ (r * (2 * τ + γ + 3) + 2 * τ + γ + 2) (wPre r) := by
  classical let _instC := Fintype.ofFinite Cluster; let _instD := Fintype.ofFinite Device
  intro Z w wIntra wLoc wPre
  have hGLoc : ∀ {T : ℕ} (s : MultiAirFedSlot Cluster Device) (x : Cluster) (y : Device)
      (ξf : Ω → Ξ), isActiveSetSlot s = false → slotTime τ γ s < T →
      AdaptedBefore Z τ γ T false ξf →
      RegVec P Z τ γ (slotTime τ γ s)
        (slotIterVec C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter
          εdInter wInit s) →
      (∀ ω, slotNoiseVal C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra
        εuInter εdInter wInit s ω =
        gLoc x y (slotIterVec C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra
          εuInter εdInter wInit s ω) (ξf ω) - gradF (slotIterVec C μ τ γ gLoc AIntra
          AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit s ω)) →
      RegVec P Z τ γ T (fun ω ↦ gLoc x y (slotIterVec C μ τ γ gLoc AIntra AInter ξIntra
        ξLocal εuIntra εdIntra εuInter εdInter wInit s ω) (ξf ω)) := by
    intro T s x y ξf hs hTs hξAd hu hnv
    have hNLp : MemLp (slotNoiseVal C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra
        εdIntra εuInter εdInter wInit s) 2 P := by
      simpa using (single_slot_noise_props C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra
        εdIntra εuInter εdInter wInit hLip hgMeas hind hMeas hB hVuo hVdo hVu hVd hξIntra hξLocal
        hgLp hgMean hgVar hErrUIntra hErrDIntra hErrUInter hErrDInter hs hu.1
        (adaptedBefore_const Z τ γ _ true (1 : ℝ)) (M := 1) (fun _ ↦ by norm_num) MemLp.zero
        ⟨∅, by simp, fun _ ↦ 0, measurable_const, fun _ ↦ rfl⟩).1
    have hEq : (fun ω ↦ gLoc x y (slotIterVec C μ τ γ gLoc AIntra AInter ξIntra ξLocal
        εuIntra εdIntra εuInter εdInter wInit s ω) (ξf ω)) = fun ω ↦
        gradF (slotIterVec C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter
          εdInter wInit s ω) + slotNoiseVal C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal
          εuIntra εdIntra εuInter εdInter wInit s ω := by ext ω; rw [hnv ω, add_sub_cancel]
    exact ⟨adaptedBefore_comp₂ (hgMeas x y) (adaptedBefore_mono hTs.le id hu.1) hξAd,
      hEq ▸ (memLp_grad_comp hLip hu.2).add hNLp⟩
  have hStep : ∀ s : ℕ, (∀ x y, RegVec P Z τ γ (s * (2 * τ + γ + 3)) (w s x y)) →
      (∀ i ≤ τ, ∀ x y, RegVec P Z τ γ (s * (2 * τ + γ + 3) + 2 * i) (wIntra s i x y)) ∧
      (∀ k ≤ γ, ∀ x y, RegVec P Z τ γ (s * (2 * τ + γ + 3) + 2 * τ + k) (wLoc s k x y)) ∧
      RegVec P Z τ γ (s * (2 * τ + γ + 3) + 2 * τ + γ + 2) (wPre s) ∧
      (∀ x y, RegVec P Z τ γ ((s + 1) * (2 * τ + γ + 3)) (w (s + 1) x y)) := by
    intro s hwS
    have hIntra : ∀ i ≤ τ, ∀ x y, RegVec P Z τ γ (s * (2 * τ + γ + 3) + 2 * i)
        (wIntra s i x y) := by
      intro i hi; induction i with
      | zero =>
        intro x y
        rw [show wIntra s 0 x y = w s x y from by
          ext ω; simp [wIntra, trajIntra, w, stochasticMultiAirFed_apply, noisyIntraIter_zero]]
        exact hwS x y
      | succ i ih =>
        have ih' := ih (Nat.le_of_succ_le hi); intro x y
        let T := s * (2 * τ + γ + 3) + 2 * (i + 1)
        have hASlot : AdaptedBefore Z τ γ T false (AIntra s i x) := adaptedBefore_comp
          measurable_down (adaptedBefore_slot_lt Z false (s := .aIntra s i x)
            (by simp [slotTime]; omega))
        have hInv : AdaptedBefore Z τ γ T false (fun ω ↦ ((AIntra s i x ω).card : ℝ)⁻¹) :=
          adaptedBefore_comp measurable_finset_card.inv hASlot
        have hInvBdd : ∀ ω, |((AIntra s i x ω).card : ℝ)⁻¹| ≤ 1 := fun ω ↦ by
          rw [abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]; exact inv_natCast_le_one _
        have hSumG := regVec_sum Finset.univ fun y' _ ↦ regVec_bdd_smul hMeas
            (adaptedBefore_comp (measurable_finsetMemInd y') hASlot)
            (fun ω ↦ abs_finsetMemInd_le_one y' _)
            (hGLoc (.xiIntra s i x y') x y' (ξIntra s i x y') rfl (by simp [slotTime]; omega)
              (adaptedBefore_comp measurable_down (adaptedBefore_slot_lt Z false
                (s := .xiIntra s i x y') (by simp [slotTime]; omega)))
              (regVec_mono (by simp [slotTime]) (ih' x y')) (fun _ ↦ rfl))
        have hU : RegVec P Z τ γ T (εuIntra s i x) := ⟨adaptedBefore_comp measurable_down
          (adaptedBefore_slot_lt Z false (s := .errUIntra s i x) (by simp [slotTime]; omega)),
          (hErrUIntra s i x).1⟩
        have hD : RegVec P Z τ γ T (εdIntra s i x y) := ⟨adaptedBefore_comp measurable_down
          (adaptedBefore_slot_lt Z false (s := .errDIntra s i x y) (by simp [slotTime]; omega)),
          (hErrDIntra s i x y).1⟩
        rw [show wIntra s (i + 1) x y = fun ω ↦ wIntra s i x y ω - μ •
            (((AIntra s i x ω).card : ℝ)⁻¹ •
              (∑ y' : Device, finsetMemInd y' (AIntra s i x ω) •
                gLoc x y' (wIntra s i x y' ω) (ξIntra s i x y' ω)) +
              ((AIntra s i x ω).card : ℝ)⁻¹ • εuIntra s i x ω +
              ((AIntra s i x ω).card : ℝ)⁻¹ • εdIntra s i x y ω) from by
          ext ω; simp only [wIntra, trajIntra, noisyIntraIter_succ, intraClusterGradAvg_apply]
          rw [sum_mem_eq_univ_finsetMemInd]]
        exact regVec_sub_smul μ (regVec_mono (by omega) (ih' x y))
          (regVec_add (regVec_add (regVec_bdd_smul hMeas hInv hInvBdd hSumG)
            (regVec_bdd_smul hMeas hInv hInvBdd hU)) (regVec_bdd_smul hMeas hInv hInvBdd hD))
    have hLoc : ∀ k ≤ γ, ∀ x y, RegVec P Z τ γ (s * (2 * τ + γ + 3) + 2 * τ + k)
        (wLoc s k x y) := by
      intro k hk; induction k with
      | zero => intro x y; rw [show wLoc s 0 x y = wIntra s τ x y from by
          ext ω; simp [wLoc, trajLocal, wIntra]]; exact hIntra τ le_rfl x y
      | succ k ih =>
        have ih' := ih (Nat.le_of_succ_le hk); intro x y
        rw [show wLoc s (k + 1) x y = fun ω ↦ wLoc s k x y ω -
            μ • gLoc x y (wLoc s k x y ω) (ξLocal s k x y ω) from by
          ext ω; simp [wLoc, trajLocal]]
        exact regVec_sub_smul μ (regVec_mono (by omega) (ih' x y))
          (hGLoc (.xiLocal s k x y) x y (ξLocal s k x y) rfl (by simp [slotTime])
            (adaptedBefore_comp measurable_down (adaptedBefore_slot_lt Z false
              (s := .xiLocal s k x y) (by simp [slotTime]))) (ih' x y) (fun _ ↦ rfl))
    let Tpre := s * (2 * τ + γ + 3) + 2 * τ + γ + 2
    have hAInter : AdaptedBefore Z τ γ Tpre false (fun ω x ↦ AInter s x ω) := adaptedBefore_comp
      measurable_down (adaptedBefore_slot_lt Z false (s := .aInter s) (by simp [slotTime]; omega))
    have hInvN : AdaptedBefore Z τ γ Tpre false
        (fun ω ↦ (totalActiveDevices C (fun x ↦ AInter s x ω) : ℝ)⁻¹) := by
      have hMInv : Measurable fun A : Cluster → Finset Device ↦
          (totalActiveDevices C A : ℝ)⁻¹ := by
        rw [show (fun A : Cluster → Finset Device ↦ (totalActiveDevices C A : ℝ)⁻¹) =
            fun A ↦ (∑ x ∈ C, ((A x).card : ℝ))⁻¹ from funext fun A ↦ by
              simp [totalActiveDevices_apply]]
        exact (Finset.measurable_sum C fun x _ ↦
          measurable_finset_card.comp (measurable_pi_apply x)).inv
      exact adaptedBefore_comp hMInv hAInter
    have hInvNBdd : ∀ ω, |(totalActiveDevices C (fun x ↦ AInter s x ω) : ℝ)⁻¹| ≤ 1 := fun ω ↦ by
      rw [abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]; exact inv_natCast_le_one _
    have hCoreSum := regVec_sum C fun x _ ↦ regVec_sum Finset.univ fun y _ ↦ regVec_bdd_smul
      hMeas (adaptedBefore_comp ((measurable_finsetMemInd y).comp
        (measurable_pi_apply x : Measurable fun A : Cluster → Finset Device ↦ A x)) hAInter)
      (fun ω ↦ abs_finsetMemInd_le_one y _) (regVec_mono (by omega) (hLoc γ le_rfl x y))
    have hPreReg : RegVec P Z τ γ Tpre (wPre s) := by
      rw [show wPre s = fun ω ↦ (totalActiveDevices C (fun x ↦ AInter s x ω) : ℝ)⁻¹ •
          (∑ x ∈ C, ∑ y : Device, finsetMemInd y (AInter s x ω) • wLoc s γ x y ω) +
          (totalActiveDevices C (fun x ↦ AInter s x ω) : ℝ)⁻¹ • εuInter s ω from funext fun ω ↦ by
        dsimp only [wPre, trajPreRef, wLoc]; rw [coreModelAvg_eq_all_active_avg]
        congr 1; congr 1; exact Finset.sum_congr rfl fun x _ ↦ sum_mem_eq_univ_finsetMemInd _ _]
      exact regVec_add (regVec_bdd_smul hMeas hInvN hInvNBdd hCoreSum)
        (regVec_bdd_smul hMeas hInvN hInvNBdd ⟨adaptedBefore_comp measurable_down
          (adaptedBefore_slot_lt Z false (s := .errUInter s) (by simp [slotTime]; omega)),
          (hErrUInter s).1⟩)
    refine ⟨hIntra, hLoc, hPreReg, fun x y ↦ ?_⟩
    let Tnext := (s + 1) * (2 * τ + γ + 3)
    have hTpreLe : Tpre ≤ Tnext := by dsimp only [Tpre, Tnext]; rw [add_mul, one_mul]; omega
    rw [show w (s + 1) x y = fun ω ↦ wPre s ω + (totalActiveDevices C (fun x' ↦
        AInter s x' ω) : ℝ)⁻¹ • εdInter s x y ω from funext fun ω ↦ by
      simp [w, stochasticMultiAirFed_apply, wPre, trajPreRef, trajLocal, trajIntra,
        noisyMultiAirFed_succ, noisyGlobalRound_apply]]
    exact regVec_add (regVec_mono hTpreLe hPreReg)
      (regVec_bdd_smul hMeas (adaptedBefore_mono hTpreLe id hInvN) hInvNBdd
        ⟨adaptedBefore_comp measurable_down (adaptedBefore_slot_lt Z false (s := .errDInter s x y)
          (by simp only [slotTime, Tnext]; rw [add_mul, one_mul]; omega)), (hErrDInter s x y).1⟩)
  have hwAll : ∀ s : ℕ, ∀ x y, RegVec P Z τ γ (s * (2 * τ + γ + 3)) (w s x y) := fun s ↦ by
    induction s with
    | zero =>
      intro x y
      rw [show w 0 x y = fun _ ↦ wInit from by
        ext ω; simp [w, stochasticMultiAirFed_apply, noisyMultiAirFed_zero], Nat.zero_mul]
      exact ⟨adaptedBefore_const Z τ γ 0 false wInit, memLp_const wInit⟩
    | succ s ih => exact (hStep s ih).2.2.2
  have hNow := hStep r (hwAll r)
  exact ⟨hwAll r, hNow.1, hNow.2.1, hNow.2.2.1⟩

end WithHypotheses

/-- Factorization of expectation for products of measurable functions of two distinct
`multiAirFedPrimitiveDraw` slots. -/
theorem integral_mul_slots_eq_mul {d : ℕ} {Cluster : Type u₁} {Device : Type u₂} {Ξ : Type u₃}
    {Ω : Type*} [MeasurableSpace Ξ] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {AIntra : ℕ → ℕ → Cluster → Ω → Finset Device} {AInter : ℕ → Cluster → Ω → Finset Device}
    {ξIntra ξLocal : ℕ → ℕ → Cluster → Device → Ω → Ξ}
    {εuIntra : ℕ → ℕ → Cluster → Ω → EuclideanSpace ℝ (Fin d)}
    {εdIntra : ℕ → ℕ → Cluster → Device → Ω → EuclideanSpace ℝ (Fin d)}
    {εuInter : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {εdInter : ℕ → Cluster → Device → Ω → EuclideanSpace ℝ (Fin d)}
    (hind : iIndepFun (multiAirFedPrimitiveDraw (d := d) AIntra AInter ξIntra ξLocal
      εuIntra εdIntra εuInter εdInter) P)
    (hMeas : ∀ s, Measurable (multiAirFedPrimitiveDraw (d := d) AIntra AInter ξIntra ξLocal
      εuIntra εdIntra εuInter εdInter s))
    {s₁ s₂ : MultiAirFedSlot Cluster Device} (hne : s₁ ≠ s₂)
    {f : MultiAirFedSlotCodomain d Cluster Device Ξ s₁ → ℝ}
    {g : MultiAirFedSlotCodomain d Cluster Device Ξ s₂ → ℝ}
    (hf : Measurable f) (hg : Measurable g) :
    ∫ ω, f (multiAirFedPrimitiveDraw (d := d) AIntra AInter ξIntra ξLocal
        εuIntra εdIntra εuInter εdInter s₁ ω) *
      g (multiAirFedPrimitiveDraw (d := d) AIntra AInter ξIntra ξLocal
        εuIntra εdIntra εuInter εdInter s₂ ω) ∂P =
      (∫ ω, f (multiAirFedPrimitiveDraw (d := d) AIntra AInter ξIntra ξLocal
        εuIntra εdIntra εuInter εdInter s₁ ω) ∂P) *
      (∫ ω, g (multiAirFedPrimitiveDraw (d := d) AIntra AInter ξIntra ξLocal
        εuIntra εdIntra εuInter εdInter s₂ ω) ∂P) := by
  let Z := multiAirFedPrimitiveDraw (d := d) (Ξ := Ξ) AIntra AInter ξIntra ξLocal εuIntra εdIntra
    εuInter εdInter
  have hind12 := hind.indepFun hne
  have hprod := (indepFun_iff_map_prod_eq_prod_map_map (hMeas s₁).aemeasurable
    (hMeas s₂).aemeasurable).mp hind12
  have hfgMeas : Measurable (fun p : MultiAirFedSlotCodomain d Cluster Device Ξ s₁ ×
      MultiAirFedSlotCodomain d Cluster Device Ξ s₂ ↦ f p.1 * g p.2) :=
    (hf.comp measurable_fst).mul (hg.comp measurable_snd)
  rw [← integral_map ((hMeas s₁).prodMk (hMeas s₂)).aemeasurable hfgMeas.aestronglyMeasurable,
    hprod, integral_prod_mul, integral_map (hMeas s₁).aemeasurable hf.aestronglyMeasurable,
    integral_map (hMeas s₂).aemeasurable hg.aestronglyMeasurable]

section TrajectoryAPI

theorem trajIntra_def :
    trajIntra C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit =
      fun r i x y ω ↦ noisyIntraIter μ (fun j x' ↦ AIntra r j x' ω)
        (fun j x' y' v ↦ gLoc x' y' v (ξIntra r j x' y' ω)) (fun j x' ↦ εuIntra r j x' ω)
        (fun j x' y' ↦ εdIntra r j x' y' ω) (fun x' y' ↦ stochasticMultiAirFed C μ τ γ gLoc
          AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit r x' y' ω) i x y :=
  by rfl

@[simp]
theorem trajIntra_zero (r : ℕ) (x : Cluster) (y : Device) (ω : Ω) :
    trajIntra C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit
        r 0 x y ω =
      stochasticMultiAirFed C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter
        εdInter wInit r x y ω := by simp [trajIntra]

@[simp]
theorem trajIntra_succ (r i : ℕ) (x : Cluster) (y : Device) (ω : Ω) :
    trajIntra C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit
        r (i + 1) x y ω =
      let w := trajIntra C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter
        wInit r i
      w x y ω - μ • (intraClusterGradAvg (AIntra r i x ω) (fun y' ↦ gLoc x y' (w x y' ω)
        (ξIntra r i x y' ω)) + ((AIntra r i x ω).card : ℝ)⁻¹ • εuIntra r i x ω +
        ((AIntra r i x ω).card : ℝ)⁻¹ • εdIntra r i x y ω) := by
  simp [trajIntra, noisyIntraIter_succ]

theorem trajIntra_eq_sub_sum (r i : ℕ) (x : Cluster) (y : Device) (ω : Ω) :
    trajIntra C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit
        r i x y ω =
      stochasticMultiAirFed C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter
        εdInter wInit r x y ω -
      μ • ∑ j ∈ Finset.range i, (intraClusterGradAvg (AIntra r j x ω)
        (fun y' ↦ gLoc x y' (trajIntra C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra
          εuInter εdInter wInit r j x y' ω) (ξIntra r j x y' ω)) +
        ((AIntra r j x ω).card : ℝ)⁻¹ • εuIntra r j x ω +
        ((AIntra r j x ω).card : ℝ)⁻¹ • εdIntra r j x y ω) :=
  noisyIntraIter_eq_sub_sum _ _ _ _ _ _ i x y

theorem trajLocal_def :
    trajLocal C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit =
      fun r k x y ω ↦ localDescentIter μ (fun m v ↦ gLoc x y v (ξLocal r m x y ω))
        (trajIntra C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter
          wInit r τ x y ω) k := by rfl

@[simp]
theorem trajLocal_zero (r : ℕ) (x : Cluster) (y : Device) (ω : Ω) :
    trajLocal C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit
        r 0 x y ω =
      trajIntra C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit
        r τ x y ω := by simp [trajLocal]

@[simp]
theorem trajLocal_succ (r k : ℕ) (x : Cluster) (y : Device) (ω : Ω) :
    trajLocal C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit
        r (k + 1) x y ω =
      trajLocal C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit
        r k x y ω - μ • gLoc x y (trajLocal C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra
        εdIntra εuInter εdInter wInit r k x y ω) (ξLocal r k x y ω) := by
  simp [trajLocal, localDescentIter_succ]

theorem trajLocal_eq_sub_sum (r k : ℕ) (x : Cluster) (y : Device) (ω : Ω) :
    trajLocal C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit
        r k x y ω =
      trajIntra C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit
        r τ x y ω -
      μ • ∑ m ∈ Finset.range k, gLoc x y (trajLocal C μ τ γ gLoc AIntra AInter ξIntra ξLocal
        εuIntra εdIntra εuInter εdInter wInit r m x y ω) (ξLocal r m x y ω) :=
  localDescentIter_eq_sub_sum _ _ _ k

@[simp]
theorem trajPreRef_apply (r : ℕ) (ω : Ω) :
    trajPreRef C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit
        r ω =
      coreModelAvg C (fun x ↦ AInter r x ω) (fun x ↦ edgeModelAvg (AInter r x ω)
        (fun y ↦ trajLocal C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter
          εdInter wInit r γ x y ω)) +
      (totalActiveDevices C (fun x ↦ AInter r x ω) : ℝ)⁻¹ • εuInter r ω := by rfl

theorem stochasticMultiAirFed_succ_eq_trajPreRef_add (r : ℕ) (x : Cluster) (y : Device) (ω : Ω) :
    stochasticMultiAirFed C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter
        εdInter wInit (r + 1) x y ω =
      trajPreRef C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit
        r ω + (totalActiveDevices C (fun x' ↦ AInter r x' ω) : ℝ)⁻¹ • εdInter r x y ω := by
  simp [stochasticMultiAirFed_apply, noisyMultiAirFed_succ, noisyGlobalRound_apply,
    trajPreRef, trajLocal, trajIntra]

@[simp]
theorem slotIterVec_xiIntra (r i : ℕ) (x : Cluster) (y : Device) :
    slotIterVec C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit
        (.xiIntra r i x y) =
      trajIntra C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit
        r i x y := by rfl

@[simp]
theorem slotIterVec_xiLocal (r k : ℕ) (x : Cluster) (y : Device) :
    slotIterVec C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit
        (.xiLocal r k x y) =
      trajLocal C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter wInit
        r k x y := by rfl

@[simp]
theorem slotNoiseKernel_xiIntra (r i : ℕ) (x : Cluster) (y : Device)
    (v : EuclideanSpace ℝ (Fin d)) (b : ULift.{max u₁ u₂} Ξ) :
    slotNoiseKernel gradF gLoc (.xiIntra r i x y) v b = gLoc x y v b.down - gradF v := by rfl

@[simp]
theorem slotNoiseKernel_xiLocal (r k : ℕ) (x : Cluster) (y : Device)
    (v : EuclideanSpace ℝ (Fin d)) (b : ULift.{max u₁ u₂} Ξ) :
    slotNoiseKernel gradF gLoc (.xiLocal r k x y) v b = gLoc x y v b.down - gradF v := by rfl

@[simp]
theorem slotNoiseKernel_errUIntra (r i : ℕ) (x : Cluster) (v : EuclideanSpace ℝ (Fin d))
    (b : ULift.{max u₁ u₂ u₃} (EuclideanSpace ℝ (Fin d))) :
    slotNoiseKernel gradF gLoc (.errUIntra r i x) v b = b.down := by rfl

@[simp]
theorem slotNoiseKernel_errDIntra (r i : ℕ) (x : Cluster) (y : Device)
    (v : EuclideanSpace ℝ (Fin d)) (b : ULift.{max u₁ u₂ u₃} (EuclideanSpace ℝ (Fin d))) :
    slotNoiseKernel gradF gLoc (.errDIntra r i x y) v b = b.down := by rfl

@[simp]
theorem slotNoiseKernel_errUInter (r : ℕ) (v : EuclideanSpace ℝ (Fin d))
    (b : ULift.{max u₁ u₂ u₃} (EuclideanSpace ℝ (Fin d))) :
    slotNoiseKernel gradF gLoc (.errUInter r) v b = b.down := by rfl

@[simp]
theorem slotNoiseKernel_errDInter (r : ℕ) (x : Cluster) (y : Device)
    (v : EuclideanSpace ℝ (Fin d)) (b : ULift.{max u₁ u₂ u₃} (EuclideanSpace ℝ (Fin d))) :
    slotNoiseKernel gradF gLoc (.errDInter r x y) v b = b.down := by rfl

@[simp]
theorem slotNoiseVal_xiIntra (r i : ℕ) (x : Cluster) (y : Device) (ω : Ω) :
    slotNoiseVal C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter
        wInit (.xiIntra r i x y) ω =
      gLoc x y (trajIntra C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter
        εdInter wInit r i x y ω) (ξIntra r i x y ω) -
      gradF (trajIntra C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter
        wInit r i x y ω) := by rfl

@[simp]
theorem slotNoiseVal_xiLocal (r k : ℕ) (x : Cluster) (y : Device) (ω : Ω) :
    slotNoiseVal C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter
        wInit (.xiLocal r k x y) ω =
      gLoc x y (trajLocal C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter
        εdInter wInit r k x y ω) (ξLocal r k x y ω) -
      gradF (trajLocal C μ τ γ gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter
        wInit r k x y ω) := by rfl

@[simp]
theorem slotNoiseVal_errUIntra (r i : ℕ) (x : Cluster) (ω : Ω) :
    slotNoiseVal C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter
      wInit (.errUIntra r i x) ω = εuIntra r i x ω := by rfl

@[simp]
theorem slotNoiseVal_errDIntra (r i : ℕ) (x : Cluster) (y : Device) (ω : Ω) :
    slotNoiseVal C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter
      wInit (.errDIntra r i x y) ω = εdIntra r i x y ω := by rfl

@[simp]
theorem slotNoiseVal_errUInter (r : ℕ) (ω : Ω) :
    slotNoiseVal C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter
      wInit (.errUInter r) ω = εuInter r ω := by rfl

@[simp]
theorem slotNoiseVal_errDInter (r : ℕ) (x : Cluster) (y : Device) (ω : Ω) :
    slotNoiseVal C μ τ γ gradF gLoc AIntra AInter ξIntra ξLocal εuIntra εdIntra εuInter εdInter
      wInit (.errDInter r x y) ω = εdInter r x y ω := by rfl

end TrajectoryAPI

end StochasticBridges

section SlotScheduleAPI
variable {Cluster : Type u₁} {Device : Type u₂}

@[simp]
theorem slotTime_aIntra (τ γ r i : ℕ) (x : Cluster) :
    slotTime (Device := Device) τ γ (.aIntra r i x) = r * (2 * τ + γ + 3) + 2 * i := by rfl

@[simp]
theorem slotTime_xiIntra (τ γ r i : ℕ) (x : Cluster) (y : Device) :
    slotTime τ γ (.xiIntra r i x y) = r * (2 * τ + γ + 3) + 2 * i + 1 := by rfl

@[simp]
theorem slotTime_errUIntra (τ γ r i : ℕ) (x : Cluster) :
    slotTime (Device := Device) τ γ (.errUIntra r i x) = r * (2 * τ + γ + 3) + 2 * i + 1 := by rfl

@[simp]
theorem slotTime_errDIntra (τ γ r i : ℕ) (x : Cluster) (y : Device) :
    slotTime τ γ (.errDIntra r i x y) = r * (2 * τ + γ + 3) + 2 * i + 1 := by rfl

@[simp]
theorem slotTime_xiLocal (τ γ r k : ℕ) (x : Cluster) (y : Device) :
    slotTime τ γ (.xiLocal r k x y) = r * (2 * τ + γ + 3) + 2 * τ + k := by rfl

@[simp]
theorem slotTime_aInter (τ γ r : ℕ) :
    slotTime (Cluster := Cluster) (Device := Device) τ γ (.aInter r) =
      r * (2 * τ + γ + 3) + 2 * τ + γ := by rfl

@[simp]
theorem slotTime_errUInter (τ γ r : ℕ) :
    slotTime (Cluster := Cluster) (Device := Device) τ γ (.errUInter r) =
      r * (2 * τ + γ + 3) + 2 * τ + γ + 1 := by rfl

@[simp]
theorem slotTime_errDInter (τ γ r : ℕ) (x : Cluster) (y : Device) :
    slotTime τ γ (.errDInter r x y) = r * (2 * τ + γ + 3) + 2 * τ + γ + 2 := by rfl

@[simp]
theorem isActiveSetSlot_aIntra (r i : ℕ) (x : Cluster) :
    isActiveSetSlot (Device := Device) (.aIntra r i x) = true := by rfl

@[simp]
theorem isActiveSetSlot_aInter (r : ℕ) :
    isActiveSetSlot (Cluster := Cluster) (Device := Device) (.aInter r) = true := by rfl

@[simp]
theorem isActiveSetSlot_xiIntra (r i : ℕ) (x : Cluster) (y : Device) :
    isActiveSetSlot (.xiIntra r i x y) = false := by rfl

@[simp]
theorem isActiveSetSlot_xiLocal (r k : ℕ) (x : Cluster) (y : Device) :
    isActiveSetSlot (.xiLocal r k x y) = false := by rfl

@[simp]
theorem isActiveSetSlot_errUIntra (r i : ℕ) (x : Cluster) :
    isActiveSetSlot (Device := Device) (.errUIntra r i x) = false := by rfl

@[simp]
theorem isActiveSetSlot_errDIntra (r i : ℕ) (x : Cluster) (y : Device) :
    isActiveSetSlot (.errDIntra r i x y) = false := by rfl

@[simp]
theorem isActiveSetSlot_errUInter (r : ℕ) :
    isActiveSetSlot (Cluster := Cluster) (Device := Device) (.errUInter r) = false := by rfl

@[simp]
theorem isActiveSetSlot_errDInter (r : ℕ) (x : Cluster) (y : Device) :
    isActiveSetSlot (.errDInter r x y) = false := by rfl

@[simp]
theorem slotVarBound_xiIntra (σ B vuo vdo vu vd : ℝ) (r i : ℕ) (x : Cluster) (y : Device) :
    slotVarBound σ B vuo vdo vu vd (.xiIntra r i x y) = σ ^ 2 / B := by rfl

@[simp]
theorem slotVarBound_xiLocal (σ B vuo vdo vu vd : ℝ) (r k : ℕ) (x : Cluster) (y : Device) :
    slotVarBound σ B vuo vdo vu vd (.xiLocal r k x y) = σ ^ 2 / B := by rfl

@[simp]
theorem slotVarBound_errUIntra (σ B vuo vdo vu vd : ℝ) (r i : ℕ) (x : Cluster) :
    slotVarBound (Device := Device) σ B vuo vdo vu vd (.errUIntra r i x) = vuo := by rfl

@[simp]
theorem slotVarBound_errDIntra (σ B vuo vdo vu vd : ℝ) (r i : ℕ) (x : Cluster) (y : Device) :
    slotVarBound σ B vuo vdo vu vd (.errDIntra r i x y) = vdo := by rfl

@[simp]
theorem slotVarBound_errUInter (σ B vuo vdo vu vd : ℝ) (r : ℕ) :
    slotVarBound (Cluster := Cluster) (Device := Device) σ B vuo vdo vu vd (.errUInter r) =
      vu := by rfl

@[simp]
theorem slotVarBound_errDInter (σ B vuo vdo vu vd : ℝ) (r : ℕ) (x : Cluster) (y : Device) :
    slotVarBound σ B vuo vdo vu vd (.errDInter r x y) = vd := by rfl

end SlotScheduleAPI

end Papers.arxiv_2211_16162
