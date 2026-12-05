module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Barber, Neil I. Gillespie, J. M.
   Taylor, "Post-selection-free preparation of high-quality physical qubits", arXiv:2209.05391v2,
   https://arxiv.org/abs/2209.05391v2, DOI: https://doi.org/10.22331/q-2023-05-04-994. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_05391.Defs
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Error Model for Post-Selection-Free Qubit Purification Circuits

Formalizes the preparation, idle, and gate depolarisation error model, three-way equivalence of
depolarisation characterizations, preparation-versus-depolarisation equivalence, noisy circuit
evaluation, operation counts, ideal permutations, and output error rate `pOut`.

## Main declarations

- `Papers.«arxiv-2209.05391».initDist`, `Papers.«arxiv-2209.05391».initPMF`
- `Papers.«arxiv-2209.05391».depolarizeStep`, `Papers.«arxiv-2209.05391».depolarizeReplace`,
  `Papers.«arxiv-2209.05391».depolarizePauli`, `Papers.«arxiv-2209.05391».depolarizeXZ`
- `Papers.«arxiv-2209.05391».singleReplace`, `Papers.«arxiv-2209.05391».singlePauliDepol`,
  `Papers.«arxiv-2209.05391».singleXZDepol`, `Papers.«arxiv-2209.05391».pointMass`
- `Papers.«arxiv-2209.05391».countIdle`, `Papers.«arxiv-2209.05391».countCNOT`,
  `Papers.«arxiv-2209.05391».countToffoli`
- `Papers.«arxiv-2209.05391».noisyOpStep`, `Papers.«arxiv-2209.05391».evalNoisyOps`,
  `Papers.«arxiv-2209.05391».noisyOpsPMF`, `Papers.«arxiv-2209.05391».opsPerm`,
  `Papers.«arxiv-2209.05391».pOut`, `Papers.«arxiv-2209.05391».roundToNoisyOpsWith`,
  `Papers.«arxiv-2209.05391».ParallelSchedule.toNoisyOpsWith`

## Source correspondence

- `purification.tex` (`arXiv:2209.05391`):
  - Section 2 (`sec:purification`, line 207) and Section 2.1 (`sec:error-model`, lines 211–256).
  - Section 4 (`sec:performance`, lines 711–714) and Appendix C (`app:assessing`, lines 1075–1090).

## Source notes

None.
-/

public section

namespace Papers.arxiv_2209_05391

/-! ### Initial preparation distribution -/

/-- Independent computational-basis preparation error distribution on `ι` with bit-flip
probability `p₀` per qubit. -/
noncomputable def initDist {ι : Type*} [Fintype ι] (p₀ : ℝ) (x : ι → ZMod 2) : ℝ :=
  p₀ ^ hammingNorm x * (1 - p₀) ^ (Fintype.card ι - hammingNorm x)

theorem initDist_def {ι : Type*} [Fintype ι] (p₀ : ℝ) :
    initDist p₀ = fun x : ι → ZMod 2 ↦
      p₀ ^ hammingNorm x * (1 - p₀) ^ (Fintype.card ι - hammingNorm x) := by rfl

@[simp] theorem initDist_apply {ι : Type*} [Fintype ι] (p₀ : ℝ) (x : ι → ZMod 2) :
    initDist p₀ x = p₀ ^ hammingNorm x * (1 - p₀) ^ (Fintype.card ι - hammingNorm x) := by rfl

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> first | exact Or.inl rfl | exact Or.inr rfl

private lemma zmod2_ne_zero_iff_eq_one (a : ZMod 2) : a ≠ 0 ↔ a = 1 := by
  rcases zmod2_cases a with rfl | rfl <;> decide

private lemma zmod2_add_one_ne_zero (a : ZMod 2) : a + 1 ≠ 0 ↔ a = 0 := by
  rcases zmod2_cases a with rfl | rfl <;> decide

private lemma hammingNorm_add_one {ι : Type*} [Fintype ι] (x : ι → ZMod 2) :
    hammingNorm (x + 1) = Fintype.card ι - hammingNorm x := by
  classical
  have h1 : (Finset.univ.filter fun i : ι ↦ (x + 1) i ≠ 0) =
      Finset.univ.filter fun i : ι ↦ x i = 0 := by
    ext i; simp [Pi.add_apply, zmod2_add_one_ne_zero]
  have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ι))
    (p := fun i ↦ x i = 0)
  have h2 : (Finset.univ.filter fun i : ι ↦ ¬ x i = 0).card = hammingNorm x := rfl
  have h1' : (Finset.univ.filter fun i : ι ↦ x i = 0).card = hammingNorm (x + 1) := by
    rw [← h1]; rfl
  rw [h1', h2, Finset.card_univ] at hsum; omega

/-- Product factorization of `initDist` across individual qubits. -/
theorem initDist_eq_prod {ι : Type*} [Fintype ι] (p₀ : ℝ) (x : ι → ZMod 2) :
    initDist p₀ x = ∏ i : ι, (if x i = 0 then 1 - p₀ else p₀) := by
  classical
  rw [initDist_apply, Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have hcard := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ι))
    (p := fun i ↦ x i = 0)
  have hne : (Finset.univ.filter fun i : ι ↦ ¬ x i = 0).card = hammingNorm x := rfl
  rw [Finset.card_univ, hne] at hcard
  have h0 : (Finset.univ.filter fun i : ι ↦ x i = 0).card = Fintype.card ι - hammingNorm x := by
    omega
  rw [h0, hne, mul_comm]

/-- The preparation weights `initDist p₀` sum to `1` for every real parameter `p₀`. -/
theorem sum_initDist_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι] (p₀ : ℝ) :
    ∑ x : ι → ZMod 2, initDist p₀ x = 1 := by
  simp_rw [initDist_eq_prod]
  rw [← Fintype.prod_sum (fun (_ : ι) (b : ZMod 2) ↦ if b = 0 then 1 - p₀ else p₀)]
  have hsingle : (∑ b : ZMod 2, if b = 0 then (1 - p₀) else p₀) = 1 := by
    rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide, Finset.sum_pair (by decide)]
    norm_num
  simp [hsingle]

/-- `initDist p₀` is pointwise nonnegative when `p₀ ∈ [0, 1]`. -/
theorem initDist_nonneg {ι : Type*} [Fintype ι] {p₀ : ℝ} (hp : p₀ ∈ Set.Icc 0 1)
    (x : ι → ZMod 2) : 0 ≤ initDist p₀ x :=
  mul_nonneg (pow_nonneg hp.1 _) (pow_nonneg (sub_nonneg.mpr hp.2) _)

/-- Every probability mass in `initDist p₀` is at most `1` when `p₀ ∈ [0, 1]`. -/
theorem initDist_le_one {ι : Type*} [Fintype ι] {p₀ : ℝ} (hp : p₀ ∈ Set.Icc 0 1)
    (x : ι → ZMod 2) : initDist p₀ x ≤ 1 := by
  rw [initDist_apply]
  have h1 : p₀ ^ hammingNorm x ≤ 1 := pow_le_one₀ hp.1 hp.2
  have h2 : (1 - p₀) ^ (Fintype.card ι - hammingNorm x) ≤ 1 :=
    pow_le_one₀ (sub_nonneg.mpr hp.2) (by linarith [hp.1])
  exact (mul_le_mul h1 h2 (pow_nonneg (sub_nonneg.mpr hp.2) _) zero_le_one).trans_eq (mul_one _)

/-- Probability mass function over `ι → ZMod 2` for independent qubit preparation errors. -/
noncomputable def initPMF {ι : Type*} [Fintype ι] (p₀ : ℝ) (hp : p₀ ∈ Set.Icc 0 1) :
    PMF (ι → ZMod 2) := by
  classical
  exact PMF.ofFintype (fun x ↦ ENNReal.ofReal (initDist p₀ x)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ initDist_nonneg hp x), sum_initDist_eq_one,
      ENNReal.ofReal_one])

@[simp] theorem initPMF_apply {ι : Type*} [Fintype ι] {p₀ : ℝ} (hp : p₀ ∈ Set.Icc 0 1)
    (x : ι → ZMod 2) : initPMF p₀ hp x = ENNReal.ofReal (initDist p₀ x) := by
  classical
  rw [initPMF, PMF.ofFintype_apply]

theorem initDist_zero {ι : Type*} [Fintype ι] (x : ι → ZMod 2) :
    initDist 0 x = if x = 0 then 1 else 0 := by
  rw [initDist_apply]; by_cases hx : x = 0
  · subst hx; simp
  · simp [hx, zero_pow ((hammingNorm_ne_zero_iff).mpr hx)]

theorem initDist_one {ι : Type*} [Fintype ι] (x : ι → ZMod 2) :
    initDist 1 x = if x = (1 : ι → ZMod 2) then 1 else 0 := by
  rw [initDist_apply]; by_cases hx : x = (1 : ι → ZMod 2)
  · subst hx; simp [show hammingNorm (1 : ι → ZMod 2) = Fintype.card ι by simp [hammingNorm]]
  · obtain ⟨i, hi⟩ : ∃ i, x i ≠ 1 := by by_contra h; push Not at h; exact hx (funext h)
    have hlt : hammingNorm x < Fintype.card ι := by
      have hsub : Finset.univ.filter (fun j : ι ↦ x j ≠ 0) ⊂ Finset.univ := by
        rw [Finset.ssubset_univ_iff]; intro heq
        have hmem : i ∈ Finset.univ.filter (fun j : ι ↦ x j ≠ 0) := by
          rw [heq]; exact Finset.mem_univ i
        exact hi ((zmod2_ne_zero_iff_eq_one (x i)).mp (Finset.mem_filter.mp hmem).2)
      simpa [hammingNorm] using Finset.card_lt_card hsub
    simp [hx, zero_pow (Nat.sub_ne_zero_of_lt hlt)]

theorem initDist_half {ι : Type*} [Fintype ι] (x : ι → ZMod 2) :
    initDist (1 / 2 : ℝ) x = (1 / 2 : ℝ) ^ Fintype.card ι := by
  rw [initDist_apply, show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num, ← pow_add,
    Nat.add_sub_of_le hammingNorm_le_card_fintype]

theorem initDist_one_sub {ι : Type*} [Fintype ι] (p₀ : ℝ) (x : ι → ZMod 2) :
    initDist (1 - p₀) (x + 1) = initDist p₀ x := by
  rw [initDist_apply, initDist_apply, hammingNorm_add_one,
    Nat.sub_sub_self hammingNorm_le_card_fintype, show 1 - (1 - p₀) = p₀ by ring, mul_comm]

/-! ### Depolarisation channels and model equivalences -/

/-- The subspace of vectors in `ι → ZMod 2` supported on `Q`. -/
def suppSub {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : Finset ι) : Finset (ι → ZMod 2) :=
  Finset.univ.filter (fun v ↦ ∀ i ∉ Q, v i = 0)

@[simp] theorem mem_suppSub_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {Q : Finset ι}
    {v : ι → ZMod 2} : v ∈ suppSub Q ↔ ∀ i ∉ Q, v i = 0 := by simp [suppSub]

private def extendFromSub {ι : Type*} [DecidableEq ι] (Q : Finset ι) (w : Q → ZMod 2) :
    ι → ZMod 2 := fun i ↦ if hi : i ∈ Q then w ⟨i, hi⟩ else 0

private lemma extendFromSub_injective {ι : Type*} [DecidableEq ι] (Q : Finset ι) :
    Function.Injective (extendFromSub Q) := fun _ _ h ↦ by
  ext ⟨i, hi⟩; simpa [extendFromSub, hi] using congrFun h i

private lemma suppSub_eq_image_extendFromSub {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Finset ι) : suppSub Q = Finset.univ.image (extendFromSub Q) := by
  ext v; simp only [mem_suppSub_iff, Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨fun hv ↦ ⟨fun ⟨i, _⟩ ↦ v i, ?_⟩, fun ⟨w, hw⟩ i hi ↦ by simp [← hw, extendFromSub, hi]⟩
  ext i; by_cases hi : i ∈ Q <;> simp [extendFromSub, hi, hv]

@[simp] theorem card_suppSub {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : Finset ι) :
    (suppSub Q).card = 2 ^ Q.card := by
  rw [suppSub_eq_image_extendFromSub,
    Finset.card_image_of_injective _ (extendFromSub_injective Q),
    Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_coe]

private lemma sum_suppSub_eq_sum_fun {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : Finset ι)
    (f : (ι → ZMod 2) → ℝ) :
    ∑ v ∈ suppSub Q, f v = ∑ w : Q → ZMod 2, f (extendFromSub Q w) := by
  rw [suppSub_eq_image_extendFromSub,
    Finset.sum_image (fun _ _ _ _ h ↦ extendFromSub_injective Q h)]

/-- Depolarisation-and-gate iteration step on a qubit subset `Q` with failure rate `pG`
and clean permutation `σ`. -/
noncomputable def depolarizeStep {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : Finset ι)
    (pG : ℝ) (μ : (ι → ZMod 2) → ℝ) (σ : Equiv.Perm (ι → ZMod 2)) (x : ι → ZMod 2) : ℝ :=
  (1 - pG) * μ (σ.symm x) + (pG / (2 ^ Q.card : ℝ)) * ∑ v ∈ suppSub Q, μ (x + v)

theorem depolarizeStep_def {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : Finset ι)
    (pG : ℝ) (μ : (ι → ZMod 2) → ℝ) (σ : Equiv.Perm (ι → ZMod 2)) :
    depolarizeStep Q pG μ σ = fun x ↦
      (1 - pG) * μ (σ.symm x) + (pG / (2 ^ Q.card : ℝ)) * ∑ v ∈ suppSub Q, μ (x + v) := by rfl

@[simp] theorem depolarizeStep_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : Finset ι)
    (pG : ℝ) (μ : (ι → ZMod 2) → ℝ) (σ : Equiv.Perm (ι → ZMod 2)) (x : ι → ZMod 2) :
    depolarizeStep Q pG μ σ x =
      (1 - pG) * μ (σ.symm x) + (pG / (2 ^ Q.card : ℝ)) * ∑ v ∈ suppSub Q, μ (x + v) := by rfl

/-- `depolarizeStep` preserves the total mass of any weight function `μ`. -/
theorem sum_depolarizeStep {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : Finset ι) (pG : ℝ)
    (μ : (ι → ZMod 2) → ℝ) (σ : Equiv.Perm (ι → ZMod 2)) :
    ∑ x : ι → ZMod 2, depolarizeStep Q pG μ σ x = ∑ x : ι → ZMod 2, μ x := by
  simp only [depolarizeStep_apply, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hperm : ∑ x : ι → ZMod 2, μ (σ.symm x) = ∑ x : ι → ZMod 2, μ x := Equiv.sum_comp σ.symm μ
  have hinner (v : ι → ZMod 2) : ∑ x : ι → ZMod 2, μ (x + v) = ∑ x : ι → ZMod 2, μ x :=
    Equiv.sum_comp (Equiv.addRight v) μ
  have hshift : ∑ x : ι → ZMod 2, ∑ v ∈ suppSub Q, μ (x + v) =
      (2 ^ Q.card : ℝ) * ∑ x : ι → ZMod 2, μ x := by
    rw [Finset.sum_comm]
    simp_rw [hinner, Finset.sum_const, card_suppSub, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hpow : (2 ^ Q.card : ℝ) ≠ 0 := by positivity
  rw [hperm, hshift]; field_simp [hpow]; ring

theorem depolarizeStep_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : Finset ι) {pG : ℝ}
    (hp : pG ∈ Set.Icc 0 1) {μ : (ι → ZMod 2) → ℝ} (hμ : ∀ x, 0 ≤ μ x)
    (σ : Equiv.Perm (ι → ZMod 2)) (x : ι → ZMod 2) : 0 ≤ depolarizeStep Q pG μ σ x :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr hp.2) (hμ _))
    (mul_nonneg (div_nonneg hp.1 (by positivity)) (Finset.sum_nonneg fun _ _ ↦ hμ _))

theorem depolarizeStep_const {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : Finset ι)
    (pG c : ℝ) (σ : Equiv.Perm (ι → ZMod 2)) (x : ι → ZMod 2) :
    depolarizeStep Q pG (fun _ ↦ c) σ x = c := by
  rw [depolarizeStep_apply, Finset.sum_const, card_suppSub, nsmul_eq_mul, Nat.cast_pow,
    Nat.cast_ofNat]
  have hpow : (2 ^ Q.card : ℝ) ≠ 0 := by positivity
  field_simp [hpow]; ring

/-- Uniform computational-basis replacement of the qubits in `Q`. -/
noncomputable def depolarizeReplace {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : Finset ι)
    (μ : (ι → ZMod 2) → ℝ) (x : ι → ZMod 2) : ℝ :=
  (1 / (2 ^ Q.card : ℝ)) * ∑ v ∈ suppSub Q, μ (x + v)

theorem depolarizeReplace_def {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : Finset ι)
    (μ : (ι → ZMod 2) → ℝ) :
    depolarizeReplace Q μ = fun x ↦ (1 / (2 ^ Q.card : ℝ)) * ∑ v ∈ suppSub Q, μ (x + v) := by rfl

@[simp] theorem depolarizeReplace_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : Finset ι)
    (μ : (ι → ZMod 2) → ℝ) (x : ι → ZMod 2) :
    depolarizeReplace Q μ x = (1 / (2 ^ Q.card : ℝ)) * ∑ v ∈ suppSub Q, μ (x + v) := by rfl

/-- Single-qubit Pauli operators `{I, X, Y, Z}`. -/
private inductive PauliOp : Type
  | I | X | Y | Z
  deriving DecidableEq

/-- Computational-basis bit-flip (`1` for `X, Y`; `0` for `I, Z`) of a Pauli operator. -/
private def PauliOp.bitFlip : PauliOp → ZMod 2
  | .I => 0 | .X => 1 | .Y => 1 | .Z => 0

private instance instFintypePauliOp : Fintype PauliOp where
  elems := {.I, .X, .Y, .Z}
  complete p := by cases p <;> simp

private def pauliOpEquiv : PauliOp ≃ ZMod 2 × Bool where
  toFun | .I => (0, false) | .Z => (0, true) | .X => (1, false) | .Y => (1, true)
  invFun | (0, false) => .I | (0, true) => .Z | (1, false) => .X | (1, true) => .Y
  left_inv p := by cases p <;> rfl
  right_inv p := by rcases p with ⟨a, b⟩; rcases zmod2_cases a with rfl | rfl <;> cases b <;> rfl

/-- Depolarisation of `Q` by independent uniform single-qubit Pauli `{I, X, Y, Z}` noise
acting on a computational-basis mixture `μ`. -/
noncomputable def depolarizePauli {ι : Type*} [DecidableEq ι] (Q : Finset ι)
    (μ : (ι → ZMod 2) → ℝ) (x : ι → ZMod 2) : ℝ :=
  (1 / (4 ^ Q.card : ℝ)) * ∑ P : Q → PauliOp, μ (x + extendFromSub Q (fun q ↦ (P q).bitFlip))

/-- Depolarisation of `Q` by independent `X` (`1/2`) and `Z` (`1/2`) errors on each qubit of
`Q`, acting on a computational-basis mixture `μ`. -/
noncomputable def depolarizeXZ {ι : Type*} [DecidableEq ι] (Q : Finset ι)
    (μ : (ι → ZMod 2) → ℝ) (x : ι → ZMod 2) : ℝ :=
  (1 / (2 ^ Q.card : ℝ)) * (1 / (2 ^ Q.card : ℝ)) *
    ∑ xErr : Q → Bool, ∑ _zErr : Q → Bool,
      μ (x + extendFromSub Q (fun q ↦ if xErr q then 1 else 0))

/-- Independent uniform `{I, X, Y, Z}` Pauli noise on `Q` equals uniform computational-basis
replacement on `Q`. -/
theorem depolarizePauli_eq_depolarizeReplace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Finset ι) (μ : (ι → ZMod 2) → ℝ) : depolarizePauli Q μ = depolarizeReplace Q μ := by
  ext x
  let e : (Q → PauliOp) ≃ (Q → ZMod 2) × (Q → Bool) :=
    { toFun := fun P ↦ (fun q ↦ (pauliOpEquiv (P q)).1, fun q ↦ (pauliOpEquiv (P q)).2)
      invFun := fun p q ↦ pauliOpEquiv.symm (p.1 q, p.2 q)
      left_inv := fun _ ↦ funext fun _ ↦ by simp
      right_inv := fun _ ↦ Prod.ext (funext fun _ ↦ by simp) (funext fun _ ↦ by simp) }
  have hbit : ∀ P : Q → PauliOp, (fun q ↦ (P q).bitFlip) = (e P).1 := fun P ↦ funext fun q ↦ by
    cases h : P q <;> simp [e, pauliOpEquiv, PauliOp.bitFlip, h]
  simp only [depolarizePauli, depolarizeReplace_apply]
  have hsum : ∑ P : Q → PauliOp, μ (x + extendFromSub Q (fun q ↦ (P q).bitFlip)) =
      ∑ p : (Q → ZMod 2) × (Q → Bool), μ (x + extendFromSub Q p.1) := by
    simp_rw [hbit]
    exact Fintype.sum_equiv e _ (fun p ↦ μ (x + extendFromSub Q p.1)) (fun _ ↦ rfl)
  rw [hsum, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_coe, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← Finset.mul_sum]
  rw [← sum_suppSub_eq_sum_fun Q (fun y ↦ μ (x + y)),
    show (4 ^ Q.card : ℝ) = (2 ^ Q.card : ℝ) * (2 ^ Q.card : ℝ) by rw [← mul_pow]; norm_num]
  have h2 : (2 ^ Q.card : ℝ) ≠ 0 := by positivity
  field_simp [h2]

private def boolEquivZMod2 : Bool ≃ ZMod 2 where
  toFun b := if b then 1 else 0
  invFun a := decide (a = 1)
  left_inv b := by cases b <;> decide
  right_inv a := by rcases zmod2_cases a with rfl | rfl <;> decide

/-- Independent `X` (`1/2`) and `Z` (`1/2`) errors on `Q` equal uniform computational-basis
replacement on `Q`. -/
theorem depolarizeXZ_eq_depolarizeReplace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Finset ι) (μ : (ι → ZMod 2) → ℝ) : depolarizeXZ Q μ = depolarizeReplace Q μ := by
  ext x
  simp only [depolarizeXZ, depolarizeReplace_apply, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, nsmul_eq_mul, Nat.cast_pow,
    Nat.cast_ofNat, ← Finset.mul_sum]
  have hsum : ∑ xErr : Q → Bool, μ (x + extendFromSub Q (fun q ↦ if xErr q then 1 else 0)) =
      ∑ w : Q → ZMod 2, μ (x + extendFromSub Q w) :=
    Fintype.sum_equiv (Equiv.piCongrRight fun _ ↦ boolEquivZMod2) _ _ (fun _ ↦ rfl)
  rw [hsum, ← sum_suppSub_eq_sum_fun Q (fun y ↦ μ (x + y))]
  have h2 : (2 ^ Q.card : ℝ) ≠ 0 := by positivity
  field_simp [h2]

/-- Single-qubit uniform basis replacement on qubit `q`. -/
noncomputable def singleReplace {ι : Type*} [DecidableEq ι] (q : ι) (μ : (ι → ZMod 2) → ℝ)
    (x : ι → ZMod 2) : ℝ := (1 / 2 : ℝ) * (μ x + μ (x + Pi.single q 1))

/-- Single-qubit uniform Pauli `{I, X, Y, Z}` depolarisation on qubit `q`. -/
noncomputable def singlePauliDepol {ι : Type*} [DecidableEq ι] (q : ι)
    (μ : (ι → ZMod 2) → ℝ) (x : ι → ZMod 2) : ℝ :=
  (1 / 4 : ℝ) * ∑ p : PauliOp, μ (x + (if p.bitFlip = 0 then 0 else Pi.single q 1))

/-- Single-qubit independent `X` (`1/2`) and `Z` (`1/2`) depolarisation on qubit `q`. -/
noncomputable def singleXZDepol {ι : Type*} [DecidableEq ι] (q : ι)
    (μ : (ι → ZMod 2) → ℝ) (x : ι → ZMod 2) : ℝ :=
  (1 / 2 : ℝ) * ((1 / 2 : ℝ) * μ x + (1 / 2 : ℝ) * μ (x + Pi.single q 1)) +
    (1 / 2 : ℝ) * ((1 / 2 : ℝ) * μ (x + Pi.single q 1) + (1 / 2 : ℝ) * μ x)

theorem singlePauliDepol_eq_singleReplace {ι : Type*} [DecidableEq ι] (q : ι)
    (μ : (ι → ZMod 2) → ℝ) : singlePauliDepol q μ = singleReplace q μ := by
  ext x; simp only [singlePauliDepol, singleReplace]
  rw [show (Finset.univ : Finset PauliOp) = {.I, .X, .Y, .Z} from rfl,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [PauliOp.bitFlip, ↓reduceIte, add_zero, show (1 : ZMod 2) ≠ 0 by decide]; ring

theorem singleXZDepol_eq_singleReplace {ι : Type*} [DecidableEq ι] (q : ι)
    (μ : (ι → ZMod 2) → ℝ) : singleXZDepol q μ = singleReplace q μ := by
  ext x; simp only [singleXZDepol, singleReplace]; ring

private lemma suppSub_insert {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ι} {Q : Finset ι}
    (hq : q ∉ Q) (μ : (ι → ZMod 2) → ℝ) (x : ι → ZMod 2) :
    ∑ v ∈ suppSub (insert q Q), μ (x + v) =
      ∑ v ∈ suppSub Q, μ (x + v) + ∑ v ∈ suppSub Q, μ (x + Pi.single q 1 + v) := by
  have hpart : suppSub (insert q Q) = suppSub Q ∪ (suppSub Q).image (· + Pi.single q 1) := by
    ext v
    simp only [Finset.mem_union, Finset.mem_image, mem_suppSub_iff, Finset.mem_insert, not_or]
    refine ⟨fun hv ↦ ?_, fun h i ⟨hiq, hiQ⟩ ↦ h.elim (fun f ↦ f i hiQ)
      fun ⟨w, hw, hwv⟩ ↦ by simp [← hwv, Pi.single_eq_of_ne hiq, hw i hiQ]⟩
    rcases zmod2_cases (v q) with hvq | hvq
    · exact Or.inl fun i hi ↦ if hiq : i = q then hiq ▸ hvq else hv i ⟨hiq, hi⟩
    · refine Or.inr ⟨v + Pi.single q 1, fun i hi ↦ ?_, ?_⟩
      · by_cases hiq : i = q
        · subst hiq; simp only [Pi.add_apply, Pi.single_eq_same, hvq]; decide
        · simp [Pi.single_eq_of_ne hiq, hv i ⟨hiq, hi⟩]
      · ext i; by_cases hiq : i = q
        · subst hiq; simp only [Pi.add_apply, Pi.single_eq_same, add_assoc]
          rw [show (1 : ZMod 2) + 1 = 0 by decide, add_zero]
        · simp [Pi.single_eq_of_ne hiq]
  have hdisj : Disjoint (suppSub Q) ((suppSub Q).image (· + Pi.single q 1)) := by
    rw [Finset.disjoint_left]; rintro v hv him
    rcases Finset.mem_image.mp him with ⟨w, hw, rfl⟩
    have h1 := mem_suppSub_iff.mp hv q hq; have h2 := mem_suppSub_iff.mp hw q hq
    simp only [Pi.add_apply, Pi.single_eq_same, h2, zero_add] at h1
    exact absurd h1 (by decide)
  rw [hpart, Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h ↦ add_right_cancel h)]
  congr 1
  exact Finset.sum_congr rfl fun v _ ↦ by rw [add_assoc, add_comm (Pi.single q 1) v, ← add_assoc]

/-- Sum over the empty-support subspace `{0}`. -/
theorem sum_suppSub_empty {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → ZMod 2) → ℝ) :
    ∑ v ∈ suppSub (∅ : Finset ι), f v = f 0 := by
  have h0 : suppSub (∅ : Finset ι) = {0} := by ext v; simp [mem_suppSub_iff, funext_iff]
  simp [h0]

/-- Sum over the 1-qubit subspace `suppSub {q}`. -/
theorem sum_suppSub_singleton {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ι)
    (f : (ι → ZMod 2) → ℝ) :
    ∑ v ∈ suppSub ({q} : Finset ι), f v = f 0 + f (Pi.single q 1) := by
  have h := suppSub_insert (Finset.notMem_empty q) f 0
  rw [show insert q (∅ : Finset ι) = {q} from rfl] at h
  simp only [zero_add] at h
  rw [h, sum_suppSub_empty, sum_suppSub_empty]
  simp only [add_zero]

/-- Sum over the 2-qubit subspace `suppSub {c, t}` with `c ≠ t`. -/
theorem sum_suppSub_pair {ι : Type*} [Fintype ι] [DecidableEq ι] {c t : ι} (h : c ≠ t)
    (f : (ι → ZMod 2) → ℝ) :
    ∑ v ∈ suppSub ({c, t} : Finset ι), f v =
      f 0 + f (Pi.single c 1) + f (Pi.single t 1) + f (Pi.single c 1 + Pi.single t 1) := by
  have hct : c ∉ ({t} : Finset ι) := Finset.notMem_singleton.mpr h
  have hi := suppSub_insert hct f 0
  simp only [zero_add] at hi
  rw [hi, sum_suppSub_singleton, sum_suppSub_singleton, add_comm (Pi.single c 1) (Pi.single t 1)]
  ring

/-- Sum over the 3-qubit subspace `suppSub {c₁, c₂, t}` with pairwise distinct qubits. -/
theorem sum_suppSub_triple {ι : Type*} [Fintype ι] [DecidableEq ι] {c₁ c₂ t : ι}
    (h₁₂ : c₁ ≠ c₂) (h₁ : c₁ ≠ t) (h₂ : c₂ ≠ t) (f : (ι → ZMod 2) → ℝ) :
    ∑ v ∈ suppSub ({c₁, c₂, t} : Finset ι), f v =
      f 0 + f (Pi.single c₁ 1) + f (Pi.single c₂ 1) + f (Pi.single c₁ 1 + Pi.single c₂ 1) +
      f (Pi.single t 1) + f (Pi.single c₁ 1 + Pi.single t 1) +
      f (Pi.single c₂ 1 + Pi.single t 1) +
      f (Pi.single c₁ 1 + Pi.single c₂ 1 + Pi.single t 1) := by
  have hmem : c₁ ∉ ({c₂, t} : Finset ι) := by simp [h₁₂, h₁]
  have hi := suppSub_insert hmem f 0
  simp only [zero_add] at hi
  rw [hi, sum_suppSub_pair h₂, sum_suppSub_pair h₂]
  simp only [add_assoc, add_zero]
  ring

/-- Sequential application of single-qubit depolarisation along any duplicate-free list `qs`
equals `depolarizeReplace qs.toFinset`. -/
theorem foldr_singleReplace_eq_depolarizeReplace {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∀ {qs : List ι}, qs.Nodup → ∀ μ : (ι → ZMod 2) → ℝ,
      qs.foldr singleReplace μ = depolarizeReplace qs.toFinset μ
  | [], _, μ => by
    ext x
    simp [depolarizeReplace_apply, sum_suppSub_empty]
  | q :: qs, hnd, μ => by
    rw [List.nodup_cons] at hnd
    have ih := foldr_singleReplace_eq_depolarizeReplace hnd.2 μ; ext x
    simp only [List.foldr_cons, ih, List.toFinset_cons, depolarizeReplace_apply, singleReplace]
    have hq : q ∉ qs.toFinset := by simpa using hnd.1
    rw [Finset.card_insert_of_notMem hq, suppSub_insert hq, pow_succ]
    have hpow : (2 ^ qs.toFinset.card : ℝ) ≠ 0 := by positivity
    field_simp [hpow]

theorem foldr_singlePauliDepol_eq_depolarizeReplace {ι : Type*} [Fintype ι] [DecidableEq ι]
    {qs : List ι} (hnd : qs.Nodup) (μ : (ι → ZMod 2) → ℝ) :
    qs.foldr singlePauliDepol μ = depolarizeReplace qs.toFinset μ := by
  rw [show singlePauliDepol = @singleReplace ι _ from
    funext fun q ↦ funext (singlePauliDepol_eq_singleReplace q)]
  exact foldr_singleReplace_eq_depolarizeReplace hnd μ

theorem foldr_singleXZDepol_eq_depolarizeReplace {ι : Type*} [Fintype ι] [DecidableEq ι]
    {qs : List ι} (hnd : qs.Nodup) (μ : (ι → ZMod 2) → ℝ) :
    qs.foldr singleXZDepol μ = depolarizeReplace qs.toFinset μ := by
  rw [show singleXZDepol = @singleReplace ι _ from
    funext fun q ↦ funext (singleXZDepol_eq_singleReplace q)]
  exact foldr_singleReplace_eq_depolarizeReplace hnd μ

/-- Point-mass distribution concentrated at a basis state `x₀`. -/
def pointMass {ι : Type*} [Fintype ι] (x₀ x : ι → ZMod 2) : ℝ :=
  if x = x₀ then 1 else 0

@[simp] theorem pointMass_apply {ι : Type*} [Fintype ι] (x₀ x : ι → ZMod 2) :
    pointMass x₀ x = if x = x₀ then 1 else 0 := by rfl

/-- Preparation error with probability `p₀` on a single qubit equals preparing `|0⟩` and then
depolarising that qubit with probability `2 * p₀`. -/
theorem initDist_unique_eq_depolarizeStep {ι : Type*} [Fintype ι] [DecidableEq ι] [Unique ι]
    (p₀ : ℝ) (x : ι → ZMod 2) :
    initDist p₀ x = depolarizeStep ({default} : Finset ι) (2 * p₀) (pointMass 0) 1 x := by
  rw [depolarizeStep_apply]
  have h1 : (1 : Equiv.Perm (ι → ZMod 2)).symm = 1 := rfl
  simp only [Finset.card_singleton, pow_one, h1, Equiv.Perm.one_apply]
  have hsub : suppSub ({default} : Finset ι) = Finset.univ := by
    ext v; simp [mem_suppSub_iff, Unique.eq_default]
  have hne : (0 : ι → ZMod 2) ≠ (fun _ ↦ 1) := fun h ↦ by
    have h0 : (0 : ZMod 2) = 1 := congrFun h default; exact absurd h0 (by decide)
  have huniv : (Finset.univ : Finset (ι → ZMod 2)) = {0, fun _ ↦ 1} := by
    ext v; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases zmod2_cases (v default) with hv | hv
    · exact Or.inl (funext fun i ↦ by rw [Unique.eq_default i, hv]; rfl)
    · exact Or.inr (funext fun i ↦ by rw [Unique.eq_default i, hv])
  rw [hsub, huniv, Finset.sum_pair hne]
  have hp0 : pointMass (0 : ι → ZMod 2) 0 = 1 := by simp [pointMass]
  have hp1 : pointMass (0 : ι → ZMod 2) (fun _ ↦ 1) = 0 := by simp [pointMass, hne.symm]
  have hsum1 : (fun _ : ι ↦ (1 : ZMod 2)) + (fun _ : ι ↦ (1 : ZMod 2)) = 0 := by
    ext i; simp only [Pi.add_apply, Pi.zero_apply]; decide
  rcases zmod2_cases (x default) with hx0 | hx0
  · have hx : x = 0 := funext fun i ↦ by rw [Unique.eq_default i, hx0]; rfl
    subst hx
    simp only [add_zero, zero_add, hp0, hp1, initDist_apply, hammingNorm_zero,
      Fintype.card_unique, Nat.sub_zero, pow_zero, one_mul, pow_one]; ring
  · have hx : x = fun _ ↦ 1 := funext fun i ↦ by rw [Unique.eq_default i, hx0]
    subst hx
    have hnorm : hammingNorm (fun _ : ι ↦ (1 : ZMod 2)) = 1 := by simp [hammingNorm]
    simp only [add_zero, hsum1, hp0, hp1, initDist_apply, hnorm,
      Fintype.card_unique, Nat.sub_self, pow_zero, mul_one, pow_one]; ring

/-- Specialization of preparation-versus-depolarisation equivalence to `Fin 1`. -/
theorem initDist_finOne_eq_depolarizeStep (p₀ : ℝ) (x : Fin 1 → ZMod 2) :
    initDist p₀ x = depolarizeStep ({0} : Finset (Fin 1)) (2 * p₀) (pointMass 0) 1 x :=
  initDist_unique_eq_depolarizeStep p₀ x

/-! ### Noisy circuit evaluation and output error rate -/

/-- Depolarisation probability associated with a single `NoisyOp`. -/
@[expose] def NoisyOp.errorProb {ι : Type*} (pI pC pT : ℝ) : NoisyOp ι → ℝ
  | .idle _ => pI | .gate (.cnot _ _ _) => pC | .gate (.toffoli _ _ _ _ _ _) => pT

@[simp] theorem NoisyOp.errorProb_idle {ι : Type*} (pI pC pT : ℝ) (q : ι) :
    (NoisyOp.idle q).errorProb pI pC pT = pI := rfl

@[simp] theorem NoisyOp.errorProb_cnot {ι : Type*} (pI pC pT : ℝ) (c t : ι) (h : c ≠ t) :
    (NoisyOp.gate (.cnot c t h)).errorProb pI pC pT = pC := rfl

@[simp] theorem NoisyOp.errorProb_toffoli {ι : Type*} (pI pC pT : ℝ) (c₁ c₂ t : ι)
    (h₁₂ : c₁ ≠ c₂) (h₁ : c₁ ≠ t) (h₂ : c₂ ≠ t) :
    (NoisyOp.gate (.toffoli c₁ c₂ t h₁₂ h₁ h₂)).errorProb pI pC pT = pT := rfl

/-- Predicate distinguishing idle operations. -/
def NoisyOp.isIdle {ι : Type*} : NoisyOp ι → Bool
  | .idle _ => true | .gate _ => false

@[simp] theorem NoisyOp.isIdle_idle {ι : Type*} (q : ι) :
    (NoisyOp.idle q).isIdle = true := by rfl

@[simp] theorem NoisyOp.isIdle_gate {ι : Type*} (g : Gate ι) :
    (NoisyOp.gate g).isIdle = false := by rfl

/-- Predicate distinguishing CNOT operations. -/
def NoisyOp.isCNOT {ι : Type*} : NoisyOp ι → Bool
  | .idle _ => false | .gate g => g.isCNOT

@[simp] theorem NoisyOp.isCNOT_idle {ι : Type*} (q : ι) :
    (NoisyOp.idle q).isCNOT = false := by rfl

@[simp] theorem NoisyOp.isCNOT_gate {ι : Type*} (g : Gate ι) :
    (NoisyOp.gate g).isCNOT = g.isCNOT := by rfl

/-- Predicate distinguishing Toffoli operations. -/
def NoisyOp.isToffoli {ι : Type*} : NoisyOp ι → Bool
  | .idle _ => false | .gate g => g.isToffoli

@[simp] theorem NoisyOp.isToffoli_idle {ι : Type*} (q : ι) :
    (NoisyOp.idle q).isToffoli = false := by rfl

@[simp] theorem NoisyOp.isToffoli_gate {ι : Type*} (g : Gate ι) :
    (NoisyOp.gate g).isToffoli = g.isToffoli := by rfl

/-- Number of idle operations in `ops`. -/
def countIdle {ι : Type*} (ops : List (NoisyOp ι)) : ℕ := (ops.filter NoisyOp.isIdle).length

/-- Number of CNOT operations in `ops`. -/
def countCNOT {ι : Type*} (ops : List (NoisyOp ι)) : ℕ := (ops.filter NoisyOp.isCNOT).length

/-- Number of Toffoli operations in `ops`. -/
def countToffoli {ι : Type*} (ops : List (NoisyOp ι)) : ℕ :=
  (ops.filter NoisyOp.isToffoli).length

theorem countIdle_def {ι : Type*} (ops : List (NoisyOp ι)) :
    countIdle ops = (ops.filter NoisyOp.isIdle).length := by rfl

theorem countCNOT_def {ι : Type*} (ops : List (NoisyOp ι)) :
    countCNOT ops = (ops.filter NoisyOp.isCNOT).length := by rfl

theorem countToffoli_def {ι : Type*} (ops : List (NoisyOp ι)) :
    countToffoli ops = (ops.filter NoisyOp.isToffoli).length := by rfl

@[simp] theorem countIdle_nil {ι : Type*} : countIdle ([] : List (NoisyOp ι)) = 0 := by rfl
@[simp] theorem countCNOT_nil {ι : Type*} : countCNOT ([] : List (NoisyOp ι)) = 0 := by rfl
@[simp] theorem countToffoli_nil {ι : Type*} : countToffoli ([] : List (NoisyOp ι)) = 0 := by rfl

@[simp] theorem countIdle_cons {ι : Type*} (op : NoisyOp ι) (ops : List (NoisyOp ι)) :
    countIdle (op :: ops) = countIdle ops + if op.isIdle then 1 else 0 := by
  cases op <;> simp [countIdle, NoisyOp.isIdle, List.filter_cons, Nat.add_comm]

@[simp] theorem countCNOT_cons {ι : Type*} (op : NoisyOp ι) (ops : List (NoisyOp ι)) :
    countCNOT (op :: ops) = countCNOT ops + if op.isCNOT then 1 else 0 := by
  cases op with
  | idle _ => simp [countCNOT, NoisyOp.isCNOT]
  | gate g => cases g <;> simp [countCNOT, NoisyOp.isCNOT, List.filter_cons, Nat.add_comm]

@[simp] theorem countToffoli_cons {ι : Type*} (op : NoisyOp ι) (ops : List (NoisyOp ι)) :
    countToffoli (op :: ops) = countToffoli ops + if op.isToffoli then 1 else 0 := by
  cases op with
  | idle _ => simp [countToffoli, NoisyOp.isToffoli]
  | gate g => cases g <;> simp [countToffoli, NoisyOp.isToffoli, List.filter_cons, Nat.add_comm]

@[simp] theorem countIdle_append {ι : Type*} (ops₁ ops₂ : List (NoisyOp ι)) :
    countIdle (ops₁ ++ ops₂) = countIdle ops₁ + countIdle ops₂ := by
  simp [countIdle_def, List.filter_append]

@[simp] theorem countCNOT_append {ι : Type*} (ops₁ ops₂ : List (NoisyOp ι)) :
    countCNOT (ops₁ ++ ops₂) = countCNOT ops₁ + countCNOT ops₂ := by
  simp [countCNOT_def, List.filter_append]

@[simp] theorem countToffoli_append {ι : Type*} (ops₁ ops₂ : List (NoisyOp ι)) :
    countToffoli (ops₁ ++ ops₂) = countToffoli ops₁ + countToffoli ops₂ := by
  simp [countToffoli_def, List.filter_append]

/-- Single noisy operation transition on a basis-state distribution `μ`. -/
noncomputable def noisyOpStep {ι : Type*} [Fintype ι] [DecidableEq ι] (op : NoisyOp ι)
    (pI pC pT : ℝ) (μ : (ι → ZMod 2) → ℝ) : (ι → ZMod 2) → ℝ :=
  depolarizeStep op.support (op.errorProb pI pC pT) μ op.perm

theorem noisyOpStep_def {ι : Type*} [Fintype ι] [DecidableEq ι] (op : NoisyOp ι)
    (pI pC pT : ℝ) (μ : (ι → ZMod 2) → ℝ) :
    noisyOpStep op pI pC pT μ =
      depolarizeStep op.support (op.errorProb pI pC pT) μ op.perm := by rfl

@[simp] theorem noisyOpStep_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (op : NoisyOp ι)
    (pI pC pT : ℝ) (μ : (ι → ZMod 2) → ℝ) (x : ι → ZMod 2) :
    noisyOpStep op pI pC pT μ x =
      depolarizeStep op.support (op.errorProb pI pC pT) μ op.perm x := by rfl

/-- Consecutive idle operations commute under `noisyOpStep`. -/
theorem noisyOpStep_idle_comm {ι : Type*} [Fintype ι] [DecidableEq ι] (q₁ q₂ : ι)
    (pI pC pT : ℝ) (μ : (ι → ZMod 2) → ℝ) :
    noisyOpStep (.idle q₁) pI pC pT (noisyOpStep (.idle q₂) pI pC pT μ) =
      noisyOpStep (.idle q₂) pI pC pT (noisyOpStep (.idle q₁) pI pC pT μ) := by
  ext x
  have h1 : (1 : Equiv.Perm (ι → ZMod 2)).symm = 1 := rfl
  simp only [noisyOpStep_apply, depolarizeStep_apply, NoisyOp.support_idle,
    NoisyOp.errorProb_idle, NoisyOp.perm_idle, h1, Equiv.Perm.one_apply,
    Finset.card_singleton, pow_one, sum_suppSub_singleton, add_zero]
  rw [add_assoc x (Pi.single q₁ 1) (Pi.single q₂ 1),
    add_comm (Pi.single q₁ 1) (Pi.single q₂ 1), ← add_assoc]
  ring

/-- Propagate an initial computational-basis distribution `μ` through a sequence of
noisy operations `ops` from head to tail. -/
noncomputable def evalNoisyOps {ι : Type*} [Fintype ι] [DecidableEq ι] :
    List (NoisyOp ι) → ℝ → ℝ → ℝ → ((ι → ZMod 2) → ℝ) → (ι → ZMod 2) → ℝ
  | [], _, _, _, μ => μ
  | op :: ops, pI, pC, pT, μ => evalNoisyOps ops pI pC pT (noisyOpStep op pI pC pT μ)

@[simp] theorem evalNoisyOps_nil {ι : Type*} [Fintype ι] [DecidableEq ι] (pI pC pT : ℝ)
    (μ : (ι → ZMod 2) → ℝ) : evalNoisyOps [] pI pC pT μ = μ := by rfl

@[simp] theorem evalNoisyOps_cons {ι : Type*} [Fintype ι] [DecidableEq ι] (op : NoisyOp ι)
    (ops : List (NoisyOp ι)) (pI pC pT : ℝ) (μ : (ι → ZMod 2) → ℝ) :
    evalNoisyOps (op :: ops) pI pC pT μ =
      evalNoisyOps ops pI pC pT (noisyOpStep op pI pC pT μ) := by rfl

@[simp] theorem evalNoisyOps_append {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ops₁ ops₂ : List (NoisyOp ι)) (pI pC pT : ℝ) (μ : (ι → ZMod 2) → ℝ) :
    evalNoisyOps (ops₁ ++ ops₂) pI pC pT μ =
      evalNoisyOps ops₂ pI pC pT (evalNoisyOps ops₁ pI pC pT μ) := by
  induction ops₁ generalizing μ with
  | nil => rfl
  | cons op ops₁ ih => simp [ih]

/-- Permuting idle operations preserves `evalNoisyOps`. -/
theorem evalNoisyOps_idle_perm {ι : Type*} [Fintype ι] [DecidableEq ι] {qs₁ qs₂ : List ι}
    (h : qs₁.Perm qs₂) (pI pC pT : ℝ) (μ : (ι → ZMod 2) → ℝ) :
    evalNoisyOps (qs₁.map NoisyOp.idle) pI pC pT μ =
      evalNoisyOps (qs₂.map NoisyOp.idle) pI pC pT μ := by
  induction h generalizing μ with
  | nil => rfl
  | cons q _ ih => exact ih _
  | swap q₁ q₂ qs =>
    simp only [List.map_cons, evalNoisyOps_cons, noisyOpStep_idle_comm]
  | trans _ _ ih₁ ih₂ => exact (ih₁ μ).trans (ih₂ μ)

theorem sum_evalNoisyOps {ι : Type*} [Fintype ι] [DecidableEq ι] (ops : List (NoisyOp ι))
    (pI pC pT : ℝ) (μ : (ι → ZMod 2) → ℝ) :
    ∑ x : ι → ZMod 2, evalNoisyOps ops pI pC pT μ x = ∑ x : ι → ZMod 2, μ x := by
  induction ops generalizing μ with
  | nil => rfl
  | cons op ops ih => rw [evalNoisyOps_cons, ih, noisyOpStep_def, sum_depolarizeStep]

theorem sum_evalNoisyOps_initDist {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ops : List (NoisyOp ι)) (p₀ pI pC pT : ℝ) :
    ∑ x : ι → ZMod 2, evalNoisyOps ops pI pC pT (initDist p₀) x = 1 := by
  rw [sum_evalNoisyOps, sum_initDist_eq_one]

theorem evalNoisyOps_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ops : List (NoisyOp ι)) {pI pC pT : ℝ}
    (hpI : pI ∈ Set.Icc 0 1) (hpC : pC ∈ Set.Icc 0 1) (hpT : pT ∈ Set.Icc 0 1)
    {μ : (ι → ZMod 2) → ℝ} (hμ : ∀ x, 0 ≤ μ x) (x : ι → ZMod 2) :
    0 ≤ evalNoisyOps ops pI pC pT μ x := by
  induction ops generalizing μ with
  | nil => exact hμ x
  | cons op ops ih =>
    refine ih (fun y ↦ ?_); rw [noisyOpStep_apply]
    refine depolarizeStep_nonneg op.support ?_ hμ op.perm y
    cases op with | idle _ => exact hpI | gate g => cases g <;> assumption

theorem evalNoisyOps_const {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ops : List (NoisyOp ι)) (pI pC pT c : ℝ) (x : ι → ZMod 2) :
    evalNoisyOps ops pI pC pT (fun _ ↦ c) x = c := by
  induction ops with
  | nil => rfl
  | cons op ops ih =>
    have hstep : noisyOpStep op pI pC pT (fun _ ↦ c) = fun _ ↦ c :=
      funext fun y ↦ depolarizeStep_const op.support _ c op.perm y
    rw [evalNoisyOps_cons, hstep, ih]

/-- Probability mass function over `ι → ZMod 2` obtained by running `ops` on `initDist p₀`. -/
noncomputable def noisyOpsPMF {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ops : List (NoisyOp ι)) {p₀ pI pC pT : ℝ}
    (hp₀ : p₀ ∈ Set.Icc 0 1) (hpI : pI ∈ Set.Icc 0 1)
    (hpC : pC ∈ Set.Icc 0 1) (hpT : pT ∈ Set.Icc 0 1) : PMF (ι → ZMod 2) :=
  PMF.ofFintype (fun x ↦ ENNReal.ofReal (evalNoisyOps ops pI pC pT (initDist p₀) x)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg
      (fun x _ ↦ evalNoisyOps_nonneg ops hpI hpC hpT (initDist_nonneg hp₀) x),
      sum_evalNoisyOps_initDist, ENNReal.ofReal_one])

@[simp] theorem noisyOpsPMF_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ops : List (NoisyOp ι)) {p₀ pI pC pT : ℝ}
    (hp₀ : p₀ ∈ Set.Icc 0 1) (hpI : pI ∈ Set.Icc 0 1)
    (hpC : pC ∈ Set.Icc 0 1) (hpT : pT ∈ Set.Icc 0 1) (x : ι → ZMod 2) :
    noisyOpsPMF ops hp₀ hpI hpC hpT x =
      ENNReal.ofReal (evalNoisyOps ops pI pC pT (initDist p₀) x) := by
  rw [noisyOpsPMF, PMF.ofFintype_apply]

/-- Ideal noiseless permutation induced by a list of `NoisyOp`s. -/
@[expose] def opsPerm {ι : Type*} [DecidableEq ι] (ops : List (NoisyOp ι)) :
    Equiv.Perm (ι → ZMod 2) := (ops.map NoisyOp.perm).reverse.prod

@[simp] theorem opsPerm_nil {ι : Type*} [DecidableEq ι] :
    opsPerm ([] : List (NoisyOp ι)) = 1 := rfl

@[simp] theorem opsPerm_cons {ι : Type*} [DecidableEq ι] (op : NoisyOp ι)
    (ops : List (NoisyOp ι)) : opsPerm (op :: ops) = opsPerm ops * op.perm := by
  simp [opsPerm, List.map_cons, List.reverse_cons, List.prod_append]

@[simp] theorem opsPerm_append {ι : Type*} [DecidableEq ι] (ops₁ ops₂ : List (NoisyOp ι)) :
    opsPerm (ops₁ ++ ops₂) = opsPerm ops₂ * opsPerm ops₁ := by
  simp [opsPerm, List.map_append, List.reverse_append, List.prod_append]

@[simp] theorem opsPerm_zero {ι : Type*} [DecidableEq ι] (ops : List (NoisyOp ι)) :
    opsPerm ops 0 = 0 := by
  induction ops with
  | nil => rfl
  | cons op ops ih => rw [opsPerm_cons, Equiv.Perm.mul_apply]; cases op <;> simp [ih]

@[simp] theorem opsPerm_map_gate {ι : Type*} [DecidableEq ι] (circ : List (Gate ι)) :
    opsPerm (circ.map NoisyOp.gate) = circuitPerm circ := by
  induction circ with | nil => rfl | cons g gs ih => simp [ih]

@[simp] theorem opsPerm_roundToNoisyOps {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : List (Gate ι)) : opsPerm (roundToNoisyOps r) = circuitPerm r := by
  have hidle : ∀ qs : List ι, opsPerm (qs.map NoisyOp.idle) = 1 := by
    intro qs; induction qs with | nil => rfl | cons q qs ih => simp [ih]
  rw [roundToNoisyOps_def, opsPerm_append, hidle, one_mul, opsPerm_map_gate]

@[simp] theorem opsPerm_toNoisyOps {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : ParallelSchedule ι) : opsPerm S.toNoisyOps = circuitPerm S.toCircuit := by
  rw [ParallelSchedule.toNoisyOps_def, ParallelSchedule.toCircuit_def]
  induction S.rounds with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons, List.flatten_cons, opsPerm_append, circuitPerm_append,
      opsPerm_roundToNoisyOps, ih]

theorem evalNoisyOps_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (ops : List (NoisyOp ι))
    (μ : (ι → ZMod 2) → ℝ) (x : ι → ZMod 2) :
    evalNoisyOps ops 0 0 0 μ x = μ ((opsPerm ops).symm x) := by
  induction ops generalizing μ with
  | nil => simp; rfl
  | cons op ops ih =>
    rw [evalNoisyOps_cons, ih]
    have hstep : ∀ y, noisyOpStep op 0 0 0 μ y = μ (op.perm.symm y) := fun y ↦ by
      have h0 : op.errorProb 0 0 0 = 0 := by
        cases op with | idle _ => rfl | gate g => cases g <;> rfl
      simp [noisyOpStep_apply, depolarizeStep_apply, h0]
    rw [hstep, opsPerm_cons, Equiv.Perm.mul_def, Equiv.symm_trans_apply]

/-- Expected number of errors on the nominated output qubits `K`, divided by `K.card`. -/
noncomputable def pOut {ι : Type*} [Fintype ι] [DecidableEq ι] (K : Finset ι)
    (ops : List (NoisyOp ι)) (p₀ pI pC pT : ℝ) : ℝ :=
  (∑ x : ι → ZMod 2,
    evalNoisyOps ops pI pC pT (initDist p₀) x * (outputErrorWeight K x : ℝ)) / K.card

theorem pOut_def {ι : Type*} [Fintype ι] [DecidableEq ι] (K : Finset ι)
    (ops : List (NoisyOp ι)) (p₀ pI pC pT : ℝ) :
    pOut K ops p₀ pI pC pT =
      (∑ x : ι → ZMod 2,
        evalNoisyOps ops pI pC pT (initDist p₀) x * (outputErrorWeight K x : ℝ)) /
          K.card := by rfl

/-! ### Computable schedule materialization -/

/-- Computable materialization of a parallel round into `NoisyOp`s using an explicit qubit list
`allQubits`, replacing `Finset.toList` up to idle-op permutation. -/
def roundToNoisyOpsWith {ι : Type*} [DecidableEq ι] (allQubits : List ι)
    (r : List (Gate ι)) : List (NoisyOp ι) :=
  let active : Finset ι := r.foldr (fun g s ↦ g.support ∪ s) ∅
  r.map NoisyOp.gate ++ ((allQubits.filter fun q ↦ q ∉ active).map NoisyOp.idle)

theorem roundToNoisyOpsWith_def {ι : Type*} [DecidableEq ι] (allQubits : List ι)
    (r : List (Gate ι)) :
    roundToNoisyOpsWith allQubits r =
      let active : Finset ι := r.foldr (fun g s ↦ g.support ∪ s) ∅
      r.map NoisyOp.gate ++ ((allQubits.filter fun q ↦ q ∉ active).map NoisyOp.idle) := by rfl

/-- Computable materialization of a parallel schedule using an explicit qubit list
`allQubits`. -/
def ParallelSchedule.toNoisyOpsWith {ι : Type*} [DecidableEq ι] (allQubits : List ι)
    (S : ParallelSchedule ι) : List (NoisyOp ι) :=
  (S.rounds.map (roundToNoisyOpsWith allQubits)).flatten

theorem ParallelSchedule.toNoisyOpsWith_def {ι : Type*} [DecidableEq ι] (allQubits : List ι)
    (S : ParallelSchedule ι) :
    S.toNoisyOpsWith allQubits = (S.rounds.map (roundToNoisyOpsWith allQubits)).flatten := by rfl

private lemma roundFilter_perm {ι : Type*} [Fintype ι] [DecidableEq ι] {allQubits : List ι}
    (hnodup : allQubits.Nodup) (hmem : ∀ q : ι, q ∈ allQubits) (r : List (Gate ι)) :
    (allQubits.filter fun q ↦ q ∉ r.foldr (fun g s ↦ g.support ∪ s) ∅).Perm
      (Finset.univ.filter fun q ↦ q ∉ r.foldr (fun g s ↦ g.support ∪ s) ∅).toList := by
  refine (List.perm_ext_iff_of_nodup (hnodup.filter _) (Finset.nodup_toList _)).mpr fun q ↦ ?_
  simp [hmem q]

/-- `S.toNoisyOpsWith allQubits` has the same `evalNoisyOps` behavior as `S.toNoisyOps`. -/
theorem evalNoisyOps_toNoisyOpsWith {ι : Type*} [Fintype ι] [DecidableEq ι]
    {allQubits : List ι} (hnodup : allQubits.Nodup) (hmem : ∀ q : ι, q ∈ allQubits)
    (S : ParallelSchedule ι) (pI pC pT : ℝ) (μ : (ι → ZMod 2) → ℝ) :
    evalNoisyOps (S.toNoisyOpsWith allQubits) pI pC pT μ =
      evalNoisyOps S.toNoisyOps pI pC pT μ := by
  rw [ParallelSchedule.toNoisyOpsWith_def, ParallelSchedule.toNoisyOps_def]
  induction S.rounds generalizing μ with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons, List.flatten_cons, evalNoisyOps_append]
    have hr : evalNoisyOps (roundToNoisyOpsWith allQubits r) pI pC pT μ =
        evalNoisyOps (roundToNoisyOps r) pI pC pT μ := by
      rw [roundToNoisyOpsWith_def, roundToNoisyOps_def, evalNoisyOps_append, evalNoisyOps_append]
      exact evalNoisyOps_idle_perm (roundFilter_perm hnodup hmem r) pI pC pT _
    rw [hr]; exact ih _

/-- `S.toNoisyOpsWith allQubits` has the same `pOut` as `S.toNoisyOps`. -/
theorem pOut_toNoisyOpsWith {ι : Type*} [Fintype ι] [DecidableEq ι]
    {allQubits : List ι} (hnodup : allQubits.Nodup) (hmem : ∀ q : ι, q ∈ allQubits)
    (K : Finset ι) (S : ParallelSchedule ι) (p₀ pI pC pT : ℝ) :
    pOut K (S.toNoisyOpsWith allQubits) p₀ pI pC pT = pOut K S.toNoisyOps p₀ pI pC pT := by
  simp only [pOut_def, evalNoisyOps_toNoisyOpsWith hnodup hmem]

/-- `S.toNoisyOpsWith allQubits` induces the same `opsPerm` as `S.toNoisyOps`. -/
theorem opsPerm_toNoisyOpsWith {ι : Type*} [Fintype ι] [DecidableEq ι]
    (allQubits : List ι) (S : ParallelSchedule ι) :
    opsPerm (S.toNoisyOpsWith allQubits) = opsPerm S.toNoisyOps := by
  have hidle : ∀ qs : List ι, opsPerm (qs.map NoisyOp.idle) = 1 := by
    intro qs; induction qs with | nil => rfl | cons q qs ih => simp [ih]
  rw [ParallelSchedule.toNoisyOpsWith_def, opsPerm_toNoisyOps, ParallelSchedule.toCircuit_def]
  induction S.rounds with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons, List.flatten_cons, opsPerm_append, circuitPerm_append,
      roundToNoisyOpsWith_def, hidle, one_mul, opsPerm_map_gate, ih]

/-- `S.toNoisyOpsWith allQubits` has the same operation counts as `S.toNoisyOps`. -/
theorem counts_toNoisyOpsWith {ι : Type*} [Fintype ι] [DecidableEq ι]
    {allQubits : List ι} (hnodup : allQubits.Nodup) (hmem : ∀ q : ι, q ∈ allQubits)
    (S : ParallelSchedule ι) :
    countIdle (S.toNoisyOpsWith allQubits) = countIdle S.toNoisyOps ∧
      countCNOT (S.toNoisyOpsWith allQubits) = countCNOT S.toNoisyOps ∧
      countToffoli (S.toNoisyOpsWith allQubits) = countToffoli S.toNoisyOps := by
  have hidle_cnt : ∀ (qs : List ι),
      countIdle (qs.map NoisyOp.idle) = qs.length ∧
      countCNOT (qs.map NoisyOp.idle) = 0 ∧
      countToffoli (qs.map NoisyOp.idle) = 0 := by
    intro qs; induction qs with
    | nil => simp
    | cons q qs ih => simp [NoisyOp.isIdle, NoisyOp.isCNOT, NoisyOp.isToffoli, ih]
  rw [ParallelSchedule.toNoisyOpsWith_def, ParallelSchedule.toNoisyOps_def]
  induction S.rounds with
  | nil => simp
  | cons r rs ih =>
    simp only [List.map_cons, List.flatten_cons, countIdle_append, countCNOT_append,
      countToffoli_append, roundToNoisyOpsWith_def, roundToNoisyOps_def]
    have hperm := roundFilter_perm hnodup hmem r
    have h1 := hidle_cnt (allQubits.filter fun q ↦ q ∉ r.foldr (fun g s ↦ g.support ∪ s) ∅)
    have h2 := hidle_cnt (Finset.univ.filter fun q ↦ q ∉ r.foldr (fun g s ↦ g.support ∪ s) ∅).toList
    rw [h1.1, h1.2.1, h1.2.2, h2.1, h2.2.1, h2.2.2, hperm.length_eq, ih.1, ih.2.1, ih.2.2]
    exact ⟨rfl, rfl, rfl⟩

end Papers.arxiv_2209_05391
