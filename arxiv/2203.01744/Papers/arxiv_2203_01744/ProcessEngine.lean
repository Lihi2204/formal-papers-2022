module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aditya Varre, Nicolas Flammarion,
   "Accelerated SGD for Non-Strongly-Convex Least Squares", arXiv:2203.01744 (v1),
   https://arxiv.org/abs/2203.01744. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_01744.Setup
public import Papers.arxiv_2203_01744.Operators
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Probability.Independence.Integration

/-!
# General Independent Affine Stochastic Process Engine

This module provides the outer-block algebra, generic affine block-vector recursion engine
(`genBias`, `genVar`, `genProd`, `bias_engine`, `var_engine`), Duhamel and Loewner partial-sum
inequalities, excess-risk integral bridges, and single-sample noise/Jacobian moment lemmas shared
by both the single-sample and mini-batch AcSGD process modules of Varre and Flammarion
(`arXiv:2203.01744v1`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2203.01744».outerBlock_add_le_two_mul`,
  `Papers.«arxiv-2203.01744».outerBlock_sum_le_card_mul_sum`: pointwise Loewner bounds.
- `Papers.«arxiv-2203.01744».genBias`, `Papers.«arxiv-2203.01744».genVar`,
  `Papers.«arxiv-2203.01744».genProd`, `Papers.«arxiv-2203.01744».stepJ`,
  `Papers.«arxiv-2203.01744».bias_engine`, `Papers.«arxiv-2203.01744».var_engine`: general
  independent affine block-vector covariance engine.
- `Papers.«arxiv-2203.01744».duhamel_iterate_eq`,
  `Papers.«arxiv-2203.01744».duhamel_shift_of_opT`,
  `Papers.«arxiv-2203.01744».affine_zero_iterate_eq`,
  `Papers.«arxiv-2203.01744».loewnerLE_sum_iterate_of_bound`,
  `Papers.«arxiv-2203.01744».integral_popRisk_sub_eq_of_upsilon`: discrete Duhamel, Loewner, and
  expected excess-risk bridges.
- `Papers.«arxiv-2203.01744».singleXiVec`, `Papers.«arxiv-2203.01744».single_randJ_moments`,
  `Papers.«arxiv-2203.01744».expectMat_kron2_alephMat_noise_le`: single-sample continuity,
  integrability, and moment bounds.

## Source correspondence

- Appendix A.3–A.4, C.2, and C.4 (`asgd.tex`): general independent-increment covariance
  machinery supporting Lemma 13 (`\label{app:lemma:bias:variance}`), Lemma 14
  (`\label{lem:covariance:recursion}`), Lemma 18 (`\label{lem:rec:last:iterate}`), Definition 23
  (`\label{eq:def-jt}`), and Lemma 24 (`\label{lem:var:cov-athet}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2203_01744

open Matrix MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

variable {d : ℕ}

/-! ### Outer-Block Bilinearity and Pointwise Loewner Bounds -/

/-- Left additivity of block vector outer product. -/
theorem outerBlock_add_left (u₁ u₂ v : BlockVec d) :
    outerBlock (u₁ + u₂) v = outerBlock u₁ v + outerBlock u₂ v := by
  ext i j; simp [outerBlock_apply, add_mul]

/-- Right additivity of block vector outer product. -/
theorem outerBlock_add_right (u v₁ v₂ : BlockVec d) :
    outerBlock u (v₁ + v₂) = outerBlock u v₁ + outerBlock u v₂ := by
  ext i j; simp [outerBlock_apply, mul_add]

@[simp] theorem outerBlock_zero_left (v : BlockVec d) :
    outerBlock (0 : BlockVec d) v = 0 := by ext i j; simp [outerBlock_apply]

@[simp] theorem outerBlock_zero_right (u : BlockVec d) :
    outerBlock u (0 : BlockVec d) = 0 := by ext i j; simp [outerBlock_apply]

/-- Left scalar compatibility of block vector outer product. -/
theorem outerBlock_smul_left (c : ℝ) (u v : BlockVec d) :
    outerBlock (c • u) v = c • outerBlock u v := by ext i j; simp [outerBlock_apply, mul_assoc]

/-- Right scalar compatibility of block vector outer product. -/
theorem outerBlock_smul_right (c : ℝ) (u v : BlockVec d) :
    outerBlock u (c • v) = c • outerBlock u v := by ext i j; simp [outerBlock_apply, mul_left_comm]

/-- Left finite-sum linearity of block vector outer product. -/
theorem outerBlock_sum_left {ι : Type*} (s : Finset ι) (f : ι → BlockVec d) (v : BlockVec d) :
    outerBlock (∑ k ∈ s, f k) v = ∑ k ∈ s, outerBlock (f k) v := by
  ext i j; simp [outerBlock_apply, Matrix.sum_apply, Finset.sum_mul]

/-- Right finite-sum linearity of block vector outer product. -/
theorem outerBlock_sum_right {ι : Type*} (s : Finset ι) (u : BlockVec d)
    (g : ι → BlockVec d) : outerBlock u (∑ k ∈ s, g k) = ∑ k ∈ s, outerBlock u (g k) := by
  ext i j; simp [outerBlock_apply, Matrix.sum_apply, Finset.mul_sum]

/-- Left matrix-vector action inside block vector outer product. -/
theorem outerBlock_mulVec_left (M : BlockMat d) (u v : BlockVec d) :
    outerBlock (M *ᵥ u) v = M * outerBlock u v := by
  ext i j; simp only [outerBlock_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.sum_mul,
    mul_assoc]

/-- Two-sided matrix-vector conjugation inside block vector outer product. -/
theorem outerBlock_mulVec_mulVec (M N : BlockMat d) (u v : BlockVec d) :
    outerBlock (M *ᵥ u) (N *ᵥ v) = M * outerBlock u v * Nᵀ := by
  ext i j; simp only [outerBlock_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec,
    dotProduct, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring

/-- Pointwise Loewner upper bound $(u + v) \otimes (u + v) \preccurlyeq 2 (u \otimes u +
v \otimes v)$ on block outer products. -/
theorem outerBlock_add_le_two_mul (u v : BlockVec d) :
    LoewnerLE (outerBlock (u + v) (u + v)) ((2 : ℝ) • (outerBlock u u + outerBlock v v)) := by
  rw [loewnerLE_iff, show (2 : ℝ) • (outerBlock u u + outerBlock v v) -
      outerBlock (u + v) (u + v) = outerBlock (u - v) (u - v) by
    ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, outerBlock_apply,
      Pi.add_apply, Pi.sub_apply, smul_eq_mul]; ring]
  exact outerBlock_self_posSemidef (u - v)

/-- Pointwise finite-sum Cauchy-Schwarz Loewner inequality
$(\sum_{i \in s} f_i) \otimes (\sum_{i \in s} f_i) \preccurlyeq |s| \sum_{i \in s} f_i \otimes
f_i$. -/
theorem outerBlock_sum_le_card_mul_sum {ι : Type*} (s : Finset ι) (f : ι → BlockVec d) :
    LoewnerLE (outerBlock (∑ i ∈ s, f i) (∑ i ∈ s, f i))
      ((s.card : ℝ) • ∑ i ∈ s, outerBlock (f i) (f i)) := by
  rw [loewnerLE_iff]; refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · rw [isHermitian_iff_isSymm, IsSymm]; ext p q
    simp [Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, outerBlock_apply, mul_comm]
  · have hQ : ∀ θ : BlockVec d, star x ⬝ᵥ (outerBlock θ θ *ᵥ x) = (x ⬝ᵥ θ) ^ 2 := fun θ ↦ by
      simp only [dotProduct, Matrix.mulVec, outerBlock_apply, star_trivial, Finset.sum_mul,
        Finset.mul_sum, sq]
      exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.sum_mulVec, dotProduct_sub,
      dotProduct_smul, dotProduct_sum, smul_eq_mul, hQ, sub_nonneg]
    exact sq_sum_le_card_mul_sum_sq

/-! ### Generic Affine Block-Vector Recursions & Transition Products -/

/-- Homogeneous linear block-vector recursion $\theta_{b,t+1} = J_t \theta_{b,t}$ started at
$\theta_0$. -/
@[expose] def genBias (J : ℕ → BlockMat d) (θ₀ : BlockVec d) : ℕ → BlockVec d
  | 0 => θ₀
  | t + 1 => J t *ᵥ genBias J θ₀ t

/-- Defining equation for `genBias` at zero. -/
@[simp] theorem genBias_zero (J : ℕ → BlockMat d) (θ₀ : BlockVec d) :
    genBias J θ₀ 0 = θ₀ := rfl

/-- Defining equation for `genBias` at successor step. -/
theorem genBias_succ (J : ℕ → BlockMat d) (θ₀ : BlockVec d) (t : ℕ) :
    genBias J θ₀ (t + 1) = J t *ᵥ genBias J θ₀ t := rfl

/-- Affine block-vector recursion $\theta_{v,t+1} = J_t \theta_{v,t} + \varepsilon_t$ started at
$0$. -/
@[expose] def genVar (J : ℕ → BlockMat d) (ε : ℕ → BlockVec d) : ℕ → BlockVec d
  | 0 => 0
  | t + 1 => J t *ᵥ genVar J ε t + ε t

/-- Defining equation for `genVar` at zero. -/
@[simp] theorem genVar_zero (J : ℕ → BlockMat d) (ε : ℕ → BlockVec d) :
    genVar J ε 0 = 0 := rfl

/-- Defining equation for `genVar` at successor step. -/
theorem genVar_succ (J : ℕ → BlockMat d) (ε : ℕ → BlockVec d) (t : ℕ) :
    genVar J ε (t + 1) = J t *ᵥ genVar J ε t + ε t := rfl

/-- Ordered transition matrix product $J_{j-1} \cdots J_i$ for $i \le j$, equal to $I$ when
$j \le i$. -/
@[expose] def genProd (J : ℕ → BlockMat d) : ℕ → ℕ → BlockMat d
  | 0, _ => 1
  | j + 1, i => if i ≤ j then J j * genProd J j i else 1

/-- Defining equation for `genProd` at zero. -/
@[simp] theorem genProd_zero (J : ℕ → BlockMat d) (i : ℕ) : genProd J 0 i = 1 := rfl

/-- Defining equation for `genProd` at successor step. -/
theorem genProd_succ_eq (J : ℕ → BlockMat d) (j i : ℕ) :
    genProd J (j + 1) i = if i ≤ j then J j * genProd J j i else 1 := rfl

@[simp] theorem genProd_self (J : ℕ → BlockMat d) (i : ℕ) : genProd J i i = 1 := by
  cases i with | zero => rfl | succ i => simp [genProd]

/-- Successor recurrence `genProd J (j + 1) i = J j * genProd J j i` for `i ≤ j`. -/
theorem genProd_succ (J : ℕ → BlockMat d) {i j : ℕ} (hij : i ≤ j) :
    genProd J (j + 1) i = J j * genProd J j i := by simp [genProd, hij]

/-- Semigroup composition law `genProd J j k * genProd J k i = genProd J j i`. -/
theorem genProd_mul (J : ℕ → BlockMat d) {i k j : ℕ} (hik : i ≤ k) (hkj : k ≤ j) :
    genProd J j k * genProd J k i = genProd J j i := by
  induction j, hkj using Nat.le_induction with
  | base => rw [genProd_self, Matrix.one_mul]
  | succ j hkj ih => rw [genProd_succ J hkj, genProd_succ J (hik.trans hkj), Matrix.mul_assoc, ih]

/-- General expansion of `genVar J ε t` starting from step `i ≤ t`. -/
theorem genVar_expansion (J : ℕ → BlockMat d) (ε : ℕ → BlockVec d) {i t : ℕ} (hit : i ≤ t) :
    genVar J ε t = genProd J t i *ᵥ genVar J ε i +
      ∑ k ∈ Finset.Ico i t, genProd J t (k + 1) *ᵥ ε k := by
  induction t, hit using Nat.le_induction with
  | base => simp [genProd_self]
  | succ t hit ih =>
    rw [genVar, ih, Matrix.mulVec_add, Matrix.mulVec_mulVec, ← genProd_succ J hit,
      Matrix.mulVec_sum, Finset.sum_Ico_succ_top hit, genProd_self, Matrix.one_mulVec, add_assoc]
    congr 2; exact Finset.sum_congr rfl fun k hk ↦ by
      rw [Matrix.mulVec_mulVec, ← genProd_succ J (Nat.succ_le_of_lt (Finset.mem_Ico.mp hk).2)]

/-- Step transition matrix extracted from the random sample block `S t`. -/
@[expose] def stepJ {ι E Ω' : Type*} (X : ι → Ω' → E) (S : ℕ → Finset ι)
    (JStep : ∀ t, (S t → E) → BlockMat d) (t : ℕ) (ω : Ω') : BlockMat d :=
  JStep t (fun idx ↦ X idx.1 ω)

/-- Defining equation for `stepJ`. -/
theorem stepJ_def {ι E Ω' : Type*} (X : ι → Ω' → E) (S : ℕ → Finset ι)
    (JStep : ∀ t, (S t → E) → BlockMat d) (t : ℕ) (ω : Ω') :
    stepJ X S JStep t ω = JStep t (fun idx ↦ X idx.1 ω) := rfl

/-! ### General Independent Affine Block-Vector Process Engine -/

section GeneralProcess

private lemma matIntegrable_outerBlock_of_diag {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω'}
    {w : Ω' → BlockVec d} (hD : ∀ r, Integrable (fun ω ↦ (w ω r) ^ 2) P)
    (hM : ∀ p q, AEStronglyMeasurable (fun ω ↦ outerBlock (w ω) (w ω) p q) P) :
    MatIntegrable P (fun ω ↦ outerBlock (w ω) (w ω)) := fun p q ↦
  (((hD p).add (hD q)).div_const 2).mono' (hM p q) (Filter.Eventually.of_forall fun ω ↦ by
    dsimp only [Pi.add_apply]; simp only [outerBlock_apply]; rw [Real.norm_eq_abs, abs_mul]
    nlinarith [sq_abs (w ω p), sq_abs (w ω q), sq_nonneg (|w ω p| - |w ω q|)])

private lemma matIntegrable_add_outer {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω'}
    {u v : Ω' → BlockVec d} (hu : MatIntegrable P (fun ω ↦ outerBlock (u ω) (u ω)))
    (hv : MatIntegrable P (fun ω ↦ outerBlock (v ω) (v ω)))
    (hM : ∀ p q, AEStronglyMeasurable (fun ω ↦ outerBlock (u ω + v ω) (u ω + v ω) p q) P) :
    MatIntegrable P (fun ω ↦ outerBlock (u ω + v ω) (u ω + v ω)) :=
  matIntegrable_outerBlock_of_diag (fun r ↦ (((hu.add hv).smul (2 : ℝ)) r r).mono'
    (by simpa only [outerBlock_apply, Pi.add_apply, sq] using hM r r)
    (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      simpa [outerBlock_apply, Pi.add_apply, sq] using
        LoewnerLE.diag_mono (outerBlock_add_le_two_mul (u ω) (v ω)) r)) hM

private lemma double_sum_split {M : Type*} [AddCommMonoid M] (C : ℕ → ℕ → M) (T : ℕ) :
    ∑ i ∈ Finset.range (T + 1), ∑ j ∈ Finset.range (T + 1), C i j =
      ∑ i ∈ Finset.range (T + 1), (C i i + (∑ j ∈ Finset.Ico (i + 1) (T + 1), C j i) +
        (∑ j ∈ Finset.Ico (i + 1) (T + 1), C i j)) := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Finset.sum_range_succ _ (T + 1), Finset.sum_range_succ _ (T + 1)]
    conv_lhs => enter [1, 2, i]; rw [Finset.sum_range_succ]
    rw [Finset.sum_add_distrib, ih, Finset.sum_range_succ _ (T + 1)]
    have hS : ∑ i ∈ Finset.range (T + 1), (C i i + (∑ j ∈ Finset.Ico (i + 1) (T + 2), C j i) +
        (∑ j ∈ Finset.Ico (i + 1) (T + 2), C i j)) =
        ∑ i ∈ Finset.range (T + 1), ((C i i + (∑ j ∈ Finset.Ico (i + 1) (T + 1), C j i) +
          (∑ j ∈ Finset.Ico (i + 1) (T + 1), C i j)) + C (T + 1) i + C i (T + 1)) :=
      Finset.sum_congr rfl fun i hi ↦ by
        have h := Nat.succ_le_of_lt (Finset.mem_range.mp hi)
        rw [Finset.sum_Ico_succ_top h, Finset.sum_Ico_succ_top h]; abel
    rw [hS]; simp only [Finset.Ico_self, Finset.sum_empty, Finset.sum_add_distrib, add_zero]; abel

section DepDef
variable {ι E Ω' : Type*} [MeasurableSpace E] {X : ι → Ω' → E} {S : ℕ → Finset ι}

private def Dep (X : ι → Ω' → E) (S : ℕ → Finset ι) (U : Finset ℕ) (F : Ω' → ℝ) : Prop :=
  ∃ φ : ((Σ u : U, S u.1) → E) → ℝ, Measurable φ ∧ ∀ ω, F ω = φ (fun idx ↦ X idx.2.1 ω)

private lemma Dep.const (c : ℝ) (U : Finset ℕ) : Dep X S U (fun _ ↦ c) :=
  ⟨fun _ ↦ c, measurable_const, fun _ ↦ rfl⟩

private lemma Dep.mono {U V : Finset ℕ} {F : Ω' → ℝ} (hUV : U ⊆ V) (h : Dep X S U F) :
    Dep X S V F := by
  obtain ⟨φ, hφ, hE⟩ := h
  exact ⟨fun w ↦ φ (fun idx ↦ w ⟨⟨idx.1.1, hUV idx.1.2⟩, idx.2⟩),
    hφ.comp (Measurable.of_eval fun _ ↦ measurable_pi_apply _), hE⟩

private lemma Dep.step {U : Finset ℕ} {t : ℕ} (ht : t ∈ U) {ψ : (S t → E) → ℝ}
    (hψ : Measurable ψ) : Dep X S U (fun ω ↦ ψ (fun idx ↦ X idx.1 ω)) :=
  ⟨fun w ↦ ψ (fun idx ↦ w ⟨⟨t, ht⟩, idx⟩),
    hψ.comp (Measurable.of_eval fun _ ↦ measurable_pi_apply _), fun _ ↦ rfl⟩

private lemma Dep.add {U : Finset ℕ} {F G : Ω' → ℝ} (hF : Dep X S U F) (hG : Dep X S U G) :
    Dep X S U (fun ω ↦ F ω + G ω) := by
  obtain ⟨φ, hφ, eφ⟩ := hF; obtain ⟨ψ, hψ, eψ⟩ := hG
  exact ⟨fun w ↦ φ w + ψ w, hφ.add hψ, fun ω ↦ by dsimp only; rw [eφ, eψ]⟩

private lemma Dep.mul {U : Finset ℕ} {F G : Ω' → ℝ} (hF : Dep X S U F) (hG : Dep X S U G) :
    Dep X S U (fun ω ↦ F ω * G ω) := by
  obtain ⟨φ, hφ, eφ⟩ := hF; obtain ⟨ψ, hψ, eψ⟩ := hG
  exact ⟨fun w ↦ φ w * ψ w, hφ.mul hψ, fun ω ↦ by dsimp only; rw [eφ, eψ]⟩

private lemma Dep.sum {κ : Type*} {s : Finset κ} {U : Finset ℕ} {F : κ → Ω' → ℝ}
    (hF : ∀ k ∈ s, Dep X S U (F k)) : Dep X S U (fun ω ↦ ∑ k ∈ s, F k ω) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using Dep.const (X := X) (S := S) 0 U
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self _ _)).add
      (ih fun k hk ↦ hF k (Finset.mem_insert_of_mem hk))

private lemma Dep.aesm [MeasurableSpace Ω'] {P : Measure Ω'} {U : Finset ℕ} {F : Ω' → ℝ}
    (hAE : ∀ idx, AEMeasurable (X idx) P) (hF : Dep X S U F) : AEStronglyMeasurable F P := by
  obtain ⟨φ, hφ, hE⟩ := hF; rw [show F = φ ∘ (fun ω idx ↦ X idx.2.1 ω) from funext hE]
  exact (hφ.comp_aemeasurable (AEMeasurable.of_eval fun idx ↦ hAE idx.2.1)).aestronglyMeasurable

private lemma Dep.indep_mul [MeasurableSpace Ω'] {P : Measure Ω'} (hInd : iIndepFun X P)
    (hAE : ∀ idx, AEMeasurable (X idx) P) (hDisj : ∀ s t, s ≠ t → Disjoint (S s) (S t))
    {U V : Finset ℕ} (hUV : Disjoint U V) {F G : Ω' → ℝ} (hF : Dep X S U F) (hG : Dep X S V G)
    (hIF : Integrable F P) (hIG : Integrable G P) :
    Integrable (fun ω ↦ F ω * G ω) P ∧ ∫ ω, F ω * G ω ∂P = (∫ ω, F ω ∂P) * ∫ ω, G ω ∂P := by
  classical
  obtain ⟨φ, hφ, eφ⟩ := hF; obtain ⟨ψ, hψ, eψ⟩ := hG
  have hSUV : Disjoint (U.biUnion S) (V.biUnion S) := Finset.disjoint_left.mpr fun _ hU hV ↦ by
    obtain ⟨u, hu, hxu⟩ := Finset.mem_biUnion.mp hU; obtain ⟨v, hv, hxv⟩ := Finset.mem_biUnion.mp hV
    exact Finset.disjoint_left.mp
      (hDisj u v fun hEq ↦ Finset.disjoint_left.mp hUV hu (hEq ▸ hv)) hxu hxv
  let φ' : (U.biUnion S → E) → ℝ :=
    fun w ↦ φ (fun idx ↦ w ⟨idx.2.1, Finset.mem_biUnion.mpr ⟨idx.1.1, idx.1.2, idx.2.2⟩⟩)
  let ψ' : (V.biUnion S → E) → ℝ :=
    fun w ↦ ψ (fun idx ↦ w ⟨idx.2.1, Finset.mem_biUnion.mpr ⟨idx.1.1, idx.1.2, idx.2.2⟩⟩)
  have hφ' : Measurable φ' := hφ.comp (Measurable.of_eval fun _ ↦ measurable_pi_apply _)
  have hψ' : Measurable ψ' := hψ.comp (Measurable.of_eval fun _ ↦ measurable_pi_apply _)
  have hI : IndepFun F G P := by
    rw [show F = φ' ∘ (fun ω (idx : U.biUnion S) ↦ X idx.1 ω) from funext eφ,
      show G = ψ' ∘ (fun ω (idx : V.biUnion S) ↦ X idx.1 ω) from funext eψ]
    exact (hInd.indepFun_finset₀ (U.biUnion S) (V.biUnion S) hSUV hAE).comp hφ' hψ'
  exact ⟨by simpa only [smul_eq_mul] using hI.integrable_smul hIF hIG,
    hI.integral_fun_mul_eq_mul_integral hIF.aestronglyMeasurable hIG.aestronglyMeasurable⟩

private lemma dep_genBias {JStep : ∀ t, (S t → E) → BlockMat d}
    (hJ : ∀ t p q, Measurable (fun u ↦ JStep t u p q)) (θ₀ : BlockVec d) (t : ℕ) (p : BlockIdx d) :
    Dep X S (Finset.range t) (fun ω ↦ genBias (stepJ X S JStep · ω) θ₀ t p) := by
  induction t generalizing p with
  | zero => exact Dep.const _ _
  | succ t ih =>
    simp only [genBias, Matrix.mulVec, dotProduct, stepJ]
    exact Dep.sum fun r _ ↦ (Dep.step (Finset.mem_range_succ_iff.mpr le_rfl) (hJ t p r)).mul
      ((ih r).mono (Finset.range_mono (Nat.le_succ t)))

private lemma dep_genProd {JStep : ∀ t, (S t → E) → BlockMat d}
    (hJ : ∀ t p q, Measurable (fun u ↦ JStep t u p q)) (j i : ℕ) (p q : BlockIdx d) :
    Dep X S (Finset.Ico i j) (fun ω ↦ genProd (stepJ X S JStep · ω) j i p q) := by
  induction j generalizing p q with
  | zero => exact Dep.const _ _
  | succ j ih =>
    by_cases hij : i ≤ j
    · simp only [genProd_succ _ hij, Matrix.mul_apply, stepJ]
      exact Dep.sum fun r _ ↦
        (Dep.step (Finset.mem_Ico.mpr ⟨hij, Nat.lt_succ_self j⟩) (hJ j p r)).mul
          ((ih r q).mono (Finset.Ico_subset_Ico_right (Nat.le_succ j)))
    · simpa only [genProd, hij, ↓reduceIte] using Dep.const (X := X) (S := S) _ _

private lemma dep_genVar {JStep : ∀ t, (S t → E) → BlockMat d}
    {ξStep : ∀ t, (S t → E) → BlockVec d} (hJ : ∀ t p q, Measurable (fun u ↦ JStep t u p q))
    (hξ : ∀ t p, Measurable (fun u ↦ ξStep t u p)) (t : ℕ) (p : BlockIdx d) :
    Dep X S (Finset.range t) (fun ω ↦
      genVar (stepJ X S JStep · ω) (fun s ↦ (s + 1 : ℝ) • ξStep s (fun idx ↦ X idx.1 ω)) t p) := by
  induction t generalizing p with
  | zero => exact Dep.const _ _
  | succ t ih =>
    have ht : t ∈ Finset.range (t + 1) := Finset.mem_range_succ_iff.mpr le_rfl
    simp only [genVar, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, stepJ]
    exact (Dep.sum fun r _ ↦ (Dep.step ht (hJ t p r)).mul
      ((ih r).mono (Finset.range_mono (Nat.le_succ t)))).add
      ((Dep.const _ _).mul (Dep.step ht (hξ t p)))
end DepDef

section Engine
variable {ι E Ω' : Type*} [MeasurableSpace E] [MeasurableSpace Ω'] {P : Measure Ω'}
  {X : ι → Ω' → E} {S : ℕ → Finset ι} {JStep : ∀ t, (S t → E) → BlockMat d}
  {T_op : BlockMat d → BlockMat d}

omit [MeasurableSpace E] in
private lemma integrable_stepJ_mul
    (hJQI : ∀ t Θ, MatIntegrable P (fun ω ↦ stepJ X S JStep t ω * Θ * (stepJ X S JStep t ω)ᵀ))
    (t : ℕ) (p r q s : BlockIdx d) :
    Integrable (fun ω ↦ stepJ X S JStep t ω p r * stepJ X S JStep t ω q s) P := by
  classical
  exact ((matIntegrable_iff P _).mp (hJQI t (Matrix.single r s 1)) p q).congr
    (Filter.Eventually.of_forall fun ω ↦ by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.single_apply, ite_and, mul_ite,
        mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte])

private lemma conj_indep_step (hInd : iIndepFun X P) (hAE : ∀ idx, AEMeasurable (X idx) P)
    (hDisj : ∀ s t, s ≠ t → Disjoint (S s) (S t))
    (hJM : ∀ t p q, Measurable (fun u ↦ JStep t u p q))
    (hJQI : ∀ t Θ, MatIntegrable P (fun ω ↦ stepJ X S JStep t ω * Θ * (stepJ X S JStep t ω)ᵀ))
    (hJQ : ∀ t Θ, expectMat P (fun ω ↦ stepJ X S JStep t ω * Θ * (stepJ X S JStep t ω)ᵀ) = T_op Θ)
    {F : Ω' → BlockMat d} (t : ℕ) (hIF : MatIntegrable P F)
    (hFM : ∀ r s, Dep X S (Finset.range t) (fun ω ↦ F ω r s)) :
    MatIntegrable P (fun ω ↦ stepJ X S JStep t ω * F ω * (stepJ X S JStep t ω)ᵀ) ∧
      expectMat P (fun ω ↦ stepJ X S JStep t ω * F ω * (stepJ X S JStep t ω)ᵀ) =
        T_op (expectMat P F) := by
  have hT : ∀ p q r s, Integrable (fun ω ↦ stepJ X S JStep t ω p r *
      stepJ X S JStep t ω q s * F ω r s) P ∧
      ∫ ω, stepJ X S JStep t ω p r * stepJ X S JStep t ω q s * F ω r s ∂P =
        (∫ ω, stepJ X S JStep t ω p r * stepJ X S JStep t ω q s ∂P) * ∫ ω, F ω r s ∂P :=
    fun p q r s ↦ Dep.indep_mul hInd hAE hDisj
      (Finset.disjoint_singleton_left.mpr Finset.notMem_range_self)
      ((Dep.step (Finset.mem_singleton_self t) (hJM t p r)).mul
        (Dep.step (Finset.mem_singleton_self t) (hJM t q s)))
      (hFM r s) (integrable_stepJ_mul hJQI t p r q s) (hIF r s)
  have hE : ∀ (M : BlockMat d) (ω : Ω') (p q : BlockIdx d),
      (stepJ X S JStep t ω * M * (stepJ X S JStep t ω)ᵀ) p q =
        ∑ s, ∑ r, (stepJ X S JStep t ω p r * stepJ X S JStep t ω q s) * M r s := fun M ω p q ↦ by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
  refine ⟨fun p q ↦ by
    simp_rw [hE _ _ p q]
    exact integrable_finsetSum _ fun s _ ↦ integrable_finsetSum _ fun r _ ↦ (hT p q r s).1, ?_⟩
  rw [← hJQ t (expectMat P F)]; refine Matrix.ext fun p q ↦ ?_
  simp only [expectMat_apply]; simp_rw [hE _ _ p q]
  rw [integral_finsetSum _ fun s _ ↦ integrable_finsetSum _ fun r _ ↦ (hT p q r s).1,
    integral_finsetSum _ fun s _ ↦ integrable_finsetSum _ fun r _ ↦
      (integrable_stepJ_mul hJQI t p r q s).mul_const _]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [integral_finsetSum _ fun r _ ↦ (hT p q r s).1,
    integral_finsetSum _ fun r _ ↦ (integrable_stepJ_mul hJQI t p r q s).mul_const _]
  exact Finset.sum_congr rfl fun r _ ↦ (hT p q r s).2.trans (integral_mul_const _ _).symm

/-- General homogeneous bias covariance integrability and operator recursion theorem for
independent block-sample streams. -/
theorem bias_engine [IsProbabilityMeasure P] (hInd : iIndepFun X P)
    (hAE : ∀ idx, AEMeasurable (X idx) P) (hDisj : ∀ s t, s ≠ t → Disjoint (S s) (S t))
    (hJM : ∀ t p q, Measurable (fun u ↦ JStep t u p q))
    (hJQI : ∀ t Θ, MatIntegrable P (fun ω ↦ stepJ X S JStep t ω * Θ * (stepJ X S JStep t ω)ᵀ))
    (hJQ : ∀ t Θ, expectMat P (fun ω ↦ stepJ X S JStep t ω * Θ * (stepJ X S JStep t ω)ᵀ) = T_op Θ)
    (θ₀ : BlockVec d) :
    let b := fun ω n ↦ genBias (stepJ X S JStep · ω) θ₀ n
    (∀ t, MatIntegrable P (fun ω ↦ outerBlock (b ω t) (b ω t))) ∧
      (∀ T, MatIntegrable P (fun ω ↦
        outerBlock (∑ k ∈ Finset.range (T + 1), b ω k) (∑ k ∈ Finset.range (T + 1), b ω k))) ∧
      (∀ s, expectMat P (fun ω ↦ outerBlock (b ω (s + 1)) (b ω (s + 1))) =
        T_op (expectMat P (fun ω ↦ outerBlock (b ω s) (b ω s)))) := by
  intro b
  have hS : ∀ s, MatIntegrable P (fun ω ↦ outerBlock (b ω s) (b ω s)) →
      MatIntegrable P (fun ω ↦ outerBlock (b ω (s + 1)) (b ω (s + 1))) ∧
      expectMat P (fun ω ↦ outerBlock (b ω (s + 1)) (b ω (s + 1))) =
        T_op (expectMat P (fun ω ↦ outerBlock (b ω s) (b ω s))) := fun s hI ↦ by
    simpa only [b, genBias, outerBlock_mulVec_mulVec] using
      conj_indep_step hInd hAE hDisj hJM hJQI hJQ s hI fun r q ↦ by
        simp_rw [outerBlock_apply]
        exact (dep_genBias (X := X) hJM θ₀ s r).mul (dep_genBias (X := X) hJM θ₀ s q)
  have hA : ∀ n, MatIntegrable P (fun ω ↦ outerBlock (b ω n) (b ω n)) := fun n ↦ by
    induction n with
    | zero => intro p q; simpa only [b, genBias] using integrable_const (outerBlock θ₀ θ₀ p q)
    | succ n ih => exact (hS n ih).1
  have hD : ∀ T r, Dep X S (Finset.range (T + 1))
      (fun ω ↦ (∑ k ∈ Finset.range (T + 1), b ω k) r) := fun T r ↦ by
    simp_rw [Finset.sum_apply]
    exact Dep.sum fun t ht ↦ (dep_genBias (X := X) hJM θ₀ t r).mono
      (Finset.range_mono (Finset.mem_range.mp ht).le)
  refine ⟨hA, fun T ↦ matIntegrable_outerBlock_of_diag (fun r ↦ ?_) (fun p q ↦ by
      simp_rw [outerBlock_apply]; exact ((hD T p).mul (hD T q)).aesm hAE), fun s ↦ (hS s (hA s)).2⟩
  have hB : Integrable (fun ω ↦ (((T + 1 : ℕ) : ℝ) • ∑ t ∈ Finset.range (T + 1),
      outerBlock (b ω t) (b ω t)) r r) P := by
    simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    exact (integrable_finsetSum _ fun t _ ↦ hA t r r).const_mul _
  exact hB.mono' (((hD T r).aesm hAE).pow 2) (Filter.Eventually.of_forall fun ω ↦ by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    simpa [outerBlock_apply, Finset.sum_apply, sq] using LoewnerLE.diag_mono
      (outerBlock_sum_le_card_mul_sum (Finset.range (T + 1)) (fun t ↦ b ω t)) r)

/-- General affine variance covariance integrability, step recursion, and cumulative variance sum
identity for independent block-sample streams. -/
theorem var_engine [IsProbabilityMeasure P] {ξStep : ∀ t, (S t → E) → BlockVec d}
    {A : BlockMat d} {M_op : BlockMat d → BlockMat d}
    (hInd : iIndepFun X P) (hAE : ∀ idx, AEMeasurable (X idx) P)
    (hDisj : ∀ s t, s ≠ t → Disjoint (S s) (S t))
    (hJM : ∀ t p q, Measurable (fun u ↦ JStep t u p q))
    (hJQI : ∀ t Θ, MatIntegrable P (fun ω ↦ stepJ X S JStep t ω * Θ * (stepJ X S JStep t ω)ᵀ))
    (hJQ : ∀ t Θ, expectMat P (fun ω ↦ stepJ X S JStep t ω * Θ * (stepJ X S JStep t ω)ᵀ) = T_op Θ)
    (hξM : ∀ t p, Measurable (fun u ↦ ξStep t u p)) (hJI : ∀ t, MatIntegrable P (stepJ X S JStep t))
    (hξI : ∀ t p, Integrable (fun ω ↦ ξStep t (fun idx ↦ X idx.1 ω) p) P)
    (hξZ : ∀ t p, ∫ ω, ξStep t (fun idx ↦ X idx.1 ω) p ∂P = 0)
    (hξOI : ∀ t, MatIntegrable P (fun ω ↦
      outerBlock (ξStep t (fun idx ↦ X idx.1 ω)) (ξStep t (fun idx ↦ X idx.1 ω))))
    (hJMean : ∀ t, expectMat P (stepJ X S JStep t) = A)
    (hTDec : ∀ Θ : BlockMat d, T_op Θ = A * Θ * Aᵀ + M_op Θ) :
    let J := stepJ X S JStep
    let ε := fun (t : ℕ) ω ↦ (t + 1 : ℝ) • ξStep t (fun idx ↦ X idx.1 ω)
    let g := fun ω n ↦ genVar (J · ω) (ε · ω) n
    (∀ t, MatIntegrable P (fun ω ↦ outerBlock (g ω t) (g ω t))) ∧
      (∀ T, MatIntegrable P (fun ω ↦
        outerBlock (∑ t ∈ Finset.range (T + 1), g ω t) (∑ t ∈ Finset.range (T + 1), g ω t))) ∧
      (∀ s, expectMat P (fun ω ↦ outerBlock (g ω (s + 1)) (g ω (s + 1))) =
        T_op (expectMat P (fun ω ↦ outerBlock (g ω s) (g ω s))) +
          expectMat P (fun ω ↦ outerBlock (ε s ω) (ε s ω))) ∧
      (∀ T, expectMat P (fun ω ↦
        outerBlock (∑ t ∈ Finset.range (T + 1), g ω t) (∑ t ∈ Finset.range (T + 1), g ω t)) =
        ∑ m ∈ Finset.range T, (∑ j ∈ Finset.range (T - m), A ^ j) *
          (M_op (expectMat P (fun ω ↦ outerBlock (g ω m) (g ω m))) +
            expectMat P (fun ω ↦ outerBlock (ε m ω) (ε m ω))) *
          (∑ j ∈ Finset.range (T - m), A ^ j)ᵀ) := by
  intro J ε g
  have hJZ : ∀ t p, Integrable (fun ω ↦ g ω t p) P ∧ ∫ ω, g ω t p ∂P = 0 := fun t ↦ by
    induction t with
    | zero => intro p; simp [g]
    | succ t ih =>
      intro p
      have hT : ∀ r, Integrable (fun ω ↦ J t ω p r * g ω t r) P ∧
          ∫ ω, J t ω p r * g ω t r ∂P = 0 := fun r ↦ by
        obtain ⟨hI, hEv⟩ := Dep.indep_mul hInd hAE hDisj
          (Finset.disjoint_singleton_left.mpr Finset.notMem_range_self)
          (Dep.step (Finset.mem_singleton_self t) (hJM t p r)) (dep_genVar (X := X) hJM hξM t r)
          (hJI t p r) (ih r).1
        exact ⟨hI, hEv.trans (by rw [(ih r).2, mul_zero])⟩
      have hεI : Integrable (fun ω ↦ ε t ω p) P := (hξI t p).const_mul (t + 1 : ℝ)
      have hεZ : ∫ ω, ε t ω p ∂P = 0 := by
        simp only [ε, Pi.smul_apply, smul_eq_mul, integral_const_mul, hξZ t p, mul_zero]
      simp only [g, genVar, Pi.add_apply, Matrix.mulVec, dotProduct]
      have hSI : Integrable (fun ω ↦ ∑ r, J t ω p r * g ω t r) P :=
        integrable_finsetSum _ fun r _ ↦ (hT r).1
      refine ⟨hSI.add hεI, ?_⟩
      rw [integral_add hSI hεI, integral_finsetSum _ fun r _ ↦ (hT r).1, hεZ, add_zero]
      exact Finset.sum_eq_zero fun r _ ↦ (hT r).2
  have hJεI : ∀ t p q r, Integrable (fun ω ↦ J t ω p r * ε t ω q) P := fun t p q r ↦ by
    have h1 : Integrable (fun ω ↦ J t ω p r ^ 2) P := by
      simpa only [sq] using integrable_stepJ_mul hJQI t p r p r
    have h2 : Integrable (fun ω ↦ ε t ω q ^ 2) P := by
      rw [show (fun ω ↦ ε t ω q ^ 2) = fun ω ↦ (t + 1 : ℝ) ^ 2 *
          outerBlock (ξStep t (fun idx ↦ X idx.1 ω)) (ξStep t (fun idx ↦ X idx.1 ω)) q q by
        ext ω; simp [ε, outerBlock_apply]; ring]
      exact (hξOI t q q).const_mul _
    refine ((h1.add h2).div_const 2).mono'
      (((Dep.step (X := X) (Finset.mem_singleton_self t) (hJM t p r)).mul
        ((Dep.const (t + 1 : ℝ) _).mul
          (Dep.step (Finset.mem_singleton_self t) (hξM t q)))).aesm hAE)
      (Filter.Eventually.of_forall fun ω ↦ by
        dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs, abs_mul]
        nlinarith [sq_abs (J t ω p r), sq_abs (ε t ω q), sq_nonneg (|J t ω p r| - |ε t ω q|)])
  have hIndMVZ : ∀ {U V : Finset ℕ} (_ : Disjoint U V) {M : Ω' → BlockMat d} {u v : Ω' → BlockVec d}
      (_ : ∀ p q r, Dep X S U (fun ω ↦ M ω p r * u ω q)) (_ : ∀ r, Dep X S V (fun ω ↦ v ω r))
      (_ : ∀ p q r, Integrable (fun ω ↦ M ω p r * u ω q) P)
      (_ : ∀ r, Integrable (fun ω ↦ v ω r) P) (_ : ∀ r, ∫ ω, v ω r ∂P = 0),
      MatIntegrable P (fun ω ↦ outerBlock (M ω *ᵥ v ω) (u ω)) ∧
        expectMat P (fun ω ↦ outerBlock (M ω *ᵥ v ω) (u ω)) = 0 := by
    intro U V hUV M u v hDM hDV hIM hIV hZV
    have hT : ∀ p q r, Integrable (fun ω ↦ (M ω p r * u ω q) * v ω r) P ∧
        ∫ ω, (M ω p r * u ω q) * v ω r ∂P = 0 := fun p q r ↦ by
      obtain ⟨hI, hE⟩ := Dep.indep_mul hInd hAE hDisj hUV (hDM p q r) (hDV r) (hIM p q r) (hIV r)
      exact ⟨hI, by rw [hE, hZV r, mul_zero]⟩
    have hEq : ∀ (ω : Ω') (p q : BlockIdx d),
        outerBlock (M ω *ᵥ v ω) (u ω) p q = ∑ r, (M ω p r * u ω q) * v ω r := fun ω p q ↦ by
      simp only [outerBlock_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
      exact Finset.sum_congr rfl fun r _ ↦ by ring
    refine ⟨fun p q ↦ by simp_rw [hEq _ p q]; exact integrable_finsetSum _ fun r _ ↦ (hT p q r).1,
      Matrix.ext fun p q ↦ ?_⟩
    simp only [expectMat_apply, Matrix.zero_apply]; simp_rw [hEq _ p q]
    rw [integral_finsetSum _ fun r _ ↦ (hT p q r).1]
    exact Finset.sum_eq_zero fun r _ ↦ (hT p q r).2
  have hSV : ∀ s, MatIntegrable P (fun ω ↦ outerBlock (g ω s) (g ω s)) →
      MatIntegrable P (fun ω ↦ outerBlock (g ω (s + 1)) (g ω (s + 1))) ∧
      expectMat P (fun ω ↦ outerBlock (g ω (s + 1)) (g ω (s + 1))) =
        T_op (expectMat P (fun ω ↦ outerBlock (g ω s) (g ω s))) +
          expectMat P (fun ω ↦ outerBlock (ε s ω) (ε s ω)) := fun s hIS ↦ by
    have hM := conj_indep_step hInd hAE hDisj hJM hJQI hJQ s hIS fun r q ↦ by
      simp_rw [outerBlock_apply]
      exact (dep_genVar (X := X) hJM hξM s r).mul (dep_genVar (X := X) hJM hξM s q)
    have hCL := hIndMVZ (Finset.disjoint_singleton_left.mpr Finset.notMem_range_self)
      (M := J s) (u := ε s) (v := fun ω ↦ g ω s)
      (fun p q r ↦ (Dep.step (Finset.mem_singleton_self s) (hJM s p r)).mul
        ((Dep.const (s + 1 : ℝ) _).mul (Dep.step (Finset.mem_singleton_self s) (hξM s q))))
      (fun r ↦ dep_genVar (X := X) hJM hξM s r) (hJεI s) (fun r ↦ (hJZ s r).1)
      (fun r ↦ (hJZ s r).2)
    have hCR : MatIntegrable P (fun ω ↦ outerBlock (ε s ω) (J s ω *ᵥ g ω s)) ∧
        expectMat P (fun ω ↦ outerBlock (ε s ω) (J s ω *ᵥ g ω s)) = 0 := by
      rw [show (fun ω ↦ outerBlock (ε s ω) (J s ω *ᵥ g ω s)) =
          fun ω ↦ (outerBlock (J s ω *ᵥ g ω s) (ε s ω))ᵀ from
        funext fun _ ↦ (outerBlock_transpose _ _).symm]
      exact ⟨hCL.1.transpose, by rw [← expectMat_transpose, hCL.2, transpose_zero]⟩
    have hεI : MatIntegrable P (fun ω ↦ outerBlock (ε s ω) (ε s ω)) := fun p q ↦ by
      simpa only [ε, outerBlock_smul_left, outerBlock_smul_right, Matrix.smul_apply, smul_eq_mul]
        using ((hξOI s p q).const_mul _).const_mul _
    rw [show (fun ω ↦ outerBlock (g ω (s + 1)) (g ω (s + 1))) = fun ω ↦
        ((J s ω * outerBlock (g ω s) (g ω s) * (J s ω)ᵀ + outerBlock (J s ω *ᵥ g ω s) (ε s ω)) +
          outerBlock (ε s ω) (J s ω *ᵥ g ω s)) + outerBlock (ε s ω) (ε s ω) from funext fun ω ↦ by
      simp only [g, genVar, outerBlock_add_left, outerBlock_add_right, outerBlock_mulVec_mulVec]
      abel]
    have h12 := hM.1.add hCL.1; have h123 := h12.add hCR.1
    refine ⟨h123.add hεI, ?_⟩
    rw [expectMat_add P h123 hεI, expectMat_add P h12 hCR.1, expectMat_add P hM.1 hCL.1,
      hM.2, hCL.2, hCR.2, add_zero, add_zero]
  have hVI : ∀ n, MatIntegrable P (fun ω ↦ outerBlock (g ω n) (g ω n)) := fun n ↦ by
    induction n with | zero => intro _ _; simp [g] | succ n ih => exact (hSV n ih).1
  have hIndMM : ∀ {U V : Finset ℕ} (_ : Disjoint U V) {M N : Ω' → BlockMat d}
      (_ : ∀ p r, Dep X S U (fun ω ↦ M ω p r)) (_ : ∀ r q, Dep X S V (fun ω ↦ N ω r q))
      (_ : MatIntegrable P M) (_ : MatIntegrable P N),
      MatIntegrable P (fun ω ↦ M ω * N ω) ∧
        expectMat P (fun ω ↦ M ω * N ω) = expectMat P M * expectMat P N := by
    intro U V hUV M N hDM hDN hIM hIN
    have hT := fun p q r ↦ Dep.indep_mul hInd hAE hDisj hUV (hDM p r) (hDN r q) (hIM p r) (hIN r q)
    refine ⟨fun p q ↦ by simp only [Matrix.mul_apply]; exact integrable_finsetSum _ fun r _ ↦
        (hT p q r).1, Matrix.ext fun p q ↦ ?_⟩
    simp only [expectMat_apply, Matrix.mul_apply]
    rw [integral_finsetSum _ fun r _ ↦ (hT p q r).1]
    exact Finset.sum_congr rfl fun r _ ↦ (hT p q r).2
  have hProd : ∀ {i j : ℕ}, i ≤ j → MatIntegrable P (fun ω ↦ genProd (J · ω) j i) ∧
      expectMat P (fun ω ↦ genProd (J · ω) j i) = A ^ (j - i) := fun {i j} hij ↦ by
    induction j, hij using Nat.le_induction with
    | base =>
      simp_rw [genProd_self, Nat.sub_self, pow_zero]
      exact ⟨fun _ _ ↦ integrable_const _, expectMat_const P (1 : BlockMat d)⟩
    | succ j hij ih =>
      have hM := hIndMM (M := J j) (Finset.disjoint_singleton_left.mpr Finset.right_notMem_Ico)
        (fun p r ↦ Dep.step (Finset.mem_singleton_self j) (hJM j p r))
        (fun r q ↦ dep_genProd (X := X) hJM j i r q) (hJI j) ih.1
      simp_rw [genProd_succ _ hij]
      exact ⟨hM.1, by rw [hM.2, hJMean j, ih.2, Nat.succ_sub hij, pow_succ']⟩
  have hCross : ∀ {i j : ℕ}, i ≤ j → MatIntegrable P (fun ω ↦ outerBlock (g ω j) (g ω i)) ∧
      expectMat P (fun ω ↦ outerBlock (g ω j) (g ω i)) =
        A ^ (j - i) * expectMat P (fun ω ↦ outerBlock (g ω i) (g ω i)) := fun {i j} hij ↦ by
    have hPji := hProd hij
    have hT1 := hIndMM (N := fun ω ↦ outerBlock (g ω i) (g ω i))
      (Finset.disjoint_left.mpr fun s hs hr ↦
        not_lt_of_ge (Finset.mem_Ico.mp hs).1 (Finset.mem_range.mp hr))
      (fun p r ↦ dep_genProd (X := X) hJM j i p r)
      (fun r q ↦ by
        simp_rw [outerBlock_apply]
        exact (dep_genVar (X := X) hJM hξM i r).mul (dep_genVar (X := X) hJM hξM i q))
      hPji.1 (hVI i)
    rw [hPji.2] at hT1
    have hNT : ∀ k ∈ Finset.Ico i j,
        MatIntegrable P (fun ω ↦ outerBlock (genProd (J · ω) j (k + 1) *ᵥ ε k ω) (g ω i)) ∧
        expectMat P (fun ω ↦ outerBlock (genProd (J · ω) j (k + 1) *ᵥ ε k ω) (g ω i)) = 0 := by
      intro k hk; obtain ⟨hik, hkj⟩ := Finset.mem_Ico.mp hk
      have hPk := hProd (Nat.succ_le_of_lt hkj)
      refine hIndMVZ (U := Finset.Ico (k + 1) j ∪ Finset.range i) (V := {k})
        (Finset.disjoint_singleton_right.mpr fun h ↦ by
          rcases Finset.mem_union.mp h with h1 | h2
          · have := (Finset.mem_Ico.mp h1).1; omega
          · have := Finset.mem_range.mp h2; omega)
        (fun p q r ↦ ((dep_genProd (X := X) hJM j (k + 1) p r).mono Finset.subset_union_left).mul
          ((dep_genVar (X := X) hJM hξM i q).mono Finset.subset_union_right))
        (fun r ↦ (Dep.const (k + 1 : ℝ) _).mul
          (Dep.step (Finset.mem_singleton_self k) (hξM k r)))
        (fun p q r ↦ (Dep.indep_mul hInd hAE hDisj (Finset.disjoint_left.mpr fun s hs hr ↦
          not_lt_of_ge (hik.trans (Nat.le_of_succ_le (Finset.mem_Ico.mp hs).1))
            (Finset.mem_range.mp hr)) (dep_genProd (X := X) hJM j (k + 1) p r)
          (dep_genVar (X := X) hJM hξM i q) (hPk.1 p r) (hJZ i q).1).1)
        (fun r ↦ (hξI k r).const_mul (k + 1 : ℝ))
        (fun r ↦ by
          simp only [ε, Pi.smul_apply, smul_eq_mul, integral_const_mul, hξZ k r, mul_zero])
    rw [show (fun ω ↦ outerBlock (g ω j) (g ω i)) = fun ω ↦
        genProd (J · ω) j i * outerBlock (g ω i) (g ω i) +
        ∑ k ∈ Finset.Ico i j, outerBlock (genProd (J · ω) j (k + 1) *ᵥ ε k ω) (g ω i) from
      funext fun ω ↦ by
        dsimp only [g]; rw [genVar_expansion (J · ω) (ε · ω) hij, outerBlock_add_left,
          outerBlock_mulVec_left, outerBlock_sum_left]]
    have hSI : MatIntegrable P (fun ω ↦
        ∑ k ∈ Finset.Ico i j, outerBlock (genProd (J · ω) j (k + 1) *ᵥ ε k ω) (g ω i)) :=
      fun p q ↦ by
        simp only [Matrix.sum_apply]; exact integrable_finsetSum _ fun k hk ↦ (hNT k hk).1 p q
    refine ⟨hT1.1.add hSI, ?_⟩
    rw [expectMat_add P hT1.1 hSI, hT1.2, show expectMat P (fun ω ↦
        ∑ k ∈ Finset.Ico i j, outerBlock (genProd (J · ω) j (k + 1) *ᵥ ε k ω) (g ω i)) = 0 from
      Matrix.ext fun p q ↦ by
        simp only [expectMat_apply, Matrix.sum_apply, Matrix.zero_apply]
        rw [integral_finsetSum _ fun k hk ↦ (hNT k hk).1 p q]
        exact Finset.sum_eq_zero fun k hk ↦ by
          simpa [expectMat_apply] using congr_fun (congr_fun (hNT k hk).2 p) q, add_zero]
  have hCS : ∀ i j, MatIntegrable P (fun ω ↦ outerBlock (g ω i) (g ω j)) := fun i j ↦ by
    rcases le_total j i with hji | hij
    · exact (hCross hji).1
    · rw [show (fun ω ↦ outerBlock (g ω i) (g ω j)) = fun ω ↦ (outerBlock (g ω j) (g ω i))ᵀ from
        funext fun _ ↦ (outerBlock_transpose _ _).symm]
      exact (hCross hij).1.transpose
  refine ⟨hVI, fun T p q ↦ by
      simp_rw [outerBlock_sum_left, outerBlock_sum_right, Matrix.sum_apply]
      exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hCS i j p q,
    fun s ↦ (hSV s (hVI s)).2, fun T ↦ ?_⟩
  let V : ℕ → BlockMat d := fun i ↦ expectMat P (fun ω ↦ outerBlock (g ω i) (g ω i))
  let C : ℕ → ℕ → BlockMat d := fun i j ↦ expectMat P (fun ω ↦ outerBlock (g ω i) (g ω j))
  let Sp : ℕ → BlockMat d := fun n ↦ ∑ j ∈ Finset.range n, A ^ j
  have hCij : ∀ {i j}, i ≤ j → C i j = V i * (A ^ (j - i))ᵀ := fun {i j} hij ↦ by
    change expectMat P (fun ω ↦ outerBlock (g ω i) (g ω j)) = _
    rw [show (fun ω ↦ outerBlock (g ω i) (g ω j)) = fun ω ↦ (outerBlock (g ω j) (g ω i))ᵀ from
        funext fun _ ↦ (outerBlock_transpose _ _).symm, ← expectMat_transpose, (hCross hij).2,
      Matrix.transpose_mul, show (V i)ᵀ = V i by
        dsimp only [V]; rw [expectMat_transpose]; congr 1; funext ω; exact outerBlock_transpose _ _]
  rw [show expectMat P (fun ω ↦ outerBlock (∑ t ∈ Finset.range (T + 1), g ω t)
        (∑ t ∈ Finset.range (T + 1), g ω t)) =
      ∑ i ∈ Finset.range (T + 1), ∑ j ∈ Finset.range (T + 1), C i j from Matrix.ext fun p q ↦ by
        simp_rw [expectMat_apply, outerBlock_sum_left, outerBlock_sum_right, Matrix.sum_apply]
        rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hCS i j p q]
        exact Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦ hCS i j p q,
    double_sum_split C T, Finset.sum_range_succ']
  simp only [show ∀ j, C j 0 = 0 from fun j ↦ by simp [C, g],
    show ∀ j, C 0 j = 0 from fun j ↦ by simp [C, g], Finset.sum_const_zero, add_zero]
  have hIco : ∀ m ∈ Finset.range T,
      ∑ j ∈ Finset.Ico (m + 2) (T + 1), A ^ (j - (m + 1)) = Sp (T - 1 - m) * A := fun m hm ↦ by
    have := Finset.mem_range.mp hm
    rw [Finset.sum_Ico_eq_sum_range, show T + 1 - (m + 2) = T - 1 - m by omega]
    simp only [Sp, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [show m + 2 + k - (m + 1) = k + 1 by omega, pow_succ]
  rw [show ∑ m ∈ Finset.range T,
        (C (m + 1) (m + 1) + (∑ j ∈ Finset.Ico (m + 2) (T + 1), C j (m + 1)) +
          (∑ j ∈ Finset.Ico (m + 2) (T + 1), C (m + 1) j)) =
      ∑ m ∈ Finset.range T, (Sp (T - m) * V (m + 1) * (Sp (T - m))ᵀ -
        (Sp (T - 1 - m) * A) * V (m + 1) * (Sp (T - 1 - m) * A)ᵀ) from
    Finset.sum_congr rfl fun m hm ↦ by
      have := Finset.mem_range.mp hm
      have hL : ∑ j ∈ Finset.Ico (m + 2) (T + 1), C j (m + 1) =
          (Sp (T - 1 - m) * A) * V (m + 1) := by
        rw [← hIco m hm, Finset.sum_mul]; exact Finset.sum_congr rfl fun j hj ↦
          (hCross (Nat.le_of_succ_le (Finset.mem_Ico.mp hj).1)).2
      have hR : ∑ j ∈ Finset.Ico (m + 2) (T + 1), C (m + 1) j =
          V (m + 1) * (Sp (T - 1 - m) * A)ᵀ := by
        rw [← hIco m hm, transpose_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun j hj ↦
          hCij (Nat.le_of_succ_le (Finset.mem_Ico.mp hj).1)
      have hSpS : ∀ n, Sp (n + 1) = 1 + Sp n * A := fun n ↦ by
        simp only [Sp, Finset.sum_range_succ', pow_zero, Finset.sum_mul, pow_succ, add_comm]
      rw [show C (m + 1) (m + 1) = V (m + 1) from rfl, hL, hR,
        show T - m = (T - 1 - m) + 1 by omega, hSpS]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.transpose_add, transpose_one,
        Matrix.one_mul, Matrix.mul_one]; abel,
    Finset.sum_sub_distrib, show ∑ m ∈ Finset.range T,
      (Sp (T - 1 - m) * A) * V (m + 1) * (Sp (T - 1 - m) * A)ᵀ =
      ∑ m ∈ Finset.range T, Sp (T - m) * (A * V m * Aᵀ) * (Sp (T - m))ᵀ from by
    rcases Nat.eq_zero_or_pos T with rfl | hTp
    · simp
    · obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hTp.ne'
      rw [Finset.sum_range_succ, show N + 1 - 1 - N = 0 by omega, show Sp 0 = 0 by simp [Sp],
        Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul, add_zero]
      conv_rhs => rw [Finset.sum_range_succ', show V 0 = 0 by simp [V, g, genVar], Matrix.mul_zero,
        Matrix.zero_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero]
      exact Finset.sum_congr rfl fun m _ ↦ by
        rw [show N + 1 - 1 - m = N + 1 - (m + 1) by omega, Matrix.transpose_mul]
        simp only [Matrix.mul_assoc], ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun m _ ↦ by
    have hSt := (hSV m (hVI m)).2; change V (m + 1) = T_op (V m) + _ at hSt
    rw [← Matrix.sub_mul, ← Matrix.mul_sub, hSt, hTDec (V m), add_assoc, add_sub_cancel_left]

/-- Entrywise matrix integrability of outer products of combined bias and variance iterates and
their cumulative sums. -/
theorem matIntegrable_genBias_add_genVar {ξStep : ∀ t, (S t → E) → BlockVec d}
    (hAE : ∀ idx, AEMeasurable (X idx) P) (hJM : ∀ t p q, Measurable (fun u ↦ JStep t u p q))
    (hξM : ∀ t p, Measurable (fun u ↦ ξStep t u p)) (θ₀ : BlockVec d) :
    let b := fun ω n ↦ genBias (stepJ X S JStep · ω) θ₀ n
    let g := fun ω n ↦
      genVar (stepJ X S JStep · ω) (fun s ↦ (s + 1 : ℝ) • ξStep s (fun idx ↦ X idx.1 ω)) n
    (∀ t, MatIntegrable P (fun ω ↦ outerBlock (b ω t) (b ω t)) →
      MatIntegrable P (fun ω ↦ outerBlock (g ω t) (g ω t)) →
      MatIntegrable P (fun ω ↦ outerBlock (b ω t + g ω t) (b ω t + g ω t))) ∧
    (∀ T, MatIntegrable P (fun ω ↦ outerBlock (∑ t ∈ Finset.range (T + 1), b ω t)
        (∑ t ∈ Finset.range (T + 1), b ω t)) →
      MatIntegrable P (fun ω ↦ outerBlock (∑ t ∈ Finset.range (T + 1), g ω t)
        (∑ t ∈ Finset.range (T + 1), g ω t)) →
      MatIntegrable P (fun ω ↦ outerBlock
        ((∑ t ∈ Finset.range (T + 1), b ω t) + ∑ t ∈ Finset.range (T + 1), g ω t)
        ((∑ t ∈ Finset.range (T + 1), b ω t) + ∑ t ∈ Finset.range (T + 1), g ω t))) := by
  have h1 : ∀ t p, Dep X S (Finset.range t)
      (fun ω ↦ genBias (stepJ X S JStep · ω) θ₀ t p + genVar (stepJ X S JStep · ω)
        (fun s ↦ (s + 1 : ℝ) • ξStep s (fun idx ↦ X idx.1 ω)) t p) :=
    fun t p ↦ (dep_genBias (X := X) hJM θ₀ t p).add (dep_genVar (X := X) hJM hξM t p)
  have h2 : ∀ T p, Dep X S (Finset.range (T + 1))
      (fun ω ↦ (∑ t ∈ Finset.range (T + 1), genBias (stepJ X S JStep · ω) θ₀ t) p +
        (∑ t ∈ Finset.range (T + 1), genVar (stepJ X S JStep · ω)
          (fun s ↦ (s + 1 : ℝ) • ξStep s (fun idx ↦ X idx.1 ω)) t) p) := fun T p ↦ by
    simp_rw [Finset.sum_apply]
    exact (Dep.sum fun t ht ↦ (dep_genBias (X := X) hJM θ₀ t p).mono
      (Finset.range_mono (Finset.mem_range.mp ht).le)).add
      (Dep.sum fun t ht ↦ (dep_genVar (X := X) hJM hξM t p).mono
        (Finset.range_mono (Finset.mem_range.mp ht).le))
  exact ⟨fun t hb hg ↦ matIntegrable_add_outer hb hg fun p q ↦ by
      simp_rw [outerBlock_apply, Pi.add_apply]; exact ((h1 t p).mul (h1 t q)).aesm hAE,
    fun T hb hg ↦ matIntegrable_add_outer hb hg fun p q ↦ by
      simp_rw [outerBlock_apply, Pi.add_apply]; exact ((h2 T p).mul (h2 T q)).aesm hAE⟩
end Engine

private lemma finset_sum_of_add_hom {M : Type*} [AddCommGroup M] (L : M → M)
    (hLAdd : ∀ A B, L (A + B) = L A + L B) (s : Finset ℕ) (g : ℕ → M) :
    L (∑ k ∈ s, g k) = ∑ k ∈ s, L (g k) := by
  induction s using Finset.cons_induction with
  | empty =>
    simpa using add_left_cancel (show L 0 + L 0 = L 0 + 0 by rw [← hLAdd, add_zero, add_zero])
  | cons a s _ ih => rw [Finset.sum_cons, Finset.sum_cons, hLAdd, ih]

/-- Discrete Duhamel formula for `C (s + 1) = L (C s) + K (C s)`. -/
theorem duhamel_iterate_eq {M : Type*} [AddCommGroup M] (L K : M → M)
    (hLAdd : ∀ A B, L (A + B) = L A + L B) (C : ℕ → M)
    (hRec : ∀ s, C (s + 1) = L (C s) + K (C s)) (t : ℕ) :
    C t = L^[t] (C 0) + ∑ k ∈ Finset.range t, L^[t - 1 - k] (K (C k)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [hRec t]; nth_rw 1 [ih]
    rw [hLAdd, ← Function.iterate_succ_apply' L t, finset_sum_of_add_hom L hLAdd,
      Finset.sum_range_succ _ t, show t + 1 - 1 - t = 0 by omega, Function.iterate_zero, id_eq,
      add_assoc]
    congr 2; exact Finset.sum_congr rfl fun k hk ↦ by
      have := Finset.mem_range.mp hk
      rw [← Function.iterate_succ_apply' L, show (t - 1 - k).succ = t + 1 - 1 - k by omega]

/-- Reflected discrete Duhamel formula for `C (t + 1)` under splitting `T_op = L + M`. -/
theorem duhamel_shift_of_opT (T_op L M : BlockMat d → BlockMat d)
    (hLAdd : ∀ A B, L (A + B) = L A + L B) (hDecomp : ∀ Θ, T_op Θ = L Θ + M Θ)
    (C : ℕ → BlockMat d) (C₀ : BlockMat d) (hC0 : C 0 = C₀)
    (hRec : ∀ s, C (s + 1) = T_op (C s)) (t : ℕ) :
    C (t + 1) = L^[t + 1] C₀ + ∑ k ∈ Finset.range (t + 1), L^[k] (M (C (t - k))) := by
  rw [← hC0, duhamel_iterate_eq L M hLAdd C (fun s ↦ by rw [hRec s, hDecomp]) (t + 1)]
  congr 1; rw [← Finset.sum_range_reflect (fun k ↦ L^[t + 1 - 1 - k] (M (C k))) (t + 1)]
  exact Finset.sum_congr rfl fun k hk ↦ by
    have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [show t + 1 - 1 - (t + 1 - 1 - k) = k by omega, show t + 1 - 1 - k = t - k by omega]

/-- Discrete Duhamel formula for `V (s + 1) = L (V s) + E s` starting at `V 0 = 0`. -/
theorem affine_zero_iterate_eq {M : Type*} [AddCommGroup M] (L : M → M)
    (hLAdd : ∀ A B, L (A + B) = L A + L B) (V E : ℕ → M) (hV0 : V 0 = 0)
    (hRec : ∀ s, V (s + 1) = L (V s) + E s) (t : ℕ) :
    V t = ∑ k ∈ Finset.range t, L^[k] (E (t - 1 - k)) := by
  induction t with
  | zero => simpa using hV0
  | succ t ih =>
    rw [hRec t, ih, finset_sum_of_add_hom L hLAdd,
      Finset.sum_range_succ' (fun k ↦ L^[k] (E (t + 1 - 1 - k))) t]
    simp only [Nat.add_sub_cancel, Function.iterate_zero, id_eq]; congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [← Function.iterate_succ_apply' L, show t - (k + 1) = t - 1 - k by omega]

/-- Expected block Cauchy-Schwarz inequality
$\mathbb{E}[(u + v) \otimes (u + v)] \preccurlyeq 2(\mathbb{E}[u \otimes u] + \mathbb{E}[v
\otimes v])$. -/
theorem expectMat_outerBlock_add_le_two_mul {Ω' : Type*} [MeasurableSpace Ω'] {P : Measure Ω'}
    {u v : Ω' → BlockVec d} (hu : MatIntegrable P (fun ω ↦ outerBlock (u ω) (u ω)))
    (hv : MatIntegrable P (fun ω ↦ outerBlock (v ω) (v ω)))
    (huv : MatIntegrable P (fun ω ↦ outerBlock (u ω + v ω) (u ω + v ω))) :
    LoewnerLE (expectMat P (fun ω ↦ outerBlock (u ω + v ω) (u ω + v ω)))
      ((2 : ℝ) • (expectMat P (fun ω ↦ outerBlock (u ω) (u ω)) +
        expectMat P (fun ω ↦ outerBlock (v ω) (v ω)))) := by
  rw [← expectMat_add P hu hv, ← expectMat_smul]
  exact expectMat_loewnerLE P (fun ω ↦ outerBlock_add_le_two_mul (u ω) (v ω))
    huv ((hu.add hv).smul 2)

/-- Loewner partial-sum upper bound for linear positive iterates weighted by $(s + 1)^2 c$. -/
theorem loewnerLE_sum_iterate_of_bound (L : BlockMat d → BlockMat d)
    (hLS : ∀ (c : ℝ) (M : BlockMat d), L (c • M) = c • L M)
    (hLP : ∀ {M : BlockMat d}, M.PosSemidef → (L M).PosSemidef)
    (hLM : ∀ {M N : BlockMat d}, LoewnerLE M N → LoewnerLE (L M) (L N))
    (E : ℕ → BlockMat d) (Ξ : BlockMat d) (hΞ : Ξ.PosSemidef) {c : ℝ} (hc : 0 ≤ c)
    (hE : ∀ s, LoewnerLE (E s) (((s + 1 : ℝ) ^ 2 * c) • Ξ)) (t : ℕ) :
    LoewnerLE (∑ k ∈ Finset.range t, L^[k] (E (t - 1 - k)))
      (((t : ℝ) ^ 2 * c) • ∑ k ∈ Finset.range t, L^[k] Ξ) := by
  have hIS : ∀ (k : ℕ) (r : ℝ) (M : BlockMat d), L^[k] (r • M) = r • L^[k] M := fun k ↦ by
    induction k with
    | zero => intro _ _; rfl
    | succ k ih =>
      intro r M; rw [Function.iterate_succ_apply', ih, hLS, Function.iterate_succ_apply']
  have hIM : ∀ (k : ℕ) {M N}, LoewnerLE M N → LoewnerLE (L^[k] M) (L^[k] N) := fun k ↦ by
    induction k with
    | zero => intro _ _ h; exact h
    | succ k ih =>
      intro _ _ h; rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact hLM (ih h)
  have hIP : ∀ k, (L^[k] Ξ).PosSemidef := fun k ↦ by
    induction k with
    | zero => exact hΞ | succ k ih => rw [Function.iterate_succ_apply']; exact hLP ih
  rw [Finset.smul_sum]; induction t with
  | zero => simp [LoewnerLE.rfl]
  | succ t _ =>
    have hTL : ∀ k ∈ Finset.range (t + 1),
        LoewnerLE (L^[k] (E (t + 1 - 1 - k))) (((t + 1 : ℝ) ^ 2 * c) • L^[k] Ξ) := fun k hk ↦ by
      have := Finset.mem_range.mp hk
      have h1 := hIM k (hE (t + 1 - 1 - k)); rw [hIS] at h1
      refine h1.trans ?_; rw [loewnerLE_iff, ← sub_smul, ← sub_mul]
      refine (hIP k).smul (mul_nonneg ?_ hc)
      have hC : ((t + 1 - 1 - k : ℕ) : ℝ) + 1 ≤ (t + 1 : ℝ) := by
        exact_mod_cast (show t + 1 - 1 - k + 1 ≤ t + 1 by omega)
      nlinarith [Nat.cast_nonneg (α := ℝ) (t + 1 - 1 - k)]
    have hRL : ∀ n ≤ t + 1, LoewnerLE (∑ k ∈ Finset.range n, L^[k] (E (t + 1 - 1 - k)))
        (∑ k ∈ Finset.range n, ((t + 1 : ℝ) ^ 2 * c) • L^[k] Ξ) := fun n ↦ by
      induction n with
      | zero => intro _; simp [LoewnerLE.rfl]
      | succ n ihn =>
        intro hn; rw [Finset.sum_range_succ, Finset.sum_range_succ]
        exact (ihn (Nat.le_of_succ_le hn)).add (hTL n (Finset.mem_range.mpr hn))
    simpa only [Nat.cast_add, Nat.cast_one] using hRL (t + 1) le_rfl

/-- Expected excess-risk identity via Frobenius pairing with $\Upsilon(\mathbf{H})$. -/
theorem integral_popRisk_sub_eq_of_upsilon {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω'} {μ : Measure Ω}
    {a₀ : Ω → Vec d} {b₀ : Ω → ℝ} {xStar : Vec d}
    (hOpt : expectVec μ (fun ω ↦ noiseEta xStar (a₀ ω) (b₀ ω) • a₀ ω) = 0)
    (hCov : MatIntegrable μ (fun ω ↦ outer (a₀ ω) (a₀ ω)))
    (hBA : VecIntegrable μ (fun ω ↦ b₀ ω • a₀ ω)) (hBSq : Integrable (fun ω ↦ (b₀ ω) ^ 2) μ)
    {W : ℝ} (hWNe : W ^ 2 ≠ 0) {xEst : Ω' → Vec d} {θ : Ω' → BlockVec d}
    (hInt : MatIntegrable P (fun ω ↦ outerBlock (θ ω) (θ ω)))
    (hQuad : ∀ ω, W ^ 2 * ((1 / 2 : ℝ) * quadForm (covMatrix μ a₀) (xEst ω - xStar)) =
      (1 / 2 : ℝ) * frobInner (upsilonMat (covMatrix μ a₀)) (outerBlock (θ ω) (θ ω))) :
    ∫ ω, (popRisk μ a₀ b₀ (xEst ω) - popRisk μ a₀ b₀ xStar) ∂P =
      (1 / 2 : ℝ) * (W ^ 2)⁻¹ *
        frobInner (upsilonMat (covMatrix μ a₀)) (expectMat P (fun ω ↦ outerBlock (θ ω) (θ ω))) := by
  have hPt : ∀ ω, popRisk μ a₀ b₀ (xEst ω) - popRisk μ a₀ b₀ xStar =
      ((1 / 2 : ℝ) * (W ^ 2)⁻¹) *
        frobInner (upsilonMat (covMatrix μ a₀)) (outerBlock (θ ω) (θ ω)) := fun ω ↦ by
    rw [popRisk_sub_popRisk_eq_half_quadForm_of_moments μ a₀ b₀ _ xStar hOpt hCov hBA hBSq]
    calc (1 / 2 : ℝ) * quadForm (covMatrix μ a₀) (xEst ω - xStar)
        = (W ^ 2)⁻¹ * (W ^ 2 * ((1 / 2 : ℝ) * quadForm (covMatrix μ a₀) (xEst ω - xStar))) := by
          rw [← mul_assoc, inv_mul_cancel₀ hWNe, one_mul]
      _ = _ := by rw [hQuad ω]; ring
  simp_rw [hPt]
  rw [integral_const_mul, ← expectMat_frobInner_right P (upsilonMat (covMatrix μ a₀)) hInt]
end GeneralProcess

/-! ### Shared Single-Sample Continuity and Moment APIs -/

/-- Unscaled single-sample noise vector $\eta \begin{bmatrix} \beta a \\ \alpha a \end{bmatrix}$.
-/
@[expose] def singleXiVec (α β : ℝ) (xStar : Vec d) (p : Vec d × ℝ) : BlockVec d :=
  toBlockVec ((noiseEta xStar p.1 p.2 * β) • p.1) ((noiseEta xStar p.1 p.2 * α) • p.1)

/-- Defining equation for `singleXiVec`. -/
theorem singleXiVec_def (α β : ℝ) (xStar : Vec d) (p : Vec d × ℝ) :
    singleXiVec α β xStar p =
      toBlockVec ((noiseEta xStar p.1 p.2 * β) • p.1) ((noiseEta xStar p.1 p.2 * α) • p.1) := rfl

/-- Entrywise continuity of `randJ` with respect to the feature vector. -/
theorem continuous_randJ_entry (α β : ℝ) (p q : BlockIdx d) :
    Continuous (fun x : Vec d ↦ randJ α β x p q) := by
  have hC : ∀ r : Fin d, Continuous (fun x : Vec d ↦ x r) := fun r ↦
    PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) r
  simp_rw [randJ_def]; rcases p with i | i <;> rcases q with j | j <;>
    simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
      Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, outer_apply] <;> fun_prop

/-- Entrywise continuity of `singleXiVec` with respect to the sample pair. -/
theorem continuous_singleXiVec_entry (α β : ℝ) (xStar : Vec d) (p : BlockIdx d) :
    Continuous (fun w : Vec d × ℝ ↦ singleXiVec α β xStar w p) := by
  have hC : ∀ r : Fin d, Continuous (fun x : Vec d ↦ x r) := fun r ↦
    PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) r
  have hE : Continuous (fun w : Vec d × ℝ ↦ noiseEta xStar w.1 w.2) := by
    simp_rw [noiseEta_def, inner_eq_sum]; fun_prop
  rcases p with i | i <;>
    simp only [singleXiVec, toBlockVec_inl, toBlockVec_inr, PiLp.smul_apply, smul_eq_mul] <;>
    fun_prop

/-- Kronecker product identity for the outer square of `singleXiVec`. -/
theorem outerBlock_singleXiVec_eq (α β : ℝ) (xStar : Vec d) (w : Vec d × ℝ) :
    outerBlock (singleXiVec α β xStar w) (singleXiVec α β xStar w) =
      kron2 (alephMat α β) ((noiseEta xStar w.1 w.2) ^ 2 • outer w.1 w.1) := by
  ext (i | i) (j | j) <;>
    simp only [singleXiVec, outerBlock_apply, toBlockVec_inl, toBlockVec_inr, PiLp.smul_apply,
      smul_eq_mul, kron2_def, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, Matrix.smul_apply, alephMat_apply_zero_zero, alephMat_apply_zero_one,
      alephMat_apply_one_zero, alephMat_apply_one_one, outer_apply] <;> ring

private lemma integrable_noiseEta_smul_a {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω'} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {a : Ω' → Vec d} {b : Ω' → ℝ} {a₀ : Ω → Vec d} {b₀ : Ω → ℝ} {xStar : Vec d}
    (hId : IdentDistrib (fun ω ↦ (a ω, b ω)) (fun ω ↦ (a₀ ω, b₀ ω)) P μ)
    (hN : MatIntegrable μ (fun ω ↦ (noiseEta xStar (a₀ ω) (b₀ ω)) ^ 2 • outer (a₀ ω) (a₀ ω)))
    (i : Fin d) : Integrable (fun ω ↦ (noiseEta xStar (a₀ ω) (b₀ ω) • a₀ ω) i) μ := by
  have hC : Continuous (fun w : Vec d × ℝ ↦ (noiseEta xStar w.1 w.2 • w.1) i) := by
    simpa [singleXiVec] using continuous_singleXiVec_entry 1 1 xStar (Sum.inl i)
  refine (((integrable_const (1 : ℝ)).add (hN i i)).div_const 2).mono'
    (hC.measurable.comp_aemeasurable hId.aemeasurable_snd).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ by
      dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs, show ((noiseEta xStar (a₀ ω) (b₀ ω)) ^ 2 •
        outer (a₀ ω) (a₀ ω)) i i = ((noiseEta xStar (a₀ ω) (b₀ ω) • a₀ ω) i) ^ 2 by
        simp only [Matrix.smul_apply, outer_apply, PiLp.smul_apply, smul_eq_mul]; ring]
      nlinarith [sq_abs ((noiseEta xStar (a₀ ω) (b₀ ω) • a₀ ω) i),
        sq_nonneg (1 - |(noiseEta xStar (a₀ ω) (b₀ ω) • a₀ ω) i|)])

/-- Integrability and zero expectation of coordinates of `singleXiVec`. -/
theorem singleXiVec_mem_integrable_and_mean_zero {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω'} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {a : Ω' → Vec d} {b : Ω' → ℝ} {a₀ : Ω → Vec d} {b₀ : Ω → ℝ} {xStar : Vec d}
    (hId : IdentDistrib (fun ω ↦ (a ω, b ω)) (fun ω ↦ (a₀ ω, b₀ ω)) P μ)
    (hN : MatIntegrable μ (fun ω ↦ (noiseEta xStar (a₀ ω) (b₀ ω)) ^ 2 • outer (a₀ ω) (a₀ ω)))
    (hOpt : expectVec μ (fun ω ↦ noiseEta xStar (a₀ ω) (b₀ ω) • a₀ ω) = 0) (α β : ℝ)
    (p : BlockIdx d) :
    Integrable (fun ω ↦ singleXiVec α β xStar (a ω, b ω) p) P ∧
      ∫ ω, singleXiVec α β xStar (a ω, b ω) p ∂P = 0 := by
  have hZ : ∀ i : Fin d, ∫ ω, (noiseEta xStar (a₀ ω) (b₀ ω) • a₀ ω) i ∂μ = 0 := fun i ↦ by
    simpa [expectVec_apply] using congr_arg (fun v : Vec d ↦ v i) hOpt
  have h0I : Integrable (fun ω ↦ singleXiVec α β xStar (a₀ ω, b₀ ω) p) μ := by
    rcases p with i | i <;>
      simpa only [singleXiVec, toBlockVec_inl, toBlockVec_inr, PiLp.smul_apply, smul_eq_mul,
        mul_comm _ β, mul_comm _ α, mul_assoc] using
        (integrable_noiseEta_smul_a hId hN i).const_mul _
  have h0M : ∫ ω, singleXiVec α β xStar (a₀ ω, b₀ ω) p ∂μ = 0 := by
    rcases p with i | i
    · rw [show (fun ω ↦ singleXiVec α β xStar (a₀ ω, b₀ ω) (Sum.inl i)) =
          fun ω ↦ β * (noiseEta xStar (a₀ ω) (b₀ ω) • a₀ ω) i from
        funext fun ω ↦ by simp [singleXiVec, toBlockVec_inl]; ring,
        integral_const_mul, hZ i, mul_zero]
    · rw [show (fun ω ↦ singleXiVec α β xStar (a₀ ω, b₀ ω) (Sum.inr i)) =
          fun ω ↦ α * (noiseEta xStar (a₀ ω) (b₀ ω) • a₀ ω) i from
        funext fun ω ↦ by simp [singleXiVec, toBlockVec_inr]; ring,
        integral_const_mul, hZ i, mul_zero]
  have hC := hId.comp (continuous_singleXiVec_entry α β xStar p).measurable
  exact ⟨hC.symm.integrable_snd h0I, hC.integral_eq.trans h0M⟩

/-- First and second moment identities for identically distributed random transition matrices
`randJ`. -/
theorem single_randJ_moments {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω'} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {a : Ω' → Vec d} {a₀ : Ω → Vec d} (hId : IdentDistrib a a₀ P μ)
    (hCov : MatIntegrable μ (fun ω ↦ outer (a₀ ω) (a₀ ω)))
    (hFourth : MatIntegrable μ (fun ω ↦ ‖a₀ ω‖ ^ 2 • outer (a₀ ω) (a₀ ω))) (α β : ℝ) :
    MatIntegrable P (fun ω ↦ randJ α β (a ω)) ∧
      expectMat P (fun ω ↦ randJ α β (a ω)) = meanA α β (covMatrix μ a₀) ∧
      (∀ Θ : BlockMat d, MatIntegrable P (fun ω ↦ randJ α β (a ω) * Θ * (randJ α β (a ω))ᵀ) ∧
        expectMat P (fun ω ↦ randJ α β (a ω) * Θ * (randJ α β (a ω))ᵀ) = opT μ a₀ α β Θ) := by
  have hJ0 : MatIntegrable μ (fun ω ↦ randJ α β (a₀ ω)) := fun p q ↦ by
    rcases p with i | i <;> rcases q with j | j <;>
      simp only [randJ_def, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
        fromBlocks_apply₂₂, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    · exact (integrable_const _).sub ((hCov i j).const_mul β)
    · exact (integrable_const _).sub ((hCov i j).const_mul β)
    · exact ((hCov i j).const_mul α).neg
    · exact (integrable_const _).sub ((hCov i j).const_mul α)
  have hCQ : ∀ (Θ : BlockMat d) (p q : BlockIdx d),
      Continuous (fun x : Vec d ↦ (randJ α β x * Θ * (randJ α β x)ᵀ) p q) := fun Θ p q ↦ by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact continuous_finsetSum _ fun r _ ↦ (continuous_finsetSum _ fun s _ ↦
      (continuous_randJ_entry α β p s).mul continuous_const).mul (continuous_randJ_entry α β q r)
  refine ⟨fun p q ↦ (hId.comp (continuous_randJ_entry α β p q).measurable).symm.integrable_snd
      (hJ0 p q), ?_, fun Θ ↦ ⟨fun p q ↦ (hId.comp (hCQ Θ p q).measurable).symm.integrable_snd
        (matIntegrable_randJ_mul_transpose α β hCov hFourth Θ p q),
      by rw [opT_def]; exact Matrix.ext fun p q ↦ (hId.comp (hCQ Θ p q).measurable).integral_eq⟩⟩
  rw [← expectMat_randJ μ a₀ α β hCov]
  exact Matrix.ext fun p q ↦ (hId.comp (continuous_randJ_entry α β p q).measurable).integral_eq

/-- Integrability and Kronecker expectation identity for the outer square of `singleXiVec`. -/
theorem single_xi_outer_integrable_and_expect {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω'} {μ : Measure Ω}
    {a : Ω' → Vec d} {b : Ω' → ℝ} {a₀ : Ω → Vec d} {b₀ : Ω → ℝ} {xStar : Vec d}
    (hId : IdentDistrib (fun ω ↦ (a ω, b ω)) (fun ω ↦ (a₀ ω, b₀ ω)) P μ)
    (hN : MatIntegrable μ (fun ω ↦ (noiseEta xStar (a₀ ω) (b₀ ω)) ^ 2 • outer (a₀ ω) (a₀ ω)))
    (α β : ℝ) :
    MatIntegrable P (fun ω ↦ outerBlock (singleXiVec α β xStar (a ω, b ω))
      (singleXiVec α β xStar (a ω, b ω))) ∧
      expectMat P (fun ω ↦ outerBlock (singleXiVec α β xStar (a ω, b ω))
        (singleXiVec α β xStar (a ω, b ω))) = expectMat μ (fun ω ↦
          kron2 (alephMat α β) ((noiseEta xStar (a₀ ω) (b₀ ω)) ^ 2 • outer (a₀ ω) (a₀ ω))) := by
  have hC : ∀ p q, Continuous (fun w : Vec d × ℝ ↦
      outerBlock (singleXiVec α β xStar w) (singleXiVec α β xStar w) p q) := fun p q ↦
    (continuous_singleXiVec_entry α β xStar p).mul (continuous_singleXiVec_entry α β xStar q)
  have hI0 : MatIntegrable μ (fun ω ↦ outerBlock (singleXiVec α β xStar (a₀ ω, b₀ ω))
      (singleXiVec α β xStar (a₀ ω, b₀ ω))) := fun p q ↦ by
    simp only [outerBlock_singleXiVec_eq]; rcases p with i | i <;> rcases q with j | j <;>
      simpa only [kron2_def, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
        fromBlocks_apply₂₂, Matrix.smul_apply, smul_eq_mul] using (hN i j).const_mul _
  refine ⟨fun p q ↦ (hId.comp (hC p q).measurable).symm.integrable_snd (hI0 p q),
    Matrix.ext fun p q ↦ ?_⟩
  have hEq := (hId.comp (hC p q).measurable).integral_eq
  dsimp only [Function.comp_def] at hEq
  simp only [expectMat_apply]; rw [hEq]; simp only [outerBlock_singleXiVec_eq]

/-- Coordinatewise integrability of `b₀ • a₀` implied by covariance and noise second moments. -/
theorem vecIntegrable_b_smul_a {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω'} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {a : Ω' → Vec d} {b : Ω' → ℝ} {a₀ : Ω → Vec d} {b₀ : Ω → ℝ} {xStar : Vec d}
    (hId : IdentDistrib (fun ω ↦ (a ω, b ω)) (fun ω ↦ (a₀ ω, b₀ ω)) P μ)
    (hCov : MatIntegrable μ (fun ω ↦ outer (a₀ ω) (a₀ ω)))
    (hN : MatIntegrable μ (fun ω ↦ (noiseEta xStar (a₀ ω) (b₀ ω)) ^ 2 • outer (a₀ ω) (a₀ ω))) :
    VecIntegrable μ (fun ω ↦ b₀ ω • a₀ ω) := fun i ↦ by
  rw [show (fun ω ↦ (b₀ ω • a₀ ω) i) =
      fun ω ↦ (noiseEta xStar (a₀ ω) (b₀ ω) • a₀ ω) i + ∑ j : Fin d, xStar j * (a₀ ω j * a₀ ω i) by
    ext ω; simp [noiseEta_def, sub_mul, inner_eq_sum, Finset.sum_mul, mul_assoc]]
  exact (integrable_noiseEta_smul_a hId hN i).add
    (integrable_finsetSum _ fun j _ ↦ (hCov j i).const_mul (xStar j))

/-- Kronecker noise covariance Loewner upper bound under `HasNoiseCovariance`. -/
theorem expectMat_kron2_alephMat_noise_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {a₀ : Ω → Vec d} {b₀ : Ω → ℝ} {xStar : Vec d} {σ : ℝ}
    (hNoise : HasNoiseCovariance μ a₀ b₀ xStar σ) (α β : ℝ) :
    LoewnerLE (expectMat μ (fun ω ↦
        kron2 (alephMat α β) ((noiseEta xStar (a₀ ω) (b₀ ω)) ^ 2 • outer (a₀ ω) (a₀ ω))))
      (σ ^ 2 • xiMat α β (covMatrix μ a₀)) := by
  rw [show expectMat μ (fun ω ↦ kron2 (alephMat α β)
        ((noiseEta xStar (a₀ ω) (b₀ ω)) ^ 2 • outer (a₀ ω) (a₀ ω))) =
      kron2 (alephMat α β) (expectMat μ (fun ω ↦
        (noiseEta xStar (a₀ ω) (b₀ ω)) ^ 2 • outer (a₀ ω) (a₀ ω))) from by
        ext (i | i) (j | j) <;> simp [expectMat_apply, kron2_def, integral_const_mul],
    xiMat_def, ← kron2_smul_right]
  refine kron2_loewnerLE_right (PosSemidef.of_dotProduct_mulVec_nonneg
    (by rw [isHermitian_iff_isSymm, IsSymm]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [alephMat_def, mul_comm]) fun x ↦ by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.isValue, star_trivial,
        alephMat_apply_zero_zero, alephMat_apply_zero_one, alephMat_apply_one_zero,
        alephMat_apply_one_one]
      nlinarith [sq_nonneg (β * x 0 + α * x 1)])
    ((hasNoiseCovariance_iff μ a₀ b₀ xStar σ).mp hNoise)

/-- Rescaled single-sample noise equality `(s + 1) • singleXiVec = randEps`. -/
theorem single_eps_eq {Ω' : Type*} {a : ℕ → Ω' → Vec d} {b : ℕ → Ω' → ℝ} {xStar : Vec d}
    (α β : ℝ) (s : ℕ) (ω : Ω') :
    (s + 1 : ℝ) • singleXiVec α β xStar (a s ω, b s ω) = randEps α β xStar (a s ω) (b s ω) s := by
  ext (i | i) <;> simp [singleXiVec, randEps_def, toBlockVec_inl, toBlockVec_inr] <;> ring

end Papers.arxiv_2203_01744

end
