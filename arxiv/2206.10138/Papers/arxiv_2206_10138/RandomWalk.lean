module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armine Bagyan, Donald Richards,
   "Hoffmann-J{\o}rgensen Inequalities for Random Walks on the Cone of Positive Definite
   Matrices", arXiv:2206.10138, https://arxiv.org/abs/2206.10138. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_10138.RiemannianMetric

/-!
# Random Walks on `𝒫_m`, Running Maxima, Hoffmann–Jørgensen Constants, and Symmetric Products

This module formalizes Section 3 of Bagyan and Richards
(`arXiv:2206.10138`):

* The partial cone products `S_j = X₁ ∘ ⋯ ∘ X_j` (`partialConeProd`, Eq. `\label{Sj_matrices}`),
  their orthogonal invariance, and their determinant identity `det S_n = ∏_{j=1}^n det X_j`.
* The running Riemannian distance maxima `M_n = max_{1 ≤ j ≤ n} d_R(I_m, X_j)` (`maxStepDist`,
  Eq. `\label{Mn_variables}`) and `U_n = max_{1 ≤ j ≤ n} d_R(I_m, S_j)` (`maxWalkDist`,
  Eq. `\label{Un_variables}`).
* The Hoffmann–Jørgensen index set `ℐ₀` (`hjIndexSet`, Eq. `\label{I0_set}`), threshold
  (`hjThreshold`), the algebraic identity between Eqs. `\label{HJ1}` and `\label{HJ2}`
  (Remark 3.2, `hjProdHJ1_eq_hjProdHJ2`), and the `l = 2` reduction
  `Pr(U_n > t₀ + 3t) ≤ Pr(M_n > t₀) + [Pr(U_n > t)]^2` (Example 3.3, `hj1_example_l2`).
* Proposition 3.4 (`\label{prop_productofXs}`, Eq. `\label{productofXs}`):
  `S_{n+1} ≟ X_{n+1} ∘ S_n ≟ X_{n+1}^{1/2} X_n^{1/2} ⋯ X_1 ⋯ X_n^{1/2} X_{n+1}^{1/2}`
  in distribution (`partialConeProd_succ_identDistrib` and
  `partialConeProd_identDistrib_symSandwichProd`).

## Source correspondence

* `main.tex`, Section 3, lines 330–443:
  - Eqs. `\label{Sj_matrices}`, `\label{Un_variables}` (lines 336–348);
  - Theorem 3.1 (`\label{thm_HJ1}`, lines 352–370), Remark 3.2 (`\label{HJ2}`, lines 374–381),
    and Example 3.3 (lines 385–393);
  - Proposition 3.4 (`\label{prop_productofXs}`, lines 403–442).

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Matrix

namespace Papers.arxiv_2206_10138

variable {m : ℕ}

/-! ### Partial cone products `S_j` and determinant identity -/

/-- Partial cone products `S_{j+1} = X_1 ∘ ⋯ ∘ X_{j+1}` (0-indexed: `partialConeProd X 0 = X 0`,
`partialConeProd X (j + 1) = (partialConeProd X j) ∘ X (j + 1)`, Eq. `\label{Sj_matrices}`). -/
def partialConeProd (X : ℕ → TauCeti.PosDefMatrix m) : ℕ → TauCeti.PosDefMatrix m
  | 0 => X 0
  | j + 1 => coneConv (partialConeProd X j) (X (j + 1))

@[simp]
theorem partialConeProd_zero (X : ℕ → TauCeti.PosDefMatrix m) :
    partialConeProd X 0 = X 0 := by
  simp only [partialConeProd]

@[simp]
theorem partialConeProd_succ (X : ℕ → TauCeti.PosDefMatrix m) (j : ℕ) :
    partialConeProd X (j + 1) = coneConv (partialConeProd X j) (X (j + 1)) := by
  simp only [partialConeProd]

/-- `partialConeProd X j` agrees with `coneConvProd` on `Fin (j + 1)`. -/
theorem partialConeProd_eq_coneConvProd (X : ℕ → TauCeti.PosDefMatrix m) :
    ∀ j : ℕ, partialConeProd X j = coneConvProd (fun i : Fin (j + 1) ↦ X i.val)
  | 0 => by simp [partialConeProd_zero]
  | j + 1 => by
    rw [partialConeProd_succ, coneConvProd_succ_succ, partialConeProd_eq_coneConvProd X j]
    rfl

/-- Measurability of `partialConeProd` at step `j`. -/
theorem measurable_partialConeProd {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → TauCeti.PosDefMatrix m} (hX : ∀ k, Measurable (X k)) :
    ∀ j : ℕ, Measurable (fun ω ↦ partialConeProd (fun k ↦ X k ω) j)
  | 0 => hX 0
  | j + 1 => measurable_coneConv.comp ((measurable_partialConeProd hX j).prodMk (hX (j + 1)))

/-- Each partial product `S_j` of independent orthogonally invariant random matrices is
orthogonally invariant (Proposition 3.4, line 413). -/
theorem isOrthogonallyInvariant_partialConeProd {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → TauCeti.PosDefMatrix m}
    (hX : ∀ k, Measurable (X k))
    (hindep : iIndepFun X P)
    (hinv : ∀ k, IsOrthogonallyInvariant P (X k)) (j : ℕ) :
    IsOrthogonallyInvariant P (fun ω ↦ partialConeProd (fun k ↦ X k ω) j) := by
  have heq : (fun ω ↦ partialConeProd (fun k ↦ X k ω) j) =
      (fun ω ↦ coneConvProd (fun i : Fin (j + 1) ↦ X i.val ω)) := by
    funext ω
    exact partialConeProd_eq_coneConvProd (fun k ↦ X k ω) j
  rw [heq]
  exact isOrthogonallyInvariant_coneConvProd (fun i ↦ hX i.val)
    (hindep.precomp Fin.val_injective) (fun i ↦ hinv i.val)

/-- Multiplicativity of determinant under cone convolution: `det (A ∘ B) = det A * det B`. -/
theorem det_coneConv (A B : TauCeti.PosDefMatrix m) :
    (coneConv A B : Matrix (Fin m) (Fin m) ℝ).det =
      (A : Matrix (Fin m) (Fin m) ℝ).det * (B : Matrix (Fin m) (Fin m) ℝ).det := by
  have hS : (posDefSqrt A : Matrix (Fin m) (Fin m) ℝ).det ^ 2 =
      (A : Matrix (Fin m) (Fin m) ℝ).det := by
    calc
      (posDefSqrt A : Matrix (Fin m) (Fin m) ℝ).det ^ 2
        = ((posDefSqrt A : Matrix (Fin m) (Fin m) ℝ) *
            (posDefSqrt A : Matrix (Fin m) (Fin m) ℝ)).det := by
          rw [sq, Matrix.det_mul]
      _ = (A : Matrix (Fin m) (Fin m) ℝ).det := by rw [posDefSqrt_mul_self]
  calc
    (coneConv A B : Matrix (Fin m) (Fin m) ℝ).det
      = (posDefSqrt A : Matrix (Fin m) (Fin m) ℝ).det *
          (B : Matrix (Fin m) (Fin m) ℝ).det *
          (posDefSqrt A : Matrix (Fin m) (Fin m) ℝ).det := by
        simp [coe_coneConv, Matrix.det_mul]
    _ = (posDefSqrt A : Matrix (Fin m) (Fin m) ℝ).det ^ 2 *
          (B : Matrix (Fin m) (Fin m) ℝ).det := by ring
    _ = (A : Matrix (Fin m) (Fin m) ℝ).det * (B : Matrix (Fin m) (Fin m) ℝ).det := by rw [hS]

/-- Determinant of `S_{n+1}` equals the product `∏_{j=0}^n det X_j` (Eq. line 813). -/
theorem det_partialConeProd (X : ℕ → TauCeti.PosDefMatrix m) :
    ∀ n : ℕ, (partialConeProd X n : Matrix (Fin m) (Fin m) ℝ).det =
      ∏ j ∈ Finset.range (n + 1), (X j : Matrix (Fin m) (Fin m) ℝ).det
  | 0 => by simp
  | n + 1 => by
    rw [partialConeProd_succ, det_coneConv, det_partialConeProd X n, ← Finset.prod_range_succ]

/-! ### Running maxima `M_n` and `U_n` -/

/-- Running maximum of step Riemannian distances `M_{n+1} = max_{0 ≤ j ≤ n} d_R(I_m, X_j)`
(Eq. `\label{Mn_variables}`, line 343). -/
def maxStepDist (X : ℕ → TauCeti.PosDefMatrix m) (n : ℕ) : ℝ :=
  Finset.sup' (Finset.range (n + 1)) Finset.nonempty_range_add_one
    (fun j ↦ riemannianDist (posDefOne m) (X j))

/-- Running maximum of walk Riemannian distances `U_{n+1} = max_{0 ≤ j ≤ n} d_R(I_m, S_j)`
(Eq. `\label{Un_variables}`, line 348). -/
def maxWalkDist (X : ℕ → TauCeti.PosDefMatrix m) (n : ℕ) : ℝ :=
  Finset.sup' (Finset.range (n + 1)) Finset.nonempty_range_add_one
    (fun j ↦ riemannianDist (posDefOne m) (partialConeProd X j))

theorem riemannianDist_le_maxStepDist (X : ℕ → TauCeti.PosDefMatrix m) {j n : ℕ} (hjn : j ≤ n) :
    riemannianDist (posDefOne m) (X j) ≤ maxStepDist X n :=
  Finset.le_sup' (fun k ↦ riemannianDist (posDefOne m) (X k))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hjn))

theorem riemannianDist_partialConeProd_le_maxWalkDist (X : ℕ → TauCeti.PosDefMatrix m)
    {j n : ℕ} (hjn : j ≤ n) :
    riemannianDist (posDefOne m) (partialConeProd X j) ≤ maxWalkDist X n :=
  Finset.le_sup' (fun k ↦ riemannianDist (posDefOne m) (partialConeProd X k))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hjn))

@[simp]
theorem maxStepDist_le_iff (X : ℕ → TauCeti.PosDefMatrix m) (n : ℕ) (t : ℝ) :
    maxStepDist X n ≤ t ↔ ∀ j ∈ Finset.range (n + 1), riemannianDist (posDefOne m) (X j) ≤ t := by
  unfold maxStepDist
  exact @Finset.sup'_le_iff ℝ _ _ _ _ _ t

theorem maxWalkDist_eq_sup' (X : ℕ → TauCeti.PosDefMatrix m) (n : ℕ) :
    maxWalkDist X n = Finset.sup' (Finset.range (n + 1)) Finset.nonempty_range_add_one
      (fun j ↦ riemannianDist (posDefOne m) (partialConeProd X j)) := by
  rfl

theorem maxStepDist_nonneg (X : ℕ → TauCeti.PosDefMatrix m) (n : ℕ) :
    0 ≤ maxStepDist X n :=
  (riemannianDist_nonneg (posDefOne m) (X 0)).trans
    (riemannianDist_le_maxStepDist X (Nat.zero_le n))

theorem maxWalkDist_nonneg (X : ℕ → TauCeti.PosDefMatrix m) (n : ℕ) :
    0 ≤ maxWalkDist X n :=
  (riemannianDist_nonneg (posDefOne m) (partialConeProd X 0)).trans
    (riemannianDist_partialConeProd_le_maxWalkDist X (Nat.zero_le n))

theorem maxStepDist_mono (X : ℕ → TauCeti.PosDefMatrix m) {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) :
    maxStepDist X n₁ ≤ maxStepDist X n₂ :=
  Finset.sup'_mono _ (Finset.range_mono (Nat.add_le_add_right h 1)) _

theorem maxWalkDist_mono (X : ℕ → TauCeti.PosDefMatrix m) {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) :
    maxWalkDist X n₁ ≤ maxWalkDist X n₂ :=
  Finset.sup'_mono _ (Finset.range_mono (Nat.add_le_add_right h 1)) _

theorem measurable_maxStepDist {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → TauCeti.PosDefMatrix m} (hX : ∀ k, Measurable (X k)) (n : ℕ) :
    Measurable (fun ω ↦ maxStepDist (fun k ↦ X k ω) n) := by
  have h : Measurable (Finset.sup' (Finset.range (n + 1)) Finset.nonempty_range_add_one
      (fun j (ω : Ω) ↦ riemannianDist (posDefOne m) (X j ω))) :=
    Finset.measurable_sup' Finset.nonempty_range_add_one fun j _ ↦
      measurable_riemannianDist.comp (measurable_const.prodMk (hX j))
  have heq : Finset.sup' (Finset.range (n + 1)) Finset.nonempty_range_add_one
      (fun j (ω : Ω) ↦ riemannianDist (posDefOne m) (X j ω)) =
      fun ω ↦ maxStepDist (fun k ↦ X k ω) n := by
    funext ω
    simp only [maxStepDist, Finset.sup'_apply]
  rwa [heq] at h

theorem measurable_maxWalkDist {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → TauCeti.PosDefMatrix m} (hX : ∀ k, Measurable (X k)) (n : ℕ) :
    Measurable (fun ω ↦ maxWalkDist (fun k ↦ X k ω) n) := by
  have h : Measurable (Finset.sup' (Finset.range (n + 1)) Finset.nonempty_range_add_one
      (fun j (ω : Ω) ↦ riemannianDist (posDefOne m) (partialConeProd (fun k ↦ X k ω) j))) :=
    Finset.measurable_sup' Finset.nonempty_range_add_one fun j _ ↦
      measurable_riemannianDist.comp (measurable_const.prodMk (measurable_partialConeProd hX j))
  have heq : Finset.sup' (Finset.range (n + 1)) Finset.nonempty_range_add_one
      (fun j (ω : Ω) ↦ riemannianDist (posDefOne m) (partialConeProd (fun k ↦ X k ω) j)) =
      fun ω ↦ maxWalkDist (fun k ↦ X k ω) n := by
    funext ω
    simp only [maxWalkDist, Finset.sup'_apply]
  rwa [heq] at h

/-! ### Hoffmann–Jørgensen index set, Remark 3.2, and Example 3.3 -/

/-- The Hoffmann–Jørgensen index set `ℐ₀` (Eq. `\label{I0_set}`, line 357):
`{1 ≤ i ≤ l : [Pr(U_n ≤ t_i)]^{n_i - δ_{i1}} ≤ 1 / n_i!}` (0-indexed over `Fin l`). -/
def hjIndexSet {l : ℕ} (p_le : Fin l → ℝ) (n : Fin l → ℕ) : Finset (Fin l) :=
  Finset.univ.filter fun i ↦
    (p_le i) ^ (n i - if i.val = 0 then 1 else 0) ≤ 1 / (Nat.factorial (n i) : ℝ)

theorem hjIndexSet_def {l : ℕ} (p_le : Fin l → ℝ) (n : Fin l → ℕ) :
    hjIndexSet p_le n =
      Finset.univ.filter fun i ↦
        (p_le i) ^ (n i - if i.val = 0 then 1 else 0) ≤ 1 / (Nat.factorial (n i) : ℝ) := by
  rfl

@[simp]
theorem mem_hjIndexSet_iff {l : ℕ} (p_le : Fin l → ℝ) (n : Fin l → ℕ) (i : Fin l) :
    i ∈ hjIndexSet p_le n ↔
      (p_le i) ^ (n i - if i.val = 0 then 1 else 0) ≤ 1 / (Nat.factorial (n i) : ℝ) := by
  simp [hjIndexSet_def]

/-- Threshold `(n_• - 1) t₀ + (2 n₁ - 1) t₁ + 2 ∑_{j=2}^l n_j t_j` in Theorem 3.1
(Eq. `\label{HJ1}`, line 362). -/
def hjThreshold {l : ℕ} (t₀ : ℝ) (t : Fin l → ℝ) (n : Fin l → ℕ) : ℝ :=
  ((∑ i : Fin l, (n i : ℝ)) - 1) * t₀ +
    ∑ i : Fin l, (if i.val = 0 then 2 * (n i : ℝ) - 1 else 2 * (n i : ℝ)) * t i

theorem hjThreshold_def {l : ℕ} (t₀ : ℝ) (t : Fin l → ℝ) (n : Fin l → ℕ) :
    hjThreshold t₀ t n =
      ((∑ i : Fin l, (n i : ℝ)) - 1) * t₀ +
        ∑ i : Fin l, (if i.val = 0 then 2 * (n i : ℝ) - 1 else 2 * (n i : ℝ)) * t i := by
  rfl

/-- Product factor on the right-hand side of Eq. `\label{HJ1}` (line 363). -/
def hjProdHJ1 {l : ℕ} (p_le p_gt : Fin l → ℝ) (n : Fin l → ℕ) : ℝ :=
  (∏ j ∈ hjIndexSet p_le n, (p_gt j) ^ (n j)) *
    ∏ j ∈ Finset.univ \ hjIndexSet p_le n,
      (1 / (Nat.factorial (n j) : ℝ)) * ((p_gt j / p_le j) ^ (n j))

theorem hjProdHJ1_def {l : ℕ} (p_le p_gt : Fin l → ℝ) (n : Fin l → ℕ) :
    hjProdHJ1 p_le p_gt n =
      (∏ j ∈ hjIndexSet p_le n, (p_gt j) ^ (n j)) *
        ∏ j ∈ Finset.univ \ hjIndexSet p_le n,
          (1 / (Nat.factorial (n j) : ℝ)) * ((p_gt j / p_le j) ^ (n j)) := by
  rfl

/-- Quotient factor on the right-hand side of Eq. `\label{HJ2}` (Remark 3.2, line 379). -/
def hjProdHJ2 {l : ℕ} (p_le p_gt : Fin l → ℝ) (n : Fin l → ℕ) : ℝ :=
  (∏ j : Fin l, (p_gt j) ^ (n j)) /
    ∏ j ∈ Finset.univ \ hjIndexSet p_le n, (Nat.factorial (n j) : ℝ) * ((p_le j) ^ (n j))

theorem hjProdHJ2_def {l : ℕ} (p_le p_gt : Fin l → ℝ) (n : Fin l → ℕ) :
    hjProdHJ2 p_le p_gt n =
      (∏ j : Fin l, (p_gt j) ^ (n j)) /
        ∏ j ∈ Finset.univ \ hjIndexSet p_le n,
          (Nat.factorial (n j) : ℝ) * ((p_le j) ^ (n j)) := by
  rfl

/-- **Remark 3.2** (Eq. `\label{HJ2}`, lines 374–381): algebraic identity equating the product
expression in `\label{HJ1}` with the quotient expression in `\label{HJ2}`. -/
theorem hjProdHJ1_eq_hjProdHJ2 {l : ℕ} (p_le p_gt : Fin l → ℝ) (n : Fin l → ℕ) :
    hjProdHJ1 p_le p_gt n = hjProdHJ2 p_le p_gt n := by
  let I₀ := hjIndexSet p_le n
  have hsplit : (∏ j : Fin l, (p_gt j) ^ (n j)) =
      (∏ j ∈ I₀, (p_gt j) ^ (n j)) * (∏ j ∈ Finset.univ \ I₀, (p_gt j) ^ (n j)) := by
    rw [mul_comm]
    exact (Finset.prod_sdiff (Finset.subset_univ I₀)).symm
  have hterm : ∀ j ∈ Finset.univ \ I₀,
      (1 / (Nat.factorial (n j) : ℝ)) * ((p_gt j / p_le j) ^ (n j)) =
        ((p_gt j) ^ (n j)) / ((Nat.factorial (n j) : ℝ) * ((p_le j) ^ (n j))) := by
    intro j _
    rw [div_pow, one_div, inv_mul_eq_div, div_div, mul_comm]
  simp only [hjProdHJ1, hjProdHJ2]
  rw [Finset.prod_congr rfl hterm, Finset.prod_div_distrib, hsplit, mul_div_assoc]

/-- **Example 3.3** (lines 385–393): for `l = 2`, `n₁ = n₂ = 1`, `t₁ = t₂ = t`, and
`p_le ≤ 1`, `ℐ₀ = {1, 2}`, the threshold reduces to `t₀ + 3t`, and the product term in
`\label{HJ1}` reduces to `[Pr(U_n > t)]^2`. -/
theorem hj1_example_l2 (t₀ t p_le p_gt : ℝ) (hp1 : p_le ≤ 1) :
    hjIndexSet ![p_le, p_le] ![1, 1] = Finset.univ ∧
    hjThreshold t₀ ![t, t] ![1, 1] = t₀ + 3 * t ∧
    hjProdHJ1 ![p_le, p_le] ![p_gt, p_gt] ![1, 1] = p_gt ^ 2 := by
  have hI₀ : hjIndexSet ![p_le, p_le] ![1, 1] = Finset.univ := by
    ext i
    fin_cases i <;> simp [hjIndexSet, hp1]
  refine ⟨hI₀, ?_, ?_⟩
  · simp [hjThreshold, Fin.sum_univ_two]
    ring
  · simp [hjProdHJ1, hI₀, Fin.prod_univ_two, sq]

/-! ### Proposition 3.4: Distributional reversal and symmetric sandwich product -/

/-- Reversed symmetric sandwich product `X_{n+1}^{1/2} ⋯ X_2^{1/2} X_1 X_2^{1/2} ⋯ X_{n+1}^{1/2}`
(Eq. `\label{productofXs}`, line 408). -/
def symSandwichProd (X : ℕ → TauCeti.PosDefMatrix m) : ℕ → TauCeti.PosDefMatrix m
  | 0 => X 0
  | n + 1 => coneConv (X (n + 1)) (symSandwichProd X n)

@[simp]
theorem symSandwichProd_zero (X : ℕ → TauCeti.PosDefMatrix m) :
    symSandwichProd X 0 = X 0 := by
  simp only [symSandwichProd]

@[simp]
theorem symSandwichProd_succ (X : ℕ → TauCeti.PosDefMatrix m) (n : ℕ) :
    symSandwichProd X (n + 1) = coneConv (X (n + 1)) (symSandwichProd X n) := by
  simp only [symSandwichProd]

theorem measurable_symSandwichProd {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → TauCeti.PosDefMatrix m} (hX : ∀ k, Measurable (X k)) :
    ∀ n : ℕ, Measurable (fun ω ↦ symSandwichProd (fun k ↦ X k ω) n)
  | 0 => hX 0
  | n + 1 => measurable_coneConv.comp ((hX (n + 1)).prodMk (measurable_symSandwichProd hX n))

private theorem indepFun_partialConeProd_self {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → TauCeti.PosDefMatrix m}
    (hX : ∀ k, Measurable (X k)) (hindep : iIndepFun X P) (n : ℕ) :
    IndepFun (fun ω ↦ partialConeProd (fun k ↦ X k ω) n) (X (n + 1)) P := by
  have hdisj : Disjoint (Finset.range (n + 1)) {n + 1} := by simp
  have hf := hindep.indepFun_finset (Finset.range (n + 1)) {n + 1} hdisj hX
  let g1 : (∀ i : Finset.range (n + 1), TauCeti.PosDefMatrix m) → TauCeti.PosDefMatrix m :=
    fun f ↦ partialConeProd (fun k ↦ if hk : k ∈ Finset.range (n + 1) then f ⟨k, hk⟩
      else posDefOne m) n
  let g2 : (∀ i : ({n + 1} : Finset ℕ), TauCeti.PosDefMatrix m) → TauCeti.PosDefMatrix m :=
    fun f ↦ f ⟨n + 1, Finset.mem_singleton_self _⟩
  have hg1 : Measurable g1 := by
    have aux : ∀ j ≤ n, Measurable (fun f : ∀ i : Finset.range (n + 1), TauCeti.PosDefMatrix m ↦
        partialConeProd (fun k ↦ if hk : k ∈ Finset.range (n + 1) then f ⟨k, hk⟩
          else posDefOne m) j) := by
      intro j
      induction j with
      | zero =>
        intro _
        have hk0 : 0 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.succ_pos n)
        simpa only [partialConeProd_zero, hk0, ↓reduceDIte] using
          measurable_pi_apply (X := fun _ : Finset.range (n + 1) ↦ TauCeti.PosDefMatrix m) ⟨0, hk0⟩
      | succ j ih =>
        intro hj
        have hkj : j + 1 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
        have hlast : Measurable (fun f : ∀ i : Finset.range (n + 1), TauCeti.PosDefMatrix m ↦
            if hk : j + 1 ∈ Finset.range (n + 1) then f ⟨j + 1, hk⟩ else posDefOne m) := by
          simpa only [hkj, ↓reduceDIte] using
            measurable_pi_apply (X := fun _ : Finset.range (n + 1) ↦ TauCeti.PosDefMatrix m)
              ⟨j + 1, hkj⟩
        exact measurable_coneConv.comp ((ih (Nat.le_of_succ_le hj)).prodMk hlast)
    exact aux n le_rfl
  have hg2 : Measurable g2 :=
    measurable_pi_apply (X := fun _ : ({n + 1} : Finset ℕ) ↦ TauCeti.PosDefMatrix m)
      ⟨n + 1, Finset.mem_singleton_self _⟩
  have hcomp := hf.comp hg1 hg2
  have h_eq1 : (g1 ∘ fun ω (i : Finset.range (n + 1)) ↦ X i.1 ω) =
      fun ω ↦ partialConeProd (fun k ↦ X k ω) n := by
    funext ω
    have h_agree : ∀ j ≤ n,
        partialConeProd (fun k ↦ if hk : k ∈ Finset.range (n + 1) then X k ω
          else posDefOne m) j =
        partialConeProd (fun k ↦ X k ω) j := by
      intro j
      induction j with
      | zero =>
        intro _
        have hk0 : 0 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.succ_pos n)
        simp only [partialConeProd_zero, hk0, ↓reduceDIte]
      | succ j ih =>
        intro hj
        have hkj : j + 1 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
        simp only [partialConeProd_succ, ih (Nat.le_of_succ_le hj), hkj, ↓reduceDIte]
    exact h_agree n le_rfl
  have h_eq2 : (g2 ∘ fun ω (i : ({n + 1} : Finset ℕ)) ↦ X i.1 ω) = X (n + 1) := rfl
  rwa [h_eq1, h_eq2] at hcomp

private theorem indepFun_succ_symSandwichProd {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → TauCeti.PosDefMatrix m}
    (hX : ∀ k, Measurable (X k)) (hindep : iIndepFun X P) (n : ℕ) :
    IndepFun (X (n + 1)) (fun ω ↦ symSandwichProd (fun k ↦ X k ω) n) P := by
  have hdisj : Disjoint {n + 1} (Finset.range (n + 1)) := by simp
  have hf := hindep.indepFun_finset {n + 1} (Finset.range (n + 1)) hdisj hX
  let g1 : (∀ i : ({n + 1} : Finset ℕ), TauCeti.PosDefMatrix m) → TauCeti.PosDefMatrix m :=
    fun f ↦ f ⟨n + 1, Finset.mem_singleton_self _⟩
  let g2 : (∀ i : Finset.range (n + 1), TauCeti.PosDefMatrix m) → TauCeti.PosDefMatrix m :=
    fun f ↦ symSandwichProd (fun k ↦ if hk : k ∈ Finset.range (n + 1) then f ⟨k, hk⟩
      else posDefOne m) n
  have hg1 : Measurable g1 :=
    measurable_pi_apply (X := fun _ : ({n + 1} : Finset ℕ) ↦ TauCeti.PosDefMatrix m)
      ⟨n + 1, Finset.mem_singleton_self _⟩
  have hg2 : Measurable g2 := by
    have aux : ∀ j ≤ n,
        Measurable (fun f : ∀ i : Finset.range (n + 1), TauCeti.PosDefMatrix m ↦
          symSandwichProd (fun k ↦ if hk : k ∈ Finset.range (n + 1) then f ⟨k, hk⟩
            else posDefOne m) j) := by
      intro j
      induction j with
      | zero =>
        intro _
        have hk0 : 0 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.succ_pos n)
        simpa only [symSandwichProd_zero, hk0, ↓reduceDIte] using
          measurable_pi_apply (X := fun _ : Finset.range (n + 1) ↦ TauCeti.PosDefMatrix m) ⟨0, hk0⟩
      | succ j ih =>
        intro hj
        have hkj : j + 1 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
        have hlast : Measurable (fun f : ∀ i : Finset.range (n + 1), TauCeti.PosDefMatrix m ↦
            if hk : j + 1 ∈ Finset.range (n + 1) then f ⟨j + 1, hk⟩ else posDefOne m) := by
          simpa only [hkj, ↓reduceDIte] using
            measurable_pi_apply (X := fun _ : Finset.range (n + 1) ↦ TauCeti.PosDefMatrix m)
              ⟨j + 1, hkj⟩
        exact measurable_coneConv.comp (hlast.prodMk (ih (Nat.le_of_succ_le hj)))
    exact aux n le_rfl
  have hcomp := hf.comp hg1 hg2
  have h_eq2 : (g2 ∘ fun ω (i : Finset.range (n + 1)) ↦ X i.1 ω) =
      fun ω ↦ symSandwichProd (fun k ↦ X k ω) n := by
    funext ω
    have h_agree : ∀ j ≤ n,
        symSandwichProd (fun k ↦ if hk : k ∈ Finset.range (n + 1) then X k ω
          else posDefOne m) j =
        symSandwichProd (fun k ↦ X k ω) j := by
      intro j
      induction j with
      | zero =>
        intro _
        have hk0 : 0 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.succ_pos n)
        simp only [symSandwichProd_zero, hk0, ↓reduceDIte]
      | succ j ih =>
        intro hj
        have hkj : j + 1 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
        simp only [symSandwichProd_succ, ih (Nat.le_of_succ_le hj), hkj, ↓reduceDIte]
    exact h_agree n le_rfl
  rwa [h_eq2] at hcomp

/-- **Proposition 3.4 (first distributional identity)** (`\label{prop_productofXs}`, line 408):
for independent orthogonally invariant random matrices `{X_k}` in `𝒫_m`,
`S_{n+1} ≟ X_{n+1} ∘ S_n` in distribution for all `n ≥ 1`. -/
theorem partialConeProd_succ_identDistrib {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → TauCeti.PosDefMatrix m}
    (hX : ∀ k, Measurable (X k))
    (hindep : iIndepFun X P)
    (hinv : ∀ k, IsOrthogonallyInvariant P (X k)) (n : ℕ) :
    IdentDistrib (fun ω ↦ partialConeProd (fun k ↦ X k ω) (n + 1))
      (fun ω ↦ coneConv (X (n + 1) ω) (partialConeProd (fun k ↦ X k ω) n)) P P := by
  let S_n : Ω → TauCeti.PosDefMatrix m := fun ω ↦ partialConeProd (fun k ↦ X k ω) n
  have hSn_meas : Measurable S_n := measurable_partialConeProd hX n
  have hSn_inv : IsOrthogonallyInvariant P S_n :=
    isOrthogonallyInvariant_partialConeProd hX hindep hinv n
  have hind_pair : IndepFun S_n (X (n + 1)) P := indepFun_partialConeProd_self hX hindep n
  simpa [partialConeProd_succ, S_n] using
    coneConv_comm_identDistrib hSn_meas (hX (n + 1)) hind_pair hSn_inv (hinv (n + 1))

/-- **Proposition 3.4 (second distributional identity)** (`\label{prop_productofXs}`, line 408):
`S_{n+1} ≟ X_{n+1}^{1/2} X_n^{1/2} ⋯ X_2^{1/2} X_1 X_2^{1/2} ⋯ X_n^{1/2} X_{n+1}^{1/2}`
in distribution for all `n ≥ 0`. -/
theorem partialConeProd_identDistrib_symSandwichProd {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → TauCeti.PosDefMatrix m}
    (hX : ∀ k, Measurable (X k))
    (hindep : iIndepFun X P)
    (hinv : ∀ k, IsOrthogonallyInvariant P (X k)) :
    ∀ n : ℕ,
      IdentDistrib (fun ω ↦ partialConeProd (fun k ↦ X k ω) n)
        (fun ω ↦ symSandwichProd (fun k ↦ X k ω) n) P P
  | 0 => IdentDistrib.refl (hX 0).aemeasurable
  | n + 1 => by
    have step1 := partialConeProd_succ_identDistrib hX hindep hinv n
    have ih := partialConeProd_identDistrib_symSandwichProd hX hindep hinv n
    let S_n : Ω → TauCeti.PosDefMatrix m := fun ω ↦ partialConeProd (fun k ↦ X k ω) n
    let T_n : Ω → TauCeti.PosDefMatrix m := fun ω ↦ symSandwichProd (fun k ↦ X k ω) n
    have hSn_meas : Measurable S_n := measurable_partialConeProd hX n
    have hTn_meas : Measurable T_n := measurable_symSandwichProd hX n
    have hind_S : IndepFun (X (n + 1)) S_n P :=
      (indepFun_partialConeProd_self hX hindep n).symm
    have hind_T : IndepFun (X (n + 1)) T_n P :=
      indepFun_succ_symSandwichProd hX hindep n
    have hpair : IdentDistrib (fun ω ↦ (X (n + 1) ω, S_n ω))
        (fun ω ↦ (X (n + 1) ω, T_n ω)) P P := by
      refine ⟨((hX (n + 1)).prodMk hSn_meas).aemeasurable,
        ((hX (n + 1)).prodMk hTn_meas).aemeasurable, ?_⟩
      have hmapS := (indepFun_iff_map_prod_eq_prod_map_map
        (hX (n + 1)).aemeasurable hSn_meas.aemeasurable).mp hind_S
      have hmapT := (indepFun_iff_map_prod_eq_prod_map_map
        (hX (n + 1)).aemeasurable hTn_meas.aemeasurable).mp hind_T
      rw [hmapS, hmapT]
      congr 1
      exact ih.map_eq
    have step2 : IdentDistrib (fun ω ↦ coneConv (X (n + 1) ω) (S_n ω))
        (fun ω ↦ coneConv (X (n + 1) ω) (T_n ω)) P P :=
      hpair.comp measurable_coneConv
    exact step1.trans step2

end Papers.arxiv_2206_10138
