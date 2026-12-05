module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ankit Vishnubhotla, "Minimal Dynamical
   System for $\mathbb{R}^n$", arXiv:2211.16413 (v1), https://arxiv.org/abs/2211.16413. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_16413.GridQuotient
public import PaperLib.Dynamics.Minimal.UniversalAmbit

import Mathlib.Algebra.Order.Floor.Ring

/-!
# Continuous $\mathbb{R}^n$-Action on $(\beta(\mathbb{Z}^n) \times \mathbb{I}^n)/h$

This module formalizes the basepoint $[(0, 0)]_h$, the translation homeomorphisms $\Lambda_1$ and
$\Lambda_2$, the continuous action $\sigma : \mathbb{R}^n \times (\beta(\mathbb{Z}^n) \times
\mathbb{I}^n)/h \to (\beta(\mathbb{Z}^n) \times \mathbb{I}^n)/h$, and the density of the
basepoint orbit establishing that
$(\mathbb{R}^n, (\beta(\mathbb{Z}^n) \times \mathbb{I}^n)/h, \sigma; [(0, 0)]_h)$ is an
$\mathbb{R}^n$-ambit.

## Main declarations

- `Papers.«arxiv-2211.16413».ambitBase`, `Papers.«arxiv-2211.16413».ambitBase_def`:
  the canonical basepoint $[(0, 0)]_h \in (\beta(\mathbb{Z}^n) \times \mathbb{I}^n)/h$.
- `Papers.«arxiv-2211.16413».lambdaOne`, `Papers.«arxiv-2211.16413».lambdaOneHomeomorph`:
  the integer-shift homeomorphisms $\Lambda_1(\vec{z}, \cdot)$ on
  $(\beta(\mathbb{Z}^n) \times \mathbb{I}^n)/h$.
- `Papers.«arxiv-2211.16413».lambdaTwo`, `Papers.«arxiv-2211.16413».lambdaTwoHomeomorph`:
  the real-translation homeomorphisms $\Lambda_2(\vec{j}, \cdot)$ on
  $(\beta(\mathbb{Z}^n) \times \mathbb{I}^n)/h$.
- `Papers.«arxiv-2211.16413».sigmaMap`,
  `Papers.«arxiv-2211.16413».sigmaMap_eq_lambdaOne_comp_lambdaTwo`,
  `Papers.«arxiv-2211.16413».instAddActionAmbitQuotient`,
  `Papers.«arxiv-2211.16413».instContinuousVAddAmbitQuotient`:
  the jointly continuous $\mathbb{R}^n$-action $\sigma(\vec{x}, w) = \Lambda_{\vec{x}}(w)$.
- `Papers.«arxiv-2211.16413».dense_orbit_ambitBase`,
  `Papers.«arxiv-2211.16413».ambitQuotient_isAmbit`:
  density of the $\mathbb{R}^n$-orbit of $[(0, 0)]_h$ and the ambit property.

## Source correspondence

- `main.tex` (`arXiv:2211.16413v1`, Section 3):
  - Lines 107–115: `lambdaOne`, `lambdaOneHomeomorph`, `lambdaTwo`, `lambdaTwoHomeomorph`.
  - Lines 116–119: `sigmaMap`, `sigmaMap_eq_lambdaOne_comp_lambdaTwo`,
    `instAddActionAmbitQuotient`.
  - Lines 120–122 (Lemma 1): `ambitBase`, `dense_orbit_ambitBase`, `ambitQuotient_isAmbit`.
  - Lines 123–156 (Proof of Lemma 1): `instContinuousVAddAmbitQuotient`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2211_16413

open Filter Function Set Topology
open scoped Pointwise

/-! ### 1. Basepoint $[(0, 0)]_h$ -/

section Basepoint

/-- The canonical basepoint $[(0, 0)]_h \in (\beta(\mathbb{Z}^n) \times \mathbb{I}^n)/h$. -/
noncomputable def ambitBase (n : ℕ) : AmbitQuotient n :=
  ambitQuotMk (stoneCechUnit (0 : Fin n → ℤ)) (0 : UnitCube n)

/-- Definitional unfolding of `ambitBase`. -/
theorem ambitBase_def (n : ℕ) : ambitBase n = ambitQuotMk (stoneCechUnit 0) 0 := by rfl

end Basepoint

/-! ### 2. Translation homeomorphisms $\Lambda_1$ and $\Lambda_2$ -/

section Translations

private noncomputable def floorVec {n : ℕ} (y : Fin n → ℝ) : Fin n → ℤ :=
  fun k ↦ ⌊y k⌋

private noncomputable def fractCube {n : ℕ} (y : Fin n → ℝ) : UnitCube n :=
  fun k ↦ ⟨Int.fract (y k), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩

/-- The integer-shift translation map $\Lambda_1(\vec{z}, [(p, \vec{i})]_h) =
[(h_{\vec{z}}(p), \vec{i})]_h$ on $(\beta(\mathbb{Z}^n) \times \mathbb{I}^n)/h$. -/
noncomputable def lambdaOne {n : ℕ} (z : Fin n → ℤ) : AmbitQuotient n → AmbitQuotient n :=
  Quotient.lift
    (fun a : StoneCech (Fin n → ℤ) × UnitCube n ↦ ambitQuotMk (stoneCechShift z a.1) a.2)
    fun a b hab ↦ by
      obtain ⟨N, h1, h2⟩ := hab
      apply Quotient.sound
      refine ⟨N, ?_, h2⟩
      rw [h1, ← stoneCechShift_add, add_comm z N, stoneCechShift_add]

@[simp]
theorem lambdaOne_ambitQuotMk {n : ℕ} (z : Fin n → ℤ) (p : StoneCech (Fin n → ℤ))
    (i : UnitCube n) :
    lambdaOne z (ambitQuotMk p i) = ambitQuotMk (stoneCechShift z p) i := by rfl

@[simp]
theorem lambdaOne_zero {n : ℕ} (w : AmbitQuotient n) :
    lambdaOne (0 : Fin n → ℤ) w = w := by
  refine Quotient.inductionOn w fun a ↦ ?_
  change lambdaOne 0 (ambitQuotMk a.1 a.2) = ambitQuotMk a.1 a.2
  simp

@[simp]
theorem lambdaOne_add {n : ℕ} (z₁ z₂ : Fin n → ℤ) (w : AmbitQuotient n) :
    lambdaOne (z₁ + z₂) w = lambdaOne z₁ (lambdaOne z₂ w) := by
  refine Quotient.inductionOn w fun a ↦ ?_
  change lambdaOne (z₁ + z₂) (ambitQuotMk a.1 a.2) =
    lambdaOne z₁ (lambdaOne z₂ (ambitQuotMk a.1 a.2))
  simp

/-- Continuity of $\Lambda_1(\vec{z}, \cdot)$ on $(\beta(\mathbb{Z}^n) \times \mathbb{I}^n)/h$. -/
@[continuity, fun_prop]
theorem continuous_lambdaOne {n : ℕ} (z : Fin n → ℤ) : Continuous (lambdaOne z) := by
  rw [(isQuotientMap_ambitQuotMk n).continuous_iff]
  exact continuous_quotient_mk'.comp
    (((continuous_stoneCechShift z).comp continuous_fst).prodMk continuous_snd)

/-- The integer-shift map $\Lambda_1(\vec{z}, \cdot)$ as a self-homeomorphism of
$(\beta(\mathbb{Z}^n) \times \mathbb{I}^n)/h$ with inverse $\Lambda_1(-\vec{z}, \cdot)$. -/
noncomputable def lambdaOneHomeomorph {n : ℕ} (z : Fin n → ℤ) :
    AmbitQuotient n ≃ₜ AmbitQuotient n where
  toFun := lambdaOne z
  invFun := lambdaOne (-z)
  left_inv w := by rw [← lambdaOne_add, neg_add_cancel, lambdaOne_zero]
  right_inv w := by rw [← lambdaOne_add, add_neg_cancel, lambdaOne_zero]
  continuous_toFun := continuous_lambdaOne z
  continuous_invFun := continuous_lambdaOne (-z)

@[simp]
theorem lambdaOneHomeomorph_apply {n : ℕ} (z : Fin n → ℤ) (w : AmbitQuotient n) :
    lambdaOneHomeomorph z w = lambdaOne z w := by rfl

@[simp]
theorem lambdaOneHomeomorph_symm_apply {n : ℕ} (z : Fin n → ℤ) (w : AmbitQuotient n) :
    (lambdaOneHomeomorph z).symm w = lambdaOne (-z) w := by rfl

private theorem lambdaTwo_wellDefined {n : ℕ} (j : Fin n → ℝ)
    {a b : StoneCech (Fin n → ℤ) × UnitCube n} (hab : ambitRel n a b) :
    ambitQuotMk (stoneCechShift (floorVec fun k ↦ (a.2 k : ℝ) + j k) a.1)
      (fractCube fun k ↦ (a.2 k : ℝ) + j k) =
    ambitQuotMk (stoneCechShift (floorVec fun k ↦ (b.2 k : ℝ) + j k) b.1)
      (fractCube fun k ↦ (b.2 k : ℝ) + j k) := by
  obtain ⟨N, h1, h2⟩ := hab
  have hfloor : floorVec (fun k ↦ (a.2 k : ℝ) + j k) =
      floorVec (fun k ↦ (b.2 k : ℝ) + j k) + N := by
    ext k
    simp only [floorVec, Pi.add_apply]
    have hk : (a.2 k : ℝ) + j k = ((b.2 k : ℝ) + j k) + (N k : ℝ) := by
      have := h2 k
      linarith
    rw [hk, Int.floor_add_intCast]
  have hfract : fractCube (fun k ↦ (a.2 k : ℝ) + j k) =
      fractCube (fun k ↦ (b.2 k : ℝ) + j k) := by
    ext k
    simp only [fractCube]
    have hk : (a.2 k : ℝ) + j k = ((b.2 k : ℝ) + j k) + (N k : ℝ) := by
      have := h2 k
      linarith
    rw [hk, Int.fract_add_intCast]
  rw [hfloor, hfract, h1, stoneCechShift_add]

/-- The real-translation map $\Lambda_2(\vec{j}, [(p, \vec{i})]_h) =
[(h_{\lfloor \vec{i} + \vec{j} \rfloor}(p), \{\vec{i} + \vec{j}\})]_h$ on
$(\beta(\mathbb{Z}^n) \times \mathbb{I}^n)/h$. -/
noncomputable def lambdaTwo {n : ℕ} (j : Fin n → ℝ) : AmbitQuotient n → AmbitQuotient n :=
  Quotient.lift
    (fun a : StoneCech (Fin n → ℤ) × UnitCube n ↦
      ambitQuotMk (stoneCechShift (floorVec fun k ↦ (a.2 k : ℝ) + j k) a.1)
        (fractCube fun k ↦ (a.2 k : ℝ) + j k))
    fun _ _ hab ↦ lambdaTwo_wellDefined j hab

@[simp]
theorem lambdaTwo_ambitQuotMk {n : ℕ} (j : Fin n → ℝ) (p : StoneCech (Fin n → ℤ))
    (i : UnitCube n) :
    lambdaTwo j (ambitQuotMk p i) =
      ambitQuotMk (stoneCechShift (fun k ↦ ⌊(i k : ℝ) + j k⌋) p)
        (fun k ↦ ⟨Int.fract ((i k : ℝ) + j k), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩) := by
  rfl

@[simp]
theorem lambdaTwo_zero {n : ℕ} (w : AmbitQuotient n) :
    lambdaTwo (0 : Fin n → ℝ) w = w := by
  refine Quotient.inductionOn w fun ⟨p, i⟩ ↦ ?_
  change lambdaTwo 0 (ambitQuotMk p i) = ambitQuotMk p i
  rw [lambdaTwo_ambitQuotMk]
  refine ambitQuotMk_stoneCechShift_of_eq_add p fun k ↦ ?_
  simp only [Pi.zero_apply, add_zero]
  linarith [Int.floor_add_fract (i k : ℝ)]

@[simp]
theorem lambdaTwo_add {n : ℕ} (x y : Fin n → ℝ) (w : AmbitQuotient n) :
    lambdaTwo (x + y) w = lambdaTwo x (lambdaTwo y w) := by
  refine Quotient.inductionOn w fun ⟨p, i⟩ ↦ ?_
  change lambdaTwo (x + y) (ambitQuotMk p i) = lambdaTwo x (lambdaTwo y (ambitQuotMk p i))
  simp only [lambdaTwo_ambitQuotMk]
  have hcoord : ∀ k : Fin n,
      (i k : ℝ) + (x + y) k =
        (Int.fract ((i k : ℝ) + y k) + x k) + (⌊(i k : ℝ) + y k⌋ : ℝ) := by
    intro k
    simp only [Pi.add_apply]
    linarith [Int.floor_add_fract ((i k : ℝ) + y k)]
  have hfloor : (fun k ↦ ⌊(i k : ℝ) + (x + y) k⌋) =
      (fun k ↦ ⌊Int.fract ((i k : ℝ) + y k) + x k⌋) + (fun k ↦ ⌊(i k : ℝ) + y k⌋) := by
    ext k
    rw [hcoord k, Int.floor_add_intCast]
    rfl
  have hfract : (fun k : Fin n ↦
      (⟨Int.fract ((i k : ℝ) + (x + y) k), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩ :
        unitInterval)) =
      fun k ↦ ⟨Int.fract (Int.fract ((i k : ℝ) + y k) + x k),
        Int.fract_nonneg _, (Int.fract_lt_one _).le⟩ := by
    ext k
    simp only [hcoord k, Int.fract_add_intCast]
  rw [hfloor, hfract, stoneCechShift_add]

/-- On integer vectors $\vec{z} \in \mathbb{Z}^n$, $\Lambda_2(\vec{z}, \cdot)$ agrees with
$\Lambda_1(\vec{z}, \cdot)$. -/
theorem lambdaTwo_intCast {n : ℕ} (z : Fin n → ℤ) (w : AmbitQuotient n) :
    lambdaTwo (fun k ↦ (z k : ℝ)) w = lambdaOne z w := by
  refine Quotient.inductionOn w fun ⟨p, i⟩ ↦ ?_
  change lambdaTwo (fun k ↦ (z k : ℝ)) (ambitQuotMk p i) = lambdaOne z (ambitQuotMk p i)
  rw [lambdaTwo_ambitQuotMk, lambdaOne_ambitQuotMk]
  have hfloor : (fun k ↦ ⌊(i k : ℝ) + (z k : ℝ)⌋) = z + fun k ↦ ⌊(i k : ℝ)⌋ := by
    ext k
    simp only [Pi.add_apply, Int.floor_add_intCast]
    omega
  have hfract : (fun k : Fin n ↦
      (⟨Int.fract ((i k : ℝ) + (z k : ℝ)), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩ :
        unitInterval)) =
      fun k ↦ ⟨Int.fract (i k : ℝ), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩ := by
    ext k
    simp only [Int.fract_add_intCast]
  rw [hfloor, hfract, stoneCechShift_add]
  have hzero : lambdaTwo (0 : Fin n → ℝ) (ambitQuotMk p i) = ambitQuotMk p i := lambdaTwo_zero _
  rw [lambdaTwo_ambitQuotMk] at hzero
  simp only [Pi.zero_apply, add_zero] at hzero
  calc
    ambitQuotMk (stoneCechShift z (stoneCechShift (fun k ↦ ⌊(i k : ℝ)⌋) p))
        (fun k ↦ ⟨Int.fract (i k : ℝ), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩) =
      lambdaOne z (ambitQuotMk (stoneCechShift (fun k ↦ ⌊(i k : ℝ)⌋) p)
        (fun k ↦ ⟨Int.fract (i k : ℝ), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩)) := by rfl
    _ = lambdaOne z (ambitQuotMk p i) := by rw [hzero]

end Translations

/-! ### 3. The $\mathbb{R}^n$-action $\sigma$ on $(\beta(\mathbb{Z}^n) \times \mathbb{I}^n)/h$ -/

section Action

/-- The action map $\sigma(\vec{x}, w) = \Lambda_{\vec{x}}(w)$ of $\mathbb{R}^n$ on
$(\beta(\mathbb{Z}^n) \times \mathbb{I}^n)/h$. -/
noncomputable def sigmaMap {n : ℕ} (x : Fin n → ℝ) (w : AmbitQuotient n) : AmbitQuotient n :=
  lambdaTwo x w

/-- Definitional unfolding of `sigmaMap`. -/
theorem sigmaMap_def {n : ℕ} (x : Fin n → ℝ) (w : AmbitQuotient n) :
    sigmaMap x w = lambdaTwo x w := by rfl

/-- Decomposition $\sigma(\vec{x}, w) = \Lambda_1(\lfloor \vec{x} \rfloor) \circ
\Lambda_2(\{\vec{x}\})(w)$ into integer and fractional parts. -/
theorem sigmaMap_eq_lambdaOne_comp_lambdaTwo {n : ℕ} (x : Fin n → ℝ) (w : AmbitQuotient n) :
    sigmaMap x w =
      lambdaOne (fun k ↦ ⌊x k⌋) (lambdaTwo (fun k ↦ Int.fract (x k)) w) := by
  have hx : x = (fun k ↦ (⌊x k⌋ : ℝ)) + (fun k ↦ Int.fract (x k)) := by
    ext k
    simp only [Pi.add_apply]
    exact (Int.floor_add_fract (x k)).symm
  calc
    sigmaMap x w = lambdaTwo x w := rfl
    _ = lambdaTwo ((fun k ↦ (⌊x k⌋ : ℝ)) + (fun k ↦ Int.fract (x k))) w := by
      conv_lhs => rw [hx]
    _ = lambdaTwo (fun k ↦ (⌊x k⌋ : ℝ)) (lambdaTwo (fun k ↦ Int.fract (x k)) w) :=
      lambdaTwo_add _ _ w
    _ = lambdaOne (fun k ↦ ⌊x k⌋) (lambdaTwo (fun k ↦ Int.fract (x k)) w) :=
      lambdaTwo_intCast _ _

noncomputable instance instAddActionAmbitQuotient (n : ℕ) :
    AddAction (Fin n → ℝ) (AmbitQuotient n) where
  vadd := sigmaMap
  zero_vadd w := by
    change lambdaTwo 0 w = w
    exact lambdaTwo_zero w
  add_vadd x y w := by
    change lambdaTwo (x + y) w = lambdaTwo x (lambdaTwo y w)
    exact lambdaTwo_add x y w

@[simp]
theorem vadd_ambitQuotMk {n : ℕ} (x : Fin n → ℝ) (p : StoneCech (Fin n → ℤ))
    (i : UnitCube n) :
    x +ᵥ ambitQuotMk p i =
      ambitQuotMk (stoneCechShift (fun k ↦ ⌊(i k : ℝ) + x k⌋) p)
        (fun k ↦ ⟨Int.fract ((i k : ℝ) + x k), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩) := by
  rfl

@[simp]
theorem vadd_ambitBase (n : ℕ) (x : Fin n → ℝ) :
    x +ᵥ ambitBase n =
      ambitQuotMk (stoneCechUnit fun k ↦ ⌊x k⌋)
        (fun k ↦ ⟨Int.fract (x k), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩) := by
  rw [ambitBase_def, vadd_ambitQuotMk, stoneCechShift_stoneCechUnit, intShift_def]
  simp

end Action

/-! ### 4. Joint continuity of the $\mathbb{R}^n$-action -/

section Continuity

private theorem isQuotientMap_prodMap_id_of_locallyCompactSpace {G X Y : Type*}
    [TopologicalSpace G] [LocallyCompactSpace G] [TopologicalSpace X] [TopologicalSpace Y]
    {q : X → Y} (hq : Topology.IsQuotientMap q) :
    Topology.IsQuotientMap (Prod.map (id : G → G) q) := by
  rw [isQuotientMap_iff_isClosed]
  refine ⟨Function.surjective_id.prodMap hq.surjective, fun F ↦ ?_⟩
  refine ⟨fun hF ↦ hF.preimage (continuous_id.prodMap hq.continuous), fun hpre ↦ ?_⟩
  rw [← isOpen_compl_iff] at hpre ⊢
  rw [isOpen_iff_mem_nhds]
  rintro ⟨g₀, y₀⟩ hyU
  obtain ⟨x₀, rfl⟩ := hq.surjective y₀
  have hx₀_pre : (g₀, x₀) ∈ (Prod.map id q ⁻¹' F)ᶜ := hyU
  obtain ⟨V₀, W₀, hV₀_open, hW₀_open, hg₀V₀, hx₀W₀, hVW₀_sub⟩ :=
    isOpen_prod_iff.mp hpre g₀ x₀ hx₀_pre
  obtain ⟨K, hK_nhds, hKV₀, hK_comp⟩ := local_compact_nhds (hV₀_open.mem_nhds hg₀V₀)
  let W_X : Set X := {x : X | K ×ˢ {x} ⊆ (Prod.map id q ⁻¹' F)ᶜ}
  let W_Y : Set Y := {y : Y | K ×ˢ {y} ⊆ Fᶜ}
  have hW_eq : W_X = q ⁻¹' W_Y := by
    ext x
    simp only [W_X, W_Y, Set.mem_preimage, Set.mem_ofPred_eq, Set.prod_singleton,
      Set.subset_def, Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    rfl
  have hW_X_open : IsOpen W_X := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨A, B, _, hB_open, hKA, hxB, hAB_sub⟩ :=
      generalized_tube_lemma hK_comp isCompact_singleton hpre hx
    refine Filter.mem_of_superset (hB_open.mem_nhds (hxB rfl)) fun x' hx'B ↦ ?_
    exact fun p hp ↦ hAB_sub ⟨hKA hp.1, hp.2 ▸ hx'B⟩
  have hW_Y_open : IsOpen W_Y := by
    rw [← hq.isOpen_preimage, ← hW_eq]
    exact hW_X_open
  have hq_mem : q x₀ ∈ W_Y := by
    rw [← Set.mem_preimage, ← hW_eq]
    intro p hp
    exact hVW₀_sub ⟨hKV₀ hp.1, hp.2 ▸ hx₀W₀⟩
  have hprod_nhds : interior K ×ˢ W_Y ∈ 𝓝 (g₀, q x₀) :=
    prod_mem_nhds (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hK_nhds))
      (hW_Y_open.mem_nhds hq_mem)
  refine Filter.mem_of_superset hprod_nhds fun ⟨g, y⟩ ⟨hgK, hyW⟩ ↦ ?_
  exact hyW ⟨interior_subset hgK, rfl⟩

private theorem continuousAt_vadd_quotient {n : ℕ} (x₀ : Fin n → ℝ)
    (p₀ : StoneCech (Fin n → ℤ)) (i₀ : UnitCube n) :
    ContinuousAt
      (fun a : (Fin n → ℝ) × (StoneCech (Fin n → ℤ) × UnitCube n) ↦
        a.1 +ᵥ ambitQuotMk a.2.1 a.2.2)
      (x₀, (p₀, i₀)) := by
  classical
  rw [continuousAt_def]
  intro V hV_nhds
  obtain ⟨U, hU_sub, hU_open, hx₀U⟩ := mem_nhds_iff.mp hV_nhds
  let q : StoneCech (Fin n → ℤ) × UnitCube n → AmbitQuotient n := fun a ↦ ambitQuotMk a.1 a.2
  have hq_cont : Continuous q := continuous_quotient_mk'
  let y₀ : Fin n → ℝ := fun k ↦ (i₀ k : ℝ) + x₀ k
  let N₀ : Fin n → ℤ := floorVec y₀
  let r₀ : UnitCube n := fractCube y₀
  have hx₀_eq : x₀ +ᵥ ambitQuotMk p₀ i₀ = q (stoneCechShift N₀ p₀, r₀) := by rfl
  let S : Finset (Fin n → ℤ) := Fintype.piFinset fun _ : Fin n ↦ ({0, -1} : Finset ℤ)
  let S_valid : Finset (Fin n → ℤ) :=
    S.filter fun M ↦ ∀ k : Fin n, M k = -1 → (r₀ k : ℝ) = 0
  have hM_bounds : ∀ M : Fin n → ℤ, M ∈ S_valid → ∀ k : Fin n,
      0 ≤ (r₀ k : ℝ) - (M k : ℝ) ∧ (r₀ k : ℝ) - (M k : ℝ) ≤ 1 := by
    intro M hM k
    rcases Finset.mem_filter.mp hM with ⟨hMS, hMr⟩
    have hk := Fintype.mem_piFinset.mp hMS k
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with h0 | hm1
    · rw [h0, Int.cast_zero, sub_zero]
      exact ⟨unitCube_zero_le r₀ k, unitCube_le_one r₀ k⟩
    · have hr0 := hMr k hm1
      rw [hm1, hr0, Int.cast_neg, Int.cast_one]
      norm_num
  let rM : ∀ M : Fin n → ℤ, M ∈ S_valid → UnitCube n := fun M hM k ↦
    ⟨(r₀ k : ℝ) - (M k : ℝ), (hM_bounds M hM k).1, (hM_bounds M hM k).2⟩
  have hq_rM : ∀ (M : Fin n → ℤ) (hM : M ∈ S_valid),
      q (stoneCechShift (N₀ + M) p₀, rM M hM) ∈ U := by
    intro M hM
    have heq : q (stoneCechShift (N₀ + M) p₀, rM M hM) = q (stoneCechShift N₀ p₀, r₀) := by
      dsimp only [q]
      rw [add_comm N₀ M, stoneCechShift_add]
      refine ambitQuotMk_stoneCechShift_of_eq_add (stoneCechShift N₀ p₀) fun k ↦ ?_
      dsimp only [rM]
      ring
    rw [heq, ← hx₀_eq]
    exact hx₀U
  have hex_nhd : ∀ (M : Fin n → ℤ) (hM : M ∈ S_valid),
      ∃ (W : Set (StoneCech (Fin n → ℤ))) (ε : ℝ),
        IsOpen W ∧ stoneCechShift (N₀ + M) p₀ ∈ W ∧ 0 < ε ∧
        ∀ (p : StoneCech (Fin n → ℤ)) (r : UnitCube n),
          p ∈ W → (∀ k : Fin n, dist (r k) (rM M hM k) < ε) →
          q (p, r) ∈ U := by
    intro M hM
    have hmem : (stoneCechShift (N₀ + M) p₀, rM M hM) ∈ q ⁻¹' U := hq_rM M hM
    have hopen_pre : IsOpen (q ⁻¹' U) := hU_open.preimage hq_cont
    obtain ⟨W, B, hW_open, hB_open, hpW, hrB, hWB_sub⟩ :=
      isOpen_prod_iff.mp hopen_pre _ _ hmem
    obtain ⟨ε, hε_pos, hball_sub⟩ := Metric.isOpen_iff.mp hB_open (rM M hM) hrB
    refine ⟨W, ε, hW_open, hpW, hε_pos, fun p r hp hdist ↦ hWB_sub ⟨hp, hball_sub ?_⟩⟩
    rw [Metric.mem_ball, dist_pi_lt_iff hε_pos]
    exact hdist
  choose W_M ε_M hW_open hpW hε_pos hWB_mem using hex_nhd
  let W : Set (StoneCech (Fin n → ℤ)) :=
    ⋂ m : S_valid, stoneCechShift (-(N₀ + m.1)) '' W_M m.1 m.2
  have hW_open' : IsOpen W :=
    isOpen_iInter_of_finite fun m : S_valid ↦
      (stoneCechShiftHomeomorph (-(N₀ + m.1))).isOpenMap (W_M m.1 m.2) (hW_open m.1 m.2)
  have hp₀_W : p₀ ∈ W := by
    simp only [W, Set.mem_iInter, Set.mem_image]
    intro m
    exact ⟨stoneCechShift (N₀ + m.1) p₀, hpW m.1 m.2, stoneCechShift_neg_self (N₀ + m.1) p₀⟩
  let c : Fin n → ℝ := fun k ↦
    if y₀ k = (N₀ k : ℝ) then 1 / 2
    else min (y₀ k - (N₀ k : ℝ)) ((N₀ k : ℝ) + 1 - y₀ k)
  have hc_pos : ∀ k : Fin n, 0 < c k := by
    intro k
    dsimp only [c]
    split_ifs with heq
    · norm_num
    · have hle : (N₀ k : ℝ) ≤ y₀ k := Int.floor_le (y₀ k)
      have hlt : y₀ k < (N₀ k : ℝ) + 1 := Int.lt_floor_add_one (y₀ k)
      have hgt : (N₀ k : ℝ) < y₀ k := lt_of_le_of_ne hle (Ne.symm heq)
      exact lt_min (by linarith) (by linarith)
  let cand : Finset ℝ :=
    {1 / 2} ∪ S_valid.attach.image (fun m ↦ ε_M m.1 m.2) ∪ Finset.univ.image c
  have hcand_ne : cand.Nonempty := ⟨1 / 2, by simp [cand]⟩
  let δ : ℝ := cand.min' hcand_ne
  have hδ_pos : 0 < δ := by
    rw [Finset.lt_min'_iff]
    intro t ht
    simp only [cand, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_attach, true_and, Subtype.exists, Finset.mem_univ] at ht
    rcases ht with (rfl | ⟨M, hM, rfl⟩) | ⟨k, rfl⟩
    · norm_num
    · exact hε_pos M hM
    · exact hc_pos k
  have hδ_half : δ ≤ 1 / 2 :=
    Finset.min'_le cand (1 / 2) (by simp [cand])
  have hδ_ε : ∀ (M : Fin n → ℤ) (hM : M ∈ S_valid), δ ≤ ε_M M hM := by
    intro M hM
    refine Finset.min'_le cand _ ?_
    simp only [cand, Finset.mem_union, Finset.mem_image, Finset.mem_attach,
      true_and, Subtype.exists]
    exact Or.inl (Or.inr ⟨M, hM, rfl⟩)
  have hδ_c : ∀ k : Fin n, δ ≤ c k := by
    intro k
    refine Finset.min'_le cand _ ?_
    simp only [cand, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inr ⟨k, rfl⟩
  let N_nhd : Set ((Fin n → ℝ) × (StoneCech (Fin n → ℤ) × UnitCube n)) :=
    Metric.ball x₀ (δ / 2) ×ˢ (W ×ˢ Metric.ball i₀ (δ / 2))
  have hN_nhds : N_nhd ∈ 𝓝 (x₀, (p₀, i₀)) :=
    prod_mem_nhds (Metric.ball_mem_nhds x₀ (half_pos hδ_pos))
      (prod_mem_nhds (hW_open'.mem_nhds hp₀_W) (Metric.ball_mem_nhds i₀ (half_pos hδ_pos)))
  refine Filter.mem_of_superset hN_nhds fun ⟨x, ⟨p, i⟩⟩ hmem ↦ hU_sub ?_
  rcases hmem with ⟨hx_ball, hp_W, hi_ball⟩
  rw [Metric.mem_ball] at hx_ball hi_ball
  let y : Fin n → ℝ := fun k ↦ (i k : ℝ) + x k
  let N : Fin n → ℤ := floorVec y
  let r : UnitCube n := fractCube y
  let M : Fin n → ℤ := N - N₀
  have hy_close : ∀ k : Fin n, |y k - y₀ k| < δ := by
    intro k
    have hxk : |x k - x₀ k| < δ / 2 :=
      lt_of_le_of_lt (Real.dist_eq (x k) (x₀ k) ▸ dist_le_pi_dist x x₀ k) hx_ball
    have hik : |(i k : ℝ) - (i₀ k : ℝ)| < δ / 2 :=
      lt_of_le_of_lt (Real.dist_eq (i k : ℝ) (i₀ k : ℝ) ▸ dist_le_pi_dist i i₀ k) hi_ball
    have htri : |y k - y₀ k| ≤ |(i k : ℝ) - (i₀ k : ℝ)| + |x k - x₀ k| := by
      have : y k - y₀ k = ((i k : ℝ) - (i₀ k : ℝ)) + (x k - x₀ k) := by
        dsimp only [y, y₀]; ring
      rw [this]
      exact abs_add_le _ _
    linarith
  have hcoord_cases : ∀ k : Fin n,
      (M k = 0 ∧ dist (r k) (r₀ k) < δ) ∨
      (M k = -1 ∧ (r₀ k : ℝ) = 0 ∧ dist (r k) 1 < δ) := by
    intro k
    have hyk := hy_close k
    have hdk := hδ_c k
    by_cases heq : y₀ k = (N₀ k : ℝ)
    · have hr₀_zero : (r₀ k : ℝ) = 0 := by
        dsimp only [r₀, fractCube]
        rw [heq, Int.fract_intCast]
      rw [heq, abs_sub_lt_iff] at hyk
      by_cases hge : (N₀ k : ℝ) ≤ y k
      · have hN_eq : N k = N₀ k := by
          dsimp only [N, floorVec]
          rw [Int.floor_eq_iff]
          exact ⟨hge, by linarith⟩
        have hM0 : M k = 0 := by simp [M, hN_eq]
        have hr_eq : (r k : ℝ) = y k - (N₀ k : ℝ) := by
          dsimp only [r, fractCube]
          rw [Int.fract, show ⌊y k⌋ = N₀ k from hN_eq]
        refine Or.inl ⟨hM0, ?_⟩
        rw [Subtype.dist_eq, Real.dist_eq, hr_eq, hr₀_zero, sub_zero, abs_of_nonneg (by linarith)]
        linarith
      · push Not at hge
        have hN_eq : N k = N₀ k - 1 := by
          dsimp only [N, floorVec]
          rw [Int.floor_eq_iff]
          push_cast
          exact ⟨by linarith, by linarith⟩
        have hMm1 : M k = -1 := by simp [M, hN_eq]
        have hr_eq : (r k : ℝ) = y k - (N₀ k : ℝ) + 1 := by
          dsimp only [r, fractCube]
          rw [Int.fract, show ⌊y k⌋ = N₀ k - 1 from hN_eq]
          push_cast
          ring
        refine Or.inr ⟨hMm1, hr₀_zero, ?_⟩
        rw [Subtype.dist_eq, Real.dist_eq, hr_eq,
          show ((1 : unitInterval) : ℝ) = 1 from rfl,
          show y k - (N₀ k : ℝ) + 1 - 1 = y k - (N₀ k : ℝ) by ring,
          abs_of_neg (by linarith)]
        linarith
    · have hck : c k = min (y₀ k - (N₀ k : ℝ)) ((N₀ k : ℝ) + 1 - y₀ k) :=
        ite_eq_right_iff.mpr fun h ↦ absurd h heq
      rw [hck, le_min_iff] at hdk
      rw [abs_sub_lt_iff] at hyk
      have hN_eq : N k = N₀ k := by
        dsimp only [N, floorVec]
        rw [Int.floor_eq_iff]
        exact ⟨by linarith, by linarith⟩
      have hM0 : M k = 0 := by simp [M, hN_eq]
      have hr_eq : (r k : ℝ) = y k - (N₀ k : ℝ) := by
        dsimp only [r, fractCube]
        rw [Int.fract, show ⌊y k⌋ = N₀ k from hN_eq]
      have hr₀_eq : (r₀ k : ℝ) = y₀ k - (N₀ k : ℝ) := by
        dsimp only [r₀, fractCube]
        rfl
      refine Or.inl ⟨hM0, ?_⟩
      rw [Subtype.dist_eq, Real.dist_eq, hr_eq, hr₀_eq,
        show y k - (N₀ k : ℝ) - (y₀ k - (N₀ k : ℝ)) = y k - y₀ k by ring]
      exact hy_close k
  have hM_valid : M ∈ S_valid := by
    rw [Finset.mem_filter]
    refine ⟨Fintype.mem_piFinset.mpr fun k ↦ ?_, fun k hm1 ↦ ?_⟩
    · rcases hcoord_cases k with ⟨h0, _⟩ | ⟨hm1, _, _⟩
      · simp [h0]
      · simp [hm1]
    · rcases hcoord_cases k with ⟨h0, _⟩ | ⟨_, hr₀_zero, _⟩
      · omega
      · exact hr₀_zero
  have hp_WM : stoneCechShift N p ∈ W_M M hM_valid := by
    have hp_img : p ∈ stoneCechShift (-(N₀ + M)) '' W_M M hM_valid := by
      simp only [W, Set.mem_iInter] at hp_W
      exact hp_W ⟨M, hM_valid⟩
    rcases hp_img with ⟨w, hw, rfl⟩
    have hN_add : N = N₀ + M := by simp [M]
    rw [hN_add, stoneCechShift_self_neg]
    exact hw
  have hr_dist : ∀ k : Fin n, dist (r k) (rM M hM_valid k) < ε_M M hM_valid := by
    intro k
    refine lt_of_lt_of_le ?_ (hδ_ε M hM_valid)
    rcases hcoord_cases k with ⟨h0, hdist⟩ | ⟨hm1, hr₀_zero, hdist⟩
    · have hrM_eq : rM M hM_valid k = r₀ k := by
        ext
        dsimp only [rM]
        rw [h0, Int.cast_zero, sub_zero]
      rw [hrM_eq]
      exact hdist
    · have hrM_eq : rM M hM_valid k = 1 := by
        ext
        dsimp only [rM]
        rw [hm1, hr₀_zero, Int.cast_neg, Int.cast_one,
          show ((1 : unitInterval) : ℝ) = 1 from rfl]
        norm_num
      rw [hrM_eq]
      exact hdist
  change q (stoneCechShift N p, r) ∈ U
  exact hWB_mem M hM_valid (stoneCechShift N p) r hp_WM hr_dist

noncomputable instance instContinuousVAddAmbitQuotient (n : ℕ) :
    ContinuousVAdd (Fin n → ℝ) (AmbitQuotient n) where
  continuous_vadd := by
    have hprod : Topology.IsQuotientMap
        (Prod.map (id : (Fin n → ℝ) → (Fin n → ℝ))
          (fun a : StoneCech (Fin n → ℤ) × UnitCube n ↦ ambitQuotMk a.1 a.2)) :=
      isQuotientMap_prodMap_id_of_locallyCompactSpace (isQuotientMap_ambitQuotMk n)
    rw [hprod.continuous_iff, continuous_iff_continuousAt]
    rintro ⟨x₀, ⟨p₀, i₀⟩⟩
    exact continuousAt_vadd_quotient x₀ p₀ i₀

/-- Continuity of $\Lambda_2(\vec{j}, \cdot)$ on $(\beta(\mathbb{Z}^n) \times \mathbb{I}^n)/h$. -/
@[continuity, fun_prop]
theorem continuous_lambdaTwo {n : ℕ} (j : Fin n → ℝ) : Continuous (lambdaTwo j) := by
  change Continuous fun w : AmbitQuotient n ↦ j +ᵥ w
  exact continuous_const_vadd j

/-- The translation map $\Lambda_2(\vec{j}, \cdot)$ as a self-homeomorphism of
$(\beta(\mathbb{Z}^n) \times \mathbb{I}^n)/h$ with inverse $\Lambda_2(-\vec{j}, \cdot)$. -/
noncomputable def lambdaTwoHomeomorph {n : ℕ} (j : Fin n → ℝ) :
    AmbitQuotient n ≃ₜ AmbitQuotient n where
  toFun := lambdaTwo j
  invFun := lambdaTwo (-j)
  left_inv w := by rw [← lambdaTwo_add, neg_add_cancel, lambdaTwo_zero]
  right_inv w := by rw [← lambdaTwo_add, add_neg_cancel, lambdaTwo_zero]
  continuous_toFun := continuous_lambdaTwo j
  continuous_invFun := continuous_lambdaTwo (-j)

@[simp]
theorem lambdaTwoHomeomorph_apply {n : ℕ} (j : Fin n → ℝ) (w : AmbitQuotient n) :
    lambdaTwoHomeomorph j w = lambdaTwo j w := by rfl

@[simp]
theorem lambdaTwoHomeomorph_symm_apply {n : ℕ} (j : Fin n → ℝ) (w : AmbitQuotient n) :
    (lambdaTwoHomeomorph j).symm w = lambdaTwo (-j) w := by rfl

end Continuity

/-! ### 5. Lemma 1: Density of the basepoint orbit -/

section Ambit

/-- Every discrete grid quotient point $[(\vec{z}, \vec{i})]_h$ maps to
$(\vec{z} + \vec{i}) +_v [(0, 0)]_h$ in $(\beta(\mathbb{Z}^n) \times \mathbb{I}^n)/h$. -/
theorem gridQuotientToAmbitQuotient_mk_eq_vadd (n : ℕ) (z : Fin n → ℤ) (i : UnitCube n) :
    gridQuotientToAmbitQuotient n (gridQuotMk z i) = gridToRn (z, i) +ᵥ ambitBase n := by
  rw [gridQuotientToAmbitQuotient_mk, vadd_ambitBase]
  have hfloor : (fun k ↦ ⌊gridToRn (z, i) k⌋) = (fun k ↦ ⌊(i k : ℝ)⌋) + z := by
    ext k
    simp only [gridToRn_apply, Pi.add_apply]
    rw [add_comm (z k : ℝ) (i k : ℝ), Int.floor_add_intCast]
  have hfract : (fun k : Fin n ↦
      (⟨Int.fract (gridToRn (z, i) k), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩ :
        unitInterval)) =
      fun k ↦ ⟨Int.fract (i k : ℝ), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩ := by
    ext k
    simp only [gridToRn_apply]
    rw [add_comm (z k : ℝ) (i k : ℝ), Int.fract_add_intCast]
  have hunit : stoneCechUnit ((fun k ↦ ⌊(i k : ℝ)⌋) + z) =
      stoneCechShift (fun k ↦ ⌊(i k : ℝ)⌋) (stoneCechUnit z) := by
    rw [stoneCechShift_stoneCechUnit]
    congr 1
    ext k
    simp only [intShift_apply, Pi.add_apply]
    omega
  rw [hfloor, hfract, hunit]
  refine (ambitQuotMk_stoneCechShift_of_eq_add (stoneCechUnit z) fun k ↦ ?_).symm
  dsimp only
  linarith [Int.floor_add_fract (i k : ℝ)]

/-- **Lemma 1 (`arXiv:2211.16413`, Section 3)**: the $\mathbb{R}^n$-orbit of $[(0, 0)]_h$ is
dense in $(\beta(\mathbb{Z}^n) \times \mathbb{I}^n)/h$. -/
theorem dense_orbit_ambitBase (n : ℕ) :
    Dense (AddAction.orbit (Fin n → ℝ) (ambitBase n)) := by
  let emb : (Fin n → ℤ) × UnitCube n → StoneCech (Fin n → ℤ) × UnitCube n :=
    Prod.map stoneCechUnit id
  have hemb_dense : DenseRange emb := denseRange_stoneCechUnit.prodMap denseRange_id
  let q : StoneCech (Fin n → ℤ) × UnitCube n → AmbitQuotient n := fun a ↦ ambitQuotMk a.1 a.2
  have hq_dense : DenseRange (q ∘ emb) :=
    (isQuotientMap_ambitQuotMk n).surjective.denseRange.comp hemb_dense
      (isQuotientMap_ambitQuotMk n).continuous
  refine hq_dense.mono ?_
  rintro _ ⟨⟨z, i⟩, rfl⟩
  change ambitQuotMk (stoneCechUnit z) i ∈ AddAction.orbit (Fin n → ℝ) (ambitBase n)
  rw [← gridQuotientToAmbitQuotient_mk, gridQuotientToAmbitQuotient_mk_eq_vadd]
  exact AddAction.mem_orbit (ambitBase n) (gridToRn (z, i))

/-- **Lemma 1 (`arXiv:2211.16413`, Section 3)**: the dynamical system
$(\mathbb{R}^n, (\beta(\mathbb{Z}^n) \times \mathbb{I}^n)/h, \sigma; [(0, 0)]_h)$ is an
$\mathbb{R}^n$-ambit. -/
theorem ambitQuotient_isAmbit (n : ℕ) :
    AddAction.IsAmbit (Fin n → ℝ) (ambitBase n) :=
  dense_orbit_ambitBase n

end Ambit

end Papers.arxiv_2211_16413
