module

/- Source paper attribution (adapted work):
   Adapted from: Giovanni Domenico Di Salvo (Giovanni D. Di Salvo), "Extended explanation of
   Orevkov's paper on proper holomorphic embeddings of complements of Cantor sets in C^2 and a
   discussion of their measure", arXiv:2211.05046 (v3), https://arxiv.org/abs/2211.05046
   (DOI: 10.48550/arXiv.2211.05046v2). Copyright (c) 2022 Giovanni Domenico Di Salvo, retained
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode); provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original author or licensor is implied.
-/

public import «Papers».arxiv_2211_05046.EmbeddingStability
public import «Papers».arxiv_2211_05046.RationalRecurrence

import TauCeti.Geometry.Manifold.Connected

/-!
# Geometric Domains, Rational Shears, and Iterated Holomorphic Curve Embeddings

Geometric domains in $\mathbb{C}^2$, rational shears $f_n$, iterated curve mappings
$\gamma_n : \overline{\mathbb{C}} \to \overline{\mathbb{C}^2}$, curves $A_n$, rational-pair
formula $\gamma_n = (r_{n-1}, r_n)$ or $(r_n, r_{n-1})$, pole properties, and proper holomorphic
smooth embeddings of $\gamma_n$ from Sections 2.3, 3.1, and 3.2 of `arXiv:2211.05046v3`.

## Main declarations

* `Papers.arxiv_2211_05046.openThickening`, `Papers.arxiv_2211_05046.diskD`,
  `Papers.arxiv_2211_05046.cylV`,
  `Papers.arxiv_2211_05046.cylH`, `Papers.arxiv_2211_05046.unionCyl`,
  `Papers.arxiv_2211_05046.bidiskB`.
* `Papers.arxiv_2211_05046.shearHol`, `Papers.arxiv_2211_05046.shearPolarSet`,
  `Papers.arxiv_2211_05046.shearMap`,
  `Papers.arxiv_2211_05046.shearExt`, `Papers.arxiv_2211_05046.iterShearExt`,
  `Papers.arxiv_2211_05046.gammaMap`,
  `Papers.arxiv_2211_05046.curveA`.
* `Papers.arxiv_2211_05046.gammaMap_eq_ratPair`, `Papers.arxiv_2211_05046.continuous_gammaMap`,
  `Papers.arxiv_2211_05046.gammaPoleFinset`,
  `Papers.arxiv_2211_05046.gammaMap_preimage_infty_ssubset_succ`,
  `Papers.arxiv_2211_05046.isConnected_curveA_sdiff_infty`.
* `Papers.arxiv_2211_05046.gammaRegularOpens`, `Papers.arxiv_2211_05046.gammaAffineHol`,
  `Papers.arxiv_2211_05046.gammaHolOnRegular`,
  `Papers.arxiv_2211_05046.isSmoothEmbedding_gammaHolOnRegular`.

## Source correspondence

* Section 2.3 (`\label{def}`, `\label{rat}`): `openThickening`, `diskD`, `cylV`, `cylH`,
  `unionCyl`, `bidiskB`, `shearHol`, `shearMap`, `shearExt`, `gammaMap`, `curveA`,
  `gammaMap_eq_ratPair`, `continuous_gammaMap`.
* Section 3.1 (`\label{vhcomp}`, `\label{incl}`, `\label{elem}`): `gammaPoleFinset`,
  `card_gammaPoleFinset`, `gammaMap_preimage_infty_ssubset_succ`, `isConnected_curveA_sdiff_infty`.
* Section 3.2 (`\label{sets}`, lines 344–356): `gammaRegularOpens`, `gammaAffineHol`,
  `gammaHolOnRegular`, `isProperMap_gammaHolOnRegular`, `isSmoothEmbedding_gammaHolOnRegular`.
-/

@[expose] public section

open Filter Function Metric Polynomial Set Topology
open scoped Manifold OnePoint

namespace Papers.arxiv_2211_05046

/-! ### 1. Open thickenings, disks, cylinders, and bidisks in `ℂ²` -/

/-- Open $\alpha$-thickening $B(\alpha) = \{z \in \mathbb{C}^2 : \mathrm{dist}(z, B) < \alpha\}$. -/
noncomputable def openThickening (B : Set (EuclideanSpace ℂ (Fin 2))) (α : ℝ) :
    Set (EuclideanSpace ℂ (Fin 2)) := Metric.thickening α B
/-- Definitional unfolding of `openThickening`. -/
theorem openThickening_def (B : Set (EuclideanSpace ℂ (Fin 2))) (α : ℝ) :
    openThickening B α = Metric.thickening α B := rfl
/-- `openThickening B α` is open in `EuclideanSpace ℂ (Fin 2)`. -/
theorem isOpen_openThickening (B : Set (EuclideanSpace ℂ (Fin 2))) (α : ℝ) :
    IsOpen (openThickening B α) := Metric.isOpen_thickening
@[simp, grind =] theorem mem_openThickening_iff_exists_dist_lt
    {B : Set (EuclideanSpace ℂ (Fin 2))} {α : ℝ} {z : EuclideanSpace ℂ (Fin 2)} :
    z ∈ openThickening B α ↔ ∃ w ∈ B, dist z w < α := Metric.mem_thickening_iff
/-- For nonempty `B`, `z ∈ openThickening B α ↔ Metric.infDist z B < α`. -/
@[grind =] theorem mem_openThickening_iff_infDist_lt {B : Set (EuclideanSpace ℂ (Fin 2))}
    (hB : B.Nonempty) {α : ℝ} {z : EuclideanSpace ℂ (Fin 2)} :
    z ∈ openThickening B α ↔ Metric.infDist z B < α := Metric.mem_thickening_iff_infDist_lt hB

/-- Open complex disk $D_n = \{z \in \mathbb{C} : |z| < R_n\}$. -/
noncomputable def diskD (R : ℕ → ℝ) (n : ℕ) : Set ℂ := Metric.ball (0 : ℂ) (R n)
/-- Definitional unfolding of `diskD`. -/
theorem diskD_def (R : ℕ → ℝ) (n : ℕ) : diskD R n = Metric.ball (0 : ℂ) (R n) := rfl
@[simp, grind =] theorem mem_diskD_iff {R : ℕ → ℝ} {n : ℕ} {z : ℂ} :
    z ∈ diskD R n ↔ ‖z‖ < R n := by simp [diskD]

/-- Open vertical cylinder $C_n^v = D_n \times \mathbb{C}$. -/
noncomputable def cylV (R : ℕ → ℝ) (n : ℕ) : Set (EuclideanSpace ℂ (Fin 2)) := {v | v 0 ∈ diskD R n}
/-- Definitional unfolding of `cylV`. -/
theorem cylV_def (R : ℕ → ℝ) (n : ℕ) : cylV R n = {v | v 0 ∈ diskD R n} := rfl
@[simp, grind =] theorem mem_cylV_iff {R : ℕ → ℝ} {n : ℕ} {v : EuclideanSpace ℂ (Fin 2)} :
    v ∈ cylV R n ↔ ‖v 0‖ < R n := by simp [cylV]

/-- Open horizontal cylinder $C_n^h = \mathbb{C} \times D_n$. -/
noncomputable def cylH (R : ℕ → ℝ) (n : ℕ) : Set (EuclideanSpace ℂ (Fin 2)) := {v | v 1 ∈ diskD R n}
/-- Definitional unfolding of `cylH`. -/
theorem cylH_def (R : ℕ → ℝ) (n : ℕ) : cylH R n = {v | v 1 ∈ diskD R n} := rfl
@[simp, grind =] theorem mem_cylH_iff {R : ℕ → ℝ} {n : ℕ} {v : EuclideanSpace ℂ (Fin 2)} :
    v ∈ cylH R n ↔ ‖v 1‖ < R n := by simp [cylH]

/-- Union $C_n = C_n^v \cup C_n^h$ of the vertical and horizontal open cylinders. -/
noncomputable def unionCyl (R : ℕ → ℝ) (n : ℕ) : Set (EuclideanSpace ℂ (Fin 2)) :=
  cylV R n ∪ cylH R n
/-- Definitional unfolding of `unionCyl`. -/
theorem unionCyl_def (R : ℕ → ℝ) (n : ℕ) : unionCyl R n = cylV R n ∪ cylH R n := rfl
@[simp, grind =] theorem mem_unionCyl_iff {R : ℕ → ℝ} {n : ℕ} {v : EuclideanSpace ℂ (Fin 2)} :
    v ∈ unionCyl R n ↔ ‖v 0‖ < R n ∨ ‖v 1‖ < R n := by simp [unionCyl]

/-- `cylV R n` is open in `EuclideanSpace ℂ (Fin 2)`. -/
theorem isOpen_cylV (R : ℕ → ℝ) (n : ℕ) : IsOpen (cylV R n) :=
  Metric.isOpen_ball.preimage (PiLp.continuous_apply 2 _ 0)
/-- `cylH R n` is open in `EuclideanSpace ℂ (Fin 2)`. -/
theorem isOpen_cylH (R : ℕ → ℝ) (n : ℕ) : IsOpen (cylH R n) :=
  Metric.isOpen_ball.preimage (PiLp.continuous_apply 2 _ 1)
/-- `unionCyl R n` is open in `EuclideanSpace ℂ (Fin 2)`. -/
theorem isOpen_unionCyl (R : ℕ → ℝ) (n : ℕ) : IsOpen (unionCyl R n) :=
  (isOpen_cylV R n).union (isOpen_cylH R n)

/-- Closed bidisk $B_n = \overline{D}_n \times \overline{D}_n$. -/
noncomputable def bidiskB (R : ℕ → ℝ) (n : ℕ) : Set (EuclideanSpace ℂ (Fin 2)) :=
  {v | ‖v 0‖ ≤ R n ∧ ‖v 1‖ ≤ R n}
/-- Definitional unfolding of `bidiskB`. -/
theorem bidiskB_def (R : ℕ → ℝ) (n : ℕ) : bidiskB R n = {v | ‖v 0‖ ≤ R n ∧ ‖v 1‖ ≤ R n} := rfl
@[simp, grind =] theorem mem_bidiskB_iff {R : ℕ → ℝ} {n : ℕ} {v : EuclideanSpace ℂ (Fin 2)} :
    v ∈ bidiskB R n ↔ ‖v 0‖ ≤ R n ∧ ‖v 1‖ ≤ R n := Iff.rfl
/-- `bidiskB R n` is closed in `EuclideanSpace ℂ (Fin 2)`. -/
theorem isClosed_bidiskB (R : ℕ → ℝ) (n : ℕ) : IsClosed (bidiskB R n) :=
  (isClosed_le (continuous_norm.comp (PiLp.continuous_apply 2 _ 0)) continuous_const).inter
    (isClosed_le (continuous_norm.comp (PiLp.continuous_apply 2 _ 1)) continuous_const)
/-- `bidiskB R n` is compact in `EuclideanSpace ℂ (Fin 2)`. -/
theorem isCompact_bidiskB (R : ℕ → ℝ) (n : ℕ) : IsCompact (bidiskB R n) := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_bidiskB R n) ?_
  rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℂ (Fin 2))]
  refine ⟨Real.sqrt 2 * max (R n) 0, fun v hv ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (norm_le_sqrt_two_mul_max v).trans (mul_le_mul_of_nonneg_left
    (max_le (hv.1.trans (le_max_left _ _)) (hv.2.trans (le_max_left _ _))) (Real.sqrt_nonneg 2))
/-- Monotonicity of closed bidisks `bidiskB` in the radius. -/
theorem bidiskB_mono {R : ℕ → ℝ} {j k : ℕ} (h : R j ≤ R k) : bidiskB R j ⊆ bidiskB R k :=
  fun _ hv ↦ ⟨hv.1.trans h, hv.2.trans h⟩
/-- When `0 ≤ R n`, the origin belongs to `bidiskB R n`. -/
theorem zero_mem_bidiskB {R : ℕ → ℝ} {n : ℕ} (hR : 0 ≤ R n) :
    (0 : EuclideanSpace ℂ (Fin 2)) ∈ bidiskB R n := by simp [hR]
/-- When `R 0 = 0`, `bidiskB R 0 = {0}`. -/
theorem bidiskB_zero_of_eq_zero {R : ℕ → ℝ} (hR0 : R 0 = 0) : bidiskB R 0 = {0} := by
  ext v; rw [mem_bidiskB_iff, hR0, Set.mem_singleton_iff]
  refine ⟨fun ⟨hv0, hv1⟩ ↦ ?_, fun hv ↦ by simp [hv]⟩
  rw [← c2_eta v, norm_le_zero_iff.mp hv0, norm_le_zero_iff.mp hv1, c2_zero_zero]

/-- For positive radius `0 < R n`, `bidiskB R n = closure (cylV R n ∩ cylH R n)`. -/
theorem bidiskB_eq_closure_inter {R : ℕ → ℝ} {n : ℕ} (hR : 0 < R n) :
    bidiskB R n = closure (cylV R n ∩ cylH R n) := by
  refine Subset.antisymm (fun v hv ↦ ?_) ((isClosed_bidiskB R n).closure_subset_iff.mpr
    fun v ⟨hv0, hv1⟩ ↦ ⟨(mem_cylV_iff.mp hv0).le, (mem_cylH_iff.mp hv1).le⟩)
  let c : ℕ → ℝ := fun k ↦ 1 - 1 / (((k + 1 : ℕ) : ℝ) + 1)
  have hmem : ∀ k : ℕ, c k • v ∈ cylV R n ∩ cylH R n := fun k ↦ by
    have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) + 1 := by positivity
    have h1le : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (k + 1)]
    have hc0 : 0 ≤ c k := sub_nonneg.mpr (div_le_one_of_le₀ h1le hk_pos.le)
    have hc1 : c k < 1 := sub_lt_self 1 (div_pos zero_lt_one hk_pos)
    have hcoord : ∀ i : Fin 2, ‖v i‖ ≤ R n → ‖(c k • v) i‖ < R n := fun i hvi ↦ by
      simp only [PiLp.smul_apply, Complex.real_smul, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg hc0]
      exact (mul_le_mul_of_nonneg_left hvi hc0).trans_lt
        ((mul_lt_mul_of_pos_right hc1 hR).trans_eq (one_mul _))
    exact ⟨mem_cylV_iff.mpr (hcoord 0 hv.1), mem_cylH_iff.mpr (hcoord 1 hv.2)⟩
  have hc_lim : Tendsto c atTop (𝓝 (1 : ℝ)) := by
    simpa [c, sub_zero] using tendsto_const_nhds.sub
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1))
  exact mem_closure_of_tendsto (by simpa using hc_lim.smul_const v) (Eventually.of_forall hmem)

/-- Euclidean and coordinate norm bounds on `closure (openThickening (bidiskB R n) α)`. -/
theorem norm_bounds_of_mem_closure_openThickening_bidiskB {R : ℕ → ℝ} {n : ℕ} {α : ℝ}
    {v : EuclideanSpace ℂ (Fin 2)} (hv : v ∈ closure (openThickening (bidiskB R n) α)) :
    ‖v‖ ≤ Real.sqrt 2 * R n + α ∧ ‖v 0‖ ≤ R n + α ∧ ‖v 1‖ ≤ R n + α := by
  have hS_closed : IsClosed {u : EuclideanSpace ℂ (Fin 2) |
      ‖u‖ ≤ Real.sqrt 2 * R n + α ∧ ‖u 0‖ ≤ R n + α ∧ ‖u 1‖ ≤ R n + α} :=
    (isClosed_le continuous_norm continuous_const).inter
      ((isClosed_le (continuous_norm.comp (PiLp.continuous_apply 2 _ 0)) continuous_const).inter
        (isClosed_le (continuous_norm.comp (PiLp.continuous_apply 2 _ 1)) continuous_const))
  refine hS_closed.closure_subset_iff.mpr (fun u hu ↦ ?_) hv
  obtain ⟨w, hw, huw⟩ := mem_openThickening_iff_exists_dist_lt.mp hu
  rw [dist_eq_norm] at huw
  have hw_norm : ‖w‖ ≤ Real.sqrt 2 * R n := (norm_le_sqrt_two_mul_max w).trans
    (mul_le_mul_of_nonneg_left (max_le hw.1 hw.2) (Real.sqrt_nonneg 2))
  have hu_norm : ‖u‖ ≤ Real.sqrt 2 * R n + α := by
    have := norm_add_le (u - w) w; rw [sub_add_cancel] at this; linarith
  have hu_coord : ∀ i : Fin 2, ‖w i‖ ≤ R n → ‖u i‖ ≤ R n + α := fun i hwi ↦ by
    have h1 : ‖u i‖ ≤ ‖(u - w) i‖ + ‖w i‖ := by simpa using norm_add_le ((u - w) i) (w i)
    have h2 := norm_coord_le (u - w) i; linarith
  exact ⟨hu_norm, hu_coord 0 hw.1, hu_coord 1 hw.2⟩

/-! ### 2. Rational shears `f_n` and analytic invertibility off polar hyperplanes -/

/-- Finite holomorphic expression for the $n$-th shear on `EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def shearHol (ε : ℕ → ℝ) (a : ℕ → ℂ) (n : ℕ)
    (v : EuclideanSpace ℂ (Fin 2)) : EuclideanSpace ℂ (Fin 2) :=
  if Odd n then c2 (v 0) (v 1 + shearTerm (ε n) (a n) (v 0))
  else c2 (v 0 + shearTerm (ε n) (a n) (v 1)) (v 1)
/-- Definitional unfolding of `shearHol`. -/
theorem shearHol_def (ε : ℕ → ℝ) (a : ℕ → ℂ) (n : ℕ) (v : EuclideanSpace ℂ (Fin 2)) :
    shearHol ε a n v = if Odd n then c2 (v 0) (v 1 + shearTerm (ε n) (a n) (v 0))
      else c2 (v 0 + shearTerm (ε n) (a n) (v 1)) (v 1) := rfl
/-- Odd-step formula for `shearHol`. -/
@[grind =] theorem shearHol_of_odd (ε : ℕ → ℝ) (a : ℕ → ℂ) {n : ℕ} (h : Odd n)
    (v : EuclideanSpace ℂ (Fin 2)) :
    shearHol ε a n v = c2 (v 0) (v 1 + shearTerm (ε n) (a n) (v 0)) := by simp [shearHol, h]
/-- Even-step formula for `shearHol`. -/
@[grind =] theorem shearHol_of_even (ε : ℕ → ℝ) (a : ℕ → ℂ) {n : ℕ} (h : Even n)
    (v : EuclideanSpace ℂ (Fin 2)) :
    shearHol ε a n v = c2 (v 0 + shearTerm (ε n) (a n) (v 1)) (v 1) := by
  simp [shearHol, Nat.not_odd_iff_even.mpr h]
/-- Pointwise congruence for `shearHol` when `ε n = ε' n` and `a n = a' n`. -/
theorem shearHol_congr_step {ε ε' : ℕ → ℝ} {a a' : ℕ → ℂ} {n : ℕ}
    (hε : ε n = ε' n) (ha : a n = a' n) (v : EuclideanSpace ℂ (Fin 2)) :
    shearHol ε a n v = shearHol ε' a' n v := by simp [shearHol, hε, ha]

/-- Polar hyperplane of the $n$-th rational shear. -/
def shearPolarSet (a : ℕ → ℂ) (n : ℕ) : Set (EuclideanSpace ℂ (Fin 2)) :=
  if Odd n then {v | v 0 = a n} else {v | v 1 = a n}
/-- Definitional unfolding of `shearPolarSet`. -/
theorem shearPolarSet_def (a : ℕ → ℂ) (n : ℕ) :
    shearPolarSet a n = if Odd n then {v | v 0 = a n} else {v | v 1 = a n} := rfl
@[simp, grind =] theorem mem_shearPolarSet_iff {a : ℕ → ℂ} {n : ℕ}
    {v : EuclideanSpace ℂ (Fin 2)} :
    v ∈ shearPolarSet a n ↔ (if Odd n then v 0 else v 1) = a n := by
  by_cases h : Odd n <;> simp [shearPolarSet, h]
/-- `shearPolarSet a n` is closed in `EuclideanSpace ℂ (Fin 2)`. -/
theorem isClosed_shearPolarSet (a : ℕ → ℂ) (n : ℕ) : IsClosed (shearPolarSet a n) := by
  by_cases h : Odd n <;> simp only [shearPolarSet, h, ↓reduceIte]
  · exact isClosed_eq (PiLp.continuous_apply 2 _ 0) continuous_const
  · exact isClosed_eq (PiLp.continuous_apply 2 _ 1) continuous_const
/-- The complement `(shearPolarSet a n)ᶜ` is open in `EuclideanSpace ℂ (Fin 2)`. -/
theorem isOpen_compl_shearPolarSet (a : ℕ → ℂ) (n : ℕ) : IsOpen (shearPolarSet a n)ᶜ :=
  (isClosed_shearPolarSet a n).isOpen_compl

/-- Rational shear $f_n : \mathbb{C}^2 \to \overline{\mathbb{C}^2}$. -/
noncomputable def shearMap (ε : ℕ → ℝ) (a : ℕ → ℂ) (n : ℕ)
    (v : EuclideanSpace ℂ (Fin 2)) : OnePoint (EuclideanSpace ℂ (Fin 2)) := by
  classical exact if v ∈ shearPolarSet a n then ∞
    else (shearHol ε a n v : OnePoint (EuclideanSpace ℂ (Fin 2)))
/-- Definitional unfolding of `shearMap`. -/
theorem shearMap_def (ε : ℕ → ℝ) (a : ℕ → ℂ) (n : ℕ) (v : EuclideanSpace ℂ (Fin 2)) :
    shearMap ε a n v = @ite _ (v ∈ shearPolarSet a n) (Classical.propDecidable _) ∞
      (shearHol ε a n v : OnePoint (EuclideanSpace ℂ (Fin 2))) := by unfold shearMap; congr!
/-- On `shearPolarSet a n`, `shearMap ε a n` evaluates to `∞`. -/
@[grind =] theorem shearMap_of_mem {ε : ℕ → ℝ} {a : ℕ → ℂ} {n : ℕ} {v : EuclideanSpace ℂ (Fin 2)}
    (hv : v ∈ shearPolarSet a n) : shearMap ε a n v = ∞ := by classical simp [shearMap, hv]
/-- Off `shearPolarSet a n`, `shearMap ε a n` evaluates to `(shearHol ε a n v : OnePoint _)`. -/
@[grind =] theorem shearMap_of_notMem {ε : ℕ → ℝ} {a : ℕ → ℂ} {n : ℕ} {v : EuclideanSpace ℂ (Fin 2)}
    (hv : v ∉ shearPolarSet a n) :
    shearMap ε a n v = (shearHol ε a n v : OnePoint (EuclideanSpace ℂ (Fin 2))) := by
  classical simp [shearMap, hv]
/-- `shearMap ε a n v = ∞` holds if and only if `v ∈ shearPolarSet a n`. -/
theorem shearMap_eq_infty_iff {ε : ℕ → ℝ} {a : ℕ → ℂ} {n : ℕ} {v : EuclideanSpace ℂ (Fin 2)} :
    shearMap ε a n v = ∞ ↔ v ∈ shearPolarSet a n := by
  by_cases hv : v ∈ shearPolarSet a n <;> simp [shearMap_of_mem, shearMap_of_notMem, hv]

/-- Extension of the $n$-th shear to `OnePoint (EuclideanSpace ℂ (Fin 2))`, sending `∞` to `∞`. -/
noncomputable def shearExt (ε : ℕ → ℝ) (a : ℕ → ℂ) (n : ℕ)
    (p : OnePoint (EuclideanSpace ℂ (Fin 2))) : OnePoint (EuclideanSpace ℂ (Fin 2)) :=
  p.elim ∞ (shearMap ε a n)
/-- Definitional unfolding of `shearExt`. -/
theorem shearExt_def (ε : ℕ → ℝ) (a : ℕ → ℂ) (n : ℕ)
    (p : OnePoint (EuclideanSpace ℂ (Fin 2))) : shearExt ε a n p = p.elim ∞ (shearMap ε a n) := rfl
@[simp, grind =] theorem shearExt_infty (ε : ℕ → ℝ) (a : ℕ → ℂ) (n : ℕ) :
    shearExt ε a n ∞ = ∞ := rfl
@[simp, grind =] theorem shearExt_coe (ε : ℕ → ℝ) (a : ℕ → ℂ) (n : ℕ)
    (v : EuclideanSpace ℂ (Fin 2)) :
    shearExt ε a n (v : OnePoint (EuclideanSpace ℂ (Fin 2))) = shearMap ε a n v := rfl
/-- Pointwise congruence for `shearExt` when `ε n = ε' n` and `a n = a' n`. -/
theorem shearExt_congr_step {ε ε' : ℕ → ℝ} {a a' : ℕ → ℂ} {n : ℕ}
    (hε : ε n = ε' n) (ha : a n = a' n) (p : OnePoint (EuclideanSpace ℂ (Fin 2))) :
    shearExt ε a n p = shearExt ε' a' n p := by
  induction p using OnePoint.rec with
  | infty => rfl
  | coe _ => classical simp [shearExt_coe, shearMap, shearPolarSet, shearHol, hε, ha]

/-- `shearHol ε a n` preserves membership in `shearPolarSet a n`. -/
@[grind =] theorem shearHol_mem_shearPolarSet_iff (ε : ℕ → ℝ) (a : ℕ → ℂ) (n : ℕ)
    (v : EuclideanSpace ℂ (Fin 2)) :
    shearHol ε a n v ∈ shearPolarSet a n ↔ v ∈ shearPolarSet a n := by
  by_cases h : Odd n <;> simp [shearHol, h]
/-- `shearHol (fun k ↦ -ε k) a n` is a left inverse to `shearHol ε a n`. -/
@[simp, grind =] theorem shearHol_neg_comp_apply (ε : ℕ → ℝ) (a : ℕ → ℂ) (n : ℕ)
    (v : EuclideanSpace ℂ (Fin 2)) : shearHol (fun k ↦ -ε k) a n (shearHol ε a n v) = v := by
  have hneg : ∀ z : ℂ, shearTerm (-ε n) (a n) z = -shearTerm (ε n) (a n) z := fun z ↦ by
    rw [shearTerm_def, shearTerm_def, Complex.ofReal_neg, neg_div]
  by_cases h : Odd n <;> simp [shearHol, h, hneg, c2_eta]
/-- Right-inverse form of `shearHol_neg_comp_apply`. -/
@[simp, grind =] theorem shearHol_comp_neg_apply (ε : ℕ → ℝ) (a : ℕ → ℂ) (n : ℕ)
    (v : EuclideanSpace ℂ (Fin 2)) : shearHol ε a n (shearHol (fun k ↦ -ε k) a n v) = v := by
  simpa using shearHol_neg_comp_apply (fun k ↦ -ε k) a n v
/-- `shearHol ε a n` is globally bijective on `EuclideanSpace ℂ (Fin 2)`. -/
theorem shearHol_bijective (ε : ℕ → ℝ) (a : ℕ → ℂ) (n : ℕ) :
    Function.Bijective (shearHol ε a n) :=
  ⟨fun _ _ h ↦ by simpa using congrArg (shearHol (fun k ↦ -ε k) a n) h,
    fun v ↦ ⟨shearHol (fun k ↦ -ε k) a n v, shearHol_comp_neg_apply ε a n v⟩⟩
/-- `shearHol ε a n` maps `(shearPolarSet a n)ᶜ` bijectively onto `(shearPolarSet a n)ᶜ`. -/
theorem bijOn_shearHol_compl_polar (ε : ℕ → ℝ) (a : ℕ → ℂ) (n : ℕ) :
    Set.BijOn (shearHol ε a n) (shearPolarSet a n)ᶜ (shearPolarSet a n)ᶜ :=
  ⟨fun v hv ↦ (shearHol_mem_shearPolarSet_iff ε a n v).not.mpr hv,
    (shearHol_bijective ε a n).injective.injOn, fun v hv ↦
      ⟨shearHol (fun k ↦ -ε k) a n v,
        (shearHol_mem_shearPolarSet_iff (fun k ↦ -ε k) a n v).not.mpr hv,
        shearHol_comp_neg_apply ε a n v⟩⟩

section AnalyticShear
open scoped ContDiff

/-- `shearHol ε a n` is complex-analytic (`ContDiffOn ℂ ω`) on `(shearPolarSet a n)ᶜ`. -/
theorem contDiffOn_shearHol_compl_polar (ε : ℕ → ℝ) (a : ℕ → ℂ) (n : ℕ) :
    ContDiffOn ℂ ω (shearHol ε a n) (shearPolarSet a n)ᶜ := by
  have hfun : shearTerm (ε n) (a n) = fun w : ℂ ↦ (ε n : ℂ) / (w - a n) := by
    ext w; exact shearTerm_def _ _ _
  have hg : ContDiffOn ℂ ω (shearTerm (ε n) (a n)) {z : ℂ | z ≠ a n} := by
    refine DifferentiableOn.contDiffOn (fun z hz ↦ ?_) isOpen_ne; rw [hfun]
    exact ((differentiableAt_const (ε n : ℂ)).div
      ((differentiable_id.sub_const (a n)).differentiableAt)
      (sub_ne_zero.mpr hz)).differentiableWithinAt
  have hc0 : ContDiffOn ℂ ω (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) (shearPolarSet a n)ᶜ :=
    (contDiff_fst.comp complex2LinearEquivProd.contDiff).contDiffOn
  have hc1 : ContDiffOn ℂ ω (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) (shearPolarSet a n)ᶜ :=
    (contDiff_snd.comp complex2LinearEquivProd.contDiff).contDiffOn
  by_cases h : Odd n
  · exact (complex2LinearEquivProd.symm.contDiff.comp_contDiffOn
      (hc0.prodMk (hc1.add (hg.comp hc0 fun v hv ↦ by simpa [h] using hv)))).congr
      fun v _ ↦ by simp [shearHol, h]
  · exact (complex2LinearEquivProd.symm.contDiff.comp_contDiffOn
      ((hc0.add (hg.comp hc1 fun v hv ↦ by simpa [h] using hv)).prodMk hc1)).congr
      fun v _ ↦ by simp [shearHol, h]

/-- `shearHol ε a n` is complex differentiable on `(shearPolarSet a n)ᶜ`. -/
theorem differentiableOn_shearHol_compl_polar (ε : ℕ → ℝ) (a : ℕ → ℂ) (n : ℕ) :
    DifferentiableOn ℂ (shearHol ε a n) (shearPolarSet a n)ᶜ :=
  (contDiffOn_shearHol_compl_polar ε a n).differentiableOn (by simp)
end AnalyticShear

/-- At any `v ∉ shearPolarSet a n`, `shearHol ε a n` is complex differentiable at `v`. -/
theorem differentiableAt_shearHol_of_notMem {ε : ℕ → ℝ} {a : ℕ → ℂ} {n : ℕ}
    {v : EuclideanSpace ℂ (Fin 2)} (hv : v ∉ shearPolarSet a n) :
    DifferentiableAt ℂ (shearHol ε a n) v :=
  (differentiableOn_shearHol_compl_polar ε a n).differentiableAt
    ((isOpen_compl_shearPolarSet a n).mem_nhds hv)

/-- Exact Euclidean norm of the shear displacement `shearHol ε a n v - v`. -/
theorem norm_shearHol_sub_self (ε : ℕ → ℝ) (a : ℕ → ℂ) (n : ℕ) (v : EuclideanSpace ℂ (Fin 2)) :
    ‖shearHol ε a n v - v‖ = |ε n| / ‖(if Odd n then v 0 else v 1) - a n‖ := by
  by_cases h : Odd n
  · have hsub : shearHol ε a n v - v = c2 0 (shearTerm (ε n) (a n) (v 0)) := by
      conv_lhs => rw [shearHol_of_odd ε a h v, ← c2_eta v, ← c2_sub]; simp
    have hsq := norm_c2_sq 0 (shearTerm (ε n) (a n) (v 0))
    rw [norm_zero, zero_pow two_ne_zero, zero_add] at hsq
    simp [hsub, (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq, norm_shearTerm, h]
  · have hsub : shearHol ε a n v - v = c2 (shearTerm (ε n) (a n) (v 1)) 0 := by
      conv_lhs => rw [shearHol_of_even ε a (Nat.not_odd_iff_even.mp h) v, ← c2_eta v, ← c2_sub]
      simp
    have hsq := norm_c2_sq (shearTerm (ε n) (a n) (v 1)) 0
    rw [norm_zero, zero_pow two_ne_zero, add_zero] at hsq
    simp [hsub, (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq, norm_shearTerm, h]

/-- When `R j + α < ‖a n‖`, `closure (openThickening (bidiskB R j) α)` misses `shearPolarSet a n`
and `‖shearHol ε a n v - v‖ ≤ |ε n| / (‖a n‖ - (R j + α))`. -/
theorem norm_shearHol_sub_self_le_of_mem_closure_openThickening_bidiskB
    (ε : ℕ → ℝ) {a : ℕ → ℂ} {R : ℕ → ℝ} {j n : ℕ} {α : ℝ}
    (ha : R j + α < ‖a n‖) {v : EuclideanSpace ℂ (Fin 2)}
    (hv : v ∈ closure (openThickening (bidiskB R j) α)) :
    v ∉ shearPolarSet a n ∧ ‖shearHol ε a n v - v‖ ≤ |ε n| / (‖a n‖ - (R j + α)) := by
  obtain ⟨_, hv0, hv1⟩ := norm_bounds_of_mem_closure_openThickening_bidiskB hv
  set w : ℂ := if Odd n then v 0 else v 1
  have hw_le : ‖w‖ ≤ R j + α := by by_cases h : Odd n <;> simp [w, h, hv0, hv1]
  have hden_ge : ‖a n‖ - (R j + α) ≤ ‖w - a n‖ := by
    have htri := norm_sub_norm_le (a n) w; rw [norm_sub_rev] at htri; linarith
  have hnot : v ∉ shearPolarSet a n := by
    rw [mem_shearPolarSet_iff]; intro heq
    have h0 : ‖w - a n‖ = 0 := by simp [w, heq]
    linarith
  exact ⟨hnot, (norm_shearHol_sub_self ε a n v).trans_le
    (div_le_div_of_nonneg_left (abs_nonneg _) (sub_pos.mpr ha) hden_ge)⟩

/-! ### 3. Iterated shears, mappings `γ_n`, and curves `A_n` -/

/-- Iterated shear extension $f_n \circ \cdots \circ f_1$. -/
noncomputable def iterShearExt (ε : ℕ → ℝ) (a : ℕ → ℂ) :
    ℕ → OnePoint (EuclideanSpace ℂ (Fin 2)) → OnePoint (EuclideanSpace ℂ (Fin 2))
  | 0 => id
  | n + 1 => shearExt ε a (n + 1) ∘ iterShearExt ε a n
/-- Definitional unfolding of `iterShearExt`. -/
theorem iterShearExt_def (ε : ℕ → ℝ) (a : ℕ → ℂ) (n : ℕ)
    (p : OnePoint (EuclideanSpace ℂ (Fin 2))) : iterShearExt ε a n p =
      match n with | 0 => p | m + 1 => shearExt ε a (m + 1) (iterShearExt ε a m p) := by
  cases n <;> rfl
@[simp, grind =] theorem iterShearExt_zero (ε : ℕ → ℝ) (a : ℕ → ℂ)
    (p : OnePoint (EuclideanSpace ℂ (Fin 2))) : iterShearExt ε a 0 p = p := rfl
@[simp, grind =] theorem iterShearExt_succ (ε : ℕ → ℝ) (a : ℕ → ℂ) (n : ℕ)
    (p : OnePoint (EuclideanSpace ℂ (Fin 2))) :
    iterShearExt ε a (n + 1) p = shearExt ε a (n + 1) (iterShearExt ε a n p) := rfl
@[simp, grind =] theorem iterShearExt_infty (ε : ℕ → ℝ) (a : ℕ → ℂ) (n : ℕ) :
    iterShearExt ε a n ∞ = ∞ := by induction n with | zero => rfl | succ _ ih => simp [ih]
/-- Prefix congruence for `iterShearExt`: depends only on `ε 1..ε n` and `a 1..a n`. -/
theorem iterShearExt_congr_prefix {ε ε' : ℕ → ℝ} {a a' : ℕ → ℂ} {n : ℕ}
    (hε : ∀ j, 1 ≤ j → j ≤ n → ε j = ε' j) (ha : ∀ j, 1 ≤ j → j ≤ n → a j = a' j)
    (p : OnePoint (EuclideanSpace ℂ (Fin 2))) :
    iterShearExt ε a n p = iterShearExt ε' a' n p := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [iterShearExt_succ, iterShearExt_succ,
      ih (fun j hj1 hj ↦ hε j hj1 (by omega)) (fun j hj1 hj ↦ ha j hj1 (by omega))]
    exact shearExt_congr_step (hε (m + 1) (by omega) le_rfl) (ha (m + 1) (by omega) le_rfl) _

/-- Curve parameterization $\gamma_n : \overline{\mathbb{C}} \to \overline{\mathbb{C}^2}$. -/
noncomputable def gammaMap (ε : ℕ → ℝ) (a : ℕ → ℂ) (n : ℕ) (z : OnePoint ℂ) :
    OnePoint (EuclideanSpace ℂ (Fin 2)) :=
  z.elim ∞ fun w : ℂ ↦ iterShearExt ε a n ((c2 w 0 : EuclideanSpace ℂ (Fin 2)) : OnePoint _)
/-- Definitional unfolding of `gammaMap`. -/
theorem gammaMap_def (ε : ℕ → ℝ) (a : ℕ → ℂ) (n : ℕ) (z : OnePoint ℂ) :
    gammaMap ε a n z = z.elim ∞ fun w : ℂ ↦
      iterShearExt ε a n ((c2 w 0 : EuclideanSpace ℂ (Fin 2)) : OnePoint _) := rfl
@[simp, grind =] theorem gammaMap_infty (ε : ℕ → ℝ) (a : ℕ → ℂ) (n : ℕ) :
    gammaMap ε a n ∞ = ∞ := rfl
@[simp, grind =] theorem gammaMap_zero_coe (ε : ℕ → ℝ) (a : ℕ → ℂ) (w : ℂ) :
    gammaMap ε a 0 (w : OnePoint ℂ) =
      ((c2 w 0 : EuclideanSpace ℂ (Fin 2)) : OnePoint (EuclideanSpace ℂ (Fin 2))) := rfl
/-- Base-step formula for `gammaMap ε a 0`. -/
theorem gammaMap_zero (ε : ℕ → ℝ) (a : ℕ → ℂ) (z : OnePoint ℂ) :
    gammaMap ε a 0 z =
      z.elim ∞ fun w : ℂ ↦ ((c2 w 0 : EuclideanSpace ℂ (Fin 2)) : OnePoint _) := rfl
/-- Step-`(n + 1)` recurrence `γ_{n+1}(z) = f_{n+1}(γ_n(z))` for all `z : OnePoint ℂ`. -/
@[grind =] theorem gammaMap_succ (ε : ℕ → ℝ) (a : ℕ → ℂ) (n : ℕ) (z : OnePoint ℂ) :
    gammaMap ε a (n + 1) z = shearExt ε a (n + 1) (gammaMap ε a n z) := by
  induction z using OnePoint.rec <;> rfl
/-- `gammaMap ε a n` depends only on the prefixes `ε 1..ε n` and `a 1..a n`. -/
theorem gammaMap_congr_prefix {ε ε' : ℕ → ℝ} {a a' : ℕ → ℂ} {n : ℕ}
    (hε : ∀ j, 1 ≤ j → j ≤ n → ε j = ε' j) (ha : ∀ j, 1 ≤ j → j ≤ n → a j = a' j)
    (z : OnePoint ℂ) : gammaMap ε a n z = gammaMap ε' a' n z := by
  induction z using OnePoint.rec with
  | infty => rfl
  | coe _ => exact iterShearExt_congr_prefix hε ha _

/-- Image curve $A_n = \gamma_n(\overline{\mathbb{C}}) \subseteq \overline{\mathbb{C}^2}$. -/
noncomputable def curveA (ε : ℕ → ℝ) (a : ℕ → ℂ) (n : ℕ) :
    Set (OnePoint (EuclideanSpace ℂ (Fin 2))) := Set.range (gammaMap ε a n)
/-- Definitional unfolding of `curveA`. -/
theorem curveA_def (ε : ℕ → ℝ) (a : ℕ → ℂ) (n : ℕ) :
    curveA ε a n = Set.range (gammaMap ε a n) := rfl
@[simp, grind =] theorem mem_curveA_iff {ε : ℕ → ℝ} {a : ℕ → ℂ} {n : ℕ}
    {p : OnePoint (EuclideanSpace ℂ (Fin 2))} :
    p ∈ curveA ε a n ↔ ∃ z : OnePoint ℂ, gammaMap ε a n z = p := Iff.rfl
/-- The point at infinity `∞` belongs to `curveA ε a n` for every `n`. -/
theorem infty_mem_curveA (ε : ℕ → ℝ) (a : ℕ → ℂ) (n : ℕ) :
    (∞ : OnePoint (EuclideanSpace ℂ (Fin 2))) ∈ curveA ε a n := ⟨∞, gammaMap_infty ε a n⟩
/-- `curveA ε a n` depends only on `ε 1..ε n` and `a 1..a n`. -/
theorem curveA_congr_prefix {ε ε' : ℕ → ℝ} {a a' : ℕ → ℂ} {n : ℕ}
    (hε : ∀ j, 1 ≤ j → j ≤ n → ε j = ε' j) (ha : ∀ j, 1 ≤ j → j ≤ n → a j = a' j) :
    curveA ε a n = curveA ε' a' n := by
  ext p; simp only [mem_curveA_iff]; exact exists_congr fun z ↦ by rw [gammaMap_congr_prefix hε ha]

/-! ### 4. Equation (2.2) (`\label{rat}`), continuity of `γ_n`, and pole sets -/

/-- Prefix congruence for `ratMapOfGeneric`: depends only on `ε 1..ε n` and `a 1..a n`. -/
theorem ratMapOfGeneric_congr_prefix {N N' : ℕ} {ε ε' : ℕ → ℝ} {a a' : ℕ → ℂ}
    (hgen : IsGenericPrefix N ε a) (hgen' : IsGenericPrefix N' ε' a')
    {n : ℕ} (hn : n ≤ N) (hn' : n ≤ N')
    (hε : ∀ j, 1 ≤ j → j ≤ n → ε j = ε' j) (ha : ∀ j, 1 ≤ j → j ≤ n → a j = a' j) :
    ratMapOfGeneric hgen hn = ratMapOfGeneric hgen' hn' := by
  have hpair := ratPolyPair_congr_prefix hε ha; ext : 1 <;> simp [hpair]
/-- At `n = 0`, `(gammaMap ε a 0) ⁻¹' {∞} = {∞}`, matching `r_0.poleFinset`. -/
theorem gammaMap_preimage_infty_zero {N : ℕ} {ε : ℕ → ℝ} {a : ℕ → ℂ}
    (hgen : IsGenericPrefix N ε a) :
    gammaMap ε a 0 ⁻¹' {(∞ : OnePoint (EuclideanSpace ℂ (Fin 2)))} =
      ((ratMapOfGeneric hgen (Nat.zero_le N)).poleFinset : Set (OnePoint ℂ)) := by
  ext z; rw [Set.mem_preimage, Set.mem_singleton_iff, Finset.mem_coe, ComplexRatMap.mem_poleFinset,
    ratMapOfGeneric_zero_eval]; induction z using OnePoint.rec <;> simp

private lemma ratPolyPair_div_of_eval_coe {N : ℕ} {ε : ℕ → ℝ} {a : ℕ → ℂ}
    (hgen : IsGenericPrefix N ε a) {k : ℕ} (hk : k ≤ N) {x w : ℂ}
    (hnot : (x : OnePoint ℂ) ∉ (ratMapOfGeneric hgen hk).poleFinset)
    (hw : (ratMapOfGeneric hgen hk).eval (x : OnePoint ℂ) = (w : OnePoint ℂ)) :
    (ratPolyPair ε a k).2.eval x ≠ 0 ∧
      (ratPolyPair ε a k).1.eval x / (ratPolyPair ε a k).2.eval x = w := by
  have hden : (ratPolyPair ε a k).2.eval x ≠ 0 := fun hd0 ↦
    hnot (((ratMapOfGeneric hgen hk).coe_mem_poleFinset x).mpr (by simpa using hd0))
  have hev := (ratMapOfGeneric hgen hk).eval_coe_of_den_ne_zero (by simpa using hden)
  simp only [ratMapOfGeneric_num, ratMapOfGeneric_den] at hev
  exact ⟨hden, OnePoint.coe_injective (hev.symm.trans hw)⟩

/-- **Equation (2.2) (`\label{rat}`):** Under `IsGenericPrefix N ε a`, for `1 ≤ n ≤ N`:
1. `gammaMap ε a n ⁻¹' {∞} = (r_{n-1}.poleFinset : Set _) ∪ (r_n.poleFinset : Set _)`;
2. for `z ∉ (r_{n-1}.poleFinset : Set _) ∪ (r_n.poleFinset : Set _)`, both `r_{n-1}.eval z` and
   `r_n.eval z` are finite `(w₁ : OnePoint ℂ)`, `(w₂ : OnePoint ℂ)`, and
   `gammaMap ε a n z = if Odd n then (c2 w₁ w₂ : OnePoint _) else (c2 w₂ w₁ : OnePoint _)`. -/
theorem gammaMap_eq_ratPair {N : ℕ} {ε : ℕ → ℝ} {a : ℕ → ℂ}
    (hgen : IsGenericPrefix N ε a) {n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ N) :
    (gammaMap ε a n ⁻¹' {(∞ : OnePoint (EuclideanSpace ℂ (Fin 2)))} =
      ((ratMapOfGeneric hgen (by omega : n - 1 ≤ N)).poleFinset : Set (OnePoint ℂ)) ∪
        ((ratMapOfGeneric hgen hn).poleFinset : Set (OnePoint ℂ))) ∧
    ∀ z : OnePoint ℂ,
      z ∉ ((ratMapOfGeneric hgen (by omega : n - 1 ≤ N)).poleFinset : Set (OnePoint ℂ)) ∪
        ((ratMapOfGeneric hgen hn).poleFinset : Set (OnePoint ℂ)) →
      ∃ w₁ w₂ : ℂ, (ratMapOfGeneric hgen (by omega : n - 1 ≤ N)).eval z = (w₁ : OnePoint ℂ) ∧
        (ratMapOfGeneric hgen hn).eval z = (w₂ : OnePoint ℂ) ∧ gammaMap ε a n z =
          if Odd n then ((c2 w₁ w₂ : EuclideanSpace ℂ (Fin 2)) : OnePoint _)
          else ((c2 w₂ w₁ : EuclideanSpace ℂ (Fin 2)) : OnePoint _) := by
  classical
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn1
  induction k with
  | zero =>
    let r0 := ratMapOfGeneric hgen (Nat.zero_le N)
    let r1 := ratMapOfGeneric hgen hn
    obtain ⟨hr1_pole, _, hr1_fin⟩ : r1.eval ((a 1 : ℂ) : OnePoint ℂ) = ∞ ∧
        r1.eval ∞ = ((0 : ℂ) : OnePoint ℂ) ∧ ∀ z : ℂ, z ≠ a 1 →
          r1.eval (z : OnePoint ℂ) = ((shearTerm (ε 1) (a 1) z : ℂ) : OnePoint ℂ) :=
      ratMapOfGeneric_one_eval hgen hn
    have hr0_ev : ∀ z : OnePoint ℂ, r0.eval z = z := ratMapOfGeneric_zero_eval hgen
    have hpre : gammaMap ε a 1 ⁻¹' {(∞ : OnePoint (EuclideanSpace ℂ (Fin 2)))} =
        (r0.poleFinset : Set (OnePoint ℂ)) ∪ (r1.poleFinset : Set (OnePoint ℂ)) := by
      ext z; rw [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Finset.mem_coe,
        Finset.mem_coe, ComplexRatMap.mem_poleFinset, ComplexRatMap.mem_poleFinset, hr0_ev]
      induction z using OnePoint.rec with
      | infty => simp
      | coe x =>
        rw [gammaMap_succ, gammaMap_zero_coe, shearExt_coe, shearMap_eq_infty_iff,
          mem_shearPolarSet_iff]; simp only [c2_zero, OnePoint.coe_ne_infty, false_or]
        by_cases hx : x = a 1
        · subst hx; exact ⟨fun _ ↦ hr1_pole, fun _ ↦ rfl⟩
        · rw [hr1_fin x hx]; simp [hx]
    refine ⟨hpre, fun z hz ↦ ?_⟩
    induction z using OnePoint.rec with
    | infty =>
      exact False.elim (hz (Or.inl (by rw [Finset.mem_coe, ComplexRatMap.mem_poleFinset, hr0_ev])))
    | coe x =>
      have hx : x ≠ a 1 := fun hEq ↦
        hz (Or.inr ((ComplexRatMap.mem_poleFinset r1 _).mpr (hEq ▸ hr1_pole)))
      have hnot_pol : c2 x 0 ∉ shearPolarSet a 1 := by simp [odd_one, hx]
      refine ⟨x, shearTerm (ε 1) (a 1) x, hr0_ev _, hr1_fin x hx, ?_⟩
      rw [gammaMap_succ, gammaMap_zero_coe, shearExt_coe, shearMap_of_notMem hnot_pol,
        shearHol_of_odd ε a odd_one]; simp [odd_one]
  | succ m ih =>
    have hm_le : m + 1 ≤ N := by omega
    obtain ⟨ih_pre, ih_val⟩ := ih (by omega) hm_le
    let rm := ratMapOfGeneric hgen (by omega : m ≤ N)
    let rm1 := ratMapOfGeneric hgen hm_le
    let rm2 := ratMapOfGeneric hgen hn
    obtain ⟨_, hpoles_m2⟩ := poleFinset_ratMapOfGeneric_add_two hgen hn
    have hdeg_m1 : 1 ≤ rm1.deg := one_le_deg_ratMapOfGeneric hgen hm_le
    have hstep : ∀ z : OnePoint ℂ,
        (gammaMap ε a (m + 2) z = ∞ ↔
          z ∈ (rm1.poleFinset : Set (OnePoint ℂ)) ∪ (rm2.poleFinset : Set (OnePoint ℂ))) ∧
        (z ∉ (rm1.poleFinset : Set (OnePoint ℂ)) ∪ (rm2.poleFinset : Set (OnePoint ℂ)) →
          ∃ w₁ w₂ : ℂ, rm1.eval z = (w₁ : OnePoint ℂ) ∧ rm2.eval z = (w₂ : OnePoint ℂ) ∧
            gammaMap ε a (m + 2) z =
              if Odd (m + 2) then ((c2 w₁ w₂ : EuclideanSpace ℂ (Fin 2)) : OnePoint _)
              else ((c2 w₂ w₁ : EuclideanSpace ℂ (Fin 2)) : OnePoint _)) := by
      intro z
      by_cases hz_old :
          z ∈ (rm.poleFinset : Set (OnePoint ℂ)) ∪ (rm1.poleFinset : Set (OnePoint ℂ))
      · have hgm1_inf : gammaMap ε a (m + 1) z = ∞ := by
          have hmem : z ∈ gammaMap ε a (m + 1) ⁻¹' {∞} := by rw [ih_pre]; exact hz_old
          exact hmem
        have hz_new := hz_old.elim
          (fun hzm ↦ Or.inr ((poleFinset_ratMapOfGeneric_ssubset_add_two hgen hn).subset hzm))
          Or.inl
        refine ⟨⟨fun _ ↦ hz_new, fun _ ↦ ?_⟩, fun hnot ↦ (hnot hz_new).elim⟩
        rw [show m + 2 = (m + 1) + 1 from rfl, gammaMap_succ, hgm1_inf, shearExt_infty]
      · obtain ⟨w₀, w₁, hw₀, hw₁, hgm1⟩ := ih_val z hz_old
        have hz_fin : z ≠ ∞ := fun hinf ↦ by
          subst hinf; apply hz_old
          rw [Set.mem_union, Finset.mem_coe, Finset.mem_coe,
            infty_mem_poleFinset_ratMapOfGeneric_iff_even,
            infty_mem_poleFinset_ratMapOfGeneric_iff_even]
          exact (Nat.even_or_odd m).imp id Odd.add_one
        obtain ⟨x, rfl⟩ := OnePoint.ne_infty_iff_exists.mp hz_fin
        obtain ⟨hx_den0, hw₀_eq⟩ := ratPolyPair_div_of_eval_coe hgen (by omega : m ≤ N)
          (fun h ↦ hz_old (Or.inl h)) hw₀
        obtain ⟨hx_den1, hw₁_eq⟩ := ratPolyPair_div_of_eval_coe hgen hm_le
          (fun h ↦ hz_old (Or.inr h)) hw₁
        let v_prev : EuclideanSpace ℂ (Fin 2) := if Odd (m + 1) then c2 w₀ w₁ else c2 w₁ w₀
        have hv_polar_iff : v_prev ∈ shearPolarSet a (m + 2) ↔ w₁ = a (m + 2) := by
          rw [mem_shearPolarSet_iff]; rcases Nat.even_or_odd (m + 1) with hev1 | hodd1
          · have hodd2 : Odd (m + 2) := hev1.add_one
            simp [v_prev, Nat.not_odd_iff_even.mpr hev1, hodd2]
          · have hev2 : ¬Odd (m + 2) := Nat.not_odd_iff_even.mpr hodd1.add_one
            simp [v_prev, hodd1, hev2]
        have hx_mem_new_iff : (x : OnePoint ℂ) ∈
            (rm1.poleFinset : Set (OnePoint ℂ)) ∪ (rm2.poleFinset : Set (OnePoint ℂ)) ↔
            w₁ = a (m + 2) := by
          have hnot0 : (x : OnePoint ℂ) ∉ rm.poleFinset := fun h ↦ hz_old (Or.inl h)
          have hnot1 : (x : OnePoint ℂ) ∉ rm1.poleFinset := fun h ↦ hz_old (Or.inr h)
          dsimp only [rm, rm1, rm2] at hnot0 hnot1 hw₁ hdeg_m1 ⊢
          rw [Set.mem_union, Finset.mem_coe, Finset.mem_coe, hpoles_m2, Finset.mem_disjUnion,
            ComplexRatMap.mem_fiberFinset_iff hdeg_m1, hw₁, OnePoint.coe_eq_coe]
          simp [hnot0, hnot1]
        have hgm1_coe : gammaMap ε a (m + 1) (x : OnePoint ℂ) = (v_prev : OnePoint _) := by
          rw [hgm1]; by_cases hodd1 : Odd (m + 1) <;> simp [v_prev, hodd1]
        by_cases hw₁_a : w₁ = a (m + 2)
        · have hgm2_inf : gammaMap ε a (m + 2) (x : OnePoint ℂ) = ∞ := by
            rw [show m + 2 = (m + 1) + 1 from rfl, gammaMap_succ, hgm1_coe, shearExt_coe,
              shearMap_of_mem (hv_polar_iff.mpr hw₁_a)]
          exact ⟨⟨fun _ ↦ hx_mem_new_iff.mpr hw₁_a, fun _ ↦ hgm2_inf⟩,
            fun hnot ↦ (hnot (hx_mem_new_iff.mpr hw₁_a)).elim⟩
        · have hgm2_val : gammaMap ε a (m + 2) (x : OnePoint ℂ) =
              (shearHol ε a (m + 2) v_prev : OnePoint _) := by
            rw [show m + 2 = (m + 1) + 1 from rfl, gammaMap_succ, hgm1_coe, shearExt_coe,
              shearMap_of_notMem (mt hv_polar_iff.mp hw₁_a)]
          have hw₂_eval : rm2.eval (x : OnePoint ℂ) =
              ((w₀ + shearTerm (ε (m + 2)) (a (m + 2)) w₁ : ℂ) : OnePoint ℂ) := by
            simpa [rm2, hw₀_eq, hw₁_eq] using
              ratMapOfGeneric_add_two_eval_of_finite hgen hn hx_den0 hx_den1 (by rwa [hw₁_eq])
          refine ⟨⟨fun hinf ↦ (OnePoint.coe_ne_infty _ (hgm2_val.symm.trans hinf)).elim,
            fun h ↦ (mt hx_mem_new_iff.mp hw₁_a h).elim⟩, fun _ ↦ ?_⟩
          refine ⟨w₁, w₀ + shearTerm (ε (m + 2)) (a (m + 2)) w₁, hw₁, hw₂_eval, ?_⟩
          rw [hgm2_val]; rcases Nat.even_or_odd (m + 1) with hev1 | hodd1
          · have hodd2 : Odd (m + 2) := hev1.add_one
            have hv_eq : v_prev = c2 w₁ w₀ := by simp [v_prev, Nat.not_odd_iff_even.mpr hev1]
            rw [hv_eq, shearHol_of_odd _ _ hodd2]; simp [hodd2]
          · have hev2 : Even (m + 2) := hodd1.add_one
            have hnot_odd2 : ¬Odd (m + 2) := Nat.not_odd_iff_even.mpr hev2
            have hv_eq : v_prev = c2 w₀ w₁ := by simp [v_prev, hodd1]
            rw [hv_eq, shearHol_of_even _ _ hev2]; simp [hnot_odd2]
    exact ⟨Set.ext fun z ↦ (hstep z).1, fun z hz ↦ (hstep z).2 hz⟩

/-- Explicit preimage-of-infinity projection of `gammaMap_eq_ratPair`. -/
theorem gammaMap_preimage_infty_eq_union {N : ℕ} {ε : ℕ → ℝ} {a : ℕ → ℂ}
    (hgen : IsGenericPrefix N ε a) {n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ N) :
    gammaMap ε a n ⁻¹' {(∞ : OnePoint (EuclideanSpace ℂ (Fin 2)))} =
      ((ratMapOfGeneric hgen (by omega : n - 1 ≤ N)).poleFinset : Set (OnePoint ℂ)) ∪
        ((ratMapOfGeneric hgen hn).poleFinset : Set (OnePoint ℂ)) :=
  (gammaMap_eq_ratPair hgen hn1 hn).1

/-- Under `IsGenericPrefix N ε a`, `gammaMap ε a n` is continuous on `OnePoint ℂ` for `n ≤ N`. -/
theorem continuous_gammaMap {N : ℕ} {ε : ℕ → ℝ} {a : ℕ → ℂ}
    (hgen : IsGenericPrefix N ε a) {n : ℕ} (hn : n ≤ N) :
    Continuous (gammaMap ε a n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have hEq : gammaMap ε a 0 = OnePoint.map (fun z : ℂ ↦ c2 z 0) := by
      ext x; induction x using OnePoint.rec <;> rfl
    rw [hEq]; refine OnePoint.continuous_map
      (complex2LinearEquivProd.symm.continuous.comp (continuous_id.prodMk continuous_const)) ?_
    rw [coclosedCompact_eq_cocompact, coclosedCompact_eq_cocompact,
      hasBasis_cocompact.tendsto_right_iff]
    intro K hK
    obtain ⟨M, hM⟩ :=
      (Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℂ (Fin 2))).mp hK.isBounded
    refine Filter.mem_of_superset ((isCompact_closedBall (0 : ℂ) M).compl_mem_cocompact)
      fun z hz hzK ↦ hz ?_
    have hzM : ‖c2 z 0‖ ≤ M := by simpa [Metric.mem_closedBall, dist_zero_right] using hM hzK
    have hnorm : ‖z‖ ≤ ‖c2 z 0‖ := by simpa using norm_coord_le (c2 z 0) 0
    simpa [Metric.mem_closedBall, dist_zero_right] using hnorm.trans hzM
  · obtain ⟨hpre, hval⟩ := gammaMap_eq_ratPair hgen hn_pos hn
    set r0 := ratMapOfGeneric hgen (by omega : n - 1 ≤ N)
    set r1 := ratMapOfGeneric hgen hn
    rw [continuous_iff_continuousAt]; intro x₀
    by_cases hx₀ : x₀ ∈ (r0.poleFinset : Set (OnePoint ℂ)) ∪ (r1.poleFinset : Set (OnePoint ℂ))
    · have hgm_x₀ : gammaMap ε a n x₀ = ∞ := by
        have hmem : x₀ ∈ gammaMap ε a n ⁻¹' {∞} := by rw [hpre]; exact hx₀
        exact hmem
      rw [ContinuousAt, hgm_x₀]; intro V hV; rw [Filter.mem_map]
      obtain ⟨U, hUV, hU_open, hinfU⟩ := mem_nhds_iff.mp hV
      obtain ⟨_, hK_comp⟩ := (OnePoint.isOpen_iff_of_mem hinfU).mp hU_open
      obtain ⟨M, hM⟩ :=
        (Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℂ (Fin 2))).mp hK_comp.isBounded
      let Wc : Set (OnePoint ℂ) := (((↑) : ℂ → OnePoint ℂ) '' Metric.closedBall (0 : ℂ) M)ᶜ
      have hWc_open : IsOpen Wc := OnePoint.isOpen_compl_image_coe.mpr
        ⟨Metric.isClosed_closedBall, isCompact_closedBall (0 : ℂ) M⟩
      have hinf_Wc : (∞ : OnePoint ℂ) ∈ Wc := OnePoint.infty_notMem_image_coe
      have hnhds_x₀ : {x : OnePoint ℂ | r0.eval x ∈ Wc ∨ r1.eval x ∈ Wc} ∈ 𝓝 x₀ := by
        rcases hx₀ with hx0 | hx1
        · filter_upwards [r0.continuous_eval.continuousAt.preimage_mem_nhds
            (hWc_open.mem_nhds (((r0.mem_poleFinset x₀).mp hx0) ▸ hinf_Wc))] with _ hx
            using Or.inl hx
        · filter_upwards [r1.continuous_eval.continuousAt.preimage_mem_nhds
            (hWc_open.mem_nhds (((r1.mem_poleFinset x₀).mp hx1) ▸ hinf_Wc))] with _ hx
            using Or.inr hx
      filter_upwards [hnhds_x₀] with x hx; apply hUV
      by_cases hxp : x ∈ (r0.poleFinset : Set (OnePoint ℂ)) ∪ (r1.poleFinset : Set (OnePoint ℂ))
      · have hgm_x : gammaMap ε a n x = ∞ := by
          have hmem : x ∈ gammaMap ε a n ⁻¹' {∞} := by rw [hpre]; exact hxp
          exact hmem
        rw [hgm_x]; exact hinfU
      · obtain ⟨w₀, w₁, hw₀, hw₁, hgm_x⟩ := hval x hxp
        set v : EuclideanSpace ℂ (Fin 2) := if Odd n then c2 w₀ w₁ else c2 w₁ w₀
        have hv_max : max ‖w₀‖ ‖w₁‖ ≤ ‖v‖ := by
          by_cases hodd : Odd n
          · simpa [v, hodd] using max_norm_coord_le (c2 w₀ w₁)
          · simpa [v, hodd, max_comm] using max_norm_coord_le (c2 w₁ w₀)
        have hv_norm : M < ‖v‖ := by
          rcases hx with hx0 | hx1
          · rw [hw₀] at hx0
            have hw₀M : M < ‖w₀‖ := by simpa [Wc, Metric.mem_closedBall, dist_zero_right] using hx0
            exact hw₀M.trans_le ((le_max_left _ _).trans hv_max)
          · rw [hw₁] at hx1
            have hw₁M : M < ‖w₁‖ := by simpa [Wc, Metric.mem_closedBall, dist_zero_right] using hx1
            exact hw₁M.trans_le ((le_max_right _ _).trans hv_max)
        have hv_notK : v ∉ (((↑) : EuclideanSpace ℂ (Fin 2) → OnePoint _) ⁻¹' U)ᶜ := fun hvK ↦ by
          have hvM : ‖v‖ ≤ M := by simpa [Metric.mem_closedBall, dist_zero_right] using hM hvK
          linarith
        rw [Set.mem_compl_iff, not_not] at hv_notK
        have hgm_v : gammaMap ε a n x = (v : OnePoint _) := by
          rw [hgm_x]; by_cases hodd : Odd n <;> simp [v, hodd]
        rw [hgm_v]; exact hv_notK
    · have hO_nhds :
          ((r0.poleFinset : Set (OnePoint ℂ)) ∪ (r1.poleFinset : Set (OnePoint ℂ)))ᶜ ∈ 𝓝 x₀ :=
        ((r0.poleFinset.finite_toSet.union r1.poleFinset.finite_toSet).isClosed).isOpen_compl
          |>.mem_nhds hx₀
      obtain ⟨w₀₀, w₁₀, hw₀₀, hw₁₀, _⟩ := hval x₀ hx₀
      have hc0 : ContinuousAt (fun x : OnePoint ℂ ↦ OnePoint.affineChart (r0.eval x)) x₀ :=
        (OnePoint.affineChart.continuousAt (by simp [hw₀₀])).comp r0.continuous_eval.continuousAt
      have hc1 : ContinuousAt (fun x : OnePoint ℂ ↦ OnePoint.affineChart (r1.eval x)) x₀ :=
        (OnePoint.affineChart.continuousAt (by simp [hw₁₀])).comp r1.continuous_eval.continuousAt
      let F_loc : OnePoint ℂ → OnePoint (EuclideanSpace ℂ (Fin 2)) := fun x ↦
        if Odd n then (complex2LinearEquivProd.symm
          (OnePoint.affineChart (r0.eval x), OnePoint.affineChart (r1.eval x)) : OnePoint _)
        else (complex2LinearEquivProd.symm
          (OnePoint.affineChart (r1.eval x), OnePoint.affineChart (r0.eval x)) : OnePoint _)
      have hF_cont : ContinuousAt F_loc x₀ := by
        by_cases hodd : Odd n <;> simp only [F_loc, hodd, ↓reduceIte]
        · exact OnePoint.continuous_coe.continuousAt.comp
            (complex2LinearEquivProd.symm.continuous.continuousAt.comp (hc0.prodMk hc1))
        · exact OnePoint.continuous_coe.continuousAt.comp
            (complex2LinearEquivProd.symm.continuous.continuousAt.comp (hc1.prodMk hc0))
      refine hF_cont.congr ?_; filter_upwards [hO_nhds] with x hx
      obtain ⟨w₀, w₁, hw₀, hw₁, hgm_x⟩ := hval x hx
      by_cases hodd : Odd n <;> simp [F_loc, hgm_x, hw₀, hw₁, hodd]

/-- Under `IsGenericPrefix N ε a` (`n ≤ N`), `curveA ε a n` is compact. -/
theorem isCompact_curveA {N : ℕ} {ε : ℕ → ℝ} {a : ℕ → ℂ}
    (hgen : IsGenericPrefix N ε a) {n : ℕ} (hn : n ≤ N) : IsCompact (curveA ε a n) :=
  isCompact_range (continuous_gammaMap hgen hn)

/-- Finite set $\gamma_n^{-1}(\infty_2) \subset \overline{\mathbb{C}}$ of poles of `gammaMap ε a n`
for `n ≤ N` under `IsGenericPrefix N ε a`. -/
noncomputable def gammaPoleFinset {N : ℕ} {ε : ℕ → ℝ} {a : ℕ → ℂ}
    (hgen : IsGenericPrefix N ε a) : ∀ {n : ℕ}, n ≤ N → Finset (OnePoint ℂ)
  | 0, hn => (ratMapOfGeneric hgen hn).poleFinset
  | _ + 1, hn => (ratMapOfGeneric hgen (Nat.le_of_succ_le hn)).poleFinset.disjUnion
      (ratMapOfGeneric hgen hn).poleFinset (disjoint_poleFinset_ratMapOfGeneric_succ hgen hn)
/-- Definitional unfolding of `gammaPoleFinset`. -/
theorem gammaPoleFinset_def {N : ℕ} {ε : ℕ → ℝ} {a : ℕ → ℂ}
    (hgen : IsGenericPrefix N ε a) {n : ℕ} (hn : n ≤ N) :
    gammaPoleFinset hgen hn = match n, hn with
      | 0, hn => (ratMapOfGeneric hgen hn).poleFinset
      | _ + 1, hn => (ratMapOfGeneric hgen (Nat.le_of_succ_le hn)).poleFinset.disjUnion
          (ratMapOfGeneric hgen hn).poleFinset
          (disjoint_poleFinset_ratMapOfGeneric_succ hgen hn) := by cases n <;> rfl
/-- For `1 ≤ n ≤ N`, `(gammaPoleFinset hgen hn : Set _) = r_{n-1}.poleFinset ∪ r_n.poleFinset`. -/
theorem coe_gammaPoleFinset_eq_union {N : ℕ} {ε : ℕ → ℝ} {a : ℕ → ℂ}
    (hgen : IsGenericPrefix N ε a) {n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ N) :
    (gammaPoleFinset hgen hn : Set (OnePoint ℂ)) =
      ((ratMapOfGeneric hgen (by omega : n - 1 ≤ N)).poleFinset : Set (OnePoint ℂ)) ∪
        ((ratMapOfGeneric hgen hn).poleFinset : Set (OnePoint ℂ)) := by
  obtain ⟨_, rfl⟩ := Nat.exists_eq_add_of_le' hn1; simp [gammaPoleFinset]
/-- `(gammaPoleFinset hgen hn : Set (OnePoint ℂ)) = gammaMap ε a n ⁻¹' {∞}`. -/
theorem coe_gammaPoleFinset {N : ℕ} {ε : ℕ → ℝ} {a : ℕ → ℂ}
    (hgen : IsGenericPrefix N ε a) {n : ℕ} (hn : n ≤ N) :
    (gammaPoleFinset hgen hn : Set (OnePoint ℂ)) =
      gammaMap ε a n ⁻¹' {(∞ : OnePoint (EuclideanSpace ℂ (Fin 2)))} := by
  rcases Nat.eq_zero_or_pos n with rfl | hn1
  · exact (gammaMap_preimage_infty_zero hgen).symm
  · rw [coe_gammaPoleFinset_eq_union hgen hn1 hn, gammaMap_preimage_infty_eq_union hgen hn1 hn]
@[simp, grind =] theorem mem_gammaPoleFinset_iff {N : ℕ} {ε : ℕ → ℝ} {a : ℕ → ℂ}
    (hgen : IsGenericPrefix N ε a) {n : ℕ} (hn : n ≤ N) {z : OnePoint ℂ} :
    z ∈ gammaPoleFinset hgen hn ↔ gammaMap ε a n z = ∞ := by
  rw [← Finset.mem_coe, coe_gammaPoleFinset, Set.mem_preimage, Set.mem_singleton_iff]
/-- Prefix congruence for `gammaPoleFinset`. -/
theorem gammaPoleFinset_congr_prefix {N N' : ℕ} {ε ε' : ℕ → ℝ} {a a' : ℕ → ℂ}
    (hgen : IsGenericPrefix N ε a) (hgen' : IsGenericPrefix N' ε' a')
    {n : ℕ} (hn : n ≤ N) (hn' : n ≤ N')
    (hε : ∀ j, 1 ≤ j → j ≤ n → ε j = ε' j) (ha : ∀ j, 1 ≤ j → j ≤ n → a j = a' j) :
    gammaPoleFinset hgen hn = gammaPoleFinset hgen' hn' := by
  ext z; rw [mem_gammaPoleFinset_iff, mem_gammaPoleFinset_iff, gammaMap_congr_prefix hε ha z]
/-- The point at infinity `∞` belongs to `gammaPoleFinset hgen hn` for every `n ≤ N`. -/
theorem infty_mem_gammaPoleFinset {N : ℕ} {ε : ℕ → ℝ} {a : ℕ → ℂ}
    (hgen : IsGenericPrefix N ε a) {n : ℕ} (hn : n ≤ N) :
    (∞ : OnePoint ℂ) ∈ gammaPoleFinset hgen hn := by rw [mem_gammaPoleFinset_iff, gammaMap_infty]
/-- **Equation (3.2) (`\label{elem}`):** `(gammaPoleFinset hgen hn).card = fibK (n + 1)`. -/
@[simp, grind =] theorem card_gammaPoleFinset {N : ℕ} {ε : ℕ → ℝ} {a : ℕ → ℂ}
    (hgen : IsGenericPrefix N ε a) {n : ℕ} (hn : n ≤ N) :
    (gammaPoleFinset hgen hn).card = fibK (n + 1) := by
  cases n with
  | zero => simp [gammaPoleFinset, card_poleFinset_ratMapOfGeneric hgen hn]
  | succ _ =>
    simp only [gammaPoleFinset, Finset.card_disjUnion, card_poleFinset_ratMapOfGeneric]
    rw [add_comm, ← fibK_add_two]
/-- Removing `∞` from `gammaPoleFinset hgen hn` leaves `fibK (n + 1) - 1` finite poles in `ℂ`. -/
theorem card_gammaPoleFinset_erase_infty {N : ℕ} {ε : ℕ → ℝ} {a : ℕ → ℂ}
    (hgen : IsGenericPrefix N ε a) {n : ℕ} (hn : n ≤ N) :
    (by classical exact ((gammaPoleFinset hgen hn).erase ∞).card) = fibK (n + 1) - 1 := by
  classical rw [Finset.card_erase_of_mem (infty_mem_gammaPoleFinset hgen hn), card_gammaPoleFinset]
/-- **Equation (3.1) (`\label{incl}`):** `gammaPoleFinset` grows strictly at each step. -/
theorem gammaPoleFinset_ssubset_succ {N : ℕ} {ε : ℕ → ℝ} {a : ℕ → ℂ}
    (hgen : IsGenericPrefix N ε a) {n : ℕ} (hn : n + 1 ≤ N) :
    gammaPoleFinset hgen (Nat.le_of_succ_le hn) ⊂ gammaPoleFinset hgen hn := by
  have hsub : gammaPoleFinset hgen (Nat.le_of_succ_le hn) ⊆ gammaPoleFinset hgen hn := fun z hz ↦ by
    rw [mem_gammaPoleFinset_iff] at hz ⊢; rw [gammaMap_succ, hz, shearExt_infty]
  refine (Finset.ssubset_iff_of_subset hsub).mpr ?_
  by_contra hno; push Not at hno
  have hcard := congrArg Finset.card (Finset.Subset.antisymm hsub hno)
  rw [card_gammaPoleFinset, card_gammaPoleFinset, fibK_add_two] at hcard
  have := fibK_pos n; omega
/-- **Equation (3.1) (`\label{incl}`):**
`gammaMap ε a n ⁻¹' {∞} ⊂ gammaMap ε a (n + 1) ⁻¹' {∞}` for `n + 1 ≤ N`. -/
theorem gammaMap_preimage_infty_ssubset_succ {N : ℕ} {ε : ℕ → ℝ} {a : ℕ → ℂ}
    (hgen : IsGenericPrefix N ε a) {n : ℕ} (hn : n + 1 ≤ N) :
    gammaMap ε a n ⁻¹' {(∞ : OnePoint (EuclideanSpace ℂ (Fin 2)))} ⊂
      gammaMap ε a (n + 1) ⁻¹' {(∞ : OnePoint (EuclideanSpace ℂ (Fin 2)))} := by
  rw [← coe_gammaPoleFinset hgen (Nat.le_of_succ_le hn), ← coe_gammaPoleFinset hgen hn]
  exact Finset.coe_ssubset.mpr (gammaPoleFinset_ssubset_succ hgen hn)

/-- The finite part $A_n \setminus \{\infty_2\}$ of the curve $A_n$ is connected. -/
theorem isConnected_curveA_sdiff_infty {N : ℕ} {ε : ℕ → ℝ} {a : ℕ → ℂ}
    (hgen : IsGenericPrefix N ε a) {n : ℕ} (hn : n ≤ N) :
    IsConnected (curveA ε a n \ {(∞ : OnePoint (EuclideanSpace ℂ (Fin 2)))}) := by
  let S_fin : Set ℂ := OnePoint.some ⁻¹' (gammaPoleFinset hgen hn : Set (OnePoint ℂ))
  have hconn_dom : IsConnected S_finᶜ :=
    TauCeti.isConnected_compl_of_finite_of_one_lt_rank (E := ℂ)
      (by simp [Complex.rank_real_complex])
      ((gammaPoleFinset hgen hn).finite_toSet.preimage OnePoint.coe_injective.injOn)
  have himg : curveA ε a n \ {(∞ : OnePoint (EuclideanSpace ℂ (Fin 2)))} =
      (fun z : ℂ ↦ gammaMap ε a n (z : OnePoint ℂ)) '' S_finᶜ := by
    ext p
    simp only [Set.mem_sdiff, mem_curveA_iff, Set.mem_singleton_iff, Set.mem_image,
      Set.mem_compl_iff, S_fin, Set.mem_preimage, Finset.mem_coe, mem_gammaPoleFinset_iff]
    constructor
    · rintro ⟨⟨x, rfl⟩, hne⟩
      have hx_ne : x ≠ ∞ := fun h ↦ by subst h; exact hne (gammaMap_infty ε a n)
      obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.mp hx_ne
      exact ⟨z, hne, rfl⟩
    · rintro ⟨z, hne, rfl⟩; exact ⟨⟨(z : OnePoint ℂ), rfl⟩, hne⟩
  rw [himg]
  exact hconn_dom.image _
    (((continuous_gammaMap hgen hn).comp OnePoint.continuous_coe).continuousOn)

/-! ### 5. Proper holomorphic smooth embedding of `γ_n` (Section 3.2, lines 345–356) -/

/-- Open regular domain $\overline{\mathbb{C}} \setminus \gamma_n^{-1}(\infty_2)$ bundled as
`TopologicalSpace.Opens (OnePoint ℂ)`. -/
noncomputable def gammaRegularOpens {N : ℕ} {ε : ℕ → ℝ} {a : ℕ → ℂ}
    (hgen : IsGenericPrefix N ε a) {n : ℕ} (hn : n ≤ N) :
    TopologicalSpace.Opens (OnePoint ℂ) where
  carrier := (gammaMap ε a n ⁻¹' {(∞ : OnePoint (EuclideanSpace ℂ (Fin 2)))})ᶜ
  is_open' := (OnePoint.isClosed_infty.preimage (continuous_gammaMap hgen hn)).isOpen_compl
/-- Definitional carrier of `gammaRegularOpens`. -/
theorem coe_gammaRegularOpens {N : ℕ} {ε : ℕ → ℝ} {a : ℕ → ℂ}
    (hgen : IsGenericPrefix N ε a) {n : ℕ} (hn : n ≤ N) :
    (gammaRegularOpens hgen hn : Set (OnePoint ℂ)) =
      (gammaMap ε a n ⁻¹' {(∞ : OnePoint (EuclideanSpace ℂ (Fin 2)))})ᶜ := rfl
@[simp, grind =] theorem mem_gammaRegularOpens_iff {N : ℕ} {ε : ℕ → ℝ} {a : ℕ → ℂ}
    (hgen : IsGenericPrefix N ε a) {n : ℕ} (hn : n ≤ N) {z : OnePoint ℂ} :
    z ∈ gammaRegularOpens hgen hn ↔ gammaMap ε a n z ≠ ∞ := Iff.rfl
/-- `∞` does not belong to `gammaRegularOpens hgen hn`. -/
theorem infty_notMem_gammaRegularOpens {N : ℕ} {ε : ℕ → ℝ} {a : ℕ → ℂ}
    (hgen : IsGenericPrefix N ε a) {n : ℕ} (hn : n ≤ N) :
    (∞ : OnePoint ℂ) ∉ (gammaRegularOpens hgen hn : Set (OnePoint ℂ)) := by
  change ¬gammaMap ε a n ∞ ≠ ∞; simp

/-- Iterated finite holomorphic map `ℂ → EuclideanSpace ℂ (Fin 2)` agreeing with `gammaMap ε a n`
on `affineDomain (gammaRegularOpens hgen hn)`. -/
noncomputable def gammaAffineHol (ε : ℕ → ℝ) (a : ℕ → ℂ) : ℕ → ℂ → EuclideanSpace ℂ (Fin 2)
  | 0, z => c2 z 0
  | n + 1, z => shearHol ε a (n + 1) (gammaAffineHol ε a n z)
/-- Definitional unfolding of `gammaAffineHol`. -/
theorem gammaAffineHol_def (ε : ℕ → ℝ) (a : ℕ → ℂ) (n : ℕ) (z : ℂ) : gammaAffineHol ε a n z =
    match n with | 0 => c2 z 0 | m + 1 => shearHol ε a (m + 1) (gammaAffineHol ε a m z) := by
  cases n <;> rfl
@[simp, grind =] theorem gammaAffineHol_zero (ε : ℕ → ℝ) (a : ℕ → ℂ) (z : ℂ) :
    gammaAffineHol ε a 0 z = c2 z 0 := rfl
@[simp, grind =] theorem gammaAffineHol_succ (ε : ℕ → ℝ) (a : ℕ → ℂ) (n : ℕ) (z : ℂ) :
    gammaAffineHol ε a (n + 1) z = shearHol ε a (n + 1) (gammaAffineHol ε a n z) := rfl
/-- `gammaAffineHol ε a n` depends only on `ε 1..ε n` and `a 1..a n`. -/
theorem gammaAffineHol_congr_prefix {ε ε' : ℕ → ℝ} {a a' : ℕ → ℂ} {n : ℕ}
    (hε : ∀ j, 1 ≤ j → j ≤ n → ε j = ε' j) (ha : ∀ j, 1 ≤ j → j ≤ n → a j = a' j) (z : ℂ) :
    gammaAffineHol ε a n z = gammaAffineHol ε' a' n z := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [gammaAffineHol_succ, gammaAffineHol_succ,
      ih (fun j hj1 hj ↦ hε j hj1 (by omega)) (fun j hj1 hj ↦ ha j hj1 (by omega))]
    exact shearHol_congr_step (hε (m + 1) (by omega) le_rfl) (ha (m + 1) (by omega) le_rfl) _

/-- On `affineDomain (gammaRegularOpens hgen hn)`, `gammaMap ε a n z = gammaAffineHol ε a n z`. -/
theorem gammaMap_coe_eq_gammaAffineHol {N : ℕ} {ε : ℕ → ℝ} {a : ℕ → ℂ}
    (hgen : IsGenericPrefix N ε a) {n : ℕ} (hn : n ≤ N)
    {z : ℂ} (hz : z ∈ affineDomain (gammaRegularOpens hgen hn)) :
    gammaMap ε a n (z : OnePoint ℂ) =
      (gammaAffineHol ε a n z : OnePoint (EuclideanSpace ℂ (Fin 2))) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    have hm : m ≤ N := Nat.le_of_succ_le hn
    have hz_succ : gammaMap ε a (m + 1) (z : OnePoint ℂ) ≠ ∞ := hz
    have hprev_eq := ih hm fun hinf ↦ hz_succ (by rw [gammaMap_succ, hinf, shearExt_infty])
    have hnot_pol : gammaAffineHol ε a m z ∉ shearPolarSet a (m + 1) := fun hpol ↦
      hz_succ (by rw [gammaMap_succ, hprev_eq, shearExt_coe, shearMap_of_mem hpol])
    rw [gammaMap_succ, hprev_eq, shearExt_coe, shearMap_of_notMem hnot_pol, gammaAffineHol_succ]

/-- Step-`(n + 1)` regular points map into `(shearPolarSet a (n + 1))ᶜ` under `gammaAffineHol`. -/
theorem gammaAffineHol_notMem_shearPolarSet {N : ℕ} {ε : ℕ → ℝ} {a : ℕ → ℂ}
    (hgen : IsGenericPrefix N ε a) {n : ℕ} (hn : n + 1 ≤ N)
    {z : ℂ} (hz : z ∈ affineDomain (gammaRegularOpens hgen hn)) :
    z ∈ affineDomain (gammaRegularOpens hgen (Nat.le_of_succ_le hn)) ∧
      gammaAffineHol ε a n z ∉ shearPolarSet a (n + 1) := by
  have hz_succ : gammaMap ε a (n + 1) (z : OnePoint ℂ) ≠ ∞ := hz
  have hz_prev : z ∈ affineDomain (gammaRegularOpens hgen (Nat.le_of_succ_le hn)) := fun hinf ↦
    hz_succ (by rw [gammaMap_succ, hinf, shearExt_infty])
  exact ⟨hz_prev, fun hpol ↦ hz_succ (by rw [gammaMap_succ,
    gammaMap_coe_eq_gammaAffineHol hgen (Nat.le_of_succ_le hn) hz_prev, shearExt_coe,
    shearMap_of_mem hpol])⟩

/-- Restricted holomorphic map $\gamma_n : \overline{\mathbb{C}} \setminus \gamma_n^{-1}(\infty_2)
\to \mathbb{C}^2$ lifted via `liftFromAffine`. -/
noncomputable def gammaHolOnRegular {N : ℕ} {ε : ℕ → ℝ} {a : ℕ → ℂ}
    (hgen : IsGenericPrefix N ε a) {n : ℕ} (hn : n ≤ N) :
    gammaRegularOpens hgen hn → EuclideanSpace ℂ (Fin 2) :=
  liftFromAffine (gammaRegularOpens hgen hn) (gammaAffineHol ε a n)
/-- Definitional unfolding of `gammaHolOnRegular`. -/
theorem gammaHolOnRegular_def {N : ℕ} {ε : ℕ → ℝ} {a : ℕ → ℂ}
    (hgen : IsGenericPrefix N ε a) {n : ℕ} (hn : n ≤ N) :
    gammaHolOnRegular hgen hn =
      liftFromAffine (gammaRegularOpens hgen hn) (gammaAffineHol ε a n) := rfl
@[simp, grind =] theorem gammaHolOnRegular_coe {N : ℕ} {ε : ℕ → ℝ} {a : ℕ → ℂ}
    (hgen : IsGenericPrefix N ε a) {n : ℕ} (hn : n ≤ N)
    {z : ℂ} (hz : (z : OnePoint ℂ) ∈ gammaRegularOpens hgen hn) :
    gammaHolOnRegular hgen hn ⟨(z : OnePoint ℂ), hz⟩ = gammaAffineHol ε a n z :=
  liftFromAffine_coe (gammaRegularOpens hgen hn) (gammaAffineHol ε a n) hz
/-- Coercing `gammaHolOnRegular hgen hn x` into `OnePoint (EuclideanSpace ℂ (Fin 2))` recovers
`gammaMap ε a n x`. -/
theorem coe_gammaHolOnRegular_eq_gammaMap {N : ℕ} {ε : ℕ → ℝ} {a : ℕ → ℂ}
    (hgen : IsGenericPrefix N ε a) {n : ℕ} (hn : n ≤ N) (x : gammaRegularOpens hgen hn) :
    (gammaHolOnRegular hgen hn x : OnePoint (EuclideanSpace ℂ (Fin 2))) =
      gammaMap ε a n (x : OnePoint ℂ) := by
  obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.mp
    (fun h ↦ infty_notMem_gammaRegularOpens hgen hn (h ▸ x.2))
  have hmem : (z : OnePoint ℂ) ∈ gammaRegularOpens hgen hn := hz ▸ x.2
  rw [show x = ⟨(z : OnePoint ℂ), hmem⟩ from Subtype.ext hz.symm, gammaHolOnRegular_coe,
    ← gammaMap_coe_eq_gammaAffineHol hgen hn hmem]

/-- `gammaAffineHol ε a n` is holomorphic on `affineDomain (gammaRegularOpens hgen hn)`. -/
theorem differentiableOn_gammaAffineHol {N : ℕ} {ε : ℕ → ℝ} {a : ℕ → ℂ}
    (hgen : IsGenericPrefix N ε a) {n : ℕ} (hn : n ≤ N) :
    DifferentiableOn ℂ (gammaAffineHol ε a n) (affineDomain (gammaRegularOpens hgen hn)) := by
  induction n with
  | zero => exact differentiableOn_c2 differentiableOn_id (differentiableOn_const 0)
  | succ m ih =>
    rw [show gammaAffineHol ε a (m + 1) = shearHol ε a (m + 1) ∘ gammaAffineHol ε a m by ext; rfl]
    exact (differentiableOn_shearHol_compl_polar ε a (m + 1)).comp
      ((ih (Nat.le_of_succ_le hn)).mono fun _ hz ↦
        (gammaAffineHol_notMem_shearPolarSet hgen hn hz).1)
      fun _ hz ↦ (gammaAffineHol_notMem_shearPolarSet hgen hn hz).2

/-- `deriv (gammaAffineHol ε a n)` never vanishes on `affineDomain (gammaRegularOpens hgen hn)`. -/
theorem deriv_gammaAffineHol_ne_zero {N : ℕ} {ε : ℕ → ℝ} {a : ℕ → ℂ}
    (hgen : IsGenericPrefix N ε a) {n : ℕ} (hn : n ≤ N) :
    ∀ z ∈ affineDomain (gammaRegularOpens hgen hn), deriv (gammaAffineHol ε a n) z ≠ 0 := by
  induction n with
  | zero =>
    intro z _
    have hd : deriv (fun w : ℂ ↦ c2 w 0) z = c2 1 0 := by
      simpa using deriv_c2 differentiableAt_id (differentiableAt_const (0 : ℂ))
    rw [show gammaAffineHol ε a 0 = fun w : ℂ ↦ c2 w 0 by ext; rfl, hd]
    exact fun h0 ↦ (one_ne_zero (α := ℂ)) (by simpa using congr($h0 0))
  | succ m ih =>
    intro z hz hzero
    obtain ⟨hz_prev, hnot_pol⟩ := gammaAffineHol_notMem_shearPolarSet hgen hn hz
    have hdiff_succ : DifferentiableAt ℂ (gammaAffineHol ε a (m + 1)) z :=
      (differentiableOn_gammaAffineHol hgen hn).differentiableAt
        ((isOpen_affineDomain (gammaRegularOpens hgen hn)).mem_nhds hz)
    have hnot_pol_img : gammaAffineHol ε a (m + 1) z ∉ shearPolarSet a (m + 1) := by
      rw [gammaAffineHol_succ]
      exact (shearHol_mem_shearPolarSet_iff ε a (m + 1) _).not.mpr hnot_pol
    have hchain := (differentiableAt_shearHol_of_notMem (ε := fun k ↦ -ε k) hnot_pol_img)
      |>.hasFDerivAt.comp_hasDerivAt z hdiff_succ.hasDerivAt
    have hfun_eq : (shearHol (fun k ↦ -ε k) a (m + 1) ∘ gammaAffineHol ε a (m + 1)) =
        gammaAffineHol ε a m := by ext w; simp [gammaAffineHol_succ]
    rw [hfun_eq, hzero, map_zero] at hchain
    exact ih (Nat.le_of_succ_le hn) z hz_prev hchain.deriv

/-- `gammaAffineHol ε a n` is injective on `affineDomain (gammaRegularOpens hgen hn)`. -/
theorem injOn_gammaAffineHol {N : ℕ} {ε : ℕ → ℝ} {a : ℕ → ℂ}
    (hgen : IsGenericPrefix N ε a) {n : ℕ} (hn : n ≤ N) :
    Set.InjOn (gammaAffineHol ε a n) (affineDomain (gammaRegularOpens hgen hn)) := by
  induction n with
  | zero => intro _ _ _ _ heq; exact (c2_inj.mp heq).1
  | succ m ih =>
    intro z₁ hz₁ z₂ hz₂ heq; rw [gammaAffineHol_succ, gammaAffineHol_succ] at heq
    exact ih (Nat.le_of_succ_le hn)
      (gammaAffineHol_notMem_shearPolarSet hgen hn hz₁).1
      (gammaAffineHol_notMem_shearPolarSet hgen hn hz₂).1
      ((shearHol_bijective ε a (m + 1)).injective heq)
/-- `gammaMap ε a n` is injective on `(gammaRegularOpens hgen hn : Set (OnePoint ℂ))`. -/
theorem injOn_gammaMap_regular {N : ℕ} {ε : ℕ → ℝ} {a : ℕ → ℂ}
    (hgen : IsGenericPrefix N ε a) {n : ℕ} (hn : n ≤ N) :
    Set.InjOn (gammaMap ε a n) (gammaRegularOpens hgen hn : Set (OnePoint ℂ)) := by
  intro x₁ hx₁ x₂ hx₂ heq
  obtain ⟨z₁, rfl⟩ := OnePoint.ne_infty_iff_exists.mp
    (fun h ↦ infty_notMem_gammaRegularOpens hgen hn (h ▸ hx₁))
  obtain ⟨z₂, rfl⟩ := OnePoint.ne_infty_iff_exists.mp
    (fun h ↦ infty_notMem_gammaRegularOpens hgen hn (h ▸ hx₂))
  rw [gammaMap_coe_eq_gammaAffineHol hgen hn hx₁,
    gammaMap_coe_eq_gammaAffineHol hgen hn hx₂, OnePoint.coe_eq_coe] at heq
  exact congrArg OnePoint.some (injOn_gammaAffineHol hgen hn hx₁ hx₂ heq)

/-- `gammaHolOnRegular hgen hn` is a proper map into `EuclideanSpace ℂ (Fin 2)`. -/
theorem isProperMap_gammaHolOnRegular {N : ℕ} {ε : ℕ → ℝ} {a : ℕ → ℂ}
    (hgen : IsGenericPrefix N ε a) {n : ℕ} (hn : n ≤ N) :
    IsProperMap (gammaHolOnRegular hgen hn) := by
  have hcont : Continuous (gammaHolOnRegular hgen hn) :=
    (mdifferentiable_liftFromAffine (gammaRegularOpens hgen hn)
      (infty_notMem_gammaRegularOpens hgen hn) (differentiableOn_gammaAffineHol hgen hn)).continuous
  rw [isProperMap_iff_isCompact_preimage]; refine ⟨hcont, fun L hL ↦ ?_⟩
  let L' : Set (OnePoint (EuclideanSpace ℂ (Fin 2))) :=
    ((↑) : EuclideanSpace ℂ (Fin 2) → OnePoint _) '' L
  have hP_compact : IsCompact (gammaMap ε a n ⁻¹' L') :=
    ((hL.image OnePoint.continuous_coe).isClosed.preimage (continuous_gammaMap hgen hn)).isCompact
  rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
  have himg_eq : (Subtype.val : gammaRegularOpens hgen hn → OnePoint ℂ) ''
      (gammaHolOnRegular hgen hn ⁻¹' L) = gammaMap ε a n ⁻¹' L' := by
    ext z; constructor
    · rintro ⟨x, hxL, rfl⟩; change gammaMap ε a n (x : OnePoint ℂ) ∈ L'
      rw [← coe_gammaHolOnRegular_eq_gammaMap hgen hn x]
      exact ⟨gammaHolOnRegular hgen hn x, hxL, rfl⟩
    · rintro ⟨v, hvL, hzv⟩
      have hz_reg : z ∈ gammaRegularOpens hgen hn := by
        rw [mem_gammaRegularOpens_iff, ← hzv]; exact OnePoint.coe_ne_infty v
      refine ⟨⟨z, hz_reg⟩, ?_, rfl⟩
      have hcoe := coe_gammaHolOnRegular_eq_gammaMap hgen hn ⟨z, hz_reg⟩
      change (gammaHolOnRegular hgen hn ⟨z, hz_reg⟩ : OnePoint _) = gammaMap ε a n z at hcoe
      rw [← hzv, OnePoint.coe_eq_coe] at hcoe; rwa [Set.mem_preimage, hcoe]
  rwa [himg_eq]

/-- `gammaHolOnRegular hgen hn` is holomorphic on `gammaRegularOpens hgen hn`. -/
theorem mdifferentiable_gammaHolOnRegular {N : ℕ} {ε : ℕ → ℝ} {a : ℕ → ℂ}
    (hgen : IsGenericPrefix N ε a) {n : ℕ} (hn : n ≤ N) :
    MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, EuclideanSpace ℂ (Fin 2)) (gammaHolOnRegular hgen hn) :=
  mdifferentiable_liftFromAffine (gammaRegularOpens hgen hn)
    (infty_notMem_gammaRegularOpens hgen hn) (differentiableOn_gammaAffineHol hgen hn)

section SmoothEmbeddingGamma
open scoped ContDiff
/-- **Section 3.2 Holomorphic Embedding of `γ_n` (`main.tex` lines 345–356):** for every `n ≤ N`
under `IsGenericPrefix N ε a`, `gammaHolOnRegular hgen hn` is a proper complex-analytic smooth
embedding of $\overline{\mathbb{C}} \setminus \gamma_n^{-1}(\infty_2)$ into $\mathbb{C}^2$. -/
theorem isSmoothEmbedding_gammaHolOnRegular {N : ℕ} {ε : ℕ → ℝ} {a : ℕ → ℂ}
    (hgen : IsGenericPrefix N ε a) {n : ℕ} (hn : n ≤ N) :
    Manifold.IsSmoothEmbedding 𝓘(ℂ, ℂ) 𝓘(ℂ, EuclideanSpace ℂ (Fin 2)) ω
      (gammaHolOnRegular hgen hn) :=
  isSmoothEmbedding_liftFromAffine_of_isProperMap (gammaRegularOpens hgen hn)
    (infty_notMem_gammaRegularOpens hgen hn) (differentiableOn_gammaAffineHol hgen hn)
    (deriv_gammaAffineHol_ne_zero hgen hn) (injOn_gammaAffineHol hgen hn)
    (isProperMap_gammaHolOnRegular hgen hn)
end SmoothEmbeddingGamma

end Papers.arxiv_2211_05046
