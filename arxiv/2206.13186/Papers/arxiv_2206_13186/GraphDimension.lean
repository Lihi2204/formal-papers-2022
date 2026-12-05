module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vishal Agrawal, Megha Pandey, Tanmoy Som,
   "Box Dimension and Fractional Integrals of Multivariate Fractal Interpolation Functions",
   arXiv:2206.13186, https://arxiv.org/abs/2206.13186. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_13186.Defs
public import Mathlib.Topology.MetricSpace.Holder
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Int.Interval
import Mathlib.Data.Set.Card
import Mathlib.Topology.Order.IntermediateValue

/-!
# Hausdorff and Box Dimension Bounds for Graphs of Multivariate Functions

This module establishes the dimension bounds for graphs of real-valued functions on the unit
hypercube `I^q = [0, 1]^q` used in Section 4 of Agrawal, Pandey, and Som (2022), *Box Dimension
and Fractional Integrals of Multivariate Fractal Interpolation Functions* (`arXiv:2206.13186`).

## Main results
* `dimH_unitCubeSet` and `lemma_4_1_dimH_graph_ge`: Hausdorff dimension of `I^q` equals `q`,
  and `q ≤ dimH (graph f)` for every `f : UnitCube q → ℝ`.
* `graph_dim_chain_lower`: the lower dimension chain `q ≤ dimH ≤ lowerBoxDim ≤ upperBoxDim`.
* `gridCell`, `cuboidCount`, and `lemma_4_3_cuboidCount`: anisotropic cuboid counting bounds in
  terms of cell oscillations (multivariate analogue of Falconer Proposition 11.1).
* `upperBoxDim_graph_le_of_general_osc_sum` and `upperBoxDim_graph_le_of_uniform_osc_sum`:
  general and uniform-grid upper box dimension bounds from oscillation sums.
* `upperBoxDim_graph_le_of_holder` and `upperBoxDim_graph_le_of_holder_one`: multivariate and
  univariate Hölder upper box dimension bounds (Falconer Corollary 11.2).
-/

namespace Papers.arxiv_2206_13186

open scoped NNReal ENNReal
open Set Metric

public section

/-! ### Hausdorff Dimension Lower Bound -/

/-- The Hausdorff dimension of the unit hypercube `I^q ⊆ ℝ^q` equals `q`. -/
theorem dimH_unitCubeSet (q : ℕ) : dimH (unitCubeSet q) = (q : ℝ≥0∞) := by
  let c : EuclideanSpace ℝ (Fin q) := WithLp.toLp 2 (fun _ => (1 / 2 : ℝ))
  have hsub : Metric.ball c (1 / 4 : ℝ) ⊆ unitCubeSet q := by
    intro x hx
    rw [mem_unitCubeSet_iff]
    intro k
    rw [Metric.mem_ball] at hx
    have hcoord : |x k - c k| ≤ dist x c := by
      rw [EuclideanSpace.dist_eq, ← Real.sqrt_sq_eq_abs]
      refine Real.sqrt_le_sqrt ?_
      refine Finset.single_le_sum (f := fun j : Fin q => dist (x j) (c j) ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ k) |> le_trans ?_
      rw [Real.dist_eq, sq_abs]
    have hlt : |x k - 1 / 2| < 1 / 4 := lt_of_le_of_lt hcoord hx
    rw [abs_lt] at hlt
    exact ⟨by linarith, by linarith⟩
  have hc : c ∈ interior (unitCubeSet q) :=
    mem_interior.mpr ⟨Metric.ball c (1 / 4), hsub, Metric.isOpen_ball,
      Metric.mem_ball_self (by norm_num)⟩
  rw [Real.dimH_of_nonempty_interior ⟨c, hc⟩, finrank_euclideanSpace_fin]

/-- The Hausdorff dimension of the graph of any function `f : I^q → ℝ` is at least `q`. -/
theorem lemma_4_1_dimH_graph_ge {q : ℕ} {f : UnitCube q → ℝ} :
    (q : ℝ≥0∞) ≤ dimH (graph f) := by
  have hlip : LipschitzWith 1 (Prod.fst : EuclideanSpace ℝ (Fin q) × ℝ → _) := by
    intro p₁ p₂
    simp [Prod.edist_eq]
  have himg : Prod.fst '' graph f = unitCubeSet q := by
    ext y
    simp only [mem_image, mem_graph_iff, mem_unitCubeSet_iff]
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact x.2
    · intro hy
      exact ⟨(y, f ⟨y, hy⟩), ⟨⟨y, hy⟩, rfl⟩, rfl⟩
  calc (q : ℝ≥0∞) = dimH (unitCubeSet q) := (dimH_unitCubeSet q).symm
    _ = dimH (Prod.fst '' graph f) := by rw [himg]
    _ ≤ dimH (graph f) := hlip.dimH_image_le (graph f)

/-- Full lower chain of fractal dimensions for the graph of any function on `I^q`. -/
theorem graph_dim_chain_lower {q : ℕ} (f : UnitCube q → ℝ) :
    (q : ℝ≥0∞) ≤ dimH (graph f) ∧
    dimH (graph f) ≤ Metric.lowerBoxDim (graph f) ∧
    Metric.lowerBoxDim (graph f) ≤ Metric.upperBoxDim (graph f) :=
  ⟨lemma_4_1_dimH_graph_ge, Metric.dimH_le_lowerBoxDim (graph f),
    Metric.lowerBoxDim_le_upperBoxDim (graph f)⟩

/-! ### Anisotropic Grid Cells and Cuboid Counting -/

/-- The anisotropic grid cell `∏_k [i_k / M_k^m, (i_k + 1) / M_k^m] ⊆ I^q` at level `m`. -/
def gridCell {q : ℕ} (M : Fin q → ℕ) (m : ℕ) (i : ∀ k : Fin q, Fin ((M k) ^ m)) :
    Set (UnitCube q) :=
  {x | ∀ k : Fin q,
    x.1 k ∈ Icc (((i k).val : ℝ) / ((M k : ℝ) ^ m)) ((((i k).val : ℝ) + 1) / ((M k : ℝ) ^ m))}

lemma gridCell_def {q : ℕ} (M : Fin q → ℕ) (m : ℕ) (i : ∀ k : Fin q, Fin ((M k) ^ m)) :
    gridCell M m i = {x | ∀ k : Fin q,
      x.1 k ∈ Icc (((i k).val : ℝ) / ((M k : ℝ) ^ m))
        ((((i k).val : ℝ) + 1) / ((M k : ℝ) ^ m))} := by
  rfl

@[simp] lemma mem_gridCell_iff {q : ℕ} {M : Fin q → ℕ} {m : ℕ}
    {i : ∀ k : Fin q, Fin ((M k) ^ m)} {x : UnitCube q} :
    x ∈ gridCell M m i ↔ ∀ k : Fin q,
      x.1 k ∈ Icc (((i k).val : ℝ) / ((M k : ℝ) ^ m))
        ((((i k).val : ℝ) + 1) / ((M k : ℝ) ^ m)) := by
  rfl

private lemma exists_fin_subinterval {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ j : Fin N, t ∈ Icc ((j.val : ℝ) / (N : ℝ)) (((j.val : ℝ) + 1) / (N : ℝ)) := by
  have hpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hN)
  let n : ℕ := min ⌊t * (N : ℝ)⌋₊ (N - 1)
  have hn_lt : n < N := lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hN Nat.one_pos)
  refine ⟨⟨n, hn_lt⟩, ?_, ?_⟩
  · rw [div_le_iff₀ hpos]
    exact le_trans (by exact_mod_cast min_le_left _ _)
      (Nat.floor_le (mul_nonneg ht.1 (le_of_lt hpos)))
  · rw [le_div_iff₀ hpos]
    dsimp only
    by_cases hcmp : ⌊t * (N : ℝ)⌋₊ ≤ N - 1
    · rw [show n = ⌊t * (N : ℝ)⌋₊ from min_eq_left hcmp]
      exact le_of_lt (Nat.lt_floor_add_one _)
    · rw [show n = N - 1 from min_eq_right (le_of_not_ge hcmp)]
      have hcast : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast Nat.sub_add_cancel hN
      rw [hcast]
      nlinarith [ht.2, hpos]

/-- Every anisotropic grid cell is compact. -/
lemma isCompact_gridCell {q : ℕ} (M : Fin q → ℕ) (m : ℕ)
    (i : ∀ k : Fin q, Fin ((M k) ^ m)) :
    IsCompact (gridCell M m i) := by
  have hclosed : IsClosed (gridCell M m i) := by
    rw [show gridCell M m i =
        ⋂ k : Fin q, (fun x : UnitCube q => x.1 k) ⁻¹'
          Icc (((i k).val : ℝ) / ((M k : ℝ) ^ m))
            ((((i k).val : ℝ) + 1) / ((M k : ℝ) ^ m)) by
      ext x; simp [mem_gridCell_iff]]
    refine isClosed_iInter fun k => isClosed_Icc.preimage ?_
    exact (PiLp.continuous_apply 2 (fun _ : Fin q => ℝ) k).comp continuous_subtype_val
  exact hclosed.isCompact

/-- Every anisotropic grid cell is nonempty when `M k ≥ 1` for all `k`. -/
lemma gridCell_nonempty {q : ℕ} {M : Fin q → ℕ} (hM : ∀ k, 1 ≤ M k) (m : ℕ)
    (i : ∀ k : Fin q, Fin ((M k) ^ m)) :
    (gridCell M m i).Nonempty := by
  have hpos : ∀ k, (0 : ℝ) < (M k : ℝ) ^ m := fun k =>
    pow_pos (Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (hM k))) m
  have hx : ∀ k : Fin q, ((i k).val : ℝ) / ((M k : ℝ) ^ m) ∈ Icc (0 : ℝ) 1 := fun k =>
    ⟨div_nonneg (Nat.cast_nonneg _) (le_of_lt (hpos k)),
      (div_le_one (hpos k)).mpr (by exact_mod_cast le_of_lt (i k).isLt)⟩
  refine ⟨UnitCube.ofFn (fun k => ((i k).val : ℝ) / ((M k : ℝ) ^ m)) hx, ?_⟩
  rw [mem_gridCell_iff]
  intro k
  simp only [UnitCube.ofFn_apply, mem_Icc, le_refl, true_and]
  exact div_le_div_of_nonneg_right (by linarith) (le_of_lt (hpos k))

/-- Every anisotropic grid cell is connected when `M k ≥ 1` for all `k`. -/
lemma isConnected_gridCell {q : ℕ} {M : Fin q → ℕ} (hM : ∀ k, 1 ≤ M k) (m : ℕ)
    (i : ∀ k : Fin q, Fin ((M k) ^ m)) :
    IsConnected (gridCell M m i) := by
  let a : Fin q → ℝ := fun k => ((i k).val : ℝ) / ((M k : ℝ) ^ m)
  let b : Fin q → ℝ := fun k => (((i k).val : ℝ) + 1) / ((M k : ℝ) ^ m)
  let box : Set (Fin q → ℝ) := Set.univ.pi (fun k => Icc (a k) (b k))
  let clamp : (Fin q → ℝ) → UnitCube q := fun v =>
    ⟨WithLp.toLp 2 (fun k => max 0 (min 1 (v k))),
      fun k => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩
  have hcont : Continuous clamp :=
    Continuous.subtype_mk
      ((WithLp.linearEquiv 2 ℝ (Fin q → ℝ)).symm.continuous_of_finiteDimensional.comp
        (continuous_pi fun k => continuous_const.max (continuous_const.min (continuous_apply k)))) _
  have hab : ∀ k, a k ≤ b k ∧ 0 ≤ a k ∧ b k ≤ 1 := by
    intro k
    have hpos : (0 : ℝ) < (M k : ℝ) ^ m :=
      pow_pos (Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (hM k))) m
    have hle : ((i k).val : ℝ) + 1 ≤ (M k : ℝ) ^ m := by
      exact_mod_cast Nat.succ_le_of_lt (i k).isLt
    exact ⟨div_le_div_of_nonneg_right (by linarith) (le_of_lt hpos),
      div_nonneg (Nat.cast_nonneg _) (le_of_lt hpos), (div_le_one hpos).mpr hle⟩
  have himg : clamp '' box = gridCell M m i := by
    ext x
    simp only [mem_image, mem_gridCell_iff]
    constructor
    · rintro ⟨v, hv, rfl⟩ k
      have hvk := hv k (mem_univ k)
      have h01 : v k ∈ Icc (0 : ℝ) 1 :=
        ⟨le_trans (hab k).2.1 hvk.1, le_trans hvk.2 (hab k).2.2⟩
      change max 0 (min 1 (v k)) ∈ _
      rw [min_eq_right h01.2, max_eq_right h01.1]
      exact hvk
    · intro hx
      refine ⟨fun k => x.1 k, fun k _ => hx k, ?_⟩
      ext k
      have h01 := x.2 k
      change max 0 (min 1 (x.1 k)) = x.1 k
      rw [min_eq_right h01.2, max_eq_right h01.1]
  have hbox_conn : IsConnected box :=
    ⟨⟨a, fun k _ => ⟨le_rfl, (hab k).1⟩⟩,
      (convex_pi fun k _ => convex_Icc (a k) (b k)).isPreconnected⟩
  rw [← himg]
  exact hbox_conn.image clamp hcont.continuousOn

/-- Every point of `I^q` belongs to at least one level-`m` grid cell. -/
lemma exists_mem_gridCell {q : ℕ} {M : Fin q → ℕ} (hM : ∀ k, 1 ≤ M k) (m : ℕ)
    (x : UnitCube q) :
    ∃ i : ∀ k : Fin q, Fin ((M k) ^ m), x ∈ gridCell M m i := by
  have hex : ∀ k : Fin q, ∃ j : Fin ((M k) ^ m),
      x.1 k ∈ Icc ((j.val : ℝ) / ((M k : ℝ) ^ m)) (((j.val : ℝ) + 1) / ((M k : ℝ) ^ m)) := by
    intro k
    simpa only [Nat.cast_pow] using
      exists_fin_subinterval (Nat.one_le_pow m (M k) (hM k)) (x.2 k)
  choose i hi using hex
  exact ⟨i, hi⟩

/-- The set of anisotropic `(M, M_v, m)`-cuboids intersecting the graph of `f`. -/
def cuboidCells {q : ℕ} (f : UnitCube q → ℝ) (M : Fin q → ℕ) (m M_v : ℕ) :
    Set ((∀ k : Fin q, Fin ((M k) ^ m)) × ℤ) :=
  {p | ∃ x ∈ gridCell M m p.1,
    f x ∈ Ico ((p.2 : ℝ) / ((M_v : ℝ) ^ m)) (((p.2 : ℝ) + 1) / ((M_v : ℝ) ^ m))}

lemma cuboidCells_def {q : ℕ} (f : UnitCube q → ℝ) (M : Fin q → ℕ) (m M_v : ℕ) :
    cuboidCells f M m M_v =
      {p : (∀ k : Fin q, Fin ((M k) ^ m)) × ℤ |
        ∃ x ∈ gridCell M m p.1,
          f x ∈ Ico ((p.2 : ℝ) / ((M_v : ℝ) ^ m)) (((p.2 : ℝ) + 1) / ((M_v : ℝ) ^ m))} := by
  rfl

@[simp] lemma mem_cuboidCells_iff {q : ℕ} {f : UnitCube q → ℝ} {M : Fin q → ℕ}
    {m M_v : ℕ} {p : (∀ k : Fin q, Fin ((M k) ^ m)) × ℤ} :
    p ∈ cuboidCells f M m M_v ↔
      ∃ x ∈ gridCell M m p.1,
        f x ∈ Ico ((p.2 : ℝ) / ((M_v : ℝ) ^ m)) (((p.2 : ℝ) + 1) / ((M_v : ℝ) ^ m)) := by
  rfl

/-- Number of anisotropic `δ`-cuboids (with `δ = 1 / M_v^m`) intersecting the graph of `f`. -/
noncomputable def cuboidCount {q : ℕ} (f : UnitCube q → ℝ) (M : Fin q → ℕ) (m M_v : ℕ) : ℕ :=
  (cuboidCells f M m M_v).ncard

lemma cuboidCount_def {q : ℕ} (f : UnitCube q → ℝ) (M : Fin q → ℕ) (m M_v : ℕ) :
    cuboidCount f M m M_v =
      Set.ncard {p : (∀ k : Fin q, Fin ((M k) ^ m)) × ℤ |
        ∃ x ∈ gridCell M m p.1,
          f x ∈ Ico ((p.2 : ℝ) / ((M_v : ℝ) ^ m)) (((p.2 : ℝ) + 1) / ((M_v : ℝ) ^ m))} := by
  rfl

private lemma image_gridCell_eq_Icc {q : ℕ} {f : UnitCube q → ℝ} (hf : Continuous f)
    {M : Fin q → ℕ} (hM : ∀ k, 1 ≤ M k) (m : ℕ) (i : ∀ k : Fin q, Fin ((M k) ^ m)) :
    ∃ a b : ℝ, a ≤ b ∧ f '' gridCell M m i = Icc a b ∧
      oscillation f (gridCell M m i) = b - a := by
  have hcomp := isCompact_gridCell M m i
  have hne := gridCell_nonempty hM m i
  have hconn := isConnected_gridCell hM m i
  obtain ⟨xmin, hxmin_mem, hxmin⟩ := hcomp.exists_isMinOn hne hf.continuousOn
  obtain ⟨xmax, hxmax_mem, hxmax⟩ := hcomp.exists_isMaxOn hne hf.continuousOn
  refine ⟨f xmin, f xmax, hxmin hxmax_mem, ?_, ?_⟩
  · apply Subset.antisymm
    · rintro y ⟨x, hx, rfl⟩
      exact ⟨hxmin hx, hxmax hx⟩
    · exact (hconn.isPreconnected.image f hf.continuousOn).Icc_subset
        ⟨xmin, hxmin_mem, rfl⟩ ⟨xmax, hxmax_mem, rfl⟩
  · apply le_antisymm
    · refine oscillation_le (sub_nonneg.mpr (hxmin hxmax_mem)) fun x hx y hy => ?_
      have hx_lo : f xmin ≤ f x := hxmin hx
      have hx_hi : f x ≤ f xmax := hxmax hx
      have hy_lo : f xmin ≤ f y := hxmin hy
      have hy_hi : f y ≤ f xmax := hxmax hy
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    · rw [← abs_of_nonneg (sub_nonneg.mpr (hxmin hxmax_mem))]
      exact abs_sub_le_oscillation (bddAbove_oscillation_set_of_continuous hf _) hxmax_mem hxmin_mem

private lemma mem_Icc_floor_iff {a b δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ) (z : ℤ) :
    (∃ y ∈ Icc a b, y ∈ Ico ((z : ℝ) * δ) (((z : ℝ) + 1) * δ)) ↔
      z ∈ Finset.Icc ⌊a / δ⌋ ⌊b / δ⌋ := by
  have hiff : ∀ y : ℝ, y ∈ Ico ((z : ℝ) * δ) (((z : ℝ) + 1) * δ) ↔ ⌊y / δ⌋ = z := fun y => by
    rw [mem_Ico, Int.floor_eq_iff, le_div_iff₀ hδ, div_lt_iff₀ hδ]
  simp only [hiff, Finset.mem_Icc]
  constructor
  · rintro ⟨y, ⟨hay, hyb⟩, rfl⟩
    exact ⟨Int.floor_mono (div_le_div_of_nonneg_right hay (le_of_lt hδ)),
      Int.floor_mono (div_le_div_of_nonneg_right hyb (le_of_lt hδ))⟩
  · rintro ⟨hlo, hhi⟩
    by_cases heq : z = ⌊a / δ⌋
    · exact ⟨a, ⟨le_rfl, hab⟩, heq.symm⟩
    · have hlt : ⌊a / δ⌋ < z := lt_of_le_of_ne hlo (Ne.symm heq)
      have hsucc : (⌊a / δ⌋ : ℝ) + 1 ≤ (z : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hlt
      have ha_lt : a < (z : ℝ) * δ :=
        (div_lt_iff₀ hδ).mp (lt_of_lt_of_le (Int.lt_floor_add_one (a / δ)) hsucc)
      have hzb : (z : ℝ) * δ ≤ b :=
        (le_div_iff₀ hδ).mp (le_trans (by exact_mod_cast hhi) (Int.floor_le (b / δ)))
      refine ⟨(z : ℝ) * δ, ⟨le_of_lt ha_lt, hzb⟩, ?_⟩
      rw [mul_div_cancel_right₀ _ (ne_of_gt hδ), Int.floor_intCast]

private lemma card_Icc_floor_bounds {a b δ : ℝ} (hab : a ≤ b) (hδ : 0 < δ) :
    max 1 ⌈(b - a) / δ⌉₊ ≤ (Finset.Icc ⌊a / δ⌋ ⌊b / δ⌋).card ∧
      (Finset.Icc ⌊a / δ⌋ ⌊b / δ⌋).card ≤ 1 + ⌈(b - a) / δ⌉₊ := by
  have hfl_le : ⌊a / δ⌋ ≤ ⌊b / δ⌋ := Int.floor_mono (div_le_div_of_nonneg_right hab (le_of_lt hδ))
  have hcard_int : ((Finset.Icc ⌊a / δ⌋ ⌊b / δ⌋).card : ℤ) = ⌊b / δ⌋ + 1 - ⌊a / δ⌋ :=
    Int.card_Icc_of_le ⌊a / δ⌋ ⌊b / δ⌋ (by omega)
  have hcard_real : ((Finset.Icc ⌊a / δ⌋ ⌊b / δ⌋).card : ℝ) =
      (⌊b / δ⌋ : ℝ) + 1 - (⌊a / δ⌋ : ℝ) := by exact_mod_cast hcard_int
  constructor
  · apply max_le
    · have : (1 : ℤ) ≤ ((Finset.Icc ⌊a / δ⌋ ⌊b / δ⌋).card : ℤ) := by omega
      exact_mod_cast this
    · apply Nat.ceil_le.mpr
      rw [hcard_real, sub_div]
      linarith [Int.lt_floor_add_one (b / δ), Int.floor_le (a / δ)]
  · have hlt_real : (⌊b / δ⌋ : ℝ) - (⌊a / δ⌋ : ℝ) < (⌈(b - a) / δ⌉₊ : ℝ) + 1 := by
      have hceil : (b - a) / δ ≤ (⌈(b - a) / δ⌉₊ : ℝ) := Nat.le_ceil _
      have hsub : (b - a) / δ = b / δ - a / δ := sub_div b a δ
      linarith [Int.floor_le (b / δ), Int.lt_floor_add_one (a / δ)]
    have hlt_int : ⌊b / δ⌋ - ⌊a / δ⌋ < (⌈(b - a) / δ⌉₊ : ℤ) + 1 := by exact_mod_cast hlt_real
    have hle_int : ((Finset.Icc ⌊a / δ⌋ ⌊b / δ⌋).card : ℤ) ≤ 1 + (⌈(b - a) / δ⌉₊ : ℤ) := by
      omega
    exact_mod_cast hle_int

/-- For continuous `f` and `M_v ≥ 1`, only finitely many anisotropic cuboids intersect `graph f`. -/
lemma finite_cuboidCells {q : ℕ} {f : UnitCube q → ℝ} (hf : Continuous f)
    {M : Fin q → ℕ} {m M_v : ℕ} (hMv : 1 ≤ M_v) :
    (cuboidCells f M m M_v).Finite := by
  obtain ⟨B, hB⟩ := (isCompact_univ.image hf.norm).bddAbove
  have hpos : (0 : ℝ) < (M_v : ℝ) ^ m :=
    pow_pos (Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hMv)) m
  let K : ℤ := ⌈B * (M_v : ℝ) ^ m⌉ + 1
  refine ((Finset.univ ×ˢ Finset.Icc (-K) K : Finset _).finite_toSet).subset ?_
  rintro ⟨i, z⟩ hp
  rw [mem_cuboidCells_iff] at hp
  obtain ⟨x, _, hfx_lo, hfx_hi⟩ := hp
  have hfxB : |f x| ≤ B := hB ⟨x, mem_univ _, rfl⟩
  have hlo_mul : (z : ℝ) ≤ f x * (M_v : ℝ) ^ m := (div_le_iff₀ hpos).mp hfx_lo
  have hhi_mul : f x * (M_v : ℝ) ^ m < (z : ℝ) + 1 := (lt_div_iff₀ hpos).mp hfx_hi
  have habs_mul : |f x * (M_v : ℝ) ^ m| ≤ B * (M_v : ℝ) ^ m := by
    rw [abs_mul, abs_of_pos hpos]
    exact mul_le_mul_of_nonneg_right hfxB (le_of_lt hpos)
  rw [abs_le] at habs_mul
  have hceil : B * (M_v : ℝ) ^ m ≤ (⌈B * (M_v : ℝ) ^ m⌉ : ℝ) := Int.le_ceil _
  have hK : (K : ℝ) = (⌈B * (M_v : ℝ) ^ m⌉ : ℝ) + 1 := by simp [K]
  simp only [Finset.coe_product, Finset.coe_univ, Finset.coe_Icc, mem_prod, mem_univ, true_and,
    mem_Icc]
  have hz_hi : (z : ℝ) < (K : ℝ) := by linarith
  have hz_lo : -(K : ℝ) < (z : ℝ) := by linarith
  exact ⟨le_of_lt (by exact_mod_cast hz_lo), le_of_lt (by exact_mod_cast hz_hi)⟩

/-- Multivariate analogue of Falconer Proposition 11.1: upper and lower bounds on the number of
anisotropic `1 / M_v^m`-cuboids intersecting `graph f` in terms of cell oscillations. -/
theorem lemma_4_3_cuboidCount {q : ℕ} {f : UnitCube q → ℝ} (hf : Continuous f)
    {M : Fin q → ℕ} {M_v : ℕ} (hM : ∀ k, 2 ≤ M k) (hMv : 2 ≤ M_v) (m : ℕ) :
    (∑ i : ∀ k : Fin q, Fin ((M k) ^ m),
        max 1 (Nat.ceil ((M_v : ℝ) ^ m * oscillation f (gridCell M m i)))) ≤
      cuboidCount f M m M_v ∧
    cuboidCount f M m M_v ≤
      (∏ k : Fin q, M k) ^ m +
        ∑ i : ∀ k : Fin q, Fin ((M k) ^ m),
          Nat.ceil ((M_v : ℝ) ^ m * oscillation f (gridCell M m i)) := by
  classical
  have hM1 : ∀ k, 1 ≤ M k := fun k => le_trans (by decide) (hM k)
  have hpos : (0 : ℝ) < (M_v : ℝ) ^ m :=
    pow_pos (by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) hMv) m
  let δ : ℝ := ((M_v : ℝ) ^ m)⁻¹
  have hδ : 0 < δ := inv_pos.mpr hpos
  choose a b hab hfab hosc using fun i => image_gridCell_eq_Icc hf hM1 m i
  let fiber : (∀ k : Fin q, Fin ((M k) ^ m)) → Finset ℤ :=
    fun i => Finset.Icc ⌊a i / δ⌋ ⌊b i / δ⌋
  let Sfin : Finset ((∀ k : Fin q, Fin ((M k) ^ m)) × ℤ) :=
    Finset.univ.biUnion fun i => (fiber i).image (fun z => (i, z))
  have hSeq : (Sfin : Set _) = cuboidCells f M m M_v := by
    ext ⟨i, z⟩
    simp only [Finset.mem_coe, Sfin, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_image, Prod.mk.injEq, mem_cuboidCells_iff]
    constructor
    · rintro ⟨i', z', hz', rfl, rfl⟩
      obtain ⟨y, hyIcc, hyIco⟩ := (mem_Icc_floor_iff (hab i') hδ z').mpr hz'
      rw [← hfab i'] at hyIcc
      obtain ⟨x, hx, rfl⟩ := hyIcc
      exact ⟨x, hx, by simpa only [δ, div_eq_mul_inv] using hyIco⟩
    · rintro ⟨x, hx, hfx⟩
      refine ⟨i, z, ?_, rfl, rfl⟩
      refine (mem_Icc_floor_iff (hab i) hδ z).mp ⟨f x, ?_, ?_⟩
      · rw [← hfab i]; exact ⟨x, hx, rfl⟩
      · simpa only [δ, div_eq_mul_inv] using hfx
  have hcount : cuboidCount f M m M_v = ∑ i, (fiber i).card := by
    rw [cuboidCount, ← hSeq, Set.ncard_coe_finset, Finset.card_biUnion]
    · exact Finset.sum_congr rfl fun i _ =>
        Finset.card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).2
    · intro i₁ _ i₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro p hp₁ hp₂
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp₁
      obtain ⟨_, _, heq⟩ := Finset.mem_image.mp hp₂
      exact hne (Prod.mk.inj heq).1.symm
  rw [hcount]
  have hmul_eq : ∀ i,
      (b i - a i) / δ = (M_v : ℝ) ^ m * oscillation f (gridCell M m i) := fun i => by
    rw [hosc i]
    simp only [δ, div_inv_eq_mul, mul_comm]
  constructor
  · refine Finset.sum_le_sum fun i _ => ?_
    rw [← hmul_eq i]
    exact (card_Icc_floor_bounds (hab i) hδ).1
  · calc ∑ i, (fiber i).card
        ≤ ∑ i : ∀ k : Fin q, Fin ((M k) ^ m),
            (1 + Nat.ceil ((M_v : ℝ) ^ m * oscillation f (gridCell M m i))) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [← hmul_eq i]
          exact (card_Icc_floor_bounds (hab i) hδ).2
      _ = (∏ k : Fin q, M k) ^ m +
            ∑ i, Nat.ceil ((M_v : ℝ) ^ m * oscillation f (gridCell M m i)) := by
          rw [Finset.sum_add_distrib]
          congr 1
          simp [Finset.prod_pow]

/-! ### Covering-Number and Upper-Box-Dimension Bridge -/

private lemma coveringNumber_graph_le_cuboidCount {q : ℕ} {f : UnitCube q → ℝ}
    (hf : Continuous f) {M : Fin q → ℕ} {M_v : ℕ}
    (hM : ∀ k, 2 ≤ M k) (hMv : 2 ≤ M_v) (hle : ∀ k, M k ≤ M_v) (m : ℕ) :
    let ε := Real.toNNReal (√((q : ℝ) + 1) / ((M_v : ℝ) ^ m))
    let L : Fin q → ℕ := fun k => Nat.ceil (((M_v : ℝ) ^ m) / ((M k : ℝ) ^ m))
    Metric.coveringNumber ε (graph f) ≤
      (((∏ k : Fin q, L k) * cuboidCount f M m M_v : ℕ) : ℕ∞) := by
  classical
  intro ε L
  have hM1 : ∀ k, 1 ≤ M k := fun k => le_trans (by decide) (hM k)
  have hMv1 : 1 ≤ M_v := le_trans (by decide) hMv
  have hMv_pos : (0 : ℝ) < (M_v : ℝ) ^ m :=
    pow_pos (by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) hMv) m
  have hMk_pos : ∀ k, (0 : ℝ) < (M k : ℝ) ^ m := fun k =>
    pow_pos (by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) (hM k)) m
  have hL_pos : ∀ k, 1 ≤ L k := fun k => by
    have hge1 : (1 : ℝ) ≤ (M_v : ℝ) ^ m / (M k : ℝ) ^ m :=
      (one_le_div (hMk_pos k)).mpr
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hle k) m)
    exact_mod_cast show (1 : ℝ) ≤ (L k : ℝ) from le_trans hge1 (Nat.le_ceil _)
  have hL_ge : ∀ k, (M_v : ℝ) ^ m ≤ (L k : ℝ) * (M k : ℝ) ^ m := fun k =>
    (div_le_iff₀ (hMk_pos k)).mp (Nat.le_ceil _)
  let δ : ℝ := ((M_v : ℝ) ^ m)⁻¹
  have hδ_pos : 0 < δ := inv_pos.mpr hMv_pos
  have hε_eq : (ε : ℝ) = √((q : ℝ) + 1) * δ := by
    change (Real.toNNReal (√((q : ℝ) + 1) / (M_v : ℝ) ^ m) : ℝ) = _
    rw [Real.coe_toNNReal _ (div_nonneg (Real.sqrt_nonneg _) (le_of_lt hMv_pos)), div_eq_mul_inv]
  let Sfin : Finset ((∀ k : Fin q, Fin ((M k) ^ m)) × ℤ) :=
    (finite_cuboidCells hf hMv1).toFinset
  let Idx := (∀ k : Fin q, Fin (L k)) × ((∀ k : Fin q, Fin ((M k) ^ m)) × ℤ)
  let Ifin : Finset Idx := Finset.univ ×ˢ Sfin
  let subbox : Idx → Set (EuclideanSpace ℝ (Fin q) × ℝ) := fun idx =>
    {p | ∃ x : UnitCube q, p = (x.1, f x) ∧
      (∀ k : Fin q,
        x.1 k ∈ Icc
          (((idx.2.1 k).val : ℝ) / ((M k : ℝ) ^ m) +
            ((idx.1 k).val : ℝ) / ((L k : ℝ) * (M k : ℝ) ^ m))
          (((idx.2.1 k).val : ℝ) / ((M k : ℝ) ^ m) +
            (((idx.1 k).val : ℝ) + 1) / ((L k : ℝ) * (M k : ℝ) ^ m))) ∧
      f x ∈ Ico ((idx.2.2 : ℝ) / ((M_v : ℝ) ^ m)) (((idx.2.2 : ℝ) + 1) / ((M_v : ℝ) ^ m))}
  let active : Finset Idx := Ifin.filter fun idx => (subbox idx).Nonempty
  let center : Idx → EuclideanSpace ℝ (Fin q) × ℝ := fun idx =>
    if h : (subbox idx).Nonempty then h.choose else ((UnitCube.origin q).1, f (UnitCube.origin q))
  have hcenter_mem : ∀ idx, (subbox idx).Nonempty → center idx ∈ subbox idx := by
    intro idx hne
    dsimp only [center]
    split_ifs
    exact hne.choose_spec
  let C : Set (EuclideanSpace ℝ (Fin q) × ℝ) := (active.image center : Set _)
  have hC_sub : C ⊆ graph f := by
    rintro p hp
    simp only [C, Finset.mem_coe, Finset.mem_image, active, Finset.mem_filter] at hp
    obtain ⟨idx, ⟨_, hne⟩, rfl⟩ := hp
    obtain ⟨x, hx, _, _⟩ := hcenter_mem idx hne
    rw [mem_graph_iff]
    exact ⟨x, hx⟩
  have hsub_diam : ∀ idx, ∀ p₁ ∈ subbox idx, ∀ p₂ ∈ subbox idx, dist p₁ p₂ ≤ (ε : ℝ) := by
    intro idx p₁ hp₁ p₂ hp₂
    obtain ⟨x₁, rfl, hx₁, hf₁⟩ := hp₁
    obtain ⟨x₂, rfl, hx₂, hf₂⟩ := hp₂
    rw [Prod.dist_eq, hε_eq]
    refine max_le ?_ ?_
    · rw [EuclideanSpace.dist_eq]
      have hsq : ∑ k : Fin q, dist (x₁.1 k) (x₂.1 k) ^ 2 ≤ (q : ℝ) * δ ^ 2 := by
        calc ∑ k : Fin q, dist (x₁.1 k) (x₂.1 k) ^ 2
            ≤ ∑ _k : Fin q, δ ^ 2 := by
              refine Finset.sum_le_sum fun k _ => ?_
              have hwidth : 1 / ((L k : ℝ) * (M k : ℝ) ^ m) ≤ δ := by
                rw [one_div]; exact inv_anti₀ hMv_pos (hL_ge k)
              have hsub : (((idx.1 k).val : ℝ) + 1) / ((L k : ℝ) * (M k : ℝ) ^ m) -
                  ((idx.1 k).val : ℝ) / ((L k : ℝ) * (M k : ℝ) ^ m) =
                  1 / ((L k : ℝ) * (M k : ℝ) ^ m) := by ring
              have habs : |x₁.1 k - x₂.1 k| ≤ δ := by
                rw [abs_le]
                exact ⟨by linarith [(hx₁ k).1, (hx₂ k).2, hsub, hwidth],
                  by linarith [(hx₁ k).2, (hx₂ k).1, hsub, hwidth]⟩
              rw [Real.dist_eq]
              nlinarith [abs_nonneg (x₁.1 k - x₂.1 k), hδ_pos]
          _ = (q : ℝ) * δ ^ 2 := by simp
      calc √(∑ k : Fin q, dist (x₁.1 k) (x₂.1 k) ^ 2)
          ≤ √(((q : ℝ) + 1) * δ ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg δ])
        _ = √((q : ℝ) + 1) * δ := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (le_of_lt hδ_pos)]
    · rw [Real.dist_eq]
      have hdiff : ((idx.2.2 : ℝ) + 1) / (M_v : ℝ) ^ m - (idx.2.2 : ℝ) / (M_v : ℝ) ^ m = δ := by
        rw [← sub_div, add_sub_cancel_left, one_div]
      have habs : |f x₁ - f x₂| ≤ δ := by
        rw [abs_le]
        exact ⟨by linarith [hf₁.1, hf₂.2, hdiff], by linarith [hf₁.2, hf₂.1, hdiff]⟩
      have hsqrt1 : (1 : ℝ) ≤ √((q : ℝ) + 1) :=
        Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (by linarith))
      nlinarith [hδ_pos]
  have hcover : Metric.IsCover ε (graph f) C := by
    rw [Metric.isCover_iff_subset_iUnion_closedBall]
    rintro p hp
    rw [mem_graph_iff] at hp
    obtain ⟨x, rfl⟩ := hp
    obtain ⟨i, hi⟩ := exists_mem_gridCell hM1 m x
    let z : ℤ := ⌊f x * (M_v : ℝ) ^ m⌋
    have hfx_mem : f x ∈ Ico ((z : ℝ) / (M_v : ℝ) ^ m) (((z : ℝ) + 1) / (M_v : ℝ) ^ m) :=
      ⟨(div_le_iff₀ hMv_pos).mpr (Int.floor_le _),
        (lt_div_iff₀ hMv_pos).mpr (Int.lt_floor_add_one _)⟩
    have hS_mem : (i, z) ∈ Sfin := (Set.Finite.mem_toFinset _).mpr ⟨x, hi, hfx_mem⟩
    have hex_j : ∀ k : Fin q, ∃ j : Fin (L k),
        x.1 k ∈ Icc
          (((i k).val : ℝ) / ((M k : ℝ) ^ m) +
            (j.val : ℝ) / ((L k : ℝ) * (M k : ℝ) ^ m))
          (((i k).val : ℝ) / ((M k : ℝ) ^ m) +
            ((j.val : ℝ) + 1) / ((L k : ℝ) * (M k : ℝ) ^ m)) := by
      intro k
      let t : ℝ := (x.1 k - ((i k).val : ℝ) / ((M k : ℝ) ^ m)) * ((M k : ℝ) ^ m)
      have ht01 : t ∈ Icc (0 : ℝ) 1 := by
        have hxi := hi k
        refine ⟨mul_nonneg (sub_nonneg.mpr hxi.1) (le_of_lt (hMk_pos k)), ?_⟩
        have hsub : x.1 k - ((i k).val : ℝ) / (M k : ℝ) ^ m ≤ 1 / (M k : ℝ) ^ m := by
          linarith [hxi.2, show (((i k).val : ℝ) + 1) / (M k : ℝ) ^ m =
            ((i k).val : ℝ) / (M k : ℝ) ^ m + 1 / (M k : ℝ) ^ m by ring]
        calc t ≤ (1 / (M k : ℝ) ^ m) * (M k : ℝ) ^ m :=
              mul_le_mul_of_nonneg_right hsub (le_of_lt (hMk_pos k))
          _ = 1 := one_div_mul_cancel (ne_of_gt (hMk_pos k))
      obtain ⟨j, hj_lo, hj_hi⟩ := exists_fin_subinterval (hL_pos k) ht01
      have hLk_pos : (0 : ℝ) < (L k : ℝ) := by
        exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (hL_pos k)
      have ht_eq : (x.1 k - ((i k).val : ℝ) / (M k : ℝ) ^ m) * ((L k : ℝ) * (M k : ℝ) ^ m) =
          t * (L k : ℝ) := by simp only [t]; ring
      refine ⟨j, ?_, ?_⟩
      · have h1 : (j.val : ℝ) / ((L k : ℝ) * (M k : ℝ) ^ m) ≤
            x.1 k - ((i k).val : ℝ) / ((M k : ℝ) ^ m) := by
          rw [div_le_iff₀ (mul_pos hLk_pos (hMk_pos k)), ht_eq]
          exact (div_le_iff₀ hLk_pos).mp hj_lo
        linarith
      · have h1 : x.1 k - ((i k).val : ℝ) / ((M k : ℝ) ^ m) ≤
            ((j.val : ℝ) + 1) / ((L k : ℝ) * (M k : ℝ) ^ m) := by
          rw [le_div_iff₀ (mul_pos hLk_pos (hMk_pos k)), ht_eq]
          exact (le_div_iff₀ hLk_pos).mp hj_hi
        linarith
    choose j hj using hex_j
    let idx : Idx := (j, (i, z))
    have hp_mem : (x.1, f x) ∈ subbox idx := ⟨x, rfl, hj, hfx_mem⟩
    have hidx_act : idx ∈ active :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ j, hS_mem⟩, ⟨_, hp_mem⟩⟩
    refine mem_iUnion₂.mpr
      ⟨center idx, Finset.mem_coe.mpr (Finset.mem_image_of_mem center hidx_act), ?_⟩
    rw [Metric.mem_closedBall]
    exact hsub_diam idx (x.1, f x) hp_mem (center idx) (hcenter_mem idx ⟨_, hp_mem⟩)
  calc Metric.coveringNumber ε (graph f)
      ≤ C.encard := hcover.coveringNumber_le_encard hC_sub
    _ = ((active.image center).card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard _
    _ ≤ (Ifin.card : ℕ∞) := by
        exact_mod_cast le_trans Finset.card_image_le (Finset.card_filter_le _ _)
    _ = (((∏ k : Fin q, L k) * cuboidCount f M m M_v : ℕ) : ℕ∞) := by
        congr 1
        rw [Finset.card_product]
        congr 1
        · simp
        · rw [cuboidCount, ← (finite_cuboidCells hf hMv1).coe_toFinset, Set.ncard_coe_finset]

private lemma mul_pow_le_of_lt_one {θ : ℝ} (hθ₀ : 0 < θ) (hθ₁ : θ < 1) (m : ℕ) :
    (m : ℝ) * θ ^ m ≤ (θ⁻¹ - 1)⁻¹ := by
  have ha : 0 < θ⁻¹ - 1 := sub_pos.mpr ((one_lt_inv₀ hθ₀).mpr hθ₁)
  have hbern : 1 + (m : ℝ) * (θ⁻¹ - 1) ≤ (θ ^ m)⁻¹ := by
    have := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ θ⁻¹ - 1) m
    simpa only [add_sub_cancel, inv_pow] using this
  have h1 : (1 + (m : ℝ) * (θ⁻¹ - 1)) * θ ^ m ≤ 1 := by
    calc (1 + (m : ℝ) * (θ⁻¹ - 1)) * θ ^ m
        ≤ (θ ^ m)⁻¹ * θ ^ m := mul_le_mul_of_nonneg_right hbern (pow_nonneg (le_of_lt hθ₀) m)
      _ = 1 := inv_mul_cancel₀ (pow_ne_zero m (ne_of_gt hθ₀))
  rw [← one_div, le_div_iff₀ ha]
  nlinarith [pow_nonneg (le_of_lt hθ₀) m]

/-- General upper box dimension bound for the graph of a continuous function from anisotropic
oscillation sum growth `∑_i Osc_f[A_i] ≤ (C + B * m) * r^m`. -/
theorem upperBoxDim_graph_le_of_general_osc_sum {q : ℕ} {f : UnitCube q → ℝ}
    (hf : Continuous f) {M : Fin q → ℕ} {M_v : ℕ}
    (hM : ∀ k, 2 ≤ M k) (hMv : 2 ≤ M_v) (hle : ∀ k, M k ≤ M_v)
    {C B r : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B) (hr : 0 < r)
    (hosc : ∀ m : ℕ, 1 ≤ m →
      ∑ i : ∀ k : Fin q, Fin ((M k) ^ m), oscillation f (gridCell M m i) ≤
        (C + B * (m : ℝ)) * r ^ m) :
    Metric.upperBoxDim (graph f) ≤
      ENNReal.ofReal (max (q : ℝ)
        ((q : ℝ) + 1 + Real.log (r / ∏ k : Fin q, (M k : ℝ)) / Real.log (M_v : ℝ))) := by
  let P : ℝ := ∏ k : Fin q, (M k : ℝ)
  let s₀ : ℝ := max (q : ℝ) ((q : ℝ) + 1 + Real.log (r / P) / Real.log (M_v : ℝ))
  have hs₀_nonneg : 0 ≤ s₀ := le_trans (Nat.cast_nonneg q) (le_max_left _ _)
  have hMv_gt1 : (1 : ℝ) < (M_v : ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 1 < 2) hMv
  have hMv_pos : (0 : ℝ) < (M_v : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (M_v : ℝ) := Real.log_pos hMv_gt1
  have hP_pos : 0 < P :=
    Finset.prod_pos fun k _ => by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) (hM k)
  refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
  let s : ℝ≥0 := Real.toNNReal s₀ + δ
  have hs_gt : s₀ < (s : ℝ) := by
    simp only [s, NNReal.coe_add, Real.coe_toNNReal s₀ hs₀_nonneg]
    linarith [NNReal.coe_pos.mpr hδ]
  rw [show ENNReal.ofReal s₀ + (δ : ℝ≥0∞) = (s : ℝ≥0∞) by rw [ENNReal.ofReal, ← ENNReal.coe_add]]
  have hq_lt_s : (q : ℝ) < (s : ℝ) := lt_of_le_of_lt (le_max_left _ _) hs_gt
  have hlog_lt_s : (q : ℝ) + 1 + Real.log (r / P) / Real.log (M_v : ℝ) < (s : ℝ) :=
    lt_of_le_of_lt (le_max_right _ _) hs_gt
  let θ : ℝ := (M_v : ℝ) ^ ((q : ℝ) + 1 - (s : ℝ)) * (r / P)
  have hθ_pos : 0 < θ := mul_pos (Real.rpow_pos_of_pos hMv_pos _) (div_pos hr hP_pos)
  have hθ_lt1 : θ < 1 := by
    have hlogθ : Real.log θ < Real.log 1 := by
      rw [Real.log_one,
        Real.log_mul (ne_of_gt (Real.rpow_pos_of_pos hMv_pos _)) (ne_of_gt (div_pos hr hP_pos)),
        Real.log_rpow hMv_pos]
      have := (div_lt_iff₀ hlog_pos).mp (by linarith :
        Real.log (r / P) / Real.log (M_v : ℝ) < (s : ℝ) - ((q : ℝ) + 1))
      linarith
    exact (Real.log_lt_log_iff hθ_pos one_pos).mp hlogθ
  let c : ℝ := √((q : ℝ) + 1)
  have hc_ge1 : 1 ≤ c := Real.sqrt_one.symm.trans_le (Real.sqrt_le_sqrt (by linarith))
  have hc_pos : 0 < c := by linarith
  let D : ℝ := (2 : ℝ) ^ (q + 1) + (2 : ℝ) ^ q * (C + B * (θ⁻¹ - 1)⁻¹)
  have hD_nonneg : 0 ≤ D := by
    have hinv : 0 < θ⁻¹ - 1 := sub_pos.mpr ((one_lt_inv₀ hθ_pos).mpr hθ_lt1)
    positivity
  let K : ℝ≥0 := Real.toNNReal (D * ((M_v : ℝ) * c) ^ (s : ℝ))
  have hK_eq : (K : ℝ) = D * ((M_v : ℝ) * c) ^ (s : ℝ) :=
    Real.coe_toNNReal _ (mul_nonneg hD_nonneg (Real.rpow_nonneg (by positivity) _))
  suffices hbox : Metric.HasBoxScaling K s (graph f) from
    Metric.upperBoxDim_le_of_hasBoxScaling hbox
  rw [Metric.hasBoxScaling_iff]
  refine ⟨isBounded_graph hf, fun ε hε₀ hε₁ => ?_⟩
  have hε_pos : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε₀
  have hε_le1 : (ε : ℝ) ≤ 1 := by exact_mod_cast hε₁
  have hc_div_ge1 : 1 ≤ c / (ε : ℝ) := (one_le_div hε_pos).mpr (le_trans hε_le1 hc_ge1)
  have hex_m : ∃ m : ℕ, 1 ≤ m ∧ c / (ε : ℝ) ≤ (M_v : ℝ) ^ m := by
    obtain ⟨n, hn⟩ := exists_nat_gt (c / (ε : ℝ))
    refine ⟨n + 1, Nat.succ_le_succ (Nat.zero_le n), ?_⟩
    have hbern : 1 + ((n + 1 : ℕ) : ℝ) * ((M_v : ℝ) - 1) ≤ (M_v : ℝ) ^ (n + 1) := by
      have := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ (M_v : ℝ) - 1) (n + 1)
      simpa only [add_sub_cancel] using this
    have hge : 1 ≤ (M_v : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (M_v : ℝ) := by exact_mod_cast hMv
      linarith
    have hcast : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
    nlinarith
  classical
  let m : ℕ := Nat.find hex_m
  have hm_spec : 1 ≤ m ∧ c / (ε : ℝ) ≤ (M_v : ℝ) ^ m := Nat.find_spec hex_m
  have hm_upper : (M_v : ℝ) ^ m ≤ (M_v : ℝ) * (c / (ε : ℝ)) := by
    by_cases hm1 : m = 1
    · rw [hm1, pow_one]; nlinarith [hc_div_ge1, hMv_pos]
    · have hlt : m - 1 < m := Nat.sub_lt (by omega) Nat.one_pos
      have hprev : (M_v : ℝ) ^ (m - 1) < c / (ε : ℝ) := by
        by_contra hge
        push Not at hge
        exact Nat.find_min hex_m hlt ⟨by omega, hge⟩
      have hpow : (M_v : ℝ) ^ m = (M_v : ℝ) * (M_v : ℝ) ^ (m - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hm_spec.1, pow_succ, mul_comm]
      rw [hpow]
      exact mul_le_mul_of_nonneg_left (le_of_lt hprev) (le_of_lt hMv_pos)
  let ε_m : ℝ≥0 := Real.toNNReal (c / (M_v : ℝ) ^ m)
  have hε_m_le : ε_m ≤ ε := by
    rw [← NNReal.coe_le_coe,
      Real.coe_toNNReal _ (div_nonneg (le_of_lt hc_pos) (pow_nonneg (le_of_lt hMv_pos) m))]
    exact (div_le_iff₀ (pow_pos hMv_pos m)).mpr (by linarith [(div_le_iff₀ hε_pos).mp hm_spec.2])
  let L : Fin q → ℕ := fun k => Nat.ceil (((M_v : ℝ) ^ m) / ((M k : ℝ) ^ m))
  have hcov_m : Metric.coveringNumber ε (graph f) ≤
      (((∏ k : Fin q, L k) * cuboidCount f M m M_v : ℕ) : ℕ∞) :=
    le_trans (Metric.coveringNumber_anti hε_m_le)
      (coveringNumber_graph_le_cuboidCount hf hM hMv hle m)
  have hL_prod : (∏ k : Fin q, (L k : ℝ)) ≤
      (2 : ℝ) ^ q * ((M_v : ℝ) ^ m) ^ q / P ^ m := by
    have hprod_le : ∏ k : Fin q, (L k : ℝ) ≤
        ∏ k : Fin q, (2 * ((M_v : ℝ) ^ m / (M k : ℝ) ^ m)) := by
      refine Finset.prod_le_prod₀ (fun k _ => Nat.cast_nonneg _) fun k _ => ?_
      have hMk_pos : (0 : ℝ) < (M k : ℝ) ^ m :=
        pow_pos (by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) (hM k)) m
      have hge1 : (1 : ℝ) ≤ (M_v : ℝ) ^ m / (M k : ℝ) ^ m :=
        (one_le_div hMk_pos).mpr (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hle k) m)
      linarith [Nat.ceil_lt_add_one (le_trans zero_le_one hge1)]
    refine le_trans hprod_le ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.prod_pow, mul_div_assoc]
  have hcuboid_real : (cuboidCount f M m M_v : ℝ) ≤
      2 * P ^ m + (M_v : ℝ) ^ m * ((C + B * (m : ℝ)) * r ^ m) := by
    have hcast : (cuboidCount f M m M_v : ℝ) ≤
        P ^ m + ∑ i : ∀ k : Fin q, Fin ((M k) ^ m),
          ((Nat.ceil ((M_v : ℝ) ^ m * oscillation f (gridCell M m i)) : ℕ) : ℝ) := by
      rw [show P ^ m = (((∏ k : Fin q, M k) ^ m : ℕ) : ℝ) by simp [P]]
      exact_mod_cast (lemma_4_3_cuboidCount hf hM hMv m).2
    have hsum_le : ∑ i : ∀ k : Fin q, Fin ((M k) ^ m),
        ((Nat.ceil ((M_v : ℝ) ^ m * oscillation f (gridCell M m i)) : ℕ) : ℝ) ≤
        P ^ m + (M_v : ℝ) ^ m * ((C + B * (m : ℝ)) * r ^ m) := by
      calc ∑ i : ∀ k : Fin q, Fin ((M k) ^ m),
              ((Nat.ceil ((M_v : ℝ) ^ m * oscillation f (gridCell M m i)) : ℕ) : ℝ)
          ≤ ∑ i, ((M_v : ℝ) ^ m * oscillation f (gridCell M m i) + 1) :=
            Finset.sum_le_sum fun i _ => le_of_lt (Nat.ceil_lt_add_one
              (mul_nonneg (pow_nonneg (le_of_lt hMv_pos) m) (oscillation_nonneg _ _)))
        _ = P ^ m + (M_v : ℝ) ^ m * (∑ i, oscillation f (gridCell M m i)) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
              nsmul_eq_mul, mul_one, add_comm]
            congr 1
            simp [P, Finset.prod_pow]
        _ ≤ P ^ m + (M_v : ℝ) ^ m * ((C + B * (m : ℝ)) * r ^ m) := by
            gcongr; exact hosc m hm_spec.1
    linarith
  have hprod_real : (((∏ k : Fin q, L k) * cuboidCount f M m M_v : ℕ) : ℝ) ≤
      D * ((M_v : ℝ) ^ m) ^ (s : ℝ) := by
    rw [show (((∏ k : Fin q, L k) * cuboidCount f M m M_v : ℕ) : ℝ) =
        (∏ k : Fin q, (L k : ℝ)) * (cuboidCount f M m M_v : ℝ) by push_cast; rfl]
    have hmul := mul_le_mul hL_prod hcuboid_real (Nat.cast_nonneg _)
      (div_nonneg (by positivity) (pow_nonneg (le_of_lt hP_pos) m))
    have hPne : P ^ m ≠ 0 := pow_ne_zero m (ne_of_gt hP_pos)
    have hterm1 : ((2 : ℝ) ^ q * ((M_v : ℝ) ^ m) ^ q / P ^ m) * (2 * P ^ m) =
        (2 : ℝ) ^ (q + 1) * ((M_v : ℝ) ^ m) ^ q := by rw [pow_succ]; field_simp [hPne]
    have hterm2 : ((2 : ℝ) ^ q * ((M_v : ℝ) ^ m) ^ q / P ^ m) *
        ((M_v : ℝ) ^ m * ((C + B * (m : ℝ)) * r ^ m)) =
        (2 : ℝ) ^ q * (C + B * (m : ℝ)) * ((M_v : ℝ) ^ (q + 1) * (r / P)) ^ m := by
      rw [mul_pow, div_pow, ← pow_mul, ← pow_mul, show (q + 1) * m = m * q + m by ring, pow_add]
      field_simp [hPne]
    rw [mul_add, hterm1, hterm2] at hmul
    have hpow_q_le : ((M_v : ℝ) ^ m) ^ q ≤ ((M_v : ℝ) ^ m) ^ (s : ℝ) := by
      rw [← Real.rpow_natCast ((M_v : ℝ) ^ m) q]
      exact Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (le_of_lt hMv_gt1)) (le_of_lt hq_lt_s)
    have hpow_theta : ((M_v : ℝ) ^ (q + 1) * (r / P)) ^ m =
        θ ^ m * ((M_v : ℝ) ^ m) ^ (s : ℝ) := by
      have h1 : θ * (M_v : ℝ) ^ (s : ℝ) = (M_v : ℝ) ^ (q + 1) * (r / P) := by
        simp only [θ]
        rw [mul_right_comm, ← Real.rpow_add hMv_pos, sub_add_cancel,
          show (q : ℝ) + 1 = ((q + 1 : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast]
      rw [← h1, mul_pow, ← Real.rpow_natCast ((M_v : ℝ) ^ (s : ℝ)) m,
        ← Real.rpow_mul (le_of_lt hMv_pos), mul_comm (s : ℝ) (m : ℝ),
        Real.rpow_mul (le_of_lt hMv_pos), Real.rpow_natCast]
    have hCB_le : (C + B * (m : ℝ)) * θ ^ m ≤ C + B * (θ⁻¹ - 1)⁻¹ := by
      rw [add_mul, mul_assoc]
      nlinarith [pow_le_one₀ (n := m) (le_of_lt hθ_pos) (le_of_lt hθ_lt1),
        mul_pow_le_of_lt_one hθ_pos hθ_lt1 m]
    have hnonneg : 0 ≤ ((M_v : ℝ) ^ m) ^ (s : ℝ) :=
      Real.rpow_nonneg (pow_nonneg (le_of_lt hMv_pos) m) _
    have hmul1 : (2 : ℝ) ^ (q + 1) * ((M_v : ℝ) ^ m) ^ q ≤
        (2 : ℝ) ^ (q + 1) * ((M_v : ℝ) ^ m) ^ (s : ℝ) :=
      mul_le_mul_of_nonneg_left hpow_q_le (by positivity)
    have hmul2 : (2 : ℝ) ^ q * (C + B * (m : ℝ)) * (θ ^ m * ((M_v : ℝ) ^ m) ^ (s : ℝ)) ≤
        (2 : ℝ) ^ q * (C + B * (θ⁻¹ - 1)⁻¹) * ((M_v : ℝ) ^ m) ^ (s : ℝ) := by
      rw [show (2 : ℝ) ^ q * (C + B * (m : ℝ)) * (θ ^ m * ((M_v : ℝ) ^ m) ^ (s : ℝ)) =
          (2 : ℝ) ^ q * ((C + B * (m : ℝ)) * θ ^ m) * ((M_v : ℝ) ^ m) ^ (s : ℝ) by ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCB_le (by positivity)) hnonneg
    rw [hpow_theta] at hmul
    simp only [D]
    linarith
  have hfinal_real : (((∏ k : Fin q, L k) * cuboidCount f M m M_v : ℕ) : ℝ) ≤
      ((K * ε⁻¹ ^ (s : ℝ) : ℝ≥0) : ℝ) := by
    rw [show ((K * ε⁻¹ ^ (s : ℝ) : ℝ≥0) : ℝ) =
        D * ((M_v : ℝ) * c) ^ (s : ℝ) * ((ε : ℝ)⁻¹) ^ (s : ℝ) by
      simp only [NNReal.coe_mul, NNReal.coe_rpow, NNReal.coe_inv, hK_eq],
      mul_assoc, ← Real.mul_rpow (by positivity) (inv_nonneg.mpr (le_of_lt hε_pos))]
    refine le_trans hprod_real (mul_le_mul_of_nonneg_left ?_ hD_nonneg)
    refine Real.rpow_le_rpow (pow_nonneg (le_of_lt hMv_pos) m) ?_ (NNReal.coe_nonneg s)
    simpa only [div_eq_mul_inv, mul_assoc] using hm_upper
  calc ((Metric.coveringNumber ε (graph f) : ℕ∞) : ℝ≥0∞)
      ≤ (((((∏ k : Fin q, L k) * cuboidCount f M m M_v : ℕ) : ℕ∞) : ℝ≥0∞)) := by
        exact_mod_cast hcov_m
    _ = ENNReal.ofReal (((∏ k : Fin q, L k) * cuboidCount f M m M_v : ℕ) : ℝ) :=
        (ENNReal.ofReal_natCast ((∏ k : Fin q, L k) * cuboidCount f M m M_v)).symm
    _ ≤ ENNReal.ofReal ((K * ε⁻¹ ^ (s : ℝ) : ℝ≥0) : ℝ) := ENNReal.ofReal_le_ofReal hfinal_real
    _ = ↑(K * ε⁻¹ ^ (s : ℝ)) := ENNReal.ofReal_coe_nnreal

/-- Uniform-grid specialization of `upperBoxDim_graph_le_of_general_osc_sum`. -/
theorem upperBoxDim_graph_le_of_uniform_osc_sum {q : ℕ} {f : UnitCube q → ℝ}
    (hf : Continuous f) {M : ℕ} (hM : 2 ≤ M)
    {C B r : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B) (hr : 0 < r)
    (hosc : ∀ m : ℕ, 1 ≤ m →
      ∑ i : ∀ _ : Fin q, Fin (M ^ m), oscillation f (gridCell (fun _ => M) m i) ≤
        (C + B * (m : ℝ)) * r ^ m) :
    Metric.upperBoxDim (graph f) ≤
      ENNReal.ofReal (max (q : ℝ) (1 + Real.log r / Real.log (M : ℝ))) := by
  have hgen := upperBoxDim_graph_le_of_general_osc_sum hf (M := fun _ : Fin q => M) (M_v := M)
    (fun _ => hM) hM (fun _ => le_rfl) hC hB hr hosc
  have hM_gt1 : (1 : ℝ) < (M : ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 1 < 2) hM
  have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith
  have hlog_ne : Real.log (M : ℝ) ≠ 0 := ne_of_gt (Real.log_pos hM_gt1)
  have heq : (q : ℝ) + 1 + Real.log (r / ∏ _k : Fin q, (M : ℝ)) / Real.log (M : ℝ) =
      1 + Real.log r / Real.log (M : ℝ) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Real.log_div (ne_of_gt hr) (pow_ne_zero q (ne_of_gt hM_pos)), Real.log_pow]
    field_simp [hlog_ne]
    ring
  simpa only [heq] using hgen

/-- Multivariate Falconer Corollary 11.2: dimension bounds for the graph of a `σ`-Hölder function
on `I^q` with `0 < σ ≤ 1`. -/
theorem upperBoxDim_graph_le_of_holder {q : ℕ} {f : UnitCube q → ℝ}
    {K σ : ℝ≥0} (hσ₀ : (0 : ℝ≥0) < σ) (hσ₁ : σ ≤ 1)
    (hf : HolderWith K σ f) :
    (q : ℝ≥0∞) ≤ dimH (graph f) ∧
    dimH (graph f) ≤ Metric.lowerBoxDim (graph f) ∧
    Metric.lowerBoxDim (graph f) ≤ Metric.upperBoxDim (graph f) ∧
    Metric.upperBoxDim (graph f) ≤ ENNReal.ofReal ((q : ℝ) + 1 - (σ : ℝ)) := by
  have hcont : Continuous f := hf.continuous hσ₀
  have hlow := graph_dim_chain_lower f
  refine ⟨hlow.1, hlow.2.1, hlow.2.2, ?_⟩
  let C : ℝ := (K : ℝ) * (√(q : ℝ)) ^ (σ : ℝ)
  let r : ℝ := (2 : ℝ) ^ ((q : ℝ) - (σ : ℝ))
  have hC : 0 ≤ C := mul_nonneg (NNReal.coe_nonneg K) (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
  have hr : 0 < r := Real.rpow_pos_of_pos two_pos _
  have hosc : ∀ m : ℕ, 1 ≤ m →
      ∑ i : ∀ _ : Fin q, Fin (2 ^ m), oscillation f (gridCell (fun _ => 2) m i) ≤
        (C + 0 * (m : ℝ)) * r ^ m := by
    intro m _
    have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hcell : ∀ i : ∀ _ : Fin q, Fin (2 ^ m),
        oscillation f (gridCell (fun _ => 2) m i) ≤ C * ((2 : ℝ) ^ (-(σ : ℝ))) ^ m := by
      intro i
      refine oscillation_le (mul_nonneg hC (pow_nonneg (Real.rpow_nonneg zero_le_two _) m)) ?_
      intro x hx y hy
      have hdist : dist x y ≤ √(q : ℝ) / (2 : ℝ) ^ m := by
        rw [UnitCube.dist_eq]
        have hsq : ∑ k : Fin q, (x.1 k - y.1 k) ^ 2 ≤ (q : ℝ) * (1 / (2 : ℝ) ^ m) ^ 2 := by
          calc ∑ k : Fin q, (x.1 k - y.1 k) ^ 2
              ≤ ∑ _k : Fin q, (1 / (2 : ℝ) ^ m) ^ 2 := by
                refine Finset.sum_le_sum fun k _ => ?_
                have hdiff : (((i k).val : ℝ) + 1) / ((2 : ℝ) ^ m) -
                    ((i k).val : ℝ) / ((2 : ℝ) ^ m) = 1 / (2 : ℝ) ^ m := by ring
                have habs : |x.1 k - y.1 k| ≤ 1 / (2 : ℝ) ^ m := by
                  rw [abs_le]
                  exact ⟨by linarith [(hx k).1, (hy k).2, hdiff],
                    by linarith [(hx k).2, (hy k).1, hdiff]⟩
                nlinarith [sq_abs (x.1 k - y.1 k), abs_nonneg (x.1 k - y.1 k),
                  div_nonneg zero_le_one (le_of_lt h2m_pos)]
            _ = (q : ℝ) * (1 / (2 : ℝ) ^ m) ^ 2 := by simp
        calc √(∑ k : Fin q, (x.1 k - y.1 k) ^ 2)
            ≤ √((q : ℝ) * (1 / (2 : ℝ) ^ m) ^ 2) := Real.sqrt_le_sqrt hsq
          _ = √(q : ℝ) * (1 / (2 : ℝ) ^ m) := by
              rw [Real.sqrt_mul (Nat.cast_nonneg q),
                Real.sqrt_sq (div_nonneg zero_le_one (le_of_lt h2m_pos))]
          _ = √(q : ℝ) / (2 : ℝ) ^ m := by ring
      have hlip := hf.dist_le_of_le hdist
      rw [Real.dist_eq] at hlip
      refine le_trans hlip ?_
      rw [Real.div_rpow (Real.sqrt_nonneg _) (le_of_lt h2m_pos), div_eq_mul_inv, ← mul_assoc]
      rw [← Real.rpow_neg (le_of_lt h2m_pos), ← Real.rpow_natCast (2 : ℝ) m,
        ← Real.rpow_mul zero_le_two, ← Real.rpow_natCast ((2 : ℝ) ^ (-(σ : ℝ))) m,
        ← Real.rpow_mul zero_le_two, mul_comm (m : ℝ) (-(σ : ℝ))]
    calc ∑ i : ∀ _ : Fin q, Fin (2 ^ m), oscillation f (gridCell (fun _ => 2) m i)
        ≤ ∑ _i : ∀ _ : Fin q, Fin (2 ^ m), C * ((2 : ℝ) ^ (-(σ : ℝ))) ^ m :=
          Finset.sum_le_sum fun i _ => hcell i
      _ = ((2 : ℝ) ^ m) ^ q * (C * ((2 : ℝ) ^ (-(σ : ℝ))) ^ m) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ = (C + 0 * (m : ℝ)) * r ^ m := by
          simp only [zero_mul, add_zero, r]
          rw [mul_left_comm, ← pow_mul, mul_comm m q, pow_mul, ← mul_pow]
          congr 2
          rw [← Real.rpow_natCast (2 : ℝ) q, ← Real.rpow_add two_pos, sub_eq_add_neg]
  have hbound := upperBoxDim_graph_le_of_uniform_osc_sum hcont (M := 2) le_rfl hC le_rfl hr hosc
  rw [Nat.cast_ofNat] at hbound
  have hlog : 1 + Real.log r / Real.log (2 : ℝ) = (q : ℝ) + 1 - (σ : ℝ) := by
    simp only [r]
    rw [Real.log_rpow two_pos, mul_div_cancel_right₀ _ (ne_of_gt (Real.log_pos one_lt_two))]
    ring
  have hmax : max (q : ℝ) ((q : ℝ) + 1 - (σ : ℝ)) = (q : ℝ) + 1 - (σ : ℝ) := by
    have hσ1' : (σ : ℝ) ≤ 1 := by exact_mod_cast hσ₁
    exact max_eq_right (by linarith)
  simpa only [hlog, hmax] using hbound

/-- Univariate (`q = 1`) specialization of Falconer Corollary 11.2 for `σ`-Hölder functions
on `I^1`. -/
theorem upperBoxDim_graph_le_of_holder_one {f : UnitCube 1 → ℝ}
    {K σ : ℝ≥0} (hσ₀ : (0 : ℝ≥0) < σ) (hσ₁ : σ ≤ 1)
    (hf : HolderWith K σ f) :
    (1 : ℝ≥0∞) ≤ dimH (graph f) ∧
    dimH (graph f) ≤ Metric.lowerBoxDim (graph f) ∧
    Metric.lowerBoxDim (graph f) ≤ Metric.upperBoxDim (graph f) ∧
    Metric.upperBoxDim (graph f) ≤ ENNReal.ofReal (2 - (σ : ℝ)) := by
  have h := upperBoxDim_graph_le_of_holder hσ₀ hσ₁ hf
  have h2 : ((1 : ℕ) : ℝ) + 1 - (σ : ℝ) = 2 - (σ : ℝ) := by norm_num
  rw [h2] at h
  simpa using h

end

end Papers.arxiv_2206_13186
