module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lina Zhao, Eric Chung, "Constraint energy
   minimizing generalized multiscale finite element method for convection diffusion equation",
   arXiv:2203.16035, https://arxiv.org/abs/2203.16035. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_16035.Theorem41
public import Papers.arxiv_2203_16035.WitnessDomain

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Sobolev.Poincare.W1p0

/-!
# Four-Strip Coarse Partition and Local Spectral System on `(0, 1)²`

Constructs a `4 × 1` vertical-strip coarse partition `K_r = (r/4, (r+1)/4) × (0, 1)` (`H = 1/4`)
of `Ω = (0, 1)²` with nontrivial two-layer oversampling `K_{0,2} = (0, 3/4) × (0, 1) ⊊ Ω`.

## Main declarations

* `Papers.arxiv_2203_16035.stripLeft`, `Papers.arxiv_2203_16035.stripRight`,
  `Papers.arxiv_2203_16035.stripCell`: coarse strip `K_r = (r/4, (r+1)/4) × (0, 1)`.
* `Papers.arxiv_2203_16035.stripOvCells`, `Papers.arxiv_2203_16035.stripOv`:
  oversampling cell set and region `K_{i,m}`.
* `Papers.arxiv_2203_16035.stripMesh`: `4 × 1` strip `CoarseMeshHierarchy` (`H = 1/4`).
-/

public section
noncomputable section
namespace Papers.arxiv_2203_16035

open MeasureTheory Set TopologicalSpace
open scoped Distributions Gradient InnerProductSpace

section StripPartition

/-- Left `x₀`-endpoint `r / 4` of coarse strip `K_r` (`0 ≤ r ≤ 3`). -/
@[expose] def stripLeft (r : Fin 4) : ℝ := (r : ℝ) / 4

/-- Right `x₀`-endpoint `(r + 1) / 4` of coarse strip `K_r` (`0 ≤ r ≤ 3`). -/
@[expose] def stripRight (r : Fin 4) : ℝ := ((r : ℝ) + 1) / 4

/-- Coarse strip `K_r = (r/4, (r+1)/4) × (0, 1)`. -/
@[expose] def stripCell (r : Fin 4) : Opens Domain2D where
  carrier := {x : Domain2D |
    x 0 ∈ Ioo (stripLeft r) (stripRight r) ∧ x 1 ∈ Ioo (0 : ℝ) 1}
  is_open' :=
    ((isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 0)).inter
      (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 1)))

lemma stripLeft_def (r : Fin 4) : stripLeft r = (r : ℝ) / 4 := rfl

lemma stripRight_def (r : Fin 4) : stripRight r = ((r : ℝ) + 1) / 4 := rfl

lemma mem_stripCell_iff (r : Fin 4) (x : Domain2D) :
    x ∈ (stripCell r : Set Domain2D) ↔
      x 0 ∈ Ioo (stripLeft r) (stripRight r) ∧ x 1 ∈ Ioo (0 : ℝ) 1 := Iff.rfl

lemma stripCell_le_unitSquare (r : Fin 4) : stripCell r ≤ unitSquare := by
  intro x hx
  rw [mem_unitSquare]
  have h0 : (0 : ℝ) ≤ stripLeft r := by dsimp [stripLeft]; positivity
  have h1 : stripRight r ≤ 1 := by
    dsimp [stripRight]
    have hr : (r : ℝ) ≤ 3 := by exact_mod_cast Nat.le_pred_of_lt r.isLt
    linarith
  exact ⟨h0.trans_lt hx.1.1, hx.1.2.trans_le h1, hx.2.1, hx.2.2⟩

lemma stripCell_disjoint :
    Pairwise fun r s : Fin 4 ↦ Disjoint (stripCell r : Set Domain2D) (stripCell s : Set Domain2D)
      := by
  intro r s hrs
  rw [Set.disjoint_left]
  intro x hxr hxs
  rcases lt_or_gt_of_ne hrs with hlt | hlt
  · have hle : stripRight r ≤ stripLeft s := by
      dsimp [stripRight, stripLeft]
      have : (r : ℕ) + 1 ≤ (s : ℕ) := Nat.succ_le_of_lt (Fin.lt_def.mp hlt)
      have : ((r : ℝ) + 1) ≤ (s : ℝ) := by exact_mod_cast this
      linarith
    linarith [hxr.1.2, hxs.1.1]
  · have hle : stripRight s ≤ stripLeft r := by
      dsimp [stripRight, stripLeft]
      have : (s : ℕ) + 1 ≤ (r : ℕ) := Nat.succ_le_of_lt (Fin.lt_def.mp hlt)
      have : ((s : ℝ) + 1) ≤ (r : ℝ) := by exact_mod_cast this
      linarith
    linarith [hxs.1.2, hxr.1.1]

/-- Oversampling cell indices `K_{i,m}` within `m` strip layers of `K_i`. -/
@[expose] def stripOvCells (i : Fin 4) (m : ℕ) : Finset (Fin 4) :=
  Finset.univ.filter fun r : Fin 4 ↦ Int.natAbs ((r : ℤ) - (i : ℤ)) ≤ m

private def ovLeft (i : Fin 4) (m : ℕ) : ℝ := max 0 (((i : ℝ) - m) / 4)
private def ovRight (i : Fin 4) (m : ℕ) : ℝ := min 1 (((i : ℝ) + m + 1) / 4)

/-- Oversampling domain `K_{i,m}` obtained by enlarging `K_i` by `m` coarse strip layers. -/
def stripOv (i : Fin 4) (m : ℕ) : Opens Domain2D where
  carrier := {x : Domain2D | x 0 ∈ Ioo (ovLeft i m) (ovRight i m) ∧ x 1 ∈ Ioo (0 : ℝ) 1}
  is_open' :=
    ((isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 0)).inter
      (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 1)))

lemma mem_stripOv_iff (i : Fin 4) (m : ℕ) (x : Domain2D) :
    x ∈ (stripOv i m : Set Domain2D) ↔
      x 0 ∈ Ioo (max 0 (((i : ℝ) - m) / 4)) (min 1 (((i : ℝ) + m + 1) / 4)) ∧
      x 1 ∈ Ioo (0 : ℝ) 1 := Iff.rfl

lemma stripOv_zero (i : Fin 4) :
    stripOv i 0 = stripCell i ∧ stripOvCells i 0 = {i} := by
  constructor
  · apply Opens.ext; ext x
    simp only [stripOv, stripCell, Opens.coe_mk, mem_ofPred_eq, mem_Ioo]
    have h0 : (0 : ℝ) ≤ (i : ℝ) / 4 := by positivity
    have h1 : ((i : ℝ) + 1) / 4 ≤ 1 := by
      have : (i : ℝ) ≤ 3 := by exact_mod_cast Nat.le_pred_of_lt i.isLt
      linarith
    simp [ovLeft, ovRight, stripLeft, stripRight, max_eq_right h0, min_eq_right h1]
  · ext r
    simp only [stripOvCells, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, Nat.le_zero, Int.natAbs_eq_zero, sub_eq_zero, Int.ofNat_inj]
    exact Fin.ext_iff.symm

lemma stripOv_mono (i : Fin 4) {m M : ℕ} (hmM : m ≤ M) :
    stripOv i m ≤ stripOv i M ∧ stripOvCells i m ⊆ stripOvCells i M := by
  constructor
  · intro x hx
    have hmR : (m : ℝ) ≤ M := Nat.cast_le.mpr hmM
    have hL : ovLeft i M ≤ ovLeft i m := max_le_max_left 0 (by linarith)
    have hR : ovRight i m ≤ ovRight i M := min_le_min_left 1 (by linarith)
    exact ⟨⟨hL.trans_lt hx.1.1, hx.1.2.trans_le hR⟩, hx.2⟩
  · intro r hr
    simp only [stripOvCells, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    exact hr.trans hmM

lemma stripOv_le_unitSquare (i : Fin 4) (k : ℕ) : stripOv i k ≤ unitSquare := by
  intro x hx
  rw [mem_unitSquare]
  have hL : (0 : ℝ) ≤ ovLeft i k := le_max_left _ _
  have hR : ovRight i k ≤ 1 := min_le_left _ _
  exact ⟨hL.trans_lt hx.1.1, hx.1.2.trans_le hR, hx.2.1, hx.2.2⟩

lemma stripOv_union (i : Fin 4) (k : ℕ) :
    volume ((stripOv i k : Set Domain2D) \
      ⋃ m ∈ stripOvCells i k, (stripCell m : Set Domain2D)) = 0 ∧
      ∀ m ∈ stripOvCells i k, stripCell m ≤ stripOv i k := by
  constructor
  · refine measure_mono_null ?_ (measure_union_null (volume_coord0_eq_zero (1 / 4))
      (measure_union_null (volume_coord0_eq_zero (1 / 2)) (volume_coord0_eq_zero (3 / 4))))
    intro x hx
    rcases hx with ⟨hxO, hnot⟩
    have hx0L : ovLeft i k < x 0 := hxO.1.1
    have hx0R : x 0 < ovRight i k := hxO.1.2
    have h01 : 0 < x 0 ∧ x 0 < 1 :=
      ⟨(le_max_left 0 _).trans_lt hx0L, hx0R.trans_le (min_le_left 1 _)⟩
    by_contra hne
    simp only [mem_union, mem_ofPred_eq, not_or] at hne
    have hcell : ∃ m : Fin 4, x ∈ (stripCell m : Set Domain2D) := by
      rcases lt_or_gt_of_ne hne.1 with hA | hA
      · refine ⟨0, ⟨⟨?_, ?_⟩, hxO.2⟩⟩
        · dsimp [stripLeft]; norm_num; exact h01.1
        · dsimp [stripRight]; norm_num; exact hA
      · rcases lt_or_gt_of_ne hne.2.1 with hB | hB
        · refine ⟨1, ⟨⟨?_, ?_⟩, hxO.2⟩⟩
          · dsimp [stripLeft]; norm_num; exact hA
          · dsimp [stripRight]; norm_num; exact hB
        · rcases lt_or_gt_of_ne hne.2.2 with hC | hC
          · refine ⟨2, ⟨⟨?_, ?_⟩, hxO.2⟩⟩
            · dsimp [stripLeft]; norm_num; exact hB
            · dsimp [stripRight]; norm_num; exact hC
          · refine ⟨3, ⟨⟨?_, ?_⟩, hxO.2⟩⟩
            · dsimp [stripLeft]; norm_num; exact hC
            · dsimp [stripRight]; norm_num; exact h01.2
    rcases hcell with ⟨m, hm⟩
    refine hnot (mem_iUnion₂.mpr ⟨m, ?_, hm⟩)
    simp only [stripOvCells, Finset.mem_filter, Finset.mem_univ, true_and]
    have hxL : ((m : ℝ) / 4) < x 0 := hm.1.1
    have hxR : x 0 < ((m : ℝ) + 1) / 4 := hm.1.2
    have h1 : ((i : ℝ) - k) / 4 < ((m : ℝ) + 1) / 4 :=
      (le_max_right _ _).trans_lt (hx0L.trans hxR)
    have h2 : (m : ℝ) / 4 < ((i : ℝ) + k + 1) / 4 :=
      hxL.trans (hx0R.trans_le (min_le_right _ _))
    have hi1 : (i : ℤ) - k < (m : ℤ) + 1 := by exact_mod_cast (by linarith : (i : ℝ) - k < m + 1)
    have hi2 : (m : ℤ) < (i : ℤ) + k + 1 := by exact_mod_cast (by linarith : (m : ℝ) < i + k + 1)
    omega
  · intro m hm x hx
    simp only [stripOvCells, Finset.mem_filter, Finset.mem_univ, true_and] at hm
    have hL : ovLeft i k ≤ stripLeft m := by
      dsimp [ovLeft, stripLeft]
      refine max_le (by positivity) ?_
      have : (i : ℤ) - k ≤ m := by omega
      have : (i : ℝ) - k ≤ m := by exact_mod_cast this
      linarith
    have hR : stripRight m ≤ ovRight i k := by
      dsimp [ovRight, stripRight]
      refine le_min ?_ ?_
      · have : (m : ℝ) ≤ 3 := by exact_mod_cast Nat.le_pred_of_lt m.isLt
        linarith
      · have : (m : ℤ) ≤ i + k := by omega
        have : (m : ℝ) ≤ i + k := by exact_mod_cast this
        linarith
    exact ⟨⟨hL.trans_lt hx.1.1, hx.1.2.trans_le hR⟩, hx.2⟩

lemma stripCell_cover :
    volume ((unitSquare : Set Domain2D) \ ⋃ r : Fin 4, (stripCell r : Set Domain2D)) = 0 := by
  have h3 : stripOv 0 3 = unitSquare ∧ stripOvCells 0 3 = Finset.univ := by
    constructor
    · apply Opens.ext; ext x
      rw [mem_unitSquare_iff]
      simp only [stripOv, Opens.coe_mk, mem_ofPred_eq, mem_Ioo, ovLeft, ovRight]
      norm_num
      constructor
      · intro h; exact ⟨h.1.1, h.1.2, h.2.1, h.2.2⟩
      · intro h; exact ⟨⟨h.1, h.2.1⟩, ⟨h.2.2.1, h.2.2.2⟩⟩
    · ext r; simp [stripOvCells]; omega
  have hu := (stripOv_union 0 3).1
  rw [h3.1, h3.2] at hu
  simpa using hu

private lemma stripCutoff_exists (i : Fin 4) (M m : ℕ) (hmM : m < M) :
    ∃ χ : Domain2D → ℝ, ∃ B : ℝ,
      ContDiff ℝ (↑(⊤ : ℕ∞)) χ ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      (∀ x ∈ (stripOv i m : Set Domain2D), χ x = 1) ∧
      (∀ x ∈ (unitSquare : Set Domain2D), x ∉ (stripOv i M : Set Domain2D) → χ x = 0) ∧
      0 ≤ B ∧ ∀ x, ‖_root_.gradient χ x‖ ≤ B := by
  by_cases hfull : ovLeft i M ≤ 0 ∧ 1 ≤ ovRight i M
  · refine ⟨fun _ ↦ 1, 0, contDiff_const, fun _ ↦ ⟨zero_le_one, le_rfl⟩,
      fun _ _ ↦ rfl, fun x hxO hxM ↦ ?_, le_rfl, fun x ↦ ?_⟩
    · exfalso; apply hxM
      rw [mem_unitSquare_iff] at hxO
      exact ⟨⟨hfull.1.trans_lt hxO.1, hxO.2.1.trans_le hfull.2⟩, ⟨hxO.2.2.1, hxO.2.2.2⟩⟩
    · have hg : _root_.gradient (fun _ : Domain2D ↦ (1 : ℝ)) x = 0 := by simp [_root_.gradient]
      rw [hg, norm_zero]
  · have ha_lt : (if ovLeft i M = 0 then (-1 : ℝ) else ovLeft i M) < ovLeft i m := by
      split_ifs with h0
      · have h0' : (0 : ℝ) ≤ ovLeft i m := le_max_left _ _
        linarith
      · have hpos : 0 < (((i : ℝ) - M) / 4) := by
          rcases le_or_gt (((i : ℝ) - M) / 4) 0 with hle | hgt
          · exact absurd (max_eq_left hle) h0
          · exact hgt
        have hmM_r : (m : ℝ) + 1 ≤ M := by exact_mod_cast hmM
        have hlt : ovLeft i M < (((i : ℝ) - m) / 4) := by
          dsimp [ovLeft]; rw [max_eq_right hpos.le]; linarith
        exact hlt.trans_le (le_max_right _ _)
    have hd_gt : ovRight i m < (if ovRight i M = 1 then (2 : ℝ) else ovRight i M) := by
      split_ifs with h1
      · have h1' : ovRight i m ≤ 1 := min_le_left _ _
        linarith
      · have hlt1 : (((i : ℝ) + M + 1) / 4) < 1 := by
          rcases le_or_gt 1 (((i : ℝ) + M + 1) / 4) with hle | hgt
          · exact absurd (min_eq_left hle) h1
          · exact hgt
        have hmM_r : (m : ℝ) + 1 ≤ M := by exact_mod_cast hmM
        have hlt : (((i : ℝ) + m + 1) / 4) < ovRight i M := by
          dsimp [ovRight]; rw [min_eq_right hlt1.le]; linarith
        exact (min_le_right _ _).trans_lt hlt
    have hK_sub : Icc (ovLeft i m) (ovRight i m) ⊆
        Ioo (if ovLeft i M = 0 then (-1 : ℝ) else ovLeft i M)
            (if ovRight i M = 1 then (2 : ℝ) else ovRight i M) :=
      fun t ht ↦ ⟨ha_lt.trans_le ht.1, ht.2.trans_lt hd_gt⟩
    obtain ⟨f, B, hf_cd, hf_rng, hf_one, _, hf_tsupp, hB_nn, _, hf_deriv⟩ :=
      isCompact_Icc.exists_contDiff_cutoff_with_bounds isOpen_Ioo hK_sub
    let p0 : Domain2D →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
    let χ : Domain2D → ℝ := fun x ↦ f (x 0)
    have hχ_eq : χ = f ∘ p0 := rfl
    refine ⟨χ, B, hχ_eq ▸ hf_cd.comp p0.contDiff,
      fun x ↦ hf_rng (mem_range_self (x 0)), fun x hx ↦ ?_, fun x hxO hxM ↦ ?_, hB_nn, fun x ↦ ?_⟩
    · exact interior_subset (hf_one ⟨hx.1.1.le, hx.1.2.le⟩)
    · rw [mem_unitSquare_iff] at hxO
      change f (x 0) = 0
      refine image_eq_zero_of_notMem_tsupport fun hxt ↦ ?_
      have hmem := hf_tsupp hxt
      apply hxM
      refine ⟨⟨?_, ?_⟩, hxO.2.2⟩
      · by_cases h0 : ovLeft i M = 0
        · rw [h0]; exact hxO.1
        · simp only [h0, ↓reduceIte] at hmem; exact hmem.1
      · by_cases h1 : ovRight i M = 1
        · rw [h1]; exact hxO.2.1
        · simp only [h1, ↓reduceIte] at hmem; exact hmem.2
    · have hfd : HasFDerivAt χ ((deriv f (x 0)) • p0) x := by
        have hdf := (hf_cd.differentiable (by simp) (x 0)).hasDerivAt
        have hcomp := hdf.comp_hasFDerivAt x p0.hasFDerivAt
        refine hcomp.congr_fderiv ?_
        ext v; simp [smul_eq_mul, p0]
      have hp0_norm : ‖p0‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound p0 zero_le_one fun v ↦ by
        simpa [p0, Real.norm_eq_abs] using PiLp.norm_apply_le v 0
      have hnorm_g : ‖_root_.gradient χ x‖ = |deriv f (x 0)| * ‖p0‖ := by
        rw [_root_.gradient, hfd.fderiv, LinearIsometryEquiv.norm_map, norm_smul, Real.norm_eq_abs]
      have hnorm_f : ‖_root_.gradient f (x 0)‖ = |deriv f (x 0)| := by
        rw [_root_.gradient,
          (hf_cd.differentiable (by simp) (x 0)).hasDerivAt.hasFDerivAt.fderiv,
          LinearIsometryEquiv.norm_map]
        apply le_antisymm
        · refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun t ↦ ?_
          simp [Real.norm_eq_abs, mul_comm]
        · rw [ContinuousLinearMap.norm_toSpanSingleton, Real.norm_eq_abs]
      calc
        ‖_root_.gradient χ x‖ = |deriv f (x 0)| * ‖p0‖ := hnorm_g
        _ ≤ |deriv f (x 0)| * 1 := mul_le_mul_of_nonneg_left hp0_norm (abs_nonneg _)
        _ = ‖_root_.gradient f (x 0)‖ := by rw [mul_one, hnorm_f]
        _ ≤ B := hf_deriv (x 0)

/-- Smooth oversampling cutoff function `χ_i^{M,m}` on the `4 × 1` strip mesh (`1` when `M > 3`). -/
def stripCutoffRaw (i : Fin 4) (M m : ℕ) (h : m < M) : Domain2D → ℝ :=
  if _hM : M ≤ 3 then (stripCutoff_exists i M m h).choose else fun _ ↦ 1

private def stripCutoffBound (i : Fin 4) (M m : ℕ) (h : m < M) : ℝ :=
  if _hM : M ≤ 3 then (stripCutoff_exists i M m h).choose_spec.choose else 0

/-- Uniform gradient bound `C_χ ≥ 1` across all nontrivial strip oversampling cutoffs (`M ≤ 3`). -/
def stripCutoffMaxBound : ℝ :=
  max 1 <| ∑ i : Fin 4, ∑ M : Fin 4, ∑ m : Fin 4,
    if h : (m : ℕ) < (M : ℕ) then stripCutoffBound i M m h else 0

private lemma stripCutoffBound_nonneg (i : Fin 4) (M m : ℕ) (h : m < M) :
    0 ≤ stripCutoffBound i M m h := by
  dsimp [stripCutoffBound]
  split_ifs
  · exact (stripCutoff_exists i M m h).choose_spec.choose_spec.2.2.2.2.1
  · exact le_rfl

private lemma stripCutoffBound_le_max (i : Fin 4) (M m : ℕ) (h : m < M) (_hM : M ≤ 3) :
    stripCutoffBound i M m h ≤ stripCutoffMaxBound := by
  let M' : Fin 4 := ⟨M, by omega⟩
  let m' : Fin 4 := ⟨m, by omega⟩
  let g (i0 M0 m0 : Fin 4) : ℝ :=
    if hlt : (m0 : ℕ) < (M0 : ℕ) then stripCutoffBound i0 M0 m0 hlt else 0
  have h1 : g i M' m' = stripCutoffBound i M m h := by
    dsimp [g]
    split_ifs with hlt
    · rfl
    · exact absurd h hlt
  have hgnn : ∀ i0 M0 m0 : Fin 4, 0 ≤ g i0 M0 m0 := fun i0 M0 m0 ↦ by
    dsimp [g]; split_ifs with hlt
    · exact stripCutoffBound_nonneg _ _ _ hlt
    · exact le_rfl
  have h2 : g i M' m' ≤ ∑ m0 : Fin 4, g i M' m0 :=
    Finset.single_le_sum (fun m0 _ ↦ hgnn i M' m0) (Finset.mem_univ m')
  have h3 : (∑ m0 : Fin 4, g i M' m0) ≤ ∑ M0 : Fin 4, ∑ m0 : Fin 4, g i M0 m0 :=
    Finset.single_le_sum (fun M0 _ ↦ Finset.sum_nonneg fun m0 _ ↦ hgnn i M0 m0)
      (Finset.mem_univ M')
  have h4 : (∑ M0 : Fin 4, ∑ m0 : Fin 4, g i M0 m0) ≤
      ∑ i0 : Fin 4, ∑ M0 : Fin 4, ∑ m0 : Fin 4, g i0 M0 m0 :=
    Finset.single_le_sum (fun i0 _ ↦ Finset.sum_nonneg fun M0 _ ↦
      Finset.sum_nonneg fun m0 _ ↦ hgnn i0 M0 m0) (Finset.mem_univ i)
  exact ((h1 ▸ h2).trans h3).trans (h4.trans (le_max_right _ _))

/-- The `4 × 1` strip `CoarseMeshHierarchy` (`H = 1/4`) on `unitSquare`. -/
def stripMesh (P : ConvectionDiffusionPDE) (hO : P.Omega = unitSquare) :
    CoarseMeshHierarchy P where
  numCoarse := 4
  meshSize := 1 / 4
  hmeshSize := by norm_num
  cell := stripCell
  hcell_le := fun r ↦ hO ▸ stripCell_le_unitSquare r
  hcell_disjoint := stripCell_disjoint
  hcell_cover := hO ▸ stripCell_cover
  oversample := stripOv
  oversampleCells := stripOvCells
  hoversample_zero := stripOv_zero
  hoversample_mono := @stripOv_mono
  hoversample_le := fun i k ↦ hO ▸ stripOv_le_unitSquare i k
  hoversample_union := stripOv_union
  overlapConst := 4
  hoverlap_pos := by norm_num
  hoverlap_card := fun k m ↦ by
    have hc : ((Finset.univ.filter fun i : Fin 4 ↦ m ∈ stripOvCells i (k + 1)).card : ℝ) ≤ 4 :=
      mod_cast (Finset.card_filter_le Finset.univ _).trans (by simp)
    have hk : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      nlinarith
    linarith
  cutoffGradConst := stripCutoffMaxBound
  hcutoffGrad_pos := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  cutoff := stripCutoffRaw
  hcutoff_smooth := fun i M m h ↦ by
    dsimp [stripCutoffRaw]
    split_ifs
    · exact (stripCutoff_exists i M m h).choose_spec.choose_spec.1
    · exact contDiff_const
  hcutoff_bounds := fun i M m h x ↦ by
    dsimp [stripCutoffRaw]
    split_ifs
    · exact (stripCutoff_exists i M m h).choose_spec.choose_spec.2.1 x
    · exact ⟨zero_le_one, le_rfl⟩
  hcutoff_one := fun i M m h x hx ↦ by
    dsimp [stripCutoffRaw]
    split_ifs
    · exact (stripCutoff_exists i M m h).choose_spec.choose_spec.2.2.1 x hx
    · rfl
  hcutoff_zero := fun i M m h x hxO hxM ↦ by
    dsimp [stripCutoffRaw]
    split_ifs with hM
    · exact (stripCutoff_exists i M m h).choose_spec.choose_spec.2.2.2.1 x (hO ▸ hxO) hxM
    · exfalso; apply hxM
      have hL : ovLeft i M ≤ 0 := by
        dsimp [ovLeft]; refine max_le le_rfl ?_
        have : (i : ℝ) ≤ 3 := by exact_mod_cast Nat.le_pred_of_lt i.isLt
        have : (4 : ℝ) ≤ M := by exact_mod_cast Nat.succ_le_of_lt (not_le.mp hM)
        linarith
      have hR : 1 ≤ ovRight i M := by
        dsimp [ovRight]; refine le_min le_rfl ?_
        have : (4 : ℝ) ≤ M := by exact_mod_cast Nat.succ_le_of_lt (not_le.mp hM)
        have : (0 : ℝ) ≤ i := Nat.cast_nonneg _
        linarith
      have hO' : x ∈ (unitSquare : Set Domain2D) := hO ▸ hxO
      rw [mem_unitSquare_iff] at hO'
      exact ⟨⟨hL.trans_lt hO'.1, hO'.2.1.trans_le hR⟩, hO'.2.2⟩
  hcutoff_grad := fun i M m h x _ ↦ by
    dsimp [stripCutoffRaw]
    split_ifs with hM
    · have hb := (stripCutoff_exists i M m h).choose_spec.choose_spec.2.2.2.2.2 x
      have hbm : (stripCutoff_exists i M m h).choose_spec.choose ≤ stripCutoffMaxBound := by
        simpa [stripCutoffBound, hM] using stripCutoffBound_le_max i M m h hM
      have hH : (1 / 4 : ℝ)⁻¹ = 4 := by norm_num
      have hnn : 0 ≤ stripCutoffMaxBound := le_trans zero_le_one (le_max_left _ _)
      rw [hH]
      have h4 : stripCutoffMaxBound ≤ stripCutoffMaxBound * 4 := by linarith
      exact hb.trans (hbm.trans h4)
    · have hg : _root_.gradient (fun _ : Domain2D ↦ (1 : ℝ)) x = 0 := by simp [_root_.gradient]
      rw [hg, norm_zero]
      have hnn : 0 ≤ stripCutoffMaxBound := le_trans zero_le_one (le_max_left _ _)
      positivity

lemma stripMesh_numCoarse (P : ConvectionDiffusionPDE) (hO : P.Omega = unitSquare) :
    (stripMesh P hO).numCoarse = 4 := by rfl

lemma stripMesh_meshSize (P : ConvectionDiffusionPDE) (hO : P.Omega = unitSquare) :
    (stripMesh P hO).meshSize = 1 / 4 := by rfl

lemma stripMesh_oversample_apply (P : ConvectionDiffusionPDE) (hO : P.Omega = unitSquare)
    (i : Fin 4) (m : ℕ) :
    (stripMesh P hO).oversample (Fin.cast (stripMesh_numCoarse P hO).symm i) m =
      stripOv i m := by rfl

lemma stripCutoffMaxBound_pos : 0 < stripCutoffMaxBound :=
  (stripMesh ⟨unitSquare, fun _ ↦ 1, fun _ ↦ unitE0, 1, 1, 1, 1, 1,
    aestronglyMeasurable_const, le_rfl, fun _ _ ↦ ⟨le_rfl, le_rfl⟩,
    aestronglyMeasurable_const, le_rfl, fun _ _ ↦ ⟨norm_unitE0.ge, norm_unitE0.le⟩,
    unitE0_div_free, zero_lt_one, unitSquare_poincare⟩ rfl).hcutoffGrad_pos

lemma stripCutoff_smooth (i : Fin 4) (M m : ℕ) (h : m < M) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (stripCutoffRaw i M m h) :=
  (stripMesh ⟨unitSquare, fun _ ↦ 1, fun _ ↦ unitE0, 1, 1, 1, 1, 1,
    aestronglyMeasurable_const, le_rfl, fun _ _ ↦ ⟨le_rfl, le_rfl⟩,
    aestronglyMeasurable_const, le_rfl, fun _ _ ↦ ⟨norm_unitE0.ge, norm_unitE0.le⟩,
    unitE0_div_free, zero_lt_one, unitSquare_poincare⟩ rfl).hcutoff_smooth i M m h

lemma stripCutoff_bounds (i : Fin 4) (M m : ℕ) (h : m < M) (x : Domain2D) :
    0 ≤ stripCutoffRaw i M m h x ∧ stripCutoffRaw i M m h x ≤ 1 :=
  (stripMesh ⟨unitSquare, fun _ ↦ 1, fun _ ↦ unitE0, 1, 1, 1, 1, 1,
    aestronglyMeasurable_const, le_rfl, fun _ _ ↦ ⟨le_rfl, le_rfl⟩,
    aestronglyMeasurable_const, le_rfl, fun _ _ ↦ ⟨norm_unitE0.ge, norm_unitE0.le⟩,
    unitE0_div_free, zero_lt_one, unitSquare_poincare⟩ rfl).hcutoff_bounds i M m h x

lemma stripCutoff_one (i : Fin 4) (M m : ℕ) (h : m < M) (x : Domain2D)
    (hx : x ∈ (stripOv i m : Set Domain2D)) : stripCutoffRaw i M m h x = 1 :=
  (stripMesh ⟨unitSquare, fun _ ↦ 1, fun _ ↦ unitE0, 1, 1, 1, 1, 1,
    aestronglyMeasurable_const, le_rfl, fun _ _ ↦ ⟨le_rfl, le_rfl⟩,
    aestronglyMeasurable_const, le_rfl, fun _ _ ↦ ⟨norm_unitE0.ge, norm_unitE0.le⟩,
    unitE0_div_free, zero_lt_one, unitSquare_poincare⟩ rfl).hcutoff_one i M m h x hx

lemma stripCutoff_zero (i : Fin 4) (M m : ℕ) (h : m < M) (x : Domain2D)
    (hxO : x ∈ (unitSquare : Set Domain2D)) (hxM : x ∉ (stripOv i M : Set Domain2D)) :
    stripCutoffRaw i M m h x = 0 :=
  (stripMesh ⟨unitSquare, fun _ ↦ 1, fun _ ↦ unitE0, 1, 1, 1, 1, 1,
    aestronglyMeasurable_const, le_rfl, fun _ _ ↦ ⟨le_rfl, le_rfl⟩,
    aestronglyMeasurable_const, le_rfl, fun _ _ ↦ ⟨norm_unitE0.ge, norm_unitE0.le⟩,
    unitE0_div_free, zero_lt_one, unitSquare_poincare⟩ rfl).hcutoff_zero i M m h x hxO hxM

lemma stripCutoff_grad (i : Fin 4) (M m : ℕ) (h : m < M) (x : Domain2D)
    (hx : x ∈ (unitSquare : Set Domain2D)) :
    ‖_root_.gradient (stripCutoffRaw i M m h) x‖ ≤ stripCutoffMaxBound * (1 / 4 : ℝ)⁻¹ :=
  (stripMesh ⟨unitSquare, fun _ ↦ 1, fun _ ↦ unitE0, 1, 1, 1, 1, 1,
    aestronglyMeasurable_const, le_rfl, fun _ _ ↦ ⟨le_rfl, le_rfl⟩,
    aestronglyMeasurable_const, le_rfl, fun _ _ ↦ ⟨norm_unitE0.ge, norm_unitE0.le⟩,
    unitE0_div_free, zero_lt_one, unitSquare_poincare⟩ rfl).hcutoff_grad i M m h x hx

end StripPartition

end Papers.arxiv_2203_16035
