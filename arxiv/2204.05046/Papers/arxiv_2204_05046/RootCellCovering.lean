module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reuben Wheeler, "Root structures of
   polynomials with sparse exponents", arXiv:2204.05046, https://arxiv.org/abs/2204.05046.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Connected.Basic
public import Papers.arxiv_2204_05046.SparsePolyDefs
public import Papers.arxiv_2204_05046.TierStratification

import Mathlib.Analysis.Normed.Module.Connected
import Papers.arxiv_2204_05046.SingleTierClustering

/-!
# Sequential Error Parameters and Root Cell Covering

Sequential error parameters, arithmetic means of finite root clusters, and the strongly
separated root cell covering lemma of Section 7 of `arXiv:2204.05046`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2204_05046

open Finset Polynomial

section SeqErrParameters

/-- Sequential error parameters `ε_j = ε_f ^ (1 / L ^ j)`. -/
noncomputable def seqErrParam (L : ℕ) (ε_f : ℝ) (j : ℕ) : ℝ :=
  ε_f ^ ((1 : ℝ) / ((L : ℝ) ^ j))

theorem seqErrParam_def (L : ℕ) (ε_f : ℝ) (j : ℕ) :
    seqErrParam L ε_f j = ε_f ^ ((1 : ℝ) / ((L : ℝ) ^ j)) := by rfl

@[simp] theorem seqErrParam_zero (L : ℕ) (ε_f : ℝ) : seqErrParam L ε_f 0 = ε_f := by
  simp [seqErrParam_def]

theorem seqErrParam_one (L : ℕ) (ε_f : ℝ) :
    seqErrParam L ε_f 1 = ε_f ^ ((1 : ℝ) / (L : ℝ)) := by simp [seqErrParam_def]

theorem seqErrParam_pos (L : ℕ) {ε_f : ℝ} (hε : 0 < ε_f) (j : ℕ) :
    0 < seqErrParam L ε_f j := Real.rpow_pos_of_pos hε _

theorem seqErrParam_lt_one {L : ℕ} (hL : 1 ≤ L) {ε_f : ℝ} (hε0 : 0 < ε_f) (hε1 : ε_f < 1)
    (j : ℕ) : seqErrParam L ε_f j < 1 := by
  rw [seqErrParam_def]
  exact Real.rpow_lt_one hε0.le hε1 (by have : (0 : ℝ) < L := Nat.cast_pos.mpr hL; positivity)

theorem seqErrParam_succ_pow {L : ℕ} (hL : 1 ≤ L) {ε_f : ℝ} (hε0 : 0 ≤ ε_f) (j : ℕ) :
    (seqErrParam L ε_f (j + 1)) ^ L = seqErrParam L ε_f j := by
  rw [seqErrParam_def, seqErrParam_def, ← Real.rpow_natCast, ← Real.rpow_mul hε0]
  congr 1; have hLp : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [pow_succ]; field_simp [hLp]

theorem seqErrParam_of_pow {L : ℕ} (hL : 1 ≤ L) {δ : ℝ} (hδ : 0 ≤ δ) {m j : ℕ} (hjm : j ≤ m) :
    seqErrParam L (δ ^ (L ^ m)) j = δ ^ (L ^ (m - j)) := by
  rw [seqErrParam_def, ← Real.rpow_natCast δ (L ^ m), ← Real.rpow_mul hδ,
    ← Real.rpow_natCast δ (L ^ (m - j))]
  congr 1; push_cast
  have hLp : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  conv_lhs => rw [show m = (m - j) + j by omega, pow_add]
  field_simp [hLp]

theorem seqErrParam_monotone {L : ℕ} (hL : 1 ≤ L) {ε_f : ℝ} (hε0 : 0 < ε_f) (hε1 : ε_f ≤ 1) :
    Monotone (seqErrParam L ε_f) := fun a b hab ↦ by
  rw [seqErrParam_def, seqErrParam_def]
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hLp : (0 : ℝ) < L := by positivity
  exact Real.rpow_le_rpow_of_exponent_ge hε0 hε1
    (one_div_le_one_div_of_le (pow_pos hLp a) (pow_le_pow_right₀ hL1 hab))

/-- Ratio separation for sequential error parameters: for `L ≥ 2`, `0 < ε_f < 1`, `j ≤ m`,
`ε_j / ε_{j+1} = ε_{j+1}^{L - 1} ≤ ε_{m+1}`. -/
theorem seqErrParam_div_succ_le {L : ℕ} (hL : 2 ≤ L) {ε_f : ℝ} (hε0 : 0 < ε_f) (hε1 : ε_f < 1)
    {j m : ℕ} (hjm : j ≤ m) :
    seqErrParam L ε_f j / seqErrParam L ε_f (j + 1) ≤ seqErrParam L ε_f (m + 1) := by
  have hpos := seqErrParam_pos L hε0 (j + 1)
  have hlt1 := seqErrParam_lt_one (by omega : 1 ≤ L) hε0 hε1 (j + 1)
  have hpow' : (seqErrParam L ε_f (j + 1)) ^ ((L - 1) + 1) = seqErrParam L ε_f j := by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ L)]
    exact seqErrParam_succ_pow (by omega : 1 ≤ L) hε0.le j
  have hdiv : seqErrParam L ε_f j / seqErrParam L ε_f (j + 1) =
      (seqErrParam L ε_f (j + 1)) ^ (L - 1) := by
    rw [← hpow', pow_succ, mul_div_cancel_right₀ _ hpos.ne']
  rw [hdiv]
  exact ((pow_le_pow_of_le_one hpos.le hlt1.le (by omega : 1 ≤ L - 1)).trans_eq (pow_one _)).trans
    (seqErrParam_monotone (by omega) hε0 hε1.le (Nat.add_le_add_right hjm 1))

/-- Arithmetic mean `A(W) = (1 / |W|) ∑_{i ∈ W} z i` of a finite root cluster. -/
noncomputable def arithMean {ι : Type*} (W : Finset ι) (z : ι → ℂ) : ℂ :=
  ((W.card : ℂ)⁻¹) * ∑ i ∈ W, z i

theorem arithMean_def {ι : Type*} (W : Finset ι) (z : ι → ℂ) :
    arithMean W z = ((W.card : ℂ)⁻¹) * ∑ i ∈ W, z i := by rfl

@[simp] theorem arithMean_singleton {ι : Type*} (i : ι) (z : ι → ℂ) :
    arithMean ({i} : Finset ι) z = z i := by simp [arithMean_def]

theorem arithMean_insert_sub {ι : Type*} [DecidableEq ι] {W : Finset ι} {x : ι} (hx : x ∉ W)
    (hne : W.Nonempty) (z : ι → ℂ) :
    arithMean (insert x W) z - arithMean W z =
      ((W.card + 1 : ℂ)⁻¹) * (z x - arithMean W z) ∧
    z x - arithMean (insert x W) z =
      ((W.card : ℂ) / (W.card + 1 : ℂ)) * (z x - arithMean W z) := by
  have hc0 : (W.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hne).ne'
  have hc1 : ((W.card : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero W.card
  simp only [arithMean_def, Finset.card_insert_of_notMem hx, Finset.sum_insert hx, Nat.cast_add,
    Nat.cast_one]
  constructor <;> (field_simp [hc0, hc1]; ring)

end SeqErrParameters

section RootCellCovering

/-- A cell in a root cell covering. -/
structure RootCell (s K : ℕ) where
  /-- Tier index containing all roots in this cell. -/
  tier : Fin s
  /-- Root indices belonging to this cell. -/
  rootIdxs : Finset (Fin K)
  /-- Center of the open ball cell (arithmetic mean of the cell's roots). -/
  center : ℂ
  /-- Radius of the open ball cell. -/
  radius : ℝ

/-- The open ball `B(center, radius)` of a root cell. -/
noncomputable def RootCell.ball {s K : ℕ} (B : RootCell s K) : Set ℂ :=
  Metric.ball B.center B.radius

theorem RootCell.ball_def {s K : ℕ} (B : RootCell s K) :
    B.ball = Metric.ball B.center B.radius := by rfl

@[simp] theorem RootCell.mem_ball_iff {s K : ℕ} (B : RootCell s K) (w : ℂ) :
    w ∈ B.ball ↔ dist w B.center < B.radius := by simp [RootCell.ball_def]

/-- Union `N(R) = ⋃ B ∈ cells, B.ball` of a finite family of root cells. -/
noncomputable def rootCovering {s K : ℕ} (cells : Finset (RootCell s K)) : Set ℂ :=
  ⋃ B ∈ cells, B.ball

theorem rootCovering_def {s K : ℕ} (cells : Finset (RootCell s K)) :
    rootCovering cells = ⋃ B ∈ cells, B.ball := by rfl

@[simp] theorem mem_rootCovering_iff {s K : ℕ} (cells : Finset (RootCell s K)) (w : ℂ) :
    w ∈ rootCovering cells ↔ ∃ B ∈ cells, w ∈ B.ball := by simp [rootCovering_def]

private lemma connectedComponentIn_rootCovering {s K : ℕ} (cells : Finset (RootCell s K))
    (hdisj : ∀ B₁ ∈ cells, ∀ B₂ ∈ cells, B₁ ≠ B₂ → Disjoint B₁.ball B₂.ball)
    {B : RootCell s K} (hB : B ∈ cells) {x : ℂ} (hx : x ∈ B.ball) :
    connectedComponentIn (rootCovering cells) x = B.ball := by
  classical
  refine Set.Subset.antisymm ?_
    (Metric.isPreconnected_ball.subset_connectedComponentIn hx fun y hy ↦
      (mem_rootCovering_iff cells y).mpr ⟨B, hB, hy⟩)
  let U : Set ℂ := B.ball
  let V : Set ℂ := ⋃ B' ∈ cells.erase B, B'.ball
  have hUV : rootCovering cells ⊆ U ∪ V := fun y hy ↦ by
    obtain ⟨B', hB', hyB'⟩ := (mem_rootCovering_iff cells y).mp hy
    by_cases hEq : B' = B
    · exact Or.inl (by dsimp [U]; rwa [← hEq])
    · exact Or.inr (Set.mem_biUnion (Finset.mem_erase.mpr ⟨hEq, hB'⟩) hyB')
  have hUV_disj : U ∩ V = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun y ⟨hyU, hyV⟩ ↦ by
    obtain ⟨B', hB', hyB'⟩ := Set.mem_iUnion₂.mp hyV
    exact Set.disjoint_left.mp (hdisj B hB B' (Finset.mem_erase.mp hB').2
      (Ne.symm (Finset.mem_erase.mp hB').1)) hyU hyB'
  have hconn := isPreconnected_connectedComponentIn (F := rootCovering cells) (x := x)
  have hnoV : ¬ (connectedComponentIn (rootCovering cells) x ∩ V).Nonempty := fun hneV ↦ by
    have hneU : (connectedComponentIn (rootCovering cells) x ∩ U).Nonempty :=
      ⟨x, mem_connectedComponentIn ((mem_rootCovering_iff cells x).mpr ⟨B, hB, hx⟩), hx⟩
    obtain ⟨y, _, hyUV⟩ :=
      hconn U V Metric.isOpen_ball (isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball)
      ((connectedComponentIn_subset _ _).trans hUV) hneU hneV
    rw [hUV_disj] at hyUV; exact hyUV
  intro y hy
  rcases hUV (connectedComponentIn_subset _ _ hy) with hyU | hyV
  · exact hyU
  · exact (hnoV ⟨y, hy, hyV⟩).elim

private noncomputable def growCell {K : ℕ} (T : Finset (Fin K)) (z : Fin K → ℂ) (h : ℝ)
    (ε : ℕ → ℝ) : ℕ → Finset (Fin K) → Finset (Fin K)
  | 0, W => W
  | fuel + 1, W =>
    if hex : ∃ i ∈ T \ W, ‖z i - arithMean W z‖ < ε (W.card + 1) * h then
      growCell T z h ε fuel (insert (Classical.choose hex) W)
    else W

private lemma growCell_spec {K : ℕ} {T : Finset (Fin K)} {z : Fin K → ℂ} {h ε_c : ℝ}
    (hh : 0 < h) {L_max : ℕ} {ε : ℕ → ℝ}
    (hε_pos : ∀ j, 0 < ε j)
    (hε_step : ∀ b, 2 ≤ b → b ≤ L_max → ε b ≤ (1 / 2 : ℝ) * ε (b + 1))
    (hε_coarse : 2 * ε (L_max + 1) ≤ ε_c)
    (hclust : ∀ i₀ ∈ T, (T.filter fun i ↦ dist (z i) (z i₀) < ε_c * h).card ≤ L_max) :
    ∀ (fuel : ℕ) (W : Finset (Fin K)), W ⊆ T → W.Nonempty → W.card ≤ L_max →
      L_max ≤ W.card + fuel →
      (∀ i ∈ W, ‖z i - arithMean W z‖ ≤ (((W.card : ℝ) - 1) / (W.card : ℝ)) * ε W.card * h) →
      let W' := growCell T z h ε fuel W
      W ⊆ W' ∧ W' ⊆ T ∧ 1 ≤ W'.card ∧ W'.card ≤ L_max ∧
      (∀ i ∈ W', ‖z i - arithMean W' z‖ ≤ (((W'.card : ℝ) - 1) / (W'.card : ℝ)) * ε W'.card * h) ∧
      (∀ i ∈ T \ W', ε (W'.card + 1) * h ≤ ‖z i - arithMean W' z‖) := by
  classical
  intro fuel
  induction fuel with
  | zero =>
    intro W hWT hWne hWle hfuel hrad; dsimp only [growCell]
    have hcard_eq : W.card = L_max := by omega
    refine ⟨Subset.rfl, hWT, Finset.card_pos.mpr hWne, hWle, hrad, fun x hx ↦ ?_⟩
    by_contra hlt; push Not at hlt
    obtain ⟨hxT, hxW⟩ := Finset.mem_sdiff.mp hx
    let W1 := insert x W
    have hW1_card : W1.card = L_max + 1 := by rw [Finset.card_insert_of_notMem hxW, hcard_eq]
    have hW1_rad : ∀ i ∈ W1, ‖z i - arithMean W1 z‖ < ε (L_max + 1) * h := fun i hi ↦ by
      obtain ⟨hdiff, hx_diff⟩ := arithMean_insert_sub hxW hWne z
      have hb_pos : (0 : ℝ) < (W.card : ℝ) + 1 := by positivity
      rcases Finset.mem_insert.mp hi with rfl | hiW
      · dsimp [W1]; rw [hx_diff, norm_mul, norm_div, Complex.norm_natCast, show ‖(W.card : ℂ) + 1‖ =
          (W.card : ℝ) + 1 by exact_mod_cast Complex.norm_natCast (W.card + 1)]
        have hlt1 : (W.card : ℝ) / ((W.card : ℝ) + 1) < 1 := (div_lt_one hb_pos).mpr (by linarith)
        calc ((W.card : ℝ) / ((W.card : ℝ) + 1)) * ‖z i - arithMean W z‖
            < 1 * (ε (W.card + 1) * h) := mul_lt_mul' hlt1.le hlt (norm_nonneg _) zero_lt_one
          _ = ε (L_max + 1) * h := by rw [one_mul, hcard_eq]
      · have htri : ‖z i - arithMean W1 z‖ ≤
            ‖z i - arithMean W z‖ + ‖arithMean W1 z - arithMean W z‖ := by
          have := norm_sub_le (z i - arithMean W z) (arithMean W1 z - arithMean W z)
          rwa [show (z i - arithMean W z) - (arithMean W1 z - arithMean W z) =
            z i - arithMean W1 z by ring] at this
        have hstep_bd : ‖arithMean W1 z - arithMean W z‖ <
            (1 / ((W.card : ℝ) + 1)) * (ε (L_max + 1) * h) := by
          dsimp [W1]; rw [hdiff, norm_mul, norm_inv, show ‖(W.card : ℂ) + 1‖ = (W.card : ℝ) + 1 by
            exact_mod_cast Complex.norm_natCast (W.card + 1), ← one_div, ← hcard_eq]
          exact mul_lt_mul_of_pos_left hlt (by positivity)
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt (Finset.card_pos.mpr hWne)) with h1 | hge2
        · have hrad0 : ‖z i - arithMean W z‖ ≤ 0 := by simpa [← h1] using hrad i hiW
          have hinv_le1 : 1 / ((W.card : ℝ) + 1) ≤ 1 := by rw [div_le_one hb_pos]; linarith
          linarith [mul_le_mul_of_nonneg_right hinv_le1 (mul_nonneg (hε_pos (L_max + 1)).le hh.le)]
        · have hhalf := hε_step W.card hge2 hWle
          have hW_pos : (0 : ℝ) < (W.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hWne)
          have hfrac : (((W.card : ℝ) - 1) / (W.card : ℝ)) * ε W.card ≤
              ((W.card : ℝ) / ((W.card : ℝ) + 1)) * ε (W.card + 1) := by
            have h1 : (((W.card : ℝ) - 1) / (W.card : ℝ)) ≤ 1 :=
              (div_le_one hW_pos).mpr (by linarith)
            have h2 : (1 / 2 : ℝ) ≤ (W.card : ℝ) / ((W.card : ℝ) + 1) := by
              rw [div_le_div_iff₀ (by norm_num) hb_pos]
              have : (2 : ℝ) ≤ (W.card : ℝ) := by exact_mod_cast hge2
              linarith
            calc (((W.card : ℝ) - 1) / (W.card : ℝ)) * ε W.card
                ≤ 1 * ((1 / 2 : ℝ) * ε (W.card + 1)) :=
                  mul_le_mul h1 hhalf (hε_pos _).le zero_le_one
              _ ≤ ((W.card : ℝ) / ((W.card : ℝ) + 1)) * ε (W.card + 1) := by
                  rw [one_mul]; exact mul_le_mul_of_nonneg_right h2 (hε_pos _).le
          have hfirst := (hrad i hiW).trans (mul_le_mul_of_nonneg_right hfrac hh.le)
          rw [hcard_eq] at hfirst
          have hsum_eq : ((L_max : ℝ) / ((L_max : ℝ) + 1)) * (ε (L_max + 1) * h) +
              (1 / ((L_max : ℝ) + 1)) * (ε (L_max + 1) * h) = ε (L_max + 1) * h := by
            have hLp : (0 : ℝ) < (L_max : ℝ) + 1 := by positivity
            field_simp [hLp.ne']
          rw [hcard_eq] at hstep_bd; linarith
    obtain ⟨i₀, hi₀⟩ := hWne
    have hsub_flt : W1 ⊆ T.filter fun i ↦ dist (z i) (z i₀) < ε_c * h := fun i hi ↦ by
      refine Finset.mem_filter.mpr ⟨Finset.insert_subset_iff.mpr ⟨hxT, hWT⟩ hi, ?_⟩
      have hd1 := hW1_rad i hi
      have hd2 := hW1_rad i₀ (Finset.mem_insert_of_mem hi₀)
      calc dist (z i) (z i₀) ≤ dist (z i) (arithMean W1 z) + dist (arithMean W1 z) (z i₀) :=
            dist_triangle _ _ _
        _ = ‖z i - arithMean W1 z‖ + ‖z i₀ - arithMean W1 z‖ := by
            rw [dist_comm (arithMean W1 z), dist_eq_norm, dist_eq_norm]
        _ < 2 * ε (L_max + 1) * h := by linarith
        _ ≤ ε_c * h := mul_le_mul_of_nonneg_right hε_coarse hh.le
    have := (Finset.card_le_card hsub_flt).trans (hclust i₀ (hWT hi₀)); omega
  | succ fuel ih =>
    intro W hWT hWne hWle hfuel hrad
    simp only [growCell]
    split_ifs with hex
    · let x := Classical.choose hex
      obtain ⟨hx_mem, hx_lt⟩ := Classical.choose_spec hex
      obtain ⟨hxT, hxW⟩ := Finset.mem_sdiff.mp hx_mem
      let W1 := insert x W
      have hW1_T : W1 ⊆ T := Finset.insert_subset_iff.mpr ⟨hxT, hWT⟩
      have hW1_card : W1.card = W.card + 1 := Finset.card_insert_of_notMem hxW
      have hW1_rad : ∀ i ∈ W1,
          ‖z i - arithMean W1 z‖ ≤ (((W1.card : ℝ) - 1) / (W1.card : ℝ)) * ε W1.card * h := by
        intro i hi
        obtain ⟨hdiff, hx_diff⟩ := arithMean_insert_sub hxW hWne z
        have hb_pos : (0 : ℝ) < (W.card : ℝ) + 1 := by positivity
        rw [hW1_card, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
        rcases Finset.mem_insert.mp hi with rfl | hiW
        · dsimp [W1]; rw [hx_diff, norm_mul, norm_div, Complex.norm_natCast, show ‖(W.card : ℂ) +
          1‖ =
            (W.card : ℝ) + 1 by exact_mod_cast Complex.norm_natCast (W.card + 1), mul_assoc]
          exact mul_le_mul_of_nonneg_left hx_lt.le (by positivity)
        · have htri : ‖z i - arithMean W1 z‖ ≤
              ‖z i - arithMean W z‖ + ‖arithMean W1 z - arithMean W z‖ := by
            have := norm_sub_le (z i - arithMean W z) (arithMean W1 z - arithMean W z)
            rwa [show (z i - arithMean W z) - (arithMean W1 z - arithMean W z) =
              z i - arithMean W1 z by ring] at this
          have hstep_bd : ‖arithMean W1 z - arithMean W z‖ ≤
              (1 / ((W.card : ℝ) + 1)) * (ε (W.card + 1) * h) := by
            dsimp [W1]; rw [hdiff, norm_mul, norm_inv, show ‖(W.card : ℂ) + 1‖ = (W.card : ℝ) + 1 by
              exact_mod_cast Complex.norm_natCast (W.card + 1), ← one_div]
            exact mul_le_mul_of_nonneg_left hx_lt.le (by positivity)
          rcases eq_or_lt_of_le (Nat.succ_le_of_lt (Finset.card_pos.mpr hWne)) with h1 | hge2
          · have hrad0 : ‖z i - arithMean W z‖ ≤ 0 := by simpa [← h1] using hrad i hiW
            have : (W.card : ℝ) = 1 := by exact_mod_cast h1.symm
            rw [this] at hstep_bd ⊢; linarith
          · have hhalf := hε_step W.card hge2 hWle
            have hW2 : (2 : ℝ) ≤ (W.card : ℝ) := by exact_mod_cast hge2
            have hfrac : (((W.card : ℝ) - 1) / (W.card : ℝ)) * ε W.card ≤
                (((W.card : ℝ) - 1) / ((W.card : ℝ) + 1)) * ε (W.card + 1) := by
              have hratio : (1 / 2 : ℝ) ≤ (W.card : ℝ) / ((W.card : ℝ) + 1) := by
                rw [div_le_div_iff₀ (by norm_num) hb_pos]; linarith
              have hbw : (W.card : ℝ) ≠ 0 := by linarith
              have hq_nn : 0 ≤ ((W.card : ℝ) - 1) / (W.card : ℝ) :=
                div_nonneg (by linarith) (by linarith)
              calc (((W.card : ℝ) - 1) / (W.card : ℝ)) * ε W.card
                  ≤ (((W.card : ℝ) - 1) / (W.card : ℝ)) * ((1 / 2 : ℝ) * ε (W.card + 1)) :=
                    mul_le_mul_of_nonneg_left hhalf hq_nn
                _ ≤ (((W.card : ℝ) - 1) / (W.card : ℝ)) *
                      (((W.card : ℝ) / ((W.card : ℝ) + 1)) * ε (W.card + 1)) :=
                    mul_le_mul_of_nonneg_left
                      (mul_le_mul_of_nonneg_right hratio (hε_pos _).le) hq_nn
                _ = (((W.card : ℝ) - 1) / ((W.card : ℝ) + 1)) * ε (W.card + 1) := by
                    field_simp [hbw, hb_pos.ne']
            have hfirst := (hrad i hiW).trans (mul_le_mul_of_nonneg_right hfrac hh.le)
            have hsum_eq : (((W.card : ℝ) - 1) / ((W.card : ℝ) + 1)) * ε (W.card + 1) * h +
                (1 / ((W.card : ℝ) + 1)) * (ε (W.card + 1) * h) =
                ((W.card : ℝ) / ((W.card : ℝ) + 1)) * ε (W.card + 1) * h := by
              field_simp [hb_pos.ne']; ring
            linarith
      have hW1_le : W1.card ≤ L_max := by
        by_contra hgt; push Not at hgt
        have hW1_eq : W1.card = L_max + 1 := by omega
        obtain ⟨i₀, hi₀⟩ := hWne
        have hsub_flt : W1 ⊆ T.filter fun i ↦ dist (z i) (z i₀) < ε_c * h := fun i hi ↦ by
          refine Finset.mem_filter.mpr ⟨hW1_T hi, ?_⟩
          have hd : ∀ a ∈ W1, ‖z a - arithMean W1 z‖ < ε (L_max + 1) * h := fun a ha ↦ by
            have h1 := hW1_rad a ha; rw [hW1_eq] at h1
            have hlt1 : (((L_max + 1 : ℕ) : ℝ) - 1) / ((L_max + 1 : ℕ) : ℝ) < 1 :=
              (div_lt_one (by positivity)).mpr (by linarith)
            exact h1.trans_lt (by
              have := mul_lt_mul_of_pos_right hlt1 (mul_pos (hε_pos (L_max + 1)) hh); linarith)
          have hd1 := hd i hi; have hd2 := hd i₀ (Finset.mem_insert_of_mem hi₀)
          calc dist (z i) (z i₀) ≤ dist (z i) (arithMean W1 z) + dist (arithMean W1 z) (z i₀) :=
                dist_triangle _ _ _
            _ = ‖z i - arithMean W1 z‖ + ‖z i₀ - arithMean W1 z‖ := by
                rw [dist_comm (arithMean W1 z), dist_eq_norm, dist_eq_norm]
            _ < 2 * ε (L_max + 1) * h := by linarith
            _ ≤ ε_c * h := mul_le_mul_of_nonneg_right hε_coarse hh.le
        have := (Finset.card_le_card hsub_flt).trans (hclust i₀ (hWT hi₀)); omega
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
        ih W1 hW1_T (Finset.insert_nonempty x W) hW1_le (by omega) hW1_rad
      exact ⟨(Finset.subset_insert x W).trans h1, h2, h3, h4, h5, h6⟩
    · push Not at hex
      exact ⟨Subset.rfl, hWT, Finset.card_pos.mpr hWne, hWle, hrad, hex⟩

/-- Root cell covering lemma: constructs a finite strongly separated covering of all roots by
open balls of radius `seqErrParam L ε_f m * tierRefHeight k z l r` centered at arithmetic means. -/
theorem rootCellCovering {L s : ℕ} (hL : 1 ≤ L) {k : Fin (L + 1) → ℕ}
    (hk0 : k 0 = 0) {z : Fin (k (Fin.last L)) → ℂ} {l : Fin s → ℕ} {M_in M_sep ε_c ε_f : ℝ}
    (hreg : IsTierRegime k z l M_in M_sep) (hsep : 8 * M_in ≤ M_sep)
    (hh_pos : ∀ r : Fin s, 0 < tierRefHeight k z l r)
    (hεc : 0 < ε_c) (hεf0 : 0 < ε_f) (hεf1 : ε_f < 1)
    (hε_coarse : seqErrParam L ε_f (L + 1) ≤ min (ε_c / 3) (1 / (8 * M_in)))
    (hε_sep : 2 ≤ L → seqErrParam L ε_f (L + 1) ≤ 1 / (4 * (L : ℝ) + 4))
    (hclust : ∀ r : Fin s, ∀ i₀ ∈ tierRootIdxSet k l r,
      ((tierRootIdxSet k l r).filter fun i ↦
        dist (z i) (z i₀) < ε_c * tierRefHeight k z l r).card ≤ l r) :
    ∃ cells : Finset (RootCell s (k (Fin.last L))),
      (∀ B ∈ cells, B.rootIdxs ⊆ tierRootIdxSet k l B.tier ∧
        1 ≤ B.rootIdxs.card ∧ B.rootIdxs.card ≤ l B.tier ∧ B.rootIdxs.card ≤ L ∧
        B.center = arithMean B.rootIdxs z ∧
        B.radius = seqErrParam L ε_f B.rootIdxs.card * tierRefHeight k z l B.tier ∧
        0 < B.radius ∧
        (∀ i ∈ B.rootIdxs,
          ‖z i - B.center‖ ≤
            (((B.rootIdxs.card : ℝ) - 1) / (B.rootIdxs.card : ℝ)) * B.radius)) ∧
      (∀ i : Fin (k (Fin.last L)), ∃! B ∈ cells, i ∈ B.rootIdxs) ∧
      (∀ B₁ ∈ cells, ∀ B₂ ∈ cells, B₁ ≠ B₂ → B₁.tier = B₂.tier →
        B₂.rootIdxs.card ≤ B₁.rootIdxs.card →
        (1 / 4 : ℝ) * seqErrParam L ε_f (B₁.rootIdxs.card + 1) * tierRefHeight k z l B₁.tier +
          B₁.radius + B₂.radius ≤ dist B₁.center B₂.center) ∧
      (∀ B₁ ∈ cells, ∀ B₂ ∈ cells, B₁ ≠ B₂ → B₁.tier < B₂.tier →
        (1 / (2 * M_in)) * tierRefHeight k z l B₁.tier + B₁.radius + B₂.radius ≤
          dist B₁.center B₂.center) ∧
      (∀ B₁ ∈ cells, ∀ B₂ ∈ cells, B₁ ≠ B₂ → Disjoint B₁.ball B₂.ball) ∧
      (∀ B ∈ cells, ∀ x ∈ B.ball, connectedComponentIn (rootCovering cells) x = B.ball) := by
  classical
  let ε := seqErrParam L ε_f
  have hε_pos : ∀ j, 0 < ε j := fun j ↦ seqErrParam_pos L hεf0 j
  have hε_mono : Monotone ε := seqErrParam_monotone hL hεf0 hεf1.le
  have hε_step : ∀ b, 2 ≤ b → b ≤ L → ε b ≤ (1 / 4 : ℝ) * ε (b + 1) := fun b hb2 hbL ↦ by
    have hL2 : 2 ≤ L := by omega
    have hL2r : (2 : ℝ) ≤ L := by exact_mod_cast hL2
    have hdiv := (seqErrParam_div_succ_le hL2 hεf0 hεf1 hbL).trans (hε_sep hL2)
    have hquarter : (1 : ℝ) / (4 * (L : ℝ) + 4) ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    exact (div_le_iff₀ (hε_pos (b + 1))).mp (hdiv.trans hquarter)
  have hterm : ∀ r : Fin s, ∀ i₀ ∈ tierRootIdxSet k l r,
      let W := growCell (tierRootIdxSet k l r) z (tierRefHeight k z l r) ε (l r) {i₀}
      i₀ ∈ W ∧ W ⊆ tierRootIdxSet k l r ∧ 1 ≤ W.card ∧ W.card ≤ l r ∧
      (∀ i ∈ W, ‖z i - arithMean W z‖ ≤ (((W.card : ℝ) - 1) / (W.card : ℝ)) * ε W.card *
        tierRefHeight k z l r) ∧
      (∀ i ∈ tierRootIdxSet k l r \ W,
        ε (W.card + 1) * tierRefHeight k z l r ≤ ‖z i - arithMean W z‖) := fun r i₀ hi₀ ↦ by
    have h1 := growCell_spec (hh_pos r) hε_pos
      (fun b hb2 hbl ↦ (hε_step b hb2 (hbl.trans (hreg.l_le r).2)).trans
        (mul_le_mul_of_nonneg_right (by norm_num) (hε_pos _).le))
      (by have hm := hε_mono (Nat.add_le_add_right (hreg.l_le r).2 1)
          have hc := hε_coarse.trans (min_le_left _ _); linarith)
      (hclust r) (l r) {i₀} (Finset.singleton_subset_iff.mpr hi₀) (Finset.singleton_nonempty i₀)
      (by simp [hreg.l_pos r]) (by simp) (by simp)
    exact ⟨h1.1 (Finset.mem_singleton_self i₀), h1.2⟩
  let allTerm : (r : Fin s) → Finset (Finset (Fin (k (Fin.last L)))) := fun r ↦
    (tierRootIdxSet k l r).image fun i₀ ↦
      growCell (tierRootIdxSet k l r) z (tierRefHeight k z l r) ε (l r) {i₀}
  let maxTerm : (r : Fin s) → Finset (Finset (Fin (k (Fin.last L)))) := fun r ↦
    (allTerm r).filter fun W ↦ ∀ W' ∈ allTerm r, W ⊆ W' → W' = W
  have hmax_spec : ∀ r : Fin s, ∀ W ∈ maxTerm r,
      W ⊆ tierRootIdxSet k l r ∧ 1 ≤ W.card ∧ W.card ≤ l r ∧
      (∀ i ∈ W, ‖z i - arithMean W z‖ ≤ (((W.card : ℝ) - 1) / (W.card : ℝ)) * ε W.card *
        tierRefHeight k z l r) ∧
      (∀ i ∈ tierRootIdxSet k l r \ W,
        ε (W.card + 1) * tierRefHeight k z l r ≤ ‖z i - arithMean W z‖) := fun r W hW ↦ by
    obtain ⟨i₀, hi₀, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hW).1
    exact (hterm r i₀ hi₀).2
  have hsep_same : ∀ (r : Fin s) (W₁ W₂ : Finset (Fin (k (Fin.last L)))),
      W₁ ∈ maxTerm r → W₂ ∈ maxTerm r → W₁ ≠ W₂ → W₂.card ≤ W₁.card →
      (1 / 4 : ℝ) * ε (W₁.card + 1) * tierRefHeight k z l r +
        ε W₁.card * tierRefHeight k z l r + ε W₂.card * tierRefHeight k z l r ≤
        dist (arithMean W₁ z) (arithMean W₂ z) := by
    intro r W₁ W₂ hW₁ hW₂ hne hcard
    by_contra hlt; push Not at hlt
    obtain ⟨hsub1, hc1_lo, hc1_hi, _, hterm1⟩ := hmax_spec r W₁ hW₁
    obtain ⟨hsub2, hc2_lo, _, hrad2, _⟩ := hmax_spec r W₂ hW₂
    have hsub21 : W₂ ⊆ W₁ := by
      intro i hi; by_contra hi1
      have hfar := hterm1 i (Finset.mem_sdiff.mpr ⟨hsub2 hi, hi1⟩)
      have htri : ‖z i - arithMean W₁ z‖ ≤
          ‖z i - arithMean W₂ z‖ + dist (arithMean W₁ z) (arithMean W₂ z) := by
        rw [dist_comm, dist_eq_norm]
        have := norm_add_le (z i - arithMean W₂ z) (arithMean W₂ z - arithMean W₁ z)
        rwa [sub_add_sub_cancel] at this
      have hc2_pos : (0 : ℝ) < (W₂.card : ℝ) := Nat.cast_pos.mpr hc2_lo
      have hrad2' : ‖z i - arithMean W₂ z‖ ≤ ε W₂.card * tierRefHeight k z l r :=
        (hrad2 i hi).trans <| mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (hε_pos _).le
          ((div_le_one hc2_pos).mpr (by linarith))) (hh_pos r).le
      rcases eq_or_lt_of_le hL with rfl | hL2
      · have hc1_eq : W₁.card = 1 := le_antisymm (hc1_hi.trans (hreg.l_le r).2) hc1_lo
        have hc2_eq : W₂.card = 1 := le_antisymm (by omega) hc2_lo
        obtain ⟨a₁, rfl⟩ := Finset.card_eq_one.mp hc1_eq
        obtain ⟨a₂, rfl⟩ := Finset.card_eq_one.mp hc2_eq
        simp only [Finset.mem_singleton] at hi hi1; subst hi
        have hlt_c : dist (z i) (z a₁) < ε_c * tierRefHeight k z l r := by
          rw [dist_comm]; simp only [arithMean_singleton, Finset.card_singleton] at hlt
          have h1 := hε_mono (show 1 ≤ 2 by omega)
          have h2 : ε 2 ≤ ε_c / 3 := hε_coarse.trans (min_le_left _ _)
          nlinarith [hh_pos r, hε_pos 1, hε_pos 2]
        have hpair : ({a₁, i} : Finset _) ⊆
            (tierRootIdxSet k l r).filter fun j ↦ dist (z j) (z a₁) < ε_c * tierRefHeight k z l r :=
          Finset.insert_subset_iff.mpr ⟨Finset.mem_filter.mpr ⟨hsub1 (Finset.mem_singleton_self _),
            by simpa using mul_pos hεc (hh_pos r)⟩,
            Finset.singleton_subset_iff.mpr
              (Finset.mem_filter.mpr ⟨hsub2 (Finset.mem_singleton_self _), hlt_c⟩)⟩
        have hcard2 := Finset.card_le_card hpair
        rw [Finset.card_pair (Ne.symm hi1)] at hcard2
        have := hclust r a₁ (hsub1 (Finset.mem_singleton_self _))
        have := (hreg.l_le r).2; omega
      · have h2le : ε W₂.card ≤ ε W₁.card := hε_mono hcard
        have hL2r : (2 : ℝ) ≤ L := by exact_mod_cast hL2
        have h1le : ε W₁.card ≤ (1 / 4 : ℝ) * ε (W₁.card + 1) := by
          have hdiv := (seqErrParam_div_succ_le hL2 hεf0 hεf1 (hc1_hi.trans (hreg.l_le r).2)).trans
            (hε_sep hL2)
          have hq : (1 : ℝ) / (4 * (L : ℝ) + 4) ≤ 1 / 4 :=
            one_div_le_one_div_of_le (by norm_num) (by linarith)
          exact (div_le_iff₀ (hε_pos (W₁.card + 1))).mp (hdiv.trans hq)
        nlinarith [hh_pos r]
    exact hne ((Finset.mem_filter.mp hW₂).2 W₁ (Finset.mem_filter.mp hW₁).1 hsub21)
  let mkCell : (r : Fin s) → Finset (Fin (k (Fin.last L))) → RootCell s (k (Fin.last L)) :=
    fun r W ↦ ⟨r, W, arithMean W z, ε W.card * tierRefHeight k z l r⟩
  let cells : Finset (RootCell s (k (Fin.last L))) :=
    Finset.univ.biUnion fun r : Fin s ↦ (maxTerm r).image (mkCell r)
  have hcell_mem : ∀ B ∈ cells, B.rootIdxs ∈ maxTerm B.tier ∧ B = mkCell B.tier B.rootIdxs := by
    intro B hB
    obtain ⟨r, _, hBr⟩ := Finset.mem_biUnion.mp hB
    obtain ⟨W, hW, rfl⟩ := Finset.mem_image.mp hBr
    exact ⟨hW, rfl⟩
  have hcell_props : ∀ B ∈ cells, B.rootIdxs ⊆ tierRootIdxSet k l B.tier ∧
      1 ≤ B.rootIdxs.card ∧ B.rootIdxs.card ≤ l B.tier ∧ B.rootIdxs.card ≤ L ∧
      B.center = arithMean B.rootIdxs z ∧
      B.radius = ε B.rootIdxs.card * tierRefHeight k z l B.tier ∧
      0 < B.radius ∧
      (∀ i ∈ B.rootIdxs,
        ‖z i - B.center‖ ≤ (((B.rootIdxs.card : ℝ) - 1) / (B.rootIdxs.card : ℝ)) * B.radius) := by
    intro B hB
    obtain ⟨hW, hBeq⟩ := hcell_mem B hB
    obtain ⟨hsub, hc1, hcl, hrad, _⟩ := hmax_spec B.tier B.rootIdxs hW
    have hcen : B.center = arithMean B.rootIdxs z := by rw [hBeq]
    have hrad_eq : B.radius = ε B.rootIdxs.card * tierRefHeight k z l B.tier := by rw [hBeq]
    refine ⟨hsub, hc1, hcl, hcl.trans (hreg.l_le B.tier).2, hcen, hrad_eq,
      by rw [hrad_eq]; exact mul_pos (hε_pos _) (hh_pos B.tier), fun i hi ↦ ?_⟩
    rw [hcen, hrad_eq, ← mul_assoc]; exact hrad i hi
  have hcross_sep : ∀ B₁ ∈ cells, ∀ B₂ ∈ cells, B₁ ≠ B₂ → B₁.tier < B₂.tier →
      (1 / (2 * M_in)) * tierRefHeight k z l B₁.tier + B₁.radius + B₂.radius ≤
        dist B₁.center B₂.center := by
    intro B₁ hB₁ B₂ hB₂ _ hlt
    obtain ⟨hsub1, hc1, _, hL1, _, hR1, hR1p, hrad1⟩ := hcell_props B₁ hB₁
    obtain ⟨hsub2, hc2, _, hL2, _, hR2, hR2p, hrad2⟩ := hcell_props B₂ hB₂
    obtain ⟨i₁, hi₁⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero (by omega : B₁.rootIdxs.card ≠ 0))
    obtain ⟨i₂, hi₂⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero (by omega : B₂.rootIdxs.card ≠ 0))
    have hMin_pos : 0 < M_in := zero_lt_one.trans_le hreg.one_le_in
    have h1_lo : tierRefHeight k z l B₁.tier / M_in ≤ ‖z i₁‖ := by
      rw [div_le_iff₀ hMin_pos, mul_comm]; exact (hreg.within_tier B₁.tier i₁ (hsub1 hi₁)).1
    have h2_hi : ‖z i₂‖ ≤ tierRefHeight k z l B₂.tier := (hreg.within_tier B₂.tier i₂ (hsub2 hi₂)).2
    have h2_sep : tierRefHeight k z l B₂.tier ≤ tierRefHeight k z l B₁.tier / (8 * M_in) := by
      rw [le_div_iff₀ (by positivity), mul_comm]
      exact (mul_le_mul_of_nonneg_right hsep (hh_pos B₂.tier).le).trans
        (mul_tierRefHeight_le_of_lt hreg hlt)
    have hR1_le : B₁.radius ≤ (1 / (8 * M_in)) * tierRefHeight k z l B₁.tier := by
      rw [hR1]; exact mul_le_mul_of_nonneg_right
        ((hε_mono (by omega : B₁.rootIdxs.card ≤ L + 1)).trans (hε_coarse.trans (min_le_right _ _)))
        (hh_pos B₁.tier).le
    have hR2_le : B₂.radius ≤ (1 / (8 * M_in)) * tierRefHeight k z l B₂.tier := by
      rw [hR2]; exact mul_le_mul_of_nonneg_right
        ((hε_mono (by omega : B₂.rootIdxs.card ≤ L + 1)).trans (hε_coarse.trans (min_le_right _ _)))
        (hh_pos B₂.tier).le
    have hr1_le : ‖z i₁ - B₁.center‖ ≤ B₁.radius :=
      (hrad1 i₁ hi₁).trans (mul_le_of_le_one_left hR1p.le
        ((div_le_one (Nat.cast_pos.mpr hc1)).mpr (by linarith)))
    have hr2_le : ‖z i₂ - B₂.center‖ ≤ B₂.radius :=
      (hrad2 i₂ hi₂).trans (mul_le_of_le_one_left hR2p.le
        ((div_le_one (Nat.cast_pos.mpr hc2)).mpr (by linarith)))
    have htri : ‖z i₁‖ - ‖z i₂‖ ≤
      dist B₁.center B₂.center + ‖z i₁ - B₁.center‖ + ‖z i₂ - B₂.center‖ := by
      have h1 : ‖z i₁ - z i₂‖ ≤ ‖z i₁ - B₁.center‖ + ‖B₁.center - B₂.center‖ + ‖B₂.center - z i₂‖ :=
        (by rw [show z i₁ - z i₂ = (z i₁ - B₁.center) + (B₁.center - B₂.center) +
            (B₂.center - z i₂) by ring] : ‖z i₁ - z i₂‖ = _).trans_le
          ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl))
      rw [norm_sub_rev B₂.center] at h1; rw [dist_eq_norm]
      linarith [norm_sub_norm_le (z i₁) (z i₂)]
    have hR2_sharp : B₂.radius ≤ (1 / (64 * M_in)) * tierRefHeight k z l B₁.tier := by
      calc B₂.radius ≤ (1 / (8 * M_in)) * tierRefHeight k z l B₂.tier := hR2_le
        _ ≤ (1 / (8 * M_in)) * (tierRefHeight k z l B₁.tier / (8 * M_in)) :=
            mul_le_mul_of_nonneg_left h2_sep (by positivity)
        _ = (1 / (64 * M_in ^ 2)) * tierRefHeight k z l B₁.tier := by ring
        _ ≤ (1 / (64 * M_in)) * tierRefHeight k z l B₁.tier :=
            mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by positivity)
              (by nlinarith [hreg.one_le_in])) (hh_pos B₁.tier).le
    have hcheck : (1 / (2 * M_in)) * tierRefHeight k z l B₁.tier +
        2 * ((1 / (8 * M_in)) * tierRefHeight k z l B₁.tier) +
        tierRefHeight k z l B₁.tier / (8 * M_in) +
        2 * ((1 / (64 * M_in)) * tierRefHeight k z l B₁.tier) ≤
        tierRefHeight k z l B₁.tier / M_in := by
      rw [show (1 / (2 * M_in)) * tierRefHeight k z l B₁.tier +
          2 * ((1 / (8 * M_in)) * tierRefHeight k z l B₁.tier) +
          tierRefHeight k z l B₁.tier / (8 * M_in) +
          2 * ((1 / (64 * M_in)) * tierRefHeight k z l B₁.tier) =
          (29 / 32 : ℝ) * (tierRefHeight k z l B₁.tier / M_in) by ring]
      nlinarith [div_pos (hh_pos B₁.tier) hMin_pos]
    linarith
  have hsame_sep : ∀ B₁ ∈ cells, ∀ B₂ ∈ cells, B₁ ≠ B₂ → B₁.tier = B₂.tier →
      B₂.rootIdxs.card ≤ B₁.rootIdxs.card →
      (1 / 4 : ℝ) * ε (B₁.rootIdxs.card + 1) * tierRefHeight k z l B₁.tier +
        B₁.radius + B₂.radius ≤ dist B₁.center B₂.center := by
    intro B₁ hB₁ B₂ hB₂ hne htier hcard
    obtain ⟨hW₁, hB₁eq⟩ := hcell_mem B₁ hB₁
    obtain ⟨hW₂, hB₂eq⟩ := hcell_mem B₂ hB₂
    have hWne : B₁.rootIdxs ≠ B₂.rootIdxs := fun heq ↦ hne (by
      rw [hB₁eq, hB₂eq]; cases B₁; cases B₂; simp only at htier heq; subst htier heq; rfl)
    have h := hsep_same B₁.tier B₁.rootIdxs B₂.rootIdxs hW₁ (htier ▸ hW₂) hWne hcard
    rw [hB₁eq, hB₂eq] at *; simpa [mkCell, htier] using h
  have hdisj : ∀ B₁ ∈ cells, ∀ B₂ ∈ cells, B₁ ≠ B₂ → Disjoint B₁.ball B₂.ball := by
    intro B₁ hB₁ B₂ hB₂ hne
    rw [Set.disjoint_left]; intro w hw₁ hw₂
    rw [RootCell.mem_ball_iff] at hw₁ hw₂
    have htri : dist B₁.center B₂.center < B₁.radius + B₂.radius := by
      have := dist_triangle B₁.center w B₂.center; rw [dist_comm B₁.center w] at this; linarith
    rcases lt_trichotomy B₁.tier B₂.tier with hlt | heq | hgt
    · have hsep' := hcross_sep B₁ hB₁ B₂ hB₂ hne hlt
      have hpos' : 0 < (1 / (2 * M_in)) * tierRefHeight k z l B₁.tier :=
        mul_pos (by have := hreg.one_le_in; positivity) (hh_pos B₁.tier)
      linarith
    · rcases le_total B₂.rootIdxs.card B₁.rootIdxs.card with hc | hc
      · have hsep' := hsame_sep B₁ hB₁ B₂ hB₂ hne heq hc
        have hpos' : 0 < (1 / 4 : ℝ) * ε (B₁.rootIdxs.card + 1) * tierRefHeight k z l B₁.tier :=
          mul_pos (mul_pos (by norm_num) (hε_pos _)) (hh_pos B₁.tier)
        linarith
      · have hsep' := hsame_sep B₂ hB₂ B₁ hB₁ hne.symm heq.symm hc
        rw [dist_comm] at hsep'
        have hpos' : 0 < (1 / 4 : ℝ) * ε (B₂.rootIdxs.card + 1) * tierRefHeight k z l B₂.tier :=
          mul_pos (mul_pos (by norm_num) (hε_pos _)) (hh_pos B₂.tier)
        linarith
    · have hsep' := hcross_sep B₂ hB₂ B₁ hB₁ hne.symm hgt
      rw [dist_comm] at hsep'
      have hpos' : 0 < (1 / (2 * M_in)) * tierRefHeight k z l B₂.tier :=
        mul_pos (by have := hreg.one_le_in; positivity) (hh_pos B₂.tier)
      linarith
  have hpart : ∀ i : Fin (k (Fin.last L)), ∃! B ∈ cells, i ∈ B.rootIdxs := by
    intro i
    obtain ⟨r, hr⟩ := exists_tierRootIdxSet hk0 hreg i
    let W0 := growCell (tierRootIdxSet k l r) z (tierRefHeight k z l r) ε (l r) {i}
    have hW0_mem : W0 ∈ allTerm r := Finset.mem_image.mpr ⟨i, hr, rfl⟩
    have hiW0 : i ∈ W0 := (hterm r i hr).1
    have hex_max : ∀ W ∈ allTerm r, ∃ M ∈ maxTerm r, W ⊆ M := by
      intro W hW
      let sup := (allTerm r).filter (W ⊆ ·)
      have hne_sup : sup.Nonempty := ⟨W, Finset.mem_filter.mpr ⟨hW, Subset.rfl⟩⟩
      obtain ⟨M, hM_sup, hM_max⟩ := sup.exists_max_image Finset.card hne_sup
      obtain ⟨hM_all, hWM⟩ := Finset.mem_filter.mp hM_sup
      refine ⟨M, Finset.mem_filter.mpr ⟨hM_all, fun W' hW' hMW' ↦ ?_⟩, hWM⟩
      have hW'_sup : W' ∈ sup := Finset.mem_filter.mpr ⟨hW', hWM.trans hMW'⟩
      exact (Finset.eq_of_subset_of_card_le hMW' (hM_max W' hW'_sup)).symm
    obtain ⟨M, hM, hW0M⟩ := hex_max W0 hW0_mem
    refine ⟨mkCell r M, ⟨Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _,
      Finset.mem_image.mpr ⟨M, hM, rfl⟩⟩, hW0M hiW0⟩, ?_⟩
    rintro B ⟨hB, hiB⟩
    by_contra hne
    have hmem1 : z i ∈ B.ball := by
      obtain ⟨_, hc1, _, _, _, _, hRpos, hrad⟩ := hcell_props B hB
      rw [RootCell.mem_ball_iff, dist_eq_norm]
      have hlt1 : (((B.rootIdxs.card : ℝ) - 1) / (B.rootIdxs.card : ℝ)) < 1 :=
        (div_lt_one (Nat.cast_pos.mpr hc1)).mpr (by linarith)
      exact (hrad i hiB).trans_lt (by have := mul_lt_mul_of_pos_right hlt1 hRpos; linarith)
    have hB0 : mkCell r M ∈ cells := Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ _,
      Finset.mem_image.mpr ⟨M, hM, rfl⟩⟩
    have hmem2 : z i ∈ (mkCell r M).ball := by
      obtain ⟨_, hc1, _, _, _, _, hRpos, hrad⟩ := hcell_props (mkCell r M) hB0
      rw [RootCell.mem_ball_iff, dist_eq_norm]
      have hlt1 : ((((mkCell r M).rootIdxs.card : ℝ) - 1) / ((mkCell r M).rootIdxs.card : ℝ)) < 1 :=
        (div_lt_one (Nat.cast_pos.mpr hc1)).mpr (by linarith)
      exact (hrad i (hW0M hiW0)).trans_lt (by have := mul_lt_mul_of_pos_right hlt1 hRpos; linarith)
    exact Set.disjoint_left.mp (hdisj B hB (mkCell r M) hB0 hne) hmem1 hmem2
  exact ⟨cells, hcell_props, hpart, hsame_sep, hcross_sep, hdisj,
    fun B hB x hx ↦ connectedComponentIn_rootCovering cells hdisj hB hx⟩

/-- Unified strong cell separation (`d(B₁, B₂) ≥ S_cell * max(diam B₁, diam B₂)`) for any
covering produced by `rootCellCovering` when `δ := seqErrParam L ε_f (L + 1)` is sufficiently
small relative to `S_cell`, `M_in`, and `ε_c`. -/
theorem cell_strong_separation_of_covering {L s : ℕ} (hL : 1 ≤ L)
    {k : Fin (L + 1) → ℕ} {z : Fin (k (Fin.last L)) → ℂ} {l : Fin s → ℕ} {M_in M_sep : ℝ}
    (hreg : IsTierRegime k z l M_in M_sep)
    (hh_pos : ∀ r : Fin s, 0 < tierRefHeight k z l r)
    {ε_c ε_f S_cell : ℝ} (hεc : 0 < ε_c) (hεf0 : 0 < ε_f) (hεf1 : ε_f < 1)
    (hScell : 1 ≤ S_cell)
    (hδ_sc1 : seqErrParam L ε_f (L + 1) ≤ 1 / (8 * S_cell * M_in))
    (hδ_sc2 : seqErrParam L ε_f (L + 1) ≤ ε_c / (4 * S_cell + 4))
    (hclust : ∀ r : Fin s, ∀ i₀ ∈ tierRootIdxSet k l r,
      ((tierRootIdxSet k l r).filter fun i ↦
        dist (z i) (z i₀) < ε_c * tierRefHeight k z l r).card ≤ l r)
    {cells : Finset (RootCell s (k (Fin.last L)))}
    (hcell_props : ∀ B ∈ cells, B.rootIdxs ⊆ tierRootIdxSet k l B.tier ∧
      1 ≤ B.rootIdxs.card ∧ B.rootIdxs.card ≤ l B.tier ∧ B.rootIdxs.card ≤ L ∧
      B.center = arithMean B.rootIdxs z ∧
      B.radius = seqErrParam L ε_f B.rootIdxs.card * tierRefHeight k z l B.tier ∧
      0 < B.radius ∧
      (∀ i ∈ B.rootIdxs,
        ‖z i - B.center‖ ≤ (((B.rootIdxs.card : ℝ) - 1) / (B.rootIdxs.card : ℝ)) * B.radius))
    (hpart : ∀ i : Fin (k (Fin.last L)), ∃! B ∈ cells, i ∈ B.rootIdxs)
    (hsame_sep : ∀ B₁ ∈ cells, ∀ B₂ ∈ cells, B₁ ≠ B₂ → B₁.tier = B₂.tier →
      B₂.rootIdxs.card ≤ B₁.rootIdxs.card →
      (1 / 4 : ℝ) * seqErrParam L ε_f (B₁.rootIdxs.card + 1) *
        tierRefHeight k z l B₁.tier + B₁.radius + B₂.radius ≤ dist B₁.center B₂.center)
    (hcross_sep : ∀ B₁ ∈ cells, ∀ B₂ ∈ cells, B₁ ≠ B₂ → B₁.tier < B₂.tier →
      (1 / (2 * M_in)) * tierRefHeight k z l B₁.tier + B₁.radius + B₂.radius ≤
        dist B₁.center B₂.center) :
    ∀ B₁ ∈ cells, ∀ B₂ ∈ cells, B₁ ≠ B₂ →
      S_cell * max (2 * B₁.radius) (2 * B₂.radius) + B₁.radius + B₂.radius ≤
        dist B₁.center B₂.center := by
  let δ := seqErrParam L ε_f (L + 1)
  have hδ_pos : 0 < δ := seqErrParam_pos L hεf0 (L + 1)
  have hMin_pos : 0 < M_in := zero_lt_one.trans_le hreg.one_le_in
  have hScell_pos : 0 < S_cell := zero_lt_one.trans_le hScell
  have h_ordered : ∀ B₁ ∈ cells, ∀ B₂ ∈ cells, B₁ ≠ B₂ →
      (B₁.tier < B₂.tier ∨ (B₁.tier = B₂.tier ∧ B₂.rootIdxs.card ≤ B₁.rootIdxs.card)) →
      S_cell * max (2 * B₁.radius) (2 * B₂.radius) + B₁.radius + B₂.radius ≤
        dist B₁.center B₂.center := by
    intro B₁ hB₁ B₂ hB₂ hne hord
    obtain ⟨hsub1, _, _, hL1, hcen1, hR1, _, _⟩ := hcell_props B₁ hB₁
    obtain ⟨hsub2, _, _, hL2, hcen2, hR2, _, _⟩ := hcell_props B₂ hB₂
    rcases hord with hlt | ⟨hteq, hcle⟩
    · have hcr := hcross_sep B₁ hB₁ B₂ hB₂ hne hlt
      have hh2_le : tierRefHeight k z l B₂.tier ≤ tierRefHeight k z l B₁.tier := by
        have := mul_tierRefHeight_le_of_lt hreg hlt
        nlinarith [hreg.one_le_sep, hh_pos B₂.tier]
      have hR1_le : B₁.radius ≤ δ * tierRefHeight k z l B₁.tier := by
        rw [hR1]; exact mul_le_mul_of_nonneg_right
          (seqErrParam_monotone hL hεf0 hεf1.le (by omega)) (hh_pos B₁.tier).le
      have hR2_le : B₂.radius ≤ δ * tierRefHeight k z l B₁.tier := by
        calc B₂.radius = seqErrParam L ε_f B₂.rootIdxs.card * tierRefHeight k z l B₂.tier := hR2
          _ ≤ δ * tierRefHeight k z l B₂.tier := mul_le_mul_of_nonneg_right
              (seqErrParam_monotone hL hεf0 hεf1.le (by omega)) (hh_pos B₂.tier).le
          _ ≤ δ * tierRefHeight k z l B₁.tier := mul_le_mul_of_nonneg_left hh2_le hδ_pos.le
      have hmax_le : S_cell * max (2 * B₁.radius) (2 * B₂.radius) ≤
          (1 / (2 * M_in)) * tierRefHeight k z l B₁.tier := by
        have hm : max (2 * B₁.radius) (2 * B₂.radius) ≤ 2 * δ * tierRefHeight k z l B₁.tier :=
          max_le (by linarith) (by linarith)
        calc S_cell * max (2 * B₁.radius) (2 * B₂.radius)
            ≤ S_cell * (2 * δ * tierRefHeight k z l B₁.tier) :=
              mul_le_mul_of_nonneg_left hm hScell_pos.le
          _ = (2 * S_cell * δ) * tierRefHeight k z l B₁.tier := by ring
          _ ≤ (1 / (2 * M_in)) * tierRefHeight k z l B₁.tier := by
              refine mul_le_mul_of_nonneg_right ?_ (hh_pos B₁.tier).le
              have h2 : 2 * S_cell * δ ≤ 2 * S_cell * (1 / (8 * S_cell * M_in)) :=
                mul_le_mul_of_nonneg_left hδ_sc1 (by positivity)
              have h3 : 2 * S_cell * (1 / (8 * S_cell * M_in)) = 1 / (4 * M_in) := by
                field_simp [hScell_pos.ne', hMin_pos.ne']; ring
              have h4 : (1 : ℝ) / (4 * M_in) ≤ 1 / (2 * M_in) :=
                one_div_le_one_div_of_le (by positivity) (by linarith)
              linarith
      linarith
    · rcases eq_or_lt_of_le hL with hL1_eq | hL2_lt
      · have hl1 : l B₁.tier = 1 := by
          have := (hreg.l_le B₁.tier).1; have := (hreg.l_le B₁.tier).2; omega
        have hcard1 : B₁.rootIdxs.card = 1 := by
          have := (hcell_props B₁ hB₁).2.1; omega
        have hcard2 : B₂.rootIdxs.card = 1 := by
          have := (hcell_props B₂ hB₂).2.1; omega
        obtain ⟨i₁, hi₁_eq⟩ := Finset.card_eq_one.mp hcard1
        obtain ⟨i₂, hi₂_eq⟩ := Finset.card_eq_one.mp hcard2
        have hi₁_mem : i₁ ∈ B₁.rootIdxs := hi₁_eq ▸ Finset.mem_singleton_self i₁
        have hi₂_mem : i₂ ∈ B₂.rootIdxs := hi₂_eq ▸ Finset.mem_singleton_self i₂
        have hi_ne : i₁ ≠ i₂ := fun h ↦
          hne ((hpart i₁).unique ⟨hB₁, hi₁_mem⟩ ⟨hB₂, h ▸ hi₂_mem⟩)
        have hcen1_eq : B₁.center = z i₁ := by rw [hcen1, hi₁_eq, arithMean_singleton]
        have hcen2_eq : B₂.center = z i₂ := by rw [hcen2, hi₂_eq, arithMean_singleton]
        have hdist_ge : ε_c * tierRefHeight k z l B₁.tier ≤ dist B₁.center B₂.center := by
          by_contra hlt_d
          push Not at hlt_d
          have hsub_pair : ({i₁, i₂} : Finset _) ⊆ (tierRootIdxSet k l B₁.tier).filter
              (fun i ↦ dist (z i) (z i₁) < ε_c * tierRefHeight k z l B₁.tier) := by
            intro i hi
            rcases Finset.mem_insert.mp hi with rfl | hi'
            · exact Finset.mem_filter.mpr ⟨hsub1 hi₁_mem, by
                rw [dist_self]; exact mul_pos hεc (hh_pos B₁.tier)⟩
            · rw [Finset.mem_singleton.mp hi']
              refine Finset.mem_filter.mpr ⟨hteq ▸ hsub2 hi₂_mem, ?_⟩
              rwa [dist_comm, ← hcen1_eq, ← hcen2_eq]
          have hcard_le := (Finset.card_le_card hsub_pair).trans
            (hclust B₁.tier i₁ (hsub1 hi₁_mem))
          rw [Finset.card_pair hi_ne, hl1] at hcard_le; omega
        have hR1_le : B₁.radius ≤ δ * tierRefHeight k z l B₁.tier := by
          rw [hR1]; exact mul_le_mul_of_nonneg_right
            (seqErrParam_monotone hL hεf0 hεf1.le (by omega)) (hh_pos B₁.tier).le
        have hR2_le : B₂.radius ≤ δ * tierRefHeight k z l B₁.tier := by
          rw [hR2, ← hteq]; exact mul_le_mul_of_nonneg_right
            (seqErrParam_monotone hL hεf0 hεf1.le (by omega)) (hh_pos B₁.tier).le
        have hmax_le : max (2 * B₁.radius) (2 * B₂.radius) ≤
            2 * δ * tierRefHeight k z l B₁.tier := max_le (by linarith) (by linarith)
        have hcoeff_le : (2 * S_cell + 2) * δ ≤ ε_c := by
          have h1 := mul_le_mul_of_nonneg_left hδ_sc2 (by positivity : 0 ≤ 2 * S_cell + 2)
          have h2 : (2 * S_cell + 2) * (ε_c / (4 * S_cell + 4)) = ε_c / 2 := by
            have hden : (4 * S_cell + 4 : ℝ) ≠ 0 := by positivity
            field_simp [hden]; ring
          linarith
        have hsum_le : S_cell * max (2 * B₁.radius) (2 * B₂.radius) + B₁.radius + B₂.radius ≤
            (2 * S_cell + 2) * δ * tierRefHeight k z l B₁.tier := by
          nlinarith [mul_le_mul_of_nonneg_left hmax_le hScell_pos.le]
        calc S_cell * max (2 * B₁.radius) (2 * B₂.radius) + B₁.radius + B₂.radius
            ≤ (2 * S_cell + 2) * δ * tierRefHeight k z l B₁.tier := hsum_le
          _ ≤ ε_c * tierRefHeight k z l B₁.tier :=
              mul_le_mul_of_nonneg_right hcoeff_le (hh_pos B₁.tier).le
          _ ≤ dist B₁.center B₂.center := hdist_ge
      · have hs_sep := hsame_sep B₁ hB₁ B₂ hB₂ hne hteq hcle
        have hR2_le_R1 : B₂.radius ≤ B₁.radius := by
          rw [hR2, hR1, ← hteq]
          exact mul_le_mul_of_nonneg_right
            (seqErrParam_monotone hL hεf0 hεf1.le hcle) (hh_pos B₁.tier).le
        have hmax_eq : max (2 * B₁.radius) (2 * B₂.radius) = 2 * B₁.radius :=
          max_eq_left (by linarith)
        have hdiv := seqErrParam_div_succ_le (by omega : 2 ≤ L) hεf0 hεf1 hL1
        have hδ_le8 : δ ≤ 1 / (8 * S_cell) :=
          hδ_sc1.trans (one_div_le_one_div_of_le (by positivity) (by nlinarith [hreg.one_le_in]))
        have hratio : seqErrParam L ε_f B₁.rootIdxs.card ≤
            (1 / (8 * S_cell)) * seqErrParam L ε_f (B₁.rootIdxs.card + 1) :=
          (div_le_iff₀ (seqErrParam_pos L hεf0 _)).mp (hdiv.trans hδ_le8)
        have hmul : S_cell * (2 * B₁.radius) ≤
            (1 / 4 : ℝ) * seqErrParam L ε_f (B₁.rootIdxs.card + 1) *
              tierRefHeight k z l B₁.tier := by
          rw [hR1]
          have hstep := mul_le_mul_of_nonneg_right hratio (hh_pos B₁.tier).le
          have hstep2 := mul_le_mul_of_nonneg_left hstep (by positivity : 0 ≤ 2 * S_cell)
          have hsimp : 2 * S_cell * (1 / (8 * S_cell) *
              seqErrParam L ε_f (B₁.rootIdxs.card + 1) * tierRefHeight k z l B₁.tier) =
              (1 / 4 : ℝ) * seqErrParam L ε_f (B₁.rootIdxs.card + 1) *
                tierRefHeight k z l B₁.tier := by
            field_simp [hScell_pos.ne']; ring
          linarith
        rw [hmax_eq]; linarith
  intro B₁ hB₁ B₂ hB₂ hne
  rcases lt_trichotomy B₁.tier B₂.tier with hlt | heq | hgt
  · exact h_ordered B₁ hB₁ B₂ hB₂ hne (Or.inl hlt)
  · rcases le_total B₂.rootIdxs.card B₁.rootIdxs.card with hle | hge
    · exact h_ordered B₁ hB₁ B₂ hB₂ hne (Or.inr ⟨heq, hle⟩)
    · have h := h_ordered B₂ hB₂ B₁ hB₁ hne.symm (Or.inr ⟨heq.symm, hge⟩)
      rw [max_comm, dist_comm] at h; linarith
  · have h := h_ordered B₂ hB₂ B₁ hB₁ hne.symm (Or.inl hgt)
    rw [max_comm, dist_comm] at h; linarith

end RootCellCovering

end Papers.arxiv_2204_05046
