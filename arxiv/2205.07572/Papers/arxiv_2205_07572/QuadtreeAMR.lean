module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donna Calhoun, Erik Chudzik, Christiane
   Helzel, "The Cartesian Grid Active Flux Method with Adaptive Mesh Refinement",
   arXiv:2205.07572, https://arxiv.org/abs/2205.07572, DOI:
   https://doi.org/10.1007/s10915-023-02106-8. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import Papers.arxiv_2205_07572.QuadtreeMesh

/-!
# Berger–Colella Conservative Fix and Global AMR Mass Conservation (Section 3.2)

Formalization of the Berger–Colella conservative fix and global composite-mesh discrete mass
conservation (with and without 2:1 temporal subcycling) from Section 3.2 (Section 3,
`constantstateAMR`) of Donna Calhoun, Erik Chudzik, and Christiane Helzel, "The Cartesian Grid
Active Flux Method with Adaptive Mesh Refinement" (`arXiv:2205.07572v2`, CC BY 4.0). Re-exports
`Papers.arxiv_2205_07572.QuadtreeMesh` via `public import`.

## Main declarations

- `conservativeFixFlux`, `conservativeFixFluxSubcycled`, `subcycleCellUpdate`,
  `constantstateAMR_conservative_fix_mass`, `constantstateAMR_conservative_fix_subcycled_mass`,
  `constantstateAMR_constant_state_preserved`, `IsVerticalConservativeFlux`,
  `IsHorizontalConservativeFlux`, `IsConservativeFixFluxes`, `amrOuterBoundaryFlux`,
  `amr_conservative_fix_total_mass`, `IsVerticalConservativeFluxSubcycled`,
  `IsHorizontalConservativeFluxSubcycled`, `amr_conservative_fix_subcycled_total_mass`,
  `twoLevelBalancedMesh_conservation_witness`.

## Source correspondence

- `af_amr.tex`, Section 3.2
  (`constantstateAMR-eps-converted-to.pdf`): `conservativeFixFlux`,
  `conservativeFixFluxSubcycled`, `amr_conservative_fix_total_mass`,
  `amr_conservative_fix_subcycled_total_mass`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2205_07572

open NumericalAnalysis.FiniteVolume Quadrature

/-! ### 4. Berger–Colella Conservative Fix and Global Conservation (Section 3.2) -/

section ConservativeFix

/-- Berger–Colella conservative fix flux at a coarse-fine interface without subcycling: average
of the two adjacent fine-cell interface fluxes `f₀` and `f₁`. -/
noncomputable def conservativeFixFlux (f₀ f₁ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (f₀ + f₁)

theorem conservativeFixFlux_def (f₀ f₁ : ℝ) :
    conservativeFixFlux f₀ f₁ = (1 / 2 : ℝ) * (f₀ + f₁) := by rfl

/-- Berger–Colella conservative fix flux at a coarse-fine interface under 2:1 temporal
subcycling: space-time average of the fine-cell fluxes `(f₀₀, f₁₀)` on the first half-step and
`(f₀₁, f₁₁)` on the second half-step. -/
noncomputable def conservativeFixFluxSubcycled (f₀₀ f₁₀ f₀₁ f₁₁ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (conservativeFixFlux f₀₀ f₁₀ + conservativeFixFlux f₀₁ f₁₁)

theorem conservativeFixFluxSubcycled_def (f₀₀ f₁₀ f₀₁ f₁₁ : ℝ) :
    conservativeFixFluxSubcycled f₀₀ f₁₀ f₀₁ f₁₁ =
      (1 / 2 : ℝ) * (conservativeFixFlux f₀₀ f₁₀ + conservativeFixFlux f₀₁ f₁₁) := by rfl

theorem conservativeFixFluxSubcycled_eq (f₀₀ f₁₀ f₀₁ f₁₁ : ℝ) :
    conservativeFixFluxSubcycled f₀₀ f₁₀ f₀₁ f₁₁ =
      (1 / 4 : ℝ) * (f₀₀ + f₁₀ + f₀₁ + f₁₁) := by
  rw [conservativeFixFluxSubcycled_def, conservativeFixFlux_def, conservativeFixFlux_def]; ring

/-- Multi-step 2D finite-volume cell update performing `m` sequential substeps of size `dtq`
on a cell of width `(dxq, dyq)` starting from cell average `Q₀`. -/
noncomputable def subcycleCellUpdate :
    ℕ → ℝ → ℝ → ℝ → ℝ → (ℕ → ℝ) → (ℕ → ℝ) → (ℕ → ℝ) → (ℕ → ℝ) → ℝ
  | 0, _, _, _, Q₀, _, _, _, _ => Q₀
  | m + 1, dtq, dxq, dyq, Q₀, fL, fR, gB, gT =>
    subcycleCellUpdate m dtq dxq dyq Q₀ fL fR gB gT -
      (dtq / dxq) * (fR m - fL m) - (dtq / dyq) * (gT m - gB m)

theorem subcycleCellUpdate_one (dtq dxq dyq Q₀ : ℝ) (fL fR gB gT : ℕ → ℝ) :
    subcycleCellUpdate 1 dtq dxq dyq Q₀ fL fR gB gT =
      Q₀ - (dtq / dxq) * (fR 0 - fL 0) - (dtq / dyq) * (gT 0 - gB 0) := by rfl

theorem subcycleCellUpdate_eq_fvUpdate2D (dtq dxq dyq Q₀ : ℝ) (fL fR gB gT : ℝ) :
    subcycleCellUpdate 1 dtq dxq dyq Q₀ (fun _ ↦ fL) (fun _ ↦ fR) (fun _ ↦ gB) (fun _ ↦ gT) =
      fvUpdate2D dtq dxq dyq (fun _ _ ↦ Q₀)
        (fun i _ ↦ if i = 0 then fR else fL) (fun _ j ↦ if j = 0 then gT else gB) 0 0 := by
  simp [subcycleCellUpdate_one, fvUpdate2D_def]

/-- Closed-form telescoping of `subcycleCellUpdate` over `m` substeps. -/
theorem subcycleCellUpdate_eq_sum (m : ℕ) (dtq dxq dyq Q₀ : ℝ) (fL fR gB gT : ℕ → ℝ) :
    subcycleCellUpdate m dtq dxq dyq Q₀ fL fR gB gT =
      Q₀ - (dtq / dxq) * ∑ s ∈ Finset.range m, (fR s - fL s) -
        (dtq / dyq) * ∑ s ∈ Finset.range m, (gT s - gB s) := by
  induction m with
  | zero => simp [subcycleCellUpdate]
  | succ m ih =>
    rw [subcycleCellUpdate, ih, Finset.sum_range_succ, Finset.sum_range_succ]; ring

/-- **Concrete `constantstateAMR` single-step conservation**: two left fine cells of size
`(dx/2) × (dy/2)` sharing internal flux `gMid` and meeting one right coarse cell of size `dx × dy`
via `conservativeFixFlux fBot fTop` satisfy exact area-weighted mass balance. -/
theorem constantstateAMR_conservative_fix_mass {dt dx dy : ℝ} (hdx : dx ≠ 0) (hdy : dy ≠ 0)
    (QBL QTL QC fBL_L fTL_L fBot fTop FCR gBL_B gMid gTL_T GCB GCT : ℝ) :
    let af := (dx / 2) * (dy / 2); let ac := dx * dy
    let QBL' := subcycleCellUpdate 1 dt (dx / 2) (dy / 2) QBL
      (fun _ ↦ fBL_L) (fun _ ↦ fBot) (fun _ ↦ gBL_B) (fun _ ↦ gMid)
    let QTL' := subcycleCellUpdate 1 dt (dx / 2) (dy / 2) QTL
      (fun _ ↦ fTL_L) (fun _ ↦ fTop) (fun _ ↦ gMid) (fun _ ↦ gTL_T)
    let QC' := subcycleCellUpdate 1 dt dx dy QC
      (fun _ ↦ conservativeFixFlux fBot fTop) (fun _ ↦ FCR) (fun _ ↦ GCB) (fun _ ↦ GCT)
    (af * QBL' + af * QTL' + ac * QC') - (af * QBL + af * QTL + ac * QC) =
      -dt * (dy * FCR - (dy / 2) * (fBL_L + fTL_L) +
        dx * (GCT - GCB) + (dx / 2) * (gTL_T - gBL_B)) := by
  dsimp only; simp only [subcycleCellUpdate_one, conservativeFixFlux_def]; field_simp [hdx, hdy]
  ring

/-- **Concrete `constantstateAMR` subcycled conservation**: when the two fine cells take two
substeps `dt / 2` and the coarse cell takes one step `dt` using `conservativeFixFluxSubcycled`,
total area-weighted mass balances exactly across the outer boundary fluxes. -/
theorem constantstateAMR_conservative_fix_subcycled_mass {dt dx dy : ℝ}
    (hdx : dx ≠ 0) (hdy : dy ≠ 0)
    (QBL QTL QC : ℝ) (fBL_L fTL_L fBot fTop gBL_B gMid gTL_T : ℕ → ℝ) (FCR GCB GCT : ℝ) :
    let af := (dx / 2) * (dy / 2); let ac := dx * dy
    let QBL' := subcycleCellUpdate 2 (dt / 2) (dx / 2) (dy / 2) QBL fBL_L fBot gBL_B gMid
    let QTL' := subcycleCellUpdate 2 (dt / 2) (dx / 2) (dy / 2) QTL fTL_L fTop gMid gTL_T
    let QC' := subcycleCellUpdate 1 dt dx dy QC
      (fun _ ↦ conservativeFixFluxSubcycled (fBot 0) (fTop 0) (fBot 1) (fTop 1))
      (fun _ ↦ FCR) (fun _ ↦ GCB) (fun _ ↦ GCT)
    (af * QBL' + af * QTL' + ac * QC') - (af * QBL + af * QTL + ac * QC) =
      -dt * (dy * FCR - (dy / 4) * (fBL_L 0 + fBL_L 1 + fTL_L 0 + fTL_L 1) +
        dx * (GCT - GCB) + (dx / 4) * (gTL_T 0 + gTL_T 1 - gBL_B 0 - gBL_B 1)) := by
  dsimp only; simp only [subcycleCellUpdate_eq_sum, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add, conservativeFixFluxSubcycled_eq]; field_simp [hdx, hdy]; ring

/-- Constant-state preservation (`constantstateAMR-eps-converted-to.pdf`) across the coarse-fine
interface under both single-step and subcycled conservative fixes. -/
theorem constantstateAMR_constant_state_preserved (dt dx dy q₀ fx gy : ℝ) :
    subcycleCellUpdate 2 (dt / 2) (dx / 2) (dy / 2) q₀
        (fun _ ↦ fx) (fun _ ↦ fx) (fun _ ↦ gy) (fun _ ↦ gy) = q₀ ∧
      subcycleCellUpdate 1 dt dx dy q₀
        (fun _ ↦ conservativeFixFluxSubcycled fx fx fx fx)
        (fun _ ↦ fx) (fun _ ↦ gy) (fun _ ↦ gy) = q₀ := by
  refine ⟨?_, ?_⟩
  · rw [subcycleCellUpdate_eq_sum]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  · rw [subcycleCellUpdate_eq_sum, conservativeFixFluxSubcycled_eq]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- Left outer boundary predicate for a quadrant `q` relative to a root domain quadrant `root`. -/
@[expose] def isLeftBoundary (root q : Quadrant) : Prop :=
  q.ix = root.ix * (2 : ℤ) ^ (q.level - root.level)

/-- Right outer boundary predicate for a quadrant `q` relative to a root domain quadrant `root`. -/
@[expose] def isRightBoundary (root q : Quadrant) : Prop :=
  q.ix + 1 = (root.ix + 1) * (2 : ℤ) ^ (q.level - root.level)

/-- Bottom outer boundary predicate for a quadrant `q` relative to a root domain quadrant `root`.
-/
@[expose] def isBottomBoundary (root q : Quadrant) : Prop :=
  q.iy = root.iy * (2 : ℤ) ^ (q.level - root.level)

/-- Top outer boundary predicate for a quadrant `q` relative to a root domain quadrant `root`. -/
@[expose] def isTopBoundary (root q : Quadrant) : Prop :=
  q.iy + 1 = (root.iy + 1) * (2 : ℤ) ^ (q.level - root.level)

instance (root q : Quadrant) : Decidable (isLeftBoundary root q) :=
  inferInstanceAs (Decidable (_ = _))
instance (root q : Quadrant) : Decidable (isRightBoundary root q) :=
  inferInstanceAs (Decidable (_ = _))
instance (root q : Quadrant) : Decidable (isBottomBoundary root q) :=
  inferInstanceAs (Decidable (_ = _))
instance (root q : Quadrant) : Decidable (isTopBoundary root q) :=
  inferInstanceAs (Decidable (_ = _))

/-- Vertical-face flux consistency and Berger–Colella conservative fix matching on `cells`. -/
@[expose] def IsVerticalConservativeFlux (cells : Finset Quadrant) (fL fR : Quadrant → ℝ) : Prop :=
  (∀ q ∈ cells, ⟨q.level, q.ix + 1, q.iy⟩ ∈ cells → fR q = fL ⟨q.level, q.ix + 1, q.iy⟩) ∧
  (∀ q ∈ cells,
    ⟨q.level + 1, 2 * (q.ix + 1), 2 * q.iy⟩ ∈ cells →
    ⟨q.level + 1, 2 * (q.ix + 1), 2 * q.iy + 1⟩ ∈ cells →
    fR q = conservativeFixFlux
      (fL ⟨q.level + 1, 2 * (q.ix + 1), 2 * q.iy⟩)
      (fL ⟨q.level + 1, 2 * (q.ix + 1), 2 * q.iy + 1⟩)) ∧
  (∀ q ∈ cells,
    ⟨q.level + 1, 2 * q.ix - 1, 2 * q.iy⟩ ∈ cells →
    ⟨q.level + 1, 2 * q.ix - 1, 2 * q.iy + 1⟩ ∈ cells →
    fL q = conservativeFixFlux
      (fR ⟨q.level + 1, 2 * q.ix - 1, 2 * q.iy⟩)
      (fR ⟨q.level + 1, 2 * q.ix - 1, 2 * q.iy + 1⟩))

/-- Horizontal-face flux consistency and Berger–Colella conservative fix matching on `cells`. -/
@[expose] def IsHorizontalConservativeFlux (cells : Finset Quadrant)
    (gB gT : Quadrant → ℝ) : Prop :=
  (∀ q ∈ cells, ⟨q.level, q.ix, q.iy + 1⟩ ∈ cells → gT q = gB ⟨q.level, q.ix, q.iy + 1⟩) ∧
  (∀ q ∈ cells,
    ⟨q.level + 1, 2 * q.ix, 2 * (q.iy + 1)⟩ ∈ cells →
    ⟨q.level + 1, 2 * q.ix + 1, 2 * (q.iy + 1)⟩ ∈ cells →
    gT q = conservativeFixFlux
      (gB ⟨q.level + 1, 2 * q.ix, 2 * (q.iy + 1)⟩)
      (gB ⟨q.level + 1, 2 * q.ix + 1, 2 * (q.iy + 1)⟩)) ∧
  (∀ q ∈ cells,
    ⟨q.level + 1, 2 * q.ix, 2 * q.iy - 1⟩ ∈ cells →
    ⟨q.level + 1, 2 * q.ix + 1, 2 * q.iy - 1⟩ ∈ cells →
    gB q = conservativeFixFlux
      (gT ⟨q.level + 1, 2 * q.ix, 2 * q.iy - 1⟩)
      (gT ⟨q.level + 1, 2 * q.ix + 1, 2 * q.iy - 1⟩))

/-- Full 2D Berger–Colella interface flux matching on a composite AMR mesh `cells`. -/
@[expose] def IsConservativeFixFluxes (cells : Finset Quadrant)
    (fL fR gB gT : Quadrant → ℝ) : Prop :=
  IsVerticalConservativeFlux cells fL fR ∧ IsHorizontalConservativeFlux cells gB gT

/-- Net outward boundary flux over the perimeter of `root` on scale `L`. -/
@[expose] noncomputable def amrOuterBoundaryFlux (L : ℝ) (root : Quadrant) (cells : Finset Quadrant)
    (fL fR gB gT : Quadrant → ℝ) : ℝ :=
  (∑ q ∈ cells with isRightBoundary root q, quadrantWidth L q * fR q) -
    (∑ q ∈ cells with isLeftBoundary root q, quadrantWidth L q * fL q) +
    ((∑ q ∈ cells with isTopBoundary root q, quadrantWidth L q * gT q) -
      (∑ q ∈ cells with isBottomBoundary root q, quadrantWidth L q * gB q))

private def Quadrant.swap (q : Quadrant) : Quadrant := ⟨q.level, q.iy, q.ix⟩

private lemma Quadrant.swap_injective : Function.Injective Quadrant.swap := by
  rintro ⟨_, _, _⟩ ⟨_, _, _⟩ h; simp only [Quadrant.swap, Quadrant.mk.injEq] at h; simp [h]

private lemma partition_sub_bounds {L : ℝ} (hL : 0 < L) {root : Quadrant} {cells : Finset Quadrant}
    (hpart : IsQuadtreePartition L root cells) {q : Quadrant} (hq : q ∈ cells) :
    root.level ≤ q.level ∧
      root.ix * (2 : ℤ) ^ (q.level - root.level) ≤ q.ix ∧
      q.ix + 1 ≤ (root.ix + 1) * (2 : ℤ) ^ (q.level - root.level) ∧
      root.iy * (2 : ℤ) ^ (q.level - root.level) ≤ q.iy ∧
      q.iy + 1 ≤ (root.iy + 1) * (2 : ℤ) ^ (q.level - root.level) := by
  have hsub : quadrantRect L q ⊆ quadrantRect L root := fun p hp ↦ by
    rw [← hpart.1]; exact Set.mem_iUnion₂.mpr ⟨q, hq, hp⟩
  have hw := quadrantWidth_pos hL q
  have hr1 := (mem_quadrantRect_iff L root _).mp (hsub ((mem_quadrantRect_iff L q _).mpr
    ⟨le_rfl, by linarith, le_rfl, by linarith⟩ :
      ((q.ix : ℝ) * quadrantWidth L q, (q.iy : ℝ) * quadrantWidth L q) ∈ quadrantRect L q))
  have hr2 := (mem_quadrantRect_iff L root _).mp (hsub ((mem_quadrantRect_iff L q _).mpr
    ⟨by linarith, le_rfl, by linarith, le_rfl⟩ :
      (((q.ix : ℝ) + 1) * quadrantWidth L q,
        ((q.iy : ℝ) + 1) * quadrantWidth L q) ∈ quadrantRect L q))
  have hle_w : quadrantWidth L q ≤ quadrantWidth L root := by linarith [hr1.1, hr2.2.1]
  have hpow : (2 : ℕ) ^ root.level ≤ (2 : ℕ) ^ q.level := by
    rw [quadrantWidth_def, quadrantWidth_def,
      div_le_div_iff₀ (by positivity) (by positivity)] at hle_w
    exact_mod_cast (show (2 : ℝ) ^ root.level ≤ (2 : ℝ) ^ q.level by nlinarith)
  have hlvl : root.level ≤ q.level := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow
  let m : ℤ := (2 : ℤ) ^ (q.level - root.level)
  have hwr_eq : quadrantWidth L root = (m : ℝ) * quadrantWidth L q := by
    rw [quadrantWidth_def, quadrantWidth_def]
    have h2r : (2 : ℝ) ^ root.level ≠ 0 := by positivity
    have hpow_r : (2 : ℝ) ^ q.level = (2 : ℝ) ^ root.level * (2 : ℝ) ^ (q.level - root.level) := by
      rw [← pow_add, Nat.add_sub_cancel' hlvl]
    rw [show (m : ℝ) = (2 : ℝ) ^ (q.level - root.level) by simp [m], hpow_r]
    field_simp [h2r]
  rw [hwr_eq] at hr1 hr2
  have hc : ∀ a b : ℤ, (a : ℝ) * quadrantWidth L q ≤ (b : ℝ) * quadrantWidth L q → a ≤ b :=
    fun a b hab ↦ by exact_mod_cast le_of_mul_le_mul_right hab hw
  refine ⟨hlvl,
    hc (root.ix * m) q.ix (by push_cast; linarith [hr1.1]),
    hc (q.ix + 1) ((root.ix + 1) * m) (by push_cast; linarith [hr2.2.1]),
    hc (root.iy * m) q.iy (by push_cast; linarith [hr1.2.2.1]),
    hc (q.iy + 1) ((root.iy + 1) * m) (by push_cast; linarith [hr2.2.2])⟩

private def fineK (M : ℕ) (q : Quadrant) : ℤ := (2 : ℤ) ^ (M - q.level)
private def ySubBox (M : ℕ) (q : Quadrant) : Finset ℤ :=
  Finset.Ico (q.iy * fineK M q) ((q.iy + 1) * fineK M q)
private def qSubBox (M : ℕ) (q : Quadrant) : Finset (ℤ × ℤ) :=
  Finset.Ico (q.ix * fineK M q) ((q.ix + 1) * fineK M q) ×ˢ ySubBox M q

private lemma fineK_pos (M : ℕ) (q : Quadrant) : 0 < fineK M q := pow_pos (by decide) _

private lemma width_eq_fineK {L : ℝ} {M : ℕ} {q : Quadrant} (hq : q.level ≤ M) :
    quadrantWidth L q = (fineK M q : ℝ) * (L / (2 : ℝ) ^ M) := by
  simp only [quadrantWidth_def, fineK]; push_cast
  field_simp [show (2 : ℝ) ^ q.level ≠ 0 by positivity, show (2 : ℝ) ^ M ≠ 0 by positivity]
  rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hq]

private lemma int_mul_ico_eq {a b k : ℤ} (hk : 0 < k)
    (h1 : a * k < (b + 1) * k) (h2 : b * k < (a + 1) * k) : a = b := by
  have h1' := lt_of_mul_lt_mul_right h1 hk.le
  have h2' := lt_of_mul_lt_mul_right h2 hk.le
  omega

private lemma qSubBox_partition {L : ℝ} (hL : 0 < L) {root : Quadrant} {cells : Finset Quadrant}
    (hpart : IsQuadtreePartition L root cells) {M : ℕ} (hMr : root.level ≤ M)
    (hMc : ∀ q ∈ cells, q.level ≤ M) :
    (cells : Set Quadrant).PairwiseDisjoint (qSubBox M) ∧
      cells.biUnion (qSubBox M) = qSubBox M root := by
  let wM := L / (2 : ℝ) ^ M
  have hwM : 0 < wM := div_pos hL (pow_pos (by norm_num) _)
  let pt : ℤ → ℤ → ℝ × ℝ := fun i j ↦ (((i : ℝ) + 1 / 2) * wM, ((j : ℝ) + 1 / 2) * wM)
  have hmem_pt : ∀ q, q.level ≤ M → ∀ i j : ℤ,
      (i, j) ∈ qSubBox M q ↔ pt i j ∈ quadrantRect L q := by
    intro q hq i j
    simp only [qSubBox, ySubBox, Finset.mem_product, Finset.mem_Ico, mem_quadrantRect_iff, pt,
      width_eq_fineK (L := L) hq]
    change _ ↔ (q.ix : ℝ) * ((fineK M q : ℝ) * wM) ≤ ((i : ℝ) + 1 / 2) * wM ∧
      ((i : ℝ) + 1 / 2) * wM ≤ ((q.ix : ℝ) + 1) * ((fineK M q : ℝ) * wM) ∧
      (q.iy : ℝ) * ((fineK M q : ℝ) * wM) ≤ ((j : ℝ) + 1 / 2) * wM ∧
      ((j : ℝ) + 1 / 2) * wM ≤ ((q.iy : ℝ) + 1) * ((fineK M q : ℝ) * wM)
    have hc : ∀ a c : ℤ, ((a : ℝ) * wM ≤ ((c : ℝ) + 1 / 2) * wM ↔ a ≤ c) ∧
        (((c : ℝ) + 1 / 2) * wM ≤ (a : ℝ) * wM ↔ c < a) := fun a c ↦ by
      rw [mul_le_mul_iff_left₀ hwM, mul_le_mul_iff_left₀ hwM]
      refine ⟨⟨fun h ↦ ?_, fun h ↦ ?_⟩, ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
      · by_contra hlt
        have : (c : ℝ) + 1 ≤ a := by exact_mod_cast Int.lt_iff_add_one_le.mp (not_le.mp hlt)
        linarith
      · have : (a : ℝ) ≤ c := by exact_mod_cast h
        linarith
      · by_contra hlt
        have : (a : ℝ) ≤ c := by exact_mod_cast not_lt.mp hlt
        linarith
      · have : (c : ℝ) + 1 ≤ a := by exact_mod_cast Int.lt_iff_add_one_le.mp h
        linarith
    rw [show (q.ix : ℝ) * ((fineK M q : ℝ) * wM) = ((q.ix * fineK M q : ℤ) : ℝ) * wM by
        push_cast; ring,
      show ((q.ix : ℝ) + 1) * ((fineK M q : ℝ) * wM) = (((q.ix + 1) * fineK M q : ℤ) : ℝ) * wM by
        push_cast; ring,
      show (q.iy : ℝ) * ((fineK M q : ℝ) * wM) = ((q.iy * fineK M q : ℤ) : ℝ) * wM by
        push_cast; ring,
      show ((q.iy : ℝ) + 1) * ((fineK M q : ℝ) * wM) = (((q.iy + 1) * fineK M q : ℤ) : ℝ) * wM by
        push_cast; ring,
      (hc _ _).1, (hc _ _).2, (hc _ _).1, (hc _ _).2]; tauto
  have hmem_int : ∀ q, q.level ≤ M → ∀ i j : ℤ,
      (i, j) ∈ qSubBox M q → pt i j ∈ interior (quadrantRect L q) := by
    intro q hq i j hij
    simp only [qSubBox, ySubBox, Finset.mem_product, Finset.mem_Ico] at hij
    rw [quadrantRect_def, interior_prod_eq, interior_Icc, interior_Icc, Set.mem_prod,
      Set.mem_Ioo, Set.mem_Ioo, width_eq_fineK (L := L) hq]
    change _ ∈ Set.Ioo _ _ ×ˢ Set.Ioo _ _
    have hx1 : ((q.ix * fineK M q : ℤ) : ℝ) < (i : ℝ) + 1 / 2 := by
      have : ((q.ix * fineK M q : ℤ) : ℝ) ≤ i := by exact_mod_cast hij.1.1
      linarith
    have hx2 : (i : ℝ) + 1 / 2 < (((q.ix + 1) * fineK M q : ℤ) : ℝ) := by
      have : (i : ℝ) + 1 ≤ (((q.ix + 1) * fineK M q : ℤ) : ℝ) :=
        by exact_mod_cast Int.lt_iff_add_one_le.mp hij.1.2
      linarith
    have hy1 : ((q.iy * fineK M q : ℤ) : ℝ) < (j : ℝ) + 1 / 2 := by
      have : ((q.iy * fineK M q : ℤ) : ℝ) ≤ j := by exact_mod_cast hij.2.1
      linarith
    have hy2 : (j : ℝ) + 1 / 2 < (((q.iy + 1) * fineK M q : ℤ) : ℝ) := by
      have : (j : ℝ) + 1 ≤ (((q.iy + 1) * fineK M q : ℤ) : ℝ) :=
        by exact_mod_cast Int.lt_iff_add_one_le.mp hij.2.2
      linarith
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · calc _ = ((q.ix * fineK M q : ℤ) : ℝ) * wM := by push_cast; ring
        _ < _ := mul_lt_mul_of_pos_right hx1 hwM
    · calc _ < (((q.ix + 1) * fineK M q : ℤ) : ℝ) * wM := mul_lt_mul_of_pos_right hx2 hwM
        _ = _ := by push_cast; ring
    · calc _ = ((q.iy * fineK M q : ℤ) : ℝ) * wM := by push_cast; ring
        _ < _ := mul_lt_mul_of_pos_right hy1 hwM
    · calc _ < (((q.iy + 1) * fineK M q : ℤ) : ℝ) * wM := mul_lt_mul_of_pos_right hy2 hwM
        _ = _ := by push_cast; ring
  refine ⟨fun q₁ h₁ q₂ h₂ hne ↦ Finset.disjoint_left.mpr fun ⟨i, j⟩ hp₁ hp₂ ↦ ?_, ?_⟩
  · have hi₁ := hmem_int q₁ (hMc q₁ h₁) i j hp₁
    have hi₂ := hmem_int q₂ (hMc q₂ h₂) i j hp₂
    exact absurd (Set.mem_inter hi₁ hi₂) (by rw [hpart.2 q₁ h₁ q₂ h₂ hne]; exact Set.notMem_empty _)
  · ext ⟨i, j⟩
    rw [Finset.mem_biUnion, hmem_pt root hMr i j, ← hpart.1, Set.mem_iUnion₂]
    exact ⟨fun ⟨q, hq, hp⟩ ↦ ⟨q, hq, (hmem_pt q (hMc q hq) i j).mp hp⟩,
      fun ⟨q, hq, hp⟩ ↦ ⟨q, hq, (hmem_pt q (hMc q hq) i j).mpr hp⟩⟩

private lemma dyadic_y_cover {M : ℕ} {a b : Quadrant} {j j' : ℤ}
    (ha : a.level ≤ M) (_ : b.level ≤ M) (hba : b.level ≤ a.level)
    (hj : j ∈ ySubBox M a) (hj' : j' ∈ ySubBox M a) (hjb : j' ∈ ySubBox M b) :
    j ∈ ySubBox M b := by
  simp only [ySubBox, Finset.mem_Ico] at hj hj' hjb ⊢
  let m : ℤ := (2 : ℤ) ^ (a.level - b.level)
  have hm : 0 < m := pow_pos (by decide) _
  have hkb : fineK M b = fineK M a * m := by simp only [fineK, m, ← pow_add]; congr 1; omega
  rw [hkb] at hjb ⊢
  have hka := fineK_pos M a
  have hlo : b.iy * m ≤ a.iy := by
    by_contra hlt
    have : (a.iy + 1) * fineK M a ≤ b.iy * m * fineK M a :=
      mul_le_mul_of_nonneg_right (Int.lt_iff_add_one_le.mp (not_le.mp hlt)) hka.le
    linarith [hj'.2, hjb.1]
  have hhi : a.iy + 1 ≤ (b.iy + 1) * m := by
    by_contra hlt
    have : (b.iy + 1) * m * fineK M a ≤ a.iy * fineK M a :=
      mul_le_mul_of_nonneg_right (Int.lt_add_one_iff.mp (not_le.mp hlt)) hka.le
    linarith [hj'.1, hjb.2]
  exact ⟨by nlinarith, by nlinarith⟩

private lemma coarseFine_half_match {root : Quadrant} {cells : Finset Quadrant}
    (hbal : IsWellBalanced cells) {M : ℕ} (hMc : ∀ q ∈ cells, q.level ≤ M)
    (owner : ℤ → ℤ → Quadrant)
    (hspec : ∀ i j, (i, j) ∈ qSubBox M root → owner i j ∈ cells ∧ (i, j) ∈ qSubBox M (owner i j))
    (heq : ∀ {q}, q ∈ cells → ∀ {i j}, (i, j) ∈ qSubBox M q → owner i j = q)
    {qC qF : Quadrant} (hqC : qC ∈ cells) (hqF : qF ∈ cells) (hF_lvl : qF.level = qC.level + 1)
    {colC colF xF_target j : ℤ}
    (hjC : j ∈ ySubBox M qC) (hF_box : (colF, j) ∈ qSubBox M qF)
    (hC_col : ∀ j' ∈ ySubBox M qC, (colC, j') ∈ qSubBox M qC)
    (hF_root : ∀ j' ∈ ySubBox M qC, (colF, j') ∈ qSubBox M root)
    (hF_ne : ∀ j' ∈ ySubBox M qC, owner colF j' ≠ qC)
    (hF_adj : ∀ j' ∈ ySubBox M qC, QuadrantAdjacent qC (owner colF j'))
    (hF_ix : ∀ j0 ∈ ySubBox M qC, ∀ q ∈ cells, q.level = qC.level + 1 →
      (colF, j0) ∈ qSubBox M q → q.ix = xF_target) :
    let k' := fineK M qF
    let j' := if j < qC.iy * (2 * k') + k' then j + k' else j - k'
    let qF' := owner colF j'
    j' ∈ ySubBox M qC ∧
      owner colC j' = qC ∧
      (if j' < qC.iy * (2 * k') + k' then j' + k' else j' - k') = j ∧
      qF' ∈ cells ∧
      (qF = ⟨qC.level + 1, xF_target, 2 * qC.iy⟩ ∧ qF' = ⟨qC.level + 1, xF_target, 2 * qC.iy + 1⟩ ∨
        qF = ⟨qC.level + 1, xF_target, 2 * qC.iy + 1⟩ ∧
          qF' = ⟨qC.level + 1, xF_target, 2 * qC.iy⟩) := by
  intro k' j' qF'
  have hk' : 0 < k' := fineK_pos M qF
  have hkC : fineK M qC = 2 * k' := by
    simp only [k', fineK]; have := hMc qF hqF
    rw [show M - qC.level = (M - qF.level) + 1 by omega, pow_succ']
  have hjC' := hjC
  simp only [ySubBox, Finset.mem_Ico, hkC,
    show (qC.iy + 1) * (2 * k') = qC.iy * (2 * k') + 2 * k' by ring] at hjC'
  have hj'C : j' ∈ ySubBox M qC := by
    simp only [j', ySubBox, Finset.mem_Ico, hkC,
      show (qC.iy + 1) * (2 * k') = qC.iy * (2 * k') + 2 * k' by ring]
    split_ifs <;> omega
  have hoC : owner colC j' = qC := heq hqC (hC_col j' hj'C)
  obtain ⟨hF'_mem, hF'_box⟩ := hspec colF j' (hF_root j' hj'C)
  have hbal' := hbal qC hqC qF' hF'_mem (hF_adj j' hj'C)
  have hF'_lvl : qF'.level = qC.level + 1 := by
    by_contra hne_l
    have hle : qF'.level ≤ qC.level := by have := hF_ne j' hj'C; omega
    have hcov := dyadic_y_cover (hMc qC hqC) (hMc qF' hF'_mem) hle hjC hj'C
      (Finset.mem_product.mp hF'_box).2
    have hbox_j : (colF, j) ∈ qSubBox M qF' :=
      Finset.mem_product.mpr ⟨(Finset.mem_product.mp hF'_box).1, hcov⟩
    have hq_eq : qF' = owner colF j := (heq hF'_mem hbox_j).symm
    have hF_is : owner colF j = qF := heq hqF hF_box
    rw [hF_is] at hq_eq; rw [← hq_eq] at hF_lvl; omega
  have hp_inv : (if j' < qC.iy * (2 * k') + k' then j' + k' else j' - k') = j := by
    dsimp only [j']; split_ifs <;> omega
  have hxF : qF.ix = xF_target := hF_ix j hjC qF hqF hF_lvl hF_box
  have hxF' : qF'.ix = xF_target := hF_ix j' hj'C qF' hF'_mem hF'_lvl hF'_box
  have hkF' : fineK M qF' = k' := by simp only [k', fineK, hF'_lvl, hF_lvl]
  have hyF := (Finset.mem_product.mp hF_box).2
  have hyF' := (Finset.mem_product.mp hF'_box).2
  simp only [ySubBox, Finset.mem_Ico] at hyF hyF'
  rw [hkF'] at hyF'
  change qF.iy * k' ≤ j ∧ j < (qF.iy + 1) * k' at hyF
  change qF'.iy * k' ≤ j' ∧ j' < (qF'.iy + 1) * k' at hyF'
  refine ⟨hj'C, hoC, hp_inv, hF'_mem, ?_⟩
  by_cases hlt : j < qC.iy * (2 * k') + k'
  · have hj'_eq : j' = j + k' := ite_eq_left_iff.mpr fun h ↦ absurd hlt h
    have hiy : qF.iy = 2 * qC.iy :=
      int_mul_ico_eq hk' (by nlinarith [hjC'.1, hyF.2]) (by nlinarith [hyF.1, hlt])
    have hiy' : qF'.iy = 2 * qC.iy + 1 := int_mul_ico_eq hk'
      (by rw [hj'_eq] at hyF'; nlinarith [hjC'.1, hyF'.2])
      (by rw [hj'_eq] at hyF'; nlinarith [hyF'.1, hlt])
    exact Or.inl ⟨Quadrant.ext hF_lvl hxF hiy, Quadrant.ext hF'_lvl hxF' hiy'⟩
  · have hj'_eq : j' = j - k' := ite_eq_right_iff.mpr fun h ↦ absurd h hlt
    have hge : qC.iy * (2 * k') + k' ≤ j := not_lt.mp hlt
    have hiy : qF.iy = 2 * qC.iy + 1 :=
      int_mul_ico_eq hk' (by nlinarith [hyF.2, hge]) (by nlinarith [hyF.1, hjC'.2])
    have hiy' : qF'.iy = 2 * qC.iy := int_mul_ico_eq hk'
      (by rw [hj'_eq] at hyF'; nlinarith [hyF'.2, hge])
      (by rw [hj'_eq] at hyF'; nlinarith [hyF'.1, hjC'.2])
    exact Or.inr ⟨Quadrant.ext hF_lvl hxF hiy, Quadrant.ext hF'_lvl hxF' hiy'⟩

private lemma bdry_slice_eq {L : ℝ} {M : ℕ} {cells : Finset Quadrant}
    (hMc : ∀ q ∈ cells, q.level ≤ M) (jIco : Finset ℤ)
    (hj_sub : ∀ q ∈ cells, ySubBox M q ⊆ jIco)
    (p : Quadrant → Prop) [DecidablePred p] (F : Quadrant → ℝ) (iEdge : ℤ)
    (xEdge : Quadrant → ℤ)
    (hbd : ∀ q ∈ cells, xEdge q = iEdge ↔ p q) :
    (L / (2 : ℝ) ^ M) * ∑ j ∈ jIco, ∑ q ∈ cells,
        (if iEdge = xEdge q ∧ j ∈ ySubBox M q then F q else 0) =
      ∑ q ∈ cells with p q, quadrantWidth L q * F q := by
  rw [Finset.sum_comm]
  have hq_eq : ∑ q ∈ cells, ∑ j ∈ jIco,
      (if iEdge = xEdge q ∧ j ∈ ySubBox M q then F q else 0) =
      ∑ q ∈ cells, if p q then (fineK M q : ℝ) * F q else 0 := by
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    by_cases hp : p q
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hp h)]
      have hed : iEdge = xEdge q := ((hbd q hq).mpr hp).symm
      calc ∑ j ∈ jIco, (if iEdge = xEdge q ∧ j ∈ ySubBox M q then F q else 0)
          = ∑ j ∈ jIco, (if j ∈ ySubBox M q then F q else 0) :=
            Finset.sum_congr rfl fun j _ ↦ by simp [hed]
        _ = ((jIco ∩ ySubBox M q).card : ℝ) * F q := by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.sum_const, nsmul_eq_mul]
        _ = (fineK M q : ℝ) * F q := by
            rw [show ((jIco ∩ ySubBox M q).card : ℝ) = fineK M q by
              rw [Finset.inter_eq_right.mpr (hj_sub q hq), ySubBox, Int.card_Ico,
                show (q.iy + 1) * fineK M q - q.iy * fineK M q = fineK M q by ring]
              exact_mod_cast Int.toNat_of_nonneg (fineK_pos M q).le]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hp)]
      exact Finset.sum_eq_zero fun j _ ↦
        ite_eq_right_iff.mpr fun h ↦ absurd ((hbd q hq).mp h.1.symm) hp
  rw [hq_eq, ← Finset.sum_filter (p := p), Finset.mul_sum]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  rw [width_eq_fineK (L := L) (hMc q (Finset.mem_filter.mp hq).1)]; ring

private noncomputable def boxOwner (cells : Finset Quadrant) (M : ℕ) (root : Quadrant)
    (i j : ℤ) : Quadrant :=
  if h : ∃ q ∈ cells, (i, j) ∈ qSubBox M q then h.choose else root

private lemma boxOwner_spec {cells : Finset Quadrant} {M : ℕ} {root : Quadrant}
    (hbi : cells.biUnion (qSubBox M) = qSubBox M root) {i j : ℤ}
    (hij : (i, j) ∈ qSubBox M root) :
    boxOwner cells M root i j ∈ cells ∧ (i, j) ∈ qSubBox M (boxOwner cells M root i j) := by
  have hex : ∃ q ∈ cells, (i, j) ∈ qSubBox M q := Finset.mem_biUnion.mp (hbi.symm ▸ hij)
  have h : ∃ h1 : ∃ q ∈ cells, (i, j) ∈ qSubBox M q, boxOwner cells M root i j = h1.choose := by
    refine ⟨hex, ?_⟩; dsimp only [boxOwner]; split
    · rfl
    · exact absurd hex ‹_›
  rcases h with ⟨h1, heq⟩; rw [heq]; exact h1.choose_spec

private lemma boxOwner_eq {cells : Finset Quadrant} {M : ℕ} {root : Quadrant}
    (hdisj : (cells : Set Quadrant).PairwiseDisjoint (qSubBox M))
    (hbi : cells.biUnion (qSubBox M) = qSubBox M root) {q : Quadrant} (hq : q ∈ cells)
    {i j : ℤ} (hij : (i, j) ∈ qSubBox M q) : boxOwner cells M root i j = q := by
  obtain ⟨ho_m, ho_b⟩ := boxOwner_spec hbi (hbi ▸ Finset.mem_biUnion.mpr ⟨q, hq, hij⟩)
  by_contra hne; exact Finset.disjoint_left.mp (hdisj ho_m hq hne) ho_b hij

private lemma edgeAdj_of {L : ℝ} (hL : 0 < L) {root : Quadrant} {cells : Finset Quadrant}
    {M : ℕ} (hMc : ∀ q ∈ cells, q.level ≤ M)
    (hdisj : (cells : Set Quadrant).PairwiseDisjoint (qSubBox M))
    (hbi : cells.biUnion (qSubBox M) = qSubBox M root)
    {iEdge j : ℤ} (hmL : (iEdge - 1, j) ∈ qSubBox M root) (hmR : (iEdge, j) ∈ qSubBox M root)
    (hne : boxOwner cells M root (iEdge - 1) j ≠ boxOwner cells M root iEdge j) :
    QuadrantAdjacent (boxOwner cells M root (iEdge - 1) j) (boxOwner cells M root iEdge j) ∧
      ((boxOwner cells M root (iEdge - 1) j).ix + 1) *
        fineK M (boxOwner cells M root (iEdge - 1) j) = iEdge ∧
      (boxOwner cells M root iEdge j).ix * fineK M (boxOwner cells M root iEdge j) = iEdge := by
  let wM := L / (2 : ℝ) ^ M
  have hwM : 0 < wM := div_pos hL (pow_pos (by norm_num) _)
  obtain ⟨hLm, hLb⟩ := boxOwner_spec hbi hmL; obtain ⟨hRm, hRb⟩ := boxOwner_spec hbi hmR
  simp only [qSubBox, ySubBox, Finset.mem_product, Finset.mem_Ico] at hLb hRb
  have hRx : ((boxOwner cells M root (iEdge - 1) j).ix + 1) *
      fineK M (boxOwner cells M root (iEdge - 1) j) = iEdge := by
    by_contra hne_x
    exact hne (boxOwner_eq hdisj hbi hLm (Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr
      ⟨by omega, by omega⟩, Finset.mem_Ico.mpr hLb.2⟩)).symm
  have hLx : (boxOwner cells M root iEdge j).ix *
      fineK M (boxOwner cells M root iEdge j) = iEdge := by
    by_contra hne_x
    exact hne (boxOwner_eq hdisj hbi hRm (Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr
      ⟨by omega, by omega⟩, Finset.mem_Ico.mpr hRb.2⟩))
  have hrect : ∀ {q : Quadrant}, q ∈ cells →
      q.ix * fineK M q ≤ iEdge → iEdge ≤ (q.ix + 1) * fineK M q →
      q.iy * fineK M q ≤ j → j < (q.iy + 1) * fineK M q →
      ((iEdge : ℝ) * wM, ((j : ℝ) + 1 / 2) * wM) ∈ quadrantRect L q := by
    intro q hq hx1 hx2 hy1 hy2
    rw [mem_quadrantRect_iff, width_eq_fineK (L := L) (hMc _ hq)]
    change _ ≤ (iEdge : ℝ) * wM ∧ (iEdge : ℝ) * wM ≤ _ ∧
      _ ≤ ((j : ℝ) + 1 / 2) * wM ∧ ((j : ℝ) + 1 / 2) * wM ≤ _
    have hcm : ∀ a : ℝ, a * (fineK M q * wM) = (a * fineK M q) * wM := fun _ ↦ by ring
    rw [hcm, hcm, hcm, hcm]
    have r1 : (q.ix : ℝ) * fineK M q ≤ iEdge := by exact_mod_cast hx1
    have r2 : (iEdge : ℝ) ≤ (q.ix + 1 : ℝ) * fineK M q := by exact_mod_cast hx2
    have r3 : (q.iy : ℝ) * fineK M q ≤ j := by exact_mod_cast hy1
    have r4 : (j : ℝ) + 1 ≤ (q.iy + 1 : ℝ) * fineK M q := by
      exact_mod_cast Int.lt_iff_add_one_le.mp hy2
    exact ⟨mul_le_mul_of_nonneg_right (by linarith) hwM.le,
      mul_le_mul_of_nonneg_right (by linarith) hwM.le,
      mul_le_mul_of_nonneg_right (by linarith) hwM.le,
      mul_le_mul_of_nonneg_right (by linarith) hwM.le⟩
  refine ⟨(quadrantAdjacent_iff_rect_inter hL _ _).mpr
    ⟨hne, _, hrect hLm (by omega) (by omega) hLb.2.1 hLb.2.2,
      hrect hRm (by omega) (by omega) hRb.2.1 hRb.2.2⟩, hRx, hLx⟩

private noncomputable def slicePartner (cells : Finset Quadrant) (M : ℕ) (root : Quadrant)
    (iEdge j : ℤ) : ℤ :=
  let qL := boxOwner cells M root (iEdge - 1) j
  let qR := boxOwner cells M root iEdge j
  if qL = qR ∨ qL.level = qR.level then j
  else if qL.level + 1 = qR.level then
    let k' := fineK M qR; if j < qL.iy * (2 * k') + k' then j + k' else j - k'
  else
    let k' := fineK M qL; if j < qR.iy * (2 * k') + k' then j + k' else j - k'

private lemma slicePartner_self {cells : Finset Quadrant} {M : ℕ} {root : Quadrant} {iEdge j : ℤ}
    (h : boxOwner cells M root (iEdge - 1) j = boxOwner cells M root iEdge j ∨
      (boxOwner cells M root (iEdge - 1) j).level = (boxOwner cells M root iEdge j).level) :
    slicePartner cells M root iEdge j = j := by simp [slicePartner, h]

private lemma slicePartner_lt {cells : Finset Quadrant} {M : ℕ} {root : Quadrant} {iEdge j : ℤ}
    (hne : boxOwner cells M root (iEdge - 1) j ≠ boxOwner cells M root iEdge j)
    (hlvl : (boxOwner cells M root (iEdge - 1) j).level + 1 =
      (boxOwner cells M root iEdge j).level) :
    let qL := boxOwner cells M root (iEdge - 1) j
    let k' := fineK M (boxOwner cells M root iEdge j)
    slicePartner cells M root iEdge j = if j < qL.iy * (2 * k') + k' then j + k' else j - k' := by
  have h1 : ¬(boxOwner cells M root (iEdge - 1) j = boxOwner cells M root iEdge j ∨
      (boxOwner cells M root (iEdge - 1) j).level = (boxOwner cells M root iEdge j).level) :=
    not_or.mpr ⟨hne, by omega⟩
  simp [slicePartner, h1, hlvl]

private lemma slicePartner_gt {cells : Finset Quadrant} {M : ℕ} {root : Quadrant} {iEdge j : ℤ}
    (hne : boxOwner cells M root (iEdge - 1) j ≠ boxOwner cells M root iEdge j)
    (hlvl : (boxOwner cells M root iEdge j).level + 1 =
      (boxOwner cells M root (iEdge - 1) j).level) :
    let qR := boxOwner cells M root iEdge j
    let k' := fineK M (boxOwner cells M root (iEdge - 1) j)
    slicePartner cells M root iEdge j = if j < qR.iy * (2 * k') + k' then j + k' else j - k' := by
  have h1 : ¬(boxOwner cells M root (iEdge - 1) j = boxOwner cells M root iEdge j ∨
      (boxOwner cells M root (iEdge - 1) j).level = (boxOwner cells M root iEdge j).level) :=
    not_or.mpr ⟨hne, by omega⟩
  have h2 : (boxOwner cells M root (iEdge - 1) j).level + 1 ≠
      (boxOwner cells M root iEdge j).level := by omega
  simp [slicePartner, h1, h2]

private lemma coarseFine_cancel_pair {L : ℝ} (hL : 0 < L) {root : Quadrant}
    {cells : Finset Quadrant} (hbal : IsWellBalanced cells) {M : ℕ}
    (hMc : ∀ q ∈ cells, q.level ≤ M)
    (hdisj : (cells : Set Quadrant).PairwiseDisjoint (qSubBox M))
    (hbi : cells.biUnion (qSubBox M) = qSubBox M root)
    (hy_sub : ∀ q ∈ cells, ySubBox M q ⊆ ySubBox M root)
    {iEdge j colC colF xF_target : ℤ} (hj : j ∈ ySubBox M root)
    (hmem_L : ∀ j' ∈ ySubBox M root, (iEdge - 1, j') ∈ qSubBox M root)
    (hmem_R : ∀ j' ∈ ySubBox M root, (iEdge, j') ∈ qSubBox M root)
    (hcol_pair : colC = iEdge - 1 ∧ colF = iEdge ∨ colC = iEdge ∧ colF = iEdge - 1)
    (hsame : boxOwner cells M root (iEdge - 1) j ≠ boxOwner cells M root iEdge j)
    (hF_lvl : (boxOwner cells M root colF j).level = (boxOwner cells M root colC j).level + 1)
    (hF_ix : ∀ j0 ∈ ySubBox M (boxOwner cells M root colC j), ∀ q ∈ cells,
      q.level = (boxOwner cells M root colC j).level + 1 →
      (colF, j0) ∈ qSubBox M q → q.ix = xF_target) :
    let qC := boxOwner cells M root colC j
    let qF := boxOwner cells M root colF j
    let k' := fineK M qF
    let j' := if j < qC.iy * (2 * k') + k' then j + k' else j - k'
    let qF' := boxOwner cells M root colF j'
    j' ∈ ySubBox M root ∧ slicePartner cells M root iEdge j = j' ∧
      slicePartner cells M root iEdge j' = j ∧
      boxOwner cells M root colC j' = qC ∧
      ((boxOwner cells M root (iEdge - 1) j').ix + 1) *
        fineK M (boxOwner cells M root (iEdge - 1) j') = iEdge ∧
      (boxOwner cells M root iEdge j').ix * fineK M (boxOwner cells M root iEdge j') = iEdge ∧
      qF' ∈ cells ∧
      (qF = ⟨qC.level + 1, xF_target, 2 * qC.iy⟩ ∧
          qF' = ⟨qC.level + 1, xF_target, 2 * qC.iy + 1⟩ ∨
        qF = ⟨qC.level + 1, xF_target, 2 * qC.iy + 1⟩ ∧
          qF' = ⟨qC.level + 1, xF_target, 2 * qC.iy⟩) := by
  have hcol_root : ∀ c, c = colC ∨ c = colF → ∀ j' ∈ ySubBox M root, (c, j') ∈ qSubBox M root := by
    intro c hc j' hj'; rcases hcol_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hc with rfl | rfl
    · exact hmem_L j' hj'
    · exact hmem_R j' hj'
    · exact hmem_R j' hj'
    · exact hmem_L j' hj'
  obtain ⟨hCm, hCb⟩ := boxOwner_spec hbi (hcol_root colC (Or.inl rfl) j hj)
  obtain ⟨hFm, hFb⟩ := boxOwner_spec hbi (hcol_root colF (Or.inr rfl) j hj)
  have hcolC : ∀ j' ∈ ySubBox M (boxOwner cells M root colC j),
      (colC, j') ∈ qSubBox M (boxOwner cells M root colC j) := fun j' hj' ↦ by
    have hx := (Finset.mem_product.mp hCb).1; exact Finset.mem_product.mpr ⟨hx, hj'⟩
  have hj'_sub := hy_sub _ hCm
  have hF_ne : ∀ j' ∈ ySubBox M (boxOwner cells M root colC j),
      boxOwner cells M root colF j' ≠ boxOwner cells M root colC j := fun j' hj' hqeq ↦ by
    have hb := (boxOwner_spec hbi (hcol_root colF (Or.inr rfl) j' (hj'_sub hj'))).2
    rw [hqeq] at hb
    have hq_eq : boxOwner cells M root colF j = boxOwner cells M root colC j :=
      boxOwner_eq hdisj hbi hCm (Finset.mem_product.mpr
        ⟨(Finset.mem_product.mp hb).1, (Finset.mem_product.mp hCb).2⟩)
    rcases hcol_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hsame hq_eq.symm
    · exact hsame hq_eq
  have hne_of : ∀ j' ∈ ySubBox M (boxOwner cells M root colC j),
      boxOwner cells M root (iEdge - 1) j' ≠ boxOwner cells M root iEdge j' := fun j' hj' ↦ by
    have hoC := boxOwner_eq hdisj hbi hCm (hcolC j' hj')
    rcases hcol_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hoC]; exact (hF_ne j' hj').symm
    · rw [hoC]; exact hF_ne j' hj'
  have hF_adj : ∀ j' ∈ ySubBox M (boxOwner cells M root colC j),
      QuadrantAdjacent (boxOwner cells M root colC j) (boxOwner cells M root colF j') :=
    fun j' hj' ↦ by
      have hadj' := (edgeAdj_of hL hMc hdisj hbi (hmem_L j' (hj'_sub hj'))
        (hmem_R j' (hj'_sub hj')) (hne_of j' hj')).1
      have hoC := boxOwner_eq hdisj hbi hCm (hcolC j' hj')
      rcases hcol_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rwa [hoC] at hadj'
      · rw [hoC] at hadj'; rw [quadrantAdjacent_iff_int] at hadj' ⊢
        exact ⟨hadj'.1.symm, hadj'.2.2.1, hadj'.2.1, hadj'.2.2.2.2, hadj'.2.2.2.1⟩
  rcases coarseFine_half_match (j := j) hbal hMc (boxOwner cells M root)
    (fun _ _ h ↦ boxOwner_spec hbi h) (fun {q} hq {a b} hbox ↦ boxOwner_eq hdisj hbi hq hbox)
    hCm hFm hF_lvl ((Finset.mem_product.mp hCb).2 : j ∈ _) hFb hcolC
    (fun j' hj' ↦ hcol_root colF (Or.inr rfl) j' (hj'_sub hj')) hF_ne hF_adj hF_ix with
    ⟨hj'C, hoC', hp_rev, hF'_m, hcoords⟩
  let qC := boxOwner cells M root colC j
  let k' := fineK M (boxOwner cells M root colF j)
  let j' := if j < qC.iy * (2 * k') + k' then j + k' else j - k'
  have hmem_j' : j' ∈ ySubBox M root := hj'_sub hj'C
  obtain ⟨_, hRx', hLx'⟩ := edgeAdj_of hL hMc hdisj hbi (hmem_L j' hmem_j') (hmem_R j' hmem_j')
    (hne_of j' hj'C)
  have hF'_lvl : (boxOwner cells M root colF j').level = qC.level + 1 := by
    rcases hcoords with ⟨_, h⟩ | ⟨_, h⟩ <;> exact (congrArg Quadrant.level h).trans rfl
  have hk'_eq : fineK M (boxOwner cells M root colF j') = k' := by
    dsimp only [qC] at hF'_lvl; simp only [k', fineK, hF'_lvl, hF_lvl]
  rcases hcol_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨hmem_j', slicePartner_lt hsame hF_lvl.symm, ?_, hoC', hRx', hLx', hF'_m, hcoords⟩
    rw [slicePartner_lt (hne_of j' hj'C) (by rw [hoC', hF'_lvl]), hoC', hk'_eq]; exact hp_rev
  · refine ⟨hmem_j', slicePartner_gt hsame hF_lvl.symm, ?_, hoC', hRx', hLx', hF'_m, hcoords⟩
    rw [slicePartner_gt (hne_of j' hj'C) (by rw [hoC', hF'_lvl]), hoC', hk'_eq]; exact hp_rev

private lemma slice_flux_cancel {L : ℝ} (hL : 0 < L) {root : Quadrant} {cells : Finset Quadrant}
    (hbal : IsWellBalanced cells) {M : ℕ} (hMc : ∀ q ∈ cells, q.level ≤ M)
    (hdisj : (cells : Set Quadrant).PairwiseDisjoint (qSubBox M))
    (hbi : cells.biUnion (qSubBox M) = qSubBox M root)
    {fL fR : Quadrant → ℝ} (hvert : IsVerticalConservativeFlux cells fL fR)
    (hy_sub : ∀ q ∈ cells, ySubBox M q ⊆ ySubBox M root)
    {iEdge : ℤ} (hi1 : root.ix * fineK M root + 1 ≤ iEdge)
    (hi2 : iEdge < (root.ix + 1) * fineK M root) :
    ∑ j ∈ ySubBox M root, ∑ q ∈ cells,
      ((if iEdge = (q.ix + 1) * fineK M q ∧ j ∈ ySubBox M q then fR q else 0) -
        (if iEdge = q.ix * fineK M q ∧ j ∈ ySubBox M q then fL q else 0)) = 0 := by
  let δ : ℤ → ℝ := fun j ↦
    (if iEdge = ((boxOwner cells M root (iEdge - 1) j).ix + 1) *
        fineK M (boxOwner cells M root (iEdge - 1) j) then
        fR (boxOwner cells M root (iEdge - 1) j) else 0) -
      (if iEdge = (boxOwner cells M root iEdge j).ix *
          fineK M (boxOwner cells M root iEdge j) then
        fL (boxOwner cells M root iEdge j) else 0)
  have hite : ∀ {c : Prop} [Decidable c] {a b : ℝ}, c → (if c then a else b) = a := fun h ↦ by
    split_ifs; rfl
  have hmem_L : ∀ j ∈ ySubBox M root, (iEdge - 1, j) ∈ qSubBox M root := fun j hj ↦
    Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hj⟩
  have hmem_R : ∀ j ∈ ySubBox M root, (iEdge, j) ∈ qSubBox M root := fun j hj ↦
    Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hj⟩
  have hsum_δ : ∑ j ∈ ySubBox M root, ∑ q ∈ cells,
      ((if iEdge = (q.ix + 1) * fineK M q ∧ j ∈ ySubBox M q then fR q else 0) -
        (if iEdge = q.ix * fineK M q ∧ j ∈ ySubBox M q then fL q else 0)) =
      ∑ j ∈ ySubBox M root, δ j := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.sum_sub_distrib]
    obtain ⟨hLm, hLb⟩ := boxOwner_spec hbi (hmem_L j hj)
    obtain ⟨hRm, hRb⟩ := boxOwner_spec hbi (hmem_R j hj)
    have hR_eq : ∑ q ∈ cells, (if iEdge = (q.ix + 1) * fineK M q ∧ j ∈ ySubBox M q then
        fR q else 0) = if iEdge = ((boxOwner cells M root (iEdge - 1) j).ix + 1) *
          fineK M (boxOwner cells M root (iEdge - 1) j) then
            fR (boxOwner cells M root (iEdge - 1) j) else 0 := by
      rw [Finset.sum_eq_single (boxOwner cells M root (iEdge - 1) j)]
      · simp [(Finset.mem_product.mp hLb).2]
      · intro q hq hne; rw [ite_eq_right_iff]; rintro ⟨hix, hjy⟩
        exact absurd (boxOwner_eq hdisj hbi hq (Finset.mem_product.mpr
          ⟨Finset.mem_Ico.mpr ⟨by have := fineK_pos M q; nlinarith [hix], by omega⟩, hjy⟩)).symm hne
      · intro hna; exact absurd hLm hna
    have hL_eq : ∑ q ∈ cells, (if iEdge = q.ix * fineK M q ∧ j ∈ ySubBox M q then
        fL q else 0) = if iEdge = (boxOwner cells M root iEdge j).ix *
          fineK M (boxOwner cells M root iEdge j) then
            fL (boxOwner cells M root iEdge j) else 0 := by
      rw [Finset.sum_eq_single (boxOwner cells M root iEdge j)]
      · simp [(Finset.mem_product.mp hRb).2]
      · intro q hq hne; rw [ite_eq_right_iff]; rintro ⟨hix, hjy⟩
        exact absurd (boxOwner_eq hdisj hbi hq (Finset.mem_product.mpr
          ⟨Finset.mem_Ico.mpr ⟨by omega, by have := fineK_pos M q; nlinarith [hix]⟩, hjy⟩)).symm hne
      · intro hna; exact absurd hRm hna
    rw [hR_eq, hL_eq]
  rw [hsum_δ]
  have hp_props : ∀ j ∈ ySubBox M root,
      slicePartner cells M root iEdge j ∈ ySubBox M root ∧
      slicePartner cells M root iEdge (slicePartner cells M root iEdge j) = j ∧
      δ j + δ (slicePartner cells M root iEdge j) = 0 := by
    intro j hj
    by_cases hsame : boxOwner cells M root (iEdge - 1) j = boxOwner cells M root iEdge j
    · have hpj := slicePartner_self (Or.inl hsame)
      obtain ⟨_, hLb⟩ := boxOwner_spec hbi (hmem_L j hj)
      obtain ⟨_, hRb⟩ := boxOwner_spec hbi (hmem_R j hj)
      have hLb' := hLb; rw [hsame] at hLb'
      simp only [qSubBox, Finset.mem_product, Finset.mem_Ico] at hLb' hRb
      have h1 : iEdge ≠ ((boxOwner cells M root (iEdge - 1) j).ix + 1) *
          fineK M (boxOwner cells M root (iEdge - 1) j) := by rw [hsame]; omega
      have h2 : iEdge ≠ (boxOwner cells M root iEdge j).ix *
          fineK M (boxOwner cells M root iEdge j) := by omega
      have hδ0 : δ j = 0 := by
        dsimp only [δ]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1), ite_eq_right_iff.mpr (fun h ↦ absurd h h2),
          sub_zero]
      rw [hpj, hδ0]; exact ⟨hj, hpj, by ring⟩
    obtain ⟨hadj, hRx, hLx⟩ := edgeAdj_of hL hMc hdisj hbi (hmem_L j hj) (hmem_R j hj) hsame
    obtain ⟨hLm, hLb⟩ := boxOwner_spec hbi (hmem_L j hj)
    obtain ⟨hRm, hRb⟩ := boxOwner_spec hbi (hmem_R j hj)
    have hbalLR := hbal _ hLm _ hRm hadj
    rcases lt_trichotomy (boxOwner cells M root (iEdge - 1) j).level
        (boxOwner cells M root iEdge j).level with hlt | heq_l | hgt
    · have hR_lvl : (boxOwner cells M root iEdge j).level =
          (boxOwner cells M root (iEdge - 1) j).level + 1 := by omega
      have hkC : fineK M (boxOwner cells M root (iEdge - 1) j) =
          2 * fineK M (boxOwner cells M root iEdge j) := by
        simp only [fineK]; have := hMc _ hRm
        rw [show M - (boxOwner cells M root (iEdge - 1) j).level =
          M - (boxOwner cells M root iEdge j).level + 1 by omega, pow_succ']
      have hF_ix : ∀ j0 ∈ ySubBox M (boxOwner cells M root (iEdge - 1) j), ∀ q ∈ cells,
          q.level = (boxOwner cells M root (iEdge - 1) j).level + 1 →
          (iEdge, j0) ∈ qSubBox M q →
          q.ix = 2 * ((boxOwner cells M root (iEdge - 1) j).ix + 1) := by
        intro j0 hj0 q hqm hql hqb
        have hqeq := boxOwner_eq hdisj hbi hqm hqb
        have hne_j0 : boxOwner cells M root (iEdge - 1) j0 ≠ boxOwner cells M root iEdge j0 := by
          have hb0 : (iEdge - 1, j0) ∈ qSubBox M (boxOwner cells M root (iEdge - 1) j) :=
            Finset.mem_product.mpr ⟨(Finset.mem_product.mp hLb).1, hj0⟩
          rw [boxOwner_eq hdisj hbi hLm hb0]
          intro h; have hb := (boxOwner_spec hbi (hmem_R j0 (hy_sub _ hLm hj0))).2
          rw [← h, qSubBox, Finset.mem_product, Finset.mem_Ico] at hb; omega
        have hLxq := (edgeAdj_of hL hMc hdisj hbi (hmem_L j0 (hy_sub _ hLm hj0))
          (hmem_R j0 (hy_sub _ hLm hj0)) hne_j0).2.2
        rw [hqeq] at hLxq
        have hkq : fineK M q = fineK M (boxOwner cells M root iEdge j) := by
          simp only [fineK, hql, hR_lvl]
        exact Int.eq_of_mul_eq_mul_right (fineK_pos M _).ne'
          (calc q.ix * fineK M (boxOwner cells M root iEdge j) = q.ix * fineK M q := by rw [hkq]
            _ = iEdge := hLxq
            _ = ((boxOwner cells M root (iEdge - 1) j).ix + 1) *
                  fineK M (boxOwner cells M root (iEdge - 1) j) := hRx.symm
            _ = _ := by rw [hkC]; ring)
      rcases coarseFine_cancel_pair hL hbal hMc hdisj hbi hy_sub hj hmem_L hmem_R
          (Or.inl ⟨rfl, rfl⟩) hsame hR_lvl hF_ix with
        ⟨hmem_j', hp_val, hp_inv, hoL', hRx', hLx', hR'_m, hcoords⟩
      rw [hp_val]; refine ⟨hmem_j', hp_inv, ?_⟩
      let j' := if j < (boxOwner cells M root (iEdge - 1) j).iy *
          (2 * fineK M (boxOwner cells M root iEdge j)) +
          fineK M (boxOwner cells M root iEdge j)
        then j + fineK M (boxOwner cells M root iEdge j)
        else j - fineK M (boxOwner cells M root iEdge j)
      have hδj : δ j = fR (boxOwner cells M root (iEdge - 1) j) -
          fL (boxOwner cells M root iEdge j) := by dsimp only [δ]; rw [hite hRx.symm, hite hLx.symm]
      have hδj' : δ j' = fR (boxOwner cells M root (iEdge - 1) j) -
          fL (boxOwner cells M root iEdge j') := by
        dsimp only [δ]; rw [hite hRx'.symm, hite hLx'.symm, hoL']
      have hcf : fR (boxOwner cells M root (iEdge - 1) j) = conservativeFixFlux
          (fL ⟨(boxOwner cells M root (iEdge - 1) j).level + 1,
            2 * ((boxOwner cells M root (iEdge - 1) j).ix + 1),
            2 * (boxOwner cells M root (iEdge - 1) j).iy⟩)
          (fL ⟨(boxOwner cells M root (iEdge - 1) j).level + 1,
            2 * ((boxOwner cells M root (iEdge - 1) j).ix + 1),
            2 * (boxOwner cells M root (iEdge - 1) j).iy + 1⟩) := by
        rcases hcoords with ⟨h0, h1⟩ | ⟨h1, h0⟩
        · exact hvert.2.1 _ hLm (h0 ▸ hRm) (h1 ▸ hR'_m)
        · exact hvert.2.1 _ hLm (h0 ▸ hR'_m) (h1 ▸ hRm)
      rw [hδj, hδj', hcf, conservativeFixFlux_def]
      rcases hcoords with ⟨h0, h1⟩ | ⟨h1, h0⟩ <;> [rw [h0, h1]; rw [h0, h1]] <;> ring
    · have hpj := slicePartner_self (Or.inr heq_l)
      have hk_eq : fineK M (boxOwner cells M root iEdge j) =
          fineK M (boxOwner cells M root (iEdge - 1) j) := by simp only [fineK, heq_l]
      have hix : (boxOwner cells M root iEdge j).ix =
          (boxOwner cells M root (iEdge - 1) j).ix + 1 :=
        Int.eq_of_mul_eq_mul_right (fineK_pos M _).ne'
          (calc (boxOwner cells M root iEdge j).ix * fineK M (boxOwner cells M root (iEdge - 1) j)
              = (boxOwner cells M root iEdge j).ix *
                  fineK M (boxOwner cells M root iEdge j) := by rw [hk_eq]
            _ = iEdge := hLx
            _ = ((boxOwner cells M root (iEdge - 1) j).ix + 1) *
                  fineK M (boxOwner cells M root (iEdge - 1) j) := hRx.symm)
      have hLy := Finset.mem_Ico.mp (Finset.mem_product.mp hLb).2
      have hRy := Finset.mem_Ico.mp (Finset.mem_product.mp hRb).2
      dsimp only at hLy hRy; rw [hk_eq] at hRy
      have hiy : (boxOwner cells M root iEdge j).iy = (boxOwner cells M root (iEdge - 1) j).iy :=
        int_mul_ico_eq (fineK_pos M (boxOwner cells M root (iEdge - 1) j))
          (by linarith [hLy.1, hRy.2]) (by linarith [hRy.1, hLy.2])
      have hReq : boxOwner cells M root iEdge j =
          ⟨(boxOwner cells M root (iEdge - 1) j).level,
            (boxOwner cells M root (iEdge - 1) j).ix + 1,
            (boxOwner cells M root (iEdge - 1) j).iy⟩ := Quadrant.ext heq_l.symm hix hiy
      have hfl := hvert.1 _ hLm (hReq ▸ hRm)
      have hδ0 : δ j = 0 := by
        dsimp only [δ]; rw [hite hRx.symm, hite hLx.symm, hReq, hfl, sub_self]
      rw [hpj, hδ0]; exact ⟨hj, hpj, by ring⟩
    · have hL_lvl : (boxOwner cells M root (iEdge - 1) j).level =
          (boxOwner cells M root iEdge j).level + 1 := by omega
      have hkC : fineK M (boxOwner cells M root iEdge j) =
          2 * fineK M (boxOwner cells M root (iEdge - 1) j) := by
        simp only [fineK]; have := hMc _ hLm
        rw [show M - (boxOwner cells M root iEdge j).level =
          M - (boxOwner cells M root (iEdge - 1) j).level + 1 by omega, pow_succ']
      have hF_ix : ∀ j0 ∈ ySubBox M (boxOwner cells M root iEdge j), ∀ q ∈ cells,
          q.level = (boxOwner cells M root iEdge j).level + 1 →
          (iEdge - 1, j0) ∈ qSubBox M q →
          q.ix = 2 * (boxOwner cells M root iEdge j).ix - 1 := by
        intro j0 hj0 q hqm hql hqb
        have hqeq := boxOwner_eq hdisj hbi hqm hqb
        have hne_j0 : boxOwner cells M root (iEdge - 1) j0 ≠ boxOwner cells M root iEdge j0 := by
          have hb0 : (iEdge, j0) ∈ qSubBox M (boxOwner cells M root iEdge j) :=
            Finset.mem_product.mpr ⟨(Finset.mem_product.mp hRb).1, hj0⟩
          rw [boxOwner_eq hdisj hbi hRm hb0]
          intro h; have hb := (boxOwner_spec hbi (hmem_L j0 (hy_sub _ hRm hj0))).2
          rw [h, qSubBox, Finset.mem_product, Finset.mem_Ico] at hb; omega
        have hRxq := (edgeAdj_of hL hMc hdisj hbi (hmem_L j0 (hy_sub _ hRm hj0))
          (hmem_R j0 (hy_sub _ hRm hj0)) hne_j0).2.1
        rw [hqeq] at hRxq
        have hkq : fineK M q = fineK M (boxOwner cells M root (iEdge - 1) j) := by
          simp only [fineK, hql, hL_lvl]
        have hmul : (q.ix + 1) * fineK M (boxOwner cells M root (iEdge - 1) j) =
            (2 * (boxOwner cells M root iEdge j).ix) *
              fineK M (boxOwner cells M root (iEdge - 1) j) :=
          calc (q.ix + 1) * fineK M (boxOwner cells M root (iEdge - 1) j)
              = (q.ix + 1) * fineK M q := by rw [hkq]
            _ = iEdge := hRxq
            _ = (boxOwner cells M root iEdge j).ix *
                  fineK M (boxOwner cells M root iEdge j) := hLx.symm
            _ = (2 * (boxOwner cells M root iEdge j).ix) *
                  fineK M (boxOwner cells M root (iEdge - 1) j) := by rw [hkC]; ring
        have := Int.eq_of_mul_eq_mul_right (fineK_pos M _).ne' hmul
        omega
      rcases coarseFine_cancel_pair hL hbal hMc hdisj hbi hy_sub hj hmem_L hmem_R
          (Or.inr ⟨rfl, rfl⟩) hsame hL_lvl hF_ix with
        ⟨hmem_j', hp_val, hp_inv, hoR', hRx', hLx', hL'_m, hcoords⟩
      rw [hp_val]; refine ⟨hmem_j', hp_inv, ?_⟩
      let j' := if j < (boxOwner cells M root iEdge j).iy *
          (2 * fineK M (boxOwner cells M root (iEdge - 1) j)) +
          fineK M (boxOwner cells M root (iEdge - 1) j)
        then j + fineK M (boxOwner cells M root (iEdge - 1) j)
        else j - fineK M (boxOwner cells M root (iEdge - 1) j)
      have hδj : δ j = fR (boxOwner cells M root (iEdge - 1) j) -
          fL (boxOwner cells M root iEdge j) := by dsimp only [δ]; rw [hite hRx.symm, hite hLx.symm]
      have hδj' : δ j' = fR (boxOwner cells M root (iEdge - 1) j') -
          fL (boxOwner cells M root iEdge j) := by
        dsimp only [δ]; rw [hite hRx'.symm, hite hLx'.symm, hoR']
      have hcf : fL (boxOwner cells M root iEdge j) = conservativeFixFlux
          (fR ⟨(boxOwner cells M root iEdge j).level + 1,
            2 * (boxOwner cells M root iEdge j).ix - 1,
            2 * (boxOwner cells M root iEdge j).iy⟩)
          (fR ⟨(boxOwner cells M root iEdge j).level + 1,
            2 * (boxOwner cells M root iEdge j).ix - 1,
            2 * (boxOwner cells M root iEdge j).iy + 1⟩) := by
        rcases hcoords with ⟨h0, h1⟩ | ⟨h1, h0⟩
        · exact hvert.2.2 _ hRm (h0 ▸ hLm) (h1 ▸ hL'_m)
        · exact hvert.2.2 _ hRm (h0 ▸ hL'_m) (h1 ▸ hLm)
      rw [hδj, hδj', hcf, conservativeFixFlux_def]
      rcases hcoords with ⟨h0, h1⟩ | ⟨h1, h0⟩ <;> [rw [h0, h1]; rw [h0, h1]] <;> ring
  have hsum_partner : ∑ j ∈ ySubBox M root, δ (slicePartner cells M root iEdge j) =
      ∑ j ∈ ySubBox M root, δ j :=
    Finset.sum_bij (fun j _ ↦ slicePartner cells M root iEdge j) (fun j hj ↦ (hp_props j hj).1)
      (fun j₁ hj₁ j₂ hj₂ heq ↦ by
        have := congrArg (slicePartner cells M root iEdge) heq
        rwa [(hp_props j₁ hj₁).2.1, (hp_props j₂ hj₂).2.1] at this)
      (fun j hj ↦ ⟨slicePartner cells M root iEdge j, (hp_props j hj).1, (hp_props j hj).2.1⟩)
      (fun _ _ ↦ rfl)
  have hdouble : (2 : ℝ) * ∑ j ∈ ySubBox M root, δ j = 0 := by
    calc (2 : ℝ) * ∑ j ∈ ySubBox M root, δ j =
          ∑ j ∈ ySubBox M root, δ j +
            ∑ j ∈ ySubBox M root, δ (slicePartner cells M root iEdge j) := by
          rw [hsum_partner, two_mul]
      _ = ∑ j ∈ ySubBox M root, (δ j + δ (slicePartner cells M root iEdge j)) := by
          rw [← Finset.sum_add_distrib]
      _ = 0 := Finset.sum_eq_zero fun j hj ↦ (hp_props j hj).2.2
  linarith

private lemma cell_edge_slice_eq {L : ℝ} {M : ℕ} {root : Quadrant} {cells : Finset Quadrant}
    (hMc : ∀ q ∈ cells, q.level ≤ M) (xEdge : Quadrant → ℤ) (F : Quadrant → ℝ)
    {q : Quadrant} (hq : q ∈ cells) (hy_sub : ySubBox M q ⊆ ySubBox M root)
    (hx_mem : xEdge q ∈ Finset.Ico (root.ix * fineK M root) ((root.ix + 1) * fineK M root + 1)) :
    quadrantWidth L q * F q = (L / (2 : ℝ) ^ M) *
      ∑ iEdge ∈ Finset.Ico (root.ix * fineK M root) ((root.ix + 1) * fineK M root + 1),
        ∑ j ∈ ySubBox M root, (if iEdge = xEdge q ∧ j ∈ ySubBox M q then F q else 0) := by
  rw [Finset.sum_eq_single (xEdge q)]
  · have hsum_j : ∑ j ∈ ySubBox M root, (if xEdge q = xEdge q ∧ j ∈ ySubBox M q then F q else 0) =
        (fineK M q : ℝ) * F q := by
      calc ∑ j ∈ ySubBox M root, _ = ∑ j ∈ ySubBox M root, (if j ∈ ySubBox M q then F q else 0) :=
            Finset.sum_congr rfl fun j _ ↦ by simp
        _ = ((ySubBox M root ∩ ySubBox M q).card : ℝ) * F q := by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.sum_const, nsmul_eq_mul]
        _ = (fineK M q : ℝ) * F q := by
            rw [show ((ySubBox M root ∩ ySubBox M q).card : ℝ) = fineK M q by
              rw [Finset.inter_eq_right.mpr hy_sub, ySubBox, Int.card_Ico,
                show (q.iy + 1) * fineK M q - q.iy * fineK M q = fineK M q by ring]
              exact_mod_cast Int.toNat_of_nonneg (fineK_pos M q).le]
    rw [hsum_j, width_eq_fineK (L := L) (hMc q hq)]; ring
  · intro e _ hne; exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.1 hne
  · intro hna; exact absurd hx_mem hna

private lemma vertical_amr_flux_telescoping {L : ℝ} (hL : 0 < L) {root : Quadrant}
    {cells : Finset Quadrant} (hpart : IsQuadtreePartition L root cells)
    (hbal : IsWellBalanced cells) {fL fR : Quadrant → ℝ}
    (hvert : IsVerticalConservativeFlux cells fL fR) :
    ∑ q ∈ cells, quadrantWidth L q * (fR q - fL q) =
      (∑ q ∈ cells with isRightBoundary root q, quadrantWidth L q * fR q) -
        (∑ q ∈ cells with isLeftBoundary root q, quadrantWidth L q * fL q) := by
  let M : ℕ := cells.sup Quadrant.level
  have hcells_ne : cells.Nonempty := by
    obtain ⟨p, hp⟩ := interior_quadrantRect_nonempty hL root
    rcases Set.mem_iUnion₂.mp (hpart.1 ▸ interior_subset hp) with ⟨q, hq, _⟩; exact ⟨q, hq⟩
  have hM_root : root.level ≤ M := by
    obtain ⟨q₀, hq₀⟩ := hcells_ne
    exact (partition_sub_bounds hL hpart hq₀).1.trans (Finset.le_sup (f := Quadrant.level) hq₀)
  have hM_cell : ∀ q ∈ cells, q.level ≤ M := fun q hq ↦ Finset.le_sup (f := Quadrant.level) hq
  let wM : ℝ := L / (2 : ℝ) ^ M
  obtain ⟨hdisj, hbiUnion⟩ := qSubBox_partition hL hpart hM_root hM_cell
  let iMin := root.ix * fineK M root; let iMax := (root.ix + 1) * fineK M root
  let jIco := ySubBox M root
  have hbox_sub : ∀ q ∈ cells, iMin ≤ q.ix * fineK M q ∧
      (q.ix + 1) * fineK M q ≤ iMax ∧ ySubBox M q ⊆ jIco := fun q hq ↦ by
    have hsub := partition_sub_bounds hL hpart hq; have := hM_cell q hq
    have hsplit : fineK M root = (2 : ℤ) ^ (q.level - root.level) * fineK M q := by
      simp only [fineK, ← pow_add]; congr 1; omega
    have hkq := fineK_pos M q
    refine ⟨by dsimp only [iMin]; rw [hsplit, ← mul_assoc]
               exact mul_le_mul_of_nonneg_right hsub.2.1 hkq.le,
      by dsimp only [iMax]; rw [hsplit, ← mul_assoc]
         exact mul_le_mul_of_nonneg_right hsub.2.2.1 hkq.le,
      fun j hj ↦ ?_⟩
    simp only [jIco, ySubBox, Finset.mem_Ico] at hj ⊢; rw [hsplit]
    have h1 := mul_le_mul_of_nonneg_right hsub.2.2.2.1 hkq.le
    have h2 := mul_le_mul_of_nonneg_right hsub.2.2.2.2 hkq.le
    exact ⟨by nlinarith [hj.1], by nlinarith [hj.2]⟩
  have hi_lt : iMin < iMax := by have := fineK_pos M root; dsimp only [iMin, iMax]; nlinarith
  have hsplit_ico : Finset.Ico iMin (iMax + 1) =
      {iMin} ∪ (Finset.Ico (iMin + 1) iMax ∪ {iMax}) := by
    ext i; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_singleton]; omega
  have hdisj1 : Disjoint ({iMin} : Finset ℤ) (Finset.Ico (iMin + 1) iMax ∪ {iMax}) := by
    simp [Finset.disjoint_singleton_left, Finset.mem_Ico]; omega
  have hdisj2 : Disjoint (Finset.Ico (iMin + 1) iMax) ({iMax} : Finset ℤ) := by
    simp [Finset.disjoint_singleton_right, Finset.mem_Ico]
  have hterm_diff : ∀ q ∈ cells, quadrantWidth L q * (fR q - fL q) =
      wM * ∑ iEdge ∈ Finset.Ico iMin (iMax + 1), ∑ j ∈ jIco,
        ((if iEdge = (q.ix + 1) * fineK M q ∧ j ∈ ySubBox M q then fR q else 0) -
          (if iEdge = q.ix * fineK M q ∧ j ∈ ySubBox M q then fL q else 0)) := fun q hq ↦ by
    obtain ⟨hi1, hi2, hj_sub⟩ := hbox_sub q hq; have hkq := fineK_pos M q
    rw [mul_sub,
      cell_edge_slice_eq hM_cell (fun q ↦ (q.ix + 1) * fineK M q) fR hq hj_sub
        (Finset.mem_Ico.mpr ⟨by nlinarith, by nlinarith⟩),
      cell_edge_slice_eq hM_cell (fun q ↦ q.ix * fineK M q) fL hq hj_sub
        (Finset.mem_Ico.mpr ⟨by nlinarith, by nlinarith⟩),
      ← mul_sub]
    dsimp only [iMin, iMax, jIco]; congr 1; simp_rw [← Finset.sum_sub_distrib]
  rw [Finset.sum_congr rfl hterm_diff, ← Finset.mul_sum, Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := cells) (t := jIco)]
  rw [hsplit_ico, Finset.sum_union hdisj1, Finset.sum_union hdisj2, Finset.sum_singleton,
    Finset.sum_singleton]
  have hmid0 : ∑ iEdge ∈ Finset.Ico (iMin + 1) iMax, ∑ j ∈ jIco, ∑ q ∈ cells,
      ((if iEdge = (q.ix + 1) * fineK M q ∧ j ∈ ySubBox M q then fR q else 0) -
        (if iEdge = q.ix * fineK M q ∧ j ∈ ySubBox M q then fL q else 0)) = 0 :=
    Finset.sum_eq_zero fun iEdge hiEdge ↦ by
      rw [Finset.mem_Ico] at hiEdge
      exact slice_flux_cancel hL hbal hM_cell hdisj hbiUnion hvert
        (fun q hq ↦ (hbox_sub q hq).2.2) hiEdge.1 hiEdge.2
  have hbd_eq : ∀ q ∈ cells, fineK M root = (2 : ℤ) ^ (q.level - root.level) * fineK M q :=
    fun q hq ↦ by
      have := hM_cell q hq; have := (partition_sub_bounds hL hpart hq).1
      simp only [fineK, ← pow_add]; congr 1; omega
  have hbd_L : ∀ q ∈ cells, q.ix * fineK M q = iMin ↔ isLeftBoundary root q := fun q hq ↦ by
    dsimp only [iMin]; rw [isLeftBoundary, hbd_eq q hq, ← mul_assoc]
    exact ⟨fun h ↦ Int.eq_of_mul_eq_mul_right (fineK_pos M q).ne' h, fun h ↦ by rw [h]⟩
  have hbd_R : ∀ q ∈ cells, (q.ix + 1) * fineK M q = iMax ↔ isRightBoundary root q := fun q hq ↦ by
    dsimp only [iMax]; rw [isRightBoundary, hbd_eq q hq, ← mul_assoc]
    exact ⟨fun h ↦ Int.eq_of_mul_eq_mul_right (fineK_pos M q).ne' h, fun h ↦ by rw [h]⟩
  have hmin_eq : wM * ∑ j ∈ jIco, ∑ q ∈ cells,
      ((if iMin = (q.ix + 1) * fineK M q ∧ j ∈ ySubBox M q then fR q else 0) -
        (if iMin = q.ix * fineK M q ∧ j ∈ ySubBox M q then fL q else 0)) =
      -(∑ q ∈ cells with isLeftBoundary root q, quadrantWidth L q * fL q) := by
    have h0 : ∑ j ∈ jIco, ∑ q ∈ cells,
        ((if iMin = (q.ix + 1) * fineK M q ∧ j ∈ ySubBox M q then fR q else 0) -
          (if iMin = q.ix * fineK M q ∧ j ∈ ySubBox M q then fL q else 0)) =
        -(∑ j ∈ jIco, ∑ q ∈ cells,
          (if iMin = q.ix * fineK M q ∧ j ∈ ySubBox M q then fL q else 0)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hne : iMin ≠ (q.ix + 1) * fineK M q := by
        have := (hbox_sub q hq).1; have := fineK_pos M q; nlinarith
      simp [hne]
    rw [h0, mul_neg, neg_inj]
    exact bdry_slice_eq hM_cell jIco (fun q hq ↦ (hbox_sub q hq).2.2) (isLeftBoundary root) fL iMin
      (fun q ↦ q.ix * fineK M q) hbd_L
  have hmax_eq : wM * ∑ j ∈ jIco, ∑ q ∈ cells,
      ((if iMax = (q.ix + 1) * fineK M q ∧ j ∈ ySubBox M q then fR q else 0) -
        (if iMax = q.ix * fineK M q ∧ j ∈ ySubBox M q then fL q else 0)) =
      ∑ q ∈ cells with isRightBoundary root q, quadrantWidth L q * fR q := by
    have h0 : ∑ j ∈ jIco, ∑ q ∈ cells,
        ((if iMax = (q.ix + 1) * fineK M q ∧ j ∈ ySubBox M q then fR q else 0) -
          (if iMax = q.ix * fineK M q ∧ j ∈ ySubBox M q then fL q else 0)) =
        ∑ j ∈ jIco, ∑ q ∈ cells,
          (if iMax = (q.ix + 1) * fineK M q ∧ j ∈ ySubBox M q then fR q else 0) := by
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun q hq ↦ ?_
      have hne : iMax ≠ q.ix * fineK M q := by
        have := (hbox_sub q hq).2.1; have := fineK_pos M q; nlinarith
      simp [hne]
    rw [h0]
    exact bdry_slice_eq hM_cell jIco (fun q hq ↦ (hbox_sub q hq).2.2) (isRightBoundary root) fR iMax
      (fun q ↦ (q.ix + 1) * fineK M q) hbd_R
  rw [hmid0, zero_add, mul_add]; linarith [hmin_eq, hmax_eq]

private lemma horizontal_amr_flux_telescoping {L : ℝ} (hL : 0 < L) {root : Quadrant}
    {cells : Finset Quadrant} (hpart : IsQuadtreePartition L root cells)
    (hbal : IsWellBalanced cells) {gB gT : Quadrant → ℝ}
    (hhoriz : IsHorizontalConservativeFlux cells gB gT) :
    ∑ q ∈ cells, quadrantWidth L q * (gT q - gB q) =
      (∑ q ∈ cells with isTopBoundary root q, quadrantWidth L q * gT q) -
        (∑ q ∈ cells with isBottomBoundary root q, quadrantWidth L q * gB q) := by
  let cellsS := cells.image Quadrant.swap
  have hswap_rect : ∀ q x y, (x, y) ∈ quadrantRect L q.swap ↔ (y, x) ∈ quadrantRect L q :=
    fun q x y ↦ by simp only [mem_quadrantRect_iff, Quadrant.swap, quadrantWidth_def]; tauto
  have hpartS : IsQuadtreePartition L root.swap cellsS := by
    refine ⟨?_, ?_⟩
    · ext ⟨x, y⟩
      have h1 := Set.ext_iff.mp hpart.1 (y, x)
      simp only [Set.mem_iUnion, exists_prop] at h1
      simp only [cellsS, Set.mem_iUnion, Finset.mem_image, exists_prop,
        exists_exists_and_eq_and, hswap_rect]
      exact h1
    · intro q₁ h₁ q₂ h₂ hne
      rcases Finset.mem_image.mp h₁ with ⟨a₁, ha₁, rfl⟩
      rcases Finset.mem_image.mp h₂ with ⟨a₂, ha₂, rfl⟩
      have he := hpart.2 a₁ ha₁ a₂ ha₂ (fun h ↦ hne (congrArg Quadrant.swap h))
      ext ⟨x, y⟩
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hp1, hp2⟩
      have hswap_int : ∀ q : Quadrant, (x, y) ∈ interior (quadrantRect L q.swap) ↔
          (y, x) ∈ interior (quadrantRect L q) := fun q ↦ by
        simp only [quadrantRect_def, interior_prod_eq, interior_Icc, Set.mem_prod, Set.mem_Ioo,
          Quadrant.swap, quadrantWidth_def]; tauto
      exact Set.eq_empty_iff_forall_notMem.mp he (y, x)
        ⟨(hswap_int a₁).mp hp1, (hswap_int a₂).mp hp2⟩
  have hbalS : IsWellBalanced cellsS := fun q₁ h₁ q₂ h₂ hadj ↦ by
    rcases Finset.mem_image.mp h₁ with ⟨a₁, ha₁, rfl⟩
    rcases Finset.mem_image.mp h₂ with ⟨a₂, ha₂, rfl⟩
    rw [quadrantAdjacent_iff_int] at hadj
    exact hbal a₁ ha₁ a₂ ha₂ ((quadrantAdjacent_iff_int a₁ a₂).mpr
      ⟨fun h ↦ hadj.1 (congrArg Quadrant.swap h),
        hadj.2.2.2.1, hadj.2.2.2.2, hadj.2.1, hadj.2.2.1⟩)
  have hpull : ∀ {l x y}, ⟨l, x, y⟩ ∈ cellsS → ⟨l, y, x⟩ ∈ cells := fun {l x y} h ↦ by
    rcases Finset.mem_image.mp h with ⟨b, hb, hbeq⟩
    rwa [← Quadrant.swap_injective (show b.swap = Quadrant.swap ⟨l, y, x⟩ by
      simpa [Quadrant.swap] using hbeq)]
  have hvertS : IsVerticalConservativeFlux cellsS (fun q ↦ gB q.swap) (fun q ↦ gT q.swap) := by
    refine ⟨fun q hq hqR ↦ ?_, fun q hq hq0 hq1 ↦ ?_, fun q hq hq0 hq1 ↦ ?_⟩
    · rcases Finset.mem_image.mp hq with ⟨a, ha, rfl⟩
      simpa [Quadrant.swap] using hhoriz.1 a ha (hpull hqR)
    · rcases Finset.mem_image.mp hq with ⟨a, ha, rfl⟩
      simpa [Quadrant.swap] using hhoriz.2.1 a ha (hpull hq0) (hpull hq1)
    · rcases Finset.mem_image.mp hq with ⟨a, ha, rfl⟩
      simpa [Quadrant.swap] using hhoriz.2.2 a ha (hpull hq0) (hpull hq1)
  have htel := vertical_amr_flux_telescoping hL hpartS hbalS hvertS
  have hswap_id : ∀ q : Quadrant, q.swap.swap = q := fun ⟨_, _, _⟩ ↦ rfl
  have hswap_w : ∀ q : Quadrant, quadrantWidth L q.swap = quadrantWidth L q := fun _ ↦ rfl
  rw [Finset.sum_image (fun _ _ _ _ h ↦ Quadrant.swap_injective h)] at htel
  have hf_top : cellsS.filter (isRightBoundary root.swap) =
      (cells.filter (isTopBoundary root)).image Quadrant.swap := by
    ext q; dsimp only [cellsS]
    simp only [Finset.mem_filter, Finset.mem_image]
    exact ⟨fun ⟨⟨a, ha, hae⟩, h⟩ ↦ ⟨a, ⟨ha, by
        simpa [← hae, isRightBoundary, isTopBoundary, Quadrant.swap] using h⟩, hae⟩,
      fun ⟨a, ⟨ha, h⟩, hae⟩ ↦ ⟨⟨a, ha, hae⟩, by
        simpa [← hae, isRightBoundary, isTopBoundary, Quadrant.swap] using h⟩⟩
  have hf_bot : (cellsS.filter (isLeftBoundary root.swap)) =
      (cells.filter (isBottomBoundary root)).image Quadrant.swap := by
    ext q; dsimp only [cellsS]
    simp only [Finset.mem_filter, Finset.mem_image]
    exact ⟨fun ⟨⟨a, ha, hae⟩, h⟩ ↦ ⟨a, ⟨ha, by
        simpa [← hae, isLeftBoundary, isBottomBoundary, Quadrant.swap] using h⟩, hae⟩,
      fun ⟨a, ⟨ha, h⟩, hae⟩ ↦ ⟨⟨a, ha, hae⟩, by
        simpa [← hae, isLeftBoundary, isBottomBoundary, Quadrant.swap] using h⟩⟩
  simp only [hf_top, hf_bot,
    Finset.sum_image (fun _ _ _ _ h ↦ Quadrant.swap_injective h), hswap_id, hswap_w] at htel
  exact htel

/-- **Global discrete mass conservation on general composite AMR meshes (single time step)**:
for any positive domain width `L > 0`, any well-balanced quadtree partition `cells` of `root`,
and any fluxes `(fL, fR, gB, gT)` satisfying `IsConservativeFixFluxes cells fL fR gB gT`, the
area-weighted finite-volume mass update over `cells` equals the initial mass minus `dt` times
`amrOuterBoundaryFlux` (and preserves total mass identically when boundary fluxes vanish). -/
theorem amr_conservative_fix_total_mass {L dt : ℝ} (hL : 0 < L) {root : Quadrant}
    {cells : Finset Quadrant} (hpart : IsQuadtreePartition L root cells)
    (hbal : IsWellBalanced cells) (Q : Quadrant → ℝ) {fL fR gB gT : Quadrant → ℝ}
    (hflux : IsConservativeFixFluxes cells fL fR gB gT) :
    ∑ q ∈ cells, quadrantArea L q *
        subcycleCellUpdate 1 dt (quadrantWidth L q) (quadrantWidth L q) (Q q)
          (fun _ ↦ fL q) (fun _ ↦ fR q) (fun _ ↦ gB q) (fun _ ↦ gT q) =
      (∑ q ∈ cells, quadrantArea L q * Q q) -
        dt * amrOuterBoundaryFlux L root cells fL fR gB gT := by
  have hterm : ∀ q ∈ cells, quadrantArea L q *
      subcycleCellUpdate 1 dt (quadrantWidth L q) (quadrantWidth L q) (Q q)
        (fun _ ↦ fL q) (fun _ ↦ fR q) (fun _ ↦ gB q) (fun _ ↦ gT q) =
      quadrantArea L q * Q q - dt * (quadrantWidth L q * (fR q - fL q)) -
        dt * (quadrantWidth L q * (gT q - gB q)) := fun q _ ↦ by
    rw [subcycleCellUpdate_one, quadrantArea_def]
    field_simp [(quadrantWidth_pos hL q).ne']
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum,
    vertical_amr_flux_telescoping hL hpart hbal hflux.1,
    horizontal_amr_flux_telescoping hL hpart hbal hflux.2, amrOuterBoundaryFlux]
  ring

/-- Subcycled vertical-face flux matching (`conservativeFixFluxSubcycled`) on `cells`. -/
def IsVerticalConservativeFluxSubcycled (root : Quadrant) (cells : Finset Quadrant)
    (fL fR : Quadrant → ℕ → ℝ) : Prop :=
  (∀ q ∈ cells, ⟨q.level, q.ix + 1, q.iy⟩ ∈ cells →
    ∀ s < 2 ^ (q.level - root.level), fR q s = fL ⟨q.level, q.ix + 1, q.iy⟩ s) ∧
  (∀ q ∈ cells,
    ⟨q.level + 1, 2 * (q.ix + 1), 2 * q.iy⟩ ∈ cells →
    ⟨q.level + 1, 2 * (q.ix + 1), 2 * q.iy + 1⟩ ∈ cells →
    ∀ s < 2 ^ (q.level - root.level),
      fR q s = conservativeFixFluxSubcycled
        (fL ⟨q.level + 1, 2 * (q.ix + 1), 2 * q.iy⟩ (2 * s))
        (fL ⟨q.level + 1, 2 * (q.ix + 1), 2 * q.iy + 1⟩ (2 * s))
        (fL ⟨q.level + 1, 2 * (q.ix + 1), 2 * q.iy⟩ (2 * s + 1))
        (fL ⟨q.level + 1, 2 * (q.ix + 1), 2 * q.iy + 1⟩ (2 * s + 1))) ∧
  (∀ q ∈ cells,
    ⟨q.level + 1, 2 * q.ix - 1, 2 * q.iy⟩ ∈ cells →
    ⟨q.level + 1, 2 * q.ix - 1, 2 * q.iy + 1⟩ ∈ cells →
    ∀ s < 2 ^ (q.level - root.level),
      fL q s = conservativeFixFluxSubcycled
        (fR ⟨q.level + 1, 2 * q.ix - 1, 2 * q.iy⟩ (2 * s))
        (fR ⟨q.level + 1, 2 * q.ix - 1, 2 * q.iy + 1⟩ (2 * s))
        (fR ⟨q.level + 1, 2 * q.ix - 1, 2 * q.iy⟩ (2 * s + 1))
        (fR ⟨q.level + 1, 2 * q.ix - 1, 2 * q.iy + 1⟩ (2 * s + 1)))

/-- Subcycled horizontal-face flux matching (`conservativeFixFluxSubcycled`) on `cells`. -/
def IsHorizontalConservativeFluxSubcycled (root : Quadrant) (cells : Finset Quadrant)
    (gB gT : Quadrant → ℕ → ℝ) : Prop :=
  (∀ q ∈ cells, ⟨q.level, q.ix, q.iy + 1⟩ ∈ cells →
    ∀ s < 2 ^ (q.level - root.level), gT q s = gB ⟨q.level, q.ix, q.iy + 1⟩ s) ∧
  (∀ q ∈ cells,
    ⟨q.level + 1, 2 * q.ix, 2 * (q.iy + 1)⟩ ∈ cells →
    ⟨q.level + 1, 2 * q.ix + 1, 2 * (q.iy + 1)⟩ ∈ cells →
    ∀ s < 2 ^ (q.level - root.level),
      gT q s = conservativeFixFluxSubcycled
        (gB ⟨q.level + 1, 2 * q.ix, 2 * (q.iy + 1)⟩ (2 * s))
        (gB ⟨q.level + 1, 2 * q.ix + 1, 2 * (q.iy + 1)⟩ (2 * s))
        (gB ⟨q.level + 1, 2 * q.ix, 2 * (q.iy + 1)⟩ (2 * s + 1))
        (gB ⟨q.level + 1, 2 * q.ix + 1, 2 * (q.iy + 1)⟩ (2 * s + 1))) ∧
  (∀ q ∈ cells,
    ⟨q.level + 1, 2 * q.ix, 2 * q.iy - 1⟩ ∈ cells →
    ⟨q.level + 1, 2 * q.ix + 1, 2 * q.iy - 1⟩ ∈ cells →
    ∀ s < 2 ^ (q.level - root.level),
      gB q s = conservativeFixFluxSubcycled
        (gT ⟨q.level + 1, 2 * q.ix, 2 * q.iy - 1⟩ (2 * s))
        (gT ⟨q.level + 1, 2 * q.ix + 1, 2 * q.iy - 1⟩ (2 * s))
        (gT ⟨q.level + 1, 2 * q.ix, 2 * q.iy - 1⟩ (2 * s + 1))
        (gT ⟨q.level + 1, 2 * q.ix + 1, 2 * q.iy - 1⟩ (2 * s + 1)))

/-- **Global discrete mass conservation on general composite AMR meshes under multirate
subcycling**: advancing each cell `q ∈ cells` by `2 ^ (q.level - root.level)` substeps of size
`subcycleDt dt (q.level - root.level)` using `conservativeFixFluxSubcycled` conserves total
area-weighted mass up to the time-averaged outer boundary flux. -/
theorem amr_conservative_fix_subcycled_total_mass {L dt : ℝ} (hL : 0 < L) {root : Quadrant}
    {cells : Finset Quadrant} (hpart : IsQuadtreePartition L root cells)
    (hbal : IsWellBalanced cells) (Q : Quadrant → ℝ) {fL fR gB gT : Quadrant → ℕ → ℝ}
    (hv : IsVerticalConservativeFluxSubcycled root cells fL fR)
    (hh : IsHorizontalConservativeFluxSubcycled root cells gB gT) :
    let avg : (Quadrant → ℕ → ℝ) → Quadrant → ℝ := fun F q ↦
      ((2 : ℝ) ^ (q.level - root.level))⁻¹ *
        ∑ s ∈ Finset.range (2 ^ (q.level - root.level)), F q s
    ∑ q ∈ cells, quadrantArea L q *
        subcycleCellUpdate (2 ^ (q.level - root.level))
          (subcycleDt dt (q.level - root.level)) (quadrantWidth L q) (quadrantWidth L q) (Q q)
          (fL q) (fR q) (gB q) (gT q) =
      (∑ q ∈ cells, quadrantArea L q * Q q) -
        dt * amrOuterBoundaryFlux L root cells (avg fL) (avg fR) (avg gB) (avg gT) := by
  intro avg
  have havg_pair : ∀ (F : Quadrant → ℕ → ℝ) (q₁ q₂ : Quadrant) (n : ℕ),
      (∑ s ∈ Finset.range (2 * n), F q₁ s) + (∑ s ∈ Finset.range (2 * n), F q₂ s) =
        ∑ s ∈ Finset.range n,
          (F q₁ (2 * s) + F q₂ (2 * s) + F q₁ (2 * s + 1) + F q₂ (2 * s + 1)) := by
    intro F q₁ q₂ n; induction n with
    | zero => simp
    | succ n ih =>
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]; linarith
  have hsub_cf : ∀ (F₁ F₂ : Quadrant → ℕ → ℝ) (q q₀ q₁ : Quadrant),
      root.level ≤ q.level → q₀.level = q.level + 1 → q₁.level = q.level + 1 →
      (∀ s < 2 ^ (q.level - root.level),
        F₁ q s = conservativeFixFluxSubcycled (F₂ q₀ (2 * s)) (F₂ q₁ (2 * s))
          (F₂ q₀ (2 * s + 1)) (F₂ q₁ (2 * s + 1))) →
      avg F₁ q = conservativeFixFlux (avg F₂ q₀) (avg F₂ q₁) := by
    intro F₁ F₂ q q₀ q₁ hrq h0 h1 hmatch
    dsimp only [avg]
    have hpow0 : 2 ^ (q₀.level - root.level) = 2 * 2 ^ (q.level - root.level) := by
      rw [h0, show q.level + 1 - root.level = (q.level - root.level) + 1 by omega, pow_succ']
    have hpow1 : 2 ^ (q₁.level - root.level) = 2 * 2 ^ (q.level - root.level) := by
      rw [h1, show q.level + 1 - root.level = (q.level - root.level) + 1 by omega, pow_succ']
    have hpow0R : (2 : ℝ) ^ (q₀.level - root.level) = 2 * (2 : ℝ) ^ (q.level - root.level) := by
      exact_mod_cast hpow0
    have hpow1R : (2 : ℝ) ^ (q₁.level - root.level) = 2 * (2 : ℝ) ^ (q.level - root.level) := by
      exact_mod_cast hpow1
    rw [hpow0, hpow1, hpow0R, hpow1R, conservativeFixFlux_def]
    have hsum_eq : ∑ s ∈ Finset.range (2 ^ (q.level - root.level)), F₁ q s =
        (1 / 4 : ℝ) * ∑ s ∈ Finset.range (2 ^ (q.level - root.level)),
          (F₂ q₀ (2 * s) + F₂ q₁ (2 * s) + F₂ q₀ (2 * s + 1) + F₂ q₁ (2 * s + 1)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [hmatch s (Finset.mem_range.mp hs), conservativeFixFluxSubcycled_eq]
    rw [hsum_eq, ← havg_pair F₂ q₀ q₁]
    field_simp [show (2 : ℝ) ^ (q.level - root.level) ≠ 0 by positivity]
    ring
  have hv_avg : IsVerticalConservativeFlux cells (avg fL) (avg fR) :=
    ⟨fun q hq hR ↦ by
      dsimp only [avg]; congr 1
      exact Finset.sum_congr rfl fun s hs ↦ hv.1 q hq hR s (Finset.mem_range.mp hs),
     fun q hq h0 h1 ↦
       hsub_cf fR fL q _ _ (partition_sub_bounds hL hpart hq).1 rfl rfl (hv.2.1 q hq h0 h1),
     fun q hq h0 h1 ↦
       hsub_cf fL fR q _ _ (partition_sub_bounds hL hpart hq).1 rfl rfl (hv.2.2 q hq h0 h1)⟩
  have hh_avg : IsHorizontalConservativeFlux cells (avg gB) (avg gT) :=
    ⟨fun q hq hT ↦ by
      dsimp only [avg]; congr 1
      exact Finset.sum_congr rfl fun s hs ↦ hh.1 q hq hT s (Finset.mem_range.mp hs),
     fun q hq h0 h1 ↦
       hsub_cf gT gB q _ _ (partition_sub_bounds hL hpart hq).1 rfl rfl (hh.2.1 q hq h0 h1),
     fun q hq h0 h1 ↦
       hsub_cf gB gT q _ _ (partition_sub_bounds hL hpart hq).1 rfl rfl (hh.2.2 q hq h0 h1)⟩
  have hterm : ∀ q ∈ cells, quadrantArea L q * subcycleCellUpdate (2 ^ (q.level - root.level))
        (subcycleDt dt (q.level - root.level)) (quadrantWidth L q) (quadrantWidth L q) (Q q)
        (fL q) (fR q) (gB q) (gT q) =
      quadrantArea L q * subcycleCellUpdate 1 dt (quadrantWidth L q) (quadrantWidth L q) (Q q)
        (fun _ ↦ avg fL q) (fun _ ↦ avg fR q) (fun _ ↦ avg gB q) (fun _ ↦ avg gT q) := by
    intro q _; rw [subcycleCellUpdate_eq_sum, subcycleCellUpdate_one, subcycleDt_def]
    simp only [avg, Finset.sum_sub_distrib]
    field_simp [show (2 : ℝ) ^ (q.level - root.level) ≠ 0 by positivity,
      (quadrantWidth_pos hL q).ne']
  rw [Finset.sum_congr rfl hterm]
  exact amr_conservative_fix_total_mass hL hpart hbal Q ⟨hv_avg, hh_avg⟩

/-- Concrete non-degenerate zero-flux conservation witness on `twoLevelBalancedMesh`: when outer
boundary fluxes vanish and interior coarse-fine interfaces use `conservativeFixFlux` on a
non-uniform state `Q q := (q.ix + 2 * q.iy + 1 : ℝ)`, total mass is preserved identically. -/
theorem twoLevelBalancedMesh_conservation_witness :
    let Q : Quadrant → ℝ := fun q ↦ (q.ix + 2 * q.iy + 1 : ℝ)
    let fL : Quadrant → ℝ := fun q ↦
      if isLeftBoundary ⟨0, 0, 0⟩ q then 0 else if q = ⟨1, 1, 0⟩ then (1 / 2 : ℝ) * (3 + 5)
      else if q = ⟨2, 2, 2⟩ then 3 else if q = ⟨2, 2, 3⟩ then 5
      else if q = ⟨2, 3, 2⟩ then 7 else if q = ⟨2, 3, 3⟩ then 11 else 0
    let fR : Quadrant → ℝ := fun q ↦
      if isRightBoundary ⟨0, 0, 0⟩ q then 0 else if q = ⟨1, 0, 0⟩ then (1 / 2 : ℝ) * (3 + 5)
      else if q = ⟨1, 0, 1⟩ then (1 / 2 : ℝ) * (3 + 5)
      else if q = ⟨2, 2, 2⟩ then 7 else if q = ⟨2, 2, 3⟩ then 11 else 0
    let gB : Quadrant → ℝ := fun q ↦
      if isBottomBoundary ⟨0, 0, 0⟩ q then 0 else if q = ⟨1, 0, 1⟩ then 2
      else if q = ⟨1, 1, 1⟩ then 4 else if q = ⟨2, 2, 2⟩ then 4
      else if q = ⟨2, 3, 2⟩ then 6 else if q = ⟨2, 2, 3⟩ then 8 else if q = ⟨2, 3, 3⟩ then 9 else 0
    let gT : Quadrant → ℝ := fun q ↦
      if isTopBoundary ⟨0, 0, 0⟩ q then 0 else if q = ⟨1, 0, 0⟩ then 2
      else if q = ⟨1, 1, 0⟩ then (1 / 2 : ℝ) * (4 + 6)
      else if q = ⟨2, 2, 2⟩ then 8 else if q = ⟨2, 3, 2⟩ then 9 else 0
    (∑ q ∈ twoLevelBalancedMesh, quadrantArea 1 q *
        subcycleCellUpdate 1 (1 / 4) (quadrantWidth 1 q) (quadrantWidth 1 q) (Q q)
          (fun _ ↦ fL q) (fun _ ↦ fR q) (fun _ ↦ gB q) (fun _ ↦ gT q)) =
      ∑ q ∈ twoLevelBalancedMesh, quadrantArea 1 q * Q q := by
  intro Q fL fR gB gT
  have hflux : IsConservativeFixFluxes twoLevelBalancedMesh fL fR gB gT := by
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;> intro q hq <;>
      simp only [twoLevelBalancedMesh_def, Finset.mem_insert, Finset.mem_singleton] at hq
    · intro hR; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [twoLevelBalancedMesh_def] at hR <;>
        simp [fL, fR, isLeftBoundary, isRightBoundary]
    · intro h0 h1; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [twoLevelBalancedMesh_def] at h0 h1
      simp [fL, fR, isLeftBoundary, isRightBoundary, conservativeFixFlux]
    · intro h0 h1; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [twoLevelBalancedMesh_def] at h0 h1
    · intro hT; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [twoLevelBalancedMesh_def] at hT <;>
        simp [gB, gT, isBottomBoundary, isTopBoundary]
    · intro h0 h1; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [twoLevelBalancedMesh_def] at h0 h1
      simp [gB, gT, isBottomBoundary, isTopBoundary, conservativeFixFlux]
    · intro h0 h1; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [twoLevelBalancedMesh_def] at h0 h1
  have hmass := amr_conservative_fix_total_mass (L := 1) (dt := 1 / 4) one_pos
    (twoLevelBalancedMesh_partition one_pos) twoLevelBalancedMesh_wellBalanced Q hflux
  have hbdry : amrOuterBoundaryFlux 1 ⟨0, 0, 0⟩ twoLevelBalancedMesh fL fR gB gT = 0 := by
    rw [amrOuterBoundaryFlux]
    rw [Finset.sum_eq_zero (fun q hq ↦ by simp [(Finset.mem_filter.mp hq).2, fR]),
      Finset.sum_eq_zero (fun q hq ↦ by simp [(Finset.mem_filter.mp hq).2, fL]),
      Finset.sum_eq_zero (fun q hq ↦ by simp [(Finset.mem_filter.mp hq).2, gT]),
      Finset.sum_eq_zero (fun q hq ↦ by simp [(Finset.mem_filter.mp hq).2, gB])]
    ring
  rw [hmass, hbdry, mul_zero, sub_zero]

end ConservativeFix

end Papers.arxiv_2205_07572
