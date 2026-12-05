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

public import Papers.arxiv_2203_16035.AuxiliaryInverse

/-!
# Lagrange-Multiplier Saddle-Point Characterization, Basis Selection, and Direct-Sum Splitting

This module formalizes Remark 3.1 (the explicit Lagrange-multiplier saddle-point characterization
of the local constrained energy minimization problem), the unconditional existence and selection of
local and global multiscale basis functions `ψ_{j,ms}^{(i)}` and `ψ_j^{(i)}`, the `a`-orthogonal
direct-sum splitting `H¹₀(Ω) = V_glo ⊕ Ṽ` of Section 3, and the `V_aux`-restricted specialization
of Lemma 4.2 for Lina Zhao and Eric Chung, "Constraint energy minimizing generalized multiscale
finite element method for convection diffusion equation" (`arXiv:2203.16035`).

## Main declarations

* `Papers.arxiv_2203_16035.LocalSpectralSystem.localAuxSubmoduleOversample`: oversampling
  auxiliary space `V_{aux}^{(i)}(K_{i,m}) = ⨁_{r ∈ oversampleCells i m} V_{aux}^{(r)}`
  (Remark 3.1).
* `Papers.arxiv_2203_16035.LocalSpectralSystem.IsLocalMultiscaleSaddlePoint`,
  `Papers.arxiv_2203_16035.LocalSpectralSystem.isLocalMultiscaleBasis_iff_exists_saddlePoint`:
  equivalence between constrained energy minimization (3.4) and the Lagrange-multiplier
  saddle-point system (Remark 3.1).
* `Papers.arxiv_2203_16035.LocalSpectralSystem.localMultiscaleBasis`,
  `Papers.arxiv_2203_16035.LocalSpectralSystem.globalMultiscaleBasis`: chosen local and global
  multiscale basis functions `ψ_{j,ms}^{(i)}` and `ψ_j^{(i)}`.
* `Papers.arxiv_2203_16035.LocalSpectralSystem.disjoint_globalMultiscaleSubmodule_auxKernel`,
  `Papers.arxiv_2203_16035.LocalSpectralSystem.sup_globalMultiscaleSubmodule_auxKernel`:
  direct-sum decomposition `H¹₀(Ω) = V_glo ⊕ Ṽ` (Section 3).
* `Papers.arxiv_2203_16035.LocalSpectralSystem.exists_rightInverse_of_mem_globalAuxSubmodule`:
  Lemma 4.2 specialized to `v_aux ∈ V_aux`.

## Source correspondence

* `paper2.tex`:
  * Section 3, Remark 3.1:
    `LocalSpectralSystem.localAuxSubmoduleOversample`,
    `LocalSpectralSystem.IsLocalMultiscaleSaddlePoint`,
    `LocalSpectralSystem.isLocalMultiscaleBasis_iff_exists_saddlePoint`,
    `LocalSpectralSystem.localMultiscaleBasis`, `LocalSpectralSystem.globalMultiscaleBasis`.
  * Section 3 (`V = V_{glo} \oplus \tilde{V}`):
    `LocalSpectralSystem.disjoint_globalMultiscaleSubmodule_auxKernel`,
    `LocalSpectralSystem.sup_globalMultiscaleSubmodule_auxKernel`.
  * Section 4, Lemma 4.2:
    `LocalSpectralSystem.exists_rightInverse_of_mem_globalAuxSubmodule`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2203_16035

open MeasureTheory Set TopologicalSpace
open scoped Distributions Gradient InnerProductSpace Matrix

namespace LocalSpectralSystem

variable {P : ConvectionDiffusionPDE} {G : CoarseMeshHierarchy P} (S : LocalSpectralSystem P G)

private theorem value_h10_sub_sp (u v : H10 P.Omega) :
    TauCeti.W1p.value ((u - v : H10 P.Omega) : TauCeti.W1p volume P.Omega 2) =
      TauCeti.W1p.value (u : TauCeti.W1p volume P.Omega 2) -
        TauCeti.W1p.value (v : TauCeti.W1p volume P.Omega 2) := by
  rw [Submodule.coe_sub]
  simpa only [← TauCeti.W1p.valueL_apply] using
    map_sub (TauCeti.W1p.valueL (mu := volume) (Omega := P.Omega) (p := 2))
      (u : TauCeti.W1p volume P.Omega 2) (v : TauCeti.W1p volume P.Omega 2)

private theorem value_h10_smul_sp (c : ℝ) (u : H10 P.Omega) :
    TauCeti.W1p.value ((c • u : H10 P.Omega) : TauCeti.W1p volume P.Omega 2) =
      c • TauCeti.W1p.value (u : TauCeti.W1p volume P.Omega 2) := by
  rw [SetLike.val_smul]
  simpa only [← TauCeti.W1p.valueL_apply] using
    map_smul (TauCeti.W1p.valueL (mu := volume) (Omega := P.Omega) (p := 2))
      c (u : TauCeti.W1p volume P.Omega 2)

private theorem value_h10_zero_sp :
    TauCeti.W1p.value ((0 : H10 P.Omega) : TauCeti.W1p volume P.Omega 2) = 0 := by
  rw [ZeroMemClass.coe_zero]
  simpa only [← TauCeti.W1p.valueL_apply] using
    map_zero (TauCeti.W1p.valueL (mu := volume) (Omega := P.Omega) (p := 2))

private theorem value_h10_add_sp (u v : H10 P.Omega) :
    TauCeti.W1p.value ((u + v : H10 P.Omega) : TauCeti.W1p volume P.Omega 2) =
      TauCeti.W1p.value (u : TauCeti.W1p volume P.Omega 2) +
        TauCeti.W1p.value (v : TauCeti.W1p volume P.Omega 2) := by
  rw [AddMemClass.coe_add]
  simpa only [← TauCeti.W1p.valueL_apply] using
    map_add (TauCeti.W1p.valueL (mu := volume) (Omega := P.Omega) (p := 2))
      (u : TauCeti.W1p volume P.Omega 2) (v : TauCeti.W1p volume P.Omega 2)

private theorem value_h10_sum_sp {ι : Type*} (s : Finset ι) (f : ι → H10 P.Omega) :
    TauCeti.W1p.value ((∑ x ∈ s, f x : H10 P.Omega) : TauCeti.W1p volume P.Omega 2) =
      ∑ x ∈ s, TauCeti.W1p.value (f x : TauCeti.W1p volume P.Omega 2) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact value_h10_zero_sp
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, value_h10_add_sp, ih, Finset.sum_insert ha]

private theorem localProj_sum {ι : Type*} (a : Fin G.numCoarse) (s : Finset ι)
    (f : ι → Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) :
    S.localProj a (∑ x ∈ s, f x) = ∑ x ∈ s, S.localProj a (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [S.localProj_zero]
  | @insert x t hx ih => rw [Finset.sum_insert hx, S.localProj_add, ih, Finset.sum_insert hx]

private theorem localProj_eigenfun_self (a : Fin G.numCoarse) (s : Fin (S.numModes a)) :
    S.localProj a (S.eigenfunL2 a s) = S.eigenfunL2 a s := by
  rw [S.localProj_def, Finset.sum_eq_single s]
  · have hpos : 0 < S.localSBilin a (S.eigenfunL2 a s) (S.eigenfunL2 a s) := by
      rw [S.localSBilin_eigenfunL2_eigenfunL2]
      simpa only [sq, mul_assoc] using S.heigenfun_norm_pos a s
    rw [div_self hpos.ne', one_smul]
  · intro s' _ hs'
    have horth : S.localSBilin a (S.eigenfunL2 a s) (S.eigenfunL2 a s') = 0 := by
      rw [S.localSBilin_eigenfunL2_eigenfunL2]
      simpa only [mul_assoc] using S.heigenfun_orth a hs'.symm
    rw [horth, zero_div, zero_smul]
  · intro hm
    exact absurd (Finset.mem_univ s) hm

private theorem localProj_eigenfun_of_ne {a r : Fin G.numCoarse} (har : a ≠ r)
    (s : Fin (S.numModes r)) :
    S.localProj a (S.eigenfunL2 r s) = 0 := by
  rw [S.localProj_def]
  refine Finset.sum_eq_zero fun t _ ↦ ?_
  have horth : S.localSBilin a (S.eigenfunL2 r s) (S.eigenfunL2 a t) = 0 := by
    rw [S.localSBilin_def]
    refine integral_eq_zero_of_ae ?_
    have hdisj := G.hcell_disjoint har
    filter_upwards [ae_restrict_mem (G.cell a).isOpen.measurableSet,
      ae_restrict_of_ae_restrict_of_subset (G.hcell_le a)
        (S.eigenfunL2_ae_eq_zero_of_notMem r s)] with z hza hz0
    simp [hz0 (Set.disjoint_left.mp hdisj hza)]
  rw [horth, zero_div, zero_smul]

private theorem localProj_localProj_self (a : Fin G.numCoarse)
    (w : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) :
    S.localProj a (S.localProj a w) = S.localProj a w := by
  rw [S.localProj_def a w, localProj_sum S]
  simp_rw [S.localProj_smul, localProj_eigenfun_self S]

private theorem localProj_localProj_of_ne {a b : Fin G.numCoarse} (hab : a ≠ b)
    (w : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) :
    S.localProj a (S.localProj b w) = 0 := by
  rw [S.localProj_def b w, localProj_sum S]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  rw [S.localProj_smul, localProj_eigenfun_of_ne S hab, smul_zero]

private theorem globalSBilin_zero_left (w : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) :
    S.globalSBilin 0 w = 0 := by
  rw [S.globalSBilin_def]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  rw [S.localSBilin_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (G.hcell_le a)
    (Lp.coeFn_zero ℝ 2 (volume.restrict (P.Omega : Set Domain2D)))] with z hz
  rw [hz, Pi.zero_apply, mul_zero, zero_mul]

private theorem globalSBilin_zero_right (w : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) :
    S.globalSBilin w 0 = 0 :=
  (S.globalSBilin_comm w 0).trans (globalSBilin_zero_left S w)

/-- Every coarse block `K_i` lies in its `m`-layer oversampling cell set `oversampleCells i m`. -/
theorem cell_mem_oversampleCells_self (i : Fin G.numCoarse) (m : ℕ) :
    i ∈ G.oversampleCells i m := by
  have h0 : i ∈ G.oversampleCells i 0 := by
    rw [(G.hoversample_zero i).2]
    exact Finset.mem_singleton_self i
  exact (G.hoversample_mono i (Nat.zero_le m)).2 h0

/-- Any zero-trace function supported on `K_r` with `r ∈ oversampleCells i m` belongs to
`V_0(K_{i,m})`. -/
theorem zeroTraceSubmodule_cell_le_oversample {i r : Fin G.numCoarse} {m : ℕ}
    (hr : r ∈ G.oversampleCells i m) :
    P.zeroTraceSubmodule (G.cell r) ≤ P.zeroTraceSubmodule (G.oversample i m) := by
  intro v hv
  rw [P.mem_zeroTraceSubmodule_iff] at hv ⊢
  have hsub : (G.cell r : Set Domain2D) ⊆ (G.oversample i m : Set Domain2D) :=
    (G.hoversample_union i m).2 r hr
  filter_upwards [hv] with x hx hx_not
  exact hx (fun hxr ↦ hx_not (hsub hxr))

/-- If `v ∈ V_0(K_{i,m})` and `r ∉ oversampleCells i m`, then `v = 0` a.e. on `K_r`. -/
theorem value_ae_eq_zero_on_cell_of_mem_zeroTraceSubmodule_oversample
    {i r : Fin G.numCoarse} {m : ℕ} {v : H10 P.Omega}
    (hv : v ∈ P.zeroTraceSubmodule (G.oversample i m))
    (hr : r ∉ G.oversampleCells i m) :
    ∀ᵐ x ∂volume.restrict (G.cell r),
      TauCeti.W1p.value (v : TauCeti.W1p volume P.Omega 2) x = 0 := by
  rw [P.mem_zeroTraceSubmodule_iff] at hv
  have hnull_cov := (G.hoversample_union i m).1
  have hdisj : Disjoint (G.cell r : Set Domain2D)
      (⋃ r' ∈ G.oversampleCells i m, (G.cell r' : Set Domain2D)) := by
    rw [Set.disjoint_iUnion₂_right]
    intro r' hr'
    exact G.hcell_disjoint (fun h ↦ hr (h ▸ hr'))
  have hsub_null :
      (G.cell r : Set Domain2D) ∩ (G.oversample i m : Set Domain2D) ⊆
        (G.oversample i m : Set Domain2D) \
          ⋃ r' ∈ G.oversampleCells i m, (G.cell r' : Set Domain2D) := by
    rintro x ⟨hxr, hxim⟩
    exact ⟨hxim, fun hxu ↦ Set.disjoint_left.mp hdisj hxr hxu⟩
  have hzero_meas :
      volume ((G.cell r : Set Domain2D) ∩ (G.oversample i m : Set Domain2D)) = 0 :=
    measure_mono_null hsub_null hnull_cov
  have hnot_mem : ∀ᵐ x ∂volume.restrict (G.cell r),
      x ∉ (G.oversample i m : Set Domain2D) := by
    rw [ae_restrict_iff' (G.cell r).isOpen.measurableSet]
    have hcomp :
        {a | ¬(a ∈ (G.cell r : Set Domain2D) → a ∉ (G.oversample i m : Set Domain2D))} =
          (G.cell r : Set Domain2D) ∩ (G.oversample i m : Set Domain2D) := by
      ext x
      simp
    rw [ae_iff, hcomp]
    exact hzero_meas
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (G.hcell_le r) hv, hnot_mem] with
    x hvx hxnot
  exact hvx hxnot

/-- If `v ∈ V_0(K_{i,m})` and `r ∉ oversampleCells i m`, then `s(v, φ_s^{(r)}) = 0`. -/
theorem globalSBilin_eigenfun_eq_zero_of_notMem_oversampleCells
    {i r : Fin G.numCoarse} {m : ℕ} (s : Fin (S.numModes r)) {v : H10 P.Omega}
    (hv : v ∈ P.zeroTraceSubmodule (G.oversample i m))
    (hr : r ∉ G.oversampleCells i m) :
    S.globalSBilin (TauCeti.W1p.value (v : TauCeti.W1p volume P.Omega 2))
      (S.eigenfunL2 r s) = 0 := by
  rw [S.globalSBilin_eigenfunL2_eq_localSBilin, S.localSBilin_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [value_ae_eq_zero_on_cell_of_mem_zeroTraceSubmodule_oversample hv hr] with x hx
  simp [hx]

/-- Oversampling local auxiliary space
`V_{aux}^{(i)}(K_{i,m}) = ⨁_{r ∈ oversampleCells i m} V_{aux}^{(r)}` (Remark 3.1). -/
def localAuxSubmoduleOversample (i : Fin G.numCoarse) (m : ℕ) :
    Submodule ℝ (Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) :=
  ⨆ r ∈ G.oversampleCells i m, S.localAuxSubmodule r

theorem eigenfun_mem_localAuxSubmoduleOversample {i r : Fin G.numCoarse} {m : ℕ}
    (hr : r ∈ G.oversampleCells i m) (s : Fin (S.numModes r)) :
    S.eigenfunL2 r s ∈ S.localAuxSubmoduleOversample i m := by
  have hmem : S.eigenfunL2 r s ∈ S.localAuxSubmodule r := by
    rw [S.localAuxSubmodule_def]
    exact Submodule.subset_span ⟨s, rfl⟩
  have hle : S.localAuxSubmodule r ≤ S.localAuxSubmoduleOversample i m :=
    le_iSup₂ (f := fun r (_ : r ∈ G.oversampleCells i m) ↦ S.localAuxSubmodule r) r hr
  exact hle hmem

private def globalSBilinRightKernel
    (w : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) :
    Submodule ℝ (Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) where
  carrier := { x | S.globalSBilin w x = 0 }
  zero_mem' := globalSBilin_zero_right S w
  add_mem' ha hb := by
    change S.globalSBilin w (_ + _) = 0
    rw [S.globalSBilin_add_right, ha, hb, add_zero]
  smul_mem' c _ ha := by
    change S.globalSBilin w (c • _) = 0
    rw [S.globalSBilin_smul_right, ha, mul_zero]

private theorem localAuxSubmoduleOversample_le (i : Fin G.numCoarse) (m : ℕ)
    (K : Submodule ℝ (Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))))
    (h : ∀ r ∈ G.oversampleCells i m, ∀ s : Fin (S.numModes r), S.eigenfunL2 r s ∈ K) :
    S.localAuxSubmoduleOversample i m ≤ K := by
  rw [localAuxSubmoduleOversample]
  refine iSup_le fun r ↦ iSup_le fun hr ↦ ?_
  rw [S.localAuxSubmodule_def]
  exact Submodule.span_le.mpr (Set.range_subset_iff.mpr (h r hr))

/-- Explicit Lagrange-multiplier saddle-point formulation for the local multiscale basis function
`ψ_{j,ms}^{(i)}` (Remark 3.1, `paper2.tex:196-200`, normalized by `s_i(φ_j^{(i)}, φ_j^{(i)})`):
`ψ ∈ V_0(K_{i,m})`, `λ ∈ V_{aux}^{(i)}(K_{i,m})`,
`a(ψ, p) + s(p, λ) = 0` for all `p ∈ V_0(K_{i,m})`, and
`s(ψ - s_i(φ_j^{(i)}, φ_j^{(i)})⁻¹ φ_j^{(i)}, q) = 0` for all `q ∈ V_{aux}^{(i)}(K_{i,m})`. -/
def IsLocalMultiscaleSaddlePoint (i : Fin G.numCoarse) (j : Fin (S.numModes i)) (m : ℕ)
    (ψ : H10 P.Omega) (lam : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) : Prop :=
  ψ ∈ P.zeroTraceSubmodule (G.oversample i m) ∧
    lam ∈ S.localAuxSubmoduleOversample i m ∧
    (∀ p ∈ P.zeroTraceSubmodule (G.oversample i m),
      P.diffBilin ψ p +
        S.globalSBilin (TauCeti.W1p.value (p : TauCeti.W1p volume P.Omega 2)) lam = 0) ∧
    (∀ q ∈ S.localAuxSubmoduleOversample i m,
      S.globalSBilin (TauCeti.W1p.value (ψ : TauCeti.W1p volume P.Omega 2) -
        (S.localSBilin i (S.eigenfunL2 i j) (S.eigenfunL2 i j))⁻¹ • S.eigenfunL2 i j) q = 0)

private theorem localSBilin_localProj_eigenfun (i : Fin G.numCoarse)
    (w : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) (s : Fin (S.numModes i)) :
    S.localSBilin i (S.localProj i w) (S.eigenfunL2 i s) =
      S.localSBilin i w (S.eigenfunL2 i s) := by
  rw [S.localProj_def]
  have hsum : ∀ t : Finset (Fin (S.numModes i)),
      S.localSBilin i
        (∑ r ∈ t,
          (S.localSBilin i w (S.eigenfunL2 i r) /
            S.localSBilin i (S.eigenfunL2 i r) (S.eigenfunL2 i r)) • S.eigenfunL2 i r)
        (S.eigenfunL2 i s) =
      ∑ r ∈ t,
        (S.localSBilin i w (S.eigenfunL2 i r) /
          S.localSBilin i (S.eigenfunL2 i r) (S.eigenfunL2 i r)) *
          S.localSBilin i (S.eigenfunL2 i r) (S.eigenfunL2 i s) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, S.localSBilin_def]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (G.hcell_le i)
        (Lp.coeFn_zero ℝ 2 (volume.restrict (P.Omega : Set Domain2D)))] with z hz
      rw [hz, Pi.zero_apply, mul_zero, zero_mul]
    | @insert a u ha ih =>
      rw [Finset.sum_insert ha, S.localSBilin_add_left, S.localSBilin_smul_left, ih,
        Finset.sum_insert ha]
  rw [hsum, Finset.sum_eq_single s]
  · have hpos : 0 < S.localSBilin i (S.eigenfunL2 i s) (S.eigenfunL2 i s) := by
      rw [S.localSBilin_eigenfunL2_eigenfunL2]
      simpa only [sq, mul_assoc] using S.heigenfun_norm_pos i s
    exact div_mul_cancel₀ _ hpos.ne'
  · intro r _ hrs
    have horth : S.localSBilin i (S.eigenfunL2 i r) (S.eigenfunL2 i s) = 0 := by
      rw [S.localSBilin_eigenfunL2_eigenfunL2]
      exact S.heigenfun_orth i hrs
    rw [horth, mul_zero]
  · intro hm
    exact absurd (Finset.mem_univ s) hm

/-- Feasibility of `φ_j^{(i)}`-orthogonality inside `V_0(K_{i,m})` for any `m : ℕ`. -/
theorem exists_isPhiOrthogonal_zeroTrace (i : Fin G.numCoarse) (j : Fin (S.numModes i)) (m : ℕ) :
    ∃ ψ₀ ∈ P.zeroTraceSubmodule (G.oversample i m), S.IsPhiOrthogonal i j ψ₀ := by
  obtain ⟨v, hv_proj, _, hv_zero⟩ := S.exists_rightInverse_globalProj (S.eigenfunL2 i j)
  have hpi_i : S.localProj i (S.eigenfunL2 i j) = S.eigenfunL2 i j :=
    localProj_eigenfun_self S i j
  have hpi_other : ∀ r : Fin G.numCoarse, r ≠ i → S.localProj r (S.eigenfunL2 i j) = 0 :=
    fun r hri ↦ localProj_eigenfun_of_ne S hri j
  have hv_cell : v ∈ P.zeroTraceSubmodule (G.cell i) := by
    rw [P.mem_zeroTraceSubmodule_iff]
    have hother_ae : ∀ r : Fin G.numCoarse, r ≠ i →
        ∀ᵐ x ∂volume.restrict (P.Omega : Set Domain2D),
          x ∈ (G.cell r : Set Domain2D) →
            TauCeti.W1p.value (v : TauCeti.W1p volume P.Omega 2) x = 0 := by
      intro r hri
      have hzr := hv_zero r (hpi_other r hri)
      rw [ae_restrict_iff' (G.cell r).isOpen.measurableSet] at hzr
      exact ae_restrict_of_ae hzr
    have hall_other : ∀ᵐ x ∂volume.restrict (P.Omega : Set Domain2D),
        ∀ r ∈ (Finset.univ.erase i : Finset (Fin G.numCoarse)),
          x ∈ (G.cell r : Set Domain2D) →
            TauCeti.W1p.value (v : TauCeti.W1p volume P.Omega 2) x = 0 := by
      rw [Filter.eventually_all_finset]
      intro r hr
      exact hother_ae r (Finset.ne_of_mem_erase hr)
    have hnot_null : ∀ᵐ x ∂volume.restrict (P.Omega : Set Domain2D),
        x ∉ (P.Omega : Set Domain2D) \ ⋃ r : Fin G.numCoarse, (G.cell r : Set Domain2D) := by
      rw [ae_restrict_iff' P.Omega.isOpen.measurableSet, ae_iff]
      simp only [Classical.not_imp, not_not]
      exact measure_mono_null (fun _ hx ↦ hx.2) G.hcell_cover
    filter_upwards [ae_restrict_mem P.Omega.isOpen.measurableSet, hall_other, hnot_null] with
      x hxO hoth hnn hxi
    by_cases hex : ∃ r : Fin G.numCoarse, x ∈ (G.cell r : Set Domain2D)
    · rcases hex with ⟨r, hxr⟩
      have hri : r ≠ i := fun h ↦ hxi (h ▸ hxr)
      exact hoth r (Finset.mem_erase.mpr ⟨hri, Finset.mem_univ r⟩) hxr
    · exact absurd ⟨hxO, by simpa using hex⟩ hnn
  have hproj_i :
      S.localProj i (TauCeti.W1p.value (v : TauCeti.W1p volume P.Omega 2)) =
        S.eigenfunL2 i j := by
    have hglob_e : S.globalProj (S.eigenfunL2 i j) = S.eigenfunL2 i j := by
      rw [S.globalProj_def, Finset.sum_eq_single i]
      · exact hpi_i
      · intro b _ hbi
        exact hpi_other b hbi
      · intro hm
        exact absurd (Finset.mem_univ i) hm
    have hloc := (congrArg (S.localProj i) hv_proj).trans
      ((congrArg (S.localProj i) hglob_e).trans hpi_i)
    have hself :
        S.localProj i (S.globalProj (TauCeti.W1p.value (v : TauCeti.W1p volume P.Omega 2))) =
          S.localProj i (TauCeti.W1p.value (v : TauCeti.W1p volume P.Omega 2)) := by
      rw [S.globalProj_def, localProj_sum S, Finset.sum_eq_single i]
      · exact localProj_localProj_self S i _
      · intro b _ hbi
        exact localProj_localProj_of_ne S hbi.symm _
      · intro hm
        exact absurd (Finset.mem_univ i) hm
    exact hself.symm.trans hloc
  have horth_i : ∀ s : Fin (S.numModes i),
      S.localSBilin i (TauCeti.W1p.value (v : TauCeti.W1p volume P.Omega 2))
        (S.eigenfunL2 i s) =
        S.localSBilin i (S.eigenfunL2 i j) (S.eigenfunL2 i s) := by
    intro s
    have h0 := congrArg (fun z ↦ S.localSBilin i z (S.eigenfunL2 i s)) hproj_i
    exact (localSBilin_localProj_eigenfun S i _ s).symm.trans h0
  let normSq : ℝ := S.localSBilin i (S.eigenfunL2 i j) (S.eigenfunL2 i j)
  have hnorm_pos : 0 < normSq := by
    dsimp only [normSq]
    rw [S.localSBilin_eigenfunL2_eigenfunL2]
    simpa only [sq, mul_assoc] using S.heigenfun_norm_pos i j
  have hψ₀_over : (normSq⁻¹ • v) ∈ P.zeroTraceSubmodule (G.oversample i m) :=
    Submodule.smul_mem _ _
      (zeroTraceSubmodule_cell_le_oversample (cell_mem_oversampleCells_self (G := G) i m) hv_cell)
  have hψ₀_orth : S.IsPhiOrthogonal i j (normSq⁻¹ • v) := by
    refine (S.isPhiOrthogonal_iff (i := i) (j := j) (ψ := normSq⁻¹ • v)).mpr ⟨?_, ?_⟩
    · rw [value_h10_smul_sp, S.globalSBilin_smul_left,
        S.globalSBilin_eigenfunL2_eq_localSBilin, horth_i j]
      exact inv_mul_cancel₀ hnorm_pos.ne'
    · intro i' j' hij'
      rw [value_h10_smul_sp, S.globalSBilin_smul_left]
      by_cases hi'i : i' = i
      · subst hi'i
        have hj'j : j' ≠ j := fun h ↦ hij' (congrArg (Sigma.mk i') h)
        rw [S.globalSBilin_eigenfunL2_eq_localSBilin, horth_i j',
          S.localSBilin_eigenfunL2_eigenfunL2]
        have horth : (∫ x in G.cell i', G.meshSize ^ (-2 : ℝ) * P.kappa x * ‖P.beta x‖ ^ 2 *
            TauCeti.W1p.value (S.eigenfun i' j) x *
            TauCeti.W1p.value (S.eigenfun i' j') x) = 0 := by
          simpa only [mul_assoc] using S.heigenfun_orth i' hj'j.symm
        rw [horth, mul_zero]
      · rw [S.globalSBilin_eigenfunL2_eq_localSBilin, S.localSBilin_eigenfunL2_eq_right]
        have hzero_int : (∫ x in G.cell i', G.meshSize ^ (-2 : ℝ) * P.kappa x * ‖P.beta x‖ ^ 2 *
            TauCeti.W1p.value (v : TauCeti.W1p volume P.Omega 2) x *
            TauCeti.W1p.value (S.eigenfun i' j') x) = 0 := by
          refine integral_eq_zero_of_ae ?_
          have hdisj := G.hcell_disjoint (Ne.symm hi'i)
          rw [P.mem_zeroTraceSubmodule_iff] at hv_cell
          filter_upwards [ae_restrict_mem (G.cell i').isOpen.measurableSet,
            ae_restrict_of_ae_restrict_of_subset (G.hcell_le i') hv_cell] with x hxi' hvx
          simp [hvx (Set.disjoint_right.mp hdisj hxi')]
        rw [hzero_int, mul_zero]
  exact ⟨normSq⁻¹ • v, hψ₀_over, hψ₀_orth⟩

/-- Feasibility of `φ_j^{(i)}`-orthogonality in `H¹₀(Ω)`. -/
theorem exists_isPhiOrthogonal (i : Fin G.numCoarse) (j : Fin (S.numModes i)) :
    ∃ ψ₀ : H10 P.Omega, S.IsPhiOrthogonal i j ψ₀ := by
  obtain ⟨ψ₀, _, horth⟩ := S.exists_isPhiOrthogonal_zeroTrace i j 0
  exact ⟨ψ₀, horth⟩

/-- Local multiscale basis function `ψ_{j,ms}^{(i)} ∈ V_0(K_{i,m})` solving (3.4). -/
def localMultiscaleBasis (i : Fin G.numCoarse) (j : Fin (S.numModes i)) (m : ℕ) : H10 P.Omega :=
  (S.existsUnique_isLocalMultiscaleBasis (S.exists_isPhiOrthogonal_zeroTrace i j m)).choose

theorem localMultiscaleBasis_spec (i : Fin G.numCoarse) (j : Fin (S.numModes i)) (m : ℕ) :
    S.IsLocalMultiscaleBasis i j m (S.localMultiscaleBasis i j m) :=
  (S.existsUnique_isLocalMultiscaleBasis (S.exists_isPhiOrthogonal_zeroTrace i j m)).choose_spec.1

/-- Global multiscale basis function `ψ_j^{(i)} ∈ H¹₀(Ω)` solving (3.6). -/
def globalMultiscaleBasis (i : Fin G.numCoarse) (j : Fin (S.numModes i)) : H10 P.Omega :=
  (S.existsUnique_isGlobalMultiscaleBasis (S.exists_isPhiOrthogonal i j)).choose

theorem globalMultiscaleBasis_spec (i : Fin G.numCoarse) (j : Fin (S.numModes i)) :
    S.IsGlobalMultiscaleBasis i j (S.globalMultiscaleBasis i j) :=
  (S.existsUnique_isGlobalMultiscaleBasis (S.exists_isPhiOrthogonal i j)).choose_spec.1

private theorem map_finset_sum {M : Type*} [AddCommMonoid M]
    (f : M → ℝ) (hf0 : f 0 = 0) (hfadd : ∀ u v, f (u + v) = f u + f v)
    {ι : Type*} (s : Finset ι) (g : ι → M) :
    f (∑ x ∈ s, g x) = ∑ x ∈ s, f (g x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hf0]
  | @insert a t ha ih => rw [Finset.sum_insert ha, hfadd, ih, Finset.sum_insert ha]

private theorem globalSBilin_doubleSum_left
    (cells : Finset (Fin G.numCoarse))
    (c : (r : Fin G.numCoarse) → Fin (S.numModes r) → ℝ)
    (w : (r : Fin G.numCoarse) → Fin (S.numModes r) → H10 P.Omega)
    (z : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))) :
    S.globalSBilin
      (TauCeti.W1p.value
        ((∑ r ∈ cells, ∑ s : Fin (S.numModes r), c r s • w r s : H10 P.Omega) :
          TauCeti.W1p volume P.Omega 2)) z =
    ∑ r ∈ cells, ∑ s : Fin (S.numModes r),
      c r s * S.globalSBilin (TauCeti.W1p.value (w r s : TauCeti.W1p volume P.Omega 2)) z := by
  rw [value_h10_sum_sp,
    map_finset_sum (fun u ↦ S.globalSBilin u z) (globalSBilin_zero_left S z)
      (fun u v ↦ S.globalSBilin_add_left u v z)]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [value_h10_sum_sp,
    map_finset_sum (fun u ↦ S.globalSBilin u z) (globalSBilin_zero_left S z)
      (fun u v ↦ S.globalSBilin_add_left u v z)]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [value_h10_smul_sp, S.globalSBilin_smul_left]

private theorem diffBilin_doubleSum_right
    (cells : Finset (Fin G.numCoarse)) (ψ : H10 P.Omega)
    (c : (r : Fin G.numCoarse) → Fin (S.numModes r) → ℝ)
    (w : (r : Fin G.numCoarse) → Fin (S.numModes r) → H10 P.Omega) :
    P.diffBilin ψ (∑ r ∈ cells, ∑ s : Fin (S.numModes r), c r s • w r s) =
    ∑ r ∈ cells, ∑ s : Fin (S.numModes r), c r s * P.diffBilin ψ (w r s) := by
  rw [map_finset_sum (fun u ↦ P.diffBilin ψ u) (P.diffBilin_zero_right ψ)
    (fun u v ↦ P.diffBilin_add_right ψ u v)]
  simp_rw [map_finset_sum (fun u ↦ P.diffBilin ψ u) (P.diffBilin_zero_right ψ)
    (fun u v ↦ P.diffBilin_add_right ψ u v), P.diffBilin_smul_right]

private theorem globalSBilin_doubleSum_eigenfun_right
    (cells : Finset (Fin G.numCoarse))
    (u : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D)))
    (c : (r : Fin G.numCoarse) → Fin (S.numModes r) → ℝ) :
    S.globalSBilin u
      (∑ r ∈ cells, ∑ s : Fin (S.numModes r), c r s • S.eigenfunL2 r s) =
    ∑ r ∈ cells, ∑ s : Fin (S.numModes r), c r s * S.localSBilin r u (S.eigenfunL2 r s) := by
  rw [map_finset_sum (fun z ↦ S.globalSBilin u z) (globalSBilin_zero_right S u)
    (fun z₁ z₂ ↦ S.globalSBilin_add_right u z₁ z₂)]
  simp_rw [map_finset_sum (fun z ↦ S.globalSBilin u z) (globalSBilin_zero_right S u)
    (fun z₁ z₂ ↦ S.globalSBilin_add_right u z₁ z₂), S.globalSBilin_smul_right,
    S.globalSBilin_eigenfunL2_eq_localSBilin]

private theorem isLocalMultiscaleBasis_saddlePoint_s_eq
    (i : Fin G.numCoarse) (j : Fin (S.numModes i)) (m : ℕ) (ψ : H10 P.Omega)
    (hψ_orth : S.IsPhiOrthogonal i j ψ)
    {q : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))}
    (hq_mem : q ∈ S.localAuxSubmoduleOversample i m) :
    S.globalSBilin (TauCeti.W1p.value (ψ : TauCeti.W1p volume P.Omega 2) -
      (S.localSBilin i (S.eigenfunL2 i j) (S.eigenfunL2 i j))⁻¹ • S.eigenfunL2 i j) q = 0 := by
  have horth_ψ := (S.isPhiOrthogonal_iff (i := i) (j := j) (ψ := ψ)).mp hψ_orth
  let w : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D)) :=
    TauCeti.W1p.value (ψ : TauCeti.W1p volume P.Omega 2) -
      (S.localSBilin i (S.eigenfunL2 i j) (S.eigenfunL2 i j))⁻¹ • S.eigenfunL2 i j
  change S.globalSBilin w q = 0
  have hdiff_ker :
      ∀ (r : Fin G.numCoarse) (s : Fin (S.numModes r)),
        S.globalSBilin w (S.eigenfunL2 r s) = 0 := by
    intro r s
    dsimp only [w]
    rw [S.globalSBilin_sub_left, S.globalSBilin_smul_left]
    by_cases hrs : (⟨r, s⟩ : Σ a, Fin (S.numModes a)) = ⟨i, j⟩
    · cases hrs
      rw [horth_ψ.1, S.globalSBilin_eigenfunL2_eq_localSBilin]
      have hpos : 0 < S.localSBilin i (S.eigenfunL2 i j) (S.eigenfunL2 i j) := by
        rw [S.localSBilin_eigenfunL2_eigenfunL2]
        simpa only [sq, mul_assoc] using S.heigenfun_norm_pos i j
      rw [inv_mul_cancel₀ hpos.ne', sub_self]
    · rw [horth_ψ.2 r s hrs, S.globalSBilin_eigenfunL2_eq_localSBilin]
      have horth_e : S.localSBilin r (S.eigenfunL2 i j) (S.eigenfunL2 r s) = 0 := by
        by_cases hri : r = i
        · subst hri
          have hsj : s ≠ j := fun h ↦ hrs (congrArg (Sigma.mk r) h)
          rw [S.localSBilin_eigenfunL2_eigenfunL2]
          simpa only [mul_assoc] using S.heigenfun_orth r hsj.symm
        · rw [S.localSBilin_def]
          refine integral_eq_zero_of_ae ?_
          have hdisj := G.hcell_disjoint hri
          filter_upwards [ae_restrict_mem (G.cell r).isOpen.measurableSet,
            ae_restrict_of_ae_restrict_of_subset (G.hcell_le r)
              (S.eigenfunL2_ae_eq_zero_of_notMem i j)] with x hxr hx0
          rw [hx0 (Set.disjoint_left.mp hdisj hxr), mul_zero, zero_mul, Pi.zero_apply]
      rw [horth_e, mul_zero, sub_self]
  exact S.localAuxSubmoduleOversample_le i m (S.globalSBilinRightKernel w)
    (fun r _ s ↦ hdiff_ker r s) hq_mem

private theorem isLocalMultiscaleBasis_imp_exists_saddlePoint
    (i : Fin G.numCoarse) (j : Fin (S.numModes i)) (m : ℕ) (ψ : H10 P.Omega)
    (hψ_raw : S.IsLocalMultiscaleBasis i j m ψ) :
    ∃ lam, S.IsLocalMultiscaleSaddlePoint i j m ψ lam := by
  have hψ := (isLocalMultiscaleBasis_iff (S := S)).mp hψ_raw
  choose w hw_mem hw_orth using fun (r : Fin G.numCoarse) (s : Fin (S.numModes r)) ↦
    S.exists_isPhiOrthogonal_zeroTrace r s 0
  have hw_over : ∀ (r : Fin G.numCoarse) (hr : r ∈ G.oversampleCells i m)
      (s : Fin (S.numModes r)), w r s ∈ P.zeroTraceSubmodule (G.oversample i m) := by
    intro r hr s
    have hm := hw_mem r s
    rw [(G.hoversample_zero r).1] at hm
    exact zeroTraceSubmodule_cell_le_oversample hr hm
  let lam : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D)) :=
    ∑ r ∈ G.oversampleCells i m, ∑ s : Fin (S.numModes r),
      (-P.diffBilin ψ (w r s)) • S.eigenfunL2 r s
  have hlam_mem : lam ∈ S.localAuxSubmoduleOversample i m := by
    refine Submodule.sum_mem _ fun r hr ↦ Submodule.sum_mem _ fun s _ ↦ ?_
    exact Submodule.smul_mem _ _ (S.eigenfun_mem_localAuxSubmoduleOversample hr s)
  refine ⟨lam, hψ.1, hlam_mem, ?_, ?_⟩
  · intro p hp
    let p_corr : H10 P.Omega :=
      ∑ r ∈ G.oversampleCells i m, ∑ s : Fin (S.numModes r),
        S.localSBilin r (TauCeti.W1p.value (p : TauCeti.W1p volume P.Omega 2))
          (S.eigenfunL2 r s) • w r s
    have hp_corr_mem : p_corr ∈ P.zeroTraceSubmodule (G.oversample i m) := by
      refine Submodule.sum_mem _ fun r hr ↦ Submodule.sum_mem _ fun s _ ↦ ?_
      exact Submodule.smul_mem _ _ (hw_over r hr s)
    have hp_tilde_ker : p - p_corr ∈ S.auxKernel := by
      rw [S.mem_auxKernel_iff, S.globalProj_def]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [S.localProj_def]
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      have horth_kt : S.localSBilin k
          (TauCeti.W1p.value ((p - p_corr : H10 P.Omega) : TauCeti.W1p volume P.Omega 2))
          (S.eigenfunL2 k t) = 0 := by
        rw [value_h10_sub_sp, S.localSBilin_sub_left,
          ← S.globalSBilin_eigenfunL2_eq_localSBilin k t
            (TauCeti.W1p.value (p_corr : TauCeti.W1p volume P.Omega 2)),
          globalSBilin_doubleSum_left S]
        by_cases hk : k ∈ G.oversampleCells i m
        · rw [Finset.sum_eq_single k]
          · rw [Finset.sum_eq_single t]
            · have h1 : S.globalSBilin
                  (TauCeti.W1p.value (w k t : TauCeti.W1p volume P.Omega 2))
                  (S.eigenfunL2 k t) = 1 :=
                ((S.isPhiOrthogonal_iff (i := k) (j := t) (ψ := w k t)).mp (hw_orth k t)).1
              rw [h1, mul_one, sub_self]
            · intro s _ hst
              have hne : (⟨k, t⟩ : Σ a, Fin (S.numModes a)) ≠ ⟨k, s⟩ := by
                intro h
                exact hst (eq_of_heq (Sigma.mk.inj_iff.mp h).2).symm
              have h0 : S.globalSBilin
                  (TauCeti.W1p.value (w k s : TauCeti.W1p volume P.Omega 2))
                  (S.eigenfunL2 k t) = 0 :=
                ((S.isPhiOrthogonal_iff (i := k) (j := s) (ψ := w k s)).mp (hw_orth k s)).2
                  k t hne
              rw [h0, mul_zero]
            · intro hm
              exact absurd (Finset.mem_univ t) hm
          · intro r _ hrk
            refine Finset.sum_eq_zero fun s _ ↦ ?_
            have hne : (⟨k, t⟩ : Σ a, Fin (S.numModes a)) ≠ ⟨r, s⟩ := by
              intro h
              exact hrk (congrArg Sigma.fst h).symm
            have h0 : S.globalSBilin
                (TauCeti.W1p.value (w r s : TauCeti.W1p volume P.Omega 2))
                (S.eigenfunL2 k t) = 0 :=
              ((S.isPhiOrthogonal_iff (i := r) (j := s) (ψ := w r s)).mp (hw_orth r s)).2
                k t hne
            rw [h0, mul_zero]
          · intro hm
            exact absurd hk hm
        · have hp_zero : S.localSBilin k
              (TauCeti.W1p.value (p : TauCeti.W1p volume P.Omega 2))
              (S.eigenfunL2 k t) = 0 := by
            rw [← S.globalSBilin_eigenfunL2_eq_localSBilin]
            exact S.globalSBilin_eigenfun_eq_zero_of_notMem_oversampleCells t hp hk
          have hsum_zero : (∑ r ∈ G.oversampleCells i m, ∑ s : Fin (S.numModes r),
              S.localSBilin r (TauCeti.W1p.value (p : TauCeti.W1p volume P.Omega 2))
                (S.eigenfunL2 r s) *
                S.globalSBilin (TauCeti.W1p.value (w r s : TauCeti.W1p volume P.Omega 2))
                  (S.eigenfunL2 k t)) = 0 := by
            refine Finset.sum_eq_zero fun r hr ↦ Finset.sum_eq_zero fun s _ ↦ ?_
            have hrk : r ≠ k := fun h ↦ hk (h ▸ hr)
            have hne : (⟨k, t⟩ : Σ a, Fin (S.numModes a)) ≠ ⟨r, s⟩ := by
              intro h
              exact hrk (congrArg Sigma.fst h).symm
            have h0 : S.globalSBilin
                (TauCeti.W1p.value (w r s : TauCeti.W1p volume P.Omega 2))
                (S.eigenfunL2 k t) = 0 :=
              ((S.isPhiOrthogonal_iff (i := r) (j := s) (ψ := w r s)).mp (hw_orth r s)).2
                k t hne
            rw [h0, mul_zero]
          rw [hp_zero, hsum_zero, sub_self]
      rw [horth_kt, zero_div, zero_smul]
    have horth_a : P.diffBilin ψ (p - p_corr) = 0 :=
      S.diffBilin_eq_zero_of_isLocalMultiscaleBasis hψ_raw (sub_mem hp hp_corr_mem) hp_tilde_ker
    rw [P.diffBilin_sub_right] at horth_a
    have hp_corr_a : P.diffBilin ψ p_corr =
        ∑ r ∈ G.oversampleCells i m, ∑ s : Fin (S.numModes r),
          S.localSBilin r (TauCeti.W1p.value (p : TauCeti.W1p volume P.Omega 2))
            (S.eigenfunL2 r s) *
            P.diffBilin ψ (w r s) :=
      diffBilin_doubleSum_right S (G.oversampleCells i m) ψ _ w
    have hlam_s : S.globalSBilin (TauCeti.W1p.value (p : TauCeti.W1p volume P.Omega 2)) lam =
        ∑ r ∈ G.oversampleCells i m, ∑ s : Fin (S.numModes r),
          (-P.diffBilin ψ (w r s)) *
            S.localSBilin r (TauCeti.W1p.value (p : TauCeti.W1p volume P.Omega 2))
              (S.eigenfunL2 r s) :=
      globalSBilin_doubleSum_eigenfun_right S (G.oversampleCells i m)
        (TauCeti.W1p.value (p : TauCeti.W1p volume P.Omega 2)) _
    have hneg_sum :
        (∑ r ∈ G.oversampleCells i m, ∑ s : Fin (S.numModes r),
          (-P.diffBilin ψ (w r s)) *
            S.localSBilin r (TauCeti.W1p.value (p : TauCeti.W1p volume P.Omega 2))
              (S.eigenfunL2 r s)) =
        -(∑ r ∈ G.oversampleCells i m, ∑ s : Fin (S.numModes r),
          S.localSBilin r (TauCeti.W1p.value (p : TauCeti.W1p volume P.Omega 2))
            (S.eigenfunL2 r s) *
            P.diffBilin ψ (w r s)) := by
      simp only [neg_mul, mul_comm, Finset.sum_neg_distrib]
    linarith
  · exact fun _ hq_mem ↦ isLocalMultiscaleBasis_saddlePoint_s_eq S i j m ψ hψ.2.1 hq_mem

private theorem exists_saddlePoint_imp_isLocalMultiscaleBasis
    (i : Fin G.numCoarse) (j : Fin (S.numModes i)) (m : ℕ) (ψ : H10 P.Omega)
    (hex : ∃ lam, S.IsLocalMultiscaleSaddlePoint i j m ψ lam) :
    S.IsLocalMultiscaleBasis i j m ψ := by
  rcases hex with ⟨lam, hψ_mem, hlam_mem, hsp1, hsp2⟩
  have hψ_orth : S.IsPhiOrthogonal i j ψ := by
    refine (S.isPhiOrthogonal_iff (i := i) (j := j) (ψ := ψ)).mpr ⟨?_, ?_⟩
    · have hi_over : i ∈ G.oversampleCells i m := cell_mem_oversampleCells_self (G := G) i m
      have hq0 := hsp2 (S.eigenfunL2 i j) (S.eigenfun_mem_localAuxSubmoduleOversample hi_over j)
      rw [S.globalSBilin_sub_left, S.globalSBilin_smul_left, sub_eq_zero] at hq0
      have hpos : 0 < S.localSBilin i (S.eigenfunL2 i j) (S.eigenfunL2 i j) := by
        rw [S.localSBilin_eigenfunL2_eigenfunL2]
        simpa only [sq, mul_assoc] using S.heigenfun_norm_pos i j
      rw [hq0, S.globalSBilin_eigenfunL2_eq_localSBilin]
      exact inv_mul_cancel₀ hpos.ne'
    · intro r s hrs
      by_cases hr : r ∈ G.oversampleCells i m
      · have hq0 := hsp2 (S.eigenfunL2 r s) (S.eigenfun_mem_localAuxSubmoduleOversample hr s)
        rw [S.globalSBilin_sub_left, S.globalSBilin_smul_left, sub_eq_zero] at hq0
        rw [hq0, S.globalSBilin_eigenfunL2_eq_localSBilin]
        have horth_e : S.localSBilin r (S.eigenfunL2 i j) (S.eigenfunL2 r s) = 0 := by
          by_cases hri : r = i
          · subst hri
            have hsj : s ≠ j := fun h ↦ hrs (congrArg (Sigma.mk r) h)
            rw [S.localSBilin_eigenfunL2_eigenfunL2]
            simpa only [mul_assoc] using S.heigenfun_orth r hsj.symm
          · rw [S.localSBilin_def]
            refine integral_eq_zero_of_ae ?_
            have hdisj := G.hcell_disjoint hri
            filter_upwards [ae_restrict_mem (G.cell r).isOpen.measurableSet,
              ae_restrict_of_ae_restrict_of_subset (G.hcell_le r)
                (S.eigenfunL2_ae_eq_zero_of_notMem i j)] with x hxr hx0
            rw [hx0 (Set.disjoint_left.mp hdisj hxr), mul_zero, zero_mul, Pi.zero_apply]
        rw [horth_e, mul_zero]
      · exact S.globalSBilin_eigenfun_eq_zero_of_notMem_oversampleCells s hψ_mem hr
  refine (isLocalMultiscaleBasis_iff (S := S)).mpr ⟨hψ_mem, hψ_orth, ?_⟩
  intro φ hφ_mem hφ_orth
  let d : H10 P.Omega := φ - ψ
  have hd_ker : d ∈ S.auxKernel := S.sub_mem_auxKernel_of_isPhiOrthogonal hφ_orth hψ_orth
  have hs_d_lam :
      S.globalSBilin (TauCeti.W1p.value (d : TauCeti.W1p volume P.Omega 2)) lam = 0 := by
    refine S.localAuxSubmoduleOversample_le i m
      (S.globalSBilinRightKernel (TauCeti.W1p.value (d : TauCeti.W1p volume P.Omega 2)))
      (fun r _ s ↦ ?_) hlam_mem
    change S.globalSBilin (TauCeti.W1p.value (d : TauCeti.W1p volume P.Omega 2))
      (S.eigenfunL2 r s) = 0
    rw [S.globalSBilin_eigenfunL2_eq_localSBilin]
    exact S.localSBilin_eigenfun_eq_zero_of_mem_auxKernel hd_ker r s
  have ha_d : P.diffBilin ψ d = 0 := by
    have h0 := hsp1 d (sub_mem hφ_mem hψ_mem)
    linarith
  have hφ_eq : φ = ψ + d := by
    simp only [d]
    abel
  rw [hφ_eq, P.diffBilin_add_self, ha_d]
  linarith [P.diffBilin_self_nonneg d]

/-- **Remark 3.1**:
equivalence between the constrained minimization problem (3.4) and the Lagrange-multiplier
saddle-point system on `V_0(K_{i,m}) × V_{aux}^{(i)}(K_{i,m})`. -/
theorem isLocalMultiscaleBasis_iff_exists_saddlePoint
    (i : Fin G.numCoarse) (j : Fin (S.numModes i)) (m : ℕ) (ψ : H10 P.Omega) :
    S.IsLocalMultiscaleBasis i j m ψ ↔ ∃ lam, S.IsLocalMultiscaleSaddlePoint i j m ψ lam :=
  ⟨isLocalMultiscaleBasis_imp_exists_saddlePoint S i j m ψ,
    exists_saddlePoint_imp_isLocalMultiscaleBasis S i j m ψ⟩

/-- `a`-orthogonal direct-sum disjointness `V_glo ⊓ Ṽ = ⊥` (Section 3, line 241). -/
theorem disjoint_globalMultiscaleSubmodule_auxKernel
    {ψ_glo : (i : Fin G.numCoarse) → Fin (S.numModes i) → H10 P.Omega}
    (hψ_glo : ∀ i j, S.IsGlobalMultiscaleBasis i j (ψ_glo i j)) :
    Disjoint (S.globalMultiscaleSubmodule ψ_glo) S.auxKernel := by
  rw [Submodule.disjoint_def]
  intro v hv_glo hv_ker
  have ha0 : P.diffBilin v v = 0 :=
    S.diffBilin_eq_zero_of_mem_globalMultiscaleSubmodule hψ_glo hv_glo hv_ker
  have hcoer := P.coercive_const_mul_norm_sq_le_diffBilin v
  have hc : 0 < P.kappa0 / (1 + P.poincareConst ^ 2) := div_pos P.kappa0_pos (by positivity)
  have hsq0 : ‖v‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right (hcoer.trans_eq ha0) hc
  have hnorm0 : ‖(v : TauCeti.W1p volume P.Omega 2)‖ = 0 := by
    have hv0 : ‖v‖ = 0 := sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))
    simpa only [Submodule.norm_coe] using hv0
  exact Subtype.ext (norm_eq_zero.mp hnorm0)

/-- Direct-sum decomposition `H¹₀(Ω) = V_glo ⊔ Ṽ` (Section 3, line 241). -/
theorem sup_globalMultiscaleSubmodule_auxKernel
    {ψ_glo : (i : Fin G.numCoarse) → Fin (S.numModes i) → H10 P.Omega}
    (hψ_glo : ∀ i j, S.IsGlobalMultiscaleBasis i j (ψ_glo i j)) :
    S.globalMultiscaleSubmodule ψ_glo ⊔ S.auxKernel = ⊤ := by
  rw [eq_top_iff]
  intro u _
  have hsplit : u = S.energyProjection ψ_glo u + (u - S.energyProjection ψ_glo u) := by abel
  rw [hsplit]
  exact Submodule.add_mem_sup (S.energyProjection_mem ψ_glo u)
    (S.sub_energyProjection_mem_auxKernel hψ_glo u)

/-- Invariance of `V_aux` under `π`: `π(v_aux) = v_aux` for all `v_aux ∈ V_aux`. -/
theorem globalProj_eq_self_of_mem_globalAuxSubmodule
    {v_aux : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))}
    (hv : v_aux ∈ S.globalAuxSubmodule) :
    S.globalProj v_aux = v_aux := by
  rw [S.globalAuxSubmodule_def] at hv
  induction hv using Submodule.iSup_induction' with
  | mem r x hx =>
    rw [S.localAuxSubmodule_def] at hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      rcases hy with ⟨s, rfl⟩
      rw [S.globalProj_def, Finset.sum_eq_single r]
      · exact localProj_eigenfun_self S r s
      · intro k _ hkr
        exact localProj_eigenfun_of_ne S hkr s
      · intro hm
        exact absurd (Finset.mem_univ r) hm
    | zero => exact S.globalProj_zero
    | add a b _ _ iha ihb => rw [S.globalProj_add, iha, ihb]
    | smul c a _ iha => rw [S.globalProj_smul, iha]
  | zero => exact S.globalProj_zero
  | add a b _ _ iha ihb => rw [S.globalProj_add, iha, ihb]

/-- **Lemma 4.2**, stated directly for `v_aux ∈ V_aux`:
there exists `v ∈ H¹₀(Ω)` with `π(v) = v_aux`, `‖v‖_a² ≤ D ‖v_aux‖_s²`, and `v = 0` a.e. on
every coarse block `K_i` where `π_i(v_aux) = 0` (`supp(v) ⊆ supp(v_aux)`). -/
theorem exists_rightInverse_of_mem_globalAuxSubmodule
    {v_aux : Lp ℝ 2 (volume.restrict (P.Omega : Set Domain2D))}
    (hv : v_aux ∈ S.globalAuxSubmodule) :
    ∃ v : H10 P.Omega,
      S.globalProj (TauCeti.W1p.value (v : TauCeti.W1p volume P.Omega 2)) = v_aux ∧
      P.energyNorm v ^ 2 ≤ S.rightInverseConst * S.sNorm v_aux ^ 2 ∧
      ∀ i : Fin G.numCoarse, S.localProj i v_aux = 0 →
        ∀ᵐ x ∂volume.restrict (G.cell i),
          TauCeti.W1p.value (v : TauCeti.W1p volume P.Omega 2) x = 0 := by
  obtain ⟨v, hproj, henergy, hsupp⟩ := S.exists_rightInverse_globalProj v_aux
  have hpi := S.globalProj_eq_self_of_mem_globalAuxSubmodule hv
  refine ⟨v, hproj.trans hpi, ?_, hsupp⟩
  simpa only [hpi] using henergy

end LocalSpectralSystem

end Papers.arxiv_2203_16035
