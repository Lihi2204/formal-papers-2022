module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Richard Evan Schwartz, "Trisecting the 9-vertex complex projective plane", arXiv:2205.00595 (v4),
https://arxiv.org/abs/2205.00595v4. Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2205_00595.ComplexCombinatorics
public import TauCeti.AlgebraicTopology.UniversalCover.RealProjective.Projectivization
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Cone
public import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Stellar.Homeomorph

/-!
# The Real Case: Trisecting $\mathbb{R}\mathbb{P}^2$ and $\mathbb{R}\mathbb{P}^2_6$

Formalization of Section 2 ("The Real Case") of Richard Evan Schwartz, *Trisecting the
$9$-vertex complex projective plane* (`arXiv:2205.00595v4`, lines 263–324):
* Smooth trisection of $\mathbb{R}\mathbb{P}^2$: `betaReal`, `betaRealSquareHomeomorph`,
  `betaReal12Homeomorph`, `betaReal13Homeomorph`, `betaReal23Homeomorph`, `betaReal123_ncard`,
  `sigmaReal`, `sigmaRealLit` (`= sigmaReal.symm`).
* Combinatorial $\mathbb{R}\mathbb{P}^2_6$: `rp2Six`, `rp2Six_vertices_card`, `rp2Six_edges_card`,
  `rp2Six_triangles_card`, `rp2Six_pure_two`, `rp2Six_edge_degree_two`, `rp2RealS`.
* Symmetry-breaking subdivision & homeomorphisms to $\mathbb{R}\mathbb{P}^2$: `rp2SixSubdiv`,
  `rp2B`, `rp2BSet`, `isCone_rp2B`, `rp2SubdivRealS`, `rp2SubdivToOrig`,
  `rp2SubdivHomeoRealProjective`, `rp2SixHomeoRealProjective`.
-/

@[expose] public section
namespace Papers.arxiv_2205_00595.RealCase
open Metric Set Function Topology Finset TauCeti TauCeti.RealProjectiveSpace
open scoped LinearAlgebra.Projectivization
noncomputable section

/-! ### 1. Smooth Trisection of `RP²` into Three Squares -/
section SmoothTrisection
/-- Homogeneous-coordinate constructor `[v₀ : v₁ : v₂]` on `TauCeti.RealProjectiveSpace 2`. -/
def rp2OfVec (v : Fin 3 → ℝ) (hv : v ≠ 0) : RealProjectiveSpace 2 :=
  (homeomorphProjectivization 2).symm (Projectivization.mk ℝ v hv)
@[simp] theorem homeomorphProjectivization_rp2OfVec (v : Fin 3 → ℝ) (hv : v ≠ 0) :
    homeomorphProjectivization 2 (rp2OfVec v hv) = Projectivization.mk ℝ v hv :=
  (homeomorphProjectivization 2).apply_symm_apply _
theorem rp2OfVec_eq_iff {v w : Fin 3 → ℝ} (hv : v ≠ 0) (hw : w ≠ 0) :
    rp2OfVec v hv = rp2OfVec w hw ↔ ∃ c : ℝ, c ≠ 0 ∧ c • w = v := by
  rw [rp2OfVec, rp2OfVec, (homeomorphProjectivization 2).symm.injective.eq_iff,
    Projectivization.mk_eq_mk_iff']
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, fun h0 ↦ hv (by simp [← hc, h0]), hc⟩, fun ⟨c, _, hc⟩ ↦ ⟨c, hc⟩⟩
lemma abs_coord_eq_of_mk_eq {v w : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (h : mk 2 v = mk 2 w) (m : Fin 3) : |v.1 m| = |w.1 m| := by
  rcases (mk_eq_mk_iff 2 v w).1 h with rfl | rfl <;> simp
lemma abs_coord_ne_zero_of_forall_le {j : Fin 3}
    (v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (hv : ∀ k : Fin 3, |v.1 k| ≤ |v.1 j|) :
    v.1 j ≠ 0 := fun hj ↦ ne_zero_of_mem_sphere one_ne_zero v
  (by ext k; have hk := hv k; rw [hj, abs_zero] at hk; exact abs_nonpos_iff.1 hk)
/-- The `j`-th square piece `β_j` (`j : Fin 3`) of `RP²`, where `max(|x₀|, |x₁|, |x₂|) = |x_j|`. -/
def betaReal (j : Fin 3) : Set (RealProjectiveSpace 2) :=
  {p | ∃ v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, mk 2 v = p ∧ ∀ k : Fin 3, |v.1 k| ≤ |v.1 j|}
@[simp, grind =] theorem mk_mem_betaReal_iff (j : Fin 3)
    (v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    mk 2 v ∈ betaReal j ↔ ∀ k : Fin 3, |v.1 k| ≤ |v.1 j| :=
  ⟨fun ⟨w, hw, hmax⟩ k ↦ by
    rw [abs_coord_eq_of_mk_eq hw.symm k, abs_coord_eq_of_mk_eq hw.symm j]; exact hmax k,
   fun h ↦ ⟨v, rfl, h⟩⟩
@[simp, grind =] theorem rp2OfVec_mem_betaReal_iff (j : Fin 3) {v : Fin 3 → ℝ} (hv : v ≠ 0) :
    rp2OfVec v hv ∈ betaReal j ↔ ∀ k : Fin 3, |v k| ≤ |v j| := by
  rw [rp2OfVec, homeomorphProjectivization_symm_mk_eq_normalize, mk_mem_betaReal_iff]
  have hn : 0 < ‖WithLp.toLp 2 v‖⁻¹ :=
    inv_pos.2 (norm_pos_iff.2 ((WithLp.toLp_eq_zero 2).not.2 hv))
  refine forall_congr' fun k ↦ ?_
  simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hn]; exact mul_le_mul_iff_right₀ hn
theorem isCompact_betaReal (j : Fin 3) : IsCompact (betaReal j) := by
  have hS : betaReal j = mk 2 '' ⋂ k : Fin 3,
      {v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 | |v.1 k| ≤ |v.1 j|} := by
    ext p; simp only [betaReal, Set.mem_ofPred_eq, Set.mem_image, Set.mem_iInter]
    exact ⟨fun ⟨v, hv, h⟩ ↦ ⟨v, h, hv⟩, fun ⟨v, h, hv⟩ ↦ ⟨v, hv, h⟩⟩
  rw [hS]; refine IsCompact.image (IsClosed.isCompact (isClosed_iInter fun k ↦ isClosed_le ?_ ?_))
    (continuous_mk 2) <;> exact ((PiLp.continuous_apply 2 _ _).comp continuous_subtype_val).abs
theorem isClosed_betaReal (j : Fin 3) : IsClosed (betaReal j) := (isCompact_betaReal j).isClosed
theorem iUnion_betaReal : (⋃ j : Fin 3, betaReal j) = Set.univ := by
  ext p; simp only [mem_iUnion, mem_univ, iff_true]
  induction p using RealProjectiveSpace.inductionOn with | h v => ?_
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 3))
    (fun k ↦ |v.1 k|) Finset.univ_nonempty
  exact ⟨j, (mk_mem_betaReal_iff j v).2 fun k ↦ hj k (Finset.mem_univ k)⟩
theorem betaReal_union_eq_univ : betaReal 0 ∪ betaReal 1 ∪ betaReal 2 = Set.univ := by
  ext p; have hp : p ∈ ⋃ j : Fin 3, betaReal j := iUnion_betaReal.symm ▸ mem_univ p
  simp only [mem_iUnion, Set.mem_union, mem_univ, iff_true] at hp ⊢
  obtain ⟨j, hj⟩ := hp; fin_cases j <;> tauto
theorem interior_betaReal_subset (j : Fin 3) :
    interior (betaReal j) ⊆ {p | ∃ v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      mk 2 v = p ∧ ∀ k : Fin 3, k ≠ j → |v.1 k| < |v.1 j|} := by
  intro p hp; let e := homeomorphProjectivization 2
  let φ := Projectivization.affineOpenPartialHomeomorph (K := ℝ) j
  obtain ⟨v, rfl, hv⟩ := interior_subset hp
  have hvj : v.1 j ≠ 0 := abs_coord_ne_zero_of_forall_le v hv
  have hep_src : e (mk 2 v) ∈ φ.source := by
    rw [Projectivization.affineOpenPartialHomeomorph_toPartialEquiv]; simp [e, hvj]
  have hnhds : e '' betaReal j ∩ φ.source ∈ 𝓝 (e (mk 2 v)) := Filter.inter_mem
    (Filter.mem_of_superset (IsOpen.mem_nhds (e.isOpenMap (interior (betaReal j)) isOpen_interior)
      (mem_image_of_mem e hp)) (Set.image_mono interior_subset)) (φ.open_source.mem_nhds hep_src)
  have hpre : φ.symm ⁻¹' (e '' betaReal j ∩ φ.source) ∈ 𝓝 (φ (e (mk 2 v))) := by
    refine (φ.continuousAt_symm (φ.map_source hep_src)).preimage_mem_nhds ?_
    rw [φ.left_inv hep_src]; exact hnhds
  have hsub : φ.symm ⁻¹' (e '' betaReal j ∩ φ.source) ⊆
      Set.univ.pi fun _ : Fin 2 ↦ Set.Icc (-1 : ℝ) 1 := by
    intro z hz; rcases hz.1 with ⟨_, ⟨w, hw_eq, hw⟩, hzq⟩; subst hw_eq
    have hwj : w.1 j ≠ 0 := abs_coord_ne_zero_of_forall_le w hw
    have hchart := congrArg (Projectivization.affineChart j) hzq
    rw [Projectivization.coe_affineOpenPartialHomeomorph_symm,
      Projectivization.affineChart_symm_apply, Projectivization.affineChart_mk,
      homeomorphProjectivization_mk, Projectivization.affineChart_mk] at hchart
    intro i _; have hi := congrFun hchart i
    simp only [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same, div_one] at hi
    rw [← hi]; exact abs_le.1 (by rw [abs_div, div_le_one (abs_pos.2 hwj)]; exact hw _)
  have hint_box : φ (e (mk 2 v)) ∈ Set.univ.pi fun _ : Fin 2 ↦ Set.Ioo (-1 : ℝ) 1 := by
    have hmem := mem_interior_iff_mem_nhds.2 (Filter.mem_of_superset hpre hsub)
    rwa [interior_pi_set Set.finite_univ, interior_Icc] at hmem
  refine ⟨v, rfl, fun k hkj ↦ ?_⟩
  obtain ⟨i, hi_eq⟩ := Fin.exists_succAbove_eq hkj
  have hi := abs_lt.2 (hint_box i (mem_univ i))
  rw [Projectivization.coe_affineOpenPartialHomeomorph, homeomorphProjectivization_mk,
    Projectivization.affineChart_mk, abs_div, div_lt_one (abs_pos.2 hvj), hi_eq] at hi
  exact hi
theorem disjoint_interior_betaReal {i j : Fin 3} (hij : i ≠ j) :
    Disjoint (interior (betaReal i)) (interior (betaReal j)) := by
  rw [Set.disjoint_left]; intro p hpi hpj
  obtain ⟨v, rfl, hv⟩ := interior_betaReal_subset i hpi
  obtain ⟨w, hw, hwv⟩ := interior_betaReal_subset j hpj
  have h1 : |v.1 j| < |v.1 i| := hv j hij.symm; have h2 : |w.1 i| < |w.1 j| := hwv i hij
  rw [← abs_coord_eq_of_mk_eq hw.symm i, ← abs_coord_eq_of_mk_eq hw.symm j] at h2; linarith
/-- Coordinate vector for the `j`-th square chart `[1 : a : b]` and its cyclic shifts. -/
def squareChartVec (j : Fin 3) (a b : ℝ) : Fin 3 → ℝ :=
  match j with | 0 => ![1, a, b] | 1 => ![b, 1, a] | 2 => ![a, b, 1]
lemma squareChartVec_self (j : Fin 3) (a b : ℝ) : squareChartVec j a b j = 1 := by
  fin_cases j <;> rfl
lemma squareChartVec_ne_zero (j : Fin 3) (a b : ℝ) : squareChartVec j a b ≠ 0 := fun h ↦ by
  have hj := congrFun h j; rw [squareChartVec_self] at hj; exact one_ne_zero hj
/-- Cyclic coordinate shift by `d` on the unit sphere in `ℝ³`. -/
def shiftSphere (d : Fin 3) (v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨WithLp.toLp 2 fun i : Fin 3 ↦ v.1 (i - d), by
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    have hv := v.2
    rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hv
    simp only [Real.norm_eq_abs, sq_abs] at hv ⊢; fin_cases d <;> dsimp <;> linarith⟩
lemma continuous_shiftSphere (d : Fin 3) : Continuous (shiftSphere d) :=
  Continuous.subtype_mk ((PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp
    (continuous_pi fun i ↦ (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) (i - d)).comp
      continuous_subtype_val)) _
/-- Covariant 3-fold symmetry `Σ : [x₀ : x₁ : x₂] ↦ [x₂ : x₀ : x₁]` on `RP²`. -/
def sigmaReal : RealProjectiveSpace 2 ≃ₜ RealProjectiveSpace 2 where
  toFun := RealProjectiveSpace.lift 2 (fun v ↦ mk 2 (shiftSphere 1 v)) fun v ↦ by
    have hneg : shiftSphere 1 (-v) = -shiftSphere 1 v := Subtype.ext (PiLp.ext fun _ ↦ rfl)
    rw [hneg, mk_neg]
  invFun := RealProjectiveSpace.lift 2 (fun v ↦ mk 2 (shiftSphere 2 v)) fun v ↦ by
    have hneg : shiftSphere 2 (-v) = -shiftSphere 2 v := Subtype.ext (PiLp.ext fun _ ↦ rfl)
    rw [hneg, mk_neg]
  left_inv p := by induction p using RealProjectiveSpace.inductionOn with
    | h v => simp only [RealProjectiveSpace.lift_mk]; congr 1; ext i; fin_cases i <;> rfl
  right_inv p := by induction p using RealProjectiveSpace.inductionOn with
    | h v => simp only [RealProjectiveSpace.lift_mk]; congr 1; ext i; fin_cases i <;> rfl
  continuous_toFun := (isQuotientMap_mk 2).continuous_iff.2 <| by
    convert (continuous_mk 2).comp (continuous_shiftSphere 1) using 1
    ext v; simp [RealProjectiveSpace.lift_mk]
  continuous_invFun := (isQuotientMap_mk 2).continuous_iff.2 <| by
    convert (continuous_mk 2).comp (continuous_shiftSphere 2) using 1
    ext v; simp [RealProjectiveSpace.lift_mk]
/-- Literal shift `[x₀ : x₁ : x₂] ↦ [x₁ : x₂ : x₀]` (`CP2paper.tex` line 289). -/
def sigmaRealLit : RealProjectiveSpace 2 ≃ₜ RealProjectiveSpace 2 := sigmaReal.symm
theorem sigmaRealLit_eq_symm : sigmaRealLit = sigmaReal.symm := rfl
@[simp] theorem sigmaReal_mk (v : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    sigmaReal (mk 2 v) = mk 2 (shiftSphere 1 v) := by simp [sigmaReal, RealProjectiveSpace.lift_mk]
theorem sigmaReal_rp2OfVec (v : Fin 3 → ℝ) (hv : v ≠ 0) :
    sigmaReal (rp2OfVec v hv) = rp2OfVec (fun i ↦ v (i - 1))
      (fun h ↦ hv (funext fun i ↦ by simpa using congrFun h (i + 1))) := by
  apply (homeomorphProjectivization 2).injective
  rw [rp2OfVec, homeomorphProjectivization_symm_mk_eq_normalize, sigmaReal_mk,
    homeomorphProjectivization_mk, homeomorphProjectivization_rp2OfVec,
    Projectivization.mk_eq_mk_iff']
  refine ⟨‖WithLp.toLp 2 v‖⁻¹, funext fun i ↦ ?_⟩; simp [shiftSphere, PiLp.smul_apply, smul_eq_mul]
theorem sigmaReal_mem_betaReal_iff (j : Fin 3) (p : RealProjectiveSpace 2) :
    sigmaReal p ∈ betaReal (j + 1) ↔ p ∈ betaReal j := by
  induction p using RealProjectiveSpace.inductionOn with | h v => ?_
  rw [sigmaReal_mk, mk_mem_betaReal_iff, mk_mem_betaReal_iff]
  exact ⟨fun h k ↦ by simpa [shiftSphere] using h (k + 1),
    fun h k ↦ by simpa [shiftSphere] using h (k - 1)⟩
theorem sigmaReal_image_betaReal (j : Fin 3) : sigmaReal '' betaReal j = betaReal (j + 1) := by
  ext p; rw [sigmaReal.image_eq_preimage_symm]
  change sigmaReal.symm p ∈ betaReal j ↔ p ∈ betaReal (j + 1)
  rw [← sigmaReal_mem_betaReal_iff j (sigmaReal.symm p), sigmaReal.apply_symm_apply]
/-- Restriction of a homeomorphism `e` to a subset `S` and its image `T = e '' S`. -/
def setImageHomeo {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    (e : α ≃ₜ β) {S : Set α} {T : Set β} (hST : e '' S = T) : S ≃ₜ T where
  toFun x := ⟨e x.1, hST ▸ mem_image_of_mem e x.2⟩
  invFun y := ⟨e.symm y.1, by
    obtain ⟨z, hz, heq⟩ := show y.1 ∈ e '' S from hST.symm ▸ y.2
    exact (e.symm_apply_eq.2 heq.symm) ▸ hz⟩
  left_inv _ := Subtype.ext (e.symm_apply_apply _)
  right_inv _ := Subtype.ext (e.apply_symm_apply _)
  continuous_toFun := Continuous.subtype_mk (e.continuous.comp continuous_subtype_val) _
  continuous_invFun := Continuous.subtype_mk (e.symm.continuous.comp continuous_subtype_val) _
/-- Square homeomorphism `[-1, 1]² ≃ₜ betaReal j` via `[1 : x₂ : x₃]` and its cyclic shifts. -/
def betaRealSquareHomeomorph (j : Fin 3) :
    (Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1) ≃ₜ betaReal j := by
  let h0 : (Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1) ≃ₜ betaReal 0 := by
    let f : Set.Icc (-1 : ℝ) 1 × Set.Icc (-1 : ℝ) 1 → betaReal 0 := fun p ↦
      ⟨rp2OfVec (squareChartVec 0 p.1.1 p.2.1) (squareChartVec_ne_zero 0 p.1.1 p.2.1),
        (rp2OfVec_mem_betaReal_iff 0 _).2 fun k ↦ by
          have ha : |p.1.1| ≤ 1 := abs_le.2 p.1.2; have hb : |p.2.1| ≤ 1 := abs_le.2 p.2.2
          fin_cases k <;> simp [squareChartVec, ha, hb]⟩
    have hf_cont : Continuous f := Continuous.subtype_mk
      ((homeomorphProjectivization 2).symm.continuous.comp
        (Projectivization.continuous_mk (continuous_pi fun k ↦ by
          fin_cases k <;> dsimp [squareChartVec] <;> fun_prop) _)) _
    have hf_bij : Function.Bijective f := by
      refine ⟨fun p q hpq ↦ ?_, fun q ↦ ?_⟩
      · obtain ⟨c, -, hc⟩ := (rp2OfVec_eq_iff _ _).1 (congrArg Subtype.val hpq)
        have hc1 : c = 1 := by simpa [squareChartVec] using congrFun hc (0 : Fin 3)
        subst hc1; simp only [one_smul] at hc
        exact Prod.ext (Subtype.ext (congrFun hc (1 : Fin 3)).symm)
          (Subtype.ext (congrFun hc (2 : Fin 3)).symm)
      · obtain ⟨v, hvq, hv⟩ := q.2
        have hv0 : v.1 0 ≠ 0 := abs_coord_ne_zero_of_forall_le v hv
        have hrat (k : Fin 3) : v.1 k / v.1 0 ∈ Set.Icc (-1 : ℝ) 1 :=
          abs_le.1 (by rw [abs_div, div_le_one (abs_pos.2 hv0)]; exact hv k)
        refine ⟨(⟨v.1 1 / v.1 0, hrat 1⟩, ⟨v.1 2 / v.1 0, hrat 2⟩), Subtype.ext ?_⟩
        apply (homeomorphProjectivization 2).injective
        simp only [f, ← hvq, homeomorphProjectivization_mk, homeomorphProjectivization_rp2OfVec,
          Projectivization.mk_eq_mk_iff']
        refine ⟨(v.1 0)⁻¹, funext fun k ↦ ?_⟩
        fin_cases k <;> simp [squareChartVec, inv_mul_cancel₀ hv0, inv_mul_eq_div]
    exact hf_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf_bij)
  match j with
  | 0 => exact h0
  | 1 => exact h0.trans (setImageHomeo sigmaReal (sigmaReal_image_betaReal 0))
  | 2 => exact h0.trans ((setImageHomeo sigmaReal (sigmaReal_image_betaReal 0)).trans
      (setImageHomeo sigmaReal (sigmaReal_image_betaReal 1)))
/-- Pairwise intersection `β₁₂ = β₁ ∩ β₂` inside `RP²`. -/
def betaReal12 : Set (RealProjectiveSpace 2) := betaReal 0 ∩ betaReal 1
/-- Pairwise intersection `β₁₃ = β₁ ∩ β₃` inside `RP²`. -/
def betaReal13 : Set (RealProjectiveSpace 2) := betaReal 0 ∩ betaReal 2
/-- Pairwise intersection `β₂₃ = β₂ ∩ β₃` inside `RP²`. -/
def betaReal23 : Set (RealProjectiveSpace 2) := betaReal 1 ∩ betaReal 2
/-- Triple intersection `β₁₂₃ = β₁ ∩ β₂ ∩ β₃ = { [±1 : ±1 : ±1] }`. -/
def betaReal123 : Set (RealProjectiveSpace 2) := betaReal 0 ∩ betaReal 1 ∩ betaReal 2
/-- Sign `±1` encoded by `Bool`. -/
def boolSign (b : Bool) : ℝ := if b then 1 else -1
lemma abs_boolSign (b : Bool) : |boolSign b| = 1 := by cases b <;> norm_num [boolSign]
lemma cornerVec_ne_zero (s₁ s₂ : ℝ) : (![1, s₁, s₂] : Fin 3 → ℝ) ≠ 0 := fun h ↦ by
  simpa using congrFun h (0 : Fin 3)
/-- Homeomorphism `(Bool × [-1, 1]) ≃ₜ betaReal12` via `(b, t) ↦ [1 : ±1 : t]`. -/
def betaReal12Homeomorph : (Bool × Set.Icc (-1 : ℝ) 1) ≃ₜ betaReal12 := by
  let f : Bool × Set.Icc (-1 : ℝ) 1 → betaReal12 := fun p ↦
    ⟨rp2OfVec ![1, boolSign p.1, p.2.1] (cornerVec_ne_zero (boolSign p.1) p.2.1), by
      have ht : |p.2.1| ≤ 1 := abs_le.2 p.2.2
      simp only [betaReal12, mem_inter_iff, rp2OfVec_mem_betaReal_iff]
      refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩ <;> fin_cases k <;> simp [abs_boolSign, ht]⟩
  have hf_cont : Continuous f :=
    Continuous.subtype_mk ((homeomorphProjectivization 2).symm.continuous.comp
      (Projectivization.continuous_mk (continuous_pi fun k ↦ by
        fin_cases k <;> dsimp <;> fun_prop) _)) _
  have hf_bij : Function.Bijective f := by
    refine ⟨fun p q hpq ↦ ?_, fun q ↦ ?_⟩
    · obtain ⟨c, -, hc⟩ := (rp2OfVec_eq_iff _ _).1 (congrArg Subtype.val hpq)
      have hc1 : c = 1 := by simpa using congrFun hc (0 : Fin 3)
      subst hc1; simp only [one_smul] at hc
      have hs : boolSign q.1 = boolSign p.1 := congrFun hc (1 : Fin 3)
      have hb : p.1 = q.1 := by
        rcases p with ⟨_ | _, _⟩ <;> rcases q with ⟨_ | _, _⟩ <;>
          first | rfl | norm_num [boolSign] at hs
      exact Prod.ext hb (Subtype.ext (congrFun hc (2 : Fin 3)).symm)
    · obtain ⟨v, hvq, hv0⟩ := q.2.1
      have hv1 := (mk_mem_betaReal_iff 1 v).1 (hvq.symm ▸ q.2.2)
      have hv0_nz : v.1 0 ≠ 0 := abs_coord_ne_zero_of_forall_le v hv0
      have heq : |v.1 1 / v.1 0| = 1 := by
        rw [abs_div, div_eq_one_iff_eq (abs_ne_zero.2 hv0_nz)]; exact le_antisymm (hv0 1) (hv1 0)
      obtain ⟨s, hs⟩ : ∃ s : Bool, boolSign s = v.1 1 / v.1 0 := by
        rcases abs_eq (zero_le_one (α := ℝ)) |>.1 heq with h | h
        · exact ⟨true, h.symm⟩
        · exact ⟨false, h.symm⟩
      refine ⟨(s, ⟨v.1 2 / v.1 0, abs_le.1 (by
        rw [abs_div, div_le_one (abs_pos.2 hv0_nz)]; exact hv0 2)⟩), Subtype.ext ?_⟩
      apply (homeomorphProjectivization 2).injective
      simp only [f, ← hvq, homeomorphProjectivization_mk, homeomorphProjectivization_rp2OfVec,
        Projectivization.mk_eq_mk_iff']
      refine ⟨(v.1 0)⁻¹, funext fun k ↦ ?_⟩
      fin_cases k <;> simp [hs, inv_mul_cancel₀ hv0_nz, inv_mul_eq_div]
  exact hf_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf_bij)
/-- Homeomorphism `(Bool × [-1, 1]) ≃ₜ betaReal23` via `(b, t) ↦ [t : 1 : ±1]`. -/
def betaReal23Homeomorph : (Bool × Set.Icc (-1 : ℝ) 1) ≃ₜ betaReal23 :=
  betaReal12Homeomorph.trans (setImageHomeo sigmaReal (by
    rw [betaReal12, betaReal23, Set.image_inter sigmaReal.injective,
      sigmaReal_image_betaReal 0, sigmaReal_image_betaReal 1]; rfl))
/-- Homeomorphism `(Bool × [-1, 1]) ≃ₜ betaReal13` via `(b, t) ↦ [±1 : t : 1]`. -/
def betaReal13Homeomorph : (Bool × Set.Icc (-1 : ℝ) 1) ≃ₜ betaReal13 :=
  betaReal23Homeomorph.trans (setImageHomeo sigmaReal (by
    rw [betaReal23, betaReal13, Set.image_inter sigmaReal.injective,
      sigmaReal_image_betaReal 1, sigmaReal_image_betaReal 2, Set.inter_comm]; rfl))
/-- The triple intersection `β₁₂₃` equals the four projective points `[1 : ±1 : ±1]`. -/
theorem betaReal123_eq :
    betaReal123 =
      {rp2OfVec ![1, 1, 1] (cornerVec_ne_zero 1 1),
       rp2OfVec ![1, 1, -1] (cornerVec_ne_zero 1 (-1)),
       rp2OfVec ![1, -1, 1] (cornerVec_ne_zero (-1) 1),
       rp2OfVec ![1, -1, -1] (cornerVec_ne_zero (-1) (-1))} := by
  ext p; simp only [betaReal123, mem_inter_iff, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨⟨⟨v, rfl, hv0⟩, hp1⟩, hp2⟩
    have hv1 := (mk_mem_betaReal_iff 1 v).1 hp1; have hv2 := (mk_mem_betaReal_iff 2 v).1 hp2
    have hv0_nz : v.1 0 ≠ 0 := abs_coord_ne_zero_of_forall_le v hv0
    have h1 : v.1 1 / v.1 0 = 1 ∨ v.1 1 / v.1 0 = -1 := abs_eq (zero_le_one (α := ℝ)) |>.1 <| by
      rw [abs_div, div_eq_one_iff_eq (abs_ne_zero.2 hv0_nz)]; exact le_antisymm (hv0 1) (hv1 0)
    have h2 : v.1 2 / v.1 0 = 1 ∨ v.1 2 / v.1 0 = -1 := abs_eq (zero_le_one (α := ℝ)) |>.1 <| by
      rw [abs_div, div_eq_one_iff_eq (abs_ne_zero.2 hv0_nz)]; exact le_antisymm (hv0 2) (hv2 0)
    have hrep (a b : ℝ) (ha : v.1 1 / v.1 0 = a) (hb : v.1 2 / v.1 0 = b) :
        mk 2 v = rp2OfVec ![1, a, b] (cornerVec_ne_zero a b) := by
      apply (homeomorphProjectivization 2).injective
      rw [homeomorphProjectivization_mk, homeomorphProjectivization_rp2OfVec,
        Projectivization.mk_eq_mk_iff']
      refine ⟨v.1 0, funext fun k ↦ ?_⟩; fin_cases k <;> simp [← ha, ← hb, mul_div_cancel₀ _ hv0_nz]
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
      simp [hrep 1 1, hrep 1 (-1), hrep (-1) 1, hrep (-1) (-1), h1, h2]
  · rintro (rfl | rfl | rfl | rfl) <;> simp only [rp2OfVec_mem_betaReal_iff] <;>
      refine ⟨⟨fun k ↦ ?_, fun k ↦ ?_⟩, fun k ↦ ?_⟩ <;> fin_cases k <;> norm_num
/-- The triple intersection `β₁₂₃` has cardinality `4`. -/
theorem betaReal123_ncard : betaReal123.ncard = 4 := by
  let pt (a b : ℝ) := rp2OfVec ![1, a, b] (cornerVec_ne_zero a b)
  have hne {a₁ b₁ a₂ b₂ : ℝ} (h : a₁ ≠ a₂ ∨ b₁ ≠ b₂) : pt a₁ b₁ ≠ pt a₂ b₂ := fun heq ↦ by
    obtain ⟨c, -, hc⟩ := (rp2OfVec_eq_iff _ _).1 heq
    have hc0 : c = 1 := by simpa using congrFun hc (0 : Fin 3)
    subst hc0; simp only [one_smul] at hc
    rcases h with ha | hb <;> [exact ha (congrFun hc (1 : Fin 3)).symm;
      exact hb (congrFun hc (2 : Fin 3)).symm]
  rw [betaReal123_eq, Set.ncard_insert_of_notMem (by
    simp only [mem_insert_iff, mem_singleton_iff]
    rintro (h | h | h) <;> [exact hne (Or.inr (by norm_num)) h;
      exact hne (Or.inl (by norm_num)) h; exact hne (Or.inl (by norm_num)) h]),
    Set.ncard_insert_of_notMem (by
      simp only [mem_insert_iff, mem_singleton_iff]
      rintro (h | h) <;> exact hne (Or.inl (by norm_num)) h),
    Set.ncard_insert_of_notMem
      (by simp only [mem_singleton_iff]; exact hne (Or.inr (by norm_num))),
    Set.ncard_singleton]
end SmoothTrisection

/-! ### 2. Combinatorial `RP²₆` and its `3`-Fold Symmetry -/
section RP2SixCombinatorics
/-- The order-3 symmetry `S = (123)(456)` on `Fin 6` (0-indexed: `0↦1↦2↦0`, `3↦4↦5↦3`). -/
def rp2PermS : Equiv.Perm (Fin 6) where
  toFun := ![1, 2, 0, 4, 5, 3]; invFun := ![2, 0, 1, 5, 3, 4]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl
@[simp] theorem rp2PermS_apply (i : Fin 6) :
    rp2PermS i = (![1, 2, 0, 4, 5, 3] : Fin 6 → Fin 6) i := rfl
@[simp] theorem rp2PermS_symm_apply (i : Fin 6) :
    rp2PermS.symm i = (![2, 0, 1, 5, 3, 4] : Fin 6 → Fin 6) i := rfl
theorem rp2PermS_pow_three : rp2PermS ^ 3 = 1 := by ext i; fin_cases i <;> rfl
/-- The `10` triangles of the minimal `6`-vertex triangulation `RP²₆` (0-indexed `0..5`). -/
def rp2SixFacets : Finset (Finset (Fin 6)) :=
  { {0, 1, 2}, {0, 1, 5}, {1, 2, 3}, {2, 0, 4},
    {0, 3, 5}, {1, 4, 3}, {2, 5, 4}, {0, 3, 4}, {1, 4, 5}, {2, 5, 3} }
/-- Definitional equation for `RealCase.rp2SixFacets`. -/
theorem rp2SixFacets_def : rp2SixFacets =
    { {0, 1, 2}, {0, 1, 5}, {1, 2, 3}, {2, 0, 4},
      {0, 3, 5}, {1, 4, 3}, {2, 5, 4}, {0, 3, 4}, {1, 4, 5}, {2, 5, 3} } := rfl
/-- Minimal `6`-vertex triangulation `RP²₆` of the real projective plane. -/
def rp2Six : AbstractSimplicialComplex (Fin 6) where
  faces := (CP2Nine.ofFacetsFinset rp2SixFacets).faces
  isRelLowerSet_faces := (CP2Nine.ofFacetsFinset rp2SixFacets).isRelLowerSet_faces
  singleton_mem v := by
    change ({v} : Finset (Fin 6)).Nonempty ∧ ∃ τ ∈ rp2SixFacets, ({v} : Finset (Fin 6)) ⊆ τ
    fin_cases v <;> decide
theorem rp2Six_def :
    rp2Six.toPreAbstractSimplicialComplex = CP2Nine.ofFacetsFinset rp2SixFacets := rfl
@[simp, grind =] theorem mem_rp2Six_iff {σ : Finset (Fin 6)} :
    σ ∈ rp2Six ↔ σ.Nonempty ∧ ∃ τ ∈ rp2SixFacets, σ ⊆ τ := Iff.rfl
instance instDecidableMemRp2Six (σ : Finset (Fin 6)) : Decidable (σ ∈ rp2Six) :=
  decidable_of_iff (σ.Nonempty ∧ ∃ τ ∈ rp2SixFacets, σ ⊆ τ) mem_rp2Six_iff.symm
theorem rp2SixFacets_card : rp2SixFacets.card = 10 := by decide
theorem card_of_mem_rp2SixFacets {σ : Finset (Fin 6)} (hσ : σ ∈ rp2SixFacets) : σ.card = 3 := by
  decide +revert
theorem rp2Six_vertices_card :
    (Finset.univ.filter fun σ : Finset (Fin 6) ↦ σ ∈ rp2Six ∧ σ.card = 1).card = 6 := by decide
theorem rp2Six_edges_card :
    (Finset.univ.filter fun σ : Finset (Fin 6) ↦ σ ∈ rp2Six ∧ σ.card = 2).card = 15 := by decide
theorem rp2Six_triangles_card :
    (Finset.univ.filter fun σ : Finset (Fin 6) ↦ σ ∈ rp2Six ∧ σ.card = 3).card = 10 := by decide
theorem rp2Six_pure_two {σ : Finset (Fin 6)} (hσ : σ ∈ rp2Six) :
    ∃ τ ∈ rp2Six, τ.card = 3 ∧ σ ⊆ τ := by
  obtain ⟨_, τ, hτ, hστ⟩ := mem_rp2Six_iff.1 hσ
  exact ⟨τ, mem_rp2Six_iff.2 ⟨Finset.card_pos.1 (by rw [card_of_mem_rp2SixFacets hτ]; omega),
    τ, hτ, Finset.Subset.rfl⟩, card_of_mem_rp2SixFacets hτ, hστ⟩
theorem rp2Six_edge_degree_two {e : Finset (Fin 6)} (he : e ∈ rp2Six) (hcard : e.card = 2) :
    (rp2SixFacets.filter fun τ ↦ e ⊆ τ).card = 2 := by decide +revert
theorem rp2SixFacets_image_S :
    rp2SixFacets.image (Finset.image rp2PermS) = rp2SixFacets := by decide
theorem rp2Six_invariant_S :
    rp2Six.toPreAbstractSimplicialComplex.map rp2PermS =
      rp2Six.toPreAbstractSimplicialComplex := by
  rw [rp2Six_def, CP2Nine.map_ofFacetsFinset, rp2SixFacets_image_S]
/-- Simplicial map on `RP²₆` induced by `rp2PermS`. -/
def rp2SimplicialS :
    PreAbstractSimplicialComplex.SimplicialMap
      rp2Six.toPreAbstractSimplicialComplex rp2Six.toPreAbstractSimplicialComplex :=
  PreAbstractSimplicialComplex.SimplicialMap.ofMapLE rp2PermS rp2Six_invariant_S.le
/-- Inverse simplicial map on `RP²₆` induced by `rp2PermS.symm`. -/
def rp2SimplicialSInv :
    PreAbstractSimplicialComplex.SimplicialMap
      rp2Six.toPreAbstractSimplicialComplex rp2Six.toPreAbstractSimplicialComplex :=
  PreAbstractSimplicialComplex.SimplicialMap.ofMapLE rp2PermS.symm
    (CP2Nine.map_symm_eq_of_map_eq rp2Six_invariant_S).le
theorem rp2SimplicialS_comp_inv :
    rp2SimplicialS.comp rp2SimplicialSInv =
      PreAbstractSimplicialComplex.SimplicialMap.id rp2Six.toPreAbstractSimplicialComplex := by
  apply DFunLike.coe_injective; funext i
  simp only [PreAbstractSimplicialComplex.SimplicialMap.comp_apply,
    PreAbstractSimplicialComplex.SimplicialMap.id_apply,
    PreAbstractSimplicialComplex.SimplicialMap.coe_ofMapLE, rp2SimplicialS, rp2SimplicialSInv]
  fin_cases i <;> rfl
theorem rp2SimplicialSInv_comp :
    rp2SimplicialSInv.comp rp2SimplicialS =
      PreAbstractSimplicialComplex.SimplicialMap.id rp2Six.toPreAbstractSimplicialComplex := by
  apply DFunLike.coe_injective; funext i
  simp only [PreAbstractSimplicialComplex.SimplicialMap.comp_apply,
    PreAbstractSimplicialComplex.SimplicialMap.id_apply,
    PreAbstractSimplicialComplex.SimplicialMap.coe_ofMapLE, rp2SimplicialS, rp2SimplicialSInv]
  fin_cases i <;> rfl
/-- Homeomorphism `|RP²₆| ≃ₜ |RP²₆|` induced by the 3-fold symmetry `S = (123)(456)`. -/
def rp2RealS :
    AbstractSimplicialComplex.Realization rp2Six ≃ₜ
      AbstractSimplicialComplex.Realization rp2Six :=
  rp2SimplicialS.realizationHomeomorph rp2SimplicialSInv
    rp2SimplicialSInv_comp rp2SimplicialS_comp_inv
@[simp] theorem rp2RealS_val (x : AbstractSimplicialComplex.Realization rp2Six) :
    (rp2RealS x : Fin 6 →₀ ℝ) = Finsupp.mapDomain rp2PermS x.1 := by simp [rp2RealS, rp2SimplicialS]
@[simp] theorem rp2RealS_vertex (i : Fin 6) :
    rp2RealS (AbstractSimplicialComplex.vertex rp2Six i) =
      AbstractSimplicialComplex.vertex rp2Six (rp2PermS i) := by simp [rp2RealS, rp2SimplicialS]
theorem rp2RealS_pow_three (x : AbstractSimplicialComplex.Realization rp2Six) :
    rp2RealS (rp2RealS (rp2RealS x)) = x := by
  apply Subtype.ext
  rw [rp2RealS_val, rp2RealS_val, rp2RealS_val,
    ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp,
    show ((⇑rp2PermS ∘ ⇑rp2PermS) ∘ ⇑rp2PermS : Fin 6 → Fin 6) = _root_.id from by
      funext i; fin_cases i <;> rfl, Finsupp.mapDomain_id]
end RP2SixCombinatorics

/-! ### 3. Symmetry-Breaking Subdivision `rp2SixSubdiv` and Three Cones `rp2B` -/
section RP2Subdivision
/-- The `10` vertices of the symmetry-breaking subdivision of `RP²₆`: the `6` original vertices,
edge midpoints `[12]`, `[23]`, `[13]`, and central barycenter `[123]`. -/
inductive RP2SubdivVertex : Type
  | orig (i : Fin 6) | mid12 | mid23 | mid13 | center123
  deriving DecidableEq, Fintype
theorem card_rp2SubdivVertex : Fintype.card RP2SubdivVertex = 10 := by decide
theorem orig_injective : Function.Injective RP2SubdivVertex.orig := fun _ _ h ↦ by injection h
/-- Forward map of the order-3 rotational symmetry `S` on `RP2SubdivVertex`. -/
def rp2SubdivPermSFun : RP2SubdivVertex → RP2SubdivVertex
  | .orig i => .orig (![1, 2, 0, 4, 5, 3] i) | .mid12 => .mid23 | .mid23 => .mid13
  | .mid13 => .mid12 | .center123 => .center123
/-- Inverse map of the order-3 rotational symmetry `S` on `RP2SubdivVertex`. -/
def rp2SubdivPermSInvFun : RP2SubdivVertex → RP2SubdivVertex
  | .orig i => .orig (![2, 0, 1, 5, 3, 4] i) | .mid12 => .mid13 | .mid13 => .mid23
  | .mid23 => .mid12 | .center123 => .center123
/-- Order-3 rotational symmetry `S` on `RP2SubdivVertex`. -/
def rp2SubdivPermS : Equiv.Perm RP2SubdivVertex where
  toFun := rp2SubdivPermSFun; invFun := rp2SubdivPermSInvFun
  left_inv v := by cases v with | orig i => fin_cases i <;> rfl | _ => rfl
  right_inv v := by cases v with | orig i => fin_cases i <;> rfl | _ => rfl
@[simp] theorem coe_rp2SubdivPermS : (rp2SubdivPermS : _ → _) = rp2SubdivPermSFun := rfl
@[simp] theorem rp2SubdivPermS_orig (i : Fin 6) :
    rp2SubdivPermS (.orig i) = .orig (rp2PermS i) := rfl
@[simp] theorem rp2SubdivPermS_mid12 : rp2SubdivPermS .mid12 = .mid23 := rfl
@[simp] theorem rp2SubdivPermS_mid23 : rp2SubdivPermS .mid23 = .mid13 := rfl
@[simp] theorem rp2SubdivPermS_mid13 : rp2SubdivPermS .mid13 = .mid12 := rfl
@[simp] theorem rp2SubdivPermS_center123 : rp2SubdivPermS .center123 = .center123 := rfl
@[simp] theorem rp2SubdivPermS_symm_orig (i : Fin 6) :
    rp2SubdivPermS.symm (.orig i) = .orig (rp2PermS.symm i) := rfl
@[simp] theorem rp2SubdivPermS_symm_mid12 : rp2SubdivPermS.symm .mid12 = .mid13 := rfl
@[simp] theorem rp2SubdivPermS_symm_mid13 : rp2SubdivPermS.symm .mid13 = .mid23 := rfl
@[simp] theorem rp2SubdivPermS_symm_mid23 : rp2SubdivPermS.symm .mid23 = .mid12 := rfl
@[simp] theorem rp2SubdivPermS_symm_center123 : rp2SubdivPermS.symm .center123 = .center123 := rfl
/-- Core vertices `{1, 2, 3}` indexed by `Fin 3` (`0 ↦ 0`, `1 ↦ 1`, `2 ↦ 2`). -/
def rp2CoreVert : Fin 3 → Fin 6 := ![0, 1, 2]
/-- Symmetry-breaking subdivision rule on simplices of `RP²₆` (Section 2, lines 297–309). -/
def rp2SubdivSimplex (σ : Finset (Fin 6)) : Finset (Finset RP2SubdivVertex) :=
  let rest := (σ \ ({0, 1, 2} : Finset (Fin 6))).image RP2SubdivVertex.orig
  match (decide (0 ∈ σ), decide (1 ∈ σ), decide (2 ∈ σ)) with
  | (true, false, false) => {insert (.orig 0) rest}
  | (false, true, false) => {insert (.orig 1) rest}
  | (false, false, true) => {insert (.orig 2) rest}
  | (true, true, false) =>
    {insert (.orig 0) (insert .mid12 rest), insert (.orig 1) (insert .mid12 rest)}
  | (false, true, true) =>
    {insert (.orig 1) (insert .mid23 rest), insert (.orig 2) (insert .mid23 rest)}
  | (true, false, true) =>
    {insert (.orig 0) (insert .mid13 rest), insert (.orig 2) (insert .mid13 rest)}
  | (true, true, true) =>
    { insert (.orig 0) (insert .mid12 (insert .center123 rest)),
      insert (.orig 0) (insert .mid13 (insert .center123 rest)),
      insert (.orig 1) (insert .mid12 (insert .center123 rest)),
      insert (.orig 1) (insert .mid23 (insert .center123 rest)),
      insert (.orig 2) (insert .mid23 (insert .center123 rest)),
      insert (.orig 2) (insert .mid13 (insert .center123 rest)) }
  | (false, false, false) => {rest}
/-- The `18` triangles of the symmetry-breaking subdivision of `RP²₆`. -/
def rp2SixSubdivFacets : Finset (Finset RP2SubdivVertex) :=
  { {.orig 0, .mid12, .center123}, {.orig 0, .mid13, .center123},
    {.orig 1, .mid12, .center123}, {.orig 1, .mid23, .center123},
    {.orig 2, .mid23, .center123}, {.orig 2, .mid13, .center123},
    {.orig 0, .mid12, .orig 5}, {.orig 1, .mid12, .orig 5}, {.orig 1, .mid23, .orig 3},
    {.orig 2, .mid23, .orig 3}, {.orig 0, .mid13, .orig 4}, {.orig 2, .mid13, .orig 4},
    {.orig 0, .orig 3, .orig 5}, {.orig 1, .orig 4, .orig 3}, {.orig 2, .orig 5, .orig 4},
    {.orig 0, .orig 3, .orig 4}, {.orig 1, .orig 4, .orig 5}, {.orig 2, .orig 5, .orig 3} }
/-- Definitional equation for `RealCase.rp2SixSubdivFacets`. -/
theorem rp2SixSubdivFacets_def : rp2SixSubdivFacets =
    { {.orig 0, .mid12, .center123}, {.orig 0, .mid13, .center123},
      {.orig 1, .mid12, .center123}, {.orig 1, .mid23, .center123},
      {.orig 2, .mid23, .center123}, {.orig 2, .mid13, .center123},
      {.orig 0, .mid12, .orig 5}, {.orig 1, .mid12, .orig 5}, {.orig 1, .mid23, .orig 3},
      {.orig 2, .mid23, .orig 3}, {.orig 0, .mid13, .orig 4}, {.orig 2, .mid13, .orig 4},
      {.orig 0, .orig 3, .orig 5}, {.orig 1, .orig 4, .orig 3}, {.orig 2, .orig 5, .orig 4},
      {.orig 0, .orig 3, .orig 4}, {.orig 1, .orig 4, .orig 5}, {.orig 2, .orig 5, .orig 3} } := rfl
theorem rp2SixSubdivFacets_eq_biUnion :
    rp2SixSubdivFacets = rp2SixFacets.biUnion rp2SubdivSimplex := by
  refine Finset.Subset.antisymm (fun τ hτ ↦ ?_) (Finset.biUnion_subset.2 fun σ hσ ↦ ?_)
  · simp only [Finset.mem_biUnion, rp2SixFacets, Finset.mem_insert, Finset.mem_singleton]
    fin_cases hτ <;> first
      | exact ⟨{0, 1, 2}, by simp, by decide⟩ | exact ⟨{0, 1, 5}, by simp, by decide⟩
      | exact ⟨{1, 2, 3}, by simp, by decide⟩ | exact ⟨{2, 0, 4}, by simp, by decide⟩
      | exact ⟨{0, 3, 5}, by simp, by decide⟩ | exact ⟨{1, 4, 3}, by simp, by decide⟩
      | exact ⟨{2, 5, 4}, by simp, by decide⟩ | exact ⟨{0, 3, 4}, by simp, by decide⟩
      | exact ⟨{1, 4, 5}, by simp, by decide⟩ | exact ⟨{2, 5, 3}, by simp, by decide⟩
  · fin_cases hσ <;> decide
/-- The `10`-vertex, `18`-triangle symmetry-breaking subdivision of `RP²₆`. -/
def rp2SixSubdiv : AbstractSimplicialComplex RP2SubdivVertex where
  faces := (CP2Nine.ofFacetsFinset rp2SixSubdivFacets).faces
  isRelLowerSet_faces := (CP2Nine.ofFacetsFinset rp2SixSubdivFacets).isRelLowerSet_faces
  singleton_mem v := by
    change ({v} : Finset RP2SubdivVertex).Nonempty ∧
      ∃ τ ∈ rp2SixSubdivFacets, ({v} : Finset RP2SubdivVertex) ⊆ τ
    cases v with | orig i => fin_cases i <;> decide | _ => decide
theorem rp2SixSubdiv_def :
    rp2SixSubdiv.toPreAbstractSimplicialComplex = CP2Nine.ofFacetsFinset rp2SixSubdivFacets := rfl
@[simp, grind =] theorem mem_rp2SixSubdiv_iff {σ : Finset RP2SubdivVertex} :
    σ ∈ rp2SixSubdiv ↔ σ.Nonempty ∧ ∃ τ ∈ rp2SixSubdivFacets, σ ⊆ τ := Iff.rfl
theorem rp2SixSubdivFacets_card : rp2SixSubdivFacets.card = 18 := by decide
theorem card_of_mem_rp2SixSubdivFacets {σ : Finset RP2SubdivVertex}
    (hσ : σ ∈ rp2SixSubdivFacets) : σ.card = 3 := by fin_cases hσ <;> decide
theorem exists_unique_core_of_mem_rp2SixSubdivFacets {σ : Finset RP2SubdivVertex}
    (hσ : σ ∈ rp2SixSubdivFacets) :
    ∃! j : Fin 3, RP2SubdivVertex.orig (rp2CoreVert j) ∈ σ := by
  fin_cases hσ <;>
    first
    | exact ⟨0, by decide, fun k hk ↦ by fin_cases k <;> simp [rp2CoreVert] at hk ⊢⟩
    | exact ⟨1, by decide, fun k hk ↦ by fin_cases k <;> simp [rp2CoreVert] at hk ⊢⟩
    | exact ⟨2, by decide, fun k hk ↦ by fin_cases k <;> simp [rp2CoreVert] at hk ⊢⟩
/-- The `6` triangles of `rp2SixSubdiv` containing core vertex `j` (`0 ↦ 1`, `1 ↦ 2`, `2 ↦ 3`). -/
def rp2BFacets (j : Fin 3) : Finset (Finset RP2SubdivVertex) :=
  rp2SixSubdivFacets.filter fun σ ↦ .orig (rp2CoreVert j) ∈ σ
private lemma rp2BFacets_eq_of_mem (j : Fin 3) (S : Finset (Finset RP2SubdivVertex))
    (h1 : ∀ τ ∈ rp2SixSubdivFacets, .orig (rp2CoreVert j) ∈ τ → τ ∈ S)
    (h2 : ∀ τ ∈ S, τ ∈ rp2SixSubdivFacets ∧ .orig (rp2CoreVert j) ∈ τ) : rp2BFacets j = S :=
  Finset.ext fun τ ↦ ⟨fun h ↦ let ⟨a, b⟩ := Finset.mem_filter.1 h; h1 τ a b,
    fun h ↦ Finset.mem_filter.2 (h2 τ h)⟩
theorem rp2BFacets0_eq : rp2BFacets 0 =
    { {.orig 0, .mid12, .center123}, {.orig 0, .mid13, .center123}, {.orig 0, .mid12, .orig 5},
      {.orig 0, .mid13, .orig 4}, {.orig 0, .orig 3, .orig 5}, {.orig 0, .orig 3, .orig 4} } :=
  rp2BFacets_eq_of_mem 0 _
    (by simp only [rp2SixSubdivFacets, rp2CoreVert, Finset.mem_insert, Finset.mem_singleton]
        rintro τ (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl) h <;> simp at h ⊢)
    (by intro τ hτ; fin_cases hτ <;> decide)
theorem rp2BFacets1_eq : rp2BFacets 1 =
    { {.orig 1, .mid12, .center123}, {.orig 1, .mid23, .center123}, {.orig 1, .mid12, .orig 5},
      {.orig 1, .mid23, .orig 3}, {.orig 1, .orig 4, .orig 3}, {.orig 1, .orig 4, .orig 5} } :=
  rp2BFacets_eq_of_mem 1 _
    (by simp only [rp2SixSubdivFacets, rp2CoreVert, Finset.mem_insert, Finset.mem_singleton]
        rintro τ (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl) h <;> simp at h ⊢)
    (by intro τ hτ; fin_cases hτ <;> decide)
theorem rp2BFacets2_eq : rp2BFacets 2 =
    { {.orig 2, .mid23, .center123}, {.orig 2, .mid13, .center123}, {.orig 2, .mid23, .orig 3},
      {.orig 2, .mid13, .orig 4}, {.orig 2, .orig 5, .orig 4}, {.orig 2, .orig 5, .orig 3} } :=
  rp2BFacets_eq_of_mem 2 _
    (by simp only [rp2SixSubdivFacets, rp2CoreVert, Finset.mem_insert, Finset.mem_singleton]
        rintro τ (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl) h <;> simp at h ⊢)
    (by intro τ hτ; fin_cases hτ <;> decide)
theorem rp2BFacets_card (j : Fin 3) : (rp2BFacets j).card = 6 := by
  fin_cases j
  · change (rp2BFacets 0).card = 6; rw [rp2BFacets0_eq]; decide
  · change (rp2BFacets 1).card = 6; rw [rp2BFacets1_eq]; decide
  · change (rp2BFacets 2).card = 6; rw [rp2BFacets2_eq]; decide
/-- The `j`-th `6`-triangle cone `B_j` (`0 ↦ B₁`, `1 ↦ B₂`, `2 ↦ B₃`). -/
def rp2B (j : Fin 3) : PreAbstractSimplicialComplex RP2SubdivVertex :=
  CP2Nine.ofFacetsFinset (rp2BFacets j)
theorem rp2B_le (j : Fin 3) : rp2B j ≤ rp2SixSubdiv.toPreAbstractSimplicialComplex :=
  fun _ ⟨hσ, τ, hτ, hστ⟩ ↦ ⟨hσ, τ, (Finset.mem_filter.1 hτ).1, hστ⟩
theorem isCone_rp2B (j : Fin 3) :
    PreAbstractSimplicialComplex.IsCone (rp2B j) (.orig (rp2CoreVert j)) where
  apex_mem := by
    obtain ⟨τ, hτ⟩ := Finset.card_pos.1 (by rw [rp2BFacets_card j]; omega)
    exact ⟨Finset.singleton_nonempty _, τ, hτ,
      Finset.singleton_subset_iff.2 (Finset.mem_filter.1 hτ).2⟩
  insert_mem _ := fun ⟨_, τ, hτ, hστ⟩ ↦ ⟨Finset.insert_nonempty _ _, τ, hτ,
    Finset.insert_subset_iff.2 ⟨(Finset.mem_filter.1 hτ).2, hστ⟩⟩
/-- Realized trisection piece `|B_j| ⊆ |rp2SixSubdiv|`. -/
def rp2BSet (j : Fin 3) : Set (AbstractSimplicialComplex.Realization rp2SixSubdiv) :=
  {x | x.1.support ∈ rp2B j}
theorem isClosed_rp2BSet (j : Fin 3) : IsClosed (rp2BSet j) :=
  AbstractSimplicialComplex.isClosed_setOf_support_mem (rp2B_le j)
theorem iUnion_rp2BSet : (⋃ j : Fin 3, rp2BSet j) = Set.univ := by
  ext x; simp only [Set.mem_iUnion, rp2BSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  obtain ⟨hsup, τ, hτ, hsub⟩ :=
    mem_rp2SixSubdiv_iff.1 (AbstractSimplicialComplex.support_mem rp2SixSubdiv x)
  obtain ⟨j, hj, -⟩ := exists_unique_core_of_mem_rp2SixSubdivFacets hτ
  exact ⟨j, hsup, τ, Finset.mem_filter.2 ⟨hτ, hj⟩, hsub⟩
theorem rp2BSet_union_eq_univ : rp2BSet 0 ∪ rp2BSet 1 ∪ rp2BSet 2 = Set.univ := by
  ext x; have hx : x ∈ ⋃ j : Fin 3, rp2BSet j := iUnion_rp2BSet.symm ▸ mem_univ x
  simp only [mem_iUnion, Set.mem_union, mem_univ, iff_true] at hx ⊢
  obtain ⟨j, hj⟩ := hx; fin_cases j <;> tauto
theorem rp2SixSubdivFacets_image_S :
    rp2SixSubdivFacets.image (Finset.image rp2SubdivPermS) = rp2SixSubdivFacets := by
  rw [coe_rp2SubdivPermS]; decide
theorem rp2SixSubdiv_invariant_S :
    rp2SixSubdiv.toPreAbstractSimplicialComplex.map rp2SubdivPermS =
      rp2SixSubdiv.toPreAbstractSimplicialComplex := by
  rw [rp2SixSubdiv_def, CP2Nine.map_ofFacetsFinset, rp2SixSubdivFacets_image_S]
/-- Simplicial map on `rp2SixSubdiv` induced by `rp2SubdivPermS`. -/
def rp2SubdivSimplicialS :
    PreAbstractSimplicialComplex.SimplicialMap
      rp2SixSubdiv.toPreAbstractSimplicialComplex rp2SixSubdiv.toPreAbstractSimplicialComplex :=
  PreAbstractSimplicialComplex.SimplicialMap.ofMapLE rp2SubdivPermS rp2SixSubdiv_invariant_S.le
/-- Inverse simplicial map on `rp2SixSubdiv` induced by `rp2SubdivPermS.symm`. -/
def rp2SubdivSimplicialSInv :
    PreAbstractSimplicialComplex.SimplicialMap
      rp2SixSubdiv.toPreAbstractSimplicialComplex rp2SixSubdiv.toPreAbstractSimplicialComplex :=
  PreAbstractSimplicialComplex.SimplicialMap.ofMapLE rp2SubdivPermS.symm
    (CP2Nine.map_symm_eq_of_map_eq rp2SixSubdiv_invariant_S).le
theorem rp2SubdivSimplicialS_comp_inv :
    rp2SubdivSimplicialS.comp rp2SubdivSimplicialSInv =
      PreAbstractSimplicialComplex.SimplicialMap.id
        rp2SixSubdiv.toPreAbstractSimplicialComplex := by
  apply DFunLike.coe_injective; funext v
  simp only [PreAbstractSimplicialComplex.SimplicialMap.comp_apply,
    PreAbstractSimplicialComplex.SimplicialMap.id_apply,
    PreAbstractSimplicialComplex.SimplicialMap.coe_ofMapLE,
    rp2SubdivSimplicialS, rp2SubdivSimplicialSInv]
  cases v with | orig i => fin_cases i <;> rfl | _ => rfl
theorem rp2SubdivSimplicialSInv_comp :
    rp2SubdivSimplicialSInv.comp rp2SubdivSimplicialS =
      PreAbstractSimplicialComplex.SimplicialMap.id
        rp2SixSubdiv.toPreAbstractSimplicialComplex := by
  apply DFunLike.coe_injective; funext v
  simp only [PreAbstractSimplicialComplex.SimplicialMap.comp_apply,
    PreAbstractSimplicialComplex.SimplicialMap.id_apply,
    PreAbstractSimplicialComplex.SimplicialMap.coe_ofMapLE,
    rp2SubdivSimplicialS, rp2SubdivSimplicialSInv]
  cases v with | orig i => fin_cases i <;> rfl | _ => rfl
/-- Homeomorphism `|rp2SixSubdiv| ≃ₜ |rp2SixSubdiv|` induced by the 3-fold symmetry `S`. -/
def rp2SubdivRealS :
    AbstractSimplicialComplex.Realization rp2SixSubdiv ≃ₜ
      AbstractSimplicialComplex.Realization rp2SixSubdiv :=
  rp2SubdivSimplicialS.realizationHomeomorph rp2SubdivSimplicialSInv
    rp2SubdivSimplicialSInv_comp rp2SubdivSimplicialS_comp_inv
@[simp] theorem rp2SubdivRealS_val (x : AbstractSimplicialComplex.Realization rp2SixSubdiv) :
    (rp2SubdivRealS x : RP2SubdivVertex →₀ ℝ) = Finsupp.mapDomain rp2SubdivPermS x.1 := by
  simp [rp2SubdivRealS, rp2SubdivSimplicialS]
theorem rp2SubdivRealS_image_rp2BSet (j : Fin 3) :
    rp2SubdivRealS '' rp2BSet j = rp2BSet (j + 1) := by
  have hfac : (rp2BFacets j).image (Finset.image rp2SubdivPermS) = rp2BFacets (j + 1) := by
    rw [coe_rp2SubdivPermS]; fin_cases j <;> decide
  have hmap : (rp2B j).map rp2SubdivPermS = rp2B (j + 1) := by
    rw [rp2B, rp2B, CP2Nine.map_ofFacetsFinset, hfac]
  ext x; rw [rp2SubdivRealS.image_eq_preimage_symm]
  have hsymm : (rp2SubdivRealS.symm x).1.support = x.1.support.image rp2SubdivPermS.symm := by
    have hval : (rp2SubdivRealS.symm x : RP2SubdivVertex →₀ ℝ) =
        Finsupp.mapDomain rp2SubdivPermS.symm x.1 := by
      simp [rp2SubdivRealS, rp2SubdivSimplicialSInv]
    rw [hval]; ext v
    simp only [Finsupp.mem_support_iff, Finsupp.mapDomain_equiv_apply, Equiv.symm_symm,
      Finset.mem_image]
    exact ⟨fun hv ↦ ⟨rp2SubdivPermS v, hv, Equiv.symm_apply_apply _ _⟩,
      fun ⟨w, hw, hweq⟩ ↦ by rwa [← hweq, Equiv.apply_symm_apply]⟩
  simp only [Set.mem_preimage, rp2BSet, Set.mem_ofPred_eq]
  rw [hsymm, ← hmap, PreAbstractSimplicialComplex.mem_map_iff]
  have himg : (x.1.support.image rp2SubdivPermS.symm).image rp2SubdivPermS = x.1.support := by
    ext v; simp only [Finset.mem_image]
    exact ⟨fun ⟨a, ⟨w, hw, hwa⟩, hav⟩ ↦ by rwa [← hav, ← hwa, Equiv.apply_symm_apply],
      fun hv ↦ ⟨rp2SubdivPermS.symm v, ⟨v, hv, rfl⟩, Equiv.apply_symm_apply _ _⟩⟩
  refine ⟨fun h ↦ ⟨x.1.support.image rp2SubdivPermS.symm, h, himg⟩, ?_⟩
  rintro ⟨τ, hτ, heq⟩
  have hτ' : τ = x.1.support.image rp2SubdivPermS.symm :=
    Finset.image_injective rp2SubdivPermS.injective (heq.trans himg.symm)
  rwa [hτ'] at hτ
end RP2Subdivision
end
end Papers.arxiv_2205_00595.RealCase
