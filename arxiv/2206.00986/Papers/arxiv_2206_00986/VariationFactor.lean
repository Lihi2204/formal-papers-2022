module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ian Doust, Michael Leinert, Alan Stoneham,
   "The Banach algebras $AC(\sigma)$ and $BV(\sigma)$", arXiv:2206.00986,
   https://arxiv.org/abs/2206.00986, DOI: https://doi.org/10.1007/s00025-022-01788-0. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_00986.PlanarLines
import Mathlib.Data.List.Destutter

/-!
# Properties of Variation Factors of Finite Point Lists

Combinatorial, topological, and geometric properties of the line crossing count `vfLine S ℓ` and
the global variation factor `vf S` for finite ordered point lists `S : List ℂ` in the plane
(`arXiv:2206.00986v1`):
connected-component characterization of `vfLine`, real-axis and vertical-line reductions,
monotonicity under orthogonal projection, order-reversal invariance, sublist monotonicity, and
invariance under segment subdivision and consecutive duplicate removal.

## Main declarations

* `PlanarLine.realAxis_sOppSide_iff`, `PlanarLine.exists_affineEquiv_realAxis`:
  opposite-side criterion across the real axis and rigid-motion transport of an arbitrary planar
  line to `PlanarLine.realAxis` intertwining orthogonal projections.
* `exampleCrossingList`, `vfLine_exampleCrossingList_realAxis`:
  the nine-point crossing-segment benchmark list in `ℂ` with five crossing segments on the real
  axis.
* `vfLine_eq_card_connectedComponents`, `finite_connectedComponents_curveLinePreimage`:
  equality between `vfLine S ℓ` and the number of connected components of the curve preimage
  $L(S, \ell) = \{s \in [0, 1] \mid \gamma_S(s) \in \ell\}$.
* `vfLine_le_one_of_forall_mem`, `vfLine_horizontal_le_one_of_im_eq_zero`,
  `vfLine_le_one_or_exists_vertical_of_im_eq_zero`, `exists_vertical_vfLine_eq_vf_of_im_eq_zero`:
  crossing bounds on collinear lists and attainment of `vf S` on a vertical line when `S` lies on
  the real axis.
* `vf_projList_le`: orthogonal projection onto any planar line `ℓ` does not increase `vf`.
* `vfLine_reverse`, `vf_reverse`: invariance of `vfLine` and `vf` under list reversal.
* `vfLine_le_insert`, `vf_le_insert`, `vfLine_mono_sublist`, `vf_mono_sublist`:
  monotonicity of `vfLine` and `vf` under single-point insertion and `List.Sublist`.
* `vfLine_insert_of_mem_segment`, `vf_insert_of_mem_segment`, `vfLine_dup_insert`, `vf_dup_insert`,
  `vfLine_destutter_ne`, `vf_destutter_ne`:
  invariance of `vfLine` and `vf` under collinear segment subdivision and removal of consecutive
  duplicate points.

## Source correspondence

* `acbv-sigma-arxiv_A.tex` (`arXiv:2206.00986v1`):
  * `x-seg`: `exampleCrossingList`, `vfLine_exampleCrossingList_realAxis`.
  * `vf-component`: `vfLine_eq_card_connectedComponents`,
    `finite_connectedComponents_curveLinePreimage`.
  * Real-axis crossing reduction: `vfLine_le_one_of_forall_mem`,
    `vfLine_horizontal_le_one_of_im_eq_zero`, `vfLine_le_one_or_exists_vertical_of_im_eq_zero`,
    `exists_vertical_vfLine_eq_vf_of_im_eq_zero`.
  * `vf-proj`: `PlanarLine.exists_affineEquiv_realAxis`, `vf_projList_le`.
  * `vf-order`: `vfLine_reverse`, `vf_reverse`.
  * `vf-lemma`: `vfLine_le_insert`, `vf_le_insert`, `vfLine_mono_sublist`, `vf_mono_sublist`.
  * Segment subdivision and consecutive duplicates: `vfLine_insert_of_mem_segment`,
    `vf_insert_of_mem_segment`, `vfLine_dup_insert`, `vf_dup_insert`, `vfLine_destutter_ne`,
    `vf_destutter_ne`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2206_00986

noncomputable section

open Set Topology

/-! ### Additional planar line geometry -/

namespace PlanarLine

/-- Explicit opposite-side criterion for the real axis `{z : ℂ | z.im = 0}`. -/
theorem realAxis_sOppSide_iff {w w' : ℂ} :
    realAxis.SOppSide w w' ↔ w.im * w'.im < 0 := by
  obtain ⟨u, hu, c, hmem, hopp⟩ := realAxis.exists_unit_normal
  rw [hopp]
  have hc : c = 0 := by simpa using ((hmem 0).mp (by simp)).symm
  have hru : u.re = 0 := by simpa [Complex.inner, hc] using (hmem 1).mp (by simp)
  have hiu_sq : u.im ^ 2 = 1 := by
    have hns := Complex.normSq_eq_norm_sq u
    rw [hu, one_pow, Complex.normSq_apply, hru] at hns
    nlinarith
  have hval : ∀ z : ℂ, inner ℝ u z - c = u.im * z.im := fun z ↦ by
    simp [Complex.inner, hc, hru]; ring
  rw [hval w, hval w',
    show u.im * w.im * (u.im * w'.im) = u.im ^ 2 * (w.im * w'.im) by ring, hiu_sq, one_mul]

/-- Every planar line `ℓ` can be carried onto `PlanarLine.realAxis` by an invertible real affine
transformation `ϕ : ℂ ≃ᵃ[ℝ] ℂ` that intertwines `ℓ.proj` with `PlanarLine.realAxis.proj`. -/
theorem exists_affineEquiv_realAxis (ℓ : PlanarLine) :
    ∃ ϕ : ℂ ≃ᵃ[ℝ] ℂ,
      PlanarLine.map ϕ ℓ = PlanarLine.realAxis ∧
      ∀ z : ℂ, ϕ (ℓ.proj z) = PlanarLine.realAxis.proj (ϕ z) := by
  obtain ⟨p, v, hp, hv, hmem⟩ := ℓ.exists_mem_and_dir
  have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let e : ℂ := ‖v‖⁻¹ • v
  have he_norm : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnv), inv_mul_cancel₀ hnv.ne']
  have he_ne : e ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at he_norm; exact zero_ne_one he_norm
  have hconj_mul : starRingEnd ℂ e * e = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, he_norm, one_pow, Complex.ofReal_one]
  have hmul_conj : e * starRingEnd ℂ e = 1 := by rw [mul_comm, hconj_mul]
  let L : ℂ ≃ₗ[ℝ] ℂ :=
    { toFun := fun w ↦ starRingEnd ℂ e * w
      map_add' := fun x y ↦ mul_add _ x y
      map_smul' := fun r x ↦ by simp [Complex.real_smul, mul_left_comm]
      invFun := fun w ↦ e * w
      left_inv := fun w ↦ by dsimp; rw [← mul_assoc, hmul_conj, one_mul]
      right_inv := fun w ↦ by dsimp; rw [← mul_assoc, hconj_mul, one_mul] }
  let ϕ : ℂ ≃ᵃ[ℝ] ℂ := (AffineEquiv.vaddConst ℝ p).symm.trans L.toAffineEquiv
  have hϕ_symm : ∀ w : ℂ, ϕ.symm w = e * w + p := fun _ ↦ rfl
  have hv_eq : v = ‖v‖ • e := by simp only [e, smul_smul, mul_inv_cancel₀ hnv.ne', one_smul]
  have hmap : PlanarLine.map ϕ ℓ = PlanarLine.realAxis := by
    apply SetLike.ext; intro w
    rw [PlanarLine.mem_map, PlanarLine.mem_realAxis, hmem, hϕ_symm]
    constructor
    · rintro ⟨t, ht⟩
      have hew : e * w = (t * ‖v‖) • e := by
        have h1 : e * w = t • v := by
          calc e * w = (e * w + p) - p := by abel
            _ = (p + t • v) - p := by rw [ht]
            _ = t • v := by abel
        rw [h1]; nth_rw 1 [hv_eq]; rw [smul_smul]
      have hw_eq : w = ((t * ‖v‖ : ℝ) : ℂ) :=
        mul_left_cancel₀ he_ne (by simpa [Complex.real_smul, mul_comm] using hew)
      simp [hw_eq]
    · intro hw
      refine ⟨w.re * ‖v‖⁻¹, ?_⟩
      have hw_re : w = (w.re : ℂ) := by apply Complex.ext <;> simp [hw]
      nth_rw 1 [hw_re]
      nth_rw 2 [hv_eq]
      rw [smul_smul, mul_assoc, inv_mul_cancel₀ hnv.ne', mul_one, Complex.real_smul,
        mul_comm, add_comm]
  refine ⟨ϕ, hmap, fun z ↦ ?_⟩
  rw [PlanarLine.realAxis_proj]
  suffices hproj : ℓ.proj z = ϕ.symm ((ϕ z).re : ℂ) by rw [hproj, ϕ.apply_symm_apply]
  rw [PlanarLine.proj_eq_iff]
  refine ⟨?_, ?_⟩
  · rw [← PlanarLine.mem_map, hmap, PlanarLine.mem_realAxis]; simp
  · rw [Submodule.mem_orthogonal]
    intro d hd
    obtain ⟨t, ht⟩ := (hmem (d +ᵥ p)).mp (AffineSubspace.vadd_mem_of_mem_direction hd hp)
    have hd_eq : d = (t * ‖v‖) • e := by
      rw [vadd_eq_add] at ht
      have h1 : d = t • v := by
        calc d = (d + p) - p := by abel
          _ = (p + t • v) - p := by rw [ht]
          _ = t • v := by abel
      rw [h1]; nth_rw 1 [hv_eq]; rw [smul_smul]
    have hzq : z - ϕ.symm ((ϕ z).re : ℂ) = e * (((ϕ z).im : ℂ) * Complex.I) := by
      nth_rw 1 [(ϕ.symm_apply_apply z).symm]
      rw [hϕ_symm, hϕ_symm]
      have hsub : ϕ z - ((ϕ z).re : ℂ) = ((ϕ z).im : ℂ) * Complex.I := by
        apply Complex.ext <;> simp
      calc (e * ϕ z + p) - (e * ((ϕ z).re : ℂ) + p)
          = e * (ϕ z - ((ϕ z).re : ℂ)) := by ring
        _ = e * (((ϕ z).im : ℂ) * Complex.I) := by rw [hsub]
    rw [hd_eq, hzq, real_inner_smul_left]
    have h0 : inner ℝ e (e * (((ϕ z).im : ℂ) * Complex.I)) = 0 := by simp [Complex.inner]; ring
    rw [h0, mul_zero]

end PlanarLine

/-! ### Crossing-segment benchmark example -/

private lemma vfLine_eq_card_range_filter {S : List ℂ} (hS : 2 ≤ S.length) (ℓ : PlanarLine) :
    vfLine S ℓ = by
      classical
      exact ((Finset.range (S.length - 1)).filter fun j ↦ IsCrossingSegment S ℓ j).card := by
  classical
  rw [vfLine_eq_card_filter hS]
  refine Finset.card_bij (fun (j : Fin (S.length - 1)) _ ↦ j.val) ?_ ?_ ?_
  · intro j hj
    rw [Finset.mem_filter] at hj ⊢
    exact ⟨Finset.mem_range.mpr j.isLt, hj.2⟩
  · intro i _ j _ hij; exact Fin.ext hij
  · intro j hj
    rw [Finset.mem_filter, Finset.mem_range] at hj
    exact ⟨⟨j, hj.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj.2⟩, rfl⟩

/-- The nine-point list `[1, 2 + i, 3, 5, 4 + i, 5 - i, 6 - i, 7 + i, 8]` illustrating the three
types of crossing segments on `PlanarLine.realAxis`. -/
def exampleCrossingList : List ℂ :=
  [1, 2 + Complex.I, 3, 5, 4 + Complex.I, 5 - Complex.I, 6 - Complex.I, 7 + Complex.I, 8]

theorem exampleCrossingList_def :
    exampleCrossingList =
      [1, 2 + Complex.I, 3, 5, 4 + Complex.I, 5 - Complex.I, 6 - Complex.I, 7 + Complex.I, 8] :=
  rfl

@[simp]
theorem length_exampleCrossingList : exampleCrossingList.length = 9 := rfl

/-- The list `exampleCrossingList` has exactly five crossing segments on `PlanarLine.realAxis`
(at indices `0, 1, 4, 6, 7`). -/
theorem vfLine_exampleCrossingList_realAxis :
    vfLine exampleCrossingList PlanarLine.realAxis = 5 := by
  classical
  rw [vfLine_eq_card_range_filter (by simp), length_exampleCrossingList]
  have hset : ((Finset.range 8).filter fun j ↦
      IsCrossingSegment exampleCrossingList PlanarLine.realAxis j) = {0, 1, 4, 6, 7} := by
    ext j
    rw [Finset.mem_filter, Finset.mem_range]
    by_cases hj : j < 8
    · interval_cases j <;>
        { rw [isCrossingSegment_iff]
          simp only [PlanarLine.realAxis_sOppSide_iff, PlanarLine.mem_realAxis,
            exampleCrossingList_def]
          norm_num }
    · simp only [hj, false_and, false_iff, Finset.mem_insert, Finset.mem_singleton]
      omega
  rw [hset]
  decide

/-! ### Connected-component characterization of `vfLine` -/

private def sigmaBoolEquiv {F : Bool → Type*} : (Σ b : Bool, F b) ≃ F true ⊕ F false where
  toFun s := match s with
    | ⟨true, x⟩ => Sum.inl x
    | ⟨false, y⟩ => Sum.inr y
  invFun s := match s with
    | Sum.inl x => ⟨true, x⟩
    | Sum.inr y => ⟨false, y⟩
  left_inv := by rintro ⟨_ | _, _⟩ <;> rfl
  right_inv := by rintro (_ | _) <;> rfl

private def connectedComponentsMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : Continuous f) : ConnectedComponents X → ConnectedComponents Y :=
  Quotient.lift (ConnectedComponents.mk ∘ f) fun x y (hxy : connectedComponent x = _) ↦ by
    apply ConnectedComponents.coe_eq_coe'.mpr
    have hconn : IsPreconnected (f '' connectedComponent x) :=
      isPreconnected_connectedComponent.image f hf.continuousOn
    exact hconn.subset_connectedComponent ⟨y, hxy ▸ mem_connectedComponent, rfl⟩
      (Set.mem_image_of_mem f mem_connectedComponent)

private def connectedComponentsCongr {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : ConnectedComponents X ≃ ConnectedComponents Y where
  toFun := connectedComponentsMap e.continuous
  invFun := connectedComponentsMap e.symm.continuous
  left_inv c := by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    change ConnectedComponents.mk (e.symm (e x)) = ConnectedComponents.mk x
    simp
  right_inv c := by
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c
    change ConnectedComponents.mk (e (e.symm y)) = ConnectedComponents.mk y
    simp

private def connectedComponentsEmptyEquiv : ConnectedComponents (∅ : Set ℝ) ≃ Fin 0 :=
  have _ : IsEmpty (ConnectedComponents (∅ : Set ℝ)) :=
    ConnectedComponents.isEmpty_iff_isEmpty.mpr inferInstance
  Equiv.equivOfIsEmpty _ _

private def connectedComponentsOfIsConnectedEquiv {A : Set ℝ} (hA : IsConnected A) :
    ConnectedComponents A ≃ Fin 1 := by
  have _ : ConnectedSpace A := isConnected_iff_connectedSpace.mp hA
  let _ : Unique (ConnectedComponents A) :=
    { default := .mk ⟨hA.nonempty.some, hA.nonempty.some_mem⟩
      uniq := fun _ ↦ Subsingleton.elim _ _ }
  exact Equiv.ofUnique (ConnectedComponents A) (Fin 1)

private def connectedComponentsUnionIccEquiv {A : Set ℝ} {a b : ℝ}
    (hA : ∀ x ∈ A, x ≤ a) (ha : a ∈ A) (hab : a ≤ b) :
    ConnectedComponents (A ∪ Set.Icc a b : Set ℝ) ≃ ConnectedComponents A := by
  let ι : A → (A ∪ Set.Icc a b : Set ℝ) := fun x ↦ ⟨x.1, Or.inl x.2⟩
  have hι : Continuous ι := continuous_subtype_val.subtype_mk _
  have hρ_mem : ∀ x : (A ∪ Set.Icc a b : Set ℝ), min x.1 a ∈ A := fun x ↦ by
    rcases x.2 with hxA | hxI
    · rwa [min_eq_left (hA x.1 hxA)]
    · rwa [min_eq_right hxI.1]
  let ρ : (A ∪ Set.Icc a b : Set ℝ) → A := fun x ↦ ⟨min x.1 a, hρ_mem x⟩
  have hρ : Continuous ρ := (continuous_subtype_val.min continuous_const).subtype_mk _
  refine
    { toFun := connectedComponentsMap hρ
      invFun := connectedComponentsMap hι
      left_inv := fun c ↦ ?_
      right_inv := fun c ↦ ?_ }
  · obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    change ConnectedComponents.mk (ι (ρ x)) = ConnectedComponents.mk x
    rcases x.2 with hxA | hxI
    · rw [show ι (ρ x) = x from Subtype.ext (min_eq_left (hA x.1 hxA))]
    · let j : Set.Icc a b → (A ∪ Set.Icc a b : Set ℝ) := fun y ↦ ⟨y.1, Or.inr y.2⟩
      have hj : Continuous j := continuous_subtype_val.subtype_mk _
      have _ : PreconnectedSpace (Set.Icc a b) :=
        isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
      have heq : (ConnectedComponents.mk ⟨a, ⟨le_rfl, hab⟩⟩ : ConnectedComponents (Set.Icc a b)) =
          ConnectedComponents.mk ⟨x.1, hxI⟩ := Subsingleton.elim _ _
      have hmap := congrArg (connectedComponentsMap hj) heq
      change ConnectedComponents.mk (j ⟨a, ⟨le_rfl, hab⟩⟩) =
        ConnectedComponents.mk (j ⟨x.1, hxI⟩) at hmap
      have hja : j ⟨a, ⟨le_rfl, hab⟩⟩ = ι (ρ x) := Subtype.ext (min_eq_right hxI.1).symm
      rwa [hja] at hmap
  · obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    change ConnectedComponents.mk (ρ (ι x)) = ConnectedComponents.mk x
    rw [show ρ (ι x) = x from Subtype.ext (min_eq_left (hA x.1 x.2))]

private def connectedComponentsUnionSingletonEquiv {A : Set ℝ} {a p : ℝ}
    (hA : ∀ x ∈ A, x ≤ a) (hap : a < p) :
    ConnectedComponents (A ∪ {p} : Set ℝ) ≃ ConnectedComponents A ⊕ Fin 1 := by
  let X := (A ∪ {p} : Set ℝ)
  let U : Bool → Set X := fun b ↦ Bool.rec {x | p ≤ x.1} {x | x.1 ≤ a} b
  have hU_true_open : IsOpen (U true) := by
    have heq : U true = {x : X | x.1 < p} := by
      ext ⟨xv, hxv⟩; simp only [U, Set.mem_ofPred_eq]
      rcases hxv with hx | rfl
      · exact ⟨fun _ ↦ (hA xv hx).trans_lt hap, fun _ ↦ hA xv hx⟩
      · exact ⟨fun h ↦ absurd h hap.not_ge, fun h ↦ absurd h (lt_irrefl _)⟩
    rw [heq]; exact isOpen_lt continuous_subtype_val continuous_const
  have hU_false_open : IsOpen (U false) := by
    have heq : U false = {x : X | a < x.1} := by
      ext ⟨xv, hxv⟩; simp only [U, Set.mem_ofPred_eq]
      rcases hxv with hx | rfl
      · exact ⟨fun h ↦ absurd ((hA xv hx).trans_lt hap) h.not_gt,
          fun h ↦ absurd h (hA xv hx).not_gt⟩
      · exact ⟨fun _ ↦ hap, fun _ ↦ le_rfl⟩
    rw [heq]; exact isOpen_lt continuous_const continuous_subtype_val
  have hclopen : ∀ b, IsClopen (U b) := by
    rintro (_ | _)
    · exact ⟨isClosed_le continuous_const continuous_subtype_val, hU_false_open⟩
    · exact ⟨isClosed_le continuous_subtype_val continuous_const, hU_true_open⟩
  have hdisj : Pairwise (Function.onFun Disjoint U) := by
    intro b₁ b₂ hb; rw [Function.onFun, Set.disjoint_iff]
    rintro x ⟨hx1, hx2⟩
    cases b₁ <;> cases b₂
    · exact hb rfl
    · simp only [U, Set.mem_ofPred_eq] at hx1 hx2; linarith
    · simp only [U, Set.mem_ofPred_eq] at hx1 hx2; linarith
    · exact hb rfl
  have hunion : (⋃ b, U b) = Set.univ := by
    ext ⟨xv, hxv⟩; simp only [mem_iUnion, mem_univ, iff_true]
    rcases hxv with hx | rfl
    · exact ⟨true, show xv ≤ a from hA xv hx⟩
    · exact ⟨false, show xv ≤ xv from le_rfl⟩
  let e1 := (ConnectedComponents.equivOfIsClopen hclopen hdisj hunion).trans sigmaBoolEquiv
  let eTrueHomeo : U true ≃ₜ A :=
    { toFun := fun x ↦ ⟨x.1.1, x.1.2.resolve_right fun hp ↦ by
        have hle : x.1.1 ≤ a := x.2
        have hpeq : x.1.1 = p := hp
        linarith⟩
      invFun := fun x ↦ ⟨⟨x.1, Or.inl x.2⟩, show x.1 ≤ a from hA x.1 x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  let _ : Unique (ConnectedComponents (U false)) := by
    refine { default := .mk ⟨⟨p, Or.inr rfl⟩, show p ≤ p from le_rfl⟩, uniq := fun c ↦ ?_ }
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe c
    apply congrArg ConnectedComponents.mk; apply Subtype.ext; apply Subtype.ext
    rcases y.1.2 with hx | hp
    · have hge : p ≤ y.1.1 := y.2
      linarith [hA y.1.1 hx]
    · exact hp
  exact e1.trans (Equiv.sumCongr (connectedComponentsCongr eTrueHomeo)
    (Equiv.ofUnique (ConnectedComponents (U false)) (Fin 1)))

private lemma subinterval_preimage_cases {S : List ℂ} {t : Fin S.length → ℝ}
    (ht : StrictMono t) {j : ℕ} (hj : j + 1 < S.length) (ℓ : PlanarLine) :
    let a := t ⟨j, by omega⟩
    let b := t ⟨j + 1, hj⟩
    let J := {s ∈ Set.Icc a b | piecewiseLinearCurve S t s ∈ ℓ}
    (S[j] ∈ ℓ ∧ S[j + 1] ∈ ℓ → J = Set.Icc a b) ∧
    (S[j] ∈ ℓ ∧ S[j + 1] ∉ ℓ → J = {a}) ∧
    (S[j] ∉ ℓ ∧ S[j + 1] ∈ ℓ → J = {b}) ∧
    (ℓ.SOppSide S[j] S[j + 1] → ∃ s₀ ∈ Set.Ioo a b, J = {s₀}) ∧
    (S[j] ∉ ℓ ∧ S[j + 1] ∉ ℓ ∧ ¬ ℓ.SOppSide S[j] S[j + 1] → J = ∅) := by
  intro a b J
  obtain ⟨u, _, c, hmem, hopp⟩ := ℓ.exists_unit_normal
  have hab : a < b := ht (by simp [Fin.lt_def])
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  let φ : ℂ → ℝ := fun z ↦ inner ℝ u z - c
  have hmem_φ : ∀ z : ℂ, z ∈ ℓ ↔ φ z = 0 := fun z ↦ by rw [hmem, sub_eq_zero]
  have hJ_iff : ∀ s : ℝ, s ∈ J ↔ s ∈ Set.Icc a b ∧
      (1 - (s - a) / (b - a)) * φ S[j] + ((s - a) / (b - a)) * φ S[j + 1] = 0 := by
    intro s
    refine ⟨fun ⟨hs, hγ⟩ ↦ ⟨hs, ?_⟩, fun ⟨hs, hlin⟩ ↦ ⟨hs, ?_⟩⟩
    · rw [piecewiseLinearCurve_apply_of_mem_Icc ht hj hs, hmem_φ] at hγ
      dsimp only [φ] at hγ ⊢
      rw [AffineMap.lineMap_apply_module, inner_add_right, real_inner_smul_right,
        real_inner_smul_right] at hγ
      linarith
    · rw [piecewiseLinearCurve_apply_of_mem_Icc ht hj hs, hmem_φ]
      dsimp only [φ] at hlin ⊢
      rw [AffineMap.lineMap_apply_module, inner_add_right, real_inner_smul_right,
        real_inner_smul_right]
      linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨hj0, hj1⟩
    ext s; rw [hJ_iff]; simp [(hmem_φ _).mp hj0, (hmem_φ _).mp hj1]
  · rintro ⟨hj0, hj1⟩
    have h0 : φ S[j] = 0 := (hmem_φ _).mp hj0
    have h1 : φ S[j + 1] ≠ 0 := (hmem_φ _).not.mp hj1
    ext s; rw [hJ_iff, mem_singleton_iff]
    simp only [h0, mul_zero, zero_add, mul_eq_zero, h1, or_false, div_eq_zero_iff,
      hba_pos.ne', sub_eq_zero]
    refine ⟨fun h ↦ h.2, ?_⟩
    rintro rfl
    exact ⟨⟨le_rfl, hab.le⟩, rfl⟩
  · rintro ⟨hj0, hj1⟩
    have h0 : φ S[j] ≠ 0 := (hmem_φ _).not.mp hj0
    have h1 : φ S[j + 1] = 0 := (hmem_φ _).mp hj1
    ext s; rw [hJ_iff, mem_singleton_iff]
    simp only [h1, mul_zero, add_zero, mul_eq_zero, h0, or_false]
    refine ⟨fun ⟨_, hsub⟩ ↦ ?_, ?_⟩
    · have hdiv : (s - a) / (b - a) = 1 := by linarith
      rw [div_eq_iff hba_pos.ne'] at hdiv; linarith
    · rintro rfl
      exact ⟨⟨hab.le, le_rfl⟩, by rw [div_self hba_pos.ne', sub_self]⟩
  · intro hside
    have hprod : φ S[j] * φ S[j + 1] < 0 := (hopp _ _).mp hside
    have h0_ne : φ S[j] ≠ 0 := fun h ↦ by rw [h, zero_mul] at hprod; exact lt_irrefl 0 hprod
    have h1_ne : φ S[j + 1] ≠ 0 := fun h ↦ by rw [h, mul_zero] at hprod; exact lt_irrefl 0 hprod
    have h0_sq : 0 < φ S[j] ^ 2 := sq_pos_of_ne_zero h0_ne
    have h1_sq : 0 < φ S[j + 1] ^ 2 := sq_pos_of_ne_zero h1_ne
    have hdiff_ne : φ S[j] - φ S[j + 1] ≠ 0 := fun heq ↦ by
      rw [sub_eq_zero.mp heq] at hprod; linarith [sq_nonneg (φ S[j + 1])]
    let θ₀ : ℝ := φ S[j] / (φ S[j] - φ S[j + 1])
    have hθ0_pos : 0 < θ₀ := by
      have hid : φ S[j] * (φ S[j] - φ S[j + 1]) = φ S[j] ^ 2 - φ S[j] * φ S[j + 1] := by ring
      have hnum : 0 < φ S[j] * (φ S[j] - φ S[j + 1]) := by linarith
      rcases lt_or_gt_of_ne hdiff_ne with hneg | hpos
      · exact div_pos_of_neg_of_neg (by nlinarith) hneg
      · exact div_pos (by nlinarith) hpos
    have hθ0_lt : θ₀ < 1 := by
      have hsub1 : 1 - θ₀ = -φ S[j + 1] / (φ S[j] - φ S[j + 1]) := by
        dsimp [θ₀]; field_simp; ring
      have hid : -φ S[j + 1] * (φ S[j] - φ S[j + 1]) =
          φ S[j + 1] ^ 2 - φ S[j] * φ S[j + 1] := by ring
      have hnum : 0 < -φ S[j + 1] * (φ S[j] - φ S[j + 1]) := by linarith
      have hpos1 : 0 < 1 - θ₀ := by
        rw [hsub1]
        rcases lt_or_gt_of_ne hdiff_ne with hneg | hpos
        · exact div_pos_of_neg_of_neg (by nlinarith) hneg
        · exact div_pos (by nlinarith) hpos
      linarith
    let s₀ : ℝ := a + θ₀ * (b - a)
    have hs0_oo : s₀ ∈ Set.Ioo a b := ⟨by dsimp [s₀]; nlinarith, by dsimp [s₀]; nlinarith⟩
    refine ⟨s₀, hs0_oo, ?_⟩
    ext s; rw [hJ_iff, mem_singleton_iff]
    constructor
    · rintro ⟨_, hlin⟩
      have hθ_eq : (s - a) / (b - a) = θ₀ :=
        (eq_div_iff hdiff_ne).mpr (by linarith)
      dsimp [s₀]; rw [← hθ_eq, div_mul_cancel₀ _ hba_pos.ne']; linarith
    · rintro rfl
      refine ⟨⟨hs0_oo.1.le, hs0_oo.2.le⟩, ?_⟩
      have hdiv : (s₀ - a) / (b - a) = θ₀ := by
        dsimp [s₀]; rw [add_sub_cancel_left, mul_div_cancel_right₀ _ hba_pos.ne']
      rw [hdiv]; dsimp [θ₀]; field_simp; ring
  · rintro ⟨hj0, hj1, hnside⟩
    have h0 : φ S[j] ≠ 0 := (hmem_φ _).not.mp hj0
    have h1 : φ S[j + 1] ≠ 0 := (hmem_φ _).not.mp hj1
    have hprod_pos : 0 < φ S[j] * φ S[j + 1] :=
      lt_of_le_of_ne (not_lt.mp (hnside ∘ (hopp _ _).mpr)) (mul_ne_zero h0 h1).symm
    ext s; rw [hJ_iff]; simp only [mem_empty_iff_false, iff_false, not_and]
    intro hs hlin
    have hθ0 : 0 ≤ (s - a) / (b - a) := div_nonneg (sub_nonneg.mpr hs.1) hba_pos.le
    have hθ1 : (s - a) / (b - a) ≤ 1 := (div_le_one hba_pos).mpr (sub_le_sub_right hs.2 a)
    have hsq : 0 < φ S[j] ^ 2 := sq_pos_of_ne_zero h0
    have hcomb : φ S[j] * ((1 - (s - a) / (b - a)) * φ S[j] +
        ((s - a) / (b - a)) * φ S[j + 1]) =
        (1 - (s - a) / (b - a)) * φ S[j] ^ 2 +
        ((s - a) / (b - a)) * (φ S[j] * φ S[j + 1]) := by ring
    rw [hlin, mul_zero] at hcomb
    rcases eq_or_lt_of_le hθ0 with hθ_eq | hθ_pos
    · rw [← hθ_eq] at hcomb; linarith
    · have h2_pos : 0 < ((s - a) / (b - a)) * (φ S[j] * φ S[j + 1]) := mul_pos hθ_pos hprod_pos
      have h1_nn : 0 ≤ (1 - (s - a) / (b - a)) * φ S[j] ^ 2 := mul_nonneg (by linarith) hsq.le
      linarith

private lemma prefix_preimage_equiv_fin {S : List ℂ} {t : Fin S.length → ℝ}
    (ht : StrictMono t) (ℓ : PlanarLine) :
    ∀ (k : ℕ) (hk : k < S.length), 1 ≤ k →
      Nonempty (ConnectedComponents
        {s ∈ Set.Icc (t ⟨0, by omega⟩) (t ⟨k, hk⟩) | piecewiseLinearCurve S t s ∈ ℓ} ≃
        Fin (by classical
          exact ((Finset.range k).filter fun j ↦ IsCrossingSegment S ℓ j).card)) := by
  classical
  intro k
  induction k with
  | zero => intro _ hk1; omega
  | succ m ih =>
    intro hm1 _
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · have hcases := subinterval_preimage_cases ht hm1 ℓ
      have hrange1 : Finset.range 1 = {0} := rfl
      have hcard_pos : ∀ (h : IsCrossingSegment S ℓ 0),
          ((Finset.range 1).filter fun j ↦ IsCrossingSegment S ℓ j).card = 1 := fun h ↦ by
        rw [hrange1, Finset.filter_singleton, ite_eq_left h]; rfl
      have hcard_neg : ∀ (h : ¬ IsCrossingSegment S ℓ 0),
          ((Finset.range 1).filter fun j ↦ IsCrossingSegment S ℓ j).card = 0 := fun h ↦ by
        rw [hrange1, Finset.filter_singleton, ite_eq_right h]; rfl
      have ht01 : t ⟨0, by omega⟩ < t ⟨1, hm1⟩ := ht (by simp [Fin.lt_def])
      by_cases h0 : S[0] ∈ ℓ
      · rw [hcard_pos ⟨hm1, Or.inr (Or.inl ⟨rfl, h0⟩)⟩]
        by_cases h1 : S[1] ∈ ℓ
        · rw [hcases.1 ⟨h0, h1⟩]
          exact ⟨connectedComponentsOfIsConnectedEquiv (isConnected_Icc ht01.le)⟩
        · rw [hcases.2.1 ⟨h0, h1⟩]
          exact ⟨connectedComponentsOfIsConnectedEquiv isConnected_singleton⟩
      · by_cases h1 : S[1] ∈ ℓ
        · rw [hcard_pos ⟨hm1, Or.inr (Or.inr ⟨h0, h1⟩)⟩, hcases.2.2.1 ⟨h0, h1⟩]
          exact ⟨connectedComponentsOfIsConnectedEquiv isConnected_singleton⟩
        · by_cases hside : ℓ.SOppSide S[0] S[1]
          · obtain ⟨s₀, _, hs₀_eq⟩ := hcases.2.2.2.1 hside
            rw [hcard_pos ⟨hm1, Or.inl hside⟩, hs₀_eq]
            exact ⟨connectedComponentsOfIsConnectedEquiv isConnected_singleton⟩
          · have hncross : ¬ IsCrossingSegment S ℓ 0 := by
              rw [isCrossingSegment_iff]; rintro ⟨_, h1' | ⟨_, h2'⟩ | ⟨_, h3'⟩⟩
              · exact hside h1'
              · exact h0 h2'
              · exact h1 h3'
            rw [hcard_neg hncross, hcases.2.2.2.2 ⟨h0, h1, hside⟩]
            exact ⟨connectedComponentsEmptyEquiv⟩
    · have hm_lt : m < S.length := by omega
      obtain ⟨e_prev⟩ := ih hm_lt hm_pos
      have hcases := subinterval_preimage_cases ht hm1 ℓ
      let L_m : Set ℝ :=
        {s ∈ Set.Icc (t ⟨0, by omega⟩) (t ⟨m, hm_lt⟩) | piecewiseLinearCurve S t s ∈ ℓ}
      let J_m : Set ℝ :=
        {s ∈ Set.Icc (t ⟨m, by omega⟩) (t ⟨m + 1, hm1⟩) | piecewiseLinearCurve S t s ∈ ℓ}
      have ht0m : t ⟨0, by omega⟩ ≤ t ⟨m, hm_lt⟩ := ht.monotone (by simp [Fin.le_def])
      have htm1 : t ⟨m, hm_lt⟩ < t ⟨m + 1, hm1⟩ := ht (by simp [Fin.lt_def])
      have hunion :
          {s ∈ Set.Icc (t ⟨0, by omega⟩) (t ⟨m + 1, hm1⟩) | piecewiseLinearCurve S t s ∈ ℓ} =
            L_m ∪ J_m := by
        ext s; simp only [L_m, J_m, Set.mem_ofPred_eq, mem_union, mem_Icc]
        refine ⟨fun ⟨⟨h0s, hs1⟩, hγ⟩ ↦ ?_, ?_⟩
        · rcases le_or_gt s (t ⟨m, hm_lt⟩) with hsm | hms
          · exact Or.inl ⟨⟨h0s, hsm⟩, hγ⟩
          · exact Or.inr ⟨⟨hms.le, hs1⟩, hγ⟩
        · rintro (⟨⟨h0s, hsm⟩, hγ⟩ | ⟨⟨hms, hs1⟩, hγ⟩)
          · exact ⟨⟨h0s, hsm.trans htm1.le⟩, hγ⟩
          · exact ⟨⟨ht0m.trans hms, hs1⟩, hγ⟩
      have hLm_le : ∀ x ∈ L_m, x ≤ t ⟨m, hm_lt⟩ := fun _ hx ↦ hx.1.2
      rw [Finset.range_add_one, Finset.filter_insert, hunion]
      by_cases hSm : S[m] ∈ ℓ
      · have htm_mem : t ⟨m, hm_lt⟩ ∈ L_m :=
          ⟨⟨ht0m, le_rfl⟩, (piecewiseLinearCurve_knot ht ⟨m, hm_lt⟩).symm ▸ hSm⟩
        have hncross : ¬ IsCrossingSegment S ℓ m := by
          rw [isCrossingSegment_iff]; rintro ⟨_, hside | ⟨hm0, _⟩ | ⟨hnot, _⟩⟩
          · exact hside.left_notMem hSm
          · omega
          · exact hnot hSm
        rw [ite_eq_right hncross]
        by_cases hSm1 : S[m + 1] ∈ ℓ
        · have hJ : J_m = Set.Icc (t ⟨m, hm_lt⟩) (t ⟨m + 1, hm1⟩) := hcases.1 ⟨hSm, hSm1⟩
          rw [hJ]
          exact ⟨(connectedComponentsUnionIccEquiv hLm_le htm_mem htm1.le).trans e_prev⟩
        · have hJ : J_m = {t ⟨m, hm_lt⟩} := hcases.2.1 ⟨hSm, hSm1⟩
          rw [hJ, union_singleton, insert_eq_of_mem htm_mem]
          exact ⟨e_prev⟩
      · by_cases hSm1 : S[m + 1] ∈ ℓ
        · have hcross : IsCrossingSegment S ℓ m := ⟨hm1, Or.inr (Or.inr ⟨hSm, hSm1⟩)⟩
          have hJ : J_m = {t ⟨m + 1, hm1⟩} := hcases.2.2.1 ⟨hSm, hSm1⟩
          rw [ite_eq_left hcross, Finset.card_insert_of_notMem (by simp), hJ]
          exact ⟨(connectedComponentsUnionSingletonEquiv hLm_le htm1).trans
            ((Equiv.sumCongr e_prev (Equiv.refl _)).trans finSumFinEquiv)⟩
        · by_cases hside : ℓ.SOppSide S[m] S[m + 1]
          · have hcross : IsCrossingSegment S ℓ m := ⟨hm1, Or.inl hside⟩
            obtain ⟨s₀, hs₀_oo, hs₀_eq⟩ := hcases.2.2.2.1 hside
            have hJ : J_m = {s₀} := hs₀_eq
            rw [ite_eq_left hcross, Finset.card_insert_of_notMem (by simp), hJ]
            exact ⟨(connectedComponentsUnionSingletonEquiv hLm_le hs₀_oo.1).trans
              ((Equiv.sumCongr e_prev (Equiv.refl _)).trans finSumFinEquiv)⟩
          · have hncross : ¬ IsCrossingSegment S ℓ m := by
              rw [isCrossingSegment_iff]; rintro ⟨_, h1 | ⟨hm0, _⟩ | ⟨_, h3⟩⟩
              · exact hside h1
              · omega
              · exact hSm1 h3
            have hJ : J_m = ∅ := hcases.2.2.2.2 ⟨hSm, hSm1, hside⟩
            rw [ite_eq_right hncross, hJ, union_empty]
            exact ⟨e_prev⟩

private lemma curveLinePreimage_equiv_fin {S : List ℂ} (hS : 2 ≤ S.length)
    {t : Fin S.length → ℝ} (ht : StrictMono t) (ht0 : t ⟨0, by omega⟩ = 0)
    (ht1 : t ⟨S.length - 1, by omega⟩ = 1) (ℓ : PlanarLine) :
    Nonempty (ConnectedComponents (curveLinePreimage S t ℓ) ≃ Fin (vfLine S ℓ)) := by
  classical
  obtain ⟨e⟩ := prefix_preimage_equiv_fin ht ℓ (S.length - 1) (by omega) (by omega)
  have hset :
      {s ∈ Set.Icc (t ⟨0, by omega⟩) (t ⟨S.length - 1, by omega⟩) |
          piecewiseLinearCurve S t s ∈ ℓ} = curveLinePreimage S t ℓ := by
    rw [curveLinePreimage_def, ht0, ht1]
  have hcard :
      ((Finset.range (S.length - 1)).filter fun j ↦ IsCrossingSegment S ℓ j).card =
        vfLine S ℓ := (vfLine_eq_card_range_filter hS ℓ).symm
  rw [hset] at e
  exact ⟨e.trans (finCongr hcard)⟩

/-- For any point list `S : List ℂ` with `2 ≤ S.length`, any strictly increasing knot family
`t : Fin S.length → ℝ` with `t 0 = 0` and `t (S.length - 1) = 1`, and any planar line `ℓ`, the
connected components of `curveLinePreimage S t ℓ` form a finite type. -/
theorem finite_connectedComponents_curveLinePreimage {S : List ℂ} (hS : 2 ≤ S.length)
    {t : Fin S.length → ℝ} (ht : StrictMono t) (ht0 : t ⟨0, by omega⟩ = 0)
    (ht1 : t ⟨S.length - 1, by omega⟩ = 1) (ℓ : PlanarLine) :
    Finite (ConnectedComponents (curveLinePreimage S t ℓ)) := by
  obtain ⟨e⟩ := curveLinePreimage_equiv_fin hS ht ht0 ht1 ℓ
  exact Finite.of_equiv _ e.symm

/-- For any point list `S : List ℂ` of length at least `2` parameterized on `[0, 1]` by a strictly
increasing knot family `t` with `t 0 = 0` and `t (S.length - 1) = 1`, `vfLine S ℓ` equals the
number of connected components of the preimage
$L(S, \ell) = \{s \in [0, 1] \mid \gamma_S(s) \in \ell\}$. -/
theorem vfLine_eq_card_connectedComponents {S : List ℂ} (hS : 2 ≤ S.length)
    {t : Fin S.length → ℝ} (ht : StrictMono t) (ht0 : t ⟨0, by omega⟩ = 0)
    (ht1 : t ⟨S.length - 1, by omega⟩ = 1) (ℓ : PlanarLine) :
    vfLine S ℓ = Nat.card (ConnectedComponents (curveLinePreimage S t ℓ)) := by
  obtain ⟨e⟩ := curveLinePreimage_equiv_fin hS ht ht0 ht1 ℓ
  rw [Nat.card_congr e, Nat.card_fin]

/-! ### Generic comparison helpers for `vfLine` and `vf` -/

private lemma vf_le_vf_of_forall_vfLine_le {S₁ S₂ : List ℂ}
    (h : ∀ ℓ : PlanarLine, vfLine S₁ ℓ ≤ vfLine S₂ ℓ) : vf S₁ ≤ vf S₂ := by
  obtain ⟨ℓ, hℓ⟩ := exists_vfLine_eq_vf S₁
  exact hℓ ▸ (h ℓ).trans (vfLine_le_vf S₂ ℓ)

private lemma vf_eq_vf_of_forall_vfLine_eq {S₁ S₂ : List ℂ}
    (h : ∀ ℓ : PlanarLine, vfLine S₁ ℓ = vfLine S₂ ℓ) : vf S₁ = vf S₂ :=
  le_antisymm (vf_le_vf_of_forall_vfLine_le fun ℓ ↦ (h ℓ).le)
    (vf_le_vf_of_forall_vfLine_le fun ℓ ↦ (h ℓ).ge)

private lemma vfLine_map_congr_on_list {S : List ℂ} {f : ℂ → ℂ} {ℓ₁ ℓ₂ : PlanarLine}
    (hmem : ∀ z ∈ S, f z ∈ ℓ₂ ↔ z ∈ ℓ₁)
    (hopp : ∀ x ∈ S, ∀ y ∈ S, ℓ₂.SOppSide (f x) (f y) ↔ ℓ₁.SOppSide x y) :
    vfLine (S.map f) ℓ₂ = vfLine S ℓ₁ := by
  classical
  rcases S with _ | ⟨x₀, _ | ⟨x₁, rest⟩⟩
  · simp
  · simp only [List.map_cons, List.map_nil, vfLine_singleton]
    by_cases hx : x₀ ∈ ℓ₁
    · simp [hx, (hmem x₀ (by simp)).mpr hx]
    · simp [hx, (hmem x₀ (by simp)).not.mpr hx]
  · set S' := x₀ :: x₁ :: rest
    rw [vfLine_eq_card_range_filter (by simp [S']), vfLine_eq_card_range_filter (by simp [S']),
      List.length_map]
    congr 1; ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    refine and_congr_right fun hj ↦ ?_
    have hj1 : j + 1 < S'.length := by omega
    have hmem_j : S'[j] ∈ S' := List.getElem_mem _
    have hmem_j1 : S'[j + 1] ∈ S' := List.getElem_mem _
    rw [isCrossingSegment_iff, isCrossingSegment_iff]
    simp only [List.length_map, List.getElem_map]
    exact ⟨fun ⟨_, h⟩ ↦ ⟨hj1, by
        rcases h with h1 | h2 | h3
        · exact Or.inl ((hopp _ hmem_j _ hmem_j1).mp h1)
        · exact Or.inr (Or.inl ⟨h2.1, (hmem _ hmem_j).mp h2.2⟩)
        · exact Or.inr (Or.inr ⟨(hmem _ hmem_j).not.mp h3.1, (hmem _ hmem_j1).mp h3.2⟩)⟩,
      fun ⟨_, h⟩ ↦ ⟨by simpa using hj1, by
        rcases h with h1 | h2 | h3
        · exact Or.inl ((hopp _ hmem_j _ hmem_j1).mpr h1)
        · exact Or.inr (Or.inl ⟨h2.1, (hmem _ hmem_j).mpr h2.2⟩)
        · exact Or.inr (Or.inr ⟨(hmem _ hmem_j).not.mpr h3.1, (hmem _ hmem_j1).mpr h3.2⟩)⟩⟩

/-! ### Collinear and real-axis reductions -/

/-- If every point of a list `S : List ℂ` lies on a planar line `ℓ`, then `vfLine S ℓ ≤ 1`. -/
theorem vfLine_le_one_of_forall_mem {S : List ℂ} {ℓ : PlanarLine} (hS : ∀ z ∈ S, z ∈ ℓ) :
    vfLine S ℓ ≤ 1 := by
  classical
  rcases S with _ | ⟨x₀, _ | ⟨x₁, rest⟩⟩
  · simp
  · rw [vfLine_singleton]; split_ifs <;> omega
  · set S' := x₀ :: x₁ :: rest
    rw [vfLine_eq_card_range_filter (by simp [S'])]
    have hsub : ((Finset.range (S'.length - 1)).filter fun j ↦ IsCrossingSegment S' ℓ j) ⊆ {0} := by
      intro j hj
      rw [Finset.mem_filter, isCrossingSegment_iff] at hj
      obtain ⟨_, _, h1 | ⟨hj0, _⟩ | ⟨hnot, _⟩⟩ := hj
      · exact absurd (hS _ (List.getElem_mem _)) h1.left_notMem
      · exact Finset.mem_singleton.mpr hj0
      · exact absurd (hS _ (List.getElem_mem _)) hnot
    exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton 0)

private lemma vfLine_eq_zero_of_forall_notMem_and_not_sOppSide {S : List ℂ} {ℓ : PlanarLine}
    (hmem : ∀ z ∈ S, z ∉ ℓ) (hopp : ∀ x ∈ S, ∀ y ∈ S, ¬ ℓ.SOppSide x y) :
    vfLine S ℓ = 0 := by
  classical
  rcases S with _ | ⟨x₀, _ | ⟨x₁, rest⟩⟩
  · simp
  · rw [vfLine_singleton, ite_eq_right (hmem x₀ (by simp))]
  · set S' := x₀ :: x₁ :: rest
    rw [vfLine_eq_card_range_filter (by simp [S']), Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _
    rw [isCrossingSegment_iff]
    rintro ⟨_, h1 | ⟨_, h2⟩ | ⟨_, h3⟩⟩
    · exact hopp _ (List.getElem_mem _) _ (List.getElem_mem _) h1
    · exact hmem _ (List.getElem_mem _) h2
    · exact hmem _ (List.getElem_mem _) h3

/-- If every point of `S : List ℂ` has zero imaginary part, then `vfLine S` on any horizontal line
`PlanarLine.horizontal y` is at most `1`. -/
theorem vfLine_horizontal_le_one_of_im_eq_zero {S : List ℂ} (hS : ∀ z ∈ S, z.im = 0) (y : ℝ) :
    vfLine S (PlanarLine.horizontal y) ≤ 1 := by
  by_cases hy : y = 0
  · subst hy
    exact vfLine_le_one_of_forall_mem fun z hz ↦ PlanarLine.mem_horizontal.mpr (hS z hz)
  · have hzero : vfLine S (PlanarLine.horizontal y) = 0 := by
      refine vfLine_eq_zero_of_forall_notMem_and_not_sOppSide (fun z hz ↦ ?_) (fun x hx z hz ↦ ?_)
      · rw [PlanarLine.mem_horizontal, hS z hz]; exact Ne.symm hy
      · rw [PlanarLine.horizontal_sOppSide_iff, hS x hx, hS z hz]
        have hsq : 0 < y ^ 2 := sq_pos_of_ne_zero hy
        nlinarith
    omega

/-- If every point of `S : List ℂ` lies on the real axis (`z.im = 0`), then for any planar line
`ℓ`, either `vfLine S ℓ ≤ 1` or `vfLine S ℓ` coincides with `vfLine S (PlanarLine.vertical r)` for
some `r : ℝ`. -/
theorem vfLine_le_one_or_exists_vertical_of_im_eq_zero {S : List ℂ}
    (hS : ∀ z ∈ S, z.im = 0) (ℓ : PlanarLine) :
    vfLine S ℓ ≤ 1 ∨ ∃ r : ℝ, vfLine S ℓ = vfLine S (PlanarLine.vertical r) := by
  obtain ⟨u, _, c, hmem, hopp⟩ := ℓ.exists_unit_normal
  have hinner : ∀ z ∈ S, inner ℝ u z = u.re * z.re := fun z hz ↦ by
    simp [Complex.inner, hS z hz]; ring
  by_cases hure : u.re = 0
  · left
    by_cases hc : c = 0
    · exact vfLine_le_one_of_forall_mem fun z hz ↦ by
        rw [hmem, hinner z hz, hure, zero_mul, hc]
    · have hzero : vfLine S ℓ = 0 := by
        refine vfLine_eq_zero_of_forall_notMem_and_not_sOppSide (fun z hz ↦ ?_)
          (fun x hx y hy ↦ ?_)
        · rw [hmem, hinner z hz, hure, zero_mul]; exact Ne.symm hc
        · rw [hopp, hinner x hx, hinner y hy, hure, zero_mul, zero_mul]
          have hsq : 0 < c ^ 2 := sq_pos_of_ne_zero hc
          nlinarith
      omega
  · right
    let r : ℝ := c / u.re
    refine ⟨r, ?_⟩
    have hid := vfLine_map_congr_on_list (S := S) (f := id) (ℓ₁ := PlanarLine.vertical r) (ℓ₂ := ℓ)
      (fun z hz ↦ by
        rw [id_eq, hmem, hinner z hz, PlanarLine.mem_vertical]
        dsimp [r]
        exact ⟨fun h ↦ by field_simp at h ⊢; linarith, fun h ↦ by rw [h]; field_simp⟩)
      (fun x hx y hy ↦ by
        rw [id_eq, id_eq, hopp, hinner x hx, hinner y hy, PlanarLine.vertical_sOppSide_iff]
        have hsq : 0 < u.re ^ 2 := sq_pos_of_ne_zero hure
        have hrel : (u.re * x.re - c) * (u.re * y.re - c) =
            u.re ^ 2 * ((x.re - r) * (y.re - r)) := by dsimp [r]; field_simp
        rw [hrel]
        exact ⟨fun h ↦ neg_of_mul_neg_right h hsq.le, fun h ↦ mul_neg_of_pos_of_neg hsq h⟩)
    simpa using hid

/-- For every nonempty list `S : List ℂ` contained in the real axis (`z.im = 0`), the variation
factor `vf S` is attained on a vertical line `PlanarLine.vertical r`. -/
theorem exists_vertical_vfLine_eq_vf_of_im_eq_zero {S : List ℂ} (hne : S ≠ [])
    (hS : ∀ z ∈ S, z.im = 0) :
    ∃ r : ℝ, vfLine S (PlanarLine.vertical r) = vf S := by
  classical
  obtain ⟨ℓ, hℓ⟩ := exists_vfLine_eq_vf S
  rcases vfLine_le_one_or_exists_vertical_of_im_eq_zero hS ℓ with hle1 | ⟨r, hr⟩
  · have hvf1 : vf S = 1 := le_antisymm (hℓ ▸ hle1) (one_le_vf_of_ne_nil hne)
    rcases S with _ | ⟨x₀, rest⟩
    · exact absurd rfl hne
    · refine ⟨x₀.re, le_antisymm (vfLine_le_vf (x₀ :: rest) _) ?_⟩
      rw [hvf1]
      rcases rest with _ | ⟨x₁, rest'⟩
      · rw [vfLine_singleton, ite_eq_left (by simp)]
      · set S' := x₀ :: x₁ :: rest'
        rw [vfLine_eq_card_range_filter (by simp [S'])]
        exact Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr
          ⟨by simp [S'], ⟨by simp [S'], Or.inr (Or.inl ⟨rfl, by simp [S']⟩)⟩⟩⟩
  · exact ⟨r, hr.symm.trans hℓ⟩

/-! ### Orthogonal projection bound -/

/-- Orthogonal projection of a finite list `S : List ℂ` onto any planar line `ℓ` does not increase
its variation factor: `vf (projList S ℓ) ≤ vf S`. -/
theorem vf_projList_le (S : List ℂ) (ℓ : PlanarLine) :
    vf (projList S ℓ) ≤ vf S := by
  rcases S with _ | ⟨x₀, rest⟩
  · simp
  · set S' := x₀ :: rest
    obtain ⟨ϕ, _, hproj_ϕ⟩ := ℓ.exists_affineEquiv_realAxis
    have hlist_map : (projList S' ℓ).map ϕ = projList (S'.map ϕ) PlanarLine.realAxis := by
      rw [projList_def, projList_def, List.map_map, List.map_map]
      exact List.map_congr_left fun z _ ↦ hproj_ϕ z
    set T := S'.map ϕ
    let T_real := projList T PlanarLine.realAxis
    have hT_ne : T_real ≠ [] := by simp [T_real, T, S', projList_def]
    have hT_im : ∀ w ∈ T_real, w.im = 0 := by
      intro w hw
      rw [show T_real = T.map PlanarLine.realAxis.proj from projList_def T _, List.mem_map] at hw
      obtain ⟨z, _, rfl⟩ := hw; simp
    obtain ⟨r, hr⟩ := exists_vertical_vfLine_eq_vf_of_im_eq_zero hT_ne hT_im
    have hveq : vfLine T_real (PlanarLine.vertical r) = vfLine T (PlanarLine.vertical r) := by
      rw [show T_real = T.map PlanarLine.realAxis.proj from projList_def T _]
      exact vfLine_map_congr_on_list (fun z _ ↦ by simp)
        (fun x _ y _ ↦ by
          rw [PlanarLine.realAxis_proj, PlanarLine.realAxis_proj,
            PlanarLine.vertical_sOppSide_iff, PlanarLine.vertical_sOppSide_iff]
          simp)
    calc vf (projList S' ℓ)
        = vf ((projList S' ℓ).map ϕ) := (vf_map ϕ _).symm
      _ = vf T_real := by rw [hlist_map]
      _ = vfLine T_real (PlanarLine.vertical r) := hr.symm
      _ = vfLine T (PlanarLine.vertical r) := hveq
      _ ≤ vf T := vfLine_le_vf T _
      _ = vf S' := vf_map ϕ S'

/-! ### Reversal invariance -/

/-- Reversing the order of a finite point list `S : List ℂ` leaves `vfLine S ℓ` unchanged for
every planar line `ℓ`. -/
@[simp]
theorem vfLine_reverse (S : List ℂ) (ℓ : PlanarLine) :
    vfLine S.reverse ℓ = vfLine S ℓ := by
  rcases S with _ | ⟨x₀, _ | ⟨x₁, rest⟩⟩
  · simp
  · simp
  · set S₀ := x₀ :: x₁ :: rest
    have hS : 2 ≤ S₀.length := by simp [S₀]
    have hSrev : 2 ≤ S₀.reverse.length := by simpa using hS
    let n : ℕ := S₀.length - 1
    have hn_pos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by dsimp [n]; omega)
    let t : Fin S₀.length → ℝ := fun i ↦ (i.val : ℝ) / (n : ℝ)
    let t' : Fin S₀.reverse.length → ℝ := fun i ↦ (i.val : ℝ) / (n : ℝ)
    have ht : StrictMono t := fun i j hij ↦
      div_lt_div_of_pos_right (by exact_mod_cast (Fin.lt_def.mp hij)) hn_pos
    have ht' : StrictMono t' := fun i j hij ↦
      div_lt_div_of_pos_right (by exact_mod_cast (Fin.lt_def.mp hij)) hn_pos
    have ht0 : t ⟨0, by omega⟩ = 0 := by simp [t]
    have ht'0 : t' ⟨0, by omega⟩ = 0 := by simp [t']
    have ht1 : t ⟨S₀.length - 1, by omega⟩ = 1 := div_self hn_pos.ne'
    have ht'1 : t' ⟨S₀.reverse.length - 1, by omega⟩ = 1 := by
      change ((S₀.reverse.length - 1 : ℕ) : ℝ) / (n : ℝ) = 1
      rw [List.length_reverse]; exact div_self hn_pos.ne'
    have hcurve : ∀ s ∈ Set.Icc (0 : ℝ) 1,
        piecewiseLinearCurve S₀.reverse t' (1 - s) = piecewiseLinearCurve S₀ t s := by
      intro s hs
      let j : ℕ := min ⌊s * (n : ℝ)⌋₊ (n - 1)
      have hj_le : j ≤ n - 1 := Nat.min_le_right _ _
      have hj_lt : j + 1 < S₀.length := by dsimp [n] at hj_le; omega
      have hs_lo : t ⟨j, by omega⟩ ≤ s := by
        dsimp [t]; rw [div_le_iff₀ hn_pos]
        exact (show (j : ℝ) ≤ ⌊s * (n : ℝ)⌋₊ by exact_mod_cast Nat.min_le_left _ _).trans
          (Nat.floor_le (mul_nonneg hs.1 hn_pos.le))
      have hs_hi : s ≤ t ⟨j + 1, hj_lt⟩ := by
        dsimp [t]; rw [le_div_iff₀ hn_pos]
        by_cases hcase : ⌊s * (n : ℝ)⌋₊ ≤ n - 1
        · rw [show j = ⌊s * (n : ℝ)⌋₊ from Nat.min_eq_left hcase, Nat.cast_add, Nat.cast_one]
          exact (Nat.lt_floor_add_one _).le
        · have hj1eq : j + 1 = n := by have := Nat.min_eq_right (by omega : n - 1 ≤ ⌊s * n⌋₊); omega
          rw [hj1eq]; nlinarith [hs.2]
      let j' : ℕ := n - 1 - j
      have hj'_lt : j' + 1 < S₀.reverse.length := by
        rw [List.length_reverse]; dsimp [n] at hj_le ⊢; omega
      have ht'_lo : t' ⟨j', by omega⟩ = 1 - t ⟨j + 1, hj_lt⟩ := by
        have h1 : (j' : ℝ) + ((j + 1 : ℕ) : ℝ) = (n : ℝ) := by
          exact_mod_cast (by omega : j' + (j + 1) = n)
        dsimp [t', t]
        rw [show (j' : ℝ) = n - ((j + 1 : ℕ) : ℝ) by linarith, sub_div, div_self hn_pos.ne']
      have ht'_hi : t' ⟨j' + 1, hj'_lt⟩ = 1 - t ⟨j, by omega⟩ := by
        have h1 : ((j' + 1 : ℕ) : ℝ) + (j : ℝ) = (n : ℝ) := by
          exact_mod_cast (by omega : (j' + 1) + j = n)
        dsimp [t', t]
        rw [show ((j' + 1 : ℕ) : ℝ) = n - (j : ℝ) by linarith, sub_div, div_self hn_pos.ne']
      rw [piecewiseLinearCurve_apply_of_mem_Icc ht' hj'_lt ⟨by linarith, by linarith⟩,
        piecewiseLinearCurve_apply_of_mem_Icc ht hj_lt ⟨hs_lo, hs_hi⟩]
      have hget0 : S₀.reverse[j'] = S₀[j + 1] := by
        rw [List.getElem_reverse]; exact getElem_congr_idx (by dsimp [j', n]; omega)
      have hget1 : S₀.reverse[j' + 1] = S₀[j] := by
        rw [List.getElem_reverse]; exact getElem_congr_idx (by dsimp [j', n]; omega)
      have hparam :
          ((1 - s) - t' ⟨j', by omega⟩) / (t' ⟨j' + 1, hj'_lt⟩ - t' ⟨j', by omega⟩) =
            1 - (s - t ⟨j, by omega⟩) / (t ⟨j + 1, hj_lt⟩ - t ⟨j, by omega⟩) := by
        rw [ht'_lo, ht'_hi]
        have hlt := ht (show (⟨j, by omega⟩ : Fin S₀.length) < ⟨j + 1, hj_lt⟩ by simp [Fin.lt_def])
        have hden : t ⟨j + 1, hj_lt⟩ - t ⟨j, by omega⟩ ≠ 0 := by linarith
        rw [show (1 - t ⟨j, by omega⟩) - (1 - t ⟨j + 1, hj_lt⟩) =
          t ⟨j + 1, hj_lt⟩ - t ⟨j, by omega⟩ by ring]
        field_simp; ring
      rw [hget0, hget1, hparam, AffineMap.lineMap_apply_one_sub]
    have hflip : ∀ s : ℝ, s ∈ curveLinePreimage S₀.reverse t' ℓ →
        1 - s ∈ curveLinePreimage S₀ t ℓ := fun s hs ↦ by
      have hx := mem_curveLinePreimage.mp hs
      refine mem_curveLinePreimage.mpr ⟨⟨by linarith [hx.1.2], by linarith [hx.1.1]⟩, ?_⟩
      rw [← hcurve (1 - s) ⟨by linarith [hx.1.2], by linarith [hx.1.1]⟩, sub_sub_cancel]
      exact hx.2
    have hflip' : ∀ s : ℝ, s ∈ curveLinePreimage S₀ t ℓ →
        1 - s ∈ curveLinePreimage S₀.reverse t' ℓ := fun s hs ↦ by
      have hx := mem_curveLinePreimage.mp hs
      exact mem_curveLinePreimage.mpr ⟨⟨by linarith [hx.1.2], by linarith [hx.1.1]⟩,
        by rw [hcurve s hx.1]; exact hx.2⟩
    let f_to : curveLinePreimage S₀.reverse t' ℓ → curveLinePreimage S₀ t ℓ :=
      fun x ↦ ⟨1 - x.1, hflip x.1 x.2⟩
    let f_inv : curveLinePreimage S₀ t ℓ → curveLinePreimage S₀.reverse t' ℓ :=
      fun x ↦ ⟨1 - x.1, hflip' x.1 x.2⟩
    let homeo : curveLinePreimage S₀.reverse t' ℓ ≃ₜ curveLinePreimage S₀ t ℓ :=
      { toFun := f_to
        invFun := f_inv
        left_inv := fun x ↦ Subtype.ext (sub_sub_cancel 1 x.1)
        right_inv := fun x ↦ Subtype.ext (sub_sub_cancel 1 x.1)
        continuous_toFun :=
          (continuous_const.sub continuous_subtype_val).subtype_mk fun x ↦ hflip x.1 x.2
        continuous_invFun :=
          (continuous_const.sub continuous_subtype_val).subtype_mk fun x ↦ hflip' x.1 x.2 }
    rw [vfLine_eq_card_connectedComponents hSrev ht' ht'0 ht'1 ℓ,
      vfLine_eq_card_connectedComponents hS ht ht0 ht1 ℓ]
    exact Nat.card_congr (connectedComponentsCongr homeo)

/-- Reversing the order of a finite point list `S : List ℂ` leaves its global variation factor
`vf S` unchanged. -/
@[simp]
theorem vf_reverse (S : List ℂ) : vf S.reverse = vf S :=
  vf_eq_vf_of_forall_vfLine_eq (vfLine_reverse S)

/-! ### Insertion monotonicity, sublist monotonicity, segment subdivision, and duplicate removal -/

private def SegCross (isZero : Bool) (ℓ : PlanarLine) (x y : ℂ) : Prop :=
  ℓ.SOppSide x y ∨ (isZero = true ∧ x ∈ ℓ) ∨ (x ∉ ℓ ∧ y ∈ ℓ)

private def segCrossNat (isZero : Bool) (ℓ : PlanarLine) (x y : ℂ) : ℕ := by
  classical
  exact if SegCross isZero ℓ x y then 1 else 0

private lemma isCrossingSegment_iff_segCross {S : List ℂ} {ℓ : PlanarLine} {j : ℕ}
    (hj : j + 1 < S.length) :
    IsCrossingSegment S ℓ j ↔ SegCross (decide (j = 0)) ℓ S[j] S[j + 1] := by
  rw [isCrossingSegment_iff, SegCross, decide_eq_true_eq]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hj, h⟩⟩

private lemma getElem_append_head (L₁ L₂ : List ℂ) (x : ℂ)
    (h : L₁.length < (L₁ ++ x :: L₂).length) :
    (L₁ ++ x :: L₂)[L₁.length]'h = x := by simp

private lemma getElem_append_second (L₁ L₂ : List ℂ) (x y : ℂ)
    (h : L₁.length + 1 < (L₁ ++ x :: y :: L₂).length) :
    (L₁ ++ x :: y :: L₂)[L₁.length + 1]'h = y := by
  have heq : L₁ ++ x :: y :: L₂ = (L₁ ++ [x]) ++ y :: L₂ := by simp
  conv_lhs => rw [getElem_congr_coll heq]
  simp

private lemma getElem_append_third (L₁ L₂ : List ℂ) (x y z : ℂ)
    (h : L₁.length + 2 < (L₁ ++ x :: y :: z :: L₂).length) :
    (L₁ ++ x :: y :: z :: L₂)[L₁.length + 2]'h = z := by
  have heq : L₁ ++ x :: y :: z :: L₂ = (L₁ ++ [x, y]) ++ z :: L₂ := by simp
  conv_lhs => rw [getElem_congr_coll heq]
  simp

private lemma vfLine_subdivide_balance (L₁ L₂ : List ℂ) (a w b : ℂ) (ℓ : PlanarLine) :
    vfLine (L₁ ++ a :: w :: b :: L₂) ℓ + segCrossNat (decide (L₁.length = 0)) ℓ a b =
      vfLine (L₁ ++ a :: b :: L₂) ℓ +
        segCrossNat (decide (L₁.length = 0)) ℓ a w + segCrossNat false ℓ w b := by
  classical
  set S := L₁ ++ a :: b :: L₂
  set S' := L₁ ++ a :: w :: b :: L₂
  set m := L₁.length
  have hS_len : S.length = m + 2 + L₂.length := by simp [S, m]; omega
  have hS'_len : S'.length = m + 3 + L₂.length := by simp [S', m]; omega
  rw [vfLine_eq_card_range_filter (by omega) ℓ, vfLine_eq_card_range_filter (by omega) ℓ,
    Finset.card_filter, Finset.card_filter,
    show S.length - 1 = (m + 1) + L₂.length by omega,
    show S'.length - 1 = (m + 2) + L₂.length by omega]
  let f : ℕ → ℕ := fun j ↦ if IsCrossingSegment S ℓ j then 1 else 0
  let f' : ℕ → ℕ := fun j ↦ if IsCrossingSegment S' ℓ j then 1 else 0
  change (∑ j ∈ Finset.range ((m + 2) + L₂.length), f' j) + segCrossNat (decide (m = 0)) ℓ a b =
    (∑ j ∈ Finset.range ((m + 1) + L₂.length), f j) +
      segCrossNat (decide (m = 0)) ℓ a w + segCrossNat false ℓ w b
  rw [Finset.sum_range_add f' (m + 2) L₂.length, Finset.sum_range_add f (m + 1) L₂.length,
    show m + 2 = (m + 1) + 1 from rfl, Finset.sum_range_succ f' (m + 1),
    Finset.sum_range_succ f' m, Finset.sum_range_succ f m]
  have h_prefix : ∑ j ∈ Finset.range m, f' j = ∑ j ∈ Finset.range m, f j := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hU : S = (L₁ ++ [a]) ++ (b :: L₂) := by simp [S]
    have hU' : S' = (L₁ ++ [a]) ++ (w :: b :: L₂) := by simp [S']
    have hjU : j < (L₁ ++ [a]).length := by simp; omega
    have hj1U : j + 1 < (L₁ ++ [a]).length := by simp; omega
    have hget0 : S'[j]'(by omega) = S[j]'(by omega) := by
      conv_lhs => rw [getElem_congr_coll hU', List.getElem_append_left hjU]
      conv_rhs => rw [getElem_congr_coll hU, List.getElem_append_left hjU]
    have hget1 : S'[j + 1]'(by omega) = S[j + 1]'(by omega) := by
      conv_lhs => rw [getElem_congr_coll hU', List.getElem_append_left hj1U]
      conv_rhs => rw [getElem_congr_coll hU, List.getElem_append_left hj1U]
    dsimp only [f, f']
    rw [isCrossingSegment_iff_segCross (by omega), isCrossingSegment_iff_segCross (by omega),
      hget0, hget1]
  have h_fm : f m = segCrossNat (decide (m = 0)) ℓ a b := by
    dsimp only [f, segCrossNat]
    rw [isCrossingSegment_iff_segCross (by omega)]
    dsimp only [S, m]
    rw [getElem_append_head L₁ (b :: L₂) a (by simp),
      getElem_append_second L₁ L₂ a b (by simp)]
  have h_f'm : f' m = segCrossNat (decide (m = 0)) ℓ a w := by
    dsimp only [f', segCrossNat]
    rw [isCrossingSegment_iff_segCross (by omega)]
    dsimp only [S', m]
    rw [getElem_append_head L₁ (w :: b :: L₂) a (by simp),
      getElem_append_second L₁ (b :: L₂) a w (by simp)]
  have h_f'm1 : f' (m + 1) = segCrossNat false ℓ w b := by
    dsimp only [f', segCrossNat]
    rw [isCrossingSegment_iff_segCross (by omega), show decide (m + 1 = 0) = false by simp]
    dsimp only [S', m]
    rw [getElem_append_second L₁ (b :: L₂) a w (by simp),
      getElem_append_third L₁ L₂ a w b (by simp)]
  have h_suffix :
      ∑ k ∈ Finset.range L₂.length, f' (m + 2 + k) =
        ∑ k ∈ Finset.range L₂.length, f (m + 1 + k) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    have hT : S = (L₁ ++ [a]) ++ (b :: L₂) := by simp [S]
    have hT' : S' = (L₁ ++ [a, w]) ++ (b :: L₂) := by simp [S']
    have hget0 : S'[m + 2 + k]'(by omega) = S[m + 1 + k]'(by omega) := by
      have hle' : (L₁ ++ [a, w]).length ≤ m + 2 + k := by simp [m]
      have hle : (L₁ ++ [a]).length ≤ m + 1 + k := by simp [m]
      conv_lhs => rw [getElem_congr_coll hT', List.getElem_append_right hle']
      conv_rhs => rw [getElem_congr_coll hT, List.getElem_append_right hle]
      exact getElem_congr_idx (by simp [m])
    have hget1 : S'[(m + 2 + k) + 1]'(by omega) = S[(m + 1 + k) + 1]'(by omega) := by
      have hle' : (L₁ ++ [a, w]).length ≤ (m + 2 + k) + 1 := by simp [m]; omega
      have hle : (L₁ ++ [a]).length ≤ (m + 1 + k) + 1 := by simp [m]; omega
      conv_lhs => rw [getElem_congr_coll hT', List.getElem_append_right hle']
      conv_rhs => rw [getElem_congr_coll hT, List.getElem_append_right hle]
      exact getElem_congr_idx (by simp [m]; omega)
    dsimp only [f, f']
    rw [isCrossingSegment_iff_segCross (by omega), isCrossingSegment_iff_segCross (by omega),
      show decide (m + 2 + k = 0) = false by simp,
      show decide (m + 1 + k = 0) = false by simp, hget0, hget1]
  rw [h_prefix, h_fm, h_f'm, h_f'm1, h_suffix]
  omega

private lemma segCross_imp_or (isZero : Bool) (ℓ : PlanarLine) (a w b : ℂ) :
    SegCross isZero ℓ a b → SegCross isZero ℓ a w ∨ SegCross false ℓ w b := by
  obtain ⟨u, _, c, hmem, hopp⟩ := ℓ.exists_unit_normal
  rintro (hside | ⟨hz, ha⟩ | ⟨hna, hb⟩)
  · by_cases hw : w ∈ ℓ
    · exact Or.inl (Or.inr (Or.inr ⟨hside.left_notMem, hw⟩))
    · have hprod : (inner ℝ u a - c) * (inner ℝ u b - c) < 0 := (hopp a b).mp hside
      have hwnz : inner ℝ u w - c ≠ 0 := sub_ne_zero.mpr ((hmem w).not.mp hw)
      have hsq : 0 < (inner ℝ u w - c) ^ 2 := sq_pos_of_ne_zero hwnz
      have hid : ((inner ℝ u a - c) * (inner ℝ u w - c)) *
          ((inner ℝ u w - c) * (inner ℝ u b - c)) =
          (inner ℝ u w - c) ^ 2 * ((inner ℝ u a - c) * (inner ℝ u b - c)) := by ring
      by_cases haw_neg : (inner ℝ u a - c) * (inner ℝ u w - c) < 0
      · exact Or.inl (Or.inl ((hopp a w).mpr haw_neg))
      · exact Or.inr (Or.inl ((hopp w b).mpr (by nlinarith)))
  · exact Or.inl (Or.inr (Or.inl ⟨hz, ha⟩))
  · by_cases hw : w ∈ ℓ
    · exact Or.inl (Or.inr (Or.inr ⟨hna, hw⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hw, hb⟩))

private lemma segCrossNat_le_split (isZero : Bool) (ℓ : PlanarLine) (a w b : ℂ) :
    segCrossNat isZero ℓ a b ≤ segCrossNat isZero ℓ a w + segCrossNat false ℓ w b := by
  classical
  dsimp only [segCrossNat]
  by_cases hab : SegCross isZero ℓ a b
  · rcases segCross_imp_or isZero ℓ a w b hab with haw | hwb
    · simp [hab, haw]
    · simp [hab, hwb]
  · simp [hab]

private lemma segCrossNat_eq_split_of_mem_segment (isZero : Bool) (ℓ : PlanarLine)
    {a w b : ℂ} (hw : w ∈ segment ℝ a b) :
    segCrossNat isZero ℓ a b = segCrossNat isZero ℓ a w + segCrossNat false ℓ w b := by
  classical
  apply le_antisymm (segCrossNat_le_split isZero ℓ a w b)
  rw [segment_eq_image] at hw
  obtain ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩ := hw
  obtain ⟨u, _, c, hmem, hopp⟩ := ℓ.exists_unit_normal
  let φ : ℂ → ℝ := fun z ↦ inner ℝ u z - c
  let w₀ : ℂ := (1 - θ) • a + θ • b
  have hφ_mem : ∀ z : ℂ, z ∈ ℓ ↔ φ z = 0 := fun z ↦ by rw [hmem, sub_eq_zero]
  have hφ_w : φ w₀ = (1 - θ) * φ a + θ * φ b := by simp [φ, w₀, Complex.inner]; ring
  have haw_imp : SegCross isZero ℓ a w₀ → SegCross isZero ℓ a b := by
    rintro (hside | ⟨hz, ha⟩ | ⟨hna, hw_mem⟩)
    · have haw_neg : φ a * φ w₀ < 0 := (hopp a w₀).mp hside
      have ha_ne : φ a ≠ 0 := fun h ↦ by rw [h, zero_mul] at haw_neg; exact lt_irrefl 0 haw_neg
      have hna : a ∉ ℓ := (hφ_mem a).not.mpr ha_ne
      have hsq : 0 < φ a ^ 2 := sq_pos_of_ne_zero ha_ne
      have hθ_pos : 0 < θ := by
        by_contra hle; rw [hφ_w, show θ = 0 by linarith] at haw_neg; nlinarith
      by_cases hb_mem : b ∈ ℓ
      · exact Or.inr (Or.inr ⟨hna, hb_mem⟩)
      · have hrel : φ a * φ w₀ = (1 - θ) * φ a ^ 2 + θ * (φ a * φ b) := by rw [hφ_w]; ring
        have hle : θ * (φ a * φ b) < 0 := by nlinarith
        exact Or.inl ((hopp a b).mpr (neg_of_mul_neg_right hle hθ_pos.le))
    · exact Or.inr (Or.inl ⟨hz, ha⟩)
    · have ha_ne : φ a ≠ 0 := (hφ_mem a).not.mp hna
      have hw_zero : φ w₀ = 0 := (hφ_mem w₀).mp hw_mem
      have hsq : 0 < φ a ^ 2 := sq_pos_of_ne_zero ha_ne
      have hθ_pos : 0 < θ := by
        by_contra hle
        rw [hφ_w, show θ = 0 by linarith] at hw_zero
        exact ha_ne (by linarith)
      by_cases hb_mem : b ∈ ℓ
      · exact Or.inr (Or.inr ⟨hna, hb_mem⟩)
      · have hb_ne : φ b ≠ 0 := (hφ_mem b).not.mp hb_mem
        rcases eq_or_lt_of_le hθ1 with rfl | hθ_lt1
        · rw [hφ_w] at hw_zero; exact absurd (by linarith : φ b = 0) hb_ne
        · have hrel : 0 = (1 - θ) * φ a ^ 2 + θ * (φ a * φ b) := by
            calc (0 : ℝ) = φ a * φ w₀ := by rw [hw_zero, mul_zero]
              _ = (1 - θ) * φ a ^ 2 + θ * (φ a * φ b) := by rw [hφ_w]; ring
          have hneg : θ * (φ a * φ b) < 0 := by nlinarith
          exact Or.inl ((hopp a b).mpr (neg_of_mul_neg_right hneg hθ_pos.le))
  have hwb_imp : SegCross false ℓ w₀ b → ¬ SegCross isZero ℓ a w₀ ∧ SegCross isZero ℓ a b := by
    intro hwb
    have hw_and_le : φ w₀ ≠ 0 ∧ φ w₀ * φ b ≤ 0 := by
      rcases hwb with hside | ⟨hz, _⟩ | ⟨hnw, hb_mem⟩
      · have hneg : φ w₀ * φ b < 0 := (hopp w₀ b).mp hside
        exact ⟨fun h ↦ by rw [h, zero_mul] at hneg; exact lt_irrefl 0 hneg, hneg.le⟩
      · cases hz
      · exact ⟨(hφ_mem w₀).not.mp hnw, by rw [(hφ_mem b).mp hb_mem, mul_zero]⟩
    obtain ⟨hw_ne, hwb_le⟩ := hw_and_le
    have hw_sq : 0 < φ w₀ ^ 2 := sq_pos_of_ne_zero hw_ne
    have hrel_w : φ w₀ ^ 2 = (1 - θ) * (φ a * φ w₀) + θ * (φ w₀ * φ b) := by
      calc φ w₀ ^ 2 = ((1 - θ) * φ a + θ * φ b) * φ w₀ := by rw [sq, ← hφ_w]
        _ = (1 - θ) * (φ a * φ w₀) + θ * (φ w₀ * φ b) := by ring
    have haw_pos : 0 < φ a * φ w₀ := by
      have hpos : 0 < (1 - θ) * (φ a * φ w₀) := by nlinarith
      have h1θ_pos : 0 < 1 - θ := by
        by_contra hle; rw [show 1 - θ = 0 by linarith, zero_mul] at hpos; exact lt_irrefl 0 hpos
      exact pos_of_mul_pos_right hpos h1θ_pos.le
    have ha_ne : φ a ≠ 0 := fun h ↦ by rw [h, zero_mul] at haw_pos; exact lt_irrefl 0 haw_pos
    have hna : a ∉ ℓ := (hφ_mem a).not.mpr ha_ne
    have hnw : w₀ ∉ ℓ := (hφ_mem w₀).not.mpr hw_ne
    have hnot_aw : ¬ SegCross isZero ℓ a w₀ := by
      rintro (hside | ⟨_, ha_mem⟩ | ⟨_, hw_mem⟩)
      · linarith [(hopp a w₀).mp hside]
      · exact hna ha_mem
      · exact hnw hw_mem
    refine ⟨hnot_aw, ?_⟩
    by_cases hb_mem : b ∈ ℓ
    · exact Or.inr (Or.inr ⟨hna, hb_mem⟩)
    · have hwb_neg : φ w₀ * φ b < 0 :=
        lt_of_le_of_ne hwb_le (mul_ne_zero hw_ne ((hφ_mem b).not.mp hb_mem))
      have hprod : (φ a * φ w₀) * (φ w₀ * φ b) = φ w₀ ^ 2 * (φ a * φ b) := by ring
      have hneg : φ w₀ ^ 2 * (φ a * φ b) < 0 := by nlinarith
      exact Or.inl ((hopp a b).mpr (neg_of_mul_neg_right hneg hw_sq.le))
  change segCrossNat isZero ℓ a w₀ + segCrossNat false ℓ w₀ b ≤ segCrossNat isZero ℓ a b
  dsimp only [segCrossNat]
  by_cases haw : SegCross isZero ℓ a w₀ <;> by_cases hwb : SegCross false ℓ w₀ b
  · exact absurd haw (hwb_imp hwb).1
  · simp [haw, hwb, haw_imp haw]
  · simp [haw, hwb, (hwb_imp hwb).2]
  · simp [haw, hwb]

private lemma vfLine_le_cons (S : List ℂ) (w : ℂ) (ℓ : PlanarLine) :
    vfLine S ℓ ≤ vfLine (w :: S) ℓ := by
  classical
  rcases S with _ | ⟨x₀, _ | ⟨x₁, rest⟩⟩
  · simp
  · rw [vfLine_singleton]
    split_ifs with hx₀
    · rw [vfLine_eq_card_range_filter (by simp)]
      refine Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨by simp, ⟨by simp, ?_⟩⟩⟩
      by_cases hw : w ∈ ℓ
      · exact Or.inr (Or.inl ⟨rfl, hw⟩)
      · exact Or.inr (Or.inr ⟨hw, hx₀⟩)
    · exact Nat.zero_le _
  · set S₀ := x₀ :: x₁ :: rest
    rw [vfLine_eq_card_range_filter (by simp [S₀]),
      vfLine_eq_card_range_filter (by simp [S₀]),
      Finset.card_filter, Finset.card_filter,
      show (w :: S₀).length - 1 = (S₀.length - 1) + 1 by simp [S₀], Finset.sum_range_succ']
    let g : ℕ → ℕ := fun j ↦ if IsCrossingSegment S₀ ℓ j then 1 else 0
    let g' : ℕ → ℕ := fun j ↦ if IsCrossingSegment (w :: S₀) ℓ j then 1 else 0
    change ∑ j ∈ Finset.range (S₀.length - 1), g j ≤
      (∑ k ∈ Finset.range (S₀.length - 1), g' (k + 1)) + g' 0
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (show S₀.length - 1 ≠ 0 by simp [S₀])
    rw [hm, Finset.sum_range_succ' g m, Finset.sum_range_succ' (fun k ↦ g' (k + 1)) m]
    have htail : ∑ k ∈ Finset.range m, g (k + 1) = ∑ k ∈ Finset.range m, g' (k + 1 + 1) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      dsimp only [g, g']
      have hk1 : (k + 1) + 1 < S₀.length := by omega
      have hk2 : (k + 1 + 1) + 1 < (w :: S₀).length := by simp; omega
      rw [isCrossingSegment_iff_segCross hk1, isCrossingSegment_iff_segCross hk2]
      simp
    have h0 : g 0 ≤ g' 0 + g' (0 + 1) := by
      dsimp only [g, g']
      rw [isCrossingSegment_iff_segCross (by simp [S₀]),
        isCrossingSegment_iff_segCross (by simp [S₀]),
        isCrossingSegment_iff_segCross (by simp [S₀])]
      change segCrossNat true ℓ x₀ x₁ ≤ segCrossNat true ℓ w x₀ + segCrossNat false ℓ x₀ x₁
      dsimp only [segCrossNat]
      by_cases h_orig : SegCross true ℓ x₀ x₁
      · have h_or : SegCross true ℓ w x₀ ∨ SegCross false ℓ x₀ x₁ := by
          rcases h_orig with hside | ⟨_, hx₀⟩ | ⟨hnx₀, hx₁⟩
          · exact Or.inr (Or.inl hside)
          · by_cases hw : w ∈ ℓ
            · exact Or.inl (Or.inr (Or.inl ⟨rfl, hw⟩))
            · exact Or.inl (Or.inr (Or.inr ⟨hw, hx₀⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨hnx₀, hx₁⟩))
        rcases h_or with h_wx | h_xx
        · simp [h_orig, h_wx]
        · simp [h_orig, h_xx]
      · simp [h_orig]
    rw [htail]
    omega

/-- Inserting an additional point `w : ℂ` anywhere into a list `L₁ ++ L₂` cannot decrease
`vfLine · ℓ` on any planar line `ℓ`. -/
theorem vfLine_le_insert (L₁ L₂ : List ℂ) (w : ℂ) (ℓ : PlanarLine) :
    vfLine (L₁ ++ L₂) ℓ ≤ vfLine (L₁ ++ w :: L₂) ℓ := by
  rcases L₁.eq_nil_or_concat with rfl | ⟨L₁', a, rfl⟩
  · simpa using vfLine_le_cons L₂ w ℓ
  · rcases L₂ with _ | ⟨b, L₂'⟩
    · rw [← vfLine_reverse (L₁'.concat a ++ []), ← vfLine_reverse (L₁'.concat a ++ [w])]
      simpa using vfLine_le_cons (L₁'.concat a).reverse w ℓ
    · have heq1 : L₁'.concat a ++ b :: L₂' = L₁' ++ a :: b :: L₂' := by simp
      have heq2 : L₁'.concat a ++ w :: b :: L₂' = L₁' ++ a :: w :: b :: L₂' := by simp
      rw [heq1, heq2]
      have hbal := vfLine_subdivide_balance L₁' L₂' a w b ℓ
      have hsplit := segCrossNat_le_split (decide (L₁'.length = 0)) ℓ a w b
      omega

/-- Inserting an additional point `w : ℂ` anywhere into a list `L₁ ++ L₂` cannot decrease the
global variation factor `vf`. -/
theorem vf_le_insert (L₁ L₂ : List ℂ) (w : ℂ) :
    vf (L₁ ++ L₂) ≤ vf (L₁ ++ w :: L₂) :=
  vf_le_vf_of_forall_vfLine_le (vfLine_le_insert L₁ L₂ w)

/-- Monotonicity of `vfLine · ℓ` with respect to `List.Sublist`. -/
theorem vfLine_mono_sublist {S₁ S₂ : List ℂ} (h : S₁.Sublist S₂) (ℓ : PlanarLine) :
    vfLine S₁ ℓ ≤ vfLine S₂ ℓ := by
  suffices hgen : ∀ L₀ : List ℂ, vfLine (L₀ ++ S₁) ℓ ≤ vfLine (L₀ ++ S₂) ℓ by
    simpa using hgen []
  induction h with
  | slnil => intro _; exact le_rfl
  | cons w _ ih => intro L₀; exact (ih L₀).trans (vfLine_le_insert L₀ _ w ℓ)
  | cons_cons a _ ih => intro L₀; simpa [List.append_assoc] using ih (L₀ ++ [a])

/-- Monotonicity of the global variation factor `vf` with respect to `List.Sublist`. -/
theorem vf_mono_sublist {S₁ S₂ : List ℂ} (h : S₁.Sublist S₂) :
    vf S₁ ≤ vf S₂ :=
  vf_le_vf_of_forall_vfLine_le (vfLine_mono_sublist h)

/-- Subdividing a segment `[a, b]` of a point list by inserting a point `w ∈ segment ℝ a b`
preserves `vfLine · ℓ` for every planar line `ℓ`. -/
theorem vfLine_insert_of_mem_segment (L₁ L₂ : List ℂ) {a b w : ℂ}
    (hw : w ∈ segment ℝ a b) (ℓ : PlanarLine) :
    vfLine (L₁ ++ a :: w :: b :: L₂) ℓ = vfLine (L₁ ++ a :: b :: L₂) ℓ := by
  have hbal := vfLine_subdivide_balance L₁ L₂ a w b ℓ
  have heq := segCrossNat_eq_split_of_mem_segment (decide (L₁.length = 0)) ℓ hw
  omega

/-- Subdividing a segment `[a, b]` of a point list by inserting a point `w ∈ segment ℝ a b`
preserves the global variation factor `vf`. -/
theorem vf_insert_of_mem_segment (L₁ L₂ : List ℂ) {a b w : ℂ}
    (hw : w ∈ segment ℝ a b) :
    vf (L₁ ++ a :: w :: b :: L₂) = vf (L₁ ++ a :: b :: L₂) :=
  vf_eq_vf_of_forall_vfLine_eq (vfLine_insert_of_mem_segment L₁ L₂ hw)

/-- Duplicating a point `a : ℂ` consecutively inside a point list preserves `vfLine · ℓ` for every
planar line `ℓ`. -/
theorem vfLine_dup_insert (L₁ L₂ : List ℂ) (a : ℂ) (ℓ : PlanarLine) :
    vfLine (L₁ ++ a :: a :: L₂) ℓ = vfLine (L₁ ++ a :: L₂) ℓ := by
  classical
  rcases L₂ with _ | ⟨b, L₂'⟩
  · rcases L₁ with _ | ⟨x₀, rest⟩
    · simp only [List.nil_append, vfLine_singleton]
      rw [vfLine_eq_card_range_filter (by simp)]
      change ((Finset.range 1).filter fun j ↦ IsCrossingSegment [a, a] ℓ j).card =
        if a ∈ ℓ then 1 else 0
      rw [show Finset.range 1 = {0} from rfl, Finset.filter_singleton]
      by_cases ha : a ∈ ℓ
      · have hcross : IsCrossingSegment [a, a] ℓ 0 := ⟨by simp, Or.inr (Or.inl ⟨rfl, ha⟩)⟩
        rw [ite_eq_left hcross, ite_eq_left ha]; rfl
      · have hncross : ¬ IsCrossingSegment [a, a] ℓ 0 := by
          rw [isCrossingSegment_iff]; rintro ⟨_, hside | ⟨_, h2⟩ | ⟨_, h3⟩⟩
          · obtain ⟨u, _, c, _, hopp⟩ := ℓ.exists_unit_normal
            have hp : (inner ℝ u a - c) * (inner ℝ u a - c) < 0 := (hopp a a).mp hside
            nlinarith [sq_nonneg (inner ℝ u a - c)]
          · exact ha h2
          · exact ha h3
        rw [ite_eq_right hncross, ite_eq_right ha]; rfl
    · obtain ⟨y, ys, hys⟩ :=
        List.exists_cons_of_ne_nil (l := (x₀ :: rest).reverse) (by simp)
      rw [← vfLine_reverse (x₀ :: rest ++ [a, a]), ← vfLine_reverse (x₀ :: rest ++ [a])]
      have hr1 : (x₀ :: rest ++ [a, a]).reverse = [] ++ a :: a :: y :: ys := by
        rw [List.reverse_append, hys]; rfl
      have hr2 : (x₀ :: rest ++ [a]).reverse = [] ++ a :: y :: ys := by
        rw [List.reverse_append, hys]; rfl
      rw [hr1, hr2]
      exact vfLine_insert_of_mem_segment [] ys (left_mem_segment ℝ a y) ℓ
  · exact vfLine_insert_of_mem_segment L₁ L₂' (left_mem_segment ℝ a b) ℓ

/-- Duplicating a point `a : ℂ` consecutively inside a point list preserves the global variation
factor `vf`. -/
theorem vf_dup_insert (L₁ L₂ : List ℂ) (a : ℂ) :
    vf (L₁ ++ a :: a :: L₂) = vf (L₁ ++ a :: L₂) :=
  vf_eq_vf_of_forall_vfLine_eq (vfLine_dup_insert L₁ L₂ a)

/-- Removing consecutive duplicate elements via `List.destutter (· ≠ ·)` preserves `vfLine S ℓ`
for every planar line `ℓ`. -/
@[simp]
theorem vfLine_destutter_ne (S : List ℂ) (ℓ : PlanarLine) :
    vfLine (by classical exact S.destutter (· ≠ ·)) ℓ = vfLine S ℓ := by
  classical
  suffices hgen : ∀ L₁ : List ℂ, vfLine (L₁ ++ S.destutter (· ≠ ·)) ℓ = vfLine (L₁ ++ S) ℓ by
    simpa using hgen []
  rcases S with _ | ⟨a, rest⟩
  · intro L₁; rw [List.destutter_nil]
  · induction rest generalizing a with
    | nil => intro L₁; rw [List.destutter_singleton]
    | cons b tail ih =>
      intro L₁
      rw [List.destutter_cons_cons]
      by_cases hab : a ≠ b
      · rw [ite_eq_left hab, ← List.destutter_cons']
        simpa [List.append_assoc] using ih b (L₁ ++ [a])
      · push Not at hab
        subst hab
        rw [ite_eq_right (not_not.mpr rfl), ← List.destutter_cons', ih a L₁]
        exact (vfLine_dup_insert L₁ tail a ℓ).symm

/-- Removing consecutive duplicate elements via `List.destutter (· ≠ ·)` preserves the global
variation factor `vf S`. -/
@[simp]
theorem vf_destutter_ne (S : List ℂ) :
    vf (by classical exact S.destutter (· ≠ ·)) = vf S :=
  vf_eq_vf_of_forall_vfLine_eq (vfLine_destutter_ne S)

end

end Papers.arxiv_2206_00986
