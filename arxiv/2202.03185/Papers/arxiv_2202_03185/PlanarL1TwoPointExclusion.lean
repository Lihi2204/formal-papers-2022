module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno Escoffier, Olivier Spanjaard,
   Magdaléna Tydrichová, "Euclidean preferences in the plane under $\ell_1$, $\ell_2$ and
   $\ell_\infty$ norms", arXiv:2202.03185 (v2), https://arxiv.org/abs/2202.03185. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_03185.PlanarL1Intersections
public import Papers.arxiv_2202_03185.PlanarL1Classification

/-!
# Type 1 Reduction for Finite Two-Point Intersections of Planar $\ell_1$ Bisectors

Supporting planar $\ell_1$ geometry for Proposition 6 (,
lines 929–933 and Appendix A.5 lines 2211–2379) of `arXiv:2202.03185v2` under standard Lean axioms:
* Every planar $\ell_1$ bisector `bisector p q` is infinite (`bisector_infinite`).
* Whenever `bisector p q ∩ bisector r s` is finite and contains at least two distinct points, both
  `(p, q)` and `(r, s)` must be Type 1 pairs (`isType1Pair_of_finite_two_mem_bisector_inter` and
  `isType1Pair_of_bisector_inter_two`), removing any need to assume Type 1 pairs in Proposition 6.

## Main declarations

- `Papers.arxiv_2202_03185.bisector_infinite`,
  `Papers.arxiv_2202_03185.isType1Pair_of_finite_two_mem_bisector_inter`,
  `Papers.arxiv_2202_03185.isType1Pair_of_bisector_inter_two`.

## Source correspondence

- `main.tex` (Section 4.1–4.2 lines 383–489, 929–933, and
  Appendix A.5 lines 2211–2219): `bisector_infinite`,
  `isType1Pair_of_finite_two_mem_bisector_inter`, `isType1Pair_of_bisector_inter_two`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2202_03185

/-! ### Clamping Helpers and Planar Isometry Symmetries -/

private def clampVal (a b t : ℝ) : ℝ := max a (min b t)

private lemma clampVal_mono (a b : ℝ) : Monotone (clampVal a b) :=
  fun _ _ h ↦ max_le_max_left a (min_le_min_left b h)

private lemma clampVal_eq_left {a b t : ℝ} (hb : a ≤ b) (ht : t ≤ a) : clampVal a b t = a := by
  simp only [clampVal, min_eq_right (ht.trans hb), max_eq_left ht]

private lemma clampVal_eq_self {a b t : ℝ} (ha : a ≤ t) (hb : t ≤ b) : clampVal a b t = t := by
  simp only [clampVal, min_eq_right hb, max_eq_right ha]

private lemma clampVal_eq_right {a b t : ℝ} (ha : a ≤ b) (ht : b ≤ t) : clampVal a b t = b := by
  simp only [clampVal, min_eq_left ht, max_eq_right ha]

private lemma clampVal_sub_le (a b : ℝ) {y₁ y₂ : ℝ} (h : y₁ ≤ y₂) :
    clampVal a b y₂ - clampVal a b y₁ ≤ y₂ - y₁ := by
  dsimp only [clampVal]
  rcases le_total a (min b y₂) with h2 | h2
  · rw [max_eq_right h2]
    rcases le_total b y₁ with hb1 | hb1
    · rw [min_eq_left (hb1.trans h), min_eq_left hb1]; linarith [le_max_right a b]
    · rw [min_eq_right hb1]; linarith [min_le_right b y₂, le_max_right a y₁]
  · rw [max_eq_left h2]; linarith [le_max_left a (min b y₁)]

private lemma abs_sub_abs_eq_clampVal' {a b : ℝ} (hab : a ≤ b) (y : ℝ) :
    (|y - b| - |y - a|) / 2 = (a + b) / 2 - clampVal a b y := by
  rcases le_total y a with hya | hay
  · rw [clampVal_eq_left hab hya, abs_of_nonpos (sub_nonpos.mpr (hya.trans hab)),
      abs_of_nonpos (sub_nonpos.mpr hya)]; ring
  · rcases le_total y b with hyb | hby
    · rw [clampVal_eq_self hay hyb, abs_of_nonpos (sub_nonpos.mpr hyb),
        abs_of_nonneg (sub_nonneg.mpr hay)]; ring
    · rw [clampVal_eq_right hab hby, abs_of_nonneg (sub_nonneg.mpr hby),
        abs_of_nonneg (sub_nonneg.mpr (hab.trans hby))]; ring

private lemma subsingleton_zeroSet_of_antitoneOn {f : ℝ → ℝ} {S : Set ℝ}
    (ha : AntitoneOn f S) (hfin : ({t : ℝ | f t = 0} ∩ S).Finite)
    (hS : ∀ x ∈ S, ∀ z ∈ S, x ≤ z → Set.Icc x z ⊆ S) :
    ({t : ℝ | f t = 0} ∩ S).Subsingleton := by
  rintro x ⟨hx0, hxS⟩ y ⟨hy0, hyS⟩
  change f x = 0 at hx0; change f y = 0 at hy0
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · refine absurd ((Set.Icc_infinite hlt).mono fun t ht ↦ ?_) hfin.not_infinite
    have htS := hS x hxS y hyS hlt.le ht
    exact ⟨le_antisymm ((ha hxS htS ht.1).trans_eq hx0) (hy0.symm.trans_le (ha htS hyS ht.2)),
      htS⟩
  · rfl
  · refine absurd ((Set.Icc_infinite hgt).mono fun t ht ↦ ?_) hfin.not_infinite
    have htS := hS y hyS x hxS hgt.le ht
    exact ⟨le_antisymm ((ha hyS htS ht.1).trans_eq hy0) (hx0.symm.trans_le (ha htS hxS ht.2)),
      htS⟩

private lemma subsingleton_zeroSet_of_monotoneOn {f : ℝ → ℝ} {S : Set ℝ}
    (hm : MonotoneOn f S) (hfin : ({t : ℝ | f t = 0} ∩ S).Finite)
    (hS : ∀ x ∈ S, ∀ z ∈ S, x ≤ z → Set.Icc x z ⊆ S) :
    ({t : ℝ | f t = 0} ∩ S).Subsingleton := by
  have ha : AntitoneOn (fun t ↦ -f t) S := fun _ hx _ hy hxy ↦ neg_le_neg (hm hx hy hxy)
  have hfin' : ({t : ℝ | -f t = 0} ∩ S).Finite := by
    simpa only [neg_eq_zero] using hfin
  have hsub := subsingleton_zeroSet_of_antitoneOn ha hfin' hS
  simpa only [neg_eq_zero] using hsub

private noncomputable def planeL1FlipY : PlaneL1 ≃ₗᵢ[ℝ] PlaneL1 where
  toFun p := planeL1Pt (p 0) (-p 1)
  invFun p := planeL1Pt (p 0) (-p 1)
  left_inv p := PiLp.ext (Fin.forall_fin_two.mpr ⟨rfl, neg_neg _⟩)
  right_inv p := PiLp.ext (Fin.forall_fin_two.mpr ⟨rfl, neg_neg _⟩)
  map_add' p q := PiLp.ext (Fin.forall_fin_two.mpr
    ⟨rfl, by simp only [planeL1Pt_one, PiLp.add_apply]; ring⟩)
  map_smul' c p := PiLp.ext (Fin.forall_fin_two.mpr
    ⟨rfl, by simp only [planeL1Pt_one, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring⟩)
  norm_map' p := by
    rw [norm_l1Space, norm_l1Space, Fin.sum_univ_two, Fin.sum_univ_two]
    change |p 0| + |-p 1| = |p 0| + |p 1|
    rw [abs_neg]

@[simp] private lemma planeL1FlipY_zero (p : PlaneL1) : planeL1FlipY p 0 = p 0 := rfl
@[simp] private lemma planeL1FlipY_one (p : PlaneL1) : planeL1FlipY p 1 = -p 1 := rfl

private lemma linearIsometryEquiv_image_bisector (T : PlaneL1 ≃ₗᵢ[ℝ] PlaneL1) (p q : PlaneL1) :
    T '' bisector p q = bisector (T p) (T q) := by
  ext z; simp only [Set.mem_image, mem_bisector_iff]; constructor
  · rintro ⟨w, hw, rfl⟩; simpa only [← map_sub, T.norm_map] using hw
  · intro hz; refine ⟨T.symm z, ?_, T.apply_symm_apply z⟩
    have h1 : ‖T (p - T.symm z)‖ = ‖T (q - T.symm z)‖ := by
      simpa only [map_sub, T.apply_symm_apply] using hz
    simpa only [T.norm_map] using h1

private lemma linearIsometryEquiv_inter_finite_two (T : PlaneL1 ≃ₗᵢ[ℝ] PlaneL1)
    {p q r s z₁ z₂ : PlaneL1}
    (hfin : (bisector p q ∩ bisector r s).Finite) (hz : z₁ ≠ z₂)
    (hz1 : z₁ ∈ bisector p q ∩ bisector r s) (hz2 : z₂ ∈ bisector p q ∩ bisector r s) :
    (bisector (T p) (T q) ∩ bisector (T r) (T s)).Finite ∧ T z₁ ≠ T z₂ ∧
      T z₁ ∈ bisector (T p) (T q) ∩ bisector (T r) (T s) ∧
      T z₂ ∈ bisector (T p) (T q) ∩ bisector (T r) (T s) := by
  have himg : bisector (T p) (T q) ∩ bisector (T r) (T s) =
      T '' (bisector p q ∩ bisector r s) := by
    rw [Set.image_inter T.injective, linearIsometryEquiv_image_bisector,
      linearIsometryEquiv_image_bisector]
  rw [himg]
  exact ⟨hfin.image T, T.injective.ne hz, Set.mem_image_of_mem T hz1,
    Set.mem_image_of_mem T hz2⟩

private lemma isType1Pair_planeL1Swap_iff (p q : PlaneL1) :
    IsType1Pair (planeL1Swap p) (planeL1Swap q) ↔ IsType1Pair p q := by
  simp only [isType1Pair_iff, planeL1Swap_zero, planeL1Swap_one]; tauto

private lemma vertBisectorX_of_lt_eq_clampVal_minus {p q : PlaneL1}
    (hx : p 0 < q 0) (hy : p 1 ≤ q 1) (y : ℝ) :
    vertBisectorX p q y = (p 0 + q 0 + p 1 + q 1) / 2 - clampVal (p 1) (q 1) y := by
  rw [vertBisectorX_of_lt hx]
  have h := abs_sub_abs_eq_clampVal' hy y
  rw [abs_sub_comm y (q 1), abs_sub_comm y (p 1)] at h
  linarith

private lemma vertBisectorX_eq_clampVal_of_type {p q : PlaneL1} (ht : IsType1Pair p q)
    (hv : IsVerticalPair p q) :
    (IsTypeVMinus p q ∧ ∀ y, vertBisectorX p q y =
      (p 0 + q 0 + min (p 1) (q 1) + max (p 1) (q 1)) / 2 -
        clampVal (min (p 1) (q 1)) (max (p 1) (q 1)) y) ∨
    (IsTypeVPlus p q ∧ ∀ y, vertBisectorX p q y =
      (p 0 + q 0 - min (p 1) (q 1) - max (p 1) (q 1)) / 2 +
        clampVal (min (p 1) (q 1)) (max (p 1) (q 1)) y) := by
  have hx0 : p 0 ≠ q 0 := sub_ne_zero.mp (abs_pos.mp ht.1)
  have hy0 : p 1 ≠ q 1 := sub_ne_zero.mp (abs_pos.mp ht.2.1)
  rcases lt_or_gt_of_ne hx0 with hx | hx <;> rcases lt_or_gt_of_ne hy0 with hy | hy
  · refine Or.inl ⟨⟨abs_pos.mpr (sub_ne_zero.mpr hy0), hv, mul_pos_of_neg_of_neg
      (sub_neg.mpr hx) (sub_neg.mpr hy)⟩, fun y ↦ ?_⟩
    rw [min_eq_left hy.le, max_eq_right hy.le, vertBisectorX_of_lt_eq_clampVal_minus hx hy.le y]
  · refine Or.inr ⟨⟨abs_pos.mpr (sub_ne_zero.mpr hy0), hv, mul_neg_of_neg_of_pos
      (sub_neg.mpr hx) (sub_pos.mpr hy)⟩, fun y ↦ ?_⟩
    rw [min_eq_right hy.le, max_eq_left hy.le, vertBisectorX_of_lt hx]
    have h := abs_sub_abs_eq_clampVal' hy.le y
    rw [abs_sub_comm y (q 1), abs_sub_comm y (p 1)] at h; linarith
  · refine Or.inr ⟨⟨abs_pos.mpr (sub_ne_zero.mpr hy0), hv, mul_neg_of_pos_of_neg
      (sub_pos.mpr hx) (sub_neg.mpr hy)⟩, fun y ↦ ?_⟩
    rw [min_eq_left hy.le, max_eq_right hy.le, vertBisectorX_comm, vertBisectorX_of_lt hx]
    have h := abs_sub_abs_eq_clampVal' hy.le y
    rw [abs_sub_comm y (p 1), abs_sub_comm y (q 1)] at h; linarith
  · refine Or.inl ⟨⟨abs_pos.mpr (sub_ne_zero.mpr hy0), hv, mul_pos (sub_pos.mpr hx)
      (sub_pos.mpr hy)⟩, fun y ↦ ?_⟩
    rw [min_eq_right hy.le, max_eq_left hy.le, vertBisectorX_comm,
      vertBisectorX_of_lt_eq_clampVal_minus hx hy.le y]; ring

private noncomputable def horizBisectorY (p q : PlaneL1) (x : ℝ) : ℝ :=
  vertBisectorX (planeL1Swap p) (planeL1Swap q) x

/-! ### Infinite Bisectors and Non-Type-1 Exclusion -/

/-- Every planar $\ell_1$ bisector `bisector p q` is infinite. -/
theorem bisector_infinite (p q : PlaneL1) : (bisector p q).Infinite := by
  have hinj_x : ∀ y₀ : ℝ, Function.Injective (fun x : ℝ ↦ planeL1Pt x y₀) := fun _ _ _ h ↦ by
    simpa only [planeL1Pt_zero] using congrArg (fun z : PlaneL1 ↦ z 0) h
  rcases lt_trichotomy |p 0 - q 0| |p 1 - q 1| with hh | heq | hv
  · refine (Set.infinite_range_of_injective
        (f := fun x : ℝ ↦ planeL1Pt x (horizBisectorY p q x)) fun x₁ x₂ h ↦ ?_).mono ?_
    · simpa only [planeL1Pt_zero] using congrArg (fun z : PlaneL1 ↦ z 0) h
    · rintro _ ⟨x, rfl⟩
      have hz_mem : planeL1Swap (planeL1Pt x (horizBisectorY p q x)) ∈
          bisector (planeL1Swap p) (planeL1Swap q) := by
        rw [mem_bisector_iff_vertBisectorX ((isVerticalPair_planeL1Swap_iff p q).mpr hh)]
        simp only [planeL1Swap_zero, planeL1Swap_one, planeL1Pt_zero, planeL1Pt_one, horizBisectorY]
      rw [← image_planeL1Swap_bisector] at hz_mem
      exact planeL1Swap.injective.mem_set_image.mp hz_mem
  · by_cases h0 : p 0 = q 0
    · have h1 : p 1 = q 1 := by
        rw [h0, sub_self, abs_zero] at heq; exact sub_eq_zero.mp (abs_eq_zero.mp heq.symm)
      have hpq : p = q := PiLp.ext (Fin.forall_fin_two.mpr ⟨h0, h1⟩)
      subst hpq
      have huniv : bisector p p = Set.univ := Set.eq_univ_iff_forall.mpr fun _ ↦ rfl
      rw [huniv]
      exact Set.infinite_univ_iff.mpr (Infinite.of_injective _ (hinj_x 0))
    · have h2 : IsType2Pair p q := ⟨abs_pos.mpr (sub_ne_zero.mpr h0), heq⟩
      refine ((Set.Iic_infinite (type2CornerA p q 0)).image
        (hinj_x (type2CornerA p q 1)).injOn).mono ?_
      rw [bisector_eq_type2Quads_union_segment h2]
      rintro _ ⟨x, hx, rfl⟩
      left; left
      rw [type2QuadA_def]; split_ifs <;> exact ⟨hx, le_rfl⟩
  · refine (Set.infinite_range_of_injective
        (f := fun y : ℝ ↦ planeL1Pt (vertBisectorX p q y) y) fun y₁ y₂ h ↦ ?_).mono ?_
    · simpa only [planeL1Pt_one] using congrArg (fun z : PlaneL1 ↦ z 1) h
    · rintro _ ⟨y, rfl⟩
      rw [mem_bisector_iff_vertBisectorX hv]; rfl

private lemma not_finite_two_mem_of_eq_zero {p q r s z₁ z₂ : PlaneL1}
    (h0 : p 0 = q 0) (hfin : (bisector p q ∩ bisector r s).Finite) (hz : z₁ ≠ z₂)
    (hz1 : z₁ ∈ bisector p q ∩ bisector r s) (hz2 : z₂ ∈ bisector p q ∩ bisector r s) :
    False := by
  by_cases h1 : p 1 = q 1
  · have hpq : p = q := PiLp.ext (Fin.forall_fin_two.mpr ⟨h0, h1⟩)
    have huniv : bisector p q = Set.univ := by
      subst hpq; exact Set.eq_univ_iff_forall.mpr fun _ ↦ rfl
    rw [huniv, Set.univ_inter] at hfin
    exact (bisector_infinite r s).not_finite hfin
  · have hmem : ∀ z : PlaneL1, z ∈ bisector p q ↔ z 1 = (p 1 + q 1) / 2 := fun z ↦ by
      rw [mem_bisector_iff, norm_sub_planeL1, norm_sub_planeL1, h0]
      constructor <;> intro h
      · rcases abs_eq_abs.mp (by linarith : |p 1 - z 1| = |q 1 - z 1|) with ha | ha
        · exact False.elim (h1 (by linarith))
        · linarith
      · rw [show p 1 - z 1 = -(q 1 - z 1) by linarith, abs_neg]
    let c := (p 1 + q 1) / 2
    have hz1_y : z₁ 1 = c := (hmem z₁).mp hz1.1
    have hz2_y : z₂ 1 = c := (hmem z₂).mp hz2.1
    have hx_ne : z₁ 0 ≠ z₂ 0 := fun hx ↦
      hz (PiLp.ext (Fin.forall_fin_two.mpr ⟨hx, hz1_y.trans hz2_y.symm⟩))
    let ψ : ℝ → ℝ := fun x ↦ |r 0 - x| - |s 0 - x| + (|r 1 - c| - |s 1 - c|)
    have hinj : Function.Injective (fun x : ℝ ↦ planeL1Pt x c) := fun _ _ h ↦ by
      simpa only [planeL1Pt_zero] using congrArg (fun u : PlaneL1 ↦ u 0) h
    have hsub : {x : ℝ | ψ x = 0} ⊆ (fun x : ℝ ↦ planeL1Pt x c) ⁻¹' (bisector p q ∩ bisector r s) :=
      fun x hx ↦ by
        change ψ x = 0 at hx
        refine ⟨(hmem _).mpr rfl, ?_⟩
        rw [mem_bisector_iff, norm_sub_planeL1, norm_sub_planeL1]
        simp only [planeL1Pt_zero, planeL1Pt_one]; dsimp [ψ] at hx; linarith
    have hfin_x : {x : ℝ | ψ x = 0}.Finite := (hfin.preimage hinj.injOn).subset hsub
    have hz1_0 : ψ (z₁ 0) = 0 := by
      have h := hz1.2; rw [mem_bisector_iff, norm_sub_planeL1, norm_sub_planeL1, hz1_y] at h
      dsimp [ψ]; linarith
    have hz2_0 : ψ (z₂ 0) = 0 := by
      have h := hz2.2; rw [mem_bisector_iff, norm_sub_planeL1, norm_sub_planeL1, hz2_y] at h
      dsimp [ψ]; linarith
    have hmono_aux : ∀ a b : ℝ, a ≤ b → Monotone (fun x : ℝ ↦ |a - x| - |b - x|) :=
      fun a b hab u v huv ↦ by
        have hu := abs_sub_abs_eq_clampVal' hab u
        have hv := abs_sub_abs_eq_clampVal' hab v
        rw [abs_sub_comm u b, abs_sub_comm u a] at hu
        rw [abs_sub_comm v b, abs_sub_comm v a] at hv
        dsimp only; linarith [clampVal_mono a b huv]
    have hss : ({x : ℝ | ψ x = 0} ∩ Set.univ).Subsingleton := by
      rcases le_total (r 0) (s 0) with h | h
      · exact subsingleton_zeroSet_of_monotoneOn (f := ψ) (S := Set.univ)
          (fun u _ v _ huv ↦ by
            have := hmono_aux (r 0) (s 0) h huv; dsimp [ψ]; linarith)
          (by simpa only [Set.inter_univ] using hfin_x) (fun _ _ _ _ _ ↦ Set.subset_univ _)
      · exact subsingleton_zeroSet_of_antitoneOn (f := ψ) (S := Set.univ)
          (fun u _ v _ huv ↦ by
            have := hmono_aux (s 0) (r 0) h huv; dsimp [ψ]; linarith)
          (by simpa only [Set.inter_univ] using hfin_x) (fun _ _ _ _ _ ↦ Set.subset_univ _)
    exact hx_ne (hss ⟨hz1_0, trivial⟩ ⟨hz2_0, trivial⟩)

private lemma not_finite_two_mem_of_eq_one {p q r s z₁ z₂ : PlaneL1}
    (h1 : p 1 = q 1) (hfin : (bisector p q ∩ bisector r s).Finite) (hz : z₁ ≠ z₂)
    (hz1 : z₁ ∈ bisector p q ∩ bisector r s) (hz2 : z₂ ∈ bisector p q ∩ bisector r s) :
    False := by
  obtain ⟨hfin', hw, hw1, hw2⟩ :=
    linearIsometryEquiv_inter_finite_two planeL1Swap hfin hz hz1 hz2
  exact not_finite_two_mem_of_eq_zero (p := planeL1Swap p) (q := planeL1Swap q)
    (by simpa only [planeL1Swap_zero] using h1) hfin' hw hw1 hw2

private lemma type2_pos_slope_mem_iff {p q : PlaneL1} (hx : p 0 < q 0) (hy : p 1 < q 1)
    (heq : q 0 - p 0 = q 1 - p 1) (z : PlaneL1) :
    z ∈ bisector p q ↔
      (z 0 ≤ p 0 ∧ q 1 ≤ z 1) ∨
      (p 0 ≤ z 0 ∧ z 0 ≤ q 0 ∧ z 0 + z 1 = p 0 + q 1) ∨
      (q 0 ≤ z 0 ∧ z 1 ≤ p 1) := by
  have h2 : IsType2Pair p q := ⟨abs_pos.mpr (sub_ne_zero.mpr hx.ne), by
    rw [deltaX_apply, deltaY_apply, abs_of_neg (sub_neg.mpr hx), abs_of_neg (sub_neg.mpr hy)]
    linarith⟩
  have hprod : 0 ≤ (p 0 - q 0) * (p 1 - q 1) :=
    mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hx.le) (sub_nonpos.mpr hy.le)
  have hcA : type2CornerA p q = planeL1Pt (p 0) (q 1) := by
    rw [type2CornerA_def]; simp only [hprod, ↓reduceIte, min_eq_left hx.le, max_eq_right hy.le]
  have hcB : type2CornerB p q = planeL1Pt (q 0) (p 1) := by
    rw [type2CornerB_def]; simp only [hprod, ↓reduceIte, max_eq_right hx.le, min_eq_left hy.le]
  have hqA : type2QuadA p q = { w : PlaneL1 | w 0 ≤ p 0 ∧ q 1 ≤ w 1 } := by
    rw [type2QuadA_def]; simp only [hprod, ↓reduceIte, hcA, planeL1Pt_zero, planeL1Pt_one]
  have hqB : type2QuadB p q = { w : PlaneL1 | q 0 ≤ w 0 ∧ w 1 ≤ p 1 } := by
    rw [type2QuadB_def]; simp only [hprod, ↓reduceIte, hcB, planeL1Pt_zero, planeL1Pt_one]
  rw [bisector_eq_type2Quads_union_segment h2, hqA, hqB, hcA, hcB]
  simp only [Set.mem_union, Set.mem_ofPred_eq]
  have hseg : z ∈ segment ℝ (planeL1Pt (p 0) (q 1)) (planeL1Pt (q 0) (p 1)) ↔
      p 0 ≤ z 0 ∧ z 0 ≤ q 0 ∧ z 0 + z 1 = p 0 + q 1 := by
    rw [segment_eq_image]; constructor
    · rintro ⟨θ, ⟨h0, h1⟩, rfl⟩
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, planeL1Pt_zero, planeL1Pt_one]
      exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
    · rintro ⟨hzL, hzR, hsum⟩
      have hd : 0 < q 0 - p 0 := sub_pos.mpr hx
      let θ := (z 0 - p 0) / (q 0 - p 0)
      have hmul : θ * (q 0 - p 0) = z 0 - p 0 := div_mul_cancel₀ _ hd.ne'
      refine ⟨θ, ⟨div_nonneg (sub_nonneg.mpr hzL) hd.le, (div_le_one hd).mpr (by linarith)⟩,
        PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)⟩
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, planeL1Pt_zero]; linarith
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, planeL1Pt_one]; nlinarith
  rw [hseg, or_assoc]

private lemma type2_neg_slope_mem_iff {p q : PlaneL1} (hx : p 0 < q 0) (hy : q 1 < p 1)
    (heq : q 0 - p 0 = p 1 - q 1) (z : PlaneL1) :
    z ∈ bisector p q ↔
      (z 0 ≤ p 0 ∧ z 1 ≤ q 1) ∨
      (p 0 ≤ z 0 ∧ z 0 ≤ q 0 ∧ z 0 - z 1 = p 0 - q 1) ∨
      (q 0 ≤ z 0 ∧ p 1 ≤ z 1) := by
  have hmem : z ∈ bisector p q ↔ planeL1FlipY z ∈ bisector (planeL1FlipY p) (planeL1FlipY q) := by
    rw [← linearIsometryEquiv_image_bisector planeL1FlipY]
    exact planeL1FlipY.injective.mem_set_image.symm
  rw [hmem, type2_pos_slope_mem_iff (show planeL1FlipY p 0 < planeL1FlipY q 0 from hx)
    (show planeL1FlipY p 1 < planeL1FlipY q 1 from neg_lt_neg hy)
    (by change q 0 - p 0 = -q 1 - -p 1; linarith)]
  simp only [planeL1FlipY_zero, planeL1FlipY_one]; constructor <;>
    rintro (⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩)
  · exact Or.inl ⟨h1, by linarith⟩
  · exact Or.inr (Or.inl ⟨h1, h2, by linarith⟩)
  · exact Or.inr (Or.inr ⟨h1, by linarith⟩)
  · exact Or.inl ⟨h1, by linarith⟩
  · exact Or.inr (Or.inl ⟨h1, h2, by linarith⟩)
  · exact Or.inr (Or.inr ⟨h1, by linarith⟩)

private lemma not_finite_two_mem_type2_pos_vert {p q r s z₁ z₂ : PlaneL1}
    (hx : p 0 < q 0) (hy : p 1 < q 1) (heq_pq : q 0 - p 0 = q 1 - p 1)
    (ht_rs : IsType1Pair r s) (hv_rs : IsVerticalPair r s)
    (hfin : (bisector p q ∩ bisector r s).Finite) (hz : z₁ ≠ z₂)
    (hz1 : z₁ ∈ bisector p q ∩ bisector r s) (hz2 : z₂ ∈ bisector p q ∩ bisector r s) :
    False := by
  let f := vertBisectorX r s
  have hz1_0 := (mem_bisector_iff_vertBisectorX hv_rs z₁).mp hz1.2
  have hz2_0 := (mem_bisector_iff_vertBisectorX hv_rs z₂).mp hz2.2
  have hy_ne : z₁ 1 ≠ z₂ 1 := fun hy_eq ↦ hz (PiLp.ext (Fin.forall_fin_two.mpr
    ⟨by rw [hz1_0, hz2_0, hy_eq], hy_eq⟩))
  let T : Set ℝ := { y : ℝ | planeL1Pt (f y) y ∈ bisector p q }
  have hinj : Function.Injective (fun y : ℝ ↦ planeL1Pt (f y) y) := fun _ _ h ↦ by
    simpa only [planeL1Pt_one] using congrArg (fun u : PlaneL1 ↦ u 1) h
  have hT_pre : T ⊆ (fun y : ℝ ↦ planeL1Pt (f y) y) ⁻¹' (bisector p q ∩ bisector r s) :=
    fun y hyT ↦ ⟨hyT, (mem_bisector_iff_vertBisectorX hv_rs _).mpr rfl⟩
  have hT_fin : T.Finite := (hfin.preimage hinj.injOn).subset hT_pre
  have hz1_T : z₁ 1 ∈ T :=
    (show planeL1Pt (f (z₁ 1)) (z₁ 1) = z₁ from
      PiLp.ext (Fin.forall_fin_two.mpr ⟨hz1_0.symm, rfl⟩)).symm ▸ hz1.1
  have hz2_T : z₂ 1 ∈ T :=
    (show planeL1Pt (f (z₂ 1)) (z₂ 1) = z₂ from
      PiLp.ext (Fin.forall_fin_two.mpr ⟨hz2_0.symm, rfl⟩)).symm ▸ hz2.1
  let T_A : Set ℝ := { y | q 1 ≤ y ∧ f y ≤ p 0 }
  let T_S : Set ℝ := { y | p 1 ≤ y ∧ y ≤ q 1 ∧ f y + y = p 0 + q 1 }
  let T_B : Set ℝ := { y | y ≤ p 1 ∧ q 0 ≤ f y }
  have hT_sub : T = T_A ∪ T_S ∪ T_B := by
    ext y; simp only [T, T_A, T_S, T_B, Set.mem_union, Set.mem_ofPred_eq,
      type2_pos_slope_mem_iff hx hy heq_pq, planeL1Pt_zero, planeL1Pt_one]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩)
      · exact Or.inl (Or.inl ⟨h2, h1⟩)
      · exact Or.inl (Or.inr ⟨by linarith, by linarith, h3⟩)
      · exact Or.inr ⟨h2, h1⟩
    · rintro ((⟨h1, h2⟩ | ⟨h1, h2, h3⟩) | ⟨h1, h2⟩)
      · exact Or.inl ⟨h2, h1⟩
      · exact Or.inr (Or.inl ⟨by linarith, by linarith, h3⟩)
      · exact Or.inr (Or.inr ⟨h2, h1⟩)
  have hmono_sum : Monotone (fun y ↦ f y + y) := fun u v huv ↦ by
    rcases vertBisectorX_eq_clampVal_of_type ht_rs hv_rs with ⟨_, hf⟩ | ⟨_, hf⟩
    · dsimp only [f]; rw [hf u, hf v]
      linarith [clampVal_sub_le (min (r 1) (s 1)) (max (r 1) (s 1)) huv]
    · dsimp only [f]; rw [hf u, hf v]
      linarith [clampVal_mono (min (r 1) (s 1)) (max (r 1) (s 1)) huv]
  have hS_sub : T_S.Subsingleton := fun u hu v hv ↦ by
    have hfinS : T_S.Finite := hT_fin.subset (hT_sub ▸ fun _ h ↦ Or.inl (Or.inr h))
    rcases lt_trichotomy u v with hlt | rfl | hgt
    · refine absurd ((Set.Icc_infinite hlt).mono fun y hy ↦ ?_) hfinS.not_infinite
      have h1 := hmono_sum hy.1; have h2 := hmono_sum hy.2
      exact ⟨hu.1.trans hy.1, hy.2.trans hv.2.1, by linarith [hu.2.2, hv.2.2]⟩
    · rfl
    · refine absurd ((Set.Icc_infinite hgt).mono fun y hy ↦ ?_) hfinS.not_infinite
      have h1 := hmono_sum hy.1; have h2 := hmono_sum hy.2
      exact ⟨hv.1.trans hy.1, hy.2.trans hu.2.1, by linarith [hu.2.2, hv.2.2]⟩
  have hmono_anti_sub : ∀ {S : Set ℝ}, S ⊆ T →
      (∀ a ∈ S, ∀ b ∈ S, a ≤ b → Set.Icc a b ⊆ S) → S.Subsingleton :=
    fun hST hconv a ha b hb ↦ by
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · exact absurd ((Set.Icc_infinite hlt).mono ((hconv a ha b hb hlt.le).trans hST))
          hT_fin.not_infinite
      · rfl
      · exact absurd ((Set.Icc_infinite hgt).mono ((hconv b hb a ha hgt.le).trans hST))
          hT_fin.not_infinite
  rcases vertBisectorX_eq_clampVal_of_type ht_rs hv_rs with ⟨_, hf⟩ | ⟨_, hf⟩
  · have hf_anti : Antitone f := fun u v huv ↦ by
      dsimp only [f]; rw [hf u, hf v]
      linarith [clampVal_mono (min (r 1) (s 1)) (max (r 1) (s 1)) huv]
    have hA_emp : T_A = ∅ := Set.eq_empty_of_forall_notMem fun y hy ↦
      (Set.Ici_infinite y).not_finite (hT_fin.subset fun w hw ↦ hT_sub ▸ Or.inl (Or.inl
        ⟨hy.1.trans hw, (hf_anti hw).trans hy.2⟩))
    have hB_emp : T_B = ∅ := Set.eq_empty_of_forall_notMem fun y hy ↦
      (Set.Iic_infinite y).not_finite (hT_fin.subset fun w hw ↦ hT_sub ▸ Or.inr
        ⟨hw.trans hy.1, hy.2.trans (hf_anti hw)⟩)
    rw [hA_emp, hB_emp, Set.empty_union, Set.union_empty] at hT_sub
    exact hy_ne (hS_sub (hT_sub ▸ hz1_T) (hT_sub ▸ hz2_T))
  · have hf_mono : Monotone f := fun u v huv ↦ by
      dsimp only [f]; rw [hf u, hf v]
      linarith [clampVal_mono (min (r 1) (s 1)) (max (r 1) (s 1)) huv]
    by_cases hA_ne : T_A.Nonempty
    · obtain ⟨yA, hyA⟩ := hA_ne
      have hTA_sub : T_A.Subsingleton := hmono_anti_sub (hT_sub ▸ fun _ h ↦ Or.inl (Or.inl h))
        fun u hu v hv _ w hw ↦ ⟨hu.1.trans hw.1, (hf_mono hw.2).trans hv.2⟩
      have hT_eq_A : T ⊆ T_A := fun y hyT ↦ by
        rw [hT_sub] at hyT; rcases hyT with (hyT | hyT) | hyT
        · exact hyT
        · by_contra hnot
          have hne_yA : y ≠ yA := fun h ↦ hnot (h ▸ hyA)
          have hlt_yA : y < yA := lt_of_le_of_ne (hyT.2.1.trans hyA.1) hne_yA
          have hfy : f y ≤ p 0 := (hf_mono hlt_yA.le).trans hyA.2
          have hyq : y = q 1 := by linarith [hyT.2.1, hyT.2.2]
          have hfy_eq : f y = p 0 := by linarith [hyT.2.2]
          exact (Set.Icc_infinite (hyq ▸ hlt_yA : q 1 < yA)).not_finite
            (hT_fin.subset fun w hw ↦ hT_sub ▸ Or.inl (Or.inl
              ⟨hw.1, (hf_mono hw.2).trans hyA.2⟩))
        · exact absurd (hyT.2.trans (hf_mono (hyT.1.trans (hy.le.trans hyA.1 : p 1 ≤ yA) :
            y ≤ yA)) |>.trans hyA.2) (not_le.mpr hx)
      exact hy_ne (hTA_sub (hT_eq_A hz1_T) (hT_eq_A hz2_T))
    · by_cases hB_ne : T_B.Nonempty
      · obtain ⟨yB, hyB⟩ := hB_ne
        have hTB_sub : T_B.Subsingleton := hmono_anti_sub (hT_sub ▸ fun _ h ↦ Or.inr h)
          fun u hu v hv _ w hw ↦ ⟨hw.2.trans hv.1, hu.2.trans (hf_mono hw.1)⟩
        have hT_eq_B : T ⊆ T_B := fun y hyT ↦ by
          rw [hT_sub] at hyT; rcases hyT with (hyT | hyT) | hyT
          · exact absurd hyT (fun h ↦ hA_ne ⟨y, h⟩)
          · by_contra hnot
            have hne_yB : yB ≠ y := fun h ↦ hnot (h ▸ hyB)
            have hyB_lt : yB < y := lt_of_le_of_ne (hyB.1.trans hyT.1) hne_yB
            have hfy : q 0 ≤ f y := hyB.2.trans (hf_mono hyB_lt.le)
            have hyp : y = p 1 := by linarith [hyT.1, hyT.2.2]
            exact (Set.Icc_infinite (hyp ▸ hyB_lt : yB < p 1)).not_finite
              (hT_fin.subset fun w hw ↦ hT_sub ▸ Or.inr ⟨hw.2, hyB.2.trans (hf_mono hw.1)⟩)
          · exact hyT
        exact hy_ne (hTB_sub (hT_eq_B hz1_T) (hT_eq_B hz2_T))
      · have hT_eq_S : T ⊆ T_S := fun y hyT ↦ by
          rw [hT_sub] at hyT; rcases hyT with (hyT | hyT) | hyT
          · exact absurd ⟨y, hyT⟩ hA_ne
          · exact hyT
          · exact absurd ⟨y, hyT⟩ hB_ne
        exact hy_ne (hS_sub (hT_eq_S hz1_T) (hT_eq_S hz2_T))

private lemma not_finite_two_mem_type2_pos_type2_neg {p q r s z₁ z₂ : PlaneL1}
    (hx : p 0 < q 0) (hy : p 1 < q 1) (heq_pq : q 0 - p 0 = q 1 - p 1)
    (hrx : r 0 < s 0) (hry : s 1 < r 1) (heq_rs : s 0 - r 0 = r 1 - s 1)
    (hfin : (bisector p q ∩ bisector r s).Finite) (hz : z₁ ≠ z₂)
    (hz1 : z₁ ∈ bisector p q ∩ bisector r s) (hz2 : z₂ ∈ bisector p q ∩ bisector r s) :
    False := by
  have hqA_A : ∀ z : PlaneL1, ¬ (z 0 ≤ p 0 ∧ q 1 ≤ z 1 ∧ z 0 ≤ r 0 ∧ z 1 ≤ s 1) := by
    rintro z ⟨h1, h2, h3, h4⟩
    have hinj : Function.Injective (fun t : ℝ ↦ planeL1Pt (z 0 - t) (z 1)) := fun _ _ h ↦ by
      have := congrArg (fun u : PlaneL1 ↦ u 0) h; simp only [planeL1Pt_zero] at this; linarith
    refine ((Set.Ici_infinite (0 : ℝ)).image hinj.injOn).not_finite (hfin.subset ?_)
    rintro _ ⟨t, ht, rfl⟩
    rw [Set.mem_inter_iff, type2_pos_slope_mem_iff hx hy heq_pq,
      type2_neg_slope_mem_iff hrx hry heq_rs]
    simp only [planeL1Pt_zero, planeL1Pt_one]
    exact ⟨Or.inl ⟨by linarith [Set.mem_Ici.mp ht], h2⟩,
      Or.inl ⟨by linarith [Set.mem_Ici.mp ht], h4⟩⟩
  have hqA_B : ∀ z : PlaneL1, ¬ (z 0 ≤ p 0 ∧ q 1 ≤ z 1 ∧ s 0 ≤ z 0 ∧ r 1 ≤ z 1) := by
    rintro z ⟨h1, h2, h3, h4⟩
    have hinj : Function.Injective (fun t : ℝ ↦ planeL1Pt (z 0) (z 1 + t)) := fun _ _ h ↦ by
      have := congrArg (fun u : PlaneL1 ↦ u 1) h; simp only [planeL1Pt_one] at this; linarith
    refine ((Set.Ici_infinite (0 : ℝ)).image hinj.injOn).not_finite (hfin.subset ?_)
    rintro _ ⟨t, ht, rfl⟩
    rw [Set.mem_inter_iff, type2_pos_slope_mem_iff hx hy heq_pq,
      type2_neg_slope_mem_iff hrx hry heq_rs]
    simp only [planeL1Pt_zero, planeL1Pt_one]
    exact ⟨Or.inl ⟨h1, by linarith [Set.mem_Ici.mp ht]⟩,
      Or.inr (Or.inr ⟨h3, by linarith [Set.mem_Ici.mp ht]⟩)⟩
  have hqB_A : ∀ z : PlaneL1, ¬ (q 0 ≤ z 0 ∧ z 1 ≤ p 1 ∧ z 0 ≤ r 0 ∧ z 1 ≤ s 1) := by
    rintro z ⟨h1, h2, h3, h4⟩
    have hinj : Function.Injective (fun t : ℝ ↦ planeL1Pt (z 0) (z 1 - t)) := fun _ _ h ↦ by
      have := congrArg (fun u : PlaneL1 ↦ u 1) h; simp only [planeL1Pt_one] at this; linarith
    refine ((Set.Ici_infinite (0 : ℝ)).image hinj.injOn).not_finite (hfin.subset ?_)
    rintro _ ⟨t, ht, rfl⟩
    rw [Set.mem_inter_iff, type2_pos_slope_mem_iff hx hy heq_pq,
      type2_neg_slope_mem_iff hrx hry heq_rs]
    simp only [planeL1Pt_zero, planeL1Pt_one]
    exact ⟨Or.inr (Or.inr ⟨h1, by linarith [Set.mem_Ici.mp ht]⟩),
      Or.inl ⟨h3, by linarith [Set.mem_Ici.mp ht]⟩⟩
  have hqB_B : ∀ z : PlaneL1, ¬ (q 0 ≤ z 0 ∧ z 1 ≤ p 1 ∧ s 0 ≤ z 0 ∧ r 1 ≤ z 1) := by
    rintro z ⟨h1, h2, h3, h4⟩
    have hinj : Function.Injective (fun t : ℝ ↦ planeL1Pt (z 0 + t) (z 1)) := fun _ _ h ↦ by
      have := congrArg (fun u : PlaneL1 ↦ u 0) h; simp only [planeL1Pt_zero] at this; linarith
    refine ((Set.Ici_infinite (0 : ℝ)).image hinj.injOn).not_finite (hfin.subset ?_)
    rintro _ ⟨t, ht, rfl⟩
    rw [Set.mem_inter_iff, type2_pos_slope_mem_iff hx hy heq_pq,
      type2_neg_slope_mem_iff hrx hry heq_rs]
    simp only [planeL1Pt_zero, planeL1Pt_one]
    exact ⟨Or.inr (Or.inr ⟨by linarith [Set.mem_Ici.mp ht], h2⟩),
      Or.inr (Or.inr ⟨by linarith [Set.mem_Ici.mp ht], h4⟩)⟩
  have hseg_both : ∀ z ∈ bisector p q ∩ bisector r s,
      z 0 + z 1 = p 0 + q 1 ∧ z 0 - z 1 = r 0 - s 1 := fun z ⟨hpq, hrs⟩ ↦ by
    rw [type2_pos_slope_mem_iff hx hy heq_pq] at hpq
    rw [type2_neg_slope_mem_iff hrx hry heq_rs] at hrs
    have hinj_m : Function.Injective (fun t : ℝ ↦ planeL1Pt (z 0 - t) (z 1 - t)) := fun _ _ h ↦
      by have := congrArg (fun u : PlaneL1 ↦ u 0) h; simp only [planeL1Pt_zero] at this; linarith
    have hinj_p : Function.Injective (fun t : ℝ ↦ planeL1Pt (z 0 + t) (z 1 + t)) := fun _ _ h ↦
      by have := congrArg (fun u : PlaneL1 ↦ u 0) h; simp only [planeL1Pt_zero] at this; linarith
    have hinj_am : Function.Injective (fun t : ℝ ↦ planeL1Pt (z 0 - t) (z 1 + t)) := fun _ _ h ↦
      by have := congrArg (fun u : PlaneL1 ↦ u 0) h; simp only [planeL1Pt_zero] at this; linarith
    have hinj_ap : Function.Injective (fun t : ℝ ↦ planeL1Pt (z 0 + t) (z 1 - t)) := fun _ _ h ↦
      by have := congrArg (fun u : PlaneL1 ↦ u 0) h; simp only [planeL1Pt_zero] at this; linarith
    rcases hpq with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ <;>
      rcases hrs with ⟨g1, g2⟩ | ⟨g1, g2, g3⟩ | ⟨g1, g2⟩
    · exact absurd ⟨h1, h2, g1, g2⟩ (hqA_A z)
    · have hz0_gt : r 0 < z 0 :=
        lt_of_le_of_ne g1 fun he ↦ hqA_A z ⟨h1, h2, he.symm.le, by linarith⟩
      have hz0_lt : z 0 < s 0 :=
        lt_of_le_of_ne g2 fun he ↦ hqA_B z ⟨h1, h2, he.symm.le, by linarith⟩
      by_cases hq1 : q 1 < z 1
      · have hδ : 0 < min (z 1 - q 1) (z 0 - r 0) :=
          lt_min (sub_pos.mpr hq1) (sub_pos.mpr hz0_gt)
        exfalso; refine ((Set.Icc_infinite hδ).image hinj_m.injOn).not_finite (hfin.subset ?_)
        rintro _ ⟨t, ⟨ht0, htδ⟩, rfl⟩
        have ht1 : t ≤ z 1 - q 1 := htδ.trans (min_le_left _ _)
        have ht2 : t ≤ z 0 - r 0 := htδ.trans (min_le_right _ _)
        rw [Set.mem_inter_iff, type2_pos_slope_mem_iff hx hy heq_pq,
          type2_neg_slope_mem_iff hrx hry heq_rs]
        simp only [planeL1Pt_zero, planeL1Pt_one]
        exact ⟨Or.inl ⟨by linarith, by linarith⟩,
          Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩)⟩
      · by_cases hp0 : z 0 < p 0
        · have hδ : 0 < min (p 0 - z 0) (s 0 - z 0) :=
            lt_min (sub_pos.mpr hp0) (sub_pos.mpr hz0_lt)
          exfalso; refine ((Set.Icc_infinite hδ).image hinj_p.injOn).not_finite (hfin.subset ?_)
          rintro _ ⟨t, ⟨ht0, htδ⟩, rfl⟩
          have ht1 : t ≤ p 0 - z 0 := htδ.trans (min_le_left _ _)
          have ht2 : t ≤ s 0 - z 0 := htδ.trans (min_le_right _ _)
          rw [Set.mem_inter_iff, type2_pos_slope_mem_iff hx hy heq_pq,
            type2_neg_slope_mem_iff hrx hry heq_rs]
          simp only [planeL1Pt_zero, planeL1Pt_one]
          exact ⟨Or.inl ⟨by linarith, by linarith⟩,
            Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩)⟩
        · exact ⟨by linarith, g3⟩
    · exact absurd ⟨h1, h2, g1, g2⟩ (hqA_B z)
    · have hz0_gt : p 0 < z 0 :=
        lt_of_le_of_ne h1 fun he ↦ hqA_A z ⟨he.symm.le, by linarith, g1, g2⟩
      have hz0_lt : z 0 < q 0 :=
        lt_of_le_of_ne h2 fun he ↦ hqB_A z ⟨he.symm.le, by linarith, g1, g2⟩
      by_cases hzs1 : z 1 < s 1
      · have hδ : 0 < min (s 1 - z 1) (z 0 - p 0) :=
          lt_min (sub_pos.mpr hzs1) (sub_pos.mpr hz0_gt)
        exfalso; refine ((Set.Icc_infinite hδ).image hinj_am.injOn).not_finite (hfin.subset ?_)
        rintro _ ⟨t, ⟨ht0, htδ⟩, rfl⟩
        have ht1 : t ≤ s 1 - z 1 := htδ.trans (min_le_left _ _)
        have ht2 : t ≤ z 0 - p 0 := htδ.trans (min_le_right _ _)
        rw [Set.mem_inter_iff, type2_pos_slope_mem_iff hx hy heq_pq,
          type2_neg_slope_mem_iff hrx hry heq_rs]
        simp only [planeL1Pt_zero, planeL1Pt_one]
        exact ⟨Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩),
          Or.inl ⟨by linarith, by linarith⟩⟩
      · by_cases hzr0 : z 0 < r 0
        · have hδ : 0 < min (r 0 - z 0) (q 0 - z 0) :=
            lt_min (sub_pos.mpr hzr0) (sub_pos.mpr hz0_lt)
          exfalso; refine ((Set.Icc_infinite hδ).image hinj_ap.injOn).not_finite (hfin.subset ?_)
          rintro _ ⟨t, ⟨ht0, htδ⟩, rfl⟩
          have ht1 : t ≤ r 0 - z 0 := htδ.trans (min_le_left _ _)
          have ht2 : t ≤ q 0 - z 0 := htδ.trans (min_le_right _ _)
          rw [Set.mem_inter_iff, type2_pos_slope_mem_iff hx hy heq_pq,
            type2_neg_slope_mem_iff hrx hry heq_rs]
          simp only [planeL1Pt_zero, planeL1Pt_one]
          exact ⟨Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩),
            Or.inl ⟨by linarith, by linarith⟩⟩
        · exact ⟨h3, by linarith⟩
    · exact ⟨h3, g3⟩
    · have hz0_gt : p 0 < z 0 :=
        lt_of_le_of_ne h1 fun he ↦ hqA_B z ⟨he.symm.le, by linarith, g1, g2⟩
      have hz0_lt : z 0 < q 0 :=
        lt_of_le_of_ne h2 fun he ↦ hqB_B z ⟨he.symm.le, by linarith, g1, g2⟩
      by_cases hzr1 : r 1 < z 1
      · have hδ : 0 < min (z 1 - r 1) (q 0 - z 0) :=
          lt_min (sub_pos.mpr hzr1) (sub_pos.mpr hz0_lt)
        exfalso; refine ((Set.Icc_infinite hδ).image hinj_ap.injOn).not_finite (hfin.subset ?_)
        rintro _ ⟨t, ⟨ht0, htδ⟩, rfl⟩
        have ht1 : t ≤ z 1 - r 1 := htδ.trans (min_le_left _ _)
        have ht2 : t ≤ q 0 - z 0 := htδ.trans (min_le_right _ _)
        rw [Set.mem_inter_iff, type2_pos_slope_mem_iff hx hy heq_pq,
          type2_neg_slope_mem_iff hrx hry heq_rs]
        simp only [planeL1Pt_zero, planeL1Pt_one]
        exact ⟨Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩),
          Or.inr (Or.inr ⟨by linarith, by linarith⟩)⟩
      · by_cases hzs0 : s 0 < z 0
        · have hδ : 0 < min (z 0 - s 0) (z 0 - p 0) :=
            lt_min (sub_pos.mpr hzs0) (sub_pos.mpr hz0_gt)
          exfalso; refine ((Set.Icc_infinite hδ).image hinj_am.injOn).not_finite (hfin.subset ?_)
          rintro _ ⟨t, ⟨ht0, htδ⟩, rfl⟩
          have ht1 : t ≤ z 0 - s 0 := htδ.trans (min_le_left _ _)
          have ht2 : t ≤ z 0 - p 0 := htδ.trans (min_le_right _ _)
          rw [Set.mem_inter_iff, type2_pos_slope_mem_iff hx hy heq_pq,
            type2_neg_slope_mem_iff hrx hry heq_rs]
          simp only [planeL1Pt_zero, planeL1Pt_one]
          exact ⟨Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩),
            Or.inr (Or.inr ⟨by linarith, by linarith⟩)⟩
        · exact ⟨h3, by linarith⟩
    · exact absurd ⟨h1, h2, g1, g2⟩ (hqB_A z)
    · have hz0_gt : r 0 < z 0 :=
        lt_of_le_of_ne g1 fun he ↦ hqB_A z ⟨h1, h2, he.symm.le, by linarith⟩
      have hz0_lt : z 0 < s 0 :=
        lt_of_le_of_ne g2 fun he ↦ hqB_B z ⟨h1, h2, he.symm.le, by linarith⟩
      by_cases hzp1 : z 1 < p 1
      · have hδ : 0 < min (p 1 - z 1) (s 0 - z 0) :=
          lt_min (sub_pos.mpr hzp1) (sub_pos.mpr hz0_lt)
        exfalso; refine ((Set.Icc_infinite hδ).image hinj_p.injOn).not_finite (hfin.subset ?_)
        rintro _ ⟨t, ⟨ht0, htδ⟩, rfl⟩
        have ht1 : t ≤ p 1 - z 1 := htδ.trans (min_le_left _ _)
        have ht2 : t ≤ s 0 - z 0 := htδ.trans (min_le_right _ _)
        rw [Set.mem_inter_iff, type2_pos_slope_mem_iff hx hy heq_pq,
          type2_neg_slope_mem_iff hrx hry heq_rs]
        simp only [planeL1Pt_zero, planeL1Pt_one]
        exact ⟨Or.inr (Or.inr ⟨by linarith, by linarith⟩),
          Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩)⟩
      · by_cases hzq0 : q 0 < z 0
        · have hδ : 0 < min (z 0 - q 0) (z 0 - r 0) :=
            lt_min (sub_pos.mpr hzq0) (sub_pos.mpr hz0_gt)
          exfalso; refine ((Set.Icc_infinite hδ).image hinj_m.injOn).not_finite (hfin.subset ?_)
          rintro _ ⟨t, ⟨ht0, htδ⟩, rfl⟩
          have ht1 : t ≤ z 0 - q 0 := htδ.trans (min_le_left _ _)
          have ht2 : t ≤ z 0 - r 0 := htδ.trans (min_le_right _ _)
          rw [Set.mem_inter_iff, type2_pos_slope_mem_iff hx hy heq_pq,
            type2_neg_slope_mem_iff hrx hry heq_rs]
          simp only [planeL1Pt_zero, planeL1Pt_one]
          exact ⟨Or.inr (Or.inr ⟨by linarith, by linarith⟩),
            Or.inr (Or.inl ⟨by linarith, by linarith, by linarith⟩)⟩
        · exact ⟨by linarith, g3⟩
    · exact absurd ⟨h1, h2, g1, g2⟩ (hqB_B z)
  obtain ⟨h1p, h1m⟩ := hseg_both z₁ hz1
  obtain ⟨h2p, h2m⟩ := hseg_both z₂ hz2
  exact hz (PiLp.ext (Fin.forall_fin_two.mpr ⟨by linarith, by linarith⟩))

private lemma not_finite_two_mem_of_isType2Pair {p q r s z₁ z₂ : PlaneL1}
    (h2 : IsType2Pair p q) (hfin : (bisector p q ∩ bisector r s).Finite) (hz : z₁ ≠ z₂)
    (hz1 : z₁ ∈ bisector p q ∩ bisector r s) (hz2 : z₂ ∈ bisector p q ∩ bisector r s) :
    False := by
  have hmain : ∀ {a b c d w₁ w₂ : PlaneL1}, a 0 < b 0 → a 1 < b 1 → b 0 - a 0 = b 1 - a 1 →
      (bisector a b ∩ bisector c d).Finite → w₁ ≠ w₂ →
      w₁ ∈ bisector a b ∩ bisector c d → w₂ ∈ bisector a b ∩ bisector c d → False := by
    intro a b c d w₁ w₂ ha0 ha1 heq hf hw hw1 hw2
    by_cases hc0 : c 0 = d 0
    · exact not_finite_two_mem_of_eq_zero hc0 (Set.inter_comm _ _ ▸ hf) hw
        ⟨hw1.2, hw1.1⟩ ⟨hw2.2, hw2.1⟩
    · by_cases hc1 : c 1 = d 1
      · exact not_finite_two_mem_of_eq_one hc1 (Set.inter_comm _ _ ▸ hf) hw
          ⟨hw1.2, hw1.1⟩ ⟨hw2.2, hw2.1⟩
      · have hc_t1 : |c 0 - d 0| ≠ |c 1 - d 1| → IsType1Pair c d := fun hne ↦
          ⟨abs_pos.mpr (sub_ne_zero.mpr hc0), abs_pos.mpr (sub_ne_zero.mpr hc1), hne⟩
        rcases lt_trichotomy |c 0 - d 0| |c 1 - d 1| with hh | h2cd | hv
        · obtain ⟨hf', hu, hu1, hu2⟩ :=
            linearIsometryEquiv_inter_finite_two planeL1Swap hf hw hw1 hw2
          exact not_finite_two_mem_type2_pos_vert
            (by simpa only [planeL1Swap_zero] using ha1)
            (by simpa only [planeL1Swap_one] using ha0)
            (by simpa only [planeL1Swap_zero, planeL1Swap_one] using heq.symm)
            ((isType1Pair_planeL1Swap_iff c d).mpr (hc_t1 hh.ne))
            ((isVerticalPair_planeL1Swap_iff c d).mpr hh) hf' hu hu1 hu2
        · rcases lt_or_gt_of_ne hc0 with hc0_lt | hc0_gt <;>
            rcases lt_or_gt_of_ne hc1 with hc1_lt | hc1_gt
          · have heqcd : d 0 - c 0 = d 1 - c 1 := by
              rw [abs_of_neg (sub_neg.mpr hc0_lt), abs_of_neg (sub_neg.mpr hc1_lt)] at h2cd
              linarith
            have hinj : Function.Injective (fun t : ℝ ↦ planeL1Pt (min (a 0) (c 0) - t)
                (max (b 1) (d 1))) := fun _ _ h ↦ by
              have := congrArg (fun u : PlaneL1 ↦ u 0) h; simp only [planeL1Pt_zero] at this
              linarith
            refine ((Set.Ici_infinite (0 : ℝ)).image hinj.injOn).not_finite (hf.subset ?_)
            rintro _ ⟨t, ht, rfl⟩
            rw [Set.mem_inter_iff, type2_pos_slope_mem_iff ha0 ha1 heq,
              type2_pos_slope_mem_iff hc0_lt hc1_lt heqcd]
            simp only [planeL1Pt_zero, planeL1Pt_one]
            exact ⟨Or.inl ⟨by linarith [min_le_left (a 0) (c 0), Set.mem_Ici.mp ht],
                le_max_left (b 1) (d 1)⟩,
              Or.inl ⟨by linarith [min_le_right (a 0) (c 0), Set.mem_Ici.mp ht],
                le_max_right (b 1) (d 1)⟩⟩
          · have heqcd : d 0 - c 0 = c 1 - d 1 := by
              rw [abs_of_neg (sub_neg.mpr hc0_lt), abs_of_pos (sub_pos.mpr hc1_gt)] at h2cd
              linarith
            exact not_finite_two_mem_type2_pos_type2_neg ha0 ha1 heq hc0_lt hc1_gt heqcd
              hf hw hw1 hw2
          · have heqcd : c 0 - d 0 = d 1 - c 1 := by
              rw [abs_of_pos (sub_pos.mpr hc0_gt), abs_of_neg (sub_neg.mpr hc1_lt)] at h2cd
              linarith
            rw [bisector_comm c d] at hf hw1 hw2
            exact not_finite_two_mem_type2_pos_type2_neg ha0 ha1 heq hc0_gt hc1_lt heqcd
              hf hw hw1 hw2
          · have heqcd : c 0 - d 0 = c 1 - d 1 := by
              rw [abs_of_pos (sub_pos.mpr hc0_gt), abs_of_pos (sub_pos.mpr hc1_gt)] at h2cd
              linarith
            have hinj : Function.Injective (fun t : ℝ ↦ planeL1Pt (min (a 0) (d 0) - t)
                (max (b 1) (c 1))) := fun _ _ h ↦ by
              have := congrArg (fun u : PlaneL1 ↦ u 0) h; simp only [planeL1Pt_zero] at this
              linarith
            refine ((Set.Ici_infinite (0 : ℝ)).image hinj.injOn).not_finite (hf.subset ?_)
            rintro _ ⟨t, ht, rfl⟩
            rw [Set.mem_inter_iff, type2_pos_slope_mem_iff ha0 ha1 heq, bisector_comm c d,
              type2_pos_slope_mem_iff hc0_gt hc1_gt heqcd]
            simp only [planeL1Pt_zero, planeL1Pt_one]
            exact ⟨Or.inl ⟨by linarith [min_le_left (a 0) (d 0), Set.mem_Ici.mp ht],
                le_max_left (b 1) (c 1)⟩,
              Or.inl ⟨by linarith [min_le_right (a 0) (d 0), Set.mem_Ici.mp ht],
                le_max_right (b 1) (c 1)⟩⟩
        · exact not_finite_two_mem_type2_pos_vert ha0 ha1 heq (hc_t1 hv.ne') hv hf hw hw1 hw2
  have h2_0 := h2.1; have h2eq := h2.2
  rw [deltaX_apply] at h2_0; rw [deltaX_apply, deltaY_apply] at h2eq
  have hp0 : p 0 ≠ q 0 := sub_ne_zero.mp (abs_pos.mp h2_0)
  have hp1 : p 1 ≠ q 1 := sub_ne_zero.mp (abs_pos.mp (h2eq ▸ h2_0))
  rcases lt_or_gt_of_ne hp0 with hx0 | hx0 <;> rcases lt_or_gt_of_ne hp1 with hy1 | hy1
  · exact hmain hx0 hy1 (by rw [abs_of_neg (sub_neg.mpr hx0),
      abs_of_neg (sub_neg.mpr hy1)] at h2eq; linarith) hfin hz hz1 hz2
  · obtain ⟨hf', hw, hw1, hw2⟩ :=
      linearIsometryEquiv_inter_finite_two planeL1FlipY hfin hz hz1 hz2
    have heq' : planeL1FlipY q 0 - planeL1FlipY p 0 = planeL1FlipY q 1 - planeL1FlipY p 1 := by
      rw [abs_of_neg (sub_neg.mpr hx0), abs_of_pos (sub_pos.mpr hy1)] at h2eq
      simp only [planeL1FlipY_zero, planeL1FlipY_one]; linarith
    exact hmain (show planeL1FlipY p 0 < planeL1FlipY q 0 from hx0)
      (show planeL1FlipY p 1 < planeL1FlipY q 1 from neg_lt_neg hy1) heq' hf' hw hw1 hw2
  · obtain ⟨hf', hw, hw1, hw2⟩ :=
      linearIsometryEquiv_inter_finite_two planeL1FlipY hfin hz hz1 hz2
    rw [bisector_comm (planeL1FlipY p) (planeL1FlipY q)] at hf' hw1 hw2
    have heq' : planeL1FlipY p 0 - planeL1FlipY q 0 = planeL1FlipY p 1 - planeL1FlipY q 1 := by
      rw [abs_of_pos (sub_pos.mpr hx0), abs_of_neg (sub_neg.mpr hy1)] at h2eq
      simp only [planeL1FlipY_zero, planeL1FlipY_one]; linarith
    exact hmain (show planeL1FlipY q 0 < planeL1FlipY p 0 from hx0)
      (show planeL1FlipY q 1 < planeL1FlipY p 1 from neg_lt_neg hy1) heq' hf' hw hw1 hw2
  · rw [bisector_comm p q] at hfin hz1 hz2
    exact hmain hx0 hy1 (by rw [abs_of_pos (sub_pos.mpr hx0),
      abs_of_pos (sub_pos.mpr hy1)] at h2eq; linarith) hfin hz hz1 hz2

/-- Whenever the intersection of two planar $\ell_1$ bisectors `bisector p q` and `bisector r s`
is finite and contains two distinct points `z₁ ≠ z₂`, both `(p, q)` and `(r, s)` are Type 1 pairs.
-/
theorem isType1Pair_of_finite_two_mem_bisector_inter {p q r s z₁ z₂ : PlaneL1}
    (hfin : (bisector p q ∩ bisector r s).Finite) (hz : z₁ ≠ z₂)
    (hz1 : z₁ ∈ bisector p q ∩ bisector r s) (hz2 : z₂ ∈ bisector p q ∩ bisector r s) :
    IsType1Pair p q ∧ IsType1Pair r s := by
  have single : ∀ {a b c d : PlaneL1}, (bisector a b ∩ bisector c d).Finite →
      z₁ ∈ bisector a b ∩ bisector c d → z₂ ∈ bisector a b ∩ bisector c d →
      IsType1Pair a b := fun {a b c d} hf h1 h2 ↦ by
    rw [isType1Pair_iff]
    refine ⟨abs_pos.mpr (sub_ne_zero.mpr fun h0 ↦ not_finite_two_mem_of_eq_zero h0 hf hz h1 h2),
      abs_pos.mpr (sub_ne_zero.mpr fun h1' ↦ not_finite_two_mem_of_eq_one h1' hf hz h1 h2),
      fun heq' ↦ not_finite_two_mem_of_isType2Pair
        ⟨abs_pos.mpr (sub_ne_zero.mpr fun h0 ↦ not_finite_two_mem_of_eq_zero h0 hf hz h1 h2),
          by rw [deltaX_apply, deltaY_apply]; exact heq'⟩ hf hz h1 h2⟩
  exact ⟨single hfin hz1 hz2,
    single (Set.inter_comm _ _ ▸ hfin) ⟨hz1.2, hz1.1⟩ ⟨hz2.2, hz2.1⟩⟩

/-- Whenever two planar $\ell_1$ bisectors `bisector p q` and `bisector r s` intersect in
precisely two distinct points `{z₁, z₂}`, both `(p, q)` and `(r, s)` are Type 1 pairs. -/
theorem isType1Pair_of_bisector_inter_two {p q r s z₁ z₂ : PlaneL1} (hz : z₁ ≠ z₂)
    (heq : bisector p q ∩ bisector r s = {z₁, z₂}) : IsType1Pair p q ∧ IsType1Pair r s :=
  isType1Pair_of_finite_two_mem_bisector_inter (by rw [heq]; simp) hz
    (heq ▸ Or.inl rfl) (heq ▸ Or.inr rfl)

end Papers.arxiv_2202_03185
