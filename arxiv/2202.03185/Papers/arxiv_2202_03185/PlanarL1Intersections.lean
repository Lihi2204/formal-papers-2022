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

public import Mathlib.Data.Set.Card
public import Papers.arxiv_2202_03185.PlanarL1Types
import Mathlib.Topology.Order.IntermediateValue

/-!
# Intersections of Planar $\ell_1$ Boundary Hypersurfaces

Formalization of the first part of Section 4.2 (, lines 713–861) and
Appendices A.1–A.3 (, , , lines 1720–1996)
of `arXiv:2202.03185v2` under standard Lean axioms:
* Trichotomy of pairwise intersections of planar $\ell_1$ bisectors into empty, singleton,
  two-point, or infinite sets, refined vertical-horizontal intersection properties, and explicit
  Type 1 witnesses realizing all four intersection regimes.
* Generic perturbation existence of Type 1 representations whose distinct boundary hypersurfaces
  intersect in finitely many and at most two points.
* General norm-bisector triple intersection identities, planar $\ell_1$ triangle bisector
  intersections, and common-endpoint intersection bounds.

## Main declarations

- `Papers.arxiv_2202_03185.bisector_inter_trichotomy`,
  `Papers.arxiv_2202_03185.boundaryHypersurface_inter_trichotomy`,
  `Papers.arxiv_2202_03185.bisector_inter_ncard_le_two_of_finite`,
  `Papers.arxiv_2202_03185.bisector_inter_nonempty_of_vertical_horizontal`,
  `Papers.arxiv_2202_03185.bisector_inter_unique_or_infinite_of_vertical_horizontal`.
- `Papers.arxiv_2202_03185.exists_isType1Rep_inter_ncard_le_two`,
  `Papers.arxiv_2202_03185.exists_isVoterEuclideanRep_inter_ncard_le_two`.
- `Papers.arxiv_2202_03185.bisector_inter_three_perm`,
  `Papers.arxiv_2202_03185.boundaryHypersurface_inter_three_perm`,
  `Papers.arxiv_2202_03185.bisector_pairwise_inter_empty_of_all_vertical_or_horizontal`,
  `Papers.arxiv_2202_03185.existsUnique_mem_bisector_inter_of_mixed`.
- `Papers.arxiv_2202_03185.subsingleton_bisector_inter_of_isType1Pair`,
  `Papers.arxiv_2202_03185.ncard_bisector_inter_le_one_of_isType1Pair`,
  `Papers.arxiv_2202_03185.pairwise_ne_of_two_mem_boundaryHypersurface_inter`.

## Source correspondence

- `main.tex` (lines 713–861 and 1720–1996):
  - , , :
    `bisector_inter_trichotomy`, `boundaryHypersurface_inter_trichotomy`,
    `bisector_inter_ncard_le_two_of_finite`, `bisector_inter_nonempty_of_vertical_horizontal`,
    `bisector_inter_unique_or_infinite_of_vertical_horizontal`,
    `exists_type1_bisector_inter_empty`, `exists_type1_bisector_inter_unique`,
    `exists_type1_bisector_inter_pair`, `exists_type1_bisector_inter_infinite`.
  - : `exists_isType1Rep_inter_ncard_le_two`,
    `exists_isVoterEuclideanRep_inter_ncard_le_two`.
  - : `bisector_inter_three_eq_left`, `bisector_inter_three_eq_mid`,
    `bisector_inter_three_eq_right`, `bisector_inter_three_perm`,
    `boundaryHypersurface_inter_three_perm`.
  - , :
    `bisector_pairwise_inter_empty_of_vertical`, `bisector_pairwise_inter_empty_of_horizontal`,
    `bisector_pairwise_inter_empty_of_all_vertical_or_horizontal`,
    `existsUnique_mem_bisector_inter_of_mixed`.
  - , : `subsingleton_bisector_inter_of_isType1Pair`,
    `ncard_bisector_inter_le_one_of_isType1Pair`,
    `pairwise_ne_of_two_mem_boundaryHypersurface_inter`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2202_03185

/-! ### Internal Clamping, Coordinate Swap, and Planar $\ell_1$ Bisector Graphs -/

private def clampVal (a b y : ℝ) : ℝ := max a (min b y)

private lemma clampVal_mono (a b : ℝ) : Monotone (clampVal a b) :=
  fun _ _ h ↦ max_le_max_left a (min_le_min_left b h)

private lemma clampVal_sub_le (a b : ℝ) {y₁ y₂ : ℝ} (h : y₁ ≤ y₂) :
    clampVal a b y₂ - clampVal a b y₁ ≤ y₂ - y₁ := by
  dsimp only [clampVal]
  rcases le_total a (min b y₂) with h2 | h2
  · rw [max_eq_right h2]
    rcases le_total b y₁ with hb1 | hb1
    · rw [min_eq_left (hb1.trans h), min_eq_left hb1]; linarith [le_max_right a b]
    · rw [min_eq_right hb1]; linarith [min_le_right b y₂, le_max_right a y₁]
  · rw [max_eq_left h2]; linarith [le_max_left a (min b y₁)]

private lemma abs_clampVal_sub_le (a b y₁ y₂ : ℝ) :
    |clampVal a b y₁ - clampVal a b y₂| ≤ |y₁ - y₂| := by
  rcases le_total y₁ y₂ with h | h
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (clampVal_mono a b h)),
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]; exact clampVal_sub_le a b h
  · rw [abs_of_nonneg (sub_nonneg.mpr (clampVal_mono a b h)), abs_of_nonneg (sub_nonneg.mpr h)]
    exact clampVal_sub_le a b h

private lemma abs_sub_abs_eq_clampVal {a b : ℝ} (hab : a ≤ b) (y : ℝ) :
    (|y - b| - |y - a|) / 2 = (a + b) / 2 - clampVal a b y := by
  dsimp only [clampVal]
  rcases le_total y a with hya | hay
  · rw [min_eq_right (hya.trans hab), max_eq_left hya,
      abs_of_nonpos (sub_nonpos.mpr (hya.trans hab)), abs_of_nonpos (sub_nonpos.mpr hya)]; ring
  · rcases le_total y b with hyb | hby
    · rw [min_eq_right hyb, max_eq_right hay, abs_of_nonpos (sub_nonpos.mpr hyb),
        abs_of_nonneg (sub_nonneg.mpr hay)]; ring
    · rw [min_eq_left hby, max_eq_right hab, abs_of_nonneg (sub_nonneg.mpr hby),
        abs_of_nonneg (sub_nonneg.mpr (hab.trans hby))]; ring

private lemma clampVal_diff_split {a₁ b₁ a₂ b₂ : ℝ} (h1 : a₁ ≤ b₁) (h2 : a₂ ≤ b₂)
    (ha : a₁ ≤ a₂) :
    (∀ ⦃y₁ y₂ : ℝ⦄, y₁ ≤ y₂ → y₂ ≤ b₁ →
      clampVal a₂ b₂ y₂ - clampVal a₁ b₁ y₂ ≤ clampVal a₂ b₂ y₁ - clampVal a₁ b₁ y₁) ∧
    (∀ ⦃y₁ y₂ : ℝ⦄, b₁ ≤ y₁ → y₁ ≤ y₂ →
      clampVal a₂ b₂ y₁ - clampVal a₁ b₁ y₁ ≤ clampVal a₂ b₂ y₂ - clampVal a₁ b₁ y₂) := by
  have cL : ∀ {a b y : ℝ}, y ≤ a → a ≤ b → clampVal a b y = a := fun hy hb ↦ by
    simp only [clampVal, min_eq_right (hy.trans hb), max_eq_left hy]
  have cM : ∀ {a b y : ℝ}, a ≤ y → y ≤ b → clampVal a b y = y := fun ha' hb' ↦ by
    simp only [clampVal, min_eq_right hb', max_eq_right ha']
  have cR : ∀ {a b y : ℝ}, a ≤ b → b ≤ y → clampVal a b y = b := fun ha' hb' ↦ by
    simp only [clampVal, min_eq_left hb', max_eq_right ha']
  refine ⟨fun y₁ y₂ hy hyb ↦ ?_, fun y₁ y₂ hby hy ↦ ?_⟩
  · have hstep : ∀ u v : ℝ, u ≤ v → v ≤ b₁ → (v ≤ a₂ ∨ a₂ ≤ u) →
        clampVal a₂ b₂ v - clampVal a₁ b₁ v ≤ clampVal a₂ b₂ u - clampVal a₁ b₁ u := by
      rintro u v huv hvb (hva | hau)
      · rw [cL (huv.trans hva) h2, cL hva h2]; linarith [clampVal_mono a₁ b₁ huv]
      · rw [cM (ha.trans hau) (huv.trans hvb), cM (ha.trans (hau.trans huv)) hvb]
        linarith [clampVal_sub_le a₂ b₂ huv]
    rcases le_total y₂ a₂ with hya | hay
    · exact hstep y₁ y₂ hy hyb (Or.inl hya)
    · rcases le_total a₂ y₁ with hay1 | hya1
      · exact hstep y₁ y₂ hy hyb (Or.inr hay1)
      · linarith [hstep y₁ a₂ hya1 (hay.trans hyb) (Or.inl le_rfl),
          hstep a₂ y₂ hay hyb (Or.inr le_rfl)]
  · rw [cR h1 hby, cR h1 (hby.trans hy)]; linarith [clampVal_mono a₂ b₂ hy]

private lemma subsingleton_of_ordConvex_not_infinite {T : Set ℝ}
    (hconv : ∀ x ∈ T, ∀ z ∈ T, x ≤ z → Set.Icc x z ⊆ T) (hfin : ¬ T.Infinite) :
    T.Subsingleton := fun x hx y hy ↦ by
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · exact absurd ((Set.Icc_infinite hlt).mono (hconv x hx y hy hlt.le)) hfin
  · rfl
  · exact absurd ((Set.Icc_infinite hgt).mono (hconv y hy x hx hgt.le)) hfin

private def RealTriProp (T : Set ℝ) : Prop :=
  T = ∅ ∨ (∃! y : ℝ, y ∈ T) ∨ (∃ y₁ y₂ : ℝ, y₁ ≠ y₂ ∧ T = {y₁, y₂}) ∨ T.Infinite

private lemma real_trichotomy_of_split {T : Set ℝ} (m : ℝ)
    (h1 : ∀ x ∈ T ∩ Set.Iic m, ∀ z ∈ T ∩ Set.Iic m, x ≤ z → Set.Icc x z ⊆ T ∩ Set.Iic m)
    (h2 : ∀ x ∈ T ∩ Set.Ici m, ∀ z ∈ T ∩ Set.Ici m, x ≤ z → Set.Icc x z ⊆ T ∩ Set.Ici m) :
    RealTriProp T := by
  by_cases hinf : T.Infinite
  · exact Or.inr (Or.inr (Or.inr hinf))
  have hs1 := subsingleton_of_ordConvex_not_infinite h1 fun h ↦ hinf (h.mono Set.inter_subset_left)
  have hs2 := subsingleton_of_ordConvex_not_infinite h2 fun h ↦ hinf (h.mono Set.inter_subset_left)
  have hunion : T = (T ∩ Set.Iic m) ∪ (T ∩ Set.Ici m) := Set.ext fun y ↦
    ⟨fun hy ↦ (le_total y m).elim (fun hm ↦ Or.inl ⟨hy, hm⟩) (fun hm ↦ Or.inr ⟨hy, hm⟩),
     fun h ↦ h.elim And.left And.left⟩
  rw [hunion]
  rcases hs1.eq_empty_or_singleton with hL | ⟨a, hL⟩ <;>
    rcases hs2.eq_empty_or_singleton with hR | ⟨b, hR⟩ <;> rw [hL, hR]
  · exact Or.inl (Set.empty_union _)
  · exact Or.inr (Or.inl ⟨b, by simp⟩)
  · exact Or.inr (Or.inl ⟨a, by simp⟩)
  · by_cases hab : a = b
    · subst hab; exact Or.inr (Or.inl ⟨a, by simp⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨a, b, hab, Set.singleton_union⟩))

private lemma mem_bisector_swap_iff (p q z : PlaneL1) :
    planeL1Swap z ∈ bisector (planeL1Swap p) (planeL1Swap q) ↔ z ∈ bisector p q := by
  rw [← image_planeL1Swap_bisector]; exact planeL1Swap.injective.mem_set_image

private lemma isVerticalPair_ne_zero {p q : PlaneL1} (hv : IsVerticalPair p q) : p 0 ≠ q 0 := by
  intro heq; rw [isVerticalPair_iff, heq, sub_self, abs_zero] at hv
  linarith [abs_nonneg (p 1 - q 1)]

private lemma vertBisectorX_eq_clampVal (p q : PlaneL1) (h0 : p 0 ≠ q 0) :
    (0 ≤ (p 0 - q 0) * (p 1 - q 1) ∧ ∀ y, vertBisectorX p q y =
      (p 0 + q 0 + p 1 + q 1) / 2 - clampVal (min (p 1) (q 1)) (max (p 1) (q 1)) y) ∨
    ((p 0 - q 0) * (p 1 - q 1) ≤ 0 ∧ ∀ y, vertBisectorX p q y =
      (p 0 + q 0 - p 1 - q 1) / 2 + clampVal (min (p 1) (q 1)) (max (p 1) (q 1)) y) := by
  have hgt : q 0 < p 0 → ∀ y, vertBisectorX p q y = (p 0 + q 0 + |p 1 - y| - |q 1 - y|) / 2 :=
    fun h y ↦ by rw [vertBisectorX_def]; simp [not_lt.mpr h.le, h]
  rcases lt_or_gt_of_ne h0 with hlt | hgt' <;> rcases le_total (p 1) (q 1) with hy | hy
  · exact Or.inl ⟨mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hlt.le) (sub_nonpos.mpr hy),
      fun y ↦ by rw [vertBisectorX_of_lt hlt, min_eq_left hy, max_eq_right hy,
        abs_sub_comm (q 1) y, abs_sub_comm (p 1) y]; linarith [abs_sub_abs_eq_clampVal hy y]⟩
  · exact Or.inr ⟨mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hlt.le) (sub_nonneg.mpr hy),
      fun y ↦ by rw [vertBisectorX_of_lt hlt, min_eq_right hy, max_eq_left hy,
        abs_sub_comm (q 1) y, abs_sub_comm (p 1) y]; linarith [abs_sub_abs_eq_clampVal hy y]⟩
  · exact Or.inr ⟨mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hgt'.le) (sub_nonpos.mpr hy),
      fun y ↦ by rw [hgt hgt' y, min_eq_left hy, max_eq_right hy,
        abs_sub_comm (p 1) y, abs_sub_comm (q 1) y]; linarith [abs_sub_abs_eq_clampVal hy y]⟩
  · exact Or.inl ⟨mul_nonneg (sub_nonneg.mpr hgt'.le) (sub_nonneg.mpr hy),
      fun y ↦ by rw [hgt hgt' y, min_eq_right hy, max_eq_left hy,
        abs_sub_comm (p 1) y, abs_sub_comm (q 1) y]; linarith [abs_sub_abs_eq_clampVal hy y]⟩

private lemma abs_vertBisectorX_sub_le {p q : PlaneL1} (h0 : p 0 ≠ q 0) (y₁ y₂ : ℝ) :
    |vertBisectorX p q y₁ - vertBisectorX p q y₂| ≤ |y₁ - y₂| := by
  rcases vertBisectorX_eq_clampVal p q h0 with ⟨_, hf⟩ | ⟨_, hf⟩ <;> rw [hf y₁, hf y₂]
  · simpa only [show ∀ a b c : ℝ, a - b - (a - c) = -(b - c) by intros; ring, abs_neg] using
      abs_clampVal_sub_le (min (p 1) (q 1)) (max (p 1) (q 1)) y₁ y₂
  · simpa only [show ∀ a b c : ℝ, a + b - (a + c) = b - c by intros; ring] using
      abs_clampVal_sub_le (min (p 1) (q 1)) (max (p 1) (q 1)) y₁ y₂

private noncomputable def horizBisectorY (p q : PlaneL1) (x : ℝ) : ℝ :=
  vertBisectorX (planeL1Swap p) (planeL1Swap q) x

private lemma mem_bisector_iff_horizBisectorY {p q : PlaneL1} (hh : IsHorizontalPair p q)
    (z : PlaneL1) : z ∈ bisector p q ↔ z 1 = horizBisectorY p q (z 0) := by
  rw [← mem_bisector_swap_iff,
    mem_bisector_iff_vertBisectorX ((isVerticalPair_planeL1Swap_iff p q).mpr hh)]
  simp only [planeL1Swap_zero, planeL1Swap_one, horizBisectorY]

private lemma plane_trichotomy_of_real_graph (S : Set PlaneL1) (g : ℝ → PlaneL1)
    (π : PlaneL1 → ℝ) (hleft : ∀ t, π (g t) = t) (hproj : ∀ z ∈ S, z = g (π z))
    (htri : RealTriProp { t : ℝ | g t ∈ S }) :
    S = ∅ ∨ (∃! z, z ∈ S) ∨ (∃ z₁ z₂, z₁ ≠ z₂ ∧ S = {z₁, z₂}) ∨ S.Infinite := by
  have hinj : Function.Injective g := fun t₁ t₂ h ↦ by simpa only [hleft] using congrArg π h
  have hS : S = g '' { t : ℝ | g t ∈ S } := Set.ext fun z ↦
    ⟨fun hz ↦ ⟨π z, by change g (π z) ∈ S; rwa [← hproj z hz], (hproj z hz).symm⟩,
     by rintro ⟨t, ht, rfl⟩; exact ht⟩
  rw [hS]; rcases htri with hemp | ⟨t, ht, hu⟩ | ⟨t₁, t₂, hne, hpair⟩ | hinf
  · exact Or.inl (by simp [hemp])
  · exact Or.inr (Or.inl ⟨g t, Set.mem_image_of_mem g ht, by rintro _ ⟨s, hs, rfl⟩; rw [hu s hs]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨g t₁, g t₂, hinj.ne hne, by rw [hpair]; simp⟩))
  · exact Or.inr (Or.inr (Or.inr (hinf.image hinj.injOn)))

/-! ### Trichotomy of Pairwise Bisector Intersections and Concrete Witnesses -/

private lemma ordConvex_zeroSet_of_mono_or_anti {ψ : ℝ → ℝ} {I : Set ℝ}
    (hI : ∀ x ∈ I, ∀ z ∈ I, x ≤ z → Set.Icc x z ⊆ I)
    (hm : (∀ ⦃u v : ℝ⦄, u ∈ I → v ∈ I → u ≤ v → ψ u ≤ ψ v) ∨
      (∀ ⦃u v : ℝ⦄, u ∈ I → v ∈ I → u ≤ v → ψ v ≤ ψ u)) :
    ∀ x ∈ { y : ℝ | ψ y = 0 } ∩ I, ∀ z ∈ { y : ℝ | ψ y = 0 } ∩ I, x ≤ z →
      Set.Icc x z ⊆ { y : ℝ | ψ y = 0 } ∩ I := by
  rintro x ⟨hx0, hxI⟩ z ⟨hz0, hzI⟩ hxz y ⟨hxy, hyz⟩
  have hyI := hI x hxI z hzI hxz ⟨hxy, hyz⟩
  refine ⟨?_, hyI⟩; change ψ y = 0; change ψ x = 0 at hx0; change ψ z = 0 at hz0
  rcases hm with hmono | hanti
  · linarith [hmono hxI hyI hxy, hmono hyI hzI hyz]
  · linarith [hanti hxI hyI hxy, hanti hyI hzI hyz]

private lemma zeroSet_trichotomy_of_clampVal_same_sign (C a₁ b₁ a₂ b₂ : ℝ)
    (h1 : a₁ ≤ b₁) (h2 : a₂ ≤ b₂) :
    RealTriProp { y : ℝ | C + (clampVal a₂ b₂ y - clampVal a₁ b₁ y) = 0 } := by
  have ofPair : ∀ {u₁ v₁ u₂ v₂ : ℝ}, u₁ ≤ v₁ → u₂ ≤ v₂ → u₁ ≤ u₂ → ∀ s : ℝ, s = 1 ∨ s = -1 →
      RealTriProp { y : ℝ | C + s * (clampVal u₂ v₂ y - clampVal u₁ v₁ y) = 0 } := by
    intro u₁ v₁ u₂ v₂ hu₁ hu₂ ha s hs
    obtain ⟨hL, hR⟩ := clampVal_diff_split hu₁ hu₂ ha
    refine real_trichotomy_of_split v₁
      (ordConvex_zeroSet_of_mono_or_anti (fun _ _ _ hz _ _ hy ↦ hy.2.trans hz)
        (hs.elim (fun h ↦ Or.inr fun _ _ _ hv huv ↦ by subst h; linarith [hL huv hv])
          (fun h ↦ Or.inl fun _ _ _ hv huv ↦ by subst h; linarith [hL huv hv])))
      (ordConvex_zeroSet_of_mono_or_anti (fun _ hx _ _ _ _ hy ↦ hx.trans hy.1)
        (hs.elim (fun h ↦ Or.inl fun _ _ hu _ huv ↦ by subst h; linarith [hR hu huv])
          (fun h ↦ Or.inr fun _ _ hu _ huv ↦ by subst h; linarith [hR hu huv])))
  rcases le_total a₁ a₂ with ha | ha
  · simpa only [one_mul] using ofPair h1 h2 ha 1 (Or.inl rfl)
  · simpa only [show ∀ x y : ℝ, C + -1 * (x - y) = C + (y - x) by intros; ring] using
      ofPair h2 h1 ha (-1) (Or.inr rfl)

private lemma trichotomy_vert_vert {p₁ q₁ p₂ q₂ : PlaneL1}
    (hv₁ : IsVerticalPair p₁ q₁) (hv₂ : IsVerticalPair p₂ q₂) :
    bisector p₁ q₁ ∩ bisector p₂ q₂ = ∅ ∨
      (∃! z, z ∈ bisector p₁ q₁ ∩ bisector p₂ q₂) ∨
      (∃ z₁ z₂, z₁ ≠ z₂ ∧ bisector p₁ q₁ ∩ bisector p₂ q₂ = {z₁, z₂}) ∨
      (bisector p₁ q₁ ∩ bisector p₂ q₂).Infinite := by
  let S := bisector p₁ q₁ ∩ bisector p₂ q₂
  let g : ℝ → PlaneL1 := fun y ↦ planeL1Pt (vertBisectorX p₁ q₁ y) y
  let ψ : ℝ → ℝ := fun y ↦ vertBisectorX p₁ q₁ y - vertBisectorX p₂ q₂ y
  have hproj : ∀ z ∈ S, z = g (z 1) := fun z hz ↦
    PiLp.ext (Fin.forall_fin_two.mpr ⟨(mem_bisector_iff_vertBisectorX hv₁ z).mp hz.1, rfl⟩)
  have hT_eq : { y : ℝ | g y ∈ S } = { y : ℝ | ψ y = 0 } := by
    ext y; change g y ∈ bisector p₁ q₁ ∩ bisector p₂ q₂ ↔ ψ y = 0
    rw [Set.mem_inter_iff, mem_bisector_iff_vertBisectorX hv₁, mem_bisector_iff_vertBisectorX hv₂]
    simp only [g, ψ, planeL1Pt_zero, planeL1Pt_one, true_and, sub_eq_zero]
  refine plane_trichotomy_of_real_graph S g (fun z ↦ z 1) (fun _ ↦ rfl) hproj ?_
  rw [hT_eq]
  have of_mono_anti : (Monotone ψ ∨ Antitone ψ) → RealTriProp { y : ℝ | ψ y = 0 } := fun h ↦
    real_trichotomy_of_split 0
      (ordConvex_zeroSet_of_mono_or_anti (fun _ _ _ hz _ _ hy ↦ hy.2.trans hz)
        (h.elim (fun hm ↦ Or.inl fun _ _ _ _ huv ↦ hm huv)
          (fun ha ↦ Or.inr fun _ _ _ _ huv ↦ ha huv)))
      (ordConvex_zeroSet_of_mono_or_anti (fun _ hx _ _ _ _ hy ↦ hx.trans hy.1)
        (h.elim (fun hm ↦ Or.inl fun _ _ _ _ huv ↦ hm huv)
          (fun ha ↦ Or.inr fun _ _ _ _ huv ↦ ha huv)))
  rcases vertBisectorX_eq_clampVal p₁ q₁ (isVerticalPair_ne_zero hv₁) with ⟨_, hf₁⟩ | ⟨_, hf₁⟩ <;>
    rcases vertBisectorX_eq_clampVal p₂ q₂ (isVerticalPair_ne_zero hv₂) with ⟨_, hf₂⟩ | ⟨_, hf₂⟩
  · have hψ : { y : ℝ | ψ y = 0 } = { y : ℝ | ((p₁ 0 + q₁ 0 + p₁ 1 + q₁ 1) / 2 -
        (p₂ 0 + q₂ 0 + p₂ 1 + q₂ 1) / 2) +
        (clampVal (min (p₂ 1) (q₂ 1)) (max (p₂ 1) (q₂ 1)) y -
          clampVal (min (p₁ 1) (q₁ 1)) (max (p₁ 1) (q₁ 1)) y) = 0 } := Set.ext fun y ↦ by
      dsimp [ψ]; rw [hf₁ y, hf₂ y]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    rw [hψ]; exact zeroSet_trichotomy_of_clampVal_same_sign _ _ _ _ _ min_le_max min_le_max
  · exact of_mono_anti (Or.inr fun u v huv ↦ by
      dsimp [ψ]; rw [hf₁ u, hf₂ u, hf₁ v, hf₂ v]
      linarith [clampVal_mono (min (p₁ 1) (q₁ 1)) (max (p₁ 1) (q₁ 1)) huv,
        clampVal_mono (min (p₂ 1) (q₂ 1)) (max (p₂ 1) (q₂ 1)) huv])
  · exact of_mono_anti (Or.inl fun u v huv ↦ by
      dsimp [ψ]; rw [hf₁ u, hf₂ u, hf₁ v, hf₂ v]
      linarith [clampVal_mono (min (p₁ 1) (q₁ 1)) (max (p₁ 1) (q₁ 1)) huv,
        clampVal_mono (min (p₂ 1) (q₂ 1)) (max (p₂ 1) (q₂ 1)) huv])
  · have hψ : { y : ℝ | ψ y = 0 } = { y : ℝ | ((p₁ 0 + q₁ 0 - p₁ 1 - q₁ 1) / 2 -
        (p₂ 0 + q₂ 0 - p₂ 1 - q₂ 1) / 2) +
        (clampVal (min (p₁ 1) (q₁ 1)) (max (p₁ 1) (q₁ 1)) y -
          clampVal (min (p₂ 1) (q₂ 1)) (max (p₂ 1) (q₂ 1)) y) = 0 } := Set.ext fun y ↦ by
      dsimp [ψ]; rw [hf₁ y, hf₂ y]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    rw [hψ]; exact zeroSet_trichotomy_of_clampVal_same_sign _ _ _ _ _ min_le_max min_le_max

private lemma trichotomy_horiz_horiz {p₁ q₁ p₂ q₂ : PlaneL1}
    (hh₁ : IsHorizontalPair p₁ q₁) (hh₂ : IsHorizontalPair p₂ q₂) :
    bisector p₁ q₁ ∩ bisector p₂ q₂ = ∅ ∨
      (∃! z, z ∈ bisector p₁ q₁ ∩ bisector p₂ q₂) ∨
      (∃ z₁ z₂, z₁ ≠ z₂ ∧ bisector p₁ q₁ ∩ bisector p₂ q₂ = {z₁, z₂}) ∨
      (bisector p₁ q₁ ∩ bisector p₂ q₂).Infinite := by
  have himg : bisector p₁ q₁ ∩ bisector p₂ q₂ =
      planeL1Swap '' (bisector (planeL1Swap p₁) (planeL1Swap q₁) ∩
        bisector (planeL1Swap p₂) (planeL1Swap q₂)) := by
    rw [Set.image_inter planeL1Swap.injective, image_planeL1Swap_bisector,
      image_planeL1Swap_bisector, planeL1Swap_planeL1Swap, planeL1Swap_planeL1Swap,
      planeL1Swap_planeL1Swap, planeL1Swap_planeL1Swap]
  rw [himg]
  rcases trichotomy_vert_vert ((isVerticalPair_planeL1Swap_iff p₁ q₁).mpr hh₁)
      ((isVerticalPair_planeL1Swap_iff p₂ q₂).mpr hh₂) with
      hemp | ⟨x, hx, hu⟩ | ⟨x₁, x₂, hne, heq⟩ | hinf
  · exact Or.inl (by rw [hemp, Set.image_empty])
  · exact Or.inr (Or.inl ⟨planeL1Swap x, Set.mem_image_of_mem _ hx,
      by rintro _ ⟨y, hy, rfl⟩; rw [hu y hy]⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨planeL1Swap x₁, planeL1Swap x₂, planeL1Swap.injective.ne hne,
      by rw [heq]; simp⟩))
  · exact Or.inr (Or.inr (Or.inr (hinf.image planeL1Swap.injective.injOn)))

/-- Any vertical $\ell_1$ bisector and any horizontal $\ell_1$ bisector have nonempty
intersection. -/
theorem bisector_inter_nonempty_of_vertical_horizontal {p₁ q₁ p₂ q₂ : PlaneL1}
    (hv : IsVerticalPair p₁ q₁) (hh : IsHorizontalPair p₂ q₂) :
    (bisector p₁ q₁ ∩ bisector p₂ q₂).Nonempty := by
  let F : ℝ → ℝ := fun y ↦ horizBisectorY p₂ q₂ (vertBisectorX p₁ q₁ y)
  have hvC : ∀ p q : PlaneL1, Continuous (vertBisectorX p q) := fun p q ↦ by
    rw [show vertBisectorX p q = _ from funext (vertBisectorX_def p q)]
    split_ifs <;> fun_prop
  have hcont : Continuous F := (hvC _ _).comp (hvC _ _)
  let a := min (p₂ 1) (q₂ 1); let b := max (p₂ 1) (q₂ 1)
  have hFb : ∀ y : ℝ, a < F y ∧ F y < b := fun y ↦ by
    simpa only [F, horizBisectorY, planeL1Swap_zero, a, b] using
      min_lt_vertBisectorX_and_lt_max ((isVerticalPair_planeL1Swap_iff p₂ q₂).mpr hh)
        (vertBisectorX p₁ q₁ y)
  have hmem : (0 : ℝ) ∈ Set.Icc (a - F a) (b - F b) :=
    ⟨by linarith [(hFb a).1], by linarith [(hFb b).2]⟩
  obtain ⟨y₀, _, hy₀⟩ := intermediate_value_Icc (min_le_max : a ≤ b)
    (continuous_id.sub hcont).continuousOn hmem
  refine ⟨planeL1Pt (vertBisectorX p₁ q₁ y₀) y₀,
    (mem_bisector_iff_vertBisectorX hv _).mpr rfl, ?_⟩
  rw [mem_bisector_iff_horizBisectorY hh]; change y₀ = F y₀
  linarith [show y₀ - F y₀ = 0 from hy₀]

/-- The intersection of a vertical $\ell_1$ bisector and a horizontal $\ell_1$ bisector is
either a unique point or infinite (never empty and never a finite set of two or more points). -/
theorem bisector_inter_unique_or_infinite_of_vertical_horizontal {p₁ q₁ p₂ q₂ : PlaneL1}
    (hv : IsVerticalPair p₁ q₁) (hh : IsHorizontalPair p₂ q₂) :
    (∃! z, z ∈ bisector p₁ q₁ ∩ bisector p₂ q₂) ∨
      (bisector p₁ q₁ ∩ bisector p₂ q₂).Infinite := by
  let S := bisector p₁ q₁ ∩ bisector p₂ q₂
  let g : ℝ → PlaneL1 := fun y ↦ planeL1Pt (vertBisectorX p₁ q₁ y) y
  let F : ℝ → ℝ := fun y ↦ horizBisectorY p₂ q₂ (vertBisectorX p₁ q₁ y)
  have hproj : ∀ z ∈ S, z = g (z 1) := fun z hz ↦
    PiLp.ext (Fin.forall_fin_two.mpr ⟨(mem_bisector_iff_vertBisectorX hv z).mp hz.1, rfl⟩)
  have hg_mem : ∀ y : ℝ, g y ∈ S ↔ F y = y := fun y ↦ by
    simp only [S, Set.mem_inter_iff, mem_bisector_iff_vertBisectorX hv,
      mem_bisector_iff_horizBisectorY hh, g, F, planeL1Pt_zero, planeL1Pt_one, true_and, eq_comm]
  have hne12 := isVerticalPair_ne_zero ((isVerticalPair_planeL1Swap_iff p₂ q₂).mpr hh)
  have hlip : ∀ y₁ y₂ : ℝ, |F y₁ - F y₂| ≤ |y₁ - y₂| := fun y₁ y₂ ↦
    (abs_vertBisectorX_sub_le hne12 _ _).trans
      (abs_vertBisectorX_sub_le (isVerticalPair_ne_zero hv) y₁ y₂)
  have hconv : ∀ y₁ ∈ { y : ℝ | F y = y }, ∀ y₂ ∈ { y : ℝ | F y = y }, y₁ ≤ y₂ →
      Set.Icc y₁ y₂ ⊆ { y : ℝ | F y = y } := fun y₁ hy₁ y₂ hy₂ _ y ⟨h1, h2⟩ ↦ by
    change F y = y; change F y₁ = y₁ at hy₁; change F y₂ = y₂ at hy₂
    have hle1 : |F y - y₁| ≤ y - y₁ := by
      have hl := hlip y y₁; rwa [hy₁, abs_of_nonneg (sub_nonneg.mpr h1)] at hl
    have hle2 : |y₂ - F y| ≤ y₂ - y := by
      have hl := hlip y₂ y; rwa [hy₂, abs_of_nonneg (sub_nonneg.mpr h2)] at hl
    linarith [(abs_le.mp hle1).2, (abs_le.mp hle2).2]
  have hinj : Function.Injective g := fun _ _ h ↦ congrArg (fun z : PlaneL1 ↦ z 1) h
  by_cases hinf : { y : ℝ | F y = y }.Infinite
  · exact Or.inr ((hinf.image hinj.injOn).mono (by rintro _ ⟨y, hy, rfl⟩; exact (hg_mem y).mpr hy))
  · have hsub := subsingleton_of_ordConvex_not_infinite hconv hinf
    obtain ⟨z₀, hz₀⟩ := bisector_inter_nonempty_of_vertical_horizontal hv hh
    refine Or.inl ⟨z₀, hz₀, fun z hz ↦ ?_⟩; dsimp only at hz
    have heq1 : z 1 = z₀ 1 :=
      hsub ((hg_mem (z 1)).mp (hproj z hz ▸ hz)) ((hg_mem (z₀ 1)).mp (hproj z₀ hz₀ ▸ hz₀))
    rw [hproj z hz, hproj z₀ hz₀, heq1]

/-- Every Type 1 pair in `PlaneL1` is either vertical or horizontal. -/
theorem IsType1Pair.isVerticalPair_or_isHorizontalPair {p q : PlaneL1} (h : IsType1Pair p q) :
    IsVerticalPair p q ∨ IsHorizontalPair p q :=
  (lt_or_gt_of_ne h.2.2).symm

/-- For any two vertical-or-horizontal pairs in `PlaneL1`, the intersection of their $\ell_1$
bisectors is empty, a singleton, a two-element set, or infinite. -/
theorem bisector_inter_trichotomy_of_vert_or_horiz {p₁ q₁ p₂ q₂ : PlaneL1}
    (h₁ : IsVerticalPair p₁ q₁ ∨ IsHorizontalPair p₁ q₁)
    (h₂ : IsVerticalPair p₂ q₂ ∨ IsHorizontalPair p₂ q₂) :
    bisector p₁ q₁ ∩ bisector p₂ q₂ = ∅ ∨
      (∃! z, z ∈ bisector p₁ q₁ ∩ bisector p₂ q₂) ∨
      (∃ z₁ z₂, z₁ ≠ z₂ ∧ bisector p₁ q₁ ∩ bisector p₂ q₂ = {z₁, z₂}) ∨
      (bisector p₁ q₁ ∩ bisector p₂ q₂).Infinite := by
  rcases h₁ with hv₁ | hh₁ <;> rcases h₂ with hv₂ | hh₂
  · exact trichotomy_vert_vert hv₁ hv₂
  · exact (bisector_inter_unique_or_infinite_of_vertical_horizontal hv₁ hh₂).elim
      (fun h ↦ Or.inr (Or.inl h)) (fun h ↦ Or.inr (Or.inr (Or.inr h)))
  · rw [Set.inter_comm]
    exact (bisector_inter_unique_or_infinite_of_vertical_horizontal hv₂ hh₁).elim
      (fun h ↦ Or.inr (Or.inl h)) (fun h ↦ Or.inr (Or.inr (Or.inr h)))
  · exact trichotomy_horiz_horiz hh₁ hh₂

/-- The intersection of two Type 1 planar $\ell_1$ bisectors is empty, a unique point, two
distinct points, or infinite. -/
theorem bisector_inter_trichotomy {p₁ q₁ p₂ q₂ : PlaneL1}
    (h₁ : IsType1Pair p₁ q₁) (h₂ : IsType1Pair p₂ q₂) :
    bisector p₁ q₁ ∩ bisector p₂ q₂ = ∅ ∨
      (∃! z, z ∈ bisector p₁ q₁ ∩ bisector p₂ q₂) ∨
      (∃ z₁ z₂, z₁ ≠ z₂ ∧ bisector p₁ q₁ ∩ bisector p₂ q₂ = {z₁, z₂}) ∨
      (bisector p₁ q₁ ∩ bisector p₂ q₂).Infinite :=
  bisector_inter_trichotomy_of_vert_or_horiz h₁.isVerticalPair_or_isHorizontalPair
    h₂.isVerticalPair_or_isHorizontalPair

/-- Candidate-indexed boundary hypersurface formulation of the planar $\ell_1$ intersection
trichotomy. -/
theorem boundaryHypersurface_inter_trichotomy {C : Type*} (f : C → PlaneL1)
    {c₁ c₂ c₃ c₄ : C} (h₁ : IsType1Pair (f c₁) (f c₂)) (h₂ : IsType1Pair (f c₃) (f c₄)) :
    boundaryHypersurface f c₁ c₂ ∩ boundaryHypersurface f c₃ c₄ = ∅ ∨
      (∃! z, z ∈ boundaryHypersurface f c₁ c₂ ∩ boundaryHypersurface f c₃ c₄) ∨
      (∃ z₁ z₂, z₁ ≠ z₂ ∧
        boundaryHypersurface f c₁ c₂ ∩ boundaryHypersurface f c₃ c₄ = {z₁, z₂}) ∨
      (boundaryHypersurface f c₁ c₂ ∩ boundaryHypersurface f c₃ c₄).Infinite :=
  bisector_inter_trichotomy h₁ h₂

/-- Whenever two vertical-or-horizontal planar $\ell_1$ bisectors have finite intersection, that
intersection contains at most two points. -/
theorem bisector_inter_ncard_le_two_of_finite {p₁ q₁ p₂ q₂ : PlaneL1}
    (h₁ : IsVerticalPair p₁ q₁ ∨ IsHorizontalPair p₁ q₁)
    (h₂ : IsVerticalPair p₂ q₂ ∨ IsHorizontalPair p₂ q₂)
    (hfin : (bisector p₁ q₁ ∩ bisector p₂ q₂).Finite) :
    (bisector p₁ q₁ ∩ bisector p₂ q₂).ncard ≤ 2 := by
  rcases bisector_inter_trichotomy_of_vert_or_horiz h₁ h₂ with
      hemp | ⟨z, _, huni⟩ | ⟨z₁, z₂, _, hpair⟩ | hinf
  · rw [hemp, Set.ncard_empty]; omega
  · have heq : bisector p₁ q₁ ∩ bisector p₂ q₂ = {z} :=
      Set.ext fun w ↦ ⟨fun hw ↦ huni w hw, fun hw ↦ by rwa [Set.mem_singleton_iff.mp hw]⟩
    rw [heq, Set.ncard_singleton]; omega
  · rw [hpair]; exact (Set.ncard_insert_le z₁ {z₂}).trans (by simp)
  · exact absurd hinf hfin.not_infinite

/-- Explicit Type 1 planar $\ell_1$ witness with empty bisector intersection. -/
theorem exists_type1_bisector_inter_empty :
    ∃ p₁ q₁ p₂ q₂ : PlaneL1, IsType1Pair p₁ q₁ ∧ IsType1Pair p₂ q₂ ∧
      bisector p₁ q₁ ≠ bisector p₂ q₂ ∧ bisector p₁ q₁ ∩ bisector p₂ q₂ = ∅ := by
  let p₁ := planeL1Pt 0 1; let q₁ := planeL1Pt 2 2
  let p₂ := planeL1Pt (5 / 2) 6; let q₂ := planeL1Pt 6 4
  have hv₁ : IsVerticalPair p₁ q₁ := by rw [isVerticalPair_iff]; norm_num [p₁, q₁]
  have hv₂ : IsVerticalPair p₂ q₂ := by rw [isVerticalPair_iff]; norm_num [p₂, q₂]
  have hemp : bisector p₁ q₁ ∩ bisector p₂ q₂ = ∅ := Set.eq_empty_of_forall_notMem fun z hz ↦ by
    have h1 := (min_lt_zero_and_zero_lt_max_of_mem_bisector_vert hv₁ hz.1).2
    have h2 := (min_lt_zero_and_zero_lt_max_of_mem_bisector_vert hv₂ hz.2).1
    norm_num [p₁, q₁, p₂, q₂] at h1 h2; linarith
  refine ⟨p₁, q₁, p₂, q₂, by rw [isType1Pair_iff]; norm_num [p₁, q₁],
    by rw [isType1Pair_iff]; norm_num [p₂, q₂], fun heq ↦ ?_, hemp⟩
  have hz : planeL1Pt (vertBisectorX p₁ q₁ 0) 0 ∈ bisector p₁ q₁ :=
    (mem_bisector_iff_vertBisectorX hv₁ _).mpr rfl
  have hmem : planeL1Pt (vertBisectorX p₁ q₁ 0) 0 ∈ bisector p₁ q₁ ∩ bisector p₂ q₂ :=
    ⟨hz, heq ▸ hz⟩
  rw [hemp] at hmem; exact Set.notMem_empty _ hmem

/-- Explicit Type 1 planar $\ell_1$ witness with a unique bisector intersection point. -/
theorem exists_type1_bisector_inter_unique :
    ∃ p₁ q₁ p₂ q₂ : PlaneL1, IsType1Pair p₁ q₁ ∧ IsType1Pair p₂ q₂ ∧
      bisector p₁ q₁ ≠ bisector p₂ q₂ ∧ ∃! z, z ∈ bisector p₁ q₁ ∩ bisector p₂ q₂ := by
  let p₁ := planeL1Pt 0 1; let q₁ := planeL1Pt 6 3
  let p₂ := planeL1Pt 1 6; let q₂ := planeL1Pt 2 2
  let z₀ := planeL1Pt 2 (9 / 2)
  refine ⟨p₁, q₁, p₂, q₂, by rw [isType1Pair_iff]; norm_num [p₁, q₁],
    by rw [isType1Pair_iff]; norm_num [p₂, q₂], fun heq ↦ ?_, z₀, ?_, fun z hz ↦ ?_⟩
  · have hw : planeL1Pt 0 (7 / 2) ∈ bisector p₁ q₁ := heq.symm ▸ by
      rw [mem_bisector_iff, norm_sub_planeL1, norm_sub_planeL1]; norm_num [p₂, q₂]
    rw [mem_bisector_iff, norm_sub_planeL1, norm_sub_planeL1] at hw; norm_num [p₁, q₁] at hw
  · simp only [Set.mem_inter_iff, mem_bisector_iff, norm_sub_planeL1, p₁, q₁, p₂, q₂, z₀,
      planeL1Pt_zero, planeL1Pt_one]; norm_num
  · have hz0 := (mem_bisector_iff_vertBisectorX
      (by rw [isVerticalPair_iff]; norm_num [p₁, q₁] : IsVerticalPair p₁ q₁) z).mp hz.1
    have hz1 := (mem_bisector_iff_horizBisectorY
      (by rw [isHorizontalPair_iff]; norm_num [p₂, q₂] : IsHorizontalPair p₂ q₂) z).mp hz.2
    rw [vertBisectorX_of_lt (by norm_num [p₁, q₁])] at hz0
    rw [horizBisectorY, vertBisectorX_comm, vertBisectorX_of_lt (by norm_num [p₂, q₂])] at hz1
    simp only [planeL1Swap_zero, planeL1Swap_one, p₁, q₁, p₂, q₂,
      planeL1Pt_zero, planeL1Pt_one] at hz0 hz1
    have habs : |1 - z 1| - |3 - z 1| ≤ 2 := by
      simpa only [show (1 - z 1) - (3 - z 1) = -2 by ring, abs_neg,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)] using abs_sub_abs_le_abs_sub (1 - z 1) (3 - z 1)
    have hge2 : 2 ≤ z 0 := by linarith
    rw [abs_of_nonpos (by linarith : 2 - z 0 ≤ 0),
      abs_of_nonpos (by linarith : 1 - z 0 ≤ 0)] at hz1
    have hy : z 1 = 9 / 2 := by linarith
    exact PiLp.ext (Fin.forall_fin_two.mpr ⟨by dsimp [z₀]; rw [hz0, hy]; norm_num, hy⟩)

/-- Explicit Type 1 planar $\ell_1$ witness with a two-point bisector intersection. -/
theorem exists_type1_bisector_inter_pair :
    ∃ p₁ q₁ p₂ q₂ : PlaneL1, IsType1Pair p₁ q₁ ∧ IsType1Pair p₂ q₂ ∧
      bisector p₁ q₁ ≠ bisector p₂ q₂ ∧
      ∃ z₁ z₂, z₁ ≠ z₂ ∧ bisector p₁ q₁ ∩ bisector p₂ q₂ = {z₁, z₂} := by
  let p₁ := planeL1Pt 0 4; let q₁ := planeL1Pt 24 12
  let p₂ := planeL1Pt 2 12; let q₂ := planeL1Pt 16 16
  let z₁ := planeL1Pt 11 9; let z₂ := planeL1Pt 8 15
  have hv₁ : IsVerticalPair p₁ q₁ := by rw [isVerticalPair_iff]; norm_num [p₁, q₁]
  have hv₂ : IsVerticalPair p₂ q₂ := by rw [isVerticalPair_iff]; norm_num [p₂, q₂]
  have hpair : bisector p₁ q₁ ∩ bisector p₂ q₂ = {z₁, z₂} := by
    ext z; simp only [Set.mem_inter_iff, mem_bisector_iff_vertBisectorX hv₁,
      mem_bisector_iff_vertBisectorX hv₂, Set.mem_insert_iff, Set.mem_singleton_iff,
      vertBisectorX_of_lt (by norm_num [p₁, q₁] : p₁ 0 < q₁ 0),
      vertBisectorX_of_lt (by norm_num [p₂, q₂] : p₂ 0 < q₂ 0),
      p₁, q₁, p₂, q₂, planeL1Pt_zero, planeL1Pt_one]
    refine ⟨fun ⟨hz01, hz02⟩ ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;> norm_num [z₁, z₂]⟩
    have heq := hz01.symm.trans hz02
    rcases le_total (z 1) 4 with h4 | h4
    · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)] at heq; linarith
    · rcases le_total (z 1) 12 with h12 | h12
      · rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)] at hz01
        rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith),
          abs_of_nonneg (by linarith)] at heq
        exact Or.inl (PiLp.ext (Fin.forall_fin_two.mpr
          ⟨by dsimp [z₁]; linarith, by dsimp [z₁]; linarith⟩))
      · rcases le_total (z 1) 16 with h16 | h16
        · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)] at hz01
          rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith),
            abs_of_nonneg (by linarith)] at heq
          exact Or.inr (PiLp.ext (Fin.forall_fin_two.mpr
            ⟨by dsimp [z₂]; linarith, by dsimp [z₂]; linarith⟩))
        · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith),
            abs_of_nonpos (by linarith)] at heq; linarith
  refine ⟨p₁, q₁, p₂, q₂, by rw [isType1Pair_iff]; norm_num [p₁, q₁],
    by rw [isType1Pair_iff]; norm_num [p₂, q₂], fun heq ↦ ?_, z₁, z₂,
    fun h ↦ by have := congrArg (fun u : PlaneL1 ↦ u 0) h; norm_num [z₁, z₂] at this, hpair⟩
  have hw : planeL1Pt 16 0 ∈ bisector p₁ q₁ := by
    rw [mem_bisector_iff, norm_sub_planeL1, norm_sub_planeL1]; norm_num [p₁, q₁]
  have hw' : planeL1Pt 16 0 ∈ ({z₁, z₂} : Set PlaneL1) := hpair ▸ ⟨hw, heq ▸ hw⟩
  rcases hw' with h | h <;> (have := congrArg (fun u : PlaneL1 ↦ u 0) h; norm_num [z₁, z₂] at this)

/-- Explicit Type 1 planar $\ell_1$ witness with two distinct bisectors having infinite
intersection. -/
theorem exists_type1_bisector_inter_infinite :
    ∃ p₁ q₁ p₂ q₂ : PlaneL1, IsType1Pair p₁ q₁ ∧ IsType1Pair p₂ q₂ ∧
      bisector p₁ q₁ ≠ bisector p₂ q₂ ∧ (bisector p₁ q₁ ∩ bisector p₂ q₂).Infinite := by
  let p₁ := planeL1Pt 0 1; let q₁ := planeL1Pt 6 3
  let p₂ := planeL1Pt 1 (1 / 2); let q₂ := planeL1Pt 3 (11 / 2)
  refine ⟨p₁, q₁, p₂, q₂, by rw [isType1Pair_iff]; norm_num [p₁, q₁],
    by rw [isType1Pair_iff]; norm_num [p₂, q₂], fun heq ↦ ?_, ?_⟩
  · have hw : planeL1Pt 4 0 ∈ bisector p₂ q₂ := heq ▸ by
      rw [mem_bisector_iff, norm_sub_planeL1, norm_sub_planeL1]; norm_num [p₁, q₁]
    rw [mem_bisector_iff, norm_sub_planeL1, norm_sub_planeL1] at hw; norm_num [p₂, q₂] at hw
  · have hinj : Function.Injective (fun t : ℝ ↦ planeL1Pt t (5 - t)) := fun _ _ h ↦
      congrArg (fun u : PlaneL1 ↦ u 0) h
    refine ((Set.Icc_infinite (by norm_num : (2 : ℝ) < 3)).image hinj.injOn).mono ?_
    rintro z ⟨t, ⟨ht2, ht3⟩, rfl⟩
    simp only [Set.mem_inter_iff, mem_bisector_iff, norm_sub_planeL1, p₁, q₁, p₂, q₂,
      planeL1Pt_zero, planeL1Pt_one]
    rw [abs_of_neg (by linarith : 0 - t < 0), abs_of_neg (by linarith : 1 - (5 - t) < 0),
      abs_of_pos (by linarith : 0 < 6 - t), abs_of_nonneg (by linarith : 0 ≤ 3 - (5 - t)),
      abs_of_neg (by linarith : 1 - t < 0), abs_of_neg (by linarith : 1 / 2 - (5 - t) < 0),
      abs_of_nonneg (by linarith : 0 ≤ 3 - t), abs_of_pos (by linarith : 0 < 11 / 2 - (5 - t))]
    exact ⟨by ring, by ring⟩

/-! ### Triple Norm-Bisector Identities and Planar $\ell_1$ Triangle Intersections -/

/-- For any three points in a seminormed group, the intersection of all three pairwise bisectors
equals the intersection of the two bisectors sharing the first point. -/
theorem bisector_inter_three_eq_left {E : Type*} [SeminormedAddCommGroup E] (c₁ c₂ c₃ : E) :
    bisector c₁ c₂ ∩ bisector c₁ c₃ ∩ bisector c₂ c₃ = bisector c₁ c₂ ∩ bisector c₁ c₃ := by
  ext z; simp only [Set.mem_inter_iff, mem_bisector_iff]
  exact ⟨fun h ↦ h.1, fun ⟨h12, h13⟩ ↦ ⟨⟨h12, h13⟩, h12.symm.trans h13⟩⟩

/-- For any three points in a seminormed group, the intersection of all three pairwise bisectors
equals the intersection of the two bisectors sharing the second point. -/
theorem bisector_inter_three_eq_mid {E : Type*} [SeminormedAddCommGroup E] (c₁ c₂ c₃ : E) :
    bisector c₁ c₂ ∩ bisector c₁ c₃ ∩ bisector c₂ c₃ = bisector c₁ c₂ ∩ bisector c₂ c₃ := by
  ext z; simp only [Set.mem_inter_iff, mem_bisector_iff]
  exact ⟨fun ⟨⟨h12, _⟩, h23⟩ ↦ ⟨h12, h23⟩, fun ⟨h12, h23⟩ ↦ ⟨⟨h12, h12.trans h23⟩, h23⟩⟩

/-- For any three points in a seminormed group, the intersection of all three pairwise bisectors
equals the intersection of the two bisectors sharing the third point. -/
theorem bisector_inter_three_eq_right {E : Type*} [SeminormedAddCommGroup E] (c₁ c₂ c₃ : E) :
    bisector c₁ c₂ ∩ bisector c₁ c₃ ∩ bisector c₂ c₃ = bisector c₁ c₃ ∩ bisector c₂ c₃ := by
  ext z; simp only [Set.mem_inter_iff, mem_bisector_iff]
  exact ⟨fun ⟨⟨_, h13⟩, h23⟩ ↦ ⟨h13, h23⟩, fun ⟨h13, h23⟩ ↦ ⟨⟨h13.trans h23.symm, h13⟩, h23⟩⟩

/-- For any labels `c₁, c₂, c₃` and any triple `{i, j, k} = {c₁, c₂, c₃}`, the intersection of the
three pairwise bisectors of `f c₁, f c₂, f c₃` equals `bisector (f i) (f j) ∩ bisector (f j) (f k)`.
-/
theorem bisector_inter_three_perm {E : Type*} [SeminormedAddCommGroup E] {α : Type*}
    (f : α → E) {c₁ c₂ c₃ i j k : α}
    (hset : ({i, j, k} : Set α) = {c₁, c₂, c₃}) :
    bisector (f c₁) (f c₂) ∩ bisector (f c₁) (f c₃) ∩ bisector (f c₂) (f c₃) =
      bisector (f i) (f j) ∩ bisector (f j) (f k) := by
  have hall : ∀ {x y z : α} (w : E),
      (∀ a ∈ ({x, y, z} : Set α), ∀ b ∈ ({x, y, z} : Set α), ‖f a - w‖ = ‖f b - w‖) ↔
        ‖f x - w‖ = ‖f y - w‖ ∧ ‖f y - w‖ = ‖f z - w‖ := fun {x y z} w ↦
    ⟨fun h ↦ ⟨h x (by simp) y (by simp), h y (by simp) z (by simp)⟩, fun ⟨hxy, hyz⟩ a ha b hb ↦ by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
        first | rfl | exact hxy | exact hyz | exact hxy.symm | exact hyz.symm |
          exact hxy.trans hyz | exact (hxy.trans hyz).symm⟩
  ext w; simp only [Set.mem_inter_iff, mem_bisector_iff]
  have hid : (‖f c₁ - w‖ = ‖f c₂ - w‖ ∧ ‖f c₁ - w‖ = ‖f c₃ - w‖) ∧ ‖f c₂ - w‖ = ‖f c₃ - w‖ ↔
      ‖f c₁ - w‖ = ‖f c₂ - w‖ ∧ ‖f c₂ - w‖ = ‖f c₃ - w‖ :=
    ⟨fun ⟨⟨h12, _⟩, h23⟩ ↦ ⟨h12, h23⟩, fun ⟨h12, h23⟩ ↦ ⟨⟨h12, h12.trans h23⟩, h23⟩⟩
  rw [hid]
  exact ⟨fun h ↦ (hall w).mp (hset ▸ (hall w).mpr h),
    fun h ↦ (hall w).mp (hset.symm ▸ (hall w).mpr h)⟩

/-- Boundary-hypersurface formulation of the three-candidate intersection permutation identity. -/
theorem boundaryHypersurface_inter_three_perm {E : Type*} [SeminormedAddCommGroup E] {C : Type*}
    (f : C → E) {c₁ c₂ c₃ i j k : C}
    (hset : ({i, j, k} : Set C) = {c₁, c₂, c₃}) :
    boundaryHypersurface f c₁ c₂ ∩ boundaryHypersurface f c₁ c₃ ∩ boundaryHypersurface f c₂ c₃ =
      boundaryHypersurface f i j ∩ boundaryHypersurface f j k :=
  bisector_inter_three_perm f hset

private lemma bisector_inter_empty_of_vert_le {a b c : PlaneL1}
    (hab : IsVerticalPair a b) (hbc : IsVerticalPair b c)
    (h1 : a 0 ≤ b 0) (h2 : b 0 ≤ c 0) : bisector a b ∩ bisector b c = ∅ :=
  Set.eq_empty_of_forall_notMem fun z ⟨hz1, hz2⟩ ↦ by
    have hlt1 := (min_lt_zero_and_zero_lt_max_of_mem_bisector_vert hab hz1).2
    have hlt2 := (min_lt_zero_and_zero_lt_max_of_mem_bisector_vert hbc hz2).1
    rw [max_eq_right h1] at hlt1; rw [min_eq_left h2] at hlt2; linarith

/-- If all three pairwise $\ell_1$ bisectors among `c₁, c₂, c₃ : PlaneL1` are vertical, then each
pairwise intersection (and hence the triple intersection) is empty. -/
theorem bisector_pairwise_inter_empty_of_vertical {c₁ c₂ c₃ : PlaneL1}
    (hv₁₂ : IsVerticalPair c₁ c₂) (hv₁₃ : IsVerticalPair c₁ c₃) (hv₂₃ : IsVerticalPair c₂ c₃) :
    bisector c₁ c₂ ∩ bisector c₁ c₃ = ∅ ∧ bisector c₁ c₂ ∩ bisector c₂ c₃ = ∅ ∧
      bisector c₁ c₃ ∩ bisector c₂ c₃ = ∅ ∧
      bisector c₁ c₂ ∩ bisector c₁ c₃ ∩ bisector c₂ c₃ = ∅ := by
  have htri : bisector c₁ c₂ ∩ bisector c₁ c₃ ∩ bisector c₂ c₃ = ∅ := by
    let f : Fin 3 → PlaneL1 := ![c₁, c₂, c₃]
    have hvert : ∀ a b : Fin 3, a ≠ b → IsVerticalPair (f a) (f b) := fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;> simp at hab <;>
        first | exact hv₁₂ | exact hv₁₃ | exact hv₂₃ |
          exact hv₁₂.symm | exact hv₁₃.symm | exact hv₂₃.symm
    obtain ⟨i, j, k, hne_ij, hne_jk, hset, h1, h2⟩ :
        ∃ i j k : Fin 3, i ≠ j ∧ j ≠ k ∧ ({i, j, k} : Set (Fin 3)) = {0, 1, 2} ∧
          f i 0 ≤ f j 0 ∧ f j 0 ≤ f k 0 := by
      rcases le_total (c₁ 0) (c₂ 0) with h12 | h21 <;>
        rcases le_total (c₂ 0) (c₃ 0) with h23 | h32 <;>
        rcases le_total (c₁ 0) (c₃ 0) with h13 | h31
      · exact ⟨0, 1, 2, by decide, by decide, rfl, h12, h23⟩
      · exact ⟨0, 1, 2, by decide, by decide, rfl, h12, h23⟩
      · exact ⟨0, 2, 1, by decide, by decide, by ext x; fin_cases x <;> simp, h13, h32⟩
      · exact ⟨2, 0, 1, by decide, by decide, by ext x; fin_cases x <;> simp, h31, h12⟩
      · exact ⟨1, 0, 2, by decide, by decide, by ext x; fin_cases x <;> simp, h21, h13⟩
      · exact ⟨1, 2, 0, by decide, by decide, by ext x; fin_cases x <;> simp, h23, h31⟩
      · exact ⟨2, 1, 0, by decide, by decide, by ext x; fin_cases x <;> simp, h32, h21⟩
      · exact ⟨2, 1, 0, by decide, by decide, by ext x; fin_cases x <;> simp, h32, h21⟩
    rw [show bisector c₁ c₂ ∩ bisector c₁ c₃ ∩ bisector c₂ c₃ =
        bisector (f 0) (f 1) ∩ bisector (f 0) (f 2) ∩ bisector (f 1) (f 2) from rfl,
      bisector_inter_three_perm f hset]
    exact bisector_inter_empty_of_vert_le (hvert i j hne_ij) (hvert j k hne_jk) h1 h2
  exact ⟨bisector_inter_three_eq_left c₁ c₂ c₃ ▸ htri,
    bisector_inter_three_eq_mid c₁ c₂ c₃ ▸ htri,
    bisector_inter_three_eq_right c₁ c₂ c₃ ▸ htri, htri⟩

/-- If all three pairwise $\ell_1$ bisectors among `c₁, c₂, c₃ : PlaneL1` are horizontal, then each
pairwise intersection (and hence the triple intersection) is empty. -/
theorem bisector_pairwise_inter_empty_of_horizontal {c₁ c₂ c₃ : PlaneL1}
    (hh₁₂ : IsHorizontalPair c₁ c₂) (hh₁₃ : IsHorizontalPair c₁ c₃)
    (hh₂₃ : IsHorizontalPair c₂ c₃) :
    bisector c₁ c₂ ∩ bisector c₁ c₃ = ∅ ∧ bisector c₁ c₂ ∩ bisector c₂ c₃ = ∅ ∧
      bisector c₁ c₃ ∩ bisector c₂ c₃ = ∅ ∧
      bisector c₁ c₂ ∩ bisector c₁ c₃ ∩ bisector c₂ c₃ = ∅ := by
  obtain ⟨h1, h2, h3, _⟩ := bisector_pairwise_inter_empty_of_vertical
    ((isVerticalPair_planeL1Swap_iff c₁ c₂).mpr hh₁₂)
    ((isVerticalPair_planeL1Swap_iff c₁ c₃).mpr hh₁₃)
    ((isVerticalPair_planeL1Swap_iff c₂ c₃).mpr hh₂₃)
  have hpull : ∀ {p₁ q₁ p₂ q₂ : PlaneL1},
      bisector (planeL1Swap p₁) (planeL1Swap q₁) ∩
        bisector (planeL1Swap p₂) (planeL1Swap q₂) = ∅ → bisector p₁ q₁ ∩ bisector p₂ q₂ = ∅ :=
    fun h ↦ Set.eq_empty_of_forall_notMem fun z ⟨ha, hb⟩ ↦ Set.notMem_empty (planeL1Swap z)
      (h ▸ ⟨(mem_bisector_swap_iff _ _ z).mpr ha, (mem_bisector_swap_iff _ _ z).mpr hb⟩)
  exact ⟨hpull h1, hpull h2, hpull h3, by rw [bisector_inter_three_eq_left, hpull h1]⟩

/-- If all three pairwise $\ell_1$ bisectors among `c₁, c₂, c₃` are vertical or all three are
horizontal, then all pairwise intersections and the triple intersection are empty. -/
theorem bisector_pairwise_inter_empty_of_all_vertical_or_horizontal {c₁ c₂ c₃ : PlaneL1}
    (h : (IsVerticalPair c₁ c₂ ∧ IsVerticalPair c₁ c₃ ∧ IsVerticalPair c₂ c₃) ∨
      (IsHorizontalPair c₁ c₂ ∧ IsHorizontalPair c₁ c₃ ∧ IsHorizontalPair c₂ c₃)) :
    bisector c₁ c₂ ∩ bisector c₁ c₃ = ∅ ∧ bisector c₁ c₂ ∩ bisector c₂ c₃ = ∅ ∧
      bisector c₁ c₃ ∩ bisector c₂ c₃ = ∅ ∧
      bisector c₁ c₂ ∩ bisector c₁ c₃ ∩ bisector c₂ c₃ = ∅ :=
  h.elim (fun ⟨h1, h2, h3⟩ ↦ bisector_pairwise_inter_empty_of_vertical h1 h2 h3)
    (fun ⟨h1, h2, h3⟩ ↦ bisector_pairwise_inter_empty_of_horizontal h1 h2 h3)

private lemma clampVal_mem_Icc_of_abs_sub_eq {a b t₁ t₂ : ℝ} (hab : a ≤ b) (hne : t₁ ≠ t₂)
    (heq : |clampVal a b t₁ - clampVal a b t₂| = |t₁ - t₂|) :
    (a ≤ t₁ ∧ t₁ ≤ b) ∧ (a ≤ t₂ ∧ t₂ ≤ b) := by
  suffices hord : ∀ {u v : ℝ}, u < v → clampVal a b v - clampVal a b u = v - u →
      (a ≤ u ∧ u ≤ b) ∧ (a ≤ v ∧ v ≤ b) by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (clampVal_mono a b hlt.le)),
        abs_sub_comm, abs_of_pos (sub_pos.mpr hlt)] at heq; exact hord hlt heq
    · rw [abs_of_nonneg (sub_nonneg.mpr (clampVal_mono a b hgt.le)),
        abs_of_pos (sub_pos.mpr hgt)] at heq; exact (hord hgt heq).symm
  intro u v huv hd
  have hau : a ≤ u := by
    by_contra hna; push Not at hna
    have hcu : clampVal a b u = a := by
      simp only [clampVal, min_eq_right (hna.le.trans hab), max_eq_left hna.le]
    have hcv : clampVal a b v ≤ max a v := max_le_max_left a (min_le_right b v)
    rcases le_total a v with hav | hva <;> [rw [max_eq_right hav] at hcv;
      rw [max_eq_left hva] at hcv] <;> linarith
  have hvb : v ≤ b := by
    by_contra hnb; push Not at hnb
    have hcv : clampVal a b v = b := by simp only [clampVal, min_eq_left hnb.le, max_eq_right hab]
    have hcu : min b u ≤ clampVal a b u := le_max_right a (min b u)
    rcases le_total b u with hbu | hub <;> [rw [min_eq_left hbu] at hcu;
      rw [min_eq_right hub] at hcu] <;> linarith
  exact ⟨⟨hau, huv.le.trans hvb⟩, ⟨hau.trans huv.le, hvb⟩⟩

private lemma vertBisectorX_midpoint_of_abs_sub_eq {p q : PlaneL1} (h0 : p 0 ≠ q 0) {t₁ t₂ : ℝ}
    (hne : t₁ ≠ t₂) (heq : |vertBisectorX p q t₁ - vertBisectorX p q t₂| = |t₁ - t₂|) :
    min (p 1) (q 1) < (t₁ + t₂) / 2 ∧ (t₁ + t₂) / 2 < max (p 1) (q 1) ∧
      vertBisectorX p q ((t₁ + t₂) / 2) = (vertBisectorX p q t₁ + vertBisectorX p q t₂) / 2 := by
  let a := min (p 1) (q 1); let b := max (p 1) (q 1)
  have hval_eq : ∀ {t : ℝ}, a ≤ t → t ≤ b → clampVal a b t = t := fun ha hb ↦ by
    simp only [clampVal, min_eq_right hb, max_eq_right ha]
  have finish : ∀ (C s : ℝ), s = 1 ∨ s = -1 →
      (∀ y, vertBisectorX p q y = C + s * clampVal a b y) →
      min (p 1) (q 1) < (t₁ + t₂) / 2 ∧ (t₁ + t₂) / 2 < max (p 1) (q 1) ∧
        vertBisectorX p q ((t₁ + t₂) / 2) = (vertBisectorX p q t₁ + vertBisectorX p q t₂) / 2 := by
    intro C s hs hf
    have hcl : |clampVal a b t₁ - clampVal a b t₂| = |t₁ - t₂| := by
      rw [hf t₁, hf t₂] at heq
      rcases hs with rfl | rfl
      · simpa only [show ∀ x y z : ℝ, x + 1 * y - (x + 1 * z) = y - z by intros; ring] using heq
      · simpa only [show ∀ x y z : ℝ, x + -1 * y - (x + -1 * z) = -(y - z) by intros; ring,
          abs_neg] using heq
    obtain ⟨⟨ha1, hb1⟩, ⟨ha2, hb2⟩⟩ := clampVal_mem_Icc_of_abs_sub_eq min_le_max hne hcl
    have hlt1 : a < (t₁ + t₂) / 2 := by rcases lt_or_gt_of_ne hne with h | h <;> linarith
    have hlt2 : (t₁ + t₂) / 2 < b := by rcases lt_or_gt_of_ne hne with h | h <;> linarith
    exact ⟨hlt1, hlt2, by
      rw [hf, hf, hf, hval_eq ha1 hb1, hval_eq ha2 hb2, hval_eq hlt1.le hlt2.le]; ring⟩
  rcases vertBisectorX_eq_clampVal p q h0 with ⟨_, hf⟩ | ⟨_, hf⟩
  · exact finish ((p 0 + q 0 + p 1 + q 1) / 2) (-1) (Or.inr rfl) fun y ↦ by rw [hf y]; ring
  · exact finish ((p 0 + q 0 - p 1 - q 1) / 2) 1 (Or.inl rfl) fun y ↦ by rw [hf y]; ring

private lemma mul_neg_of_strict_between {u v x : ℝ} (h1 : min u v < x) (h2 : x < max u v) :
    (u - x) * (v - x) < 0 := by
  rcases le_total u v with h | h
  · rw [min_eq_left h] at h1; rw [max_eq_right h] at h2
    exact mul_neg_of_neg_of_pos (sub_neg.mpr h1) (sub_pos.mpr h2)
  · rw [min_eq_right h] at h1; rw [max_eq_left h] at h2
    exact mul_neg_of_pos_of_neg (sub_pos.mpr h2) (sub_neg.mpr h1)

private lemma existsUnique_of_horiz_vert_vert {c₁ c₂ c₃ : PlaneL1}
    (hh₁₂ : IsHorizontalPair c₁ c₂) (hv₁₃ : IsVerticalPair c₁ c₃) (hv₂₃ : IsVerticalPair c₂ c₃) :
    ∃! z : PlaneL1, z ∈ bisector c₁ c₂ ∩ bisector c₁ c₃ ∩ bisector c₂ c₃ := by
  have heq_set := bisector_inter_three_eq_left c₁ c₂ c₃
  obtain ⟨z₀, hz₀⟩ := bisector_inter_nonempty_of_vertical_horizontal hv₁₃ hh₁₂
  have hz₀_tri : z₀ ∈ bisector c₁ c₂ ∩ bisector c₁ c₃ ∩ bisector c₂ c₃ := by
    rw [heq_set, Set.inter_comm]; exact hz₀
  refine ⟨z₀, hz₀_tri, fun z hz ↦ ?_⟩; dsimp only at hz; by_contra hne
  have hzx := (mem_bisector_iff_vertBisectorX hv₁₃ z).mp hz.1.2
  have hwx := (mem_bisector_iff_vertBisectorX hv₁₃ z₀).mp hz₀_tri.1.2
  have hzy := (mem_bisector_iff_horizBisectorY hh₁₂ z).mp hz.1.1
  have hwy := (mem_bisector_iff_horizBisectorY hh₁₂ z₀).mp hz₀_tri.1.1
  dsimp only [horizBisectorY] at hzy hwy
  have hne12 := isVerticalPair_ne_zero ((isVerticalPair_planeL1Swap_iff _ _).mpr hh₁₂)
  have habs_eq : |z 0 - z₀ 0| = |z 1 - z₀ 1| := le_antisymm
    (by rw [hzx, hwx]; exact abs_vertBisectorX_sub_le (isVerticalPair_ne_zero hv₁₃) (z 1) (z₀ 1))
    (by rw [hzy, hwy]; exact abs_vertBisectorX_sub_le hne12 (z 0) (z₀ 0))
  have hne0 : z 0 ≠ z₀ 0 := fun h0 ↦ hne (PiLp.ext (Fin.forall_fin_two.mpr
    ⟨h0, sub_eq_zero.mp (abs_eq_zero.mp (by rw [← habs_eq, h0, sub_self, abs_zero]))⟩))
  have hne1 : z 1 ≠ z₀ 1 := fun h1 ↦
    hne0 (sub_eq_zero.mp (abs_eq_zero.mp (by rw [habs_eq, h1, sub_self, abs_zero])))
  obtain ⟨_, _, hmid_v⟩ := vertBisectorX_midpoint_of_abs_sub_eq (isVerticalPair_ne_zero hv₁₃) hne1
    (by rw [← hzx, ← hwx, habs_eq])
  obtain ⟨hm0_min, hm0_max, hmid_h⟩ := vertBisectorX_midpoint_of_abs_sub_eq
    (p := planeL1Swap c₁) (q := planeL1Swap c₂) hne12 hne0 (by rw [← hzy, ← hwy, ← habs_eq])
  let m := planeL1Pt ((z 0 + z₀ 0) / 2) ((z 1 + z₀ 1) / 2)
  have hm12 : m ∈ bisector c₁ c₂ := by
    rw [mem_bisector_iff_horizBisectorY hh₁₂]
    change (z 1 + z₀ 1) / 2 = vertBisectorX (planeL1Swap c₁) (planeL1Swap c₂) ((z 0 + z₀ 0) / 2)
    rw [hmid_h, ← hzy, ← hwy]
  have hm13 : m ∈ bisector c₁ c₃ := by
    rw [mem_bisector_iff_vertBisectorX hv₁₃]
    change (z 0 + z₀ 0) / 2 = vertBisectorX c₁ c₃ ((z 1 + z₀ 1) / 2); rw [hmid_v, ← hzx, ← hwx]
  have hm23 : m ∈ bisector c₂ c₃ := by
    rw [mem_bisector_iff] at hm12 hm13 ⊢; exact hm12.symm.trans hm13
  obtain ⟨hb13_L, hb13_R⟩ := min_lt_zero_and_zero_lt_max_of_mem_bisector_vert hv₁₃ hm13
  obtain ⟨hb23_L, hb23_R⟩ := min_lt_zero_and_zero_lt_max_of_mem_bisector_vert hv₂₃ hm23
  have hp12 := mul_neg_of_strict_between (x := m 0)
    (by dsimp [m]; simpa [planeL1Swap_one] using hm0_min)
    (by dsimp [m]; simpa [planeL1Swap_one] using hm0_max)
  have hneg := mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg hp12
    (mul_neg_of_strict_between hb13_L hb13_R)) (mul_neg_of_strict_between hb23_L hb23_R)
  have hsq : 0 ≤ ((c₁ 0 - m 0) * (c₂ 0 - m 0) * (c₃ 0 - m 0)) ^ 2 := sq_nonneg _
  linarith [show ((c₁ 0 - m 0) * (c₂ 0 - m 0)) * ((c₁ 0 - m 0) * (c₃ 0 - m 0)) *
    ((c₂ 0 - m 0) * (c₃ 0 - m 0)) = ((c₁ 0 - m 0) * (c₂ 0 - m 0) * (c₃ 0 - m 0)) ^ 2 by ring]

/-- If among the three pairwise $\ell_1$ bisectors of `c₁, c₂, c₃ : PlaneL1`, two are vertical and
one is horizontal (or two are horizontal and one is vertical), then the three bisectors intersect
in a unique point. -/
theorem existsUnique_mem_bisector_inter_of_mixed {c₁ c₂ c₃ : PlaneL1}
    (hmix :
      (IsHorizontalPair c₁ c₂ ∧ IsVerticalPair c₁ c₃ ∧ IsVerticalPair c₂ c₃) ∨
      (IsVerticalPair c₁ c₂ ∧ IsHorizontalPair c₁ c₃ ∧ IsVerticalPair c₂ c₃) ∨
      (IsVerticalPair c₁ c₂ ∧ IsVerticalPair c₁ c₃ ∧ IsHorizontalPair c₂ c₃) ∨
      (IsVerticalPair c₁ c₂ ∧ IsHorizontalPair c₁ c₃ ∧ IsHorizontalPair c₂ c₃) ∨
      (IsHorizontalPair c₁ c₂ ∧ IsVerticalPair c₁ c₃ ∧ IsHorizontalPair c₂ c₃) ∨
      (IsHorizontalPair c₁ c₂ ∧ IsHorizontalPair c₁ c₃ ∧ IsVerticalPair c₂ c₃)) :
    ∃! z : PlaneL1, z ∈ bisector c₁ c₂ ∩ bisector c₁ c₃ ∩ bisector c₂ c₃ := by
  have hperm13 : bisector c₁ c₂ ∩ bisector c₁ c₃ ∩ bisector c₂ c₃ =
      bisector c₁ c₃ ∩ bisector c₁ c₂ ∩ bisector c₃ c₂ := by
    ext z; simp only [Set.mem_inter_iff, bisector_comm c₃ c₂]; tauto
  have hperm23 : bisector c₁ c₂ ∩ bisector c₁ c₃ ∩ bisector c₂ c₃ =
      bisector c₂ c₃ ∩ bisector c₂ c₁ ∩ bisector c₃ c₁ := by
    ext z; simp only [Set.mem_inter_iff, bisector_comm c₂ c₁, bisector_comm c₃ c₁]; tauto
  have hswap : ∀ {a b c : PlaneL1},
      (∃! w, w ∈ bisector (planeL1Swap a) (planeL1Swap b) ∩
        bisector (planeL1Swap a) (planeL1Swap c) ∩ bisector (planeL1Swap b) (planeL1Swap c)) →
      ∃! z, z ∈ bisector a b ∩ bisector a c ∩ bisector b c := by
    rintro a b c ⟨w, hw, huni⟩
    have hm : ∀ z, z ∈ bisector a b ∩ bisector a c ∩ bisector b c ↔
        planeL1Swap z ∈ bisector (planeL1Swap a) (planeL1Swap b) ∩
          bisector (planeL1Swap a) (planeL1Swap c) ∩ bisector (planeL1Swap b) (planeL1Swap c) :=
      fun z ↦ by simp only [Set.mem_inter_iff, mem_bisector_swap_iff]
    exact ⟨planeL1Swap w, (hm _).mpr (by simpa [planeL1Swap_planeL1Swap] using hw), fun z hz ↦ by
      have heq : planeL1Swap z = w := huni (planeL1Swap z) ((hm z).mp hz)
      exact planeL1Swap.injective (heq.trans (planeL1Swap_planeL1Swap w).symm)⟩
  rcases hmix with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
      ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact existsUnique_of_horiz_vert_vert h1 h2 h3
  · rw [hperm13]; exact existsUnique_of_horiz_vert_vert h2 h1 h3.symm
  · rw [hperm23]; exact existsUnique_of_horiz_vert_vert h3 h1.symm h2.symm
  · exact hswap (existsUnique_of_horiz_vert_vert ((isHorizontalPair_planeL1Swap_iff _ _).mpr h1)
      ((isVerticalPair_planeL1Swap_iff _ _).mpr h2) ((isVerticalPair_planeL1Swap_iff _ _).mpr h3))
  · rw [hperm13]; exact hswap (existsUnique_of_horiz_vert_vert
      ((isHorizontalPair_planeL1Swap_iff _ _).mpr h2)
      ((isVerticalPair_planeL1Swap_iff _ _).mpr h1)
      ((isVerticalPair_planeL1Swap_iff _ _).mpr h3.symm))
  · rw [hperm23]; exact hswap (existsUnique_of_horiz_vert_vert
      ((isHorizontalPair_planeL1Swap_iff _ _).mpr h3)
      ((isVerticalPair_planeL1Swap_iff _ _).mpr h1.symm)
      ((isVerticalPair_planeL1Swap_iff _ _).mpr h2.symm))

/-! ### Common-Endpoint Intersection Bounds -/

/-- Given three pairwise Type 1 points `c₁, c₂, c₃ : PlaneL1`, the bisectors `bisector c₁ c₂` and
`bisector c₁ c₃` intersect in at most one point. -/
theorem subsingleton_bisector_inter_of_isType1Pair {c₁ c₂ c₃ : PlaneL1}
    (h₁₂ : IsType1Pair c₁ c₂) (h₁₃ : IsType1Pair c₁ c₃) (h₂₃ : IsType1Pair c₂ c₃) :
    (bisector c₁ c₂ ∩ bisector c₁ c₃).Subsingleton := by
  rw [← bisector_inter_three_eq_left c₁ c₂ c₃]
  have ofU : (∃! z, z ∈ bisector c₁ c₂ ∩ bisector c₁ c₃ ∩ bisector c₂ c₃) →
      (bisector c₁ c₂ ∩ bisector c₁ c₃ ∩ bisector c₂ c₃).Subsingleton :=
    fun ⟨_, _, hu⟩ a ha b hb ↦ (hu a ha).trans (hu b hb).symm
  rcases h₁₂.isVerticalPair_or_isHorizontalPair with hv12 | hh12 <;>
    rcases h₁₃.isVerticalPair_or_isHorizontalPair with hv13 | hh13 <;>
    rcases h₂₃.isVerticalPair_or_isHorizontalPair with hv23 | hh23
  · rw [(bisector_pairwise_inter_empty_of_vertical hv12 hv13 hv23).2.2.2]
    exact Set.subsingleton_empty
  · exact ofU (existsUnique_mem_bisector_inter_of_mixed
      (Or.inr (Or.inr (Or.inl ⟨hv12, hv13, hh23⟩))))
  · exact ofU (existsUnique_mem_bisector_inter_of_mixed (Or.inr (Or.inl ⟨hv12, hh13, hv23⟩)))
  · exact ofU (existsUnique_mem_bisector_inter_of_mixed
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨hv12, hh13, hh23⟩)))))
  · exact ofU (existsUnique_mem_bisector_inter_of_mixed (Or.inl ⟨hh12, hv13, hv23⟩))
  · exact ofU (existsUnique_mem_bisector_inter_of_mixed
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hh12, hv13, hh23⟩))))))
  · exact ofU (existsUnique_mem_bisector_inter_of_mixed
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hh12, hh13, hv23⟩))))))
  · rw [(bisector_pairwise_inter_empty_of_horizontal hh12 hh13 hh23).2.2.2]
    exact Set.subsingleton_empty

/-- Cardinality bound (`ncard ≤ 1`) for the intersection of two planar $\ell_1$ bisectors sharing
an endpoint among three pairwise Type 1 points. -/
theorem ncard_bisector_inter_le_one_of_isType1Pair {c₁ c₂ c₃ : PlaneL1}
    (h₁₂ : IsType1Pair c₁ c₂) (h₁₃ : IsType1Pair c₁ c₃) (h₂₃ : IsType1Pair c₂ c₃) :
    (bisector c₁ c₂ ∩ bisector c₁ c₃).Finite ∧ (bisector c₁ c₂ ∩ bisector c₁ c₃).ncard ≤ 1 := by
  have hsub := subsingleton_bisector_inter_of_isType1Pair h₁₂ h₁₃ h₂₃
  refine ⟨hsub.finite, ?_⟩
  rcases hsub.eq_empty_or_singleton with hemp | ⟨z, hz⟩
  · rw [hemp, Set.ncard_empty]; omega
  · rw [hz, Set.ncard_singleton]

/-- In any pairwise Type 1 candidate embedding `f : C → PlaneL1`, if two distinct boundary
hypersurfaces `boundaryHypersurface f c₁ c₂` and `boundaryHypersurface f c₃ c₄` contain two
distinct points in their intersection, then all four candidates `c₁, c₂, c₃, c₄` are pairwise
distinct. -/
theorem pairwise_ne_of_two_mem_boundaryHypersurface_inter {C : Type*} (f : C → PlaneL1)
    (htype1 : ∀ ⦃a b : C⦄, a ≠ b → IsType1Pair (f a) (f b))
    {c₁ c₂ c₃ c₄ : C} (h₁₂ : c₁ ≠ c₂) (h₃₄ : c₃ ≠ c₄)
    (hne_pair : ({c₁, c₂} : Set C) ≠ {c₃, c₄})
    {z₁ z₂ : PlaneL1} (hz_ne : z₁ ≠ z₂)
    (hz₁ : z₁ ∈ boundaryHypersurface f c₁ c₂ ∩ boundaryHypersurface f c₃ c₄)
    (hz₂ : z₂ ∈ boundaryHypersurface f c₁ c₂ ∩ boundaryHypersurface f c₃ c₄) :
    c₁ ≠ c₃ ∧ c₁ ≠ c₄ ∧ c₂ ≠ c₃ ∧ c₂ ≠ c₄ ∧ List.Pairwise (· ≠ ·) [c₁, c₂, c₃, c₄] := by
  have hshare : ∀ {a b d : C}, a ≠ b → a ≠ d → b ≠ d →
      z₁ ∈ bisector (f a) (f b) ∩ bisector (f a) (f d) →
      z₂ ∈ bisector (f a) (f b) ∩ bisector (f a) (f d) → False :=
    fun hab had hbd h1 h2 ↦ hz_ne
      (subsingleton_bisector_inter_of_isType1Pair (htype1 hab) (htype1 had) (htype1 hbd) h1 h2)
  have hc13 : c₁ ≠ c₃ := fun h ↦ by
    subst h; exact hshare h₁₂ h₃₄ (fun h24 ↦ hne_pair (by subst h24; rfl)) hz₁ hz₂
  have hc14 : c₁ ≠ c₄ := fun h ↦ by
    subst h; exact hshare h₁₂ h₃₄.symm (fun h23 ↦ hne_pair (by subst h23; ext x; simp [or_comm]))
      ⟨hz₁.1, bisector_comm (f c₃) (f c₁) ▸ hz₁.2⟩
      ⟨hz₂.1, bisector_comm (f c₃) (f c₁) ▸ hz₂.2⟩
  have hc23 : c₂ ≠ c₃ := fun h ↦ by
    subst h; exact hshare h₁₂.symm h₃₄ (fun h14 ↦ hne_pair (by subst h14; ext x; simp [or_comm]))
      ⟨bisector_comm (f c₁) (f c₂) ▸ hz₁.1, hz₁.2⟩
      ⟨bisector_comm (f c₁) (f c₂) ▸ hz₂.1, hz₂.2⟩
  have hc24 : c₂ ≠ c₄ := fun h ↦ by
    subst h; exact hshare h₁₂.symm h₃₄.symm (fun h13 ↦ hne_pair (by subst h13; rfl))
      ⟨bisector_comm (f c₁) (f c₂) ▸ hz₁.1, bisector_comm (f c₃) (f c₂) ▸ hz₁.2⟩
      ⟨bisector_comm (f c₁) (f c₂) ▸ hz₂.1, bisector_comm (f c₃) (f c₂) ▸ hz₂.2⟩
  exact ⟨hc13, hc14, hc23, hc24, by simp [h₁₂, hc13, hc14, hc23, hc24, h₃₄]⟩

/-! ### Generic Finite-Intersection Representation -/

private lemma base25_digit_zero : ∀ {k : ℕ} (g : Fin k → ℤ), (∀ r, |g r| ≤ 12) →
    (∑ r : Fin k, (g r : ℝ) * (25 : ℝ) ^ r.1 = 0) → ∀ r, g r = 0
  | 0, _, _, _, r => Fin.elim0 r
  | k + 1, g, hb, hsum, r => by
    have hint : ∑ j : Fin (k + 1), g j * (25 : ℤ) ^ j.1 = 0 := by exact_mod_cast hsum
    rw [Fin.sum_univ_succ] at hint
    have hdiv : (25 : ℤ) ∣ g 0 := by
      have htail : (25 : ℤ) ∣ ∑ j : Fin k, g j.succ * (25 : ℤ) ^ j.succ.1 :=
        Finset.dvd_sum fun j _ ↦ dvd_mul_of_dvd_right
          (by rw [Fin.val_succ, pow_succ]; exact dvd_mul_left 25 _) _
      have h0 : g 0 + ∑ j : Fin k, g j.succ * (25 : ℤ) ^ j.succ.1 = 0 := by
        simpa [Fin.val_zero, pow_zero, mul_one] using hint
      exact (dvd_add_left htail).mp (h0 ▸ dvd_zero 25)
    have hg0 : g 0 = 0 := by
      rcases hdiv with ⟨q, hq⟩; have := abs_le.mp (hb 0); rw [hq] at this
      have hq0 : q = 0 := by omega
      simp [hq, hq0]
    have hrest : ∑ j : Fin k, (g j.succ : ℝ) * (25 : ℝ) ^ j.1 = 0 := by
      simp only [hg0, zero_mul, zero_add, Fin.val_succ] at hint
      have h25 : (25 : ℤ) * ∑ j : Fin k, g j.succ * (25 : ℤ) ^ j.1 = 0 := by
        rw [Finset.mul_sum, ← hint]; exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ]; ring
      exact_mod_cast (mul_eq_zero.mp h25).resolve_left (by decide)
    exact Fin.cases hg0 (base25_digit_zero (fun j ↦ g j.succ) (fun j ↦ hb j.succ) hrest) r

private lemma pair_ite_bound {m : ℕ} {a b : Fin m} (hab : a ≠ b) {x y : ℤ}
    (hx : |x| ≤ 6) (hy : |y| ≤ 6) (r : Fin m) :
    |(if r = a then x else 0) + (if r = b then y else 0)| ≤ 6 := by
  split_ifs with ra rb
  · exact absurd (ra.symm.trans rb) hab
  · simpa only [add_zero] using hx
  · simpa only [zero_add] using hy
  · norm_num

private lemma pert25_four_ne_zero {m : ℕ} (i j k l : Fin m) (c₁ c₂ c₃ c₄ : ℤ)
    (hb : ∀ r : Fin m, |(if r = i then c₁ else 0) + (if r = j then c₂ else 0) +
      (if r = k then c₃ else 0) + (if r = l then c₄ else 0)| ≤ 12)
    (hnz : ∃ r : Fin m, (if r = i then c₁ else 0) + (if r = j then c₂ else 0) +
      (if r = k then c₃ else 0) + (if r = l then c₄ else 0) ≠ 0)
    (A : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ →
      A + t * ((c₁ : ℝ) * (25 : ℝ) ^ i.1 + (c₂ : ℝ) * (25 : ℝ) ^ j.1 +
        (c₃ : ℝ) * (25 : ℝ) ^ k.1 + (c₄ : ℝ) * (25 : ℝ) ^ l.1) ≠ 0 := by
  let g : Fin m → ℤ := fun r ↦ (if r = i then c₁ else 0) + (if r = j then c₂ else 0) +
    (if r = k then c₃ else 0) + (if r = l then c₄ else 0)
  have h1 : ∀ x (c : ℤ), ∑ r : Fin m, ((if r = x then c else 0 : ℤ) : ℝ) * (25 : ℝ) ^ r.1 =
      (c : ℝ) * (25 : ℝ) ^ x.1 := fun x c ↦ by
    have hfn : ∀ r : Fin m, ((if r = x then c else 0 : ℤ) : ℝ) * (25 : ℝ) ^ r.1 =
        if r = x then (c : ℝ) * (25 : ℝ) ^ x.1 else 0 := fun r ↦ by by_cases h : r = x <;> simp [h]
    simp_rw [hfn, Finset.sum_ite_eq' Finset.univ x (fun _ ↦ (c : ℝ) * (25 : ℝ) ^ x.1)]; simp
  let B : ℝ := (c₁ : ℝ) * (25 : ℝ) ^ i.1 + (c₂ : ℝ) * (25 : ℝ) ^ j.1 +
    (c₃ : ℝ) * (25 : ℝ) ^ k.1 + (c₄ : ℝ) * (25 : ℝ) ^ l.1
  have hB : B ≠ 0 := fun h ↦ by
    obtain ⟨r, hr⟩ := hnz
    exact hr (base25_digit_zero g hb
      (by simp only [g, Int.cast_add, add_mul, Finset.sum_add_distrib, h1]; exact h) r)
  by_cases hA : A = 0
  · exact ⟨1, zero_lt_one, fun t ht _ ↦ by rw [hA, zero_add]; exact mul_ne_zero ht.ne' hB⟩
  · refine ⟨|A| / (2 * |B|), div_pos (abs_pos.mpr hA) (by positivity), fun t ht hlt heq ↦ ?_⟩
    have hmul : t * |B| = |A| := by
      rw [← abs_of_pos ht, ← abs_mul, show t * B = -A by linarith, abs_neg]
    have hlt2 : t * |B| < |A| / 2 :=
      (mul_lt_mul_of_pos_right hlt (abs_pos.mpr hB)).trans_eq (by field_simp [abs_pos.mpr hB])
    linarith [abs_pos.mpr hA]

private def bisLinePiece (p q : PlaneL1) : Fin 6 → ℝ × ℝ × ℝ
  | 0 => (2, 0, p 0 + q 0 + p 1 - q 1) | 1 => (2, 0, p 0 + q 0 - p 1 + q 1)
  | 2 => (0, 2, p 1 + q 1 + p 0 - q 0) | 3 => (0, 2, p 1 + q 1 - p 0 + q 0)
  | 4 => (2, 2, p 0 + p 1 + q 0 + q 1) | 5 => (2, -2, p 0 - p 1 + q 0 - q 1)

private def pieceSX : Fin 6 → ℤ × ℤ
  | 0 => (1, 1) | 1 => (1, 1) | 2 => (1, -1) | 3 => (-1, 1) | 4 => (1, 1) | 5 => (1, 1)

private def pieceSY : Fin 6 → ℤ × ℤ
  | 0 => (1, -1) | 1 => (-1, 1) | 2 => (1, 1) | 3 => (1, 1) | 4 => (1, 1) | 5 => (-1, -1)

private lemma bisLinePiece_rhs_eq (p q : PlaneL1) (u : Fin 6) :
    (bisLinePiece p q u).2.2 = ((pieceSX u).1 : ℝ) * p 0 + ((pieceSX u).2 : ℝ) * q 0 +
      ((pieceSY u).1 : ℝ) * p 1 + ((pieceSY u).2 : ℝ) * q 1 := by
  fin_cases u <;> simp [bisLinePiece, pieceSX, pieceSY] <;> ring

private lemma mem_bisector_vert_lines {p q z : PlaneL1} (hv : IsVerticalPair p q)
    (hz : z ∈ bisector p q) :
    ∃ k : Fin 6, let L := bisLinePiece p q k; L.1 * z 0 + L.2.1 * z 1 = L.2.2 := by
  have hz0 := (mem_bisector_iff_vertBisectorX hv z).mp hz
  have hgt : q 0 ≤ p 0 → q 0 < p 0 := fun h ↦ lt_of_le_of_ne h (isVerticalPair_ne_zero hv).symm
  have hgt_eq : q 0 < p 0 → vertBisectorX p q (z 1) =
      (p 0 + q 0 + |p 1 - z 1| - |q 1 - z 1|) / 2 := fun h ↦ by
    rw [vertBisectorX_def]; simp [not_lt.mpr h.le, h]
  rcases abs_cases (p 1 - z 1) with ⟨hp1, _⟩ | ⟨hp1, _⟩ <;>
    rcases abs_cases (q 1 - z 1) with ⟨hq1, _⟩ | ⟨hq1, _⟩ <;>
    rcases lt_or_ge (p 0) (q 0) with hp0 | hq0
  · rw [vertBisectorX_of_lt hp0, hq1, hp1] at hz0; exact ⟨1, by dsimp [bisLinePiece]; linarith⟩
  · rw [hgt_eq (hgt hq0), hp1, hq1] at hz0; exact ⟨0, by dsimp [bisLinePiece]; linarith⟩
  · rw [vertBisectorX_of_lt hp0, hq1, hp1] at hz0; exact ⟨5, by dsimp [bisLinePiece]; linarith⟩
  · rw [hgt_eq (hgt hq0), hp1, hq1] at hz0; exact ⟨4, by dsimp [bisLinePiece]; linarith⟩
  · rw [vertBisectorX_of_lt hp0, hq1, hp1] at hz0; exact ⟨4, by dsimp [bisLinePiece]; linarith⟩
  · rw [hgt_eq (hgt hq0), hp1, hq1] at hz0; exact ⟨5, by dsimp [bisLinePiece]; linarith⟩
  · rw [vertBisectorX_of_lt hp0, hq1, hp1] at hz0; exact ⟨0, by dsimp [bisLinePiece]; linarith⟩
  · rw [hgt_eq (hgt hq0), hp1, hq1] at hz0; exact ⟨1, by dsimp [bisLinePiece]; linarith⟩

private lemma mem_bisector_subset_lines_of_type1 {p q z : PlaneL1} (ht : IsType1Pair p q)
    (hz : z ∈ bisector p q) :
    ∃ k : Fin 6, let L := bisLinePiece p q k; L.1 * z 0 + L.2.1 * z 1 = L.2.2 := by
  rcases ht.isVerticalPair_or_isHorizontalPair with hv | hh
  · exact mem_bisector_vert_lines hv hz
  · obtain ⟨k, hk⟩ := mem_bisector_vert_lines
      ((isVerticalPair_planeL1Swap_iff p q).mpr hh) ((mem_bisector_swap_iff p q z).mpr hz)
    let sw : Fin 6 → Fin 6 | 0 => 2 | 1 => 3 | 2 => 0 | 3 => 1 | 4 => 4 | 5 => 5
    refine ⟨sw k, ?_⟩
    fin_cases k <;> simp only [sw, bisLinePiece, planeL1Swap_zero, planeL1Swap_one] at hk ⊢ <;>
      linarith

private lemma exists_common_pos_bound {ι : Type*} [Finite ι] (P : ι → ℝ → Prop)
    (hP : ∀ x : ι, ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ → P x t) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ → ∀ x : ι, P x t := by
  classical
  have := Fintype.ofFinite ι; choose δ hδ_pos hδ_prop using hP
  by_cases hne : Nonempty ι
  · let S : Finset ℝ := Finset.univ.image δ
    have hSne : S.Nonempty := Finset.univ_nonempty.image δ
    refine ⟨S.min' hSne, (Finset.lt_min'_iff S hSne).mpr (by
      rintro y hy; rcases Finset.mem_image.mp hy with ⟨x, _, rfl⟩; exact hδ_pos x),
      fun t ht hlt x ↦ hδ_prop x t ht (hlt.trans_le
        (Finset.min'_le S (δ x) (Finset.mem_image_of_mem δ (Finset.mem_univ x))))⟩
  · exact ⟨1, zero_lt_one, fun _ _ _ x ↦ False.elim (hne ⟨x⟩)⟩

private lemma exists_type1_fin_inter_ncard_le_two {m : ℕ} (R : Finset (StrictRanking (Fin m)))
    (hR : IsEuclideanProfile PlaneL1 R) :
    ∃ f : Fin m → PlaneL1, IsType1Rep R f ∧
      ∀ ⦃i j k l : Fin m⦄, i ≠ j → k ≠ l → ({i, j} : Set (Fin m)) ≠ {k, l} →
        (boundaryHypersurface f i j ∩ boundaryHypersurface f k l).Finite ∧
        (boundaryHypersurface f i j ∩ boundaryHypersurface f k l).ncard ≤ 2 := by
  classical
  rw [isEuclideanProfile_iff_exists_isCandidateRep] at hR
  obtain ⟨f₀, hf₀⟩ := hR; choose v₀ hv₀ using fun r : R ↦ hf₀ r.1 r.2
  let f : ℝ → Fin m → PlaneL1 := fun t i ↦
    f₀ i + planeL1Pt (t * (25 : ℝ) ^ i.1) (5 * t * (25 : ℝ) ^ i.1)
  have hpert_step : ∀ r : R, ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ →
      v₀ r ∈ rankingArea (f t) r.1 := fun r ↦ by
    obtain ⟨δ, hδ, hp⟩ := exists_common_pos_bound
      (ι := { c : Fin m × Fin m // r.1.prefers c.1 c.2 })
      (fun p t ↦ ‖v₀ r - f t p.1.1‖ < ‖v₀ r - f t p.1.2‖) fun ⟨⟨c₁, c₂⟩, hc⟩ ↦ by
      let B : ℝ := 6 * (25 : ℝ) ^ m; have hB : 0 < B := by positivity
      refine ⟨(‖v₀ r - f₀ c₂‖ - ‖v₀ r - f₀ c₁‖) / (4 * B),
        div_pos (sub_pos.mpr (hv₀ r c₁ c₂ hc)) (by positivity), fun t ht hlt ↦ ?_⟩
      have hdiff : ∀ c : Fin m, ‖f t c - f₀ c‖ ≤ t * B := fun c ↦ by
        rw [show f t c - f₀ c = planeL1Pt (t * (25 : ℝ) ^ c.1) (5 * t * (25 : ℝ) ^ c.1) by
          dsimp [f]; abel, ← sub_zero (planeL1Pt _ _), norm_sub_planeL1]
        simp only [PiLp.zero_apply, sub_zero, planeL1Pt_zero, planeL1Pt_one,
          abs_of_pos (by positivity : 0 < t * (25 : ℝ) ^ c.1),
          abs_of_pos (by positivity : 0 < 5 * t * (25 : ℝ) ^ c.1)]
        have hmul := mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (by norm_num) c.isLt.le : (25 : ℝ) ^ c.1 ≤ (25 : ℝ) ^ m) ht.le
        dsimp [B]; linarith
      have h1 : ‖v₀ r - f t c₁‖ ≤ ‖v₀ r - f₀ c₁‖ + ‖f t c₁ - f₀ c₁‖ := by
        simpa only [sub_sub_sub_cancel_right] using norm_sub_le (v₀ r - f₀ c₁) (f t c₁ - f₀ c₁)
      have h2 : ‖v₀ r - f₀ c₂‖ ≤ ‖v₀ r - f t c₂‖ + ‖f t c₂ - f₀ c₂‖ := by
        simpa only [sub_add_sub_cancel] using norm_add_le (v₀ r - f t c₂) (f t c₂ - f₀ c₂)
      have htB : t * B < (‖v₀ r - f₀ c₂‖ - ‖v₀ r - f₀ c₁‖) / 4 :=
        (mul_lt_mul_of_pos_right hlt hB).trans_eq (by field_simp [hB.ne'])
      change ‖v₀ r - f t c₁‖ < ‖v₀ r - f t c₂‖
      linarith [hdiff c₁, hdiff c₂, mul_pos ht hB]
    exact ⟨δ, hδ, fun t ht hlt c₁ c₂ hc ↦ hp t ht hlt ⟨(c₁, c₂), hc⟩⟩
  have hlin_comb : ∀ {i j : Fin m} (_ : i ≠ j) (sx sy : ℤ), |sx| ≤ 1 → |sy| ≤ 1 →
      sx ≠ 0 ∨ sy ≠ 0 → ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ →
        (sx : ℝ) * (f t i 0 - f t j 0) + (sy : ℝ) * (f t i 1 - f t j 1) ≠ 0 := by
    intro i j hij sx sy hsx hsy hne
    let c := sx + 5 * sy
    have hc_ne : c ≠ 0 := by rcases abs_le.mp hsx; rcases abs_le.mp hsy; rcases hne <;> omega
    have hcb : |c| ≤ 6 := by rcases abs_le.mp hsx; rcases abs_le.mp hsy; exact abs_le.mpr (by omega)
    obtain ⟨δ, hδ, hz⟩ := pert25_four_ne_zero i j i j c (-c) 0 0
      (fun r ↦ by
        have h12 := pair_ite_bound hij hcb ((abs_neg c).trans_le hcb) r
        simp only [ite_self, add_zero]; exact h12.trans (by norm_num))
      ⟨i, by simp [hij, hc_ne]⟩ ((sx : ℝ) * (f₀ i 0 - f₀ j 0) + (sy : ℝ) * (f₀ i 1 - f₀ j 1))
    refine ⟨δ, hδ, fun t ht hlt heq ↦ hz t ht hlt ?_⟩
    dsimp only [f] at heq; simp only [PiLp.add_apply, planeL1Pt_zero, planeL1Pt_one] at heq
    dsimp only [c]; push_cast; linarith
  have htype_pair : ∀ q : { p : Fin m × Fin m // p.1 ≠ p.2 },
      ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ → IsType1Pair (f t q.1.1) (f t q.1.2) := by
    rintro ⟨⟨i, j⟩, hij⟩
    obtain ⟨δx, hδx, hnx⟩ := hlin_comb hij 1 0 (by decide) (by decide) (Or.inl (by decide))
    obtain ⟨δy, hδy, hny⟩ := hlin_comb hij 0 1 (by decide) (by decide) (Or.inr (by decide))
    obtain ⟨δp, hδp, hnp⟩ := hlin_comb hij 1 1 (by decide) (by decide) (Or.inl (by decide))
    obtain ⟨δm, hδm, hnm⟩ := hlin_comb hij 1 (-1) (by decide) (by decide) (Or.inl (by decide))
    refine ⟨min (min δx δy) (min δp δm), lt_min (lt_min hδx hδy) (lt_min hδp hδm),
      fun t ht hlt ↦ ?_⟩
    have h1 := hnx t ht (lt_of_lt_of_le hlt ((min_le_left _ _).trans (min_le_left _ _)))
    have h2 := hny t ht (lt_of_lt_of_le hlt ((min_le_left _ _).trans (min_le_right _ _)))
    have h3 := hnp t ht (lt_of_lt_of_le hlt ((min_le_right _ _).trans (min_le_left _ _)))
    have h4 := hnm t ht (lt_of_lt_of_le hlt ((min_le_right _ _).trans (min_le_right _ _)))
    simp only [Int.cast_one, Int.cast_zero, Int.cast_neg, one_mul, zero_mul, add_zero, zero_add,
      neg_one_mul] at h1 h2 h3 h4
    rw [isType1Pair_iff]; refine ⟨abs_pos.mpr h1, abs_pos.mpr h2, fun habs ↦ ?_⟩
    rcases eq_or_eq_neg_of_abs_eq habs with heq | heq <;>
      rcases abs_cases (f t i 1 - f t j 1) with ⟨h, _⟩ | ⟨h, _⟩ <;>
      [apply h4; apply h3; apply h3; apply h4] <;> change f t i 0 - f t j 0 = _ at heq <;> linarith
  let LineTuple := { p : ((Fin m × Fin m) × (Fin m × Fin m)) × (Fin 6 × Fin 6) //
    p.1.1.1 ≠ p.1.1.2 ∧ p.1.2.1 ≠ p.1.2.2 ∧
    ({p.1.1.1, p.1.1.2} : Set (Fin m)) ≠ {p.1.2.1, p.1.2.2} }
  have hline : ∀ q : LineTuple, ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ →
      (bisLinePiece (f t q.1.1.1.1) (f t q.1.1.1.2) q.1.2.1).2.2 ≠
        (bisLinePiece (f t q.1.1.2.1) (f t q.1.1.2.2) q.1.2.2).2.2 := by
    rintro ⟨⟨⟨⟨i, j⟩, ⟨k, l⟩⟩, ⟨u₁, u₂⟩⟩, hij, hkl, hne⟩
    let c₁ := (pieceSX u₁).1 + 5 * (pieceSY u₁).1
    let c₂ := (pieceSX u₁).2 + 5 * (pieceSY u₁).2
    let c₃ := -((pieceSX u₂).1 + 5 * (pieceSY u₂).1)
    let c₄ := -((pieceSX u₂).2 + 5 * (pieceSY u₂).2)
    have hcb : ∀ u : Fin 6, |((pieceSX u).1 + 5 * (pieceSY u).1)| ≤ 6 ∧
        ((pieceSX u).1 + 5 * (pieceSY u).1) ≠ 0 ∧
        |((pieceSX u).2 + 5 * (pieceSY u).2)| ≤ 6 ∧
        ((pieceSX u).2 + 5 * (pieceSY u).2) ≠ 0 := fun u ↦ by
          fin_cases u <;> simp [pieceSX, pieceSY]
    have hnz : ∃ r : Fin m, (if r = i then c₁ else 0) + (if r = j then c₂ else 0) +
        (if r = k then c₃ else 0) + (if r = l then c₄ else 0) ≠ 0 := by
      have hsymm : ∃ w : Fin m, (w ∈ ({i, j} : Set (Fin m)) ∧ w ∉ ({k, l} : Set (Fin m))) ∨
          (w ∈ ({k, l} : Set (Fin m)) ∧ w ∉ ({i, j} : Set (Fin m))) := by
        by_contra hall; apply hne; ext w; have hw := not_or.mp (not_exists.mp hall w)
        exact ⟨fun ha ↦ by_contra fun hb ↦ hw.1 ⟨ha, hb⟩,
          fun hb ↦ by_contra fun ha ↦ hw.2 ⟨hb, ha⟩⟩
      obtain ⟨w, ⟨hw, hnw⟩ | ⟨hw, hnw⟩⟩ := hsymm <;> refine ⟨w, ?_⟩
      · have hwk : w ≠ k := fun h ↦ hnw (by simp [h])
        have hwl : w ≠ l := fun h ↦ hnw (by simp [h])
        rcases (by simpa using hw : w = i ∨ w = j) with rfl | rfl
        · simp only [↓reduceIte, hij, hwk, hwl, add_zero]; exact (hcb u₁).2.1
        · simp only [hij.symm, ↓reduceIte, zero_add, hwk, hwl, add_zero]; exact (hcb u₁).2.2.2
      · have hwi : w ≠ i := fun h ↦ hnw (by simp [h])
        have hwj : w ≠ j := fun h ↦ hnw (by simp [h])
        rcases (by simpa using hw : w = k ∨ w = l) with rfl | rfl
        · simp only [hwi, hwj, add_zero, ↓reduceIte, hkl, zero_add]
          exact neg_ne_zero.mpr (hcb u₂).2.1
        · simp only [hwi, hwj, add_zero, hkl.symm, ↓reduceIte, zero_add]
          exact neg_ne_zero.mpr (hcb u₂).2.2.2
    obtain ⟨δ, hδ, hz⟩ := pert25_four_ne_zero i j k l c₁ c₂ c₃ c₄
      (fun r ↦ by
        rw [add_assoc]
        exact (abs_add_le _ _).trans ((add_le_add
          (pair_ite_bound hij (hcb u₁).1 (hcb u₁).2.2.1 r)
          (pair_ite_bound hkl ((abs_neg _).trans_le (hcb u₂).1)
            ((abs_neg _).trans_le (hcb u₂).2.2.1) r)).trans_eq (by norm_num)))
      hnz ((bisLinePiece (f₀ i) (f₀ j) u₁).2.2 - (bisLinePiece (f₀ k) (f₀ l) u₂).2.2)
    refine ⟨δ, hδ, fun t ht hlt heq ↦ hz t ht hlt ?_⟩
    dsimp only at heq
    have hdiff : (bisLinePiece (f t i) (f t j) u₁).2.2 -
        (bisLinePiece (f t k) (f t l) u₂).2.2 = 0 := sub_eq_zero.mpr heq
    rw [bisLinePiece_rhs_eq, bisLinePiece_rhs_eq] at hdiff
    rw [bisLinePiece_rhs_eq (f₀ i) (f₀ j), bisLinePiece_rhs_eq (f₀ k) (f₀ l)]
    dsimp only [f] at hdiff; simp only [PiLp.add_apply, planeL1Pt_zero, planeL1Pt_one] at hdiff
    dsimp only [c₁, c₂, c₃, c₄]; push_cast; linarith
  obtain ⟨δ₁, hδ₁, hp₁⟩ := exists_common_pos_bound _ hpert_step
  obtain ⟨δ₂, hδ₂, hp₂⟩ := exists_common_pos_bound _ htype_pair
  obtain ⟨δ₃, hδ₃, hp₃⟩ := exists_common_pos_bound _ hline
  let t₀ := min (min δ₁ δ₂) δ₃ / 2
  have ht₀_pos : 0 < t₀ := by positivity
  have hhalf : t₀ < min (min δ₁ δ₂) δ₃ := half_lt_self (lt_min (lt_min hδ₁ hδ₂) hδ₃)
  have ht₁ : t₀ < δ₁ := hhalf.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have ht₂ : t₀ < δ₂ := hhalf.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have ht₃ : t₀ < δ₃ := hhalf.trans_le (min_le_right _ _)
  refine ⟨f t₀, ⟨fun r hr ↦ ⟨v₀ ⟨r, hr⟩, hp₁ t₀ ht₀_pos ht₁ ⟨r, hr⟩⟩,
    fun a b hab ↦ hp₂ t₀ ht₀_pos ht₂ ⟨(a, b), hab⟩⟩, fun i j k l hij hkl hne ↦ ?_⟩
  have hfin : (boundaryHypersurface (f t₀) i j ∩ boundaryHypersurface (f t₀) k l).Finite := by
    let P (u₁ u₂ : Fin 6) : Set PlaneL1 := { z : PlaneL1 |
      (bisLinePiece (f t₀ i) (f t₀ j) u₁).1 * z 0 +
        (bisLinePiece (f t₀ i) (f t₀ j) u₁).2.1 * z 1 = (bisLinePiece (f t₀ i) (f t₀ j) u₁).2.2 ∧
      (bisLinePiece (f t₀ k) (f t₀ l) u₂).1 * z 0 +
        (bisLinePiece (f t₀ k) (f t₀ l) u₂).2.1 * z 1 = (bisLinePiece (f t₀ k) (f t₀ l) u₂).2.2 }
    have hP_fin : ∀ u₁ u₂ : Fin 6, (P u₁ u₂).Finite := fun u₁ u₂ ↦ by
      let L₁ := bisLinePiece (f t₀ i) (f t₀ j) u₁; let L₂ := bisLinePiece (f t₀ k) (f t₀ l) u₂
      by_cases hdet : L₁.1 * L₂.2.1 - L₂.1 * L₁.2.1 = 0
      · have hrhs := hp₃ t₀ ht₀_pos ht₃ ⟨(((i, j), (k, l)), (u₁, u₂)), hij, hkl, hne⟩
        have hsame : L₁.1 = L₂.1 ∧ L₁.2.1 = L₂.2.1 := by
          fin_cases u₁ <;> fin_cases u₂ <;> simp only [L₁, L₂, bisLinePiece] at hdet ⊢ <;>
            first | exact ⟨trivial, trivial⟩ | (exfalso; norm_num at hdet)
        have hemp : P u₁ u₂ = ∅ := by
          ext z; simp only [P, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨h1, h2⟩; apply hrhs; change L₁.2.2 = L₂.2.2; rw [← h1, ← h2, hsame.1, hsame.2]
        rw [hemp]; exact Set.finite_empty
      · refine Set.Subsingleton.finite fun z₁ ⟨h11, h12⟩ z₂ ⟨h21, h22⟩ ↦ ?_
        have hx : (L₁.1 * L₂.2.1 - L₂.1 * L₁.2.1) * (z₁ 0 - z₂ 0) = 0 := by
          have := congrArg (L₂.2.1 * ·) (sub_eq_zero.mpr (h11.trans h21.symm))
          have := congrArg (L₁.2.1 * ·) (sub_eq_zero.mpr (h12.trans h22.symm)); linarith
        have hy : (L₁.1 * L₂.2.1 - L₂.1 * L₁.2.1) * (z₁ 1 - z₂ 1) = 0 := by
          have := congrArg (L₁.1 * ·) (sub_eq_zero.mpr (h12.trans h22.symm))
          have := congrArg (L₂.1 * ·) (sub_eq_zero.mpr (h11.trans h21.symm)); linarith
        exact PiLp.ext (Fin.forall_fin_two.mpr
          ⟨sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left hdet),
           sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_left hdet)⟩)
    refine ((Set.finite_iUnion fun u₁ ↦ Set.finite_iUnion fun u₂ ↦ hP_fin u₁ u₂)).subset ?_
    intro z ⟨hz1, hz2⟩
    obtain ⟨u₁, hu₁⟩ := mem_bisector_subset_lines_of_type1 (hp₂ t₀ ht₀_pos ht₂ ⟨(i, j), hij⟩) hz1
    obtain ⟨u₂, hu₂⟩ := mem_bisector_subset_lines_of_type1 (hp₂ t₀ ht₀_pos ht₂ ⟨(k, l), hkl⟩) hz2
    exact Set.mem_iUnion₂.mpr ⟨u₁, u₂, hu₁, hu₂⟩
  exact ⟨hfin, bisector_inter_ncard_le_two_of_finite
    (hp₂ t₀ ht₀_pos ht₂ ⟨(i, j), hij⟩).isVerticalPair_or_isHorizontalPair
    (hp₂ t₀ ht₀_pos ht₂ ⟨(k, l), hkl⟩).isVerticalPair_or_isHorizontalPair hfin⟩

/-- Every planar $\ell_1$-Euclidean profile on a finite candidate set admits a Type 1
representation in which any two distinct candidate-pair boundary hypersurfaces intersect in at most
two points. -/
theorem exists_isType1Rep_inter_ncard_le_two {C : Type*} [Finite C]
    (R : Finset (StrictRanking C)) (hR : IsEuclideanProfile PlaneL1 R) :
    ∃ f : C → PlaneL1, IsType1Rep R f ∧
      ∀ ⦃c₁ c₂ c₃ c₄ : C⦄, c₁ ≠ c₂ → c₃ ≠ c₄ → ({c₁, c₂} : Set C) ≠ {c₃, c₄} →
        (boundaryHypersurface f c₁ c₂ ∩ boundaryHypersurface f c₃ c₄).Finite ∧
        (boundaryHypersurface f c₁ c₂ ∩ boundaryHypersurface f c₃ c₄).ncard ≤ 2 := by
  classical
  have := Fintype.ofFinite C
  let e : C ≃ Fin (Fintype.card C) := Fintype.equivFin C
  let R' : Finset (StrictRanking (Fin (Fintype.card C))) :=
    R.map (StrictRanking.congr e).toEmbedding
  obtain ⟨g, ⟨hg_cand, hg_t1⟩, hg_inter⟩ := exists_type1_fin_inter_ncard_le_two R' (hR.congr e)
  refine ⟨g ∘ e, ⟨fun r hr ↦ ?_, fun a b hab ↦ hg_t1 (e.injective.ne hab)⟩,
    fun c₁ c₂ c₃ c₄ h12 h34 hne ↦ ?_⟩
  · obtain ⟨p, hp⟩ := hg_cand (StrictRanking.congr e r) (Finset.mem_map_of_mem _ hr)
    exact ⟨p, fun c₁ c₂ hc ↦
      hp (e c₁) (e c₂) ((StrictRanking.congr_prefers_apply e r c₁ c₂).mpr hc)⟩
  · have hset : ({e c₁, e c₂} : Set (Fin (Fintype.card C))) ≠ {e c₃, e c₄} := fun heq ↦ by
      apply hne; ext x
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff, e.apply_eq_iff_eq] using
        Set.ext_iff.mp heq (e x)
    exact hg_inter (e.injective.ne h12) (e.injective.ne h34) hset

/-- Voter-indexed form of the finite/at-most-two-point intersection representation theorem: every
planar $\ell_1$-Euclidean voter profile admits a representation `(fV, fC)` whose candidate
placement is Type 1 and whose distinct boundary hypersurfaces intersect in at most two points. -/
theorem exists_isVoterEuclideanRep_inter_ncard_le_two {V C : Type*} [Finite V] [Finite C]
    (P : V → StrictRanking C) (hP : IsVoterEuclidean PlaneL1 P) :
    ∃ (fV : V → PlaneL1) (fC : C → PlaneL1), IsVoterEuclideanRep PlaneL1 P fV fC ∧
      (∀ ⦃c₁ c₂ : C⦄, c₁ ≠ c₂ → IsType1Pair (fC c₁) (fC c₂)) ∧
      ∀ ⦃c₁ c₂ c₃ c₄ : C⦄, c₁ ≠ c₂ → c₃ ≠ c₄ → ({c₁, c₂} : Set C) ≠ {c₃, c₄} →
        (boundaryHypersurface fC c₁ c₂ ∩ boundaryHypersurface fC c₃ c₄).Finite ∧
        (boundaryHypersurface fC c₁ c₂ ∩ boundaryHypersurface fC c₃ c₄).ncard ≤ 2 := by
  classical
  have := Fintype.ofFinite V
  have hR := (isVoterEuclidean_iff_isEuclideanProfile_image P).mp hP
  obtain ⟨fC, ⟨hcand, ht1⟩, hinter⟩ :=
    exists_isType1Rep_inter_ncard_le_two (Finset.univ.image P) hR
  choose fV hfV using fun v : V ↦ hcand (P v) (Finset.mem_image_of_mem P (Finset.mem_univ v))
  exact ⟨fV, fC, fun v c₁ c₂ hc ↦ hfV v c₁ c₂ hc, ht1, hinter⟩

end Papers.arxiv_2202_03185
