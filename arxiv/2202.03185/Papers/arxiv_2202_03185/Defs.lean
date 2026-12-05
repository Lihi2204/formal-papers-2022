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

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Core Definitions for Euclidean Preferences under $\ell_1$, $\ell_2$, and $\ell_\infty$ Norms

Foundational definitions and basic properties from Sections 3.1, 3.2, and 4.1 of
`arXiv:2202.03185v2` under standard Lean axioms:
* Canonical $\ell_1$, $\ell_2$, and $\ell_\infty$ spaces (`L1Space`, `L2Space`, `LInfSpace`,
  `PlaneL1`, `PlaneL2`, `PlaneLInf`) and planar point constructors.
* Strict total preference orders (`StrictRanking`), constructors (`rankingOfEquiv`,
  `rankingOfTuple`, `rankingOfDist`), factorial count (`card_strictRanking`), last-ranked
  candidates (`StrictRanking.IsRankedLast`, `lastRankedCandidates`, `voterLastRankedCandidates`),
  and profile isomorphism (`AreIsomorphicProfiles`, `IsIsoToSubprofile`).
* Voter- and profile-indexed Euclidean representability (`IsVoterEuclideanRep`,
  `IsVoterEuclidean`, `IsCandidateRep`, `IsEuclideanProfile`), bisectors and boundary
  hypersurfaces (`bisector`, `boundaryHypersurface`), dominance zones (`dominanceZone`), ranking
  areas (`rankingArea`), convexity under $\ell_2$, and norm spheres (`normSphere`).
* Planar $\ell_1$ coordinate differences (`deltaX`, `deltaY`) and hypersurface type predicates
  (`IsType1Pair`, `IsType1Rep`, `IsType2Pair`, `IsType3Pair`, `IsVerticalPair`,
  `IsHorizontalPair`, `IsTypeHMinus`, `IsTypeVMinus`, `IsTypeHPlus`, `IsTypeVPlus`).

## Main declarations

- `Papers.arxiv_2202_03185.L1Space`, `Papers.arxiv_2202_03185.L2Space`,
  `Papers.arxiv_2202_03185.LInfSpace`, `Papers.arxiv_2202_03185.PlaneL1`,
  `Papers.arxiv_2202_03185.PlaneL2`, `Papers.arxiv_2202_03185.PlaneLInf`.
- `Papers.arxiv_2202_03185.StrictRanking`,
  `Papers.arxiv_2202_03185.AreIsomorphicProfiles`,
  `Papers.arxiv_2202_03185.IsIsoToSubprofile`.
- `Papers.arxiv_2202_03185.IsVoterEuclideanRep`,
  `Papers.arxiv_2202_03185.IsVoterEuclidean`,
  `Papers.arxiv_2202_03185.boundaryHypersurface`,
  `Papers.arxiv_2202_03185.dominanceZone`,
  `Papers.arxiv_2202_03185.rankingArea`,
  `Papers.arxiv_2202_03185.IsCandidateRep`,
  `Papers.arxiv_2202_03185.IsEuclideanProfile`.
- `Papers.arxiv_2202_03185.convex_dominanceZone_l2`,
  `Papers.arxiv_2202_03185.convex_rankingArea_l2`,
  `Papers.arxiv_2202_03185.normSphere`,
  `Papers.arxiv_2202_03185.bisector_eq_biUnion_normSphere`.
- `Papers.arxiv_2202_03185.IsType1Pair`, `Papers.arxiv_2202_03185.IsType1Rep`,
  `Papers.arxiv_2202_03185.IsType2Pair`, `Papers.arxiv_2202_03185.IsType3Pair`,
  `Papers.arxiv_2202_03185.IsVerticalPair`, `Papers.arxiv_2202_03185.IsHorizontalPair`,
  `Papers.arxiv_2202_03185.IsTypeHMinus`, `Papers.arxiv_2202_03185.IsTypeVMinus`,
  `Papers.arxiv_2202_03185.IsTypeHPlus`, `Papers.arxiv_2202_03185.IsTypeVPlus`.

## Source correspondence

- `main.tex`:
  -  (lines 160–170): `IsVoterEuclideanRep`, `IsVoterEuclidean`,
    `IsEuclideanProfile`, `isVoterEuclideanRep_iff_prefers_iff_norm_lt`,
    `isVoterEuclidean_iff_exists_sum`, `isVoterEuclidean_iff_isEuclideanProfile_image`.
  -  and Proposition 1 (lines 181–196): `bisector`,
    `boundaryHypersurface`, `boundaryHypersurface_eq_bisector`, `dominanceZone`, `rankingArea`,
    `rankingArea_eq_biInter`, `convex_dominanceZone_l2`, `convex_rankingArea_l2`,
    `IsCandidateRep`, `isVoterEuclidean_iff_exists_rankingArea_nonempty`,
    `isEuclideanProfile_iff_exists_isCandidateRep`.
  -  (lines 301–304): `normSphere`, `bisector_eq_biUnion_normSphere`,
    `boundaryHypersurface_eq_biUnion_normSphere`.
  -  (lines 383–598): `deltaX`, `deltaY`, `IsType1Pair`, `IsType1Rep`,
    `IsType2Pair`, `IsType3Pair`, `IsVerticalPair`, `IsHorizontalPair`, `IsTypeHMinus`,
    `IsTypeVMinus`, `IsTypeHPlus`, `IsTypeVPlus`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2202_03185

/-! ### Canonical Normed Spaces -/

/-- The $d$-dimensional real vector space equipped with the $\ell_1$ norm. -/
abbrev L1Space (d : ℕ) : Type := PiLp 1 (fun _ : Fin d ↦ ℝ)

/-- The $d$-dimensional real vector space equipped with the $\ell_2$ (Euclidean) norm. -/
abbrev L2Space (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

/-- The $d$-dimensional real vector space equipped with the $\ell_\infty$ norm. -/
abbrev LInfSpace (d : ℕ) : Type := PiLp ⊤ (fun _ : Fin d ↦ ℝ)

/-- The real plane $\mathbb{R}^2$ equipped with the $\ell_1$ norm. -/
abbrev PlaneL1 : Type := L1Space 2

/-- The real plane $\mathbb{R}^2$ equipped with the $\ell_2$ norm. -/
abbrev PlaneL2 : Type := L2Space 2

/-- The real plane $\mathbb{R}^2$ equipped with the $\ell_\infty$ norm. -/
abbrev PlaneLInf : Type := LInfSpace 2

/-- Construct a point in `PlaneL1` from its coordinates `(x, y)`. -/
def planeL1Pt (x y : ℝ) : PlaneL1 := WithLp.toLp 1 ![x, y]

/-- Construct a point in `PlaneL2` from its coordinates `(x, y)`. -/
def planeL2Pt (x y : ℝ) : PlaneL2 := WithLp.toLp 2 ![x, y]

/-- Construct a point in `PlaneLInf` from its coordinates `(x, y)`. -/
def planeLInfPt (x y : ℝ) : PlaneLInf := WithLp.toLp ⊤ ![x, y]

/-- Definition unfolding for `planeL1Pt`. -/
theorem planeL1Pt_def (x y : ℝ) : planeL1Pt x y = WithLp.toLp 1 ![x, y] := rfl

/-- Definition unfolding for `planeL2Pt`. -/
theorem planeL2Pt_def (x y : ℝ) : planeL2Pt x y = WithLp.toLp 2 ![x, y] := rfl

/-- Definition unfolding for `planeLInfPt`. -/
theorem planeLInfPt_def (x y : ℝ) : planeLInfPt x y = WithLp.toLp ⊤ ![x, y] := rfl

@[simp] theorem planeL1Pt_zero (x y : ℝ) : planeL1Pt x y 0 = x := rfl
@[simp] theorem planeL1Pt_one (x y : ℝ) : planeL1Pt x y 1 = y := rfl
@[simp] theorem planeL2Pt_zero (x y : ℝ) : planeL2Pt x y 0 = x := rfl
@[simp] theorem planeL2Pt_one (x y : ℝ) : planeL2Pt x y 1 = y := rfl
@[simp] theorem planeLInfPt_zero (x y : ℝ) : planeLInfPt x y 0 = x := rfl
@[simp] theorem planeLInfPt_one (x y : ℝ) : planeLInfPt x y 1 = y := rfl

/-- Coordinate formula for the $\ell_1$ norm on `L1Space d`. -/
theorem norm_l1Space {d : ℕ} (p : L1Space d) : ‖p‖ = ∑ i : Fin d, |p i| := by
  rw [PiLp.norm_eq_of_L1]; simp only [Real.norm_eq_abs]

/-- Coordinate formula for the $\ell_1$ distance between two points in `L1Space d`. -/
theorem norm_sub_l1Space {d : ℕ} (p q : L1Space d) : ‖p - q‖ = ∑ i : Fin d, |p i - q i| := by
  rw [norm_l1Space]; simp only [PiLp.sub_apply]

/-- Coordinate formula for the $\ell_1$ distance between two points in `PlaneL1`. -/
theorem norm_sub_planeL1 (p q : PlaneL1) : ‖p - q‖ = |p 0 - q 0| + |p 1 - q 1| := by
  rw [norm_sub_l1Space, Fin.sum_univ_two]

/-- Coordinate formula for the squared $\ell_2$ norm on `L2Space d`. -/
theorem norm_sq_l2Space {d : ℕ} (p : L2Space d) : ‖p‖ ^ 2 = ∑ i : Fin d, (p i) ^ 2 :=
  EuclideanSpace.real_norm_sq_eq p

/-- Coordinate formula for the squared $\ell_2$ distance between two points in `L2Space d`. -/
theorem norm_sq_sub_l2Space {d : ℕ} (p q : L2Space d) :
    ‖p - q‖ ^ 2 = ∑ i : Fin d, (p i - q i) ^ 2 := by
  rw [norm_sq_l2Space]; simp only [PiLp.sub_apply]

/-- Coordinate formula for the squared $\ell_2$ distance between two points in `PlaneL2`. -/
theorem norm_sq_sub_planeL2 (p q : PlaneL2) :
    ‖p - q‖ ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [norm_sq_sub_l2Space, Fin.sum_univ_two]

/-- Coordinate supremum formula for the $\ell_\infty$ norm on `LInfSpace d` when `d ≠ 0`. -/
theorem norm_lInfSpace {d : ℕ} [NeZero d] (p : LInfSpace d) :
    ‖p‖ = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |p i|) := by
  rw [PiLp.norm_eq_ciSup]
  refine le_antisymm (ciSup_le fun i ↦ ?_) (Finset.sup'_le _ _ fun i _ ↦ ?_)
  · simpa only [Real.norm_eq_abs] using Finset.le_sup' (fun j ↦ |p j|) (Finset.mem_univ i)
  · simpa only [Real.norm_eq_abs] using
      le_ciSup (Finite.bddAbove_range (fun j : Fin d ↦ ‖p j‖)) i

/-- Coordinate supremum formula for the $\ell_\infty$ distance on `LInfSpace d` when `d ≠ 0`. -/
theorem norm_sub_lInfSpace {d : ℕ} [NeZero d] (p q : LInfSpace d) :
    ‖p - q‖ = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |p i - q i|) := by
  rw [norm_lInfSpace]; simp only [PiLp.sub_apply]

/-- Coordinate maximum formula for the $\ell_\infty$ distance between two points in `PlaneLInf`. -/
theorem norm_sub_planeLInf (p q : PlaneLInf) : ‖p - q‖ = max |p 0 - q 0| |p 1 - q 1| := by
  rw [norm_sub_lInfSpace]
  refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) (max_le ?_ ?_)
  · fin_cases i <;> [exact le_max_left _ _; exact le_max_right _ _]
  · exact Finset.le_sup' (fun i : Fin 2 ↦ |p i - q i|) (Finset.mem_univ 0)
  · exact Finset.le_sup' (fun i : Fin 2 ↦ |p i - q i|) (Finset.mem_univ 1)

/-! ### Strict Rankings and Profile Isomorphisms -/

/-- A strict total preference order (ranking without ties) over a candidate type `C`. -/
def StrictRanking (C : Type*) : Type _ :=
  { r : C → C → Prop // IsStrictTotalOrder C r }

namespace StrictRanking

/-- Preference relation of a strict ranking: `r.prefers c₁ c₂` means `c₁` is preferred to `c₂`.
-/
def prefers {C : Type*} (r : StrictRanking C) (c₁ c₂ : C) : Prop := r.1 c₁ c₂

/-- Definition unfolding for `StrictRanking.prefers`. -/
theorem prefers_def {C : Type*} (r : StrictRanking C) (c₁ c₂ : C) :
    r.prefers c₁ c₂ ↔ r.1 c₁ c₂ := Iff.rfl

@[ext] theorem ext {C : Type*} {r₁ r₂ : StrictRanking C}
    (h : ∀ c₁ c₂ : C, r₁.prefers c₁ c₂ ↔ r₂.prefers c₁ c₂) : r₁ = r₂ :=
  Subtype.ext (funext fun c₁ ↦ funext fun c₂ ↦ propext (h c₁ c₂))

/-- Strict preference is irreflexive. -/
theorem prefers_irrefl {C : Type*} (r : StrictRanking C) (c : C) : ¬ r.prefers c c :=
  r.2.toIsStrictOrder.toIrrefl.irrefl c

/-- Strict preference is transitive. -/
theorem prefers_trans {C : Type*} (r : StrictRanking C) {c₁ c₂ c₃ : C}
    (h₁₂ : r.prefers c₁ c₂) (h₂₃ : r.prefers c₂ c₃) : r.prefers c₁ c₃ :=
  r.2.toIsStrictOrder.toIsTrans.trans c₁ c₂ c₃ h₁₂ h₂₃

/-- Strict preference is asymmetric. -/
theorem prefers_asymm {C : Type*} (r : StrictRanking C) {c₁ c₂ : C}
    (h : r.prefers c₁ c₂) : ¬ r.prefers c₂ c₁ :=
  fun h' ↦ r.prefers_irrefl c₁ (r.prefers_trans h h')

/-- Strict preference is trichotomous. -/
theorem prefers_trichotomous {C : Type*} (r : StrictRanking C) (c₁ c₂ : C) :
    r.prefers c₁ c₂ ∨ c₁ = c₂ ∨ r.prefers c₂ c₁ :=
  r.2.toTrichotomous.rel_or_eq_or_rel_swap

/-- Distinctness of strictly comparable candidates. -/
theorem prefers_ne {C : Type*} (r : StrictRanking C) {c₁ c₂ : C}
    (h : r.prefers c₁ c₂) : c₁ ≠ c₂ := by rintro rfl; exact r.prefers_irrefl c₁ h

/-- Pull back a strict ranking along an equivalence `e : C₁ ≃ C₂`. -/
def comap {C₁ C₂ : Type*} (e : C₁ ≃ C₂) (r : StrictRanking C₂) : StrictRanking C₁ :=
  ⟨fun c₁ c₂ ↦ r.prefers (e c₁) (e c₂), let _ := r.2; InvImage.isStrictTotalOrder e.injective⟩

@[simp] theorem comap_prefers_iff {C₁ C₂ : Type*} (e : C₁ ≃ C₂) (r : StrictRanking C₂)
    (c₁ c₂ : C₁) : (comap e r).prefers c₁ c₂ ↔ r.prefers (e c₁) (e c₂) := Iff.rfl

/-- Equivalence on strict rankings induced by a bijection `e : C₁ ≃ C₂` on candidates. -/
def congr {C₁ C₂ : Type*} (e : C₁ ≃ C₂) : StrictRanking C₁ ≃ StrictRanking C₂ where
  toFun r := comap e.symm r
  invFun r := comap e r
  left_inv r := by ext c₁ c₂; simp only [comap_prefers_iff, Equiv.symm_apply_apply]
  right_inv r := by ext d₁ d₂; simp only [comap_prefers_iff, Equiv.apply_symm_apply]

/-- Unfolding `StrictRanking.congr` in terms of `StrictRanking.comap`. -/
theorem congr_apply_eq_comap {C₁ C₂ : Type*} (e : C₁ ≃ C₂) (r : StrictRanking C₁) :
    congr e r = comap e.symm r := rfl

@[simp] theorem congr_prefers_iff {C₁ C₂ : Type*} (e : C₁ ≃ C₂) (r : StrictRanking C₁)
    (d₁ d₂ : C₂) : (congr e r).prefers d₁ d₂ ↔ r.prefers (e.symm d₁) (e.symm d₂) := Iff.rfl

/-- Preference equivalence under `StrictRanking.congr` at mapped candidates. -/
theorem congr_prefers_apply {C₁ C₂ : Type*} (e : C₁ ≃ C₂) (r : StrictRanking C₁) (c₁ c₂ : C₁) :
    (congr e r).prefers (e c₁) (e c₂) ↔ r.prefers c₁ c₂ := by
  simp only [congr_prefers_iff, Equiv.symm_apply_apply]

@[simp] theorem congr_symm {C₁ C₂ : Type*} (e : C₁ ≃ C₂) : (congr e).symm = congr e.symm := by
  ext r d₁ d₂; simp only [Equiv.symm_symm, congr_prefers_iff]; rfl

@[simp] theorem congr_refl {C : Type*} :
    congr (Equiv.refl C) = Equiv.refl (StrictRanking C) := by
  ext r c₁ c₂; simp only [congr_prefers_iff, Equiv.refl_symm, Equiv.refl_apply]

@[simp] theorem congr_trans {C₁ C₂ C₃ : Type*} (e₁ : C₁ ≃ C₂) (e₂ : C₂ ≃ C₃) :
    (congr e₁).trans (congr e₂) = congr (e₁.trans e₂) := by
  ext r x₁ x₂; simp only [Equiv.trans_apply, congr_prefers_iff, Equiv.symm_trans_apply]

/-- Predicate asserting that candidate `c` is ranked strictly last by `r`. -/
def IsRankedLast {C : Type*} (r : StrictRanking C) (c : C) : Prop :=
  ∀ c' : C, c' ≠ c → r.prefers c' c

/-- Definition unfolding for `StrictRanking.IsRankedLast`. -/
theorem isRankedLast_iff {C : Type*} (r : StrictRanking C) (c : C) :
    r.IsRankedLast c ↔ ∀ c' : C, c' ≠ c → r.prefers c' c := Iff.rfl

/-- Transport `IsRankedLast` along a candidate equivalence. -/
theorem IsRankedLast.congr {C₁ C₂ : Type*} {r : StrictRanking C₁} {c : C₁}
    (h : r.IsRankedLast c) (e : C₁ ≃ C₂) : (congr e r).IsRankedLast (e c) := by
  intro d hd; rw [congr_prefers_iff, Equiv.symm_apply_apply]
  exact h (e.symm d) fun heq ↦ hd (by simpa only [Equiv.apply_symm_apply] using congrArg e heq)

end StrictRanking

/-- Construct a `StrictRanking C` from an ordering bijection `σ : Fin n ≃ C`, where `σ 0` is the
most preferred candidate and `σ (n - 1)` is the least preferred candidate. -/
def rankingOfEquiv {n : ℕ} {C : Type*} (σ : Fin n ≃ C) : StrictRanking C :=
  ⟨fun c₁ c₂ ↦ σ.symm c₁ < σ.symm c₂, InvImage.isStrictTotalOrder σ.symm.injective⟩

@[simp] theorem prefers_rankingOfEquiv_iff {n : ℕ} {C : Type*} (σ : Fin n ≃ C) (c₁ c₂ : C) :
    (rankingOfEquiv σ).prefers c₁ c₂ ↔ σ.symm c₁ < σ.symm c₂ := Iff.rfl

/-- `rankingOfEquiv` is injective. -/
theorem rankingOfEquiv_injective {n : ℕ} {C : Type*} :
    Function.Injective (rankingOfEquiv (n := n) (C := C)) := by
  intro σ₁ σ₂ h; ext i
  suffices hsymm : ∀ c : C, σ₁.symm c = σ₂.symm c by
    apply σ₁.symm.injective; rw [Equiv.symm_apply_apply, hsymm, Equiv.symm_apply_apply]
  intro c
  have hcard : (Finset.Iio (σ₁.symm c)).card = (Finset.Iio (σ₂.symm c)).card := by
    refine Finset.card_bij (fun j _ ↦ σ₂.symm (σ₁ j)) ?_ (fun _ _ _ _ hj ↦
      σ₁.injective (σ₂.symm.injective hj)) fun k hk ↦ ⟨σ₁.symm (σ₂ k), ?_, by simp⟩
    · intro j hj; rw [Finset.mem_Iio] at hj ⊢
      have hp : (rankingOfEquiv σ₂).prefers (σ₁ j) c := h ▸ by
        simpa only [prefers_rankingOfEquiv_iff, Equiv.symm_apply_apply] using hj
      simpa only [prefers_rankingOfEquiv_iff] using hp
    · rw [Finset.mem_Iio] at hk ⊢
      have hp : (rankingOfEquiv σ₁).prefers (σ₂ k) c := h.symm ▸ by
        simpa only [prefers_rankingOfEquiv_iff, Equiv.symm_apply_apply] using hk
      simpa only [prefers_rankingOfEquiv_iff] using hp
  rw [Fin.card_Iio, Fin.card_Iio] at hcard; exact Fin.ext hcard

/-- Construct a `StrictRanking (Fin m)` from an injective tuple `t : Fin m → Fin m`. -/
noncomputable def rankingOfTuple {m : ℕ} (t : Fin m → Fin m) (ht : Function.Injective t) :
    StrictRanking (Fin m) :=
  rankingOfEquiv (Equiv.ofBijective t ((Finite.injective_iff_bijective).mp ht))

@[simp] theorem prefers_rankingOfTuple_iff {m : ℕ} (t : Fin m → Fin m)
    (ht : Function.Injective t) (c₁ c₂ : Fin m) :
    (rankingOfTuple t ht).prefers c₁ c₂ ↔ ∃ i j : Fin m, t i = c₁ ∧ t j = c₂ ∧ i < j := by
  let σ : Fin m ≃ Fin m := Equiv.ofBijective t ((Finite.injective_iff_bijective).mp ht)
  change σ.symm c₁ < σ.symm c₂ ↔ _
  refine ⟨fun hlt ↦ ⟨σ.symm c₁, σ.symm c₂, σ.apply_symm_apply c₁, σ.apply_symm_apply c₂, hlt⟩,
    fun ⟨i, j, hi, hj, hlt⟩ ↦ ?_⟩
  subst hi hj
  have hi' : σ.symm (t i) = i := σ.symm_apply_apply i
  have hj' : σ.symm (t j) = j := σ.symm_apply_apply j
  rwa [hi', hj']

/-- Evaluation of `(rankingOfTuple t ht).prefers` at tuple entries `t i` and `t j`. -/
theorem prefers_rankingOfTuple_apply {m : ℕ} (t : Fin m → Fin m) (ht : Function.Injective t)
    (i j : Fin m) : (rankingOfTuple t ht).prefers (t i) (t j) ↔ i < j := by
  rw [prefers_rankingOfTuple_iff]
  exact ⟨fun ⟨_, _, hi', hj', hlt⟩ ↦ by rwa [ht hi', ht hj'] at hlt, fun h ↦ ⟨i, j, rfl, rfl, h⟩⟩

/-- Two tuple-generated strict rankings coincide iff their defining tuples coincide. -/
theorem rankingOfTuple_eq_iff {m : ℕ} {t₁ t₂ : Fin m → Fin m}
    (ht₁ : Function.Injective t₁) (ht₂ : Function.Injective t₂) :
    rankingOfTuple t₁ ht₁ = rankingOfTuple t₂ ht₂ ↔ t₁ = t₂ :=
  ⟨fun h ↦ funext fun i ↦ DFunLike.congr_fun (rankingOfEquiv_injective h) i,
    fun h ↦ by subst h; rfl⟩

/-- Construct the `StrictRanking C` induced by a voter position `v` with pairwise distinct
distances to all candidates in `f`. -/
noncomputable def rankingOfDist {E : Type*} [SeminormedAddCommGroup E] {C : Type*}
    (f : C → E) (v : E) (hinj : Function.Injective (fun c ↦ ‖v - f c‖)) : StrictRanking C :=
  ⟨fun c₁ c₂ ↦ ‖v - f c₁‖ < ‖v - f c₂‖, InvImage.isStrictTotalOrder hinj⟩

@[simp] theorem prefers_rankingOfDist_iff {E : Type*} [SeminormedAddCommGroup E] {C : Type*}
    (f : C → E) (v : E) (hinj : Function.Injective (fun c ↦ ‖v - f c‖)) (c₁ c₂ : C) :
    (rankingOfDist f v hinj).prefers c₁ c₂ ↔ ‖v - f c₁‖ < ‖v - f c₂‖ := Iff.rfl

/-- Equivalence between `StrictRanking C` and ordering bijections `Fin (Fintype.card C) ≃ C`
for any finite type `C`. -/
noncomputable def strictRankingEquiv {C : Type*} [Fintype C] :
    StrictRanking C ≃ (Fin (Fintype.card C) ≃ C) :=
  let rankSet (r : StrictRanking C) (c : C) : Finset C := by
    classical exact Finset.univ.filter fun x ↦ r.prefers x c
  let rankIdx (r : StrictRanking C) (c : C) : Fin (Fintype.card C) :=
    ⟨(rankSet r c).card, by
      refine Finset.card_lt_card (Finset.ssubset_univ_iff.mpr fun h ↦ ?_)
      have hc : c ∈ rankSet r c := h.symm ▸ Finset.mem_univ c
      classical rw [Finset.mem_filter] at hc; exact r.prefers_irrefl c hc.2⟩
  have hlt : ∀ r : StrictRanking C, ∀ {c₁ c₂ : C},
      r.prefers c₁ c₂ → rankIdx r c₁ < rankIdx r c₂ := by
    intro r c₁ c₂ h; classical
    change (rankSet r c₁).card < (rankSet r c₂).card
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun x hx ↦ ?_).mpr ⟨c₁, ?_, ?_⟩)
    · simp only [rankSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact r.prefers_trans hx h
    · simp only [rankSet, Finset.mem_filter, Finset.mem_univ, true_and]; exact h
    · simp only [rankSet, Finset.mem_filter, Finset.mem_univ, true_and]; exact r.prefers_irrefl c₁
  have hiff : ∀ r : StrictRanking C, ∀ c₁ c₂ : C,
      rankIdx r c₁ < rankIdx r c₂ ↔ r.prefers c₁ c₂ := by
    intro r c₁ c₂; refine ⟨fun h ↦ ?_, hlt r⟩
    rcases r.prefers_trichotomous c₁ c₂ with h12 | rfl | h21
    · exact h12
    · exact absurd h (lt_irrefl _)
    · exact absurd (lt_trans h (hlt r h21)) (lt_irrefl _)
  have hbij : ∀ r : StrictRanking C, Function.Bijective (rankIdx r) := fun r ↦ by
    refine (Fintype.bijective_iff_injective_and_card (rankIdx r)).mpr ⟨fun c₁ c₂ heq ↦ ?_, by simp⟩
    rcases r.prefers_trichotomous c₁ c₂ with h12 | rfl | h21
    · exact absurd heq (ne_of_lt (hlt r h12))
    · rfl
    · exact absurd heq.symm (ne_of_lt (hlt r h21))
  { toFun := fun r ↦ (Equiv.ofBijective (rankIdx r) (hbij r)).symm
    invFun := fun σ ↦ rankingOfEquiv σ
    left_inv := fun r ↦ by
      ext c₁ c₂; simp only [prefers_rankingOfEquiv_iff, Equiv.symm_symm, Equiv.coe_ofBijective]
      exact hiff r c₁ c₂
    right_inv := fun σ ↦ by
      refine rankingOfEquiv_injective ?_; ext c₁ c₂
      simp only [prefers_rankingOfEquiv_iff, Equiv.symm_symm, Equiv.coe_ofBijective]
      exact hiff (rankingOfEquiv σ) c₁ c₂ }

@[simp] theorem strictRankingEquiv_symm_apply {C : Type*} [Fintype C]
    (σ : Fin (Fintype.card C) ≃ C) : strictRankingEquiv.symm σ = rankingOfEquiv σ := rfl

/-- Finite type instance on `StrictRanking C` when `C` is finite. -/
noncomputable instance instFintypeStrictRanking {C : Type*} [Fintype C] :
    Fintype (StrictRanking C) := by
  classical exact Fintype.ofEquiv (Fin (Fintype.card C) ≃ C) strictRankingEquiv.symm

/-- The number of strict rankings on a finite candidate set `C` is `(Fintype.card C)!`. -/
theorem card_strictRanking {C : Type*} [Fintype C] :
    Fintype.card (StrictRanking C) = (Fintype.card C).factorial := by
  classical
  rw [Fintype.card_congr (strictRankingEquiv (C := C))]
  let e : (Fin (Fintype.card C) ≃ C) ≃ (Fin (Fintype.card C) ≃ Fin (Fintype.card C)) :=
    Equiv.equivCongr (Equiv.refl _) (Fintype.equivFin C)
  rw [Fintype.card_congr e, Fintype.card_perm, Fintype.card_fin]

/-- The finset of candidates ranked last by at least one ranking in `R`. -/
noncomputable def lastRankedCandidates {C : Type*} [Fintype C]
    (R : Finset (StrictRanking C)) : Finset C := by
  classical exact Finset.univ.filter fun c ↦ ∃ r ∈ R, r.IsRankedLast c

@[simp] theorem mem_lastRankedCandidates_iff {C : Type*} [Fintype C]
    (R : Finset (StrictRanking C)) (c : C) :
    c ∈ lastRankedCandidates R ↔ ∃ r ∈ R, r.IsRankedLast c := by
  classical simp only [lastRankedCandidates, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The finset of candidates ranked last by at least one voter in `P : V → StrictRanking C`. -/
noncomputable def voterLastRankedCandidates {C : Type*} [Fintype C] {V : Type*} [Fintype V]
    (P : V → StrictRanking C) : Finset C := by
  classical exact Finset.univ.filter fun c ↦ ∃ v : V, (P v).IsRankedLast c

@[simp] theorem mem_voterLastRankedCandidates_iff {C : Type*} [Fintype C] {V : Type*} [Fintype V]
    (P : V → StrictRanking C) (c : C) :
    c ∈ voterLastRankedCandidates P ↔ ∃ v : V, (P v).IsRankedLast c := by
  classical simp only [voterLastRankedCandidates, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Two profiles `R₁` and `R₂` are isomorphic if a bijection on candidates matches their sets of
rankings. -/
def AreIsomorphicProfiles {C₁ C₂ : Type*}
    (R₁ : Finset (StrictRanking C₁)) (R₂ : Finset (StrictRanking C₂)) : Prop :=
  ∃ e : C₁ ≃ C₂, ∀ r : StrictRanking C₁, r ∈ R₁ ↔ StrictRanking.congr e r ∈ R₂

/-- Profile `R₁` is isomorphic to a subprofile of `R₂` if a bijection on candidates embeds `R₁`
into `R₂`. -/
def IsIsoToSubprofile {C₁ C₂ : Type*}
    (R₁ : Finset (StrictRanking C₁)) (R₂ : Finset (StrictRanking C₂)) : Prop :=
  ∃ e : C₁ ≃ C₂, ∀ r ∈ R₁, StrictRanking.congr e r ∈ R₂

/-- Reflexivity of profile isomorphism. -/
theorem AreIsomorphicProfiles.refl {C : Type*} (R : Finset (StrictRanking C)) :
    AreIsomorphicProfiles R R :=
  ⟨Equiv.refl C, fun r ↦ by simp only [StrictRanking.congr_refl, Equiv.refl_apply]⟩

/-- Symmetry of profile isomorphism. -/
theorem AreIsomorphicProfiles.symm {C₁ C₂ : Type*} {R₁ : Finset (StrictRanking C₁)}
    {R₂ : Finset (StrictRanking C₂)} (h : AreIsomorphicProfiles R₁ R₂) :
    AreIsomorphicProfiles R₂ R₁ := by
  rcases h with ⟨e, he⟩; refine ⟨e.symm, fun r ↦ ?_⟩
  have h1 := he (StrictRanking.congr e.symm r)
  have h2 : StrictRanking.congr e (StrictRanking.congr e.symm r) = r := by
    rw [← StrictRanking.congr_symm]; exact (StrictRanking.congr e).apply_symm_apply r
  rw [h2] at h1; exact h1.symm

/-- Transitivity of profile isomorphism. -/
theorem AreIsomorphicProfiles.trans {C₁ C₂ C₃ : Type*} {R₁ : Finset (StrictRanking C₁)}
    {R₂ : Finset (StrictRanking C₂)} {R₃ : Finset (StrictRanking C₃)}
    (h₁₂ : AreIsomorphicProfiles R₁ R₂) (h₂₃ : AreIsomorphicProfiles R₂ R₃) :
    AreIsomorphicProfiles R₁ R₃ := by
  rcases h₁₂ with ⟨e₁, he₁⟩; rcases h₂₃ with ⟨e₂, he₂⟩; refine ⟨e₁.trans e₂, fun r ↦ ?_⟩
  rw [← StrictRanking.congr_trans]; exact (he₁ r).trans (he₂ (StrictRanking.congr e₁ r))

/-- An isomorphic profile is in particular isomorphic to a subprofile. -/
theorem AreIsomorphicProfiles.isIsoToSubprofile {C₁ C₂ : Type*}
    {R₁ : Finset (StrictRanking C₁)} {R₂ : Finset (StrictRanking C₂)}
    (h : AreIsomorphicProfiles R₁ R₂) : IsIsoToSubprofile R₁ R₂ :=
  let ⟨e, he⟩ := h; ⟨e, fun r hr ↦ (he r).mp hr⟩

/-- Reflexivity of subprofile isomorphism. -/
theorem IsIsoToSubprofile.refl {C : Type*} (R : Finset (StrictRanking C)) :
    IsIsoToSubprofile R R :=
  ⟨Equiv.refl C, fun r hr ↦ by simpa only [StrictRanking.congr_refl, Equiv.refl_apply] using hr⟩

/-- Transitivity of subprofile isomorphism. -/
theorem IsIsoToSubprofile.trans {C₁ C₂ C₃ : Type*} {R₁ : Finset (StrictRanking C₁)}
    {R₂ : Finset (StrictRanking C₂)} {R₃ : Finset (StrictRanking C₃)}
    (h₁₂ : IsIsoToSubprofile R₁ R₂) (h₂₃ : IsIsoToSubprofile R₂ R₃) :
    IsIsoToSubprofile R₁ R₃ := by
  rcases h₁₂ with ⟨e₁, he₁⟩; rcases h₂₃ with ⟨e₂, he₂⟩; refine ⟨e₁.trans e₂, fun r hr ↦ ?_⟩
  rw [← StrictRanking.congr_trans]; exact he₂ _ (he₁ r hr)

/-! ### Euclidean Representations, Boundary Hypersurfaces, and Dominance Zones -/

/-- A pair `(fV, fC)` of voter and candidate embeddings into `E` is a Euclidean representation of
`P` if every voter is strictly closer to her preferred candidate. -/
def IsVoterEuclideanRep (E : Type*) [SeminormedAddCommGroup E] {V C : Type*}
    (P : V → StrictRanking C) (fV : V → E) (fC : C → E) : Prop :=
  ∀ (v : V) (c₁ c₂ : C), (P v).prefers c₁ c₂ → ‖fV v - fC c₁‖ < ‖fV v - fC c₂‖

/-- For strict total preference orders, the distance implication in a Euclidean representation is
equivalent to a distance biconditional. -/
theorem isVoterEuclideanRep_iff_prefers_iff_norm_lt
    (E : Type*) [SeminormedAddCommGroup E] {V C : Type*}
    (P : V → StrictRanking C) (fV : V → E) (fC : C → E) :
    IsVoterEuclideanRep E P fV fC ↔
      ∀ (v : V) (c₁ c₂ : C), (P v).prefers c₁ c₂ ↔ ‖fV v - fC c₁‖ < ‖fV v - fC c₂‖ := by
  refine ⟨fun h v c₁ c₂ ↦ ⟨h v c₁ c₂, fun hlt ↦ ?_⟩, fun h v c₁ c₂ hc ↦ (h v c₁ c₂).mp hc⟩
  rcases (P v).prefers_trichotomous c₁ c₂ with h12 | rfl | h21
  · exact h12
  · exact absurd hlt (lt_irrefl _)
  · exact absurd (lt_trans hlt (h v c₂ c₁ h21)) (lt_irrefl _)

/-- A voter-indexed profile `P` is Euclidean in `E` if it admits a Euclidean representation in `E`.
-/
def IsVoterEuclidean (E : Type*) [SeminormedAddCommGroup E] {V C : Type*}
    (P : V → StrictRanking C) : Prop :=
  ∃ (fV : V → E) (fC : C → E), IsVoterEuclideanRep E P fV fC

/-- Equivalence between separate voter/candidate maps and a combined embedding on `V ⊕ C`. -/
theorem isVoterEuclidean_iff_exists_sum
    (E : Type*) [SeminormedAddCommGroup E] {V C : Type*} (P : V → StrictRanking C) :
    IsVoterEuclidean E P ↔
      ∃ f : V ⊕ C → E, ∀ (v : V) (c₁ c₂ : C), (P v).prefers c₁ c₂ →
        ‖f (.inl v) - f (.inr c₁)‖ < ‖f (.inl v) - f (.inr c₂)‖ :=
  ⟨fun ⟨fV, fC, h⟩ ↦ ⟨Sum.elim fV fC, h⟩,
    fun ⟨f, h⟩ ↦ ⟨fun v ↦ f (.inl v), fun c ↦ f (.inr c), h⟩⟩

/-- The equidistant bisector `{ p : E | ‖p₁ - p‖ = ‖p₂ - p‖ }` of two points `p₁, p₂ ∈ E`. -/
def bisector {E : Type*} [SeminormedAddCommGroup E] (p₁ p₂ : E) : Set E :=
  { p : E | ‖p₁ - p‖ = ‖p₂ - p‖ }

@[simp] theorem mem_bisector_iff {E : Type*} [SeminormedAddCommGroup E] (p₁ p₂ p : E) :
    p ∈ bisector p₁ p₂ ↔ ‖p₁ - p‖ = ‖p₂ - p‖ := Iff.rfl

/-- Symmetry of `bisector`. -/
theorem bisector_comm {E : Type*} [SeminormedAddCommGroup E] (p₁ p₂ : E) :
    bisector p₁ p₂ = bisector p₂ p₁ := by
  ext p; simp only [mem_bisector_iff, eq_comm]

/-- The boundary hypersurface `H_f(c₁, c₂) = { p : E | ‖f c₁ - p‖ = ‖f c₂ - p‖ }`. -/
def boundaryHypersurface {E : Type*} [SeminormedAddCommGroup E] {C : Type*}
    (f : C → E) (c₁ c₂ : C) : Set E :=
  { p : E | ‖f c₁ - p‖ = ‖f c₂ - p‖ }

@[simp] theorem mem_boundaryHypersurface_iff {E : Type*} [SeminormedAddCommGroup E] {C : Type*}
    (f : C → E) (c₁ c₂ : C) (p : E) :
    p ∈ boundaryHypersurface f c₁ c₂ ↔ ‖f c₁ - p‖ = ‖f c₂ - p‖ := Iff.rfl

/-- `boundaryHypersurface f c₁ c₂` coincides with `bisector (f c₁) (f c₂)`. -/
theorem boundaryHypersurface_eq_bisector {E : Type*} [SeminormedAddCommGroup E] {C : Type*}
    (f : C → E) (c₁ c₂ : C) : boundaryHypersurface f c₁ c₂ = bisector (f c₁) (f c₂) := rfl

/-- Symmetry of `boundaryHypersurface`. -/
theorem boundaryHypersurface_comm {E : Type*} [SeminormedAddCommGroup E] {C : Type*}
    (f : C → E) (c₁ c₂ : C) :
    boundaryHypersurface f c₁ c₂ = boundaryHypersurface f c₂ c₁ :=
  bisector_comm (f c₁) (f c₂)

/-- The dominance zone `D_f(c₁, c₂) = { p : E | ‖f c₁ - p‖ < ‖f c₂ - p‖ }`. -/
def dominanceZone {E : Type*} [SeminormedAddCommGroup E] {C : Type*}
    (f : C → E) (c₁ c₂ : C) : Set E :=
  { p : E | ‖f c₁ - p‖ < ‖f c₂ - p‖ }

@[simp] theorem mem_dominanceZone_iff {E : Type*} [SeminormedAddCommGroup E] {C : Type*}
    (f : C → E) (c₁ c₂ : C) (p : E) :
    p ∈ dominanceZone f c₁ c₂ ↔ ‖f c₁ - p‖ < ‖f c₂ - p‖ := Iff.rfl

/-- The preference ranking area `D_f(r)` of points whose distances to `f` realize `r`. -/
def rankingArea {E : Type*} [SeminormedAddCommGroup E] {C : Type*}
    (f : C → E) (r : StrictRanking C) : Set E :=
  { p : E | ∀ c₁ c₂ : C, r.prefers c₁ c₂ → ‖p - f c₁‖ < ‖p - f c₂‖ }

@[simp] theorem mem_rankingArea_iff {E : Type*} [SeminormedAddCommGroup E] {C : Type*}
    (f : C → E) (r : StrictRanking C) (p : E) :
    p ∈ rankingArea f r ↔ ∀ c₁ c₂ : C, r.prefers c₁ c₂ → ‖p - f c₁‖ < ‖p - f c₂‖ := Iff.rfl

/-- A voter position `v` with pairwise distinct distances to `f` lies in the preference area of
`rankingOfDist f v hinj`. -/
theorem mem_rankingArea_rankingOfDist {E : Type*} [SeminormedAddCommGroup E] {C : Type*}
    (f : C → E) (v : E) (hinj : Function.Injective (fun c ↦ ‖v - f c‖)) :
    v ∈ rankingArea f (rankingOfDist f v hinj) := fun _ _ h ↦ h

/-- Two distinct strict rankings have disjoint ranking areas. -/
theorem rankingArea_disjoint_of_ne {E : Type*} [SeminormedAddCommGroup E] {C : Type*}
    (f : C → E) {r₁ r₂ : StrictRanking C} (hne : r₁ ≠ r₂) :
    Disjoint (rankingArea f r₁) (rankingArea f r₂) := by
  rw [Set.disjoint_left]
  intro p hp₁ hp₂
  apply hne
  ext c₁ c₂
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases r₂.prefers_trichotomous c₁ c₂ with h2 | rfl | h2
    · exact h2
    · exact absurd h (r₁.prefers_irrefl c₁)
    · exact absurd ((hp₁ c₁ c₂ h).trans (hp₂ c₂ c₁ h2)) (lt_irrefl _)
  · rcases r₁.prefers_trichotomous c₁ c₂ with h1 | rfl | h1
    · exact h1
    · exact absurd h (r₂.prefers_irrefl c₁)
    · exact absurd ((hp₂ c₁ c₂ h).trans (hp₁ c₂ c₁ h1)) (lt_irrefl _)

/-- The ranking area `rankingArea f r` is the intersection of `dominanceZone f c₁ c₂` over
`r.prefers c₁ c₂`. -/
theorem rankingArea_eq_biInter {E : Type*} [SeminormedAddCommGroup E] {C : Type*}
    (f : C → E) (r : StrictRanking C) :
    rankingArea f r = ⋂ (c₁ : C) (c₂ : C) (_ : r.prefers c₁ c₂), dominanceZone f c₁ c₂ := by
  ext p; simp only [mem_rankingArea_iff, Set.mem_iInter, mem_dominanceZone_iff, norm_sub_rev]

/-- A candidate placement `f : C → E` represents a profile `R` if every `r ∈ R` has nonempty
ranking area. -/
def IsCandidateRep (E : Type*) [SeminormedAddCommGroup E] {C : Type*}
    (R : Finset (StrictRanking C)) (f : C → E) : Prop :=
  ∀ r ∈ R, (rankingArea f r).Nonempty

/-- A profile `R` is Euclidean in `E` if it admits a Euclidean representation in `E`. -/
def IsEuclideanProfile (E : Type*) [SeminormedAddCommGroup E] {C : Type*}
    (R : Finset (StrictRanking C)) : Prop :=
  ∃ (fV : R → E) (fC : C → E), IsVoterEuclideanRep E (fun r : R ↦ r.1) fV fC

/-- A voter-indexed profile `P` is Euclidean in `E` iff some candidate placement makes every
voter's ranking area nonempty. -/
theorem isVoterEuclidean_iff_exists_rankingArea_nonempty
    (E : Type*) [SeminormedAddCommGroup E] {V C : Type*} (P : V → StrictRanking C) :
    IsVoterEuclidean E P ↔ ∃ f : C → E, ∀ v : V, (rankingArea f (P v)).Nonempty :=
  ⟨fun ⟨fV, fC, h⟩ ↦ ⟨fC, fun v ↦ ⟨fV v, fun c₁ c₂ hc ↦ h v c₁ c₂ hc⟩⟩,
    fun ⟨fC, hf⟩ ↦ ⟨fun v ↦ (hf v).choose, fC, fun v c₁ c₂ hc ↦ (hf v).choose_spec c₁ c₂ hc⟩⟩

/-- A profile `R` is Euclidean in `E` iff there exists a candidate placement satisfying
`IsCandidateRep E R f`. -/
theorem isEuclideanProfile_iff_exists_isCandidateRep
    (E : Type*) [SeminormedAddCommGroup E] {C : Type*} (R : Finset (StrictRanking C)) :
    IsEuclideanProfile E R ↔ ∃ f : C → E, IsCandidateRep E R f := by
  change IsVoterEuclidean E (fun r : R ↦ r.1) ↔ _
  rw [isVoterEuclidean_iff_exists_rankingArea_nonempty]; simp only [IsCandidateRep, Subtype.forall]

/-- Equivalence between Euclidean representability of `P` and any deduplicated finset `R` having
the same set of rankings. -/
theorem isVoterEuclidean_iff_isEuclideanProfile_of_mem_iff
    {E : Type*} [SeminormedAddCommGroup E] {V C : Type*}
    (P : V → StrictRanking C) (R : Finset (StrictRanking C))
    (hR : ∀ r : StrictRanking C, r ∈ R ↔ ∃ v : V, P v = r) :
    IsVoterEuclidean E P ↔ IsEuclideanProfile E R := by
  rw [isVoterEuclidean_iff_exists_rankingArea_nonempty,
    isEuclideanProfile_iff_exists_isCandidateRep]
  refine ⟨fun ⟨f, hf⟩ ↦ ⟨f, fun r hr ↦ ?_⟩,
    fun ⟨f, hf⟩ ↦ ⟨f, fun v ↦ hf (P v) ((hR (P v)).mpr ⟨v, rfl⟩)⟩⟩
  obtain ⟨v, rfl⟩ := (hR r).mp hr; exact hf v

/-- Deduplication equivalence: `P` on a finite voter set `V` is Euclidean in `E` iff its
deduplicated image profile is Euclidean in `E`. -/
theorem isVoterEuclidean_iff_isEuclideanProfile_image
    {E : Type*} [SeminormedAddCommGroup E] {V C : Type*} [Fintype V]
    (P : V → StrictRanking C) :
    IsVoterEuclidean E P ↔
      IsEuclideanProfile (C := C) E (by classical exact Finset.univ.image P) := by
  classical
  refine isVoterEuclidean_iff_isEuclideanProfile_of_mem_iff P _ fun r ↦ ?_
  simp only [Finset.mem_image, Finset.mem_univ, true_and]

/-- Subprofiles of Euclidean profiles are Euclidean. -/
theorem IsEuclideanProfile.mono {E : Type*} [SeminormedAddCommGroup E] {C : Type*}
    {R₁ R₂ : Finset (StrictRanking C)} (hsub : R₁ ⊆ R₂) (h : IsEuclideanProfile E R₂) :
    IsEuclideanProfile E R₁ := by
  rw [isEuclideanProfile_iff_exists_isCandidateRep] at h ⊢
  obtain ⟨f, hf⟩ := h; exact ⟨f, fun r hr ↦ hf r (hsub hr)⟩

/-- Euclidean representability is preserved under mapping candidate labels along `e : C₁ ≃ C₂`. -/
theorem IsEuclideanProfile.congr {E : Type*} [SeminormedAddCommGroup E] {C₁ C₂ : Type*}
    {R : Finset (StrictRanking C₁)} (h : IsEuclideanProfile E R) (e : C₁ ≃ C₂) :
    IsEuclideanProfile E (R.map (StrictRanking.congr e).toEmbedding) := by
  rw [isEuclideanProfile_iff_exists_isCandidateRep] at h ⊢
  obtain ⟨f, hf⟩ := h; refine ⟨f ∘ e.symm, fun r' hr' ↦ ?_⟩
  rcases Finset.mem_map.mp hr' with ⟨r, hr, rfl⟩; obtain ⟨p, hp⟩ := hf r hr
  exact ⟨p, fun d₁ d₂ hd ↦ hp (e.symm d₁) (e.symm d₂)
    ((StrictRanking.congr_prefers_iff e r d₁ d₂).mp hd)⟩

/-- Profile isomorphism preserves Euclidean representability. -/
theorem AreIsomorphicProfiles.isEuclideanProfile_iff
    {E : Type*} [SeminormedAddCommGroup E] {C₁ C₂ : Type*}
    {R₁ : Finset (StrictRanking C₁)} {R₂ : Finset (StrictRanking C₂)}
    (hiso : AreIsomorphicProfiles R₁ R₂) :
    IsEuclideanProfile E R₁ ↔ IsEuclideanProfile E R₂ := by
  rw [isEuclideanProfile_iff_exists_isCandidateRep, isEuclideanProfile_iff_exists_isCandidateRep]
  rcases hiso with ⟨e, he⟩; constructor
  · rintro ⟨f, hf⟩; refine ⟨f ∘ e.symm, fun r' hr' ↦ ?_⟩
    have hr1 : StrictRanking.congr e.symm r' ∈ R₁ := by
      have he' := he (StrictRanking.congr e.symm r')
      have heq : StrictRanking.congr e (StrictRanking.congr e.symm r') = r' := by
        rw [← StrictRanking.congr_symm]; exact (StrictRanking.congr e).apply_symm_apply r'
      rw [heq] at he'; exact he'.mpr hr'
    obtain ⟨p, hp⟩ := hf _ hr1
    exact ⟨p, fun d₁ d₂ hd ↦ hp (e.symm d₁) (e.symm d₂) (by simpa using hd)⟩
  · rintro ⟨f, hf⟩; refine ⟨f ∘ e, fun r hr ↦ ?_⟩
    obtain ⟨p, hp⟩ := hf _ ((he r).mp hr)
    exact ⟨p, fun c₁ c₂ hc ↦ hp (e c₁) (e c₂)
      ((StrictRanking.congr_prefers_apply e r c₁ c₂).mpr hc)⟩

/-- A profile isomorphic to a subprofile of an `E`-Euclidean profile is `E`-Euclidean. -/
theorem IsEuclideanProfile.of_isIsoToSubprofile
    {E : Type*} [SeminormedAddCommGroup E] {C₁ C₂ : Type*}
    {R₁ : Finset (StrictRanking C₁)} {R₂ : Finset (StrictRanking C₂)}
    (hsub : IsIsoToSubprofile R₁ R₂) (hR₂ : IsEuclideanProfile E R₂) :
    IsEuclideanProfile E R₁ := by
  rw [isEuclideanProfile_iff_exists_isCandidateRep] at hR₂ ⊢
  obtain ⟨f, hf⟩ := hR₂; rcases hsub with ⟨e, he⟩; refine ⟨f ∘ e, fun r hr ↦ ?_⟩
  obtain ⟨p, hp⟩ := hf _ (he r hr)
  exact ⟨p, fun c₁ c₂ hc ↦ hp (e c₁) (e c₂)
    ((StrictRanking.congr_prefers_apply e r c₁ c₂).mpr hc)⟩

/-! ### Convexity under $\ell_2$ and Equidistant Spheres -/

private lemma l2Space_norm_sq_diff {d : ℕ} (a b p : L2Space d) :
    ‖a - p‖ ^ 2 - ‖b - p‖ ^ 2 =
      (‖a‖ ^ 2 - ‖b‖ ^ 2) - ∑ i : Fin d, 2 * (a i - b i) * p i := by
  rw [norm_sq_sub_l2Space, norm_sq_sub_l2Space, norm_sq_l2Space, norm_sq_l2Space,
    ← Finset.sum_sub_distrib]
  calc ∑ x : Fin d, ((a x - p x) ^ 2 - (b x - p x) ^ 2)
      = ∑ x : Fin d, ((a x ^ 2 - b x ^ 2) - 2 * (a x - b x) * p x) :=
        Finset.sum_congr rfl fun x _ ↦ by ring
    _ = (∑ x : Fin d, a x ^ 2 - ∑ x : Fin d, b x ^ 2) -
          ∑ x : Fin d, 2 * (a x - b x) * p x := by
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]

/-- Affine linearity of squared $\ell_2$ distance differences along `s + t = 1` combinations. -/
theorem norm_sq_sub_l2Space_convex_comb {d : ℕ} (a b x y : L2Space d) (s t : ℝ)
    (hst : s + t = 1) :
    ‖a - (s • x + t • y)‖ ^ 2 - ‖b - (s • x + t • y)‖ ^ 2 =
      s * (‖a - x‖ ^ 2 - ‖b - x‖ ^ 2) + t * (‖a - y‖ ^ 2 - ‖b - y‖ ^ 2) := by
  rw [l2Space_norm_sq_diff, l2Space_norm_sq_diff, l2Space_norm_sq_diff]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hc : ‖a‖ ^ 2 - ‖b‖ ^ 2 = s * (‖a‖ ^ 2 - ‖b‖ ^ 2) + t * (‖a‖ ^ 2 - ‖b‖ ^ 2) := by
    calc ‖a‖ ^ 2 - ‖b‖ ^ 2 = (s + t) * (‖a‖ ^ 2 - ‖b‖ ^ 2) := by rw [hst, one_mul]
    _ = _ := by ring
  have hs : ∑ i : Fin d, 2 * (a i - b i) * (s * x i + t * y i) =
      s * ∑ i : Fin d, 2 * (a i - b i) * x i + t * ∑ i : Fin d, 2 * (a i - b i) * y i := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  linarith

/-- Under the $\ell_2$ norm, every dominance zone `dominanceZone f c₁ c₂` is convex. -/
theorem convex_dominanceZone_l2 {d : ℕ} {C : Type*} (f : C → L2Space d) (c₁ c₂ : C) :
    Convex ℝ (dominanceZone f c₁ c₂) := by
  intro x hx y hy s t hs ht hst; rw [mem_dominanceZone_iff] at hx hy ⊢
  have hx2 : ‖f c₁ - x‖ ^ 2 - ‖f c₂ - x‖ ^ 2 < 0 :=
    sub_neg.mpr ((sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hx)
  have hy2 : ‖f c₁ - y‖ ^ 2 - ‖f c₂ - y‖ ^ 2 < 0 :=
    sub_neg.mpr ((sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hy)
  have hcomb : ‖f c₁ - (s • x + t • y)‖ ^ 2 - ‖f c₂ - (s • x + t • y)‖ ^ 2 < 0 := by
    rw [norm_sq_sub_l2Space_convex_comb _ _ _ _ _ _ hst]
    rcases eq_or_lt_of_le hs with rfl | hs_pos
    · have ht1 : t = 1 := by linarith
      subst ht1; linarith
    · exact add_lt_of_lt_of_nonpos (mul_neg_of_pos_of_neg hs_pos hx2)
        (mul_nonpos_of_nonneg_of_nonpos ht hy2.le)
  exact (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (sub_neg.mp hcomb)

/-- Under the $\ell_2$ norm, every ranking area `rankingArea f r` is convex. -/
theorem convex_rankingArea_l2 {d : ℕ} {C : Type*} (f : C → L2Space d) (r : StrictRanking C) :
    Convex ℝ (rankingArea f r) := by
  rw [rankingArea_eq_biInter]
  exact convex_iInter fun c₁ ↦ convex_iInter fun c₂ ↦
    convex_iInter fun _ ↦ convex_dominanceZone_l2 f c₁ c₂

/-- The norm sphere `{ q : E | ‖p - q‖ = δ }` of radius `δ` centered at `p`. -/
def normSphere {E : Type*} [SeminormedAddCommGroup E] (p : E) (δ : ℝ) : Set E :=
  { q : E | ‖p - q‖ = δ }

@[simp] theorem mem_normSphere_iff {E : Type*} [SeminormedAddCommGroup E] (p q : E) (δ : ℝ) :
    q ∈ normSphere p δ ↔ ‖p - q‖ = δ := Iff.rfl

/-- Equidistant bisector characterization via equal-radius norm spheres. -/
theorem bisector_eq_biUnion_normSphere {E : Type*} [SeminormedAddCommGroup E] (p₁ p₂ : E) :
    bisector p₁ p₂ = ⋃ δ ≥ (0 : ℝ), (normSphere p₁ δ ∩ normSphere p₂ δ) := by
  ext q; simp only [mem_bisector_iff, Set.mem_iUnion, Set.mem_inter_iff, mem_normSphere_iff]
  exact ⟨fun h ↦ ⟨‖p₁ - q‖, norm_nonneg _, rfl, h.symm⟩, fun ⟨_, _, h1, h2⟩ ↦ h1.trans h2.symm⟩

/-- Boundary hypersurface characterization via equal-radius norm spheres. -/
theorem boundaryHypersurface_eq_biUnion_normSphere {E : Type*} [SeminormedAddCommGroup E]
    {C : Type*} (f : C → E) (c₁ c₂ : C) :
    boundaryHypersurface f c₁ c₂ =
      ⋃ δ ≥ (0 : ℝ), (normSphere (f c₁) δ ∩ normSphere (f c₂) δ) :=
  bisector_eq_biUnion_normSphere (f c₁) (f c₂)

/-! ### Planar $\ell_1$ Coordinate Differences and Hypersurface Types -/

/-- Horizontal coordinate distance `Δx = |p 0 - q 0|` between two points in `PlaneL1`. -/
def deltaX (p q : PlaneL1) : ℝ := |p 0 - q 0|

/-- Vertical coordinate distance `Δy = |p 1 - q 1|` between two points in `PlaneL1`. -/
def deltaY (p q : PlaneL1) : ℝ := |p 1 - q 1|

@[simp] theorem deltaX_apply (p q : PlaneL1) : deltaX p q = |p 0 - q 0| := rfl
@[simp] theorem deltaY_apply (p q : PlaneL1) : deltaY p q = |p 1 - q 1| := rfl

/-- Symmetry of `deltaX`. -/
theorem deltaX_comm (p q : PlaneL1) : deltaX p q = deltaX q p := abs_sub_comm _ _

/-- Symmetry of `deltaY`. -/
theorem deltaY_comm (p q : PlaneL1) : deltaY p q = deltaY q p := abs_sub_comm _ _

/-- Two points in `PlaneL1` form a Type 1 pair when `0 < Δx`, `0 < Δy`, and `Δx ≠ Δy`. -/
def IsType1Pair (p q : PlaneL1) : Prop :=
  0 < deltaX p q ∧ 0 < deltaY p q ∧ deltaX p q ≠ deltaY p q

@[simp] theorem isType1Pair_iff (p q : PlaneL1) :
    IsType1Pair p q ↔ 0 < |p 0 - q 0| ∧ 0 < |p 1 - q 1| ∧ |p 0 - q 0| ≠ |p 1 - q 1| := Iff.rfl

/-- Symmetry of `IsType1Pair`. -/
theorem IsType1Pair.symm {p q : PlaneL1} (h : IsType1Pair p q) : IsType1Pair q p := by
  rcases h with ⟨hx, hy, hne⟩
  exact ⟨deltaX_comm p q ▸ hx, deltaY_comm p q ▸ hy, fun heq ↦ hne (by
    rw [deltaX_comm, deltaY_comm]; exact heq)⟩

/-- A candidate embedding `f : C → PlaneL1` is a Type 1 representation of `R` if it represents
`R` and every pair of distinct candidates forms a Type 1 pair. -/
def IsType1Rep {C : Type*} (R : Finset (StrictRanking C)) (f : C → PlaneL1) : Prop :=
  IsCandidateRep PlaneL1 R f ∧ ∀ ⦃c₁ c₂ : C⦄, c₁ ≠ c₂ → IsType1Pair (f c₁) (f c₂)

/-- Two points in `PlaneL1` form a Type 2 pair when `0 < Δx` and `Δx = Δy`. -/
def IsType2Pair (p q : PlaneL1) : Prop :=
  0 < deltaX p q ∧ deltaX p q = deltaY p q

@[simp] theorem isType2Pair_iff (p q : PlaneL1) :
    IsType2Pair p q ↔ 0 < |p 0 - q 0| ∧ |p 0 - q 0| = |p 1 - q 1| := Iff.rfl

/-- Two distinct points in `PlaneL1` form a Type 3 pair when `Δx = 0` or `Δy = 0`. -/
def IsType3Pair (p q : PlaneL1) : Prop :=
  p ≠ q ∧ (deltaX p q = 0 ∨ deltaY p q = 0)

@[simp] theorem isType3Pair_iff (p q : PlaneL1) :
    IsType3Pair p q ↔ p ≠ q ∧ (|p 0 - q 0| = 0 ∨ |p 1 - q 1| = 0) := Iff.rfl

/-- Two points in `PlaneL1` have a vertical $\ell_1$-hypersurface when `Δy < Δx`. -/
def IsVerticalPair (p q : PlaneL1) : Prop :=
  deltaY p q < deltaX p q

/-- Two points in `PlaneL1` have a horizontal $\ell_1$-hypersurface when `Δx < Δy`. -/
def IsHorizontalPair (p q : PlaneL1) : Prop :=
  deltaX p q < deltaY p q

@[simp] theorem isVerticalPair_iff (p q : PlaneL1) :
    IsVerticalPair p q ↔ |p 1 - q 1| < |p 0 - q 0| := Iff.rfl

@[simp] theorem isHorizontalPair_iff (p q : PlaneL1) :
    IsHorizontalPair p q ↔ |p 0 - q 0| < |p 1 - q 1| := Iff.rfl

/-- Symmetry of `IsVerticalPair`. -/
theorem IsVerticalPair.symm {p q : PlaneL1} (h : IsVerticalPair p q) : IsVerticalPair q p := by
  rwa [isVerticalPair_iff, abs_sub_comm (q 1), abs_sub_comm (q 0)]

/-- Symmetry of `IsHorizontalPair`. -/
theorem IsHorizontalPair.symm {p q : PlaneL1} (h : IsHorizontalPair p q) :
    IsHorizontalPair q p := by
  rwa [isHorizontalPair_iff, abs_sub_comm (q 0), abs_sub_comm (q 1)]

/-- Type $H^-$ (horizontal minus): `0 < Δx < Δy` with `(p 0 - q 0) * (p 1 - q 1) > 0`. -/
def IsTypeHMinus (p q : PlaneL1) : Prop :=
  0 < deltaX p q ∧ deltaX p q < deltaY p q ∧ 0 < (p 0 - q 0) * (p 1 - q 1)

/-- Type $V^-$ (vertical minus): `0 < Δy < Δx` with `(p 0 - q 0) * (p 1 - q 1) > 0`. -/
def IsTypeVMinus (p q : PlaneL1) : Prop :=
  0 < deltaY p q ∧ deltaY p q < deltaX p q ∧ 0 < (p 0 - q 0) * (p 1 - q 1)

/-- Type $H^+$ (horizontal plus): `0 < Δx < Δy` with `(p 0 - q 0) * (p 1 - q 1) < 0`. -/
def IsTypeHPlus (p q : PlaneL1) : Prop :=
  0 < deltaX p q ∧ deltaX p q < deltaY p q ∧ (p 0 - q 0) * (p 1 - q 1) < 0

/-- Type $V^+$ (vertical plus): `0 < Δy < Δx` with `(p 0 - q 0) * (p 1 - q 1) < 0`. -/
def IsTypeVPlus (p q : PlaneL1) : Prop :=
  0 < deltaY p q ∧ deltaY p q < deltaX p q ∧ (p 0 - q 0) * (p 1 - q 1) < 0

end Papers.arxiv_2202_03185
