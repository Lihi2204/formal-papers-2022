module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gergely Kiss, Dávid Matolcsi, Máté
   Matolcsi, Gábor Somlai, "Tiling and weak tiling in $(\mathbb{Z}_p)^d$", arXiv:2212.05513,
   https://arxiv.org/abs/2212.05513. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.WeakTiling.Basic

/-!
# Section 1: Weak Tiling, Weak Pd-Tiling, Spectral Sets, and Fuglede Groups

Formalization of Section 1 (`\section{Introduction}`, lines 132–240) of Kiss–Matolcsi–Matolcsi–
Somlai, *Tiling and weak tiling in $(\mathbb{Z}_p)^d$* (`arXiv:2212.05513`), built on
`PaperLib.Analysis.Fourier.WeakTiling.Basic`.

## Main declarations

* `Papers.arxiv_2212_05513.IsWeakTilingOf`, `Papers.arxiv_2212_05513.IsWeakTileOf`: weak
  tiling of a subset $E \subseteq G$ by $A \subseteq G$ via a nonnegative real weight
  $1_A * h = 1_E$.
* `Papers.arxiv_2212_05513.isWeakTilingOf_compl_of_isWeakPdTiling`,
  `Papers.arxiv_2212_05513.isWeakTileOf_compl_of_isWeakPdTile`: any weak pd-tiling of $G$ by
  $A$ yields a weak tiling of $G \setminus A$ via $h - \delta_0$.
* `Papers.arxiv_2212_05513.const_div_card_realConv_eq`,
  `Papers.arxiv_2212_05513.const_div_card_realDft`,
  `Papers.arxiv_2212_05513.card_div_card_realConv_eq`,
  `Papers.arxiv_2212_05513.card_div_card_realDft`,
  `Papers.arxiv_2212_05513.realConv_card_div_card_ne_one_of_nontrivial`: role of the
  normalization $h(0) = 1$ via constant weights $1/|A|$ versus the paper's stated formula
  $|G|/|A|$.
* `Papers.arxiv_2212_05513.isWeakTilingOf_support_sub_inter_support_of_apply_zero`,
  `Papers.arxiv_2212_05513.isWeakPdTiling_apply_eq_zero_of_mem_sub`,
  `Papers.arxiv_2212_05513.isWeakPdTiling_apply_sub_eq_zero`,
  `Papers.arxiv_2212_05513.isWeakPdTiling_sub_subset_support_iff_card_eq_one`,
  `Papers.arxiv_2212_05513.support_realConv_indicator_neg`,
  `Papers.arxiv_2212_05513.support_autocorr_indicator`: support separation
  $(A - A) \cap \mathrm{supp}(h) = \{0\}$ and autocorrelation support
  $\mathrm{supp}(1_A * 1_{-A}) = A - A$.
* `Papers.arxiv_2212_05513.isCharSpectrum_iff_basis`,
  `Papers.arxiv_2212_05513.isSpectral_univ`,
  `Papers.arxiv_2212_05513.isWeakPdTile_of_isSpectral_of_nonempty`,
  `Papers.arxiv_2212_05513.isSpectral_empty`,
  `Papers.arxiv_2212_05513.not_isWeakPdTile_empty`,
  `Papers.arxiv_2212_05513.exists_isSpectral_not_isWeakPdTile`,
  `Papers.arxiv_2212_05513.exists_isSpectral_not_isWeakPdTile_zmodTwo`: $L^2(A)$ orthogonal
  character basis equivalence, repaired spectral-to-weak-pd-tile lemma, and empty-set
  counterexamples.
* `Papers.arxiv_2212_05513.IsSpectralToTileGroup`,
  `Papers.arxiv_2212_05513.IsTileToSpectralGroup`,
  `Papers.arxiv_2212_05513.IsFugledeGroup`,
  `Papers.arxiv_2212_05513.isFugledeGroup_iff_and`,
  `Papers.arxiv_2212_05513.isSpectralToTileGroup_of_isPdFlat`,
  `Papers.arxiv_2212_05513.isSpectralToTileGroup_zmodTwo`,
  `Papers.arxiv_2212_05513.isSpectralToTileGroup_zmodThree`,
  `Papers.arxiv_2212_05513.isFugledeGroup_zmodTwo`,
  `Papers.arxiv_2212_05513.isFugledeGroup_zmodThree`: Fuglede conjecture predicates, pd-flatness
  bridge, and concrete group witnesses.

## Source correspondence (`main.tex`, `arXiv:2212.05513`)

Section 1 (`\section{Introduction}`, lines 132–240):

* Lines 148–162 (Fourier transform, convolution, `IsSpectral`, `IsAddTiling`, `IsAddTile`):
  provided by `PaperLib.Analysis.Fourier.WeakTiling.Basic` together with
  `Papers.arxiv_2212_05513.isCharSpectrum_iff_basis` and
  `Papers.arxiv_2212_05513.isSpectral_univ`.
* Lines 174, 178–179, 183: `Papers.arxiv_2212_05513.IsWeakTilingOf`,
  `Papers.arxiv_2212_05513.IsWeakTileOf`,
  `Papers.arxiv_2212_05513.isWeakTilingOf_compl_of_isWeakPdTiling`,
  `Papers.arxiv_2212_05513.const_div_card_realConv_eq`,
  `Papers.arxiv_2212_05513.const_div_card_realDft`.
* Lines 187–193:
  `Papers.arxiv_2212_05513.isWeakTilingOf_support_sub_inter_support_of_apply_zero`,
  `Papers.arxiv_2212_05513.isWeakPdTiling_apply_eq_zero_of_mem_sub`,
  `Papers.arxiv_2212_05513.isWeakPdTiling_apply_sub_eq_zero`,
  `Papers.arxiv_2212_05513.support_autocorr_indicator`.
* Lines 200–206: already provided by `Finset.IsAddTiling.isWeakPdTiling` and
  `Finset.IsAddTile.isWeakPdTile` in `PaperLib.Analysis.Fourier.WeakTiling.Basic`.
* Lines 216–222:
  `Papers.arxiv_2212_05513.isWeakPdTile_of_isSpectral_of_nonempty`,
  `Papers.arxiv_2212_05513.isWeakTileOf_compl_of_isSpectral`,
  `Papers.arxiv_2212_05513.isSpectral_empty`,
  `Papers.arxiv_2212_05513.not_isWeakPdTile_empty`.
* Lines 136, 166, 226–231:
  `Papers.arxiv_2212_05513.IsSpectralToTileGroup`,
  `Papers.arxiv_2212_05513.IsTileToSpectralGroup`,
  `Papers.arxiv_2212_05513.IsFugledeGroup`,
  `Papers.arxiv_2212_05513.isSpectralToTileGroup_of_isPdFlat`.

## Formalization Notes

* **Line 183 (`h = |G|/|A|` remark, statement discrepancy)**: Section 1 remarks that without
  $h(0) = 1$, the constant function $h = |G|/|A|$ would provide a weak pd-tiling for any set
  $A \subset G$. Under the paper's convolution convention
  $(1_A * h)(x) = \sum_{a \in A} h(x - a)$, a constant function $h \equiv |G|/|A|$ yields
  $1_A * h \equiv |G|$ (rather than $1_G$ whenever $|G| > 1$, see
  `Papers.arxiv_2212_05513.realConv_card_div_card_ne_one_of_nontrivial`), and
  $A = \emptyset$ gives a zero denominator. The constant weight satisfying $1_A * h = 1_G$ and
  $\widehat{h} \ge 0$ for nonempty $A$ is $h \equiv 1/|A|$
  (`Papers.arxiv_2212_05513.const_div_card_realConv_eq`,
  `Papers.arxiv_2212_05513.const_div_card_realDft`), which fails $h(0) = 1$ precisely when
  $|A| > 1$.
* **Lines 216–222 (, statement discrepancy)**: Lemma
  states without a nonemptiness assumption that every spectral set $A \subset G$ weakly pd-tiles
  $G$. For $A = \emptyset$, the space $L^2(\emptyset)$ is zero-dimensional with empty orthogonal
  character basis (`Papers.arxiv_2212_05513.isSpectral_empty`), whereas no weak pd-tiling by
  $\emptyset$ can exist (`Papers.arxiv_2212_05513.not_isWeakPdTile_empty`,
  `Papers.arxiv_2212_05513.exists_isSpectral_not_isWeakPdTile`). Adding `A.Nonempty` repairs
  the statement (`Papers.arxiv_2212_05513.isWeakPdTile_of_isSpectral_of_nonempty`).
-/

public section

namespace Papers.arxiv_2212_05513

open scoped BigOperators Pointwise

/-! ### Weak Tiling of a Subset and Complement Weak Tiling -/

section WeakTilingOf

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- A finite subset $A \subseteq G$ *weakly tiles* a finite subset $E \subseteq G$ with weight
$h \colon G \to \mathbb{R}$ (`IsWeakTilingOf A E h`) if $h \ge 0$ everywhere and
$1_A * h = 1_E$. -/
def IsWeakTilingOf (A E : Finset G) (h : G → ℝ) : Prop :=
  (∀ x, 0 ≤ h x) ∧
    AddChar.realConv (Set.indicator (A : Set G) 1) h = Set.indicator (E : Set G) 1

theorem isWeakTilingOf_def (A E : Finset G) (h : G → ℝ) :
    IsWeakTilingOf A E h =
      ((∀ x, 0 ≤ h x) ∧
        AddChar.realConv (Set.indicator (A : Set G) 1) h = Set.indicator (E : Set G) 1) := by
  rfl

@[simp, grind =] theorem isWeakTilingOf_iff (A E : Finset G) (h : G → ℝ) :
    IsWeakTilingOf A E h ↔
      (∀ x, 0 ≤ h x) ∧
        AddChar.realConv (Set.indicator (A : Set G) 1) h = Set.indicator (E : Set G) 1 := by
  rfl

/-- A finite subset $A \subseteq G$ *weakly tiles* $E \subseteq G$ (`IsWeakTileOf A E`) if
there exists a nonnegative weight $h \colon G \to \mathbb{R}$ with $1_A * h = 1_E$. -/
def IsWeakTileOf (A E : Finset G) : Prop := ∃ h : G → ℝ, IsWeakTilingOf A E h

theorem isWeakTileOf_def (A E : Finset G) :
    IsWeakTileOf A E = ∃ h : G → ℝ, IsWeakTilingOf A E h := by rfl

@[simp, grind =] theorem isWeakTileOf_iff (A E : Finset G) :
    IsWeakTileOf A E ↔ ∃ h : G → ℝ, IsWeakTilingOf A E h := by rfl

/-- Nonnegativity of a weak tiling weight. -/
theorem isWeakTilingOf_nonneg {A E : Finset G} {h : G → ℝ} (hAE : IsWeakTilingOf A E h)
    (x : G) : 0 ≤ h x := hAE.1 x

/-- Convolution identity $1_A * h = 1_E$ for a weak tiling. -/
theorem isWeakTilingOf_realConv_eq {A E : Finset G} {h : G → ℝ} (hAE : IsWeakTilingOf A E h) :
    AddChar.realConv (Set.indicator (A : Set G) 1) h = Set.indicator (E : Set G) 1 := hAE.2

/-- If $A$ weakly tiles a nonempty subset $E$, then $A$ is nonempty. -/
theorem isWeakTilingOf_nonempty_of_nonempty {A E : Finset G} {h : G → ℝ}
    (hAE : IsWeakTilingOf A E h) (hE : E.Nonempty) : A.Nonempty := by
  by_contra hne
  rw [Finset.not_nonempty_iff_eq_empty] at hne
  subst hne
  obtain ⟨e, he⟩ := hE
  have he_eq := congrFun (isWeakTilingOf_realConv_eq hAE) e
  rw [AddChar.realConv_indicator_left, Finset.sum_empty,
    Set.indicator_of_mem (Finset.mem_coe.mpr he), Pi.one_apply] at he_eq
  exact zero_ne_one he_eq

/-- If $E$ is nonempty, the empty set cannot weakly tile $E$. -/
theorem not_isWeakTileOf_empty_of_nonempty {E : Finset G} (hE : E.Nonempty) :
    ¬ IsWeakTileOf (∅ : Finset G) E :=
  fun ⟨_, h⟩ ↦ (isWeakTilingOf_nonempty_of_nonempty h hE).ne_empty rfl

/-- Mass identity $|A| \sum_{x \in G} h(x) = |E|$ for a weak tiling $1_A * h = 1_E$. -/
theorem isWeakTilingOf_card_mul_sum_eq_card {A E : Finset G} {h : G → ℝ}
    (hAE : IsWeakTilingOf A E h) : (A.card : ℝ) * ∑ x : G, h x = (E.card : ℝ) := by
  classical
  have hsum := congrArg (fun f ↦ ∑ x : G, f x) (isWeakTilingOf_realConv_eq hAE)
  rw [AddChar.sum_realConv] at hsum
  have sum_ind (S : Finset G) :
      ∑ x : G, Set.indicator (S : Set G) (1 : G → ℝ) x = (S.card : ℝ) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S), Finset.filter_mem_eq_inter,
      Finset.univ_inter]
    have h1 : ∑ s ∈ S, Set.indicator (S : Set G) (1 : G → ℝ) s = (S.card : ℝ) :=
      (Finset.sum_congr rfl fun s hs ↦ by
        rw [Set.indicator_of_mem (Finset.mem_coe.mpr hs), Pi.one_apply]).trans (by simp)
    have h2 : ∑ x ∈ Finset.univ.filter (fun y ↦ ¬ y ∈ S),
        Set.indicator (S : Set G) (1 : G → ℝ) x = 0 :=
      Finset.sum_eq_zero fun x hx ↦
        Set.indicator_of_notMem (Finset.mem_coe.not.mpr (Finset.mem_filter.mp hx).2) _
    rw [h1, h2, add_zero]
  rwa [sum_ind A, sum_ind E] at hsum

/-- Any weak tiling of `Finset.univ` with $h \ge 0$ satisfies $h(x) \le 1$ everywhere on $G$. -/
theorem isWeakTilingOf_apply_le_one_of_univ {A : Finset G} {h : G → ℝ}
    (hA : IsWeakTilingOf A Finset.univ h) (x : G) : h x ≤ 1 := by
  obtain ⟨a, ha⟩ := isWeakTilingOf_nonempty_of_nonempty hA Finset.univ_nonempty
  have hconv := congrFun (isWeakTilingOf_realConv_eq hA) (a + x)
  rw [AddChar.realConv_indicator_left,
    Set.indicator_of_mem (Finset.mem_coe.mpr (Finset.mem_univ _)), Pi.one_apply] at hconv
  have hle : h x ≤ ∑ b ∈ A, h (a + x - b) := by
    have hx_eq : h x = h (a + x - a) := by rw [add_sub_cancel_left]
    rw [hx_eq]
    exact Finset.single_le_sum (fun b _ ↦ isWeakTilingOf_nonneg hA _) ha
  linarith

/-- Any weak pd-tiling weight satisfies $h(x) \le 1$ everywhere on $G$. -/
theorem isWeakPdTiling_apply_le_one {A : Finset G} {h : G → ℝ} (hA : Finset.IsWeakPdTiling A h)
    (x : G) : h x ≤ 1 :=
  isWeakTilingOf_apply_le_one_of_univ
    ⟨hA.nonneg, by simpa [Finset.coe_univ] using hA.realConv_eq⟩ x

/-- Every weak pd-tiling of $G$ by $A$ is in particular a weak tiling of `Finset.univ`. -/
theorem isWeakTilingOf_univ_of_isWeakPdTiling {A : Finset G} {h : G → ℝ}
    (hA : Finset.IsWeakPdTiling A h) : IsWeakTilingOf A Finset.univ h :=
  ⟨hA.nonneg, by simpa [Finset.coe_univ] using hA.realConv_eq⟩

/-- Every weak pd-tile weakly tiles `Finset.univ`. -/
theorem isWeakTileOf_univ_of_isWeakPdTile {A : Finset G} (hA : Finset.IsWeakPdTile A) :
    IsWeakTileOf A Finset.univ := by
  obtain ⟨h, hh⟩ := (Finset.isWeakPdTile_iff A).mp hA
  exact ⟨h, isWeakTilingOf_univ_of_isWeakPdTiling hh⟩

/-- If $A$ weakly pd-tiles $G$ via $h$, then $A$ weakly tiles its complement $G \setminus A$ via
$h - \delta_0$. -/
theorem isWeakTilingOf_compl_of_isWeakPdTiling [DecidableEq G] {A : Finset G} {h : G → ℝ}
    (hA : Finset.IsWeakPdTiling A h) :
    IsWeakTilingOf A (Finset.univ \ A) (h - Set.indicator ({0} : Set G) 1) := by
  refine ⟨fun x ↦ ?_, ?_⟩
  · rw [Pi.sub_apply]
    by_cases hx : x = 0
    · subst hx
      rw [hA.apply_zero, Set.indicator_of_mem (Set.mem_singleton 0), Pi.one_apply, sub_self]
    · rw [Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hx), sub_zero]
      exact hA.nonneg x
  · have hdecomp : h - Set.indicator ({0} : Set G) 1 =
        h + (-1 : ℝ) • Set.indicator ({0} : Set G) 1 := by
      ext y; simp [sub_eq_add_neg]
    rw [hdecomp, AddChar.realConv_add_right, AddChar.realConv_smul_right, hA.realConv_eq,
      AddChar.realConv_delta_right]
    ext x
    simp only [Pi.add_apply, Pi.one_apply, Pi.smul_apply, smul_eq_mul, neg_mul, one_mul]
    by_cases hx : x ∈ A
    · have h1 : x ∈ (A : Set G) := hx
      have h2 : x ∉ ((Finset.univ \ A : Finset G) : Set G) := by simp [hx]
      rw [Set.indicator_of_mem h1, Set.indicator_of_notMem h2, Pi.one_apply, add_neg_cancel]
    · have h1 : x ∉ (A : Set G) := hx
      have h2 : x ∈ ((Finset.univ \ A : Finset G) : Set G) := by simp [hx]
      rw [Set.indicator_of_notMem h1, Set.indicator_of_mem h2, Pi.one_apply, neg_zero, add_zero]

/-- If $A$ is a weak pd-tile, then $A$ weakly tiles its complement $G \setminus A$. -/
theorem isWeakTileOf_compl_of_isWeakPdTile [DecidableEq G] {A : Finset G}
    (hA : Finset.IsWeakPdTile A) : IsWeakTileOf A (Finset.univ \ A) := by
  obtain ⟨_, hh⟩ := (Finset.isWeakPdTile_iff A).mp hA
  exact ⟨_, isWeakTilingOf_compl_of_isWeakPdTiling hh⟩

/-- Every nonempty spectral subset $A \subseteq G$ weakly tiles its complement $G \setminus A$. -/
theorem isWeakTileOf_compl_of_isSpectral [DecidableEq G] {A : Finset G}
    (hspec : Finset.IsSpectral A) (hA : A.Nonempty) : IsWeakTileOf A (Finset.univ \ A) :=
  isWeakTileOf_compl_of_isWeakPdTile (hspec.isWeakPdTile hA)

end WeakTilingOf

/-! ### Necessity of $h(0) = 1$ and the Constant-Weight Remark -/

section ConstantWeight

section CardOnly

variable {G : Type*}

/-- Whenever $|A| > 1$, the constant weight $x \mapsto 1/|A|$ fails the normalization
$h(0) = 1$. -/
private lemma const_div_card_apply_zero_ne_one {A : Finset G} (hA : 1 < A.card) :
    (1 : ℝ) / (A.card : ℝ) ≠ 1 := by
  have hgt : (1 : ℝ) < (A.card : ℝ) := by exact_mod_cast hA
  exact ne_of_lt ((div_lt_one (by linarith)).mpr hgt)

/-- For a nonempty proper subset $A \subsetneq G$, $(|G|/|A|) \neq 1$. -/
private lemma card_div_card_apply_zero_ne_one [Fintype G] {A : Finset G} (hA : A.Nonempty)
    (hne : A ≠ Finset.univ) : (Fintype.card G : ℝ) / (A.card : ℝ) ≠ 1 := by
  have hlt : A.card < Fintype.card G :=
    Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hne)
  have hlt_real : (A.card : ℝ) < (Fintype.card G : ℝ) := by exact_mod_cast hlt
  have hpos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  exact ne_of_gt ((one_lt_div hpos).mpr hlt_real)

end CardOnly

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- For every nonempty subset $A \subseteq G$, the constant weight $h(x) = 1/|A|$ satisfies
$1_A * h = 1_G$. -/
theorem const_div_card_realConv_eq {A : Finset G} (hA : A.Nonempty) :
    AddChar.realConv (Set.indicator (A : Set G) 1) (fun _ ↦ (1 : ℝ) / (A.card : ℝ)) = 1 := by
  ext x
  rw [AddChar.realConv_indicator_left, Finset.sum_const, nsmul_eq_mul,
    mul_one_div_cancel (Nat.cast_ne_zero.mpr hA.card_ne_zero), Pi.one_apply]

/-- Discrete Fourier transform of the constant weight $x \mapsto 1/|A|$ for $A \subseteq G$. -/
theorem const_div_card_realDft (A : Finset G) (γ : AddChar G ℂ) :
    AddChar.realDft (fun _ : G ↦ (1 : ℝ) / (A.card : ℝ)) γ =
      if γ = 0 then (((Fintype.card G : ℝ) / (A.card : ℝ) : ℝ) : ℂ) else 0 := by
  classical
  have hsmul : (fun _ : G ↦ (1 : ℝ) / (A.card : ℝ)) =
      ((1 : ℝ) / (A.card : ℝ)) • (1 : G → ℝ) := by ext _; simp
  rw [hsmul, AddChar.realDft_smul, Pi.smul_apply, smul_eq_mul, AddChar.realDft_const_one]
  split_ifs with hγ
  · rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul]
    congr 1; ring
  · rw [mul_zero]

/-- The constant weight $x \mapsto 1/|A|$ has real and nonnegative Fourier transform everywhere on
$\widehat{G}$. -/
theorem const_div_card_realDft_im_re (A : Finset G) (γ : AddChar G ℂ) :
    (AddChar.realDft (fun _ : G ↦ (1 : ℝ) / (A.card : ℝ)) γ).im = 0 ∧
      0 ≤ (AddChar.realDft (fun _ : G ↦ (1 : ℝ) / (A.card : ℝ)) γ).re := by
  classical
  rw [const_div_card_realDft A γ]
  split_ifs
  · rw [Complex.ofReal_im, Complex.ofReal_re]
    exact ⟨rfl, div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)⟩
  · exact ⟨Complex.zero_im, le_rfl⟩

/-- Every nonempty subset $A \subseteq G$ weakly tiles $G$ via the constant weight
$x \mapsto 1/|A|$. -/
theorem const_div_card_isWeakTilingOf_univ {A : Finset G} (hA : A.Nonempty) :
    IsWeakTilingOf A Finset.univ (fun _ ↦ (1 : ℝ) / (A.card : ℝ)) :=
  ⟨fun _ ↦ div_nonneg zero_le_one (Nat.cast_nonneg _),
    by simpa [Finset.coe_univ] using const_div_card_realConv_eq hA⟩

/-- Whenever $|A| > 1$, the constant weight $x \mapsto 1/|A|$ fails to be a weak pd-tiling
solely because $h(0) \neq 1$. -/
theorem const_div_card_not_isWeakPdTiling {A : Finset G} (hA : 1 < A.card) :
    ¬ Finset.IsWeakPdTiling A (fun _ ↦ (1 : ℝ) / (A.card : ℝ)) :=
  fun hh ↦ const_div_card_apply_zero_ne_one hA hh.apply_zero

/-- Convolution of $1_A$ with the paper's stated constant weight $h(x) = |G|/|A|$ evaluates to the
constant function $|G|$ rather than $1_G$. -/
theorem card_div_card_realConv_eq {A : Finset G} (hA : A.Nonempty) :
    AddChar.realConv (Set.indicator (A : Set G) 1)
        (fun _ ↦ (Fintype.card G : ℝ) / (A.card : ℝ)) =
      fun _ ↦ (Fintype.card G : ℝ) := by
  ext x
  rw [AddChar.realConv_indicator_left, Finset.sum_const, nsmul_eq_mul,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hA.card_ne_zero)]

/-- Discrete Fourier transform of the constant weight $x \mapsto |G|/|A|$. -/
theorem card_div_card_realDft (A : Finset G) (γ : AddChar G ℂ) :
    AddChar.realDft (fun _ : G ↦ (Fintype.card G : ℝ) / (A.card : ℝ)) γ =
      if γ = 0 then (((Fintype.card G : ℝ) ^ 2 / (A.card : ℝ) : ℝ) : ℂ) else 0 := by
  classical
  have hsmul : (fun _ : G ↦ (Fintype.card G : ℝ) / (A.card : ℝ)) =
      ((Fintype.card G : ℝ) / (A.card : ℝ)) • (1 : G → ℝ) := by ext _; simp
  rw [hsmul, AddChar.realDft_smul, Pi.smul_apply, smul_eq_mul, AddChar.realDft_const_one]
  split_ifs with hγ
  · rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul]
    congr 1; ring
  · rw [mul_zero]

/-- For a nonempty proper subset $A \subsetneq G$, the constant weight $x \mapsto |G|/|A|$ fails
the normalization $h(0) = 1$ and hence cannot be a weak pd-tiling. -/
theorem card_div_card_not_isWeakPdTiling {A : Finset G} (hA : A.Nonempty)
    (hne : A ≠ Finset.univ) :
    ¬ Finset.IsWeakPdTiling A (fun _ ↦ (Fintype.card G : ℝ) / (A.card : ℝ)) :=
  fun hh ↦ card_div_card_apply_zero_ne_one hA hne hh.apply_zero

/-- On any nontrivial finite abelian group $G$, the literal constant weight $h(x) = |G|/|A|$ fails
$1_A * h = 1_G$ for every nonempty $A \subseteq G$. -/
theorem realConv_card_div_card_ne_one_of_nontrivial [Nontrivial G] {A : Finset G}
    (hA : A.Nonempty) :
    AddChar.realConv (Set.indicator (A : Set G) 1)
        (fun _ ↦ (Fintype.card G : ℝ) / (A.card : ℝ)) ≠ 1 := by
  intro heq
  have h0 := congrFun heq 0
  rw [card_div_card_realConv_eq hA, Pi.one_apply] at h0
  have hgt : (1 : ℝ) < (Fintype.card G : ℝ) := by
    exact_mod_cast Fintype.one_lt_card
  linarith

/-- Concrete disproof on $\mathbb{Z}/2\mathbb{Z}$ with $A = \{0\}$: $1_{\{0\}} * (|G|/|\{0\}|) = 2
\neq 1$. -/
theorem not_realConv_card_div_card_eq_one_zmodTwo :
    AddChar.realConv (Set.indicator (({0} : Finset (ZMod 2)) : Set (ZMod 2)) 1)
        (fun _ ↦ (Fintype.card (ZMod 2) : ℝ) / (({0} : Finset (ZMod 2)).card : ℝ)) ≠ 1 :=
  realConv_card_div_card_ne_one_of_nontrivial ⟨0, Finset.mem_singleton_self 0⟩

/-- Concrete witness on $\mathbb{Z}/3\mathbb{Z}$: $\{0, 1\}$ is not a weak pd-tile, yet the
constant weight $h \equiv 1/2$ satisfies $h \ge 0$, $1_A * h = 1_G$, and $\widehat{h} \ge 0$,
failing only $h(0) = 1$. -/
theorem const_div_card_zmodThree_zeroOne :
    ¬ Finset.IsWeakPdTile ({0, 1} : Finset (ZMod 3)) ∧
      IsWeakTilingOf ({0, 1} : Finset (ZMod 3)) Finset.univ
        (fun _ ↦ (1 : ℝ) / (({0, 1} : Finset (ZMod 3)).card : ℝ)) ∧
      (∀ γ : AddChar (ZMod 3) ℂ,
        (AddChar.realDft (fun _ : ZMod 3 ↦
          (1 : ℝ) / (({0, 1} : Finset (ZMod 3)).card : ℝ)) γ).im = 0 ∧
        0 ≤ (AddChar.realDft (fun _ : ZMod 3 ↦
          (1 : ℝ) / (({0, 1} : Finset (ZMod 3)).card : ℝ)) γ).re) ∧
      (1 : ℝ) / (({0, 1} : Finset (ZMod 3)).card : ℝ) ≠ 1 := by
  have hne : ({0, 1} : Finset (ZMod 3)).Nonempty := ⟨0, by simp⟩
  have hgt : 1 < ({0, 1} : Finset (ZMod 3)).card := by decide
  exact ⟨Finset.not_isWeakPdTile_zmodThree_zeroOne,
    const_div_card_isWeakTilingOf_univ hne,
    fun γ ↦ const_div_card_realDft_im_re ({0, 1} : Finset (ZMod 3)) γ,
    const_div_card_apply_zero_ne_one hgt⟩

end ConstantWeight

/-! ### Support Separation and Autocorrelation Support -/

section SupportSeparation

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Support separation $(A - A) \cap \mathrm{supp}(h) = \{0\}$ holds for any weak tiling of
`Finset.univ` satisfying $h(0) = 1$, without requiring positive definiteness. -/
theorem isWeakTilingOf_support_sub_inter_support_of_apply_zero {A : Finset G} {h : G → ℝ}
    (hA : IsWeakTilingOf A Finset.univ h) (h0 : h 0 = 1) :
    ((A : Set G) - (A : Set G)) ∩ Function.support h = {0} := by
  classical
  ext x
  simp only [Set.mem_inter_iff, Set.mem_sub, Finset.mem_coe, Function.mem_support,
    Set.mem_singleton_iff]
  refine ⟨?_, fun hx0 ↦ ?_⟩
  · rintro ⟨⟨a, ha, a', ha', rfl⟩, hx⟩
    by_contra hne
    have hpos : 0 < h (a - a') := lt_of_le_of_ne (isWeakTilingOf_nonneg hA _) (Ne.symm hx)
    have hconv : AddChar.realConv (Set.indicator (A : Set G) 1) h a = 1 := by
      have hc := congrFun (isWeakTilingOf_realConv_eq hA) a
      rwa [Set.indicator_of_mem (Finset.mem_coe.mpr (Finset.mem_univ a)), Pi.one_apply] at hc
    rw [AddChar.realConv_indicator_left] at hconv
    have hge : h 0 + h (a - a') ≤ ∑ b ∈ A, h (a - b) := by
      rw [← Finset.add_sum_erase _ _ ha, sub_self]
      exact add_le_add_right (Finset.single_le_sum (fun b _ ↦ isWeakTilingOf_nonneg hA (a - b))
        (Finset.mem_erase.mpr ⟨fun e ↦ hne (sub_eq_zero.mpr e.symm), ha'⟩)) _
    rw [hconv, h0] at hge
    linarith
  · subst hx0
    obtain ⟨a, ha⟩ := isWeakTilingOf_nonempty_of_nonempty hA Finset.univ_nonempty
    exact ⟨⟨a, ha, a, ha, sub_self a⟩, by rw [h0]; exact one_ne_zero⟩

/-- Any weak pd-tiling weight vanishes at nonzero elements of $A - A$. -/
theorem isWeakPdTiling_apply_eq_zero_of_mem_sub {A : Finset G} {h : G → ℝ}
    (hA : Finset.IsWeakPdTiling A h) {x : G} (hx0 : x ≠ 0) (hx : x ∈ (A : Set G) - (A : Set G)) :
    h x = 0 := by
  by_contra hnz
  have hmem : x ∈ ((A : Set G) - (A : Set G)) ∩ Function.support h := ⟨hx, hnz⟩
  rw [hA.support_sub_inter_support, Set.mem_singleton_iff] at hmem
  exact hx0 hmem

/-- Any weak pd-tiling weight vanishes at differences $a - a'$ of distinct elements of $A$. -/
theorem isWeakPdTiling_apply_sub_eq_zero {A : Finset G} {h : G → ℝ}
    (hA : Finset.IsWeakPdTiling A h) {a a' : G} (ha : a ∈ A) (ha' : a' ∈ A) (hne : a ≠ a') :
    h (a - a') = 0 :=
  isWeakPdTiling_apply_eq_zero_of_mem_sub hA (sub_ne_zero.mpr hne)
    (Set.mem_sub.mpr ⟨a, Finset.mem_coe.mpr ha, a', Finset.mem_coe.mpr ha', rfl⟩)

/-- The punctured difference set $(A - A) \setminus \{0\}$ is disjoint from $\mathrm{supp}(h)$ for
any weak pd-tiling of $G$ by $A$. -/
theorem isWeakPdTiling_disjoint_sub_sdiff_support {A : Finset G} {h : G → ℝ}
    (hA : Finset.IsWeakPdTiling A h) :
    Disjoint (((A : Set G) - (A : Set G)) \ {0}) (Function.support h) := by
  rw [Set.disjoint_left]
  rintro x ⟨hx_sub, hx0⟩ hx_supp
  exact hx_supp (isWeakPdTiling_apply_eq_zero_of_mem_sub hA hx0 hx_sub)

/-- For a weak pd-tiling of $G$ by $A$, $A - A \subseteq \mathrm{supp}(h)$ holds if and only if
$|A| = 1$. -/
theorem isWeakPdTiling_sub_subset_support_iff_card_eq_one {A : Finset G} {h : G → ℝ}
    (hA : Finset.IsWeakPdTiling A h) :
    (A : Set G) - (A : Set G) ⊆ Function.support h ↔ A.card = 1 := by
  refine ⟨fun hsub ↦ ?_, fun hcard ↦ ?_⟩
  · by_contra hne
    have hgt : 1 < A.card := lt_of_le_of_ne hA.nonempty.card_pos (Ne.symm hne)
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hgt
    have hmem : a - b ∈ Function.support h :=
      hsub (Set.mem_sub.mpr ⟨a, Finset.mem_coe.mpr ha, b, Finset.mem_coe.mpr hb, rfl⟩)
    exact hmem (isWeakPdTiling_apply_sub_eq_zero hA ha hb hab)
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcard
    intro x hx
    rcases Set.mem_sub.mp hx with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
    rw [Finset.coe_singleton, Set.mem_singleton_iff] at hx₁ hx₂
    rw [hx₁, hx₂, sub_self, Function.mem_support, hA.apply_zero]
    exact one_ne_zero

/-- Concrete disproof that $A - A \subseteq \mathrm{supp}(h)$ for general weak pd-tilings: for
$A = \{0, 2\} \subseteq \mathbb{Z}/4\mathbb{Z}$, $2 \in A - A$ while $h(2) = 0$. -/
theorem not_sub_subset_support_zmodFour_pair :
    ¬ (({0, 2} : Finset (ZMod 4)) : Set (ZMod 4)) -
        (({0, 2} : Finset (ZMod 4)) : Set (ZMod 4)) ⊆
      Function.support AddChar.zmodFourDualWitness := by
  intro hsub
  have hcard : ({0, 2} : Finset (ZMod 4)).card = 1 :=
    (isWeakPdTiling_sub_subset_support_iff_card_eq_one
      Finset.isWeakPdTiling_zmodFour_pair).mp hsub
  exact absurd hcard (by decide)

/-- The support of the unnormalized autocorrelation $1_A * 1_{-A}$ equals $A - A$. -/
theorem support_realConv_indicator_neg (A : Finset G) :
    Function.support (AddChar.realConv (Set.indicator (A : Set G) 1)
      (fun x ↦ Set.indicator (A : Set G) 1 (-x))) = (A : Set G) - (A : Set G) := by
  classical
  ext x
  rw [Function.mem_support, AddChar.realConv_indicator_left]
  refine ⟨fun hne ↦ ?_, fun hx ↦ ?_⟩
  · obtain ⟨a, ha, ha_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hmem : -(x - a) ∈ (A : Set G) := by
      by_contra hnot
      exact ha_ne (Set.indicator_of_notMem hnot _)
    exact Set.mem_sub.mpr ⟨a, Finset.mem_coe.mpr ha, -(x - a), hmem, by abel⟩
  · rcases Set.mem_sub.mp hx with ⟨a, ha, b, hb, rfl⟩
    have hmem : -((a - b) - a) ∈ (A : Set G) := by simpa using hb
    have hpos : 0 < ∑ y ∈ A, Set.indicator (A : Set G) (1 : G → ℝ) (-((a - b) - y)) := by
      refine Finset.sum_pos'
        (fun y _ ↦ by
          by_cases hy : y - (a - b) ∈ (A : Set G) <;> simp [hy])
        ⟨a, Finset.mem_coe.mp ha, ?_⟩
      rw [Set.indicator_of_mem hmem, Pi.one_apply]
      exact zero_lt_one
    exact ne_of_gt hpos

/-- For every nonempty subset $A \subseteq G$, the support of the normalized autocorrelation
$f = |A|^{-1} (1_A * 1_{-A})$ equals $A - A$. -/
theorem support_autocorr_indicator {A : Finset G} (hA : A.Nonempty) :
    Function.support ((A.card : ℝ)⁻¹ • AddChar.realConv (Set.indicator (A : Set G) 1)
      (fun x ↦ Set.indicator (A : Set G) 1 (-x))) = (A : Set G) - (A : Set G) := by
  have hc : (A.card : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hA.card_ne_zero)
  rw [← support_realConv_indicator_neg A]
  ext x
  simp [Function.mem_support, hc]

end SupportSeparation

/-! ### Orthogonal Character Bases, Spectral-to-Weak-Pd-Tile Lemma, and Empty-Set Erratum -/

section SpectralAndErratum

variable {G : Type*} [AddCommGroup G]

/-- Equivalence between `Finset.IsCharSpectrum` and forming an orthogonal character basis of
$A \to \mathbb{C}$. -/
theorem isCharSpectrum_iff_basis [Finite G] (A : Finset G) (S : Finset (AddChar G ℂ)) :
    Finset.IsCharSpectrum A S ↔
      LinearIndependent ℂ (fun γ : S ↦ (fun a : A ↦ (γ : AddChar G ℂ) a)) ∧
        Submodule.span ℂ (Set.range (fun γ : S ↦ (fun a : A ↦ (γ : AddChar G ℂ) a))) = ⊤ ∧
        ∀ γ₁ ∈ S, ∀ γ₂ ∈ S, γ₁ ≠ γ₂ → ∑ a ∈ A, γ₁ a * star (γ₂ a) = 0 := by
  refine ⟨fun hS ↦ ⟨hS.linearIndependent_and_span.1, hS.linearIndependent_and_span.2,
      ((Finset.isCharSpectrum_iff A S).mp hS).2⟩,
    fun ⟨hlin, hspan, horth⟩ ↦ ?_⟩
  rw [Finset.isCharSpectrum_iff]
  refine ⟨?_, horth⟩
  let b := Module.Basis.mk hlin hspan.ge
  have hrank : Fintype.card S = Module.finrank ℂ (A → ℂ) := by
    rw [Module.finrank_eq_card_basis b]
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Fintype.card_coe] at hrank
  exact hrank

/-- Every finite additive abelian group $G$ is spectral as a subset of itself, with spectrum
$\widehat{G}$. -/
theorem isSpectral_univ [Fintype G] : Finset.IsSpectral (Finset.univ : Finset G) := by
  classical
  rw [Finset.isSpectral_iff]
  refine ⟨Finset.univ, (Finset.isCharSpectrum_iff _ _).mpr ⟨by simp [AddChar.card_eq], ?_⟩⟩
  intro γ₁ _ γ₂ _ hne
  have hsum := AddChar.sum_star_mul_eq_ite (χ := γ₂) (ψ := γ₁)
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne.symm] at hsum
  simpa [mul_comm] using hsum

/-- Repaired spectral-to-weak-pd-tile implication: every nonempty spectral subset of a finite
additive abelian group $G$ weakly pd-tiles $G$. -/
theorem isWeakPdTile_of_isSpectral_of_nonempty [Fintype G] {A : Finset G}
    (hspec : Finset.IsSpectral A) (hA : A.Nonempty) : Finset.IsWeakPdTile A := by
  obtain ⟨S, hS⟩ := (Finset.isSpectral_iff A).mp hspec
  exact (Finset.isWeakPdTile_iff A).mpr ⟨_, hS.isWeakPdTiling hA⟩

/-- The empty subset $\emptyset \subseteq G$ is spectral with empty character spectrum
$\emptyset$. -/
theorem isSpectral_empty : Finset.IsSpectral (∅ : Finset G) :=
  (Finset.isSpectral_iff (∅ : Finset G)).mpr ⟨∅, by simp⟩

/-- The empty subset $\emptyset \subseteq G$ does not weakly pd-tile $G$. -/
theorem not_isWeakPdTile_empty [Fintype G] : ¬ Finset.IsWeakPdTile (∅ : Finset G) := by
  intro h
  obtain ⟨_, hh⟩ := (Finset.isWeakPdTile_iff (∅ : Finset G)).mp h
  exact hh.nonempty.ne_empty rfl

/-- In every finite additive abelian group $G$, there exists a spectral subset (namely
$\emptyset$) that does not weakly pd-tile $G$. -/
theorem exists_isSpectral_not_isWeakPdTile [Fintype G] :
    ∃ A : Finset G, Finset.IsSpectral A ∧ ¬ Finset.IsWeakPdTile A :=
  ⟨∅, isSpectral_empty, not_isWeakPdTile_empty⟩

/-- Concrete counterexample on $\mathbb{Z}/2\mathbb{Z}$ demonstrating that nonemptiness cannot be
omitted from `Papers.arxiv_2212_05513.isWeakPdTile_of_isSpectral_of_nonempty`. -/
theorem exists_isSpectral_not_isWeakPdTile_zmodTwo :
    ∃ A : Finset (ZMod 2), Finset.IsSpectral A ∧ ¬ Finset.IsWeakPdTile A :=
  exists_isSpectral_not_isWeakPdTile

end SpectralAndErratum

/-! ### Fuglede Conjecture Predicates and Pd-Flatness Bridge -/

section Fuglede

/-- A finite additive abelian group $G$ satisfies the "spectral $\to$ tile" direction of Fuglede's
conjecture (`IsSpectralToTileGroup G`) if every nonempty spectral subset $A \subseteq G$
tiles $G$. -/
def IsSpectralToTileGroup (G : Type*) [AddCommGroup G] : Prop :=
  ∀ A : Finset G, A.Nonempty → Finset.IsSpectral A → Finset.IsAddTile A

theorem isSpectralToTileGroup_def (G : Type*) [AddCommGroup G] :
    IsSpectralToTileGroup G =
      ∀ A : Finset G, A.Nonempty → Finset.IsSpectral A → Finset.IsAddTile A := by rfl

@[simp, grind =] theorem isSpectralToTileGroup_iff (G : Type*) [AddCommGroup G] :
    IsSpectralToTileGroup G ↔
      ∀ A : Finset G, A.Nonempty → Finset.IsSpectral A → Finset.IsAddTile A := by rfl

/-- A finite additive abelian group $G$ satisfies the "tile $\to$ spectral" direction of Fuglede's
conjecture (`IsTileToSpectralGroup G`) if every nonempty additive tile $A \subseteq G$ is
spectral. -/
def IsTileToSpectralGroup (G : Type*) [AddCommGroup G] : Prop :=
  ∀ A : Finset G, A.Nonempty → Finset.IsAddTile A → Finset.IsSpectral A

theorem isTileToSpectralGroup_def (G : Type*) [AddCommGroup G] :
    IsTileToSpectralGroup G =
      ∀ A : Finset G, A.Nonempty → Finset.IsAddTile A → Finset.IsSpectral A := by rfl

@[simp, grind =] theorem isTileToSpectralGroup_iff (G : Type*) [AddCommGroup G] :
    IsTileToSpectralGroup G ↔
      ∀ A : Finset G, A.Nonempty → Finset.IsAddTile A → Finset.IsSpectral A := by rfl

/-- A finite additive abelian group $G$ is a *Fuglede group* (`IsFugledeGroup G`) if for every
nonempty subset $A \subseteq G$, $A$ is spectral if and only if $A$ tiles $G$. -/
def IsFugledeGroup (G : Type*) [AddCommGroup G] : Prop :=
  ∀ A : Finset G, A.Nonempty → (Finset.IsSpectral A ↔ Finset.IsAddTile A)

theorem isFugledeGroup_def (G : Type*) [AddCommGroup G] :
    IsFugledeGroup G =
      ∀ A : Finset G, A.Nonempty → (Finset.IsSpectral A ↔ Finset.IsAddTile A) := by rfl

@[simp, grind =] theorem isFugledeGroup_iff (G : Type*) [AddCommGroup G] :
    IsFugledeGroup G ↔
      ∀ A : Finset G, A.Nonempty → (Finset.IsSpectral A ↔ Finset.IsAddTile A) := by rfl

/-- Fuglede's property splits into the "spectral $\to$ tile" and "tile $\to$ spectral" directions.
-/
theorem isFugledeGroup_iff_and (G : Type*) [AddCommGroup G] :
    IsFugledeGroup G ↔ IsSpectralToTileGroup G ∧ IsTileToSpectralGroup G := by
  simp only [isFugledeGroup_iff, isSpectralToTileGroup_iff, isTileToSpectralGroup_iff]
  exact ⟨fun h ↦ ⟨fun A hA hs ↦ (h A hA).mp hs, fun A hA ht ↦ (h A hA).mpr ht⟩,
    fun ⟨h1, h2⟩ A hA ↦ ⟨h1 A hA, h2 A hA⟩⟩

/-- Every pd-flat finite abelian group satisfies the "spectral $\to$ tile" direction of Fuglede's
conjecture. -/
theorem isSpectralToTileGroup_of_isPdFlat {G : Type*} [AddCommGroup G] [Fintype G]
    (hflat : AddCommGroup.IsPdFlat G) : IsSpectralToTileGroup G :=
  fun _ hA hspec ↦ hflat.isAddTile_of_isSpectral hspec hA

/-- Transfer of `IsSpectralToTileGroup` along an additive group isomorphism. -/
theorem isSpectralToTileGroup_of_addEquiv {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (e : G ≃+ H) (hG : IsSpectralToTileGroup G) :
    IsSpectralToTileGroup H := by
  classical
  intro B hB hspec
  let A : Finset G := B.image e.symm
  have hA_ne : A.Nonempty := hB.image e.symm
  have hA_spec : Finset.IsSpectral A := (Finset.isSpectral_image_addEquiv e.symm B).mpr hspec
  have hA_tile : Finset.IsAddTile A := hG A hA_ne hA_spec
  rw [show B = A.image e by simp [A, Finset.image_image]]
  exact (Finset.isAddTile_image_addEquiv e A).mpr hA_tile

/-- Transfer of `IsTileToSpectralGroup` along an additive group isomorphism. -/
theorem isTileToSpectralGroup_of_addEquiv {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (e : G ≃+ H) (hG : IsTileToSpectralGroup G) :
    IsTileToSpectralGroup H := by
  classical
  intro B hB htile
  let A : Finset G := B.image e.symm
  have hA_ne : A.Nonempty := hB.image e.symm
  have hA_tile : Finset.IsAddTile A := (Finset.isAddTile_image_addEquiv e.symm B).mpr htile
  have hA_spec : Finset.IsSpectral A := hG A hA_ne hA_tile
  rw [show B = A.image e by simp [A, Finset.image_image]]
  exact (Finset.isSpectral_image_addEquiv e A).mpr hA_spec

/-- Transfer of `IsFugledeGroup` along an additive group isomorphism. -/
theorem isFugledeGroup_of_addEquiv {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (e : G ≃+ H) (hG : IsFugledeGroup G) : IsFugledeGroup H :=
  (isFugledeGroup_iff_and H).mpr
    ⟨isSpectralToTileGroup_of_addEquiv e ((isFugledeGroup_iff_and G).mp hG).1,
      isTileToSpectralGroup_of_addEquiv e ((isFugledeGroup_iff_and G).mp hG).2⟩

end Fuglede

/-! ### Concrete Witnesses on `ZMod 2`, `ZMod 3`, and `ZMod 4` -/

section Witnesses

/-- Concrete witness: $\mathbb{Z}/2\mathbb{Z}$ satisfies the "spectral $\to$ tile" direction. -/
theorem isSpectralToTileGroup_zmodTwo : IsSpectralToTileGroup (ZMod 2) :=
  isSpectralToTileGroup_of_isPdFlat AddCommGroup.isPdFlat_zmodTwo

/-- Concrete witness: $\mathbb{Z}/3\mathbb{Z}$ satisfies the "spectral $\to$ tile" direction. -/
theorem isSpectralToTileGroup_zmodThree : IsSpectralToTileGroup (ZMod 3) :=
  isSpectralToTileGroup_of_isPdFlat AddCommGroup.isPdFlat_zmodThree

/-- Concrete witness: $\mathbb{Z}/2\mathbb{Z}$ satisfies the "tile $\to$ spectral" direction. -/
theorem isTileToSpectralGroup_zmodTwo : IsTileToSpectralGroup (ZMod 2) := by
  intro A _ htile
  have hdvd : A.card ∣ 2 := by simpa [ZMod.card] using htile.card_dvd
  rcases Nat.dvd_prime Nat.prime_two |>.mp hdvd with h1 | h2
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
    exact Finset.isSpectral_singleton a
  · rw [Finset.eq_univ_of_card A (by simpa [ZMod.card] using h2)]
    exact isSpectral_univ

/-- Concrete witness: $\mathbb{Z}/3\mathbb{Z}$ satisfies the "tile $\to$ spectral" direction. -/
theorem isTileToSpectralGroup_zmodThree : IsTileToSpectralGroup (ZMod 3) := by
  intro A _ htile
  have hdvd : A.card ∣ 3 := by simpa [ZMod.card] using htile.card_dvd
  rcases Nat.dvd_prime Nat.prime_three |>.mp hdvd with h1 | h3
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
    exact Finset.isSpectral_singleton a
  · rw [Finset.eq_univ_of_card A (by simpa [ZMod.card] using h3)]
    exact isSpectral_univ

/-- Concrete witness: $\mathbb{Z}/2\mathbb{Z}$ is a Fuglede group. -/
theorem isFugledeGroup_zmodTwo : IsFugledeGroup (ZMod 2) :=
  (isFugledeGroup_iff_and (ZMod 2)).mpr
    ⟨isSpectralToTileGroup_zmodTwo, isTileToSpectralGroup_zmodTwo⟩

/-- Concrete witness: $\mathbb{Z}/3\mathbb{Z}$ is a Fuglede group. -/
theorem isFugledeGroup_zmodThree : IsFugledeGroup (ZMod 3) :=
  (isFugledeGroup_iff_and (ZMod 3)).mpr
    ⟨isSpectralToTileGroup_zmodThree, isTileToSpectralGroup_zmodThree⟩

end Witnesses

section ConcreteSection1Witnesses

/-- Concrete witness on $\mathbb{Z}/4\mathbb{Z}$: $\{0, 2\}$ weakly tiles its complement
$\{1, 3\} = \mathbb{Z}/4\mathbb{Z} \setminus \{0, 2\}$ via `AddChar.zmodFourDualWitness - δ_0`. -/
theorem isWeakTilingOf_compl_zmodFour_pair :
    IsWeakTilingOf ({0, 2} : Finset (ZMod 4)) (Finset.univ \ {0, 2})
      (AddChar.zmodFourDualWitness - Set.indicator ({0} : Set (ZMod 4)) 1) :=
  isWeakTilingOf_compl_of_isWeakPdTiling Finset.isWeakPdTiling_zmodFour_pair

/-- Negative witness on $\mathbb{Z}/3\mathbb{Z}$: $\{0, 1\}$ does not tile
$\mathbb{Z}/3\mathbb{Z}$. -/
theorem not_isAddTile_zmodThree_zeroOne : ¬ Finset.IsAddTile ({0, 1} : Finset (ZMod 3)) :=
  fun h ↦ Finset.not_isWeakPdTile_zmodThree_zeroOne h.isWeakPdTile

/-- Negative witness on $\mathbb{Z}/3\mathbb{Z}$: $\{0, 1\}$ is not spectral. -/
theorem not_isSpectral_zmodThree_zeroOne : ¬ Finset.IsSpectral ({0, 1} : Finset (ZMod 3)) :=
  fun h ↦ not_isAddTile_zmodThree_zeroOne
    (isSpectralToTileGroup_zmodThree _ ⟨0, by simp⟩ h)

end ConcreteSection1Witnesses

end Papers.arxiv_2212_05513
