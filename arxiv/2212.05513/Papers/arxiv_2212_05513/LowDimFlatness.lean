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

public import PaperLib.Analysis.Fourier.WeakTiling.FergusonSothanaphan
public import Papers.arxiv_2212_05513.Averaging

/-!
# Section 3 (Part 1): Low-Dimensional Complementary 4-Tuples, Pd-Flatness, and $d \ge 4$

Formalization of Section 3, Part 1 (`\section{Complementary 4-tuples in $(\mathbb{Z}_p)^d$}`,
lines 367–416) of Kiss–Matolcsi–Matolcsi–Somlai, *Tiling and weak tiling in $(\mathbb{Z}_p)^d$*
(`arXiv:2212.05513`), built on `Papers.arxiv_2212_05513.Averaging` and
`PaperLib.Analysis.Fourier.WeakTiling.FergusonSothanaphan` under standard Lean axioms.

## Source correspondence (`main.tex`, `arXiv:2212.05513`)

* Origin domination: `Papers.arxiv_2212_05513.apply_le_apply_zero_of_realDftRe_nonneg`.
* Lines 380, 382–391 (, $d = 1$):
  `Papers.arxiv_2212_05513.isComplementaryQuadruple_dimOne_classification`,
  `Papers.arxiv_2212_05513.isComplementaryQuadruple_dimOne_iff`,
  `Papers.arxiv_2212_05513.isPdFlat_zmod_one`, `Papers.arxiv_2212_05513.isPdFlat_zmod`,
  `Papers.arxiv_2212_05513.isSpectralToTileGroup_zmod_one`,
  `Papers.arxiv_2212_05513.isSpectralToTileGroup_zmod`.
* Lines 394–411 (, $d = 2$):
  `Papers.arxiv_2212_05513.linesDimTwo`, `Papers.arxiv_2212_05513.rayType_dimTwo_decomposition`,
  `Papers.arxiv_2212_05513.realDftRe_line_decomp_dimTwo`,
  `Papers.arxiv_2212_05513.isComplementaryQuadruple_dimTwo_classification`,
  `Papers.arxiv_2212_05513.isComplementaryQuadruple_dimTwo_iff`,
  `Papers.arxiv_2212_05513.isPdFlat_zmod_two`,
  `Papers.arxiv_2212_05513.isSpectralToTileGroup_zmod_two`.
* Lines 383, 414 (, $d \ge 4$):
  `Papers.arxiv_2212_05513.not_isPdFlat_zmod_of_four_le`,
  `Papers.arxiv_2212_05513.isPdFlat_zmodTwo_four`,
  `Papers.arxiv_2212_05513.exists_prime_four_le_isPdFlat`,
  `Papers.arxiv_2212_05513.isSpectralToTileGroup_zmodTwo_four`,
  `Papers.arxiv_2212_05513.isPdFlat_zmodTwo_three`.

## Formalization Notes

* **Lines 383 and 414 (, statement discrepancy at $p = 2, d = 4$)**: Proposition
  `\ref{zp}` states without restricting $p \ne 2$ that $G = (\mathbb{Z}_p)^d$ is not pd-flat for
  $d \ge 4$, deriving this in line 414 from the existence of spectral non-tiles in
  $(\mathbb{Z}_p)^d$ cited in line 376 (`\cite{mattheus, ferguson}`, where line 376 explicitly
  notes "(and $p$ being odd)"). For $p = 2$ and $d = 4$, $(\mathbb{Z}/2\mathbb{Z})^4$ is in fact
  pd-flat (`Papers.arxiv_2212_05513.isPdFlat_zmodTwo_four`,
  `Papers.arxiv_2212_05513.exists_prime_four_le_isPdFlat`). Adding $p \ne 2$ repairs the
  $d \ge 4$ non-flatness statement (`Papers.arxiv_2212_05513.not_isPdFlat_zmod_of_four_le`).
-/

public section

namespace Papers.arxiv_2212_05513

open scoped BigOperators Pointwise

/-! ### Positive-Definite Origin Domination and General Tiling Helpers -/

section OriginDominationAndTilingHelpers

private lemma addChar_re_le_one {G : Type*} [AddCommGroup G] [Finite G]
    (γ : AddChar G ℂ) (x : G) : (γ x).re ≤ 1 := by
  have := Fintype.ofFinite G
  have hnorm_pow : ‖γ x‖ ^ Fintype.card G = 1 := by
    rw [← norm_pow, ← AddChar.map_nsmul_eq_pow, card_nsmul_eq_zero, AddChar.map_zero_eq_one,
      norm_one]
  have hnorm_eq : ‖γ x‖ = 1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h := pow_lt_pow_left₀ hlt (norm_nonneg _) (Fintype.card_ne_zero (α := G))
      rw [one_pow, hnorm_pow] at h; exact lt_irrefl 1 h
    · have h := pow_lt_pow_left₀ hgt zero_le_one (Fintype.card_ne_zero (α := G))
      rw [one_pow, hnorm_pow] at h; exact lt_irrefl 1 h
  exact (Complex.re_le_norm (γ x)).trans hnorm_eq.le

/-- Any real-valued function on a finite additive abelian group with real, nonnegative discrete
Fourier transform attains its maximum at the origin: $f(x) \le f(0)$ for all $x \in G$. -/
theorem apply_le_apply_zero_of_realDftRe_nonneg {G : Type*} [AddCommGroup G] [Fintype G]
    {f : G → ℝ} (him : ∀ γ : AddChar G ℂ, (AddChar.realDft f γ).im = 0)
    (hre : ∀ γ : AddChar G ℂ, 0 ≤ (AddChar.realDft f γ).re) (x : G) : f x ≤ f 0 := by
  have hinv := congrArg Complex.re
    (AddChar.realDft_realDftRe_of_even (AddChar.even_of_im_realDft_eq_zero him) x)
  rw [← AddChar.realDftRe_apply, AddChar.realDftRe_eq_sum_re_mul, ← Complex.ofReal_natCast,
    ← Complex.ofReal_mul, Complex.ofReal_re] at hinv
  have hsum_le : ∑ γ : AddChar G ℂ, (AddChar.doubleDualEquiv x γ).re * AddChar.realDftRe f γ ≤
      ∑ γ : AddChar G ℂ, AddChar.realDftRe f γ :=
    Finset.sum_le_sum fun γ _ ↦ by
      have hnn : 0 ≤ AddChar.realDftRe f γ := by rw [AddChar.realDftRe_apply]; exact hre γ
      nlinarith [addChar_re_le_one (AddChar.doubleDualEquiv x) γ]
  rw [hinv, AddChar.sum_realDftRe] at hsum_le
  exact le_of_mul_le_mul_left hsum_le (Nat.cast_pos.mpr Fintype.card_pos)

private lemma isAddTiling_of_card_mul_card_of_add_inj {G : Type*} [AddCommGroup G] [Fintype G]
    {A B : Finset G} (hcard : A.card * B.card = Fintype.card G)
    (hinj : ∀ a₁ ∈ A, ∀ b₁ ∈ B, ∀ a₂ ∈ A, ∀ b₂ ∈ B, a₁ + b₁ = a₂ + b₂ → a₁ = a₂) :
    A.IsAddTiling B := by
  let φ : A × B → G := fun p ↦ (p.1 : G) + (p.2 : G)
  have hφ_inj : Function.Injective φ := by
    rintro ⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩⟩ ⟨⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩⟩ heq
    have ha : a₁ = a₂ := hinj a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ heq
    subst ha
    exact Prod.ext (Subtype.ext rfl) (Subtype.ext (add_left_cancel heq))
  have hφ_bij : Function.Bijective φ :=
    (Fintype.bijective_iff_injective_and_card φ).mpr
      ⟨hφ_inj, by rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe, hcard]⟩
  exact (Finset.isAddTiling_iff A B).mpr fun g ↦ hφ_bij.existsUnique g

end OriginDominationAndTilingHelpers

/-! ### Trivial-Support Complementary 4-Tuple Helpers -/

section TrivialQuadrupleHelpers

private lemma stdAddCharVec_eq_zero_iff {p d : ℕ} [NeZero p] (t : Fin d → ZMod p) :
    ZMod.stdAddCharVec t = 0 ↔ t = 0 := by
  rw [← ZMod.stdAddCharVec_zero, ZMod.stdAddCharVec_injective.eq_iff]

private lemma card_zmod_vec_real (p d : ℕ) [NeZero p] :
    (Fintype.card (Fin d → ZMod p) : ℝ) = (p : ℝ) ^ d := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow]

private lemma realDftRe_delta_stdAddCharVec {p d : ℕ} [NeZero p] (t : Fin d → ZMod p) :
    AddChar.realDftRe (Set.indicator ({0} : Set (Fin d → ZMod p)) 1)
      (ZMod.stdAddCharVec t) = 1 := by
  rw [AddChar.realDftRe_apply, AddChar.realDft_delta_zero, Pi.one_apply, Complex.one_re]

private lemma realDftRe_const_one_stdAddCharVec {p d : ℕ} [NeZero p] (t : Fin d → ZMod p) :
    AddChar.realDftRe (1 : (Fin d → ZMod p) → ℝ) (ZMod.stdAddCharVec t) =
      (((p : ℝ) ^ d) • Set.indicator ({0} : Set (Fin d → ZMod p)) 1) t := by
  classical
  rw [AddChar.realDftRe_apply, AddChar.realDft_const_one, Pi.smul_apply, smul_eq_mul]
  simp only [stdAddCharVec_eq_zero_iff]
  by_cases ht : t = 0
  · subst ht
    simp only [↓reduceIte, Set.mem_singleton_iff, Set.indicator_of_mem, Pi.one_apply, mul_one,
      ← Complex.ofReal_natCast, Complex.ofReal_re, card_zmod_vec_real]
  · simp [ht]

private lemma quadruple_eq_delta_and_one_of_forall_ne_zero_eq_zero {p d : ℕ} [NeZero p]
    {f h fHat hHat : (Fin d → ZMod p) → ℝ} (hq : IsComplementaryQuadruple f h fHat hHat)
    (hf : ∀ x ≠ 0, f x = 0) :
    f = Set.indicator ({0} : Set (Fin d → ZMod p)) 1 ∧ h = 1 ∧ fHat = 1 ∧
      hHat = ((p : ℝ) ^ d) • Set.indicator ({0} : Set (Fin d → ZMod p)) 1 := by
  have hf_eq : f = Set.indicator ({0} : Set (Fin d → ZMod p)) 1 := by
    ext x; by_cases hx : x = 0
    · subst hx; simp [hq.apply_zero_left]
    · simp [hx, hf x hx]
  have hh_eq : h = 1 := by have hc := hq.realConv_eq; rwa [hf_eq, AddChar.realConv_delta_left] at hc
  refine ⟨hf_eq, hh_eq, ?_, ?_⟩
  · rw [hq.dft_left_eq, hf_eq]; exact funext realDftRe_delta_stdAddCharVec
  · rw [hq.dft_right_eq, hh_eq]; exact funext realDftRe_const_one_stdAddCharVec

private lemma quadruple_eq_one_and_delta_of_forall_ne_zero {p d : ℕ} [NeZero p]
    {f h fHat hHat : (Fin d → ZMod p) → ℝ} (hq : IsComplementaryQuadruple f h fHat hHat)
    (hf : ∀ x, f x ≠ 0) :
    f = 1 ∧ h = Set.indicator ({0} : Set (Fin d → ZMod p)) 1 ∧
      fHat = ((p : ℝ) ^ d) • Set.indicator ({0} : Set (Fin d → ZMod p)) 1 ∧ hHat = 1 := by
  have hh0 : ∀ x ≠ 0, h x = 0 := fun x hx ↦ by
    by_contra hnz
    have hmem : x ∈ Function.support f ∩ Function.support h := ⟨hf x, hnz⟩
    rw [hq.support_inter, Set.mem_singleton_iff] at hmem; exact hx hmem
  rcases quadruple_eq_delta_and_one_of_forall_ne_zero_eq_zero hq.symm hh0 with
    ⟨hh_eq, hf_eq, hhHat_eq, hfHat_eq⟩
  exact ⟨hf_eq, hh_eq, hfHat_eq, hhHat_eq⟩

private lemma quadruple_eq_delta_and_one_of_forall_dft_ne_zero {p d : ℕ} [NeZero p]
    {f h fHat hHat : (Fin d → ZMod p) → ℝ} (hq : IsComplementaryQuadruple f h fHat hHat)
    (hfHat : ∀ t, fHat t ≠ 0) :
    f = Set.indicator ({0} : Set (Fin d → ZMod p)) 1 ∧ h = 1 ∧ fHat = 1 ∧
      hHat = ((p : ℝ) ^ d) • Set.indicator ({0} : Set (Fin d → ZMod p)) 1 := by
  classical
  have hhHat0 : ∀ t ≠ 0, hHat t = 0 := fun t ht ↦ by
    by_contra hnz
    have hmem : t ∈ Function.support fHat ∩ Function.support hHat := ⟨hfHat t, hnz⟩
    rw [hq.support_dft_inter, Set.mem_singleton_iff] at hmem; exact ht hmem
  let c : ℝ := hHat 0 / (p : ℝ) ^ d
  have hh_const : h = c • (1 : (Fin d → ZMod p) → ℝ) := by
    apply AddChar.realDft_injective; ext γ
    obtain ⟨t, rfl⟩ := (ZMod.stdAddCharVecEquiv p d).surjective γ
    rw [ZMod.stdAddCharVecEquiv_apply, AddChar.realDft_eq_ofReal_realDftRe_of_even hq.even_right,
      AddChar.realDft_smul, Pi.smul_apply, smul_eq_mul, AddChar.realDft_const_one]
    simp only [stdAddCharVec_eq_zero_iff]
    have hht : AddChar.realDftRe h (ZMod.stdAddCharVec t) = hHat t := by rw [hq.dft_right_eq]
    rw [hht]
    by_cases ht : t = 0
    · subst ht
      simp only [↓reduceIte, ← Complex.ofReal_natCast, card_zmod_vec_real, ← Complex.ofReal_mul]
      exact congrArg Complex.ofReal
        (div_mul_cancel₀ (hHat 0) (pow_ne_zero d (Nat.cast_ne_zero.mpr (NeZero.ne p)))).symm
    · simp [ht, hhHat0 t ht]
  have hc1 : c = 1 := by
    have h0 := hq.apply_zero_right
    rwa [hh_const, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one] at h0
  have hh1 : h = 1 := by rw [hh_const, hc1, one_smul]
  rcases quadruple_eq_one_and_delta_of_forall_ne_zero hq.symm
    (fun x ↦ by rw [hh1, Pi.one_apply]; exact one_ne_zero) with ⟨_, hf_eq, _, _⟩
  exact quadruple_eq_delta_and_one_of_forall_ne_zero_eq_zero hq fun x hx ↦ by
    rw [hf_eq, Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hx)]

private lemma isComplementaryQuadruple_delta_one {p d : ℕ} [Fact p.Prime] :
    IsComplementaryQuadruple
      (Set.indicator ({0} : Set (Fin d → ZMod p)) 1)
      (1 : (Fin d → ZMod p) → ℝ)
      (1 : (Fin d → ZMod p) → ℝ)
      (((p : ℝ) ^ d) • Set.indicator ({0} : Set (Fin d → ZMod p)) 1) := by
  classical
  have hfp : AddChar.IsFunctionalPdTiling
      (Set.indicator ({0} : Set (Fin d → ZMod p)) 1) (1 : (Fin d → ZMod p) → ℝ) := by
    rw [AddChar.isFunctionalPdTiling_iff]
    refine ⟨fun x ↦ by by_cases hx : x = 0 <;> simp [hx],
      fun _ ↦ zero_le_one, by simp, rfl, AddChar.realConv_delta_left 1, fun γ ↦ ?_, fun γ ↦ ?_⟩
    · rw [AddChar.realDft_delta_zero, Pi.one_apply]; exact ⟨Complex.one_im, zero_le_one⟩
    · rw [AddChar.realDft_const_one]
      split_ifs
      · rw [← Complex.ofReal_natCast, Complex.ofReal_im, Complex.ofReal_re]
        exact ⟨rfl, Nat.cast_nonneg _⟩
      · exact ⟨Complex.zero_im, le_rfl⟩
  have h1_ray : IsRayType (1 : (Fin d → ZMod p) → ℝ) := isRayType_const 1
  have hq := isComplementaryQuadruple_of_isFunctionalPdTiling isRayType_delta_zero h1_ray hfp
  have hfHat : (fun t ↦ AddChar.realDftRe
      (Set.indicator ({0} : Set (Fin d → ZMod p)) 1) (ZMod.stdAddCharVec t)) = 1 :=
    funext realDftRe_delta_stdAddCharVec
  have hhHat : (fun t ↦ AddChar.realDftRe (1 : (Fin d → ZMod p) → ℝ) (ZMod.stdAddCharVec t)) =
      (((p : ℝ) ^ d) • Set.indicator ({0} : Set (Fin d → ZMod p)) 1) :=
    funext realDftRe_const_one_stdAddCharVec
  rwa [hfHat, hhHat] at hq

private lemma isAddTile_of_aveLeft_eq_delta {p d : ℕ} [Fact p.Prime]
    {A : Finset (Fin d → ZMod p)} (hA : A.Nonempty)
    (hf : aveLeft p A = Set.indicator ({0} : Set (Fin d → ZMod p)) 1) : A.IsAddTile := by
  classical
  have hsum := sum_aveLeft_eq_card hA
  rw [hf, Finset.sum_eq_single 0 (fun x _ hx ↦ by simp [hx])
    (fun h0 ↦ absurd (Finset.mem_univ 0) h0)] at hsum
  simp only [Set.mem_singleton_iff, Set.indicator_of_mem, Pi.one_apply] at hsum
  obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp (by exact_mod_cast hsum.symm : A.card = 1)
  exact Finset.isAddTile_singleton a

private lemma isAddTile_of_aveLeft_eq_one {p d : ℕ} [Fact p.Prime]
    {A : Finset (Fin d → ZMod p)} (hA : A.Nonempty)
    (hf : aveLeft p A = 1) : A.IsAddTile := by
  have hsum := sum_aveLeft_eq_card hA
  rw [hf] at hsum
  simp only [Pi.one_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hsum
  rw [Finset.eq_univ_of_card A (by exact_mod_cast hsum.symm)]
  exact Finset.isAddTile_univ

end TrivialQuadrupleHelpers

/-! ### Dimension $d = 1$: Complementary 4-Tuple Classification and Pd-Flatness -/

section DimOne

private lemma isRayType_dimOne_apply_of_ne_zero {α : Type*} {p : ℕ}
    {f : (Fin 1 → ZMod p) → α} (hf : IsRayType f) {x : Fin 1 → ZMod p} (hx : x ≠ 0) :
    f x = f (fun _ ↦ 1) := by
  have hx0 : x 0 ≠ 0 := by
    intro h0
    apply hx
    ext i
    rw [Subsingleton.elim i 0, h0, Pi.zero_apply]
  have hsmul : (x 0) • (fun _ : Fin 1 ↦ (1 : ZMod p)) = x := by
    ext i
    rw [Subsingleton.elim i 0, Pi.smul_apply, smul_eq_mul, mul_one]
  rw [← hsmul, (isRayType_iff f).mp hf (x 0) hx0 (fun _ ↦ 1)]

/-- Classification of complementary 4-tuples on $(\mathbb{Z}/p\mathbb{Z})^1$: the only
complementary 4-tuples are $(\delta_0, 1, 1, p\delta_0)$ and $(1, \delta_0, p\delta_0, 1)$. -/
theorem isComplementaryQuadruple_dimOne_classification {p : ℕ} [Fact p.Prime]
    {f h fHat hHat : (Fin 1 → ZMod p) → ℝ} (hq : IsComplementaryQuadruple f h fHat hHat) :
    (f = Set.indicator ({0} : Set (Fin 1 → ZMod p)) 1 ∧ h = 1 ∧ fHat = 1 ∧
      hHat = (p : ℝ) • Set.indicator ({0} : Set (Fin 1 → ZMod p)) 1) ∨
    (f = 1 ∧ h = Set.indicator ({0} : Set (Fin 1 → ZMod p)) 1 ∧
      fHat = (p : ℝ) • Set.indicator ({0} : Set (Fin 1 → ZMod p)) 1 ∧ hHat = 1) := by
  by_cases he : f (fun _ ↦ 1) = 0
  · left
    have hf0 : ∀ x ≠ 0, f x = 0 := fun x hx ↦
      (isRayType_dimOne_apply_of_ne_zero hq.isRayType_left hx).trans he
    simpa [pow_one] using quadruple_eq_delta_and_one_of_forall_ne_zero_eq_zero hq hf0
  · right
    have hfnz : ∀ x, f x ≠ 0 := by
      intro x
      by_cases hx : x = 0
      · subst hx; rw [hq.apply_zero_left]; exact one_ne_zero
      · rwa [isRayType_dimOne_apply_of_ne_zero hq.isRayType_left hx]
    simpa [pow_one] using quadruple_eq_one_and_delta_of_forall_ne_zero hq hfnz

/-- Exact characterization of complementary 4-tuples on $(\mathbb{Z}/p\mathbb{Z})^1$. -/
theorem isComplementaryQuadruple_dimOne_iff {p : ℕ} [Fact p.Prime]
    (f h fHat hHat : (Fin 1 → ZMod p) → ℝ) :
    IsComplementaryQuadruple f h fHat hHat ↔
      (f = Set.indicator ({0} : Set (Fin 1 → ZMod p)) 1 ∧ h = 1 ∧ fHat = 1 ∧
        hHat = (p : ℝ) • Set.indicator ({0} : Set (Fin 1 → ZMod p)) 1) ∨
      (f = 1 ∧ h = Set.indicator ({0} : Set (Fin 1 → ZMod p)) 1 ∧
        fHat = (p : ℝ) • Set.indicator ({0} : Set (Fin 1 → ZMod p)) 1 ∧ hHat = 1) := by
  refine ⟨isComplementaryQuadruple_dimOne_classification, ?_⟩
  rintro (⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩)
  · simpa [pow_one] using isComplementaryQuadruple_delta_one (p := p) (d := 1)
  · simpa [pow_one] using (isComplementaryQuadruple_delta_one (p := p) (d := 1)).symm

/-- For every prime $p$, $(\mathbb{Z}/p\mathbb{Z})^1$ (`Fin 1 → ZMod p`) is pd-flat. -/
theorem isPdFlat_zmod_one (p : ℕ) [Fact p.Prime] : AddCommGroup.IsPdFlat (Fin 1 → ZMod p) := by
  rw [AddCommGroup.isPdFlat_iff]
  intro A hA_tile
  obtain ⟨h₁, hA⟩ := (Finset.isWeakPdTile_iff A).mp hA_tile
  have hq := isComplementaryQuadruple_aveLeft_aveRight hA
  rcases isComplementaryQuadruple_dimOne_classification hq with
    ⟨hf, _, _, _⟩ | ⟨hf, _, _, _⟩
  · exact isAddTile_of_aveLeft_eq_delta hA.nonempty hf
  · exact isAddTile_of_aveLeft_eq_one hA.nonempty hf

/-- For every prime $p$, $\mathbb{Z}/p\mathbb{Z}$ (`ZMod p`) is pd-flat. -/
theorem isPdFlat_zmod (p : ℕ) [Fact p.Prime] : AddCommGroup.IsPdFlat (ZMod p) :=
  AddCommGroup.isPdFlat_of_addEquiv (AddEquiv.funUnique (Fin 1) (ZMod p)) (isPdFlat_zmod_one p)

/-- For every prime $p$, $(\mathbb{Z}/p\mathbb{Z})^1$ satisfies the "spectral $\to$ tile" direction
of Fuglede's conjecture. -/
theorem isSpectralToTileGroup_zmod_one (p : ℕ) [Fact p.Prime] :
    IsSpectralToTileGroup (Fin 1 → ZMod p) :=
  isSpectralToTileGroup_of_isPdFlat (isPdFlat_zmod_one p)

/-- For every prime $p$, $\mathbb{Z}/p\mathbb{Z}$ satisfies the "spectral $\to$ tile" direction of
Fuglede's conjecture. -/
theorem isSpectralToTileGroup_zmod (p : ℕ) [Fact p.Prime] :
    IsSpectralToTileGroup (ZMod p) :=
  isSpectralToTileGroup_of_isPdFlat (isPdFlat_zmod p)

end DimOne

/-! ### Dimension $d = 2$: Ray-Type Decomposition, 4-Tuple Classification, and Pd-Flatness -/

section DimTwo

/-- The finite set of $1$-dimensional $\mathbb{F}_p$-subspaces (lines through the origin) of
$(\mathbb{Z}/p\mathbb{Z})^2$. -/
noncomputable def linesDimTwo (p : ℕ) [Fact p.Prime] :
    Finset (Submodule (ZMod p) (Fin 2 → ZMod p)) :=
  have : Finite (Submodule (ZMod p) (Fin 2 → ZMod p)) :=
    Finite.of_injective _ SetLike.coe_injective
  (Set.toFinite {L : Submodule (ZMod p) (Fin 2 → ZMod p) |
    Module.finrank (ZMod p) L = 1}).toFinset

/-- Definitional formula for `linesDimTwo`. -/
theorem linesDimTwo_def (p : ℕ) [Fact p.Prime] :
    linesDimTwo p =
      (have : Finite (Submodule (ZMod p) (Fin 2 → ZMod p)) :=
        Finite.of_injective _ SetLike.coe_injective
      (Set.toFinite {L : Submodule (ZMod p) (Fin 2 → ZMod p) |
        Module.finrank (ZMod p) L = 1}).toFinset) := by
  rfl

/-- Membership in `linesDimTwo p` characterizes $1$-dimensional subspaces of
$(\mathbb{Z}/p\mathbb{Z})^2$. -/
@[simp, grind =]
theorem mem_linesDimTwo_iff {p : ℕ} [Fact p.Prime]
    (L : Submodule (ZMod p) (Fin 2 → ZMod p)) :
    L ∈ linesDimTwo p ↔ Module.finrank (ZMod p) L = 1 := by
  rw [linesDimTwo_def, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]

private lemma span_singleton_mem_linesDimTwo {p : ℕ} [Fact p.Prime]
    {x : Fin 2 → ZMod p} (hx : x ≠ 0) : Submodule.span (ZMod p) {x} ∈ linesDimTwo p :=
  (mem_linesDimTwo_iff _).mpr (Submodule.finrank_span_singleton hx)

private lemma mem_line_iff_eq_span {p : ℕ} [Fact p.Prime]
    {L : Submodule (ZMod p) (Fin 2 → ZMod p)} (hL : L ∈ linesDimTwo p)
    {x : Fin 2 → ZMod p} (hx : x ≠ 0) : x ∈ L ↔ L = Submodule.span (ZMod p) {x} :=
  ⟨fun hxL ↦ (Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem x L).mpr hxL)
      ((Submodule.finrank_span_singleton hx).trans ((mem_linesDimTwo_iff L).mp hL).symm)).symm,
    fun hEq ↦ hEq ▸ Submodule.subset_span (Set.mem_singleton x)⟩

private lemma dotOrthogonal_mem_linesDimTwo {p : ℕ} [Fact p.Prime]
    {L : Submodule (ZMod p) (Fin 2 → ZMod p)} (hL : L ∈ linesDimTwo p) :
    L.dotOrthogonal ∈ linesDimTwo p := by
  rw [mem_linesDimTwo_iff] at hL ⊢
  have hsum := Submodule.finrank_add_finrank_dotOrthogonal L
  rw [Fintype.card_fin] at hsum; omega

private lemma mem_dotOrthogonal_line_iff {p : ℕ} [Fact p.Prime]
    {L : Submodule (ZMod p) (Fin 2 → ZMod p)} (hL : L ∈ linesDimTwo p)
    {t : Fin 2 → ZMod p} (ht : t ≠ 0) :
    t ∈ L.dotOrthogonal ↔ L = (Submodule.span (ZMod p) {t}).dotOrthogonal := by
  rw [mem_line_iff_eq_span (dotOrthogonal_mem_linesDimTwo hL) ht]
  exact ⟨fun h ↦ by rw [← Submodule.zmod_dotOrthogonal_dotOrthogonal L, h],
    fun h ↦ by rw [h, Submodule.zmod_dotOrthogonal_dotOrthogonal]⟩

private lemma exists_ne_zero_mem_line {p : ℕ} [Fact p.Prime]
    {L : Submodule (ZMod p) (Fin 2 → ZMod p)} (hL : L ∈ linesDimTwo p) : ∃ v ∈ L, v ≠ 0 := by
  have hcard : Nat.card L = p := by
    rw [Submodule.card_submodule_eq_pow_finrank, (mem_linesDimTwo_iff L).mp hL, pow_one]
  by_contra! hall
  rw [(Submodule.eq_bot_iff L).mpr hall, Nat.card_unique] at hcard
  exact absurd hcard.symm (ne_of_gt (Fact.out : p.Prime).one_lt)

private lemma isRayType_eq_on_line {α : Type*} {p : ℕ} [Fact p.Prime]
    {f : (Fin 2 → ZMod p) → α} (hf : IsRayType f)
    {L : Submodule (ZMod p) (Fin 2 → ZMod p)} (hL : L ∈ linesDimTwo p)
    {x y : Fin 2 → ZMod p} (hxL : x ∈ L) (hx0 : x ≠ 0) (hyL : y ∈ L) (hy0 : y ≠ 0) :
    f x = f y := by
  rw [(mem_line_iff_eq_span hL hy0).mp hyL, Submodule.mem_span_singleton] at hxL
  obtain ⟨k, rfl⟩ := hxL
  exact (isRayType_iff f).mp hf k (fun hk ↦ hx0 (by simp [hk])) y

private lemma sum_line_indicators_apply_zero {p : ℕ} [Fact p.Prime]
    (d : Submodule (ZMod p) (Fin 2 → ZMod p) → ℝ) :
    (∑ L ∈ linesDimTwo p, d L • Set.indicator (L : Set (Fin 2 → ZMod p)) 1) 0 =
      ∑ L ∈ linesDimTwo p, d L := by
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun L _ ↦ ?_
  rw [Pi.smul_apply, Set.indicator_of_mem L.zero_mem, Pi.one_apply, smul_eq_mul, mul_one]

private lemma sum_line_indicators_apply_ne_zero {p : ℕ} [Fact p.Prime]
    (d : Submodule (ZMod p) (Fin 2 → ZMod p) → ℝ) {x : Fin 2 → ZMod p} (hx : x ≠ 0) :
    (∑ L ∈ linesDimTwo p, d L • Set.indicator (L : Set (Fin 2 → ZMod p)) 1) x =
      d (Submodule.span (ZMod p) {x}) := by
  rw [Finset.sum_apply, Finset.sum_eq_single (Submodule.span (ZMod p) {x})]
  · rw [Pi.smul_apply, Set.indicator_of_mem (Submodule.subset_span (Set.mem_singleton x)),
      Pi.one_apply, smul_eq_mul, mul_one]
  · intro L hL hne
    rw [Pi.smul_apply, Set.indicator_of_notMem (mt (mem_line_iff_eq_span hL hx).mp hne), smul_zero]
  · exact fun hnot ↦ absurd (span_singleton_mem_linesDimTwo hx) hnot

private lemma line_decomp_apply_zero {p : ℕ} [Fact p.Prime]
    (c : ℝ) (d : Submodule (ZMod p) (Fin 2 → ZMod p) → ℝ) (m : ℝ) :
    ((c • (1 : (Fin 2 → ZMod p) → ℝ) +
      (∑ L ∈ linesDimTwo p, d L • Set.indicator (L : Set (Fin 2 → ZMod p)) 1) +
      m • Set.indicator ({0} : Set (Fin 2 → ZMod p)) 1) : (Fin 2 → ZMod p) → ℝ) 0 =
      c + (∑ L ∈ linesDimTwo p, d L) + m := by
  simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
    Set.mem_singleton_iff, Set.indicator_of_mem, sum_line_indicators_apply_zero]

private lemma line_decomp_apply_ne_zero {p : ℕ} [Fact p.Prime]
    (c : ℝ) (d : Submodule (ZMod p) (Fin 2 → ZMod p) → ℝ) (m : ℝ)
    {x : Fin 2 → ZMod p} (hx : x ≠ 0) :
    ((c • (1 : (Fin 2 → ZMod p) → ℝ) +
      (∑ L ∈ linesDimTwo p, d L • Set.indicator (L : Set (Fin 2 → ZMod p)) 1) +
      m • Set.indicator ({0} : Set (Fin 2 → ZMod p)) 1) : (Fin 2 → ZMod p) → ℝ) x =
      c + d (Submodule.span (ZMod p) {x}) := by
  simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
    sum_line_indicators_apply_ne_zero d hx,
    Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hx), mul_zero, add_zero]

private lemma realDftRe_sum {G ι : Type*} [AddCommGroup G] [Fintype G]
    (s : Finset ι) (F : ι → G → ℝ) (γ : AddChar G ℂ) :
    AddChar.realDftRe (∑ i ∈ s, F i) γ = ∑ i ∈ s, AddChar.realDftRe (F i) γ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, AddChar.realDftRe_add, Pi.add_apply, ih]

private lemma realDftRe_indicator_line_dimTwo {p : ℕ} [Fact p.Prime]
    {L : Submodule (ZMod p) (Fin 2 → ZMod p)} (hL : L ∈ linesDimTwo p)
    (t : Fin 2 → ZMod p) :
    AddChar.realDftRe (Set.indicator (L : Set (Fin 2 → ZMod p)) 1) (ZMod.stdAddCharVec t) =
      @ite ℝ (t ∈ L.dotOrthogonal) (Classical.propDecidable _) (p : ℝ) 0 := by
  rw [AddChar.realDftRe_apply, AddChar.realDft_indicator_submodule_stdAddCharVec,
    Submodule.card_submodule_eq_pow_finrank, (mem_linesDimTwo_iff L).mp hL, pow_one]
  by_cases ht : t ∈ L.dotOrthogonal <;> simp [ht, ← Complex.ofReal_natCast]

/-- Discrete Fourier transform of a line-sum decomposition
$g = c\,1_G + \sum_{L \in \mathrm{linesDimTwo}\,p} d_L\,1_L + m\,\delta_0$ on
$(\mathbb{Z}/p\mathbb{Z})^2$: at $t = 0$ it equals $p^2 c + p \sum_L d_L + m$, and at $t \ne 0$
it equals $p\,d_{(\mathrm{span}\{t\})^\perp} + m$. -/
theorem realDftRe_line_decomp_dimTwo {p : ℕ} [Fact p.Prime]
    (c : ℝ) (d : Submodule (ZMod p) (Fin 2 → ZMod p) → ℝ) (m : ℝ) :
    (AddChar.realDftRe
      (c • (1 : (Fin 2 → ZMod p) → ℝ) +
        (∑ L ∈ linesDimTwo p, d L • Set.indicator (L : Set (Fin 2 → ZMod p)) 1) +
        m • Set.indicator ({0} : Set (Fin 2 → ZMod p)) 1)
      (ZMod.stdAddCharVec 0) =
        (p : ℝ) ^ 2 * c + (p : ℝ) * (∑ L ∈ linesDimTwo p, d L) + m) ∧
    (∀ t : Fin 2 → ZMod p, t ≠ 0 →
      AddChar.realDftRe
        (c • (1 : (Fin 2 → ZMod p) → ℝ) +
          (∑ L ∈ linesDimTwo p, d L • Set.indicator (L : Set (Fin 2 → ZMod p)) 1) +
          m • Set.indicator ({0} : Set (Fin 2 → ZMod p)) 1)
        (ZMod.stdAddCharVec t) =
          (p : ℝ) * d ((Submodule.span (ZMod p) {t}).dotOrthogonal) + m) := by
  have hexpand (t : Fin 2 → ZMod p) :
      AddChar.realDftRe
        (c • (1 : (Fin 2 → ZMod p) → ℝ) +
          (∑ L ∈ linesDimTwo p, d L • Set.indicator (L : Set (Fin 2 → ZMod p)) 1) +
          m • Set.indicator ({0} : Set (Fin 2 → ZMod p)) 1)
        (ZMod.stdAddCharVec t) =
      c * (((p : ℝ) ^ 2) • Set.indicator ({0} : Set (Fin 2 → ZMod p)) 1) t +
        (∑ L ∈ linesDimTwo p, d L *
          @ite ℝ (t ∈ L.dotOrthogonal) (Classical.propDecidable _) (p : ℝ) 0) + m := by
    rw [AddChar.realDftRe_add, AddChar.realDftRe_add, Pi.add_apply, Pi.add_apply,
      AddChar.realDftRe_smul, AddChar.realDftRe_smul, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul, realDftRe_const_one_stdAddCharVec,
      realDftRe_delta_stdAddCharVec, mul_one, realDftRe_sum]
    congr 2
    refine Finset.sum_congr rfl fun L hL ↦ ?_
    rw [AddChar.realDftRe_smul, Pi.smul_apply, smul_eq_mul, realDftRe_indicator_line_dimTwo hL t]
  refine ⟨?_, fun t ht ↦ ?_⟩
  · rw [hexpand 0]
    have h0_sum : ∑ L ∈ linesDimTwo p, d L * @ite ℝ ((0 : Fin 2 → ZMod p) ∈ L.dotOrthogonal)
        (Classical.propDecidable _) (p : ℝ) 0 = (p : ℝ) * ∑ L ∈ linesDimTwo p, d L := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun L _ ↦ by simp [L.dotOrthogonal.zero_mem, mul_comm]
    rw [h0_sum]
    simp only [Pi.smul_apply, Set.mem_singleton_iff, Set.indicator_of_mem, Pi.one_apply,
      smul_eq_mul, mul_one]
    ring
  · rw [hexpand t]
    have ht_sum : ∑ L ∈ linesDimTwo p,
        d L * @ite ℝ (t ∈ L.dotOrthogonal) (Classical.propDecidable _) (p : ℝ) 0 =
        (p : ℝ) * d ((Submodule.span (ZMod p) {t}).dotOrthogonal) := by
      classical
      rw [Finset.sum_eq_single ((Submodule.span (ZMod p) {t}).dotOrthogonal)]
      · have hmem : t ∈ (Submodule.span (ZMod p) {t}).dotOrthogonal.dotOrthogonal := by
          rw [Submodule.zmod_dotOrthogonal_dotOrthogonal]
          exact Submodule.subset_span (Set.mem_singleton t)
        rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hmem hn), mul_comm]
      · intro L hL hne; simp [mt (mem_dotOrthogonal_line_iff hL ht).mp hne]
      · exact fun hnot ↦
          absurd (dotOrthogonal_mem_linesDimTwo (span_singleton_mem_linesDimTwo ht)) hnot
    rw [ht_sum, Pi.smul_apply, Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr ht),
      smul_zero, mul_zero, zero_add]

/-- Canonical unique decomposition of a nonnegative ray-type function
$f \colon (\mathbb{Z}/p\mathbb{Z})^2 \to \mathbb{R}$ as
$f = c\,1_G + \sum_{L \in \mathrm{linesDimTwo}\,p} d_L\,1_L + m\,\delta_0$ with $c \ge 0$,
$d_L \ge 0$, and at least one line $R$ satisfying $d_R = 0$ (and $c = \inf_{x \in G} f(x)$
whenever $f$ attains its maximum at $0$). -/
theorem rayType_dimTwo_decomposition {p : ℕ} [Fact p.Prime] {f : (Fin 2 → ZMod p) → ℝ}
    (hf : IsRayType f) (hnn : ∀ x, 0 ≤ f x) :
    ∃ (c : ℝ) (d : Submodule (ZMod p) (Fin 2 → ZMod p) → ℝ) (m : ℝ),
      0 ≤ c ∧
      (∀ L ∈ linesDimTwo p, 0 ≤ d L) ∧
      (∃ R ∈ linesDimTwo p, d R = 0) ∧
      ((∀ x, f x ≤ f 0) → c = Finset.univ.inf' Finset.univ_nonempty f) ∧
      f = c • (1 : (Fin 2 → ZMod p) → ℝ) +
        (∑ L ∈ linesDimTwo p, d L • Set.indicator (L : Set (Fin 2 → ZMod p)) 1) +
        m • Set.indicator ({0} : Set (Fin 2 → ZMod p)) 1 ∧
      (∀ (c' : ℝ) (d' : Submodule (ZMod p) (Fin 2 → ZMod p) → ℝ) (m' : ℝ),
        (∀ L ∈ linesDimTwo p, 0 ≤ d' L) →
        (∃ R' ∈ linesDimTwo p, d' R' = 0) →
        f = c' • (1 : (Fin 2 → ZMod p) → ℝ) +
          (∑ L ∈ linesDimTwo p, d' L • Set.indicator (L : Set (Fin 2 → ZMod p)) 1) +
          m' • Set.indicator ({0} : Set (Fin 2 → ZMod p)) 1 →
        c' = c ∧ (∀ L ∈ linesDimTwo p, d' L = d L) ∧ m' = m) := by
  classical
  let nz : Finset (Fin 2 → ZMod p) := Finset.univ.filter (· ≠ 0)
  have hnz : nz.Nonempty := ⟨![1, 0], Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    fun h ↦ (one_ne_zero : (1 : ZMod p) ≠ 0) (by simpa using congrFun h 0)⟩⟩
  let c : ℝ := nz.inf' hnz f
  obtain ⟨x₀, hx₀_mem, hx₀_eq⟩ := Finset.exists_mem_eq_inf' hnz f
  have hx₀_ne : x₀ ≠ 0 := (Finset.mem_filter.mp hx₀_mem).2
  have hc_eq_fx₀ : c = f x₀ := hx₀_eq
  let d : Submodule (ZMod p) (Fin 2 → ZMod p) → ℝ := fun L ↦
    if hL : L ∈ linesDimTwo p then f (Classical.choose (exists_ne_zero_mem_line hL)) - c else 0
  have hd_val : ∀ {L : Submodule (ZMod p) (Fin 2 → ZMod p)} (hL : L ∈ linesDimTwo p)
      {x : Fin 2 → ZMod p}, x ∈ L → x ≠ 0 → d L = f x - c := by
    intro L hL x hxL hx0
    dsimp only [d]; split_ifs
    have hv := Classical.choose_spec (exists_ne_zero_mem_line hL)
    rw [isRayType_eq_on_line hf hL hv.1 hv.2 hxL hx0]
  have hd_nn : ∀ L ∈ linesDimTwo p, 0 ≤ d L := fun L hL ↦ by
    obtain ⟨v, hvL, hv0⟩ := exists_ne_zero_mem_line hL
    rw [hd_val hL hvL hv0, sub_nonneg]
    exact Finset.inf'_le f (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv0⟩)
  let m : ℝ := f 0 - c - ∑ L ∈ linesDimTwo p, d L
  have hf_eq : f = c • (1 : (Fin 2 → ZMod p) → ℝ) +
      (∑ L ∈ linesDimTwo p, d L • Set.indicator (L : Set (Fin 2 → ZMod p)) 1) +
      m • Set.indicator ({0} : Set (Fin 2 → ZMod p)) 1 := by
    ext x; by_cases hx : x = 0
    · subst hx; rw [line_decomp_apply_zero]; dsimp only [m]; ring
    · rw [line_decomp_apply_ne_zero c d m hx,
        hd_val (span_singleton_mem_linesDimTwo hx)
          (Submodule.subset_span (Set.mem_singleton x)) hx]; ring
  refine ⟨c, d, m, Finset.le_inf' hnz f fun x _ ↦ hnn x, hd_nn,
    ⟨Submodule.span (ZMod p) {x₀}, span_singleton_mem_linesDimTwo hx₀_ne, by
      rw [hd_val (span_singleton_mem_linesDimTwo hx₀_ne)
        (Submodule.subset_span (Set.mem_singleton x₀)) hx₀_ne, ← hc_eq_fx₀, sub_self]⟩,
    fun hmax ↦ le_antisymm
      (Finset.le_inf' Finset.univ_nonempty f fun x _ ↦ by
        by_cases hx : x = 0
        · subst hx; rw [hc_eq_fx₀]; exact hmax x₀
        · exact Finset.inf'_le f (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩))
      (by rw [hc_eq_fx₀]; exact Finset.inf'_le f (Finset.mem_univ x₀)),
    hf_eq, ?_⟩
  intro c' d' m' hd'_nn ⟨R', hR'_mem, hd'R'⟩ hf'_eq
  have hc_eq : c' = c := le_antisymm
    (Finset.le_inf' hnz f fun x hx ↦ by
      have hx0 : x ≠ 0 := (Finset.mem_filter.mp hx).2
      have hfx := congrFun hf'_eq x
      rw [line_decomp_apply_ne_zero c' d' m' hx0] at hfx
      linarith [hd'_nn _ (span_singleton_mem_linesDimTwo hx0)])
    (by
      obtain ⟨v', hv'R', hv'0⟩ := exists_ne_zero_mem_line hR'_mem
      have hfv' := congrFun hf'_eq v'
      rw [line_decomp_apply_ne_zero c' d' m' hv'0,
        ((mem_line_iff_eq_span hR'_mem hv'0).mp hv'R').symm, hd'R', add_zero] at hfv'
      have hle : c ≤ f v' := Finset.inf'_le f (Finset.mem_filter.mpr ⟨Finset.mem_univ v', hv'0⟩)
      linarith)
  have hd_eq : ∀ L ∈ linesDimTwo p, d' L = d L := fun L hL ↦ by
    obtain ⟨v, hvL, hv0⟩ := exists_ne_zero_mem_line hL
    have hsp := ((mem_line_iff_eq_span hL hv0).mp hvL).symm
    have h1 := congrFun hf_eq v; have h2 := congrFun hf'_eq v
    rw [line_decomp_apply_ne_zero c d m hv0, hsp] at h1
    rw [line_decomp_apply_ne_zero c' d' m' hv0, hsp, hc_eq] at h2
    linarith
  have hm_eq : m' = m := by
    have h1 := congrFun hf_eq 0; have h2 := congrFun hf'_eq 0
    rw [line_decomp_apply_zero] at h1 h2
    rw [hc_eq, Finset.sum_congr rfl hd_eq] at h2; linarith
  exact ⟨hc_eq, hd_eq, hm_eq⟩

private lemma dual_line_sum_apply_zero {p : ℕ} [Fact p.Prime]
    (d : Submodule (ZMod p) (Fin 2 → ZMod p) → ℝ) :
    (∑ L ∈ linesDimTwo p, ((p : ℝ) * d L) •
      Set.indicator (L.dotOrthogonal : Set (Fin 2 → ZMod p)) (1 : (Fin 2 → ZMod p) → ℝ)) 0 =
      (p : ℝ) * ∑ L ∈ linesDimTwo p, d L := by
  rw [Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun L _ ↦ ?_
  rw [Pi.smul_apply, Set.indicator_of_mem L.dotOrthogonal.zero_mem, Pi.one_apply, smul_eq_mul,
    mul_one]

private lemma dual_line_sum_eq_realDftRe {p : ℕ} [Fact p.Prime]
    {d : Submodule (ZMod p) (Fin 2 → ZMod p) → ℝ} (hsum : ∑ L ∈ linesDimTwo p, d L = 1) :
    (fun t ↦ AddChar.realDftRe
      (∑ L ∈ linesDimTwo p, d L • Set.indicator (L : Set (Fin 2 → ZMod p)) 1)
      (ZMod.stdAddCharVec t)) =
      ∑ L ∈ linesDimTwo p, ((p : ℝ) * d L) •
        Set.indicator (L.dotOrthogonal : Set (Fin 2 → ZMod p)) 1 := by
  have hdft := realDftRe_line_decomp_dimTwo 0 d 0
  rw [show (0 : ℝ) • (1 : (Fin 2 → ZMod p) → ℝ) +
      (∑ L ∈ linesDimTwo p, d L • Set.indicator (L : Set (Fin 2 → ZMod p)) 1) +
      (0 : ℝ) • Set.indicator ({0} : Set (Fin 2 → ZMod p)) 1 =
      ∑ L ∈ linesDimTwo p, d L • Set.indicator (L : Set (Fin 2 → ZMod p)) 1 by simp] at hdft
  ext t; by_cases ht : t = 0
  · subst ht; rw [hdft.1, dual_line_sum_apply_zero, hsum]; ring
  · rw [hdft.2 t ht, add_zero, Finset.sum_apply,
      Finset.sum_eq_single ((Submodule.span (ZMod p) {t}).dotOrthogonal)]
    · have hmem : t ∈ ((Submodule.span (ZMod p) {t}).dotOrthogonal.dotOrthogonal :
          Set (Fin 2 → ZMod p)) := by
        rw [Submodule.zmod_dotOrthogonal_dotOrthogonal]
        exact Submodule.subset_span (Set.mem_singleton t)
      rw [Pi.smul_apply, Set.indicator_of_mem hmem, Pi.one_apply, smul_eq_mul, mul_one]
    · intro L hL hne
      rw [Pi.smul_apply, Set.indicator_of_notMem (mt (mem_dotOrthogonal_line_iff hL ht).mp hne),
        smul_zero]
    · exact fun hnot ↦
        absurd (dotOrthogonal_mem_linesDimTwo (span_singleton_mem_linesDimTwo ht)) hnot

private lemma dimTwo_single_side_dichotomy {p : ℕ} [Fact p.Prime]
    {f h fHat hHat : (Fin 2 → ZMod p) → ℝ} (hq : IsComplementaryQuadruple f h fHat hHat) :
    (f = Set.indicator ({0} : Set (Fin 2 → ZMod p)) 1 ∧ h = 1 ∧ fHat = 1 ∧
      hHat = ((p : ℝ) ^ 2) • Set.indicator ({0} : Set (Fin 2 → ZMod p)) 1) ∨
    (f = 1 ∧ h = Set.indicator ({0} : Set (Fin 2 → ZMod p)) 1 ∧
      fHat = ((p : ℝ) ^ 2) • Set.indicator ({0} : Set (Fin 2 → ZMod p)) 1 ∧ hHat = 1) ∨
    (∃ d : Submodule (ZMod p) (Fin 2 → ZMod p) → ℝ,
      (∀ L ∈ linesDimTwo p, 0 ≤ d L) ∧ (∑ L ∈ linesDimTwo p, d L = 1) ∧
      f = (∑ L ∈ linesDimTwo p, d L • Set.indicator (L : Set (Fin 2 → ZMod p)) 1) ∧
      fHat = (∑ L ∈ linesDimTwo p, ((p : ℝ) * d L) •
        Set.indicator (L.dotOrthogonal : Set (Fin 2 → ZMod p)) 1) ∧ fHat 0 = (p : ℝ)) := by
  obtain ⟨c, d, m, hc_nn, hd_nn, ⟨R, hR_mem, hdR⟩, _, hf_eq, _⟩ :=
    rayType_dimTwo_decomposition hq.isRayType_left hq.nonneg_left
  have hdft := realDftRe_line_decomp_dimTwo c d m
  rw [← hf_eq] at hdft
  rcases lt_or_eq_of_le hc_nn with hc_pos | rfl
  · right; left
    refine quadruple_eq_one_and_delta_of_forall_ne_zero hq fun x ↦ ?_
    by_cases hx : x = 0
    · subst hx; rw [hq.apply_zero_left]; exact one_ne_zero
    · have hfx := congrFun hf_eq x; rw [line_decomp_apply_ne_zero c d m hx] at hfx
      linarith [hd_nn _ (span_singleton_mem_linesDimTwo hx)]
  · rcases lt_trichotomy m 0 with hm_neg | rfl | hm_pos
    · exfalso
      obtain ⟨t₀, ht₀_mem, ht₀_ne⟩ := exists_ne_zero_mem_line (dotOrthogonal_mem_linesDimTwo hR_mem)
      have hft₀ : fHat t₀ = (p : ℝ) * d R + m := by
        rw [hq.dft_left_eq]; dsimp only
        rw [hdft.2 t₀ ht₀_ne, ((mem_dotOrthogonal_line_iff hR_mem ht₀_ne).mp ht₀_mem).symm]
      rw [hdR, mul_zero, zero_add] at hft₀
      linarith [hq.nonneg_dft_left t₀]
    · right; right
      have hf_lines : f = ∑ L ∈ linesDimTwo p,
          d L • Set.indicator (L : Set (Fin 2 → ZMod p)) 1 := by simpa using hf_eq
      have hsum_d : ∑ L ∈ linesDimTwo p, d L = 1 := by
        have h0 := hq.apply_zero_left; rwa [hf_lines, sum_line_indicators_apply_zero] at h0
      refine ⟨d, hd_nn, hsum_d, hf_lines,
        (by rw [hq.dft_left_eq, hf_lines]; exact dual_line_sum_eq_realDftRe hsum_d),
        (by rw [hq.dft_left_eq]; dsimp only; rw [hdft.1, hsum_d]; ring)⟩
    · left
      refine quadruple_eq_delta_and_one_of_forall_dft_ne_zero hq fun t ↦ ?_
      by_cases ht : t = 0
      · subst ht; exact ne_of_gt hq.dft_zero_left_pos
      · have hft : fHat t = (p : ℝ) * d ((Submodule.span (ZMod p) {t}).dotOrthogonal) + m := by
          rw [hq.dft_left_eq]; exact hdft.2 t ht
        linarith [mul_nonneg (Nat.cast_nonneg p)
          (hd_nn _ (dotOrthogonal_mem_linesDimTwo (span_singleton_mem_linesDimTwo ht)))]

/-- Classification of complementary 4-tuples on $(\mathbb{Z}/p\mathbb{Z})^2$: every complementary
4-tuple is either $(\delta_0, 1, 1, p^2\delta_0)$, $(1, \delta_0, p^2\delta_0, 1)$, or a pair of
convex combinations of line indicators with disjoint line supports. -/
theorem isComplementaryQuadruple_dimTwo_classification {p : ℕ} [Fact p.Prime]
    {f h fHat hHat : (Fin 2 → ZMod p) → ℝ} (hq : IsComplementaryQuadruple f h fHat hHat) :
    (f = Set.indicator ({0} : Set (Fin 2 → ZMod p)) 1 ∧ h = 1 ∧ fHat = 1 ∧
      hHat = ((p : ℝ) ^ 2) • Set.indicator ({0} : Set (Fin 2 → ZMod p)) 1) ∨
    (f = 1 ∧ h = Set.indicator ({0} : Set (Fin 2 → ZMod p)) 1 ∧
      fHat = ((p : ℝ) ^ 2) • Set.indicator ({0} : Set (Fin 2 → ZMod p)) 1 ∧ hHat = 1) ∨
    (∃ d e : Submodule (ZMod p) (Fin 2 → ZMod p) → ℝ,
      (∀ L ∈ linesDimTwo p, 0 ≤ d L) ∧ (∀ L ∈ linesDimTwo p, 0 ≤ e L) ∧
      (∑ L ∈ linesDimTwo p, d L = 1) ∧ (∑ L ∈ linesDimTwo p, e L = 1) ∧
      (∀ L ∈ linesDimTwo p, d L * e L = 0) ∧
      f = (∑ L ∈ linesDimTwo p, d L • Set.indicator (L : Set (Fin 2 → ZMod p)) 1) ∧
      h = (∑ L ∈ linesDimTwo p, e L • Set.indicator (L : Set (Fin 2 → ZMod p)) 1) ∧
      fHat = (∑ L ∈ linesDimTwo p, ((p : ℝ) * d L) •
        Set.indicator (L.dotOrthogonal : Set (Fin 2 → ZMod p)) 1) ∧
      hHat = (∑ L ∈ linesDimTwo p, ((p : ℝ) * e L) •
        Set.indicator (L.dotOrthogonal : Set (Fin 2 → ZMod p)) 1)) := by
  rcases dimTwo_single_side_dichotomy hq with h1 | h2 | ⟨d, hd_nn, hsum_d, hf_eq, hfHat_eq, hfHat0⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · rcases dimTwo_single_side_dichotomy hq.symm with
      ⟨_, hf1, _, _⟩ | ⟨_, hf_del, _, _⟩ | ⟨e, he_nn, hsum_e, hh_eq, hhHat_eq, _⟩
    · exfalso
      have h1 : fHat 0 = (p : ℝ) ^ 2 := by
        rw [hq.dft_left_eq, hf1]; simpa using realDftRe_const_one_stdAddCharVec (0 : Fin 2 → ZMod p)
      have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
      nlinarith
    · exfalso
      have h1 : fHat 0 = 1 := by
        rw [hq.dft_left_eq, hf_del]; exact realDftRe_delta_stdAddCharVec (0 : Fin 2 → ZMod p)
      have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
      linarith
    · right; right
      refine ⟨d, e, hd_nn, he_nn, hsum_d, hsum_e, fun L hL ↦ ?_, hf_eq, hh_eq, hfHat_eq, hhHat_eq⟩
      obtain ⟨v, hvL, hv0⟩ := exists_ne_zero_mem_line hL
      have hsp := ((mem_line_iff_eq_span hL hv0).mp hvL).symm
      rw [← show f v = d L by rw [hf_eq, sum_line_indicators_apply_ne_zero d hv0, hsp],
        ← show h v = e L by rw [hh_eq, sum_line_indicators_apply_ne_zero e hv0, hsp]]
      by_contra hmul
      rcases mul_ne_zero_iff.mp hmul with ⟨hfnz, hhnz⟩
      have hmem : v ∈ Function.support f ∩ Function.support h := ⟨hfnz, hhnz⟩
      rw [hq.support_inter, Set.mem_singleton_iff] at hmem; exact hv0 hmem

private lemma isComplementaryQuadruple_of_line_sums {p : ℕ} [Fact p.Prime]
    {d e : Submodule (ZMod p) (Fin 2 → ZMod p) → ℝ}
    (hd_nn : ∀ L ∈ linesDimTwo p, 0 ≤ d L) (he_nn : ∀ L ∈ linesDimTwo p, 0 ≤ e L)
    (hsum_d : ∑ L ∈ linesDimTwo p, d L = 1) (hsum_e : ∑ L ∈ linesDimTwo p, e L = 1)
    (hdisj : ∀ L ∈ linesDimTwo p, d L * e L = 0) :
    IsComplementaryQuadruple
      (∑ L ∈ linesDimTwo p, d L • Set.indicator (L : Set (Fin 2 → ZMod p)) 1)
      (∑ L ∈ linesDimTwo p, e L • Set.indicator (L : Set (Fin 2 → ZMod p)) 1)
      (∑ L ∈ linesDimTwo p, ((p : ℝ) * d L) •
        Set.indicator (L.dotOrthogonal : Set (Fin 2 → ZMod p)) 1)
      (∑ L ∈ linesDimTwo p, ((p : ℝ) * e L) •
        Set.indicator (L.dotOrthogonal : Set (Fin 2 → ZMod p)) 1) := by
  classical
  let mk (w : Submodule (ZMod p) (Fin 2 → ZMod p) → ℝ) : (Fin 2 → ZMod p) → ℝ :=
    ∑ L ∈ linesDimTwo p, w L • Set.indicator (L : Set (Fin 2 → ZMod p)) 1
  have hray (w) : IsRayType (mk w) :=
    IsRayType.sum (linesDimTwo p) fun L _ ↦ (isRayType_indicator_submodule L).smul (w L)
  have hnn_mk {w} (hw : ∀ L ∈ linesDimTwo p, 0 ≤ w L) (x) : 0 ≤ mk w x := by
    dsimp only [mk]; rw [Finset.sum_apply]
    exact Finset.sum_nonneg fun L hL ↦ mul_nonneg (hw L hL)
      (by by_cases hx : x ∈ (L : Set _) <;> simp [hx])
  have hdft_nn {w} (hw : ∀ L ∈ linesDimTwo p, 0 ≤ w L) (hsw : ∑ L ∈ linesDimTwo p, w L = 1)
      (γ : AddChar (Fin 2 → ZMod p) ℂ) :
      (AddChar.realDft (mk w) γ).im = 0 ∧ 0 ≤ (AddChar.realDft (mk w) γ).re := by
    refine ⟨AddChar.im_realDft_eq_zero_of_even (hray w).even γ, ?_⟩
    obtain ⟨t, rfl⟩ := (ZMod.stdAddCharVecEquiv p 2).surjective γ
    rw [ZMod.stdAddCharVecEquiv_apply, ← AddChar.realDftRe_apply]
    change 0 ≤ (fun s ↦ AddChar.realDftRe (mk w) (ZMod.stdAddCharVec s)) t
    rw [dual_line_sum_eq_realDftRe hsw, Finset.sum_apply]
    exact Finset.sum_nonneg fun L hL ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg p) (hw L hL))
      (by by_cases ht : t ∈ (L.dotOrthogonal : Set _) <;> simp [ht])
  have hconv : AddChar.realConv (mk d) (mk e) = 1 := by
    apply AddChar.realDft_injective; ext γ
    obtain ⟨t, rfl⟩ := (ZMod.stdAddCharVecEquiv p 2).surjective γ
    rw [ZMod.stdAddCharVecEquiv_apply, AddChar.realDft_realConv_apply, AddChar.realDft_const_one,
      AddChar.realDft_eq_ofReal_realDftRe_of_even (hray d).even,
      AddChar.realDft_eq_ofReal_realDftRe_of_even (hray e).even]
    simp only [stdAddCharVec_eq_zero_iff]
    have hdft_mk (w) :
        (AddChar.realDftRe (mk w) (ZMod.stdAddCharVec 0) = (p : ℝ) * ∑ L ∈ linesDimTwo p, w L) ∧
        (∀ s ≠ 0, AddChar.realDftRe (mk w) (ZMod.stdAddCharVec s) =
          (p : ℝ) * w ((Submodule.span (ZMod p) {s}).dotOrthogonal)) := by
      have h := realDftRe_line_decomp_dimTwo 0 w 0
      rw [show (0 : ℝ) • (1 : (Fin 2 → ZMod p) → ℝ) + mk w +
          (0 : ℝ) • Set.indicator ({0} : Set (Fin 2 → ZMod p)) 1 = mk w by simp] at h
      exact ⟨by rw [h.1]; ring, fun s hs ↦ by rw [h.2 s hs, add_zero]⟩
    by_cases ht : t = 0
    · subst ht
      simp only [↓reduceIte, ← Complex.ofReal_natCast, card_zmod_vec_real, ← Complex.ofReal_mul]
      exact congrArg Complex.ofReal (by rw [(hdft_mk d).1, (hdft_mk e).1, hsum_d, hsum_e]; ring)
    · simp only [ht, ↓reduceIte, ← Complex.ofReal_mul, Complex.ofReal_eq_zero,
        (hdft_mk d).2 t ht, (hdft_mk e).2 t ht]
      have hmem := dotOrthogonal_mem_linesDimTwo (span_singleton_mem_linesDimTwo ht)
      linear_combination (p : ℝ) ^ 2 * hdisj _ hmem
  have hfp : AddChar.IsFunctionalPdTiling (mk d) (mk e) := by
    rw [AddChar.isFunctionalPdTiling_iff]
    exact ⟨hnn_mk hd_nn, hnn_mk he_nn, (sum_line_indicators_apply_zero d).trans hsum_d,
      (sum_line_indicators_apply_zero e).trans hsum_e, hconv, hdft_nn hd_nn hsum_d,
      hdft_nn he_nn hsum_e⟩
  have hq := isComplementaryQuadruple_of_isFunctionalPdTiling (hray d) (hray e) hfp
  rwa [dual_line_sum_eq_realDftRe hsum_d, dual_line_sum_eq_realDftRe hsum_e] at hq

/-- Complete characterization of complementary 4-tuples on $(\mathbb{Z}/p\mathbb{Z})^2$. -/
theorem isComplementaryQuadruple_dimTwo_iff {p : ℕ} [Fact p.Prime]
    (f h fHat hHat : (Fin 2 → ZMod p) → ℝ) :
    IsComplementaryQuadruple f h fHat hHat ↔
      (f = Set.indicator ({0} : Set (Fin 2 → ZMod p)) 1 ∧ h = 1 ∧ fHat = 1 ∧
        hHat = ((p : ℝ) ^ 2) • Set.indicator ({0} : Set (Fin 2 → ZMod p)) 1) ∨
      (f = 1 ∧ h = Set.indicator ({0} : Set (Fin 2 → ZMod p)) 1 ∧
        fHat = ((p : ℝ) ^ 2) • Set.indicator ({0} : Set (Fin 2 → ZMod p)) 1 ∧ hHat = 1) ∨
      (∃ d e : Submodule (ZMod p) (Fin 2 → ZMod p) → ℝ,
        (∀ L ∈ linesDimTwo p, 0 ≤ d L) ∧ (∀ L ∈ linesDimTwo p, 0 ≤ e L) ∧
        (∑ L ∈ linesDimTwo p, d L = 1) ∧ (∑ L ∈ linesDimTwo p, e L = 1) ∧
        (∀ L ∈ linesDimTwo p, d L * e L = 0) ∧
        f = (∑ L ∈ linesDimTwo p, d L • Set.indicator (L : Set (Fin 2 → ZMod p)) 1) ∧
        h = (∑ L ∈ linesDimTwo p, e L • Set.indicator (L : Set (Fin 2 → ZMod p)) 1) ∧
        fHat = (∑ L ∈ linesDimTwo p, ((p : ℝ) * d L) •
          Set.indicator (L.dotOrthogonal : Set (Fin 2 → ZMod p)) 1) ∧
        hHat = (∑ L ∈ linesDimTwo p, ((p : ℝ) * e L) •
          Set.indicator (L.dotOrthogonal : Set (Fin 2 → ZMod p)) 1)) := by
  refine ⟨isComplementaryQuadruple_dimTwo_classification, ?_⟩
  rintro (⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨d, e, hd_nn, he_nn, hsum_d, hsum_e, hdisj, rfl, rfl, rfl, rfl⟩)
  · exact isComplementaryQuadruple_delta_one (p := p) (d := 2)
  · exact (isComplementaryQuadruple_delta_one (p := p) (d := 2)).symm
  · exact isComplementaryQuadruple_of_line_sums hd_nn he_nn hsum_d hsum_e hdisj

/-- For every prime $p$, $(\mathbb{Z}/p\mathbb{Z})^2$ (`Fin 2 → ZMod p`) is pd-flat. -/
theorem isPdFlat_zmod_two (p : ℕ) [Fact p.Prime] : AddCommGroup.IsPdFlat (Fin 2 → ZMod p) := by
  classical
  rw [AddCommGroup.isPdFlat_iff]
  intro A hA_tile
  obtain ⟨h₁, hA⟩ := (Finset.isWeakPdTile_iff A).mp hA_tile
  have hq := isComplementaryQuadruple_aveLeft_aveRight hA
  have hdft0 := (isComplementaryQuadruple_aveLeft_aveRight_dft_zero hA).1
  rcases isComplementaryQuadruple_dimTwo_classification hq with
    ⟨hf, _, _, _⟩ | ⟨hf, _, _, _⟩ | ⟨d, e, _, _, hsum_d, hsum_e, hdisj, hf_eq, _, hfHat_eq, _⟩
  · exact isAddTile_of_aveLeft_eq_delta hA.nonempty hf
  · exact isAddTile_of_aveLeft_eq_one hA.nonempty hf
  · obtain ⟨R, hR_mem, heR_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (by rw [hsum_e]; exact one_ne_zero)
    have hdR : d R = 0 := (mul_eq_zero.mp (hdisj R hR_mem)).resolve_right heR_ne
    have hA_card : A.card = p := by
      have hfHat0 := congrFun hfHat_eq 0
      rw [hdft0, dual_line_sum_apply_zero, hsum_d, mul_one] at hfHat0
      exact_mod_cast hfHat0
    let B : Finset (Fin 2 → ZMod p) := Finset.univ.filter (· ∈ R)
    have hB_card : B.card = p := by
      have h1 : B.card = Fintype.card R := (Fintype.card_of_subtype B fun _ ↦ by simp [B]).symm
      rw [h1, ← Nat.card_eq_fintype_card, Submodule.card_submodule_eq_pow_finrank,
        (mem_linesDimTwo_iff R).mp hR_mem, pow_one]
    have hcard_mul : A.card * B.card = Fintype.card (Fin 2 → ZMod p) := by
      rw [hA_card, hB_card, Fintype.card_fun, ZMod.card, Fintype.card_fin, sq]
    refine (Finset.isAddTile_iff A).mpr ⟨B,
      isAddTiling_of_card_mul_card_of_add_inj hcard_mul fun a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ heq ↦ ?_⟩
    by_contra hne
    have hdiff_ne : a₁ - a₂ ≠ 0 := sub_ne_zero.mpr hne
    have hdiff_R : a₁ - a₂ ∈ R := by
      have hsub : a₁ - a₂ = b₂ - b₁ := by
        calc a₁ - a₂ = (a₁ + b₁) - (a₂ + b₁) := by abel
          _ = (a₂ + b₂) - (a₂ + b₁) := by rw [heq]
          _ = b₂ - b₁ := by abel
      rw [hsub]; exact R.sub_mem (Finset.mem_filter.mp hb₂).2 (Finset.mem_filter.mp hb₁).2
    have hf_diff_zero : aveLeft p A (a₁ - a₂) = 0 := by
      rw [hf_eq, sum_line_indicators_apply_ne_zero d hdiff_ne,
        ((mem_line_iff_eq_span hR_mem hdiff_ne).mp hdiff_R).symm, hdR]
    exact sub_subset_support_aveLeft A
      (Set.mem_sub.mpr ⟨a₁, Finset.mem_coe.mpr ha₁, a₂, Finset.mem_coe.mpr ha₂, rfl⟩) hf_diff_zero

/-- For every prime $p$, $(\mathbb{Z}/p\mathbb{Z})^2$ satisfies the "spectral $\to$ tile" direction
of Fuglede's conjecture. -/
theorem isSpectralToTileGroup_zmod_two (p : ℕ) [Fact p.Prime] :
    IsSpectralToTileGroup (Fin 2 → ZMod p) :=
  isSpectralToTileGroup_of_isPdFlat (isPdFlat_zmod_two p)

end DimTwo

/-! ### Dimension $d \ge 4$: Odd-Prime Non-Flatness and the $p = 2, d = 4$ Counterexample -/

section DimFourAndErratum

/-- Repaired non-flatness part of Proposition `zp`: for every odd prime $p \ne 2$ and every
$d \ge 4$, $(\mathbb{Z}/p\mathbb{Z})^d$ is not pd-flat. -/
theorem not_isPdFlat_zmod_of_four_le {p d : ℕ} [Fact p.Prime] (hp : p ≠ 2) (hd : 4 ≤ d) :
    ¬ AddCommGroup.IsPdFlat (Fin d → ZMod p) :=
  AddCommGroup.not_isPdFlat_zmod_pow hp hd

private lemma isAddTile_of_addSubgroup {G : Type*} [AddCommGroup G] [Fintype G]
    (H : AddSubgroup G) [DecidablePred (· ∈ H)] :
    (Finset.univ.filter (· ∈ H)).IsAddTile := by
  classical
  let A : Finset G := Finset.univ.filter (· ∈ H)
  let B : Finset G := Finset.univ.image (fun q : G ⧸ H ↦ Quotient.out q)
  have hB_inj : Function.Injective (fun q : G ⧸ H ↦ Quotient.out q) := fun q₁ q₂ hq ↦ by
    have hq' : Quotient.out q₁ = Quotient.out q₂ := hq
    rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂, hq']
  have hcard_mul : A.card * B.card = Fintype.card G := by
    have hA : A.card = Nat.card H := by
      rw [Nat.card_eq_fintype_card]; exact (Fintype.card_of_subtype A fun _ ↦ by simp [A]).symm
    have hB : B.card = Nat.card (G ⧸ H) := by
      rw [Finset.card_image_of_injective _ hB_inj, Finset.card_univ, Nat.card_eq_fintype_card]
    rw [hA, hB, mul_comm, ← Nat.card_eq_fintype_card]
    exact (AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup H).symm
  refine (Finset.isAddTile_iff A).mpr ⟨B,
    isAddTiling_of_card_mul_card_of_add_inj hcard_mul fun a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ heq ↦ ?_⟩
  obtain ⟨q₁, _, rfl⟩ := Finset.mem_image.mp hb₁
  obtain ⟨q₂, _, rfl⟩ := Finset.mem_image.mp hb₂
  have hq_eq : q₁ = q₂ := by
    rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂]
    change (QuotientAddGroup.mk (Quotient.out q₁) : G ⧸ H) = QuotientAddGroup.mk (Quotient.out q₂)
    rw [QuotientAddGroup.eq, show -Quotient.out q₁ + Quotient.out q₂ = a₁ - a₂ from by
      calc -Quotient.out q₁ + Quotient.out q₂
          = (a₂ + Quotient.out q₂) - (a₂ + Quotient.out q₁) := by abel
        _ = (a₁ + Quotient.out q₁) - (a₂ + Quotient.out q₁) := by rw [heq]
        _ = a₁ - a₂ := by abel]
    exact H.sub_mem (Finset.mem_filter.mp ha₁).2 (Finset.mem_filter.mp ha₂).2
  rw [hq_eq] at heq; exact add_right_cancel heq

private lemma isWeakPdTiling_image_addEquiv {G H : Type*} [AddCommGroup G] [Fintype G]
    [AddCommGroup H] [Fintype H] [DecidableEq H] (e : G ≃+ H) {A : Finset G} {h : G → ℝ}
    (hA : A.IsWeakPdTiling h) : (A.image e).IsWeakPdTiling (h ∘ e.symm) := by
  rw [Finset.isWeakPdTiling_iff]
  refine ⟨fun y ↦ hA.nonneg (e.symm y), by simp [hA.apply_zero], ?_, fun γ ↦ ?_⟩
  · ext y
    rw [AddChar.realConv_indicator_left, Finset.sum_image (fun _ _ _ _ heq ↦ e.injective heq),
      Pi.one_apply]
    have hconv := congrFun hA.realConv_eq (e.symm y)
    rw [AddChar.realConv_indicator_left, Pi.one_apply] at hconv
    exact (Finset.sum_congr rfl fun a _ ↦ by simp [map_sub]).trans hconv
  · let χ : AddChar G ℂ :=
      { toFun := fun x ↦ γ (e x)
        map_zero_eq_one' := by rw [map_zero, AddChar.map_zero_eq_one]
        map_add_eq_mul' := fun x₁ x₂ ↦ by rw [map_add, AddChar.map_add_eq_mul] }
    have hdft : AddChar.realDft (h ∘ e.symm) γ = AddChar.realDft h χ := by
      rw [AddChar.realDft_apply, AddChar.realDft_apply]
      exact (Fintype.sum_equiv e.toEquiv (fun x ↦ χ x * (h x : ℂ))
        (fun y ↦ γ y * ((h ∘ e.symm) y : ℂ)) fun x ↦ by simp [χ]).symm
    rw [hdft]; exact ⟨hA.im_realDft_eq_zero χ, hA.re_realDft_nonneg χ⟩

private lemma zmodTwo_eq_zero_or_one (c : ZMod 2) : c = 0 ∨ c = 1 := by revert c; decide

private lemma zmodTwo_vec_add_self (x : Fin 4 → ZMod 2) : x + x = 0 := by
  ext i; change x i + x i = 0
  rcases zmodTwo_eq_zero_or_one (x i) with h | h <;> rw [h] <;> decide

private lemma zmodTwo_vec_sub_eq_add (x y : Fin 4 → ZMod 2) : x - y = x + y := by
  ext i; change x i - y i = x i + y i
  rcases zmodTwo_eq_zero_or_one (x i) with hx | hx <;>
    rcases zmodTwo_eq_zero_or_one (y i) with hy | hy <;> rw [hx, hy] <;> decide

private lemma zmodTwo_card_four : Fintype.card (Fin 4 → ZMod 2) = 16 := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]; norm_num

private lemma zmodTwo_four_not_weakPd_of_card_nine_to_fifteen {A : Finset (Fin 4 → ZMod 2)}
    {h : (Fin 4 → ZMod 2) → ℝ} (hA : A.IsWeakPdTiling h) (hge : 9 ≤ A.card) (hlt : A.card < 16) :
    False := by
  have hzero : ∀ x : Fin 4 → ZMod 2, x ≠ 0 → h x = 0 := fun x hx ↦ by
    have hinter : (A ∩ A.image (· + x)).Nonempty := by
      by_contra hnot; rw [Finset.not_nonempty_iff_eq_empty] at hnot
      have hle : (A ∪ A.image (· + x)).card ≤ Fintype.card (Fin 4 → ZMod 2) := Finset.card_le_univ _
      rw [Finset.card_union_of_disjoint (Finset.disjoint_iff_inter_eq_empty.mpr hnot),
        Finset.card_image_of_injective _ (add_left_injective x), zmodTwo_card_four] at hle; omega
    obtain ⟨a₁, ha₁⟩ := hinter
    rcases Finset.mem_inter.mp ha₁ with ⟨ha₁A, ha₁img⟩
    obtain ⟨a₂, ha₂A, ha₂eq⟩ := Finset.mem_image.mp ha₁img
    exact isWeakPdTiling_apply_eq_zero_of_mem_sub hA hx (Set.mem_sub.mpr
      ⟨a₁, Finset.mem_coe.mpr ha₁A, a₂, Finset.mem_coe.mpr ha₂A, by rw [← ha₂eq]; abel⟩)
  have hmass := hA.card_mul_sum_eq_card
  rw [Finset.sum_eq_single 0 (fun x _ hx ↦ hzero x hx) (fun h0 ↦ absurd (Finset.mem_univ 0) h0),
    hA.apply_zero, mul_one, zmodTwo_card_four] at hmass
  have hcard16 : A.card = 16 := by exact_mod_cast hmass
  omega

private lemma zmodTwo_four_isAddTile_of_card_two {A : Finset (Fin 4 → ZMod 2)} (h0 : 0 ∈ A)
    (hcard : A.card = 2) : A.IsAddTile := by
  classical
  have hce : (A.erase 0).card = 1 := by rw [Finset.card_erase_of_mem h0, hcard]
  obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hce
  have hA_eq : A = {0, v} := by rw [← Finset.insert_erase h0, hv]
  let H : AddSubgroup (Fin 4 → ZMod 2) := (Submodule.span (ZMod 2) {v}).toAddSubgroup
  have hA_filter : A = Finset.univ.filter (· ∈ H) := by
    ext x; rw [hA_eq, Finset.mem_filter]
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, true_and, H,
      Submodule.mem_toAddSubgroup, Submodule.mem_span_singleton]
    refine ⟨?_, fun ⟨c, hc⟩ ↦ ?_⟩
    · rintro (rfl | rfl)
      · exact ⟨0, zero_smul _ _⟩
      · exact ⟨1, one_smul _ _⟩
    · rcases zmodTwo_eq_zero_or_one c with rfl | rfl <;> [left; right] <;> simpa using hc.symm
  rw [hA_filter]; exact isAddTile_of_addSubgroup H

private lemma zmodTwo_four_not_weakPd_of_card_three {A : Finset (Fin 4 → ZMod 2)}
    {h : (Fin 4 → ZMod 2) → ℝ} (hA : A.IsWeakPdTiling h) (h0 : 0 ∈ A) (hcard : A.card = 3) :
    False := by
  obtain ⟨u, v, huv, herase⟩ := Finset.card_eq_two.mp (by rw [Finset.card_erase_of_mem h0, hcard])
  have huA : u ∈ A := Finset.mem_of_mem_erase (by rw [herase]; simp)
  have hvA : v ∈ A := Finset.mem_of_mem_erase (by rw [herase]; simp)
  have hu0 : u ≠ 0 := Finset.ne_of_mem_erase (by rw [herase]; simp)
  have hv0 : v ≠ 0 := Finset.ne_of_mem_erase (by rw [herase]; simp)
  have hconv := congrFun hA.realConv_eq (u + v)
  rw [AddChar.realConv_indicator_left, Pi.one_apply, show A = {0, u, v} by
      rw [← Finset.insert_erase h0, herase],
    Finset.sum_insert (by simp [hu0.symm, hv0.symm]),
    Finset.sum_insert (by simp [huv]), Finset.sum_singleton, sub_zero,
    show u + v - u = v by rw [zmodTwo_vec_sub_eq_add, add_comm u v, add_assoc,
      zmodTwo_vec_add_self, add_zero],
    show u + v - v = u by rw [zmodTwo_vec_sub_eq_add, add_assoc, zmodTwo_vec_add_self, add_zero],
    show h u = 0 by simpa using isWeakPdTiling_apply_sub_eq_zero hA huA h0 hu0,
    show h v = 0 by simpa using isWeakPdTiling_apply_sub_eq_zero hA hvA h0 hv0,
    show h (u + v) = 0 by
      rw [← zmodTwo_vec_sub_eq_add]; exact isWeakPdTiling_apply_sub_eq_zero hA huA hvA huv] at hconv
  linarith

private lemma zmodTwo_four_stdQuad_isAddTile :
    ({0, ![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0]} : Finset (Fin 4 → ZMod 2)).IsAddTile := by
  let A0 : Finset (Fin 4 → ZMod 2) := {0, ![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0]}
  let B0 : Finset (Fin 4 → ZMod 2) := {0, ![1, 1, 1, 0], ![0, 0, 0, 1], ![1, 1, 1, 1]}
  refine (Finset.isAddTile_iff A0).mpr ⟨B0,
    isAddTiling_of_card_mul_card_of_add_inj (by rw [zmodTwo_card_four]; decide) (by decide)⟩

private lemma zmodTwo_four_isAddTile_of_card_four {A : Finset (Fin 4 → ZMod 2)} (h0 : 0 ∈ A)
    (hcard : A.card = 4) : A.IsAddTile := by
  obtain ⟨u, v, w, huv, huw, hvw, herase⟩ :=
    Finset.card_eq_three.mp (by rw [Finset.card_erase_of_mem h0, hcard])
  have hu0 : u ≠ 0 := Finset.ne_of_mem_erase (by rw [herase]; simp)
  have hv0 : v ≠ 0 := Finset.ne_of_mem_erase (by rw [herase]; simp)
  have hw0 : w ≠ 0 := Finset.ne_of_mem_erase (by rw [herase]; simp)
  have hA_eq : A = {0, u, v, w} := by rw [← Finset.insert_erase h0, herase]
  by_cases hw_sum : w = u + v
  · classical
    let H : AddSubgroup (Fin 4 → ZMod 2) := (Submodule.span (ZMod 2) {u, v}).toAddSubgroup
    have hA_filter : A = Finset.univ.filter (· ∈ H) := by
      ext x; rw [hA_eq, hw_sum, Finset.mem_filter]
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_univ, true_and, H,
        Submodule.mem_toAddSubgroup, Submodule.mem_span_pair]
      refine ⟨?_, fun ⟨a, b, hab⟩ ↦ ?_⟩
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨0, 0, by simp⟩
        · exact ⟨1, 0, by simp⟩
        · exact ⟨0, 1, by simp⟩
        · exact ⟨1, 1, by simp⟩
      · rcases zmodTwo_eq_zero_or_one a with rfl | rfl <;>
          rcases zmodTwo_eq_zero_or_one b with rfl | rfl <;> simp [← hab]
    rw [hA_filter]; exact isAddTile_of_addSubgroup H
  · let W : Submodule (ZMod 2) (Fin 4 → ZMod 2) := Submodule.span (ZMod 2) {u, v, w}
    have hW_fr : Module.finrank (ZMod 2) W ≤ 3 := by
      let S : Finset (Fin 4 → ZMod 2) := {u, v, w}
      rw [show W = Submodule.span (ZMod 2) (S : Set (Fin 4 → ZMod 2)) by simp [W, S]]
      exact (finrank_span_le_card _).trans (by
        have hScard : (S : Set (Fin 4 → ZMod 2)).toFinset.card = S.card := by simp
        rw [hScard]; exact Finset.card_le_three)
    obtain ⟨z, hzW⟩ : ∃ z : Fin 4 → ZMod 2, z ∉ W := by
      by_contra! hall
      have htop : W = ⊤ := Submodule.eq_top_iff'.mpr hall
      rw [htop, finrank_top, Module.finrank_fin_fun] at hW_fr; omega
    have hcancel {a b : Fin 4 → ZMod 2} (h : a + b = 0) : a = b := by
      have h1 := congrArg (· + b) h
      rwa [add_assoc, zmodTwo_vec_add_self, add_zero, zero_add] at h1
    have hli : ∀ c₁ c₂ c₃ c₄ : ZMod 2,
        c₁ • u + c₂ • v + c₃ • w + c₄ • z = 0 → c₁ = 0 ∧ c₂ = 0 ∧ c₃ = 0 ∧ c₄ = 0 := by
      intro c₁ c₂ c₃ c₄ hlin
      have hc₄ : c₄ = 0 := by
        rcases zmodTwo_eq_zero_or_one c₄ with rfl | rfl
        · rfl
        · rw [one_smul] at hlin
          exact absurd (hcancel hlin ▸ W.add_mem (W.add_mem
            (W.smul_mem c₁ (Submodule.subset_span (by simp)))
            (W.smul_mem c₂ (Submodule.subset_span (by simp))))
            (W.smul_mem c₃ (Submodule.subset_span (by simp)))) hzW
      subst hc₄; rw [zero_smul, add_zero] at hlin
      rcases zmodTwo_eq_zero_or_one c₁ with rfl | rfl <;>
        rcases zmodTwo_eq_zero_or_one c₂ with rfl | rfl <;>
        rcases zmodTwo_eq_zero_or_one c₃ with rfl | rfl <;>
        simp only [zero_smul, one_smul, zero_add, add_zero] at hlin
      · exact ⟨rfl, rfl, rfl, rfl⟩
      · exact absurd hlin hw0
      · exact absurd hlin hv0
      · exact absurd (hcancel hlin) hvw
      · exact absurd hlin hu0
      · exact absurd (hcancel hlin) huw
      · exact absurd (hcancel hlin) huv
      · exact absurd (hcancel hlin).symm hw_sum
    let eHom : (Fin 4 → ZMod 2) →ₗ[ZMod 2] (Fin 4 → ZMod 2) :=
      { toFun := fun c ↦ c 0 • u + c 1 • v + c 2 • w + c 3 • z
        map_add' := fun c d ↦ by simp only [Pi.add_apply, add_smul]; abel
        map_smul' := fun r c ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul] }
    have he_inj : Function.Injective eHom := by
      rw [injective_iff_map_eq_zero]; intro c hc
      rcases hli (c 0) (c 1) (c 2) (c 3) hc with ⟨h0, h1, h2, h3⟩
      ext i; fin_cases i <;> assumption
    let e : (Fin 4 → ZMod 2) ≃+ (Fin 4 → ZMod 2) :=
      (LinearEquiv.ofBijective eHom
        ((Fintype.bijective_iff_injective_and_card eHom).mpr ⟨he_inj, rfl⟩)).toAddEquiv
    have hA_img : A = ({0, ![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0]} : Finset _).image e := by
      rw [hA_eq]; simp [e, eHom]
    rw [hA_img]; exact (Finset.isAddTile_image_addEquiv e _).mpr zmodTwo_four_stdQuad_isAddTile

private lemma zmodTwo_four_isAddTile_of_card_eight {A : Finset (Fin 4 → ZMod 2)}
    {h : (Fin 4 → ZMod 2) → ℝ} (hA : A.IsWeakPdTiling h) (hcard : A.card = 8) : A.IsAddTile := by
  have hsum : ∑ x : Fin 4 → ZMod 2, h x = 2 := by
    have hmass := hA.card_mul_sum_eq_card
    rw [hcard, zmodTwo_card_four] at hmass; norm_num at hmass; linarith
  obtain ⟨x₀, hx₀0, hhx₀⟩ : ∃ x₀ : Fin 4 → ZMod 2, x₀ ≠ 0 ∧ h x₀ ≠ 0 := by
    by_contra! hall
    have h1 : ∑ x : Fin 4 → ZMod 2, h x = 1 := by
      rw [Finset.sum_eq_single 0 (fun x _ hx ↦ hall x hx)
        (fun h0 ↦ absurd (Finset.mem_univ 0) h0), hA.apply_zero]
    linarith
  let B : Finset (Fin 4 → ZMod 2) := {0, x₀}
  have hcard_mul : A.card * B.card = Fintype.card (Fin 4 → ZMod 2) := by
    rw [hcard, Finset.card_pair hx₀0.symm, zmodTwo_card_four]
  refine (Finset.isAddTile_iff A).mpr ⟨B,
    isAddTiling_of_card_mul_card_of_add_inj hcard_mul fun a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ heq ↦ ?_⟩
  simp only [B, Finset.mem_insert, Finset.mem_singleton] at hb₁ hb₂
  rcases hb₁ with rfl | hb₁x <;> rcases hb₂ with rfl | hb₂x
  · simpa using heq
  · rw [hb₂x] at heq
    exact absurd (isWeakPdTiling_apply_eq_zero_of_mem_sub hA hx₀0 (Set.mem_sub.mpr
      ⟨a₁, Finset.mem_coe.mpr ha₁, a₂, Finset.mem_coe.mpr ha₂, by
        calc a₁ - a₂ = (a₁ + 0) - a₂ := by abel
          _ = (a₂ + x₀) - a₂ := by rw [heq]
          _ = x₀ := by abel⟩)) hhx₀
  · rw [hb₁x] at heq
    exact absurd (isWeakPdTiling_apply_eq_zero_of_mem_sub hA hx₀0 (Set.mem_sub.mpr
      ⟨a₂, Finset.mem_coe.mpr ha₂, a₁, Finset.mem_coe.mpr ha₁, by
        calc a₂ - a₁ = (a₂ + 0) - a₁ := by abel
          _ = (a₁ + x₀) - a₁ := by rw [← heq]
          _ = x₀ := by abel⟩)) hhx₀
  · rw [hb₁x, hb₂x] at heq; exact add_right_cancel heq

private lemma zmodTwo_four_not_weakPd_of_subset_proper_submodule {A : Finset (Fin 4 → ZMod 2)}
    {h : (Fin 4 → ZMod 2) → ℝ} (hA : A.IsWeakPdTiling h)
    (W : Submodule (ZMod 2) (Fin 4 → ZMod 2)) (hW_top : W ≠ ⊤)
    (hAW : ∀ a ∈ A, a ∈ W) (hge : 5 ≤ A.card) (hle : A.card ≤ 7) : False := by
  classical
  have hfr_le : Module.finrank (ZMod 2) W ≤ 3 := by
    have hlt := Submodule.finrank_lt hW_top; rw [Module.finrank_fin_fun] at hlt; omega
  let Wf : Finset (Fin 4 → ZMod 2) := Finset.univ.filter (· ∈ W)
  have hWf_pow : Wf.card = 2 ^ Module.finrank (ZMod 2) W := by
    rw [← Submodule.card_submodule_eq_pow_finrank, Nat.card_eq_fintype_card]
    exact (Fintype.card_of_subtype Wf fun _ ↦ by simp [Wf]).symm
  have hWf_card : Wf.card ≤ 8 := by rw [hWf_pow]; exact Nat.pow_le_pow_right (by omega) hfr_le
  have hzero_W : ∀ w ∈ Wf, w ≠ 0 → h w = 0 := fun w hw hw0 ↦ by
    have hinter : (A ∩ A.image (· + w)).Nonempty := by
      by_contra hnot; rw [Finset.not_nonempty_iff_eq_empty] at hnot
      have hsub_Wf : A ∪ A.image (· + w) ⊆ Wf := fun x hx ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ x, by
          rcases Finset.mem_union.mp hx with hxA | hximg
          · exact hAW x hxA
          · obtain ⟨a, haA, rfl⟩ := Finset.mem_image.mp hximg
            exact W.add_mem (hAW a haA) (Finset.mem_filter.mp hw).2⟩
      have hle_c := Finset.card_le_card hsub_Wf
      rw [Finset.card_union_of_disjoint (Finset.disjoint_iff_inter_eq_empty.mpr hnot),
        Finset.card_image_of_injective _ (add_left_injective w)] at hle_c; omega
    obtain ⟨a₁, ha₁⟩ := hinter
    rcases Finset.mem_inter.mp ha₁ with ⟨ha₁A, ha₁img⟩
    obtain ⟨a₂, ha₂A, ha₂eq⟩ := Finset.mem_image.mp ha₁img
    exact isWeakPdTiling_apply_eq_zero_of_mem_sub hA hw0 (Set.mem_sub.mpr
      ⟨a₁, Finset.mem_coe.mpr ha₁A, a₂, Finset.mem_coe.mpr ha₂A, by rw [← ha₂eq]; abel⟩)
  have hsum_W : ∑ w ∈ Wf, h w = 1 := by
    have h0Wf : (0 : Fin 4 → ZMod 2) ∈ Wf := Finset.mem_filter.mpr ⟨Finset.mem_univ 0, W.zero_mem⟩
    rw [Finset.sum_eq_single 0 hzero_W (fun hn ↦ absurd h0Wf hn), hA.apply_zero]
  have hconv_sum : ∑ w ∈ Wf, ∑ a ∈ A, h (w - a) = (Wf.card : ℝ) := by
    have hterm : ∀ w ∈ Wf, ∑ a ∈ A, h (w - a) = 1 := fun w _ ↦ by
      have hc := congrFun hA.realConv_eq w
      rwa [AddChar.realConv_indicator_left, Pi.one_apply] at hc
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun a ha ↦ Finset.sum_nbij' (fun w ↦ w - a)
      (fun y ↦ y + a)
      (fun w hw ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        W.sub_mem (Finset.mem_filter.mp hw).2 (hAW a ha)⟩)
      (fun y hy ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        W.add_mem (Finset.mem_filter.mp hy).2 (hAW a ha)⟩)
      (fun _ _ ↦ by abel) (fun _ _ ↦ by abel) (fun _ _ ↦ rfl),
    Finset.sum_const, nsmul_eq_mul, hsum_W, mul_one] at hconv_sum
  have hcard_eq : A.card = 2 ^ Module.finrank (ZMod 2) W := by
    rw [← hWf_pow]; exact_mod_cast hconv_sum
  have hfr_cases : Module.finrank (ZMod 2) W = 0 ∨ Module.finrank (ZMod 2) W = 1 ∨
      Module.finrank (ZMod 2) W = 2 ∨ Module.finrank (ZMod 2) W = 3 := by omega
  rcases hfr_cases with hf | hf | hf | hf <;> rw [hf] at hcard_eq <;> omega

private def stdBasisZeroFinset : Finset (Fin 4 → ZMod 2) :=
  {0, ![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]}

private lemma zmodTwo_four_not_weakPd_stdBasisZero {h : (Fin 4 → ZMod 2) → ℝ}
    (hA : stdBasisZeroFinset.IsWeakPdTiling h) : False := by
  have hsum_S0 (g : (Fin 4 → ZMod 2) → ℝ) : ∑ a ∈ stdBasisZeroFinset, g a =
      g 0 + g ![1, 0, 0, 0] + g ![0, 1, 0, 0] + g ![0, 0, 1, 0] + g ![0, 0, 0, 1] := by
    dsimp only [stdBasisZeroFinset]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]; ring
  have hzero (y : Fin 4 → ZMod 2)
      (hy : y ≠ 0 ∧ ∃ a ∈ stdBasisZeroFinset, ∃ b ∈ stdBasisZeroFinset, a - b = y) : h y = 0 := by
    rcases hy with ⟨hy0, a, ha, b, hb, rfl⟩
    exact isWeakPdTiling_apply_sub_eq_zero hA ha hb (sub_ne_zero.mp hy0)
  have hconv_eval (x y0 y1 y2 y3 y4 : Fin 4 → ZMod 2) (h0 : x - 0 = y0)
      (h1 : x - ![1, 0, 0, 0] = y1) (h2 : x - ![0, 1, 0, 0] = y2)
      (h3 : x - ![0, 0, 1, 0] = y3) (h4 : x - ![0, 0, 0, 1] = y4) :
      h y0 + h y1 + h y2 + h y3 + h y4 = 1 := by
    have hc := congrFun hA.realConv_eq x
    rwa [AddChar.realConv_indicator_left, Pi.one_apply, hsum_S0, h0, h1, h2, h3, h4] at hc
  have hz1 : h ![1, 0, 0, 0] = 0 := hzero _ (by decide)
  have hz2 : h ![0, 1, 0, 0] = 0 := hzero _ (by decide)
  have hz3 : h ![0, 0, 1, 0] = 0 := hzero _ (by decide)
  have hz4 : h ![0, 0, 0, 1] = 0 := hzero _ (by decide)
  have hz12 : h ![1, 1, 0, 0] = 0 := hzero _ (by decide)
  have hz13 : h ![1, 0, 1, 0] = 0 := hzero _ (by decide)
  have hz14 : h ![1, 0, 0, 1] = 0 := hzero _ (by decide)
  have hz23 : h ![0, 1, 1, 0] = 0 := hzero _ (by decide)
  have hz24 : h ![0, 1, 0, 1] = 0 := hzero _ (by decide)
  have hz34 : h ![0, 0, 1, 1] = 0 := hzero _ (by decide)
  have he12 := hconv_eval ![1, 1, 0, 0] ![1, 1, 0, 0] ![0, 1, 0, 0] ![1, 0, 0, 0]
    ![1, 1, 1, 0] ![1, 1, 0, 1] (by decide) (by decide) (by decide) (by decide) (by decide)
  have he13 := hconv_eval ![1, 0, 1, 0] ![1, 0, 1, 0] ![0, 0, 1, 0] ![1, 1, 1, 0]
    ![1, 0, 0, 0] ![1, 0, 1, 1] (by decide) (by decide) (by decide) (by decide) (by decide)
  have he14 := hconv_eval ![1, 0, 0, 1] ![1, 0, 0, 1] ![0, 0, 0, 1] ![1, 1, 0, 1]
    ![1, 0, 1, 1] ![1, 0, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide)
  have he23 := hconv_eval ![0, 1, 1, 0] ![0, 1, 1, 0] ![1, 1, 1, 0] ![0, 0, 1, 0]
    ![0, 1, 0, 0] ![0, 1, 1, 1] (by decide) (by decide) (by decide) (by decide) (by decide)
  have he24 := hconv_eval ![0, 1, 0, 1] ![0, 1, 0, 1] ![1, 1, 0, 1] ![0, 0, 0, 1]
    ![0, 1, 1, 1] ![0, 1, 0, 0] (by decide) (by decide) (by decide) (by decide) (by decide)
  have he34 := hconv_eval ![0, 0, 1, 1] ![0, 0, 1, 1] ![1, 0, 1, 1] ![0, 1, 1, 1]
    ![0, 0, 0, 1] ![0, 0, 1, 0] (by decide) (by decide) (by decide) (by decide) (by decide)
  have he4 := hconv_eval ![1, 1, 1, 1] ![1, 1, 1, 1] ![0, 1, 1, 1] ![1, 0, 1, 1]
    ![1, 1, 0, 1] ![1, 1, 1, 0] (by decide) (by decide) (by decide) (by decide) (by decide)
  linarith [hA.nonneg ![1, 1, 1, 1]]

private lemma zmodTwo_four_ext_cover (k : ℕ) (hk : k = 1 ∨ k = 2) :
    ∀ E ∈ (Finset.univ \ stdBasisZeroFinset).powersetCard k,
      let A' := stdBasisZeroFinset ∪ E
      ∃ x : Fin 4 → ZMod 2, x ∉ A' ∧
        ∀ y : Fin 4 → ZMod 2, y ≠ 0 →
          (∀ a ∈ A', ∀ b ∈ A', a - b ≠ y) → x - y ∈ A' := by
  rcases hk with rfl | rfl <;> decide

private lemma zmodTwo_four_not_weakPd_of_superset_stdBasisZero {A' : Finset (Fin 4 → ZMod 2)}
    {h' : (Fin 4 → ZMod 2) → ℝ} (hA' : A'.IsWeakPdTiling h')
    (hsub : stdBasisZeroFinset ⊆ A') (hcard : A'.card = 6 ∨ A'.card = 7) : False := by
  let E : Finset (Fin 4 → ZMod 2) := A' \ stdBasisZeroFinset
  have hA'_eq : stdBasisZeroFinset ∪ E = A' := Finset.union_sdiff_of_subset hsub
  have hE_sub : E ⊆ Finset.univ \ stdBasisZeroFinset := fun x hx ↦
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, (Finset.mem_sdiff.mp hx).2⟩
  have hS0_card : stdBasisZeroFinset.card = 5 := by decide
  have hE_card : E.card = A'.card - 5 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hS0_card]
  obtain ⟨x, hxA', hxy⟩ : ∃ x : Fin 4 → ZMod 2, x ∉ A' ∧
      ∀ y : Fin 4 → ZMod 2, y ≠ 0 → (∀ a ∈ A', ∀ b ∈ A', a - b ≠ y) → x - y ∈ A' := by
    rcases hcard with h6 | h7
    · simpa only [hA'_eq] using zmodTwo_four_ext_cover 1 (Or.inl rfl) E
        (Finset.mem_powersetCard.mpr ⟨hE_sub, by omega⟩)
    · simpa only [hA'_eq] using zmodTwo_four_ext_cover 2 (Or.inr rfl) E
        (Finset.mem_powersetCard.mpr ⟨hE_sub, by omega⟩)
  have hsum_le : ∑ y ∈ Finset.univ.erase (0 : Fin 4 → ZMod 2), h' y ≤ ∑ a ∈ A', h' (x - a) := by
    let T : Finset (Fin 4 → ZMod 2) := A'.image (fun a ↦ x - a)
    have hT_sub : T ⊆ Finset.univ.erase 0 := fun y hy ↦ by
      obtain ⟨a, haA', rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_erase.mpr ⟨fun h0 ↦ hxA' (sub_eq_zero.mp h0 ▸ haA'), Finset.mem_univ _⟩
    have hzero_out : ∀ y ∈ Finset.univ.erase (0 : Fin 4 → ZMod 2), y ∉ T → h' y = 0 :=
      fun y hy hyT ↦ by
        have hy0 : y ≠ 0 := (Finset.mem_erase.mp hy).1
        by_contra hnz
        have hmemA' : x - y ∈ A' := hxy y hy0 fun a ha b hb hab ↦
          hnz (hab ▸ isWeakPdTiling_apply_sub_eq_zero hA' ha hb (sub_ne_zero.mp (hab.symm ▸ hy0)))
        exact hyT (Finset.mem_image.mpr ⟨x - y, hmemA', by
          rw [zmodTwo_vec_sub_eq_add, zmodTwo_vec_sub_eq_add, ← add_assoc, zmodTwo_vec_add_self,
            zero_add]⟩)
    rw [(Finset.sum_subset hT_sub hzero_out).symm, Finset.sum_image (fun _ _ _ _ h ↦ by
      simpa using congrArg (fun t ↦ x - t) h)]
  have hconv_x : ∑ a ∈ A', h' (x - a) = 1 := by
    have hc := congrFun hA'.realConv_eq x; rwa [AddChar.realConv_indicator_left, Pi.one_apply] at hc
  have hsum_all : ∑ y : Fin 4 → ZMod 2, h' y ≤ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0), hA'.apply_zero]; linarith
  have hmass := hA'.card_mul_sum_eq_card
  rw [zmodTwo_card_four] at hmass; norm_num at hmass
  have hcard_le : (A'.card : ℝ) ≤ 7 := by rcases hcard with h | h <;> rw [h] <;> norm_num
  have hsum_nn : 0 ≤ ∑ y : Fin 4 → ZMod 2, h' y := Finset.sum_nonneg fun y _ ↦ hA'.nonneg y
  nlinarith

private lemma zmodTwo_four_not_weakPd_of_card_five_to_seven {A : Finset (Fin 4 → ZMod 2)}
    {h : (Fin 4 → ZMod 2) → ℝ} (hA : A.IsWeakPdTiling h) (h0 : 0 ∈ A)
    (hge : 5 ≤ A.card) (hle : A.card ≤ 7) : False := by
  classical
  let W : Submodule (ZMod 2) (Fin 4 → ZMod 2) := Submodule.span (ZMod 2) (A : Set (Fin 4 → ZMod 2))
  by_cases hW : W = ⊤
  · have hspan : (⊤ : Submodule (ZMod 2) (Fin 4 → ZMod 2)) ≤
        Submodule.span (ZMod 2) ((A.erase 0 : Finset (Fin 4 → ZMod 2)) : Set (Fin 4 → ZMod 2)) := by
      rw [← hW, Submodule.span_le]; intro a ha
      by_cases ha0 : a = 0
      · subst ha0; exact Submodule.zero_mem _
      · exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨ha0, ha⟩))
    obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent (ZMod 2)
      ((A.erase 0 : Finset (Fin 4 → ZMod 2)) : Set (Fin 4 → ZMod 2))
    have hs_top : ⊤ ≤ Submodule.span (ZMod 2) (Set.range (Subtype.val : s → Fin 4 → ZMod 2)) := by
      rw [Subtype.range_coe_subtype, Set.ofPred_mem_eq, hs_span]; exact hspan
    have hcard_s : Fintype.card s = 4 := by
      have hfr := Module.finrank_eq_card_basis (Module.Basis.mk hs_li hs_top)
      rw [Module.finrank_fin_fun] at hfr; exact hfr.symm
    let eqv : Fin 4 ≃ s := (Fintype.equivFinOfCardEq hcard_s).symm
    let v : Fin 4 → Fin 4 → ZMod 2 := fun i ↦ (eqv i : Fin 4 → ZMod 2)
    have hvA : ∀ i, v i ∈ A.erase 0 := fun i ↦ Finset.mem_coe.mp (hs_sub (eqv i).2)
    have hv_li : LinearIndependent (ZMod 2) v := hs_li.comp eqv eqv.injective
    have hv_top : ⊤ ≤ Submodule.span (ZMod 2) (Set.range v) :=
      (Submodule.eq_top_of_finrank_eq (by
        rw [finrank_span_eq_card hv_li, Fintype.card_fin, Module.finrank_fin_fun])).ge
    let b := Module.Basis.mk hv_li hv_top
    let e : (Fin 4 → ZMod 2) ≃+ (Fin 4 → ZMod 2) := b.equivFun.toAddEquiv
    have he_v (j : Fin 4) : e (v j) = Pi.single j (1 : ZMod 2) := by
      ext i
      change b.equivFun (v j) i = (Pi.single j (1 : ZMod 2) : Fin 4 → ZMod 2) i
      have hbj : b j = v j := Module.Basis.mk_apply hv_li hv_top j
      rw [← hbj, b.equivFun_self, Pi.single_apply]
      by_cases hij : j = i <;> simp [hij, eq_comm]
    have hA' : (A.image e).IsWeakPdTiling (h ∘ e.symm) := isWeakPdTiling_image_addEquiv e hA
    have hsub_S0 : stdBasisZeroFinset ⊆ A.image e := fun y hy ↦ by
      simp only [stdBasisZeroFinset, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl | rfl
      · exact Finset.mem_image.mpr ⟨0, h0, map_zero e⟩
      · exact Finset.mem_image.mpr ⟨v 0, Finset.mem_of_mem_erase (hvA 0),
          (he_v 0).trans (by ext i; fin_cases i <;> decide)⟩
      · exact Finset.mem_image.mpr ⟨v 1, Finset.mem_of_mem_erase (hvA 1),
          (he_v 1).trans (by ext i; fin_cases i <;> decide)⟩
      · exact Finset.mem_image.mpr ⟨v 2, Finset.mem_of_mem_erase (hvA 2),
          (he_v 2).trans (by ext i; fin_cases i <;> decide)⟩
      · exact Finset.mem_image.mpr ⟨v 3, Finset.mem_of_mem_erase (hvA 3),
          (he_v 3).trans (by ext i; fin_cases i <;> decide)⟩
    have hcard_img : (A.image e).card = A.card := Finset.card_image_of_injective A e.injective
    have hcases : A.card = 5 ∨ A.card = 6 ∨ A.card = 7 := by omega
    rcases hcases with h5 | h6 | h7
    · have hS0_card : stdBasisZeroFinset.card = 5 := by decide
      rw [(Finset.eq_of_subset_of_card_le hsub_S0 (by omega)).symm] at hA'
      exact zmodTwo_four_not_weakPd_stdBasisZero hA'
    · exact zmodTwo_four_not_weakPd_of_superset_stdBasisZero hA' hsub_S0 (Or.inl (by omega))
    · exact zmodTwo_four_not_weakPd_of_superset_stdBasisZero hA' hsub_S0 (Or.inr (by omega))
  · exact zmodTwo_four_not_weakPd_of_subset_proper_submodule hA W hW
      (fun a ha ↦ Submodule.subset_span ha) hge hle

/-- Disproof of the unrestricted $d \ge 4$ non-flatness claim of Proposition `zp` at $p = 2,
d = 4$: the elementary abelian group $(\mathbb{Z}/2\mathbb{Z})^4$ is pd-flat. -/
theorem isPdFlat_zmodTwo_four : AddCommGroup.IsPdFlat (Fin 4 → ZMod 2) := by
  rw [AddCommGroup.isPdFlat_iff]
  intro A hA_tile
  obtain ⟨h, hA⟩ := (Finset.isWeakPdTile_iff A).mp hA_tile
  obtain ⟨a₀, ha₀⟩ := hA.nonempty
  let A₀ : Finset (Fin 4 → ZMod 2) := A.image (· + (-a₀))
  have hA₀_weak : A₀.IsWeakPdTiling h :=
    (Finset.isWeakPdTiling_image_add_right A h (-a₀)).mpr hA
  have h0A₀ : (0 : Fin 4 → ZMod 2) ∈ A₀ := Finset.mem_image.mpr ⟨a₀, ha₀, add_neg_cancel a₀⟩
  suffices hA₀_tile : A₀.IsAddTile from (Finset.isAddTile_image_add_right A (-a₀)).mp hA₀_tile
  have hpos : 1 ≤ A₀.card := hA₀_weak.nonempty.card_pos
  have hle16 : A₀.card ≤ 16 := by rw [← zmodTwo_card_four]; exact Finset.card_le_univ A₀
  by_cases h1 : A₀.card = 1
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h1; rw [ha]; exact Finset.isAddTile_singleton a
  · by_cases h2 : A₀.card = 2
    · exact zmodTwo_four_isAddTile_of_card_two h0A₀ h2
    · by_cases h3 : A₀.card = 3
      · exact False.elim (zmodTwo_four_not_weakPd_of_card_three hA₀_weak h0A₀ h3)
      · by_cases h4 : A₀.card = 4
        · exact zmodTwo_four_isAddTile_of_card_four h0A₀ h4
        · by_cases h57 : A₀.card ≤ 7
          · exact False.elim
              (zmodTwo_four_not_weakPd_of_card_five_to_seven hA₀_weak h0A₀ (by omega) h57)
          · by_cases h8 : A₀.card = 8
            · exact zmodTwo_four_isAddTile_of_card_eight hA₀_weak h8
            · by_cases h16 : A₀.card = 16
              · rw [Finset.eq_univ_of_card A₀ (by rw [h16, zmodTwo_card_four])]
                exact Finset.isAddTile_univ
              · exact False.elim
                  (zmodTwo_four_not_weakPd_of_card_nine_to_fifteen hA₀_weak (by omega) (by omega))

/-- Existential counterexample to the literal unrestricted $d \ge 4$ claim of Proposition `zp`:
there exist a prime $p$ and dimension $d \ge 4$ (namely $p = 2, d = 4$) for which
$(\mathbb{Z}/p\mathbb{Z})^d$ is pd-flat. -/
theorem exists_prime_four_le_isPdFlat :
    ∃ (p d : ℕ) (_ : Fact p.Prime), 4 ≤ d ∧ AddCommGroup.IsPdFlat (Fin d → ZMod p) :=
  ⟨2, 4, ⟨Nat.prime_two⟩, le_rfl, isPdFlat_zmodTwo_four⟩

/-- Corollary of `isPdFlat_zmodTwo_four`: $(\mathbb{Z}/2\mathbb{Z})^4$ satisfies the
"spectral $\to$ tile" direction of Fuglede's conjecture. -/
theorem isSpectralToTileGroup_zmodTwo_four : IsSpectralToTileGroup (Fin 4 → ZMod 2) :=
  isSpectralToTileGroup_of_isPdFlat isPdFlat_zmodTwo_four

/-- Corollary of `isPdFlat_zmodTwo_four` via `AddCommGroup.isPdFlat_left_of_prod`:
$(\mathbb{Z}/2\mathbb{Z})^3$ is pd-flat. -/
theorem isPdFlat_zmodTwo_three : AddCommGroup.IsPdFlat (Fin 3 → ZMod 2) := by
  let e : (Fin 4 → ZMod 2) ≃+ ((Fin 3 → ZMod 2) × ZMod 2) :=
    { toFun := fun v ↦ (fun i ↦ v i.castSucc, v (Fin.last 3))
      invFun := fun p ↦ Fin.snoc p.1 p.2
      left_inv := fun v ↦ by
        ext i; refine Fin.lastCases ?_ ?_ i
        · exact Fin.snoc_last _ _
        · intro j; exact Fin.snoc_castSucc _ _ j
      right_inv := fun ⟨u, r⟩ ↦ Prod.ext
        (funext fun i ↦ Fin.snoc_castSucc (α := fun _ : Fin 4 ↦ ZMod 2) r u i)
        (Fin.snoc_last (α := fun _ : Fin 4 ↦ ZMod 2) r u)
      map_add' := fun v w ↦ by ext i <;> rfl }
  exact AddCommGroup.isPdFlat_left_of_prod
    (AddCommGroup.isPdFlat_of_addEquiv e isPdFlat_zmodTwo_four)

end DimFourAndErratum

/-! ### Concrete Witnesses -/

section ConcreteLowDimWitnesses

/-- Concrete witness for $d = 1$: $\mathbb{Z}/5\mathbb{Z}$ is pd-flat and satisfies the
"spectral $\to$ tile" direction of Fuglede's conjecture. -/
theorem isPdFlat_zmodFive_witness :
    AddCommGroup.IsPdFlat (ZMod 5) ∧ IsSpectralToTileGroup (ZMod 5) :=
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  ⟨isPdFlat_zmod 5, isSpectralToTileGroup_zmod 5⟩

/-- Concrete witness for $d = 2$: $(\mathbb{Z}/3\mathbb{Z})^2$ is pd-flat and satisfies the
"spectral $\to$ tile" direction of Fuglede's conjecture. -/
theorem isPdFlat_zmodThree_two_witness :
    AddCommGroup.IsPdFlat (Fin 2 → ZMod 3) ∧ IsSpectralToTileGroup (Fin 2 → ZMod 3) :=
  ⟨isPdFlat_zmod_two 3, isSpectralToTileGroup_zmod_two 3⟩

/-- Concrete contrast at $d = 4$: $(\mathbb{Z}/3\mathbb{Z})^4$ is not pd-flat, whereas
$(\mathbb{Z}/2\mathbb{Z})^4$ is pd-flat. -/
theorem dimFour_prime_contrast_witness :
    ¬ AddCommGroup.IsPdFlat (Fin 4 → ZMod 3) ∧ AddCommGroup.IsPdFlat (Fin 4 → ZMod 2) :=
  ⟨not_isPdFlat_zmod_of_four_le (by decide) le_rfl, isPdFlat_zmodTwo_four⟩

end ConcreteLowDimWitnesses

end Papers.arxiv_2212_05513
