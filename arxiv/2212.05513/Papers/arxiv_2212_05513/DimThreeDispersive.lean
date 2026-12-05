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

public import Papers.arxiv_2212_05513.DimThreeDecomp

/-!
# Section 3 (Part 2b): Dispersive Property and Proposition `de3` in $(\mathbb{Z}/p\mathbb{Z})^3$

Formalization of the dispersive dichotomy and the dispersive line-sum normal form
(`\eqref{disp}`) in Section 3 (`main.tex`, lines 419–500) of Kiss–Matolcsi–Matolcsi–Somlai,
*Tiling and weak tiling in $(\mathbb{Z}_p)^d$* (`arXiv:2212.05513`), built on
`Papers.arxiv_2212_05513.DimThreeDecomp` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_05513.IsDispersive`, `Papers.arxiv_2212_05513.isDispersive_iff`,
  `Papers.arxiv_2212_05513.isDispersive_iff_of_apply_zero_ne_zero`,
  `Papers.arxiv_2212_05513.isDispersive_smul_iff`,
  `Papers.arxiv_2212_05513.IsDispersive.support_ne_univ`: dispersive functions on
  $(\mathbb{Z}/p\mathbb{Z})^3$.
* `Papers.arxiv_2212_05513.isAddTile_of_isWeakPdTiling_of_support_eq_univ`,
  `Papers.arxiv_2212_05513.sum_eq_mul_apply_zero_of_support_inter_plane_eq_zero`,
  `Papers.arxiv_2212_05513.isAddTile_or_isDispersive_of_isWeakPdTiling_three`,
  `Papers.arxiv_2212_05513.isAddTile_or_isDispersive_of_isSpectral_three`: Proposition `de3`
  tiling-vs-dispersiveness dichotomy for weak pd-tiles and nonempty spectral sets in
  $(\mathbb{Z}/p\mathbb{Z})^3$.
* `Papers.arxiv_2212_05513.HasDispersiveLineDecomp`,
  `Papers.arxiv_2212_05513.dispersive_rayType_line_decomp`,
  `Papers.arxiv_2212_05513.dispersive_complementaryQuadruple_line_decomp`: line-sum
  representation `\eqref{disp}` for dispersive complementary 4-tuples.
* `Papers.arxiv_2212_05513.exists_coordLine_addTile_not_isDispersive_zmod3`: concrete witness on
  $(\mathbb{Z}/3\mathbb{Z})^3$.

## Source correspondence (`main.tex`, `arXiv:2212.05513`)

* Lines 423–425: `Papers.arxiv_2212_05513.IsDispersive`,
  `Papers.arxiv_2212_05513.isAddTile_or_isDispersive_of_isWeakPdTiling_three`,
  `Papers.arxiv_2212_05513.isAddTile_or_isDispersive_of_isSpectral_three`.
* Lines 441–458 (Case I):
  `Papers.arxiv_2212_05513.isAddTile_of_isWeakPdTiling_of_support_eq_univ`.
* Lines 470–491 (Cases II–III):
  `Papers.arxiv_2212_05513.sum_eq_mul_apply_zero_of_support_inter_plane_eq_zero`.
* Lines 494–499 (`\eqref{disp}`): `Papers.arxiv_2212_05513.HasDispersiveLineDecomp`,
  `Papers.arxiv_2212_05513.dispersive_rayType_line_decomp`,
  `Papers.arxiv_2212_05513.dispersive_complementaryQuadruple_line_decomp`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_05513

open scoped BigOperators Pointwise

/-! ### Dispersive Functions on $(\mathbb{Z}/p\mathbb{Z})^3$ -/

section Dispersive

/-- A function $f \colon (\mathbb{Z}/p\mathbb{Z})^3 \to \mathbb{R}$ is *dispersive* if for every
2-dimensional $\mathbb{F}_p$-subspace $S \le (\mathbb{Z}/p\mathbb{Z})^3$, the intersection
$\mathrm{supp}(f) \cap S$ is neither $\{0\}$ nor $S$. -/
def IsDispersive {p : ℕ} [Fact p.Prime] (f : (Fin 3 → ZMod p) → ℝ) : Prop :=
  ∀ S : Submodule (ZMod p) (Fin 3 → ZMod p), Module.finrank (ZMod p) S = 2 →
    Function.support f ∩ (S : Set (Fin 3 → ZMod p)) ≠ {0} ∧
      Function.support f ∩ (S : Set (Fin 3 → ZMod p)) ≠ (S : Set (Fin 3 → ZMod p))

theorem isDispersive_def {p : ℕ} [Fact p.Prime] (f : (Fin 3 → ZMod p) → ℝ) :
    IsDispersive f =
      ∀ S : Submodule (ZMod p) (Fin 3 → ZMod p), Module.finrank (ZMod p) S = 2 →
        Function.support f ∩ (S : Set (Fin 3 → ZMod p)) ≠ {0} ∧
          Function.support f ∩ (S : Set (Fin 3 → ZMod p)) ≠ (S : Set (Fin 3 → ZMod p)) := by rfl

@[simp, grind =]
theorem isDispersive_iff {p : ℕ} [Fact p.Prime] (f : (Fin 3 → ZMod p) → ℝ) :
    IsDispersive f ↔
      ∀ S : Submodule (ZMod p) (Fin 3 → ZMod p), Module.finrank (ZMod p) S = 2 →
        Function.support f ∩ (S : Set (Fin 3 → ZMod p)) ≠ {0} ∧
          Function.support f ∩ (S : Set (Fin 3 → ZMod p)) ≠ (S : Set (Fin 3 → ZMod p)) := by
  exact Iff.rfl

/-- Pointwise characterization of `IsDispersive` when $f(0) \neq 0$: every 2-dimensional plane $S$
contains both a nonzero point where $f \neq 0$ and a point where $f = 0$. -/
theorem isDispersive_iff_of_apply_zero_ne_zero {p : ℕ} [Fact p.Prime]
    {f : (Fin 3 → ZMod p) → ℝ} (hf0 : f 0 ≠ 0) :
    IsDispersive f ↔
      ∀ S : Submodule (ZMod p) (Fin 3 → ZMod p), Module.finrank (ZMod p) S = 2 →
        (∃ x ∈ S, x ≠ 0 ∧ f x ≠ 0) ∧ (∃ x ∈ S, f x = 0) := by
  rw [isDispersive_iff]
  refine forall₂_congr fun S _ ↦ and_congr ?_ ?_
  · have hsub0 : ({0} : Set (Fin 3 → ZMod p)) ⊆
        Function.support f ∩ (S : Set (Fin 3 → ZMod p)) := fun x hx ↦
      Set.mem_singleton_iff.mp hx ▸ ⟨hf0, S.zero_mem⟩
    refine ⟨fun hne ↦ ?_, fun ⟨x, hxS, hx0, hfx⟩ heq ↦
      hx0 (Set.mem_singleton_iff.mp (heq ▸ ⟨hfx, hxS⟩))⟩
    by_contra hall; push Not at hall
    refine hne (Set.Subset.antisymm (fun x hx ↦ ?_) hsub0)
    by_contra hx0; exact hx.1 (hall x hx.2 hx0)
  · refine ⟨fun hne ↦ ?_, fun ⟨x, hxS, hfx⟩ heq ↦ ?_⟩
    · by_contra hall; push Not at hall
      exact hne (Set.Subset.antisymm Set.inter_subset_right fun x hxS ↦ ⟨hall x hxS, hxS⟩)
    · have hxS' : x ∈ (S : Set (Fin 3 → ZMod p)) := hxS
      exact (heq.symm ▸ hxS').1 hfx

/-- Scaling by a nonzero real constant preserves `IsDispersive`. -/
theorem isDispersive_smul_iff {p : ℕ} [Fact p.Prime] {c : ℝ} (hc : c ≠ 0)
    (f : (Fin 3 → ZMod p) → ℝ) : IsDispersive (c • f) ↔ IsDispersive f := by
  have hsupp : Function.support (c • f) = Function.support f := by
    ext x; simp [Function.mem_support, hc]
  simp only [isDispersive_iff, hsupp]

private lemma planesThree_nonempty (p : ℕ) [Fact p.Prime] : (planesThree p).Nonempty := by
  have hv : (![(1 : ZMod p), 0, 0] : Fin 3 → ZMod p) ≠ 0 := fun h0 ↦
    one_ne_zero (by simpa using congrFun h0 0 : (1 : ZMod p) = 0)
  refine ⟨(Submodule.span (ZMod p) {![(1 : ZMod p), 0, 0]}).dotOrthogonal, ?_⟩
  rw [dotOrthogonal_mem_planesThree_iff, mem_linesThree_iff]
  exact Submodule.finrank_span_singleton hv

/-- Every dispersive function on $(\mathbb{Z}/p\mathbb{Z})^3$ has proper support
$\mathrm{supp}(f) \neq (\mathbb{Z}/p\mathbb{Z})^3$. -/
theorem IsDispersive.support_ne_univ {p : ℕ} [Fact p.Prime] {f : (Fin 3 → ZMod p) → ℝ}
    (hf : IsDispersive f) : Function.support f ≠ Set.univ := by
  obtain ⟨S, hS⟩ := planesThree_nonempty p
  intro huniv
  exact ((isDispersive_iff f).mp hf S (mem_planesThree_iff S |>.mp hS)).2
    (by rw [huniv, Set.univ_inter])

end Dispersive

/-! ### Proposition `de3`: Tiling vs. Dispersiveness in $(\mathbb{Z}/p\mathbb{Z})^3$ -/

section PropositionDe3

private lemma exists_ne_zero_mem_of_finrank_pos' {p d : ℕ} [Fact p.Prime]
    {W : Submodule (ZMod p) (Fin d → ZMod p)} (hW : 1 ≤ Module.finrank (ZMod p) W) :
    ∃ x ∈ W, x ≠ 0 := by
  by_contra hall; push Not at hall
  rw [(Submodule.eq_bot_iff W).mpr hall, finrank_bot] at hW; omega

private lemma span_singleton_eq_of_mem_of_finrank_eq_one' {p d : ℕ} [Fact p.Prime]
    {L : Submodule (ZMod p) (Fin d → ZMod p)} (hL : Module.finrank (ZMod p) L = 1)
    {x : Fin d → ZMod p} (hxL : x ∈ L) (hx0 : x ≠ 0) :
    Submodule.span (ZMod p) {x} = L :=
  Submodule.eq_of_le_of_finrank_eq ((Submodule.span_singleton_le_iff_mem x L).mpr hxL)
    ((Submodule.finrank_span_singleton hx0).trans hL.symm)

private lemma card_toFinset_submodule' {p d : ℕ} [NeZero p]
    (W : Submodule (ZMod p) (Fin d → ZMod p)) :
    (W : Set (Fin d → ZMod p)).toFinite.toFinset.card = Nat.card W := by
  classical
  rw [← Fintype.card_of_subtype (W : Set (Fin d → ZMod p)).toFinite.toFinset
    (p := (· ∈ W)) fun x ↦ by simp, Nat.card_eq_fintype_card]

private lemma exists_ne_zero_eq_zero_of_support_ne_univ' {G : Type*} [Zero G] {g : G → ℝ}
    (hg0 : g 0 ≠ 0) (huniv : Function.support g ≠ Set.univ) : ∃ x ≠ 0, g x = 0 := by
  classical
  by_contra hall; push Not at hall
  exact huniv (Set.eq_univ_iff_forall.mpr fun x ↦ if hx : x = 0 then hx ▸ hg0 else hall x hx)

private lemma support_const_smul_eq {G : Type*} {c : ℝ} (hc : c ≠ 0) (g : G → ℝ) :
    Function.support (c • g) = Function.support g := by
  ext x; simp [Function.mem_support, hc]

private lemma dft_zero_left_eq_of_support_left_eq_univ {p d : ℕ} [NeZero p]
    {f h fHat hHat : (Fin d → ZMod p) → ℝ} (hq : IsComplementaryQuadruple f h fHat hHat)
    (hf : Function.support f = Set.univ) : fHat 0 = (p : ℝ) ^ d ∧ hHat 0 = 1 := by
  have hsupp_h : Function.support h = {0} := by simpa [hf] using hq.support_inter
  have hh_delta : h = Set.indicator ({0} : Set (Fin d → ZMod p)) 1 := by
    ext x; by_cases hx0 : x = 0
    · subst hx0; simp [hq.apply_zero_right]
    · have hnot : x ∉ Function.support h := by rw [hsupp_h]; exact hx0
      rw [Function.notMem_support.mp hnot,
        Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hx0)]
  have hf_one : f = 1 := by
    have hc := hq.realConv_eq; rwa [hh_delta, AddChar.realConv_delta_right] at hc
  have hfHat0 : fHat 0 = (p : ℝ) ^ d := by rw [← hq.sum_left_eq, hf_one]; simp [ZMod.card]
  have hmul := hq.dft_zero_mul_eq; rw [hfHat0] at hmul
  have hp_ne : (p : ℝ) ^ d ≠ 0 := pow_ne_zero d (Nat.cast_ne_zero.mpr (NeZero.ne p))
  exact ⟨hfHat0, mul_left_cancel₀ hp_ne (hmul.trans (mul_one _).symm)⟩

private lemma isAddTile_of_card_eq_one_or_pow {p d : ℕ} [NeZero p]
    {A : Finset (Fin d → ZMod p)} (hcard : (A.card : ℝ) = 1 ∨ (A.card : ℝ) = (p : ℝ) ^ d) :
    A.IsAddTile := by
  rcases hcard with h1 | hpow
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp (by exact_mod_cast h1 : A.card = 1)
    exact Finset.isAddTile_singleton a
  · have hcp : A.card = Fintype.card (Fin d → ZMod p) := by
      rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]; exact_mod_cast hpow
    rw [Finset.eq_univ_of_card A hcp]; exact Finset.isAddTile_univ

/-- Case I of Proposition `de3`: if any of $f, h, \widehat{f}, \widehat{h}$ has support equal to
the entire ambient space, then $A$ tiles $(\mathbb{Z}/p\mathbb{Z})^d$ trivially ($|A| \in
\{1, p^d\}$). -/
theorem isAddTile_of_isWeakPdTiling_of_support_eq_univ {p d : ℕ} [Fact p.Prime]
    {A : Finset (Fin d → ZMod p)} {h₁ : (Fin d → ZMod p) → ℝ} (hA : A.IsWeakPdTiling h₁)
    (huniv : Function.support (aveLeft p A) = Set.univ ∨
      Function.support (aveRight p h₁) = Set.univ ∨
      Function.support (fun t ↦ AddChar.realDftRe (aveLeft p A) (ZMod.stdAddCharVec t)) =
        Set.univ ∨
      Function.support (fun t ↦ AddChar.realDftRe (aveRight p h₁) (ZMod.stdAddCharVec t)) =
        Set.univ) : A.IsAddTile := by
  have hq := isComplementaryQuadruple_aveLeft_aveRight hA
  have hdft0 := (isComplementaryQuadruple_aveLeft_aveRight_dft_zero hA).1
  refine isAddTile_of_card_eq_one_or_pow ?_
  rcases huniv with hf | hh | hfHat | hhHat
  · right; rw [← hdft0]; exact (dft_zero_left_eq_of_support_left_eq_univ hq hf).1
  · left; rw [← hdft0]; exact (dft_zero_left_eq_of_support_left_eq_univ hq.symm hh).2
  · left
    have hd := (dft_zero_left_eq_of_support_left_eq_univ hq.dual
      ((support_const_smul_eq (inv_ne_zero (ne_of_gt hq.dft_zero_left_pos)) _).trans hfHat)).2
    rwa [Pi.smul_apply, smul_eq_mul, hq.apply_zero_right, mul_one, hdft0] at hd
  · right
    have hd := (dft_zero_left_eq_of_support_left_eq_univ hq.dual.symm
      ((support_const_smul_eq (inv_ne_zero (ne_of_gt hq.symm.dft_zero_left_pos)) _).trans hhHat)).1
    rwa [Pi.smul_apply, smul_eq_mul, hq.apply_zero_right, mul_one, hdft0] at hd

private lemma sum_submodules_zero_apply {p : ℕ}
    (s : Finset (Submodule (ZMod p) (Fin 3 → ZMod p)))
    (c : Submodule (ZMod p) (Fin 3 → ZMod p) → ℝ) :
    (∑ W ∈ s, c W • Set.indicator (W : Set (Fin 3 → ZMod p)) 1) 0 = ∑ W ∈ s, c W := by
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun W _ ↦ by
    have hm : (0 : Fin 3 → ZMod p) ∈ (W : Set (Fin 3 → ZMod p)) := W.zero_mem
    rw [Pi.smul_apply, smul_eq_mul, Set.indicator_of_mem hm, Pi.one_apply, mul_one]

private lemma indicator_mul_nonneg {p : ℕ} (W : Submodule (ZMod p) (Fin 3 → ZMod p))
    {a : ℝ} (ha : 0 ≤ a) (x : Fin 3 → ZMod p) :
    0 ≤ a * Set.indicator (W : Set (Fin 3 → ZMod p)) 1 x := by
  by_cases hx : x ∈ (W : Set (Fin 3 → ZMod p)) <;> simp [hx, ha]

private lemma dft_zero_rayType_decomp {p : ℕ} [Fact p.Prime]
    {f : (Fin 3 → ZMod p) → ℝ} {m : ℝ} {c d : Submodule (ZMod p) (Fin 3 → ZMod p) → ℝ}
    (hf : f = (∑ S ∈ planesThree p, c S • Set.indicator (S : Set (Fin 3 → ZMod p)) 1) +
      (∑ L ∈ linesThree p, d L • Set.indicator (L : Set (Fin 3 → ZMod p)) 1) +
      m • Set.indicator ({0} : Set (Fin 3 → ZMod p)) 1) :
    AddChar.realDftRe f 0 =
      (p : ℝ) ^ 2 * (∑ S ∈ planesThree p, c S) + (p : ℝ) * (∑ L ∈ linesThree p, d L) + m := by
  have hdft0 := realDftRe_rayType_decomp
    (by rw [zero_smul, zero_add]; exact hf : f = (0 : ℝ) • (1 : (Fin 3 → ZMod p) → ℝ) +
      (∑ S ∈ planesThree p, c S • Set.indicator (S : Set (Fin 3 → ZMod p)) 1) +
      (∑ L ∈ linesThree p, d L • Set.indicator (L : Set (Fin 3 → ZMod p)) 1) +
      m • Set.indicator ({0} : Set (Fin 3 → ZMod p)) 1) 0
  rw [ZMod.stdAddCharVec_zero] at hdft0; simp only [↓reduceIte, mul_zero, zero_add] at hdft0
  have hS : (∑ S ∈ planesThree p,
      @ite ℝ ((0 : Fin 3 → ZMod p) ∈ S.dotOrthogonal) (Classical.propDecidable _)
        ((p : ℝ) ^ 2 * c S) 0) = (p : ℝ) ^ 2 * ∑ S ∈ planesThree p, c S := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun S _ ↦ by simp [S.dotOrthogonal.zero_mem]
  have hL : (∑ L ∈ linesThree p,
      @ite ℝ ((0 : Fin 3 → ZMod p) ∈ L.dotOrthogonal) (Classical.propDecidable _)
        ((p : ℝ) * d L) 0) = (p : ℝ) * ∑ L ∈ linesThree p, d L := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun L _ ↦ by simp [L.dotOrthogonal.zero_mem]
  rw [hdft0, hS, hL]

private lemma dft_ne_zero_rayType_decomp {p : ℕ} [Fact p.Prime]
    {f : (Fin 3 → ZMod p) → ℝ} {m : ℝ} {c d : Submodule (ZMod p) (Fin 3 → ZMod p) → ℝ}
    (hf : f = (∑ S ∈ planesThree p, c S • Set.indicator (S : Set (Fin 3 → ZMod p)) 1) +
      (∑ L ∈ linesThree p, d L • Set.indicator (L : Set (Fin 3 → ZMod p)) 1) +
      m • Set.indicator ({0} : Set (Fin 3 → ZMod p)) 1)
    {t : Fin 3 → ZMod p} (ht : t ≠ 0) :
    AddChar.realDftRe f (ZMod.stdAddCharVec t) =
      (∑ S ∈ planesThree p,
        @ite ℝ (t ∈ S.dotOrthogonal) (Classical.propDecidable _) ((p : ℝ) ^ 2 * c S) 0) +
      (∑ L ∈ linesThree p,
        @ite ℝ (t ∈ L.dotOrthogonal) (Classical.propDecidable _) ((p : ℝ) * d L) 0) + m := by
  have hdft := realDftRe_rayType_decomp
    (by rw [zero_smul, zero_add]; exact hf : f = (0 : ℝ) • (1 : (Fin 3 → ZMod p) → ℝ) +
      (∑ S ∈ planesThree p, c S • Set.indicator (S : Set (Fin 3 → ZMod p)) 1) +
      (∑ L ∈ linesThree p, d L • Set.indicator (L : Set (Fin 3 → ZMod p)) 1) +
      m • Set.indicator ({0} : Set (Fin 3 → ZMod p)) 1) t
  simpa [ht] using hdft

/-- Core Case II(a) line-sum mass lemma: if a nonnegative ray-type $f$ on
$(\mathbb{Z}/p\mathbb{Z})^3$ with $f(0) > 0$, $\widehat{f} \ge 0$,
$\mathrm{supp}(f) \neq (\mathbb{Z}/p\mathbb{Z})^3$, and
$\mathrm{supp}(\widehat{f}) \neq (\mathbb{Z}/p\mathbb{Z})^3$ satisfies
$\mathrm{supp}(f) \cap S_0 = \{0\}$ for some 2-dimensional plane $S_0$, then $f$ is a nonnegative
combination of line indicators ($c = 0$, $m = 0$) and $\sum_x f(x) = p \cdot f(0)$. -/
theorem sum_eq_mul_apply_zero_of_support_inter_plane_eq_zero {p : ℕ} [Fact p.Prime]
    {f : (Fin 3 → ZMod p) → ℝ} (hf_ray : IsRayType f) (hf_nn : ∀ x, 0 ≤ f x)
    (hf0 : 0 < f 0) (hfHat_nn : ∀ t, 0 ≤ AddChar.realDftRe f (ZMod.stdAddCharVec t))
    (hf_univ : Function.support f ≠ Set.univ)
    (hfHat_univ :
      Function.support (fun t ↦ AddChar.realDftRe f (ZMod.stdAddCharVec t)) ≠ Set.univ)
    {S₀ : Submodule (ZMod p) (Fin 3 → ZMod p)} (hS₀ : S₀ ∈ planesThree p)
    (hinter : Function.support f ∩ (S₀ : Set (Fin 3 → ZMod p)) = {0}) :
    ∑ x : Fin 3 → ZMod p, f x = (p : ℝ) * f 0 := by
  obtain ⟨c, d, m, hc_nn, hd_nn, hm_np, hf_eq⟩ :=
    rayType_decomp_of_support_ne_univ hf_ray hf_nn hf0 hf_univ hfHat_univ
  have hf_zero_on_S₀ {x : Fin 3 → ZMod p} (hxS₀ : x ∈ S₀) (hx0 : x ≠ 0) : f x = 0 := by
    by_contra hfx; exact hx0 (Set.mem_singleton_iff.mp (hinter ▸ ⟨hfx, hxS₀⟩))
  have hf_punc {x : Fin 3 → ZMod p} (hx0 : x ≠ 0) :
      f x = (∑ S ∈ planesThree p, c S * Set.indicator (S : Set (Fin 3 → ZMod p)) 1 x) +
        (∑ L ∈ linesThree p, d L * Set.indicator (L : Set (Fin 3 → ZMod p)) 1 x) := by
    have h := congrFun hf_eq x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply] at h
    rw [h, Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hx0), mul_zero, add_zero]
  have hc_zero : ∀ S ∈ planesThree p, c S = 0 := fun S hS ↦ by
    obtain ⟨x, hx_inf, hx0⟩ := exists_ne_zero_mem_inf_of_mem_planesThree hS₀ hS
    have hfx := hf_zero_on_S₀ hx_inf.1 hx0 ▸ hf_punc hx0
    have hleS := Finset.single_le_sum (fun S' hS' ↦ indicator_mul_nonneg S' (hc_nn S' hS') x) hS
    have hL_nn := Finset.sum_nonneg fun L hL ↦ indicator_mul_nonneg L (hd_nn L hL) x
    have hxS' : x ∈ (S : Set (Fin 3 → ZMod p)) := hx_inf.2
    rw [Set.indicator_of_mem hxS', Pi.one_apply, mul_one] at hleS
    linarith [hc_nn S hS]
  have hd_zero_le : ∀ L ∈ linesThree p, L ≤ S₀ → d L = 0 := fun L hL hle ↦ by
    obtain ⟨x, hxL, hx0⟩ := exists_ne_zero_mem_of_finrank_pos'
      (W := L) (by rw [(mem_linesThree_iff L).mp hL])
    have hfx := hf_zero_on_S₀ (hle hxL) hx0 ▸ hf_punc hx0
    have hS_nn := Finset.sum_nonneg fun S hS ↦ indicator_mul_nonneg S (hc_nn S hS) x
    have hleL := Finset.single_le_sum (fun L' hL' ↦ indicator_mul_nonneg L' (hd_nn L' hL') x) hL
    have hxL' : x ∈ (L : Set (Fin 3 → ZMod p)) := hxL
    rw [Set.indicator_of_mem hxL', Pi.one_apply, mul_one] at hleL
    linarith [hd_nn L hL]
  have hS₀_orth : S₀.dotOrthogonal ∈ linesThree p := (dotOrthogonal_mem_linesThree_iff S₀).mpr hS₀
  obtain ⟨t₀, ht₀_mem, ht₀_ne⟩ := exists_ne_zero_mem_of_finrank_pos'
    (W := S₀.dotOrthogonal) (by rw [(mem_linesThree_iff _).mp hS₀_orth])
  have hspan_t₀ : Submodule.span (ZMod p) {t₀} = S₀.dotOrthogonal :=
    span_singleton_eq_of_mem_of_finrank_eq_one' ((mem_linesThree_iff _).mp hS₀_orth) ht₀_mem ht₀_ne
  have hdft_t₀ := dft_ne_zero_rayType_decomp hf_eq ht₀_ne
  have hsumL_t₀ : (∑ L ∈ linesThree p,
      @ite ℝ (t₀ ∈ L.dotOrthogonal) (Classical.propDecidable _) ((p : ℝ) * d L) 0) = 0 :=
    Finset.sum_eq_zero fun L hL ↦ by
      by_cases ht : t₀ ∈ L.dotOrthogonal
      · have hle := Submodule.dotOrthogonal_antitone
          (hspan_t₀ ▸ (Submodule.span_singleton_le_iff_mem t₀ L.dotOrthogonal).mpr ht)
        rw [Submodule.zmod_dotOrthogonal_dotOrthogonal,
          Submodule.zmod_dotOrthogonal_dotOrthogonal] at hle
        simp [ht, hd_zero_le L hL hle]
      · simp [ht]
  rw [Finset.sum_eq_zero fun S hS ↦ by simp [hc_zero S hS], hsumL_t₀, zero_add, zero_add] at hdft_t₀
  have hm0 : m = 0 := le_antisymm hm_np (hdft_t₀ ▸ hfHat_nn t₀)
  have hf0_val : f 0 = ∑ L ∈ linesThree p, d L := by
    have h0 := congrFun hf_eq 0
    simp only [Pi.add_apply, sum_submodules_zero_apply, Pi.smul_apply, smul_eq_mul,
      Set.mem_singleton_iff, Set.indicator_of_mem, Pi.one_apply, mul_one, hm0, add_zero] at h0
    rw [h0, Finset.sum_eq_zero hc_zero, zero_add]
  have hdft0 := (AddChar.realDftRe_apply_zero_char f).symm.trans (dft_zero_rayType_decomp hf_eq)
  rw [hdft0, Finset.sum_eq_zero hc_zero, mul_zero, zero_add, hm0, add_zero, hf0_val]

private lemma isAddTile_of_card_eq_sq_of_support_aveLeft_ne_univ {p : ℕ} [Fact p.Prime]
    {A : Finset (Fin 3 → ZMod p)} (hA : A.Nonempty) (hcard : (A.card : ℝ) = (p : ℝ) ^ 2)
    (hf_univ : Function.support (aveLeft p A) ≠ Set.univ) : A.IsAddTile := by
  obtain ⟨x₀, hx₀_ne, hx₀_zero⟩ := exists_ne_zero_eq_zero_of_support_ne_univ'
    (by rw [aveLeft_zero hA]; exact one_ne_zero) hf_univ
  let L := Submodule.span (ZMod p) {x₀}
  have hdisj : ((A : Set (Fin 3 → ZMod p)) - (A : Set (Fin 3 → ZMod p))) ∩
      (L : Set (Fin 3 → ZMod p)) ⊆ {0} := by
    intro x ⟨hxA, hxL⟩; by_contra hx0
    obtain ⟨k, hkx⟩ := Submodule.mem_span_singleton.mp hxL
    have hk0 : k ≠ 0 := by rintro rfl; rw [zero_smul] at hkx; exact hx0 hkx.symm
    have hray := (isRayType_iff (aveLeft p A)).mp (aveLeft_isRayType A) k hk0 x₀
    rw [hkx, hx₀_zero] at hray; exact sub_subset_support_aveLeft A hxA hray
  have hA_nat : A.card = p ^ 2 := by exact_mod_cast hcard
  exact isAddTile_of_sub_inter_submodule hdisj
    (by rw [hA_nat, Submodule.card_span_singleton hx₀_ne, ← pow_succ])

private lemma isAddTile_of_card_eq_prime_of_support_aveLeft_ne_univ {p : ℕ} [Fact p.Prime]
    {A : Finset (Fin 3 → ZMod p)} (hA : A.Nonempty) (hcard : (A.card : ℝ) = (p : ℝ))
    (hf_univ : Function.support (aveLeft p A) ≠ Set.univ)
    (hfHat_univ :
      Function.support (fun t ↦ AddChar.realDftRe (aveLeft p A) (ZMod.stdAddCharVec t)) ≠
        Set.univ) : A.IsAddTile := by
  have hf0 : aveLeft p A 0 = 1 := aveLeft_zero hA
  obtain ⟨c, d, m, hc_nn, hd_nn, hm_np, hf_eq⟩ :=
    rayType_decomp_of_support_ne_univ (aveLeft_isRayType A) (aveLeft_nonneg A)
      (by linarith) hf_univ hfHat_univ
  have hf0_sum : (∑ S ∈ planesThree p, c S) + (∑ L ∈ linesThree p, d L) + m = 1 := by
    have h0 := congrFun hf_eq 0
    simp only [Pi.add_apply, sum_submodules_zero_apply, Pi.smul_apply, smul_eq_mul,
      Set.mem_singleton_iff, Set.indicator_of_mem, Pi.one_apply, mul_one, hf0] at h0
    exact h0.symm
  have hmass : (p : ℝ) ^ 2 * (∑ S ∈ planesThree p, c S) +
      (p : ℝ) * (∑ L ∈ linesThree p, d L) + m = (p : ℝ) := by
    have hdft0 := dft_zero_rayType_decomp hf_eq
    rw [realDftRe_aveLeft_zero hA, hcard] at hdft0; exact hdft0.symm
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hp_sum : (p : ℝ) * (∑ S ∈ planesThree p, c S) +
      (p : ℝ) * (∑ L ∈ linesThree p, d L) + (p : ℝ) * m = (p : ℝ) := by
    linear_combination (p : ℝ) * hf0_sum
  have hterm1 : 0 ≤ ((p : ℝ) ^ 2 - (p : ℝ)) * ∑ S ∈ planesThree p, c S :=
    mul_nonneg (by nlinarith) (Finset.sum_nonneg hc_nn)
  have hterm2 : 0 ≤ (1 - (p : ℝ)) * m := mul_nonneg_of_nonpos_of_nonpos (by linarith) hm_np
  have hc_zero : ∀ S ∈ planesThree p, c S = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hc_nn).mp
      ((mul_eq_zero.mp (by linarith : ((p : ℝ) ^ 2 - (p : ℝ)) * ∑ S ∈ planesThree p, c S = 0))
        |>.resolve_left (by nlinarith))
  have hm0 : m = 0 :=
    (mul_eq_zero.mp (by linarith : (1 - (p : ℝ)) * m = 0)).resolve_left (by linarith)
  have hf_lines : aveLeft p A =
      ∑ L ∈ linesThree p,
        d L • Set.indicator (L : Set (Fin 3 → ZMod p)) (1 : (Fin 3 → ZMod p) → ℝ) := by
    rw [hf_eq, Finset.sum_eq_zero fun S hS ↦ by rw [hc_zero S hS, zero_smul], hm0,
      zero_smul, zero_add, add_zero]
  obtain ⟨t₀, ht₀_ne, ht₀_zero⟩ := exists_ne_zero_eq_zero_of_support_ne_univ'
    (by rw [ZMod.stdAddCharVec_zero, realDftRe_aveLeft_zero hA, hcard]; linarith) hfHat_univ
  let S₀ := (Submodule.span (ZMod p) {t₀}).dotOrthogonal
  have hS₀ : S₀ ∈ planesThree p := by
    rw [dotOrthogonal_mem_planesThree_iff, mem_linesThree_iff]
    exact Submodule.finrank_span_singleton ht₀_ne
  have hdft_t₀ := dft_ne_zero_rayType_decomp hf_eq ht₀_ne
  rw [ht₀_zero, Finset.sum_eq_zero fun S hS ↦ by simp [hc_zero S hS], hm0, zero_add, add_zero]
    at hdft_t₀
  have hd_t₀_zero : ∀ L ∈ linesThree p, t₀ ∈ L.dotOrthogonal → d L = 0 := fun L hL htL ↦ by
    have hnonneg : ∀ L' ∈ linesThree p,
        0 ≤ @ite ℝ (t₀ ∈ L'.dotOrthogonal) (Classical.propDecidable _) ((p : ℝ) * d L') 0 :=
      fun L' hL' ↦ by
        by_cases ht : t₀ ∈ L'.dotOrthogonal <;>
          simp [ht, mul_nonneg (Nat.cast_nonneg p) (hd_nn L' hL')]
    have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hdft_t₀.symm L hL
    simp only [htL, ↓reduceIte] at hterm0
    exact (mul_eq_zero.mp hterm0).resolve_left (by linarith)
  have hdisj : ((A : Set (Fin 3 → ZMod p)) - (A : Set (Fin 3 → ZMod p))) ∩
      (S₀ : Set (Fin 3 → ZMod p)) ⊆ {0} := by
    intro x ⟨hxA, hxS₀⟩; by_contra hx0
    have hx_eval := congrFun hf_lines x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hx_eval
    have hL_x : (∑ L ∈ linesThree p, d L * Set.indicator (L : Set (Fin 3 → ZMod p)) 1 x) = 0 :=
      Finset.sum_eq_zero fun L hL ↦ by
        by_cases hxL : x ∈ L
        · have hL_eq : L = Submodule.span (ZMod p) {x} :=
            (span_singleton_eq_of_mem_of_finrank_eq_one' ((mem_linesThree_iff L).mp hL)
              hxL hx0).symm
          have hle := Submodule.dotOrthogonal_antitone
            (hL_eq ▸ (Submodule.span_singleton_le_iff_mem x S₀).mpr hxS₀)
          dsimp only [S₀] at hle; rw [Submodule.zmod_dotOrthogonal_dotOrthogonal] at hle
          simp [hd_t₀_zero L hL (hle (Submodule.mem_span_singleton_self t₀))]
        · have hxL' : x ∉ (L : Set (Fin 3 → ZMod p)) := hxL
          rw [Set.indicator_of_notMem hxL', mul_zero]
    exact sub_subset_support_aveLeft A hxA (hx_eval.trans hL_x)
  have hA_nat : A.card = p := by exact_mod_cast hcard
  exact isAddTile_of_sub_inter_submodule hdisj
    (by rw [hA_nat, Submodule.card_submodule_eq_pow_finrank, (mem_planesThree_iff S₀).mp hS₀]; ring)

private lemma dft_zero_left_eq_prime_of_support_inter_plane {p : ℕ} [Fact p.Prime]
    {f h fHat hHat : (Fin 3 → ZMod p) → ℝ} (hq : IsComplementaryQuadruple f h fHat hHat)
    (hf_univ : Function.support f ≠ Set.univ) (hfHat_univ : Function.support fHat ≠ Set.univ)
    {S : Submodule (ZMod p) (Fin 3 → ZMod p)} (hS : S ∈ planesThree p)
    (hinter : Function.support f ∩ (S : Set (Fin 3 → ZMod p)) = {0}) : fHat 0 = (p : ℝ) := by
  have hsum := sum_eq_mul_apply_zero_of_support_inter_plane_eq_zero hq.isRayType_left
    hq.nonneg_left (by linarith [hq.apply_zero_left])
    (fun t ↦ by rw [congrFun hq.dft_left_eq.symm t]; exact hq.nonneg_dft_left t)
    hf_univ (by rw [hq.dft_left_eq.symm]; exact hfHat_univ) hS hinter
  rwa [hq.sum_left_eq, hq.apply_zero_left, mul_one] at hsum

private lemma plane_zero_inter_of_not_isDispersive {p : ℕ} [Fact p.Prime]
    {a b : (Fin 3 → ZMod p) → ℝ} (hab : Function.support a ∩ Function.support b = {0})
    (hb0 : b 0 ≠ 0) (hna : ¬ IsDispersive a) :
    (∃ S ∈ planesThree p, Function.support a ∩ (S : Set (Fin 3 → ZMod p)) = {0}) ∨
      (∃ S ∈ planesThree p, Function.support b ∩ (S : Set (Fin 3 → ZMod p)) = {0}) := by
  rw [isDispersive_iff] at hna; push Not at hna; rcases hna with ⟨S, hS_rk, ha_S⟩
  have hS : S ∈ planesThree p := (mem_planesThree_iff S).mpr hS_rk
  by_cases h0 : Function.support a ∩ (S : Set (Fin 3 → ZMod p)) = {0}
  · exact Or.inl ⟨S, hS, h0⟩
  · exact Or.inr ⟨S, hS, Set.Subset.antisymm (fun x ⟨hxb, hxS⟩ ↦ hab ▸ ⟨((ha_S h0) ▸ hxS).1, hxb⟩)
      (fun x hx ↦ Set.mem_singleton_iff.mp hx ▸ ⟨hb0, S.zero_mem⟩)⟩

/-- Proposition `de3`: if $A \subseteq (\mathbb{Z}/p\mathbb{Z})^3$ weakly pd-tiles
$(\mathbb{Z}/p\mathbb{Z})^3$ via $1_A * h_1 = 1_G$, then either $A$ tiles
$(\mathbb{Z}/p\mathbb{Z})^3$ properly, or all four functions $(f, h, \widehat{f}, \widehat{h})$
of the averaged complementary 4-tuple are dispersive. -/
theorem isAddTile_or_isDispersive_of_isWeakPdTiling_three {p : ℕ} [Fact p.Prime]
    {A : Finset (Fin 3 → ZMod p)} {h₁ : (Fin 3 → ZMod p) → ℝ} (hA : A.IsWeakPdTiling h₁) :
    A.IsAddTile ∨
      (IsDispersive (aveLeft p A) ∧
        IsDispersive (aveRight p h₁) ∧
        IsDispersive (fun t ↦ AddChar.realDftRe (aveLeft p A) (ZMod.stdAddCharVec t)) ∧
        IsDispersive (fun t ↦ AddChar.realDftRe (aveRight p h₁) (ZMod.stdAddCharVec t))) := by
  let f := aveLeft p A; let h := aveRight p h₁
  let fHat := fun t ↦ AddChar.realDftRe f (ZMod.stdAddCharVec t)
  let hHat := fun t ↦ AddChar.realDftRe h (ZMod.stdAddCharVec t)
  by_cases hdisp : IsDispersive f ∧ IsDispersive h ∧ IsDispersive fHat ∧ IsDispersive hHat
  · exact Or.inr hdisp
  left
  by_cases huniv : Function.support f = Set.univ ∨ Function.support h = Set.univ ∨
      Function.support fHat = Set.univ ∨ Function.support hHat = Set.univ
  · exact isAddTile_of_isWeakPdTiling_of_support_eq_univ hA huniv
  push Not at huniv; rcases huniv with ⟨hf_univ, hh_univ, hfHat_univ, hhHat_univ⟩
  have hq : IsComplementaryQuadruple f h fHat hHat := isComplementaryQuadruple_aveLeft_aveRight hA
  have hfHat0_eq : fHat 0 = (A.card : ℝ) :=
    (isComplementaryQuadruple_aveLeft_aveRight_dft_zero hA).1
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have h2a : (∃ S ∈ planesThree p, Function.support f ∩ (S : Set _) = {0}) → A.IsAddTile :=
    fun ⟨S, hS, hinter⟩ ↦ isAddTile_of_card_eq_prime_of_support_aveLeft_ne_univ hA.nonempty
      (hfHat0_eq ▸ dft_zero_left_eq_prime_of_support_inter_plane hq hf_univ hfHat_univ hS hinter)
      hf_univ hfHat_univ
  have h2b : (∃ S ∈ planesThree p, Function.support h ∩ (S : Set _) = {0}) → A.IsAddTile := by
    rintro ⟨S, hS, hinter⟩
    have hm := hq.dft_zero_mul_eq
    rw [dft_zero_left_eq_prime_of_support_inter_plane hq.symm hh_univ hhHat_univ hS hinter,
      hfHat0_eq] at hm
    exact isAddTile_of_card_eq_sq_of_support_aveLeft_ne_univ hA.nonempty
      (mul_right_cancel₀ (ne_of_gt hp_pos) (hm.trans (by ring))) hf_univ
  have h2c : (∃ S ∈ planesThree p, Function.support fHat ∩ (S : Set _) = {0}) → A.IsAddTile := by
    rintro ⟨S, hS, hinter⟩
    have hh0 := dft_zero_left_eq_prime_of_support_inter_plane hq.dual
      (by rwa [support_const_smul_eq (inv_ne_zero (ne_of_gt hq.dft_zero_left_pos))])
      (by rwa [support_const_smul_eq (ne_of_gt hq.symm.dft_zero_left_pos)]) hS
      (by rwa [support_const_smul_eq (inv_ne_zero (ne_of_gt hq.dft_zero_left_pos))])
    rw [Pi.smul_apply, smul_eq_mul, hq.apply_zero_left, mul_one] at hh0
    have hm := hq.dft_zero_mul_eq; rw [hh0, hfHat0_eq] at hm
    exact isAddTile_of_card_eq_sq_of_support_aveLeft_ne_univ hA.nonempty
      (mul_right_cancel₀ (ne_of_gt hp_pos) (hm.trans (by ring))) hf_univ
  have h2d : (∃ S ∈ planesThree p, Function.support hHat ∩ (S : Set _) = {0}) → A.IsAddTile := by
    rintro ⟨S, hS, hinter⟩
    have hf0 := dft_zero_left_eq_prime_of_support_inter_plane hq.dual.symm
      (by rwa [support_const_smul_eq (inv_ne_zero (ne_of_gt hq.symm.dft_zero_left_pos))])
      (by rwa [support_const_smul_eq (ne_of_gt hq.dft_zero_left_pos)]) hS
      (by rwa [support_const_smul_eq (inv_ne_zero (ne_of_gt hq.symm.dft_zero_left_pos))])
    rw [Pi.smul_apply, smul_eq_mul, hq.apply_zero_right, mul_one, hfHat0_eq] at hf0
    exact isAddTile_of_card_eq_prime_of_support_aveLeft_ne_univ hA.nonempty hf0 hf_univ hfHat_univ
  by_cases hf_disp : IsDispersive f
  · by_cases hh_disp : IsDispersive h
    · by_cases hfHat_disp : IsDispersive fHat
      · exact (plane_zero_inter_of_not_isDispersive hq.symm.support_dft_inter
          (ne_of_gt hq.dft_zero_left_pos)
          fun hhHat_disp ↦ hdisp ⟨hf_disp, hh_disp, hfHat_disp, hhHat_disp⟩).elim h2d h2c
      · exact (plane_zero_inter_of_not_isDispersive hq.support_dft_inter
          (ne_of_gt hq.symm.dft_zero_left_pos) hfHat_disp).elim h2c h2d
    · exact (plane_zero_inter_of_not_isDispersive hq.symm.support_inter
        (by rw [hq.apply_zero_left]; exact one_ne_zero) hh_disp).elim h2b h2a
  · exact (plane_zero_inter_of_not_isDispersive hq.support_inter
      (by rw [hq.apply_zero_right]; exact one_ne_zero) hf_disp).elim h2a h2b

/-- Spectral-set dichotomy in $(\mathbb{Z}/p\mathbb{Z})^3$: any nonempty spectral set
$A \subseteq (\mathbb{Z}/p\mathbb{Z})^3$ either tiles $(\mathbb{Z}/p\mathbb{Z})^3$, or admits an
averaged complementary 4-tuple $(f, h, \widehat{f}, \widehat{h})$ in which all four functions are
dispersive. -/
theorem isAddTile_or_isDispersive_of_isSpectral_three {p : ℕ} [Fact p.Prime]
    {A : Finset (Fin 3 → ZMod p)} (hspec : A.IsSpectral) (hA : A.Nonempty) :
    A.IsAddTile ∨
      ∃ h fHat hHat : (Fin 3 → ZMod p) → ℝ,
        IsComplementaryQuadruple (aveLeft p A) h fHat hHat ∧
          fHat 0 = (A.card : ℝ) ∧ hHat 0 = (p : ℝ) ^ 3 / (A.card : ℝ) ∧
          IsDispersive (aveLeft p A) ∧ IsDispersive h ∧
          IsDispersive fHat ∧ IsDispersive hHat := by
  obtain ⟨h₁, hw⟩ :=
    (Finset.isWeakPdTile_iff A).mp (isWeakPdTile_of_isSpectral_of_nonempty hspec hA)
  rcases isAddTile_or_isDispersive_of_isWeakPdTiling_three hw with htile | hdisp
  · exact Or.inl htile
  · obtain ⟨hd0_f, hd0_h⟩ := isComplementaryQuadruple_aveLeft_aveRight_dft_zero hw
    exact Or.inr ⟨aveRight p h₁, _, _, isComplementaryQuadruple_aveLeft_aveRight hw,
      hd0_f, hd0_h, hdisp.1, hdisp.2.1, hdisp.2.2.1, hdisp.2.2.2⟩

end PropositionDe3

/-! ### Dispersive Line-Sum Representation (`\eqref{disp}`) -/

section DispersiveLineRepresentation

/-- Line-sum representation `\eqref{disp}` on $(\mathbb{Z}/p\mathbb{Z})^3$: $g = \sum_L d_L 1_L +
m \delta_0$ with $d_L \ge 0$, $\exists L, d_L > 0$, $m < 0$, and the positive-weight lines
covering no 2-dimensional plane. -/
def HasDispersiveLineDecomp {p : ℕ} [Fact p.Prime] (g : (Fin 3 → ZMod p) → ℝ) : Prop :=
  ∃ (d : Submodule (ZMod p) (Fin 3 → ZMod p) → ℝ) (m : ℝ),
    (∀ L ∈ linesThree p, 0 ≤ d L) ∧ (∃ L ∈ linesThree p, 0 < d L) ∧ m < 0 ∧
    (∀ S ∈ planesThree p,
      ¬ ((S : Set (Fin 3 → ZMod p)) ⊆
        ⋃ L ∈ (linesThree p).filter (fun L ↦ 0 < d L), (L : Set (Fin 3 → ZMod p)))) ∧
    g = (∑ L ∈ linesThree p, d L • Set.indicator (L : Set (Fin 3 → ZMod p)) 1) +
      m • Set.indicator ({0} : Set (Fin 3 → ZMod p)) 1 ∧
    g = (∑ L ∈ (linesThree p).filter (fun L ↦ 0 < d L),
        d L • Set.indicator (L : Set (Fin 3 → ZMod p)) 1) +
      m • Set.indicator ({0} : Set (Fin 3 → ZMod p)) 1

theorem hasDispersiveLineDecomp_def {p : ℕ} [Fact p.Prime] (g : (Fin 3 → ZMod p) → ℝ) :
    HasDispersiveLineDecomp g =
      ∃ (d : Submodule (ZMod p) (Fin 3 → ZMod p) → ℝ) (m : ℝ),
        (∀ L ∈ linesThree p, 0 ≤ d L) ∧ (∃ L ∈ linesThree p, 0 < d L) ∧ m < 0 ∧
        (∀ S ∈ planesThree p,
          ¬ ((S : Set (Fin 3 → ZMod p)) ⊆
            ⋃ L ∈ (linesThree p).filter (fun L ↦ 0 < d L), (L : Set (Fin 3 → ZMod p)))) ∧
        g = (∑ L ∈ linesThree p, d L • Set.indicator (L : Set (Fin 3 → ZMod p)) 1) +
          m • Set.indicator ({0} : Set (Fin 3 → ZMod p)) 1 ∧
        g = (∑ L ∈ (linesThree p).filter (fun L ↦ 0 < d L),
            d L • Set.indicator (L : Set (Fin 3 → ZMod p)) 1) +
          m • Set.indicator ({0} : Set (Fin 3 → ZMod p)) 1 := by rfl

@[simp, grind =]
theorem hasDispersiveLineDecomp_iff {p : ℕ} [Fact p.Prime] (g : (Fin 3 → ZMod p) → ℝ) :
    HasDispersiveLineDecomp g ↔
      ∃ (d : Submodule (ZMod p) (Fin 3 → ZMod p) → ℝ) (m : ℝ),
        (∀ L ∈ linesThree p, 0 ≤ d L) ∧ (∃ L ∈ linesThree p, 0 < d L) ∧ m < 0 ∧
        (∀ S ∈ planesThree p,
          ¬ ((S : Set (Fin 3 → ZMod p)) ⊆
            ⋃ L ∈ (linesThree p).filter (fun L ↦ 0 < d L), (L : Set (Fin 3 → ZMod p)))) ∧
        g = (∑ L ∈ linesThree p, d L • Set.indicator (L : Set (Fin 3 → ZMod p)) 1) +
          m • Set.indicator ({0} : Set (Fin 3 → ZMod p)) 1 ∧
        g = (∑ L ∈ (linesThree p).filter (fun L ↦ 0 < d L),
            d L • Set.indicator (L : Set (Fin 3 → ZMod p)) 1) +
          m • Set.indicator ({0} : Set (Fin 3 → ZMod p)) 1 := by exact Iff.rfl

/-- General dispersive line-sum normal form (`\eqref{disp}`): any nonnegative ray-type function
$g \colon (\mathbb{Z}/p\mathbb{Z})^3 \to \mathbb{R}$ with $g(0) > 0$ and both $g$ and $\widehat{g}$
dispersive has a `HasDispersiveLineDecomp`. -/
theorem dispersive_rayType_line_decomp {p : ℕ} [Fact p.Prime]
    {g : (Fin 3 → ZMod p) → ℝ} (hg_ray : IsRayType g) (hg_nn : ∀ x, 0 ≤ g x)
    (hg0 : 0 < g 0) (hg_disp : IsDispersive g)
    (hgHat_disp : IsDispersive (fun t ↦ AddChar.realDftRe g (ZMod.stdAddCharVec t))) :
    HasDispersiveLineDecomp g := by
  obtain ⟨c, d, m, hc_nn, hd_nn, hm_np, hg_eq⟩ :=
    rayType_decomp_of_support_ne_univ hg_ray hg_nn hg0
      hg_disp.support_ne_univ hgHat_disp.support_ne_univ
  have hg_punc {x : Fin 3 → ZMod p} (hx0 : x ≠ 0) :
      g x = (∑ S ∈ planesThree p, c S * Set.indicator (S : Set (Fin 3 → ZMod p)) 1 x) +
        (∑ L ∈ linesThree p, d L * Set.indicator (L : Set (Fin 3 → ZMod p)) 1 x) := by
    have h := congrFun hg_eq x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply] at h
    rw [h, Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hx0), mul_zero, add_zero]
  have hc_zero : ∀ S ∈ planesThree p, c S = 0 := fun S hS ↦ by
    by_contra hne
    have hpos : 0 < c S := lt_of_le_of_ne (hc_nn S hS) (Ne.symm hne)
    obtain ⟨_, ⟨x, hxS, hgx0⟩⟩ :=
      (isDispersive_iff_of_apply_zero_ne_zero (ne_of_gt hg0)).mp hg_disp S
        ((mem_planesThree_iff S).mp hS)
    have hgx := hg_punc (x := x) (by rintro rfl; linarith)
    have hleS := Finset.single_le_sum (fun S' hS' ↦ indicator_mul_nonneg S' (hc_nn S' hS') x) hS
    have hL_nn := Finset.sum_nonneg fun L hL ↦ indicator_mul_nonneg L (hd_nn L hL) x
    have hxS' : x ∈ (S : Set (Fin 3 → ZMod p)) := hxS
    rw [Set.indicator_of_mem hxS', Pi.one_apply, mul_one] at hleS; linarith
  have hg_lines : g = (∑ L ∈ linesThree p, d L • Set.indicator (L : Set (Fin 3 → ZMod p)) 1) +
      m • Set.indicator ({0} : Set (Fin 3 → ZMod p)) 1 := by
    rw [hg_eq, Finset.sum_eq_zero fun S hS ↦ by rw [hc_zero S hS, zero_smul], zero_add]
  have hg_posLines : g =
      (∑ L ∈ (linesThree p).filter (fun L ↦ 0 < d L),
        d L • Set.indicator (L : Set (Fin 3 → ZMod p)) 1) +
      m • Set.indicator ({0} : Set (Fin 3 → ZMod p)) 1 := by
    rw [hg_lines]; congr 1
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun L hL hnot ↦ ?_).symm
    rw [le_antisymm (not_lt.mp fun hp ↦ hnot (Finset.mem_filter.mpr ⟨hL, hp⟩)) (hd_nn L hL),
      zero_smul]
  have hex_pos : ∃ L ∈ linesThree p, 0 < d L := by
    by_contra hall; push Not at hall
    have h0 := congrFun hg_lines 0
    have hL0 : (∑ L ∈ linesThree p,
        d L • Set.indicator (L : Set (Fin 3 → ZMod p)) (1 : (Fin 3 → ZMod p) → ℝ)) 0 = 0 := by
      rw [sum_submodules_zero_apply]
      exact Finset.sum_eq_zero fun L hL ↦ le_antisymm (hall L hL) (hd_nn L hL)
    simp only [Pi.add_apply, hL0, zero_add, Pi.smul_apply, smul_eq_mul,
      Set.mem_singleton_iff, Set.indicator_of_mem, Pi.one_apply, mul_one] at h0
    linarith
  have hnocover : ∀ S ∈ planesThree p,
      ¬ ((S : Set (Fin 3 → ZMod p)) ⊆
        ⋃ L ∈ (linesThree p).filter (fun L ↦ 0 < d L), (L : Set (Fin 3 → ZMod p))) :=
    fun S hS hcov ↦ by
      obtain ⟨_, ⟨x, hxS, hgx0⟩⟩ :=
        (isDispersive_iff_of_apply_zero_ne_zero (ne_of_gt hg0)).mp hg_disp S
          ((mem_planesThree_iff S).mp hS)
      obtain ⟨L₀, hL₀_filt, hxL₀⟩ := Set.mem_iUnion₂.mp (hcov hxS)
      rcases Finset.mem_filter.mp hL₀_filt with ⟨hL₀, hdL₀_pos⟩
      have hgx := hg_punc (x := x) (by rintro rfl; linarith)
      have hS_nn := Finset.sum_nonneg fun S' hS' ↦ indicator_mul_nonneg S' (hc_nn S' hS') x
      have hleL := Finset.single_le_sum (fun L hL ↦ indicator_mul_nonneg L (hd_nn L hL) x) hL₀
      rw [Set.indicator_of_mem hxL₀, Pi.one_apply, mul_one] at hleL; linarith
  have hm_lt : m < 0 := by
    rcases lt_or_eq_of_le hm_np with hlt | hm0
    · exact hlt
    · obtain ⟨L₀, hL₀, hdL₀_pos⟩ := hex_pos
      have hS' : L₀.dotOrthogonal ∈ planesThree p := (dotOrthogonal_mem_planesThree_iff L₀).mpr hL₀
      have hgHat0_pos : 0 < AddChar.realDftRe g (ZMod.stdAddCharVec 0) := by
        rw [ZMod.stdAddCharVec_zero, AddChar.realDftRe_apply_zero_char]
        linarith [Finset.single_le_sum (fun x _ ↦ hg_nn x) (Finset.mem_univ 0)]
      obtain ⟨_, ⟨t, htS', hgHat_t0⟩⟩ :=
        (isDispersive_iff_of_apply_zero_ne_zero (ne_of_gt hgHat0_pos)).mp hgHat_disp
          L₀.dotOrthogonal ((mem_planesThree_iff _).mp hS')
      have hdft_t := dft_ne_zero_rayType_decomp hg_eq (by rintro rfl; linarith : t ≠ 0)
      rw [hgHat_t0, Finset.sum_eq_zero fun S hS ↦ by simp [hc_zero S hS], hm0, zero_add, add_zero]
        at hdft_t
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
      let term : Submodule (ZMod p) (Fin 3 → ZMod p) → ℝ := fun L ↦
        @ite ℝ (t ∈ L.dotOrthogonal) (Classical.propDecidable _) ((p : ℝ) * d L) 0
      have hle_L₀ : term L₀ ≤ ∑ L ∈ linesThree p, term L :=
        Finset.single_le_sum (fun L hL ↦ by
          dsimp only [term]
          by_cases ht_in : t ∈ L.dotOrthogonal <;> simp [ht_in, mul_nonneg hp_pos.le (hd_nn L hL)])
          hL₀
      dsimp only [term] at hle_L₀; simp only [htS', ↓reduceIte] at hle_L₀
      linarith [mul_pos hp_pos hdL₀_pos]
  exact ⟨d, m, hd_nn, hex_pos, hm_lt, hnocover, hg_lines, hg_posLines⟩

private lemma hasDispersiveLineDecomp_smul {p : ℕ} [Fact p.Prime]
    {a : ℝ} (ha : 0 < a) {g : (Fin 3 → ZMod p) → ℝ} (hg : HasDispersiveLineDecomp g) :
    HasDispersiveLineDecomp (a • g) := by
  obtain ⟨d, m, hd_nn, hex_pos, hm_lt, hnocover, hg1, hg2⟩ := hg
  have hfilt : (linesThree p).filter (fun L ↦ 0 < a * d L) =
      (linesThree p).filter (fun L ↦ 0 < d L) := by
    ext L; simp only [Finset.mem_filter, and_congr_right_iff]
    exact fun _ ↦ mul_pos_iff_of_pos_left ha
  refine ⟨fun L ↦ a * d L, a * m, fun L hL ↦ mul_nonneg ha.le (hd_nn L hL),
    let ⟨L, hL, hd⟩ := hex_pos; ⟨L, hL, mul_pos ha hd⟩, mul_neg_of_pos_of_neg ha hm_lt,
    fun S hS ↦ by rw [hfilt]; exact hnocover S hS, ?_, ?_⟩
  · rw [hg1, smul_add, Finset.smul_sum, smul_smul]
    congr 1; exact Finset.sum_congr rfl fun L _ ↦ by rw [smul_smul]
  · rw [hg2, hfilt, smul_add, Finset.smul_sum, smul_smul]
    congr 1; exact Finset.sum_congr rfl fun L _ ↦ by rw [smul_smul]

private lemma dispersive_complementaryQuadruple_left_decomp {p : ℕ} [Fact p.Prime]
    {f h fHat hHat : (Fin 3 → ZMod p) → ℝ} (hq : IsComplementaryQuadruple f h fHat hHat)
    (hf : IsDispersive f) (hfHat : IsDispersive fHat) : HasDispersiveLineDecomp f :=
  dispersive_rayType_line_decomp hq.isRayType_left hq.nonneg_left
    (by linarith [hq.apply_zero_left]) hf (by rw [hq.dft_left_eq.symm]; exact hfHat)

/-- Dispersive complementary 4-tuple representation (`\eqref{disp}`): if $(f, h, \widehat{f},
\widehat{h})$ is a complementary 4-tuple on $(\mathbb{Z}/p\mathbb{Z})^3$ whose components are
dispersive, then each of $f, h, \widehat{f}, \widehat{h}$ admits a `HasDispersiveLineDecomp`. -/
theorem dispersive_complementaryQuadruple_line_decomp {p : ℕ} [Fact p.Prime]
    {f h fHat hHat : (Fin 3 → ZMod p) → ℝ} (hq : IsComplementaryQuadruple f h fHat hHat)
    (hf : IsDispersive f) (hh : IsDispersive h)
    (hfHat : IsDispersive fHat) (hhHat : IsDispersive hHat) :
    HasDispersiveLineDecomp f ∧ HasDispersiveLineDecomp h ∧
      HasDispersiveLineDecomp fHat ∧ HasDispersiveLineDecomp hHat := by
  have hf0_pos : 0 < fHat 0 := hq.dft_zero_left_pos
  have hh0_pos : 0 < hHat 0 := hq.symm.dft_zero_left_pos
  have hf_dual : HasDispersiveLineDecomp ((fHat 0)⁻¹ • fHat) :=
    dispersive_complementaryQuadruple_left_decomp hq.dual
      ((isDispersive_smul_iff (inv_ne_zero (ne_of_gt hf0_pos)) fHat).mpr hfHat)
      ((isDispersive_smul_iff (ne_of_gt hh0_pos) f).mpr hf)
  have hh_dual : HasDispersiveLineDecomp ((hHat 0)⁻¹ • hHat) :=
    dispersive_complementaryQuadruple_left_decomp hq.dual.symm
      ((isDispersive_smul_iff (inv_ne_zero (ne_of_gt hh0_pos)) hHat).mpr hhHat)
      ((isDispersive_smul_iff (ne_of_gt hf0_pos) h).mpr hh)
  have hfHat_eq : fHat = fHat 0 • ((fHat 0)⁻¹ • fHat) := by
    rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hf0_pos), one_smul]
  have hhHat_eq : hHat = hHat 0 • ((hHat 0)⁻¹ • hHat) := by
    rw [smul_smul, mul_inv_cancel₀ (ne_of_gt hh0_pos), one_smul]
  exact ⟨dispersive_complementaryQuadruple_left_decomp hq hf hfHat,
    dispersive_complementaryQuadruple_left_decomp hq.symm hh hhHat,
    hfHat_eq ▸ hasDispersiveLineDecomp_smul hf0_pos hf_dual,
    hhHat_eq ▸ hasDispersiveLineDecomp_smul hh0_pos hh_dual⟩

end DispersiveLineRepresentation

/-! ### Concrete Witness on $(\mathbb{Z}/3\mathbb{Z})^3$ -/

section ConcreteWitness

/-- Concrete witness on $(\mathbb{Z}/3\mathbb{Z})^3$ inhabiting the tiling branch of Proposition
`de3`: the first coordinate line $L_0 = \mathrm{span}\{e_0\}$ tiles $(\mathbb{Z}/3\mathbb{Z})^3$
with its orthogonal plane $S_0 = L_0^\perp$, weakly pd-tiles $(\mathbb{Z}/3\mathbb{Z})^3$, and has
non-dispersive averaged profile $\mathrm{aveLeft}_3(L_0)$. -/
theorem exists_coordLine_addTile_not_isDispersive_zmod3 :
    ∃ A B : Finset (Fin 3 → ZMod 3),
      A.card = 3 ∧ B.card = 9 ∧ A.IsAddTiling B ∧ A.IsAddTile ∧ A.IsWeakPdTile ∧
        ¬ IsDispersive (aveLeft 3 A) := by
  let e₀ : Fin 3 → ZMod 3 := ![(1 : ZMod 3), 0, 0]
  have he₀_ne : e₀ ≠ 0 := fun h0 ↦
    (one_ne_zero : (1 : ZMod 3) ≠ 0) (by simpa [e₀] using congrFun h0 0)
  let L₀ : Submodule (ZMod 3) (Fin 3 → ZMod 3) := Submodule.span (ZMod 3) {e₀}
  let S₀ : Submodule (ZMod 3) (Fin 3 → ZMod 3) := L₀.dotOrthogonal
  have hL₀_line : L₀ ∈ linesThree 3 :=
    (mem_linesThree_iff L₀).mpr (Submodule.finrank_span_singleton he₀_ne)
  have hS₀_plane : S₀ ∈ planesThree 3 := (dotOrthogonal_mem_planesThree_iff L₀).mpr hL₀_line
  let A : Finset (Fin 3 → ZMod 3) := (L₀ : Set (Fin 3 → ZMod 3)).toFinite.toFinset
  let B : Finset (Fin 3 → ZMod 3) := (S₀ : Set (Fin 3 → ZMod 3)).toFinite.toFinset
  have hA_card : A.card = 3 := by
    rw [card_toFinset_submodule' L₀, Submodule.card_submodule_eq_pow_finrank,
      (mem_linesThree_iff L₀).mp hL₀_line, pow_one]
  have hB_card : B.card = 9 := by
    rw [card_toFinset_submodule' S₀, Submodule.card_submodule_eq_pow_finrank,
      (mem_planesThree_iff S₀).mp hS₀_plane]; norm_num
  have hdisj : ((A : Set (Fin 3 → ZMod 3)) - (A : Set (Fin 3 → ZMod 3))) ∩
      (S₀ : Set (Fin 3 → ZMod 3)) ⊆ {0} := by
    rintro x ⟨hx_sub, hxS₀⟩
    rcases Set.mem_sub.mp hx_sub with ⟨a₁, ha₁, a₂, ha₂, rfl⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
      (L₀.sub_mem ((Set.Finite.mem_toFinset _).mp ha₁) ((Set.Finite.mem_toFinset _).mp ha₂))
    have hdot : e₀ ⬝ᵥ (c • e₀) = 0 := hc ▸ hxS₀ e₀ (Submodule.mem_span_singleton_self e₀)
    have hc0 : c = 0 := by simpa [e₀, Fin.sum_univ_three, dotProduct] using hdot
    simp [← hc, hc0]
  have htil : A.IsAddTiling B := isAddTiling_toFinset_submodule_of_sub_inter hdisj
    (by rw [hA_card, ← card_toFinset_submodule' S₀, hB_card]; norm_num)
  have htile : A.IsAddTile := (Finset.isAddTile_iff A).mpr ⟨B, htil⟩
  have hB_ne : B.Nonempty := Finset.card_pos.mp (by omega)
  have hnot_disp : ¬ IsDispersive (aveLeft 3 A) := fun hdisp ↦ by
    have hinter := support_aveLeft_inter_support htil.isWeakPdTiling
    rw [support_autocorr_indicator hB_ne] at hinter
    have hB_sub : (B : Set (Fin 3 → ZMod 3)) - (B : Set (Fin 3 → ZMod 3)) =
        (S₀ : Set (Fin 3 → ZMod 3)) := by
      ext x; refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
      · rcases Set.mem_sub.mp hx with ⟨b₁, hb₁, b₂, hb₂, rfl⟩
        exact S₀.sub_mem ((Set.Finite.mem_toFinset _).mp hb₁) ((Set.Finite.mem_toFinset _).mp hb₂)
      · exact ⟨x, (Set.Finite.mem_toFinset _).mpr hx, 0,
          (Set.Finite.mem_toFinset _).mpr S₀.zero_mem, sub_zero x⟩
    rw [hB_sub] at hinter
    exact ((isDispersive_iff (aveLeft 3 A)).mp hdisp S₀ ((mem_planesThree_iff S₀).mp hS₀_plane)).1
      hinter
  exact ⟨A, B, hA_card, hB_card, htil, htile, htile.isWeakPdTile, hnot_disp⟩

end ConcreteWitness

end Papers.arxiv_2212_05513
