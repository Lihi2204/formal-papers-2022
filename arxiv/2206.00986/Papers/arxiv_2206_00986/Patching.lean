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

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2206_00986.ConvexJoin
public import Papers.arxiv_2206_00986.Differentiable
public import Papers.arxiv_2206_00986.Subalgebras
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Separation.Basic
import Papers.arxiv_2206_00986.BanachAlgebra
import Papers.arxiv_2206_00986.VariationFactor

/-!
# Locality of Absolute Continuity and the Patching Lemma

Locality theory for planar absolutely continuous functions $AC(\sigma)$ (`arXiv:2206.00986v1`,
Section 4), proved under standard Lean axioms: zero-extension of functions in $AC(R \cap \sigma)$
supported in the interior of a closed rectangle $R$ to $\sigma$, characterization of $AC(\sigma)$
via compact relative neighbourhoods of every point of $\sigma$ (the Patching Lemma), and
decomposition of $AC(\sigma)$ across disjoint compact subsets $\sigma = \sigma_1 \cup \sigma_2$.

## Main declarations

* `zeroExtendFromInter`, `zeroExtendFromInter_apply_of_mem`,
  `zeroExtendFromInter_apply_of_notMem`:
  zero-extension $\tilde{g} : \sigma \to \mathbb{C}$ of a function
  $g : R \cap \sigma \to \mathbb{C}$ outside $R \cap \sigma$.
* `memPlanarAC_zeroExtendFromInter`, `zeroExtendPlanarAC`,
  `memPlanarAC_zeroExtendFromInter_of_isPlanarRectangle`,
  `zeroExtendPlanarACOfPlanarRectangle`:
  if $\sigma \subseteq \mathbb{C}$ is compact, $R \subseteq \mathbb{C}$ is a closed rectangle
  (axis-aligned or rotated), $g \in AC(R \cap \sigma)$, and
  $\mathrm{supp}(g) \subseteq \mathrm{int}(R)$, then $\tilde{g} \in AC(\sigma)$.
* `IsCompactNbhdIn.subset`, `IsCompactNbhdIn.mem`, `IsCompactNbhdIn.isCompact`,
  `isCompactNbhdIn_unitSquare_center_witness`, `joinsConvexly_realIntervals_witness`,
  `memPlanarAC_iff_forall_exists_isCompactNbhdIn`,
  `PlanarBV.mem_planarAC_iff_forall_exists_isCompactNbhdIn`:
  the Patching Lemma characterizing $f \in AC(\sigma)$ by local membership $f|_{U_x} \in AC(U_x)$
  on a compact relative neighbourhood $U_x = \sigma \cap \overline{V_x}$ of every $x \in \sigma$,
  together with non-vacuity witnesses for compact relative neighbourhoods and convex joins.
* `memPlanarAC_union_of_disjoint`, `memPlanarAC_union_iff_of_disjoint`, `planarACUnionEquivProd`,
  `memPlanarAC_indicator_left_of_disjoint`:
  gluing and direct-product decomposition $AC(\sigma_1 \cup \sigma_2) \simeq AC(\sigma_1) \times
  AC(\sigma_2)$ for disjoint compact planar sets $\sigma_1, \sigma_2 \subseteq \mathbb{C}$.

## Source correspondence

* `acbv-sigma-arxiv_A.tex` (`arXiv:2206.00986v1`, Section 4):
  * Compact relative neighbourhood definition (`L1305`): `IsCompactNbhdIn`,
    `IsCompactNbhdIn.subset`, `IsCompactNbhdIn.mem`, `IsCompactNbhdIn.isCompact`.
  * `ext-gen` (`L1317–1466`): `zeroExtendFromInter`, `memPlanarAC_zeroExtendFromInter`,
    `zeroExtendPlanarAC`, `memPlanarAC_zeroExtendFromInter_of_isPlanarRectangle`,
    `zeroExtendPlanarACOfPlanarRectangle`.
  * `patching-lemma` (`L1311–1313`, `L1469–1483`):
    `isCompactNbhdIn_unitSquare_center_witness`, `joinsConvexly_realIntervals_witness`,
    `memPlanarAC_iff_forall_exists_isCompactNbhdIn`,
    `PlanarBV.mem_planarAC_iff_forall_exists_isCompactNbhdIn`.
  * `disjoint` (`L1485–1487`): `memPlanarAC_union_of_disjoint`,
    `memPlanarAC_union_iff_of_disjoint`, `planarACUnionEquivProd`,
    `memPlanarAC_indicator_left_of_disjoint`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2206_00986

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal

/-! ### Zero-extension from `R ∩ σ` to `σ` -/

/-- Zero-extension of `g : ↥(R ∩ σ) → ℂ` to `σ`, equal to `g` on `R ∩ σ` and `0` on `σ \ R`. -/
def zeroExtendFromInter {σ R : Set ℂ} (g : ↥(R ∩ σ) → ℂ) : σ → ℂ :=
  fun z ↦ by classical exact if hz : z.1 ∈ R then g ⟨z.1, hz, z.2⟩ else 0

theorem zeroExtendFromInter_def {σ R : Set ℂ} (g : ↥(R ∩ σ) → ℂ) :
    zeroExtendFromInter g =
      fun z : σ ↦ by classical exact if hz : z.1 ∈ R then g ⟨z.1, hz, z.2⟩ else 0 := by
  rfl

@[simp, grind =]
theorem zeroExtendFromInter_apply_of_mem {σ R : Set ℂ} (g : ↥(R ∩ σ) → ℂ) {z : σ}
    (hz : z.1 ∈ R) :
    zeroExtendFromInter g z = g ⟨z.1, hz, z.2⟩ := by
  classical
  simp [zeroExtendFromInter, hz]

@[simp, grind =]
theorem zeroExtendFromInter_apply_of_notMem {σ R : Set ℂ} (g : ↥(R ∩ σ) → ℂ) {z : σ}
    (hz : z.1 ∉ R) :
    zeroExtendFromInter g z = 0 := by
  classical
  simp [zeroExtendFromInter, hz]

@[simp, grind =]
theorem zeroExtendFromInter_zero {σ R : Set ℂ} :
    zeroExtendFromInter (0 : ↥(R ∩ σ) → ℂ) = 0 := by
  ext z
  by_cases hz : z.1 ∈ R <;> simp [hz]

@[simp, grind =]
theorem zeroExtendFromInter_add {σ R : Set ℂ} (g₁ g₂ : ↥(R ∩ σ) → ℂ) :
    zeroExtendFromInter (g₁ + g₂) = zeroExtendFromInter g₁ + zeroExtendFromInter g₂ := by
  ext z
  by_cases hz : z.1 ∈ R <;> simp [hz]

@[simp, grind =]
theorem zeroExtendFromInter_neg {σ R : Set ℂ} (g : ↥(R ∩ σ) → ℂ) :
    zeroExtendFromInter (-g) = -zeroExtendFromInter g := by
  ext z
  by_cases hz : z.1 ∈ R <;> simp [hz]

@[simp, grind =]
theorem zeroExtendFromInter_sub {σ R : Set ℂ} (g₁ g₂ : ↥(R ∩ σ) → ℂ) :
    zeroExtendFromInter (g₁ - g₂) = zeroExtendFromInter g₁ - zeroExtendFromInter g₂ := by
  ext z
  by_cases hz : z.1 ∈ R <;> simp [hz]

@[simp, grind =]
theorem zeroExtendFromInter_smul {σ R : Set ℂ} (c : ℂ) (g : ↥(R ∩ σ) → ℂ) :
    zeroExtendFromInter (c • g) = c • zeroExtendFromInter g := by
  ext z
  by_cases hz : z.1 ∈ R <;> simp [hz]

/-- If `F : σ → ℂ` vanishes outside `R`, then zero-extending its restriction to `R ∩ σ` recovers
`F`. -/
theorem zeroExtendFromInter_restrict_eq_of_eq_zero {σ R : Set ℂ} (F : σ → ℂ)
    (hF : ∀ z : σ, z.1 ∉ R → F z = 0) :
    zeroExtendFromInter (fun w : ↥(R ∩ σ) ↦ F ⟨w.1, w.2.2⟩) = F := by
  ext z
  by_cases hz : z.1 ∈ R
  · simp [hz]
  · rw [zeroExtendFromInter_apply_of_notMem _ hz, hF z hz]

/-! ### Zero-extension lemma for closed rectangles -/

private def mkRectComplex (x y : ℝ) : ℂ :=
  (x : ℂ) + (y : ℂ) * Complex.I

@[simp] private lemma mkRectComplex_re (x y : ℝ) : (mkRectComplex x y).re = x := by
  simp [mkRectComplex]

@[simp] private lemma mkRectComplex_im (x y : ℝ) : (mkRectComplex x y).im = y := by
  simp [mkRectComplex]

@[simp] private lemma mkRectComplex_re_im (z : ℂ) : mkRectComplex z.re z.im = z := by
  apply Complex.ext <;> simp [mkRectComplex]

private lemma interior_closedRect_eq (a b c d : ℝ) :
    interior {z : ℂ | z.re ∈ Set.Icc a b ∧ z.im ∈ Set.Icc c d} =
      {z : ℂ | z.re ∈ Set.Ioo a b ∧ z.im ∈ Set.Ioo c d} := by
  apply Subset.antisymm
  · intro z hz
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz)
    have hhalf_lt : δ / 2 < δ := half_lt_self hδ_pos
    have hhalf_pos : 0 < δ / 2 := half_pos hδ_pos
    have hz_left : z - ((δ / 2 : ℝ) : ℂ) ∈ Metric.ball z δ := by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hhalf_pos]
      exact hhalf_lt
    have hz_right : z + ((δ / 2 : ℝ) : ℂ) ∈ Metric.ball z δ := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hhalf_pos]
      exact hhalf_lt
    have hz_bot : z - ((δ / 2 : ℝ) : ℂ) * Complex.I ∈ Metric.ball z δ := by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_mul,
        Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hhalf_pos]
      exact hhalf_lt
    have hz_top : z + ((δ / 2 : ℝ) : ℂ) * Complex.I ∈ Metric.ball z δ := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I,
        mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hhalf_pos]
      exact hhalf_lt
    have h1 := (hball hz_left).1.1
    have h2 := (hball hz_right).1.2
    have h3 := (hball hz_bot).2.1
    have h4 := (hball hz_top).2.2
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.sub_im, Complex.add_im,
      Complex.mul_im, Complex.I_re, Complex.I_im, mul_one, Complex.ofReal_im, zero_mul,
      add_zero] at h1 h2 h3 h4
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · refine interior_maximal
      (fun z hz ↦ ⟨Set.Ioo_subset_Icc_self hz.1, Set.Ioo_subset_Icc_self hz.2⟩) ?_
    exact (isOpen_Ioo.preimage Complex.continuous_re).inter
      (isOpen_Ioo.preimage Complex.continuous_im)

private lemma interior_unitSquare_eq :
    interior unitSquare = {z : ℂ | z.re ∈ Set.Ioo 0 1 ∧ z.im ∈ Set.Ioo 0 1} := by
  rw [unitSquare_def]
  exact interior_closedRect_eq 0 1 0 1

private lemma isOpen_interior_unitSquare_set :
    IsOpen {z : ℂ | z.re ∈ Set.Ioo (0 : ℝ) 1 ∧ z.im ∈ Set.Ioo (0 : ℝ) 1} :=
  (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_Ioo.preimage Complex.continuous_im)

private lemma exists_margin_of_isCompact_subset_openUnitSquare {K : Set ℂ} (hK : IsCompact K)
    (hK_sub : K ⊆ {z : ℂ | z.re ∈ Set.Ioo (0 : ℝ) 1 ∧ z.im ∈ Set.Ioo (0 : ℝ) 1}) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ K, δ < z.re ∧ z.re < 1 - δ ∧ δ < z.im ∧ z.im < 1 - δ := by
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · exact ⟨1 / 4, by norm_num, fun _ hz ↦ False.elim hz⟩
  · let φ : ℂ → ℝ := fun z ↦ min (min z.re (1 - z.re)) (min z.im (1 - z.im))
    have hφ_cont : Continuous φ :=
      (Complex.continuous_re.min (continuous_const.sub Complex.continuous_re)).min
        (Complex.continuous_im.min (continuous_const.sub Complex.continuous_im))
    have hφ_pos : ∀ z ∈ K, 0 < φ z := fun z hz ↦ by
      obtain ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩ := hK_sub hz
      exact lt_min (lt_min hx0 (sub_pos.mpr hx1)) (lt_min hy0 (sub_pos.mpr hy1))
    obtain ⟨z₀, hz₀, hmin⟩ := hK.exists_isMinOn hK_ne hφ_cont.continuousOn
    let δ : ℝ := φ z₀ / 2
    have hδ_pos : 0 < δ := half_pos (hφ_pos z₀ hz₀)
    refine ⟨δ, hδ_pos, fun z hz ↦ ?_⟩
    have hlt : δ < φ z := lt_of_lt_of_le (half_lt_self (hφ_pos z₀ hz₀)) (hmin hz)
    have h1 : δ < min z.re (1 - z.re) := lt_of_lt_of_le hlt (min_le_left _ _)
    have h2 : δ < min z.im (1 - z.im) := lt_of_lt_of_le hlt (min_le_right _ _)
    exact ⟨lt_of_lt_of_le h1 (min_le_left _ _),
      by linarith [lt_of_lt_of_le h1 (min_le_right _ _)],
      lt_of_lt_of_le h2 (min_le_left _ _),
      by linarith [lt_of_lt_of_le h2 (min_le_right _ _)]⟩

private lemma contDiff_mvPolyEval (P : MvPolynomial (Fin 2) ℂ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun z : ℂ ↦ MvPolynomial.eval ![(z.re : ℂ), (z.im : ℂ)] P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simpa using (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) fun _ : ℂ ↦ a)
  | add p q hp hq =>
    simpa [MvPolynomial.eval_add] using hp.add hq
  | mul_X p i hp =>
    simp only [MvPolynomial.eval_mul, MvPolynomial.eval_X]
    fin_cases i
    · simpa using hp.mul (Complex.ofRealCLM.comp Complex.reCLM).contDiff
    · simpa using hp.mul (Complex.ofRealCLM.comp Complex.imCLM).contDiff

/-! #### Sublist `S_R` and `J₁ / J₂ / J₃` curve-variation estimate -/

private def filterInter {σ : Set ℂ} (R : Set ℂ) : List σ → List ↥(R ∩ σ)
  | [] => []
  | x :: xs => by
      classical
      exact if hx : x.1 ∈ R then ⟨x.1, hx, x.2⟩ :: filterInter R xs else filterInter R xs

private lemma filterInter_map_sublist {σ : Set ℂ} (R : Set ℂ) :
    ∀ S : List σ, List.Sublist ((filterInter R S).map Subtype.val) (S.map Subtype.val)
  | [] => List.Sublist.slnil
  | x :: xs => by
    classical
    dsimp [filterInter]
    split_ifs with hx
    · exact List.Sublist.cons_cons x.1 (filterInter_map_sublist R xs)
    · exact List.Sublist.cons x.1 (filterInter_map_sublist R xs)

private def adjInsideVar {σ : Set ℂ} (R : Set ℂ) (h : σ → ℂ) : List σ → ℝ
  | [] => 0
  | [_] => 0
  | x :: y :: rest =>
      (by classical exact if x.1 ∈ R ∧ y.1 ∈ R then ‖h y - h x‖ else 0) +
        adjInsideVar R h (y :: rest)

private lemma adjInsideVar_nonneg {σ : Set ℂ} (R : Set ℂ) (h : σ → ℂ) :
    ∀ S : List σ, 0 ≤ adjInsideVar R h S
  | [] => le_rfl
  | [_] => le_rfl
  | x :: y :: rest => by
    classical
    dsimp [adjInsideVar]
    refine add_nonneg ?_ (adjInsideVar_nonneg R h (y :: rest))
    split_ifs <;> positivity

private lemma cvar_le_cvar_cons {τ : Set ℂ} (r : τ → ℂ) (w : τ) (L : List τ) :
    cvar r L ≤ cvar r (w :: L) := by
  rcases L with _ | ⟨z, tl⟩
  · simp
  · rw [cvar_cons_cons]
    linarith [norm_nonneg (r z - r w)]

private lemma adjInsideVar_le_cvar_filterInter {σ R : Set ℂ} (r : ↥(R ∩ σ) → ℂ) :
    ∀ S : List σ, adjInsideVar R (zeroExtendFromInter r) S ≤ cvar r (filterInter R S)
  | [] => by simp [adjInsideVar, filterInter]
  | [x] => by
    dsimp [adjInsideVar]
    exact cvar_nonneg r (filterInter R [x])
  | x :: y :: rest => by
    classical
    dsimp [adjInsideVar, filterInter]
    have ih := adjInsideVar_le_cvar_filterInter r (y :: rest)
    dsimp [filterInter] at ih
    by_cases hx : x.1 ∈ R <;> by_cases hy : y.1 ∈ R
    · simp only [hy, ↓reduceDIte] at ih
      simp only [hx, hy, and_self, ↓reduceIte, ↓reduceDIte,
        zeroExtendFromInter_apply_of_mem r hx, zeroExtendFromInter_apply_of_mem r hy]
      rw [cvar_cons_cons]
      linarith
    · simp only [hy, ↓reduceDIte] at ih
      simp only [hx, hy, and_false, ↓reduceIte, ↓reduceDIte, zero_add]
      exact ih.trans (cvar_le_cvar_cons r ⟨x.1, hx, x.2⟩ (filterInter R rest))
    · simp only [hy, ↓reduceDIte] at ih
      simp only [hx, hy, false_and, ↓reduceIte, ↓reduceDIte, zero_add]
      exact ih
    · simp only [hy, ↓reduceDIte] at ih
      simp only [hx, hy, false_and, ↓reduceIte, ↓reduceDIte, zero_add]
      exact ih

private lemma adjInsideVar_eq_sum_fin {σ : Set ℂ} (R : Set ℂ) (h : σ → ℂ) :
    ∀ S : List σ, adjInsideVar R h S =
      ∑ j : Fin (S.length - 1),
        by classical exact
          if S[j.val].1 ∈ R ∧ S[j.val + 1].1 ∈ R then ‖h S[j.val + 1] - h S[j.val]‖ else 0
  | [] => by simp [adjInsideVar]
  | [_] => by simp [adjInsideVar]
  | x :: y :: rest => by
    classical
    dsimp [adjInsideVar]
    rw [adjInsideVar_eq_sum_fin R h (y :: rest)]
    simp only [List.length_cons, Nat.add_one_sub_one]
    rw [Fin.sum_univ_succ]
    simp only [List.getElem_cons_zero, List.getElem_cons_succ, Fin.val_zero, Fin.val_succ]
    congr 1

private lemma strict_cross_four_lines_of_mem_subSquare_notMem_unitSquare
    {δ : ℝ} (hδ_pos : 0 < δ) {u v : ℂ}
    (hu : δ < u.re ∧ u.re < 1 - δ ∧ δ < u.im ∧ u.im < 1 - δ)
    (hv : v ∉ unitSquare) :
    (PlanarLine.vertical (δ / 2)).SOppSide u v ∨
      (PlanarLine.vertical (1 - δ / 2)).SOppSide u v ∨
      (PlanarLine.horizontal (δ / 2)).SOppSide u v ∨
      (PlanarLine.horizontal (1 - δ / 2)).SOppSide u v := by
  rw [mem_unitSquare_iff, Set.mem_Icc, Set.mem_Icc] at hv
  by_cases hvx0 : v.re < 0
  · left
    rw [PlanarLine.vertical_sOppSide_iff]
    exact mul_neg_of_pos_of_neg (by linarith [hu.1]) (by linarith)
  · by_cases hvx1 : 1 < v.re
    · right; left
      rw [PlanarLine.vertical_sOppSide_iff]
      exact mul_neg_of_neg_of_pos (by linarith [hu.2.1]) (by linarith)
    · by_cases hvy0 : v.im < 0
      · right; right; left
        rw [PlanarLine.horizontal_sOppSide_iff]
        exact mul_neg_of_pos_of_neg (by linarith [hu.2.2.1]) (by linarith)
      · have hvy1 : 1 < v.im := by
          by_contra hle
          exact hv ⟨⟨not_lt.mp hvx0, not_lt.mp hvx1⟩, ⟨not_lt.mp hvy0, not_lt.mp hle⟩⟩
        right; right; right
        rw [PlanarLine.horizontal_sOppSide_iff]
        exact mul_neg_of_neg_of_pos (by linarith [hu.2.2.2]) (by linarith)

private lemma eBVNorm_zeroExtendFromInter_unitSquare_le
    {σ : Set ℂ} {δ : ℝ} (hδ_pos : 0 < δ)
    (r : PlanarBV (unitSquare ∩ σ))
    (hr_supp : ∀ w : ↥(unitSquare ∩ σ), r w ≠ 0 →
      δ < w.1.re ∧ w.1.re < 1 - δ ∧ δ < w.1.im ∧ w.1.im < 1 - δ) :
    let h : σ → ℂ := zeroExtendFromInter (r : ↥(unitSquare ∩ σ) → ℂ)
    eSupNorm h ≤ ENNReal.ofReal r.supNorm ∧
      ePlanarVar h ≤ ENNReal.ofReal (r.variation + 4 * r.supNorm) := by
  classical
  intro h
  refine ⟨?_, ?_⟩
  · refine eSupNorm_le_iff.mpr fun z ↦ ?_
    rw [show (‖h z‖₊ : ℝ≥0∞) = ENNReal.ofReal ‖h z‖ from
      (ENNReal.ofReal_eq_coe_nnreal (norm_nonneg _)).symm]
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases hz : z.1 ∈ unitSquare
    · simpa [h, hz] using r.norm_apply_le_supNorm ⟨z.1, hz, z.2⟩
    · simpa [h, hz] using r.supNorm_nonneg
  · refine ePlanarVar_le_iff.mpr fun S hS ↦ ?_
    rcases S with _ | ⟨x₀, _ | ⟨x₁, tail⟩⟩
    · exact absurd rfl hS
    · simp only [cvar_singleton, zero_div, ENNReal.ofReal_zero, zero_le]
    · set S' : List σ := x₀ :: x₁ :: tail
      have hlen2 : 2 ≤ S'.length := by simp [S']
      have hmap_len2 : 2 ≤ (S'.map Subtype.val).length := by simpa using hlen2
      let J₃ : Finset (Fin (S'.length - 1)) :=
        Finset.univ.filter fun j : Fin (S'.length - 1) ↦
          ¬ (S'[j.val].1 ∈ unitSquare ↔ S'[j.val + 1].1 ∈ unitSquare) ∧
            h S'[j.val + 1] - h S'[j.val] ≠ 0
      have hterm_le : ∀ j : Fin (S'.length - 1),
          ‖h S'[j.val + 1] - h S'[j.val]‖ ≤
            (if S'[j.val].1 ∈ unitSquare ∧ S'[j.val + 1].1 ∈ unitSquare
              then ‖h S'[j.val + 1] - h S'[j.val]‖ else 0) +
              (if j ∈ J₃ then r.supNorm else 0) := by
        intro j
        by_cases hj0 : S'[j.val].1 ∈ unitSquare <;> by_cases hj1 : S'[j.val + 1].1 ∈ unitSquare
        · have hj_not : j ∉ J₃ := fun hm ↦
            (Finset.mem_filter.mp hm).2.1 ⟨fun _ ↦ hj1, fun _ ↦ hj0⟩
          simp [hj0, hj1, hj_not]
        · simp only [hj0, hj1, and_false, ↓reduceIte, zero_add]
          by_cases hne : h S'[j.val + 1] - h S'[j.val] = 0
          · have hj_not : j ∉ J₃ := by simp [J₃, hne]
            rw [hne, norm_zero]
            simp [hj_not]
          · have hj_mem : j ∈ J₃ :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ j, fun hiff ↦ hj1 (hiff.mp hj0), hne⟩
            rw [ite_eq_left_iff.mpr fun hmem ↦ absurd hj_mem hmem]
            simpa [h, hj0, hj1] using r.norm_apply_le_supNorm ⟨S'[j.val].1, hj0, S'[j.val].2⟩
        · simp only [hj0, hj1, false_and, ↓reduceIte, zero_add]
          by_cases hne : h S'[j.val + 1] - h S'[j.val] = 0
          · have hj_not : j ∉ J₃ := by simp [J₃, hne]
            rw [hne, norm_zero]
            simp [hj_not]
          · have hj_mem : j ∈ J₃ :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ j, fun hiff ↦ hj0 (hiff.mpr hj1), hne⟩
            rw [ite_eq_left_iff.mpr fun hmem ↦ absurd hj_mem hmem]
            simpa [h, hj0, hj1] using
              r.norm_apply_le_supNorm ⟨S'[j.val + 1].1, hj1, S'[j.val + 1].2⟩
        · have hzero : h S'[j.val + 1] - h S'[j.val] = 0 := by simp [h, hj0, hj1]
          have hj_not : j ∉ J₃ := by simp [J₃, hzero]
          simp [hj0, hj1, hj_not, hzero]
      have hcvar_split : cvar h S' ≤ adjInsideVar unitSquare h S' + (J₃.card : ℝ) * r.supNorm := by
        calc cvar h S'
            = ∑ j : Fin (S'.length - 1), ‖h S'[j.val + 1] - h S'[j.val]‖ := cvar_def h S'
          _ ≤ ∑ j : Fin (S'.length - 1),
                ((if S'[j.val].1 ∈ unitSquare ∧ S'[j.val + 1].1 ∈ unitSquare
                  then ‖h S'[j.val + 1] - h S'[j.val]‖ else 0) +
                  (if j ∈ J₃ then r.supNorm else 0)) :=
              Finset.sum_le_sum fun j _ ↦ hterm_le j
          _ = adjInsideVar unitSquare h S' + (J₃.card : ℝ) * r.supNorm := by
              rw [Finset.sum_add_distrib, ← adjInsideVar_eq_sum_fin]
              congr 1
              rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
                Finset.sum_const, nsmul_eq_mul]
      let ℓ₁ : PlanarLine := PlanarLine.vertical (δ / 2)
      let ℓ₂ : PlanarLine := PlanarLine.vertical (1 - δ / 2)
      let ℓ₃ : PlanarLine := PlanarLine.horizontal (δ / 2)
      let ℓ₄ : PlanarLine := PlanarLine.horizontal (1 - δ / 2)
      let crossSet : PlanarLine → Finset (Fin (S'.length - 1)) := fun ℓ ↦
        Finset.univ.filter fun j : Fin (S'.length - 1) ↦
          IsCrossingSegment (S'.map Subtype.val) ℓ j.val
      have hcross_card : ∀ ℓ : PlanarLine, (crossSet ℓ).card ≤ vf (S'.map Subtype.val) := by
        intro ℓ
        have heq : (crossSet ℓ).card = vfLine (S'.map Subtype.val) ℓ := by
          rw [vfLine_eq_card_filter hmap_len2]
          refine Finset.card_bij
            (fun j _ ↦ ⟨j.val, by simp⟩)
            (fun j hj ↦ by
              simp only [crossSet, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
              exact hj)
            (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
            (fun k hk ↦ ⟨⟨k.val, by simpa using k.isLt⟩, by
              simp only [crossSet, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
              exact hk, rfl⟩)
        exact heq ▸ vfLine_le_vf (S'.map Subtype.val) ℓ
      have hJ₃_sub : J₃ ⊆ crossSet ℓ₁ ∪ crossSet ℓ₂ ∪ crossSet ℓ₃ ∪ crossSet ℓ₄ := by
        intro j hj
        simp only [J₃, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        obtain ⟨hiff, hdiff_ne⟩ := hj
        have hopp : ℓ₁.SOppSide S'[j.val].1 S'[j.val + 1].1 ∨
            ℓ₂.SOppSide S'[j.val].1 S'[j.val + 1].1 ∨
            ℓ₃.SOppSide S'[j.val].1 S'[j.val + 1].1 ∨
            ℓ₄.SOppSide S'[j.val].1 S'[j.val + 1].1 := by
          by_cases hj0 : S'[j.val].1 ∈ unitSquare
          · have hj1 : S'[j.val + 1].1 ∉ unitSquare := fun h1 ↦ hiff ⟨fun _ ↦ h1, fun _ ↦ hj0⟩
            have hr_ne : r ⟨S'[j.val].1, hj0, S'[j.val].2⟩ ≠ 0 := by
              intro hr0
              apply hdiff_ne
              simp [h, hj0, hj1, hr0]
            exact strict_cross_four_lines_of_mem_subSquare_notMem_unitSquare hδ_pos
              (hr_supp _ hr_ne) hj1
          · have hj1 : S'[j.val + 1].1 ∈ unitSquare := by
              by_contra h1
              exact hiff ⟨fun h0 ↦ absurd h0 hj0, fun h1' ↦ absurd h1' h1⟩
            have hr_ne : r ⟨S'[j.val + 1].1, hj1, S'[j.val + 1].2⟩ ≠ 0 := by
              intro hr0
              apply hdiff_ne
              simp [h, hj0, hj1, hr0]
            rcases strict_cross_four_lines_of_mem_subSquare_notMem_unitSquare hδ_pos
              (hr_supp _ hr_ne) hj0 with h1 | h2 | h3 | h4
            · exact Or.inl h1.symm
            · exact Or.inr (Or.inl h2.symm)
            · exact Or.inr (Or.inr (Or.inl h3.symm))
            · exact Or.inr (Or.inr (Or.inr h4.symm))
        have hmem_cross : ∀ ℓ : PlanarLine,
            ℓ.SOppSide S'[j.val].1 S'[j.val + 1].1 → j ∈ crossSet ℓ := fun ℓ hs ↦ by
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ j, isCrossingSegment_iff _ _ _ |>.mpr ?_⟩
          refine ⟨by simpa using Nat.add_lt_of_lt_sub j.isLt, Or.inl ?_⟩
          simpa using hs
        simp only [Finset.mem_union]
        rcases hopp with h1 | h2 | h3 | h4
        · exact Or.inl (Or.inl (Or.inl (hmem_cross ℓ₁ h1)))
        · exact Or.inl (Or.inl (Or.inr (hmem_cross ℓ₂ h2)))
        · exact Or.inl (Or.inr (hmem_cross ℓ₃ h3))
        · exact Or.inr (hmem_cross ℓ₄ h4)
      have hJ₃_card : J₃.card ≤ 4 * vf (S'.map Subtype.val) := by
        calc J₃.card
            ≤ (crossSet ℓ₁ ∪ crossSet ℓ₂ ∪ crossSet ℓ₃ ∪ crossSet ℓ₄).card :=
              Finset.card_le_card hJ₃_sub
          _ ≤ ((crossSet ℓ₁ ∪ crossSet ℓ₂ ∪ crossSet ℓ₃).card + (crossSet ℓ₄).card) :=
              Finset.card_union_le _ _
          _ ≤ ((crossSet ℓ₁ ∪ crossSet ℓ₂).card + (crossSet ℓ₃).card + (crossSet ℓ₄).card) :=
              Nat.add_le_add_right (Finset.card_union_le _ _) _
          _ ≤ (crossSet ℓ₁).card + (crossSet ℓ₂).card + (crossSet ℓ₃).card +
                (crossSet ℓ₄).card :=
              Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
          _ ≤ vf (S'.map Subtype.val) + vf (S'.map Subtype.val) + vf (S'.map Subtype.val) +
                vf (S'.map Subtype.val) :=
              Nat.add_le_add
                (Nat.add_le_add (Nat.add_le_add (hcross_card ℓ₁) (hcross_card ℓ₂))
                  (hcross_card ℓ₃))
                (hcross_card ℓ₄)
          _ = 4 * vf (S'.map Subtype.val) := by omega
      have hvf_pos : 0 < (vf (S'.map Subtype.val) : ℝ) :=
        Nat.cast_pos.mpr (vf_pos_of_ne_nil (by simp [S']))
      have hadj_div : adjInsideVar unitSquare h S' / (vf (S'.map Subtype.val) : ℝ) ≤
          r.variation := by
        let S_R := filterInter unitSquare S'
        have hadj_le : adjInsideVar unitSquare h S' ≤ cvar r S_R :=
          adjInsideVar_le_cvar_filterInter r S'
        rcases hSR_eq : S_R with _ | ⟨z₀, tl⟩
        · have hc0 : cvar r S_R = 0 := by rw [hSR_eq, cvar_nil]
          have hadj0 : adjInsideVar unitSquare h S' = 0 :=
            le_antisymm (hadj_le.trans_eq hc0) (adjInsideVar_nonneg unitSquare h S')
          rw [hadj0, zero_div]
          exact r.variation_nonneg
        · have hSR_ne : S_R ≠ [] := by simp [hSR_eq]
          have hmap_ne : S_R.map Subtype.val ≠ [] := by rw [hSR_eq]; exact List.cons_ne_nil _ _
          have hvf_SR_pos : 0 < (vf (S_R.map Subtype.val) : ℝ) :=
            Nat.cast_pos.mpr (vf_pos_of_ne_nil hmap_ne)
          have hvf_mono : (vf (S_R.map Subtype.val) : ℝ) ≤ (vf (S'.map Subtype.val) : ℝ) := by
            exact_mod_cast vf_mono_sublist (filterInter_map_sublist unitSquare S')
          calc adjInsideVar unitSquare h S' / (vf (S'.map Subtype.val) : ℝ)
              ≤ cvar r S_R / (vf (S'.map Subtype.val) : ℝ) :=
                div_le_div_of_nonneg_right hadj_le hvf_pos.le
            _ ≤ cvar r S_R / (vf (S_R.map Subtype.val) : ℝ) :=
                div_le_div_of_nonneg_left (cvar_nonneg r S_R) hvf_SR_pos hvf_mono
            _ ≤ r.variation := r.cvar_div_vf_le_variation hSR_ne
      have hJ₃_div : ((J₃.card : ℝ) * r.supNorm) / (vf (S'.map Subtype.val) : ℝ) ≤
          4 * r.supNorm := by
        have hcard_real : (J₃.card : ℝ) ≤ 4 * (vf (S'.map Subtype.val) : ℝ) := by
          exact_mod_cast hJ₃_card
        calc ((J₃.card : ℝ) * r.supNorm) / (vf (S'.map Subtype.val) : ℝ)
            ≤ (4 * (vf (S'.map Subtype.val) : ℝ) * r.supNorm) / (vf (S'.map Subtype.val) : ℝ) :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_right hcard_real r.supNorm_nonneg) hvf_pos.le
          _ = 4 * r.supNorm := by
              rw [mul_right_comm, mul_div_cancel_right₀ _ hvf_pos.ne']
      refine ENNReal.ofReal_le_ofReal ?_
      calc cvar h S' / (vf (S'.map Subtype.val) : ℝ)
          ≤ (adjInsideVar unitSquare h S' + (J₃.card : ℝ) * r.supNorm) /
              (vf (S'.map Subtype.val) : ℝ) :=
            div_le_div_of_nonneg_right hcvar_split hvf_pos.le
        _ = adjInsideVar unitSquare h S' / (vf (S'.map Subtype.val) : ℝ) +
              ((J₃.card : ℝ) * r.supNorm) / (vf (S'.map Subtype.val) : ℝ) :=
            add_div _ _ _
        _ ≤ r.variation + 4 * r.supNorm := add_le_add hadj_div hJ₃_div

private lemma memPlanarAC_zeroExtendFromInter_unitSquare {σ : Set ℂ} (hσ : IsCompact σ)
    {g : ↥(unitSquare ∩ σ) → ℂ}
    (hg : MemPlanarAC (hσ.isBounded.subset Set.inter_subset_right) g)
    (hsupp : Subtype.val '' tsupport g ⊆ interior unitSquare) :
    MemPlanarAC hσ.isBounded (zeroExtendFromInter g) := by
  let σ_R : Set ℂ := unitSquare ∩ σ
  have hσR_comp : IsCompact σ_R := isCompact_unitSquare.inter_right hσ.isClosed
  have hσR_bdd : Bornology.IsBounded σ_R := hσ.isBounded.subset Set.inter_subset_right
  let K₀ : Set ℂ := Subtype.val '' tsupport g
  have hK₀_comp : IsCompact K₀ := by
    have : CompactSpace σ_R := isCompact_iff_compactSpace.mp hσR_comp
    exact (isClosed_tsupport g).isCompact.image continuous_subtype_val
  have hK₀_open : K₀ ⊆ {z : ℂ | z.re ∈ Set.Ioo (0 : ℝ) 1 ∧ z.im ∈ Set.Ioo (0 : ℝ) 1} :=
    interior_unitSquare_eq ▸ hsupp
  obtain ⟨χ, hχ_smooth, hχ_cs, _, hχ_one, hχ_supp⟩ :=
    exists_smooth_cutoff_of_isCompact_subset_isOpen hK₀_comp isOpen_interior_unitSquare_set
      hK₀_open
  obtain ⟨δ, hδ_pos, hK₁_margin⟩ :=
    exists_margin_of_isCompact_subset_openUnitSquare (hK₀_comp.union hχ_cs)
      (Set.union_subset hK₀_open hχ_supp)
  let χC : ℂ → ℂ := fun z ↦ (χ z : ℂ)
  have hχC_smooth : ContDiff ℝ (⊤ : ℕ∞) χC := Complex.ofRealCLM.contDiff.comp hχ_smooth
  have hχR_ac : MemPlanarAC hσR_bdd (fun w : σ_R ↦ χC w.1) :=
    memPlanarAC_of_memCkExt_top hσR_comp (MemCkExt.of_contDiff hχC_smooth)
  let χBV : PlanarBV σ_R := ⟨fun w ↦ χC w.1, hχR_ac.1⟩
  let gBV : PlanarBV σ_R := ⟨g, hg.1⟩
  have hχg : χBV * gBV = gBV := by
    ext w
    change χC w.1 * g w = g w
    by_cases hgw : g w = 0
    · simp [hgw]
    · have hwK₀ : w.1 ∈ K₀ := ⟨w, subset_tsupport g hgw, rfl⟩
      simp [χC, hχ_one w.1 hwK₀]
  let M : ℝ := max 1 ‖χBV‖
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have happrox : ∀ ε : ℝ, 0 < ε →
      ∃ (pExt : σ → ℂ) (rBV : PlanarBV σ_R),
        MemPlanarAC hσ.isBounded pExt ∧
        zeroExtendFromInter g = pExt + zeroExtendFromInter (rBV : σ_R → ℂ) ∧
        ‖rBV‖ < ε / 5 ∧
        (∀ w : σ_R, rBV w ≠ 0 →
          δ < w.1.re ∧ w.1.re < 1 - δ ∧ δ < w.1.im ∧ w.1.im < 1 - δ) := by
    intro ε hε
    have hrad : 0 < ε / (5 * M) := div_pos hε (by positivity)
    obtain ⟨pBV, hp_mem, hdist⟩ :=
      Metric.mem_closure_iff.mp (hg.2 : gBV ∈ closure (polySubalgebra σ_R hσR_bdd : Set _))
        (ε / (5 * M)) hrad
    obtain ⟨P, hP⟩ := mem_polySubalgebra_iff.mp hp_mem
    let P_glob : ℂ → ℂ := fun z ↦ χC z * MvPolynomial.eval ![(z.re : ℂ), (z.im : ℂ)] P
    have hP_glob_smooth : ContDiff ℝ (⊤ : ℕ∞) P_glob :=
      hχC_smooth.mul (contDiff_mvPolyEval P)
    let pExt : σ → ℂ := zeroExtendFromInter ((χBV * pBV : PlanarBV σ_R) : σ_R → ℂ)
    have hpExt_eq : pExt = fun z : σ ↦ P_glob z.1 := by
      ext z
      by_cases hz : z.1 ∈ unitSquare
      · change zeroExtendFromInter ((χBV * pBV : PlanarBV σ_R) : σ_R → ℂ) z = P_glob z.1
        rw [zeroExtendFromInter_apply_of_mem _ hz, PlanarBV.mul_apply, hP ⟨z.1, hz, z.2⟩]
        rfl
      · change zeroExtendFromInter ((χBV * pBV : PlanarBV σ_R) : σ_R → ℂ) z = P_glob z.1
        rw [zeroExtendFromInter_apply_of_notMem _ hz]
        have hz_not_open :
            z.1 ∉ {w : ℂ | w.re ∈ Set.Ioo (0 : ℝ) 1 ∧ w.im ∈ Set.Ioo (0 : ℝ) 1} := fun hzo ↦
          hz (mem_unitSquare_iff.mpr ⟨Set.Ioo_subset_Icc_self hzo.1,
            Set.Ioo_subset_Icc_self hzo.2⟩)
        have hχ0 : χ z.1 = 0 :=
          Function.notMem_support.mp fun hs ↦ hz_not_open (hχ_supp (subset_tsupport χ hs))
        simp [P_glob, χC, hχ0]
    have hpExt_ac : MemPlanarAC hσ.isBounded pExt :=
      hpExt_eq ▸ memPlanarAC_of_memCkExt_top hσ (MemCkExt.of_contDiff hP_glob_smooth)
    let rBV : PlanarBV σ_R := gBV - χBV * pBV
    have hr_decomp : zeroExtendFromInter g = pExt + zeroExtendFromInter (rBV : σ_R → ℂ) := by
      have hfun : g = ((χBV * pBV : PlanarBV σ_R) : σ_R → ℂ) + (rBV : σ_R → ℂ) := by
        ext w; change g w = (χBV * pBV) w + (gBV - χBV * pBV) w
        rw [PlanarBV.sub_apply, add_sub_cancel]; rfl
      conv_lhs => rw [hfun]
      exact zeroExtendFromInter_add _ _
    have hr_norm : ‖rBV‖ < ε / 5 := by
      have hr_eq : rBV = χBV * (gBV - pBV) := by
        rw [mul_sub, hχg]
      rw [dist_eq_norm] at hdist
      calc ‖rBV‖ = ‖χBV * (gBV - pBV)‖ := congrArg norm hr_eq
        _ ≤ ‖χBV‖ * ‖gBV - pBV‖ := PlanarBV.norm_mul_le χBV (gBV - pBV)
        _ ≤ M * ‖gBV - pBV‖ :=
            mul_le_mul_of_nonneg_right (le_max_right 1 ‖χBV‖) (norm_nonneg _)
        _ < M * (ε / (5 * M)) := mul_lt_mul_of_pos_left hdist hM_pos
        _ = (ε * M) / (5 * M) := by ring
        _ = ε / 5 := mul_div_mul_right ε 5 hM_pos.ne'
    have hr_supp : ∀ w : σ_R, rBV w ≠ 0 →
        δ < w.1.re ∧ w.1.re < 1 - δ ∧ δ < w.1.im ∧ w.1.im < 1 - δ := by
      intro w hrw
      refine hK₁_margin w.1 ?_
      by_contra hw_not
      have hw_not_K₀ : w.1 ∉ K₀ := fun h0 ↦ hw_not (Or.inl h0)
      have hw_not_χ : w.1 ∉ tsupport χ := fun h1 ↦ hw_not (Or.inr h1)
      have hgw0 : g w = 0 :=
        Function.notMem_support.mp fun hs ↦ hw_not_K₀ ⟨w, subset_tsupport g hs, rfl⟩
      have hχw0 : χ w.1 = 0 :=
        Function.notMem_support.mp fun hs ↦ hw_not_χ (subset_tsupport χ hs)
      apply hrw
      change g w - χC w.1 * pBV w = 0
      simp [hgw0, χC, hχw0]
    exact ⟨pExt, rBV, hpExt_ac, hr_decomp, hr_norm, hr_supp⟩
  obtain ⟨p₁, r₁, hp₁_ac, hdecomp₁, _, hr₁_supp⟩ := happrox 1 zero_lt_one
  obtain ⟨hsup₁, hvar₁⟩ :=
    eBVNorm_zeroExtendFromInter_unitSquare_le hδ_pos r₁ hr₁_supp
  have hr₁_ext_bv : MemPlanarBV (zeroExtendFromInter (r₁ : σ_R → ℂ)) :=
    memPlanarBV_iff_lt_top.mpr
      ⟨hsup₁.trans_lt ENNReal.ofReal_lt_top, hvar₁.trans_lt ENNReal.ofReal_lt_top⟩
  have hg_ext_bv : MemPlanarBV (zeroExtendFromInter g) := by
    rw [hdecomp₁, memPlanarBV_iff]
    exact (eBVNorm_add_le p₁ _).trans_lt (ENNReal.add_lt_top.mpr ⟨hp₁_ac.1, hr₁_ext_bv⟩)
  let gExtBV : PlanarBV σ := ⟨zeroExtendFromInter g, hg_ext_bv⟩
  refine ⟨hg_ext_bv, ?_⟩
  change gExtBV ∈ (planarAC σ hσ.isBounded : Set (PlanarBV σ))
  rw [← (isClosed_planarAC σ hσ.isBounded).closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨pExt, rBV, hpExt_ac, hdecomp, hr_norm, hr_supp⟩ := happrox ε hε
  obtain ⟨hsup_r, hvar_r⟩ :=
    eBVNorm_zeroExtendFromInter_unitSquare_le hδ_pos rBV hr_supp
  let pExtBV : PlanarBV σ := ⟨pExt, hpExt_ac.1⟩
  refine ⟨pExtBV, hpExt_ac.2, ?_⟩
  have hdiff_coe : ((gExtBV - pExtBV : PlanarBV σ) : σ → ℂ) =
      zeroExtendFromInter (rBV : σ_R → ℂ) := by
    ext z
    change zeroExtendFromInter g z - pExt z = zeroExtendFromInter (rBV : σ_R → ℂ) z
    rw [hdecomp, Pi.add_apply, add_sub_cancel_left]
  have hsup_le : (gExtBV - pExtBV).supNorm ≤ rBV.supNorm := by
    have h1 : eSupNorm ((gExtBV - pExtBV : PlanarBV σ) : σ → ℂ) ≤ ENNReal.ofReal rBV.supNorm :=
      hdiff_coe ▸ hsup_r
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h1).trans_eq
      (ENNReal.toReal_ofReal rBV.supNorm_nonneg)
  have hvar_le : (gExtBV - pExtBV).variation ≤ rBV.variation + 4 * rBV.supNorm := by
    have h1 : ePlanarVar ((gExtBV - pExtBV : PlanarBV σ) : σ → ℂ) ≤
        ENNReal.ofReal (rBV.variation + 4 * rBV.supNorm) :=
      hdiff_coe ▸ hvar_r
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h1).trans_eq
      (ENNReal.toReal_ofReal (by positivity [rBV.variation_nonneg, rBV.supNorm_nonneg]))
  rw [dist_eq_norm, PlanarBV.norm_def]
  rw [PlanarBV.norm_def] at hr_norm
  linarith [rBV.variation_nonneg]

private def unitSquareToRectEquiv {a b c d : ℝ} (hab : a < b) (hcd : c < d) : ℂ ≃ᵃ[ℝ] ℂ :=
  let sx : ℝ := b - a
  let sy : ℝ := d - c
  have hsx : sx ≠ 0 := sub_ne_zero.mpr hab.ne'
  have hsy : sy ≠ 0 := sub_ne_zero.mpr hcd.ne'
  { toFun := fun z ↦ mkRectComplex (a + sx * z.re) (c + sy * z.im)
    invFun := fun w ↦ mkRectComplex ((w.re - a) / sx) ((w.im - c) / sy)
    left_inv := fun z ↦ by
      apply Complex.ext <;> simp [mkRectComplex, mul_div_cancel_left₀ _ hsx,
        mul_div_cancel_left₀ _ hsy]
    right_inv := fun w ↦ by
      apply Complex.ext <;> simp [mkRectComplex, mul_div_cancel₀ _ hsx, mul_div_cancel₀ _ hsy]
    linear :=
      { toFun := fun z ↦ mkRectComplex (sx * z.re) (sy * z.im)
        map_add' := fun z w ↦ by apply Complex.ext <;> simp [mkRectComplex] <;> ring
        map_smul' := fun r z ↦ by apply Complex.ext <;> simp [mkRectComplex] <;> ring
        invFun := fun w ↦ mkRectComplex (sx⁻¹ * w.re) (sy⁻¹ * w.im)
        left_inv := fun z ↦ by
          apply Complex.ext <;>
            simp [mkRectComplex, inv_mul_cancel_left₀ hsx, inv_mul_cancel_left₀ hsy]
        right_inv := fun w ↦ by
          apply Complex.ext <;>
            simp [mkRectComplex, mul_inv_cancel_left₀ hsx, mul_inv_cancel_left₀ hsy] }
    map_vadd' := fun p v ↦ by apply Complex.ext <;> simp [mkRectComplex] <;> ring }

@[simp]
private lemma unitSquareToRectEquiv_symm_apply {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (w : ℂ) :
    (unitSquareToRectEquiv hab hcd).symm w =
      mkRectComplex ((w.re - a) / (b - a)) ((w.im - c) / (d - c)) := rfl

private lemma continuous_unitSquareToRectEquiv_symm {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    Continuous ((unitSquareToRectEquiv hab hcd).symm : ℂ → ℂ) := by
  have heq : ((unitSquareToRectEquiv hab hcd).symm : ℂ → ℂ) =
      fun w : ℂ ↦ (((w.re - a) / (b - a) : ℝ) : ℂ) +
        (((w.im - c) / (d - c) : ℝ) : ℂ) * Complex.I :=
    funext fun w ↦ rfl
  rw [heq]
  fun_prop

private lemma mem_unitSquare_symm_iff_mem_rect {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (w : ℂ) :
    (unitSquareToRectEquiv hab hcd).symm w ∈ unitSquare ↔
      w ∈ {z : ℂ | z.re ∈ Set.Icc a b ∧ z.im ∈ Set.Icc c d} := by
  have hsx : 0 < b - a := sub_pos.mpr hab
  have hsy : 0 < d - c := sub_pos.mpr hcd
  rw [mem_unitSquare_iff, unitSquareToRectEquiv_symm_apply, mkRectComplex_re, mkRectComplex_im]
  change (w.re - a) / (b - a) ∈ Set.Icc 0 1 ∧ (w.im - c) / (d - c) ∈ Set.Icc 0 1 ↔
    w.re ∈ Set.Icc a b ∧ w.im ∈ Set.Icc c d
  simp only [Set.mem_Icc, div_nonneg_iff, div_le_one hsx, div_le_one hsy]
  refine ⟨fun ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩ ↦ ⟨⟨?_, by linarith⟩, ⟨?_, by linarith⟩⟩,
    fun ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩ ↦
      ⟨⟨Or.inl ⟨by linarith, hsx.le⟩, by linarith⟩, ⟨Or.inl ⟨by linarith, hsy.le⟩, by linarith⟩⟩⟩
  · rcases hx0 with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith
  · rcases hy0 with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith

/-- Zero-extension of an absolutely continuous function supported in the interior of a closed
rectangle: if `σ ⊆ ℂ` is compact, `R ⊆ ℂ` is a closed rectangle, `g : ↥(R ∩ σ) → ℂ` belongs to
`AC(R ∩ σ)`, and `Subtype.val '' tsupport g ⊆ interior R`, then `zeroExtendFromInter g` belongs to
`AC(σ)`. -/
theorem memPlanarAC_zeroExtendFromInter {σ R : Set ℂ} (hσ : IsCompact σ)
    (hR : IsClosedRectangle R) {g : ↥(R ∩ σ) → ℂ}
    (hg : MemPlanarAC (hσ.isBounded.subset Set.inter_subset_right) g)
    (hsupp : Subtype.val '' tsupport g ⊆ interior R) :
    MemPlanarAC hσ.isBounded (zeroExtendFromInter g) := by
  obtain ⟨a, b, c, d, _, _, rfl⟩ := isClosedRectangle_iff.mp hR
  rcases (tsupport g).eq_empty_or_nonempty with hts_empty | ⟨w₀, hw₀⟩
  · have hg0 : g = 0 := by
      ext w
      exact Function.notMem_support.mp fun hs ↦ by
        have hw_empty : w ∈ (∅ : Set _) := hts_empty ▸ subset_tsupport g hs
        exact hw_empty
    rw [hg0, zeroExtendFromInter_zero]
    exact memPlanarAC_const hσ.isBounded 0
  · let R₀ : Set ℂ := {z : ℂ | z.re ∈ Set.Icc a b ∧ z.im ∈ Set.Icc c d}
    have hw₀_int : w₀.1 ∈ {z : ℂ | z.re ∈ Set.Ioo a b ∧ z.im ∈ Set.Ioo c d} :=
      interior_closedRect_eq a b c d ▸ hsupp ⟨w₀, hw₀, rfl⟩
    have hab : a < b := lt_trans hw₀_int.1.1 hw₀_int.1.2
    have hcd : c < d := lt_trans hw₀_int.2.1 hw₀_int.2.2
    let ϕ : ℂ ≃ᵃ[ℝ] ℂ := unitSquareToRectEquiv hab hcd
    let ψ : ℂ ≃ᵃ[ℝ] ℂ := ϕ.symm
    let σ' : Set ℂ := ψ '' σ
    have hψ_cont : Continuous (ψ : ℂ → ℂ) := continuous_unitSquareToRectEquiv_symm hab hcd
    have hσ' : IsCompact σ' := hσ.image hψ_cont
    let h_bdd_Rσ : Bornology.IsBounded (R₀ ∩ σ) := hσ.isBounded.subset Set.inter_subset_right
    let gAC : planarAC (R₀ ∩ σ) h_bdd_Rσ := ⟨⟨g, hg.1⟩, hg.2⟩
    let gImg := planarACAffineCongr ψ (R₀ ∩ σ) h_bdd_Rσ gAC
    have hsub₁ : unitSquare ∩ σ' ⊆ ψ '' (R₀ ∩ σ) := by
      rintro u ⟨hu_sq, z, hzσ, rfl⟩
      refine ⟨z, ⟨?_, hzσ⟩, rfl⟩
      exact (mem_unitSquare_symm_iff_mem_rect hab hcd z).mp hu_sq
    let g' : ↥(unitSquare ∩ σ') → ℂ := fun u ↦ gImg.1 ⟨u.1, hsub₁ u.2⟩
    have hg'_ac : MemPlanarAC (hσ'.isBounded.subset Set.inter_subset_right) g' := by
      have hMem_img : MemPlanarAC (isBounded_image_affineEquiv ψ h_bdd_Rσ)
          (gImg.1 : ↥(ψ '' (R₀ ∩ σ)) → ℂ) := ⟨gImg.1.memPlanarBV, gImg.2⟩
      exact hMem_img.restrict hsub₁
    have hg'_apply : ∀ u : ↥(unitSquare ∩ σ'),
        g' u = g ⟨ϕ u.1,
          (mem_unitSquare_symm_iff_mem_rect hab hcd (ϕ u.1)).mp
            (by
              change ψ (ϕ u.1) ∈ unitSquare
              rw [show ψ (ϕ u.1) = u.1 from ϕ.symm_apply_apply u.1]
              exact u.2.1),
          by
            obtain ⟨z, hzσ, hzu⟩ := u.2.2
            rw [← hzu]
            change ϕ (ϕ.symm z) ∈ σ
            rwa [ϕ.apply_symm_apply]⟩ := by
      intro u
      change PlanarBV.affineCongr ψ (R₀ ∩ σ) gAC.1 ⟨u.1, hsub₁ u.2⟩ = _
      rw [PlanarBV.affineCongr_apply]
      rfl
    let K₀ : Set ℂ := Subtype.val '' tsupport g
    have hK₀_comp : IsCompact K₀ := by
      have hRσ_comp : IsCompact (R₀ ∩ σ) :=
        (IsClosedRectangle.isCompact ⟨a, b, c, d, hab.le, hcd.le, rfl⟩).inter_right hσ.isClosed
      have : CompactSpace ↥(R₀ ∩ σ) := isCompact_iff_compactSpace.mp hRσ_comp
      exact (isClosed_tsupport g).isCompact.image continuous_subtype_val
    have hψK₀_comp : IsCompact (ψ '' K₀) := hK₀_comp.image hψ_cont
    have hsupp' : Subtype.val '' tsupport g' ⊆ interior unitSquare := by
      have hts_sub : tsupport g' ⊆ Subtype.val ⁻¹' (ψ '' K₀) := by
        refine closure_minimal (fun u hu ↦ ?_)
          (hψK₀_comp.isClosed.preimage continuous_subtype_val)
        rw [Set.mem_preimage]
        refine ⟨ϕ u.1, ?_, ϕ.symm_apply_apply u.1⟩
        rw [Function.mem_support, hg'_apply u] at hu
        exact ⟨_, subset_tsupport g hu, rfl⟩
      refine (Set.image_mono hts_sub).trans ((Set.image_preimage_subset _ _).trans ?_)
      rw [interior_unitSquare_eq]
      rintro _ ⟨z, hzK₀, rfl⟩
      obtain ⟨⟨hzx0, hzx1⟩, ⟨hzy0, hzy1⟩⟩ := interior_closedRect_eq a b c d ▸ hsupp hzK₀
      have hsx : 0 < b - a := sub_pos.mpr hab
      have hsy : 0 < d - c := sub_pos.mpr hcd
      change (unitSquareToRectEquiv hab hcd).symm z ∈
        {w : ℂ | w.re ∈ Set.Ioo 0 1 ∧ w.im ∈ Set.Ioo 0 1}
      rw [unitSquareToRectEquiv_symm_apply, Set.mem_ofPred_eq, mkRectComplex_re, mkRectComplex_im]
      exact ⟨⟨div_pos (by linarith) hsx, (div_lt_one hsx).mpr (by linarith)⟩,
        ⟨div_pos (by linarith) hsy, (div_lt_one hsy).mpr (by linarith)⟩⟩
    have hExt' : MemPlanarAC hσ'.isBounded (zeroExtendFromInter g') :=
      memPlanarAC_zeroExtendFromInter_unitSquare hσ' hg'_ac hsupp'
    let extAC' : planarAC σ' hσ'.isBounded := ⟨⟨zeroExtendFromInter g', hExt'.1⟩, hExt'.2⟩
    let extBack := planarACAffineCongr ϕ σ' hσ'.isBounded extAC'
    have hsub₂ : σ ⊆ ϕ '' σ' := fun z hz ↦ ⟨ψ z, ⟨z, hz, rfl⟩, ϕ.apply_symm_apply z⟩
    have hMem_back : MemPlanarAC (isBounded_image_affineEquiv ϕ hσ'.isBounded)
        (extBack.1 : ↥(ϕ '' σ') → ℂ) := ⟨extBack.1.memPlanarBV, extBack.2⟩
    have hrestrict : MemPlanarAC hσ.isBounded
        (fun z : σ ↦ extBack.1 ⟨z.1, hsub₂ z.2⟩) := hMem_back.restrict hsub₂
    have hfn_eq : (fun z : σ ↦ extBack.1 ⟨z.1, hsub₂ z.2⟩) = zeroExtendFromInter g := by
      ext z
      change PlanarBV.affineCongr ϕ σ' extAC'.1 ⟨z.1, hsub₂ z.2⟩ = zeroExtendFromInter g z
      rw [PlanarBV.affineCongr_apply]
      change zeroExtendFromInter g' ⟨ψ z.1, ⟨z.1, z.2, rfl⟩⟩ = zeroExtendFromInter g z
      by_cases hzR : z.1 ∈ R₀
      · have hψz : ψ z.1 ∈ unitSquare :=
          (mem_unitSquare_symm_iff_mem_rect hab hcd z.1).mpr hzR
        rw [zeroExtendFromInter_apply_of_mem g' hψz, zeroExtendFromInter_apply_of_mem g hzR,
          hg'_apply]
        congr 1
        exact Subtype.ext (ϕ.apply_symm_apply z.1)
      · have hψz : ψ z.1 ∉ unitSquare := fun h ↦
          hzR ((mem_unitSquare_symm_iff_mem_rect hab hcd z.1).mp h)
        rw [zeroExtendFromInter_apply_of_notMem g' hψz, zeroExtendFromInter_apply_of_notMem g hzR]
    exact hfn_eq ▸ hrestrict

/-- Zero-extension of `g ∈ AC(R ∩ σ)` supported in `interior R` has bounded planar variation on
compact `σ`. -/
theorem memPlanarBV_zeroExtendFromInter_of_mem_planarAC {σ R : Set ℂ} (hσ : IsCompact σ)
    (hR : IsClosedRectangle R)
    (g : planarAC (R ∩ σ) (hσ.isBounded.subset Set.inter_subset_right))
    (hsupp : Subtype.val '' tsupport (g.1 : ↥(R ∩ σ) → ℂ) ⊆ interior R) :
    MemPlanarBV (zeroExtendFromInter (g.1 : ↥(R ∩ σ) → ℂ)) :=
  (memPlanarAC_zeroExtendFromInter hσ hR ⟨g.1.memPlanarBV, g.2⟩ hsupp).1

/-- Bundled element of `planarAC σ hσ.isBounded` obtained by zero-extending
`g : planarAC (R ∩ σ) _` whose support lies in `interior R`. -/
def zeroExtendPlanarAC {σ R : Set ℂ} (hσ : IsCompact σ) (hR : IsClosedRectangle R)
    (g : planarAC (R ∩ σ) (hσ.isBounded.subset Set.inter_subset_right))
    (hsupp : Subtype.val '' tsupport (g.1 : ↥(R ∩ σ) → ℂ) ⊆ interior R) :
    planarAC σ hσ.isBounded :=
  let hAC := memPlanarAC_zeroExtendFromInter hσ hR ⟨g.1.memPlanarBV, g.2⟩ hsupp
  ⟨⟨zeroExtendFromInter (g.1 : ↥(R ∩ σ) → ℂ), hAC.1⟩, hAC.2⟩

@[simp, grind =]
theorem zeroExtendPlanarAC_apply_of_mem {σ R : Set ℂ} (hσ : IsCompact σ) (hR : IsClosedRectangle R)
    (g : planarAC (R ∩ σ) (hσ.isBounded.subset Set.inter_subset_right))
    (hsupp : Subtype.val '' tsupport (g.1 : ↥(R ∩ σ) → ℂ) ⊆ interior R)
    {z : σ} (hz : z.1 ∈ R) :
    (zeroExtendPlanarAC hσ hR g hsupp).1 z = g.1 ⟨z.1, hz, z.2⟩ :=
  zeroExtendFromInter_apply_of_mem _ hz

@[simp, grind =]
theorem zeroExtendPlanarAC_apply_of_notMem {σ R : Set ℂ} (hσ : IsCompact σ)
    (hR : IsClosedRectangle R)
    (g : planarAC (R ∩ σ) (hσ.isBounded.subset Set.inter_subset_right))
    (hsupp : Subtype.val '' tsupport (g.1 : ↥(R ∩ σ) → ℂ) ⊆ interior R)
    {z : σ} (hz : z.1 ∉ R) :
    (zeroExtendPlanarAC hσ hR g hsupp).1 z = 0 :=
  zeroExtendFromInter_apply_of_notMem _ hz

private lemma continuous_affineEquiv_complex (f : ℂ ≃ᵃ[ℝ] ℂ) :
    Continuous (f : ℂ → ℂ) := by
  have heq : (f : ℂ → ℂ) = fun z ↦ f.linear z + f 0 := by
    ext z
    have h := f.map_vadd 0 z
    rw [vadd_eq_add, add_zero, vadd_eq_add] at h
    exact h
  rw [heq]
  exact f.linear.toLinearMap.continuous_of_finiteDimensional.add continuous_const

/-- Zero-extension of an absolutely continuous function supported in the interior of a general
(possibly rotated) closed planar rectangle: if `σ ⊆ ℂ` is compact, `R ⊆ ℂ` satisfies
`IsPlanarRectangle R`, `g : ↥(R ∩ σ) → ℂ` belongs to `AC(R ∩ σ)`, and
`Subtype.val '' tsupport g ⊆ interior R`, then `zeroExtendFromInter g` belongs to `AC(σ)`. -/
theorem memPlanarAC_zeroExtendFromInter_of_isPlanarRectangle {σ R : Set ℂ} (hσ : IsCompact σ)
    (hR : IsPlanarRectangle R) {g : ↥(R ∩ σ) → ℂ}
    (hg : MemPlanarAC (hσ.isBounded.subset Set.inter_subset_right) g)
    (hsupp : Subtype.val '' tsupport g ⊆ interior R) :
    MemPlanarAC hσ.isBounded (zeroExtendFromInter g) := by
  obtain ⟨e, R₀, hR₀, _, rfl⟩ := isPlanarRectangle_iff.mp hR
  have he_cont : Continuous (e : ℂ → ℂ) := continuous_affineEquiv_complex e
  have heSymm_cont : Continuous (e.symm : ℂ → ℂ) := continuous_affineEquiv_complex e.symm
  let heHomeo : ℂ ≃ₜ ℂ :=
    { toEquiv := e.toEquiv
      continuous_toFun := he_cont
      continuous_invFun := heSymm_cont }
  let σ' : Set ℂ := e.symm '' σ
  have hσ' : IsCompact σ' := hσ.image heSymm_cont
  let h_bdd_Rσ : Bornology.IsBounded ((e '' R₀) ∩ σ) :=
    hσ.isBounded.subset Set.inter_subset_right
  let gAC : planarAC ((e '' R₀) ∩ σ) h_bdd_Rσ := ⟨⟨g, hg.1⟩, hg.2⟩
  let gImg := planarACAffineCongr e.symm ((e '' R₀) ∩ σ) h_bdd_Rσ gAC
  have hsub₁ : R₀ ∩ σ' ⊆ e.symm '' ((e '' R₀) ∩ σ) := by
    rintro u ⟨huR₀, z, hzσ, rfl⟩
    exact ⟨z, ⟨⟨e.symm z, huR₀, e.apply_symm_apply z⟩, hzσ⟩, rfl⟩
  let g' : ↥(R₀ ∩ σ') → ℂ := fun u ↦ gImg.1 ⟨u.1, hsub₁ u.2⟩
  have hg'_ac : MemPlanarAC (hσ'.isBounded.subset Set.inter_subset_right) g' := by
    have hMem_img : MemPlanarAC (isBounded_image_affineEquiv e.symm h_bdd_Rσ)
        (gImg.1 : ↥(e.symm '' ((e '' R₀) ∩ σ)) → ℂ) := ⟨gImg.1.memPlanarBV, gImg.2⟩
    exact hMem_img.restrict hsub₁
  have hg'_apply : ∀ u : ↥(R₀ ∩ σ'),
      g' u = g ⟨e u.1, ⟨u.1, u.2.1, rfl⟩, by
        obtain ⟨z, hzσ, hzu⟩ := u.2.2
        rw [← hzu]
        rwa [e.apply_symm_apply]⟩ := by
    intro u
    change PlanarBV.affineCongr e.symm ((e '' R₀) ∩ σ) gAC.1 ⟨u.1, hsub₁ u.2⟩ = _
    rw [PlanarBV.affineCongr_apply]
    rfl
  let K₀ : Set ℂ := Subtype.val '' tsupport g
  have hK₀_comp : IsCompact K₀ := by
    have hRσ_comp : IsCompact ((e '' R₀) ∩ σ) :=
      (hR₀.isCompact.image he_cont).inter_right hσ.isClosed
    have : CompactSpace ↥((e '' R₀) ∩ σ) := isCompact_iff_compactSpace.mp hRσ_comp
    exact (isClosed_tsupport g).isCompact.image continuous_subtype_val
  have heK₀_comp : IsCompact (e.symm '' K₀) := hK₀_comp.image heSymm_cont
  have hsupp' : Subtype.val '' tsupport g' ⊆ interior R₀ := by
    have hts_sub : tsupport g' ⊆ Subtype.val ⁻¹' (e.symm '' K₀) := by
      refine closure_minimal (fun u hu ↦ ?_)
        (heK₀_comp.isClosed.preimage continuous_subtype_val)
      rw [Set.mem_preimage]
      refine ⟨e u.1, ?_, e.symm_apply_apply u.1⟩
      rw [Function.mem_support, hg'_apply u] at hu
      exact ⟨_, subset_tsupport g hu, rfl⟩
    refine (Set.image_mono hts_sub).trans ((Set.image_preimage_subset _ _).trans ?_)
    rintro _ ⟨z, hzK₀, rfl⟩
    have hz_int : z ∈ heHomeo '' interior R₀ := by
      rw [heHomeo.image_interior R₀]
      exact hsupp hzK₀
    obtain ⟨w, hw_int, hwz⟩ := hz_int
    change e.symm z ∈ interior R₀
    rw [← hwz]
    change e.symm (e w) ∈ interior R₀
    rwa [e.symm_apply_apply]
  have hExt' : MemPlanarAC hσ'.isBounded (zeroExtendFromInter g') :=
    memPlanarAC_zeroExtendFromInter hσ' hR₀ hg'_ac hsupp'
  let extAC' : planarAC σ' hσ'.isBounded := ⟨⟨zeroExtendFromInter g', hExt'.1⟩, hExt'.2⟩
  let extBack := planarACAffineCongr e σ' hσ'.isBounded extAC'
  have hsub₂ : σ ⊆ e '' σ' := fun z hz ↦ ⟨e.symm z, ⟨z, hz, rfl⟩, e.apply_symm_apply z⟩
  have hMem_back : MemPlanarAC (isBounded_image_affineEquiv e hσ'.isBounded)
      (extBack.1 : ↥(e '' σ') → ℂ) := ⟨extBack.1.memPlanarBV, extBack.2⟩
  have hrestrict : MemPlanarAC hσ.isBounded
      (fun z : σ ↦ extBack.1 ⟨z.1, hsub₂ z.2⟩) := hMem_back.restrict hsub₂
  have hfn_eq : (fun z : σ ↦ extBack.1 ⟨z.1, hsub₂ z.2⟩) = zeroExtendFromInter g := by
    ext z
    change PlanarBV.affineCongr e σ' extAC'.1 ⟨z.1, hsub₂ z.2⟩ = zeroExtendFromInter g z
    rw [PlanarBV.affineCongr_apply]
    change zeroExtendFromInter g' ⟨e.symm z.1, ⟨z.1, z.2, rfl⟩⟩ = zeroExtendFromInter g z
    by_cases hzR₀ : e.symm z.1 ∈ R₀
    · have hzR : z.1 ∈ e '' R₀ := ⟨e.symm z.1, hzR₀, e.apply_symm_apply z.1⟩
      rw [zeroExtendFromInter_apply_of_mem g' hzR₀, zeroExtendFromInter_apply_of_mem g hzR,
        hg'_apply]
      congr 1
      exact Subtype.ext (e.apply_symm_apply z.1)
    · have hzR : z.1 ∉ e '' R₀ := by
        rintro ⟨w, hwR₀, hwz⟩
        apply hzR₀
        rw [← hwz]
        rwa [e.symm_apply_apply]
      rw [zeroExtendFromInter_apply_of_notMem g' hzR₀, zeroExtendFromInter_apply_of_notMem g hzR]
  exact hfn_eq ▸ hrestrict

/-- Bundled element of `planarAC σ hσ.isBounded` obtained by zero-extending
`g : planarAC (R ∩ σ) _` whose support lies in `interior R`, for a general (possibly rotated)
planar rectangle `R`. -/
def zeroExtendPlanarACOfPlanarRectangle {σ R : Set ℂ} (hσ : IsCompact σ)
    (hR : IsPlanarRectangle R)
    (g : planarAC (R ∩ σ) (hσ.isBounded.subset Set.inter_subset_right))
    (hsupp : Subtype.val '' tsupport (g.1 : ↥(R ∩ σ) → ℂ) ⊆ interior R) :
    planarAC σ hσ.isBounded :=
  let hAC := memPlanarAC_zeroExtendFromInter_of_isPlanarRectangle hσ hR ⟨g.1.memPlanarBV, g.2⟩ hsupp
  ⟨⟨zeroExtendFromInter (g.1 : ↥(R ∩ σ) → ℂ), hAC.1⟩, hAC.2⟩

@[simp, grind =]
theorem zeroExtendPlanarACOfPlanarRectangle_apply_of_mem {σ R : Set ℂ} (hσ : IsCompact σ)
    (hR : IsPlanarRectangle R)
    (g : planarAC (R ∩ σ) (hσ.isBounded.subset Set.inter_subset_right))
    (hsupp : Subtype.val '' tsupport (g.1 : ↥(R ∩ σ) → ℂ) ⊆ interior R)
    {z : σ} (hz : z.1 ∈ R) :
    (zeroExtendPlanarACOfPlanarRectangle hσ hR g hsupp).1 z = g.1 ⟨z.1, hz, z.2⟩ :=
  zeroExtendFromInter_apply_of_mem _ hz

@[simp, grind =]
theorem zeroExtendPlanarACOfPlanarRectangle_apply_of_notMem {σ R : Set ℂ} (hσ : IsCompact σ)
    (hR : IsPlanarRectangle R)
    (g : planarAC (R ∩ σ) (hσ.isBounded.subset Set.inter_subset_right))
    (hsupp : Subtype.val '' tsupport (g.1 : ↥(R ∩ σ) → ℂ) ⊆ interior R)
    {z : σ} (hz : z.1 ∉ R) :
    (zeroExtendPlanarACOfPlanarRectangle hσ hR g hsupp).1 z = 0 :=
  zeroExtendFromInter_apply_of_notMem _ hz

/-! ### Compact relative neighbourhoods and the Patching Lemma -/

/-- If `U` is a compact neighbourhood of `x` in `σ`, then `x ∈ σ`. -/
theorem IsCompactNbhdIn.mem_base {σ U : Set ℂ} {x : ℂ} (hU : IsCompactNbhdIn σ x U) :
    x ∈ σ :=
  (isCompactNbhdIn_iff.mp hU).1

/-- Every compact neighbourhood `U` of `x` in `σ` is contained in `σ`. -/
theorem IsCompactNbhdIn.subset {σ U : Set ℂ} {x : ℂ} (hU : IsCompactNbhdIn σ x U) :
    U ⊆ σ := by
  obtain ⟨_, _, _, _, rfl⟩ := isCompactNbhdIn_iff.mp hU
  exact Set.inter_subset_left

/-- Every compact neighbourhood `U` of `x` in `σ` contains `x`. -/
theorem IsCompactNbhdIn.mem {σ U : Set ℂ} {x : ℂ} (hU : IsCompactNbhdIn σ x U) :
    x ∈ U := by
  obtain ⟨hxσ, V, _, hxV, rfl⟩ := isCompactNbhdIn_iff.mp hU
  exact ⟨hxσ, subset_closure hxV⟩

/-- For compact `σ`, every `U` satisfying `IsCompactNbhdIn σ x U` is compact. -/
theorem IsCompactNbhdIn.isCompact {σ U : Set ℂ} {x : ℂ} (hσ : IsCompact σ)
    (hU : IsCompactNbhdIn σ x U) :
    IsCompact U := by
  obtain ⟨_, _, _, _, rfl⟩ := isCompactNbhdIn_iff.mp hU
  exact hσ.inter_right isClosed_closure

/-- The whole set `σ` is a compact neighbourhood of every `x ∈ σ` with respect to `σ`. -/
theorem isCompactNbhdIn_self {σ : Set ℂ} {x : ℂ} (hx : x ∈ σ) :
    IsCompactNbhdIn σ x σ :=
  isCompactNbhdIn_iff.mpr ⟨hx, Set.univ, isOpen_univ, Set.mem_univ x, by simp⟩

/-- Non-vacuity witness for `IsCompactNbhdIn`: the center `(1 / 2) + (1 / 2) * I` of `unitSquare`
admits a proper compact relative neighbourhood `U ⊂ unitSquare` excluding `0 ∈ unitSquare`. -/
theorem isCompactNbhdIn_unitSquare_center_witness :
    ∃ U : Set ℂ, IsCompactNbhdIn unitSquare ((1 / 2 : ℂ) + (1 / 2 : ℂ) * Complex.I) U ∧
      U ⊂ unitSquare := by
  let V : Set ℂ :=
    {z : ℂ | z.re ∈ Set.Ioo (1 / 4 : ℝ) (3 / 4) ∧ z.im ∈ Set.Ioo (1 / 4 : ℝ) (3 / 4)}
  let F : Set ℂ :=
    {z : ℂ | z.re ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) ∧ z.im ∈ Set.Icc (1 / 4 : ℝ) (3 / 4)}
  have hV_open : IsOpen V :=
    (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_Ioo.preimage Complex.continuous_im)
  have hF_closed : IsClosed F :=
    (isClosed_Icc.preimage Complex.continuous_re).inter
      (isClosed_Icc.preimage Complex.continuous_im)
  have hclV_sub : closure V ⊆ F :=
    closure_minimal (fun _ hz ↦ ⟨Set.Ioo_subset_Icc_self hz.1, Set.Ioo_subset_Icc_self hz.2⟩)
      hF_closed
  have hx₀_sq : (1 / 2 : ℂ) + (1 / 2 : ℂ) * Complex.I ∈ unitSquare :=
    mem_unitSquare_iff.mpr ⟨⟨by simp, by simp; norm_num⟩, ⟨by simp, by simp; norm_num⟩⟩
  have hx₀_V : (1 / 2 : ℂ) + (1 / 2 : ℂ) * Complex.I ∈ V :=
    ⟨⟨by simp; norm_num, by simp; norm_num⟩, ⟨by simp; norm_num, by simp; norm_num⟩⟩
  refine ⟨unitSquare ∩ closure V,
    isCompactNbhdIn_iff.mpr ⟨hx₀_sq, V, hV_open, hx₀_V, rfl⟩,
    ssubset_iff_subset_ne.mpr ⟨Set.inter_subset_left, fun hEq ↦ ?_⟩⟩
  have h0_sq : (0 : ℂ) ∈ unitSquare :=
    mem_unitSquare_iff.mpr ⟨⟨by simp, by simp⟩, ⟨by simp, by simp⟩⟩
  have h0_U : (0 : ℂ) ∈ unitSquare ∩ closure V := by rwa [hEq]
  have h0_re : (0 : ℂ).re ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) := (hclV_sub h0_U.2).1
  simp only [Complex.zero_re, Set.mem_Icc] at h0_re
  linarith

/-- Non-vacuity witness for `JoinsConvexly`: the two closed real intervals `[-1, 0]` and `[0, 1]`
embedded in `ℂ` have nonempty symmetric differences and join convexly. -/
theorem joinsConvexly_realIntervals_witness :
    let σ₁ : Set ℂ := Complex.ofReal '' Set.Icc (-1 : ℝ) 0
    let σ₂ : Set ℂ := Complex.ofReal '' Set.Icc (0 : ℝ) 1
    (σ₁ \ σ₂).Nonempty ∧ (σ₂ \ σ₁).Nonempty ∧ JoinsConvexly σ₁ σ₂ := by
  intro σ₁ σ₂
  refine ⟨⟨(-1 : ℂ), ⟨(-1 : ℝ), Set.left_mem_Icc.mpr (by norm_num), by simp⟩, ?_⟩,
    ⟨⟨(1 : ℂ), ⟨(1 : ℝ), Set.right_mem_Icc.mpr (by norm_num), by simp⟩, ?_⟩, ?_⟩⟩
  · rintro ⟨x, hx, hxeq⟩
    have hre := congrArg Complex.re hxeq
    simp only [Complex.ofReal_re, Complex.neg_re, Complex.one_re] at hre
    linarith [hx.1]
  · rintro ⟨x, hx, hxeq⟩
    have hre := congrArg Complex.re hxeq
    simp only [Complex.ofReal_re, Complex.one_re] at hre
    linarith [hx.2]
  · have h₁ : IsClosed σ₁ := (isCompact_Icc.image Complex.continuous_ofReal).isClosed
    have h₂ : IsClosed σ₂ := (isCompact_Icc.image Complex.continuous_ofReal).isClosed
    have hunion : σ₁ ∪ σ₂ = Complex.ofRealCLM '' Set.Icc (-1 : ℝ) 1 := by
      have hIcc : Set.Icc (-1 : ℝ) 0 ∪ Set.Icc (0 : ℝ) 1 = Set.Icc (-1 : ℝ) 1 :=
        Set.Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)
      change (Complex.ofReal '' Set.Icc (-1 : ℝ) 0) ∪ (Complex.ofReal '' Set.Icc (0 : ℝ) 1) =
        Complex.ofReal '' Set.Icc (-1 : ℝ) 1
      rw [← Set.image_union, hIcc]
    have hconv : Convex ℝ (σ₁ ∪ σ₂) := by
      rw [hunion]
      exact (convex_Icc (-1 : ℝ) 1).linear_image Complex.ofRealCLM.toLinearMap
    exact JoinsConvexly.of_convex_union h₁ h₂ hconv

private lemma MemPlanarAC.finset_sum {ι : Type*} {σ : Set ℂ} {hσ : Bornology.IsBounded σ}
    (s : Finset ι) {F : ι → σ → ℂ} (hF : ∀ i ∈ s, MemPlanarAC hσ (F i)) :
    MemPlanarAC hσ (fun z : σ ↦ ∑ i ∈ s, F i z) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using memPlanarAC_const hσ 0
  | insert a s ha ih =>
    have hsum : (fun z : σ ↦ ∑ i ∈ insert a s, F i z) =
        F a + fun z : σ ↦ ∑ i ∈ s, F i z := by
      ext z
      simp [Finset.sum_insert ha]
    rw [hsum]
    exact (hF a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hF b (Finset.mem_insert_of_mem hb))

private def openSq (x : ℂ) (r : ℝ) : Set ℂ :=
  {z : ℂ | z.re ∈ Set.Ioo (x.re - r) (x.re + r) ∧ z.im ∈ Set.Ioo (x.im - r) (x.im + r)}

private def closedSq (x : ℂ) (r : ℝ) : Set ℂ :=
  {z : ℂ | z.re ∈ Set.Icc (x.re - r) (x.re + r) ∧ z.im ∈ Set.Icc (x.im - r) (x.im + r)}

private lemma isOpen_openSq (x : ℂ) (r : ℝ) : IsOpen (openSq x r) :=
  (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_Ioo.preimage Complex.continuous_im)

private lemma self_mem_openSq (x : ℂ) {r : ℝ} (hr : 0 < r) : x ∈ openSq x r :=
  ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private lemma isClosedRectangle_closedSq (x : ℂ) {r : ℝ} (hr : 0 < r) :
    IsClosedRectangle (closedSq x r) :=
  isClosedRectangle_iff.mpr ⟨x.re - r, x.re + r, x.im - r, x.im + r, by linarith, by linarith, rfl⟩

private lemma interior_closedSq_eq_openSq (x : ℂ) (r : ℝ) :
    interior (closedSq x r) = openSq x r :=
  interior_closedRect_eq (x.re - r) (x.re + r) (x.im - r) (x.im + r)

private lemma openSq_subset_closedSq (x : ℂ) (r : ℝ) : openSq x r ⊆ closedSq x r :=
  fun _ hz ↦ ⟨Set.Ioo_subset_Icc_self hz.1, Set.Ioo_subset_Icc_self hz.2⟩

/-- The Patching Lemma: for any compact planar set `σ ⊆ ℂ` and `f : σ → ℂ`, `f` belongs to `AC(σ)`
if and only if every point `x ∈ σ` admits a compact neighbourhood `U` in `σ` such that `f|_U`
belongs to `AC(U)`. -/
theorem memPlanarAC_iff_forall_exists_isCompactNbhdIn {σ : Set ℂ} (hσ : IsCompact σ)
    (f : σ → ℂ) :
    MemPlanarAC hσ.isBounded f ↔
      ∀ x ∈ σ, ∃ (U : Set ℂ) (hU : IsCompactNbhdIn σ x U),
        MemPlanarAC (hσ.isBounded.subset hU.subset) (fun z : U ↦ f ⟨z.1, hU.subset z.2⟩) := by
  refine ⟨fun hf x hx ↦ ⟨σ, isCompactNbhdIn_self hx, hf.restrict _⟩, fun hloc ↦ ?_⟩
  have hrect : ∀ x ∈ σ, ∃ r : ℝ, 0 < r ∧
      MemPlanarAC (hσ.isBounded.subset Set.inter_subset_right)
        (fun z : ↥(closedSq x r ∩ σ) ↦ f ⟨z.1, z.2.2⟩) := by
    intro x hx
    obtain ⟨U, hU, hfU⟩ := hloc x hx
    obtain ⟨_, V, hV_open, hxV, hU_eq⟩ := isCompactNbhdIn_iff.mp hU
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp (hV_open.mem_nhds hxV)
    let r : ℝ := δ / 3
    have hr_pos : 0 < r := by positivity
    have hsq_sub_V : closedSq x r ⊆ V := by
      intro z ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
      refine hball (Metric.mem_ball.mpr ?_)
      rw [dist_eq_norm]
      have hre : |(z - x).re| ≤ r := abs_le.mpr ⟨by simp; linarith, by simp; linarith⟩
      have him : |(z - x).im| ≤ r := abs_le.mpr ⟨by simp; linarith, by simp; linarith⟩
      calc ‖z - x‖ ≤ |(z - x).re| + |(z - x).im| := Complex.norm_le_abs_re_add_abs_im (z - x)
        _ ≤ r + r := add_le_add hre him
        _ < δ := by dsimp [r]; linarith
    have hsub_U : closedSq x r ∩ σ ⊆ U := fun z ⟨hzR, hzσ⟩ ↦
      hU_eq ▸ ⟨hzσ, subset_closure (hsq_sub_V hzR)⟩
    exact ⟨r, hr_pos, hfU.restrict hsub_U⟩
  let rOf : ℂ → ℝ := fun x ↦ by classical exact if hx : x ∈ σ then (hrect x hx).choose else 1
  have hrOf_pos : ∀ x, 0 < rOf x := fun x ↦ by
    classical
    dsimp [rOf]
    split_ifs with hx
    · exact (hrect x hx).choose_spec.1
    · exact zero_lt_one
  have hrOf_ac : ∀ x (hx : x ∈ σ),
      MemPlanarAC (hσ.isBounded.subset Set.inter_subset_right)
        (fun z : ↥(closedSq x (rOf x) ∩ σ) ↦ f ⟨z.1, z.2.2⟩) := fun x hx ↦ by
    have hrOf_eq : rOf x = (hrect x hx).choose := by
      classical
      simp [rOf, hx]
    rw [hrOf_eq]
    exact (hrect x hx).choose_spec.2
  obtain ⟨F, hFσ, hFcov⟩ := hσ.elim_nhds_subcover (fun x ↦ openSq x (rOf x))
    (fun x _ ↦ (isOpen_openSq x (rOf x)).mem_nhds (self_mem_openSq x (hrOf_pos x)))
  let n : ℕ := F.card
  let e : Fin n ≃ F := F.equivFin.symm
  let W : Fin n → Set ℂ := fun i ↦ openSq (e i).1 (rOf (e i).1)
  let R : Fin n → Set ℂ := fun i ↦ closedSq (e i).1 (rOf (e i).1)
  have hcov_fin : σ ⊆ ⋃ i : Fin n, W i := by
    intro z hz
    obtain ⟨x, hxF, hzx⟩ := Set.mem_iUnion₂.mp (hFcov hz)
    exact Set.mem_iUnion.mpr ⟨e.symm ⟨x, hxF⟩, by simpa [W] using hzx⟩
  obtain ⟨φ, hφ_smooth, _, _, hφ_supp, ⟨O, _, hσO, hφ_sum⟩⟩ :=
    exists_smooth_partitionOfUnity_of_isCompact hσ (fun i ↦ isOpen_openSq _ _) hcov_fin
  have hpiece : ∀ i : Fin n,
      MemPlanarAC hσ.isBounded (fun z : σ ↦ (φ i z.1 : ℂ) * f z) := by
    intro i
    have hRi_rect : IsClosedRectangle (R i) :=
      isClosedRectangle_closedSq (e i).1 (hrOf_pos (e i).1)
    have hRi_comp : IsCompact (R i ∩ σ) := hRi_rect.isCompact.inter_right hσ.isClosed
    have hφC_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℂ ↦ (φ i z : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (hφ_smooth i)
    have hφ_ac : MemPlanarAC (hσ.isBounded.subset Set.inter_subset_right)
        (fun w : ↥(R i ∩ σ) ↦ (φ i w.1 : ℂ)) :=
      memPlanarAC_of_memCkExt_top hRi_comp (MemCkExt.of_contDiff hφC_smooth)
    have hf_ac : MemPlanarAC (hσ.isBounded.subset Set.inter_subset_right)
        (fun w : ↥(R i ∩ σ) ↦ f ⟨w.1, w.2.2⟩) :=
      hrOf_ac (e i).1 (hFσ (e i).1 (e i).2)
    let g_i : ↥(R i ∩ σ) → ℂ := fun w ↦ (φ i w.1 : ℂ) * f ⟨w.1, w.2.2⟩
    have hgi_ac : MemPlanarAC (hσ.isBounded.subset Set.inter_subset_right) g_i :=
      hφ_ac.mul hf_ac
    have hgi_supp : Subtype.val '' tsupport g_i ⊆ interior (R i) := by
      have hts_sub : tsupport g_i ⊆ Subtype.val ⁻¹' tsupport (φ i) :=
        closure_minimal
          (fun w hw ↦ subset_tsupport (φ i) fun h0 ↦ hw (by simp [g_i, h0]))
          ((isClosed_tsupport (φ i)).preimage continuous_subtype_val)
      refine (Set.image_mono hts_sub).trans ((Set.image_preimage_subset _ _).trans ?_)
      exact (hφ_supp i).trans (interior_closedSq_eq_openSq (e i).1 (rOf (e i).1)).symm.subset
    have hext_ac : MemPlanarAC hσ.isBounded (zeroExtendFromInter g_i) :=
      memPlanarAC_zeroExtendFromInter hσ hRi_rect hgi_ac hgi_supp
    have hext_eq : zeroExtendFromInter g_i = fun z : σ ↦ (φ i z.1 : ℂ) * f z := by
      refine zeroExtendFromInter_restrict_eq_of_eq_zero
        (fun z : σ ↦ (φ i z.1 : ℂ) * f z) fun z hz_not ↦ ?_
      have hz_not_W : z.1 ∉ W i := fun hzW ↦
        hz_not (openSq_subset_closedSq (e i).1 (rOf (e i).1) hzW)
      have hφ0 : φ i z.1 = 0 :=
        Function.notMem_support.mp fun hs ↦ hz_not_W (hφ_supp i (subset_tsupport (φ i) hs))
      simp [hφ0]
    exact hext_eq ▸ hext_ac
  have hsum_ac : MemPlanarAC hσ.isBounded (fun z : σ ↦ ∑ i : Fin n, (φ i z.1 : ℂ) * f z) :=
    MemPlanarAC.finset_sum Finset.univ fun i _ ↦ hpiece i
  have hsum_eq : (fun z : σ ↦ ∑ i : Fin n, (φ i z.1 : ℂ) * f z) = f := by
    ext z
    rw [← Finset.sum_mul, ← Complex.ofReal_sum, hφ_sum z.1 (hσO z.2), Complex.ofReal_one, one_mul]
  exact hsum_eq ▸ hsum_ac

/-- Bundled `PlanarBV σ` version of the Patching Lemma: for compact `σ ⊆ ℂ` and `f : PlanarBV σ`,
`f ∈ planarAC σ hσ.isBounded` iff `f` restricts to `planarAC U _` on a compact relative
neighbourhood `U` of every point `x ∈ σ`. -/
theorem PlanarBV.mem_planarAC_iff_forall_exists_isCompactNbhdIn {σ : Set ℂ} (hσ : IsCompact σ)
    (f : PlanarBV σ) :
    f ∈ planarAC σ hσ.isBounded ↔
      ∀ x ∈ σ, ∃ (U : Set ℂ) (hU : IsCompactNbhdIn σ x U),
        PlanarBV.restrict hU.subset f ∈ planarAC U (hσ.isBounded.subset hU.subset) := by
  rw [← PlanarBV.memPlanarAC_iff (hσ := hσ.isBounded),
    memPlanarAC_iff_forall_exists_isCompactNbhdIn hσ (f : σ → ℂ)]
  refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · obtain ⟨U, hU, hfU⟩ := h x hx
    exact ⟨U, hU, (PlanarBV.memPlanarAC_iff (hσ := hσ.isBounded.subset hU.subset)
      (f := PlanarBV.restrict hU.subset f)).mp hfU⟩
  · obtain ⟨U, hU, hfU⟩ := h x hx
    exact ⟨U, hU, (PlanarBV.memPlanarAC_iff (hσ := hσ.isBounded.subset hU.subset)
      (f := PlanarBV.restrict hU.subset f)).mpr hfU⟩

/-! ### Disjoint compact unions -/

/-- If `σ₁, σ₂ ⊆ ℂ` are disjoint compact planar sets and `f : ↥(σ₁ ∪ σ₂) → ℂ` restricts to
`AC(σ₁)` on `σ₁` and to `AC(σ₂)` on `σ₂`, then `f` belongs to `AC(σ₁ ∪ σ₂)`. -/
theorem memPlanarAC_union_of_disjoint {σ₁ σ₂ : Set ℂ} (hdisj : Disjoint σ₁ σ₂)
    (hσ₁ : IsCompact σ₁) (hσ₂ : IsCompact σ₂) {f : ↥(σ₁ ∪ σ₂) → ℂ}
    (hf₁ : MemPlanarAC hσ₁.isBounded (fun z : σ₁ ↦ f ⟨z.1, Or.inl z.2⟩))
    (hf₂ : MemPlanarAC hσ₂.isBounded (fun z : σ₂ ↦ f ⟨z.1, Or.inr z.2⟩)) :
    MemPlanarAC (hσ₁.union hσ₂).isBounded f := by
  obtain ⟨V₁, V₂, hV₁_open, hV₂_open, hσ₁_V₁, hσ₂_V₂, hV_disj⟩ :=
    normal_separation hσ₁.isClosed hσ₂.isClosed hdisj
  have hcl₁_sub : closure V₁ ⊆ V₂ᶜ :=
    closure_minimal (Set.disjoint_left.mp hV_disj) hV₂_open.isClosed_compl
  have hcl₂_sub : closure V₂ ⊆ V₁ᶜ :=
    closure_minimal (Set.disjoint_right.mp hV_disj) hV₁_open.isClosed_compl
  have hinter₁ : (σ₁ ∪ σ₂) ∩ closure V₁ = σ₁ := by
    ext z
    refine ⟨fun ⟨hz_un, hz_cl⟩ ↦ ?_, fun hz₁ ↦ ⟨Or.inl hz₁, subset_closure (hσ₁_V₁ hz₁)⟩⟩
    rcases hz_un with hz₁ | hz₂
    · exact hz₁
    · exact False.elim (hcl₁_sub hz_cl (hσ₂_V₂ hz₂))
  have hinter₂ : (σ₁ ∪ σ₂) ∩ closure V₂ = σ₂ := by
    ext z
    refine ⟨fun ⟨hz_un, hz_cl⟩ ↦ ?_, fun hz₂ ↦ ⟨Or.inr hz₂, subset_closure (hσ₂_V₂ hz₂)⟩⟩
    rcases hz_un with hz₁ | hz₂
    · exact False.elim (hcl₂_sub hz_cl (hσ₁_V₁ hz₁))
    · exact hz₂
  refine (memPlanarAC_iff_forall_exists_isCompactNbhdIn (hσ₁.union hσ₂) f).mpr fun x hx ↦ ?_
  rcases hx with hx₁ | hx₂
  · have hU₁ : IsCompactNbhdIn (σ₁ ∪ σ₂) x σ₁ :=
      isCompactNbhdIn_iff.mpr ⟨Or.inl hx₁, V₁, hV₁_open, hσ₁_V₁ hx₁, hinter₁.symm⟩
    exact ⟨σ₁, hU₁, hf₁⟩
  · have hU₂ : IsCompactNbhdIn (σ₁ ∪ σ₂) x σ₂ :=
      isCompactNbhdIn_iff.mpr ⟨Or.inr hx₂, V₂, hV₂_open, hσ₂_V₂ hx₂, hinter₂.symm⟩
    exact ⟨σ₂, hU₂, hf₂⟩

/-- For disjoint compact planar sets `σ₁, σ₂ ⊆ ℂ`, a function `f : ↥(σ₁ ∪ σ₂) → ℂ` belongs to
`AC(σ₁ ∪ σ₂)` if and only if `f|_{σ₁} ∈ AC(σ₁)` and `f|_{σ₂} ∈ AC(σ₂)`. -/
theorem memPlanarAC_union_iff_of_disjoint {σ₁ σ₂ : Set ℂ} (hdisj : Disjoint σ₁ σ₂)
    (hσ₁ : IsCompact σ₁) (hσ₂ : IsCompact σ₂) (f : ↥(σ₁ ∪ σ₂) → ℂ) :
    MemPlanarAC (hσ₁.union hσ₂).isBounded f ↔
      MemPlanarAC hσ₁.isBounded (fun z : σ₁ ↦ f ⟨z.1, Or.inl z.2⟩) ∧
        MemPlanarAC hσ₂.isBounded (fun z : σ₂ ↦ f ⟨z.1, Or.inr z.2⟩) :=
  ⟨fun hf ↦ ⟨hf.restrict Set.subset_union_left, hf.restrict Set.subset_union_right⟩,
    fun ⟨hf₁, hf₂⟩ ↦ memPlanarAC_union_of_disjoint hdisj hσ₁ hσ₂ hf₁ hf₂⟩

private def piecewiseUnion {σ₁ σ₂ : Set ℂ} (f₁ : σ₁ → ℂ) (f₂ : σ₂ → ℂ) : ↥(σ₁ ∪ σ₂) → ℂ :=
  fun z ↦ by
    classical
    exact if hz₁ : z.1 ∈ σ₁ then f₁ ⟨z.1, hz₁⟩ else f₂ ⟨z.1, z.2.resolve_left hz₁⟩

private lemma piecewiseUnion_apply_left {σ₁ σ₂ : Set ℂ} (f₁ : σ₁ → ℂ) (f₂ : σ₂ → ℂ)
    {z : ↥(σ₁ ∪ σ₂)} (hz₁ : z.1 ∈ σ₁) :
    piecewiseUnion f₁ f₂ z = f₁ ⟨z.1, hz₁⟩ := by
  classical
  simp [piecewiseUnion, hz₁]

private lemma piecewiseUnion_apply_right {σ₁ σ₂ : Set ℂ} (hdisj : Disjoint σ₁ σ₂)
    (f₁ : σ₁ → ℂ) (f₂ : σ₂ → ℂ) {z : ↥(σ₁ ∪ σ₂)} (hz₂ : z.1 ∈ σ₂) :
    piecewiseUnion f₁ f₂ z = f₂ ⟨z.1, hz₂⟩ := by
  classical
  simp [piecewiseUnion, Set.disjoint_right.mp hdisj hz₂]

/-- `ℂ`-algebra isomorphism `AC(σ₁ ∪ σ₂) ≃ₐ[ℂ] AC(σ₁) × AC(σ₂)` for disjoint compact planar sets
`σ₁, σ₂ ⊆ ℂ`. -/
def planarACUnionEquivProd {σ₁ σ₂ : Set ℂ} (hdisj : Disjoint σ₁ σ₂)
    (hσ₁ : IsCompact σ₁) (hσ₂ : IsCompact σ₂) :
    planarAC (σ₁ ∪ σ₂) (hσ₁.union hσ₂).isBounded ≃ₐ[ℂ]
      planarAC σ₁ hσ₁.isBounded × planarAC σ₂ hσ₂.isBounded where
  toFun f :=
    (planarACRestrict Set.subset_union_left (hσ₁.union hσ₂).isBounded f,
      planarACRestrict Set.subset_union_right (hσ₁.union hσ₂).isBounded f)
  invFun fg :=
    let fn := piecewiseUnion (fg.1.1 : σ₁ → ℂ) (fg.2.1 : σ₂ → ℂ)
    have hr₁ : (fun z : σ₁ ↦ fn ⟨z.1, Or.inl z.2⟩) = (fg.1.1 : σ₁ → ℂ) :=
      funext fun z ↦ piecewiseUnion_apply_left _ _ z.2
    have hr₂ : (fun z : σ₂ ↦ fn ⟨z.1, Or.inr z.2⟩) = (fg.2.1 : σ₂ → ℂ) :=
      funext fun z ↦ piecewiseUnion_apply_right hdisj _ _ z.2
    have hAC : MemPlanarAC (hσ₁.union hσ₂).isBounded fn :=
      memPlanarAC_union_of_disjoint hdisj hσ₁ hσ₂
        (hr₁ ▸ ⟨fg.1.1.memPlanarBV, fg.1.2⟩)
        (hr₂ ▸ ⟨fg.2.1.memPlanarBV, fg.2.2⟩)
    ⟨⟨fn, hAC.1⟩, hAC.2⟩
  left_inv f := by
    ext z
    rcases z.2 with hz₁ | hz₂
    · exact piecewiseUnion_apply_left _ _ hz₁
    · exact piecewiseUnion_apply_right hdisj _ _ hz₂
  right_inv fg := by
    ext z
    · exact piecewiseUnion_apply_left _ _ z.2
    · exact piecewiseUnion_apply_right hdisj _ _ z.2
  map_mul' _ _ := by ext z <;> rfl
  map_add' _ _ := by ext z <;> rfl
  commutes' _ := by ext z <;> rfl

@[simp, grind =]
theorem planarACUnionEquivProd_apply_fst {σ₁ σ₂ : Set ℂ} (hdisj : Disjoint σ₁ σ₂)
    (hσ₁ : IsCompact σ₁) (hσ₂ : IsCompact σ₂)
    (f : planarAC (σ₁ ∪ σ₂) (hσ₁.union hσ₂).isBounded) :
    (planarACUnionEquivProd hdisj hσ₁ hσ₂ f).1 =
      planarACRestrict Set.subset_union_left (hσ₁.union hσ₂).isBounded f := by
  rfl

@[simp, grind =]
theorem planarACUnionEquivProd_apply_snd {σ₁ σ₂ : Set ℂ} (hdisj : Disjoint σ₁ σ₂)
    (hσ₁ : IsCompact σ₁) (hσ₂ : IsCompact σ₂)
    (f : planarAC (σ₁ ∪ σ₂) (hσ₁.union hσ₂).isBounded) :
    (planarACUnionEquivProd hdisj hσ₁ hσ₂ f).2 =
      planarACRestrict Set.subset_union_right (hσ₁.union hσ₂).isBounded f := by
  rfl

@[simp, grind =]
theorem planarACUnionEquivProd_symm_apply_of_mem_left {σ₁ σ₂ : Set ℂ} (hdisj : Disjoint σ₁ σ₂)
    (hσ₁ : IsCompact σ₁) (hσ₂ : IsCompact σ₂)
    (fg : planarAC σ₁ hσ₁.isBounded × planarAC σ₂ hσ₂.isBounded)
    {z : ↥(σ₁ ∪ σ₂)} (hz₁ : z.1 ∈ σ₁) :
    ((planarACUnionEquivProd hdisj hσ₁ hσ₂).symm fg).1 z = fg.1.1 ⟨z.1, hz₁⟩ :=
  piecewiseUnion_apply_left _ _ hz₁

@[simp, grind =]
theorem planarACUnionEquivProd_symm_apply_of_mem_right {σ₁ σ₂ : Set ℂ} (hdisj : Disjoint σ₁ σ₂)
    (hσ₁ : IsCompact σ₁) (hσ₂ : IsCompact σ₂)
    (fg : planarAC σ₁ hσ₁.isBounded × planarAC σ₂ hσ₂.isBounded)
    {z : ↥(σ₁ ∪ σ₂)} (hz₂ : z.1 ∈ σ₂) :
    ((planarACUnionEquivProd hdisj hσ₁ hσ₂).symm fg).1 z = fg.2.1 ⟨z.1, hz₂⟩ :=
  piecewiseUnion_apply_right hdisj _ _ hz₂

/-- For disjoint compact planar sets `σ₁, σ₂ ⊆ ℂ`, the idempotent indicator equal to `1` on `σ₁`
and `0` on `σ₂` belongs to `AC(σ₁ ∪ σ₂)`. -/
theorem memPlanarAC_indicator_left_of_disjoint {σ₁ σ₂ : Set ℂ} (hdisj : Disjoint σ₁ σ₂)
    (hσ₁ : IsCompact σ₁) (hσ₂ : IsCompact σ₂) :
    MemPlanarAC (hσ₁.union hσ₂).isBounded
      (fun z : ↥(σ₁ ∪ σ₂) ↦ by classical exact if z.1 ∈ σ₁ then (1 : ℂ) else 0) := by
  classical
  refine memPlanarAC_union_of_disjoint hdisj hσ₁ hσ₂ ?_ ?_
  · simpa using memPlanarAC_const hσ₁.isBounded 1
  · have hzero : (fun z : σ₂ ↦ if z.1 ∈ σ₁ then (1 : ℂ) else 0) = fun _ : σ₂ ↦ 0 :=
      funext fun z ↦ ite_eq_right_iff.mpr fun hz₁ ↦ absurd hz₁ (Set.disjoint_right.mp hdisj z.2)
    rw [hzero]
    exact memPlanarAC_const hσ₂.isBounded 0

end

end Papers.arxiv_2206_00986
