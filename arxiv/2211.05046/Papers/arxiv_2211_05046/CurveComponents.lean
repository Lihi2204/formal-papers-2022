module

/- Source paper attribution (adapted work):
   Adapted from: Giovanni Domenico Di Salvo (Giovanni D. Di Salvo), "Extended explanation of
   Orevkov's paper on proper holomorphic embeddings of complements of Cantor sets in C^2 and a
   discussion of their measure", arXiv:2211.05046 (v3), https://arxiv.org/abs/2211.05046
   (DOI: 10.48550/arXiv.2211.05046v2). Copyright (c) 2022 Giovanni Domenico Di Salvo, retained
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode); provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original author or licensor is implied.
-/

public import «Papers».arxiv_2211_05046.ShearCurves
public import «Papers».arxiv_2211_05046.SphericalCantor

/-!
# Vertical and Horizontal Curve Components, Disk Decompositions, and Pair-of-Pants Splitting

Publicly re-exports `Papers.arxiv_2211_05046.ShearCurves` and completes Sections 2.3
(spherical-diameter Lemma 2.2), 3.1, 3.2, and 3.3 of `arXiv:2211.05046v3`.

## Main declarations

* `Papers.arxiv_2211_05046.ComplexRatMap.exists_puncturedDisk_decomp_sphericalDiam`.
* `Papers.arxiv_2211_05046.deltaSet`, `Papers.arxiv_2211_05046.compactK`,
  `Papers.arxiv_2211_05046.deltaPoleComponent`,
  `Papers.arxiv_2211_05046.deltaSet_eq_preimage_compl`,
  `Papers.arxiv_2211_05046.compactK_eq_preimage_bidisk`,
  `Papers.arxiv_2211_05046.image_gammaMap_compactK`.
* `Papers.arxiv_2211_05046.HasPoleDiskDecomp`,
  `Papers.arxiv_2211_05046.exists_radius_hasPoleDiskDecomp`,
  `Papers.arxiv_2211_05046.HasPoleDiskDecomp.curve_components`,
  `Papers.arxiv_2211_05046.exists_radius_prop_gen`.
* `Papers.arxiv_2211_05046.HasPairOfPantsStep`,
  `Papers.arxiv_2211_05046.exists_radius_prop_monotone`,
  `Papers.arxiv_2211_05046.exists_distinct_pole_in_component_add_two`.

## Source correspondence

* Section 2.3 (`\label{analysis}`, `main.tex` lines 247–265):
  `ComplexRatMap.exists_puncturedDisk_decomp_sphericalDiam`.
* Section 3.1 (`\label{gen}`, `\label{disjcomp}`, `\label{split}`, `\label{vh}`, lines 297–321):
  `HasPoleDiskDecomp`, `exists_radius_hasPoleDiskDecomp`, `HasPoleDiskDecomp.curve_components`,
  `exists_radius_prop_gen`.
* Section 3.2 (`\label{sets}`, `\label{delta}`, `\label{small}`, lines 326–367):
  `deltaSet`, `deltaSet_eq_preimage_compl`, `compactK`, `HasPoleDiskDecomp.compDiam_deltaSet_lt`.
* Section 3.3 (`\label{pp}`, `\label{prop:monotone}`, `\label{deltadecr}`, `\label{kincr}`,
  lines 371–408): `HasPairOfPantsStep`, `exists_radius_prop_monotone`,
  `exists_distinct_pole_in_component_add_two`.
-/

@[expose] public section

open Filter Function Metric Polynomial Set Topology
open scoped Manifold OnePoint Papers.arxiv_2211_05046

namespace Papers.arxiv_2211_05046

/-! ### 1. Metric-diameter form of Lemma 2.2 (`\label{analysis}`) and topological helpers -/

/-- **Spherical-diameter form of Lemma 2.2 (`\label{analysis}`):** for `r` with `r.HasSimplePoles`,
`ε_diam > 0`, and `T₀ : ℝ`, there exists `T₁ ≥ max T₀ 1` such that for all `T ≥ T₁`,
`r.omegaSetWithPoles T` decomposes into pairwise-closure-disjoint open connected disks `U p`
(`p ∈ r.poleFinset`) with `Metric.diam (U p) < ε_diam` and `Metric.diam (U p \ {p}) < ε_diam`. -/
theorem ComplexRatMap.exists_puncturedDisk_decomp_sphericalDiam {r : ComplexRatMap}
    (hs : r.HasSimplePoles) (T₀ : ℝ) {ε_diam : ℝ} (hε : 0 < ε_diam) :
    ∃ T₁ : ℝ, max T₀ 1 ≤ T₁ ∧ ∀ T : ℝ, T₁ ≤ T →
      ∃ U : OnePoint ℂ → Set (OnePoint ℂ),
        (∀ p ∈ r.poleFinset, IsOpen (U p) ∧ IsConnected (U p) ∧ p ∈ U p ∧
          Metric.diam (U p) < ε_diam ∧ Metric.diam (U p \ {p}) < ε_diam) ∧
        (∀ p ∈ r.poleFinset, ∀ q ∈ r.poleFinset, p ≠ q →
          Disjoint (closure (U p)) (closure (U q))) ∧
        r.omegaSetWithPoles T = ⋃ p ∈ r.poleFinset, U p ∧
        r.omegaSet T = ⋃ p ∈ r.poleFinset, (U p \ {p}) ∧
        (∀ p ∈ r.poleFinset, IsOpen (U p \ {p}) ∧ IsConnected (U p \ {p}) ∧
          Nonempty (↑(U p \ {p}) ≃ₜ ↑(Metric.ball (0 : ℂ) 1 \ {0}))) ∧
        (∀ w : ℂ, T < ‖w‖ → ∀ p ∈ r.poleFinset,
          ∃! z, z ∈ U p \ {p} ∧ r.eval z = (w : OnePoint ℂ)) := by
  have hr_pos : 0 < ε_diam / 3 := by positivity
  obtain ⟨T₁, hT₁, hdecomp⟩ := r.exists_puncturedDisk_decomp_of_hasSimplePoles hs T₀
    (O := fun p ↦ Metric.ball p (ε_diam / 3)) (fun p _ ↦ Metric.ball_mem_nhds p hr_pos)
  refine ⟨T₁, hT₁, fun T hT ↦ ?_⟩
  obtain ⟨U, hU_base, hU_disj, homega_w, homega, hpunc, hsol⟩ := hdecomp T hT
  refine ⟨U, fun p hp ↦ ?_, hU_disj, homega_w, homega, hpunc, hsol⟩
  obtain ⟨hUo, hUc, hpU, hU_sub⟩ := hU_base p hp
  have hUp_sub : U p ⊆ Metric.ball p (ε_diam / 3) := subset_closure.trans hU_sub
  have hdiam_lt : Metric.diam (U p) < ε_diam :=
    (Metric.diam_mono hUp_sub Metric.isBounded_ball).trans_lt
      ((Metric.diam_ball hr_pos.le).trans_lt (by linarith))
  exact ⟨hUo, hUc, hpU, hdiam_lt,
    (Metric.diam_mono Set.sdiff_subset (Metric.isBounded_ball.subset hUp_sub)).trans_lt hdiam_lt⟩

private lemma isBounded_onePoint_complex (s : Set (OnePoint ℂ)) : Bornology.IsBounded s :=
  Metric.isBounded_iff.mpr ⟨Real.pi, fun x _ y _ ↦ sphericalDistC_le_pi x y⟩

private lemma exists_disjoint_closedBall_radius (S : Finset (OnePoint ℂ)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r_ball : ℝ, 0 < r_ball ∧ 2 * r_ball < δ ∧
      ∀ p ∈ S, ∀ q ∈ S, p ≠ q →
        Disjoint (Metric.closedBall p r_ball) (Metric.closedBall q r_ball) := by
  classical
  let P : Finset (OnePoint ℂ × OnePoint ℂ) := (S ×ˢ S).filter fun pq ↦ pq.1 ≠ pq.2
  let d_sep : ℝ := if hP : P.Nonempty then P.inf' hP fun pq ↦ dist pq.1 pq.2 else 1
  have hd_pos : 0 < d_sep := by
    dsimp only [d_sep]; split_ifs with hP
    · rw [Finset.lt_inf'_iff]; exact fun pq hpq ↦ dist_pos.mpr (Finset.mem_filter.mp hpq).2
    · exact zero_lt_one
  let r_ball : ℝ := min (δ / 3) (d_sep / 3)
  refine ⟨r_ball, lt_min (by positivity) (by positivity),
    by linarith [min_le_left (δ / 3) (d_sep / 3)],
    fun p hp q hq hpq ↦ Set.disjoint_left.mpr fun z hzp hzq ↦ ?_⟩
  have hmemP : (p, q) ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hq⟩, hpq⟩
  have hP_ne : P.Nonempty := ⟨(p, q), hmemP⟩
  have hd_le : d_sep ≤ dist p q := by
    dsimp only [d_sep]; simp only [hP_ne, ↓reduceDIte]
    exact Finset.inf'_le (fun pq ↦ dist pq.1 pq.2) hmemP
  have htri : dist p q ≤ dist z p + dist z q := by rw [dist_comm z p]; exact dist_triangle p z q
  have h1 : dist z p ≤ d_sep / 3 := (Metric.mem_closedBall.mp hzp).trans (min_le_right _ _)
  have h2 : dist z q ≤ d_sep / 3 := (Metric.mem_closedBall.mp hzq).trans (min_le_right _ _)
  linarith

private lemma eq_connectedComponentIn_of_biUnion_disjoint {S : Finset (OnePoint ℂ)}
    {U : OnePoint ℂ → Set (OnePoint ℂ)} {Δ : Set (OnePoint ℂ)}
    (hΔ : Δ = ⋃ p ∈ S, U p) (hU : ∀ p ∈ S, IsOpen (U p) ∧ IsConnected (U p) ∧ p ∈ U p)
    (hdisj : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → Disjoint (U p) (U q)) {p : OnePoint ℂ} (hp : p ∈ S) :
    U p = connectedComponentIn Δ p := by
  refine Subset.antisymm ((hU p hp).2.1.isPreconnected.subset_connectedComponentIn (hU p hp).2.2
    (hΔ ▸ Set.subset_biUnion_of_mem hp)) ?_
  have hpΔ : p ∈ Δ := hΔ ▸ Set.mem_biUnion hp (hU p hp).2.2
  rw [connectedComponentIn_eq_image hpΔ]; rintro _ ⟨y, hy, rfl⟩
  let V : Set Δ := (Subtype.val : Δ → OnePoint ℂ) ⁻¹' U p
  have hVc_eq : Vᶜ = (Subtype.val : Δ → OnePoint ℂ) ⁻¹' (⋃ q ∈ S, ⋃ (_ : q ≠ p), U q) := by
    ext ⟨x, hxΔ⟩; simp only [V, Set.mem_compl_iff, Set.mem_preimage, Set.mem_iUnion]
    refine ⟨fun hnot ↦ ?_, fun ⟨q, hq, hqp, hxq⟩ hxp ↦
      Set.disjoint_left.mp (hdisj q hq p hp hqp) hxq hxp⟩
    rw [hΔ, Set.mem_iUnion₂] at hxΔ; obtain ⟨q, hq, hxq⟩ := hxΔ
    exact ⟨q, hq, fun hqp ↦ hnot (hqp ▸ hxq), hxq⟩
  have hVcl : IsClopen V := ⟨isOpen_compl_iff.mp (by
    rw [hVc_eq]
    exact (isOpen_biUnion fun q hq ↦ isOpen_iUnion fun _ ↦ (hU q hq).1).preimage
      continuous_subtype_val), (hU p hp).1.preimage continuous_subtype_val⟩
  exact hVcl.connectedComponent_subset (hU p hp).2.2 hy

private lemma closure_biUnion_finset_eq (S : Finset (OnePoint ℂ))
    (f : OnePoint ℂ → Set (OnePoint ℂ)) :
    closure (⋃ s ∈ S, f s) = ⋃ s ∈ S, closure (f s) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert _ _ _ ih => simp [closure_union, ih]

private lemma infinite_punctured_unitDisk : (Metric.ball (0 : ℂ) 1 \ {(0 : ℂ)}).Infinite := by
  let f : ℕ → ↑(Metric.ball (0 : ℂ) 1 \ {(0 : ℂ)}) := fun k ↦
    ⟨((1 / ((k : ℝ) + 2) : ℝ) : ℂ), by
      have hk_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have hk_gt1 : (1 : ℝ) < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (div_pos zero_lt_one hk_pos)]; exact (div_lt_one hk_pos).mpr hk_gt1
      · rw [Set.mem_singleton_iff, Complex.ofReal_eq_zero]; exact one_div_ne_zero hk_pos.ne'⟩
  have hf_inj : Function.Injective f := fun j k hjk ↦ by
    have heq := Complex.ofReal_injective (congrArg Subtype.val hjk)
    have hj_pos : (0 : ℝ) < (j : ℝ) + 2 := by positivity
    have hk_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    rw [div_eq_div_iff hj_pos.ne' hk_pos.ne', one_mul, one_mul] at heq
    exact Nat.cast_injective (by linarith : (j : ℝ) = k)
  have : Infinite ↑(Metric.ball (0 : ℂ) 1 \ {(0 : ℂ)}) := Infinite.of_injective f hf_inj
  exact Set.infinite_coe_iff.mp this

/-! ### 2. Sets `Δ_n`, `K_n`, and canonical pole components `deltaPoleComponent` -/

/-- Exterior preimage set $\Delta_n = \gamma_n^{-1}(A_n \setminus B_n)$ (`main.tex` line 329). -/
noncomputable def deltaSet (ε : ℕ → ℝ) (a : ℕ → ℂ) (R : ℕ → ℝ) (n : ℕ) : Set (OnePoint ℂ) :=
  gammaMap ε a n ⁻¹'
    (curveA ε a n \ (((↑) : EuclideanSpace ℂ (Fin 2) → OnePoint _) '' bidiskB R n))
/-- Definitional unfolding of `deltaSet`. -/
theorem deltaSet_def (ε : ℕ → ℝ) (a : ℕ → ℂ) (R : ℕ → ℝ) (n : ℕ) :
    deltaSet ε a R n = gammaMap ε a n ⁻¹'
      (curveA ε a n \ (((↑) : EuclideanSpace ℂ (Fin 2) → OnePoint _) '' bidiskB R n)) := rfl
/-- **Equation (3.4) (`\label{delta}`):**
$\Delta_n = \gamma_n^{-1}(\overline{\mathbb{C}^2} \setminus B_n)$. -/
theorem deltaSet_eq_preimage_compl (ε : ℕ → ℝ) (a : ℕ → ℂ) (R : ℕ → ℝ) (n : ℕ) :
    deltaSet ε a R n =
      gammaMap ε a n ⁻¹' ((((↑) : EuclideanSpace ℂ (Fin 2) → OnePoint _) '' bidiskB R n)ᶜ) := by
  ext z
  simp only [deltaSet_def, Set.mem_preimage, Set.mem_sdiff, Set.mem_compl_iff, mem_curveA_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨z, rfl⟩, h⟩⟩
@[simp, grind =] theorem mem_deltaSet_iff {ε : ℕ → ℝ} {a : ℕ → ℂ} {R : ℕ → ℝ} {n : ℕ}
    {z : OnePoint ℂ} : z ∈ deltaSet ε a R n ↔
      gammaMap ε a n z ∉ ((↑) : EuclideanSpace ℂ (Fin 2) → OnePoint _) '' bidiskB R n := by
  rw [deltaSet_eq_preimage_compl]; rfl
/-- `deltaSet ε a R n` depends only on `ε 1..ε n`, `a 1..a n`, and `R n`. -/
theorem deltaSet_congr_prefix {ε ε' : ℕ → ℝ} {a a' : ℕ → ℂ} {R R' : ℕ → ℝ} {n : ℕ}
    (hε : ∀ j, 1 ≤ j → j ≤ n → ε j = ε' j) (ha : ∀ j, 1 ≤ j → j ≤ n → a j = a' j)
    (hR : R n = R' n) : deltaSet ε a R n = deltaSet ε' a' R' n := by
  ext z; simp only [mem_deltaSet_iff, gammaMap_congr_prefix hε ha z, bidiskB_def, hR]
/-- Under `IsGenericPrefix N ε a` (`n ≤ N`), `deltaSet ε a R n` is open in `OnePoint ℂ`. -/
theorem isOpen_deltaSet {N : ℕ} {ε : ℕ → ℝ} {a : ℕ → ℂ}
    (hgen : IsGenericPrefix N ε a) {n : ℕ} (hn : n ≤ N) (R : ℕ → ℝ) :
    IsOpen (deltaSet ε a R n) := by
  rw [deltaSet_eq_preimage_compl]
  exact ((isCompact_bidiskB R n).image OnePoint.continuous_coe).isClosed.isOpen_compl.preimage
    (continuous_gammaMap hgen hn)
/-- Every pole in `gammaPoleFinset hgen hn` lies in `deltaSet ε a R n`. -/
theorem gammaPoleFinset_subset_deltaSet {N : ℕ} {ε : ℕ → ℝ} {a : ℕ → ℂ}
    (hgen : IsGenericPrefix N ε a) {n : ℕ} (hn : n ≤ N) (R : ℕ → ℝ) :
    (gammaPoleFinset hgen hn : Set (OnePoint ℂ)) ⊆ deltaSet ε a R n := by
  intro z hz; rw [Finset.mem_coe, mem_gammaPoleFinset_iff] at hz
  rw [mem_deltaSet_iff, hz]; exact OnePoint.infty_notMem_image_coe

/-- For `1 ≤ n ≤ N`, `deltaSet ε a R n` equals
`r_{n-1}.omegaSetWithPoles (R n) ∪ r_n.omegaSetWithPoles (R n)`. -/
theorem deltaSet_eq_union_omegaSetWithPoles {N : ℕ} {ε : ℕ → ℝ} {a : ℕ → ℂ}
    (hgen : IsGenericPrefix N ε a) {n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ N) (R : ℕ → ℝ) :
    deltaSet ε a R n =
      (ratMapOfGeneric hgen (by omega : n - 1 ≤ N)).omegaSetWithPoles (R n) ∪
        (ratMapOfGeneric hgen hn).omegaSetWithPoles (R n) := by
  obtain ⟨hpre, hval⟩ := gammaMap_eq_ratPair hgen hn1 hn
  set r0 := ratMapOfGeneric hgen (by omega : n - 1 ≤ N)
  set r1 := ratMapOfGeneric hgen hn
  ext z
  by_cases hzp : z ∈ (r0.poleFinset : Set (OnePoint ℂ)) ∪ (r1.poleFinset : Set (OnePoint ℂ))
  · have hgm_inf : gammaMap ε a n z = ∞ := by
      have : z ∈ gammaMap ε a n ⁻¹' {∞} := by rw [hpre]; exact hzp
      exact this
    have hlhs : z ∈ deltaSet ε a R n := by
      rw [mem_deltaSet_iff, hgm_inf]; exact OnePoint.infty_notMem_image_coe
    exact iff_of_true hlhs (hzp.imp
      (fun h0 ↦ (r0.mem_omegaSetWithPoles_iff (R n) z).mpr (Or.inl h0))
      (fun h1 ↦ (r1.mem_omegaSetWithPoles_iff (R n) z).mpr (Or.inl h1)))
  · obtain ⟨w₀, w₁, hw₀, hw₁, hgm⟩ := hval z hzp
    have hnot0 : z ∉ r0.poleFinset := fun h ↦ hzp (Or.inl h)
    have hnot1 : z ∉ r1.poleFinset := fun h ↦ hzp (Or.inr h)
    rw [mem_deltaSet_iff, hgm, Set.mem_union, r0.mem_omegaSetWithPoles_iff,
      r1.mem_omegaSetWithPoles_iff]
    have h0_iff : z ∈ r0.omegaSet (R n) ↔ R n < ‖w₀‖ := by
      rw [r0.mem_omegaSet_iff, hw₀]; simp [show z ∉ (r0.poleFinset : Set _) from hnot0]
    have h1_iff : z ∈ r1.omegaSet (R n) ↔ R n < ‖w₁‖ := by
      rw [r1.mem_omegaSet_iff, hw₁]; simp [show z ∉ (r1.poleFinset : Set _) from hnot1]
    simp only [hnot0, hnot1, false_or, h0_iff, h1_iff]
    by_cases hodd : Odd n
    · simp only [hodd, ↓reduceIte, (OnePoint.coe_injective).mem_set_image, mem_bidiskB_iff,
        c2_zero, c2_one, not_and_or, not_le]
    · simp only [hodd, ↓reduceIte, (OnePoint.coe_injective).mem_set_image, mem_bidiskB_iff,
        c2_zero, c2_one, not_and_or, not_le, or_comm]

/-- Exhaustion compacts $K_0 = \emptyset$ and $K_{n+1} = \overline{\mathbb{C}} \setminus
\Delta_{n+1}$ (`main.tex` lines 360–361). -/
noncomputable def compactK (ε : ℕ → ℝ) (a : ℕ → ℂ) (R : ℕ → ℝ) : ℕ → Set (OnePoint ℂ)
  | 0 => ∅
  | n + 1 => (deltaSet ε a R (n + 1))ᶜ
/-- Definitional unfolding of `compactK`. -/
theorem compactK_def (ε : ℕ → ℝ) (a : ℕ → ℂ) (R : ℕ → ℝ) (n : ℕ) :
    compactK ε a R n = match n with | 0 => ∅ | m + 1 => (deltaSet ε a R (m + 1))ᶜ := by
  cases n <;> rfl
@[simp, grind =] theorem compactK_zero (ε : ℕ → ℝ) (a : ℕ → ℂ) (R : ℕ → ℝ) :
    compactK ε a R 0 = ∅ := rfl
@[simp, grind =] theorem compactK_succ (ε : ℕ → ℝ) (a : ℕ → ℂ) (R : ℕ → ℝ) (n : ℕ) :
    compactK ε a R (n + 1) = (deltaSet ε a R (n + 1))ᶜ := rfl
/-- For `1 ≤ n`, `compactK ε a R n = (deltaSet ε a R n)ᶜ`. -/
theorem compactK_eq_compl_deltaSet {ε : ℕ → ℝ} {a : ℕ → ℂ} {R : ℕ → ℝ} {n : ℕ} (hn1 : 1 ≤ n) :
    compactK ε a R n = (deltaSet ε a R n)ᶜ := by
  obtain ⟨_, rfl⟩ := Nat.exists_eq_add_of_le' hn1; rfl
/-- For `1 ≤ n`, $K_n = \gamma_n^{-1}(B_n)$ (`main.tex` line 360). -/
theorem compactK_eq_preimage_bidisk {ε : ℕ → ℝ} {a : ℕ → ℂ} {R : ℕ → ℝ} {n : ℕ} (hn1 : 1 ≤ n) :
    compactK ε a R n =
      gammaMap ε a n ⁻¹' (((↑) : EuclideanSpace ℂ (Fin 2) → OnePoint _) '' bidiskB R n) := by
  rw [compactK_eq_compl_deltaSet hn1, deltaSet_eq_preimage_compl]; ext z; simp
/-- **Equation (4.6) (`\label{mid}`):** for `1 ≤ n`, $\gamma_n(K_n) = A_n \cap B_n$. -/
theorem image_gammaMap_compactK {ε : ℕ → ℝ} {a : ℕ → ℂ} {R : ℕ → ℝ} {n : ℕ} (hn1 : 1 ≤ n) :
    gammaMap ε a n '' compactK ε a R n =
      curveA ε a n ∩ (((↑) : EuclideanSpace ℂ (Fin 2) → OnePoint _) '' bidiskB R n) := by
  rw [compactK_eq_preimage_bidisk hn1, Set.image_preimage_eq_range_inter, curveA_def]
/-- `compactK ε a R n` depends only on `ε 1..ε n`, `a 1..a n`, and `R n`. -/
theorem compactK_congr_prefix {ε ε' : ℕ → ℝ} {a a' : ℕ → ℂ} {R R' : ℕ → ℝ} {n : ℕ}
    (hε : ∀ j, 1 ≤ j → j ≤ n → ε j = ε' j) (ha : ∀ j, 1 ≤ j → j ≤ n → a j = a' j)
    (hR : R n = R' n) : compactK ε a R n = compactK ε' a' R' n := by
  cases n with
  | zero => rfl
  | succ _ => rw [compactK_succ, compactK_succ, deltaSet_congr_prefix hε ha hR]
/-- Under `IsGenericPrefix N ε a` (`n ≤ N`), `compactK ε a R n` is compact in `OnePoint ℂ`. -/
theorem isCompact_compactK {N : ℕ} {ε : ℕ → ℝ} {a : ℕ → ℂ}
    (hgen : IsGenericPrefix N ε a) {n : ℕ} (hn : n ≤ N) (R : ℕ → ℝ) :
    IsCompact (compactK ε a R n) := by
  cases n with
  | zero => exact isCompact_empty
  | succ _ => exact (isOpen_deltaSet hgen hn R).isClosed_compl.isCompact
/-- `∞` never belongs to `compactK ε a R n`. -/
theorem infty_notMem_compactK (ε : ℕ → ℝ) (a : ℕ → ℂ) (R : ℕ → ℝ) (n : ℕ) :
    (∞ : OnePoint ℂ) ∉ compactK ε a R n := by
  cases n with
  | zero => simp
  | succ _ =>
    rw [compactK_succ, Set.mem_compl_iff, not_not, mem_deltaSet_iff, gammaMap_infty]
    exact OnePoint.infty_notMem_image_coe
/-- $K_n \subseteq \overline{\mathbb{C}} \setminus \gamma_n^{-1}(\infty_2)$ (line 363). -/
theorem compactK_subset_gammaRegular {N : ℕ} {ε : ℕ → ℝ} {a : ℕ → ℂ}
    (hgen : IsGenericPrefix N ε a) {n : ℕ} (hn : n ≤ N) (R : ℕ → ℝ) :
    compactK ε a R n ⊆ (gammaRegularOpens hgen hn : Set (OnePoint ℂ)) := by
  cases n with
  | zero => simp
  | succ m =>
    intro z hz; change gammaMap ε a (m + 1) z ≠ ∞; intro hinf
    apply hz; rw [mem_deltaSet_iff, hinf]; exact OnePoint.infty_notMem_image_coe

/-- Canonical connected component $U_p^{(n)}$ of $\Delta_n$ containing $p$. -/
noncomputable def deltaPoleComponent (ε : ℕ → ℝ) (a : ℕ → ℂ) (R : ℕ → ℝ) (n : ℕ)
    (p : OnePoint ℂ) : Set (OnePoint ℂ) := connectedComponentIn (deltaSet ε a R n) p
/-- Definitional unfolding of `deltaPoleComponent`. -/
theorem deltaPoleComponent_def (ε : ℕ → ℝ) (a : ℕ → ℂ) (R : ℕ → ℝ) (n : ℕ) (p : OnePoint ℂ) :
    deltaPoleComponent ε a R n p = connectedComponentIn (deltaSet ε a R n) p := rfl
/-- `deltaPoleComponent ε a R n p` depends only on `ε 1..ε n`, `a 1..a n`, and `R n`. -/
theorem deltaPoleComponent_congr_prefix {ε ε' : ℕ → ℝ} {a a' : ℕ → ℂ} {R R' : ℕ → ℝ} {n : ℕ}
    (hε : ∀ j, 1 ≤ j → j ≤ n → ε j = ε' j) (ha : ∀ j, 1 ≤ j → j ≤ n → a j = a' j)
    (hR : R n = R' n) (p : OnePoint ℂ) :
    deltaPoleComponent ε a R n p = deltaPoleComponent ε' a' R' n p := by
  rw [deltaPoleComponent_def, deltaPoleComponent_def, deltaSet_congr_prefix hε ha hR]

/-! ### 3. Proposition 3.1 (`\label{gen}`), Eq. (3.3), and Eq. (3.6) -/

/-- Step-`n` decomposition property for `R n` (`1 ≤ n ≤ N`), bundling Proposition 3.1(b)
(`\label{split}`), nonempty interior of $K_n$, the pairwise-closure-disjoint disk decomposition of
$\Delta_n$ into `deltaPoleComponent ε a R n p` with spherical diameter `< 1 / k_{n+1}^n`
(Eq. 3.6 `\label{small}`), superlevel splitting for $r_{n-1}$ and $r_n$, punctured-disk
homeomorphisms, and unique solutions on `r_n.poleFinset` for $|w| > R_n$ (Lemma 2.2). -/
def HasPoleDiskDecomp {N : ℕ} {ε : ℕ → ℝ} {a : ℕ → ℂ}
    (hgen : IsGenericPrefix N ε a) {n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ N) (R : ℕ → ℝ) : Prop :=
  let U := deltaPoleComponent ε a R n
  let r_prev := ratMapOfGeneric hgen (by omega : n - 1 ≤ N)
  let r_curr := ratMapOfGeneric hgen hn
  ‖a n‖ < R n ∧ OnePoint.some ⁻¹' (curveA ε a n) ⊆ unionCyl R n ∧
  (interior (compactK ε a R n)).Nonempty ∧
  (∀ p ∈ gammaPoleFinset hgen hn, IsOpen (U p) ∧ IsConnected (U p) ∧ p ∈ U p ∧
    Metric.diam (U p) < 1 / ((fibK (n + 1) : ℝ) ^ n)) ∧
  (∀ p ∈ gammaPoleFinset hgen hn, ∀ q ∈ gammaPoleFinset hgen hn, p ≠ q →
    Disjoint (closure (U p)) (closure (U q))) ∧
  deltaSet ε a R n = ⋃ p ∈ gammaPoleFinset hgen hn, U p ∧
  r_prev.omegaSetWithPoles (R n) = ⋃ p ∈ r_prev.poleFinset, U p ∧
  r_curr.omegaSetWithPoles (R n) = ⋃ p ∈ r_curr.poleFinset, U p ∧
  (∀ p ∈ gammaPoleFinset hgen hn, IsOpen (U p \ {p}) ∧ IsConnected (U p \ {p}) ∧
    Nonempty (↑(U p \ {p}) ≃ₜ ↑(Metric.ball (0 : ℂ) 1 \ {0}))) ∧
  (∀ w : ℂ, R n < ‖w‖ → ∀ p ∈ r_curr.poleFinset,
    ∃! z, z ∈ U p \ {p} ∧ r_curr.eval z = (w : OnePoint ℂ))

/-- Definitional unfolding of `HasPoleDiskDecomp`. -/
theorem hasPoleDiskDecomp_def {N : ℕ} {ε : ℕ → ℝ} {a : ℕ → ℂ}
    (hgen : IsGenericPrefix N ε a) {n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ N) (R : ℕ → ℝ) :
    HasPoleDiskDecomp hgen hn1 hn R ↔
      ‖a n‖ < R n ∧ OnePoint.some ⁻¹' (curveA ε a n) ⊆ unionCyl R n ∧
      (interior (compactK ε a R n)).Nonempty ∧
      (∀ p ∈ gammaPoleFinset hgen hn, IsOpen (deltaPoleComponent ε a R n p) ∧
        IsConnected (deltaPoleComponent ε a R n p) ∧ p ∈ deltaPoleComponent ε a R n p ∧
        Metric.diam (deltaPoleComponent ε a R n p) < 1 / ((fibK (n + 1) : ℝ) ^ n)) ∧
      (∀ p ∈ gammaPoleFinset hgen hn, ∀ q ∈ gammaPoleFinset hgen hn, p ≠ q →
        Disjoint (closure (deltaPoleComponent ε a R n p))
          (closure (deltaPoleComponent ε a R n q))) ∧
      deltaSet ε a R n = ⋃ p ∈ gammaPoleFinset hgen hn, deltaPoleComponent ε a R n p ∧
      (ratMapOfGeneric hgen (by omega : n - 1 ≤ N)).omegaSetWithPoles (R n) =
        ⋃ p ∈ (ratMapOfGeneric hgen (by omega : n - 1 ≤ N)).poleFinset,
          deltaPoleComponent ε a R n p ∧
      (ratMapOfGeneric hgen hn).omegaSetWithPoles (R n) =
        ⋃ p ∈ (ratMapOfGeneric hgen hn).poleFinset, deltaPoleComponent ε a R n p ∧
      (∀ p ∈ gammaPoleFinset hgen hn, IsOpen (deltaPoleComponent ε a R n p \ {p}) ∧
        IsConnected (deltaPoleComponent ε a R n p \ {p}) ∧
        Nonempty (↑(deltaPoleComponent ε a R n p \ {p}) ≃ₜ ↑(Metric.ball (0 : ℂ) 1 \ {0}))) ∧
      (∀ w : ℂ, R n < ‖w‖ → ∀ p ∈ (ratMapOfGeneric hgen hn).poleFinset,
        ∃! z, z ∈ deltaPoleComponent ε a R n p \ {p} ∧
          (ratMapOfGeneric hgen hn).eval z = (w : OnePoint ℂ)) := Iff.rfl

/-- Prefix congruence for `HasPoleDiskDecomp`: depends only on `ε 1..ε n`, `a 1..a n`, and `R n`. -/
theorem hasPoleDiskDecomp_congr_prefix {N N' : ℕ} {ε ε' : ℕ → ℝ} {a a' : ℕ → ℂ}
    (hgen : IsGenericPrefix N ε a) (hgen' : IsGenericPrefix N' ε' a')
    {n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ N) (hn' : n ≤ N') {R R' : ℕ → ℝ}
    (hε : ∀ j, 1 ≤ j → j ≤ n → ε j = ε' j) (ha : ∀ j, 1 ≤ j → j ≤ n → a j = a' j)
    (hR : R n = R' n) :
    HasPoleDiskDecomp hgen hn1 hn R ↔ HasPoleDiskDecomp hgen' hn1 hn' R' := by
  have han : a n = a' n := ha n hn1 le_rfl
  have hcA : curveA ε a n = curveA ε' a' n := curveA_congr_prefix hε ha
  have huC : unionCyl R n = unionCyl R' n := by
    simp [unionCyl_def, cylV_def, cylH_def, diskD_def, hR]
  have hcK : compactK ε a R n = compactK ε' a' R' n := compactK_congr_prefix hε ha hR
  have hdS : deltaSet ε a R n = deltaSet ε' a' R' n := deltaSet_congr_prefix hε ha hR
  have hgP := gammaPoleFinset_congr_prefix hgen hgen' hn hn' hε ha
  have hr0 := ratMapOfGeneric_congr_prefix hgen hgen' (by omega : n - 1 ≤ N)
    (by omega : n - 1 ≤ N') (fun j hj1 hj ↦ hε j hj1 (by omega))
    (fun j hj1 hj ↦ ha j hj1 (by omega))
  have hr1 := ratMapOfGeneric_congr_prefix hgen hgen' hn hn' hε ha
  have hdC : deltaPoleComponent ε a R n = deltaPoleComponent ε' a' R' n := by
    ext p x; rw [deltaPoleComponent_congr_prefix hε ha hR p]
  rw [hasPoleDiskDecomp_def, hasPoleDiskDecomp_def, han, hR, hcA, huC, hcK, hdS, hgP, hr0, hr1, hdC]

/-- **Proposition 3.1(b) (`\label{split}`):** $A_n \subseteq C_n \cup \{\infty\}$. -/
theorem HasPoleDiskDecomp.curveA_subset_unionCyl_union_infty
    {N : ℕ} {ε : ℕ → ℝ} {a : ℕ → ℂ} {hgen : IsGenericPrefix N ε a}
    {n : ℕ} {hn1 : 1 ≤ n} {hn : n ≤ N} {R : ℕ → ℝ}
    (hD : HasPoleDiskDecomp hgen hn1 hn R) :
    curveA ε a n ⊆ (((↑) : EuclideanSpace ℂ (Fin 2) → OnePoint _) '' unionCyl R n) ∪ {∞} := by
  intro p hp; induction p using OnePoint.rec with
  | infty => exact Or.inr rfl
  | coe v => exact Or.inl ⟨v, hD.2.1 hp, rfl⟩

/-- At `n = 1`, `HasPoleDiskDecomp` yields $K_0 = \emptyset \subsetneq K_1^\circ$. -/
theorem HasPoleDiskDecomp.compactK_zero_ssubset_interior_one
    {N : ℕ} {ε : ℕ → ℝ} {a : ℕ → ℂ} {hgen : IsGenericPrefix N ε a}
    {hn : 1 ≤ N} {R : ℕ → ℝ} (hD : HasPoleDiskDecomp hgen le_rfl hn R) :
    compactK ε a R 0 ⊂ interior (compactK ε a R 1) := by
  rw [compactK_zero, Set.empty_ssubset]; exact hD.2.2.1

/-- Under `HasPoleDiskDecomp`, `compDiam (deltaSet ε a R n) < 1 / k_{n+1}^n` (Eq. 3.6). -/
theorem HasPoleDiskDecomp.compDiam_deltaSet_lt
    {N : ℕ} {ε : ℕ → ℝ} {a : ℕ → ℂ} {hgen : IsGenericPrefix N ε a}
    {n : ℕ} {hn1 : 1 ≤ n} {hn : n ≤ N} {R : ℕ → ℝ}
    (hD : HasPoleDiskDecomp hgen hn1 hn R) :
    compDiam (deltaSet ε a R n) < 1 / ((fibK (n + 1) : ℝ) ^ n) := by
  obtain ⟨_, _, _, hU_base, _, hunion_raw, _⟩ := (hasPoleDiskDecomp_def hgen hn1 hn R).mp hD
  let S := gammaPoleFinset hgen hn
  let U := deltaPoleComponent ε a R n
  obtain ⟨p₀, hp₀S, hp₀_max⟩ := S.exists_max_image (fun p ↦ Metric.diam (U p))
    ⟨∞, infty_mem_gammaPoleFinset hgen hn⟩
  have hbound : compDiam (deltaSet ε a R n) ≤ Metric.diam (U p₀) := by
    rw [compDiam_def]
    refine ENNReal.toReal_le_of_le_ofReal Metric.diam_nonneg (iSup₂_le fun z hz ↦ ?_)
    rw [hunion_raw, Set.mem_iUnion₂] at hz
    obtain ⟨p, hpS, hzU⟩ := hz
    have hcomp_eq : connectedComponentIn (deltaSet ε a R n) z = U p := by
      have hz_cc : z ∈ connectedComponentIn (deltaSet ε a R n) p := hzU
      exact (connectedComponentIn_eq hz_cc).symm
    have hbdd_Up : Bornology.IsBounded (U p) := isBounded_onePoint_complex (U p)
    calc Metric.ediam (connectedComponentIn (deltaSet ε a R n) z)
        = Metric.ediam (U p) := by rw [hcomp_eq]
      _ = ENNReal.ofReal (Metric.diam (U p)) := (ENNReal.ofReal_toReal hbdd_Up.ediam_ne_top).symm
      _ ≤ ENNReal.ofReal (Metric.diam (U p₀)) := ENNReal.ofReal_le_ofReal (hp₀_max p hpS)
  exact hbound.trans_lt (hU_base p₀ hp₀S).2.2.2

/-- **Proposition 3.1(a) (`\label{disjcomp}`) and Eq. (3.3) (`\label{vh}`):** under
`HasPoleDiskDecomp`, the punctured images `gammaMap ε a n '' (U p \ {p})` are `b_n = fibK (n + 1)`
pairwise disjoint open connected components of `A_n \ (B_n ∪ {∞})`, splitting into
`r_{n-1}.poleFinset` (`fibK (n - 1)` components) and `r_n.poleFinset` (`fibK n` components)
contained in `cylV R n` or `cylH R n` according to the parity of `n`. -/
theorem HasPoleDiskDecomp.curve_components
    {N : ℕ} {ε : ℕ → ℝ} {a : ℕ → ℂ} {hgen : IsGenericPrefix N ε a}
    {n : ℕ} {hn1 : 1 ≤ n} {hn : n ≤ N} {R : ℕ → ℝ}
    (hD : HasPoleDiskDecomp hgen hn1 hn R) :
    let U := deltaPoleComponent ε a R n
    let C := fun p ↦ gammaMap ε a n '' (U p \ {p})
    let r_prev := ratMapOfGeneric hgen (by omega : n - 1 ≤ N)
    let r_curr := ratMapOfGeneric hgen hn
    let extCurve := curveA ε a n \
      ((((↑) : EuclideanSpace ℂ (Fin 2) → OnePoint _) '' bidiskB R n) ∪ {∞})
    (extCurve = ⋃ p ∈ gammaPoleFinset hgen hn, C p) ∧
    (∀ p ∈ gammaPoleFinset hgen hn, IsConnected (C p) ∧
      IsOpen ((Subtype.val : extCurve → OnePoint (EuclideanSpace ℂ (Fin 2))) ⁻¹' C p)) ∧
    (∀ p ∈ gammaPoleFinset hgen hn, ∀ q ∈ gammaPoleFinset hgen hn, p ≠ q → Disjoint (C p) (C q)) ∧
    (Even n →
      (∀ p ∈ r_prev.poleFinset, C p ⊆ ((↑) : EuclideanSpace ℂ (Fin 2) → OnePoint _) '' cylV R n) ∧
      (∀ p ∈ r_curr.poleFinset, C p ⊆ ((↑) : EuclideanSpace ℂ (Fin 2) → OnePoint _) '' cylH R n)) ∧
    (Odd n →
      (∀ p ∈ r_curr.poleFinset, C p ⊆ ((↑) : EuclideanSpace ℂ (Fin 2) → OnePoint _) '' cylV R n) ∧
      (∀ p ∈ r_prev.poleFinset, C p ⊆ ((↑) : EuclideanSpace ℂ (Fin 2) → OnePoint _) '' cylH R n)) :=
by
  obtain ⟨_, hsplit, _, hU_base, hU_disj, hunion, hw0, hw1, hpunc, _⟩ :=
    (hasPoleDiskDecomp_def hgen hn1 hn R).mp hD
  let U := deltaPoleComponent ε a R n
  let S := gammaPoleFinset hgen hn
  let r_prev := ratMapOfGeneric hgen (by omega : n - 1 ≤ N)
  let r_curr := ratMapOfGeneric hgen hn
  let extCurve := curveA ε a n \
    ((((↑) : EuclideanSpace ℂ (Fin 2) → OnePoint _) '' bidiskB R n) ∪ {∞})
  have hUp_reg : ∀ p ∈ S, U p \ {p} ⊆ (gammaRegularOpens hgen hn : Set (OnePoint ℂ)) := by
    intro p hp z ⟨hzU, hzp⟩; change gammaMap ε a n z ≠ ∞; intro hinf
    have hzS : z ∈ S := (mem_gammaPoleFinset_iff hgen hn).mpr hinf
    exact Set.disjoint_left.mp
      ((hU_disj p hp z hzS (fun h ↦ hzp (h ▸ rfl))).mono subset_closure subset_closure)
      hzU (hU_base z hzS).2.2.1
  have hext_eq : extCurve = ⋃ p ∈ S, gammaMap ε a n '' (U p \ {p}) := by
    ext y; constructor
    · rintro ⟨⟨z, rfl⟩, hy_not⟩
      rw [Set.mem_union, Set.mem_singleton_iff, not_or] at hy_not
      have hz_del : z ∈ deltaSet ε a R n := mem_deltaSet_iff.mpr hy_not.1
      rw [hunion, Set.mem_iUnion₂] at hz_del; obtain ⟨p, hpS, hzU⟩ := hz_del
      exact Set.mem_biUnion hpS ⟨z, ⟨hzU, fun h ↦ hy_not.2
        (by rw [h]; exact (mem_gammaPoleFinset_iff hgen hn).mp hpS)⟩, rfl⟩
    · intro hy; obtain ⟨p, hpS, z, hzUp, rfl⟩ := Set.mem_iUnion₂.mp hy
      have hz_del : z ∈ deltaSet ε a R n := by rw [hunion]; exact Set.mem_biUnion hpS hzUp.1
      exact ⟨⟨z, rfl⟩, fun h ↦ h.elim (mem_deltaSet_iff.mp hz_del) (hUp_reg p hpS hzUp)⟩
  have hinj := injOn_gammaMap_regular hgen hn
  have hdisj_img : ∀ p ∈ S, ∀ q ∈ S, p ≠ q →
      Disjoint (gammaMap ε a n '' (U p \ {p})) (gammaMap ε a n '' (U q \ {q})) := by
    intro p hp q hq hpq; refine Set.disjoint_left.mpr ?_
    rintro _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, heq⟩
    have hz_eq : z₁ = z₂ := hinj (hUp_reg p hp hz₁) (hUp_reg q hq hz₂) heq.symm
    subst hz_eq
    exact Set.disjoint_left.mp ((hU_disj p hp q hq hpq).mono subset_closure subset_closure)
      hz₁.1 hz₂.1
  have hopen_conn : ∀ p ∈ S, IsConnected (gammaMap ε a n '' (U p \ {p})) ∧
      IsOpen ((Subtype.val : extCurve → OnePoint (EuclideanSpace ℂ (Fin 2))) ⁻¹'
        (gammaMap ε a n '' (U p \ {p}))) := by
    intro p hp
    have hconn := (hpunc p hp).2.1.image _ (continuous_gammaMap hgen hn).continuousOn
    have hclosed_compl : IsClosed (gammaMap ε a n '' (U p)ᶜ) :=
      ((hU_base p hp).1.isClosed_compl.isCompact.image (continuous_gammaMap hgen hn)).isClosed
    have hpre_eq : (Subtype.val : extCurve → OnePoint (EuclideanSpace ℂ (Fin 2))) ⁻¹'
        (gammaMap ε a n '' (U p \ {p})) =
        (Subtype.val : extCurve → _) ⁻¹' (gammaMap ε a n '' (U p)ᶜ)ᶜ := by
      ext ⟨y, hy⟩; simp only [Set.mem_preimage, Set.mem_compl_iff]; constructor
      · rintro ⟨z, hzUp, rfl⟩ ⟨w, hw_not, hwy⟩
        by_cases hw_pol : gammaMap ε a n w = ∞
        · rw [hw_pol] at hwy; exact (hUp_reg p hp hzUp) hwy.symm
        · exact hw_not (hinj hw_pol (hUp_reg p hp hzUp) hwy ▸ hzUp.1)
      · intro hnot
        obtain ⟨q, hqS, z, hzUq, rfl⟩ := Set.mem_iUnion₂.mp (hext_eq ▸ hy)
        by_cases hqp : q = p
        · exact ⟨z, hqp ▸ hzUq, rfl⟩
        · exact False.elim (hnot ⟨z, fun hzUp ↦ Set.disjoint_left.mp
            ((hU_disj q hqS p hp hqp).mono subset_closure subset_closure) hzUq.1 hzUp, rfl⟩)
    rw [hpre_eq]; exact ⟨hconn, hclosed_compl.isOpen_compl.preimage continuous_subtype_val⟩
  obtain ⟨_, hval⟩ := gammaMap_eq_ratPair hgen hn1 hn
  have hS_union := coe_gammaPoleFinset_eq_union hgen hn1 hn
  have hcyl_of_coord : ∀ z : OnePoint ℂ, ∀ w₀ w₁ : ℂ,
      gammaMap ε a n z = (c2 w₀ w₁ : OnePoint _) →
        (R n < ‖w₀‖ → c2 w₀ w₁ ∈ cylH R n) ∧ (R n < ‖w₁‖ → c2 w₀ w₁ ∈ cylV R n) := by
    intro z w₀ w₁ hgm
    have hu : c2 w₀ w₁ ∈ unionCyl R n := hsplit ⟨z, hgm⟩
    rw [mem_unionCyl_iff, c2_zero, c2_one] at hu
    exact ⟨fun hw₀ ↦ mem_cylH_iff.mpr (hu.resolve_left (not_lt.mpr hw₀.le)),
      fun hw₁ ↦ mem_cylV_iff.mpr (hu.resolve_right (not_lt.mpr hw₁.le))⟩
  have hprev_gt : ∀ p ∈ r_prev.poleFinset, ∀ z ∈ U p \ {p},
      ∃ w₀ w₁ : ℂ, R n < ‖w₀‖ ∧ gammaMap ε a n z =
        if Odd n then (c2 w₀ w₁ : OnePoint _) else (c2 w₁ w₀ : OnePoint _) := by
    intro p hp z hzUp
    have hpS : p ∈ S := by rw [← Finset.mem_coe, hS_union]; exact Or.inl hp
    have hnot : z ∉ (r_prev.poleFinset : Set _) ∪ (r_curr.poleFinset : Set _) := by
      rw [← hS_union, Finset.mem_coe, mem_gammaPoleFinset_iff]; exact hUp_reg p hpS hzUp
    obtain ⟨w₀, w₁, hw₀, _, hgm⟩ := hval z hnot
    have hz_om : z ∈ r_prev.omegaSetWithPoles (R n) := by rw [hw0]; exact Set.mem_biUnion hp hzUp.1
    rcases (r_prev.mem_omegaSetWithPoles_iff (R n) z).mp hz_om with hp0 | hz0
    · exact False.elim (hnot (Or.inl hp0))
    · obtain ⟨_, u₀, hu₀, hu₀R⟩ := (r_prev.mem_omegaSet_iff (R n) z).mp hz0
      exact ⟨w₀, w₁, OnePoint.coe_injective (hw₀.symm.trans hu₀) ▸ hu₀R, hgm⟩
  have hcurr_gt : ∀ p ∈ r_curr.poleFinset, ∀ z ∈ U p \ {p},
      ∃ w₀ w₁ : ℂ, R n < ‖w₁‖ ∧ gammaMap ε a n z =
        if Odd n then (c2 w₀ w₁ : OnePoint _) else (c2 w₁ w₀ : OnePoint _) := by
    intro p hp z hzUp
    have hpS : p ∈ S := by rw [← Finset.mem_coe, hS_union]; exact Or.inr hp
    have hnot : z ∉ (r_prev.poleFinset : Set _) ∪ (r_curr.poleFinset : Set _) := by
      rw [← hS_union, Finset.mem_coe, mem_gammaPoleFinset_iff]; exact hUp_reg p hpS hzUp
    obtain ⟨w₀, w₁, _, hw₁, hgm⟩ := hval z hnot
    have hz_om : z ∈ r_curr.omegaSetWithPoles (R n) := by rw [hw1]; exact Set.mem_biUnion hp hzUp.1
    rcases (r_curr.mem_omegaSetWithPoles_iff (R n) z).mp hz_om with hp1 | hz1
    · exact False.elim (hnot (Or.inr hp1))
    · obtain ⟨_, u₁, hu₁, hu₁R⟩ := (r_curr.mem_omegaSet_iff (R n) z).mp hz1
      exact ⟨w₀, w₁, OnePoint.coe_injective (hw₁.symm.trans hu₁) ▸ hu₁R, hgm⟩
  refine ⟨hext_eq, hopen_conn, hdisj_img, fun heven ↦ ⟨?_, ?_⟩, fun hodd ↦ ⟨?_, ?_⟩⟩
  · rintro p hp _ ⟨z, hzUp, rfl⟩; obtain ⟨w₀, w₁, hw₀R, hgm⟩ := hprev_gt p hp z hzUp
    simp only [Nat.not_odd_iff_even.mpr heven, ↓reduceIte] at hgm
    exact hgm ▸ ⟨c2 w₁ w₀, (hcyl_of_coord z w₁ w₀ hgm).2 hw₀R, rfl⟩
  · rintro p hp _ ⟨z, hzUp, rfl⟩; obtain ⟨w₀, w₁, hw₁R, hgm⟩ := hcurr_gt p hp z hzUp
    simp only [Nat.not_odd_iff_even.mpr heven, ↓reduceIte] at hgm
    exact hgm ▸ ⟨c2 w₁ w₀, (hcyl_of_coord z w₁ w₀ hgm).1 hw₁R, rfl⟩
  · rintro p hp _ ⟨z, hzUp, rfl⟩; obtain ⟨w₀, w₁, hw₁R, hgm⟩ := hcurr_gt p hp z hzUp
    simp only [hodd, ↓reduceIte] at hgm
    exact hgm ▸ ⟨c2 w₀ w₁, (hcyl_of_coord z w₀ w₁ hgm).2 hw₁R, rfl⟩
  · rintro p hp _ ⟨z, hzUp, rfl⟩; obtain ⟨w₀, w₁, hw₀R, hgm⟩ := hprev_gt p hp z hzUp
    simp only [hodd, ↓reduceIte] at hgm
    exact hgm ▸ ⟨c2 w₀ w₁, (hcyl_of_coord z w₀ w₁ hgm).1 hw₀R, rfl⟩

/-- Localized step-`n` threshold ensuring both `HasPoleDiskDecomp` and `closure (U p) ⊆ O p`. -/
private theorem exists_radius_hasPoleDiskDecomp_within {N : ℕ} {ε : ℕ → ℝ} {a : ℕ → ℂ}
    (hgen : IsGenericPrefix N ε a) {n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ N)
    {O : OnePoint ℂ → Set (OnePoint ℂ)} (hO : ∀ p ∈ gammaPoleFinset hgen hn, O p ∈ 𝓝 p) :
    ∃ R_thresh : ℝ, ‖a n‖ < R_thresh ∧ ∀ R : ℕ → ℝ, R_thresh ≤ R n →
      HasPoleDiskDecomp hgen hn1 hn R ∧
        ∀ p ∈ gammaPoleFinset hgen hn, closure (deltaPoleComponent ε a R n p) ⊆ O p := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn1
  let S := gammaPoleFinset hgen hn
  let r_prev := ratMapOfGeneric hgen (Nat.le_of_succ_le hn)
  let r_curr := ratMapOfGeneric hgen hn
  have hS_union := coe_gammaPoleFinset_eq_union hgen hn1 hn
  have hdiam_pos : (0 : ℝ) < 1 / ((fibK (m + 1 + 1) : ℝ) ^ (m + 1)) := by
    have := fibK_pos (m + 1 + 1); positivity
  obtain ⟨r_ball, hr_pos, hr_two, hball_disj⟩ := exists_disjoint_closedBall_radius S hdiam_pos
  let O' : OnePoint ℂ → Set (OnePoint ℂ) := fun p ↦ Metric.ball p r_ball ∩ O p
  have hO' : ∀ p ∈ S, O' p ∈ 𝓝 p := fun p hp ↦
    Filter.inter_mem (Metric.ball_mem_nhds p hr_pos) (hO p hp)
  obtain ⟨T_prev, _, hdec_prev⟩ := r_prev.exists_puncturedDisk_decomp_of_hasSimplePoles
    (hasSimplePoles_ratMapOfGeneric hgen _) 1
    (fun p hp ↦ hO' p (by rw [← Finset.mem_coe, hS_union]; exact Or.inl hp))
  obtain ⟨T_curr, _, hdec_curr⟩ := r_curr.exists_puncturedDisk_decomp_of_hasSimplePoles
    (hasSimplePoles_ratMapOfGeneric hgen hn) 1
    (fun p hp ↦ hO' p (by rw [← Finset.mem_coe, hS_union]; exact Or.inr hp))
  obtain ⟨z₀, -, hz₀_notS⟩ :=
    (Set.infinite_univ.sdiff (S.finite_toSet.preimage OnePoint.coe_injective.injOn)).nonempty
  have hz₀_reg : z₀ ∈ affineDomain (gammaRegularOpens hgen hn) := fun hinf ↦
    hz₀_notS ((mem_gammaPoleFinset_iff hgen hn).mpr hinf)
  let v₀ := gammaAffineHol ε a (m + 1) z₀
  let R_thresh : ℝ :=
    max (max (‖a (m + 1)‖ + 1) (max ‖v₀ 0‖ ‖v₀ 1‖ + 1)) (max T_prev T_curr + 1)
  have ha_lt : ‖a (m + 1)‖ < R_thresh := by
    have : ‖a (m + 1)‖ + 1 ≤ R_thresh := (le_max_left _ _).trans (le_max_left _ _)
    linarith
  refine ⟨R_thresh, ha_lt, fun R hR ↦ ?_⟩
  have hmax_le : max T_prev T_curr + 1 ≤ R_thresh := le_max_right _ _
  have hT_half_prev : T_prev ≤ R (m + 1) - 1 / 2 := by linarith [le_max_left T_prev T_curr]
  have hT_half_curr : T_curr ≤ R (m + 1) - 1 / 2 := by linarith [le_max_right T_prev T_curr]
  have hdisj_poles : Disjoint r_prev.poleFinset r_curr.poleFinset :=
    disjoint_poleFinset_ratMapOfGeneric_succ hgen hn
  have hsplit : OnePoint.some ⁻¹' (curveA ε a (m + 1)) ⊆ unionCyl R (m + 1) := by
    obtain ⟨U0', hU0'_b, _, hw0', _, _, _⟩ := hdec_prev (R (m + 1) - 1 / 2) hT_half_prev
    obtain ⟨U1', hU1'_b, _, hw1', _, _, _⟩ := hdec_curr (R (m + 1) - 1 / 2) hT_half_curr
    obtain ⟨hpre, hval⟩ := gammaMap_eq_ratPair hgen hn1 hn
    rintro v ⟨z, hzv⟩
    have hz_not_pol :
        z ∉ (r_prev.poleFinset : Set (OnePoint ℂ)) ∪ (r_curr.poleFinset : Set (OnePoint ℂ)) := by
      intro hpol
      have hinf : gammaMap ε a (m + 1) z = ∞ := by
        have : z ∈ gammaMap ε a (m + 1) ⁻¹' {∞} := by rw [hpre]; exact hpol
        exact this
      exact OnePoint.coe_ne_infty v (hzv.symm.trans hinf)
    obtain ⟨w₀, w₁, hw₀, hw₁, hgm⟩ := hval z hz_not_pol
    have hnot_both : ¬(R (m + 1) - 1 / 2 < ‖w₀‖ ∧ R (m + 1) - 1 / 2 < ‖w₁‖) := by
      rintro ⟨hg0, hg1⟩
      have hz0 : z ∈ r_prev.omegaSetWithPoles (R (m + 1) - 1 / 2) :=
        (r_prev.mem_omegaSetWithPoles_iff _ z).mpr (Or.inr
          ((r_prev.mem_omegaSet_iff _ z).mpr ⟨fun h ↦ hz_not_pol (Or.inl h), w₀, hw₀, hg0⟩))
      have hz1 : z ∈ r_curr.omegaSetWithPoles (R (m + 1) - 1 / 2) :=
        (r_curr.mem_omegaSetWithPoles_iff _ z).mpr (Or.inr
          ((r_curr.mem_omegaSet_iff _ z).mpr ⟨fun h ↦ hz_not_pol (Or.inr h), w₁, hw₁, hg1⟩))
      rw [hw0', Set.mem_iUnion₂] at hz0; rw [hw1', Set.mem_iUnion₂] at hz1
      obtain ⟨p, hp, hzp⟩ := hz0; obtain ⟨q, hq, hzq⟩ := hz1
      have hpS : p ∈ S := by rw [← Finset.mem_coe, hS_union]; exact Or.inl hp
      have hqS : q ∈ S := by rw [← Finset.mem_coe, hS_union]; exact Or.inr hq
      have hpq : p ≠ q := fun hEq ↦ Finset.disjoint_left.mp hdisj_poles hp (hEq ▸ hq)
      exact Set.disjoint_left.mp (hball_disj p hpS q hqS hpq)
        (Metric.ball_subset_closedBall (((hU0'_b p hp).2.2.2 (subset_closure hzp)).1))
        (Metric.ball_subset_closedBall (((hU1'_b q hq).2.2.2 (subset_closure hzq)).1))
    rw [not_and_or, not_lt, not_lt] at hnot_both
    have hv_eq := hzv.symm.trans hgm; rw [mem_unionCyl_iff]
    by_cases hodd : Odd (m + 1)
    · simp only [hodd, ↓reduceIte, OnePoint.coe_eq_coe] at hv_eq; rw [hv_eq, c2_zero, c2_one]
      exact hnot_both.imp (fun _ ↦ by linarith) (fun _ ↦ by linarith)
    · simp only [hodd, ↓reduceIte, OnePoint.coe_eq_coe] at hv_eq; rw [hv_eq, c2_zero, c2_one]
      exact hnot_both.symm.imp (fun _ ↦ by linarith) (fun _ ↦ by linarith)
  have hint_ne : (interior (compactK ε a R (m + 1))).Nonempty := by
    have hv₀_lt : max ‖v₀ 0‖ ‖v₀ 1‖ < R (m + 1) := by
      have : max ‖v₀ 0‖ ‖v₀ 1‖ + 1 ≤ R_thresh := (le_max_right _ _).trans (le_max_left _ _)
      linarith
    let W : Set (OnePoint (EuclideanSpace ℂ (Fin 2))) :=
      ((↑) : EuclideanSpace ℂ (Fin 2) → OnePoint _) '' (cylV R (m + 1) ∩ cylH R (m + 1))
    have hpre_open : IsOpen (gammaMap ε a (m + 1) ⁻¹' W) :=
      (OnePoint.isOpenEmbedding_coe.isOpenMap _
        ((isOpen_cylV R (m + 1)).inter (isOpen_cylH R (m + 1)))).preimage
        (continuous_gammaMap hgen hn)
    have hpre_sub : gammaMap ε a (m + 1) ⁻¹' W ⊆ compactK ε a R (m + 1) := by
      rw [compactK_eq_preimage_bidisk hn1]
      exact Set.preimage_mono (Set.image_mono fun v ⟨hv0, hv1⟩ ↦
        ⟨(mem_cylV_iff.mp hv0).le, (mem_cylH_iff.mp hv1).le⟩)
    refine ⟨(z₀ : OnePoint ℂ), mem_interior.mpr ⟨_, hpre_sub, hpre_open, ?_⟩⟩
    rw [Set.mem_preimage, gammaMap_coe_eq_gammaAffineHol hgen hn hz₀_reg]
    exact ⟨v₀, ⟨mem_cylV_iff.mpr ((le_max_left _ _).trans_lt hv₀_lt),
      mem_cylH_iff.mpr ((le_max_right _ _).trans_lt hv₀_lt)⟩, rfl⟩
  obtain ⟨U0, hU0_b, _, hw0, _, hpunc0, _⟩ := hdec_prev (R (m + 1)) (by linarith)
  obtain ⟨U1, hU1_b, _, hw1, _, hpunc1, hsol1⟩ := hdec_curr (R (m + 1)) (by linarith)
  let U_raw : OnePoint ℂ → Set (OnePoint ℂ) := fun p ↦
    if p ∈ r_prev.poleFinset then U0 p else U1 p
  have hU_raw_prev : ∀ p ∈ r_prev.poleFinset, U_raw p = U0 p := fun p hp ↦ by
    dsimp only [U_raw]; simp only [hp, ↓reduceIte]
  have hU_raw_curr : ∀ p ∈ r_curr.poleFinset, U_raw p = U1 p := fun p hp ↦ by
    have hnot : p ∉ r_prev.poleFinset := Finset.disjoint_right.mp hdisj_poles hp
    dsimp only [U_raw]; simp only [hnot, ↓reduceIte]
  have hU_raw_cl_O' : ∀ p ∈ S, closure (U_raw p) ⊆ O' p := by
    intro p hpS
    have hp_un : p ∈ (r_prev.poleFinset : Set _) ∪ (r_curr.poleFinset : Set _) := by
      rw [← hS_union, Finset.mem_coe]; exact hpS
    rcases hp_un with hp0 | hp1
    · rw [hU_raw_prev p hp0]; exact (hU0_b p hp0).2.2.2
    · rw [hU_raw_curr p hp1]; exact (hU1_b p hp1).2.2.2
  have hU_raw_cl_ball : ∀ p ∈ S, closure (U_raw p) ⊆ Metric.closedBall p r_ball := fun p hp ↦
    (hU_raw_cl_O' p hp).trans (Set.inter_subset_left.trans Metric.ball_subset_closedBall)
  have hU_raw_disj_cl : ∀ p ∈ S, ∀ q ∈ S, p ≠ q →
      Disjoint (closure (U_raw p)) (closure (U_raw q)) := fun p hp q hq hpq ↦
    (hball_disj p hp q hq hpq).mono (hU_raw_cl_ball p hp) (hU_raw_cl_ball q hq)
  have hU_raw_base : ∀ p ∈ S, IsOpen (U_raw p) ∧ IsConnected (U_raw p) ∧ p ∈ U_raw p := by
    intro p hpS
    have hp_un : p ∈ (r_prev.poleFinset : Set _) ∪ (r_curr.poleFinset : Set _) := by
      rw [← hS_union, Finset.mem_coe]; exact hpS
    rcases hp_un with hp0 | hp1
    · rw [hU_raw_prev p hp0]; exact ⟨(hU0_b p hp0).1, (hU0_b p hp0).2.1, (hU0_b p hp0).2.2.1⟩
    · rw [hU_raw_curr p hp1]; exact ⟨(hU1_b p hp1).1, (hU1_b p hp1).2.1, (hU1_b p hp1).2.2.1⟩
  have hdel_union_raw : deltaSet ε a R (m + 1) = ⋃ p ∈ S, U_raw p := by
    rw [deltaSet_eq_union_omegaSetWithPoles hgen hn1 hn R]
    change r_prev.omegaSetWithPoles (R (m + 1)) ∪ r_curr.omegaSetWithPoles (R (m + 1)) = _
    rw [hw0, hw1]; ext z; constructor
    · rintro (h0 | h1)
      · obtain ⟨p, hp0, hzp⟩ := Set.mem_iUnion₂.mp h0
        have hpS : p ∈ S := by rw [← Finset.mem_coe, hS_union]; exact Or.inl hp0
        exact Set.mem_biUnion hpS (by rwa [hU_raw_prev p hp0])
      · obtain ⟨p, hp1, hzp⟩ := Set.mem_iUnion₂.mp h1
        have hpS : p ∈ S := by rw [← Finset.mem_coe, hS_union]; exact Or.inr hp1
        exact Set.mem_biUnion hpS (by rwa [hU_raw_curr p hp1])
    · intro hz; obtain ⟨p, hpS, hzp⟩ := Set.mem_iUnion₂.mp hz
      have hp_un : p ∈ (r_prev.poleFinset : Set _) ∪ (r_curr.poleFinset : Set _) := by
        rw [← hS_union, Finset.mem_coe]; exact hpS
      rcases hp_un with hp0 | hp1
      · exact Or.inl (Set.mem_biUnion hp0 (by rwa [← hU_raw_prev p hp0]))
      · exact Or.inr (Set.mem_biUnion hp1 (by rwa [← hU_raw_curr p hp1]))
  have hU_eq_comp : ∀ p ∈ S, U_raw p = deltaPoleComponent ε a R (m + 1) p := fun p hp ↦
    eq_connectedComponentIn_of_biUnion_disjoint hdel_union_raw hU_raw_base
      (fun q hq s hs hqs ↦ (hU_raw_disj_cl q hq s hs hqs).mono subset_closure subset_closure) hp
  refine ⟨⟨ha_lt.trans_le hR, hsplit, hint_ne, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun p hp ↦ ?_⟩
  · intro p hp; rw [← hU_eq_comp p hp]
    refine ⟨(hU_raw_base p hp).1, (hU_raw_base p hp).2.1, (hU_raw_base p hp).2.2, ?_⟩
    exact (Metric.diam_mono (subset_closure.trans (hU_raw_cl_ball p hp))
      Metric.isBounded_closedBall).trans_lt ((Metric.diam_closedBall hr_pos.le).trans_lt hr_two)
  · intro p hp q hq hpq
    rw [← hU_eq_comp p hp, ← hU_eq_comp q hq]; exact hU_raw_disj_cl p hp q hq hpq
  · rw [hdel_union_raw]; ext z; simp only [Set.mem_iUnion]
    exact exists_congr fun p ↦ exists_congr fun hp ↦ by rw [hU_eq_comp p hp]
  · rw [hw0]; ext z; simp only [Set.mem_iUnion]
    refine exists_congr fun p ↦ exists_congr fun hp ↦ ?_
    have hpS : p ∈ S := by rw [← Finset.mem_coe, hS_union]; exact Or.inl hp
    rw [← hU_raw_prev p hp, hU_eq_comp p hpS]
  · rw [hw1]; ext z; simp only [Set.mem_iUnion]
    refine exists_congr fun p ↦ exists_congr fun hp ↦ ?_
    have hpS : p ∈ S := by rw [← Finset.mem_coe, hS_union]; exact Or.inr hp
    rw [← hU_raw_curr p hp, hU_eq_comp p hpS]
  · intro p hpS; rw [← hU_eq_comp p hpS]
    have hp_un : p ∈ (r_prev.poleFinset : Set _) ∪ (r_curr.poleFinset : Set _) := by
      rw [← hS_union, Finset.mem_coe]; exact hpS
    rcases hp_un with hp0 | hp1
    · rw [hU_raw_prev p hp0]; exact hpunc0 p hp0
    · rw [hU_raw_curr p hp1]; exact hpunc1 p hp1
  · intro w hw p hp
    have hpS : p ∈ S := by rw [← Finset.mem_coe, hS_union]; exact Or.inr hp
    rw [← hU_eq_comp p hpS, hU_raw_curr p hp]; exact hsol1 w hw p hp
  · rw [← hU_eq_comp p hp]; exact (hU_raw_cl_O' p hp).trans Set.inter_subset_right

/-- **Step-`n` threshold theorem (Proposition 3.1 `\label{gen}` + Eq. 3.3 `\label{vh}` + Eq. 3.6
`\label{small}`):** for `1 ≤ n ≤ N` under `IsGenericPrefix N ε a`, there exists `R_thresh > ‖a n‖`
(depending only on `ε 1..ε n` and `a 1..a n`) such that every radius sequence `R` with
`R_thresh ≤ R n` satisfies `HasPoleDiskDecomp hgen hn1 hn R`. -/
theorem exists_radius_hasPoleDiskDecomp {N : ℕ} {ε : ℕ → ℝ} {a : ℕ → ℂ}
    (hgen : IsGenericPrefix N ε a) {n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ N) :
    ∃ R_thresh : ℝ, ‖a n‖ < R_thresh ∧
      ∀ R : ℕ → ℝ, R_thresh ≤ R n → HasPoleDiskDecomp hgen hn1 hn R := by
  obtain ⟨R_thresh, ha, h⟩ := exists_radius_hasPoleDiskDecomp_within hgen hn1 hn
    (O := fun _ ↦ Set.univ) (fun _ _ ↦ Filter.univ_mem)
  exact ⟨R_thresh, ha, fun R hR ↦ (h R hR).1⟩

/-- Standalone **Proposition 3.1 (`\label{gen}`)**, **Eq. (3.3)**, and **Eq. (3.6)**. -/
theorem exists_radius_prop_gen {N : ℕ} {ε : ℕ → ℝ} {a : ℕ → ℂ}
    (hgen : IsGenericPrefix N ε a) {n : ℕ} (hn1 : 1 ≤ n) (hn : n ≤ N) :
    ∃ R_thresh : ℝ, ‖a n‖ < R_thresh ∧ ∀ R : ℕ → ℝ, R_thresh ≤ R n →
      let U := deltaPoleComponent ε a R n
      OnePoint.some ⁻¹' (curveA ε a n) ⊆ unionCyl R n ∧
      deltaSet ε a R n = ⋃ p ∈ gammaPoleFinset hgen hn, U p ∧
      (∀ p ∈ gammaPoleFinset hgen hn, IsOpen (U p) ∧ IsConnected (U p) ∧ p ∈ U p ∧
        Metric.diam (U p) < 1 / ((fibK (n + 1) : ℝ) ^ n)) ∧
      (∀ p ∈ gammaPoleFinset hgen hn, ∀ q ∈ gammaPoleFinset hgen hn, p ≠ q →
        Disjoint (closure (U p)) (closure (U q))) ∧
      compDiam (deltaSet ε a R n) < 1 / ((fibK (n + 1) : ℝ) ^ n) ∧
      curveA ε a n \
        ((((↑) : EuclideanSpace ℂ (Fin 2) → OnePoint _) '' bidiskB R n) ∪ {∞}) =
        ⋃ p ∈ gammaPoleFinset hgen hn, gammaMap ε a n '' (U p \ {p}) := by
  obtain ⟨R_thresh, ha, hD⟩ := exists_radius_hasPoleDiskDecomp hgen hn1 hn
  refine ⟨R_thresh, ha, fun R hR ↦ ?_⟩
  have h := hD R hR
  exact ⟨h.2.1, h.2.2.2.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.compDiam_deltaSet_lt,
    h.curve_components.1⟩

/-! ### 4. Proposition 3.2 (`\label{prop:monotone}`): shrinking, pair of pants, and accumulation -/

/-- Step-`(n → n + 1)` monotonicity and pair-of-pants splitting predicate (Proposition 3.2,
`\label{prop:monotone}`), bundling `closure Δ_{n+1} ⊂ Δ_n`, Eq. (3.7) (`\label{deltadecr}`),
Eq. (3.8) (`\label{kincr}`), shrinking of components on `r_{n-1}.poleFinset`, and unique-root
pair-of-pants splitting of components on `r_n.poleFinset`. -/
def HasPairOfPantsStep {N : ℕ} {ε : ℕ → ℝ} {a : ℕ → ℂ}
    (hgen : IsGenericPrefix N ε a) {n : ℕ} (_hn1 : 1 ≤ n) (hn_succ : n + 1 ≤ N)
    (R : ℕ → ℝ) : Prop :=
  let U_n := deltaPoleComponent ε a R n
  let U_next := deltaPoleComponent ε a R (n + 1)
  let r_prev := ratMapOfGeneric hgen (by omega : n - 1 ≤ N)
  let r_curr := ratMapOfGeneric hgen (Nat.le_of_succ_le hn_succ)
  let r_next := ratMapOfGeneric hgen hn_succ
  closure (deltaSet ε a R (n + 1)) ⊂ deltaSet ε a R n ∧
  deltaSet ε a R (n + 1) ⊂ deltaSet ε a R n ∧
  compactK ε a R n ⊂ interior (compactK ε a R (n + 1)) ∧
  (∀ p ∈ r_prev.poleFinset, closure (U_next p) ⊂ U_n p) ∧
  (∀ p ∈ r_curr.poleFinset,
    ∃! q, q ∈ U_n p \ {p} ∧ r_curr.eval q = ((a (n + 1) : ℂ) : OnePoint ℂ)) ∧
  (∀ p ∈ r_curr.poleFinset, ∀ q,
    q ∈ U_n p \ {p} → r_curr.eval q = ((a (n + 1) : ℂ) : OnePoint ℂ) →
      q ∈ r_next.poleFinset ∧ q ∉ r_prev.poleFinset ∧ q ≠ p ∧
      closure (U_next p) ⊂ U_n p ∧ closure (U_next q) ⊂ U_n p ∧
      Disjoint (closure (U_next p)) (closure (U_next q)))

/-- Definitional unfolding of `HasPairOfPantsStep`. -/
theorem hasPairOfPantsStep_def {N : ℕ} {ε : ℕ → ℝ} {a : ℕ → ℂ}
    (hgen : IsGenericPrefix N ε a) {n : ℕ} (hn1 : 1 ≤ n) (hn_succ : n + 1 ≤ N) (R : ℕ → ℝ) :
    HasPairOfPantsStep hgen hn1 hn_succ R ↔
      closure (deltaSet ε a R (n + 1)) ⊂ deltaSet ε a R n ∧
      deltaSet ε a R (n + 1) ⊂ deltaSet ε a R n ∧
      compactK ε a R n ⊂ interior (compactK ε a R (n + 1)) ∧
      (∀ p ∈ (ratMapOfGeneric hgen (by omega : n - 1 ≤ N)).poleFinset,
        closure (deltaPoleComponent ε a R (n + 1) p) ⊂ deltaPoleComponent ε a R n p) ∧
      (∀ p ∈ (ratMapOfGeneric hgen (Nat.le_of_succ_le hn_succ)).poleFinset,
        ∃! q, q ∈ deltaPoleComponent ε a R n p \ {p} ∧
          (ratMapOfGeneric hgen (Nat.le_of_succ_le hn_succ)).eval q =
            ((a (n + 1) : ℂ) : OnePoint ℂ)) ∧
      (∀ p ∈ (ratMapOfGeneric hgen (Nat.le_of_succ_le hn_succ)).poleFinset, ∀ q,
        q ∈ deltaPoleComponent ε a R n p \ {p} →
        (ratMapOfGeneric hgen (Nat.le_of_succ_le hn_succ)).eval q =
          ((a (n + 1) : ℂ) : OnePoint ℂ) →
          q ∈ (ratMapOfGeneric hgen hn_succ).poleFinset ∧
          q ∉ (ratMapOfGeneric hgen (by omega : n - 1 ≤ N)).poleFinset ∧ q ≠ p ∧
          closure (deltaPoleComponent ε a R (n + 1) p) ⊂ deltaPoleComponent ε a R n p ∧
          closure (deltaPoleComponent ε a R (n + 1) q) ⊂ deltaPoleComponent ε a R n p ∧
          Disjoint (closure (deltaPoleComponent ε a R (n + 1) p))
            (closure (deltaPoleComponent ε a R (n + 1) q))) := Iff.rfl

/-- Prefix congruence for `HasPairOfPantsStep`: depends only on `ε 1..ε (n + 1)`, `a 1..a (n + 1)`,
`R n`, and `R (n + 1)`. -/
theorem hasPairOfPantsStep_congr_prefix {N N' : ℕ} {ε ε' : ℕ → ℝ} {a a' : ℕ → ℂ}
    (hgen : IsGenericPrefix N ε a) (hgen' : IsGenericPrefix N' ε' a')
    {n : ℕ} (hn1 : 1 ≤ n) (hn_succ : n + 1 ≤ N) (hn_succ' : n + 1 ≤ N') {R R' : ℕ → ℝ}
    (hε : ∀ j, 1 ≤ j → j ≤ n + 1 → ε j = ε' j) (ha : ∀ j, 1 ≤ j → j ≤ n + 1 → a j = a' j)
    (hRn : R n = R' n) (hRn1 : R (n + 1) = R' (n + 1)) :
    HasPairOfPantsStep hgen hn1 hn_succ R ↔ HasPairOfPantsStep hgen' hn1 hn_succ' R' := by
  have hε_n : ∀ j, 1 ≤ j → j ≤ n → ε j = ε' j := fun j hj1 hj ↦ hε j hj1 (by omega)
  have ha_n : ∀ j, 1 ≤ j → j ≤ n → a j = a' j := fun j hj1 hj ↦ ha j hj1 (by omega)
  have hd0 := deltaSet_congr_prefix hε_n ha_n hRn
  have hd1 := deltaSet_congr_prefix hε ha hRn1
  have hk0 := compactK_congr_prefix hε_n ha_n hRn
  have hk1 := compactK_congr_prefix hε ha hRn1
  have hc0 : deltaPoleComponent ε a R n = deltaPoleComponent ε' a' R' n := by
    ext p x; rw [deltaPoleComponent_congr_prefix hε_n ha_n hRn p]
  have hc1 : deltaPoleComponent ε a R (n + 1) = deltaPoleComponent ε' a' R' (n + 1) := by
    ext p x; rw [deltaPoleComponent_congr_prefix hε ha hRn1 p]
  have hr_prev := ratMapOfGeneric_congr_prefix hgen hgen' (by omega : n - 1 ≤ N)
    (by omega : n - 1 ≤ N') (fun j hj1 hj ↦ hε j hj1 (by omega))
    (fun j hj1 hj ↦ ha j hj1 (by omega))
  have hr_curr := ratMapOfGeneric_congr_prefix hgen hgen' (Nat.le_of_succ_le hn_succ)
    (Nat.le_of_succ_le hn_succ') hε_n ha_n
  have hr_next := ratMapOfGeneric_congr_prefix hgen hgen' hn_succ hn_succ' hε ha
  have ha_succ : a (n + 1) = a' (n + 1) := ha (n + 1) (by omega) le_rfl
  rw [hasPairOfPantsStep_def, hasPairOfPantsStep_def, hd0, hd1, hk0, hk1, hc0, hc1, hr_prev,
    hr_curr, hr_next, ha_succ]

/-- **Proposition 3.2 (`\label{prop:monotone}`):** suppose `1 ≤ n`, `n + 1 ≤ N`, `hgen`, `R n`
satisfies `HasPoleDiskDecomp`, and `R n < ‖a (n + 1)‖`. Then there exists `R_next_thresh` with
`max (R n + 1) (‖a (n + 1)‖ + 1) ≤ R_next_thresh` (depending only on `ε 1..ε (n + 1)`,
`a 1..a (n + 1)`, and `R n`) such that any `R'` with `R' n = R n` and `R_next_thresh ≤ R' (n + 1)`
satisfies both `HasPoleDiskDecomp` at `n + 1` and `HasPairOfPantsStep` at `n → n + 1`. -/
theorem exists_radius_prop_monotone {N : ℕ} {ε : ℕ → ℝ} {a : ℕ → ℂ}
    (hgen : IsGenericPrefix N ε a) {n : ℕ} (hn1 : 1 ≤ n) (hn_succ : n + 1 ≤ N)
    {R : ℕ → ℝ} (hD : HasPoleDiskDecomp hgen hn1 (Nat.le_of_succ_le hn_succ) R)
    (ha_next : R n < ‖a (n + 1)‖) :
    ∃ R_next_thresh : ℝ, max (R n + 1) (‖a (n + 1)‖ + 1) ≤ R_next_thresh ∧
      ∀ R' : ℕ → ℝ, R' n = R n → R_next_thresh ≤ R' (n + 1) →
        HasPoleDiskDecomp hgen (by omega : 1 ≤ n + 1) hn_succ R' ∧
          HasPairOfPantsStep hgen hn1 hn_succ R' := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn1
  have hn : m + 1 ≤ N := Nat.le_of_succ_le hn_succ
  let S₀ := gammaPoleFinset hgen hn
  let S₁ := gammaPoleFinset hgen hn_succ
  let U_n := deltaPoleComponent ε a R (m + 1)
  let r_prev := ratMapOfGeneric hgen (Nat.le_of_succ_le hn)
  let r_curr := ratMapOfGeneric hgen hn
  let r_next := ratMapOfGeneric hgen hn_succ
  obtain ⟨hdisj_prev_fib, hpoles_next_raw⟩ := poleFinset_ratMapOfGeneric_add_two hgen hn_succ
  have hpoles_next : (r_next.poleFinset : Set (OnePoint ℂ)) =
      (r_prev.poleFinset : Set (OnePoint ℂ)) ∪
        (r_curr.fiberFinset ((a (m + 2) : ℂ) : OnePoint ℂ) : Set (OnePoint ℂ)) := by
    have hcoe := congrArg (fun s : Finset (OnePoint ℂ) ↦ (s : Set (OnePoint ℂ))) hpoles_next_raw
    rwa [Finset.coe_disjUnion] at hcoe
  have hdeg_curr : 1 ≤ r_curr.deg := one_le_deg_ratMapOfGeneric hgen hn
  have hfib_in_omega : ∀ q ∈ r_curr.fiberFinset ((a (m + 2) : ℂ) : OnePoint ℂ),
      ∃ p ∈ r_curr.poleFinset, q ∈ U_n p \ {p} := by
    intro q hq
    have hq_ev : r_curr.eval q = ((a (m + 2) : ℂ) : OnePoint ℂ) :=
      (r_curr.mem_fiberFinset_iff hdeg_curr).mp hq
    have hq_not_pol : q ∉ (r_curr.poleFinset : Set (OnePoint ℂ)) := by
      rw [Finset.mem_coe, r_curr.mem_poleFinset, hq_ev]; exact OnePoint.coe_ne_infty _
    have hq_om : q ∈ r_curr.omegaSetWithPoles (R (m + 1)) :=
      (r_curr.mem_omegaSetWithPoles_iff (R (m + 1)) q).mpr (Or.inr
        ((r_curr.mem_omegaSet_iff (R (m + 1)) q).mpr ⟨hq_not_pol, a (m + 2), hq_ev, ha_next⟩))
    rw [hD.2.2.2.2.2.2.2.1, Set.mem_iUnion₂] at hq_om; obtain ⟨p, hp, hqp⟩ := hq_om
    exact ⟨p, hp, hqp, fun hEq ↦ hq_not_pol (hEq ▸ hp)⟩
  have hS₀_union := coe_gammaPoleFinset_eq_union hgen hn1 hn
  have hS₁_union := coe_gammaPoleFinset_eq_union hgen (by omega : 1 ≤ m + 2) hn_succ
  have hparent_exists : ∀ s ∈ S₁, ∃ p ∈ S₀, s ∈ U_n p := by
    intro s hs
    have hs_un : s ∈ (r_curr.poleFinset : Set _) ∪ (r_next.poleFinset : Set _) := by
      rw [← hS₁_union, Finset.mem_coe]; exact hs
    rcases hs_un with hs_curr | hs_next
    · have hs₀ : s ∈ S₀ := by rw [← Finset.mem_coe, hS₀_union]; exact Or.inr hs_curr
      exact ⟨s, hs₀, (hD.2.2.2.1 s hs₀).2.2.1⟩
    · rw [hpoles_next] at hs_next; rcases hs_next with hs_prev | hs_fib
      · have hs₀ : s ∈ S₀ := by rw [← Finset.mem_coe, hS₀_union]; exact Or.inl hs_prev
        exact ⟨s, hs₀, (hD.2.2.2.1 s hs₀).2.2.1⟩
      · obtain ⟨p, hp, hsp, _⟩ := hfib_in_omega s hs_fib
        exact ⟨p, by rw [← Finset.mem_coe, hS₀_union]; exact Or.inr hp, hsp⟩
  let parent : OnePoint ℂ → OnePoint ℂ := fun s ↦
    if hs : s ∈ S₁ then Classical.choose (hparent_exists s hs) else ∞
  have hparent_spec : ∀ s ∈ S₁, parent s ∈ S₀ ∧ s ∈ U_n (parent s) := fun s hs ↦ by
    dsimp only [parent]; simp only [hs, ↓reduceDIte]
    exact Classical.choose_spec (hparent_exists s hs)
  have hparent_eq_of_mem : ∀ p ∈ S₀, ∀ s ∈ S₁, s ∈ U_n p → parent s = p := by
    intro p hp s hs hsp; obtain ⟨hp', hsp'⟩ := hparent_spec s hs; by_contra hne
    exact Set.disjoint_left.mp
      ((hD.2.2.2.2.1 (parent s) hp' p hp hne).mono subset_closure subset_closure) hsp' hsp
  have hwit_exists : ∀ p ∈ S₀, (U_n p \ (S₁ : Set (OnePoint ℂ))).Nonempty := by
    intro p hp; obtain ⟨e⟩ := (hD.2.2.2.2.2.2.2.2.1 p hp).2.2
    have : Infinite ↑(Metric.ball (0 : ℂ) 1 \ {(0 : ℂ)}) :=
      Set.infinite_coe_iff.mpr infinite_punctured_unitDisk
    have hinf_sub : Infinite ↑(U_n p \ {p}) := Infinite.of_injective e.symm e.symm.injective
    exact
      (((Set.infinite_coe_iff.mp hinf_sub).mono Set.sdiff_subset).sdiff S₁.finite_toSet).nonempty
  let wit : OnePoint ℂ → OnePoint ℂ := fun p ↦
    if hp : p ∈ S₀ then Classical.choose (hwit_exists p hp) else ∞
  have hwit_spec : ∀ p ∈ S₀, wit p ∈ U_n p ∧ wit p ∉ S₁ := fun p hp ↦ by
    dsimp only [wit]; simp only [hp, ↓reduceDIte]; exact Classical.choose_spec (hwit_exists p hp)
  let W_fin : Finset (OnePoint ℂ) := S₀.image wit
  have hW_disj_S₁ : ∀ s ∈ S₁, s ∉ (W_fin : Set (OnePoint ℂ)) := by
    intro s hs hmem; rw [Finset.mem_coe, Finset.mem_image] at hmem
    obtain ⟨p, hp, rfl⟩ := hmem; exact (hwit_spec p hp).2 hs
  let O_sh : OnePoint ℂ → Set (OnePoint ℂ) := fun s ↦
    U_n (parent s) ∩ (W_fin : Set (OnePoint ℂ))ᶜ
  have hO_nhds : ∀ s ∈ S₁, O_sh s ∈ 𝓝 s := fun s hs ↦
    ((hD.2.2.2.1 (parent s) (hparent_spec s hs).1).1.inter
      W_fin.finite_toSet.isClosed.isOpen_compl).mem_nhds
      ⟨(hparent_spec s hs).2, hW_disj_S₁ s hs⟩
  obtain ⟨R_within, _, hD_within⟩ := exists_radius_hasPoleDiskDecomp_within hgen
    (by omega : 1 ≤ m + 2) hn_succ hO_nhds
  let R_next_thresh : ℝ := max (max (R (m + 1) + 1) (‖a (m + 2)‖ + 1)) R_within
  refine ⟨R_next_thresh, le_max_left _ _, fun R' hR'n hR'n1 ↦ ?_⟩
  obtain ⟨hD_next, hcl_in_O⟩ := hD_within R' ((le_max_right _ _).trans hR'n1)
  refine ⟨hD_next, ?_⟩
  have hUn_eq : deltaPoleComponent ε a R' (m + 1) = U_n := by
    ext p x; rw [deltaPoleComponent_congr_prefix (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) hR'n p]
  have hdel_n_eq : deltaSet ε a R' (m + 1) = deltaSet ε a R (m + 1) :=
    deltaSet_congr_prefix (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) hR'n
  have hcl_ssub_parent : ∀ s ∈ S₁,
      closure (deltaPoleComponent ε a R' (m + 2) s) ⊂ U_n (parent s) := fun s hs ↦
    (Set.ssubset_iff_of_subset ((hcl_in_O s hs).trans Set.inter_subset_left)).mpr
      ⟨wit (parent s), (hwit_spec (parent s) (hparent_spec s hs).1).1,
        fun hw_cl ↦ (hcl_in_O s hs hw_cl).2 (Finset.mem_image_of_mem wit (hparent_spec s hs).1)⟩
  have hcl_del_ssub : closure (deltaSet ε a R' (m + 2)) ⊂ deltaSet ε a R' (m + 1) := by
    rw [hdel_n_eq]
    have hcl_union : closure (deltaSet ε a R' (m + 2)) =
        ⋃ s ∈ S₁, closure (deltaPoleComponent ε a R' (m + 2) s) := by
      rw [hD_next.2.2.2.2.2.1, closure_biUnion_finset_eq]
    have hsub : closure (deltaSet ε a R' (m + 2)) ⊆ deltaSet ε a R (m + 1) := by
      rw [hcl_union, hD.2.2.2.2.2.1]
      exact Set.iUnion₂_subset fun s hs ↦
        (hcl_ssub_parent s hs).subset.trans (Set.subset_biUnion_of_mem (hparent_spec s hs).1)
    refine (Set.ssubset_iff_of_subset hsub).mpr ?_
    have hinf_S₀ : (∞ : OnePoint ℂ) ∈ S₀ := infty_mem_gammaPoleFinset hgen hn
    refine ⟨wit ∞, by rw [hD.2.2.2.2.2.1]; exact Set.mem_biUnion hinf_S₀ (hwit_spec ∞ hinf_S₀).1,
      ?_⟩
    rw [hcl_union, Set.mem_iUnion₂]
    rintro ⟨s, hs, hw_cl⟩; exact (hcl_in_O s hs hw_cl).2 (Finset.mem_image_of_mem wit hinf_S₀)
  have hdel_ssub : deltaSet ε a R' (m + 2) ⊂ deltaSet ε a R' (m + 1) :=
    subset_closure.trans_ssubset hcl_del_ssub
  have hK_ssub : compactK ε a R' (m + 1) ⊂ interior (compactK ε a R' (m + 2)) := by
    rw [compactK_eq_compl_deltaSet hn1, compactK_succ, interior_compl]
    exact Set.ssubset_iff_subset_ne.mpr
      ⟨Set.compl_subset_compl.mpr hcl_del_ssub.subset,
        fun heq ↦ hcl_del_ssub.ne (compl_inj_iff.mp heq.symm)⟩
  rw [hasPairOfPantsStep_def]
  refine ⟨hcl_del_ssub, hdel_ssub, hK_ssub, ?_, ?_, ?_⟩
  · intro p hp; rw [hUn_eq]
    have hp₀ : p ∈ S₀ := by rw [← Finset.mem_coe, hS₀_union]; exact Or.inl hp
    have hp_next : p ∈ r_next.poleFinset := by rw [← Finset.mem_coe, hpoles_next]; exact Or.inl hp
    have hp₁ : p ∈ S₁ := by rw [← Finset.mem_coe, hS₁_union]; exact Or.inr hp_next
    simpa [hparent_eq_of_mem p hp₀ p hp₁ (hD.2.2.2.1 p hp₀).2.2.1] using hcl_ssub_parent p hp₁
  · intro p hp; rw [hUn_eq]; exact hD.2.2.2.2.2.2.2.2.2 (a (m + 2)) ha_next p hp
  · intro p hp q hqU hq_ev; rw [hUn_eq] at hqU ⊢
    have hq_fib : q ∈ r_curr.fiberFinset ((a (m + 2) : ℂ) : OnePoint ℂ) :=
      (r_curr.mem_fiberFinset_iff hdeg_curr).mpr hq_ev
    have hq_next : q ∈ r_next.poleFinset := by
      rw [← Finset.mem_coe, hpoles_next]; exact Or.inr hq_fib
    have hp₀ : p ∈ S₀ := by rw [← Finset.mem_coe, hS₀_union]; exact Or.inr hp
    have hp₁ : p ∈ S₁ := by rw [← Finset.mem_coe, hS₁_union]; exact Or.inl hp
    have hq₁ : q ∈ S₁ := by rw [← Finset.mem_coe, hS₁_union]; exact Or.inr hq_next
    refine ⟨hq_next, Finset.disjoint_right.mp hdisj_prev_fib hq_fib, hqU.2, ?_, ?_,
      hD_next.2.2.2.2.1 p hp₁ q hq₁ (Ne.symm hqU.2)⟩
    · simpa [hparent_eq_of_mem p hp₀ p hp₁ (hD.2.2.2.1 p hp₀).2.2.1] using hcl_ssub_parent p hp₁
    · simpa [hparent_eq_of_mem p hp₀ q hq₁ hqU.1] using hcl_ssub_parent q hq₁

/-- **Two-step pole accumulation corollary:** if `R` satisfies `HasPoleDiskDecomp` at steps
`n, n + 1, n + 2` and `HasPairOfPantsStep` at steps `n → n + 1` and `n + 1 → n + 2` (`1 ≤ n`,
`n + 2 ≤ N`), then every component `deltaPoleComponent ε a R n p` (`p ∈ gammaPoleFinset hgen hn`)
contains a distinct pole `q ∈ gammaPoleFinset hgen hn2` (`q ≠ p`). -/
theorem exists_distinct_pole_in_component_add_two {N : ℕ} {ε : ℕ → ℝ} {a : ℕ → ℂ}
    (hgen : IsGenericPrefix N ε a) {n : ℕ} (hn1 : 1 ≤ n) (hn2 : n + 2 ≤ N) {R : ℕ → ℝ}
    (hD1 : HasPoleDiskDecomp hgen (by omega : 1 ≤ n + 1) (by omega : n + 1 ≤ N) R)
    (hD2 : HasPoleDiskDecomp hgen (by omega : 1 ≤ n + 2) hn2 R)
    (hP0 : HasPairOfPantsStep hgen hn1 (by omega : n + 1 ≤ N) R)
    (hP1 : HasPairOfPantsStep hgen (by omega : 1 ≤ n + 1) hn2 R)
    {p : OnePoint ℂ} (hp : p ∈ gammaPoleFinset hgen (by omega : n ≤ N)) :
    ∃ q ∈ gammaPoleFinset hgen hn2, q ≠ p ∧ q ∈ deltaPoleComponent ε a R n p := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn1
  have hn : m + 1 ≤ N := by omega
  have hn_succ : m + 2 ≤ N := by omega
  have hp_un : p ∈ ((ratMapOfGeneric hgen (Nat.le_of_succ_le hn)).poleFinset : Set _) ∪
      ((ratMapOfGeneric hgen hn).poleFinset : Set _) := by
    rw [← coe_gammaPoleFinset_eq_union hgen hn1 hn, Finset.mem_coe]; exact hp
  rcases hp_un with hp_prev | hp_curr
  · have hp_sub_next := hP0.2.2.2.1 p hp_prev
    have hp_n1 := (poleFinset_ratMapOfGeneric_ssubset_add_two hgen hn_succ).subset hp_prev
    obtain ⟨q, ⟨hqU1, hq_ev⟩, _⟩ := hP1.2.2.2.2.1 p hp_n1
    obtain ⟨hq_r2, _, hqp, _, hq_cl_sub, _⟩ := hP1.2.2.2.2.2 p hp_n1 q hqU1 hq_ev
    have hq_S2 : q ∈ gammaPoleFinset hgen hn2 := by
      rw [← Finset.mem_coe, coe_gammaPoleFinset_eq_union hgen (by omega) hn2]
      exact Or.inr hq_r2
    exact ⟨q, hq_S2, hqp, hp_sub_next.subset (subset_closure
      (hq_cl_sub.subset (subset_closure (hD2.2.2.2.1 q hq_S2).2.2.1)))⟩
  · obtain ⟨q, ⟨hqU0, hq_ev⟩, _⟩ := hP0.2.2.2.2.1 p hp_curr
    obtain ⟨hq_r1, _, hqp, _, hq_cl_sub, _⟩ := hP0.2.2.2.2.2 p hp_curr q hqU0 hq_ev
    have hq_S1 : q ∈ gammaPoleFinset hgen hn_succ := by
      rw [← Finset.mem_coe, coe_gammaPoleFinset_eq_union hgen (by omega) hn_succ]
      exact Or.inr hq_r1
    exact ⟨q, (gammaPoleFinset_ssubset_succ hgen hn2).subset hq_S1, hqp,
      hq_cl_sub.subset (subset_closure (hD1.2.2.2.1 q hq_S1).2.2.1)⟩

end Papers.arxiv_2211_05046
