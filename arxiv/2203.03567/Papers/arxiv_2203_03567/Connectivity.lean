module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro Flores-Velazco, "Improved Search
   of Relevant Points for Nearest-Neighbor Classification", arXiv:2203.03567,
   https://arxiv.org/abs/2203.03567. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Connected.PathConnected
public import Papers.arxiv_2203_03567.Algorithm
public import Papers.arxiv_2203_03567.Defs
public import Papers.arxiv_2203_03567.Inversion

import Mathlib.Analysis.Convex.Segment
import Mathlib.Topology.MetricSpace.Basic

/-!
# Lemmas 2–4 and Completeness of Border-Point Search

Proves Lemmas 2, 3, and 4 (`lemma:walls`, `lemma:boundary`, `lemma:boundary-jump`) and the
unconditional correctness and completeness half of Theorem 1 (`thm:main`) of `arXiv:2203.03567`
(*Improved Search of Relevant Points for Nearest-Neighbor Classification*, Alejandro
Flores-Velazco), holding in every Euclidean dimension `d : ℕ` without any general-position
assumption:

* `Papers.arxiv_2203_03567.voronoiBadSet`,
  `Papers.arxiv_2203_03567.isPreconnected_sdiff_voronoiBadSet`: the codimension-`≥ 2` Voronoi
  triple-equidistance skeleton and uniform path-connectedness of `Ω \ voronoiBadSet P` for every
  convex open set `Ω ⊆ ℝ^d`.
* `Papers.arxiv_2203_03567.nearestEnemies_subset_of_mem_of_openClassRegion`: single-point
  inversion-graph jump across nearest enemies inside an open class region (`q₁ → q₃ → q₂`).
* `Papers.arxiv_2203_03567.lemma_walls_shared_site`, `lemma_walls`, `lemma_walls_borderSearch`:
  **Lemma 2** (`lemma:walls`, `main.tex:332-341`): adjacent bichromatic Voronoi walls propagate
  selection to all their defining points.
* `Papers.arxiv_2203_03567.lemma_boundary`, `lemma_boundary_borderSearch`: **Lemma 3**
  (`lemma:boundary`, `main.tex:353-358`): selecting one defining point of a class boundary selects
  all defining points of that class boundary.
* `Papers.arxiv_2203_03567.lemma_boundary_jump`, `lemma_boundary_jump_borderSearch`: **Lemma 4**
  (`lemma:boundary-jump`, `main.tex:361-411`): a continuous path inside a single open class region
  connecting two class boundaries propagates selection across disconnected boundaries.
* `Papers.arxiv_2203_03567.thm_main_correctness`: **Theorem 1 (Correctness & Completeness)**
  (`thm:main`, `main.tex:414-423`): for every seed `s ∈ P`, `borderSearch P l s = borderPoints P l`.
* `Papers.arxiv_2203_03567.eppsteinBorderSearch_eq_borderPoints`: correctness and completeness
  of Algorithm 1 (`alg:all-border-eppstein`) initialized with Euclidean MST bichromatic edges.
-/

open scoped RealInnerProductSpace

public section

namespace Papers.arxiv_2203_03567

section CodimTwoSkeleton

variable {d : ℕ}

/-- The locus of points in `ℝ^d` equidistant to three points `a, b, c`. -/
def voronoiTripleSet (a b c : Point d) : Set (Point d) :=
  {y | dist y a = dist y b ∧ dist y b = dist y c}

/-- The codimension-`≥ 2` Voronoi skeleton of a finite point set `P ⊂ ℝ^d`: all points equidistant
to at least three distinct sites of `P`. -/
def voronoiBadSet (P : Finset (Point d)) : Set (Point d) :=
  ⋃ a ∈ P, ⋃ b ∈ P, ⋃ c ∈ P, ⋃ (_ : a ≠ b ∧ b ≠ c ∧ a ≠ c), voronoiTripleSet a b c

/-- Outside `voronoiBadSet P`, every point `r ∈ ℝ^d` has at most two nearest neighbors in `P`. -/
theorem card_nearestNeighbors_le_two_of_notMem_voronoiBadSet {P : Finset (Point d)}
    {r : Point d} (hr : r ∉ voronoiBadSet P) :
    (nearestNeighbors P r).card ≤ 2 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (nearestNeighbors P r).card)
  have hcard_erase : 0 < ((nearestNeighbors P r).erase a |>.erase b).card := by
    have h1 : b ∈ (nearestNeighbors P r).erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
    rw [Finset.card_erase_of_mem h1, Finset.card_erase_of_mem ha]
    omega
  obtain ⟨c, hc⟩ := Finset.card_pos.mp hcard_erase
  have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
  have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
  have hcN : c ∈ nearestNeighbors P r := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).2
  obtain ⟨haP, hamin⟩ := mem_nearestNeighbors_iff.mp ha
  obtain ⟨hbP, hbmin⟩ := mem_nearestNeighbors_iff.mp hb
  obtain ⟨hcP, hcmin⟩ := mem_nearestNeighbors_iff.mp hcN
  have hdab : dist r a = dist r b := le_antisymm (hamin b hbP) (hbmin a haP)
  have hdbc : dist r b = dist r c := le_antisymm (hbmin c hcP) (hcmin b hbP)
  apply hr
  simp only [voronoiBadSet, Set.mem_iUnion, exists_prop]
  exact ⟨a, haP, b, hbP, c, hcP, ⟨hab, hcb.symm, hca.symm⟩, hdab, hdbc⟩

/-- If three pairwise distinct points `a, b, c ∈ ℝ^d` have a common equidistant point `y`, then
`c - b` and `b - a` are linearly independent. -/
private theorem linearIndep_pair_of_voronoiTripleSet {a b c y : Point d}
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) (hy : y ∈ voronoiTripleSet a b c) :
    ∀ s t : ℝ, s • (c - b) - t • (b - a) = 0 → s = 0 ∧ t = 0 := by
  intro s t hst
  have hba_ne : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hcb_ne : c - b ≠ 0 := sub_ne_zero.mpr hbc.symm
  by_cases hs : s = 0
  · subst hs
    simp only [zero_smul, zero_sub, neg_eq_zero] at hst
    exact ⟨rfl, (smul_eq_zero.mp hst).resolve_right hba_ne⟩
  · exfalso
    let lam : ℝ := t / s
    have hcb_eq : c - b = lam • (b - a) := by
      have h1 : s • (c - b) = t • (b - a) := sub_eq_zero.mp hst
      calc
        c - b = s⁻¹ • (s • (c - b)) := by rw [smul_smul, inv_mul_cancel₀ hs, one_smul]
        _ = s⁻¹ • (t • (b - a)) := by rw [h1]
        _ = lam • (b - a) := by simp only [lam, smul_smul, div_eq_inv_mul]
    have hlam0 : lam ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at hcb_eq
      exact hcb_ne hcb_eq
    have hlam_neg1 : lam ≠ -1 := by
      intro hneg
      rw [hneg, neg_one_smul] at hcb_eq
      have hca : c = a := by
        have : c - b = a - b := by rw [hcb_eq, neg_sub]
        exact sub_left_inj.mp this
      exact hac hca.symm
    have h1 : dist y a ^ 2 - dist y b ^ 2 = 0 := by rw [hy.1, sub_self]
    have h2 : dist y c ^ 2 - dist y b ^ 2 = 0 := by rw [hy.2, sub_self]
    have hinner1 : 2 * ⟪b - a, y - b⟫ = -‖b - a‖ ^ 2 := by
      have h := dist_sq_sub_dist_sq_eq_sub y a b
      have hneg : a - b = -(b - a) := (neg_sub b a).symm
      rw [h1, hneg, norm_neg, inner_neg_left] at h
      linarith
    have hinner2 : 2 * ⟪c - b, y - b⟫ = ‖c - b‖ ^ 2 := by
      have h := dist_sq_sub_dist_sq_eq_sub y c b
      rw [h2] at h
      linarith
    rw [hcb_eq, inner_smul_left, norm_smul, Real.norm_eq_abs, RCLike.conj_to_real] at hinner2
    have hnorm_pos : 0 < ‖b - a‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hba_ne)
    have habs_sq : |lam| ^ 2 = lam ^ 2 := sq_abs lam
    have hmul1 : 2 * (lam * ⟪b - a, y - b⟫) = -lam * ‖b - a‖ ^ 2 := by
      calc
        2 * (lam * ⟪b - a, y - b⟫) = lam * (2 * ⟪b - a, y - b⟫) := by ring
        _ = lam * (-‖b - a‖ ^ 2) := by rw [hinner1]
        _ = -lam * ‖b - a‖ ^ 2 := by ring
    have hprod : lam * (lam + 1) * ‖b - a‖ ^ 2 = 0 := by
      rw [mul_pow, habs_sq] at hinner2
      linarith
    have hfac : lam * (lam + 1) = 0 := (mul_eq_zero.mp hprod).resolve_right (ne_of_gt hnorm_pos)
    rcases mul_eq_zero.mp hfac with h0 | h1'
    · exact hlam0 h0
    · exact hlam_neg1 (by linarith)

/-- The complement of a proper affine hyperplane `{z | ⟪w, z⟫ = κ}` (`w ≠ 0`) is open and dense. -/
private theorem isOpen_and_dense_hyperplane_compl {w : Point d} (hw : w ≠ 0) (κ : ℝ) :
    IsOpen {z : Point d | ⟪w, z⟫ ≠ κ} ∧ Dense {z : Point d | ⟪w, z⟫ ≠ κ} := by
  have hcont : Continuous fun z : Point d ↦ ⟪w, z⟫ :=
    Continuous.inner continuous_const continuous_id
  refine ⟨isOpen_ne_fun hcont continuous_const, ?_⟩
  rw [Metric.dense_iff]
  intro z r hr
  by_cases hz : ⟪w, z⟫ ≠ κ
  · exact ⟨z, Metric.mem_ball_self hr, hz⟩
  · push Not at hz
    have hwnorm : 0 < ‖w‖ := norm_pos_iff.mpr hw
    let z' : Point d := z + (r / (2 * ‖w‖)) • w
    refine ⟨z', ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm]
      have hsub : z' - z = (r / (2 * ‖w‖)) • w := by simp [z']
      rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity)]
      have hcalc : r / (2 * ‖w‖) * ‖w‖ = r / 2 := by field_simp [ne_of_gt hwnorm]
      rw [hcalc]
      linarith
    · simp only [Set.mem_ofPred_eq, z', inner_add_right, inner_smul_right, hz,
        real_inner_self_eq_norm_sq]
      have hpos : 0 < r / (2 * ‖w‖) * ‖w‖ ^ 2 := by positivity
      linarith

/-- A finite intersection of open dense sets intersects every nonempty open set. -/
private theorem exists_mem_of_finite_open_dense {ι : Type*} (F : Finset ι)
    (U : ι → Set (Point d)) (hU : ∀ i ∈ F, IsOpen (U i) ∧ Dense (U i))
    {Ω : Set (Point d)} (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) :
    ∃ z ∈ Ω, ∀ i ∈ F, z ∈ U i := by
  classical
  have hrec : ∀ S : Finset ι, (∀ i ∈ S, IsOpen (U i) ∧ Dense (U i)) →
      IsOpen (⋂ i ∈ S, U i) ∧ Dense (⋂ i ∈ S, U i) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      simp [isOpen_univ, dense_univ]
    | @insert a s has ih =>
      intro hS
      have ha := hS a (Finset.mem_insert_self _ _)
      have hs := ih (fun i hi ↦ hS i (Finset.mem_insert_of_mem hi))
      have heq : (⋂ i ∈ insert a s, U i) = U a ∩ (⋂ i ∈ s, U i) := by
        ext x; simp
      rw [heq]
      exact ⟨ha.1.inter hs.1, ha.2.inter_of_isOpen_left hs.2 ha.1⟩
  have hD := hrec F hU
  obtain ⟨z, hzΩ, hzD⟩ := hD.2.inter_open_nonempty Ω hΩ_open hΩ_ne
  exact ⟨z, hzΩ, by simpa only [Set.mem_iInter] using hzD⟩

/-- Every nonempty open set contains a point outside `voronoiBadSet P`. -/
theorem exists_mem_sdiff_voronoiBadSet {P : Finset (Point d)}
    {Ω : Set (Point d)} (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) :
    ∃ z ∈ Ω, z ∉ voronoiBadSet P := by
  classical
  let pairs : Finset (Point d × Point d) := (P ×ˢ P).filter fun ab ↦ ab.1 ≠ ab.2
  let U : Point d × Point d → Set (Point d) := fun ab ↦
    {z : Point d | ⟪(2 : ℝ) • (ab.2 - ab.1), z⟫ ≠ ‖ab.2‖ ^ 2 - ‖ab.1‖ ^ 2}
  have hU : ∀ ab ∈ pairs, IsOpen (U ab) ∧ Dense (U ab) := by
    intro ab hab
    have hne : ab.1 ≠ ab.2 := (Finset.mem_filter.mp hab).2
    have hw : (2 : ℝ) • (ab.2 - ab.1) ≠ 0 :=
      smul_ne_zero two_ne_zero (sub_ne_zero.mpr hne.symm)
    exact isOpen_and_dense_hyperplane_compl hw (‖ab.2‖ ^ 2 - ‖ab.1‖ ^ 2)
  obtain ⟨z, hzΩ, hzU⟩ := exists_mem_of_finite_open_dense pairs U hU hΩ_open hΩ_ne
  refine ⟨z, hzΩ, fun hbad ↦ ?_⟩
  simp only [voronoiBadSet, Set.mem_iUnion, exists_prop] at hbad
  obtain ⟨a, haP, b, hbP, _, _, hdist, htr⟩ := hbad
  have hne_z := hzU (a, b) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨haP, hbP⟩, hdist.1⟩)
  simp only [U, Set.mem_ofPred_eq, inner_smul_left, RCLike.conj_to_real] at hne_z
  have hsq : dist z a ^ 2 - dist z b ^ 2 = 0 := by rw [htr.1, sub_self]
  have h := dist_sq_sub_dist_sq_eq z a b
  have hneg : a - b = -(b - a) := (neg_sub b a).symm
  rw [hsq, hneg, inner_neg_left] at h
  exact hne_z (by linarith)

/-- **Uniform connectedness of `Ω \ voronoiBadSet P`**: for every convex open set `Ω ⊆ ℝ^d` and
every finite set `P ⊂ ℝ^d` (in every dimension `d : ℕ`), the complement `Ω \ voronoiBadSet P`
is preconnected (any two points in `Ω \ voronoiBadSet P` can be joined by a 2-segment polygonal
path staying inside `Ω \ voronoiBadSet P`). -/
theorem isPreconnected_sdiff_voronoiBadSet {P : Finset (Point d)}
    {Ω : Set (Point d)} (hΩ_conv : Convex ℝ Ω) (hΩ_open : IsOpen Ω) :
    IsPreconnected (Ω \ voronoiBadSet P) := by
  classical
  intro U V hU hV hcov ⟨x₀, hx₀S, hx₀U⟩ ⟨x₁, hx₁S, hx₁V⟩
  let triples : Finset ((Point d × Point d) × Point d) :=
    ((P ×ˢ P) ×ˢ P).filter fun t ↦
      t.1.1 ≠ t.1.2 ∧ t.1.2 ≠ t.2 ∧ t.1.1 ≠ t.2 ∧ (voronoiTripleSet t.1.1 t.1.2 t.2).Nonempty
  let endpoints : Finset (Point d) := {x₀, x₁}
  let α₁ : Point d → Point d → Point d → ℝ := fun a b y ↦ dist y a ^ 2 - dist y b ^ 2
  let α₂ : Point d → Point d → Point d → ℝ := fun b c y ↦ dist y b ^ 2 - dist y c ^ 2
  let avoid : (Point d × ((Point d × Point d) × Point d)) → Set (Point d) := fun xt ↦
    let x := xt.1
    let a := xt.2.1.1
    let b := xt.2.1.2
    let c := xt.2.2
    {z : Point d | α₁ a b x * α₂ b c z - α₂ b c x * α₁ a b z ≠ 0}
  have havoid : ∀ xt ∈ endpoints ×ˢ triples, IsOpen (avoid xt) ∧ Dense (avoid xt) := by
    intro xt hxt
    have hx_mem : xt.1 ∈ endpoints := (Finset.mem_product.mp hxt).1
    have ht_mem : xt.2 ∈ triples := (Finset.mem_product.mp hxt).2
    have ⟨htP, hab, hbc, hac, hne_tr⟩ := Finset.mem_filter.mp ht_mem
    have haP : xt.2.1.1 ∈ P := (Finset.mem_product.mp (Finset.mem_product.mp htP).1).1
    have hbP : xt.2.1.2 ∈ P := (Finset.mem_product.mp (Finset.mem_product.mp htP).1).2
    have hcP : xt.2.2 ∈ P := (Finset.mem_product.mp htP).2
    have hx_notBad : xt.1 ∉ voronoiBadSet P := by
      rcases Finset.mem_insert.mp hx_mem with h0 | h1
      · exact h0 ▸ hx₀S.2
      · exact (Finset.mem_singleton.mp h1) ▸ hx₁S.2
    have hx_notTriple : xt.1 ∉ voronoiTripleSet xt.2.1.1 xt.2.1.2 xt.2.2 := by
      intro hmem
      apply hx_notBad
      simp only [voronoiBadSet, Set.mem_iUnion, exists_prop]
      exact ⟨xt.2.1.1, haP, xt.2.1.2, hbP, xt.2.2, hcP, ⟨hab, hbc, hac⟩, hmem⟩
    have hα_ne : α₁ xt.2.1.1 xt.2.1.2 xt.1 ≠ 0 ∨ α₂ xt.2.1.2 xt.2.2 xt.1 ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hx_notTriple
      exact ⟨(dist_eq_dist_iff_sq _ _ _).mpr (by linarith [hall.1]),
        (dist_eq_dist_iff_sq _ _ _).mpr (by linarith [hall.2])⟩
    let a := xt.2.1.1
    let b := xt.2.1.2
    let c := xt.2.2
    let x := xt.1
    let w : Point d := (2 * α₁ a b x) • (c - b) - (2 * α₂ b c x) • (b - a)
    let κ : ℝ := -(α₁ a b x * (‖b‖ ^ 2 - ‖c‖ ^ 2) - α₂ b c x * (‖a‖ ^ 2 - ‖b‖ ^ 2))
    have hw_ne : w ≠ 0 := by
      intro hw0
      obtain ⟨y, hy⟩ := hne_tr
      have ⟨h1, h2⟩ := linearIndep_pair_of_voronoiTripleSet hab hbc hac hy (2 * α₁ a b x)
        (2 * α₂ b c x) hw0
      rcases hα_ne with hne1 | hne2
      · exact hne1 (by linarith)
      · exact hne2 (by linarith)
    have hset_eq : avoid xt = {z : Point d | ⟪w, z⟫ ≠ κ} := by
      ext z
      simp only [avoid, Set.mem_ofPred_eq, α₁, α₂, ne_eq]
      have h1 : dist z a ^ 2 - dist z b ^ 2 = ‖a‖ ^ 2 - ‖b‖ ^ 2 + 2 * ⟪b - a, z⟫ := by
        have h := dist_sq_sub_dist_sq_eq z a b
        have hneg : a - b = -(b - a) := (neg_sub b a).symm
        rw [hneg, inner_neg_left] at h
        linarith
      have h2 : dist z b ^ 2 - dist z c ^ 2 = ‖b‖ ^ 2 - ‖c‖ ^ 2 + 2 * ⟪c - b, z⟫ := by
        have h := dist_sq_sub_dist_sq_eq z b c
        have hneg : b - c = -(c - b) := (neg_sub c b).symm
        rw [hneg, inner_neg_left] at h
        linarith
      have hinner : ⟪w, z⟫ = 2 * α₁ a b x * ⟪c - b, z⟫ - 2 * α₂ b c x * ⟪b - a, z⟫ := by
        simp only [w, inner_sub_left, inner_smul_left, RCLike.conj_to_real]
      have hdiff : α₁ a b x * (dist z b ^ 2 - dist z c ^ 2) -
          α₂ b c x * (dist z a ^ 2 - dist z b ^ 2) = ⟪w, z⟫ - κ := by
        rw [h1, h2, hinner]
        simp only [κ]
        ring
      change (α₁ a b x * (dist z b ^ 2 - dist z c ^ 2) -
        α₂ b c x * (dist z a ^ 2 - dist z b ^ 2) = 0 → False) ↔ (⟪w, z⟫ = κ → False)
      rw [hdiff, sub_eq_zero]
    rw [hset_eq]
    exact isOpen_and_dense_hyperplane_compl hw_ne κ
  obtain ⟨z, hzΩ, hz_avoid⟩ :=
    exists_mem_of_finite_open_dense (endpoints ×ˢ triples) avoid havoid hΩ_open ⟨x₀, hx₀S.1⟩
  have hseg_avoid : ∀ x ∈ endpoints, x ∈ Ω \ voronoiBadSet P →
      segment ℝ x z ⊆ Ω \ voronoiBadSet P := by
    intro x hxE hxS y hy
    refine ⟨hΩ_conv.segment_subset hxS.1 hzΩ hy, ?_⟩
    obtain ⟨u, v, hu0, hv0, huv, rfl⟩ := hy
    have hu_eq : u = 1 - v := by linarith
    subst hu_eq
    intro hyBad
    simp only [voronoiBadSet, Set.mem_iUnion, exists_prop] at hyBad
    obtain ⟨a, haP, b, hbP, c, hcP, hdist, htr⟩ := hyBad
    have ht_mem : ((a, b), c) ∈ triples :=
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨haP, hbP⟩, hcP⟩,
        hdist.1, hdist.2.1, hdist.2.2, ⟨_, htr⟩⟩
    have hβ_ne : α₁ a b x * α₂ b c z - α₂ b c x * α₁ a b z ≠ 0 :=
      hz_avoid (x, ((a, b), c)) (Finset.mem_product.mpr ⟨hxE, ht_mem⟩)
    have h1 : α₁ a b ((1 - v) • x + v • z) = 0 := by simp only [α₁, htr.1, sub_self]
    have h2 : α₂ b c ((1 - v) • x + v • z) = 0 := by simp only [α₂, htr.2, sub_self]
    have hl1 : (1 - v) * α₁ a b x + v * α₁ a b z = 0 := by
      rw [← dist_sq_sub_dist_sq_combo x z a b v]; exact h1
    have hl2 : (1 - v) * α₂ b c x + v * α₂ b c z = 0 := by
      rw [← dist_sq_sub_dist_sq_combo x z b c v]; exact h2
    have hv_mul : v * (α₁ a b x * α₂ b c z - α₂ b c x * α₁ a b z) = 0 := by
      calc
        v * (α₁ a b x * α₂ b c z - α₂ b c x * α₁ a b z)
            = α₁ a b x * ((1 - v) * α₂ b c x + v * α₂ b c z) -
                α₂ b c x * ((1 - v) * α₁ a b x + v * α₁ a b z) := by ring
        _ = 0 := by rw [hl1, hl2]; ring
    have hv_zero : v = 0 := (mul_eq_zero.mp hv_mul).resolve_right hβ_ne
    rw [hv_zero, sub_zero, one_smul, zero_smul, add_zero] at htr
    apply hxS.2
    simp only [voronoiBadSet, Set.mem_iUnion, exists_prop]
    exact ⟨a, haP, b, hbP, c, hcP, hdist, htr⟩
  have hseg0 : segment ℝ x₀ z ⊆ Ω \ voronoiBadSet P :=
    hseg_avoid x₀ (Finset.mem_insert_self _ _) hx₀S
  have hseg1 : segment ℝ x₁ z ⊆ Ω \ voronoiBadSet P :=
    hseg_avoid x₁ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) hx₁S
  have hzS : z ∈ Ω \ voronoiBadSet P := hseg0 (right_mem_segment ℝ x₀ z)
  rcases hcov hzS with hzU | hzV
  · have hconn := (convex_segment x₁ z).isPreconnected U V hU hV (hseg1.trans hcov)
      ⟨z, right_mem_segment ℝ x₁ z, hzU⟩ ⟨x₁, left_mem_segment ℝ x₁ z, hx₁V⟩
    obtain ⟨w, hw_seg, hwUV⟩ := hconn
    exact ⟨w, hseg1 hw_seg, hwUV⟩
  · have hconn := (convex_segment x₀ z).isPreconnected U V hU hV (hseg0.trans hcov)
      ⟨x₀, left_mem_segment ℝ x₀ z, hx₀U⟩ ⟨z, right_mem_segment ℝ x₀ z, hzV⟩
    obtain ⟨w, hw_seg, hwUV⟩ := hconn
    exact ⟨w, hseg0 hw_seg, hwUV⟩

end CodimTwoSkeleton

section ClopenPropagation

variable {d : ℕ} {C : Type*}

/-- Local stability of nearest neighbors: for any finite set `Q ⊂ ℝ^d` and any query point `r`,
there exists a positive radius `δ > 0` such that every `r' ∈ Metric.ball r δ` satisfies
`nearestNeighbors Q r' ⊆ nearestNeighbors Q r`. -/
theorem exists_ball_nearestNeighbors_subset (Q : Finset (Point d)) (r : Point d) :
    ∃ δ > 0, ∀ r' ∈ Metric.ball r δ, nearestNeighbors Q r' ⊆ nearestNeighbors Q r := by
  classical
  let N : Finset (Point d) := nearestNeighbors Q r
  let T : Finset (Point d) := Q \ N
  by_cases hT : T.Nonempty
  · by_cases hN : N.Nonempty
    · obtain ⟨p₀, hp₀⟩ := hN
      obtain ⟨hp₀Q, hp₀min⟩ := mem_nearestNeighbors_iff.mp hp₀
      obtain ⟨y, hyT, hymin⟩ := T.exists_min_image (fun x ↦ dist r x) hT
      have hyQ : y ∈ Q := (Finset.mem_sdiff.mp hyT).1
      have hyNotN : y ∉ N := (Finset.mem_sdiff.mp hyT).2
      have hgap : 0 < dist r y - dist r p₀ := by
        have hlt : dist r p₀ < dist r y := by
          refine lt_of_le_of_ne (hp₀min y hyQ) ?_
          intro heq
          exact hyNotN (mem_nearestNeighbors_iff.mpr ⟨hyQ, fun x hx ↦ heq ▸ hp₀min x hx⟩)
        linarith
      refine ⟨(dist r y - dist r p₀) / 2, by linarith, fun r' hr' x hx ↦ ?_⟩
      rw [Metric.mem_ball] at hr'
      obtain ⟨hxQ, hxmin⟩ := mem_nearestNeighbors_iff.mp hx
      by_contra hxNotN
      have hxT : x ∈ T := Finset.mem_sdiff.mpr ⟨hxQ, hxNotN⟩
      have hyle : dist r y ≤ dist r x := hymin x hxT
      have h1 : dist r' p₀ ≤ dist r' r + dist r p₀ := dist_triangle r' r p₀
      have h2 : dist r x ≤ dist r r' + dist r' x := dist_triangle r r' x
      have h3 : dist r' x ≤ dist r' p₀ := hxmin p₀ hp₀Q
      rw [dist_comm r r'] at h2
      linarith
    · refine ⟨1, zero_lt_one, fun r' _ x hx ↦ ?_⟩
      exfalso
      have hQne : Q.Nonempty := ⟨x, (mem_nearestNeighbors_iff.mp hx).1⟩
      exact hN (nearestNeighbors_nonempty hQne r)
  · refine ⟨1, zero_lt_one, fun r' _ x hx ↦ ?_⟩
    by_contra hxNotN
    exact hT ⟨x, Finset.mem_sdiff.mpr ⟨(mem_nearestNeighbors_iff.mp hx).1, hxNotN⟩⟩

/-- Local stability of nearest enemies of class `c` around any point `r ∈ ℝ^d`. -/
theorem exists_ball_nearestEnemies_subset (P : Finset (Point d)) (l : Point d → C)
    (c : C) (r : Point d) :
    ∃ δ > 0, ∀ r' ∈ Metric.ball r δ, nearestEnemies P l c r' ⊆ nearestEnemies P l c r := by
  classical
  let Q : Finset (Point d) := P.filter fun x ↦ l x ≠ c
  obtain ⟨δ, hδpos, hδ⟩ := exists_ball_nearestNeighbors_subset Q r
  refine ⟨δ, hδpos, fun r' hr' q hq ↦ ?_⟩
  have hqQ : q ∈ nearestNeighbors Q r' := by
    obtain ⟨hqP, hqne, hqmin⟩ := mem_nearestEnemies_iff.mp hq
    refine mem_nearestNeighbors_iff.mpr ⟨Finset.mem_filter.mpr ⟨hqP, hqne⟩, fun x hx ↦ ?_⟩
    obtain ⟨hxP, hxne⟩ := Finset.mem_filter.mp hx
    exact hqmin x hxP hxne
  obtain ⟨hqQ', hqmin'⟩ := mem_nearestNeighbors_iff.mp (hδ r' hr' hqQ)
  obtain ⟨hqP, hqne⟩ := Finset.mem_filter.mp hqQ'
  exact mem_nearestEnemies_iff.mpr
    ⟨hqP, hqne, fun x hxP hxne ↦ hqmin' x (Finset.mem_filter.mpr ⟨hxP, hxne⟩)⟩

/-- **Key single-point jump lemma (core geometric step of Lemma 4)**:
if `R` is closed under the inversion method, `r ∈ openClassRegion P l c`, and at least one
nearest enemy `q₁ ∈ nearestEnemies P l c r` belongs to `R`, then **every** nearest enemy
`q₂ ∈ nearestEnemies P l c r` belongs to `R` (via the 2-step inversion jump `q₁ → q₃ → q₂`
through a class-`c` wall neighbor `q₃` strictly inside `B(r, dist r q₁)`). -/
theorem nearestEnemies_subset_of_mem_of_openClassRegion {P : Finset (Point d)} {l : Point d → C}
    {R : Finset (Point d)} (hclosed : IsInversionClosed P l R)
    {c : C} {r : Point d} (hr : r ∈ openClassRegion P l c)
    {q₁ : Point d} (hq₁ : q₁ ∈ nearestEnemies P l c r) (hq₁R : q₁ ∈ R) :
    nearestEnemies P l c r ⊆ R := by
  obtain ⟨p, hpP, hpc, hplt⟩ := mem_openClassRegion_iff.mp hr
  obtain ⟨hq₁P, hq₁ne, hq₁min⟩ := mem_nearestEnemies_iff.mp hq₁
  have hp_lt_q₁ : dist r p < dist r q₁ := hplt q₁ hq₁P hq₁ne
  obtain ⟨q₃, hq₃A, hwall, _, hq₃_lt_imp⟩ :=
    exists_wall_of_ball_shrink (P := P) (A := classSubset P l c) (q := q₁) (r := r)
      (fun x hx ↦ (mem_classSubset_iff.mp hx).1) hq₁P
      (fun h ↦ hq₁ne (mem_classSubset_iff.mp h).2)
      (fun x hxP hxA _ ↦ hq₁min x hxP fun hc ↦ hxA (mem_classSubset_iff.mpr ⟨hxP, hc⟩))
      ⟨p, mem_classSubset_iff.mpr ⟨hpP, hpc⟩, hp_lt_q₁.le⟩
      (Or.inl ⟨p, mem_classSubset_iff.mpr ⟨hpP, hpc⟩, hp_lt_q₁⟩)
  have hq₃c : l q₃ = c := (mem_classSubset_iff.mp hq₃A).2
  have hq₃_lt : dist r q₃ < dist r q₁ :=
    hq₃_lt_imp ⟨p, mem_classSubset_iff.mpr ⟨hpP, hpc⟩, hp_lt_q₁⟩
  have hq₃_step : q₃ ∈ inversionNeighbors P l q₁ 1 :=
    mem_inversionNeighbors_of_isBichromaticWallPair one_ne_zero
      (isBichromaticWallPair_iff.mpr ⟨hwall, hq₃c ▸ hq₁ne⟩)
  have hq₃R : q₃ ∈ R := isInversionClosed_iff.mp hclosed q₁ hq₁R hq₃_step
  intro q₂ hq₂
  obtain ⟨hq₂P, hq₂ne, hq₂min⟩ := mem_nearestEnemies_iff.mp hq₂
  have hdist_eq : dist r q₂ = dist r q₁ := le_antisymm (hq₂min q₁ hq₁P hq₁ne) (hq₁min q₂ hq₂P hq₂ne)
  have hq₃_lt_q₂ : dist r q₃ < dist r q₂ := hdist_eq ▸ hq₃_lt
  have hq₃_ne_q₂ : q₃ ≠ q₂ := fun h ↦ hq₂ne (h ▸ hq₃c)
  have hnum_pos : 0 < dist q₂ q₃ ^ 2 := sq_pos_of_pos (dist_pos.mpr hq₃_ne_q₂.symm)
  have hsq_lt : dist r q₃ ^ 2 < dist r q₂ ^ 2 := (dist_lt_dist_iff_sq r q₂ q₃).mp hq₃_lt_q₂
  have hden_pos : 0 < dist q₂ q₃ ^ 2 - (dist r q₃ ^ 2 - dist r q₂ ^ 2) := by linarith
  let t : ℝ := dist q₂ q₃ ^ 2 / (dist q₂ q₃ ^ 2 - (dist r q₃ ^ 2 - dist r q₂ ^ 2))
  have ht0 : 0 < t := div_pos hnum_pos hden_pos
  have ht1 : t < 1 := by
    rw [div_lt_one hden_pos]
    linarith
  let c_star : Point d := (1 - t) • q₂ + t • r
  have hc_eq : dist c_star q₂ = dist c_star q₃ := by
    rw [dist_eq_dist_iff_sq]
    have h0 := dist_sq_sub_dist_sq_combo q₂ r q₃ q₂ t
    rw [dist_self, zero_pow two_ne_zero, sub_zero] at h0
    have hden_ne : dist q₂ q₃ ^ 2 - (dist r q₃ ^ 2 - dist r q₂ ^ 2) ≠ 0 := ne_of_gt hden_pos
    have hcalc : (1 - t) * dist q₂ q₃ ^ 2 + t * (dist r q₃ ^ 2 - dist r q₂ ^ 2) = 0 := by
      simp only [t]
      field_simp [hden_ne]
      ring
    linarith
  have hq₂_step : q₂ ∈ inversionNeighbors P l q₃ 1 := by
    rw [mem_inversionNeighbors_iff one_ne_zero]
    refine ⟨mem_otherClassSubset_iff.mpr ⟨hq₂P, hq₃c ▸ hq₂ne⟩, c_star, hc_eq, fun x hxO hxq₂ ↦ ?_⟩
    obtain ⟨hxP, hxne⟩ := mem_otherClassSubset_iff.mp hxO
    rw [← hc_eq, dist_lt_dist_iff_sq]
    have h0 := dist_sq_sub_dist_sq_combo q₂ r x q₂ t
    rw [dist_self, zero_pow two_ne_zero, sub_zero] at h0
    have hqx : 0 < dist q₂ x ^ 2 := sq_pos_of_pos (dist_pos.mpr hxq₂.symm)
    have hx_ge : dist r q₂ ^ 2 ≤ dist r x ^ 2 :=
      (dist_le_dist_iff_sq r x q₂).mp (hq₂min x hxP (hq₃c ▸ hxne))
    nlinarith
  exact isInversionClosed_iff.mp hclosed q₃ hq₃R hq₂_step

private def IsGoodPoint (P : Finset (Point d)) (l : Point d → C) (R : Finset (Point d))
    (r : Point d) : Prop :=
  ∀ p ∈ nearestNeighbors P r, ∀ q ∈ nearestEnemies P l (l p) r, q ∈ R

private def IsBadPoint (P : Finset (Point d)) (l : Point d → C) (R : Finset (Point d))
    (r : Point d) : Prop :=
  ∀ p ∈ nearestNeighbors P r, ∀ q ∈ nearestEnemies P l (l p) r, q ∉ R

private theorem isOpen_forall_nearestEnemies (P : Finset (Point d)) (l : Point d → C)
    (Q : Point d → Prop) :
    IsOpen {r | ∀ p ∈ nearestNeighbors P r, ∀ q ∈ nearestEnemies P l (l p) r, Q q} := by
  classical
  rw [Metric.isOpen_iff]
  intro r hr
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := exists_ball_nearestNeighbors_subset P r
  have hδ_e : ∀ p ∈ nearestNeighbors P r, ∃ δ > 0,
      ∀ r' ∈ Metric.ball r δ, nearestEnemies P l (l p) r' ⊆ nearestEnemies P l (l p) r :=
    fun p _ ↦ exists_ball_nearestEnemies_subset P l (l p) r
  let N : Finset (Point d) := nearestNeighbors P r
  have hex : ∃ δ > 0, ∀ r' ∈ Metric.ball r δ,
      nearestNeighbors P r' ⊆ N ∧
        ∀ p ∈ N, nearestEnemies P l (l p) r' ⊆ nearestEnemies P l (l p) r := by
    by_cases hN : N.Nonempty
    · choose f hf_pos hf_sub using fun p : N ↦ hδ_e p.1 p.2
      obtain ⟨p_min, _, hp_min⟩ :=
        Finset.univ.exists_min_image f (Finset.univ_nonempty_iff.mpr hN.to_subtype)
      refine ⟨min δ₀ (f p_min), lt_min hδ₀_pos (hf_pos p_min), fun r' hr' ↦ ⟨?_, ?_⟩⟩
      · exact hδ₀ r' (Metric.ball_subset_ball (min_le_left _ _) hr')
      · intro p hp
        have hrad : min δ₀ (f p_min) ≤ f ⟨p, hp⟩ :=
          (min_le_right _ _).trans (hp_min ⟨p, hp⟩ (Finset.mem_univ _))
        exact hf_sub ⟨p, hp⟩ r' (Metric.ball_subset_ball hrad hr')
    · exact ⟨δ₀, hδ₀_pos, fun r' hr' ↦
        ⟨hδ₀ r' hr', fun p hp ↦ (hN ⟨p, hp⟩).elim⟩⟩
  obtain ⟨δ, hδ_pos, hδ⟩ := hex
  refine ⟨δ, hδ_pos, fun r' hr' p hp q hq ↦ ?_⟩
  have ⟨hN_sub, hE_sub⟩ := hδ r' hr'
  have hpN : p ∈ nearestNeighbors P r := hN_sub hp
  exact hr p hpN q (hE_sub p hpN hq)

private theorem isOpen_isGoodPoint (P : Finset (Point d)) (l : Point d → C)
    (R : Finset (Point d)) : IsOpen {r | IsGoodPoint P l R r} :=
  isOpen_forall_nearestEnemies P l (fun q ↦ q ∈ R)

private theorem isOpen_isBadPoint (P : Finset (Point d)) (l : Point d → C)
    (R : Finset (Point d)) : IsOpen {r | IsBadPoint P l R r} :=
  isOpen_forall_nearestEnemies P l (fun q ↦ q ∉ R)

/-- Clopen propagation on any convex open set `Ω ⊆ ℝ^d`: if `R` is inversion-closed,
`r₀, r₁ ∈ Ω`, `IsGoodPoint P l R r₀`, and `IsGoodPoint P l R r₁ ∨ IsBadPoint P l R r₁`, then
`IsGoodPoint P l R r₁`. -/
private theorem isGoodPoint_of_mem_openConvex {P : Finset (Point d)} {l : Point d → C}
    {R : Finset (Point d)} (hnm : NonMonochromatic P l) (hclosed : IsInversionClosed P l R)
    {Ω : Set (Point d)} (hΩ_conv : Convex ℝ Ω) (hΩ_open : IsOpen Ω)
    {r₀ r₁ : Point d} (hr₀Ω : r₀ ∈ Ω) (hr₁Ω : r₁ ∈ Ω)
    (hgood₀ : IsGoodPoint P l R r₀) (hdich₁ : IsGoodPoint P l R r₁ ∨ IsBadPoint P l R r₁) :
    IsGoodPoint P l R r₁ := by
  have hPne : P.Nonempty := by
    obtain ⟨x, hxP, _⟩ := nonMonochromatic_iff.mp hnm
    exact ⟨x, hxP⟩
  have hcov : Ω \ voronoiBadSet P ⊆ {r | IsGoodPoint P l R r} ∪ {r | IsBadPoint P l R r} := by
    intro r hr
    by_cases hbad : IsBadPoint P l R r
    · exact Or.inr hbad
    · left
      simp only [IsBadPoint] at hbad
      push Not at hbad
      obtain ⟨p₁, hp₁N, q₁, hq₁E, hq₁R⟩ := hbad
      intro p₂ hp₂N q₂ hq₂E
      by_cases hmono : ∀ x ∈ nearestNeighbors P r, l x = l p₁
      · have hr_reg : r ∈ openClassRegion P l (l p₁) :=
          (mem_openClassRegion_iff_forall_nearestNeighbors hPne).mpr hmono
        have hcol_eq : l p₂ = l p₁ := hmono p₂ hp₂N
        rw [hcol_eq] at hq₂E
        exact nearestEnemies_subset_of_mem_of_openClassRegion hclosed hr_reg hq₁E hq₁R hq₂E
      · push Not at hmono
        obtain ⟨b, hbN, hbcol⟩ := hmono
        have hcard2 : (nearestNeighbors P r).card ≤ 2 :=
          card_nearestNeighbors_le_two_of_notMem_voronoiBadSet hr.2
        have hp₁b_ne : p₁ ≠ b := fun h ↦ hbcol (congrArg l h.symm)
        have hpair_sub : ({p₁, b} : Finset (Point d)) ⊆ nearestNeighbors P r := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxb
          · exact hp₁N
          · exact (Finset.mem_singleton.mp hxb) ▸ hbN
        have hpair_eq : nearestNeighbors P r = {p₁, b} := by
          apply (Finset.eq_of_subset_of_card_le hpair_sub _).symm
          rw [Finset.card_pair hp₁b_ne]
          exact hcard2
        obtain ⟨hp₁P, hp₁min⟩ := mem_nearestNeighbors_iff.mp hp₁N
        obtain ⟨hbP, hbmin⟩ := mem_nearestNeighbors_iff.mp hbN
        have hd_eq : dist r p₁ = dist r b := le_antisymm (hp₁min b hbP) (hbmin p₁ hp₁P)
        have hstrict : ∀ x ∈ P, x ≠ p₁ → x ≠ b → dist r p₁ < dist r x := by
          intro x hxP hxp₁ hxb
          refine lt_of_le_of_ne (hp₁min x hxP) ?_
          intro heq
          have hxN : x ∈ nearestNeighbors P r :=
            mem_nearestNeighbors_iff.mpr ⟨hxP, fun z hz ↦ heq ▸ hp₁min z hz⟩
          rw [hpair_eq] at hxN
          rcases Finset.mem_insert.mp hxN with rfl | hx_eq
          · exact hxp₁ rfl
          · exact hxb (Finset.mem_singleton.mp hx_eq)
        have hwall : IsBichromaticWallPair P l p₁ b :=
          isBichromaticWallPair_iff.mpr
            ⟨isVoronoiWallPair_iff.mpr ⟨hp₁P, hbP, hp₁b_ne, r, hd_eq, hstrict⟩, Ne.symm hbcol⟩
        have hp₁_step : p₁ ∈ inversionNeighbors P l b 1 :=
          mem_inversionNeighbors_of_isBichromaticWallPair one_ne_zero hwall.symm
        have heq_enemy_p₁ : ∀ q ∈ nearestEnemies P l (l p₁) r, q = b := by
          intro q hq
          obtain ⟨hqP, hqne, hqmin⟩ := mem_nearestEnemies_iff.mp hq
          by_contra hqb
          have hqp₁ : q ≠ p₁ := fun h ↦ hqne (congrArg l h)
          linarith [hstrict q hqP hqp₁ hqb, hqmin b hbP hbcol]
        have heq_enemy_b : ∀ q ∈ nearestEnemies P l (l b) r, q = p₁ := by
          intro q hq
          obtain ⟨hqP, hqne, hqmin⟩ := mem_nearestEnemies_iff.mp hq
          by_contra hqp₁
          have hqb : q ≠ b := fun h ↦ hqne (congrArg l h)
          linarith [hstrict q hqP hqp₁ hqb, hqmin p₁ hp₁P (Ne.symm hbcol)]
        have hbR : b ∈ R := (heq_enemy_p₁ q₁ hq₁E) ▸ hq₁R
        have hp₁R : p₁ ∈ R := isInversionClosed_iff.mp hclosed b hbR hp₁_step
        rw [hpair_eq] at hp₂N
        rcases Finset.mem_insert.mp hp₂N with rfl | hp₂b
        · exact (heq_enemy_p₁ q₂ hq₂E) ▸ hbR
        · have hp₂_eq : p₂ = b := Finset.mem_singleton.mp hp₂b
          rw [hp₂_eq] at hq₂E
          exact (heq_enemy_b q₂ hq₂E) ▸ hp₁R
  by_contra hnotgood₁
  have hbad₁ : IsBadPoint P l R r₁ := hdich₁.resolve_left hnotgood₁
  obtain ⟨r₀', ⟨hr₀'Ω, hr₀'good⟩, hr₀'notBad⟩ :=
    exists_mem_sdiff_voronoiBadSet (hΩ_open.inter (isOpen_isGoodPoint P l R))
      ⟨r₀, hr₀Ω, hgood₀⟩
  obtain ⟨r₁', ⟨hr₁'Ω, hr₁'bad⟩, hr₁'notBad⟩ :=
    exists_mem_sdiff_voronoiBadSet (hΩ_open.inter (isOpen_isBadPoint P l R))
      ⟨r₁, hr₁Ω, hbad₁⟩
  have hpre : IsPreconnected (Ω \ voronoiBadSet P) :=
    isPreconnected_sdiff_voronoiBadSet hΩ_conv hΩ_open
  obtain ⟨w, _, hwgood, hwbad⟩ :=
    hpre _ _ (isOpen_isGoodPoint P l R) (isOpen_isBadPoint P l R) hcov
      ⟨r₀', ⟨hr₀'Ω, hr₀'notBad⟩, hr₀'good⟩ ⟨r₁', ⟨hr₁'Ω, hr₁'notBad⟩, hr₁'bad⟩
  obtain ⟨p, hpN⟩ := nearestNeighbors_nonempty hPne w
  obtain ⟨q, hqE⟩ := nearestEnemies_nonempty hnm (l p) w
  exact hwbad p hpN q hqE (hwgood p hpN q hqE)

/-- At a strict wall witness center `r` for a bichromatic wall `(a, b)`, `IsGoodPoint` and
`IsBadPoint` are completely characterized by membership of `a` and `b` in `R`. -/
private theorem strictWall_good_bad_iff {P : Finset (Point d)} {l : Point d → C}
    {R : Finset (Point d)} (hclosed : IsInversionClosed P l R)
    {a b r : Point d} (haP : a ∈ P) (hbP : b ∈ P) (hcol : l a ≠ l b)
    (hdist : dist r a = dist r b) (hstr : ∀ x ∈ P, x ≠ a → x ≠ b → dist r a < dist r x) :
    (IsGoodPoint P l R r ↔ a ∈ R ∧ b ∈ R) ∧
    (IsGoodPoint P l R r ∨ IsBadPoint P l R r) := by
  have hab : a ≠ b := fun h ↦ hcol (congrArg l h)
  have hwall : IsBichromaticWallPair P l a b :=
    isBichromaticWallPair_iff.mpr
      ⟨isVoronoiWallPair_iff.mpr ⟨haP, hbP, hab, r, hdist, hstr⟩, hcol⟩
  have hb_step : b ∈ inversionNeighbors P l a 1 :=
    mem_inversionNeighbors_of_isBichromaticWallPair one_ne_zero hwall
  have ha_step : a ∈ inversionNeighbors P l b 1 :=
    mem_inversionNeighbors_of_isBichromaticWallPair one_ne_zero hwall.symm
  have hN_eq : nearestNeighbors P r = {a, b} := by
    ext x
    rw [mem_nearestNeighbors_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hxP, hxmin⟩
      by_contra hne
      push Not at hne
      exact (hstr x hxP hne.1 hne.2).not_ge (hxmin a haP)
    · rintro (hxa | hxb)
      · rw [hxa]
        refine ⟨haP, fun y hyP ↦ ?_⟩
        by_cases hya : y = a
        · simp [hya]
        · by_cases hyb : y = b
          · simp [hyb, hdist]
          · exact (hstr y hyP hya hyb).le
      · rw [hxb]
        refine ⟨hbP, fun y hyP ↦ ?_⟩
        by_cases hya : y = a
        · simp [hya, hdist]
        · by_cases hyb : y = b
          · simp [hyb]
          · exact hdist ▸ (hstr y hyP hya hyb).le
  have hEa : nearestEnemies P l (l a) r = {b} := by
    ext x
    rw [mem_nearestEnemies_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨hxP, hxne, hxmin⟩
      by_contra hxb
      have hxa : x ≠ a := fun h ↦ hxne (congrArg l h)
      linarith [hstr x hxP hxa hxb, hxmin b hbP hcol.symm]
    · intro hxb
      rw [hxb]
      refine ⟨hbP, hcol.symm, fun y hyP hyne ↦ ?_⟩
      by_cases hyb : y = b
      · simp [hyb]
      · have hya : y ≠ a := fun h ↦ hyne (congrArg l h)
        exact hdist ▸ (hstr y hyP hya hyb).le
  have hEb : nearestEnemies P l (l b) r = {a} := by
    ext x
    rw [mem_nearestEnemies_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨hxP, hxne, hxmin⟩
      by_contra hxa
      have hxb : x ≠ b := fun h ↦ hxne (congrArg l h)
      linarith [hstr x hxP hxa hxb, hxmin a haP hcol]
    · intro hxa
      rw [hxa]
      refine ⟨haP, hcol, fun y hyP hyne ↦ ?_⟩
      by_cases hya : y = a
      · simp [hya]
      · have hyb : y ≠ b := fun h ↦ hyne (congrArg l h)
        exact (hstr y hyP hya hyb).le
  have hgood_iff : IsGoodPoint P l R r ↔ a ∈ R ∧ b ∈ R := by
    simp only [IsGoodPoint, hN_eq, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp,
      forall_eq, hEa, hEb, and_comm]
  have hbad_iff : IsBadPoint P l R r ↔ a ∉ R ∧ b ∉ R := by
    simp only [IsBadPoint, hN_eq, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp,
      forall_eq, hEa, hEb, and_comm]
  refine ⟨hgood_iff, ?_⟩
  rw [hgood_iff, hbad_iff]
  by_cases haR : a ∈ R
  · exact Or.inl ⟨haR, isInversionClosed_iff.mp hclosed a haR hb_step⟩
  · by_cases hbR : b ∈ R
    · exact (haR (isInversionClosed_iff.mp hclosed b hbR ha_step)).elim
    · exact Or.inr ⟨haR, hbR⟩

end ClopenPropagation

section PaperLemmasAndMainCompleteness

variable {d : ℕ} {C : Type*}

/-- Direct 2-step version of **Lemma 2** (`lemma:walls`) when two bichromatic walls share a
defining site (`w₁ = (a, b)`, `w₂ = (b, c)`): if an inversion-closed set `R` contains any of
`a, b, c`, it contains all three. -/
theorem lemma_walls_shared_site {P : Finset (Point d)} {l : Point d → C}
    {R : Finset (Point d)} (hclosed : IsInversionClosed P l R)
    {a b c : Point d} (hw₁ : IsBichromaticWallPair P l a b) (hw₂ : IsBichromaticWallPair P l b c)
    (hmem : a ∈ R ∨ b ∈ R ∨ c ∈ R) :
    a ∈ R ∧ b ∈ R ∧ c ∈ R := by
  have hc := isInversionClosed_iff.mp hclosed
  have hab : b ∈ inversionNeighbors P l a 1 :=
    mem_inversionNeighbors_of_isBichromaticWallPair one_ne_zero hw₁
  have hba : a ∈ inversionNeighbors P l b 1 :=
    mem_inversionNeighbors_of_isBichromaticWallPair one_ne_zero hw₁.symm
  have hbc : c ∈ inversionNeighbors P l b 1 :=
    mem_inversionNeighbors_of_isBichromaticWallPair one_ne_zero hw₂
  have hcb : b ∈ inversionNeighbors P l c 1 :=
    mem_inversionNeighbors_of_isBichromaticWallPair one_ne_zero hw₂.symm
  have hbR : b ∈ R := by
    rcases hmem with ha | hb | hc'
    · exact hc a ha hab
    · exact hb
    · exact hc c hc' hcb
  exact ⟨hc b hbR hba, hbR, hc b hbR hbc⟩

/-- **Lemma 2** (`lemma:walls`, `arXiv:2203.03567` `main.tex:332-341`):
Let `w₁` and `w₂` be two adjacent bichromatic walls of `(P, l)`. If an inversion-closed set `R`
contains one of the defining points of `w₁` or `w₂`, then `R` contains all defining points of
both walls (proved unconditionally in every dimension `d : ℕ`, including cospherical 4-site
adjacencies via local clopen propagation in `Metric.ball r 1`). -/
theorem lemma_walls {P : Finset (Point d)} {l : Point d → C}
    {R : Finset (Point d)} (hclosed : IsInversionClosed P l R)
    {w₁ w₂ : Point d × Point d} (hadj : BichromaticWallsAdjacent P l w₁ w₂)
    (hmem : w₁.1 ∈ R ∨ w₁.2 ∈ R ∨ w₂.1 ∈ R ∨ w₂.2 ∈ R) :
    w₁.1 ∈ R ∧ w₁.2 ∈ R ∧ w₂.1 ∈ R ∧ w₂.2 ∈ R := by
  obtain ⟨hw₁, hw₂, hadj_walls⟩ := bichromaticWallsAdjacent_iff.mp hadj
  obtain ⟨r, hr1, hr2⟩ := wallsAdjacent_iff.mp hadj_walls
  obtain ⟨⟨ha1P, hb1P, _, q₁, hq1dist, hq1str⟩, hcol1⟩ :=
    isBichromaticWallPair_iff.mp hw₁ |>.imp isVoronoiWallPair_iff.mp id
  obtain ⟨⟨ha2P, hb2P, _, q₂, hq2dist, hq2str⟩, hcol2⟩ :=
    isBichromaticWallPair_iff.mp hw₂ |>.imp isVoronoiWallPair_iff.mp id
  have hnm : NonMonochromatic P l := nonMonochromatic_iff.mpr ⟨w₁.1, ha1P, w₁.2, hb1P, hcol1⟩
  have ⟨hr1dist, hr1min⟩ := (mem_voronoiWall_iff ha1P hb1P).mp hr1
  have ⟨hr2dist, hr2min⟩ := (mem_voronoiWall_iff ha2P hb2P).mp hr2
  have hstrict_near : ∀ (a b q : Point d), a ∈ P → b ∈ P →
      dist r a = dist r b → (∀ x ∈ P, dist r a ≤ dist r x) →
      dist q a = dist q b → (∀ x ∈ P, x ≠ a → x ≠ b → dist q a < dist q x) →
      ∃ r' ∈ Metric.ball r 1,
        dist r' a = dist r' b ∧ ∀ x ∈ P, x ≠ a → x ≠ b → dist r' a < dist r' x := by
    intro a b q _ _ hrdist' hrmin' hqdist' hqstr'
    let t : ℝ := 1 / (2 * (dist r q + 1))
    have ht0 : 0 < t := by positivity [dist_nonneg (x := r) (y := q)]
    have ht1 : t < 1 := by
      rw [div_lt_one (by positivity [dist_nonneg (x := r) (y := q)])]
      linarith [dist_nonneg (x := r) (y := q)]
    let r' : Point d := (1 - t) • r + t • q
    refine ⟨r', ?_, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm]
      have hsub : r' - r = t • (q - r) := by simp only [r']; module
      rw [hsub, norm_smul, Real.norm_of_nonneg ht0.le, ← dist_eq_norm, dist_comm q r]
      have hden : 0 < 2 * (dist r q + 1) := by positivity [dist_nonneg (x := r) (y := q)]
      calc
        t * dist r q = dist r q / (2 * (dist r q + 1)) := by simp only [t]; ring
        _ < 1 := by rw [div_lt_one hden]; linarith [dist_nonneg (x := r) (y := q)]
    · rw [dist_eq_dist_iff_sq]
      have h0 := dist_sq_sub_dist_sq_combo r q b a t
      rw [hrdist', hqdist'] at h0
      linarith
    · intro x hxP hxa hxb
      rw [dist_lt_dist_iff_sq]
      have h0 := dist_sq_sub_dist_sq_combo r q x a t
      have h1 : dist r a ^ 2 ≤ dist r x ^ 2 := (dist_le_dist_iff_sq r x a).mp (hrmin' x hxP)
      have h2 : dist q a ^ 2 < dist q x ^ 2 :=
        (dist_lt_dist_iff_sq q x a).mp (hqstr' x hxP hxa hxb)
      nlinarith
  obtain ⟨r₁, hr₁_ball, hr₁dist, hr₁str⟩ :=
    hstrict_near w₁.1 w₁.2 q₁ ha1P hb1P hr1dist hr1min hq1dist hq1str
  obtain ⟨r₂, hr₂_ball, hr₂dist, hr₂str⟩ :=
    hstrict_near w₂.1 w₂.2 q₂ ha2P hb2P hr2dist hr2min hq2dist hq2str
  have ⟨hiff₁, hdich₁⟩ := strictWall_good_bad_iff hclosed ha1P hb1P hcol1 hr₁dist hr₁str
  have ⟨hiff₂, hdich₂⟩ := strictWall_good_bad_iff hclosed ha2P hb2P hcol2 hr₂dist hr₂str
  have hc := isInversionClosed_iff.mp hclosed
  have hstep12 : w₁.2 ∈ inversionNeighbors P l w₁.1 1 :=
    mem_inversionNeighbors_of_isBichromaticWallPair one_ne_zero hw₁
  have hstep21 : w₁.1 ∈ inversionNeighbors P l w₁.2 1 :=
    mem_inversionNeighbors_of_isBichromaticWallPair one_ne_zero hw₁.symm
  have hstep34 : w₂.2 ∈ inversionNeighbors P l w₂.1 1 :=
    mem_inversionNeighbors_of_isBichromaticWallPair one_ne_zero hw₂
  have hstep43 : w₂.1 ∈ inversionNeighbors P l w₂.2 1 :=
    mem_inversionNeighbors_of_isBichromaticWallPair one_ne_zero hw₂.symm
  have hpair1_or_pair2 : (w₁.1 ∈ R ∧ w₁.2 ∈ R) ∨ (w₂.1 ∈ R ∧ w₂.2 ∈ R) := by
    rcases hmem with h1 | h2 | h3 | h4
    · exact Or.inl ⟨h1, hc _ h1 hstep12⟩
    · exact Or.inl ⟨hc _ h2 hstep21, h2⟩
    · exact Or.inr ⟨h3, hc _ h3 hstep34⟩
    · exact Or.inr ⟨hc _ h4 hstep43, h4⟩
  rcases hpair1_or_pair2 with hpair1 | hpair2
  · have hgood1 : IsGoodPoint P l R r₁ := hiff₁.mpr hpair1
    have hgood2 : IsGoodPoint P l R r₂ :=
      isGoodPoint_of_mem_openConvex hnm hclosed (convex_ball r 1) Metric.isOpen_ball
        hr₁_ball hr₂_ball hgood1 hdich₂
    have hpair2 := hiff₂.mp hgood2
    exact ⟨hpair1.1, hpair1.2, hpair2.1, hpair2.2⟩
  · have hgood2 : IsGoodPoint P l R r₂ := hiff₂.mpr hpair2
    have hgood1 : IsGoodPoint P l R r₁ :=
      isGoodPoint_of_mem_openConvex hnm hclosed (convex_ball r 1) Metric.isOpen_ball
        hr₂_ball hr₁_ball hgood2 hdich₁
    have hpair1 := hiff₁.mp hgood1
    exact ⟨hpair1.1, hpair1.2, hpair2.1, hpair2.2⟩

/-- Corollary of **Lemma 2** specialized directly to Algorithm 2 (`borderSearch P l s`). -/
theorem lemma_walls_borderSearch {P : Finset (Point d)} {l : Point d → C} {s : Point d}
    {w₁ w₂ : Point d × Point d} (hadj : BichromaticWallsAdjacent P l w₁ w₂)
    (hmem : w₁.1 ∈ borderSearch P l s ∨ w₁.2 ∈ borderSearch P l s ∨
      w₂.1 ∈ borderSearch P l s ∨ w₂.2 ∈ borderSearch P l s) :
    w₁.1 ∈ borderSearch P l s ∧ w₁.2 ∈ borderSearch P l s ∧
      w₂.1 ∈ borderSearch P l s ∧ w₂.2 ∈ borderSearch P l s :=
  lemma_walls (isInversionClosed_borderSearch P l s) hadj hmem

/-- **Lemma 3** (`lemma:boundary`, `arXiv:2203.03567` `main.tex:353-358`):
Let `w₁` and `w₂` belong to the same class boundary of `(P, l)`. If an inversion-closed set `R`
contains a defining point of `w₁` (and `w₁` is a bichromatic wall), then `R` contains both
defining points of `w₂`. -/
theorem lemma_boundary {P : Finset (Point d)} {l : Point d → C}
    {R : Finset (Point d)} (hclosed : IsInversionClosed P l R)
    {w₁ w₂ : Point d × Point d} (hw₁ : IsBichromaticWallPair P l w₁.1 w₁.2)
    (hsame : SameClassBoundary P l w₁ w₂)
    (hmem : w₁.1 ∈ R ∨ w₁.2 ∈ R) :
    w₂.1 ∈ R ∧ w₂.2 ∈ R := by
  have hc := isInversionClosed_iff.mp hclosed
  have hboth₁ : w₁.1 ∈ R ∧ w₁.2 ∈ R := by
    rcases hmem with h1 | h2
    · exact ⟨h1, hc _ h1 (mem_inversionNeighbors_of_isBichromaticWallPair one_ne_zero hw₁)⟩
    · exact ⟨hc _ h2 (mem_inversionNeighbors_of_isBichromaticWallPair one_ne_zero hw₁.symm), h2⟩
  rw [sameClassBoundary_iff] at hsame
  induction hsame with
  | refl => exact hboth₁
  | tail _ hadj ih =>
    have h4 := lemma_walls hclosed hadj (Or.inl ih.1)
    exact ⟨h4.2.2.1, h4.2.2.2⟩

/-- Corollary of **Lemma 3** specialized directly to Algorithm 2 (`borderSearch P l s`). -/
theorem lemma_boundary_borderSearch {P : Finset (Point d)} {l : Point d → C} {s : Point d}
    {w₁ w₂ : Point d × Point d} (hw₁ : IsBichromaticWallPair P l w₁.1 w₁.2)
    (hsame : SameClassBoundary P l w₁ w₂)
    (hmem : w₁.1 ∈ borderSearch P l s ∨ w₁.2 ∈ borderSearch P l s) :
    w₂.1 ∈ borderSearch P l s ∧ w₂.2 ∈ borderSearch P l s :=
  lemma_boundary (isInversionClosed_borderSearch P l s) hw₁ hsame hmem

/-- **Lemma 4** (`lemma:boundary-jump`, `arXiv:2203.03567` `main.tex:361-411`):
Let `w_A` and `w_B` be bichromatic walls of two (possibly disconnected) class boundaries
`𝒜` and `ℬ` of `(P, l)`, with strict wall points `x₀` on `w_A` and `x₁` on `w_B`, and suppose
there exists a continuous path `γ : Path x₀ x₁` in `ℝ^d` whose interior lies completely within a
single open class region `openClassRegion P l c`. If an inversion-closed set `R` contains the
defining points of `w_A`, then `R` contains all defining points of every wall `w'` in `ℬ`. -/
theorem lemma_boundary_jump {P : Finset (Point d)} {l : Point d → C}
    {R : Finset (Point d)} (hclosed : IsInversionClosed P l R)
    {c : C} {wA wB : Point d × Point d}
    (hwA : IsBichromaticWallPair P l wA.1 wA.2) (hwB : IsBichromaticWallPair P l wB.1 wB.2)
    {x₀ x₁ : Point d}
    (hx₀_eq : dist x₀ wA.1 = dist x₀ wA.2)
    (hx₀_str : ∀ x ∈ P, x ≠ wA.1 → x ≠ wA.2 → dist x₀ wA.1 < dist x₀ x)
    (hx₁_eq : dist x₁ wB.1 = dist x₁ wB.2)
    (hx₁_str : ∀ x ∈ P, x ≠ wB.1 → x ≠ wB.2 → dist x₁ wB.1 < dist x₁ x)
    (γ : Path x₀ x₁)
    (hγ_reg : ∀ t : unitInterval, 0 < (t : ℝ) → (t : ℝ) < 1 → γ t ∈ openClassRegion P l c)
    (hA_sel : wA.1 ∈ R ∧ wA.2 ∈ R) :
    ∀ w' : Point d × Point d, SameClassBoundary P l wB w' → w'.1 ∈ R ∧ w'.2 ∈ R := by
  obtain ⟨⟨haAP, hbAP, _, _⟩, hcolA⟩ :=
    isBichromaticWallPair_iff.mp hwA |>.imp isVoronoiWallPair_iff.mp id
  obtain ⟨⟨haBP, hbBP, _, _⟩, hcolB⟩ :=
    isBichromaticWallPair_iff.mp hwB |>.imp isVoronoiWallPair_iff.mp id
  have hnm : NonMonochromatic P l := nonMonochromatic_iff.mpr ⟨wA.1, haAP, wA.2, hbAP, hcolA⟩
  have hPne : P.Nonempty := ⟨wA.1, haAP⟩
  -- Open subsets of `unitInterval` where `nearestEnemies P l c (γ t)` lies in / misses `R`.
  let U_good : Set unitInterval := {t | ∀ q ∈ nearestEnemies P l c (γ t), q ∈ R}
  let U_bad : Set unitInterval := {t | ∀ q ∈ nearestEnemies P l c (γ t), q ∉ R}
  have hopen_pred : ∀ Q : Point d → Prop,
      IsOpen {r : Point d | ∀ q ∈ nearestEnemies P l c r, Q q} := by
    intro Q
    rw [Metric.isOpen_iff]
    intro r hr
    obtain ⟨δ, hδpos, hδ⟩ := exists_ball_nearestEnemies_subset P l c r
    exact ⟨δ, hδpos, fun r' hr' q hq ↦ hr q (hδ r' hr' hq)⟩
  have hUgood_open : IsOpen U_good := (hopen_pred (· ∈ R)).preimage γ.continuous
  have hUbad_open : IsOpen U_bad := (hopen_pred (· ∉ R)).preimage γ.continuous
  -- One of `wA.1, wA.2` must have class `c` since `γ(t) ∈ openClassRegion P l c` for small `t > 0`.
  have hx₀_has_c : l wA.1 = c ∨ l wA.2 = c := by
    by_contra hneither
    push Not at hneither
    obtain ⟨δ, hδpos, hδ⟩ := exists_ball_nearestNeighbors_subset P x₀
    have hcont0 : ContinuousAt γ 0 := γ.continuous.continuousAt
    rw [Metric.continuousAt_iff] at hcont0
    obtain ⟨ε, hεpos, hε⟩ := hcont0 δ hδpos
    let t_val : ℝ := min (ε / 2) (1 / 2)
    have ht_pos : 0 < t_val := lt_min (by linarith) (by norm_num)
    have ht_lt1 : t_val < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    let t : unitInterval := ⟨t_val, ht_pos.le, ht_lt1.le⟩
    have ht_dist : dist t 0 < ε := by
      change |t_val - 0| < ε
      rw [sub_zero, abs_of_pos ht_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hγt_ball : γ t ∈ Metric.ball x₀ δ := by
      rw [Metric.mem_ball]
      have h := hε ht_dist
      rwa [γ.source] at h
    have hreg := hγ_reg t ht_pos ht_lt1
    have hall_c := (mem_openClassRegion_iff_forall_nearestNeighbors hPne).mp hreg
    obtain ⟨p, hpN⟩ := nearestNeighbors_nonempty hPne (γ t)
    have hpN0 : p ∈ nearestNeighbors P x₀ := hδ (γ t) hγt_ball hpN
    obtain ⟨hpP, hpmin⟩ := mem_nearestNeighbors_iff.mp hpN0
    have hpc : l p = c := hall_c p hpN
    by_cases hp1 : p = wA.1
    · exact hneither.1 (hp1 ▸ hpc)
    · by_cases hp2 : p = wA.2
      · exact hneither.2 (hp2 ▸ hpc)
      · exact (hx₀_str p hpP hp1 hp2).not_ge (hpmin wA.1 haAP)
  have hx₁_has_c : l wB.1 = c ∨ l wB.2 = c := by
    by_contra hneither
    push Not at hneither
    obtain ⟨δ, hδpos, hδ⟩ := exists_ball_nearestNeighbors_subset P x₁
    have hcont1 : ContinuousAt γ 1 := γ.continuous.continuousAt
    rw [Metric.continuousAt_iff] at hcont1
    obtain ⟨ε, hεpos, hε⟩ := hcont1 δ hδpos
    let s_val : ℝ := min (ε / 2) (1 / 2)
    have hs_pos : 0 < s_val := lt_min (by linarith) (by norm_num)
    have hs_lt1 : s_val < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    let t : unitInterval := ⟨1 - s_val, by linarith, by linarith⟩
    have ht_dist : dist t 1 < ε := by
      change |(1 - s_val) - 1| < ε
      rw [show (1 - s_val) - 1 = -s_val by ring, abs_neg, abs_of_pos hs_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hγt_ball : γ t ∈ Metric.ball x₁ δ := by
      rw [Metric.mem_ball]
      have h := hε ht_dist
      rwa [γ.target] at h
    have ht_gt0 : 0 < (t : ℝ) := by change 0 < 1 - s_val; linarith
    have ht_lt1' : (t : ℝ) < 1 := by change 1 - s_val < 1; linarith
    have hreg := hγ_reg t ht_gt0 ht_lt1'
    have hall_c := (mem_openClassRegion_iff_forall_nearestNeighbors hPne).mp hreg
    obtain ⟨p, hpN⟩ := nearestNeighbors_nonempty hPne (γ t)
    have hpN1 : p ∈ nearestNeighbors P x₁ := hδ (γ t) hγt_ball hpN
    obtain ⟨hpP, hpmin⟩ := mem_nearestNeighbors_iff.mp hpN1
    have hpc : l p = c := hall_c p hpN
    by_cases hp1 : p = wB.1
    · exact hneither.1 (hp1 ▸ hpc)
    · by_cases hp2 : p = wB.2
      · exact hneither.2 (hp2 ▸ hpc)
      · exact (hx₁_str p hpP hp1 hp2).not_ge (hpmin wB.1 haBP)
  have h0_good : (0 : unitInterval) ∈ U_good := by
    intro q hq
    rw [γ.source] at hq
    obtain ⟨hqP, hqne, hqmin⟩ := mem_nearestEnemies_iff.mp hq
    by_cases hq1 : q = wA.1
    · exact hq1 ▸ hA_sel.1
    · by_cases hq2 : q = wA.2
      · exact hq2 ▸ hA_sel.2
      · exfalso
        have hlt := hx₀_str q hqP hq1 hq2
        rcases hx₀_has_c with hc1 | hc2
        · linarith [hqmin wA.2 hbAP (hc1 ▸ hcolA.symm)]
        · linarith [hqmin wA.1 haAP (hc2 ▸ hcolA)]
  let I_open : Set unitInterval := {t | 0 < (t : ℝ) ∧ (t : ℝ) < 1}
  have hI_cov : I_open ⊆ U_good ∪ U_bad := by
    intro t ht
    by_cases hbad : t ∈ U_bad
    · exact Or.inr hbad
    · left
      simp only [U_bad, Set.mem_ofPred_eq] at hbad
      push Not at hbad
      obtain ⟨q₁, hq₁, hq₁R⟩ := hbad
      exact nearestEnemies_subset_of_mem_of_openClassRegion hclosed (hγ_reg t ht.1 ht.2) hq₁ hq₁R
  have hI_pre : IsPreconnected I_open := by
    have himg : I_open = (fun x : Set.Ioo (0 : ℝ) 1 ↦
        (⟨x.1, x.2.1.le, x.2.2.le⟩ : unitInterval)) '' Set.univ := by
      ext t
      simp only [I_open, Set.mem_ofPred_eq, Set.mem_image, Set.mem_univ, true_and]
      constructor
      · intro ⟨h0, h1⟩
        exact ⟨⟨t.1, h0, h1⟩, rfl⟩
      · rintro ⟨⟨x, h0, h1⟩, rfl⟩
        exact ⟨h0, h1⟩
    rw [himg]
    have hcont_emb : Continuous (fun x : Set.Ioo (0 : ℝ) 1 ↦
        (⟨x.1, x.2.1.le, x.2.2.le⟩ : unitInterval)) :=
      Continuous.subtype_mk continuous_subtype_val _
    have _ : PreconnectedSpace (Set.Ioo (0 : ℝ) 1) :=
      isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
    exact isPreconnected_univ.image _ hcont_emb.continuousOn
  have hI_good_ne : (I_open ∩ U_good).Nonempty := by
    rw [Metric.isOpen_iff] at hUgood_open
    obtain ⟨ε, hεpos, hε⟩ := hUgood_open 0 h0_good
    let t_val : ℝ := min (ε / 2) (1 / 2)
    have ht_pos : 0 < t_val := lt_min (by linarith) (by norm_num)
    have ht_lt1 : t_val < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    let t : unitInterval := ⟨t_val, ht_pos.le, ht_lt1.le⟩
    refine ⟨t, ⟨ht_pos, ht_lt1⟩, hε ?_⟩
    rw [Metric.mem_ball]
    change |t_val - 0| < ε
    rw [sub_zero, abs_of_pos ht_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hI_sub_good : I_open ⊆ U_good := by
    intro t ht
    by_contra hnot
    have ht_bad : t ∈ U_bad := (hI_cov ht).resolve_left hnot
    obtain ⟨u, _, hugood, hubad⟩ := hI_pre U_good U_bad hUgood_open hUbad_open hI_cov
      hI_good_ne ⟨t, ht, ht_bad⟩
    obtain ⟨q, hq⟩ := nearestEnemies_nonempty hnm c (γ u)
    exact hubad q hq (hugood q hq)
  have hwB_hit : wB.1 ∈ R ∨ wB.2 ∈ R := by
    obtain ⟨δ, hδpos, hδ⟩ := exists_ball_nearestEnemies_subset P l c x₁
    have hcont1 : ContinuousAt γ 1 := γ.continuous.continuousAt
    rw [Metric.continuousAt_iff] at hcont1
    obtain ⟨ε, hεpos, hε⟩ := hcont1 δ hδpos
    let s_val : ℝ := min (ε / 2) (1 / 2)
    have hs_pos : 0 < s_val := lt_min (by linarith) (by norm_num)
    have hs_lt1 : s_val < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    let t : unitInterval := ⟨1 - s_val, by linarith, by linarith⟩
    have ht_open : t ∈ I_open :=
      ⟨by change 0 < 1 - s_val; linarith, by change 1 - s_val < 1; linarith⟩
    have ht_dist : dist t 1 < ε := by
      change |(1 - s_val) - 1| < ε
      rw [show (1 - s_val) - 1 = -s_val by ring, abs_neg, abs_of_pos hs_pos]
      exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hγt_ball : γ t ∈ Metric.ball x₁ δ := by
      rw [Metric.mem_ball]
      have h := hε ht_dist
      rwa [γ.target] at h
    obtain ⟨q, hq_t⟩ := nearestEnemies_nonempty hnm c (γ t)
    have hqR : q ∈ R := hI_sub_good ht_open q hq_t
    have hq_x₁ : q ∈ nearestEnemies P l c x₁ := hδ (γ t) hγt_ball hq_t
    obtain ⟨hqP, hqne, hqmin⟩ := mem_nearestEnemies_iff.mp hq_x₁
    by_cases hq1 : q = wB.1
    · exact Or.inl (hq1 ▸ hqR)
    · by_cases hq2 : q = wB.2
      · exact Or.inr (hq2 ▸ hqR)
      · exfalso
        have hlt := hx₁_str q hqP hq1 hq2
        rcases hx₁_has_c with hc1 | hc2
        · linarith [hqmin wB.2 hbBP (hc1 ▸ hcolB.symm)]
        · linarith [hqmin wB.1 haBP (hc2 ▸ hcolB)]
  intro w' hsame
  exact lemma_boundary hclosed hwB hsame hwB_hit

/-- Corollary of **Lemma 4** specialized directly to Algorithm 2 (`borderSearch P l s`). -/
theorem lemma_boundary_jump_borderSearch {P : Finset (Point d)} {l : Point d → C} {s : Point d}
    {c : C} {wA wB : Point d × Point d}
    (hwA : IsBichromaticWallPair P l wA.1 wA.2) (hwB : IsBichromaticWallPair P l wB.1 wB.2)
    {x₀ x₁ : Point d}
    (hx₀_eq : dist x₀ wA.1 = dist x₀ wA.2)
    (hx₀_str : ∀ x ∈ P, x ≠ wA.1 → x ≠ wA.2 → dist x₀ wA.1 < dist x₀ x)
    (hx₁_eq : dist x₁ wB.1 = dist x₁ wB.2)
    (hx₁_str : ∀ x ∈ P, x ≠ wB.1 → x ≠ wB.2 → dist x₁ wB.1 < dist x₁ x)
    (γ : Path x₀ x₁)
    (hγ_reg : ∀ t : unitInterval, 0 < (t : ℝ) → (t : ℝ) < 1 → γ t ∈ openClassRegion P l c)
    (hA_sel : wA.1 ∈ borderSearch P l s ∧ wA.2 ∈ borderSearch P l s) :
    ∀ w' : Point d × Point d, SameClassBoundary P l wB w' →
      w'.1 ∈ borderSearch P l s ∧ w'.2 ∈ borderSearch P l s :=
  lemma_boundary_jump (isInversionClosed_borderSearch P l s) hwA hwB hx₀_eq hx₀_str
    hx₁_eq hx₁_str γ hγ_reg hA_sel

/-- **Global Completeness Engine**: any nonempty inversion-closed subset `R ⊆ borderPoints P l`
equals the entire set `borderPoints P l`. -/
theorem inversionClosed_eq_borderPoints {P : Finset (Point d)} {l : Point d → C}
    {R : Finset (Point d)} (hclosed : IsInversionClosed P l R)
    (hsub : R ⊆ borderPoints P l) (hne : R.Nonempty) :
    R = borderPoints P l := by
  apply Finset.Subset.antisymm hsub
  obtain ⟨a, haR⟩ := hne
  have haK : IsBorderPoint P l a := mem_borderPoints_iff.mp (hsub haR)
  obtain ⟨a', hwa⟩ := isBorderPoint_iff.mp haK
  obtain ⟨⟨haP, ha'P, _, r₀, hr₀dist, hr₀str⟩, hcola⟩ :=
    isBichromaticWallPair_iff.mp hwa |>.imp isVoronoiWallPair_iff.mp id
  have hnm : NonMonochromatic P l := nonMonochromatic_iff.mpr ⟨a, haP, a', ha'P, hcola⟩
  have ha'R : a' ∈ R :=
    isInversionClosed_iff.mp hclosed a haR
      (mem_inversionNeighbors_of_isBichromaticWallPair one_ne_zero hwa)
  have ⟨hiff₀, _⟩ := strictWall_good_bad_iff hclosed haP ha'P hcola hr₀dist hr₀str
  have hgood₀ : IsGoodPoint P l R r₀ := hiff₀.mpr ⟨haR, ha'R⟩
  intro b hbK
  obtain ⟨b', hwb⟩ := isBorderPoint_iff.mp (mem_borderPoints_iff.mp hbK)
  obtain ⟨⟨hbP, hb'P, _, r₁, hr₁dist, hr₁str⟩, hcolb⟩ :=
    isBichromaticWallPair_iff.mp hwb |>.imp isVoronoiWallPair_iff.mp id
  have ⟨hiff₁, hdich₁⟩ := strictWall_good_bad_iff hclosed hbP hb'P hcolb hr₁dist hr₁str
  have hgood₁ : IsGoodPoint P l R r₁ :=
    isGoodPoint_of_mem_openConvex hnm hclosed convex_univ isOpen_univ
      (Set.mem_univ r₀) (Set.mem_univ r₁) hgood₀ hdich₁
  exact (hiff₁.mp hgood₁).1

/-- **Theorem 1 (Correctness & Completeness)** (`thm:main`, `arXiv:2203.03567` `main.tex:414-423`):
For every Euclidean dimension `d : ℕ`, every finite labeled training set `(P, l)`, and every
arbitrary seed point `s ∈ P`, Algorithm 2 (`borderSearch P l s`) selects the exact set of border
points `borderPoints P l` of `P`. -/
theorem thm_main_correctness {P : Finset (Point d)} {l : Point d → C}
    {s : Point d} (hsP : s ∈ P) :
    borderSearch P l s = borderPoints P l := by
  by_cases hnm : NonMonochromatic P l
  · obtain ⟨q, hq⟩ := inversionNeighbors_nonempty hnm s one_ne_zero
    have hne : (borderSearch P l s).Nonempty :=
      ⟨q, inversionNeighbors_seed_subset_borderSearch P l s hq⟩
    exact inversionClosed_eq_borderPoints
      (isInversionClosed_borderSearch P l s)
      (borderSearch_subset_borderPoints hsP)
      hne
  · have hno_other : ∀ x ∈ P, ∀ y ∈ P, l x = l y := by
      intro x hx y hy
      by_contra hne
      exact hnm (nonMonochromatic_iff.mpr ⟨x, hx, y, hy, hne⟩)
    have hK_empty : borderPoints P l = ∅ := by
      ext x
      simp only [mem_borderPoints_iff, Finset.notMem_empty, iff_false]
      intro h
      obtain ⟨y, hw⟩ := isBorderPoint_iff.mp h
      obtain ⟨⟨hxP, hyP, _, _⟩, hcol⟩ :=
        isBichromaticWallPair_iff.mp hw |>.imp isVoronoiWallPair_iff.mp id
      exact hcol (hno_other x hxP y hyP)
    rw [hK_empty]
    exact Finset.subset_empty.mp (hK_empty ▸ borderSearch_subset_borderPoints hsP)

/-- **Correctness & Completeness of Algorithm 1** (`alg:all-border-eppstein`, `main.tex:197-214`):
For any non-monochromatic training set `(P, l)` and any Euclidean MST `T` of `P`, Eppstein's
algorithm initialized with the endpoints of all bichromatic MST edges returns `borderPoints P l`. -/
theorem eppsteinBorderSearch_eq_borderPoints {P : Finset (Point d)} {l : Point d → C}
    {T : SimpleGraph P} (hMST : IsEuclideanMST P T) (hnm : NonMonochromatic P l) :
    eppsteinBorderSearch P l (mstBichromaticEndpoints P l T) = borderPoints P l := by
  let R₀ : Finset (Point d) := mstBichromaticEndpoints P l T
  have hR₀K : R₀ ⊆ borderPoints P l := mstBichromaticEndpoints_subset_borderPoints hMST
  have hR₀P : R₀ ⊆ P := hR₀K.trans borderPoints_subset
  have hsub : eppsteinBorderSearch P l R₀ ⊆ borderPoints P l := by
    intro q hq
    obtain ⟨a, haR₀, haq⟩ := (mem_eppsteinBorderSearch_iff hR₀P).mp hq
    clear hq
    have haK : a ∈ borderPoints P l := hR₀K haR₀
    rw [inversionReachable_iff] at haq
    induction haq with
    | refl => exact haK
    | tail _ hstep ih =>
      exact mem_borderPoints_iff.mpr
        (lemma_seed (borderPoints_subset ih) one_ne_zero (inversionStep_iff.mp hstep))
  obtain ⟨a, haR₀⟩ := mstBichromaticEndpoints_nonempty hMST hnm
  have hne : (eppsteinBorderSearch P l R₀).Nonempty :=
    ⟨a, (mem_eppsteinBorderSearch_iff hR₀P).mpr
      ⟨a, haR₀, inversionReachable_iff.mpr Relation.ReflTransGen.refl⟩⟩
  exact inversionClosed_eq_borderPoints
    (isInversionClosed_eppsteinBorderSearch hR₀P) hsub hne

end PaperLemmasAndMainCompleteness

end Papers.arxiv_2203_03567
