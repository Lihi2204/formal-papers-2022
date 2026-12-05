module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Herbert Edelsbrunner, Alexey Garber,
   Mohadese Ghafari, Teresa Heiss, Morteza Saghafian, Mathijs Wintraecken, "Brillouin Zones of
   Integer Lattices and Their Perturbations", arXiv:2204.01077,
   https://arxiv.org/abs/2204.01077, DOI: https://doi.org/10.1137/22m1489071. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.Homotopy.Equiv
public import Papers.arxiv_2204_01077.PointSets

/-!
# Brillouin Zones, Radial Crossings, and Thickened Sphere (`arXiv:2204.01077`, §2.2)

Definitions of higher-order Brillouin zones `brillouinZone`, cumulative domains `brillouinDom`,
radial bisector crossings `rayCrossing`, continuous radial boundary `domRayRadius`, and the
Thickened Sphere Lemma `thickened_sphere`.

## Main declarations

- `brillouinZone`, `brillouinDom`, `rayCrossing`, `domRayRadius`, `continuousOn_domRayRadius`,
  `existsUnique_mem_frontier_brillouinDom`, `mem_brillouinZone_smul_iff`,
  `brillouinZoneHomotopyEquivSphere`, `thickened_sphere`

## Source correspondence

- `Brillouin_20240318.tex`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped ENNReal Nat NNReal Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2204_01077

/-! ### Section 2.2: Brillouin Zones, Domains, Radial Crossings, and Thickened Sphere -/

section BrillouinZones

variable {d : ℕ}

/-- The $k$-th Brillouin zone $\mathrm{Zone}_k(a_0, A)$ of $a_0$ relative to $A$. -/
def brillouinZone (k : ℕ) (a₀ : EuclideanSpace ℝ (Fin d))
    (A : Set (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | (∀ S : Finset (EuclideanSpace ℝ (Fin d)),
          (S : Set (EuclideanSpace ℝ (Fin d))) ⊆ {a ∈ A \ {a₀} | dist x a < dist x a₀} →
          S.card ≤ k - 1) ∧
       (∃ S : Finset (EuclideanSpace ℝ (Fin d)),
          (S : Set (EuclideanSpace ℝ (Fin d))) ⊆ {b ∈ A \ {a₀} | dist x b ≤ dist x a₀} ∧
          k - 1 ≤ S.card)}

lemma brillouinZone_def (k : ℕ) (a₀ : EuclideanSpace ℝ (Fin d))
    (A : Set (EuclideanSpace ℝ (Fin d))) :
    brillouinZone k a₀ A =
      {x | (∀ S : Finset (EuclideanSpace ℝ (Fin d)),
              (S : Set (EuclideanSpace ℝ (Fin d))) ⊆ {a ∈ A \ {a₀} | dist x a < dist x a₀} →
              S.card ≤ k - 1) ∧
           (∃ S : Finset (EuclideanSpace ℝ (Fin d)),
              (S : Set (EuclideanSpace ℝ (Fin d))) ⊆ {b ∈ A \ {a₀} | dist x b ≤ dist x a₀} ∧
              k - 1 ≤ S.card)} := rfl

@[simp, grind =]
theorem mem_brillouinZone_iff {k : ℕ} {a₀ : EuclideanSpace ℝ (Fin d)}
    {A : Set (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ brillouinZone k a₀ A ↔
      (∀ S : Finset (EuclideanSpace ℝ (Fin d)),
        (S : Set (EuclideanSpace ℝ (Fin d))) ⊆ {a ∈ A \ {a₀} | dist x a < dist x a₀} →
        S.card ≤ k - 1) ∧
      (∃ S : Finset (EuclideanSpace ℝ (Fin d)),
        (S : Set (EuclideanSpace ℝ (Fin d))) ⊆ {b ∈ A \ {a₀} | dist x b ≤ dist x a₀} ∧
        k - 1 ≤ S.card) := Iff.rfl

private lemma finite_strictCloser {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : IsLocallyFinitePointSet A) (a₀ x : EuclideanSpace ℝ (Fin d)) :
    ({a ∈ A \ {a₀} | dist x a < dist x a₀}).Finite :=
  (hA x (dist x a₀)).subset fun _ ⟨⟨haA, _⟩, hlt⟩ ↦
    ⟨haA, Metric.mem_closedBall.2 (dist_comm x _ ▸ hlt.le)⟩

private lemma finite_weakCloser {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : IsLocallyFinitePointSet A) (a₀ x : EuclideanSpace ℝ (Fin d)) :
    ({b ∈ A \ {a₀} | dist x b ≤ dist x a₀}).Finite :=
  (hA x (dist x a₀)).subset fun _ ⟨⟨hbA, _⟩, hle⟩ ↦
    ⟨hbA, Metric.mem_closedBall.2 (dist_comm x _ ▸ hle)⟩

theorem mem_brillouinZone_iff_ncard {k : ℕ} {a₀ : EuclideanSpace ℝ (Fin d)}
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : IsLocallyFinitePointSet A)
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ brillouinZone k a₀ A ↔
      ({a ∈ A \ {a₀} | dist x a < dist x a₀}).ncard ≤ k - 1 ∧
        k - 1 ≤ ({b ∈ A \ {a₀} | dist x b ≤ dist x a₀}).ncard := by
  have h1 := finite_strictCloser hA a₀ x; have h2 := finite_weakCloser hA a₀ x
  rw [mem_brillouinZone_iff]
  refine and_congr
    ⟨fun h ↦ (Set.ncard_eq_toFinset_card _ h1).symm ▸ h h1.toFinset (by rw [h1.coe_toFinset]),
     fun h S hS ↦ ((Set.ncard_coe_finset S).symm.trans_le (Set.ncard_le_ncard hS h1)).trans h⟩
    ⟨fun ⟨S, hS, hc⟩ ↦ hc.trans ((Set.ncard_coe_finset S).symm.trans_le (Set.ncard_le_ncard hS h2)),
     fun h ↦ ⟨h2.toFinset, by rw [h2.coe_toFinset], (Set.ncard_eq_toFinset_card _ h2) ▸ h⟩⟩

theorem brillouinZone_one_eq_voronoiCell {a₀ : EuclideanSpace ℝ (Fin d)}
    {A : Set (EuclideanSpace ℝ (Fin d))} (ha₀ : a₀ ∈ A) :
    brillouinZone 1 a₀ A = Metric.voronoiCell A a₀ := by
  ext x; rw [mem_brillouinZone_iff, Metric.mem_voronoiCell_iff]
  simp only [Nat.sub_self, Nat.le_zero, Finset.card_eq_zero]
  constructor
  · rintro ⟨h, _⟩ a haA
    by_cases ha : a = a₀
    · subst ha; exact le_rfl
    · by_contra hlt; push Not at hlt
      exact Finset.singleton_ne_empty a (h {a} (by simpa using ⟨⟨haA, ha⟩, hlt⟩))
  · intro h
    refine ⟨fun S hS ↦ Finset.eq_empty_of_forall_notMem fun a haS ↦ ?_, ⟨∅, by simp⟩⟩
    exact (h a (hS haS).1.1).not_gt (hS haS).2

lemma dist_lt_ball_preserve {x y a₀ a : EuclideanSpace ℝ (Fin d)}
    (hxy : dist y x < (dist x a₀ - dist x a) / 2) : dist y a < dist y a₀ := by
  have h1 : dist y a ≤ dist y x + dist x a := dist_triangle y x a
  have h2 : dist x a₀ ≤ dist x y + dist y a₀ := dist_triangle x y a₀
  rw [dist_comm x y] at h2; linarith

lemma dist_gt_ball_preserve {x y a₀ a : EuclideanSpace ℝ (Fin d)}
    (hxy : dist y x < (dist x a - dist x a₀) / 2) : dist y a₀ < dist y a := by
  have h1 : dist y a₀ ≤ dist y x + dist x a₀ := dist_triangle y x a₀
  have h2 : dist x a ≤ dist x y + dist y a := dist_triangle x y a
  rw [dist_comm x y] at h2; linarith

/-- Every Brillouin zone of a locally finite point set is topologically closed. -/
theorem isClosed_brillouinZone {k : ℕ} {a₀ : EuclideanSpace ℝ (Fin d)}
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : IsLocallyFinitePointSet A) :
    IsClosed (brillouinZone k a₀ A) := by
  classical
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro x hx
  rw [Set.mem_compl_iff, mem_brillouinZone_iff_ncard hA, not_and_or, not_le, not_le] at hx
  let F := ((hA x (dist x a₀ + 1)).sdiff (t := {a₀})).toFinset
  have hF_mem : ∀ {a}, a ∈ F ↔ a ∈ A \ {a₀} ∧ dist x a ≤ dist x a₀ + 1 := fun {a} ↦ by
    rw [Set.Finite.mem_toFinset, Set.mem_sdiff, Set.mem_inter_iff, Metric.mem_closedBall,
      dist_comm, Set.mem_singleton_iff]
    exact ⟨fun ⟨⟨ha, hd⟩, hne⟩ ↦ ⟨⟨ha, hne⟩, hd⟩, fun ⟨⟨ha, hne⟩, hd⟩ ↦ ⟨⟨ha, hd⟩, hne⟩⟩
  let G := F.filter fun a ↦ dist x a₀ < dist x a
  let H := F.filter fun a ↦ dist x a < dist x a₀
  let δ₁ : ℝ := if hG : G.Nonempty then G.inf' hG (fun a ↦ (dist x a - dist x a₀) / 2) else 1
  let δ₂ : ℝ := if hH : H.Nonempty then H.inf' hH (fun a ↦ (dist x a₀ - dist x a) / 2) else 1
  have hδ₁ : 0 < δ₁ := by
    dsimp [δ₁]; split_ifs with hG
    · exact (Finset.lt_inf'_iff hG).2 fun a ha ↦ by linarith [(Finset.mem_filter.1 ha).2]
    · exact one_pos
  have hδ₂ : 0 < δ₂ := by
    dsimp [δ₂]; split_ifs with hH
    · exact (Finset.lt_inf'_iff hH).2 fun a ha ↦ by linarith [(Finset.mem_filter.1 ha).2]
    · exact one_pos
  let δ : ℝ := min (1 / 2) (min δ₁ δ₂)
  refine ⟨δ, lt_min (by norm_num) (lt_min hδ₁ hδ₂), fun y hy ↦ ?_⟩
  rw [Metric.mem_ball] at hy
  rw [Set.mem_compl_iff, mem_brillouinZone_iff_ncard hA]
  rcases hx with hx1 | hx2
  · intro ⟨hy1, _⟩
    have hsub : {a ∈ A \ {a₀} | dist x a < dist x a₀} ⊆
        {a ∈ A \ {a₀} | dist y a < dist y a₀} := fun a ⟨ha, hxa⟩ ↦ ⟨ha, by
      have haH : a ∈ H := Finset.mem_filter.2 ⟨hF_mem.2 ⟨ha, by linarith⟩, hxa⟩
      have hle : δ ≤ (dist x a₀ - dist x a) / 2 := (min_le_right _ _).trans
        ((min_le_right _ _).trans (by
          dsimp [δ₂]; rw [dite_eq_left ⟨a, haH⟩]; exact Finset.inf'_le _ haH))
      exact dist_lt_ball_preserve (hy.trans_le hle)⟩
    have := Set.ncard_le_ncard hsub (finite_strictCloser hA a₀ y); omega
  · intro ⟨_, hy2⟩
    have hsub : {b ∈ A \ {a₀} | dist y b ≤ dist y a₀} ⊆
        {b ∈ A \ {a₀} | dist x b ≤ dist x a₀} := fun b ⟨hb, hyb⟩ ↦ ⟨hb, by
      by_contra hlt; push Not at hlt
      by_cases hb_le : dist x b ≤ dist x a₀ + 1
      · have hbG : b ∈ G := Finset.mem_filter.2 ⟨hF_mem.2 ⟨hb, hb_le⟩, hlt⟩
        have hle : δ ≤ (dist x b - dist x a₀) / 2 := (min_le_right _ _).trans
          ((min_le_left _ _).trans (by
            dsimp [δ₁]; rw [dite_eq_left ⟨b, hbG⟩]; exact Finset.inf'_le _ hbG))
        exact (dist_gt_ball_preserve (hy.trans_le hle)).not_ge hyb
      · push Not at hb_le
        have hle : δ ≤ (dist x b - dist x a₀) / 2 := (min_le_left _ _).trans (by linarith)
        exact (dist_gt_ball_preserve (hy.trans_le hle)).not_ge hyb⟩
    have := Set.ncard_le_ncard hsub (finite_weakCloser hA a₀ x); omega

theorem brillouinZone_vadd (k : ℕ) (v a₀ : EuclideanSpace ℝ (Fin d))
    (A : Set (EuclideanSpace ℝ (Fin d))) :
    brillouinZone k (v +ᵥ a₀) (v +ᵥ A) = v +ᵥ brillouinZone k a₀ A := by
  ext y; simp only [Set.mem_vadd_set, vadd_eq_add, mem_brillouinZone_iff]
  have hv_tr : ∀ u z : EuclideanSpace ℝ (Fin d), dist (v + u) (v + z) = dist u z := fun u z ↦ by
    simp [dist_eq_norm]
  constructor
  · rintro ⟨h1, S, hS, hcard⟩
    refine ⟨y - v, ⟨fun T hT ↦ ?_, ?_⟩, add_sub_cancel v y⟩
    · have h1' := h1 (T.map ⟨(v + ·), add_right_injective v⟩) fun b hb ↦ by
        rw [Finset.mem_coe, Finset.mem_map] at hb
        rcases hb with ⟨a, haT, rfl⟩
        have ha := hT haT
        refine ⟨⟨Set.vadd_mem_vadd_set ha.1.1, fun h ↦ ha.1.2 (add_left_cancel h)⟩, ?_⟩
        simpa [dist_eq_norm, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using ha.2
      simpa using h1'
    · refine ⟨S.map ⟨(· - v), sub_left_injective⟩, fun b hb ↦ ?_, by simpa using hcard⟩
      rw [Finset.mem_coe, Finset.mem_map] at hb
      rcases hb with ⟨a, haS, rfl⟩
      have ha := hS haS; rcases ha.1.1 with ⟨c, hcA, hvc⟩
      have hcv : (⟨(· - v), sub_left_injective⟩ : _ ↪ _) a = c := by
        change a - v = c; change v + c = a at hvc; rw [← hvc]; abel
      refine ⟨⟨hcv ▸ hcA, fun h ↦ ha.1.2 (by rw [← h]; change a = v + (a - v); abel)⟩, ?_⟩
      change dist (y - v) (a - v) ≤ dist (y - v) a₀
      rw [dist_eq_norm, dist_eq_norm, show (y - v) - (a - v) = y - a by abel,
        show (y - v) - a₀ = y - (v + a₀) by abel]
      exact ha.2
  · rintro ⟨x, ⟨h1, S, hS, hcard⟩, rfl⟩
    refine ⟨fun T hT ↦ ?_, ?_⟩
    · have h1' := h1 (T.map ⟨(· - v), sub_left_injective⟩) fun b hb ↦ by
        rw [Finset.mem_coe, Finset.mem_map] at hb
        rcases hb with ⟨a, haT, rfl⟩
        have ha := hT haT; rcases ha.1.1 with ⟨c, hcA, hvc⟩
        have hcv : (⟨(· - v), sub_left_injective⟩ : _ ↪ _) a = c := by
          change a - v = c; change v + c = a at hvc; rw [← hvc]; abel
        refine ⟨⟨hcv ▸ hcA, fun h ↦ ha.1.2 (by rw [← h]; change a = v + (a - v); abel)⟩, ?_⟩
        change dist x (a - v) < dist x a₀
        rw [dist_eq_norm, dist_eq_norm, show x - (a - v) = (v + x) - a by abel,
          show x - a₀ = (v + x) - (v + a₀) by abel]
        exact ha.2
      simpa using h1'
    · refine ⟨S.map ⟨(v + ·), add_right_injective v⟩, fun b hb ↦ ?_, by simpa using hcard⟩
      rw [Finset.mem_coe, Finset.mem_map] at hb
      rcases hb with ⟨a, haS, rfl⟩
      have ha := hS haS
      refine ⟨⟨Set.vadd_mem_vadd_set ha.1.1, fun h ↦ ha.1.2 (add_left_cancel h)⟩, ?_⟩
      change dist (v + x) (v + a) ≤ dist (v + x) (v + a₀)
      simpa only [hv_tr] using ha.2

theorem brillouinZone_vadd_intLattice (k : ℕ) {a : EuclideanSpace ℝ (Fin d)}
    (ha : a ∈ intLattice d) :
    brillouinZone k a (intLattice d) = a +ᵥ brillouinZone k 0 (intLattice d) := by
  have h := brillouinZone_vadd k a 0 (intLattice d)
  rwa [vadd_intLattice ha, vadd_eq_add, add_zero] at h

/-- The cumulative Brillouin domain $\mathrm{dom}_k(a_0, A)$. -/
def brillouinDom (k : ℕ) (a₀ : EuclideanSpace ℝ (Fin d))
    (A : Set (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ S : Finset (EuclideanSpace ℝ (Fin d)),
    (S : Set (EuclideanSpace ℝ (Fin d))) ⊆ {a ∈ A \ {a₀} | dist x a < dist x a₀} → S.card < k}

lemma brillouinDom_def (k : ℕ) (a₀ : EuclideanSpace ℝ (Fin d))
    (A : Set (EuclideanSpace ℝ (Fin d))) :
    brillouinDom k a₀ A =
      {x | ∀ S : Finset (EuclideanSpace ℝ (Fin d)),
        (S : Set (EuclideanSpace ℝ (Fin d))) ⊆ {a ∈ A \ {a₀} | dist x a < dist x a₀} →
        S.card < k} := rfl

@[simp, grind =]
theorem mem_brillouinDom_iff {k : ℕ} {a₀ : EuclideanSpace ℝ (Fin d)}
    {A : Set (EuclideanSpace ℝ (Fin d))} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ brillouinDom k a₀ A ↔
      ∀ S : Finset (EuclideanSpace ℝ (Fin d)),
        (S : Set (EuclideanSpace ℝ (Fin d))) ⊆ {a ∈ A \ {a₀} | dist x a < dist x a₀} →
        S.card < k := Iff.rfl

@[simp]
theorem brillouinDom_zero (a₀ : EuclideanSpace ℝ (Fin d))
    (A : Set (EuclideanSpace ℝ (Fin d))) : brillouinDom 0 a₀ A = ∅ := by
  ext x; simp only [mem_brillouinDom_iff, Set.mem_empty_iff_false, iff_false, not_forall, not_lt]
  exact ⟨∅, by simp, le_rfl⟩

theorem mem_brillouinDom_iff_ncard {k : ℕ} {a₀ : EuclideanSpace ℝ (Fin d)}
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : IsLocallyFinitePointSet A)
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ brillouinDom k a₀ A ↔ ({a ∈ A \ {a₀} | dist x a < dist x a₀}).ncard < k := by
  have hfin := finite_strictCloser hA a₀ x; rw [mem_brillouinDom_iff]
  exact ⟨fun h ↦ (Set.ncard_eq_toFinset_card _ hfin) ▸ h hfin.toFinset (by rw [hfin.coe_toFinset]),
    fun h S hS ↦ ((Set.ncard_coe_finset S).symm.trans_le (Set.ncard_le_ncard hS hfin)).trans_lt h⟩

theorem isClosed_brillouinDom {k : ℕ} {a₀ : EuclideanSpace ℝ (Fin d)}
    {A : Set (EuclideanSpace ℝ (Fin d))} : IsClosed (brillouinDom k a₀ A) := by
  classical
  rcases eq_or_ne k 0 with rfl | hk
  · rw [brillouinDom_zero]; exact isClosed_empty
  · rw [← isOpen_compl_iff, Metric.isOpen_iff]; intro x hx
    rw [Set.mem_compl_iff, mem_brillouinDom_iff] at hx
    push Not at hx
    obtain ⟨S, hS, hcard⟩ := hx
    have hSne : S.Nonempty := Finset.card_pos.1 (by omega)
    let δ := S.inf' hSne fun a ↦ (dist x a₀ - dist x a) / 2
    have hδ : 0 < δ := (Finset.lt_inf'_iff hSne).2 fun a ha ↦ by linarith [(hS ha).2]
    refine ⟨δ, hδ, fun y hy ↦ ?_⟩
    rw [Set.mem_compl_iff, mem_brillouinDom_iff]
    push Not
    refine ⟨S, fun a ha ↦ ⟨(hS ha).1, dist_lt_ball_preserve (hy.trans_le (Finset.inf'_le _ ha))⟩,
      by omega⟩

theorem brillouinDom_eq_biUnion_brillouinZone {k : ℕ} {a₀ : EuclideanSpace ℝ (Fin d)}
    {A : Set (EuclideanSpace ℝ (Fin d))} (hA : IsLocallyFinitePointSet A) :
    brillouinDom k a₀ A = ⋃ j ∈ Finset.Icc 1 k, brillouinZone j a₀ A := by
  ext x; rw [mem_brillouinDom_iff_ncard hA, Set.mem_iUnion₂]
  simp only [Finset.mem_Icc, mem_brillouinZone_iff_ncard hA]
  constructor
  · intro hlt
    have hfin := finite_weakCloser hA a₀ x
    have hsub : {a ∈ A \ {a₀} | dist x a < dist x a₀} ⊆ {b ∈ A \ {a₀} | dist x b ≤ dist x a₀} :=
      fun _ ⟨ha, h⟩ ↦ ⟨ha, h.le⟩
    have hle := Set.ncard_le_ncard hsub hfin
    exact ⟨({a ∈ A \ {a₀} | dist x a < dist x a₀}).ncard + 1, ⟨by omega, by omega⟩,
      by simp, by simpa using hle⟩
  · rintro ⟨_, ⟨_, _⟩, _, _⟩; omega

theorem brillouinDom_mono {j k : ℕ} (hjk : j ≤ k) (a₀ : EuclideanSpace ℝ (Fin d))
    (A : Set (EuclideanSpace ℝ (Fin d))) : brillouinDom j a₀ A ⊆ brillouinDom k a₀ A :=
  fun _ hx S hS ↦ (hx S hS).trans_le hjk

theorem brillouinDom_sdiff_subset_brillouinZone {k : ℕ} (hk : 1 ≤ k)
    {a₀ : EuclideanSpace ℝ (Fin d)} {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : IsLocallyFinitePointSet A) :
    brillouinDom k a₀ A \ brillouinDom (k - 1) a₀ A ⊆ brillouinZone k a₀ A := by
  intro x ⟨hxk, hxk1⟩
  rw [mem_brillouinDom_iff_ncard hA] at hxk hxk1
  rw [mem_brillouinZone_iff_ncard hA]
  have hfin := finite_weakCloser hA a₀ x
  have hsub : {a ∈ A \ {a₀} | dist x a < dist x a₀} ⊆ {b ∈ A \ {a₀} | dist x b ≤ dist x a₀} :=
    fun _ ⟨ha, h⟩ ↦ ⟨ha, h.le⟩
  have hle := Set.ncard_le_ncard hsub hfin
  exact ⟨by omega, by omega⟩

theorem brillouinZone_subset_brillouinDom {k : ℕ} (hk : 1 ≤ k)
    {a₀ : EuclideanSpace ℝ (Fin d)} {A : Set (EuclideanSpace ℝ (Fin d))} :
    brillouinZone k a₀ A ⊆ brillouinDom k a₀ A := fun _ ⟨h1, _⟩ S hS ↦ by have := h1 S hS; omega

/-- Radial bisector crossing parameter $\lambda(u, a) = \|a\|^2 / (2 \langle u, a \rangle)$. -/
noncomputable def rayCrossing (u a : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖a‖ ^ 2 / (2 * inner ℝ u a)

lemma rayCrossing_def (u a : EuclideanSpace ℝ (Fin d)) :
    rayCrossing u a = ‖a‖ ^ 2 / (2 * inner ℝ u a) := rfl

private lemma dist_smul_sq_expand {u a : EuclideanSpace ℝ (Fin d)}
    (hu : ‖u‖ = 1) {t : ℝ} (ht : 0 < t) :
    dist (t • u) a ^ 2 = t ^ 2 - 2 * t * inner ℝ u a + ‖a‖ ^ 2 := by
  rw [dist_eq_norm, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg ht.le, hu, mul_one,
    real_inner_smul_left]; ring

theorem dist_smul_lt_iff_rayCrossing_lt {u a : EuclideanSpace ℝ (Fin d)}
    (hu : ‖u‖ = 1) {t : ℝ} (ht : 0 < t) (ha : a ≠ 0) :
    dist (t • u) a < t ↔ 0 < inner ℝ u a ∧ rayCrossing u a < t := by
  have ha2 : 0 < ‖a‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 ha)
  have hsq : dist (t • u) a < t ↔ dist (t • u) a ^ 2 < t ^ 2 :=
    ⟨fun h ↦ by nlinarith [dist_nonneg (x := t • u) (y := a)],
     fun h ↦ by nlinarith [dist_nonneg (x := t • u) (y := a)]⟩
  rw [hsq, dist_smul_sq_expand hu ht]
  constructor
  · intro h
    have hua : 0 < inner ℝ u a := by nlinarith
    exact ⟨hua, by rw [rayCrossing_def, div_lt_iff₀ (by positivity)]; linarith⟩
  · rintro ⟨hua, hc⟩
    rw [rayCrossing_def, div_lt_iff₀ (by positivity)] at hc; linarith

theorem dist_smul_le_iff_rayCrossing_le {u a : EuclideanSpace ℝ (Fin d)}
    (hu : ‖u‖ = 1) {t : ℝ} (ht : 0 < t) (ha : a ≠ 0) :
    dist (t • u) a ≤ t ↔ 0 < inner ℝ u a ∧ rayCrossing u a ≤ t := by
  have ha2 : 0 < ‖a‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 ha)
  have hsq : dist (t • u) a ≤ t ↔ dist (t • u) a ^ 2 ≤ t ^ 2 :=
    ⟨fun h ↦ by nlinarith [dist_nonneg (x := t • u) (y := a)],
     fun h ↦ by nlinarith [dist_nonneg (x := t • u) (y := a)]⟩
  rw [hsq, dist_smul_sq_expand hu ht]
  constructor
  · intro h
    have hua : 0 < inner ℝ u a := by nlinarith
    exact ⟨hua, by rw [rayCrossing_def, div_le_iff₀ (by positivity)]; linarith⟩
  · rintro ⟨hua, hc⟩
    rw [rayCrossing_def, div_le_iff₀ (by positivity)] at hc; linarith

/-- Radial boundary radius $\alpha_k(u)$ of $\mathrm{dom}_k(0, A)$ along unit direction $u$. -/
noncomputable def domRayRadius (k : ℕ) (A : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup {t : ℝ | 0 ≤ t ∧ t • u ∈ brillouinDom k 0 A}

lemma domRayRadius_def (k : ℕ) (A : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d)) :
    domRayRadius k A u = sSup {t : ℝ | 0 ≤ t ∧ t • u ∈ brillouinDom k 0 A} := rfl

private lemma ray_eventually_notMem_brillouinDom {A : Set (EuclideanSpace ℝ (Fin d))}
    (hcd : IsCoarselyDense A) (k : ℕ) {u : EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    ∃ T : ℝ, 0 < T ∧ ∀ t ≥ T, t • u ∉ brillouinDom k 0 A := by
  classical
  have hu_norm : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu
  have hu_ne : u ≠ 0 := fun h ↦ by simp [h] at hu_norm
  obtain ⟨S, hS_sub, hS_card⟩ :=
    ((hcd.diff_finite (Set.finite_singleton 0)) u hu_ne 0).exists_subset_card_eq k
  rcases eq_or_ne k 0 with rfl | hk
  · exact ⟨1, one_pos, fun t _ ↦ by rw [brillouinDom_zero]; exact Set.notMem_empty _⟩
  · have hSne : S.Nonempty := Finset.card_pos.1 (by omega)
    let T := S.sup' hSne (fun a ↦ rayCrossing u a) + 1
    have hT_pos : 0 < T := by
      obtain ⟨a, ha⟩ := hSne
      have hua : 0 < inner ℝ u a := (hS_sub ha).2
      have hnonneg : 0 ≤ rayCrossing u a :=
        div_nonneg (sq_nonneg _) (mul_nonneg zero_le_two hua.le)
      linarith [Finset.le_sup' (fun b ↦ rayCrossing u b) ha]
    refine ⟨T, hT_pos, fun t ht hdom ↦ ?_⟩
    have ht_pos : 0 < t := hT_pos.trans_le ht
    have hlt := hdom S fun a ha ↦ ⟨(hS_sub ha).1, by
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg ht_pos.le, hu_norm, mul_one]
      exact (dist_smul_lt_iff_rayCrossing_lt hu_norm ht_pos (hS_sub ha).1.2).2
        ⟨(hS_sub ha).2, by linarith [Finset.le_sup' (fun b ↦ rayCrossing u b) ha]⟩⟩
    omega

private lemma zero_mem_brillouinDom {A : Set (EuclideanSpace ℝ (Fin d))} {k : ℕ} (hk : 1 ≤ k) :
    (0 : EuclideanSpace ℝ (Fin d)) ∈ brillouinDom k 0 A := fun S hS ↦ by
  have hSe : S = ∅ := Finset.eq_empty_of_forall_notMem fun a ha ↦
    (by simpa using (hS ha).2 : dist (0 : EuclideanSpace ℝ (Fin d)) a < 0).not_ge dist_nonneg
  rw [hSe, Finset.card_empty]; exact hk

private lemma smul_mem_brillouinDom_of_le {A : Set (EuclideanSpace ℝ (Fin d))} {k : ℕ}
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : t • u ∈ brillouinDom k 0 A) : s • u ∈ brillouinDom k 0 A := by
  rcases hs.eq_or_lt with rfl | hs_pos
  · rw [zero_smul]
    by_cases hk1 : 1 ≤ k
    · exact zero_mem_brillouinDom hk1
    · have hk0 : k = 0 := by omega
      subst hk0; rw [brillouinDom_zero] at ht; exact absurd ht (Set.notMem_empty _)
  · intro S hS
    refine ht S fun a ha ↦ ⟨(hS ha).1, ?_⟩
    have ha' := (hS ha).2
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hs_pos.le, hu, mul_one] at ha'
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (hs_pos.trans_le hst).le, hu, mul_one]
    have hcross := (dist_smul_lt_iff_rayCrossing_lt hu hs_pos (hS ha).1.2).1 ha'
    exact (dist_smul_lt_iff_rayCrossing_lt hu (hs_pos.trans_le hst) (hS ha).1.2).2
      ⟨hcross.1, hcross.2.trans_le hst⟩

private lemma bddAbove_domRayRadius {k : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))}
    (hcd : IsCoarselyDense A) {u : EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    BddAbove {t : ℝ | 0 ≤ t ∧ t • u ∈ brillouinDom k 0 A} := by
  obtain ⟨T, _, hnot⟩ := ray_eventually_notMem_brillouinDom hcd k hu
  refine ⟨T, fun t ⟨_, ht⟩ ↦ ?_⟩
  by_contra hgt; push Not at hgt
  exact hnot t hgt.le ht

lemma zero_nhds_brillouinDom {k : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))}
    (hlf : IsLocallyFinitePointSet A) (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ A) (hk : 1 ≤ k) :
    ∃ δ > 0, ∀ y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ, y ∈ brillouinDom k 0 A := by
  obtain ⟨δ, hδ, hball⟩ := hlf.exists_inter_ball_eq_singleton h0
  refine ⟨δ / 2, half_pos hδ, fun y hy S hS ↦ ?_⟩
  have hSe : S = ∅ := Finset.eq_empty_of_forall_notMem fun a ha ↦ by
    have h1 : dist y a < dist y 0 := (hS ha).2
    rw [Metric.mem_ball, dist_zero_right] at hy
    have h2 : dist a 0 ≤ dist y a + dist y 0 := by rw [dist_comm y a]; exact dist_triangle _ _ _
    have haB : a ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ := by
      rw [Metric.mem_ball]; linarith [dist_zero_right y]
    exact (hS ha).1.2 (Set.mem_singleton_iff.1 (hball ▸ ⟨(hS ha).1.1, haB⟩))
  rw [hSe, Finset.card_empty]; exact hk

theorem domRayRadius_pos {k : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))}
    (hlf : IsLocallyFinitePointSet A) (hcd : IsCoarselyDense A)
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ A) (hk : 1 ≤ k)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    0 < domRayRadius k A u := by
  have hu_norm : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu
  obtain ⟨δ, hδ, hmem⟩ := zero_nhds_brillouinDom hlf h0 hk
  have hball : (δ / 2) • u ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) δ := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity), hu_norm,
      mul_one]; linarith
  have hmem_δ : (δ / 2) • u ∈ brillouinDom k 0 A := hmem ((δ / 2) • u) hball
  exact (half_pos hδ).trans_le
    (le_csSup (bddAbove_domRayRadius hcd hu) ⟨by positivity, hmem_δ⟩)

theorem mem_brillouinDom_smul_iff {k : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))}
    (hcd : IsCoarselyDense A) (hk : 1 ≤ k)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    {t : ℝ} (ht : 0 ≤ t) :
    t • u ∈ brillouinDom k 0 A ↔ t ≤ domRayRadius k A u := by
  have hu_norm : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu
  refine ⟨fun h ↦ le_csSup (bddAbove_domRayRadius hcd hu) ⟨ht, h⟩, fun hle ↦ ?_⟩
  have hclosed : IsClosed {s : ℝ | 0 ≤ s ∧ s • u ∈ brillouinDom k 0 A} :=
    isClosed_Ici.inter ((isClosed_brillouinDom (k := k) (a₀ := 0) (A := A)).preimage
      (continuous_id.smul continuous_const))
  have hne : {s : ℝ | 0 ≤ s ∧ s • u ∈ brillouinDom k 0 A}.Nonempty :=
    ⟨0, le_rfl, by rw [zero_smul]; exact zero_mem_brillouinDom hk⟩
  exact smul_mem_brillouinDom_of_le hu_norm ht hle
    (hclosed.csSup_mem hne (bddAbove_domRayRadius hcd hu)).2

private lemma card_weakCloser_lt_of_lt_domRayRadius {k : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))}
    (hcd : IsCoarselyDense A) (hk : 1 ≤ k)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    {t : ℝ} (ht0 : 0 < t) (ht : t < domRayRadius k A u) :
    ∀ S : Finset (EuclideanSpace ℝ (Fin d)),
      (S : Set (EuclideanSpace ℝ (Fin d))) ⊆ {b ∈ A \ {0} | dist (t • u) b ≤ t} → S.card < k := by
  have hu_norm : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu
  let t' := (t + domRayRadius k A u) / 2
  have ht'_lt : t < t' := by dsimp [t']; linarith
  have ht'_le : t' ≤ domRayRadius k A u := by dsimp [t']; linarith
  have hmem := (mem_brillouinDom_smul_iff hcd hk hu (ht0.trans ht'_lt).le).2 ht'_le
  intro S hS
  refine hmem S fun b hb ↦ ⟨(hS hb).1, ?_⟩
  have hc := (dist_smul_le_iff_rayCrossing_le hu_norm ht0 (hS hb).1.2).1 (hS hb).2
  rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (ht0.trans ht'_lt).le, hu_norm, mul_one]
  exact (dist_smul_lt_iff_rayCrossing_lt hu_norm (ht0.trans ht'_lt) (hS hb).1.2).2
    ⟨hc.1, hc.2.trans_lt ht'_lt⟩

private lemma exists_card_weakCloser_ge_at_domRayRadius {k : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))}
    (hlf : IsLocallyFinitePointSet A) (hcd : IsCoarselyDense A) (hk : 1 ≤ k)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    k ≤ ({b ∈ A \ {0} | dist (domRayRadius k A u • u) b ≤ domRayRadius k A u}).ncard := by
  have hu_norm : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu
  set r := domRayRadius k A u
  have hr_nonneg : 0 ≤ r := Real.sSup_nonneg fun _ ⟨hs, _⟩ ↦ hs
  have hfin_ball : ((A \ {0}) ∩ Metric.closedBall 0 (2 * (r + 1))).Finite :=
    (hlf 0 (2 * (r + 1))).subset (Set.inter_subset_inter_left _ Set.sdiff_subset)
  let F := hfin_ball.toFinset
  let G := F.filter fun b ↦ 0 < inner ℝ u b
  have hexists_all : ∀ n : ℕ, ∃ S : Finset (EuclideanSpace ℝ (Fin d)),
      (S : Set (EuclideanSpace ℝ (Fin d))) ⊆ (G : Set _) ∧
      k ≤ S.card ∧ ∀ b ∈ S, rayCrossing u b < r + 1 / ((n : ℝ) + 2) := fun n ↦ by
    have hε : (0 : ℝ) < 1 / ((n : ℝ) + 2) ∧ 1 / ((n : ℝ) + 2) < 1 :=
      ⟨by positivity, (div_lt_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
    have hnot : (r + 1 / ((n : ℝ) + 2)) • u ∉ brillouinDom k 0 A := fun h ↦ by
      have := (mem_brillouinDom_smul_iff hcd hk hu (by linarith)).1 h; linarith
    rw [mem_brillouinDom_iff] at hnot
    push Not at hnot
    obtain ⟨S, hS, hc⟩ := hnot
    have hre : 0 < r + 1 / ((n : ℝ) + 2) := by linarith
    refine ⟨S, fun b hb ↦ ?_, hc, fun b hb ↦ ?_⟩
    · have hb' := hS hb
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hre.le, hu_norm, mul_one] at hb'
      have htri : dist b 0 ≤ dist b ((r + 1 / ((n : ℝ) + 2)) • u) +
          dist ((r + 1 / ((n : ℝ) + 2)) • u) 0 := dist_triangle _ _ _
      have hdist_u : dist ((r + 1 / ((n : ℝ) + 2)) • u) 0 = r + 1 / ((n : ℝ) + 2) := by
        rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hre.le, hu_norm, mul_one]
      have hcomm : dist b ((r + 1 / ((n : ℝ) + 2)) • u) =
          dist ((r + 1 / ((n : ℝ) + 2)) • u) b := dist_comm _ _
      rw [Finset.mem_coe, Finset.mem_filter, Set.Finite.mem_toFinset]
      exact ⟨⟨hb'.1, Metric.mem_closedBall.2 (by linarith [hb'.2, hε.2])⟩,
        ((dist_smul_lt_iff_rayCrossing_lt hu_norm hre hb'.1.2).1 hb'.2).1⟩
    · have hb' := hS hb
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hre.le, hu_norm, mul_one] at hb'
      exact ((dist_smul_lt_iff_rayCrossing_lt hu_norm hre hb'.1.2).1 hb'.2).2
  choose Sn hSn_sub hSn_card hSn_lt using hexists_all
  obtain ⟨S₀, hS₀_inf⟩ := Finite.exists_infinite_fiber
    (fun n : ℕ ↦ (⟨Sn n, Finset.mem_powerset.2 (Finset.coe_subset.1 (hSn_sub n))⟩ : G.powerset))
  have hS₀_le : ∀ b ∈ S₀.1, rayCrossing u b ≤ r := fun b hb ↦ by
    by_contra hgt; push Not at hgt
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hgt)
    have hn' : 1 / ((n : ℝ) + 2) < rayCrossing u b - r :=
      (one_div_le_one_div_of_le (by positivity) (by linarith)).trans_lt hn
    have hinf_set : ((fun m : ℕ ↦ (⟨Sn m, Finset.mem_powerset.2
        (Finset.coe_subset.1 (hSn_sub m))⟩ : G.powerset)) ⁻¹' {S₀}).Infinite :=
      Set.infinite_coe_iff.1 hS₀_inf
    have hfreq := Filter.frequently_atTop.1
      (Nat.cofinite_eq_atTop ▸ hinf_set.frequently_cofinite) (n + 1)
    obtain ⟨m, hm_ge, hm_eq⟩ := hfreq
    have hm_eq' : Sn m = S₀.1 := congrArg Subtype.val (Set.mem_preimage.1 hm_eq)
    have hlt := hSn_lt m b (hm_eq'.symm ▸ hb)
    have hm_le : 1 / ((m : ℝ) + 2) ≤ 1 / ((n : ℝ) + 2) :=
      one_div_le_one_div_of_le (by positivity)
        (by have hm_cast : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm_ge
            linarith)
    linarith
  have hcard_S₀ : k ≤ S₀.1.card := by
    obtain ⟨m, hm_eq⟩ := hS₀_inf.nonempty; exact (congrArg Subtype.val hm_eq) ▸ hSn_card m
  have hsub : (S₀.1 : Set (EuclideanSpace ℝ (Fin d))) ⊆ {b ∈ A \ {0} | dist (r • u) b ≤ r} := by
    intro b hb
    have hbG := Finset.mem_powerset.1 S₀.2 hb
    rw [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_inter_iff] at hbG
    have hr_pos : 0 < r := hr_nonneg.lt_of_ne' fun hr0 ↦ by
      have hcross : 0 < rayCrossing u b := div_pos (sq_pos_of_pos (norm_pos_iff.2 hbG.1.1.2))
        (by linarith [hbG.2])
      linarith [hS₀_le b hb]
    exact ⟨hbG.1.1,
      (dist_smul_le_iff_rayCrossing_le hu_norm hr_pos hbG.1.1.2).2 ⟨hbG.2, hS₀_le b hb⟩⟩
  have hfin : ({b ∈ A \ {0} | dist (r • u) b ≤ r}).Finite := by
    refine (hlf 0 (2 * r + 1)).subset fun b ⟨⟨hbA, _⟩, hd⟩ ↦ ⟨hbA, Metric.mem_closedBall.2 ?_⟩
    have htri : dist b 0 ≤ dist (r • u) b + dist (r • u) 0 := by
      rw [dist_comm (r • u) b]; exact dist_triangle b (r • u) 0
    have hru : dist (r • u) 0 = r := by
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hr_nonneg, hu_norm, mul_one]
    linarith only [htri, hru, hd]
  exact hcard_S₀.trans ((Set.ncard_coe_finset S₀.1).symm.trans_le (Set.ncard_le_ncard hsub hfin))

/-- On the unit sphere $S^{d-1}$, `domRayRadius k A` is continuous. -/
theorem continuousOn_domRayRadius {k : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))}
    (hlf : IsLocallyFinitePointSet A) (hcd : IsCoarselyDense A)
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ A) (hk : 1 ≤ k) :
    ContinuousOn (domRayRadius k A) (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  classical
  intro u₀ hu₀; rw [Metric.continuousWithinAt_iff]; intro ε hε
  have hu₀_norm : ‖u₀‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu₀
  let r₀ := domRayRadius k A u₀
  have hr₀_pos : 0 < r₀ := domRayRadius_pos hlf hcd h0 hk hu₀
  let ε₁ := min (ε / 2) (r₀ / 2)
  have hε₁_pos : 0 < ε₁ := lt_min (half_pos hε) (half_pos hr₀_pos)
  have hnot : (r₀ + ε₁) • u₀ ∉ brillouinDom k 0 A := fun h ↦ by
    have := (mem_brillouinDom_smul_iff hcd hk hu₀ (by positivity)).1 h; linarith
  rw [mem_brillouinDom_iff] at hnot
  push Not at hnot
  obtain ⟨S_out, hS_out_sub, hS_out_card⟩ := hnot
  have hS_out_ne : S_out.Nonempty := Finset.card_pos.1 (by omega)
  have hS_out_lt : ∀ a ∈ S_out, dist ((r₀ + ε₁) • u₀) a < r₀ + ε₁ := fun a ha ↦ by
    simpa [dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ r₀ + ε₁),
      hu₀_norm] using (hS_out_sub ha).2
  let δ_out := (S_out.inf' hS_out_ne fun a ↦ (r₀ + ε₁) - dist ((r₀ + ε₁) • u₀) a) / (r₀ + ε₁)
  have hδ_out : 0 < δ_out := div_pos ((Finset.lt_inf'_iff hS_out_ne).2 fun a ha ↦
    by linarith [hS_out_lt a ha]) (by positivity)
  let t₁ := r₀ - ε₁
  have ht₁_pos : 0 < t₁ := by linarith [min_le_right (ε / 2) (r₀ / 2)]
  have hfin_in : ((A \ {0}) ∩ Metric.closedBall 0 (2 * r₀ + 1)).Finite :=
    (hlf 0 (2 * r₀ + 1)).subset (Set.inter_subset_inter_left _ Set.sdiff_subset)
  let F := hfin_in.toFinset
  let G := F.filter fun a ↦ t₁ < dist (t₁ • u₀) a
  let δ_in : ℝ := if hG : G.Nonempty then (G.inf' hG fun a ↦ dist (t₁ • u₀) a - t₁) / t₁ else 1
  have hδ_in : 0 < δ_in := by
    dsimp [δ_in]; split_ifs with hG
    · exact div_pos ((Finset.lt_inf'_iff hG).2 fun a ha ↦ by linarith [(Finset.mem_filter.1 ha).2])
        ht₁_pos
    · exact one_pos
  refine ⟨min δ_out δ_in, lt_min hδ_out hδ_in, fun u hu hdu ↦ ?_⟩
  have hu_norm : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu
  have hupper : domRayRadius k A u < r₀ + ε := by
    have hnot_u : (r₀ + ε₁) • u ∉ brillouinDom k 0 A := fun hmem ↦ by
      have hlt := hmem S_out fun a ha ↦ ⟨(hS_out_sub ha).1, by
        rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ r₀ + ε₁),
          hu_norm, mul_one]
        have htri := dist_triangle ((r₀ + ε₁) • u) ((r₀ + ε₁) • u₀) a
        have hpts : dist ((r₀ + ε₁) • u) ((r₀ + ε₁) • u₀) = (r₀ + ε₁) * dist u u₀ := by
          rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul,
            Real.norm_of_nonneg (by positivity : 0 ≤ r₀ + ε₁)]
        have hmul : (r₀ + ε₁) * dist u u₀ <
            S_out.inf' hS_out_ne fun a ↦ (r₀ + ε₁) - dist ((r₀ + ε₁) • u₀) a := by
          have := mul_lt_mul_of_pos_left (hdu.trans_le (min_le_left _ _))
            (by positivity : 0 < r₀ + ε₁)
          rwa [mul_div_cancel₀ _ (by positivity)] at this
        have hinf := Finset.inf'_le (fun b ↦ (r₀ + ε₁) - dist ((r₀ + ε₁) • u₀) b) ha
        linarith only [htri, hpts, hmul, hinf]⟩
      omega
    have : domRayRadius k A u < r₀ + ε₁ := by
      by_contra h; push Not at h
      exact hnot_u ((mem_brillouinDom_smul_iff hcd hk hu (by positivity)).2 h)
    linarith [min_le_left (ε / 2) (r₀ / 2)]
  have hlower : r₀ - ε < domRayRadius k A u := by
    have hmem_u : t₁ • u ∈ brillouinDom k 0 A := fun S hS ↦ by
      refine card_weakCloser_lt_of_lt_domRayRadius hcd hk hu₀ ht₁_pos
        (by linarith : t₁ < r₀) S fun a ha ↦ ⟨(hS ha).1, ?_⟩
      by_contra hgt; push Not at hgt
      have ha' := (hS ha).2
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg ht₁_pos.le, hu_norm, mul_one] at ha'
      have ha_norm : ‖a‖ ≤ 2 * r₀ + 1 := by
        have htri : dist a 0 ≤ dist (t₁ • u) a + dist (t₁ • u) 0 := by
          rw [dist_comm (t₁ • u) a]; exact dist_triangle a (t₁ • u) 0
        have htu0 : dist (t₁ • u) 0 = t₁ := by
          rw [dist_zero_right, norm_smul, Real.norm_of_nonneg ht₁_pos.le, hu_norm, mul_one]
        have ha0 : dist a 0 = ‖a‖ := dist_zero_right a
        have ht1_le : t₁ ≤ r₀ := by linarith only [hε₁_pos]
        linarith only [htri, htu0, ha0, ha', ht1_le]
      have haG : a ∈ G := Finset.mem_filter.2 ⟨(Set.Finite.mem_toFinset _).2
        ⟨(hS ha).1, Metric.mem_closedBall.2 (by simpa [dist_zero_right] using ha_norm)⟩, hgt⟩
      have htri : dist (t₁ • u₀) a ≤ dist (t₁ • u₀) (t₁ • u) + dist (t₁ • u) a :=
        dist_triangle _ _ _
      have hpts : dist (t₁ • u₀) (t₁ • u) = t₁ * dist u u₀ := by
        rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg ht₁_pos.le,
          norm_sub_rev]
      have hdu_lt : t₁ * dist u u₀ < dist (t₁ • u₀) a - t₁ := by
        have h1 : dist u u₀ < δ_in := hdu.trans_le (min_le_right _ _)
        dsimp [δ_in] at h1
        rw [dite_eq_left ⟨a, haG⟩, lt_div_iff₀ ht₁_pos] at h1
        have hinf_le := Finset.inf'_le (fun b ↦ dist (t₁ • u₀) b - t₁) haG
        linarith [h1, hinf_le]
      linarith only [htri, hpts, hdu_lt, ha']
    have := (mem_brillouinDom_smul_iff hcd hk hu ht₁_pos.le).1 hmem_u
    linarith [min_le_left (ε / 2) (r₀ / 2)]
  rw [Real.dist_eq, abs_sub_lt_iff]; exact ⟨by linarith, by linarith⟩

/-- Unique intersection of a ray from $0$ with $\partial \mathrm{dom}_k(0, A)$. -/
theorem existsUnique_mem_frontier_brillouinDom {k : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))}
    (hlf : IsLocallyFinitePointSet A) (hcd : IsCoarselyDense A)
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ A) (hk : 1 ≤ k)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    ∃! t : ℝ, 0 ≤ t ∧ t • u ∈ frontier (brillouinDom k 0 A) := by
  have hu_norm : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu
  set r := domRayRadius k A u
  have hr_pos : 0 < r := domRayRadius_pos hlf hcd h0 hk hu
  have hr_frontier : r • u ∈ frontier (brillouinDom k 0 A) := by
    rw [frontier_eq_closure_inter_closure,
      (isClosed_brillouinDom (k := k) (a₀ := 0) (A := A)).closure_eq]
    refine ⟨(mem_brillouinDom_smul_iff hcd hk hu hr_pos.le).2 le_rfl,
      Metric.mem_closure_iff.2 fun ε hε ↦ ⟨(r + ε / 2) • u, fun h ↦ by
        have := (mem_brillouinDom_smul_iff hcd hk hu (by linarith)).1 h; linarith, ?_⟩⟩
    rw [dist_eq_norm, ← sub_smul, norm_smul, hu_norm, mul_one, Real.norm_eq_abs,
      show r - (r + ε / 2) = -(ε / 2) by ring, abs_neg, abs_of_pos (half_pos hε)]; linarith
  refine ⟨r, ⟨hr_pos.le, hr_frontier⟩, fun t ⟨ht0, ht_fr⟩ ↦ by_contra fun hne ↦ ?_⟩
  have ht_mem : t • u ∈ brillouinDom k 0 A := by
    have hsub : frontier (brillouinDom k 0 A) ⊆ brillouinDom k 0 A := by
      rw [frontier_eq_closure_inter_closure,
        (isClosed_brillouinDom (k := k) (a₀ := 0) (A := A)).closure_eq]; exact Set.inter_subset_left
    exact hsub ht_fr
  have ht_lt : t < r := lt_of_le_of_ne ((mem_brillouinDom_smul_iff hcd hk hu ht0).1 ht_mem) hne
  refine ht_fr.2 (mem_interior_iff_mem_nhds.2 (Metric.mem_nhds_iff.2 ?_))
  rcases ht0.eq_or_lt with rfl | ht_pos
  · rw [zero_smul]; exact zero_nhds_brillouinDom hlf h0 hk
  · classical
    have hfin_t : ((A \ {0}) ∩ Metric.closedBall 0 (2 * t + 1)).Finite :=
      (hlf 0 (2 * t + 1)).subset (Set.inter_subset_inter_left _ Set.sdiff_subset)
    let F := hfin_t.toFinset
    let G := F.filter fun a ↦ t < dist (t • u) a
    let δ₁ : ℝ := if hG : G.Nonempty then G.inf' hG (fun a ↦ (dist (t • u) a - t) / 2) else 1
    have hδ₁ : 0 < δ₁ := by
      dsimp [δ₁]; split_ifs with hG
      · exact (Finset.lt_inf'_iff hG).2 fun a ha ↦ by linarith [(Finset.mem_filter.1 ha).2]
      · exact one_pos
    refine ⟨min (1 / 2) δ₁, lt_min (by norm_num) hδ₁, fun y hy S hS ↦
      card_weakCloser_lt_of_lt_domRayRadius hcd hk hu ht_pos ht_lt S fun a ha ↦ ⟨(hS ha).1, ?_⟩⟩
    have hy_norm : dist y 0 ≤ t + 1 / 2 := by
      have htri := dist_triangle y (t • u) 0
      have ht_norm : dist (t • u) 0 = t := by
        rw [dist_zero_right, norm_smul, Real.norm_of_nonneg ht_pos.le, hu_norm, mul_one]
      linarith [Metric.mem_ball.1 hy, min_le_left (1 / 2 : ℝ) δ₁]
    have ha_norm : ‖a‖ ≤ 2 * t + 1 := by
      have htri : dist a 0 ≤ dist y a + dist y 0 := by rw [dist_comm y a]; exact dist_triangle _ _ _
      rw [dist_zero_right] at htri
      have hlt_y : dist y a < dist y 0 := (hS ha).2
      linarith
    by_contra hgt; push Not at hgt
    have haG : a ∈ G := Finset.mem_filter.2 ⟨(Set.Finite.mem_toFinset _).2
      ⟨(hS ha).1, Metric.mem_closedBall.2 (by simpa [dist_zero_right] using ha_norm)⟩, hgt⟩
    have hδ_le : min (1 / 2) δ₁ ≤ (dist (t • u) a - t) / 2 := (min_le_right _ _).trans (by
      dsimp [δ₁]; rw [dite_eq_left ⟨a, haG⟩]; exact Finset.inf'_le _ haG)
    have h1 : dist (t • u) a ≤ dist y (t • u) + dist y a := by
      rw [dist_comm y (t • u)]; exact dist_triangle _ _ _
    have h2 : dist y 0 ≤ dist y (t • u) + dist (t • u) 0 := dist_triangle y (t • u) 0
    have htu0 : dist (t • u) 0 = t := by
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg ht_pos.le, hu_norm, mul_one]
    have hlt_y : dist y a < dist y 0 := (hS ha).2
    have hy_ball : dist y (t • u) < min (1 / 2) δ₁ := Metric.mem_ball.1 hy
    linarith only [hδ_le, h1, h2, htu0, hlt_y, hy_ball]

theorem mem_brillouinZone_smul_iff {k : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))}
    (hlf : IsLocallyFinitePointSet A) (hcd : IsCoarselyDense A)
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ A) (hk : 2 ≤ k)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    {t : ℝ} (ht : 0 ≤ t) :
    t • u ∈ brillouinZone k 0 A ↔ domRayRadius (k - 1) A u ≤ t ∧ t ≤ domRayRadius k A u := by
  have hk1 : 1 ≤ k - 1 := by omega
  have hu_norm : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu
  have hr1_pos : 0 < domRayRadius (k - 1) A u := domRayRadius_pos hlf hcd h0 hk1 hu
  constructor
  · intro hz
    refine ⟨?_, (mem_brillouinDom_smul_iff hcd (by omega) hu ht).1
      (brillouinZone_subset_brillouinDom (by omega) hz)⟩
    by_contra hlt; push Not at hlt
    have ht_pos : 0 < t := ht.lt_of_ne' fun ht0 ↦ by
      have hz' := (mem_brillouinZone_iff_ncard hlf).1 hz
      have h0eq : {b ∈ A \ {0} | dist (0 : EuclideanSpace ℝ (Fin d)) b ≤
          dist (0 : EuclideanSpace ℝ (Fin d)) 0} = ∅ := by
        ext b; simp only [Set.mem_ofPred_eq, dist_self, dist_le_zero, Set.mem_empty_iff_false,
          iff_false, not_and]
        exact fun ⟨_, hb0⟩ h ↦ hb0 h.symm
      have hz_nc : k - 1 ≤ ({b ∈ A \ {0} | dist (0 : EuclideanSpace ℝ (Fin d)) b ≤
          dist (0 : EuclideanSpace ℝ (Fin d)) 0}).ncard := by
        simpa [ht0] using hz'.2
      rw [h0eq, Set.ncard_empty] at hz_nc; omega
    obtain ⟨S, hS_sub, hS_card⟩ := hz.2
    have := card_weakCloser_lt_of_lt_domRayRadius hcd hk1 hu ht_pos hlt S fun b hb ↦ by
      simpa [dist_zero_right, norm_smul, Real.norm_of_nonneg ht_pos.le, hu_norm] using hS_sub hb
    omega
  · rintro ⟨hle1, hle2⟩
    have ht_pos : 0 < t := hr1_pos.trans_le hle1
    refine ⟨fun S hS ↦ Nat.le_pred_of_lt
      ((mem_brillouinDom_smul_iff hcd (by omega) hu ht).2 hle2 S hS), ?_⟩
    have hnc := exists_card_weakCloser_ge_at_domRayRadius hlf hcd hk1 hu
    have hfin : ({b ∈ A \ {0} |
        dist (domRayRadius (k - 1) A u • u) b ≤ domRayRadius (k - 1) A u}).Finite := by
      simpa [dist_zero_right, norm_smul, Real.norm_of_nonneg hr1_pos.le, hu_norm] using
        finite_weakCloser hlf 0 (domRayRadius (k - 1) A u • u)
    refine ⟨hfin.toFinset, fun b hb ↦ ?_, (Set.ncard_eq_toFinset_card _ hfin) ▸ hnc⟩
    have hb' := hfin.mem_toFinset.1 hb
    have hc := (dist_smul_le_iff_rayCrossing_le hu_norm hr1_pos hb'.1.2).1 hb'.2
    refine ⟨hb'.1, ?_⟩
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg ht_pos.le, hu_norm, mul_one]
    exact (dist_smul_le_iff_rayCrossing_le hu_norm ht_pos hb'.1.2).2 ⟨hc.1, hc.2.trans hle1⟩

theorem zero_notMem_brillouinZone {k : ℕ} (hk : 2 ≤ k) (A : Set (EuclideanSpace ℝ (Fin d))) :
    (0 : EuclideanSpace ℝ (Fin d)) ∉ brillouinZone k 0 A := by
  rintro ⟨_, S, hS, hcard⟩
  obtain ⟨b, hb⟩ := Finset.card_pos.1 (by omega : 0 < S.card)
  have hb' := hS hb
  have hb_dist : dist (0 : EuclideanSpace ℝ (Fin d)) b ≤ 0 := by simpa using hb'.2
  exact hb'.1.2 ((dist_le_zero.1 hb_dist).symm)

theorem domRayRadius_mono {j k : ℕ} (hjk : j ≤ k) {A : Set (EuclideanSpace ℝ (Fin d))}
    (hlf : IsLocallyFinitePointSet A) (hcd : IsCoarselyDense A)
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ A) (hj : 1 ≤ j)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    domRayRadius j A u ≤ domRayRadius k A u := by
  have hj_pos : 0 < domRayRadius j A u := domRayRadius_pos hlf hcd h0 hj hu
  exact (mem_brillouinDom_smul_iff hcd (hj.trans hjk) hu hj_pos.le).1
    (brillouinDom_mono hjk 0 A ((mem_brillouinDom_smul_iff hcd hj hu hj_pos.le).2 le_rfl))

/-- Explicit homotopy equivalence between $\mathrm{Zone}_k(0, A)$ ($k \ge 2$) and $S^{d-1}$. -/
noncomputable def brillouinZoneHomotopyEquivSphere
    {d k : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))}
    (hlf : IsLocallyFinitePointSet A) (hcd : IsCoarselyDense A)
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ A) (hk : 2 ≤ k) :
    ContinuousMap.HomotopyEquiv (brillouinZone k 0 A)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  by_cases hd : d = 0
  · subst hd
    have h1 : IsEmpty (brillouinZone k 0 A) := ⟨fun ⟨x, hx⟩ ↦
      zero_notMem_brillouinZone hk A (Subsingleton.elim x 0 ▸ hx)⟩
    have h2 : IsEmpty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 0)) 1) := ⟨fun ⟨x, hx⟩ ↦ by
      rw [Subsingleton.elim x 0, Metric.mem_sphere, dist_self] at hx; norm_num at hx⟩
    exact {
      toFun := ⟨fun x ↦ h1.elim x, continuous_of_discreteTopology⟩
      invFun := ⟨fun y ↦ h2.elim y, continuous_of_discreteTopology⟩
      left_inv := by
        have : (⟨fun y ↦ h2.elim y, continuous_of_discreteTopology⟩ :
            C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 0)) 1, brillouinZone k 0 A)).comp
            ⟨fun x ↦ h1.elim x, continuous_of_discreteTopology⟩ = ContinuousMap.id _ := by
          ext x; exact h1.elim x
        rw [this]
      right_inv := by
        have : (⟨fun x ↦ h1.elim x, continuous_of_discreteTopology⟩ :
            C(brillouinZone k 0 A, Metric.sphere (0 : EuclideanSpace ℝ (Fin 0)) 1)).comp
            ⟨fun y ↦ h2.elim y, continuous_of_discreteTopology⟩ = ContinuousMap.id _ := by
          ext y; exact h2.elim y
        rw [this] }
  · have hk1 : 1 ≤ k - 1 := by omega
    have hcont_r1 : Continuous (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        domRayRadius (k - 1) A u.1) :=
      (continuousOn_domRayRadius hlf hcd h0 hk1).comp_continuous continuous_subtype_val fun u ↦ u.2
    have hto_mem : ∀ x : brillouinZone k 0 A,
        ‖x.1‖⁻¹ • x.1 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := fun x ↦ by
      have hne : x.1 ≠ 0 := fun h ↦
        zero_notMem_brillouinZone hk A (Set.mem_of_eq_of_mem h.symm x.2)
      have hxn := norm_pos_iff.2 hne
      rw [Metric.mem_sphere, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.2 hxn.le), inv_mul_cancel₀ hxn.ne']
    have hto_cont : Continuous (fun x : brillouinZone k 0 A ↦ ‖x.1‖⁻¹ • x.1) :=
      (continuous_subtype_val.norm.inv₀ fun x ↦ norm_ne_zero_iff.2 fun h ↦
        zero_notMem_brillouinZone hk A
          (Set.mem_of_eq_of_mem h.symm x.2)).smul continuous_subtype_val
    let toFunC : C(brillouinZone k 0 A, Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
      ⟨fun x ↦ ⟨‖x.1‖⁻¹ • x.1, hto_mem x⟩, hto_cont.subtype_mk hto_mem⟩
    have hinv_mem : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        domRayRadius (k - 1) A u.1 • u.1 ∈ brillouinZone k 0 A := fun u ↦ by
      have hr := domRayRadius_pos hlf hcd h0 hk1 u.2
      rw [mem_brillouinZone_smul_iff hlf hcd h0 hk u.2 hr.le]
      exact ⟨le_rfl, domRayRadius_mono (Nat.sub_le k 1) hlf hcd h0 hk1 u.2⟩
    let invFunC : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, brillouinZone k 0 A) :=
      ⟨fun u ↦ ⟨domRayRadius (k - 1) A u.1 • u.1, hinv_mem u⟩,
        Continuous.subtype_mk (hcont_r1.smul continuous_subtype_val) hinv_mem⟩
    have hhom_mem : ∀ p : unitInterval × brillouinZone k 0 A,
        ((1 - (p.1 : ℝ)) * ‖p.2.1‖ + (p.1 : ℝ) *
          domRayRadius (k - 1) A (toFunC p.2).1) • (toFunC p.2).1 ∈ brillouinZone k 0 A :=
      fun p ↦ by
        have hne : p.2.1 ≠ 0 := fun h ↦
          zero_notMem_brillouinZone hk A (Set.mem_of_eq_of_mem h.symm p.2.2)
        have hxn := norm_pos_iff.2 hne
        let u := (toFunC p.2).1; have hu := (toFunC p.2).2
        have hx_eq : p.2.1 = ‖p.2.1‖ • u := by
          dsimp [u, toFunC]; rw [smul_smul, mul_inv_cancel₀ hxn.ne', one_smul]
        have hmem_s : ‖p.2.1‖ • u ∈ brillouinZone k 0 A := Set.mem_of_eq_of_mem hx_eq.symm p.2.2
        have hb := (mem_brillouinZone_smul_iff hlf hcd h0 hk hu hxn.le).1 hmem_s
        have hr1 := domRayRadius_pos hlf hcd h0 hk1 hu
        let s := (1 - (p.1 : ℝ)) * ‖p.2.1‖ + (p.1 : ℝ) * domRayRadius (k - 1) A u
        have hlo : domRayRadius (k - 1) A u ≤ s := by
          linarith [mul_le_mul_of_nonneg_left hb.1 (sub_nonneg.2 p.1.2.2)]
        have hhi : s ≤ domRayRadius k A u := by
          linarith [mul_le_mul_of_nonneg_left hb.2 (sub_nonneg.2 p.1.2.2),
            mul_le_mul_of_nonneg_left (domRayRadius_mono (Nat.sub_le k 1) hlf hcd h0 hk1 hu)
              p.1.2.1]
        rw [mem_brillouinZone_smul_iff hlf hcd h0 hk hu (hr1.le.trans hlo)]; exact ⟨hlo, hhi⟩
    have hleft : (ContinuousMap.id _).Homotopic (invFunC.comp toFunC) := ⟨{
      toFun := fun p ↦ ⟨((1 - (p.1 : ℝ)) * ‖p.2.1‖ + (p.1 : ℝ) *
          domRayRadius (k - 1) A (toFunC p.2).1) • (toFunC p.2).1, hhom_mem p⟩
      continuous_toFun := by
        have h1 : Continuous (fun p : unitInterval × brillouinZone k 0 A ↦
            (1 - (p.1 : ℝ)) * ‖p.2.1‖ +
              (p.1 : ℝ) * domRayRadius (k - 1) A (toFunC p.2).1) :=
          (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
              (continuous_subtype_val.comp continuous_snd).norm).add
            ((continuous_subtype_val.comp continuous_fst).mul
              (hcont_r1.comp (toFunC.continuous.comp continuous_snd))))
        have h2 : Continuous (fun p : unitInterval × brillouinZone k 0 A ↦ (toFunC p.2).1) :=
          continuous_subtype_val.comp (toFunC.continuous.comp continuous_snd)
        exact (h1.smul h2).subtype_mk hhom_mem
      map_zero_left := fun x ↦ by
        ext i
        have hne : x.1 ≠ 0 := fun h ↦
          zero_notMem_brillouinZone hk A (Set.mem_of_eq_of_mem h.symm x.2)
        have hxn := norm_ne_zero_iff.2 hne
        simp [toFunC, smul_smul, mul_inv_cancel₀ hxn]
      map_one_left := fun x ↦ by ext i; simp [invFunC, toFunC] }⟩
    have hright : (toFunC.comp invFunC).Homotopic (ContinuousMap.id _) := by
      have heq : toFunC.comp invFunC = ContinuousMap.id _ := by
        ext u i
        have hu_norm : ‖u.1‖ = 1 := by simp
        have hr := domRayRadius_pos hlf hcd h0 hk1 u.2
        simp only [ContinuousMap.comp_apply, ContinuousMap.id_apply, toFunC, invFunC,
          ContinuousMap.coe_mk]
        rw [norm_smul, Real.norm_of_nonneg hr.le, hu_norm, mul_one, smul_smul,
          inv_mul_cancel₀ hr.ne', one_smul]
      rw [heq]
    exact ⟨toFunC, invFunC, hleft.symm, hright⟩

/-- **Thickened Sphere Lemma**: for any locally finite, coarsely
dense point set $A \subseteq \mathbb{R}^d$ with $0 \in A$ and $k \ge 2$, $\mathrm{Zone}_k(0, A)$
is homotopy equivalent to $S^{d-1}$. -/
theorem thickened_sphere {d k : ℕ} {A : Set (EuclideanSpace ℝ (Fin d))}
    (hlf : IsLocallyFinitePointSet A) (hcd : IsCoarselyDense A)
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ A) (hk : 2 ≤ k) :
    Nonempty (ContinuousMap.HomotopyEquiv
      (brillouinZone k 0 A) (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) :=
  ⟨brillouinZoneHomotopyEquivSphere hlf hcd h0 hk⟩

/-! #### Section 3: Minimum and Maximum Distances and Zone Width -/

/-- Minimum Euclidean distance from $a_0$ to $\mathrm{Zone}_k(a_0, A)$. -/
noncomputable def zoneMinDist (k : ℕ) (a₀ : EuclideanSpace ℝ (Fin d))
    (A : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  sInf ((fun x ↦ dist x a₀) '' brillouinZone k a₀ A)

lemma zoneMinDist_def (k : ℕ) (a₀ : EuclideanSpace ℝ (Fin d))
    (A : Set (EuclideanSpace ℝ (Fin d))) :
    zoneMinDist k a₀ A = sInf ((fun x ↦ dist x a₀) '' brillouinZone k a₀ A) := rfl

/-- Maximum Euclidean distance from $a_0$ to $\mathrm{Zone}_k(a_0, A)$. -/
noncomputable def zoneMaxDist (k : ℕ) (a₀ : EuclideanSpace ℝ (Fin d))
    (A : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  sSup ((fun x ↦ dist x a₀) '' brillouinZone k a₀ A)

lemma zoneMaxDist_def (k : ℕ) (a₀ : EuclideanSpace ℝ (Fin d))
    (A : Set (EuclideanSpace ℝ (Fin d))) :
    zoneMaxDist k a₀ A = sSup ((fun x ↦ dist x a₀) '' brillouinZone k a₀ A) := rfl

/-- Width $W_k(a_0) = R_k(a_0) - r_k(a_0)$ of the $k$-th Brillouin zone of $a_0$. -/
noncomputable def zoneWidth (k : ℕ) (a₀ : EuclideanSpace ℝ (Fin d))
    (A : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  zoneMaxDist k a₀ A - zoneMinDist k a₀ A

lemma zoneWidth_def (k : ℕ) (a₀ : EuclideanSpace ℝ (Fin d))
    (A : Set (EuclideanSpace ℝ (Fin d))) :
    zoneWidth k a₀ A = zoneMaxDist k a₀ A - zoneMinDist k a₀ A := rfl

@[simp]
theorem zoneMinDist_vadd (k : ℕ) (v a₀ : EuclideanSpace ℝ (Fin d))
    (A : Set (EuclideanSpace ℝ (Fin d))) :
    zoneMinDist k (v + a₀) (v +ᵥ A) = zoneMinDist k a₀ A := by
  rw [zoneMinDist_def, zoneMinDist_def, ← vadd_eq_add v a₀, brillouinZone_vadd]; congr 1; ext r
  simp only [Set.mem_image, Set.mem_vadd_set, vadd_eq_add]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, hr⟩
    exact ⟨x, hx, by simpa [dist_eq_norm] using hr⟩
  · rintro ⟨x, hx, hr⟩
    exact ⟨v + x, ⟨x, hx, rfl⟩, by simpa [dist_eq_norm] using hr⟩

@[simp]
theorem zoneMaxDist_vadd (k : ℕ) (v a₀ : EuclideanSpace ℝ (Fin d))
    (A : Set (EuclideanSpace ℝ (Fin d))) :
    zoneMaxDist k (v + a₀) (v +ᵥ A) = zoneMaxDist k a₀ A := by
  rw [zoneMaxDist_def, zoneMaxDist_def, ← vadd_eq_add v a₀, brillouinZone_vadd]; congr 1; ext r
  simp only [Set.mem_image, Set.mem_vadd_set, vadd_eq_add]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, hr⟩
    exact ⟨x, hx, by simpa [dist_eq_norm] using hr⟩
  · rintro ⟨x, hx, hr⟩
    exact ⟨v + x, ⟨x, hx, rfl⟩, by simpa [dist_eq_norm] using hr⟩

@[simp]
theorem zoneWidth_vadd (k : ℕ) (v a₀ : EuclideanSpace ℝ (Fin d))
    (A : Set (EuclideanSpace ℝ (Fin d))) :
    zoneWidth k (v + a₀) (v +ᵥ A) = zoneWidth k a₀ A := by
  rw [zoneWidth_def, zoneWidth_def, zoneMaxDist_vadd, zoneMinDist_vadd]

theorem zoneMinDist_intLattice (k : ℕ) {a : EuclideanSpace ℝ (Fin d)} (ha : a ∈ intLattice d) :
    zoneMinDist k a (intLattice d) = zoneMinDist k 0 (intLattice d) := by
  have h := zoneMinDist_vadd k a 0 (intLattice d)
  rwa [vadd_intLattice ha, add_zero] at h

theorem zoneMaxDist_intLattice (k : ℕ) {a : EuclideanSpace ℝ (Fin d)} (ha : a ∈ intLattice d) :
    zoneMaxDist k a (intLattice d) = zoneMaxDist k 0 (intLattice d) := by
  have h := zoneMaxDist_vadd k a 0 (intLattice d)
  rwa [vadd_intLattice ha, add_zero] at h

theorem zoneWidth_intLattice (k : ℕ) {a : EuclideanSpace ℝ (Fin d)} (ha : a ∈ intLattice d) :
    zoneWidth k a (intLattice d) = zoneWidth k 0 (intLattice d) := by
  rw [zoneWidth_def, zoneWidth_def, zoneMaxDist_intLattice k ha, zoneMinDist_intLattice k ha]

end BrillouinZones

end Papers.arxiv_2204_01077

end
