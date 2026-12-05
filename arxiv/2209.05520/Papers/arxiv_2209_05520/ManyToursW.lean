module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabrizio Grandoni, Claire Mathieu, Hang
   Zhou, "Unsplittable Euclidean Capacitated Vehicle Routing: A $(2+\epsilon)$-Approximation
   Algorithm", arXiv:2209.05520, https://arxiv.org/abs/2209.05520. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_05520.ManyToursAlg
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Many-Tours Clustering Cost Analysis (`fact:manytours` & `lem:W`, Section 5.1)

Proves the geometric and clustering bounds for Algorithm 2 (`main.tex:489-536`):

- `fact_manytours` and `fact_manytours_gamma` (Fact 11, `main.tex:490-497`):
  `K * (2 * D_max) ≤ ε * opt` whenever `OPT` has at least `Γ = K * C / ε` tours.
- `ratPolar_card_mul_two_Dmax_le`: rational Pythagorean polar-grid cardinality bound
  `|Z_rat| * (2 * D_max) ≤ 25 * ε * opt`.
- `pathCostPoints`, `segConnCost`, `walkCostPoints_flatMap_le`, `cellTspTour_spec`:
  open path and segment-splicing cost bounds plus per-cell TSP specification.
- `lem_W` (Lemma 12, `main.tex:502-536`): `W ≤ (1 + 11 * ε) * opt` via
  `PolarGrid.polarGrid_karp_patching_sum`, `PolarGrid.trapPerim_le`, and `euclidean_tsp_ptas`.
-/

public section

namespace Papers.arxiv_2209_05520

/-! ### Fact 11 (`fact:manytours`, `main.tex:490-497`) -/

/-- Lower bound `OPT.length * (2 * D_min) ≤ opt I` on any nonempty instance. -/
theorem length_mul_two_minDist_le_opt {I : CVRPInstance} (hpos : 0 < I.n) {OPT : CVRPSolution}
    (hOPT : IsOptimal I OPT) :
    (OPT.length : ℝ) * (2 * I.minDist hpos) ≤ opt I := by
  rw [← hOPT.2, solCost_eq]
  have heach : ∀ t ∈ OPT, 2 * I.minDist hpos ≤ tourCost I t := by
    intro t ht
    have hne := hOPT.1.nonempty_tours t ht
    cases t with
    | nil => exact absurd rfl hne
    | cons i is =>
      have hi : i < I.n := hOPT.1.mem_lt ht List.mem_cons_self
      have h1 : 2 * dist (I.posNat i) I.depot ≤ tourCost I (i :: is) := by
        rw [tourCost_eq]
        exact two_mul_dist_le_tourCostPoints (List.mem_map_of_mem List.mem_cons_self)
      have h2 : I.minDist hpos ≤ I.depotDist ⟨i, hi⟩ := I.minDist_le hpos ⟨i, hi⟩
      rw [CVRPInstance.depotDist_eq, ← I.posNat_of_lt hi] at h2
      linarith
  have hsum : (OPT.map fun _ => 2 * I.minDist hpos).sum ≤ (OPT.map (tourCost I)).sum :=
    List.sum_le_sum heach
  simpa [List.sum_replicate, smul_eq_mul] using hsum

/-- Lower bound `I.totalDemand * (2 * D_min) ≤ opt I` (`main.tex:529`). -/
theorem totalDemand_mul_two_minDist_le_opt {I : CVRPInstance} (hpos : 0 < I.n) :
    I.totalDemand * (2 * I.minDist hpos) ≤ opt I := by
  obtain ⟨OPT, hOPT⟩ := exists_optimal I
  have h1 := totalDemand_le_length hOPT.1
  have h2 := length_mul_two_minDist_le_opt hpos hOPT
  have h3 := mul_le_mul_of_nonneg_right h1 (mul_nonneg zero_le_two (I.minDist_nonneg hpos))
  exact h3.trans h2

/-- **Fact 11 (`fact:manytours`, `main.tex:490-497`)**:
If `OPT` has at least `K * C / ε` tours and `D_max ≤ C * D_min`, then
`K * (2 * D_max) ≤ ε * opt`. -/
theorem fact_manytours {ε C K : ℝ} (hε : 0 < ε) (hC : 0 < C) (hK : 0 ≤ K)
    {I : CVRPInstance} (hpos : 0 < I.n) (hDmax : I.maxDist hpos ≤ C * I.minDist hpos)
    {OPT : CVRPSolution} (hOPT : IsOptimal I OPT) (hGamma : K * C / ε ≤ (OPT.length : ℝ)) :
    K * (2 * I.maxDist hpos) ≤ ε * opt I := by
  have hDmin_nn : 0 ≤ I.minDist hpos := I.minDist_nonneg hpos
  have hopt := length_mul_two_minDist_le_opt hpos hOPT
  calc K * (2 * I.maxDist hpos)
      ≤ K * (2 * (C * I.minDist hpos)) :=
        mul_le_mul_of_nonneg_left (by linarith) hK
    _ = ε * (K * C / ε) * (2 * I.minDist hpos) := by
        field_simp [hε.ne']
    _ ≤ ε * (OPT.length : ℝ) * (2 * I.minDist hpos) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hGamma hε.le)
          (mul_nonneg zero_le_two hDmin_nn)
    _ = ε * ((OPT.length : ℝ) * (2 * I.minDist hpos)) := by ring
    _ ≤ ε * opt I := mul_le_mul_of_nonneg_left hopt hε.le

/-- **Fact 11 (`fact:manytours`, exact `Γ` specialization, `main.tex:490-497`)**:
With `K = 32 * π * C² / ε⁴`, `HasBoundedDistance ε I`, and `OPT.length ≥ gammaThreshold ε`,
we have `K * (2 * D_max) ≤ ε * opt I`. -/
theorem fact_manytours_gamma {ε : ℝ} (hε : 0 < ε)
    {I : CVRPInstance} (hbd : HasBoundedDistance ε I) (hpos : 0 < I.n)
    {OPT : CVRPSolution} (hOPT : IsOptimal I OPT)
    (hGamma : gammaThreshold ε ≤ (OPT.length : ℝ)) :
    (32 * Real.pi * boundedDistConst ε ^ 2 / ε ^ 4) * (2 * I.maxDist hpos) ≤ ε * opt I := by
  have hC := boundedDistConst_pos hε
  have hpi := Real.pi_pos
  have hK_nn : 0 ≤ 32 * Real.pi * boundedDistConst ε ^ 2 / ε ^ 4 := by positivity
  have hGeq : (32 * Real.pi * boundedDistConst ε ^ 2 / ε ^ 4) * boundedDistConst ε / ε =
      gammaThreshold ε := by
    rw [gammaThreshold_eq]; field_simp [hε.ne']
  exact fact_manytours hε hC hK_nn hpos (hbd hpos).2 hOPT (hGeq.symm ▸ hGamma)

/-- Rational polar-grid cardinality bound for `RatPolarParams.ofEpsC (1 / ⌈1 / ε⌉₊) C`:
under `0 < ε ≤ 1 / 2`, `HasBoundedDistance ε I`, and `OPT.length ≥ gammaThreshold ε`,
`|Z_rat| * (2 * D_max) ≤ 25 * ε * opt I`. -/
theorem ratPolar_card_mul_two_Dmax_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    {I : CVRPInstance} (hbd : HasBoundedDistance ε I) (hpos : 0 < I.n)
    {OPT : CVRPSolution} (hOPT : IsOptimal I OPT)
    (hGamma : gammaThreshold ε ≤ (OPT.length : ℝ)) :
    let qDen : ℕ := Nat.ceil (1 / ε)
    let δ : ℝ := (1 : ℝ) / (qDen : ℝ)
    let rp := RatPolarParams.ofEpsC δ (boundedDistConst ε)
    (rp.allIdxs.length : ℝ) * (2 * I.maxDist hpos) ≤ 25 * ε * opt I := by
  intro qDen δ rp
  have hC1 : 1 ≤ boundedDistConst ε := one_le_boundedDistConst hε0 (by linarith)
  have hCpos : 0 < boundedDistConst ε := by linarith
  have hqDen_ge : 1 / ε ≤ (qDen : ℝ) := Nat.le_ceil (1 / ε)
  have hqDen_lt : (qDen : ℝ) < 1 / ε + 1 := Nat.ceil_lt_add_one (by positivity)
  have h1e_ge2 : (2 : ℝ) ≤ 1 / ε := (le_div_iff₀ hε0).mpr (by linarith)
  have hqDen_le : (qDen : ℝ) ≤ 3 / (2 * ε) := by
    have : 1 ≤ (1 / ε) / 2 := by linarith
    have hEq : 1 / ε + (1 / ε) / 2 = 3 / (2 * ε) := by ring
    linarith
  have hqDen_pos : (0 : ℝ) < (qDen : ℝ) := by linarith
  have hδ0 : 0 < δ := div_pos one_pos hqDen_pos
  have hδ_le_ε : δ ≤ ε := by
    dsimp only [δ]; rw [div_le_iff₀ hqDen_pos]
    rw [div_le_iff₀ hε0] at hqDen_ge; linarith
  have hδ_ge : (2 / 3 : ℝ) * ε ≤ δ := by
    dsimp only [δ]; rw [le_div_iff₀ hqDen_pos]
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * ε)] at hqDen_le; linarith
  have hδ1 : δ ≤ 1 / 2 := hδ_le_ε.trans hε1
  have hδsq_pos : 0 < δ ^ 2 := sq_pos_of_pos hδ0
  have hCδ_ge4 : 4 ≤ boundedDistConst ε / δ ^ 2 := by
    rw [le_div_iff₀ hδsq_pos]; nlinarith
  have hN1_le : (rp.N1 : ℝ) ≤ 13 * boundedDistConst ε / δ ^ 2 := by
    have hlt := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 12 * boundedDistConst ε / δ ^ 2 by positivity)
    have hEq : (rp.N1 : ℝ) = (Nat.ceil (12 * boundedDistConst ε / δ ^ 2) : ℝ) + 2 := by
      dsimp only [rp]; rw [RatPolarParams.ofEpsC_N1]; push_cast; rfl
    have h1 : 13 * boundedDistConst ε / δ ^ 2 =
        12 * boundedDistConst ε / δ ^ 2 + boundedDistConst ε / δ ^ 2 := by ring
    linarith
  have hN2_le : (rp.N2 : ℝ) ≤ 36 * boundedDistConst ε / δ ^ 2 := by
    have hlt := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 8 * boundedDistConst ε / δ ^ 2 by positivity)
    have hEq : (rp.N2 : ℝ) = 4 * ((Nat.ceil (8 * boundedDistConst ε / δ ^ 2) : ℝ) + 1) := by
      dsimp only [rp]; rw [RatPolarParams.ofEpsC_N2]; push_cast; rfl
    have h1 : 4 * (8 * boundedDistConst ε / δ ^ 2 + 2) =
        32 * boundedDistConst ε / δ ^ 2 + 8 := by ring
    have h2 : 36 * boundedDistConst ε / δ ^ 2 =
        32 * boundedDistConst ε / δ ^ 2 + 4 * (boundedDistConst ε / δ ^ 2) := by ring
    linarith
  have hlen_eq : (rp.allIdxs.length : ℝ) = (rp.N1 : ℝ) * (rp.N2 : ℝ) := by
    have : rp.allIdxs.length = rp.N1 * rp.N2 := by
      rw [RatPolarParams.allIdxs_eq]
      simp [List.length_flatMap, List.sum_replicate, smul_eq_mul]
    exact_mod_cast this
  have hcard_δ : (rp.allIdxs.length : ℝ) ≤ 468 * boundedDistConst ε ^ 2 / δ ^ 4 := by
    rw [hlen_eq]
    have hmul := mul_le_mul hN1_le hN2_le (Nat.cast_nonneg _) (by positivity)
    have hEq : (13 * boundedDistConst ε / δ ^ 2) * (36 * boundedDistConst ε / δ ^ 2) =
        468 * boundedDistConst ε ^ 2 / δ ^ 4 := by ring
    linarith
  have hpow4 : (16 / 81 : ℝ) * ε ^ 4 ≤ δ ^ 4 := by
    have h1 : ((2 / 3 : ℝ) * ε) ^ 4 ≤ δ ^ 4 :=
      pow_le_pow_left₀ (by positivity) hδ_ge 4
    have h2 : ((2 / 3 : ℝ) * ε) ^ 4 = (16 / 81 : ℝ) * ε ^ 4 := by ring
    linarith
  have hcard_ε : (rp.allIdxs.length : ℝ) ≤
      25 * (32 * Real.pi * boundedDistConst ε ^ 2 / ε ^ 4) := by
    have hdiv : 468 * boundedDistConst ε ^ 2 / δ ^ 4 ≤
        468 * boundedDistConst ε ^ 2 / ((16 / 81 : ℝ) * ε ^ 4) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hpow4
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hnum : 468 / (16 / 81 : ℝ) ≤ 25 * (32 * Real.pi) := by linarith
    have h2 : 468 * boundedDistConst ε ^ 2 / ((16 / 81 : ℝ) * ε ^ 4) =
        (468 / (16 / 81 : ℝ)) * (boundedDistConst ε ^ 2 / ε ^ 4) := by ring
    have h3 : 25 * (32 * Real.pi * boundedDistConst ε ^ 2 / ε ^ 4) =
        (25 * (32 * Real.pi)) * (boundedDistConst ε ^ 2 / ε ^ 4) := by ring
    rw [h2] at hdiv
    rw [h3]
    exact (hcard_δ.trans hdiv).trans
      (mul_le_mul_of_nonneg_right hnum (by positivity))
  have hfg := fact_manytours_gamma hε0 hbd hpos hOPT hGamma
  have hDmax_nn : 0 ≤ 2 * I.maxDist hpos := by
    linarith [I.minDist_nonneg hpos, I.minDist_le_maxDist hpos]
  calc (rp.allIdxs.length : ℝ) * (2 * I.maxDist hpos)
      ≤ 25 * (32 * Real.pi * boundedDistConst ε ^ 2 / ε ^ 4) * (2 * I.maxDist hpos) :=
        mul_le_mul_of_nonneg_right hcard_ε hDmax_nn
    _ = 25 * ((32 * Real.pi * boundedDistConst ε ^ 2 / ε ^ 4) * (2 * I.maxDist hpos)) := by ring
    _ ≤ 25 * (ε * opt I) := mul_le_mul_of_nonneg_left hfg (by norm_num)
    _ = 25 * ε * opt I := by ring

/-- Helper: `rp.allIdxs` has no duplicate grid indices. -/
theorem allIdxs_nodup (rp : RatPolarParams) : rp.allIdxs.Nodup := by
  rw [RatPolarParams.allIdxs_eq]
  rw [List.nodup_flatMap]
  refine ⟨fun i _ => (List.nodup_range).map fun _ _ h => (Prod.mk.inj h).2, ?_⟩
  exact List.nodup_range.imp fun hab =>
    List.disjoint_iff_ne.mpr fun p hp q hq hEq => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hq
      exact hab (congrArg Prod.fst hEq)

/-- Helper: summing a `flatMap` equals summing the per-item sums. -/
theorem sum_flatMap_real {α : Type*} (l : List α) (f : α → List ℝ) :
    (l.flatMap f).sum = (l.map fun a => (f a).sum).sum := by
  induction l with
  | nil => simp
  | cons a as ih => simp only [List.flatMap_cons, List.sum_append, List.map_cons, List.sum_cons, ih]

/-- Helper: summing over `List.range k` matches summing over `Fin k`. -/
theorem sum_range_eq_fin {k : ℕ} (f : ℕ → ℝ) :
    ((List.range k).map f).sum = ∑ i : Fin k, f i.1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, Fin.sum_univ_castSucc, ih]
    rfl

/-! ### Open Path Cost, Segment Connection Cost, and Tour Expansion -/

/-- Open polygonal path length of a list of points (`0` for `≤ 1` point). -/
noncomputable def pathCostPoints : List Plane → ℝ
  | [] => 0
  | [_] => 0
  | p :: q :: rest => dist p q + pathCostPoints (q :: rest)

@[simp] theorem pathCostPoints_nil : pathCostPoints [] = 0 := by
  unfold pathCostPoints; rfl

@[simp] theorem pathCostPoints_singleton (p : Plane) : pathCostPoints [p] = 0 := by
  unfold pathCostPoints; rfl

@[simp] theorem pathCostPoints_cons_cons (p q : Plane) (rest : List Plane) :
    pathCostPoints (p :: q :: rest) = dist p q + pathCostPoints (q :: rest) := by
  conv_lhs => unfold pathCostPoints

theorem pathCostPoints_nonneg : ∀ l : List Plane, 0 ≤ pathCostPoints l
  | [] => by simp
  | [_] => by simp
  | p :: q :: rest => by
    rw [pathCostPoints_cons_cons]
    exact add_nonneg (dist_nonneg (x := p) (y := q)) (pathCostPoints_nonneg (q :: rest))

theorem walkCostPoints_eq_pathCostPoints_add :
    ∀ (p : Plane) (ps : List Plane) (b : Plane),
      walkCostPoints p ps b =
        pathCostPoints (p :: ps) + dist ((p :: ps).getLast (List.cons_ne_nil _ _)) b
  | p, [], b => by simp [walkCostPoints_nil]
  | p, q :: rest, b => by
    rw [walkCostPoints_cons, walkCostPoints_eq_pathCostPoints_add q rest b,
      pathCostPoints_cons_cons, List.getLast_cons_cons, add_assoc]

theorem pathCostPoints_le_cycleCostPoints :
    ∀ l : List Plane, pathCostPoints l ≤ cycleCostPoints l
  | [] => by simp only [pathCostPoints_nil]; exact cycleCostPoints_nonneg []
  | p :: ps => by
    rw [cycleCostPoints_cons_eq, walkCostPoints_eq_pathCostPoints_add]
    linarith [dist_nonneg (x := (p :: ps).getLast (List.cons_ne_nil _ _)) (y := p)]

theorem pathCostPoints_append_le :
    ∀ l₁ l₂ : List Plane, pathCostPoints l₁ + pathCostPoints l₂ ≤ pathCostPoints (l₁ ++ l₂)
  | [], l₂ => by simp
  | [p], [] => by simp
  | [p], q :: qs => by simp
  | p :: q :: rest, l₂ => by
    have ih := pathCostPoints_append_le (q :: rest) l₂
    simp only [List.cons_append, pathCostPoints_cons_cons] at ih ⊢
    linarith

theorem sum_pathCostPoints_le_cycleCostPoints :
    ∀ segs : List (List Plane), (segs.map pathCostPoints).sum ≤ cycleCostPoints segs.flatten := by
  have hle : ∀ segs : List (List Plane),
      (segs.map pathCostPoints).sum ≤ pathCostPoints segs.flatten := by
    intro segs
    induction segs with
    | nil => simp
    | cons s ss ih =>
      simp only [List.map_cons, List.sum_cons, List.flatten_cons]
      linarith [ih, pathCostPoints_append_le s ss.flatten]
  intro segs
  exact (hle segs).trans (pathCostPoints_le_cycleCostPoints _)

/-- Cost of traversing a segment `pts` and connecting its two endpoints to center `z`
(`main.tex:475,504`). -/
noncomputable def segConnCost (z : Plane) : List Plane → ℝ
  | [] => 0
  | p :: ps =>
    dist z p + pathCostPoints (p :: ps) + dist ((p :: ps).getLast (List.cons_ne_nil _ _)) z

@[simp] theorem segConnCost_nil (z : Plane) : segConnCost z [] = 0 := by
  unfold segConnCost; rfl

theorem segConnCost_cons (z p : Plane) (ps : List Plane) :
    segConnCost z (p :: ps) =
      dist z p + pathCostPoints (p :: ps) + dist ((p :: ps).getLast (List.cons_ne_nil _ _)) z := by
  unfold segConnCost; rfl

@[simp] theorem segConnCost_singleton_self (p : Plane) : segConnCost p [p] = 0 := by
  rw [segConnCost_cons]; simp

theorem segConnCost_nonneg (z : Plane) (pts : List Plane) : 0 ≤ segConnCost z pts := by
  cases pts with
  | nil => simp
  | cons p ps =>
    rw [segConnCost_cons]
    linarith [dist_nonneg (x := z) (y := p), pathCostPoints_nonneg (p :: ps),
      dist_nonneg (x := (p :: ps).getLast (List.cons_ne_nil _ _)) (y := z)]

theorem segConnCost_le_path_add_two_mul {z : Plane} {pts : List Plane} {r : ℝ}
    (hr : 0 ≤ r) (hclose : ∀ p ∈ pts, dist p z ≤ r) :
    segConnCost z pts ≤ pathCostPoints pts + 2 * r := by
  cases pts with
  | nil => simp; linarith
  | cons p ps =>
    rw [segConnCost_cons]
    have h1 : dist z p ≤ r := by
      rw [dist_comm]; exact hclose p List.mem_cons_self
    have h2 : dist ((p :: ps).getLast (List.cons_ne_nil _ _)) z ≤ r :=
      hclose _ (List.getLast_mem (List.cons_ne_nil _ _))
    linarith

private theorem walkCostPoints_start_triangle (a a' b : Plane) :
    ∀ l : List Plane, walkCostPoints a l b ≤ dist a a' + walkCostPoints a' l b
  | [] => by simp only [walkCostPoints_nil]; exact dist_triangle a a' b
  | p :: ps => by
    simp only [walkCostPoints_cons]
    linarith [dist_triangle a a' p]

private theorem walkCostPoints_cons_append_eq (a p : Plane) (ps rest : List Plane) (b : Plane) :
    walkCostPoints a ((p :: ps) ++ rest) b =
      dist a p + pathCostPoints (p :: ps) +
        walkCostPoints ((p :: ps).getLast (List.cons_ne_nil _ _)) rest b := by
  induction ps generalizing a p with
  | nil =>
    simp [walkCostPoints_cons]
  | cons q qs ih =>
    have h := ih p q
    simp only [List.cons_append, walkCostPoints_cons, pathCostPoints_cons_cons,
      List.getLast_cons_cons] at h ⊢
    linarith

/-- Splicing nonempty segments `(z, segPts)` into a walk increases walk cost by at most the sum
of `segConnCost z segPts`. -/
theorem walkCostPoints_flatMap_le :
    ∀ (items : List (Plane × List Plane)), (∀ it ∈ items, it.2 ≠ []) →
      ∀ (a b : Plane),
        walkCostPoints a (items.flatMap Prod.snd) b ≤
          walkCostPoints a (items.map Prod.fst) b +
            (items.map fun it => segConnCost it.1 it.2).sum
  | [], _, a, b => by simp
  | it :: rest, hne, a, b => by
    rcases it with ⟨z, pts⟩
    cases pts with
    | nil => exact absurd rfl (hne (z, []) List.mem_cons_self)
    | cons p ps =>
      have ih := walkCostPoints_flatMap_le rest
        (fun u hu => hne u (List.mem_cons_of_mem _ hu)) z b
      simp only [List.flatMap_cons, List.map_cons, List.sum_cons, walkCostPoints_cons]
      rw [walkCostPoints_cons_append_eq, segConnCost_cons]
      have htri1 : dist a p ≤ dist a z + dist z p := dist_triangle a z p
      have htri2 := walkCostPoints_start_triangle
        ((p :: ps).getLast (List.cons_ne_nil _ _)) z b (rest.flatMap Prod.snd)
      linarith

/-- Cyclic rotation preserves closed TSP cycle length `cycleCostPoints`. -/
theorem cycleCostPoints_rotate (l₁ l₂ : List Plane) :
    cycleCostPoints (l₁ ++ l₂) = cycleCostPoints (l₂ ++ l₁) := by
  cases l₁ with
  | nil => simp
  | cons a as =>
    cases l₂ with
    | nil => simp
    | cons b bs =>
      have h1 : (a :: as) ++ (b :: bs) = a :: (as ++ b :: bs) := rfl
      have h2 : (b :: bs) ++ (a :: as) = b :: (bs ++ a :: as) := rfl
      rw [h1, h2, cycleCostPoints_cons_eq, cycleCostPoints_cons_eq,
        walkCostPoints_append, walkCostPoints_append]
      ring

private theorem walkCostPoints_replicate_eq (p : Plane) :
    ∀ (k : ℕ) (rest : List Plane) (b : Plane),
      walkCostPoints p (List.replicate k p ++ rest) b = walkCostPoints p rest b
  | 0, rest, b => by simp
  | k + 1, rest, b => by
    rw [List.replicate_succ, List.cons_append, walkCostPoints_cons, dist_self, zero_add]
    exact walkCostPoints_replicate_eq p k rest b

/-- Duplicating consecutive identical points preserves `cycleCostPoints` (handles coincident
terminals in a Voronoi cell when lifting a `Nodup` cycle from `polarGrid_karp_patching_sum`). -/
theorem cycleCostPoints_expand_dups {α : Type*} (pos : α → Plane) (Q : List α)
    {cyc : List Plane} (hcyc : cyc.Perm (Q.map pos).dedup) :
    ∃ t : List α, t.Perm Q ∧ cycleCostPoints (t.map pos) = cycleCostPoints cyc := by
  classical
  let grp (p : Plane) : List α := Q.filter fun u => decide (pos u = p)
  let t : List α := cyc.flatMap grp
  have hnd : cyc.Nodup := hcyc.nodup_iff.mpr (List.nodup_dedup _)
  have ht_perm : t.Perm Q := by
    have hcount : ∀ u : α, t.count u = Q.count u := by
      intro u
      have hmem_map : pos u ∈ Q.map pos → pos u ∈ cyc := fun hm =>
        hcyc.mem_iff.mpr (List.mem_dedup.mpr hm)
      by_cases hu : u ∈ Q
      · have hpu : pos u ∈ cyc := hmem_map (List.mem_map_of_mem hu)
        obtain ⟨l₁, l₂, hcyc_eq⟩ := List.append_of_mem hpu
        have hnot1 : pos u ∉ l₁ := by
          rw [hcyc_eq, List.nodup_append] at hnd
          intro h1; exact hnd.2.2 (pos u) h1 (pos u) List.mem_cons_self rfl
        have hnot2 : pos u ∉ l₂ := by
          rw [hcyc_eq, List.nodup_append] at hnd
          exact (List.nodup_cons.mp hnd.2.1).1
        have hzero : ∀ l : List Plane, pos u ∉ l → (l.flatMap grp).count u = 0 := by
          intro l hnl
          rw [List.count_eq_zero]
          intro hmem
          obtain ⟨p, hp, hgu⟩ := List.mem_flatMap.mp hmem
          have heq : pos u = p := of_decide_eq_true (List.mem_filter.mp hgu).2
          exact hnl (heq ▸ hp)
        have hgrp_cnt : (grp (pos u)).count u = Q.count u := by
          dsimp only [grp]
          rw [List.count_filter]
          simp
        dsimp only [t]
        rw [hcyc_eq, List.flatMap_append, List.flatMap_cons, List.count_append,
          List.count_append, hzero l₁ hnot1, hzero l₂ hnot2, hgrp_cnt, zero_add, add_zero]
      · have h0 : Q.count u = 0 := List.count_eq_zero.mpr hu
        rw [h0, List.count_eq_zero]
        intro hmem
        obtain ⟨_, _, hgu⟩ := List.mem_flatMap.mp hmem
        exact hu (List.mem_filter.mp hgu).1
    exact List.perm_iff_count.mpr hcount
  refine ⟨t, ht_perm, ?_⟩
  have hgrp_map : ∀ p ∈ cyc, ∃ k : ℕ, (grp p).map pos = p :: List.replicate k p := by
    intro p hp
    have hp_mem : p ∈ Q.map pos := List.mem_dedup.mp (hcyc.mem_iff.mp hp)
    obtain ⟨u, huQ, hpu⟩ := List.mem_map.mp hp_mem
    have hne : grp p ≠ [] := by
      intro hnil
      have : u ∈ grp p := List.mem_filter.mpr ⟨huQ, decide_eq_true hpu⟩
      rw [hnil] at this; simp at this
    have hall : ∀ q ∈ (grp p).map pos, q = p := by
      intro q hq
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hq
      exact of_decide_eq_true (List.mem_filter.mp hv).2
    have hlen_pos : 0 < (grp p).length := List.length_pos_iff.mpr hne
    refine ⟨(grp p).length - 1, ?_⟩
    refine List.ext_getElem (by simp; omega) fun i hi1 hi2 => ?_
    have h1 := hall _ (List.getElem_mem hi1)
    cases i with
    | zero => simpa using h1
    | succ j => simpa using h1
  cases hcyc_eq : cyc with
  | nil => simp [t, hcyc_eq]
  | cons c cs =>
    have hwalk_exp : ∀ (a : Plane) (l : List Plane) (b : Plane),
        (∀ p ∈ l, ∃ k : ℕ, (grp p).map pos = p :: List.replicate k p) →
        walkCostPoints a ((l.flatMap grp).map pos) b = walkCostPoints a l b := by
      intro a l b hl
      induction l generalizing a with
      | nil => simp
      | cons p ps ih =>
        obtain ⟨k, hk⟩ := hl p List.mem_cons_self
        rw [List.flatMap_cons, List.map_append, hk, List.cons_append, walkCostPoints_cons,
          walkCostPoints_replicate_eq, ih p fun q hq => hl q (List.mem_cons_of_mem _ hq),
          walkCostPoints_cons]
    obtain ⟨k0, hk0⟩ := hgrp_map c (hcyc_eq ▸ List.mem_cons_self)
    have ht_map : t.map pos = c :: (List.replicate k0 c ++ (cs.flatMap grp).map pos) := by
      dsimp only [t]
      rw [hcyc_eq, List.flatMap_cons, List.map_append, hk0, List.cons_append]
    rw [ht_map, cycleCostPoints_cons_eq, cycleCostPoints_cons_eq,
      walkCostPoints_replicate_eq]
    exact hwalk_exp c cs c fun q hq => hgrp_map q (hcyc_eq ▸ List.mem_cons_of_mem _ hq)

/-! ### Per-Cell TSP Specification (`cellTspTour_spec`) -/

/-- Exact permutation and `(1 + δ)`-approximation guarantee for `cellTspTour` on any Voronoi
cell. -/
theorem cellTspTour_spec {δ : ℝ} (hδ : 0 < δ) {algTSP : RatCVRPInput → CVRPSolution}
    (halgTSP : ∀ (y : RatCVRPInput) (hy : y.ValidNonneg),
      (y.toInstance hy).totalDemand ≤ 1 →
      Feasible (y.toInstance hy) (algTSP y) ∧
        (algTSP y).length ≤ 1 ∧
        solCost (y.toInstance hy) (algTSP y) ≤ (1 + δ) * opt (y.toInstance hy))
    (x : RatCVRPInput) (hx : x.ValidNonneg)
    (Qij : List (ℕ × ℕ)) (hQlt : ∀ u ∈ Qij, u.1 < x.2.length)
    {cyc : List Plane} (hcyc : cyc.Perm (Qij.map fun u => (x.toInstance hx).posNat u.1).dedup) :
    (cellTspTour algTSP x Qij).Perm Qij ∧
      cycleCostPoints ((cellTspTour algTSP x Qij).map fun u => (x.toInstance hx).posNat u.1) ≤
        (1 + δ) * cycleCostPoints cyc := by
  set I := x.toInstance hx
  cases Qij with
  | nil =>
    have hnil : cyc = [] := (List.Perm.nil_eq (by simpa using hcyc.symm)).symm
    subst hnil
    refine ⟨List.Perm.nil, ?_⟩
    simp only [cellTspTour_nil, List.map_nil]
    exact le_mul_of_one_le_left (cycleCostPoints_nonneg []) (by linarith)
  | cons v0 rest =>
    cases rest with
    | nil =>
      refine ⟨List.Perm.refl _, ?_⟩
      simp only [cellTspTour_singleton, List.map_singleton, cycleCostPoints_cons_eq,
        walkCostPoints_nil, dist_self]
      exact mul_nonneg (by linarith) (cycleCostPoints_nonneg cyc)
    | cons r0 rs =>
      set rest := r0 :: rs
      set tspIn := cellTspInput x v0 rest
      have htsp_val : tspIn.ValidNonneg := by
        intro p hp
        obtain ⟨u, _, rfl⟩ := List.mem_map.mp hp
        exact ⟨le_rfl, zero_le_one⟩
      set Itsp := tspIn.toInstance htsp_val
      have htsp_Y : Itsp.totalDemand ≤ 1 := by
        have h0 : Itsp.totalDemand = 0 := by
          rw [← sum_map_demandNat_range]
          refine List.sum_eq_zero fun r hr => ?_
          obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
          have hi_lt : i < Itsp.n := List.mem_range.mp hi
          rw [Itsp.demandNat_of_lt hi_lt]
          change ((tspIn.2[i]'hi_lt).2 : ℝ) = 0
          have : (tspIn.2[i]'hi_lt).2 = 0 := by simp [tspIn, cellTspInput_eq]
          rw [this]; simp
        linarith
      obtain ⟨hfeasT, hlenT, hcostT⟩ := halgTSP tspIn htsp_val htsp_Y
      have hItsp_n : Itsp.n = rest.length := List.length_map _
      have hex_ord : ∃ ord : List ℕ, algTSP tspIn = [ord] := by
        cases hsol : algTSP tspIn with
        | nil =>
          have hcov := hfeasT.covers_exact
          rw [hsol, hItsp_n] at hcov
          have hlen0 := hcov.length_eq
          simp [rest] at hlen0
        | cons ord tl =>
          cases tl with
          | nil => exact ⟨ord, rfl⟩
          | cons _ _ => rw [hsol] at hlenT; simp at hlenT
      obtain ⟨ord, hord_eq⟩ := hex_ord
      have hord_perm : ord.Perm (List.range rest.length) := by
        have hcov := hfeasT.covers_exact
        rw [hord_eq, hItsp_n] at hcov
        simpa using hcov
      have hcell_eq :
          cellTspTour algTSP x (v0 :: rest) = v0 :: ord.map (fun k => rest.getD k v0) := by
        simp [rest, cellTspTour_cons_cons, tspIn, hord_eq]
      have hrest_map : (List.range rest.length).map (fun k => rest.getD k v0) = rest := by
        refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
        simp only [List.getElem_map, List.getElem_range]
        exact getD_of_lt rest v0 hi2
      have hperm_out : (cellTspTour algTSP x (v0 :: rest)).Perm (v0 :: rest) := by
        rw [hcell_eq]
        exact List.Perm.cons v0 ((hord_perm.map _).trans (by rw [hrest_map]))
      refine ⟨hperm_out, ?_⟩
      have hdep_eq : Itsp.depot = I.posNat v0.1 := by
        have hv0_lt : v0.1 < x.2.length := hQlt v0 List.mem_cons_self
        rw [I.posNat_of_lt hv0_lt]
        change ratPointToPlane (x.2.getD v0.1 ((0, 0), 0)).1 =
          ratPointToPlane (x.2.get ⟨v0.1, hv0_lt⟩).1
        rw [getD_of_lt _ _ hv0_lt]; rfl
      have hpos_eq : ∀ k < rest.length,
          Itsp.posNat k = I.posNat (rest.getD k v0).1 := by
        intro k hk
        have hk' : k < Itsp.n := hItsp_n ▸ hk
        rw [Itsp.posNat_of_lt hk']
        have hget : rest.getD k v0 = rest[k]'hk := getD_of_lt rest v0 hk
        have hu_lt : (rest[k]'hk).1 < x.2.length :=
          hQlt _ (List.mem_cons_of_mem v0 (List.getElem_mem hk))
        rw [hget, I.posNat_of_lt hu_lt]
        change ratPointToPlane (tspIn.2[k]'hk').1 =
          ratPointToPlane (x.2.get ⟨(rest[k]'hk).1, hu_lt⟩).1
        simp only [tspIn, cellTspInput_eq, List.getElem_map]
        rw [getD_of_lt _ _ hu_lt]; rfl
      have hcyc_eq_sol :
          cycleCostPoints ((cellTspTour algTSP x (v0 :: rest)).map fun u => I.posNat u.1) =
            solCost Itsp (algTSP tspIn) := by
        rw [hcell_eq, hord_eq, solCost_cons, solCost_nil, add_zero, tourCost_eq,
          List.map_cons, cycleCostPoints_cons_eq, hdep_eq]
        have hord_ne : ord ≠ [] := hfeasT.nonempty_tours ord (by rw [hord_eq]; simp)
        have hmap_ne : (ord.map Itsp.posNat) ≠ [] := by simp [hord_ne]
        rw [tourCostPoints_eq_walkCostPoints hmap_ne, List.map_map]
        congr 1
        refine List.map_congr_left fun k hk => ?_
        have hk_lt : k < rest.length := List.mem_range.mp (hord_perm.subset hk)
        exact (hpos_eq k hk_lt).symm
      have hopt_le_cyc : opt Itsp ≤ cycleCostPoints cyc := by
        obtain ⟨t0, ht0_perm, ht0_cost⟩ :=
          cycleCostPoints_expand_dups (fun u : ℕ × ℕ => I.posNat u.1) (v0 :: rest) hcyc
        let tagged : List ((ℕ × ℕ) × ℕ) := (v0 :: rest).zipIdx
        have htag_fst : tagged.map Prod.fst = v0 :: rest := by
          refine List.ext_getElem (by simp [tagged]) fun i hi1 hi2 => by simp [tagged]
        have ht0_zip : ∃ t1 : List ((ℕ × ℕ) × ℕ), t1.Perm tagged ∧ t1.map Prod.fst = t0 := by
          have hgen : ∀ {l₁ l₂ : List (ℕ × ℕ)}, l₁.Perm l₂ → ∀ (b : List ((ℕ × ℕ) × ℕ)),
              b.map Prod.fst = l₂ → ∃ c : List ((ℕ × ℕ) × ℕ), c.Perm b ∧ c.map Prod.fst = l₁ := by
            intro l₁ l₂ h
            induction h with
            | nil =>
              intro b hb
              cases b with | nil => exact ⟨[], List.Perm.nil, rfl⟩ | cons _ _ => simp at hb
            | cons x _ ih =>
              intro b hb
              cases b with
              | nil => simp at hb
              | cons y bs =>
                simp only [List.map_cons, List.cons.injEq] at hb
                obtain ⟨c, hc, hcm⟩ := ih bs hb.2
                exact ⟨y :: c, hc.cons y, by simp [hb.1, hcm]⟩
            | swap x y l =>
              intro b hb
              cases b with
              | nil => simp at hb
              | cons a bs =>
                cases bs with
                | nil => simp at hb
                | cons b' cs =>
                  simp only [List.map_cons, List.cons.injEq] at hb
                  exact ⟨b' :: a :: cs, List.Perm.swap a b' cs, by simp [hb.1, hb.2.1, hb.2.2]⟩
            | trans _ _ ih1 ih2 =>
              intro b hb
              obtain ⟨c2, hc2, hcm2⟩ := ih2 b hb
              obtain ⟨c1, hc1, hcm1⟩ := ih1 c2 hcm2
              exact ⟨c1, hc1.trans hc2, hcm1⟩
          exact hgen ht0_perm tagged htag_fst
        obtain ⟨t1, ht1_perm, ht1_fst⟩ := ht0_zip
        have hv0_mem : (v0, 0) ∈ t1 := ht1_perm.mem_iff.mpr (by simp [tagged])
        obtain ⟨pre, suf, ht1_eq⟩ := List.append_of_mem hv0_mem
        let rot := (v0, 0) :: (suf ++ pre)
        have hrot_perm : rot.Perm tagged := by
          have h1 : rot.Perm (pre ++ (v0, 0) :: suf) := by
            change ((v0, 0) :: suf ++ pre).Perm (pre ++ (v0, 0) :: suf)
            exact List.perm_append_comm
          exact h1.trans (ht1_eq ▸ ht1_perm)
        have htail_perm : (suf ++ pre).Perm (rest.zipIdx.map fun p => (p.1, p.2 + 1)) := by
          have htag_cons : tagged = (v0, 0) :: rest.zipIdx.map (fun p => (p.1, p.2 + 1)) := by
            dsimp only [tagged]
            rw [List.zipIdx_cons, List.zipIdx_succ]
          rw [htag_cons] at hrot_perm
          exact (List.perm_cons (v0, 0)).mp hrot_perm
        let ord0 : List ℕ := (suf ++ pre).map fun p => p.2 - 1
        have hord0_perm : ord0.Perm (List.range rest.length) := by
          have h1 := htail_perm.map (fun p : (ℕ × ℕ) × ℕ => p.2 - 1)
          have h2 : (rest.zipIdx.map (fun p => (p.1, p.2 + 1))).map (fun p => p.2 - 1) =
              List.range rest.length := by
            refine List.ext_getElem (by simp) fun i hi1 hi2 => by simp
          exact h1.trans (by rw [h2])
        have hord0_feas : Feasible Itsp [ord0] := by
          refine ⟨fun t ht => ?_, ?_, fun t ht => ?_⟩
          · simp only [List.mem_singleton] at ht; subst ht
            exact List.ne_nil_of_length_pos
              (by rw [hord0_perm.length_eq, List.length_range]; simp [rest])
          · rw [List.flatten_singleton, hItsp_n]; exact hord0_perm
          · simp only [List.mem_singleton] at ht; subst ht
            rw [tourDemand_eq]
            have h0 : ∀ k ∈ ord0, Itsp.demandNat k = 0 := fun k hk => by
              have hk' : k < Itsp.n := hItsp_n ▸ List.mem_range.mp (hord0_perm.subset hk)
              rw [Itsp.demandNat_of_lt hk']
              change ((tspIn.2[k]'hk').2 : ℝ) = 0
              have : (tspIn.2[k]'hk').2 = 0 := by simp [tspIn, cellTspInput_eq]
              rw [this]; simp
            have hsum0 : (ord0.map Itsp.demandNat).sum = 0 :=
              List.sum_eq_zero fun r hr => by
                obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hr; exact h0 k hk
            linarith
        have hord0_cost : solCost Itsp [ord0] = cycleCostPoints cyc := by
          rw [solCost_cons, solCost_nil, add_zero, tourCost_eq, hdep_eq]
          have hord0_ne : ord0 ≠ [] := hord0_feas.nonempty_tours ord0 List.mem_cons_self
          rw [tourCostPoints_eq_walkCostPoints (by simp [hord0_ne])]
          have hpts_eq : ord0.map Itsp.posNat =
              (suf ++ pre).map fun p => I.posNat p.1.1 := by
            dsimp only [ord0]; rw [List.map_map]
            refine List.map_congr_left fun p hp => ?_
            have hp_mem := htail_perm.subset hp
            obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp_mem
            obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hq
            rw [List.length_zipIdx] at hi
            rw [List.getElem_zipIdx] at hget
            have hq1 : q.1 = rest[i]'hi := by rw [← hget]
            have hq2 : q.2 = i := by rw [← hget]; simp
            simp only [Function.comp_apply, hq2, Nat.add_sub_cancel]
            rw [hpos_eq i hi, getD_of_lt rest v0 hi, hq1]
          rw [hpts_eq, ← cycleCostPoints_cons_eq, ← ht0_cost, ← ht1_fst, ht1_eq,
            List.map_append, List.map_append, List.map_append]
          have hcons : I.posNat v0.1 ::
              (suf.map (fun p => I.posNat p.1.1) ++ pre.map (fun p => I.posNat p.1.1)) =
              (I.posNat v0.1 :: suf.map (fun p => I.posNat p.1.1)) ++
                pre.map (fun p => I.posNat p.1.1) := rfl
          rw [hcons, cycleCostPoints_rotate]
          simp [List.map_map, Function.comp_def]
        exact hord0_cost ▸ opt_le_solCost hord0_feas
      rw [hcyc_eq_sol]
      exact hcostT.trans (mul_le_mul_of_nonneg_left hopt_le_cyc (by linarith))

/-! ### Total Clustering Cost `W` and Proof of `lem:W` (`main.tex:502-536`) -/

/-- Total cost `W` of all clustered small-terminal segments and their connections to their polar
grid centers (`main.tex:504`). -/
noncomputable def clusteringCost (rp : RatPolarParams) (qDen : ℕ)
    (algTSP : RatCVRPInput → CVRPSolution) (x : RatCVRPInput) (hx : x.ValidNonneg)
    (dminHat : ℚ) (D : ℕ) : ℝ :=
  let I := x.toInstance hx
  let smallTagged := manyToursSmallTagged rp qDen x dminHat D
  let clusters := rp.allIdxs.flatMap (cellClusters rp qDen algTSP x dminHat D smallTagged)
  (clusters.map fun cl => segConnCost (ratPointToPlane cl.1.1) (cl.2.map I.posNat)).sum

theorem clusteringCost_eq (rp : RatPolarParams) (qDen : ℕ)
    (algTSP : RatCVRPInput → CVRPSolution) (x : RatCVRPInput) (hx : x.ValidNonneg)
    (dminHat : ℚ) (D : ℕ) :
    clusteringCost rp qDen algTSP x hx dminHat D =
      ((rp.allIdxs.flatMap (cellClusters rp qDen algTSP x dminHat D
        (manyToursSmallTagged rp qDen x dminHat D))).map fun cl =>
          segConnCost (ratPointToPlane cl.1.1) (cl.2.map (x.toInstance hx).posNat)).sum := by
  unfold clusteringCost; rfl

/-- **Lemma 12 (`lem:W`, `main.tex:502-536`)**:
The total cost `W` of all small-terminal segments and their connections to polar grid centers
satisfies `W ≤ (1 + 11 * ε) * opt I`. -/
theorem lem_W {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    {algTSP : RatCVRPInput → CVRPSolution}
    (halgTSP : ∀ (y : RatCVRPInput) (hy : y.ValidNonneg),
      (y.toInstance hy).totalDemand ≤ 1 →
      Feasible (y.toInstance hy) (algTSP y) ∧
        (algTSP y).length ≤ 1 ∧
        solCost (y.toInstance hy) (algTSP y) ≤
          (1 + (1 : ℝ) / (Nat.ceil (1 / ε) : ℝ)) * opt (y.toInstance hy))
    (x : RatCVRPInput) (hx : x.ValidNonneg) (hpos : 0 < x.2.length)
    (hbd : HasBoundedDistance ε (x.toInstance hx))
    {OPT : CVRPSolution} (hOPT : IsOptimal (x.toInstance hx) OPT)
    (hGamma : gammaThreshold ε ≤ (OPT.length : ℝ)) :
    let qDen : ℕ := Nat.ceil (1 / ε)
    let rp := RatPolarParams.ofEpsC ((1 : ℝ) / (qDen : ℝ)) (boundedDistConst ε)
    let dminHat := ratSqrtApprox rp.sqrtPrec (minRatSqDist x)
    let D := demandCommonDen x
    clusteringCost rp qDen algTSP x hx dminHat D ≤ (1 + 11 * ε) * opt (x.toInstance hx) := by
  intro qDen rp dminHat D
  set I := x.toInstance hx
  have hIpos : 0 < I.n := hpos
  set C := boundedDistConst ε
  set δ : ℝ := (1 : ℝ) / (qDen : ℝ)
  set Dmin := I.minDist hIpos
  set Dmax := I.maxDist hIpos
  have hC1 : 1 ≤ C := one_le_boundedDistConst hε0 (by linarith)
  have hqDen_ge : 1 / ε ≤ (qDen : ℝ) := Nat.le_ceil (1 / ε)
  have hqDen_pos : 0 < qDen := Nat.ceil_pos.mpr (by positivity)
  have hqDenR_pos : (0 : ℝ) < (qDen : ℝ) := by exact_mod_cast hqDen_pos
  have hδ0 : 0 < δ := div_pos one_pos hqDenR_pos
  have hδ_le_ε : δ ≤ ε := by
    dsimp only [δ]; rw [div_le_iff₀ hqDenR_pos]
    rw [div_le_iff₀ hε0] at hqDen_ge; linarith
  have hδ1 : δ ≤ 1 / 2 := hδ_le_ε.trans hε1
  obtain ⟨hDmin, hDmax⟩ := hbd hIpos
  have hdminSq : (minRatSqDist x : ℝ) = Dmin ^ 2 := minRatSqDist_eq_minDist_sq x hx hpos
  obtain ⟨hd_pos, hrad0, hrad_last, hrad_step, hang_step⟩ :=
    RatPolarParams.ofEpsC_grid_props hδ0 hδ1 hC1 hDmin hDmax x.1 hdminSq
  set G : PolarGrid := rp.toPolarGrid x.1 dminHat hd_pos
  have hD_pos : 0 < D := demandCommonDen_pos x
  have hDR_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
  set smallTagged := manyToursSmallTagged rp qDen x dminHat D
  let Qof (ij : ℕ × ℕ) : List (ℕ × ℕ) :=
    (smallTagged.filter fun t => decide (t.1 = ij)).map Prod.snd
  -- Every entry `e ∈ smallTagged` corresponds to a valid small terminal with closest grid center
  -- `e.1`, distance `≤ δ² * Dmin / 4`, and membership in Voronoi trapezoid `G.inTrapezoid`.
  have hst_spec : ∀ e ∈ smallTagged,
      ∃ (h1 : e.1.1 < rp.N1) (h2 : e.1.2 < rp.N2),
        e.2.1 < x.2.length ∧
        ((e.2.2 : ℝ) / (D : ℝ) = I.demandNat e.2.1) ∧
        I.demandNat e.2.1 < δ ∧
        dist (I.posNat e.2.1) (ratPointToPlane (rp.ratCenter x.1 dminHat e.1.1 e.1.2)) ≤
          δ ^ 2 * Dmin / 4 ∧
        G.inTrapezoid Dmin Dmax (⟨e.1.1, h1⟩, ⟨e.1.2, h2⟩) (I.posNat e.2.1) := by
    intro e he
    obtain ⟨en, hen, rfl⟩ := List.mem_map.mp he
    have hfilt := List.mem_filter.mp hen
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hfilt.1
    rw [List.length_zipIdx] at hk
    rw [List.getElem_zipIdx] at hget
    have hen1 : en.1 = x.2[k]'hk := by rw [← hget]
    have hen2 : en.2 = k := by rw [← hget]; simp
    have hlt := rp.closestRatCenter_lt x.1 dminHat en.1.1
    have hv_mem : x.2[k]'hk ∈ x.2 := List.getElem_mem hk
    have hdem_nn : 0 ≤ (x.2[k]'hk).2 := (hx _ hv_mem).1
    have hdvd : (x.2[k]'hk).2.den ∣ D := dvd_demandCommonDen_of_mem hv_mem
    have hnd_eq : ((natDem D en.1.2 : ℕ) : ℝ) / (D : ℝ) = I.demandNat en.2 := by
      rw [hen1, hen2, I.demandNat_of_lt hk]
      exact natDem_div_eq_real hD_pos hdem_nn hdvd
    have hsm_lt : I.demandNat en.2 < δ := by
      rw [hen2, I.demandNat_of_lt hk]
      have hqlt : en.1.2 < (1 : ℚ) / (qDen : ℚ) := of_decide_eq_true hfilt.2
      rw [hen1] at hqlt
      have hR : ((x.2[k]'hk).2 : ℝ) < (((1 : ℚ) / (qDen : ℚ) : ℚ) : ℝ) := by exact_mod_cast hqlt
      rw [Rat.cast_div, Rat.cast_one, Rat.cast_natCast] at hR
      exact hR
    have hpos_k : I.posNat en.2 = ratPointToPlane en.1.1 := by
      rw [hen2, I.posNat_of_lt hk, hen1]; rfl
    have hdist_lo : Dmin ≤ dist (I.posNat en.2) G.depot := by
      rw [hen2, I.posNat_of_lt hk]
      have h := I.minDist_le hIpos ⟨k, hk⟩
      rw [CVRPInstance.depotDist_eq] at h
      exact h
    have hdist_hi : dist (I.posNat en.2) G.depot ≤ Dmax := by
      rw [hen2, I.posNat_of_lt hk]
      have h := I.le_maxDist hIpos ⟨k, hk⟩
      rw [CVRPInstance.depotDist_eq] at h
      exact h
    obtain ⟨idx', hclose'⟩ := G.exists_close_pt hDmin hδ0 hδ1 hC1 hDmax
      hrad0 hrad_last hrad_step hang_step hdist_lo hdist_hi
    set idx0 : Fin rp.N1 × Fin rp.N2 :=
      (⟨(rp.closestRatCenter x.1 dminHat en.1.1).1, hlt.1⟩,
       ⟨(rp.closestRatCenter x.1 dminHat en.1.1).2, hlt.2⟩)
    have hmin_d := rp.closestRatCenter_min_dist x.1 dminHat hd_pos en.1.1
    have hdist_idx0 : dist (I.posNat en.2) (G.pt idx0) ≤ δ ^ 2 * Dmin / 4 := by
      rw [hpos_k]
      exact (hmin_d idx').trans (hpos_k ▸ hclose')
    have hcenter_eq : ratPointToPlane (rp.ratCenter x.1 dminHat idx0.1.1 idx0.2.1) = G.pt idx0 :=
      rp.ratPointToPlane_ratCenter x.1 dminHat hd_pos idx0
    have htrap : G.inTrapezoid Dmin Dmax idx0 (I.posNat en.2) := by
      refine G.inTrapezoid_of_min_dist hDmin hdist_lo hdist_hi fun j => ?_
      rw [hpos_k]; exact hmin_d j
    exact ⟨hlt.1, hlt.2, hen2 ▸ hk, hnd_eq, hsm_lt, hcenter_eq.symm ▸ hdist_idx0, htrap⟩
  -- Apply `PolarGrid.polarGrid_karp_patching_sum` to `OPT` and per-cell deduplicated point sets.
  let Qpts : Fin G.N1 × Fin G.N2 → List Plane := fun idx =>
    ((Qof (idx.1.1, idx.2.1)).map fun u => I.posNat u.1).dedup
  have hQpts_trap : ∀ idx, ∀ p ∈ Qpts idx, G.inTrapezoid Dmin Dmax idx p := by
    intro idx p hp
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hp)
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hu
    have hf := List.mem_filter.mp he
    have heq : e.1 = (idx.1.1, idx.2.1) := of_decide_eq_true hf.2
    obtain ⟨h1, h2, _, _, _, _, htrap⟩ := hst_spec e hf.1
    have hidx_eq : (⟨e.1.1, h1⟩, ⟨e.1.2, h2⟩) = idx :=
      Prod.ext (Fin.ext (congrArg Prod.fst heq)) (Fin.ext (congrArg Prod.snd heq))
    rwa [hidx_eq] at htrap
  have hQpts_cov : ∀ idx, ∀ p ∈ Qpts idx,
      ∃ t ∈ OPT.map (fun t => t.map I.posNat), p ∈ t := by
    intro idx p hp
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hp)
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hu
    obtain ⟨_, _, hu_lt, _⟩ := hst_spec e (List.mem_filter.mp he).1
    have hmem : e.2.1 ∈ OPT.flatten := hOPT.1.covers_exact.mem_iff.mpr (List.mem_range.mpr hu_lt)
    obtain ⟨t, ht, huet⟩ := List.mem_flatten.mp hmem
    exact ⟨t.map I.posNat, List.mem_map_of_mem ht, List.mem_map_of_mem huet⟩
  obtain ⟨cyc, hcyc_perm, hcyc_sum⟩ :=
    G.polarGrid_karp_patching_sum (Dmax := Dmax) hDmin (OPT.map fun t => t.map I.posNat) Qpts
      (fun idx => List.nodup_dedup _) hQpts_trap hQpts_cov
  have hOPT_pts_cost :
      ((OPT.map fun t => t.map I.posNat).map (tourCostPoints G.depot)).sum = opt I := by
    rw [← hOPT.2, solCost_eq, List.map_map]
    congr 1
    refine List.map_congr_left fun t _ => ?_
    exact (tourCost_eq I t).symm
  rw [hOPT_pts_cost] at hcyc_sum
  -- Per-cell bound on `cellClusters` cost `W(ij)`.
  let Wcell (idx : Fin rp.N1 × Fin rp.N2) : ℝ :=
    ((cellClusters rp qDen algTSP x dminHat D smallTagged (idx.1.1, idx.2.1)).map
      fun cl => segConnCost (ratPointToPlane cl.1.1) (cl.2.map I.posNat)).sum
  have hWcell_le : ∀ idx : Fin rp.N1 × Fin rp.N2,
      Wcell idx ≤
        (1 + δ) * cycleCostPoints (cyc idx) +
          (((Qof (idx.1.1, idx.2.1)).map fun u => I.demandNat u.1).sum / δ + 1) *
            (δ ^ 2 * Dmin / 2) := by
    intro idx
    set ij := (idx.1.1, idx.2.1)
    set Qij := Qof ij
    have hQlt : ∀ u ∈ Qij, u.1 < x.2.length := fun u hu => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hu
      exact (hst_spec e (List.mem_filter.mp he).1).choose_spec.choose_spec.1
    obtain ⟨htour_perm, htour_cost⟩ :=
      cellTspTour_spec hδ0 halgTSP x hx Qij hQlt (hcyc_perm idx)
    set tour := cellTspTour algTSP x Qij
    set segs := greedySegsNat qDen D tour
    obtain ⟨hsegs_fl, _, goodSegs, badSegs, hsegs_eq, hbad_len, hgood_ge, _, _⟩ :=
      greedySegsNat_spec qDen D tour
    set z := ratPointToPlane (rp.ratCenter x.1 dminHat ij.1 ij.2)
    have hclose_Q : ∀ u ∈ Qij, dist (I.posNat u.1) z ≤ δ ^ 2 * Dmin / 4 := fun u hu => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hu
      have hf := List.mem_filter.mp he
      have heq : e.1 = ij := of_decide_eq_true hf.2
      obtain ⟨_, _, _, _, _, hd, _⟩ := hst_spec e hf.1
      simpa [z, heq] using hd
    have hclose_tour : ∀ u ∈ tour, dist (I.posNat u.1) z ≤ δ ^ 2 * Dmin / 4 := fun u hu =>
      hclose_Q u (htour_perm.subset hu)
    have hW_eq : Wcell idx =
        (segs.map fun seg => segConnCost z (seg.map fun u => I.posNat u.1)).sum := by
      dsimp only [Wcell, segs, tour, Qij, Qof, ij]; rw [cellClusters_eq]
      rw [List.map_map]
      congr 1
      refine List.map_congr_left fun seg _ => ?_
      simp only [Function.comp_apply, List.map_map, z, ij]
      rfl
    have heach_seg : ∀ seg ∈ segs,
        segConnCost z (seg.map fun u => I.posNat u.1) ≤
          pathCostPoints (seg.map fun u => I.posNat u.1) + δ ^ 2 * Dmin / 2 := by
      intro seg hseg
      have h1 := segConnCost_le_path_add_two_mul (r := δ ^ 2 * Dmin / 4) (by positivity)
        fun p hp => by
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hp
          exact hclose_tour u (hsegs_fl ▸ List.mem_flatten.mpr ⟨seg, hseg, hu⟩)
      linarith
    have hsum_split : Wcell idx ≤
        (segs.map fun seg => pathCostPoints (seg.map fun u => I.posNat u.1)).sum +
          (segs.length : ℝ) * (δ ^ 2 * Dmin / 2) := by
      rw [hW_eq]
      have h1 : (segs.map fun seg => segConnCost z (seg.map fun u => I.posNat u.1)).sum ≤
          (segs.map fun seg =>
            pathCostPoints (seg.map fun u => I.posNat u.1) + δ ^ 2 * Dmin / 2).sum :=
        List.sum_le_sum heach_seg
      have hadd : ∀ L : List (List (ℕ × ℕ)),
          (L.map fun seg =>
            pathCostPoints (seg.map fun u => I.posNat u.1) + δ ^ 2 * Dmin / 2).sum =
          (L.map fun seg => pathCostPoints (seg.map fun u => I.posNat u.1)).sum +
            (L.length : ℝ) * (δ ^ 2 * Dmin / 2) := by
        intro L; induction L with
        | nil => simp
        | cons s ss ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, ih]
          ring
      rw [hadd] at h1
      exact h1
    have hpath_le :
        (segs.map fun seg => pathCostPoints (seg.map fun u => I.posNat u.1)).sum ≤
          cycleCostPoints (tour.map fun u => I.posNat u.1) := by
      have h1 := sum_pathCostPoints_le_cycleCostPoints
        (segs.map fun seg => seg.map fun u => I.posNat u.1)
      have h2 : (segs.map fun seg => seg.map fun u => I.posNat u.1).flatten =
          tour.map fun u => I.posNat u.1 := by
        rw [← List.map_flatten, hsegs_fl]
      simpa [List.map_map, Function.comp_def, h2] using h1
    have hQ_dem_eq : ((Qij.map Prod.snd).sum : ℝ) / (D : ℝ) =
        (Qij.map fun u => I.demandNat u.1).sum := by
      have hsum_div : ∀ (l : List (ℕ × ℕ)),
          ((l.map Prod.snd).sum : ℝ) / (D : ℝ) = (l.map fun u => (u.2 : ℝ) / (D : ℝ)).sum := by
        intro l; induction l with
        | nil => simp
        | cons a as ih => simp only [List.map_cons, List.sum_cons, Nat.cast_add, add_div, ih]
      rw [hsum_div]
      refine congrArg List.sum (List.map_congr_left fun u hu => ?_)
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hu
      exact (hst_spec e (List.mem_filter.mp he).1).choose_spec.choose_spec.2.1
    have hgood_cnt : (goodSegs.length : ℝ) * δ ≤ (Qij.map fun u => I.demandNat u.1).sum := by
      have hnat : goodSegs.length * D ≤ (goodSegs.flatten.map Prod.snd).sum * qDen := by
        have h1 : (goodSegs.map fun _ => D).sum ≤
            (goodSegs.map fun seg => (seg.map Prod.snd).sum * qDen).sum :=
          List.sum_le_sum hgood_ge
        have h2 : (goodSegs.map fun _ => D).sum = goodSegs.length * D := by
          simp [List.sum_replicate, smul_eq_mul]
        have h3 : ∀ L : List (List (ℕ × ℕ)),
            (L.map fun seg => (seg.map Prod.snd).sum * qDen).sum =
              (L.flatten.map Prod.snd).sum * qDen := fun L => by
          induction L with
          | nil => simp
          | cons s ss ih =>
            simp only [List.map_cons, List.sum_cons, List.flatten_cons, List.map_append,
              List.sum_append, Nat.add_mul, ih]
        rw [h2, h3 goodSegs] at h1
        exact h1
      have hsub_sum : (goodSegs.flatten.map Prod.snd).sum ≤ (Qij.map Prod.snd).sum := by
        have hfl_eq : goodSegs.flatten ++ badSegs.flatten = tour := by
          rw [← List.flatten_append, ← hsegs_eq, hsegs_fl]
        have hsum_tour : (tour.map Prod.snd).sum = (Qij.map Prod.snd).sum :=
          (htour_perm.map Prod.snd).sum_eq
        rw [← hsum_tour, ← hfl_eq, List.map_append, List.sum_append]
        omega
      have hnat2 : goodSegs.length * D ≤ (Qij.map Prod.snd).sum * qDen :=
        hnat.trans (Nat.mul_le_mul_right qDen hsub_sum)
      have hR : (goodSegs.length : ℝ) * (D : ℝ) ≤ ((Qij.map Prod.snd).sum : ℝ) * (qDen : ℝ) := by
        exact_mod_cast hnat2
      rw [← hQ_dem_eq]
      dsimp only [δ]
      rw [mul_one_div, div_le_div_iff₀ hqDenR_pos hDR_pos]
      exact hR
    have hsegs_len_le : (segs.length : ℝ) ≤ (Qij.map fun u => I.demandNat u.1).sum / δ + 1 := by
      have hlen : segs.length = goodSegs.length + badSegs.length := by
        change (greedySegsNat qDen D tour).length = goodSegs.length + badSegs.length
        rw [hsegs_eq, List.length_append]
      have hgood_div : (goodSegs.length : ℝ) ≤ (Qij.map fun u => I.demandNat u.1).sum / δ :=
        (le_div_iff₀ hδ0).mpr hgood_cnt
      have hbadR : (badSegs.length : ℝ) ≤ 1 := by exact_mod_cast hbad_len
      have hlenR : (segs.length : ℝ) = (goodSegs.length : ℝ) + (badSegs.length : ℝ) := by
        exact_mod_cast hlen
      linarith
    have hmul_seg := mul_le_mul_of_nonneg_right hsegs_len_le
      (show (0 : ℝ) ≤ δ ^ 2 * Dmin / 2 by positivity)
    linarith
  -- Relate `clusteringCost` to `∑ idx, Wcell idx`.
  have hW_eq_sum : clusteringCost rp qDen algTSP x hx dminHat D =
      ∑ idx : Fin rp.N1 × Fin rp.N2, Wcell idx := by
    unfold clusteringCost
    dsimp only [smallTagged]
    rw [List.map_flatMap, sum_flatMap_real]
    rw [RatPolarParams.allIdxs_eq]
    rw [List.map_flatMap, sum_flatMap_real, Fintype.sum_prod_type, sum_range_eq_fin]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [List.map_map, sum_range_eq_fin]
    refine Finset.sum_congr rfl fun j _ => rfl
  -- Sum `demand(Qij)` over all `idx` is `≤ I.totalDemand`.
  have hsum_Qdem_le :
      ∑ idx : Fin rp.N1 × Fin rp.N2, ((Qof (idx.1.1, idx.2.1)).map fun u => I.demandNat u.1).sum ≤
        I.totalDemand := by
    have hperm_all :
        (rp.allIdxs.flatMap Qof).Perm (smallTagged.map Prod.snd) := by
      have hcount : ∀ u : ℕ × ℕ,
          (rp.allIdxs.flatMap Qof).count u = (smallTagged.map Prod.snd).count u := by
        intro u
        have hgen : ∀ (L : List (ℕ × ℕ)), L.Nodup →
            (L.flatMap Qof).count u =
              ((smallTagged.filter fun e => decide (e.1 ∈ L)).map Prod.snd).count u := by
          intro L hL
          induction L with
          | nil => simp
          | cons a as ih =>
            rw [List.nodup_cons] at hL
            rw [List.flatMap_cons, List.count_append, ih hL.2]
            have hpart : ∀ (st : List ((ℕ × ℕ) × (ℕ × ℕ))),
                ((st.filter fun e => decide (e.1 = a)).map Prod.snd).count u +
                  ((st.filter fun e => decide (e.1 ∈ as)).map Prod.snd).count u =
                ((st.filter fun e => decide (e.1 ∈ a :: as)).map Prod.snd).count u := by
              intro st; induction st with
              | nil => simp
              | cons e es ihes =>
                by_cases hea : e.1 = a
                · have hnas : e.1 ∉ as := hea ▸ hL.1
                  have h1 : decide (e.1 = a) = true := decide_eq_true hea
                  have h2 : decide (e.1 ∈ as) = false := decide_eq_false hnas
                  have h3 : decide (e.1 ∈ a :: as) = true := decide_eq_true (by simp [hea])
                  simp only [List.filter_cons, h1, h2, h3, Bool.false_eq_true, ↓reduceIte,
                    List.map_cons, List.count_cons]
                  omega
                · by_cases heas : e.1 ∈ as
                  · have h1 : decide (e.1 = a) = false := decide_eq_false hea
                    have h2 : decide (e.1 ∈ as) = true := decide_eq_true heas
                    have h3 : decide (e.1 ∈ a :: as) = true := decide_eq_true (by simp [heas])
                    simp only [List.filter_cons, h1, h2, h3, Bool.false_eq_true, ↓reduceIte,
                      List.map_cons, List.count_cons]
                    omega
                  · have h1 : decide (e.1 = a) = false := decide_eq_false hea
                    have h2 : decide (e.1 ∈ as) = false := decide_eq_false heas
                    have h3 : decide (e.1 ∈ a :: as) = false :=
                      decide_eq_false (by simp [hea, heas])
                    simp only [List.filter_cons, h1, h2, h3, Bool.false_eq_true, ↓reduceIte]
                    exact ihes
            exact hpart smallTagged
        rw [hgen rp.allIdxs (allIdxs_nodup rp)]
        have hall : smallTagged.filter (fun e => decide (e.1 ∈ rp.allIdxs)) = smallTagged := by
          rw [List.filter_eq_self]
          intro e he
          obtain ⟨h1, h2, _⟩ := hst_spec e he
          exact decide_eq_true ((rp.mem_allIdxs_iff e.1).mpr ⟨h1, h2⟩)
        rw [hall]
      exact List.perm_iff_count.mpr hcount
    have hsum_fin :
        ∑ idx : Fin rp.N1 × Fin rp.N2,
          ((Qof (idx.1.1, idx.2.1)).map fun u => I.demandNat u.1).sum =
        ((rp.allIdxs.flatMap Qof).map fun u => I.demandNat u.1).sum := by
      rw [List.map_flatMap, sum_flatMap_real]
      rw [RatPolarParams.allIdxs_eq]
      rw [List.map_flatMap, sum_flatMap_real, Fintype.sum_prod_type, sum_range_eq_fin]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [List.map_map, sum_range_eq_fin]
      refine Finset.sum_congr rfl fun j _ => rfl
    rw [hsum_fin, (hperm_all.map fun u => I.demandNat u.1).sum_eq]
    have hsub : (smallTagged.map fun e => I.demandNat e.2.1).Sublist
        ((List.range I.n).map I.demandNat) := by
      dsimp only [smallTagged]; rw [manyToursSmallTagged_eq]
      rw [List.map_map]
      have h1 : (x.2.zipIdx.filter fun e => decide (e.1.2 < (1 : ℚ) / (qDen : ℚ))).Sublist
          x.2.zipIdx := List.filter_sublist
      have h2 := h1.map (fun e : (RatPoint × ℚ) × ℕ => I.demandNat e.2)
      have h3 : x.2.zipIdx.map (fun e => I.demandNat e.2) = (List.range I.n).map I.demandNat := by
        refine List.ext_getElem (by simp [I]) fun i hi1 hi2 => by simp
      simpa [Function.comp_def, h3] using h2
    rw [List.map_map]
    calc (smallTagged.map fun e => I.demandNat e.2.1).sum
        ≤ ((List.range I.n).map I.demandNat).sum :=
          List.Sublist.sum_le_sum hsub fun r hr => by
            obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr; exact I.demandNat_nonneg i
      _ = I.totalDemand := sum_map_demandNat_range I
  -- Sum per-cell bounds and combine with `hcyc_sum`, `trapPerim_le`, and
  -- `ratPolar_card_mul_two_Dmax_le`.
  have hperim_each : ∀ idx : Fin rp.N1 × Fin rp.N2, G.trapPerim Dmin Dmax idx ≤ δ ^ 2 * Dmin :=
    fun idx => G.trapPerim_le hDmin hδ0 hδ1 hC1 hDmax hrad0 hrad_last hrad_step hang_step idx
  have hcard_eq : (Fintype.card (Fin rp.N1 × Fin rp.N2) : ℝ) = (rp.allIdxs.length : ℝ) := by
    have h1 : rp.allIdxs.length = rp.N1 * rp.N2 := by
      rw [RatPolarParams.allIdxs_eq]
      simp [List.length_flatMap, List.sum_replicate, smul_eq_mul]
    simp [Fintype.card_prod, h1]
  have hperim_sum : ∑ idx : Fin rp.N1 × Fin rp.N2, G.trapPerim Dmin Dmax idx ≤
      (rp.allIdxs.length : ℝ) * (δ ^ 2 * Dmin) := by
    calc ∑ idx : Fin rp.N1 × Fin rp.N2, G.trapPerim Dmin Dmax idx
        ≤ ∑ _idx : Fin rp.N1 × Fin rp.N2, (δ ^ 2 * Dmin) :=
          Finset.sum_le_sum fun idx _ => hperim_each idx
      _ = (Fintype.card (Fin rp.N1 × Fin rp.N2) : ℝ) * (δ ^ 2 * Dmin) := by simp
      _ = (rp.allIdxs.length : ℝ) * (δ ^ 2 * Dmin) := by rw [hcard_eq]
  have hcard_opt := ratPolar_card_mul_two_Dmax_le hε0 hε1 hbd hIpos hOPT hGamma
  have hK_Dmin : (rp.allIdxs.length : ℝ) * (2 * Dmin) ≤ 25 * ε * opt I := by
    have hle : Dmin ≤ Dmax := I.minDist_le_maxDist hIpos
    have h1 : (rp.allIdxs.length : ℝ) * (2 * Dmin) ≤ (rp.allIdxs.length : ℝ) * (2 * Dmax) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    exact h1.trans hcard_opt
  have htot_opt := totalDemand_mul_two_minDist_le_opt hIpos
  rw [hW_eq_sum]
  have hsum_all :
      ∑ idx : Fin rp.N1 × Fin rp.N2, Wcell idx ≤
        (1 + δ) * (∑ idx : Fin rp.N1 × Fin rp.N2, cycleCostPoints (cyc idx)) +
          (∑ idx : Fin rp.N1 × Fin rp.N2,
            ((Qof (idx.1.1, idx.2.1)).map fun u => I.demandNat u.1).sum) * (δ * Dmin / 2) +
          (rp.allIdxs.length : ℝ) * (δ ^ 2 * Dmin / 2) := by
    have hrew : ∀ idx : Fin rp.N1 × Fin rp.N2,
        (((Qof (idx.1.1, idx.2.1)).map fun u => I.demandNat u.1).sum / δ + 1) *
          (δ ^ 2 * Dmin / 2) =
        ((Qof (idx.1.1, idx.2.1)).map fun u => I.demandNat u.1).sum * (δ * Dmin / 2) +
          δ ^ 2 * Dmin / 2 := fun idx => by
      field_simp [hδ0.ne']
    calc ∑ idx : Fin rp.N1 × Fin rp.N2, Wcell idx
        ≤ ∑ idx : Fin rp.N1 × Fin rp.N2,
            ((1 + δ) * cycleCostPoints (cyc idx) +
              (((Qof (idx.1.1, idx.2.1)).map fun u => I.demandNat u.1).sum * (δ * Dmin / 2) +
                δ ^ 2 * Dmin / 2)) :=
          Finset.sum_le_sum fun idx _ => (hWcell_le idx).trans (by rw [hrew idx])
      _ = (1 + δ) * (∑ idx : Fin rp.N1 × Fin rp.N2, cycleCostPoints (cyc idx)) +
            (∑ idx : Fin rp.N1 × Fin rp.N2,
              ((Qof (idx.1.1, idx.2.1)).map fun u => I.demandNat u.1).sum) * (δ * Dmin / 2) +
            (Fintype.card (Fin rp.N1 × Fin rp.N2) : ℝ) * (δ ^ 2 * Dmin / 2) := by
          simp only [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, Finset.sum_const,
            Finset.card_univ, nsmul_eq_mul]
          ring
      _ = _ := by rw [hcard_eq]
  have hterm1 : (1 + δ) * (∑ idx : Fin rp.N1 × Fin rp.N2, cycleCostPoints (cyc idx)) ≤
      (1 + δ) * opt I + (9 / 4 : ℝ) * ((rp.allIdxs.length : ℝ) * (δ ^ 2 * Dmin)) := by
    have hcyc_sum' : ∑ idx : Fin rp.N1 × Fin rp.N2, cycleCostPoints (cyc idx) ≤
        opt I + (3 / 2 : ℝ) * ∑ idx : Fin rp.N1 × Fin rp.N2, G.trapPerim Dmin Dmax idx := hcyc_sum
    have h0 : ∑ idx : Fin rp.N1 × Fin rp.N2, cycleCostPoints (cyc idx) ≤
        opt I + (3 / 2 : ℝ) * ((rp.allIdxs.length : ℝ) * (δ ^ 2 * Dmin)) := by
      linarith [hcyc_sum', hperim_sum]
    have h1 := mul_le_mul_of_nonneg_left h0 (show (0 : ℝ) ≤ 1 + δ by positivity)
    have h2 : (1 + δ) * (3 / 2 : ℝ) ≤ 9 / 4 := by linarith
    have h3 : (1 + δ) * ((3 / 2 : ℝ) * ((rp.allIdxs.length : ℝ) * (δ ^ 2 * Dmin))) ≤
        (9 / 4 : ℝ) * ((rp.allIdxs.length : ℝ) * (δ ^ 2 * Dmin)) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right h2 (by positivity)
    linarith
  have hterm2 :
      (∑ idx : Fin rp.N1 × Fin rp.N2,
        ((Qof (idx.1.1, idx.2.1)).map fun u => I.demandNat u.1).sum) * (δ * Dmin / 2) ≤
      (ε / 4) * opt I := by
    have h1 := mul_le_mul_of_nonneg_right hsum_Qdem_le (show (0 : ℝ) ≤ δ * Dmin / 2 by positivity)
    have h2 : I.totalDemand * (δ * Dmin / 2) = (δ / 4) * (I.totalDemand * (2 * Dmin)) := by ring
    have h3 : (δ / 4) * (I.totalDemand * (2 * Dmin)) ≤ (ε / 4) * opt I :=
      mul_le_mul (by linarith) htot_opt
        (mul_nonneg I.totalDemand_nonneg (by positivity)) (by positivity)
    linarith
  have hterm3 : (11 / 4 : ℝ) * ((rp.allIdxs.length : ℝ) * (δ ^ 2 * Dmin)) ≤ 9 * ε * opt I := by
    have hδsq : δ ^ 2 ≤ 1 / 4 := by nlinarith
    have h1 : (rp.allIdxs.length : ℝ) * (δ ^ 2 * Dmin) ≤
        (1 / 8 : ℝ) * ((rp.allIdxs.length : ℝ) * (2 * Dmin)) := by
      have : (1 / 8 : ℝ) * ((rp.allIdxs.length : ℝ) * (2 * Dmin)) =
          (rp.allIdxs.length : ℝ) * ((1 / 4 : ℝ) * Dmin) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hδsq hDmin.le) (Nat.cast_nonneg _)
    have h2 : (11 / 4 : ℝ) * ((1 / 8 : ℝ) * (25 * ε * opt I)) ≤ 9 * ε * opt I := by
      have : (11 / 4 : ℝ) * (1 / 8 : ℝ) * 25 = 275 / 32 := by norm_num
      have hopt_nn := opt_nonneg I
      nlinarith
    linarith
  have hδ_opt : (1 + δ) * opt I ≤ (1 + ε) * opt I :=
    mul_le_mul_of_nonneg_right (by linarith) (opt_nonneg I)
  have hhalf : (rp.allIdxs.length : ℝ) * (δ ^ 2 * Dmin / 2) =
      (1 / 2 : ℝ) * ((rp.allIdxs.length : ℝ) * (δ ^ 2 * Dmin)) := by ring
  have hε_opt_nn : 0 ≤ ε * opt I := mul_nonneg hε0.le (opt_nonneg I)
  linarith

end Papers.arxiv_2209_05520
