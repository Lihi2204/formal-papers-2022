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

public import Papers.arxiv_2209_05520.Centers
public import Papers.arxiv_2209_05520.KarpPatching
public import Papers.arxiv_2209_05520.Rad
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Order.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dyadic Annulus Karp Patching and Sum-of-Annuli Bound

Proves:
- `tourCostPoints_le_cycleCostPoints_add`: inserting the depot `O` into a closed TSP cycle on
  `p :: ps` adds at most `2 * dist p O`.
- `exists_tsp_expand_dedup`: expanding a TSP cycle on deduplicated terminal positions into a
  permutation of `List.range I.n` preserves `tourCostPoints` exactly (even with coincident points).
- `sum_opt_annuli_le`: for any finite collection of disjoint dyadic annuli
  `U j ⊆ {v | 2^j ≤ dist(v) < 2^{j+1}}`, `∑ j ∈ J, opt (I.subinstance (U j)) ≤ 46 * opt I`.
-/

public section

namespace Papers.arxiv_2209_05520

/-! ### Cycle-to-Tour Conversion and Coincident-Point Expansion -/

/-- Inserting the depot `O` into a nonempty closed TSP cycle `p :: ps` adds at most
`2 * dist p O`. -/
theorem tourCostPoints_le_cycleCostPoints_add (O p : Plane) (ps : List Plane) :
    tourCostPoints O (p :: ps) ≤ cycleCostPoints (p :: ps) + 2 * dist p O := by
  rw [tourCostPoints_cons, cycleCostPoints_cons_eq, walkCostPoints_cons]
  have hstep : ∀ (a : Plane) (l : List Plane),
      walkCostPoints a l O ≤ walkCostPoints a l p + dist p O := by
    intro a l
    induction l generalizing a with
    | nil => simp only [walkCostPoints_nil]; exact dist_triangle a p O
    | cons x xs ih =>
      simp only [walkCostPoints_cons]
      linarith [ih x]
  have h1 := hstep p ps
  have hcomm : dist O p = dist p O := dist_comm O p
  linarith

private theorem walkCostPoints_replicate_prefix (a : Plane) (n : ℕ) (l : List Plane) (b : Plane) :
    walkCostPoints a (List.replicate n a ++ l) b = walkCostPoints a l b := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.replicate_succ, List.cons_append, walkCostPoints_cons, dist_self, zero_add, ih]

/-- Expanding each point `p` of a nonempty list `cyc` to `k p ≥ 1` copies preserves
`tourCostPoints O`. -/
theorem tourCostPoints_flatMap_replicate (O : Plane) (k : Plane → ℕ) (cyc : List Plane)
    (hk : ∀ p ∈ cyc, 1 ≤ k p) :
    tourCostPoints O (cyc.flatMap fun p => List.replicate (k p) p) = tourCostPoints O cyc := by
  cases cyc with
  | nil => simp
  | cons p0 ps =>
    have hwalk : ∀ (a : Plane) (l : List Plane) (b : Plane),
        (∀ p ∈ l, 1 ≤ k p) →
        walkCostPoints a (l.flatMap fun p => List.replicate (k p) p) b = walkCostPoints a l b := by
      intro a l b
      induction l generalizing a with
      | nil => intro _; simp
      | cons x xs ih =>
        intro hkl
        have hx : 1 ≤ k x := hkl x List.mem_cons_self
        have hrep : List.replicate (k x) x = x :: List.replicate (k x - 1) x := by
          cases hkx : k x with
          | zero => omega
          | succ m => simp [List.replicate_succ]
        simp only [List.flatMap_cons, hrep, List.cons_append, walkCostPoints_cons]
        rw [walkCostPoints_replicate_prefix, ih x (fun p hp => hkl p (List.mem_cons_of_mem _ hp))]
    have hp0 : 1 ≤ k p0 := hk p0 List.mem_cons_self
    have hrep0 : List.replicate (k p0) p0 = p0 :: List.replicate (k p0 - 1) p0 := by
      cases hk0 : k p0 with
      | zero => omega
      | succ m => simp [List.replicate_succ]
    simp only [List.flatMap_cons, hrep0, List.cons_append, tourCostPoints_cons, walkCostPoints_cons]
    rw [walkCostPoints_replicate_prefix,
      hwalk p0 ps O (fun p hp => hk p (List.mem_cons_of_mem _ hp))]

/-- Given any closed TSP cycle `cyc` permuting the deduplicated terminal positions of `I`,
there exists a permutation `t_TSP` of `List.range I.n` whose `tourCost` equals
`tourCostPoints I.depot cyc`. -/
theorem exists_tsp_expand_dedup (I : CVRPInstance) {cyc : List Plane}
    (hcyc : cyc.Perm ((List.range I.n).map I.posNat).dedup) :
    ∃ t_TSP : List ℕ, t_TSP.Perm (List.range I.n) ∧
      tourCost I t_TSP = tourCostPoints I.depot cyc := by
  classical
  let bucket (p : Plane) : List ℕ := (List.range I.n).filter fun i => decide (I.posNat i = p)
  let t_TSP : List ℕ := cyc.flatMap bucket
  have hnodup_cyc : cyc.Nodup := hcyc.nodup_iff.mpr (List.nodup_dedup _)
  have hperm : t_TSP.Perm (List.range I.n) := by
    have hnd : t_TSP.Nodup := by
      rw [List.nodup_flatMap]
      refine ⟨fun p _ => List.nodup_range.filter _, ?_⟩
      refine hnodup_cyc.imp ?_
      intro p₁ p₂ hne i hi₁ hi₂
      have h1 : I.posNat i = p₁ := of_decide_eq_true (List.mem_filter.mp hi₁).2
      have h2 : I.posNat i = p₂ := of_decide_eq_true (List.mem_filter.mp hi₂).2
      exact hne (h1.symm.trans h2)
    refine (List.perm_ext_iff_of_nodup hnd List.nodup_range).mpr fun i => ?_
    simp only [t_TSP, List.mem_flatMap, bucket, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨_, _, hi, _⟩; exact hi
    · intro hi
      refine ⟨I.posNat i, ?_, hi, rfl⟩
      exact hcyc.symm.subset (List.mem_dedup.mpr (List.mem_map.mpr ⟨i, hi, rfl⟩))
  have hmap_bucket : ∀ p : Plane, (bucket p).map I.posNat = List.replicate (bucket p).length p := by
    intro p
    refine List.eq_replicate_iff.mpr ⟨by simp, fun y hy => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
    exact of_decide_eq_true (List.mem_filter.mp hi).2
  have hmap_t : t_TSP.map I.posNat = cyc.flatMap fun p => List.replicate (bucket p).length p := by
    dsimp only [t_TSP]
    rw [List.map_flatMap]
    exact List.flatMap_congr fun p _ => hmap_bucket p
  have hpos_len : ∀ p ∈ cyc, 1 ≤ (bucket p).length := by
    intro p hp
    have hmem : p ∈ ((List.range I.n).map I.posNat).dedup := hcyc.subset hp
    obtain ⟨i, hi, hip⟩ := List.mem_map.mp (List.mem_dedup.mp hmem)
    have hmem_b : i ∈ bucket p := List.mem_filter.mpr ⟨hi, decide_eq_true hip⟩
    exact List.length_pos_of_mem hmem_b
  refine ⟨t_TSP, hperm, ?_⟩
  rw [tourCost_eq, hmap_t]
  exact tourCostPoints_flatMap_replicate I.depot (fun p => (bucket p).length) cyc hpos_len

/-! ### 1-Lipschitz Closed Boundary Curve of an Annulus `[R, 2R]` -/

private noncomputable def circleParam (O : Plane) (R : ℝ) (s : ℝ) : Plane :=
  polarPoint O R (s / R)

private theorem circleParam_lip (O : Plane) {R : ℝ} (hR : 0 < R) (s t : ℝ) :
    dist (circleParam O R s) (circleParam O R t) ≤ |s - t| := by
  have hsq : dist (circleParam O R s) (circleParam O R t) ^ 2 ≤ (s - t) ^ 2 := by
    unfold circleParam
    rw [dist_polarPoint_sq]
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
    have h1 : 1 - Real.cos (s / R - t / R) ≤ (s / R - t / R) ^ 2 / 2 := by
      linarith [Real.one_sub_sq_div_two_le_cos (x := s / R - t / R)]
    have hmul : 2 * R * R * (1 - Real.cos (s / R - t / R)) ≤
        2 * R * R * ((s / R - t / R) ^ 2 / 2) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have hrhs : 2 * R * R * ((s / R - t / R) ^ 2 / 2) = (s - t) ^ 2 := by
      field_simp [hR.ne']
    linarith
  have h1 : dist (circleParam O R s) (circleParam O R t) ≤ Real.sqrt ((s - t) ^ 2) := by
    rw [Real.le_sqrt dist_nonneg (sq_nonneg _)]
    exact hsq
  rwa [Real.sqrt_sq_eq_abs] at h1

private noncomputable def annSegParam (A B : Plane) (s : ℝ) : Plane :=
  if dist A B = 0 then A else (1 - s / dist A B) • A + (s / dist A B) • B

private theorem annSegParam_zero (A B : Plane) : annSegParam A B 0 = A := by
  unfold annSegParam
  split_ifs
  · rfl
  · simp

private theorem annSegParam_end (A B : Plane) : annSegParam A B (dist A B) = B := by
  unfold annSegParam
  split_ifs with h
  · exact dist_eq_zero.mp h
  · rw [div_self h]; simp

private theorem annSegParam_lip (A B : Plane) (s t : ℝ) :
    dist (annSegParam A B s) (annSegParam A B t) ≤ |s - t| := by
  unfold annSegParam
  split_ifs with h
  · rw [dist_self]; exact abs_nonneg _
  · have hpos : 0 < dist A B := lt_of_le_of_ne dist_nonneg (Ne.symm h)
    rw [dist_eq_norm]
    have hdiff : ((1 - s / dist A B) • A + (s / dist A B) • B) -
        ((1 - t / dist A B) • A + (t / dist A B) • B) =
        ((s - t) / dist A B) • (B - A) := by
      ext k; fin_cases k <;> simp <;> ring
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hpos, ← dist_eq_norm,
      dist_comm B A, div_mul_cancel₀ _ h]

private theorem lip_glue_ann {f g : ℝ → Plane} {a m b : ℝ} (ham : a ≤ m) (hmb : m ≤ b)
    (hmatch : f m = g m)
    (hf : ∀ s t, a ≤ s → s ≤ m → a ≤ t → t ≤ m → dist (f s) (f t) ≤ |s - t|)
    (hg : ∀ s t, m ≤ s → s ≤ b → m ≤ t → t ≤ b → dist (g s) (g t) ≤ |s - t|) :
    ∀ s t, a ≤ s → s ≤ b → a ≤ t → t ≤ b →
      dist (if s ≤ m then f s else g s) (if t ≤ m then f t else g t) ≤ |s - t| := by
  intro s t hsa hsb hta htb
  by_cases hs : s ≤ m <;> by_cases ht : t ≤ m <;> simp only [hs, ht, ↓reduceIte]
  · exact hf s t hsa hs hta ht
  · push Not at ht
    have h1 := hf s m hsa hs ham le_rfl
    have h2 := hg m t le_rfl hmb ht.le htb
    rw [hmatch] at h1
    have htri := dist_triangle (f s) (g m) (g t)
    rw [abs_of_nonpos (by linarith)] at h1
    rw [abs_of_nonpos (by linarith)] at h2
    rw [abs_of_nonpos (by linarith)]
    linarith
  · push Not at hs
    have h1 := hg s m hs.le hsb le_rfl hmb
    have h2 := hf m t ham le_rfl hta ht
    rw [hmatch] at h2
    have htri := dist_triangle (g s) (g m) (f t)
    rw [abs_of_nonneg (by linarith)] at h1
    rw [abs_of_nonneg (by linarith)] at h2
    rw [abs_of_nonneg (by linarith)]
    linarith
  · push Not at hs ht
    exact hg s t hs.le hsb ht.le htb

/-- Total length `(6π + 2) * R` of the closed 1-Lipschitz annulus boundary curve. -/
noncomputable def annulusCurveLen (R : ℝ) : ℝ :=
  (6 * Real.pi + 2) * R

/-- Closed 1-Lipschitz boundary curve traversing the inner circle of radius `R`, radial bridge
to `2R`, outer circle of radius `2R`, and radial bridge back to `R`. -/
noncomputable def annulusBoundaryParam (O : Plane) (R : ℝ) (s : ℝ) : Plane :=
  let l1 := 2 * Real.pi * R
  let l2 := R
  let l3 := 4 * Real.pi * R
  let p1 := polarPoint O R 0
  let p2 := polarPoint O (2 * R) 0
  if s ≤ l1 then circleParam O R s
  else if s ≤ l1 + l2 then annSegParam p1 p2 (s - l1)
  else if s ≤ l1 + l2 + l3 then circleParam O (2 * R) (s - l1 - l2)
  else annSegParam p2 p1 (s - l1 - l2 - l3)

private theorem dist_polarPoint_zero_two (O : Plane) {R : ℝ} (hR : 0 < R) :
    dist (polarPoint O R 0) (polarPoint O (2 * R) 0) = R := by
  have hsq : dist (polarPoint O R 0) (polarPoint O (2 * R) 0) ^ 2 = R ^ 2 := by
    rw [dist_polarPoint_sq, sub_self, Real.cos_zero]; ring
  have h1 : dist (polarPoint O R 0) (polarPoint O (2 * R) 0) = Real.sqrt (R ^ 2) := by
    rw [← hsq, Real.sqrt_sq dist_nonneg]
  rw [h1, Real.sqrt_sq hR.le]

theorem annulusBoundaryParam_closed (O : Plane) {R : ℝ} (hR : 0 < R) :
    annulusBoundaryParam O R 0 = annulusBoundaryParam O R (annulusCurveLen R) := by
  unfold annulusBoundaryParam annulusCurveLen
  have hpi : 0 < Real.pi := Real.pi_pos
  have h0 : (0 : ℝ) ≤ 2 * Real.pi * R := by positivity
  have hn1 : ¬ (6 * Real.pi + 2) * R ≤ 2 * Real.pi * R := by nlinarith
  have hn2 : ¬ (6 * Real.pi + 2) * R ≤ 2 * Real.pi * R + R := by nlinarith
  have hn3 : ¬ (6 * Real.pi + 2) * R ≤ 2 * Real.pi * R + R + 4 * Real.pi * R := by nlinarith
  simp only [h0, hn1, hn2, hn3, ↓reduceIte]
  have hsub : (6 * Real.pi + 2) * R - 2 * Real.pi * R - R - 4 * Real.pi * R = R := by ring
  rw [hsub]
  have hd : dist (polarPoint O (2 * R) 0) (polarPoint O R 0) = R := by
    rw [dist_comm]; exact dist_polarPoint_zero_two O hR
  have hseg := annSegParam_end (polarPoint O (2 * R) 0) (polarPoint O R 0)
  rw [hd] at hseg
  rw [hseg]
  unfold circleParam; simp

theorem annulusBoundaryParam_lip (O : Plane) {R : ℝ} (hR : 0 < R) :
    ∀ s t : ℝ, 0 ≤ s → s ≤ annulusCurveLen R → 0 ≤ t → t ≤ annulusCurveLen R →
      dist (annulusBoundaryParam O R s) (annulusBoundaryParam O R t) ≤ |s - t| := by
  have hR0 : R ≠ 0 := hR.ne'
  let l1 := 2 * Real.pi * R
  let l2 := R
  let l3 := 4 * Real.pi * R
  let l4 := R
  let p1 := polarPoint O R 0
  let p2 := polarPoint O (2 * R) 0
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1 : 0 ≤ l1 := by dsimp [l1]; positivity
  have h2 : 0 ≤ l2 := hR.le
  have h3 : 0 ≤ l3 := by dsimp [l3]; positivity
  have h4 : 0 ≤ l4 := hR.le
  have hL : annulusCurveLen R = l1 + l2 + l3 + l4 := by
    unfold annulusCurveLen; dsimp [l1, l2, l3, l4]; ring
  let f1 := fun s => circleParam O R s
  let f2 := fun s => annSegParam p1 p2 (s - l1)
  let f3 := fun s => circleParam O (2 * R) (s - l1 - l2)
  let f4 := fun s => annSegParam p2 p1 (s - l1 - l2 - l3)
  let g34 := fun s => if s ≤ l1 + l2 + l3 then f3 s else f4 s
  let g234 := fun s => if s ≤ l1 + l2 then f2 s else g34 s
  let g1234 := fun s => if s ≤ l1 then f1 s else g234 s
  have hf1 : ∀ s t, 0 ≤ s → s ≤ l1 → 0 ≤ t → t ≤ l1 → dist (f1 s) (f1 t) ≤ |s - t| :=
    fun s t _ _ _ _ => circleParam_lip O hR s t
  have hf2 : ∀ s t, l1 ≤ s → s ≤ l1 + l2 → l1 ≤ t → t ≤ l1 + l2 →
      dist (f2 s) (f2 t) ≤ |s - t| := fun s t _ _ _ _ => by
    have hsub : (s - l1) - (t - l1) = s - t := by ring
    simpa [f2, hsub] using annSegParam_lip p1 p2 (s - l1) (t - l1)
  have hf3 : ∀ s t, l1 + l2 ≤ s → s ≤ l1 + l2 + l3 → l1 + l2 ≤ t → t ≤ l1 + l2 + l3 →
      dist (f3 s) (f3 t) ≤ |s - t| := fun s t _ _ _ _ => by
    have hsub : (s - l1 - l2) - (t - l1 - l2) = s - t := by ring
    simpa [f3, hsub] using circleParam_lip O (by linarith : 0 < 2 * R) (s - l1 - l2) (t - l1 - l2)
  have hf4 : ∀ s t, l1 + l2 + l3 ≤ s → s ≤ l1 + l2 + l3 + l4 →
      l1 + l2 + l3 ≤ t → t ≤ l1 + l2 + l3 + l4 → dist (f4 s) (f4 t) ≤ |s - t| :=
    fun s t _ _ _ _ => by
      have hsub : (s - l1 - l2 - l3) - (t - l1 - l2 - l3) = s - t := by ring
      simpa [f4, hsub] using annSegParam_lip p2 p1 (s - l1 - l2 - l3) (t - l1 - l2 - l3)
  have hg34 : ∀ s t, l1 + l2 ≤ s → s ≤ l1 + l2 + l3 + l4 →
      l1 + l2 ≤ t → t ≤ l1 + l2 + l3 + l4 → dist (g34 s) (g34 t) ≤ |s - t| := by
    refine lip_glue_ann (by linarith) (by linarith) ?_ hf3 hf4
    dsimp only [f3, f4, circleParam]
    have hsub1 : l1 + l2 + l3 - l1 - l2 = l3 := by ring
    rw [hsub1, sub_self, annSegParam_zero]
    have hdiv : l3 / (2 * R) = 2 * Real.pi := by dsimp [l3]; field_simp [hR0]; ring
    rw [hdiv]
    ext k; fin_cases k
    · change polarPoint O (2 * R) (2 * Real.pi) 0 = p2 0
      dsimp [p2]; rw [polarPoint_zero, polarPoint_zero, Real.cos_two_pi, Real.cos_zero]
    · change polarPoint O (2 * R) (2 * Real.pi) 1 = p2 1
      dsimp [p2]; rw [polarPoint_one, polarPoint_one, Real.sin_two_pi, Real.sin_zero]
  have hg234 : ∀ s t, l1 ≤ s → s ≤ l1 + l2 + l3 + l4 →
      l1 ≤ t → t ≤ l1 + l2 + l3 + l4 → dist (g234 s) (g234 t) ≤ |s - t| := by
    refine lip_glue_ann (by linarith) (by linarith) ?_ hf2 hg34
    have hle : l1 + l2 ≤ l1 + l2 + l3 := by linarith
    change annSegParam p1 p2 (l1 + l2 - l1) =
      if l1 + l2 ≤ l1 + l2 + l3 then circleParam O (2 * R) (l1 + l2 - l1 - l2) else f4 (l1 + l2)
    simp only [hle, ↓reduceIte]
    have hsub1 : l1 + l2 - l1 = R := by dsimp [l2]; ring
    have hsub2 : l1 + l2 - l1 - l2 = 0 := by ring
    have hseg := annSegParam_end p1 p2
    have hdp : dist p1 p2 = R := dist_polarPoint_zero_two O hR
    rw [hdp] at hseg
    rw [hsub2, hsub1, hseg]
    unfold circleParam; simp [p2]
  have hg1234 : ∀ s t, 0 ≤ s → s ≤ l1 + l2 + l3 + l4 →
      0 ≤ t → t ≤ l1 + l2 + l3 + l4 → dist (g1234 s) (g1234 t) ≤ |s - t| := by
    refine lip_glue_ann h1 (by linarith) ?_ hf1 hg234
    have hle : l1 ≤ l1 + l2 := by linarith
    change circleParam O R l1 = if l1 ≤ l1 + l2 then annSegParam p1 p2 (l1 - l1) else g34 l1
    simp only [hle, ↓reduceIte, sub_self, annSegParam_zero]
    unfold circleParam
    have hdiv : l1 / R = 2 * Real.pi := by dsimp [l1]; field_simp [hR0]
    rw [hdiv]
    ext k; fin_cases k
    · change polarPoint O R (2 * Real.pi) 0 = p1 0
      dsimp [p1]; rw [polarPoint_zero, polarPoint_zero, Real.cos_two_pi, Real.cos_zero]
    · change polarPoint O R (2 * Real.pi) 1 = p1 1
      dsimp [p1]; rw [polarPoint_one, polarPoint_one, Real.sin_two_pi, Real.sin_zero]
  intro s t hs0 hsL ht0 htL
  rw [hL] at hsL htL
  exact hg1234 s t hs0 hsL ht0 htL

theorem mem_annulusBoundaryParam (O : Plane) {R : ℝ} (hR : 0 < R) {p : Plane}
    (hp : dist p O = R ∨ dist p O = 2 * R) :
    ∃ s ∈ Set.Icc (0 : ℝ) (annulusCurveLen R), annulusBoundaryParam O R s = p := by
  obtain ⟨θ, hθ0, hθ2, hp_eq⟩ := exists_polar_coords O p
  have hpi : 0 < Real.pi := Real.pi_pos
  rcases hp with hd1 | hd2
  · refine ⟨θ * R, ⟨by positivity, ?_⟩, ?_⟩
    · unfold annulusCurveLen; nlinarith
    · unfold annulusBoundaryParam circleParam
      have hle : θ * R ≤ 2 * Real.pi * R := by nlinarith
      simp only [hle, ↓reduceIte]
      rw [mul_div_cancel_right₀ θ hR.ne', ← hd1, ← hp_eq]
  · by_cases hθz : θ = 0
    · refine ⟨2 * Real.pi * R + R, ⟨by positivity, ?_⟩, ?_⟩
      · unfold annulusCurveLen; nlinarith
      · unfold annulusBoundaryParam
        have hn1 : ¬ 2 * Real.pi * R + R ≤ 2 * Real.pi * R := by linarith
        simp only [hn1, le_refl, ↓reduceIte]
        have hsub : 2 * Real.pi * R + R - 2 * Real.pi * R = R := by ring
        have hseg := annSegParam_end (polarPoint O R 0) (polarPoint O (2 * R) 0)
        rw [dist_polarPoint_zero_two O hR] at hseg
        rw [hsub, hseg, ← hθz, ← hd2, ← hp_eq]
    · have hθpos : 0 < θ := lt_of_le_of_ne hθ0 (Ne.symm hθz)
      set s := 2 * Real.pi * R + R + θ * (2 * R)
      refine ⟨s, ⟨by dsimp [s]; positivity, ?_⟩, ?_⟩
      · unfold annulusCurveLen; dsimp [s]; nlinarith
      · unfold annulusBoundaryParam circleParam
        have hn1 : ¬ s ≤ 2 * Real.pi * R := by dsimp [s]; nlinarith
        have hn2 : ¬ s ≤ 2 * Real.pi * R + R := by dsimp [s]; nlinarith
        have hle3 : s ≤ 2 * Real.pi * R + R + 4 * Real.pi * R := by dsimp [s]; nlinarith
        simp only [hn1, hn2, hle3, ↓reduceIte]
        have hsub : s - 2 * Real.pi * R - R = θ * (2 * R) := by dsimp [s]; ring
        rw [hsub, mul_div_cancel_right₀ θ (by linarith : 2 * R ≠ 0), ← hd2, ← hp_eq]

/-! ### Open Annulus Clipping via `sInf` and Sum-of-Annuli Bound -/

/-- Open dyadic annulus `int(A_j) = {p | 2^j < dist p O < 2^{j+1}}`. -/
private def inAnnulusOpen (O : Plane) (j : ℤ) (p : Plane) : Prop :=
  (2 : ℝ) ^ j < dist p O ∧ dist p O < (2 : ℝ) ^ (j + 1)

private theorem inAnnulusOpen_disjoint (O : Plane) {j₁ j₂ : ℤ} {p : Plane}
    (h1 : inAnnulusOpen O j₁ p) (h2 : inAnnulusOpen O j₂ p) : j₁ = j₂ := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : j₁ + 1 ≤ j₂ := by omega
    have hpow : (2 : ℝ) ^ (j₁ + 1) ≤ (2 : ℝ) ^ j₂ :=
      zpow_le_zpow_right₀ (by norm_num) hle
    linarith [h1.2, h2.1]
  · have hle : j₂ + 1 ≤ j₁ := by omega
    have hpow : (2 : ℝ) ^ (j₂ + 1) ≤ (2 : ℝ) ^ j₁ :=
      zpow_le_zpow_right₀ (by norm_num) hle
    linarith [h2.2, h1.1]

private theorem depot_not_inAnnulusOpen (O : Plane) (j : ℤ) : ¬ inAnnulusOpen O j O := by
  intro h
  have hpos : (0 : ℝ) < (2 : ℝ) ^ j := zpow_pos (by norm_num) j
  unfold inAnnulusOpen at h
  rw [dist_self] at h
  linarith [h.1]

private noncomputable def annExitSet (O : Plane) (j : ℤ) (u v : Plane) : Set ℝ :=
  {t : ℝ | 0 ≤ t ∧ t ≤ 1 ∧ ¬ inAnnulusOpen O j ((1 - t) • u + t • v)}

private noncomputable def annExitParam (O : Plane) (j : ℤ) (u v : Plane) : ℝ :=
  sInf (annExitSet O j u v)

private noncomputable def annExitPoint (O : Plane) (j : ℤ) (u v : Plane) : Plane :=
  (1 - annExitParam O j u v) • u + annExitParam O j u v • v

private theorem continuous_seg_dist (O u v : Plane) :
    Continuous (fun t : ℝ => dist ((1 - t) • u + t • v) O) := by
  fun_prop

private theorem annExitSet_closed (O : Plane) (j : ℤ) (u v : Plane) :
    IsClosed (annExitSet O j u v) := by
  have hcont := continuous_seg_dist O u v
  have h1 : IsClosed {t : ℝ | 0 ≤ t} := isClosed_Ici
  have h2 : IsClosed {t : ℝ | t ≤ 1} := isClosed_Iic
  have h3 : IsClosed {t : ℝ | ¬ inAnnulusOpen O j ((1 - t) • u + t • v)} := by
    have heq : {t : ℝ | ¬ inAnnulusOpen O j ((1 - t) • u + t • v)} =
        {t : ℝ | dist ((1 - t) • u + t • v) O ≤ (2 : ℝ) ^ j} ∪
        {t : ℝ | (2 : ℝ) ^ (j + 1) ≤ dist ((1 - t) • u + t • v) O} := by
      ext t; simp only [Set.mem_ofPred_eq, Set.mem_union, inAnnulusOpen, not_and_or, not_lt]
    rw [heq]
    exact (isClosed_le hcont continuous_const).union (isClosed_le continuous_const hcont)
  exact h1.inter (h2.inter h3)

private theorem annExitParam_spec (O : Plane) (j : ℤ) {u v : Plane}
    (hu : inAnnulusOpen O j u) (hv : ¬ inAnnulusOpen O j v) :
    let t := annExitParam O j u v
    0 < t ∧ t ≤ 1 ∧
    (∀ s : ℝ, 0 ≤ s → s < t → inAnnulusOpen O j ((1 - s) • u + s • v)) ∧
    (dist (annExitPoint O j u v) O = (2 : ℝ) ^ j ∨
      dist (annExitPoint O j u v) O = 2 * (2 : ℝ) ^ j) := by
  intro t
  have hne : (annExitSet O j u v).Nonempty := ⟨1, zero_le_one, le_rfl, by simpa using hv⟩
  have hbdd : BddBelow (annExitSet O j u v) := ⟨0, fun _ hx => hx.1⟩
  have hmem : t ∈ annExitSet O j u v := (annExitSet_closed O j u v).csInf_mem hne hbdd
  have ht0_le : 0 ≤ t := hmem.1
  have ht1 : t ≤ 1 := hmem.2.1
  have ht_pos : 0 < t := by
    rcases eq_or_lt_of_le ht0_le with heq | hlt
    · exfalso; apply hmem.2.2; rw [← heq]; simpa using hu
    · exact hlt
  have hopen_lt : ∀ s : ℝ, 0 ≤ s → s < t → inAnnulusOpen O j ((1 - s) • u + s • v) := by
    intro s hs0 hst
    by_contra hnot
    have hs_mem : s ∈ annExitSet O j u v := ⟨hs0, le_trans hst.le ht1, hnot⟩
    have hts : t ≤ s := csInf_le hbdd hs_mem
    linarith
  have hpow2 : (2 : ℝ) ^ (j + 1) = 2 * (2 : ℝ) ^ j := by
    rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring
  have hbd_eq : dist (annExitPoint O j u v) O = (2 : ℝ) ^ j ∨
      dist (annExitPoint O j u v) O = 2 * (2 : ℝ) ^ j := by
    have hcont := continuous_seg_dist O u v
    have hinv : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (nhds 0) := by
      have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        (Filter.tendsto_add_atTop_nat 1)
      refine h1.congr fun n => ?_
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
      ring_nf
    have hlim : Filter.Tendsto (fun n : ℕ => t * (1 - 1 / ((n : ℝ) + 2)))
        Filter.atTop (nhds t) := by
      have h2 := ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv).const_mul t
      simpa [sub_zero, mul_one] using h2
    have hdist_lim := (hcont.tendsto t).comp hlim
    have hge_all : ∀ n : ℕ, (2 : ℝ) ^ j ≤
        dist ((1 - t * (1 - 1 / ((n : ℝ) + 2))) • u + (t * (1 - 1 / ((n : ℝ) + 2))) • v) O := by
      intro n
      have hpos_n : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have h0 : 0 ≤ t * (1 - 1 / ((n : ℝ) + 2)) := by
        have : 1 / ((n : ℝ) + 2) ≤ 1 := (div_le_one hpos_n).mpr (by linarith)
        exact mul_nonneg ht_pos.le (by linarith)
      have hlt : t * (1 - 1 / ((n : ℝ) + 2)) < t := by
        have : 0 < 1 / ((n : ℝ) + 2) := by positivity
        nlinarith
      exact (hopen_lt _ h0 hlt).1.le
    have hle_all : ∀ n : ℕ,
        dist ((1 - t * (1 - 1 / ((n : ℝ) + 2))) • u + (t * (1 - 1 / ((n : ℝ) + 2))) • v) O ≤
          (2 : ℝ) ^ (j + 1) := by
      intro n
      have hpos_n : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have h0 : 0 ≤ t * (1 - 1 / ((n : ℝ) + 2)) := by
        have : 1 / ((n : ℝ) + 2) ≤ 1 := (div_le_one hpos_n).mpr (by linarith)
        exact mul_nonneg ht_pos.le (by linarith)
      have hlt : t * (1 - 1 / ((n : ℝ) + 2)) < t := by
        have : 0 < 1 / ((n : ℝ) + 2) := by positivity
        nlinarith
      exact (hopen_lt _ h0 hlt).2.le
    have hge_t : (2 : ℝ) ^ j ≤ dist (annExitPoint O j u v) O :=
      ge_of_tendsto hdist_lim (Filter.Eventually.of_forall hge_all)
    have hle_t : dist (annExitPoint O j u v) O ≤ (2 : ℝ) ^ (j + 1) :=
      le_of_tendsto hdist_lim (Filter.Eventually.of_forall hle_all)
    have hnot_open : ¬ inAnnulusOpen O j (annExitPoint O j u v) := hmem.2.2
    simp only [inAnnulusOpen, not_and_or, not_lt] at hnot_open
    rcases hnot_open with h1 | h2
    · exact Or.inl (le_antisymm h1 hge_t)
    · exact Or.inr (by rw [← hpow2]; exact le_antisymm hle_t h2)
  exact ⟨ht_pos, ht1, hopen_lt, hbd_eq⟩

private theorem dist_u_annExitPoint (O : Plane) (j : ℤ) {u v : Plane}
    (hu : inAnnulusOpen O j u) (hv : ¬ inAnnulusOpen O j v) :
    dist u (annExitPoint O j u v) = annExitParam O j u v * dist u v := by
  have ht := (annExitParam_spec O j hu hv).1.le
  dsimp only [annExitPoint]
  rw [dist_eq_norm, dist_eq_norm]
  have hsub : u - ((1 - annExitParam O j u v) • u + annExitParam O j u v • v) =
      annExitParam O j u v • (u - v) := by
    ext k; fin_cases k <;> simp <;> ring
  rw [hsub, norm_smul, Real.norm_of_nonneg ht]

private noncomputable def annEdgeCharge (O : Plane) (j : ℤ) (u v : Plane) : ℝ := by
  classical
  exact if inAnnulusOpen O j u then
    if inAnnulusOpen O j v then dist u v
    else annExitParam O j u v * dist u v
  else
    if inAnnulusOpen O j v then annExitParam O j v u * dist u v
    else 0

private theorem sum_annEdgeCharge_le (O : Plane) (J : Finset ℤ) (u v : Plane) :
    ∑ j ∈ J, annEdgeCharge O j u v ≤ dist u v := by
  classical
  by_cases hu : ∃ j₁ ∈ J, inAnnulusOpen O j₁ u
  · obtain ⟨j₁, hj₁, h1⟩ := hu
    by_cases hv : ∃ j₂ ∈ J, inAnnulusOpen O j₂ v
    · obtain ⟨j₂, hj₂, h2⟩ := hv
      by_cases heq : j₁ = j₂
      · subst heq
        have hsum : ∑ j ∈ J, annEdgeCharge O j u v = annEdgeCharge O j₁ u v := by
          refine Finset.sum_eq_single j₁ ?_ (fun h => absurd hj₁ h)
          intro j _ hne
          have hu' : ¬ inAnnulusOpen O j u := fun h => hne (inAnnulusOpen_disjoint O h h1)
          have hv' : ¬ inAnnulusOpen O j v := fun h => hne (inAnnulusOpen_disjoint O h h2)
          unfold annEdgeCharge; simp only [hu', hv', ↓reduceIte]
        rw [hsum]; unfold annEdgeCharge; simp only [h1, h2, ↓reduceIte]; exact le_rfl
      · have hsum : ∑ j ∈ J, annEdgeCharge O j u v =
            annEdgeCharge O j₁ u v + annEdgeCharge O j₂ u v := by
          have hpair : ({j₁, j₂} : Finset ℤ) ⊆ J := by
            intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          rw [← Finset.sum_subset hpair]
          · exact Finset.sum_pair heq
          · intro j _ hnot
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
            have hu' : ¬ inAnnulusOpen O j u := fun h => hnot.1 (inAnnulusOpen_disjoint O h h1)
            have hv' : ¬ inAnnulusOpen O j v := fun h => hnot.2 (inAnnulusOpen_disjoint O h h2)
            unfold annEdgeCharge; simp only [hu', hv', ↓reduceIte]
        rw [hsum]
        have h1v : ¬ inAnnulusOpen O j₁ v := fun h => heq (inAnnulusOpen_disjoint O h h2)
        have h2u : ¬ inAnnulusOpen O j₂ u := fun h => heq (inAnnulusOpen_disjoint O h1 h)
        unfold annEdgeCharge; simp only [h1, h1v, h2u, h2, ↓reduceIte]
        have hs1 := annExitParam_spec O j₁ h1 h1v
        have hs2 := annExitParam_spec O j₂ h2 h2u
        set t₁ := annExitParam O j₁ u v
        set t₂ := annExitParam O j₂ v u
        have hsum_t : t₁ + t₂ ≤ 1 := by
          by_contra hgt; push Not at hgt
          set s := (1 - t₂ + t₁) / 2
          have hs0 : 0 ≤ s := by dsimp [s]; linarith [hs1.1, hs2.2.1]
          have hst1 : s < t₁ := by dsimp [s]; linarith
          have h1s0 : 0 ≤ 1 - s := by dsimp [s]; linarith [hs1.2.1, hs2.1]
          have h1st2 : 1 - s < t₂ := by dsimp [s]; linarith
          have hp1 := hs1.2.2.1 s hs0 hst1
          have hp2 := hs2.2.2.1 (1 - s) h1s0 h1st2
          have hpt : (1 - (1 - s)) • v + (1 - s) • u = (1 - s) • u + s • v := by
            ext k; fin_cases k <;> simp <;> ring
          rw [hpt] at hp2
          exact heq (inAnnulusOpen_disjoint O hp1 hp2)
        have hd : 0 ≤ dist u v := dist_nonneg
        nlinarith
    · push Not at hv
      have hsum : ∑ j ∈ J, annEdgeCharge O j u v = annEdgeCharge O j₁ u v := by
        refine Finset.sum_eq_single j₁ ?_ (fun h => absurd hj₁ h)
        intro j hj hne
        have hu' : ¬ inAnnulusOpen O j u := fun h => hne (inAnnulusOpen_disjoint O h h1)
        unfold annEdgeCharge; simp only [hu', hv j hj, ↓reduceIte]
      rw [hsum]; unfold annEdgeCharge; simp only [h1, hv j₁ hj₁, ↓reduceIte]
      have ht1 := (annExitParam_spec O j₁ h1 (hv j₁ hj₁)).2.1
      have hd : 0 ≤ dist u v := dist_nonneg
      nlinarith
  · push Not at hu
    by_cases hv : ∃ j₂ ∈ J, inAnnulusOpen O j₂ v
    · obtain ⟨j₂, hj₂, h2⟩ := hv
      have hsum : ∑ j ∈ J, annEdgeCharge O j u v = annEdgeCharge O j₂ u v := by
        refine Finset.sum_eq_single j₂ ?_ (fun h => absurd hj₂ h)
        intro j hj hne
        have hv' : ¬ inAnnulusOpen O j v := fun h => hne (inAnnulusOpen_disjoint O h h2)
        unfold annEdgeCharge; simp only [hu j hj, hv', ↓reduceIte]
      rw [hsum]; unfold annEdgeCharge; simp only [hu j₂ hj₂, h2, ↓reduceIte]
      have ht2 := (annExitParam_spec O j₂ h2 (hu j₂ hj₂)).2.1
      have hd : 0 ≤ dist u v := dist_nonneg
      nlinarith
    · push Not at hv
      have hzero : ∑ j ∈ J, annEdgeCharge O j u v = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        unfold annEdgeCharge; simp only [hu j hj, hv j hj, ↓reduceIte]
      rw [hzero]; exact dist_nonneg

private noncomputable def annWalkCharge (f : Plane → Plane → ℝ) :
    Plane → List Plane → Plane → ℝ
  | a, [], b => f a b
  | a, x :: xs, b => f a x + annWalkCharge f x xs b

private theorem sum_annWalkCharge_le (O : Plane) (J : Finset ℤ)
    (a : Plane) (l : List Plane) (b : Plane) :
    ∑ j ∈ J, annWalkCharge (annEdgeCharge O j) a l b ≤ walkCostPoints a l b := by
  induction l generalizing a with
  | nil => simp only [annWalkCharge, walkCostPoints_nil]; exact sum_annEdgeCharge_le O J a b
  | cons x xs ih =>
    simp only [annWalkCharge, walkCostPoints_cons, Finset.sum_add_distrib]
    exact add_le_add (sum_annEdgeCharge_le O J a x) (ih x)

private noncomputable def annTakeRun (P : Plane → Prop) [DecidablePred P]
    (cur : Plane) : List Plane → Plane → List Plane × Plane × Plane × List Plane
  | [], b => ([], cur, b, [])
  | y :: ys, b =>
    if P y then
      let (rt, lastV, ex, rest) := annTakeRun P y ys b
      (y :: rt, lastV, ex, rest)
    else
      ([], cur, y, ys)

private theorem annTakeRun_rest_len (P : Plane → Prop) [DecidablePred P]
    (cur : Plane) (xs : List Plane) (b : Plane) :
    (annTakeRun P cur xs b).2.2.2.length ≤ xs.length := by
  induction xs generalizing cur with
  | nil => simp [annTakeRun]
  | cons y ys ih =>
    dsimp [annTakeRun]; split_ifs
    · exact Nat.le_succ_of_le (ih y)
    · exact Nat.le_succ _

private theorem annTakeRun_spec (O : Plane) (j : ℤ) [DecidablePred (inAnnulusOpen O j)]
    (cur : Plane) (xs : List Plane) (b : Plane)
    (hcur : inAnnulusOpen O j cur) (hb : ¬ inAnnulusOpen O j b) :
    let r := annTakeRun (inAnnulusOpen O j) cur xs b
    inAnnulusOpen O j r.2.1 ∧
    ¬ inAnnulusOpen O j r.2.2.1 ∧
    r.2.2.2.length ≤ xs.length ∧
    (∀ v ∈ xs, inAnnulusOpen O j v → v ∈ r.1 ∨ v ∈ r.2.2.2) ∧
    walkCostPoints cur r.1 (annExitPoint O j r.2.1 r.2.2.1) +
        annWalkCharge (annEdgeCharge O j) r.2.2.1 r.2.2.2 b =
      annWalkCharge (annEdgeCharge O j) cur xs b := by
  induction xs generalizing cur with
  | nil =>
    dsimp [annTakeRun, annWalkCharge]
    refine ⟨hcur, hb, le_rfl, (fun _ h _ => nomatch h), ?_⟩
    rw [walkCostPoints_nil, dist_u_annExitPoint O j hcur hb]
    unfold annEdgeCharge; simp only [hcur, hb, ↓reduceIte, add_zero]
  | cons y ys ih =>
    dsimp [annTakeRun]; split_ifs with hy
    · have hih := ih y hy
      rcases htr : annTakeRun (inAnnulusOpen O j) y ys b with ⟨rt, lastV, ex, rest⟩
      rw [htr] at hih; dsimp only at hih ⊢
      refine ⟨hih.1, hih.2.1, Nat.le_succ_of_le hih.2.2.1, ?_, ?_⟩
      · intro v hv hPv
        rcases List.mem_cons.mp hv with rfl | hv'
        · exact Or.inl List.mem_cons_self
        · rcases hih.2.2.2.1 v hv' hPv with h1 | h2
          · exact Or.inl (List.mem_cons_of_mem _ h1)
          · exact Or.inr h2
      · simp only [walkCostPoints_cons, annWalkCharge]
        have hch : annEdgeCharge O j cur y = dist cur y := by
          unfold annEdgeCharge; simp only [hcur, hy, ↓reduceIte]
        rw [hch, add_assoc, hih.2.2.2.2]
    · dsimp only
      refine ⟨hcur, hy, Nat.le_succ _, ?_, ?_⟩
      · intro v hv hPv
        rcases List.mem_cons.mp hv with rfl | hv'
        · exact absurd hPv hy
        · exact Or.inr hv'
      · simp only [walkCostPoints_nil, annWalkCharge]
        rw [dist_u_annExitPoint O j hcur hy]
        have hch : annEdgeCharge O j cur y = annExitParam O j cur y * dist cur y := by
          unfold annEdgeCharge; simp only [hcur, hy, ↓reduceIte]
        rw [hch]

private noncomputable def annExtractRuns (O : Plane) (j : ℤ)
    [DecidablePred (inAnnulusOpen O j)]
    (a : Plane) (l : List Plane) (b : Plane) : List (Plane × List Plane × Plane) :=
  match l with
  | [] => []
  | x :: xs =>
    if inAnnulusOpen O j x then
      let r := annTakeRun (inAnnulusOpen O j) x xs b
      (annExitPoint O j x a, x :: r.1, annExitPoint O j r.2.1 r.2.2.1) ::
        annExtractRuns O j r.2.2.1 r.2.2.2 b
    else
      annExtractRuns O j x xs b
termination_by l.length
decreasing_by
  · have := annTakeRun_rest_len (inAnnulusOpen O j) x xs b; simp only [List.length_cons]; omega
  · simp

private theorem annExtractRuns_spec (O : Plane) (j : ℤ) [DecidablePred (inAnnulusOpen O j)]
    (a : Plane) (l : List Plane) (b : Plane)
    (ha : ¬ inAnnulusOpen O j a) (hb : ¬ inAnnulusOpen O j b) :
    let runs := annExtractRuns O j a l b
    (∀ r ∈ runs,
      (dist r.1 O = (2 : ℝ) ^ j ∨ dist r.1 O = 2 * (2 : ℝ) ^ j) ∧
      (dist r.2.2 O = (2 : ℝ) ^ j ∨ dist r.2.2 O = 2 * (2 : ℝ) ^ j)) ∧
    (∀ v ∈ l, inAnnulusOpen O j v → ∃ r ∈ runs, v ∈ r.2.1) ∧
    (runs.map fun r => walkCostPoints r.1 r.2.1 r.2.2).sum =
      annWalkCharge (annEdgeCharge O j) a l b := by
  induction hn : l.length using Nat.strong_induction_on generalizing a l with
  | ind n ih =>
    cases l with
    | nil =>
      rw [annExtractRuns]
      refine ⟨(fun _ h => nomatch h), (fun _ h _ => nomatch h), ?_⟩
      simp only [List.map_nil, List.sum_nil, annWalkCharge]
      unfold annEdgeCharge; simp only [ha, hb, ↓reduceIte]
    | cons x xs =>
      rw [annExtractRuns]; split_ifs with hx
      · have htr := annTakeRun_spec O j x xs b hx hb
        set r := annTakeRun (inAnnulusOpen O j) x xs b
        have hlen_lt : r.2.2.2.length < n := by
          have := htr.2.2.1; simp only [List.length_cons] at hn; omega
        have hrec := ih r.2.2.2.length hlen_lt r.2.2.1 r.2.2.2 htr.2.1 rfl
        have hpin := (annExitParam_spec O j hx ha).2.2.2
        have hpout := (annExitParam_spec O j htr.1 htr.2.1).2.2.2
        refine ⟨?_, ?_, ?_⟩
        · intro run hrun
          rcases List.mem_cons.mp hrun with rfl | hrun'
          · exact ⟨hpin, hpout⟩
          · exact hrec.1 run hrun'
        · intro v hv hPv
          rcases List.mem_cons.mp hv with rfl | hv'
          · exact ⟨_, List.mem_cons_self, List.mem_cons_self⟩
          · rcases htr.2.2.2.1 v hv' hPv with h1 | h2
            · exact ⟨_, List.mem_cons_self, List.mem_cons_of_mem _ h1⟩
            · obtain ⟨run, hrun, hvrun⟩ := hrec.2.1 v h2 hPv
              exact ⟨run, List.mem_cons_of_mem _ hrun, hvrun⟩
        · simp only [List.map_cons, List.sum_cons, walkCostPoints_cons, annWalkCharge]
          rw [hrec.2.2, add_assoc, htr.2.2.2.2]
          rw [dist_comm, dist_u_annExitPoint O j hx ha, dist_comm x a]
          have hch : annEdgeCharge O j a x = annExitParam O j x a * dist a x := by
            unfold annEdgeCharge; simp only [ha, hx, ↓reduceIte]
          rw [hch]
      · have hlen_lt : xs.length < n := by simp only [List.length_cons] at hn; omega
        have hrec := ih xs.length hlen_lt x xs hx rfl
        refine ⟨hrec.1, ?_, ?_⟩
        · intro v hv hPv
          rcases List.mem_cons.mp hv with rfl | hv'
          · exact absurd hPv hx
          · exact hrec.2.1 v hv' hPv
        · simp only [annWalkCharge]; rw [hrec.2.2]
          have hch : annEdgeCharge O j a x = 0 := by
            unfold annEdgeCharge; simp only [ha, hx, ↓reduceIte]
          rw [hch, zero_add]

private theorem sum_zpow_two_le (S : Finset ℤ) (hne : S.Nonempty) :
    ∑ j ∈ S, (2 : ℝ) ^ j ≤ 2 * (2 : ℝ) ^ (S.max' hne) := by
  set M := S.max' hne
  set m := S.min' hne
  have hmM : m ≤ M := Finset.min'_le S M (Finset.max'_mem S hne)
  let N := (M - m).toNat
  have hsub : S ⊆ (Finset.range (N + 1)).image (fun k : ℕ => M - (k : ℤ)) := by
    intro j hj
    have hj_le : j ≤ M := Finset.le_max' S j hj
    have hj_ge : m ≤ j := Finset.min'_le S j hj
    refine Finset.mem_image.mpr ⟨(M - j).toNat, Finset.mem_range.mpr (by omega), ?_⟩
    omega
  have hle1 : ∑ j ∈ S, (2 : ℝ) ^ j ≤
      ∑ j ∈ (Finset.range (N + 1)).image (fun k : ℕ => M - (k : ℤ)), (2 : ℝ) ^ j :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => zpow_nonneg (by norm_num) _
  have hinj : Function.Injective (fun k : ℕ => M - (k : ℤ)) := fun a b h => by dsimp at h; omega
  rw [Finset.sum_image (fun a _ b _ h => hinj h)] at hle1
  have hgeom : ∀ n : ℕ, ∑ k ∈ Finset.range n, (2 : ℝ) ^ (M - (k : ℤ)) ≤ 2 * (2 : ℝ) ^ M := by
    intro n
    have hpow : ∀ k : ℕ, (2 : ℝ) ^ (M - (k : ℤ)) = (2 : ℝ) ^ M * ((1 / 2 : ℝ) ^ k) := by
      intro k
      rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, div_eq_mul_inv, ← inv_pow,
        one_div]
    simp_rw [hpow, ← Finset.mul_sum]
    have hsum : ∑ k ∈ Finset.range n, (1 / 2 : ℝ) ^ k ≤ 2 := by
      induction n with
      | zero => norm_num
      | succ n ih =>
        have hclosed : ∀ m : ℕ,
            ∑ k ∈ Finset.range m, (1 / 2 : ℝ) ^ k = 2 - (1 / 2 : ℝ) ^ m * 2 := by
          intro m
          induction m with
          | zero => norm_num
          | succ m ihm =>
            rw [Finset.sum_range_succ, ihm, pow_succ]
            ring
        rw [hclosed]
        have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (n + 1) * 2 := by positivity
        linarith
    exact mul_le_mul_of_nonneg_left hsum (zpow_nonneg (by norm_num) M) |>.trans (by ring_nf; rfl)
  exact hle1.trans (hgeom (N + 1))

/-- **Sum-of-Annuli Optimal Cost Bound** (backbone of `lem:bounded-distance`):
For any CVRP instance `I` and any finite disjoint family of dyadic annuli
`U j ⊆ {v | 2^j ≤ dist(v) < 2^{j+1}}` (`j ∈ J`),
`∑ j ∈ J, opt (I.subinstance (U j)) ≤ 46 * opt I`. -/
theorem sum_opt_annuli_le (I : CVRPInstance) (J : Finset ℤ)
    (U : ℤ → List (Fin I.n))
    (hUnd : ∀ j ∈ J, (U j).Nodup)
    (hUpos : ∀ j ∈ J, ∀ v ∈ U j, (2 : ℝ) ^ j ≤ I.depotDist v ∧ I.depotDist v < (2 : ℝ) ^ (j + 1))
    (hUdisj : ∀ j₁ ∈ J, ∀ j₂ ∈ J, j₁ ≠ j₂ → ∀ v, v ∈ U j₁ → v ∉ U j₂) :
    ∑ j ∈ J, opt (I.subinstance (U j)) ≤ 46 * opt I := by
  classical
  obtain ⟨OPT, hOPT_feas, hOPT_cost⟩ := exists_optimal I
  let tours : List (List Plane) := OPT.map fun t => t.map I.posNat
  have htours_cost : (tours.map (tourCostPoints I.depot)).sum = opt I := by
    rw [← hOPT_cost, solCost_eq]
    dsimp only [tours]
    rw [List.map_map]
    congr 1
    exact List.map_congr_left fun t _ => by simp only [Function.comp_apply, tourCost_eq]
  let Jne : Finset ℤ := J.filter fun j => U j ≠ []
  have hsum_Jne : ∑ j ∈ J, opt (I.subinstance (U j)) = ∑ j ∈ Jne, opt (I.subinstance (U j)) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hnot => ?_
    simp only [Jne, Finset.mem_filter, hj, true_and, not_not] at hnot
    have hfeas0 : Feasible (I.subinstance (U j)) [] :=
      ⟨fun _ h => (nomatch h), by simp [hnot], fun _ h => (nomatch h)⟩
    exact le_antisymm ((opt_le_solCost hfeas0).trans (by simp [solCost_eq])) (opt_nonneg _)
  rw [hsum_Jne]
  by_cases hJne_empty : Jne = ∅
  · rw [hJne_empty, Finset.sum_empty]
    linarith [opt_nonneg I]
  have hJne_nonempty : Jne.Nonempty := Finset.nonempty_iff_ne_empty.mpr hJne_empty
  -- Per-annulus bound via Karp patching on `annulusBoundaryParam` + `lem_rad`.
  have hann : ∀ j ∈ Jne,
      opt (I.subinstance (U j)) ≤
        (tours.map fun t => annWalkCharge (annEdgeCharge I.depot j) I.depot t I.depot).sum +
          43 * (2 : ℝ) ^ j +
          ∑ v : Fin (U j).length,
            4 * (I.subinstance (U j)).depotDist v * (I.subinstance (U j)).demand v := by
    intro j hj
    have hjJ : j ∈ J := (Finset.mem_filter.mp hj).1
    have hj_ne : U j ≠ [] := (Finset.mem_filter.mp hj).2
    set Ij := I.subinstance (U j)
    set R : ℝ := (2 : ℝ) ^ j
    have hR : 0 < R := zpow_pos (by norm_num) j
    set L := annulusCurveLen R
    set γ := annulusBoundaryParam I.depot R
    have hL_nn : 0 ≤ L := by unfold L annulusCurveLen; positivity
    have hL_le : L ≤ 26 * R := by
      unfold L annulusCurveLen; nlinarith [Real.pi_lt_four]
    have hdep : ¬ inAnnulusOpen I.depot j I.depot := depot_not_inAnnulusOpen I.depot j
    let paramOf (p : Plane) : ℝ :=
      if h : dist p I.depot = R ∨ dist p I.depot = 2 * R then
        Classical.choose (mem_annulusBoundaryParam I.depot hR h)
      else 0
    have hparam_spec : ∀ p, (dist p I.depot = R ∨ dist p I.depot = 2 * R) →
        0 ≤ paramOf p ∧ paramOf p ≤ L ∧ γ (paramOf p) = p := by
      intro p hp
      dsimp only [paramOf]; simp only [hp, ↓reduceDIte]
      have hs := Classical.choose_spec (mem_annulusBoundaryParam I.depot hR hp)
      exact ⟨hs.1.1, hs.1.2, hs.2⟩
    let Q : List Plane := ((List.range Ij.n).map Ij.posNat).dedup
    have hQnd : Q.Nodup := List.nodup_dedup _
    have hQ_dist : ∀ q ∈ Q, R ≤ dist q I.depot ∧ dist q I.depot < (2 : ℝ) ^ (j + 1) := by
      intro q hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hq)
      have hilt : i < Ij.n := List.mem_range.mp hi
      rw [Ij.posNat_of_lt hilt]
      have hv_mem : (U j).get ⟨i, hilt⟩ ∈ U j := List.get_mem (U j) ⟨i, hilt⟩
      have hpos := hUpos j hjJ _ hv_mem
      rw [CVRPInstance.depotDist_eq] at hpos
      exact hpos
    have hQ_cov : ∀ q ∈ Q, ∃ t ∈ tours, q ∈ t := by
      intro q hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hq)
      have hilt : i < Ij.n := List.mem_range.mp hi
      rw [Ij.posNat_of_lt hilt]
      set v : Fin I.n := (U j).get ⟨i, hilt⟩
      have hv_flat : v.1 ∈ OPT.flatten :=
        hOPT_feas.covers_exact.symm.subset (List.mem_range.mpr v.2)
      obtain ⟨t, htOPT, hvt⟩ := List.mem_flatten.mp hv_flat
      refine ⟨t.map I.posNat, List.mem_map.mpr ⟨t, htOPT, rfl⟩,
        List.mem_map.mpr ⟨v.1, hvt, I.posNat_of_lt v.2⟩⟩
    let rawRuns := tours.flatMap fun t => annExtractRuns I.depot j I.depot t I.depot
    let runPaths := rawRuns.map fun r => (paramOf r.1, r.2.1, paramOf r.2.2)
    let bdPts := Q.filter fun q => decide (¬ inAnnulusOpen I.depot j q)
    let bdPaths := bdPts.map fun q => (paramOf q, [q], paramOf q)
    let paths := runPaths ++ bdPaths
    have hraw_bd : ∀ r ∈ rawRuns,
        (dist r.1 I.depot = R ∨ dist r.1 I.depot = 2 * R) ∧
        (dist r.2.2 I.depot = R ∨ dist r.2.2 I.depot = 2 * R) := by
      intro r hr
      obtain ⟨t, _, hrt⟩ := List.mem_flatMap.mp hr
      exact (annExtractRuns_spec I.depot j I.depot t I.depot hdep hdep).1 r hrt
    have hbd_dist : ∀ q ∈ bdPts, dist q I.depot = R ∨ dist q I.depot = 2 * R := by
      intro q hq
      have hqf := List.mem_filter.mp hq
      have hqd := hQ_dist q hqf.1
      have hnot : ¬ inAnnulusOpen I.depot j q := of_decide_eq_true hqf.2
      simp only [inAnnulusOpen, not_and_or, not_lt] at hnot
      rcases hnot with h1 | h2
      · exact Or.inl (le_antisymm h1 hqd.1)
      · linarith [hqd.2]
    have hpaths_param : ∀ p ∈ paths, 0 ≤ p.1 ∧ p.1 ≤ L ∧ 0 ≤ p.2.2 ∧ p.2.2 ≤ L := by
      intro p hp
      rcases List.mem_append.mp hp with hp1 | hp2
      · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp1
        have hbd := hraw_bd r hr
        have hs1 := hparam_spec r.1 hbd.1
        have hs2 := hparam_spec r.2.2 hbd.2
        exact ⟨hs1.1, hs1.2.1, hs2.1, hs2.2.1⟩
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp2
        have hs := hparam_spec q (hbd_dist q hq)
        exact ⟨hs.1, hs.2.1, hs.1, hs.2.1⟩
    have hQcov_paths : ∀ q ∈ Q, ∃ p ∈ paths, q ∈ p.2.1 := by
      intro q hq
      by_cases hopen : inAnnulusOpen I.depot j q
      · obtain ⟨t, ht, hqt⟩ := hQ_cov q hq
        obtain ⟨r, hr, hqr⟩ :=
          (annExtractRuns_spec I.depot j I.depot t I.depot hdep hdep).2.1 q hqt hopen
        exact ⟨(paramOf r.1, r.2.1, paramOf r.2.2),
          List.mem_append_left _ (List.mem_map.mpr ⟨r, List.mem_flatMap.mpr ⟨t, ht, hr⟩, rfl⟩),
          hqr⟩
      · exact ⟨(paramOf q, [q], paramOf q),
          List.mem_append_right _ (List.mem_map.mpr ⟨q,
            List.mem_filter.mpr ⟨hq, decide_eq_true hopen⟩, rfl⟩),
          List.mem_singleton_self q⟩
    obtain ⟨cyc, hcyc_perm, hcyc_cost⟩ := karp_patching_of_boundary_param hL_nn γ
      (annulusBoundaryParam_closed I.depot hR)
      (annulusBoundaryParam_lip I.depot hR)
      paths hpaths_param Q hQnd hQcov_paths
    have hbd_zero : (bdPaths.map fun p => walkCostPoints (γ p.1) p.2.1 (γ p.2.2)).sum = 0 := by
      exact List.sum_eq_zero fun x hx => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
        have hs := hparam_spec q (hbd_dist q hq)
        simp only [walkCostPoints_cons, walkCostPoints_nil, hs.2.2, dist_self, add_zero]
    have hrun_sum : (runPaths.map fun p => walkCostPoints (γ p.1) p.2.1 (γ p.2.2)).sum =
        (tours.map fun t => annWalkCharge (annEdgeCharge I.depot j) I.depot t I.depot).sum := by
      have hmap_eq : runPaths.map (fun p => walkCostPoints (γ p.1) p.2.1 (γ p.2.2)) =
          rawRuns.map (fun r => walkCostPoints r.1 r.2.1 r.2.2) := by
        dsimp only [runPaths]; rw [List.map_map]
        refine List.map_congr_left fun r hr => ?_
        have hbd := hraw_bd r hr
        have hs1 := hparam_spec r.1 hbd.1
        have hs2 := hparam_spec r.2.2 hbd.2
        simp only [Function.comp_apply, hs1.2.2, hs2.2.2]
      rw [hmap_eq]; dsimp only [rawRuns]
      have hflat : ∀ M : List (List Plane),
          ((M.flatMap fun t => annExtractRuns I.depot j I.depot t I.depot).map
            fun r => walkCostPoints r.1 r.2.1 r.2.2).sum =
          (M.map fun t => annWalkCharge (annEdgeCharge I.depot j) I.depot t I.depot).sum := by
        intro M
        induction M with
        | nil => simp
        | cons t ts ih =>
          simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
            List.sum_cons, ih]
          rw [(annExtractRuns_spec I.depot j I.depot t I.depot hdep hdep).2.2]
      exact hflat tours
    have hpaths_sum : (paths.map fun p => walkCostPoints (γ p.1) p.2.1 (γ p.2.2)).sum =
        (tours.map fun t => annWalkCharge (annEdgeCharge I.depot j) I.depot t I.depot).sum := by
      dsimp only [paths]; rw [List.map_append, List.sum_append, hrun_sum, hbd_zero, add_zero]
    rw [hpaths_sum] at hcyc_cost
    -- Convert `cyc` into a `t_TSP` for `Ij` and apply `lem_rad`.
    obtain ⟨t_TSP, ht_perm, ht_cost⟩ := exists_tsp_expand_dedup Ij hcyc_perm
    obtain ⟨S_j, hSj_feas, hSj_cost⟩ := lem_rad Ij ht_perm
    have hopt_le : opt Ij ≤ solCost Ij S_j := opt_le_solCost hSj_feas
    have htour_le : tourCostPoints I.depot cyc ≤ cycleCostPoints cyc + 4 * R := by
      cases hcyc_eq : cyc with
      | nil =>
        exfalso
        rw [hcyc_eq] at hcyc_perm
        have hQ_nil : Q = [] := hcyc_perm.symm.eq_nil
        have hlen_pos : 0 < Ij.n := List.length_pos_iff.mpr hj_ne
        have h0_mem : Ij.posNat 0 ∈ Q :=
          List.mem_dedup.mpr (List.mem_map.mpr ⟨0, List.mem_range.mpr hlen_pos, rfl⟩)
        rw [hQ_nil] at h0_mem
        exact (nomatch h0_mem)
      | cons p0 ps =>
        have hp0_mem : p0 ∈ Q := hcyc_perm.subset (hcyc_eq ▸ List.mem_cons_self)
        have hp0_d := (hQ_dist p0 hp0_mem).2
        have hpow2 : (2 : ℝ) ^ (j + 1) = 2 * R := by
          dsimp [R]; rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring
        have h1 := tourCostPoints_le_cycleCostPoints_add I.depot p0 ps
        linarith
    have hIj_dep : Ij.depot = I.depot := rfl
    rw [hIj_dep] at ht_cost
    change opt Ij ≤
      (tours.map fun t => annWalkCharge (annEdgeCharge I.depot j) I.depot t I.depot).sum +
        43 * R + ∑ v : Fin Ij.n, 4 * Ij.depotDist v * Ij.demand v
    linarith
  -- Sum `hann` across all `j ∈ Jne`!
  have hsum_all :
      ∑ j ∈ Jne, opt (I.subinstance (U j)) ≤
        ∑ j ∈ Jne,
            (tours.map fun t => annWalkCharge (annEdgeCharge I.depot j) I.depot t I.depot).sum +
          43 * ∑ j ∈ Jne, (2 : ℝ) ^ j +
          ∑ j ∈ Jne, ∑ v : Fin (U j).length,
            4 * (I.subinstance (U j)).depotDist v * (I.subinstance (U j)).demand v := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j hj => hann j hj
  -- Bound Term 1: `∑_j annWalkCharge ≤ opt I`.
  have hterm1 :
      ∑ j ∈ Jne,
          (tours.map fun t => annWalkCharge (annEdgeCharge I.depot j) I.depot t I.depot).sum ≤
        opt I := by
    rw [← htours_cost]
    have hcomm : ∀ M : List (List Plane),
        ∑ j ∈ Jne, (M.map fun t => annWalkCharge (annEdgeCharge I.depot j) I.depot t I.depot).sum =
        (M.map fun t => ∑ j ∈ Jne,
          annWalkCharge (annEdgeCharge I.depot j) I.depot t I.depot).sum := by
      intro M
      induction M with
      | nil => simp
      | cons t ts ih => simp [Finset.sum_add_distrib, ih]
    rw [hcomm]
    clear hcomm hsum_all hann htours_cost
    induction tours with
    | nil => simp
    | cons t ts ih =>
      simp only [List.map_cons, List.sum_cons]
      have h1 := sum_annWalkCharge_le I.depot Jne I.depot t I.depot
      have htw : walkCostPoints I.depot t I.depot = tourCostPoints I.depot t := by
        cases t with
        | nil => simp [walkCostPoints_nil, tourCostPoints_nil]
        | cons p ps => rw [tourCostPoints_cons]
      rw [htw] at h1
      linarith
  -- Bound Term 2: `∑_{j ∈ Jne} 2^j ≤ 2 * 2^{j_max} ≤ opt I`.
  have hterm2 : ∑ j ∈ Jne, (2 : ℝ) ^ j ≤ opt I := by
    have hgeom := sum_zpow_two_le Jne hJne_nonempty
    set jmax := Jne.max' hJne_nonempty
    have hjmax_mem : jmax ∈ Jne := Finset.max'_mem Jne hJne_nonempty
    have hjmax_J : jmax ∈ J := (Finset.mem_filter.mp hjmax_mem).1
    have hjmax_ne : U jmax ≠ [] := (Finset.mem_filter.mp hjmax_mem).2
    cases hU : U jmax with
    | nil => exact absurd hU hjmax_ne
    | cons v0 vs =>
      have hv0_mem : v0 ∈ U jmax := hU ▸ List.mem_cons_self
      have hv0_ge : (2 : ℝ) ^ jmax ≤ I.depotDist v0 := (hUpos jmax hjmax_J v0 hv0_mem).1
      -- `v0` is visited by some tour `t ∈ OPT`, which has length `≥ 2 * I.depotDist v0`!
      have hv0_flat : v0.1 ∈ OPT.flatten :=
        hOPT_feas.covers_exact.symm.subset (List.mem_range.mpr v0.2)
      obtain ⟨t, htOPT, hv0t⟩ := List.mem_flatten.mp hv0_flat
      have ht_ge : 2 * I.depotDist v0 ≤ tourCost I t := by
        have hsub : [v0.1].Sublist t := List.singleton_sublist.mpr hv0t
        have hle := tourCostPoints_sublist_le (O := I.depot) (hsub.map I.posNat)
        rw [List.map_singleton, tourCostPoints_singleton, I.posNat_of_lt v0.2] at hle
        rw [tourCost_eq, CVRPInstance.depotDist_eq]
        exact hle
      have hopt_ge : tourCost I t ≤ opt I := by
        rw [← hOPT_cost, solCost_eq]
        exact List.single_le_sum (fun r hr => by
          obtain ⟨t', _, rfl⟩ := List.mem_map.mp hr; exact tourCost_nonneg I t')
          (tourCost I t) (List.mem_map.mpr ⟨t, htOPT, rfl⟩)
      linarith
  -- Bound Term 3: disjoint sum of `4 * dist(v) * demand(v)` ≤ `2 * opt I`.
  have hterm3 :
      ∑ j ∈ Jne, ∑ v : Fin (U j).length,
          4 * (I.subinstance (U j)).depotDist v * (I.subinstance (U j)).demand v ≤
        2 * opt I := by
    let f : Fin I.n → ℝ := fun v => 4 * I.depotDist v * I.demand v
    have hinner : ∀ j ∈ Jne,
        ∑ v : Fin (U j).length,
            4 * (I.subinstance (U j)).depotDist v * (I.subinstance (U j)).demand v =
          ∑ v ∈ (U j).toFinset, f v := by
      intro j hj
      have hjJ : j ∈ J := (Finset.mem_filter.mp hj).1
      have hnd := hUnd j hjJ
      have hterm_eq : ∀ i : Fin (U j).length,
          4 * (I.subinstance (U j)).depotDist i * (I.subinstance (U j)).demand i =
            f ((U j).get i) := fun i => by
        dsimp only [f]
        have hd : (I.subinstance (U j)).depotDist i = I.depotDist ((U j).get i) :=
          (CVRPInstance.depotDist_eq (I.subinstance (U j)) i).trans
            (CVRPInstance.depotDist_eq I ((U j).get i)).symm
        rw [hd]; rfl
      rw [Finset.sum_congr rfl fun i _ => hterm_eq i]
      have hmap : ∑ i : Fin (U j).length, f ((U j).get i) = ((U j).map f).sum := by
        rw [← List.sum_ofFn]
        congr 1
        refine List.ext_getElem (by simp) fun i hi1 hi2 => by simp
      rw [hmap, List.sum_toFinset _ hnd]
    rw [Finset.sum_congr rfl hinner]
    have hdisj : Set.PairwiseDisjoint (Jne : Set ℤ) (fun j => (U j).toFinset) := by
      intro j₁ hj₁ j₂ hj₂ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro v hv₁ hv₂
      exact hUdisj j₁ (Finset.mem_filter.mp hj₁).1 j₂ (Finset.mem_filter.mp hj₂).1 hne v
        (List.mem_toFinset.mp hv₁) (List.mem_toFinset.mp hv₂)
    rw [← Finset.sum_biUnion hdisj]
    have hsub : Jne.biUnion (fun j => (U j).toFinset) ⊆ Finset.univ := Finset.subset_univ _
    have hle_univ : ∑ v ∈ Jne.biUnion (fun j => (U j).toFinset), f v ≤ ∑ v : Fin I.n, f v :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun v _ _ => by
        dsimp [f]; have := I.depotDist_nonneg v; have := I.demand_nonneg v; positivity
    have h2opt : ∑ v : Fin I.n, f v ≤ 2 * opt I := by
      have h := sum_two_mul_dist_mul_demand_le_opt I
      have h2 : ∑ v : Fin I.n, f v = 2 * (2 * ∑ v : Fin I.n, I.depotDist v * I.demand v) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => by dsimp [f]; ring
      linarith
    exact hle_univ.trans h2opt
  linarith

end Papers.arxiv_2209_05520
