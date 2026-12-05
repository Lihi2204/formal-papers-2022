module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donald G. Ferschweiler, Ryan Blair,
   Alexander R. Klotz, "Percolation and Dissolution of Borromean Networks", arXiv:2206.13571
   (v1), https://arxiv.org/abs/2206.13571, DOI: https://doi.org/10.1103/PhysRevE.107.024304.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_13571.Defs
public import PaperLib.Probability.Percolation.BernoulliProduct

/-!
# Borromean Singlet, Triplet, and Ziff Bridge Probabilities

Formalizes Ziff's doublet-to-triplet bridge probability and the exact isolated singlet ($P_{1B}$)
and triplet ($P_{3B}$) dissolution probabilities for Borromean square-lattice networks under
$\mathbb{P}_q = \bigotimes_i \mathrm{Ber}(q)$ ($p = 1 - q$), with $\mathbb{Z}^2$-localization and
the Equation (2) repair.

## Main declarations

- Cylinders & bridge: `cylinderEvent`, `bernoulliHomMeasure_real_cylinder`,
  `ziffDoubletToTripletProb`, `ziffDoubletEvent`, `ziffDoubletTripletEvent`,
  `ziffDoubletTripletEvent_iff_borromeanAdj`, `bernoulliHomMeasure_real_ziffDoubletEvent`,
  `bernoulliHomMeasure_real_ziffDoubletTripletEvent`, `ziffDoubletToTripletProb_lt_sq`.
- Singlet ($P_{1B}$): `borromeanSingletProb`, `IsIsolatedBorromean3x3`,
  `isIsolatedBorromean3x3_iff_Z2`, `card_isolatedBorromean3x3`,
  `bernoulliHomMeasure_real_isolatedBorromean3x3` ($34$ of $2^8$ configurations).
- Triplet ($P_{3B}$): `borromeanTripletSingleProb`, `borromeanTripletProb`,
  `borromeanTripletProbPrinted`, `centralLTriplet0`–`centralLTriplet3`, `centralLTriplet0_def`,
  `centralLTriplet1_eq`–`centralLTriplet3_eq`, `rot4Equiv`, `IsIsolatedBorromeanLTriplet`,
  `isIsolatedBorromeanLTriplet_iff_reachable`,
  `borromeanL0_triangle_partners_subset_4x4`, `isIsolatedBorromeanLTriplet_L0_iff_Z2`,
  `card_isolatedBorromeanLTriplet_L0`, `bernoulliHomMeasure_real_isolatedBorromeanLTriplet_L0`,
  `bernoulliHomMeasure_real_isolatedBorromeanLTriplet_union`,
  `borromeanTripletProb_printed_ne_exact`, `borromeanTripletProb_sub_printed`,
  `borromeanTripletProb_printed_lt_exact`, `borromeanTripletProb_printed_ne_measure_half`.

## Source & Formalization notes

- `main.tex` (`arXiv:2206.13571v1`), §III.A (line 183) and §III.C
  (lines 203–217, Eqs. (1)–(2)). Eq. (2) prints coefficient $24$ on $p^{10} q^6$ instead of $34$
  (sum $90$ vs. $100$ at $p = q = 1/2$); refuted in `borromeanTripletProb_printed_ne_exact`,
  `borromeanTripletProb_printed_lt_exact`, and `borromeanTripletProb_printed_ne_measure_half`.
-/

public section

namespace Papers.arxiv_2206_13571

open Combinatorics.Grid ProbabilityTheory SimpleGraph

/-! ### Finite Bernoulli cylinder and lattice-triangle helpers -/

section FiniteBernoulliHelpers

/-- Finite cylinder event requiring all sites in `S₁` occupied and all sites in `S₀` vacant. -/
def cylinderEvent {ι : Type*} (S₁ S₀ : Finset ι) : Set (ι → Bool) :=
  {ω | (∀ i ∈ S₁, ω i = true) ∧ (∀ i ∈ S₀, ω i = false)}
/-- Definitional expansion of `cylinderEvent`. -/
theorem cylinderEvent_def {ι : Type*} (S₁ S₀ : Finset ι) :
    cylinderEvent S₁ S₀ =
      {ω : ι → Bool | (∀ i ∈ S₁, ω i = true) ∧ (∀ i ∈ S₀, ω i = false)} := by
  unfold cylinderEvent; rfl
/-- Membership characterization for `cylinderEvent`. -/
theorem mem_cylinderEvent_iff {ι : Type*} {S₁ S₀ : Finset ι} {ω : ι → Bool} :
    ω ∈ cylinderEvent S₁ S₀ ↔ (∀ i ∈ S₁, ω i = true) ∧ (∀ i ∈ S₀, ω i = false) := Iff.rfl

/-- Product probability of a disjoint finite cylinder event under `bernoulliHomMeasure`. -/
theorem bernoulliHomMeasure_real_cylinder {ι : Type*} (q : unitInterval)
    {S₁ S₀ : Finset ι} (hdisj : Disjoint S₁ S₀) :
    (bernoulliHomMeasure ι q).real (cylinderEvent S₁ S₀) =
      (q : ℝ) ^ S₁.card * (1 - (q : ℝ)) ^ S₀.card := by
  classical
  let S : Set ι := ↑(S₁ ∪ S₀)
  let z₁ : S → Bool := fun i ↦ decide (i.1 ∈ S₁)
  have hpre : cylinderEvent S₁ S₀ =
      (splitSetMeasurableEquiv S) ⁻¹' (({z₁} : Set (S → Bool)) ×ˢ Set.univ) := by
    ext ω; simp only [mem_cylinderEvent_iff, Set.mem_preimage, splitSetMeasurableEquiv_apply,
      Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ, and_true, funext_iff,
      Set.domRestrict_apply, Subtype.forall, S, Finset.mem_coe, Finset.mem_union, z₁]
    exact ⟨fun ⟨h1, h0⟩ i hi ↦ hi.elim (fun hi1 ↦ by simp [h1 i hi1, hi1])
        (fun hi0 ↦ by simp [h0 i hi0, Finset.disjoint_right.mp hdisj hi0]),
      fun h ↦ ⟨fun i hi1 ↦ by simpa [hi1] using h i (Or.inl hi1),
        fun i hi0 ↦ by simpa [Finset.disjoint_right.mp hdisj hi0] using h i (Or.inr hi0)⟩⟩
  have hprod : (∏ i : S, if z₁ i then (q : ℝ) else 1 - (q : ℝ)) =
      ∏ x ∈ S₁ ∪ S₀, if decide (x ∈ S₁) then (q : ℝ) else 1 - (q : ℝ) :=
    Finset.prod_coe_sort (S₁ ∪ S₀) fun x ↦ if decide (x ∈ S₁) then (q : ℝ) else 1 - (q : ℝ)
  have h1 : (∏ x ∈ S₁, if decide (x ∈ S₁) then (q : ℝ) else 1 - (q : ℝ)) = (q : ℝ) ^ S₁.card :=
    (Finset.prod_congr rfl fun x hx ↦ by simp [hx]).trans (Finset.prod_const _)
  have h0 : (∏ x ∈ S₀, if decide (x ∈ S₁) then (q : ℝ) else 1 - (q : ℝ)) =
      (1 - (q : ℝ)) ^ S₀.card :=
    (Finset.prod_congr rfl fun x hx ↦ by simp [Finset.disjoint_right.mp hdisj hx]).trans
      (Finset.prod_const _)
  rw [bernoulliHomMeasure_def, hpre,
    (measurePreserving_splitSetMeasurableEquiv (fun _ : ι ↦ q) S).measureReal_preimage
      ((measurableSet_singleton z₁).prod MeasurableSet.univ).nullMeasurableSet,
    MeasureTheory.measureReal_prod_prod, MeasureTheory.probReal_univ, mul_one,
    bernoulliProdMeasure_real_singleton, hprod, Finset.prod_union hdisj, h1, h0]

private lemma cylinderEvent_disjoint_of_conflict {ι : Type*}
    {S₁ S₀ T₁ T₀ : Finset ι} (h : ¬ Disjoint S₁ T₀ ∨ ¬ Disjoint S₀ T₁) :
    Disjoint (cylinderEvent S₁ S₀) (cylinderEvent T₁ T₀) := by
  rw [Set.disjoint_left]; intro ω hS hT
  rcases h with hc | hc
  · obtain ⟨u, hu1, hu0⟩ := Finset.not_disjoint_iff.mp hc
    exact Bool.false_ne_true ((hT.2 u hu0).symm.trans (hS.1 u hu1))
  · obtain ⟨u, hu0, hu1⟩ := Finset.not_disjoint_iff.mp hc
    exact Bool.false_ne_true ((hS.2 u hu0).symm.trans (hT.1 u hu1))

private lemma measureReal_iUnion_cylinderEvent {ι : Type*} [Finite ι] {k : ℕ} (q : unitInterval)
    (cyl : Fin k → Finset ι × Finset ι)
    (hconf : ∀ i j : Fin k, i ≠ j → ¬ Disjoint (cyl i).1 (cyl j).2 ∨ ¬ Disjoint (cyl i).2 (cyl j).1)
    (hdisj : ∀ i : Fin k, Disjoint (cyl i).1 (cyl i).2) :
    (bernoulliHomMeasure ι q).real (⋃ i : Fin k, cylinderEvent (cyl i).1 (cyl i).2) =
      ∑ i : Fin k, (q : ℝ) ^ (cyl i).1.card * (1 - (q : ℝ)) ^ (cyl i).2.card := by
  rw [MeasureTheory.measureReal_iUnion_fintype
    (fun i j hij ↦ cylinderEvent_disjoint_of_conflict (hconf i j hij))
    (fun _ ↦ Set.Countable.measurableSet (Set.to_countable _))]
  simp_rw [fun i ↦ bernoulliHomMeasure_real_cylinder q (hdisj i)]

private lemma card_filter_eq_of_measureReal_half {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : (ι → Bool) → Prop} [DecidablePred P] {d n : ℕ} (hd : Fintype.card ι = d)
    (hm : (bernoulliHomMeasure ι ⟨1 / 2, by norm_num⟩).real {ω | P ω} =
      (n : ℝ) * (1 / 2 : ℝ) ^ d) :
    (Finset.univ.filter P).card = n := by
  let qHalf : unitInterval := ⟨1 / 2, by norm_num⟩
  have hset : ({ω : ι → Bool | P ω} : Set (ι → Bool)) = (Finset.univ.filter P : Finset _) := by
    ext ω; simp
  rw [bernoulliHomMeasure_def, hset, bernoulliProdMeasure_real_apply_finset] at hm
  have hterm : ∀ ω : ι → Bool,
      (∏ i : ι, (qHalf : ℝ) ^ (ω i).toNat * (1 - (qHalf : ℝ)) ^ (1 - (ω i).toNat)) =
        (1 / 2 : ℝ) ^ d := fun ω ↦ by
    have hfac : ∀ i : ι, (qHalf : ℝ) ^ (ω i).toNat * (1 - (qHalf : ℝ)) ^ (1 - (ω i).toNat) =
        1 / 2 := fun i ↦ by cases ω i <;> norm_num [qHalf]
    simp_rw [hfac, Finset.prod_const, Finset.card_univ, hd]
  rw [Finset.sum_congr rfl fun ω _ ↦ hterm ω, Finset.sum_const, nsmul_eq_mul] at hm
  exact Nat.cast_injective (mul_right_cancel₀ (by positivity : (1 / 2 : ℝ) ^ d ≠ 0) hm)

private def isGridUnitRightTriangle {m n : ℕ} (a b c : Fin m × Fin n) : Prop :=
  IsUnitRightTriangle ((a.1 : ℤ), (a.2 : ℤ)) ((b.1 : ℤ), (b.2 : ℤ)) ((c.1 : ℤ), (c.2 : ℤ))
private instance instDecidableIsGridUnitRightTriangle {m n : ℕ} (a b c : Fin m × Fin n) :
    Decidable (isGridUnitRightTriangle a b c) :=
  inferInstanceAs (Decidable (IsUnitRightTriangle
    ((a.1 : ℤ), (a.2 : ℤ)) ((b.1 : ℤ), (b.2 : ℤ)) ((c.1 : ℤ), (c.2 : ℤ))))
private lemma isUnitRightTriangle_rectSiteToZ2_iff {m n : ℕ} (a b c : Fin m × Fin n) :
    IsUnitRightTriangle (rectSiteToZ2 a) (rectSiteToZ2 b) (rectSiteToZ2 c) ↔
      isGridUnitRightTriangle a b c := by simp only [rectSiteToZ2_apply, isGridUnitRightTriangle]
private lemma unitRightTriangle_offset_bounds {a b c : ℤ × ℤ} (h : IsUnitRightTriangle a b c) :
    (b.1 - a.1).natAbs ≤ 1 ∧ (b.2 - a.2).natAbs ≤ 1 ∧
      (c.1 - a.1).natAbs ≤ 1 ∧ (c.2 - a.2).natAbs ≤ 1 := by
  rw [isUnitRightTriangle_def, isRightAngleCorner_iff_coords, isRightAngleCorner_iff_coords,
    isRightAngleCorner_iff_coords] at h; omega
private lemma isRightAngleCorner_translate (t r a b : ℤ × ℤ) :
    IsRightAngleCorner (t.1 + r.1, t.2 + r.2) (t.1 + a.1, t.2 + a.2)
      (t.1 + b.1, t.2 + b.2) ↔ IsRightAngleCorner r a b := by
  simp only [isRightAngleCorner_iff_coords]; omega
private lemma isUnitRightTriangle_translate (t a b c : ℤ × ℤ) :
    IsUnitRightTriangle (t.1 + a.1, t.2 + a.2) (t.1 + b.1, t.2 + b.2)
      (t.1 + c.1, t.2 + c.2) ↔ IsUnitRightTriangle a b c := by
  simp only [isUnitRightTriangle_def, isRightAngleCorner_translate]

end FiniteBernoulliHelpers

/-! ### Ziff's doublet-to-triplet probability -/

section ZiffDoubletToTriplet

/-- Ziff's probability $q^2 (1 - (1 - q)^4)$ that two adjacent square-lattice sites are occupied
and accompanied by at least one of the four sites forming a unit-leg right triangle with them. -/
def ziffDoubletToTripletProb (q : ℝ) : ℝ := q ^ 2 * (1 - (1 - q) ^ 4)
/-- Definitional expansion of `ziffDoubletToTripletProb`. -/
theorem ziffDoubletToTripletProb_def (q : ℝ) :
    ziffDoubletToTripletProb q = q ^ 2 * (1 - (1 - q) ^ 4) := by
  unfold ziffDoubletToTripletProb; rfl

/-- Event on $\mathrm{Fin}\,2 \times \mathrm{Fin}\,3 \to \mathrm{Bool}$ that the central horizontal
doublet $\{(0, 1), (1, 1)\}$ is occupied. -/
def ziffDoubletEvent : Set (Fin 2 × Fin 3 → Bool) :=
  {ω | ω (0, 1) = true ∧ ω (1, 1) = true}
/-- Definitional expansion of `ziffDoubletEvent`. -/
theorem ziffDoubletEvent_def :
    ziffDoubletEvent = {ω : Fin 2 × Fin 3 → Bool | ω (0, 1) = true ∧ ω (1, 1) = true} := by
  unfold ziffDoubletEvent; rfl

/-- Event on $\mathrm{Fin}\,2 \times \mathrm{Fin}\,3 \to \mathrm{Bool}$ that the central doublet
$\{(0, 1), (1, 1)\}$ is occupied and at least one of the four surrounding sites
$(0, 0), (1, 0), (0, 2), (1, 2)$ is also occupied. -/
def ziffDoubletTripletEvent : Set (Fin 2 × Fin 3 → Bool) :=
  {ω | ω (0, 1) = true ∧ ω (1, 1) = true ∧
    (ω (0, 0) = true ∨ ω (1, 0) = true ∨ ω (0, 2) = true ∨ ω (1, 2) = true)}
/-- Definitional expansion of `ziffDoubletTripletEvent`. -/
theorem ziffDoubletTripletEvent_def :
    ziffDoubletTripletEvent =
      {ω : Fin 2 × Fin 3 → Bool | ω (0, 1) = true ∧ ω (1, 1) = true ∧
        (ω (0, 0) = true ∨ ω (1, 0) = true ∨ ω (0, 2) = true ∨ ω (1, 2) = true)} := by
  unfold ziffDoubletTripletEvent; rfl

/-- On $\mathrm{Fin}\,2 \times \mathrm{Fin}\,3$, `ziffDoubletTripletEvent` holds if and only if
$(0, 1)$ and $(1, 1)$ are occupied and directly adjacent in `borromeanRectGraph ω`. -/
theorem ziffDoubletTripletEvent_iff_borromeanAdj (ω : Fin 2 × Fin 3 → Bool) :
    ω ∈ ziffDoubletTripletEvent ↔
      ∃ (h0 : ω (0, 1) = true) (h1 : ω (1, 1) = true),
        (borromeanRectGraph ω).Adj ⟨(0, 1), h0⟩ ⟨(1, 1), h1⟩ := by
  simp only [ziffDoubletTripletEvent_def, Set.mem_ofPred_eq, borromeanRectGraph_adj,
    isUnitRightTriangle_rectSiteToZ2_iff]
  refine ⟨fun ⟨h0, h1, h⟩ ↦ ?_, fun ⟨h0, h1, w, hw, htri⟩ ↦ ⟨h0, h1, ?_⟩⟩
  · rcases h with h | h | h | h
    · exact ⟨h0, h1, (0, 0), h, by decide⟩
    · exact ⟨h0, h1, (1, 0), h, by decide⟩
    · exact ⟨h0, h1, (0, 2), h, by decide⟩
    · exact ⟨h0, h1, (1, 2), h, by decide⟩
  · fin_cases w <;> simp_all [
      (by decide : ¬ isGridUnitRightTriangle ((0 : Fin 2), (1 : Fin 3)) (1, 1) (0, 1)),
      (by decide : ¬ isGridUnitRightTriangle ((0 : Fin 2), (1 : Fin 3)) (1, 1) (1, 1))]

/-- Under $\mathbb{P}_q$ on $\mathrm{Fin}\,2 \times \mathrm{Fin}\,3$, the doublet event
`ziffDoubletEvent` has probability $q^2$. -/
theorem bernoulliHomMeasure_real_ziffDoubletEvent (q : unitInterval) :
    (bernoulliHomMeasure (Fin 2 × Fin 3) q).real ziffDoubletEvent = (q : ℝ) ^ 2 := by
  have heq : ziffDoubletEvent = cylinderEvent ({(0, 1), (1, 1)} : Finset (Fin 2 × Fin 3)) ∅ := by
    ext ω; simp [ziffDoubletEvent_def, mem_cylinderEvent_iff]
  rw [heq, bernoulliHomMeasure_real_cylinder q (by decide)]; simp

/-- Under $\mathbb{P}_q$ on $\mathrm{Fin}\,2 \times \mathrm{Fin}\,3$, the doublet-to-triplet event
`ziffDoubletTripletEvent` has probability $q^2 (1 - (1 - q)^4)$. -/
theorem bernoulliHomMeasure_real_ziffDoubletTripletEvent (q : unitInterval) :
    (bernoulliHomMeasure (Fin 2 × Fin 3) q).real ziffDoubletTripletEvent =
      ziffDoubletToTripletProb (q : ℝ) := by
  let S₁ : Finset (Fin 2 × Fin 3) := {(0, 1), (1, 1)}
  let S₀ : Finset (Fin 2 × Fin 3) := {(0, 0), (1, 0), (0, 2), (1, 2)}
  have hpart : ziffDoubletEvent = ziffDoubletTripletEvent ∪ cylinderEvent S₁ S₀ := by
    ext ω; simp only [ziffDoubletEvent_def, ziffDoubletTripletEvent_def, mem_cylinderEvent_iff,
      Set.mem_ofPred_eq, Set.mem_union, S₁, S₀, Finset.mem_insert, Finset.mem_singleton,
      forall_eq_or_imp, forall_eq]
    cases ω (0, 0) <;> cases ω (1, 0) <;> cases ω (0, 2) <;> cases ω (1, 2) <;> simp
  have hdisj : Disjoint ziffDoubletTripletEvent (cylinderEvent S₁ S₀) :=
    Set.disjoint_left.mpr fun ω htri hcyl ↦ by
      simp only [ziffDoubletTripletEvent_def, mem_cylinderEvent_iff, Set.mem_ofPred_eq, S₀,
        Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at htri hcyl
      rcases htri with ⟨_, _, h | h | h | h⟩ <;> simp_all
  have hunion := congrArg (bernoulliHomMeasure (Fin 2 × Fin 3) q).real hpart
  rw [MeasureTheory.measureReal_union hdisj (Set.Countable.measurableSet (Set.to_countable _)),
    bernoulliHomMeasure_real_ziffDoubletEvent, bernoulliHomMeasure_real_cylinder q (by decide),
    show S₁.card = 2 by decide, show S₀.card = 4 by decide] at hunion
  rw [ziffDoubletToTripletProb_def]; linarith

/-- For every non-degenerate occupation probability $0 < q < 1$, Ziff's doublet-to-triplet
probability $q^2 (1 - (1 - q)^4)$ is strictly smaller than the Hopf doublet probability $q^2$. -/
theorem ziffDoubletToTripletProb_lt_sq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ziffDoubletToTripletProb q < q ^ 2 := by
  rw [ziffDoubletToTripletProb_def]
  have hqsq : 0 < q ^ 2 := sq_pos_of_pos hq0
  have hp4 : 0 < (1 - q) ^ 4 := pow_pos (sub_pos.mpr hq1) 4
  nlinarith

end ZiffDoubletToTriplet

/-! ### Borromean isolated singlet probability $P_{1B}$ -/

section BorromeanSinglet

/-- Isolated Borromean singlet probability polynomial
$P_{1B}(p, q) = p^4 q^5 + 8 p^5 q^4 + 16 p^6 q^3 + 8 p^7 q^2 + p^8 q$. -/
def borromeanSingletProb (p q : ℝ) : ℝ :=
  p ^ 4 * q ^ 5 + 8 * p ^ 5 * q ^ 4 + 16 * p ^ 6 * q ^ 3 + 8 * p ^ 7 * q ^ 2 + p ^ 8 * q
/-- Definitional expansion of `borromeanSingletProb`. -/
theorem borromeanSingletProb_def (p q : ℝ) :
    borromeanSingletProb p q =
      p ^ 4 * q ^ 5 + 8 * p ^ 5 * q ^ 4 + 16 * p ^ 6 * q ^ 3 + 8 * p ^ 7 * q ^ 2 + p ^ 8 * q := by
  unfold borromeanSingletProb; rfl

/-- Predicate on $\mathrm{Fin}\,3 \times \mathrm{Fin}\,3 \to \mathrm{Bool}$ asserting that the
central site $(1, 1)$ is occupied and has no neighbors in `borromeanRectGraph ω`. -/
def IsIsolatedBorromean3x3 (ω : Fin 3 × Fin 3 → Bool) : Prop :=
  ∃ h : ω (1, 1) = true, ∀ v : RectOccupiedSite ω, ¬ (borromeanRectGraph ω).Adj ⟨(1, 1), h⟩ v
/-- Definitional expansion of `IsIsolatedBorromean3x3`. -/
theorem isIsolatedBorromean3x3_def (ω : Fin 3 × Fin 3 → Bool) :
    IsIsolatedBorromean3x3 ω ↔
      ∃ h : ω (1, 1) = true,
        ∀ v : RectOccupiedSite ω, ¬ (borromeanRectGraph ω).Adj ⟨(1, 1), h⟩ v := Iff.rfl
/-- Decidability of `IsIsolatedBorromean3x3`. -/
instance instDecidablePredIsIsolatedBorromean3x3 : DecidablePred IsIsolatedBorromean3x3 :=
  fun ω ↦ inferInstanceAs (Decidable (∃ h : ω (1, 1) = true,
    ∀ v : RectOccupiedSite ω, ¬ (borromeanRectGraph ω).Adj ⟨(1, 1), h⟩ v))

/-- Localization equivalence on $\mathbb{Z} \times \mathbb{Z}$ for isolated Borromean singlets. -/
theorem isIsolatedBorromean3x3_iff_Z2 (ω : ℤ × ℤ → Bool) (v : ℤ × ℤ) :
    (∃ h : ω v = true, ∀ w : OccupiedSite ω, ¬ (borromeanGraphZ2 ω).Adj ⟨v, h⟩ w) ↔
      IsIsolatedBorromean3x3
        (fun u : Fin 3 × Fin 3 ↦ ω (v.1 + (u.1 : ℤ) - 1, v.2 + (u.2 : ℤ) - 1)) := by
  have hshift : ∀ u : Fin 3 × Fin 3, (v.1 - 1 + (rectSiteToZ2 u).1,
      v.2 - 1 + (rectSiteToZ2 u).2) = (v.1 + (u.1 : ℤ) - 1, v.2 + (u.2 : ℤ) - 1) := fun u ↦ by
    simp [rectSiteToZ2_apply]; omega
  have h11 : (v.1 - 1 + (rectSiteToZ2 ((1 : Fin 3), (1 : Fin 3))).1,
      v.2 - 1 + (rectSiteToZ2 ((1 : Fin 3), (1 : Fin 3))).2) = v := by simp [rectSiteToZ2_apply]
  rw [isIsolatedBorromean3x3_def]
  refine ⟨fun ⟨hv, hadj⟩ ↦ ⟨by simpa using hv, fun w hw ↦ ?_⟩,
    fun ⟨hv', hadj⟩ ↦ ⟨by simpa using hv', fun w hw ↦ ?_⟩⟩
  · rcases borromeanRectGraph_adj.mp hw with ⟨z, hz, htri⟩
    have htri0 := (isUnitRightTriangle_translate (v.1 - 1, v.2 - 1)
      (rectSiteToZ2 ((1 : Fin 3), (1 : Fin 3))) (rectSiteToZ2 w.1) (rectSiteToZ2 z)).mpr htri
    rw [h11, hshift w.1, hshift z] at htri0
    exact hadj ⟨(v.1 + (w.1.1 : ℤ) - 1, v.2 + (w.1.2 : ℤ) - 1), w.2⟩
      (borromeanGraphZ2_adj.mpr ⟨_, hz, htri0⟩)
  · rcases borromeanGraphZ2_adj.mp hw with ⟨z, hz, htri⟩
    dsimp only at htri; have hb := unitRightTriangle_offset_bounds htri
    let w' : Fin 3 × Fin 3 :=
      (⟨(w.1.1 - v.1 + 1).toNat, by omega⟩, ⟨(w.1.2 - v.2 + 1).toNat, by omega⟩)
    let z' : Fin 3 × Fin 3 := (⟨(z.1 - v.1 + 1).toNat, by omega⟩, ⟨(z.2 - v.2 + 1).toNat, by omega⟩)
    have hw_eq : (v.1 + (w'.1 : ℤ) - 1, v.2 + (w'.2 : ℤ) - 1) = w.1 := by
      ext <;> dsimp [w'] <;> omega
    have hz_eq : (v.1 + (z'.1 : ℤ) - 1, v.2 + (z'.2 : ℤ) - 1) = z := by ext <;> dsimp [z'] <;> omega
    exact hadj ⟨w', by change ω _ = true; rw [hw_eq]; exact w.2⟩ (borromeanRectGraph_adj.mpr ⟨z',
      by rw [hz_eq]; exact hz, (isUnitRightTriangle_translate (v.1 - 1, v.2 - 1)
        (rectSiteToZ2 ((1 : Fin 3), (1 : Fin 3))) (rectSiteToZ2 w') (rectSiteToZ2 z')).mp
        (by rw [h11, hshift w', hshift z', hw_eq, hz_eq]; exact htri)⟩)

private lemma grid3_tri_covered (y z : Fin 3 × Fin 3)
    (htri : isGridUnitRightTriangle (1, 1) y z) :
    (y = (0, 1) ∧ z ∈ ({(1, 0), (1, 2), (0, 0), (0, 2)} : Finset (Fin 3 × Fin 3))) ∨
    (y = (2, 1) ∧ z ∈ ({(1, 0), (1, 2), (2, 0), (2, 2)} : Finset (Fin 3 × Fin 3))) ∨
    (y = (1, 0) ∧ z ∈ ({(0, 1), (2, 1), (0, 0), (2, 0)} : Finset (Fin 3 × Fin 3))) ∨
    (y = (1, 2) ∧ z ∈ ({(0, 1), (2, 1), (0, 2), (2, 2)} : Finset (Fin 3 × Fin 3))) ∨
    (z = (0, 1) ∧ (y = (0, 0) ∨ y = (0, 2))) ∨ (z = (2, 1) ∧ (y = (2, 0) ∨ y = (2, 2))) ∨
    (z = (1, 0) ∧ (y = (0, 0) ∨ y = (2, 0))) ∨ (z = (1, 2) ∧ (y = (0, 2) ∨ y = (2, 2))) := by
  rcases y with ⟨y1, y2⟩; rcases z with ⟨z1, z2⟩
  simp only [isGridUnitRightTriangle, isUnitRightTriangle_def,
    isRightAngleCorner_iff_coords] at htri
  fin_cases y1 <;> fin_cases y2 <;> fin_cases z1 <;> fin_cases z2 <;> simp_all

private lemma isIsolatedBorromean3x3_iff_formula (ω : Fin 3 × Fin 3 → Bool) :
    IsIsolatedBorromean3x3 ω ↔
      ω (1, 1) = true ∧
        (ω (0, 1) = true → ∀ z ∈ ({(1, 0), (1, 2), (0, 0), (0, 2)} : Finset _), ω z = false) ∧
        (ω (2, 1) = true → ∀ z ∈ ({(1, 0), (1, 2), (2, 0), (2, 2)} : Finset _), ω z = false) ∧
        (ω (1, 0) = true → ∀ z ∈ ({(0, 1), (2, 1), (0, 0), (2, 0)} : Finset _), ω z = false) ∧
        (ω (1, 2) = true → ∀ z ∈ ({(0, 1), (2, 1), (0, 2), (2, 2)} : Finset _), ω z = false) := by
  simp only [isIsolatedBorromean3x3_def, borromeanRectGraph_adj,
    isUnitRightTriangle_rectSiteToZ2_iff]
  refine ⟨fun ⟨h11, hadj⟩ ↦ ?_, fun ⟨h11, hN, hS, hW, hE⟩ ↦ ⟨h11, fun v ⟨z, hz, htri⟩ ↦ ?_⟩⟩
  · have hno : ∀ {y z : Fin 3 × Fin 3},
        isGridUnitRightTriangle (1, 1) y z → ω y = true → ω z = false := fun htri hy ↦ by
      by_contra hz; exact hadj ⟨_, hy⟩ ⟨_, Bool.eq_true_of_not_eq_false hz, htri⟩
    refine ⟨h11, fun h z hz ↦ ?_, fun h z hz ↦ ?_, fun h z hz ↦ ?_, fun h z hz ↦ ?_⟩ <;>
      fin_cases z <;> simp at hz <;> exact hno (by decide) h
  · rcases grid3_tri_covered v.1 z htri with ⟨hv, h⟩ | ⟨hv, h⟩ | ⟨hv, h⟩ | ⟨hv, h⟩ |
      ⟨rfl, hv⟩ | ⟨rfl, hv⟩ | ⟨rfl, hv⟩ | ⟨rfl, hv⟩
    · have := hN (hv ▸ v.2) z h; simp_all
    · have := hS (hv ▸ v.2) z h; simp_all
    · have := hW (hv ▸ v.2) z h; simp_all
    · have := hE (hv ▸ v.2) z h; simp_all
    · rcases hv with hv | hv <;> exact absurd v.2 (by simp [hN hz v.1 (by simp [hv])])
    · rcases hv with hv | hv <;> exact absurd v.2 (by simp [hS hz v.1 (by simp [hv])])
    · rcases hv with hv | hv <;> exact absurd v.2 (by simp [hW hz v.1 (by simp [hv])])
    · rcases hv with hv | hv <;> exact absurd v.2 (by simp [hE hz v.1 (by simp [hv])])

private def singletCyl : Fin 7 → Finset (Fin 3 × Fin 3) × Finset (Fin 3 × Fin 3)
  | 0 => ({(1, 1)}, {(0, 1), (1, 2), (2, 1), (1, 0)})
  | 1 => ({(1, 1), (0, 1)}, {(1, 2), (2, 1), (1, 0), (0, 0), (0, 2)})
  | 2 => ({(1, 1), (1, 2)}, {(0, 1), (2, 1), (1, 0), (0, 2), (2, 2)})
  | 3 => ({(1, 1), (2, 1)}, {(0, 1), (1, 2), (1, 0), (2, 0), (2, 2)})
  | 4 => ({(1, 1), (1, 0)}, {(0, 1), (1, 2), (2, 1), (0, 0), (2, 0)})
  | 5 => ({(1, 1), (0, 1), (2, 1)}, {(1, 2), (1, 0), (0, 0), (0, 2), (2, 0), (2, 2)})
  | 6 => ({(1, 1), (1, 2), (1, 0)}, {(0, 1), (2, 1), (0, 0), (0, 2), (2, 0), (2, 2)})

private lemma isolatedBorromean3x3_eq_iUnion :
    {ω : Fin 3 × Fin 3 → Bool | IsIsolatedBorromean3x3 ω} =
      ⋃ i : Fin 7, cylinderEvent (singletCyl i).1 (singletCyl i).2 := by
  ext ω; simp only [Set.mem_ofPred_eq, isIsolatedBorromean3x3_iff_formula, Set.mem_iUnion,
    mem_cylinderEvent_iff, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
  refine ⟨fun ⟨h11, hN, hS, hW, hE⟩ ↦ ?_,
    fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp [singletCyl] at hi <;> simp [hi]⟩
  cases h01 : ω (0, 1) <;> cases h21 : ω (2, 1) <;> cases h10 : ω (1, 0) <;>
    cases h12 : ω (1, 2) <;> first
    | (refine ⟨0, ?_⟩; simp [singletCyl, *]; done)
    | (refine ⟨2, ?_⟩; have := hE h12; simp [singletCyl, *]; done)
    | (refine ⟨4, ?_⟩; have := hW h10; simp [singletCyl, *]; done)
    | (refine ⟨6, ?_⟩; have := hW h10; have := hE h12; simp [singletCyl, *]; done)
    | (refine ⟨3, ?_⟩; have := hS h21; simp [singletCyl, *]; done)
    | (refine ⟨1, ?_⟩; have := hN h01; simp [singletCyl, *]; done)
    | (refine ⟨5, ?_⟩; have := hN h01; have := hS h21; simp [singletCyl, *]; done)
    | (have := hE h12; simp_all)
    | (have := hW h10; simp_all)

/-- Under $\mathbb{P}_q$ on $\mathrm{Fin}\,3 \times \mathrm{Fin}\,3$, the probability that the
central site $(1, 1)$ is an isolated Borromean singlet equals $P_{1B}(1 - q, q)$. -/
theorem bernoulliHomMeasure_real_isolatedBorromean3x3 (q : unitInterval) :
    (bernoulliHomMeasure (Fin 3 × Fin 3) q).real {ω | IsIsolatedBorromean3x3 ω} =
      borromeanSingletProb (1 - (q : ℝ)) (q : ℝ) := by
  have hc1 : ∀ i : Fin 7, (singletCyl i).1.card = ![1, 2, 2, 2, 2, 3, 3] i := by decide
  have hc2 : ∀ i : Fin 7, (singletCyl i).2.card = ![4, 5, 5, 5, 5, 6, 6] i := by decide
  rw [isolatedBorromean3x3_eq_iUnion,
    measureReal_iUnion_cylinderEvent q singletCyl (by decide) (by decide),
    show (Finset.univ : Finset (Fin 7)) = {0, 1, 2, 3, 4, 5, 6} by decide]
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.isValue, Fin.reduceEq, or_self,
    not_false_eq_true, Finset.sum_insert, Finset.sum_singleton, hc1, hc2,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, borromeanSingletProb_def]
  ring

/-- Exactly $34$ of the $2^8 = 256$ surrounding configurations on
$\mathrm{Fin}\,3 \times \mathrm{Fin}\,3$ with central site $(1, 1)$ occupied leave $(1, 1)$
isolated in `borromeanRectGraph`. -/
theorem card_isolatedBorromean3x3 :
    (Finset.univ.filter IsIsolatedBorromean3x3).card = 34 := by
  refine card_filter_eq_of_measureReal_half (by decide : Fintype.card (Fin 3 × Fin 3) = 9) ?_
  rw [bernoulliHomMeasure_real_isolatedBorromean3x3 ⟨1 / 2, by norm_num⟩, borromeanSingletProb_def]
  norm_num

end BorromeanSinglet

/-! ### Borromean isolated triplet probability $P_{3B}$ and Equation (2) repair -/

section BorromeanTriplet

/-- Single-orientation isolated Borromean triplet probability polynomial
$p^7 q^9 + 8 p^8 q^8 + 24 p^9 q^7 + 34 p^{10} q^6 + 24 p^{11} q^5 + 8 p^{12} q^4 + p^{13} q^3$. -/
def borromeanTripletSingleProb (p q : ℝ) : ℝ :=
  p ^ 7 * q ^ 9 + 8 * p ^ 8 * q ^ 8 + 24 * p ^ 9 * q ^ 7 + 34 * p ^ 10 * q ^ 6 +
    24 * p ^ 11 * q ^ 5 + 8 * p ^ 12 * q ^ 4 + p ^ 13 * q ^ 3
/-- Definitional expansion of `borromeanTripletSingleProb`. -/
theorem borromeanTripletSingleProb_def (p q : ℝ) :
    borromeanTripletSingleProb p q =
      p ^ 7 * q ^ 9 + 8 * p ^ 8 * q ^ 8 + 24 * p ^ 9 * q ^ 7 + 34 * p ^ 10 * q ^ 6 +
        24 * p ^ 11 * q ^ 5 + 8 * p ^ 12 * q ^ 4 + p ^ 13 * q ^ 3 := by
  unfold borromeanTripletSingleProb; rfl

/-- Total isolated Borromean L-triplet probability across all four central orientations
$P_{3B}(p, q) = 4 (p^7 q^9 + 8 p^8 q^8 + 24 p^9 q^7 + 34 p^{10} q^6 +
24 p^{11} q^5 + 8 p^{12} q^4 + p^{13} q^3)$. -/
def borromeanTripletProb (p q : ℝ) : ℝ := 4 * borromeanTripletSingleProb p q
/-- Definitional expansion of `borromeanTripletProb`. -/
theorem borromeanTripletProb_def (p q : ℝ) :
    borromeanTripletProb p q = 4 * borromeanTripletSingleProb p q := by
  unfold borromeanTripletProb; rfl

/-- The printed isolated triplet polynomial from the source manuscript, which has coefficient
$24$ rather than $34$ on the $p^{10} q^6$ term. -/
def borromeanTripletProbPrinted (p q : ℝ) : ℝ :=
  4 * (p ^ 7 * q ^ 9 + 8 * p ^ 8 * q ^ 8 + 24 * p ^ 9 * q ^ 7 + 24 * p ^ 10 * q ^ 6 +
    24 * p ^ 11 * q ^ 5 + 8 * p ^ 12 * q ^ 4 + p ^ 13 * q ^ 3)
/-- Definitional expansion of `borromeanTripletProbPrinted`. -/
theorem borromeanTripletProbPrinted_def (p q : ℝ) :
    borromeanTripletProbPrinted p q =
      4 * (p ^ 7 * q ^ 9 + 8 * p ^ 8 * q ^ 8 + 24 * p ^ 9 * q ^ 7 + 24 * p ^ 10 * q ^ 6 +
        24 * p ^ 11 * q ^ 5 + 8 * p ^ 12 * q ^ 4 + p ^ 13 * q ^ 3) := by
  unfold borromeanTripletProbPrinted; rfl

/-- Canonical central L-shaped triplet $L_0 = \{(1, 1), (2, 1), (1, 2)\}$ on
$\mathrm{Fin}\,4 \times \mathrm{Fin}\,4$ with right-angle apex at $(1, 1)$. -/
def centralLTriplet0 : Finset (Fin 4 × Fin 4) := {(1, 1), (2, 1), (1, 2)}

/-- Quarter-turn clockwise grid symmetry $(i, j) \mapsto (j, 3 - i)$ on
$\mathrm{Fin}\,4 \times \mathrm{Fin}\,4$. -/
def rot4Equiv : (Fin 4 × Fin 4) ≃ (Fin 4 × Fin 4) where
  toFun u := (u.2, Fin.rev u.1)
  invFun u := (Fin.rev u.2, u.1)
  left_inv u := by ext <;> simp
  right_inv u := by ext <;> simp

/-- Second central L-shaped triplet $L_1 = \{(1, 2), (1, 1), (2, 2)\}$. -/
def centralLTriplet1 : Finset (Fin 4 × Fin 4) := centralLTriplet0.map rot4Equiv.toEmbedding
/-- Third central L-shaped triplet $L_2 = \{(2, 2), (1, 2), (2, 1)\}$. -/
def centralLTriplet2 : Finset (Fin 4 × Fin 4) := centralLTriplet1.map rot4Equiv.toEmbedding
/-- Fourth central L-shaped triplet $L_3 = \{(2, 1), (2, 2), (1, 1)\}$. -/
def centralLTriplet3 : Finset (Fin 4 × Fin 4) := centralLTriplet2.map rot4Equiv.toEmbedding

/-- Definitional expansion of `centralLTriplet0`. -/
theorem centralLTriplet0_def :
    centralLTriplet0 = ({(1, 1), (2, 1), (1, 2)} : Finset (Fin 4 × Fin 4)) := by
  unfold centralLTriplet0; rfl

/-- Explicit element characterization of `centralLTriplet1`. -/
theorem centralLTriplet1_eq :
    centralLTriplet1 = ({(1, 1), (1, 2), (2, 2)} : Finset (Fin 4 × Fin 4)) := by
  unfold centralLTriplet1 centralLTriplet0 rot4Equiv; decide

/-- Explicit element characterization of `centralLTriplet2`. -/
theorem centralLTriplet2_eq :
    centralLTriplet2 = ({(1, 2), (2, 1), (2, 2)} : Finset (Fin 4 × Fin 4)) := by
  unfold centralLTriplet2 centralLTriplet1 centralLTriplet0 rot4Equiv; decide

/-- Explicit element characterization of `centralLTriplet3`. -/
theorem centralLTriplet3_eq :
    centralLTriplet3 = ({(1, 1), (2, 1), (2, 2)} : Finset (Fin 4 × Fin 4)) := by
  unfold centralLTriplet3 centralLTriplet2 centralLTriplet1 centralLTriplet0 rot4Equiv; decide

/-- Predicate asserting that all sites of $L \subseteq \mathrm{Fin}\,4 \times \mathrm{Fin}\,4$ are
occupied in $\omega$ and no site in $L$ forms a unit-leg right triangle with any occupied site
outside $L$. -/
def IsIsolatedBorromeanLTriplet (L : Finset (Fin 4 × Fin 4))
    (ω : Fin 4 × Fin 4 → Bool) : Prop :=
  (∀ x ∈ L, ω x = true) ∧
    ∀ x ∈ L, ∀ y ∉ L, ω y = true → ∀ z : Fin 4 × Fin 4, ω z = true →
      ¬ IsUnitRightTriangle (rectSiteToZ2 x) (rectSiteToZ2 y) (rectSiteToZ2 z)
/-- Definitional expansion of `IsIsolatedBorromeanLTriplet`. -/
theorem isIsolatedBorromeanLTriplet_def (L : Finset (Fin 4 × Fin 4))
    (ω : Fin 4 × Fin 4 → Bool) :
    IsIsolatedBorromeanLTriplet L ω ↔
      (∀ x ∈ L, ω x = true) ∧
        ∀ x ∈ L, ∀ y ∉ L, ω y = true → ∀ z : Fin 4 × Fin 4, ω z = true →
          ¬ IsUnitRightTriangle (rectSiteToZ2 x) (rectSiteToZ2 y) (rectSiteToZ2 z) := Iff.rfl
/-- Decidability of `IsIsolatedBorromeanLTriplet`. -/
instance instDecidablePredIsIsolatedBorromeanLTriplet (L : Finset (Fin 4 × Fin 4)) :
    DecidablePred (IsIsolatedBorromeanLTriplet L) :=
  fun ω ↦ inferInstanceAs (Decidable ((∀ x ∈ L, ω x = true) ∧
    ∀ x ∈ L, ∀ y ∉ L, ω y = true → ∀ z : Fin 4 × Fin 4, ω z = true →
      ¬ IsUnitRightTriangle (rectSiteToZ2 x) (rectSiteToZ2 y) (rectSiteToZ2 z)))

/-- Connected-component characterization of `IsIsolatedBorromeanLTriplet` for $L = \{a, b, c\}$. -/
theorem isIsolatedBorromeanLTriplet_iff_reachable {L : Finset (Fin 4 × Fin 4)}
    {a b c : Fin 4 × Fin 4} (hL : L = {a, b, c})
    (htri : IsUnitRightTriangle (rectSiteToZ2 a) (rectSiteToZ2 b) (rectSiteToZ2 c))
    (ω : Fin 4 × Fin 4 → Bool) :
    IsIsolatedBorromeanLTriplet L ω ↔
      ∃ hocc : ∀ x ∈ L, ω x = true, ∀ v : RectOccupiedSite ω,
        (borromeanRectGraph ω).Reachable ⟨a, hocc a (by simp [hL])⟩ v ↔ v.1 ∈ L := by
  refine ⟨fun ⟨hocc, hclosed⟩ ↦ ⟨hocc, fun v ↦ ⟨fun ⟨w⟩ ↦ ?_, fun hvL ↦ ?_⟩⟩,
    fun ⟨hocc, hreach⟩ ↦ ⟨hocc, fun x hxL y hyL hy z hz hxyz ↦ hyL ((hreach ⟨y, hy⟩).mp
      (((hreach ⟨x, hocc x hxL⟩).mpr hxL).trans
        (borromeanRectGraph_adj.mpr ⟨z, hz, hxyz⟩).reachable))⟩⟩
  · have walk_mem : ∀ {u v : RectOccupiedSite ω},
        (borromeanRectGraph ω).Walk u v → u.1 ∈ L → v.1 ∈ L := by
      intro u v walk huL; induction walk with
      | nil => exact huL
      | @cons p q r hpq _ ihw =>
        refine ihw (by_contra fun hqL ↦ ?_)
        rcases borromeanRectGraph_adj.mp hpq with ⟨z, hz, hpqz⟩
        exact hclosed p.1 huL q.1 hqL q.2 z hz hpqz
    exact walk_mem w (by simp [hL])
  · rw [hL, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hvL
    rcases hvL with rfl | rfl | rfl
    · exact SimpleGraph.Reachable.refl _
    · exact (borromeanRectGraph_adj.mpr ⟨c, hocc c (by simp [hL]), htri⟩).reachable
    · exact (borromeanRectGraph_adj.mpr ⟨b, hocc b (by simp [hL]), htri.symm₂₃⟩).reachable

/-- Any unit-leg right triangle meeting $L_0 = \{(1, 1), (2, 1), (1, 2)\}$ lies in
$[0, 3]^2 \setminus \{(3, 3)\}$. -/
theorem borromeanL0_triangle_partners_subset_4x4 {x : Fin 4 × Fin 4}
    (hx : x ∈ centralLTriplet0) {y z : ℤ × ℤ}
    (htri : IsUnitRightTriangle (rectSiteToZ2 x) y z) :
    (0 ≤ y.1 ∧ y.1 ≤ 3 ∧ 0 ≤ y.2 ∧ y.2 ≤ 3 ∧ y ≠ (3, 3)) ∧
      (0 ≤ z.1 ∧ z.1 ≤ 3 ∧ 0 ≤ z.2 ∧ z.2 ≤ 3 ∧ z ≠ (3, 3)) := by
  have hb := unitRightTriangle_offset_bounds htri
  simp only [centralLTriplet0, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl <;>
    simp only [rectSiteToZ2_apply, Fin.val_one, Fin.val_two, Nat.cast_ofNat] at hb <;>
    exact ⟨⟨by omega, by omega, by omega, by omega, fun h ↦ by cases h; omega⟩,
      ⟨by omega, by omega, by omega, by omega, fun h ↦ by cases h; omega⟩⟩

/-- Localization equivalence on $\mathbb{Z} \times \mathbb{Z}$ for $L_0$. -/
theorem isIsolatedBorromeanLTriplet_L0_iff_Z2 (ω : ℤ × ℤ → Bool) :
    (∃ hocc : ∀ x ∈ centralLTriplet0, ω (rectSiteToZ2 x) = true,
      ∀ w : OccupiedSite ω,
        (borromeanGraphZ2 ω).Reachable
            ⟨rectSiteToZ2 (1, 1), hocc (1, 1) (by decide)⟩ w ↔
          ∃ x ∈ centralLTriplet0, rectSiteToZ2 x = w.1) ↔
      IsIsolatedBorromeanLTriplet centralLTriplet0
        (fun u : Fin 4 × Fin 4 ↦ ω (rectSiteToZ2 u)) := by
  have htri0 : IsUnitRightTriangle (rectSiteToZ2 ((1 : Fin 4), (1 : Fin 4)))
      (rectSiteToZ2 ((2 : Fin 4), (1 : Fin 4))) (rectSiteToZ2 ((1 : Fin 4), (2 : Fin 4))) :=
    (isUnitRightTriangle_rectSiteToZ2_iff _ _ _).mpr (by decide)
  have hreach_L0 : ∀ (hocc : ∀ x ∈ centralLTriplet0, ω (rectSiteToZ2 x) = true)
      {x : Fin 4 × Fin 4} (hx : x ∈ centralLTriplet0),
      (borromeanGraphZ2 ω).Reachable
        ⟨rectSiteToZ2 (1, 1), hocc (1, 1) (by decide)⟩ ⟨rectSiteToZ2 x, hocc x hx⟩ := by
    intro hocc x hxL; simp only [centralLTriplet0, Finset.mem_insert, Finset.mem_singleton] at hxL
    rcases hxL with rfl | rfl | rfl
    · exact SimpleGraph.Reachable.refl _
    · exact (borromeanGraphZ2_adj.mpr ⟨rectSiteToZ2 (1, 2), hocc (1, 2) (by decide),
        htri0⟩).reachable
    · exact (borromeanGraphZ2_adj.mpr ⟨rectSiteToZ2 (2, 1), hocc (2, 1) (by decide),
        htri0.symm₂₃⟩).reachable
  refine ⟨fun ⟨hocc, hreach⟩ ↦ ⟨hocc, fun x hxL y hyL hy z hz hxyz ↦ ?_⟩,
    fun ⟨hocc, hclosed⟩ ↦ ⟨hocc, fun w ↦ ⟨fun ⟨walk⟩ ↦ ?_,
      fun ⟨x, hxL, hwx⟩ ↦ (Subtype.ext hwx : (⟨rectSiteToZ2 x, hocc x hxL⟩ : OccupiedSite ω) = w) ▸
        hreach_L0 hocc hxL⟩⟩⟩
  · obtain ⟨x', hx', heq⟩ := (hreach ⟨rectSiteToZ2 y, hy⟩).mp ((hreach_L0 hocc hxL).trans
      (borromeanGraphZ2_adj.mpr ⟨rectSiteToZ2 z, hz, hxyz⟩).reachable)
    exact hyL (rectSiteToZ2_injective 4 4 heq.symm ▸ hx')
  · have walk_mem : ∀ {u v : OccupiedSite ω}, (borromeanGraphZ2 ω).Walk u v →
        (∃ x ∈ centralLTriplet0, rectSiteToZ2 x = u.1) →
          ∃ x' ∈ centralLTriplet0, rectSiteToZ2 x' = v.1 := by
      intro u v walk hu; induction walk with
      | nil => exact hu
      | @cons p q r hpq _ ih =>
        refine ih ?_; rcases hu with ⟨x, hxL, hpx⟩
        rcases borromeanGraphZ2_adj.mp hpq with ⟨z, hz, htri⟩; rw [← hpx] at htri
        have hbox := borromeanL0_triangle_partners_subset_4x4 hxL htri
        let y₀ : Fin 4 × Fin 4 := (⟨q.1.1.toNat, by omega⟩, ⟨q.1.2.toNat, by omega⟩)
        let z₀ : Fin 4 × Fin 4 := (⟨z.1.toNat, by omega⟩, ⟨z.2.toNat, by omega⟩)
        have hy₀ : rectSiteToZ2 y₀ = q.1 := by ext <;> simp only [rectSiteToZ2_apply, y₀] <;> omega
        have hz₀ : rectSiteToZ2 z₀ = z := by ext <;> simp only [rectSiteToZ2_apply, z₀] <;> omega
        by_cases hyL : y₀ ∈ centralLTriplet0
        · exact ⟨y₀, hyL, hy₀⟩
        · exact False.elim (hclosed x hxL y₀ hyL (by dsimp only; rw [hy₀]; exact q.2) z₀
            (by dsimp only; rw [hz₀]; exact hz) (by rw [hy₀, hz₀]; exact htri))
    exact walk_mem walk ⟨(1, 1), by decide, rfl⟩

private lemma l0_tri_covered :
    ∀ x ∈ centralLTriplet0, ∀ y : Fin 4 × Fin 4, y ∉ centralLTriplet0 →
      ∀ z : Fin 4 × Fin 4, isGridUnitRightTriangle x y z →
        (y ∈ ({(1, 0), (2, 0), (2, 2), (0, 1), (0, 2)} : Finset (Fin 4 × Fin 4)) ∨
          z ∈ ({(1, 0), (2, 0), (2, 2), (0, 1), (0, 2)} : Finset (Fin 4 × Fin 4)) ∨
          (y = (1, 3) ∧ (z = (0, 3) ∨ z = (2, 3))) ∨
          ((y = (0, 3) ∨ y = (2, 3)) ∧ z = (1, 3)) ∨
          (y = (3, 1) ∧ (z = (3, 0) ∨ z = (3, 2))) ∨
          ((y = (3, 0) ∨ y = (3, 2)) ∧ z = (3, 1))) := by decide

private lemma isIsolatedBorromeanLTriplet_L0_iff_formula (ω : Fin 4 × Fin 4 → Bool) :
    IsIsolatedBorromeanLTriplet centralLTriplet0 ω ↔
      ω (1, 1) = true ∧ ω (2, 1) = true ∧ ω (1, 2) = true ∧
        ω (1, 0) = false ∧ ω (2, 0) = false ∧ ω (2, 2) = false ∧
        ω (0, 1) = false ∧ ω (0, 2) = false ∧
        (ω (1, 3) = true → ω (0, 3) = false ∧ ω (2, 3) = false) ∧
        (ω (3, 1) = true → ω (3, 0) = false ∧ ω (3, 2) = false) := by
  rw [isIsolatedBorromeanLTriplet_def]
  refine ⟨fun ⟨hocc, hclosed⟩ ↦ ?_,
    fun ⟨h11, h21, h12, h10, h20, h22, h01, h02, htop, hright⟩ ↦ ⟨fun x hx ↦ ?_,
      fun x hx y hyL hy z hz htri ↦ ?_⟩⟩
  · have hno : ∀ {x y z : Fin 4 × Fin 4}, x ∈ centralLTriplet0 →
        y ∉ centralLTriplet0 → ω z = true → isGridUnitRightTriangle x y z → ω y = false := by
      intro x y z hx hyL hz htri; by_contra hy
      exact hclosed x hx y hyL (Bool.eq_true_of_not_eq_false hy) z hz
        ((isUnitRightTriangle_rectSiteToZ2_iff x y z).mpr htri)
    have h21 := hocc (2, 1) (by decide); have h12 := hocc (1, 2) (by decide)
    exact ⟨hocc (1, 1) (by decide), h21, h12,
      hno (x := (1, 1)) (by decide) (by decide) h21 (by decide),
      hno (x := (1, 1)) (by decide) (by decide) h21 (by decide),
      hno (x := (1, 1)) (by decide) (by decide) h21 (by decide),
      hno (x := (1, 1)) (by decide) (by decide) h12 (by decide),
      hno (x := (1, 1)) (by decide) (by decide) h12 (by decide),
      fun h13 ↦ ⟨hno (x := (1, 2)) (by decide) (by decide) h13 (by decide),
        hno (x := (1, 2)) (by decide) (by decide) h13 (by decide)⟩,
      fun h31 ↦ ⟨hno (x := (2, 1)) (by decide) (by decide) h31 (by decide),
        hno (x := (2, 1)) (by decide) (by decide) h31 (by decide)⟩⟩
  · fin_cases x <;> simp [centralLTriplet0] at hx <;> assumption
  · rw [isUnitRightTriangle_rectSiteToZ2_iff] at htri
    rcases l0_tri_covered x hx y hyL z htri with h | h | h | h | h | h
    · fin_cases y <;> simp_all
    · fin_cases z <;> simp_all
    · rcases h with ⟨rfl, rfl | rfl⟩ <;> have := htop hy <;> simp_all
    · rcases h with ⟨rfl | rfl, rfl⟩ <;> have := htop hz <;> simp_all
    · rcases h with ⟨rfl, rfl | rfl⟩ <;> have := hright hy <;> simp_all
    · rcases h with ⟨rfl | rfl, rfl⟩ <;> have := hright hz <;> simp_all

private def tripletCyl : Fin 4 → Finset (Fin 4 × Fin 4) × Finset (Fin 4 × Fin 4)
  | 0 => ({(1, 1), (2, 1), (1, 2)}, {(1, 0), (2, 0), (2, 2), (0, 1), (0, 2), (1, 3), (3, 1)})
  | 1 => ({(1, 1), (2, 1), (1, 2), (1, 3)},
    {(1, 0), (2, 0), (2, 2), (0, 1), (0, 2), (0, 3), (2, 3), (3, 1)})
  | 2 => ({(1, 1), (2, 1), (1, 2), (3, 1)},
    {(1, 0), (2, 0), (2, 2), (0, 1), (0, 2), (1, 3), (3, 0), (3, 2)})
  | 3 => ({(1, 1), (2, 1), (1, 2), (1, 3), (3, 1)},
    {(1, 0), (2, 0), (2, 2), (0, 1), (0, 2), (0, 3), (2, 3), (3, 0), (3, 2)})

private lemma isolatedBorromeanLTriplet_L0_eq_iUnion :
    {ω : Fin 4 × Fin 4 → Bool | IsIsolatedBorromeanLTriplet centralLTriplet0 ω} =
      ⋃ i : Fin 4, cylinderEvent (tripletCyl i).1 (tripletCyl i).2 := by
  ext ω; simp only [Set.mem_ofPred_eq, isIsolatedBorromeanLTriplet_L0_iff_formula, Set.mem_iUnion,
    mem_cylinderEvent_iff]
  refine ⟨fun ⟨h11, h21, h12, h10, h20, h22, h01, h02, htop, hright⟩ ↦ ?_,
    fun ⟨i, hi⟩ ↦ by fin_cases i <;> simp [tripletCyl] at hi <;> simp [hi]⟩
  cases h13 : ω (1, 3) <;> cases h31 : ω (3, 1)
  · exact ⟨0, by simp [tripletCyl, *]⟩
  · exact ⟨2, by have := hright h31; simp [tripletCyl, *]⟩
  · exact ⟨1, by have := htop h13; simp [tripletCyl, *]⟩
  · exact ⟨3, by have := htop h13; have := hright h31; simp [tripletCyl, *]⟩

/-- Under $\mathbb{P}_q$ on $\mathrm{Fin}\,4 \times \mathrm{Fin}\,4$, the isolation probability of
$L_0 = \{(1, 1), (2, 1), (1, 2)\}$ equals `borromeanTripletSingleProb (1 - q) q`. -/
theorem bernoulliHomMeasure_real_isolatedBorromeanLTriplet_L0 (q : unitInterval) :
    (bernoulliHomMeasure (Fin 4 × Fin 4) q).real
        {ω | IsIsolatedBorromeanLTriplet centralLTriplet0 ω} =
      borromeanTripletSingleProb (1 - (q : ℝ)) (q : ℝ) := by
  have hc1 : ∀ i : Fin 4, (tripletCyl i).1.card = ![3, 4, 4, 5] i := by decide
  have hc2 : ∀ i : Fin 4, (tripletCyl i).2.card = ![7, 8, 8, 9] i := by decide
  rw [isolatedBorromeanLTriplet_L0_eq_iUnion,
    measureReal_iUnion_cylinderEvent q tripletCyl (by decide) (by decide), Fin.sum_univ_four]
  simp only [hc1, hc2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    borromeanTripletSingleProb_def]
  ring

/-- Exactly $100$ of the $2^{13} = 8192$ surrounding configurations leave $L_0$ isolated. -/
theorem card_isolatedBorromeanLTriplet_L0 :
    (Finset.univ.filter (IsIsolatedBorromeanLTriplet centralLTriplet0)).card = 100 := by
  refine card_filter_eq_of_measureReal_half (by decide : Fintype.card (Fin 4 × Fin 4) = 16) ?_
  rw [bernoulliHomMeasure_real_isolatedBorromeanLTriplet_L0 ⟨1 / 2, by norm_num⟩,
    borromeanTripletSingleProb_def]
  norm_num

private lemma isGridUnitRightTriangle_rot4Equiv_iff (a b c : Fin 4 × Fin 4) :
    isGridUnitRightTriangle (rot4Equiv a) (rot4Equiv b) (rot4Equiv c) ↔
      isGridUnitRightTriangle a b c := by
  have hrc : ∀ x y z : Fin 4 × Fin 4,
      IsRightAngleCorner (((rot4Equiv x).1 : ℤ), ((rot4Equiv x).2 : ℤ))
        (((rot4Equiv y).1 : ℤ), ((rot4Equiv y).2 : ℤ))
        (((rot4Equiv z).1 : ℤ), ((rot4Equiv z).2 : ℤ)) ↔
      IsRightAngleCorner ((x.1 : ℤ), (x.2 : ℤ))
        ((y.1 : ℤ), (y.2 : ℤ)) ((z.1 : ℤ), (z.2 : ℤ)) := fun x y z ↦ by
    simp only [isRightAngleCorner_iff_coords, rot4Equiv, Equiv.coe_fn_mk, Fin.val_rev]; omega
  simp only [isGridUnitRightTriangle, isUnitRightTriangle_def, hrc]

private lemma isIsolatedBorromeanLTriplet_map_rot4Equiv (L : Finset (Fin 4 × Fin 4))
    (ω : Fin 4 × Fin 4 → Bool) :
    IsIsolatedBorromeanLTriplet (L.map rot4Equiv.toEmbedding) ω ↔
      IsIsolatedBorromeanLTriplet L (ω ∘ rot4Equiv) := by
  simp only [isIsolatedBorromeanLTriplet_def, Finset.mem_map, Equiv.coe_toEmbedding,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, isUnitRightTriangle_rectSiteToZ2_iff,
    Function.comp_apply]
  refine and_congr Iff.rfl
    ⟨fun h x hxL y hyL hy z hz htri ↦ h x hxL (rot4Equiv y)
        (fun ⟨y₀, hy₀, heq⟩ ↦ hyL (rot4Equiv.injective heq ▸ hy₀)) hy (rot4Equiv z) hz
        ((isGridUnitRightTriangle_rot4Equiv_iff x y z).mpr htri),
      fun h x hxL y' hy'L hy' z' hz' htri ↦ by
        refine h x hxL (rot4Equiv.symm y')
          (fun hm ↦ hy'L ⟨rot4Equiv.symm y', hm, rot4Equiv.apply_symm_apply y'⟩)
          (by simpa using hy') (rot4Equiv.symm z') (by simpa using hz') ?_
        rw [← isGridUnitRightTriangle_rot4Equiv_iff]; simpa using htri⟩

private lemma bernoulliHomMeasure_real_isolatedBorromeanLTriplet_map_rot4Equiv
    (q : unitInterval) (L : Finset (Fin 4 × Fin 4)) :
    (bernoulliHomMeasure (Fin 4 × Fin 4) q).real
        {ω | IsIsolatedBorromeanLTriplet (L.map rot4Equiv.toEmbedding) ω} =
      (bernoulliHomMeasure (Fin 4 × Fin 4) q).real
        {ω | IsIsolatedBorromeanLTriplet L ω} := by
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin 4 × Fin 4 ↦ Bool) rot4Equiv.symm
  have hpre : {ω : Fin 4 × Fin 4 → Bool |
      IsIsolatedBorromeanLTriplet (L.map rot4Equiv.toEmbedding) ω} =
      e ⁻¹' {ω | IsIsolatedBorromeanLTriplet L ω} := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_preimage,
      isIsolatedBorromeanLTriplet_map_rot4Equiv]
    have hfun : e ω = ω ∘ rot4Equiv := by
      funext u; simp [e, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
    rw [hfun]
  rw [hpre, MeasureTheory.measureReal_def, MeasureTheory.measureReal_def]
  nth_rw 2 [← show (bernoulliHomMeasure (Fin 4 × Fin 4) q).map e =
      bernoulliHomMeasure (Fin 4 × Fin 4) q
    from map_piCongrLeft_bernoulliProdMeasure (fun _ ↦ q) rot4Equiv.symm]
  rw [MeasureTheory.Measure.map_apply e.measurable
    (Set.Countable.measurableSet (Set.to_countable _))]

private lemma isolated_L_false_opp {L : Finset (Fin 4 × Fin 4)} {a b c : Fin 4 × Fin 4}
    (ha : a ∈ L) (hb : b ∈ L) (hc : c ∉ L) (htri : isGridUnitRightTriangle a c b)
    {ω : Fin 4 × Fin 4 → Bool} (h : IsIsolatedBorromeanLTriplet L ω) : ω c = false := by
  by_contra hc'
  exact h.2 a ha c hc (Bool.eq_true_of_not_eq_false hc') b (h.1 b hb)
    ((isUnitRightTriangle_rectSiteToZ2_iff a c b).mpr htri)

/-- Under $\mathbb{P}_q$ on $\mathrm{Fin}\,4 \times \mathrm{Fin}\,4$, the union of the four
pairwise-disjoint central L-shaped Borromean triplet events has probability $P_{3B}(1 - q, q)$. -/
theorem bernoulliHomMeasure_real_isolatedBorromeanLTriplet_union (q : unitInterval) :
    (bernoulliHomMeasure (Fin 4 × Fin 4) q).real
        ({ω | IsIsolatedBorromeanLTriplet centralLTriplet0 ω} ∪
          {ω | IsIsolatedBorromeanLTriplet centralLTriplet1 ω} ∪
          {ω | IsIsolatedBorromeanLTriplet centralLTriplet2 ω} ∪
          {ω | IsIsolatedBorromeanLTriplet centralLTriplet3 ω}) =
      borromeanTripletProb (1 - (q : ℝ)) (q : ℝ) := by
  let E0 := {ω | IsIsolatedBorromeanLTriplet centralLTriplet0 ω}
  let E1 := {ω | IsIsolatedBorromeanLTriplet centralLTriplet1 ω}
  let E2 := {ω | IsIsolatedBorromeanLTriplet centralLTriplet2 ω}
  let E3 := {ω | IsIsolatedBorromeanLTriplet centralLTriplet3 ω}
  have hd : ∀ {A B : Set (Fin 4 × Fin 4 → Bool)} (u : Fin 4 × Fin 4),
      (∀ ω ∈ A, ω u = false) → (∀ ω ∈ B, ω u = true) → Disjoint A B := fun _ hA hB ↦
    Set.disjoint_left.mpr fun ω h1 h2 ↦ Bool.false_ne_true ((hA ω h1).symm.trans (hB ω h2))
  have hd0 : ∀ (B : Set (Fin 4 × Fin 4 → Bool)), (∀ ω ∈ B, ω (2, 2) = true) → Disjoint E0 B :=
    fun _ ↦ hd (2, 2) fun _ h ↦ isolated_L_false_opp (a := (2, 1)) (b := (1, 2))
      (by decide) (by decide) (by decide) (by decide) h
  have hd1 : ∀ (B : Set (Fin 4 × Fin 4 → Bool)), (∀ ω ∈ B, ω (2, 1) = true) → Disjoint E1 B :=
    fun _ ↦ hd (2, 1) fun _ h ↦ isolated_L_false_opp (a := (1, 1)) (b := (2, 2))
      (by decide) (by decide) (by decide) (by decide) h
  have hd2 : ∀ (B : Set (Fin 4 × Fin 4 → Bool)), (∀ ω ∈ B, ω (1, 1) = true) → Disjoint E2 B :=
    fun _ ↦ hd (1, 1) fun _ h ↦ isolated_L_false_opp (a := (1, 2)) (b := (2, 1))
      (by decide) (by decide) (by decide) (by decide) h
  have hm : ∀ S : Set (Fin 4 × Fin 4 → Bool), MeasurableSet S :=
    fun _ ↦ Set.Countable.measurableSet (Set.to_countable _)
  change (bernoulliHomMeasure (Fin 4 × Fin 4) q).real (E0 ∪ E1 ∪ E2 ∪ E3) = _
  rw [MeasureTheory.measureReal_union (Set.disjoint_union_left.mpr ⟨Set.disjoint_union_left.mpr
        ⟨hd0 E3 fun _ h ↦ h.1 (2, 2) (by decide), hd1 E3 fun _ h ↦ h.1 (2, 1) (by decide)⟩,
      hd2 E3 fun _ h ↦ h.1 (1, 1) (by decide)⟩) (hm _),
    MeasureTheory.measureReal_union (Set.disjoint_union_left.mpr
      ⟨hd0 E2 fun _ h ↦ h.1 (2, 2) (by decide), hd1 E2 fun _ h ↦ h.1 (2, 1) (by decide)⟩) (hm _),
    MeasureTheory.measureReal_union (hd0 E1 fun _ h ↦ h.1 (2, 2) (by decide)) (hm _)]
  dsimp only [E0, E1, E2, E3]
  rw [show centralLTriplet3 = centralLTriplet2.map rot4Equiv.toEmbedding from rfl,
    bernoulliHomMeasure_real_isolatedBorromeanLTriplet_map_rot4Equiv q centralLTriplet2,
    show centralLTriplet2 = centralLTriplet1.map rot4Equiv.toEmbedding from rfl,
    bernoulliHomMeasure_real_isolatedBorromeanLTriplet_map_rot4Equiv q centralLTriplet1,
    show centralLTriplet1 = centralLTriplet0.map rot4Equiv.toEmbedding from rfl,
    bernoulliHomMeasure_real_isolatedBorromeanLTriplet_map_rot4Equiv q centralLTriplet0,
    bernoulliHomMeasure_real_isolatedBorromeanLTriplet_L0 q, borromeanTripletProb_def]
  ring

/-- Comparison at $p = q = 1/2$ between the printed and exact isolated Borromean triplet
polynomials: the exact isolated triplet probability is $400 / 2^{16}$, whereas
`borromeanTripletProbPrinted` evaluates to $360 / 2^{16}$. -/
theorem borromeanTripletProb_printed_ne_exact :
    borromeanTripletProbPrinted (1 / 2) (1 / 2) ≠ borromeanTripletProb (1 / 2) (1 / 2) := by
  rw [borromeanTripletProbPrinted_def, borromeanTripletProb_def, borromeanTripletSingleProb_def]
  norm_num

/-- Exact difference $40 p^{10} q^6$ between `borromeanTripletProb` and the printed polynomial. -/
theorem borromeanTripletProb_sub_printed (p q : ℝ) :
    borromeanTripletProb p q - borromeanTripletProbPrinted p q = 40 * p ^ 10 * q ^ 6 := by
  rw [borromeanTripletProb_def, borromeanTripletSingleProb_def, borromeanTripletProbPrinted_def]
  ring

/-- For every $0 < q < 1$, the printed Equation (2) polynomial strictly underestimates the
exact isolated Borromean L-triplet probability $P_{3B}(1 - q, q)$. -/
theorem borromeanTripletProb_printed_lt_exact {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    borromeanTripletProbPrinted (1 - q) q < borromeanTripletProb (1 - q) q := by
  have hp : 0 < 1 - q := sub_pos.mpr hq1
  linarith [borromeanTripletProb_sub_printed (1 - q) q,
    show 0 < 40 * (1 - q) ^ 10 * q ^ 6 by positivity]

/-- At $q = 1/2$, the Bernoulli product measure of the four isolated central L-triplet events
differs from the printed Equation (2) polynomial `borromeanTripletProbPrinted (1 / 2) (1 / 2)`. -/
theorem borromeanTripletProb_printed_ne_measure_half :
    (bernoulliHomMeasure (Fin 4 × Fin 4) ⟨1 / 2, by norm_num⟩).real
        ({ω | IsIsolatedBorromeanLTriplet centralLTriplet0 ω} ∪
          {ω | IsIsolatedBorromeanLTriplet centralLTriplet1 ω} ∪
          {ω | IsIsolatedBorromeanLTriplet centralLTriplet2 ω} ∪
          {ω | IsIsolatedBorromeanLTriplet centralLTriplet3 ω}) ≠
      borromeanTripletProbPrinted (1 / 2) (1 / 2) := by
  rw [bernoulliHomMeasure_real_isolatedBorromeanLTriplet_union ⟨1 / 2, by norm_num⟩]
  norm_num [Subtype.coe_mk]
  exact borromeanTripletProb_printed_ne_exact.symm

end BorromeanTriplet

end Papers.arxiv_2206_13571
