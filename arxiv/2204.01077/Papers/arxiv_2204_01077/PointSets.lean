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

public import PaperLib.NumberTheory.GeometryOfNumbers.VoronoiCovering
public import Mathlib.Analysis.AperiodicOrder.Delone.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Point Sets, Lattices, and Euclidean Ball/Sphere Volumes (`arXiv:2204.01077`, §§2.1, 2.6)

Section 2.1 point-set types (`IsLocallyFinitePointSet`, `IsCoarselyDense`, `intLattice`, `intVec`,
`IsFullRankLattice`, `IsPeriodicPointSet`, and `Delone.DeloneSet` bridges) together with
Section 2.6 unit ball and sphere volume formulas (`unitSphereArea`, `unitBallVolume`).

## Main declarations

- `IsLocallyFinitePointSet`, `IsCoarselyDense`, `intLattice`, `intVec`, `IsFullRankLattice`,
  `IsPeriodicPointSet`, `deloneSet_isLocallyFinitePointSet`, `deloneSet_isCoarselyDense`,
  `unitSphereArea`, `unitBallVolume`

## Source correspondence

- `Brillouin_20240318.tex`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped ENNReal Nat NNReal Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2204_01077

/-! ### Section 2.1: Types of Point Sets, Lattices, and Periodic Sets -/

section PointSets

variable {d : ℕ}

/-- A point set $A \subseteq \mathbb{R}^d$ is locally finite if every closed ball meets it in a
finite set. -/
def IsLocallyFinitePointSet (A : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ x : EuclideanSpace ℝ (Fin d), ∀ r : ℝ, (A ∩ Metric.closedBall x r).Finite

lemma isLocallyFinitePointSet_def (A : Set (EuclideanSpace ℝ (Fin d))) :
    IsLocallyFinitePointSet A =
      ∀ x : EuclideanSpace ℝ (Fin d), ∀ r : ℝ, (A ∩ Metric.closedBall x r).Finite := rfl

@[simp, grind =]
theorem isLocallyFinitePointSet_iff {A : Set (EuclideanSpace ℝ (Fin d))} :
    IsLocallyFinitePointSet A ↔
      ∀ x : EuclideanSpace ℝ (Fin d), ∀ r : ℝ, (A ∩ Metric.closedBall x r).Finite := Iff.rfl

theorem IsLocallyFinitePointSet.subset {A B : Set (EuclideanSpace ℝ (Fin d))}
    (hB : IsLocallyFinitePointSet B) (hAB : A ⊆ B) : IsLocallyFinitePointSet A :=
  fun x r ↦ (hB x r).subset (Set.inter_subset_inter_left _ hAB)

theorem IsLocallyFinitePointSet.biUnion {ι : Type*} {I : Set ι}
    {F : ι → Set (EuclideanSpace ℝ (Fin d))} (hI : I.Finite)
    (hF : ∀ i ∈ I, IsLocallyFinitePointSet (F i)) :
    IsLocallyFinitePointSet (⋃ i ∈ I, F i) := fun x r ↦ by
  rw [Set.iUnion₂_inter]; exact hI.biUnion fun i hi ↦ hF i hi x r

theorem IsLocallyFinitePointSet.vadd {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : IsLocallyFinitePointSet A) (v : EuclideanSpace ℝ (Fin d)) :
    IsLocallyFinitePointSet (v +ᵥ A) := fun x r ↦ by
  refine ((hA (x - v) r).image (v +ᵥ ·)).subset ?_
  rintro _ ⟨⟨a, ha, rfl⟩, hb⟩
  refine ⟨a, ⟨ha, ?_⟩, rfl⟩
  rw [Metric.mem_closedBall, dist_eq_norm] at hb ⊢
  have heq : a - (x - v) = (v +ᵥ a) - x := by change a - (x - v) = (v + a) - x; abel
  rwa [heq]

theorem IsLocallyFinitePointSet.exists_inter_ball_eq_singleton
    {A : Set (EuclideanSpace ℝ (Fin d))} {a₀ : EuclideanSpace ℝ (Fin d)}
    (hA : IsLocallyFinitePointSet A) (ha₀ : a₀ ∈ A) :
    ∃ δ > 0, A ∩ Metric.ball a₀ δ = {a₀} := by
  classical
  let F := ((hA a₀ 1).sdiff (t := {a₀})).toFinset
  rcases F.eq_empty_or_nonempty with hF | hF
  · refine ⟨1, one_pos, Set.Subset.antisymm (fun b ⟨hbA, hbb⟩ ↦ ?_)
      (Set.singleton_subset_iff.2 ⟨ha₀, Metric.mem_ball_self one_pos⟩)⟩
    by_contra hne
    have hmem : b ∈ F := (Set.Finite.mem_toFinset _).2
      ⟨⟨hbA, Metric.ball_subset_closedBall hbb⟩, hne⟩
    rw [hF] at hmem; exact Finset.notMem_empty b hmem
  · let δ := min 1 (F.inf' hF fun b ↦ dist b a₀)
    have hδ : 0 < δ := lt_min one_pos ((Finset.lt_inf'_iff hF).2 fun b hb ↦
      dist_pos.2 ((Set.Finite.mem_toFinset _).1 hb).2)
    refine ⟨δ, hδ, Set.Subset.antisymm (fun b ⟨hbA, hbb⟩ ↦ ?_)
      (Set.singleton_subset_iff.2 ⟨ha₀, Metric.mem_ball_self hδ⟩)⟩
    by_contra hne; rw [Metric.mem_ball] at hbb
    have hmem : b ∈ F := (Set.Finite.mem_toFinset _).2
      ⟨⟨hbA, Metric.mem_closedBall.2 (hbb.le.trans (min_le_left _ _))⟩, hne⟩
    exact hbb.not_ge ((min_le_right _ _).trans (Finset.inf'_le _ hmem))

/-- Every Delone set in $\mathbb{R}^d$ is locally finite. -/
theorem deloneSet_isLocallyFinitePointSet
    (D : Delone.DeloneSet (EuclideanSpace ℝ (Fin d))) :
    IsLocallyFinitePointSet (D : Set (EuclideanSpace ℝ (Fin d))) := fun x r ↦ by
  obtain ⟨N, hNfin, hcov⟩ := Metric.totallyBounded_iff.1
    (isCompact_closedBall x r).totallyBounded (D.packingRadius / 2) (half_pos D.packingRadius_pos)
  let B : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d)) :=
    fun z ↦ (D : Set (EuclideanSpace ℝ (Fin d))) ∩ Metric.ball z (D.packingRadius / 2)
  have hB : ∀ z ∈ N, (B z).Finite := fun z _ ↦ Set.Subsingleton.finite
    fun a ⟨haD, haB⟩ b ⟨hbD, hbB⟩ ↦
      D.eq_of_mem_ball (r := D.packingRadius / 2) le_rfl haD hbD haB hbB
  refine (hNfin.biUnion hB).subset fun y ⟨hyD, hyB⟩ ↦ ?_
  obtain ⟨z, hzN, hyz⟩ := Set.mem_iUnion₂.1 (hcov hyB)
  exact Set.mem_biUnion hzN ⟨hyD, hyz⟩

/-- A point set $A \subseteq \mathbb{R}^d$ is coarsely dense if every open half-space contains
infinitely many points of $A$. -/
def IsCoarselyDense (A : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ u : EuclideanSpace ℝ (Fin d), u ≠ 0 → ∀ c : ℝ, (A ∩ {x | c < inner ℝ u x}).Infinite

lemma isCoarselyDense_def (A : Set (EuclideanSpace ℝ (Fin d))) :
    IsCoarselyDense A =
      ∀ u : EuclideanSpace ℝ (Fin d), u ≠ 0 → ∀ c : ℝ, (A ∩ {x | c < inner ℝ u x}).Infinite := rfl

@[simp, grind =]
theorem isCoarselyDense_iff {A : Set (EuclideanSpace ℝ (Fin d))} :
    IsCoarselyDense A ↔
      ∀ u : EuclideanSpace ℝ (Fin d), u ≠ 0 → ∀ c : ℝ, (A ∩ {x | c < inner ℝ u x}).Infinite :=
  Iff.rfl

theorem IsCoarselyDense.diff_finite {A F : Set (EuclideanSpace ℝ (Fin d))}
    (hA : IsCoarselyDense A) (hF : F.Finite) : IsCoarselyDense (A \ F) := by
  intro u hu c
  refine ((hA u hu c).sdiff hF).mono ?_
  intro x hx
  exact ⟨⟨hx.1.1, hx.2⟩, hx.1.2⟩

/-- Every Delone set in $\mathbb{R}^d$ is coarsely dense. -/
theorem deloneSet_isCoarselyDense
    (D : Delone.DeloneSet (EuclideanSpace ℝ (Fin d))) :
    IsCoarselyDense (D : Set (EuclideanSpace ℝ (Fin d))) := by
  intro u hu c
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.2 hu
  let v : EuclideanSpace ℝ (Fin d) := ‖u‖⁻¹ • u
  have hv_norm : ‖v‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hu_pos.le), inv_mul_cancel₀ hu_pos.ne']
  let R : ℝ := D.coveringRadius
  have hR_pos : 0 < R := D.coveringRadius_pos
  let t : ℕ → ℝ := fun n ↦ c / ‖u‖ + (2 * R + 1) * ((n : ℝ) + 1)
  choose a haD hadist using fun n : ℕ ↦ D.exists_dist_le_coveringRadius (t n • v)
  have hbnd : ∀ n : ℕ, t n - R ≤ inner ℝ v (a n) ∧ inner ℝ v (a n) ≤ t n + R := fun n ↦ by
    have h1 : |inner ℝ v (a n - t n • v)| ≤ R :=
      (abs_real_inner_le_norm v _).trans (by
        rw [hv_norm, one_mul, ← dist_eq_norm, dist_comm]; exact hadist n)
    have h2 : inner ℝ v (a n - t n • v) = inner ℝ v (a n) - t n := by
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hv_norm]; ring
    rw [h2, abs_le] at h1; exact ⟨by linarith, by linarith⟩
  have hstrict : StrictMono (fun n : ℕ ↦ inner ℝ v (a n)) := fun m n hmn ↦ by
    have hmn' : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hmn
    have hgap : t m + R < t n - R := by dsimp [t]; nlinarith
    exact (hbnd m).2.trans_lt (hgap.trans_le (hbnd n).1)
  have ha_inj : Function.Injective a := fun m n h ↦ hstrict.injective (by rw [h])
  refine (Set.infinite_range_of_injective ha_inj).mono ?_
  rintro _ ⟨n, rfl⟩
  refine ⟨haD n, ?_⟩
  have hvi : c / ‖u‖ < inner ℝ v (a n) :=
    (by dsimp [t]; nlinarith [Nat.cast_nonneg (α := ℝ) n] : c / ‖u‖ < t n - R).trans_le (hbnd n).1
  have hu_eq : u = ‖u‖ • v := by dsimp [v]; rw [smul_smul, mul_inv_cancel₀ hu_pos.ne', one_smul]
  rw [Set.mem_ofPred_eq, hu_eq, real_inner_smul_left]
  exact (div_lt_iff₀' hu_pos).1 hvi

/-! #### The Standard Integer Lattice $\mathbb{Z}^d \subseteq \mathbb{R}^d$ -/

/-- The standard integer lattice $\mathbb{Z}^d$ inside `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def intLattice (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  (ZLattice.stdEuclideanLattice d : Set (EuclideanSpace ℝ (Fin d)))

lemma intLattice_def (d : ℕ) :
    intLattice d = (ZLattice.stdEuclideanLattice d : Set (EuclideanSpace ℝ (Fin d))) := rfl

/-- Canonical embedding of $z : \mathrm{Fin}\, d \to \mathbb{Z}$ into `EuclideanSpace ℝ (Fin d)`. -/
def intVec {d : ℕ} (z : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ (z i : ℝ))

lemma intVec_def (z : Fin d → ℤ) : intVec z = WithLp.toLp 2 (fun i ↦ (z i : ℝ)) := rfl

@[simp, grind =]
lemma intVec_apply (z : Fin d → ℤ) (i : Fin d) : intVec z i = (z i : ℝ) := rfl

theorem intVec_injective : Function.Injective (intVec (d := d)) := fun _ _ h ↦
  funext fun i ↦ Int.cast_injective (congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) h)

@[simp, grind =]
theorem intVec_zero : intVec (0 : Fin d → ℤ) = (0 : EuclideanSpace ℝ (Fin d)) := by ext i; simp

@[simp, grind =]
theorem intVec_add (z w : Fin d → ℤ) : intVec (z + w) = intVec z + intVec w := by ext i; simp

@[simp, grind =]
theorem intVec_sub (z w : Fin d → ℤ) : intVec (z - w) = intVec z - intVec w := by ext i; simp

@[simp, grind =]
theorem intVec_neg (z : Fin d → ℤ) : intVec (-z) = -intVec z := by ext i; simp

@[grind =]
theorem mem_intLattice_iff {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ intLattice d ↔ ∀ i : Fin d, ∃ z : ℤ, x i = (z : ℝ) := by
  rw [intLattice_def, SetLike.mem_coe, ZLattice.mem_stdEuclideanLattice_iff]

@[simp]
theorem intVec_mem_intLattice (z : Fin d → ℤ) : intVec z ∈ intLattice d :=
  mem_intLattice_iff.2 fun i ↦ ⟨z i, rfl⟩

@[simp]
theorem range_intVec : Set.range (intVec (d := d)) = intLattice d := by
  ext x; simp only [Set.mem_range, mem_intLattice_iff]
  refine ⟨fun ⟨z, hz⟩ i ↦ ⟨z i, hz ▸ rfl⟩, fun hx ↦ ?_⟩
  choose z hz using hx; exact ⟨z, by ext i; exact (hz i).symm⟩

@[simp]
theorem zero_mem_intLattice : (0 : EuclideanSpace ℝ (Fin d)) ∈ intLattice d :=
  (ZLattice.stdEuclideanLattice d).zero_mem

theorem vadd_intLattice {a : EuclideanSpace ℝ (Fin d)} (ha : a ∈ intLattice d) :
    a +ᵥ intLattice d = intLattice d := by
  ext x; simp only [Set.mem_vadd_set, vadd_eq_add]
  exact ⟨fun ⟨_, hy, h⟩ ↦ h ▸ (ZLattice.stdEuclideanLattice d).add_mem ha hy,
    fun hx ↦ ⟨x - a, (ZLattice.stdEuclideanLattice d).sub_mem hx ha, add_sub_cancel a x⟩⟩

/-- Distinct points of $\mathbb{Z}^d$ lie at distance at least $1$. -/
theorem one_le_dist_of_mem_intLattice_ne {a b : EuclideanSpace ℝ (Fin d)}
    (ha : a ∈ intLattice d) (hb : b ∈ intLattice d) (hab : a ≠ b) : 1 ≤ dist a b := by
  have hsub := (ZLattice.stdEuclideanLattice d).sub_mem ha hb
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin d, (a - b) i ≠ 0 := by
    by_contra! hall; exact sub_ne_zero.2 hab (by ext i; exact hall i)
  obtain ⟨m, hm⟩ := mem_intLattice_iff.1 hsub i₀
  have hm0 : m ≠ 0 := fun h ↦ hi₀ (by simp [hm, h])
  have hm_sq : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by
    exact_mod_cast (by nlinarith [Int.one_le_abs hm0, sq_abs m] : (1 : ℤ) ≤ m ^ 2)
  have hsq : 1 ≤ dist a b ^ 2 := by
    rw [dist_eq_norm, EuclideanSpace.norm_eq,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    refine hm_sq.trans ((by simp [hm, Real.norm_eq_abs, sq_abs] :
      (m : ℝ) ^ 2 = ‖(a - b) i₀‖ ^ 2).trans_le ?_)
    exact Finset.single_le_sum (f := fun i : Fin d ↦ ‖(a - b) i‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀)
  nlinarith [(dist_nonneg : 0 ≤ dist a b)]

/-- Every $x \in \mathbb{R}^d$ lies within distance $\sqrt{d}/2$ of some point of $\mathbb{Z}^d$. -/
theorem exists_mem_intLattice_dist_le_half_sqrt (x : EuclideanSpace ℝ (Fin d)) :
    ∃ a ∈ intLattice d, dist x a ≤ Real.sqrt d / 2 := by
  let z : Fin d → ℤ := fun i ↦ ⌊x i + 1 / 2⌋
  refine ⟨intVec z, intVec_mem_intLattice z, ?_⟩
  have hsq : dist x (intVec z) ^ 2 ≤ (Real.sqrt d / 2) ^ 2 := by
    rw [dist_eq_norm, EuclideanSpace.norm_eq,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      div_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    calc ∑ i : Fin d, ‖(x - intVec z) i‖ ^ 2
        ≤ ∑ _i : Fin d, (1 / 2 : ℝ) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          simp only [PiLp.sub_apply, intVec_apply, Real.norm_eq_abs, sq_abs]
          nlinarith [Int.lt_floor_add_one (x i + 1 / 2), Int.floor_le (x i + 1 / 2)]
      _ = (d : ℝ) / 2 ^ 2 := by simp; ring
  nlinarith [(dist_nonneg : 0 ≤ dist x (intVec z)), Real.sqrt_nonneg d]

/-- Canonical `Delone.DeloneSet` structure on $\mathbb{Z}^d$. -/
noncomputable def intLatticeDeloneSet (d : ℕ) : Delone.DeloneSet (EuclideanSpace ℝ (Fin d)) :=
  let R₀ : ℝ≥0 := ⟨Real.sqrt d / 2 + 1, by positivity⟩
  { carrier := intLattice d
    packingRadius := 1 / 2
    packingRadius_pos := by norm_num
    isSeparated_packingRadius := fun x hx y hy hne ↦ by
      have h1 : (1 / 2 : ℝ) < dist x y :=
        lt_of_lt_of_le (by norm_num) (one_le_dist_of_mem_intLattice_ne hx hy hne)
      change ((1 / 2 : ℝ≥0) : ℝ≥0∞) < edist x y
      rw [edist_dist, ENNReal.coe_lt_ofReal]; exact_mod_cast h1
    coveringRadius := R₀
    coveringRadius_pos := by change (0 : ℝ) < Real.sqrt d / 2 + 1; positivity
    isCover_coveringRadius := fun x _ ↦ by
      obtain ⟨a, ha, hdist⟩ := exists_mem_intLattice_dist_le_half_sqrt x
      refine ⟨a, ha, ?_⟩
      have hle : dist x a ≤ (R₀ : ℝ) := by change dist x a ≤ Real.sqrt d / 2 + 1; linarith
      change edist x a ≤ (R₀ : ℝ≥0∞); rw [edist_dist, ENNReal.ofReal_le_coe]; exact hle }

theorem isLocallyFinitePointSet_intLattice : IsLocallyFinitePointSet (intLattice d) :=
  deloneSet_isLocallyFinitePointSet (intLatticeDeloneSet d)

theorem isCoarselyDense_intLattice : IsCoarselyDense (intLattice d) :=
  deloneSet_isCoarselyDense (intLatticeDeloneSet d)

/-! #### Full-Rank Lattices and Periodic Point Sets -/

/-- A subset $\Lambda \subseteq \mathbb{R}^d$ is a full-rank lattice if it is the $\mathbb{Z}$-span
of an $\mathbb{R}$-basis of $\mathbb{R}^d$. -/
def IsFullRankLattice (Λ : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)),
    Λ = Set.range (fun z : Fin d → ℤ ↦ ∑ i, (z i : ℝ) • b i)

lemma isFullRankLattice_def (Λ : Set (EuclideanSpace ℝ (Fin d))) :
    IsFullRankLattice Λ = ∃ b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)),
      Λ = Set.range (fun z : Fin d → ℤ ↦ ∑ i, (z i : ℝ) • b i) := rfl

@[simp, grind =]
theorem isFullRankLattice_iff {Λ : Set (EuclideanSpace ℝ (Fin d))} :
    IsFullRankLattice Λ ↔ ∃ b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)),
      Λ = Set.range (fun z : Fin d → ℤ ↦ ∑ i, (z i : ℝ) • b i) := Iff.rfl

theorem isFullRankLattice_intLattice : IsFullRankLattice (intLattice d) := by
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  refine ⟨b, ?_⟩
  rw [← range_intVec]; ext x; simp only [Set.mem_range]
  exact exists_congr fun z ↦ by
    have heq : (∑ i : Fin d, (z i : ℝ) • b i) = intVec z := by
      ext j; simp [b, EuclideanSpace.basisFun_apply, Pi.single_apply]
    rw [heq, eq_comm]

theorem IsFullRankLattice.zero_mem {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hΛ : IsFullRankLattice Λ) : (0 : EuclideanSpace ℝ (Fin d)) ∈ Λ := by
  obtain ⟨_, rfl⟩ := hΛ; exact ⟨0, by simp⟩

private lemma basisZSpan_eq_range (b : Module.Basis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) :
    (Submodule.span ℤ (Set.range b) : Set (EuclideanSpace ℝ (Fin d))) =
      Set.range (fun z : Fin d → ℤ ↦ ∑ i, (z i : ℝ) • b i) := by
  ext x; rw [SetLike.mem_coe, b.mem_span_iff_repr_mem ℤ, Set.mem_range]
  refine ⟨fun hx ↦ ?_, fun ⟨z, hz⟩ i ↦ ⟨z i, ?_⟩⟩
  · choose z hz using hx; refine ⟨z, ?_⟩
    conv_rhs => rw [← b.sum_repr x]
    exact Finset.sum_congr rfl fun i _ ↦ by
      have hzi : ((z i : ℤ) : ℝ) = (b.repr x) i := hz i; rw [hzi]
  · have hrepr : (b.repr (∑ j : Fin d, (z j : ℝ) • b j)) i = (z i : ℝ) := by
      simp [map_sum, map_smul, Finsupp.single_apply]
    rw [← hz, hrepr]; rfl

theorem IsFullRankLattice.isLocallyFinitePointSet {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hΛ : IsFullRankLattice Λ) : IsLocallyFinitePointSet Λ := by
  obtain ⟨b, rfl⟩ := hΛ
  rw [← basisZSpan_eq_range b]
  let L := Submodule.span ℤ (Set.range b)
  have hdisc : DiscreteTopology L := inferInstance
  have hclosed : IsClosed (L.toAddSubgroup : Set (EuclideanSpace ℝ (Fin d))) := by
    let _ : DiscreteTopology L.toAddSubgroup := hdisc
    exact AddSubgroup.isClosed_of_discreteTopology
  intro x r; rw [Set.inter_comm]
  exact Metric.finite_isBounded_inter_isClosed (SetLike.isDiscrete_iff_discreteTopology.2 hdisc)
    Metric.isBounded_closedBall hclosed

/-- A subset $A \subseteq \mathbb{R}^d$ is periodic if $A = \Lambda + M$ for a full-rank lattice
$\Lambda$ and a finite nonempty motif $M$. -/
def IsPeriodicPointSet (A : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ Λ M : Set (EuclideanSpace ℝ (Fin d)),
    IsFullRankLattice Λ ∧ M.Finite ∧ M.Nonempty ∧ A = Λ + M

lemma isPeriodicPointSet_def (A : Set (EuclideanSpace ℝ (Fin d))) :
    IsPeriodicPointSet A = ∃ Λ M : Set (EuclideanSpace ℝ (Fin d)),
      IsFullRankLattice Λ ∧ M.Finite ∧ M.Nonempty ∧ A = Λ + M := rfl

@[simp, grind =]
theorem isPeriodicPointSet_iff {A : Set (EuclideanSpace ℝ (Fin d))} :
    IsPeriodicPointSet A ↔ ∃ Λ M : Set (EuclideanSpace ℝ (Fin d)),
      IsFullRankLattice Λ ∧ M.Finite ∧ M.Nonempty ∧ A = Λ + M := Iff.rfl

theorem IsFullRankLattice.isPeriodicPointSet {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hΛ : IsFullRankLattice Λ) : IsPeriodicPointSet Λ :=
  ⟨Λ, {0}, hΛ, Set.finite_singleton 0, Set.singleton_nonempty 0, by simp⟩

theorem IsPeriodicPointSet.isLocallyFinitePointSet {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : IsPeriodicPointSet A) : IsLocallyFinitePointSet A := by
  obtain ⟨Λ, M, hΛ, hMfin, -, rfl⟩ := hA
  have heq : Λ + M = ⋃ m ∈ M, m +ᵥ Λ := by
    ext x; simp only [Set.mem_add, Set.mem_iUnion, Set.mem_vadd_set, vadd_eq_add]
    exact ⟨fun ⟨a, ha, m, hm, h⟩ ↦ ⟨m, hm, a, ha, by rw [add_comm, h]⟩,
      fun ⟨m, hm, a, ha, h⟩ ↦ ⟨a, ha, m, hm, by rw [add_comm, h]⟩⟩
  rw [heq]; exact IsLocallyFinitePointSet.biUnion hMfin fun m _ ↦ hΛ.isLocallyFinitePointSet.vadd m

/-- Every periodic point set admits a `Delone.DeloneSet` structure on its underlying set. -/
theorem IsPeriodicPointSet.exists_deloneSet {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : IsPeriodicPointSet A) :
    ∃ D : Delone.DeloneSet (EuclideanSpace ℝ (Fin d)),
      (D : Set (EuclideanSpace ℝ (Fin d))) = A := by
  classical
  obtain ⟨Λ, M, hΛ, hMfin, ⟨m₀, hm₀⟩, rfl⟩ := hA
  have hΛ_sub : ∀ {x y : EuclideanSpace ℝ (Fin d)}, x ∈ Λ → y ∈ Λ → x - y ∈ Λ := by
    obtain ⟨b, hb⟩ := hΛ
    intro x y hx hy
    rw [hb, Set.mem_range] at hx hy ⊢
    rcases hx with ⟨z₁, rfl⟩; rcases hy with ⟨z₂, rfl⟩
    refine ⟨z₁ - z₂, ?_⟩; simp [sub_smul, Finset.sum_sub_distrib]
  have hΛ_neg : ∀ {x : EuclideanSpace ℝ (Fin d)}, x ∈ Λ → -x ∈ Λ := fun hx ↦ by
    simpa using hΛ_sub hΛ.zero_mem hx
  have hDiff_lf : IsLocallyFinitePointSet (Λ + (M - M)) :=
    IsPeriodicPointSet.isLocallyFinitePointSet ⟨Λ, M - M, hΛ, hMfin.sub hMfin,
      ⟨0, sub_self m₀ ▸ Set.sub_mem_sub hm₀ hm₀⟩, rfl⟩
  let F := ((hDiff_lf 0 1).sdiff (t := {0})).toFinset
  have hmem_diff : ∀ x ∈ Λ + M, ∀ y ∈ Λ + M, x - y ∈ Λ + (M - M) := by
    rintro _ ⟨a₁, ha₁, m₁, hm₁, rfl⟩ _ ⟨a₂, ha₂, m₂, hm₂, rfl⟩
    refine ⟨a₁ - a₂, hΛ_sub ha₁ ha₂, m₁ - m₂, Set.sub_mem_sub hm₁ hm₂, ?_⟩
    change (a₁ - a₂) + (m₁ - m₂) = (a₁ + m₁) - (a₂ + m₂); abel
  obtain ⟨r₀, hr₀_pos, hr₀_sep⟩ :
      ∃ r₀ : ℝ≥0, 0 < r₀ ∧ ∀ x ∈ Λ + M, ∀ y ∈ Λ + M, x ≠ y → (r₀ : ℝ) < dist x y := by
    rcases F.eq_empty_or_nonempty with hF | hF
    · refine ⟨1 / 2, by norm_num, fun x hx y hy hne ↦ ?_⟩
      by_contra hle; push Not at hle
      have hball : x - y ∈ Metric.closedBall 0 1 := by
        rw [Metric.mem_closedBall, dist_zero_right, ← dist_eq_norm]
        exact hle.trans (by norm_num)
      have hmem : x - y ∈ F := (Set.Finite.mem_toFinset _).2
        ⟨⟨hmem_diff x hx y hy, hball⟩, sub_ne_zero.2 hne⟩
      rw [hF] at hmem; exact Finset.notMem_empty _ hmem
    · let δ := min 1 (F.inf' hF fun v ↦ ‖v‖)
      have hδ : 0 < δ := lt_min one_pos ((Finset.lt_inf'_iff hF).2 fun v hv ↦
        norm_pos_iff.2 ((Set.Finite.mem_toFinset _).1 hv).2)
      refine ⟨⟨δ / 2, by positivity⟩, by change (0 : ℝ) < δ / 2; positivity,
        fun x hx y hy hne ↦ ?_⟩
      change δ / 2 < dist x y; rw [dist_eq_norm]
      by_cases hvB : x - y ∈ Metric.closedBall 0 1
      · have hvF : x - y ∈ F := (Set.Finite.mem_toFinset _).2 ⟨⟨hmem_diff x hx y hy, hvB⟩,
          sub_ne_zero.2 hne⟩
        have hle1 : δ ≤ F.inf' hF fun v ↦ ‖v‖ := min_le_right _ _
        have hle2 : (F.inf' hF fun v ↦ ‖v‖) ≤ ‖x - y‖ := Finset.inf'_le (fun v ↦ ‖v‖) hvF
        linarith
      · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hvB
        linarith [min_le_left (1 : ℝ) (F.inf' hF fun v ↦ ‖v‖)]
  obtain ⟨b, hb⟩ := hΛ
  obtain ⟨R, hR⟩ := (ZSpan.fundamentalDomain_isBounded b).subset_closedBall 0
  let R₀ : ℝ≥0 := ⟨max R 0 + 1, by positivity⟩
  have hR₀_pos : 0 < R₀ := by change (0 : ℝ) < max R 0 + 1; positivity
  let D : Delone.DeloneSet (EuclideanSpace ℝ (Fin d)) :=
    { carrier := Λ + M
      packingRadius := r₀
      packingRadius_pos := hr₀_pos
      isSeparated_packingRadius := fun x hx y hy hne ↦ by
        change (r₀ : ℝ≥0∞) < edist x y; rw [edist_dist, ENNReal.coe_lt_ofReal]
        exact hr₀_sep x hx y hy hne
      coveringRadius := R₀
      coveringRadius_pos := hR₀_pos
      isCover_coveringRadius := fun x _ ↦ by
        obtain ⟨⟨g, hg⟩, hmem, -⟩ := ZSpan.exist_unique_vadd_mem_fundamentalDomain b (x - m₀)
        have hgΛ : -g ∈ Λ := hΛ_neg (by rw [hb, ← basisZSpan_eq_range b]; exact hg)
        refine ⟨-g + m₀, ⟨-g, hgΛ, m₀, hm₀, rfl⟩, ?_⟩
        have hball := hR hmem; rw [Metric.mem_closedBall, dist_zero_right] at hball
        have heq : dist x (-g + m₀) =
            ‖(⟨g, hg⟩ : Submodule.span ℤ (Set.range b)) +ᵥ (x - m₀)‖ := by
          rw [dist_eq_norm]; change ‖x - (-g + m₀)‖ = ‖g + (x - m₀)‖; congr 1; abel
        have hdist : dist x (-g + m₀) ≤ (R₀ : ℝ) :=
          heq ▸ hball.trans (by change R ≤ max R 0 + 1; linarith [le_max_left R 0])
        change edist x (-g + m₀) ≤ (R₀ : ℝ≥0∞); rw [edist_dist, ENNReal.ofReal_le_coe]
        exact hdist }
  exact ⟨D, rfl⟩

theorem IsPeriodicPointSet.isCoarselyDense {A : Set (EuclideanSpace ℝ (Fin d))}
    (hA : IsPeriodicPointSet A) : IsCoarselyDense A := by
  obtain ⟨D, rfl⟩ := hA.exists_deloneSet; exact deloneSet_isCoarselyDense D

theorem IsFullRankLattice.isCoarselyDense {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hΛ : IsFullRankLattice Λ) : IsCoarselyDense Λ :=
  hΛ.isPeriodicPointSet.isCoarselyDense

end PointSets

section BallVolumes

/-! #### Section 2.6: Unit Ball and Sphere Volumes -/

/-- Surface area $\sigma_d = \frac{2 \pi^{d/2}}{\Gamma(d/2)}$ of the unit $(d-1)$-sphere in
$\mathbb{R}^d$. -/
noncomputable def unitSphereArea (d : ℕ) : ℝ :=
  2 * Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2)

lemma unitSphereArea_def (d : ℕ) :
    unitSphereArea d = 2 * Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2) := rfl

/-- Volume $\nu_d = \frac{\pi^{d/2}}{\Gamma(d/2 + 1)}$ of the unit ball in $\mathbb{R}^d$. -/
noncomputable def unitBallVolume (d : ℕ) : ℝ :=
  Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2 + 1)

lemma unitBallVolume_def (d : ℕ) :
    unitBallVolume d = Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2 + 1) := rfl

theorem unitBallVolume_eq_div {d : ℕ} (hd : 1 ≤ d) :
    unitBallVolume d = unitSphereArea d / (d : ℝ) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.2 hd
  rw [unitBallVolume_def, unitSphereArea_def, Real.Gamma_add_one (by positivity)]
  field_simp [hd_pos.ne']

theorem unitBallVolume_pos (d : ℕ) : 0 < unitBallVolume d :=
  div_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.Gamma_pos_of_pos (by positivity))

@[simp]
theorem unitBallVolume_one : unitBallVolume 1 = 2 := by
  rw [unitBallVolume_def, Nat.cast_one, show (1 : ℝ) / 2 + 1 = (1 / 2 : ℝ) + 1 by norm_num,
    Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq, ← Real.sqrt_eq_rpow]
  field_simp [Real.sqrt_pos.2 Real.pi_pos]

@[simp]
theorem unitBallVolume_two : unitBallVolume 2 = Real.pi := by
  rw [unitBallVolume_def]; norm_num

theorem volume_ball_eq_unitBallVolume {d : ℕ} (hd : 1 ≤ d) (x : EuclideanSpace ℝ (Fin d))
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    MeasureTheory.volume (Metric.ball x ρ) = ENNReal.ofReal (unitBallVolume d * ρ ^ d) := by
  have hne : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [EuclideanSpace.volume_ball (Fin d) x ρ, Fintype.card_fin,
    ← ENNReal.ofReal_pow hρ, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [unitBallVolume_def, Real.sqrt_eq_rpow, ← Real.rpow_natCast (Real.pi ^ (1 / 2 : ℝ)) d,
    ← Real.rpow_mul Real.pi_pos.le]
  ring_nf

theorem volume_closedBall_eq_unitBallVolume {d : ℕ} (hd : 1 ≤ d) (x : EuclideanSpace ℝ (Fin d))
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    MeasureTheory.volume (Metric.closedBall x ρ) = ENNReal.ofReal (unitBallVolume d * ρ ^ d) := by
  have hne : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [MeasureTheory.Measure.addHaar_closedBall_eq_addHaar_ball,
    volume_ball_eq_unitBallVolume hd x hρ]

theorem unitSphereArea_even {m : ℕ} (hm : 1 ≤ m) :
    unitSphereArea (2 * m) = (2 * Real.pi) ^ m / ((2 * m - 2 : ℕ)‼ : ℝ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [unitSphereArea_def, show ((2 * (k + 1) : ℕ) : ℝ) / 2 = ((k : ℝ) + 1) by push_cast; ring]
  have hgam : Real.Gamma ((k : ℝ) + 1) = (k ! : ℝ) := by
    simpa [Nat.cast_add, Nat.cast_one] using Real.Gamma_nat_eq_factorial k
  rw [hgam, show 2 * (k + 1) - 2 = 2 * k by omega,
    Nat.doubleFactorial_two_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_pow,
    Real.rpow_add Real.pi_pos, Real.rpow_one, Real.rpow_natCast, pow_succ Real.pi k,
    pow_succ (2 : ℝ) k]
  field_simp

theorem unitSphereArea_odd (m : ℕ) :
    unitSphereArea (2 * m + 1) = 2 * (2 * Real.pi) ^ m / ((2 * m - 1 : ℕ)‼ : ℝ) := by
  rw [unitSphereArea_def, show ((2 * m + 1 : ℕ) : ℝ) / 2 = (m : ℝ) + 1 / 2 by push_cast; ring,
    Real.Gamma_nat_add_half, Real.rpow_add Real.pi_pos, Real.rpow_natCast,
    ← Real.sqrt_eq_rpow, mul_pow]
  have hfac : ((2 * m - 1 : ℕ)‼ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.doubleFactorial_pos _).ne'
  have hsqrt : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.2 Real.pi_pos
  field_simp [hfac, hsqrt]

end BallVolumes

end Papers.arxiv_2204_01077

end
