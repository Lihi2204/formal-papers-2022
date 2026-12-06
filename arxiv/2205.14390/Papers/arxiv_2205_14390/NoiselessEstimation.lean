module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Bonis, Frédéric Chazal, Bertrand
   Michel, Wojciech Reise, "Topological phase estimation method for reparameterized periodic
   functions", arXiv:2205.14390 (v1), https://arxiv.org/abs/2205.14390. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.PersistentHomology.OneDimSublevel.CircleDiagram
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2205_14390.Defs

import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Noiseless Phase Estimation, Realizability, and Degeneracy Bounds (`arXiv:2205.14390v1`)

This module formalizes Sections 2–3 and Appendices A–B of *Topological phase estimation method for
reparameterized periodic functions* by Thomas Bonis, Frédéric Chazal, Bertrand Michel, and Wojciech
Reise (`arXiv:2205.14390v1`), proved under standard Lean axioms:

- Finite local extrema on $[0, 1]$ for continuous $1$-periodic functions
  (`HasFiniteLocalExtremaOn`), shift invariance across $[x_0, x_0 + 1]$, finiteness and
  nonemptiness of `(circleSublevelDiagram f).supp`, positive separation, and the Elder local-minimum
  slot correspondence (Algorithm 1, `alg:persistence`).
- Covering multiplicity homogeneity `circleSublevelDiagram (f (N * ·)) = N •
  circleSublevelDiagram f` (`circleSublevelDiagram_mul_nat_eq`,
  `circleSublevelDiagram_mul_nat_mult`,
  Proposition 1, `prop:periodic_multiplicity` / Appendix A) and $L^\infty$ bottleneck stability on
  $S^1$.
- Noiseless multiplicity-GCD homogeneity $N(f \circ \gamma) = N \cdot N(f)$ (Proposition 2,
  `prop:N`) and non-degeneracy (Definition 1, `def:non_degenerate`).
- Global extremum support containment (Lemma 10, `lem:diagram_of_a_fct`) and periodic sawtooth
  realizability (Lemma 11, `lem:diagram_is_realizable`, Appendix B), yielding both the repaired
  same-diagram non-identifiability theorem and the quotient diagram realizability theorem for
  degenerate functions (Proposition 3, `prop:assumption_is_necessary`).
- The explicit family $f_r$, exact diagram computation (`diagramSeparation (f_r) = min r 1`,
  correcting the paper's `min (r, 1 / 2)` slip), bottleneck distance lower bound to degenerate
  diagrams (Proposition 4, `prop:distance_to_degenerate`), tightness witness for $0 < r \le 1$, and
  exact zero-crossing count (Remark 1).
-/

public section

namespace Papers.arxiv_2205_14390

open AlgebraicTopology

/-! ### Private periodicity and continuity helpers -/

private lemma periodic_fract_eq {f : ℝ → ℝ} (hf : Function.Periodic f 1) (x : ℝ) :
    f (Int.fract x) = f x := by
  have h := (hf.int_mul ⌊x⌋) (Int.fract x)
  rw [mul_one, Int.fract_add_floor] at h
  exact h.symm

private lemma fract_mem_Icc (x : ℝ) : Int.fract x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩

private lemma exists_forall_le_of_periodic {f : ℝ → ℝ} (hf_per : Function.Periodic f 1)
    (hf_cont : Continuous f) : ∃ x₀ ∈ Set.Icc (0 : ℝ) 1, ∀ x, f x ≤ f x₀ := by
  obtain ⟨x₀, hx₀_mem, hx₀⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one) hf_cont.continuousOn
  exact ⟨x₀, hx₀_mem, fun x ↦ periodic_fract_eq hf_per x ▸ hx₀ (fract_mem_Icc x)⟩

private lemma exists_forall_ge_of_periodic {f : ℝ → ℝ} (hf_per : Function.Periodic f 1)
    (hf_cont : Continuous f) : ∃ x₀ ∈ Set.Icc (0 : ℝ) 1, ∀ x, f x₀ ≤ f x := by
  obtain ⟨x₀, hx₀_mem, hx₀⟩ :=
    isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr zero_le_one) hf_cont.continuousOn
  exact ⟨x₀, hx₀_mem, fun x ↦ periodic_fract_eq hf_per x ▸ hx₀ (fract_mem_Icc x)⟩

private lemma continuous_of_periodic_continuousOn_Icc {g : ℝ → ℝ} (hg : Function.Periodic g 1)
    (hc : ContinuousOn g (Set.Icc 0 1)) : Continuous g := by
  refine (Metric.uniformContinuous_iff.mpr fun ε hε ↦ ?_).continuous
  obtain ⟨δ₀, hδ₀, hunif⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hc) (ε / 2) (half_pos hε)
  refine ⟨min (1 / 2) δ₀, lt_min (by norm_num) hδ₀, fun x y hxy ↦ ?_⟩
  have hxy1 : |x - y| < 1 / 2 := by simpa [Real.dist_eq] using hxy.trans_le (min_le_left _ _)
  have hxy2 : |x - y| < δ₀ := by simpa [Real.dist_eq] using hxy.trans_le (min_le_right _ _)
  rw [abs_lt] at hxy1 hxy2
  let u := Int.fract x; let v := Int.fract y
  have hu0 := Int.fract_nonneg x; have hu1 := Int.fract_lt_one x
  have hv0 := Int.fract_nonneg y; have hv1 := Int.fract_lt_one y
  have hg10 : g 1 = g 0 := by have h := hg 0; rwa [zero_add] at h
  rw [← periodic_fract_eq hg x, ← periodic_fract_eq hg y]
  let k : ℤ := ⌊x⌋ - ⌊y⌋
  have hx_fl := Int.fract_add_floor x; have hy_fl := Int.fract_add_floor y
  have hk_eq : (k : ℝ) = (x - y) - (u - v) := by dsimp [k]; push_cast; linarith
  have hk_lt : k < 2 := (Int.cast_lt (R := ℝ)).mp (by push_cast; linarith)
  have hk_gt : -2 < k := (Int.cast_lt (R := ℝ)).mp (by push_cast; linarith)
  have hseam : ∀ {a b : ℝ}, a ∈ Set.Icc (0 : ℝ) 1 → b ∈ Set.Icc (0 : ℝ) 1 →
      a + (1 - b) < δ₀ → dist (g a) (g b) < ε := fun {a b} ha hb hab ↦ by
    have d1 := hunif a ha 0 ⟨le_rfl, zero_le_one⟩
      (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ha.1, hb.2])
    have d2 := hunif 1 ⟨zero_le_one, le_rfl⟩ b hb
      (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ha.1, hb.2])
    have htr := dist_triangle (g a) (g 0) (g b); rw [hg10] at d2; linarith
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = -1) with hk0 | hk1 | hkm1
  · have huv : u - v = x - y := by rw [hk0, Int.cast_zero] at hk_eq; linarith
    exact (hunif u ⟨hu0, hu1.le⟩ v ⟨hv0, hv1.le⟩
      (by rw [Real.dist_eq, huv, abs_lt]; exact hxy2)).trans (half_lt_self hε)
  · have huv : u + (1 - v) = x - y := by rw [hk1, Int.cast_one] at hk_eq; linarith
    exact hseam ⟨hu0, hu1.le⟩ ⟨hv0, hv1.le⟩ (by linarith)
  · have huv : v + (1 - u) = y - x := by rw [hkm1, Int.cast_neg, Int.cast_one] at hk_eq; linarith
    rw [dist_comm]; exact hseam ⟨hv0, hv1.le⟩ ⟨hu0, hu1.le⟩ (by linarith)

private lemma isLocalMin_of_periodic_mul_nat {f : ℝ → ℝ} (hf : Function.Periodic f 1) {N : ℕ}
    (hN : 0 < N) (k : ℤ) {t y : ℝ} (hy : y + (k : ℝ) = (N : ℝ) * t)
    (h : IsLocalMin (fun u ↦ f ((N : ℝ) * u)) t) : IsLocalMin f y := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have ht : Filter.Tendsto (fun z : ℝ ↦ (z + (k : ℝ)) / (N : ℝ)) (nhds y) (nhds t) := by
    rw [show t = (y + (k : ℝ)) / (N : ℝ) by rw [hy]; field_simp [hN0]]
    exact ((continuousAt_id.add continuousAt_const).div_const (N : ℝ)).tendsto
  refine (ht.eventually h).mono fun z hz ↦ ?_
  dsimp only at hz
  rw [show (N : ℝ) * ((z + (k : ℝ)) / (N : ℝ)) = z + (k : ℝ) by field_simp [hN0]] at hz
  have h1 := (hf.int_mul k) z; have h2 := (hf.int_mul k) y
  rw [mul_one] at h1 h2; rwa [h1, ← hy, h2] at hz

private lemma isLocalMax_of_periodic_mul_nat {f : ℝ → ℝ} (hf : Function.Periodic f 1) {N : ℕ}
    (hN : 0 < N) (k : ℤ) {t y : ℝ} (hy : y + (k : ℝ) = (N : ℝ) * t)
    (h : IsLocalMax (fun u ↦ f ((N : ℝ) * u)) t) : IsLocalMax f y := by
  have hfneg : Function.Periodic (-f) 1 := fun x ↦ congrArg Neg.neg (hf x)
  have h' : IsLocalMin (fun u ↦ (-f) ((N : ℝ) * u)) t := h.neg
  have hmax : IsLocalMax (- -f) y := (isLocalMin_of_periodic_mul_nat hfneg hN k hy h').neg
  rwa [neg_neg] at hmax

/-! ### Finite local extrema, circle support finiteness, and Elder pairing -/

/-- Predicate stating that $f : \mathbb{R} \to \mathbb{R}$ has only finitely many local minima or
local maxima relative to $[a, b]$. -/
@[nolint defsWithUnderscore] def HasFiniteLocalExtremaOn (a b : ℝ) (f : ℝ → ℝ) : Prop :=
  {x ∈ Set.Icc a b |
    IsLocalMinOn f (Set.Icc a b) x ∨ IsLocalMaxOn f (Set.Icc a b) x}.Finite

/-- Unfolding characterization of `HasFiniteLocalExtremaOn`. -/
@[simp, grind =]
lemma hasFiniteLocalExtremaOn_iff (a b : ℝ) (f : ℝ → ℝ) :
    HasFiniteLocalExtremaOn a b f ↔
      {x ∈ Set.Icc a b |
        IsLocalMinOn f (Set.Icc a b) x ∨ IsLocalMaxOn f (Set.Icc a b) x}.Finite := by
  rfl

/-- For a $1$-periodic function $f$ with finitely many local extrema on $[0, 1]$, $f$ also has
finitely many local extrema on every unit-length interval $[x_0, x_0 + 1]$. -/
theorem HasFiniteLocalExtremaOn.periodic_shift {f : ℝ → ℝ} (hfin : HasFiniteLocalExtremaOn 0 1 f)
    (hf_per : Function.Periodic f 1) (x₀ : ℝ) :
    HasFiniteLocalExtremaOn x₀ (x₀ + 1) f := by
  let S₀₁ : Set ℝ := {y ∈ Set.Icc 0 1 |
    IsLocalMinOn f (Set.Icc 0 1) y ∨ IsLocalMaxOn f (Set.Icc 0 1) y}
  refine (((Set.finite_singleton (x₀ + 1)).insert x₀).union
    ((hfin.image (fun y : ℝ ↦ y + (⌊x₀⌋ : ℝ))).union
      (hfin.image (fun y : ℝ ↦ y + ((⌊x₀⌋ + 1 : ℤ) : ℝ))))).subset ?_
  intro x ⟨hx, hextr⟩
  rcases eq_or_lt_of_le hx.1 with rfl | hltL
  · exact Or.inl (Set.mem_insert x₀ _)
  · rcases eq_or_lt_of_le hx.2 with rfl | hltR
    · exact Or.inl (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    · right
      have hnhds : nhdsWithin x (Set.Icc x₀ (x₀ + 1)) = nhds x :=
        nhdsWithin_eq_nhds.mpr (Icc_mem_nhds hltL hltR)
      let k : ℤ := ⌊x⌋; let y : ℝ := Int.fract x
      have hy_eq : y + (k : ℝ) = ((1 : ℕ) : ℝ) * x := by
        rw [Nat.cast_one, one_mul]; exact Int.fract_add_floor x
      have hy_extr : IsLocalMinOn f (Set.Icc 0 1) y ∨ IsLocalMaxOn f (Set.Icc 0 1) y := by
        rcases hextr with hmin | hmax
        · rw [IsLocalMinOn, IsMinFilter, hnhds] at hmin
          have hmin' : IsLocalMin (fun u ↦ f (((1 : ℕ) : ℝ) * u)) x := by
            simp only [Nat.cast_one, one_mul]; exact hmin
          exact Or.inl
            ((isLocalMin_of_periodic_mul_nat hf_per Nat.one_pos k hy_eq hmin').isLocalMinOn _)
        · rw [IsLocalMaxOn, IsMaxFilter, hnhds] at hmax
          have hmax' : IsLocalMax (fun u ↦ f (((1 : ℕ) : ℝ) * u)) x := by
            simp only [Nat.cast_one, one_mul]; exact hmax
          exact Or.inr
            ((isLocalMax_of_periodic_mul_nat hf_per Nat.one_pos k hy_eq hmax').isLocalMaxOn _)
      have hyS : y ∈ S₀₁ := ⟨fract_mem_Icc x, hy_extr⟩
      have hk_ge : ⌊x₀⌋ ≤ k := Int.floor_mono hltL.le
      have hk_le : k ≤ ⌊x₀⌋ + 1 := by simpa only [Int.floor_add_one] using Int.floor_mono hltR.le
      rcases (by omega : k = ⌊x₀⌋ ∨ k = ⌊x₀⌋ + 1) with hk0 | hk1
      · exact Or.inl ⟨y, hyS, by rw [← hk0]; rw [Nat.cast_one, one_mul] at hy_eq; exact hy_eq⟩
      · exact Or.inr ⟨y, hyS, by rw [← hk1]; rw [Nat.cast_one, one_mul] at hy_eq; exact hy_eq⟩

/-- Precomposing a $1$-periodic function with $t \mapsto N t$ ($N \ge 1$) preserves finiteness of
local extrema on $[0, 1]$. -/
theorem HasFiniteLocalExtremaOn.comp_mul_nat {f : ℝ → ℝ} (hfin : HasFiniteLocalExtremaOn 0 1 f)
    (hf_per : Function.Periodic f 1) {N : ℕ} (hN : 0 < N) :
    HasFiniteLocalExtremaOn 0 1 (fun t ↦ f ((N : ℝ) * t)) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  refine (((Set.finite_singleton (1 : ℝ)).insert 0).union
    ((Finset.range N).finite_toSet.biUnion fun k _ ↦
      hfin.image (fun y : ℝ ↦ (y + (k : ℝ)) / (N : ℝ)))).subset ?_
  intro t ⟨ht, hextr⟩
  rcases eq_or_lt_of_le ht.1 with rfl | hltL
  · exact Or.inl (Set.mem_insert 0 _)
  · rcases eq_or_lt_of_le ht.2 with rfl | hltR
    · exact Or.inl (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    · right
      have hnhds : nhdsWithin t (Set.Icc 0 1) = nhds t :=
        nhdsWithin_eq_nhds.mpr (Icc_mem_nhds hltL hltR)
      let x : ℝ := (N : ℝ) * t; let k : ℤ := ⌊x⌋; let y : ℝ := Int.fract x
      have hy_eq : y + (k : ℝ) = x := Int.fract_add_floor x
      have hy_extr : IsLocalMinOn f (Set.Icc 0 1) y ∨ IsLocalMaxOn f (Set.Icc 0 1) y := by
        rcases hextr with hmin | hmax
        · rw [IsLocalMinOn, IsMinFilter, hnhds] at hmin
          exact Or.inl ((isLocalMin_of_periodic_mul_nat hf_per hN k hy_eq hmin).isLocalMinOn _)
        · rw [IsLocalMaxOn, IsMaxFilter, hnhds] at hmax
          exact Or.inr ((isLocalMax_of_periodic_mul_nat hf_per hN k hy_eq hmax).isLocalMaxOn _)
      have hx_lt : x < (N : ℝ) := by simpa [x] using mul_lt_mul_of_pos_left hltR hN_pos
      have hk_nonneg : 0 ≤ k := Int.floor_nonneg.mpr (mul_pos hN_pos hltL).le
      have hk_lt_nat : k.toNat < N := by
        have : k < (N : ℤ) := by exact_mod_cast (Int.floor_le x).trans_lt hx_lt
        omega
      refine Set.mem_iUnion.mpr ⟨k.toNat, Set.mem_iUnion.mpr
        ⟨Finset.mem_range.mpr hk_lt_nat, y, ⟨fract_mem_Icc x, hy_extr⟩, ?_⟩⟩
      have hk_cast : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hk_nonneg
      dsimp only; rw [hk_cast, hy_eq]; dsimp [x]; field_simp [hN_pos.ne']

/-- Every continuous $1$-periodic function with finitely many local extrema on $[0, 1]$ is
nonconstant, satisfying $\inf_{\mathbb{R}} f < \sup_{\mathbb{R}} f$. -/
theorem sInf_lt_sSup_range_of_finite_localExtrema {f : ℝ → ℝ} (hf_per : Function.Periodic f 1)
    (hf_cont : Continuous f) (hfin : HasFiniteLocalExtremaOn 0 1 f) :
    sInf (Set.range f) < sSup (Set.range f) := by
  obtain ⟨xmin, _, hxmin⟩ := exists_forall_ge_of_periodic hf_per hf_cont
  obtain ⟨xmax, _, hxmax⟩ := exists_forall_le_of_periodic hf_per hf_cont
  rcases eq_or_lt_of_le (hxmin xmax) with heq | hlt
  · exfalso
    refine not_const_Icc_of_finite_localExtrema hfin le_rfl zero_lt_one le_rfl fun x _ ↦ ?_
    have hconst : ∀ y, f y = f xmax := fun y ↦ le_antisymm (hxmax y) (heq ▸ hxmin y)
    rw [hconst x, hconst 0]
  · exact lt_of_le_of_lt
      (csInf_le ⟨f xmin, by rintro _ ⟨y, rfl⟩; exact hxmin y⟩ ⟨xmin, rfl⟩)
      (hlt.trans_le (le_csSup ⟨f xmax, by rintro _ ⟨y, rfl⟩; exact hxmax y⟩ ⟨xmax, rfl⟩))

/-- The off-diagonal support of `circleSublevelDiagram f` is finite whenever $f$ is continuous,
$1$-periodic, and has finitely many local extrema on $[0, 1]$. -/
theorem finite_supp_circleSublevelDiagram {f : ℝ → ℝ} (hf_per : Function.Periodic f 1)
    (hf_cont : Continuous f) (hfin : HasFiniteLocalExtremaOn 0 1 f) :
    (circleSublevelDiagram f).supp.Finite := by
  obtain ⟨x₀, _, hx₀⟩ := exists_forall_le_of_periodic hf_per hf_cont
  rw [circleSublevelDiagram_eq_sublevelDiagram_of_forall_le hf_per hf_cont hx₀]
  obtain ⟨n, z, _, hz0, hzn, hz, _, hf_seg⟩ := exists_strictMono_partition_of_finite_localExtrema
    (by linarith : x₀ < x₀ + 1) hf_cont.continuousOn (hfin.periodic_shift hf_per x₀)
  rw [sublevelDiagram_eq_gridDiagram_of_piecewiseMonotone (by linarith) hf_cont.continuousOn
    hz0 hzn hz.monotone fun j ↦ (hf_seg j).imp StrictMonoOn.monotoneOn StrictAntiOn.antitoneOn]
  exact finite_supp_gridDiagram (f ∘ z)

/-- The off-diagonal support of `circleSublevelDiagram f` is nonempty whenever $f$ is continuous,
$1$-periodic, and has finitely many local extrema on $[0, 1]$. -/
theorem nonempty_supp_circleSublevelDiagram {f : ℝ → ℝ} (hf_per : Function.Periodic f 1)
    (hf_cont : Continuous f) (hfin : HasFiniteLocalExtremaOn 0 1 f) :
    (circleSublevelDiagram f).supp.Nonempty :=
  ⟨(sInf (Set.range f), sSup (Set.range f)),
    min_max_mem_supp_circleSublevelDiagram hf_per hf_cont
      (sInf_lt_sSup_range_of_finite_localExtrema hf_per hf_cont hfin)⟩

/-- Every continuous $1$-periodic function with finitely many local extrema on $[0, 1]$ has
strictly positive separation constant `0 < diagramSeparation (circleSublevelDiagram f)`. -/
theorem diagramSeparation_pos_circleSublevelDiagram {f : ℝ → ℝ} (hf_per : Function.Periodic f 1)
    (hf_cont : Continuous f) (hfin : HasFiniteLocalExtremaOn 0 1 f) :
    0 < diagramSeparation (circleSublevelDiagram f) :=
  diagramSeparation_pos_of_finite_nonempty
    (finite_supp_circleSublevelDiagram hf_per hf_cont hfin)
    (nonempty_supp_circleSublevelDiagram hf_per hf_cont hfin)

/-- Elder pairing on $S^1$: cutting at a global maximizer $x_0$, the multiplicity of $p$ in
`circleSublevelDiagram f` equals the number of local minima in `LocalMinSet x₀ (x₀ + 1) f`
whose Elder pair equals $p$. -/
theorem card_localMin_eq_mult_circleSublevelDiagram {f : ℝ → ℝ} (hf_per : Function.Periodic f 1)
    (hf_cont : Continuous f) (hfin : HasFiniteLocalExtremaOn 0 1 f) {x₀ : ℝ}
    (hx₀ : ∀ x, f x ≤ f x₀) (p : ℝ × ℝ) :
    Nat.card {c : LocalMinSet x₀ (x₀ + 1) f //
        (f c.1, deathOfLocalMin x₀ (x₀ + 1) f c) = p} =
      (circleSublevelDiagram f).mult p := by
  rw [circleSublevelDiagram_eq_sublevelDiagram_of_forall_le hf_per hf_cont hx₀]
  exact card_localMin_eq_mult_sublevelDiagram (by linarith) hf_cont.continuousOn
    (hfin.periodic_shift hf_per x₀) p

/-- Every local minimum pair $(f(c), \mathrm{deathOfLocalMin}(x_0, x_0 + 1, f, c))$ at a global
maximizer cut $x_0$ lies in `(circleSublevelDiagram f).supp`. -/
theorem localMin_mem_supp_circleSublevelDiagram {f : ℝ → ℝ} (hf_per : Function.Periodic f 1)
    (hf_cont : Continuous f) (hfin : HasFiniteLocalExtremaOn 0 1 f) {x₀ : ℝ}
    (hx₀ : ∀ x, f x ≤ f x₀) (c : LocalMinSet x₀ (x₀ + 1) f) :
    (f c.1, deathOfLocalMin x₀ (x₀ + 1) f c) ∈ (circleSublevelDiagram f).supp := by
  rw [circleSublevelDiagram_eq_sublevelDiagram_of_forall_le hf_per hf_cont hx₀]
  exact localMin_mem_supp_sublevelDiagram (by linarith) hf_cont.continuousOn
    (hfin.periodic_shift hf_per x₀) c

/-- Bijection between `LocalMinSet x₀ (x₀ + 1) f` at a global maximizer cut $x_0$ and the slots
`(circleSublevelDiagram f).Slot`, matching each local minimum $c$ to its Elder birth-death pair
$(f(c), \mathrm{deathOfLocalMin}(x_0, x_0 + 1, f, c))$. -/
theorem exists_bijection_localMin_slots_circleSublevelDiagram {f : ℝ → ℝ}
    (hf_per : Function.Periodic f 1) (hf_cont : Continuous f) (hfin : HasFiniteLocalExtremaOn 0 1 f)
    {x₀ : ℝ} (hx₀ : ∀ x, f x ≤ f x₀) :
    ∃ e : LocalMinSet x₀ (x₀ + 1) f ≃ (circleSublevelDiagram f).Slot,
      ∀ c : LocalMinSet x₀ (x₀ + 1) f,
        (circleSublevelDiagram f).point (e c) = (f c.1, deathOfLocalMin x₀ (x₀ + 1) f c) := by
  rw [circleSublevelDiagram_eq_sublevelDiagram_of_forall_le hf_per hf_cont hx₀]
  exact exists_bijection_localMin_slots (by linarith) hf_cont.continuousOn
    (hfin.periodic_shift hf_per x₀)

/-- Specialization of `exists_bijection_localMin_slots_circleSublevelDiagram` when $0$ maximizes $f$
on $[0, 1]$. -/
theorem exists_bijection_localMin_slots_circleSublevelDiagram_zero_one {f : ℝ → ℝ}
    (hf_per : Function.Periodic f 1) (hf_cont : Continuous f) (hfin : HasFiniteLocalExtremaOn 0 1 f)
    (h0 : ∀ x ∈ Set.Icc 0 1, f x ≤ f 0) :
    ∃ e : LocalMinSet 0 1 f ≃ (circleSublevelDiagram f).Slot,
      ∀ c : LocalMinSet 0 1 f,
        (circleSublevelDiagram f).point (e c) = (f c.1, deathOfLocalMin 0 1 f c) := by
  rw [circleSublevelDiagram_eq_sublevelDiagram_zero_one hf_per hf_cont h0]
  exact exists_bijection_localMin_slots zero_lt_one hf_cont.continuousOn hfin

/-! ### Covering multiplicity law (Proposition 1, `prop:periodic_multiplicity`) and stability -/

/-- **Degree-$N$ covering multiplicity law**: for a continuous $1$-periodic function $f$ and
$N \in \mathbb{N}$, the circle persistence diagram of $t \mapsto f(Nt)$ equals $N \cdot D(\bar{f})$.
-/
theorem circleSublevelDiagram_mul_nat_eq {f : ℝ → ℝ} (hf_per : Function.Periodic f 1)
    (hf_cont : Continuous f) (N : ℕ) :
    circleSublevelDiagram (fun t ↦ f ((N : ℝ) * t)) = N • circleSublevelDiagram f :=
  circleSublevelDiagram_mul_nat hf_per hf_cont N

/-- Pointwise multiplicity homogeneity for circle sublevel diagrams: every point
$p \in \mathbb{R}^2$ has multiplicity $N \cdot \langle p \rangle_f$ in the diagram of
$t \mapsto f(N t)$. -/
theorem circleSublevelDiagram_mul_nat_mult {f : ℝ → ℝ} (hf_per : Function.Periodic f 1)
    (hf_cont : Continuous f) (N : ℕ) (p : ℝ × ℝ) :
    (circleSublevelDiagram (fun t ↦ f ((N : ℝ) * t))).mult p =
      N * (circleSublevelDiagram f).mult p := by
  have hdiag : circleSublevelDiagram (fun t ↦ f ((N : ℝ) * t)) =
      N • circleSublevelDiagram f :=
    circleSublevelDiagram_mul_nat_eq hf_per hf_cont N
  rw [hdiag]
  rw [LocallyFiniteDiagram.smul_nat_mult]

/-- Global $L^\infty$ bottleneck stability of `circleSublevelDiagram`. -/
theorem isBottleneckMatched_circleSublevelDiagram_of_abs_sub_le {f g : ℝ → ℝ} {ε : ℝ}
    (hf_per : Function.Periodic f 1) (hf_cont : Continuous f)
    (hg_per : Function.Periodic g 1) (hg_cont : Continuous g)
    (hε : 0 ≤ ε) (hfg : ∀ x, |f x - g x| ≤ ε) :
    IsBottleneckMatched (circleSublevelDiagram f) (circleSublevelDiagram g) ε :=
  isBottleneckMatched_circleSublevelDiagram hf_per hf_cont hg_per hg_cont hε hfg

/-! ### Noiseless GCD homogeneity (Proposition 2, `prop:N`) and non-degeneracy
(Definition 1, `def:non_degenerate`) -/

/-- A $1$-periodic function $f : \mathbb{R} \to \mathbb{R}$ is non-degenerate when
$N(\bar{f}) = \gcd\{\langle p \rangle_f \mid p \in \mathrm{supp}(D(f))\} = 1$. -/
@[nolint defsWithUnderscore] noncomputable def IsNonDegeneratePeriodic (f : ℝ → ℝ) : Prop :=
  diagramGcd (circleSublevelDiagram f) = 1

/-- Unfolding characterization of `IsNonDegeneratePeriodic`. -/
@[simp, grind =]
lemma isNonDegeneratePeriodic_iff (f : ℝ → ℝ) :
    IsNonDegeneratePeriodic f ↔ diagramGcd (circleSublevelDiagram f) = 1 := by
  rfl

/-- Any degenerate $1$-periodic function has diagram multiplicity GCD at least $2$. -/
lemma two_le_diagramGcd_of_not_isNonDegeneratePeriodic {f : ℝ → ℝ}
    (h : ¬ IsNonDegeneratePeriodic f) :
    2 ≤ diagramGcd (circleSublevelDiagram f) := by
  have hpos := diagramGcd_pos (circleSublevelDiagram f)
  rw [isNonDegeneratePeriodic_iff] at h; omega

/-- Uniform $N$-period rescaling multiplies `diagramGcd` by $N$ for $N \ge 1$. -/
theorem diagramGcd_circleSublevelDiagram_mul_nat {f : ℝ → ℝ} (hf_per : Function.Periodic f 1)
    (hf_cont : Continuous f) (hfin : HasFiniteLocalExtremaOn 0 1 f) {N : ℕ} (hN : 0 < N) :
    diagramGcd (circleSublevelDiagram (fun t ↦ f ((N : ℝ) * t))) =
      N * diagramGcd (circleSublevelDiagram f) := by
  rw [circleSublevelDiagram_mul_nat hf_per hf_cont N]
  exact diagramGcd_smul_nat hN (nonempty_supp_circleSublevelDiagram hf_per hf_cont hfin)
    (finite_supp_circleSublevelDiagram hf_per hf_cont hfin)

/-- **Homogeneity of $N(f \circ \gamma)$**: if $f$ is continuous $1$-periodic with finitely many
local extrema on $[0, 1]$, $\gamma : [0, 1] \to [0, N]$ is a reparametrization, and $g$ is a
$1$-periodic function agreeing with $f \circ \gamma$ on $[0, 1]$, then $g$ is continuous and
$N(g) = N \cdot N(f)$. -/
theorem diagramGcd_circleSublevelDiagram_comp_reparam {f γ g : ℝ → ℝ} {N : ℕ}
    (hf_per : Function.Periodic f 1) (hf_cont : Continuous f) (hfin : HasFiniteLocalExtremaOn 0 1 f)
    (hγ : IsReparametrization γ N) (hg_per : Function.Periodic g 1)
    (hg_eq : ∀ t ∈ Set.Icc 0 1, g t = f (γ t)) :
    Continuous g ∧
      diagramGcd (circleSublevelDiagram g) = N * diagramGcd (circleSublevelDiagram f) := by
  obtain ⟨hg_cont, hdiag⟩ := circleSublevelDiagram_comp_reparam hf_per hf_cont hγ.pos
    hγ.strictMonoOn hγ.continuousOn hγ.map_zero hγ.map_one hg_eq hg_per
  refine ⟨hg_cont, ?_⟩
  rw [hdiag]
  exact diagramGcd_smul_nat hγ.pos (nonempty_supp_circleSublevelDiagram hf_per hf_cont hfin)
    (finite_supp_circleSublevelDiagram hf_per hf_cont hfin)

/-- When $f$ is non-degenerate, multiplicity-GCD homogeneity yields exact recovery $N(g) = N$. -/
theorem diagramGcd_circleSublevelDiagram_comp_reparam_of_nonDegenerate {f γ g : ℝ → ℝ} {N : ℕ}
    (hf_per : Function.Periodic f 1) (hf_cont : Continuous f) (hfin : HasFiniteLocalExtremaOn 0 1 f)
    (hf_nd : IsNonDegeneratePeriodic f) (hγ : IsReparametrization γ N)
    (hg_per : Function.Periodic g 1) (hg_eq : ∀ t ∈ Set.Icc 0 1, g t = f (γ t)) :
    diagramGcd (circleSublevelDiagram g) = N := by
  obtain ⟨_, heq⟩ := diagramGcd_circleSublevelDiagram_comp_reparam hf_per hf_cont hfin hγ hg_per
    hg_eq
  rw [heq, (isNonDegeneratePeriodic_iff f).mp hf_nd, mul_one]

/-- Interval multiplicity-GCD homogeneity when $f(0)$ is a global maximum of $f$ on $[0, 1]$:
`diagramGcd (sublevelDiagram 0 1 (f ∘ γ)) = N * diagramGcd (sublevelDiagram 0 1 f)`. -/
theorem diagramGcd_sublevelDiagram_zero_one_comp_reparam {f γ : ℝ → ℝ} {N : ℕ}
    (hf_per : Function.Periodic f 1) (hf_cont : Continuous f) (hfin : HasFiniteLocalExtremaOn 0 1 f)
    (h0 : ∀ x ∈ Set.Icc 0 1, f x ≤ f 0) (hγ : IsReparametrization γ N) :
    diagramGcd (sublevelDiagram 0 1 (f ∘ γ)) = N * diagramGcd (sublevelDiagram 0 1 f) := by
  have hN_nonneg : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hcomp : sublevelDiagram 0 1 (f ∘ γ) = N • sublevelDiagram 0 1 f := by
    rw [sublevelDiagram_comp_monotoneOn zero_le_one hN_nonneg hf_cont.continuousOn hγ.continuousOn
      hγ.strictMonoOn.monotoneOn hγ.map_zero hγ.map_one]
    have hmul_eq : sublevelDiagram 0 1 (fun t ↦ f ((N : ℝ) * t)) = sublevelDiagram 0 (N : ℝ) f :=
      sublevelDiagram_comp_monotoneOn zero_le_one hN_nonneg hf_cont.continuousOn
        (continuous_const.mul continuous_id).continuousOn
        (fun _ _ _ _ h ↦ mul_le_mul_of_nonneg_left h hN_nonneg) (mul_zero _) (mul_one _)
    have hmul_per : Function.Periodic (fun t ↦ f ((N : ℝ) * t)) 1 := fun t ↦ by
      dsimp only; rw [mul_add, mul_one]
      have hn := (hf_per.nat_mul N) ((N : ℝ) * t); rwa [mul_one] at hn
    have hmul_max : ∀ t ∈ Set.Icc 0 1, f ((N : ℝ) * t) ≤ f ((N : ℝ) * 0) := fun t _ ↦ by
      rw [mul_zero, ← periodic_fract_eq hf_per ((N : ℝ) * t)]; exact h0 _ (fract_mem_Icc _)
    rw [← hmul_eq, ← circleSublevelDiagram_eq_sublevelDiagram_zero_one hmul_per
        (hf_cont.comp (continuous_const.mul continuous_id)) hmul_max,
      ← circleSublevelDiagram_eq_sublevelDiagram_zero_one hf_per hf_cont h0,
      circleSublevelDiagram_mul_nat hf_per hf_cont N]
  rw [hcomp, ← circleSublevelDiagram_eq_sublevelDiagram_zero_one hf_per hf_cont h0]
  exact diagramGcd_smul_nat hγ.pos (nonempty_supp_circleSublevelDiagram hf_per hf_cont hfin)
    (finite_supp_circleSublevelDiagram hf_per hf_cont hfin)

/-- Under non-degeneracy of $f$ and $f(x) \le f(0)$, `diagramGcd (sublevelDiagram 0 1 (f ∘ γ)) =
N`. -/
theorem diagramGcd_sublevelDiagram_zero_one_comp_reparam_of_nonDegenerate {f γ : ℝ → ℝ} {N : ℕ}
    (hf_per : Function.Periodic f 1) (hf_cont : Continuous f) (hfin : HasFiniteLocalExtremaOn 0 1 f)
    (hf_nd : IsNonDegeneratePeriodic f) (h0 : ∀ x ∈ Set.Icc 0 1, f x ≤ f 0)
    (hγ : IsReparametrization γ N) :
    diagramGcd (sublevelDiagram 0 1 (f ∘ γ)) = N := by
  rw [diagramGcd_sublevelDiagram_zero_one_comp_reparam hf_per hf_cont hfin h0 hγ,
    ← circleSublevelDiagram_eq_sublevelDiagram_zero_one hf_per hf_cont h0,
    (isNonDegeneratePeriodic_iff f).mp hf_nd, mul_one]

/-! ### Global extremum containment (Lemma 10, `lem:diagram_of_a_fct`) and realizability
(Lemma 11, `lem:diagram_is_realizable`) -/

/-- **Extremum support and bounding rectangle (interval form)**: for a nonconstant continuous
function $f$ on $[a, b]$ ($a \le b$), $(\inf_{[a,b]} f, \sup_{[a,b]} f)$ belongs to the support of
`sublevelDiagram a b f`, and every point in `(sublevelDiagram a b f).supp` lies inside
$[\inf_{[a,b]} f, \sup_{[a,b]} f]^2$. -/
theorem min_max_mem_supp_and_bounds_sublevelDiagram {a b : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) (hlt : sInf (f '' Set.Icc a b) < sSup (f '' Set.Icc a b)) :
    (sInf (f '' Set.Icc a b), sSup (f '' Set.Icc a b)) ∈ (sublevelDiagram a b f).supp ∧
      ∀ p ∈ (sublevelDiagram a b f).supp,
        sInf (f '' Set.Icc a b) ≤ p.1 ∧ p.2 ≤ sSup (f '' Set.Icc a b) :=
  ⟨min_max_mem_supp_sublevelDiagram hab hf hlt,
    fun _ hp ↦ supp_sublevelDiagram_subset_Icc hab hf hp⟩

/-- **Extremum support and bounding rectangle (circle form)**: for a nonconstant continuous
$1$-periodic function $f$, $(\inf_{\mathbb{R}} f, \sup_{\mathbb{R}} f)$ belongs to
`(circleSublevelDiagram f).supp`, and every point in `(circleSublevelDiagram f).supp` lies inside
$[\inf_{\mathbb{R}} f, \sup_{\mathbb{R}} f]^2$. -/
theorem min_max_mem_supp_and_bounds_circleSublevelDiagram {f : ℝ → ℝ}
    (hf_per : Function.Periodic f 1) (hf_cont : Continuous f)
    (hlt : sInf (Set.range f) < sSup (Set.range f)) :
    (sInf (Set.range f), sSup (Set.range f)) ∈ (circleSublevelDiagram f).supp ∧
      ∀ p ∈ (circleSublevelDiagram f).supp,
        sInf (Set.range f) ≤ p.1 ∧ p.2 ≤ sSup (Set.range f) :=
  ⟨min_max_mem_supp_circleSublevelDiagram hf_per hf_cont hlt,
    fun _ hp ↦ supp_circleSublevelDiagram_subset_Icc hf_per hf_cont hp⟩

/-- Specialization of `min_max_mem_supp_and_bounds_circleSublevelDiagram` when $f$ has finitely
many local extrema on $[0, 1]$. -/
theorem min_max_mem_supp_and_bounds_circleSublevelDiagram_of_finite_localExtrema {f : ℝ → ℝ}
    (hf_per : Function.Periodic f 1) (hf_cont : Continuous f)
    (hfin : HasFiniteLocalExtremaOn 0 1 f) :
    (sInf (Set.range f), sSup (Set.range f)) ∈ (circleSublevelDiagram f).supp ∧
      ∀ p ∈ (circleSublevelDiagram f).supp,
        sInf (Set.range f) ≤ p.1 ∧ p.2 ≤ sSup (Set.range f) :=
  min_max_mem_supp_and_bounds_circleSublevelDiagram hf_per hf_cont
    (sInf_lt_sSup_range_of_finite_localExtrema hf_per hf_cont hfin)

/-- **Periodic diagram realizability (general form)**: every finite-support persistence diagram
$D$ containing a bounding extremum pair $(b_0, d_0) \in \mathrm{supp}(D)$ is realized
simultaneously as `sublevelDiagram 0 1 f` and `circleSublevelDiagram f` for a continuous
$1$-periodic piecewise-linear function $f : \mathbb{R} \to [b_0, d_0]$ with finitely many local
extrema on $[0, 1]$ and $f(0) = f(1) = d_0$. -/
theorem diagram_is_realizable {D : LocallyFiniteDiagram} (hfin : D.supp.Finite) {b₀ d₀ : ℝ}
    (hp₀ : (b₀, d₀) ∈ D.supp) (hbnd : ∀ p ∈ D.supp, b₀ ≤ p.1 ∧ p.2 ≤ d₀) :
    ∃ f : ℝ → ℝ, Function.Periodic f 1 ∧ Continuous f ∧ HasFiniteLocalExtremaOn 0 1 f ∧
      f 0 = d₀ ∧ f 1 = d₀ ∧ (∀ x, b₀ ≤ f x ∧ f x ≤ d₀) ∧
      sublevelDiagram 0 1 f = D ∧ circleSublevelDiagram f = D :=
  exists_periodic_realizing_diagram hfin hp₀ hbnd

/-- Characterization of having a unique most persistent slot in $D$ at $(b_0, d_0)$ as
`(b₀, d₀) ∈ D.supp ∧ D.mult (b₀, d₀) = 1` together with strictly smaller persistence for all
other support points. -/
theorem exists_unique_most_persistent_slot_iff (D : LocallyFiniteDiagram) (b₀ d₀ : ℝ) :
    (∃ s : D.Slot, D.point s = (b₀, d₀) ∧
      ∀ t : D.Slot, t ≠ s → (D.point t).2 - (D.point t).1 < d₀ - b₀) ↔
      (b₀, d₀) ∈ D.supp ∧ D.mult (b₀, d₀) = 1 ∧
        ∀ p ∈ D.supp, p ≠ (b₀, d₀) → p.2 - p.1 < d₀ - b₀ := by
  constructor
  · rintro ⟨s, hs, hstrict⟩
    have hp₀ : (b₀, d₀) ∈ D.supp := hs ▸ D.point_mem_supp s
    refine ⟨hp₀, ?_, fun p hp hne ↦
      hstrict ⟨p, ⟨0, hp⟩⟩ (fun hts ↦ hne ((congrArg D.point hts).trans hs))⟩
    rcases s with ⟨p, k⟩; change p = (b₀, d₀) at hs; subst hs
    have hk_eq : ∀ j : Fin (D.mult (b₀, d₀)), j = k := fun j ↦ by
      by_contra hne
      have hlt := hstrict ⟨(b₀, d₀), j⟩ fun heq ↦
        hne (Fin.ext (Fin.mk.inj (eq_of_heq (Sigma.ext_iff.mp heq).2)))
      exact lt_irrefl _ hlt
    have hle1 : D.mult (b₀, d₀) ≤ 1 := by
      by_contra hgt; push Not at hgt
      have h01 : (0 : ℕ) = 1 := congrArg Fin.val
        ((hk_eq ⟨0, by omega⟩).trans (hk_eq ⟨1, by omega⟩).symm)
      omega
    exact Nat.le_antisymm hle1 hp₀
  · rintro ⟨hp₀, _, hstrict⟩
    refine ⟨⟨(b₀, d₀), ⟨0, hp₀⟩⟩, rfl, fun ⟨p, k⟩ hne ↦ ?_⟩
    by_cases hp : p = (b₀, d₀)
    · subst hp; exfalso; apply hne
      have hk0 : k = ⟨0, hp₀⟩ := Fin.ext (by have := k.2; omega); subst hk0; rfl
    · exact hstrict p (Fin.pos k) hp

/-- **Periodic diagram realizability (unique-maximum-persistence form)**: if $D$ has finite
off-diagonal support, lies in $[b_0, d_0]^2$, and has a unique most persistent slot at
$(b_0, d_0)$, then $D$ is realized by a continuous $1$-periodic function with finitely many local
extrema on $[0, 1]$ and $f(0) = f(1) = d_0$. -/
theorem diagram_is_realizable_of_unique_max_pers {D : LocallyFiniteDiagram} (hfin : D.supp.Finite)
    {b₀ d₀ : ℝ}
    (huniq : ∃ s : D.Slot, D.point s = (b₀, d₀) ∧
      ∀ t : D.Slot, t ≠ s → (D.point t).2 - (D.point t).1 < d₀ - b₀)
    (hbnd : ∀ p ∈ D.supp, b₀ ≤ p.1 ∧ p.2 ≤ d₀) :
    ∃ f : ℝ → ℝ, Function.Periodic f 1 ∧ Continuous f ∧ HasFiniteLocalExtremaOn 0 1 f ∧
      f 0 = d₀ ∧ f 1 = d₀ ∧ (∀ x, b₀ ≤ f x ∧ f x ≤ d₀) ∧
      sublevelDiagram 0 1 f = D ∧ circleSublevelDiagram f = D :=
  exists_periodic_realizing_diagram hfin
    ((exists_unique_most_persistent_slot_iff D b₀ d₀).mp huniq).1 hbnd

/-! ### Necessity of non-degeneracy (Proposition 3, `prop:assumption_is_necessary`, App B) -/

private def quotientDiagram (D : LocallyFiniteDiagram) (k : ℕ) : LocallyFiniteDiagram where
  mult p := D.mult p / k
  lt_of_mult_pos p hp := D.lt_of_mult_pos p (Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hp)
  finite_pers_gt ε hε := (D.finite_pers_gt ε hε).subset fun p ⟨hpers, hp⟩ ↦
    ⟨hpers, Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hp⟩

private lemma smul_quotientDiagram {D : LocallyFiniteDiagram} {k : ℕ} (hdvd : ∀ p, k ∣ D.mult p) :
    k • quotientDiagram D k = D := by
  ext p; change k * (D.mult p / k) = D.mult p; exact Nat.mul_div_cancel' (hdvd p)

private lemma supp_quotientDiagram {D : LocallyFiniteDiagram} {k : ℕ} (hk : 0 < k)
    (hdvd : ∀ p, k ∣ D.mult p) : (quotientDiagram D k).supp = D.supp := by
  ext p; simp only [LocallyFiniteDiagram.mem_supp_iff]; change 0 < D.mult p / k ↔ 0 < D.mult p
  refine ⟨fun h ↦ Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at h, fun h ↦ ?_⟩
  rcases hdvd p with ⟨m, hm⟩; rw [hm, Nat.mul_div_cancel_left m hk]
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos <;> [omega; exact hm_pos]

/-- **Quotient diagram realizability**: for any continuous $1$-periodic function $f$ with finitely
many local extrema on $[0, 1]$, letting $N_f = N(f)$, the quotient persistence diagram $D(f) / N_f$
is realized by a non-degenerate continuous $1$-periodic function $g_0$ with finitely many local
extrema on $[0, 1]$ satisfying $g_0(x) \le g_0(0)$ for all $x$ and
`circleSublevelDiagram f = N_f • circleSublevelDiagram g₀`. -/
theorem quotient_diagram_realizability {f : ℝ → ℝ} (hf_per : Function.Periodic f 1)
    (hf_cont : Continuous f) (hfin : HasFiniteLocalExtremaOn 0 1 f) :
    let N_f := diagramGcd (circleSublevelDiagram f)
    ∃ g₀ : ℝ → ℝ, Function.Periodic g₀ 1 ∧ Continuous g₀ ∧ HasFiniteLocalExtremaOn 0 1 g₀ ∧
      IsNonDegeneratePeriodic g₀ ∧ (∀ x, g₀ x ≤ g₀ 0) ∧
      circleSublevelDiagram f = N_f • circleSublevelDiagram g₀ ∧
      sublevelDiagram 0 1 g₀ = circleSublevelDiagram g₀ := by
  intro N_f; let D_f := circleSublevelDiagram f
  have hN_pos : 0 < N_f := diagramGcd_pos D_f
  have hdvd : ∀ p, N_f ∣ D_f.mult p := diagramGcd_dvd_mult D_f
  have hDq_supp : (quotientDiagram D_f N_f).supp = D_f.supp := supp_quotientDiagram hN_pos hdvd
  obtain ⟨hmem_f, hbnd_f⟩ :=
    min_max_mem_supp_and_bounds_circleSublevelDiagram_of_finite_localExtrema hf_per hf_cont hfin
  obtain ⟨g₀, hg₀_per, hg₀_cont, hg₀_fin, hg₀_0, _, hg₀_bdd, hg₀_sub, hg₀_circ⟩ :=
    exists_periodic_realizing_diagram
      (hDq_supp ▸ finite_supp_circleSublevelDiagram hf_per hf_cont hfin)
      (hDq_supp ▸ hmem_f) fun p hp ↦ hbnd_f p (hDq_supp ▸ hp)
  have hsmul : D_f = N_f • circleSublevelDiagram g₀ := hg₀_circ ▸ (smul_quotientDiagram hdvd).symm
  have hg₀_nd : IsNonDegeneratePeriodic g₀ := by
    rw [isNonDegeneratePeriodic_iff]
    have hgcd := diagramGcd_smul_nat hN_pos
      (nonempty_supp_circleSublevelDiagram hg₀_per hg₀_cont hg₀_fin)
      (finite_supp_circleSublevelDiagram hg₀_per hg₀_cont hg₀_fin)
    rw [← hsmul] at hgcd
    exact Nat.eq_of_mul_eq_mul_left hN_pos ((mul_one N_f).trans hgcd).symm
  exact ⟨g₀, hg₀_per, hg₀_cont, hg₀_fin, hg₀_nd, fun x ↦ (hg₀_bdd x).2.trans hg₀_0.symm.le,
    hsmul, hg₀_sub.trans hg₀_circ.symm⟩

/-- **Same-diagram non-identifiability (repaired periodic form)**: for any continuous $1$-periodic
function $f$ with finitely many local extrema on $[0, 1]$, letting $N_f = N(f)$, there exists a
continuous $(1 / N_f)$-periodic (hence $1$-periodic) function $g$ with finitely many local extrema
on $[0, 1]$ and the exact same persistence diagram
`circleSublevelDiagram g = circleSublevelDiagram f` (and
`sublevelDiagram 0 1 g = circleSublevelDiagram f`). -/
theorem same_diagram_non_identifiability {f : ℝ → ℝ} (hf_per : Function.Periodic f 1)
    (hf_cont : Continuous f) (hfin : HasFiniteLocalExtremaOn 0 1 f) :
    let N_f := diagramGcd (circleSublevelDiagram f)
    ∃ g : ℝ → ℝ, Function.Periodic g (1 / (N_f : ℝ)) ∧ Function.Periodic g 1 ∧
      Continuous g ∧ HasFiniteLocalExtremaOn 0 1 g ∧
      circleSublevelDiagram g = circleSublevelDiagram f ∧
      sublevelDiagram 0 1 g = circleSublevelDiagram f := by
  intro N_f
  obtain ⟨g₀, hg₀_per, hg₀_cont, hg₀_fin, _, hg₀_max, hsmul, _⟩ :=
    quotient_diagram_realizability hf_per hf_cont hfin
  have hN_pos : 0 < N_f := diagramGcd_pos (circleSublevelDiagram f)
  let g : ℝ → ℝ := fun t ↦ g₀ ((N_f : ℝ) * t)
  have hg_per_frac : Function.Periodic g (1 / (N_f : ℝ)) := fun t ↦ by
    dsimp [g]; rw [mul_add, mul_one_div_cancel (Nat.cast_ne_zero.mpr hN_pos.ne')]; exact hg₀_per _
  have hg_per_one : Function.Periodic g 1 := fun t ↦ by
    dsimp [g]; rw [mul_add, mul_one]
    have hn := (hg₀_per.nat_mul N_f) ((N_f : ℝ) * t); rwa [mul_one] at hn
  have hg_cont : Continuous g := hg₀_cont.comp (continuous_const.mul continuous_id)
  have hg_circ : circleSublevelDiagram g = circleSublevelDiagram f := by
    rw [show g = fun t ↦ g₀ ((N_f : ℝ) * t) from rfl,
      circleSublevelDiagram_mul_nat hg₀_per hg₀_cont N_f, ← hsmul]
  have hg_sub : sublevelDiagram 0 1 g = circleSublevelDiagram f := by
    rw [← circleSublevelDiagram_eq_sublevelDiagram_zero_one hg_per_one hg_cont
        fun x _ ↦ by dsimp [g]; rw [mul_zero]; exact hg₀_max _, hg_circ]
  exact ⟨g, hg_per_frac, hg_per_one, hg_cont, hg₀_fin.comp_mul_nat hg₀_per hN_pos, hg_circ,
    hg_sub⟩

/-- Degenerate-case non-identifiability corollary: when $f$ is degenerate
(`2 ≤ diagramGcd (circleSublevelDiagram f)`), there is a strictly sub-unit-periodic
($T = 1 / N(f) < 1$) continuous function $g$ sharing the exact same circle and interval persistence
diagram as $f$. -/
theorem prop_assumption_is_necessary_degenerate {f : ℝ → ℝ} (hf_per : Function.Periodic f 1)
    (hf_cont : Continuous f) (hfin : HasFiniteLocalExtremaOn 0 1 f)
    (hdeg : ¬ IsNonDegeneratePeriodic f) :
    let N_f := diagramGcd (circleSublevelDiagram f)
    0 < 1 / (N_f : ℝ) ∧ 1 / (N_f : ℝ) < 1 ∧
      ∃ g : ℝ → ℝ, Function.Periodic g (1 / (N_f : ℝ)) ∧ Function.Periodic g 1 ∧
        Continuous g ∧ HasFiniteLocalExtremaOn 0 1 g ∧
        circleSublevelDiagram g = circleSublevelDiagram f ∧
        sublevelDiagram 0 1 g = circleSublevelDiagram f := by
  intro N_f
  have hge2 : 2 ≤ N_f := two_le_diagramGcd_of_not_isNonDegeneratePeriodic hdeg
  have hN_pos : (0 : ℝ) < (N_f : ℝ) := by exact_mod_cast (by omega : 0 < N_f)
  exact ⟨one_div_pos.mpr hN_pos, (div_lt_one hN_pos).mpr (by exact_mod_cast (by omega : 1 < N_f)),
    same_diagram_non_identifiability hf_per hf_cont hfin⟩

/-! ### The family $f_r$, distance to degenerate diagrams
(Proposition 4, `prop:distance_to_degenerate`), tightness, and zero-crossings (`Remark 1`) -/

/-- The family $(f_r)_{r \in \mathbb{R}}$: $1$-periodic extension of $x \mapsto \sin(4\pi x)$ on
$[0, 1/2]$ and $x \mapsto (1 + r)\sin(4\pi x)$ on $(1/2, 1]$. -/
@[nolint defsWithUnderscore] noncomputable def familyFr (r x : ℝ) : ℝ :=
  if Int.fract x ≤ 1 / 2 then Real.sin (4 * Real.pi * Int.fract x)
  else (1 + r) * Real.sin (4 * Real.pi * Int.fract x)

/-- Unapplied definitional formula for `familyFr`. -/
lemma familyFr_def (r : ℝ) :
    familyFr r = fun x ↦
      if Int.fract x ≤ 1 / 2 then Real.sin (4 * Real.pi * Int.fract x)
      else (1 + r) * Real.sin (4 * Real.pi * Int.fract x) := by
  rfl

/-- Pointwise evaluation formula for `familyFr`. -/
@[simp, grind =]
lemma familyFr_apply (r x : ℝ) :
    familyFr r x =
      if Int.fract x ≤ 1 / 2 then Real.sin (4 * Real.pi * Int.fract x)
      else (1 + r) * Real.sin (4 * Real.pi * Int.fract x) := by
  rfl

/-- `familyFr r` is $1$-periodic for every $r \in \mathbb{R}$. -/
lemma familyFr_periodic (r : ℝ) : Function.Periodic (familyFr r) 1 := fun x ↦ by
  simp only [familyFr_apply, Int.fract_add_one]

/-- On $[0, 1)$, `familyFr r x` reduces to `if x ≤ 1 / 2 then sin (4πx) else (1 + r) sin (4πx)`. -/
lemma familyFr_eq_on_Ico (r : ℝ) {x : ℝ} (hx : x ∈ Set.Ico 0 1) :
    familyFr r x =
      if x ≤ 1 / 2 then Real.sin (4 * Real.pi * x)
      else (1 + r) * Real.sin (4 * Real.pi * x) := by
  simp only [familyFr_apply, Int.fract_eq_self.mpr hx]

/-- On $[0, 1]$, `familyFr r x` agrees with `if x ≤ 1 / 2 then sin (4πx) else (1 + r) sin (4πx)`
(including at $x = 1$, where both sides vanish). -/
lemma familyFr_eq_on_Icc (r : ℝ) {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    familyFr r x =
      if x ≤ 1 / 2 then Real.sin (4 * Real.pi * x)
      else (1 + r) * Real.sin (4 * Real.pi * x) := by
  rcases eq_or_lt_of_le hx.2 with rfl | hlt
  · simp only [familyFr_apply, Int.fract_one]
    rw [ite_eq_left_iff.mpr fun hn ↦ (hn (by norm_num)).elim,
      ite_eq_right_iff.mpr fun hle ↦ (by norm_num at hle : False).elim, mul_zero, Real.sin_zero,
      mul_one, show 4 * Real.pi = ((4 : ℤ) : ℝ) * Real.pi by push_cast; ring,
      Real.sin_int_mul_pi, mul_zero]
  · exact familyFr_eq_on_Ico r ⟨hx.1, hlt⟩

/-- `familyFr r` is continuous on $\mathbb{R}$ for every $r \in \mathbb{R}$. -/
theorem continuous_familyFr (r : ℝ) : Continuous (familyFr r) := by
  have hg_cont : Continuous (fun x ↦ if x ≤ 1 / 2 then Real.sin (4 * Real.pi * x)
      else (1 + r) * Real.sin (4 * Real.pi * x)) := by
    refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const fun x hx ↦ ?_
    rw [hx, show 4 * Real.pi * (1 / 2 : ℝ) = 2 * Real.pi by ring, Real.sin_two_pi, mul_zero]
  exact continuous_of_periodic_continuousOn_Icc (familyFr_periodic r)
    (hg_cont.continuousOn.congr fun x hx ↦ familyFr_eq_on_Icc r hx)

private lemma strictAntiOn_sin_Icc :
    StrictAntiOn Real.sin (Set.Icc (Real.pi / 2) (3 * Real.pi / 2)) := fun x hx y hy hxy ↦ by
  rw [← Real.sin_pi_sub x, ← Real.sin_pi_sub y]
  exact Real.strictMonoOn_sin ⟨by linarith [hy.2], by linarith [hy.1]⟩
    ⟨by linarith [hx.2], by linarith [hx.1]⟩ (by linarith)

private lemma strictMonoOn_sin_four_pi_base :
    StrictMonoOn (fun x ↦ Real.sin (4 * Real.pi * x)) (Set.Icc (-(1 / 8 : ℝ)) (1 / 8)) := by
  intro x hx y hy hxy; dsimp only
  exact Real.strictMonoOn_sin
    ⟨by nlinarith [hx.1, Real.pi_pos], by nlinarith [hx.2, Real.pi_pos]⟩
    ⟨by nlinarith [hy.1, Real.pi_pos], by nlinarith [hy.2, Real.pi_pos]⟩
    (mul_lt_mul_of_pos_left hxy (by positivity))

private lemma strictAntiOn_sin_four_pi_base :
    StrictAntiOn (fun x ↦ Real.sin (4 * Real.pi * x)) (Set.Icc (1 / 8 : ℝ) (3 / 8)) := by
  intro x hx y hy hxy; dsimp only
  exact strictAntiOn_sin_Icc
    ⟨by nlinarith [hx.1, Real.pi_pos], by nlinarith [hx.2, Real.pi_pos]⟩
    ⟨by nlinarith [hy.1, Real.pi_pos], by nlinarith [hy.2, Real.pi_pos]⟩
    (mul_lt_mul_of_pos_left hxy (by positivity))

private lemma sin_four_pi_shift_half (x : ℝ) :
    Real.sin (4 * Real.pi * (x - 1 / 2)) = Real.sin (4 * Real.pi * x) := by
  rw [show 4 * Real.pi * (x - 1 / 2) = 4 * Real.pi * x - 2 * Real.pi by ring, Real.sin_sub_two_pi]

private lemma sin_four_pi_shift_one (x : ℝ) :
    Real.sin (4 * Real.pi * (x - 1)) = Real.sin (4 * Real.pi * x) := by
  rw [show x - 1 = (x - 1 / 2) - 1 / 2 by ring, sin_four_pi_shift_half, sin_four_pi_shift_half]

private lemma strictMonoOn_sin_four_pi_of_shift {c : ℝ}
    (hc : ∀ x, Real.sin (4 * Real.pi * (x - c)) = Real.sin (4 * Real.pi * x)) :
    StrictMonoOn (fun x ↦ Real.sin (4 * Real.pi * x)) (Set.Icc (c - 1 / 8) (c + 1 / 8)) := by
  intro x hx y hy hxy; dsimp only; rw [← hc x, ← hc y]
  exact strictMonoOn_sin_four_pi_base ⟨by linarith [hx.1], by linarith [hx.2]⟩
    ⟨by linarith [hy.1], by linarith [hy.2]⟩ (by linarith)

private lemma strictAntiOn_sin_four_pi_of_shift {c : ℝ}
    (hc : ∀ x, Real.sin (4 * Real.pi * (x - c)) = Real.sin (4 * Real.pi * x)) :
    StrictAntiOn (fun x ↦ Real.sin (4 * Real.pi * x)) (Set.Icc (c + 1 / 8) (c + 3 / 8)) := by
  intro x hx y hy hxy; dsimp only; rw [← hc x, ← hc y]
  exact strictAntiOn_sin_four_pi_base ⟨by linarith [hx.1], by linarith [hx.2]⟩
    ⟨by linarith [hy.1], by linarith [hy.2]⟩ (by linarith)

private lemma strictMonoOn_Icc_union {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (h1 : StrictMonoOn f (Set.Icc a b)) (h2 : StrictMonoOn f (Set.Icc b c)) :
    StrictMonoOn f (Set.Icc a c) := by
  intro x hx y hy hxy
  rcases le_or_gt y b with hyb | hby
  · exact h1 ⟨hx.1, hxy.le.trans hyb⟩ ⟨hy.1, hyb⟩ hxy
  · rcases le_or_gt b x with hbx | hxb
    · exact h2 ⟨hbx, hx.2⟩ ⟨hbx.trans hxy.le, hy.2⟩ hxy
    · exact (h1 ⟨hx.1, hxb.le⟩ ⟨hab, le_rfl⟩ hxb).trans (h2 ⟨le_rfl, hbc⟩ ⟨hby.le, hy.2⟩ hby)

private lemma strictAntiOn_Icc_union {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (h1 : StrictAntiOn f (Set.Icc a b)) (h2 : StrictAntiOn f (Set.Icc b c)) :
    StrictAntiOn f (Set.Icc a c) := by
  intro x hx y hy hxy
  rcases le_or_gt y b with hyb | hby
  · exact h1 ⟨hx.1, hxy.le.trans hyb⟩ ⟨hy.1, hyb⟩ hxy
  · rcases le_or_gt b x with hbx | hxb
    · exact h2 ⟨hbx, hx.2⟩ ⟨hbx.trans hxy.le, hy.2⟩ hxy
    · exact (h2 ⟨le_rfl, hbc⟩ ⟨hby.le, hy.2⟩ hby).trans (h1 ⟨hx.1, hxb.le⟩ ⟨hab, le_rfl⟩ hxb)

/-- For every $r \neq -1$ (in particular all $r \ge 0$), `familyFr r` has finitely many local
extrema on $[0, 1]$. -/
theorem hasFiniteLocalExtremaOn_familyFr {r : ℝ} (hr : r ≠ -1) :
    HasFiniteLocalExtremaOn 0 1 (familyFr r) := by
  let z : Fin 7 → ℝ := ![0, 1 / 8, 3 / 8, 1 / 2, 5 / 8, 7 / 8, 1]
  have hz : StrictMono z := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [z] <;> norm_num at *
  have h1r : 0 < 1 + r ∨ 1 + r < 0 := lt_or_gt_of_ne (fun h ↦ hr (by linarith))
  refine finite_localExtrema_of_strictMono_partition (rfl : z 0 = 0) (rfl : z (Fin.last 6) = 1)
    hz fun j ↦ ?_
  have heq_left : Set.EqOn (familyFr r) (fun x ↦ Real.sin (4 * Real.pi * x)) (Set.Icc 0 (1 / 2)) :=
    fun x hx ↦ by rw [familyFr_eq_on_Icc r ⟨hx.1, hx.2.trans (by norm_num)⟩,
      ite_eq_left_iff.mpr fun hn ↦ (hn hx.2).elim]
  have heq_right : Set.EqOn (familyFr r) (fun x ↦ (1 + r) * Real.sin (4 * Real.pi * x))
      (Set.Icc (1 / 2) 1) := fun x hx ↦ by
    rw [familyFr_eq_on_Icc r ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2).trans hx.1, hx.2⟩]
    rcases eq_or_lt_of_le hx.1 with hhalf | hgt
    · dsimp only; rw [← hhalf, ite_eq_left_iff.mpr fun hn ↦ (hn le_rfl).elim,
        show 4 * Real.pi * (1 / 2 : ℝ) = 2 * Real.pi by ring, Real.sin_two_pi, mul_zero]
    · rw [ite_eq_right_iff.mpr fun hle ↦ (not_lt_of_ge hle hgt).elim]
  have hcongr : ∀ {a b : ℝ} {g : ℝ → ℝ}, Set.EqOn (familyFr r) g (Set.Icc a b) →
      (StrictMonoOn g (Set.Icc a b) ∨ StrictAntiOn g (Set.Icc a b)) →
      (StrictMonoOn (familyFr r) (Set.Icc a b) ∨ StrictAntiOn (familyFr r) (Set.Icc a b)) :=
    fun heq h ↦ h.imp (fun hm x hx y hy hxy ↦ by rw [heq hx, heq hy]; exact hm hx hy hxy)
      (fun ha x hx y hy hxy ↦ by rw [heq hx, heq hy]; exact ha hx hy hxy)
  have hscale_m : ∀ {s : Set ℝ} {g : ℝ → ℝ}, StrictMonoOn g s →
      StrictMonoOn (fun x ↦ (1 + r) * g x) s ∨ StrictAntiOn (fun x ↦ (1 + r) * g x) s :=
    fun hg ↦ h1r.imp (fun hp x hx y hy hxy ↦ mul_lt_mul_of_pos_left (hg hx hy hxy) hp)
      (fun hn x hx y hy hxy ↦ mul_lt_mul_of_neg_left (hg hx hy hxy) hn)
  have hm_half := strictMonoOn_sin_four_pi_of_shift sin_four_pi_shift_half
  have ha_half := strictAntiOn_sin_four_pi_of_shift sin_four_pi_shift_half
  have hm_one := strictMonoOn_sin_four_pi_of_shift sin_four_pi_shift_one
  fin_cases j <;> dsimp [z]
  · exact hcongr (heq_left.mono (Set.Icc_subset_Icc le_rfl (by norm_num)))
      (Or.inl (strictMonoOn_sin_four_pi_base.mono (Set.Icc_subset_Icc (by norm_num) le_rfl)))
  · exact hcongr (heq_left.mono (Set.Icc_subset_Icc (by norm_num) (by norm_num)))
      (Or.inr strictAntiOn_sin_four_pi_base)
  · exact hcongr (heq_left.mono (Set.Icc_subset_Icc (by norm_num) le_rfl))
      (Or.inl (hm_half.mono (Set.Icc_subset_Icc (by norm_num) (by norm_num))))
  · exact hcongr (heq_right.mono (Set.Icc_subset_Icc le_rfl (by norm_num)))
      (hscale_m (hm_half.mono (Set.Icc_subset_Icc (by norm_num) (by norm_num))))
  · exact hcongr (heq_right.mono (Set.Icc_subset_Icc (by norm_num) (by norm_num)))
      (h1r.imp (fun hp x hx y hy hxy ↦ mul_lt_mul_of_pos_left
          (ha_half.mono (Set.Icc_subset_Icc (by norm_num) (by norm_num)) hx hy hxy) hp)
        (fun hn x hx y hy hxy ↦ mul_lt_mul_of_neg_left
          (ha_half.mono (Set.Icc_subset_Icc (by norm_num) (by norm_num)) hx hy hxy) hn)).symm
  · exact hcongr (heq_right.mono (Set.Icc_subset_Icc (by norm_num) le_rfl))
      (hscale_m (hm_one.mono (Set.Icc_subset_Icc (by norm_num) (by norm_num))))

private lemma gridDiagram_three {a b : ℝ} (hba : b < a) :
    gridDiagram ![a, b, a] = LocallyFiniteDiagram.single (b, a) hba := by
  classical
  refine eq_of_rectCount_eq fun r s hrs ↦ ?_
  rw [rectCount_gridDiagram_alternating (K := 0) (pts := fun _ ↦ (b, a))
    (fun _ ↦ hba) (fun _ _ _ ↦ le_rfl) (fun _ ↦ le_rfl)
    (fun k ↦ by fin_cases k; rfl) (fun k ↦ by fin_cases k; rfl) rfl hrs,
    LocallyFiniteDiagram.rectCount_single hba hrs, Nat.card_eq_fintype_card,
    Fintype.card_subtype, Finset.card_filter, Fin.sum_univ_one]

/-- Exact computation of `circleSublevelDiagram (familyFr r)` for all $r \ge 0$: it equals
$\delta_{(-1-r, 1+r)} + \delta_{(-1, 1)}$. -/
theorem circleSublevelDiagram_familyFr_of_nonneg {r : ℝ} (hr : 0 ≤ r) :
    circleSublevelDiagram (familyFr r) =
      LocallyFiniteDiagram.single (-1 - r, 1 + r) (by linarith) +
        LocallyFiniteDiagram.single (-1, 1) (by norm_num) := by
  classical
  have h1r : 0 < 1 + r := by linarith
  have hper := familyFr_periodic r; have hcont := continuous_familyFr r
  have h_le : ∀ x, familyFr r x ≤ 1 + r := fun x ↦ by
    rw [familyFr_apply]; split_ifs
    · exact (Real.sin_le_one _).trans (by linarith)
    · nlinarith [Real.sin_le_one (4 * Real.pi * Int.fract x)]
  have hval_58 : familyFr r (5 / 8) = 1 + r := by
    rw [familyFr_eq_on_Icc r ⟨by norm_num, by norm_num⟩,
      ite_eq_right_iff.mpr fun hle ↦ (by norm_num at hle : False).elim,
      show 4 * Real.pi * (5 / 8 : ℝ) = Real.pi / 2 + 2 * Real.pi by ring,
      Real.sin_add_two_pi, Real.sin_pi_div_two, mul_one]
  have hval_78 : familyFr r (7 / 8) = -1 - r := by
    rw [familyFr_eq_on_Icc r ⟨by norm_num, by norm_num⟩,
      ite_eq_right_iff.mpr fun hle ↦ (by norm_num at hle : False).elim,
      show 4 * Real.pi * (7 / 8 : ℝ) = Real.pi / 2 + Real.pi + 2 * Real.pi by ring,
      Real.sin_add_two_pi, Real.sin_add_pi, Real.sin_pi_div_two]; ring
  have hval_98 : familyFr r (9 / 8) = 1 := by
    rw [show (9 / 8 : ℝ) = 1 / 8 + 1 by norm_num, hper,
      familyFr_eq_on_Icc r ⟨by norm_num, by norm_num⟩,
      ite_eq_left_iff.mpr fun hn ↦ (hn (by norm_num)).elim,
      show 4 * Real.pi * (1 / 8 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  have hval_118 : familyFr r (11 / 8) = -1 := by
    rw [show (11 / 8 : ℝ) = 3 / 8 + 1 by norm_num, hper,
      familyFr_eq_on_Icc r ⟨by norm_num, by norm_num⟩,
      ite_eq_left_iff.mpr fun hn ↦ (hn (by norm_num)).elim,
      show 4 * Real.pi * (3 / 8 : ℝ) = Real.pi / 2 + Real.pi by ring,
      Real.sin_add_pi, Real.sin_pi_div_two]
  have hval_138 : familyFr r (13 / 8) = 1 + r := by
    rw [show (13 / 8 : ℝ) = 5 / 8 + 1 by norm_num, hper, hval_58]
  rw [circleSublevelDiagram_eq_sublevelDiagram_of_forall_le hper hcont
    (x₀ := 5 / 8) (fun x ↦ (h_le x).trans hval_58.symm.le)]
  let z : Fin 5 → ℝ := ![5 / 8, 7 / 8, 9 / 8, 11 / 8, 13 / 8]
  have hz_mono : Monotone z := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [z] <;> norm_num at *
  have heq_right_58_1 : Set.EqOn (familyFr r) (fun x ↦ (1 + r) * Real.sin (4 * Real.pi * x))
      (Set.Icc (5 / 8) 1) := fun x hx ↦ by
    rw [familyFr_eq_on_Icc r ⟨(by norm_num : (0 : ℝ) ≤ 5 / 8).trans hx.1, hx.2⟩,
      ite_eq_right_iff.mpr fun hle ↦ (by linarith [hx.1] : False).elim]
  have heq_left_sh : ∀ x ∈ Set.Icc (1 : ℝ) (3 / 2),
      familyFr r x = Real.sin (4 * Real.pi * (x - 1)) := fun x hx ↦ by
    have hsh := (hper (x - 1)).symm; rw [sub_add_cancel] at hsh
    rw [← hsh, familyFr_eq_on_Icc r ⟨by linarith [hx.1], by linarith [hx.2]⟩,
      ite_eq_left_iff.mpr fun hn ↦ (hn (by linarith [hx.2])).elim]
  have heq_right_sh : ∀ x ∈ Set.Icc (3 / 2 : ℝ) (13 / 8),
      familyFr r x = (1 + r) * Real.sin (4 * Real.pi * (x - 1)) := fun x hx ↦ by
    have hsh := (hper (x - 1)).symm; rw [sub_add_cancel] at hsh
    rw [← hsh, familyFr_eq_on_Icc r ⟨by linarith [hx.1], by linarith [hx.2]⟩]
    rcases eq_or_lt_of_le hx.1 with hhalf | hgt
    · rw [← hhalf, show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num,
        ite_eq_left_iff.mpr fun hn ↦ (hn le_rfl).elim,
        show 4 * Real.pi * (1 / 2 : ℝ) = 2 * Real.pi by ring, Real.sin_two_pi, mul_zero]
    · rw [ite_eq_right_iff.mpr fun hle ↦ (by linarith : False).elim]
  have ha_half := strictAntiOn_sin_four_pi_of_shift sin_four_pi_shift_half
  have hm_half := strictMonoOn_sin_four_pi_of_shift sin_four_pi_shift_half
  have hm_one := strictMonoOn_sin_four_pi_of_shift sin_four_pi_shift_one
  have hseg : ∀ j : Fin 4, MonotoneOn (familyFr r) (Set.Icc (z j.castSucc) (z j.succ)) ∨
      AntitoneOn (familyFr r) (Set.Icc (z j.castSucc) (z j.succ)) := fun j ↦ by
    fin_cases j <;> dsimp [z]
    · refine Or.inr (StrictAntiOn.antitoneOn fun x hx y hy hxy ↦ ?_)
      rw [heq_right_58_1 ⟨hx.1, hx.2.trans (by norm_num)⟩,
        heq_right_58_1 ⟨hy.1, hy.2.trans (by norm_num)⟩]
      exact mul_lt_mul_of_pos_left (ha_half ⟨by linarith [hx.1], by linarith [hx.2]⟩
        ⟨by linarith [hy.1], by linarith [hy.2]⟩ hxy) h1r
    · refine Or.inl (StrictMonoOn.monotoneOn
        (strictMonoOn_Icc_union (b := 1) (by norm_num) (by norm_num) ?_ ?_))
      · intro x hx y hy hxy
        rw [heq_right_58_1 ⟨(by norm_num : (5 / 8 : ℝ) ≤ 7 / 8).trans hx.1, hx.2⟩,
          heq_right_58_1 ⟨(by norm_num : (5 / 8 : ℝ) ≤ 7 / 8).trans hy.1, hy.2⟩]
        exact mul_lt_mul_of_pos_left (hm_one ⟨by linarith [hx.1], by linarith [hx.2]⟩
          ⟨by linarith [hy.1], by linarith [hy.2]⟩ hxy) h1r
      · intro x hx y hy hxy
        rw [heq_left_sh x ⟨hx.1, hx.2.trans (by norm_num)⟩,
          heq_left_sh y ⟨hy.1, hy.2.trans (by norm_num)⟩]
        exact strictMonoOn_sin_four_pi_base ⟨by linarith [hx.1], by linarith [hx.2]⟩
          ⟨by linarith [hy.1], by linarith [hy.2]⟩ (by linarith)
    · refine Or.inr (StrictAntiOn.antitoneOn fun x hx y hy hxy ↦ ?_)
      rw [heq_left_sh x ⟨by linarith [hx.1], by linarith [hx.2]⟩,
        heq_left_sh y ⟨by linarith [hy.1], by linarith [hy.2]⟩]
      exact strictAntiOn_sin_four_pi_base ⟨by linarith [hx.1], by linarith [hx.2]⟩
        ⟨by linarith [hy.1], by linarith [hy.2]⟩ (by linarith)
    · refine Or.inl (StrictMonoOn.monotoneOn
        (strictMonoOn_Icc_union (b := 3 / 2) (by norm_num) (by norm_num) ?_ ?_))
      · intro x hx y hy hxy
        rw [heq_left_sh x ⟨by linarith [hx.1], hx.2⟩, heq_left_sh y ⟨by linarith [hy.1], hy.2⟩]
        exact hm_half ⟨by linarith [hx.1], by linarith [hx.2]⟩
          ⟨by linarith [hy.1], by linarith [hy.2]⟩ (by linarith)
      · intro x hx y hy hxy; rw [heq_right_sh x hx, heq_right_sh y hy]
        exact mul_lt_mul_of_pos_left (hm_half ⟨by linarith [hx.1], by linarith [hx.2]⟩
          ⟨by linarith [hy.1], by linarith [hy.2]⟩ (by linarith)) h1r
  rw [sublevelDiagram_eq_gridDiagram_of_piecewiseMonotone (a := 5 / 8) (b := 5 / 8 + 1)
    (by norm_num) hcont.continuousOn rfl (by dsimp [z, Fin.last]; norm_num) hz_mono hseg]
  have hv_eq : (fun i : Fin 5 ↦ familyFr r (z i)) = ![1 + r, -1 - r, 1, -1, 1 + r] := by
    funext i; fin_cases i; exacts [hval_58, hval_78, hval_98, hval_118, hval_138]
  change gridDiagram (fun i : Fin 5 ↦ familyFr r (z i)) = _
  rw [hv_eq]
  let pts : Fin 2 → ℝ × ℝ := ![(-1 - r, 1 + r), (-1, 1)]
  refine eq_of_rectCount_eq fun a b hab ↦ ?_
  rw [rectCount_gridDiagram_alternating (K := 1) (pts := pts)
    (fun k ↦ by fin_cases k <;> dsimp [pts] <;> linarith)
    (fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> dsimp [pts] <;>
        first | exact absurd hij (by decide) | linarith)
    (fun k ↦ by fin_cases k <;> dsimp [pts] <;> linarith)
    (fun k ↦ by fin_cases k <;> rfl) (fun k ↦ by fin_cases k <;> rfl) rfl hab,
    LocallyFiniteDiagram.rectCount_add, LocallyFiniteDiagram.rectCount_single _ hab,
    LocallyFiniteDiagram.rectCount_single _ hab, Nat.card_eq_fintype_card,
    Fintype.card_subtype, Finset.card_filter, Fin.sum_univ_two]
  rfl

/-- At $r = 0$, `circleSublevelDiagram (familyFr 0) = 2 • δ_{(-1, 1)}`. -/
theorem circleSublevelDiagram_familyFr_zero :
    circleSublevelDiagram (familyFr 0) = 2 • LocallyFiniteDiagram.single (-1, 1) (by norm_num) := by
  rw [circleSublevelDiagram_familyFr_of_nonneg le_rfl]
  ext p; simp only [LocallyFiniteDiagram.add_mult, LocallyFiniteDiagram.smul_nat_mult,
    LocallyFiniteDiagram.single_mult, sub_zero, add_zero]
  split_ifs <;> omega

/-- At $r = 0$, `diagramGcd (circleSublevelDiagram (familyFr 0)) = 2`, so `familyFr 0` is
degenerate. -/
theorem diagramGcd_circleSublevelDiagram_familyFr_zero :
    diagramGcd (circleSublevelDiagram (familyFr 0)) = 2 := by
  rw [circleSublevelDiagram_familyFr_zero, diagramGcd_smul_nat (by norm_num)
    (by simp) (by simp), diagramGcd_def]
  simp

/-- `familyFr 0` is degenerate (`¬ IsNonDegeneratePeriodic (familyFr 0)`). -/
theorem not_isNonDegeneratePeriodic_familyFr_zero :
    ¬ IsNonDegeneratePeriodic (familyFr 0) := by
  rw [isNonDegeneratePeriodic_iff, diagramGcd_circleSublevelDiagram_familyFr_zero]
  norm_num

/-- For every $r > 0$, `familyFr r` is non-degenerate. -/
theorem isNonDegeneratePeriodic_familyFr {r : ℝ} (hr : 0 < r) :
    IsNonDegeneratePeriodic (familyFr r) := by
  rw [isNonDegeneratePeriodic_iff, circleSublevelDiagram_familyFr_of_nonneg hr.le]
  let D := LocallyFiniteDiagram.single (-1 - r, 1 + r) (by linarith) +
    LocallyFiniteDiagram.single (-1, 1) (by norm_num)
  have hne : (-1 - r, 1 + r) ≠ (-1, 1) := fun h ↦ by have := congrArg Prod.snd h; linarith
  have hm1 : D.mult (-1 - r, 1 + r) = 1 := by simp [D, hne]
  have hm2 : D.mult (-1, 1) = 1 := by simp [D, hne.symm]
  have himg : D.mult '' D.supp = {1} := by
    ext m; simp only [D, LocallyFiniteDiagram.supp_add, LocallyFiniteDiagram.supp_single,
      Set.mem_image, Set.mem_union, Set.mem_singleton_iff]
    exact ⟨by rintro ⟨p, rfl | rfl, rfl⟩; exacts [hm1, hm2],
      by rintro rfl; exact ⟨(-1, 1), Or.inr rfl, hm2⟩⟩
  rw [diagramGcd_def, himg, natSetGcd_singleton]

/-- **Exact separation of `familyFr r`** for $r > 0$:
`diagramSeparation (circleSublevelDiagram (familyFr r)) = min r 1`. -/
theorem diagramSeparation_circleSublevelDiagram_familyFr {r : ℝ} (hr : 0 < r) :
    diagramSeparation (circleSublevelDiagram (familyFr r)) = min r 1 := by
  rw [circleSublevelDiagram_familyFr_of_nonneg hr.le]
  let p₁ : ℝ × ℝ := (-1 - r, 1 + r); let p₂ : ℝ × ℝ := (-1, 1)
  let D := LocallyFiniteDiagram.single p₁ (by linarith) +
    LocallyFiniteDiagram.single p₂ (by norm_num)
  have hp₁_supp : p₁ ∈ D.supp := by simp [D]
  have hp₂_supp : p₂ ∈ D.supp := by simp [D]
  have hsupp : D.supp = {p₁, p₂} := by ext p; simp [D, or_comm]
  have hne : p₁ ≠ p₂ := fun h ↦ by have := congrArg Prod.snd h; linarith
  have hdist12 : dist p₁ p₂ = r := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; change max |(-1 - r) - (-1)| |(1 + r) - 1| = r
    rw [show (-1 - r) - (-1) = -r by ring, show (1 + r) - 1 = r by ring, abs_neg,
      abs_of_pos hr, max_self]
  have hdiag1 : dist p₁ (diagonalProj p₁) = 1 + r := by
    rw [dist_diagonalProj]; change |(1 + r) - (-1 - r)| / 2 = 1 + r
    rw [show (1 + r) - (-1 - r) = 2 * (1 + r) by ring, abs_of_pos (by linarith)]; ring
  have hdiag2 : dist p₂ (diagonalProj p₂) = 1 := by
    rw [dist_diagonalProj]; change |(1 : ℝ) - (-1)| / 2 = 1; norm_num
  apply le_antisymm
  · rw [le_min_iff]
    exact ⟨(le_dist_of_mem_supp_ne hp₁_supp hp₂_supp hne).trans_eq hdist12,
      (le_dist_diagonalProj_of_mem_supp hp₂_supp).trans_eq hdiag2⟩
  · rw [le_diagramSeparation_iff ⟨p₁, hp₁_supp⟩]
    refine ⟨fun p hp q hq hpq ↦ ?_, fun p hp ↦ ?_⟩
    · rw [hsupp] at hp hq; rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
      · exact absurd rfl hpq
      · exact (min_le_left r 1).trans_eq hdist12.symm
      · exact (min_le_left r 1).trans_eq ((dist_comm p₂ p₁).trans hdist12).symm
      · exact absurd rfl hpq
    · rw [hsupp] at hp; rcases hp with rfl | rfl
      · exact (min_le_right r 1).trans (by linarith [hdiag1])
      · exact (min_le_right r 1).trans_eq hdiag2.symm

/-- **Bottleneck distance lower bound to degenerate diagrams**: if $f$ is non-degenerate with
$\delta = \delta(\bar{f}) > 0$ and $g$ is degenerate
(`2 ≤ diagramGcd (circleSublevelDiagram g)`), then any bottleneck $\varepsilon$-matching between
`circleSublevelDiagram f` and `circleSublevelDiagram g` satisfies $\delta / 2 \le \varepsilon$. -/
theorem dist_to_degenerate_ge_half_separation {f g : ℝ → ℝ} {ε : ℝ}
    (hf_nd : IsNonDegeneratePeriodic f) (hsep : 0 < diagramSeparation (circleSublevelDiagram f))
    (hg_deg : ¬ IsNonDegeneratePeriodic g)
    (hm : IsBottleneckMatched (circleSublevelDiagram f) (circleSublevelDiagram g) ε) :
    diagramSeparation (circleSublevelDiagram f) / 2 ≤ ε :=
  half_diagramSeparation_le_of_isBottleneckMatched ((isNonDegeneratePeriodic_iff f).mp hf_nd) hsep
    (two_le_diagramGcd_of_not_isNonDegeneratePeriodic hg_deg) hm

/-- Bottleneck distance lower bound to degenerate diagrams deriving positivity of the separation
directly from continuity, $1$-periodicity, and finite local extrema on $[0, 1]$. -/
theorem dist_to_degenerate_ge_half_separation_of_finite_localExtrema {f g : ℝ → ℝ} {ε : ℝ}
    (hf_per : Function.Periodic f 1) (hf_cont : Continuous f) (hfin : HasFiniteLocalExtremaOn 0 1 f)
    (hf_nd : IsNonDegeneratePeriodic f) (hg_deg : ¬ IsNonDegeneratePeriodic g)
    (hm : IsBottleneckMatched (circleSublevelDiagram f) (circleSublevelDiagram g) ε) :
    diagramSeparation (circleSublevelDiagram f) / 2 ≤ ε :=
  dist_to_degenerate_ge_half_separation hf_nd
    (diagramSeparation_pos_circleSublevelDiagram hf_per hf_cont hfin) hg_deg hm

/-- **Bottleneck tightness witness on `familyFr r` ($0 < r \le 1$)**: the degenerate $1$-periodic
function $g(x) = (1 + r / 2)\sin(4\pi x)$ realizes $2 \cdot \delta_{(-1 - r/2, 1 + r/2)}$ and
satisfies `IsBottleneckMatched (circleSublevelDiagram (familyFr r)) (circleSublevelDiagram g)
(r / 2)` at exact threshold $\delta(f_r) / 2$. -/
theorem exists_degenerate_tightness_witness_familyFr {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    ∃ g : ℝ → ℝ, Function.Periodic g 1 ∧ Continuous g ∧ HasFiniteLocalExtremaOn 0 1 g ∧
      circleSublevelDiagram g =
        2 • LocallyFiniteDiagram.single (-1 - r / 2, 1 + r / 2) (by linarith) ∧
      diagramGcd (circleSublevelDiagram g) = 2 ∧ ¬ IsNonDegeneratePeriodic g ∧
      IsBottleneckMatched (circleSublevelDiagram (familyFr r)) (circleSublevelDiagram g) (r / 2) ∧
      r / 2 = diagramSeparation (circleSublevelDiagram (familyFr r)) / 2 := by
  have hc_pos : 0 < 1 + r / 2 := by linarith
  let h : ℝ → ℝ := fun t ↦ (1 + r / 2) * Real.sin (2 * Real.pi * t)
  have hh_per : Function.Periodic h 1 := fun t ↦ by
    dsimp [h]; rw [mul_add, mul_one, Real.sin_add_two_pi]
  have hh_cont : Continuous h := by fun_prop
  have hh_mono1 : StrictMonoOn h (Set.Icc (-(1 / 4 : ℝ)) (1 / 4)) := fun x hx y hy hxy ↦
    mul_lt_mul_of_pos_left (Real.strictMonoOn_sin
      ⟨by nlinarith [hx.1, Real.pi_pos], by nlinarith [hx.2, Real.pi_pos]⟩
      ⟨by nlinarith [hy.1, Real.pi_pos], by nlinarith [hy.2, Real.pi_pos]⟩
      (mul_lt_mul_of_pos_left hxy (by positivity))) hc_pos
  have hh_anti : StrictAntiOn h (Set.Icc (1 / 4 : ℝ) (3 / 4)) := fun x hx y hy hxy ↦
    mul_lt_mul_of_pos_left (strictAntiOn_sin_Icc
      ⟨by nlinarith [hx.1, Real.pi_pos], by nlinarith [hx.2, Real.pi_pos]⟩
      ⟨by nlinarith [hy.1, Real.pi_pos], by nlinarith [hy.2, Real.pi_pos]⟩
      (mul_lt_mul_of_pos_left hxy (by positivity))) hc_pos
  have hh_mono2 : StrictMonoOn h (Set.Icc (3 / 4 : ℝ) (5 / 4)) := fun x hx y hy hxy ↦ by
    have hs := (hh_per (x - 1)).symm; have ht := (hh_per (y - 1)).symm
    rw [sub_add_cancel] at hs ht; rw [← hs, ← ht]
    exact hh_mono1 ⟨by linarith [hx.1], by linarith [hx.2]⟩
      ⟨by linarith [hy.1], by linarith [hy.2]⟩ (by linarith)
  have hh_fin : HasFiniteLocalExtremaOn 0 1 h := by
    let z : Fin 4 → ℝ := ![0, 1 / 4, 3 / 4, 1]
    have hz : StrictMono z := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [z] <;> norm_num at *
    refine finite_localExtrema_of_strictMono_partition (rfl : z 0 = 0) (rfl : z (Fin.last 3) = 1)
      hz fun j ↦ ?_
    fin_cases j <;> dsimp [z]
    · exact Or.inl (hh_mono1.mono (Set.Icc_subset_Icc (by norm_num) le_rfl))
    · exact Or.inr hh_anti
    · exact Or.inl (hh_mono2.mono (Set.Icc_subset_Icc le_rfl (by norm_num)))
  have hh_circ : circleSublevelDiagram h =
      LocallyFiniteDiagram.single (-1 - r / 2, 1 + r / 2) (by linarith) := by
    have hh_14 : h (1 / 4) = 1 + r / 2 := by
      dsimp [h]; rw [show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two,
        mul_one]
    have hh_34 : h (3 / 4) = -1 - r / 2 := by
      dsimp [h]; rw [show 2 * Real.pi * (3 / 4 : ℝ) = Real.pi / 2 + Real.pi by ring,
        Real.sin_add_pi, Real.sin_pi_div_two]; ring
    have hh_54 : h (5 / 4) = 1 + r / 2 := by
      rw [show (5 / 4 : ℝ) = 1 / 4 + 1 by norm_num, hh_per, hh_14]
    have hh_max : ∀ t, h t ≤ h (1 / 4) := fun t ↦ by
      rw [hh_14]; dsimp [h]; nlinarith [Real.sin_le_one (2 * Real.pi * t)]
    rw [circleSublevelDiagram_eq_sublevelDiagram_of_forall_le hh_per hh_cont hh_max]
    let z : Fin 3 → ℝ := ![1 / 4, 3 / 4, 5 / 4]
    have hz_mono : Monotone z := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [z] <;> norm_num at *
    rw [sublevelDiagram_eq_gridDiagram_of_piecewiseMonotone (a := 1 / 4) (b := 1 / 4 + 1)
      (by norm_num) hh_cont.continuousOn rfl (by dsimp [z, Fin.last]; norm_num) hz_mono fun j ↦ by
        fin_cases j <;> dsimp [z]
        · exact Or.inr hh_anti.antitoneOn
        · exact Or.inl hh_mono2.monotoneOn]
    have hv_eq : (fun i : Fin 3 ↦ h (z i)) = ![1 + r / 2, -1 - r / 2, 1 + r / 2] := by
      funext i; fin_cases i <;> [exact hh_14; exact hh_34; exact hh_54]
    change gridDiagram (fun i : Fin 3 ↦ h (z i)) = _
    rw [hv_eq, gridDiagram_three]
  let g : ℝ → ℝ := fun x ↦ h ((2 : ℝ) * x)
  have hg_per : Function.Periodic g 1 := fun x ↦ by
    dsimp [g]; rw [show (2 : ℝ) * (x + 1) = (2 : ℝ) * x + ((2 : ℕ) : ℝ) * 1 by norm_num; ring]
    exact (hh_per.nat_mul 2) _
  have hg_cont : Continuous g := hh_cont.comp (continuous_const.mul continuous_id)
  have hg_fin : HasFiniteLocalExtremaOn 0 1 g :=
    (show (fun t ↦ h (((2 : ℕ) : ℝ) * t)) = g by ext t; dsimp [g]) ▸
      hh_fin.comp_mul_nat hh_per (by norm_num)
  have hg_circ : circleSublevelDiagram g =
      2 • LocallyFiniteDiagram.single (-1 - r / 2, 1 + r / 2) (by linarith) := by
    rw [show g = fun x ↦ h (((2 : ℕ) : ℝ) * x) from by ext x; dsimp [g],
      circleSublevelDiagram_mul_nat hh_per hh_cont 2, hh_circ]
  have hgcd : diagramGcd (circleSublevelDiagram g) = 2 := by
    rw [hg_circ, diagramGcd_smul_nat (by norm_num) (by simp) (by simp), diagramGcd_def]; simp
  have hnd : ¬ IsNonDegeneratePeriodic g := by rw [isNonDegeneratePeriodic_iff, hgcd]; norm_num
  have hmatch : IsBottleneckMatched (circleSublevelDiagram (familyFr r))
      (circleSublevelDiagram g) (r / 2) := by
    refine isBottleneckMatched_circleSublevelDiagram (familyFr_periodic r) (continuous_familyFr r)
      hg_per hg_cont (by linarith) fun x ↦ ?_
    have hsin_per : Function.Periodic (fun t ↦ Real.sin (4 * Real.pi * t)) 1 := fun t ↦ by
      dsimp only; rw [mul_add, mul_one, show 4 * Real.pi = ((2 : ℕ) : ℝ) * (2 * Real.pi) by
        push_cast; ring, Real.sin_add_nat_mul_two_pi]
    have hg_eq : g x = (1 + r / 2) * Real.sin (4 * Real.pi * Int.fract x) := by
      dsimp [g, h]; rw [show 2 * Real.pi * (2 * x) = 4 * Real.pi * x by ring,
        periodic_fract_eq hsin_per x]
    rw [familyFr_apply, hg_eq]
    have hsin_abs : |Real.sin (4 * Real.pi * Int.fract x)| ≤ 1 := Real.abs_sin_le_one _
    split_ifs
    · rw [show Real.sin (4 * Real.pi * Int.fract x) - (1 + r / 2) *
          Real.sin (4 * Real.pi * Int.fract x) = -(r / 2) * Real.sin (4 * Real.pi * Int.fract x)
          by ring, abs_mul, abs_neg, abs_of_pos (by linarith)]; nlinarith
    · rw [show (1 + r) * Real.sin (4 * Real.pi * Int.fract x) - (1 + r / 2) *
          Real.sin (4 * Real.pi * Int.fract x) = (r / 2) * Real.sin (4 * Real.pi * Int.fract x)
          by ring, abs_mul, abs_of_pos (by linarith)]; nlinarith
  have hsep : r / 2 = diagramSeparation (circleSublevelDiagram (familyFr r)) / 2 := by
    rw [diagramSeparation_circleSublevelDiagram_familyFr hr0, min_eq_left hr1]
  exact ⟨g, hg_per, hg_cont, hg_fin, hg_circ, hgcd, hnd, hmatch, hsep⟩

/-! ### Zero-crossings identity (Remark 1, `sn-article.tex:384–386`) -/

private lemma exists_minimal_strictMono_partition {a b : ℝ} {f : ℝ → ℝ} (hab : a < b)
    (hf : ContinuousOn f (Set.Icc a b)) (hfin : HasFiniteLocalExtremaOn a b f) :
    ∃ (n : ℕ) (z : Fin (n + 1) → ℝ), 0 < n ∧ z 0 = a ∧ z (Fin.last n) = b ∧ StrictMono z ∧
      (∀ k : Fin (n + 1), 0 < k.1 → k.1 < n → IsLocalMin f (z k) ∨ IsLocalMax f (z k)) ∧
      ∀ j : Fin n, StrictMonoOn f (Set.Icc (z j.castSucc) (z j.succ)) ∨
        StrictAntiOn f (Set.Icc (z j.castSucc) (z j.succ)) := by
  classical
  let P : ℕ → Prop := fun n ↦
    0 < n ∧ ∃ z : Fin (n + 1) → ℝ, z 0 = a ∧ z (Fin.last n) = b ∧ StrictMono z ∧
      ∀ j : Fin n, StrictMonoOn f (Set.Icc (z j.castSucc) (z j.succ)) ∨
        StrictAntiOn f (Set.Icc (z j.castSucc) (z j.succ))
  have hex : ∃ n, P n := by
    obtain ⟨n, z, hn, hz0, hzn, hz, _, hf_seg⟩ :=
      exists_strictMono_partition_of_finite_localExtrema hab hf hfin
    exact ⟨n, hn, z, hz0, hzn, hz, hf_seg⟩
  let n := Nat.find hex
  obtain ⟨hn, z, hz0, hzn, hz, hf_seg⟩ := Nat.find_spec hex
  refine ⟨n, z, hn, hz0, hzn, hz, fun k hk0 hkn ↦ ?_, hf_seg⟩
  let j₁ : Fin n := ⟨k.1 - 1, by omega⟩; let j₂ : Fin n := ⟨k.1, hkn⟩
  have hj₁s : j₁.succ = k := Fin.ext (by dsimp [j₁]; omega)
  have hj₂c : j₂.castSucc = k := Fin.ext rfl
  have hdel : (StrictMonoOn f (Set.Icc (z j₁.castSucc) (z j₂.succ)) ∨
      StrictAntiOn f (Set.Icc (z j₁.castSucc) (z j₂.succ))) → False := fun hmerge ↦ by
    let m := n - 1; have hm : 0 < m := by omega
    let z' : Fin (m + 1) → ℝ := fun i ↦
      if i.1 < k.1 then z ⟨i.1, by omega⟩ else z ⟨i.1 + 1, by omega⟩
    have hz'_lt : ∀ i : Fin (m + 1), i.1 < k.1 → z' i = z ⟨i.1, by omega⟩ := fun i hi ↦ by
      dsimp [z']; rw [ite_eq_left_iff.mpr fun hn' ↦ (hn' hi).elim]
    have hz'_ge : ∀ i : Fin (m + 1), k.1 ≤ i.1 → z' i = z ⟨i.1 + 1, by omega⟩ := fun i hi ↦ by
      dsimp [z']; rw [ite_eq_right_iff.mpr fun hlt ↦ (not_lt_of_ge hi hlt).elim]
    have hz'0 : z' 0 = a := by rw [hz'_lt 0 hk0]; exact hz0
    have hz'm : z' (Fin.last m) = b := by
      rw [hz'_ge (Fin.last m) (by dsimp [Fin.last]; omega)]
      convert hzn using 2; exact Fin.ext (by dsimp [Fin.last]; omega)
    have hz'_strict : StrictMono z' := fun i₁ i₂ hi ↦ by
      dsimp [z']; split_ifs with h1' h2' h2'
      · exact hz (Fin.mk_lt_mk.mpr hi)
      · exact hz (Fin.mk_lt_mk.mpr (by omega))
      · exfalso; have : i₁.1 < i₂.1 := hi; omega
      · exact hz (Fin.mk_lt_mk.mpr (by omega))
    refine Nat.find_min hex (by omega : m < n) ⟨hm, z', hz'0, hz'm, hz'_strict, fun j ↦ ?_⟩
    rcases lt_trichotomy (j.1 + 1) k.1 with hlt | heq | hgt
    · rw [hz'_lt j.castSucc (by dsimp; omega), hz'_lt j.succ (by dsimp; omega)]
      exact hf_seg ⟨j.1, by omega⟩
    · rw [hz'_lt j.castSucc (by dsimp; omega), hz'_ge j.succ (by dsimp; omega),
        show (⟨(j.castSucc : Fin (m + 1)).1, by omega⟩ : Fin (n + 1)) = j₁.castSucc from
          Fin.ext (by dsimp [j₁]; omega),
        show (⟨(j.succ : Fin (m + 1)).1 + 1, by omega⟩ : Fin (n + 1)) = j₂.succ from
          Fin.ext (by dsimp [j₂]; omega)]
      exact hmerge
    · rw [hz'_ge j.castSucc (by dsimp; omega), hz'_ge j.succ (by dsimp; omega)]
      exact hf_seg ⟨j.1 + 1, by omega⟩
  have hmem_nhds : Set.Icc (z j₁.castSucc) (z j₂.succ) ∈ nhds (z k) :=
    Icc_mem_nhds (hz (hj₁s ▸ Fin.castSucc_lt_succ (i := j₁)))
      (hz (hj₂c ▸ Fin.castSucc_lt_succ (i := j₂)))
  have hs1 := hf_seg j₁; have hs2 := hf_seg j₂; rw [hj₁s] at hs1; rw [hj₂c] at hs2
  rcases hs1 with h1inc | h1dec <;> rcases hs2 with h2inc | h2dec
  · exact absurd (Or.inl (strictMonoOn_Icc_union (hz.monotone (hj₁s ▸ Fin.castSucc_le_succ j₁))
      (hz.monotone (hj₂c ▸ Fin.castSucc_le_succ j₂)) h1inc h2inc)) hdel
  · right; refine Filter.eventually_of_mem hmem_nhds fun y hy ↦ ?_
    rcases le_total y (z k) with hle | hge
    · exact h1inc.monotoneOn ⟨hy.1, hle⟩ ⟨(hz (hj₁s ▸ Fin.castSucc_lt_succ)).le, le_rfl⟩ hle
    · exact h2dec.antitoneOn ⟨le_rfl, (hz (hj₂c ▸ Fin.castSucc_lt_succ)).le⟩ ⟨hge, hy.2⟩ hge
  · left; refine Filter.eventually_of_mem hmem_nhds fun y hy ↦ ?_
    rcases le_total y (z k) with hle | hge
    · exact h1dec.antitoneOn ⟨hy.1, hle⟩ ⟨(hz (hj₁s ▸ Fin.castSucc_lt_succ)).le, le_rfl⟩ hle
    · exact h2inc.monotoneOn ⟨le_rfl, (hz (hj₂c ▸ Fin.castSucc_lt_succ)).le⟩ ⟨hge, hy.2⟩ hge
  · exact absurd (Or.inr (strictAntiOn_Icc_union (hz.monotone (hj₁s ▸ Fin.castSucc_le_succ j₁))
      (hz.monotone (hj₂c ▸ Fin.castSucc_le_succ j₂)) h1dec h2dec)) hdel

private lemma sum_fin_sub_eq {n : ℕ} (s : Fin (n + 1) → ℤ) :
    ∑ j : Fin n, (s j.succ - s j.castSucc) = s (Fin.last n) - s 0 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc, Finset.sum_congr rfl (fun i _ ↦
        by rw [show i.castSucc.succ = i.succ.castSucc from Fin.ext rfl]),
      ih (fun i ↦ s i.castSucc), show (Fin.last m).succ = Fin.last (m + 1) from rfl,
      show Fin.castSucc (0 : Fin (m + 1)) = 0 from rfl]
    ring

/-- **Zero-crossings identity**: if $f : \mathbb{R} \to \mathbb{R}$ is continuous, $1$-periodic,
has finitely many local extrema on $[0, 1]$, and vanishes at no local extremum
(`∀ x ∈ Set.Icc 0 1, (IsLocalMin f x ∨ IsLocalMax f x) → f x ≠ 0`), then $f$ has finitely many
zeros in $[0, 1)$ and their count equals twice the number of diagram points in
$(-\infty, 0) \times (0, \infty)$:
$$|\{x \in [0, 1) \mid f(x) = 0\}| = 2\,\mu_f((-\infty, 0) \times (0, \infty)).$$ -/
theorem zero_crossings_eq_two_mul {f : ℝ → ℝ} (hf_per : Function.Periodic f 1)
    (hf_cont : Continuous f) (hfin : HasFiniteLocalExtremaOn 0 1 f)
    (hnz : ∀ x ∈ Set.Icc (0 : ℝ) 1, (IsLocalMin f x ∨ IsLocalMax f x) → f x ≠ 0) :
    {x ∈ Set.Ico (0 : ℝ) 1 | f x = 0}.Finite ∧
      Nat.card {x ∈ Set.Ico (0 : ℝ) 1 | f x = 0} =
        2 * Nat.card {s : (circleSublevelDiagram f).Slot //
          ((circleSublevelDiagram f).point s).1 < 0 ∧
            0 < ((circleSublevelDiagram f).point s).2} := by
  classical
  have hnz_all : ∀ x : ℝ, (IsLocalMin f x ∨ IsLocalMax f x) → f x ≠ 0 := fun x hx ↦ by
    let y : ℝ := Int.fract x
    have hy_eq : y + (⌊x⌋ : ℝ) = ((1 : ℕ) : ℝ) * x := by
      rw [Nat.cast_one, one_mul]; exact Int.fract_add_floor x
    have hy_extr : IsLocalMin f y ∨ IsLocalMax f y := hx.imp
      (fun h ↦ isLocalMin_of_periodic_mul_nat hf_per Nat.one_pos ⌊x⌋ hy_eq
        (by simp only [Nat.cast_one, one_mul]; exact h))
      (fun h ↦ isLocalMax_of_periodic_mul_nat hf_per Nat.one_pos ⌊x⌋ hy_eq
        (by simp only [Nat.cast_one, one_mul]; exact h))
    rw [← periodic_fract_eq hf_per x]; exact hnz y (fract_mem_Icc x) hy_extr
  obtain ⟨x₀, _, hx₀⟩ := exists_forall_le_of_periodic hf_per hf_cont
  have hx₀_nz : f x₀ ≠ 0 := hnz_all x₀ (Or.inr (Filter.Eventually.of_forall hx₀))
  have hshift_bij : {x ∈ Set.Ico (0 : ℝ) 1 | f x = 0} ≃
      {y ∈ Set.Ico x₀ (x₀ + 1) | f y = 0} :=
    { toFun := fun ⟨x, _, hfx⟩ ↦ ⟨x₀ + Int.fract (x - x₀),
        ⟨by linarith [Int.fract_nonneg (x - x₀)], by linarith [Int.fract_lt_one (x - x₀)]⟩, by
        have hp := (hf_per.int_mul ⌊x - x₀⌋) (x₀ + Int.fract (x - x₀))
        rw [mul_one, show x₀ + Int.fract (x - x₀) + (⌊x - x₀⌋ : ℝ) = x by
          linarith [Int.fract_add_floor (x - x₀)]] at hp
        exact hp.symm.trans hfx⟩
      invFun := fun ⟨y, _, hfy⟩ ↦ ⟨Int.fract y,
        ⟨Int.fract_nonneg y, Int.fract_lt_one y⟩, (periodic_fract_eq hf_per y).trans hfy⟩
      left_inv := fun ⟨x, hx, _⟩ ↦ Subtype.ext <| by
        dsimp only; rw [show x₀ + Int.fract (x - x₀) = x + (-⌊x - x₀⌋ : ℤ) by
          push_cast; linarith [Int.fract_add_floor (x - x₀)],
          Int.fract_add_intCast, Int.fract_eq_self.mpr hx]
      right_inv := fun ⟨y, hy, _⟩ ↦ Subtype.ext <| by
        dsimp only; rw [show Int.fract y - x₀ = (y - x₀) + (-⌊y⌋ : ℤ) by
          push_cast; linarith [Int.fract_add_floor y],
          Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩]
        ring }
  rcases lt_or_gt_of_ne hx₀_nz with hx₀_neg | hx₀_pos
  · have hno_zero_Ico : {x ∈ Set.Ico (0 : ℝ) 1 | f x = 0} = ∅ := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro _; exact (lt_of_le_of_lt (hx₀ x) hx₀_neg).ne
    have hno_slot : IsEmpty {s : (circleSublevelDiagram f).Slot //
        ((circleSublevelDiagram f).point s).1 < 0 ∧
          0 < ((circleSublevelDiagram f).point s).2} := ⟨fun ⟨s, hs⟩ ↦ by
      have hmax_le : sSup (Set.range f) ≤ f x₀ :=
        csSup_le (Set.range_nonempty f) (Set.forall_mem_range.mpr hx₀)
      linarith [hs.2, (supp_circleSublevelDiagram_subset_Icc hf_per hf_cont
        ((circleSublevelDiagram f).point_mem_supp s)).2, hmax_le]⟩
    refine ⟨hno_zero_Ico ▸ Set.finite_empty, ?_⟩
    rw [hno_zero_Ico, Nat.card_eq_fintype_card, Fintype.card_of_isEmpty,
      @Nat.card_of_isEmpty _ hno_slot, mul_zero]
  · obtain ⟨n, z, hn, hz0, hzn, hz, hz_extr, hf_seg⟩ :=
      exists_minimal_strictMono_partition (by linarith : x₀ < x₀ + 1) hf_cont.continuousOn
        (hfin.periodic_shift hf_per x₀)
    let v : Fin (n + 1) → ℝ := f ∘ z
    have hv0 : 0 < v 0 := by dsimp [v]; rw [hz0]; exact hx₀_pos
    have hv_last : 0 < v (Fin.last n) := by
      dsimp [v]; rw [hzn]; have h1 := hf_per x₀; rwa [h1]
    have hvnz : ∀ k : Fin (n + 1), v k ≠ 0 := fun k ↦ by
      by_cases hk0 : k.1 = 0
      · rw [show k = 0 from Fin.ext hk0]; exact hv0.ne'
      · by_cases hkn : k.1 = n
        · rw [show k = Fin.last n from Fin.ext hkn]; exact hv_last.ne'
        · exact hnz_all (z k) (hz_extr k (Nat.pos_of_ne_zero hk0) (by have := k.2; omega))
    let Down : Finset (Fin n) := Finset.univ.filter fun j ↦ 0 < v j.castSucc ∧ v j.succ < 0
    let Up : Finset (Fin n) := Finset.univ.filter fun j ↦ v j.castSucc < 0 ∧ 0 < v j.succ
    have hdown_eq_up : Down.card = Up.card := by
      let s : Fin (n + 1) → ℤ := fun k ↦ if 0 < v k then 1 else 0
      have htele := sum_fin_sub_eq s; dsimp only [s] at htele
      rw [ite_eq_left_iff.mpr fun hnot ↦ (hnot hv0).elim,
        ite_eq_left_iff.mpr fun hnot ↦ (hnot hv_last).elim, sub_self] at htele
      have hterm : ∀ j : Fin n, s j.succ - s j.castSucc =
          (if j ∈ Up then (1 : ℤ) else 0) - (if j ∈ Down then 1 else 0) := fun j ↦ by
        rcases lt_or_gt_of_ne (hvnz j.castSucc) with h1 | h1 <;>
          rcases lt_or_gt_of_ne (hvnz j.succ) with h2 | h2
        · simp [s, Up, Down, not_lt_of_gt h1, not_lt_of_gt h2]
        · have hjU : j ∈ Up := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩
          simp [s, Down, not_lt_of_gt h1, h2, hjU]
        · have hjD : j ∈ Down := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩
          simp [s, Up, h1, not_lt_of_gt h2, hjD]
        · simp [s, Up, Down, h1, h2, not_lt_of_gt h1, not_lt_of_gt h2]
      dsimp only [s] at hterm
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_boole, Finset.filter_mem_eq_inter,
        Finset.univ_inter] at htele
      exact_mod_cast (by linarith : (Up.card : ℤ) = (Down.card : ℤ)).symm
    have hD_eq : circleSublevelDiagram f = gridDiagram v := by
      rw [circleSublevelDiagram_eq_sublevelDiagram_of_forall_le hf_per hf_cont hx₀,
        sublevelDiagram_eq_gridDiagram_of_piecewiseMonotone (by linarith) hf_cont.continuousOn
          hz0 hzn hz.monotone fun j ↦ (hf_seg j).imp StrictMonoOn.monotoneOn
          StrictAntiOn.antitoneOn]
      rfl
    let ε : ℝ := (Finset.univ.inf' Finset.univ_nonempty (fun k : Fin (n + 1) ↦ |v k|)) / 2
    have hε_pos : 0 < ε := half_pos ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr
      fun k _ ↦ abs_pos.mpr (hvnz k))
    have hε_lt : ∀ k : Fin (n + 1), ε < |v k| := fun k ↦ by
      have hle : 2 * ε ≤ |v k| := by
        dsimp [ε]; linarith [Finset.inf'_le (fun i : Fin (n + 1) ↦ |v i|) (Finset.mem_univ k)]
      linarith
    have hslot_eq : Nat.card {s : (circleSublevelDiagram f).Slot //
        ((circleSublevelDiagram f).point s).1 < 0 ∧
          0 < ((circleSublevelDiagram f).point s).2} =
        (circleSublevelDiagram f).rectCount (-ε) ε := by
      let D := circleSublevelDiagram f; have hrs : (-ε) < ε := by linarith
      have hslot_cond : ∀ s : D.Slot, ((D.point s).1 < 0 ∧ 0 < (D.point s).2) ↔
          ((D.point s).1 ≤ -ε ∧ ε < (D.point s).2) := fun s ↦ by
        obtain ⟨i, j, _, hij⟩ :=
          supp_gridDiagram_subset_pairs v (by rw [← hD_eq]; exact D.point_mem_supp s)
        have hpt : D.point s = (v i, v j) := hij
        rw [hpt]; have hi := hε_lt i; have hj := hε_lt j
        refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
        rw [abs_of_neg h1] at hi; rw [abs_of_pos h2] at hj; exact ⟨by linarith, hj⟩
      have hfinR : {p ∈ D.supp | p.1 ≤ -ε ∧ ε < p.2}.Finite :=
        (D.finite_supp_pers_gt (ε - (-ε)) (by linarith)).subset fun p ⟨hp, _⟩ ↦
          ⟨hp, by linarith⟩
      let eSlot : {s : D.Slot // (D.point s).1 < 0 ∧ 0 < (D.point s).2} ≃
          Σ p : hfinR.toFinset, Fin (D.mult p.1) :=
        { toFun := fun s ↦ ⟨⟨s.1.1, hfinR.mem_toFinset.mpr
            ⟨Fin.pos s.1.2, (hslot_cond s.1).mp s.2⟩⟩, s.1.2⟩
          invFun := fun x ↦ ⟨⟨x.1.1, x.2⟩, (hslot_cond ⟨x.1.1, x.2⟩).mpr
            (hfinR.mem_toFinset.mp x.1.2).2⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      rw [Nat.card_congr eSlot, Nat.card_eq_fintype_card, Fintype.card_sigma]
      simp only [Fintype.card_fin, Finset.sum_coe_sort]
      rw [D.rectCount_eq_sum_of_subset hrs (fun p hp ↦ hfinR.mem_toFinset.mpr hp)]
      exact Finset.sum_congr rfl fun p hp ↦
        (ite_eq_left_iff.mpr fun hn ↦ (hn (hfinR.mem_toFinset.mp hp).2).elim).symm
    have hrect_eq_down : (circleSublevelDiagram f).rectCount (-ε) ε = Down.card := by
      rw [hD_eq, rectCount_gridDiagram v (by linarith : -ε < ε), gridRectCount_eq]
      have hsup : ε < Finset.univ.sup' Finset.univ_nonempty v :=
        (abs_of_pos hv0 ▸ hε_lt 0).trans_le (Finset.le_sup' v (Finset.mem_univ 0))
      rw [ite_eq_left_iff.mpr fun hn ↦ (hn hsup).elim]
      have hleft_iff : ∀ l : Fin (n + 1),
          IsLeftEndMeeting v (-ε) ε l ↔ ∃ j : Fin n, j.succ = l ∧ j ∈ Down := fun l ↦ by
        rw [isLeftEndMeeting_iff]; constructor
        · rintro ⟨hprev, j', hlj', hseg, _⟩
          have hvl_lt : v l < 0 := by
            rcases lt_or_gt_of_ne (hvnz l) with hneg | hpos
            · exact hneg
            · linarith [abs_of_pos hpos ▸ hε_lt l, hseg l le_rfl hlj']
          have hl0 : 0 < l.1 := Nat.pos_of_ne_zero fun h0 ↦ by
            have hlz : l = 0 := Fin.ext h0; linarith [hlz ▸ hvl_lt]
          let j : Fin n := ⟨l.1 - 1, by have := l.2; omega⟩
          have hj_succ : j.succ = l := Fin.ext (by dsimp [j]; omega)
          have hprev_gt : ε < v j.castSucc :=
            (show (⟨l.1 - 1, by omega⟩ : Fin (n + 1)) = j.castSucc from Fin.ext rfl) ▸ hprev hl0
          have hvj_pos : 0 < v j.castSucc := by
            rcases lt_or_gt_of_ne (hvnz j.castSucc) with hneg | hpos
            · linarith [abs_of_neg hneg ▸ hε_lt j.castSucc]
            · exact hpos
          exact ⟨j, hj_succ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvj_pos, hj_succ ▸ hvl_lt⟩⟩
        · rintro ⟨j, rfl, hjD⟩
          obtain ⟨hvj_pos, hvjs_neg⟩ := (Finset.mem_filter.mp hjD).2
          have hprev : ∀ _ : 0 < j.succ.1, ε < v ⟨j.succ.1 - 1, by omega⟩ := fun _ ↦
            (show (⟨j.succ.1 - 1, by omega⟩ : Fin (n + 1)) = j.castSucc from Fin.ext rfl) ▸
              (abs_of_pos hvj_pos ▸ hε_lt j.castSucc)
          refine ⟨hprev, j.succ, le_rfl, fun k hk1 hk2 ↦ ?_,
            by have hs := hε_lt j.succ; rw [abs_of_neg hvjs_neg] at hs; linarith⟩
          rw [le_antisymm hk2 hk1]; linarith
      let φ : {j : Fin n // j ∈ Down} → {l : Fin (n + 1) // IsLeftEndMeeting v (-ε) ε l} :=
        fun ⟨j, hj⟩ ↦ ⟨j.succ, (hleft_iff j.succ).mpr ⟨j, rfl, hj⟩⟩
      have hφ_bij : Function.Bijective φ :=
        ⟨fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Subtype.ext (Fin.succ_inj.mp (congrArg Subtype.val h)),
         fun ⟨l, hl⟩ ↦ let ⟨j, hjl, hj⟩ := (hleft_iff l).mp hl; ⟨⟨j, hj⟩, Subtype.ext hjl⟩⟩
      rw [← Nat.card_congr (Equiv.ofBijective φ hφ_bij), Nat.card_eq_fintype_card,
        Fintype.card_coe]
    have hy_oo_of : ∀ (j : Fin n) {y : ℝ}, y ∈ Set.Icc (z j.castSucc) (z j.succ) → f y = 0 →
        y ∈ Set.Ioo (z j.castSucc) (z j.succ) := fun j y hy hfy ↦
      ⟨lt_of_le_of_ne hy.1 fun heq ↦ hvnz j.castSucc (by dsimp [v]; rw [heq, hfy]),
       lt_of_le_of_ne hy.2 fun heq ↦ hvnz j.succ (by dsimp [v]; rw [← heq, hfy])⟩
    have hj_mem_of : ∀ (j : Fin n) {y : ℝ},
        y ∈ Set.Ioo (z j.castSucc) (z j.succ) → f y = 0 → j ∈ Down ∪ Up := by
      intro j y hy hfy
      have hle := (hz (Fin.castSucc_lt_succ (i := j))).le
      rcases hf_seg j with hinc | hdec
      · have hL := hinc ⟨le_rfl, hle⟩ ⟨hy.1.le, hy.2.le⟩ hy.1
        have hR := hinc ⟨hy.1.le, hy.2.le⟩ ⟨hle, le_rfl⟩ hy.2; rw [hfy] at hL hR
        exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL, hR⟩))
      · have hL := hdec ⟨le_rfl, hle⟩ ⟨hy.1.le, hy.2.le⟩ hy.1
        have hR := hdec ⟨hy.1.le, hy.2.le⟩ ⟨hle, le_rfl⟩ hy.2; rw [hfy] at hL hR
        exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hL, hR⟩))
    have hzero_seg : ∀ j : Fin n,
        (∃! x ∈ Set.Icc (z j.castSucc) (z j.succ), f x = 0) ↔ j ∈ Down ∪ Up := fun j ↦ by
      have hle : z j.castSucc ≤ z j.succ := (hz Fin.castSucc_lt_succ).le
      have hinj : Set.InjOn f (Set.Icc (z j.castSucc) (z j.succ)) :=
        (hf_seg j).elim StrictMonoOn.injOn StrictAntiOn.injOn
      refine ⟨fun ⟨x, ⟨hx, hfx⟩, _⟩ ↦ hj_mem_of j (hy_oo_of j hx hfx) hfx, fun hjDU ↦ ?_⟩
      rcases Finset.mem_union.mp hjDU with hjD | hjU
      · obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hjD).2
        obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc' hle hf_cont.continuousOn ⟨h2.le, h1.le⟩
        exact ⟨x, ⟨hx, hfx⟩, fun y ⟨hy, hfy⟩ ↦ hinj hy hx (hfy.trans hfx.symm)⟩
      · obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hjU).2
        obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc hle hf_cont.continuousOn ⟨h1.le, h2.le⟩
        exact ⟨x, ⟨hx, hfx⟩, fun y ⟨hy, hfy⟩ ↦ hinj hy hx (hfy.trans hfx.symm)⟩
    let ψ : {j : Fin n // j ∈ Down ∪ Up} → {y ∈ Set.Ico x₀ (x₀ + 1) | f y = 0} :=
      fun ⟨j, hj⟩ ↦
        let hy := Classical.choose_spec ((hzero_seg j).mpr hj)
        ⟨Classical.choose ((hzero_seg j).mpr hj),
          ⟨(hz0 ▸ hz.monotone (Fin.zero_le j.castSucc)).trans hy.1.1.1,
           (hy_oo_of j hy.1.1 hy.1.2).2.trans_le (hzn ▸ hz.monotone (Fin.le_last j.succ))⟩,
          hy.1.2⟩
    have hψ_bij : Function.Bijective ψ := by
      refine ⟨fun ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩ heq ↦ ?_, fun ⟨y, hy, hfy⟩ ↦ ?_⟩
      · by_contra hne
        have hy1 := (Classical.choose_spec ((hzero_seg j₁).mpr hj₁)).1
        have hy2 := (Classical.choose_spec ((hzero_seg j₂).mpr hj₂)).1
        have heq_y : Classical.choose ((hzero_seg j₁).mpr hj₁) =
            Classical.choose ((hzero_seg j₂).mpr hj₂) := congrArg Subtype.val heq
        have hy1_oo := hy_oo_of j₁ hy1.1 hy1.2; have hy2_oo := hy_oo_of j₂ hy2.1 hy2.2
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne (fun h ↦ hne (Subtype.ext h))) with hlt | hgt
        · linarith [hy1_oo.2, hy2_oo.1, heq_y,
            (hz.monotone (Fin.mk_le_mk.mpr hlt) : z j₁.succ ≤ z j₂.castSucc)]
        · linarith [hy2_oo.2, hy1_oo.1, heq_y,
            (hz.monotone (Fin.mk_le_mk.mpr hgt) : z j₂.succ ≤ z j₁.castSucc)]
      · let S := Finset.univ.filter fun i : Fin (n + 1) ↦ z i ≤ y
        have hS_ne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz0 ▸ hy.1⟩⟩
        let i₀ := S.max' hS_ne
        have hi₀_le : z i₀ ≤ y := (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2
        let j : Fin n := ⟨i₀.1, hz.lt_iff_lt.mp (hi₀_le.trans_lt (hzn ▸ hy.2))⟩
        have hj_ico : y ∈ Set.Ico (z j.castSucc) (z j.succ) := by
          refine ⟨hi₀_le, ?_⟩; by_contra hge; push Not at hge
          have hval : j.succ.1 ≤ i₀.1 :=
            Finset.le_max' S j.succ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩)
          dsimp [j] at hval; omega
        have hj_mem := hj_mem_of j (hy_oo_of j ⟨hj_ico.1, hj_ico.2.le⟩ hfy) hfy
        refine ⟨⟨j, hj_mem⟩, Subtype.ext ?_⟩
        exact ((Classical.choose_spec ((hzero_seg j).mpr hj_mem)).2 y
          ⟨⟨hj_ico.1, hj_ico.2.le⟩, hfy⟩).symm
    let hzero_Ico_bij := (Equiv.ofBijective ψ hψ_bij).symm
    have hdisj : Disjoint Down Up := Finset.disjoint_left.mpr fun j hjD hjU ↦ by
      linarith [(Finset.mem_filter.mp hjD).2.1, (Finset.mem_filter.mp hjU).2.1]
    refine ⟨@Set.toFinite _ _ (Finite.of_equiv _ (hshift_bij.trans hzero_Ico_bij).symm), ?_⟩
    rw [Nat.card_congr (hshift_bij.trans hzero_Ico_bij), Nat.card_eq_fintype_card,
      Fintype.card_coe, Finset.card_union_of_disjoint hdisj, ← hdown_eq_up, ← two_mul,
      ← hrect_eq_down, ← hslot_eq]

/-- Multiplicity-sum form of the zero-crossings identity: the number of zeros of $f$ in
$[0, 1)$ equals $2 \sum_{p \in \mathrm{supp}(D(f)),\, p_1 < 0 < p_2} \langle p \rangle_f$. -/
theorem zero_crossings_eq_two_mul_sum {f : ℝ → ℝ} (hf_per : Function.Periodic f 1)
    (hf_cont : Continuous f) (hfin : HasFiniteLocalExtremaOn 0 1 f)
    (hnz : ∀ x ∈ Set.Icc (0 : ℝ) 1, (IsLocalMin f x ∨ IsLocalMax f x) → f x ≠ 0) :
    Nat.card {x ∈ Set.Ico (0 : ℝ) 1 | f x = 0} =
      2 * ∑ p ∈ (finite_supp_circleSublevelDiagram hf_per hf_cont hfin).toFinset.filter
        (fun p : ℝ × ℝ ↦ p.1 < 0 ∧ 0 < p.2), (circleSublevelDiagram f).mult p := by
  classical
  let D := circleSublevelDiagram f
  let hfinD := finite_supp_circleSublevelDiagram hf_per hf_cont hfin
  let S' := hfinD.toFinset.filter fun p : ℝ × ℝ ↦ p.1 < 0 ∧ 0 < p.2
  let e : {s : D.Slot // (D.point s).1 < 0 ∧ 0 < (D.point s).2} ≃
      Σ p : S', Fin (D.mult p.1) :=
    { toFun := fun s ↦ ⟨⟨s.1.1, Finset.mem_filter.mpr
        ⟨hfinD.mem_toFinset.mpr (Fin.pos s.1.2), s.2⟩⟩, s.1.2⟩
      invFun := fun x ↦ ⟨⟨x.1.1, x.2⟩, (Finset.mem_filter.mp x.1.2).2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [(zero_crossings_eq_two_mul hf_per hf_cont hfin hnz).2, Nat.card_congr e,
    Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp only [Fintype.card_fin, Finset.sum_coe_sort]; rfl

end Papers.arxiv_2205_14390
