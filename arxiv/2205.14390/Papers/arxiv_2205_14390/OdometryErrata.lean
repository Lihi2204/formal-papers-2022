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
public import PaperLib.AlgebraicTopology.PersistentHomology.OneDimSublevel.IntervalDiagram
public import PaperLib.AlgebraicTopology.PersistentHomology.OneDimSublevel.LocalMinPairing
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Connected.Basic
public import Papers.arxiv_2205_14390.Defs
public import Papers.arxiv_2205_14390.NoiselessEstimation
public import Papers.arxiv_2205_14390.OdometryAndSampling

import PaperLib.AlgebraicTopology.PersistentHomology.OneDimSublevel.Grid
import PaperLib.AlgebraicTopology.PersistentHomology.OneDimSublevel.GridStability
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.Order.Compact
import Papers.arxiv_2205_14390.ErrataCounterexamples

import all PaperLib.AlgebraicTopology.PersistentHomology.OneDimSublevel.LocalMinPairing

/-!
# Odometry Errata Counterexamples (`arXiv:2205.14390v1`)

This module formalizes three errata counterexamples related to the Section 5 odometry hypotheses
and directional escape-radius formulation in `arXiv:2205.14390v1` (`sn-article.tex`), proved
under standard Lean axioms:

- **Boundary effect on `[0, 1]` without `∀ x, f x ≤ f 0` (`erratum_odometry_boundary_effect`)**:
  for `f x = -cos (2πx)` and `γ t = 2t` (`N = 2`, `τ = 1 / 4`), all interval separation and
  non-degeneracy hypotheses hold except `∀ x, f x ≤ f 0`, yet `Nat.card (LocalMinSet 0 1 f) = 2`,
  `Nat.card (prominentLocalMinSet (f ∘ γ) τ) = 3 ∉ {N * 2, N}`, and both `noisyDiagramGcd` and
  `clusteringDiagramGcd` evaluate to `3 ≠ N`.
- **Continuous bounded noise with infinitely many minima
  (`erratum_odometry_continuous_noise_infinite_minima`)**: for `f x = cos (2πx)`, `γ t = 2t`,
  `ε = 1 / 10`, and `τ = 1 / 4`, the continuous bounded perturbation
  `W t = max (-9 / 10) (f (γ t)) - f (γ t)` (`|W t| ≤ ε`) flattens the valley around `t = 1 / 4`
  so that `S = noisySignal f γ W` has infinitely many topological prominent local minima on
  `(9 / 40, 11 / 40)`, violates `HasFiniteLocalExtremaOn 0 1 S`, and leaves
  `Nat.card (prominentLocalMinSet S τ) = 0 ≠ 2`.
- **Empty simultaneous two-sided escape radius vs. directional `odometryEscapeBound`
  (`erratum_odometry_escape_radius_empty`)**: for the `1`-periodic continuous piecewise-linear
  asymmetric spike `asymmetricSpike`, `γ t = 2t`, `ε = 1 / 10`, `τ = 1 / 4`, `ν = τ + 2 * ε`, and
  `x₀ = 1 / 3`, the simultaneous two-sided escape set
  `{r > 0 | f (x₀ + r) - f x₀ > ν ∧ f (x₀ - r) - f x₀ > ν}` is empty, whereas
  `0 < odometryEscapeBound f ν ≤ 2 / 3`.
-/

public section

namespace Papers.arxiv_2205_14390

open AlgebraicTopology

/-! ### Private diagram, trigonometric, continuity, and pairing helpers -/

private lemma deathOfLocalMin_of_not_finite {a b : ℝ} {f : ℝ → ℝ}
    (hnot : ¬ HasFiniteLocalExtremaOn a b f) (c : LocalMinSet a b f) :
    deathOfLocalMin a b f c = f c.1 := by
  classical
  change (if h : a < b ∧ ContinuousOn f (Set.Icc a b) ∧
      {x ∈ Set.Icc a b | IsLocalMinOn f (Set.Icc a b) x ∨ IsLocalMaxOn f (Set.Icc a b) x}.Finite
    then _ else f c.1) = f c.1
  exact dite_eq_right_iff.mpr fun h ↦ absurd ((hasFiniteLocalExtremaOn_iff a b f).mpr h.2.2) hnot

private lemma card_slot_nsmul_single {n : ℕ} (hn : 0 < n) {p : ℝ × ℝ} (hp : p.1 < p.2) :
    Nat.card (n • LocallyFiniteDiagram.single p hp).Slot = n := by
  let D := n • LocallyFiniteDiagram.single p hp
  have heq : ∀ s : D.Slot, D.point s = p := fun s ↦ by
    have hmem := D.point_mem_supp s
    rw [LocallyFiniteDiagram.supp_smul_nat hn.ne', LocallyFiniteDiagram.supp_single] at hmem
    exact Set.mem_singleton_iff.mp hmem
  let e : D.Slot ≃ {s : D.Slot // D.point s = p} :=
    { toFun := fun s ↦ ⟨s, heq s⟩
      invFun := fun s ↦ s.1
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, D.card_fiberSlot p,
    LocallyFiniteDiagram.smul_nat_mult, LocallyFiniteDiagram.single_mult,
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one]

private lemma diagramSeparation_single (b d : ℝ) (hbd : b < d) :
    diagramSeparation (LocallyFiniteDiagram.single (b, d) hbd) = (d - b) / 2 := by
  let D := LocallyFiniteDiagram.single (b, d) hbd
  have hp_supp : (b, d) ∈ D.supp := by simp [D]
  have hsupp : D.supp = {(b, d)} := LocallyFiniteDiagram.supp_single (b, d) hbd
  have hdiag : dist (b, d) (diagonalProj (b, d)) = (d - b) / 2 := by
    rw [dist_diagonalProj, abs_of_pos (sub_pos.mpr hbd)]
  refine le_antisymm ((le_dist_diagonalProj_of_mem_supp hp_supp).trans_eq hdiag) ?_
  rw [le_diagramSeparation_iff ⟨(b, d), hp_supp⟩]
  refine ⟨fun p hp q hq hpq ↦ ?_, fun p hp ↦ ?_⟩
  · rw [hsupp] at hp hq; rw [hp, hq] at hpq; exact absurd rfl hpq
  · rw [hsupp] at hp; rw [hp, hdiag]

private lemma gridDiagram_max_min_max {a b : ℝ} (hba : b < a) :
    gridDiagram ![a, b, a] = LocallyFiniteDiagram.single (b, a) hba := by
  classical
  refine eq_of_rectCount_eq fun r s hrs ↦ ?_
  rw [rectCount_gridDiagram_alternating (K := 0) (pts := fun _ ↦ (b, a))
    (fun _ ↦ hba) (fun _ _ _ ↦ le_rfl) (fun _ ↦ le_rfl)
    (fun k ↦ by fin_cases k; rfl) (fun k ↦ by fin_cases k; rfl) rfl hrs,
    LocallyFiniteDiagram.rectCount_single hba hrs, Nat.card_eq_fintype_card,
    Fintype.card_subtype, Finset.card_filter, Fin.sum_univ_one]

private lemma vShape_circleDiagram_props {f : ℝ → ℝ} {c : ℝ}
    (hf_per : Function.Periodic f 1) (hf_cont : Continuous f) (hf_max : ∀ x, f x ≤ f 0)
    (hc0 : 0 < c) (hc1 : c < 1) (hf0 : f 0 = 1) (hfc : f c = -1) (hf1 : f 1 = 1)
    (hL : StrictAntiOn f (Set.Icc 0 c)) (hR : StrictMonoOn f (Set.Icc c 1)) :
    HasFiniteLocalExtremaOn 0 1 f ∧
      sublevelDiagram 0 1 f = LocallyFiniteDiagram.single (-1, 1) (by norm_num) ∧
      circleSublevelDiagram f = LocallyFiniteDiagram.single (-1, 1) (by norm_num) ∧
      IsNonDegeneratePeriodic f ∧
      1 ≤ diagramSeparation (circleSublevelDiagram f) := by
  let z : Fin 3 → ℝ := ![0, c, 1]
  have hz_strict : StrictMono z := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;>
      first | exact absurd hij (by decide) | (dsimp [z]; linarith)
  have hfin : HasFiniteLocalExtremaOn 0 1 f := by
    rw [hasFiniteLocalExtremaOn_iff]
    refine finite_localExtrema_of_strictMono_partition (rfl : z 0 = 0) (rfl : z (Fin.last 2) = 1)
      hz_strict fun j ↦ ?_
    fin_cases j <;> dsimp [z] <;> [exact Or.inr hL; exact Or.inl hR]
  have hsub : sublevelDiagram 0 1 f = LocallyFiniteDiagram.single (-1, 1) (by norm_num) := by
    rw [sublevelDiagram_eq_gridDiagram_of_piecewiseMonotone zero_le_one hf_cont.continuousOn
      rfl rfl hz_strict.monotone fun j ↦ by
        fin_cases j <;> dsimp [z] <;> [exact Or.inr hL.antitoneOn; exact Or.inl hR.monotoneOn]]
    have hv : (fun i : Fin 3 ↦ f (z i)) = ![1, -1, 1] := by
      funext i; fin_cases i <;> [exact hf0; exact hfc; exact hf1]
    change gridDiagram (fun i : Fin 3 ↦ f (z i)) = _; rw [hv, gridDiagram_max_min_max]
  have hcirc : circleSublevelDiagram f = LocallyFiniteDiagram.single (-1, 1) (by norm_num) := by
    rw [circleSublevelDiagram_eq_sublevelDiagram_zero_one hf_per hf_cont fun x _ ↦ hf_max x, hsub]
  have hnd : IsNonDegeneratePeriodic f := by
    rw [isNonDegeneratePeriodic_iff, hcirc, diagramGcd_def]; simp
  have hsep : 1 ≤ diagramSeparation (circleSublevelDiagram f) := by
    rw [hcirc, diagramSeparation_single (-1) 1 (by norm_num)]; norm_num
  exact ⟨hfin, hsub, hcirc, hnd, hsep⟩

private lemma cos_two_pi_add_one (x : ℝ) :
    Real.cos (2 * Real.pi * (x + 1)) = Real.cos (2 * Real.pi * x) := by
  rw [mul_add, mul_one, Real.cos_add_two_pi]

private lemma strictAntiOn_cos_two_pi_Icc_zero_half :
    StrictAntiOn (fun x : ℝ ↦ Real.cos (2 * Real.pi * x)) (Set.Icc 0 (1 / 2)) := by
  intro x hx y hy hxy
  exact Real.strictAntiOn_cos
    ⟨by nlinarith [hx.1, Real.pi_pos], by nlinarith [hx.2, Real.pi_pos]⟩
    ⟨by nlinarith [hy.1, Real.pi_pos], by nlinarith [hy.2, Real.pi_pos]⟩
    (mul_lt_mul_of_pos_left hxy (by positivity))

private lemma strictMonoOn_cos_two_pi_Icc_half_one :
    StrictMonoOn (fun x : ℝ ↦ Real.cos (2 * Real.pi * x)) (Set.Icc (1 / 2) 1) := by
  intro x hx y hy hxy
  have heq : ∀ z : ℝ, Real.cos (2 * Real.pi * z) = -Real.cos (2 * Real.pi * (z - 1 / 2)) :=
    fun z ↦ by
      rw [show 2 * Real.pi * z = 2 * Real.pi * (z - 1 / 2) + Real.pi by ring, Real.cos_add_pi]
  dsimp only
  rw [heq x, heq y, neg_lt_neg_iff]
  exact strictAntiOn_cos_two_pi_Icc_zero_half
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
    ⟨by linarith [hy.1], by linarith [hy.2]⟩ (by linarith)

private lemma isReparametrization_two_mul : IsReparametrization (fun t : ℝ ↦ 2 * t) 2 := by
  rw [isReparametrization_iff]
  refine ⟨by norm_num, fun x _ y _ hxy ↦ by dsimp only; linarith, by fun_prop,
    by norm_num, by norm_num⟩

private lemma periodic_fract_eq_self {f : ℝ → ℝ} (hf : Function.Periodic f 1) (x : ℝ) :
    f (Int.fract x) = f x := by
  have h := (hf.int_mul ⌊x⌋) (Int.fract x)
  rw [mul_one, Int.fract_add_floor] at h
  exact h.symm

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
  rw [← periodic_fract_eq_self hg x, ← periodic_fract_eq_self hg y]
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

/-! ### Asymmetric piecewise-linear periodic spike -/

/-- Periodic extension of the piecewise-linear function on $[0, 1]$ linearly interpolating the
nodes $(0, 1)$, $(1 / 12, -4 / 5)$, $(1 / 3, -1)$, $(11 / 12, -4 / 5)$, and $(1, 1)$. -/
noncomputable def asymmetricSpike (x : ℝ) : ℝ :=
  if Int.fract x ≤ 1 / 12 then 1 - (108 / 5) * Int.fract x
  else if Int.fract x ≤ 1 / 3 then -(4 / 5) - (4 / 5) * (Int.fract x - 1 / 12)
  else if Int.fract x ≤ 11 / 12 then -1 + (12 / 35) * (Int.fract x - 1 / 3)
  else 1 + (108 / 5) * (Int.fract x - 1)

/-- Unapplied definitional equality for `asymmetricSpike`. -/
lemma asymmetricSpike_def :
    asymmetricSpike = fun x ↦
      if Int.fract x ≤ 1 / 12 then 1 - (108 / 5) * Int.fract x
      else if Int.fract x ≤ 1 / 3 then -(4 / 5) - (4 / 5) * (Int.fract x - 1 / 12)
      else if Int.fract x ≤ 11 / 12 then -1 + (12 / 35) * (Int.fract x - 1 / 3)
      else 1 + (108 / 5) * (Int.fract x - 1) := by
  rfl

/-- Pointwise evaluation formula for `asymmetricSpike`. -/
@[simp, grind =]
lemma asymmetricSpike_apply (x : ℝ) :
    asymmetricSpike x =
      if Int.fract x ≤ 1 / 12 then 1 - (108 / 5) * Int.fract x
      else if Int.fract x ≤ 1 / 3 then -(4 / 5) - (4 / 5) * (Int.fract x - 1 / 12)
      else if Int.fract x ≤ 11 / 12 then -1 + (12 / 35) * (Int.fract x - 1 / 3)
      else 1 + (108 / 5) * (Int.fract x - 1) := by
  rfl

/-- The piecewise-linear spike `asymmetricSpike` is $1$-periodic. -/
lemma asymmetricSpike_periodic : Function.Periodic asymmetricSpike 1 := fun x ↦ by
  simp only [asymmetricSpike_apply, Int.fract_add_one]

/-- On $[0, 1]$, `asymmetricSpike x` agrees with its four-segment piecewise-linear formula without
`Int.fract`. -/
lemma asymmetricSpike_eq_on_Icc {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    asymmetricSpike x =
      if x ≤ 1 / 12 then 1 - (108 / 5) * x
      else if x ≤ 1 / 3 then -(4 / 5) - (4 / 5) * (x - 1 / 12)
      else if x ≤ 11 / 12 then -1 + (12 / 35) * (x - 1 / 3)
      else 1 + (108 / 5) * (x - 1) := by
  rcases eq_or_lt_of_le hx.2 with rfl | hlt
  · simp only [asymmetricSpike_apply, Int.fract_one]
    rw [ite_eq_left_iff.mpr fun h ↦ (h (by norm_num)).elim,
      ite_eq_right_iff.mpr fun h ↦ (by norm_num at h : False).elim,
      ite_eq_right_iff.mpr fun h ↦ (by norm_num at h : False).elim,
      ite_eq_right_iff.mpr fun h ↦ (by norm_num at h : False).elim]
    norm_num
  · simp only [asymmetricSpike_apply, Int.fract_eq_self.mpr ⟨hx.1, hlt⟩]

/-- Global continuity of `asymmetricSpike`. -/
theorem continuous_asymmetricSpike : Continuous asymmetricSpike := by
  let s3 : ℝ → ℝ := fun x ↦
    if x ≤ 11 / 12 then -1 + (12 / 35) * (x - 1 / 3) else 1 + (108 / 5) * (x - 1)
  have hs3 : Continuous s3 := Continuous.if_le (by fun_prop) (by fun_prop)
    continuous_id continuous_const fun x hx ↦ by rw [hx]; norm_num
  let s2 : ℝ → ℝ := fun x ↦ if x ≤ 1 / 3 then -(4 / 5) - (4 / 5) * (x - 1 / 12) else s3 x
  have hs2 : Continuous s2 := Continuous.if_le (by fun_prop) hs3 continuous_id continuous_const
    fun x hx ↦ by
      dsimp [s3]; rw [hx, ite_eq_left_iff.mpr fun h ↦ (h (by norm_num)).elim]; norm_num
  let s1 : ℝ → ℝ := fun x ↦ if x ≤ 1 / 12 then 1 - (108 / 5) * x else s2 x
  have hs1 : Continuous s1 := Continuous.if_le (by fun_prop) hs2 continuous_id continuous_const
    fun x hx ↦ by
      dsimp [s2]; rw [hx, ite_eq_left_iff.mpr fun h ↦ (h (by norm_num)).elim]; norm_num
  exact continuous_of_periodic_continuousOn_Icc asymmetricSpike_periodic
    (hs1.continuousOn.congr fun x hx ↦ asymmetricSpike_eq_on_Icc hx)

private lemma asymmetricSpike_strictAntiOn :
    StrictAntiOn asymmetricSpike (Set.Icc 0 (1 / 3)) := fun x hx y hy hxy ↦ by
  rw [asymmetricSpike_eq_on_Icc ⟨hx.1, hx.2.trans (by norm_num)⟩,
    asymmetricSpike_eq_on_Icc ⟨hy.1, hy.2.trans (by norm_num)⟩]
  split_ifs <;> linarith [hx.1, hx.2, hy.1, hy.2]

private lemma asymmetricSpike_strictMonoOn :
    StrictMonoOn asymmetricSpike (Set.Icc (1 / 3) 1) := fun x hx y hy hxy ↦ by
  rw [asymmetricSpike_eq_on_Icc ⟨(by norm_num : (0 : ℝ) ≤ 1 / 3).trans hx.1, hx.2⟩,
    asymmetricSpike_eq_on_Icc ⟨(by norm_num : (0 : ℝ) ≤ 1 / 3).trans hy.1, hy.2⟩]
  split_ifs <;> linarith [hx.1, hx.2, hy.1, hy.2]

private lemma asymmetricSpike_bounds (x : ℝ) :
    -1 ≤ asymmetricSpike x ∧ asymmetricSpike x ≤ 1 := by
  have hu : Int.fract x ∈ Set.Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
  rw [asymmetricSpike_apply]
  split_ifs <;> constructor <;> linarith [hu.1, hu.2]

private lemma asymmetricSpike_val_zero : asymmetricSpike 0 = 1 := by
  simp [asymmetricSpike_apply]

private lemma asymmetricSpike_val_third : asymmetricSpike (1 / 3) = -1 := by
  rw [asymmetricSpike_eq_on_Icc ⟨by norm_num, by norm_num⟩]; norm_num

private lemma asymmetricSpike_val_one : asymmetricSpike 1 = 1 := by
  simp

private lemma asymmetricSpike_localMinSet : LocalMinSet 0 1 asymmetricSpike = {1 / 3} := by
  ext x
  refine ⟨fun hx ↦ ?_, ?_⟩
  · obtain ⟨hxIcc, hxmin⟩ := mem_localMinSet_iff.mp hx
    rw [IsLocalMinOn, IsMinFilter, Filter.eventually_iff, Metric.mem_nhdsWithin_iff] at hxmin
    rcases hxmin with ⟨r, hr_pos, hr_sub⟩
    rw [Set.mem_singleton_iff]
    rcases lt_trichotomy x (1 / 3) with hlt | rfl | hgt
    · set y := min (1 / 3) (x + r / 2)
      have hxy : x < y := lt_min hlt (by linarith)
      have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨hxIcc.1.trans hxy.le, (min_le_left _ _).trans (by norm_num)⟩
      have hyB : y ∈ Metric.ball x r ∩ Set.Icc 0 1 := ⟨by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hxy.le)]
        linarith [min_le_right (1 / 3) (x + r / 2)], hyIcc⟩
      exact absurd (hr_sub hyB) (not_le_of_gt (asymmetricSpike_strictAntiOn
        ⟨hxIcc.1, hlt.le⟩ ⟨hyIcc.1, min_le_left _ _⟩ hxy))
    · rfl
    · set y := max (1 / 3) (x - r / 2)
      have hyx : y < x := max_lt hgt (by linarith)
      have hyIcc : y ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨(by norm_num : (0 : ℝ) ≤ 1 / 3).trans (le_max_left _ _), hyx.le.trans hxIcc.2⟩
      have hyB : y ∈ Metric.ball x r ∩ Set.Icc 0 1 := ⟨by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hyx.le)]
        linarith [le_max_right (1 / 3) (x - r / 2)], hyIcc⟩
      exact absurd (hr_sub hyB) (not_le_of_gt (asymmetricSpike_strictMonoOn
        ⟨le_max_left _ _, hyIcc.2⟩ ⟨hgt.le, hxIcc.2⟩ hyx))
  · rintro rfl
    refine mem_localMinSet_iff.mpr ⟨⟨by norm_num, by norm_num⟩, ?_⟩
    exact IsLocalMin.isLocalMinOn (Filter.Eventually.of_forall fun y ↦ by
      rw [asymmetricSpike_val_third]; exact (asymmetricSpike_bounds y).1) _

private lemma exists_int_dist_lt_of_asymmetricSpike_gt {y : ℝ}
    (hy : -(11 / 20 : ℝ) < asymmetricSpike y) : ∃ k : ℤ, |y - (k : ℝ)| < 1 / 12 := by
  have hu0 : 0 ≤ Int.fract y := Int.fract_nonneg y
  have hu1 : Int.fract y < 1 := Int.fract_lt_one y
  have hor : Int.fract y < 1 / 12 ∨ 11 / 12 < Int.fract y := by
    by_contra hnot; push Not at hnot
    rw [asymmetricSpike_apply] at hy
    split_ifs at hy with h1 h2 h3
    · have hEq : Int.fract y = 1 / 12 := le_antisymm h1 hnot.1
      rw [hEq] at hy; norm_num at hy
    · linarith
    · linarith
    · exact absurd (hnot.2.trans_lt (not_le.mp h3)) (lt_irrefl _)
  rcases hor with hL | hR
  · refine ⟨⌊y⌋, ?_⟩
    rw [show y - (⌊y⌋ : ℝ) = Int.fract y by linarith [Int.fract_add_floor y], abs_of_nonneg hu0]
    exact hL
  · refine ⟨⌊y⌋ + 1, ?_⟩
    have hfl : y - ((⌊y⌋ + 1 : ℤ) : ℝ) = Int.fract y - 1 := by
      push_cast; linarith [Int.fract_add_floor y]
    rw [hfl, abs_of_neg (by linarith)]
    linarith

/-! ### Three odometry counterexamples -/

/-- For `f x = -cos (2πx)`, `γ t = 2t` (`N = 2`), and `τ = 1 / 4`, every interval separation and
non-degeneracy hypothesis holds except the endpoint global-maximum condition `∀ x, f x ≤ f 0`,
causing `Nat.card (LocalMinSet 0 1 f) = 2`, `Nat.card (prominentLocalMinSet (f ∘ γ) τ) = 3`
(distinct from both `N * 2` and `N`), and `noisyDiagramGcd = clusteringDiagramGcd = 3 ≠ N`. -/
theorem erratum_odometry_boundary_effect :
    let f : ℝ → ℝ := fun x ↦ -Real.cos (2 * Real.pi * x)
    let γ : ℝ → ℝ := fun t ↦ 2 * t
    let N : ℕ := 2
    let τ : ℝ := 1 / 4
    Function.Periodic f 1 ∧ Continuous f ∧ HasFiniteLocalExtremaOn 0 1 f ∧
      IsNonDegeneratePeriodic f ∧ IsReparametrization γ N ∧
      diagramSeparation (sublevelDiagram 0 1 (f ∘ γ)) = 1 ∧
      0 < τ ∧ τ < 1 / 3 ∧
      Nat.card (LocalMinSet 0 1 f) = 2 ∧
      Nat.card (LocalMinSet 0 1 (f ∘ γ)) = 3 ∧
      Nat.card (prominentLocalMinSet (f ∘ γ) τ) = 3 ∧
      Nat.card (prominentLocalMinSet (f ∘ γ) τ) ≠ N * Nat.card (LocalMinSet 0 1 f) ∧
      Nat.card (prominentLocalMinSet (f ∘ γ) τ) ≠ N ∧
      noisyDiagramGcd (sublevelDiagram 0 1 (f ∘ γ)) τ = 3 ∧
      noisyDiagramGcd (sublevelDiagram 0 1 (f ∘ γ)) τ ≠ N ∧
      clusteringDiagramGcd (sublevelDiagram 0 1 (f ∘ γ)) τ = 3 ∧
      clusteringDiagramGcd (sublevelDiagram 0 1 (f ∘ γ)) τ ≠ N := by
  intro f γ N τ
  obtain ⟨hf_per, hf_cont, hf_fin, hnd, hγ, hsub_f, _, hsub_fg, hgcd_fg, _, _⟩ :=
    erratum_prop_N_boundary_effect
  have hsep_fg : diagramSeparation (sublevelDiagram 0 1 (f ∘ γ)) = 1 := by
    rw [hsub_fg, diagramSeparation_smul_nat (by norm_num),
      diagramSeparation_single (-1) 1 (by norm_num)]
    norm_num
  have hcard_f : Nat.card (LocalMinSet 0 1 f) = 2 := by
    obtain ⟨ef, _⟩ := exists_bijection_localMin_slots zero_lt_one hf_cont.continuousOn
      ((hasFiniteLocalExtremaOn_iff 0 1 f).mp hf_fin)
    rw [Nat.card_congr ef, hsub_f, card_slot_nsmul_single (by norm_num)]
  have hfg_cont : ContinuousOn (f ∘ γ) (Set.Icc 0 1) :=
    (hf_cont.comp (by fun_prop : Continuous γ)).continuousOn
  have hfg_fin : {t ∈ Set.Icc 0 1 |
      IsLocalMinOn (f ∘ γ) (Set.Icc 0 1) t ∨ IsLocalMaxOn (f ∘ γ) (Set.Icc 0 1) t}.Finite := by
    have hfin' := hf_fin.comp_mul_nat hf_per (by norm_num : 0 < 2)
    rw [hasFiniteLocalExtremaOn_iff] at hfin'
    simpa [γ, Function.comp_def] using hfin'
  have hcard_fg : Nat.card (LocalMinSet 0 1 (f ∘ γ)) = 3 := by
    obtain ⟨efg, _⟩ := exists_bijection_localMin_slots zero_lt_one hfg_cont hfg_fin
    rw [Nat.card_congr efg, hsub_fg, card_slot_nsmul_single (by norm_num)]
  have hprom_eq : prominentLocalMinSet (f ∘ γ) τ = LocalMinSet 0 1 (f ∘ γ) := by
    apply Set.Subset.antisymm (prominentLocalMinSet_subset_localMinSet _ _)
    intro t ht
    refine (mem_prominentLocalMinSet_iff (f ∘ γ) τ t).mpr ⟨⟨t, ht⟩, rfl, ?_⟩
    have hmem := localMin_mem_supp_sublevelDiagram zero_lt_one hfg_cont hfg_fin ⟨t, ht⟩
    rw [hsub_fg, LocallyFiniteDiagram.supp_smul_nat (by norm_num),
      LocallyFiniteDiagram.supp_single, Set.mem_singleton_iff] at hmem
    have hf1 := congrArg Prod.fst hmem
    have hf2 := congrArg Prod.snd hmem
    dsimp only at hf1 hf2
    rw [hf1, hf2]
    dsimp [τ]; norm_num
  have hcard_prom : Nat.card (prominentLocalMinSet (f ∘ γ) τ) = 3 := by rw [hprom_eq, hcard_fg]
  have hm_refl := IsBottleneckMatched.refl (sublevelDiagram 0 1 (f ∘ γ))
  have hnoisy : noisyDiagramGcd (sublevelDiagram 0 1 (f ∘ γ)) τ = 3 := by
    rw [noisyDiagramGcd_eq_diagramGcd_of_isBottleneckMatched (δ := 1) (ε := 0) hsep_fg.ge
      (by dsimp [τ]; norm_num) (by dsimp [τ]; norm_num) (by dsimp [τ]; norm_num) hm_refl, hgcd_fg]
  have hclust : clusteringDiagramGcd (sublevelDiagram 0 1 (f ∘ γ)) τ = 3 := by
    rw [clusteringDiagramGcd_eq_diagramGcd_of_isBottleneckMatched (δ := 1) (ε := 0) hsep_fg.ge
      (by dsimp [τ]; norm_num) (by dsimp [τ]; norm_num) (by dsimp [τ]; norm_num) hm_refl, hgcd_fg]
  exact ⟨hf_per, hf_cont, hf_fin, hnd, hγ, hsep_fg, by dsimp [τ]; norm_num,
    by dsimp [τ]; norm_num, hcard_f, hcard_fg, hcard_prom, by rw [hcard_prom, hcard_f]; norm_num,
    by rw [hcard_prom]; norm_num, hnoisy, by rw [hnoisy]; norm_num,
    hclust, by rw [hclust]; norm_num⟩

/-- For `f x = cos (2πx)`, `γ t = 2t` (`N = 2`), `ε = 1 / 10`, and `τ = 1 / 4`, the continuous
bounded noise `W t = max (-9 / 10) (f (γ t)) - f (γ t)` (`|W t| ≤ ε`) produces a continuous signal
`S = noisySignal f γ W` equal to `-9 / 10` identically on `(9 / 40, 11 / 40)` and satisfying
`-9 / 10 ≤ S x` everywhere. Consequently `S` admits infinitely many prominent local minima in the
sublevel-component sense, fails `HasFiniteLocalExtremaOn 0 1 S`, and gives
`Nat.card (prominentLocalMinSet S τ) = 0 ≠ 2 * Nat.card (LocalMinSet 0 1 f)`. -/
theorem erratum_odometry_continuous_noise_infinite_minima :
    let f : ℝ → ℝ := fun x ↦ Real.cos (2 * Real.pi * x)
    let γ : ℝ → ℝ := fun t ↦ 2 * t
    let N : ℕ := 2
    let ε : ℝ := 1 / 10
    let τ : ℝ := 1 / 4
    let W : ℝ → ℝ := fun t ↦ max (-9 / 10) (f (γ t)) - f (γ t)
    let S : ℝ → ℝ := noisySignal f γ W
    Function.Periodic f 1 ∧ Continuous f ∧ (∀ x, f x ≤ f 0) ∧
      HasFiniteLocalExtremaOn 0 1 f ∧ IsNonDegeneratePeriodic f ∧
      IsReparametrization γ N ∧ 1 ≤ diagramSeparation (circleSublevelDiagram f) ∧
      0 ≤ ε ∧ 2 * ε < τ ∧ τ < 1 / 3 ∧ Continuous W ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, |W t| ≤ ε) ∧
      Set.Infinite {c ∈ LocalMinSet 0 1 S |
        S c + 2 * τ < 1 ∧
          ∀ y ∈ Set.Icc (S c) 1,
            ∀ x ∈ connectedComponentIn (Set.Icc 0 1 ∩ S ⁻¹' Set.Iic y) c, S c ≤ S x} ∧
      ¬ HasFiniteLocalExtremaOn 0 1 S ∧
      Nat.card (prominentLocalMinSet S τ) = 0 ∧
      Nat.card (prominentLocalMinSet S τ) ≠ N * Nat.card (LocalMinSet 0 1 f) := by
  intro f γ N ε τ W S
  have hf_per : Function.Periodic f 1 := fun x ↦ by dsimp [f]; rw [cos_two_pi_add_one]
  have hf_cont : Continuous f := by fun_prop
  have hf_max : ∀ x, f x ≤ f 0 := fun x ↦ by
    dsimp [f]; rw [mul_zero, Real.cos_zero]; exact Real.cos_le_one _
  have hf0 : f 0 = 1 := by simp [f]
  have hf_half : f (1 / 2) = -1 := by
    dsimp [f]; rw [show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.cos_pi]
  have hf1 : f 1 = 1 := by dsimp [f]; rw [mul_one, Real.cos_two_pi]
  obtain ⟨hf_fin, hsub_f, _, hnd, hsep_f⟩ := vShape_circleDiagram_props hf_per hf_cont hf_max
    (by norm_num) (by norm_num) hf0 hf_half hf1 strictAntiOn_cos_two_pi_Icc_zero_half
    strictMonoOn_cos_two_pi_Icc_half_one
  have hW_cont : Continuous W := by fun_prop
  have hW_bd : ∀ t ∈ Set.Icc (0 : ℝ) 1, |W t| ≤ ε := fun t _ ↦ by
    dsimp [W, ε]
    have hcos_lb : -1 ≤ f (γ t) := Real.neg_one_le_cos _
    rcases le_or_gt (f (γ t)) (-9 / 10) with hle | hgt
    · rw [max_eq_left hle, abs_of_nonneg (by linarith)]; linarith
    · rw [max_eq_right hgt.le, sub_self, abs_zero]; norm_num
  have hS_eq : ∀ t : ℝ, S t = max (-9 / 10) (f (γ t)) := fun t ↦ by
    simp only [S, noisySignal_apply, W]; ring
  have hS_ge : ∀ x : ℝ, -9 / 10 ≤ S x := fun x ↦ by rw [hS_eq x]; exact le_max_left _ _
  have hS_flat : ∀ t ∈ Set.Ioo (9 / 40 : ℝ) (11 / 40), S t = -9 / 10 := fun t ht ↦ by
    let u : ℝ := 4 * Real.pi * t - Real.pi
    have hu_pos : u < 2 / 5 := by nlinarith [ht.2, Real.pi_pos, Real.pi_lt_four]
    have hu_neg : -(2 / 5) < u := by nlinarith [ht.1, Real.pi_pos, Real.pi_lt_four]
    have hu_sq : u ^ 2 ≤ (2 / 5) ^ 2 := by nlinarith
    have hcos_u : 23 / 25 ≤ Real.cos u := by
      linarith [Real.one_sub_sq_div_two_le_cos (x := u)]
    have hfg_lt : f (γ t) ≤ -9 / 10 := by
      have harg : 2 * Real.pi * γ t = u + Real.pi := by dsimp [γ, u]; ring
      dsimp [f]; rw [harg, Real.cos_add_pi]; linarith
    rw [hS_eq t, max_eq_left hfg_lt]
  have hsub_min : Set.Ioo (9 / 40 : ℝ) (11 / 40) ⊆ {c ∈ LocalMinSet 0 1 S |
      S c + 2 * τ < 1 ∧
        ∀ y ∈ Set.Icc (S c) 1,
          ∀ x ∈ connectedComponentIn (Set.Icc 0 1 ∩ S ⁻¹' Set.Iic y) c, S c ≤ S x} := by
    intro c hc
    have hcmin : IsLocalMinOn S (Set.Icc 0 1) c :=
      (IsLocalMin.isLocalMinOn (Filter.Eventually.of_forall fun x ↦
        (hS_flat c hc).symm ▸ hS_ge x) _)
    refine ⟨mem_localMinSet_iff.mpr ⟨⟨by linarith [hc.1], by linarith [hc.2]⟩, hcmin⟩, ?_, ?_⟩
    · rw [hS_flat c hc]; dsimp [τ]; norm_num
    · intro y _ x _; exact (hS_flat c hc).symm ▸ hS_ge x
  have hinf_prom : Set.Infinite {c ∈ LocalMinSet 0 1 S |
      S c + 2 * τ < 1 ∧
        ∀ y ∈ Set.Icc (S c) 1,
          ∀ x ∈ connectedComponentIn (Set.Icc 0 1 ∩ S ⁻¹' Set.Iic y) c, S c ≤ S x} :=
    (Set.Ioo_infinite (by norm_num : (9 / 40 : ℝ) < 11 / 40)).mono hsub_min
  have hnot_fin : ¬ HasFiniteLocalExtremaOn 0 1 S := by
    intro hfin
    rw [hasFiniteLocalExtremaOn_iff] at hfin
    refine Set.Ioo_infinite (by norm_num : (9 / 40 : ℝ) < 11 / 40) (hfin.subset fun c hc ↦ ?_)
    have hc_mem := mem_localMinSet_iff.mp (hsub_min hc).1
    exact ⟨hc_mem.1, Or.inl hc_mem.2⟩
  have hprom_empty : prominentLocalMinSet S τ = ∅ := by
    ext t
    simp only [mem_prominentLocalMinSet_iff, Set.mem_empty_iff_false, iff_false, not_exists,
      not_and]
    intro c hct
    rw [deathOfLocalMin_of_not_finite hnot_fin c, hct, sub_self]
    dsimp [τ]; norm_num
  have hcard_prom : Nat.card (prominentLocalMinSet S τ) = 0 := by rw [hprom_empty]; simp
  have hcard_f : Nat.card (LocalMinSet 0 1 f) = 1 := by
    obtain ⟨ef, _⟩ := exists_bijection_localMin_slots zero_lt_one hf_cont.continuousOn
      ((hasFiniteLocalExtremaOn_iff 0 1 f).mp hf_fin)
    rw [Nat.card_congr ef, hsub_f, ← one_nsmul (LocallyFiniteDiagram.single (-1, 1) _),
      card_slot_nsmul_single Nat.one_pos]
  exact ⟨hf_per, hf_cont, hf_max, hf_fin, hnd, isReparametrization_two_mul, hsep_f,
    by dsimp [ε]; norm_num, by dsimp [ε, τ]; norm_num, by dsimp [τ]; norm_num, hW_cont, hW_bd,
    hinf_prom, hnot_fin, hcard_prom, by rw [hcard_prom, hcard_f]; norm_num⟩

/-- For `f = asymmetricSpike`, `γ t = 2t` (`N = 2`), `ε = 1 / 10`, `τ = 1 / 4`, `ν = τ + 2 * ε`,
and `x₀ = 1 / 3`, every non-degeneracy and separation hypothesis holds, yet the simultaneous
two-sided escape set `{r > 0 | f (x₀ + r) - f x₀ > ν ∧ f (x₀ - r) - f x₀ > ν}` is empty while
the directional escape bound satisfies `0 < odometryEscapeBound f ν ≤ 2 / 3`. -/
theorem erratum_odometry_escape_radius_empty :
    let f : ℝ → ℝ := asymmetricSpike
    let γ : ℝ → ℝ := fun t ↦ 2 * t
    let N : ℕ := 2
    let ε : ℝ := 1 / 10
    let τ : ℝ := 1 / 4
    let ν : ℝ := τ + 2 * ε
    let x₀ : ℝ := 1 / 3
    Function.Periodic f 1 ∧ Continuous f ∧ (∀ x, f x ≤ f 0) ∧
      HasFiniteLocalExtremaOn 0 1 f ∧ IsNonDegeneratePeriodic f ∧
      IsReparametrization γ N ∧ 1 ≤ diagramSeparation (circleSublevelDiagram f) ∧
      0 < τ ∧ 2 * ε < τ ∧ τ < 1 / 3 ∧
      x₀ ∈ (fun t ↦ γ t) '' LocalMinSet 0 1 (f ∘ γ) ∧
      {r : ℝ | 0 < r ∧ ν < f (x₀ + r) - f x₀ ∧ ν < f (x₀ - r) - f x₀} = ∅ ∧
      0 < odometryEscapeBound f ν ∧ odometryEscapeBound f ν ≤ 2 / 3 := by
  intro f γ N ε τ ν x₀
  have hf_per := asymmetricSpike_periodic
  have hf_cont := continuous_asymmetricSpike
  have hf0 : f 0 = 1 := asymmetricSpike_val_zero
  have hf1 : f 1 = 1 := asymmetricSpike_val_one
  have hfx₀ : f x₀ = -1 := asymmetricSpike_val_third
  have hf_max : ∀ x, f x ≤ f 0 := fun x ↦ by rw [hf0]; exact (asymmetricSpike_bounds x).2
  obtain ⟨hf_fin, _, _, hnd, hsep_f⟩ := vShape_circleDiagram_props hf_per hf_cont hf_max
    (by norm_num) (by norm_num) hf0 hfx₀ hf1 asymmetricSpike_strictAntiOn
    asymmetricSpike_strictMonoOn
  have hx₀_mem : x₀ ∈ (fun t ↦ γ t) '' LocalMinSet 0 1 (f ∘ γ) := by
    refine ⟨1 / 6, mem_localMinSet_iff.mpr ⟨⟨by norm_num, by norm_num⟩, ?_⟩,
      by dsimp [γ, x₀]; norm_num⟩
    refine IsLocalMin.isLocalMinOn (Filter.Eventually.of_forall fun t ↦ ?_) _
    dsimp [Function.comp_apply, γ]
    change asymmetricSpike (2 * (1 / 6)) ≤ asymmetricSpike (2 * t)
    rw [show (2 : ℝ) * (1 / 6) = 1 / 3 by norm_num, asymmetricSpike_val_third]
    exact (asymmetricSpike_bounds (2 * t)).1
  have hempty : {r : ℝ | 0 < r ∧ ν < f (x₀ + r) - f x₀ ∧ ν < f (x₀ - r) - f x₀} = ∅ := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro _ hpos hneg
    have hν_val : ν = 9 / 20 := by dsimp [ν, τ, ε]; norm_num
    rw [hν_val, hfx₀] at hpos hneg
    obtain ⟨k₁, hk₁⟩ := exists_int_dist_lt_of_asymmetricSpike_gt
      (by linarith : -(11 / 20) < f (x₀ + r))
    obtain ⟨k₂, hk₂⟩ := exists_int_dist_lt_of_asymmetricSpike_gt
      (by linarith : -(11 / 20) < f (x₀ - r))
    have htri : |2 * x₀ - ((k₁ + k₂ : ℤ) : ℝ)| < 1 / 6 := by
      have hsum :
          2 * x₀ - ((k₁ + k₂ : ℤ) : ℝ) = ((x₀ + r) - (k₁ : ℝ)) + ((x₀ - r) - (k₂ : ℝ)) := by
        push_cast; ring
      rw [hsum]; exact (abs_add_le _ _).trans_lt (by linarith)
    rw [abs_lt] at htri
    have hm_gt : (0 : ℝ) < ((k₁ + k₂ : ℤ) : ℝ) := by dsimp [x₀] at htri; linarith
    have hm_lt : ((k₁ + k₂ : ℤ) : ℝ) < 1 := by dsimp [x₀] at htri; linarith
    have h1 : (0 : ℤ) < k₁ + k₂ := (Int.cast_pos (R := ℝ)).mp hm_gt
    have h2 : k₁ + k₂ < 1 := by exact_mod_cast hm_lt
    omega
  have hν_nonneg : 0 ≤ ν := by dsimp [ν, τ, ε]; norm_num
  have hleft_le : leftEscRadius f ν (1 / 3) ≤ 1 / 3 := by
    refine leftEscRadius_le_of_lt hν_nonneg (by norm_num) ?_
    rw [show (1 / 3 : ℝ) - 1 / 3 = 0 by norm_num, hf0]
    change f x₀ + ν < 1; rw [hfx₀]; dsimp [ν, τ, ε]; norm_num
  have hright_le : rightEscRadius f ν (1 / 3) ≤ 2 / 3 := by
    refine rightEscRadius_le_of_lt hν_nonneg (by norm_num) ?_
    rw [show (1 / 3 : ℝ) + 2 / 3 = 1 by norm_num, hf1]
    change f x₀ + ν < 1; rw [hfx₀]; dsimp [ν, τ, ε]; norm_num
  have hleft_ge : 1 / 4 ≤ leftEscRadius f ν (1 / 3) := by
    rw [leftEscRadius_def]
    have hbdd :
        BddAbove {r : ℝ | 0 ≤ r ∧ ∀ y ∈ Set.Icc (1 / 3 - r) (1 / 3), f y ≤ f (1 / 3) + ν} :=
      ⟨1 / 3, fun r hr ↦ by
        by_contra hgt; push Not at hgt
        have h0 := hr.2 0 ⟨by linarith, by norm_num⟩
        rw [hf0] at h0; change 1 ≤ f x₀ + ν at h0; rw [hfx₀] at h0
        dsimp [ν, τ, ε] at h0; norm_num at h0⟩
    refine le_csSup hbdd ⟨by norm_num, fun y hy ↦ ?_⟩
    have hf_le : f y ≤ f (1 / 12) :=
      asymmetricSpike_strictAntiOn.antitoneOn ⟨by norm_num, by norm_num⟩
        ⟨by linarith [hy.1], hy.2⟩ (by linarith [hy.1])
    have h12 : f (1 / 12) = -(4 / 5) := by
      dsimp [f]; rw [asymmetricSpike_eq_on_Icc ⟨by norm_num, by norm_num⟩]; norm_num
    change f y ≤ f x₀ + ν; rw [hfx₀]
    dsimp [ν, τ, ε]; linarith
  have hesc_eq :
      odometryEscapeBound f ν = max (leftEscRadius f ν (1 / 3)) (rightEscRadius f ν (1 / 3)) := by
    rw [odometryEscapeBound_def, asymmetricSpike_localMinSet, Set.image_singleton,
      csSup_singleton]
  have hesc_pos : 0 < odometryEscapeBound f ν := by
    rw [hesc_eq]; exact lt_of_lt_of_le (by norm_num) (hleft_ge.trans (le_max_left _ _))
  have hesc_le : odometryEscapeBound f ν ≤ 2 / 3 := by
    rw [hesc_eq]; exact max_le (hleft_le.trans (by norm_num)) hright_le
  exact ⟨hf_per, hf_cont, hf_max, hf_fin, hnd, isReparametrization_two_mul, hsep_f,
    by dsimp [τ]; norm_num, by dsimp [ε, τ]; norm_num, by dsimp [τ]; norm_num, hx₀_mem,
    hempty, hesc_pos, hesc_le⟩

end Papers.arxiv_2205_14390
