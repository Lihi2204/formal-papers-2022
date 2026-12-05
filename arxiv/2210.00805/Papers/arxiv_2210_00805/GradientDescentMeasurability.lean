module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clemens Karner, Vladimir Kazeev, Philipp
   Christian Petersen, "Limitations of neural network training due to numerical instability of
   backpropagation", arXiv:2210.00805 (v4), https://arxiv.org/abs/2210.00805. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.NeuralNetwork.AffinePieces
public import Papers.arxiv_2210_00805.GradientDescent

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lipschitz Bridges and Borel Measurability of ReLU Breakpoint Counts

Convex-domain Lipschitz bridges for Assumption B and countable Borel measurability of newly
created ReLU breakpoints on compact intervals, supporting Section 3 of Karner, Kazeev, and
Petersen (`arXiv:2210.00805v4`).

## Main declarations

- Lipschitz bridges (`\label{assum:b}`, `setup.tex:170–172`):
  `lipschitzOnWith_one_of_convex_fderivWithin`, `lipschitzOnWith_one_of_convex_fderiv`,
  `AssumptionB.lipschitzOnWith_line`.
- Borel measurability: `isAffineOn_Ioo_rat_iff`, `measurable_ncard_nonAffineSet_relu_diff`.

## Source correspondence

From `setup.tex`:

- `\label{assum:b}` (lines 170–172): `lipschitzOnWith_one_of_convex_fderivWithin`,
  `lipschitzOnWith_one_of_convex_fderiv`, `AssumptionB.lipschitzOnWith_line`.
-/

public section

namespace Papers.arxiv_2210_00805

open NeuralNetwork MeasureTheory ProbabilityTheory

/-! ### 1. Lipschitz Bridges under Assumption B -/

section LipschitzBridges

/-- Convex-domain Fréchet derivative bridge: if `Dom` is convex, `f` is differentiable on `Dom`,
and `‖fderivWithin ℝ f Dom x‖ ≤ 1` for all `x ∈ Dom`, then `f` is `1`-Lipschitz on `Dom`. -/
theorem lipschitzOnWith_one_of_convex_fderivWithin {d : ℕ}
    {Dom : Set (EuclideanSpace ℝ (Fin d))} (hDom : Convex ℝ Dom)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : DifferentiableOn ℝ f Dom)
    (hb : ∀ x ∈ Dom, ‖fderivWithin ℝ f Dom x‖ ≤ 1) :
    LipschitzOnWith 1 f Dom :=
  hDom.lipschitzOnWith_of_nnNorm_fderivWithin_le hf fun x hx ↦ by exact_mod_cast hb x hx

/-- Total-derivative variant of `lipschitzOnWith_one_of_convex_fderivWithin`. -/
theorem lipschitzOnWith_one_of_convex_fderiv {d : ℕ}
    {Dom : Set (EuclideanSpace ℝ (Fin d))} (hDom : Convex ℝ Dom)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ∀ x ∈ Dom, DifferentiableAt ℝ f x)
    (hb : ∀ x ∈ Dom, ‖fderiv ℝ f x‖ ≤ 1) :
    LipschitzOnWith 1 f Dom :=
  hDom.lipschitzOnWith_of_nnNorm_fderiv_le hf fun x hx ↦ by exact_mod_cast hb x hx

/-- Under `AssumptionB`, the restriction of each hidden updated preactivation along any line
segment `γ` contained in `Dom` is `1`-Lipschitz on `[0, γ.len]`. -/
theorem AssumptionB.lipschitzOnWith_line {Φ : ANN} {ell : ℝ → ℝ → ℝ} {M : ℕ}
    {X : Fin M → Fin Φ.inDim → ℝ} {Y : Fin M → ℝ} {lam : ℝ}
    {eps : Fin Φ.length → ℝ} {Dom : Set (EuclideanSpace ℝ (Fin Φ.inDim))}
    {θb θw : ∀ l : Fin Φ.length, Fin (Φ.dimAt (l + 1)) → ℝ}
    (hB : AssumptionB Φ ell X Y lam eps Dom θb θw)
    {γ : LineSegment Φ.inDim} (hγ : γ.set ⊆ Dom)
    (j : Fin (Φ.length - 1)) (k : Fin (Φ.dimAt (j + 1))) :
    LipschitzOnWith 1
      (fun t : ℝ ↦
        preact (gdUpdateStep Φ ell X Y lam eps θb θw) (j + 1)
          (by omega) (by rw [length_gdUpdateStep]; omega)
          (castVec (inDim_gdUpdateStep Φ ell X Y lam eps θb θw) (γ.eval t).ofLp)
          (k.cast (dimAt_gdUpdateStep Φ ell X Y lam eps θb θw (j + 1)).symm))
      (Set.Icc 0 γ.len) := by
  have hcomp := (assumptionB_iff.mp hB j k).comp
    (γ.lipschitzWith_eval.lipschitzOnWith (s := Set.Icc 0 γ.len))
    fun t ht ↦ hγ ((γ.mem_set_iff _).mpr ⟨t, ht, rfl⟩)
  simpa only [Function.comp_def, mul_one] using hcomp

end LipschitzBridges

/-! ### 2. Countable Borel Measurability of Affine-Piece and Breakpoint Counts -/

section Measurability

private lemma affineMap_real_apply (A : ℝ →ᵃ[ℝ] ℝ) (t : ℝ) : A t = A 0 + t * A.linear 1 := by
  have h : A.linear t = A t - A 0 := by
    simpa [vsub_eq_sub, sub_zero] using AffineMap.linear_apply_vsub A t 0
  have hlin : A.linear t = t * A.linear 1 := by
    conv_lhs => rw [show t = t • (1 : ℝ) by simp]
    rw [map_smul, smul_eq_mul]
  linarith

private lemma continuous_affineMap_real (A : ℝ →ᵃ[ℝ] ℝ) : Continuous A := by
  rw [show (A : ℝ → ℝ) = fun t ↦ A 0 + t * A.linear 1 from funext (affineMap_real_apply A)]
  fun_prop

private noncomputable def secantAffine (g : ℝ → ℝ) (p q : ℚ) : ℝ →ᵃ[ℝ] ℝ where
  toFun t := g p + ((g q - g p) / ((q : ℝ) - (p : ℝ))) * (t - (p : ℝ))
  linear := ((g q - g p) / ((q : ℝ) - (p : ℝ))) • LinearMap.id
  map_vadd' v t := by
    simp only [vadd_eq_add, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
    ring

private lemma secantAffine_apply (g : ℝ → ℝ) (p q : ℚ) (t : ℝ) :
    secantAffine g p q t = g p + ((g q - g p) / ((q : ℝ) - (p : ℝ))) * (t - (p : ℝ)) := rfl

private lemma secantAffine_left (g : ℝ → ℝ) (p q : ℚ) :
    secantAffine g p q p = g p := by
  simp [secantAffine_apply]

private lemma secantAffine_right (g : ℝ → ℝ) {p q : ℚ} (hpq : p ≠ q) :
    secantAffine g p q q = g q := by
  have hne : (q : ℝ) - (p : ℝ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hpq.symm)
  rw [secantAffine_apply]
  field_simp [hne]
  ring

private lemma affineMap_real_eq_of_ne {A B : ℝ →ᵃ[ℝ] ℝ} {x y : ℝ} (hxy : x ≠ y)
    (hx : A x = B x) (hy : A y = B y) : A = B := by
  have hsub : y - x ≠ 0 := sub_ne_zero.mpr hxy.symm
  have hAx := affineMap_real_apply A x
  have hAy := affineMap_real_apply A y
  have hBx := affineMap_real_apply B x
  have hBy := affineMap_real_apply B y
  have hslope : A.linear 1 = B.linear 1 := by
    apply mul_left_cancel₀ hsub
    linarith
  rw [hslope] at hAx
  have h0 : A 0 = B 0 := by linarith
  ext t
  rw [affineMap_real_apply A t, affineMap_real_apply B t, hslope, h0]

private lemma isClosed_eqOn_Icc {f g : ℝ → ℝ} {u v : ℝ}
    (hf : ContinuousOn f (Set.Icc u v)) (hg : ContinuousOn g (Set.Icc u v)) :
    IsClosed {t ∈ Set.Icc u v | f t = g t} := by
  have heq : {t ∈ Set.Icc u v | f t = g t} = Set.Icc u v ∩ (fun t ↦ f t - g t) ⁻¹' {0} := by
    ext t; simp [sub_eq_zero]
  rw [heq]
  exact (hf.sub hg).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton

private lemma eqOn_Icc_of_Ioo_real {f g : ℝ → ℝ} {u v : ℝ} (huv : u < v)
    (hf : ContinuousOn f (Set.Icc u v)) (hg : ContinuousOn g (Set.Icc u v))
    (heq : Set.EqOn f g (Set.Ioo u v)) : Set.EqOn f g (Set.Icc u v) := by
  have hcl := (isClosed_eqOn_Icc hf hg).closure_subset_iff.mpr
    (fun t ht ↦ ⟨Set.Ioo_subset_Icc_self ht, heq ht⟩)
  rw [closure_Ioo huv.ne] at hcl
  exact fun t ht ↦ (hcl ht).2

/-- A continuous function on `[a, b]` (`a < b`) is affine on `(a, b)` iff it agrees with the
secant line through `(a, f a)` and `(b, f b)` at every rational `r ∈ (a, b)`. -/
theorem isAffineOn_Ioo_rat_iff {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Set.Icc a b)) :
    IsAffineOn f (Set.Ioo a b) ↔
      ∀ r : ℚ, a < (r : ℝ) → (r : ℝ) < b →
        f r = f a + ((f b - f a) / (b - a)) * ((r : ℝ) - a) := by
  let s := (f b - f a) / (b - a)
  let L : ℝ →ᵃ[ℝ] ℝ :=
    { toFun := fun t ↦ f a + s * (t - a)
      linear := s • LinearMap.id
      map_vadd' := fun v t ↦ by
        simp only [vadd_eq_add, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
        ring }
  have hLa : L a = f a := by simp [L]
  have hLb : L b = f b := by
    have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
    change f a + ((f b - f a) / (b - a)) * (b - a) = f b
    field_simp [hne]; ring
  rw [isAffineOn_iff]
  constructor
  · rintro ⟨A, hA⟩ r har hrb
    have hA' := eqOn_Icc_of_Ioo_real hab hf (continuous_affineMap_real A).continuousOn hA
    have hAL : A = L := affineMap_real_eq_of_ne hab.ne
      ((hA' ⟨le_rfl, hab.le⟩).symm.trans hLa.symm)
      ((hA' ⟨hab.le, le_rfl⟩).symm.trans hLb.symm)
    exact (eqOn_Icc_of_Ioo_real hab hf (continuous_affineMap_real L).continuousOn
      (fun t ht ↦ (hA ht).trans (congrFun (congrArg DFunLike.coe hAL) t))) ⟨har.le, hrb.le⟩
  · intro hrat
    refine ⟨L, fun t ht ↦ ?_⟩
    have hcl := isClosed_eqOn_Icc hf (continuous_affineMap_real L).continuousOn
    suffices h : t ∈ closure {s ∈ Set.Icc a b | f s = L s} from
      (hcl.closure_subset_iff.mpr (fun _ hs ↦ hs) h).2
    rw [Metric.mem_closure_iff]
    intro ε hε
    have huv : max a (t - ε / 2) < min b (t + ε / 2) := by
      simp only [max_lt_iff, lt_min_iff]
      exact ⟨⟨hab, by linarith [ht.2]⟩, ⟨by linarith [ht.1], by linarith⟩⟩
    obtain ⟨r, hur, hrv⟩ := exists_rat_btwn huv
    have har : a < (r : ℝ) := lt_of_le_of_lt (le_max_left _ _) hur
    have hrb : (r : ℝ) < b := lt_of_lt_of_le hrv (min_le_left _ _)
    refine ⟨(r : ℝ), ⟨⟨har.le, hrb.le⟩, hrat r har hrb⟩, ?_⟩
    rw [Real.dist_eq, abs_lt]
    have h1 : t - ε / 2 < (r : ℝ) := lt_of_le_of_lt (le_max_right _ _) hur
    have h2 : (r : ℝ) < t + ε / 2 := lt_of_lt_of_le hrv (min_le_right _ _)
    exact ⟨by linarith, by linarith⟩

private abbrev QBox (c : ℝ) : Type :=
  {q : ℚ × ℚ // (0 : ℝ) ≤ (q.1 : ℝ) ∧ (q.1 : ℝ) < (q.2 : ℝ) ∧ (q.2 : ℝ) ≤ c}

private abbrev QRat (c : ℝ) : Type :=
  {r : ℚ // (0 : ℝ) ≤ (r : ℝ) ∧ (r : ℝ) ≤ c}

private lemma rat_approx_in_Ioo {c : ℝ} (hc : 0 < c) {t : ℝ} (ht : t ∈ Set.Icc 0 c)
    {ε : ℝ} (hε : 0 < ε) : ∃ y : ℝ, y ∈ Set.Ioo 0 c ∧ dist y t < ε := by
  have huv : max (0 : ℝ) (t - ε / 2) < min c (t + ε / 2) := by
    simp only [max_lt_iff, lt_min_iff]
    exact ⟨⟨hc, by linarith [ht.2]⟩, ⟨by linarith [ht.1], by linarith⟩⟩
  obtain ⟨y, hyu, hyv⟩ := exists_rat_btwn huv
  refine ⟨(y : ℝ), ⟨lt_of_le_of_lt (le_max_left _ _) hyu, lt_of_lt_of_le hyv (min_le_left _ _)⟩, ?_⟩
  rw [Real.dist_eq, abs_lt]
  have h1 : t - ε / 2 < (y : ℝ) := lt_of_le_of_lt (le_max_right _ _) hyu
  have h2 : (y : ℝ) < t + ε / 2 := lt_of_lt_of_le hyv (min_le_right _ _)
  exact ⟨by linarith, by linarith⟩

private lemma infinite_fiber_exists_gt {α : Type*} (idx : ℕ → α)
    {i₀ : α} (hinf : Infinite ↑(idx ⁻¹' {i₀})) (N : ℕ) : ∃ n, idx n = i₀ ∧ N < n := by
  have hset : (idx ⁻¹' {i₀}).Infinite := Set.infinite_coe_iff.mp hinf
  exact hset.exists_gt N

private lemma affinePieceCount_le_succ_iff {c : ℝ} (hc : 0 < c) {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Set.Icc 0 c)) (hg_pwa : IsPiecewiseAffineOn g (Set.Icc 0 c))
    (m : ℕ) :
    affinePieceCount g (Set.Icc 0 c) ≤ m + 1 ↔
      ∃ q : Fin (m + 1) → QBox c, ∀ r : QRat c, ∃ i : Fin (m + 1),
        g r.1 = secantAffine g (q i).1.1 (q i).1.2 r.1 := by
  classical
  obtain ⟨p₀, hp₀_lo, hp₀_hi⟩ := exists_rat_btwn hc
  obtain ⟨q₀, hq₀_lo, hq₀_hi⟩ := exists_rat_btwn hp₀_hi
  let qDef : QBox c := ⟨(p₀, q₀), ⟨hp₀_lo.le, hq₀_lo, hq₀_hi.le⟩⟩
  constructor
  · intro hle
    have hcov_ex := (isAffineCover_affinePieceCount hg_pwa).mono_count hle
    rw [isAffineCover_iff] at hcov_ex
    rcases hcov_ex with ⟨V, hVopen, hVcov, hVaff⟩
    have hex_i : ∀ i : Fin (m + 1), ∃ qi : QBox c,
        (Set.Ioo 0 c ∩ V i).Nonempty →
          ∀ t ∈ closure (Set.Icc 0 c ∩ V i), g t = secantAffine g qi.1.1 qi.1.2 t := by
      intro i
      by_cases hne : (Set.Ioo 0 c ∩ V i).Nonempty
      · obtain ⟨x, hxIoo, hxV⟩ := hne
        obtain ⟨ε, hε, hball⟩ :=
          Metric.isOpen_iff.mp (isOpen_Ioo.inter (hVopen i)) x ⟨hxIoo, hxV⟩
        obtain ⟨pi, hpi1, hpi2⟩ := exists_rat_btwn (show x - ε < x by linarith)
        obtain ⟨qi, hqi1, hqi2⟩ := exists_rat_btwn (show x < x + ε by linarith)
        have hpq : pi < qi := by exact_mod_cast (hpi2.trans hqi1)
        have hmem_ball : ∀ s ∈ Set.Icc (pi : ℝ) (qi : ℝ), s ∈ Set.Ioo 0 c ∩ V i := fun s hs ↦
          hball (by
            rw [Metric.mem_ball, Real.dist_eq, abs_lt]
            exact ⟨by linarith [hs.1], by linarith [hs.2]⟩)
        have hp_mem := hmem_ball pi ⟨le_rfl, (hpi2.trans hqi1).le⟩
        have hq_mem := hmem_ball qi ⟨(hpi2.trans hqi1).le, le_rfl⟩
        refine ⟨⟨(pi, qi), ⟨hp_mem.1.1.le, hpi2.trans hqi1, hq_mem.1.2.le⟩⟩, fun _ ↦ ?_⟩
        have haff_i := hVaff i
        rw [isAffineOn_iff] at haff_i
        obtain ⟨A, hA⟩ := haff_i
        have hA_eq : A = secantAffine g pi qi := affineMap_real_eq_of_ne (by exact_mod_cast hpq.ne)
          ((hA ⟨Set.Ioo_subset_Icc_self hp_mem.1, hp_mem.2⟩).symm.trans
            (secantAffine_left g pi qi).symm)
          ((hA ⟨Set.Ioo_subset_Icc_self hq_mem.1, hq_mem.2⟩).symm.trans
            (secantAffine_right g hpq.ne).symm)
        have hcl : closure (Set.Icc 0 c ∩ V i) ⊆
            {s ∈ Set.Icc 0 c | g s = secantAffine g pi qi s} :=
          (isClosed_eqOn_Icc hg_cont
            (continuous_affineMap_real (secantAffine g pi qi)).continuousOn).closure_subset_iff.mpr
            fun s hs ↦ ⟨hs.1, (hA hs).trans (congrFun (congrArg DFunLike.coe hA_eq) s)⟩
        exact fun t ht ↦ (hcl ht).2
      · exact ⟨qDef, fun hne' ↦ False.elim (hne hne')⟩
    choose q hq using hex_i
    refine ⟨q, fun r ↦ ?_⟩
    have hy_ex : ∀ n : ℕ, ∃ y : ℝ, y ∈ Set.Ioo 0 c ∧ dist y (r.1 : ℝ) < 1 / (n + 1 : ℝ) :=
      fun n ↦ rat_approx_in_Ioo hc r.2 (by positivity)
    choose y hyIoo hyDist using hy_ex
    let idx : ℕ → Fin (m + 1) := fun n ↦
      Classical.choose (Set.mem_iUnion.mp (hVcov (Set.Ioo_subset_Icc_self (hyIoo n))))
    have hidx : ∀ n : ℕ, y n ∈ closure (Set.Icc 0 c ∩ V (idx n)) := fun n ↦
      Classical.choose_spec (Set.mem_iUnion.mp (hVcov (Set.Ioo_subset_Icc_self (hyIoo n))))
    obtain ⟨i₀, hinf⟩ := Finite.exists_infinite_fiber idx
    refine ⟨i₀, hq i₀ ?_ (r.1 : ℝ) ?_⟩
    · obtain ⟨n, hn⟩ := hinf.nonempty
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hcl_sub : closure (Set.Icc 0 c ∩ V i₀) ⊆ ({0, c} : Set ℝ) :=
        (Set.toFinite ({0, c} : Set ℝ)).isClosed.closure_subset_iff.mpr fun s hs ↦ by
          rcases eq_or_lt_of_le hs.1.1 with rfl | hs1; · exact Or.inl rfl
          rcases eq_or_lt_of_le hs.1.2 with rfl | hs2; · exact Or.inr rfl
          exact False.elim (Set.eq_empty_iff_forall_notMem.mp hempty s ⟨⟨hs1, hs2⟩, hs.2⟩)
      have hmem := hcl_sub (hn ▸ hidx n)
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
      rcases hmem with h0 | hc' <;> linarith [(hyIoo n).1, (hyIoo n).2]
    · rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      obtain ⟨n, hn_eq, hn_ge⟩ := infinite_fiber_exists_gt idx hinf N
      have hdiv : 1 / (n + 1 : ℝ) < ε := by
        have h1 : 1 < N * ε := (div_lt_iff₀ hε).mp hN
        have h2 : (N : ℝ) ≤ n + 1 := by exact_mod_cast hn_ge.le.trans (Nat.le_succ n)
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < n + 1)]
        nlinarith
      have hy_cl : y n ∈ closure (Set.Icc 0 c ∩ V i₀) := hn_eq ▸ hidx n
      obtain ⟨w, hw_mem, hw_dist⟩ :=
        Metric.mem_closure_iff.mp hy_cl (ε - dist (y n) (r.1 : ℝ))
          (sub_pos.mpr ((hyDist n).trans hdiv))
      refine ⟨w, hw_mem, ?_⟩
      calc dist (r.1 : ℝ) w ≤ dist (r.1 : ℝ) (y n) + dist (y n) w := dist_triangle _ _ _
        _ = dist (y n) (r.1 : ℝ) + dist (y n) w := by rw [dist_comm (r.1 : ℝ) (y n)]
        _ < dist (y n) (r.1 : ℝ) + (ε - dist (y n) (r.1 : ℝ)) := by linarith
        _ = ε := by ring
  · rintro ⟨q, hrat⟩
    let A : Fin (m + 1) → ℝ →ᵃ[ℝ] ℝ := fun i ↦ secantAffine g (q i).1.1 (q i).1.2
    let F : Fin (m + 1) → Set ℝ := fun i ↦ {t ∈ Set.Icc 0 c | g t = A i t}
    let W : Fin (m + 1) → Set ℝ := fun i ↦ interior {t : ℝ | g t = A i t}
    have hF_closed : ∀ i, IsClosed (F i) := fun i ↦
      isClosed_eqOn_Icc hg_cont (continuous_affineMap_real (A i)).continuousOn
    have hIcc_F : Set.Icc 0 c ⊆ ⋃ i, F i := by
      have hcl : closure (Set.range (fun r : QRat c ↦ (r.1 : ℝ))) ⊆ ⋃ i, F i :=
        (isClosed_iUnion_of_finite hF_closed).closure_subset_iff.mpr fun _ ⟨r, hr⟩ ↦ by
          subst hr; obtain ⟨i, hi⟩ := hrat r; exact Set.mem_iUnion.mpr ⟨i, ⟨r.2, hi⟩⟩
      refine fun t ht ↦ hcl (Metric.mem_closure_iff.mpr fun ε hε ↦ ?_)
      have huv : max (0 : ℝ) (t - ε / 2) < min c (t + ε / 2) := by
        simp only [max_lt_iff, lt_min_iff]
        exact ⟨⟨hc, by linarith [ht.2]⟩, ⟨by linarith [ht.1], by linarith⟩⟩
      obtain ⟨r, hur, hrv⟩ := exists_rat_btwn huv
      refine ⟨(r : ℝ), ⟨⟨r, ⟨le_trans (le_max_left _ _) hur.le,
        le_trans hrv.le (min_le_left _ _)⟩⟩, rfl⟩, ?_⟩
      rw [Real.dist_eq, abs_lt]
      have h1 : t - ε / 2 < (r : ℝ) := lt_of_le_of_lt (le_max_right _ _) hur
      have h2 : (r : ℝ) < t + ε / 2 := lt_of_lt_of_le hrv (min_le_right _ _)
      exact ⟨by linarith, by linarith⟩
    refine affinePieceCount_le ?_
    rw [isAffineCover_iff]
    refine ⟨W, fun _ ↦ isOpen_interior, ?_, fun i ↦ ?_⟩
    · have hIoo_W : Set.Ioo 0 c ⊆ ⋃ i, closure (Set.Icc 0 c ∩ W i) := by
        intro t ht
        have hpwa := hg_pwa
        rw [isPiecewiseAffineOn_iff] at hpwa
        obtain ⟨K, hK⟩ := hpwa
        rw [isAffineCover_iff] at hK
        obtain ⟨U, hUopen, hUcov, hUaff⟩ := hK
        obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hUcov (Set.Ioo_subset_Icc_self ht))
        have hstep : ∀ n : ℕ, ∃ (i : Fin (m + 1)) (z : ℝ),
            z ∈ Set.Icc 0 c ∩ W i ∧ dist z t < 1 / (n + 1 : ℝ) := by
          intro n
          set η := min (1 / (n + 1 : ℝ)) (min t (c - t))
          have hη : 0 < η := lt_min (by positivity) (lt_min ht.1 (by linarith [ht.2]))
          obtain ⟨z, hzU, hzDist⟩ := Metric.mem_closure_iff.mp hk η hη
          rw [Real.dist_eq, abs_lt] at hzDist
          have hzIoo : z ∈ Set.Ioo 0 c :=
            ⟨by linarith [hzDist.1, min_le_right (1 / (n + 1 : ℝ)) (min t (c - t)),
                min_le_left t (c - t)],
              by linarith [hzDist.2, min_le_right (1 / (n + 1 : ℝ)) (min t (c - t)),
                min_le_right t (c - t)]⟩
          obtain ⟨δ, hδ, hball⟩ :=
            Metric.isOpen_iff.mp (isOpen_Ioo.inter (hUopen k)) z ⟨hzIoo, hzU.2⟩
          have hIoo_inf : (Set.Ioo (z - δ) (z + δ)).Infinite := Set.Ioo_infinite (by linarith)
          have hmem_ball : ∀ s : Set.Ioo (z - δ) (z + δ),
              (s : ℝ) ∈ Set.Ioo 0 c ∩ U k := fun s ↦
            hball (by
              rw [Metric.mem_ball, Real.dist_eq, abs_lt]
              exact ⟨by linarith [s.2.1], by linarith [s.2.2]⟩)
          let fIdx : Set.Ioo (z - δ) (z + δ) → Fin (m + 1) := fun s ↦
            Classical.choose (Set.mem_iUnion.mp (hIcc_F (Set.Ioo_subset_Icc_self (hmem_ball s).1)))
          have : Infinite (Set.Ioo (z - δ) (z + δ)) := hIoo_inf.to_subtype
          obtain ⟨i₀, hfib⟩ := Finite.exists_infinite_fiber fIdx
          have : Infinite ↑(fIdx ⁻¹' {i₀}) := hfib
          obtain ⟨⟨s₁, hs₁⟩, ⟨s₂, hs₂⟩, hsne_sub⟩ := exists_pair_ne ↑(fIdx ⁻¹' {i₀})
          have hsne : s₁ ≠ s₂ := fun h ↦ hsne_sub (Subtype.ext h)
          have haff_k := hUaff k
          rw [isAffineOn_iff] at haff_k
          obtain ⟨B, hB⟩ := haff_k
          have hs_mem : ∀ s : Set.Ioo (z - δ) (z + δ), (s : ℝ) ∈ Set.Icc 0 c ∩ U k :=
            fun s ↦ ⟨Set.Ioo_subset_Icc_self (hmem_ball s).1, (hmem_ball s).2⟩
          have hF₁ : (s₁ : ℝ) ∈ F (fIdx s₁) :=
            Classical.choose_spec (Set.mem_iUnion.mp (hIcc_F (hs_mem s₁).1))
          have hF₂ : (s₂ : ℝ) ∈ F (fIdx s₂) :=
            Classical.choose_spec (Set.mem_iUnion.mp (hIcc_F (hs_mem s₂).1))
          change fIdx s₁ = i₀ at hs₁
          change fIdx s₂ = i₀ at hs₂
          rw [hs₁] at hF₁; rw [hs₂] at hF₂
          have hBA : B = A i₀ := affineMap_real_eq_of_ne (Subtype.coe_ne_coe.mpr hsne)
            ((hB (hs_mem s₁)).symm.trans hF₁.2) ((hB (hs_mem s₂)).symm.trans hF₂.2)
          have hsub_W : Set.Ioo (z - δ) (z + δ) ⊆ W i₀ := interior_maximal (fun u hu ↦ by
            have hb : u ∈ Set.Ioo 0 c ∩ U k := hball (by
              rw [Metric.mem_ball, Real.dist_eq, abs_lt]
              exact ⟨by linarith [hu.1], by linarith [hu.2]⟩)
            exact (hB ⟨Set.Ioo_subset_Icc_self hb.1, hb.2⟩).trans
              (congrFun (congrArg DFunLike.coe hBA) u)) isOpen_Ioo
          refine ⟨i₀, z, ⟨hzU.1, hsub_W ⟨by linarith, by linarith⟩⟩, ?_⟩
          rw [Real.dist_eq, abs_lt]
          exact ⟨by linarith [hzDist.2, min_le_left (1 / (n + 1 : ℝ)) (min t (c - t))],
            by linarith [hzDist.1, min_le_left (1 / (n + 1 : ℝ)) (min t (c - t))]⟩
        choose idx z hzW hzDist using hstep
        obtain ⟨i₀, hinf⟩ := Finite.exists_infinite_fiber idx
        refine Set.mem_iUnion.mpr ⟨i₀, Metric.mem_closure_iff.mpr fun ε hε ↦ ?_⟩
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
        obtain ⟨n, hn_eq, hn_ge⟩ := infinite_fiber_exists_gt idx hinf N
        have hdiv : 1 / (n + 1 : ℝ) < ε := by
          have h1 : 1 < N * ε := (div_lt_iff₀ hε).mp hN
          have h2 : (N : ℝ) ≤ n + 1 := by exact_mod_cast hn_ge.le.trans (Nat.le_succ n)
          rw [div_lt_iff₀ (by positivity : (0 : ℝ) < n + 1)]; nlinarith
        refine ⟨z n, hn_eq ▸ hzW n, ?_⟩
        rw [dist_comm]
        exact (hzDist n).trans hdiv
      have hcl :=
        (isClosed_iUnion_of_finite fun _ ↦ isClosed_closure).closure_subset_iff.mpr hIoo_W
      rw [closure_Ioo hc.ne] at hcl
      exact hcl
    · rw [isAffineOn_iff]
      exact ⟨A i, fun _ ht ↦ interior_subset ht.2⟩

private lemma ncard_relu_diff_ge_iff {c : ℝ} (_hc : 0 < c) {h : ℝ → ℝ} (θ : ℝ)
    {ι : Type*} [Finite ι] {g : ι → ℝ → ℝ}
    (hh_cont : ContinuousOn h (Set.Icc 0 c))
    (_hg_cont : ∀ r : ι, ContinuousOn (g r) (Set.Icc 0 c))
    (hg_fin : ∀ r : ι, (nonAffineSet (g r) (Set.Icc 0 c)).Finite)
    (hh_sub : nonAffineSet h (Set.Icc 0 c) ⊆ ⋃ r, nonAffineSet (g r) (Set.Icc 0 c))
    (m : ℕ) :
    m ≤ (nonAffineSet (fun t ↦ relu (h t + θ)) (Set.Icc 0 c) \
          ⋃ r, nonAffineSet (g r) (Set.Icc 0 c)).ncard ↔
      ∃ q : Fin m → QBox c,
        (∀ i j, i ≠ j → Disjoint (Set.Ioo ((q i).1.1 : ℝ) (q i).1.2)
          (Set.Ioo ((q j).1.1 : ℝ) (q j).1.2)) ∧
        ∀ i : Fin m,
          IsAffineOn h (Set.Ioo ((q i).1.1 : ℝ) (q i).1.2) ∧
          (∀ r : ι, IsAffineOn (g r) (Set.Ioo ((q i).1.1 : ℝ) (q i).1.2)) ∧
          (h (q i).1.1 + θ) * (h (q i).1.2 + θ) < 0 := by
  cases nonempty_fintype ι
  classical
  set ω := ⋃ r : ι, nonAffineSet (g r) (Set.Icc 0 c)
  set Z := nonAffineSet (fun t ↦ relu (h t + θ)) (Set.Icc 0 c) \ ω
  have hωfin : ω.Finite := Set.finite_iUnion hg_fin
  have hZfin : Z.Finite := (ncard_nonAffineSet_relu_comp_diff_le hh_cont hωfin hh_sub).1
  have hrel_cont : ContinuousOn (fun t ↦ relu (h t + θ)) (Set.Icc 0 c) :=
    continuous_relu.continuousOn.comp (hh_cont.add continuousOn_const) (Set.mapsTo_univ _ _)
  have hrel_fin : (nonAffineSet (fun t ↦ relu (h t + θ)) (Set.Icc 0 c)).Finite :=
    (hZfin.union hωfin).subset fun t ht ↦
      by_cases (fun h : t ∈ ω ↦ Or.inr h) (fun h ↦ Or.inl ⟨ht, h⟩)
  constructor
  · intro hm
    have hm_card : m ≤ hZfin.toFinset.card := by rwa [Set.ncard_eq_toFinset_card Z hZfin] at hm
    obtain ⟨S, hSZ_fin, hScard⟩ := Finset.exists_subset_card_eq hm_card
    let x : Fin m ↪o ℝ := S.orderEmbOfFin hScard
    have hxZ : ∀ i : Fin m, x i ∈ Z := fun i ↦
      hZfin.mem_toFinset.mp (hSZ_fin (Finset.orderEmbOfFin_mem S hScard i))
    have hxIoo : ∀ i : Fin m, x i ∈ Set.Ioo 0 c := fun i ↦
      nonAffineSet_continuous_Icc_subset_Ioo hrel_cont hrel_fin (hxZ i).1
    have hx_spec : ∀ i : Fin m, ∃ δ > 0, ∃ A : ℝ →ᵃ[ℝ] ℝ, h (x i) + θ = 0 ∧
        Set.EqOn h A (Set.Icc 0 c ∩ Set.Ioo (x i - δ) (x i + δ)) ∧ A.linear 1 ≠ 0 := fun i ↦ by
      obtain ⟨hz, δ, hδ, A, hA, hslope⟩ := nonAffineSet_relu_comp_subset hh_cont hh_sub (hxZ i)
      exact ⟨δ, hδ, A, hz, hA, hslope⟩
    choose δ hδ A hz hA hslope using hx_spec
    have hη_ex : ∀ i : Fin m, ∃ η > 0, Set.Ioo (x i - η) (x i + η) ⊆ Set.Ioo 0 c ∧
        η ≤ δ i ∧ Disjoint (Set.Ioo (x i - η) (x i + η)) ω ∧
        ∀ j : Fin m, i ≠ j → η ≤ |x j - x i| / 2 := by
      intro i
      let bad : Finset ℝ := hωfin.toFinset ∪ (Finset.univ.erase i).image x
      have hnot_bad : x i ∉ bad := by
        simp only [bad, Finset.mem_union, Set.Finite.mem_toFinset, Finset.mem_image,
          Finset.mem_erase, not_or, not_exists, not_and]
        exact ⟨(hxZ i).2, fun j hji hxj ↦ hji.1 (x.injective hxj)⟩
      have hdist_pos : 0 < if hne : bad.Nonempty then
          (bad.image fun y ↦ |y - x i|).min' (hne.image _) else 1 := by
        split_ifs with hne
        · rw [Finset.lt_min'_iff]; rintro d hd
          rcases Finset.mem_image.mp hd with ⟨y, hy, rfl⟩
          exact abs_pos.mpr (sub_ne_zero.mpr fun h ↦ hnot_bad (h ▸ hy))
        · exact zero_lt_one
      set d0 := if hne : bad.Nonempty then (bad.image fun y ↦ |y - x i|).min' (hne.image _) else 1
      set η := min (d0 / 2) (min (δ i) (min (x i) (c - x i)))
      have hη : 0 < η :=
        lt_min (half_pos hdist_pos) (lt_min (hδ i) (lt_min (hxIoo i).1 (by linarith [(hxIoo i).2])))
      have hη_le1 : η ≤ d0 / 2 := min_le_left _ _
      have hη_le2 : η ≤ δ i := (min_le_right _ _).trans (min_le_left _ _)
      have hη_le3 : η ≤ x i := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      have hη_le4 : η ≤ c - x i :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
      refine ⟨η, hη, fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩, hη_le2, ?_, ?_⟩
      · rw [Set.disjoint_left]; intro y hy hyω
        have hybad : y ∈ bad := Finset.mem_union_left _ (hωfin.mem_toFinset.mpr hyω)
        have hne : bad.Nonempty := ⟨y, hybad⟩
        have hle : d0 ≤ |y - x i| := by
          simp only [d0, hne, ↓reduceDIte]
          exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hybad)
        rw [le_abs] at hle; rcases hle with h1 | h1 <;> linarith [hy.1, hy.2]
      · intro j hij
        have hxj_bad : x j ∈ bad := Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩))
        have hne : bad.Nonempty := ⟨x j, hxj_bad⟩
        have hle : d0 ≤ |x j - x i| := by
          simp only [d0, hne, ↓reduceDIte]
          exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hxj_bad)
        linarith
    choose η hη hηIoo hηδ hηω hηhalf using hη_ex
    have hη_sep : ∀ i j : Fin m, i ≠ j → η i + η j ≤ |x j - x i| := by
      intro i j hij
      have h1 : η i ≤ |x j - x i| / 2 := hηhalf i j hij
      have h2 : η j ≤ |x i - x j| / 2 := hηhalf j i hij.symm
      rw [abs_sub_comm] at h2
      linarith
    have hq_ex : ∀ i : Fin m, ∃ qi : QBox c,
        Set.Ioo (qi.1.1 : ℝ) qi.1.2 ⊆ Set.Ioo (x i - η i) (x i + η i) ∧
        (h qi.1.1 + θ) * (h qi.1.2 + θ) < 0 := by
      intro i
      obtain ⟨pi, hpi1, hpi2⟩ := exists_rat_btwn (show x i - η i < x i by linarith [hη i])
      obtain ⟨qi, hqi1, hqi2⟩ := exists_rat_btwn (show x i < x i + η i by linarith [hη i])
      have hpIoo : (pi : ℝ) ∈ Set.Ioo 0 c := hηIoo i ⟨hpi1, hpi2.trans (by linarith [hη i])⟩
      have hqIoo : (qi : ℝ) ∈ Set.Ioo 0 c :=
        hηIoo i ⟨(by linarith [hη i] : x i - η i < x i).trans hqi1, hqi2⟩
      refine ⟨⟨(pi, qi), ⟨hpIoo.1.le, hpi2.trans hqi1, hqIoo.2.le⟩⟩,
        fun s hs ↦ ⟨hpi1.trans hs.1, hs.2.trans hqi2⟩, ?_⟩
      have hAp := hA i ⟨Set.Ioo_subset_Icc_self hpIoo,
        ⟨by linarith [hpi1, hηδ i], by linarith [hpi2, hη i, hηδ i]⟩⟩
      have hAq := hA i ⟨Set.Ioo_subset_Icc_self hqIoo,
        ⟨by linarith [hqi1, hη i, hηδ i], by linarith [hqi2, hηδ i]⟩⟩
      have hAx := (hA i ⟨Set.Ioo_subset_Icc_self (hxIoo i),
        ⟨by linarith [hδ i], by linarith [hδ i]⟩⟩).symm
      have hp_eq : h pi + θ = ((pi : ℝ) - x i) * (A i).linear 1 := by
        linarith [affineMap_real_apply (A i) (pi : ℝ), affineMap_real_apply (A i) (x i),
          hAp, hAx, hz i, show ((pi : ℝ) - x i) * (A i).linear 1 =
            (pi : ℝ) * (A i).linear 1 - x i * (A i).linear 1 by ring]
      have hq_eq : h qi + θ = ((qi : ℝ) - x i) * (A i).linear 1 := by
        linarith [affineMap_real_apply (A i) (qi : ℝ), affineMap_real_apply (A i) (x i),
          hAq, hAx, hz i, show ((qi : ℝ) - x i) * (A i).linear 1 =
            (qi : ℝ) * (A i).linear 1 - x i * (A i).linear 1 by ring]
      rw [hp_eq, hq_eq, show (((pi : ℝ) - x i) * (A i).linear 1) *
          (((qi : ℝ) - x i) * (A i).linear 1) =
          ((pi : ℝ) - x i) * ((qi : ℝ) - x i) * ((A i).linear 1) ^ 2 by ring]
      exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr hpi2) (sub_pos.mpr hqi1))
        (sq_pos_of_ne_zero (hslope i))
    choose q hq_sub hq_neg using hq_ex
    refine ⟨q, fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · have hdisj_ω : Disjoint (Set.Ioo (x i - η i) (x i + η i))
          (Set.Ioo (x j - η j) (x j + η j)) := by
        rw [Set.disjoint_left]; intro s hsi hsj
        have hsep := hη_sep i j hij
        rw [le_abs] at hsep; rcases hsep with h1 | h1 <;> linarith [hsi.1, hsi.2, hsj.1, hsj.2]
      exact hdisj_ω.mono (hq_sub i) (hq_sub j)
    · have hdisj_ω : Disjoint ω (Set.Ioo ((q i).1.1 : ℝ) (q i).1.2) :=
        (hηω i).symm.mono_right (hq_sub i)
      exact ⟨isAffineOn_Ioo_of_disjoint_nonAffineSet (q i).2.1 (q i).2.2.2
          (hdisj_ω.mono_left hh_sub),
        fun r ↦ isAffineOn_Ioo_of_disjoint_nonAffineSet (q i).2.1 (q i).2.2.2
          (hdisj_ω.mono_left (show nonAffineSet (g r) (Set.Icc 0 c) ⊆ ω from
            Set.subset_iUnion (fun k ↦ nonAffineSet (g k) (Set.Icc 0 c)) r)),
        hq_neg i⟩
  · rintro ⟨q, hdisj, hprop⟩
    have ht_ex : ∀ i : Fin m, ∃ t : ℝ, t ∈ Set.Ioo ((q i).1.1 : ℝ) (q i).1.2 ∧ t ∈ Z := by
      intro i; obtain ⟨haff_h, haff_g, hneg⟩ := hprop i
      set p := ((q i).1.1 : ℝ); set r := ((q i).1.2 : ℝ); have hpr : p < r := (q i).2.2.1
      have hcont_seg : ContinuousOn (fun s ↦ h s + θ) (Set.Icc p r) :=
        (hh_cont.mono (Set.Icc_subset_Icc (q i).2.1 (q i).2.2.2)).add continuousOn_const
      obtain ⟨t, htIcc, htz⟩ : ∃ t ∈ Set.Icc p r, h t + θ = 0 := by
        rcases lt_trichotomy (h p + θ) 0 with hp_neg | hp0 | hp_pos
        · have hr_pos : 0 < h r + θ := by
            by_contra hr_le; push Not at hr_le
            have : 0 ≤ (h p + θ) * (h r + θ) := mul_nonneg_of_nonpos_of_nonpos hp_neg.le hr_le
            linarith
          exact intermediate_value_Icc hpr.le hcont_seg ⟨hp_neg.le, hr_pos.le⟩
        · exact ⟨p, ⟨le_rfl, hpr.le⟩, hp0⟩
        · have hr_neg : h r + θ < 0 := by
            by_contra hr_ge; push Not at hr_ge
            have : 0 ≤ (h p + θ) * (h r + θ) := mul_nonneg hp_pos.le hr_ge
            linarith
          exact intermediate_value_Icc' hpr.le hcont_seg ⟨hr_neg.le, hp_pos.le⟩
      have htIoo : t ∈ Set.Ioo p r :=
        ⟨lt_of_le_of_ne htIcc.1 fun htp ↦ by
            rw [htp, htz, zero_mul] at hneg; exact lt_irrefl 0 hneg,
          lt_of_le_of_ne htIcc.2 fun htr ↦ by
            rw [← htr, htz, mul_zero] at hneg; exact lt_irrefl 0 hneg⟩
      have ht_not_ω : t ∉ ω := by
        simp only [ω, Set.mem_iUnion, not_exists]; intro rIdx htrIdx
        rw [mem_nonAffineSet_iff, notLocallyAffineOn_iff] at htrIdx
        apply htrIdx.2
        set δ := min (t - p) (r - t)
        have hδ : 0 < δ := lt_min (sub_pos.mpr htIoo.1) (sub_pos.mpr htIoo.2)
        refine ⟨δ, hδ, (haff_g rIdx).mono fun s hs ↦ ?_⟩
        exact ⟨by linarith [hs.2.1, min_le_left (t - p) (r - t)],
          by linarith [hs.2.2, min_le_right (t - p) (r - t)]⟩
      refine ⟨t, htIoo, ?_, ht_not_ω⟩
      rw [mem_nonAffineSet_iff, notLocallyAffineOn_iff]
      refine ⟨⟨(q i).2.1.trans htIoo.1.le, htIoo.2.le.trans (q i).2.2.2⟩, ?_⟩
      rintro ⟨δ, hδ, hB_aff⟩
      rw [isAffineOn_iff] at hB_aff; obtain ⟨B, hB⟩ := hB_aff
      rw [isAffineOn_iff] at haff_h; obtain ⟨A, hA⟩ := haff_h
      have hAcl := eqOn_Icc_of_Ioo_real hpr
        (hh_cont.mono (Set.Icc_subset_Icc (q i).2.1 (q i).2.2.2))
        (continuous_affineMap_real A).continuousOn hA
      have hslopeA : A.linear 1 ≠ 0 := fun h0 ↦ by
        have hAp0 := affineMap_real_apply A p
        have hAr0 := affineMap_real_apply A r
        rw [h0, mul_zero, add_zero] at hAp0 hAr0
        have hApr : A p = A r := hAp0.trans hAr0.symm
        rw [hAcl ⟨le_rfl, hpr.le⟩, hAcl ⟨hpr.le, le_rfl⟩, hApr] at hneg
        nlinarith [sq_nonneg (A r + θ)]
      set η := min (δ / 2) (min ((t - p) / 2) ((r - t) / 2))
      have hη : 0 < η := lt_min (half_pos hδ)
        (lt_min (half_pos (sub_pos.mpr htIoo.1)) (half_pos (sub_pos.mpr htIoo.2)))
      have hη1 : η ≤ δ / 2 := min_le_left _ _
      have hη2 : η ≤ (t - p) / 2 := (min_le_right _ _).trans (min_le_left _ _)
      have hη3 : η ≤ (r - t) / 2 := (min_le_right _ _).trans (min_le_right _ _)
      have hIoo_sub : ∀ s ∈ Set.Icc (t - η) (t + η),
          s ∈ Set.Icc 0 c ∩ Set.Ioo (t - δ) (t + δ) ∧ s ∈ Set.Ioo p r := fun s hs ↦ by
        have hsp : p < s := by linarith [hs.1, hη2, htIoo.1]
        have hsr : s < r := by linarith [hs.2, hη3, htIoo.2]
        exact ⟨⟨⟨(q i).2.1.trans hsp.le, hsr.le.trans (q i).2.2.2⟩,
          ⟨by linarith [hs.1, hη1], by linarith [hs.2, hη1]⟩⟩, hsp, hsr⟩
      have hB_eq : ∀ s ∈ Set.Icc (t - η) (t + η), B s = relu ((s - t) * A.linear 1) := fun s hs ↦ by
        have hBs : relu (h s + θ) = B s := hB (hIoo_sub s hs).1
        have hhs : h s = A s := hA (hIoo_sub s hs).2
        rw [← hBs, hhs]
        congr 1; linarith [affineMap_real_apply A s, affineMap_real_apply A t, (hA htIoo).symm, htz]
      have hB0 : B t = 0 := by simpa [relu_zero] using hB_eq t ⟨by linarith, by linarith⟩
      have hBp : B (t + η) = relu (η * A.linear 1) := by
        simpa using hB_eq (t + η) ⟨by linarith, le_rfl⟩
      have hBm : B (t - η) = relu (-(η * A.linear 1)) := by
        have := hB_eq (t - η) ⟨le_rfl, by linarith⟩; simpa [sub_sub_cancel_left, neg_mul] using this
      have hmid : B (t + η) + B (t - η) = 2 * B t := by
        linarith [affineMap_real_apply B (t + η), affineMap_real_apply B (t - η),
          affineMap_real_apply B t]
      have hrelu_sum : relu (η * A.linear 1) + relu (-(η * A.linear 1)) = |η * A.linear 1| := by
        have hsub := relu_sub_relu_neg (η * A.linear 1)
        rcases le_total 0 (η * A.linear 1) with hn | hn
        · rw [abs_of_nonneg hn]
          rw [relu_eq_zero_of_nonpos (neg_nonpos.mpr hn)] at hsub ⊢
          linarith
        · rw [abs_of_nonpos hn]
          rw [relu_eq_zero_of_nonpos hn] at hsub ⊢
          linarith
      rw [hBp, hBm, hB0, mul_zero, hrelu_sum] at hmid
      have habs_pos : 0 < |η * A.linear 1| := abs_pos.mpr (mul_ne_zero hη.ne' hslopeA)
      linarith
    choose t htIoo htZ using ht_ex
    have hinj : Function.Injective t := fun i j hij ↦ by
      by_contra hne; exact Set.disjoint_left.mp (hdisj i j hne) (htIoo i) (hij ▸ htIoo j)
    calc m = Nat.card (Fin m) := (Nat.card_fin m).symm
      _ = (Set.range t).ncard := (Set.ncard_range_of_injective hinj).symm
      _ ≤ Z.ncard := Set.ncard_le_ncard (Set.range_subset_iff.mpr htZ) hZfin

/-- Borel measurability of the number of newly created ReLU breakpoints on `[0, c]` (`c > 0`)
outside a finite reference family `⋃ r, nonAffineSet (g r a) [0, c]`. -/
theorem measurable_ncard_nonAffineSet_relu_diff {α : Type*} [MeasurableSpace α]
    {c : ℝ} (hc : 0 < c) {h : α → ℝ → ℝ} {θ : α → ℝ}
    {ι : Type*} [Finite ι] {g : ι → α → ℝ → ℝ}
    (hh_meas : ∀ t : ℝ, Measurable (fun a ↦ h a t))
    (hθ_meas : Measurable θ)
    (hg_meas : ∀ (r : ι) (t : ℝ), Measurable (fun a ↦ g r a t))
    (hh_cont : ∀ a : α, ContinuousOn (h a) (Set.Icc 0 c))
    (hg_cont : ∀ (r : ι) (a : α), ContinuousOn (g r a) (Set.Icc 0 c))
    (hg_fin : ∀ (r : ι) (a : α), (nonAffineSet (g r a) (Set.Icc 0 c)).Finite)
    (hh_sub : ∀ a : α, nonAffineSet (h a) (Set.Icc 0 c) ⊆ ⋃ r, nonAffineSet (g r a) (Set.Icc 0 c)) :
    Measurable (fun a ↦
      ((nonAffineSet (fun t ↦ relu (h a t + θ a)) (Set.Icc 0 c) \
        ⋃ r, nonAffineSet (g r a) (Set.Icc 0 c)).ncard : ℝ)) := by
  suffices hnat : Measurable (fun a ↦
      (nonAffineSet (fun t ↦ relu (h a t + θ a)) (Set.Icc 0 c) \
        ⋃ r, nonAffineSet (g r a) (Set.Icc 0 c)).ncard) from
    measurable_from_top.comp hnat
  refine measurable_of_Ici fun m ↦ ?_
  have hmeas_aff : ∀ (fn : α → ℝ → ℝ) (hfn_m : ∀ t, Measurable (fun a ↦ fn a t))
      (hfn_c : ∀ a, ContinuousOn (fn a) (Set.Icc 0 c)) (qb : QBox c),
      MeasurableSet {a : α | IsAffineOn (fn a) (Set.Ioo (qb.1.1 : ℝ) qb.1.2)} := by
    intro fn hfn_m hfn_c qb
    have hset : {a : α | IsAffineOn (fn a) (Set.Ioo (qb.1.1 : ℝ) qb.1.2)} =
        ⋂ r : {r : ℚ // (qb.1.1 : ℝ) < (r : ℝ) ∧ (r : ℝ) < qb.1.2},
          {a : α | fn a r.1 = secantAffine (fn a) qb.1.1 qb.1.2 r.1} := by
      ext a
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Subtype.forall, secantAffine_apply]
      exact (isAffineOn_Ioo_rat_iff qb.2.2.1
        ((hfn_c a).mono (Set.Icc_subset_Icc qb.2.1 qb.2.2.2))).trans
        ⟨fun H r hr ↦ H r hr.1 hr.2, fun H r h1 h2 ↦ H r ⟨h1, h2⟩⟩
    rw [hset]
    refine MeasurableSet.iInter fun r ↦ measurableSet_eq_fun (hfn_m r.1) ?_
    simp only [secantAffine_apply]
    have hp := hfn_m qb.1.1; have hq := hfn_m qb.1.2; fun_prop
  have hset : (fun a ↦
      (nonAffineSet (fun t ↦ relu (h a t + θ a)) (Set.Icc 0 c) \
        ⋃ r, nonAffineSet (g r a) (Set.Icc 0 c)).ncard) ⁻¹' Set.Ici m =
      ⋃ q : Fin m → QBox c,
        {a : α | ∀ i j, i ≠ j → Disjoint (Set.Ioo ((q i).1.1 : ℝ) (q i).1.2)
          (Set.Ioo ((q j).1.1 : ℝ) (q j).1.2)} ∩
        ⋂ i : Fin m,
          ({a : α | IsAffineOn (h a) (Set.Ioo ((q i).1.1 : ℝ) (q i).1.2)} ∩
           (⋂ r : ι, {a : α | IsAffineOn (g r a) (Set.Ioo ((q i).1.1 : ℝ) (q i).1.2)}) ∩
           {a : α | (h a (q i).1.1 + θ a) * (h a (q i).1.2 + θ a) < 0}) := by
    ext a
    simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_ofPred_eq, Set.mem_iUnion,
      Set.mem_inter_iff, Set.mem_iInter, and_assoc]
    exact ncard_relu_diff_ge_iff hc (θ a) (hh_cont a) (fun r ↦ hg_cont r a)
      (fun r ↦ hg_fin r a) (hh_sub a) m
  rw [hset]
  refine MeasurableSet.iUnion fun q ↦
    MeasurableSet.inter (MeasurableSet.const _) (MeasurableSet.iInter fun i ↦ ?_)
  refine MeasurableSet.inter (MeasurableSet.inter (hmeas_aff h hh_meas hh_cont (q i))
    (MeasurableSet.iInter fun r ↦ hmeas_aff (g r) (hg_meas r) (hg_cont r) (q i))) ?_
  have hp := hh_meas (q i).1.1; have hq := hh_meas (q i).1.2
  exact measurableSet_lt (by fun_prop) measurable_const

end Measurability

end Papers.arxiv_2210_00805
