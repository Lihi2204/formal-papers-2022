module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fan Wu, Mario E. Villanueva, Boris Houska,
   "Ambiguity Tube MPC", arXiv:2206.09085, https://arxiv.org/abs/2206.09085. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_09085.StabilityDefs
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Stability Counterexamples for Ambiguity Tube MPC

Counterexamples complementing Section 3.4 of Wu–Villanueva–Houska (`arXiv:2206.09085`):
`not_isRobustlyStable_nonSingleton` (Theorem 3, `\label{thm::stability}`, non-singleton $\Omega$)
and `not_isRobustlyAsymptoticallyStable_singleton` (Theorem 4, `\label{thm::asympstability}`,
singleton $\Omega = \{\delta_0\}$).
-/

public section
noncomputable section
open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology
namespace Papers.arxiv_2206_09085

private abbrev dom01 : EuclideanDomain 1 := intervalDomain 0 1 zero_lt_one
private abbrev dom11 : EuclideanDomain 1 := intervalDomain (-1) 1 (by norm_num)
private abbrev dom0 : EuclideanDomain 1 := boxDomain 0 0 (fun _ ↦ le_rfl)
private abbrev pt01 (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : ↥dom01 :=
  ⟨WithLp.toLp 2 fun _ ↦ t, (mem_intervalDomain _).2 ⟨h0, h1⟩⟩
private abbrev pt11 (t : ℝ) (h0 : -1 ≤ t) (h1 : t ≤ 1) : ↥dom11 :=
  ⟨WithLp.toLp 2 fun _ ↦ t, (mem_intervalDomain _).2 ⟨h0, h1⟩⟩
private abbrev p0 : ↥dom01 := pt01 0 le_rfl zero_le_one
private abbrev c0 (x : ↥dom01) : ℝ := x.1 0
private abbrev wcp0 : AmbiguitySet ↥dom01 → ℝ := worstCasePerformance c0
private abbrev blend (t a b : ℝ) : ℝ := (1 - t) * a + t * b
private lemma dist_euclid1 {D : EuclideanDomain 1} (a b : ↥D) : dist a b = |a.1 0 - b.1 0| :=
  (EuclideanSpace.dist_eq a.1 b.1).trans <| by
    rw [Fin.sum_univ_one, Real.dist_eq, Real.sqrt_sq (abs_nonneg _)]
private lemma hx0_lip : LipschitzWith 1 c0 :=
  LipschitzWith.of_dist_le_mul fun _ _ ↦ by rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_euclid1]
private lemma c0_cont : Continuous c0 := hx0_lip.continuous
private lemma mem01 (x : ↥dom01) : x.1 0 ∈ Set.Icc (0 : ℝ) 1 := (mem_intervalDomain _).1 x.2
private lemma abs_sub_le_one {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    |a - b| ≤ 1 := abs_le.2 ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩
private lemma blend_mem_Icc {t a b : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) : blend t a b ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨by nlinarith [ha.1, hb.1], by nlinarith [ha.2, hb.2]⟩
private lemma blend_sub_le {a0 a1 b0 b1 t t' C : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (ha : |a0 - b0| ≤ C) (hb : |a1 - b1| ≤ C) (hd : |b0 - b1| ≤ 1) :
    |blend t a0 a1 - blend t' b0 b1| ≤ C + |t - t'| := by
  have h1 := (abs_add_le ((1 - t) * (a0 - b0) + t * (a1 - b1)) ((t' - t) * (b0 - b1))).trans
    (add_le_add (abs_add_le _ _) le_rfl)
  rw [show (1 - t) * (a0 - b0) + t * (a1 - b1) + (t' - t) * (b0 - b1) =
    blend t a0 a1 - blend t' b0 b1 by ring, abs_mul, abs_mul, abs_mul,
    abs_of_nonneg (sub_nonneg.2 ht1), abs_of_nonneg ht0, abs_sub_comm t' t] at h1
  nlinarith [mul_le_mul_of_nonneg_left ha (sub_nonneg.2 ht1), mul_le_mul_of_nonneg_left hb ht0,
    mul_le_mul_of_nonneg_left hd (abs_nonneg (t - t'))]
private lemma ambiguityTransition_dirac_of_const {nx nu nw : ℕ} {X : EuclideanDomain nx}
    {U : EuclideanDomain nu} {W : EuclideanDomain nw} (f : ↥X → ↥U → ↥W → ↥X) {K_f : ℝ≥0}
    (hf : LipschitzWith K_f
      (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
    (Ω : AmbiguitySet ↥W) {ω₀ : ProbSpace ↥W} (hω₀ : ω₀ ∈ (Ω : Set (ProbSpace ↥W)))
    (x₀ y₀ : ↥X) (μ : LipPolicy X U) (hc : ∀ w, f x₀ (μ x₀) w = y₀) :
    ambiguityTransition f hf Ω (diracAmbiguity x₀) μ = diracAmbiguity y₀ := by
  have htr : ∀ ω, transitionPhi f hf (diracProb x₀) μ ω = diracProb y₀ := fun ω ↦
    TauCeti.WassersteinSpace.ext <| ProbabilityMeasure.toMeasure_injective <| by
      rw [toMeasure_transitionPhi, toMeasure_diracProb, Measure.dirac_prod, Measure.map_map
        (measurable_uncurry_f_prod (continuous_of_lipschitzWith_triple hf) μ.continuous.measurable)
        measurable_prodMk_left, show (fun xw : ↥X × ↥W ↦ f xw.1 (μ xw.1) xw.2) ∘ Prod.mk x₀ =
        fun _ ↦ y₀ from funext hc, Measure.map_const, measure_univ, one_smul, toMeasure_diracProb]
  ext r; simp only [SetLike.mem_coe, mem_ambiguityTransition_iff, mem_diracAmbiguity]
  exact ⟨fun ⟨_, h0, ω, _, hr⟩ ↦ by subst h0; subst hr; exact htr ω,
    fun hr ↦ ⟨diracProb x₀, rfl, ω₀, hω₀, by subst hr; exact htr ω₀⟩⟩

section NonSingletonCounterexample
private def latC (n : ℕ) : ℝ := (8 / 9 : ℝ) ^ n
private def latR (n : ℕ) : ℝ := latC n / 1000
private def bVal (s : Bool) (n : ℕ) : ℝ := (if s then 78 / 100 else 76 / 100) * latC n
private def bPrev (s : Bool) (n : ℕ) : ℝ := if n = 0 then 1 else bVal s (n - 1)
private lemma latC_pos (n : ℕ) : 0 < latC n := pow_pos (by norm_num) n
private lemma latC_le_one (n : ℕ) : latC n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
private lemma latC_succ (n : ℕ) : latC (n + 1) = (8 / 9) * latC n := pow_succ' _ n
private lemma latC_anti {m n : ℕ} (h : m ≤ n) : latC n ≤ latC m :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) h
private lemma latC_prev {n : ℕ} (hn : n ≠ 0) : latC (n - 1) = (9 / 8) * latC n := by
  have h := latC_succ (n - 1); rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hn)] at h; linarith
private lemma bVal_bounds (s : Bool) (n : ℕ) :
    (76 / 100) * latC n ≤ bVal s n ∧ bVal s n ≤ (78 / 100) * latC n := by
  cases s <;> simp only [bVal, ↓reduceIte, Bool.false_eq_true] <;>
    exact ⟨by linarith [latC_pos n], by linarith [latC_pos n]⟩
private lemma bPrev_bounds (s : Bool) (n : ℕ) :
    (855 / 1000) * latC n ≤ bPrev s n ∧ bPrev s n ≤ latC n := by
  by_cases hn : n = 0
  · subst hn; simp only [bPrev, ↓reduceIte, latC, pow_zero]; constructor <;> norm_num
  · have ⟨_, _⟩ := bVal_bounds s (n - 1); have := latC_prev hn
    simp only [bPrev, hn, ↓reduceIte]; constructor <;> linarith [latC_pos n]
private def openBump (p : ℕ × Bool) : Set ℝ :=
  Set.Ioo (bVal p.2 p.1 - latR p.1) (bVal p.2 p.1 + latR p.1)
private lemma openBump_subset {p : ℕ × Bool} {x : ℝ} (hx : x ∈ openBump p) :
    (759 / 1000) * latC p.1 < x ∧ x < (781 / 1000) * latC p.1 := by
  have ⟨_, _⟩ := hx; have := latC_pos p.1; have ⟨_, _⟩ := bVal_bounds p.2 p.1
  unfold latR at *; exact ⟨by linarith, by linarith⟩
private lemma openBump_disjoint {p q : ℕ × Bool} (hpq : p ≠ q) :
    Disjoint (openBump p) (openBump q) := by
  rw [Set.disjoint_left]; intro x hxp hxq
  have hsep : ∀ {a b : ℕ} {s t : Bool}, a < b → x ∈ openBump (a, s) → x ∈ openBump (b, t) →
      False := fun {a _ _ _} hlt ha hb ↦ by
    have := (openBump_subset ha).1; have := (openBump_subset hb).2
    have := latC_succ a ▸ latC_anti (Nat.succ_le_of_lt hlt); linarith [latC_pos a]
  rcases lt_trichotomy p.1 q.1 with h | h | h
  · exact hsep h hxp hxq
  · rcases p with ⟨n, s⟩; rcases q with ⟨m, t⟩; dsimp only at h; subst h; have := latC_pos n
    cases s <;> cases t <;> simp_all [openBump, bVal, latR] <;> linarith
  · exact hsep h hxq hxp
private def hatFun (n : ℕ) (s : Bool) (x : ℝ) : ℝ := max 0 (1 - |x - bVal s n| / latR n)
private lemma hatFun_bounds (n : ℕ) (s : Bool) (x : ℝ) : 0 ≤ hatFun n s x ∧ hatFun n s x ≤ 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (sub_le_self _ (div_nonneg (abs_nonneg _)
    (by unfold latR; linarith [latC_pos n])))⟩
private lemma abs_hatFun_sub_le (n : ℕ) (s : Bool) (x y : ℝ) :
    |hatFun n s x - hatFun n s y| ≤ (1000 / latC n) * |x - y| := by
  have hc := latC_pos n; have hr : 0 < latR n := by unfold latR; linarith
  have h1 : |hatFun n s x - hatFun n s y| ≤ |(|y - bVal s n| - |x - bVal s n|)| / latR n := by
    simpa only [hatFun, max_comm (0 : ℝ), show (1 - |x - bVal s n| / latR n) -
      (1 - |y - bVal s n| / latR n) = (|y - bVal s n| - |x - bVal s n|) / latR n by ring,
      abs_div, abs_of_pos hr] using abs_max_sub_max_le_abs
      (1 - |x - bVal s n| / latR n) (1 - |y - bVal s n| / latR n) (0 : ℝ)
  refine h1.trans ((div_le_div_of_nonneg_right (abs_abs_sub_abs_le_abs_sub _ _) hr.le).trans_eq ?_)
  rw [show (y - bVal s n) - (x - bVal s n) = -(x - y) by ring, abs_neg, latR]; field_simp [hc.ne']
private def bumpEval (δ : ℕ → Bool → ℝ → ℝ) (x : ℝ) : ℝ := by
  classical
  exact if h : ∃ p : ℕ × Bool, x ∈ openBump p then
    δ (Classical.choose h).1 (Classical.choose h).2 x else 0
private lemma bumpEval_mem (δ : ℕ → Bool → ℝ → ℝ) {n : ℕ} {s : Bool} {x : ℝ}
    (hx : x ∈ openBump (n, s)) : bumpEval δ x = δ n s x := by
  dsimp only [bumpEval]; split_ifs with h
  · rw [show Classical.choose h = (n, s) from by_contra fun hne ↦
      (Set.disjoint_left.1 (openBump_disjoint hne) (Classical.choose_spec h)) hx]
  · exact absurd ⟨(n, s), hx⟩ h
private lemma bumpEval_notMem (δ : ℕ → Bool → ℝ → ℝ) {x : ℝ}
    (hx : ∀ p : ℕ × Bool, x ∉ openBump p) : bumpEval δ x = 0 := by
  dsimp only [bumpEval]; split_ifs with h <;> [exact absurd (Classical.choose_spec h) (hx _); rfl]
private lemma bumpEval_lipschitz {δ : ℕ → Bool → ℝ → ℝ} {L₀ : ℝ} (hL₀ : 0 ≤ L₀)
    (hzero : ∀ n s x, x ∉ openBump (n, s) → δ n s x = 0)
    (hlip : ∀ n s x y, x ∈ openBump (n, s) → |δ n s x - δ n s y| ≤ L₀ * |x - y|) (x y : ℝ) :
    |bumpEval δ x - bumpEval δ y| ≤ (2 * L₀) * |x - y| := by
  have h1 : ∀ n s a b, a ∈ openBump (n, s) → b ∉ openBump (n, s) → |δ n s a| ≤ L₀ * |a - b| :=
    fun n s a b ha hb ↦ by simpa [hzero n s b hb] using hlip n s a b ha
  by_cases hx : ∃ p, x ∈ openBump p <;> by_cases hy : ∃ q, y ∈ openBump q
  · obtain ⟨p, hxp⟩ := hx; obtain ⟨q, hyq⟩ := hy; rw [bumpEval_mem δ hxp, bumpEval_mem δ hyq]
    by_cases hpq : p = q
    · subst hpq; linarith [hlip p.1 p.2 x y hxp, mul_nonneg hL₀ (abs_nonneg (x - y))]
    · have hb := h1 q.1 q.2 y x hyq (Set.disjoint_left.1 (openBump_disjoint hpq) hxp)
      rw [abs_sub_comm y x] at hb
      linarith [abs_sub (δ p.1 p.2 x) (δ q.1 q.2 y),
        h1 p.1 p.2 x y hxp (Set.disjoint_left.1 (openBump_disjoint (Ne.symm hpq)) hyq)]
  · obtain ⟨p, hxp⟩ := hx; rw [bumpEval_mem δ hxp, bumpEval_notMem δ fun q h ↦ hy ⟨q, h⟩, sub_zero]
    linarith [h1 p.1 p.2 x y hxp fun h ↦ hy ⟨p, h⟩, mul_nonneg hL₀ (abs_nonneg (x - y))]
  · obtain ⟨q, hyq⟩ := hy; rw [bumpEval_notMem δ fun p h ↦ hx ⟨p, h⟩, bumpEval_mem δ hyq,
      zero_sub, abs_neg, abs_sub_comm]
    linarith [h1 q.1 q.2 y x hyq fun h ↦ hx ⟨q, h⟩, mul_nonneg hL₀ (abs_nonneg (y - x))]
  · rw [bumpEval_notMem δ fun p h ↦ hx ⟨p, h⟩, bumpEval_notMem δ fun q h ↦ hy ⟨q, h⟩,
      sub_self, abs_zero]; positivity
private def gBase (u : Bool) (x : ℝ) : ℝ := if u then x else (97 / 100) * x
private def gTarg (u w : Bool) (n : ℕ) (s : Bool) : ℝ :=
  if u then bPrev w n else if w = s then latC n else 0
private abbrev gPert (u w : Bool) (n : ℕ) (s : Bool) (x : ℝ) : ℝ :=
  hatFun n s x * (gTarg u w n s - gBase u x)
private def gB (u w : Bool) (x : ℝ) : ℝ := gBase u x + bumpEval (gPert u w) x
private lemma gB_mem {u w : Bool} {n : ℕ} {s : Bool} {x : ℝ} (hx : x ∈ openBump (n, s)) :
    gB u w x = blend (hatFun n s x) (gBase u x) (gTarg u w n s) := by
  rw [gB, bumpEval_mem _ hx]; ring
private lemma gB_notMem (u w : Bool) {x : ℝ} (hx : ∀ p, x ∉ openBump p) : gB u w x = gBase u x := by
  rw [gB, bumpEval_notMem _ hx, add_zero]
private lemma gTarg_bounds (u w : Bool) (n : ℕ) (s : Bool) :
    gTarg u w n s ∈ Set.Icc (0 : ℝ) (latC n) := by
  cases u <;> simp only [gTarg, ↓reduceIte, Bool.false_eq_true]
  · split_ifs <;> [exact ⟨(latC_pos n).le, le_rfl⟩; exact ⟨le_rfl, (latC_pos n).le⟩]
  · exact ⟨by linarith [(bPrev_bounds w n).1, latC_pos n], (bPrev_bounds w n).2⟩
private lemma gB_bounds (u w : Bool) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    gB u w x ∈ Set.Icc (0 : ℝ) 1 := by
  have hb : gBase u x ∈ Set.Icc (0 : ℝ) 1 := by
    cases u <;> simp only [gBase, ↓reduceIte, Bool.false_eq_true, Set.mem_Icc] <;>
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  by_cases hex : ∃ p : ℕ × Bool, x ∈ openBump p
  · obtain ⟨⟨n, s⟩, hxs⟩ := hex; rw [gB_mem hxs]; have ht := gTarg_bounds u w n s
    exact blend_mem_Icc (hatFun_bounds n s x).1 (hatFun_bounds n s x).2 hb
      ⟨ht.1, ht.2.trans (latC_le_one n)⟩
  · push Not at hex; simpa [gB_notMem u w hex] using hb
private lemma gB_lip (u w : Bool) (x y : ℝ) : |gB u w x - gB u w y| ≤ 2003 * |x - y| := by
  have hbl : ∀ a b, |gBase u a - gBase u b| ≤ |a - b| := fun a b ↦ by
    cases u <;> simp only [gBase, Bool.false_eq_true, ↓reduceIte]
    · rw [← mul_sub, abs_mul, abs_of_pos (by norm_num)]; linarith [abs_nonneg (a - b)]
    · rfl
  have hzero : ∀ n s z, z ∉ openBump (n, s) → gPert u w n s z = 0 := fun n s z hz ↦ by
    have hr : 0 < latR n := by unfold latR; linarith [latC_pos n]
    have hge : latR n ≤ |z - bVal s n| := le_of_not_gt fun h ↦
      hz ⟨by linarith [(abs_sub_lt_iff.1 h).2], by linarith [(abs_sub_lt_iff.1 h).1]⟩
    dsimp only [gPert]; rw [hatFun, max_eq_left (by linarith [(one_le_div hr).2 hge]), zero_mul]
  have hstep : ∀ n s p q, p ∈ openBump (n, s) → |gPert u w n s p - gPert u w n s q| ≤
      1001 * |p - q| := fun n s p q hp ↦ by
    have := openBump_subset hp; have hc := latC_pos n; have htg := gTarg_bounds u w n s
    have hbg : gBase u p ∈ Set.Icc 0 (latC n) := by
      cases u <;> simp only [gBase, ↓reduceIte, Bool.false_eq_true, Set.mem_Icc] <;>
        exact ⟨by linarith, by linarith⟩
    have h1 := mul_le_mul (abs_hatFun_sub_le n s p q) (abs_le.2 ⟨by linarith [htg.1, hbg.2],
      by linarith [htg.2, hbg.1]⟩ : |gTarg u w n s - gBase u p| ≤ latC n) (abs_nonneg _)
      (by positivity)
    have hm : (1000 / latC n) * |p - q| * latC n = 1000 * |p - q| := by field_simp [hc.ne']
    have h2 : |hatFun n s q| * |gBase u q - gBase u p| ≤ 1 * |p - q| := mul_le_mul
      (by rw [abs_of_nonneg (hatFun_bounds n s q).1]; exact (hatFun_bounds n s q).2)
      (by rw [abs_sub_comm p q]; exact hbl q p) (abs_nonneg _) zero_le_one
    rw [show gPert u w n s p - gPert u w n s q = (hatFun n s p - hatFun n s q) *
      (gTarg u w n s - gBase u p) + hatFun n s q * (gBase u q - gBase u p) by ring]
    exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul]; linarith)
  rw [gB, gB, show (gBase u x + bumpEval (gPert u w) x) - (gBase u y + bumpEval (gPert u w) y) =
    (gBase u x - gBase u y) + (bumpEval (gPert u w) x - bumpEval (gPert u w) y) by ring]
  exact (abs_add_le _ _).trans
    (by linarith [hbl x y, bumpEval_lipschitz (by norm_num) hzero hstep x y])
private abbrev gU (w : Bool) (x u : ℝ) : ℝ := blend u (gB false w x) (gB true w x)
private abbrev f1Raw (x u w : ℝ) : ℝ := blend ((1 + w) / 2) (gU false x u) (gU true x u)
private lemma gU_bounds (w : Bool) {x u : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) : gU w x u ∈ Set.Icc (0 : ℝ) 1 :=
  blend_mem_Icc hu.1 hu.2 (gB_bounds false w hx) (gB_bounds true w hx)
private def f1 (x u : ↥dom01) (w : ↥dom11) : ↥dom01 :=
  have hw := (mem_intervalDomain _).1 w.2
  have hfb := blend_mem_Icc (by linarith [hw.1]) (by linarith [hw.2])
    (gU_bounds false (mem01 x) (mem01 u)) (gU_bounds true (mem01 x) (mem01 u))
  pt01 (f1Raw (x.1 0) (u.1 0) (w.1 0)) hfb.1 hfb.2
private lemma f1_lip : LipschitzWith 2003 (fun z : WithLp 1 (↥dom01 × WithLp 1 (↥dom01 × ↥dom11)) ↦
    f1 z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2) := by
  rw [lipschitzWith_triple_iff]; intro x x' u u' w w'
  rw [NNReal.coe_ofNat, dist_euclid1, dist_euclid1 x x', dist_euclid1 u u', dist_euclid1 w w']
  have hgu : ∀ b, |gU b (x.1 0) (u.1 0) - gU b (x'.1 0) (u'.1 0)| ≤
      2003 * |x.1 0 - x'.1 0| + |u.1 0 - u'.1 0| := fun b ↦
    blend_sub_le (mem01 u).1 (mem01 u).2 (t' := u'.1 0) (gB_lip false b _ _) (gB_lip true b _ _)
      (abs_sub_le_one (gB_bounds false b (mem01 x')) (gB_bounds true b (mem01 x')))
  have hbd := blend_sub_le (t := (1 + w.1 0) / 2) (t' := (1 + w'.1 0) / 2)
    (by linarith [((mem_intervalDomain _).1 w.2).1])
    (by linarith [((mem_intervalDomain _).1 w.2).2]) (hgu false) (hgu true)
    (abs_sub_le_one (gU_bounds false (mem01 x') (mem01 u')) (gU_bounds true (mem01 x') (mem01 u')))
  have htw : |(1 + w.1 0) / 2 - (1 + w'.1 0) / 2| ≤ |w.1 0 - w'.1 0| := by
    rw [show (1 + w.1 0) / 2 - (1 + w'.1 0) / 2 = (w.1 0 - w'.1 0) / 2 by ring,
      abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith [abs_nonneg (w.1 0 - w'.1 0)]
  change |f1Raw _ _ _ - f1Raw _ _ _| ≤ _; linarith [hbd, htw, abs_nonneg (x.1 0 - x'.1 0),
    abs_nonneg (u.1 0 - u'.1 0), abs_nonneg (w.1 0 - w'.1 0)]
private lemma f1_cont : Continuous (fun z : ↥dom01 × ↥dom01 × ↥dom11 ↦ f1 z.1 z.2.1 z.2.2) :=
  continuous_of_lipschitzWith_triple f1_lip
private def u11 : ↥dom01 := pt01 1 zero_le_one le_rfl
private def mu10 : LipPolicy dom01 dom01 := constPolicy dom01 p0
private def mu11 : LipPolicy dom01 dom01 := constPolicy dom01 u11
private def fam1 : AncillaryFamily dom01 dom01 :=
  sobolev1DFamily zero_lt_one dom01 (insert mu10 {mu11}) ⟨mu10, Set.mem_insert _ _⟩
    (isCompact_singleton.insert _) 0 fun _ hν ↦ by
      rcases hν with rfl | h1
      · exact LipschitzWith.const _
      · rw [Set.mem_singleton_iff.1 h1]; exact LipschitzWith.const _
private def w1Neg : ↥dom11 := pt11 (-1) le_rfl (by norm_num)
private def w1Pos : ↥dom11 := pt11 1 (by norm_num) le_rfl
private abbrev omComb (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) : ProbSpace ↥dom11 :=
  convexCombProb θ h0 h1 (diracProb w1Neg) (diracProb w1Pos)
private def omA : ProbSpace ↥dom11 := omComb (3 / 4) (by norm_num) (by norm_num)
private def omB : ProbSpace ↥dom11 := omComb (1 / 4) (by norm_num) (by norm_num)
private def omOmega : AmbiguitySet ↥dom11 := singletonAmbiguity omA ⊔ singletonAmbiguity omB
private lemma integral_comb1 {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {φ : ↥dom11 → ℝ}
    (hφ : Continuous φ) :
    ∫ w, φ w ∂((omComb θ h0 h1 : ProbabilityMeasure ↥dom11) : Measure ↥dom11) =
      θ * φ w1Neg + (1 - θ) * φ w1Pos := by
  rw [integral_convexCombProb θ h0 h1 _ _ (integrable_of_continuous_probSpace hφ _)
    (integrable_of_continuous_probSpace hφ _), integral_diracProb, integral_diracProb]
private lemma g0_comb_le {θ : ℝ} (hθ : θ = 3 / 4 ∨ θ = 1 / 4) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    θ * gB false false x + (1 - θ) * gB false true x ≤ x := by
  by_cases hex : ∃ p : ℕ × Bool, x ∈ openBump p
  · obtain ⟨⟨n, s⟩, hxs⟩ := hex; rw [gB_mem hxs, gB_mem hxs]
    have hcn : (3 / 4 : ℝ) * latC n ≤ x := by linarith [(openBump_subset hxs).1, latC_pos n]
    have ⟨hp, hq⟩ := hatFun_bounds n s x
    have hc : θ * gTarg false false n s + (1 - θ) * gTarg false true n s ≤ x := by
      cases s <;> rcases hθ with rfl | rfl <;> simp [gTarg] <;> linarith [latC_pos n]
    rw [show θ * blend (hatFun n s x) (gBase false x) (gTarg false false n s) +
      (1 - θ) * blend (hatFun n s x) (gBase false x) (gTarg false true n s) = (1 - hatFun n s x) *
      gBase false x + hatFun n s x * (θ * gTarg false false n s + (1 - θ) * gTarg false true n s)
      by ring]
    have hb : gBase false x ≤ x := by
      simp only [gBase, Bool.false_eq_true, ↓reduceIte]; linarith [hx.1]
    nlinarith
  · push Not at hex; rw [gB_notMem false false hex, gB_notMem false true hex]
    simp only [gBase, Bool.false_eq_true, ↓reduceIte]; rcases hθ with rfl | rfl <;> linarith [hx.1]
private lemma gU_ge {x u : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    (97 / 100 : ℝ) * x ≤ gU false x u ∨ (97 / 100 : ℝ) * x ≤ gU true x u := by
  have hcomb : ∀ {a b}, (97 / 100) * x ≤ a → (97 / 100) * x ≤ b → (97 / 100) * x ≤ blend u a b :=
    fun ha hb ↦ by nlinarith [hu.1, hu.2]
  by_cases hex : ∃ p : ℕ × Bool, x ∈ openBump p
  · obtain ⟨⟨n, s⟩, hxs⟩ := hex; have := (openBump_subset hxs).2
    have ⟨hp, hq⟩ := hatFun_bounds n s x
    have ht : ∀ w, (97 / 100) * x ≤ gB true w x := fun w ↦ by
      rw [gB_mem hxs]; simp only [gBase, gTarg, blend, ↓reduceIte]
      nlinarith [hx.1, (bPrev_bounds w n).1, latC_pos n]
    have hg : (97 / 100) * x ≤ gB false s x := by
      rw [gB_mem hxs]; simp only [gBase, gTarg, blend, ↓reduceIte, Bool.false_eq_true]
      nlinarith [hx.1, latC_pos n]
    cases s <;> [exact Or.inl (hcomb hg (ht false)); exact Or.inr (hcomb hg (ht true))]
  · push Not at hex; left; exact hcomb (by rw [gB_notMem false false hex]; rfl)
      (by rw [gB_notMem true false hex]; simp [gBase]; linarith [hx.1])
private lemma gB_eval_at_pts :
    (∀ w s n, gB false w (bVal s n) = (if w = s then latC n else 0) ∧
      gB true w (bVal s n) = bPrev w n) ∧
    (∀ u w n, gB u w (latC n) = gBase u (latC n)) ∧ (∀ u w, gB u w 0 = 0) := by
  have hctr : ∀ u w s n, gB u w (bVal s n) = gTarg u w n s := fun u w s n ↦ by
    have hr : 0 < latR n := by unfold latR; linarith [latC_pos n]
    rw [gB_mem (⟨by linarith, by linarith⟩ : bVal s n ∈ openBump (n, s)), hatFun, sub_self,
      abs_zero, zero_div, sub_zero, max_eq_right zero_le_one, blend]; ring
  have hnc : ∀ j (p : ℕ × Bool), latC j ∉ openBump p := fun j ⟨m, k⟩ hmem ↦ by
    have hsub := openBump_subset hmem
    rcases le_or_gt j m with hjm | hmj
    · have := latC_anti hjm; linarith [latC_pos m]
    · rcases (by omega : j = m + 1 ∨ j = m + 2 ∨ m + 3 ≤ j) with rfl | rfl | hm3
      · rw [latC_succ] at hsub; linarith [latC_pos m]
      · rw [latC_succ, latC_succ] at hsub; linarith [latC_pos m]
      · have hle := latC_anti hm3; rw [latC_succ, latC_succ, latC_succ] at hle
        linarith [latC_pos m]
  refine ⟨fun w s n ↦ ⟨by rw [hctr]; rfl, by rw [hctr]; rfl⟩,
    fun u w n ↦ gB_notMem u w (hnc n), fun u w ↦ ?_⟩
  rw [gB_notMem u w fun p h ↦ by linarith [(openBump_subset h).1, latC_pos p.1]]
  cases u <;> simp [gBase]
private def polB : Bool → LipPolicy dom01 dom01 | false => mu10 | true => mu11
private abbrev cost2 (y : ↥dom01) (b₀ b₁ : Bool) : ℝ := wcp0 (ambiguityTransition f1 f1_lip omOmega
  (ambiguityTransition f1 f1_lip omOmega (diracAmbiguity y) (polB b₀)) (polB b₁))
private def step2Val (y : ℝ) (b₀ b₁ : Bool) (θ₁ θ₂ : ℝ) : ℝ :=
  θ₁ * (θ₂ * gB b₁ false (gB b₀ false y) + (1 - θ₂) * gB b₁ true (gB b₀ false y)) +
    (1 - θ₁) * (θ₂ * gB b₁ false (gB b₀ true y) + (1 - θ₂) * gB b₁ true (gB b₀ true y))
private lemma f1_cont_coord :
    Continuous (fun z : ↥dom01 × ↥dom01 × ↥dom11 ↦ (f1 z.1 z.2.1 z.2.2).1 0) :=
  c0_cont.comp f1_cont
private lemma f1_cont_x (ν : LipPolicy dom01 dom01) (w : ↥dom11) :
    Continuous fun x : ↥dom01 ↦ (f1 x (ν x) w).1 0 :=
  f1_cont_coord.comp (continuous_id.prodMk (ν.continuous.prodMk continuous_const))
private lemma f1_cont_w (x u : ↥dom01) : Continuous fun w : ↥dom11 ↦ (f1 x u w).1 0 :=
  f1_cont_coord.comp ((continuous_const (y := x)).prodMk
    ((continuous_const (y := u)).prodMk continuous_id))
private lemma f1_w_neg (x u : ↥dom01) : (f1 x u w1Neg).1 0 = gU false (x.1 0) (u.1 0) := by
  simp only [f1, w1Neg, pt01, WithLp.ofLp_toLp, f1Raw, blend]; ring
private lemma f1_w_pos (x u : ↥dom01) : (f1 x u w1Pos).1 0 = gU true (x.1 0) (u.1 0) := by
  simp only [f1, w1Pos, pt01, WithLp.ofLp_toLp, f1Raw, blend]; ring
private lemma f1_polB_neg (x : ↥dom01) (b : Bool) :
    (f1 x (polB b x) w1Neg).1 0 = gB b false (x.1 0) := by
  rw [f1_w_neg]; cases b <;> (simp [polB, mu10, mu11, u11, p0, pt01]; ring)
private lemma f1_polB_pos (x : ↥dom01) (b : Bool) :
    (f1 x (polB b x) w1Pos).1 0 = gB b true (x.1 0) := by
  rw [f1_w_pos]; cases b <;> (simp [polB, mu10, mu11, u11, p0, pt01]; ring)
private lemma integral2_step2Val (y : ↥dom01) (b₀ b₁ : Bool) {θ₁ θ₂ : ℝ} (h10 : 0 ≤ θ₁)
    (h11 : θ₁ ≤ 1) (h20 : 0 ≤ θ₂) (h21 : θ₂ ≤ 1) :
    ∫ z : ↥dom01, c0 z ∂((transitionPhi f1 f1_lip (transitionPhi f1 f1_lip (diracProb y)
      (polB b₀) (omComb θ₁ h10 h11)) (polB b₁) (omComb θ₂ h20 h21) :
        ProbabilityMeasure ↥dom01) : Measure ↥dom01) = step2Val (y.1 0) b₀ b₁ θ₁ θ₂ := by
  let Φ₂ : ↥dom01 → ℝ := fun x ↦ θ₂ * (f1 x (polB b₁ x) w1Neg).1 0 +
    (1 - θ₂) * (f1 x (polB b₁ x) w1Pos).1 0
  have hΦ₂ : Continuous Φ₂ := (continuous_const.mul (f1_cont_x _ _)).add
    (continuous_const.mul (f1_cont_x _ _))
  rw [integral_transitionPhi f1 f1_lip _ _ _ c0_cont]
  simp_rw [fun x : ↥dom01 ↦ integral_comb1 h20 h21 (f1_cont_w x (polB b₁ x))]
  change ∫ x : ↥dom01, Φ₂ x ∂_ = _
  rw [integral_transitionPhi f1 f1_lip _ _ _ hΦ₂, integral_diracProb, integral_comb1 h10 h11
    (show Continuous (fun w : ↥dom11 ↦ Φ₂ (f1 y (polB b₀ y) w)) from hΦ₂.comp (f1_cont.comp
      ((continuous_const (y := y)).prodMk ((continuous_const (y := polB b₀ y)).prodMk
        continuous_id))))]
  simp only [Φ₂, f1_polB_neg, f1_polB_pos, step2Val]
private lemma step2Val_le_cost2 (y : ↥dom01) (b₀ b₁ : Bool) {θ₁ θ₂ : ℝ} (h10 : 0 ≤ θ₁)
    (h11 : θ₁ ≤ 1) (h20 : 0 ≤ θ₂) (h21 : θ₂ ≤ 1)
    (hm₁ : omComb θ₁ h10 h11 ∈ (omOmega : Set (ProbSpace ↥dom11)))
    (hm₂ : omComb θ₂ h20 h21 ∈ (omOmega : Set (ProbSpace ↥dom11))) :
    step2Val (y.1 0) b₀ b₁ θ₁ θ₂ ≤ cost2 y b₀ b₁ :=
  (integral2_step2Val y b₀ b₁ h10 h11 h20 h21).symm.trans_le (integral_le_worstCasePerformance
    c0_cont ((mem_ambiguityTransition_iff _ _ _ _ _ _).2 ⟨_,
      (mem_ambiguityTransition_iff _ _ _ _ _ _).2 ⟨diracProb y, Set.mem_singleton _, _, hm₁, rfl⟩,
      _, hm₂, rfl⟩))
private lemma cost2_le_of_step2Val (y : ↥dom01) (b₀ b₁ : Bool) {C : ℝ}
    (hC : ∀ θ₁ θ₂ : ℝ, (θ₁ = 3 / 4 ∨ θ₁ = 1 / 4) → (θ₂ = 3 / 4 ∨ θ₂ = 1 / 4) →
      step2Val (y.1 0) b₀ b₁ θ₁ θ₂ ≤ C) : cost2 y b₀ b₁ ≤ C := by
  let Q₂ := ambiguityTransition f1 f1_lip omOmega
    (ambiguityTransition f1 f1_lip omOmega (diracAmbiguity y) (polB b₀)) (polB b₁)
  rw [cost2, wcp0, worstCasePerformance_def]; refine csSup_le (Q₂.nonempty.image _) ?_
  rintro _ ⟨r, hr, rfl⟩
  obtain ⟨p₁, hp₁, ω₂, hω₂, rfl⟩ := (mem_ambiguityTransition_iff _ _ _ _ _ _).1 hr
  obtain ⟨p₀, hp₀, ω₁, hω₁, rfl⟩ := (mem_ambiguityTransition_iff _ _ _ _ _ _).1 hp₁
  rw [(mem_diracAmbiguity y p₀).1 hp₀]; dsimp only
  simp only [omOmega, NonemptyCompacts.coe_sup, coe_singletonAmbiguity, Set.mem_union,
    Set.mem_singleton_iff] at hω₁ hω₂
  rcases hω₁ with rfl | rfl <;> rcases hω₂ with rfl | rfl <;>
    [rw [omA, integral2_step2Val]; rw [omA, omB, integral2_step2Val];
     rw [omB, omA, integral2_step2Val]; rw [omB, integral2_step2Val]] <;>
    exact hC _ _ (by simp) (by simp)
private lemma tube2_last (y : ↥dom01) (μ : Fin (1 + 1) → LipPolicy dom01 dom01) :
    forwardAmbiguityTube f1 f1_lip omOmega (diracAmbiguity y) μ (Fin.last (1 + 1)) =
      ambiguityTransition f1 f1_lip omOmega
        (ambiguityTransition f1 f1_lip omOmega (diracAmbiguity y) (μ 0)) (μ 1) := by
  rw [show (Fin.last (1 + 1) : Fin 3) = (1 : Fin 2).succ from rfl, forwardAmbiguityTube_succ,
    show (1 : Fin 2).castSucc = (0 : Fin 2).succ from rfl, forwardAmbiguityTube_succ,
    Fin.castSucc_zero, forwardAmbiguityTube_zero]
private lemma tube_mem_feasible (y : ↥dom01) (ν : Fin (1 + 1) → ↥fam1.carrier) :
    (forwardAmbiguityTube f1 f1_lip omOmega (diracAmbiguity y) (fun k ↦ (ν k).1), ν) ∈
      mpcFeasibleSet f1 f1_lip fam1 omOmega (1 + 1) y := by
  rw [mem_mpcFeasibleSet_iff f1 f1_lip]; dsimp only; rw [forwardAmbiguityTube_zero]
  exact ⟨Set.mem_singleton _, isAmbiguityTube_forwardAmbiguityTube _ _ _ _ _⟩
private lemma mpcFeedback_at_bVal (hLM : IsProperStageTerminalCost fam1 (fun _ _ ↦ (0 : ℝ)) wcp0)
    (s : Bool) (j : ℕ) (hj : 1 ≤ j) (x : ↥dom01) (hx : x.1 0 = bVal s j) :
    mpcFeedbackLaw f1_lip fam1 omOmega 1 hLM.continuous_stage
      hLM.continuous_terminal (hLM.continuous_mpcValue f1_lip omOmega (1 + 1)) x = u11 := by
  have ⟨hB, hC, hZ⟩ := gB_eval_at_pts; have hj0 : j ≠ 0 := Nat.ne_of_gt hj; have := latC_pos j
  have hmA : omA ∈ (omOmega : Set (ProbSpace ↥dom11)) := by simp [omOmega]
  have hmB : omB ∈ (omOmega : Set (ProbSpace ↥dom11)) := by simp [omOmega]
  have h10 : cost2 x true false ≤ (45 / 64 : ℝ) * latC j := cost2_le_of_step2Val x true false
    fun θ₁ θ₂ h1 h2 ↦ by
      simp only [step2Val, hx, hB, bPrev, hj0, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
        latC_prev hj0]
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> linarith
  have hlt : ∀ b₁ : Bool, cost2 x true false < cost2 x false b₁ := fun b₁ ↦ by
    cases s <;> [refine h10.trans_lt (lt_of_lt_of_le ?_ (step2Val_le_cost2 x false b₁ _ _ _ _
        hmA hmA));
      refine h10.trans_lt (lt_of_lt_of_le ?_ (step2Val_le_cost2 x false b₁ _ _ _ _ hmB hmA))] <;>
      (cases b₁ <;> simp only [step2Val, hx, hB, hC, hZ, gBase, ↓reduceIte, Bool.false_eq_true,
        Bool.true_eq_false] <;> linarith)
  let hV := hLM.continuous_mpcValue f1_lip omOmega (1 + 1)
  let σ := mpcOptimalSelector f1_lip fam1 omOmega (1 + 1)
    hLM.continuous_stage hLM.continuous_terminal hV
  have hfeas := (mem_mpcFeasibleSet_iff _ _ _ _ _ _ _).1 (mpcOptimalSelector_mem_feasible f1_lip
    fam1 omOmega (1 + 1) hLM.continuous_stage hLM.continuous_terminal hV x)
  have hm_le : wcp0 (ambiguityTransition f1 f1_lip omOmega (ambiguityTransition f1 f1_lip omOmega
      (diracAmbiguity x) ((σ x).2 0).1) ((σ x).2 1).1) ≤
      mpcValue f1 f1_lip fam1 omOmega (1 + 1) (fun _ _ ↦ 0) wcp0 x := by
    rw [← tube2_last x (fun k ↦ ((σ x).2 k).1)]
    refine (hLM.proper_terminal.mono (forwardAmbiguityTube_enclosed_of_tube f1 f1_lip omOmega
      (ambiguityEnclosed_singleton_of_mem hfeas.1) hfeas.2 (Fin.last (1 + 1)))).trans_eq ?_
    rw [← mpcObjective_mpcOptimalSelector f1_lip fam1 omOmega (1 + 1)
      hLM.continuous_stage hLM.continuous_terminal hV x, mpcObjective_apply]; simp
  let ν10 : Fin (1 + 1) → ↥fam1.carrier :=
    ![⟨mu11, Set.mem_insert_of_mem _ rfl⟩, ⟨mu10, Set.mem_insert _ _⟩]
  have hup := mpcValue_le_of_mem (L := fun _ _ ↦ (0 : ℝ)) (M := wcp0) hLM.continuous_stage
    hLM.continuous_terminal (tube_mem_feasible x ν10)
  rw [mpcObjective_apply, Finset.sum_const_zero, zero_add, tube2_last] at hup
  have hμ0_eq : ((σ x).2 0).1 = mu11 := by
    rcases Set.mem_insert_iff.1 ((σ x).2 0).2 with h0 | h1
    · rcases Set.mem_insert_iff.1 ((σ x).2 1).2 with h1' | h1' <;> rw [h0, h1'] at hm_le <;>
        [exact absurd (hm_le.trans hup) (not_le_of_gt (hlt false));
         exact absurd (hm_le.trans hup) (not_le_of_gt (hlt true))]
    · exact h1
  rw [mpcFeedbackLaw_apply, mpcFirstPolicy_apply]; exact congrArg (· x) hμ0_eq

/-- There exist a compact 1D control system with globally Lipschitz dynamics, a compact uniformly
Lipschitz ancillary family, a non-singleton disturbance ambiguity set, and proper admissible stage
and terminal costs such that the resulting receding-horizon MPC feedback law fails to be robustly
stable with respect to the optimal target set. -/
theorem not_isRobustlyStable_nonSingleton :
    ∃ (X U W : EuclideanDomain 1) (K_f : ℝ≥0) (f : ↥X → ↥U → ↥W → ↥X)
      (hf : LipschitzWith K_f
        (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
      (ℱ : AncillaryFamily X U) (Ω : AmbiguitySet ↥W)
      (L : AmbiguitySet ↥X → LipPolicy X U → ℝ) (M : AmbiguitySet ↥X → ℝ)
      (hLM : IsProperStageTerminalCost ℱ L M),
      IsAdmissibleTerminalCost f hf ℱ Ω L M ∧ (Ω : Set (ProbSpace ↥W)).Nontrivial ∧
      let hV := hLM.continuous_mpcValue hf Ω (1 + 1)
      let μMPC := mpcFeedbackLaw hf ℱ Ω 1 hLM.continuous_stage hLM.continuous_terminal hV
      let hμ := measurable_mpcFeedbackLaw hf ℱ Ω 1 hLM.continuous_stage hLM.continuous_terminal hV
      ¬ IsRobustlyStable f hf Ω μMPC hμ (mpcArgminSetState f hf ℱ Ω (1 + 1) L M) := by
  let L : AmbiguitySet ↥dom01 → LipPolicy dom01 dom01 → ℝ := fun _ _ ↦ 0
  let M : AmbiguitySet ↥dom01 → ℝ := wcp0
  have hLM : IsProperStageTerminalCost fam1 L M := ⟨fun _ _ ↦ isProperAmbiguityMeasure_zero dom01,
    isProperAmbiguityMeasure_worstCasePerformance hx0_lip, continuous_const⟩
  have hterm : IsAdmissibleTerminalCost f1 f1_lip fam1 omOmega L M := by
    refine ⟨fun _ _ _ ↦ le_rfl, fun P ↦ worstCasePerformance_nonneg c0_cont
      (fun x ↦ (mem01 x).1) P, fun P ↦ ⟨mu10, Set.mem_insert _ _, ?_⟩⟩
    obtain ⟨q, hq, hq_eq⟩ := exists_mem_worstCasePerformance_eq c0_cont
      (ambiguityTransition f1 f1_lip omOmega P mu10)
    obtain ⟨p, hp, ω, hω, rfl⟩ := (mem_ambiguityTransition_iff _ _ _ _ _ _).1 hq
    dsimp only [L, M, wcp0]
    rw [← hq_eq, zero_add, integral_transitionPhi f1 f1_lip p mu10 ω c0_cont]
    have hle : ∀ {θ h0 h1}, (θ = 3 / 4 ∨ θ = 1 / 4) → ∫ x : ↥dom01, ∫ w, (f1 x (mu10 x) w).1 0
        ∂((omComb θ h0 h1 : ProbabilityMeasure ↥dom11) : Measure ↥dom11)
        ∂((p : ProbabilityMeasure ↥dom01) : Measure ↥dom01) ≤ wcp0 P := fun hθ ↦ by
      simp_rw [integral_comb1 _ _ (f1_cont_w _ _)]
      refine (integral_mono (integrable_of_continuous_probSpace ((continuous_const.mul
        (f1_cont_x mu10 w1Neg)).add (continuous_const.mul (f1_cont_x mu10 w1Pos))) p)
        (integrable_of_continuous_probSpace c0_cont p) fun x ↦ ?_).trans
        (integral_le_worstCasePerformance c0_cont hp)
      have h1 := f1_polB_neg x false; have h2 := f1_polB_pos x false; simp only [polB] at h1 h2
      dsimp only [Pi.add_apply, Pi.mul_apply, c0]
      have h0 := g0_comb_le hθ (mem01 x); rw [← h1, ← h2] at h0; linarith
    simp only [omOmega, NonemptyCompacts.coe_sup, coe_singletonAmbiguity, Set.mem_union,
      Set.mem_singleton_iff] at hω
    rcases hω with rfl | rfl <;> [exact hle (Or.inl rfl); exact hle (Or.inr rfl)]
  let hV := hLM.continuous_mpcValue f1_lip omOmega (1 + 1)
  let μMPC := mpcFeedbackLaw f1_lip fam1 omOmega 1 hLM.continuous_stage hLM.continuous_terminal hV
  let hμ :=
    measurable_mpcFeedbackLaw f1_lip fam1 omOmega 1 hLM.continuous_stage hLM.continuous_terminal hV
  let Ystar := mpcArgminSetState f1 f1_lip fam1 omOmega (1 + 1) L M
  have hYstar : Ystar = {p0} := by
    have hV0 : mpcValue f1 f1_lip fam1 omOmega (1 + 1) L M p0 = 0 := by
      refine le_antisymm ((mpcValue_le_of_mem (L := L) (M := M) hLM.continuous_stage
        hLM.continuous_terminal
        (tube_mem_feasible p0 fun _ ↦ ⟨mu10, Set.mem_insert _ _⟩)).trans_eq ?_)
        (mpcValue_nonneg f1_lip fam1 omOmega (1 + 1) hterm _)
      have htr0 := ambiguityTransition_dirac_of_const f1 f1_lip omOmega (by simp [omOmega] :
        omA ∈ (omOmega : Set (ProbSpace ↥dom11))) p0 p0 mu10 fun w ↦ by
        ext i; rw [Fin.eq_zero i]; change f1Raw 0 0 (w.1 0) = 0
        simp only [f1Raw, gU, blend, gB_eval_at_pts.2.2]; ring
      rw [mpcObjective_apply]; dsimp only [L]
      simp only [Finset.sum_const_zero, zero_add, tube2_last, htr0]
      simp [M, wcp0, worstCasePerformance_def]
    have hV_lb : ∀ y : ↥dom01, (1 / 16 : ℝ) * (97 / 100) ^ 2 * y.1 0 ≤
        mpcValue f1 f1_lip fam1 omOmega (1 + 1) L M y := fun y ↦ by
      have : Nonempty ↥fam1.carrier := fam1.nonempty.to_subtype
      rw [mpcValue_eq_iInf_forwardAmbiguityTube f1_lip fam1 omOmega (1 + 1) hLM.continuous_stage
        hLM.continuous_terminal (fun _ _ {_ _} _ ↦ le_rfl)
        fun {_ _} hPQ ↦ hLM.proper_terminal.mono hPQ]
      refine le_ciInf fun μ ↦ ?_; rw [mpcObjective_apply]; dsimp only [L]
      simp only [Finset.sum_const_zero, zero_add, tube2_last]
      refine le_trans ?_ (integral_le_worstCasePerformance c0_cont ((mem_ambiguityTransition_iff
        _ _ _ _ _ _).2 ⟨_, (mem_ambiguityTransition_iff _ _ _ _ _ _).2
          ⟨diracProb y, rfl, omA, by simp [omOmega], rfl⟩, omA, by simp [omOmega], rfl⟩))
      have hsl : ∀ (x : ↥dom01) (ν : LipPolicy dom01 dom01), (1 / 4 : ℝ) * (97 / 100) * x.1 0 ≤
          ∫ w, (f1 x (ν x) w).1 0 ∂((omA : ProbabilityMeasure ↥dom11) : Measure ↥dom11) :=
        fun x ν ↦ by
          rw [omA, integral_comb1 _ _ (f1_cont_w x _), f1_w_neg, f1_w_pos]
          have := (gU_bounds false (mem01 x) (mem01 (ν x))).1
          have := (gU_bounds true (mem01 x) (mem01 (ν x))).1
          rcases gU_ge (mem01 x) (mem01 (ν x)) with hge | hge <;> linarith
      rw [integral_transitionPhi f1 f1_lip _ _ _ c0_cont]
      have h1 := integral_mono (integrable_of_continuous_probSpace (c0_cont.const_mul _)
        (transitionPhi f1 f1_lip (diracProb y) (μ 0).1 omA)) (integrable_of_continuous_probSpace (by
          simp_rw [omA, integral_comb1 _ _ (f1_cont_w _ _)]
          exact (continuous_const.mul (f1_cont_x (μ 1).1 w1Neg)).add
            (continuous_const.mul (f1_cont_x (μ 1).1 w1Pos))) _) (fun x ↦ hsl x (μ 1).1)
      rw [integral_const_mul, integral_transitionPhi f1 f1_lip _ _ _ c0_cont, integral_diracProb]
        at h1
      linarith [mul_le_mul_of_nonneg_left (hsl y (μ 0).1)
        (by norm_num : 0 ≤ (1 / 4 : ℝ) * (97 / 100))]
    have hmin0 : mpcMinValue f1 f1_lip fam1 omOmega (1 + 1) L M = 0 := le_antisymm
      (hV0 ▸ mpcMinValue_le f1_lip fam1 omOmega (1 + 1) hV _) (by
        rw [mpcMinValue_def]; exact le_ciInf (mpcValue_nonneg f1_lip fam1 omOmega (1 + 1) hterm))
    ext y; simp only [Ystar, mem_mpcArgminSetState_iff, Set.mem_singleton_iff, hmin0]
    refine ⟨fun hy ↦ ?_, fun hy ↦ hy ▸ hV0⟩
    have hy_le := hV_lb y; rw [hy] at hy_le
    ext i; rw [Fin.eq_zero i]; exact le_antisymm (by linarith) (mem01 y).1
  have hne_om : omA ≠ omB := fun heq ↦ by
    have hc : Continuous (fun w : ↥dom11 ↦ w.1 0) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp continuous_subtype_val
    have h1 := congrArg (fun ω : ProbSpace ↥dom11 ↦
      ∫ w, w.1 0 ∂((ω : ProbabilityMeasure ↥dom11) : Measure ↥dom11)) heq
    rw [omA, omB, integral_comb1 _ _ hc, integral_comb1 _ _ hc] at h1
    simp [w1Neg, w1Pos] at h1; norm_num at h1
  refine ⟨dom01, dom01, dom11, 2003, f1, f1_lip, fam1, omOmega, L, M, hLM, hterm,
    ⟨omA, by simp [omOmega], omB, by simp [omOmega], hne_om⟩, fun hstab ↦ ?_⟩
  obtain ⟨δ, hδ_pos, hδ_spec⟩ := hstab (1 / 2) (by norm_num)
  have htend : Tendsto (bVal false) atTop (𝓝 0) := by
    convert (tendsto_const_nhds (x := (76 / 100 : ℝ))).mul (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num) (by norm_num : (8 / 9 : ℝ) < 1)) using 1
    · ext; simp [bVal, latC]
    · norm_num
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 (htend.eventually (Metric.ball_mem_nhds 0 hδ_pos))
  let n : ℕ := max N0 1
  let y₀ : ↥dom01 := pt01 (bVal false n) (by linarith [(bVal_bounds false n).1, latC_pos n])
    (by linarith [(bVal_bounds false n).2, latC_le_one n])
  have hy₀_mem : y₀ ∈ targetNeighborhood Ystar δ := by
    rw [mem_targetNeighborhood_iff, hYstar, Metric.infDist_singleton, dist_euclid1]
    simpa [y₀, Real.dist_eq, abs_of_pos (by linarith [(bVal_bounds false n).1, latC_pos n] :
      0 < bVal false n)] using hN0 n (le_max_left _ _)
  have hωA_w : ((omA : ProbabilityMeasure ↥dom11) : Measure ↥dom11) {w1Neg, w1Pos} = 1 := by
    simp only [omA, toMeasure_convexCombProb, add_apply, smul_apply, smul_eq_mul,
      toMeasure_diracProb, Measure.dirac_apply' _ (Set.toFinite _).measurableSet,
      Set.mem_insert_iff, Set.mem_singleton_iff, true_or, or_true, Set.indicator_of_mem,
      Pi.one_apply, mul_one]; rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  let ω_seq : ℕ → ProbSpace ↥dom11 := fun _ ↦ omA
  let E : Set (ℕ → ↥dom11) := {w | ∀ k < n, w k ∈ ({w1Neg, w1Pos} : Set ↥dom11)}
  have hEc0 : pathMeasure ω_seq Eᶜ = 0 := by
    have hEc : Eᶜ = ⋃ k : Fin n,
        (fun w : ℕ → ↥dom11 ↦ w k.1) ⁻¹' ({w1Neg, w1Pos} : Set ↥dom11)ᶜ := by
      ext w; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage,
        Set.mem_insert_iff, Set.mem_singleton_iff, not_forall, not_or, E, Fin.exists_iff]
    rw [hEc]; refine measure_iUnion_null fun k ↦ ?_
    rw [← Measure.map_apply (measurable_pi_apply k.1) (Set.toFinite _).measurableSet.compl,
      pathMeasure_def, Measure.infinitePi_map_eval]
    exact (prob_compl_eq_zero_iff (Set.toFinite _).measurableSet).2 hωA_w
  have horbE : ∀ w ∈ E, ∀ m ≤ n, ∃ s : Bool, (closedLoopState f1 μMPC y₀ m w).1 0 =
      bVal s (n - m) := fun w hw m hm ↦ by
    induction m with
    | zero => rw [closedLoopState_zero]; exact ⟨false, rfl⟩
    | succ m ih =>
      have ⟨hnm0, hnm⟩ : n - m ≠ 0 ∧ n - m - 1 = n - (m + 1) := by omega
      obtain ⟨s, hs⟩ := ih (Nat.le_of_succ_le hm); let xk := closedLoopState f1 μMPC y₀ m w
      have hμx : μMPC xk = u11 := mpcFeedback_at_bVal hLM s (n - m) (by omega) xk hs
      obtain ⟨b, hb⟩ : ∃ b : Bool, w m = if b then w1Pos else w1Neg := by
        rcases hw m (by omega) with h | h <;>
          [exact ⟨false, h⟩; exact ⟨true, Set.mem_singleton_iff.1 h⟩]
      refine ⟨b, ?_⟩; rw [closedLoopState_succ]
      change (f1 xk (μMPC xk) (w m)).1 0 = bVal b (n - (m + 1)); rw [hb, hμx]
      have hf1p : (f1 xk (polB true xk) (if b then w1Pos else w1Neg)).1 0 =
          gB true b (xk.1 0) := by
        cases b <;> [exact f1_polB_neg xk true; exact f1_polB_pos xk true]
      change (f1 xk (polB true xk) (if b then w1Pos else w1Neg)).1 0 = _
      rw [hf1p, hs, (gB_eval_at_pts.1 b s (n - m)).2]; simp [bPrev, hnm0, hnm]
  have hsubE : (closedLoopState f1 μMPC y₀ n) ⁻¹' targetNeighborhood Ystar (1 / 2) ⊆ Eᶜ := by
    intro w hmem hwE; obtain ⟨s, hs⟩ := Nat.sub_self n ▸ horbE w hwE n le_rfl
    rw [Set.mem_preimage, mem_targetNeighborhood_iff, hYstar, Metric.infDist_singleton,
      dist_euclid1] at hmem
    change |(closedLoopState f1 μMPC y₀ n w).1 0 - 0| < 1 / 2 at hmem
    rw [hs] at hmem; cases s <;> simp [bVal, latC] at hmem <;> norm_num at hmem
  have hnb0 : ((measurableProbOrbit f1 f1_cont (diracProb y₀) μMPC hμ ω_seq n :
      ProbabilityMeasure ↥dom01) : Measure ↥dom01).real (targetNeighborhood Ystar (1 / 2)) = 0 := by
    rw [measureReal_def, ← map_closedLoopState_eq_measurableProbOrbit f1_cont hμ y₀ ω_seq n,
      Measure.map_apply (measurable_closedLoopState f1_cont hμ y₀ n)
        (measurableSet_targetNeighborhood _ _), measure_mono_null hsubE hEc0, ENNReal.toReal_zero]
  linarith [hδ_spec y₀ hy₀_mem ω_seq (fun _ ↦ by simp [omOmega, ω_seq]) n]
end NonSingletonCounterexample

section SingletonAsymptoticCounterexample
private def f2 (x : ↥dom01) (_ _ : ↥dom0) : ↥dom01 :=
  pt01 (x.1 0 / 2) (by linarith [(mem01 x).1]) (by linarith [(mem01 x).2])
private lemma f2_lip : LipschitzWith 1 (fun z : WithLp 1 (↥dom01 × WithLp 1 (↥dom0 × ↥dom0)) ↦
    f2 z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2) := by
  rw [lipschitzWith_triple_iff]; intro x x' u u' w w'
  rw [NNReal.coe_one, one_mul, dist_euclid1, dist_euclid1 x x']; change |x.1 0 / 2 - x'.1 0 / 2| ≤ _
  rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith [abs_nonneg (x.1 0 - x'.1 0), dist_nonneg (x := u) (y := u'),
    dist_nonneg (x := w) (y := w')]
private lemma f2_cont : Continuous (fun z : ↥dom01 × ↥dom0 × ↥dom0 ↦ f2 z.1 z.2.1 z.2.2) :=
  continuous_of_lipschitzWith_triple f2_lip
private def u20 : ↥dom0 := ⟨0, fun _ ↦ ⟨le_rfl, le_rfl⟩⟩
private def mu20 : LipPolicy dom01 dom0 := constPolicy dom01 u20
private def fam2 : AncillaryFamily dom01 dom0 := sobolev1DFamily zero_lt_one dom0 {mu20}
  ⟨mu20, rfl⟩ isCompact_singleton 0 fun _ hν ↦ by
    rw [Set.mem_singleton_iff.1 hν]; exact LipschitzWith.const _
private def om2 : ProbSpace ↥dom0 := diracProb u20

/-- There exist a compact 1D contraction system, a singleton disturbance ambiguity set, and proper
admissible stage and terminal costs whose stage cost is positive definite with respect to the
optimal target set $Y^\star = \{0\}$, yet exact target-set asymptotic stability fails because the
closed-loop trajectory starting at $y_0 = 1$ equals $\delta_{2^{-k}}$ and never hits $0$ in finite
time. -/
theorem not_isRobustlyAsymptoticallyStable_singleton :
    ∃ (X U W : EuclideanDomain 1) (K_f : ℝ≥0) (f : ↥X → ↥U → ↥W → ↥X)
      (hf : LipschitzWith K_f
        (fun z : WithLp 1 (↥X × WithLp 1 (↥U × ↥W)) ↦ f z.ofLp.1 z.ofLp.2.ofLp.1 z.ofLp.2.ofLp.2))
      (ℱ : AncillaryFamily X U) (ω : ProbSpace ↥W)
      (L : AmbiguitySet ↥X → LipPolicy X U → ℝ) (M : AmbiguitySet ↥X → ℝ)
      (hLM : IsProperStageTerminalCost ℱ L M),
      IsAdmissibleTerminalCost f hf ℱ (singletonAmbiguity ω) L M ∧
      let Ω := singletonAmbiguity ω
      let hV := hLM.continuous_mpcValue hf Ω (0 + 1)
      let μMPC := mpcFeedbackLaw hf ℱ Ω 0 hLM.continuous_stage hLM.continuous_terminal hV
      let hμ := measurable_mpcFeedbackLaw hf ℱ Ω 0 hLM.continuous_stage hLM.continuous_terminal hV
      let Ystar := mpcArgminSetState f hf ℱ Ω (0 + 1) L M
      IsPositiveDefiniteStageCost ℱ L Ystar ∧
      ¬ IsRobustlyAsymptoticallyStable f hf Ω μMPC hμ Ystar := by
  let L : AmbiguitySet ↥dom01 → LipPolicy dom01 dom0 → ℝ := fun P _ ↦ wcp0 P
  let M : AmbiguitySet ↥dom01 → ℝ := worstCasePerformance (fun x : ↥dom01 ↦ 2 * c0 x)
  have h2x0_lip : LipschitzWith 2 (fun x : ↥dom01 ↦ 2 * c0 x) :=
    LipschitzWith.of_dist_le_mul fun a b ↦ by rw [NNReal.coe_ofNat, Real.dist_eq, dist_euclid1,
      ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hLM : IsProperStageTerminalCost fam2 L M :=
    ⟨fun _ _ ↦ isProperAmbiguityMeasure_worstCasePerformance hx0_lip,
      isProperAmbiguityMeasure_worstCasePerformance h2x0_lip,
      (isProperAmbiguityMeasure_worstCasePerformance hx0_lip).continuous.comp continuous_fst⟩
  have hterm : IsAdmissibleTerminalCost f2 f2_lip fam2 (singletonAmbiguity om2) L M := by
    refine ⟨fun P _ _ ↦ worstCasePerformance_nonneg c0_cont (fun x ↦ (mem01 x).1) P,
      fun P ↦ worstCasePerformance_nonneg h2x0_lip.continuous (fun x ↦ by linarith [(mem01 x).1]) P,
      fun P ↦ ⟨mu20, rfl, ?_⟩⟩
    obtain ⟨q, hq, hq_eq⟩ := exists_mem_worstCasePerformance_eq h2x0_lip.continuous
      (ambiguityTransition f2 f2_lip (singletonAmbiguity om2) P mu20)
    obtain ⟨p, hp, ω', _, rfl⟩ := (mem_ambiguityTransition_iff _ _ _ _ _ _).1 hq
    dsimp only [L, M]; rw [← hq_eq, integral_transitionPhi f2 f2_lip p mu20 ω' h2x0_lip.continuous]
    simp_rw [fun x : ↥dom01 ↦ show (fun w : ↥dom0 ↦ 2 * (f2 x (mu20 x) w).1 0) = fun _ ↦ x.1 0
      from funext fun _ ↦ by change 2 * (x.1 0 / 2) = _; ring, integral_const, probReal_univ,
      one_smul]
    rw [worstCasePerformance_smul_pos (by norm_num : (0 : ℝ) < 2) _ c0_cont P]
    linarith [integral_le_worstCasePerformance c0_cont hp]
  let Ω := singletonAmbiguity om2; let hV := hLM.continuous_mpcValue f2_lip Ω (0 + 1)
  let μMPC := mpcFeedbackLaw f2_lip fam2 Ω 0 hLM.continuous_stage hLM.continuous_terminal hV
  let hμ :=
    measurable_mpcFeedbackLaw f2_lip fam2 Ω 0 hLM.continuous_stage hLM.continuous_terminal hV
  let Ystar := mpcArgminSetState f2 f2_lip fam2 Ω (0 + 1) L M
  have hV_eq : ∀ y : ↥dom01, mpcValue f2 f2_lip fam2 Ω (0 + 1) L M y = 2 * y.1 0 := fun y ↦ by
    let μSeq : Fin (0 + 1) → ↥fam2.carrier := fun _ ↦ ⟨mu20, rfl⟩
    have : Nonempty (Fin (0 + 1) → ↥fam2.carrier) := ⟨μSeq⟩
    have hu : ∀ ν : Fin (0 + 1) → ↥fam2.carrier, ν = μSeq := fun ν ↦
      funext fun i ↦ Subtype.ext (Set.mem_singleton_iff.1 (ν i).2)
    rw [mpcValue_eq_iInf_forwardAmbiguityTube f2_lip fam2 Ω (0 + 1) hLM.continuous_stage
      hLM.continuous_terminal (fun μ hμ {_ _} h ↦ (hLM.proper_stage μ hμ).mono h) (fun {_ _} h ↦
        hLM.proper_terminal.mono h) y, le_antisymm (ciInf_le ⟨_, by rintro _ ⟨ν, rfl⟩; rw [hu ν]⟩
        μSeq) (le_ciInf fun ν ↦ by rw [hu ν]), mpcObjective_apply, Fin.sum_univ_one,
      Fin.castSucc_zero, forwardAmbiguityTube_zero, show (Fin.last (0 + 1) : Fin 2) =
        (0 : Fin 1).succ from rfl, forwardAmbiguityTube_succ, Fin.castSucc_zero,
      forwardAmbiguityTube_zero, ambiguityTransition_dirac_of_const f2 f2_lip Ω
        (Set.mem_singleton om2) y (f2 y (mu20 y) u20) mu20 (fun _ ↦ rfl)]
    simp [L, M, wcp0, worstCasePerformance_def, f2]; ring
  have hYstar : Ystar = {p0} := by
    have hmin0 : mpcMinValue f2 f2_lip fam2 Ω (0 + 1) L M = 0 := le_antisymm
      ((by rw [hV_eq]; simp : mpcValue f2 f2_lip fam2 Ω (0 + 1) L M p0 = 0) ▸
        mpcMinValue_le f2_lip fam2 Ω (0 + 1) hV _) (by
        rw [mpcMinValue_def]; exact le_ciInf (mpcValue_nonneg f2_lip fam2 Ω (0 + 1) hterm))
    ext y; simp only [Ystar, mem_mpcArgminSetState_iff, hmin0, hV_eq, Set.mem_singleton_iff]
    exact ⟨fun hy ↦ Subtype.ext (PiLp.ext fun i ↦ by rw [Fin.eq_zero i]; linarith [(mem01 y).1]),
      fun hy ↦ by rw [hy]; simp⟩
  have hpos : IsPositiveDefiniteStageCost fam2 L Ystar := fun P ⟨p, hp, hlt⟩ μ _ ↦ by
    refine lt_of_lt_of_le (lt_of_le_of_ne (integral_nonneg fun x ↦ (mem01 x).1) fun heq ↦ ?_)
      (integral_le_worstCasePerformance c0_cont hp)
    have hae := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun x ↦ (mem01 x).1)
      (integrable_of_continuous_probSpace c0_cont p)).1 heq.symm
    have hsub : Ystarᶜ ⊆ {x : ↥dom01 | ¬ c0 x = (0 : ↥dom01 → ℝ) x} := fun x hx h0 ↦ hx
      (by rw [hYstar, Set.mem_singleton_iff]; ext i; rw [Fin.eq_zero i]; exact h0)
    have h1 := (prob_compl_eq_zero_iff (hYstar ▸ measurableSet_singleton p0 :
      MeasurableSet Ystar)).1 (measure_mono_null hsub (ae_iff.1 hae))
    rw [measureReal_def, h1, ENNReal.toReal_one] at hlt; linarith
  refine ⟨dom01, dom0, dom0, 1, f2, f2_lip, fam2, om2, L, M, hLM, hterm, hpos, fun hstab ↦ ?_⟩
  let y₀ : ↥dom01 := pt01 1 zero_le_one le_rfl
  let ptHalf : ℕ → ↥dom01 := fun k ↦ pt01 (1 / 2 ^ k) (by positivity)
    (div_le_one_of_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) (by positivity))
  have horb : ∀ k : ℕ, measurableProbOrbit f2 f2_cont (diracProb y₀) μMPC hμ (fun _ ↦ om2) k =
      diracProb (ptHalf k) := fun k ↦ by
    induction k with
    | zero => simp [measurableProbOrbit_zero, y₀, ptHalf]
    | succ k ih =>
      rw [measurableProbOrbit_succ, ih]
      refine TauCeti.WassersteinSpace.ext <| ProbabilityMeasure.toMeasure_injective ?_
      rw [toMeasure_measurableTransitionPhi, om2, toMeasure_diracProb, toMeasure_diracProb,
        Measure.dirac_prod_dirac, Measure.map_dirac' (measurable_uncurry_f_prod f2_cont hμ),
        toMeasure_diracProb]
      congr 1; ext i; rw [Fin.eq_zero i]; change (1 / 2 ^ k) / 2 = 1 / 2 ^ (k + 1)
      rw [pow_succ]; ring
  have htend' : Tendsto (fun k ↦ ((measurableProbOrbit f2 f2_cont (diracProb y₀) μMPC hμ
      (fun _ ↦ om2) k : ProbabilityMeasure ↥dom01) : Measure ↥dom01).real Ystar) atTop (𝓝 1) :=
    hstab.2 y₀ (fun _ ↦ om2) (fun _ ↦ rfl)
  have hreal0 : ∀ k, ((measurableProbOrbit f2 f2_cont (diracProb y₀) μMPC hμ (fun _ ↦ om2) k :
      ProbabilityMeasure ↥dom01) : Measure ↥dom01).real Ystar = 0 := fun k ↦ by
    rw [horb k, measureReal_def, toMeasure_diracProb,
      Measure.dirac_apply' _ (hYstar ▸ measurableSet_singleton p0)]
    have hnotin : ptHalf k ∉ Ystar := fun h ↦ by
      rw [hYstar, Set.mem_singleton_iff] at h
      exact absurd (congrArg c0 h) (by simp only [ptHalf]; positivity)
    simp only [Set.indicator_of_notMem hnotin, ENNReal.toReal_zero]
  simp_rw [hreal0] at htend'
  exact absurd (tendsto_nhds_unique htend' tendsto_const_nhds) (by norm_num)
end SingletonAsymptoticCounterexample
end Papers.arxiv_2206_09085
end
