module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingming Zhu, Jiawen Zhang,
   "Characterisations for uniform amenability", arXiv:2208.04755,
   https://arxiv.org/abs/2208.04755. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2208_04755.Defs

/-!
# General Characterisations of Uniform Amenability

This module formalizes the general characterisations of uniform amenability and their quantitative
bounds from Section 3 of Jingming Zhu and Jiawen Zhang, *"Characterisations for uniform
amenability"*, `arXiv:2208.04755` (CC0 1.0):

- **Uniform $\ell^1$-norm and support-cardinality Hulanicki–Reiter predicates**:
  `HasUniformL1HulanickiReiter` and `HasUniformSupportCardHulanickiReiter`.
- **Existence of level cuts in $\ell^2(X)_{1,+}$**: `exists_min_cut_norm_eq`, producing a
  nonnegative truncation threshold $c \ge 0$ with $\|\min(f, c)\|_2 = \varepsilon$ for any
  $\varepsilon \in [0, 1]$.
- **Quantitative reductions**: `exists_support_ncard_le_of_l1_le` (converting a uniform
  $\ell^1$-bound $M$ and variation $\varepsilon$ into variation $2\varepsilon$ and support
  cardinality at most $4 M^2 (1 + \varepsilon)^2 / \varepsilon^2$) and
  `exists_support_ball_of_support_ncard_le` (converting support cardinality at most $N'$ into
  support inside the word-metric ball of radius $4 (N' + 2) N'$ without increasing variation).
- **Equivalence in the general case**: the implications $(1) \Rightarrow (2) \Rightarrow (3)$ and,
  under a uniform bound on generating-set cardinalities, $(3) \Rightarrow (1)$ and the full
  three-way equivalence `uniformAmenability_general_tfae`.

## Main declarations

- `HasUniformL1HulanickiReiter`, `HasUniformSupportCardHulanickiReiter`.
- `exists_min_cut_norm_eq`.
- `exists_support_ncard_le_of_l1_le`, `exists_support_ball_of_support_ncard_le`.
- `HasUniformL1HulanickiReiter.hasUniformSupportCardHulanickiReiter`,
  `HasUniformSupportCardHulanickiReiter.isUniformlyAmenableFamily`,
  `IsUniformlyAmenableFamily.hasUniformL1HulanickiReiter_of_bdd_ncard`,
  `uniformAmenability_general_tfae`.

## Source correspondence

Corresponds to `characterisations_for_uniform_amenability_rev.tex`
(`arXiv:2208.04755`, lines 330–438):
-  — `HasUniformL1HulanickiReiter`,
  `HasUniformSupportCardHulanickiReiter`,
  `HasUniformL1HulanickiReiter.hasUniformSupportCardHulanickiReiter`,
  `HasUniformSupportCardHulanickiReiter.isUniformlyAmenableFamily`,
  `IsUniformlyAmenableFamily.hasUniformL1HulanickiReiter_of_bdd_ncard`,
  `uniformAmenability_general_tfae`.
-  — `exists_min_cut_norm_eq`.
-  — `exists_support_ncard_le_of_l1_le`,
  `exists_support_ball_of_support_ncard_le`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped ENNReal Pointwise

namespace Papers.arxiv_2208_04755

open Group

/-! ### 1. Named family predicates for uniform Hulanicki–Reiter conditions -/

section Predicates

/-- Uniform $\ell^1$-bounded Hulanicki–Reiter condition for an indexed family of groups
$\{(G_i, S_i)\}_{i \in I}$: for every $\varepsilon > 0$ there exist $M > 0$ and unit nonnegative
vectors $f_i \in \ell^2(G_i)_{1,+} \cap \ell^1(G_i)$ satisfying
$\|f_i - s \cdot f_i\|_2 \le \varepsilon$ for all $s \in S_i$ and $\|f_i\|_1 \le M$. -/
def HasUniformL1HulanickiReiter {I : Type*} {G : I → Type*} [∀ i, Group (G i)]
    (S : ∀ i, Set (G i)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧ ∃ f : ∀ i, lp (fun _ : G i ↦ ℂ) 2, ∀ i : I,
    f i ∈ lpUnitNonneg (G i) 2 ∧
    (∀ s ∈ S i, ‖f i - rightTranslateLp 2 s (f i)‖ ≤ ε) ∧
    ∃ h₁ : Memℓp (f i : G i → ℂ) 1, ‖toLp (f i : G i → ℂ) h₁‖ ≤ M

lemma hasUniformL1HulanickiReiter_def {I : Type*} {G : I → Type*} [∀ i, Group (G i)]
    (S : ∀ i, Set (G i)) :
    HasUniformL1HulanickiReiter S =
      (∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧ ∃ f : ∀ i, lp (fun _ : G i ↦ ℂ) 2, ∀ i : I,
        f i ∈ lpUnitNonneg (G i) 2 ∧
        (∀ s ∈ S i, ‖f i - rightTranslateLp 2 s (f i)‖ ≤ ε) ∧
        ∃ h₁ : Memℓp (f i : G i → ℂ) 1, ‖toLp (f i : G i → ℂ) h₁‖ ≤ M) := rfl

lemma hasUniformL1HulanickiReiter_iff {I : Type*} {G : I → Type*} [∀ i, Group (G i)]
    {S : ∀ i, Set (G i)} :
    HasUniformL1HulanickiReiter S ↔
      ∀ ε : ℝ, 0 < ε → ∃ M : ℝ, 0 < M ∧ ∃ f : ∀ i, lp (fun _ : G i ↦ ℂ) 2, ∀ i : I,
        f i ∈ lpUnitNonneg (G i) 2 ∧
        (∀ s ∈ S i, ‖f i - rightTranslateLp 2 s (f i)‖ ≤ ε) ∧
        ∃ h₁ : Memℓp (f i : G i → ℂ) 1, ‖toLp (f i : G i → ℂ) h₁‖ ≤ M := Iff.rfl

/-- Uniform support-cardinality Hulanicki–Reiter condition for an indexed family of groups
$\{(G_i, S_i)\}_{i \in I}$: for every $\varepsilon > 0$ there exist $N > 0$ and finitely supported
unit nonnegative vectors $f_i \in \ell^2(G_i)_{1,+}$ satisfying
$\|f_i - s \cdot f_i\|_2 \le \varepsilon$ for all $s \in S_i$ and
$\sharp \mathrm{supp}(f_i) \le N$. -/
def HasUniformSupportCardHulanickiReiter {I : Type*} {G : I → Type*} [∀ i, Group (G i)]
    (S : ∀ i, Set (G i)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℝ, 0 < N ∧ ∃ f : ∀ i, lp (fun _ : G i ↦ ℂ) 2, ∀ i : I,
    f i ∈ lpUnitNonneg (G i) 2 ∧
    (∀ s ∈ S i, ‖f i - rightTranslateLp 2 s (f i)‖ ≤ ε) ∧
    (Function.support (f i : G i → ℂ)).Finite ∧
    ((Function.support (f i : G i → ℂ)).ncard : ℝ) ≤ N

lemma hasUniformSupportCardHulanickiReiter_def {I : Type*} {G : I → Type*} [∀ i, Group (G i)]
    (S : ∀ i, Set (G i)) :
    HasUniformSupportCardHulanickiReiter S =
      (∀ ε : ℝ, 0 < ε → ∃ N : ℝ, 0 < N ∧ ∃ f : ∀ i, lp (fun _ : G i ↦ ℂ) 2, ∀ i : I,
        f i ∈ lpUnitNonneg (G i) 2 ∧
        (∀ s ∈ S i, ‖f i - rightTranslateLp 2 s (f i)‖ ≤ ε) ∧
        (Function.support (f i : G i → ℂ)).Finite ∧
        ((Function.support (f i : G i → ℂ)).ncard : ℝ) ≤ N) := rfl

lemma hasUniformSupportCardHulanickiReiter_iff {I : Type*} {G : I → Type*} [∀ i, Group (G i)]
    {S : ∀ i, Set (G i)} :
    HasUniformSupportCardHulanickiReiter S ↔
      ∀ ε : ℝ, 0 < ε → ∃ N : ℝ, 0 < N ∧ ∃ f : ∀ i, lp (fun _ : G i ↦ ℂ) 2, ∀ i : I,
        f i ∈ lpUnitNonneg (G i) 2 ∧
        (∀ s ∈ S i, ‖f i - rightTranslateLp 2 s (f i)‖ ≤ ε) ∧
        (Function.support (f i : G i → ℂ)).Finite ∧
        ((Function.support (f i : G i → ℂ)).ncard : ℝ) ≤ N := Iff.rfl

end Predicates

/-! ### 2. Level cuts in $\ell^2(X)_{1,+}$ -/

section LevelCut

private lemma memℓp_min_re_of_mem_unitNonneg {X : Type*} {f : lp (fun _ : X ↦ ℂ) 2}
    (hf : f ∈ lpUnitNonneg X 2) {c : ℝ} (hc : 0 ≤ c) : Memℓp (fun x ↦ min ((f x).re) c) 2 := by
  refine f.prop.mono' fun x ↦ ?_
  rw [Real.norm_of_nonneg (le_min (re_nonneg_of_mem_lpUnitNonneg hf x) hc),
    norm_apply_eq_re_of_mem_lpUnitNonneg hf x]
  exact min_le_left _ _

private lemma norm_sq_ofRealFun_two {X : Type*} {g : X → ℝ} (hg : Memℓp g 2) :
    ‖ofRealFun 2 g hg‖ ^ 2 = ∑' x : X, (g x) ^ 2 := by
  rw [norm_ofRealFun]
  have hrpow := lp.norm_rpow_eq_tsum (by simp : 0 < (2 : ℝ≥0∞).toReal) (toLp g hg)
  rw [ENNReal.toReal_ofNat, Real.rpow_two] at hrpow
  refine hrpow.trans (tsum_congr fun x ↦ ?_)
  rw [toLp_apply, Real.rpow_two, Real.norm_eq_abs, sq_abs]

private lemma abs_min_sq_sub_min_sq_le {a c₁ c₂ : ℝ} (ha : 0 ≤ a) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) :
    |(min a c₁) ^ 2 - (min a c₂) ^ 2| ≤ (2 * |c₁ - c₂|) * a := by
  have hdiff : |min a c₁ - min a c₂| ≤ |c₁ - c₂| := by
    rcases le_total a c₁ with hac₁ | hc₁a <;> rcases le_total a c₂ with hac₂ | hc₂a
    · simp only [min_eq_left hac₁, min_eq_left hac₂, sub_self, abs_zero]; exact abs_nonneg _
    · simp only [min_eq_left hac₁, min_eq_right hc₂a]
      rw [abs_of_nonneg (sub_nonneg.mpr hc₂a), abs_of_nonneg (sub_nonneg.mpr (hc₂a.trans hac₁))]
      linarith
    · simp only [min_eq_right hc₁a, min_eq_left hac₂]
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hc₁a),
        abs_sub_comm c₁ c₂, abs_of_nonneg (sub_nonneg.mpr (hc₁a.trans hac₂))]
      linarith
    · simp only [min_eq_right hc₁a, min_eq_right hc₂a, le_rfl]
  have hsum_nn : 0 ≤ min a c₁ + min a c₂ := add_nonneg (le_min ha hc₁) (le_min ha hc₂)
  have hsum_le : min a c₁ + min a c₂ ≤ 2 * a := by linarith [min_le_left a c₁, min_le_left a c₂]
  rw [sq_sub_sq (min a c₁) (min a c₂), abs_mul, abs_of_nonneg hsum_nn]
  exact (mul_le_mul hsum_le hdiff (abs_nonneg _) (by positivity)).trans_eq (by ring)

private lemma summable_re_of_mem_unitNonneg_of_memℓp_one {X : Type*} {f : lp (fun _ : X ↦ ℂ) 2}
    (hf : f ∈ lpUnitNonneg X 2) (h₁ : Memℓp (f : X → ℂ) 1) : Summable (fun x : X ↦ (f x).re) := by
  refine ((memℓp_gen_iff (by simp : 0 < (1 : ℝ≥0∞).toReal)).mp h₁).congr fun x ↦ ?_
  rw [ENNReal.toReal_one, Real.rpow_one, norm_apply_eq_re_of_mem_lpUnitNonneg hf x]

private lemma exists_min_cut_norm_eq_of_memℓp_one {X : Type*} {f : lp (fun _ : X ↦ ℂ) 2}
    (hf : f ∈ lpUnitNonneg X 2) (h₁ : Memℓp (f : X → ℂ) 1) {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    ∃ c : ℝ, 0 ≤ c ∧ ∃ hc : Memℓp (fun x ↦ min ((f x).re) c) 2,
      ‖ofRealFun 2 (fun x ↦ min ((f x).re) c) hc‖ = ε := by
  let φ : ℝ → ℝ := fun c ↦ ∑' x : X, (min ((f x).re) c) ^ 2
  have hsum_re := summable_re_of_mem_unitNonneg_of_memℓp_one hf h₁
  have hsum_sq : ∀ {c : ℝ}, 0 ≤ c → Summable (fun x : X ↦ (min ((f x).re) c) ^ 2) := fun hc ↦
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
      (fun x ↦ pow_le_pow_left₀ (le_min (re_nonneg_of_mem_lpUnitNonneg hf x) hc)
        (min_le_left _ _) 2)
      (hasSum_re_sq_of_mem_lpUnitNonneg hf).summable
  have hφ0 : φ 0 = 0 := by
    have h0 : (fun x : X ↦ (min ((f x).re) 0) ^ 2) = fun _ ↦ 0 := by
      ext x; simp [min_eq_right (re_nonneg_of_mem_lpUnitNonneg hf x)]
    change (∑' x : X, (min ((f x).re) 0) ^ 2) = 0; rw [h0, tsum_zero]
  have hφ1 : φ 1 = 1 := by
    have h1 : (fun x : X ↦ (min ((f x).re) 1) ^ 2) = fun x ↦ ((f x).re) ^ 2 := by
      ext x; rw [min_eq_left (re_le_one_of_mem_lpUnitNonneg (by simp) hf x)]
    change (∑' x : X, (min ((f x).re) 1) ^ 2) = 1; rw [h1, tsum_re_sq_of_mem_lpUnitNonneg hf]
  have hcont : ContinuousOn φ (Set.Icc (0 : ℝ) 1) := by
    rw [Metric.continuousOn_iff]; intro c₁ hc₁ δ hδ
    let L : ℝ := 2 * (∑' x : X, (f x).re) + 1
    have hre_nn : 0 ≤ ∑' x : X, (f x).re := tsum_nonneg fun x ↦ re_nonneg_of_mem_lpUnitNonneg hf x
    have hL_pos : 0 < L := by positivity
    refine ⟨δ / L, div_pos hδ hL_pos, fun c₂ hc₂ hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    have hdom := hsum_re.mul_left (2 * |c₂ - c₁|)
    have hterm : ∀ x : X,
        ‖(min ((f x).re) c₂) ^ 2 - (min ((f x).re) c₁) ^ 2‖ ≤ (2 * |c₂ - c₁|) * (f x).re :=
      fun x ↦ Real.norm_eq_abs _ ▸
        abs_min_sq_sub_min_sq_le (re_nonneg_of_mem_lpUnitNonneg hf x) hc₂.1 hc₁.1
    have hdiff_sum := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hdom
    have hle1 : |φ c₂ - φ c₁| ≤ (2 * |c₂ - c₁|) * ∑' x : X, (f x).re := by
      rw [← (hsum_sq hc₂.1).tsum_sub (hsum_sq hc₁.1), ← Real.norm_eq_abs]
      exact (norm_tsum_le_tsum_norm hdiff_sum).trans
        ((hdiff_sum.tsum_le_tsum hterm hdom).trans_eq tsum_mul_left)
    have hle2 : (2 * |c₂ - c₁|) * (∑' x : X, (f x).re) ≤ |c₂ - c₁| * L := by
      dsimp [L]; nlinarith [abs_nonneg (c₂ - c₁)]
    exact (hle1.trans hle2).trans_lt ((lt_div_iff₀ hL_pos).mp hdist)
  have htarget : ε ^ 2 ∈ Set.Icc (φ 0) (φ 1) := by
    rw [hφ0, hφ1]; exact ⟨sq_nonneg ε, by nlinarith [hε.1, hε.2]⟩
  obtain ⟨c, hcIcc, hφc⟩ := intermediate_value_Icc zero_le_one hcont htarget
  have hc_mem := memℓp_min_re_of_mem_unitNonneg hf hcIcc.1
  refine ⟨c, hcIcc.1, hc_mem, ?_⟩
  have hsq : ‖ofRealFun 2 (fun x ↦ min ((f x).re) c) hc_mem‖ ^ 2 = ε ^ 2 :=
    (norm_sq_ofRealFun_two hc_mem).trans hφc
  nlinarith [norm_nonneg (ofRealFun 2 (fun x ↦ min ((f x).re) c) hc_mem),
    sq_nonneg (‖ofRealFun 2 (fun x ↦ min ((f x).re) c) hc_mem‖ - ε), hε.1]

/-- Any finitely supported complex-valued function lies in $\ell^1$. -/
lemma memℓp_one_of_support_finite {X : Type*} (f : X → ℂ)
    (hfin : (Function.support f).Finite) : Memℓp f 1 := by
  rw [memℓp_gen_iff (by simp : 0 < (1 : ℝ≥0∞).toReal)]
  refine summable_of_ne_finset_zero (s := hfin.toFinset) fun x hx ↦ ?_
  have hx0 : f x = 0 := by by_contra hne; exact hx (hfin.mem_toFinset.mpr hne)
  simp [hx0]

/-- For any finitely supported unit nonnegative vector $f \in \ell^2(X)_{1,+}$ and any
$\varepsilon \in [0, 1]$, there exists $c \ge 0$ such that the coordinatewise level truncation
$x \mapsto \min(\mathrm{Re}(f(x)), c)$ lies in $\ell^2(X)$ with $\ell^2$-norm equal to
$\varepsilon$. -/
theorem exists_min_cut_norm_eq {X : Type*} {f : lp (fun _ : X ↦ ℂ) 2}
    (hf : f ∈ lpUnitNonneg X 2) (hfin : (Function.support (f : X → ℂ)).Finite)
    {ε : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1) :
    ∃ c : ℝ, 0 ≤ c ∧ ∃ hc : Memℓp (fun x ↦ min ((f x).re) c) 2,
      ‖ofRealFun 2 (fun x ↦ min ((f x).re) c) hc‖ = ε :=
  exists_min_cut_norm_eq_of_memℓp_one hf (memℓp_one_of_support_finite (f : X → ℂ) hfin) hε

end LevelCut

/-! ### 3. Quantitative reductions between uniform Hulanicki–Reiter conditions -/

section QuantitativeL1ToSupportCard

private lemma finite_and_ncard_superlevel_le {X : Type*} {f : lp (fun _ : X ↦ ℂ) 2}
    (hf_unit : f ∈ lpUnitNonneg X 2) (h₁ : Memℓp (f : X → ℂ) 1)
    {M : ℝ} (hM : 0 < M) (h₁_le : ‖toLp (f : X → ℂ) h₁‖ ≤ M)
    {c ε_hat : ℝ} (hc0 : 0 ≤ c) (hε_hat : 0 < ε_hat)
    (hc_mem : Memℓp (fun x ↦ min ((f x).re) c) 2)
    (hg_norm : ‖ofRealFun 2 (fun x ↦ min ((f x).re) c) hc_mem‖ = ε_hat) :
    {x : X | c ≤ (f x).re}.Finite ∧
      ({x : X | c ≤ (f x).re}.ncard : ℝ) ≤ M ^ 2 / ε_hat ^ 2 := by
  have hc_pos : 0 < c := by
    rcases hc0.eq_or_lt with rfl | hpos
    · exfalso
      have hg0 : ofRealFun 2 (fun x ↦ min ((f x).re) 0) hc_mem = 0 := by
        ext x; simp [min_eq_right (re_nonneg_of_mem_lpUnitNonneg hf_unit x)]
      rw [hg0, norm_zero] at hg_norm; linarith
    · exact hpos
  have hg_sq : ∑' x : X, (min ((f x).re) c) ^ 2 = ε_hat ^ 2 :=
    (norm_sq_ofRealFun_two hc_mem).symm.trans (congrArg (· ^ 2) hg_norm)
  have hsum_min_sq : Summable (fun x : X ↦ (min ((f x).re) c) ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
      (fun x ↦ pow_le_pow_left₀ (le_min (re_nonneg_of_mem_lpUnitNonneg hf_unit x) hc0)
        (min_le_left _ _) 2)
      (hasSum_re_sq_of_mem_lpUnitNonneg hf_unit).summable
  have hsum_re := summable_re_of_mem_unitNonneg_of_memℓp_one hf_unit h₁
  have htsum_re_le : (∑' x : X, (f x).re) ≤ M := by
    refine (?_ : (∑' x : X, (f x).re) = ‖toLp (f : X → ℂ) h₁‖).trans_le h₁_le
    rw [norm_toLp_one h₁]
    exact tsum_congr fun x ↦ (norm_apply_eq_re_of_mem_lpUnitNonneg hf_unit x).symm
  have hc_lower : ε_hat ^ 2 / M ≤ c := by
    rw [div_le_iff₀ hM]
    have hpt : ∀ x : X, (min ((f x).re) c) ^ 2 ≤ c * (f x).re := fun x ↦ by
      rw [sq]; exact mul_le_mul (min_le_right _ _) (min_le_left _ _)
        (le_min (re_nonneg_of_mem_lpUnitNonneg hf_unit x) hc0) hc0
    exact hg_sq.symm.trans_le ((hsum_min_sq.tsum_le_tsum hpt (hsum_re.mul_left c)).trans
      (tsum_mul_left.le.trans (mul_le_mul_of_nonneg_left htsum_re_le hc0)))
  let A : Set X := {x : X | c ≤ (f x).re}
  have hcard_finset : ∀ F : Finset X, (F : Set X) ⊆ A → (F.card : ℝ) * c ^ 2 ≤ ε_hat ^ 2 :=
    fun F hFA ↦ by
      calc
        (F.card : ℝ) * c ^ 2 = ∑ _ ∈ F, c ^ 2 := by simp
        _ = ∑ x ∈ F, (min ((f x).re) c) ^ 2 :=
          Finset.sum_congr rfl fun x hx ↦ by rw [min_eq_right (hFA hx)]
        _ ≤ ∑' x : X, (min ((f x).re) c) ^ 2 := hsum_min_sq.sum_le_tsum F (fun _ _ ↦ sq_nonneg _)
        _ = ε_hat ^ 2 := hg_sq
  have hA_fin : A.Finite := by
    by_contra hinf; change A.Infinite at hinf
    let K : ℕ := ⌊ε_hat ^ 2 / c ^ 2⌋₊ + 1
    obtain ⟨F, hFA, hFcard⟩ := hinf.exists_subset_card_eq K
    have h1 := hcard_finset F hFA
    have h2 : ε_hat ^ 2 / c ^ 2 < (K : ℝ) := by dsimp [K]; push_cast; exact Nat.lt_floor_add_one _
    have h3 : ε_hat ^ 2 < (K : ℝ) * c ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hc_pos)).mp h2
    rw [hFcard] at h1; linarith
  refine ⟨hA_fin, ?_⟩
  have hAc : (A.ncard : ℝ) * c ^ 2 ≤ ε_hat ^ 2 := by
    have h := hcard_finset hA_fin.toFinset (by simp)
    rwa [← Set.ncard_eq_toFinset_card A hA_fin] at h
  have hA_bound1 : (A.ncard : ℝ) * (ε_hat ^ 2 / M) ^ 2 ≤ ε_hat ^ 2 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hc_lower 2)
      (Nat.cast_nonneg _)).trans hAc
  have hpos : 0 < (ε_hat ^ 2 / M) ^ 2 := by positivity
  refine ((le_div_iff₀ hpos).mpr hA_bound1).trans_eq ?_
  field_simp [hε_hat.ne', hM.ne']

private lemma exists_support_ncard_le_of_l1_le_single {G : Type*} [Group G] {S : Set G}
    {ε M : ℝ} (hε : 0 < ε) (hM : 0 < M) {f : lp (fun _ : G ↦ ℂ) 2}
    (hf_unit : f ∈ lpUnitNonneg G 2) (hf_var : ∀ s ∈ S, ‖f - rightTranslateLp 2 s f‖ ≤ ε)
    (h₁ : Memℓp (f : G → ℂ) 1) (h₁_le : ‖toLp (f : G → ℂ) h₁‖ ≤ M) :
    ∃ h : lp (fun _ : G ↦ ℂ) 2, h ∈ lpUnitNonneg G 2 ∧
      (∀ s ∈ S, ‖h - rightTranslateLp 2 s h‖ ≤ 2 * ε) ∧ (Function.support (h : G → ℂ)).Finite ∧
      ((Function.support (h : G → ℂ)).ncard : ℝ) ≤ 4 * M ^ 2 * (1 + ε) ^ 2 / ε ^ 2 := by
  let ε_hat : ℝ := ε / (2 + 2 * ε)
  have hden_pos : 0 < 2 + 2 * ε := by positivity
  have hε_hat_pos : 0 < ε_hat := div_pos hε hden_pos
  have hε_hat_lt_half : ε_hat < 1 / 2 := by
    dsimp [ε_hat]; rw [div_lt_div_iff₀ hden_pos two_pos]; linarith
  obtain ⟨c, hc0, hc_mem, hg_norm⟩ :=
    exists_min_cut_norm_eq_of_memℓp_one hf_unit h₁ ⟨hε_hat_pos.le, by linarith⟩
  obtain ⟨hA_fin, hA_ncard0⟩ :=
    finite_and_ncard_superlevel_le hf_unit h₁ hM h₁_le hc0 hε_hat_pos hc_mem hg_norm
  have hA_ncard : ({γ : G | c ≤ (f γ).re}.ncard : ℝ) ≤ 4 * M ^ 2 * (1 + ε) ^ 2 / ε ^ 2 := by
    refine hA_ncard0.trans_eq ?_; dsimp [ε_hat]; field_simp [hε.ne', hden_pos.ne']; ring
  let g : lp (fun _ : G ↦ ℂ) 2 := ofRealFun 2 (fun γ ↦ min ((f γ).re) c) hc_mem
  have hg_norm' : ‖g‖ = ε_hat := hg_norm
  have hfg_lower : 1 - ε_hat ≤ ‖f - g‖ := by
    have htri : ‖f‖ ≤ ‖f - g‖ + ‖g‖ := by simpa only [sub_add_cancel] using norm_add_le (f - g) g
    rw [norm_eq_one_of_mem_lpUnitNonneg hf_unit, hg_norm'] at htri; linarith
  have hfg_pos : 0 < ‖f - g‖ := by linarith
  let r : ℝ := ‖f - g‖⁻¹
  have hr_pos : 0 < r := inv_pos.mpr hfg_pos
  let h : lp (fun _ : G ↦ ℂ) 2 := (r : ℂ) • (f - g)
  have hsupp : Function.support (h : G → ℂ) ⊆ {γ : G | c ≤ (f γ).re} := fun γ hγ ↦ by
    rw [Function.mem_support] at hγ; by_contra hnot
    have hfgγ : (f : G → ℂ) γ = (g : G → ℂ) γ := by
      rw [apply_eq_ofReal_re_of_mem_lpUnitNonneg hf_unit γ, ofRealFun_apply,
        min_eq_left (lt_of_not_ge hnot).le]
    have hh0 : (h : G → ℂ) γ = 0 := by
      change (r : ℂ) * ((f : G → ℂ) γ - (g : G → ℂ) γ) = 0; rw [hfgγ, sub_self, mul_zero]
    exact hγ hh0
  refine ⟨h, ?_, ?_, hA_fin.subset hsupp,
    (Nat.cast_le.mpr (Set.ncard_le_ncard hsupp hA_fin)).trans hA_ncard⟩
  · rw [mem_lpUnitNonneg_iff]
    refine ⟨?_, fun γ ↦ ?_⟩
    · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
      exact inv_mul_cancel₀ hfg_pos.ne'
    · have h_apply : (h : G → ℂ) γ = ((r * ((f γ).re - min ((f γ).re) c) : ℝ) : ℂ) := by
        calc
          (h : G → ℂ) γ = (r : ℂ) * ((f : G → ℂ) γ - (g : G → ℂ) γ) := rfl
          _ = (r : ℂ) * (((f γ).re : ℂ) - ((min ((f γ).re) c : ℝ) : ℂ)) :=
            congrArg ((r : ℂ) * ·)
              (congrArg₂ Sub.sub (apply_eq_ofReal_re_of_mem_lpUnitNonneg hf_unit γ)
                (ofRealFun_apply 2 _ hc_mem γ))
          _ = ((r * ((f γ).re - min ((f γ).re) c) : ℝ) : ℂ) := by
            rw [← Complex.ofReal_sub, ← Complex.ofReal_mul]
      rw [h_apply, Complex.ofReal_re, Complex.ofReal_im]
      exact ⟨mul_nonneg hr_pos.le (sub_nonneg.mpr (min_le_left _ _)), rfl⟩
  · intro s hs
    have hlin : h - rightTranslateLp 2 s h =
        (r : ℂ) • ((f - rightTranslateLp 2 s f) - (g - rightTranslateLp 2 s g)) := by
      change (r : ℂ) • (f - g) - rightTranslateLp 2 s ((r : ℂ) • (f - g)) = _
      rw [(rightTranslateLp 2 s).map_smul, map_sub, ← smul_sub, sub_sub_sub_comm]
    have hg_var : ‖g - rightTranslateLp 2 s g‖ ≤ 2 * ε_hat :=
      (norm_sub_le _ _).trans_eq (by rw [(rightTranslateLp 2 s).norm_map, hg_norm']; ring)
    have hnum_le : ‖(f - rightTranslateLp 2 s f) - (g - rightTranslateLp 2 s g)‖ ≤ ε + 2 * ε_hat :=
      (norm_sub_le _ _).trans (add_le_add (hf_var s hs) hg_var)
    rw [hlin, norm_smul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
    have h1_sub_pos : 0 < 1 - ε_hat := by linarith
    calc
      r * ‖(f - rightTranslateLp 2 s f) - (g - rightTranslateLp 2 s g)‖
          ≤ r * (ε + 2 * ε_hat) := mul_le_mul_of_nonneg_left hnum_le hr_pos.le
      _ = (ε + 2 * ε_hat) / ‖f - g‖ := by dsimp [r]; ring
      _ ≤ (ε + 2 * ε_hat) / (1 - ε_hat) :=
        div_le_div_of_nonneg_left (by positivity) h1_sub_pos hfg_lower
      _ = 2 * ε := by
        have h1_eq : 1 - ε_hat = (2 + ε) / (2 + 2 * ε) := by
          dsimp [ε_hat]; field_simp [hden_pos.ne']; ring
        have hnum_eq : ε + 2 * ε_hat = 2 * ε * (2 + ε) / (2 + 2 * ε) := by
          dsimp [ε_hat]; field_simp [hden_pos.ne']; ring
        have h2ε_pos : 0 < 2 + ε := by linarith
        rw [h1_eq, hnum_eq]; field_simp [hden_pos.ne', h2ε_pos.ne']

/-- Quantitative reduction from uniform $\ell^1$-bounds to uniform support-cardinality bounds:
given $\varepsilon > 0$, $M > 0$, and $f_i \in \ell^2(G_i)_{1,+} \cap \ell^1(G_i)$ satisfying
$\|f_i - s \cdot f_i\|_2 \le \varepsilon$ for all $s \in S_i$ and $\|f_i\|_1 \le M$, there exist
finitely supported vectors $h_i \in \ell^2(G_i)_{1,+}$ satisfying
$\|h_i - s \cdot h_i\|_2 \le 2 \varepsilon$ for all $s \in S_i$ and
$\sharp \mathrm{supp}(h_i) \le 4 M^2 (1 + \varepsilon)^2 / \varepsilon^2$. -/
theorem exists_support_ncard_le_of_l1_le {I : Type*} {G : I → Type*} [∀ i, Group (G i)]
    {S : ∀ i, Set (G i)} {ε M : ℝ} (hε : 0 < ε) (hM : 0 < M) {f : ∀ i, lp (fun _ : G i ↦ ℂ) 2}
    (hf_unit : ∀ i : I, f i ∈ lpUnitNonneg (G i) 2)
    (hf_var : ∀ i : I, ∀ s ∈ S i, ‖f i - rightTranslateLp 2 s (f i)‖ ≤ ε)
    (hf_l1 : ∀ i : I, ∃ h₁ : Memℓp (f i : G i → ℂ) 1, ‖toLp (f i : G i → ℂ) h₁‖ ≤ M) :
    ∃ h : ∀ i, lp (fun _ : G i ↦ ℂ) 2, ∀ i : I,
      h i ∈ lpUnitNonneg (G i) 2 ∧ (∀ s ∈ S i, ‖h i - rightTranslateLp 2 s (h i)‖ ≤ 2 * ε) ∧
      (Function.support (h i : G i → ℂ)).Finite ∧
      ((Function.support (h i : G i → ℂ)).ncard : ℝ) ≤ 4 * M ^ 2 * (1 + ε) ^ 2 / ε ^ 2 := by
  have hex : ∀ i : I, ∃ hi : lp (fun _ : G i ↦ ℂ) 2, hi ∈ lpUnitNonneg (G i) 2 ∧
      (∀ s ∈ S i, ‖hi - rightTranslateLp 2 s hi‖ ≤ 2 * ε) ∧
      (Function.support (hi : G i → ℂ)).Finite ∧
      ((Function.support (hi : G i → ℂ)).ncard : ℝ) ≤ 4 * M ^ 2 * (1 + ε) ^ 2 / ε ^ 2 := fun i ↦
    let ⟨h₁, h₁_le⟩ := hf_l1 i
    exists_support_ncard_le_of_l1_le_single hε hM (hf_unit i) (hf_var i) h₁ h₁_le
  choose h hh using hex; exact ⟨h, hh⟩

end QuantitativeL1ToSupportCard

section QuantitativeSupportCardToBall

private lemma coeFn_finset_sum_lp {X ι : Type*} (J : Finset ι)
    (v : ι → lp (fun _ : X ↦ ℂ) 2) (x : X) :
    ((∑ j ∈ J, v j : lp (fun _ : X ↦ ℂ) 2) : X → ℂ) x = ∑ j ∈ J, (v j : X → ℂ) x := by
  classical
  induction J using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    change (v a : X → ℂ) x + ((∑ j ∈ s, v j : lp (fun _ : X ↦ ℂ) 2) : X → ℂ) x = _; rw [ih]

private lemma norm_sq_lp_two {X : Type*} (u : lp (fun _ : X ↦ ℂ) 2) :
    ‖u‖ ^ 2 = ∑' x : X, ‖(u : X → ℂ) x‖ ^ 2 := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    lp.norm_rpow_eq_tsum (by simp : 0 < (2 : ℝ≥0∞).toReal) u

private lemma summable_norm_sq_lp_two {X : Type*} (u : lp (fun _ : X ↦ ℂ) 2) :
    Summable (fun x : X ↦ ‖(u : X → ℂ) x‖ ^ 2) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    (lp.hasSum_norm (by simp : 0 < (2 : ℝ≥0∞).toReal) u).summable

private lemma norm_sq_sum_of_pairwise_disjoint_support {X ι : Type*} (J : Finset ι)
    (v : ι → lp (fun _ : X ↦ ℂ) 2)
    (hdisj : (J : Set ι).Pairwise fun i j ↦
      Disjoint (Function.support (v i : X → ℂ)) (Function.support (v j : X → ℂ))) :
    ‖∑ j ∈ J, v j‖ ^ 2 = ∑ j ∈ J, ‖v j‖ ^ 2 := by
  classical
  have hpt : ∀ x : X, ‖((∑ j ∈ J, v j : lp (fun _ : X ↦ ℂ) 2) : X → ℂ) x‖ ^ 2 =
      ∑ j ∈ J, ‖(v j : X → ℂ) x‖ ^ 2 := fun x ↦ by
    rw [coeFn_finset_sum_lp]; revert hdisj
    induction J using Finset.induction_on with
    | empty => intro _; simp
    | insert a s ha ih =>
      intro hdisj'
      have hs_disj := hdisj'.mono (Finset.subset_insert a s)
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      by_cases hvax : (v a : X → ℂ) x = 0
      · simp only [hvax, zero_add, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, ih hs_disj]
      · have hs0 : ∀ b ∈ s, (v b : X → ℂ) x = 0 := fun b hb ↦ by
          by_contra hvbx
          exact Set.disjoint_left.mp
            (hdisj' (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hb)
              (fun h ↦ ha (h ▸ hb))) hvax hvbx
        rw [Finset.sum_eq_zero hs0,
          Finset.sum_eq_zero (fun b hb ↦ by simp [hs0 b hb] : ∀ b ∈ s, ‖(v b : X → ℂ) x‖ ^ 2 = 0),
          add_zero, add_zero]
  rw [norm_sq_lp_two, tsum_congr hpt,
    Summable.tsum_finsetSum fun j _ ↦ summable_norm_sq_lp_two (v j)]
  exact Finset.sum_congr rfl fun j _ ↦ (norm_sq_lp_two (v j)).symm

private lemma support_sub_rightTranslateLp_subset {G : Type*} [Group G] {S B : Set G}
    {s : G} (hs : s ∈ S) {u : lp (fun _ : G ↦ ℂ) 2} (hu : Function.support (u : G → ℂ) ⊆ B) :
    Function.support ((u - rightTranslateLp 2 s u) : G → ℂ) ⊆
      {g : G | ∃ x ∈ B, wordDist S x g ≤ 1} := by
  intro g hg; rw [Function.mem_support] at hg
  have hsub : ((u - rightTranslateLp 2 s u) : G → ℂ) g = (u : G → ℂ) g - (u : G → ℂ) (g * s) := by
    change (u : G → ℂ) g - (rightTranslateLp 2 s u : G → ℂ) g = _; rw [rightTranslateLp_apply]
  rw [hsub] at hg
  by_cases hug : (u : G → ℂ) g = 0
  · refine ⟨g * s, hu (fun h0 ↦ hg (by rw [hug, h0, sub_zero])), ?_⟩
    rw [wordDist_comm, wordDist_def, inv_mul_cancel_left]
    exact_mod_cast wordLength_le_one_of_mem hs
  · exact ⟨g, hu hug, by simp⟩

private lemma pairwise_disjoint_support_sub_rightTranslateLp {G ι : Type*} [Group G]
    {S : Set G} (hgen : Subgroup.closure S = ⊤) {J : Finset ι} {W : ι → Set G}
    (hsep : (J : Set ι).Pairwise fun i j ↦ ∀ x ∈ W i, ∀ y ∈ W j, 3 ≤ wordDist S x y)
    {v : ι → lp (fun _ : G ↦ ℂ) 2}
    (hv : ∀ i ∈ J, Function.support (v i : G → ℂ) ⊆ W i) {s : G} (hs : s ∈ S) :
    (J : Set ι).Pairwise fun i j ↦
      Disjoint (Function.support ((v i - rightTranslateLp 2 s (v i)) : G → ℂ))
        (Function.support ((v j - rightTranslateLp 2 s (v j)) : G → ℂ)) := by
  intro i hi j hj hij; rw [Set.disjoint_left]; intro g hgi hgj
  obtain ⟨x, hxW, hxg⟩ := support_sub_rightTranslateLp_subset hs (hv i hi) hgi
  obtain ⟨y, hyW, hyg⟩ := support_sub_rightTranslateLp_subset hs (hv j hj) hgj
  have htri := wordDist_triangle hgen x g y
  rw [wordDist_comm S g y] at htri; linarith [hsep hi hj hij x hxW y hyW]

private def IsStepWalk {α : Type*} (R : α → α → Prop) : α → List α → α → Prop
  | a, [], b => a = b
  | a, x :: w, b => R a x ∧ IsStepWalk R x w b

private lemma IsStepWalk.snoc {α : Type*} {R : α → α → Prop} {b c : α} :
    ∀ {w : List α} {a : α}, IsStepWalk R a w b → R b c → IsStepWalk R a (w ++ [c]) c
  | [], _, rfl, hbc => ⟨hbc, rfl⟩
  | _ :: _, _, ⟨hax, hw⟩, hbc => ⟨hax, IsStepWalk.snoc hw hbc⟩

private lemma isStepWalk_of_reflTransGen {α : Type*} {R : α → α → Prop} {a b : α}
    (h : Relation.ReflTransGen R a b) : ∃ w : List α, IsStepWalk R a w b := by
  induction h with
  | refl => exact ⟨[], rfl⟩
  | tail _ hbc ih => obtain ⟨w, hw⟩ := ih; exact ⟨w ++ [_], IsStepWalk.snoc hw hbc⟩

private lemma IsStepWalk.suffix_of_cons_eq_append {α : Type*} {R : α → α → Prop} :
    ∀ (u₁ : List α) {a b c : α} {w u₂ : List α},
      IsStepWalk R a w b → a :: w = u₁ ++ c :: u₂ → IsStepWalk R c u₂ b
  | [], _, _, _, _, _, hw, heq => by
    simp only [List.nil_append, List.cons.injEq] at heq; rcases heq with ⟨rfl, rfl⟩; exact hw
  | _ :: u₁', _, _, _, _, _, hw, heq => by
    simp only [List.cons_append, List.cons.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
    cases u₁' with
    | nil => exact hw.2
    | cons z u₁'' => exact IsStepWalk.suffix_of_cons_eq_append (z :: u₁'') hw.2 rfl

private lemma IsStepWalk.exists_nodup {α : Type*} {R : α → α → Prop} :
    ∀ {w : List α} {a b : α}, IsStepWalk R a w b →
      ∃ w' : List α, IsStepWalk R a w' b ∧ (a :: w').Nodup
  | [], a, _, hw => ⟨[], hw, List.nodup_singleton a⟩
  | x :: _, a, _, ⟨hax, hw₀⟩ => by
    classical
    obtain ⟨w₁, hw₁, hnodup₁⟩ := IsStepWalk.exists_nodup hw₀
    by_cases ha : a ∈ x :: w₁
    · obtain ⟨u₁, u₂, heq⟩ := List.append_of_mem ha
      exact ⟨u₂, IsStepWalk.suffix_of_cons_eq_append u₁ hw₁ heq,
        (heq ▸ hnodup₁).sublist (List.sublist_append_right u₁ (a :: u₂))⟩
    · exact ⟨x :: w₁, ⟨hax, hw₁⟩, List.nodup_cons.mpr ⟨ha, hnodup₁⟩⟩

private lemma wordDist_le_two_mul_length_of_isStepWalk {G : Type*} [Group G] {S : Set G}
    (hgen : Subgroup.closure S = ⊤) {A : Finset G} :
    ∀ {w : List ↥A} {a b : ↥A},
      IsStepWalk (fun u v : ↥A ↦ wordDist S u.1 v.1 ≤ 2) a w b →
      wordDist S a.1 b.1 ≤ 2 * (w.length : ℝ)
  | [], _, _, rfl => by simp
  | x :: _, a, b, ⟨hax, hw⟩ => by
    have htri := wordDist_triangle hgen a.1 x.1 b.1
    have ih := wordDist_le_two_mul_length_of_isStepWalk hgen hw
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; linarith

private lemma exists_twoConnected_partition {G : Type*} [Group G] {S : Set G}
    (hgen : Subgroup.closure S = ⊤) {M_nat : ℕ} {f : lp (fun _ : G ↦ ℂ) 2}
    (hf_unit : f ∈ lpUnitNonneg G 2) (hf_fin : (Function.support (f : G → ℂ)).Finite)
    (hf_card : (Function.support (f : G → ℂ)).ncard ≤ M_nat) :
    ∃ (m : ℕ) (U : Fin m → Finset G) (α : Fin m → G) (fPart : Fin m → lp (fun _ : G ↦ ℂ) 2),
      m ≤ M_nat ∧ (∀ k, α k ∈ U k) ∧
      (∀ (k : Fin m) {u : G}, u ∈ U k → wordDist S (α k) u ≤ 2 * (M_nat : ℝ)) ∧
      (((Finset.univ : Finset (Fin m)) : Set (Fin m)).Pairwise
        fun k l ↦ ∀ u ∈ (U k : Set G), ∀ v ∈ (U l : Set G), 3 ≤ wordDist S u v) ∧
      (∀ k, Function.support (fPart k : G → ℂ) ⊆ (U k : Set G)) ∧
      (∀ k x, 0 ≤ ((fPart k : G → ℂ) x).re ∧ ((fPart k : G → ℂ) x).im = 0) ∧
      ∑ k : Fin m, fPart k = f := by
  classical
  let A : Finset G := hf_fin.toFinset
  have hA_le_M : A.card ≤ M_nat := (Set.ncard_eq_toFinset_card _ hf_fin).symm.le.trans hf_card
  let stepRel : ↥A → ↥A → Prop := fun u v ↦ wordDist S u.1 v.1 ≤ 2
  let connRel : ↥A → ↥A → Prop := Relation.ReflTransGen stepRel
  have hconn_symm : ∀ {u v : ↥A}, connRel u v → connRel v u := fun huv ↦ by
    induction huv with
    | refl => exact .refl
    | @tail b' c' _ hbc ih =>
      have hcb : stepRel c' b' := by simpa only [stepRel, wordDist_comm] using hbc
      exact (Relation.ReflTransGen.single hcb).trans ih
  let sA : Setoid ↥A := ⟨connRel, fun _ ↦ .refl, hconn_symm, fun h₁ h₂ ↦ h₁.trans h₂⟩
  let m : ℕ := Fintype.card (Quotient sA)
  have hm_le_M : m ≤ M_nat :=
    (Fintype.card_le_of_surjective _ Quotient.mk_surjective).trans
      ((Fintype.card_coe A).le.trans hA_le_M)
  let eQ : Fin m ≃ Quotient sA := (Fintype.equivFin (Quotient sA)).symm
  let U : Fin m → Finset G := fun k ↦
    A.filter fun γ ↦ ∃ hγ : γ ∈ A, Quotient.mk sA ⟨γ, hγ⟩ = eQ k
  have hmem_U : ∀ {k : Fin m} {γ : G},
      γ ∈ U k ↔ ∃ hγ : γ ∈ A, Quotient.mk sA ⟨γ, hγ⟩ = eQ k := fun {k γ} ↦ by
    simp only [U, Finset.mem_filter]; exact ⟨fun h ↦ h.2, fun ⟨hγ, hq⟩ ↦ ⟨hγ, hγ, hq⟩⟩
  have hU_ne : ∀ k : Fin m, (U k).Nonempty := fun k ↦ by
    obtain ⟨u, hu⟩ := Quotient.exists_rep (eQ k); exact ⟨u.1, hmem_U.mpr ⟨u.2, hu⟩⟩
  let α : Fin m → G := fun k ↦ (hU_ne k).choose
  have hα_mem : ∀ k : Fin m, α k ∈ U k := fun k ↦ (hU_ne k).choose_spec
  have hU_sep : ((Finset.univ : Finset (Fin m)) : Set (Fin m)).Pairwise
      fun k l ↦ ∀ u ∈ (U k : Set G), ∀ v ∈ (U l : Set G), 3 ≤ wordDist S u v := by
    intro k _ l _ hkl u hu v hv
    obtain ⟨huA, huq⟩ := hmem_U.mp hu; obtain ⟨hvA, hvq⟩ := hmem_U.mp hv
    have hgt2 : ¬ wordDist S u v ≤ 2 := fun hle2 ↦ by
      have hstep : stepRel ⟨u, huA⟩ ⟨v, hvA⟩ := hle2
      exact hkl (eQ.injective
        (huq.symm.trans ((Quotient.sound (Relation.ReflTransGen.single hstep)).trans hvq)))
    rw [wordDist_def] at hgt2 ⊢
    have hlt_nat : 2 < wordLength S (u⁻¹ * v) := by exact_mod_cast not_le.mp hgt2
    exact_mod_cast (hlt_nat : 3 ≤ wordLength S (u⁻¹ * v))
  have hU_diam : ∀ (k : Fin m) {u : G}, u ∈ U k → wordDist S (α k) u ≤ 2 * (M_nat : ℝ) :=
    fun k {u} hu ↦ by
      obtain ⟨hαA, hαq⟩ := hmem_U.mp (hα_mem k); obtain ⟨huA, huq⟩ := hmem_U.mp hu
      obtain ⟨w₀, hw₀⟩ := isStepWalk_of_reflTransGen (Quotient.exact (hαq.trans huq.symm))
      obtain ⟨w, hw, hnodup⟩ := hw₀.exists_nodup
      have hlen_le : w.length ≤ M_nat := by
        have hcard_le := hnodup.length_le_card
        rw [List.length_cons, Fintype.card_coe] at hcard_le; omega
      exact (wordDist_le_two_mul_length_of_isStepWalk hgen hw).trans
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hlen_le) zero_le_two)
  let fPartReal : Fin m → G → ℝ := fun k γ ↦ if γ ∈ U k then (f γ).re else 0
  have hfPart_mem : ∀ k : Fin m, Memℓp (fPartReal k) 2 := fun k ↦ by
    refine f.prop.mono' fun γ ↦ ?_
    change ‖if γ ∈ U k then (f γ).re else 0‖ ≤ ‖(f : G → ℂ) γ‖
    split_ifs with hγ
    · rw [Real.norm_of_nonneg (re_nonneg_of_mem_lpUnitNonneg hf_unit γ),
        norm_apply_eq_re_of_mem_lpUnitNonneg hf_unit γ]
    · rw [norm_zero]; exact norm_nonneg _
  let fPart : Fin m → lp (fun _ : G ↦ ℂ) 2 := fun k ↦
    ofRealFun 2 (fPartReal k) (hfPart_mem k)
  refine ⟨m, U, α, fPart, hm_le_M, hα_mem, hU_diam, hU_sep, ?_, ?_, ?_⟩
  · intro k γ hγ; rw [support_ofRealFun, Function.mem_support] at hγ; by_contra hnot
    have hnot' : γ ∉ U k := hnot; exact hγ (ite_eq_right hnot')
  · intro k x; rw [re_ofRealFun_apply, im_ofRealFun_apply]; refine ⟨?_, rfl⟩
    dsimp [fPartReal]; split_ifs
    · exact re_nonneg_of_mem_lpUnitNonneg hf_unit x
    · exact le_rfl
  · ext γ; rw [coeFn_finset_sum_lp]
    by_cases hγA : γ ∈ A
    · let k₀ : Fin m := eQ.symm (Quotient.mk sA ⟨γ, hγA⟩)
      have hγk₀ : γ ∈ U k₀ := hmem_U.mpr ⟨hγA, (eQ.apply_symm_apply _).symm⟩
      rw [Finset.sum_eq_single k₀]
      · simp [fPart, fPartReal, hγk₀, (apply_eq_ofReal_re_of_mem_lpUnitNonneg hf_unit γ).symm]
      · intro k _ hkk₀
        have hnot : γ ∉ U k := fun hγk ↦ hkk₀ (by obtain ⟨_, hq⟩ := hmem_U.mp hγk; simp [k₀, hq])
        simp [fPart, fPartReal, hnot]
      · intro hk₀; exact absurd (Finset.mem_univ k₀) hk₀
    · have hnotU : ∀ k : Fin m, γ ∉ U k := fun k hγk ↦ hγA (hmem_U.mp hγk).1
      have hfγ0 : (f : G → ℂ) γ = 0 := by by_contra hne; exact hγA (hf_fin.mem_toFinset.mpr hne)
      rw [hfγ0]; exact Finset.sum_eq_zero fun k _ ↦ by simp [fPart, fPartReal, hnotU k]

private lemma exists_const_unitNonneg_of_wordLength_bdd {G : Type*} [Group G] {S : Set G}
    (hgen : Subgroup.closure S = ⊤) (hS : S.Finite) {R_nat : ℕ}
    (hR : ∀ β : G, wordLength S β ≤ R_nat) {ε' D : ℝ} (hε' : 0 < ε') (hRD : (R_nat : ℝ) ≤ D) :
    ∃ g : lp (fun _ : G ↦ ℂ) 2, g ∈ lpUnitNonneg G 2 ∧
      (∀ s ∈ S, ‖g - rightTranslateLp 2 s g‖ ≤ ε') ∧
      Function.support (g : G → ℂ) ⊆ {γ : G | wordDist S 1 γ ≤ D} := by
  have hfin_univ : (Set.univ : Set G).Finite :=
    (finite_setOf_wordLength_le hgen hS R_nat).subset fun β _ ↦ hR β
  let FG : Finset G := hfin_univ.toFinset
  have hFG_pos : (0 : ℝ) < (FG.card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨1, hfin_univ.mem_toFinset.mpr (Set.mem_univ 1)⟩)
  let c : ℝ := ((FG.card : ℝ).sqrt)⁻¹
  have hg_mem : Memℓp (fun _ : G ↦ c) 2 := by
    rw [memℓp_gen_iff (by simp : 0 < (2 : ℝ≥0∞).toReal)]
    exact summable_of_ne_finset_zero (s := FG) fun γ hγ ↦
      absurd (hfin_univ.mem_toFinset.mpr (Set.mem_univ γ)) hγ
  let g : lp (fun _ : G ↦ ℂ) 2 := ofRealFun 2 (fun _ : G ↦ c) hg_mem
  refine ⟨g, ?_, ?_, ?_⟩
  · rw [ofRealFun_mem_lpUnitNonneg_iff]; refine ⟨?_, fun _ ↦ by positivity⟩
    have hsq : ‖toLp (fun _ : G ↦ c) hg_mem‖ ^ 2 = 1 := by
      rw [← norm_ofRealFun, norm_sq_ofRealFun_two, tsum_eq_sum (s := FG) fun γ hγ ↦
        absurd (hfin_univ.mem_toFinset.mpr (Set.mem_univ γ)) hγ]
      simp only [Finset.sum_const, nsmul_eq_mul]
      dsimp [c]; rw [inv_pow, Real.sq_sqrt hFG_pos.le, mul_inv_cancel₀ hFG_pos.ne']
    nlinarith [norm_nonneg (toLp (fun _ : G ↦ c) hg_mem),
      sq_nonneg (‖toLp (fun _ : G ↦ c) hg_mem‖ - 1)]
  · intro s _; have hconst : rightTranslateLp 2 s g = g := by ext γ; simp [g]
    rw [hconst, sub_self, norm_zero]; exact hε'.le
  · intro γ _; change wordDist S 1 γ ≤ D
    rw [wordDist_def, inv_one, one_mul]; exact (Nat.cast_le.mpr (hR γ)).trans hRD

private lemma exists_support_ball_of_support_ncard_le_single {G : Type*} [Group G] {S : Set G}
    [hgen : Fact (Subgroup.closure S = ⊤)] (hS : S.Finite) {ε' N' : ℝ}
    (hε' : 0 < ε') (hN' : 0 < N') {f : lp (fun _ : G ↦ ℂ) 2}
    (hf_unit : f ∈ lpUnitNonneg G 2) (hf_var : ∀ s ∈ S, ‖f - rightTranslateLp 2 s f‖ ≤ ε')
    (hf_fin : (Function.support (f : G → ℂ)).Finite)
    (hf_card : ((Function.support (f : G → ℂ)).ncard : ℝ) ≤ N') :
    ∃ g : lp (fun _ : G ↦ ℂ) 2, g ∈ lpUnitNonneg G 2 ∧
      (∀ s ∈ S, ‖g - rightTranslateLp 2 s g‖ ≤ ε') ∧
      Function.support (g : G → ℂ) ⊆ {γ : G | wordDist S 1 γ ≤ 4 * (N' + 2) * N'} := by
  let M_nat : ℕ := ⌊N'⌋₊
  have hM_le_N : (M_nat : ℝ) ≤ N' := Nat.floor_le hN'.le
  have hM_nn : (0 : ℝ) ≤ (M_nat : ℝ) := Nat.cast_nonneg _
  by_cases hex_far : ∃ β : G, 4 * (M_nat + 1) * M_nat ≤ wordLength S β
  · obtain ⟨m, U, α, fPart, hm_le_M, _, hU_diam, hU_sep, hfPart_supp, hfPart_re_im, hfPart_sum⟩ :=
      exists_twoConnected_partition hgen.out hf_unit hf_fin (Nat.le_floor hf_card)
    have hU_disj : ((Finset.univ : Finset (Fin m)) : Set (Fin m)).Pairwise
        fun k l ↦ Disjoint (Function.support (fPart k : G → ℂ))
          (Function.support (fPart l : G → ℂ)) := fun k hk l hl hkl ↦
      Set.disjoint_left.mpr fun γ hγk hγl ↦ by
        have h3 := hU_sep hk hl hkl γ (hfPart_supp k hγk) γ (hfPart_supp l hγl)
        rw [wordDist_self] at h3; linarith
    obtain ⟨β, hβ⟩ := hex_far
    obtain ⟨γ_geo, hγ0, _, hγ_iso⟩ :=
      exists_isometric_geodesic_withWordDist (A := S) (.ofGroup 1) (.ofGroup β)
    have hβ_eq : wordLength S ((WithWordDist.ofGroup (A := S) 1).toGroup⁻¹ *
        (WithWordDist.ofGroup (A := S) β).toGroup) = wordLength S β := by simp
    let idx : Fin m → ℕ := fun k ↦ 4 * (M_nat + 1) * k.val
    have hidx_le : ∀ k : Fin m, idx k ≤ wordLength S β := fun k ↦
      (Nat.mul_le_mul_left (4 * (M_nat + 1)) (k.isLt.le.trans hm_le_M)).trans hβ
    let α' : Fin m → G := fun k ↦ (γ_geo (idx k)).toGroup
    let γ_shift : Fin m → G := fun k ↦ α' k * (α k)⁻¹
    let W : Fin m → Set G := fun k ↦ (γ_shift k * ·) '' (U k : Set G)
    have hα'_one : ∀ k : Fin m, wordDist S 1 (α' k) = 4 * ((M_nat : ℝ) + 1) * (k.val : ℝ) :=
      fun k ↦ by
        have hiso := hγ_iso 0 (Nat.zero_le _) (idx k) (hβ_eq ▸ hidx_le k)
        rw [hγ0, dist_withWordDist, WithWordDist.toGroup_ofGroup] at hiso
        rw [hiso, Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
        dsimp [idx]; push_cast; ring
    have hα'_sep : ∀ {k l : Fin m}, k ≠ l → 4 * ((M_nat : ℝ) + 1) ≤ wordDist S (α' k) (α' l) :=
      fun {k l} hkl ↦ by
        have hiso := hγ_iso (idx k) (hβ_eq ▸ hidx_le k) (idx l) (hβ_eq ▸ hidx_le l)
        rw [dist_withWordDist] at hiso
        have hdiff_ge_one : (1 : ℝ) ≤ |(k.val : ℝ) - (l.val : ℝ)| := by
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hkl) with hlt | hgt
          · have h1 : (k.val : ℝ) + 1 ≤ (l.val : ℝ) := by exact_mod_cast hlt
            rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
          · have h1 : (l.val : ℝ) + 1 ≤ (k.val : ℝ) := by exact_mod_cast hgt
            rw [abs_of_nonneg (by linarith)]; linarith
        have hsub_eq : (idx k : ℝ) - (idx l : ℝ) =
            (4 * ((M_nat : ℝ) + 1)) * ((k.val : ℝ) - (l.val : ℝ)) := by
          dsimp [idx]; push_cast; ring
        rw [hiso, hsub_eq, abs_mul, abs_of_nonneg (by positivity)]; nlinarith
    have hW_ball : ∀ (k : Fin m) {x : G}, x ∈ W k → wordDist S (α' k) x ≤ 2 * (M_nat : ℝ) :=
      fun k {x} ⟨u, hu, hx⟩ ↦ by
        subst hx
        have hcancel : γ_shift k * α k = α' k := by
          dsimp [γ_shift]; rw [mul_assoc, inv_mul_cancel, mul_one]
        rw [← hcancel, wordDist_mul_left]; exact hU_diam k hu
    have hW_sep : ((Finset.univ : Finset (Fin m)) : Set (Fin m)).Pairwise
        fun k l ↦ ∀ x ∈ W k, ∀ y ∈ W l, 3 ≤ wordDist S x y := by
      intro k _ l _ hkl x hx y hy
      have h1 := wordDist_triangle hgen.out (α' k) x (α' l)
      have h2 := wordDist_triangle hgen.out x y (α' l)
      rw [wordDist_comm S y (α' l)] at h2; linarith [hW_ball k hx, hW_ball l hy, hα'_sep hkl]
    let vShift : Fin m → lp (fun _ : G ↦ ℂ) 2 := fun k ↦ leftTranslateLp 2 (γ_shift k) (fPart k)
    have hvShift_supp : ∀ k : Fin m, Function.support (vShift k : G → ℂ) ⊆ W k := fun k ↦ by
      dsimp [vShift, W]; rw [support_leftTranslateLp]; exact Set.image_mono (hfPart_supp k)
    have hvShift_disj : ((Finset.univ : Finset (Fin m)) : Set (Fin m)).Pairwise
        fun k l ↦ Disjoint (Function.support (vShift k : G → ℂ))
          (Function.support (vShift l : G → ℂ)) := fun k hk l hl hkl ↦
      Set.disjoint_left.mpr fun x hxk hxl ↦ by
        have h3 := hW_sep hk hl hkl x (hvShift_supp k hxk) x (hvShift_supp l hxl)
        rw [wordDist_self] at h3; linarith
    let g : lp (fun _ : G ↦ ℂ) 2 := ∑ k : Fin m, vShift k
    refine ⟨g, ?_, ?_, ?_⟩
    · rw [mem_lpUnitNonneg_iff]; refine ⟨?_, fun x ↦ ?_⟩
      · have hgsq : ‖g‖ ^ 2 = 1 := by
          calc
            ‖g‖ ^ 2 = ∑ k : Fin m, ‖vShift k‖ ^ 2 :=
              norm_sq_sum_of_pairwise_disjoint_support Finset.univ vShift hvShift_disj
            _ = ∑ k : Fin m, ‖fPart k‖ ^ 2 := Finset.sum_congr rfl fun k _ ↦ by
              dsimp [vShift]; rw [(leftTranslateLp 2 (γ_shift k)).norm_map]
            _ = ‖∑ k : Fin m, fPart k‖ ^ 2 :=
              (norm_sq_sum_of_pairwise_disjoint_support Finset.univ fPart hU_disj).symm
            _ = 1 := by rw [hfPart_sum, norm_eq_one_of_mem_lpUnitNonneg hf_unit, one_pow]
        nlinarith [norm_nonneg g, sq_nonneg (‖g‖ - 1)]
      · rw [coeFn_finset_sum_lp, Complex.re_sum, Complex.im_sum]
        refine ⟨Finset.sum_nonneg fun k _ ↦ ?_, Finset.sum_eq_zero fun k _ ↦ ?_⟩
        · dsimp [vShift]; rw [leftTranslateLp_apply]; exact (hfPart_re_im k _).1
        · dsimp [vShift]; rw [leftTranslateLp_apply]; exact (hfPart_re_im k _).2
    · intro s hs
      have hg_diff : g - rightTranslateLp 2 s g =
          ∑ k : Fin m, (vShift k - rightTranslateLp 2 s (vShift k)) := by
        dsimp [g]; rw [map_sum, ← Finset.sum_sub_distrib]
      have hf_diff : f - rightTranslateLp 2 s f =
          ∑ k : Fin m, (fPart k - rightTranslateLp 2 s (fPart k)) := by
        rw [← hfPart_sum, map_sum, ← Finset.sum_sub_distrib]
      have hsq_eq : ‖g - rightTranslateLp 2 s g‖ ^ 2 = ‖f - rightTranslateLp 2 s f‖ ^ 2 := by
        rw [hg_diff, hf_diff,
          norm_sq_sum_of_pairwise_disjoint_support Finset.univ _
            (pairwise_disjoint_support_sub_rightTranslateLp hgen.out hW_sep
              (fun k _ ↦ hvShift_supp k) hs),
          norm_sq_sum_of_pairwise_disjoint_support Finset.univ _
            (pairwise_disjoint_support_sub_rightTranslateLp hgen.out hU_sep
              (fun k _ ↦ hfPart_supp k) hs)]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp [vShift]
        rw [← leftTranslateLp_rightTranslateLp, ← map_sub,
          (leftTranslateLp 2 (γ_shift k)).norm_map]
      have hsq_le : ‖g - rightTranslateLp 2 s g‖ ^ 2 ≤ ε' ^ 2 :=
        hsq_eq.trans_le (pow_le_pow_left₀ (norm_nonneg _) (hf_var s hs) 2)
      nlinarith [norm_nonneg (g - rightTranslateLp 2 s g),
        sq_nonneg (ε' - ‖g - rightTranslateLp 2 s g‖),
        sq_nonneg (ε' + ‖g - rightTranslateLp 2 s g‖)]
    · intro x hx; rw [Function.mem_support, coeFn_finset_sum_lp] at hx
      obtain ⟨k, _, hxk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
      change wordDist S 1 x ≤ 4 * (N' + 2) * N'
      have hk_le_M : (k.val : ℝ) ≤ (M_nat : ℝ) := Nat.cast_le.mpr (k.isLt.le.trans hm_le_M)
      nlinarith [wordDist_triangle hgen.out 1 (α' k) x, hα'_one k, hW_ball k (hvShift_supp k hxk)]
  · push Not at hex_far
    refine exists_const_unitNonneg_of_wordLength_bdd hgen.out hS (fun β ↦ (hex_far β).le) hε' ?_
    push_cast; nlinarith

/-- Quantitative reduction from uniform support-cardinality bounds to word-metric ball supports:
given finitely generated groups $\{(G_i, S_i)\}_{i \in I}$, $\varepsilon' > 0$, $N' > 0$, and
finitely supported vectors $f_i \in \ell^2(G_i)_{1,+}$ satisfying
$\|f_i - s \cdot f_i\|_2 \le \varepsilon'$ for all $s \in S_i$ and
$\sharp \mathrm{supp}(f_i) \le N'$, there exist vectors $g_i \in \ell^2(G_i)_{1,+}$ satisfying
$\|g_i - s \cdot g_i\|_2 \le \varepsilon'$ for all $s \in S_i$ and
$\mathrm{supp}(g_i) \subseteq B(1_{G_i}, 4 (N' + 2) N')$. -/
theorem exists_support_ball_of_support_ncard_le {I : Type*} {G : I → Type*} [∀ i, Group (G i)]
    {S : ∀ i, Set (G i)} [∀ i, Fact (Subgroup.closure (S i) = ⊤)]
    (hS : ∀ i, (S i).Finite) {ε' N' : ℝ} (hε' : 0 < ε') (hN' : 0 < N')
    {f : ∀ i, lp (fun _ : G i ↦ ℂ) 2}
    (hf_unit : ∀ i : I, f i ∈ lpUnitNonneg (G i) 2)
    (hf_var : ∀ i : I, ∀ s ∈ S i, ‖f i - rightTranslateLp 2 s (f i)‖ ≤ ε')
    (hf_fin : ∀ i : I, (Function.support (f i : G i → ℂ)).Finite)
    (hf_card : ∀ i : I, ((Function.support (f i : G i → ℂ)).ncard : ℝ) ≤ N') :
    ∃ g : ∀ i, lp (fun _ : G i ↦ ℂ) 2, ∀ i : I,
      g i ∈ lpUnitNonneg (G i) 2 ∧ (∀ s ∈ S i, ‖g i - rightTranslateLp 2 s (g i)‖ ≤ ε') ∧
      Function.support (g i : G i → ℂ) ⊆
        {γ : G i | wordDist (S i) 1 γ ≤ 4 * (N' + 2) * N'} := by
  have hex : ∀ i : I, ∃ gi : lp (fun _ : G i ↦ ℂ) 2, gi ∈ lpUnitNonneg (G i) 2 ∧
      (∀ s ∈ S i, ‖gi - rightTranslateLp 2 s gi‖ ≤ ε') ∧
      Function.support (gi : G i → ℂ) ⊆
        {γ : G i | wordDist (S i) 1 γ ≤ 4 * (N' + 2) * N'} := fun i ↦
    exists_support_ball_of_support_ncard_le_single (hS i) hε' hN'
      (hf_unit i) (hf_var i) (hf_fin i) (hf_card i)
  choose g hg using hex; exact ⟨g, hg⟩

end QuantitativeSupportCardToBall

/-! ### 4. Equivalence of uniform amenability characterisations in the general case -/

section MainTheoremGeneral

/-- Every family of groups satisfying `HasUniformL1HulanickiReiter` also satisfies
`HasUniformSupportCardHulanickiReiter`. -/
theorem HasUniformL1HulanickiReiter.hasUniformSupportCardHulanickiReiter
    {I : Type*} {G : I → Type*} [∀ i, Group (G i)] {S : ∀ i, Set (G i)}
    (h : HasUniformL1HulanickiReiter S) : HasUniformSupportCardHulanickiReiter S := by
  rw [hasUniformSupportCardHulanickiReiter_iff]; intro ε hε
  obtain ⟨M, hM, f, hf⟩ := hasUniformL1HulanickiReiter_iff.mp h (ε / 2) (half_pos hε)
  obtain ⟨g, hg⟩ := exists_support_ncard_le_of_l1_le (half_pos hε) hM
    (fun i ↦ (hf i).1) (fun i ↦ (hf i).2.1) (fun i ↦ (hf i).2.2)
  refine ⟨4 * M ^ 2 * (1 + ε / 2) ^ 2 / (ε / 2) ^ 2, by positivity, g, fun i ↦ ?_⟩
  obtain ⟨hg_unit, hg_var, hg_fin, hg_card⟩ := hg i
  exact ⟨hg_unit, fun s hs ↦ (hg_var s hs).trans_eq (mul_div_cancel₀ ε two_ne_zero),
    hg_fin, hg_card⟩

/-- For any family of finitely generated groups $\{(G_i, S_i)\}_{i \in I}$,
`HasUniformSupportCardHulanickiReiter` implies `IsUniformlyAmenableFamily`. -/
theorem HasUniformSupportCardHulanickiReiter.isUniformlyAmenableFamily
    {I : Type*} {G : I → Type*} [∀ i, Group (G i)] {S : ∀ i, Set (G i)}
    [∀ i, Fact (Subgroup.closure (S i) = ⊤)] (hS : ∀ i, (S i).Finite)
    (h : HasUniformSupportCardHulanickiReiter S) : IsUniformlyAmenableFamily S := by
  rw [isUniformlyAmenableFamily_iff_lpUnitNonneg]; intro ε hε
  obtain ⟨N, hN, f, hf⟩ := hasUniformSupportCardHulanickiReiter_iff.mp h ε hε
  obtain ⟨g, hg⟩ := exists_support_ball_of_support_ncard_le hS hε hN
    (fun i ↦ (hf i).1) (fun i ↦ (hf i).2.1) (fun i ↦ (hf i).2.2.1) (fun i ↦ (hf i).2.2.2)
  exact ⟨4 * (N + 2) * N, by positivity, g, hg⟩

private lemma finite_and_ncard_pow_le {G : Type*} [Group G] {T : Set G} (hT : T.Finite) :
    ∀ r : ℕ, (T ^ r).Finite ∧ (T ^ r).ncard ≤ T.ncard ^ r
  | 0 => by
    have h1 : (1 : Set G) = {(1 : G)} := Set.ext fun _ ↦ Set.mem_one
    rw [pow_zero, pow_zero, h1]; exact ⟨Set.finite_singleton 1, by simp⟩
  | r + 1 => by
    classical
    obtain ⟨hr_fin, hr_card⟩ := finite_and_ncard_pow_le hT r
    let FT : Finset G := hT.toFinset
    let FTr : Finset G := hr_fin.toFinset
    let FP : Finset G := (FTr ×ˢ FT).image fun p ↦ p.1 * p.2
    have hsub : T ^ (r + 1) ⊆ (FP : Set G) := by
      rw [pow_succ]; rintro x ⟨a, ha, b, hb, rfl⟩
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr
        ⟨(a, b), Finset.mem_product.mpr ⟨hr_fin.mem_toFinset.mpr ha, hT.mem_toFinset.mpr hb⟩, rfl⟩)
    refine ⟨FP.finite_toSet.subset hsub, ?_⟩
    calc
      (T ^ (r + 1)).ncard ≤ (FP : Set G).ncard := Set.ncard_le_ncard hsub FP.finite_toSet
      _ = FP.card := Set.ncard_coe_finset FP
      _ ≤ (FTr ×ˢ FT).card := Finset.card_image_le
      _ = FTr.card * FT.card := Finset.card_product FTr FT
      _ = (T ^ r).ncard * T.ncard := by
        rw [← Set.ncard_eq_toFinset_card _ hr_fin, ← Set.ncard_eq_toFinset_card _ hT]
      _ ≤ T.ncard ^ r * T.ncard := Nat.mul_le_mul_right _ hr_card
      _ = T.ncard ^ (r + 1) := (pow_succ T.ncard r).symm

private lemma ncard_wordLength_ball_le {G : Type*} [Group G] {S : Set G}
    (hgen : Subgroup.closure S = ⊤) (hS : S.Finite) {L_nat : ℕ} (hSL : S.ncard ≤ L_nat) (r : ℕ) :
    {γ : G | wordLength S γ ≤ r}.ncard ≤ (2 * L_nat + 1) ^ r := by
  have hinv_eq : S⁻¹ = Inv.inv '' S := by
    ext x; simp only [Set.mem_inv, Set.mem_image]
    exact ⟨fun hx ↦ ⟨x⁻¹, hx, inv_inv x⟩, by rintro ⟨y, hy, rfl⟩; simpa using hy⟩
  have hsymm_fin : (symmUnit S).Finite := by
    rw [symmUnit_def]; exact (hS.union (hinv_eq ▸ hS.image Inv.inv)).union (Set.finite_singleton 1)
  have hsymm_card : (symmUnit S).ncard ≤ 2 * L_nat + 1 := by
    rw [symmUnit_def]
    have h1 := Set.ncard_union_le (S ∪ S⁻¹) {1}
    have h2 := Set.ncard_union_le S S⁻¹
    have hinv_card : S⁻¹.ncard ≤ S.ncard := hinv_eq ▸ Set.ncard_image_le hS
    simp only [Set.ncard_singleton] at h1; omega
  obtain ⟨hpow_fin, hpow_card⟩ := finite_and_ncard_pow_le hsymm_fin r
  have hball_sub : {γ : G | wordLength S γ ≤ r} ⊆ symmUnit S ^ r := fun γ hγ ↦
    mem_symmUnit_pow_of_wordLength_le (hgen ▸ Subgroup.mem_top γ) hγ
  exact (Set.ncard_le_ncard hball_sub hpow_fin).trans
    (hpow_card.trans (Nat.pow_le_pow_left hsymm_card r))

private lemma sq_sum_le_card_mul_sum_sq {α : Type*} (F : Finset α) (a : α → ℝ) :
    (∑ x ∈ F, a x) ^ 2 ≤ (F.card : ℝ) * ∑ x ∈ F, (a x) ^ 2 := by
  have hnonneg : 0 ≤ ∑ x ∈ F, ∑ y ∈ F, (a x - a y) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexpand : (∑ x ∈ F, ∑ y ∈ F, (a x - a y) ^ 2) =
      2 * ((F.card : ℝ) * (∑ x ∈ F, (a x) ^ 2) - (∑ x ∈ F, a x) ^ 2) := by
    have hinner : ∀ x : α, (∑ y ∈ F, (a x - a y) ^ 2) =
        (F.card : ℝ) * (a x) ^ 2 - 2 * a x * (∑ y ∈ F, a y) + ∑ y ∈ F, (a y) ^ 2 := fun x ↦ by
      have hterm : ∀ y : α, (a x - a y) ^ 2 = (a x) ^ 2 - (2 * a x) * a y + (a y) ^ 2 :=
        fun _ ↦ by ring
      simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        nsmul_eq_mul, ← Finset.mul_sum]
    simp only [hinner, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      nsmul_eq_mul, ← Finset.mul_sum]
    have hmid : (∑ x ∈ F, 2 * a x * ∑ y ∈ F, a y) = 2 * (∑ x ∈ F, a x) ^ 2 := by
      have h1 : (∑ x ∈ F, 2 * a x * ∑ y ∈ F, a y) = (2 * ∑ y ∈ F, a y) * ∑ x ∈ F, a x := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [h1]; ring
    rw [hmid]; ring
  linarith

/-- For a family of finitely generated groups $\{(G_i, S_i)\}_{i \in I}$ with uniformly bounded
generating-set cardinalities $\sharp S_i \le L$, `IsUniformlyAmenableFamily` implies
`HasUniformL1HulanickiReiter`. -/
theorem IsUniformlyAmenableFamily.hasUniformL1HulanickiReiter_of_bdd_ncard
    {I : Type*} {G : I → Type*} [∀ i, Group (G i)] {S : ∀ i, Set (G i)}
    [∀ i, Fact (Subgroup.closure (S i) = ⊤)] (hS : ∀ i, (S i).Finite)
    (hL : ∃ L : ℝ, 0 < L ∧ ∀ i : I, ((S i).ncard : ℝ) ≤ L)
    (h : IsUniformlyAmenableFamily S) : HasUniformL1HulanickiReiter S := by
  obtain ⟨L, _, hL_le⟩ := hL; rw [hasUniformL1HulanickiReiter_iff]; intro ε hε
  obtain ⟨D, _, f, hf⟩ := isUniformlyAmenableFamily_iff_lpUnitNonneg.mp h ε hε
  let L_nat : ℕ := ⌊L⌋₊; let D_nat : ℕ := ⌊D⌋₊
  let B_max : ℕ := (2 * L_nat + 1) ^ D_nat
  have hB_pos : (0 : ℝ) < (B_max : ℝ) := by
    exact_mod_cast Nat.one_le_pow D_nat (2 * L_nat + 1) (by omega)
  let M : ℝ := ((B_max : ℝ)).sqrt
  refine ⟨M, Real.sqrt_pos.mpr hB_pos, f, fun i ↦ ?_⟩
  obtain ⟨hf_unit, hf_var, hf_supp⟩ := hf i; refine ⟨hf_unit, hf_var, ?_⟩
  let Bi : Set (G i) := {γ : G i | wordLength (S i) γ ≤ D_nat}
  have hgen_i : Subgroup.closure (S i) = ⊤ := Fact.out
  have hBi_fin : Bi.Finite := finite_setOf_wordLength_le hgen_i (hS i) D_nat
  have hsupp_Bi : Function.support (f i : G i → ℂ) ⊆ Bi := fun γ hγ ↦ by
    have hγD : wordDist (S i) 1 γ ≤ D := hf_supp hγ
    rw [wordDist_def, inv_one, one_mul] at hγD; exact Nat.le_floor hγD
  have h₁ := memℓp_one_of_support_finite (f i : G i → ℂ) (hBi_fin.subset hsupp_Bi)
  refine ⟨h₁, ?_⟩
  let FBi : Finset (G i) := hBi_fin.toFinset
  have hout : ∀ {γ : G i}, γ ∉ FBi → (f i : G i → ℂ) γ = 0 := fun {γ} hγ ↦ by
    by_contra hne; exact hγ (hBi_fin.mem_toFinset.mpr (hsupp_Bi hne))
  have hFBi_card : FBi.card ≤ B_max := by
    rw [← Set.ncard_eq_toFinset_card Bi hBi_fin]
    exact ncard_wordLength_ball_le hgen_i (hS i) (Nat.le_floor (hL_le i)) D_nat
  have hnorm_one : ‖toLp (f i : G i → ℂ) h₁‖ = ∑ γ ∈ FBi, (f i γ).re := by
    rw [norm_toLp_one h₁, tsum_eq_sum (s := FBi) fun γ hγ ↦ by simp [hout hγ]]
    exact Finset.sum_congr rfl fun γ _ ↦ norm_apply_eq_re_of_mem_lpUnitNonneg hf_unit γ
  have hsum_sq_eq_one : ∑ γ ∈ FBi, ((f i γ).re) ^ 2 = 1 := by
    rw [← tsum_re_sq_of_mem_lpUnitNonneg hf_unit,
      tsum_eq_sum (s := FBi) fun γ hγ ↦ by simp [hout hγ]]
  have hcs := sq_sum_le_card_mul_sum_sq FBi (fun γ ↦ (f i γ).re)
  rw [hsum_sq_eq_one, mul_one] at hcs
  have hsq_le : ‖toLp (f i : G i → ℂ) h₁‖ ^ 2 ≤ M ^ 2 := by
    rw [hnorm_one]
    exact (hcs.trans (Nat.cast_le.mpr hFBi_card)).trans_eq (Real.sq_sqrt hB_pos.le).symm
  nlinarith [norm_nonneg (toLp (f i : G i → ℂ) h₁), Real.sqrt_pos.mpr hB_pos,
    sq_nonneg (M - ‖toLp (f i : G i → ℂ) h₁‖), sq_nonneg (M + ‖toLp (f i : G i → ℂ) h₁‖)]

/-- For any family of finitely generated groups $\{(G_i, S_i)\}_{i \in I}$ with uniformly bounded
generating-set cardinalities $\sharp S_i \le L$, the uniform $\ell^1$-bounded Hulanicki–Reiter
condition, the uniform support-cardinality Hulanicki–Reiter condition, and uniform amenability are
equivalent. -/
theorem uniformAmenability_general_tfae
    {I : Type*} {G : I → Type*} [∀ i, Group (G i)] {S : ∀ i, Set (G i)}
    [∀ i, Fact (Subgroup.closure (S i) = ⊤)] (hS : ∀ i, (S i).Finite)
    (hL : ∃ L : ℝ, 0 < L ∧ ∀ i : I, ((S i).ncard : ℝ) ≤ L) :
    [HasUniformL1HulanickiReiter S,
      HasUniformSupportCardHulanickiReiter S,
      IsUniformlyAmenableFamily S].TFAE := by
  have h12 := HasUniformL1HulanickiReiter.hasUniformSupportCardHulanickiReiter (S := S)
  have h23 := HasUniformSupportCardHulanickiReiter.isUniformlyAmenableFamily hS
  have h31 := IsUniformlyAmenableFamily.hasUniformL1HulanickiReiter_of_bdd_ncard hS hL
  refine List.tfae_of_forall (b := IsUniformlyAmenableFamily S) ?_
  intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨fun h ↦ h23 (h12 h), h31⟩
  · exact ⟨h23, fun h ↦ h12 (h31 h)⟩
  · exact Iff.rfl

private lemma int_hasUniformL1HulanickiReiter :
    HasUniformL1HulanickiReiter
      (fun _ : ℕ ↦ ({Multiplicative.ofAdd (1 : ℤ)} : Set (Multiplicative ℤ))) := by
  classical
  rw [hasUniformL1HulanickiReiter_iff]
  intro ε hε
  let K : ℕ := ⌈2 / ε ^ 2⌉₊ + 1
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  have hK_bound : 2 * (K : ℝ)⁻¹ ≤ ε ^ 2 := by
    have h1 : 2 / ε ^ 2 ≤ (K : ℝ) := by
      dsimp [K]; push_cast; linarith [Nat.le_ceil (2 / ε ^ 2)]
    rw [← div_eq_mul_inv, div_le_iff₀ hK_pos]
    exact (div_le_iff₀' (sq_pos_of_pos hε)).mp h1
  have h2pos : 0 < (2 : ℝ≥0∞).toReal := by simp
  let emb : ℕ ↪ Multiplicative ℤ :=
    ⟨fun j ↦ Multiplicative.ofAdd (j : ℤ), fun _ _ h ↦ by
      exact_mod_cast Multiplicative.ofAdd.injective h⟩
  let A : Finset (Multiplicative ℤ) := (Finset.range K).map emb
  have hA_card : A.card = K := by simp [A]
  have hmemA : ∀ g : Multiplicative ℤ,
      g ∈ A ↔ ∃ j : ℕ, j < K ∧ g = Multiplicative.ofAdd (j : ℤ) :=
    fun g ↦ by
      simp only [A, Finset.mem_map, Finset.mem_range, emb]
      exact ⟨fun ⟨j, hj, hgj⟩ ↦ ⟨j, hj, hgj.symm⟩, fun ⟨j, hj, hgj⟩ ↦ ⟨j, hj, hgj.symm⟩⟩
  let c : ℝ := (√(K : ℝ))⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (Real.sqrt_pos.mpr hK_pos)
  have hc_sq : c ^ 2 = (K : ℝ)⁻¹ := by dsimp [c]; rw [inv_pow, Real.sq_sqrt hK_pos.le]
  let φ : Multiplicative ℤ → ℝ := fun g ↦ if g ∈ A then c else 0
  have hφ_mem : Memℓp φ 2 :=
    (memℓp_gen_iff h2pos).mpr (summable_of_ne_finset_zero (s := A) fun g hg ↦ by simp [φ, hg])
  let f₀ : lp (fun _ : Multiplicative ℤ ↦ ℂ) 2 := ofRealFun 2 φ hφ_mem
  have hf₀_unit : f₀ ∈ lpUnitNonneg (Multiplicative ℤ) 2 := by
    rw [ofRealFun_mem_lpUnitNonneg_iff]
    refine ⟨?_, fun g ↦ by dsimp [φ]; split_ifs <;> [exact hc_pos.le; exact le_rfl]⟩
    have hsq : ‖toLp φ hφ_mem‖ ^ (2 : ℝ≥0∞).toReal = 1 := by
      rw [lp.norm_rpow_eq_tsum h2pos, tsum_eq_sum (s := A) fun g hg ↦ by simp [φ, hg]]
      have hsumA : ∑ g ∈ A, ‖(toLp φ hφ_mem : Multiplicative ℤ → ℝ) g‖ ^ (2 : ℝ≥0∞).toReal =
          ∑ _g ∈ A, (K : ℝ)⁻¹ :=
        Finset.sum_congr rfl fun g hg ↦ by
          rw [toLp_apply, ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
          simp [φ, hg, hc_sq]
      rw [hsumA, Finset.sum_const, nsmul_eq_mul, hA_card, mul_inv_cancel₀ hK_pos.ne']
    rw [ENNReal.toReal_ofNat, Real.rpow_two] at hsq
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [lp.norm_nonneg' (toLp φ hφ_mem)])
  have hf₀_var : ∀ s ∈ ({Multiplicative.ofAdd (1 : ℤ)} : Set (Multiplicative ℤ)),
      ‖f₀ - rightTranslateLp 2 s f₀‖ ≤ ε := by
    intro s hs
    rw [Set.mem_singleton_iff] at hs; subst hs
    refine lp.norm_le_of_tsum_le h2pos hε.le ?_
    set s₀ : Multiplicative ℤ := Multiplicative.ofAdd (1 : ℤ)
    have hterm : ∀ g : Multiplicative ℤ,
        ‖(f₀ - rightTranslateLp 2 s₀ f₀) g‖ ^ (2 : ℝ≥0∞).toReal =
          (φ g - φ (g * s₀)) ^ 2 := fun g ↦ by
      simp only [f₀, lp.coeFn_sub, Pi.sub_apply, ofRealFun_apply, rightTranslateLp_apply,
        ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ENNReal.toReal_ofNat,
        Real.rpow_two, sq_abs]
    rw [tsum_congr hterm, ENNReal.toReal_ofNat, Real.rpow_two]
    let g₁ : Multiplicative ℤ := Multiplicative.ofAdd ((K - 1 : ℕ) : ℤ)
    let g₂ : Multiplicative ℤ := s₀⁻¹
    let E : Finset (Multiplicative ℤ) := {g₁, g₂}
    have hout : ∀ g : Multiplicative ℤ, g ∉ E → (φ g - φ (g * s₀)) ^ 2 = 0 := fun g hgE ↦ by
      simp only [E, Finset.mem_insert, Finset.mem_singleton, not_or] at hgE
      rcases hgE with ⟨hg1, hg2⟩
      have hiff : g ∈ A ↔ g * s₀ ∈ A := by
        rw [hmemA, hmemA]
        constructor
        · rintro ⟨j, hjK, rfl⟩
          have hj_ne : j ≠ K - 1 := fun h ↦ hg1 (by subst h; rfl)
          exact ⟨j + 1, by omega, rfl⟩
        · rintro ⟨m, hmK, hm_eq⟩
          have hm_ne : m ≠ 0 := fun h ↦ by
            subst h; simp only [Nat.cast_zero, ofAdd_zero] at hm_eq
            exact hg2 (eq_inv_of_mul_eq_one_left hm_eq)
          refine ⟨m - 1, by omega, ?_⟩
          have hm_succ : (m : ℤ) = ((m - 1 : ℕ) : ℤ) + 1 := by omega
          rw [hm_succ, ofAdd_add] at hm_eq
          exact mul_right_cancel hm_eq
      by_cases hgA : g ∈ A
      · simp [φ, hgA, hiff.mp hgA]
      · simp [φ, hgA, mt hiff.mpr hgA]
    rw [tsum_eq_sum (s := E) hout]
    have hpt : ∀ g ∈ E, (φ g - φ (g * s₀)) ^ 2 ≤ (K : ℝ)⁻¹ := fun g _ ↦ by
      have hnn : (0 : ℝ) ≤ (K : ℝ)⁻¹ := inv_nonneg.mpr hK_pos.le
      by_cases h1 : g ∈ A <;> by_cases h2 : g * s₀ ∈ A <;> simp [φ, h1, h2, hc_sq, hnn]
    calc
      ∑ g ∈ E, (φ g - φ (g * s₀)) ^ 2 ≤ ∑ _g ∈ E, (K : ℝ)⁻¹ := Finset.sum_le_sum hpt
      _ = (E.card : ℝ) * (K : ℝ)⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * (K : ℝ)⁻¹ := by
        refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hK_pos.le)
        exact_mod_cast (Finset.card_insert_le g₁ {g₂}).trans (by simp)
      _ ≤ ε ^ 2 := hK_bound
  have h1_mem : Memℓp (f₀ : Multiplicative ℤ → ℂ) 1 :=
    memℓp_one_of_support_finite _ (A.finite_toSet.subset fun g hg ↦ by
      rw [Function.mem_support] at hg; by_contra hgA
      rw [Finset.mem_coe] at hgA; exact hg (by simp [f₀, φ, hgA]))
  have h1_norm : ‖toLp (f₀ : Multiplicative ℤ → ℂ) h1_mem‖ = (K : ℝ) * c := by
    rw [norm_toLp_one h1_mem, tsum_eq_sum (s := A) fun g hg ↦ by simp [f₀, φ, hg]]
    have hsumA : ∑ g ∈ A, ‖(f₀ : Multiplicative ℤ → ℂ) g‖ = ∑ _g ∈ A, c :=
      Finset.sum_congr rfl fun g hg ↦ by
        simp [f₀, φ, hg, Real.norm_of_nonneg hc_pos.le]
    rw [hsumA, Finset.sum_const, nsmul_eq_mul, hA_card]
  exact ⟨(K : ℝ) * c, by positivity, fun _ ↦ f₀, fun _ ↦
    ⟨hf₀_unit, hf₀_var, h1_mem, h1_norm.le⟩⟩

/-- Concrete non-degenerate joint-hypothesis witness for `uniformAmenability_general_tfae` on an
infinite index family: for `I = ℕ`, `G _ = Multiplicative ℤ` (nontrivial infinite groups), and
`S _ = {ofAdd 1}`, the uniform $\ell^1$, uniform support-cardinality, and uniform amenability
conditions all hold simultaneously. -/
theorem exists_nondegenerate_general_tfae_witness :
    ∃ (I : Type) (_ : Infinite I) (G : I → Type) (_ : ∀ i, Group (G i))
      (S : ∀ i, Set (G i)) (_ : ∀ i, Fact (Subgroup.closure (S i) = ⊤)),
      (∀ i, Nontrivial (G i)) ∧
      (∀ i, (S i).Finite) ∧
      (∃ L : ℝ, 0 < L ∧ ∀ i : I, ((S i).ncard : ℝ) ≤ L) ∧
      HasUniformL1HulanickiReiter S ∧
      HasUniformSupportCardHulanickiReiter S ∧
      IsUniformlyAmenableFamily S := by
  let S : ∀ _ : ℕ, Set (Multiplicative ℤ) := fun _ ↦ {Multiplicative.ofAdd (1 : ℤ)}
  have hNontriv : ∀ n : ℕ, Nontrivial (Multiplicative ℤ) := fun _ ↦
    ⟨⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, fun h ↦ by
      have h' := Multiplicative.ofAdd.injective h; omega⟩⟩
  have hGen : ∀ n : ℕ, Fact (Subgroup.closure (S n) = ⊤) := fun _ ↦ by
    refine ⟨eq_top_iff.mpr fun g _ ↦ ?_⟩
    have hmem : Multiplicative.ofAdd (1 : ℤ) ∈ Subgroup.closure (S 0) :=
      Subgroup.subset_closure rfl
    have hz := Subgroup.zpow_mem _ hmem (Multiplicative.toAdd g)
    have heq : (Multiplicative.ofAdd (1 : ℤ)) ^ (Multiplicative.toAdd g) = g := by
      rw [← ofAdd_zsmul]; simp
    rwa [heq] at hz
  have hS : ∀ n : ℕ, (S n).Finite := fun _ ↦ Set.finite_singleton _
  have hL : ∃ L : ℝ, 0 < L ∧ ∀ n : ℕ, ((S n).ncard : ℝ) ≤ L :=
    ⟨1, zero_lt_one, fun _ ↦ by simp [S]⟩
  have htfae := @uniformAmenability_general_tfae _ _ _ S hGen hS hL
  have h1 : HasUniformL1HulanickiReiter S := int_hasUniformL1HulanickiReiter
  have h2 : HasUniformSupportCardHulanickiReiter S := (htfae.out 1 2).mp h1
  have h3 : IsUniformlyAmenableFamily S := (htfae.out 1 3).mp h1
  exact ⟨ℕ, inferInstance, fun _ ↦ Multiplicative ℤ, inferInstance, S, hGen,
    hNontriv, hS, hL, h1, h2, h3⟩

end MainTheoremGeneral

end Papers.arxiv_2208_04755

end
