module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aparajita Dasgupta, Anirudha Poria,
   "Localization Operators On Discrete Modulation Spaces", arXiv:2202.10791,
   https://arxiv.org/abs/2202.10791, DOI: https://doi.org/10.1007/s43037-023-00286-x. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_10791.ModulationBoundedness

import Mathlib.Analysis.Normed.Operator.Compact.Basic

/-!
# Compactness of Localization Operators on $M^p(\mathbb{Z}^n)$

This module formalizes Section 4.4 of `arXiv:2202.10791` (`main.tex:594-635`):
1. Finite-rank approximation lemmas for localization operators with finitely supported
   phase-space symbol modes and finitely supported window sequences.
2. Proposition 4.13 (`prop4_13_locOpMod_compact`, `main.tex:598-628`): compactness of
   $\mathfrak{L}^{g_1, g_2}_\varsigma : M^p(\mathbb{Z}^n) \to M^p(\mathbb{Z}^n)$ for
   $\varsigma \in M^1(\mathbb{Z}^n \times \mathbb{T}^n)$ and $g_1, g_2 \in M^1(\mathbb{Z}^n)$
   (valid for all $1 \le p \le \infty$, in particular $1 < p < \infty$).
3. Theorem 4.14 (`thm4_14_locOpMod_compact`, `main.tex:630-635`): compactness of
   $\mathfrak{L}^{g_1, g_2}_\varsigma : M^p(\mathbb{Z}^n) \to M^p(\mathbb{Z}^n)$ for
   $\varsigma \in M^1(\mathbb{Z}^n \times \mathbb{T}^n)$, $g_1 \in M^{p'}(\mathbb{Z}^n)$,
   and $g_2 \in M^p(\mathbb{Z}^n)$ (valid for all $1 \le p \le \infty$, in particular
   $1 < p < \infty$).

## Main declarations

* `Papers.arxiv_2202_10791.prop4_13_locOpMod_compact`: compactness for $M^1$ symbol and
  $M^1$ windows on $M^p(\mathbb{Z}^n)$.
* `Papers.arxiv_2202_10791.thm4_14_locOpMod_compact`: compactness for $M^1$ symbol and
  general $M^{p'}, M^p$ windows on $M^p(\mathbb{Z}^n)$.

## Source correspondence

* `main.tex` (`arXiv:2202.10791`):
  * Proposition 4.13 (`main.tex:598-628`).
  * Theorem 4.14 (`main.tex:630-635`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex MeasureTheory Filter
open scoped ComplexConjugate ENNReal NNReal InnerProductSpace Topology lp Pointwise

namespace Papers.arxiv_2202_10791

/-! ### 1. Finite-Support Density and Finite-Rank Operators -/

private def modSingleCompact (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : Lat n) : ModSpace n p :=
  (ModSpace.toEllP n p).symm
    ⟨fun j ↦ if j = k then 1 else 0,
      (memℓp_zero ((Set.finite_singleton k).subset fun j hj ↦ by
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff] at hj ⊢
        by_contra hne; simp [hne] at hj)).of_exponent_ge bot_le⟩

private lemma modSingleCompact_toEllP {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (k j : Lat n) :
    ModSpace.toEllP n p (modSingleCompact n p k) j = if j = k then 1 else 0 := by
  rw [modSingleCompact, LinearIsometryEquiv.apply_symm_apply]

private lemma eq_sum_modSingleCompact {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (S : Finset (Lat n))
    (x : ModSpace n p) (hx : ∀ k ∉ S, ModSpace.toEllP n p x k = 0) :
    x = ∑ k ∈ S, ModSpace.toEllP n p x k • modSingleCompact n p k := by
  classical
  apply (ModSpace.toEllP n p).injective
  ext j
  rw [map_sum, lp.coeFn_sum, Finset.sum_apply]
  have hterm : ∀ k : Lat n,
      ModSpace.toEllP n p (ModSpace.toEllP n p x k • modSingleCompact n p k) j =
        if k = j then ModSpace.toEllP n p x j else 0 := fun k ↦ by
    rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, modSingleCompact_toEllP]
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [hjk, Ne.symm hjk]
  simp_rw [hterm]
  by_cases hj : j ∈ S
  · rw [Finset.sum_ite_eq' S j (fun _ ↦ ModSpace.toEllP n p x j)]; simp [hj]
  · rw [Finset.sum_ite_eq' S j (fun _ ↦ ModSpace.toEllP n p x j)]; simp [hj, hx j hj]

private lemma modSpace_exists_finset_approx {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    (g : ModSpace n p) {ε : ℝ} (hε : 0 < ε) :
    ∃ (t : Finset (Lat n)) (g_fin : ModSpace n p),
      (∀ k ∉ t, ModSpace.toEllP n p g_fin k = 0) ∧ ‖g - g_fin‖ < ε := by
  classical
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  let f := ModSpace.toEllP n p g
  have hs : Summable fun k : Lat n ↦ ‖f k‖ ^ p.toReal := (lp.memℓp f).summable hpr
  have htail : Tendsto (fun t : Finset (Lat n) ↦
      (∑' k : Lat n, ‖f k‖ ^ p.toReal) - ∑ k ∈ t, ‖f k‖ ^ p.toReal) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := ∑' k : Lat n, ‖f k‖ ^ p.toReal)).sub hs.hasSum
  obtain ⟨t, ht_lt⟩ := (htail.eventually (gt_mem_nhds (Real.rpow_pos_of_pos hε p.toReal))).exists
  let gFun : Lat n → ℂ := fun k ↦ if k ∈ t then f k else 0
  have hg_mem : Memℓp gFun p :=
    (memℓp_zero (t.finite_toSet.subset fun k hk ↦ by
      simp only [Set.mem_ofPred_eq] at hk
      by_cases hkt : k ∈ t
      · exact hkt
      · exact False.elim (hk (by simp [gFun, hkt])))).of_exponent_ge bot_le
  let g_fin : ModSpace n p := (ModSpace.toEllP n p).symm ⟨gFun, hg_mem⟩
  refine ⟨t, g_fin, fun k hk ↦ ?_, ?_⟩
  · dsimp only [g_fin]; rw [LinearIsometryEquiv.apply_symm_apply]; simp [gFun, hk]
  · let d := ModSpace.toEllP n p (g - g_fin)
    have hd_norm : ‖g - g_fin‖ = ‖d‖ := ((ModSpace.toEllP n p).norm_map _).symm
    have hd_eq : ∀ k : Lat n, d k = if k ∈ t then 0 else f k := fun k ↦ by
      have hsub : d k = ModSpace.toEllP n p g k - ModSpace.toEllP n p g_fin k := by
        dsimp only [d]; rw [map_sub]; rfl
      have hgfin : ModSpace.toEllP n p g_fin k = gFun k := by
        dsimp only [g_fin]; rw [LinearIsometryEquiv.apply_symm_apply]
      rw [hsub, hgfin]
      change f k - gFun k = _
      by_cases hk : k ∈ t <;> simp [gFun, hk]
    let a : Lat n → ℝ := fun k ↦ if k ∈ t then ‖f k‖ ^ p.toReal else 0
    have ha_sum : Summable a := summable_of_ne_finset_zero (s := t) fun k hk ↦ by simp [a, hk]
    have ha_tsum : ∑' k : Lat n, a k = ∑ k ∈ t, ‖f k‖ ^ p.toReal :=
      (tsum_eq_sum fun k hk ↦ by simp [a, hk]).trans
        (Finset.sum_congr rfl fun k hk ↦ by simp [a, hk])
    have hpow_eq : (fun k : Lat n ↦ ‖d k‖ ^ p.toReal) = fun k ↦ ‖f k‖ ^ p.toReal - a k := by
      funext k; by_cases hk : k ∈ t <;> simp [hd_eq k, a, hk, hpr.ne']
    have hsum_lt : ∑' k : Lat n, ‖d k‖ ^ p.toReal < ε ^ p.toReal := by
      rw [hpow_eq, hs.tsum_sub ha_sum, ha_tsum]; exact ht_lt
    rw [hd_norm, lp.norm_eq_tsum_rpow hpr]
    calc (∑' k : Lat n, ‖d k‖ ^ p.toReal) ^ (1 / p.toReal)
        < (ε ^ p.toReal) ^ (1 / p.toReal) :=
          Real.rpow_lt_rpow (tsum_nonneg fun _ ↦ by positivity) hsum_lt (by positivity)
      _ = ε := by rw [← Real.rpow_mul hε.le, mul_one_div_cancel hpr.ne', Real.rpow_one]

private lemma toPhaseFun_eq_zero_of_fst_not_mem {n : ℕ} (s : Finset (Lat n × Lat n))
    (η : ModPhase n 1) (hs : ∀ q ∉ s, ModPhase.toEllP n 1 η q = 0)
    {m : Lat n} (hm : m ∉ s.image Prod.fst) (w : Torus n) :
    ModPhase.toPhaseFun η (m, w) = 0 := by
  rw [ModPhase.toPhaseFun_def]
  refine (tsum_congr fun r ↦ ?_).trans tsum_zero
  have hmr : (m, r) ∉ s := fun hmem ↦ hm (Finset.mem_image.mpr ⟨(m, r), hmem, rfl⟩)
  rw [hs (m, r) hmr, zero_mul]

private lemma locOpModGeneral_isCompactOperator_of_finset_right {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (s : Finset (Lat n × Lat n)) (η : ModPhase n 1)
    (hs : ∀ q ∉ s, ModPhase.toEllP n 1 η q = 0)
    (g₁ : ModSpace n (ENNReal.conjExponent p)) (t : Finset (Lat n)) (g₂ : ModSpace n p)
    (ht : ∀ j ∉ t, ModSpace.toEllP n p g₂ j = 0) :
    IsCompactOperator (locOpModGeneral η g₁ g₂) := by
  classical
  have : Fact (1 ≤ ENNReal.conjExponent p) := fact_one_le_conjExponent
  let S : Finset (Lat n) := s.image Prod.fst + t
  let W : Submodule ℂ (ModSpace n p) :=
    Submodule.span ℂ ((S.image (modSingleCompact n p) : Finset (ModSpace n p)) :
      Set (ModSpace n p))
  have hW_fin : Module.Finite ℂ W :=
    Module.Finite.iff_fg.mpr ⟨S.image (modSingleCompact n p), rfl⟩
  have hrange :
      LinearMap.range (locOpModGeneral η g₁ g₂ : ModSpace n p →ₗ[ℂ] ModSpace n p) ≤ W := by
    rintro _ ⟨f, rfl⟩
    have hsupp : ∀ k ∉ S, ModSpace.toEllP n p (locOpModGeneral η g₁ g₂ f) k = 0 := fun k hk ↦ by
      rw [locOpModGeneral_apply, locOpModGeneralFun_def]
      refine (tsum_congr fun m ↦ ?_).trans tsum_zero
      by_cases hm : m ∈ s.image Prod.fst
      · have hkm : k - m ∉ t := fun hmem ↦
          hk (Finset.mem_add.mpr ⟨m, hm, k - m, hmem, add_sub_cancel m k⟩)
        have hmod : ∀ w : Torus n, modFun w (transFun m (⇑(ModSpace.toEllP n p g₂))) k = 0 := by
          intro w; rw [modFun_apply, transFun_apply, ht (k - m) hkm, mul_zero]
        simp_rw [hmod, mul_zero, integral_zero]
      · have hph : ∀ w : Torus n, ModPhase.toPhaseFun η (m, w) = 0 := fun w ↦
          toPhaseFun_eq_zero_of_fst_not_mem s η hs hm w
        simp_rw [hph, zero_mul, integral_zero]
    change locOpModGeneral η g₁ g₂ f ∈ W
    rw [eq_sum_modSingleCompact S (locOpModGeneral η g₁ g₂ f) hsupp]
    refine Submodule.sum_mem W fun k hk ↦ W.smul_mem _ (Submodule.subset_span ?_)
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hk)
  have hfin : Module.Finite ℂ
      (LinearMap.range (locOpModGeneral η g₁ g₂ : ModSpace n p →ₗ[ℂ] ModSpace n p)) :=
    Submodule.finiteDimensional_of_le hrange
  exact LinearMap.HasFiniteRange.isCompactOperator (Module.Finite.iff_fg.mp hfin)

private lemma locOpModGeneral_isCompactOperator_of_finset_left {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    [Fact (1 ≤ ENNReal.conjExponent p)]
    (s : Finset (Lat n × Lat n)) (η : ModPhase n 1)
    (hs : ∀ q ∉ s, ModPhase.toEllP n 1 η q = 0)
    (t : Finset (Lat n)) (g₁ : ModSpace n (ENNReal.conjExponent p))
    (ht : ∀ j ∉ t, ModSpace.toEllP n (ENNReal.conjExponent p) g₁ j = 0)
    (g₂ : ModSpace n p) :
    IsCompactOperator (locOpModGeneral η g₁ g₂) := by
  classical
  let S : Finset (Lat n) := s.image Prod.fst + t
  let W : Submodule ℂ (ModSpace n p) := Submodule.span ℂ
    ((S.image (fun l ↦ locOpModGeneral η g₁ g₂ (modSingleCompact n p l)) :
      Finset (ModSpace n p)) : Set (ModSpace n p))
  have hW_fin : Module.Finite ℂ W :=
    Module.Finite.iff_fg.mpr
      ⟨S.image (fun l ↦ locOpModGeneral η g₁ g₂ (modSingleCompact n p l)), rfl⟩
  have hrange :
      LinearMap.range (locOpModGeneral η g₁ g₂ : ModSpace n p →ₗ[ℂ] ModSpace n p) ≤ W := by
    rintro _ ⟨f, rfl⟩
    let fFun : Lat n → ℂ := fun l ↦ if l ∈ S then ModSpace.toEllP n p f l else 0
    have hf_mem : Memℓp fFun p :=
      (memℓp_zero (S.finite_toSet.subset fun l hl ↦ by
        simp only [Set.mem_ofPred_eq] at hl
        by_cases hls : l ∈ S
        · exact hls
        · exact False.elim (hl (by simp [fFun, hls])))).of_exponent_ge bot_le
    let f_tr : ModSpace n p := (ModSpace.toEllP n p).symm ⟨fFun, hf_mem⟩
    have hf_tr_eq : ∀ l : Lat n,
        ModSpace.toEllP n p f_tr l = if l ∈ S then ModSpace.toEllP n p f l else 0 := fun l ↦ by
      dsimp only [f_tr]; rw [LinearIsometryEquiv.apply_symm_apply]
    have heq_op : locOpModGeneral η g₁ g₂ f = locOpModGeneral η g₁ g₂ f_tr := by
      apply (ModSpace.toEllP n p).injective
      ext k
      rw [locOpModGeneral_apply, locOpModGeneral_apply,
        locOpModGeneralFun_def, locOpModGeneralFun_def]
      refine tsum_congr fun m ↦ integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
      dsimp only
      by_cases hm : m ∈ s.image Prod.fst
      · have hstft : stftFun (⇑(ModSpace.toEllP n (ENNReal.conjExponent p) g₁))
            (⇑(ModSpace.toEllP n p f)) (m, w) =
            stftFun (⇑(ModSpace.toEllP n (ENNReal.conjExponent p) g₁))
              (⇑(ModSpace.toEllP n p f_tr)) (m, w) := by
          rw [stftFun_def, stftFun_def]
          refine tsum_congr fun l ↦ ?_
          by_cases hlm : l - m ∈ t
          · have hlS : l ∈ S := Finset.mem_add.mpr ⟨m, hm, l - m, hlm, add_sub_cancel m l⟩
            rw [hf_tr_eq]; simp [hlS]
          · rw [modFun_apply, transFun_apply, ht (l - m) hlm, mul_zero,
              map_zero, mul_zero, mul_zero]
        rw [hstft]
      · simp_rw [toPhaseFun_eq_zero_of_fst_not_mem s η hs hm w, zero_mul]
    change locOpModGeneral η g₁ g₂ f ∈ W
    rw [heq_op, eq_sum_modSingleCompact S f_tr (fun l hl ↦ by
      rw [hf_tr_eq]; simp [hl]), map_sum]
    refine Submodule.sum_mem W fun l hl ↦ ?_
    rw [map_smul]
    exact W.smul_mem _ (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hl)))
  have hfin : Module.Finite ℂ
      (LinearMap.range (locOpModGeneral η g₁ g₂ : ModSpace n p →ₗ[ℂ] ModSpace n p)) :=
    Submodule.finiteDimensional_of_le hrange
  exact LinearMap.HasFiniteRange.isCompactOperator (Module.Finite.iff_fg.mp hfin)

/-! ### 2. Compactness Theorems (`Prop 4.13` and `Thm 4.14`, `main.tex:594-635`) -/

/-- **Theorem 4.14** (`main.tex:630-635`): for $\varsigma \in M^1(\mathbb{Z}^n \times
\mathbb{T}^n)$, $g_1 \in M^{p'}(\mathbb{Z}^n)$, and $g_2 \in M^p(\mathbb{Z}^n)$ ($1 \le p \le
\infty$, in particular $1 < p < \infty$), the localization operator
$\mathfrak{L}^{g_1, g_2}_\varsigma : M^p(\mathbb{Z}^n) \to M^p(\mathbb{Z}^n)$ is compact. -/
theorem thm4_14_locOpMod_compact {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (ς : ModPhase n 1)
    (g₁ : ModSpace n (ENNReal.conjExponent p)) (g₂ : ModSpace n p) :
    IsCompactOperator (locOpModGeneral ς g₁ g₂) := by
  have : Fact (1 ≤ ENNReal.conjExponent p) := fact_one_le_conjExponent
  have hη : ∀ k : ℕ, ∃ (s : Finset (Lat n × Lat n)) (η : ModPhase n 1),
      (∀ q ∉ s, ModPhase.toEllP n 1 η q = 0) ∧ ‖ς - η‖ < (k + 1 : ℝ)⁻¹ := fun k ↦ by
    obtain ⟨s₀, η₀, hs₀, hlt₀⟩ := ModPhase.exists_finset_approx (p := 1) (by norm_num) ς
      (by positivity : 0 < (k + 1 : ℝ)⁻¹)
    have hm_eq : ModPhase.mono (Fact.out : (1 : ℝ≥0∞) ≤ 1) η₀ = η₀ := by
      apply (ModPhase.toEllP n 1).injective; ext q; rw [ModPhase.mono_toEllP]
    exact ⟨s₀, η₀, hs₀, by rwa [hm_eq] at hlt₀⟩
  choose s η hs hη_lt using hη
  have hnorm_η : ∀ k : ℕ, ‖η k‖ ≤ ‖ς‖ + 1 := fun k ↦ by
    have hle : ‖η k‖ ≤ ‖ς‖ + ‖ς - η k‖ := by
      calc ‖η k‖ = ‖ς - (ς - η k)‖ := by simp
        _ ≤ ‖ς‖ + ‖ς - η k‖ := norm_sub_le _ _
    have hk1 : (k + 1 : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
    linarith [hη_lt k]
  rcases eq_or_ne p ∞ with rfl | hp_top
  · have hq_top : ENNReal.conjExponent (∞ : ℝ≥0∞) ≠ ∞ := by
      have : (∞ : ℝ≥0∞).HolderConjugate (ENNReal.conjExponent ∞) :=
        ENNReal.HolderConjugate.conjExponent (by norm_num)
      have heq : ENNReal.conjExponent (∞ : ℝ≥0∞) = 1 :=
        ENNReal.HolderConjugate.unique ∞ (ENNReal.conjExponent ∞) 1
      rw [heq]; exact ENNReal.one_ne_top
    have hg₁ : ∀ k : ℕ, ∃ (t : Finset (Lat n)) (g₁_k : ModSpace n (ENNReal.conjExponent ∞)),
        (∀ j ∉ t, ModSpace.toEllP n (ENNReal.conjExponent ∞) g₁_k j = 0) ∧
          ‖g₁ - g₁_k‖ < (k + 1 : ℝ)⁻¹ := fun k ↦
      modSpace_exists_finset_approx hq_top g₁ (by positivity : 0 < (k + 1 : ℝ)⁻¹)
    choose t g₁_k ht hg₁_lt using hg₁
    have htend : Tendsto (fun k : ℕ ↦ locOpModGeneral (η k) (g₁_k k) g₂) atTop
        (𝓝 (locOpModGeneral ς g₁ g₂)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hzero : Tendsto (fun k : ℕ ↦
          (k + 1 : ℝ)⁻¹ * (‖g₁‖ * ‖g₂‖ + (‖ς‖ + 1) * ‖g₂‖)) atTop (𝓝 0) := by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const
          (‖g₁‖ * ‖g₂‖ + (‖ς‖ + 1) * ‖g₂‖)
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hzero
      have hsplit : locOpModGeneral (η k) (g₁_k k) g₂ - locOpModGeneral ς g₁ g₂ =
          -locOpModGeneral (ς - η k) g₁ g₂ - locOpModGeneral (η k) (g₁ - g₁_k k) g₂ := by
        rw [locOpModGeneral_sub_symbol, locOpModGeneral_sub_left]; abel
      rw [hsplit]
      calc ‖-locOpModGeneral (ς - η k) g₁ g₂ - locOpModGeneral (η k) (g₁ - g₁_k k) g₂‖
          ≤ ‖locOpModGeneral (ς - η k) g₁ g₂‖ + ‖locOpModGeneral (η k) (g₁ - g₁_k k) g₂‖ := by
            simpa [norm_neg] using norm_sub_le (-locOpModGeneral (ς - η k) g₁ g₂) _
        _ ≤ ‖ς - η k‖ * ‖g₁‖ * ‖g₂‖ + ‖η k‖ * ‖g₁ - g₁_k k‖ * ‖g₂‖ :=
            add_le_add (prop4_9_locOpMod _ _ _) (prop4_9_locOpMod _ _ _)
        _ ≤ (k + 1 : ℝ)⁻¹ * ‖g₁‖ * ‖g₂‖ + (‖ς‖ + 1) * (k + 1 : ℝ)⁻¹ * ‖g₂‖ := by
            gcongr
            · exact (hη_lt k).le
            · exact hnorm_η k
            · exact (hg₁_lt k).le
        _ = (k + 1 : ℝ)⁻¹ * (‖g₁‖ * ‖g₂‖ + (‖ς‖ + 1) * ‖g₂‖) := by ring
    exact isCompactOperator_of_tendsto htend (Eventually.of_forall fun k ↦
      locOpModGeneral_isCompactOperator_of_finset_left (s k) (η k) (hs k) (t k) (g₁_k k) (ht k) g₂)
  · have hg₂ : ∀ k : ℕ, ∃ (t : Finset (Lat n)) (g₂_k : ModSpace n p),
        (∀ j ∉ t, ModSpace.toEllP n p g₂_k j = 0) ∧ ‖g₂ - g₂_k‖ < (k + 1 : ℝ)⁻¹ := fun k ↦
      modSpace_exists_finset_approx hp_top g₂ (by positivity : 0 < (k + 1 : ℝ)⁻¹)
    choose t g₂_k ht hg₂_lt using hg₂
    have htend : Tendsto (fun k : ℕ ↦ locOpModGeneral (η k) g₁ (g₂_k k)) atTop
        (𝓝 (locOpModGeneral ς g₁ g₂)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hzero : Tendsto (fun k : ℕ ↦
          (k + 1 : ℝ)⁻¹ * (‖g₁‖ * ‖g₂‖ + (‖ς‖ + 1) * ‖g₁‖)) atTop (𝓝 0) := by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const
          (‖g₁‖ * ‖g₂‖ + (‖ς‖ + 1) * ‖g₁‖)
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hzero
      have hsplit : locOpModGeneral (η k) g₁ (g₂_k k) - locOpModGeneral ς g₁ g₂ =
          -locOpModGeneral (ς - η k) g₁ g₂ - locOpModGeneral (η k) g₁ (g₂ - g₂_k k) := by
        rw [locOpModGeneral_sub_symbol, locOpModGeneral_sub_right]; abel
      rw [hsplit]
      calc ‖-locOpModGeneral (ς - η k) g₁ g₂ - locOpModGeneral (η k) g₁ (g₂ - g₂_k k)‖
          ≤ ‖locOpModGeneral (ς - η k) g₁ g₂‖ + ‖locOpModGeneral (η k) g₁ (g₂ - g₂_k k)‖ := by
            simpa [norm_neg] using norm_sub_le (-locOpModGeneral (ς - η k) g₁ g₂) _
        _ ≤ ‖ς - η k‖ * ‖g₁‖ * ‖g₂‖ + ‖η k‖ * ‖g₁‖ * ‖g₂ - g₂_k k‖ :=
            add_le_add (prop4_9_locOpMod _ _ _) (prop4_9_locOpMod _ _ _)
        _ ≤ (k + 1 : ℝ)⁻¹ * ‖g₁‖ * ‖g₂‖ + (‖ς‖ + 1) * ‖g₁‖ * (k + 1 : ℝ)⁻¹ := by
            gcongr
            · exact (hη_lt k).le
            · exact hnorm_η k
            · exact (hg₂_lt k).le
        _ = (k + 1 : ℝ)⁻¹ * (‖g₁‖ * ‖g₂‖ + (‖ς‖ + 1) * ‖g₁‖) := by ring
    exact isCompactOperator_of_tendsto htend (Eventually.of_forall fun k ↦
      locOpModGeneral_isCompactOperator_of_finset_right (s k) (η k) (hs k) g₁ (t k) (g₂_k k) (ht k))

/-- **Proposition 4.13** (`main.tex:598-628`): for $\varsigma \in M^1(\mathbb{Z}^n \times
\mathbb{T}^n)$ and $g_1, g_2 \in M^1(\mathbb{Z}^n)$, the localization operator
$\mathfrak{L}^{g_1, g_2}_\varsigma : M^p(\mathbb{Z}^n) \to M^p(\mathbb{Z}^n)$ is compact
for every $1 \le p \le \infty$ (in particular $1 < p < \infty$). -/
theorem prop4_13_locOpMod_compact {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (ς : ModPhase n 1)
    (g₁ g₂ : ModSpace n 1) :
    IsCompactOperator (locOpMod (q := p) ς g₁ g₂) := by
  have : Fact (1 ≤ ENNReal.conjExponent p) := fact_one_le_conjExponent
  rw [locOpMod_one_eq_locOpModGeneral]
  exact thm4_14_locOpMod_compact ς _ _

end Papers.arxiv_2202_10791

end
