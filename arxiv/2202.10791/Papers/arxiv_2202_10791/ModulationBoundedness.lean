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

public import Papers.arxiv_2202_10791.LocalizationOpMp

import TauCeti.Analysis.Fourier.Monomial
import TauCeti.MeasureTheory.Integral.SchurTest

/-!
# Boundedness of Localization Operators on $M^p(\mathbb{Z}^n)$

Formalizes Section 4.3 of `arXiv:2202.10791v2` (`main.tex:511-567`) and an auxiliary
$M^p$-symbol / $M^1$-window boundedness theorem on $M^q(\mathbb{Z}^n)$:
1. `locOpModGeneral` and `prop4_9_locOpMod`: Proposition 4.10 (`pro4`, `eq52`, `main.tex:515-532`).
2. `locOpKernel`, `locOpKernelOp`, `prop4_10_locOpMod_schur`, and `locOpMod_eq_locOpKernelOp`:
   Proposition 4.11 and Remark 4.12 (`pro5`, `eq53`, `main.tex:536-567`).
3. `locOpMod` and `thm4_12_locOpMod`: auxiliary boundedness on $M^q(\mathbb{Z}^n)$ for
   $\varsigma \in M^p(\mathbb{Z}^n \times \mathbb{T}^n)$ and $g_1, g_2 \in M^1(\mathbb{Z}^n)$
   (Theorem 4.13 `th3` for $\varsigma \in L^1$, $g_1 \in \ell^2$, $g_2 \in M^p$ is formalized in
   `ModulationBoundednessL1.lean`).

## Source correspondence

* `main.tex` (`arXiv:2202.10791v2`):
  * Proposition 4.10 (`main.tex:515-532`, labels `pro4`, `eq52`).
  * Proposition 4.11 and Remark 4.12 (`main.tex:536-567`, labels `pro5`, `eq53`).
-/

public section

noncomputable section

open Complex MeasureTheory Filter
open scoped ComplexConjugate ENNReal NNReal InnerProductSpace Topology lp

namespace Papers.arxiv_2202_10791

/-! ### Shared Analytical Helpers -/

private lemma holderConjugate_two_two : (2 : ℝ≥0∞).HolderConjugate 2 :=
  ENNReal.HolderConjugate.of_toReal (by simp [Real.holderConjugate_iff]; norm_num)

private lemma conjExponent_one_eq : ENNReal.conjExponent (1 : ℝ≥0∞) = ∞ :=
  have : (1 : ℝ≥0∞).HolderConjugate (ENNReal.conjExponent 1) :=
    ENNReal.HolderConjugate.conjExponent le_rfl
  ENNReal.HolderConjugate.unique 1 (ENNReal.conjExponent 1) ∞

private lemma toEllP_norm_apply_le {n : ℕ} {r : ℝ≥0∞} [Fact (1 ≤ r)] (g : ModSpace n r)
    (k : Lat n) : ‖ModSpace.toEllP n r g k‖ ≤ ‖g‖ :=
  (lp.norm_apply_le_norm (zero_lt_one.trans_le (Fact.out : 1 ≤ r)).ne' _ k).trans_eq
    ((ModSpace.toEllP n r).norm_map g)

private lemma toEllP_enorm_apply_le {n : ℕ} {r : ℝ≥0∞} [Fact (1 ≤ r)] (g : ModSpace n r)
    (k : Lat n) : ‖ModSpace.toEllP n r g k‖ₑ ≤ ENNReal.ofReal ‖g‖ := by
  rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (toEllP_norm_apply_le g k)

private lemma modSpace_mono_toEllP {n : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p ≤ q) (g : ModSpace n p) (k : Lat n) :
    ModSpace.toEllP n q (ModSpace.mono hpq g) k = ModSpace.toEllP n p g k := by
  rw [ModSpace.toEllP_apply, ModSpace.mono_toDual, ModSpace.toEllP_apply]

private lemma modPhase_eq_of_toPhaseFun_eq {n : ℕ} {η₁ η₂ : ModPhase n 1}
    (h : ∀ m w, ModPhase.toPhaseFun η₁ (m, w) = ModPhase.toPhaseFun η₂ (m, w)) : η₁ = η₂ := by
  apply (ModPhase.toEllP n 1).injective; ext ⟨m, r⟩
  rw [← η₁.integral_toPhaseFun_mul_mFourier (m, r), ← η₂.integral_toPhaseFun_mul_mFourier (m, r)]
  simp_rw [h]

private lemma summable_of_tsum_enorm_lt_top {α β : Type*} {a : α → β → ℂ}
    (h : ∑' p : α × β, ‖a p.1 p.2‖ₑ < ∞) : Summable (Function.uncurry a) :=
  Summable.of_norm ((ENNReal.summable_toReal h.ne).congr fun p ↦ by
    rw [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)]; rfl)

private lemma integral_tsum_of_bound {n : ℕ} {α : Type*} [Countable α] {F : α → Torus n → ℂ}
    (hm : ∀ k, AEStronglyMeasurable (F k) volume) {b : α → ℝ} (hb0 : ∀ k, 0 ≤ b k)
    (hb : Summable b) (hle : ∀ k w, ‖F k w‖ ≤ b k) :
    (∑' k, ∫ w : Torus n, F k w) = ∫ w : Torus n, ∑' k, F k w := by
  have h1 : ∀ k, (∫⁻ w : Torus n, ‖F k w‖ₑ) ≤ ENNReal.ofReal (b k) := fun k ↦ by
    calc (∫⁻ w : Torus n, ‖F k w‖ₑ) ≤ ∫⁻ _ : Torus n, ENNReal.ofReal (b k) :=
          lintegral_mono fun w ↦ by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hle k w)
      _ = ENNReal.ofReal (b k) := by simp
  have hlt : (∑' k, ENNReal.ofReal (b k)) < ∞ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg hb0 hb]; exact ENNReal.ofReal_lt_top
  exact (integral_tsum hm ((tsum_le_tsum h1).trans_lt hlt).ne).symm

private lemma tsum_ell1_mul_le {n : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)] (u : ModSpace n 1)
    (v : ModSpace n q) (m : Lat n) :
    Summable fun j : Lat n ↦ ‖ModSpace.toEllP n 1 u (j - m)‖ * ‖ModSpace.toEllP n q v j‖ := by
  have hu : Summable fun j : Lat n ↦ ‖ModSpace.toEllP n 1 u (j - m)‖ :=
    ((Equiv.subRight m).summable_iff (f := fun r ↦ ‖ModSpace.toEllP n 1 u r‖)).mpr
      (by simpa using (lp.memℓp (ModSpace.toEllP n 1 u)).summable one_pos)
  exact (hu.mul_right ‖v‖).of_nonneg_of_le (fun _ ↦ by positivity) fun j ↦
    mul_le_mul_of_nonneg_left (toEllP_norm_apply_le v j) (norm_nonneg _)

private lemma eLpNorm_top_count_eq_iSup_of_eq {n : ℕ} {r : ℝ≥0∞} (hr : r = ∞) (f : Lat n → ℂ) :
    eLpNorm f r Measure.count = ⨆ j : Lat n, ‖f j‖ₑ := by
  subst hr; exact eLpNorm_top_count_eq_iSup f

private lemma tsum_enorm_ell1 {n : ℕ} (g : ModSpace n 1) :
    ∑' k : Lat n, ‖ModSpace.toEllP n 1 g k‖ₑ = ENNReal.ofReal ‖g‖ := by
  have h1 := eLpNorm_count_eq_ofReal_norm (ModSpace.toEllP n 1 g)
  rwa [eLpNorm_one_eq_lintegral_eNorm (measurable_of_countable _).aestronglyMeasurable,
    lintegral_count, (ModSpace.toEllP n 1).norm_map] at h1

private lemma tsum_enorm_ell1_sub {n : ℕ} (g : ModSpace n 1) (m : Lat n) :
    ∑' k : Lat n, ‖ModSpace.toEllP n 1 g (k - m)‖ₑ = ENNReal.ofReal ‖g‖ :=
  ((Equiv.subRight m).tsum_eq fun u ↦ ‖ModSpace.toEllP n 1 g u‖ₑ).trans (tsum_enorm_ell1 g)

/-- Standard basis vector $\delta_k \in M^p(\mathbb{Z}^n)$. -/
def modSingle (n : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : Lat n) : ModSpace n p :=
  (ModSpace.toEllP n p).symm
    ⟨fun j ↦ if j = k then 1 else 0, (memℓp_zero ((Set.finite_singleton k).subset fun j hj ↦ by
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff] at hj ⊢
      by_contra hne; simp [hne] at hj)).of_exponent_ge bot_le⟩

theorem modSingle_toEllP {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (k j : Lat n) :
    ModSpace.toEllP n p (modSingle n p k) j = if j = k then 1 else 0 := by
  rw [modSingle, LinearIsometryEquiv.apply_symm_apply]

private def modSpaceConj {n : ℕ} {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : r ≠ ∞)
    (h : ModSpace n r) : ModSpace n r :=
  have hr_pos : 0 < r.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ r)).ne' hr
  (ModSpace.toEllP n r).symm ⟨fun k ↦ conj (ModSpace.toEllP n r h k),
    memℓp_gen (by simpa using (lp.memℓp (ModSpace.toEllP n r h)).summable hr_pos)⟩

private lemma modSpaceConj_toEllP {n : ℕ} {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : r ≠ ∞)
    (h : ModSpace n r) (k : Lat n) :
    ModSpace.toEllP n r (modSpaceConj hr h) k = conj (ModSpace.toEllP n r h k) := by
  rw [modSpaceConj, LinearIsometryEquiv.apply_symm_apply]

private lemma norm_modSpaceConj {n : ℕ} {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr : r ≠ ∞)
    (h : ModSpace n r) : ‖modSpaceConj hr h‖ = ‖h‖ := by
  have hr_pos : 0 < r.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ r)).ne' hr
  rw [← (ModSpace.toEllP n r).norm_map h, ← (ModSpace.toEllP n r).norm_map (modSpaceConj hr h),
    lp.norm_eq_tsum_rpow hr_pos, lp.norm_eq_tsum_rpow hr_pos]
  simp only [modSpaceConj_toEllP, Complex.norm_conj]

private lemma holder_converse_memℓp_and_norm {n : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    [Fact (1 ≤ ENNReal.conjExponent q)] (B : ModSpace n (ENNReal.conjExponent q) → ℂ)
    (hadd : ∀ h₁ h₂, B (h₁ + h₂) = B h₁ + B h₂) (hsmul : ∀ (c : ℂ) h, B (c • h) = conj c * B h)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ h, ‖B h‖ ≤ C * ‖h‖) :
    let u : Lat n → ℂ := fun k ↦ B (modSingle n (ENNReal.conjExponent q) k)
    Memℓp u q ∧ (∀ hmem : Memℓp u q, ‖(⟨u, hmem⟩ : ellP n q)‖ ≤ C) ∧
      (q ≠ 1 → ∀ (hmem : Memℓp u q) (h : ModSpace n (ENNReal.conjExponent q)),
        ModSpace.pairing ((ModSpace.toEllP n q).symm ⟨u, hmem⟩) h = B h) := by
  let q' := ENNReal.conjExponent q; let u : Lat n → ℂ := fun k ↦ B (modSingle n q' k)
  rcases eq_or_ne q 1 with rfl | hq_ne1
  · have hB_sum : ∀ (s : Finset (Lat n)) (c : Lat n → ℂ),
        B (∑ k ∈ s, c k • modSingle n q' k) = ∑ k ∈ s, conj (c k) * u k := fun s c ↦ by
      classical
      induction s using Finset.induction_on with
      | empty => simpa using hsmul 0 0
      | @insert a s ha ih => rw [Finset.sum_insert ha, hadd, hsmul, ih, Finset.sum_insert ha]
    have hsingle_sum : ∀ (s : Finset (Lat n)) (c : Lat n → ℂ) (j : Lat n),
        ModSpace.toEllP n q' (∑ k ∈ s, c k • modSingle n q' k) j = if j ∈ s then c j else 0 := by
      intro s c j; classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, map_add, map_smul, lp.coeFn_add, lp.coeFn_smul,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, modSingle_toEllP, ih]
        by_cases hja : j = a <;> simp [hja, ha]
    have hfin_le : ∀ s : Finset (Lat n), ∑ k ∈ s, ‖u k‖ ≤ C := fun s ↦ by
      classical
      let c : Lat n → ℂ := fun k ↦ if u k ≠ 0 then u k / (‖u k‖ : ℂ) else 0
      let h : ModSpace n q' := ∑ k ∈ s, c k • modSingle n q' k
      have hh_norm : ‖h‖ ≤ 1 := by
        rw [← ENNReal.ofReal_le_ofReal_iff zero_le_one, ENNReal.ofReal_one,
          ← (ModSpace.toEllP n q').norm_map, ← eLpNorm_count_eq_ofReal_norm,
          eLpNorm_top_count_eq_iSup_of_eq conjExponent_one_eq]
        refine iSup_le fun j ↦ ?_; rw [← ofReal_norm, hsingle_sum]; split_ifs
        · by_cases hu : u j = 0
          · simp [c, hu]
          · simp [c, hu, Complex.norm_real]
        · simp
      have hBh : B h = ((∑ k ∈ s, ‖u k‖ : ℝ) : ℂ) := by
        rw [hB_sum, Complex.ofReal_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hu : u k = 0
        · simp [c, hu]
        · simp only [c, ne_eq, hu, not_false_eq_true, ↓reduceIte, map_div₀, Complex.conj_ofReal]
          rw [div_mul_eq_mul_div, mul_comm (conj (u k)), Complex.mul_conj,
            Complex.normSq_eq_norm_sq, Complex.ofReal_pow, sq,
            mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hu))]
      calc ∑ k ∈ s, ‖u k‖ = ‖B h‖ := by
            rw [hBh, Complex.norm_real,
              Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
        _ ≤ C * ‖h‖ := hbound h
        _ ≤ C := (mul_le_mul_of_nonneg_left hh_norm hC).trans_eq (mul_one C)
    have hmem : Memℓp u 1 := (memℓp_gen_iff (by norm_num)).mpr
      (by simpa using summable_of_sum_le (fun _ ↦ norm_nonneg _) hfin_le)
    refine ⟨hmem, fun _ ↦ ?_, fun hne ↦ absurd rfl hne⟩
    rw [lp.norm_eq_tsum_rpow (by norm_num)]
    simpa using Real.tsum_le_of_sum_le (fun _ ↦ norm_nonneg _) hfin_le
  · have : q.HolderConjugate q' := ENNReal.HolderConjugate.conjExponent Fact.out
    have : q'.HolderConjugate q := this.symm
    have hinv := ENNReal.HolderConjugate.inv_add_inv_eq_one q q'
    have hq'_top : q' ≠ ∞ := fun h2 ↦ by
      rw [h2, ENNReal.inv_top, add_zero] at hinv; exact hq_ne1 (ENNReal.inv_eq_one.mp hinv)
    have hconj_add : ∀ h₁ h₂, modSpaceConj hq'_top (h₁ + h₂) =
        modSpaceConj hq'_top h₁ + modSpaceConj hq'_top h₂ := fun _ _ ↦
      (ModSpace.toEllP n q').injective
        (by ext k; simp only [modSpaceConj_toEllP, map_add, lp.coeFn_add, Pi.add_apply])
    have hconj_smul : ∀ (c : ℂ) h, modSpaceConj hq'_top (c • h) =
        conj c • modSpaceConj hq'_top h := fun _ _ ↦
      (ModSpace.toEllP n q').injective (by
        ext k; simp only [modSpaceConj_toEllP, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
          map_mul])
    have hconj_idem : ∀ h, modSpaceConj hq'_top (modSpaceConj hq'_top h) = h := fun _ ↦
      (ModSpace.toEllP n q').injective
        (by ext k; simp only [modSpaceConj_toEllP, starRingEnd_self_apply])
    have hconj_single : ∀ k, modSpaceConj hq'_top (modSingle n q' k) = modSingle n q' k := fun _ ↦
      (ModSpace.toEllP n q').injective (by
        ext j; simp only [modSpaceConj_toEllP, modSingle_toEllP]; split_ifs <;> simp)
    let L : StrongDual ℂ (ModSpace n q') := LinearMap.mkContinuous
      { toFun := fun h ↦ B (modSpaceConj hq'_top h)
        map_add' := fun h₁ h₂ ↦ by rw [hconj_add, hadd]
        map_smul' := fun c h ↦ by rw [hconj_smul, hsmul, starRingEnd_self_apply]; rfl }
      C fun h ↦ by
        change ‖B (modSpaceConj hq'_top h)‖ ≤ C * ‖h‖
        rw [← norm_modSpaceConj hq'_top h]; exact hbound _
    let u₀ : ModSpace n q := (ModSpace.toDualEquiv n (p := q') (q := q) hq'_top).symm L
    have hu₀_eq : ∀ k : Lat n, ModSpace.toEllP n q u₀ k = u k := fun k ↦ by
      calc ModSpace.toEllP n q u₀ k
          = ∑' j : Lat n, ModSpace.toEllP n q u₀ j * ModSpace.toEllP n q' (modSingle n q' k) j := by
            rw [tsum_eq_single k (fun j hj ↦ by rw [modSingle_toEllP]; simp [hj])]
            rw [modSingle_toEllP]; simp
        _ = ModSpace.toDualEquiv n hq'_top u₀ (modSingle n q' k) :=
            (ModSpace.toDualEquiv_apply hq'_top u₀ (modSingle n q' k)).symm
        _ = u k := by
            rw [LinearIsometryEquiv.apply_symm_apply]
            change B (modSpaceConj hq'_top (modSingle n q' k)) = u k; rw [hconj_single]
    have hmem : Memℓp u q := by
      rw [show u = ⇑(ModSpace.toEllP n q u₀) from funext fun k ↦ (hu₀_eq k).symm]
      exact lp.memℓp _
    refine ⟨hmem, fun hmem' ↦ ?_, fun _ hmem' h ↦ ?_⟩
    · have heq : (⟨u, hmem'⟩ : ellP n q) = ModSpace.toEllP n q u₀ := by ext k; exact (hu₀_eq k).symm
      rw [heq, (ModSpace.toEllP n q).norm_map,
        (ModSpace.toDualEquiv n (p := q') (q := q) hq'_top).symm.norm_map]
      exact LinearMap.mkContinuous_norm_le _ hC _
    · have heq : (ModSpace.toEllP n q).symm ⟨u, hmem'⟩ = u₀ :=
        (ModSpace.toEllP n q).injective (by
          ext k; rw [LinearIsometryEquiv.apply_symm_apply]; exact (hu₀_eq k).symm)
      rw [heq, ModSpace.pairing_def]
      calc ∑' k : Lat n, ModSpace.toEllP n q u₀ k * conj (ModSpace.toEllP n q' h k)
          = ModSpace.toDualEquiv n hq'_top u₀ (modSpaceConj hq'_top h) := by
            rw [ModSpace.toDualEquiv_apply]; exact tsum_congr fun k ↦ by rw [modSpaceConj_toEllP]
        _ = B h := by
            rw [LinearIsometryEquiv.apply_symm_apply]
            change B (modSpaceConj hq'_top (modSpaceConj hq'_top h)) = B h; rw [hconj_idem]

/-- Bounded linear operator on $M^p(\mathbb{Z}^n)$ induced by a bounded sesquilinear form. -/
def modOpOfForm {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ ENNReal.conjExponent p)]
    (B : ModSpace n p → ModSpace n (ENNReal.conjExponent p) → ℂ)
    (hadd_f : ∀ f₁ f₂ h, B (f₁ + f₂) h = B f₁ h + B f₂ h)
    (hsmul_f : ∀ (c : ℂ) f h, B (c • f) h = c * B f h)
    (hadd_h : ∀ f h₁ h₂, B f (h₁ + h₂) = B f h₁ + B f h₂)
    (hsmul_h : ∀ (c : ℂ) f h, B f (c • h) = conj c * B f h)
    (C : ℝ) (hC : 0 ≤ C) (hb : ∀ f h, ‖B f h‖ ≤ C * ‖f‖ * ‖h‖) :
    ModSpace n p →L[ℂ] ModSpace n p :=
  let q' := ENNReal.conjExponent p
  have hmem : ∀ f, Memℓp (fun k ↦ B f (modSingle n q' k)) p ∧
      (∀ hm : Memℓp (fun k ↦ B f (modSingle n q' k)) p,
        ‖(⟨fun k ↦ B f (modSingle n q' k), hm⟩ : ellP n p)‖ ≤ C * ‖f‖) := fun f ↦
    let hc := holder_converse_memℓp_and_norm (B f) (hadd_h f) (fun c h ↦ hsmul_h c f h)
      (C * ‖f‖) (mul_nonneg hC (norm_nonneg f)) (hb f)
    ⟨hc.1, hc.2.1⟩
  let L : ModSpace n p →ₗ[ℂ] ModSpace n p :=
    { toFun := fun f ↦ (ModSpace.toEllP n p).symm ⟨fun k ↦ B f (modSingle n q' k), (hmem f).1⟩
      map_add' := fun f₁ f₂ ↦ by
        apply (ModSpace.toEllP n p).injective; ext k
        conv_lhs => rw [LinearIsometryEquiv.apply_symm_apply]
        conv_rhs => rw [map_add, lp.coeFn_add, Pi.add_apply,
          LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]
        exact hadd_f f₁ f₂ _
      map_smul' := fun c f ↦ by
        apply (ModSpace.toEllP n p).injective; ext k
        conv_lhs => rw [LinearIsometryEquiv.apply_symm_apply]
        conv_rhs => rw [RingHom.id_apply, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
          LinearIsometryEquiv.apply_symm_apply]
        exact hsmul_f c f _ }
  L.mkContinuous C fun f ↦ by
    change ‖(ModSpace.toEllP n p).symm ⟨fun k ↦ B f (modSingle n q' k), (hmem f).1⟩‖ ≤ _
    rw [(ModSpace.toEllP n p).symm.norm_map]; exact (hmem f).2 _

theorem modOpOfForm_apply_single {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    [Fact (1 ≤ ENNReal.conjExponent p)]
    (B : ModSpace n p → ModSpace n (ENNReal.conjExponent p) → ℂ)
    (hadd_f hsmul_f hadd_h hsmul_h C hC hb) (f : ModSpace n p) (k : Lat n) :
    ModSpace.toEllP n p (modOpOfForm B hadd_f hsmul_f hadd_h hsmul_h C hC hb f) k =
      B f (modSingle n (ENNReal.conjExponent p) k) := by
  rw [modOpOfForm, LinearMap.mkContinuous_apply]
  change ModSpace.toEllP n p ((ModSpace.toEllP n p).symm _) k = _
  rw [LinearIsometryEquiv.apply_symm_apply]

theorem modOpOfForm_norm_le {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    [Fact (1 ≤ ENNReal.conjExponent p)]
    (B : ModSpace n p → ModSpace n (ENNReal.conjExponent p) → ℂ)
    (hadd_f hsmul_f hadd_h hsmul_h C hC hb) :
    ‖modOpOfForm B hadd_f hsmul_f hadd_h hsmul_h C hC hb‖ ≤ C := by
  rw [modOpOfForm]; exact LinearMap.mkContinuous_norm_le _ hC _

theorem modOpOfForm_pairing_of_ne_one {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    [Fact (1 ≤ ENNReal.conjExponent p)]
    (B : ModSpace n p → ModSpace n (ENNReal.conjExponent p) → ℂ)
    (hadd_f hsmul_f hadd_h hsmul_h C hC hb) (hp : p ≠ 1) (f : ModSpace n p)
    (h : ModSpace n (ENNReal.conjExponent p)) :
    ModSpace.pairing (modOpOfForm B hadd_f hsmul_f hadd_h hsmul_h C hC hb f) h = B f h := by
  have hc := holder_converse_memℓp_and_norm (B f) (hadd_h f) (fun c w ↦ hsmul_h c f w)
    (C * ‖f‖) (mul_nonneg hC (norm_nonneg f)) (hb f)
  have hloc : modOpOfForm B hadd_f hsmul_f hadd_h hsmul_h C hC hb f =
      (ModSpace.toEllP n p).symm ⟨fun k ↦ B f (modSingle n (ENNReal.conjExponent p) k), hc.1⟩ := by
    apply (ModSpace.toEllP n p).injective; ext k
    rw [modOpOfForm_apply_single, LinearIsometryEquiv.apply_symm_apply]
  rw [hloc]; exact hc.2.2 hp hc.1 h

/-! ### 1. General-Window Boundedness on $M^p(\mathbb{Z}^n)$ (`pro4`, `eq52`) -/

theorem stftFun_mod_summable_of_holder {n : ℕ} {q₁ q₂ : ℝ≥0∞}
    [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)] [q₁.HolderConjugate q₂]
    (g : ModSpace n q₁) (f : ModSpace n q₂) (m : Lat n) :
    Summable fun k : Lat n ↦
      ‖ModSpace.toEllP n q₂ f k * conj (ModSpace.toEllP n q₁ g (k - m))‖ := by
  have : q₂.HolderConjugate q₁ := ENNReal.HolderConjugate.symm
  have hint := MeasureTheory.MemLp.integrable_mul
    (Lp.memLp (ellPEquivLpCount n q₂ (ModSpace.toEllP n q₂ f)))
    (Lp.memLp (ellPEquivLpCount n q₁ (ModSpace.toEllP n q₁ (ModSpace.transOp n m g))))
  refine (integrable_count_iff.mp hint).congr fun k ↦ ?_
  simp [ellPEquivLpCount_apply, ModSpace.toEllP_transOp, transOp_apply]

/-- Hölder estimate for the discrete STFT (`main.tex:522`, label `eq52`). -/
theorem stftFun_mod_norm_le {n : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] (g : ModSpace n q) (f : ModSpace n p) (m : Lat n) (w : Torus n) :
    ‖stftFun (⇑(ModSpace.toEllP n q g)) (⇑(ModSpace.toEllP n p f)) (m, w)‖ ≤ ‖f‖ * ‖g‖ := by
  have heq : stftFun (⇑(ModSpace.toEllP n q g)) (⇑(ModSpace.toEllP n p f)) (m, w) =
      ModSpace.pairing f (ModSpace.modOp n w (ModSpace.transOp n m g)) := by
    rw [stftFun_def, ModSpace.pairing_def]
    exact tsum_congr fun k ↦ by
      rw [ModSpace.toEllP_modOp, modOp_apply, ModSpace.toEllP_transOp, transOp_apply,
        modFun_apply, transFun_apply]
  rw [heq]
  calc ‖ModSpace.pairing f (ModSpace.modOp n w (ModSpace.transOp n m g))‖
      ≤ ‖f‖ * ‖ModSpace.modOp n w (ModSpace.transOp n m g)‖ := ModSpace.norm_pairing_le _ _
    _ = ‖f‖ * ‖g‖ := by rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]

theorem stftFun_mod_add_left {n : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [q.HolderConjugate p] (g : ModSpace n q) (f₁ f₂ : ModSpace n p) (m : Lat n) (w : Torus n) :
    stftFun (⇑(ModSpace.toEllP n q g)) (⇑(ModSpace.toEllP n p (f₁ + f₂))) (m, w) =
      stftFun (⇑(ModSpace.toEllP n q g)) (⇑(ModSpace.toEllP n p f₁)) (m, w) +
        stftFun (⇑(ModSpace.toEllP n q g)) (⇑(ModSpace.toEllP n p f₂)) (m, w) := by
  have hs : ∀ f : ModSpace n p, Summable fun k : Lat n ↦
      ModSpace.toEllP n p f k * conj (ModSpace.toEllP n q g (k - m)) *
        UnitAddTorus.mFourier (-k) w := fun f ↦
    Summable.of_norm ((stftFun_mod_summable_of_holder g f m).congr fun k ↦ by
      conv_rhs => rw [norm_mul, UnitAddTorus.norm_mFourier_apply, mul_one])
  rw [stftFun_apply, stftFun_apply, stftFun_apply, ← (hs f₁).tsum_add (hs f₂)]
  exact tsum_congr fun k ↦ by rw [map_add, lp.coeFn_add, Pi.add_apply]; ring

theorem stftFun_mod_smul_left {n : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (c : ℂ) (g : ModSpace n q) (f : ModSpace n p) (m : Lat n) (w : Torus n) :
    stftFun (⇑(ModSpace.toEllP n q g)) (⇑(ModSpace.toEllP n p (c • f))) (m, w) =
      c * stftFun (⇑(ModSpace.toEllP n q g)) (⇑(ModSpace.toEllP n p f)) (m, w) := by
  rw [stftFun_apply, stftFun_apply, ← tsum_mul_left]
  exact tsum_congr fun k ↦ by rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]; ring

private lemma stftFun_mod_sub_window {n : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] (g₁ g₂ : ModSpace n q) (f : ModSpace n p) (m : Lat n) (w : Torus n) :
    stftFun (⇑(ModSpace.toEllP n q (g₁ - g₂))) (⇑(ModSpace.toEllP n p f)) (m, w) =
      stftFun (⇑(ModSpace.toEllP n q g₁)) (⇑(ModSpace.toEllP n p f)) (m, w) -
        stftFun (⇑(ModSpace.toEllP n q g₂)) (⇑(ModSpace.toEllP n p f)) (m, w) := by
  have hs : ∀ g : ModSpace n q, Summable fun k : Lat n ↦
      ModSpace.toEllP n p f k * conj (ModSpace.toEllP n q g (k - m)) *
        UnitAddTorus.mFourier (-k) w := fun g ↦
    Summable.of_norm ((stftFun_mod_summable_of_holder g f m).congr fun k ↦ by
      conv_rhs => rw [norm_mul, UnitAddTorus.norm_mFourier_apply, mul_one])
  rw [stftFun_apply, stftFun_apply, stftFun_apply, ← (hs g₁).tsum_sub (hs g₂)]
  exact tsum_congr fun k ↦ by rw [map_sub, lp.coeFn_sub, Pi.sub_apply, map_sub]; ring

private def phaseSliceNorm {n : ℕ} (ς : ModPhase n 1) (m : Lat n) : ℝ :=
  ∫ w : Torus n, ‖ModPhase.toPhaseFun ς (m, w)‖

private lemma phaseSliceNorm_nonneg {n : ℕ} (ς : ModPhase n 1) (m : Lat n) :
    0 ≤ phaseSliceNorm ς m := integral_nonneg fun _ ↦ norm_nonneg _

private lemma tsum_phaseSliceNorm_le {n : ℕ} (ς : ModPhase n 1) :
    Summable (phaseSliceNorm ς) ∧ ∑' m : Lat n, phaseSliceNorm ς m ≤ ‖ς‖ := by
  have h1 := ς.eLpNorm_one_toPhaseFun_le
  rw [eLpNorm_one_eq_lintegral_eNorm ς.toPhaseFun_aestronglyMeasurable,
    lintegral_phaseMeas ς.toPhaseFun_continuous.measurable.eNorm] at h1
  have henn : ∑' m : Lat n, ENNReal.ofReal (phaseSliceNorm ς m) ≤ ENNReal.ofReal ‖ς‖ := by
    refine (tsum_congr fun m ↦ ?_).trans_le h1
    have hae : AEStronglyMeasurable (fun w : Torus n ↦ ModPhase.toPhaseFun ς (m, w)) volume :=
      (ς.toPhaseFun_continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    rw [phaseSliceNorm, integral_norm_eq_lintegral_eNorm hae,
      ENNReal.ofReal_toReal (ς.toPhaseFun_integrable_slice m).2.ne]
  have hsum : Summable (phaseSliceNorm ς) :=
    (ENNReal.summable_toReal (henn.trans_lt ENNReal.ofReal_lt_top).ne).congr fun m ↦
      ENNReal.toReal_ofReal (phaseSliceNorm_nonneg ς m)
  refine ⟨hsum, ?_⟩
  rwa [← ENNReal.ofReal_le_ofReal_iff (norm_nonneg ς),
    ENNReal.ofReal_tsum_of_nonneg (phaseSliceNorm_nonneg ς) hsum]

private lemma tsum_ofReal_phaseSliceNorm_le {n : ℕ} (ς : ModPhase n 1) :
    ∑' m : Lat n, ENNReal.ofReal (phaseSliceNorm ς m) ≤ ENNReal.ofReal ‖ς‖ := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (phaseSliceNorm_nonneg ς) (tsum_phaseSliceNorm_le ς).1]
  exact ENNReal.ofReal_le_ofReal (tsum_phaseSliceNorm_le ς).2

private lemma phase_ell1_double_tsum_enorm_lt_top {n : ℕ} {b : Lat n → Lat n → ℂ}
    (ς : ModPhase n 1) (g : ModSpace n 1) (C : ℝ) (hC : 0 ≤ C)
    (hle : ∀ m k, ‖b m k‖ ≤ C * phaseSliceNorm ς m * ‖ModSpace.toEllP n 1 g (k - m)‖) :
    ∑' mk : Lat n × Lat n, ‖b mk.1 mk.2‖ₑ < ∞ := by
  have hen : ∀ m k, ‖b m k‖ₑ ≤ ENNReal.ofReal C *
      (ENNReal.ofReal (phaseSliceNorm ς m) * ‖ModSpace.toEllP n 1 g (k - m)‖ₑ) := fun m k ↦ by
    rw [← ofReal_norm]
    refine (ENNReal.ofReal_le_ofReal (hle m k)).trans_eq ?_
    rw [ENNReal.ofReal_mul (mul_nonneg hC (phaseSliceNorm_nonneg ς m)),
      ENNReal.ofReal_mul hC, ofReal_norm, mul_assoc]
  calc ∑' mk : Lat n × Lat n, ‖b mk.1 mk.2‖ₑ
      = ∑' m : Lat n, ∑' k : Lat n, ‖b m k‖ₑ := tsum_prod'
    _ ≤ ENNReal.ofReal C * ∑' m : Lat n, ENNReal.ofReal (phaseSliceNorm ς m) *
          ENNReal.ofReal ‖g‖ := by
        rw [← ENNReal.tsum_mul_left]; refine tsum_le_tsum fun m ↦ ?_
        rw [← tsum_enorm_ell1_sub g m, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
        exact tsum_le_tsum (hen m)
    _ ≤ ENNReal.ofReal C * (ENNReal.ofReal ‖ς‖ * ENNReal.ofReal ‖g‖) := by
        rw [ENNReal.tsum_mul_right]; gcongr; exact tsum_ofReal_phaseSliceNorm_le ς
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)

private lemma phaseFun_mul_stft_pair_integrable {n : ℕ} {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [q.HolderConjugate p]
    (ς : ModPhase n 1) (g₁ : ModSpace n q) (g₂ : ModSpace n p)
    (f : ModSpace n p) (h : ModSpace n q) (m : Lat n) :
    Integrable (fun w : Torus n ↦ ModPhase.toPhaseFun ς (m, w) *
      stftFun (⇑(ModSpace.toEllP n q g₁)) (⇑(ModSpace.toEllP n p f)) (m, w) *
      conj (stftFun (⇑(ModSpace.toEllP n p g₂)) (⇑(ModSpace.toEllP n q h)) (m, w))) volume := by
  have : p.HolderConjugate q := ENNReal.HolderConjugate.symm
  have h1 : Continuous fun w : Torus n ↦ ModPhase.toPhaseFun ς (m, w) :=
    ς.toPhaseFun_continuous.comp (continuous_const.prodMk continuous_id)
  have h2 : Continuous fun w : Torus n ↦
      stftFun (⇑(ModSpace.toEllP n q g₁)) (⇑(ModSpace.toEllP n p f)) (m, w) := by
    let F := fourierZn fun j ↦ ModSpace.toEllP n p f j * conj (ModSpace.toEllP n q g₁ (j - m))
    have hF : (fun w ↦ stftFun (⇑(ModSpace.toEllP n q g₁)) (⇑(ModSpace.toEllP n p f)) (m, w)) =
        F := funext fun w ↦ stftFun_eq_fourierZn _ _ m w
    rw [hF]; exact continuous_fourierZn (stftFun_mod_summable_of_holder g₁ f m)
  have h3 : Continuous fun w : Torus n ↦
      conj (stftFun (⇑(ModSpace.toEllP n p g₂)) (⇑(ModSpace.toEllP n q h)) (m, w)) := by
    let F := fourierZn fun j ↦ ModSpace.toEllP n q h j * conj (ModSpace.toEllP n p g₂ (j - m))
    have hF : (fun w ↦ stftFun (⇑(ModSpace.toEllP n p g₂)) (⇑(ModSpace.toEllP n q h)) (m, w)) =
        F := funext fun w ↦ stftFun_eq_fourierZn _ _ m w
    exact continuous_star.comp (hF ▸ continuous_fourierZn (stftFun_mod_summable_of_holder g₂ h m))
  exact ((h1.mul h2).mul h3).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact isCompact_univ fun _ _ ↦ trivial)

theorem conj_stftFun_modSingle {n : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (g₂ : ModSpace n p) (k m : Lat n) (w : Torus n) :
    conj (stftFun (⇑(ModSpace.toEllP n p g₂)) (⇑(ModSpace.toEllP n q (modSingle n q k))) (m, w)) =
      modFun w (transFun m (⇑(ModSpace.toEllP n p g₂))) k := by
  rw [stftFun_def, tsum_eq_single k]
  · rw [modSingle_toEllP]; simp
  · intro j hj; rw [modSingle_toEllP]; simp [hj]

private def genForm {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ ENNReal.conjExponent p)]
    (ς : ModPhase n 1) (g₁ : ModSpace n (ENNReal.conjExponent p)) (g₂ : ModSpace n p)
    (f : ModSpace n p) (h : ModSpace n (ENNReal.conjExponent p)) : ℂ :=
  ∑' m : Lat n, ∫ w : Torus n, ModPhase.toPhaseFun ς (m, w) *
    stftFun (⇑(ModSpace.toEllP n (ENNReal.conjExponent p) g₁)) (⇑(ModSpace.toEllP n p f)) (m, w) *
    conj (stftFun (⇑(ModSpace.toEllP n p g₂)) (⇑(ModSpace.toEllP n (ENNReal.conjExponent p) h))
      (m, w))

private lemma genForm_summable_and_le {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    [Fact (1 ≤ ENNReal.conjExponent p)] (ς : ModPhase n 1)
    (g₁ : ModSpace n (ENNReal.conjExponent p)) (g₂ : ModSpace n p)
    (f : ModSpace n p) (h : ModSpace n (ENNReal.conjExponent p)) :
    Summable (fun m : Lat n ↦ ∫ w : Torus n, ModPhase.toPhaseFun ς (m, w) *
      stftFun (⇑(ModSpace.toEllP n (ENNReal.conjExponent p) g₁)) (⇑(ModSpace.toEllP n p f))
        (m, w) *
      conj (stftFun (⇑(ModSpace.toEllP n p g₂)) (⇑(ModSpace.toEllP n (ENNReal.conjExponent p) h))
        (m, w))) ∧ ‖genForm ς g₁ g₂ f h‖ ≤ (‖ς‖ * ‖g₁‖ * ‖g₂‖) * ‖f‖ * ‖h‖ := by
  have : p.HolderConjugate (ENNReal.conjExponent p) := ENNReal.HolderConjugate.conjExponent Fact.out
  have : (ENNReal.conjExponent p).HolderConjugate p := this.symm
  let I : Lat n → ℂ := fun m ↦ ∫ w : Torus n, ModPhase.toPhaseFun ς (m, w) *
    stftFun (⇑(ModSpace.toEllP n (ENNReal.conjExponent p) g₁)) (⇑(ModSpace.toEllP n p f)) (m, w) *
    conj (stftFun (⇑(ModSpace.toEllP n p g₂)) (⇑(ModSpace.toEllP n (ENNReal.conjExponent p) h))
      (m, w))
  have hterm : ∀ m, ‖I m‖ ≤ phaseSliceNorm ς m * (‖f‖ * ‖g₁‖ * (‖h‖ * ‖g₂‖)) := fun m ↦ by
    calc ‖I m‖ ≤ ∫ w : Torus n, ‖ModPhase.toPhaseFun ς (m, w) *
            stftFun (⇑(ModSpace.toEllP n (ENNReal.conjExponent p) g₁)) (⇑(ModSpace.toEllP n p f))
              (m, w) *
            conj (stftFun (⇑(ModSpace.toEllP n p g₂))
              (⇑(ModSpace.toEllP n (ENNReal.conjExponent p) h)) (m, w))‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ w : Torus n, ‖ModPhase.toPhaseFun ς (m, w)‖ * (‖f‖ * ‖g₁‖ * (‖h‖ * ‖g₂‖)) := by
          refine integral_mono (phaseFun_mul_stft_pair_integrable ς g₁ g₂ f h m).norm
            ((ς.toPhaseFun_integrable_slice m).norm.mul_const _) fun w ↦ ?_
          rw [norm_mul, norm_mul, Complex.norm_conj, mul_assoc]
          have h1 := stftFun_mod_norm_le g₁ f m w
          have h2 := stftFun_mod_norm_le g₂ h m w
          gcongr
      _ = phaseSliceNorm ς m * (‖f‖ * ‖g₁‖ * (‖h‖ * ‖g₂‖)) := by rw [integral_mul_const]; rfl
  have hsum : Summable fun m ↦ ‖I m‖ :=
    ((tsum_phaseSliceNorm_le ς).1.mul_right _).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
  refine ⟨hsum.of_norm, (norm_tsum_le_tsum_norm hsum).trans ?_⟩
  have hle : ∑' m, ‖I m‖ ≤ (∑' m, phaseSliceNorm ς m) * (‖f‖ * ‖g₁‖ * (‖h‖ * ‖g₂‖)) := by
    rw [← tsum_mul_right]
    exact Summable.tsum_le_tsum hterm hsum ((tsum_phaseSliceNorm_le ς).1.mul_right _)
  exact hle.trans ((mul_le_mul_of_nonneg_right (tsum_phaseSliceNorm_le ς).2
    (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)))).trans_eq (by ring))

private lemma genForm_add_right {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    [Fact (1 ≤ ENNReal.conjExponent p)] (ς : ModPhase n 1)
    (g₁ : ModSpace n (ENNReal.conjExponent p)) (g₂ : ModSpace n p)
    (f : ModSpace n p) (h₁ h₂ : ModSpace n (ENNReal.conjExponent p)) :
    genForm ς g₁ g₂ f (h₁ + h₂) = genForm ς g₁ g₂ f h₁ + genForm ς g₁ g₂ f h₂ := by
  have : (ENNReal.conjExponent p).HolderConjugate p :=
    (ENNReal.HolderConjugate.conjExponent Fact.out).symm
  rw [genForm, genForm, genForm, ← (genForm_summable_and_le ς g₁ g₂ f h₁).1.tsum_add
    (genForm_summable_and_le ς g₁ g₂ f h₂).1]
  exact tsum_congr fun m ↦ by
    rw [← integral_add (phaseFun_mul_stft_pair_integrable ς g₁ g₂ f h₁ m)
      (phaseFun_mul_stft_pair_integrable ς g₁ g₂ f h₂ m)]
    exact integral_congr_ae (Eventually.of_forall fun w ↦ by
      dsimp only; rw [stftFun_mod_add_left, map_add]; ring)

private lemma genForm_smul_right {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    [Fact (1 ≤ ENNReal.conjExponent p)] (ς : ModPhase n 1)
    (g₁ : ModSpace n (ENNReal.conjExponent p)) (g₂ : ModSpace n p)
    (c : ℂ) (f : ModSpace n p) (h : ModSpace n (ENNReal.conjExponent p)) :
    genForm ς g₁ g₂ f (c • h) = conj c * genForm ς g₁ g₂ f h := by
  rw [genForm, genForm, ← tsum_mul_left]; refine tsum_congr fun m ↦ ?_
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun w ↦ by
    dsimp only; rw [stftFun_mod_smul_left, map_mul]; ring)

private lemma genForm_add_left {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    [Fact (1 ≤ ENNReal.conjExponent p)] (ς : ModPhase n 1)
    (g₁ : ModSpace n (ENNReal.conjExponent p)) (g₂ : ModSpace n p)
    (f₁ f₂ : ModSpace n p) (h : ModSpace n (ENNReal.conjExponent p)) :
    genForm ς g₁ g₂ (f₁ + f₂) h = genForm ς g₁ g₂ f₁ h + genForm ς g₁ g₂ f₂ h := by
  have : (ENNReal.conjExponent p).HolderConjugate p :=
    (ENNReal.HolderConjugate.conjExponent Fact.out).symm
  rw [genForm, genForm, genForm, ← (genForm_summable_and_le ς g₁ g₂ f₁ h).1.tsum_add
    (genForm_summable_and_le ς g₁ g₂ f₂ h).1]
  exact tsum_congr fun m ↦ by
    rw [← integral_add (phaseFun_mul_stft_pair_integrable ς g₁ g₂ f₁ h m)
      (phaseFun_mul_stft_pair_integrable ς g₁ g₂ f₂ h m)]
    exact integral_congr_ae (Eventually.of_forall fun w ↦ by
      dsimp only; rw [stftFun_mod_add_left]; ring)

private lemma genForm_smul_left {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    [Fact (1 ≤ ENNReal.conjExponent p)] (ς : ModPhase n 1)
    (g₁ : ModSpace n (ENNReal.conjExponent p)) (g₂ : ModSpace n p)
    (c : ℂ) (f : ModSpace n p) (h : ModSpace n (ENNReal.conjExponent p)) :
    genForm ς g₁ g₂ (c • f) h = c * genForm ς g₁ g₂ f h := by
  rw [genForm, genForm, ← tsum_mul_left]; refine tsum_congr fun m ↦ ?_
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun w ↦ by
    dsimp only; rw [stftFun_mod_smul_left]; ring)

/-- Pointwise evaluation of $\mathfrak{L}^{g_1, g_2}_\varsigma f$ on $M^p(\mathbb{Z}^n)$ for
$\varsigma \in M^1(\mathbb{Z}^n \times \mathbb{T}^n)$, $g_1 \in M^{p'}$, $g_2 \in M^p$. -/
def locOpModGeneralFun {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (ς : ModPhase n 1)
    (g₁ : ModSpace n (ENNReal.conjExponent p)) (g₂ : ModSpace n p) (f : ModSpace n p)
    (k : Lat n) : ℂ :=
  have : Fact (1 ≤ ENNReal.conjExponent p) := fact_one_le_conjExponent
  ∑' m : Lat n, ∫ w : Torus n, ModPhase.toPhaseFun ς (m, w) *
    stftFun (⇑(ModSpace.toEllP n (ENNReal.conjExponent p) g₁)) (⇑(ModSpace.toEllP n p f)) (m, w) *
    modFun w (transFun m (⇑(ModSpace.toEllP n p g₂))) k

theorem locOpModGeneralFun_def {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (ς : ModPhase n 1)
    (g₁ : ModSpace n (ENNReal.conjExponent p)) (g₂ : ModSpace n p) (f : ModSpace n p)
    (k : Lat n) :
    have : Fact (1 ≤ ENNReal.conjExponent p) := fact_one_le_conjExponent
    locOpModGeneralFun ς g₁ g₂ f k = ∑' m : Lat n, ∫ w : Torus n, ModPhase.toPhaseFun ς (m, w) *
      stftFun (⇑(ModSpace.toEllP n (ENNReal.conjExponent p) g₁)) (⇑(ModSpace.toEllP n p f))
        (m, w) * modFun w (transFun m (⇑(ModSpace.toEllP n p g₂))) k := by
  rw [locOpModGeneralFun]

/-- Localization operator $\mathfrak{L}^{g_1, g_2}_\varsigma : M^p(\mathbb{Z}^n) \to
M^p(\mathbb{Z}^n)$ ($1 \le p \le \infty$) for $\varsigma \in M^1(\mathbb{Z}^n \times
\mathbb{T}^n)$, $g_1 \in M^{p'}$, $g_2 \in M^p$ (`main.tex:515-532`, `pro4`). -/
def locOpModGeneral {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (ς : ModPhase n 1)
    (g₁ : ModSpace n (ENNReal.conjExponent p)) (g₂ : ModSpace n p) :
    ModSpace n p →L[ℂ] ModSpace n p :=
  have : Fact (1 ≤ ENNReal.conjExponent p) := fact_one_le_conjExponent
  modOpOfForm (genForm ς g₁ g₂) (genForm_add_left ς g₁ g₂) (genForm_smul_left ς g₁ g₂)
    (genForm_add_right ς g₁ g₂) (fun c f h ↦ genForm_smul_right ς g₁ g₂ c f h)
    (‖ς‖ * ‖g₁‖ * ‖g₂‖) (by positivity) fun f h ↦ (genForm_summable_and_le ς g₁ g₂ f h).2

theorem locOpModGeneral_apply {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (ς : ModPhase n 1)
    (g₁ : ModSpace n (ENNReal.conjExponent p)) (g₂ : ModSpace n p) (f : ModSpace n p)
    (k : Lat n) :
    ModSpace.toEllP n p (locOpModGeneral ς g₁ g₂ f) k = locOpModGeneralFun ς g₁ g₂ f k := by
  have : Fact (1 ≤ ENNReal.conjExponent p) := fact_one_le_conjExponent
  rw [locOpModGeneral, modOpOfForm_apply_single, genForm, locOpModGeneralFun_def]
  exact tsum_congr fun m ↦ integral_congr_ae (Eventually.of_forall fun w ↦ by
    dsimp only; rw [conj_stftFun_modSingle])

/-- **Proposition 4.10** (`pro4`, `main.tex:515-532`):
$\Vert \mathfrak{L}^{g_1, g_2}_\varsigma \Vert_{\mathcal{B}(M^p(\mathbb{Z}^n))} \le
\Vert \varsigma \Vert_{M^1} \Vert g_1 \Vert_{M^{p'}} \Vert g_2 \Vert_{M^p}$. -/
theorem prop4_9_locOpMod {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (ς : ModPhase n 1)
    (g₁ : ModSpace n (ENNReal.conjExponent p)) (g₂ : ModSpace n p) :
    ‖locOpModGeneral ς g₁ g₂‖ ≤ ‖ς‖ * ‖g₁‖ * ‖g₂‖ := by
  have : Fact (1 ≤ ENNReal.conjExponent p) := fact_one_le_conjExponent
  rw [locOpModGeneral]; exact modOpOfForm_norm_le _ _ _ _ _ _ _ _

private lemma locOpModGeneral_apply_eq_genForm {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    [Fact (1 ≤ ENNReal.conjExponent p)] (ς : ModPhase n 1)
    (g₁ : ModSpace n (ENNReal.conjExponent p)) (g₂ : ModSpace n p) (f : ModSpace n p)
    (k : Lat n) :
    ModSpace.toEllP n p (locOpModGeneral ς g₁ g₂ f) k =
      genForm ς g₁ g₂ f (modSingle n (ENNReal.conjExponent p) k) := by
  rw [locOpModGeneral_apply, locOpModGeneralFun_def, genForm]
  exact tsum_congr fun m ↦ integral_congr_ae (Eventually.of_forall fun w ↦ by
    dsimp only; rw [conj_stftFun_modSingle])

private lemma locOpModGeneral_sub_of_pw {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    [Fact (1 ≤ ENNReal.conjExponent p)] [(ENNReal.conjExponent p).HolderConjugate p]
    (ς₁ ς₂ ς₃ : ModPhase n 1) (g₁ g₁' g₁'' : ModSpace n (ENNReal.conjExponent p))
    (g₂ g₂' g₂'' : ModSpace n p) (h : ∀ f k m w,
      ModPhase.toPhaseFun ς₃ (m, w) * stftFun (⇑(ModSpace.toEllP n (ENNReal.conjExponent p) g₁''))
          (⇑(ModSpace.toEllP n p f)) (m, w) *
        conj (stftFun (⇑(ModSpace.toEllP n p g₂''))
          (⇑(ModSpace.toEllP n (ENNReal.conjExponent p)
            (modSingle n (ENNReal.conjExponent p) k))) (m, w)) =
      ModPhase.toPhaseFun ς₁ (m, w) * stftFun (⇑(ModSpace.toEllP n (ENNReal.conjExponent p) g₁))
          (⇑(ModSpace.toEllP n p f)) (m, w) *
        conj (stftFun (⇑(ModSpace.toEllP n p g₂))
          (⇑(ModSpace.toEllP n (ENNReal.conjExponent p)
            (modSingle n (ENNReal.conjExponent p) k))) (m, w)) -
      ModPhase.toPhaseFun ς₂ (m, w) * stftFun (⇑(ModSpace.toEllP n (ENNReal.conjExponent p) g₁'))
          (⇑(ModSpace.toEllP n p f)) (m, w) *
        conj (stftFun (⇑(ModSpace.toEllP n p g₂'))
          (⇑(ModSpace.toEllP n (ENNReal.conjExponent p)
            (modSingle n (ENNReal.conjExponent p) k))) (m, w))) :
    locOpModGeneral ς₃ g₁'' g₂'' = locOpModGeneral ς₁ g₁ g₂ - locOpModGeneral ς₂ g₁' g₂' := by
  refine ContinuousLinearMap.ext fun f ↦ (ModSpace.toEllP n p).injective ?_; ext k
  rw [sub_apply, map_sub, lp.coeFn_sub, Pi.sub_apply, locOpModGeneral_apply_eq_genForm,
    locOpModGeneral_apply_eq_genForm, locOpModGeneral_apply_eq_genForm, genForm, genForm, genForm,
    ← (genForm_summable_and_le ς₁ g₁ g₂ f _).1.tsum_sub
      (genForm_summable_and_le ς₂ g₁' g₂' f _).1]
  exact tsum_congr fun m ↦ by
    rw [← integral_sub (phaseFun_mul_stft_pair_integrable ς₁ g₁ g₂ f _ m)
      (phaseFun_mul_stft_pair_integrable ς₂ g₁' g₂' f _ m)]
    exact integral_congr_ae (Eventually.of_forall fun w ↦ h f k m w)

theorem locOpModGeneral_sub_symbol {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (ς₁ ς₂ : ModPhase n 1)
    (g₁ : ModSpace n (ENNReal.conjExponent p)) (g₂ : ModSpace n p) :
    locOpModGeneral (ς₁ - ς₂) g₁ g₂ = locOpModGeneral ς₁ g₁ g₂ - locOpModGeneral ς₂ g₁ g₂ :=
  have : Fact (1 ≤ ENNReal.conjExponent p) := fact_one_le_conjExponent
  have : (ENNReal.conjExponent p).HolderConjugate p :=
    (ENNReal.HolderConjugate.conjExponent Fact.out).symm
  locOpModGeneral_sub_of_pw ς₁ ς₂ (ς₁ - ς₂) g₁ g₁ g₁ g₂ g₂ g₂ fun _ _ _ _ ↦ by
    rw [ModPhase.toPhaseFun_sub]; ring

theorem locOpModGeneral_sub_left {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (ς : ModPhase n 1)
    (g₁ g₁' : ModSpace n (ENNReal.conjExponent p)) (g₂ : ModSpace n p) :
    locOpModGeneral ς (g₁ - g₁') g₂ = locOpModGeneral ς g₁ g₂ - locOpModGeneral ς g₁' g₂ :=
  have : Fact (1 ≤ ENNReal.conjExponent p) := fact_one_le_conjExponent
  have : p.HolderConjugate (ENNReal.conjExponent p) := ENNReal.HolderConjugate.conjExponent Fact.out
  have : (ENNReal.conjExponent p).HolderConjugate p := this.symm
  locOpModGeneral_sub_of_pw ς ς ς g₁ g₁' (g₁ - g₁') g₂ g₂ g₂ fun _ _ _ _ ↦ by
    rw [stftFun_mod_sub_window]; ring

theorem locOpModGeneral_sub_right {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (ς : ModPhase n 1)
    (g₁ : ModSpace n (ENNReal.conjExponent p)) (g₂ g₂' : ModSpace n p) :
    locOpModGeneral ς g₁ (g₂ - g₂') = locOpModGeneral ς g₁ g₂ - locOpModGeneral ς g₁ g₂' :=
  have : Fact (1 ≤ ENNReal.conjExponent p) := fact_one_le_conjExponent
  have : p.HolderConjugate (ENNReal.conjExponent p) := ENNReal.HolderConjugate.conjExponent Fact.out
  have : (ENNReal.conjExponent p).HolderConjugate p := this.symm
  locOpModGeneral_sub_of_pw ς ς ς g₁ g₁ g₁ g₂ g₂' (g₂ - g₂') fun _ _ _ _ ↦ by
    rw [stftFun_mod_sub_window, map_sub]; ring

theorem locOpModGeneral_pairing {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (ς : ModPhase n 1)
    (g₁ : ModSpace n (ENNReal.conjExponent p)) (g₂ : ModSpace n p)
    (f : ModSpace n p) (h : ModSpace n (ENNReal.conjExponent p)) :
    have : Fact (1 ≤ ENNReal.conjExponent p) := fact_one_le_conjExponent
    ModSpace.pairing (locOpModGeneral ς g₁ g₂ f) h =
      ∑' m : Lat n, ∫ w : Torus n, ModPhase.toPhaseFun ς (m, w) *
        stftFun (⇑(ModSpace.toEllP n (ENNReal.conjExponent p) g₁))
          (⇑(ModSpace.toEllP n p f)) (m, w) *
        conj (stftFun (⇑(ModSpace.toEllP n p g₂))
          (⇑(ModSpace.toEllP n (ENNReal.conjExponent p) h)) (m, w)) := by
  have : Fact (1 ≤ ENNReal.conjExponent p) := fact_one_le_conjExponent
  have : (ENNReal.conjExponent p).HolderConjugate p :=
    (ENNReal.HolderConjugate.conjExponent Fact.out).symm
  have : p.HolderConjugate (ENNReal.conjExponent p) := this.symm
  dsimp only
  rcases eq_or_ne p 1 with rfl | hp_ne1
  · let q := ENNReal.conjExponent (1 : ℝ≥0∞)
    let a : Lat n → Lat n → ℂ := fun k m ↦ (∫ w : Torus n,
      ModPhase.toPhaseFun ς (m, w) * stftFun (⇑(ModSpace.toEllP n q g₁))
        (⇑(ModSpace.toEllP n 1 f)) (m, w) *
        modFun w (transFun m (⇑(ModSpace.toEllP n 1 g₂))) k) * conj (ModSpace.toEllP n q h k)
    have hterm_le : ∀ m k, ‖∫ w : Torus n, ModPhase.toPhaseFun ς (m, w) *
        stftFun (⇑(ModSpace.toEllP n q g₁)) (⇑(ModSpace.toEllP n 1 f)) (m, w) *
        modFun w (transFun m (⇑(ModSpace.toEllP n 1 g₂))) k‖ ≤
        (‖f‖ * ‖g₁‖) * phaseSliceNorm ς m * ‖ModSpace.toEllP n 1 g₂ (k - m)‖ := fun m k ↦ by
      have heq_int : (∫ w : Torus n, ModPhase.toPhaseFun ς (m, w) *
          stftFun (⇑(ModSpace.toEllP n q g₁)) (⇑(ModSpace.toEllP n 1 f)) (m, w) *
          modFun w (transFun m (⇑(ModSpace.toEllP n 1 g₂))) k) =
          ∫ w : Torus n, ModPhase.toPhaseFun ς (m, w) *
            stftFun (⇑(ModSpace.toEllP n q g₁)) (⇑(ModSpace.toEllP n 1 f)) (m, w) *
            conj (stftFun (⇑(ModSpace.toEllP n 1 g₂))
              (⇑(ModSpace.toEllP n q (modSingle n q k))) (m, w)) :=
        integral_congr_ae (Eventually.of_forall fun w ↦ by
          dsimp only; rw [conj_stftFun_modSingle (q := q)])
      rw [heq_int]
      have hint := phaseFun_mul_stft_pair_integrable ς g₁ g₂ f (modSingle n q k) m
      calc ‖∫ w : Torus n, _‖ ≤ ∫ w : Torus n, ‖_‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ w : Torus n, ‖ModPhase.toPhaseFun ς (m, w)‖ *
              ((‖f‖ * ‖g₁‖) * ‖ModSpace.toEllP n 1 g₂ (k - m)‖) := by
            refine integral_mono hint.norm ((ς.toPhaseFun_integrable_slice m).norm.mul_const _)
              fun w ↦ ?_
            rw [norm_mul, norm_mul, conj_stftFun_modSingle (q := q), modFun_apply,
              transFun_apply, norm_mul, UnitAddTorus.norm_mFourier_apply, one_mul, mul_assoc]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (stftFun_mod_norm_le g₁ f m w) (norm_nonneg _)) (norm_nonneg _)
        _ = (‖f‖ * ‖g₁‖) * phaseSliceNorm ς m * ‖ModSpace.toEllP n 1 g₂ (k - m)‖ := by
            rw [integral_mul_const]; dsimp only [phaseSliceNorm]; ring
    have henn : ∑' km : Lat n × Lat n, ‖a km.1 km.2‖ₑ < ∞ := by
      rw [← (Equiv.prodComm (Lat n) (Lat n)).tsum_eq fun km : Lat n × Lat n ↦ ‖a km.1 km.2‖ₑ]
      exact phase_ell1_double_tsum_enorm_lt_top (b := fun m k ↦ a k m) ς g₂ (‖f‖ * ‖g₁‖ * ‖h‖)
        (by positivity) fun m k ↦ by
          dsimp only [a]; rw [norm_mul, Complex.norm_conj]
          have h1 := hterm_le m k; have h2 := toEllP_norm_apply_le h k
          exact (mul_le_mul h1 h2 (norm_nonneg _) (le_trans (norm_nonneg _) h1)).trans_eq (by ring)
    rw [ModSpace.pairing_def]
    simp_rw [locOpModGeneral_apply, locOpModGeneralFun_def, ← tsum_mul_right]
    rw [← (Summable.tsum_comm (summable_of_tsum_enorm_lt_top henn) :
      (∑' m, ∑' k, a k m) = ∑' k, ∑' m, a k m)]
    refine tsum_congr fun m ↦ ?_
    simp_rw [show ∀ k : Lat n, a k m = ∫ w : Torus n, (ModPhase.toPhaseFun ς (m, w) *
        stftFun (⇑(ModSpace.toEllP n q g₁)) (⇑(ModSpace.toEllP n 1 f)) (m, w) *
        modFun w (transFun m (⇑(ModSpace.toEllP n 1 g₂))) k) *
        conj (ModSpace.toEllP n q h k) from fun k ↦ by dsimp only [a]; rw [integral_mul_const]]
    rw [integral_tsum_of_bound (fun k ↦ by
        simp_rw [← conj_stftFun_modSingle (q := q) g₂ k m]
        exact ((phaseFun_mul_stft_pair_integrable ς g₁ g₂ f (modSingle n q k) m).mul_const
          _).aestronglyMeasurable)
      (fun _ ↦ by positivity) ((tsum_ell1_mul_le g₂ h m).mul_left (‖ς‖ * (‖f‖ * ‖g₁‖)))
      fun k w ↦ by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_conj, modFun_apply, transFun_apply,
          norm_mul, UnitAddTorus.norm_mFourier_apply, one_mul]
        have h1 := ς.norm_toPhaseFun_le (m, w); have h2 := stftFun_mod_norm_le g₁ f m w
        exact (by gcongr : _ ≤ ‖ς‖ * (‖f‖ * ‖g₁‖) * ‖ModSpace.toEllP n 1 g₂ (k - m)‖ *
          ‖ModSpace.toEllP n q h k‖).trans_eq (by ring)]
    refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_); dsimp only
    have hfac : ∀ k : Lat n, (ModPhase.toPhaseFun ς (m, w) *
        stftFun (⇑(ModSpace.toEllP n q g₁)) (⇑(ModSpace.toEllP n 1 f)) (m, w) *
        modFun w (transFun m (⇑(ModSpace.toEllP n 1 g₂))) k) * conj (ModSpace.toEllP n q h k) =
        (ModPhase.toPhaseFun ς (m, w) * stftFun (⇑(ModSpace.toEllP n q g₁))
          (⇑(ModSpace.toEllP n 1 f)) (m, w)) *
          conj (ModSpace.toEllP n q h k *
            conj (modFun w (transFun m (⇑(ModSpace.toEllP n 1 g₂))) k)) := fun k ↦ by
      rw [map_mul, starRingEnd_self_apply]; ring
    rw [tsum_congr hfac, tsum_mul_left, ← Complex.conj_tsum]; congr 2
    exact (stftFun_def (⇑(ModSpace.toEllP n 1 g₂)) (⇑(ModSpace.toEllP n q h)) (m, w)).symm
  · rw [locOpModGeneral]
    exact modOpOfForm_pairing_of_ne_one _ _ _ _ _ _ _ _ hp_ne1 f h

theorem locOpModGeneral_eq_locOp {n : ℕ} (ς : ModPhase n 1) (g₁ g₂ : ModSpace n 1)
    (f : ModSpace n 2) :
    have : Fact (1 ≤ ENNReal.conjExponent (2 : ℝ≥0∞)) := fact_one_le_conjExponent
    ModSpace.toEllP n 2 (locOpModGeneral ς (ModSpace.mono Fact.out g₁)
      (ModSpace.mono (by norm_num : (1 : ℝ≥0∞) ≤ 2) g₂) f) =
      locOp ς g₁ g₂ (ModSpace.toEllP n 2 f) := by
  have : Fact (1 ≤ ENNReal.conjExponent (2 : ℝ≥0∞)) := fact_one_le_conjExponent
  ext k; rw [locOpModGeneral_apply, locOpModGeneralFun_def, locOp_apply_M1]
  refine tsum_congr fun m ↦ integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
  have hg₁ : (⇑(ModSpace.toEllP n (ENNReal.conjExponent 2)
      (ModSpace.mono (q := ENNReal.conjExponent 2) Fact.out g₁)) : Lat n → ℂ) =
      ⇑(m1ToEll2 n g₁) := funext fun j ↦ by rw [modSpace_mono_toEllP, m1ToEll2_apply]
  have hg₂ : (⇑(ModSpace.toEllP n 2 (ModSpace.mono (by norm_num : (1 : ℝ≥0∞) ≤ 2) g₂)) :
      Lat n → ℂ) = ⇑(m1ToEll2 n g₂) := funext fun j ↦ by rw [modSpace_mono_toEllP, m1ToEll2_apply]
  dsimp only; rw [hg₁, hg₂]

/-! ### 2. Integral Kernel Formula (`eq53`) and Schur Test (`pro5`) -/

/-- Discrete integral kernel $\mathcal{K}(k, l)$ of $\mathfrak{L}^{g_1, g_2}_\varsigma$
(`main.tex:546`, label `eq53`). -/
def locOpKernel {n : ℕ} (ς : ModPhase n 1) (g₁ g₂ : Lat n → ℂ) (k l : Lat n) : ℂ :=
  ∑' m : Lat n, ∫ w : Torus n,
    ModPhase.toPhaseFun ς (m, w) * conj (modFun w (transFun m g₁) l) *
      modFun w (transFun m g₂) k

theorem locOpKernel_def {n : ℕ} (ς : ModPhase n 1) (g₁ g₂ : Lat n → ℂ) (k l : Lat n) :
    locOpKernel ς g₁ g₂ k l = ∑' m : Lat n, ∫ w : Torus n,
      ModPhase.toPhaseFun ς (m, w) * conj (modFun w (transFun m g₁) l) *
        modFun w (transFun m g₂) k := by rw [locOpKernel]

private lemma locOpKernel_integrand_integrable {n : ℕ} (ς : ModPhase n 1) (g₁ g₂ : Lat n → ℂ)
    (m k l : Lat n) :
    Integrable (fun w : Torus n ↦
      ModPhase.toPhaseFun ς (m, w) * conj (modFun w (transFun m g₁) l) *
        modFun w (transFun m g₂) k) volume := by
  have h1 : Continuous fun w : Torus n ↦ ModPhase.toPhaseFun ς (m, w) :=
    ς.toPhaseFun_continuous.comp (continuous_const.prodMk continuous_id)
  have hc : Continuous fun w : Torus n ↦ ModPhase.toPhaseFun ς (m, w) *
      conj (modFun w (transFun m g₁) l) * modFun w (transFun m g₂) k := by
    simp only [modFun_apply, transFun_apply, map_mul]; fun_prop
  exact hc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact isCompact_univ fun _ _ ↦ trivial)

private lemma locOpKernel_term_norm_le {n : ℕ} (ς : ModPhase n 1) (g₁ g₂ : Lat n → ℂ)
    (m k l : Lat n) :
    ‖∫ w : Torus n, ModPhase.toPhaseFun ς (m, w) * conj (modFun w (transFun m g₁) l) *
        modFun w (transFun m g₂) k‖ ≤ phaseSliceNorm ς m * ‖g₁ (l - m)‖ * ‖g₂ (k - m)‖ := by
  calc ‖∫ w : Torus n, _‖ ≤ ∫ w : Torus n, ‖ModPhase.toPhaseFun ς (m, w) *
          conj (modFun w (transFun m g₁) l) * modFun w (transFun m g₂) k‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ w : Torus n, ‖ModPhase.toPhaseFun ς (m, w)‖ * (‖g₁ (l - m)‖ * ‖g₂ (k - m)‖) :=
        integral_congr_ae (Eventually.of_forall fun w ↦ by
          dsimp only; rw [norm_mul, norm_mul, Complex.norm_conj, modFun_apply, modFun_apply,
            transFun_apply, transFun_apply, norm_mul, norm_mul, UnitAddTorus.norm_mFourier_apply,
            UnitAddTorus.norm_mFourier_apply, one_mul, one_mul, mul_assoc])
    _ = phaseSliceNorm ς m * ‖g₁ (l - m)‖ * ‖g₂ (k - m)‖ := by
        rw [integral_mul_const]; dsimp only [phaseSliceNorm]; ring

theorem locOpKernel_col_sum_le {n : ℕ} (ς : ModPhase n 1) (g₁ : ModSpace n ∞)
    (g₂ : ModSpace n 1) (l : Lat n) :
    Summable (fun k : Lat n ↦
      ‖locOpKernel ς (⇑(ModSpace.toEllP n ∞ g₁)) (⇑(ModSpace.toEllP n 1 g₂)) k l‖) ∧
      ∑' k : Lat n,
        ‖locOpKernel ς (⇑(ModSpace.toEllP n ∞ g₁)) (⇑(ModSpace.toEllP n 1 g₂)) k l‖ ≤
          ‖g₁‖ * ‖g₂‖ * ‖ς‖ := by
  have hcol : ∑' k : Lat n,
      ‖locOpKernel ς (⇑(ModSpace.toEllP n ∞ g₁)) (⇑(ModSpace.toEllP n 1 g₂)) k l‖ₑ ≤
      ENNReal.ofReal (‖g₁‖ * ‖g₂‖ * ‖ς‖) := by
    calc ∑' k : Lat n,
          ‖locOpKernel ς (⇑(ModSpace.toEllP n ∞ g₁)) (⇑(ModSpace.toEllP n 1 g₂)) k l‖ₑ
        ≤ ∑' k : Lat n, ∑' m : Lat n,
            ENNReal.ofReal (phaseSliceNorm ς m * ‖g₁‖) * ‖ModSpace.toEllP n 1 g₂ (k - m)‖ₑ :=
          tsum_le_tsum fun k ↦ by
            rw [locOpKernel_def]
            refine eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum fun m ↦ ?_)
            rw [← ofReal_norm]
            have hg₁_le := toEllP_norm_apply_le g₁ (l - m); have h0 := phaseSliceNorm_nonneg ς m
            refine (ENNReal.ofReal_le_ofReal ((locOpKernel_term_norm_le ς _ _ m k l).trans
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg₁_le h0)
                (norm_nonneg _)))).trans_eq ?_
            rw [ENNReal.ofReal_mul (mul_nonneg h0 (norm_nonneg g₁)), ofReal_norm]
      _ = (∑' m : Lat n, ENNReal.ofReal (phaseSliceNorm ς m)) * ENNReal.ofReal ‖g₁‖ *
            ENNReal.ofReal ‖g₂‖ := by
          rw [tsum_comm]
          simp_rw [ENNReal.tsum_mul_left, tsum_enorm_ell1_sub g₂, ENNReal.tsum_mul_right,
            ENNReal.ofReal_mul (phaseSliceNorm_nonneg ς _), ENNReal.tsum_mul_right]
      _ ≤ (ENNReal.ofReal ‖ς‖ * ENNReal.ofReal ‖g₁‖) * ENNReal.ofReal ‖g₂‖ := by
          gcongr; exact tsum_ofReal_phaseSliceNorm_le ς
      _ = ENNReal.ofReal (‖g₁‖ * ‖g₂‖ * ‖ς‖) := by
          rw [← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
  have hsum : Summable fun k : Lat n ↦
      ‖locOpKernel ς (⇑(ModSpace.toEllP n ∞ g₁)) (⇑(ModSpace.toEllP n 1 g₂)) k l‖ :=
    (ENNReal.summable_toReal (hcol.trans_lt ENNReal.ofReal_lt_top).ne).congr fun k ↦ by
      rw [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)]
  refine ⟨hsum, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
    ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hsum]
  exact (tsum_congr fun k ↦ ofReal_norm _).trans_le hcol

private lemma norm_modPhase_conj {n : ℕ} (ς : ModPhase n 1) : ‖ModPhase.conj ς‖ = ‖ς‖ := by
  let e : Lat n × Lat n ≃ Lat n × Lat n :=
    ⟨fun q ↦ (q.1, -q.2), fun q ↦ (q.1, -q.2), fun ⟨_, _⟩ ↦ by simp, fun ⟨_, _⟩ ↦ by simp⟩
  rw [← (ModPhase.toEllP n 1).norm_map, ← (ModPhase.toEllP n 1).norm_map,
    lp.norm_eq_tsum_rpow one_pos, lp.norm_eq_tsum_rpow one_pos]
  simp only [ENNReal.toReal_one, Real.rpow_one, one_div, inv_one, ModPhase.conj_toEllP,
    Complex.norm_conj]
  exact e.tsum_eq fun q ↦ ‖ModPhase.toEllP n 1 ς q‖

private lemma locOpKernel_conj_symm {n : ℕ} (ς : ModPhase n 1) (g₁ g₂ : Lat n → ℂ) (k l : Lat n) :
    locOpKernel (ModPhase.conj ς) g₂ g₁ l k = conj (locOpKernel ς g₁ g₂ k l) := by
  rw [locOpKernel_def, locOpKernel_def, Complex.conj_tsum]
  refine tsum_congr fun m ↦ ?_; rw [← integral_conj]
  exact integral_congr_ae (Eventually.of_forall fun w ↦ by
    dsimp only; rw [ModPhase.conj_toPhaseFun, map_mul, map_mul, starRingEnd_self_apply]; ring)

theorem locOpKernel_row_sum_le {n : ℕ} (ς : ModPhase n 1) (g₁ : ModSpace n 1)
    (g₂ : ModSpace n ∞) (k : Lat n) :
    Summable (fun l : Lat n ↦
      ‖locOpKernel ς (⇑(ModSpace.toEllP n 1 g₁)) (⇑(ModSpace.toEllP n ∞ g₂)) k l‖) ∧
      ∑' l : Lat n,
        ‖locOpKernel ς (⇑(ModSpace.toEllP n 1 g₁)) (⇑(ModSpace.toEllP n ∞ g₂)) k l‖ ≤
          ‖g₁‖ * ‖g₂‖ * ‖ς‖ := by
  have hc := locOpKernel_col_sum_le (ModPhase.conj ς) g₂ g₁ k
  have hn : ∀ l : Lat n,
      ‖locOpKernel ς (⇑(ModSpace.toEllP n 1 g₁)) (⇑(ModSpace.toEllP n ∞ g₂)) k l‖ =
      ‖locOpKernel (ModPhase.conj ς) (⇑(ModSpace.toEllP n ∞ g₂))
        (⇑(ModSpace.toEllP n 1 g₁)) l k‖ := fun l ↦ by rw [locOpKernel_conj_symm, Complex.norm_conj]
  simp_rw [hn]; refine ⟨hc.1, hc.2.trans_eq ?_⟩; rw [norm_modPhase_conj, mul_comm ‖g₂‖ ‖g₁‖]

private lemma locOpKernel_schur_memℓp_and_norm {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (ς : ModPhase n 1) (g₁ g₂ : ModSpace n 1) (f : ModSpace n p) :
    let ker := locOpKernel ς (⇑(ModSpace.toEllP n 1 g₁)) (⇑(ModSpace.toEllP n 1 g₂))
    let M := max (‖g₁‖ * ‖ModSpace.mono (le_top : (1 : ℝ≥0∞) ≤ ∞) g₂‖)
      (‖ModSpace.mono (le_top : (1 : ℝ≥0∞) ≤ ∞) g₁‖ * ‖g₂‖) * ‖ς‖
    Memℓp (fun k : Lat n ↦ ∑' l : Lat n, ker k l * ModSpace.toEllP n p f l) p ∧
      ∀ hmem : Memℓp (fun k : Lat n ↦ ∑' l : Lat n, ker k l * ModSpace.toEllP n p f l) p,
        ‖(⟨fun k : Lat n ↦ ∑' l : Lat n, ker k l * ModSpace.toEllP n p f l, hmem⟩ :
          ellP n p)‖ ≤ M * ‖f‖ := by
  intro ker M; have hp1 : 1 ≤ p := Fact.out
  let g₁inf := ModSpace.mono (le_top : (1 : ℝ≥0∞) ≤ ∞) g₁
  let g₂inf := ModSpace.mono (le_top : (1 : ℝ≥0∞) ≤ ∞) g₂
  let K : Lat n → Lat n → ℝ≥0∞ := fun k l ↦ ‖ker k l‖ₑ
  have hM0 : 0 ≤ M := by positivity
  have htsum_en : ∀ F : Lat n → ℂ, Summable (fun j ↦ ‖F j‖) →
      (∑' j, ‖F j‖ₑ) = ENNReal.ofReal (∑' j, ‖F j‖) := fun F hF ↦ by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hF]
    exact tsum_congr fun j ↦ (ofReal_norm (F j)).symm
  have hrow : ∀ k : Lat n, (∑' l : Lat n, K k l) ≤ ENNReal.ofReal M := fun k ↦ by
    have hr := locOpKernel_row_sum_le ς g₁ g₂inf k
    rw [show (⇑(ModSpace.toEllP n ∞ g₂inf) : Lat n → ℂ) = ⇑(ModSpace.toEllP n 1 g₂) from
      funext fun j ↦ modSpace_mono_toEllP le_top g₂ j] at hr
    rw [htsum_en (ker k) hr.1]
    exact ENNReal.ofReal_le_ofReal (hr.2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (norm_nonneg ς)))
  have hcol : ∀ l : Lat n, (∑' k : Lat n, K k l) ≤ ENNReal.ofReal M := fun l ↦ by
    have hc := locOpKernel_col_sum_le ς g₁inf g₂ l
    rw [show (⇑(ModSpace.toEllP n ∞ g₁inf) : Lat n → ℂ) = ⇑(ModSpace.toEllP n 1 g₁) from
      funext fun j ↦ modSpace_mono_toEllP le_top g₁ j] at hc
    rw [htsum_en (fun k ↦ ker k l) hc.1]
    exact ENNReal.ofReal_le_ofReal (hc.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (norm_nonneg ς)))
  have hsch := TauCeti.eLpNorm_lintegral_mul_le (μ := Measure.count) (ν := Measure.count)
    (k := K) (hk := (measurable_of_countable (Function.uncurry K)).aemeasurable)
    (g := fun l ↦ ‖ModSpace.toEllP n p f l‖ₑ) (hg := (measurable_of_countable _).aemeasurable) hp1
    (hA := Eventually.of_forall fun k ↦ by rw [lintegral_count]; exact hrow k)
    (hB := Eventually.of_forall fun l ↦ by rw [lintegral_count]; exact hcol l)
  have hpow : ENNReal.ofReal M ^ (1 - p.toReal⁻¹) * ENNReal.ofReal M ^ p.toReal⁻¹ =
      ENNReal.ofReal M := by
    rcases eq_or_ne p ∞ with rfl | hp_top
    · simp
    · have hpr1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp1
      rw [← ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.mpr (inv_le_one_of_one_le₀ hpr1))
        (by positivity), sub_add_cancel, ENNReal.rpow_one]
  have hel : eLpNorm (fun k : Lat n ↦ ∑' l : Lat n, ker k l * ModSpace.toEllP n p f l) p
      Measure.count ≤ ENNReal.ofReal (M * ‖f‖) := by
    calc eLpNorm (fun k ↦ ∑' l, ker k l * ModSpace.toEllP n p f l) p Measure.count
        ≤ eLpNorm (fun k ↦ ∫⁻ l, K k l * ‖ModSpace.toEllP n p f l‖ₑ ∂Measure.count) p
            Measure.count :=
          eLpNorm_mono_eNorm_ae (measurable_of_countable _).aestronglyMeasurable
            (Eventually.of_forall fun k ↦ by
              rw [eNorm_eq_self, lintegral_count]
              exact eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum fun l ↦ by rw [eNorm_mul]))
      _ ≤ ENNReal.ofReal M * eLpNorm (fun l ↦ ‖ModSpace.toEllP n p f l‖ₑ) p Measure.count := by
          rwa [hpow] at hsch
      _ = ENNReal.ofReal (M * ‖f‖) := by
          rw [MeasureTheory.eLpNorm_eNorm _ (measurable_of_countable _).aestronglyMeasurable,
            eLpNorm_count_eq_ofReal_norm, (ModSpace.toEllP n p).norm_map, ← ENNReal.ofReal_mul hM0]
  have hmem : Memℓp (fun k : Lat n ↦ ∑' l : Lat n, ker k l * ModSpace.toEllP n p f l) p :=
    (memLp_count_iff_memℓp _ hp1).mp (hel.trans_lt ENNReal.ofReal_lt_top)
  refine ⟨hmem, fun hmem' ↦ ?_⟩
  rwa [← ENNReal.ofReal_le_ofReal_iff (by positivity), ← eLpNorm_count_eq_ofReal_norm
    (⟨fun k ↦ ∑' l, ker k l * ModSpace.toEllP n p f l, hmem'⟩ : ellP n p)]

private lemma locOpKernel_row_mul_summable {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (ς : ModPhase n 1) (g₁ g₂ : ModSpace n 1) (f : ModSpace n p) (k : Lat n) :
    Summable fun l : Lat n ↦
      locOpKernel ς (⇑(ModSpace.toEllP n 1 g₁)) (⇑(ModSpace.toEllP n 1 g₂)) k l *
        ModSpace.toEllP n p f l := by
  have hr := (locOpKernel_row_sum_le ς g₁ (ModSpace.mono le_top g₂) k).1
  rw [show (⇑(ModSpace.toEllP n ∞ (ModSpace.mono le_top g₂)) : Lat n → ℂ) =
      ⇑(ModSpace.toEllP n 1 g₂) from funext fun j ↦ modSpace_mono_toEllP le_top g₂ j] at hr
  exact Summable.of_norm ((hr.mul_right ‖f‖).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun l ↦ by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (toEllP_norm_apply_le f l) (norm_nonneg _))

/-- Discrete integral operator on $M^p(\mathbb{Z}^n)$ ($1 \le p \le \infty$) induced by the kernel
$\mathcal{K}$ of `eq53` (`main.tex:536-563`, label `pro5`). -/
def locOpKernelOp {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (ς : ModPhase n 1)
    (g₁ g₂ : ModSpace n 1) : ModSpace n p →L[ℂ] ModSpace n p :=
  let ker := locOpKernel ς (⇑(ModSpace.toEllP n 1 g₁)) (⇑(ModSpace.toEllP n 1 g₂))
  let M := max (‖g₁‖ * ‖ModSpace.mono (le_top : (1 : ℝ≥0∞) ≤ ∞) g₂‖)
    (‖ModSpace.mono (le_top : (1 : ℝ≥0∞) ≤ ∞) g₁‖ * ‖g₂‖) * ‖ς‖
  let L : ModSpace n p →ₗ[ℂ] ModSpace n p :=
    { toFun := fun f ↦ (ModSpace.toEllP n p).symm
        ⟨fun k ↦ ∑' l : Lat n, ker k l * ModSpace.toEllP n p f l,
          (locOpKernel_schur_memℓp_and_norm ς g₁ g₂ f).1⟩
      map_add' := fun f₁ f₂ ↦ by
        apply (ModSpace.toEllP n p).injective; ext k
        conv_lhs => rw [LinearIsometryEquiv.apply_symm_apply]
        conv_rhs => rw [map_add, lp.coeFn_add, Pi.add_apply,
          LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]
        change (∑' l, ker k l * ModSpace.toEllP n p (f₁ + f₂) l) =
          (∑' l, ker k l * ModSpace.toEllP n p f₁ l) + ∑' l, ker k l * ModSpace.toEllP n p f₂ l
        rw [← (locOpKernel_row_mul_summable ς g₁ g₂ f₁ k).tsum_add
          (locOpKernel_row_mul_summable ς g₁ g₂ f₂ k)]
        exact tsum_congr fun l ↦ by simp only [map_add, lp.coeFn_add, Pi.add_apply]; ring
      map_smul' := fun c f ↦ by
        apply (ModSpace.toEllP n p).injective; ext k
        conv_lhs => rw [LinearIsometryEquiv.apply_symm_apply]
        conv_rhs => rw [RingHom.id_apply, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
          LinearIsometryEquiv.apply_symm_apply]
        change (∑' l, ker k l * ModSpace.toEllP n p (c • f) l) =
          c * ∑' l, ker k l * ModSpace.toEllP n p f l
        rw [← tsum_mul_left]
        exact tsum_congr fun l ↦ by
          simp only [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]; ring }
  L.mkContinuous M fun f ↦ by
    change ‖(ModSpace.toEllP n p).symm
      ⟨fun k ↦ ∑' l : Lat n, ker k l * ModSpace.toEllP n p f l,
        (locOpKernel_schur_memℓp_and_norm ς g₁ g₂ f).1⟩‖ ≤ _
    rw [(ModSpace.toEllP n p).symm.norm_map]; exact (locOpKernel_schur_memℓp_and_norm ς g₁ g₂ f).2 _

theorem locOpKernelOp_apply {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (ς : ModPhase n 1)
    (g₁ g₂ : ModSpace n 1) (f : ModSpace n p) (k : Lat n) :
    ModSpace.toEllP n p (locOpKernelOp ς g₁ g₂ f) k = ∑' l : Lat n,
      locOpKernel ς (⇑(ModSpace.toEllP n 1 g₁)) (⇑(ModSpace.toEllP n 1 g₂)) k l *
        ModSpace.toEllP n p f l := by
  rw [locOpKernelOp, LinearMap.mkContinuous_apply]
  change ModSpace.toEllP n p ((ModSpace.toEllP n p).symm _) k = _
  rw [LinearIsometryEquiv.apply_symm_apply]

/-- **Proposition 4.11** (`pro5`, `main.tex:536-563`): Schur-test bound on $M^p(\mathbb{Z}^n)$. -/
theorem prop4_10_locOpMod_schur {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (ς : ModPhase n 1)
    (g₁ g₂ : ModSpace n 1) :
    ‖locOpKernelOp (p := p) ς g₁ g₂‖ ≤
      max (‖g₁‖ * ‖ModSpace.mono (le_top : (1 : ℝ≥0∞) ≤ ∞) g₂‖)
        (‖ModSpace.mono (le_top : (1 : ℝ≥0∞) ≤ ∞) g₁‖ * ‖g₂‖) * ‖ς‖ := by
  rw [locOpKernelOp]; exact LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- **Remark 4.12 (Kernel Agreement)** (`main.tex:565-567`): `locOpModGeneral` equals
`locOpKernelOp`. -/
theorem locOpMod_eq_locOpKernelOp {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (ς : ModPhase n 1)
    (g₁ g₂ : ModSpace n 1) :
    have : Fact (1 ≤ ENNReal.conjExponent p) := fact_one_le_conjExponent
    locOpModGeneral ς (ModSpace.mono Fact.out g₁) (ModSpace.mono Fact.out g₂) =
      locOpKernelOp (p := p) ς g₁ g₂ := by
  have : Fact (1 ≤ ENNReal.conjExponent p) := fact_one_le_conjExponent
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  refine ContinuousLinearMap.ext fun f ↦ (ModSpace.toEllP n p).injective ?_; ext k
  rw [locOpModGeneral_apply, locOpModGeneralFun_def, locOpKernelOp_apply]
  let F : Lat n → Lat n → Torus n → ℂ := fun m l w ↦
    (ModPhase.toPhaseFun ς (m, w) * conj (modFun w (transFun m (⇑(ModSpace.toEllP n 1 g₁))) l) *
      modFun w (transFun m (⇑(ModSpace.toEllP n 1 g₂))) k) * ModSpace.toEllP n p f l
  have hg₁ : (⇑(ModSpace.toEllP n (ENNReal.conjExponent p)
      (ModSpace.mono (q := ENNReal.conjExponent p) Fact.out g₁)) : Lat n → ℂ) =
      ⇑(ModSpace.toEllP n 1 g₁) := funext fun j ↦ modSpace_mono_toEllP Fact.out g₁ j
  have hg₂ : (⇑(ModSpace.toEllP n p (ModSpace.mono Fact.out g₂)) : Lat n → ℂ) =
      ⇑(ModSpace.toEllP n 1 g₂) := funext fun j ↦ modSpace_mono_toEllP Fact.out g₂ j
  have hsum_g₁ : ∀ m : Lat n, Summable fun l : Lat n ↦ ‖ModSpace.toEllP n 1 g₁ (l - m)‖ := fun m ↦
    ((Equiv.subRight m).summable_iff (f := fun u ↦ ‖ModSpace.toEllP n 1 g₁ u‖)).mpr
      (by simpa using (lp.memℓp (ModSpace.toEllP n 1 g₁)).summable one_pos)
  have hint_m : ∀ m : Lat n, (∑' l : Lat n, ∫ w : Torus n, F m l w) =
      ∫ w : Torus n, ∑' l : Lat n, F m l w := fun m ↦
    integral_tsum_of_bound (fun l ↦
      ((locOpKernel_integrand_integrable ς _ _ m k l).mul_const _).aestronglyMeasurable)
      (fun _ ↦ by positivity) ((hsum_g₁ m).mul_left (‖ς‖ * ‖g₂‖ * ‖f‖)) fun l w ↦ by
        dsimp only [F]; rw [norm_mul, norm_mul, norm_mul, Complex.norm_conj, modFun_apply,
          modFun_apply, transFun_apply, transFun_apply, norm_mul, norm_mul,
          UnitAddTorus.norm_mFourier_apply, UnitAddTorus.norm_mFourier_apply, one_mul, one_mul]
        have h1 := ς.norm_toPhaseFun_le (m, w)
        have h2m := toEllP_norm_apply_le g₂ (k - m); have h3l := toEllP_norm_apply_le f l
        calc _ ≤ ‖ς‖ * ‖ModSpace.toEllP n 1 g₁ (l - m)‖ * ‖g₂‖ * ‖f‖ := by gcongr
          _ = _ := by ring
  have henn : ∑' p : Lat n × Lat n, ‖∫ w : Torus n, F p.1 p.2 w‖ₑ < ∞ :=
    phase_ell1_double_tsum_enorm_lt_top (b := fun m l ↦ ∫ w : Torus n, F m l w)
      ς g₁ (‖g₂‖ * ‖f‖) (by positivity) fun m l ↦ by
        dsimp only [F]; rw [integral_mul_const, norm_mul]
        have h2m := toEllP_norm_apply_le g₂ (k - m); have h3l := toEllP_norm_apply_le f l
        have h0 := phaseSliceNorm_nonneg ς m
        calc ‖∫ w : Torus n, ModPhase.toPhaseFun ς (m, w) *
                conj (modFun w (transFun m (⇑(ModSpace.toEllP n 1 g₁))) l) *
                modFun w (transFun m (⇑(ModSpace.toEllP n 1 g₂))) k‖ *
              ‖ModSpace.toEllP n p f l‖
            ≤ (phaseSliceNorm ς m * ‖ModSpace.toEllP n 1 g₁ (l - m)‖ *
                ‖ModSpace.toEllP n 1 g₂ (k - m)‖) * ‖ModSpace.toEllP n p f l‖ :=
              mul_le_mul_of_nonneg_right (locOpKernel_term_norm_le ς _ _ m k l) (norm_nonneg _)
          _ ≤ (phaseSliceNorm ς m * ‖ModSpace.toEllP n 1 g₁ (l - m)‖ * ‖g₂‖) * ‖f‖ := by gcongr
          _ = ‖g₂‖ * ‖f‖ * phaseSliceNorm ς m * ‖ModSpace.toEllP n 1 g₁ (l - m)‖ := by ring
  calc (∑' m : Lat n, ∫ w : Torus n, _)
      = ∑' m : Lat n, ∫ w : Torus n, ∑' l : Lat n, F m l w :=
        tsum_congr fun m ↦ integral_congr_ae (Eventually.of_forall fun w ↦ by
          dsimp only; rw [hg₁, hg₂, stftFun_def, ← tsum_mul_left, ← tsum_mul_right]
          exact tsum_congr fun l ↦ by dsimp only [F]; ring)
    _ = ∑' m : Lat n, ∑' l : Lat n, ∫ w : Torus n, F m l w := tsum_congr fun m ↦ (hint_m m).symm
    _ = ∑' l : Lat n, ∑' m : Lat n, ∫ w : Torus n, F m l w :=
        (Summable.tsum_comm (summable_of_tsum_enorm_lt_top henn)).symm
    _ = ∑' l : Lat n, locOpKernel ς (⇑(ModSpace.toEllP n 1 g₁))
          (⇑(ModSpace.toEllP n 1 g₂)) k l * ModSpace.toEllP n p f l := tsum_congr fun l ↦ by
        rw [locOpKernel_def, ← tsum_mul_right]
        exact tsum_congr fun m ↦ by dsimp only [F]; rw [integral_mul_const]

/-! ### 3. Auxiliary Boundedness on $M^q(\mathbb{Z}^n)$ for $M^p$ Symbols -/

private lemma modPhase_pairing_add_right {n : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] (ς : ModPhase n p) (η₁ η₂ : ModPhase n q) :
    ModPhase.pairing ς (η₁ + η₂) = ModPhase.pairing ς η₁ + ModPhase.pairing ς η₂ := by
  have hsum : ∀ η : ModPhase n q, Summable fun k : Lat n × Lat n ↦
      ModPhase.toEllP n p ς k * conj (ModPhase.toEllP n q η k) := fun η ↦ by
    have hq_m := lp.memℓp (ModPhase.toEllP n q η)
    have hconj : Memℓp (fun k : Lat n × Lat n ↦ conj (ModPhase.toEllP n q η k)) q := by
      obtain rfl | rfl | hq := q.trichotomy
      · exact False.elim (not_lt.mpr (Fact.out : 1 ≤ (0 : ℝ≥0∞)) zero_lt_one)
      · obtain ⟨C, hC⟩ := hq_m.bddAbove
        exact memℓp_infty ⟨C, by rintro _ ⟨k, rfl⟩; simpa using hC ⟨k, rfl⟩⟩
      · exact memℓp_gen (by simpa using hq_m.summable hq)
    have hint := MeasureTheory.MemLp.integrable_mul
      (Lp.memLp (phaseEllPEquivLpCount n p (ModPhase.toEllP n p ς)))
      (Lp.memLp (phaseEllPEquivLpCount n q ⟨fun k ↦ conj (ModPhase.toEllP n q η k), hconj⟩))
    exact Summable.of_norm ((integrable_count_iff.mp hint).congr fun k ↦ by
      simp [phaseEllPEquivLpCount_apply])
  rw [ModPhase.pairing_def, ModPhase.pairing_def, ModPhase.pairing_def,
    ← (hsum η₁).tsum_add (hsum η₂)]
  exact tsum_congr fun k ↦ by rw [map_add, lp.coeFn_add, Pi.add_apply, map_add, mul_add]

private lemma modPhase_pairing_smul_right {n : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (ς : ModPhase n p) (c : ℂ) (η : ModPhase n q) :
    ModPhase.pairing ς (c • η) = conj c * ModPhase.pairing ς η := by
  rw [ModPhase.pairing_def, ModPhase.pairing_def, ← tsum_mul_left]
  exact tsum_congr fun k ↦ by
    rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, map_mul]; ring

private lemma stftFun_mod1_add_left {n : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)] (g : ModSpace n 1)
    (f₁ f₂ : ModSpace n q) (m : Lat n) (w : Torus n) :
    stftFun (⇑(ModSpace.toEllP n 1 g)) (⇑(ModSpace.toEllP n q (f₁ + f₂))) (m, w) =
      stftFun (⇑(ModSpace.toEllP n 1 g)) (⇑(ModSpace.toEllP n q f₁)) (m, w) +
        stftFun (⇑(ModSpace.toEllP n 1 g)) (⇑(ModSpace.toEllP n q f₂)) (m, w) := by
  have hs : ∀ f : ModSpace n q, Summable fun k : Lat n ↦
      ModSpace.toEllP n q f k * conj (ModSpace.toEllP n 1 g (k - m)) *
        UnitAddTorus.mFourier (-k) w := fun f ↦
    Summable.of_norm ((tsum_ell1_mul_le g f m).congr fun k ↦ by
      rw [norm_mul, norm_mul, Complex.norm_conj, UnitAddTorus.norm_mFourier_apply, mul_one,
        mul_comm])
  rw [stftFun_apply, stftFun_apply, stftFun_apply, ← (hs f₁).tsum_add (hs f₂)]
  exact tsum_congr fun k ↦ by rw [map_add, lp.coeFn_add, Pi.add_apply]; ring

private lemma stftProdModPhase_add_left {n : ℕ} {q₁ q₂ : ℝ≥0∞} [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)]
    [q₁.HolderConjugate q₂] (g₁ g₂ : ModSpace n 1) (f₁ f₂ : ModSpace n q₁) (h : ModSpace n q₂) :
    stftProdModPhase g₁ g₂ (f₁ + f₂) h =
      stftProdModPhase g₁ g₂ f₁ h + stftProdModPhase g₁ g₂ f₂ h :=
  modPhase_eq_of_toPhaseFun_eq fun m w ↦ by
    rw [ModPhase.toPhaseFun_add, stftProdModPhase_toPhaseFun, stftProdModPhase_toPhaseFun,
      stftProdModPhase_toPhaseFun, stftFun_mod1_add_left]; ring

private lemma stftProdModPhase_smul_left {n : ℕ} {q₁ q₂ : ℝ≥0∞} [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)]
    [q₁.HolderConjugate q₂] (c : ℂ) (g₁ g₂ : ModSpace n 1) (f : ModSpace n q₁)
    (h : ModSpace n q₂) :
    stftProdModPhase g₁ g₂ (c • f) h = c • stftProdModPhase g₁ g₂ f h :=
  modPhase_eq_of_toPhaseFun_eq fun m w ↦ by
    rw [ModPhase.toPhaseFun_smul, stftProdModPhase_toPhaseFun, stftProdModPhase_toPhaseFun,
      stftFun_mod_smul_left]; ring

private lemma stftProdModPhase_add_right {n : ℕ} {q₁ q₂ : ℝ≥0∞} [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)]
    [q₁.HolderConjugate q₂] (g₁ g₂ : ModSpace n 1) (f : ModSpace n q₁) (h₁ h₂ : ModSpace n q₂) :
    stftProdModPhase g₁ g₂ f (h₁ + h₂) =
      stftProdModPhase g₁ g₂ f h₁ + stftProdModPhase g₁ g₂ f h₂ :=
  modPhase_eq_of_toPhaseFun_eq fun m w ↦ by
    rw [ModPhase.toPhaseFun_add, stftProdModPhase_toPhaseFun, stftProdModPhase_toPhaseFun,
      stftProdModPhase_toPhaseFun, stftFun_mod1_add_left, map_add]; ring

private lemma stftProdModPhase_smul_right {n : ℕ} {q₁ q₂ : ℝ≥0∞} [Fact (1 ≤ q₁)] [Fact (1 ≤ q₂)]
    [q₁.HolderConjugate q₂] (c : ℂ) (g₁ g₂ : ModSpace n 1) (f : ModSpace n q₁)
    (h : ModSpace n q₂) :
    stftProdModPhase g₁ g₂ f (c • h) = conj c • stftProdModPhase g₁ g₂ f h :=
  modPhase_eq_of_toPhaseFun_eq fun m w ↦ by
    rw [ModPhase.toPhaseFun_smul, stftProdModPhase_toPhaseFun, stftProdModPhase_toPhaseFun,
      stftFun_mod_smul_left, map_mul]; ring

private lemma locOpMod_form_bound {n : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [Fact (1 ≤ ENNReal.conjExponent p)] [Fact (1 ≤ ENNReal.conjExponent q)]
    (ς : ModPhase n p) (g₁ g₂ : ModSpace n 1) (f : ModSpace n q)
    (h : ModSpace n (ENNReal.conjExponent q)) :
    have : (ENNReal.conjExponent q).HolderConjugate q :=
      (ENNReal.HolderConjugate.conjExponent Fact.out).symm
    ‖ModPhase.pairing ς (ModPhase.mono (q := ENNReal.conjExponent p) Fact.out
        (stftProdModPhase g₂ g₁ h f))‖ ≤ (‖ς‖ * ‖g₁‖ * ‖g₂‖) * ‖f‖ * ‖h‖ := by
  have : p.HolderConjugate (ENNReal.conjExponent p) := ENNReal.HolderConjugate.conjExponent Fact.out
  have : (ENNReal.conjExponent q).HolderConjugate q :=
    (ENNReal.HolderConjugate.conjExponent Fact.out).symm
  calc ‖ModPhase.pairing ς (ModPhase.mono (q := ENNReal.conjExponent p) Fact.out
          (stftProdModPhase g₂ g₁ h f))‖
      ≤ ‖ς‖ * ‖ModPhase.mono (q := ENNReal.conjExponent p) Fact.out
          (stftProdModPhase g₂ g₁ h f)‖ := ModPhase.norm_pairing_le _ _
    _ ≤ ‖ς‖ * ‖stftProdModPhase g₂ g₁ h f‖ :=
        mul_le_mul_of_nonneg_left (ModPhase.norm_mono_le _ _) (norm_nonneg ς)
    _ ≤ ‖ς‖ * (‖g₂‖ * ‖g₁‖ * ‖h‖ * ‖f‖) :=
        mul_le_mul_of_nonneg_left (stftProdModPhase_norm_le _ _ _ _) (norm_nonneg ς)
    _ = (‖ς‖ * ‖g₁‖ * ‖g₂‖) * ‖f‖ * ‖h‖ := by ring

/-- Auxiliary localization operator $\mathfrak{L}^{g_1, g_2}_\varsigma : M^q(\mathbb{Z}^n) \to
M^q(\mathbb{Z}^n)$ ($1 \le q \le \infty$) for $\varsigma \in M^p(\mathbb{Z}^n \times
\mathbb{T}^n)$ ($1 \le p \le \infty$) and $g_1, g_2 \in M^1(\mathbb{Z}^n)$. -/
def locOpMod {n : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] (ς : ModPhase n p)
    (g₁ g₂ : ModSpace n 1) : ModSpace n q →L[ℂ] ModSpace n q :=
  have : Fact (1 ≤ ENNReal.conjExponent p) := fact_one_le_conjExponent
  have : Fact (1 ≤ ENNReal.conjExponent q) := fact_one_le_conjExponent
  have : p.HolderConjugate (ENNReal.conjExponent p) := ENNReal.HolderConjugate.conjExponent Fact.out
  have : (ENNReal.conjExponent q).HolderConjugate q :=
    (ENNReal.HolderConjugate.conjExponent Fact.out).symm
  let B : ModSpace n q → ModSpace n (ENNReal.conjExponent q) → ℂ := fun f h ↦
    ModPhase.pairing ς (ModPhase.mono (q := ENNReal.conjExponent p) Fact.out
      (stftProdModPhase g₂ g₁ h f))
  modOpOfForm B
    (fun f₁ f₂ h ↦ by
      dsimp only [B]; rw [stftProdModPhase_add_right, map_add, modPhase_pairing_add_right])
    (fun c f h ↦ by
      dsimp only [B]; rw [stftProdModPhase_smul_right, map_smul, modPhase_pairing_smul_right,
        starRingEnd_self_apply])
    (fun f h₁ h₂ ↦ by
      dsimp only [B]; rw [stftProdModPhase_add_left, map_add, modPhase_pairing_add_right])
    (fun c f h ↦ by
      dsimp only [B]; rw [stftProdModPhase_smul_left, map_smul, modPhase_pairing_smul_right])
    (‖ς‖ * ‖g₁‖ * ‖g₂‖) (by positivity) fun f h ↦ locOpMod_form_bound ς g₁ g₂ f h

private lemma locOpMod_apply_single {n : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (ς : ModPhase n p) (g₁ g₂ : ModSpace n 1) (f : ModSpace n q) (k : Lat n) :
    have : Fact (1 ≤ ENNReal.conjExponent p) := fact_one_le_conjExponent
    have : Fact (1 ≤ ENNReal.conjExponent q) := fact_one_le_conjExponent
    have : (ENNReal.conjExponent q).HolderConjugate q :=
      (ENNReal.HolderConjugate.conjExponent Fact.out).symm
    ModSpace.toEllP n q (locOpMod ς g₁ g₂ f) k = ModPhase.pairing ς
      (ModPhase.mono (q := ENNReal.conjExponent p) Fact.out
        (stftProdModPhase g₂ g₁ (modSingle n (ENNReal.conjExponent q) k) f)) := by
  have : Fact (1 ≤ ENNReal.conjExponent p) := fact_one_le_conjExponent
  have : Fact (1 ≤ ENNReal.conjExponent q) := fact_one_le_conjExponent
  rw [locOpMod, modOpOfForm_apply_single]

/-- Auxiliary $M^p$-symbol / $M^1$-window boundedness on $M^q(\mathbb{Z}^n)$:
$\Vert \mathfrak{L}^{g_1, g_2}_\varsigma \Vert_{\mathcal{B}(M^q(\mathbb{Z}^n))} \le
\Vert \varsigma \Vert_{M^p} \Vert g_1 \Vert_{M^1} \Vert g_2 \Vert_{M^1}$. -/
theorem thm4_12_locOpMod {n : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (ς : ModPhase n p) (g₁ g₂ : ModSpace n 1) :
    ‖locOpMod (q := q) ς g₁ g₂‖ ≤ ‖ς‖ * ‖g₁‖ * ‖g₂‖ := by
  have : Fact (1 ≤ ENNReal.conjExponent p) := fact_one_le_conjExponent
  have : Fact (1 ≤ ENNReal.conjExponent q) := fact_one_le_conjExponent
  rw [locOpMod]; exact modOpOfForm_norm_le _ _ _ _ _ _ _ _

private lemma stftProdModPhase_modSingle_toEllP {n : ℕ} (g₁ g₂ f : ModSpace n 1) (k m r : Lat n) :
    have : Fact (1 ≤ ENNReal.conjExponent (1 : ℝ≥0∞)) := fact_one_le_conjExponent
    have : (ENNReal.conjExponent (1 : ℝ≥0∞)).HolderConjugate 1 :=
      (ENNReal.HolderConjugate.conjExponent Fact.out).symm
    ModPhase.toEllP n 1 (stftProdModPhase g₂ g₁ (modSingle n (ENNReal.conjExponent 1) k) f)
        (m, r) =
      conj (ModSpace.toEllP n 1 g₂ (k - m)) * conj (ModSpace.toEllP n 1 f (k - r)) *
        ModSpace.toEllP n 1 g₁ (k - r - m) := by
  have : Fact (1 ≤ ENNReal.conjExponent (1 : ℝ≥0∞)) := fact_one_le_conjExponent
  have : (ENNReal.conjExponent (1 : ℝ≥0∞)).HolderConjugate 1 :=
    (ENNReal.HolderConjugate.conjExponent Fact.out).symm
  dsimp only; let q' := ENNReal.conjExponent (1 : ℝ≥0∞)
  rw [← ModPhase.integral_toPhaseFun_mul_mFourier _ (m, r)]
  have heq : (fun w : Torus n ↦ ModPhase.toPhaseFun
      (stftProdModPhase g₂ g₁ (modSingle n q' k) f) (m, w) * UnitAddTorus.mFourier r w) =
      fun w ↦ ∑' j : Lat n, (conj (ModSpace.toEllP n 1 g₂ (k - m)) *
        conj (ModSpace.toEllP n 1 f j) * ModSpace.toEllP n 1 g₁ (j - m)) *
        UnitAddTorus.mFourier (j + r - k) w := by
    funext w; rw [stftProdModPhase_toPhaseFun, ← starRingEnd_self_apply
      (stftFun (⇑(ModSpace.toEllP n 1 g₂)) _ (m, w)), conj_stftFun_modSingle, modFun_apply,
      transFun_apply, stftFun_apply, Complex.conj_tsum, ← tsum_mul_left, ← tsum_mul_right]
    refine tsum_congr fun j ↦ ?_
    have hfour : UnitAddTorus.mFourier (-k) w * UnitAddTorus.mFourier j w *
        UnitAddTorus.mFourier r w = UnitAddTorus.mFourier (j + r - k) w := by
      rw [← UnitAddTorus.mFourier_add, ← UnitAddTorus.mFourier_add,
        show -k + j + r = j + r - k from by abel]
    simp only [map_mul, starRingEnd_self_apply, conj_mFourier, neg_neg]
    rw [← hfour]; ring
  rw [heq, ← integral_tsum_of_bound (fun j ↦ Continuous.aestronglyMeasurable (by fun_prop))
    (fun _ ↦ by positivity) ((tsum_ell1_mul_le g₁ f m).mul_left ‖ModSpace.toEllP n 1 g₂ (k - m)‖)
    fun j w ↦ by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_conj,
        UnitAddTorus.norm_mFourier_apply, mul_one, mul_assoc, mul_comm ‖ModSpace.toEllP n 1 f j‖]]
  have hsingle : ∀ j : Lat n, (∫ w : Torus n, (conj (ModSpace.toEllP n 1 g₂ (k - m)) *
      conj (ModSpace.toEllP n 1 f j) * ModSpace.toEllP n 1 g₁ (j - m)) *
      UnitAddTorus.mFourier (j + r - k) w) = if j = k - r then
        conj (ModSpace.toEllP n 1 g₂ (k - m)) * conj (ModSpace.toEllP n 1 f j) *
          ModSpace.toEllP n 1 g₁ (j - m) else 0 := fun j ↦ by
    rw [integral_const_mul, integral_mFourier_eq_ite]
    by_cases hj : j = k - r
    · simp [hj]
    · simp [hj, show j + r - k ≠ 0 from fun h0 ↦ hj (by rw [← sub_eq_zero.mp h0]; abel)]
  simp_rw [hsingle, tsum_ite_eq]

theorem locOpMod_pairing {n : ℕ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (ς : ModPhase n p) (g₁ g₂ : ModSpace n 1) (f : ModSpace n q)
    (h : ModSpace n (ENNReal.conjExponent q)) :
    have : Fact (1 ≤ ENNReal.conjExponent p) := fact_one_le_conjExponent
    have : Fact (1 ≤ ENNReal.conjExponent q) := fact_one_le_conjExponent
    ModSpace.pairing (locOpMod ς g₁ g₂ f) h = ModPhase.pairing ς
      (ModPhase.mono (q := ENNReal.conjExponent p) Fact.out (stftProdModPhase g₂ g₁ h f)) := by
  have : Fact (1 ≤ ENNReal.conjExponent p) := fact_one_le_conjExponent
  have : Fact (1 ≤ ENNReal.conjExponent q) := fact_one_le_conjExponent
  have : (ENNReal.conjExponent q).HolderConjugate q :=
    (ENNReal.HolderConjugate.conjExponent Fact.out).symm
  have : q.HolderConjugate (ENNReal.conjExponent q) := this.symm
  dsimp only
  rcases eq_or_ne q 1 with rfl | hq_ne1
  · let q' := ENNReal.conjExponent (1 : ℝ≥0∞)
    let c₀ : Lat n → (Lat n × Lat n) → ℂ := fun k mr ↦
      conj (ModSpace.toEllP n 1 g₂ (k - mr.1)) * conj (ModSpace.toEllP n 1 f (k - mr.2)) *
        ModSpace.toEllP n 1 g₁ (k - mr.2 - mr.1)
    let a : Lat n → (Lat n × Lat n) → ℂ := fun k mr ↦
      ModPhase.toEllP n p ς mr * conj (ModSpace.toEllP n q' h k * c₀ k mr)
    have hprod_sum : ∀ m r : Lat n,
        ModPhase.toEllP n 1 (stftProdModPhase g₂ g₁ h f) (m, r) =
          ∑' k : Lat n, ModSpace.toEllP n q' h k * c₀ k (m, r) := fun m r ↦ by
      rw [← ModPhase.integral_toPhaseFun_mul_mFourier _ (m, r)]
      have heq : (fun w : Torus n ↦ ModPhase.toPhaseFun (stftProdModPhase g₂ g₁ h f) (m, w) *
          UnitAddTorus.mFourier r w) = fun w ↦ ∑' k : Lat n, ModSpace.toEllP n q' h k *
          (ModPhase.toPhaseFun (stftProdModPhase g₂ g₁ (modSingle n q' k) f) (m, w) *
            UnitAddTorus.mFourier r w) := by
        funext w
        rw [stftProdModPhase_toPhaseFun, stftFun_apply, ← tsum_mul_right, ← tsum_mul_right]
        refine tsum_congr fun k ↦ ?_
        rw [stftProdModPhase_toPhaseFun, ← starRingEnd_self_apply
          (stftFun (⇑(ModSpace.toEllP n 1 g₂)) _ (m, w)), conj_stftFun_modSingle, modFun_apply,
          transFun_apply, map_mul, conj_mFourier]
        ring
      have hstft_le : ∀ m w,
          ‖stftFun (⇑(ModSpace.toEllP n 1 g₁)) (⇑(ModSpace.toEllP n 1 f)) (m, w)‖ ≤
            ‖f‖ * ‖g₁‖ := fun m w ↦ by
        let g₁' : ModSpace n q' := ModSpace.mono Fact.out g₁
        have hg : (⇑(ModSpace.toEllP n q' g₁') : Lat n → ℂ) = ⇑(ModSpace.toEllP n 1 g₁) :=
          funext fun j ↦ modSpace_mono_toEllP Fact.out g₁ j
        rw [← hg]
        exact (stftFun_mod_norm_le g₁' f m w).trans
          (mul_le_mul_of_nonneg_left (ModSpace.norm_mono_le _ g₁) (norm_nonneg _))
      rw [heq, ← integral_tsum_of_bound (fun k ↦ by
          have hc1 : Continuous fun w : Torus n ↦ ModPhase.toPhaseFun
              (stftProdModPhase g₂ g₁ (modSingle n q' k) f) (m, w) :=
            (stftProdModPhase g₂ g₁ (modSingle n q' k) f).toPhaseFun_continuous.comp
              (continuous_const.prodMk continuous_id)
          exact (continuous_const.mul (hc1.mul
            (UnitAddTorus.mFourier r).continuous)).aestronglyMeasurable)
        (fun _ ↦ by positivity) ((tsum_ell1_mul_le g₂ h m).mul_right (‖f‖ * ‖g₁‖)) fun k w ↦ by
          rw [norm_mul, norm_mul, UnitAddTorus.norm_mFourier_apply, mul_one,
            stftProdModPhase_toPhaseFun, norm_mul,
            ← Complex.norm_conj (stftFun (⇑(ModSpace.toEllP n 1 g₂)) _ _),
            conj_stftFun_modSingle, modFun_apply, transFun_apply, norm_mul,
            UnitAddTorus.norm_mFourier_apply, one_mul, Complex.norm_conj]
          exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hstft_le m w)
            (norm_nonneg _)) (norm_nonneg _)).trans_eq (by ring)]
      refine tsum_congr fun k ↦ ?_
      rw [integral_const_mul, ModPhase.integral_toPhaseFun_mul_mFourier _ (m, r),
        stftProdModPhase_modSingle_toEllP]
    have henn : ∑' km : Lat n × (Lat n × Lat n), ‖a km.1 km.2‖ₑ < ∞ := by
      let e : Lat n × (Lat n × Lat n) ≃ Lat n × Lat n × Lat n :=
        { toFun := fun x ↦ (x.1 - x.2.1, x.1 - x.2.2, x.1 - x.2.2 - x.2.1)
          invFun := fun y ↦ (y.1 + y.2.1 - y.2.2, y.2.1 - y.2.2, y.1 - y.2.2)
          left_inv := fun ⟨k, m, r⟩ ↦
            Prod.ext (by ext i; simp only [Pi.add_apply, Pi.sub_apply]; ring)
              (Prod.ext (by ext i; simp only [Pi.sub_apply]; ring)
                (by ext i; simp only [Pi.sub_apply]; ring))
          right_inv := fun ⟨u, v, w⟩ ↦
            Prod.ext (by ext i; simp only [Pi.add_apply, Pi.sub_apply]; ring)
              (Prod.ext (by ext i; simp only [Pi.add_apply, Pi.sub_apply]; ring)
                (by ext i; simp only [Pi.add_apply, Pi.sub_apply]; ring)) }
      have hς : ∀ mr, ‖ModPhase.toEllP n p ς mr‖ₑ ≤ ENNReal.ofReal ‖ς‖ := fun mr ↦ by
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal ((lp.norm_apply_le_norm
          (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' _ mr).trans_eq
          ((ModPhase.toEllP n p).norm_map ς))
      have hconj_en : ∀ z : ℂ, ‖conj z‖ₑ = ‖z‖ₑ := fun z ↦ by
        rw [← ofReal_norm, Complex.norm_conj, ofReal_norm]
      have ha_le : ∀ x : Lat n × (Lat n × Lat n), ‖a x.1 x.2‖ₑ ≤ ENNReal.ofReal (‖ς‖ * ‖h‖) *
          (‖ModSpace.toEllP n 1 g₂ (x.1 - x.2.1)‖ₑ * ‖ModSpace.toEllP n 1 f (x.1 - x.2.2)‖ₑ *
            ‖ModSpace.toEllP n 1 g₁ (x.1 - x.2.2 - x.2.1)‖ₑ) := fun ⟨k, m, r⟩ ↦ by
        dsimp only [a, c₀]; rw [eNorm_mul, hconj_en, eNorm_mul, eNorm_mul, eNorm_mul,
          hconj_en, hconj_en, ENNReal.ofReal_mul (norm_nonneg _)]
        have h1 := hς (m, r); have h2 := toEllP_enorm_apply_le h k
        exact (by gcongr : _ ≤ ENNReal.ofReal ‖ς‖ * (ENNReal.ofReal ‖h‖ *
          (‖ModSpace.toEllP n 1 g₂ (k - m)‖ₑ * ‖ModSpace.toEllP n 1 f (k - r)‖ₑ *
            ‖ModSpace.toEllP n 1 g₁ (k - r - m)‖ₑ))).trans_eq (by ring)
      calc ∑' x : Lat n × (Lat n × Lat n), ‖a x.1 x.2‖ₑ
          ≤ ENNReal.ofReal (‖ς‖ * ‖h‖) * ∑' x : Lat n × (Lat n × Lat n),
              ‖ModSpace.toEllP n 1 g₂ (x.1 - x.2.1)‖ₑ * ‖ModSpace.toEllP n 1 f (x.1 - x.2.2)‖ₑ *
                ‖ModSpace.toEllP n 1 g₁ (x.1 - x.2.2 - x.2.1)‖ₑ := by
            rw [← ENNReal.tsum_mul_left]; exact tsum_le_tsum ha_le
        _ = ENNReal.ofReal (‖ς‖ * ‖h‖) * (ENNReal.ofReal ‖g₂‖ * ENNReal.ofReal ‖f‖ *
              ENNReal.ofReal ‖g₁‖) := by
            congr 1
            have he_sum : (∑' x : Lat n × (Lat n × Lat n),
                ‖ModSpace.toEllP n 1 g₂ (x.1 - x.2.1)‖ₑ * ‖ModSpace.toEllP n 1 f (x.1 - x.2.2)‖ₑ *
                ‖ModSpace.toEllP n 1 g₁ (x.1 - x.2.2 - x.2.1)‖ₑ) =
                ∑' uvw : Lat n × Lat n × Lat n, ‖ModSpace.toEllP n 1 g₂ uvw.1‖ₑ *
                  ‖ModSpace.toEllP n 1 f uvw.2.1‖ₑ * ‖ModSpace.toEllP n 1 g₁ uvw.2.2‖ₑ := by
              simpa only [e, Equiv.coe_fn_mk] using e.tsum_eq fun uvw ↦
                ‖ModSpace.toEllP n 1 g₂ uvw.1‖ₑ * ‖ModSpace.toEllP n 1 f uvw.2.1‖ₑ *
                  ‖ModSpace.toEllP n 1 g₁ uvw.2.2‖ₑ
            rw [he_sum, tsum_prod']
            have hinner : ∀ u : Lat n, (∑' vw : Lat n × Lat n,
                ‖ModSpace.toEllP n 1 g₂ u‖ₑ * ‖ModSpace.toEllP n 1 f vw.1‖ₑ *
                  ‖ModSpace.toEllP n 1 g₁ vw.2‖ₑ) =
                ‖ModSpace.toEllP n 1 g₂ u‖ₑ * (ENNReal.ofReal ‖f‖ * ENNReal.ofReal ‖g₁‖) :=
              fun u ↦ by
                rw [tsum_prod']; simp_rw [mul_assoc, ENNReal.tsum_mul_left, tsum_enorm_ell1]
                rw [ENNReal.tsum_mul_right, tsum_enorm_ell1]
            simp_rw [hinner, ENNReal.tsum_mul_right, tsum_enorm_ell1, mul_assoc]
        _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top
            (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top) ENNReal.ofReal_lt_top)
    rw [ModSpace.pairing_def, ModPhase.pairing_def]
    have hL : ∀ k : Lat n, ModSpace.toEllP n 1 (locOpMod ς g₁ g₂ f) k *
        conj (ModSpace.toEllP n q' h k) = ∑' mr, a k mr := fun k ↦ by
      rw [locOpMod_apply_single, ModPhase.pairing_def, ← tsum_mul_right]
      exact tsum_congr fun ⟨m, r⟩ ↦ by
        dsimp only [a, c₀]; simp only [ModPhase.mono_toEllP, stftProdModPhase_modSingle_toEllP,
          map_mul, starRingEnd_self_apply]; ring
    have hR : ∀ mr : Lat n × Lat n, ModPhase.toEllP n p ς mr *
        conj (ModPhase.toEllP n (ENNReal.conjExponent p)
          (ModPhase.mono Fact.out (stftProdModPhase g₂ g₁ h f)) mr) = ∑' k, a k mr :=
      fun ⟨m, r⟩ ↦ by rw [ModPhase.mono_toEllP, hprod_sum m r, Complex.conj_tsum, ← tsum_mul_left]
    rw [tsum_congr hL]
    exact (Summable.tsum_comm (summable_of_tsum_enorm_lt_top henn)).symm.trans
      (tsum_congr fun mr ↦ (hR mr).symm)
  · rw [locOpMod]; exact modOpOfForm_pairing_of_ne_one _ _ _ _ _ _ _ _ hq_ne1 f h

theorem locOpMod_eq_locOp {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (ς : ModPhase n p)
    (g₁ g₂ : ModSpace n 1) (f : ModSpace n 2) :
    ModSpace.toEllP n 2 (locOpMod (q := 2) ς g₁ g₂ f) = locOp ς g₁ g₂ (ModSpace.toEllP n 2 f) := by
  have : Fact (1 ≤ ENNReal.conjExponent p) := fact_one_le_conjExponent
  have : Fact (1 ≤ ENNReal.conjExponent (2 : ℝ≥0∞)) := fact_one_le_conjExponent
  have : (2 : ℝ≥0∞).HolderConjugate 2 := holderConjugate_two_two
  ext k
  have hinner : ⟪ModSpace.toEllP n 2 (modSingle n 2 k),
      locOp ς g₁ g₂ (ModSpace.toEllP n 2 f)⟫_ℂ = locOp ς g₁ g₂ (ModSpace.toEllP n 2 f) k := by
    rw [lp.inner_eq_tsum, tsum_eq_single k]
    · rw [modSingle_toEllP]; simp [RCLike.inner_apply]
    · intro j hj; rw [modSingle_toEllP]; simp [RCLike.inner_apply, hj]
  rw [locOpMod_apply_single, ← hinner, locOp_inner_pairing]
  have heq : stftProdModPhase g₂ g₁ (modSingle n (ENNReal.conjExponent 2) k) f =
      stftProdModPhase g₂ g₁ ((ModSpace.toEllP n 2).symm (ModSpace.toEllP n 2 (modSingle n 2 k)))
        ((ModSpace.toEllP n 2).symm (ModSpace.toEllP n 2 f)) := by
    refine modPhase_eq_of_toPhaseFun_eq fun m w ↦ ?_
    rw [stftProdModPhase_toPhaseFun, stftProdModPhase_toPhaseFun,
      LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.symm_apply_apply]
    rw [show stftFun (⇑(ModSpace.toEllP n 1 g₂)) (⇑(ModSpace.toEllP n (ENNReal.conjExponent 2)
          (modSingle n (ENNReal.conjExponent 2) k))) (m, w) =
        stftFun (⇑(ModSpace.toEllP n 1 g₂)) (⇑(ModSpace.toEllP n 2 (modSingle n 2 k))) (m, w)
      from by
        rw [stftFun_def, stftFun_def]
        exact tsum_congr fun j ↦ by rw [modSingle_toEllP, modSingle_toEllP]]
  rw [ModPhase.pairing_def, ModPhase.pairing_def]
  exact tsum_congr fun mr ↦ by rw [ModPhase.mono_toEllP, ModPhase.mono_toEllP, heq]

theorem locOpMod_mono {n : ℕ} {p₁ p₂ q : ℝ≥0∞} [Fact (1 ≤ p₁)] [Fact (1 ≤ p₂)] [Fact (1 ≤ q)]
    (hp : p₁ ≤ p₂) (ς : ModPhase n p₁) (g₁ g₂ : ModSpace n 1) :
    locOpMod (q := q) (ModPhase.mono hp ς) g₁ g₂ = locOpMod (q := q) ς g₁ g₂ := by
  have : Fact (1 ≤ ENNReal.conjExponent p₁) := fact_one_le_conjExponent
  have : Fact (1 ≤ ENNReal.conjExponent p₂) := fact_one_le_conjExponent
  have : Fact (1 ≤ ENNReal.conjExponent q) := fact_one_le_conjExponent
  refine ContinuousLinearMap.ext fun f ↦ (ModSpace.toEllP n q).injective ?_; ext k
  rw [locOpMod_apply_single, locOpMod_apply_single, ModPhase.pairing_def, ModPhase.pairing_def]
  exact tsum_congr fun mr ↦ by rw [ModPhase.mono_toEllP, ModPhase.mono_toEllP, ModPhase.mono_toEllP]

theorem locOpMod_one_eq_locOpModGeneral {n : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (ς : ModPhase n 1) (g₁ g₂ : ModSpace n 1) :
    have : Fact (1 ≤ ENNReal.conjExponent q) := fact_one_le_conjExponent
    locOpMod (p := 1) (q := q) ς g₁ g₂ =
      locOpModGeneral ς (ModSpace.mono Fact.out g₁) (ModSpace.mono Fact.out g₂) := by
  have : Fact (1 ≤ ENNReal.conjExponent (1 : ℝ≥0∞)) := fact_one_le_conjExponent
  have : Fact (1 ≤ ENNReal.conjExponent q) := fact_one_le_conjExponent
  have : (ENNReal.conjExponent q).HolderConjugate q :=
    (ENNReal.HolderConjugate.conjExponent Fact.out).symm
  refine ContinuousLinearMap.ext fun f ↦ (ModSpace.toEllP n q).injective ?_; ext k
  rw [locOpMod_apply_single, locOpModGeneral_apply, locOpModGeneralFun_def]
  rw [show ModPhase.pairing ς (ModPhase.mono (q := ENNReal.conjExponent 1) Fact.out
        (stftProdModPhase g₂ g₁ (modSingle n (ENNReal.conjExponent q) k) f)) =
      ModPhase.pairing ς (ModPhase.mono le_top
        (stftProdModPhase g₂ g₁ (modSingle n (ENNReal.conjExponent q) k) f)) from by
    rw [ModPhase.pairing_def, ModPhase.pairing_def]
    exact tsum_congr fun _ ↦ by rw [ModPhase.mono_toEllP, ModPhase.mono_toEllP]]
  rw [ModPhase.pairing_eq_tsum_integral]
  refine tsum_congr fun m ↦ integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
  dsimp only; rw [stftProdModPhase_swap_conj]
  have hg₁ : (⇑(ModSpace.toEllP n (ENNReal.conjExponent q)
      (ModSpace.mono (q := ENNReal.conjExponent q) Fact.out g₁)) : Lat n → ℂ) =
      ⇑(ModSpace.toEllP n 1 g₁) := funext fun j ↦ modSpace_mono_toEllP Fact.out g₁ j
  have hg₂ : (⇑(ModSpace.toEllP n q (ModSpace.mono Fact.out g₂)) : Lat n → ℂ) =
      ⇑(ModSpace.toEllP n 1 g₂) := funext fun j ↦ modSpace_mono_toEllP Fact.out g₂ j
  rw [hg₁, hg₂, conj_stftFun_modSingle, mul_assoc]

end Papers.arxiv_2202_10791

end
