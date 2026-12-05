module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Walter Van Assche, Thomas Wolfs, "Multiple orthogonal polynomials associated with the exponential
integral", arXiv:2211.04858, https://arxiv.org/abs/2211.04858 (Stud. Appl. Math. 151 (2023),
no. 2, 411-449, DOI: 10.1111/sapm.12608). Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Analysis.OrthogonalPolynomials.GenLaguerre
public import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2211_04858.Laguerre
public import Papers.arxiv_2211_04858.TypeII

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Positive Simple Zeros, Interlacing, and Laguerre Upper Bounds for Type II MOPs

Formalizes the zero structure, Laguerre interlacing, largest-zero upper bound (Section 3.4,
Lemma L656–666) of Van Assche and Wolfs, *"Multiple orthogonal polynomials associated with the
exponential integral"* (`arXiv:2211.04858`), together with the explicit coefficient expansion and
positive simple zero structure of the type II multiple Laguerre polynomials of the first kind.

## Main declarations

* `typeIIZero`, `splits_typeIIMonicPoly`, `nodup_roots_typeIIMonicPoly`,
  `card_roots_typeIIMonicPoly`, `pos_of_mem_roots_typeIIMonicPoly`, `strictMono_typeIIZero`,
  `typeIIZero_pos`, `eval_typeIIZero`, `mem_roots_typeIIMonicPoly_iff_exists_typeIIZero`.
* `typeIIZero_le_genLaguerreZero`, `typeIIZero_lt_genLaguerreZero`.
* `genLaguerreZero_le`, `typeIIZero_le`, `tendsto_limsup_largest_typeIIZero_div_le`,
  `splits_typeIIDiffOp_genLaguerre`, `pos_of_mem_roots_typeIIDiffOp_genLaguerre`,
  `le_of_mem_roots_typeIIDiffOp_genLaguerre`.
* `laguerreStepOp_X_pow_mul`, `laguerreRodriguesOp_X_pow_mul`, `coeff_typeIIPoly_normalized`,
  `coeff_multiLaguerreII_normalized`, `multiLaguerreIIZero`, `splits_multiLaguerreII`,
  `nodup_roots_multiLaguerreII`, `card_roots_multiLaguerreII`,
  `pos_of_mem_roots_multiLaguerreII`, `strictMono_multiLaguerreIIZero`,
  `multiLaguerreIIZero_pos`, `eval_multiLaguerreIIZero`.

## Source correspondence

* `MOP_ExpInt_Rev.tex` (`arXiv:2211.04858`):
  - Section 3.4, Lemma (lines 656–666): `splits_typeIIMonicPoly`, `typeIIZero`,
    `typeIIZero_le_genLaguerreZero`, `typeIIZero_lt_genLaguerreZero`, `genLaguerreZero_le`,
    `typeIIZero_le`, `tendsto_limsup_largest_typeIIZero_div_le`.
  - Section 3.4 / Section 4.1 (lines 630–634): `coeff_typeIIPoly_normalized`,
    `coeff_multiLaguerreII_normalized`, `splits_multiLaguerreII`, `multiLaguerreIIZero`.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_04858

open Filter Finset Polynomial
open scoped Nat Topology

/-! ### 1. Private Helpers -/

section Helpers

private lemma ascPochhammer_eval_pos_of_pos {r : ℝ} (hr : 0 < r) (k : ℕ) :
    0 < (ascPochhammer ℝ k).eval r := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval]
    exact mul_pos ih (by linarith [Nat.cast_nonneg (α := ℝ) k])

private lemma ascPochhammer_eval_add_nat (r : ℝ) (a b : ℕ) :
    (ascPochhammer ℝ (a + b)).eval r =
      (ascPochhammer ℝ a).eval r * (ascPochhammer ℝ b).eval (r + (a : ℝ)) := by
  rw [← ascPochhammer_mul, eval_mul, eval_comp, eval_add, eval_X, eval_natCast]

private lemma factorial_mul_choose_eq_ascPochhammer (r : ℝ) (n : ℕ) :
    (n ! : ℝ) * Ring.choose (r + n - 1) n = (ascPochhammer ℝ n).eval r := by
  have h1 : (n ! : ℝ) * Ring.multichoose r n = (ascPochhammer ℕ n).smeval r := by
    simpa [nsmul_eq_mul] using Ring.factorial_nsmul_multichoose_eq_ascPochhammer r n
  rwa [Ring.multichoose_eq, ascPochhammer_smeval_eq_eval] at h1

private lemma choose_succ_mul_eq (r : ℝ) (k : ℕ) :
    ((k : ℝ) + 1) * Ring.choose r (k + 1) = (r - k) * Ring.choose r k := by
  have h := Ring.choose_smul_choose r (show k ≤ k + 1 from Nat.le_succ k)
  rw [Nat.choose_succ_self_right, Nat.add_sub_cancel_left, Ring.choose_one_right, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one] at h
  linear_combination h

private lemma ascPochhammer_eval_neg_eq_choose (r : ℝ) (k : ℕ) :
    (ascPochhammer ℝ k).eval (-r) = (-1 : ℝ) ^ k * (k ! : ℝ) * Ring.choose r k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ih, pow_succ, Nat.factorial_succ, Nat.cast_mul]
    have hstep := choose_succ_mul_eq r k
    push_cast
    linear_combination (-1 : ℝ) ^ k * (k ! : ℝ) * hstep

private lemma ascPochhammer_eval_neg_natCast_of_le {n k : ℕ} (hk : k ≤ n) :
    (ascPochhammer ℝ k).eval (-(n : ℝ)) = (-1 : ℝ) ^ k * (n ! : ℝ) / ((n - k)! : ℝ) := by
  rw [ascPochhammer_eval_neg_eq_choose (n : ℝ) k, Ring.choose_natCast]
  have hbin : (n.choose k : ℝ) * (k ! : ℝ) * ((n - k)! : ℝ) = (n ! : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  have hnk : ((n - k)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (n - k).factorial_ne_zero
  rw [eq_div_iff hnk]
  linear_combination (-1 : ℝ) ^ k * hbin

private lemma neg_one_pow_sq (n : ℕ) : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
  rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

private lemma orderEmbOfFin_eq_of_strictMono {d : ℕ} {S : Finset ℝ} (hcard : S.card = d)
    {s : Fin d → ℝ} (hs_mono : StrictMono s) (hs_img : S = univ.image s) :
    S.orderEmbOfFin hcard = s := by
  let f : Fin d ↪o ℝ := OrderEmbedding.ofStrictMono s hs_mono
  have huniq : f = S.orderEmbOfFin hcard :=
    S.orderEmbOfFin_unique' hcard fun i ↦ by
      rw [hs_img]; exact mem_image_of_mem s (mem_univ i)
  ext i
  exact congrFun (congrArg DFunLike.coe huniq.symm) i

private lemma roots_finset_data_of_strictMono {P : ℝ[X]} {d : ℕ} (hP : P ≠ 0)
    (hdeg : P.natDegree = d) {r : Fin d → ℝ} (hr_mono : StrictMono r)
    (hr_pos : ∀ i, 0 < r i) (hr_root : ∀ i, P.eval (r i) = 0) :
    P.Splits ∧ P.roots.Nodup ∧ P.roots.card = d ∧ P.roots.toFinset.card = d ∧
      (∀ x ∈ P.roots, 0 < x) ∧ P.roots.toFinset = univ.image r := by
  classical
  have hsub : univ.image r ⊆ P.roots.toFinset := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := mem_image.mp hx
    rw [Multiset.mem_toFinset, mem_roots hP, IsRoot.def]
    exact hr_root i
  have hcard_img : (univ.image r).card = d := by
    rw [card_image_of_injective _ hr_mono.injective, card_fin]
  have hle1 : d ≤ P.roots.toFinset.card := hcard_img.symm.trans_le (card_le_card hsub)
  have hle2 : P.roots.toFinset.card ≤ P.roots.card := Multiset.toFinset_card_le _
  have hle3 : P.roots.card ≤ d := by simpa [hdeg] using card_roots' P
  have hcard_fin : P.roots.toFinset.card = d := le_antisymm (hle2.trans hle3) hle1
  have hcard_roots : P.roots.card = d := le_antisymm hle3 (hle1.trans hle2)
  have heq : P.roots.toFinset = univ.image r :=
    (eq_of_subset_of_card_le hsub (by rw [hcard_fin, hcard_img])).symm
  have hnodup : P.roots.Nodup :=
    Multiset.toFinset_card_eq_card_iff_nodup.mp (hcard_fin.trans hcard_roots.symm)
  have hsplits : P.Splits := by
    rw [splits_iff_card_roots, hcard_roots, hdeg]
  have hpos : ∀ x ∈ P.roots, 0 < x := by
    intro x hx
    have hx' : x ∈ univ.image r := heq ▸ Multiset.mem_toFinset.mpr hx
    obtain ⟨i, -, rfl⟩ := mem_image.mp hx'
    exact hr_pos i
  exact ⟨hsplits, hnodup, hcard_roots, hcard_fin, hpos, heq⟩

private lemma exists_hasDerivAt_eq_zero_Ioi {f f' : ℝ → ℝ} {a : ℝ}
    (hfa : ContinuousWithinAt f (Set.Ici a) a) (ha0 : f a = 0)
    (htop : Tendsto f atTop (𝓝 0)) (hdiff : ∀ x > a, HasDerivAt f (f' x) x) :
    ∃ c > a, f' c = 0 := by
  by_cases hzero : ∀ x > a, f x = 0
  · refine ⟨a + 1, by linarith, ?_⟩
    have hconst : f =ᶠ[𝓝 (a + 1)] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds (by linarith : a < a + 1)] with x hx
      exact hzero x hx
    exact (hdiff (a + 1) (by linarith)).unique
      ((hasDerivAt_const (a + 1) (0 : ℝ)).congr_of_eventuallyEq hconst)
  · push Not at hzero
    obtain ⟨x₀, hx₀a, hx₀ne⟩ := hzero
    have hpos : 0 < |f x₀| := abs_pos.mpr hx₀ne
    have hM_ev : ∀ᶠ x in atTop, |f x| < |f x₀| := by
      have hlim : Tendsto (fun x ↦ |f x|) atTop (𝓝 0) := by
        simpa using htop.abs
      exact hlim.eventually (gt_mem_nhds hpos)
    obtain ⟨M, hM⟩ := eventually_atTop.mp hM_ev
    set b := max M (x₀ + 1)
    have hxb : x₀ < b := lt_of_lt_of_le (by linarith) (le_max_right M (x₀ + 1))
    have hab : a < b := hx₀a.trans hxb
    have hcont_Icc : ContinuousOn f (Set.Icc a b) := by
      intro x hx
      rcases eq_or_lt_of_le hx.1 with rfl | hxa
      · exact hfa.mono Set.Icc_subset_Ici_self
      · exact (hdiff x hxa).continuousAt.continuousWithinAt
    have hM_lt : |f b| < |f x₀| := hM b (le_max_left M (x₀ + 1))
    rcases lt_or_gt_of_ne hx₀ne with hneg | hgt
    · obtain ⟨c, hcIcc, hcmin⟩ := isCompact_Icc.exists_isMinOn
        (Set.nonempty_Icc.mpr hab.le) hcont_Icc
      have hcle : f c ≤ f x₀ := hcmin ⟨hx₀a.le, hxb.le⟩
      have hca : c ≠ a := fun h ↦ by linarith [h ▸ hcle]
      have hcb : c ≠ b := fun h ↦ by
        rw [h] at hcle
        have h1 : -|f x₀| < f b := (abs_lt.mp hM_lt).1
        rw [abs_of_neg hneg] at h1
        linarith
      have hcIoo : c ∈ Set.Ioo a b :=
        ⟨lt_of_le_of_ne hcIcc.1 hca.symm, lt_of_le_of_ne hcIcc.2 hcb⟩
      have hloc : IsLocalMin f c := hcmin.isLocalMin (Icc_mem_nhds hcIoo.1 hcIoo.2)
      exact ⟨c, hcIoo.1, hloc.hasDerivAt_eq_zero (hdiff c hcIoo.1)⟩
    · obtain ⟨c, hcIcc, hcmax⟩ := isCompact_Icc.exists_isMaxOn
        (Set.nonempty_Icc.mpr hab.le) hcont_Icc
      have hcge : f x₀ ≤ f c := hcmax ⟨hx₀a.le, hxb.le⟩
      have hca : c ≠ a := fun h ↦ by linarith [h ▸ hcge]
      have hcb : c ≠ b := fun h ↦ by
        rw [h] at hcge
        have h1 : f b < |f x₀| := (abs_lt.mp hM_lt).2
        rw [abs_of_pos hgt] at h1
        linarith
      have hcIoo : c ∈ Set.Ioo a b :=
        ⟨lt_of_le_of_ne hcIcc.1 hca.symm, lt_of_le_of_ne hcIcc.2 hcb⟩
      have hloc : IsLocalMax f c := hcmax.isLocalMax (Icc_mem_nhds hcIoo.1 hcIoo.2)
      exact ⟨c, hcIoo.1, hloc.hasDerivAt_eq_zero (hdiff c hcIoo.1)⟩

end Helpers

/-! ### 2. Zero Preservation and Interlacing for `typeIIStepOp` and `typeIIPoly` -/

section TypeIIZeroStructure

private lemma ne_zero_and_natDegree_typeIIStepOp {γ : ℝ} (hγ : -1 < γ) {P : ℝ[X]} (hP : P ≠ 0) :
    typeIIStepOp γ P ≠ 0 ∧ (typeIIStepOp γ P).natDegree = P.natDegree := by
  have hle : (typeIIStepOp γ P).natDegree ≤ P.natDegree := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
    rw [coeff_typeIIStepOp, coeff_eq_zero_of_natDegree_lt hk, mul_zero]
  have hne_top : (typeIIStepOp γ P).coeff P.natDegree ≠ 0 := by
    rw [coeff_typeIIStepOp]
    refine mul_ne_zero (by linarith [Nat.cast_nonneg (α := ℝ) P.natDegree]) ?_
    exact leadingCoeff_ne_zero.mpr hP
  have hne : typeIIStepOp γ P ≠ 0 := by
    intro hz; rw [hz, coeff_zero] at hne_top; exact hne_top rfl
  exact ⟨hne, le_antisymm hle (le_natDegree_of_ne_zero hne_top)⟩

private lemma exists_strictMono_roots_typeIIStepOp {γ : ℝ} (hγ : -1 < γ) {d : ℕ}
    {P : ℝ[X]} (r : Fin d → ℝ) (hr_mono : StrictMono r) (hr_pos : ∀ i, 0 < r i)
    (hr_root : ∀ i, P.eval (r i) = 0) :
    ∃ s : Fin d → ℝ, StrictMono s ∧ (∀ i, 0 < s i) ∧ (∀ i, s i < r i) ∧
      ∀ i, (typeIIStepOp γ P).eval (s i) = 0 := by
  cases d with
  | zero =>
    exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
      fun i ↦ Fin.elim0 i⟩
  | succ m =>
    let F : ℝ → ℝ := fun t ↦ t ^ (γ + 1) * P.eval t
    have hF_cont : Continuous F :=
      (continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)).mul (contDiff_poly_eval P).continuous
    have hF_zero : F 0 = 0 := by simp [F, Real.zero_rpow (by linarith : γ + 1 ≠ 0)]
    have hF_root : ∀ i : Fin (m + 1), F (r i) = 0 := fun i ↦ by simp [F, hr_root i]
    have hroot_of_deriv : ∀ {c : ℝ}, 0 < c → c ^ γ * (typeIIStepOp γ P).eval c = 0 →
        (typeIIStepOp γ P).eval c = 0 := fun hc h ↦
      (mul_eq_zero.mp h).resolve_left (Real.rpow_pos_of_pos hc γ).ne'
    have hF_deriv : ∀ t > 0, HasDerivAt F (t ^ γ * (typeIIStepOp γ P).eval t) t := by
      intro t ht
      simpa only [add_sub_cancel_right] using hasDerivAt_rpow_mul_poly (γ + 1) P ht
    have hex0 : ∃ c ∈ Set.Ioo (0 : ℝ) (r 0), (typeIIStepOp γ P).eval c = 0 := by
      obtain ⟨c, hc, hFc⟩ := exists_hasDerivAt_eq_zero (hr_pos 0) hF_cont.continuousOn
        (hF_zero.trans (hF_root 0).symm) fun t ht ↦ hF_deriv t ht.1
      exact ⟨c, hc, hroot_of_deriv hc.1 hFc⟩
    have hex_mid : ∀ i : Fin m,
        ∃ c ∈ Set.Ioo (r i.castSucc) (r i.succ), (typeIIStepOp γ P).eval c = 0 := by
      intro i
      obtain ⟨c, hc, hFc⟩ := exists_hasDerivAt_eq_zero (hr_mono i.castSucc_lt_succ)
        hF_cont.continuousOn ((hF_root i.castSucc).trans (hF_root i.succ).symm)
        fun t ht ↦ hF_deriv t ((hr_pos i.castSucc).trans ht.1)
      exact ⟨c, hc, hroot_of_deriv ((hr_pos i.castSucc).trans hc.1) hFc⟩
    choose c₀ hc₀_Ioo hc₀_root using hex0
    choose cm hcm_Ioo hcm_root using hex_mid
    let s : Fin (m + 1) → ℝ := fun k ↦
      if hk : k.val = 0 then c₀ else cm ⟨k.val - 1, by omega⟩
    have hs_pos : ∀ k, 0 < s k := by
      intro k; dsimp only [s]; split_ifs with hk
      · exact hc₀_Ioo.1
      · exact (hr_pos _).trans (hcm_Ioo _).1
    have hs_lt : ∀ k, s k < r k := by
      intro k; dsimp only [s]; split_ifs with hk
      · convert hc₀_Ioo.2 using 2; ext; simp [hk]
      · convert (hcm_Ioo ⟨k.val - 1, by omega⟩).2 using 2; ext; simp; omega
    have hs_root : ∀ k, (typeIIStepOp γ P).eval (s k) = 0 := by
      intro k; dsimp only [s]; split_ifs with hk
      · exact hc₀_root
      · exact hcm_root _
    have hs_mono : StrictMono s := by
      rw [Fin.strictMono_iff_lt_succ]
      intro i
      dsimp only [s]
      by_cases hi0 : i.val = 0
      · have hi1 : ¬ (i.succ : ℕ) = 0 := by simp
        simp only [Fin.val_castSucc, hi0, ↓reduceDIte, hi1]
        have hidx : (⟨(i.succ : ℕ) - 1, by omega⟩ : Fin m).castSucc = (0 : Fin (m + 1)) := by
          ext; simp [hi0]
        exact hc₀_Ioo.2.trans (hidx ▸ (hcm_Ioo ⟨(i.succ : ℕ) - 1, by omega⟩).1)
      · have hi1 : ¬ (i.succ : ℕ) = 0 := by simp
        simp only [Fin.val_castSucc, hi0, ↓reduceDIte, hi1]
        have hidx : (⟨i.val - 1, by omega⟩ : Fin m).succ =
            (⟨(i.succ : ℕ) - 1, by omega⟩ : Fin m).castSucc := by
          ext; simp; omega
        exact (hcm_Ioo ⟨i.val - 1, by omega⟩).2.trans
          (hidx ▸ (hcm_Ioo ⟨(i.succ : ℕ) - 1, by omega⟩).1)
    exact ⟨s, hs_mono, hs_pos, hs_lt, hs_root⟩

private lemma exists_strictMono_roots_typeIIDiffOp (m : ℕ) :
    ∀ {γ : ℝ}, -1 < γ → ∀ {d : ℕ} {P : ℝ[X]}, P ≠ 0 → P.natDegree = d →
      ∀ r : Fin d → ℝ, StrictMono r → (∀ i, 0 < r i) → (∀ i, P.eval (r i) = 0) →
        typeIIDiffOp γ m P ≠ 0 ∧ (typeIIDiffOp γ m P).natDegree = d ∧
          ∃ s : Fin d → ℝ, StrictMono s ∧ (∀ i, 0 < s i) ∧
            (m = 0 → s = r) ∧ (1 ≤ m → ∀ i, s i < r i) ∧ (∀ i, s i ≤ r i) ∧
            ∀ i, (typeIIDiffOp γ m P).eval (s i) = 0 := by
  induction m with
  | zero =>
    intro γ _ d P hP hdeg r hr_mono hr_pos hr_root
    simp only [typeIIDiffOp_zero]
    exact ⟨hP, hdeg, r, hr_mono, hr_pos, fun _ ↦ rfl, fun h ↦ by omega, fun _ ↦ le_rfl, hr_root⟩
  | succ m ih =>
    intro γ hγ d P hP hdeg r hr_mono hr_pos hr_root
    obtain ⟨hne1, hdeg1, s1, hs1_mono, hs1_pos, -, -, hs1_le, hs1_root⟩ :=
      ih (γ := γ + 1) (by linarith) hP hdeg r hr_mono hr_pos hr_root
    obtain ⟨hne2, hdeg2⟩ := ne_zero_and_natDegree_typeIIStepOp hγ hne1
    obtain ⟨s2, hs2_mono, hs2_pos, hs2_lt, hs2_root⟩ :=
      exists_strictMono_roots_typeIIStepOp (γ := γ) hγ s1 hs1_mono hs1_pos hs1_root
    refine ⟨by simpa [typeIIDiffOp_succ] using hne2,
      by simpa [typeIIDiffOp_succ] using hdeg1 ▸ hdeg2,
      s2, hs2_mono, hs2_pos, fun h ↦ by omega, fun _ i ↦ (hs2_lt i).trans_le (hs1_le i),
      fun i ↦ ((hs2_lt i).trans_le (hs1_le i)).le,
      by simpa [typeIIDiffOp_succ] using hs2_root⟩

private lemma typeIIPoly_root_data {α ν : ℝ} (hα : -1 < α) (hαν : -1 < α + ν) (n₁ n₂ : ℕ) :
    typeIIPoly α ν n₁ n₂ ≠ 0 ∧
      (typeIIPoly α ν n₁ n₂).Splits ∧
      (typeIIPoly α ν n₁ n₂).roots.Nodup ∧
      (typeIIPoly α ν n₁ n₂).roots.card = n₁ + n₂ ∧
      (typeIIPoly α ν n₁ n₂).roots.toFinset.card = n₁ + n₂ ∧
      (∀ x ∈ (typeIIPoly α ν n₁ n₂).roots, 0 < x) ∧
      ∃ s : Fin (n₁ + n₂) → ℝ, StrictMono s ∧ (∀ i, 0 < s i) ∧
        (n₂ = 0 → s = Polynomial.genLaguerreZero α (n₁ + n₂)) ∧
        (1 ≤ n₂ → ∀ i, s i < Polynomial.genLaguerreZero α (n₁ + n₂) i) ∧
        (∀ i, s i ≤ Polynomial.genLaguerreZero α (n₁ + n₂) i) ∧
        (typeIIPoly α ν n₁ n₂).roots.toFinset = univ.image s ∧
        ∀ i, (typeIIPoly α ν n₁ n₂).eval (s i) = 0 := by
  have hPne : genLaguerre ℝ α (n₁ + n₂) ≠ 0 := genLaguerre_ne_zero ℝ α (n₁ + n₂)
  have hPdeg : (genLaguerre ℝ α (n₁ + n₂)).natDegree = n₁ + n₂ := natDegree_genLaguerre ℝ α _
  obtain ⟨hne, hdeg, s, hs_mono, hs_pos, hs0, hs_lt, hs_le, hs_root⟩ :=
    exists_strictMono_roots_typeIIDiffOp n₂ hαν hPne hPdeg (genLaguerreZero α (n₁ + n₂))
      (strictMono_genLaguerreZero hα _) (genLaguerreZero_pos hα _) (eval_genLaguerreZero hα _)
  rw [← typeIIPoly_def] at hne hdeg hs_root
  obtain ⟨hsplits, hnodup, hcard, hcard_fin, hpos, heq⟩ :=
    roots_finset_data_of_strictMono hne hdeg hs_mono hs_pos hs_root
  exact ⟨hne, hsplits, hnodup, hcard, hcard_fin, hpos, s, hs_mono, hs_pos, hs0, hs_lt, hs_le,
    heq, hs_root⟩

/-- `typeIIPoly α ν n₁ n₂` is nonzero whenever `-1 < α + ν`. -/
theorem typeIIPoly_ne_zero {α ν : ℝ} (hαν : -1 < α + ν) (n₁ n₂ : ℕ) :
    typeIIPoly α ν n₁ n₂ ≠ 0 := by
  rw [← leadingCoeff_ne_zero, leadingCoeff_typeIIPoly hαν n₁ n₂]
  exact div_ne_zero
    (mul_ne_zero (pow_ne_zero _ (by norm_num))
      (ascPochhammer_eval_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) (n₁ + n₂)]) n₂).ne')
    (Nat.cast_ne_zero.mpr (n₁ + n₂).factorial_ne_zero)

/-- `typeIIMonicPoly α ν n₁ n₂` is nonzero whenever `-1 < α + ν`. -/
theorem typeIIMonicPoly_ne_zero {α ν : ℝ} (hαν : -1 < α + ν) (n₁ n₂ : ℕ) :
    typeIIMonicPoly α ν n₁ n₂ ≠ 0 :=
  (typeIIMonicPoly_monic hαν n₁ n₂).ne_zero

/-- `typeIIMonicPoly` and `typeIIPoly` share the same multiset of roots when `-1 < α + ν`. -/
theorem roots_typeIIMonicPoly_eq {α ν : ℝ} (hαν : -1 < α + ν) (n₁ n₂ : ℕ) :
    (typeIIMonicPoly α ν n₁ n₂).roots = (typeIIPoly α ν n₁ n₂).roots := by
  rw [typeIIMonicPoly_def, roots_C_mul _ (typeIINormConst_ne_zero hαν n₁ n₂)]

/-- For `-1 < α` and `-1 < α + ν`, `typeIIPoly α ν n₁ n₂` splits over `ℝ`. -/
theorem splits_typeIIPoly {α ν : ℝ} (hα : -1 < α) (hαν : -1 < α + ν) (n₁ n₂ : ℕ) :
    (typeIIPoly α ν n₁ n₂).Splits :=
  (typeIIPoly_root_data hα hαν n₁ n₂).2.1

/-- For `-1 < α` and `-1 < α + ν`, the roots of `typeIIPoly α ν n₁ n₂` are simple. -/
theorem nodup_roots_typeIIPoly {α ν : ℝ} (hα : -1 < α) (hαν : -1 < α + ν) (n₁ n₂ : ℕ) :
    (typeIIPoly α ν n₁ n₂).roots.Nodup :=
  (typeIIPoly_root_data hα hαν n₁ n₂).2.2.1

/-- For `-1 < α` and `-1 < α + ν`, `typeIIPoly α ν n₁ n₂` has `n₁ + n₂` real roots. -/
theorem card_roots_typeIIPoly {α ν : ℝ} (hα : -1 < α) (hαν : -1 < α + ν) (n₁ n₂ : ℕ) :
    (typeIIPoly α ν n₁ n₂).roots.card = n₁ + n₂ :=
  (typeIIPoly_root_data hα hαν n₁ n₂).2.2.2.1

/-- For `-1 < α` and `-1 < α + ν`, every root of `typeIIPoly α ν n₁ n₂` is strictly positive. -/
theorem pos_of_mem_roots_typeIIPoly {α ν : ℝ} (hα : -1 < α) (hαν : -1 < α + ν) (n₁ n₂ : ℕ)
    {x : ℝ} (hx : x ∈ (typeIIPoly α ν n₁ n₂).roots) : 0 < x :=
  (typeIIPoly_root_data hα hαν n₁ n₂).2.2.2.2.2.1 x hx

/-- For `-1 < α` and `-1 < α + ν`, `typeIIMonicPoly α ν n₁ n₂` splits over `ℝ`. -/
theorem splits_typeIIMonicPoly {α ν : ℝ} (hα : -1 < α) (hαν : -1 < α + ν) (n₁ n₂ : ℕ) :
    (typeIIMonicPoly α ν n₁ n₂).Splits := by
  rw [typeIIMonicPoly_def]
  exact Splits.mul (Splits.C _) (splits_typeIIPoly hα hαν n₁ n₂)

/-- For `-1 < α` and `-1 < α + ν`, the roots of `typeIIMonicPoly α ν n₁ n₂` are simple. -/
theorem nodup_roots_typeIIMonicPoly {α ν : ℝ} (hα : -1 < α) (hαν : -1 < α + ν) (n₁ n₂ : ℕ) :
    (typeIIMonicPoly α ν n₁ n₂).roots.Nodup := by
  rw [roots_typeIIMonicPoly_eq hαν]
  exact nodup_roots_typeIIPoly hα hαν n₁ n₂

/-- For `-1 < α` and `-1 < α + ν`, `typeIIMonicPoly α ν n₁ n₂` has `n₁ + n₂` real roots. -/
theorem card_roots_typeIIMonicPoly {α ν : ℝ} (hα : -1 < α) (hαν : -1 < α + ν) (n₁ n₂ : ℕ) :
    (typeIIMonicPoly α ν n₁ n₂).roots.card = n₁ + n₂ := by
  rw [roots_typeIIMonicPoly_eq hαν]
  exact card_roots_typeIIPoly hα hαν n₁ n₂

/-- For `-1 < α` and `-1 < α + ν`, `typeIIMonicPoly α ν n₁ n₂` has `n₁ + n₂` distinct roots. -/
theorem card_roots_toFinset_typeIIMonicPoly {α ν : ℝ} (hα : -1 < α) (hαν : -1 < α + ν)
    (n₁ n₂ : ℕ) : (typeIIMonicPoly α ν n₁ n₂).roots.toFinset.card = n₁ + n₂ := by
  rw [roots_typeIIMonicPoly_eq hαν]
  exact (typeIIPoly_root_data hα hαν n₁ n₂).2.2.2.2.1

/-- For `-1 < α` and `-1 < α + ν`, every root of `typeIIMonicPoly α ν n₁ n₂` is positive. -/
theorem pos_of_mem_roots_typeIIMonicPoly {α ν : ℝ} (hα : -1 < α) (hαν : -1 < α + ν)
    (n₁ n₂ : ℕ) {x : ℝ} (hx : x ∈ (typeIIMonicPoly α ν n₁ n₂).roots) : 0 < x := by
  rw [roots_typeIIMonicPoly_eq hαν] at hx
  exact pos_of_mem_roots_typeIIPoly hα hαν n₁ n₂ hx

/-- The `k`-th smallest real zero of `typeIIMonicPoly α ν n₁ n₂` (and `typeIIPoly α ν n₁ n₂`),
ordered increasingly, and `0` outside the splitting regime. -/
def typeIIZero (α ν : ℝ) (n₁ n₂ : ℕ) (k : Fin (n₁ + n₂)) : ℝ :=
  if h : (typeIIMonicPoly α ν n₁ n₂).roots.toFinset.card = n₁ + n₂ then
    (typeIIMonicPoly α ν n₁ n₂).roots.toFinset.orderEmbOfFin h k
  else 0

/-- Definitional expansion of `typeIIZero`. -/
theorem typeIIZero_def (α ν : ℝ) (n₁ n₂ : ℕ) (k : Fin (n₁ + n₂)) :
    typeIIZero α ν n₁ n₂ k =
      if h : (typeIIMonicPoly α ν n₁ n₂).roots.toFinset.card = n₁ + n₂ then
        (typeIIMonicPoly α ν n₁ n₂).roots.toFinset.orderEmbOfFin h k
      else 0 := by
  rw [typeIIZero]

/-- For `-1 < α` and `-1 < α + ν`, `typeIIZero α ν n₁ n₂` is strictly increasing. -/
theorem strictMono_typeIIZero {α ν : ℝ} (hα : -1 < α) (hαν : -1 < α + ν) (n₁ n₂ : ℕ) :
    StrictMono (typeIIZero α ν n₁ n₂) := by
  intro i j hij
  have hcard := card_roots_toFinset_typeIIMonicPoly hα hαν n₁ n₂
  simp only [typeIIZero_def, hcard, ↓reduceDIte]
  exact ((typeIIMonicPoly α ν n₁ n₂).roots.toFinset.orderEmbOfFin hcard).strictMono hij

/-- Every ordered zero `typeIIZero α ν n₁ n₂ k` belongs to `(typeIIMonicPoly α ν n₁ n₂).roots`. -/
theorem typeIIZero_mem_roots {α ν : ℝ} (hα : -1 < α) (hαν : -1 < α + ν) (n₁ n₂ : ℕ)
    (k : Fin (n₁ + n₂)) : typeIIZero α ν n₁ n₂ k ∈ (typeIIMonicPoly α ν n₁ n₂).roots := by
  have hcard := card_roots_toFinset_typeIIMonicPoly hα hαν n₁ n₂
  simp only [typeIIZero_def, hcard, ↓reduceDIte]
  exact Multiset.mem_toFinset.mp (orderEmbOfFin_mem _ hcard k)

/-- Every ordered zero `typeIIZero α ν n₁ n₂ k` is strictly positive. -/
theorem typeIIZero_pos {α ν : ℝ} (hα : -1 < α) (hαν : -1 < α + ν) (n₁ n₂ : ℕ)
    (k : Fin (n₁ + n₂)) : 0 < typeIIZero α ν n₁ n₂ k :=
  pos_of_mem_roots_typeIIMonicPoly hα hαν n₁ n₂ (typeIIZero_mem_roots hα hαν n₁ n₂ k)

/-- `typeIIMonicPoly α ν n₁ n₂` vanishes at `typeIIZero α ν n₁ n₂ k`. -/
@[simp]
theorem eval_typeIIZero {α ν : ℝ} (hα : -1 < α) (hαν : -1 < α + ν) (n₁ n₂ : ℕ)
    (k : Fin (n₁ + n₂)) : (typeIIMonicPoly α ν n₁ n₂).eval (typeIIZero α ν n₁ n₂ k) = 0 :=
  (mem_roots (typeIIMonicPoly_ne_zero hαν n₁ n₂)).mp (typeIIZero_mem_roots hα hαν n₁ n₂ k)

/-- `typeIIPoly α ν n₁ n₂` vanishes at `typeIIZero α ν n₁ n₂ k`. -/
@[simp]
theorem eval_typeIIPoly_typeIIZero {α ν : ℝ} (hα : -1 < α) (hαν : -1 < α + ν) (n₁ n₂ : ℕ)
    (k : Fin (n₁ + n₂)) : (typeIIPoly α ν n₁ n₂).eval (typeIIZero α ν n₁ n₂ k) = 0 := by
  have hmem := typeIIZero_mem_roots hα hαν n₁ n₂ k
  rw [roots_typeIIMonicPoly_eq hαν] at hmem
  exact (mem_roots (typeIIPoly_ne_zero hαν n₁ n₂)).mp hmem

/-- Membership in `(typeIIMonicPoly α ν n₁ n₂).roots` is equivalent to being `typeIIZero`. -/
theorem mem_roots_typeIIMonicPoly_iff_exists_typeIIZero {α ν : ℝ} (hα : -1 < α)
    (hαν : -1 < α + ν) (n₁ n₂ : ℕ) {x : ℝ} :
    x ∈ (typeIIMonicPoly α ν n₁ n₂).roots ↔ ∃ k : Fin (n₁ + n₂), typeIIZero α ν n₁ n₂ k = x := by
  have hcard := card_roots_toFinset_typeIIMonicPoly hα hαν n₁ n₂
  constructor
  · intro hx
    have hx' : x ∈ Set.range ((typeIIMonicPoly α ν n₁ n₂).roots.toFinset.orderEmbOfFin hcard) := by
      rw [range_orderEmbOfFin, mem_coe, Multiset.mem_toFinset]
      exact hx
    obtain ⟨k, hk⟩ := hx'
    exact ⟨k, by simpa [typeIIZero_def, hcard] using hk⟩
  · rintro ⟨k, rfl⟩
    exact typeIIZero_mem_roots hα hαν n₁ n₂ k

/-- Interlacing inequality: the `k`-th type II zero is at most the `k`-th zero of
`L_{n₁ + n₂}^{(α)}`. -/
theorem typeIIZero_le_genLaguerreZero {α ν : ℝ} (hα : -1 < α) (hαν : -1 < α + ν)
    (n₁ n₂ : ℕ) (k : Fin (n₁ + n₂)) :
    typeIIZero α ν n₁ n₂ k ≤ Polynomial.genLaguerreZero α (n₁ + n₂) k := by
  obtain ⟨-, -, -, -, -, -, s, hs_mono, -, -, -, hs_le, heq, -⟩ :=
    typeIIPoly_root_data hα hαν n₁ n₂
  have hcard := card_roots_toFinset_typeIIMonicPoly hα hαν n₁ n₂
  have heq' : (typeIIMonicPoly α ν n₁ n₂).roots.toFinset = univ.image s := by
    rw [roots_typeIIMonicPoly_eq hαν]; exact heq
  have hemb := orderEmbOfFin_eq_of_strictMono hcard hs_mono heq'
  have hval : typeIIZero α ν n₁ n₂ k = s k := by
    simp only [typeIIZero_def, hcard, ↓reduceDIte]
    exact congrFun hemb k
  rw [hval]
  exact hs_le k

/-- Strict interlacing: when `1 ≤ n₂`, every `typeIIZero α ν n₁ n₂ k` is strictly smaller than
the `k`-th zero of `L_{n₁ + n₂}^{(α)}`. -/
theorem typeIIZero_lt_genLaguerreZero {α ν : ℝ} (hα : -1 < α) (hαν : -1 < α + ν)
    {n₁ n₂ : ℕ} (hn₂ : 1 ≤ n₂) (k : Fin (n₁ + n₂)) :
    typeIIZero α ν n₁ n₂ k < Polynomial.genLaguerreZero α (n₁ + n₂) k := by
  obtain ⟨-, -, -, -, -, -, s, hs_mono, -, -, hs_lt, -, heq, -⟩ :=
    typeIIPoly_root_data hα hαν n₁ n₂
  have hcard := card_roots_toFinset_typeIIMonicPoly hα hαν n₁ n₂
  have heq' : (typeIIMonicPoly α ν n₁ n₂).roots.toFinset = univ.image s := by
    rw [roots_typeIIMonicPoly_eq hαν]; exact heq
  have hemb := orderEmbOfFin_eq_of_strictMono hcard hs_mono heq'
  have hval : typeIIZero α ν n₁ n₂ k = s k := by
    simp only [typeIIZero_def, hcard, ↓reduceDIte]
    exact congrFun hemb k
  rw [hval]
  exact hs_lt hn₂ k

end TypeIIZeroStructure

/-! ### 3. Self-Contained Laguerre Root Upper Bound and Type II Lemma (L656–666) -/

section LaguerreBoundAndLemma

/-- Self-contained Laguerre root bound derived directly from the three-term recurrence
`Polynomial.genLaguerre_mul_succ_of_one_le`: every zero of `L_N^{(α)}` (`-1 < α`, `1 ≤ N`) is at
most `4 * N + 2 * α + 2`. -/
theorem genLaguerreZero_le {α : ℝ} (hα : -1 < α) {N : ℕ} (hN : 1 ≤ N) (j : Fin N) :
    Polynomial.genLaguerreZero α N j ≤ 4 * (N : ℝ) + 2 * α + 2 := by
  set x := Polynomial.genLaguerreZero α N j
  have hx_root : (genLaguerre ℝ α N).eval x = 0 := eval_genLaguerreZero hα N j
  let v : ℕ → ℝ := fun k ↦ |(genLaguerre ℝ α k).eval x|
  obtain ⟨k₀, hk₀_mem, hk₀_max⟩ := exists_max_image (range N) v ⟨0, mem_range.mpr hN⟩
  have hk₀ : k₀ < N := mem_range.mp hk₀_mem
  have hv0 : v 0 = 1 := by simp [v, genLaguerre_zero]
  have hM_ge : 1 ≤ v k₀ := hv0 ▸ hk₀_max 0 (mem_range.mpr hN)
  have hM_pos : 0 < v k₀ := lt_of_lt_of_le one_pos hM_ge
  rcases eq_or_ne k₀ 0 with rfl | hk₀_ne
  · have hv1 : v 1 ≤ 1 := by
      rcases eq_or_lt_of_le hN with hN1 | hN1
      · have hx1 : (genLaguerre ℝ α 1).eval x = 0 := by rwa [hN1]
        dsimp only [v]; rw [hx1, abs_zero]; exact zero_le_one
      · exact (hk₀_max 1 (mem_range.mpr hN1)).trans_eq hv0
    have hL1 : (genLaguerre ℝ α 1).eval x = α + 1 - x := by
      simp [genLaguerre_one]
    have habs : |α + 1 - x| ≤ 1 := by simpa [v, hL1] using hv1
    have hle : x ≤ α + 2 := by linarith [(abs_le.mp habs).1]
    have hNreal : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  · have hk₀_ge : 1 ≤ k₀ := Nat.pos_of_ne_zero hk₀_ne
    have hrec := congrArg (eval x) (genLaguerre_mul_succ_of_one_le ℝ α hk₀_ge)
    simp only [eval_mul, eval_sub, eval_C, eval_X] at hrec
    have hprod : (x - (2 * (k₀ : ℝ) + α + 1)) * (genLaguerre ℝ α k₀).eval x =
        -((k₀ : ℝ) + 1) * (genLaguerre ℝ α (k₀ + 1)).eval x -
          ((k₀ : ℝ) + α) * (genLaguerre ℝ α (k₀ - 1)).eval x := by
      linear_combination hrec
    have hv_succ : v (k₀ + 1) ≤ v k₀ := by
      rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hk₀) with hlt | heq
      · exact hk₀_max (k₀ + 1) (mem_range.mpr hlt)
      · dsimp only [v]; rw [← Nat.succ_eq_add_one, heq, hx_root, abs_zero]; exact abs_nonneg _
    have hv_pred : v (k₀ - 1) ≤ v k₀ :=
      hk₀_max (k₀ - 1) (mem_range.mpr (lt_of_le_of_lt (Nat.sub_le k₀ 1) hk₀))
    have h1 : (0 : ℝ) ≤ (k₀ : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) ≤ (k₀ : ℝ) + α := by
      have : (1 : ℝ) ≤ (k₀ : ℝ) := by exact_mod_cast hk₀_ge
      linarith
    have hbound : |x - (2 * (k₀ : ℝ) + α + 1)| * v k₀ ≤
        (2 * (k₀ : ℝ) + α + 1) * v k₀ := by
      calc |x - (2 * (k₀ : ℝ) + α + 1)| * v k₀
          = |(x - (2 * (k₀ : ℝ) + α + 1)) * (genLaguerre ℝ α k₀).eval x| :=
              (abs_mul _ _).symm
        _ = |-((k₀ : ℝ) + 1) * (genLaguerre ℝ α (k₀ + 1)).eval x -
              ((k₀ : ℝ) + α) * (genLaguerre ℝ α (k₀ - 1)).eval x| := by rw [hprod]
        _ ≤ |-((k₀ : ℝ) + 1) * (genLaguerre ℝ α (k₀ + 1)).eval x| +
              |((k₀ : ℝ) + α) * (genLaguerre ℝ α (k₀ - 1)).eval x| := abs_sub _ _
        _ = ((k₀ : ℝ) + 1) * v (k₀ + 1) + ((k₀ : ℝ) + α) * v (k₀ - 1) := by
              rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg h1, abs_of_nonneg h2]
        _ ≤ ((k₀ : ℝ) + 1) * v k₀ + ((k₀ : ℝ) + α) * v k₀ := by gcongr
        _ = (2 * (k₀ : ℝ) + α + 1) * v k₀ := by ring
    have hdiv : |x - (2 * (k₀ : ℝ) + α + 1)| ≤ 2 * (k₀ : ℝ) + α + 1 :=
      le_of_mul_le_mul_right hbound hM_pos
    have hkN : (k₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk₀.le
    linarith [(abs_le.mp hdiv).2]

/-- Every zero of `typeIIMonicPoly α ν n₁ n₂` satisfies the Laguerre upper bound
`4 * (n₁ + n₂) + 2 * α + 2` when `-1 < α`, `-1 < α + ν`, and `1 ≤ n₁ + n₂`. -/
theorem typeIIZero_le {α ν : ℝ} (hα : -1 < α) (hαν : -1 < α + ν) {n₁ n₂ : ℕ}
    (hN : 1 ≤ n₁ + n₂) (j : Fin (n₁ + n₂)) :
    typeIIZero α ν n₁ n₂ j ≤ 4 * ((n₁ + n₂ : ℕ) : ℝ) + 2 * α + 2 :=
  (typeIIZero_le_genLaguerreZero hα hαν n₁ n₂ j).trans (genLaguerreZero_le hα hN j)

/-- **Section 3.4 Lemma (lines 656–666)**: for any sequence of multi-indices `(nSeq k)` with total
degree `N k = (nSeq k).1 + (nSeq k).2 → ∞`, the limsup of the largest zero divided by `N k` is at
most `4`. -/
theorem tendsto_limsup_largest_typeIIZero_div_le {α ν : ℝ} (hα : -1 < α) (hαν : -1 < α + ν)
    (nSeq : ℕ → ℕ × ℕ) (hN : Tendsto (fun k ↦ (nSeq k).1 + (nSeq k).2) atTop atTop) :
    Filter.limsup
        (fun k ↦ (let N := (nSeq k).1 + (nSeq k).2;
          if h : 1 ≤ N then typeIIZero α ν (nSeq k).1 (nSeq k).2 ⟨N - 1, by omega⟩ / (N : ℝ)
          else 0))
        atTop ≤ 4 := by
  let u : ℕ → ℝ := fun k ↦
    let N := (nSeq k).1 + (nSeq k).2
    if h : 1 ≤ N then typeIIZero α ν (nSeq k).1 (nSeq k).2 ⟨N - 1, by omega⟩ / (N : ℝ) else 0
  change Filter.limsup u atTop ≤ 4
  have hu_nonneg : ∀ k, 0 ≤ u k := by
    intro k; dsimp only [u]; split_ifs with h
    · exact div_nonneg (typeIIZero_pos hα hαν _ _ _).le (Nat.cast_nonneg _)
    · exact le_rfl
  have hcob : IsCoboundedUnder (· ≤ ·) atTop u :=
    isCoboundedUnder_le_of_eventually_le atTop (Eventually.of_forall hu_nonneg)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  refine Filter.limsup_le_of_le hcob ?_
  have hN_cast : Tendsto (fun k ↦ (((nSeq k).1 + (nSeq k).2 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hN
  have h1 : ∀ᶠ k in atTop, 1 ≤ (nSeq k).1 + (nSeq k).2 := hN (eventually_ge_atTop 1)
  have h2 : ∀ᶠ k in atTop, (2 * α + 2) / (((nSeq k).1 + (nSeq k).2 : ℕ) : ℝ) ≤ ε := by
    have htend : Tendsto (fun k ↦ (2 * α + 2) / (((nSeq k).1 + (nSeq k).2 : ℕ) : ℝ))
        atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hN_cast
    exact htend.eventually (ge_mem_nhds hε)
  filter_upwards [h1, h2] with k hk1 hk2
  dsimp only [u]
  simp only [hk1, ↓reduceDIte]
  have hNpos : (0 : ℝ) < (((nSeq k).1 + (nSeq k).2 : ℕ) : ℝ) := by exact_mod_cast hk1
  have hle := typeIIZero_le hα hαν hk1 (n₁ := (nSeq k).1) (n₂ := (nSeq k).2)
    ⟨(nSeq k).1 + (nSeq k).2 - 1, Nat.sub_lt hk1 zero_lt_one⟩
  have hdiv : typeIIZero α ν (nSeq k).1 (nSeq k).2
      ⟨(nSeq k).1 + (nSeq k).2 - 1, Nat.sub_lt hk1 zero_lt_one⟩ /
      (((nSeq k).1 + (nSeq k).2 : ℕ) : ℝ) ≤
      4 + (2 * α + 2) / (((nSeq k).1 + (nSeq k).2 : ℕ) : ℝ) := by
    rw [div_le_iff₀ hNpos]
    calc typeIIZero α ν (nSeq k).1 (nSeq k).2
          ⟨(nSeq k).1 + (nSeq k).2 - 1, Nat.sub_lt hk1 zero_lt_one⟩
        ≤ 4 * (((nSeq k).1 + (nSeq k).2 : ℕ) : ℝ) + 2 * α + 2 := hle
      _ = (4 + (2 * α + 2) / (((nSeq k).1 + (nSeq k).2 : ℕ) : ℝ)) *
            (((nSeq k).1 + (nSeq k).2 : ℕ) : ℝ) := by
          field_simp [hNpos.ne']; ring
  linarith

private lemma typeIIDiffOp_genLaguerre_root_data {β γ : ℝ} (hβ : -1 < β) (hγ : -1 < γ)
    (d m : ℕ) :
    (typeIIDiffOp γ m (genLaguerre ℝ β d)).Splits ∧
      (∀ x ∈ (typeIIDiffOp γ m (genLaguerre ℝ β d)).roots, 0 < x) ∧
      ∃ s : Fin d → ℝ, (∀ i, s i ≤ Polynomial.genLaguerreZero β d i) ∧
        (typeIIDiffOp γ m (genLaguerre ℝ β d)).roots.toFinset = univ.image s := by
  have hPne : genLaguerre ℝ β d ≠ 0 := genLaguerre_ne_zero ℝ β d
  have hPdeg : (genLaguerre ℝ β d).natDegree = d := natDegree_genLaguerre ℝ β d
  obtain ⟨hne, hdeg, s, hs_mono, hs_pos, -, -, hs_le, hs_root⟩ :=
    exists_strictMono_roots_typeIIDiffOp m hγ hPne hPdeg (genLaguerreZero β d)
      (strictMono_genLaguerreZero hβ d) (genLaguerreZero_pos hβ d) (eval_genLaguerreZero hβ d)
  obtain ⟨hsplits, -, -, -, hpos, heq⟩ :=
    roots_finset_data_of_strictMono hne hdeg hs_mono hs_pos hs_root
  exact ⟨hsplits, hpos, s, hs_le, heq⟩

/-- For `-1 < β` and `-1 < γ`, `typeIIDiffOp γ m (genLaguerre ℝ β d)` splits over `ℝ`. -/
theorem splits_typeIIDiffOp_genLaguerre {β γ : ℝ} (hβ : -1 < β) (hγ : -1 < γ) (d m : ℕ) :
    (typeIIDiffOp γ m (genLaguerre ℝ β d)).Splits :=
  (typeIIDiffOp_genLaguerre_root_data hβ hγ d m).1

/-- For `-1 < β` and `-1 < γ`, every root of `typeIIDiffOp γ m (genLaguerre ℝ β d)` is strictly
positive. -/
theorem pos_of_mem_roots_typeIIDiffOp_genLaguerre {β γ : ℝ} (hβ : -1 < β) (hγ : -1 < γ)
    (d m : ℕ) {x : ℝ} (hx : x ∈ (typeIIDiffOp γ m (genLaguerre ℝ β d)).roots) : 0 < x :=
  (typeIIDiffOp_genLaguerre_root_data hβ hγ d m).2.1 x hx

/-- For `-1 < β`, `-1 < γ`, and `1 ≤ d`, every root of `typeIIDiffOp γ m (genLaguerre ℝ β d)` is
at most `4 * d + 2 * β + 2`. -/
theorem le_of_mem_roots_typeIIDiffOp_genLaguerre {β γ : ℝ} (hβ : -1 < β) (hγ : -1 < γ)
    {d : ℕ} (hd : 1 ≤ d) (m : ℕ) {x : ℝ}
    (hx : x ∈ (typeIIDiffOp γ m (genLaguerre ℝ β d)).roots) :
    x ≤ 4 * (d : ℝ) + 2 * β + 2 := by
  obtain ⟨-, -, s, hs_le, heq⟩ := typeIIDiffOp_genLaguerre_root_data hβ hγ d m
  have hx' : x ∈ univ.image s := heq ▸ Multiset.mem_toFinset.mpr hx
  obtain ⟨i, -, rfl⟩ := mem_image.mp hx'
  exact (hs_le i).trans (genLaguerreZero_le hβ hd i)

end LaguerreBoundAndLemma

/-! ### 4. Explicit Expansion and Simple Positive Zeros of `multiLaguerreII` -/

section MultipleLaguerreII

private lemma laguerreStepOp_add (c : ℝ) (P Q : ℝ[X]) :
    laguerreStepOp c (P + Q) = laguerreStepOp c P + laguerreStepOp c Q := by
  simp only [laguerreStepOp_def, derivative_add]; ring

private lemma laguerreStepOp_C_mul (c a : ℝ) (P : ℝ[X]) :
    laguerreStepOp c (C a * P) = C a * laguerreStepOp c P := by
  simp only [laguerreStepOp_def, derivative_mul, derivative_C, zero_mul, zero_add]; ring

private lemma laguerreStepOp_X_mul (γ : ℝ) (P : ℝ[X]) :
    laguerreStepOp γ (X * P) = X * laguerreStepOp (γ + 1) P := by
  rw [laguerreStepOp_def, laguerreStepOp_def, derivative_mul, derivative_X, one_mul]
  simp only [map_add, map_one]
  ring

/-- `laguerreStepOp` commutes past `X ^ j` by shifting the parameter by `j`. -/
theorem laguerreStepOp_X_pow_mul (γ : ℝ) (j : ℕ) (P : ℝ[X]) :
    laguerreStepOp γ (X ^ j * P) = X ^ j * laguerreStepOp (γ + (j : ℝ)) P := by
  induction j generalizing γ with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_assoc, laguerreStepOp_X_mul, ih, ← mul_assoc, ← pow_succ', Nat.cast_add,
      Nat.cast_one, add_assoc]
    simp only [add_comm 1 (j : ℝ)]

private lemma laguerreRodriguesOp_add (γ : ℝ) (k : ℕ) (P Q : ℝ[X]) :
    laguerreRodriguesOp γ k (P + Q) = laguerreRodriguesOp γ k P + laguerreRodriguesOp γ k Q := by
  induction k generalizing γ with
  | zero => simp
  | succ k ih => simp only [laguerreRodriguesOp_succ, ih (γ + 1), laguerreStepOp_add]

private lemma laguerreRodriguesOp_C_mul (γ : ℝ) (k : ℕ) (a : ℝ) (P : ℝ[X]) :
    laguerreRodriguesOp γ k (C a * P) = C a * laguerreRodriguesOp γ k P := by
  induction k generalizing γ with
  | zero => simp
  | succ k ih => simp only [laguerreRodriguesOp_succ, ih (γ + 1), laguerreStepOp_C_mul]

private lemma laguerreRodriguesOp_sum {ι : Type*} (γ : ℝ) (k : ℕ) (s : Finset ι)
    (f : ι → ℝ[X]) :
    laguerreRodriguesOp γ k (∑ j ∈ s, f j) = ∑ j ∈ s, laguerreRodriguesOp γ k (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    clear * -
    induction k generalizing γ with
    | zero => simp
    | succ k ih =>
      simp only [laguerreRodriguesOp_succ, ih (γ + 1), laguerreStepOp_def, derivative_zero,
        mul_zero, add_zero, sub_zero]
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha, laguerreRodriguesOp_add, ih]

/-- `laguerreRodriguesOp` commutes past `X ^ j` by shifting the parameter by `j`. -/
theorem laguerreRodriguesOp_X_pow_mul (γ : ℝ) (k j : ℕ) (P : ℝ[X]) :
    laguerreRodriguesOp γ k (X ^ j * P) = X ^ j * laguerreRodriguesOp (γ + (j : ℝ)) k P := by
  induction k generalizing γ with
  | zero => simp
  | succ k ih =>
    rw [laguerreRodriguesOp_succ, ih (γ + 1), laguerreStepOp_X_pow_mul, laguerreRodriguesOp_succ,
      show γ + 1 + (j : ℝ) = γ + (j : ℝ) + 1 by ring]

private lemma finset_sum_coeff {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) (r : ℕ) :
    (∑ j ∈ s, f j).coeff r = ∑ j ∈ s, (f j).coeff r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, coeff_add, ih]

/-- Explicit expansion of `multiLaguerreII α β n₁ n₂` in terms of
`X ^ j * genLaguerre ℝ (α + j) n₁`. -/
theorem multiLaguerreII_eq_sum (α β : ℝ) (n₁ n₂ : ℕ) :
    multiLaguerreII α β n₁ n₂ =
      ∑ j ∈ range (n₂ + 1),
        C ((-1 : ℝ) ^ (n₁ + n₂) * (n₂ ! : ℝ) * (n₁ ! : ℝ) *
            ((-1 : ℝ) ^ j * Ring.choose (β + (n₂ : ℝ)) (n₂ - j) / (j ! : ℝ))) *
          (X ^ j * genLaguerre ℝ (α + (j : ℝ)) n₁) := by
  rw [multiLaguerreII_def, laguerreRodriguesOp_one, laguerreRodriguesOp_C_mul,
    genLaguerre_def, laguerreRodriguesOp_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [laguerreRodriguesOp_C_mul]
  conv_lhs =>
    arg 2; arg 2; arg 2
    rw [← mul_one (X ^ j)]
  rw [laguerreRodriguesOp_X_pow_mul, laguerreRodriguesOp_one]
  simp only [map_mul]
  ring

/-- Normalized `r`-th coefficient of `multiLaguerreII α β n₁ n₂` used in the Mehler–Heine limit. -/
theorem coeff_multiLaguerreII_normalized {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n₁ n₂ r : ℕ) :
    (-1 : ℝ) ^ (n₁ + n₂) /
        ((ascPochhammer ℝ n₁).eval (α + 1) * (ascPochhammer ℝ n₂).eval (β + 1)) *
        (multiLaguerreII α β n₁ n₂).coeff r =
      ((-1 : ℝ) ^ r / (ascPochhammer ℝ r).eval (α + 1)) *
        ∑ j ∈ range (r + 1),
          (n₂.choose j : ℝ) * (n₁.choose (r - j) : ℝ) *
            (ascPochhammer ℝ j).eval (α + (n₁ : ℝ) + 1) /
            (ascPochhammer ℝ j).eval (β + 1) := by
  rw [multiLaguerreII_eq_sum, finset_sum_coeff]
  have hterm : ∀ j ∈ range (n₂ + 1),
      (C ((-1 : ℝ) ^ (n₁ + n₂) * (n₂ ! : ℝ) * (n₁ ! : ℝ) *
          ((-1 : ℝ) ^ j * Ring.choose (β + (n₂ : ℝ)) (n₂ - j) / (j ! : ℝ))) *
          (X ^ j * genLaguerre ℝ (α + (j : ℝ)) n₁)).coeff r =
        if j ≤ r then
          if r - j ≤ n₁ then
            (-1 : ℝ) ^ (n₁ + n₂) * (-1 : ℝ) ^ r *
              (ascPochhammer ℝ n₁).eval (α + 1) * (ascPochhammer ℝ n₂).eval (β + 1) /
              (ascPochhammer ℝ r).eval (α + 1) *
              ((n₂.choose j : ℝ) * (n₁.choose (r - j) : ℝ) *
                (ascPochhammer ℝ j).eval (α + (n₁ : ℝ) + 1) /
                (ascPochhammer ℝ j).eval (β + 1))
          else 0
        else 0 := by
    intro j hj
    have hj_le : j ≤ n₂ := Nat.lt_succ_iff.mp (mem_range.mp hj)
    rw [coeff_C_mul, mul_comm (X ^ j), coeff_mul_X_pow']
    split_ifs with hjr hri
    · rw [coeff_genLaguerre, ite_eq_left hri]
      have hpa : (ascPochhammer ℝ r).eval (α + 1) ≠ 0 :=
        (ascPochhammer_eval_pos_of_pos (by linarith) r).ne'
      have hpb : (ascPochhammer ℝ j).eval (β + 1) ≠ 0 :=
        (ascPochhammer_eval_pos_of_pos (by linarith) j).ne'
      have hpn₁ : (ascPochhammer ℝ n₁).eval (α + 1) ≠ 0 :=
        (ascPochhammer_eval_pos_of_pos (by linarith) n₁).ne'
      have hpn₂ : (ascPochhammer ℝ n₂).eval (β + 1) ≠ 0 :=
        (ascPochhammer_eval_pos_of_pos (by linarith) n₂).ne'
      have hjf : (j ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
      have hrif : ((r - j)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (r - j).factorial_ne_zero
      have hbin₁ : (n₁.choose (r - j) : ℝ) * ((r - j)! : ℝ) * ((n₁ - (r - j))! : ℝ) =
          (n₁ ! : ℝ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hri
      have hbin₂ : (n₂.choose j : ℝ) * (j ! : ℝ) * ((n₂ - j)! : ℝ) = (n₂ ! : ℝ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj_le
      have hch₁ : ((n₁ - (r - j))! : ℝ) *
          Ring.choose (α + (j : ℝ) + (n₁ : ℝ)) (n₁ - (r - j)) =
          (ascPochhammer ℝ (n₁ - (r - j))).eval (α + (r : ℝ) + 1) := by
        have h1 := factorial_mul_choose_eq_ascPochhammer (α + (r : ℝ) + 1) (n₁ - (r - j))
        have hrj : (r : ℝ) = (j : ℝ) + ((r - j : ℕ) : ℝ) := by
          rw [Nat.cast_sub hjr]; ring
        have harg : α + (r : ℝ) + 1 + ((n₁ - (r - j) : ℕ) : ℝ) - 1 =
            α + (j : ℝ) + (n₁ : ℝ) := by
          rw [hrj, Nat.cast_sub hri]; ring
        rwa [harg] at h1
      have hch₂ : ((n₂ - j)! : ℝ) * Ring.choose (β + (n₂ : ℝ)) (n₂ - j) =
          (ascPochhammer ℝ (n₂ - j)).eval (β + (j : ℝ) + 1) := by
        have h2 := factorial_mul_choose_eq_ascPochhammer (β + (j : ℝ) + 1) (n₂ - j)
        have harg : β + (j : ℝ) + 1 + ((n₂ - j : ℕ) : ℝ) - 1 = β + (n₂ : ℝ) := by
          rw [Nat.cast_sub hj_le]; ring
        rwa [harg] at h2
      have hpoch_a : (ascPochhammer ℝ n₁).eval (α + 1) *
          (ascPochhammer ℝ j).eval (α + (n₁ : ℝ) + 1) =
          (ascPochhammer ℝ r).eval (α + 1) *
            (ascPochhammer ℝ (n₁ - (r - j))).eval (α + (r : ℝ) + 1) := by
        have hsum_idx : n₁ + j = r + (n₁ - (r - j)) := by omega
        have hL := ascPochhammer_eval_add_nat (α + 1) n₁ j
        have hR := ascPochhammer_eval_add_nat (α + 1) r (n₁ - (r - j))
        rw [hsum_idx] at hL
        rw [show α + (n₁ : ℝ) + 1 = α + 1 + (n₁ : ℝ) by ring,
          show α + (r : ℝ) + 1 = α + 1 + (r : ℝ) by ring, ← hL, hR]
      have hpoch_b : (ascPochhammer ℝ n₂).eval (β + 1) =
          (ascPochhammer ℝ j).eval (β + 1) *
            (ascPochhammer ℝ (n₂ - j)).eval (β + (j : ℝ) + 1) := by
        have h1 := ascPochhammer_eval_add_nat (β + 1) j (n₂ - j)
        rwa [Nat.add_sub_of_le hj_le, add_assoc, add_comm 1 (j : ℝ), ← add_assoc] at h1
      have hsign : (-1 : ℝ) ^ j * (-1 : ℝ) ^ (r - j) = (-1 : ℝ) ^ r := by
        rw [← pow_add, Nat.add_sub_of_le hjr]
      rw [← hbin₁, ← hbin₂]
      calc (-1 : ℝ) ^ (n₁ + n₂) * ((n₂.choose j : ℝ) * (j ! : ℝ) * ((n₂ - j)! : ℝ)) *
            ((n₁.choose (r - j) : ℝ) * ((r - j)! : ℝ) * ((n₁ - (r - j))! : ℝ)) *
            ((-1 : ℝ) ^ j * Ring.choose (β + (n₂ : ℝ)) (n₂ - j) / (j ! : ℝ)) *
            ((-1 : ℝ) ^ (r - j) * Ring.choose (α + (j : ℝ) + (n₁ : ℝ)) (n₁ - (r - j)) /
              ((r - j)! : ℝ))
          = (-1 : ℝ) ^ (n₁ + n₂) * ((-1 : ℝ) ^ j * (-1 : ℝ) ^ (r - j)) *
              (n₂.choose j : ℝ) * (n₁.choose (r - j) : ℝ) *
              (((n₂ - j)! : ℝ) * Ring.choose (β + (n₂ : ℝ)) (n₂ - j)) *
              (((n₁ - (r - j))! : ℝ) *
                Ring.choose (α + (j : ℝ) + (n₁ : ℝ)) (n₁ - (r - j))) := by
              field_simp [hjf, hrif]
        _ = (-1 : ℝ) ^ (n₁ + n₂) * (-1 : ℝ) ^ r *
              (n₂.choose j : ℝ) * (n₁.choose (r - j) : ℝ) *
              (ascPochhammer ℝ (n₂ - j)).eval (β + (j : ℝ) + 1) *
              (ascPochhammer ℝ (n₁ - (r - j))).eval (α + (r : ℝ) + 1) := by
              rw [hsign, hch₁, hch₂]
        _ = _ := by
              rw [hpoch_b]
              field_simp [hpa, hpb]
              calc (n₂.choose j : ℝ) * (n₁.choose (r - j) : ℝ) *
                    (ascPochhammer ℝ (n₂ - j)).eval (β + (j : ℝ) + 1) *
                    (ascPochhammer ℝ (n₁ - (r - j))).eval (α + (r : ℝ) + 1) *
                    (ascPochhammer ℝ r).eval (α + 1)
                  = (n₂.choose j : ℝ) * (n₁.choose (r - j) : ℝ) *
                      (ascPochhammer ℝ (n₂ - j)).eval (β + (j : ℝ) + 1) *
                      ((ascPochhammer ℝ r).eval (α + 1) *
                        (ascPochhammer ℝ (n₁ - (r - j))).eval (α + (r : ℝ) + 1)) := by ring
                _ = (n₂.choose j : ℝ) * (n₁.choose (r - j) : ℝ) *
                      (ascPochhammer ℝ (n₂ - j)).eval (β + (j : ℝ) + 1) *
                      ((ascPochhammer ℝ n₁).eval (α + 1) *
                        (ascPochhammer ℝ j).eval (α + (n₁ : ℝ) + 1)) := by rw [← hpoch_a]
                _ = _ := by ring
    · rw [coeff_genLaguerre, ite_eq_right hri, mul_zero]
    · simp
  rw [sum_congr rfl hterm, mul_sum, mul_sum]
  let F : ℕ → ℝ := fun j ↦
    ((-1 : ℝ) ^ r / (ascPochhammer ℝ r).eval (α + 1)) *
      ((n₂.choose j : ℝ) * (n₁.choose (r - j) : ℝ) *
        (ascPochhammer ℝ j).eval (α + (n₁ : ℝ) + 1) / (ascPochhammer ℝ j).eval (β + 1))
  have hLHS : ∀ j ∈ range (n₂ + 1),
      (-1 : ℝ) ^ (n₁ + n₂) /
          ((ascPochhammer ℝ n₁).eval (α + 1) * (ascPochhammer ℝ n₂).eval (β + 1)) *
          (if j ≤ r then
            if r - j ≤ n₁ then
              (-1 : ℝ) ^ (n₁ + n₂) * (-1 : ℝ) ^ r *
                (ascPochhammer ℝ n₁).eval (α + 1) * (ascPochhammer ℝ n₂).eval (β + 1) /
                (ascPochhammer ℝ r).eval (α + 1) *
                ((n₂.choose j : ℝ) * (n₁.choose (r - j) : ℝ) *
                  (ascPochhammer ℝ j).eval (α + (n₁ : ℝ) + 1) /
                  (ascPochhammer ℝ j).eval (β + 1))
            else 0
          else 0) = if j ≤ r then F j else 0 := by
    intro j _
    split_ifs with hjr hri
    · have hpn₁ : (ascPochhammer ℝ n₁).eval (α + 1) ≠ 0 :=
        (ascPochhammer_eval_pos_of_pos (r := α + 1) (by linarith) n₁).ne'
      have hpn₂ : (ascPochhammer ℝ n₂).eval (β + 1) ≠ 0 :=
        (ascPochhammer_eval_pos_of_pos (r := β + 1) (by linarith) n₂).ne'
      dsimp only [F]
      calc (-1 : ℝ) ^ (n₁ + n₂) /
            ((ascPochhammer ℝ n₁).eval (α + 1) * (ascPochhammer ℝ n₂).eval (β + 1)) *
            ((-1 : ℝ) ^ (n₁ + n₂) * (-1 : ℝ) ^ r *
              (ascPochhammer ℝ n₁).eval (α + 1) * (ascPochhammer ℝ n₂).eval (β + 1) /
              (ascPochhammer ℝ r).eval (α + 1) *
              ((n₂.choose j : ℝ) * (n₁.choose (r - j) : ℝ) *
                (ascPochhammer ℝ j).eval (α + (n₁ : ℝ) + 1) /
                (ascPochhammer ℝ j).eval (β + 1)))
          = ((-1 : ℝ) ^ (n₁ + n₂) * (-1 : ℝ) ^ (n₁ + n₂)) *
              ((ascPochhammer ℝ n₁).eval (α + 1) / (ascPochhammer ℝ n₁).eval (α + 1)) *
              ((ascPochhammer ℝ n₂).eval (β + 1) / (ascPochhammer ℝ n₂).eval (β + 1)) *
              (((-1 : ℝ) ^ r / (ascPochhammer ℝ r).eval (α + 1)) *
                ((n₂.choose j : ℝ) * (n₁.choose (r - j) : ℝ) *
                  (ascPochhammer ℝ j).eval (α + (n₁ : ℝ) + 1) /
                  (ascPochhammer ℝ j).eval (β + 1))) := by ring
        _ = _ := by
              rw [neg_one_pow_sq, div_self hpn₁, div_self hpn₂, one_mul, one_mul, one_mul]
    · have h0 : n₁.choose (r - j) = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_of_not_le hri)
      simp [F, h0]
    · simp
  rw [sum_congr rfl hLHS]
  rw [← sum_filter (p := fun j ↦ j ≤ r)]
  have hRHS : ∀ j ∈ range (r + 1),
      ((-1 : ℝ) ^ r / (ascPochhammer ℝ r).eval (α + 1)) *
          ((n₂.choose j : ℝ) * (n₁.choose (r - j) : ℝ) *
            (ascPochhammer ℝ j).eval (α + (n₁ : ℝ) + 1) /
            (ascPochhammer ℝ j).eval (β + 1)) =
        if j ≤ n₂ then F j else 0 := by
    intro j _
    split_ifs with hjn₂
    · rfl
    · have h0 : n₂.choose j = 0 := Nat.choose_eq_zero_of_lt (Nat.lt_of_not_le hjn₂)
      simp [h0]
  rw [sum_congr rfl hRHS, ← sum_filter (p := fun j ↦ j ≤ n₂)]
  refine sum_congr ?_ fun _ _ ↦ rfl
  ext j
  simp only [mem_filter, mem_range, Nat.lt_succ_iff]
  tauto

/-- Normalized `r`-th coefficient of `typeIIPoly α ν n₁ n₂` without requiring `n₂ ≤ n₁ + 1`. -/
theorem coeff_typeIIPoly_normalized {α ν : ℝ} (hα : -1 < α) (hαν : -1 < α + ν)
    (n₁ n₂ r : ℕ) :
    (((n₁ + n₂)! : ℝ) /
        ((ascPochhammer ℝ (n₁ + n₂)).eval (α + 1) * (ascPochhammer ℝ n₂).eval (α + ν + 1))) *
        (typeIIPoly α ν n₁ n₂).coeff r =
      Hypergeometric.generalizedCoeff
        ![-((n₁ + n₂ : ℕ) : ℝ), (n₂ : ℝ) + α + ν + 1] ![α + 1, α + ν + 1] 1 r := by
  rw [coeff_typeIIPoly]
  split_ifs with hr
  · rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_two, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one]
    have hneg := ascPochhammer_eval_neg_natCast_of_le hr
    have hch : (((n₁ + n₂ - r)! : ℝ) * Ring.choose (α + ((n₁ + n₂ : ℕ) : ℝ)) (n₁ + n₂ - r)) =
        (ascPochhammer ℝ (n₁ + n₂ - r)).eval (α + (r : ℝ) + 1) := by
      have h1 := factorial_mul_choose_eq_ascPochhammer (α + (r : ℝ) + 1) (n₁ + n₂ - r)
      have harg : α + (r : ℝ) + 1 + ((n₁ + n₂ - r : ℕ) : ℝ) - 1 =
          α + ((n₁ + n₂ : ℕ) : ℝ) := by
        rw [Nat.cast_sub hr]; ring
      rwa [harg] at h1
    have hpoch1 : (ascPochhammer ℝ (n₁ + n₂)).eval (α + 1) =
        (ascPochhammer ℝ r).eval (α + 1) *
          (ascPochhammer ℝ (n₁ + n₂ - r)).eval (α + (r : ℝ) + 1) := by
      have h1 := ascPochhammer_eval_add_nat (α + 1) r (n₁ + n₂ - r)
      rwa [Nat.add_sub_of_le hr, add_assoc, add_comm 1 (r : ℝ), ← add_assoc] at h1
    have hpoch2 : (ascPochhammer ℝ n₂).eval (α + ν + 1) *
        (ascPochhammer ℝ r).eval ((n₂ : ℝ) + α + ν + 1) =
        (ascPochhammer ℝ r).eval (α + ν + 1) *
          (ascPochhammer ℝ n₂).eval ((r : ℝ) + α + ν + 1) := by
      have hL := ascPochhammer_eval_add_nat (α + ν + 1) n₂ r
      have hR := ascPochhammer_eval_add_nat (α + ν + 1) r n₂
      rw [Nat.add_comm n₂ r] at hL
      rw [show (n₂ : ℝ) + α + ν + 1 = α + ν + 1 + (n₂ : ℝ) by ring,
        show (r : ℝ) + α + ν + 1 = α + ν + 1 + (r : ℝ) by ring, ← hL, hR]
    have h1 := (ascPochhammer_eval_pos_of_pos (r := α + 1) (by linarith) (n₁ + n₂)).ne'
    have h2 := (ascPochhammer_eval_pos_of_pos (r := α + ν + 1) (by linarith) n₂).ne'
    have h3 := (ascPochhammer_eval_pos_of_pos (r := α + 1) (by linarith) r).ne'
    have h4 := (ascPochhammer_eval_pos_of_pos (r := α + ν + 1) (by linarith) r).ne'
    have hrf : (r ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
    have hnr : ((n₁ + n₂ - r)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (n₁ + n₂ - r).factorial_ne_zero
    rw [hneg]
    field_simp [h1, h2, h3, h4, hrf, hnr]
    calc (ascPochhammer ℝ n₂).eval ((r : ℝ) + α + ν + 1) *
          Ring.choose (α + ((n₁ + n₂ : ℕ) : ℝ)) (n₁ + n₂ - r) *
          ((n₁ + n₂ - r)! : ℝ) *
          (ascPochhammer ℝ r).eval (α + 1) *
          (ascPochhammer ℝ r).eval (α + ν + 1)
        = (((n₁ + n₂ - r)! : ℝ) *
            Ring.choose (α + ((n₁ + n₂ : ℕ) : ℝ)) (n₁ + n₂ - r)) *
            (ascPochhammer ℝ r).eval (α + 1) *
            ((ascPochhammer ℝ r).eval (α + ν + 1) *
              (ascPochhammer ℝ n₂).eval ((r : ℝ) + α + ν + 1)) := by ring
      _ = (ascPochhammer ℝ (n₁ + n₂ - r)).eval (α + (r : ℝ) + 1) *
            (ascPochhammer ℝ r).eval (α + 1) *
            ((ascPochhammer ℝ n₂).eval (α + ν + 1) *
              (ascPochhammer ℝ r).eval ((n₂ : ℝ) + α + ν + 1)) := by rw [hch, ← hpoch2]
      _ = _ := by rw [hpoch1]; ring
  · rw [mul_zero]
    symm
    exact Hypergeometric.generalizedCoeff_neg_natCast_eq_zero_of_lt _ 1
      (i₀ := 0) (m := n₁ + n₂) rfl (Nat.lt_of_not_le hr)

private lemma degree_laguerreStepOp_of_ne_zero (c : ℝ) {P : ℝ[X]} (hP : P ≠ 0) :
    (laguerreStepOp c P).degree = P.degree + 1 ∧
      (laguerreStepOp c P).leadingCoeff = -P.leadingCoeff := by
  have h1 : (C c * P + X * P.derivative).degree ≤ P.degree := by
    refine (degree_add_le _ _).trans (max_le ?_ ?_)
    · exact (degree_mul_le _ _).trans
        ((add_le_add_left (degree_C_le (a := c)) P.degree).trans_eq (zero_add P.degree))
    · refine (degree_mul_le _ _).trans ?_
      rw [degree_X]
      rcases eq_or_ne P.derivative 0 with hd | hd
      · simp [hd]
      · have hpos : 1 ≤ P.natDegree := by
          by_contra hlt
          exact hd (by rw [eq_C_of_natDegree_eq_zero (p := P) (by omega), derivative_C])
        rw [degree_eq_natDegree hd, degree_eq_natDegree hP]
        have hle := natDegree_derivative_le P
        have hsum : 1 + P.derivative.natDegree ≤ P.natDegree := by omega
        exact_mod_cast hsum
  have h2 : (-X * P).degree = P.degree + 1 := by
    rw [neg_mul, degree_neg, degree_mul, degree_X, add_comm]
  have hlt : (C c * P + X * P.derivative).degree < (-X * P).degree := by
    refine lt_of_le_of_lt h1 ?_
    rw [h2, degree_eq_natDegree hP]
    exact_mod_cast Nat.lt_succ_self P.natDegree
  have hrew : laguerreStepOp c P = (C c * P + X * P.derivative) + (-X * P) := by
    rw [laguerreStepOp_def]; ring
  rw [hrew]
  refine ⟨by rw [degree_add_eq_right_of_degree_lt hlt, h2], ?_⟩
  rw [leadingCoeff_add_of_degree_lt hlt, neg_mul, leadingCoeff_neg, leadingCoeff_mul,
    leadingCoeff_X, one_mul]

private lemma tendsto_rpow_mul_exp_neg_poly_atTop (c : ℝ) (P : ℝ[X]) :
    Tendsto (fun t : ℝ ↦ t ^ c * Real.exp (-t) * P.eval t) atTop (𝓝 0) := by
  have heq : (fun t : ℝ ↦ t ^ c * Real.exp (-t) * P.eval t) =ᶠ[atTop]
      fun t : ℝ ↦ ∑ k ∈ range (P.natDegree + 1),
        P.coeff k * (t ^ (c + (k : ℝ)) * Real.exp (-(1 : ℝ) * t)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [Polynomial.eval_eq_sum_range, mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [neg_one_mul, Real.rpow_add ht c (k : ℝ), Real.rpow_natCast]
    ring
  refine Tendsto.congr' heq.symm ?_
  rw [show (0 : ℝ) = ∑ _k ∈ range (P.natDegree + 1), (0 : ℝ) by simp]
  refine tendsto_finsetSum _ fun k _ ↦ ?_
  simpa using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
    (c + (k : ℝ)) 1 zero_lt_one).const_mul _

private lemma hasDerivAt_rpow_mul_exp_neg_eval (c : ℝ) (P : ℝ[X]) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ t ^ c * Real.exp (-t) * P.eval t)
      (x ^ (c - 1) * Real.exp (-x) * (laguerreStepOp c P).eval x) x := by
  have hd_pow : HasDerivAt (fun t : ℝ ↦ t ^ c) (c * x ^ (c - 1)) x :=
    Real.hasDerivAt_rpow_const (p := c) (Or.inl hx.ne')
  have hd_exp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-x)) x := by
    simpa using (hasDerivAt_id x).neg.exp
  refine ((hd_pow.mul hd_exp).mul (P.hasDerivAt x)).congr_deriv ?_
  have hpow : x ^ c = x * x ^ (c - 1) := by
    conv_lhs => rw [show c = 1 + (c - 1) by ring]
    rw [Real.rpow_add hx, Real.rpow_one]
  simp only [laguerreStepOp_def, Pi.mul_apply, eval_sub, eval_add, eval_mul, eval_C, eval_X, hpow]
  ring

private lemma exists_strictMono_roots_laguerreStepOp {c : ℝ} (hc : 0 < c) {d : ℕ}
    {Q : ℝ[X]} (r : Fin d → ℝ) (hr_mono : StrictMono r) (hr_pos : ∀ i, 0 < r i)
    (hr_root : ∀ i, Q.eval (r i) = 0) :
    ∃ s : Fin (d + 1) → ℝ, StrictMono s ∧ (∀ i, 0 < s i) ∧
      ∀ i, (laguerreStepOp c Q).eval (s i) = 0 := by
  let F : ℝ → ℝ := fun t ↦ t ^ c * Real.exp (-t) * Q.eval t
  let F' : ℝ → ℝ := fun t ↦ t ^ (c - 1) * Real.exp (-t) * (laguerreStepOp c Q).eval t
  have hF_cont : Continuous F :=
    ((continuous_id.rpow_const fun _ ↦ Or.inr hc.le).mul
      (Real.continuous_exp.comp continuous_neg)).mul (contDiff_poly_eval Q).continuous
  have hF_zero : F 0 = 0 := by simp [F, Real.zero_rpow hc.ne']
  have hF_top : Tendsto F atTop (𝓝 0) := tendsto_rpow_mul_exp_neg_poly_atTop c Q
  have hF_deriv : ∀ t > 0, HasDerivAt F (F' t) t := fun t ht ↦
    hasDerivAt_rpow_mul_exp_neg_eval c Q ht
  have hroot_of_F' : ∀ {t : ℝ}, 0 < t → F' t = 0 → (laguerreStepOp c Q).eval t = 0 := by
    intro t ht hFt
    have hfac : t ^ (c - 1) * Real.exp (-t) ≠ 0 :=
      mul_ne_zero (Real.rpow_pos_of_pos ht (c - 1)).ne' (Real.exp_pos (-t)).ne'
    exact (mul_eq_zero.mp hFt).resolve_left hfac
  cases d with
  | zero =>
    obtain ⟨c₀, hc₀, hFc⟩ := exists_hasDerivAt_eq_zero_Ioi
      hF_cont.continuousWithinAt hF_zero hF_top hF_deriv
    exact ⟨fun _ ↦ c₀, fun i j hij ↦ by omega, fun _ ↦ hc₀, fun _ ↦ hroot_of_F' hc₀ hFc⟩
  | succ m =>
    have hF_root : ∀ i : Fin (m + 1), F (r i) = 0 := fun i ↦ by simp [F, hr_root i]
    have hex_first : ∃ x ∈ Set.Ioo (0 : ℝ) (r 0), (laguerreStepOp c Q).eval x = 0 := by
      obtain ⟨x, hx, hFx⟩ := exists_hasDerivAt_eq_zero (hr_pos 0) hF_cont.continuousOn
        (hF_zero.trans (hF_root 0).symm) fun t ht ↦ hF_deriv t ht.1
      exact ⟨x, hx, hroot_of_F' hx.1 hFx⟩
    have hex_mid : ∀ i : Fin m,
        ∃ x ∈ Set.Ioo (r i.castSucc) (r i.succ), (laguerreStepOp c Q).eval x = 0 := by
      intro i
      obtain ⟨x, hx, hFx⟩ := exists_hasDerivAt_eq_zero (hr_mono i.castSucc_lt_succ)
        hF_cont.continuousOn ((hF_root i.castSucc).trans (hF_root i.succ).symm)
        fun t ht ↦ hF_deriv t ((hr_pos i.castSucc).trans ht.1)
      exact ⟨x, hx, hroot_of_F' ((hr_pos i.castSucc).trans hx.1) hFx⟩
    have hex_last : ∃ x > r (Fin.last m), (laguerreStepOp c Q).eval x = 0 := by
      obtain ⟨x, hx, hFx⟩ := exists_hasDerivAt_eq_zero_Ioi
        hF_cont.continuousWithinAt (hF_root (Fin.last m)) hF_top
        fun t ht ↦ hF_deriv t ((hr_pos (Fin.last m)).trans ht)
      exact ⟨x, hx, hroot_of_F' ((hr_pos (Fin.last m)).trans hx) hFx⟩
    choose c₀ hc₀_Ioo hc₀_root using hex_first
    choose cm hcm_Ioo hcm_root using hex_mid
    choose cl hcl_gt hcl_root using hex_last
    let s : Fin (m + 2) → ℝ := fun k ↦
      if hk0 : k.val = 0 then c₀
      else if hkl : k.val ≤ m then cm ⟨k.val - 1, by omega⟩
      else cl
    have hs_pos : ∀ k : Fin (m + 2), 0 < s k := by
      intro k; dsimp only [s]; split_ifs with hk0 hkl
      · exact hc₀_Ioo.1
      · exact (hr_pos _).trans (hcm_Ioo _).1
      · exact (hr_pos _).trans hcl_gt
    have hs_root : ∀ k : Fin (m + 2), (laguerreStepOp c Q).eval (s k) = 0 := by
      intro k; dsimp only [s]; split_ifs with hk0 hkl
      · exact hc₀_root
      · exact hcm_root _
      · exact hcl_root
    have hs_mono : StrictMono s := by
      rw [Fin.strictMono_iff_lt_succ]
      intro k; dsimp only [s]
      by_cases hk0 : k.val = 0
      · have hk1 : ¬ (k.succ : ℕ) = 0 := by simp
        simp only [Fin.val_castSucc, hk0, ↓reduceDIte, hk1]
        by_cases hm0 : m = 0
        · have hkl : ¬ (k.succ : ℕ) ≤ m := by simp [hk0, hm0]
          rw [dite_eq_right hkl]
          have h0last : (0 : Fin (m + 1)) = Fin.last m := by ext; simp [hm0]
          exact hc₀_Ioo.2.trans (h0last ▸ hcl_gt)
        · have hkl : (k.succ : ℕ) ≤ m := by simp [hk0]; omega
          rw [dite_eq_left hkl]
          have hidx : (⟨(k.succ : ℕ) - 1, by omega⟩ : Fin m).castSucc = (0 : Fin (m + 1)) := by
            ext; simp [hk0]
          exact hc₀_Ioo.2.trans (hidx ▸ (hcm_Ioo ⟨(k.succ : ℕ) - 1, by omega⟩).1)
      · have hk1 : ¬ (k.succ : ℕ) = 0 := by simp
        have hkl0 : k.val ≤ m := by omega
        simp only [Fin.val_castSucc, hk0, ↓reduceDIte, hkl0, hk1]
        by_cases hkl1 : (k.succ : ℕ) ≤ m
        · rw [dite_eq_left hkl1]
          have hidx : (⟨k.val - 1, by omega⟩ : Fin m).succ =
              (⟨(k.succ : ℕ) - 1, by omega⟩ : Fin m).castSucc := by
            ext; simp; omega
          exact (hcm_Ioo ⟨k.val - 1, by omega⟩).2.trans
            (hidx ▸ (hcm_Ioo ⟨(k.succ : ℕ) - 1, by omega⟩).1)
        · rw [dite_eq_right hkl1]
          have hidx : (⟨k.val - 1, by omega⟩ : Fin m).succ = Fin.last m := by
            ext; simp at hkl1 ⊢; omega
          exact (hcm_Ioo ⟨k.val - 1, by omega⟩).2.trans (hidx ▸ hcl_gt)
    exact ⟨s, hs_mono, hs_pos, hs_root⟩

private lemma exists_strictMono_roots_laguerreRodriguesOp (k : ℕ) :
    ∀ {γ : ℝ}, -1 < γ → ∀ {d : ℕ} {P : ℝ[X]}, P ≠ 0 → P.natDegree = d →
      ∀ r : Fin d → ℝ, StrictMono r → (∀ i, 0 < r i) → (∀ i, P.eval (r i) = 0) →
        laguerreRodriguesOp γ k P ≠ 0 ∧
          (laguerreRodriguesOp γ k P).natDegree = d + k ∧
          ∃ s : Fin (d + k) → ℝ, StrictMono s ∧ (∀ i, 0 < s i) ∧
            ∀ i, (laguerreRodriguesOp γ k P).eval (s i) = 0 := by
  induction k with
  | zero =>
    intro γ _ d P hP hdeg r hr_mono hr_pos hr_root
    simp only [laguerreRodriguesOp_zero, Nat.add_zero]
    exact ⟨hP, hdeg, r, hr_mono, hr_pos, hr_root⟩
  | succ k ih =>
    intro γ hγ d P hP hdeg r hr_mono hr_pos hr_root
    obtain ⟨hne1, hdeg1, s1, hs1_mono, hs1_pos, hs1_root⟩ :=
      ih (γ := γ + 1) (by linarith) hP hdeg r hr_mono hr_pos hr_root
    obtain ⟨hd, _⟩ := degree_laguerreStepOp_of_ne_zero (γ + 1) hne1
    have hne2 : laguerreStepOp (γ + 1) (laguerreRodriguesOp (γ + 1) k P) ≠ 0 := by
      intro hz; rw [hz, degree_zero, degree_eq_natDegree hne1] at hd
      exact WithBot.bot_ne_coe hd
    have hdeg2 : (laguerreStepOp (γ + 1) (laguerreRodriguesOp (γ + 1) k P)).natDegree =
        d + (k + 1) := by
      have hd' : ((laguerreStepOp (γ + 1) (laguerreRodriguesOp (γ + 1) k P)).natDegree :
          WithBot ℕ) = ((d + (k + 1) : ℕ) : WithBot ℕ) := by
        rw [← degree_eq_natDegree hne2, hd, degree_eq_natDegree hne1, hdeg1]
        norm_cast
      exact_mod_cast hd'
    obtain ⟨s2, hs2_mono, hs2_pos, hs2_root⟩ :=
      exists_strictMono_roots_laguerreStepOp (c := γ + 1) (by linarith) s1
        hs1_mono hs1_pos hs1_root
    refine ⟨by simpa [laguerreRodriguesOp_succ] using hne2,
      by simpa [laguerreRodriguesOp_succ] using hdeg2,
      s2, hs2_mono, hs2_pos, fun i ↦ by rw [laguerreRodriguesOp_succ]; exact hs2_root i⟩

private lemma multiLaguerreII_root_data {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n₁ n₂ : ℕ) :
    multiLaguerreII α β n₁ n₂ ≠ 0 ∧
      (multiLaguerreII α β n₁ n₂).Splits ∧
      (multiLaguerreII α β n₁ n₂).roots.Nodup ∧
      (multiLaguerreII α β n₁ n₂).roots.card = n₁ + n₂ ∧
      (multiLaguerreII α β n₁ n₂).roots.toFinset.card = n₁ + n₂ ∧
      (∀ x ∈ (multiLaguerreII α β n₁ n₂).roots, 0 < x) := by
  obtain ⟨hne₂, hdeg₂, r₂, hr₂_mono, hr₂_pos, hr₂_root⟩ :=
    exists_strictMono_roots_laguerreRodriguesOp n₂ hβ (one_ne_zero : (1 : ℝ[X]) ≠ 0) natDegree_one
      Fin.elim0 (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i)
  obtain ⟨hne₁, -, r₁, hr₁_mono, hr₁_pos, hr₁_root⟩ :=
    exists_strictMono_roots_laguerreRodriguesOp n₁ hα hne₂ hdeg₂ r₂ hr₂_mono hr₂_pos hr₂_root
  let hr₁' : Fin (n₁ + n₂) → ℝ := fun i ↦ r₁ ⟨i.val, by omega⟩
  have hr₁_mono' : StrictMono hr₁' := fun i j hij ↦ hr₁_mono (Fin.mk_lt_mk.mpr hij)
  have hr₁_pos' : ∀ i, 0 < hr₁' i := fun i ↦ hr₁_pos _
  have hr₁_root' : ∀ i, (laguerreRodriguesOp α n₁ (laguerreRodriguesOp β n₂ 1)).eval (hr₁' i) = 0 :=
    fun i ↦ hr₁_root _
  have hne : multiLaguerreII α β n₁ n₂ ≠ 0 := (multiLaguerreII_monic α β n₁ n₂).ne_zero
  have hdeg : (multiLaguerreII α β n₁ n₂).natDegree = n₁ + n₂ :=
    natDegree_multiLaguerreII α β n₁ n₂
  have hroot : ∀ i, (multiLaguerreII α β n₁ n₂).eval (hr₁' i) = 0 := by
    intro i; simp [multiLaguerreII_def, hr₁_root' i]
  obtain ⟨hsplits, hnodup, hcard, hcard_fin, hpos, -⟩ :=
    roots_finset_data_of_strictMono hne hdeg hr₁_mono' hr₁_pos' hroot
  exact ⟨hne, hsplits, hnodup, hcard, hcard_fin, hpos⟩

/-- For `-1 < α` and `-1 < β`, `multiLaguerreII α β n₁ n₂` splits over `ℝ`. -/
theorem splits_multiLaguerreII {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n₁ n₂ : ℕ) :
    (multiLaguerreII α β n₁ n₂).Splits :=
  (multiLaguerreII_root_data hα hβ n₁ n₂).2.1

/-- For `-1 < α` and `-1 < β`, the roots of `multiLaguerreII α β n₁ n₂` are simple. -/
theorem nodup_roots_multiLaguerreII {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n₁ n₂ : ℕ) :
    (multiLaguerreII α β n₁ n₂).roots.Nodup :=
  (multiLaguerreII_root_data hα hβ n₁ n₂).2.2.1

/-- For `-1 < α` and `-1 < β`, `multiLaguerreII α β n₁ n₂` has `n₁ + n₂` real roots. -/
theorem card_roots_multiLaguerreII {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n₁ n₂ : ℕ) :
    (multiLaguerreII α β n₁ n₂).roots.card = n₁ + n₂ :=
  (multiLaguerreII_root_data hα hβ n₁ n₂).2.2.2.1

/-- For `-1 < α` and `-1 < β`, `multiLaguerreII α β n₁ n₂` has `n₁ + n₂` distinct real roots. -/
theorem card_roots_toFinset_multiLaguerreII {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n₁ n₂ : ℕ) :
    (multiLaguerreII α β n₁ n₂).roots.toFinset.card = n₁ + n₂ :=
  (multiLaguerreII_root_data hα hβ n₁ n₂).2.2.2.2.1

/-- For `-1 < α` and `-1 < β`, every root of `multiLaguerreII α β n₁ n₂` is strictly positive. -/
theorem pos_of_mem_roots_multiLaguerreII {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n₁ n₂ : ℕ)
    {x : ℝ} (hx : x ∈ (multiLaguerreII α β n₁ n₂).roots) : 0 < x :=
  (multiLaguerreII_root_data hα hβ n₁ n₂).2.2.2.2.2 x hx

/-- The `k`-th smallest real zero of `multiLaguerreII α β n₁ n₂`, ordered increasingly, and `0`
outside the splitting regime. -/
def multiLaguerreIIZero (α β : ℝ) (n₁ n₂ : ℕ) (k : Fin (n₁ + n₂)) : ℝ :=
  if h : (multiLaguerreII α β n₁ n₂).roots.toFinset.card = n₁ + n₂ then
    (multiLaguerreII α β n₁ n₂).roots.toFinset.orderEmbOfFin h k
  else 0

/-- Definitional expansion of `multiLaguerreIIZero`. -/
theorem multiLaguerreIIZero_def (α β : ℝ) (n₁ n₂ : ℕ) (k : Fin (n₁ + n₂)) :
    multiLaguerreIIZero α β n₁ n₂ k =
      if h : (multiLaguerreII α β n₁ n₂).roots.toFinset.card = n₁ + n₂ then
        (multiLaguerreII α β n₁ n₂).roots.toFinset.orderEmbOfFin h k
      else 0 := by
  rw [multiLaguerreIIZero]

/-- For `-1 < α` and `-1 < β`, `multiLaguerreIIZero α β n₁ n₂` is strictly increasing. -/
theorem strictMono_multiLaguerreIIZero {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n₁ n₂ : ℕ) :
    StrictMono (multiLaguerreIIZero α β n₁ n₂) := by
  intro i j hij
  have hcard := card_roots_toFinset_multiLaguerreII hα hβ n₁ n₂
  simp only [multiLaguerreIIZero_def, hcard, ↓reduceDIte]
  exact ((multiLaguerreII α β n₁ n₂).roots.toFinset.orderEmbOfFin hcard).strictMono hij

/-- Every ordered zero `multiLaguerreIIZero α β n₁ n₂ k` belongs to
`(multiLaguerreII α β n₁ n₂).roots`. -/
theorem multiLaguerreIIZero_mem_roots {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n₁ n₂ : ℕ)
    (k : Fin (n₁ + n₂)) :
    multiLaguerreIIZero α β n₁ n₂ k ∈ (multiLaguerreII α β n₁ n₂).roots := by
  have hcard := card_roots_toFinset_multiLaguerreII hα hβ n₁ n₂
  simp only [multiLaguerreIIZero_def, hcard, ↓reduceDIte]
  exact Multiset.mem_toFinset.mp (orderEmbOfFin_mem _ hcard k)

/-- Every ordered zero `multiLaguerreIIZero α β n₁ n₂ k` is strictly positive. -/
theorem multiLaguerreIIZero_pos {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n₁ n₂ : ℕ)
    (k : Fin (n₁ + n₂)) : 0 < multiLaguerreIIZero α β n₁ n₂ k :=
  pos_of_mem_roots_multiLaguerreII hα hβ n₁ n₂ (multiLaguerreIIZero_mem_roots hα hβ n₁ n₂ k)

/-- `multiLaguerreII α β n₁ n₂` vanishes at `multiLaguerreIIZero α β n₁ n₂ k`. -/
@[simp]
theorem eval_multiLaguerreIIZero {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n₁ n₂ : ℕ)
    (k : Fin (n₁ + n₂)) :
    (multiLaguerreII α β n₁ n₂).eval (multiLaguerreIIZero α β n₁ n₂ k) = 0 :=
  (mem_roots (multiLaguerreII_monic α β n₁ n₂).ne_zero).mp
    (multiLaguerreIIZero_mem_roots hα hβ n₁ n₂ k)

/-- Membership in `(multiLaguerreII α β n₁ n₂).roots` is equivalent to being
`multiLaguerreIIZero`. -/
theorem mem_roots_multiLaguerreII_iff_exists_multiLaguerreIIZero {α β : ℝ} (hα : -1 < α)
    (hβ : -1 < β) (n₁ n₂ : ℕ) {x : ℝ} :
    x ∈ (multiLaguerreII α β n₁ n₂).roots ↔
      ∃ k : Fin (n₁ + n₂), multiLaguerreIIZero α β n₁ n₂ k = x := by
  have hcard := card_roots_toFinset_multiLaguerreII hα hβ n₁ n₂
  constructor
  · intro hx
    have hx' : x ∈ Set.range ((multiLaguerreII α β n₁ n₂).roots.toFinset.orderEmbOfFin hcard) := by
      rw [range_orderEmbOfFin, mem_coe, Multiset.mem_toFinset]
      exact hx
    obtain ⟨k, hk⟩ := hx'
    exact ⟨k, by simpa [multiLaguerreIIZero_def, hcard] using hk⟩
  · rintro ⟨k, rfl⟩
    exact multiLaguerreIIZero_mem_roots hα hβ n₁ n₂ k

end MultipleLaguerreII

end Papers.arxiv_2211_04858

end
