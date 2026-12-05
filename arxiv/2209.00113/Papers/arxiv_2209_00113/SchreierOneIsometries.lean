module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natalia Maślany, "Isometries of
   combinatorial Tsirelson spaces", arXiv:2209.00113, https://arxiv.org/abs/2209.00113, DOI:
   https://doi.org/10.1090/proc/16465. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SequenceSpace.CombinatorialTsirelson.WeakNull
public import Papers.arxiv_2209_00113.Preliminaries

import Mathlib.Data.PNat.Interval

/-!
# Classification of Linear Isometries on $T[\theta, \mathcal{S}_1]$

This module formalizes Section 3 of Natalia Maślany, *Isometries of combinatorial Tsirelson
spaces* (`arXiv:2209.00113v1`), classifying the linear isometries of the first-order combinatorial
Tsirelson spaces $T[\theta, \mathcal{S}_1]$ for $\theta \in (0, 1/2]$ and proving that the
converse fails at $\theta = 10/21$.

## Main declarations

* `Papers.arxiv_2209_00113.schreierOne_isometry_preserves_initial_span`:
  Claim 1 — every linear isometry $U$ on $T[\theta, \mathcal{S}_1]$ ($\theta \in (0, 1/2]$) maps
  $[e_1, \dots, e_n]$ into $[e_1, \dots, e_n]$ whenever $n \ge \lceil \theta^{-1} \rceil$.
* `Papers.arxiv_2209_00113.norm_eq_iSup_of_supp_le_ceilInv`:
  the norm on $[e_1, \dots, e_{\lceil \theta^{-1} \rceil}] \subset T[\theta, \mathcal{S}_1]$
  coincides with the supremum norm.
* `Papers.arxiv_2209_00113.schreierOne_isometry_initial_perm`:
  Claim 2 — on $\{1, \dots, \lceil \theta^{-1} \rceil\}$, $U e_n = \pm e_{\pi(n)}$ for a
  permutation $\pi$ of $\{1, \dots, \lceil \theta^{-1} \rceil\}$.
* `Papers.arxiv_2209_00113.schreierOne_isometry_tail_sign`:
  Claim 3 — for every $n > \lceil \theta^{-1} \rceil$, $U e_n = \pm e_n$.
* `Papers.arxiv_2209_00113.theorem_A`,
  `Papers.arxiv_2209_00113.theorem_A_linearIsometry`:
  Theorem A — complete characterization of linear isometries on $T[\theta, \mathcal{S}_1]$ for
  $\theta \in (0, 1/2]$.
* `Papers.arxiv_2209_00113.remark_5_counterexample`:
  Remark 5 — at $\theta = 10/21$, swapping $e_1$ and $e_3$ satisfies the structural form of
  Theorem A while mapping $x = e_1 + e_4 + e_5$ ($\|x\| = 1$) to $y = e_3 + e_4 + e_5$
  ($\|y\| = 30/21$), hence is not an isometry.

## Source correspondence

- Source paper: Natalia Maślany, *Isometries of combinatorial Tsirelson spaces*,
  `arXiv:2209.00113v1` (Proc. Amer. Math. Soc., DOI: `10.1090/proc/16465`).
- Section 3, Claim 1: `schreierOne_isometry_preserves_initial_span`.
- Section 3, Claim 2: `norm_eq_iSup_of_supp_le_ceilInv`,
  `schreierOne_isometry_initial_perm`.
- Section 3, Claim 3: `schreierOne_isometry_tail_sign`.
- `\label{Th:A}`: `theorem_A`, `theorem_A_linearIsometry`.
- `\label{l1}` (Remark 5): `remark_5_counterexample`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2209_00113

open PaperLib
open CombinatorialTsirelson
open scoped BigOperators ENNReal Ordinal

private noncomputable def spaceEquivOfEq {θ : ℝ}
    {ℱ₁ ℱ₂ : Set (Finset ℕ+)} (h : ℱ₁ = ℱ₂) :
    Space ℝ θ ℱ₁ ≃ₗᵢ[ℝ] Space ℝ θ ℱ₂ :=
  h ▸ LinearIsometryEquiv.refl ℝ (Space ℝ θ ℱ₁)

private lemma spaceEquivOfEq_apply {θ : ℝ}
    {ℱ₁ ℱ₂ : Set (Finset ℕ+)} (h : ℱ₁ = ℱ₂) (x : Space ℝ θ ℱ₁) (m : ℕ+) :
    spaceEquivOfEq h x m = x m := by
  subst h; rfl

private lemma spaceEquivOfEq_basisVec {θ : ℝ} [Fact (θ ≤ 1)]
    {ℱ₁ ℱ₂ : Set (Finset ℕ+)} (h : ℱ₁ = ℱ₂) (n : ℕ+) :
    spaceEquivOfEq h (Space.basisVec ℝ θ ℱ₁ n) = Space.basisVec ℝ θ ℱ₂ n := by
  subst h; rfl

private lemma spaceEquivOfEq_restrictOp {θ : ℝ}
    {ℱ₁ ℱ₂ : Set (Finset ℕ+)} (h : ℱ₁ = ℱ₂) (E : Finset ℕ+) (x : Space ℝ θ ℱ₁) :
    spaceEquivOfEq h (Space.restrictOp ℝ θ ℱ₁ E x) =
      Space.restrictOp ℝ θ ℱ₂ E (spaceEquivOfEq h x) := by
  subst h; rfl

/-! ### Basic norm identities for two-term combinations and linear isometries -/

section Helpers

/-- Any linear isometry on a normed space preserves norms. -/
theorem isometry_norm_eq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E →L[ℝ] F} (hf : Isometry f) (x : E) : ‖f x‖ = ‖x‖ := by
  have h := hf.dist_eq x 0
  rwa [map_zero, dist_zero_right, dist_zero_right] at h

/-- For `θ ∈ (0, 1/2]`, any two distinct unit basis vectors satisfy
`‖e_i + s • e_j‖ = 1` when `s = 1` or `s = -1`. -/
theorem norm_basisVec_add_sign_smul_eq_one {θ : ℝ} [Fact (0 < θ)] (hθhalf : θ ≤ 1 / 2)
    {ℱ : Set (Finset ℕ+)} {i j : ℕ+} (hij : i ≠ j) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    let _ : Fact (θ ≤ 1) := ⟨le_trans hθhalf (by norm_num)⟩
    ‖basisVec θ ℱ i + s • basisVec θ ℱ j‖ = 1 := by
  have hθ0 : 0 < θ := Fact.out
  have hθ1 : θ ≤ 1 := le_trans hθhalf (by norm_num)
  have hfact1 : Fact (θ ≤ 1) := ⟨hθ1⟩
  set x : Space ℝ θ ℱ := basisVec θ ℱ i + s • basisVec θ ℱ j
  have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hx_apply : ∀ n : ℕ+, x n = if n = i then 1 else if n = j then s else 0 := by
    intro n
    simp only [x, Space.add_apply, Space.smul_apply, Space.basisVec_apply, Pi.single_apply]
    by_cases hni : n = i
    · subst hni; simp [hij]
    · by_cases hnj : n = j
      · subst hnj; simp [hni]
      · simp [hni, hnj]
  have hlower : 1 ≤ ‖x‖ := by
    have hc := Space.coord_norm_le_norm x i
    rw [hx_apply i, ite_eq_left rfl, Real.norm_eq_abs, abs_one] at hc
    exact hc
  have hupper : ‖x‖ ≤ 1 := by
    rw [Space.norm_eq_max_sup ℝ θ ℱ x]
    refine max_le (ciSup_le fun n ↦ ?_) (ciSup_le fun d ↦ ?_)
    · rw [hx_apply n]
      split_ifs
      · simp
      · simp [Real.norm_eq_abs, hs_abs]
      · simp
    · by_cases hadm_ex : ∃ E : Fin d → Finset ℕ+, IsBlockAdmissible ℱ E
      · obtain ⟨E₀, _⟩ := hadm_ex
        have : Nonempty (Fin d → Finset ℕ+) := ⟨E₀⟩
        refine ciSup_le fun E ↦ ?_
        by_cases hE : IsBlockAdmissible ℱ E
        · simp only [ciSup_pos hE]
          let S : Finset ℕ+ := {i, j}
          have hterm : ∀ r : Fin d, ‖restrictOp θ ℱ (E r) x‖ ≤ ((E r ∩ S).card : ℝ) := by
            intro r
            have hle : tsirelsonENorm θ ℱ (restrict (E r) (⇑x)) ≤ ((E r ∩ S).card : ℝ≥0∞) := by
              refine (tsirelsonENorm_le_tsum hθ1 _).trans ?_
              rw [tsum_eq_sum (s := E r ∩ S) fun n hn ↦ ?_]
              · refine (Finset.sum_le_sum fun n _ ↦ ?_).trans
                  (le_of_eq (by rw [Finset.sum_const, nsmul_eq_mul, mul_one]))
                simp only [restrict_apply, hx_apply]
                split_ifs
                · simp
                · rw [Real.eNorm_eq_ofReal_abs, hs_abs]; simp
                · simp
                · simp
              · simp only [Finset.mem_inter, S, Finset.mem_insert, Finset.mem_singleton,
                  not_and_or, not_or] at hn
                simp only [restrict_apply, hx_apply]
                rcases hn with hnE | ⟨hni, hnj⟩
                · simp [hnE]
                · simp [hni, hnj]
            have hto := ENNReal.toReal_mono (ENNReal.natCast_ne_top _) hle
            have hfun : restrict (E r) (⇑x) = ⇑(restrictOp θ ℱ (E r) x) :=
              funext fun n ↦ (Space.restrictOp_apply ℝ θ ℱ (E r) x n).symm
            rw [hfun] at hto
            simpa [Space.norm_def] using hto
          have hsum_card : ∑ r : Fin d, ((E r ∩ S).card : ℝ) ≤ 2 := by
            have hnat : ∑ r : Fin d, (E r ∩ S).card ≤ 2 := by
              calc
                ∑ r : Fin d, (E r ∩ S).card
                  = (Finset.univ.biUnion fun r : Fin d ↦ E r ∩ S).card := by
                      symm
                      refine Finset.card_biUnion fun r _ s' _ hrs ↦ ?_
                      exact (hE.disjoint hrs).mono Finset.inter_subset_left
                        Finset.inter_subset_left
                _ ≤ S.card := Finset.card_le_card
                      (Finset.biUnion_subset.mpr fun _ _ ↦ Finset.inter_subset_right)
                _ ≤ 2 := Finset.card_le_two
            exact_mod_cast hnat
          calc
            θ * ∑ r : Fin d, ‖restrictOp θ ℱ (E r) x‖
              ≤ θ * ∑ r : Fin d, ((E r ∩ S).card : ℝ) :=
                  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦ hterm r) hθ0.le
            _ ≤ (1 / 2) * 2 := by nlinarith
            _ = 1 := by norm_num
        · simp only [ciSup_neg hE, Real.sSup_empty]
          positivity
      · push Not at hadm_ex
        have hE0 : ∀ E : Fin d → Finset ℕ+,
            (⨆ (_ : IsBlockAdmissible ℱ E), θ * ∑ i : Fin d, ‖restrictOp θ ℱ (E i) x‖) = 0 :=
          fun E ↦ by simp [hadm_ex E]
        simp_rw [hE0, ciSup_const]
        positivity
  exact le_antisymm hupper hlower

private lemma sign_zero_of_abs_add_pm_le_one {a b : ℝ} (ha : a = 1 ∨ a = -1)
    (hplus : |a + b| ≤ 1) (hminus : |a - b| ≤ 1) : b = 0 := by
  rw [abs_le] at hplus hminus
  rcases ha with rfl | rfl <;> linarith

end Helpers

/-! ### Section 3: Claims 1–3 and Theorem A on $T[\theta, \mathcal{S}_1]$ -/

section Section3

/-- **Claim 1 (Section 3)**: For $\theta \in (0, 1/2]$, any linear isometry $U$ on
$T[\theta, \mathcal{S}_1]$, any $n \ge \lceil \theta^{-1} \rceil$, and any $1 \le j \le n$,
the image $U e_j$ has zero coordinates beyond $n$. -/
theorem schreierOne_isometry_preserves_initial_span {θ : ℝ} [Fact (0 < θ)] (hθhalf : θ ≤ 1 / 2)
    {U : CTSpaceOne θ →L[ℝ] CTSpaceOne θ} (hU : Isometry U)
    {n : ℕ} (hn : ceilInv θ ≤ n) {j : ℕ+} (hj : (j : ℕ) ≤ n) {i : ℕ+} (hi : n < (i : ℕ)) :
    let _ : Fact (θ ≤ 1) := ⟨le_trans hθhalf (by norm_num)⟩
    (U (basisVec θ schreierOne j)) i = 0 := by
  have hθ0 : 0 < θ := Fact.out
  have hθ1 : θ ≤ 1 := le_trans hθhalf (by norm_num)
  have hfact1 : Fact (θ ≤ 1) := ⟨hθ1⟩
  have hsys := isNestedFundamentalSeqSystem_nestedFundamentalSeqSystem
  have hn_pos : 0 < n := Nat.lt_of_lt_of_le (one_le_ceilInv hθ0) hn
  let np : ℕ+ := ⟨n, hn_pos⟩
  let w : CTSpaceOne θ := restrictOp θ schreierOne (Finset.Iic np) (U (basisVec θ schreierOne j))
  let x : CTSpaceOne θ := U (basisVec θ schreierOne j) - w
  have hx_eq_i : x i = (U (basisVec θ schreierOne j)) i := by
    have hnot : i ∉ Finset.Iic np := by
      rw [Finset.mem_Iic]
      exact not_le.mpr (Subtype.mk_lt_mk.mpr hi)
    simp [x, w, Space.sub_apply, Space.restrictOp_apply, restrict_apply, hnot]
  have hx_vanish : ∀ r ≤ np, x r = 0 := by
    intro r hr
    simp [x, w, Space.sub_apply, Space.restrictOp_apply, restrict_apply, hr]
  suffices hx0 : ‖x‖ = 0 by
    have hc := Space.coord_norm_le_norm x i
    rw [hx0, hx_eq_i, norm_le_zero_iff] at hc
    exact hc
  refine le_antisymm (le_of_forall_pos_le_add fun δ hδ ↦ ?_) (norm_nonneg x)
  rw [zero_add]
  let C : ℝ := 2 + ((n : ℝ) + 1) * θ⁻¹ + (n : ℝ)
  have hC_pos : 0 < C := by positivity
  let ε : ℝ := δ / C
  have hε : 0 < ε := div_pos hδ hC_pos
  obtain ⟨M₀, hnp_lt_M₀, hx'_approx⟩ :=
    exists_finitely_supported_tail_approx Set.Subset.rfl hx_vanish hε
  let x' : CTSpaceOne θ := restrictOp θ schreierOne (Finset.Ioc np M₀) x
  have hstep_ex : ∀ L : ℕ+, ∃ jk Mk : ℕ+, L < jk ∧ L < Mk ∧
      ‖U (basisVec θ schreierOne jk) -
        restrictOp θ schreierOne (Finset.Ioc L Mk) (U (basisVec θ schreierOne jk))‖ < ε := by
    intro L
    have h1_lt : (1 : Ordinal.{0}) < ω₁ :=
      lt_trans Ordinal.one_lt_omega0 Ordinal.omega0_lt_omega_one
    have hθ_lt1 : θ < 1 := lt_of_le_of_lt hθhalf (by norm_num)
    let e := spaceEquivOfEq (θ := θ) (schreierFamily_one nestedFundamentalSeqSystem)
    let U' : Space ℝ θ (schreierFamily nestedFundamentalSeqSystem 1) →L[ℝ]
        Space ℝ θ (schreierFamily nestedFundamentalSeqSystem 1) :=
      e.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        (U.comp e.toContinuousLinearEquiv.toContinuousLinearMap)
    obtain ⟨jk, Mk, hL_jk, hL_Mk, happrox⟩ :=
      exists_finitely_supported_image_basisVec_approx hsys le_rfl h1_lt hθ_lt1 U' L hε
    refine ⟨jk, Mk, hL_jk, hL_Mk, ?_⟩
    have h1 : U' (Space.basisVec ℝ θ (schreierFamily nestedFundamentalSeqSystem 1) jk) =
        e.symm (U (basisVec θ schreierOne jk)) := by
      simp [U', e, spaceEquivOfEq_basisVec]
    have h2 : Space.restrictOp ℝ θ (schreierFamily nestedFundamentalSeqSystem 1) (Finset.Ioc L Mk)
        (e.symm (U (basisVec θ schreierOne jk))) =
        e.symm (restrictOp θ schreierOne (Finset.Ioc L Mk) (U (basisVec θ schreierOne jk))) := by
      apply e.injective
      rw [spaceEquivOfEq_restrictOp, e.apply_symm_apply, e.apply_symm_apply]
    rw [h1, h2, ← map_sub, e.symm.norm_map] at happrox
    exact happrox
  let StepT := Σ' (jk Mk L : ℕ+), L < jk ∧ L < Mk ∧
    ‖U (basisVec θ schreierOne jk) -
      restrictOp θ schreierOne (Finset.Ioc L Mk) (U (basisVec θ schreierOne jk))‖ < ε
  let mkStep : ℕ+ → StepT := fun L ↦ by
    classical
    have hex := hstep_ex L
    let jk := Classical.choose hex
    have hjk := Classical.choose_spec hex
    let Mk := Classical.choose hjk
    have hMk := Classical.choose_spec hjk
    exact ⟨jk, Mk, L, hMk.1, hMk.2.1, hMk.2.2⟩
  let seq : ℕ → StepT := Nat.rec (mkStep M₀) fun _ prev ↦ mkStep (max prev.2.1 prev.1)
  let jseq : ℕ → ℕ+ := fun k ↦ (seq k).1
  let Mseq : ℕ → ℕ+ := fun k ↦ (seq k).2.1
  let Lseq : ℕ → ℕ+ := fun k ↦ (seq k).2.2.1
  have hL_lt_j : ∀ k, Lseq k < jseq k := fun k ↦ (seq k).2.2.2.1
  have hL_lt_M : ∀ k, Lseq k < Mseq k := fun k ↦ (seq k).2.2.2.2.1
  have hj_mono : StrictMono jseq := strictMono_nat_of_lt_succ fun k ↦
    lt_of_le_of_lt (le_max_right (Mseq k) (jseq k)) (hL_lt_j (k + 1))
  have hM0_lt_j0 : M₀ < jseq 0 := hL_lt_j 0
  let yseq : ℕ → CTSpaceOne θ := fun k ↦
    restrictOp θ schreierOne (Finset.Ioc (Lseq k) (Mseq k)) (U (basisVec θ schreierOne (jseq k)))
  have hy_approx : ∀ k, ‖U (basisVec θ schreierOne (jseq k)) - yseq k‖ < ε :=
    fun k ↦ (seq k).2.2.2.2.2
  let A : Finset ℕ+ := (Finset.range n).image jseq
  have hA_card : A.card = n := by
    rw [Finset.card_image_of_injective _ hj_mono.injective, Finset.card_range]
  have hA_mem : A ∈ schreierOne := by
    rw [mem_schreierOne_iff]
    refine Or.inr fun a ha ↦ ?_
    rcases Finset.mem_image.mp ha with ⟨k, _, rfl⟩
    rw [hA_card]
    exact le_of_lt
      (lt_of_lt_of_le (lt_trans hnp_lt_M₀ hM0_lt_j0) (hj_mono.monotone (Nat.zero_le k)))
  have hj_lt_A : ∀ r ∈ A, j < r := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨k, _, rfl⟩
    have hj_le_np : j ≤ np := Subtype.mk_le_mk.mpr hj
    exact lt_of_le_of_lt hj_le_np
      (lt_of_lt_of_le (lt_trans hnp_lt_M₀ hM0_lt_j0) (hj_mono.monotone (Nat.zero_le k)))
  have hj_notMem_A : j ∉ A := fun hjA ↦ lt_irrefl j (hj_lt_A j hjA)
  have hjA_notMem : insert j A ∉ schreierOne := by
    intro hmem
    rcases mem_schreierOne_iff.mp hmem with hemp | hlow
    · exact Finset.insert_ne_empty j A hemp
    · have h1 := hlow j (Finset.mem_insert_self j A)
      rw [Finset.card_insert_of_notMem hj_notMem_A, hA_card] at h1
      omega
  have hnorm_lhs :
      ‖basisVec θ schreierOne j + ∑ k ∈ Finset.range n, basisVec θ schreierOne (jseq k)‖ =
        θ * (n : ℝ) := by
    have hsum : (∑ k ∈ Finset.range n, basisVec θ schreierOne (jseq k)) =
        ∑ r ∈ A, basisVec θ schreierOne r :=
      (Finset.sum_image (fun _ _ _ _ h ↦ hj_mono.injective h)).symm
    have h1_lt : (1 : Ordinal.{0}) < ω₁ :=
      lt_trans Ordinal.one_lt_omega0 Ordinal.omega0_lt_omega_one
    rw [hsum, ← schreierFamily_one nestedFundamentalSeqSystem]
    have hres :=
      norm_single_add_sum_eq hθhalf isNestedFundamentalSeqSystem_nestedFundamentalSeqSystem
      le_rfl h1_lt (by rwa [schreierFamily_one]) hj_lt_A
      (hA_card.symm ▸ hn) (by rwa [schreierFamily_one])
    simpa [schreierFamily_one, hA_card] using hres
  have hU_image :
      U (basisVec θ schreierOne j + ∑ k ∈ Finset.range n, basisVec θ schreierOne (jseq k)) =
        w + x + ∑ k ∈ Finset.range n, U (basisVec θ schreierOne (jseq k)) := by
    rw [map_add, map_sum]
    have hwx : U (basisVec θ schreierOne j) = w + x := by simp [x]
    rw [hwx]
  have hupper_approx :
      ‖w + x' + ∑ k ∈ Finset.range n, yseq k‖ ≤ θ * (n : ℝ) + ((n : ℝ) + 1) * ε := by
    have hdiff :
        (w + x' + ∑ k ∈ Finset.range n, yseq k) -
          (w + x + ∑ k ∈ Finset.range n, U (basisVec θ schreierOne (jseq k))) =
        (x' - x) + ∑ k ∈ Finset.range n, (yseq k - U (basisVec θ schreierOne (jseq k))) := by
      have h1 :
          (w + x' + ∑ k ∈ Finset.range n, yseq k) -
            (w + x + ∑ k ∈ Finset.range n, U (basisVec θ schreierOne (jseq k))) =
          (x' - x) + (∑ k ∈ Finset.range n, yseq k -
            ∑ k ∈ Finset.range n, U (basisVec θ schreierOne (jseq k))) := by abel
      rw [h1, ← Finset.sum_sub_distrib]
    have hdiff_norm :
        ‖(w + x' + ∑ k ∈ Finset.range n, yseq k) -
          (w + x + ∑ k ∈ Finset.range n, U (basisVec θ schreierOne (jseq k)))‖ ≤
        ((n : ℝ) + 1) * ε := by
      rw [hdiff]
      calc
        ‖(x' - x) + ∑ k ∈ Finset.range n, (yseq k - U (basisVec θ schreierOne (jseq k)))‖
          ≤ ‖x' - x‖ + ∑ k ∈ Finset.range n, ‖yseq k - U (basisVec θ schreierOne (jseq k))‖ :=
              le_trans (norm_add_le _ _) (add_le_add le_rfl (norm_sum_le _ _))
        _ ≤ ε + ∑ _k ∈ Finset.range n, ε := by
              refine add_le_add ?_ (Finset.sum_le_sum fun k _ ↦ ?_)
              · rw [norm_sub_rev]; exact le_of_lt hx'_approx
              · rw [norm_sub_rev]; exact le_of_lt (hy_approx k)
        _ = ((n : ℝ) + 1) * ε := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    have hU_norm :
        ‖w + x + ∑ k ∈ Finset.range n, U (basisVec θ schreierOne (jseq k))‖ = θ * (n : ℝ) := by
      rw [← hU_image, isometry_norm_eq hU, hnorm_lhs]
    calc
      ‖w + x' + ∑ k ∈ Finset.range n, yseq k‖
        ≤ ‖w + x + ∑ k ∈ Finset.range n, U (basisVec θ schreierOne (jseq k))‖ +
            ‖(w + x' + ∑ k ∈ Finset.range n, yseq k) -
              (w + x + ∑ k ∈ Finset.range n, U (basisVec θ schreierOne (jseq k)))‖ :=
            norm_le_insert' _ _
      _ ≤ θ * (n : ℝ) + ((n : ℝ) + 1) * ε := add_le_add (le_of_eq hU_norm) hdiff_norm
  let Eblk : Fin (n + 1) → Finset ℕ+ := fun r ↦
    if hr : r.val = 0 then Finset.Ioc np M₀ else Finset.Ioc (Lseq (r.val - 1)) (Mseq (r.val - 1))
  let zblk : Fin (n + 1) → CTSpaceOne θ := fun r ↦
    if hr : r.val = 0 then x' else yseq (r.val - 1)
  have hE_ne : ∀ r : Fin (n + 1), (Eblk r).Nonempty := fun r ↦ by
    dsimp only [Eblk]; split_ifs
    · exact ⟨M₀, Finset.mem_Ioc.mpr ⟨hnp_lt_M₀, le_rfl⟩⟩
    · exact ⟨Mseq (r.val - 1), Finset.mem_Ioc.mpr ⟨hL_lt_M (r.val - 1), le_rfl⟩⟩
  have hE0_eq : Eblk ⟨0, Nat.succ_pos n⟩ = Finset.Ioc np M₀ := dite_eq_left rfl
  have hE_low : n + 1 ≤ ((Eblk ⟨0, Nat.succ_pos n⟩).min' (hE_ne ⟨0, Nat.succ_pos n⟩) : ℕ) := by
    have hmem := Finset.min'_mem (Eblk ⟨0, Nat.succ_pos n⟩) (hE_ne ⟨0, Nat.succ_pos n⟩)
    simp only [hE0_eq, Finset.mem_Ioc] at hmem
    have hlt : n < ((Eblk ⟨0, Nat.succ_pos n⟩).min' (hE_ne ⟨0, Nat.succ_pos n⟩) : ℕ) := hmem.1
    omega
  have hE_lt_succ : ∀ r : Fin n, FinsetLt (Eblk r.castSucc) (Eblk r.succ) := fun r ↦ by
    rw [finsetLt_iff]
    intro a ha b hb
    dsimp only [Eblk, Fin.val_castSucc, Fin.val_succ] at ha hb
    rw [dite_eq_right (Nat.succ_ne_zero r.val), Finset.mem_Ioc, Nat.add_sub_cancel] at hb
    rcases Nat.eq_zero_or_pos r.val with hr0 | hrpos
    · rw [dite_eq_left hr0, Finset.mem_Ioc] at ha
      rw [hr0] at hb
      exact lt_of_le_of_lt ha.2 hb.1
    · rw [dite_eq_right (Nat.ne_of_gt hrpos), Finset.mem_Ioc] at ha
      have hr1 : r.val = r.val - 1 + 1 := (Nat.sub_add_cancel hrpos).symm
      rw [hr1] at hb
      exact lt_of_le_of_lt ha.2 (lt_of_le_of_lt (le_max_left _ _) hb.1)
  have hE_lt : ∀ {r₁ r₂ : Fin (n + 1)}, r₁ < r₂ → FinsetLt (Eblk r₁) (Eblk r₂) := by
    intro r₁ r₂ hlt
    obtain ⟨k, hk⟩ : ∃ k : ℕ, r₂.val = r₁.val + 1 + k :=
      ⟨r₂.val - r₁.val - 1, by have : r₁.val < r₂.val := hlt; omega⟩
    induction k generalizing r₂ with
    | zero =>
      let r1_fin : Fin n := ⟨r₁.val, by omega⟩
      have heq : r₂ = r1_fin.succ := Fin.ext (by simp [r1_fin]; omega)
      rw [heq]
      exact hE_lt_succ r1_fin
    | succ k ih =>
      let rmid_fin : Fin n := ⟨r₁.val + 1 + k, by omega⟩
      have h1 : FinsetLt (Eblk r₁) (Eblk rmid_fin.castSucc) :=
        ih (Fin.mk_lt_mk.mpr (by simp [rmid_fin]; omega)) (by simp [rmid_fin])
      have h2 : r₂ = rmid_fin.succ := Fin.ext (by simp [rmid_fin]; omega)
      rw [h2]
      exact h1.trans (hE_lt_succ rmid_fin) (hE_ne rmid_fin.castSucc)
  have hlower_block :
      θ * (‖x'‖ + ∑ k ∈ Finset.range n, ‖yseq k‖) ≤ ‖w + x' + ∑ k ∈ Finset.range n, yseq k‖ := by
    have hsum_z : (∑ r : Fin (n + 1), zblk r) = x' + ∑ k ∈ Finset.range n, yseq k := by
      rw [Fin.sum_univ_succ]
      simp [zblk, Finset.sum_range]
    have hsum_znorm : (∑ r : Fin (n + 1), ‖zblk r‖) = ‖x'‖ + ∑ k ∈ Finset.range n, ‖yseq k‖ := by
      rw [Fin.sum_univ_succ]
      simp [zblk, Finset.sum_range]
    have hw_lt : FinsetLt (Finset.Iic np) (Eblk ⟨0, Nat.succ_pos n⟩) := by
      rw [finsetLt_iff]
      intro a ha b hb
      rw [Finset.mem_Iic] at ha
      rw [hE0_eq, Finset.mem_Ioc] at hb
      exact lt_of_le_of_lt ha hb.1
    have hres := norm_sum_block_ge_schreierOne (Nat.succ_pos n) hE_ne hE_low hE_lt
      (w := w) (Ew := Finset.Iic np)
      (fun m hm ↦ by
        by_contra hnot
        rw [Space.restrictOp_apply, restrict_apply, ite_eq_right hnot] at hm
        exact hm rfl)
      hw_lt
      (x := zblk)
      (fun r m hm ↦ by
        dsimp only [Eblk, zblk] at hm ⊢
        by_cases hr : (r : ℕ) = 0
        · rw [dite_eq_left hr] at hm ⊢
          by_contra hnot
          rw [Space.restrictOp_apply, restrict_apply, ite_eq_right hnot] at hm
          exact hm rfl
        · rw [dite_eq_right hr] at hm ⊢
          by_contra hnot
          rw [Space.restrictOp_apply, restrict_apply, ite_eq_right hnot] at hm
          exact hm rfl)
    rw [hsum_znorm, hsum_z, ← add_assoc] at hres
    exact hres
  have hy_norm_ge : ∀ k : ℕ, 1 - ε ≤ ‖yseq k‖ := fun k ↦ by
    have hU_b : ‖U (basisVec θ schreierOne (jseq k))‖ = 1 := by
      rw [isometry_norm_eq hU, Space.norm_basisVec]
    have h1 : ‖U (basisVec θ schreierOne (jseq k))‖ ≤
        ‖yseq k‖ + ‖U (basisVec θ schreierOne (jseq k)) - yseq k‖ := norm_le_insert' _ _
    linarith [hy_approx k]
  have hx'_bound : ‖x'‖ < (((n : ℝ) + 1) * θ⁻¹ + 1 + (n : ℝ)) * ε := by
    have hsum_y : (n : ℝ) * (1 - ε) ≤ ∑ k ∈ Finset.range n, ‖yseq k‖ := by
      calc
        (n : ℝ) * (1 - ε) = ∑ _k ∈ Finset.range n, (1 - ε) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑ k ∈ Finset.range n, ‖yseq k‖ := Finset.sum_le_sum fun k _ ↦ hy_norm_ge k
    have hcomb : θ * (‖x'‖ + (n : ℝ) * (1 - ε)) ≤ θ * (n : ℝ) + ((n : ℝ) + 1) * ε :=
      le_trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hsum_y) hθ0.le)
        (hlower_block.trans hupper_approx)
    have hmul := mul_lt_mul_of_pos_left
      (show θ * (‖x'‖ + (n : ℝ) * (1 - ε)) < θ * (n : ℝ) + ((n : ℝ) + 1) * ε + θ * ε by
        linarith [mul_pos hθ0 hε]) (inv_pos.mpr hθ0)
    have hcancel : θ⁻¹ * (θ * (‖x'‖ + (n : ℝ) * (1 - ε))) = ‖x'‖ + (n : ℝ) * (1 - ε) := by
      rw [← mul_assoc, inv_mul_cancel₀ hθ0.ne', one_mul]
    have hrhs : θ⁻¹ * (θ * (n : ℝ) + ((n : ℝ) + 1) * ε + θ * ε) =
        (n : ℝ) + (((n : ℝ) + 1) * θ⁻¹ + 1) * ε := by
      field_simp [hθ0.ne']
      ring
    rw [hcancel, hrhs] at hmul
    have h1 : (n : ℝ) * (1 - ε) = (n : ℝ) - (n : ℝ) * ε := by ring
    have h2 : (((n : ℝ) + 1) * θ⁻¹ + 1) * ε = ((n : ℝ) + 1) * θ⁻¹ * ε + ε := by ring
    have h3 : (((n : ℝ) + 1) * θ⁻¹ + 1 + (n : ℝ)) * ε =
        ((n : ℝ) + 1) * θ⁻¹ * ε + ε + (n : ℝ) * ε := by ring
    rw [h1, h2] at hmul
    rw [h3]
    linarith
  exact le_of_lt (calc
    ‖x‖ = ‖(x - x') + x'‖ := by congr 1; abel
    _ ≤ ‖x - x'‖ + ‖x'‖ := norm_add_le _ _
    _ < ε + (((n : ℝ) + 1) * θ⁻¹ + 1 + (n : ℝ)) * ε := add_lt_add hx'_approx hx'_bound
    _ = C * ε := by dsimp only [C]; ring
    _ = δ := mul_div_cancel₀ δ hC_pos.ne')

/-- **Claim 2 (first part, Section 3)**: On $[e_1, \dots, e_{\lceil \theta^{-1} \rceil}] \subset
T[\theta, \mathcal{S}_1]$ ($\theta \in (0, 1/2]$), the norm agrees with the supremum norm. -/
theorem norm_eq_iSup_of_supp_le_ceilInv {θ : ℝ} [Fact (0 < θ)] (hθhalf : θ ≤ 1 / 2)
    {x : CTSpaceOne θ} (hx : ∀ i : ℕ+, ceilInv θ < (i : ℕ) → x i = 0) :
    ‖x‖ = ⨆ i : ℕ+, ‖x i‖ := by
  have hθ0 : 0 < θ := Fact.out
  have hlower : (⨆ i : ℕ+, ‖x i‖) ≤ ‖x‖ :=
    ciSup_le fun i ↦ Space.coord_norm_le_norm x i
  have hupper : ‖x‖ ≤ ⨆ i : ℕ+, ‖x i‖ := by
    let c : ℝ := θ * ((ceilInv θ : ℝ) - 1)
    have hc_lt : c < 1 := by
      have h1 : θ * ((ceilInv θ : ℝ) - 1) = θ * (ceilInv θ : ℝ) - θ := by ring
      have h2 := ceilInv_lt_inv_add_one hθ0
      have h3 : θ * (ceilInv θ : ℝ) < θ * (θ⁻¹ + 1) := mul_lt_mul_of_pos_left h2 hθ0
      have h4 : θ * (θ⁻¹ + 1) = 1 + θ := by
        rw [mul_add, mul_inv_cancel₀ hθ0.ne', mul_one]
      dsimp only [c]
      linarith
    have hle_max : ‖x‖ ≤ max (⨆ i : ℕ+, ‖x i‖) (c * ‖x‖) := by
      conv_lhs => rw [Space.norm_eq_max_sup ℝ θ schreierOne x]
      refine max_le (le_max_left _ _) (ciSup_le fun d ↦ ?_)
      by_cases hadm_ex : ∃ E : Fin d → Finset ℕ+, IsBlockAdmissible schreierOne E
      · obtain ⟨E₀, _⟩ := hadm_ex
        have : Nonempty (Fin d → Finset ℕ+) := ⟨E₀⟩
        refine ciSup_le fun E ↦ ?_
        by_cases hE : IsBlockAdmissible schreierOne E
        · rw [ciSup_pos hE]
          rcases isBlockAdmissible_schreierOne_iff.mp hE with ⟨hd, hne, hlow, hlt⟩
          by_cases hmin_lt : ((E ⟨0, hd⟩).min' (hne ⟨0, hd⟩) : ℕ) < ceilInv θ
          · apply le_max_of_le_right
            have hd_le : (d : ℝ) ≤ (ceilInv θ : ℝ) - 1 := by
              have : d ≤ ceilInv θ - 1 := by omega
              have h1 : 1 ≤ ceilInv θ := one_le_ceilInv hθ0
              exact_mod_cast this
            calc
              θ * ∑ i : Fin d, ‖restrictOp θ schreierOne (E i) x‖
                ≤ θ * ∑ _i : Fin d, ‖x‖ :=
                    mul_le_mul_of_nonneg_left
                      (Finset.sum_le_sum fun i _ ↦ Space.norm_restrictOp_le _ _ _ _ _)
                      hθ0.le
              _ = (θ * (d : ℝ)) * ‖x‖ := by
                    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
              _ ≤ c * ‖x‖ :=
                    mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_left hd_le hθ0.le) (norm_nonneg x)
          · apply le_max_of_le_left
            push Not at hmin_lt
            let Nθ : ℕ+ := ⟨ceilInv θ, one_le_ceilInv hθ0⟩
            have hfact1 : Fact (θ ≤ 1) := ⟨le_trans hθhalf (by norm_num)⟩
            have hzero_gt0 : ∀ i : Fin d, i ≠ ⟨0, hd⟩ →
                restrictOp θ schreierOne (E i) x = 0 := by
              intro i hi
              refine Space.ext fun m ↦ ?_
              rw [Space.restrictOp_apply, restrict_apply, Space.zero_apply]
              by_cases hm : m ∈ E i
              · rw [ite_eq_left hm]
                have hpos : (⟨0, hd⟩ : Fin d) < i :=
                  Fin.mk_lt_mk.mpr (Nat.pos_of_ne_zero fun h ↦ hi (Fin.ext h))
                have hlt_m := (finsetLt_iff.mp (hlt hpos))
                  ((E ⟨0, hd⟩).min' (hne ⟨0, hd⟩)) (Finset.min'_mem (E ⟨0, hd⟩) (hne ⟨0, hd⟩))
                  m hm
                have : ceilInv θ < (m : ℕ) := lt_of_le_of_lt hmin_lt hlt_m
                exact hx m this
              · exact ite_eq_right hm
            have h0_eq : restrictOp θ schreierOne (E ⟨0, hd⟩) x =
                if Nθ ∈ E ⟨0, hd⟩ then
                  x Nθ • Space.basisVec ℝ θ schreierOne Nθ
                else 0 := by
              refine Space.ext fun m ↦ ?_
              rw [Space.restrictOp_apply, restrict_apply]
              by_cases hN : Nθ ∈ E ⟨0, hd⟩
              · simp only [ite_eq_left hN, Space.smul_apply, Space.basisVec_apply, Pi.single_apply]
                rcases eq_or_ne m Nθ with rfl | h1
                · rw [ite_eq_left hN, ite_eq_left rfl, mul_one]
                · rw [ite_eq_right h1, mul_zero]
                  by_cases h2 : m ∈ E ⟨0, hd⟩
                  · rw [ite_eq_left h2]
                    have hm_ge : ceilInv θ ≤ (m : ℕ) :=
                      le_trans hmin_lt (Finset.min'_le _ m h2)
                    have hm_gt : ceilInv θ < (m : ℕ) :=
                      lt_of_le_of_ne hm_ge fun h ↦ h1 (Subtype.ext h.symm)
                    exact hx m hm_gt
                  · exact ite_eq_right h2
              · rw [ite_eq_right hN, Space.zero_apply]
                by_cases h2 : m ∈ E ⟨0, hd⟩
                · rw [ite_eq_left h2]
                  have hm_ge : ceilInv θ ≤ (m : ℕ) :=
                    le_trans hmin_lt (Finset.min'_le _ m h2)
                  have hm_ne : m ≠ Nθ := fun h ↦ hN (h ▸ h2)
                  exact hx m (lt_of_le_of_ne hm_ge fun h ↦ hm_ne (Subtype.ext h.symm))
                · exact ite_eq_right h2
            have hsum_single : ∑ i : Fin d, ‖restrictOp θ schreierOne (E i) x‖ =
                ‖restrictOp θ schreierOne (E ⟨0, hd⟩) x‖ := by
              rw [Finset.sum_eq_single ⟨0, hd⟩]
              · intro i _ hi; rw [hzero_gt0 i hi, norm_zero]
              · intro hnot; exact absurd (Finset.mem_univ _) hnot
            rw [hsum_single, h0_eq]
            split_ifs
            · rw [norm_smul, Space.norm_basisVec, mul_one]
              calc
                θ * ‖x Nθ‖ ≤ 1 * ‖x Nθ‖ :=
                    mul_le_mul_of_nonneg_right (le_trans hθhalf (by norm_num)) (norm_nonneg _)
                _ = ‖x Nθ‖ := one_mul _
                _ ≤ ⨆ i : ℕ+, ‖x i‖ := le_ciSup (f := fun i : ℕ+ ↦ ‖x i‖)
                    (⟨‖x‖, Set.forall_mem_range.mpr fun i ↦
                      Space.coord_norm_le_norm x i⟩) Nθ
            · rw [norm_zero, mul_zero]
              exact le_ciSup_of_le (⟨‖x‖, Set.forall_mem_range.mpr fun i ↦
                Space.coord_norm_le_norm x i⟩) 1 (norm_nonneg _)
        · rw [ciSup_neg hE, Real.sSup_empty]
          exact le_max_of_le_left (le_ciSup_of_le (⟨‖x‖, Set.forall_mem_range.mpr fun i ↦
            Space.coord_norm_le_norm x i⟩) 1 (norm_nonneg _))
      · push Not at hadm_ex
        have hE0 : ∀ E : Fin d → Finset ℕ+,
            (⨆ (_ : IsBlockAdmissible schreierOne E),
              θ * ∑ i : Fin d, ‖restrictOp θ schreierOne (E i) x‖) = 0 :=
          fun E ↦ by simp [hadm_ex E]
        simp_rw [hE0, ciSup_const]
        exact le_max_of_le_left (le_ciSup_of_le (⟨‖x‖, Set.forall_mem_range.mpr fun i ↦
          Space.coord_norm_le_norm x i⟩) 1 (norm_nonneg _))
    rcases le_max_iff.mp hle_max with h1 | h2
    · exact h1
    · have hsup_nonneg : 0 ≤ ⨆ i : ℕ+, ‖x i‖ :=
        le_ciSup_of_le (⟨‖x‖, Set.forall_mem_range.mpr fun i ↦
          Space.coord_norm_le_norm x i⟩) 1 (norm_nonneg _)
      dsimp only [c] at hc_lt h2
      nlinarith
  exact le_antisymm hupper hlower

/-- **Claim 2 (second part, Section 3)**: For $\theta \in (0, 1/2]$ and any linear isometry $U$
on $T[\theta, \mathcal{S}_1]$, there exist a permutation $\pi$ of
$\{1, \dots, \lceil \theta^{-1} \rceil\}$ and signs $\varepsilon_n \in \{-1, 1\}$ such that
$U e_n = \varepsilon_n e_{\pi(n)}$ for all $1 \le n \le \lceil \theta^{-1} \rceil$. -/
theorem schreierOne_isometry_initial_perm {θ : ℝ} [Fact (0 < θ)] (hθhalf : θ ≤ 1 / 2)
    {U : CTSpaceOne θ →L[ℝ] CTSpaceOne θ} (hU : Isometry U) :
    let _ : Fact (θ ≤ 1) := ⟨le_trans hθhalf (by norm_num)⟩
    ∃ (π : Equiv.Perm {i : ℕ+ // (i : ℕ) ≤ ceilInv θ})
      (ε : {i : ℕ+ // (i : ℕ) ≤ ceilInv θ} → ℝ),
      (∀ i, ε i = 1 ∨ ε i = -1) ∧
      ∀ i : {i : ℕ+ // (i : ℕ) ≤ ceilInv θ},
        U (basisVec θ schreierOne i.1) = ε i • basisVec θ schreierOne (π i).1 := by
  classical
  have hθ0 : 0 < θ := Fact.out
  have hθ1 : θ ≤ 1 := le_trans hθhalf (by norm_num)
  have hfact1 : Fact (θ ≤ 1) := ⟨hθ1⟩
  let Iθ := {i : ℕ+ // (i : ℕ) ≤ ceilInv θ}
  have hIθ_fin : Finite Iθ :=
    Finite.of_injective
      (fun x : Iθ ↦ (⟨(x.1 : ℕ), Nat.lt_succ_of_le x.2⟩ : Fin (ceilInv θ + 1)))
      fun _ _ h ↦ Subtype.ext (Subtype.ext (Fin.mk.inj h))
  have hsupp : ∀ i : Iθ, ∀ m : ℕ+, ceilInv θ < (m : ℕ) →
      (U (basisVec θ schreierOne i.1)) m = 0 := fun i m hm ↦
    schreierOne_isometry_preserves_initial_span hθhalf hU le_rfl i.2 hm
  have hex_coord : ∀ i : Iθ, ∃ k : Iθ, |(U (basisVec θ schreierOne i.1)) k.1| = 1 := by
    intro i
    have hnorm1 : ‖U (basisVec θ schreierOne i.1)‖ = 1 := by
      rw [isometry_norm_eq hU, Space.norm_basisVec]
    rw [norm_eq_iSup_of_supp_le_ceilInv hθhalf (hsupp i)] at hnorm1
    by_contra hnot
    push Not at hnot
    let g : Fin (ceilInv θ + 1) → ℝ := fun r ↦
      if hr : 0 < (r : ℕ) then ‖(U (basisVec θ schreierOne i.1)) ⟨r, hr⟩‖ else 0
    have hlt1 : ∀ m : ℕ+, ‖(U (basisVec θ schreierOne i.1)) m‖ ≤
        Finset.univ.sup' Finset.univ_nonempty g := by
      intro m
      by_cases hm : (m : ℕ) ≤ ceilInv θ
      · let r : Fin (ceilInv θ + 1) := ⟨m, Nat.lt_succ_of_le hm⟩
        have hgr : g r = ‖(U (basisVec θ schreierOne i.1)) m‖ := by
          dsimp [g, r]
          split_ifs with h
          · rfl
          · exact absurd m.pos h
        rw [← hgr]
        exact Finset.le_sup' g (Finset.mem_univ r)
      · rw [hsupp i m (not_le.mp hm), norm_zero]
        have hg0 : g ⟨0, Nat.succ_pos _⟩ = 0 := by simp [g]
        rw [← hg0]
        exact Finset.le_sup' g (Finset.mem_univ _)
    have hsup_lt : Finset.univ.sup' Finset.univ_nonempty g < 1 := by
      rw [Finset.sup'_lt_iff]
      intro r _
      dsimp only [g]
      split_ifs with hr
      · have hr_le : (r : ℕ) ≤ ceilInv θ := Nat.lt_succ_iff.mp r.2
        have hne1 := hnot ⟨⟨r, hr⟩, hr_le⟩
        have hle1 : |(U (basisVec θ schreierOne i.1)) ⟨r, hr⟩| ≤ 1 := by
          have := Space.coord_norm_le_norm (U (basisVec θ schreierOne i.1)) ⟨r, hr⟩
          rw [isometry_norm_eq hU, Space.norm_basisVec, Real.norm_eq_abs] at this
          exact this
        rw [Real.norm_eq_abs]
        exact lt_of_le_of_ne hle1 hne1
      · norm_num
    have hci_le : (⨆ m : ℕ+, ‖(U (basisVec θ schreierOne i.1)) m‖) ≤
        Finset.univ.sup' Finset.univ_nonempty g := ciSup_le hlt1
    linarith
  obtain ⟨f_raw, hf_abs⟩ :
      ∃ f : Iθ → Iθ, ∀ i : Iθ, |(U (basisVec θ schreierOne i.1)) (f i).1| = 1 :=
    ⟨fun i ↦ Classical.choose (hex_coord i), fun i ↦ Classical.choose_spec (hex_coord i)⟩
  have hf_off : ∀ i j : Iθ, i ≠ j → (U (basisVec θ schreierOne j.1)) (f_raw i).1 = 0 := by
    intro i j hij
    have hij_val : i.1 ≠ j.1 := fun h ↦ hij (Subtype.ext h)
    have ha : (U (basisVec θ schreierOne i.1)) (f_raw i).1 = 1 ∨
        (U (basisVec θ schreierOne i.1)) (f_raw i).1 = -1 :=
      (abs_eq zero_le_one).mp (hf_abs i)
    have hplus : |(U (basisVec θ schreierOne i.1)) (f_raw i).1 +
        (U (basisVec θ schreierOne j.1)) (f_raw i).1| ≤ 1 := by
      have hc := Space.coord_norm_le_norm
        (U (basisVec θ schreierOne i.1 + (1 : ℝ) • basisVec θ schreierOne j.1)) (f_raw i).1
      rw [isometry_norm_eq hU,
        norm_basisVec_add_sign_smul_eq_one hθhalf hij_val (Or.inl rfl),
        map_add, map_smul, Space.add_apply, one_smul, Real.norm_eq_abs] at hc
      exact hc
    have hminus : |(U (basisVec θ schreierOne i.1)) (f_raw i).1 -
        (U (basisVec θ schreierOne j.1)) (f_raw i).1| ≤ 1 := by
      have hc := Space.coord_norm_le_norm
        (U (basisVec θ schreierOne i.1 + (-1 : ℝ) • basisVec θ schreierOne j.1)) (f_raw i).1
      rw [isometry_norm_eq hU,
        norm_basisVec_add_sign_smul_eq_one hθhalf hij_val (Or.inr rfl),
        map_add, map_smul, Space.add_apply, neg_one_smul, Space.neg_apply,
        ← sub_eq_add_neg, Real.norm_eq_abs] at hc
      exact hc
    exact sign_zero_of_abs_add_pm_le_one ha hplus hminus
  have hf_inj : Function.Injective f_raw := by
    intro i j hfeq
    by_contra hij
    have h0 := hf_off i j hij
    rw [hfeq] at h0
    have h1 := hf_abs j
    rw [h0, abs_zero] at h1
    norm_num at h1
  obtain ⟨π, hπ_apply⟩ : ∃ π : Equiv.Perm Iθ, ∀ i : Iθ, π i = f_raw i :=
    ⟨Equiv.ofBijective f_raw (Finite.injective_iff_bijective.mp hf_inj), fun _ ↦ rfl⟩
  obtain ⟨ε, hε_def⟩ :
      ∃ ε : Iθ → ℝ, ∀ i : Iθ, ε i = (U (basisVec θ schreierOne i.1)) (π i).1 :=
    ⟨_, fun _ ↦ rfl⟩
  have hε_sign : ∀ i : Iθ, ε i = 1 ∨ ε i = -1 := by
    intro i
    rw [hε_def, hπ_apply]
    exact (abs_eq zero_le_one).mp (hf_abs i)
  refine ⟨π, ε, hε_sign, fun i ↦ Space.ext fun m ↦ ?_⟩
  rw [Space.smul_apply, Space.basisVec_apply, Pi.single_apply]
  by_cases hm : m = (π i).1
  · rw [hm, ite_eq_left rfl, mul_one, hε_def]
  · rw [ite_eq_right hm, mul_zero]
    by_cases hm_le : (m : ℕ) ≤ ceilInv θ
    · obtain ⟨j, hj⟩ := π.surjective ⟨m, hm_le⟩
      have hij : j ≠ i := fun h ↦ hm (by rw [← h, hj])
      have hjm : (f_raw j).1 = m := congrArg Subtype.val ((hπ_apply j).symm.trans hj)
      rw [← hjm]
      exact hf_off j i hij
    · exact hsupp i m (not_le.mp hm_le)

/-- **Claim 3 (Section 3)**: For $\theta \in (0, 1/2]$, any linear isometry $U$ on
$T[\theta, \mathcal{S}_1]$, and any $n > \lceil \theta^{-1} \rceil$, we have
$U e_n = \pm e_n$. -/
theorem schreierOne_isometry_tail_sign {θ : ℝ} [Fact (0 < θ)] (hθhalf : θ ≤ 1 / 2)
    {U : CTSpaceOne θ →L[ℝ] CTSpaceOne θ} (hU : Isometry U)
    {n : ℕ+} (hn : ceilInv θ < (n : ℕ)) :
    let _ : Fact (θ ≤ 1) := ⟨le_trans hθhalf (by norm_num)⟩
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ U (basisVec θ schreierOne n) = s • basisVec θ schreierOne n := by
  have hθ0 : 0 < θ := Fact.out
  have hθ1 : θ ≤ 1 := le_trans hθhalf (by norm_num)
  have hfact1 : Fact (θ ≤ 1) := ⟨hθ1⟩
  obtain ⟨π, ε_init, hε_init, hU_init⟩ := schreierOne_isometry_initial_perm hθhalf hU
  suffices hmain : ∀ n : ℕ+, ceilInv θ < (n : ℕ) →
      ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ U (basisVec θ schreierOne n) = s • basisVec θ schreierOne n from
    hmain n hn
  intro n
  exact PNat.strongInductionOn
    (p := fun n ↦ ceilInv θ < (n : ℕ) →
      ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ U (basisVec θ schreierOne n) = s • basisVec θ schreierOne n)
    n fun n ih hn ↦ by
    have h_gt_n : ∀ m : ℕ+, n < m → (U (basisVec θ schreierOne n)) m = 0 := fun m hm ↦
      schreierOne_isometry_preserves_initial_span hθhalf hU (le_of_lt hn) le_rfl hm
    have h_lt_n : ∀ k : ℕ+, k < n → (U (basisVec θ schreierOne n)) k = 0 := by
      intro k hk
      have hkn : k ≠ n := ne_of_lt hk
      by_cases hk_le : (k : ℕ) ≤ ceilInv θ
      · obtain ⟨j, hj⟩ := π.surjective ⟨k, hk_le⟩
        have hjk : (π j).1 = k := congrArg Subtype.val hj
        have hjn : j.1 ≠ n := fun h ↦ by
          have : (n : ℕ) ≤ ceilInv θ := h ▸ j.2
          omega
        have hplus : |ε_init j + (U (basisVec θ schreierOne n)) k| ≤ 1 := by
          have hc := Space.coord_norm_le_norm
            (U (basisVec θ schreierOne j.1 + (1 : ℝ) • basisVec θ schreierOne n)) k
          rw [isometry_norm_eq hU,
            norm_basisVec_add_sign_smul_eq_one hθhalf hjn (Or.inl rfl),
            map_add, map_smul, hU_init j, hjk, Space.add_apply, Space.smul_apply,
            Space.basisVec_apply, Pi.single_eq_same, mul_one, one_smul,
            Real.norm_eq_abs] at hc
          exact hc
        have hminus : |ε_init j - (U (basisVec θ schreierOne n)) k| ≤ 1 := by
          have hc := Space.coord_norm_le_norm
            (U (basisVec θ schreierOne j.1 + (-1 : ℝ) • basisVec θ schreierOne n)) k
          rw [isometry_norm_eq hU,
            norm_basisVec_add_sign_smul_eq_one hθhalf hjn (Or.inr rfl),
            map_add, map_smul, hU_init j, hjk, Space.add_apply, Space.smul_apply,
            Space.basisVec_apply, Pi.single_eq_same, mul_one, neg_one_smul, Space.neg_apply,
            ← sub_eq_add_neg, Real.norm_eq_abs] at hc
          exact hc
        exact sign_zero_of_abs_add_pm_le_one (hε_init j) hplus hminus
      · obtain ⟨sk, hsk_sign, hUk⟩ := ih k hk (not_le.mp hk_le)
        have hplus : |sk + (U (basisVec θ schreierOne n)) k| ≤ 1 := by
          have hc := Space.coord_norm_le_norm
            (U (basisVec θ schreierOne k + (1 : ℝ) • basisVec θ schreierOne n)) k
          rw [isometry_norm_eq hU,
            norm_basisVec_add_sign_smul_eq_one hθhalf hkn (Or.inl rfl),
            map_add, map_smul, hUk, Space.add_apply, Space.smul_apply,
            Space.basisVec_apply, Pi.single_eq_same, mul_one, one_smul,
            Real.norm_eq_abs] at hc
          exact hc
        have hminus : |sk - (U (basisVec θ schreierOne n)) k| ≤ 1 := by
          have hc := Space.coord_norm_le_norm
            (U (basisVec θ schreierOne k + (-1 : ℝ) • basisVec θ schreierOne n)) k
          rw [isometry_norm_eq hU,
            norm_basisVec_add_sign_smul_eq_one hθhalf hkn (Or.inr rfl),
            map_add, map_smul, hUk, Space.add_apply, Space.smul_apply,
            Space.basisVec_apply, Pi.single_eq_same, mul_one, neg_one_smul, Space.neg_apply,
            ← sub_eq_add_neg, Real.norm_eq_abs] at hc
          exact hc
        exact sign_zero_of_abs_add_pm_le_one hsk_sign hplus hminus
    let s : ℝ := (U (basisVec θ schreierOne n)) n
    have hU_eq : U (basisVec θ schreierOne n) = s • basisVec θ schreierOne n := by
      refine Space.ext fun m ↦ ?_
      rw [Space.smul_apply, Space.basisVec_apply, Pi.single_apply]
      rcases lt_trichotomy m n with hlt | rfl | hgt
      · rw [ite_eq_right (ne_of_lt hlt), mul_zero]
        exact h_lt_n m hlt
      · rw [ite_eq_left rfl, mul_one]
      · rw [ite_eq_right (ne_of_gt hgt), mul_zero]
        exact h_gt_n m hgt
    have hs_abs : |s| = 1 := by
      have h1 : ‖U (basisVec θ schreierOne n)‖ = 1 := by
        rw [isometry_norm_eq hU, Space.norm_basisVec]
      rw [hU_eq, norm_smul, Space.norm_basisVec, mul_one, Real.norm_eq_abs] at h1
      exact h1
    refine ⟨s, ?_, hU_eq⟩
    exact (abs_eq zero_le_one).mp hs_abs

/-- **Theorem A**: Let $\theta \in (0, 1/2]$. Every linear isometry
$U \colon T[\theta, \mathcal{S}_1] \to T[\theta, \mathcal{S}_1]$ is implemented on the canonical
unit vector basis $(e_i)_{i=1}^\infty$ by a permutation $\pi$ of
$\{1, 2, \dots, \lceil \theta^{-1} \rceil\}$ followed by a sign sequence
$\varepsilon_i \in \{-1, 1\}$ ($i \in \mathbb{N}_+$):
$$U e_i = \begin{cases} \varepsilon_i e_{\pi(i)}, & 1 \le i \le \lceil \theta^{-1} \rceil, \\
\varepsilon_i e_i, & i > \lceil \theta^{-1} \rceil. \end{cases}$$ -/
theorem theorem_A {θ : ℝ} [Fact (0 < θ)] (hθhalf : θ ≤ 1 / 2)
    (U : CTSpaceOne θ →L[ℝ] CTSpaceOne θ) (hU : Isometry U) :
    let _ : Fact (θ ≤ 1) := ⟨le_trans hθhalf (by norm_num)⟩
    ∃ (ε : ℕ+ → ℝ) (π : Equiv.Perm {i : ℕ+ // (i : ℕ) ≤ ceilInv θ}),
      (∀ i : ℕ+, ε i = 1 ∨ ε i = -1) ∧
      (∀ (i : ℕ+) (hi : (i : ℕ) ≤ ceilInv θ),
        U (basisVec θ schreierOne i) = ε i • basisVec θ schreierOne (π ⟨i, hi⟩).1) ∧
      (∀ (i : ℕ+), ceilInv θ < (i : ℕ) →
        U (basisVec θ schreierOne i) = ε i • basisVec θ schreierOne i) := by
  classical
  have hθ1 : θ ≤ 1 := le_trans hθhalf (by norm_num)
  have hfact1 : Fact (θ ≤ 1) := ⟨hθ1⟩
  obtain ⟨π, ε_init, hε_init, hU_init⟩ := schreierOne_isometry_initial_perm hθhalf hU
  have htail : ∀ (i : ℕ+), ceilInv θ < (i : ℕ) →
      ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ U (basisVec θ schreierOne i) = s • basisVec θ schreierOne i :=
    fun i hi ↦ schreierOne_isometry_tail_sign hθhalf hU hi
  let ε : ℕ+ → ℝ := fun i ↦
    if hi : (i : ℕ) ≤ ceilInv θ then ε_init ⟨i, hi⟩
    else Classical.choose (htail i (not_le.mp hi))
  refine ⟨ε, π, fun i ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · dsimp only [ε]
    split_ifs with hi
    · exact hε_init ⟨i, hi⟩
    · exact (Classical.choose_spec (htail i (not_le.mp hi))).1
  · dsimp only [ε]
    rw [dite_eq_left hi]
    exact hU_init ⟨i, hi⟩
  · dsimp only [ε]
    rw [dite_eq_right (not_le.mpr hi)]
    exact (Classical.choose_spec (htail i hi)).2

/-- Formulation of **Theorem A** for bundled linear isometries
`U : CTSpaceOne θ →ₗᵢ[ℝ] CTSpaceOne θ`. -/
theorem theorem_A_linearIsometry {θ : ℝ} [Fact (0 < θ)] (hθhalf : θ ≤ 1 / 2)
    (U : CTSpaceOne θ →ₗᵢ[ℝ] CTSpaceOne θ) :
    let _ : Fact (θ ≤ 1) := ⟨le_trans hθhalf (by norm_num)⟩
    ∃ (ε : ℕ+ → ℝ) (π : Equiv.Perm {i : ℕ+ // (i : ℕ) ≤ ceilInv θ}),
      (∀ i : ℕ+, ε i = 1 ∨ ε i = -1) ∧
      (∀ (i : ℕ+) (hi : (i : ℕ) ≤ ceilInv θ),
        U (basisVec θ schreierOne i) = ε i • basisVec θ schreierOne (π ⟨i, hi⟩).1) ∧
      (∀ (i : ℕ+), ceilInv θ < (i : ℕ) →
        U (basisVec θ schreierOne i) = ε i • basisVec θ schreierOne i) :=
  theorem_A hθhalf U.toContinuousLinearMap U.isometry

end Section3

/-! ### Remark 5: Non-sufficiency of Theorem A at $\theta = 10/21$ -/

section Remark5

/-- **Remark 5**: The converse of Theorem A does not hold in general.
At $\theta = 10 / 21$ (so $\theta^{-1} = 2.1$ and $\lceil \theta^{-1} \rceil = 3$),
the vectors $x = e_1 + e_4 + e_5$ and $y = e_3 + e_4 + e_5$ satisfy $\|x\| = 1$ and
$\|y\| = 30 / 21$, while the bounded linear operator $U$ swapping $e_1 \leftrightarrow e_3$ and
fixing all other basis vectors satisfies $U x = y$ and is not an isometry. -/
theorem remark_5_counterexample :
    let θ : ℝ := 10 / 21
    have : Fact (0 < θ) := ⟨by norm_num⟩
    have : Fact (θ ≤ 1) := ⟨by norm_num⟩
    ceilInv θ = 3 ∧
      ‖basisVec θ schreierOne 1 + basisVec θ schreierOne 4 + basisVec θ schreierOne 5‖ = 1 ∧
      ‖basisVec θ schreierOne 3 + basisVec θ schreierOne 4 + basisVec θ schreierOne 5‖ = 30 / 21 ∧
      ∃ (U : CTSpaceOne θ →L[ℝ] CTSpaceOne θ),
        U (basisVec θ schreierOne 1) = basisVec θ schreierOne 3 ∧
        U (basisVec θ schreierOne 2) = basisVec θ schreierOne 2 ∧
        U (basisVec θ schreierOne 3) = basisVec θ schreierOne 1 ∧
        (∀ i : ℕ+, 4 ≤ (i : ℕ) → U (basisVec θ schreierOne i) = basisVec θ schreierOne i) ∧
        U (basisVec θ schreierOne 1 + basisVec θ schreierOne 4 + basisVec θ schreierOne 5) =
          basisVec θ schreierOne 3 + basisVec θ schreierOne 4 + basisVec θ schreierOne 5 ∧
        ¬ Isometry U := by
  let θ : ℝ := 10 / 21
  have hθ_pos : 0 < θ := by norm_num
  have hθhalf : θ ≤ 1 / 2 := by norm_num
  have hθ0 : Fact (0 < θ) := ⟨hθ_pos⟩
  have hθ1 : Fact (θ ≤ 1) := ⟨by norm_num⟩
  have hceil : ceilInv θ = 3 := by
    rw [ceilInv_def, Nat.ceil_eq_iff (by norm_num)]
    norm_num [θ]
  let x : CTSpaceOne θ :=
    basisVec θ schreierOne 1 + basisVec θ schreierOne 4 + basisVec θ schreierOne 5
  let y : CTSpaceOne θ :=
    basisVec θ schreierOne 3 + basisVec θ schreierOne 4 + basisVec θ schreierOne 5
  have hx_apply : ∀ n : ℕ+, x n = if n ∈ ({1, 4, 5} : Finset ℕ+) then 1 else 0 := by
    intro n
    simp only [x, Space.add_apply, Space.basisVec_apply, Pi.single_apply, Finset.mem_insert,
      Finset.mem_singleton]
    rcases eq_or_ne n 1 with h1 | h1 <;> rcases eq_or_ne n 4 with h4 | h4 <;>
      rcases eq_or_ne n 5 with h5 | h5 <;> simp_all
  have hy_apply : ∀ n : ℕ+, y n = if n ∈ ({3, 4, 5} : Finset ℕ+) then 1 else 0 := by
    intro n
    simp only [y, Space.add_apply, Space.basisVec_apply, Pi.single_apply, Finset.mem_insert,
      Finset.mem_singleton]
    rcases eq_or_ne n 3 with h3 | h3 <;> rcases eq_or_ne n 4 with h4 | h4 <;>
      rcases eq_or_ne n 5 with h5 | h5 <;> simp_all
  have hx01 : ∀ n : ℕ+, x n = 0 ∨ x n = 1 := fun n ↦ by
    rw [hx_apply]; split_ifs <;> simp
  have hx_norm : ‖x‖ = 1 := by
    have hlow : 1 ≤ ‖x‖ := by
      have hc := Space.coord_norm_le_norm x 1
      rw [hx_apply 1, ite_eq_left (by simp), Real.norm_eq_abs, abs_one] at hc
      exact hc
    have hup : ‖x‖ ≤ 1 := by
      rw [Space.norm_eq_max_sup ℝ θ schreierOne x]
      refine max_le (ciSup_le fun n ↦ ?_) (ciSup_le fun d ↦ ?_)
      · rw [hx_apply]; split_ifs <;> simp
      · by_cases hadm_ex : ∃ E : Fin d → Finset ℕ+, IsBlockAdmissible schreierOne E
        · obtain ⟨E₀, _⟩ := hadm_ex
          have : Nonempty (Fin d → Finset ℕ+) := ⟨E₀⟩
          refine ciSup_le fun E ↦ ?_
          by_cases hadm : IsBlockAdmissible schreierOne E
          · rw [ciSup_pos hadm]
            rcases isBlockAdmissible_schreierOne_iff.mp hadm with ⟨hd, hne, hlow, hlt⟩
            by_cases hmin1 : ((E ⟨0, hd⟩).min' (hne ⟨0, hd⟩) : ℕ) = 1
            · have hd1 : d = 1 := by omega
              subst hd1
              simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
              let B0 : Finset ℕ+ := E 0 ∩ {1, 4, 5}
              have hres0 : restrictOp θ schreierOne (E 0) x =
                  restrictOp θ schreierOne B0 x := by
                ext m
                simp only [Space.restrictOp_apply, restrict_apply, B0, Finset.mem_inter,
                  hx_apply]
                by_cases hmE : m ∈ E 0 <;> by_cases hmS : m ∈ ({1, 4, 5} : Finset ℕ+) <;>
                  simp [hmE, hmS]
              rw [hres0]
              have hB0_card : B0.card ≤ 3 :=
                (Finset.card_le_card Finset.inter_subset_right).trans (by decide)
              by_cases hB0_2 : 2 ≤ B0.card
              · have h1_lt : (1 : Ordinal.{0}) < ω₁ :=
                  lt_trans Ordinal.one_lt_omega0 Ordinal.omega0_lt_omega_one
                let e := spaceEquivOfEq (θ := θ) (schreierFamily_one nestedFundamentalSeqSystem)
                let x' : Space ℝ θ (schreierFamily nestedFundamentalSeqSystem 1) := e.symm x
                have hx'01 : ∀ n : ℕ+, x' n = 0 ∨ x' n = 1 := fun n ↦ by
                  change e.symm x n = 0 ∨ e.symm x n = 1
                  have h1 := spaceEquivOfEq_apply
                    (schreierFamily_one nestedFundamentalSeqSystem) (e.symm x) n
                  rw [e.apply_symm_apply] at h1
                  rw [← h1]
                  exact hx01 n
                have hlem3 := theta_norm_restrict_le_of_zero_one hθhalf
                  isNestedFundamentalSeqSystem_nestedFundamentalSeqSystem
                  le_rfl h1_lt (x := x') hx'01 hB0_2 le_rfl
                have hrestrict_eq :
                    ‖Space.restrictOp ℝ θ (schreierFamily nestedFundamentalSeqSystem 1) B0 x'‖ =
                      ‖restrictOp θ schreierOne B0 x‖ := by
                  have h1 :
                      e (Space.restrictOp ℝ θ (schreierFamily nestedFundamentalSeqSystem 1) B0 x') =
                        restrictOp θ schreierOne B0 x := by
                    rw [spaceEquivOfEq_restrictOp]
                    congr 1
                    exact e.apply_symm_apply x
                  rw [← h1, e.norm_map]
                rw [hrestrict_eq] at hlem3
                have hcard_real : (B0.card : ℝ) ≤ 3 := by exact_mod_cast hB0_card
                norm_num [θ] at hlem3 ⊢
                linarith
              · have hB0_1 : B0.card ≤ 1 := by omega
                have hle1 : ‖restrictOp θ schreierOne B0 x‖ ≤ 1 := by
                  have hts : tsirelsonENorm θ schreierOne (restrict B0 (⇑x)) ≤ 1 := by
                    refine (tsirelsonENorm_le_tsum (by norm_num) _).trans ?_
                    rw [tsum_eq_sum (s := B0) fun m hm ↦ by simp [restrict_apply, hm]]
                    calc
                      ∑ m ∈ B0, ‖restrict B0 (⇑x) m‖ₑ
                        ≤ ∑ _m ∈ B0, (1 : ℝ≥0∞) := Finset.sum_le_sum fun m hm ↦ by
                            simp only [restrict_apply, hm, ↓reduceIte]
                            rcases hx01 m with h0 | h1
                            · simp [h0]
                            · simp [h1]
                      _ = (B0.card : ℝ≥0∞) := by simp
                      _ ≤ 1 := by exact_mod_cast hB0_1
                  have hto := ENNReal.toReal_mono ENNReal.one_ne_top hts
                  have hfun : restrict B0 (⇑x) = ⇑(restrictOp θ schreierOne B0 x) :=
                    funext fun m ↦ (Space.restrictOp_apply ℝ θ schreierOne B0 x m).symm
                  rw [hfun] at hto
                  simpa [Space.norm_def] using hto
                norm_num [θ] at hle1 ⊢
                linarith
            · have hmin2 : 2 ≤ ((E ⟨0, hd⟩).min' (hne ⟨0, hd⟩) : ℕ) := by omega
              let S45 : Finset ℕ+ := {4, 5}
              have hterm : ∀ r : Fin d,
                  ‖restrictOp θ schreierOne (E r) x‖ ≤ ((E r ∩ S45).card : ℝ) := by
                intro r
                have hts : tsirelsonENorm θ schreierOne (restrict (E r) (⇑x)) ≤
                    ((E r ∩ S45).card : ℝ≥0∞) := by
                  refine (tsirelsonENorm_le_tsum (by norm_num) _).trans ?_
                  rw [tsum_eq_sum (s := E r ∩ S45) fun m hm ↦ ?_]
                  · refine (Finset.sum_le_sum fun m _ ↦ ?_).trans
                      (le_of_eq (by rw [Finset.sum_const, nsmul_eq_mul, mul_one]))
                    simp only [restrict_apply, hx_apply]
                    split_ifs <;> simp
                  · by_cases hmE : m ∈ E r
                    · simp only [Finset.mem_inter, hmE, true_and, S45, Finset.mem_insert,
                        Finset.mem_singleton, not_or] at hm
                      rcases hm with ⟨hm4, hm5⟩
                      have hm1 : m ≠ 1 := by
                        intro h
                        subst h
                        have hge : ((E ⟨0, hd⟩).min' (hne ⟨0, hd⟩) : ℕ) ≤ 1 := by
                          rcases eq_or_ne r ⟨0, hd⟩ with hr0 | hr0
                          · rw [hr0] at hmE; exact Finset.min'_le _ 1 hmE
                          · have hr_pos : (⟨0, hd⟩ : Fin d) < r :=
                              Fin.mk_lt_mk.mpr (Nat.pos_of_ne_zero fun h ↦ hr0 (Fin.ext h))
                            have hlt0 := (finsetLt_iff.mp (hlt hr_pos))
                              ((E ⟨0, hd⟩).min' (hne ⟨0, hd⟩))
                              (Finset.min'_mem (E ⟨0, hd⟩) (hne ⟨0, hd⟩)) 1 hmE
                            have hlt0_nat : (((E ⟨0, hd⟩).min' (hne ⟨0, hd⟩) : ℕ)) < 1 := by
                              exact_mod_cast hlt0
                            omega
                        omega
                      simp [restrict_apply, hx_apply, hmE, hm1, hm4, hm5]
                    · simp [restrict_apply, hmE]
                have hto := ENNReal.toReal_mono (ENNReal.natCast_ne_top _) hts
                have hfun : restrict (E r) (⇑x) = ⇑(restrictOp θ schreierOne (E r) x) :=
                  funext fun m ↦ (Space.restrictOp_apply ℝ θ schreierOne (E r) x m).symm
                rw [hfun] at hto
                simpa [Space.norm_def] using hto
              have hsum_card : ∑ r : Fin d, ((E r ∩ S45).card : ℝ) ≤ 2 := by
                have hnat : ∑ r : Fin d, (E r ∩ S45).card ≤ 2 := by
                  calc
                    ∑ r : Fin d, (E r ∩ S45).card
                      = (Finset.univ.biUnion fun r : Fin d ↦ E r ∩ S45).card := by
                          symm
                          refine Finset.card_biUnion fun r _ s' _ hrs ↦ ?_
                          exact (hadm.disjoint hrs).mono Finset.inter_subset_left
                            Finset.inter_subset_left
                    _ ≤ S45.card := Finset.card_le_card
                          (Finset.biUnion_subset.mpr fun _ _ ↦ Finset.inter_subset_right)
                    _ = 2 := by decide
                exact_mod_cast hnat
              have hsum_le : ∑ r : Fin d, ‖restrictOp θ schreierOne (E r) x‖ ≤
                  ∑ r : Fin d, ((E r ∩ S45).card : ℝ) :=
                Finset.sum_le_sum fun r _ ↦ hterm r
              norm_num [θ] at hsum_le ⊢
              linarith
          · rw [ciSup_neg hadm, Real.sSup_empty]; norm_num
        · push Not at hadm_ex
          have hE0 : ∀ E : Fin d → Finset ℕ+,
              (⨆ (_ : IsBlockAdmissible schreierOne E),
                θ * ∑ i : Fin d, ‖restrictOp θ schreierOne (E i) x‖) = 0 :=
            fun E ↦ by simp [hadm_ex E]
          simp_rw [hE0, ciSup_const]; norm_num
    exact le_antisymm hup hlow
  have hy_norm : ‖y‖ = 30 / 21 := by
    let E3 : Fin 3 → Finset ℕ+ := ![{3}, {4}, {5}]
    have hE3_ne : ∀ r : Fin 3, (E3 r).Nonempty := fun r ↦ by
      fin_cases r <;> simp [E3]
    have hE3_low : 3 ≤ ((E3 ⟨0, by omega⟩).min' (hE3_ne ⟨0, by omega⟩) : ℕ) := by
      simp [E3]
    have hE3_lt : ∀ {r s : Fin 3}, r < s → FinsetLt (E3 r) (E3 s) := by
      intro r s hrs
      fin_cases r <;> fin_cases s <;> simp at hrs <;> simp [E3, finsetLt_iff]
    have hlow : 30 / 21 ≤ ‖y‖ := by
      have hres := norm_ge_theta_sum_restrict_schreierOne (by omega : 1 ≤ 3) hE3_ne hE3_low hE3_lt y
      have h0 : restrictOp θ schreierOne (E3 0) y = basisVec θ schreierOne 3 := by
        ext m
        simp only [E3, Matrix.cons_val_zero, Space.restrictOp_apply, restrict_apply,
          Finset.mem_singleton, hy_apply, Finset.mem_insert, Space.basisVec_apply, Pi.single_apply]
        by_cases hm3 : m = 3 <;> by_cases hm4 : m = 4 <;> by_cases hm5 : m = 5 <;>
          simp [hm3, hm4, hm5]
      have h1 : restrictOp θ schreierOne (E3 1) y = basisVec θ schreierOne 4 := by
        ext m
        simp only [E3, Matrix.cons_val_one, Matrix.cons_val_zero, Space.restrictOp_apply,
          restrict_apply, Finset.mem_singleton, hy_apply, Finset.mem_insert, Space.basisVec_apply,
          Pi.single_apply]
        by_cases hm3 : m = 3 <;> by_cases hm4 : m = 4 <;> by_cases hm5 : m = 5 <;>
          simp [hm3, hm4, hm5]
      have h2 : restrictOp θ schreierOne (E3 2) y = basisVec θ schreierOne 5 := by
        ext m
        simp only [E3, Matrix.cons_val_two, Space.restrictOp_apply, restrict_apply,
          Finset.mem_singleton, hy_apply, Finset.mem_insert, Space.basisVec_apply, Pi.single_apply]
        by_cases hm3 : m = 3 <;> by_cases hm4 : m = 4 <;> by_cases hm5 : m = 5 <;>
          simp [hm3, hm4, hm5]
      rw [Fin.sum_univ_three, h0, h1, h2, Space.norm_basisVec, Space.norm_basisVec,
        Space.norm_basisVec] at hres
      norm_num [θ] at hres ⊢
      linarith
    have hup : ‖y‖ ≤ 30 / 21 := by
      rw [Space.norm_eq_max_sup ℝ θ schreierOne y]
      refine max_le (ciSup_le fun n ↦ ?_) (ciSup_le fun d ↦ ?_)
      · rw [hy_apply]; split_ifs <;> norm_num
      · by_cases hadm_ex : ∃ E : Fin d → Finset ℕ+, IsBlockAdmissible schreierOne E
        · obtain ⟨E₀, _⟩ := hadm_ex
          have : Nonempty (Fin d → Finset ℕ+) := ⟨E₀⟩
          refine ciSup_le fun E ↦ ?_
          by_cases hadm : IsBlockAdmissible schreierOne E
          · rw [ciSup_pos hadm]
            let S345 : Finset ℕ+ := {3, 4, 5}
            have hterm : ∀ r : Fin d,
                ‖restrictOp θ schreierOne (E r) y‖ ≤ ((E r ∩ S345).card : ℝ) := by
              intro r
              have hts : tsirelsonENorm θ schreierOne (restrict (E r) (⇑y)) ≤
                  ((E r ∩ S345).card : ℝ≥0∞) := by
                refine (tsirelsonENorm_le_tsum (by norm_num) _).trans ?_
                rw [tsum_eq_sum (s := E r ∩ S345) fun m hm ↦ ?_]
                · refine (Finset.sum_le_sum fun m _ ↦ ?_).trans
                    (le_of_eq (by rw [Finset.sum_const, nsmul_eq_mul, mul_one]))
                  simp only [restrict_apply, hy_apply]
                  split_ifs <;> simp
                · simp only [Finset.mem_inter, S345, Finset.mem_insert,
                    Finset.mem_singleton, not_and_or, not_or] at hm
                  simp only [restrict_apply, hy_apply]
                  rcases hm with hmE | ⟨hm3, hm4, hm5⟩
                  · simp [hmE]
                  · simp [hm3, hm4, hm5]
              have hto := ENNReal.toReal_mono (ENNReal.natCast_ne_top _) hts
              have hfun : restrict (E r) (⇑y) = ⇑(restrictOp θ schreierOne (E r) y) :=
                funext fun m ↦ (Space.restrictOp_apply ℝ θ schreierOne (E r) y m).symm
              rw [hfun] at hto
              simpa [Space.norm_def] using hto
            have hsum_card : ∑ r : Fin d, ((E r ∩ S345).card : ℝ) ≤ 3 := by
              have hnat : ∑ r : Fin d, (E r ∩ S345).card ≤ 3 := by
                calc
                  ∑ r : Fin d, (E r ∩ S345).card
                    = (Finset.univ.biUnion fun r : Fin d ↦ E r ∩ S345).card := by
                        symm
                        refine Finset.card_biUnion fun r _ s' _ hrs ↦ ?_
                        exact (hadm.disjoint hrs).mono Finset.inter_subset_left
                          Finset.inter_subset_left
                  _ ≤ S345.card := Finset.card_le_card
                        (Finset.biUnion_subset.mpr fun _ _ ↦ Finset.inter_subset_right)
                  _ = 3 := by decide
              exact_mod_cast hnat
            have hsum_le : ∑ r : Fin d, ‖restrictOp θ schreierOne (E r) y‖ ≤
                ∑ r : Fin d, ((E r ∩ S345).card : ℝ) :=
              Finset.sum_le_sum fun r _ ↦ hterm r
            norm_num [θ] at hsum_le ⊢
            linarith
          · rw [ciSup_neg hadm, Real.sSup_empty]; norm_num
        · push Not at hadm_ex
          have hE0 : ∀ E : Fin d → Finset ℕ+,
              (⨆ (_ : IsBlockAdmissible schreierOne E),
                θ * ∑ i : Fin d, ‖restrictOp θ schreierOne (E i) y‖) = 0 :=
            fun E ↦ by simp [hadm_ex E]
          simp_rw [hE0, ciSup_const]; norm_num
    exact le_antisymm hup hlow
  let U : CTSpaceOne θ →L[ℝ] CTSpaceOne θ :=
    ContinuousLinearMap.id ℝ (CTSpaceOne θ) +
      (coordCLM θ schreierOne 3 - coordCLM θ schreierOne 1).smulRight
        (basisVec θ schreierOne 1) +
      (coordCLM θ schreierOne 1 - coordCLM θ schreierOne 3).smulRight
        (basisVec θ schreierOne 3)
  have hU_basis : ∀ i : ℕ+,
      U (basisVec θ schreierOne i) =
        if i = 1 then basisVec θ schreierOne 3
        else if i = 3 then basisVec θ schreierOne 1
        else basisVec θ schreierOne i := by
    intro i
    ext m
    simp only [U, add_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, sub_apply, Space.coordCLM_apply,
      Space.add_apply, Space.smul_apply]
    by_cases hi1 : i = 1
    · subst hi1
      simp only [↓reduceIte, Space.basisVec_apply, Pi.single_apply, PNat.ofNat_inj,
        Nat.reduceEqDiff, sub_zero, zero_sub, one_mul, neg_one_mul]
      by_cases hm1 : m = 1
      · subst hm1; norm_num
      · by_cases hm3 : m = 3
        · subst hm3; norm_num
        · simp only [hm1, hm3, ↓reduceIte]; norm_num
    · by_cases hi3 : i = 3
      · subst hi3
        simp only [↓reduceIte, Space.basisVec_apply, Pi.single_apply, PNat.ofNat_inj,
          Nat.reduceEqDiff, sub_zero, zero_sub, one_mul, neg_one_mul]
        by_cases hm1 : m = 1
        · subst hm1; norm_num
        · by_cases hm3 : m = 3
          · subst hm3; norm_num
          · simp only [hm1, hm3, ↓reduceIte]; norm_num
      · have h1i : (1 : ℕ+) ≠ i := Ne.symm hi1
        have h3i : (3 : ℕ+) ≠ i := Ne.symm hi3
        simp only [hi1, hi3, h1i, h3i, ↓reduceIte, Space.basisVec_apply, Pi.single_apply,
          sub_self, zero_mul, add_zero]
  refine ⟨hceil, hx_norm, hy_norm, U, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using hU_basis 1
  · simpa using hU_basis 2
  · simpa using hU_basis 3
  · intro i hi
    have hi1 : i ≠ 1 := fun h ↦ by rw [h] at hi; norm_num at hi
    have hi3 : i ≠ 3 := fun h ↦ by rw [h] at hi; norm_num at hi
    rw [hU_basis i, ite_eq_right hi1, ite_eq_right hi3]
  · rw [map_add, map_add, hU_basis 1, hU_basis 4, hU_basis 5]
    simp only [↓reduceIte, PNat.ofNat_inj, Nat.reduceEqDiff]
    rfl
  · intro hIso
    have h1 := isometry_norm_eq hIso x
    have hUxy : U x = y := by
      rw [map_add, map_add, hU_basis 1, hU_basis 4, hU_basis 5]
      simp only [↓reduceIte, PNat.ofNat_inj, Nat.reduceEqDiff]
      rfl
    rw [hUxy, hy_norm, hx_norm] at h1
    norm_num at h1

end Remark5

end Papers.arxiv_2209_00113

end
