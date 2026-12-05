module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph S. Alameda, Caroline Bang, Zachary
   Brennan, David P. Herzog, Jürgen Kritschgau, Elizabeth Sprangel, "Cutoff in the
   Bernoulli-Laplace model with $O(n)$ swaps", arXiv:2203.08647,
   https://arxiv.org/abs/2203.08647. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_08647.DiscreteNormalHyper
import Papers.arxiv_2203_08647.DiscreteNormalShift

/-!
# Shifted Hypergeometric Comparison and One-Step Total Variation Contraction

Formalizes Section 5.2 (, , lines 883–930) and the one-step
total-variation contraction (, line 753) of
`mixing_penultimate.tex` (`arXiv:2203.08647`):

* `blShiftedConv`, `blMatrix_eq_blShiftedConv`: representation of one-step Bernoulli–Laplace
  transition distributions as integer difference convolutions $x_0 + H_1 - H_0$ and
  total-variation subadditivity (`lines 895–901`).
* `discreteNormal_pair_tv_tendsto_zero` (`Lemma 5.5`, , ):
  total-variation convergence
  $\|\mu_{\eta + Z_1} - \mu_{Z_3}\|_{\mathrm{TV}} + \|\mu_{Z_0} - \mu_{Z_2}\|_{\mathrm{TV}} \to 0$.
* `blStep_tvDist_tendsto_zero`, `exists_blStep_tvDist_le`: one-step total
  variation bound $\|P_1(X_0, \cdot) - P_1(Y_0, \cdot)\|_{\mathrm{TV}} \to 0$ when
  $X_0, Y_0 = n/2 + O(\sqrt{n})$ and $X_0 - Y_0 = o(\sqrt{n})$.
-/

@[expose] public section
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology
open Filter Finset MeasureTheory ProbabilityTheory Real TauCeti.Probability
namespace Papers.arxiv_2203_08647
/-! ### 1. Shifted Difference Convolution and TV Decomposition -/

/-- Probability mass of $\eta + U_1 - U_0$ at $m \in \mathbb{Z}$ when $U_1 \sim P_1$ and
$U_0 \sim P_0$ are independent distributions supported on $S \subset \mathbb{Z}$. -/
def blShiftedConv (S : Finset ℤ) (P₁ P₀ : ℤ → ℝ) (η m : ℤ) : ℝ :=
  ∑ u ∈ S, P₁ u * P₀ (u + η - m)

/-- Unfolding formula for `blShiftedConv`. -/
theorem blShiftedConv_def (S : Finset ℤ) (P₁ P₀ : ℤ → ℝ) (η m : ℤ) :
    blShiftedConv S P₁ P₀ η m = ∑ u ∈ S, P₁ u * P₀ (u + η - m) := rfl

/-- Integer-indexed probability mass function of $\mathrm{Hyper}(n, l, k)$ supported on
$\{0, \dots, k\} \subset \mathbb{Z}$. -/
noncomputable def hgIntPMF (n l k : ℕ) (j : ℤ) : ℝ :=
  if 0 ≤ j ∧ j ≤ k then (hypergeometricWeight n l k j.toNat).toReal else 0
/-- Unfolding formula for `hgIntPMF`. -/
theorem hgIntPMF_def (n l k : ℕ) (j : ℤ) :
    hgIntPMF n l k j =
      if 0 ≤ j ∧ j ≤ k then (hypergeometricWeight n l k j.toNat).toReal else 0 := rfl
private lemma hgIntPMF_nonneg (n l k : ℕ) (j : ℤ) : 0 ≤ hgIntPMF n l k j := by
  rw [hgIntPMF_def]; split_ifs; exacts [ENNReal.toReal_nonneg, le_rfl]
private lemma hgIntPMF_eq_zero_of_notMem {n l k : ℕ} {j : ℤ} (hj : j ∉ Finset.Icc (0 : ℤ) k) :
    hgIntPMF n l k j = 0 := by
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hj; rw [hgIntPMF_def]; split_ifs with h
  · omega
  · rfl
private lemma image_range_natCast_Icc (k : ℕ) :
    (Finset.range (k + 1)).image (fun i : ℕ ↦ (i : ℤ)) = Finset.Icc (0 : ℤ) k := by
  ext z; simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Icc]
  exact ⟨by rintro ⟨i, hi, rfl⟩; omega,
    by rintro ⟨hz0, hzk⟩; obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le hz0; exact ⟨i, by omega, rfl⟩⟩
private lemma sum_hgIntPMF_eq_one {n l k : ℕ} (hl : l ≤ n) (hk : k ≤ n) :
    ∑ j ∈ Finset.Icc (0 : ℤ) k, hgIntPMF n l k j = 1 := by
  have h1 : ∑ j ∈ Finset.Icc (0 : ℤ) k, hgIntPMF n l k j =
      ∑ i ∈ Finset.range (k + 1), (hypergeometricWeight n l k i).toReal := by
    rw [← image_range_natCast_Icc, Finset.sum_image (fun a _ b _ h ↦ Int.ofNat_inj.mp h)]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hik : (i : ℤ) ≤ k := by exact_mod_cast Finset.mem_range_succ_iff.mp hi
    rw [hgIntPMF_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨Nat.cast_nonneg i, hik⟩ h,
      Int.toNat_natCast]
  rw [h1]
  have h := congrArg ENNReal.toReal (sum_hypergeometricWeight hl hk)
  rwa [ENNReal.toReal_sum (fun i _ ↦ hypergeometricWeight_ne_top n l k i hk),
    ENNReal.toReal_one] at h
/-- For $k \le n$, `blMatrix n k x y` equals the difference convolution of
$\mathrm{Hyper}(n, n - x, k)$ and $\mathrm{Hyper}(n, x, k)$ shifted by $x$. -/
theorem blMatrix_eq_blShiftedConv {n k : ℕ} (hk : k ≤ n) (x y : Fin (n + 1)) :
    blMatrix n k x y = blShiftedConv (Finset.Icc (0 : ℤ) k)
      (hgIntPMF n (n - x) k) (hgIntPMF n x k) (x : ℤ) (y : ℤ) := by
  rw [blMatrix_apply, blStepProb_of_le hk, blShiftedConv_def, ← image_range_natCast_Icc,
    Finset.sum_image (fun a _ b _ h ↦ Int.ofNat_inj.mp h), Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : (j : ℤ) ≤ k := by exact_mod_cast Finset.mem_range_succ_iff.mp hj
  rw [hgIntPMF_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨Nat.cast_nonneg j, hjk⟩ h,
    Int.toNat_natCast]
  dsimp only [hgIntPMF]
  by_cases hcond : (0 : ℤ) ≤ (j : ℤ) + (x : ℤ) - (y : ℤ) ∧
      (j : ℤ) + (x : ℤ) - (y : ℤ) ≤ k
  · obtain ⟨i₀, hi₀⟩ := Int.eq_ofNat_of_zero_le hcond.1
    have hi₀_le : i₀ ≤ k := by omega
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h, Finset.sum_eq_single i₀]
    · have heq : (x : ℕ) + j = (y : ℕ) + i₀ := by omega
      rw [ite_eq_left_iff.mpr fun h ↦ absurd heq h, mul_comm]; congr 1
      have htoNat : ((j : ℤ) + (x : ℤ) - (y : ℤ)).toNat = i₀ := by omega
      rw [htoNat]
    · intro i _ hine; rw [ite_eq_right_iff.mpr (by omega)]
    · intro hmem; exact absurd (Finset.mem_range_succ_iff.mpr hi₀_le) hmem
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcond), mul_zero, Finset.sum_eq_zero]
    intro i hi; have hik : i ≤ k := Finset.mem_range_succ_iff.mp hi
    rw [ite_eq_right_iff.mpr (by omega)]

private lemma sum_translate_eq {S M : Finset ℤ} {f : ℤ → ℝ} (c : ℤ)
    (hf_supp : ∀ v, v ∉ S → f v = 0) (hM : ∀ v ∈ S, c - v ∈ M) :
    ∑ m ∈ M, f (c - m) = ∑ v ∈ S, f v := by
  rw [← Finset.sum_subset (Finset.filter_subset (fun m ↦ c - m ∈ S) M)
    (fun m _ hm ↦ hf_supp _ (fun hmem ↦ hm (Finset.mem_filter.mpr ⟨‹_›, hmem⟩)))]
  exact Finset.sum_bij (fun m _ ↦ c - m)
    (fun m hm ↦ (Finset.mem_filter.mp hm).2)
    (fun _ _ _ _ h ↦ by omega)
    (fun v hv ↦ ⟨c - v, Finset.mem_filter.mpr ⟨hM v hv, by simpa using hv⟩, by omega⟩)
    (fun _ _ ↦ rfl)

private lemma tvDist_blShiftedConv_le {S M : Finset ℤ} {P₁ P₀ Q₁ Q₀ : ℤ → ℝ} {η : ℤ}
    (hP₀_supp : ∀ v, v ∉ S → P₀ v = 0) (hQ₀_supp : ∀ v, v ∉ S → Q₀ v = 0)
    (hP₀_nn : ∀ v ∈ S, 0 ≤ P₀ v) (hP₀_sum : ∑ v ∈ S, P₀ v = 1)
    (hQ₁_nn : ∀ u ∈ S, 0 ≤ Q₁ u) (hQ₁_sum : ∑ u ∈ S, Q₁ u = 1)
    (hM : ∀ u ∈ S, ∀ v ∈ S, u + η - v ∈ M) :
    (1 / 2 : ℝ) * ∑ m ∈ M, |blShiftedConv S P₁ P₀ η m - blShiftedConv S Q₁ Q₀ η m| ≤
      (1 / 2 : ℝ) * ∑ u ∈ S, |P₁ u - Q₁ u| + (1 / 2 : ℝ) * ∑ v ∈ S, |P₀ v - Q₀ v| := by
  have hterm (m : ℤ) :
      |blShiftedConv S P₁ P₀ η m - blShiftedConv S Q₁ Q₀ η m| ≤
        (∑ u ∈ S, |P₁ u - Q₁ u| * P₀ (u + η - m)) +
          ∑ u ∈ S, Q₁ u * |P₀ (u + η - m) - Q₀ (u + η - m)| := by
    rw [blShiftedConv_def, blShiftedConv_def, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_; rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun u hu ↦ ?_
    have hsplit : P₁ u * P₀ (u + η - m) - Q₁ u * Q₀ (u + η - m) =
        (P₁ u - Q₁ u) * P₀ (u + η - m) + Q₁ u * (P₀ (u + η - m) - Q₀ (u + η - m)) := by ring
    have hP₀_m : 0 ≤ P₀ (u + η - m) := by
      by_cases hm : u + η - m ∈ S <;> [exact hP₀_nn _ hm; rw [hP₀_supp _ hm]]
    rw [hsplit]; refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg hP₀_m]
    · rw [abs_mul, abs_of_nonneg (hQ₁_nn u hu)]
  have hsum1 : ∑ m ∈ M, ∑ u ∈ S, |P₁ u - Q₁ u| * P₀ (u + η - m) = ∑ u ∈ S, |P₁ u - Q₁ u| := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [← Finset.mul_sum, sum_translate_eq (u + η) hP₀_supp (hM u hu), hP₀_sum, mul_one]
  have hsum2 : ∑ m ∈ M, ∑ u ∈ S, Q₁ u * |P₀ (u + η - m) - Q₀ (u + η - m)| =
      ∑ v ∈ S, |P₀ v - Q₀ v| := by
    rw [Finset.sum_comm]
    have hsupp : ∀ v, v ∉ S → |P₀ v - Q₀ v| = 0 := fun v hv ↦ by
      rw [hP₀_supp v hv, hQ₀_supp v hv, sub_zero, abs_zero]
    have hinner : ∀ u ∈ S, ∑ m ∈ M, Q₁ u * |P₀ (u + η - m) - Q₀ (u + η - m)| =
        Q₁ u * ∑ v ∈ S, |P₀ v - Q₀ v| := fun u hu ↦ by
      rw [← Finset.mul_sum, sum_translate_eq (u + η) hsupp (hM u hu)]
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul, hQ₁_sum, one_mul]
  have htot := (Finset.sum_le_sum fun m _ ↦ hterm m).trans_eq
    (Finset.sum_add_distrib.trans (by rw [hsum1, hsum2]))
  linarith

private lemma tvDist_blShiftedConv_shift_le {S M : Finset ℤ} {Q₁ Q₀ R₁ R₀ : ℤ → ℝ} {η₁ η₂ : ℤ}
    (hQ₁_supp : ∀ u, u ∉ S → Q₁ u = 0) (hR₁_supp : ∀ w, w ∉ S → R₁ w = 0)
    (hQ₀_supp : ∀ v, v ∉ S → Q₀ v = 0) (hR₀_supp : ∀ v, v ∉ S → R₀ v = 0)
    (hQ₀_nn : ∀ v ∈ S, 0 ≤ Q₀ v) (hQ₀_sum : ∑ v ∈ S, Q₀ v = 1)
    (hR₁_nn : ∀ w ∈ S, 0 ≤ R₁ w) (hR₁_sum : ∑ w ∈ S, R₁ w = 1)
    (hM₁ : ∀ u ∈ S, ∀ v ∈ S, u + η₁ - v ∈ M)
    (hM₂ : ∀ w ∈ S, ∀ v ∈ S, w + η₂ - v ∈ M) :
    (1 / 2 : ℝ) * ∑ m ∈ M, |blShiftedConv S Q₁ Q₀ η₁ m - blShiftedConv S R₁ R₀ η₂ m| ≤
      (1 / 2 : ℝ) * ∑ w ∈ S ∪ S.image (· + (η₁ - η₂)), |Q₁ (w - (η₁ - η₂)) - R₁ w| +
      (1 / 2 : ℝ) * ∑ v ∈ S, |Q₀ v - R₀ v| := by
  set Δ : ℤ := η₁ - η₂
  set T : Finset ℤ := S ∪ S.image (· + Δ)
  have hshift (m : ℤ) :
      blShiftedConv S Q₁ Q₀ η₁ m = ∑ w ∈ T, Q₁ (w - Δ) * Q₀ (w + η₂ - m) := by
    rw [blShiftedConv_def, ← Finset.sum_subset Finset.subset_union_right (fun w _ hw ↦ by
      have hnot : w - Δ ∉ S := fun hmem ↦
        hw (Finset.mem_image.mpr ⟨w - Δ, hmem, by dsimp [Δ]; omega⟩)
      rw [hQ₁_supp _ hnot, zero_mul])]
    exact Finset.sum_bij (fun u _ ↦ u + Δ)
      (fun u hu ↦ Finset.mem_image.mpr ⟨u, hu, rfl⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun w hw ↦ by
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
        exact ⟨u, hu, rfl⟩)
      (fun u _ ↦ by
        have h1 : u + Δ - Δ = u := by omega
        have h2 : u + Δ + η₂ - m = u + η₁ - m := by dsimp [Δ]; omega
        rw [h1, h2])
  have hR₁_ext (m : ℤ) :
      blShiftedConv S R₁ R₀ η₂ m = ∑ w ∈ T, R₁ w * R₀ (w + η₂ - m) := by
    rw [blShiftedConv_def, ← Finset.sum_subset Finset.subset_union_left (fun w _ hw ↦ by
      rw [hR₁_supp w hw, zero_mul])]
  have hterm (m : ℤ) :
      |blShiftedConv S Q₁ Q₀ η₁ m - blShiftedConv S R₁ R₀ η₂ m| ≤
        (∑ w ∈ T, |Q₁ (w - Δ) - R₁ w| * Q₀ (w + η₂ - m)) +
          ∑ w ∈ S, R₁ w * |Q₀ (w + η₂ - m) - R₀ (w + η₂ - m)| := by
    rw [hshift m, hR₁_ext m, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hsplit_sum :
        ∑ w ∈ T, |Q₁ (w - Δ) * Q₀ (w + η₂ - m) - R₁ w * R₀ (w + η₂ - m)| ≤
          (∑ w ∈ T, |Q₁ (w - Δ) - R₁ w| * Q₀ (w + η₂ - m)) +
            ∑ w ∈ T, R₁ w * |Q₀ (w + η₂ - m) - R₀ (w + η₂ - m)| := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun w _ ↦ ?_
      have hsp : Q₁ (w - Δ) * Q₀ (w + η₂ - m) - R₁ w * R₀ (w + η₂ - m) =
          (Q₁ (w - Δ) - R₁ w) * Q₀ (w + η₂ - m) +
            R₁ w * (Q₀ (w + η₂ - m) - R₀ (w + η₂ - m)) := by ring
      have hQ₀_m : 0 ≤ Q₀ (w + η₂ - m) := by
        by_cases hm : w + η₂ - m ∈ S
        · exact hQ₀_nn _ hm
        · rw [hQ₀_supp _ hm]
      have hR₁_w : 0 ≤ R₁ w := by
        by_cases hw : w ∈ S
        · exact hR₁_nn w hw
        · rw [hR₁_supp w hw]
      rw [hsp]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_nonneg hQ₀_m]
      · rw [abs_mul, abs_of_nonneg hR₁_w]
    have hsub_R : ∑ w ∈ T, R₁ w * |Q₀ (w + η₂ - m) - R₀ (w + η₂ - m)| =
        ∑ w ∈ S, R₁ w * |Q₀ (w + η₂ - m) - R₀ (w + η₂ - m)| :=
      (Finset.sum_subset Finset.subset_union_left (fun w _ hw ↦ by
        rw [hR₁_supp w hw, zero_mul])).symm
    exact hsplit_sum.trans_eq (by rw [hsub_R])
  have hsum1 : ∑ m ∈ M, ∑ w ∈ T, |Q₁ (w - Δ) - R₁ w| * Q₀ (w + η₂ - m) =
      ∑ w ∈ T, |Q₁ (w - Δ) - R₁ w| := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun w hw ↦ ?_
    by_cases hwΔ : w - Δ ∈ S
    · rw [← Finset.mul_sum]
      have hM_w : ∀ v ∈ S, w + η₂ - v ∈ M := fun v hv ↦ by
        have heq : w + η₂ - v = (w - Δ) + η₁ - v := by dsimp [Δ]; omega
        rw [heq]; exact hM₁ (w - Δ) hwΔ v hv
      rw [sum_translate_eq (w + η₂) hQ₀_supp hM_w, hQ₀_sum, mul_one]
    · rw [hQ₁_supp (w - Δ) hwΔ, zero_sub, abs_neg]
      by_cases hwS : w ∈ S
      · rw [← Finset.mul_sum, sum_translate_eq (w + η₂) hQ₀_supp (hM₂ w hwS), hQ₀_sum, mul_one]
      · rw [hR₁_supp w hwS, abs_zero, Finset.sum_eq_zero fun _ _ ↦ zero_mul _]
  have hsum2 : ∑ m ∈ M, ∑ w ∈ S, R₁ w * |Q₀ (w + η₂ - m) - R₀ (w + η₂ - m)| =
      ∑ v ∈ S, |Q₀ v - R₀ v| := by
    rw [Finset.sum_comm]
    have hsupp : ∀ v, v ∉ S → |Q₀ v - R₀ v| = 0 := fun v hv ↦ by
      rw [hQ₀_supp v hv, hR₀_supp v hv, sub_zero, abs_zero]
    have hinner : ∀ w ∈ S, ∑ m ∈ M, R₁ w * |Q₀ (w + η₂ - m) - R₀ (w + η₂ - m)| =
        R₁ w * ∑ v ∈ S, |Q₀ v - R₀ v| := fun w hw ↦ by
      rw [← Finset.mul_sum, sum_translate_eq (w + η₂) hsupp (hM₂ w hw)]
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul, hR₁_sum, one_mul]
  have htot := (Finset.sum_le_sum fun m _ ↦ hterm m).trans_eq
    (Finset.sum_add_distrib.trans (by rw [hsum1, hsum2]))
  linarith

/-! ### 2. Shifted Discrete Normal Pair Bound (`Lemma 5.5`) -/

/-- For $X_0, Y_0 = n/2 + O(\sqrt{n})$ with $\eta_n = X_0 - Y_0 = o(\sqrt{n})$, the shifted
discrete normal total variation sum
$\|\mu_{\eta_n + Z_1} - \mu_{Z_3}\|_{\mathrm{TV}} + \|\mu_{Z_0} - \mu_{Z_2}\|_{\mathrm{TV}}$
tends to $0$ as $n \to \infty$. -/
theorem discreteNormal_pair_tv_tendsto_zero {k X₀ Y₀ : ℕ → ℕ} {lam C : ℝ}
    (hk : BLSwapAssump k lam)
    (hX_le : ∀ᶠ n : ℕ in atTop, X₀ n ≤ n)
    (hY_le : ∀ᶠ n : ℕ in atTop, Y₀ n ≤ n)
    (hX : ∀ᶠ n : ℕ in atTop, |(X₀ n : ℝ) - (n : ℝ) / 2| ≤ C * Real.sqrt n)
    (hY : ∀ᶠ n : ℕ in atTop, |(Y₀ n : ℝ) - (n : ℝ) / 2| ≤ C * Real.sqrt n)
    (hXY : Tendsto (fun n : ℕ ↦ |(X₀ n : ℝ) - (Y₀ n : ℝ)| / Real.sqrt n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦
      let S := Finset.Icc (0 : ℤ) (k n); let η : ℤ := (X₀ n : ℤ) - (Y₀ n : ℤ)
      (1 / 2 : ℝ) * ∑ j ∈ S ∪ S.image (· + η),
        |discreteNormalPMF ((k n : ℝ) * (((n - X₀ n : ℕ) : ℝ) / n))
            (blSigma n (k n) (n - X₀ n)) S (j - η) -
          discreteNormalPMF ((k n : ℝ) * (((n - Y₀ n : ℕ) : ℝ) / n))
            (blSigma n (k n) (n - Y₀ n)) S j| +
      (1 / 2 : ℝ) * ∑ j ∈ S,
        |discreteNormalPMF ((k n : ℝ) * ((X₀ n : ℝ) / n)) (blSigma n (k n) (X₀ n)) S j -
          discreteNormalPMF ((k n : ℝ) * ((Y₀ n : ℝ) / n)) (blSigma n (k n) (Y₀ n)) S j|)
      atTop (𝓝 0) := by
  have hX_comp : ∀ᶠ n : ℕ in atTop, |(((n - X₀ n : ℕ) : ℝ)) - (n : ℝ) / 2| ≤ C * Real.sqrt n := by
    filter_upwards [hX_le, hX] with n hxle hx
    rw [Nat.cast_sub hxle]
    have h1 : (n : ℝ) - (X₀ n : ℝ) - (n : ℝ) / 2 = -((X₀ n : ℝ) - (n : ℝ) / 2) := by ring
    rw [h1, abs_neg]; exact hx
  have hY_comp : ∀ᶠ n : ℕ in atTop, |(((n - Y₀ n : ℕ) : ℝ)) - (n : ℝ) / 2| ≤ C * Real.sqrt n := by
    filter_upwards [hY_le, hY] with n hyle hy
    rw [Nat.cast_sub hyle]
    have h1 : (n : ℝ) - (Y₀ n : ℝ) - (n : ℝ) / 2 = -((Y₀ n : ℝ) - (n : ℝ) / 2) := by ring
    rw [h1, abs_neg]; exact hy
  have hXY_comp : Tendsto (fun n : ℕ ↦
      |(((n - X₀ n : ℕ) : ℝ)) - (((n - Y₀ n : ℕ) : ℝ))| / Real.sqrt n) atTop (𝓝 0) := by
    refine hXY.congr' ?_
    filter_upwards [hX_le, hY_le] with n hxle hyle
    rw [Nat.cast_sub hxle, Nat.cast_sub hyle]
    have h1 : ((n : ℝ) - (X₀ n : ℝ)) - ((n : ℝ) - (Y₀ n : ℝ)) = -((X₀ n : ℝ) - (Y₀ n : ℝ)) := by
      ring
    rw [h1, abs_neg]
  have hη : Tendsto (fun n : ℕ ↦ |(((X₀ n : ℤ) - (Y₀ n : ℤ) : ℤ) : ℝ)| / Real.sqrt n)
      atTop (𝓝 0) := by
    refine hXY.congr fun n ↦ ?_; push_cast; rfl
  have h1 := discreteNormal_shift_tv_tendsto_zero hk hX_comp hY_comp hXY_comp hη
  have h0 := discreteNormal_shift_tv_tendsto_zero hk hX hY hXY (η := fun _ ↦ 0) (by simp)
  have h0' : Tendsto (fun n : ℕ ↦
      (1 / 2 : ℝ) * ∑ j ∈ Finset.Icc (0 : ℤ) (k n),
        |discreteNormalPMF ((k n : ℝ) * ((X₀ n : ℝ) / n)) (blSigma n (k n) (X₀ n))
            (Finset.Icc (0 : ℤ) (k n)) j -
          discreteNormalPMF ((k n : ℝ) * ((Y₀ n : ℝ) / n)) (blSigma n (k n) (Y₀ n))
            (Finset.Icc (0 : ℤ) (k n)) j|) atTop (𝓝 0) := by
    refine h0.congr fun n ↦ ?_; dsimp only; simp [Finset.image_id']
  simpa only [add_zero] using h1.add h0'

/-! ### 3. One-Step Total Variation Contraction -/

/-- One-step total variation contraction: if $X_0(n), Y_0(n) = n/2 + O(\sqrt{n})$ and
$X_0(n) - Y_0(n) = o(\sqrt{n})$, then
$\|P_1(X_0(n), \cdot) - P_1(Y_0(n), \cdot)\|_{\mathrm{TV}} \to 0$. -/
theorem blStep_tvDist_tendsto_zero {k X₀ Y₀ : ℕ → ℕ} {lam C : ℝ}
    (hk : BLSwapAssump k lam)
    (hX_le : ∀ n : ℕ, X₀ n ≤ n) (hY_le : ∀ n : ℕ, Y₀ n ≤ n)
    (hX : ∀ᶠ n : ℕ in atTop, |(X₀ n : ℝ) - (n : ℝ) / 2| ≤ C * Real.sqrt n)
    (hY : ∀ᶠ n : ℕ in atTop, |(Y₀ n : ℝ) - (n : ℝ) / 2| ≤ C * Real.sqrt n)
    (hXY : Tendsto (fun n : ℕ ↦ |(X₀ n : ℝ) - (Y₀ n : ℝ)| / Real.sqrt n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦
      tvDistVec ((blMatrix n (k n)) ⟨X₀ n, Nat.lt_succ_of_le (hX_le n)⟩)
        ((blMatrix n (k n)) ⟨Y₀ n, Nat.lt_succ_of_le (hY_le n)⟩)) atTop (𝓝 0) := by
  have hX_comp : ∀ᶠ n : ℕ in atTop, |(((n - X₀ n : ℕ) : ℝ)) - (n : ℝ) / 2| ≤ C * Real.sqrt n := by
    filter_upwards [hX] with n hx
    rw [Nat.cast_sub (hX_le n),
      show (n : ℝ) - (X₀ n : ℝ) - (n : ℝ) / 2 = -((X₀ n : ℝ) - (n : ℝ) / 2) by ring, abs_neg]
    exact hx
  have hY_comp : ∀ᶠ n : ℕ in atTop, |(((n - Y₀ n : ℕ) : ℝ)) - (n : ℝ) / 2| ≤ C * Real.sqrt n := by
    filter_upwards [hY] with n hy
    rw [Nat.cast_sub (hY_le n),
      show (n : ℝ) - (Y₀ n : ℝ) - (n : ℝ) / 2 = -((Y₀ n : ℝ) - (n : ℝ) / 2) by ring, abs_neg]
    exact hy
  obtain ⟨C₀, _, N₀, hN₀⟩ := hypergeometric_tv_discreteNormal_le hk hX
  obtain ⟨C₁, _, N₁, hN₁⟩ := hypergeometric_tv_discreteNormal_le hk hX_comp
  obtain ⟨C₂, _, N₂, hN₂⟩ := hypergeometric_tv_discreteNormal_le hk hY
  obtain ⟨C₃, _, N₃, hN₃⟩ := hypergeometric_tv_discreteNormal_le hk hY_comp
  obtain ⟨c₀, _, hev_p⟩ := discreteNormal_params_eventual hk hX
  obtain ⟨c₁, _, hev_pc⟩ := discreteNormal_params_eventual hk hX_comp
  obtain ⟨c₂, _, hev_q⟩ := discreteNormal_params_eventual hk hY
  obtain ⟨c₃, _, hev_qc⟩ := discreteNormal_params_eventual hk hY_comp
  have h_hyper_lim : Tendsto (fun n : ℕ ↦ (C₀ + C₁ + C₂ + C₃) / Real.sqrt n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have h_tot_lim := h_hyper_lim.add (discreteNormal_pair_tv_tendsto_zero hk
    (Eventually.of_forall hX_le) (Eventually.of_forall hY_le) hX hY hXY)
  rw [add_zero] at h_tot_lim
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (tendsto_zero_iff_norm_tendsto_zero.mp h_tot_lim))
  filter_upwards [hev_p, hev_pc, hev_q, hev_qc,
    eventually_ge_atTop (max (max N₀ N₁) (max N₂ N₃))] with n hp hpc hq hqc hN
  obtain ⟨_, _, hkn, _, _, _, _, _, _, hsig0, _, _, _⟩ := hp
  obtain ⟨_, _, _, _, _, _, _, _, _, hsig1, _, _, _⟩ := hpc
  obtain ⟨_, _, _, _, _, _, _, _, _, hsig2, _, _, _⟩ := hq
  obtain ⟨_, _, _, _, _, _, _, _, _, hsig3, _, _, _⟩ := hqc
  let x₀ : Fin (n + 1) := ⟨X₀ n, Nat.lt_succ_of_le (hX_le n)⟩
  let y₀ : Fin (n + 1) := ⟨Y₀ n, Nat.lt_succ_of_le (hY_le n)⟩
  set S := Finset.Icc (0 : ℤ) (k n)
  let P₀ := hgIntPMF n (X₀ n) (k n); let P₁ := hgIntPMF n (n - X₀ n) (k n)
  let P₂ := hgIntPMF n (Y₀ n) (k n); let P₃ := hgIntPMF n (n - Y₀ n) (k n)
  let Z₀ := discreteNormalPMF ((k n : ℝ) * ((X₀ n : ℝ) / n)) (blSigma n (k n) (X₀ n)) S
  let Z₁ := discreteNormalPMF ((k n : ℝ) * (((n - X₀ n : ℕ) : ℝ) / n))
    (blSigma n (k n) (n - X₀ n)) S
  let Z₂ := discreteNormalPMF ((k n : ℝ) * ((Y₀ n : ℝ) / n)) (blSigma n (k n) (Y₀ n)) S
  let Z₃ := discreteNormalPMF ((k n : ℝ) * (((n - Y₀ n : ℕ) : ℝ) / n))
    (blSigma n (k n) (n - Y₀ n)) S
  set M := Finset.Icc (-(n : ℤ) - (k n : ℤ)) (2 * (n : ℤ) + (k n : ℤ))
  have hM_x : ∀ u ∈ S, ∀ v ∈ S, u + (x₀ : ℤ) - v ∈ M := fun u hu v hv ↦ by
    obtain ⟨hu0, huk⟩ := Finset.mem_Icc.mp hu; obtain ⟨hv0, hvk⟩ := Finset.mem_Icc.mp hv
    have hx_le : (x₀ : ℤ) ≤ n := by exact_mod_cast hX_le n
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hM_y : ∀ u ∈ S, ∀ v ∈ S, u + (y₀ : ℤ) - v ∈ M := fun u hu v hv ↦ by
    obtain ⟨hu0, huk⟩ := Finset.mem_Icc.mp hu; obtain ⟨hv0, hvk⟩ := Finset.mem_Icc.mp hv
    have hy_le : (y₀ : ℤ) ≤ n := by exact_mod_cast hY_le n
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hZ_supp (μ σ : ℝ) {j : ℤ} (hj : j ∉ S) : discreteNormalPMF μ σ S j = 0 := by
    rw [discreteNormalPMF_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hj
  have hZ_sum {l₁ : ℕ} (hσ : 0 < blSigma n (k n) l₁) :
      ∑ j ∈ S, discreteNormalPMF ((k n : ℝ) * ((l₁ : ℝ) / n)) (blSigma n (k n) l₁) S j = 1 := by
    have h1 := (isProbDist_discreteNormalPMF_Icc ((k n : ℝ) * ((l₁ : ℝ) / n)) hσ (k n)).sum_eq_one
    rwa [Finset.sum_coe_sort (Finset.Icc (0 : ℤ) (k n))
      (discreteNormalPMF ((k n : ℝ) * ((l₁ : ℝ) / n)) (blSigma n (k n) l₁) S)] at h1
  have htv_sub : tvDistVec ((blMatrix n (k n)) x₀) ((blMatrix n (k n)) y₀) ≤
      (1 / 2 : ℝ) * ∑ m ∈ M,
        |blShiftedConv S P₁ P₀ (x₀ : ℤ) m - blShiftedConv S P₃ P₂ (y₀ : ℤ) m| := by
    rw [tvDistVec_apply]; refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have himg : (Finset.univ : Finset (Fin (n + 1))).image (fun y : Fin (n + 1) ↦ (y : ℤ)) ⊆ M := by
      intro m hm; obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hm
      have hy : (y : ℤ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp y.2
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    let g : ℤ → ℝ := fun m ↦ |blShiftedConv S P₁ P₀ (x₀ : ℤ) m - blShiftedConv S P₃ P₂ (y₀ : ℤ) m|
    have hcongr : ∑ y : Fin (n + 1), |blMatrix n (k n) x₀ y - blMatrix n (k n) y₀ y| =
        ∑ y : Fin (n + 1), g (y : ℤ) := by
      refine Finset.sum_congr rfl fun y _ ↦ ?_; dsimp only [g]
      rw [blMatrix_eq_blShiftedConv hkn.le x₀ y, blMatrix_eq_blShiftedConv hkn.le y₀ y]
    rw [hcongr, ← Finset.sum_image (fun a _ b _ h ↦ Fin.ext (Int.ofNat_inj.mp h))]
    exact Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ ↦ abs_nonneg _
  have htri1 : (1 / 2 : ℝ) * ∑ m ∈ M,
      |blShiftedConv S P₁ P₀ (x₀ : ℤ) m - blShiftedConv S P₃ P₂ (y₀ : ℤ) m| ≤
      (1 / 2 : ℝ) * ∑ m ∈ M,
        |blShiftedConv S P₁ P₀ (x₀ : ℤ) m - blShiftedConv S Z₁ Z₀ (x₀ : ℤ) m| +
      (1 / 2 : ℝ) * ∑ m ∈ M,
        |blShiftedConv S Z₁ Z₀ (x₀ : ℤ) m - blShiftedConv S Z₃ Z₂ (y₀ : ℤ) m| +
      (1 / 2 : ℝ) * ∑ m ∈ M,
        |blShiftedConv S Z₃ Z₂ (y₀ : ℤ) m - blShiftedConv S P₃ P₂ (y₀ : ℤ) m| := by
    have hpt (m : ℤ) :
        |blShiftedConv S P₁ P₀ (x₀ : ℤ) m - blShiftedConv S P₃ P₂ (y₀ : ℤ) m| ≤
          |blShiftedConv S P₁ P₀ (x₀ : ℤ) m - blShiftedConv S Z₁ Z₀ (x₀ : ℤ) m| +
          |blShiftedConv S Z₁ Z₀ (x₀ : ℤ) m - blShiftedConv S Z₃ Z₂ (y₀ : ℤ) m| +
          |blShiftedConv S Z₃ Z₂ (y₀ : ℤ) m - blShiftedConv S P₃ P₂ (y₀ : ℤ) m| := by
      have h1 := abs_sub_le (blShiftedConv S P₁ P₀ (x₀ : ℤ) m)
        (blShiftedConv S Z₁ Z₀ (x₀ : ℤ) m) (blShiftedConv S P₃ P₂ (y₀ : ℤ) m)
      have h2 := abs_sub_le (blShiftedConv S Z₁ Z₀ (x₀ : ℤ) m)
        (blShiftedConv S Z₃ Z₂ (y₀ : ℤ) m) (blShiftedConv S P₃ P₂ (y₀ : ℤ) m)
      linarith
    have hs := Finset.sum_le_sum (s := M) fun m _ ↦ hpt m
    simp_rw [Finset.sum_add_distrib] at hs; linarith
  let μ₀ := (k n : ℝ) * ((X₀ n : ℝ) / n); let σ₀ := blSigma n (k n) (X₀ n)
  let μ₁ := (k n : ℝ) * (((n - X₀ n : ℕ) : ℝ) / n); let σ₁ := blSigma n (k n) (n - X₀ n)
  let μ₂ := (k n : ℝ) * ((Y₀ n : ℝ) / n); let σ₂ := blSigma n (k n) (Y₀ n)
  let μ₃ := (k n : ℝ) * (((n - Y₀ n : ℕ) : ℝ) / n); let σ₃ := blSigma n (k n) (n - Y₀ n)
  have hb1 := tvDist_blShiftedConv_le (P₁ := P₁) (Q₁ := Z₁)
    (fun _ hv ↦ hgIntPMF_eq_zero_of_notMem hv)
    (fun _ hv ↦ hZ_supp μ₀ σ₀ hv) (fun v _ ↦ hgIntPMF_nonneg _ _ _ v)
    (sum_hgIntPMF_eq_one (hX_le n) hkn.le)
    (fun u _ ↦ discreteNormalPMF_nonneg (by linarith) _ u) (hZ_sum (by linarith)) hM_x
  have hb2 := tvDist_blShiftedConv_shift_le
    (fun _ hv ↦ hZ_supp μ₁ σ₁ hv) (fun _ hv ↦ hZ_supp μ₃ σ₃ hv)
    (fun _ hv ↦ hZ_supp μ₀ σ₀ hv) (fun _ hv ↦ hZ_supp μ₂ σ₂ hv)
    (fun v _ ↦ discreteNormalPMF_nonneg (by linarith) _ v) (hZ_sum (by linarith))
    (fun w _ ↦ discreteNormalPMF_nonneg (by linarith) _ w) (hZ_sum (by linarith)) hM_x hM_y
  have hb3 := tvDist_blShiftedConv_le (P₁ := Z₃) (Q₁ := P₃) (Q₀ := P₂)
    (fun _ hv ↦ hZ_supp μ₂ σ₂ hv)
    (fun _ hv ↦ hgIntPMF_eq_zero_of_notMem hv)
    (fun v _ ↦ discreteNormalPMF_nonneg (by linarith) _ v) (hZ_sum (by linarith))
    (fun u _ ↦ hgIntPMF_nonneg _ _ _ u) (sum_hgIntPMF_eq_one (Nat.sub_le n (Y₀ n)) hkn.le) hM_y
  have hhg_eq (l₁ : ℕ) (hl₁ : l₁ ≤ n) (j : ℤ) (hj : j ∈ S) :
      hgIntPMF n l₁ (k n) j = (hypergeometricMeasure n l₁ (k n)).real {j.toNat} := by
    obtain ⟨hj0, hjk⟩ := Finset.mem_Icc.mp hj
    rw [hgIntPMF_def, ite_eq_left_iff.mpr fun h ↦ absurd ⟨hj0, hjk⟩ h, Measure.real,
      hypergeometricMeasure_singleton hl₁ (N := n) (K := l₁) (n := k n) (k := j.toNat)]
  have hhg0 : (1 / 2 : ℝ) * ∑ j ∈ S, |P₀ j - Z₀ j| ≤ C₀ / Real.sqrt n := by
    dsimp only [P₀, Z₀]
    have hs := hN₀ n (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hN))
    rwa [← Finset.sum_congr rfl fun j hj ↦ congrArg (fun u ↦ |u - Z₀ j|)
      (hhg_eq (X₀ n) (hX_le n) j hj)] at hs
  have hhg1 : (1 / 2 : ℝ) * ∑ j ∈ S, |P₁ j - Z₁ j| ≤ C₁ / Real.sqrt n := by
    dsimp only [P₁, Z₁]
    have hs := hN₁ n (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hN))
    rwa [← Finset.sum_congr rfl fun j hj ↦ congrArg (fun u ↦ |u - Z₁ j|)
      (hhg_eq (n - X₀ n) (Nat.sub_le n (X₀ n)) j hj)] at hs
  have hhg2 : (1 / 2 : ℝ) * ∑ j ∈ S, |P₂ j - Z₂ j| ≤ C₂ / Real.sqrt n := by
    dsimp only [P₂, Z₂]
    have hs := hN₂ n (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN))
    rwa [← Finset.sum_congr rfl fun j hj ↦ congrArg (fun u ↦ |u - Z₂ j|)
      (hhg_eq (Y₀ n) (hY_le n) j hj)] at hs
  have hhg3 : (1 / 2 : ℝ) * ∑ j ∈ S, |P₃ j - Z₃ j| ≤ C₃ / Real.sqrt n := by
    dsimp only [P₃, Z₃]
    have hs := hN₃ n (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN))
    rwa [← Finset.sum_congr rfl fun j hj ↦ congrArg (fun u ↦ |u - Z₃ j|)
      (hhg_eq (n - Y₀ n) (Nat.sub_le n (Y₀ n)) j hj)] at hs
  have hhb1 : (1 / 2 : ℝ) * ∑ u ∈ S, |P₁ u - Z₁ u| + (1 / 2 : ℝ) * ∑ v ∈ S, |P₀ v - Z₀ v| ≤
      C₁ / Real.sqrt n + C₀ / Real.sqrt n := add_le_add hhg1 hhg0
  have hhb3 : (1 / 2 : ℝ) * ∑ u ∈ S, |Z₃ u - P₃ u| + (1 / 2 : ℝ) * ∑ v ∈ S, |Z₂ v - P₂ v| ≤
      C₃ / Real.sqrt n + C₂ / Real.sqrt n := by
    simp only [abs_sub_comm (Z₃ _) (P₃ _), abs_sub_comm (Z₂ _) (P₂ _)]
    exact add_le_add hhg3 hhg2
  have htot := htv_sub.trans (htri1.trans (add_le_add (add_le_add (hb1.trans hhb1) hb2)
    (hb3.trans hhb3)))
  rw [Real.norm_eq_abs, abs_of_nonneg (tvDistVec_nonneg _ _),
    Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hdiv_sum : (C₀ + C₁ + C₂ + C₃) / Real.sqrt n =
      C₀ / Real.sqrt n + C₁ / Real.sqrt n + C₂ / Real.sqrt n + C₃ / Real.sqrt n := by ring
  linarith

/-- Uniform finite-$n$ one-step total variation contraction: for every $\kappa > 0$ and
$\varepsilon > 0$, eventually for all $n$ and all $x_0, y_0 \in \{0, \dots, n\}$ within
$\kappa \sqrt{n}$ of $n/2$ and at distance $|x_0 - y_0| \le \sqrt{n} / \log \log n$,
$\|P_1(x_0, \cdot) - P_1(y_0, \cdot)\|_{\mathrm{TV}} \le \varepsilon$. -/
theorem exists_blStep_tvDist_le {k : ℕ → ℕ} {lam κ ε : ℝ}
    (hk : BLSwapAssump k lam) (hκ : 0 < κ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ x₀ y₀ : Fin (n + 1),
      |(x₀ : ℝ) - (n : ℝ) / 2| < κ * Real.sqrt n →
      |(y₀ : ℝ) - (n : ℝ) / 2| < κ * Real.sqrt n →
      |((x₀ : ℤ) - (y₀ : ℤ))| ≤ Real.sqrt n / Real.log (Real.log n) →
      tvDistVec ((blMatrix n (k n)) x₀) ((blMatrix n (k n)) y₀) ≤ ε := by
  classical
  let mid (n : ℕ) : Fin (n + 1) := ⟨n / 2, by omega⟩
  have hmid_dist (n : ℕ) : |((mid n : ℕ) : ℝ) - (n : ℝ) / 2| ≤ (κ + 1) * Real.sqrt n := by
    have hlo : (2 : ℝ) * ((n / 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.mul_div_le n 2
    have hhi : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 2 := by
      exact_mod_cast (Nat.lt_mul_div_succ n zero_lt_two).le
    rcases Nat.eq_zero_or_pos n with rfl | hn0; · simp
    have h1 : (1 : ℝ) ≤ Real.sqrt n := Real.sqrt_one ▸ Real.sqrt_le_sqrt (Nat.one_le_cast.mpr hn0)
    have hhalf : |((mid n : ℕ) : ℝ) - (n : ℝ) / 2| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    linarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ κ + 1)]
  let Bad (n : ℕ) : Prop := ∃ p : Fin (n + 1) × Fin (n + 1),
    |(p.1 : ℝ) - (n : ℝ) / 2| < κ * Real.sqrt n ∧ |(p.2 : ℝ) - (n : ℝ) / 2| < κ * Real.sqrt n ∧
    |((p.1 : ℤ) - (p.2 : ℤ))| ≤ Real.sqrt n / Real.log (Real.log n) ∧
    ε < tvDistVec ((blMatrix n (k n)) p.1) ((blMatrix n (k n)) p.2)
  let pair (n : ℕ) : Fin (n + 1) × Fin (n + 1) :=
    if h : Bad n then Classical.choose h else (mid n, mid n)
  let X₀ : ℕ → ℕ := fun n ↦ ((pair n).1 : ℕ); let Y₀ : ℕ → ℕ := fun n ↦ ((pair n).2 : ℕ)
  have hX_le : ∀ n : ℕ, X₀ n ≤ n := fun n ↦ Nat.lt_succ_iff.mp (pair n).1.2
  have hY_le : ∀ n : ℕ, Y₀ n ≤ n := fun n ↦ Nat.lt_succ_iff.mp (pair n).2.2
  have hX : ∀ n : ℕ, |(X₀ n : ℝ) - (n : ℝ) / 2| ≤ (κ + 1) * Real.sqrt n := fun n ↦ by
    dsimp only [X₀, pair]; split_ifs with h
    · exact (Classical.choose_spec h).1.le.trans (by nlinarith [Real.sqrt_nonneg n])
    · exact hmid_dist n
  have hY : ∀ n : ℕ, |(Y₀ n : ℝ) - (n : ℝ) / 2| ≤ (κ + 1) * Real.sqrt n := fun n ↦ by
    dsimp only [Y₀, pair]; split_ifs with h
    · exact (Classical.choose_spec h).2.1.le.trans (by nlinarith [Real.sqrt_nonneg n])
    · exact hmid_dist n
  have hXY : Tendsto (fun n : ℕ ↦ |(X₀ n : ℝ) - (Y₀ n : ℝ)| / Real.sqrt n) atTop (𝓝 0) := by
    have hll_top : Tendsto (fun n : ℕ ↦ Real.log (Real.log n)) atTop atTop :=
      Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hll_top)
    filter_upwards [eventually_ge_atTop 1, hll_top.eventually (eventually_gt_atTop (1 : ℝ))] with
      n hn1 hll_gt
    have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn1)
    have hll_pos : 0 < Real.log (Real.log n) := by linarith
    by_cases h : Bad n
    · have hb := (Classical.choose_spec h).2.2.1
      have hp : pair n = Classical.choose h := dite_eq_left h
      have hcast : |(X₀ n : ℝ) - (Y₀ n : ℝ)| =
          |(((Classical.choose h).1 : ℤ) - ((Classical.choose h).2 : ℤ) : ℤ)| := by
        dsimp only [X₀, Y₀]; rw [hp]; push_cast; rfl
      rw [hcast, div_le_iff₀ hsqrt_pos]
      calc |(((Classical.choose h).1 : ℤ) - ((Classical.choose h).2 : ℤ) : ℤ)|
          ≤ Real.sqrt n / Real.log (Real.log n) := hb
        _ = (1 / Real.log (Real.log n)) * Real.sqrt n := by ring
    · have hp : pair n = (mid n, mid n) := dite_eq_right h
      dsimp only [X₀, Y₀]; rw [hp]; simp only [sub_self, abs_zero, zero_div]; positivity
  have hlim := blStep_tvDist_tendsto_zero hk hX_le hY_le
    (Eventually.of_forall hX) (Eventually.of_forall hY) hXY
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually (Iio_mem_nhds hε))
  refine ⟨N, fun n hn x₀ y₀ hx₀ hy₀ hxy₀ ↦ ?_⟩
  by_contra hgt; push Not at hgt
  have hbad : Bad n := ⟨(x₀, y₀), hx₀, hy₀, hxy₀, hgt⟩
  have hspec := (Classical.choose_spec hbad).2.2.2; have hlt := hN n hn
  have hp : pair n = Classical.choose hbad := dite_eq_left hbad
  have h1 : (⟨X₀ n, Nat.lt_succ_of_le (hX_le n)⟩ : Fin (n + 1)) = (Classical.choose hbad).1 :=
    Fin.ext (by dsimp only [X₀]; rw [hp])
  have h2 : (⟨Y₀ n, Nat.lt_succ_of_le (hY_le n)⟩ : Fin (n + 1)) = (Classical.choose hbad).2 :=
    Fin.ext (by dsimp only [Y₀]; rw [hp])
  rw [h1, h2] at hlt; linarith
end Papers.arxiv_2203_08647
