module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Kramkov, Mihai Sîrbu, "Singularities
   of Fitzpatrick and convex functions", arXiv:2212.09954, https://arxiv.org/abs/2212.09954.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2212_09954.Defs
public import Papers.arxiv_2212_09954.FitzpatrickDefs

import Mathlib.Analysis.Convex.Exposed
import Papers.arxiv_2212_09954.ConvexSingularities
import Papers.arxiv_2212_09954.FitzpatrickProjections
import Papers.arxiv_2212_09954.Parametrization
import Papers.arxiv_2212_09954.PseudoEuclideanForms
import Papers.arxiv_2212_09954.SaddleAndEnvelope

/-!
# Lorentzian Index-One Isotropic Singularities and Planar Monotone Sets

Formalization of Section 4 (part 2) of Kramkov and Sîrbu, *Singularities of Fitzpatrick and
convex functions* (`arXiv:2212.09954`):

1. Strict-convexity collinearity lemma for `1`-Lipschitz graphs in canonical Lorentzian space
   (`m = 1`).
2. Repaired countable isotropic-hyperplane covering of `\overline{Σ}^j_0(P_G)` for index `m = 1`
   (`th:6`), together with the empty-stratum characterization and Case-1 counterexample refuting
   the literal statement of `th:6`.
3. Unconditional planar standard-form decomposition (`ex:3`) and open-box domain interior lemma
   `stdFormMatrix1_nonempty_interior_of_exists_pos`.
4. Explicit joint non-vacuity witness `example_3_joint_nonvacuity` realizing every standing
   hypothesis and nonempty singular stratum simultaneously.

## Main declarations

* `collinear_of_oneLipschitz_norm_eq`: collinearity along maximal `1`-Lipschitz segments.
* `theorem_6_empty_of_no_iso_pair`, `theorem_6_repaired_unconditional`, `theorem_6_repaired`:
  empty-stratum and countable isotropic-hyperplane covering theorems for index `m = 1`.
* `literal_th6_false`: Case-1 counterexample refuting literal `th:6`.
* `stdFormMatrix1_box_subset_dom`, `stdFormMatrix1_nonempty_interior_of_exists_pos`, `example_3`:
  unconditional planar standard-form singular decomposition (`ex:3`).
* `example_3_joint_nonvacuity`: joint non-vacuity witness for Sections 2–4.

## Source correspondence

Corresponds to `th:6` and `ex:3` (`main.tex` lines 1404–1512) of `arXiv:2212.09954`.

## Formalization Notes

The literal statement of `th:6` omits the hypothesis that `G` contains an `S`-isotropic pair
with distinct `j`-th coordinates, without which `0 < y^j_n - z^j_n` and `S(y_n - z_n, y_n - z_n)
= 0` cannot be satisfied (refuted by `literal_th6_false`). The domain-interior hypothesis in
`ex:3` is redundant whenever `G` has a strictly `S`-positive pair, proved unconditionally via
`stdFormMatrix1_nonempty_interior_of_exists_pos`.
-/

namespace Papers.arxiv_2212_09954

open Filter MeasureTheory Metric Set Topology
open scoped InnerProductSpace Matrix

public section

/-! ### Private Euclidean and Lorentzian splitting helpers -/

private lemma toEuclideanLin_mul_apply {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanLin (A * B) x =
      Matrix.toEuclideanLin A (Matrix.toEuclideanLin B x) := by
  ext i
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma toEuclideanLin_one_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanLin (1 : Matrix (Fin d) (Fin d) ℝ) x = x := by
  ext i
  simp [Matrix.toEuclideanLin]

private lemma toEuclideanLin_inv_apply {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hDet : IsUnit S.det) (x : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanLin S (Matrix.toEuclideanLin S⁻¹ x) = x := by
  rw [← toEuclideanLin_mul_apply, Matrix.mul_nonsing_inv S hDet, toEuclideanLin_one_apply]

private lemma inv_toEuclideanLin_apply {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hDet : IsUnit S.det) (x : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanLin S⁻¹ (Matrix.toEuclideanLin S x) = x := by
  rw [← toEuclideanLin_mul_apply, Matrix.nonsing_inv_mul S hDet, toEuclideanLin_one_apply]

private noncomputable def isoFin1 : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun t := WithLp.toLp 2 (fun _ : Fin 1 ↦ t)
  invFun u := u 0
  left_inv _ := rfl
  right_inv u := by ext i; obtain rfl := Subsingleton.elim i 0; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' t := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      RCLike.inner_apply, conj_trivial]
    change t * t = ‖t‖ ^ 2
    rw [Real.norm_eq_abs, sq_abs, sq]

private noncomputable def isoFinSub1 (n : ℕ) :
    EuclideanSpace ℝ (Fin ((n + 1) - 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun u := WithLp.toLp 2 (fun i : Fin n ↦ u ⟨i.1, by omega⟩)
  invFun v := WithLp.toLp 2 (fun k : Fin ((n + 1) - 1) ↦ v ⟨k.1, by omega⟩)
  left_inv _ := by ext k; rfl
  right_inv _ := by ext i; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' u := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, PiLp.inner_apply,
      PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial]
    exact (Fintype.sum_equiv (finCongr (Nat.add_sub_cancel n 1)).symm
      (fun i : Fin n ↦ u ⟨i.1, by omega⟩ * u ⟨i.1, by omega⟩)
      (fun k : Fin ((n + 1) - 1) ↦ u k * u k) fun i ↦ rfl).symm

private lemma sProd_canonDiagMatrix_one_insertCoord {n : ℕ} (s t : ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    sProd (canonDiagMatrix (n + 1) 1) (insertCoord 0 s u) (insertCoord 0 t v) =
      s * t - ⟪u, v⟫_ℝ := by
  rw [canonDiagMatrix_sProd (by omega : 1 ≤ n + 1), PiLp.inner_apply]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Fin.val_zero,
    Finset.sum_singleton, RCLike.inner_apply, conj_trivial]
  have h0s : (insertCoord 0 s u) ⟨0, by omega⟩ = s := insertCoord_apply_self 0 s u
  have h0t : (insertCoord 0 t v) ⟨0, by omega⟩ = t := insertCoord_apply_self 0 t v
  rw [h0s, h0t]
  congr 1
  refine Fintype.sum_equiv (finCongr (Nat.add_sub_cancel n 1))
    (fun k : Fin ((n + 1) - 1) ↦
      (insertCoord 0 s u) ⟨1 + k.1, by omega⟩ * (insertCoord 0 t v) ⟨1 + k.1, by omega⟩)
    (fun i : Fin n ↦ v i * u i) fun k ↦ ?_
  have hk : (⟨1 + k.1, by omega⟩ : Fin (n + 1)) = (0 : Fin (n + 1)).succAbove ⟨k.1, by omega⟩ :=
    Fin.ext (by simp [Fin.succAbove]; ring)
  rw [hk, insertCoord_apply_succAbove, insertCoord_apply_succAbove, mul_comm]
  rfl

private lemma sProd_canonDiagMatrix_one_sub_self {n : ℕ} (s t : ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    sProd (canonDiagMatrix (n + 1) 1)
        (insertCoord 0 s u - insertCoord 0 t v) (insertCoord 0 s u - insertCoord 0 t v) =
      (s - t) ^ 2 - ‖u - v‖ ^ 2 := by
  rw [← insertCoord_sub, sProd_canonDiagMatrix_one_insertCoord, real_inner_self_eq_norm_sq]
  ring

private lemma insertCoord_zero_eq_canonSplit_symm {n : ℕ} (t : ℝ)
    (v : EuclideanSpace ℝ (Fin ((n + 1) - 1))) :
    insertCoord 0 t ((isoFinSub1 n) v) =
      (canonSplit (by omega : 1 ≤ n + 1)).symm (WithLp.toLp 2 (isoFin1 t, v)) := by
  refine (LinearIsometryEquiv.eq_symm_apply _).mpr ?_
  have hp : ∀ q : WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin ((n + 1) - 1))),
      q = WithLp.toLp 2 (q.fst, q.snd) := fun q ↦ by rcases q with ⟨⟨_, _⟩⟩; rfl
  rw [hp (canonSplit (by omega : 1 ≤ n + 1) (insertCoord 0 t ((isoFinSub1 n) v)))]
  congr 1
  refine Prod.ext ?_ ?_
  · ext i
    rw [canonSplit_apply_fst]
    obtain rfl := Subsingleton.elim i 0
    exact insertCoord_apply_self 0 t _
  · ext i
    rw [canonSplit_apply_snd]
    have hk : (⟨1 + i.1, by omega⟩ : Fin (n + 1)) =
        (0 : Fin (n + 1)).succAbove ⟨i.1, by omega⟩ :=
      Fin.ext (by simp [Fin.succAbove]; ring)
    rw [hk, insertCoord_apply_succAbove]
    rfl

private lemma insertCoord_zero_smul_one {n : ℕ} (c : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    insertCoord 0 c (c • v) = c • insertCoord 0 1 v := by
  rw [← insertCoord_smul, mul_one]

/-! ### Collinearity along maximal `1`-Lipschitz segments -/

/-- If `f : ℝ → EuclideanSpace ℝ (Fin n)` is `1`-Lipschitz on `D ⊆ ℝ` and attains equality
`‖f t - f s‖ = t - s` at `s < t` in `D`, then `f` is affine on `D ∩ [s, t]`. -/
theorem collinear_of_oneLipschitz_norm_eq {n : ℕ} {D : Set ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin n)} (hf : ∀ u ∈ D, ∀ v ∈ D, ‖f u - f v‖ ≤ |u - v|)
    {s t : ℝ} (hs : s ∈ D) (ht : t ∈ D) (hst : s < t) (heq : ‖f t - f s‖ = t - s)
    {r : ℝ} (hrD : r ∈ D) (hr : r ∈ Set.Icc s t) :
    f r = f s + ((r - s) / (t - s)) • (f t - f s) := by
  set a : EuclideanSpace ℝ (Fin n) := f r - f s
  set b : EuclideanSpace ℝ (Fin n) := f t - f r
  set c : EuclideanSpace ℝ (Fin n) := f t - f s
  have hab_c : a + b = c := by dsimp [a, b, c]; abel
  have ha_le : ‖a‖ ≤ r - s := by
    simpa [a, abs_of_nonneg (sub_nonneg.mpr hr.1)] using hf r hrD s hs
  have hb_le : ‖b‖ ≤ t - r := by
    simpa [b, abs_of_nonneg (sub_nonneg.mpr hr.2)] using hf t ht r hrD
  have hc_le : t - s ≤ ‖a‖ + ‖b‖ := by
    calc t - s = ‖c‖ := heq.symm
      _ = ‖a + b‖ := by rw [hab_c]
      _ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
  have ha_eq : ‖a‖ = r - s := by linarith
  have hb_eq : ‖b‖ = t - r := by linarith
  have hnorm_ab : ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + 2 * ⟪a, b⟫_ℝ + ‖b‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      real_inner_comm b a]
    ring
  have hab_inner : ⟪a, b⟫_ℝ = (r - s) * (t - r) := by
    have hsq : ‖a + b‖ ^ 2 = (t - s) ^ 2 := by rw [hab_c, heq]
    rw [ha_eq, hb_eq, hsq] at hnorm_ab
    linarith [show (t - s) ^ 2 = (r - s) ^ 2 + 2 * ((r - s) * (t - r)) + (t - r) ^ 2 by ring]
  have hac_inner : ⟪a, c⟫_ℝ = (r - s) * (t - s) := by
    rw [← hab_c, inner_add_right, real_inner_self_eq_norm_sq, ha_eq, hab_inner]
    ring
  set k : ℝ := (r - s) / (t - s)
  have hts_ne : t - s ≠ 0 := sub_ne_zero.mpr hst.ne'
  have hnorm_sub : ∀ u v : EuclideanSpace ℝ (Fin n),
      ‖u - v‖ ^ 2 = ‖u‖ ^ 2 - 2 * ⟪u, v⟫_ℝ + ‖v‖ ^ 2 := fun u v ↦ by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_comm v u]
    ring
  have hdiff_sq : ‖a - k • c‖ ^ 2 = 0 := by
    rw [hnorm_sub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right,
      ha_eq, heq, hac_inner]
    dsimp only [k]
    field_simp
    ring
  have hdiff_zero : a - k • c = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq)
  have ha_k : a = k • c := sub_eq_zero.mp hdiff_zero
  dsimp only [a, c] at ha_k
  rw [← ha_k]
  abel

/-! ### Repaired `th:6`: Countable isotropic-hyperplane covering for index `1` -/

private def IsoLineActive {n : ℕ} (D : Set ℝ) (f : ℝ → EuclideanSpace ℝ (Fin n))
    (L : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) : Prop :=
  ‖L.1‖ = 1 ∧ ∃ s t : ℝ, s < t ∧ s ∈ D ∧ t ∈ D ∧
    f s = L.2 + s • L.1 ∧ f t = L.2 + t • L.1

private def isoLineOpenUnion {n : ℕ} (D : Set ℝ) (f : ℝ → EuclideanSpace ℝ (Fin n))
    (L : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) : Set ℝ :=
  ⋃ (s : ℝ) (t : ℝ)
    (_ : s < t ∧ s ∈ D ∧ t ∈ D ∧ f s = L.2 + s • L.1 ∧ f t = L.2 + t • L.1), Set.Ioo s t

private lemma isoLineOpenUnion_nonempty_rat {n : ℕ} {D : Set ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin n)}
    {L : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hL : IsoLineActive D f L) :
    ∃ q : ℚ, (q : ℝ) ∈ isoLineOpenUnion D f L := by
  obtain ⟨_, s, t, hst, hsD, htD, hfs, hft⟩ := hL
  obtain ⟨q, hsq, hqt⟩ := exists_rat_btwn hst
  refine ⟨q, ?_⟩
  simp only [isoLineOpenUnion, Set.mem_iUnion, Set.mem_Ioo]
  exact ⟨s, t, ⟨hst, hsD, htD, hfs, hft⟩, hsq, hqt⟩

private lemma affine_of_collinear_endpoints {n : ℕ} (v u₀ : EuclideanSpace ℝ (Fin n))
    {s t a : ℝ} (hst : s < t) {fs ft fa : EuclideanSpace ℝ (Fin n)}
    (hfs : fs = u₀ + s • v) (hft : ft = u₀ + t • v)
    (hfa : fa = fs + ((a - s) / (t - s)) • (ft - fs)) :
    fa = u₀ + a • v := by
  have hts : t - s ≠ 0 := sub_ne_zero.mpr hst.ne'
  rw [hfa, hfs, hft]
  have hdiff : (u₀ + t • v) - (u₀ + s • v) = (t - s) • v := by
    rw [add_sub_add_left_eq_sub, ← sub_smul]
  rw [hdiff, smul_smul, div_mul_cancel₀ _ hts, add_assoc, ← add_smul,
    show s + (a - s) = a by ring]

private lemma eq_of_isoLineOpenUnion_inter_nonempty {n : ℕ} {D : Set ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin n)} (hf : ∀ u ∈ D, ∀ v ∈ D, ‖f u - f v‖ ≤ |u - v|)
    {L₁ L₂ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hL₁ : IsoLineActive D f L₁) (hL₂ : IsoLineActive D f L₂)
    {q : ℝ} (hq₁ : q ∈ isoLineOpenUnion D f L₁) (hq₂ : q ∈ isoLineOpenUnion D f L₂) :
    L₁ = L₂ := by
  simp only [isoLineOpenUnion, Set.mem_iUnion, Set.mem_Ioo] at hq₁ hq₂
  obtain ⟨s₁, t₁, ⟨hst₁, hs₁D, ht₁D, hfs₁, hft₁⟩, hq₁_low, hq₁_high⟩ := hq₁
  obtain ⟨s₂, t₂, ⟨hst₂, hs₂D, ht₂D, hfs₂, hft₂⟩, hq₂_low, hq₂_high⟩ := hq₂
  set a : ℝ := max s₁ s₂
  set b : ℝ := min t₁ t₂
  have haD : a ∈ D := by
    rcases max_choice s₁ s₂ with h | h <;> dsimp only [a] <;> rw [h] <;> assumption
  have hbD : b ∈ D := by
    rcases min_choice t₁ t₂ with h | h <;> dsimp only [b] <;> rw [h] <;> assumption
  have haq : a < q := max_lt hq₁_low hq₂_low
  have hqb : q < b := lt_min hq₁_high hq₂_high
  have hab : a < b := haq.trans hqb
  have ha₁ : a ∈ Set.Icc s₁ t₁ := ⟨le_max_left _ _, (haq.trans hq₁_high).le⟩
  have hb₁ : b ∈ Set.Icc s₁ t₁ := ⟨(hq₁_low.trans hqb).le, min_le_left _ _⟩
  have ha₂ : a ∈ Set.Icc s₂ t₂ := ⟨le_max_right _ _, (haq.trans hq₂_high).le⟩
  have hb₂ : b ∈ Set.Icc s₂ t₂ := ⟨(hq₂_low.trans hqb).le, min_le_right _ _⟩
  have heq₁ : ‖f t₁ - f s₁‖ = t₁ - s₁ := by
    have hdiff : f t₁ - f s₁ = (t₁ - s₁) • L₁.1 := by
      rw [hfs₁, hft₁, add_sub_add_left_eq_sub, ← sub_smul]
    rw [hdiff, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hst₁.le), hL₁.1, mul_one]
  have heq₂ : ‖f t₂ - f s₂‖ = t₂ - s₂ := by
    have hdiff : f t₂ - f s₂ = (t₂ - s₂) • L₂.1 := by
      rw [hfs₂, hft₂, add_sub_add_left_eq_sub, ← sub_smul]
    rw [hdiff, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hst₂.le), hL₂.1, mul_one]
  have ha_L₁ := affine_of_collinear_endpoints L₁.1 L₁.2 hst₁ hfs₁ hft₁
    (collinear_of_oneLipschitz_norm_eq hf hs₁D ht₁D hst₁ heq₁ haD ha₁)
  have hb_L₁ := affine_of_collinear_endpoints L₁.1 L₁.2 hst₁ hfs₁ hft₁
    (collinear_of_oneLipschitz_norm_eq hf hs₁D ht₁D hst₁ heq₁ hbD hb₁)
  have ha_L₂ := affine_of_collinear_endpoints L₂.1 L₂.2 hst₂ hfs₂ hft₂
    (collinear_of_oneLipschitz_norm_eq hf hs₂D ht₂D hst₂ heq₂ haD ha₂)
  have hb_L₂ := affine_of_collinear_endpoints L₂.1 L₂.2 hst₂ hfs₂ hft₂
    (collinear_of_oneLipschitz_norm_eq hf hs₂D ht₂D hst₂ heq₂ hbD hb₂)
  have hsmul : (b - a) • L₁.1 = (b - a) • L₂.1 := by
    calc (b - a) • L₁.1 = (L₁.2 + b • L₁.1) - (L₁.2 + a • L₁.1) := by
          rw [add_sub_add_left_eq_sub, ← sub_smul]
      _ = f b - f a := by rw [← ha_L₁, ← hb_L₁]
      _ = (L₂.2 + b • L₂.1) - (L₂.2 + a • L₂.1) := by rw [ha_L₂, hb_L₂]
      _ = (b - a) • L₂.1 := by rw [add_sub_add_left_eq_sub, ← sub_smul]
  have hL_fst : L₁.1 = L₂.1 := smul_right_injective _ (sub_ne_zero.mpr hab.ne') hsmul
  have hL_snd : L₁.2 = L₂.2 := by
    have ha_eq : L₁.2 + a • L₁.1 = L₂.2 + a • L₂.1 := ha_L₁.symm.trans ha_L₂
    rw [hL_fst] at ha_eq
    exact add_right_cancel ha_eq
  exact Prod.ext hL_fst hL_snd

private lemma countable_isoLineActive {n : ℕ} {D : Set ℝ}
    {f : ℝ → EuclideanSpace ℝ (Fin n)} (hf : ∀ u ∈ D, ∀ v ∈ D, ‖f u - f v‖ ≤ |u - v|) :
    Countable {L : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) //
      IsoLineActive D f L} := by
  classical
  have hex : ∀ L : {L // IsoLineActive D f L}, ∃ q : ℚ, (q : ℝ) ∈ isoLineOpenUnion D f L.1 :=
    fun L ↦ isoLineOpenUnion_nonempty_rat L.2
  choose qFn hqFn using hex
  refine Function.Injective.countable (f := qFn) fun L₁ L₂ hq ↦ ?_
  have hq₂ : (qFn L₁ : ℝ) ∈ isoLineOpenUnion D f L₂.1 := by rw [hq]; exact hqFn L₂
  exact Subtype.ext (eq_of_isoLineOpenUnion_inter_nonempty hf L₁.2 L₂.2 (hqFn L₁) hq₂)

private lemma exists_isoLine_of_isotropic_pair {n : ℕ}
    {V : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hV : IsUnit V.det)
    {D : Set ℝ} {f : ℝ → EuclideanSpace ℝ (Fin n)}
    {G : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hF_eq : Matrix.toEuclideanLin V '' G =
      {x : EuclideanSpace ℝ (Fin (n + 1)) | ∃ t ∈ D, x = insertCoord 0 t (f t)})
    (hS_prod : ∀ x y : EuclideanSpace ℝ (Fin (n + 1)),
      sProd (Vᵀ * canonDiagMatrix (n + 1) 1 * V) x y =
        sProd (canonDiagMatrix (n + 1) 1)
          (Matrix.toEuclideanLin V x) (Matrix.toEuclideanLin V y))
    (j : Fin (n + 1)) {y₁ y₂ : EuclideanSpace ℝ (Fin (n + 1))}
    (hy₁ : y₁ ∈ G) (hy₂ : y₂ ∈ G)
    (hiso : sProd (Vᵀ * canonDiagMatrix (n + 1) 1 * V) (y₁ - y₂) (y₁ - y₂) = 0)
    (hne : y₁ j ≠ y₂ j) :
    ∃ L : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
      IsoLineActive D f L ∧
      (Matrix.toEuclideanLin V⁻¹ (insertCoord 0 1 L.1)) j ≠ 0 ∧
      (∃ s₁ ∈ D, Matrix.toEuclideanLin V y₁ = insertCoord 0 s₁ (L.2 + s₁ • L.1)) ∧
      (∃ s₂ ∈ D, Matrix.toEuclideanLin V y₂ = insertCoord 0 s₂ (L.2 + s₂ • L.1)) := by
  have hy₁' : Matrix.toEuclideanLin V y₁ ∈
      {x : EuclideanSpace ℝ (Fin (n + 1)) | ∃ t ∈ D, x = insertCoord 0 t (f t)} :=
    hF_eq ▸ Set.mem_image_of_mem _ hy₁
  have hy₂' : Matrix.toEuclideanLin V y₂ ∈
      {x : EuclideanSpace ℝ (Fin (n + 1)) | ∃ t ∈ D, x = insertCoord 0 t (f t)} :=
    hF_eq ▸ Set.mem_image_of_mem _ hy₂
  obtain ⟨s₁, hs₁D, hs₁_eq⟩ := hy₁'
  obtain ⟨s₂, hs₂D, hs₂_eq⟩ := hy₂'
  have hnorm_sq : (s₁ - s₂) ^ 2 = ‖f s₁ - f s₂‖ ^ 2 := by
    have h0 := hiso
    rw [hS_prod, map_sub, hs₁_eq, hs₂_eq, sProd_canonDiagMatrix_one_sub_self] at h0
    linarith
  have hs_ne : s₁ ≠ s₂ := by
    intro heq
    have hV_eq : Matrix.toEuclideanLin V y₁ = Matrix.toEuclideanLin V y₂ := by
      rw [hs₁_eq, hs₂_eq, heq]
    have hy_eq : y₁ = y₂ := by
      have h1 := congrArg (Matrix.toEuclideanLin V⁻¹) hV_eq
      rwa [inv_toEuclideanLin_apply hV, inv_toEuclideanLin_apply hV] at h1
    exact hne (congrArg (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ x j) hy_eq)
  have hmkLine : ∀ {a b : ℝ}, a ∈ D → b ∈ D → a < b →
      (a - b) ^ 2 = ‖f a - f b‖ ^ 2 →
      ∃ L : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
        IsoLineActive D f L ∧
        f a = L.2 + a • L.1 ∧ f b = L.2 + b • L.1 := fun {a b} haD hbD hab hsq ↦ by
    have hba_pos : 0 < b - a := sub_pos.mpr hab
    have hnorm : ‖f b - f a‖ = b - a := by
      refine (sq_eq_sq₀ (norm_nonneg _) hba_pos.le).mp ?_
      rw [norm_sub_rev]
      linarith [show (b - a) ^ 2 = (a - b) ^ 2 by ring]
    set v : EuclideanSpace ℝ (Fin n) := (b - a)⁻¹ • (f b - f a)
    set u₀ : EuclideanSpace ℝ (Fin n) := f a - a • v
    have hv_norm : ‖v‖ = 1 := by
      dsimp only [v]
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hba_pos).le, hnorm,
        inv_mul_cancel₀ hba_pos.ne']
    have hfa : f a = u₀ + a • v := by dsimp [u₀]; abel
    have hfb : f b = u₀ + b • v := by
      have hbv : (b - a) • v = f b - f a := by
        dsimp only [v]
        rw [smul_smul, mul_inv_cancel₀ hba_pos.ne', one_smul]
      calc f b = f a + (f b - f a) := by abel
        _ = f a + (b - a) • v := by rw [hbv]
        _ = (u₀ + a • v) + (b - a) • v := by rw [hfa]
        _ = u₀ + b • v := by rw [add_assoc, ← add_smul, show a + (b - a) = b by ring]
    exact ⟨(v, u₀), ⟨hv_norm, a, b, hab, haD, hbD, hfa, hfb⟩, hfa, hfb⟩
  rcases lt_or_gt_of_ne hs_ne with hlt | hgt
  · obtain ⟨L, hL, hfa, hfb⟩ := hmkLine hs₁D hs₂D hlt hnorm_sq
    have hV_diff : Matrix.toEuclideanLin V (y₂ - y₁) = (s₂ - s₁) • insertCoord 0 1 L.1 := by
      rw [map_sub, hs₁_eq, hs₂_eq, ← insertCoord_sub, hfa, hfb, add_sub_add_left_eq_sub,
        ← sub_smul, insertCoord_zero_smul_one]
    have hy_diff : y₂ - y₁ = (s₂ - s₁) • Matrix.toEuclideanLin V⁻¹ (insertCoord 0 1 L.1) := by
      have h := congrArg (Matrix.toEuclideanLin V⁻¹) hV_diff
      rwa [inv_toEuclideanLin_apply hV, map_smul] at h
    have hj_ne : (Matrix.toEuclideanLin V⁻¹ (insertCoord 0 1 L.1)) j ≠ 0 := by
      intro hj0
      have hy0 : (y₂ - y₁) j = 0 := by rw [hy_diff, PiLp.smul_apply, smul_eq_mul, hj0, mul_zero]
      exact hne (sub_eq_zero.mp hy0).symm
    exact ⟨L, hL, hj_ne, ⟨s₁, hs₁D, hfa ▸ hs₁_eq⟩, ⟨s₂, hs₂D, hfb ▸ hs₂_eq⟩⟩
  · have hsq_rev : (s₂ - s₁) ^ 2 = ‖f s₂ - f s₁‖ ^ 2 := by
      rw [norm_sub_rev]; linarith [show (s₂ - s₁) ^ 2 = (s₁ - s₂) ^ 2 by ring]
    obtain ⟨L, hL, hfa, hfb⟩ := hmkLine hs₂D hs₁D hgt hsq_rev
    have hV_diff : Matrix.toEuclideanLin V (y₁ - y₂) = (s₁ - s₂) • insertCoord 0 1 L.1 := by
      rw [map_sub, hs₁_eq, hs₂_eq, ← insertCoord_sub, hfa, hfb, add_sub_add_left_eq_sub,
        ← sub_smul, insertCoord_zero_smul_one]
    have hy_diff : y₁ - y₂ = (s₁ - s₂) • Matrix.toEuclideanLin V⁻¹ (insertCoord 0 1 L.1) := by
      have h := congrArg (Matrix.toEuclideanLin V⁻¹) hV_diff
      rwa [inv_toEuclideanLin_apply hV, map_smul] at h
    have hj_ne : (Matrix.toEuclideanLin V⁻¹ (insertCoord 0 1 L.1)) j ≠ 0 := by
      intro hj0
      have hy0 : (y₁ - y₂) j = 0 := by rw [hy_diff, PiLp.smul_apply, smul_eq_mul, hj0, mul_zero]
      exact hne (sub_eq_zero.mp hy0)
    exact ⟨L, hL, hj_ne, ⟨s₁, hs₁D, hfb ▸ hs₁_eq⟩, ⟨s₂, hs₂D, hfa ▸ hs₂_eq⟩⟩

/-- Empty case for `S`-isotropic coordinate singular sets when `G` contains no `S`-isotropic pair
with distinct `j`-th coordinates. -/
theorem theorem_6_empty_of_no_iso_pair {n : ℕ} (S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (G : Set (EuclideanSpace ℝ (Fin (n + 1)))) (j : Fin (n + 1))
    (hno : ∀ y ∈ G, ∀ z ∈ G, sProd S (y - z) (y - z) = 0 → y j = z j) :
    barZeroCoordSingSet j S G = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
  obtain ⟨_, y₁, hy₁, y₂, hy₂, hiso, hne_j⟩ := mem_barZeroCoordSingSet_iff.mp hx
  exact hne_j (hno y₁ (mem_sProj_iff.mp hy₁).1 y₂ (mem_sProj_iff.mp hy₂).1 hiso)

/-- Unconditional countable `S`-isotropic hyperplane covering of `barZeroCoordSingSet j S G` in
index `m = 1` without assuming nonempty interior of `dom ψ_G`. -/
theorem theorem_6_repaired_unconditional {n : ℕ}
    {S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hS : IsPseudoEuclideanMatrix (n + 1) 1 S)
    {G : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hG : IsSMonotoneSet S G) (j : Fin (n + 1))
    (hne_iso : ∃ y ∈ G, ∃ z ∈ G, sProd S (y - z) (y - z) = 0 ∧ y j ≠ z j) :
    ∃ ySeq zSeq : ℕ → EuclideanSpace ℝ (Fin (n + 1)),
      (∀ k, ySeq k ∈ G ∧ zSeq k ∈ G ∧ 0 < ySeq k j - zSeq k j ∧
        sProd S (ySeq k - zSeq k) (ySeq k - zSeq k) = 0) ∧
      barZeroCoordSingSet j S G ⊆ ⋃ k, {x | sProd S (x - zSeq k) (ySeq k - zSeq k) = 0} := by
  classical
  obtain ⟨hSymm, _, _⟩ := (isPseudoEuclideanMatrix_def (n + 1) 1 S).mp hS
  obtain ⟨_, V, hV, hS_congr, hS_prod⟩ := exists_congr_canonDiagMatrix hS
  set Λ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := canonDiagMatrix (n + 1) 1
  set F : Set (EuclideanSpace ℝ (Fin (n + 1))) := Matrix.toEuclideanLin V '' G
  have hF_mono : IsSMonotoneSet Λ F := (isSMonotoneSet_image_of_congr hV hS_congr G).mp hG
  obtain ⟨D₀, f₀, _, _, hf₀_lip, hF_eq₀⟩ :=
    (isSMonotoneSet_canonDiagMatrix_iff (by omega : 1 ≤ n + 1) F).mp hF_mono
  let D : Set ℝ := {t : ℝ | isoFin1 t ∈ D₀}
  let f : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ isoFinSub1 n (f₀ (isoFin1 t))
  have hf_lip : ∀ u ∈ D, ∀ v ∈ D, ‖f u - f v‖ ≤ |u - v| := fun u hu v hv ↦ by
    dsimp only [f]
    rw [← map_sub, (isoFinSub1 n).norm_map]
    have hdist := hf₀_lip.dist_le_mul (isoFin1 u) hu (isoFin1 v) hv
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← map_sub,
      isoFin1.norm_map, Real.norm_eq_abs] at hdist
    exact hdist
  have hF_eq : F = {x : EuclideanSpace ℝ (Fin (n + 1)) | ∃ t ∈ D, x = insertCoord 0 t (f t)} := by
    rw [hF_eq₀]
    ext x
    constructor
    · rintro ⟨p, ⟨hpD, hpf⟩, rfl⟩
      refine ⟨isoFin1.symm p.fst, by simpa [D] using hpD, ?_⟩
      dsimp only [f]
      rw [isoFin1.apply_symm_apply, insertCoord_zero_eq_canonSplit_symm,
        isoFin1.apply_symm_apply]
      congr 1
      rcases p with ⟨⟨u, v⟩⟩
      change v = f₀ u at hpf
      subst hpf
      rfl
    · rintro ⟨t, htD, rfl⟩
      refine ⟨WithLp.toLp 2 (isoFin1 t, f₀ (isoFin1 t)), ⟨htD, rfl⟩, ?_⟩
      exact (insertCoord_zero_eq_canonSplit_symm t (f₀ (isoFin1 t))).symm
  have hS_prod' : ∀ x y : EuclideanSpace ℝ (Fin (n + 1)),
      sProd (Vᵀ * Λ * V) x y = sProd Λ (Matrix.toEuclideanLin V x) (Matrix.toEuclideanLin V y) :=
    fun x y ↦ by rw [← hS_congr]; exact hS_prod x y
  let Idx := {L : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) //
    IsoLineActive D f L ∧ (Matrix.toEuclideanLin V⁻¹ (insertCoord 0 1 L.1)) j ≠ 0}
  have hIdx_count : Countable Idx := by
    have : Countable {L | IsoLineActive D f L} := countable_isoLineActive hf_lip
    refine Function.Injective.countable
      (f := fun x : Idx ↦ (⟨x.1, x.2.1⟩ : {L | IsoLineActive D f L})) ?_
    intro a b h
    exact Subtype.ext (by simpa using congrArg Subtype.val h)
  have hIdx_ne : Nonempty Idx := by
    obtain ⟨y, hy, z, hz, hiso, hne_j⟩ := hne_iso
    rw [hS_congr] at hiso
    obtain ⟨L, hL, hj_ne, _⟩ :=
      exists_isoLine_of_isotropic_pair hV hF_eq hS_prod' j hy hz hiso hne_j
    exact ⟨⟨L, hL, hj_ne⟩⟩
  obtain ⟨α, hα_surj⟩ := exists_surjective_nat Idx
  let mkWitness : Idx → EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) × ℝ :=
    fun idx ↦
      let s := idx.2.1.2.choose
      let hst_rest := idx.2.1.2.choose_spec
      let t := hst_rest.choose
      let y₀ := Matrix.toEuclideanLin V⁻¹ (insertCoord 0 t (f t))
      let z₀ := Matrix.toEuclideanLin V⁻¹ (insertCoord 0 s (f s))
      if z₀ j < y₀ j then (y₀, z₀, s) else (z₀, y₀, t)
  let ySeq : ℕ → EuclideanSpace ℝ (Fin (n + 1)) := fun k ↦ (mkWitness (α k)).1
  let zSeq : ℕ → EuclideanSpace ℝ (Fin (n + 1)) := fun k ↦ (mkWitness (α k)).2.1
  let rSeq : ℕ → ℝ := fun k ↦ (mkWitness (α k)).2.2
  have hmem_G : ∀ s ∈ D, Matrix.toEuclideanLin V⁻¹ (insertCoord 0 s (f s)) ∈ G := fun s hsD ↦ by
    have hsF : insertCoord 0 s (f s) ∈ F := hF_eq ▸ ⟨s, hsD, rfl⟩
    obtain ⟨g, hgG, hg_eq⟩ := hsF
    have h := congrArg (Matrix.toEuclideanLin V⁻¹) hg_eq
    rw [inv_toEuclideanLin_apply hV] at h
    rwa [← h]
  have hwit_prop : ∀ k : ℕ, ySeq k ∈ G ∧ zSeq k ∈ G ∧ 0 < ySeq k j - zSeq k j ∧
      sProd S (ySeq k - zSeq k) (ySeq k - zSeq k) = 0 ∧
      (∃ c : ℝ, c ≠ 0 ∧
        ySeq k - zSeq k = c • Matrix.toEuclideanLin V⁻¹ (insertCoord 0 1 (α k).1.1)) ∧
      Matrix.toEuclideanLin V (zSeq k) =
        insertCoord 0 (rSeq k) ((α k).1.2 + rSeq k • (α k).1.1) := fun k ↦ by
    set idx := α k
    set s := idx.2.1.2.choose
    have hs_spec := idx.2.1.2.choose_spec
    set t := hs_spec.choose
    have ht_spec := hs_spec.choose_spec
    rcases ht_spec with ⟨hst, hsD, htD, hfs, hft⟩
    set y₀ := Matrix.toEuclideanLin V⁻¹ (insertCoord 0 t (f t))
    set z₀ := Matrix.toEuclideanLin V⁻¹ (insertCoord 0 s (f s))
    have hy₀G : y₀ ∈ G := hmem_G t htD
    have hz₀G : z₀ ∈ G := hmem_G s hsD
    have hV_diff : y₀ - z₀ =
        (t - s) • Matrix.toEuclideanLin V⁻¹ (insertCoord 0 1 idx.1.1) := by
      dsimp only [y₀, z₀]
      rw [← map_sub, ← insertCoord_sub, hfs, hft, add_sub_add_left_eq_sub, ← sub_smul,
        insertCoord_zero_smul_one, map_smul]
    have hiso₀ : sProd S (y₀ - z₀) (y₀ - z₀) = 0 := by
      rw [hS_prod, map_sub, toEuclideanLin_inv_apply hV, toEuclideanLin_inv_apply hV,
        sProd_canonDiagMatrix_one_sub_self]
      have hdiff : f t - f s = (t - s) • idx.1.1 := by
        rw [hfs, hft, add_sub_add_left_eq_sub, ← sub_smul]
      have hmul1 : (t - s) * ‖idx.1.1‖ = t - s :=
        (congrArg ((t - s) * ·) idx.2.1.1).trans (mul_one _)
      rw [hdiff, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hst.le), hmul1]
      ring
    have hj_ne₀ : y₀ j ≠ z₀ j := by
      intro heq
      have h0 : (y₀ - z₀) j = 0 := sub_eq_zero.mpr heq
      rw [hV_diff, PiLp.smul_apply, smul_eq_mul, mul_eq_zero] at h0
      rcases h0 with hts0 | hj0
      · exact hst.ne' (sub_eq_zero.mp hts0)
      · exact idx.2.2 hj0
    have hsProd_neg : ∀ w : EuclideanSpace ℝ (Fin (n + 1)),
        sProd S (-w) (-w) = sProd S w w := fun w ↦ by
      rw [sProd_def, map_neg, inner_neg_left, inner_neg_right, neg_neg, ← sProd_def]
    dsimp only [ySeq, zSeq, rSeq, mkWitness]
    change (if z₀ j < y₀ j then (y₀, z₀, s) else (z₀, y₀, t)).1 ∈ G ∧ _
    split_ifs with hlt
    · refine ⟨hy₀G, hz₀G, sub_pos.mpr hlt, hiso₀, ⟨t - s, sub_ne_zero.mpr hst.ne', hV_diff⟩, ?_⟩
      dsimp only [z₀]
      rw [toEuclideanLin_inv_apply hV, hfs]
    · have hgt : y₀ j < z₀ j := lt_of_le_of_ne (not_lt.mp hlt) hj_ne₀
      have hV_rev : z₀ - y₀ =
          (-(t - s)) • Matrix.toEuclideanLin V⁻¹ (insertCoord 0 1 idx.1.1) := by
        rw [show z₀ - y₀ = -(y₀ - z₀) by abel, hV_diff, neg_smul]
      have hiso_rev : sProd S (z₀ - y₀) (z₀ - y₀) = 0 := by
        rw [show z₀ - y₀ = -(y₀ - z₀) by abel, hsProd_neg, hiso₀]
      refine ⟨hz₀G, hy₀G, sub_pos.mpr hgt, hiso_rev,
        ⟨-(t - s), neg_ne_zero.mpr (sub_ne_zero.mpr hst.ne'), hV_rev⟩, ?_⟩
      dsimp only [y₀]
      rw [toEuclideanLin_inv_apply hV, hft]
  refine ⟨ySeq, zSeq, fun k ↦ ?_, fun x hx ↦ ?_⟩
  · exact ⟨(hwit_prop k).1, (hwit_prop k).2.1, (hwit_prop k).2.2.1, (hwit_prop k).2.2.2.1⟩
  · obtain ⟨_, y₁, hy₁_p, y₂, hy₂_p, hiso_y, hne_y⟩ := mem_barZeroCoordSingSet_iff.mp hx
    obtain ⟨hy₁G, hy₁_min⟩ := mem_sProj_iff.mp hy₁_p
    obtain ⟨hy₂G, hy₂_min⟩ := mem_sProj_iff.mp hy₂_p
    have hiso_y' : sProd (Vᵀ * Λ * V) (y₁ - y₂) (y₁ - y₂) = 0 := by
      rwa [← hS_congr]
    obtain ⟨L, hL, hj_ne, ⟨s₁, _, hs₁_eq⟩, ⟨s₂, _, hs₂_eq⟩⟩ :=
      exists_isoLine_of_isotropic_pair hV hF_eq hS_prod' j hy₁G hy₂G hiso_y' hne_y
    obtain ⟨k, hk_eq⟩ := hα_surj ⟨L, hL, hj_ne⟩
    obtain ⟨_, _, _, hiso_k, ⟨c, hc_ne, hdiff_k⟩, hz_k⟩ := hwit_prop k
    rw [hk_eq] at hdiff_k hz_k
    have hs_eq_min : sProd S (x - y₁) (x - y₁) = sProd S (x - y₂) (x - y₂) :=
      le_antisymm (hy₁_min y₂ hy₂G) (hy₂_min y₁ hy₁G)
    have hx_orth : sProd S (x - y₂) (y₁ - y₂) = 0 := by
      have hid := sProd_sub_self_eq hSymm (x - y₂) (y₁ - y₂)
      have hsub_xy : x - y₂ - (y₁ - y₂) = x - y₁ := by abel
      rw [hsub_xy, hs_eq_min, hiso_y] at hid
      linarith
    have hs₁₂_ne : s₁ - s₂ ≠ 0 := by
      intro h0
      have hV_eq : Matrix.toEuclideanLin V y₁ = Matrix.toEuclideanLin V y₂ := by
        rw [hs₁_eq, hs₂_eq, sub_eq_zero.mp h0]
      have hy_eq : y₁ = y₂ := by
        have h := congrArg (Matrix.toEuclideanLin V⁻¹) hV_eq
        rwa [inv_toEuclideanLin_apply hV, inv_toEuclideanLin_apply hV] at h
      exact hne_y (congrArg (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ z j) hy_eq)
    have hV_y₁₂ : y₁ - y₂ = (s₁ - s₂) • Matrix.toEuclideanLin V⁻¹ (insertCoord 0 1 L.1) := by
      have h1 : Matrix.toEuclideanLin V (y₁ - y₂) = (s₁ - s₂) • insertCoord 0 1 L.1 := by
        rw [map_sub, hs₁_eq, hs₂_eq, ← insertCoord_sub, add_sub_add_left_eq_sub, ← sub_smul,
          insertCoord_zero_smul_one]
      have h2 := congrArg (Matrix.toEuclideanLin V⁻¹) h1
      rwa [inv_toEuclideanLin_apply hV, map_smul] at h2
    have hV_y₂z : y₂ - zSeq k =
        (s₂ - rSeq k) • Matrix.toEuclideanLin V⁻¹ (insertCoord 0 1 L.1) := by
      have h1 : Matrix.toEuclideanLin V (y₂ - zSeq k) =
          (s₂ - rSeq k) • insertCoord 0 1 L.1 := by
        rw [map_sub, hs₂_eq, hz_k, ← insertCoord_sub, add_sub_add_left_eq_sub, ← sub_smul,
          insertCoord_zero_smul_one]
      have h2 := congrArg (Matrix.toEuclideanLin V⁻¹) h1
      rwa [inv_toEuclideanLin_apply hV, map_smul] at h2
    have hv_eq : Matrix.toEuclideanLin V⁻¹ (insertCoord 0 1 L.1) =
        c⁻¹ • (ySeq k - zSeq k) := by
      rw [hdiff_k, smul_smul, inv_mul_cancel₀ hc_ne, one_smul]
    have hxy₂_k : sProd S (x - y₂) (ySeq k - zSeq k) = 0 := by
      rw [hV_y₁₂, hv_eq, smul_smul, sProd_smul_right, mul_eq_zero] at hx_orth
      rcases hx_orth with hmul0 | h0
      · exact absurd hmul0 (mul_ne_zero hs₁₂_ne (inv_ne_zero hc_ne))
      · exact h0
    have hy₂z_k : sProd S (y₂ - zSeq k) (ySeq k - zSeq k) = 0 := by
      rw [hV_y₂z, hv_eq, smul_smul, sProd_smul_left, hiso_k, mul_zero]
    refine Set.mem_iUnion.mpr ⟨k, ?_⟩
    change sProd S (x - zSeq k) (ySeq k - zSeq k) = 0
    rw [show x - zSeq k = (x - y₂) + (y₂ - zSeq k) by abel, sProd_add_left, hxy₂_k, hy₂z_k,
      add_zero]

/-- Repaired countable `S`-isotropic hyperplane covering of `\overline{Σ}^j_0(P_G)` for
Lorentzian index `m = 1` with explicit nonempty domain-interior hypothesis. -/
theorem theorem_6_repaired {n : ℕ}
    {S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hS : IsPseudoEuclideanMatrix (n + 1) 1 S)
    {G : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hG : IsSMonotoneSet S G)
    (_hne : (interior {x | fitzpatrickS S G x ≠ ⊤}).Nonempty) (j : Fin (n + 1))
    (hne_iso : ∃ y ∈ G, ∃ z ∈ G, sProd S (y - z) (y - z) = 0 ∧ y j ≠ z j) :
    ∃ ySeq zSeq : ℕ → EuclideanSpace ℝ (Fin (n + 1)),
      (∀ k, ySeq k ∈ G ∧ zSeq k ∈ G ∧ 0 < ySeq k j - zSeq k j ∧
        sProd S (ySeq k - zSeq k) (ySeq k - zSeq k) = 0) ∧
      barZeroCoordSingSet j S G ⊆ ⋃ k, {x | sProd S (x - zSeq k) (ySeq k - zSeq k) = 0} :=
  theorem_6_repaired_unconditional hS hG j hne_iso

/-! ### Case-1 Counterexample for literal `th:6` -/

/-- Counterexample refuting the literal universal formulation of the index-`1` isotropic
hyperplane covering theorem without assuming `G` admits an `S`-isotropic pair with distinct
`j`-th coordinates. -/
theorem literal_th6_false :
    ¬ ∀ (n : ℕ) (S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
      (G : Set (EuclideanSpace ℝ (Fin (n + 1)))) (j : Fin (n + 1)),
      IsPseudoEuclideanMatrix (n + 1) 1 S → IsSMonotoneSet S G →
      (interior {x | fitzpatrickS S G x ≠ ⊤}).Nonempty →
      ∃ ySeq zSeq : ℕ → EuclideanSpace ℝ (Fin (n + 1)),
        (∀ k, ySeq k ∈ G ∧ zSeq k ∈ G ∧ 0 < ySeq k j - zSeq k j ∧
          sProd S (ySeq k - zSeq k) (ySeq k - zSeq k) = 0) ∧
        barZeroCoordSingSet j S G ⊆
          ⋃ k, {x | sProd S (x - zSeq k) (ySeq k - zSeq k) = 0} := by
  intro H
  obtain ⟨hS, hG, hne⟩ := canonLine_witness_valid
  obtain ⟨ySeq, zSeq, hseq, _⟩ := H 1 (canonDiagMatrix 2 1)
    {x : EuclideanSpace ℝ (Fin 2) | x 1 = 0} 1 hS hG hne
  obtain ⟨hy0, hz0, hlt, _⟩ := hseq 0
  have hy1 : ySeq 0 1 = 0 := hy0
  have hz1 : zSeq 0 1 = 0 := hz0
  linarith

/-! ### Unconditional planar standard-form example (`ex:3`) -/

private lemma sProd_stdFormMatrix1 (x y : EuclideanSpace ℝ (Fin 2)) :
    sProd (stdFormMatrix 1) x y = x 0 * y 1 + x 1 * y 0 := by
  rw [stdFormMatrix_sProd 1]
  simp

private lemma sProd_stdFormMatrix1_self (x : EuclideanSpace ℝ (Fin 2)) :
    sProd (stdFormMatrix 1) x x = 2 * x 0 * x 1 := by
  rw [sProd_stdFormMatrix1]
  ring

private lemma box_subset_dom_ordered {G : Set (EuclideanSpace ℝ (Fin 2))}
    (hMono : ∀ x ∈ G, ∀ y ∈ G, 0 ≤ sProd (stdFormMatrix 1) (x - y) (x - y))
    {y z : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ G) (hz : z ∈ G)
    (h0 : z 0 < y 0) (h1 : z 1 < y 1) :
    {x : EuclideanSpace ℝ (Fin 2) | z 0 < x 0 ∧ x 0 < y 0 ∧ z 1 < x 1 ∧ x 1 < y 1} ⊆
      {x | fitzpatrickS (stdFormMatrix 1) G x ≠ ⊤} := by
  intro x ⟨hx0_low, hx0_high, hx1_low, hx1_high⟩
  have hbound : fitzpatrickS (stdFormMatrix 1) G x ≤
      ((x 0 * x 1 + (y 0 - z 0) * (y 1 - z 1) : ℝ) : EReal) := by
    rw [fitzpatrickS_def]
    refine iSup₂_le fun w hw ↦ EReal.coe_le_coe_iff.mpr ?_
    have hspec : sProd (stdFormMatrix 1) x w - (1 / 2 : ℝ) * sProd (stdFormMatrix 1) w w =
        x 0 * x 1 - (w 0 - x 0) * (w 1 - x 1) := by
      rw [sProd_stdFormMatrix1, sProd_stdFormMatrix1_self]
      ring
    rw [hspec]
    have hmz : 0 ≤ (w 0 - z 0) * (w 1 - z 1) := by
      have hm := hMono w hw z hz
      rw [sProd_stdFormMatrix1_self] at hm
      change 0 ≤ 2 * (w 0 - z 0) * (w 1 - z 1) at hm
      linarith
    have hmy : 0 ≤ (w 0 - y 0) * (w 1 - y 1) := by
      have hm := hMono w hw y hy
      rw [sProd_stdFormMatrix1_self] at hm
      change 0 ≤ 2 * (w 0 - y 0) * (w 1 - y 1) at hm
      linarith
    have hbox_prod : -(w 0 - x 0) * (w 1 - x 1) ≤ (y 0 - z 0) * (y 1 - z 1) := by
      rcases le_or_gt (w 0) (x 0) with hle0 | hgt0 <;>
        rcases le_or_gt (w 1) (x 1) with hle1 | hgt1
      · have hp : 0 ≤ (x 0 - w 0) * (x 1 - w 1) :=
          mul_nonneg (sub_nonneg.mpr hle0) (sub_nonneg.mpr hle1)
        have hpos : 0 ≤ (y 0 - z 0) * (y 1 - z 1) :=
          mul_nonneg (sub_pos.mpr h0).le (sub_pos.mpr h1).le
        linarith [show -(w 0 - x 0) * (w 1 - x 1) = -(x 0 - w 0) * (x 1 - w 1) by ring]
      · have hw1_le : w 1 ≤ y 1 := by
          have hwy0 : w 0 - y 0 < 0 := sub_lt_zero.mpr (hle0.trans_lt hx0_high)
          exact sub_nonpos.mp (nonpos_of_mul_nonneg_right hmy hwy0)
        have hz0_le : z 0 ≤ w 0 := by
          have hwz1 : 0 < w 1 - z 1 := sub_pos.mpr (hx1_low.trans hgt1)
          exact sub_nonneg.mp (nonneg_of_mul_nonneg_left hmz hwz1)
        have hle_prod := mul_le_mul (show x 0 - w 0 ≤ y 0 - z 0 by linarith)
          (show w 1 - x 1 ≤ y 1 - z 1 by linarith) (sub_pos.mpr hgt1).le
          (sub_pos.mpr h0).le
        linarith [show -(w 0 - x 0) * (w 1 - x 1) = (x 0 - w 0) * (w 1 - x 1) by ring]
      · have hz1_le : z 1 ≤ w 1 := by
          have hwz0 : 0 < w 0 - z 0 := sub_pos.mpr (hx0_low.trans hgt0)
          exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hmz hwz0)
        have hw0_le : w 0 ≤ y 0 := by
          have hwy1 : w 1 - y 1 < 0 := sub_lt_zero.mpr (hle1.trans_lt hx1_high)
          exact sub_nonpos.mp (nonpos_of_mul_nonneg_left hmy hwy1)
        have hle_prod := mul_le_mul (show w 0 - x 0 ≤ y 0 - z 0 by linarith)
          (show x 1 - w 1 ≤ y 1 - z 1 by linarith) (sub_nonneg.mpr hle1)
          (sub_pos.mpr h0).le
        nlinarith [show -(w 0 - x 0) * (w 1 - x 1) = (w 0 - x 0) * (x 1 - w 1) by ring]
      · have hp : 0 ≤ (w 0 - x 0) * (w 1 - x 1) :=
          mul_nonneg (sub_pos.mpr hgt0).le (sub_pos.mpr hgt1).le
        have hpos : 0 ≤ (y 0 - z 0) * (y 1 - z 1) :=
          mul_nonneg (sub_pos.mpr h0).le (sub_pos.mpr h1).le
        linarith
    linarith
  exact ne_top_of_lt (lt_of_le_of_lt hbound (EReal.coe_lt_top _))

/-- Whenever a closed `stdFormMatrix 1`-monotone set `G ⊆ ℝ²` admits a strictly positive pair
`0 < S(y - z, y - z)`, the entire open coordinate rectangle between `y` and `z` lies in
`interior (dom ψ_G)`. -/
theorem stdFormMatrix1_box_subset_dom {G : Set (EuclideanSpace ℝ (Fin 2))}
    (hG : IsSMonotoneSet (stdFormMatrix 1) G)
    {y z : EuclideanSpace ℝ (Fin 2)} (hy : y ∈ G) (hz : z ∈ G)
    (hpos : 0 < sProd (stdFormMatrix 1) (y - z) (y - z)) :
    {x : EuclideanSpace ℝ (Fin 2) |
      min (y 0) (z 0) < x 0 ∧ x 0 < max (y 0) (z 0) ∧
      min (y 1) (z 1) < x 1 ∧ x 1 < max (y 1) (z 1)} ⊆
      interior {x | fitzpatrickS (stdFormMatrix 1) G x ≠ ⊤} := by
  obtain ⟨_, _, hMono⟩ := (isSMonotoneSet_def (stdFormMatrix 1) G).mp hG
  rw [sProd_stdFormMatrix1_self] at hpos
  have hmul : 0 < (y 0 - z 0) * (y 1 - z 1) := by
    change 0 < 2 * (y 0 - z 0) * (y 1 - z 1) at hpos
    linarith
  set B : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x | min (y 0) (z 0) < x 0 ∧ x 0 < max (y 0) (z 0) ∧
      min (y 1) (z 1) < x 1 ∧ x 1 < max (y 1) (z 1)}
  have hB_open : IsOpen B := by
    have hc0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
      PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
    have hc1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
      PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
    dsimp only [B]
    exact (isOpen_lt continuous_const hc0).inter ((isOpen_lt hc0 continuous_const).inter
      ((isOpen_lt continuous_const hc1).inter (isOpen_lt hc1 continuous_const)))
  refine interior_maximal ?_ hB_open
  rcases mul_pos_iff.mp hmul with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · have h0' : z 0 < y 0 := sub_pos.mp h0
    have h1' : z 1 < y 1 := sub_pos.mp h1
    have hsub := box_subset_dom_ordered hMono hy hz h0' h1'
    intro x hx
    exact hsub ⟨(min_eq_right h0'.le).symm ▸ hx.1, (max_eq_left h0'.le).symm ▸ hx.2.1,
      (min_eq_right h1'.le).symm ▸ hx.2.2.1, (max_eq_left h1'.le).symm ▸ hx.2.2.2⟩
  · have h0' : y 0 < z 0 := sub_lt_zero.mp h0
    have h1' : y 1 < z 1 := sub_lt_zero.mp h1
    have hsub := box_subset_dom_ordered hMono hz hy h0' h1'
    intro x hx
    exact hsub ⟨(min_eq_left h0'.le).symm ▸ hx.1, (max_eq_right h0'.le).symm ▸ hx.2.1,
      (min_eq_left h1'.le).symm ▸ hx.2.2.1, (max_eq_right h1'.le).symm ▸ hx.2.2.2⟩

/-- For any `stdFormMatrix 1`-monotone set `G ⊆ ℝ²` admitting a pair with `0 < S(y - z, y - z)`,
the domain interior `interior (dom ψ_G)` is unconditionally nonempty. -/
theorem stdFormMatrix1_nonempty_interior_of_exists_pos
    {G : Set (EuclideanSpace ℝ (Fin 2))} (hG : IsSMonotoneSet (stdFormMatrix 1) G)
    (hpos : ∃ y ∈ G, ∃ z ∈ G, 0 < sProd (stdFormMatrix 1) (y - z) (y - z)) :
    (interior {x | fitzpatrickS (stdFormMatrix 1) G x ≠ ⊤}).Nonempty := by
  obtain ⟨y, hy, z, hz, hpos'⟩ := hpos
  have hsub := stdFormMatrix1_box_subset_dom hG hy hz hpos'
  have hpos_mul : 0 < (y 0 - z 0) * (y 1 - z 1) := by
    rw [sProd_stdFormMatrix1_self] at hpos'
    change 0 < 2 * (y 0 - z 0) * (y 1 - z 1) at hpos'
    linarith
  have hmm : ∀ a b : ℝ, a ≠ b → min a b < (a + b) / 2 ∧ (a + b) / 2 < max a b := fun a b hab ↦ by
    rcases lt_or_gt_of_ne hab with h | h
    · rw [min_eq_left h.le, max_eq_right h.le]; exact ⟨by linarith, by linarith⟩
    · rw [min_eq_right h.le, max_eq_left h.le]; exact ⟨by linarith, by linarith⟩
  have h0 := hmm (y 0) (z 0) fun h ↦ by simp [h] at hpos_mul
  have h1 := hmm (y 1) (z 1) fun h ↦ by simp [h] at hpos_mul
  set mid : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • (y + z)
  have hm0 : mid 0 = (y 0 + z 0) / 2 := by
    dsimp only [mid]; simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]; ring
  have hm1 : mid 1 = (y 1 + z 1) / 2 := by
    dsimp only [mid]; simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]; ring
  exact ⟨mid, hsub ⟨hm0 ▸ h0.1, hm0 ▸ h0.2, hm1 ▸ h1.1, hm1 ▸ h1.2⟩⟩

private lemma deriv_comp_isoFin1_eq {g : EuclideanSpace ℝ (Fin 1) → ℝ} {t : ℝ}
    (hg_diff : DifferentiableAt ℝ (fun r ↦ g (isoFin1 r)) t) :
    DifferentiableAt ℝ g (isoFin1 t) ∧
      deriv (fun r ↦ g (isoFin1 r)) t = gradient g (isoFin1 t) 0 := by
  have hg_at : DifferentiableAt ℝ g (isoFin1 t) := by
    have heq : (fun u ↦ (fun r ↦ g (isoFin1 r)) (isoFin1.symm u)) = g := by
      ext u; simp
    have hcomp := hg_diff.comp (isoFin1 t) (isoFin1.symm.differentiableAt (x := isoFin1 t))
    simpa [Function.comp_def, heq, isoFin1.symm_apply_apply] using hcomp
  refine ⟨hg_at, ?_⟩
  have hgrad := hg_at.hasGradientAt
  have hfderiv : HasFDerivAt (fun r ↦ g (isoFin1 r))
      ((InnerProductSpace.toDual ℝ _ (gradient g (isoFin1 t))).comp
        isoFin1.toContinuousLinearMap) t :=
    (hasGradientAt_iff_hasFDerivAt.mp hgrad).comp t (isoFin1.hasFDerivAt (x := t))
  have hderiv : HasDerivAt (fun r ↦ g (isoFin1 r)) (gradient g (isoFin1 t) 0) t := by
    have h1 := hfderiv.hasDerivAt
    have hval : ((InnerProductSpace.toDual ℝ _ (gradient g (isoFin1 t))).comp
        isoFin1.toContinuousLinearMap) 1 = gradient g (isoFin1 t) 0 := by
      change ⟪gradient g (isoFin1 t), isoFin1 1⟫_ℝ = gradient g (isoFin1 t) 0
      rw [PiLp.inner_apply]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
        RCLike.inner_apply, conj_trivial]
      change (1 : ℝ) * gradient g (isoFin1 t) 0 = gradient g (isoFin1 t) 0
      ring
    rwa [hval] at h1
  exact hderiv.deriv

private lemma toEuclideanLin_stdFormMatrix1_apply (x : EuclideanSpace ℝ (Fin 2)) :
    (Matrix.toEuclideanLin (stdFormMatrix 1) x) 0 = x 1 ∧
      (Matrix.toEuclideanLin (stdFormMatrix 1) x) 1 = x 0 := by
  constructor <;>
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, stdFormMatrix_apply]

private lemma dropCoord_zero_toEuclideanLin_stdFormMatrix1 (x : EuclideanSpace ℝ (Fin 2)) :
    dropCoord 0 (Matrix.toEuclideanLin (stdFormMatrix 1) x) = isoFin1 (x 0) := by
  ext i
  obtain rfl := Subsingleton.elim i 0
  rw [dropCoord_apply]
  exact (toEuclideanLin_stdFormMatrix1_apply x).2

/-- Unconditional planar standard-form singular decomposition: for any closed nonempty
`stdFormMatrix 1`-monotone set `G ⊆ ℝ²`, `posSingSet` agrees with both coordinate positive
singular sets, is covered by countably many difference-of-convex graphs with uniformly bounded
positive slope differences `ε k ≤ g₁' - g₂' ≤ (ε k)⁻¹`, and each `barZeroCoordSingSet j` is
covered by countably many horizontal or vertical lines. -/
theorem example_3 {G : Set (EuclideanSpace ℝ (Fin 2))}
    (hG : IsSMonotoneSet (stdFormMatrix 1) G) :
    (posSingSet (stdFormMatrix 1) G = posCoordSingSet 0 (stdFormMatrix 1) G ∧
      posSingSet (stdFormMatrix 1) G = posCoordSingSet 1 (stdFormMatrix 1) G) ∧
    (∃ (g₁ g₂ : ℕ → ℝ → ℝ) (ε : ℕ → ℝ),
      (∀ k, ConvexOn ℝ Set.univ (g₁ k) ∧ ConvexOn ℝ Set.univ (g₂ k) ∧ 0 < ε k ∧
        ∀ t, DifferentiableAt ℝ (g₁ k) t → DifferentiableAt ℝ (g₂ k) t →
          ε k ≤ deriv (g₁ k) t - deriv (g₂ k) t ∧
          deriv (g₁ k) t - deriv (g₂ k) t ≤ (ε k)⁻¹) ∧
      posSingSet (stdFormMatrix 1) G ⊆
        ⋃ k, {x | x 1 = g₂ k (x 0) - g₁ k (x 0)}) ∧
    (∃ (x₁ x₂ : ℕ → ℝ),
      barZeroCoordSingSet 0 (stdFormMatrix 1) G ⊆ ⋃ k, {x | x 1 = x₂ k} ∧
      barZeroCoordSingSet 1 (stdFormMatrix 1) G ⊆ ⋃ k, {x | x 0 = x₁ k}) := by
  let S := stdFormMatrix 1
  have hS : IsPseudoEuclideanMatrix 2 1 S := stdFormMatrix_isPseudoEuclidean 1
  have hpart1 : posSingSet S G = posCoordSingSet 0 S G ∧
      posSingSet S G = posCoordSingSet 1 S G := by
    have hcoord : ∀ j : Fin 2, posSingSet S G = posCoordSingSet j S G := fun j ↦ by
      ext x
      simp only [mem_posSingSet_iff, mem_posCoordSingSet_iff]
      refine and_congr_right fun _ ↦ ⟨?_, fun ⟨y₁, hy₁, y₂, hy₂, hpos, _⟩ ↦
        ⟨y₁, hy₁, y₂, hy₂, hpos⟩⟩
      rintro ⟨y₁, hy₁, y₂, hy₂, hpos⟩
      rw [sProd_stdFormMatrix1_self] at hpos
      have hmul : 0 < (y₁ 0 - y₂ 0) * (y₁ 1 - y₂ 1) := by
        change 0 < 2 * (y₁ 0 - y₂ 0) * (y₁ 1 - y₂ 1) at hpos
        linarith
      have hne_j : y₁ j ≠ y₂ j := by
        intro heq
        fin_cases j
        · change y₁ 0 = y₂ 0 at heq; rw [heq] at hmul; simp at hmul
        · change y₁ 1 = y₂ 1 at heq; rw [heq] at hmul; simp at hmul
      exact ⟨y₁, hy₁, y₂, hy₂, by rw [sProd_stdFormMatrix1_self]; exact hpos, hne_j⟩
    exact ⟨hcoord 0, hcoord 1⟩
  have hpart2 : ∃ (g₁ g₂ : ℕ → ℝ → ℝ) (ε : ℕ → ℝ),
      (∀ k, ConvexOn ℝ Set.univ (g₁ k) ∧ ConvexOn ℝ Set.univ (g₂ k) ∧ 0 < ε k ∧
        ∀ t, DifferentiableAt ℝ (g₁ k) t → DifferentiableAt ℝ (g₂ k) t →
          ε k ≤ deriv (g₁ k) t - deriv (g₂ k) t ∧
          deriv (g₁ k) t - deriv (g₂ k) t ≤ (ε k)⁻¹) ∧
      posSingSet S G ⊆ ⋃ k, {x | x 1 = g₂ k (x 0) - g₁ k (x 0)} := by
    by_cases hpos_ex : ∃ y₁ ∈ G, ∃ y₂ ∈ G, 0 < sProd S (y₁ - y₂) (y₁ - y₂)
    · have hne_int := stdFormMatrix1_nonempty_interior_of_exists_pos hG hpos_ex
      have hne_pos : ∃ y₁ ∈ G, ∃ y₂ ∈ G, 0 < sProd S (y₁ - y₂) (y₁ - y₂) ∧ y₁ 0 ≠ y₂ 0 := by
        obtain ⟨y₁, hy₁, y₂, hy₂, hpos⟩ := hpos_ex
        have hmul : 0 < (y₁ 0 - y₂ 0) * (y₁ 1 - y₂ 1) := by
          rw [sProd_stdFormMatrix1_self] at hpos
          change 0 < 2 * (y₁ 0 - y₂ 0) * (y₁ 1 - y₂ 1) at hpos
          linarith
        exact ⟨y₁, hy₁, y₂, hy₂, hpos, fun heq ↦ by simp [heq] at hmul⟩
      obtain ⟨C, h, hC_props, hcov⟩ :=
        theorem_4_repaired hS hG hne_int 0 hne_pos zero_lt_one
      choose G₁ G₂ hG_decomp using fun k ↦ mem_ccSurfaceFamily_iff.mp (hC_props k).2.2.2.2.2
      have hresc_comp : ∀ k, IsCompact (rescaleSet 0 (C k)) := fun k ↦ by
        rw [rescaleSet_def]
        refine (hC_props k).1.image_of_continuousOn ?_
        intro y hy
        have hy0 : (y 0) ≠ 0 := ((hC_props k).2.2.2.1 y hy).1.ne'
        have hc0 : ContinuousAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) y :=
          (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).continuousAt
        exact (hc0.inv₀ hy0).smul continuousAt_id |>.continuousWithinAt
      have hresc_ne : ∀ k, (rescaleSet 0 (C k)).Nonempty := fun k ↦ by
        rw [rescaleSet_def]; exact (hC_props k).2.1.image _
      have hresc_pos : ∀ k, ∀ w ∈ rescaleSet 0 (C k), 0 < w 1 := fun k w hw ↦ by
        obtain ⟨y, hyC, rfl⟩ := mem_rescaleSet_iff.mp hw
        obtain ⟨hy0, hyS⟩ := (hC_props k).2.2.2.1 y hyC
        rw [sProd_stdFormMatrix1_self] at hyS
        have hy1 : 0 < y 1 := by nlinarith
        change 0 < (y 0)⁻¹ * y 1
        exact mul_pos (inv_pos.mpr hy0) hy1
      have hminmax : ∀ k : ℕ, ∃ m M : ℝ, 0 < m ∧ m ≤ M ∧
          ∀ w ∈ rescaleSet 0 (C k), m ≤ w 1 ∧ w 1 ≤ M := fun k ↦ by
        have hc1 : ContinuousOn (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) (rescaleSet 0 (C k)) :=
          (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).continuousOn
        obtain ⟨w_min, hw_min_mem, hw_min⟩ :=
          (hresc_comp k).exists_isMinOn (hresc_ne k) hc1
        obtain ⟨w_max, hw_max_mem, hw_max⟩ :=
          (hresc_comp k).exists_isMaxOn (hresc_ne k) hc1
        exact ⟨w_min 1, w_max 1, hresc_pos k w_min hw_min_mem, hw_min hw_max_mem,
          fun w hw ↦ ⟨hw_min hw, hw_max hw⟩⟩
      choose mFn MFn hm_pos hm_le_M hbounds using hminmax
      let g₁ : ℕ → ℝ → ℝ := fun k t ↦ G₁ k (isoFin1 t)
      let g₂ : ℕ → ℝ → ℝ := fun k t ↦ G₂ k (isoFin1 t)
      let ε : ℕ → ℝ := fun k ↦ min (mFn k) (MFn k)⁻¹
      refine ⟨g₁, g₂, ε, fun k ↦ ?_, fun x hx ↦ ?_⟩
      · obtain ⟨hG₁_conv, _, hG₂_conv, _, _, hgrad_mem⟩ :=
          (hasCCDecompWith_def 0 (rescaleSet 0 (C k)) (h k) (G₁ k) (G₂ k)).mp (hG_decomp k)
        have hg₁_conv : ConvexOn ℝ Set.univ (g₁ k) := by
          refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
          have hcomb : isoFin1 (a * u + b * v) = a • isoFin1 u + b • isoFin1 v := by
            rw [map_add, ← smul_eq_mul, ← smul_eq_mul, map_smul, map_smul]
          dsimp only [g₁, smul_eq_mul]
          rw [hcomb]
          exact hG₁_conv.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
        have hg₂_conv : ConvexOn ℝ Set.univ (g₂ k) := by
          refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
          have hcomb : isoFin1 (a * u + b * v) = a • isoFin1 u + b • isoFin1 v := by
            rw [map_add, ← smul_eq_mul, ← smul_eq_mul, map_smul, map_smul]
          dsimp only [g₂, smul_eq_mul]
          rw [hcomb]
          exact hG₂_conv.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
        have hM_pos : 0 < MFn k := (hm_pos k).trans_le (hm_le_M k)
        have hε_pos : 0 < ε k := lt_min (hm_pos k) (inv_pos.mpr hM_pos)
        refine ⟨hg₁_conv, hg₂_conv, hε_pos, fun t ht₁ ht₂ ↦ ?_⟩
        obtain ⟨hG₁_diff, hderiv₁⟩ := deriv_comp_isoFin1_eq ht₁
        obtain ⟨hG₂_diff, hderiv₂⟩ := deriv_comp_isoFin1_eq ht₂
        set z : EuclideanSpace ℝ (Fin 2) := insertCoord 0 0 (isoFin1 t)
        have hz_dom : dropCoord 0 z ∈ domGradReal (G₁ k) ∩ domGradReal (G₂ k) := by
          simpa [z] using And.intro (mem_domGradReal_iff.mpr hG₁_diff)
            (mem_domGradReal_iff.mpr hG₂_diff)
        have hw_mem := hgrad_mem z hz_dom
        have hgrad_z := (gradient_add_comp_dropCoord 0 (G₁ k) (G₂ k) z
          (by simpa [z] using hG₁_diff) (by simpa [z] using hG₂_diff)).2
        have hh_fun : h k = fun w ↦ w 0 + G₁ k (dropCoord 0 w) - G₂ k (dropCoord 0 w) :=
          funext (hasCCDecompWith_def 0 (rescaleSet 0 (C k)) (h k) (G₁ k) (G₂ k) |>.mp
            (hG_decomp k) |>.2.2.2.2.1)
        rw [hh_fun, hgrad_z] at hw_mem
        have hw1_eq : (insertCoord 0 1 (gradient (G₁ k) (dropCoord 0 z) -
            gradient (G₂ k) (dropCoord 0 z))) 1 = deriv (g₁ k) t - deriv (g₂ k) t := by
          have h10 : (1 : Fin 2) = (0 : Fin 2).succAbove 0 := rfl
          rw [h10, insertCoord_apply_succAbove]
          simp only [z, dropCoord_insertCoord, PiLp.sub_apply]
          rw [hderiv₁, hderiv₂]
        obtain ⟨hlow, hupp⟩ := hbounds k _ hw_mem
        rw [hw1_eq] at hlow hupp
        have hε_low : ε k ≤ deriv (g₁ k) t - deriv (g₂ k) t :=
          (min_le_left _ _).trans hlow
        have hε_upp : deriv (g₁ k) t - deriv (g₂ k) t ≤ (ε k)⁻¹ := by
          have hM_inv : MFn k ≤ (ε k)⁻¹ := by
            rw [← inv_inv (MFn k)]
            exact inv_anti₀ hε_pos (min_le_right _ _)
          exact hupp.trans hM_inv
        exact ⟨hε_low, hε_upp⟩
      · have hx0 : x ∈ posCoordSingSet 0 S G := hpart1.1 ▸ hx
        obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hcov hx0)
        refine Set.mem_iUnion.mpr ⟨k, ?_⟩
        have hh_eq := (hasCCDecompWith_def 0 (rescaleSet 0 (C k)) (h k) (G₁ k) (G₂ k) |>.mp
          (hG_decomp k)).2.2.2.2.1
        have hk' : h k (Matrix.toEuclideanLin S x) = 0 := hk
        rw [hh_eq, (toEuclideanLin_stdFormMatrix1_apply x).1,
          dropCoord_zero_toEuclideanLin_stdFormMatrix1 x] at hk'
        change x 1 = G₂ k (isoFin1 (x 0)) - G₁ k (isoFin1 (x 0))
        linarith
    · refine ⟨fun _ t ↦ t, fun _ _ ↦ 0, fun _ ↦ 1, fun k ↦ ?_, fun x hx ↦ ?_⟩
      · refine ⟨convexOn_id convex_univ, convexOn_const 0 convex_univ, zero_lt_one,
          fun t _ _ ↦ ?_⟩
        simp
      · obtain ⟨_, y₁, hy₁, y₂, hy₂, hpos⟩ := mem_posSingSet_iff.mp hx
        exact False.elim (hpos_ex ⟨y₁, (mem_sProj_iff.mp hy₁).1, y₂,
          (mem_sProj_iff.mp hy₂).1, hpos⟩)
  have hpart3 : ∃ (x₁ x₂ : ℕ → ℝ),
      barZeroCoordSingSet 0 S G ⊆ ⋃ k, {x | x 1 = x₂ k} ∧
      barZeroCoordSingSet 1 S G ⊆ ⋃ k, {x | x 0 = x₁ k} := by
    have hcov0 : ∃ x₂ : ℕ → ℝ, barZeroCoordSingSet 0 S G ⊆ ⋃ k, {x | x 1 = x₂ k} := by
      by_cases hne0 : ∃ y ∈ G, ∃ z ∈ G, sProd S (y - z) (y - z) = 0 ∧ y 0 ≠ z 0
      · obtain ⟨ySeq, zSeq, hseq, hcov⟩ := theorem_6_repaired_unconditional hS hG 0 hne0
        refine ⟨fun k ↦ zSeq k 1, fun x hx ↦ ?_⟩
        obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hcov hx)
        obtain ⟨_, _, hpos_j, hiso⟩ := hseq k
        rw [sProd_stdFormMatrix1_self] at hiso
        have hyz0 : ySeq k 0 - zSeq k 0 ≠ 0 := hpos_j.ne'
        have hyz1 : ySeq k 1 - zSeq k 1 = 0 := by
          have hm : 2 * (ySeq k 0 - zSeq k 0) * (ySeq k 1 - zSeq k 1) = 0 := hiso
          rcases mul_eq_zero.mp hm with h2 | h1
          · exact absurd (eq_zero_of_ne_zero_of_mul_left_eq_zero two_ne_zero h2) hyz0
          · exact h1
        have hk0 : sProd S (x - zSeq k) (ySeq k - zSeq k) = 0 := hk
        rw [sProd_stdFormMatrix1] at hk0
        change (x 0 - zSeq k 0) * (ySeq k 1 - zSeq k 1) +
          (x 1 - zSeq k 1) * (ySeq k 0 - zSeq k 0) = 0 at hk0
        rw [hyz1, mul_zero, zero_add, mul_eq_zero] at hk0
        rcases hk0 with hx1 | hy0
        · exact Set.mem_iUnion.mpr ⟨k, sub_eq_zero.mp hx1⟩
        · exact absurd hy0 hyz0
      · push Not at hne0
        refine ⟨fun _ ↦ 0, ?_⟩
        rw [theorem_6_empty_of_no_iso_pair S G 0 hne0]
        exact Set.empty_subset _
    have hcov1 : ∃ x₁ : ℕ → ℝ, barZeroCoordSingSet 1 S G ⊆ ⋃ k, {x | x 0 = x₁ k} := by
      by_cases hne1 : ∃ y ∈ G, ∃ z ∈ G, sProd S (y - z) (y - z) = 0 ∧ y 1 ≠ z 1
      · obtain ⟨ySeq, zSeq, hseq, hcov⟩ := theorem_6_repaired_unconditional hS hG 1 hne1
        refine ⟨fun k ↦ zSeq k 0, fun x hx ↦ ?_⟩
        obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hcov hx)
        obtain ⟨_, _, hpos_j, hiso⟩ := hseq k
        rw [sProd_stdFormMatrix1_self] at hiso
        have hyz1 : ySeq k 1 - zSeq k 1 ≠ 0 := hpos_j.ne'
        have hyz0 : ySeq k 0 - zSeq k 0 = 0 := by
          have hm : 2 * (ySeq k 0 - zSeq k 0) * (ySeq k 1 - zSeq k 1) = 0 := hiso
          rcases mul_eq_zero.mp hm with h2 | h1
          · exact eq_zero_of_ne_zero_of_mul_left_eq_zero two_ne_zero h2
          · exact absurd h1 hyz1
        have hk0 : sProd S (x - zSeq k) (ySeq k - zSeq k) = 0 := hk
        rw [sProd_stdFormMatrix1] at hk0
        change (x 0 - zSeq k 0) * (ySeq k 1 - zSeq k 1) +
          (x 1 - zSeq k 1) * (ySeq k 0 - zSeq k 0) = 0 at hk0
        rw [hyz0, mul_zero, add_zero, mul_eq_zero] at hk0
        rcases hk0 with hx0 | hy1
        · exact Set.mem_iUnion.mpr ⟨k, sub_eq_zero.mp hx0⟩
        · exact absurd hy1 hyz1
      · push Not at hne1
        refine ⟨fun _ ↦ 0, ?_⟩
        rw [theorem_6_empty_of_no_iso_pair S G 1 hne1]
        exact Set.empty_subset _
    obtain ⟨x₁, hx₁⟩ := hcov1
    obtain ⟨x₂, hx₂⟩ := hcov0
    exact ⟨x₁, x₂, hx₂, hx₁⟩
  exact ⟨hpart1, hpart2, hpart3⟩

/-! ### Joint non-vacuity witness -/

/-- Joint non-vacuity witness on `ℝ²` with `S = stdFormMatrix 1` and the compact `S`-monotone
set `G = ({0} × [-1, 0]) ∪ {(1, 1)}`: every hypothesis of the projection/singular-set theorems
holds simultaneously while `barZeroCoordSingSet 1 S G`, `posCoordSingSet 0 S G`,
`posCoordSingSet 1 S G`, and `coordSingSet 0 Set.univ (sClarkeSubdiff S (fitzpatrickS S G))`
are all nonempty. -/
theorem example_3_joint_nonvacuity :
    let S := stdFormMatrix 1
    let G : Set (EuclideanSpace ℝ (Fin 2)) :=
      {x | (x 0 = 0 ∧ x 1 ∈ Set.Icc (-1) 0) ∨ x = WithLp.toLp 2 ![1, 1]}
    IsPseudoEuclideanMatrix 2 1 S ∧
      IsSMonotoneSet S G ∧
      (interior {x | fitzpatrickS S G x ≠ ⊤}).Nonempty ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ barZeroCoordSingSet 1 S G ∧
      WithLp.toLp 2 ![1 / 2, 1 / 2] ∈ posCoordSingSet 0 S G ∩ posCoordSingSet 1 S G ∧
      WithLp.toLp 2 ![1 / 2, 1 / 2] ∈
        coordSingSet 0 Set.univ (sClarkeSubdiff S (fitzpatrickS S G)) := by
  intro S G
  have hS : IsPseudoEuclideanMatrix 2 1 S := stdFormMatrix_isPseudoEuclidean 1
  have hG_closed : IsClosed G := by
    have h1 : IsClosed {x : EuclideanSpace ℝ (Fin 2) | x 0 = 0 ∧ x 1 ∈ Set.Icc (-1) 0} :=
      (isClosed_eq (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0) continuous_const).inter
        (isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1))
    have h2 : IsClosed ({WithLp.toLp 2 ![1, 1]} : Set (EuclideanSpace ℝ (Fin 2))) :=
      isClosed_singleton
    exact h1.union h2
  have h0G : (0 : EuclideanSpace ℝ (Fin 2)) ∈ G := Or.inl ⟨rfl, by norm_num⟩
  have h1G : WithLp.toLp 2 ![1, 1] ∈ G := Or.inr rfl
  have hm1G : WithLp.toLp 2 ![0, -1] ∈ G := Or.inl ⟨by simp, by simp⟩
  have hG_mono : ∀ x ∈ G, ∀ y ∈ G, 0 ≤ sProd S (x - y) (x - y) := fun x hx y hy ↦ by
    rw [sProd_stdFormMatrix1_self]
    change 0 ≤ 2 * (x 0 - y 0) * (x 1 - y 1)
    rcases hx with ⟨hx0, hx1⟩ | rfl <;> rcases hy with ⟨hy0, hy1⟩ | rfl
    · simp [hx0, hy0]
    · have : x 1 ≤ 0 := hx1.2
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hx0]
      nlinarith
    · have : y 1 ≤ 0 := hy1.2
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hy0]
      nlinarith
    · simp
  have hG : IsSMonotoneSet S G := (isSMonotoneSet_def S G).mpr ⟨hG_closed, ⟨0, h0G⟩, hG_mono⟩
  have hdom_univ : {x : EuclideanSpace ℝ (Fin 2) | fitzpatrickS S G x ≠ ⊤} = Set.univ := by
    refine Set.eq_univ_iff_forall.mpr fun x ↦ ?_
    have hupp : fitzpatrickS S G x ≤ ((max |x 0| (x 0 + x 1 - 1) : ℝ) : EReal) := by
      rw [fitzpatrickS_def]
      refine iSup₂_le fun y hy ↦ EReal.coe_le_coe_iff.mpr ?_
      rw [sProd_stdFormMatrix1, sProd_stdFormMatrix1_self]
      rcases hy with ⟨hy0, hy1⟩ | rfl
      · rw [hy0]
        simp only [mul_zero, add_zero, zero_mul, sub_zero]
        have hle : x 0 * y 1 ≤ |x 0| := by
          have ha : |x 0 * y 1| ≤ |x 0| * 1 := by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨hy1.1, by linarith [hy1.2]⟩)
              (abs_nonneg _)
          exact (le_abs_self _).trans (by linarith)
        exact hle.trans (le_max_left _ _)
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        exact (by ring_nf : x 0 * 1 + x 1 * 1 - (1 / 2 : ℝ) * (2 * 1 * 1) = x 0 + x 1 - 1) ▸
          le_max_right _ _
    exact ne_top_of_lt (lt_of_le_of_lt hupp (EReal.coe_lt_top _))
  have hne_int : (interior {x | fitzpatrickS S G x ≠ ⊤}).Nonempty := by
    rw [hdom_univ, interior_univ]; exact Set.univ_nonempty
  have h0_proj : ∀ y ∈ G, (y = 0 ∨ y = WithLp.toLp 2 ![0, -1]) → y ∈ sProj S G 0 := by
    intro y hyG hy_cases
    refine mem_sProj_iff.mpr ⟨hyG, fun z hzG ↦ ?_⟩
    have hy0 : sProd S (0 - y) (0 - y) = 0 := by
      rw [sProd_stdFormMatrix1_self]
      rcases hy_cases with rfl | rfl <;> simp
    rw [hy0, sProd_stdFormMatrix1_self]
    rcases hzG with ⟨hz0, _⟩ | rfl
    · change 0 ≤ 2 * (0 - z 0) * (0 - z 1)
      simp [hz0]
    · simp
  have h0_bar : (0 : EuclideanSpace ℝ (Fin 2)) ∈ barZeroCoordSingSet 1 S G := by
    have hdom0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ multivaluedDom (sProj S G) :=
      mem_multivaluedDom_iff.mpr ⟨0, h0_proj 0 h0G (Or.inl rfl)⟩
    refine mem_barZeroCoordSingSet_iff.mpr ⟨hdom0,
      0, h0_proj 0 h0G (Or.inl rfl), WithLp.toLp 2 ![0, -1], h0_proj _ hm1G (Or.inr rfl),
      ?_, ?_⟩
    · rw [sProd_stdFormMatrix1_self]; simp
    · simp
  set p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 1 / 2]
  have hp_proj_min : ∀ z ∈ G, (1 / 2 : ℝ) ≤ sProd S (p - z) (p - z) := fun z hzG ↦ by
    rw [sProd_stdFormMatrix1_self]
    change (1 / 2 : ℝ) ≤ 2 * (p 0 - z 0) * (p 1 - z 1)
    rcases hzG with ⟨hz0, hz1⟩ | rfl
    · have hp0 : p 0 = 1 / 2 := by simp [p]
      have hp1 : p 1 = 1 / 2 := by simp [p]
      rw [hp0, hp1, hz0]
      linarith [hz1.2]
    · simp [p]; norm_num
  have h0_p : (0 : EuclideanSpace ℝ (Fin 2)) ∈ sProj S G p :=
    mem_sProj_iff.mpr ⟨h0G, fun z hzG ↦ by
      have hp0 : sProd S (p - 0) (p - 0) = 1 / 2 := by
        rw [sProd_stdFormMatrix1_self]; simp [p]
      rw [hp0]
      exact hp_proj_min z hzG⟩
  have h1_p : WithLp.toLp 2 ![1, 1] ∈ sProj S G p :=
    mem_sProj_iff.mpr ⟨h1G, fun z hzG ↦ by
      have hp1 : sProd S (p - WithLp.toLp 2 ![1, 1]) (p - WithLp.toLp 2 ![1, 1]) = 1 / 2 := by
        rw [sProd_stdFormMatrix1_self]; simp [p]; norm_num
      rw [hp1]
      exact hp_proj_min z hzG⟩
  have hne_01 : (0 : EuclideanSpace ℝ (Fin 2)) ≠ WithLp.toLp 2 ![1, 1] := fun h ↦ by
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) h
    simp at h0
  have hp_sing : p ∈ singSet (sProj S G) :=
    mem_singSet_iff.mpr ⟨⟨0, h0_p⟩, fun hsub ↦ hne_01 (hsub h0_p h1_p)⟩
  have hpos_01 : 0 < sProd S ((0 : EuclideanSpace ℝ (Fin 2)) - WithLp.toLp 2 ![1, 1])
      (0 - WithLp.toLp 2 ![1, 1]) := by
    rw [sProd_stdFormMatrix1_self]; simp
  have hp_pos : p ∈ posCoordSingSet 0 S G ∩ posCoordSingSet 1 S G := by
    refine ⟨mem_posCoordSingSet_iff.mpr ⟨hp_sing, 0, h0_p, WithLp.toLp 2 ![1, 1], h1_p,
      hpos_01, by simp⟩, mem_posCoordSingSet_iff.mpr ⟨hp_sing, 0, h0_p, WithLp.toLp 2 ![1, 1],
      h1_p, hpos_01, by simp⟩⟩
  have hp_clarke : p ∈ coordSingSet 0 Set.univ (sClarkeSubdiff S (fitzpatrickS S G)) := by
    obtain ⟨hSymm, hDet, _⟩ := (isPseudoEuclideanMatrix_def 2 1 S).mp hS
    obtain ⟨hconv, _, hbot⟩ := fitzpatrickS_convex_lsc_ne_bot S ⟨0, h0G⟩
    have hp_int : p ∈ interior {x | fitzpatrickS S G x ≠ ⊤} := by
      rw [hdom_univ, interior_univ]; trivial
    have hsub_eq : sClarkeSubdiff S (fitzpatrickS S G) p = sSubdiff S (fitzpatrickS S G) p := by
      ext y
      rw [mem_sClarkeSubdiff_iff, mem_sSubdiff_iff,
        clarkeConvexSubdiff_eq_subdifferential_of_mem_interior hconv hbot hp_int]
    have hproj_eq := sProj_eq_sSubdiff_inter hSymm hDet hG_mono p
    have h0_c : (0 : EuclideanSpace ℝ (Fin 2)) ∈ sClarkeSubdiff S (fitzpatrickS S G) p := by
      rw [hsub_eq]; rw [hproj_eq] at h0_p; exact h0_p.1
    have h1_c : WithLp.toLp 2 ![1, 1] ∈ sClarkeSubdiff S (fitzpatrickS S G) p := by
      rw [hsub_eq]; rw [hproj_eq] at h1_p; exact h1_p.1
    exact mem_coordSingSet_iff.mpr ⟨⟨0, h0_c⟩, 0, ⟨h0_c, trivial⟩,
      WithLp.toLp 2 ![1, 1], ⟨h1_c, trivial⟩, by simp⟩
  exact ⟨hS, hG, hne_int, h0_bar, hp_pos, hp_clarke⟩

end

end Papers.arxiv_2212_09954
