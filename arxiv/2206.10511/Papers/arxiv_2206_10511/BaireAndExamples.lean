module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dawoud Ahmadi Dastjerdi, Mahdi Aghaee,
   "Shift limits of a non-autonomous system", arXiv:2206.10511,
   https://arxiv.org/abs/2206.10511. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Topology.Baire.Lemmas
public import Papers.arxiv_2206_10511.SpecificationShadowing

import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Baire Dichotomy and Circle Generalized IFS Examples

Formalization of Examples 3.10 and 3.14 and Proposition 3.13 of Section 3
(`\label{Sp and shadowing}`) of Dawoud Ahmadi Dastjerdi and Mahdi Aghaee,
*Shift limits of a non-autonomous system* (`arXiv:2206.10511`):

1. **Example 3.10 (Doubling and identity on the unit circle)**:
   `doublingIdMaps`, `not_hasShadowingAlong_doublingIdMaps_one` (failure of shadowing along
   sequences terminating in `1^∞`), and `hasShadowingAlong_doublingIdMaps_zero` (shadowing along
   sequences terminating in `0^∞`).
2. **Proposition 3.13 (Baire dichotomy for property loci)**:
   `residual_isTransitivePt` (generic transitive points in an irreducible subshift over a finite
   alphabet), `GeneralizedIFS.IsSurjective.eq_univ_or_isMeagre_propertyLocus_of_ne_ssp`, and
   `GeneralizedIFS.IsSurjective.eq_univ_or_isMeagre_propertyLocus_of_dense_periodicPts`.
3. **Example 3.14 (Identity and doubling on the unit circle)**:
   `idDoublingMaps`, `isExactAlong_idDoublingMaps_of_isTransitivePt`,
   `isMixingAlong_idDoublingMaps_of_isTransitivePt`,
   `not_isMixingAlong_idDoublingMaps_false`, and `not_isExactAlong_idDoublingMaps_false`.

## Source correspondence

* `main.tex` (`arXiv:2206.10511`, Section 3):
  Example 3.10, `\label{prop all3}` (Proposition 3.13), and Example 3.14.
-/

@[expose] public section

noncomputable section

open Filter Function Set SymbolicDynamics.FullShift Topology
open scoped Topology

namespace Papers.arxiv_2206_10511

/-! ### 1. Example 3.10: Doubling and identity on the unit circle -/

section Example3_10

/-- The generating family `{f₀, f₁}` on `AddCircle (1 : ℝ)` of Example 3.10, where `f₀(x) = 2x`
and `f₁(x) = x`. -/
def doublingIdMaps : Fin 2 → AddCircle (1 : ℝ) → AddCircle (1 : ℝ)
  | 0 => fun x ↦ (2 : ℕ) • x
  | 1 => id

private lemma coe_add_intCast (x : ℝ) (n : ℤ) :
    ((x + (n : ℝ) : ℝ) : AddCircle (1 : ℝ)) = (x : AddCircle (1 : ℝ)) := by
  rw [AddCircle.coe_add, ← mul_one (n : ℝ), ← zsmul_eq_mul, AddCircle.coe_zsmul,
    AddCircle.coe_period, smul_zero, add_zero]

private lemma coe_nsmul_mul (k : ℕ) (x : ℝ) :
    (k : ℕ) • (x : AddCircle (1 : ℝ)) = (↑((k : ℝ) * x) : AddCircle (1 : ℝ)) := by
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul]

private lemma norm_coe_addCircle_le (x : ℝ) : ‖(x : AddCircle (1 : ℝ))‖ ≤ |x| := by
  rcases le_or_gt |x| (1 / 2) with hx | hx
  · rw [(AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).mpr (by simpa using hx)]
  · exact (AddCircle.norm_le_half_period (p := (1 : ℝ)) one_ne_zero).trans (by norm_num; linarith)

private lemma dist_coe_addCircle_le (x y : ℝ) :
    dist (x : AddCircle (1 : ℝ)) (y : AddCircle (1 : ℝ)) ≤ |x - y| := by
  rw [dist_eq_norm, ← AddCircle.coe_sub]
  exact norm_coe_addCircle_le (x - y)

private lemma doubling_nsmul_pow (k : ℕ) (x : AddCircle (1 : ℝ)) :
    ndsBlock doublingIdMaps (fun _ ↦ 0) k x = (2 ^ k : ℕ) • x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ndsBlock_succ, comp_apply, ih]
    change (2 : ℕ) • ((2 ^ k : ℕ) • x) = (2 ^ (k + 1) : ℕ) • x
    rw [← mul_nsmul', pow_succ']

private lemma id_tail_ndsBlock (u : List (Fin 2)) (k : ℕ) (y : AddCircle (1 : ℝ)) :
    ndsBlock doublingIdMaps (PiNat.prependWord u (fun _ ↦ 1)) (u.length + k) y =
      ndsBlock doublingIdMaps (PiNat.prependWord u (fun _ ↦ 1)) u.length y := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, ndsBlock_succ, comp_apply, PiNat.prependWord_apply_length_add]
    exact ih

private lemma ndsBlock_doublingIdMaps_zero_fix (u : List (Fin 2)) :
    ndsBlock doublingIdMaps (PiNat.prependWord u (fun _ ↦ 1)) u.length 0 = 0 := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    have hcons : ndsBlock doublingIdMaps (PiNat.prependWord (a :: u) (fun _ ↦ 1))
        (a :: u).length 0 =
        ndsBlock doublingIdMaps (PiNat.prependWord u (fun _ ↦ 1)) u.length
          (doublingIdMaps a 0) := by
      rw [ndsBlock_eq_wordMap_prefixWord, prefixWord_prependWord, wordMap_cons,
        comp_apply, ndsBlock_eq_wordMap_prefixWord, prefixWord_prependWord]
    have ha0 : doublingIdMaps a 0 = 0 := by fin_cases a <;> simp [doublingIdMaps]
    rw [hcons, ha0]
    exact ih

/-- **Example 3.10 (part 1)**: on `AddCircle (1 : ℝ)` with `f₀(x) = 2x` and `f₁(x) = x`,
shadowing fails along every sequence terminating in `1^∞`. -/
theorem not_hasShadowingAlong_doublingIdMaps_one (u : List (Fin 2)) :
    ¬ HasShadowingAlong doublingIdMaps (PiNat.prependWord u (fun _ ↦ 1)) := by
  intro hshad
  obtain ⟨δ, hδ, htrace⟩ := hshad (1 / 4) (by norm_num)
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (max (1 / δ) 4)
  let M : ℕ := M₀ + 1
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (Nat.succ_pos M₀)
  have hM_gt4 : (4 : ℝ) < M :=
    lt_of_le_of_lt (le_max_right _ _) (hM₀.trans (by exact_mod_cast Nat.lt_succ_self M₀))
  have hM_inv_lt_δ : 1 / (M : ℝ) < δ := by
    rw [div_lt_iff₀ hM_pos]
    have h1 : 1 / δ < M :=
      lt_of_le_of_lt (le_max_left _ _) (hM₀.trans (by exact_mod_cast Nat.lt_succ_self M₀))
    have h2 : 1 < M * δ := (div_lt_iff₀ hδ).mp h1
    linarith
  have hM_inv_lt_quarter : 1 / (M : ℝ) < 1 / 4 := by
    rw [div_lt_div_iff₀ hM_pos (by norm_num)]; linarith
  let σ := PiNat.prependWord u (fun _ ↦ (1 : Fin 2))
  let m := u.length
  let x : ℕ → AddCircle (1 : ℝ) := fun i ↦
    if i < m then ndsBlock doublingIdMaps σ i 0
    else (↑(((i - m : ℕ) : ℝ) / (M : ℝ)) : AddCircle (1 : ℝ))
  have hx_pseudo : IsPseudoOrbitAlong doublingIdMaps σ δ x := by
    intro i
    by_cases hi1 : i + 1 < m
    · have hi0 : i < m := by omega
      simp only [x, hi1, hi0, ↓reduceIte, ndsBlock_succ, comp_apply, dist_self]
      exact hδ
    · by_cases hi2 : i + 1 = m
      · have hi0 : i < m := by omega
        have hnm : ¬ m < m := lt_irrefl m
        have hstep : doublingIdMaps (σ i) (ndsBlock doublingIdMaps σ i 0) = 0 := by
          change (doublingIdMaps (σ i) ∘ ndsBlock doublingIdMaps σ i) 0 = 0
          rw [← ndsBlock_succ, hi2]
          exact ndsBlock_doublingIdMaps_zero_fix u
        simp only [x, hi0, hi2, hnm, ↓reduceIte, Nat.sub_self, CharP.cast_eq_zero, zero_div,
          AddCircle.coe_zero, hstep, dist_self]
        exact hδ
      · have hge0 : ¬ i < m := by omega
        have hge1 : ¬ i + 1 < m := by omega
        have hσi : σ i = 1 := by
          have heq : i = m + (i - m) := by omega
          rw [heq]; exact PiNat.prependWord_apply_length_add u _ _
        have hsub : i + 1 - m = (i - m) + 1 := by omega
        simp only [x, hge0, hge1, ↓reduceIte, hσi, doublingIdMaps, id_eq, hsub, Nat.cast_add,
          Nat.cast_one]
        refine lt_of_le_of_lt (dist_coe_addCircle_le _ _) ?_
        have hdiff : (((i - m : ℕ) : ℝ) / (M : ℝ)) - ((((i - m : ℕ) : ℝ) + 1) / (M : ℝ)) =
            -(1 / (M : ℝ)) := by ring
        rw [hdiff, abs_neg, abs_of_pos (by positivity)]
        exact hM_inv_lt_δ
  obtain ⟨y, hy⟩ := htrace x hx_pseudo
  let z := ndsBlock doublingIdMaps σ m y
  obtain ⟨r⟩ := QuotientAddGroup.mk_surjective z
  let α := Int.fract (r + 1 / 2)
  let k := Nat.floor (α * (M : ℝ))
  have hk_le : (k : ℝ) ≤ α * (M : ℝ) := Nat.floor_le (mul_nonneg (Int.fract_nonneg _) hM_pos.le)
  have hlt_k1 : α * (M : ℝ) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hα_diff : |α - (k : ℝ) / (M : ℝ)| ≤ 1 / (M : ℝ) := by
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · have : 0 ≤ α - (k : ℝ) / (M : ℝ) := by
        rw [sub_nonneg, div_le_iff₀ hM_pos]; exact hk_le
      linarith [show (0 : ℝ) ≤ 1 / M by positivity]
    · rw [sub_le_iff_le_add, ← mul_le_mul_iff_right₀ hM_pos, mul_add,
        mul_div_cancel₀ _ hM_pos.ne', mul_div_cancel₀ _ hM_pos.ne']
      linarith
  have hα_coe : (α : AddCircle (1 : ℝ)) = (↑(r + 1 / 2) : AddCircle (1 : ℝ)) := by
    have heq : (r + 1 / 2 : ℝ) = α + (⌊r + 1 / 2⌋ : ℤ) := by
      dsimp only [α]; rw [Int.fract, sub_add_cancel]
    conv_rhs => rw [heq]
    exact (coe_add_intCast α _).symm
  have hd_half : dist z (↑(r + 1 / 2) : AddCircle (1 : ℝ)) = 1 / 2 := by
    rw [← ‹(r : AddCircle (1 : ℝ)) = z›, dist_eq_norm, ← AddCircle.coe_sub]
    have : r - (r + 1 / 2) = -(1 / 2 : ℝ) := by ring
    rw [this, AddCircle.coe_neg, norm_neg]
    simpa using AddCircle.norm_half_period_eq (p := (1 : ℝ))
  have hd_k_half : dist (↑(r + 1 / 2) : AddCircle (1 : ℝ))
      (↑((k : ℝ) / (M : ℝ)) : AddCircle (1 : ℝ)) ≤ 1 / (M : ℝ) := by
    rw [← hα_coe]
    exact (dist_coe_addCircle_le α _).trans hα_diff
  have hd_zk : dist z (↑((k : ℝ) / (M : ℝ)) : AddCircle (1 : ℝ)) < 1 / 4 := by
    have hk_spec := hy (m + k)
    have hge : ¬ m + k < m := by omega
    simp only [x, hge, ↓reduceIte, Nat.add_sub_cancel_left] at hk_spec
    rw [id_tail_ndsBlock] at hk_spec
    exact hk_spec
  have htri : dist z (↑(r + 1 / 2) : AddCircle (1 : ℝ)) ≤
      dist z (↑((k : ℝ) / (M : ℝ)) : AddCircle (1 : ℝ)) +
        dist (↑((k : ℝ) / (M : ℝ)) : AddCircle (1 : ℝ))
          (↑(r + 1 / 2) : AddCircle (1 : ℝ)) := dist_triangle _ _ _
  rw [dist_comm (↑((k : ℝ) / (M : ℝ)) : AddCircle (1 : ℝ))] at htri
  linarith

private lemma isOpenMap_doubling : IsOpenMap (fun x : AddCircle (1 : ℝ) ↦ (2 : ℕ) • x) := by
  intro U hU
  change IsOpen (((↑) : ℝ → AddCircle (1 : ℝ)) ⁻¹'
    ((fun x : AddCircle (1 : ℝ) ↦ (2 : ℕ) • x) '' U))
  have hpre : ((↑) : ℝ → AddCircle (1 : ℝ)) ⁻¹'
      ((fun x : AddCircle (1 : ℝ) ↦ (2 : ℕ) • x) '' U) =
      ⋃ n : ℤ, (fun s : ℝ ↦ 2 * s + (n : ℝ)) '' (((↑) : ℝ → AddCircle (1 : ℝ)) ⁻¹' U) := by
    ext t
    simp only [mem_preimage, mem_image, mem_iUnion]
    constructor
    · rintro ⟨x, hxU, h2x⟩
      obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective x
      have heq : (↑(2 * s) : AddCircle (1 : ℝ)) = (t : AddCircle (1 : ℝ)) := by
        have h2 : (2 : ℕ) • (s : AddCircle (1 : ℝ)) = (↑(2 * s) : AddCircle (1 : ℝ)) := by
          simpa using coe_nsmul_mul 2 s
        rwa [h2] at h2x
      rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at heq
      obtain ⟨n, hn⟩ := heq
      have hn' : (n : ℝ) = -(2 * s) + t := by simpa [zsmul_eq_mul] using hn
      refine ⟨n, s, hxU, ?_⟩
      rw [hn']; ring
    · rintro ⟨n, s, hsU, rfl⟩
      refine ⟨(s : AddCircle (1 : ℝ)), hsU, ?_⟩
      have h2 : (2 : ℕ) • (s : AddCircle (1 : ℝ)) = (↑(2 * s) : AddCircle (1 : ℝ)) := by
        simpa using coe_nsmul_mul 2 s
      rw [h2, coe_add_intCast]
  rw [hpre]
  refine isOpen_iUnion fun n ↦ ?_
  let h : ℝ ≃ₜ ℝ :=
    (Homeomorph.mulLeft₀ (2 : ℝ) two_ne_zero).trans (Homeomorph.addRight (n : ℝ))
  exact h.isOpenMap _ (hU.preimage (AddCircle.continuous_mk' (1 : ℝ)))

private lemma hasShadowingAlong_doublingIdMaps_const_zero :
    HasShadowingAlong doublingIdMaps (fun _ ↦ 0) := by
  intro ε hε
  let δ := min (ε / 2) (1 / 4)
  have hδ : 0 < δ := lt_min (half_pos hε) (by norm_num)
  refine ⟨δ, hδ, fun x hx ↦ ?_⟩
  have hstep : ∀ i : ℕ, ∃ e : ℝ,
      (e : AddCircle (1 : ℝ)) = (2 : ℕ) • x i - x (i + 1) ∧ |e| < δ := by
    intro i
    obtain ⟨u, hu⟩ := QuotientAddGroup.mk_surjective ((2 : ℕ) • x i - x (i + 1))
    refine ⟨u - round u, ?_, ?_⟩
    · have h := coe_add_intCast (u - round u) (round u)
      rw [sub_add_cancel] at h
      rw [← h, hu]
    · have hnorm : ‖(u : AddCircle (1 : ℝ))‖ = |u - round u| := by
        simpa using AddCircle.norm_eq (p := (1 : ℝ)) (x := u)
      rw [← hnorm, hu, ← dist_eq_norm]
      exact hx i
  choose e he_coe he_norm using hstep
  obtain ⟨r₀, hr₀⟩ := QuotientAddGroup.mk_surjective (x 0)
  let r : ℕ → ℝ := Nat.rec r₀ (fun i (ri : ℝ) ↦ 2 * ri - e i)
  have hr_coe : ∀ i : ℕ, (QuotientAddGroup.mk (r i) : AddCircle (1 : ℝ)) = x i := by
    intro i
    induction i with
    | zero => exact hr₀
    | succ i ih =>
      have hrec : r (i + 1) = 2 * r i - e i := rfl
      rw [hrec, AddCircle.coe_sub, he_coe i]
      have h2 : (QuotientAddGroup.mk (2 * r i) : AddCircle (1 : ℝ)) = (2 : ℕ) • x i := by
        rw [← ih, coe_nsmul_mul, Nat.cast_ofNat]
      rw [h2, sub_sub_cancel]
  have hgeom : Summable fun k : ℕ ↦ (δ / 2) * (1 / 2 : ℝ) ^ k :=
    (summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_left (δ / 2)
  have hterm_le : ∀ i k : ℕ, ‖e (i + k) / (2 : ℝ) ^ (k + 1)‖ ≤ (δ / 2) * (1 / 2 : ℝ) ^ k := by
    intro i k
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (k + 1)),
      pow_succ', ← div_div, div_mul_eq_mul_div, div_eq_mul_inv, one_div, inv_pow]
    nlinarith [show (0 : ℝ) ≤ (2 ^ k)⁻¹ by positivity, (he_norm (i + k)).le]
  have hsumm_norm : ∀ i : ℕ, Summable fun k : ℕ ↦ ‖e (i + k) / (2 : ℝ) ^ (k + 1)‖ := fun i ↦
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hterm_le i) hgeom
  have hsumm : ∀ i : ℕ, Summable fun k : ℕ ↦ e (i + k) / (2 : ℝ) ^ (k + 1) := fun i ↦
    (hsumm_norm i).of_norm
  let y_real : ℝ := r 0 - ∑' k : ℕ, e k / (2 : ℝ) ^ (k + 1)
  have hdiff_id : ∀ i : ℕ,
      (2 : ℝ) ^ i * y_real - r i = - ∑' k : ℕ, e (i + k) / (2 : ℝ) ^ (k + 1) := by
    intro i
    induction i with
    | zero => simp [y_real]
    | succ i ih =>
      have hsplit := (hsumm i).tsum_eq_zero_add
      have hshift_eq : (∑' k : ℕ, e (i + (k + 1)) / (2 : ℝ) ^ (k + 1 + 1)) =
          (∑' k : ℕ, e ((i + 1) + k) / (2 : ℝ) ^ (k + 1)) / 2 := by
        rw [← tsum_div_const]
        congr 1; ext k
        have hidx : i + (k + 1) = (i + 1) + k := by omega
        rw [hidx, pow_succ, ← div_div]
      have hrec : r (i + 1) = 2 * r i - e i := rfl
      rw [hrec]
      calc (2 : ℝ) ^ (i + 1) * y_real - (2 * r i - e i)
          = 2 * ((2 : ℝ) ^ i * y_real - r i) + e i := by rw [pow_succ']; ring
        _ = 2 * (- ∑' k : ℕ, e (i + k) / (2 : ℝ) ^ (k + 1)) + e i := by rw [ih]
        _ = 2 * (-(e i / 2 + ∑' k : ℕ, e (i + (k + 1)) / (2 : ℝ) ^ (k + 1 + 1))) + e i := by
          rw [hsplit]; simp
        _ = - ∑' k : ℕ, e ((i + 1) + k) / (2 : ℝ) ^ (k + 1) := by
          rw [hshift_eq]; ring
  refine ⟨(y_real : AddCircle (1 : ℝ)), fun i ↦ ?_⟩
  rw [doubling_nsmul_pow, ← hr_coe i, coe_nsmul_mul, Nat.cast_pow, Nat.cast_ofNat]
  refine lt_of_le_of_lt (dist_coe_addCircle_le _ _) ?_
  rw [hdiff_id i, abs_neg]
  have hbound : |∑' k : ℕ, e (i + k) / (2 : ℝ) ^ (k + 1)| ≤ δ := by
    calc |∑' k : ℕ, e (i + k) / (2 : ℝ) ^ (k + 1)|
        ≤ ∑' k : ℕ, ‖e (i + k) / (2 : ℝ) ^ (k + 1)‖ := norm_tsum_le_tsum_norm (hsumm_norm i)
      _ ≤ ∑' k : ℕ, (δ / 2) * (1 / 2 : ℝ) ^ k :=
          Summable.tsum_le_tsum (hterm_le i) (hsumm_norm i) hgeom
      _ = (δ / 2) * ∑' k : ℕ, (1 / 2 : ℝ) ^ k := tsum_mul_left
      _ = δ := by
          rw [tsum_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)]
          norm_num
  exact lt_of_le_of_lt hbound (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε))

private lemma exists_ball_subset_image_ball_of_isOpenMap {X : Type*} [MetricSpace X]
    [CompactSpace X] {g : X → X} (hcont : Continuous g) (hopen : IsOpenMap g)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, ∀ x₀ : X, Metric.ball (g x₀) ρ ⊆ g '' Metric.ball x₀ ε := by
  have hopen_c : ∀ c : X, ∃ ρ > 0, Metric.ball (g c) (2 * ρ) ⊆ g '' Metric.ball c (ε / 2) := by
    intro c
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp (hopen _ Metric.isOpen_ball) (g c)
      (mem_image_of_mem _ (Metric.mem_ball_self (half_pos hε)))
    exact ⟨r / 2, half_pos hr, by simpa [mul_div_cancel₀ r two_ne_zero] using hsub⟩
  choose ρ₀ hρ₀_pos hρ₀_sub using hopen_c
  have hcont_c : ∀ c : X, ∃ δ > 0, δ ≤ ε / 2 ∧ ∀ u : X, dist u c < δ → dist (g u) (g c) < ρ₀ c := by
    intro c
    obtain ⟨δ, hδ, hsub⟩ := Metric.continuous_iff.mp hcont c (ρ₀ c) (hρ₀_pos c)
    exact ⟨min δ (ε / 2), lt_min hδ (half_pos hε), min_le_right _ _,
      fun u hu ↦ hsub u (lt_of_lt_of_le hu (min_le_left _ _))⟩
  choose δ₀ hδ₀_pos hδ₀_le hδ₀_dist using hcont_c
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun c : X ↦ Metric.ball c (δ₀ c)) (fun _ ↦ Metric.isOpen_ball)
    (fun x _ ↦ mem_iUnion.mpr ⟨x, Metric.mem_ball_self (hδ₀_pos x)⟩)
  rcases t.eq_empty_or_nonempty with rfl | htne
  · refine ⟨1, zero_lt_one, fun x₀ _ ↦ ?_⟩
    have hx₀ := ht (mem_univ x₀); simp at hx₀
  · refine ⟨t.inf' htne ρ₀, (Finset.lt_inf'_iff htne).mpr fun c _ ↦ hρ₀_pos c, fun x₀ z hz ↦ ?_⟩
    obtain ⟨c, hct, hx₀c⟩ := mem_iUnion₂.mp (ht (mem_univ x₀))
    rw [Metric.mem_ball] at hx₀c hz
    have hgc : dist (g x₀) (g c) < ρ₀ c := hδ₀_dist c x₀ hx₀c
    have hzc : dist z (g c) < 2 * ρ₀ c := by
      calc dist z (g c) ≤ dist z (g x₀) + dist (g x₀) (g c) := dist_triangle _ _ _
        _ < t.inf' htne ρ₀ + ρ₀ c := add_lt_add hz hgc
        _ ≤ ρ₀ c + ρ₀ c := add_le_add_left (Finset.inf'_le ρ₀ hct) _
        _ = 2 * ρ₀ c := (two_mul (ρ₀ c)).symm
    obtain ⟨y, hyc, rfl⟩ := hρ₀_sub c hzc
    rw [Metric.mem_ball] at hyc
    refine ⟨y, Metric.mem_ball.mpr ?_, rfl⟩
    calc dist y x₀ ≤ dist y c + dist c x₀ := dist_triangle _ _ _
      _ = dist y c + dist x₀ c := by rw [dist_comm c x₀]
      _ < ε / 2 + δ₀ c := add_lt_add hyc hx₀c
      _ ≤ ε / 2 + ε / 2 := add_le_add_right (hδ₀_le c) (ε / 2)
      _ = ε := add_halves ε

private lemma hasShadowingAlong_cons_of_isOpenMap {X A : Type*} [MetricSpace X] [CompactSpace X]
    {f : A → X → X} (a : A) (hcont : Continuous (f a)) (hopen : IsOpenMap (f a))
    {τ : ℕ → A} (hshad : HasShadowingAlong f τ) :
    HasShadowingAlong f (PiNat.prependWord [a] τ) := by
  intro ε hε
  obtain ⟨ρ, hρ, hball_sub⟩ := exists_ball_subset_image_ball_of_isOpenMap hcont hopen hε
  obtain ⟨δ₁, hδ₁, htrace⟩ := hshad (min (ρ / 2) ε) (lt_min (half_pos hρ) hε)
  refine ⟨min δ₁ (ρ / 2), lt_min hδ₁ (half_pos hρ), fun x hx ↦ ?_⟩
  have hhead : PiNat.prependWord [a] τ 0 = a :=
    PiNat.prependWord_apply_of_lt (w := [a]) (n := 0) (by simp)
  have htail : ∀ i : ℕ, PiNat.prependWord [a] τ (1 + i) = τ i := fun i ↦ by
    simpa using PiNat.prependWord_apply_length_add [a] τ i
  have hshift_eq : shift 1 (PiNat.prependWord [a] τ) = τ := funext htail
  have hx1 : IsPseudoOrbitAlong f τ δ₁ (shift 1 x) := fun i ↦ by
    have h1 := hx (1 + i); rw [htail i] at h1; exact lt_of_lt_of_le h1 (min_le_left δ₁ (ρ / 2))
  obtain ⟨z, hz⟩ := htrace (shift 1 x) hx1
  have hz0 : dist z (x 1) < ρ / 2 := lt_of_lt_of_le (hz 0) (min_le_left (ρ / 2) ε)
  have hx0 : dist (f a (x 0)) (x 1) < ρ / 2 := by
    have h0 := hx 0; rw [hhead] at h0; exact lt_of_lt_of_le h0 (min_le_right δ₁ (ρ / 2))
  have hz_ball : z ∈ Metric.ball (f a (x 0)) ρ := by
    rw [Metric.mem_ball]
    calc dist z (f a (x 0)) ≤ dist z (x 1) + dist (x 1) (f a (x 0)) := dist_triangle _ _ _
      _ = dist z (x 1) + dist (f a (x 0)) (x 1) := by rw [dist_comm (x 1)]
      _ < ρ / 2 + ρ / 2 := add_lt_add hz0 hx0
      _ = ρ := add_halves ρ
  obtain ⟨y, hy_ball, hfy⟩ := hball_sub (x 0) hz_ball
  refine ⟨y, fun i ↦ ?_⟩
  cases i with
  | zero => exact Metric.mem_ball.mp hy_ball
  | succ i =>
    have hstep : ndsBlock f (PiNat.prependWord [a] τ) (i + 1) y = ndsBlock f τ i (f a y) := by
      rw [Nat.add_comm i 1, ndsBlock_add, hshift_eq, ndsBlock_one, hhead]
    rw [hstep, hfy]
    have hzi : dist (ndsBlock f τ i z) (x (i + 1)) < min (ρ / 2) ε := by
      simpa [shift_apply, Nat.add_comm] using hz i
    exact lt_of_lt_of_le hzi (min_le_right (ρ / 2) ε)

/-- **Example 3.10 (part 2)**: on `AddCircle (1 : ℝ)` with `f₀(x) = 2x` and `f₁(x) = x`,
shadowing holds along every sequence terminating in `0^∞`. -/
theorem hasShadowingAlong_doublingIdMaps_zero (u : List (Fin 2)) :
    HasShadowingAlong doublingIdMaps (PiNat.prependWord u (fun _ ↦ 0)) := by
  induction u with
  | nil => rw [PiNat.prependWord_nil]; exact hasShadowingAlong_doublingIdMaps_const_zero
  | cons a u ih =>
    have hcons : PiNat.prependWord (a :: u) (fun _ ↦ 0) =
        PiNat.prependWord [a] (PiNat.prependWord u (fun _ ↦ 0)) := by
      simpa using PiNat.prependWord_append [a] u (fun _ ↦ (0 : Fin 2))
    rw [hcons]
    fin_cases a
    · exact hasShadowingAlong_cons_of_isOpenMap 0 (continuous_nsmul 2) isOpenMap_doubling ih
    · exact hasShadowingAlong_cons_of_isOpenMap 1 continuous_id IsOpenMap.id ih

end Example3_10

/-! ### 2. Proposition 3.13: Baire dichotomy for property loci -/

section BaireDichotomy

private lemma mem_omegaLimit_of_isTransitivePt {A : Type*} [TopologicalSpace A]
    {S : Subshift A ℕ} {t σ : ℕ → A}
    (ht : IsTransitivePt S t) (hσ : σ ∈ S) :
    MapClusterPt σ atTop (fun i : ℕ ↦ shift i t) := by
  simp only [mapClusterPt_iff_frequently, frequently_atTop]
  intro U hU M
  obtain ⟨V, hVU, hVopen, hσV⟩ := mem_nhds_iff.mp hU
  obtain ⟨I, u_set, hu_open, hsub⟩ := isOpen_pi_iff.mp hVopen σ hσV
  let N : ℕ := I.sup id + 1
  obtain ⟨k, hkM, hk⟩ := ht.2 (prefixWord σ N) ⟨σ, hσ, by simp⟩ M
  refine ⟨k, hkM, hVU (hsub fun i hi ↦ ?_)⟩
  have hget := (prefixWord_eq_iff.mp hk).2 i
    (by simpa [N] using Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
  rw [show shift k t i = σ i by simpa using hget]
  exact (hu_open i hi).2

private lemma isTransitivePt_iff_forall {A : Type*} [TopologicalSpace A]
    (S : Subshift A ℕ) (σ : S) :
    IsTransitivePt S σ.1 ↔
      ∀ u ∈ prefixLanguage (S : Set (ℕ → A)), ∀ M : ℕ,
        ∃ k ≥ M, prefixWord (shift k σ.1) u.length = u :=
  ⟨fun h u hu M ↦ h.2 u hu M, fun h ↦ ⟨σ.2, h⟩⟩

/-- **Proposition 3.13 (generic transitive points)**: for a finite discrete alphabet `A` and an
irreducible subshift `S : Subshift A ℕ`, the set of transitive points
`{σ : S | IsTransitivePt S σ.1}` is comeager (`∈ residual S`). -/
theorem residual_isTransitivePt {A : Type*} [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    {S : Subshift A ℕ} (hirr : IsIrreducibleSubshift S) :
    {σ : S | IsTransitivePt S σ.1} ∈ residual S := by
  have _ : T2Space A := DiscreteTopology.toT2Space
  have _ : BaireSpace S := BaireSpace.of_t2Space_locallyCompactSpace
  let W : List A → ℕ → Set S := fun u M ↦
    {σ : S | ∃ k ≥ M, prefixWord (shift k σ.1) u.length = u}
  have heq : {σ : S | IsTransitivePt S σ.1} =
      ⋂ u ∈ prefixLanguage (S : Set (ℕ → A)), ⋂ M : ℕ, W u M := by
    ext σ
    simp only [mem_ofPred_eq, isTransitivePt_iff_forall, mem_iInter, ge_iff_le, W]
  rw [heq]
  refine (countable_bInter_mem (Set.to_countable _)).mpr fun u hu ↦
    countable_iInter_mem.mpr fun M ↦ residual_of_dense_open ?_ ?_
  · have hW_eq : W u M = ⋃ (k : ℕ) (_ : M ≤ k),
        (fun σ : S ↦ shift k σ.1) ⁻¹' PiNat.wordCylinder u := by
      ext σ; simp [W, mem_wordCylinder_iff_prefixWord]
    rw [hW_eq]
    exact isOpen_iUnion fun k ↦ isOpen_iUnion fun _ ↦
      (PiNat.isOpen_wordCylinder u).preimage ((continuous_shift k).comp continuous_subtype_val)
  · rw [dense_iff_inter_open]
    intro U hU hUne
    obtain ⟨τ₀, hτ₀U⟩ := hUne
    rw [isOpen_induced_iff] at hU
    obtain ⟨V, hVopen, rfl⟩ := hU
    rw [isOpen_pi_iff] at hVopen
    obtain ⟨F, u_set, hu_open, hsub⟩ := hVopen τ₀.1 hτ₀U
    let L : ℕ := max (F.sup id + 1) M
    let v : List A := prefixWord τ₀.1 L
    obtain ⟨w, η, hηS, hη_pref⟩ := hirr v ⟨τ₀.1, τ₀.2, by simp [v]⟩ u hu
    refine ⟨⟨η, hηS⟩, hsub fun i hi ↦ ?_, v.length + w.length, by simp [v]; omega, ?_⟩
    · have hiL : i < L :=
        lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)) (le_max_left _ _)
      have hget := (prefixWord_eq_iff.mp hη_pref).2 i (by simp [v]; omega)
      rw [List.getElem_append_left (by simp [v]; omega),
        List.getElem_append_left (by simpa [v] using hiL)] at hget
      simp only [v, getElem_prefixWord] at hget
      change η i ∈ u_set i
      rw [hget]; exact (hu_open i hi).2
    · change prefixWord (shift (v.length + w.length) η) u.length = u
      have hlen_eq : (v ++ w ++ u).length = (v.length + w.length) + u.length := by
        simp [Nat.add_assoc]
      rw [hlen_eq, prefixWord_add] at hη_pref
      exact (List.append_inj hη_pref (by simp)).2

/-- **Proposition 3.13 (`\label{prop all3}`)**: for a finite discrete alphabet `A`, a compact
metric space `X`, a surjective generalized IFS `I`, and an irreducible subshift `I.subshift`,
each property locus `I.propertyLocus γ` (`γ ≠ .strongSpecification`) is either all of
`I.subshift` or meagre in `I.subshift`. -/
theorem GeneralizedIFS.IsSurjective.eq_univ_or_isMeagre_propertyLocus_of_ne_ssp
    {X A : Type*} [MetricSpace X] [CompactSpace X]
    [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    {I : GeneralizedIFS X A} (hsurj : I.IsSurjective)
    (hirr : IsIrreducibleSubshift I.subshift)
    {γ : IFSProperty} (hγ : γ ≠ .strongSpecification) :
    I.propertyLocus γ = univ ∨ IsMeagre (I.propertyLocus γ) := by
  by_cases hex : ∃ t : I.subshift, IsTransitivePt I.subshift t.1 ∧ t ∈ I.propertyLocus γ
  · left
    obtain ⟨t, ht_trans, ht_prop⟩ := hex
    ext σ
    exact ⟨fun _ ↦ trivial, fun _ ↦
      hsurj.hasIFSPropertyAlong_of_mem_omegaLimit
        (mem_omegaLimit_of_isTransitivePt ht_trans σ.2)
        (fun _ ↦ equicontinuous_of_finite I.continuous_maps) hγ ht_prop⟩
  · right
    push Not at hex
    exact mem_of_superset (residual_isTransitivePt hirr) fun σ hσ ↦ hex σ hσ

/-- **Proposition 3.13 (`\label{prop all3}`, all `γ ∈ Γ`)**: full Baire dichotomy for every
`γ : IFSProperty` when periodic points are dense along each `σ ∈ I.subshift`. -/
theorem GeneralizedIFS.IsSurjective.eq_univ_or_isMeagre_propertyLocus_of_dense_periodicPts
    {X A : Type*} [MetricSpace X] [CompactSpace X]
    [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    {I : GeneralizedIFS X A} (hsurj : I.IsSurjective)
    (hirr : IsIrreducibleSubshift I.subshift)
    (hdense : ∀ σ ∈ I.subshift, Dense {x : X | ∃ p : ℕ, IsPeriodicAlong I.maps σ p x})
    (γ : IFSProperty) :
    I.propertyLocus γ = univ ∨ IsMeagre (I.propertyLocus γ) := by
  by_cases hex : ∃ t : I.subshift, IsTransitivePt I.subshift t.1 ∧ t ∈ I.propertyLocus γ
  · left
    obtain ⟨t, ht_trans, ht_prop⟩ := hex
    ext σ
    exact ⟨fun _ ↦ trivial, fun _ ↦
      hsurj.hasIFSPropertyAlong_of_mem_omegaLimit_of_dense_periodicPts
        (mem_omegaLimit_of_isTransitivePt ht_trans σ.2) (hdense σ.1 σ.2) γ
        (fun _ ↦ equicontinuous_of_finite I.continuous_maps) ht_prop⟩
  · right
    push Not at hex
    exact mem_of_superset (residual_isTransitivePt hirr) fun σ hσ ↦ hex σ hσ

end BaireDichotomy

/-! ### 3. Example 3.14: Identity and doubling on the unit circle -/

section Example3_14

/-- The generating family `{f₀, f₁}` on `AddCircle (1 : ℝ)` of Example 3.14, where `f₀ = id`
and `f₁(x) = 2x`. -/
def idDoublingMaps : Bool → AddCircle (1 : ℝ) → AddCircle (1 : ℝ)
  | false => id
  | true => fun x ↦ (2 : ℕ) • x

private lemma surjective_idDoublingMaps : ∀ b : Bool, Surjective (idDoublingMaps b)
  | false => surjective_id
  | true => fun y ↦ by
      obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective y
      refine ⟨((r / 2 : ℝ) : AddCircle (1 : ℝ)), ?_⟩
      change (2 : ℕ) • ((r / 2 : ℝ) : AddCircle (1 : ℝ)) = (r : AddCircle (1 : ℝ))
      rw [coe_nsmul_mul, Nat.cast_ofNat, mul_div_cancel₀ r two_ne_zero]

private lemma ndsBlock_idDoublingMaps_eq_pow (σ : ℕ → Bool) (n : ℕ) :
    ∃ c : ℕ, ∀ x : AddCircle (1 : ℝ), ndsBlock idDoublingMaps σ n x = (2 ^ c : ℕ) • x := by
  induction n with
  | zero => exact ⟨0, fun x ↦ by simp⟩
  | succ n ih =>
    obtain ⟨c, hc⟩ := ih; cases hσ : σ n
    · exact ⟨c, fun x ↦ by simp [ndsBlock_succ, hσ, idDoublingMaps, hc]⟩
    · exact ⟨c + 1, fun x ↦ by
        simp only [ndsBlock_succ, comp_apply, hσ, idDoublingMaps, hc, ← mul_nsmul', pow_succ']⟩

private lemma ndsBlock_idDoublingMaps_of_all_true {σ : ℕ → Bool} {m : ℕ}
    (h : ∀ r < m, σ r = true) (x : AddCircle (1 : ℝ)) :
    ndsBlock idDoublingMaps σ m x = (2 ^ m : ℕ) • x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ndsBlock_succ, comp_apply, ih fun r hr ↦ h r (Nat.lt_succ_of_lt hr),
      h m (Nat.lt_succ_self m)]
    simp only [idDoublingMaps, ← mul_nsmul', pow_succ']

private lemma ball_subset_pow_two_image_ball (c : ℕ) (x₀ : AddCircle (1 : ℝ)) (ε : ℝ) :
    Metric.ball ((2 ^ c : ℕ) • x₀) (min ε (1 / 2)) ⊆
      (fun x : AddCircle (1 : ℝ) ↦ (2 ^ c : ℕ) • x) '' Metric.ball x₀ ε := by
  intro w hw
  rw [Metric.mem_ball] at hw
  obtain ⟨r₀, rfl⟩ := QuotientAddGroup.mk_surjective x₀
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective w
  have h2c_pos : (0 : ℝ) < (2 : ℝ) ^ c := by positivity
  let diff := s - (2 : ℝ) ^ c * r₀
  let δ := diff - round diff
  have hpow_coe : (2 ^ c : ℕ) • (r₀ : AddCircle (1 : ℝ)) =
      (↑((2 : ℝ) ^ c * r₀) : AddCircle (1 : ℝ)) := by
    rw [coe_nsmul_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hδ_coe : (δ : AddCircle (1 : ℝ)) =
      (s : AddCircle (1 : ℝ)) - (2 ^ c : ℕ) • (r₀ : AddCircle (1 : ℝ)) := by
    have h := coe_add_intCast δ (round diff)
    rw [sub_add_cancel] at h; rw [hpow_coe, ← AddCircle.coe_sub]; exact h.symm
  have hδ_norm : |δ| < min ε (1 / 2) := by
    have hnorm : ‖(diff : AddCircle (1 : ℝ))‖ = |δ| := by
      simpa [δ] using AddCircle.norm_eq (p := (1 : ℝ)) (x := diff)
    rw [hpow_coe, dist_eq_norm, ← AddCircle.coe_sub] at hw
    change ‖(diff : AddCircle (1 : ℝ))‖ < min ε (1 / 2) at hw
    rwa [hnorm] at hw
  refine ⟨((r₀ + δ / (2 : ℝ) ^ c : ℝ) : AddCircle (1 : ℝ)), ?_, ?_⟩
  · rw [Metric.mem_ball]
    refine lt_of_le_of_lt (dist_coe_addCircle_le _ r₀) ?_
    rw [add_sub_cancel_left, abs_div, abs_of_pos h2c_pos]
    exact lt_of_le_of_lt (div_le_self (abs_nonneg δ) (one_le_pow₀ (by norm_num)))
      (lt_of_lt_of_le hδ_norm (min_le_left _ _))
  · dsimp only
    rw [coe_nsmul_mul, Nat.cast_pow, Nat.cast_ofNat, mul_add, mul_div_cancel₀ _ h2c_pos.ne',
      AddCircle.coe_add, hδ_coe, hpow_coe, add_sub_cancel]

private lemma pow_two_image_ball_eq_univ {m : ℕ} {η : ℝ}
    (hm : 1 / (2 : ℝ) ^ m < η) (z₀ : AddCircle (1 : ℝ)) :
    ((fun x : AddCircle (1 : ℝ) ↦ (2 ^ m : ℕ) • x) '' Metric.ball z₀ η) = univ := by
  ext w
  simp only [mem_image, mem_univ, iff_true]
  obtain ⟨r₀, rfl⟩ := QuotientAddGroup.mk_surjective z₀
  obtain ⟨s₀, rfl⟩ := QuotientAddGroup.mk_surjective w
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  let d : ℤ := ⌊(2 : ℝ) ^ m * r₀ - s₀⌋ + 1
  let q : ℝ := (s₀ + (d : ℝ)) / (2 : ℝ) ^ m
  refine ⟨(q : AddCircle (1 : ℝ)), ?_, ?_⟩
  · rw [Metric.mem_ball]
    refine lt_of_le_of_lt (dist_coe_addCircle_le q r₀) ?_
    have hlt : (2 : ℝ) ^ m * r₀ - s₀ < (d : ℝ) := by
      simp only [d, Int.cast_add, Int.cast_one]
      linarith [Int.lt_floor_add_one ((2 : ℝ) ^ m * r₀ - s₀)]
    have hle : (d : ℝ) ≤ (2 : ℝ) ^ m * r₀ - s₀ + 1 := by
      simp only [d, Int.cast_add, Int.cast_one]
      linarith [Int.floor_le ((2 : ℝ) ^ m * r₀ - s₀)]
    have hdiff_pos : 0 < q - r₀ := by
      dsimp only [q]; rw [sub_pos, lt_div_iff₀ h2m_pos]; linarith
    have hdiff_le : q - r₀ ≤ 1 / (2 : ℝ) ^ m := by
      rw [sub_le_iff_le_add, div_le_iff₀ h2m_pos]
      have hmul : (1 / (2 : ℝ) ^ m + r₀) * (2 : ℝ) ^ m = 1 + (2 : ℝ) ^ m * r₀ := by
        field_simp [h2m_pos.ne']
      linarith
    rw [abs_of_pos hdiff_pos]
    exact lt_of_le_of_lt hdiff_le hm
  · rw [coe_nsmul_mul, Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel₀ _ h2m_pos.ne', coe_add_intCast]

/-- **Example 3.14 (exactness along transitive points)**: on `AddCircle (1 : ℝ)` with `f₀ = id`
and `f₁(x) = 2x`, `idDoublingMaps` is exact along every transitive point `t` of the full shift
`⊤ : Subshift Bool ℕ`. -/
theorem isExactAlong_idDoublingMaps_of_isTransitivePt {t : ℕ → Bool}
    (ht : IsTransitivePt (⊤ : Subshift Bool ℕ) t) :
    IsExactAlong idDoublingMaps t := by
  intro U hU ⟨x₀, hx₀⟩
  obtain ⟨ε, hε, hballU⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
  let η := min ε (1 / 2)
  have hη : 0 < η := lt_min hε (by norm_num)
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / η)
  have hm_bound : 1 / (2 : ℝ) ^ m < η := by
    have hpow : (m : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast le_of_lt Nat.lt_two_pow_self
    rw [div_lt_iff₀ (by positivity)]; have h1 : 1 < (m : ℝ) * η := (div_lt_iff₀ hη).mp hm; nlinarith
  let u : List Bool := List.replicate m true
  have hadm : u ∈ prefixLanguage ((⊤ : Subshift Bool ℕ) : Set (ℕ → Bool)) :=
    ⟨PiNat.prependWord u (fun _ ↦ false), trivial, prefixWord_prependWord u _⟩
  obtain ⟨k, _, hk⟩ := ht.2 u hadm 0
  refine ⟨k + m, fun n hn ↦ ?_⟩
  obtain ⟨c, hc⟩ := ndsBlock_idDoublingMaps_eq_pow t k
  have hball₁ : Metric.ball (ndsBlock idDoublingMaps t k x₀) η ⊆
      ndsBlock idDoublingMaps t k '' U := by
    rw [hc x₀]; exact (ball_subset_pow_two_image_ball c x₀ ε).trans
      (by rintro _ ⟨y, hy, rfl⟩; exact ⟨y, hballU hy, hc y⟩)
  have htrue : ∀ r < m, shift k t r = true := fun r hr ↦ by
    have hget := (prefixWord_eq_iff.mp hk).2 r (by simp [u, hr]); simpa [u] using hget
  have hpow₂ : ndsBlock idDoublingMaps (shift k t) m ''
      Metric.ball (ndsBlock idDoublingMaps t k x₀) η = univ := by
    rw [show ndsBlock idDoublingMaps (shift k t) m = fun x : AddCircle (1 : ℝ) ↦ (2 ^ m : ℕ) • x
      from funext (ndsBlock_idDoublingMaps_of_all_true htrue)]
    exact pow_two_image_ball_eq_univ hm_bound _
  have hkm_univ : ndsBlock idDoublingMaps t (k + m) '' U = univ :=
    eq_univ_of_univ_subset fun w hw ↦ by
      rw [← hpow₂] at hw; obtain ⟨z, hz, rfl⟩ := hw
      obtain ⟨y, hyU, rfl⟩ := hball₁ hz; exact ⟨y, hyU, by rw [ndsBlock_add]⟩
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hn
  ext w; simp only [mem_image, mem_univ, iff_true]
  obtain ⟨z, hz⟩ := surjective_ndsBlock surjective_idDoublingMaps (shift (k + m) t) r w
  obtain ⟨y, hyU, rfl⟩ : z ∈ ndsBlock idDoublingMaps t (k + m) '' U := hkm_univ.symm ▸ trivial
  exact ⟨y, hyU, by rw [ndsBlock_add, hz]⟩

/-- **Example 3.14 (mixing along transitive points)**: `idDoublingMaps` is mixing along every
transitive point `t` of the full shift `⊤ : Subshift Bool ℕ`. -/
theorem isMixingAlong_idDoublingMaps_of_isTransitivePt {t : ℕ → Bool}
    (ht : IsTransitivePt (⊤ : Subshift Bool ℕ) t) : IsMixingAlong idDoublingMaps t :=
  fun U V hU hUne _ hVne ↦
    let ⟨N, hN⟩ := isExactAlong_idDoublingMaps_of_isTransitivePt ht U hU hUne
    ⟨N, fun n hn ↦ by rw [hN n hn, univ_inter]; exact hVne⟩

/-- **Example 3.14 (failure of mixing along `false^∞`)**: `idDoublingMaps` is not mixing along
`fun _ ↦ false`. -/
theorem not_isMixingAlong_idDoublingMaps_false :
    ¬ IsMixingAlong idDoublingMaps (fun _ ↦ false) := by
  intro hmix
  obtain ⟨N, hN⟩ := hmix (Metric.ball (0 : AddCircle (1 : ℝ)) (1 / 8))
    (Metric.ball ((↑(1 / 2 : ℝ) : AddCircle (1 : ℝ))) (1 / 8))
    Metric.isOpen_ball (Metric.nonempty_ball.mpr (by norm_num))
    Metric.isOpen_ball (Metric.nonempty_ball.mpr (by norm_num))
  obtain ⟨z, ⟨x, hxU, hxz⟩, hzV⟩ := hN N le_rfl
  have hid : ∀ k : ℕ, ndsBlock idDoublingMaps (fun _ ↦ false) k = id := fun k ↦ by
    induction k with | zero => rfl | succ k ih => simp [ndsBlock_succ, idDoublingMaps, ih]
  rw [hid N, id_eq] at hxz; subst hxz; rw [Metric.mem_ball] at hxU hzV
  have htri := dist_triangle (0 : AddCircle (1 : ℝ)) x (↑(1 / 2 : ℝ) : AddCircle (1 : ℝ))
  rw [dist_comm (0 : AddCircle (1 : ℝ)) x, dist_eq_norm, zero_sub, norm_neg] at htri
  have hhalf : ‖((↑(1 / 2 : ℝ) : AddCircle (1 : ℝ)))‖ = 1 / 2 := by
    simpa using AddCircle.norm_half_period_eq (p := (1 : ℝ))
  linarith

/-- **Example 3.14 (failure of exactness along `false^∞`)**: `idDoublingMaps` is not exact along
`fun _ ↦ false`. -/
theorem not_isExactAlong_idDoublingMaps_false : ¬ IsExactAlong idDoublingMaps (fun _ ↦ false) :=
  fun hexact ↦ not_isMixingAlong_idDoublingMaps_false fun U V hU hUne _ hVne ↦
    let ⟨N, hN⟩ := hexact U hU hUne
    ⟨N, fun n hn ↦ by rw [hN n hn, univ_inter]; exact hVne⟩

end Example3_14

end Papers.arxiv_2206_10511
