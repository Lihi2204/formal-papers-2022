module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arda Sahiner, Tolga Ergen, Batu Ozturkler,
   John Pauly, Morteza Mardani, Mert Pilanci, "Unraveling Attention via Convex Duality: Analysis
   and Interpretations of Vision Transformers", arXiv:2205.08078 (v2),
   https://arxiv.org/abs/2205.08078. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Topology
public import Papers.arxiv_2205_08078.DualityEngine
import Mathlib.Analysis.Convex.Continuous

/-!
# Supporting-Hyperplane Conic Carathéodory Theorem and Strong Fenchel Duality

Supporting-hyperplane conic Carathéodory decomposition and general continuous positively
1-homogeneous strong duality for *Unraveling Attention via Convex Duality: Analysis and
Interpretations of Vision Transformers* (`arXiv:2205.08078v2`, Appendix A.1).

## Main declarations

- `exists_nonneg_span_le_card_of_mem_smul_convexHull`: supporting-hyperplane conic Carathéodory
  decomposition into `Fintype.card α` nonnegative atoms of total weight at most `r`.
- `lem_duality`: strong primal–rescaled–Fenchel-dual equivalence for any continuous
  positively-1-homogeneous `g` when `Fintype.card ι * Fintype.card s * Fintype.card c ≤ m`.

## Source correspondence

- `lem:duality` (`icml2022.tex:611–645`).

## Formalization Notes

Makes the prediction-space Carathéodory head-count threshold `n * s * c ≤ m` explicit; see
`README.md#formalization-notes`.
-/

@[expose] public section
namespace Papers.arxiv_2205_08078
open scoped Matrix BigOperators Pointwise NNReal ENNReal InnerProductSpace

/-! ### 1. Supporting-Hyperplane Conic Carathéodory Theorem -/
section ConicCaratheodory

theorem sum_fin_prefix_of_zero {n m : ℕ} (hnm : n ≤ m) {M : Type*} [AddCommMonoid M]
    (f : Fin m → M) (hf : ∀ j : Fin m, ¬ j.1 < n → f j = 0) :
    ∑ j : Fin m, f j = ∑ k : Fin n, f (Fin.castLE hnm k) := by
  classical
  rw [← Finset.sum_image (f := f) (g := Fin.castLE hnm)
    (fun _ _ _ _ h ↦ Fin.castLE_injective hnm h)]
  refine (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ hf j ?_).symm
  intro hlt
  exact hj (Finset.mem_image.mpr ⟨⟨j.1, hlt⟩, Finset.mem_univ _, rfl⟩)

private lemma inner_le_of_isMinOn_norm_sq {α : Type*} [Fintype α] {C : Set (EuclideanSpace ℝ α)}
    (hC : Convex ℝ C) {y p : EuclideanSpace ℝ α} (hp_mem : p ∈ C)
    (hp_min : IsMinOn (fun x ↦ ‖y - x‖ ^ 2) C p) {c : EuclideanSpace ℝ α} (hc : c ∈ C) :
    ⟪y - p, c⟫_ℝ ≤ ⟪y - p, p⟫_ℝ := by
  suffices h0 : 0 ≤ ⟪y - p, p - c⟫_ℝ by rw [inner_sub_right] at h0; linarith
  by_contra! hlt
  set d := c - p
  have hlt' : 0 < ⟪y - p, d⟫_ℝ := by
    have : ⟪y - p, d⟫_ℝ = -⟪y - p, p - c⟫_ℝ := by rw [← inner_neg_right, neg_sub]
    linarith
  set θ : ℝ := min (1 / 2) (⟪y - p, d⟫_ℝ / (‖d‖ ^ 2 + 1))
  have hθ_pos : 0 < θ := lt_min (by positivity) (div_pos hlt' (by positivity))
  have hθ_le1 : θ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hmin_le : ‖y - p‖ ^ 2 ≤ ‖y - ((1 - θ) • p + θ • c)‖ ^ 2 :=
    hp_min (hC hp_mem hc (sub_nonneg.mpr hθ_le1) hθ_pos.le (sub_add_cancel 1 θ))
  have hdiff : y - ((1 - θ) • p + θ • c) = (y - p) - θ • d := by simp only [d]; module
  have hexp : ‖(y - p) - θ • d‖ ^ 2 =
      ‖y - p‖ ^ 2 - 2 * θ * ⟪y - p, d⟫_ℝ + θ ^ 2 * ‖d‖ ^ 2 := by
    generalize y - p = u
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm d u, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    ring
  rw [hdiff, hexp] at hmin_le
  have hθ_ub : θ * (‖d‖ ^ 2 + 1) ≤ ⟪y - p, d⟫_ℝ :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hθ_d : θ * ‖d‖ ^ 2 < 2 * ⟪y - p, d⟫_ℝ := by nlinarith [sq_nonneg ‖d‖]
  nlinarith [mul_lt_mul_of_pos_left hθ_d hθ_pos]

private lemma exists_supporting_unit_of_compact_convex_boundary {α : Type*} [Fintype α]
    {C : Set (EuclideanSpace ℝ α)} (hC_conv : Convex ℝ C) (hC_comp : IsCompact C)
    {x₀ : EuclideanSpace ℝ α} (hx₀ : x₀ ∈ C) (hout : ∀ t : ℝ, 1 < t → t • x₀ ∉ C) :
    ∃ w : EuclideanSpace ℝ α, w ≠ 0 ∧ ∀ c ∈ C, ⟪w, c⟫_ℝ ≤ ⟪w, x₀⟫_ℝ := by
  let y : ℕ → EuclideanSpace ℝ α := fun k ↦ (1 + ((k : ℝ) + 1)⁻¹) • x₀
  have hy_not_mem (k : ℕ) : y k ∉ C :=
    hout _ (lt_add_of_pos_right 1 (inv_pos.mpr (by positivity)))
  have hex_p (k : ℕ) : ∃ p ∈ C, IsMinOn (fun x ↦ ‖y k - x‖ ^ 2) C p :=
    hC_comp.exists_isMinOn ⟨x₀, hx₀⟩ (by fun_prop)
  choose p hp_mem hp_min using hex_p
  have hdist_pos (k : ℕ) : 0 < ‖y k - p k‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ hy_not_mem k (h ▸ hp_mem k))
  let w : ℕ → EuclideanSpace ℝ α := fun k ↦ ‖y k - p k‖⁻¹ • (y k - p k)
  have hw_sphere (k : ℕ) : w k ∈ Metric.sphere (0 : EuclideanSpace ℝ α) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (hdist_pos k)), inv_mul_cancel₀ (hdist_pos k).ne']
  have hw_le (k : ℕ) (c : EuclideanSpace ℝ α) (hc : c ∈ C) : ⟪w k, c⟫_ℝ ≤ ⟪w k, p k⟫_ℝ := by
    simp only [w, real_inner_smul_left]
    exact mul_le_mul_of_nonneg_left
      (inner_le_of_isMinOn_norm_sq hC_conv (hp_mem k) (hp_min k) hc)
      (inv_nonneg.mpr (hdist_pos k).le)
  have hy_diff (k : ℕ) : y k - x₀ = ((k : ℝ) + 1)⁻¹ • x₀ := by simp only [y]; module
  have hp_dist (k : ℕ) : ‖p k - x₀‖ ≤ 2 * ‖x₀‖ * ((k : ℝ) + 1)⁻¹ := by
    have hle : ‖y k - p k‖ ≤ ‖y k - x₀‖ :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hp_min k hx₀)
    have hyn : ‖y k - x₀‖ = ((k : ℝ) + 1)⁻¹ * ‖x₀‖ := by
      rw [hy_diff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by positivity))]
    calc ‖p k - x₀‖ = ‖(y k - x₀) - (y k - p k)‖ := by congr 1; abel
      _ ≤ ‖y k - x₀‖ + ‖y k - p k‖ := norm_sub_le _ _
      _ ≤ 2 * ‖y k - x₀‖ := by linarith
      _ = 2 * ‖x₀‖ * ((k : ℝ) + 1)⁻¹ := by rw [hyn]; ring
  have hp_tendsto : Filter.Tendsto p Filter.atTop (nhds x₀) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) hp_dist ?_
    have h0_nat : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ))⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_nhds_zero_nat
    have hinv : Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) := by
      simpa [Function.comp_def, Nat.cast_add, Nat.cast_one] using
        h0_nat.comp (Filter.tendsto_add_atTop_nat 1)
    simpa only [mul_zero] using Filter.Tendsto.const_mul (2 * ‖x₀‖) hinv
  obtain ⟨w₀, hw₀_mem, φ, hφ_mono, hw_sub⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ α) 1).tendsto_subseq hw_sphere
  have hw₀_ne : w₀ ≠ 0 := fun h0 ↦ by
    rw [h0, Metric.mem_sphere, dist_self] at hw₀_mem; exact zero_ne_one hw₀_mem
  refine ⟨w₀, hw₀_ne, fun c hc ↦ le_of_tendsto_of_tendsto (hw_sub.inner tendsto_const_nhds)
    (hw_sub.inner (hp_tendsto.comp hφ_mono.tendsto_atTop))
    (Filter.Eventually.of_forall fun k ↦ hw_le (φ k) c hc)⟩

/-- **Supporting-Hyperplane Conic Carathéodory Theorem**: every `y ∈ r • convexHull ℝ S` (`0 ≤ r`)
for a compact `S ⊆ EuclideanSpace ℝ α` with `0 ∈ S` is a nonnegative combination of at most
`Fintype.card α` atoms in `S` with total weight `≤ r`. -/
theorem exists_nonneg_span_le_card_of_mem_smul_convexHull {α : Type*} [Fintype α]
    {S : Set (EuclideanSpace ℝ α)} (hS_comp : IsCompact S) (h0 : (0 : EuclideanSpace ℝ α) ∈ S)
    {r : ℝ} (hr : 0 ≤ r) {y : EuclideanSpace ℝ α} (hy : y ∈ r • convexHull ℝ S) :
    ∃ (c : Fin (Fintype.card α) → ℝ) (a : Fin (Fintype.card α) → EuclideanSpace ℝ α),
      (∀ k, 0 ≤ c k) ∧ (∀ k, a k ∈ S) ∧ ∑ k, c k ≤ r ∧ ∑ k, c k • a k = y := by
  classical
  let C : Set (EuclideanSpace ℝ α) := convexHull ℝ S
  have hC_comp : IsCompact C := hS_comp.convexHull
  have hC_conv : Convex ℝ C := convex_convexHull ℝ S
  let Tset : Set ℝ := {t : ℝ | 0 ≤ t ∧ y ∈ t • C}
  have hT_ne : Tset.Nonempty := ⟨r, hr, hy⟩
  have hT_bdd : BddBelow Tset := ⟨0, fun _ ht ↦ ht.1⟩
  set t₀ : ℝ := sInf Tset
  have ht₀_nn : 0 ≤ t₀ := le_csInf hT_ne fun _ ht ↦ ht.1
  have ht₀_le_r : t₀ ≤ r := csInf_le hT_bdd ⟨hr, hy⟩
  have ht₀_mem : y ∈ t₀ • C := by
    let W : Set (ℝ × EuclideanSpace ℝ α) :=
      (Set.Icc 0 (r + 1) ×ˢ C) ∩ {p | p.1 • p.2 = y}
    have hcl : IsClosed (Prod.fst '' W) :=
      (((isCompact_Icc.prod hC_comp).inter_right
        (isClosed_eq (continuous_fst.smul continuous_snd) continuous_const)).image
          continuous_fst).isClosed
    have ht₀_cl : t₀ ∈ closure (Prod.fst '' W) := by
      rw [Metric.mem_closure_iff]; intro ε hε
      set δ := min (ε / 2) 1
      have hδ : 0 < δ := lt_min (half_pos hε) zero_lt_one
      obtain ⟨t, ⟨ht_nn, b, hbC, htb⟩, ht_lt⟩ :=
        (csInf_lt_iff hT_bdd hT_ne).mp (lt_add_of_pos_right t₀ hδ)
      have ht_lo : t₀ ≤ t := csInf_le hT_bdd ⟨ht_nn, b, hbC, htb⟩
      refine ⟨t, ⟨(t, b), ⟨⟨⟨ht_nn, by linarith [min_le_right (ε / 2) 1]⟩, hbC⟩, htb⟩, rfl⟩, ?_⟩
      rw [Real.dist_eq, abs_of_nonpos (by linarith)]; linarith [min_le_left (ε / 2) 1]
    rw [hcl.closure_eq] at ht₀_cl
    obtain ⟨⟨_, x₀⟩, ⟨⟨_, hx₀C⟩, hx₀_eq⟩, htr⟩ := ht₀_cl
    exact ⟨x₀, hx₀C, htr ▸ hx₀_eq⟩
  rcases eq_or_lt_of_le ht₀_nn with ht₀0 | ht₀_pos
  · rw [← ht₀0] at ht₀_mem; rcases ht₀_mem with ⟨_, _, hy0⟩
    dsimp only at hy0; rw [zero_smul] at hy0
    exact ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ le_rfl, fun _ ↦ h0, by simp [hr], by simp [← hy0]⟩
  · rcases ht₀_mem with ⟨x₀, hx₀C, hx₀_eq⟩; dsimp only at hx₀_eq
    have hout (s : ℝ) (hs : 1 < s) : s • x₀ ∉ C := fun hsC ↦ by
      have hs_pos : 0 < s := zero_lt_one.trans hs
      have hmem : t₀ / s ∈ Tset :=
        ⟨div_nonneg ht₀_pos.le hs_pos.le, s • x₀, hsC,
          by dsimp only; rw [smul_smul, div_mul_cancel₀ _ hs_pos.ne', hx₀_eq]⟩
      linarith [csInf_le hT_bdd hmem, div_lt_self ht₀_pos hs]
    obtain ⟨w, hw_ne, hw_le⟩ :=
      exists_supporting_unit_of_compact_convex_boundary hC_conv hC_comp hx₀C hout
    obtain ⟨β, hβ_fin, z, lam, hz_sub, hz_aff, hlam_pos, hlam_sum, hlam_comb⟩ :=
      eq_pos_convex_span_of_mem_convexHull hx₀C
    let _ : Fintype β := hβ_fin
    have hβ_ne : Nonempty β := by by_contra! hemp; simp at hlam_sum
    let b₀ : β := Classical.arbitrary β
    have hz_C (b : β) : z b ∈ C := subset_convexHull ℝ S (hz_sub ⟨b, rfl⟩)
    have hw_eq (b : β) : ⟪w, z b⟫_ℝ = ⟪w, x₀⟫_ℝ := by
      have hsum0 : ∑ b' : β, lam b' * (⟪w, x₀⟫_ℝ - ⟪w, z b'⟫_ℝ) = 0 := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hlam_sum, one_mul,
          ← real_inner_smul_right, ← inner_sum, hlam_comb, sub_self]
      have hterm_nn (b' : β) : 0 ≤ lam b' * (⟪w, x₀⟫_ℝ - ⟪w, z b'⟫_ℝ) :=
        mul_nonneg (hlam_pos b').le (sub_nonneg.mpr (hw_le (z b') (hz_C b')))
      by_contra hne
      have hlt : ⟪w, z b⟫_ℝ < ⟪w, x₀⟫_ℝ := lt_of_le_of_ne (hw_le (z b) (hz_C b)) hne
      have hpos_b : 0 < lam b * (⟪w, x₀⟫_ℝ - ⟪w, z b⟫_ℝ) :=
        mul_pos (hlam_pos b) (sub_pos.mpr hlt)
      have her : 0 ≤ ∑ b' ∈ Finset.univ.erase b, lam b' * (⟪w, x₀⟫_ℝ - ⟪w, z b'⟫_ℝ) :=
        Finset.sum_nonneg fun b' _ ↦ hterm_nn b'
      linarith [Finset.add_sum_erase Finset.univ
        (fun b' : β ↦ lam b' * (⟪w, x₀⟫_ℝ - ⟪w, z b'⟫_ℝ)) (Finset.mem_univ b)]
    let v : Option {b : β // b ≠ b₀} → EuclideanSpace ℝ α :=
      fun o ↦ Option.elim o w (fun b ↦ z b.1 - z b₀)
    have hv_lin : LinearIndependent ℝ v := by
      rw [Fintype.linearIndependent_iff]; intro g hg
      rw [Fintype.sum_option] at hg; dsimp only [v, Option.elim] at hg
      have hw_g0 : g none = 0 := by
        have hin := congrArg (fun u ↦ ⟪w, u⟫_ℝ) hg
        rw [inner_add_right, real_inner_smul_right, inner_sum, inner_zero_right] at hin
        have hsum_z : ∑ x : {b : β // b ≠ b₀}, ⟪w, g (some x) • (z x.1 - z b₀)⟫_ℝ = 0 :=
          Finset.sum_eq_zero fun x _ ↦ by
            rw [real_inner_smul_right, inner_sub_right, hw_eq x.1, hw_eq b₀, sub_self, mul_zero]
        rw [hsum_z, add_zero] at hin
        exact (mul_eq_zero.mp hin).resolve_right (inner_self_eq_zero.not.mpr hw_ne)
      rw [hw_g0, zero_smul, zero_add] at hg
      have hli_z := Fintype.linearIndependent_iff.mp
        ((affineIndependent_iff_linearIndependent_vsub ℝ z b₀).mp hz_aff) (fun x ↦ g (some x)) hg
      intro o; cases o with
      | none => exact hw_g0
      | some x => exact hli_z x
    have hcard_opt : Fintype.card (Option {b : β // b ≠ b₀}) ≤ Fintype.card α := by
      simpa [finrank_euclideanSpace] using hv_lin.fintype_card_le_finrank
    have hcard : Fintype.card β ≤ Fintype.card α := by
      have hpos : 0 < Fintype.card β := Fintype.card_pos_iff.mpr ⟨b₀⟩
      have hsub : Fintype.card {b : β // b ≠ b₀} = Fintype.card β - 1 := by
        convert Fintype.card_subtype_compl (fun b : β ↦ b = b₀) using 1
        rw [Fintype.card_subtype_eq]
      rw [Fintype.card_option, hsub] at hcard_opt; omega
    let e : β ≃ Fin (Fintype.card β) := Fintype.equivFin β
    let c : Fin (Fintype.card α) → ℝ := fun k ↦
      if hk : k.1 < Fintype.card β then t₀ * lam (e.symm ⟨k.1, hk⟩) else 0
    let a : Fin (Fintype.card α) → EuclideanSpace ℝ α := fun k ↦
      if hk : k.1 < Fintype.card β then z (e.symm ⟨k.1, hk⟩) else 0
    refine ⟨c, a, fun k ↦ ?_, fun k ↦ ?_, ?_, ?_⟩
    · dsimp only [c]; split_ifs with hk
      · exact mul_nonneg ht₀_pos.le (hlam_pos _).le
      · exact le_rfl
    · dsimp only [a]; split_ifs with hk
      · exact hz_sub ⟨_, rfl⟩
      · exact h0
    · rw [sum_fin_prefix_of_zero hcard c (fun j hj ↦ by simp [c, hj])]
      have hsum_c : ∑ k : Fin (Fintype.card β), c (Fin.castLE hcard k) =
          t₀ * ∑ b : β, lam b := by
        rw [Finset.mul_sum]
        refine Fintype.sum_equiv e.symm _ _ fun k ↦ ?_
        simp [c, k.isLt]
      rw [hsum_c, hlam_sum, mul_one]; exact ht₀_le_r
    · rw [sum_fin_prefix_of_zero hcard (fun k ↦ c k • a k) (fun j hj ↦ by simp [c, hj])]
      have hsum_ca : ∑ k : Fin (Fintype.card β),
          c (Fin.castLE hcard k) • a (Fin.castLE hcard k) = t₀ • ∑ b : β, lam b • z b := by
        rw [Finset.smul_sum]
        refine Fintype.sum_equiv e.symm _ _ fun k ↦ ?_
        simp [c, a, k.isLt, smul_smul]
      rw [hsum_ca, hlam_comb, hx₀_eq]

theorem sum_mem_smul_convexHull {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    {S : Set E} (h0 : (0 : E) ∈ S) (s : Finset ι) {t : ι → ℝ} {x : ι → E}
    (ht : ∀ i ∈ s, 0 ≤ t i) (hx : ∀ i ∈ s, x i ∈ t i • convexHull ℝ S) :
    (∑ i ∈ s, x i) ∈ (∑ i ∈ s, t i) • convexHull ℝ S := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, subset_convexHull ℝ S h0, by simp⟩
  | insert i₀ T hi₀ ih =>
    have ht₀ : 0 ≤ t i₀ := ht i₀ (Finset.mem_insert_self i₀ T)
    have htT : 0 ≤ ∑ i ∈ T, t i := Finset.sum_nonneg fun i hi ↦ ht i (Finset.mem_insert_of_mem hi)
    obtain ⟨b₁, hb₁, hxb₁⟩ := hx i₀ (Finset.mem_insert_self i₀ T)
    obtain ⟨b₂, hb₂, hxb₂⟩ :=
      ih (fun i hi ↦ ht i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hx i (Finset.mem_insert_of_mem hi))
    dsimp only at hxb₁ hxb₂
    rw [Finset.sum_insert hi₀, Finset.sum_insert hi₀, ← hxb₁, ← hxb₂]
    rcases eq_or_lt_of_le (add_nonneg ht₀ htT) with hsum0 | hsum_pos
    · have h1 : t i₀ = 0 := by linarith
      have h2 : ∑ i ∈ T, t i = 0 := by linarith
      exact ⟨0, subset_convexHull ℝ S h0, by simp [h1, h2]⟩
    · refine ⟨(t i₀ / (t i₀ + ∑ i ∈ T, t i)) • b₁ +
          ((∑ i ∈ T, t i) / (t i₀ + ∑ i ∈ T, t i)) • b₂,
        (convex_convexHull ℝ S) hb₁ hb₂ (div_nonneg ht₀ hsum_pos.le)
          (div_nonneg htT hsum_pos.le) (by field_simp [hsum_pos.ne']), ?_⟩
      dsimp only
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hsum_pos.ne',
        mul_div_cancel₀ _ hsum_pos.ne']

end ConicCaratheodory

/-! ### 2. General Lemma A.2 (`lem_duality`) via Conic Carathéodory and Fenchel–Moreau -/
section GeneralLemmaDuality

private lemma isCompact_frobUnitBall (p₁ p₂ : Type*) [Fintype p₁] [Fintype p₂] :
    IsCompact {W : Matrix p₁ p₂ ℝ | frobNorm W ≤ 1} := by
  let e := matFlattenEquiv (Equiv.refl (p₁ × p₂))
  have himg : {W : Matrix p₁ p₂ ℝ | frobNorm W ≤ 1} =
      (fun u : EuclideanSpace ℝ (p₁ × p₂) ↦ e.symm u.ofLp) ''
        Metric.closedBall (0 : EuclideanSpace ℝ (p₁ × p₂)) 1 := by
    ext W; simp only [Set.mem_ofPred_eq, Set.mem_image, Metric.mem_closedBall, dist_zero_right]
    refine ⟨fun hW ↦ ⟨WithLp.toLp 2 (e W), ?_, by simp⟩, fun ⟨u, hu, hWu⟩ ↦ ?_⟩
    · rwa [norm_toLp_matFlattenEquiv]
    · rw [← hWu, ← norm_toLp_matFlattenEquiv (Equiv.refl (p₁ × p₂)), LinearEquiv.apply_symm_apply]
      exact hu
  rw [himg]
  exact (isCompact_closedBall _ _).image (continuous_matrix fun i j ↦ by
    change Continuous fun u : EuclideanSpace ℝ (p₁ × p₂) ↦ u.ofLp (i, j); fun_prop)

private lemma ereal_coe_finset_sum {α : Type*} (S : Finset α) (f : α → ℝ) :
    ((∑ x ∈ S, f x : ℝ) : EReal) = ∑ x ∈ S, (f x : EReal) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a T ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]

/-- Strong primal–rescaled–Fenchel-dual equivalence for any continuous positively-1-homogeneous
feature map `g` when `Fintype.card ι * Fintype.card s * Fintype.card c ≤ m` and `0 ≤ β`. -/
theorem lem_duality {ι D p₁ p₂ r s c : Type*} [Fintype ι] [Fintype p₁] [Fintype p₂]
    [Fintype r] [Fintype s] [Fintype c] {g : D → Matrix p₁ p₂ ℝ → Matrix s r ℝ}
    (hg : IsPosHomogeneous1 g) (X : ι → D) (hg_cont : ∀ i, Continuous (g (X i)))
    (Y : ι → Matrix s c ℝ) (L : Matrix s c ℝ → Matrix s c ℝ → ℝ)
    (hL : ∀ i, ConvexOn ℝ Set.univ (fun R ↦ L R (Y i))) {β : ℝ} (hβ : 0 ≤ β) {m : ℕ}
    (hm : Fintype.card ι * Fintype.card s * Fintype.card c ≤ m) :
    primalWeightDecayVal g X Y L β m = primalRescaledVal g X Y L β m ∧
      primalRescaledVal g X Y L β m = fenchelDualVal g X Y L β := by
  classical
  refine ⟨lem_rescaling_ereal hg X Y L hβ m,
    le_antisymm ?_ (fenchelDualVal_le_primalRescaledVal g X Y L hβ m)⟩
  let H := EuclideanSpace ℝ (ι × s × c)
  let fromH : H → (ι → Matrix s c ℝ) := fun u i ↦ Matrix.of fun r' c' ↦ u.ofLp (i, r', c')
  let toH : (ι → Matrix s c ℝ) → H := fun R ↦ WithLp.toLp 2 (fun idx ↦ R idx.1 idx.2.1 idx.2.2)
  let U₁ : Set (Matrix p₁ p₂ ℝ) := {W₁ | frobNorm W₁ ≤ 1}
  let U₂ : Set (Matrix r c ℝ) := {W₂ | frobNorm W₂ ≤ 1}
  let S : Set H := (fun P : Matrix p₁ p₂ ℝ × Matrix r c ℝ ↦
    toH (fun i ↦ g (X i) P.1 * P.2)) '' (U₁ ×ˢ U₂)
  have h0S : (0 : H) ∈ S :=
    ⟨(0, 0), ⟨by simp [U₁], by simp [U₂]⟩, by ext ⟨i, r', c'⟩; simp [toH]⟩
  have hS_comp : IsCompact S := by
    refine ((isCompact_frobUnitBall p₁ p₂).prod (isCompact_frobUnitBall r c)).image ?_
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun idx ↦ ?_)
    simp only [Matrix.mul_apply]
    refine Finset.induction_on Finset.univ (by simpa using continuous_const) fun l T hl ih ↦ ?_
    simp_rw [Finset.sum_insert hl]
    refine Continuous.add (Continuous.mul ?_ ?_) ih
    · exact (continuous_apply l).comp ((continuous_apply idx.2.1).comp
        ((hg_cont idx.1).comp continuous_fst))
    · exact (continuous_apply idx.2.2).comp ((continuous_apply l).comp continuous_snd)
  let C : Set H := convexHull ℝ S
  have h0C : (0 : H) ∈ C := subset_convexHull ℝ S h0S
  let Pval : ℝ → H → H → ℝ := fun t b u ↦ ∑ i : ι, L (fromH (t • b + u) i) (Y i) + β * t
  let w : H → EReal := fun u ↦ ⨅ (t : ℝ) (_ : 0 ≤ t) (b : H) (_ : b ∈ C), (Pval t b u : EReal)
  set N : ℕ := Fintype.card (ι × s × c)
  have hcard : N ≤ m := by simpa [N, Fintype.card_prod, mul_assoc] using hm
  have hprimal_le_w0 : primalRescaledVal g X Y L β m ≤ w 0 := by
    refine le_iInf₂ fun t ht ↦ le_iInf₂ fun b hb ↦ ?_
    obtain ⟨ck, ak, hck_nn, hak_S, hck_sum, hck_comb⟩ :=
      exists_nonneg_span_le_card_of_mem_smul_convexHull hS_comp h0S ht ⟨b, hb, rfl⟩
    have hex_pair (k : Fin N) : ∃ P : Matrix p₁ p₂ ℝ × Matrix r c ℝ, P.1 ∈ U₁ ∧ P.2 ∈ U₂ ∧
        toH (fun i ↦ g (X i) P.1 * P.2) = ak k := by
      rcases hak_S k with ⟨P, ⟨h1, h2⟩, hP⟩; exact ⟨P, h1, h2, hP⟩
    choose Pk hPk1 hPk2 hPk_eq using hex_pair
    let W₁ : Fin m → Matrix p₁ p₂ ℝ := fun j ↦ if hj : j.1 < N then (Pk ⟨j.1, hj⟩).1 else 0
    let W₂ : Fin m → Matrix r c ℝ := fun j ↦
      if hj : j.1 < N then ck ⟨j.1, hj⟩ • (Pk ⟨j.1, hj⟩).2 else 0
    have hW₁_feas : (W₁, W₂) ∈ primalRescaledFeasible m := fun j ↦ by
      dsimp only [W₁]; split_ifs with hj; · exact hPk1 ⟨j.1, hj⟩
      · simp
    have hW₂_zero (j : Fin m) (hj : ¬ j.1 < N) : W₂ j = 0 := by simp only [W₂, hj, ↓reduceDIte]
    have hpred_eq (i : ι) : primalPred g X W₁ W₂ i = fromH (t • b + 0) i := by
      rw [primalPred_def,
        sum_fin_prefix_of_zero hcard _ (fun j hj ↦ by rw [hW₂_zero j hj, Matrix.mul_zero])]
      ext r' c'
      have hcomb_i := congrArg (fun v : H ↦ v.ofLp (i, r', c')) hck_comb
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul] at hcomb_i
      rw [Matrix.sum_apply]; dsimp only [fromH]; rw [Matrix.of_apply, add_zero, WithLp.ofLp_smul,
        Pi.smul_apply, smul_eq_mul, ← hcomb_i]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk_lt : (Fin.castLE hcard k).1 < N := k.isLt
      have hk_fin : (⟨(Fin.castLE hcard k).1, hk_lt⟩ : Fin N) = k := Fin.ext rfl
      have hk_eq := congrArg (fun v : H ↦ v.ofLp (i, r', c')) (hPk_eq k)
      simp only [W₁, W₂, hk_lt, ↓reduceDIte, hk_fin, Matrix.mul_smul, Matrix.smul_apply,
        smul_eq_mul]
      exact congrArg (ck k * ·) hk_eq
    have hreg_le : ∑ j : Fin m, frobNorm (W₂ j) ≤ t := by
      rw [sum_fin_prefix_of_zero hcard _ (fun j hj ↦ by rw [hW₂_zero j hj, frobNorm_zero])]
      refine (Finset.sum_le_sum fun k _ ↦ ?_).trans hck_sum
      have hk_lt : (Fin.castLE hcard k).1 < N := k.isLt
      have hk_fin : (⟨(Fin.castLE hcard k).1, hk_lt⟩ : Fin N) = k := Fin.ext rfl
      simp only [W₂, hk_lt, ↓reduceDIte, hk_fin, frobNorm_smul, abs_of_nonneg (hck_nn k)]
      exact mul_le_of_le_one_right (hck_nn k) (hPk2 k)
    refine iInf₂_le_of_le (W₁, W₂) hW₁_feas (EReal.coe_le_coe_iff.mpr ?_)
    rw [primalRescaledObj_def]; dsimp only [Pval]; simp_rw [hpred_eq]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hreg_le hβ) _
  have hw_ne_top (u : H) : w u ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top (Pval 0 0 u))
      (iInf₂_le_of_le 0 le_rfl (iInf₂_le 0 h0C))
  rcases eq_or_ne (w 0) ⊥ with hw0_bot | hw0_ne_bot
  · exact hprimal_le_w0.trans (hw0_bot ▸ bot_le)
  have hw_ne_bot (u : H) : w u ≠ ⊥ := by
    set c0 : ℝ := (w 0).toReal
    have hc0 : (c0 : EReal) = w 0 := EReal.coe_toReal (hw_ne_top 0) hw0_ne_bot
    have hlb : ((2 * c0 - ∑ i : ι, L (-fromH u i) (Y i) : ℝ) : EReal) ≤ w u := by
      refine le_iInf₂ fun t ht ↦ le_iInf₂ fun b hb ↦ EReal.coe_le_coe_iff.mpr ?_
      have hc0_le : c0 ≤ Pval (t / 2) b 0 := EReal.coe_le_coe_iff.mp
        (hc0.trans_le (iInf₂_le_of_le (t / 2) (by positivity) (iInf₂_le b hb)))
      have hconv_i (i : ι) : L (fromH ((t / 2) • b + 0) i) (Y i) ≤
          (1 / 2 : ℝ) * L (fromH (t • b + u) i) (Y i) + (1 / 2 : ℝ) * L (-fromH u i) (Y i) := by
        have hcv := (hL i).2 (x := fromH (t • b + u) i) (y := -fromH u i)
          trivial trivial (by positivity : (0 : ℝ) ≤ 1 / 2) (by positivity : (0 : ℝ) ≤ 1 / 2)
          (by norm_num)
        have hmid : (1 / 2 : ℝ) • fromH (t • b + u) i + (1 / 2 : ℝ) • (-fromH u i) =
            fromH ((t / 2) • b + 0) i := by
          ext r' c'
          dsimp only [fromH, H]; simp; ring
        rw [hmid, smul_eq_mul, smul_eq_mul] at hcv; exact hcv
      have hsum_L := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hconv_i i
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_L
      dsimp only [Pval] at hc0_le ⊢; linarith
    exact ne_bot_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe _) hlb)
  let φ : H → ℝ := fun u ↦ (w u).toReal
  have hφ_coe (u : H) : (φ u : EReal) = w u := EReal.coe_toReal (hw_ne_top u) (hw_ne_bot u)
  have hφ_le {t : ℝ} (ht : 0 ≤ t) {b : H} (hb : b ∈ C) (u : H) : φ u ≤ Pval t b u :=
    EReal.coe_le_coe_iff.mp ((hφ_coe u).trans_le (iInf₂_le_of_le t ht (iInf₂_le b hb)))
  have hφ_conv : ConvexOn ℝ Set.univ φ := by
    refine ⟨convex_univ, fun u₁ _ u₂ _ a₁ a₂ ha₁ ha₂ ha12 ↦ le_of_forall_pos_lt_add fun ε hε ↦ ?_⟩
    have hex₁ : ∃ t₁ : ℝ, 0 ≤ t₁ ∧ ∃ b₁ ∈ C, Pval t₁ b₁ u₁ < φ u₁ + ε / 2 := by
      by_contra! hall
      have hle : ((φ u₁ + ε / 2 : ℝ) : EReal) ≤ w u₁ :=
        le_iInf₂ fun t₁ ht₁ ↦ le_iInf₂ fun b₁ hb₁ ↦ EReal.coe_le_coe_iff.mpr (hall t₁ ht₁ b₁ hb₁)
      rw [← hφ_coe u₁, EReal.coe_le_coe_iff] at hle; linarith
    have hex₂ : ∃ t₂ : ℝ, 0 ≤ t₂ ∧ ∃ b₂ ∈ C, Pval t₂ b₂ u₂ < φ u₂ + ε / 2 := by
      by_contra! hall
      have hle : ((φ u₂ + ε / 2 : ℝ) : EReal) ≤ w u₂ :=
        le_iInf₂ fun t₂ ht₂ ↦ le_iInf₂ fun b₂ hb₂ ↦ EReal.coe_le_coe_iff.mpr (hall t₂ ht₂ b₂ hb₂)
      rw [← hφ_coe u₂, EReal.coe_le_coe_iff] at hle; linarith
    obtain ⟨t₁, ht₁, b₁, hb₁, hP₁⟩ := hex₁
    obtain ⟨t₂, ht₂, b₂, hb₂, hP₂⟩ := hex₂
    obtain ⟨t₃, ht₃, b₃, hb₃, htb₃, ht₃_eq⟩ : ∃ t₃ : ℝ, 0 ≤ t₃ ∧ ∃ b₃ ∈ C,
        t₃ • b₃ = (a₁ * t₁) • b₁ + (a₂ * t₂) • b₂ ∧ t₃ = a₁ * t₁ + a₂ * t₂ := by
      have hsum_mem : (a₁ * t₁) • b₁ + (a₂ * t₂) • b₂ ∈ (a₁ * t₁ + a₂ * t₂) • C := by
        simpa [Fin.sum_univ_two] using sum_mem_smul_convexHull h0S (Finset.univ : Finset (Fin 2))
          (t := ![a₁ * t₁, a₂ * t₂]) (x := ![(a₁ * t₁) • b₁, (a₂ * t₂) • b₂])
          (fun k _ ↦ by fin_cases k <;> [exact mul_nonneg ha₁ ht₁; exact mul_nonneg ha₂ ht₂])
          (fun k _ ↦ by fin_cases k <;> [exact ⟨b₁, hb₁, rfl⟩; exact ⟨b₂, hb₂, rfl⟩])
      rcases hsum_mem with ⟨b₃, hb₃, hb₃_eq⟩; dsimp only at hb₃_eq
      exact ⟨a₁ * t₁ + a₂ * t₂, add_nonneg (mul_nonneg ha₁ ht₁) (mul_nonneg ha₂ ht₂),
        b₃, hb₃, hb₃_eq, rfl⟩
    have hL_comb : ∑ i : ι, L (fromH (t₃ • b₃ + (a₁ • u₁ + a₂ • u₂)) i) (Y i) ≤
        a₁ * ∑ i : ι, L (fromH (t₁ • b₁ + u₁) i) (Y i) +
          a₂ * ∑ i : ι, L (fromH (t₂ • b₂ + u₂) i) (Y i) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hcv := (hL i).2 (x := fromH (t₁ • b₁ + u₁) i) (y := fromH (t₂ • b₂ + u₂) i)
        trivial trivial ha₁ ha₂ ha12
      have heq : a₁ • fromH (t₁ • b₁ + u₁) i + a₂ • fromH (t₂ • b₂ + u₂) i =
          fromH (t₃ • b₃ + (a₁ • u₁ + a₂ • u₂)) i := by
        rw [htb₃]; ext r' c'
        dsimp only [fromH, H]; simp; ring
      rw [heq, smul_eq_mul, smul_eq_mul] at hcv; exact hcv
    exact (hφ_le ht₃ hb₃ _).trans_lt
      (by simp only [smul_eq_mul]; dsimp only [Pval] at hP₁ hP₂ ⊢; rw [ht₃_eq] at *; nlinarith)
  have hφ_cont : Continuous φ := continuousOn_univ.mp (hφ_conv.continuousOn isOpen_univ)
  have hw_epi : Convex ℝ {p : H × ℝ | w p.1 ≤ p.2} := by
    convert hφ_conv.convex_epigraph using 1; ext ⟨u, r'⟩; simp [← hφ_coe u]
  have hw_lsc : LowerSemicontinuous w := by
    rw [show w = fun u ↦ (φ u : EReal) from funext fun u ↦ (hφ_coe u).symm]
    exact (continuous_coe_real_ereal.comp hφ_cont).lowerSemicontinuous
  refine hprimal_le_w0.trans (EReal.ge_of_forall_gt_iff_ge.1 fun t ht ↦ ?_)
  obtain ⟨ℓ, c₀, hℓ_le, hℓ0⟩ := TauCeti.exists_affine_le_of_lt hw_epi hw_lsc hw_ne_bot ht
  rw [map_zero, zero_add] at hℓ0; subst c₀
  let v_dual : H := (InnerProductSpace.toDual ℝ H).symm ℓ
  let V : ι → Matrix s c ℝ := fromH v_dual
  have hℓ_eq (R : ι → Matrix s c ℝ) : ℓ (toH R) = ∑ i : ι, ((V i)ᵀ * R i).trace := by
    have hv : ℓ (toH R) = ⟪v_dual, toH R⟫_ℝ :=
      (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := H)).symm
    rw [hv, PiLp.inner_apply, Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Matrix.frobeniusBilin_eq_trace_transpose_mul, Matrix.frobeniusBilin_apply]
    exact Finset.sum_congr rfl fun r' _ ↦ Finset.sum_congr rfl fun c' _ ↦ by
      simp only [RCLike.inner_apply, conj_trivial, toH, V, fromH, Matrix.of_apply]; ring
  have hV_feas : V ∈ dualFeasibleSet g X β := fun W₁ hW₁ ↦
    (frobNorm_le_iff_forall_trace_mul_le _ hβ).mpr fun W₂ hW₂ ↦ by
      have hb_mem : toH (fun i ↦ g (X i) W₁ * (-W₂)) ∈ C :=
        subset_convexHull ℝ S ⟨(W₁, -W₂), ⟨hW₁, show frobNorm (-W₂) ≤ 1 by rwa [frobNorm_neg]⟩, rfl⟩
      suffices h0 : 0 ≤ β - ((∑ i : ι, (V i)ᵀ * g (X i) W₁) * W₂).trace by linarith
      by_contra! hneg
      set a₀ : ℝ := ∑ i : ι, L 0 (Y i) - t
      set b₀ : ℝ := β - ((∑ i : ι, (V i)ᵀ * g (X i) W₁) * W₂).trace
      have hb₀_neg : b₀ < 0 := hneg
      set lam : ℝ := (|a₀| + 1) / (-b₀)
      have hlam : 0 < lam := div_pos (by positivity) (neg_pos.mpr hb₀_neg)
      have hm_le : ∑ i : ι, ((V i)ᵀ * (lam • (g (X i) W₁ * W₂))).trace + t ≤
          Pval lam (toH fun i ↦ g (X i) W₁ * (-W₂)) (toH fun i ↦ lam • (g (X i) W₁ * W₂)) := by
        rw [← hℓ_eq]
        exact (EReal.coe_le_coe_iff.mp ((hℓ_le _).trans_eq (hφ_coe _).symm)).trans
          (hφ_le hlam.le hb_mem _)
      have hzero (i : ι) : fromH (lam • toH (fun i' ↦ g (X i') W₁ * (-W₂)) +
          toH (fun i' ↦ lam • (g (X i') W₁ * W₂))) i = 0 := by
        ext r' c'; dsimp only [fromH, toH, H]; simp [Matrix.mul_neg]
      dsimp only [Pval] at hm_le
      simp_rw [hzero, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, ← Finset.mul_sum] at hm_le
      have htr_sum : ∑ i : ι, ((V i)ᵀ * (g (X i) W₁ * W₂)).trace =
          ((∑ i : ι, (V i)ᵀ * g (X i) W₁) * W₂).trace := by
        rw [Matrix.sum_mul, Matrix.trace_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [Matrix.mul_assoc]
      rw [htr_sum] at hm_le
      have hmul_b : lam * (-b₀) = |a₀| + 1 := div_mul_cancel₀ _ (neg_pos.mpr hb₀_neg).ne'
      nlinarith [le_abs_self a₀]
  have hconj_ub (R : ι → Matrix s c ℝ) :
      ∑ i : ι, (((V i)ᵀ * R i).trace - L (R i) (Y i)) ≤ -t := by
    have hm_le : ∑ i : ι, ((V i)ᵀ * R i).trace + t ≤ Pval 0 0 (toH R) := by
      rw [← hℓ_eq]
      exact (EReal.coe_le_coe_iff.mp ((hℓ_le _).trans_eq (hφ_coe _).symm)).trans
        (hφ_le le_rfl h0C _)
    have hfR (i : ι) : fromH ((0 : ℝ) • (0 : H) + toH R) i = R i := by
      ext r' c'; simp [fromH, toH]
    dsimp only [Pval] at hm_le
    simp_rw [hfR, mul_zero, add_zero] at hm_le
    rw [Finset.sum_sub_distrib]; linarith
  have hconj_ne_top (i₀ : ι) : lossConjugate L (V i₀) (Y i₀) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (EReal.coe_ne_top
      (-t + ∑ i ∈ Finset.univ.erase i₀, L 0 (Y i) : ℝ)) ?_
    rw [lossConjugate_eq_iSup_trace]; refine iSup_le fun R₀ ↦ EReal.coe_le_coe_iff.mpr ?_
    let R_single : ι → Matrix s c ℝ := Pi.single i₀ R₀
    have hu := hconj_ub R_single
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at hu
    simp only [R_single, Pi.single_eq_same] at hu
    have her : ∑ i ∈ Finset.univ.erase i₀,
        (((V i)ᵀ * R_single i).trace - L (R_single i) (Y i)) =
        -∑ i ∈ Finset.univ.erase i₀, L 0 (Y i) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp only [R_single, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hi), Matrix.mul_zero,
        Matrix.trace_zero, zero_sub]
    linarith
  set a : ι → ℝ := fun i ↦ (lossConjugate L (V i) (Y i)).toReal
  have ha_coe (i : ι) : (a i : EReal) = lossConjugate L (V i) (Y i) :=
    EReal.coe_toReal (hconj_ne_top i) (lossConjugate_ne_bot L (V i) (Y i))
  have hsum_a : ∑ i : ι, a i ≤ -t := le_of_forall_pos_lt_add fun ε hε ↦ by
    set δ : ℝ := ε / ((Fintype.card ι : ℝ) + 1)
    have hδ : 0 < δ := div_pos hε (by positivity)
    have hex (i : ι) : ∃ R : Matrix s c ℝ, a i - δ < ((V i)ᵀ * R).trace - L R (Y i) := by
      have hlt : ((a i - δ : ℝ) : EReal) < lossConjugate L (V i) (Y i) := by
        rw [← ha_coe i, EReal.coe_lt_coe_iff]; linarith
      rw [lossConjugate_eq_iSup_trace, lt_iSup_iff] at hlt
      obtain ⟨R, hR⟩ := hlt; exact ⟨R, EReal.coe_lt_coe_iff.mp hR⟩
    choose R hR using hex
    have hsum_R := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ (hR i).le
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum_R
    have hcard_δ : (Fintype.card ι : ℝ) * δ < ε := by
      dsimp only [δ]; rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; linarith
    have hub := hconj_ub R; rw [Finset.sum_sub_distrib] at hub; linarith
  refine le_iSup₂_of_le V hV_feas ?_
  have hgoal : (t : EReal) ≤ ((-∑ i : ι, a i : ℝ) : EReal) :=
    EReal.coe_le_coe_iff.mpr (by linarith)
  rwa [EReal.coe_neg, ereal_coe_finset_sum, show ∑ i : ι, (a i : EReal) =
    ∑ i : ι, lossConjugate L (V i) (Y i) by simp_rw [ha_coe]] at hgoal

end GeneralLemmaDuality

end Papers.arxiv_2205_08078
