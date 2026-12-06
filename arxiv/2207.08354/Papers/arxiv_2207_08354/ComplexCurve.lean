module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chinmay Ghosh, Soumen Mondal, "Integration
   of Bicomplex Valued Function along Hyperbolic Curve", arXiv:2207.08354,
   https://arxiv.org/abs/2207.08354v1, DOI: https://doi.org/10.11568/kjm.2023.31.3.323. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_08354.ComplexStieltjes
public import Mathlib.Topology.EMetricSpace.VariationOnFromTo
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Order.Interval.Finite
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Complex Line Integrals and Arclength Integrals along Rectifiable Curves

This module formalizes complex line integrals `∫_γ f dz` and arclength integrals `∫_γ f |dz|`
along rectifiable curves `γ : ℝ → ℂ` on `[a, b]`, following John B. Conway, *Functions of One
Complex Variable I* (2nd ed., 1978, Chapter IV, §1, Propositions 1.13 and 1.17, Theorem 1.18, and
Corollary 1.22). These theorems provide the idempotent-component results for bicomplex line
integrals along rectifiable hyperbolic paths in Chinmay Ghosh and Soumen Mondal, *Integration of
Bicomplex Valued Function along Hyperbolic Curve* (`arXiv:2207.08354v1`).

## Main declarations

* `Papers.arxiv_2207_08354.complexLineIntegral` and
  `Papers.arxiv_2207_08354.complexArclengthIntegral`: line and arclength integrals along
  rectifiable curves, invariance under continuous monotone reparametrizations, orientation
  reversal, modulus-arclength bounds, translation invariance, and the fundamental theorem of
  calculus along arbitrary rectifiable curves in open subsets of `ℂ`.

## Source correspondence

* Conway (1978), Chapter IV, §1, Propositions 1.13 and 1.17, Theorem 1.18, Corollary 1.22 (cited
  in `arXiv:2207.08354v1`, §3):
  `complexLineIntegral_comp_monotone`, `complexLineIntegral_neg_param`,
  `norm_complexLineIntegral_le_re_complexArclengthIntegral`,
  `re_complexArclengthIntegral_le_mul_sSup`, `complexLineIntegral_add_const`,
  `complexLineIntegral_eq_sub_of_hasDerivAt`, `complexLineIntegral_eq_zero_of_closed`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2207_08354

open Filter MeasureTheory Set Topology
open scoped ENNReal ContDiff

/-- The complex line integral `∫_γ f dz = ∫_a^b (f ∘ γ) dγ` of `f : ℂ → ℂ` along `γ : ℝ → ℂ`. -/
@[expose] def complexLineIntegral (f : ℂ → ℂ) (γ : ℝ → ℂ) (a b : ℝ) : ℂ :=
  complexStieltjesIntegral (f ∘ γ) γ a b

/-- Unfolding formula for `complexLineIntegral`. -/
theorem complexLineIntegral_def (f : ℂ → ℂ) (γ : ℝ → ℂ) (a b : ℝ) :
    complexLineIntegral f γ a b = complexStieltjesIntegral (f ∘ γ) γ a b := rfl

/-- The complex arclength integral `∫_γ f |dz| = ∫_a^b f(γ(t)) dv_γ(t)` with respect to the
cumulative arclength `t ↦ (variationOnFromTo γ (Set.Icc a b) a t : ℂ)`. -/
@[expose] def complexArclengthIntegral (f : ℂ → ℂ) (γ : ℝ → ℂ) (a b : ℝ) : ℂ :=
  complexStieltjesIntegral (f ∘ γ) (fun t ↦ (variationOnFromTo γ (Set.Icc a b) a t : ℂ)) a b

/-- Unfolding formula for `complexArclengthIntegral`. -/
theorem complexArclengthIntegral_def (f : ℂ → ℂ) (γ : ℝ → ℂ) (a b : ℝ) :
    complexArclengthIntegral f γ a b =
      complexStieltjesIntegral (f ∘ γ)
        (fun t ↦ (variationOnFromTo γ (Set.Icc a b) a t : ℂ)) a b := rfl

private theorem boundedVariationOn_ofReal_variationOnFromTo {γ : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hγ : BoundedVariationOn γ (Set.Icc a b)) :
    BoundedVariationOn (fun t ↦ (variationOnFromTo γ (Set.Icc a b) a t : ℂ)) (Set.Icc a b) := by
  let v := variationOnFromTo γ (Set.Icc a b) a
  have hmono : MonotoneOn v (Set.Icc a b) :=
    variationOnFromTo.monotoneOn hγ.locallyBoundedVariationOn (Set.left_mem_Icc.mpr hab)
  have hbv_real : BoundedVariationOn v (Set.Icc a b) :=
    hmono.boundedVariationOn (C := v b) fun t ht ↦ by
      have h0 : 0 ≤ v t := by
        simpa [v, variationOnFromTo.self] using hmono (Set.left_mem_Icc.mpr hab) ht ht.1
      rw [abs_of_nonneg h0]
      exact hmono ht (Set.right_mem_Icc.mpr hab) ht.2
  have heq : eVariationOn (Complex.ofReal ∘ v) (Set.Icc a b) = eVariationOn v (Set.Icc a b) :=
    eVariationOn.comp_eq_of_edist_eq fun x _ y _ ↦ by
      rw [edist_dist, edist_dist, Real.dist_eq, dist_eq_norm]
      norm_cast
  change eVariationOn (Complex.ofReal ∘ v) (Set.Icc a b) ≠ ⊤
  rw [heq]; exact hbv_real

/-- For any monotone surjection `ψ : Fin (N + 1) → Fin (M + 1)` with `ψ 0 = 0` and
`ψ (last N) = last M`, every `k : Fin M` is realized by a unique jump `j = monoStep ψ ... k`
with `ψ j.castSucc = k.castSucc` and `ψ j.succ = k.succ`. -/
private def monoStep {N M : ℕ} (ψ : Fin (N + 1) → Fin (M + 1)) (h0 : ψ 0 = 0)
    (hlast : ψ (Fin.last N) = Fin.last M) (k : Fin M) : Fin N :=
  let U : Finset (Fin (N + 1)) := Finset.univ.filter (fun i ↦ ψ i ≤ k.castSucc)
  have h0U : (0 : Fin (N + 1)) ∈ U :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0 ▸ Fin.zero_le _⟩
  let i₀ := U.max' ⟨0, h0U⟩
  have hi₀_le : ψ i₀ ≤ k.castSucc := (Finset.mem_filter.mp (Finset.max'_mem U ⟨0, h0U⟩)).2
  have hi₀_lt : i₀ < Fin.last N := lt_of_le_of_ne (Fin.le_last i₀) fun heq ↦
    not_lt_of_ge (hlast ▸ heq ▸ hi₀_le)
      (lt_of_lt_of_le Fin.castSucc_lt_succ (Fin.le_last k.succ))
  ⟨i₀.1, hi₀_lt⟩

private theorem monoStep_spec {N M : ℕ} {ψ : Fin (N + 1) → Fin (M + 1)}
    (hmono : Monotone ψ) (hsurj : Function.Surjective ψ) (h0 : ψ 0 = 0)
    (hlast : ψ (Fin.last N) = Fin.last M) (k : Fin M) :
    ψ (monoStep ψ h0 hlast k).castSucc = k.castSucc ∧
      ψ (monoStep ψ h0 hlast k).succ = k.succ := by
  let U : Finset (Fin (N + 1)) := Finset.univ.filter (fun i ↦ ψ i ≤ k.castSucc)
  have h0U : (0 : Fin (N + 1)) ∈ U :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0 ▸ Fin.zero_le _⟩
  let i₀ := U.max' ⟨0, h0U⟩
  have hi₀_le : ψ i₀ ≤ k.castSucc := (Finset.mem_filter.mp (Finset.max'_mem U ⟨0, h0U⟩)).2
  have hj_cast : (monoStep ψ h0 hlast k).castSucc = i₀ := Fin.ext rfl
  have hlt_succ : i₀ < (monoStep ψ h0 hlast k).succ := hj_cast ▸ Fin.castSucc_lt_succ
  have hgt : k.castSucc < ψ (monoStep ψ h0 hlast k).succ := by
    by_contra hnot; push Not at hnot
    exact not_lt_of_ge
      (Finset.le_max' U _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot⟩)) hlt_succ
  have hgt_val : k.1 < (ψ (monoStep ψ h0 hlast k).succ).1 := hgt
  refine ⟨le_antisymm (hj_cast ▸ hi₀_le) ?_,
    le_antisymm ?_ (Fin.mk_le_of_le_val (Nat.succ_le_of_lt hgt_val))⟩
  · by_contra hlt; push Not at hlt
    obtain ⟨m, hm⟩ := hsurj k.castSucc
    have hmj : (monoStep ψ h0 hlast k).1 < m.1 := by
      change (monoStep ψ h0 hlast k).castSucc < m
      by_contra hle; push Not at hle; exact not_le_of_gt (hm ▸ hlt) (hmono hle)
    exact not_lt_of_ge (hm ▸ hmono (Fin.mk_le_of_le_val (Nat.succ_le_of_lt hmj))) hgt
  · obtain ⟨m, hm⟩ := hsurj k.succ
    have hmj : (monoStep ψ h0 hlast k).1 < m.1 := by
      change i₀ < m
      by_contra hle; push Not at hle
      exact not_lt_of_ge (hm ▸ (hmono hle).trans hi₀_le) Fin.castSucc_lt_succ
    exact hm ▸ hmono (Fin.mk_le_of_le_val (Nat.succ_le_of_lt hmj))

/-- If `P` and `Q` are partitions and `ψ : Fin (Q.n + 1) → Fin (P.n + 1)` is a monotone surjection
with `ψ 0 = 0`, `ψ (last Q.n) = last P.n`, and `P.pts (ψ i) = φ (Q.pts i)`, then `P.mesh < δ₁`
whenever consecutive `φ (Q.pts j)` steps are `< δ₁`, and left-endpoint Stieltjes sums coincide. -/
private theorem stieltjesSum_eq_and_mesh_lt_of_monotone_pts
    {g γ : ℝ → ℂ} {φ : ℝ → ℝ} {a b c d δ₁ : ℝ}
    (Q : RealPartition c d) (P : RealPartition a b)
    (ψ : Fin (Q.n + 1) → Fin (P.n + 1)) (hψ_pts : ∀ i, P.pts (ψ i) = φ (Q.pts i))
    (hψ_mono : Monotone ψ) (hψ_surj : Function.Surjective ψ)
    (hψ0 : ψ 0 = 0) (hψlast : ψ (Fin.last Q.n) = Fin.last P.n)
    (hstep_lt : ∀ j : Fin Q.n, φ (Q.pts j.succ) - φ (Q.pts j.castSucc) < δ₁) :
    P.mesh < δ₁ ∧
      realStieltjesSum (g ∘ φ) (γ ∘ φ) Q (fun j ↦ Q.pts j.castSucc) =
        realStieltjesSum g γ P (fun k ↦ P.pts k.castSucc) := by
  let step := monoStep ψ hψ0 hψlast
  have hstep : ∀ k, ψ (step k).castSucc = k.castSucc ∧ ψ (step k).succ = k.succ :=
    monoStep_spec hψ_mono hψ_surj hψ0 hψlast
  have hstep_inj : Function.Injective step := fun k₁ k₂ hk ↦
    Fin.castSucc_inj.mp (((hstep k₁).1.symm.trans (congrArg (fun j ↦ ψ j.castSucc) hk)).trans
      (hstep k₂).1)
  refine ⟨(P.mesh_lt_iff).mpr fun k ↦ ?_, ?_⟩
  · have heq : P.pts k.succ - P.pts k.castSucc =
        φ (Q.pts (step k).succ) - φ (Q.pts (step k).castSucc) := by
      rw [← (hstep k).1, ← (hstep k).2, hψ_pts, hψ_pts]
    exact heq.trans_lt (hstep_lt (step k))
  · rw [realStieltjesSum_def, realStieltjesSum_def]
    let term : Fin Q.n → ℂ := fun j ↦
      (g ∘ φ) (Q.pts j.castSucc) * ((γ ∘ φ) (Q.pts j.succ) - (γ ∘ φ) (Q.pts j.castSucc))
    have hterm : ∀ k : Fin P.n,
        g (P.pts k.castSucc) * (γ (P.pts k.succ) - γ (P.pts k.castSucc)) = term (step k) :=
      fun k ↦ by
        rcases hstep k with ⟨e0, e1⟩
        dsimp only [term, Function.comp_apply]
        rw [← hψ_pts, ← hψ_pts, e0, e1]
    rw [Finset.sum_congr rfl fun k _ ↦ hterm k,
      ← Finset.sum_image (f := term) (fun _ _ _ _ hxy ↦ hstep_inj hxy)]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj_not ↦ ?_
    have hψ_eq : ψ j.castSucc = ψ j.succ := by
      apply le_antisymm (hψ_mono Fin.castSucc_lt_succ.le)
      by_contra hlt; push Not at hlt
      let k : Fin P.n := ⟨(ψ j.castSucc).1, lt_of_lt_of_le hlt (Nat.le_of_lt_succ (ψ j.succ).2)⟩
      have hk_cast : k.castSucc = ψ j.castSucc := Fin.ext rfl
      have hjk : step k = j := by
        apply le_antisymm
        · by_contra hgt; push Not at hgt
          have hgt_val : j.1 < (step k).1 := hgt
          have hle_step : j.succ ≤ (step k).castSucc :=
            Fin.mk_le_of_le_val (Nat.succ_le_of_lt hgt_val)
          have hψ_le : ψ j.succ ≤ ψ j.castSucc :=
            hk_cast ▸ (hstep k).1 ▸ hψ_mono hle_step
          exact not_lt_of_ge hψ_le hlt
        · by_contra hlt'; push Not at hlt'
          have hlt_val : (step k).1 < j.1 := hlt'
          have hle_step : (step k).succ ≤ j.castSucc :=
            Fin.mk_le_of_le_val (Nat.succ_le_of_lt hlt_val)
          have hψ_le : k.succ ≤ k.castSucc := by
            calc
              k.succ = ψ (step k).succ := (hstep k).2.symm
              _ ≤ ψ j.castSucc := hψ_mono hle_step
              _ = k.castSucc := hk_cast.symm
          exact not_lt_of_ge hψ_le Fin.castSucc_lt_succ
      exact hj_not (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hjk⟩)
    have hφ_eq : φ (Q.pts j.succ) = φ (Q.pts j.castSucc) := by rw [← hψ_pts, ← hψ_pts, hψ_eq]
    simp [term, Function.comp_apply, hφ_eq]

private theorem exists_image_partition_of_monotoneOn {φ : ℝ → ℝ} {a b c d : ℝ}
    (hab_lt : a < b) (hφ_mono : MonotoneOn φ (Set.Icc c d))
    (hφc : φ c = a) (hφd : φ d = b) (hmaps : MapsTo φ (Set.Icc c d) (Set.Icc a b))
    (Q : RealPartition c d) :
    ∃ (P : RealPartition a b) (ψ : Fin (Q.n + 1) → Fin (P.n + 1)),
      (∀ i, P.pts (ψ i) = φ (Q.pts i)) ∧ Monotone ψ ∧ Function.Surjective ψ ∧
        ψ 0 = 0 ∧ ψ (Fin.last Q.n) = Fin.last P.n := by
  classical
  let S : Finset ℝ := Q.support.image φ
  have haS : a ∈ S := hφc ▸ Finset.mem_image_of_mem φ Q.fst_mem_support
  have hbS : b ∈ S := hφd ▸ Finset.mem_image_of_mem φ Q.snd_mem_support
  have hS_sub : (S : Set ℝ) ⊆ Set.Icc a b := fun x hx ↦ by
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨t, ht, rfl⟩
    exact hmaps (Q.coe_support_subset_Icc ht)
  let P := RealPartition.ofFinset S hab_lt haS hbS hS_sub
  have hP_supp : P.support = S := RealPartition.support_ofFinset S hab_lt haS hbS hS_sub
  have hφ_in_P : ∀ i, φ (Q.pts i) ∈ P.support := fun i ↦ by
    rw [hP_supp]; exact Finset.mem_image_of_mem φ (Q.pts_mem_support i)
  let ψ : Fin (Q.n + 1) → Fin (P.n + 1) := fun i ↦ (P.mem_support_iff.mp (hφ_in_P i)).choose
  have hψ_pts : ∀ i, P.pts (ψ i) = φ (Q.pts i) :=
    fun i ↦ (P.mem_support_iff.mp (hφ_in_P i)).choose_spec
  refine ⟨P, ψ, hψ_pts, fun i j hij ↦ P.strictMono.le_iff_le.mp (by
      rw [hψ_pts, hψ_pts]
      exact hφ_mono (Q.pts_mem_Icc i) (Q.pts_mem_Icc j) (Q.strictMono.monotone hij)),
    fun r ↦ ?_,
    P.strictMono.injective (by rw [hψ_pts, Q.pts_zero, hφc, P.pts_zero]),
    P.strictMono.injective (by rw [hψ_pts, Q.pts_last, hφd, P.pts_last])⟩
  have hrS : P.pts r ∈ S := by rw [← hP_supp]; exact P.pts_mem_support r
  rcases Finset.mem_image.mp hrS with ⟨t, ht, hφt⟩
  rcases Q.mem_support_iff.mp ht with ⟨i, rfl⟩
  exact ⟨i, P.strictMono.injective ((hψ_pts i).trans hφt)⟩

/-- Invariance of `complexStieltjesIntegral (g ∘ φ) (γ ∘ φ) c d` under any continuous monotone
surjective reparametrization `φ : [c, d] → [a, b]`. -/
theorem complexStieltjesIntegral_comp_monotone {g γ : ℝ → ℂ} {φ : ℝ → ℝ} {a b c d : ℝ}
    (hcd : c ≤ d) (hφ_cont : ContinuousOn φ (Set.Icc c d))
    (hφ_mono : MonotoneOn φ (Set.Icc c d)) (hφc : φ c = a) (hφd : φ d = b)
    (hg : ContinuousOn g (Set.Icc a b)) (hγ : BoundedVariationOn γ (Set.Icc a b)) :
    complexStieltjesIntegral (g ∘ φ) (γ ∘ φ) c d = complexStieltjesIntegral g γ a b := by
  have hab : a ≤ b :=
    hφc ▸ hφd ▸ hφ_mono (Set.left_mem_Icc.mpr hcd) (Set.right_mem_Icc.mpr hcd) hcd
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · rw [complexStieltjesIntegral_of_le g γ le_rfl]
    have hconst : ∀ t ∈ Set.Icc c d, φ t = a := fun t ht ↦ le_antisymm
      (hφd ▸ hφ_mono ht (Set.right_mem_Icc.mpr hcd) ht.2)
      (hφc ▸ hφ_mono (Set.left_mem_Icc.mpr hcd) ht ht.1)
    rcases eq_or_lt_of_le hcd with rfl | hcd_lt
    · exact complexStieltjesIntegral_of_le _ _ le_rfl
    · refine ((hasComplexStieltjesIntegral_iff_of_lt hcd_lt).mpr fun ε hε ↦
        ⟨1, zero_lt_one, fun P τ _ _ ↦ ?_⟩).complexStieltjesIntegral_eq
      have hzero : realStieltjesSum (g ∘ φ) (γ ∘ φ) P τ = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by
          simp [Function.comp_apply, hconst _ (P.pts_mem_Icc k.succ),
            hconst _ (P.pts_mem_Icc k.castSucc)]
      simpa [hzero] using hε
  have hcd_lt : c < d := lt_of_le_of_ne hcd fun heq ↦ hab_lt.ne (hφc.symm.trans (heq ▸ hφd))
  have himg : φ '' Set.Icc c d = Set.Icc a b := by
    rw [hφ_cont.image_Icc_of_monotoneOn hcd hφ_mono, hφc, hφd]
  have hmaps : MapsTo φ (Set.Icc c d) (Set.Icc a b) := fun t ht ↦ himg ▸ mem_image_of_mem φ ht
  have hgφ : ContinuousOn (g ∘ φ) (Set.Icc c d) := hg.comp hφ_cont hmaps
  have hγφ : BoundedVariationOn (γ ∘ φ) (Set.Icc c d) := by
    rw [BoundedVariationOn, eVariationOn.comp_eq_of_monotoneOn γ φ hφ_mono, himg]; exact hγ
  have H_ab := (hasComplexStieltjesIntegral_iff_of_lt hab_lt).mp
    (hasComplexStieltjesIntegral_of_continuousOn_boundedVariationOn hg hγ)
  have H_cd := (hasComplexStieltjesIntegral_iff_of_lt hcd_lt).mp
    (hasComplexStieltjesIntegral_of_continuousOn_boundedVariationOn hgφ hγφ)
  by_contra hne
  let D := complexStieltjesIntegral (g ∘ φ) (γ ∘ φ) c d - complexStieltjesIntegral g γ a b
  have hD : 0 < ‖D‖ / 2 := half_pos (norm_sub_pos_iff.mpr hne)
  obtain ⟨δ₁, hδ₁, B₁⟩ := H_ab (‖D‖ / 2) hD
  obtain ⟨δ₂, hδ₂, B₂⟩ := H_cd (‖D‖ / 2) hD
  obtain ⟨η, hη, hη_uc⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hφ_cont) δ₁ hδ₁
  obtain ⟨N, hN, hmesh_cd⟩ := RealPartition.exists_uniform_mesh_lt hcd_lt (lt_min hδ₂ hη)
  let Q := RealPartition.uniform hcd_lt N hN
  obtain ⟨P, ψ, hψ_pts, hψ_mono, hψ_surj, hψ0, hψlast⟩ :=
    exists_image_partition_of_monotoneOn hab_lt hφ_mono hφc hφd hmaps Q
  obtain ⟨hP_mesh, hsum_eq⟩ := stieltjesSum_eq_and_mesh_lt_of_monotone_pts
    (g := g) (γ := γ) Q P ψ hψ_pts hψ_mono hψ_surj hψ0 hψlast fun j ↦ by
      have hdist_Q : dist (Q.pts j.succ) (Q.pts j.castSucc) < η := by
        rw [Real.dist_eq, abs_of_pos (Q.sub_pts_pos j)]
        exact (Q.mesh_lt_iff.mp (lt_of_lt_of_le hmesh_cd (min_le_right _ _))) j
      have hφ_lt := hη_uc (Q.pts j.succ) (Q.pts_mem_Icc _) (Q.pts j.castSucc) (Q.pts_mem_Icc _)
        hdist_Q
      rw [Real.dist_eq] at hφ_lt
      exact (le_abs_self _).trans_lt hφ_lt
  have b_cd := B₂ Q _ (lt_of_lt_of_le hmesh_cd (min_le_left _ _)) (isValidTag_castSucc Q)
  have b_ab := B₁ P _ hP_mesh (isValidTag_castSucc P)
  rw [← hsum_eq] at b_ab
  have hlt_self : ‖D‖ < ‖D‖ := by
    calc
      ‖D‖ = ‖(complexStieltjesIntegral (g ∘ φ) (γ ∘ φ) c d -
                realStieltjesSum (g ∘ φ) (γ ∘ φ) Q (fun j ↦ Q.pts j.castSucc)) -
              (complexStieltjesIntegral g γ a b -
                realStieltjesSum (g ∘ φ) (γ ∘ φ) Q (fun j ↦ Q.pts j.castSucc))‖ := by
        dsimp only [D]; ring_nf
      _ ≤ ‖complexStieltjesIntegral (g ∘ φ) (γ ∘ φ) c d -
            realStieltjesSum (g ∘ φ) (γ ∘ φ) Q (fun j ↦ Q.pts j.castSucc)‖ +
          ‖complexStieltjesIntegral g γ a b -
            realStieltjesSum (g ∘ φ) (γ ∘ φ) Q (fun j ↦ Q.pts j.castSucc)‖ := norm_sub_le _ _
      _ < ‖D‖ / 2 + ‖D‖ / 2 := add_lt_add b_cd b_ab
      _ = ‖D‖ := add_halves ‖D‖
  exact lt_irrefl _ hlt_self

/-- Invariance of `complexLineIntegral` under continuous monotone reparametrizations. -/
theorem complexLineIntegral_comp_monotone {f : ℂ → ℂ} {γ : ℝ → ℂ} {φ : ℝ → ℝ} {a b c d : ℝ}
    (hcd : c ≤ d) (hφ_cont : ContinuousOn φ (Set.Icc c d))
    (hφ_mono : MonotoneOn φ (Set.Icc c d)) (hφc : φ c = a) (hφd : φ d = b)
    (hf : ContinuousOn (f ∘ γ) (Set.Icc a b)) (hγ : BoundedVariationOn γ (Set.Icc a b)) :
    complexLineIntegral f (γ ∘ φ) c d = complexLineIntegral f γ a b := by
  rw [complexLineIntegral_def, complexLineIntegral_def, ← Function.comp_assoc]
  exact complexStieltjesIntegral_comp_monotone hcd hφ_cont hφ_mono hφc hφd hf hγ

/-- Orientation-reversal identity `∫_{-γ} f dz = - ∫_γ f dz` along `t ↦ γ (-t)` on `[-b, -a]`. -/
theorem complexLineIntegral_neg_param {f : ℂ → ℂ} {γ : ℝ → ℂ} {a b : ℝ}
    (hf : ContinuousOn (f ∘ γ) (Set.Icc a b)) (hγ : BoundedVariationOn γ (Set.Icc a b)) :
    complexLineIntegral f (fun t ↦ γ (-t)) (-b) (-a) = - complexLineIntegral f γ a b := by
  rcases lt_or_ge a b with hab | hba
  · have hneg_lt : -b < -a := neg_lt_neg hab
    have himg : (fun t : ℝ ↦ -t) '' Set.Icc (-b) (-a) = Set.Icc a b := by simp
    have hf_neg : ContinuousOn (f ∘ fun t ↦ γ (-t)) (Set.Icc (-b) (-a)) :=
      hf.comp continuous_neg.continuousOn fun t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hγ_neg : BoundedVariationOn (fun t ↦ γ (-t)) (Set.Icc (-b) (-a)) := by
      have hanti : AntitoneOn (fun t : ℝ ↦ -t) (Set.Icc (-b) (-a)) := fun _ _ _ _ h ↦ neg_le_neg h
      change eVariationOn (γ ∘ fun t : ℝ ↦ -t) (Set.Icc (-b) (-a)) ≠ ⊤
      rw [eVariationOn.comp_eq_of_antitoneOn γ _ hanti, himg]; exact hγ
    suffices HasComplexStieltjesIntegral (f ∘ fun t ↦ γ (-t)) (fun t ↦ γ (-t)) (-b) (-a)
        (- complexLineIntegral f γ a b) from this.complexStieltjesIntegral_eq
    rw [hasComplexStieltjesIntegral_iff_of_lt hneg_lt]
    have H := (hasComplexStieltjesIntegral_iff_of_lt hab).mp
      (hasComplexStieltjesIntegral_of_continuousOn_boundedVariationOn hf hγ)
    intro ε hε
    obtain ⟨δ, hδ, B⟩ := H ε hε
    refine ⟨δ, hδ, fun P τ hP hτ ↦ ?_⟩
    let P' : RealPartition a b :=
      { n := P.n
        hn := P.hn
        pts := fun i ↦ - P.pts (Fin.rev i)
        pts_zero := by simp [Fin.rev_zero, P.pts_last]
        pts_last := by simp [Fin.rev_last, P.pts_zero]
        strictMono := fun _ _ hij ↦ neg_lt_neg (P.strictMono (Fin.rev_lt_rev.mpr hij)) }
    let τ' : Fin P'.n → ℝ := fun k ↦ - τ (Fin.rev k)
    have hP'_sub : ∀ k : Fin P.n, P'.pts (Fin.rev k).succ - P'.pts (Fin.rev k).castSucc =
        P.pts k.succ - P.pts k.castSucc := fun k ↦ by
      dsimp [P']
      rw [Fin.rev_succ, Fin.rev_castSucc, k.rev_rev]
      ring
    have hP'_mesh : P'.mesh < δ := by
      rw [RealPartition.mesh_lt_iff]; intro j
      obtain ⟨k, rfl⟩ := Fin.rev_surjective j
      rw [hP'_sub]; exact P.mesh_lt_iff.mp hP k
    have hτ' : IsValidTag P' τ' := (isValidTag_iff P' τ').mpr fun j ↦ by
      obtain ⟨k, rfl⟩ := Fin.rev_surjective j
      dsimp [P', τ']
      rw [Fin.rev_castSucc, Fin.rev_succ, k.rev_rev]
      exact ⟨neg_le_neg ((isValidTag_iff P τ).mp hτ k).2,
        neg_le_neg ((isValidTag_iff P τ).mp hτ k).1⟩
    have hsum_neg : realStieltjesSum (f ∘ fun t ↦ γ (-t)) (fun t ↦ γ (-t)) P τ =
        - realStieltjesSum (f ∘ γ) γ P' τ' := by
      rw [realStieltjesSum_def, realStieltjesSum_def, ← Finset.sum_neg_distrib,
        ← Equiv.sum_comp Fin.revPerm]
      refine Finset.sum_congr rfl fun (k : Fin P.n) _ ↦ ?_
      have hperm : Fin.revPerm k = k.rev := rfl
      rw [hperm]
      dsimp [P', τ', Function.comp_apply]
      rw [Fin.rev_castSucc, Fin.rev_succ]
      ring
    have hb := B P' τ' hP'_mesh hτ'
    rw [hsum_neg, complexLineIntegral_def]
    have heq : - complexStieltjesIntegral (f ∘ γ) γ a b - - realStieltjesSum (f ∘ γ) γ P' τ' =
        -(complexStieltjesIntegral (f ∘ γ) γ a b - realStieltjesSum (f ∘ γ) γ P' τ') := by ring
    rwa [heq, norm_neg]
  · have hneg_le : -a ≤ -b := neg_le_neg hba
    simp [complexLineIntegral_def, hba, hneg_le]

/-- Triangle inequality `‖∫_γ f dz‖ ≤ Re (∫_γ ‖f‖ |dz|)` against the arclength integral. -/
theorem norm_complexLineIntegral_le_re_complexArclengthIntegral {f : ℂ → ℂ} {γ : ℝ → ℂ}
    {a b : ℝ} (hab : a ≤ b) (hγ_cont : ContinuousOn γ (Set.Icc a b))
    (hγ_bv : BoundedVariationOn γ (Set.Icc a b)) (hf : ContinuousOn f (γ '' Set.Icc a b)) :
    ‖complexLineIntegral f γ a b‖ ≤
      (complexArclengthIntegral (fun z ↦ (‖f z‖ : ℂ)) γ a b).re := by
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · simp [complexLineIntegral_def, complexArclengthIntegral_def]
  have hfγ : ContinuousOn (f ∘ γ) (Set.Icc a b) := hf.comp hγ_cont (mapsTo_image γ _)
  have hnfγ : ContinuousOn ((fun z ↦ (‖f z‖ : ℂ)) ∘ γ) (Set.Icc a b) :=
    Complex.continuous_ofReal.continuousOn.comp (continuous_norm.continuousOn.comp hfγ
      (mapsTo_univ _ _)) (mapsTo_univ _ _)
  let v : ℝ → ℂ := fun t ↦ (variationOnFromTo γ (Set.Icc a b) a t : ℂ)
  have hv_bv : BoundedVariationOn v (Set.Icc a b) :=
    boundedVariationOn_ofReal_variationOnFromTo hab hγ_bv
  have H₁ := (hasComplexStieltjesIntegral_iff_of_lt hab_lt).mp
    (hasComplexStieltjesIntegral_of_continuousOn_boundedVariationOn hfγ hγ_bv)
  have H₂ := (hasComplexStieltjesIntegral_iff_of_lt hab_lt).mp
    (hasComplexStieltjesIntegral_of_continuousOn_boundedVariationOn hnfγ hv_bv)
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  obtain ⟨δ₁, hδ₁, B₁⟩ := H₁ (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂, B₂⟩ := H₂ (ε / 2) (half_pos hε)
  obtain ⟨N, hN, hmesh⟩ := RealPartition.exists_uniform_mesh_lt hab_lt (lt_min hδ₁ hδ₂)
  let P := RealPartition.uniform hab_lt N hN
  let τ : Fin P.n → ℝ := fun k ↦ P.pts k.castSucc
  have b₁ := B₁ P τ (lt_of_lt_of_le hmesh (min_le_left _ _)) (isValidTag_castSucc P)
  have b₂ := B₂ P τ (lt_of_lt_of_le hmesh (min_le_right _ _)) (isValidTag_castSucc P)
  have hsum_le : ‖realStieltjesSum (f ∘ γ) γ P τ‖ ≤
      (realStieltjesSum ((fun z ↦ (‖f z‖ : ℂ)) ∘ γ) v P τ).re := by
    have hre : (realStieltjesSum ((fun z ↦ (‖f z‖ : ℂ)) ∘ γ) v P τ).re =
        ∑ k : Fin P.n, ‖f (γ (τ k))‖ *
          (variationOnFromTo γ (Set.Icc a b) a (P.pts k.succ) -
            variationOnFromTo γ (Set.Icc a b) a (P.pts k.castSucc)) := by
      rw [realStieltjesSum_def]
      have hcast : (∑ k : Fin P.n, ((fun z ↦ (‖f z‖ : ℂ)) ∘ γ) (τ k) *
          (v (P.pts k.succ) - v (P.pts k.castSucc))) =
          ((∑ k : Fin P.n, ‖f (γ (τ k))‖ *
            (variationOnFromTo γ (Set.Icc a b) a (P.pts k.succ) -
              variationOnFromTo γ (Set.Icc a b) a (P.pts k.castSucc)) : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hcast, Complex.ofReal_re]
    rw [hre, realStieltjesSum_def]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [norm_mul, Function.comp_apply]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have hdiff := variationOnFromTo.sub_right hγ_bv.locallyBoundedVariationOn
      (Set.left_mem_Icc.mpr hab) (P.pts_mem_Icc k.succ) (P.pts_mem_Icc k.castSucc)
    have hsub : Set.Icc (P.pts k.castSucc) (P.pts k.succ) ⊆ Set.Icc a b :=
      Set.Icc_subset_Icc (P.pts_mem_Icc k.castSucc).1 (P.pts_mem_Icc k.succ).2
    rw [hdiff, variationOnFromTo.eq_of_le _ _ (P.pts_castSucc_lt_succ k).le,
      Set.inter_eq_right.mpr hsub]
    have hed : edist (γ (P.pts k.succ)) (γ (P.pts k.castSucc)) ≤
        eVariationOn γ (Set.Icc (P.pts k.castSucc) (P.pts k.succ)) := by
      rw [edist_comm]
      exact eVariationOn.edist_le γ
        (Set.left_mem_Icc.mpr (P.pts_castSucc_lt_succ k).le)
        (Set.right_mem_Icc.mpr (P.pts_castSucc_lt_succ k).le)
    rw [edist_dist, dist_eq_norm] at hed
    have hto := ENNReal.toReal_mono (hγ_bv.mono hsub) hed
    rwa [ENNReal.toReal_ofReal (norm_nonneg _)] at hto
  have h₁_lt : ‖complexLineIntegral f γ a b‖ < ‖realStieltjesSum (f ∘ γ) γ P τ‖ + ε / 2 := by
    rw [← complexLineIntegral_def] at b₁
    linarith [norm_sub_norm_le (complexLineIntegral f γ a b) (realStieltjesSum (f ∘ γ) γ P τ), b₁]
  have h₂_lt : (realStieltjesSum ((fun z ↦ (‖f z‖ : ℂ)) ∘ γ) v P τ).re <
      (complexArclengthIntegral (fun z ↦ (‖f z‖ : ℂ)) γ a b).re + ε / 2 := by
    rw [← complexArclengthIntegral_def] at b₂
    have hre_le := Complex.abs_re_le_norm
      (complexArclengthIntegral (fun z ↦ (‖f z‖ : ℂ)) γ a b -
        realStieltjesSum ((fun z ↦ (‖f z‖ : ℂ)) ∘ γ) v P τ)
    rw [Complex.sub_re, abs_le] at hre_le
    linarith [hre_le.1, b₂]
  linarith

/-- Bound `Re (∫_γ ‖f‖ |dz|) ≤ (sup_{z ∈ γ([a, b])} ‖f z‖) * V(γ; a, b)`. -/
theorem re_complexArclengthIntegral_le_mul_sSup {f : ℂ → ℂ} {γ : ℝ → ℂ}
    {a b : ℝ} (hab : a ≤ b) (hγ_cont : ContinuousOn γ (Set.Icc a b))
    (hγ_bv : BoundedVariationOn γ (Set.Icc a b)) (hf : ContinuousOn f (γ '' Set.Icc a b)) :
    (complexArclengthIntegral (fun z ↦ (‖f z‖ : ℂ)) γ a b).re ≤
      sSup ((fun z ↦ ‖f z‖) '' (γ '' Set.Icc a b)) * (eVariationOn γ (Set.Icc a b)).toReal := by
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · simp [complexArclengthIntegral_def]
  let K := (fun z ↦ ‖f z‖) '' (γ '' Set.Icc a b)
  have hbdd : BddAbove K :=
    ((isCompact_Icc.image_of_continuousOn hγ_cont).image_of_continuousOn
      (continuous_norm.continuousOn.comp hf (mapsTo_univ _ _))).bddAbove
  let M := sSup K
  have hf_le_M : ∀ t ∈ Set.Icc a b, ‖f (γ t)‖ ≤ M := fun t ht ↦
    le_csSup hbdd ⟨γ t, ⟨t, ht, rfl⟩, rfl⟩
  have hfγ : ContinuousOn (f ∘ γ) (Set.Icc a b) := hf.comp hγ_cont (mapsTo_image γ _)
  have hnfγ : ContinuousOn ((fun z ↦ (‖f z‖ : ℂ)) ∘ γ) (Set.Icc a b) :=
    Complex.continuous_ofReal.continuousOn.comp (continuous_norm.continuousOn.comp hfγ
      (mapsTo_univ _ _)) (mapsTo_univ _ _)
  let v : ℝ → ℂ := fun t ↦ (variationOnFromTo γ (Set.Icc a b) a t : ℂ)
  have H := (hasComplexStieltjesIntegral_iff_of_lt hab_lt).mp
    (hasComplexStieltjesIntegral_of_continuousOn_boundedVariationOn hnfγ
      (boundedVariationOn_ofReal_variationOnFromTo hab hγ_bv))
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  obtain ⟨δ, hδ, B⟩ := H ε hε
  obtain ⟨N, hN, hmesh⟩ := RealPartition.exists_uniform_mesh_lt hab_lt hδ
  let P := RealPartition.uniform hab_lt N hN
  let τ : Fin P.n → ℝ := fun k ↦ P.pts k.castSucc
  have b₀ := B P τ hmesh (isValidTag_castSucc P)
  rw [← complexArclengthIntegral_def] at b₀
  have hre : (realStieltjesSum ((fun z ↦ (‖f z‖ : ℂ)) ∘ γ) v P τ).re =
      ∑ k : Fin P.n, ‖f (γ (τ k))‖ *
        (variationOnFromTo γ (Set.Icc a b) a (P.pts k.succ) -
          variationOnFromTo γ (Set.Icc a b) a (P.pts k.castSucc)) := by
    rw [realStieltjesSum_def]
    have hcast : (∑ k : Fin P.n, ((fun z ↦ (‖f z‖ : ℂ)) ∘ γ) (τ k) *
        (v (P.pts k.succ) - v (P.pts k.castSucc))) =
        ((∑ k : Fin P.n, ‖f (γ (τ k))‖ *
          (variationOnFromTo γ (Set.Icc a b) a (P.pts k.succ) -
            variationOnFromTo γ (Set.Icc a b) a (P.pts k.castSucc)) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, Complex.ofReal_re]
  have hmono_v : MonotoneOn (variationOnFromTo γ (Set.Icc a b) a) (Set.Icc a b) :=
    variationOnFromTo.monotoneOn hγ_bv.locallyBoundedVariationOn (Set.left_mem_Icc.mpr hab)
  have hsum_le : (realStieltjesSum ((fun z ↦ (‖f z‖ : ℂ)) ∘ γ) v P τ).re ≤
      M * (eVariationOn γ (Set.Icc a b)).toReal := by
    rw [hre]
    calc
      ∑ k : Fin P.n, ‖f (γ (τ k))‖ *
          (variationOnFromTo γ (Set.Icc a b) a (P.pts k.succ) -
            variationOnFromTo γ (Set.Icc a b) a (P.pts k.castSucc)) ≤
          ∑ k : Fin P.n, M *
            (variationOnFromTo γ (Set.Icc a b) a (P.pts k.succ) -
              variationOnFromTo γ (Set.Icc a b) a (P.pts k.castSucc)) :=
        Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right
          (hf_le_M _ ((isValidTag_castSucc P).mem_Icc k)) (sub_nonneg.mpr
            (hmono_v (P.pts_mem_Icc _) (P.pts_mem_Icc _) (P.pts_castSucc_lt_succ k).le))
      _ = M * (variationOnFromTo γ (Set.Icc a b) a b -
            variationOnFromTo γ (Set.Icc a b) a a) := by
        rw [← Finset.mul_sum, P.sum_sub_pts (variationOnFromTo γ (Set.Icc a b) a)]
      _ = M * (eVariationOn γ (Set.Icc a b)).toReal := by
        rw [variationOnFromTo.self, sub_zero, variationOnFromTo.eq_of_le _ _ hab, Set.inter_self]
  have hre_diff := Complex.abs_re_le_norm
    (complexArclengthIntegral (fun z ↦ (‖f z‖ : ℂ)) γ a b -
      realStieltjesSum ((fun z ↦ (‖f z‖ : ℂ)) ∘ γ) v P τ)
  rw [Complex.sub_re, abs_le] at hre_diff
  dsimp [M, K] at hsum_le
  linarith [hre_diff.2, b₀, hsum_le]

/-- Combined ML-bound `‖∫_γ f dz‖ ≤ (sup_{z ∈ γ([a, b])} ‖f z‖) * V(γ; a, b)`. -/
theorem norm_complexLineIntegral_le_mul_sSup {f : ℂ → ℂ} {γ : ℝ → ℂ}
    {a b : ℝ} (hab : a ≤ b) (hγ_cont : ContinuousOn γ (Set.Icc a b))
    (hγ_bv : BoundedVariationOn γ (Set.Icc a b)) (hf : ContinuousOn f (γ '' Set.Icc a b)) :
    ‖complexLineIntegral f γ a b‖ ≤
      sSup ((fun z ↦ ‖f z‖) '' (γ '' Set.Icc a b)) * (eVariationOn γ (Set.Icc a b)).toReal :=
  (norm_complexLineIntegral_le_re_complexArclengthIntegral hab hγ_cont hγ_bv hf).trans
    (re_complexArclengthIntegral_le_mul_sSup hab hγ_cont hγ_bv hf)

/-- Translation invariance `∫_{γ + z₀} f(z) dz = ∫_γ f(z + z₀) dz`. -/
theorem complexLineIntegral_add_const {f : ℂ → ℂ} {γ : ℝ → ℂ} {a b : ℝ} (z₀ : ℂ) :
    complexLineIntegral f (fun t ↦ γ t + z₀) a b =
      complexLineIntegral (fun z ↦ f (z + z₀)) γ a b := by
  rcases lt_or_ge a b with hab | hba
  · have heq : ∀ I : ℂ,
        HasComplexStieltjesIntegral (f ∘ fun t ↦ γ t + z₀) (fun t ↦ γ t + z₀) a b I ↔
          HasComplexStieltjesIntegral ((fun z ↦ f (z + z₀)) ∘ γ) γ a b I := fun I ↦ by
      simp only [hasComplexStieltjesIntegral_iff_of_lt hab, realStieltjesSum_def,
        Function.comp_apply, add_sub_add_right_eq_sub]
    by_cases hint : ComplexStieltjesIntegrable ((fun z ↦ f (z + z₀)) ∘ γ) γ a b
    · exact ((heq _).mpr hint.hasComplexStieltjesIntegral).complexStieltjesIntegral_eq
    · have hint' : ¬ ComplexStieltjesIntegrable (f ∘ fun t ↦ γ t + z₀) (fun t ↦ γ t + z₀) a b :=
        fun ⟨I, hI⟩ ↦ hint ⟨I, (heq I).mp hI⟩
      simp only [complexLineIntegral_def, complexStieltjesIntegral_def, dite_eq_right hint,
        dite_eq_right hint']
  · simp [complexLineIntegral_def, hba]

/-- Fundamental theorem of calculus for complex line integrals along arbitrary rectifiable curves:
if `U ⊆ ℂ` is open, `F : ℂ → ℂ` has complex derivative `f` at every point of `U`, `f` is
continuous on `U`, and `γ : ℝ → ℂ` is a continuous curve of bounded variation on `[a, b]` (`a ≤ b`)
with trace in `U`, then `∫_γ f dz = F(γ b) - F(γ a)`. -/
theorem complexLineIntegral_eq_sub_of_hasDerivAt {F f : ℂ → ℂ} {U : Set ℂ} {γ : ℝ → ℂ}
    {a b : ℝ} (hab : a ≤ b) (hU : IsOpen U) (hF : ∀ z ∈ U, HasDerivAt F (f z) z)
    (hf : ContinuousOn f U) (hγ_cont : ContinuousOn γ (Set.Icc a b))
    (hγ_bv : BoundedVariationOn γ (Set.Icc a b)) (hγU : γ '' Set.Icc a b ⊆ U) :
    complexLineIntegral f γ a b = F (γ b) - F (γ a) := by
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · simp [complexLineIntegral_def]
  have hfγ : ContinuousOn (f ∘ γ) (Set.Icc a b) :=
    hf.comp hγ_cont (fun t ht ↦ hγU (mem_image_of_mem γ ht))
  have H := (hasComplexStieltjesIntegral_iff_of_lt hab_lt).mp
    (hasComplexStieltjesIntegral_of_continuousOn_boundedVariationOn hfγ hγ_bv)
  have hK : IsCompact (γ '' Set.Icc a b) := isCompact_Icc.image_of_continuousOn hγ_cont
  obtain ⟨r, hr_pos, hr_sub⟩ := hK.exists_thickening_subset_open hU hγU
  have huc_γ : UniformContinuousOn γ (Set.Icc a b) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hγ_cont
  by_contra hne
  let D := complexLineIntegral f γ a b - (F (γ b) - F (γ a))
  have hD : 0 < ‖D‖ / 2 := half_pos (norm_sub_pos_iff.mpr hne)
  let W := Metric.cthickening (r / 2) (γ '' Set.Icc a b)
  have hW_sub_U : W ⊆ U :=
    (Metric.cthickening_subset_thickening' hr_pos (half_lt_self hr_pos) _).trans hr_sub
  have huc_f : UniformContinuousOn f W :=
    hK.cthickening.uniformContinuousOn_of_continuous (hf.mono hW_sub_U)
  let V : ℝ := (eVariationOn γ (Set.Icc a b)).toReal
  have hV_nonneg : 0 ≤ V := ENNReal.toReal_nonneg
  have hη : 0 < ‖D‖ / (4 * (V + 1)) := div_pos (norm_sub_pos_iff.mpr hne) (by linarith)
  obtain ⟨ρ, hρ, hρ_uc⟩ := Metric.uniformContinuousOn_iff.mp huc_f (‖D‖ / (4 * (V + 1))) hη
  obtain ⟨δ_ρ, hδ_ρ, hδ_ρ_uc⟩ := Metric.uniformContinuousOn_iff.mp huc_γ (min (r / 2) ρ)
    (lt_min (half_pos hr_pos) hρ)
  obtain ⟨δ_I, hδ_I, B_I⟩ := H (‖D‖ / 2) hD
  obtain ⟨N, hN, hmesh⟩ := RealPartition.exists_uniform_mesh_lt hab_lt (lt_min hδ_I hδ_ρ)
  let P := RealPartition.uniform hab_lt N hN
  let τ : Fin P.n → ℝ := fun k ↦ P.pts k.castSucc
  have hP_I : P.mesh < δ_I := lt_of_lt_of_le hmesh (min_le_left _ _)
  have hP_ρ : P.mesh < δ_ρ := lt_of_lt_of_le hmesh (min_le_right _ _)
  have hchord_err : ‖(F (γ b) - F (γ a)) - realStieltjesSum (f ∘ γ) γ P τ‖ < ‖D‖ / 2 := by
    have htel_F : F (γ b) - F (γ a) =
        ∑ k : Fin P.n, (F (γ (P.pts k.succ)) - F (γ (P.pts k.castSucc))) :=
      (P.sum_sub_pts (F ∘ γ)).symm
    rw [htel_F, realStieltjesSum_def, ← Finset.sum_sub_distrib]
    have hstep : ∀ k : Fin P.n,
        ‖(F (γ (P.pts k.succ)) - F (γ (P.pts k.castSucc))) -
            (f ∘ γ) (τ k) * (γ (P.pts k.succ) - γ (P.pts k.castSucc))‖ ≤
          (‖D‖ / (4 * (V + 1))) * ‖γ (P.pts k.succ) - γ (P.pts k.castSucc)‖ := by
      intro k
      let z₀ := γ (P.pts k.castSucc)
      let z₁ := γ (P.pts k.succ) - z₀
      have hdist_pts : dist (P.pts k.succ) (P.pts k.castSucc) < δ_ρ := by
        rw [Real.dist_eq, abs_of_pos (P.sub_pts_pos k)]
        exact P.mesh_lt_iff.mp hP_ρ k
      have hz₁_lt : ‖z₁‖ < min (r / 2) ρ := by
        simpa [z₀, z₁, dist_eq_norm] using
          hδ_ρ_uc (P.pts k.succ) (P.pts_mem_Icc _) (P.pts k.castSucc) (P.pts_mem_Icc _) hdist_pts
      have hz₀_W : z₀ ∈ W :=
        Metric.self_subset_cthickening _ (mem_image_of_mem γ (P.pts_mem_Icc k.castSucc))
      have hseg_W : ∀ s ∈ Set.Icc (0 : ℝ) 1, z₀ + (s : ℝ) • z₁ ∈ W := fun s hs ↦ by
        refine Metric.mem_cthickening_of_dist_le (z₀ + (s : ℝ) • z₁) z₀ (r / 2)
          (γ '' Set.Icc a b) (mem_image_of_mem γ (P.pts_mem_Icc k.castSucc)) ?_
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
        calc
          s * ‖z₁‖ ≤ 1 * ‖z₁‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)
          _ ≤ r / 2 := by linarith [lt_of_lt_of_le hz₁_lt (min_le_left _ _)]
      have hcont_seg : ContinuousOn (fun s : ℝ ↦ f (z₀ + s • z₁)) (Set.Icc 0 1) :=
        hf.comp (continuous_const.add (Complex.continuous_ofReal.smul
          continuous_const)).continuousOn fun s hs ↦ hW_sub_U (hseg_W s (by simpa using hs))
      have hftc : z₁ * ∫ s in (0 : ℝ)..1, f (z₀ + s • z₁) = F (γ (P.pts k.succ)) - F z₀ := by
        have h := intervalIntegral.integral_unitInterval_deriv_eq_sub
          (𝕜 := ℂ) (E := ℂ) (f := F) (f' := f) (z₀ := z₀) (z₁ := z₁) hcont_seg
          (fun s hs ↦ hF _ (hW_sub_U (hseg_W s hs)))
        have hz₀₁ : z₀ + z₁ = γ (P.pts k.succ) := add_sub_cancel _ _
        rwa [smul_eq_mul, hz₀₁] at h
      have hlhs : (F (γ (P.pts k.succ)) - F (γ (P.pts k.castSucc))) -
          (f ∘ γ) (τ k) * (γ (P.pts k.succ) - γ (P.pts k.castSucc)) =
          z₁ * ∫ s in (0 : ℝ)..1, (f (z₀ + s • z₁) - f z₀) := by
        have hconst_int : ∫ _ in (0 : ℝ)..1, f z₀ = f z₀ := by simp
        have hdiff_int : (∫ s in (0 : ℝ)..1, (f (z₀ + s • z₁) - f z₀)) =
            (∫ s in (0 : ℝ)..1, f (z₀ + s • z₁)) - ∫ _ in (0 : ℝ)..1, f z₀ :=
          intervalIntegral.integral_sub
            (hcont_seg.intervalIntegrable_of_Icc zero_le_one)
            (intervalIntegrable_const (μ := volume) (a := (0 : ℝ)) (b := 1) (c := f z₀))
        rw [hdiff_int, hconst_int, mul_sub z₁, hftc]
        dsimp only [z₀, z₁, τ, Function.comp_apply]
        ring
      rw [hlhs, norm_mul, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg z₁)
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (0 : ℝ)) (b := 1) (C := ‖D‖ / (4 * (V + 1)))
        (f := fun s : ℝ ↦ f (z₀ + s • z₁) - f z₀) ?_
      · simpa using hnorm
      · intro s hs
        rw [Set.uIoc_of_le zero_le_one] at hs
        have hd_ρ : dist (z₀ + s • z₁) z₀ < ρ := by
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1.le]
          calc
            s * ‖z₁‖ ≤ 1 * ‖z₁‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg _)
            _ < ρ := by linarith [lt_of_lt_of_le hz₁_lt (min_le_right _ _)]
        have hfu := hρ_uc (z₀ + s • z₁) (hseg_W s ⟨hs.1.le, hs.2⟩) z₀ hz₀_W hd_ρ
        rw [dist_eq_norm] at hfu
        exact hfu.le
    calc
      ‖∑ k : Fin P.n, (F (γ (P.pts k.succ)) - F (γ (P.pts k.castSucc)) -
          (f ∘ γ) (τ k) * (γ (P.pts k.succ) - γ (P.pts k.castSucc)))‖ ≤
          ∑ k : Fin P.n, (‖D‖ / (4 * (V + 1))) * ‖γ (P.pts k.succ) - γ (P.pts k.castSucc)‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ hstep k)
      _ = (‖D‖ / (4 * (V + 1))) * realPartVar γ P := by rw [← Finset.mul_sum, realPartVar_def]
      _ < (‖D‖ / (4 * (V + 1))) * (V + 1) :=
        mul_lt_mul_of_pos_left
          (by linarith [realPartVar_le_toReal_eVariationOn hγ_bv P]) hη
      _ = ‖D‖ / 4 := by field_simp
      _ < ‖D‖ / 2 := by linarith
  have b_I := B_I P τ hP_I (isValidTag_castSucc P)
  rw [← complexLineIntegral_def] at b_I
  have htri : ‖D‖ ≤ ‖complexLineIntegral f γ a b - realStieltjesSum (f ∘ γ) γ P τ‖ +
      ‖(F (γ b) - F (γ a)) - realStieltjesSum (f ∘ γ) γ P τ‖ := by
    have heq : D = (complexLineIntegral f γ a b - realStieltjesSum (f ∘ γ) γ P τ) -
        ((F (γ b) - F (γ a)) - realStieltjesSum (f ∘ γ) γ P τ) := by dsimp [D]; ring
    rw [heq]; exact norm_sub_le _ _
  linarith

/-- Along any closed rectifiable curve (`γ a = γ b`) in an open set `U ⊆ ℂ`, the complex line
integral of a continuous derivative `f = F'` vanishes (`∫_γ f dz = 0`). -/
theorem complexLineIntegral_eq_zero_of_closed {F f : ℂ → ℂ} {U : Set ℂ} {γ : ℝ → ℂ}
    {a b : ℝ} (hab : a ≤ b) (hclosed : γ a = γ b) (hU : IsOpen U)
    (hF : ∀ z ∈ U, HasDerivAt F (f z) z) (hf : ContinuousOn f U)
    (hγ_cont : ContinuousOn γ (Set.Icc a b)) (hγ_bv : BoundedVariationOn γ (Set.Icc a b))
    (hγU : γ '' Set.Icc a b ⊆ U) :
    complexLineIntegral f γ a b = 0 := by
  rw [complexLineIntegral_eq_sub_of_hasDerivAt hab hU hF hf hγ_cont hγ_bv hγU, hclosed, sub_self]

attribute [nolint defsWithUnderscore] complexLineIntegral complexArclengthIntegral

end Papers.arxiv_2207_08354

end
