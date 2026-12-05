module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Nikolaev, "Borel Summability for
   Nonlinear Differential Systems on Characteristic Domains", arXiv:2201.04526 (v4),
   https://arxiv.org/abs/2201.04526. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Asymptotics.GevreyBorel.BorelDisc
public import Papers.arxiv_2201_04526.BorelResummation
public import Papers.arxiv_2201_04526.CharacteristicFlow
public import Papers.arxiv_2201_04526.GevreyResummation
public import Papers.arxiv_2201_04526.LocalGevreyEstimate
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.FinCases
import Papers.arxiv_2201_04526.CharacteristicResummationStep1
import Papers.arxiv_2201_04526.LocalGevreyEstimateMain
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Exact Characteristic Borel Resummation on Adapted and Common Domains

Formalizes Sections 2.2 and 2.3 of `arXiv:2201.04526v4` (`project.tex`, lines 576–795), building on
Step 1 (`Papers.arxiv_2201_04526.CharacteristicResummationStep1`):

- Theorem 3 (`exact_domains_adapted_to_coupling`, ): existence, local
  uniform Borel summability on each coupling-adapted forward-invariant domain `U i`, Borel
  resummation representation, and Nevanlinna uniqueness on `⋂ i, U i`.
- Theorem 2 (`exact_common_forward_invariant_existence_and_uniqueness`, ):
  the common forward-invariant domain specialization deduced from Theorem 3.
- `nonvacuity_triangular_adapted_domains`: concrete `N = 2` nonlinear triangular witness with
  strictly nested adapted domains `U 1 ⊂ U 0`.
-/

public section

open Asymptotics Filter Metric Set Topology
open scoped BigOperators Complex

namespace Papers.arxiv_2201_04526

open Finset (range sum_congr)

section SubsystemAndGevreyBridge

private def couplingStep {N : ℕ} (E : Fin N → Finset (Fin N)) (S : Finset (Fin N)) :
    Finset (Fin N) :=
  S ∪ S.biUnion E

private def couplingClosure {N : ℕ} (E : Fin N → Finset (Fin N)) (i : Fin N) : Finset (Fin N) :=
  (couplingStep E)^[N] {i}

private lemma subset_couplingStep {N : ℕ} (E : Fin N → Finset (Fin N)) (S : Finset (Fin N)) :
    S ⊆ couplingStep E S :=
  Finset.subset_union_left

private lemma mem_couplingClosure_self {N : ℕ} (E : Fin N → Finset (Fin N)) (i : Fin N) :
    i ∈ couplingClosure E i := by
  dsimp [couplingClosure]
  have hsub : ∀ k : ℕ, {i} ⊆ (couplingStep E)^[k] {i} := fun k ↦ by
    induction k with
    | zero => exact Finset.Subset.rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (subset_couplingStep E _)
  exact hsub N (Finset.mem_singleton_self i)

private lemma couplingClosure_closed {N : ℕ} (E : Fin N → Finset (Fin N)) (i : Fin N) :
    ∀ j ∈ couplingClosure E i, E j ⊆ couplingClosure E i := by
  let f := couplingStep E
  have hfix : f^[N + 1] {i} = f^[N] {i} := by
    by_contra hne
    have hstrict : ∀ k ≤ N, f^[k] {i} ≠ f^[k + 1] {i} := by
      intro k hk heq
      have hconst : ∀ m : ℕ, f^[k + m] {i} = f^[k] {i} := fun m ↦ by
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [← Nat.add_assoc, Function.iterate_succ_apply' f, ihm,
            ← Function.iterate_succ_apply' f, ← heq]
      have hN1 := hconst (N + 1 - k)
      have hN0 := hconst (N - k)
      rw [Nat.add_sub_cancel' (hk.trans (Nat.le_succ N))] at hN1
      rw [Nat.add_sub_cancel' hk] at hN0
      exact hne (hN1.trans hN0.symm)
    have hcard : ∀ k ≤ N + 1, k + 1 ≤ (f^[k] {i}).card := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        have hkN : k ≤ N := Nat.le_of_succ_le_succ hk
        have hsub : f^[k] {i} ⊂ f^[k + 1] {i} := by
          rw [Finset.ssubset_iff_subset_ne]
          exact ⟨by rw [Function.iterate_succ_apply']; exact subset_couplingStep E _,
            hstrict k hkN⟩
        have hlt := Finset.card_lt_card hsub
        have := ih (hkN.trans (Nat.le_succ N))
        omega
    have hbound := hcard N (Nat.le_succ N)
    have hle : (f^[N] {i}).card ≤ N := (Finset.card_le_univ _).trans_eq (Fintype.card_fin N)
    omega
  intro j hj
  have hmem : E j ⊆ f (f^[N] {i}) := Finset.subset_union_right.trans'
    (Finset.subset_biUnion_of_mem E hj)
  rwa [← Function.iterate_succ_apply' f N {i}, hfix] at hmem

private lemma domain_subset_of_mem_couplingClosure {N : ℕ}
    {E : Fin N → Finset (Fin N)} {U : Fin N → Set ℂ}
    (hU_sub : ∀ i, ∀ j ∈ E i, U i ⊆ U j) {i j : Fin N} (hj : j ∈ couplingClosure E i) :
    U i ⊆ U j := by
  have hstep : ∀ k : ℕ, ∀ a ∈ (couplingStep E)^[k] {i}, U i ⊆ U a := fun k ↦ by
    induction k with
    | zero =>
      intro a ha
      obtain rfl := Finset.mem_singleton.mp ha
      exact Subset.rfl
    | succ k ih =>
      intro a ha
      rw [Function.iterate_succ_apply', couplingStep, Finset.mem_union, Finset.mem_biUnion] at ha
      rcases ha with ha | ⟨b, hb, hab⟩
      · exact ih a ha
      · exact (ih b hb).trans (hU_sub b a hab)
  exact hstep N j hj

private noncomputable def coordMaskCLM {N : ℕ} (J : Finset (Fin N)) :
    (Fin N → ℂ) →L[ℂ] (Fin N → ℂ) :=
  ContinuousLinearMap.pi fun l ↦
    if l ∈ J then ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N ↦ ℂ) l else 0

private lemma coordMaskCLM_apply {N : ℕ} (J : Finset (Fin N)) (y : Fin N → ℂ) (l : Fin N) :
    coordMaskCLM J y l = if l ∈ J then y l else 0 := by
  dsimp [coordMaskCLM]
  by_cases hl : l ∈ J <;> simp [hl]

private lemma coordMaskCLM_mem_ball {N : ℕ} (J : Finset (Fin N)) {R : ℝ}
    {y : Fin N → ℂ} (hy : y ∈ Metric.ball (0 : Fin N → ℂ) R) :
    coordMaskCLM J y ∈ Metric.ball (0 : Fin N → ℂ) R := by
  rw [Metric.mem_ball, dist_zero_right] at hy ⊢
  have hle : ‖coordMaskCLM J y‖ ≤ ‖y‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg y)).mpr fun l ↦ by
      rw [coordMaskCLM_apply]
      by_cases hl : l ∈ J
      · simp only [hl, ↓reduceIte]; exact norm_le_pi_norm y l
      · simp only [hl, ↓reduceIte, norm_zero]; exact norm_nonneg y
  exact hle.trans_lt hy

private lemma G_ser_dep_of_G_an_dep {N : ℕ} {U : Fin N → Set ℂ} {E : Fin N → Finset (Fin N)}
    {r R : ℝ} (hr : 0 < r)
    {G_an : ℂ × ℂ × (Fin N → ℂ) → (Fin N → ℂ)}
    {G_ser : ℕ → ℂ × (Fin N → ℂ) → (Fin N → ℂ)}
    (hG_dep : ∀ i : Fin N, ∀ x ∈ U i, ∀ ℏ ∈ borelDisc 0 r,
      ∀ y y' : Fin N → ℂ, y ∈ Metric.ball 0 R → y' ∈ Metric.ball 0 R →
        (∀ j ∈ E i, y j = y' j) → G_an (x, ℏ, y) i = G_an (x, ℏ, y') i)
    (hG_gev : ∀ i : Fin N, ∃ C > (0 : ℝ), ∃ M > (0 : ℝ), ∀ m : ℕ, ∀ x ∈ U i,
      ∀ ℏ ∈ borelDisc 0 r, ∀ y ∈ Metric.ball (0 : Fin N → ℂ) R,
        ‖G_an (x, ℏ, y) i - ∑ k ∈ range m, ℏ ^ k * G_ser k (x, y) i‖ ≤
          C * M ^ m * (m.factorial : ℝ) * ‖ℏ‖ ^ m)
    {k : ℕ} {i : Fin N} {x : ℂ} (hx : x ∈ U i) {y y' : Fin N → ℂ}
    (hy : y ∈ Metric.ball (0 : Fin N → ℂ) R) (hy' : y' ∈ Metric.ball (0 : Fin N → ℂ) R)
    (hdep : ∀ j ∈ E i, y j = y' j) :
    G_ser k (x, y) i = G_ser k (x, y') i := by
  obtain ⟨C, hC, M, hM, hgev⟩ := hG_gev i
  have h1 : HasUniformGevrey1On (borelDisc 0 r) (fun ℏ ↦ G_an (x, ℏ, y) i)
      (fun m ↦ G_ser m (x, y) i) :=
    hasUniformGevrey1On_iff.mpr ⟨C, hC, M, hM, fun m ℏ hh ↦ by simpa using hgev m x hx ℏ hh y hy⟩
  have h2 : HasUniformGevrey1On (borelDisc 0 r) (fun ℏ ↦ G_an (x, ℏ, y) i)
      (fun m ↦ G_ser m (x, y') i) :=
    hasUniformGevrey1On_iff.mpr ⟨C, hC, M, hM, fun m ℏ hh ↦ by
      rw [hG_dep i x hx ℏ hh y y' hy hy' hdep]
      simpa using hgev m x hx ℏ hh y' hy'⟩
  have hsdiff : (borelDisc 0 r : Set ℂ) \ {0} = borelDisc 0 r :=
    Set.sdiff_singleton_eq_self fun h0 ↦ (mem_borelDisc_iff.mp h0).1 rfl
  exact congrFun (h1.unique_coeff (hsdiff.symm ▸ zero_mem_closure_borelDisc hr) h2) k

private lemma normalisedFormalCoeff_restrict_eq {N : ℕ} {X : Set ℂ} {Y : Set (Fin N → ℂ)}
    {U : Fin N → Set ℂ} {E : Fin N → Finset (Fin N)} {r R : ℝ}
    (hX : IsOpen X) (hY : IsOpen Y) (hr : 0 < r) (hR : 0 < R)
    (hYR : Metric.ball (0 : Fin N → ℂ) R ⊆ Y)
    {lam : Fin N → ℂ → ℂ}
    {G_an : ℂ × ℂ × (Fin N → ℂ) → (Fin N → ℂ)}
    {G_ser : ℕ → ℂ × (Fin N → ℂ) → (Fin N → ℂ)}
    (hG_ser : ∀ k, DifferentiableOn ℂ (G_ser k) (X ×ˢ Y))
    (hU_inv : ∀ i, IsForwardInvariantDomain X (lam i) (U i))
    (hU_sub : ∀ i, ∀ j ∈ E i, U i ⊆ U j)
    (hG_dep : ∀ i : Fin N, ∀ x ∈ U i, ∀ ℏ ∈ borelDisc 0 r,
      ∀ y y' : Fin N → ℂ, y ∈ Metric.ball 0 R → y' ∈ Metric.ball 0 R →
        (∀ j ∈ E i, y j = y' j) → G_an (x, ℏ, y) i = G_an (x, ℏ, y') i)
    (hG_gev : ∀ i : Fin N, ∃ C > (0 : ℝ), ∃ M > (0 : ℝ), ∀ m : ℕ, ∀ x ∈ U i,
      ∀ ℏ ∈ borelDisc 0 r, ∀ y ∈ Metric.ball (0 : Fin N → ℂ) R,
        ‖G_an (x, ℏ, y) i - ∑ k ∈ range m, ℏ ^ k * G_ser k (x, y) i‖ ≤
          C * M ^ m * (m.factorial : ℝ) * ‖ℏ‖ ^ m)
    (i : Fin N) :
    let J := couplingClosure E i
    let G_ser_sub : ℕ → ℂ × (Fin N → ℂ) → (Fin N → ℂ) := fun k p ↦
      coordMaskCLM J (G_ser k (p.1, coordMaskCLM J p.2))
    ∀ n : ℕ, ∀ x ∈ U i, ∀ j ∈ J,
      normalisedFormalCoeff G_ser_sub lam n x j = normalisedFormalCoeff G_ser lam n x j := by
  intro J G_ser_sub n
  induction n using Nat.strong_induction_on with | ind n ih =>
  cases n with
  | zero => intro x _ j _; simp [normalisedFormalCoeff_zero]
  | succ m =>
    intro x hx j hj
    rw [normalisedFormalCoeff_succ, normalisedFormalCoeff_succ]
    have hderiv_eq :
        deriv (fun u ↦ normalisedFormalCoeff G_ser_sub lam m u j) x =
          deriv (fun u ↦ normalisedFormalCoeff G_ser lam m u j) x := by
      have hev : (fun u ↦ normalisedFormalCoeff G_ser_sub lam m u j) =ᶠ[𝓝 x]
          fun u ↦ normalisedFormalCoeff G_ser lam m u j :=
        Filter.eventually_of_mem ((hU_inv i).1.mem_nhds hx) fun u hu ↦
          ih m (Nat.lt_succ_self m) u hu j hj
      exact hev.deriv_eq
    rw [hderiv_eq]
    congr 1
    rw [formalComposeCoeff_def, formalComposeCoeff_def, Finset.sum_apply, Finset.sum_apply]
    refine sum_congr rfl fun k hk ↦ ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp only [Pi.smul_apply, smul_eq_mul]
    congr 1
    let P_sub : ℂ → Fin N → ℂ := fun h ↦
      ∑ q ∈ range (m - k + 1), h ^ q • normalisedFormalCoeff G_ser_sub lam q x
    let P : ℂ → Fin N → ℂ := fun h ↦
      ∑ q ∈ range (m - k + 1), h ^ q • normalisedFormalCoeff G_ser lam q x
    let L_proj := coordMaskCLM J
    have hP_sub_an : AnalyticAt ℂ P_sub 0 :=
      Finset.analyticAt_fun_sum _ fun q _ ↦ (analyticAt_id.pow q).smul analyticAt_const
    have hP_an : AnalyticAt ℂ P 0 :=
      Finset.analyticAt_fun_sum _ fun q _ ↦ (analyticAt_id.pow q).smul analyticAt_const
    have hP_sub_0 : P_sub 0 = 0 := by
      simp only [P_sub, Finset.sum_range_succ', pow_zero, one_smul, normalisedFormalCoeff_zero]
      rw [Finset.sum_eq_zero fun q _ ↦ by simp [zero_pow (Nat.succ_ne_zero q)], zero_add]
    have hP_0 : P 0 = 0 := by
      simp only [P, Finset.sum_range_succ', pow_zero, one_smul, normalisedFormalCoeff_zero]
      rw [Finset.sum_eq_zero fun q _ ↦ by simp [zero_pow (Nat.succ_ne_zero q)], zero_add]
    have hGk_an : AnalyticAt ℂ (G_ser k) (x, 0) :=
      (hG_ser k).analyticAt_of_finiteDimensional
        ((hX.prod hY).mem_nhds ⟨(hU_inv i).2.1 hx, hYR (Metric.mem_ball_self hR)⟩)
    have hGsub_an : AnalyticAt ℂ (fun p : ℂ × (Fin N → ℂ) ↦ G_ser_sub k p) (x, 0) := by
      have hinner : AnalyticAt ℂ (fun p : ℂ × (Fin N → ℂ) ↦ (p.1, L_proj p.2)) (x, 0) :=
        analyticAt_fst.prod ((L_proj.analyticAt _).comp analyticAt_snd)
      exact (L_proj.analyticAt _).comp (hGk_an.comp_of_eq hinner (by simp))
    have hcomp_sub : ContDiffAt ℂ (m - k) (fun h ↦ G_ser_sub k (x, P_sub h)) 0 :=
      ((hGsub_an.comp_of_eq (analyticAt_const.prod hP_sub_an)
        (by simp [hP_sub_0])).contDiffAt).of_le le_top
    have hcomp_main : ContDiffAt ℂ (m - k) (fun h ↦ G_ser k (x, P h)) 0 :=
      ((hGk_an.comp_of_eq (analyticAt_const.prod hP_an) (by simp [hP_0])).contDiffAt).of_le le_top
    have hproj_sub : (iteratedDeriv (m - k) (fun h ↦ G_ser_sub k (x, P_sub h)) 0) j =
        iteratedDeriv (m - k) (fun h ↦ G_ser_sub k (x, P_sub h) j) 0 :=
      (continuousLinearMap_iteratedDeriv_comp
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N ↦ ℂ) j) hcomp_sub).symm
    have hproj_main : (iteratedDeriv (m - k) (fun h ↦ G_ser k (x, P h)) 0) j =
        iteratedDeriv (m - k) (fun h ↦ G_ser k (x, P h) j) 0 :=
      (continuousLinearMap_iteratedDeriv_comp
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N ↦ ℂ) j) hcomp_main).symm
    rw [hproj_sub, hproj_main]
    refine Filter.EventuallyEq.iteratedDeriv_eq (m - k) ?_
    have hev_P : ∀ᶠ h in 𝓝 (0 : ℂ), P h ∈ Metric.ball (0 : Fin N → ℂ) R :=
      hP_an.continuousAt.preimage_mem_nhds (by rw [hP_0]; exact Metric.ball_mem_nhds 0 hR)
    have hev_Psub : ∀ᶠ h in 𝓝 (0 : ℂ), P_sub h ∈ Metric.ball (0 : Fin N → ℂ) R :=
      hP_sub_an.continuousAt.preimage_mem_nhds
        (by rw [hP_sub_0]; exact Metric.ball_mem_nhds 0 hR)
    filter_upwards [hev_P, hev_Psub] with h hPh hPsub
    have hsub_eq : G_ser_sub k (x, P_sub h) j = G_ser k (x, L_proj (P_sub h)) j := by
      dsimp [G_ser_sub, L_proj]
      rw [coordMaskCLM_apply]
      exact ite_eq_left_iff.mpr fun hnj ↦ absurd hj hnj
    rw [hsub_eq]
    refine G_ser_dep_of_G_an_dep hr hG_dep hG_gev
      (domain_subset_of_mem_couplingClosure hU_sub hj hx)
      (coordMaskCLM_mem_ball J hPsub) hPh fun l hl ↦ ?_
    have hlJ : l ∈ J := couplingClosure_closed E i j hj hl
    rw [coordMaskCLM_apply, ite_eq_left_iff.mpr fun hnl ↦ absurd hlJ hnl]
    dsimp [P_sub, P]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine sum_congr rfl fun q hq ↦ ?_
    have hqm : q ≤ m := by have := Finset.mem_range.mp hq; omega
    rw [ih q (Nat.lt_succ_of_le hqm) x hx l hlJ]

private lemma exists_thickened_open_of_compact_closure {N : ℕ} {X : Set ℂ}
    {lam : Fin N → ℂ → ℂ} {U_target U₀ : Set ℂ}
    (hlam_diff : ∀ j, DifferentiableOn ℂ (lam j) X)
    (hlam_ne : ∀ j, ∀ x ∈ X, lam j x ≠ 0)
    (hU_open : IsOpen U_target) (hU_X : U_target ⊆ X)
    (hU₀_cpt : IsCompact (closure U₀)) (hU₀_sub : closure U₀ ⊆ U_target)
    (hU₀_ne : U₀.Nonempty) :
    ∃ U₁ : Set ℂ, IsOpen U₁ ∧ U₁ ⊆ U_target ∧
      ∃ d > (0 : ℝ), (∀ x ∈ U₀, Metric.closedBall x d ⊆ U₁) ∧
      ∃ A_lam > (0 : ℝ), ∀ j : Fin N, ∀ x ∈ U₁, ‖(lam j x)⁻¹‖ ≤ A_lam := by
  have hcover : ∀ z ∈ closure U₀, ∃ δ > (0 : ℝ), Metric.closedBall z (2 * δ) ⊆ U_target := by
    intro z hz
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU_open z (hU₀_sub hz)
    refine ⟨ε / 3, by positivity, (closedBall_subset_ball (by linarith)).trans hball⟩
  choose δ hδ hδ_sub using hcover
  classical
  obtain ⟨S, hS_sub, hS_fin, hS_cover⟩ := hU₀_cpt.elim_finite_subcover_image
    (b := closure U₀) (c := fun z ↦ if hz : z ∈ closure U₀ then Metric.ball z (δ z hz) else ∅)
    (fun z hz ↦ by simp only [hz, ↓reduceDIte]; exact isOpen_ball)
    (fun z hz ↦ mem_iUnion₂.mpr ⟨z, hz, by
      simp only [hz, ↓reduceDIte]; exact mem_ball_self (hδ z hz)⟩)
  let F : Finset ℂ := hS_fin.toFinset
  have hF_sub : ∀ w ∈ F, w ∈ closure U₀ := fun w hw ↦ hS_sub (hS_fin.mem_toFinset.mp hw)
  have hF_cover : closure U₀ ⊆ ⋃ w ∈ F, if hw : w ∈ closure U₀ then ball w (δ w hw) else ∅ := by
    intro z hz
    obtain ⟨w, hwS, hzw⟩ := mem_iUnion₂.mp (hS_cover hz)
    exact mem_iUnion₂.mpr ⟨w, hS_fin.mem_toFinset.mpr hwS, hzw⟩
  have hF_ne : F.Nonempty := by
    obtain ⟨z₀, hz₀⟩ := hU₀_ne
    obtain ⟨w, hwF, _⟩ := mem_iUnion₂.mp (hF_cover (subset_closure hz₀))
    exact ⟨w, hwF⟩
  let d : ℝ := F.inf' hF_ne fun w ↦ if hw : w ∈ closure U₀ then δ w hw else 1
  have hd : 0 < d := (Finset.lt_inf'_iff hF_ne).mpr fun w hw ↦ by
    have hw' := hF_sub w hw
    simpa only [hw', ↓reduceDIte] using hδ w hw'
  let U₁ : Set ℂ := ⋃ w ∈ F, if hw : w ∈ closure U₀ then ball w (2 * δ w hw) else ∅
  have hU₁_open : IsOpen U₁ := isOpen_biUnion fun w _ ↦ by
    by_cases hw : w ∈ closure U₀
    · simp only [hw, ↓reduceDIte]; exact isOpen_ball
    · simp only [hw, ↓reduceDIte]; exact isOpen_empty
  let K₁ : Set ℂ := ⋃ w ∈ F, if hw : w ∈ closure U₀ then closedBall w (2 * δ w hw) else ∅
  have hK₁_cpt : IsCompact K₁ := F.isCompact_biUnion fun w _ ↦ by
    by_cases hw : w ∈ closure U₀
    · simp only [hw, ↓reduceDIte]; exact isCompact_closedBall _ _
    · simp only [hw, ↓reduceDIte]; exact isCompact_empty
  have hU₁_K₁ : U₁ ⊆ K₁ := fun z hz ↦ by
    obtain ⟨w, hwF, hzw⟩ := mem_iUnion₂.mp hz
    refine mem_iUnion₂.mpr ⟨w, hwF, ?_⟩
    by_cases hw : w ∈ closure U₀
    · simp only [hw, ↓reduceDIte] at hzw ⊢; exact ball_subset_closedBall hzw
    · simp only [hw, ↓reduceDIte] at hzw; exact hzw.elim
  have hK₁_sub : K₁ ⊆ U_target := fun z hz ↦ by
    obtain ⟨w, hwF, hzw⟩ := mem_iUnion₂.mp hz
    have hw := hF_sub w hwF
    simp only [hw, ↓reduceDIte] at hzw
    exact hδ_sub w hw hzw
  have hU₀d : ∀ x ∈ U₀, closedBall x d ⊆ U₁ := by
    intro x hx y hy
    obtain ⟨w, hwF, hxw⟩ := mem_iUnion₂.mp (hF_cover (subset_closure hx))
    have hw := hF_sub w hwF
    simp only [hw, ↓reduceDIte] at hxw
    refine mem_iUnion₂.mpr ⟨w, hwF, ?_⟩
    simp only [hw, ↓reduceDIte]
    have hd_le : d ≤ δ w hw := by
      have := Finset.inf'_le (f := fun z ↦ if hz : z ∈ closure U₀ then δ z hz else 1) hwF
      simpa only [hw, ↓reduceDIte] using this
    rw [mem_ball] at hxw ⊢; rw [mem_closedBall] at hy
    calc dist y w ≤ dist y x + dist x w := dist_triangle y x w
      _ < d + δ w hw := add_lt_add_of_le_of_lt hy hxw
      _ ≤ δ w hw + δ w hw := by linarith [hd_le]
      _ = 2 * δ w hw := (two_mul _).symm
  have hlam_bd_i : ∀ j : Fin N, ∃ B > (0 : ℝ), ∀ x ∈ K₁, ‖(lam j x)⁻¹‖ ≤ B := fun j ↦ by
    have hcont : ContinuousOn (fun x ↦ (lam j x)⁻¹) K₁ :=
      ((hlam_diff j).continuousOn.mono (hK₁_sub.trans hU_X)).inv₀
        fun x hx ↦ hlam_ne j x (hU_X (hK₁_sub hx))
    obtain ⟨B, hB⟩ := hK₁_cpt.exists_bound_of_continuousOn hcont
    exact ⟨max B 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
      fun x hx ↦ (hB x hx).trans (le_max_left _ _)⟩
  choose B_j hB_j hB_bd using hlam_bd_i
  let A_lam : ℝ := 1 + ∑ j : Fin N, B_j j
  have hA_lam : 0 < A_lam := by
    have hs : 0 ≤ ∑ j : Fin N, B_j j := Finset.sum_nonneg fun j _ ↦ (hB_j j).le
    linarith
  refine ⟨U₁, hU₁_open, hU₁_K₁.trans hK₁_sub, d, hd, hU₀d, A_lam, hA_lam, fun j x hx ↦ ?_⟩
  have hBj_le : B_j j ≤ A_lam := by
    have := Finset.single_le_sum (fun k _ ↦ (hB_j k).le) (Finset.mem_univ j)
    dsimp [A_lam]; linarith
  exact (hB_bd j x (hU₁_K₁ hx)).trans hBj_le

private lemma component_gevrey_and_borel_of_charFixedPoint {N : ℕ} {X : Set ℂ}
    {Y : Set (Fin N → ℂ)} {lam : Fin N → ℂ → ℂ} {U : Fin N → Set ℂ} {E : Fin N → Finset (Fin N)}
    {G_an : ℂ × ℂ × (Fin N → ℂ) → (Fin N → ℂ)}
    {G_ser : ℕ → ℂ × (Fin N → ℂ) → (Fin N → ℂ)}
    {r r₁ R ρ : ℝ}
    (hX : IsOpen X) (hY : IsOpen Y) (hr : 0 < r) (hr₁ : 0 < r₁) (hr₁r : r₁ ≤ r)
    (hR : 0 < R) (hρ : 0 < ρ) (hρR : ρ < R) (hYR : Metric.ball (0 : Fin N → ℂ) R ⊆ Y)
    (hlam_diff : ∀ j, DifferentiableOn ℂ (lam j) X)
    (hlam_ne : ∀ j, ∀ x ∈ X, lam j x ≠ 0)
    (hU_inv : ∀ j, IsForwardInvariantDomain X (lam j) (U j))
    (hU_sub : ∀ j, ∀ l ∈ E j, U j ⊆ U l)
    (hG_an : DifferentiableOn ℂ G_an (X ×ˢ (borelDisc 0 r ×ˢ Y)))
    (hG_ser : ∀ k, DifferentiableOn ℂ (G_ser k) (X ×ˢ Y))
    (hG_dep : ∀ j : Fin N, ∀ x ∈ U j, ∀ ℏ ∈ borelDisc 0 r,
      ∀ y y' : Fin N → ℂ, y ∈ Metric.ball 0 R → y' ∈ Metric.ball 0 R →
        (∀ l ∈ E j, y l = y' l) → G_an (x, ℏ, y) j = G_an (x, ℏ, y') j)
    (hG_gev : ∀ j : Fin N, ∃ C > (0 : ℝ), ∃ M > (0 : ℝ), ∀ m : ℕ, ∀ x ∈ U j,
      ∀ ℏ ∈ borelDisc 0 r, ∀ y ∈ Metric.ball (0 : Fin N → ℂ) R,
        ‖G_an (x, ℏ, y) j - ∑ k ∈ range m, ℏ ^ k * G_ser k (x, y) j‖ ≤
          C * M ^ m * (m.factorial : ℝ) * ‖ℏ‖ ^ m)
    {g : Fin N → ℂ → ℂ → ℂ}
    (hg_diff : ∀ j, DifferentiableOn ℂ (Function.uncurry (g j)) (U j ×ˢ borelDisc 0 r₁))
    (hg_bd : ∀ j, ∀ x ∈ U j, ∀ ℏ ∈ borelDisc 0 r₁, ‖g j x ℏ‖ ≤ ρ)
    (hg_pde : ∀ j, ∀ x ∈ U j, ∀ ℏ ∈ borelDisc 0 r₁,
      ℏ * (lam j x)⁻¹ * deriv (fun u ↦ g j u ℏ) x =
        g j x ℏ + ℏ * G_an (x, ℏ, fun l ↦ if l ∈ E j then g l x ℏ else 0) j)
    (i : Fin N) (U₀ : Set ℂ) (hU₀_open : IsOpen U₀) (hU₀_cpt : IsCompact (closure U₀))
    (hU₀_sub : closure U₀ ⊆ U i) :
    let g_ser := normalisedFormalCoeff G_ser lam
    HasUniformGevrey1Param U₀ (borelDisc 0 r₁) (g i) (fun n x ↦ g_ser n x i) ∧
    IsUniformlyBorelSummable U₀ (fun n x ↦ g_ser n x i) ∧
    ∀ x ∈ U₀, ∀ ℏ ∈ borelDisc 0 (r₁ / 2),
      g i x ℏ = borelResummation U₀ (fun n x ↦ g_ser n x i) x ℏ := by
  intro g_ser
  by_cases hU₀_empty : U₀ = ∅
  · subst hU₀_empty
    refine ⟨hasUniformGevrey1Param_iff.mpr ⟨1, one_pos, 1, one_pos, fun _ _ hx ↦ hx.elim⟩, ?_,
      fun _ hx ↦ hx.elim⟩
    rw [isUniformlyBorelSummable_iff, isUniformlyBorelSummableDir_iff]
    refine ⟨1, one_pos, 1, one_pos, 1, one_pos, 0, differentiableOn_const _,
      fun _ hx ↦ hx.elim, 1, one_pos, le_rfl, ?_⟩
    rw [Metric.tendstoUniformlyOn_iff]
    exact fun _ _ ↦ Eventually.of_forall fun _ p hp ↦ (hp.1).elim
  have hU₀_ne : U₀.Nonempty := Set.nonempty_iff_ne_empty.mpr hU₀_empty
  obtain ⟨U₁, hU₁_open, hU₁_sub, d, hd, hU₀d, A_lam, hA_lam, hlam_bd⟩ :=
    exists_thickened_open_of_compact_closure hlam_diff hlam_ne (hU_inv i).1 (hU_inv i).2.1
      hU₀_cpt hU₀_sub hU₀_ne
  let J : Finset (Fin N) := couplingClosure E i
  let L_proj := coordMaskCLM J
  let G_an_sub : ℂ × ℂ × (Fin N → ℂ) → (Fin N → ℂ) := fun p ↦
    L_proj (G_an (p.1, p.2.1, L_proj p.2.2))
  let G_ser_sub : ℕ → ℂ × (Fin N → ℂ) → (Fin N → ℂ) := fun k p ↦
    L_proj (G_ser k (p.1, L_proj p.2))
  let g_sub : ℂ → ℂ → Fin N → ℂ := fun x ℏ j ↦ if j ∈ J then g j x ℏ else 0
  have hU₁_J : ∀ j ∈ J, U₁ ⊆ U j := fun j hj ↦
    hU₁_sub.trans (domain_subset_of_mem_couplingClosure hU_sub hj)
  have hU₁_X : U₁ ⊆ X := hU₁_sub.trans (hU_inv i).2.1
  have hGsub_diff : DifferentiableOn ℂ G_an_sub
      (U₁ ×ˢ (borelDisc 0 r₁ ×ˢ Metric.ball (0 : Fin N → ℂ) R)) := by
    let D3 := U₁ ×ˢ (borelDisc 0 r₁ ×ˢ Metric.ball (0 : Fin N → ℂ) R)
    have hD3_snd : DifferentiableOn ℂ (fun p : ℂ × ℂ × (Fin N → ℂ) ↦ p.2) D3 :=
      differentiableOn_snd
    have hD3_ℏ : DifferentiableOn ℂ (fun p : ℂ × ℂ × (Fin N → ℂ) ↦ p.2.1) D3 :=
      differentiableOn_fst.comp hD3_snd fun _ hp ↦ hp.2
    have hD3_y : DifferentiableOn ℂ (fun p : ℂ × ℂ × (Fin N → ℂ) ↦ p.2.2) D3 :=
      differentiableOn_snd.comp hD3_snd fun _ hp ↦ hp.2
    have hcomp : DifferentiableOn ℂ
        (fun p : ℂ × ℂ × (Fin N → ℂ) ↦ (p.1, p.2.1, L_proj p.2.2)) D3 :=
      differentiableOn_fst.prodMk (hD3_ℏ.prodMk (L_proj.differentiable.comp_differentiableOn hD3_y))
    have hmaps : MapsTo (fun p : ℂ × ℂ × (Fin N → ℂ) ↦ (p.1, p.2.1, L_proj p.2.2))
        D3 (X ×ˢ (borelDisc 0 r ×ˢ Y)) :=
      fun p hp ↦ ⟨hU₁_X hp.1, borelDisc_mono hr₁ hr₁r hp.2.1,
        hYR (coordMaskCLM_mem_ball J hp.2.2)⟩
    exact L_proj.differentiable.comp_differentiableOn (hG_an.comp hcomp hmaps)
  have hGser_sub : ∀ k, DifferentiableOn ℂ (G_ser_sub k) (U₁ ×ˢ Metric.ball (0 : Fin N → ℂ) R) := by
    intro k
    have hcomp : DifferentiableOn ℂ (fun p : ℂ × (Fin N → ℂ) ↦ (p.1, L_proj p.2))
        (U₁ ×ˢ Metric.ball (0 : Fin N → ℂ) R) :=
      differentiableOn_fst.prodMk (L_proj.differentiable.comp_differentiableOn differentiableOn_snd)
    have hmaps : MapsTo (fun p : ℂ × (Fin N → ℂ) ↦ (p.1, L_proj p.2))
        (U₁ ×ˢ Metric.ball (0 : Fin N → ℂ) R) (X ×ˢ Y) :=
      fun p hp ↦ ⟨hU₁_X hp.1, hYR (coordMaskCLM_mem_ball J hp.2)⟩
    exact L_proj.differentiable.comp_differentiableOn ((hG_ser k).comp hcomp hmaps)
  have hG_gev' := hG_gev
  choose C_j hC_j M_j hM_j hgev_j using hG_gev
  let C_sub : ℝ := 1 + ∑ j : Fin N, C_j j
  let M_sub : ℝ := 1 + ∑ j : Fin N, M_j j
  have hC_sub : 0 < C_sub := by
    have : 0 ≤ ∑ j : Fin N, C_j j := Finset.sum_nonneg fun j _ ↦ (hC_j j).le; linarith
  have hM_sub : 0 < M_sub := by
    have : 0 ≤ ∑ j : Fin N, M_j j := Finset.sum_nonneg fun j _ ↦ (hM_j j).le; linarith
  have hGgev_sub : ∀ m : ℕ, ∀ x ∈ U₁, ∀ ℏ ∈ borelDisc 0 r₁, ∀ y ∈ Metric.ball (0 : Fin N → ℂ) R,
      ‖G_an_sub (x, ℏ, y) - ∑ k ∈ range m, ℏ ^ k • G_ser_sub k (x, y)‖ ≤
        C_sub * M_sub ^ m * (m.factorial : ℝ) * ‖ℏ‖ ^ m := by
    intro m x hx ℏ hh y hy
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j ↦ ?_
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      G_an_sub, G_ser_sub, L_proj]
    by_cases hj : j ∈ J
    · simp only [coordMaskCLM_apply, hj, ↓reduceIte]
      have hbd := hgev_j j m x (hU₁_J j hj hx) ℏ (borelDisc_mono hr₁ hr₁r hh) _
        (coordMaskCLM_mem_ball J hy)
      have hCj : C_j j ≤ C_sub := by
        have := Finset.single_le_sum (fun k _ ↦ (hC_j k).le) (Finset.mem_univ j)
        dsimp [C_sub]; linarith
      have hMj : M_j j ≤ M_sub := by
        have := Finset.single_le_sum (fun k _ ↦ (hM_j k).le) (Finset.mem_univ j)
        dsimp [M_sub]; linarith
      have hpow : C_j j * (M_j j) ^ m ≤ C_sub * M_sub ^ m :=
        mul_le_mul hCj (pow_le_pow_left₀ (hM_j j).le hMj m) (pow_nonneg (hM_j j).le m) hC_sub.le
      exact hbd.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg _)) (pow_nonneg (norm_nonneg _) _))
    · simp only [coordMaskCLM_apply, hj, ↓reduceIte, mul_zero, Finset.sum_const_zero,
        sub_zero, norm_zero]
      positivity
  have hgsub_diff : DifferentiableOn ℂ (Function.uncurry g_sub) (U₁ ×ˢ borelDisc 0 r₁) := by
    refine differentiableOn_pi.mpr fun j ↦ ?_
    by_cases hj : j ∈ J
    · simp only [Function.uncurry, g_sub, hj, ↓reduceIte]
      exact (hg_diff j).mono (prod_mono (hU₁_J j hj) Subset.rfl)
    · simp only [Function.uncurry, g_sub, hj, ↓reduceIte]; exact differentiableOn_const _
  have hgsub_bd : ∀ x ∈ U₁, ∀ ℏ ∈ borelDisc 0 r₁, ‖g_sub x ℏ‖ ≤ ρ := fun x hx ℏ hh ↦
    (pi_norm_le_iff_of_nonneg hρ.le).mpr fun j ↦ by
      dsimp [g_sub]
      by_cases hj : j ∈ J
      · simp only [hj, ↓reduceIte]; exact hg_bd j x (hU₁_J j hj hx) ℏ hh
      · simp only [hj, ↓reduceIte, norm_zero]; exact hρ.le
  have hgsub_pde : ∀ x ∈ U₁, ∀ ℏ ∈ borelDisc 0 r₁, ∀ j : Fin N,
      ℏ * (lam j x)⁻¹ * deriv (fun u ↦ g_sub u ℏ j) x =
        g_sub x ℏ j + ℏ * G_an_sub (x, ℏ, g_sub x ℏ) j := by
    intro x hx ℏ hh j
    by_cases hj : j ∈ J
    · have hderiv_eq : deriv (fun u ↦ g_sub u ℏ j) x = deriv (fun u ↦ g j u ℏ) x := by
        have hev : (fun u ↦ g_sub u ℏ j) =ᶠ[𝓝 x] fun u ↦ g j u ℏ :=
          Filter.eventually_of_mem (hU₁_open.mem_nhds hx) fun u _ ↦ by
            simp only [g_sub, hj, ↓reduceIte]
        exact hev.deriv_eq
      rw [hderiv_eq]
      have hpde := hg_pde j x (hU₁_J j hj hx) ℏ hh
      have hdep_arg : G_an_sub (x, ℏ, g_sub x ℏ) j =
          G_an (x, ℏ, fun l ↦ if l ∈ E j then g l x ℏ else 0) j := by
        dsimp [G_an_sub]
        rw [coordMaskCLM_apply, ite_eq_left_iff.mpr fun hnj ↦ absurd hj hnj]
        have hy1 : L_proj (g_sub x ℏ) ∈ Metric.ball (0 : Fin N → ℂ) R :=
          coordMaskCLM_mem_ball J
            (by rw [Metric.mem_ball, dist_zero_right]; exact (hgsub_bd x hx ℏ hh).trans_lt hρR)
        have hy2 : (fun l ↦ if l ∈ E j then g l x ℏ else 0) ∈ Metric.ball (0 : Fin N → ℂ) R := by
          rw [Metric.mem_ball, dist_zero_right]
          have hle : ‖fun l ↦ if l ∈ E j then g l x ℏ else 0‖ ≤ ρ :=
            (pi_norm_le_iff_of_nonneg hρ.le).mpr fun l ↦ by
              by_cases hl : l ∈ E j
              · simp only [hl, ↓reduceIte]
                exact hg_bd l x (hU_sub j l hl (hU₁_J j hj hx)) ℏ hh
              · simp only [hl, ↓reduceIte, norm_zero]; exact hρ.le
          exact hle.trans_lt hρR
        refine hG_dep j x (hU₁_J j hj hx) ℏ (borelDisc_mono hr₁ hr₁r hh) _ _ hy1 hy2 fun l hl ↦ ?_
        have hlJ : l ∈ J := couplingClosure_closed E i j hj hl
        rw [coordMaskCLM_apply]
        simp only [g_sub, hl, hlJ, ↓reduceIte]
      simpa only [g_sub, hj, ↓reduceIte, hdep_arg] using hpde
    · have hderiv_0 : deriv (fun u ↦ g_sub u ℏ j) x = 0 := by
        have hev : (fun u ↦ g_sub u ℏ j) =ᶠ[𝓝 x] fun _ ↦ (0 : ℂ) :=
          Filter.eventually_of_mem (hU₁_open.mem_nhds hx) fun u _ ↦ by
            simp only [g_sub, hj, ↓reduceIte]
        rw [hev.deriv_eq, deriv_const]
      dsimp [g_sub, G_an_sub]
      rw [hderiv_0, coordMaskCLM_apply, ite_eq_right_iff.mpr fun hmem ↦ absurd hmem hj,
        ite_eq_right_iff.mpr fun hmem ↦ absurd hmem hj]
      ring
  obtain ⟨hgev_sub, _⟩ := hasUniformGevrey1Param_of_normalised_bounded_solution hU₁_open hU₀_open
    hd hU₀d hr₁ hR hρ hρR hC_sub hM_sub hA_lam
    (fun j ↦ (hlam_diff j).mono hU₁_X) (fun j x hx ↦ hlam_ne j x (hU₁_X hx)) hlam_bd
    hGsub_diff hGser_sub hGgev_sub hgsub_diff hgsub_bd hgsub_pde
  have hiJ : i ∈ J := mem_couplingClosure_self E i
  have hgev_i : HasUniformGevrey1Param U₀ (borelDisc 0 r₁) (g i) (fun n x ↦ g_ser n x i) := by
    obtain ⟨C_g, hCg, M_g, hMg, hb_g⟩ := hasUniformGevrey1Param_iff.mp (hgev_sub.pi_coord i)
    refine hasUniformGevrey1Param_iff.mpr ⟨C_g, hCg, M_g, hMg, fun n x hx ℏ hh ↦ ?_⟩
    have hcoeff_eq : ∀ k : ℕ, normalisedFormalCoeff G_ser_sub lam k x i = g_ser k x i := fun k ↦
      normalisedFormalCoeff_restrict_eq hX hY hr hR hYR hG_ser hU_inv hU_sub hG_dep hG_gev' i k x
        (hU₀_sub (subset_closure hx)) i hiJ
    have hg_eq : g_sub x ℏ i = g i x ℏ := by simp [g_sub, hiJ]
    have hsum_eq : ∑ k ∈ range n, ℏ ^ k * normalisedFormalCoeff G_ser_sub lam k x i =
        ∑ k ∈ range n, ℏ ^ k * g_ser k x i :=
      sum_congr rfl fun k _ ↦ by rw [hcoeff_eq k]
    simpa only [hg_eq, smul_eq_mul, hsum_eq] using hb_g n x hx ℏ hh
  have hgi_diff : DifferentiableOn ℂ (Function.uncurry (g i)) (U₀ ×ˢ borelDisc 0 r₁) :=
    (hg_diff i).mono (prod_mono (subset_closure.trans hU₀_sub) Subset.rfl)
  refine ⟨hgev_i, isUniformlyBorelSummable_iff.mpr
    (isUniformlyBorelSummableDir_of_hasUniformGevrey1Param hU₀_open hr₁ hgi_diff hgev_i),
    fun x hx ℏ hh ↦ ?_⟩
  rw [borelResummation_eq_dir]
  exact eq_borelResummationDir_of_hasUniformGevrey1Param hU₀_open hr₁ hgi_diff hgev_i x hx ℏ hh

end SubsystemAndGevreyBridge

section MainTheorems

/-- **Theorem 3** (, `project.tex:751-767`, **Domains Adapted to the
Coupling**): for a normalised system `ℏ V g = g + ℏ G(x, ℏ, g)` on `X ×ˢ borelDisc 0 r ×ˢ Y`
with coupling sets `E i` and forward-invariant domains `U i` satisfying `U i ⊆ U j` for `j ∈ E i`
and uniform Gevrey-1 expansions of `G_i` on `U i ×ˢ borelDisc 0 r ×ˢ ball 0 R`, each formal
component `g_ser · · i` is locally uniformly Borel summable on `U i`, and there exists a Borel disc
`borelDisc 0 r₀` (`0 < r₀ < r`) on which the Borel resummations `g_comp i` are bounded holomorphic,
solve the componentwise equations on `U i ×ˢ borelDisc 0 r₀`, assemble to a bounded holomorphic
solution `g` on `(⋂ i, U i) ×ˢ borelDisc 0 r₀`, and satisfy Nevanlinna uniqueness on every
`U₀ ⋐ ⋂ i, U i`. -/
theorem exact_domains_adapted_to_coupling {N : ℕ} {X : Set ℂ} (hX : IsOpen X)
    {Y : Set (Fin N → ℂ)} (hY : IsOpen Y) {R : ℝ} (hR : 0 < R)
    (hYR : Metric.ball (0 : Fin N → ℂ) R ⊆ Y) {r : ℝ} (hr : 0 < r)
    {lam : Fin N → ℂ → ℂ} (hlam_diff : ∀ i, DifferentiableOn ℂ (lam i) X)
    (hlam_ne : ∀ i, ∀ x ∈ X, lam i x ≠ 0)
    {G_an : ℂ × ℂ × (Fin N → ℂ) → (Fin N → ℂ)}
    {G_ser : ℕ → ℂ × (Fin N → ℂ) → (Fin N → ℂ)}
    (hG_an : DifferentiableOn ℂ G_an (X ×ˢ (borelDisc 0 r ×ˢ Y)))
    (hG_ser : ∀ k, DifferentiableOn ℂ (G_ser k) (X ×ˢ Y))
    {E : Fin N → Finset (Fin N)} {U : Fin N → Set ℂ}
    (hU_inv : ∀ i, IsForwardInvariantDomain X (lam i) (U i))
    (hU_sub : ∀ i, ∀ j ∈ E i, U i ⊆ U j)
    (hG_dep : ∀ i : Fin N, ∀ x ∈ U i, ∀ ℏ ∈ borelDisc 0 r,
      ∀ y y' : Fin N → ℂ, y ∈ Metric.ball 0 R → y' ∈ Metric.ball 0 R →
        (∀ j ∈ E i, y j = y' j) → G_an (x, ℏ, y) i = G_an (x, ℏ, y') i)
    (hG_gev : ∀ i : Fin N, ∃ C > (0 : ℝ), ∃ M > (0 : ℝ), ∀ m : ℕ, ∀ x ∈ U i,
      ∀ ℏ ∈ borelDisc 0 r, ∀ y ∈ Metric.ball (0 : Fin N → ℂ) R,
        ‖G_an (x, ℏ, y) i - ∑ k ∈ range m, ℏ ^ k * G_ser k (x, y) i‖ ≤
          C * M ^ m * (m.factorial : ℝ) * ‖ℏ‖ ^ m) :
    let g_ser := normalisedFormalCoeff G_ser lam
    (∀ i : Fin N, IsLocallyUniformlyBorelSummable (U i) (fun n x ↦ g_ser n x i)) ∧
    ∃ r₀ > (0 : ℝ), r₀ < r ∧ ∃ ρ > (0 : ℝ), ρ < R ∧
      ∃ g_comp : Fin N → ℂ → ℂ → ℂ,
        (∀ i : Fin N, DifferentiableOn ℂ (Function.uncurry (g_comp i)) (U i ×ˢ borelDisc 0 r₀)) ∧
        (∀ i : Fin N, ∀ x ∈ U i, ∀ ℏ ∈ borelDisc 0 r₀, ‖g_comp i x ℏ‖ ≤ ρ) ∧
        (∀ i : Fin N, ∀ x ∈ U i, ∀ ℏ ∈ borelDisc 0 r₀,
          ℏ * (lam i x)⁻¹ * deriv (fun u ↦ g_comp i u ℏ) x =
            g_comp i x ℏ + ℏ * G_an (x, ℏ, fun j ↦ if j ∈ E i then g_comp j x ℏ else 0) i) ∧
        (∀ i : Fin N, ∀ U₀ : Set ℂ, IsOpen U₀ → IsCompact (closure U₀) → closure U₀ ⊆ U i →
          (∀ x ∈ U₀, ∀ ℏ ∈ borelDisc 0 r₀,
            g_comp i x ℏ = borelResummation U₀ (fun n x ↦ g_ser n x i) x ℏ) ∧
          HasUniformGevrey1Param U₀ (borelDisc 0 r₀) (g_comp i) (fun n x ↦ g_ser n x i)) ∧
        let U_all : Set ℂ := ⋂ i : Fin N, U i
        let g : ℂ → ℂ → Fin N → ℂ := fun x ℏ i ↦ g_comp i x ℏ
        DifferentiableOn ℂ (Function.uncurry g) (U_all ×ˢ borelDisc 0 r₀) ∧
        (∀ x ∈ U_all, ∀ ℏ ∈ borelDisc 0 r₀, ‖g x ℏ‖ ≤ ρ) ∧
        (∀ x ∈ U_all, ∀ ℏ ∈ borelDisc 0 r₀, ∀ i : Fin N,
          ℏ * (lam i x)⁻¹ * deriv (fun u ↦ g u ℏ i) x = g x ℏ i + ℏ * G_an (x, ℏ, g x ℏ) i) ∧
        (∀ U₀ : Set ℂ, IsOpen U₀ → IsCompact (closure U₀) → closure U₀ ⊆ U_all →
          (∀ x ∈ U₀, ∀ ℏ ∈ borelDisc 0 r₀, g x ℏ = borelResummation U₀ g_ser x ℏ) ∧
          HasUniformGevrey1Param U₀ (borelDisc 0 r₀) g g_ser ∧
          ∀ g' : ℂ → ℂ → Fin N → ℂ,
            DifferentiableOn ℂ (Function.uncurry g') (U₀ ×ˢ borelDisc 0 r₀) →
            HasUniformGevrey1Param U₀ (borelDisc 0 r₀) g' g_ser →
            ∀ x ∈ U₀, ∀ ℏ ∈ borelDisc 0 r₀, g' x ℏ = g x ℏ) := by
  intro g_ser
  let ρ : ℝ := R / 2
  have hρ : 0 < ρ := half_pos hR
  have hρR : ρ < R := half_lt_self hR
  have hG_gev' := hG_gev
  choose C_i hC_i _ _ hgev_i using hG_gev
  let C : ℝ := 1 + ∑ i : Fin N, C_i i
  have hC : 0 < C := by
    have : 0 ≤ ∑ i : Fin N, C_i i := Finset.sum_nonneg fun i _ ↦ (hC_i i).le
    linarith
  have hG_diff_i : ∀ i : Fin N, DifferentiableOn ℂ (fun p ↦ G_an p i)
      (U i ×ˢ (borelDisc 0 r ×ˢ Metric.ball (0 : Fin N → ℂ) R)) := fun i ↦
    (differentiableOn_pi.mp hG_an) i |>.mono
      (prod_mono (hU_inv i).2.1 (prod_mono Subset.rfl hYR))
  have hG_bd_ball : ∀ i : Fin N, ∀ x ∈ U i, ∀ ℏ ∈ borelDisc 0 r,
      ∀ y ∈ Metric.ball (0 : Fin N → ℂ) R, ‖G_an (x, ℏ, y) i‖ ≤ C := by
    intro i x hx ℏ hh y hy
    have h0 := hgev_i i 0 x hx ℏ hh y hy
    simp only [Finset.range_zero, Finset.sum_empty, sub_zero, pow_zero, Nat.factorial_zero,
      Nat.cast_one, mul_one] at h0
    have hCi : C_i i ≤ C := by
      have := Finset.single_le_sum (fun j _ ↦ (hC_i j).le) (Finset.mem_univ i)
      dsimp [C]; linarith
    exact h0.trans hCi
  have hG_lip_i : ∀ i : Fin N, ∃ L_i > (0 : ℝ), ∀ x ∈ U i, ∀ ℏ ∈ borelDisc 0 r,
      ∀ y₁ ∈ Metric.closedBall (0 : Fin N → ℂ) ρ,
      ∀ y₂ ∈ Metric.closedBall (0 : Fin N → ℂ) ρ,
        ‖G_an (x, ℏ, y₁) i - G_an (x, ℏ, y₂) i‖ ≤ L_i * ‖y₁ - y₂‖ := by
    intro i
    let G_i : ℂ × ℂ × (Fin N → ℂ) → Fin N → ℂ := fun p _ ↦ G_an p i
    have hGi_diff : DifferentiableOn ℂ G_i
        (U i ×ˢ (borelDisc 0 r ×ˢ Metric.ball (0 : Fin N → ℂ) R)) :=
      differentiableOn_pi.mpr fun _ ↦ hG_diff_i i
    have hGi_bd : ∀ p ∈ U i ×ˢ (borelDisc 0 r ×ˢ Metric.ball (0 : Fin N → ℂ) R),
        ‖G_i p‖ ≤ C := fun p hp ↦
      (pi_norm_le_iff_of_nonneg hC.le).mpr fun _ ↦ hG_bd_ball i p.1 hp.1 p.2.1 hp.2.1 p.2.2 hp.2.2
    obtain ⟨L_i, hL_i, hlip⟩ := exists_lipschitz_of_differentiableOn_ball hρR hGi_diff hGi_bd
    refine ⟨L_i, hL_i, fun x hx ℏ hh y₁ hy₁ y₂ hy₂ ↦ ?_⟩
    simpa [G_i] using (norm_le_pi_norm (G_i (x, ℏ, y₁) - G_i (x, ℏ, y₂)) i).trans
      (hlip x hx ℏ hh y₁ hy₁ y₂ hy₂)
  choose L_i hL_i hlip_i using hG_lip_i
  let L : ℝ := 1 + ∑ i : Fin N, L_i i
  have hL : 0 < L := by
    have : 0 ≤ ∑ i : Fin N, L_i i := Finset.sum_nonneg fun i _ ↦ (hL_i i).le
    linarith
  let r₁ : ℝ := min (r / 2) (min (ρ / C) (1 / (2 * L)))
  have hr₁ : 0 < r₁ := lt_min (half_pos hr) (lt_min (div_pos hρ hC) (by positivity))
  have hr₁_le_r : r₁ ≤ r := (min_le_left _ _).trans (half_lt_self hr).le
  have hr₁_lt_r : r₁ < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  have hCr₁ : C * r₁ ≤ ρ := by
    have hr₁_le : r₁ ≤ ρ / C := (min_le_right _ _).trans (min_le_left _ _)
    calc C * r₁ ≤ C * (ρ / C) := mul_le_mul_of_nonneg_left hr₁_le hC.le
      _ = ρ := mul_div_cancel₀ ρ hC.ne'
  have hLr₁ : L * r₁ < 1 := by
    have hr₁_le : r₁ ≤ 1 / (2 * L) := (min_le_right _ _).trans (min_le_right _ _)
    calc L * r₁ ≤ L * (1 / (2 * L)) := mul_le_mul_of_nonneg_left hr₁_le hL.le
      _ = 1 / 2 := by field_simp [hL.ne']
      _ < 1 := by norm_num
  have hG_diff_r₁ : ∀ i : Fin N, DifferentiableOn ℂ (fun p ↦ G_an p i)
      (U i ×ˢ (borelDisc 0 r₁ ×ˢ Metric.ball (0 : Fin N → ℂ) R)) := fun i ↦
    (hG_diff_i i).mono (prod_mono Subset.rfl (prod_mono (borelDisc_mono hr₁ hr₁_le_r) Subset.rfl))
  have hG_bd_r₁ : ∀ i : Fin N, ∀ x ∈ U i, ∀ ℏ ∈ borelDisc 0 r₁,
      ∀ y ∈ Metric.closedBall (0 : Fin N → ℂ) ρ, ‖G_an (x, ℏ, y) i‖ ≤ C :=
    fun i x hx ℏ hh y hy ↦ hG_bd_ball i x hx ℏ (borelDisc_mono hr₁ hr₁_le_r hh) y
      (closedBall_subset_ball hρR hy)
  have hG_lip_r₁ : ∀ i : Fin N, ∀ x ∈ U i, ∀ ℏ ∈ borelDisc 0 r₁,
      ∀ y₁ ∈ Metric.closedBall (0 : Fin N → ℂ) ρ,
      ∀ y₂ ∈ Metric.closedBall (0 : Fin N → ℂ) ρ,
        ‖G_an (x, ℏ, y₁) i - G_an (x, ℏ, y₂) i‖ ≤ L * ‖y₁ - y₂‖ := by
    intro i x hx ℏ hh y₁ hy₁ y₂ hy₂
    have hLi_le : L_i i ≤ L := by
      have := Finset.single_le_sum (fun j _ ↦ (hL_i j).le) (Finset.mem_univ i)
      dsimp [L]; linarith
    exact (hlip_i i x hx ℏ (borelDisc_mono hr₁ hr₁_le_r hh) y₁ hy₁ y₂ hy₂).trans
      (mul_le_mul_of_nonneg_right hLi_le (norm_nonneg _))
  obtain ⟨g_comp, hg_diff₁, hg_bd₁, hg_fix₁⟩ := exists_charIntegralOp_fixedPoint
    hX hlam_diff hlam_ne hU_inv hU_sub hr₁ hρ hρR hL hCr₁ hLr₁
    hG_diff_r₁ hG_bd_r₁ hG_lip_r₁
  have hg_pde₁ : ∀ i : Fin N, ∀ x ∈ U i, ∀ ℏ ∈ borelDisc 0 r₁,
      ℏ * (lam i x)⁻¹ * deriv (fun u ↦ g_comp i u ℏ) x =
        g_comp i x ℏ + ℏ * G_an (x, ℏ, fun j ↦ if j ∈ E i then g_comp j x ℏ else 0) i :=
    fun i x hx ℏ hh ↦ charIntegralOp_fixedPoint_pde hX hlam_diff hlam_ne hU_inv hU_sub
      hr₁ hρ.le hρR hG_diff_r₁ hG_bd_r₁ hg_diff₁ hg_bd₁ hg_fix₁ hx hh
  have hcomp_bridge : ∀ (i : Fin N) (U₀ : Set ℂ), IsOpen U₀ → IsCompact (closure U₀) →
      closure U₀ ⊆ U i →
      HasUniformGevrey1Param U₀ (borelDisc 0 r₁) (g_comp i) (fun n x ↦ g_ser n x i) ∧
      IsUniformlyBorelSummable U₀ (fun n x ↦ g_ser n x i) ∧
      ∀ x ∈ U₀, ∀ ℏ ∈ borelDisc 0 (r₁ / 2),
        g_comp i x ℏ = borelResummation U₀ (fun n x ↦ g_ser n x i) x ℏ :=
    fun i U₀ hU₀_open hU₀_cpt hU₀_sub ↦
      component_gevrey_and_borel_of_charFixedPoint hX hY hr hr₁ hr₁_le_r hR hρ hρR hYR
        hlam_diff hlam_ne hU_inv hU_sub hG_an hG_ser hG_dep hG_gev' hg_diff₁ hg_bd₁ hg_pde₁
        i U₀ hU₀_open hU₀_cpt hU₀_sub
  let r₀ : ℝ := r₁ / 2
  have hr₀ : 0 < r₀ := half_pos hr₁
  have hr₀_le_r₁ : r₀ ≤ r₁ := (half_lt_self hr₁).le
  have hr₀_lt_r : r₀ < r := (half_lt_self hr₁).trans hr₁_lt_r
  have hdisc_sub : borelDisc 0 r₀ ⊆ borelDisc 0 r₁ := borelDisc_mono hr₀ hr₀_le_r₁
  have hloc_summ : ∀ i : Fin N, IsLocallyUniformlyBorelSummable (U i) (fun n x ↦ g_ser n x i) := by
    intro i
    rw [isLocallyUniformlyBorelSummable_iff, isLocallyUniformlyBorelSummableDir_iff]
    intro U₀ hU₀_open hU₀_cpt hU₀_sub
    exact isUniformlyBorelSummable_iff.mp (hcomp_bridge i U₀ hU₀_open hU₀_cpt hU₀_sub).2.1
  refine ⟨hloc_summ, r₀, hr₀, hr₀_lt_r, ρ, hρ, hρR, g_comp,
    fun i ↦ (hg_diff₁ i).mono (prod_mono Subset.rfl hdisc_sub),
    fun i x hx ℏ hh ↦ hg_bd₁ i x hx ℏ (hdisc_sub hh),
    fun i x hx ℏ hh ↦ hg_pde₁ i x hx ℏ (hdisc_sub hh),
    fun i U₀ hU₀_open hU₀_cpt hU₀_sub ↦ ?_, ?_⟩
  · obtain ⟨hgev_i, _, hres_i⟩ := hcomp_bridge i U₀ hU₀_open hU₀_cpt hU₀_sub
    exact ⟨hres_i, hgev_i.mono Subset.rfl hdisc_sub⟩
  · intro U_all g
    have hg_diff_all : DifferentiableOn ℂ (Function.uncurry g) (U_all ×ˢ borelDisc 0 r₀) :=
      differentiableOn_pi.mpr fun i ↦
        (hg_diff₁ i).mono (prod_mono (iInter_subset U i) hdisc_sub)
    have hg_bd_all : ∀ x ∈ U_all, ∀ ℏ ∈ borelDisc 0 r₀, ‖g x ℏ‖ ≤ ρ := fun x hx ℏ hh ↦
      (pi_norm_le_iff_of_nonneg hρ.le).mpr fun i ↦
        hg_bd₁ i x (mem_iInter.mp hx i) ℏ (hdisc_sub hh)
    have hg_pde_all : ∀ x ∈ U_all, ∀ ℏ ∈ borelDisc 0 r₀, ∀ i : Fin N,
        ℏ * (lam i x)⁻¹ * deriv (fun u ↦ g u ℏ i) x = g x ℏ i + ℏ * G_an (x, ℏ, g x ℏ) i := by
      intro x hx ℏ hh i
      have hxi : x ∈ U i := mem_iInter.mp hx i
      have hpde := hg_pde₁ i x hxi ℏ (hdisc_sub hh)
      have hy1 : (fun j ↦ if j ∈ E i then g_comp j x ℏ else 0) ∈ Metric.ball (0 : Fin N → ℂ) R := by
        rw [Metric.mem_ball, dist_zero_right]
        have hle : ‖fun j ↦ if j ∈ E i then g_comp j x ℏ else 0‖ ≤ ρ :=
          (pi_norm_le_iff_of_nonneg hρ.le).mpr fun j ↦ by
            by_cases hj : j ∈ E i
            · simp only [hj, ↓reduceIte]; exact hg_bd₁ j x (mem_iInter.mp hx j) ℏ (hdisc_sub hh)
            · simp only [hj, ↓reduceIte, norm_zero]; exact hρ.le
        exact hle.trans_lt hρR
      have hy2 : g x ℏ ∈ Metric.ball (0 : Fin N → ℂ) R := by
        rw [Metric.mem_ball, dist_zero_right]
        exact (hg_bd_all x hx ℏ hh).trans_lt hρR
      have hdep_eq := hG_dep i x hxi ℏ (borelDisc_mono hr₁ hr₁_le_r (hdisc_sub hh))
        _ (g x ℏ) hy1 hy2 fun j hj ↦ by simp only [hj, ↓reduceIte]; rfl
      simpa [g, hdep_eq] using hpde
    refine ⟨hg_diff_all, hg_bd_all, hg_pde_all, fun U₀ hU₀_open hU₀_cpt hU₀_sub ↦ ?_⟩
    have hgev₁ : HasUniformGevrey1Param U₀ (borelDisc 0 r₁) g g_ser :=
      hasUniformGevrey1Param_pi.mpr fun i ↦
        (hcomp_bridge i U₀ hU₀_open hU₀_cpt (hU₀_sub.trans (iInter_subset U i))).1
    have hg_diff_U₀₁ : DifferentiableOn ℂ (Function.uncurry g) (U₀ ×ˢ borelDisc 0 r₁) :=
      differentiableOn_pi.mpr fun i ↦
        (hg_diff₁ i).mono (prod_mono ((subset_closure.trans hU₀_sub).trans (iInter_subset U i))
          Subset.rfl)
    have hres_all : ∀ x ∈ U₀, ∀ ℏ ∈ borelDisc 0 r₀, g x ℏ = borelResummation U₀ g_ser x ℏ := by
      intro x hx ℏ hh
      rw [borelResummation_eq_dir]
      exact eq_borelResummationDir_of_hasUniformGevrey1Param hU₀_open hr₁ hg_diff_U₀₁ hgev₁ x hx ℏ
        hh
    have hgev₀ : HasUniformGevrey1Param U₀ (borelDisc 0 r₀) g g_ser :=
      hgev₁.mono Subset.rfl hdisc_sub
    have huniq : ∀ g' : ℂ → ℂ → Fin N → ℂ,
        DifferentiableOn ℂ (Function.uncurry g') (U₀ ×ˢ borelDisc 0 r₀) →
        HasUniformGevrey1Param U₀ (borelDisc 0 r₀) g' g_ser →
        ∀ x ∈ U₀, ∀ ℏ ∈ borelDisc 0 r₀, g' x ℏ = g x ℏ :=
      fun g' hg'_diff hg'_gev ↦ nevanlinna_uniqueness_param_prod hr₀ hg'_diff
        (hg_diff_all.mono (prod_mono (subset_closure.trans hU₀_sub) Subset.rfl)) hg'_gev hgev₀
    exact ⟨hres_all, hgev₀, huniq⟩

/-- **Theorem 2** (, `project.tex:576-584`, **Exact Existence and
Uniqueness on Common Forward-Invariant Domains**): deduced directly from Theorem 3
(`exact_domains_adapted_to_coupling`) by taking `E _ := Finset.univ` and `U _ := U`. -/
theorem exact_common_forward_invariant_existence_and_uniqueness {N : ℕ} {X : Set ℂ}
    (hX : IsOpen X) {Y : Set (Fin N → ℂ)} (hY : IsOpen Y) {R : ℝ} (hR : 0 < R)
    (hYR : Metric.ball (0 : Fin N → ℂ) R ⊆ Y) {r : ℝ} (hr : 0 < r)
    {lam : Fin N → ℂ → ℂ} (hlam_diff : ∀ i, DifferentiableOn ℂ (lam i) X)
    (hlam_ne : ∀ i, ∀ x ∈ X, lam i x ≠ 0)
    {G_an : ℂ × ℂ × (Fin N → ℂ) → (Fin N → ℂ)}
    {G_ser : ℕ → ℂ × (Fin N → ℂ) → (Fin N → ℂ)}
    (hG_an : DifferentiableOn ℂ G_an (X ×ˢ (borelDisc 0 r ×ˢ Y)))
    (hG_ser : ∀ k, DifferentiableOn ℂ (G_ser k) (X ×ˢ Y))
    {U : Set ℂ} (hU : IsCommonForwardInvariantDomain X lam U)
    (hG_gev : ∃ C > (0 : ℝ), ∃ M > (0 : ℝ), ∀ m : ℕ, ∀ x ∈ U,
      ∀ ℏ ∈ borelDisc 0 r, ∀ y ∈ Metric.ball (0 : Fin N → ℂ) R,
        ‖G_an (x, ℏ, y) - ∑ k ∈ range m, ℏ ^ k • G_ser k (x, y)‖ ≤
          C * M ^ m * (m.factorial : ℝ) * ‖ℏ‖ ^ m) :
    let g_ser := normalisedFormalCoeff G_ser lam
    IsLocallyUniformlyBorelSummable U g_ser ∧
    ∃ r₀ > (0 : ℝ), r₀ < r ∧ ∃ ρ > (0 : ℝ), ρ < R ∧
      ∃ g : ℂ → ℂ → Fin N → ℂ,
        DifferentiableOn ℂ (Function.uncurry g) (U ×ˢ borelDisc 0 r₀) ∧
        (∀ x ∈ U, ∀ ℏ ∈ borelDisc 0 r₀, ‖g x ℏ‖ ≤ ρ) ∧
        (∀ x ∈ U, ∀ ℏ ∈ borelDisc 0 r₀, ∀ i : Fin N,
          ℏ * (lam i x)⁻¹ * deriv (fun u ↦ g u ℏ i) x = g x ℏ i + ℏ * G_an (x, ℏ, g x ℏ) i) ∧
        (∀ U₀ : Set ℂ, IsOpen U₀ → IsCompact (closure U₀) → closure U₀ ⊆ U →
          (∀ x ∈ U₀, ∀ ℏ ∈ borelDisc 0 r₀, g x ℏ = borelResummation U₀ g_ser x ℏ) ∧
          HasUniformGevrey1Param U₀ (borelDisc 0 r₀) g g_ser ∧
          ∀ g' : ℂ → ℂ → Fin N → ℂ,
            DifferentiableOn ℂ (Function.uncurry g') (U₀ ×ˢ borelDisc 0 r₀) →
            HasUniformGevrey1Param U₀ (borelDisc 0 r₀) g' g_ser →
            ∀ x ∈ U₀, ∀ ℏ ∈ borelDisc 0 r₀, g' x ℏ = g x ℏ) := by
  intro g_ser
  obtain ⟨C, hC, M, hM, hgev⟩ := hG_gev
  have hG_gev_i : ∀ i : Fin N, ∃ C' > (0 : ℝ), ∃ M' > (0 : ℝ), ∀ m : ℕ, ∀ x ∈ U,
      ∀ ℏ ∈ borelDisc 0 r, ∀ y ∈ Metric.ball (0 : Fin N → ℂ) R,
        ‖G_an (x, ℏ, y) i - ∑ k ∈ range m, ℏ ^ k * G_ser k (x, y) i‖ ≤
          C' * M' ^ m * (m.factorial : ℝ) * ‖ℏ‖ ^ m := fun i ↦
    ⟨C, hC, M, hM, fun m x hx ℏ hh y hy ↦ by
      have hcoord : G_an (x, ℏ, y) i - ∑ k ∈ range m, ℏ ^ k * G_ser k (x, y) i =
          (G_an (x, ℏ, y) - ∑ k ∈ range m, ℏ ^ k • G_ser k (x, y)) i := by
        simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [hcoord]
      exact (norm_le_pi_norm _ i).trans (hgev m x hx ℏ hh y hy)⟩
  obtain ⟨hloc_i, r₀, hr₀, hr₀_r, ρ, hρ, hρR, g_comp, _, _, _, _,
      hg_diff, hg_bd, hg_pde, hU_all⟩ :=
    exact_domains_adapted_to_coupling hX hY hR hYR hr hlam_diff hlam_ne hG_an hG_ser
      (E := fun _ ↦ Finset.univ) (U := fun _ ↦ U) hU.2.2 (fun _ _ _ ↦ Subset.rfl)
      (fun _ _ _ _ _ y y' _ _ hdep ↦ by
        have hyy' : y = y' := funext fun j ↦ hdep j (Finset.mem_univ j)
        rw [hyy'])
      hG_gev_i
  have hU_sub_all : U ⊆ ⋂ i : Fin N, U := subset_iInter fun _ ↦ Subset.rfl
  have hloc : IsLocallyUniformlyBorelSummable U g_ser :=
    isLocallyUniformlyBorelSummable_pi.mpr hloc_i
  refine ⟨hloc, r₀, hr₀, hr₀_r, ρ, hρ, hρR, fun x ℏ i ↦ g_comp i x ℏ,
    hg_diff.mono (prod_mono hU_sub_all Subset.rfl),
    fun x hx ℏ hh ↦ hg_bd x (hU_sub_all hx) ℏ hh,
    fun x hx ℏ hh i ↦ hg_pde x (hU_sub_all hx) ℏ hh i,
    fun U₀ hU₀_open hU₀_cpt hU₀_sub ↦ hU_all U₀ hU₀_open hU₀_cpt (hU₀_sub.trans hU_sub_all)⟩

end MainTheorems

section NonVacuityWitness

/-- Concrete non-vacuity witness for Theorem 3 (`exact_domains_adapted_to_coupling`) and
Theorem 2 (`exact_common_forward_invariant_existence_and_uniqueness`): a coupled `N = 2`
nonlinear triangular normalised system on `X = {x : ℂ | 0 < x.re}` with `lam = ![1, -I]`,
coupling `E = ![∅, {0, 1}]`, and strictly nested adapted domains
`U 1 = {x | 0 < x.re ∧ 0 < x.im} ⊂ U 0 = {x | 0 < x.re}`. -/
theorem nonvacuity_triangular_adapted_domains :
    let X : Set ℂ := {x : ℂ | 0 < x.re}
    let U : Fin 2 → Set ℂ := ![X, {x : ℂ | 0 < x.re ∧ 0 < x.im}]
    let lam : Fin 2 → ℂ → ℂ := ![fun _ ↦ (1 : ℂ), fun _ ↦ -Complex.I]
    let G_ser : ℕ → ℂ × (Fin 2 → ℂ) → (Fin 2 → ℂ) := fun k p ↦
      match k with
      | 0 => ![(p.1 + 1)⁻¹, (p.1 + 1)⁻¹ * (p.2 0) ^ 2]
      | 1 => ![0, (p.1 + 1)⁻¹ * p.2 1]
      | _ + 2 => 0
    let G_an : ℂ × ℂ × (Fin 2 → ℂ) → (Fin 2 → ℂ) := fun p ↦
      G_ser 0 (p.1, p.2.2) + p.2.1 • G_ser 1 (p.1, p.2.2)
    let g_ser := normalisedFormalCoeff G_ser lam
    (U 1 ⊂ U 0) ∧ (U 1).Nonempty ∧
      (∀ i : Fin 2, IsLocallyUniformlyBorelSummable (U i) (fun n x ↦ g_ser n x i)) ∧
      IsLocallyUniformlyBorelSummable (U 1) g_ser ∧
      (∃ r₀ > (0 : ℝ), r₀ < 1 ∧ ∃ g_comp : Fin 2 → ℂ → ℂ → ℂ,
        (∀ i : Fin 2, DifferentiableOn ℂ (Function.uncurry (g_comp i)) (U i ×ˢ borelDisc 0 r₀)) ∧
        ∀ x ∈ U 1, ∀ ℏ ∈ borelDisc 0 r₀, ∀ i : Fin 2,
          ℏ * (lam i x)⁻¹ * deriv (fun u ↦ g_comp i u ℏ) x =
            g_comp i x ℏ + ℏ * G_an (x, ℏ, fun j ↦ g_comp j x ℏ) i) := by
  intro X U lam G_ser G_an g_ser
  let E : Fin 2 → Finset (Fin 2) := ![∅, {0, 1}]
  have hX_open : IsOpen X := isOpen_lt continuous_const Complex.continuous_re
  have hU1_open : IsOpen (U 1) :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt continuous_const Complex.continuous_im)
  have hU1_sub_U0 : U 1 ⊆ U 0 := fun _ hx ↦ hx.1
  have hU1_sub_X : U 1 ⊆ X := hU1_sub_U0
  have hU1_ssub : U 1 ⊂ U 0 := ⟨hU1_sub_U0, fun hsub ↦ by
    have hmem : (1 - Complex.I : ℂ) ∈ U 0 := by simp [U, X]
    have hmem1 := hsub hmem
    simp only [U, Matrix.cons_val_one, Matrix.cons_val_zero, mem_ofPred_eq, Complex.sub_re,
      Complex.one_re, Complex.I_re, sub_zero, Complex.sub_im, Complex.one_im, Complex.I_im,
      zero_sub] at hmem1
    linarith⟩
  have hU1_ne : (U 1).Nonempty := ⟨1 + Complex.I, by simp [U]⟩
  have hx1_ne : ∀ x ∈ X, x + 1 ≠ 0 := fun x hx h0 ↦ by
    have hx_re : 0 < x.re := hx
    have hre : 1 < (x + 1).re := by simp only [Complex.add_re, Complex.one_re]; linarith
    rw [h0, Complex.zero_re] at hre
    linarith
  have hx1_bd : ∀ x ∈ X, ‖(x + 1)⁻¹‖ ≤ (1 : ℝ) := fun x hx ↦ by
    have hx_re : 0 < x.re := hx
    have hre : (1 : ℝ) ≤ ‖x + 1‖ :=
      (show (1 : ℝ) ≤ (x + 1).re by simp only [Complex.add_re, Complex.one_re]; linarith).trans
        (Complex.re_le_norm _)
    rw [norm_inv]
    exact (inv_anti₀ zero_lt_one hre).trans_eq inv_one
  have hlam_diff : ∀ i : Fin 2, DifferentiableOn ℂ (lam i) X := fun i ↦ by
    fin_cases i <;> exact differentiableOn_const _
  have hlam_ne : ∀ i : Fin 2, ∀ x ∈ X, lam i x ≠ 0 := fun i x _ ↦ by
    fin_cases i
    · exact one_ne_zero
    · exact neg_ne_zero.mpr Complex.I_ne_zero
  have hU_inv : ∀ i : Fin 2, IsForwardInvariantDomain X (lam i) (U i) := fun i ↦ by
    fin_cases i
    · change IsForwardInvariantDomain X (fun _ ↦ (1 : ℂ)) X
      rw [isForwardInvariantDomain_const_iff hX_open Subset.rfl]
      intro x hx t ht
      have hx_re : 0 < x.re := hx
      change 0 < (x + (t : ℂ) * (1 : ℂ)⁻¹).re
      simp only [inv_one, mul_one, Complex.add_re, Complex.ofReal_re]
      linarith
    · change IsForwardInvariantDomain X (fun _ ↦ -Complex.I) (U 1)
      rw [isForwardInvariantDomain_const_iff hU1_open hU1_sub_X]
      intro x hx t ht
      have hinvI : (-Complex.I)⁻¹ = Complex.I := by rw [inv_neg, Complex.inv_I, neg_neg]
      rw [hinvI]
      exact ⟨by simp; linarith [hx.1], by simp; linarith [hx.2, ht]⟩
  have hU_sub : ∀ i : Fin 2, ∀ j ∈ E i, U i ⊆ U j := fun i j hj ↦ by
    fin_cases i
    · simp [E] at hj
    · fin_cases j
      · exact hU1_sub_U0
      · exact Subset.rfl
  have hG_ser_diff : ∀ k, DifferentiableOn ℂ (G_ser k) (X ×ˢ Set.univ) := by
    let S : Set (ℂ × (Fin 2 → ℂ)) := X ×ˢ Set.univ
    have hx_inv : DifferentiableOn ℂ (fun p : ℂ × (Fin 2 → ℂ) ↦ (p.1 + 1)⁻¹) S :=
      (differentiableOn_fst.add (differentiableOn_const 1)).inv fun p hp ↦ hx1_ne p.1 hp.1
    have hy0 : DifferentiableOn ℂ (fun p : ℂ × (Fin 2 → ℂ) ↦ p.2 0) S :=
      (differentiableOn_pi.mp differentiableOn_snd) 0
    have hy1 : DifferentiableOn ℂ (fun p : ℂ × (Fin 2 → ℂ) ↦ p.2 1) S :=
      (differentiableOn_pi.mp differentiableOn_snd) 1
    intro k
    refine differentiableOn_pi.mpr fun i ↦ ?_
    rcases k with _ | _ | k
    · fin_cases i
      · exact hx_inv
      · exact (hx_inv.mul (hy0.mul hy0)).congr fun p _ ↦ by simp [G_ser, pow_two]
    · fin_cases i
      · exact differentiableOn_const 0
      · exact hx_inv.mul hy1
    · exact differentiableOn_const 0
  have hG_an_diff : DifferentiableOn ℂ G_an (X ×ˢ (borelDisc 0 1 ×ˢ Set.univ)) := by
    let S3 : Set (ℂ × ℂ × (Fin 2 → ℂ)) := X ×ˢ (borelDisc 0 1 ×ˢ Set.univ)
    let projXY : ℂ × ℂ × (Fin 2 → ℂ) → ℂ × (Fin 2 → ℂ) := fun p ↦ (p.1, p.2.2)
    have hprojXY : DifferentiableOn ℂ projXY S3 :=
      differentiableOn_fst.prodMk (differentiableOn_snd.comp differentiableOn_snd fun _ hp ↦ hp.2)
    have hmaps : MapsTo projXY S3 (X ×ˢ Set.univ) := fun p hp ↦ ⟨hp.1, trivial⟩
    have hℏ : DifferentiableOn ℂ (fun p : ℂ × ℂ × (Fin 2 → ℂ) ↦ p.2.1) S3 :=
      differentiableOn_fst.comp differentiableOn_snd fun _ hp ↦ hp.2
    exact ((hG_ser_diff 0).comp hprojXY hmaps).add
      (hℏ.smul ((hG_ser_diff 1).comp hprojXY hmaps))
  have hG_dep : ∀ i : Fin 2, ∀ x ∈ U i, ∀ ℏ ∈ borelDisc 0 1,
      ∀ y y' : Fin 2 → ℂ, y ∈ Metric.ball 0 1 → y' ∈ Metric.ball 0 1 →
        (∀ j ∈ E i, y j = y' j) → G_an (x, ℏ, y) i = G_an (x, ℏ, y') i := by
    intro i x _ ℏ _ y y' _ _ hdep
    fin_cases i
    · rfl
    · have h0 : y 0 = y' 0 := hdep 0 (by simp [E])
      have h1 : y 1 = y' 1 := hdep 1 (by simp [E])
      simp [G_an, G_ser, h0, h1]
  have hG_gev_pt : ∀ (i : Fin 2) (m : ℕ) (x : ℂ), x ∈ X → ∀ ℏ ∈ borelDisc 0 1,
      ∀ y ∈ Metric.ball (0 : Fin 2 → ℂ) 1,
        ‖G_an (x, ℏ, y) i - ∑ k ∈ range m, ℏ ^ k * G_ser k (x, y) i‖ ≤
          (2 : ℝ) * (1 : ℝ) ^ m * (m.factorial : ℝ) * ‖ℏ‖ ^ m := by
    intro i m x hxX ℏ hh y hy
    have hx_bd := hx1_bd x hxX
    have hℏ_lt : ‖ℏ‖ < 1 := norm_lt_of_mem_borelDisc zero_lt_one hh
    have hy_lt : ‖y‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hy
    have hy0 : ‖y 0‖ < 1 := (norm_le_pi_norm y 0).trans_lt hy_lt
    have hy1 : ‖y 1‖ < 1 := (norm_le_pi_norm y 1).trans_lt hy_lt
    have hbd0 : ‖G_ser 0 (x, y) i‖ ≤ 1 := by
      fin_cases i
      · exact hx_bd
      · change ‖(x + 1)⁻¹ * (y 0) ^ 2‖ ≤ 1
        rw [norm_mul, norm_pow]; nlinarith [norm_nonneg (y 0)]
    have hbd1 : ‖G_ser 1 (x, y) i‖ ≤ 1 := by
      fin_cases i
      · simp [G_ser]
      · change ‖(x + 1)⁻¹ * y 1‖ ≤ 1
        rw [norm_mul]; nlinarith [norm_nonneg (y 1)]
    have hGan_i : G_an (x, ℏ, y) i = G_ser 0 (x, y) i + ℏ * G_ser 1 (x, y) i := rfl
    rcases m with _ | _ | m
    · rw [Finset.range_zero, Finset.sum_empty, sub_zero, hGan_i, one_pow, mul_one,
        Nat.factorial_zero, Nat.cast_one, pow_zero, mul_one]
      have h1 := norm_add_le (G_ser 0 (x, y) i) (ℏ * G_ser 1 (x, y) i)
      rw [norm_mul] at h1
      nlinarith [norm_nonneg ℏ, norm_nonneg (G_ser 1 (x, y) i)]
    · rw [Finset.sum_range_one, pow_zero, one_mul, hGan_i, add_sub_cancel_left, norm_mul,
        one_pow, mul_one, Nat.factorial_one, Nat.cast_one, pow_one, mul_one]
      nlinarith [norm_nonneg ℏ]
    · have hsum_eq : ∑ k ∈ range (m + 2), ℏ ^ k * G_ser k (x, y) i = G_an (x, ℏ, y) i := by
        rw [show m + 2 = 2 + m from Nat.add_comm m 2, Finset.sum_range_add,
          Finset.sum_range_succ, Finset.sum_range_one]
        have htail : ∑ k ∈ range m, ℏ ^ (2 + k) * G_ser (2 + k) (x, y) i = 0 :=
          Finset.sum_eq_zero fun k _ ↦ by
            rw [Nat.add_comm 2 k]; have hz : G_ser (k + 2) (x, y) i = 0 := rfl; rw [hz, mul_zero]
        rw [htail, add_zero, pow_zero, one_mul, pow_one, hGan_i]
      rw [hsum_eq, sub_self, norm_zero]
      positivity
  have hG_gev : ∀ i : Fin 2, ∃ C > (0 : ℝ), ∃ M > (0 : ℝ), ∀ m : ℕ, ∀ x ∈ U i,
      ∀ ℏ ∈ borelDisc 0 1, ∀ y ∈ Metric.ball (0 : Fin 2 → ℂ) 1,
        ‖G_an (x, ℏ, y) i - ∑ k ∈ range m, ℏ ^ k * G_ser k (x, y) i‖ ≤
          C * M ^ m * (m.factorial : ℝ) * ‖ℏ‖ ^ m := fun i ↦
    ⟨2, by norm_num, 1, one_pos, fun m x hx ℏ hh y hy ↦
      hG_gev_pt i m x ((hU_inv i).2.1 hx) ℏ hh y hy⟩
  obtain ⟨hloc_i, r₀, hr₀, hr₀_lt, _, _, _, g_comp, hg_diff, _, _, _, _, _, hg_pde, _⟩ :=
    exact_domains_adapted_to_coupling hX_open isOpen_univ zero_lt_one (subset_univ _) zero_lt_one
      hlam_diff hlam_ne hG_an_diff hG_ser_diff hU_inv hU_sub hG_dep hG_gev
  have hU_common : IsCommonForwardInvariantDomain X lam (U 1) :=
    ⟨hU1_open, hU1_sub_X, fun i ↦ by
      fin_cases i
      · change IsForwardInvariantDomain X (fun _ ↦ (1 : ℂ)) (U 1)
        rw [isForwardInvariantDomain_const_iff hU1_open hU1_sub_X]
        intro x hx t ht
        exact ⟨by simp; linarith [hx.1, ht], by simp; linarith [hx.2]⟩
      · exact hU_inv 1⟩
  have hG_gev_vec : ∃ C > (0 : ℝ), ∃ M > (0 : ℝ), ∀ m : ℕ, ∀ x ∈ U 1,
      ∀ ℏ ∈ borelDisc 0 1, ∀ y ∈ Metric.ball (0 : Fin 2 → ℂ) 1,
        ‖G_an (x, ℏ, y) - ∑ k ∈ range m, ℏ ^ k • G_ser k (x, y)‖ ≤
          C * M ^ m * (m.factorial : ℝ) * ‖ℏ‖ ^ m :=
    ⟨2, by norm_num, 1, one_pos, fun m x hx ℏ hh y hy ↦
      (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ by
        simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        exact hG_gev_pt i m x (hU1_sub_X hx) ℏ hh y hy⟩
  obtain ⟨hloc_common, _⟩ := exact_common_forward_invariant_existence_and_uniqueness
    hX_open isOpen_univ zero_lt_one (subset_univ _) zero_lt_one hlam_diff hlam_ne
    hG_an_diff hG_ser_diff hU_common hG_gev_vec
  have hU_inter : U 1 = ⋂ i : Fin 2, U i := by
    ext x
    simp only [mem_iInter, Fin.forall_fin_two]
    exact ⟨fun hx ↦ ⟨hU1_sub_U0 hx, hx⟩, fun h ↦ h.2⟩
  refine ⟨hU1_ssub, hU1_ne, hloc_i, hloc_common, r₀, hr₀, hr₀_lt, g_comp, hg_diff,
    fun x hx ℏ hh i ↦ hg_pde x (hU_inter ▸ hx) ℏ hh i⟩

end NonVacuityWitness

end Papers.arxiv_2201_04526

