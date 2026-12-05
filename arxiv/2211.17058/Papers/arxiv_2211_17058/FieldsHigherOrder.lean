module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jordi Gaset, Manuel Lainz, Arnau Mas,
   Xavier Rivas, "The Herglotz variational principle for dissipative field theories",
   arXiv:2211.17058, https://arxiv.org/abs/2211.17058, DOI:
   https://doi.org/10.1142/S2972458924500060. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Star
public import Papers.arxiv_2211_17058.FieldsHigherOrderOps

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.DifferentialForm.Poincare
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts

/-!
# Higher-Order Herglotz Variational Principle for Fields

Formalization of higher-order integration by parts, unguarded vakonomic collapse, Corollary 4.3,
and Theorem 4.4 of *The Herglotz variational principle for dissipative field theories*
(`arXiv:2211.17058`), proved under standard Lean axioms on top of `FieldsHigherOrderOps.lean`:

1. **Higher-order integration by parts (`§4`)**: single-direction integration by parts
   `setIntegral_clm_dirDeriv_single_eq_neg`, multi-index integration by parts
   `setIntegral_clm_multiPartial_eq`, and clarification `not_totalDeriv_one_sub_mul_eq_neg_mul`
   of the intermediate display at `main.tex:987`.
2. **Unguarded vs. normal vakonomic characterization (`§4`, Corollary 4.3)**: unguarded collapse
   `isUnguardedHigherOrderVakonomicField_of_constrained`, abnormal `λ ≡ 1` stationarity
   `isMultiplierStationaryHO_const_one`, multiplier Euler–Lagrange characterization
   `isMultiplierStationaryHO_iff_eulerLagrange`, connectedness propagation
   `lam_ne_one_ho_of_isConnected`, and `cor_higherOrder_vakonomic_iff_nowhere_abnormal`.
3. **Theorem 4.4 (`§4`)**: section-operator equivalence
   `herglotz_principle_fields_higherOrder_sectionOp` and full jet-prolongation form
   `herglotz_principle_fields_higherOrder`.

## Main declarations

* `Papers.arxiv_2211_17058.not_totalDeriv_one_sub_mul_eq_neg_mul`,
  `Papers.arxiv_2211_17058.setIntegral_clm_dirDeriv_single_eq_neg`,
  `Papers.arxiv_2211_17058.setIntegral_clm_multiPartial_eq`.
* `Papers.arxiv_2211_17058.isUnguardedHigherOrderVakonomicField_of_constrained`,
  `Papers.arxiv_2211_17058.isMultiplierStationaryHO_const_one`,
  `Papers.arxiv_2211_17058.isMultiplierStationaryHO_iff_eulerLagrange`,
  `Papers.arxiv_2211_17058.cor_higherOrder_vakonomic_iff_nowhere_abnormal`.
* `Papers.arxiv_2211_17058.herglotz_principle_fields_higherOrder_sectionOp`,
  `Papers.arxiv_2211_17058.herglotz_principle_fields_higherOrder`.

## Source correspondence

* Section 4 (`main.tex:900-990`):
  `isUnguardedHigherOrderVakonomicField_of_constrained`,
  `cor_higherOrder_vakonomic_iff_nowhere_abnormal`,
  `herglotz_principle_fields_higherOrder`.

## Formalization Notes

* Section 4 (`\label{dfn:LagMultfieldHO}`, `main.tex:900-925`): without the normal-multiplier
  guard `∃ x ∈ D, λ(x) ≠ 1`, `λ ≡ 1` renders `𝒜_λ` stationary for every constrained section.
* Section 4 (`main.tex:987`): `D_μ((1 - λ) F) = -D_μ(λ F)` fails in general
  (`not_totalDeriv_one_sub_mul_eq_neg_mul`); the proof proceeds directly via
  `multiPartial_one_sub_lam_smul`.
-/

public section

namespace Papers.arxiv_2211_17058

open ContinuousLinearMap Filter Function MeasureTheory Set Topology
open scoped ContDiff Manifold Topology

/-! ### 1. Integration by Parts and `main.tex:987` Clarification (`§4`) -/

/-- Clarification of the intermediate equality in `main.tex:987`: even for smooth `λ ≠ 1` with
`∂_μ λ = 0` and smooth `G`, `∂_μ ((1 - λ) G)` does not equal `- ∂_μ (λ G)` in general (since
`∂_μ ((1 - λ) G) = ∂_μ G - ∂_μ (λ G)`), whereas `dirDeriv_one_sub_lam_smul_at` directly yields the
identity `∂_μ ((1 - λ) G) = (1 - λ) D^ℒ_μ G` used to prove Theorem 4.4. -/
theorem not_totalDeriv_one_sub_mul_eq_neg_mul :
    ∃ (lam G : (Fin 1 → ℝ) → ℝ),
      ContDiff ℝ ∞ lam ∧ ContDiff ℝ ∞ G ∧ (∀ x, lam x ≠ 1) ∧
        (∀ x (μ : Fin 1), (1 - lam x) * 0 - dirDeriv μ lam x = 0) ∧
        dirDeriv 0 (fun y ↦ (1 - lam y) * G y) 0 ≠ -dirDeriv 0 (fun y ↦ lam y * G y) 0 := by
  let pr₀ : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  refine ⟨fun _ ↦ (1 / 2 : ℝ), pr₀, contDiff_const, ContinuousLinearMap.contDiff pr₀,
    fun _ ↦ by norm_num, fun _ _ ↦ by simp [dirDeriv_apply], ?_⟩
  have hproj : HasFDerivAt (⇑pr₀) pr₀ 0 := ContinuousLinearMap.hasFDerivAt pr₀
  have h1 : dirDeriv 0 (fun y : Fin 1 → ℝ ↦ (1 - (1 / 2 : ℝ)) * pr₀ y) 0 = 1 / 2 := by
    rw [dirDeriv_apply, (hproj.const_mul (1 - (1 / 2 : ℝ))).fderiv]; norm_num [pr₀]
  have h2 : dirDeriv 0 (fun y : Fin 1 → ℝ ↦ (1 / 2 : ℝ) * pr₀ y) 0 = 1 / 2 := by
    rw [dirDeriv_apply, (hproj.const_mul (1 / 2 : ℝ)).fderiv]; norm_num [pr₀]
  rw [h1, h2]; norm_num

private lemma hasCompactSupport_of_zero_imp {X α β : Type*} [TopologicalSpace X] [Zero α]
    [Zero β] {η : X → α} {f : X → β} (hη : HasCompactSupport η)
    (h0 : ∀ x, η x = 0 → f x = 0) : HasCompactSupport f ∧ tsupport f ⊆ tsupport η := by
  have hts : tsupport f ⊆ tsupport η :=
    closure_minimal (fun x hx ↦ subset_tsupport η fun hη0 ↦ hx (h0 x hη0)) (isClosed_tsupport η)
  exact ⟨hη.of_isClosed_subset (isClosed_tsupport f) hts, hts⟩

/-- Single-step integration by parts on open `D ⊆ Fin m → ℝ` for continuous-linear-functional
fields `P : (Fin m → ℝ) → U →L[ℝ] ℝ` against compactly supported smooth variations `η`. -/
theorem setIntegral_clm_dirDeriv_single_eq_neg {m : ℕ} {U : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] {D : Set (Fin m → ℝ)} (hD : IsOpen D)
    {P : (Fin m → ℝ) → U →L[ℝ] ℝ} (hP : ContDiffOn ℝ ∞ P D)
    {η : (Fin m → ℝ) → U} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hηD : tsupport η ⊆ D) (μ : Fin m) :
    ∫ x in D, P x (dirDeriv μ η x) = -∫ x in D, dirDeriv μ P x (η x) := by
  obtain ⟨ψ, hψ, _, hηψ, _, hψD⟩ := hηc.exists_contDiff_cutoff hD hηD
  let P_ext : (Fin m → ℝ) → U →L[ℝ] ℝ := fun x ↦ ψ x • P x
  have hP_ext : ContDiff ℝ ∞ P_ext := hP.contDiff_smul_of_tsupport_subset hD hψ.contDiffOn hψD
  let g : (Fin m → ℝ) → ℝ := fun x ↦ P_ext x (η x)
  have hg : ContDiff ℝ ∞ g := hP_ext.clm_apply hη
  have hgc : HasCompactSupport g :=
    (hasCompactSupport_of_zero_imp hηc fun x h0 ↦ by simp [g, h0]).1
  have hg_int : ∫ x, dirDeriv μ g x = 0 := by
    rw [dirDeriv_def]
    exact TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport (μ := volume)
      (hg.of_le (by simp)) hgc (Pi.single μ 1)
  let f₁ : (Fin m → ℝ) → ℝ := fun x ↦ P_ext x (dirDeriv μ η x)
  let f₂ : (Fin m → ℝ) → ℝ := fun x ↦ dirDeriv μ P_ext x (η x)
  have hdη_cpt : HasCompactSupport (dirDeriv μ η) :=
    hηc.of_isClosed_subset (isClosed_tsupport _) (tsupport_dirDeriv_subset μ η)
  have hf₁_int : Integrable f₁ :=
    (hP_ext.continuous.clm_apply
      (contDiff_dirDeriv hη μ).continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_of_zero_imp hdη_cpt fun x h0 ↦
        show P_ext x (dirDeriv μ η x) = 0 by rw [h0, map_zero]).1
  have hf₂_int : Integrable f₂ :=
    ((contDiff_dirDeriv hP_ext μ).continuous.clm_apply
      hη.continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_of_zero_imp hηc fun x h0 ↦
        show dirDeriv μ P_ext x (η x) = 0 by rw [h0, map_zero]).1
  have hg_leibniz (x : Fin m → ℝ) : dirDeriv μ g x = f₁ x + f₂ x := by
    have hfd := (hP_ext.differentiable (by simp) x).hasFDerivAt.clm_apply
      (hη.differentiable (by simp) x).hasFDerivAt
    rw [dirDeriv_apply, show g = fun y ↦ P_ext y (η y) from rfl, hfd.fderiv]
    simp only [add_apply, flip_apply, ContinuousLinearMap.comp_apply, ← dirDeriv_apply, f₁, f₂]
  have hsum_zero : (∫ x, f₁ x) + ∫ x, f₂ x = 0 := by
    rw [← integral_add hf₁_int hf₂_int]; simpa only [hg_leibniz] using hg_int
  have hf₁_eq : ∫ x in D, P x (dirDeriv μ η x) = ∫ x, f₁ x := by
    have hset : ∫ x in D, P x (dirDeriv μ η x) = ∫ x in D, f₁ x := by
      refine setIntegral_congr_fun hD.measurableSet fun x _ ↦ ?_
      by_cases hx_in : x ∈ tsupport η
      · dsimp only [f₁, P_ext]; rw [show ψ x = 1 from interior_subset (hηψ hx_in), one_smul]
      · simp only [f₁, dirDeriv_eq_zero_of_notMem_tsupport μ hx_in, map_zero]
    exact hset.trans (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxD ↦ by
      simp only [f₁, dirDeriv_eq_zero_of_notMem_tsupport μ fun hx_in ↦ hxD (hηD hx_in),
        map_zero])
  have hf₂_eq : ∫ x in D, dirDeriv μ P x (η x) = ∫ x, f₂ x := by
    have hset : ∫ x in D, dirDeriv μ P x (η x) = ∫ x in D, f₂ x := by
      refine setIntegral_congr_fun hD.measurableSet fun x _ ↦ ?_
      by_cases hx_in : x ∈ tsupport η
      · have hev : P_ext =ᶠ[𝓝 x] P := by
          filter_upwards [isOpen_interior.mem_nhds (hηψ hx_in)] with y hy
          simp [P_ext, show ψ y = 1 from interior_subset hy]
        dsimp only [f₂]; rw [dirDeriv_congr_nhds hev μ]
      · simp only [f₂, image_eq_zero_of_notMem_tsupport hx_in, map_zero]
    exact hset.trans (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxD ↦ by
      simp only [f₂, image_eq_zero_of_notMem_tsupport fun hx_in ↦ hxD (hηD hx_in), map_zero])
  rw [hf₁_eq, hf₂_eq]; exact eq_neg_of_add_eq_zero_left hsum_zero

/-- **Higher-order integration by parts** (`main.tex:956-989`): on an open set `D ⊆ Fin m → ℝ`,
for smooth `P : (Fin m → ℝ) → U →L[ℝ] ℝ` on `D`, smooth compactly supported `ξu` with
`tsupport ξu ⊆ D`, and any multi-index `I : JetMultiIndex m r`,
`∫_D P(x)(∂^I ξu(x)) dx = (-1)^{|I|} ∫_D (∂^I P(x))(ξu(x)) dx`. -/
theorem setIntegral_clm_multiPartial_eq {m r : ℕ} {U : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] {D : Set (Fin m → ℝ)} (hD : IsOpen D)
    {P : (Fin m → ℝ) → U →L[ℝ] ℝ} (hP : ContDiffOn ℝ ∞ P D)
    {ξu : (Fin m → ℝ) → U} (hξ : ContDiff ℝ ∞ ξu) (hξc : HasCompactSupport ξu)
    (hξD : tsupport ξu ⊆ D) (I : JetMultiIndex m r) :
    ∫ x in D, P x (multiPartial I.1 ξu x) =
      ((-1 : ℝ) ^ I.order) * ∫ x in D, multiPartial I.1 P x (ξu x) := by
  have hfold_supp : ∀ l : List (Fin m),
      ContDiff ℝ ∞ (l.foldr dirDeriv ξu) ∧
        HasCompactSupport (l.foldr dirDeriv ξu) ∧ tsupport (l.foldr dirDeriv ξu) ⊆ D := by
    intro l; induction l with
    | nil => exact ⟨hξ, hξc, hξD⟩
    | cons μ rest ih =>
      rcases ih with ⟨h_cd, h_cpt, h_sub⟩
      have ht_sub := tsupport_dirDeriv_subset μ (rest.foldr dirDeriv ξu)
      exact ⟨contDiff_dirDeriv h_cd μ, h_cpt.of_isClosed_subset (isClosed_tsupport _) ht_sub,
        ht_sub.trans h_sub⟩
  have hfold_ibp : ∀ (l : List (Fin m)) (Q : (Fin m → ℝ) → U →L[ℝ] ℝ), ContDiffOn ℝ ∞ Q D →
        ∫ x in D, Q x (l.foldr dirDeriv ξu x) =
          ((-1 : ℝ) ^ l.length) * ∫ x in D, (l.foldr dirDeriv Q x) (ξu x) := by
    intro l; induction l with
    | nil => intro _ _; simp
    | cons μ rest ih =>
      intro Q hQ
      rcases hfold_supp rest with ⟨hη_cd, hη_cpt, hη_sub⟩
      rw [List.foldr_cons, setIntegral_clm_dirDeriv_single_eq_neg hD hQ hη_cd hη_cpt hη_sub μ,
        ih (dirDeriv μ Q) (contDiffOn_dirDeriv_of_isOpen hQ hD μ)]
      have hcongr : ∫ x in D, (rest.foldr dirDeriv (dirDeriv μ Q) x) (ξu x) =
          ∫ x in D, ((μ :: rest).foldr dirDeriv Q x) (ξu x) := by
        refine setIntegral_congr_fun hD.measurableSet fun x hxD ↦ ?_
        have hfold_app : rest.foldr dirDeriv (dirDeriv μ Q) = (rest ++ [μ]).foldr dirDeriv Q := by
          rw [List.foldr_append, List.foldr_cons, List.foldr_nil]
        rw [hfold_app, foldr_dirDeriv_perm_of_contDiffOn hQ hD
          (List.perm_append_singleton μ rest) hxD]
      rw [hcongr, List.length_cons, pow_succ']; ring
  rw [show (fun x ↦ P x (multiPartial I.1 ξu x)) =
        fun x ↦ P x ((dirIndexList I.1).foldr dirDeriv ξu x) from
      funext fun x ↦ by rw [multiPartial_def, iteratedOp_eq_foldr],
    show (fun x ↦ multiPartial I.1 P x (ξu x)) =
        fun x ↦ ((dirIndexList I.1).foldr dirDeriv P x) (ξu x) from
      funext fun x ↦ by rw [multiPartial_def, iteratedOp_eq_foldr],
    hfold_ibp (dirIndexList I.1) P hP, dirIndexList_length, JetMultiIndex.order_apply]

/-! ### 4. Unguarded Collapse, Corollary 4.3, and Theorem 4.4 -/

private lemma fderiv_apply_eq_sum_dirDeriv {m : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : (Fin m → ℝ) → F) (y v : Fin m → ℝ) :
    fderiv ℝ f y v = ∑ ν : Fin m, v ν • dirDeriv ν f y := by
  have hv : v = ∑ ν : Fin m, v ν • (Pi.single ν 1 : Fin m → ℝ) := by
    ext τ; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]; simp only [map_smul, dirDeriv_apply]

private lemma multiPartial_add_smul_apply_of_isOpen {m : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {D : Set (Fin m → ℝ)} (hD : IsOpen D)
    {f g : (Fin m → ℝ) → F} (hf : ContDiffOn ℝ ∞ f D) (hg : ContDiff ℝ ∞ g)
    (I : Fin m → ℕ) (s : ℝ) {x : Fin m → ℝ} (hx : x ∈ D) :
    multiPartial I (f + s • g) x = multiPartial I f x + s • multiPartial I g x := by
  let vs : List (Fin m → ℝ) := (dirIndexList I).map fun μ ↦ (Pi.single μ 1 : Fin m → ℝ)
  have hsg : ContDiff ℝ ∞ (s • g) := contDiff_const.smul hg
  rw [multiPartial_eq_iteratedFDerivAlong, multiPartial_eq_iteratedFDerivAlong,
    multiPartial_eq_iteratedFDerivAlong]
  change TauCeti.iteratedFDerivAlong ℝ vs (f + s • g) x =
    TauCeti.iteratedFDerivAlong ℝ vs f x + s • TauCeti.iteratedFDerivAlong ℝ vs g x
  rw [TauCeti.iteratedFDerivAlong_add_apply_of_isOpen hf hsg.contDiffOn hD vs (by simp) hx,
    TauCeti.iteratedFDerivAlong_const_smul hg s vs (by simp), Pi.smul_apply]

private lemma hasDerivAt_evalHOLagrangian_curve {m r : ℕ} {U : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] {D : Set (Fin m → ℝ)} (hD : IsOpen D)
    {L : HigherOrderLagrangian m U r} (hL : ContDiff ℝ ∞ L)
    {ρ ξ : FieldSection m U} (hρ1 : ContDiffOn ℝ ∞ ρ.1 D) (hξ1 : ContDiff ℝ ∞ ξ.1)
    {x : Fin m → ℝ} (hx : x ∈ D) :
    HasDerivAt
      (fun s : ℝ ↦ evalHOLagrangian L (jetProlong r (ρ.1 + s • ξ.1, ρ.2 + s • ξ.2) x))
      ((∑ I : JetMultiIndex m r, partialUHO L (jetProlong r ρ x) I (multiPartial I.1 ξ.1 x)) +
        ∑ ν : Fin m, partialZHO L (jetProlong r ρ x) ν * ξ.2 x ν) 0 := by
  let p₀ : JetSpace m U r := jetProlong r ρ x
  let δv : (Fin m → ℝ) × (JetMultiIndex m r → U) × (Fin m → ℝ) :=
    (0, fun I ↦ multiPartial I.1 ξ.1 x, ξ.2 x)
  have hcurve :
      (fun s : ℝ ↦ evalHOLagrangian L (jetProlong r (ρ.1 + s • ξ.1, ρ.2 + s • ξ.2) x)) =
        L ∘ fun s : ℝ ↦ jetLagrangianEval p₀ + s • δv := by
    ext s; simp only [Function.comp_apply, evalHOLagrangian_apply]; congr 1
    refine Prod.ext (by simp [jetLagrangianEval_apply, p₀, δv])
      (Prod.ext ?_ (by ext ν; simp [jetLagrangianEval_apply, p₀, δv]))
    ext I
    simp only [jetLagrangianEval_apply]
    change (jetProlong r (ρ.1 + s • ξ.1, ρ.2 + s • ξ.2) x).2.1 I =
      (jetProlong r ρ x).2.1 I + s • multiPartial I.1 ξ.1 x
    rw [jetProlong_u, jetProlong_u]
    exact multiPartial_add_smul_apply_of_isOpen hD hρ1 hξ1 I.1 s hx
  have hlin : HasDerivAt (fun s : ℝ ↦ jetLagrangianEval p₀ + s • δv) δv 0 := by
    simpa [one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const δv).const_add (jetLagrangianEval p₀)
  have hdL : Differentiable ℝ L := hL.differentiable (by simp)
  have hL' : HasFDerivAt L (fderiv ℝ L (jetLagrangianEval p₀))
      (jetLagrangianEval p₀ + (0 : ℝ) • δv) := by simp [(hdL _).hasFDerivAt]
  have hsplit : δv =
      (∑ I : JetMultiIndex m r, jetUIn I (multiPartial I.1 ξ.1 x)) +
        ∑ ν : Fin m, ξ.2 x ν • ((0, 0, Pi.single ν 1) :
          (Fin m → ℝ) × (JetMultiIndex m r → U) × (Fin m → ℝ)) := by
    refine Prod.ext (by simp [δv, jetUIn_apply, Prod.fst_sum])
      (Prod.ext ?_ (by ext τ; simp [δv, jetUIn_apply, Prod.snd_sum, Pi.single_apply]))
    ext J
    simp only [δv, jetUIn_apply, Prod.snd_add, Prod.fst_add, Prod.fst_sum, Prod.snd_sum,
      Prod.smul_snd, Prod.smul_fst, Finset.sum_apply, Pi.add_apply, Pi.single_apply, Pi.zero_apply,
      smul_zero, Finset.sum_const_zero, add_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hδv_decomp : fderiv ℝ L (jetLagrangianEval p₀) δv =
      (∑ I : JetMultiIndex m r, partialUHO L p₀ I (multiPartial I.1 ξ.1 x)) +
        ∑ ν : Fin m, partialZHO L p₀ ν * ξ.2 x ν := by
    rw [hsplit, map_add, map_sum, map_sum]; congr 1
    · refine Finset.sum_congr rfl fun I _ ↦ ?_
      rw [partialUHO_eq_fderiv (hdL _), ContinuousLinearMap.comp_apply]
    · refine Finset.sum_congr rfl fun ν _ ↦ ?_
      rw [map_smul, smul_eq_mul, partialZHO_eq_fderiv (hdL _), mul_comm]
  rw [hcurve, ← hδv_decomp]; exact hL'.comp_hasDerivAt 0 hlin

/-- Pointwise coordinate formula for the first variation `lieDerivLagrangianHO` on open `D`. -/
theorem lieDerivLagrangianHO_eq {m r : ℕ} {U : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] {D : Set (Fin m → ℝ)} (hD : IsOpen D)
    {L : HigherOrderLagrangian m U r} (hL : ContDiff ℝ ∞ L)
    {ρ ξ : FieldSection m U} (hρ1 : ContDiffOn ℝ ∞ ρ.1 D) (_hρ2 : ContDiffOn ℝ ∞ ρ.2 D)
    (hξ1 : ContDiff ℝ ∞ ξ.1) (_hξ2 : ContDiff ℝ ∞ ξ.2) {x : Fin m → ℝ} (hx : x ∈ D) :
    lieDerivLagrangianHO L ρ ξ x =
      (∑ I : JetMultiIndex m r, partialUHO L (jetProlong r ρ x) I (multiPartial I.1 ξ.1 x)) +
        ∑ ν : Fin m, partialZHO L (jetProlong r ρ x) ν * ξ.2 x ν := by
  rw [lieDerivLagrangianHO_apply]; exact (hasDerivAt_evalHOLagrangian_curve hD hL hρ1 hξ1 hx).deriv

private lemma hasDerivAt_constraintPhiHO_curve {m r : ℕ} {U : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] (hr : 1 ≤ r) {D : Set (Fin m → ℝ)} (hD : IsOpen D)
    {L : HigherOrderLagrangian m U r} (hL : ContDiff ℝ ∞ L)
    {ρ ξ : FieldSection m U} (hρ1 : ContDiffOn ℝ ∞ ρ.1 D) (hρ2 : ContDiffOn ℝ ∞ ρ.2 D)
    (hξ1 : ContDiff ℝ ∞ ξ.1) (hξ2 : ContDiff ℝ ∞ ξ.2) {x : Fin m → ℝ} (hx : x ∈ D) :
    HasDerivAt (fun s : ℝ ↦ constraintPhiHO hr L (jetProlong r (ρ.1 + s • ξ.1, ρ.2 + s • ξ.2) x))
      (actionDiv ξ.2 x - lieDerivLagrangianHO L ρ ξ x) 0 := by
  have hdiv_curve (s : ℝ) : (∑ μ : Fin m, (jetProlong r (ρ.1 + s • ξ.1, ρ.2 + s • ξ.2) x).2.2 μ
      (JetMultiIndex.single hr μ)) = actionDiv ρ.2 x + s * actionDiv ξ.2 x := by
    rw [actionDiv_apply, actionDiv_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    have hρ2_μ : ContDiffOn ℝ ∞ (fun y ↦ ρ.2 y μ) D :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) μ).contDiff.comp_contDiffOn hρ2
    have hξ2_μ : ContDiff ℝ ∞ (fun y ↦ ξ.2 y μ) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) μ).contDiff.comp hξ2
    rw [jetProlong_z, JetMultiIndex.single_val]
    change multiPartial (Pi.single μ 1) ((fun y ↦ ρ.2 y μ) + s • fun y ↦ ξ.2 y μ) x = _
    rw [multiPartial_add_smul_apply_of_isOpen hD hρ2_μ hξ2_μ (Pi.single μ 1) s hx,
      multiPartial_single, multiPartial_single, smul_eq_mul]
  have hd_div : HasDerivAt (fun s : ℝ ↦ actionDiv ρ.2 x + s * actionDiv ξ.2 x)
      (actionDiv ξ.2 x) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (actionDiv ξ.2 x)).const_add (actionDiv ρ.2 x)
  have hd_eval : HasDerivAt
      (fun s : ℝ ↦ evalHOLagrangian L (jetProlong r (ρ.1 + s • ξ.1, ρ.2 + s • ξ.2) x))
      (lieDerivLagrangianHO L ρ ξ x) 0 := by
    rw [lieDerivLagrangianHO_eq hD hL hρ1 hρ2 hξ1 hξ2 hx]
    exact hasDerivAt_evalHOLagrangian_curve hD hL hρ1 hξ1 hx
  rw [show (fun s : ℝ ↦ constraintPhiHO hr L (jetProlong r (ρ.1 + s • ξ.1, ρ.2 + s • ξ.2) x)) =
      (fun s : ℝ ↦ actionDiv ρ.2 x + s * actionDiv ξ.2 x) -
        fun s : ℝ ↦ evalHOLagrangian L (jetProlong r (ρ.1 + s • ξ.1, ρ.2 + s • ξ.2) x) by
    ext s; simp only [Pi.sub_apply, constraintPhiHO_apply, hdiv_curve s]]
  exact hd_div.sub hd_eval

private lemma lieDerivAugmentedHO_eq {m r : ℕ} {U : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] (hr : 1 ≤ r) {D : Set (Fin m → ℝ)} (hD : IsOpen D)
    {L : HigherOrderLagrangian m U r} (hL : ContDiff ℝ ∞ L)
    (lam : (Fin m → ℝ) → ℝ) {ρ ξ : FieldSection m U}
    (hρ1 : ContDiffOn ℝ ∞ ρ.1 D) (hρ2 : ContDiffOn ℝ ∞ ρ.2 D)
    (hξ1 : ContDiff ℝ ∞ ξ.1) (hξ2 : ContDiff ℝ ∞ ξ.2) {x : Fin m → ℝ} (hx : x ∈ D) :
    lieDerivAugmentedHO hr L lam ρ ξ x =
      (1 - lam x) * lieDerivLagrangianHO L ρ ξ x + lam x * actionDiv ξ.2 x := by
  have hd_eval : HasDerivAt
      (fun s : ℝ ↦ evalHOLagrangian L (jetProlong r (ρ.1 + s • ξ.1, ρ.2 + s • ξ.2) x))
      (lieDerivLagrangianHO L ρ ξ x) 0 := by
    rw [lieDerivLagrangianHO_eq hD hL hρ1 hρ2 hξ1 hξ2 hx]
    exact hasDerivAt_evalHOLagrangian_curve hD hL hρ1 hξ1 hx
  have hd_phi := hasDerivAt_constraintPhiHO_curve hr hD hL hρ1 hρ2 hξ1 hξ2 hx
  rw [lieDerivAugmentedHO_apply, show (fun s : ℝ ↦ augmentedLagrangianHO hr L lam
        (jetProlong r (ρ.1 + s • ξ.1, ρ.2 + s • ξ.2) x)) =
      (fun s : ℝ ↦ evalHOLagrangian L (jetProlong r (ρ.1 + s • ξ.1, ρ.2 + s • ξ.2) x)) +
        fun s : ℝ ↦ lam x * constraintPhiHO hr L (jetProlong r (ρ.1 + s • ξ.1, ρ.2 + s • ξ.2) x)
      by ext s; simp only [Pi.add_apply, augmentedLagrangianHO_apply, jetProlong_fst],
    (hd_eval.add (hd_phi.const_mul (lam x))).deriv]; ring

private lemma setIntegral_actionDiv_eq_zero_ho {m : ℕ} {U : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {D : Set (Fin m → ℝ)} {ξ : FieldSection m U} (hξ : IsInteriorFieldVariation D ξ) :
    ∫ x in D, actionDiv ξ.2 x = 0 := by
  rcases isInteriorFieldVariation_iff D ξ |>.mp hξ with ⟨_, _, _, hξ2, hξ2c, hξ2D⟩
  have hμ_int (μ : Fin m) : IntegrableOn (fun x ↦ dirDeriv μ (fun y ↦ ξ.2 y μ) x) D ∧
      ∫ x in D, dirDeriv μ (fun y ↦ ξ.2 y μ) x = 0 := by
    let ημ : (Fin m → ℝ) → ℝ := fun y ↦ ξ.2 y μ
    have hη_cd : ContDiff ℝ ∞ ημ :=
      (ContinuousLinearMap.contDiff
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) μ)).comp hξ2
    rcases hasCompactSupport_of_zero_imp (f := ημ) hξ2c (fun _ h0 ↦ by simp [ημ, h0]) with
      ⟨hη_cpt, hts⟩
    have hcompl : ∀ x ∉ D, dirDeriv μ ημ x = 0 := fun x hxD ↦
      dirDeriv_eq_zero_of_notMem_tsupport μ fun hx_in ↦ hxD ((hts.trans hξ2D) hx_in)
    refine ⟨?_, ?_⟩
    · rw [dirDeriv_def]
      exact (TauCeti.integrable_fderiv_apply_of_hasCompactSupport (μ := volume)
        (hη_cd.of_le (by simp)) hη_cpt (Pi.single μ 1)).integrableOn
    · rw [setIntegral_eq_integral_of_forall_compl_eq_zero hcompl, dirDeriv_def]
      exact TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport (μ := volume)
        (hη_cd.of_le (by simp)) hη_cpt (Pi.single μ 1)
  rw [show actionDiv ξ.2 = fun x ↦ ∑ μ : Fin m, dirDeriv μ (fun y ↦ ξ.2 y μ) x from
      funext fun x ↦ actionDiv_apply ξ.2 x,
    MeasureTheory.integral_finsetSum _ fun μ _ ↦ (hμ_int μ).1]
  exact Finset.sum_eq_zero fun μ _ ↦ (hμ_int μ).2

/-- Every constrained smooth section satisfies the literal unguarded Definition 4.2
(`IsUnguardedHigherOrderVakonomicField`) on open `D`. -/
theorem isUnguardedHigherOrderVakonomicField_of_constrained {m r : ℕ} {U : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] (hr : 1 ≤ r) {D : Set (Fin m → ℝ)} (hD : IsOpen D)
    {L : HigherOrderLagrangian m U r} (hL : ContDiff ℝ ∞ L)
    {ρ : FieldSection m U} (hρ : ConstrainedFieldSectionsHO hr D L ρ) :
    IsUnguardedHigherOrderVakonomicField hr D L ρ := by
  rcases constrainedFieldSectionsHO_iff hr D L ρ |>.mp hρ with ⟨hρ1, hρ2, _⟩
  rw [isUnguardedHigherOrderVakonomicField_iff]; intro ξ hξ hphi
  have hξ_iff := isInteriorFieldVariation_iff D ξ |>.mp hξ
  have heq : ∫ x in D, lieDerivLagrangianHO L ρ ξ x = ∫ x in D, actionDiv ξ.2 x := by
    refine setIntegral_congr_fun hD.measurableSet fun x hx ↦ ?_
    have hd := (hasDerivAt_constraintPhiHO_curve hr hD hL hρ1 hρ2 hξ_iff.1
      hξ_iff.2.2.2.1 hx).deriv
    rw [hphi x hx] at hd; linarith
  rw [heq, setIntegral_actionDiv_eq_zero_ho hξ]

/-- The abnormal constant multiplier `λ ≡ 1` makes the augmented higher-order action stationary
for every smooth section on open `D`. -/
theorem isMultiplierStationaryHO_const_one {m r : ℕ} {U : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] (hr : 1 ≤ r) {D : Set (Fin m → ℝ)} (hD : IsOpen D)
    {L : HigherOrderLagrangian m U r} (hL : ContDiff ℝ ∞ L)
    {ρ : FieldSection m U} (hρ : ConstrainedFieldSectionsHO hr D L ρ) :
    IsMultiplierStationaryHO hr D L ρ (fun _ ↦ 1) := by
  rcases constrainedFieldSectionsHO_iff hr D L ρ |>.mp hρ with ⟨hρ1, hρ2, _⟩
  rw [isMultiplierStationaryHO_iff]; intro ξ hξ
  have hξ_iff := isInteriorFieldVariation_iff D ξ |>.mp hξ
  have heq : ∫ x in D, lieDerivAugmentedHO hr L (fun _ ↦ 1) ρ ξ x =
      ∫ x in D, actionDiv ξ.2 x := by
    refine setIntegral_congr_fun hD.measurableSet fun x hx ↦ ?_
    rw [lieDerivAugmentedHO_eq hr hD hL (fun _ ↦ 1) hρ1 hρ2 hξ_iff.1 hξ_iff.2.2.2.1 hx]; ring
  rw [heq, setIntegral_actionDiv_eq_zero_ho hξ]

/-- Unguarded Corollary 4.3 (`main.tex:919-925` without normal-multiplier guard): both sides hold
for every `ρ ∈ Ω` (witnessed by the abnormal multiplier `λ ≡ 1`). -/
theorem isUnguardedHigherOrderVakonomicField_iff_exists_multiplier {m r : ℕ} {U : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] (hr : 1 ≤ r) {D : Set (Fin m → ℝ)} (hD : IsOpen D)
    {L : HigherOrderLagrangian m U r} (hL : ContDiff ℝ ∞ L)
    {ρ : FieldSection m U} (hρ : ConstrainedFieldSectionsHO hr D L ρ) :
    IsUnguardedHigherOrderVakonomicField hr D L ρ ↔
      ∃ lam : (Fin m → ℝ) → ℝ, ContDiffOn ℝ ∞ lam D ∧ IsMultiplierStationaryHO hr D L ρ lam :=
  ⟨fun _ ↦ ⟨fun _ ↦ 1, contDiffOn_const, isMultiplierStationaryHO_const_one hr hD hL hρ⟩,
    fun _ ↦ isUnguardedHigherOrderVakonomicField_of_constrained hr hD hL hρ⟩

private lemma integrableOn_cpt {m : ℕ} {α : Type*} [Zero α]
    {D : Set (Fin m → ℝ)} (hD : IsOpen D) {f : (Fin m → ℝ) → ℝ} (hf : ContinuousOn f D)
    {η : (Fin m → ℝ) → α} (hηc : HasCompactSupport η) (hηD : tsupport η ⊆ D)
    (hzero : ∀ x ∉ tsupport η, f x = 0) : IntegrableOn f D := by
  classical
  obtain ⟨ψ, hψ, _, hηψ, hψc, hψD⟩ := hηc.exists_contDiff_cutoff hD hηD
  let f_ext : (Fin m → ℝ) → ℝ := fun x ↦ if x ∈ D then ψ x * f x else 0
  have hf_ext_cont : Continuous f_ext := continuous_iff_continuousAt.mpr fun x ↦ by
    by_cases hxD : x ∈ D
    · have hev : f_ext =ᶠ[𝓝 x] fun y ↦ ψ y * f y := by
        filter_upwards [hD.mem_nhds hxD] with y hyD
        dsimp only [f_ext]; exact ite_eq_left_iff.mpr fun h ↦ absurd hyD h
      exact (hψ.continuous.continuousAt.mul (hf.continuousAt (hD.mem_nhds hxD))).congr hev.symm
    · have hev : f_ext =ᶠ[𝓝 x] 0 := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp fun h ↦ hxD (hψD h)] with y hy0
        dsimp only [f_ext, Pi.zero_apply] at hy0 ⊢; split_ifs <;> simp [hy0]
      exact continuousAt_const.congr hev.symm
  have hf_ext_cpt : HasCompactSupport f_ext :=
    hψc.mono fun x hx h0 ↦ hx (by dsimp only [f_ext]; split_ifs <;> simp [h0])
  refine (hf_ext_cont.integrable_of_hasCompactSupport hf_ext_cpt).integrableOn.congr_fun
    (fun x hxD ↦ ?_) hD.measurableSet
  dsimp only [f_ext]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hxD h]
  by_cases hx_in : x ∈ tsupport η
  · rw [show ψ x = 1 from interior_subset (hηψ hx_in), one_mul]
  · rw [hzero x hx_in, mul_zero]

private lemma eq_zero_on_of_setIntegral_mul_eq_zero {m : ℕ} {D : Set (Fin m → ℝ)} (hD : IsOpen D)
    {f : (Fin m → ℝ) → ℝ} (hf : ContinuousOn f D)
    (hint : ∀ g : (Fin m → ℝ) → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ D →
      ∫ x in D, g x * f x = 0) : ∀ x ∈ D, f x = 0 := by
  have hae : ∀ᵐ x ∂(volume : Measure (Fin m → ℝ)), x ∈ D → f x = 0 := by
    refine hD.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hf.locallyIntegrableOn hD.measurableSet) fun g hg hgc hgD ↦ ?_
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxD ↦ by
      simp [image_eq_zero_of_notMem_tsupport fun hx_in ↦ hxD (hgD hx_in)]]
    simpa only [smul_eq_mul] using hint g (hg.of_le (by simp)) hgc hgD
  intro x₀ hx₀; by_contra hne
  have hopen_pos : IsOpen {x : Fin m → ℝ | x ∈ D ∧ f x ≠ 0} :=
    isOpen_iff_mem_nhds.mpr fun y ⟨hyD, hyne⟩ ↦ Filter.inter_mem (hD.mem_nhds hyD)
      ((hf.continuousAt (hD.mem_nhds hyD)).eventually_ne hyne)
  have hmeas_zero : (volume : Measure (Fin m → ℝ)) {x : Fin m → ℝ | x ∈ D ∧ f x ≠ 0} = 0 := by
    rw [MeasureTheory.measure_eq_zero_iff_ae_notMem]
    filter_upwards [hae] with x hx ⟨hxD, hxne⟩; exact hxne (hx hxD)
  exact hopen_pos.measure_ne_zero volume ⟨x₀, hx₀, hne⟩ hmeas_zero

/-- **Euler–Lagrange characterization of `IsMultiplierStationaryHO`** (`main.tex:956-977`). -/
theorem isMultiplierStationaryHO_iff_eulerLagrange {m r : ℕ} {U : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] (hr : 1 ≤ r) {D : Set (Fin m → ℝ)} (hD : IsOpen D)
    {L : HigherOrderLagrangian m U r} (hL : ContDiff ℝ ∞ L)
    {ρ : FieldSection m U} (hρ : ConstrainedFieldSectionsHO hr D L ρ)
    {lam : (Fin m → ℝ) → ℝ} (hlam : ContDiffOn ℝ ∞ lam D) :
    IsMultiplierStationaryHO hr D L ρ lam ↔
      (∀ x ∈ D,
        (∑ I : JetMultiIndex m r,
          ((-1 : ℝ) ^ I.order) •
            multiPartial I.1 (fun y ↦ (1 - lam y) • partialUHO L (jetProlong r ρ y) I) x) = 0) ∧
        (∀ x ∈ D, ∀ ν : Fin m,
          (1 - lam x) * partialZHO L (jetProlong r ρ x) ν - dirDeriv ν lam x = 0) := by
  rcases constrainedFieldSectionsHO_iff hr D L ρ |>.mp hρ with ⟨hρ1, hρ2, _⟩
  have hprol : ContDiffOn ℝ ∞ (jetProlong r ρ) D := contDiffOn_jetProlong hD hρ1 hρ2
  let P_I (I : JetMultiIndex m r) (y : Fin m → ℝ) : U →L[ℝ] ℝ :=
    (1 - lam y) • partialUHO L (jetProlong r ρ y) I
  have hPI_cd (I : JetMultiIndex m r) : ContDiffOn ℝ ∞ (P_I I) D :=
    (contDiffOn_const.sub hlam).smul ((contDiff_partialUHO hL I).comp_contDiffOn hprol)
  let E_u (x : Fin m → ℝ) : U →L[ℝ] ℝ :=
    ∑ I : JetMultiIndex m r, ((-1 : ℝ) ^ I.order) • multiPartial I.1 (P_I I) x
  have hEu_cont : ContinuousOn E_u D := continuousOn_finsetSum Finset.univ fun I _ ↦
    (contDiffOn_multiPartial (hPI_cd I) hD I.1).continuousOn.const_smul ((-1 : ℝ) ^ I.order)
  let E_z (x : Fin m → ℝ) (ν : Fin m) : ℝ :=
    (1 - lam x) * partialZHO L (jetProlong r ρ x) ν - dirDeriv ν lam x
  have hdlam_cd (ν : Fin m) : ContDiffOn ℝ ∞ (dirDeriv ν lam) D :=
    contDiffOn_dirDeriv_of_isOpen hlam hD ν
  have hEz_cont (ν : Fin m) : ContinuousOn (fun x ↦ E_z x ν) D :=
    ((continuousOn_const.sub hlam.continuousOn).mul
      ((contDiff_partialZHO hL ν).comp_contDiffOn hprol).continuousOn).sub
      (hdlam_cd ν).continuousOn
  have hts_fold : ∀ (l : List (Fin m)) (η : (Fin m → ℝ) → U),
      tsupport (l.foldr dirDeriv η) ⊆ tsupport η := by
    intro l η; induction l with
    | nil => exact Subset.rfl
    | cons μ _ ih => exact (tsupport_dirDeriv_subset μ _).trans ih
  have hdecomp : ∀ ξ : FieldSection m U, IsInteriorFieldVariation D ξ →
      ∫ x in D, lieDerivAugmentedHO hr L lam ρ ξ x =
        (∫ x in D, E_u x (ξ.1 x)) + ∑ ν : Fin m, ∫ x in D, E_z x ν * ξ.2 x ν := by
    intro ξ hξ
    rcases isInteriorFieldVariation_iff D ξ |>.mp hξ with ⟨hξ1, hξ1c, hξ1D, hξ2, hξ2c, hξ2D⟩
    have hξ2_ν (ν : Fin m) : ContDiff ℝ ∞ (fun y ↦ ξ.2 y ν) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) ν).contDiff.comp hξ2
    have hpt_eq : ∫ x in D, lieDerivAugmentedHO hr L lam ρ ξ x =
        ∫ x in D, ((∑ I : JetMultiIndex m r, P_I I x (multiPartial I.1 ξ.1 x)) +
          ∑ ν : Fin m, ((1 - lam x) * partialZHO L (jetProlong r ρ x) ν * ξ.2 x ν +
            lam x * dirDeriv ν (fun y ↦ ξ.2 y ν) x)) := by
      refine setIntegral_congr_fun hD.measurableSet fun x hx ↦ ?_
      rw [lieDerivAugmentedHO_eq hr hD hL lam hρ1 hρ2 hξ1 hξ2 hx,
        lieDerivLagrangianHO_eq hD hL hρ1 hρ2 hξ1 hξ2 hx, actionDiv_apply,
        mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, add_assoc]
      simp only [P_I, smul_apply, smul_eq_mul, ← Finset.sum_add_distrib]
      exact congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun _ _ ↦ by ring)
    have hint_uI (I : JetMultiIndex m r) :
        IntegrableOn (fun x ↦ P_I I x (multiPartial I.1 ξ.1 x)) D :=
      have hts_mp : tsupport (multiPartial I.1 ξ.1) ⊆ tsupport ξ.1 := by
        rw [show multiPartial I.1 ξ.1 = (dirIndexList I.1).foldr dirDeriv ξ.1 from
          funext fun _ ↦ by rw [multiPartial_def, iteratedOp_eq_foldr]]; exact hts_fold _ _
      integrableOn_cpt hD ((hPI_cd I).continuousOn.clm_apply
        (contDiff_multiPartial hξ1 I.1).continuous.continuousOn) hξ1c hξ1D fun x hx ↦ by
        simp [image_eq_zero_of_notMem_tsupport fun h ↦ hx (hts_mp h)]
    have hint_EuI (I : JetMultiIndex m r) :
        IntegrableOn (fun x ↦ ((-1 : ℝ) ^ I.order) * (multiPartial I.1 (P_I I) x (ξ.1 x))) D :=
      integrableOn_cpt hD (continuousOn_const.mul
        ((contDiffOn_multiPartial (hPI_cd I) hD I.1).continuousOn.clm_apply
          hξ1.continuous.continuousOn)) hξ1c hξ1D fun x hx ↦ by
        simp [image_eq_zero_of_notMem_tsupport hx]
    have hint_z1 (ν : Fin m) :
        IntegrableOn (fun x ↦ (1 - lam x) * partialZHO L (jetProlong r ρ x) ν * ξ.2 x ν) D :=
      integrableOn_cpt hD (((continuousOn_const.sub hlam.continuousOn).mul
        ((contDiff_partialZHO hL ν).comp_contDiffOn hprol).continuousOn).mul
          (hξ2_ν ν).continuous.continuousOn) hξ2c hξ2D fun x hx ↦ by
        simp [image_eq_zero_of_notMem_tsupport hx]
    have hint_z2 (ν : Fin m) : IntegrableOn (fun x ↦ lam x * dirDeriv ν (fun y ↦ ξ.2 y ν) x) D :=
      let hts := (hasCompactSupport_of_zero_imp (f := fun y ↦ ξ.2 y ν) hξ2c
        fun _ h0 ↦ by simp [h0]).2
      integrableOn_cpt hD (hlam.continuousOn.mul
        (contDiff_dirDeriv (hξ2_ν ν) ν).continuous.continuousOn) hξ2c hξ2D fun x hx ↦ by
        simp only [dirDeriv_eq_zero_of_notMem_tsupport ν fun h ↦ hx (hts h), mul_zero]
    have hint_dlam (ν : Fin m) : IntegrableOn (fun x ↦ dirDeriv ν lam x * ξ.2 x ν) D :=
      integrableOn_cpt hD ((hdlam_cd ν).continuousOn.mul (hξ2_ν ν).continuous.continuousOn)
        hξ2c hξ2D fun x hx ↦ by simp [image_eq_zero_of_notMem_tsupport hx]
    have hint_z (ν : Fin m) : IntegrableOn (fun x ↦
        (1 - lam x) * partialZHO L (jetProlong r ρ x) ν * ξ.2 x ν +
          lam x * dirDeriv ν (fun y ↦ ξ.2 y ν) x) D := (hint_z1 ν).add (hint_z2 ν)
    rw [hpt_eq, integral_add (integrable_finsetSum Finset.univ fun I _ ↦ hint_uI I)
      (integrable_finsetSum Finset.univ fun ν _ ↦ hint_z ν)]
    congr 1
    · rw [MeasureTheory.integral_finsetSum _ fun I _ ↦ hint_uI I,
        show (∑ I : JetMultiIndex m r, ∫ x in D, P_I I x (multiPartial I.1 ξ.1 x)) =
          ∑ I : JetMultiIndex m r,
            ∫ x in D, ((-1 : ℝ) ^ I.order) * (multiPartial I.1 (P_I I) x (ξ.1 x)) from
          Finset.sum_congr rfl fun I _ ↦ by
            rw [setIntegral_clm_multiPartial_eq hD (hPI_cd I) hξ1 hξ1c hξ1D I,
              ← integral_const_mul],
        ← MeasureTheory.integral_finsetSum _ fun I _ ↦ hint_EuI I]
      exact setIntegral_congr_fun hD.measurableSet fun x _ ↦ by
        simp [E_u, sum_apply, smul_apply, smul_eq_mul]
    · rw [MeasureTheory.integral_finsetSum Finset.univ fun ν _ ↦ hint_z ν]
      refine Finset.sum_congr rfl fun ν _ ↦ ?_
      rw [integral_add (hint_z1 ν) (hint_z2 ν)]
      let smR : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
      let Pz : (Fin m → ℝ) → ℝ →L[ℝ] ℝ := fun x ↦ smR (lam x)
      rcases hasCompactSupport_of_zero_imp (f := fun y ↦ ξ.2 y ν) hξ2c
        (fun _ h0 ↦ by simp [h0]) with ⟨hην_cpt, hts⟩
      have hibp_z := setIntegral_clm_dirDeriv_single_eq_neg hD (smR.contDiff.comp_contDiffOn hlam)
        (hξ2_ν ν) hην_cpt (hts.trans hξ2D) ν
      have hdPz_eq : ∀ x ∈ D, dirDeriv ν Pz x (ξ.2 x ν) = dirDeriv ν lam x * ξ.2 x ν :=
        fun x hxD ↦ by
          have hfd := smR.hasFDerivAt.comp x
            (((hlam.contDiffAt (hD.mem_nhds hxD)).differentiableAt (by simp)).hasFDerivAt)
          rw [dirDeriv_apply, show Pz = smR ∘ lam from rfl, hfd.fderiv,
            ContinuousLinearMap.comp_apply, ← dirDeriv_apply]; rfl
      have h1_eq : ∫ x in D, lam x * dirDeriv ν (fun y ↦ ξ.2 y ν) x =
          -∫ x in D, dirDeriv ν lam x * ξ.2 x ν :=
        hibp_z.trans (congrArg Neg.neg (setIntegral_congr_fun hD.measurableSet hdPz_eq))
      rw [h1_eq, ← sub_eq_add_neg, ← integral_sub (hint_z1 ν) (hint_dlam ν)]
      exact setIntegral_congr_fun hD.measurableSet fun _ _ ↦ by simp only [E_z, sub_mul]
  rw [isMultiplierStationaryHO_iff]; constructor
  · intro hstat
    have hts0_u : tsupport (0 : (Fin m → ℝ) → U) ⊆ D := by simp
    have hts0_z : tsupport (0 : (Fin m → ℝ) → Fin m → ℝ) ⊆ D := by simp
    refine ⟨fun x hx ↦ ?_, fun x hx ν ↦ ?_⟩
    · ext v; rw [zero_apply]
      refine eq_zero_on_of_setIntegral_mul_eq_zero hD (hEu_cont.clm_apply continuousOn_const)
        (fun g hg hgc hgD ↦ ?_) x hx
      rcases hasCompactSupport_of_zero_imp (f := fun y ↦ g y • v) hgc
        (fun _ h0 ↦ by simp [h0]) with ⟨hgv_c, hgv_ts⟩
      let ξ : FieldSection m U := (fun y ↦ g y • v, 0)
      have hξ_var : IsInteriorFieldVariation D ξ := (isInteriorFieldVariation_iff D ξ).mpr
        ⟨hg.smul contDiff_const, hgv_c, hgv_ts.trans hgD, contDiff_const, HasCompactSupport.zero,
          hts0_z⟩
      have h0 := hstat ξ hξ_var; rw [hdecomp ξ hξ_var] at h0
      simpa [ξ, map_smul, smul_eq_mul] using h0
    · refine eq_zero_on_of_setIntegral_mul_eq_zero hD (hEz_cont ν)
        (fun g hg hgc hgD ↦ ?_) x hx
      rcases hasCompactSupport_of_zero_imp (f := fun y ↦ g y • (Pi.single ν (1 : ℝ) : Fin m → ℝ))
        hgc (fun _ h0 ↦ by simp [h0]) with ⟨hgν_c, hgν_ts⟩
      let ξ : FieldSection m U := (0, fun y ↦ g y • (Pi.single ν (1 : ℝ) : Fin m → ℝ))
      have hξ_var : IsInteriorFieldVariation D ξ := (isInteriorFieldVariation_iff D ξ).mpr
        ⟨contDiff_const, HasCompactSupport.zero, hts0_u, hg.smul contDiff_const, hgν_c,
          hgν_ts.trans hgD⟩
      have h0 := hstat ξ hξ_var; rw [hdecomp ξ hξ_var] at h0
      have h0' : (∑ τ : Fin m, ∫ y in D,
          E_z y τ * (g y • (Pi.single ν (1 : ℝ) : Fin m → ℝ)) τ) = 0 := by simpa [ξ] using h0
      rw [Finset.sum_eq_single ν] at h0'
      · rw [← h0']; exact setIntegral_congr_fun hD.measurableSet fun _ _ ↦ by simp [mul_comm]
      · intro τ _ hτν; simp [Pi.single_eq_of_ne hτν]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ ν))
  · rintro ⟨hu_zero, hz_zero⟩ ξ hξ; rw [hdecomp ξ hξ]
    have hu_int : ∫ x in D, E_u x (ξ.1 x) = 0 := setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
      dsimp only [E_u]; rw [hu_zero x hx, zero_apply]
    have hz_int (ν : Fin m) : ∫ x in D, E_z x ν * ξ.2 x ν = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
        dsimp only [E_z]; rw [hz_zero x hx ν, zero_mul]
    simp [hu_int, hz_int]

/-- Connectedness propagation for higher-order vakonomic multipliers: if `D` is open and connected
and `(1 - λ) (∂L / ∂z^ν) - ∂_ν λ = 0` on `D`, then `∃ x₀ ∈ D, λ(x₀) ≠ 1` implies
`∀ x ∈ D, λ(x) ≠ 1`. -/
theorem lam_ne_one_ho_of_isConnected {m r : ℕ} {U : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] {D : Set (Fin m → ℝ)}
    (hD : IsOpen D) (hconn : IsConnected D)
    {L : HigherOrderLagrangian m U r} (hL : ContDiff ℝ ∞ L)
    {ρ : FieldSection m U} (hρ1 : ContDiffOn ℝ ∞ ρ.1 D) (hρ2 : ContDiffOn ℝ ∞ ρ.2 D)
    {lam : (Fin m → ℝ) → ℝ} (hlam : ContDiffOn ℝ ∞ lam D)
    (hz : ∀ x ∈ D, ∀ ν : Fin m,
      (1 - lam x) * partialZHO L (jetProlong r ρ x) ν - dirDeriv ν lam x = 0)
    (hne₀ : ∃ x₀ ∈ D, lam x₀ ≠ 1) : ∀ x ∈ D, lam x ≠ 1 := by
  let S₁ : Set (Fin m → ℝ) := {x ∈ D | lam x = 1}
  let S₂ : Set (Fin m → ℝ) := {x ∈ D | lam x ≠ 1}
  let b (x : Fin m → ℝ) (ν : Fin m) : ℝ := partialZHO L (jetProlong r ρ x) ν
  have hb_cd (ν : Fin m) : ContDiffOn ℝ ∞ (fun x ↦ b x ν) D :=
    (contDiff_partialZHO hL ν).comp_contDiffOn (contDiffOn_jetProlong hD hρ1 hρ2)
  have hS₂_open : IsOpen S₂ := isOpen_iff_mem_nhds.mpr fun x ⟨hxD, hxne⟩ ↦ Filter.inter_mem
    (hD.mem_nhds hxD) ((hlam.continuousOn.continuousAt (hD.mem_nhds hxD)).eventually_ne hxne)
  have hS₁_open : IsOpen S₁ := by
    refine Metric.isOpen_iff.mpr fun x₁ ⟨hx₁D, hx₁_eq⟩ ↦ ?_
    obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.mp hD x₁ hx₁D
    refine ⟨r₀, hr₀, fun x hx_ball ↦ ⟨hball hx_ball, ?_⟩⟩
    let γ : ℝ → Fin m → ℝ := fun t ↦ x₁ + t • (x - x₁)
    let U_t : Set ℝ := γ ⁻¹' Metric.ball x₁ r₀
    have hγ_cd : ContDiff ℝ ∞ γ := contDiff_const.add (contDiff_id.smul contDiff_const)
    have hUt_open : IsOpen U_t := Metric.isOpen_ball.preimage hγ_cd.continuous
    have hUt_conv : Convex ℝ U_t := fun s hs t ht a b ha hb hab ↦ by
      change γ (a • s + b • t) ∈ Metric.ball x₁ r₀
      have hlin : γ (a • s + b • t) = a • γ s + b • γ t := by
        dsimp [γ]; rw [smul_add, smul_add, smul_smul, smul_smul, add_add_add_comm, ← add_smul,
          hab, one_smul, ← add_smul]
      rw [hlin]; exact (convex_ball (E := Fin m → ℝ) x₁ r₀)
        (Metric.mem_ball.mp hs) (Metric.mem_ball.mp ht) ha hb hab
    have h0_mem : (0 : ℝ) ∈ U_t := by simpa [U_t, γ] using Metric.mem_ball_self (x := x₁) hr₀
    have h1_mem : (1 : ℝ) ∈ U_t := by simpa [U_t, γ] using hx_ball
    let c (t : ℝ) : ℝ := -∑ ν : Fin m, (x - x₁) ν * b (γ t) ν
    have hc_cont : ContinuousOn c U_t := (continuousOn_finsetSum Finset.univ fun ν _ ↦
      continuousOn_const.mul ((hb_cd ν).continuousOn.comp hγ_cd.continuous.continuousOn
        (fun _ ht ↦ hball ht))).neg
    let φ (t : ℝ) : ℝ := 1 - lam (γ t)
    let C (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, c s
    let Ψ (t : ℝ) : ℝ := φ t * Real.exp (-C t)
    have hΨ_deriv : ∀ t ∈ U_t, HasDerivAt Ψ 0 t := fun t ht ↦ by
      have hyD : γ t ∈ D := hball ht
      have hdC : HasDerivAt C (c t) t := intervalIntegral.integral_hasDerivAt_right
        ((hc_cont.mono (hUt_conv.ordConnected.uIcc_subset h0_mem ht)).intervalIntegrable)
        (hc_cont.stronglyMeasurableAtFilter hUt_open t ht)
        (hc_cont.continuousAt (hUt_open.mem_nhds ht))
      have hdγ : HasDerivAt γ (x - x₁) t := by
        simpa [γ, one_smul] using ((hasDerivAt_id t).smul_const (x - x₁)).const_add x₁
      have hdlam_γ := (((hlam.contDiffAt (hD.mem_nhds hyD)).differentiableAt
        (by simp)).hasFDerivAt).comp_hasDerivAt t hdγ
      have hdφ_val : -fderiv ℝ lam (γ t) (x - x₁) = φ t * c t := by
        rw [fderiv_apply_eq_sum_dirDeriv, show (∑ ν : Fin m, (x - x₁) ν • dirDeriv ν lam (γ t)) =
            ∑ ν : Fin m, (x - x₁) ν * ((1 - lam (γ t)) * b (γ t) ν) from
            Finset.sum_congr rfl fun ν _ ↦ by
              rw [smul_eq_mul, (sub_eq_zero.mp (hz (γ t) hyD ν)).symm]]
        simp only [φ, c, mul_neg, Finset.mul_sum]
        exact congrArg Neg.neg (Finset.sum_congr rfl fun _ _ ↦ by ring)
      simpa [Ψ, φ, Function.comp_apply] using
        ((hdφ_val ▸ hdlam_γ.const_sub (1 : ℝ)).mul hdC.neg.exp).congr_deriv
          (by simp [φ]; ring)
    have hΨ_fderiv : ∀ t ∈ U_t, fderivWithin ℝ Ψ U_t t = 0 := fun t ht ↦ by
      rw [fderivWithin_eq_fderiv (hUt_open.uniqueDiffWithinAt ht)
        (hΨ_deriv t ht).differentiableAt]
      ext; rw [(hΨ_deriv t ht).hasFDerivAt.fderiv]; simp
    have hΨ_eq := hUt_conv.is_const_of_fderivWithin_eq_zero
      (fun t ht ↦ (hΨ_deriv t ht).differentiableAt.differentiableWithinAt)
      hΨ_fderiv h1_mem h0_mem
    rw [show Ψ 0 = 0 by simp [Ψ, φ, γ, hx₁_eq]] at hΨ_eq
    rcases mul_eq_zero.mp hΨ_eq with hφ1 | hexp
    · linarith [show 1 - lam x = 0 by simpa [φ, γ] using hφ1]
    · exact False.elim (Real.exp_ne_zero _ hexp)
  rcases hne₀ with ⟨x₀, hx₀D, hx₀ne⟩
  exact fun x hxD ↦ (hconn.isPreconnected.subset_left_of_subset_union hS₂_open hS₁_open
    (Set.disjoint_left.mpr fun _ h₂ h₁ ↦ h₂.2 h₁.2)
    (fun x hxD ↦ if h : lam x = 1 then Or.inr ⟨hxD, h⟩ else Or.inl ⟨hxD, h⟩)
    ⟨x₀, hx₀D, hx₀D, hx₀ne⟩ hxD).2

/-- **Corollary 4.3** (`main.tex:919-925`, repaired normal multiplier): on an open connected
domain `D`, `IsHigherOrderVakonomicField` is equivalent to stationarity of `𝒜_λ` for a smooth
multiplier `λ` with `λ(x) ≠ 1` everywhere on `D`. -/
theorem cor_higherOrder_vakonomic_iff_nowhere_abnormal {m r : ℕ} {U : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] (hr : 1 ≤ r)
    {D : Set (Fin m → ℝ)} (hD : IsOpen D) (hconn : IsConnected D)
    {L : HigherOrderLagrangian m U r} (hL : ContDiff ℝ ∞ L)
    {ρ : FieldSection m U} (hρ : ConstrainedFieldSectionsHO hr D L ρ) :
    IsHigherOrderVakonomicField hr D L ρ ↔
      ∃ lam : (Fin m → ℝ) → ℝ, ContDiffOn ℝ ∞ lam D ∧ (∀ x ∈ D, lam x ≠ 1) ∧
        IsMultiplierStationaryHO hr D L ρ lam := by
  rcases constrainedFieldSectionsHO_iff hr D L ρ |>.mp hρ with ⟨hρ1, hρ2, _⟩
  rw [isHigherOrderVakonomicField_iff]; constructor
  · rintro ⟨lam, hlam, hne₀, hstat⟩
    have hel := (isMultiplierStationaryHO_iff_eulerLagrange hr hD hL hρ hlam).mp hstat
    exact ⟨lam, hlam, lam_ne_one_ho_of_isConnected hD hconn hL hρ1 hρ2 hlam hel.2 hne₀, hstat⟩
  · rintro ⟨lam, hlam, hne_all, hstat⟩
    rcases hconn.nonempty with ⟨x₀, hx₀⟩; exact ⟨lam, hlam, ⟨x₀, hx₀, hne_all x₀ hx₀⟩, hstat⟩

private lemma sum_conj_partialUHO {m r : ℕ} {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {D : Set (Fin m → ℝ)} (hD : IsOpen D) {L : HigherOrderLagrangian m U r} (hL : ContDiff ℝ ∞ L)
    {ρ : FieldSection m U} (hρ1 : ContDiffOn ℝ ∞ ρ.1 D) (hρ2 : ContDiffOn ℝ ∞ ρ.2 D)
    {lam : (Fin m → ℝ) → ℝ} (hlam : ContDiffOn ℝ ∞ lam D)
    (hz : ∀ y ∈ D, ∀ ν : Fin m, (1 - lam y) * partialZHO L (jetProlong r ρ y) ν -
      dirDeriv ν lam y = 0) {x : Fin m → ℝ} (hx : x ∈ D) :
    (∑ I : JetMultiIndex m r, ((-1 : ℝ) ^ I.order) •
        multiPartial I.1 (fun y ↦ (1 - lam y) • partialUHO L (jetProlong r ρ y) I) x) =
      (1 - lam x) • ∑ I : JetMultiIndex m r, ((-1 : ℝ) ^ I.order) •
        iteratedOp (herglotzSectionOp L ρ) I.1 (fun y ↦ partialUHO L (jetProlong r ρ y) I) x := by
  have hprol := contDiffOn_jetProlong (k := r) hD hρ1 hρ2
  rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun I _ ↦ ?_
  have hmp := multiPartial_one_sub_lam_smul hD hL hρ1 hρ2 hlam hz
    ((contDiff_partialUHO hL I).comp_contDiffOn hprol) I.1 hx
  change ((-1 : ℝ) ^ I.order) • multiPartial I.1
      (fun y ↦ (1 - lam y) • partialUHO L (jetProlong r ρ y) I) x = _
  dsimp only [Function.comp_def] at hmp
  rw [hmp, smul_comm]

/-- **Theorem 4.4 (Section-Operator Form)** (`\label{thm:Herglotz_principle_fields-higher-order}`,
`main.tex:927-938`): on an open star-convex domain `D ⊆ Fin m → ℝ`, a constrained smooth section
`ρ ∈ Ω` satisfies the higher-order vakonomic Herglotz variational principle if and only if it
satisfies the higher-order Herglotz field equations
`∑_{|I| ≤ r} (-1)^{|I|} D^{ℒ,ρ}_I (∂L/∂u_I) = 0` and `HasClosedActionDependenceAlongHO D L ρ`. -/
theorem herglotz_principle_fields_higherOrder_sectionOp {m r : ℕ} {U : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] (hr : 1 ≤ r)
    {D : Set (Fin m → ℝ)} (hD : IsOpen D) {x₀ : Fin m → ℝ} (hx₀ : x₀ ∈ D)
    (hstar : StarConvex ℝ x₀ D) {L : HigherOrderLagrangian m U r} (hL : ContDiff ℝ ∞ L)
    {ρ : FieldSection m U} (hρ : ConstrainedFieldSectionsHO hr D L ρ) :
    IsHigherOrderVakonomicField hr D L ρ ↔
      (∀ x ∈ D,
        (∑ I : JetMultiIndex m r,
          ((-1 : ℝ) ^ I.order) •
            iteratedOp (herglotzSectionOp L ρ) I.1
              (fun y ↦ partialUHO L (jetProlong r ρ y) I) x) = 0) ∧
        HasClosedActionDependenceAlongHO D L ρ := by
  have hconn : IsConnected D := (hstar.isPathConnected hx₀).isConnected
  rcases constrainedFieldSectionsHO_iff hr D L ρ |>.mp hρ with ⟨hρ1, hρ2, _⟩
  have hprol : ContDiffOn ℝ ∞ (jetProlong r ρ) D := contDiffOn_jetProlong hD hρ1 hρ2
  constructor
  · intro hvak
    obtain ⟨lam, hlam, hne, hstat⟩ :=
      (cor_higherOrder_vakonomic_iff_nowhere_abnormal hr hD hconn hL hρ).mp hvak
    obtain ⟨hu_eq, hz_eq⟩ :=
      (isMultiplierStationaryHO_iff_eulerLagrange hr hD hL hρ hlam).mp hstat
    refine ⟨fun x hx ↦ ?_, ?_⟩
    · have h0 := hu_eq x hx
      rw [sum_conj_partialUHO hD hL hρ1 hρ2 hlam hz_eq hx] at h0
      exact (smul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr (hne x hx).symm)
    · rw [hasClosedActionDependenceAlongHO_iff]; intro x hx μ ν
      let b (α : Fin m) (y : Fin m → ℝ) : ℝ := partialZHO L (jetProlong r ρ y) α
      have hb_cd (α : Fin m) : ContDiffOn ℝ ∞ (b α) D :=
        (contDiff_partialZHO hL α).comp_contDiffOn hprol
      have hprod (α β : Fin m) : dirDeriv β (dirDeriv α lam) x =
          -dirDeriv β lam x * b α x + (1 - lam x) * dirDeriv β (b α) x := by
        have hev : dirDeriv α lam =ᶠ[𝓝 x] fun y ↦ (1 - lam y) * b α y := by
          filter_upwards [hD.mem_nhds hx] with y hy; exact (sub_eq_zero.mp (hz_eq y hy α)).symm
        have hmul :=
          (((hlam.contDiffAt (hD.mem_nhds hx)).differentiableAt
            (by simp)).hasFDerivAt.const_sub (1 : ℝ)).mul
          (((hb_cd α).contDiffAt (hD.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
        rw [dirDeriv_congr_nhds hev β, dirDeriv_apply]
        change fderiv ℝ ((fun y ↦ 1 - lam y) * b α) x (Pi.single β 1) = _
        rw [hmul.fderiv]
        simp only [add_apply, smul_apply, neg_apply, smul_eq_mul, ← dirDeriv_apply]; ring
      have hcomm_lam := dirDeriv_comm hD (hlam.of_le (by simp)) hx ν μ
      rw [hprod μ ν, hprod ν μ, (sub_eq_zero.mp (hz_eq x hx ν)).symm,
        (sub_eq_zero.mp (hz_eq x hx μ)).symm] at hcomm_lam
      have hdiff0 : (1 - lam x) * (dirDeriv ν (b μ) x - dirDeriv μ (b ν) x) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff0).resolve_left (sub_ne_zero.mpr (hne x hx).symm))
  · rintro ⟨hsol, hclosed⟩; rw [hasClosedActionDependenceAlongHO_iff] at hclosed
    let dx_form (μ : Fin m) : (Fin m → ℝ) [⋀^Fin 1]→L[ℝ] ℝ :=
      ContinuousAlternatingMap.ofSubsingleton ℝ (Fin m → ℝ) ℝ (0 : Fin 1)
        (ContinuousLinearMap.proj μ)
    let L_form : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) [⋀^Fin 1]→L[ℝ] ℝ :=
      ∑ μ : Fin m, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) μ).smulRight
        (dx_form μ)
    let θ (x : Fin m → ℝ) : (Fin m → ℝ) [⋀^Fin 1]→L[ℝ] ℝ :=
      L_form (fun μ ↦ partialZHO L (jetProlong r ρ x) μ)
    have hθ_cd : ContDiffOn ℝ (⊤ : ℕ∞) θ D := L_form.contDiff.comp_contDiffOn
      (contDiffOn_pi.mpr fun μ ↦ ((contDiff_partialZHO hL μ).comp_contDiffOn hprol).of_le
        (by simp))
    have hθ_closed : ∀ y ∈ D, extDeriv θ y = 0 := fun y hy ↦ by
      ext v
      have hθ_diff : DifferentiableAt ℝ θ y :=
        (hθ_cd.contDiffAt (hD.mem_nhds hy)).differentiableAt (by simp)
      rw [extDeriv_apply hθ_diff v, Fin.sum_univ_two]; change _ = (0 : ℝ)
      have hev_i (i : Fin 2) : (fun z ↦ θ z (i.removeNth v)) =
          fun z ↦ ∑ μ : Fin m, partialZHO L (jetProlong r ρ z) μ * (i.removeNth v 0 μ) := by
        ext z; simp [θ, L_form, sum_apply, dx_form]
      have hpZ_diff (μ : Fin m) :
          DifferentiableAt ℝ (fun z ↦ partialZHO L (jetProlong r ρ z) μ) y :=
        (((contDiff_partialZHO hL μ).comp_contDiffOn hprol).contDiffAt
          (hD.mem_nhds hy)).differentiableAt (by simp)
      have hfd_i (i : Fin 2) : fderiv ℝ (fun z ↦ θ z (i.removeNth v)) y (v i) =
          ∑ ν : Fin m, ∑ μ : Fin m,
            v i ν * dirDeriv ν (fun z ↦ partialZHO L (jetProlong r ρ z) μ) y *
              (i.removeNth v 0 μ) := by
        rw [hev_i i, fderiv_apply_eq_sum_dirDeriv]; refine Finset.sum_congr rfl fun ν _ ↦ ?_
        have hsum_fd := HasFDerivAt.sum fun μ (_ : μ ∈ Finset.univ) ↦
          (hpZ_diff μ).hasFDerivAt.mul_const (i.removeNth v 0 μ)
        have hfn : (fun z ↦ ∑ μ : Fin m, partialZHO L (jetProlong r ρ z) μ * i.removeNth v 0 μ) =
            ∑ μ : Fin m, fun z ↦ partialZHO L (jetProlong r ρ z) μ * i.removeNth v 0 μ :=
          funext fun z ↦ (Finset.sum_apply z Finset.univ
            (fun μ y ↦ partialZHO L (jetProlong r ρ y) μ * i.removeNth v 0 μ)).symm
        rw [dirDeriv_apply, hfn, hsum_fd.fderiv, smul_eq_mul, sum_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun μ _ ↦ by simp [smul_apply, dirDeriv_apply]; ring
      rw [hfd_i 0, hfd_i 1, show (0 : Fin 2).removeNth v 0 = v 1 from rfl,
        show (1 : Fin 2).removeNth v 0 = v 0 from rfl]
      simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, add_neg_eq_zero]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ by
        rw [hclosed y hy μ ν]; ring
    obtain ⟨α, hα_cd, _, hα_ext⟩ :=
      hstar.exists_contDiffOn_forall_extDeriv_eq hD (by simp : (1 : ℕ∞) ≤ ⊤) hθ_cd hθ_closed
    let ev0 : ((Fin m → ℝ) [⋀^Fin 0]→L[ℝ] ℝ) →L[ℝ] ℝ :=
      ContinuousAlternatingMap.apply ℝ (Fin m → ℝ) ℝ ![]
    let g (x : Fin m → ℝ) : ℝ := ev0 (α x)
    have hg_cd : ContDiffOn ℝ ∞ g D :=
      (ev0.contDiff.comp_contDiffOn hα_cd : ContDiffOn ℝ (⊤ : ℕ∞) g D)
    have hdg : ∀ x ∈ D, ∀ ν : Fin m, dirDeriv ν g x = partialZHO L (jetProlong r ρ x) ν :=
      fun x hx ν ↦ by
        have hα_diff : DifferentiableAt ℝ α x :=
          (hα_cd.contDiffAt (hD.mem_nhds hx)).differentiableAt (by simp)
        have hext := DFunLike.congr_fun (hα_ext x hx) ![(Pi.single ν (1 : ℝ) : Fin m → ℝ)]
        rw [extDeriv_apply hα_diff ![(Pi.single ν (1 : ℝ) : Fin m → ℝ)], Fin.sum_univ_one] at hext
        have hrem : (fun z ↦ α z ((0 : Fin 1).removeNth ![(Pi.single ν (1 : ℝ) : Fin m → ℝ)])) =
            g := by
          ext z; simp [g, ev0, show (0 : Fin 1).removeNth ![(Pi.single ν (1 : ℝ) : Fin m → ℝ)] =
            ![] from Subsingleton.elim _ _]
        have hθ_val : θ x ![(Pi.single ν (1 : ℝ) : Fin m → ℝ)] =
            partialZHO L (jetProlong r ρ x) ν := by
          simp [θ, L_form, sum_apply, dx_form, Pi.single_apply]
        rw [hrem, hθ_val, Fin.val_zero, pow_zero, one_smul] at hext
        simpa [dirDeriv_apply] using hext
    let lam (x : Fin m → ℝ) : ℝ := 1 - Real.exp (-g x)
    have hlam_cd : ContDiffOn ℝ ∞ lam D :=
      contDiffOn_const.sub (Real.contDiff_exp.comp_contDiffOn hg_cd.neg)
    have hz_eq : ∀ x ∈ D, ∀ ν : Fin m,
        (1 - lam x) * partialZHO L (jetProlong r ρ x) ν - dirDeriv ν lam x = 0 :=
      fun x hx ν ↦ by
        have hgx_d : DifferentiableAt ℝ g x :=
          (hg_cd.contDiffAt (hD.mem_nhds hx)).differentiableAt (by simp)
        have hd_lam := ((Real.hasDerivAt_exp (-g x)).comp_hasFDerivAt x
          hgx_d.hasFDerivAt.neg).const_sub (1 : ℝ)
        have hdlam_val : dirDeriv ν lam x = Real.exp (-g x) * dirDeriv ν g x := by
          change dirDeriv ν (fun y ↦ 1 - (Real.exp ∘ (-g)) y) x = _
          rw [dirDeriv_apply, hd_lam.fderiv]; simp [dirDeriv_apply]
        rw [hdlam_val, hdg x hx ν]; dsimp [lam]; ring
    refine (cor_higherOrder_vakonomic_iff_nowhere_abnormal hr hD hconn hL hρ).mpr
      ⟨lam, hlam_cd, fun x _ h1 ↦ Real.exp_ne_zero (-g x) (by dsimp [lam] at h1; linarith),
        (isMultiplierStationaryHO_iff_eulerLagrange hr hD hL hρ hlam_cd).mpr ⟨fun x hx ↦ ?_, hz_eq⟩⟩
    rw [sum_conj_partialUHO hD hL hρ1 hρ2 hlam_cd hz_eq hx, hsol x hx, smul_zero]

/-- Equivalence between `IsHigherOrderHerglotzFieldSolution` along `j^{2r} ρ` and the pullback
section-operator form on open `D`. -/
theorem isHigherOrderHerglotzFieldSolution_iff_sectionOp {m r : ℕ} {U : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] {D : Set (Fin m → ℝ)} (hD : IsOpen D)
    {L : HigherOrderLagrangian m U r} (hL : ContDiff ℝ ∞ L) {ρ : FieldSection m U}
    (hρ1 : ContDiffOn ℝ ∞ ρ.1 D) (hρ2 : ContDiffOn ℝ ∞ ρ.2 D) :
    IsHigherOrderHerglotzFieldSolution D L ρ ↔
      ∀ x ∈ D,
        (∑ I : JetMultiIndex m r,
          ((-1 : ℝ) ^ I.order) •
            iteratedOp (herglotzSectionOp L ρ) I.1
              (fun y ↦ partialUHO L (jetProlong r ρ y) I) x) = 0 := by
  rw [isHigherOrderHerglotzFieldSolution_iff]
  refine forall₂_congr fun x hx ↦ ?_
  have hsum :
      (∑ I : JetMultiIndex m r,
        ((-1 : ℝ) ^ I.order) •
          iteratedHerglotzOp L I (fun p ↦ partialUHO L p I) (jetMultiIndex_len_le I)
            (jetProlong (2 * r) ρ x)) =
        ∑ I : JetMultiIndex m r,
          ((-1 : ℝ) ^ I.order) •
            iteratedOp (herglotzSectionOp L ρ) I.1
              (fun y ↦ partialUHO L (jetProlong r ρ y) I) x :=
    Finset.sum_congr rfl fun I _ ↦ by
      rw [iteratedHerglotzOp_jetProlong hD hL hρ1 hρ2 I (contDiff_partialUHO hL I) hx]
  rw [hsum]

/-- **Theorem 4.4** (`\label{thm:Herglotz_principle_fields-higher-order}`, `main.tex:927-938`):
on an open star-convex domain `D ⊆ Fin m → ℝ`, a constrained smooth section `ρ ∈ Ω` satisfies the
higher-order vakonomic Herglotz variational principle if and only if it satisfies the higher-order
Herglotz field equations (`IsHigherOrderHerglotzFieldSolution D L ρ`) and has closed action
dependence along `ρ` (`HasClosedActionDependenceAlongHO D L ρ`). -/
theorem herglotz_principle_fields_higherOrder {m r : ℕ} {U : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] (hr : 1 ≤ r)
    {D : Set (Fin m → ℝ)} (hD : IsOpen D) {x₀ : Fin m → ℝ} (hx₀ : x₀ ∈ D)
    (hstar : StarConvex ℝ x₀ D) {L : HigherOrderLagrangian m U r} (hL : ContDiff ℝ ∞ L)
    {ρ : FieldSection m U} (hρ : ConstrainedFieldSectionsHO hr D L ρ) :
    IsHigherOrderVakonomicField hr D L ρ ↔
      IsHigherOrderHerglotzFieldSolution D L ρ ∧ HasClosedActionDependenceAlongHO D L ρ := by
  rcases constrainedFieldSectionsHO_iff hr D L ρ |>.mp hρ with ⟨hρ1, hρ2, _⟩
  rw [herglotz_principle_fields_higherOrder_sectionOp hr hD hx₀ hstar hL hρ,
    isHigherOrderHerglotzFieldSolution_iff_sectionOp hD hL hρ1 hρ2]

end Papers.arxiv_2211_17058
