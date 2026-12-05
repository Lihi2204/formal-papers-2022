module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ngoc Hoang Anh Mai, "A symbolic algorithm
   for exact polynomial optimization strengthened with Fritz John conditions", arXiv:2206.02643,
   https://arxiv.org/abs/2206.02643. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_02643.Defs
public import Papers.arxiv_2206_02643.OptimalityAndCritical
public import Papers.arxiv_2206_02643.SemialgebraicImage
public import TauCeti.Analysis.Analytic.Submanifold.Basic
public import TauCeti.Geometry.RealAlgebraic.CAD.Basic

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Analytic.Submanifold.Polynomial
import TauCeti.Analysis.Analytic.Submanifold.Product
import TauCeti.Analysis.Analytic.Submanifold.Transport
import TauCeti.Geometry.RealAlgebraic.CAD.Existence
import TauCeti.Geometry.RealAlgebraic.Stack.Analytic

/-!
# Analytic CAD Stratification, Finiteness of FJ/KKT Images, and Main Algorithms

Formalizes the analytic submanifold stratification of cylindrical algebraic decompositions and
semi-algebraic sets, the constancy of the objective polynomial along connected analytic strata of
the lifted optimality sets `W_1, W_2, W_3, W_4`, Lemma 5,
second-order constraint monotonicity (Remark 6), and the main optimization and critical-dimension
theorems (Theorem 1 `\label{theo:pop.app}` and Theorem 2 `\label{theo:dim.critical}`) from
Sections 2.4 and 5.1 of `arXiv:2206.02643v1` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2206_02643.exists_isCAD_signInvariant_analyticSubmanifold`:
  every finite family of real polynomials admits an adapted cylindrical algebraic decomposition
  whose cells are real analytic submanifolds.
- `Papers.arxiv_2206_02643.IsSemialgebraic.exists_finite_connected_analyticSubmanifold_cover`:
  every semi-algebraic subset of `Fin n → ℝ` is a finite union of connected real analytic
  submanifolds.
- `Papers.arxiv_2206_02643.eqOn_const_of_isConnected_isAnalyticSubmanifold`:
  a differentiable function whose coordinate pullback vanishes to first order in every analytic
  chart is constant on any connected analytic submanifold.
- `Papers.arxiv_2206_02643.image_fjSet_nonempty_finite`,
  `Papers.arxiv_2206_02643.image_fjPlusSet_nonempty_finite`,
  `Papers.arxiv_2206_02643.image_kktSet_nonempty_finite`,
  `Papers.arxiv_2206_02643.image_kktPlusSet_nonempty_finite`:
  nonemptiness and finiteness of the objective images `f(W_1), f(W_2), f(W_3), f(W_4)` (Lemma 5).
- `Papers.arxiv_2206_02643.algDimSemiOpt_polyFJ_eq_popOptimalValue`,
  `Papers.arxiv_2206_02643.algDimSemiOpt_polyFJPlus_eq_popOptimalValue`,
  `Papers.arxiv_2206_02643.algDimSemiOpt_polyKKT_eq_popOptimalValue`,
  `Papers.arxiv_2206_02643.algDimSemiOpt_polyKKTPlus_eq_popOptimalValue`,
  `Papers.arxiv_2206_02643.exists_algDimSemiOpt_eq_popOptimalValue`:
  exact computation of `f^*` via Algorithm 5 on the Fritz John and KKT systems (Theorem 1).
- `Papers.arxiv_2206_02643.algDim_polySing_eq_dim_image_criticalSet`,
  `Papers.arxiv_2206_02643.algDim_polySingPlus_eq_dim_image_posCriticalSet`,
  `Papers.arxiv_2206_02643.algDimSemi_polySing_eq_dim_image_feasible_criticalSet`,
  `Papers.arxiv_2206_02643.algDimSemi_polySingPlus_eq_dim_image_feasible_posCriticalSet`:
  exact computation of critical-value dimensions via Algorithms 2 and 4 (Theorem 2).

## Source correspondence

Corresponds to `GradientIdeals4.tex` (`arXiv:2206.02643v1`):
- Section 2.4 (`\label{lem:image.finite}`, Remark 6): connected-component stratification via
  analytic cylindrical algebraic decomposition, constancy along strata via the mean value theorem,
  all three parts of Lemma 5, and second-order monotonicity (`image_inter_zeroLocus_anti`).
- Section 5.1: Theorem 1 and Theorem 2.

## Formalization notes

None.
-/

public section

open MvPolynomial Set Filter Topology

namespace Papers.arxiv_2206_02643

/-! ### 1. Analytic Submanifold Structure of Adapted CAD Cells -/

private def rotateLastToZeroEquiv (n : ℕ) : Fin (n + 1) ≃ Fin (n + 1) where
  toFun := Fin.lastCases 0 Fin.succ
  invFun := Fin.cases (Fin.last n) Fin.castSucc
  left_inv k := by
    induction k using Fin.lastCases with
    | last => simp
    | cast i => simp
  right_inv k := by
    induction k using Fin.cases with
    | zero => simp
    | succ i => simp

private lemma rotateLastToZeroEquiv_castAdd (n : ℕ) (i : Fin n) :
    rotateLastToZeroEquiv n (Fin.castAdd 1 i) = Fin.succ i := by
  have h : Fin.castAdd 1 i = Fin.castSucc i := Fin.ext rfl
  change Fin.lastCases 0 Fin.succ (Fin.castAdd 1 i) = Fin.succ i
  rw [h]
  exact Fin.lastCases_castSucc i

private lemma isAnalyticSubmanifold_range_cylinder {n d : ℕ} {C : Set (Fin n → ℝ)}
    (hC : TauCeti.IsAnalyticSubmanifold d C) :
    TauCeti.IsAnalyticSubmanifold (d + 1) (range (TauCeti.cylinder C)) := by
  have huniv : TauCeti.IsAnalyticSubmanifold 1 (univ : Set (Fin 1 → ℝ)) :=
    isOpen_univ.isAnalyticSubmanifold univ_nonempty
  have hprod := hC.prod huniv
  have hpre := hprod.preimage_comp_equiv (rotateLastToZeroEquiv n)
  convert hpre using 1
  ext y
  rw [TauCeti.range_cylinder]
  simp [Fin.tail_def, rotateLastToZeroEquiv_castAdd]

private lemma isAnalyticSubmanifold_image_cylinder_sectorSet {n d k : ℕ} {C : Set (Fin n → ℝ)}
    (hC : TauCeti.IsAnalyticSubmanifold d C) (hC_ne : C.Nonempty)
    {θ : Fin k → C → ℝ} (hc : ∀ i, Continuous (θ i)) (hθ : ∀ x, StrictMono fun i ↦ θ i x)
    (j : Fin (k + 1)) :
    TauCeti.IsAnalyticSubmanifold (d + 1) (TauCeti.cylinder C '' TauCeti.sectorSet θ j) := by
  have _ : Nonempty C := hC_ne.to_subtype
  let e : C × ℝ ≃ₜ range (TauCeti.cylinder C) :=
    (TauCeti.isEmbedding_cylinder (S := C)).toHomeomorph
  have hpre : e ⁻¹' (Subtype.val ⁻¹' (TauCeti.cylinder C '' TauCeti.sectorSet θ j)) =
      TauCeti.sectorSet θ j := by
    ext z
    exact TauCeti.cylinder_injective.mem_set_image
  have hopen : IsOpen (Subtype.val ⁻¹' (TauCeti.cylinder C '' TauCeti.sectorSet θ j) :
      Set (range (TauCeti.cylinder C))) := by
    rw [← e.isOpen_preimage, hpre]
    exact TauCeti.isOpen_sectorSet hc j
  exact (isAnalyticSubmanifold_range_cylinder hC).of_isOpen_preimage_val
    (image_subset_range _ _) hopen ((TauCeti.sectorSet_nonempty hθ j).image _)

/-- **Existence of an analytic adapted CAD**: for any finite set `F` of real polynomials in `n`
variables, there exists a cylindrical algebraic decomposition `𝒞` of `Fin n → ℝ` such that every
`f ∈ F` is sign-invariant on every cell `E ∈ 𝒞`, and every cell `E ∈ 𝒞` is a real analytic
submanifold of some dimension `d ≤ n`. -/
theorem exists_isCAD_signInvariant_analyticSubmanifold {n : ℕ}
    (F : Finset (MvPolynomial (Fin n) ℝ)) :
    ∃ 𝒞 : Set (Set (Fin n → ℝ)),
      TauCeti.IsCAD n 𝒞 ∧
      (∀ f ∈ F, ∀ E ∈ 𝒞, TauCeti.SignInvariant (fun x ↦ eval x f) E) ∧
      (∀ E ∈ 𝒞, ∃ d : ℕ, TauCeti.IsAnalyticSubmanifold d E) := by
  induction n with
  | zero =>
    refine ⟨{univ}, .zero, fun f _ E hE ↦ ?_, fun E hE ↦ ?_⟩
    · rw [mem_singleton_iff.1 hE]
      exact subsingleton_of_subsingleton.signInvariant
    · rw [mem_singleton_iff.1 hE]
      exact ⟨0, isOpen_univ.isAnalyticSubmanifold univ_nonempty⟩
  | succ n ih =>
    classical
    let G := F.image (finSuccEquiv ℝ n)
    have hFG {f} (hf : f ∈ F) : finSuccEquiv ℝ n f ∈ G :=
      Finset.mem_image_of_mem _ hf
    obtain ⟨𝒟, h𝒟, hproj, h𝒟_sub⟩ := ih G.collinsProjection
    obtain ⟨𝒞, h𝒞, -, hprop⟩ := h𝒟.exists_succ_of_forall_exists_stack
      (fun E ↦ (∀ f ∈ F, TauCeti.SignInvariant (fun y ↦ eval y f) E) ∧
        ∃ d : ℕ, TauCeti.IsAnalyticSubmanifold d E) fun C hC ↦ by
        obtain ⟨d, hdC⟩ := h𝒟_sub C hC
        have hC_conn := h𝒟.isConnected hC
        obtain ⟨D⟩ := TauCeti.nonempty_delineation_of_signInvariant_collinsProjection
          (φ := RingHom.id ℝ) hC_conn.isPreconnected fun q hq ↦ by
            simpa only [eval₂_id] using hproj q hq C hC
        refine ⟨D.count, D.root, D.isSemialgebraicStack (h𝒟.isSemialgebraic hC),
          fun E hE ↦ ⟨fun f hf ↦ ?_, ?_⟩⟩
        · simpa only [eval₂_id] using D.signInvariant_eval₂_of_mem_stackCells (hFG hf) hE
        · rcases TauCeti.mem_stackCells.1 hE with ⟨i, rfl⟩ | ⟨j, rfl⟩
          · refine ⟨d, D.isAnalyticSubmanifold_sectionSet
              (P := fun (p : G) (x : Fin n → ℝ) ↦
                p.1.map (MvPolynomial.eval₂Hom (RingHom.id ℝ) x)) hdC (fun k j ↦ ?_) i⟩
            have heq : (fun x : Fin n → ℝ ↦
                (k.1.map (MvPolynomial.eval₂Hom (RingHom.id ℝ) x)).coeff j) =
                fun x : Fin n → ℝ ↦ (k.1.map (MvPolynomial.eval x)).coeff j := by
              ext x
              congr 2
            rw [heq]
            exact hdC.analyticOnSubmanifold_coeff_map_eval k.1 j
          · exact ⟨d + 1, isAnalyticSubmanifold_image_cylinder_sectorSet hdC hC_conn.nonempty
              D.continuous_root D.strictMono_root j⟩
    exact ⟨𝒞, h𝒞, fun f hf E hE ↦ (hprop E hE).1 f hf, fun E hE ↦ (hprop E hE).2⟩

/-- **Connected analytic submanifold stratification**: every semi-algebraic subset `S` of
`Fin n → ℝ` is a finite union of connected real analytic submanifolds. -/
theorem IsSemialgebraic.exists_finite_connected_analyticSubmanifold_cover {n : ℕ}
    {S : Set (Fin n → ℝ)} (hS : TauCeti.IsSemialgebraic S) :
    ∃ 𝒮 : Set (Set (Fin n → ℝ)),
      𝒮.Finite ∧ ⋃₀ 𝒮 = S ∧
      ∀ E ∈ 𝒮, IsConnected E ∧ ∃ d : ℕ, TauCeti.IsAnalyticSubmanifold d E := by
  classical
  obtain ⟨k, p, Φ, rfl⟩ := hS.exists_eq_setOf_sign_eval
  obtain ⟨𝒞, h𝒞, hp, hsub⟩ := exists_isCAD_signInvariant_analyticSubmanifold (Finset.univ.image p)
  have hsep : ∀ E ∈ 𝒞, E ⊆ {x | Φ fun i ↦ SignType.sign (eval x (p i))} ∨
      Disjoint E {x | Φ fun i ↦ SignType.sign (eval x (p i))} := fun E hE ↦
    TauCeti.subset_or_disjoint_setOf_sign (f := fun i x ↦ eval x (p i))
      (fun i ↦ hp _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)) E hE) Φ
  refine ⟨{E ∈ 𝒞 | E ⊆ {x | Φ fun i ↦ SignType.sign (eval x (p i))}},
    h𝒞.finite.subset (sep_subset _ _), h𝒞.sUnion_sep_subset hsep, fun E hE ↦ ?_⟩
  exact ⟨h𝒞.isConnected hE.1, hsub E hE.1⟩

/-! ### 2. Constancy of Differentiable Functions on Connected Analytic Strata -/

/-- **Mean value constancy along connected analytic submanifolds**: if `E ⊆ Fin k → ℝ` is a
connected analytic submanifold of dimension `d`, `Φ : (Fin k → ℝ) → ℝ` is differentiable, and in
every analytic chart `c` of `E` around `z₀ ∈ E` the derivative of `u ↦ Φ (c.symm (u, 0))` vanishes
near `firstCoords ℝ k d (c z₀)`, then `Φ` is constant on `E`. -/
theorem eqOn_const_of_isConnected_isAnalyticSubmanifold {k d : ℕ} {E : Set (Fin k → ℝ)}
    (hconn : IsConnected E) (hsub : TauCeti.IsAnalyticSubmanifold d E)
    {Φ : (Fin k → ℝ) → ℝ} (hΦ : Differentiable ℝ Φ)
    (hderiv : ∀ z₀ ∈ E, ∀ c : OpenPartialHomeomorph (Fin k → ℝ) (Fin k → ℝ),
      z₀ ∈ c.source → TauCeti.IsAnalyticChart d E c →
      ∀ᶠ u in 𝓝 (TauCeti.firstCoords ℝ k d (c z₀)),
        fderiv ℝ (Φ ∘ fun u' ↦ c.symm (TauCeti.firstCoords ℝ d k u')) u = 0) :
    ∃ val : ℝ, ∀ z ∈ E, Φ z = val := by
  have hloc : IsLocallyConstant (E.domRestrict Φ) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    rintro ⟨z₀, hz₀⟩
    obtain ⟨c, hzc, hc⟩ := hsub.exists_isAnalyticChart z₀ hz₀
    let u₀ : Fin d → ℝ := TauCeti.firstCoords ℝ k d (c z₀)
    let γ : (Fin d → ℝ) → (Fin k → ℝ) := fun u ↦ c.symm (TauCeti.firstCoords ℝ d k u)
    have hγ_diff : ∀ᶠ u in 𝓝 u₀, DifferentiableAt ℝ γ u :=
      (hc.analyticAt_symm_firstCoords hzc hz₀).eventually_analyticAt.mono fun _ hu ↦
        hu.differentiableAt
    have hall : ∀ᶠ u in 𝓝 u₀,
        γ u ∈ c.source ∩ E ∧ DifferentiableAt ℝ (Φ ∘ γ) u ∧ fderiv ℝ (Φ ∘ γ) u = 0 := by
      filter_upwards [hc.eventually_symm_firstCoords_mem hzc hz₀, hγ_diff,
        hderiv z₀ hz₀ c hzc hc] with u huE hud huf
      exact ⟨huE, (hΦ (γ u)).comp u hud, huf⟩
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hall
    have hball_const : ∀ u ∈ Metric.ball u₀ r, Φ (γ u) = Φ z₀ := by
      intro u hu
      have heq := Metric.isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball u₀ r).isPreconnected
        (fun w hw ↦ (hball w hw).2.1.differentiableWithinAt)
        (fun w hw ↦ (hball w hw).2.2) hu (Metric.mem_ball_self hr)
      have hγu₀ : γ u₀ = z₀ := hc.symm_firstCoords_firstCoords_apply hzc hz₀
      simpa only [Function.comp_apply, hγu₀] using heq
    let τ : (Fin k → ℝ) → (Fin d → ℝ) := fun z ↦ TauCeti.firstCoords ℝ k d (c z)
    have hτ_cont : ContinuousAt τ z₀ :=
      (TauCeti.firstCoords ℝ k d).continuous.continuousAt.comp
        (c.continuousOn.continuousAt (c.open_source.mem_nhds hzc))
    have hU : c.source ∩ τ ⁻¹' Metric.ball u₀ r ∈ 𝓝 z₀ :=
      Filter.inter_mem (c.open_source.mem_nhds hzc)
        (hτ_cont.preimage_mem_nhds (Metric.ball_mem_nhds u₀ hr))
    rw [nhds_subtype_eq_comap]
    filter_upwards [Filter.preimage_mem_comap hU] with z ⟨hzc', hzτ⟩
    have hγτ : γ (τ z) = z := hc.symm_firstCoords_firstCoords_apply hzc' z.2
    calc E.domRestrict Φ z = Φ (γ (τ z)) := by simp [hγτ]
      _ = Φ z₀ := hball_const (τ z) hzτ
  have : PreconnectedSpace E := isPreconnected_iff_preconnectedSpace.1 hconn.isPreconnected
  obtain ⟨z₀, hz₀⟩ := hconn.nonempty
  refine ⟨Φ z₀, fun z hz ↦ ?_⟩
  exact hloc.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ (⟨z, hz⟩ : E))
    (mem_univ (⟨z₀, hz₀⟩ : E))

private noncomputable def projSumInlCLM (n r : ℕ) :
    (Fin (n + r) → ℝ) →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun i : Fin n ↦
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + r) ↦ ℝ)
      (finSumFinEquiv (Sum.inl i))

private lemma projSumInlCLM_apply {n r : ℕ} (w : Fin (n + r) → ℝ) :
    projSumInlCLM n r w = (w ∘ finSumFinEquiv) ∘ Sum.inl :=
  rfl

private lemma differentiable_eval_comp_finSum {n r : ℕ} (p : MvPolynomial (Fin n) ℝ) :
    Differentiable ℝ (fun w : Fin (n + r) → ℝ ↦ eval ((w ∘ finSumFinEquiv) ∘ Sum.inl) p) := by
  intro w
  exact (hasFDerivAt_eval p (projSumInlCLM n r w)).differentiableAt.comp w
    (projSumInlCLM n r).differentiableAt

private lemma fderiv_eval_comp_finSum_apply {n r d : ℕ} (p : MvPolynomial (Fin n) ℝ)
    {γ : (Fin d → ℝ) → (Fin (n + r) → ℝ)} {u : Fin d → ℝ} (hγ : DifferentiableAt ℝ γ u)
    (v : Fin d → ℝ) :
    fderiv ℝ ((fun w : Fin (n + r) → ℝ ↦ eval ((w ∘ finSumFinEquiv) ∘ Sum.inl) p) ∘ γ) u v =
      ∑ i : Fin n, polyGrad p ((γ u ∘ finSumFinEquiv) ∘ Sum.inl) i *
        fderiv ℝ (fun u' ↦ projSumInlCLM n r (γ u')) u v i := by
  let ψ : (Fin d → ℝ) → (Fin n → ℝ) := fun u' ↦ projSumInlCLM n r (γ u')
  have hψ : DifferentiableAt ℝ ψ u := (projSumInlCLM n r).differentiableAt.comp u hγ
  have hcomp : HasFDerivAt ((fun y : Fin n → ℝ ↦ eval y p) ∘ ψ)
      ((∑ i : Fin n, polyGrad p (ψ u) i •
        (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ)).comp (fderiv ℝ ψ u)) u :=
    (hasFDerivAt_eval p (ψ u)).comp u hψ.hasFDerivAt
  have hfd := congrArg (fun T : (Fin d → ℝ) →L[ℝ] ℝ ↦ T v) hcomp.fderiv
  simpa [Function.comp_def, ψ, projSumInlCLM_apply, ContinuousLinearMap.comp_apply,
    sum_apply, smul_apply, smul_eq_mul] using hfd

private lemma sum_polyGrad_mul_fderiv_eq_zero_of_active {n m r d : ℕ}
    {g : Fin m → MvPolynomial (Fin n) ℝ} {V : Set (Fin d → ℝ)} (hV : IsOpen V)
    {γ : (Fin d → ℝ) → (Fin (n + r) → ℝ)}
    (hγ_feas : ∀ u' ∈ V, (γ u' ∘ finSumFinEquiv) ∘ Sum.inl ∈ basicSemialgebraicSet g)
    {u : Fin d → ℝ} (hu : u ∈ V) (hγu : DifferentiableAt ℝ γ u)
    {j : Fin m} (hact : eval ((γ u ∘ finSumFinEquiv) ∘ Sum.inl) (g j) = 0) (v : Fin d → ℝ) :
    ∑ i : Fin n, polyGrad (g j) ((γ u ∘ finSumFinEquiv) ∘ Sum.inl) i *
      fderiv ℝ (fun u' ↦ projSumInlCLM n r (γ u')) u v i = 0 := by
  have hmin : IsLocalMin
      ((fun w : Fin (n + r) → ℝ ↦ eval ((w ∘ finSumFinEquiv) ∘ Sum.inl) (g j)) ∘ γ) u := by
    rw [IsLocalMin]
    filter_upwards [hV.mem_nhds hu] with u' hu'
    change eval ((γ u ∘ finSumFinEquiv) ∘ Sum.inl) (g j) ≤
      eval ((γ u' ∘ finSumFinEquiv) ∘ Sum.inl) (g j)
    rw [hact]
    exact mem_basicSemialgebraicSet_iff.1 (hγ_feas u' hu') j
  have hzero := congrArg (fun T : (Fin d → ℝ) →L[ℝ] ℝ ↦ T v) hmin.fderiv_eq_zero
  rwa [fderiv_eval_comp_finSum_apply (g j) hγu v] at hzero

private lemma sum_weighted_polyGrad_mul_eq_zero {n m r d : ℕ}
    {g : Fin m → MvPolynomial (Fin n) ℝ} {V : Set (Fin d → ℝ)} (hV : IsOpen V)
    {γ : (Fin d → ℝ) → (Fin (n + r) → ℝ)}
    (hγ_feas : ∀ u' ∈ V, (γ u' ∘ finSumFinEquiv) ∘ Sum.inl ∈ basicSemialgebraicSet g)
    {u : Fin d → ℝ} (hu : u ∈ V) (hγu : DifferentiableAt ℝ γ u)
    {w : Fin m → ℝ}
    (hcomp : ∀ j : Fin m, w j * eval ((γ u ∘ finSumFinEquiv) ∘ Sum.inl) (g j) = 0)
    (v : Fin d → ℝ) :
    ∑ i : Fin n,
      (∑ j : Fin m, w j * polyGrad (g j) ((γ u ∘ finSumFinEquiv) ∘ Sum.inl) i) *
        fderiv ℝ (fun u' ↦ projSumInlCLM n r (γ u')) u v i = 0 := by
  let x : Fin n → ℝ := (γ u ∘ finSumFinEquiv) ∘ Sum.inl
  let L : Fin n → ℝ := fderiv ℝ (fun u' ↦ projSumInlCLM n r (γ u')) u v
  calc ∑ i : Fin n, (∑ j : Fin m, w j * polyGrad (g j) x i) * L i
      = ∑ j : Fin m, w j * ∑ i : Fin n, polyGrad (g j) x i * L i := by
        simp_rw [Finset.sum_mul, mul_assoc]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ by rw [Finset.mul_sum]
    _ = ∑ j : Fin m, 0 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rcases mul_eq_zero.1 (hcomp j) with hlj | hgj
        · exact mul_eq_zero.2 (Or.inl hlj)
        · rw [sum_polyGrad_mul_fderiv_eq_zero_of_active hV hγ_feas hu hγu hgj v, mul_zero]
    _ = 0 := Finset.sum_const_zero

private lemma chart_param_eventually_mem_and_diff {k d : ℕ} {E : Set (Fin k → ℝ)}
    {z₀ : Fin k → ℝ} (hz₀ : z₀ ∈ E)
    {c : OpenPartialHomeomorph (Fin k → ℝ) (Fin k → ℝ)}
    (hzc : z₀ ∈ c.source) (hc : TauCeti.IsAnalyticChart d E c) :
    ∃ V : Set (Fin d → ℝ), IsOpen V ∧ TauCeti.firstCoords ℝ k d (c z₀) ∈ V ∧
      ∀ u ∈ V, c.symm (TauCeti.firstCoords ℝ d k u) ∈ E ∧
        DifferentiableAt ℝ (fun u' ↦ c.symm (TauCeti.firstCoords ℝ d k u')) u := by
  have hall : ∀ᶠ u in 𝓝 (TauCeti.firstCoords ℝ k d (c z₀)),
      c.symm (TauCeti.firstCoords ℝ d k u) ∈ E ∧
        DifferentiableAt ℝ (fun u' ↦ c.symm (TauCeti.firstCoords ℝ d k u')) u := by
    filter_upwards [hc.eventually_symm_firstCoords_mem hzc hz₀,
      (hc.analyticAt_symm_firstCoords hzc hz₀).eventually_analyticAt] with u huE hud
    exact ⟨huE.2, hud.differentiableAt⟩
  obtain ⟨V, hV_prop, hV_open, hu₀V⟩ := eventually_nhds_iff.1 hall
  exact ⟨V, hV_open, hu₀V, hV_prop⟩

/-- Constancy of `f` on any connected analytic submanifold inside the non-singular Fritz John
locus `W_1 ∩ {λ_0 ≠ 0}`. -/
theorem eqOn_const_of_subset_fjSet_ne_zero {n m d : ℕ}
    {f : MvPolynomial (Fin n) ℝ} {g : Fin m → MvPolynomial (Fin n) ℝ}
    {E : Set (Fin (n + (m + 1)) → ℝ)} (hconn : IsConnected E)
    (hsub : TauCeti.IsAnalyticSubmanifold d E)
    (hE : ∀ w ∈ E, w ∘ finSumFinEquiv ∈ fjSet f g ∧
      (w ∘ finSumFinEquiv) (Sum.inr 0) ≠ 0) :
    ∃ val : ℝ, ∀ w ∈ E, eval ((w ∘ finSumFinEquiv) ∘ Sum.inl) f = val := by
  refine eqOn_const_of_isConnected_isAnalyticSubmanifold hconn hsub
    (differentiable_eval_comp_finSum f) fun z₀ hz₀ c hzc hc ↦ ?_
  obtain ⟨V, hV_open, hu₀V, hV_prop⟩ := chart_param_eventually_mem_and_diff hz₀ hzc hc
  filter_upwards [hV_open.mem_nhds hu₀V] with u huV
  let γ : (Fin d → ℝ) → (Fin (n + (m + 1)) → ℝ) :=
    fun u' ↦ c.symm (TauCeti.firstCoords ℝ d (n + (m + 1)) u')
  have hγuE : γ u ∈ E := (hV_prop u huV).1
  have hγu_diff : DifferentiableAt ℝ γ u := (hV_prop u huV).2
  obtain ⟨hfj, hlam0⟩ := hE (γ u) hγuE
  obtain ⟨hgrad, hcomp, -⟩ := mem_zeroLocus_polyFJ_iff.1 hfj.2
  ext v
  rw [zero_apply, fderiv_eval_comp_finSum_apply f hγu_diff v]
  let z : Fin n ⊕ Fin (m + 1) → ℝ := γ u ∘ finSumFinEquiv
  let L : Fin n → ℝ := fderiv ℝ (fun u' ↦ projSumInlCLM n (m + 1) (γ u')) u v
  have hmul0 : z (Sum.inr 0) * ∑ i : Fin n, polyGrad f (z ∘ Sum.inl) i * L i = 0 := by
    calc z (Sum.inr 0) * ∑ i : Fin n, polyGrad f (z ∘ Sum.inl) i * L i
        = ∑ i : Fin n, (z (Sum.inr 0) * polyGrad f (z ∘ Sum.inl) i) * L i := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ i : Fin n,
            (∑ j : Fin m, z (Sum.inr j.succ) * polyGrad (g j) (z ∘ Sum.inl) i) * L i := by
          refine Finset.sum_congr rfl fun i _ ↦ by rw [hgrad i]
      _ = 0 := sum_weighted_polyGrad_mul_eq_zero hV_open
          (fun u' hu' ↦ (hE _ (hV_prop u' hu').1).1.1) huV hγu_diff hcomp v
  exact (mul_eq_zero.1 hmul0).resolve_left hlam0

/-- Constancy of `f` on any connected analytic submanifold inside the non-singular squared
Fritz John locus `W_2 ∩ {λ_0 ≠ 0}`. -/
theorem eqOn_const_of_subset_fjPlusSet_ne_zero {n m d : ℕ}
    {f : MvPolynomial (Fin n) ℝ} {g : Fin m → MvPolynomial (Fin n) ℝ}
    {E : Set (Fin (n + (m + 1)) → ℝ)} (hconn : IsConnected E)
    (hsub : TauCeti.IsAnalyticSubmanifold d E)
    (hE : ∀ w ∈ E, w ∘ finSumFinEquiv ∈ fjPlusSet f g ∧
      (w ∘ finSumFinEquiv) (Sum.inr 0) ≠ 0) :
    ∃ val : ℝ, ∀ w ∈ E, eval ((w ∘ finSumFinEquiv) ∘ Sum.inl) f = val := by
  refine eqOn_const_of_isConnected_isAnalyticSubmanifold hconn hsub
    (differentiable_eval_comp_finSum f) fun z₀ hz₀ c hzc hc ↦ ?_
  obtain ⟨V, hV_open, hu₀V, hV_prop⟩ := chart_param_eventually_mem_and_diff hz₀ hzc hc
  filter_upwards [hV_open.mem_nhds hu₀V] with u huV
  let γ : (Fin d → ℝ) → (Fin (n + (m + 1)) → ℝ) :=
    fun u' ↦ c.symm (TauCeti.firstCoords ℝ d (n + (m + 1)) u')
  have hγuE : γ u ∈ E := (hV_prop u huV).1
  have hγu_diff : DifferentiableAt ℝ γ u := (hV_prop u huV).2
  obtain ⟨hfj, hlam0⟩ := hE (γ u) hγuE
  obtain ⟨hgrad, hcomp, -⟩ := mem_zeroLocus_polyFJPlus_iff.1 hfj.2
  ext v
  rw [zero_apply, fderiv_eval_comp_finSum_apply f hγu_diff v]
  let z : Fin n ⊕ Fin (m + 1) → ℝ := γ u ∘ finSumFinEquiv
  let L : Fin n → ℝ := fderiv ℝ (fun u' ↦ projSumInlCLM n (m + 1) (γ u')) u v
  have hmul0 : z (Sum.inr 0) ^ 2 * ∑ i : Fin n, polyGrad f (z ∘ Sum.inl) i * L i = 0 := by
    calc z (Sum.inr 0) ^ 2 * ∑ i : Fin n, polyGrad f (z ∘ Sum.inl) i * L i
        = ∑ i : Fin n, (z (Sum.inr 0) ^ 2 * polyGrad f (z ∘ Sum.inl) i) * L i := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ i : Fin n,
            (∑ j : Fin m, z (Sum.inr j.succ) ^ 2 * polyGrad (g j) (z ∘ Sum.inl) i) * L i := by
          refine Finset.sum_congr rfl fun i _ ↦ by rw [hgrad i]
      _ = 0 := sum_weighted_polyGrad_mul_eq_zero hV_open
          (fun u' hu' ↦ (hE _ (hV_prop u' hu').1).1.1) huV hγu_diff hcomp v
  exact (mul_eq_zero.1 hmul0).resolve_left (pow_ne_zero 2 hlam0)

/-- Constancy of `f` on any connected analytic submanifold inside the KKT locus `W_3`. -/
theorem eqOn_const_of_subset_kktSet {n m d : ℕ}
    {f : MvPolynomial (Fin n) ℝ} {g : Fin m → MvPolynomial (Fin n) ℝ}
    {E : Set (Fin (n + m) → ℝ)} (hconn : IsConnected E)
    (hsub : TauCeti.IsAnalyticSubmanifold d E)
    (hE : ∀ w ∈ E, w ∘ finSumFinEquiv ∈ kktSet f g) :
    ∃ val : ℝ, ∀ w ∈ E, eval ((w ∘ finSumFinEquiv) ∘ Sum.inl) f = val := by
  refine eqOn_const_of_isConnected_isAnalyticSubmanifold hconn hsub
    (differentiable_eval_comp_finSum f) fun z₀ hz₀ c hzc hc ↦ ?_
  obtain ⟨V, hV_open, hu₀V, hV_prop⟩ := chart_param_eventually_mem_and_diff hz₀ hzc hc
  filter_upwards [hV_open.mem_nhds hu₀V] with u huV
  let γ : (Fin d → ℝ) → (Fin (n + m) → ℝ) :=
    fun u' ↦ c.symm (TauCeti.firstCoords ℝ d (n + m) u')
  have hγuE : γ u ∈ E := (hV_prop u huV).1
  have hγu_diff : DifferentiableAt ℝ γ u := (hV_prop u huV).2
  obtain ⟨hgrad, hcomp⟩ := mem_zeroLocus_polyKKT_iff.1 (hE (γ u) hγuE).2
  ext v
  rw [zero_apply, fderiv_eval_comp_finSum_apply f hγu_diff v]
  let z : Fin n ⊕ Fin m → ℝ := γ u ∘ finSumFinEquiv
  let L : Fin n → ℝ := fderiv ℝ (fun u' ↦ projSumInlCLM n m (γ u')) u v
  calc ∑ i : Fin n, polyGrad f (z ∘ Sum.inl) i * L i
      = ∑ i : Fin n, (∑ j : Fin m, z (Sum.inr j) * polyGrad (g j) (z ∘ Sum.inl) i) * L i := by
        refine Finset.sum_congr rfl fun i _ ↦ by rw [hgrad i]
    _ = 0 := sum_weighted_polyGrad_mul_eq_zero hV_open
        (fun u' hu' ↦ (hE _ (hV_prop u' hu').1).1) huV hγu_diff hcomp v

/-- Constancy of `f` on any connected analytic submanifold inside the squared KKT locus `W_4`. -/
theorem eqOn_const_of_subset_kktPlusSet {n m d : ℕ}
    {f : MvPolynomial (Fin n) ℝ} {g : Fin m → MvPolynomial (Fin n) ℝ}
    {E : Set (Fin (n + m) → ℝ)} (hconn : IsConnected E)
    (hsub : TauCeti.IsAnalyticSubmanifold d E)
    (hE : ∀ w ∈ E, w ∘ finSumFinEquiv ∈ kktPlusSet f g) :
    ∃ val : ℝ, ∀ w ∈ E, eval ((w ∘ finSumFinEquiv) ∘ Sum.inl) f = val := by
  refine eqOn_const_of_isConnected_isAnalyticSubmanifold hconn hsub
    (differentiable_eval_comp_finSum f) fun z₀ hz₀ c hzc hc ↦ ?_
  obtain ⟨V, hV_open, hu₀V, hV_prop⟩ := chart_param_eventually_mem_and_diff hz₀ hzc hc
  filter_upwards [hV_open.mem_nhds hu₀V] with u huV
  let γ : (Fin d → ℝ) → (Fin (n + m) → ℝ) :=
    fun u' ↦ c.symm (TauCeti.firstCoords ℝ d (n + m) u')
  have hγuE : γ u ∈ E := (hV_prop u huV).1
  have hγu_diff : DifferentiableAt ℝ γ u := (hV_prop u huV).2
  obtain ⟨hgrad, hcomp⟩ := mem_zeroLocus_polyKKTPlus_iff.1 (hE (γ u) hγuE).2
  ext v
  rw [zero_apply, fderiv_eval_comp_finSum_apply f hγu_diff v]
  let z : Fin n ⊕ Fin m → ℝ := γ u ∘ finSumFinEquiv
  let L : Fin n → ℝ := fderiv ℝ (fun u' ↦ projSumInlCLM n m (γ u')) u v
  calc ∑ i : Fin n, polyGrad f (z ∘ Sum.inl) i * L i
      = ∑ i : Fin n,
          (∑ j : Fin m, z (Sum.inr j) ^ 2 * polyGrad (g j) (z ∘ Sum.inl) i) * L i := by
        refine Finset.sum_congr rfl fun i _ ↦ by rw [hgrad i]
    _ = 0 := sum_weighted_polyGrad_mul_eq_zero hV_open
        (fun u' hu' ↦ (hE _ (hV_prop u' hu').1).1) huV hγu_diff hcomp v

/-! ### 3. Lemma 5 (`lem:image.finite`): Nonemptiness and Finiteness of FJ/KKT Images -/

private lemma finite_image_of_isSemialgebraic_const_on_strata {n r : ℕ}
    {f : MvPolynomial (Fin n) ℝ} {W : Set (Fin n ⊕ Fin r → ℝ)}
    (hW : TauCeti.IsSemialgebraic W)
    (hconst : ∀ {d : ℕ} {E : Set (Fin (n + r) → ℝ)},
      IsConnected E → TauCeti.IsAnalyticSubmanifold d E →
      (∀ w ∈ E, w ∘ finSumFinEquiv ∈ W) →
      ∃ val : ℝ, ∀ w ∈ E, eval ((w ∘ finSumFinEquiv) ∘ Sum.inl) f = val) :
    ((fun z ↦ eval (z ∘ Sum.inl) f) '' W).Finite := by
  have hpre : TauCeti.IsSemialgebraic ((fun w : Fin (n + r) → ℝ ↦ w ∘ finSumFinEquiv) ⁻¹' W) :=
    (TauCeti.isSemialgebraic_preimage_comp_equiv finSumFinEquiv).2 hW
  obtain ⟨𝒮, h𝒮_fin, h𝒮_union, h𝒮_prop⟩ :=
    IsSemialgebraic.exists_finite_connected_analyticSubmanifold_cover hpre
  have himg_eq : ((fun z ↦ eval (z ∘ Sum.inl) f) '' W) =
      ⋃ E ∈ 𝒮, (fun w ↦ eval ((w ∘ finSumFinEquiv) ∘ Sum.inl) f) '' E := by
    have hW_eq : W = (fun w : Fin (n + r) → ℝ ↦ w ∘ finSumFinEquiv) '' (⋃₀ 𝒮) := by
      rw [h𝒮_union]
      ext z
      refine ⟨fun hz ↦ ⟨z ∘ finSumFinEquiv.symm, ?_, ?_⟩, ?_⟩
      · change (z ∘ finSumFinEquiv.symm) ∘ finSumFinEquiv ∈ W
        simpa [Function.comp_def] using hz
      · ext s
        simp
      · rintro ⟨w, hw, rfl⟩
        exact hw
    rw [hW_eq, ← image_comp, sUnion_eq_biUnion, image_iUnion₂]
    rfl
  rw [himg_eq]
  refine h𝒮_fin.biUnion fun E hE ↦ ?_
  obtain ⟨hconn, d, hsub⟩ := h𝒮_prop E hE
  have hEW : ∀ w ∈ E, w ∘ finSumFinEquiv ∈ W := by
    intro w hw
    have hw' : w ∈ ⋃₀ 𝒮 := ⟨E, hE, hw⟩
    rwa [h𝒮_union, mem_preimage] at hw'
  obtain ⟨val, hval⟩ := hconst hconn hsub hEW
  refine (finite_singleton val).subset ?_
  rintro _ ⟨w, hw, rfl⟩
  exact mem_singleton_iff.2 (hval w hw)

private lemma image_fjSet_inter_lam0_zero_subset {n m : ℕ}
    (f : MvPolynomial (Fin n) ℝ) (g : Fin m → MvPolynomial (Fin n) ℝ) :
    ((fun z ↦ eval (z ∘ Sum.inl) f) '' (fjSet f g ∩ {z | z (Sum.inr 0) = 0})) ⊆
      (fun x ↦ eval x f) '' (basicSemialgebraicSet g ∩ criticalSet g) := by
  rintro _ ⟨z, ⟨⟨hzS, hzFJ⟩, hz0⟩, rfl⟩
  refine ⟨z ∘ Sum.inl, ⟨hzS, ?_⟩, rfl⟩
  rw [criticalSet_eq_image_zeroLocus_polySing]
  obtain ⟨hgrad, hcomp, hnorm⟩ := mem_zeroLocus_polyFJ_iff.1 hzFJ
  refine ⟨Sum.elim (z ∘ Sum.inl) (fun j : Fin m ↦ z (Sum.inr j.succ)), ?_, rfl⟩
  rw [mem_zeroLocus_polySing_iff]
  refine ⟨fun i ↦ ?_, fun j ↦ ?_, ?_⟩
  · have hi := hgrad i
    rw [hz0, zero_mul] at hi
    simp [hi]
  · simpa using hcomp j
  · rw [Fin.sum_univ_succ, hz0] at hnorm
    simpa using hnorm

private lemma image_fjPlusSet_inter_lam0_zero_subset {n m : ℕ}
    (f : MvPolynomial (Fin n) ℝ) (g : Fin m → MvPolynomial (Fin n) ℝ) :
    ((fun z ↦ eval (z ∘ Sum.inl) f) '' (fjPlusSet f g ∩ {z | z (Sum.inr 0) = 0})) ⊆
      (fun x ↦ eval x f) '' (basicSemialgebraicSet g ∩ posCriticalSet g) := by
  rintro _ ⟨z, ⟨⟨hzS, hzFJ⟩, hz0⟩, rfl⟩
  refine ⟨z ∘ Sum.inl, ⟨hzS, ?_⟩, rfl⟩
  rw [posCriticalSet_eq_image_zeroLocus_polySingPlus]
  obtain ⟨hgrad, hcomp, hnorm⟩ := mem_zeroLocus_polyFJPlus_iff.1 hzFJ
  refine ⟨Sum.elim (z ∘ Sum.inl) (fun j : Fin m ↦ z (Sum.inr j.succ)), ?_, rfl⟩
  rw [mem_zeroLocus_polySingPlus_iff]
  refine ⟨fun i ↦ ?_, fun j ↦ ?_, ?_⟩
  · have hi := hgrad i
    rw [hz0, sq, zero_mul, zero_mul] at hi
    exact hi.symm
  · simpa using hcomp j
  · rw [Fin.sum_univ_succ, hz0] at hnorm
    simpa using hnorm

/-- **Lemma 5(1)**: if `min_{x ∈ S(g)} f(x)` has an optimal solution
and `f(S(g) ∩ C(g))` is finite, then `f(W_1) = f((S(g) × ℝ^{m+1}) ∩ V(h_FJ))` is nonempty and
finite. -/
theorem image_fjSet_nonempty_finite {n m : ℕ}
    {f : MvPolynomial (Fin n) ℝ} {g : Fin m → MvPolynomial (Fin n) ℝ}
    (hopt : ∃ xStar, IsOptimalSolution f g xStar)
    (hcrit : ((fun x ↦ eval x f) '' (basicSemialgebraicSet g ∩ criticalSet g)).Finite) :
    ((fun z ↦ eval (z ∘ Sum.inl) f) '' fjSet f g).Nonempty ∧
      ((fun z ↦ eval (z ∘ Sum.inl) f) '' fjSet f g).Finite := by
  obtain ⟨xStar, hxStar⟩ := hopt
  refine ⟨⟨eval xStar f, (isLeast_image_fjSet_of_isOptimalSolution hxStar).1⟩, ?_⟩
  have hsplit : fjSet f g =
      (fjSet f g ∩ {z | z (Sum.inr 0) = 0}) ∪ (fjSet f g ∩ {z | z (Sum.inr 0) ≠ 0}) := by
    ext z
    by_cases hz : z (Sum.inr 0) = 0 <;> simp [hz]
  rw [hsplit, image_union]
  refine Set.Finite.union (hcrit.subset (image_fjSet_inter_lam0_zero_subset f g)) ?_
  have hlam0_sem :
      TauCeti.IsSemialgebraic {z : Fin n ⊕ Fin (m + 1) → ℝ | z (Sum.inr 0) ≠ 0} := by
    simpa only [eval_varLam] using
      TauCeti.isSemialgebraic_eval_ne_zero (varLam (n := n) (0 : Fin (m + 1)))
  exact finite_image_of_isSemialgebraic_const_on_strata
    ((isSemialgebraic_fjSet f g).inter hlam0_sem)
    fun hconn hsub hE ↦ eqOn_const_of_subset_fjSet_ne_zero hconn hsub hE

/-- **Lemma 5(2)**: if `min_{x ∈ S(g)} f(x)` has an optimal solution
and `f(S(g) ∩ C^+(g))` is finite, then `f(W_2) = f((S(g) × ℝ^{m+1}) ∩ V(h_FJ^+))` is nonempty and
finite. -/
theorem image_fjPlusSet_nonempty_finite {n m : ℕ}
    {f : MvPolynomial (Fin n) ℝ} {g : Fin m → MvPolynomial (Fin n) ℝ}
    (hopt : ∃ xStar, IsOptimalSolution f g xStar)
    (hcrit : ((fun x ↦ eval x f) '' (basicSemialgebraicSet g ∩ posCriticalSet g)).Finite) :
    ((fun z ↦ eval (z ∘ Sum.inl) f) '' fjPlusSet f g).Nonempty ∧
      ((fun z ↦ eval (z ∘ Sum.inl) f) '' fjPlusSet f g).Finite := by
  obtain ⟨xStar, hxStar⟩ := hopt
  refine ⟨⟨eval xStar f, (isLeast_image_fjPlusSet_of_isOptimalSolution hxStar).1⟩, ?_⟩
  have hsplit : fjPlusSet f g =
      (fjPlusSet f g ∩ {z | z (Sum.inr 0) = 0}) ∪
        (fjPlusSet f g ∩ {z | z (Sum.inr 0) ≠ 0}) := by
    ext z
    by_cases hz : z (Sum.inr 0) = 0 <;> simp [hz]
  rw [hsplit, image_union]
  refine Set.Finite.union (hcrit.subset (image_fjPlusSet_inter_lam0_zero_subset f g)) ?_
  have hlam0_sem :
      TauCeti.IsSemialgebraic {z : Fin n ⊕ Fin (m + 1) → ℝ | z (Sum.inr 0) ≠ 0} := by
    simpa only [eval_varLam] using
      TauCeti.isSemialgebraic_eval_ne_zero (varLam (n := n) (0 : Fin (m + 1)))
  exact finite_image_of_isSemialgebraic_const_on_strata
    ((isSemialgebraic_fjPlusSet f g).inter hlam0_sem)
    fun hconn hsub hE ↦ eqOn_const_of_subset_fjPlusSet_ne_zero hconn hsub hE

/-- **Lemma 5(3), first part**: if `min_{x ∈ S(g)} f(x)` has an
optimal solution satisfying the KKT conditions, then `f(W_3) = f((S(g) × ℝ^m) ∩ V(h_KKT))` is
nonempty and finite. -/
theorem image_kktSet_nonempty_finite {n m : ℕ}
    {f : MvPolynomial (Fin n) ℝ} {g : Fin m → MvPolynomial (Fin n) ℝ}
    (hopt : ∃ xStar, IsOptimalSolution f g xStar ∧ SatisfiesKKT f g xStar) :
    ((fun z ↦ eval (z ∘ Sum.inl) f) '' kktSet f g).Nonempty ∧
      ((fun z ↦ eval (z ∘ Sum.inl) f) '' kktSet f g).Finite := by
  obtain ⟨xStar, hxStar, hkkt⟩ := hopt
  refine ⟨⟨eval xStar f, (isLeast_image_kktSet_of_isOptimalSolution hxStar hkkt).1⟩, ?_⟩
  exact finite_image_of_isSemialgebraic_const_on_strata (isSemialgebraic_kktSet f g)
    fun hconn hsub hE ↦ eqOn_const_of_subset_kktSet hconn hsub hE

/-- **Lemma 5(3), second part**: if `min_{x ∈ S(g)} f(x)` has an
optimal solution satisfying the KKT conditions, then `f(W_4) = f((S(g) × ℝ^m) ∩ V(h_KKT^+))` is
nonempty and finite. -/
theorem image_kktPlusSet_nonempty_finite {n m : ℕ}
    {f : MvPolynomial (Fin n) ℝ} {g : Fin m → MvPolynomial (Fin n) ℝ}
    (hopt : ∃ xStar, IsOptimalSolution f g xStar ∧ SatisfiesKKT f g xStar) :
    ((fun z ↦ eval (z ∘ Sum.inl) f) '' kktPlusSet f g).Nonempty ∧
      ((fun z ↦ eval (z ∘ Sum.inl) f) '' kktPlusSet f g).Finite := by
  obtain ⟨xStar, hxStar, hkkt⟩ := hopt
  refine ⟨⟨eval xStar f, (isLeast_image_kktPlusSet_of_isOptimalSolution hxStar hkkt).1⟩, ?_⟩
  exact finite_image_of_isSemialgebraic_const_on_strata (isSemialgebraic_kktPlusSet f g)
    fun hconn hsub hE ↦ eqOn_const_of_subset_kktPlusSet hconn hsub hE

/-- **Remark 6**: adding extra polynomial equality constraints `S₂ ⊇ S₁` (such as second-order
necessary conditions `h_2ndFJ ⊇ h_FJ` or `h_2ndKKT ⊇ h_KKT`) shrinks the projected image
under `f`. -/
theorem image_inter_zeroLocus_anti {n m r : ℕ} (f : MvPolynomial (Fin n) ℝ)
    (g : Fin m → MvPolynomial (Fin n) ℝ)
    {S₁ S₂ : Set (MvPolynomial (Fin n ⊕ Fin r) ℝ)} (hsub : S₁ ⊆ S₂) :
    ((fun z : Fin n ⊕ Fin r → ℝ ↦ eval (z ∘ Sum.inl) f) ''
        ({z | z ∘ Sum.inl ∈ basicSemialgebraicSet g} ∩ zeroLocus ℝ (Ideal.span S₂))) ⊆
      ((fun z : Fin n ⊕ Fin r → ℝ ↦ eval (z ∘ Sum.inl) f) ''
        ({z | z ∘ Sum.inl ∈ basicSemialgebraicSet g} ∩ zeroLocus ℝ (Ideal.span S₁))) :=
  image_mono (inter_subset_inter_right _ (zeroLocus_anti_mono (Ideal.span_mono hsub)))

/-! ### 4. Main Theorems: Exact Optimization (Theorem 1) and Critical Dimension (Theorem 2) -/

private lemma image_lifted_zeroLocus_eq {n r : ℕ}
    (f : MvPolynomial (Fin n) ℝ) (S : Set (MvPolynomial (Fin n ⊕ Fin r) ℝ)) :
    ((fun w : Fin (n + r) → ℝ ↦ eval w (rename finSumFinEquiv (liftX f))) ''
        (zeroLocus ℝ (Ideal.span (rename finSumFinEquiv '' S)) : Set (Fin (n + r) → ℝ))) =
      ((fun z : Fin n ⊕ Fin r → ℝ ↦ eval (z ∘ Sum.inl) f) ''
        (zeroLocus ℝ (Ideal.span S) : Set (Fin n ⊕ Fin r → ℝ))) := by
  ext t
  simp only [mem_image, zeroLocus_span, eval_rename, eval_liftX]
  refine ⟨?_, ?_⟩
  · rintro ⟨w, hS, rfl⟩
    refine ⟨w ∘ finSumFinEquiv, fun p hp ↦ ?_, rfl⟩
    have hp' := hS (rename finSumFinEquiv p) ⟨p, hp, rfl⟩
    simpa [aeval_rename] using hp'
  · rintro ⟨z, hS, rfl⟩
    have hcomp : (z ∘ finSumFinEquiv.symm) ∘ finSumFinEquiv = z := by
      ext i; simp
    refine ⟨z ∘ finSumFinEquiv.symm, ?_, ?_⟩
    · rintro _ ⟨p, hp, rfl⟩
      simpa [aeval_rename, hcomp] using hS p hp
    · simp [hcomp]

private lemma image_lifted_feasible_inter_zeroLocus_eq {n m r : ℕ}
    (f : MvPolynomial (Fin n) ℝ) (g : Fin m → MvPolynomial (Fin n) ℝ)
    (S : Set (MvPolynomial (Fin n ⊕ Fin r) ℝ)) :
    ((fun w : Fin (n + r) → ℝ ↦ eval w (rename finSumFinEquiv (liftX f))) ''
        (basicSemialgebraicSet (fun j ↦ rename finSumFinEquiv (liftX (g j))) ∩
          zeroLocus ℝ (Ideal.span (rename finSumFinEquiv '' S)))) =
      ((fun z : Fin n ⊕ Fin r → ℝ ↦ eval (z ∘ Sum.inl) f) ''
        ({z | z ∘ Sum.inl ∈ basicSemialgebraicSet g} ∩ zeroLocus ℝ (Ideal.span S))) := by
  ext t
  simp only [mem_image, mem_inter_iff, mem_basicSemialgebraicSet_iff, zeroLocus_span,
    mem_ofPred_eq, eval_rename, eval_liftX]
  refine ⟨?_, ?_⟩
  · rintro ⟨w, ⟨hg, hS⟩, rfl⟩
    refine ⟨w ∘ finSumFinEquiv, ⟨fun j ↦ ?_, fun p hp ↦ ?_⟩, rfl⟩
    · simpa [Function.comp_def] using hg j
    · have hp' := hS (rename finSumFinEquiv p) ⟨p, hp, rfl⟩
      simpa [aeval_rename] using hp'
  · rintro ⟨z, ⟨hg, hS⟩, rfl⟩
    have hcomp : (z ∘ finSumFinEquiv.symm) ∘ finSumFinEquiv = z := by
      ext i; simp
    refine ⟨z ∘ finSumFinEquiv.symm, ⟨fun j ↦ ?_, ?_⟩, ?_⟩
    · simpa [hcomp] using hg j
    · rintro _ ⟨p, hp, rfl⟩
      simpa [aeval_rename, hcomp] using hS p hp
    · simp [hcomp]

private lemma sInf_coe_ereal_eq_of_isLeast {T : Set ℝ} {v : ℝ} (hv : IsLeast T v) :
    sInf ((fun y : ℝ ↦ (y : EReal)) '' T) = (v : EReal) := by
  refine le_antisymm ?_ ?_
  · exact sInf_le ⟨v, hv.1, rfl⟩
  · refine le_sInf ?_
    rintro _ ⟨y, hy, rfl⟩
    exact EReal.coe_le_coe_iff.2 (hv.2 hy)

/-- **Theorem 1(1)**: if `min_{x ∈ S(g)} f(x)` has an optimal solution
and `f(S(g) ∩ C(g))` is finite, then Algorithm 5 (`algDimSemiOpt`) applied to the lifted
Fritz John system `h_FJ` computes the exact optimal value `f^*`. -/
theorem algDimSemiOpt_polyFJ_eq_popOptimalValue {n m : ℕ}
    {f : MvPolynomial (Fin n) ℝ} {g : Fin m → MvPolynomial (Fin n) ℝ}
    (hopt : ∃ xStar, IsOptimalSolution f g xStar)
    (hcrit : ((fun x ↦ eval x f) '' (basicSemialgebraicSet g ∩ criticalSet g)).Finite) :
    algDimSemiOpt (rename finSumFinEquiv (liftX f))
      (fun j ↦ rename finSumFinEquiv (liftX (g j)))
      (rename finSumFinEquiv '' polyFJ f g) = popOptimalValue f g := by
  obtain ⟨xStar, hxStar⟩ := hopt
  have hfin := (image_fjSet_nonempty_finite ⟨xStar, hxStar⟩ hcrit).2
  have hfin' : ((fun w : Fin (n + (m + 1)) → ℝ ↦ eval w (rename finSumFinEquiv (liftX f))) ''
      (basicSemialgebraicSet (fun j ↦ rename finSumFinEquiv (liftX (g j))) ∩
        zeroLocus ℝ (Ideal.span (rename finSumFinEquiv '' polyFJ f g)))).Finite := by
    rwa [image_lifted_feasible_inter_zeroLocus_eq]
  rw [algDimSemiOpt_eq_sInf_of_finite _ _ _ hfin',
    ← Set.image_image (fun y : ℝ ↦ (y : EReal)) (fun x ↦ eval x _),
    image_lifted_feasible_inter_zeroLocus_eq]
  change sInf ((fun y : ℝ ↦ (y : EReal)) '' ((fun z ↦ eval (z ∘ Sum.inl) f) '' fjSet f g)) =
    popOptimalValue f g
  rw [sInf_coe_ereal_eq_of_isLeast (isLeast_image_fjSet_of_isOptimalSolution hxStar),
    hxStar.popOptimalValue_eq]

/-- **Theorem 1(2)**: if `min_{x ∈ S(g)} f(x)` has an optimal solution
and `f(S(g) ∩ C^+(g))` is finite, then Algorithm 5 (`algDimSemiOpt`) applied to the lifted
squared-multiplier Fritz John system `h_FJ^+` computes the exact optimal value `f^*`. -/
theorem algDimSemiOpt_polyFJPlus_eq_popOptimalValue {n m : ℕ}
    {f : MvPolynomial (Fin n) ℝ} {g : Fin m → MvPolynomial (Fin n) ℝ}
    (hopt : ∃ xStar, IsOptimalSolution f g xStar)
    (hcrit : ((fun x ↦ eval x f) '' (basicSemialgebraicSet g ∩ posCriticalSet g)).Finite) :
    algDimSemiOpt (rename finSumFinEquiv (liftX f))
      (fun j ↦ rename finSumFinEquiv (liftX (g j)))
      (rename finSumFinEquiv '' polyFJPlus f g) = popOptimalValue f g := by
  obtain ⟨xStar, hxStar⟩ := hopt
  have hfin := (image_fjPlusSet_nonempty_finite ⟨xStar, hxStar⟩ hcrit).2
  have hfin' : ((fun w : Fin (n + (m + 1)) → ℝ ↦ eval w (rename finSumFinEquiv (liftX f))) ''
      (basicSemialgebraicSet (fun j ↦ rename finSumFinEquiv (liftX (g j))) ∩
        zeroLocus ℝ (Ideal.span (rename finSumFinEquiv '' polyFJPlus f g)))).Finite := by
    rwa [image_lifted_feasible_inter_zeroLocus_eq]
  rw [algDimSemiOpt_eq_sInf_of_finite _ _ _ hfin',
    ← Set.image_image (fun y : ℝ ↦ (y : EReal)) (fun x ↦ eval x _),
    image_lifted_feasible_inter_zeroLocus_eq]
  change sInf ((fun y : ℝ ↦ (y : EReal)) '' ((fun z ↦ eval (z ∘ Sum.inl) f) '' fjPlusSet f g)) =
    popOptimalValue f g
  rw [sInf_coe_ereal_eq_of_isLeast (isLeast_image_fjPlusSet_of_isOptimalSolution hxStar),
    hxStar.popOptimalValue_eq]

/-- **Theorem 1(3), first part**: if `min_{x ∈ S(g)} f(x)` has an
optimal solution satisfying the KKT conditions, then Algorithm 5 (`algDimSemiOpt`) applied to the
lifted KKT system `h_KKT` computes the exact optimal value `f^*`. -/
theorem algDimSemiOpt_polyKKT_eq_popOptimalValue {n m : ℕ}
    {f : MvPolynomial (Fin n) ℝ} {g : Fin m → MvPolynomial (Fin n) ℝ}
    (hopt : ∃ xStar, IsOptimalSolution f g xStar ∧ SatisfiesKKT f g xStar) :
    algDimSemiOpt (rename finSumFinEquiv (liftX f))
      (fun j ↦ rename finSumFinEquiv (liftX (g j)))
      (rename finSumFinEquiv '' polyKKT f g) = popOptimalValue f g := by
  obtain ⟨xStar, hxStar, hkkt⟩ := hopt
  have hfin := (image_kktSet_nonempty_finite ⟨xStar, hxStar, hkkt⟩).2
  have hfin' : ((fun w : Fin (n + m) → ℝ ↦ eval w (rename finSumFinEquiv (liftX f))) ''
      (basicSemialgebraicSet (fun j ↦ rename finSumFinEquiv (liftX (g j))) ∩
        zeroLocus ℝ (Ideal.span (rename finSumFinEquiv '' polyKKT f g)))).Finite := by
    rwa [image_lifted_feasible_inter_zeroLocus_eq]
  rw [algDimSemiOpt_eq_sInf_of_finite _ _ _ hfin',
    ← Set.image_image (fun y : ℝ ↦ (y : EReal)) (fun x ↦ eval x _),
    image_lifted_feasible_inter_zeroLocus_eq]
  change sInf ((fun y : ℝ ↦ (y : EReal)) '' ((fun z ↦ eval (z ∘ Sum.inl) f) '' kktSet f g)) =
    popOptimalValue f g
  rw [sInf_coe_ereal_eq_of_isLeast (isLeast_image_kktSet_of_isOptimalSolution hxStar hkkt),
    hxStar.popOptimalValue_eq]

/-- **Theorem 1(3), second part**: if `min_{x ∈ S(g)} f(x)` has an
optimal solution satisfying the KKT conditions, then Algorithm 5 (`algDimSemiOpt`) applied to the
lifted squared-multiplier KKT system `h_KKT^+` computes the exact optimal value `f^*`. -/
theorem algDimSemiOpt_polyKKTPlus_eq_popOptimalValue {n m : ℕ}
    {f : MvPolynomial (Fin n) ℝ} {g : Fin m → MvPolynomial (Fin n) ℝ}
    (hopt : ∃ xStar, IsOptimalSolution f g xStar ∧ SatisfiesKKT f g xStar) :
    algDimSemiOpt (rename finSumFinEquiv (liftX f))
      (fun j ↦ rename finSumFinEquiv (liftX (g j)))
      (rename finSumFinEquiv '' polyKKTPlus f g) = popOptimalValue f g := by
  obtain ⟨xStar, hxStar, hkkt⟩ := hopt
  have hfin := (image_kktPlusSet_nonempty_finite ⟨xStar, hxStar, hkkt⟩).2
  have hfin' : ((fun w : Fin (n + m) → ℝ ↦ eval w (rename finSumFinEquiv (liftX f))) ''
      (basicSemialgebraicSet (fun j ↦ rename finSumFinEquiv (liftX (g j))) ∩
        zeroLocus ℝ (Ideal.span (rename finSumFinEquiv '' polyKKTPlus f g)))).Finite := by
    rwa [image_lifted_feasible_inter_zeroLocus_eq]
  rw [algDimSemiOpt_eq_sInf_of_finite _ _ _ hfin',
    ← Set.image_image (fun y : ℝ ↦ (y : EReal)) (fun x ↦ eval x _),
    image_lifted_feasible_inter_zeroLocus_eq]
  change sInf ((fun y : ℝ ↦ (y : EReal)) '' ((fun z ↦ eval (z ∘ Sum.inl) f) '' kktPlusSet f g)) =
    popOptimalValue f g
  rw [sInf_coe_ereal_eq_of_isLeast (isLeast_image_kktPlusSet_of_isOptimalSolution hxStar hkkt),
    hxStar.popOptimalValue_eq]

/-- **Theorem 1**: whenever `min_{x ∈ S(g)} f(x)` has an optimal solution
`xStar` and at least one of `f(S(g) ∩ C(g))` finite, `f(S(g) ∩ C^+(g))` finite, or KKT at `xStar`
holds, Algorithm 5 (`algDimSemiOpt`) applied to the corresponding lifted first-order polynomial
system yields `popOptimalValue f g`. -/
theorem exists_algDimSemiOpt_eq_popOptimalValue {n m : ℕ}
    {f : MvPolynomial (Fin n) ℝ} {g : Fin m → MvPolynomial (Fin n) ℝ}
    {xStar : Fin n → ℝ} (hopt : IsOptimalSolution f g xStar)
    (hcond : ((fun x ↦ eval x f) '' (basicSemialgebraicSet g ∩ criticalSet g)).Finite ∨
      ((fun x ↦ eval x f) '' (basicSemialgebraicSet g ∩ posCriticalSet g)).Finite ∨
      SatisfiesKKT f g xStar) :
    ∃ (r : ℕ) (S : Set (MvPolynomial (Fin n ⊕ Fin r) ℝ)),
      algDimSemiOpt (rename finSumFinEquiv (liftX f))
        (fun j ↦ rename finSumFinEquiv (liftX (g j)))
        (rename finSumFinEquiv '' S) = popOptimalValue f g := by
  rcases hcond with h1 | h2 | h3
  · exact ⟨m + 1, polyFJ f g, algDimSemiOpt_polyFJ_eq_popOptimalValue ⟨xStar, hopt⟩ h1⟩
  · exact ⟨m + 1, polyFJPlus f g, algDimSemiOpt_polyFJPlus_eq_popOptimalValue ⟨xStar, hopt⟩ h2⟩
  · exact ⟨m, polyKKT f g, algDimSemiOpt_polyKKT_eq_popOptimalValue ⟨xStar, hopt, h3⟩⟩

/-- **Theorem 2(1), first part**: Algorithm 2 (`algDim`) applied
to `h_sing` computes the semi-algebraic dimension of `f(C(g))`. -/
theorem algDim_polySing_eq_dim_image_criticalSet {n m : ℕ}
    (f : MvPolynomial (Fin n) ℝ) (g : Fin m → MvPolynomial (Fin n) ℝ) :
    algDim (rename finSumFinEquiv (liftX f)) (rename finSumFinEquiv '' polySing g) =
      realSetDim ((fun x ↦ eval x f) '' criticalSet g) := by
  rw [algDim_eq_dim_image, image_lifted_zeroLocus_eq, image_criticalSet_eq]

/-- **Theorem 2(1), second part**: Algorithm 2 (`algDim`) applied
to `h_sing^+` computes the semi-algebraic dimension of `f(C^+(g))`. -/
theorem algDim_polySingPlus_eq_dim_image_posCriticalSet {n m : ℕ}
    (f : MvPolynomial (Fin n) ℝ) (g : Fin m → MvPolynomial (Fin n) ℝ) :
    algDim (rename finSumFinEquiv (liftX f)) (rename finSumFinEquiv '' polySingPlus g) =
      realSetDim ((fun x ↦ eval x f) '' posCriticalSet g) := by
  rw [algDim_eq_dim_image, image_lifted_zeroLocus_eq, image_posCriticalSet_eq]

/-- **Theorem 2(2), first part**: Algorithm 4 (`algDimSemi`)
applied to `h_sing` computes the semi-algebraic dimension of `f(S(g) ∩ C(g))`. -/
theorem algDimSemi_polySing_eq_dim_image_feasible_criticalSet {n m : ℕ}
    (f : MvPolynomial (Fin n) ℝ) (g : Fin m → MvPolynomial (Fin n) ℝ) :
    algDimSemi (rename finSumFinEquiv (liftX f))
      (fun j ↦ rename finSumFinEquiv (liftX (g j)))
      (rename finSumFinEquiv '' polySing g) =
      realSetDim ((fun x ↦ eval x f) '' (basicSemialgebraicSet g ∩ criticalSet g)) := by
  rw [algDimSemi_eq_dim_image, image_lifted_feasible_inter_zeroLocus_eq,
    image_feasible_inter_criticalSet_eq]

/-- **Theorem 2(2), second part**: Algorithm 4 (`algDimSemi`)
applied to `h_sing^+` computes the semi-algebraic dimension of `f(S(g) ∩ C^+(g))`. -/
theorem algDimSemi_polySingPlus_eq_dim_image_feasible_posCriticalSet {n m : ℕ}
    (f : MvPolynomial (Fin n) ℝ) (g : Fin m → MvPolynomial (Fin n) ℝ) :
    algDimSemi (rename finSumFinEquiv (liftX f))
      (fun j ↦ rename finSumFinEquiv (liftX (g j)))
      (rename finSumFinEquiv '' polySingPlus g) =
      realSetDim ((fun x ↦ eval x f) '' (basicSemialgebraicSet g ∩ posCriticalSet g)) := by
  rw [algDimSemi_eq_dim_image, image_lifted_feasible_inter_zeroLocus_eq,
    image_feasible_inter_posCriticalSet_eq]

end Papers.arxiv_2206_02643
