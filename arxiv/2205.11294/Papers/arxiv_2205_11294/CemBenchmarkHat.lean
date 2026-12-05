module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tina Mai, Siu Wun Cheung, Jun Sur Richard
   Park, "Constraint Energy Minimizing Generalized Multiscale Finite Element Method for
   multi-continuum Richards equations", arXiv:2205.11294 (v1), https://arxiv.org/abs/2205.11294,
   DOI: https://doi.org/10.1016/j.jcp.2023.111915. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_11294.ConformingQ1
public import Papers.arxiv_2205_11294.NumericalBenchmarks

import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz

/-!
# Nonnegative Conforming $\mathcal{Q}_1$ Pyramid Function on `benchmarkFineGrid`

Constructs an explicit nonzero nonnegative conforming bilinear finite element `benchmarkFineHat`
in `bilinearQ1Submodule benchmarkFineGrid` on $\Omega = (0, 1)^2$ vanishing outside
$(0, 1/64)^2$ with peak $\phi_{\mathrm{hat}}(1/128, 1/128) = 1$, together with strict positivity of
its $L^2(\Omega)$ inner product against continuous nonnegative forcing functions positive at
`(1 / 128, 1 / 128)`, supporting the Section 4.4 counterexamples and Section 5 benchmark synthesis
in `arXiv:2205.11294v1` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2205_11294.benchmarkFineHat`: nonnegative conforming $\mathcal{Q}_1$ pyramid
  function in `RichardsSpace unitSquareDomain`.
- `Papers.arxiv_2205_11294.benchmarkFineHat_mem_bilinearQ1`: membership of `benchmarkFineHat` in
  `bilinearQ1Submodule benchmarkFineGrid`.
- `Papers.arxiv_2205_11294.benchmarkFineHat_ne_zero`: nonvanishing of `benchmarkFineHat`.
- `Papers.arxiv_2205_11294.value_benchmarkFineHat_nonneg_ae`: almost-everywhere nonnegativity on
  $(0, 1)^2$.
- `Papers.arxiv_2205_11294.inner_pos_benchmarkFineHat`: strict positivity of the $L^2((0, 1)^2)$
  inner product of `benchmarkFineHat` against continuous nonnegative functions positive at
  `(1 / 128, 1 / 128)`.

## Source correspondence

- `CEM_Multicontinuum_Richards_Eqs.tex` (`arXiv:2205.11294v1`):
  - Section 3 (, lines 600--660): conforming $\mathcal{Q}_1$ finite element space.
  - Section 5 (, lines 1750--2097): fine mesh $h = 1/128$ and positive
    forcing data.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_11294

open Bornology MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal

private lemma fin2_cases (i : Fin 2) : i = 0 ∨ i = 1 :=
  match i with | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl

private def hat128 (s : ℝ) : ℝ := max 0 (min (128 * s) (2 - 128 * s))

private lemma hat128_nonneg (s : ℝ) : 0 ≤ hat128 s := le_max_left 0 _

private lemma hat128_le_one (s : ℝ) : hat128 s ≤ 1 := by
  refine max_le zero_le_one ?_
  rcases le_or_gt (128 * s) 1 with h | h
  · exact min_le_of_left_le h
  · exact min_le_of_right_le (by linarith)

private lemma hat128_zero_of_nonpos {s : ℝ} (hs : s ≤ 0) : hat128 s = 0 :=
  max_eq_left (min_le_of_left_le (by linarith))

private lemma hat128_zero_of_ge {s : ℝ} (hs : 1 / 64 ≤ s) : hat128 s = 0 :=
  max_eq_left (min_le_of_right_le (by linarith))

private lemma hat128_peak : hat128 (1 / 128) = 1 := by
  norm_num [hat128]

private lemma lipschitzWith_hat128 : LipschitzWith 128 hat128 := by
  have h₁ : LipschitzWith 128 (fun s : ℝ ↦ 128 * s) :=
    LipschitzWith.of_dist_le_mul fun s₁ s₂ ↦ by
      rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul,
        show |(128 : ℝ)| = 128 by norm_num]; rfl
  have h₂ : LipschitzWith 128 (fun s : ℝ ↦ 2 - 128 * s) :=
    LipschitzWith.of_dist_le_mul fun s₁ s₂ ↦ by
      rw [Real.dist_eq, Real.dist_eq,
        show (2 - 128 * s₁) - (2 - 128 * s₂) = -128 * (s₁ - s₂) by ring,
        abs_mul, show |(-128 : ℝ)| = 128 by norm_num]; rfl
  change LipschitzWith 128 fun s ↦ max 0 (min (128 * s) (2 - 128 * s))
  simpa only [max_self] using (h₁.min h₂).const_max 0

private def hat2D (x : EuclideanSpace ℝ (Fin 2)) : ℝ := hat128 (x 0) * hat128 (x 1)

private lemma hat2D_nonneg (x : EuclideanSpace ℝ (Fin 2)) : 0 ≤ hat2D x :=
  mul_nonneg (hat128_nonneg _) (hat128_nonneg _)

private lemma hat2D_peak : hat2D (WithLp.toLp 2 fun _ ↦ (1 / 128 : ℝ)) = 1 := by
  change hat128 (1 / 128) * hat128 (1 / 128) = 1
  rw [hat128_peak, mul_one]

private lemma lipschitzWith_hat2D : LipschitzWith 256 hat2D := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, dist_eq_norm]
  have h0 : |hat128 (x 0) - hat128 (y 0)| ≤ 128 * ‖x - y‖ := by
    have h := lipschitzWith_hat128.dist_le_mul (x 0) (y 0)
    rw [Real.dist_eq, Real.dist_eq] at h
    exact h.trans (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (x - y) 0) (by norm_num))
  have h1 : |hat128 (x 1) - hat128 (y 1)| ≤ 128 * ‖x - y‖ := by
    have h := lipschitzWith_hat128.dist_le_mul (x 1) (y 1)
    rw [Real.dist_eq, Real.dist_eq] at h
    exact h.trans (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (x - y) 1) (by norm_num))
  have hb0 : |hat128 (x 0)| ≤ 1 := (abs_of_nonneg (hat128_nonneg _)).trans_le (hat128_le_one _)
  have hb1 : |hat128 (y 1)| ≤ 1 := (abs_of_nonneg (hat128_nonneg _)).trans_le (hat128_le_one _)
  rw [hat2D, hat2D, show hat128 (x 0) * hat128 (x 1) - hat128 (y 0) * hat128 (y 1) =
    (hat128 (x 0) - hat128 (y 0)) * hat128 (y 1) +
      hat128 (x 0) * (hat128 (x 1) - hat128 (y 1)) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  change _ ≤ ((256 : NNReal) : ℝ) * ‖x - y‖
  rw [show ((256 : NNReal) : ℝ) = 256 by rfl]
  nlinarith [mul_le_mul h0 hb1 (abs_nonneg _) (by positivity),
    mul_le_mul hb0 h1 (abs_nonneg _) zero_le_one]

private lemma hat2D_eq_zero_on_frontier {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ frontier (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2)))) : hat2D x = 0 := by
  rw [unitSquareDomain.isOpen.frontier_eq, Set.mem_sdiff] at hx
  have hcl : closure (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))) ⊆
      {y : EuclideanSpace ℝ (Fin 2) | ∀ r : Fin 2, 0 ≤ y r ∧ y r ≤ 1} := by
    refine closure_minimal (fun y hy r ↦ ?_) ?_
    · have hy' := mem_unitSquareDomain_iff.mp hy r; exact ⟨hy'.1.le, hy'.2.le⟩
    · rw [show {y : EuclideanSpace ℝ (Fin 2) | ∀ r : Fin 2, 0 ≤ y r ∧ y r ≤ 1} =
          ⋂ r : Fin 2, (fun y : EuclideanSpace ℝ (Fin 2) ↦ y r) ⁻¹' Icc 0 1 by
        ext y; simp [mem_Icc]]
      exact isClosed_iInter fun r ↦ isClosed_Icc.preimage (EuclideanSpace.proj r).continuous
  have hIcc := hcl hx.1
  have hnot : ¬ ∀ r : Fin 2, 0 < x r ∧ x r < 1 := fun h ↦ hx.2 (mem_unitSquareDomain_iff.mpr h)
  push Not at hnot
  obtain ⟨r, hr⟩ := hnot
  have hzero : hat128 (x r) = 0 := by
    by_cases hpos : 0 < x r
    · exact hat128_zero_of_ge (by linarith [hr hpos])
    · exact hat128_zero_of_nonpos (le_of_not_gt hpos)
  rcases fin2_cases r with rfl | rfl
  · rw [hat2D, hzero, zero_mul]
  · rw [hat2D, hzero, mul_zero]

private lemma knot_eq_of_eq_uniform {d : ℕ} {a b : Fin d → ℝ} {hab : ∀ r, a r < b r}
    {M : Fin d → ℕ} {hM : ∀ r, 0 < M r} {G : CartesianBoxGrid d a b}
    (hG : G = uniformCartesianBoxGrid hab M hM) (r : Fin d) (k : Fin (G.cells r + 1)) :
    G.knot r k = a r + (k : ℝ) * ((b r - a r) / (M r : ℝ)) := by
  subst hG; exact uniformCartesianBoxGrid_knot hab M hM r k

private lemma benchmarkFineGrid_knot_eq (r : Fin 2)
    (k : Fin (benchmarkFineGrid.cells r + 1)) :
    benchmarkFineGrid.knot r k = ((k : ℕ) : ℝ) / 128 := by
  rw [knot_eq_of_eq_uniform benchmarkFineGrid_def r k]
  simp only [Pi.zero_apply, Pi.one_apply, sub_zero, zero_add]
  ring

private lemma hat2D_cell_coordPoly (K : benchmarkFineGrid.CellIndex) :
    ∃ q ∈ FiniteElement.coordPolySubmodule (fun _ : Fin 2 ↦ 1),
      ∀ x ∈ benchmarkFineGrid.cellBox K, hat2D x = q x := by
  have h1D (r : Fin 2) :
      ∃ c m : ℝ, ∀ x ∈ benchmarkFineGrid.cellBox K, hat128 (x r) = c + m * x r := by
    have hx := fun x (h : x ∈ benchmarkFineGrid.cellBox K) ↦
      (benchmarkFineGrid.mem_cellBox_iff.mp h) r
    have hlo (x) (h : x ∈ benchmarkFineGrid.cellBox K) :
        ((K r : ℕ) : ℝ) / 128 < x r := by
      have h1 := (hx x h).1
      rw [benchmarkFineGrid_knot_eq r (K r).castSucc, Fin.val_castSucc] at h1
      exact h1
    have hhi (x) (h : x ∈ benchmarkFineGrid.cellBox K) :
        x r < (((K r : ℕ) : ℝ) + 1) / 128 := by
      have h2 := (hx x h).2
      rw [benchmarkFineGrid_knot_eq r (K r).succ, Fin.val_succ, Nat.cast_add, Nat.cast_one] at h2
      exact h2
    rcases eq_or_ne (K r : ℕ) 0 with hk0 | hk0
    · refine ⟨0, 128, fun x h ↦ ?_⟩
      have ha := hlo x h; have hb := hhi x h; rw [hk0] at ha hb; norm_num at ha hb
      rw [hat128, min_eq_left (by linarith), max_eq_right (by linarith)]; ring
    · rcases eq_or_ne (K r : ℕ) 1 with hk1 | hk1
      · refine ⟨2, -128, fun x h ↦ ?_⟩
        have ha := hlo x h; have hb := hhi x h; rw [hk1] at ha hb; norm_num at ha hb
        rw [hat128, min_eq_right (by linarith), max_eq_right (by linarith)]; ring
      · refine ⟨0, 0, fun x h ↦ ?_⟩
        have ha := hlo x h
        have hge2 : (2 : ℝ) ≤ ((K r : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ (K r : ℕ))
        rw [zero_add, zero_mul]
        exact hat128_zero_of_ge (by linarith)
  obtain ⟨c0, m0, h0⟩ := h1D 0
  obtain ⟨c1, m1, h1⟩ := h1D 1
  let c (r : Fin 2) : ℝ := if r = 0 then c0 else c1
  let m (r : Fin 2) : ℝ := if r = 0 then m0 else m1
  refine ⟨fun x ↦ FiniteElement.monomialFun (fun _ : Fin 2 ↦ 1)
      (WithLp.toLp 2 fun r ↦ c r + m r * x r),
    FiniteElement.comp_axisAffine_mem_coordPolySubmodule c m
      (FiniteElement.monomialFun_mem_coordPolySubmodule fun _ ↦ le_rfl), fun x hx ↦ ?_⟩
  dsimp only
  rw [FiniteElement.monomialFun_def, Fin.prod_univ_two, pow_one, pow_one]
  change hat128 (x 0) * hat128 (x 1) = (c 0 + m 0 * x 0) * (c 1 + m 1 * x 1)
  have hc0 : c 0 = c0 := rfl
  have hc1 : c 1 = c1 := rfl
  have hm0 : m 0 = m0 := rfl
  have hm1 : m 1 = m1 := rfl
  rw [hc0, hc1, hm0, hm1, h0 x hx, h1 x hx]

private lemma exists_q1NonnegHat : ∃ v : RichardsSpace unitSquareDomain,
    (TauCeti.W1p.value (v : TauCeti.W1p volume unitSquareDomain 2) =ᵐ[
      volume.restrict (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2)))] hat2D) ∧
      v ∈ bilinearQ1Submodule benchmarkFineGrid ∧ v ≠ 0 := by
  have hbdd := isBounded_unitSquareDomain
  have : IsFiniteMeasure (volume.restrict (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2)))) :=
    isFiniteMeasure_restrict.mpr hbdd.measure_lt_top.ne
  have hlip := lipschitzWith_hat2D
  have hmem_u := hlip.continuous.continuousOn.memLp_restrict_of_subset_isCompact
    hbdd.isCompact_closure unitSquareDomain.isOpen.measurableSet subset_closure 2 (μ := volume)
  have hmem_D : MemLp (fderiv ℝ hat2D) 2
      (volume.restrict (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2)))) :=
    MemLp.of_bound (measurable_fderiv ℝ hat2D).aestronglyMeasurable 256
      (Filter.Eventually.of_forall fun _ ↦ norm_fderiv_le_of_lipschitz ℝ hlip)
  obtain ⟨u, hu, -⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hmem_u hmem_D
    hlip.locallyLipschitz.locallyLipschitzOn.hasWeakFDerivOn_fderiv
  let v : RichardsSpace unitSquareDomain :=
    ⟨u, TauCeti.W1p.mem_w1p0Submodule_of_continuousOn_closure (by simp) hbdd
      hlip.continuous.continuousOn (fun _ hx ↦ hat2D_eq_zero_on_frontier hx) hu⟩
  have hv_mem : v ∈ bilinearQ1Submodule benchmarkFineGrid :=
    (mem_bilinearQ1Submodule_iff benchmarkFineGrid).mpr fun K ↦ by
      obtain ⟨q, hq, hqK⟩ := hat2D_cell_coordPoly K
      refine ⟨q, hq, ?_⟩
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
          (SetLike.coe_subset_coe.mpr (benchmarkFineGrid.cellBox_le_openBox K)) hu,
        ae_restrict_mem (benchmarkFineGrid.cellBox K).isOpen.measurableSet] with x hx hxK
      exact hx.trans (hqK x hxK)
  have hv_ne : v ≠ 0 := by
    intro h0
    have hval0 : (TauCeti.W1p0.valueL v : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[
        volume.restrict (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2)))] 0 := by
      rw [h0, map_zero]; exact Lp.coeFn_zero ℝ 2 _
    have hae0 : ∀ᵐ x ∂volume.restrict (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))),
        hat2D x = 0 := by
      filter_upwards [hu.symm, hval0] with x hx h0x
      have hvu : TauCeti.W1p0.valueL v = TauCeti.W1p.value u := TauCeti.W1p0.valueL_apply v
      rw [hx, ← hvu, h0x, Pi.zero_apply]
    have hx₀ : (WithLp.toLp 2 fun _ ↦ (1 / 128 : ℝ)) ∈ unitSquareDomain :=
      mem_unitSquareDomain_iff.mpr fun _ ↦ by norm_num
    have hopen : IsOpen ({x : EuclideanSpace ℝ (Fin 2) | hat2D x ≠ 0} ∩ unitSquareDomain) :=
      (isOpen_ne_fun hlip.continuous continuous_const).inter unitSquareDomain.isOpen
    have hmeas0 : volume ({x : EuclideanSpace ℝ (Fin 2) | hat2D x ≠ 0} ∩ unitSquareDomain) = 0 := by
      rw [← Measure.restrict_apply (isOpen_ne_fun hlip.continuous continuous_const).measurableSet]
      exact ae_iff.mp hae0
    exact hopen.measure_ne_zero volume
      ⟨_, Set.mem_ofPred.mpr (by rw [hat2D_peak]; exact one_ne_zero), hx₀⟩ hmeas0
  exact ⟨v, hu, hv_mem, hv_ne⟩

private lemma valueL_coeFn_eq {D : Opens (EuclideanSpace ℝ (Fin 2))}
    (u : RichardsSpace D) (x : EuclideanSpace ℝ (Fin 2)) :
    (TauCeti.W1p0.valueL u : EuclideanSpace ℝ (Fin 2) → ℝ) x = TauCeti.W1p.value u.1 x :=
  congrArg (fun f : Lp ℝ 2 _ ↦ (f : EuclideanSpace ℝ (Fin 2) → ℝ) x)
    (TauCeti.W1p0.valueL_apply u)

/-- Nonnegative conforming $\mathcal{Q}_1$ pyramid function in
`bilinearQ1Submodule benchmarkFineGrid` with $0 \le \phi_{\mathrm{hat}} \le 1$ a.e. and peak
$\phi_{\mathrm{hat}}(1/128, 1/128) = 1$. -/
def benchmarkFineHat : RichardsSpace unitSquareDomain := exists_q1NonnegHat.choose

/-- Almost-everywhere pointwise representation of `benchmarkFineHat` as the continuous bilinear hat
function supported on $(0, 1/64)^2$. -/
private lemma value_benchmarkFineHat_ae :
    TauCeti.W1p.value (benchmarkFineHat : TauCeti.W1p volume unitSquareDomain 2) =ᵐ[
      volume.restrict (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2)))] hat2D :=
  exists_q1NonnegHat.choose_spec.1

/-- Membership of `benchmarkFineHat` in `bilinearQ1Submodule benchmarkFineGrid`. -/
theorem benchmarkFineHat_mem_bilinearQ1 :
    benchmarkFineHat ∈ bilinearQ1Submodule benchmarkFineGrid :=
  exists_q1NonnegHat.choose_spec.2.1

/-- Nonvanishing of `benchmarkFineHat`. -/
theorem benchmarkFineHat_ne_zero : benchmarkFineHat ≠ 0 :=
  exists_q1NonnegHat.choose_spec.2.2

/-- Almost-everywhere nonnegativity of `benchmarkFineHat` on $\Omega = (0, 1)^2$. -/
theorem value_benchmarkFineHat_nonneg_ae :
    ∀ᵐ x ∂volume.restrict (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))),
      0 ≤ TauCeti.W1p.value benchmarkFineHat.1 x :=
  value_benchmarkFineHat_ae.mono fun x hx ↦ hx ▸ hat2D_nonneg x

/-- Strict positivity of the $L^2((0, 1)^2)$ inner product of `benchmarkFineHat` against any
continuous nonnegative forcing function positive at `(1 / 128, 1 / 128)`. -/
theorem inner_pos_benchmarkFineHat {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    {glp : Lp ℝ 2 ((volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict
      (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))))}
    (hg_cont : Continuous g)
    (hg_ae : (glp : EuclideanSpace ℝ (Fin 2) → ℝ)
      =ᵐ[volume.restrict (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2)))] g)
    (hg_nn : ∀ x ∈ unitSquareDomain, 0 ≤ g x)
    (hg_pos : 0 < g (WithLp.toLp 2 fun _ ↦ (1 / 128 : ℝ))) :
    0 < ⟪glp, TauCeti.W1p0.valueL benchmarkFineHat⟫_ℝ := by
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun _ ↦ (1 / 128 : ℝ)
  let c : ℝ := g x₀ / 2
  have hc_pos : 0 < c := half_pos hg_pos
  let f := fun x ↦ hat2D x * g x
  have hf_cont : Continuous f := lipschitzWith_hat2D.continuous.mul hg_cont
  have hfx₀ : c < f x₀ := by dsimp only [f, c]; rw [hat2D_peak, one_mul]; linarith
  let U : Set (EuclideanSpace ℝ (Fin 2)) := {x | c < f x} ∩ unitSquareDomain
  have hU_open : IsOpen U := (isOpen_lt continuous_const hf_cont).inter unitSquareDomain.isOpen
  have hx₀_U : x₀ ∈ U := ⟨hfx₀, mem_unitSquareDomain_iff.mpr fun _ ↦ by norm_num⟩
  have hU_vol : 0 < (volume U).toReal :=
    ENNReal.toReal_pos (hU_open.measure_ne_zero volume ⟨x₀, hx₀_U⟩)
      ((measure_mono Set.inter_subset_right).trans_lt isBounded_unitSquareDomain.measure_lt_top).ne
  have h_eq : ⟪glp, TauCeti.W1p0.valueL benchmarkFineHat⟫_ℝ =
      ∫ x in (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))), f x := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hg_ae, value_benchmarkFineHat_ae] with x hgx hqx
    rw [valueL_coeFn_eq benchmarkFineHat x, RCLike.inner_apply, conj_trivial, hgx, hqx]
  have h_int : Integrable f (volume.restrict (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2)))) :=
    (L2.integrable_inner (𝕜 := ℝ) (TauCeti.W1p0.valueL benchmarkFineHat) glp).congr (by
      filter_upwards [hg_ae, value_benchmarkFineHat_ae] with x hgx hqx
      rw [valueL_coeFn_eq benchmarkFineHat x, RCLike.inner_apply, conj_trivial, hgx, hqx, mul_comm])
  have h_ind_le :
      ∀ᵐ x ∂volume.restrict (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))),
        Set.indicator U (fun _ ↦ c) x ≤ f x := by
    filter_upwards [ae_restrict_mem unitSquareDomain.isOpen.measurableSet] with x hx
    by_cases hU : x ∈ U
    · rw [indicator_of_mem hU]; exact hU.1.le
    · rw [indicator_of_notMem hU]; exact mul_nonneg (hat2D_nonneg x) (hg_nn x hx)
  have h_ind_int : ∫ x in (unitSquareDomain : Set (EuclideanSpace ℝ (Fin 2))),
      Set.indicator U (fun _ ↦ c) x = c * (volume U).toReal := by
    rw [integral_indicator hU_open.measurableSet,
      Measure.restrict_restrict hU_open.measurableSet,
      Set.inter_eq_left.mpr Set.inter_subset_right, setIntegral_const, smul_eq_mul,
      Measure.real_def, mul_comm]
  rw [h_eq]
  have hmono := integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun _ ↦ indicator_nonneg (fun _ _ ↦ hc_pos.le) _) h_int h_ind_le
  rw [h_ind_int] at hmono
  exact lt_of_lt_of_le (mul_pos hc_pos hU_vol) hmono

end Papers.arxiv_2205_11294
