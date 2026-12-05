module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Limei Dai, Jiguang Bao, Bo Wang, "Necessary
   and sufficient conditions on existence of radial solutions for exterior Dirichlet problem of
   fully nonlinear elliptic equations", arXiv:2206.09095, https://arxiv.org/abs/2206.09095.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_09095.Defs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Sequences

/-!
# Cone Slice Profile `g(γ)` and Threshold `γ₀`

Establishes the structural properties of the radial eigenvalue slice `(β, γ, …, γ) ∈ Γ` and the
implicit profile `β = g(γ)` solving `f(β, γ, …, γ) = 1` on `(γ₀, ∞)` for `arXiv:2206.09095`
(Lemma 2.1, Lemma 2.2, and equations `\eqref{g}`–`\eqref{j1}`).

## Main declarations

- `Papers.arxiv_2206_09095.cStar_pos`: positivity `c_* > 0` of the unit diagonal value.
- `Papers.arxiv_2206_09095.mem_cone_oneAndConst_pos_snd`: positivity `γ > 0` whenever
  `(β, γ, …, γ) ∈ Γ` in a non-degenerate cone `Γ` (Lemma 2.1).
- `Papers.arxiv_2206_09095.sliceThreshold`: the lower threshold `γ₀ ∈ [0, c_*)`.
- `Papers.arxiv_2206_09095.sliceProfile`: the unique implicit solution `β = g(γ)` of
  `f(β, γ, …, γ) = 1` for `γ > γ₀`.
- `Papers.arxiv_2206_09095.slice_mem_cone_iff`: membership characterization `(β, γ, …, γ) ∈ Γ ↔
  γ₀ < γ` on `{f = 1} ∩ \overline{Γ}` (Lemma 2.2).
- `Papers.arxiv_2206_09095.contDiffOn_sliceProfile`,
  `Papers.arxiv_2206_09095.deriv_sliceProfile_neg`,
  `Papers.arxiv_2206_09095.deriv_sliceProfile_cStar`,
  `Papers.arxiv_2206_09095.convexOn_sliceProfile`,
  `Papers.arxiv_2206_09095.sliceProfile_gt_one_sub_n_mul`,
  `Papers.arxiv_2206_09095.tendsto_sliceProfile_atTop_nhdsGT`: regularity, strict decrease,
  slope `g'(c_*) = 1 - n`, convexity, lower bound `g(γ) > (1 - n) γ`, and blow-up as `γ → γ₀⁺`.

## Source correspondence

- `main.tex`: Lemma 2.1, Lemma 2.2, and equations `\eqref{f-equ}`–`\eqref{j1}` (lines 136–196).
-/

public section

namespace Papers.arxiv_2206_09095

open scoped Topology

private lemma cone_isOpen {n : ℕ} {Γ : Set (Fin n → ℝ)} (hΓ : OpenConvexSymmetricCone n Γ) :
    IsOpen Γ := hΓ.1

private lemma cone_convex {n : ℕ} {Γ : Set (Fin n → ℝ)} (hΓ : OpenConvexSymmetricCone n Γ) :
    Convex ℝ Γ := hΓ.2.1

private lemma cone_smul {n : ℕ} {Γ : Set (Fin n → ℝ)} (hΓ : OpenConvexSymmetricCone n Γ)
    {t : ℝ} (ht : 0 < t) {lam : Fin n → ℝ} (h : lam ∈ Γ) : t • lam ∈ Γ :=
  hΓ.2.2.2.1 t ht lam h

private lemma cone_orthant {n : ℕ} {Γ : Set (Fin n → ℝ)} (hΓ : OpenConvexSymmetricCone n Γ)
    {lam : Fin n → ℝ} (h : ∀ j, 0 < lam j) : lam ∈ Γ :=
  hΓ.2.2.2.2.1 h

private lemma cone_trace_pos {n : ℕ} {Γ : Set (Fin n → ℝ)} (hΓ : OpenConvexSymmetricCone n Γ)
    {lam : Fin n → ℝ} (h : lam ∈ Γ) : 0 < ∑ j, lam j :=
  hΓ.2.2.2.2.2 h

private lemma op_cone {n : ℕ} {Γ : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ}
    (hf : IsEllipticHessianOperator n Γ f) : OpenConvexSymmetricCone n Γ := hf.1

private lemma op_contDiffOn {n : ℕ} {Γ : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ}
    (hf : IsEllipticHessianOperator n Γ f) : ContDiffOn ℝ (⊤ : ℕ∞) f Γ := hf.2.1

private lemma op_continuousOn {n : ℕ} {Γ : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ}
    (hf : IsEllipticHessianOperator n Γ f) : ContinuousOn f (closure Γ) := hf.2.2.1

private lemma op_concaveOn {n : ℕ} {Γ : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ}
    (hf : IsEllipticHessianOperator n Γ f) : ConcaveOn ℝ Γ f := hf.2.2.2.1

private lemma op_symm {n : ℕ} {Γ : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ}
    (hf : IsEllipticHessianOperator n Γ f) {σ : Equiv.Perm (Fin n)} {lam : Fin n → ℝ}
    (h : lam ∈ closure Γ) : f (lam ∘ σ) = f lam :=
  hf.2.2.2.2.1 σ lam h

private lemma op_frontier_zero {n : ℕ} {Γ : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ}
    (hf : IsEllipticHessianOperator n Γ f) {lam : Fin n → ℝ} (h : lam ∈ frontier Γ) :
    f lam = 0 :=
  hf.2.2.2.2.2.2.1 lam h

private lemma op_mono {n : ℕ} {Γ : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ}
    (hf : IsEllipticHessianOperator n Γ f) (j : Fin n) {lam : Fin n → ℝ} (h : lam ∈ Γ) :
    0 < fderiv ℝ f lam (Pi.single j 1) :=
  hf.2.2.2.2.2.2.2 j lam h

private lemma sum_oneAndConst {n : ℕ} [NeZero n] (β γ : ℝ) :
    ∑ j : Fin n, oneAndConst β γ j = β + ((n - 1 : ℕ) : ℝ) * γ := by
  have h0 : (0 : Fin n) ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ 0
  rw [← Finset.add_sum_erase Finset.univ _ h0, oneAndConst_zero]
  have hrest : ∑ j ∈ Finset.univ.erase (0 : Fin n), oneAndConst β γ j =
      ∑ _j ∈ Finset.univ.erase (0 : Fin n), γ :=
    Finset.sum_congr rfl fun j hj ↦ oneAndConst_of_ne (Finset.ne_of_mem_erase hj) β γ
  rw [hrest, Finset.sum_const, Finset.card_erase_of_mem h0, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]

/-- Positivity of the unit diagonal value `c_* > 0`. -/
theorem cStar_pos {n : ℕ} {Γ : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ} {cStar : ℝ}
    (hΓ : OpenConvexSymmetricCone n Γ) (hc : HasUnitDiagonalValue n Γ f cStar) : 0 < cStar := by
  have hsum : 0 < ∑ _j : Fin n, cStar := cone_trace_pos hΓ hc.1
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  exact pos_of_mul_pos_right hsum (Nat.cast_nonneg n)

/-- Lemma 2.1: if `(β, γ, …, γ) ∈ Γ` in a non-degenerate open convex symmetric
cone (`n ≥ 2`), then `γ > 0`. -/
theorem mem_cone_oneAndConst_pos_snd {n : ℕ} [NeZero n] {Γ : Set (Fin n → ℝ)}
    (hΓ : OpenConvexSymmetricCone n Γ) (hnd : NonDegenerateCone n Γ) {β γ : ℝ}
    (hmem : oneAndConst β γ ∈ Γ) : 0 < γ := by
  by_contra hle
  push Not at hle
  have htrace : 0 < β + ((n - 1 : ℕ) : ℝ) * γ := by
    have h := cone_trace_pos hΓ hmem
    change 0 < ∑ j : Fin n, oneAndConst β γ j at h
    rwa [sum_oneAndConst] at h
  have hrest_nonpos : ((n - 1 : ℕ) : ℝ) * γ ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hle
  have hβ_pos : 0 < β := by linarith
  rcases eq_or_lt_of_le hle with rfl | hγ_neg
  · have hsingle : β⁻¹ • oneAndConst β 0 = Pi.single (0 : Fin n) (1 : ℝ) := by
      ext j
      by_cases hj : j = 0 <;> simp [hj, inv_mul_cancel₀ hβ_pos.ne']
    have hmem1 : Pi.single (0 : Fin n) (1 : ℝ) ∈ Γ := by
      rw [← hsingle]
      exact cone_smul hΓ (inv_pos.mpr hβ_pos) hmem
    exact hnd hmem1
  · let v : Fin n → ℝ := oneAndConst 1 (-γ)
    have hv_pos : ∀ j : Fin n, 0 < v j := by
      intro j
      by_cases hj : j = 0
      · subst hj; simp [v]
      · simp [v, hj, hγ_neg]
    have hv_mem : v ∈ Γ := cone_orthant hΓ hv_pos
    have hmid : (1 / 2 : ℝ) • oneAndConst β γ + (1 / 2 : ℝ) • v ∈ Γ :=
      cone_convex hΓ hmem hv_mem (by norm_num) (by norm_num) (by norm_num)
    have hsum_mem : oneAndConst β γ + v ∈ Γ := by
      have h2 : (2 : ℝ) • ((1 / 2 : ℝ) • oneAndConst β γ + (1 / 2 : ℝ) • v) =
          oneAndConst β γ + v := by
        ext j; simp; ring
      rw [← h2]
      exact cone_smul hΓ (by norm_num) hmid
    have hsingle : (β + 1)⁻¹ • (oneAndConst β γ + v) = Pi.single (0 : Fin n) (1 : ℝ) := by
      ext j
      by_cases hj : j = 0
      · subst hj
        have hβ1 : β + 1 ≠ 0 := by linarith
        simp [v, inv_mul_cancel₀ hβ1]
      · simp [v, hj]
    have hmem1 : Pi.single (0 : Fin n) (1 : ℝ) ∈ Γ := by
      rw [← hsingle]
      exact cone_smul hΓ (inv_pos.mpr (by linarith)) hsum_mem
    exact hnd hmem1

/-- Non-degeneracy `(1, 0, …, 0) ∉ Γ` is equivalent to `γ > 0` for every `(β, γ, …, γ) ∈ Γ`. -/
theorem nonDegenerateCone_iff_oneAndConst_pos_snd {n : ℕ} [NeZero n]
    {Γ : Set (Fin n → ℝ)} (hΓ : OpenConvexSymmetricCone n Γ) :
    NonDegenerateCone n Γ ↔ ∀ β γ : ℝ, oneAndConst β γ ∈ Γ → 0 < γ := by
  refine ⟨fun hnd β γ hmem ↦ mem_cone_oneAndConst_pos_snd hΓ hnd hmem, fun h h1 ↦ ?_⟩
  have heq : oneAndConst (1 : ℝ) (0 : ℝ) = Pi.single (0 : Fin n) (1 : ℝ) := by
    ext j
    by_cases hj : j = 0 <;> simp [hj]
  rw [← heq] at h1
  exact lt_irrefl 0 (h 1 0 h1)

/-- The lower threshold `γ₀ = inf {γ : ℝ | ∃ β, (β, γ, …, γ) ∈ Γ ∧ f(β, γ, …, γ) = 1}`. -/
noncomputable def sliceThreshold (n : ℕ) [NeZero n] (Γ : Set (Fin n → ℝ))
    (f : (Fin n → ℝ) → ℝ) : ℝ :=
  sInf {γ : ℝ | ∃ β : ℝ, oneAndConst β γ ∈ Γ ∧ f (oneAndConst β γ) = 1}

/-- The implicit slice profile `β = g(γ)` solving `(β, γ, …, γ) ∈ Γ` and `f(β, γ, …, γ) = 1`. -/
noncomputable def sliceProfile (n : ℕ) [NeZero n] (Γ : Set (Fin n → ℝ))
    (f : (Fin n → ℝ) → ℝ) (γ : ℝ) : ℝ :=
  Classical.epsilon (fun β : ℝ ↦ oneAndConst β γ ∈ Γ ∧ f (oneAndConst β γ) = 1)

private def validSliceSet (n : ℕ) [NeZero n] (Γ : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → ℝ) :
    Set ℝ :=
  {γ : ℝ | ∃ β : ℝ, oneAndConst β γ ∈ Γ ∧ f (oneAndConst β γ) = 1}

private noncomputable def oneAndConstCLM {n : ℕ} [NeZero n] : (ℝ × ℝ) →L[ℝ] (Fin n → ℝ) :=
  ((LinearMap.fst ℝ ℝ ℝ).smulRight (Pi.single (0 : Fin n) (1 : ℝ)) +
    (LinearMap.snd ℝ ℝ ℝ).smulRight (oneAndConst (n := n) (0 : ℝ) (1 : ℝ))).toContinuousLinearMap

private lemma oneAndConstCLM_apply {n : ℕ} [NeZero n] (β γ : ℝ) :
    oneAndConstCLM (n := n) (β, γ) = oneAndConst (n := n) β γ := by
  ext j
  by_cases hj : j = 0 <;> simp [oneAndConstCLM, hj]

private lemma contDiff_oneAndConst {n : ℕ} [NeZero n] :
    ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ oneAndConst (n := n) p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ ↦ oneAndConst (n := n) p.1 p.2) = oneAndConstCLM (n := n) := by
    ext p j; exact (congr_fun (oneAndConstCLM_apply (n := n) p.1 p.2) j).symm
  rw [heq]
  exact (oneAndConstCLM (n := n)).contDiff

private lemma continuous_oneAndConst_fst {n : ℕ} [NeZero n] (γ : ℝ) :
    Continuous (fun t : ℝ ↦ oneAndConst (n := n) t γ) :=
  contDiff_oneAndConst.continuous.comp (continuous_id.prodMk continuous_const)

private lemma continuous_oneAndConst_snd {n : ℕ} [NeZero n] (β : ℝ) :
    Continuous (fun s : ℝ ↦ oneAndConst (n := n) β s) :=
  contDiff_oneAndConst.continuous.comp (continuous_const.prodMk continuous_id)

private lemma hasDerivAt_oneAndConst_fst {n : ℕ} [NeZero n] (β γ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ oneAndConst (n := n) t γ) (Pi.single (0 : Fin n) (1 : ℝ)) β := by
  rw [hasDerivAt_pi]
  intro j
  by_cases hj : j = 0
  · subst hj; simpa [oneAndConst_def] using hasDerivAt_id' β
  · simpa [oneAndConst_def, hj] using hasDerivAt_const β γ

private lemma hasDerivAt_oneAndConst_snd {n : ℕ} [NeZero n] (β γ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ oneAndConst (n := n) β s) (oneAndConst (n := n) (0 : ℝ) (1 : ℝ)) γ := by
  rw [hasDerivAt_pi]
  intro j
  by_cases hj : j = 0
  · subst hj; simpa [oneAndConst_def] using hasDerivAt_const γ β
  · simpa [oneAndConst_def, hj] using hasDerivAt_id' γ

private lemma hasDerivAt_f_oneAndConst_fst {n : ℕ} [NeZero n] {Γ : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ} (hf : IsEllipticHessianOperator n Γ f) {β γ : ℝ}
    (hmem : oneAndConst β γ ∈ Γ) :
    HasDerivAt (fun t : ℝ ↦ f (oneAndConst t γ))
      (fderiv ℝ f (oneAndConst β γ) (Pi.single (0 : Fin n) (1 : ℝ))) β := by
  have hf_diff : DifferentiableAt ℝ f (oneAndConst β γ) :=
    ((op_contDiffOn hf).differentiableOn (by simp)).differentiableAt
      ((cone_isOpen (op_cone hf)).mem_nhds hmem)
  exact hf_diff.hasFDerivAt.comp_hasDerivAt (f := fun t : ℝ ↦ oneAndConst t γ) β
    (hasDerivAt_oneAndConst_fst β γ)

private lemma hasDerivAt_f_oneAndConst_snd {n : ℕ} [NeZero n] {Γ : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ} (hf : IsEllipticHessianOperator n Γ f) {β γ : ℝ}
    (hmem : oneAndConst β γ ∈ Γ) :
    HasDerivAt (fun s : ℝ ↦ f (oneAndConst β s))
      (fderiv ℝ f (oneAndConst β γ) (oneAndConst (0 : ℝ) (1 : ℝ))) γ := by
  have hf_diff : DifferentiableAt ℝ f (oneAndConst β γ) :=
    ((op_contDiffOn hf).differentiableOn (by simp)).differentiableAt
      ((cone_isOpen (op_cone hf)).mem_nhds hmem)
  exact hf_diff.hasFDerivAt.comp_hasDerivAt (f := fun s : ℝ ↦ oneAndConst β s) γ
    (hasDerivAt_oneAndConst_snd β γ)

private lemma fderiv_oneAndConst_zero_one_pos {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {Γ : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ} (hf : IsEllipticHessianOperator n Γ f)
    {lam : Fin n → ℝ} (hlam : lam ∈ Γ) :
    0 < fderiv ℝ f lam (oneAndConst (0 : ℝ) (1 : ℝ)) := by
  have hdecomp : oneAndConst (0 : ℝ) (1 : ℝ) =
      ∑ j ∈ Finset.univ.erase (0 : Fin n), Pi.single j (1 : ℝ) := by
    ext k
    rw [Finset.sum_apply]
    by_cases hk : k = 0
    · subst hk; simp
    · rw [oneAndConst_of_ne hk, Finset.sum_eq_single k]
      · simp
      · intro b _ hbk; simp [Ne.symm hbk]
      · intro hk_not; exfalso; exact hk_not (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)
  rw [hdecomp, map_sum]
  refine Finset.sum_pos (fun j _ ↦ op_mono hf j hlam) ?_
  refine ⟨⟨1, by omega⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
  simp [Fin.ext_iff]

private lemma oneAndConst_mem_of_pos {n : ℕ} [NeZero n] {Γ : Set (Fin n → ℝ)}
    (hΓ : OpenConvexSymmetricCone n Γ) {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) :
    oneAndConst β γ ∈ Γ := by
  refine cone_orthant hΓ fun j ↦ ?_
  by_cases hj : j = 0 <;> simp [hj, hβ, hγ]

private lemma slice_fst_isOpen {n : ℕ} [NeZero n] {Γ : Set (Fin n → ℝ)}
    (hΓ : OpenConvexSymmetricCone n Γ) (γ : ℝ) :
    IsOpen {t : ℝ | oneAndConst t γ ∈ Γ} :=
  (cone_isOpen hΓ).preimage (continuous_oneAndConst_fst γ)

private lemma slice_fst_convex {n : ℕ} [NeZero n] {Γ : Set (Fin n → ℝ)}
    (hΓ : OpenConvexSymmetricCone n Γ) (γ : ℝ) :
    Convex ℝ {t : ℝ | oneAndConst t γ ∈ Γ} := by
  intro a ha b hb u v hu hv huv
  have hlin : oneAndConst (n := n) (u * a + v * b) γ =
      u • oneAndConst (n := n) a γ + v • oneAndConst (n := n) b γ := by
    ext j
    by_cases hj : j = 0
    · subst hj; simp
    · simp [hj, ← add_mul, huv]
  change oneAndConst (u * a + v * b) γ ∈ Γ
  rw [hlin]
  exact cone_convex hΓ ha hb hu hv huv

private lemma strictMonoOn_f_fst {n : ℕ} [NeZero n] {Γ : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ} (hf : IsEllipticHessianOperator n Γ f) (γ : ℝ) :
    StrictMonoOn (fun t : ℝ ↦ f (oneAndConst t γ)) {t : ℝ | oneAndConst t γ ∈ Γ} := by
  have hopen := slice_fst_isOpen (op_cone hf) γ
  refine strictMonoOn_of_deriv_pos (slice_fst_convex (op_cone hf) γ) ?_ ?_
  · exact (op_contDiffOn hf).continuousOn.comp (continuous_oneAndConst_fst γ).continuousOn
      (fun _ hs ↦ hs)
  · intro t ht
    rw [hopen.interior_eq] at ht
    rw [(hasDerivAt_f_oneAndConst_fst hf ht).deriv]
    exact op_mono hf 0 ht

private lemma strictMonoOn_f_snd {n : ℕ} [NeZero n] (hn : 2 ≤ n) {Γ : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ} (hf : IsEllipticHessianOperator n Γ f) (β : ℝ) :
    StrictMonoOn (fun s : ℝ ↦ f (oneAndConst β s)) {s : ℝ | oneAndConst β s ∈ Γ} := by
  have hopen : IsOpen {s : ℝ | oneAndConst β s ∈ Γ} :=
    (cone_isOpen (op_cone hf)).preimage (continuous_oneAndConst_snd β)
  have hconv : Convex ℝ {s : ℝ | oneAndConst β s ∈ Γ} := by
    intro a ha b hb u v hu hv huv
    have hlin : oneAndConst (n := n) β (u * a + v * b) =
        u • oneAndConst (n := n) β a + v • oneAndConst (n := n) β b := by
      ext j
      by_cases hj : j = 0
      · subst hj; simp [← add_mul, huv]
      · simp [hj]
    change oneAndConst β (u * a + v * b) ∈ Γ
    rw [hlin]
    exact cone_convex (op_cone hf) ha hb hu hv huv
  refine strictMonoOn_of_deriv_pos hconv ?_ ?_
  · exact (op_contDiffOn hf).continuousOn.comp (continuous_oneAndConst_snd β).continuousOn
      (fun _ hs ↦ hs)
  · intro s hs
    rw [hopen.interior_eq] at hs
    rw [(hasDerivAt_f_oneAndConst_snd hf hs).deriv]
    exact fderiv_oneAndConst_zero_one_pos hn hf hs

private lemma slice_fst_left_frontier {n : ℕ} [NeZero n] {Γ : Set (Fin n → ℝ)}
    (hΓ : OpenConvexSymmetricCone n Γ) {γ : ℝ} (hγ : 0 < γ) :
    oneAndConst (sInf {t : ℝ | oneAndConst t γ ∈ Γ}) γ ∈ frontier Γ := by
  let I : Set ℝ := {t : ℝ | oneAndConst t γ ∈ Γ}
  have hI_ne : I.Nonempty := ⟨1, oneAndConst_mem_of_pos hΓ zero_lt_one hγ⟩
  have hI_bdd : BddBelow I := ⟨-((n - 1 : ℕ) : ℝ) * γ, fun t ht ↦ by
    have h := cone_trace_pos hΓ ht
    change 0 < ∑ j : Fin n, oneAndConst t γ j at h
    rw [sum_oneAndConst] at h
    linarith⟩
  set β₀ : ℝ := sInf I
  have hcl : oneAndConst β₀ γ ∈ closure Γ := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨t, htI, ht_lt⟩ := exists_lt_of_csInf_lt hI_ne (by linarith : β₀ < β₀ + ε)
    have hβ₀_le : β₀ ≤ t := csInf_le hI_bdd htI
    refine ⟨oneAndConst t γ, htI, ?_⟩
    rw [dist_pi_lt_iff hε]
    intro j
    by_cases hj : j = 0
    · subst hj
      simp only [oneAndConst_zero, Real.dist_eq]
      rw [abs_of_nonpos (by linarith)]
      linarith
    · simp [hj, hε]
  have hnot : oneAndConst β₀ γ ∉ Γ := by
    intro hmem
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (slice_fst_isOpen hΓ γ) β₀ hmem
    have hmem2 : β₀ - ε / 2 ∈ I := hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (by linarith)]
      linarith)
    have hle := csInf_le hI_bdd hmem2
    linarith
  exact ⟨hcl, by rwa [(cone_isOpen hΓ).interior_eq]⟩

private lemma exists_slice_between {n : ℕ} [NeZero n] {Γ : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ} (hf : IsEllipticHessianOperator n Γ f) {γ : ℝ} (hγ : 0 < γ)
    {β₁ : ℝ} (hβ₁ : oneAndConst β₁ γ ∈ Γ) (hf₁ : 1 ≤ f (oneAndConst β₁ γ)) :
    ∃ β : ℝ, β ≤ β₁ ∧ oneAndConst β γ ∈ Γ ∧ f (oneAndConst β γ) = 1 := by
  let I : Set ℝ := {t : ℝ | oneAndConst t γ ∈ Γ}
  have hI_ne : I.Nonempty := ⟨β₁, hβ₁⟩
  have hI_bdd : BddBelow I := ⟨-((n - 1 : ℕ) : ℝ) * γ, fun t ht ↦ by
    have h := cone_trace_pos (op_cone hf) ht
    change 0 < ∑ j : Fin n, oneAndConst t γ j at h
    rw [sum_oneAndConst] at h
    linarith⟩
  set β₀ : ℝ := sInf I
  have hfr : oneAndConst β₀ γ ∈ frontier Γ := slice_fst_left_frontier (op_cone hf) hγ
  have hf₀ : f (oneAndConst β₀ γ) = 0 := op_frontier_zero hf hfr
  have hβ₀_le : β₀ ≤ β₁ := csInf_le hI_bdd hβ₁
  have hsub_cl : Set.Icc β₀ β₁ ⊆ {t : ℝ | oneAndConst t γ ∈ closure Γ} := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht_gt
    · exact hfr.1
    · obtain ⟨t', ht'I, ht'_lt⟩ := exists_lt_of_csInf_lt hI_ne ht_gt
      have htI : t ∈ I :=
        (slice_fst_convex (op_cone hf) γ).ordConnected.out ht'I hβ₁ ⟨ht'_lt.le, ht.2⟩
      exact subset_closure htI
  have hcont : ContinuousOn (fun t : ℝ ↦ f (oneAndConst t γ)) (Set.Icc β₀ β₁) :=
    (op_continuousOn hf).comp (continuous_oneAndConst_fst γ).continuousOn hsub_cl
  obtain ⟨β, hβ_mem, hβ_val⟩ := intermediate_value_Icc hβ₀_le hcont ⟨by linarith, hf₁⟩
  have hβ_ne : β ≠ β₀ := by
    intro h_eq; dsimp only at hβ_val; rw [h_eq, hf₀] at hβ_val; norm_num at hβ_val
  have hβ_gt : β₀ < β := lt_of_le_of_ne hβ_mem.1 (Ne.symm hβ_ne)
  obtain ⟨t', ht'I, ht'_lt⟩ := exists_lt_of_csInf_lt hI_ne hβ_gt
  have hβ_in : oneAndConst β γ ∈ Γ :=
    (slice_fst_convex (op_cone hf) γ).ordConnected.out ht'I hβ₁ ⟨ht'_lt.le, hβ_mem.2⟩
  exact ⟨β, hβ_mem.2, hβ_in, hβ_val⟩

private lemma exists_slice_solution_of_ge {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {Γ : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ} {cStar : ℝ}
    (hf : IsEllipticHessianOperator n Γ f) (hc : HasUnitDiagonalValue n Γ f cStar)
    {γ : ℝ} (hγ : cStar ≤ γ) :
    ∃ β : ℝ, oneAndConst β γ ∈ Γ ∧ f (oneAndConst β γ) = 1 := by
  have hc_pos : 0 < cStar := cStar_pos (op_cone hf) hc
  rcases eq_or_lt_of_le hγ with rfl | hγ_gt
  · refine ⟨cStar, by simpa using hc.1, by simpa using hc.2⟩
  · have hmem1 : oneAndConst cStar γ ∈ Γ :=
      oneAndConst_mem_of_pos (op_cone hf) hc_pos (hc_pos.trans hγ_gt)
    have hmem0 : oneAndConst cStar cStar ∈ Γ := by simpa using hc.1
    have hle : f (oneAndConst cStar cStar) ≤ f (oneAndConst cStar γ) :=
      (strictMonoOn_f_snd hn hf cStar).monotoneOn hmem0 hmem1 hγ
    have hf1 : 1 ≤ f (oneAndConst cStar γ) := by
      have hc2 : f (oneAndConst cStar cStar) = 1 := by simpa using hc.2
      linarith
    obtain ⟨β, _, hmem, hf_eq⟩ := exists_slice_between hf (hc_pos.trans hγ_gt) hmem1 hf1
    exact ⟨β, hmem, hf_eq⟩

private lemma validSliceSet_isOpen {n : ℕ} [NeZero n] {Γ : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ} (hf : IsEllipticHessianOperator n Γ f) :
    IsOpen (validSliceSet n Γ f) := by
  rw [isOpen_iff_mem_nhds]
  intro γ₁ ⟨β₁, hmem₁, hf₁⟩
  let G : ℝ × ℝ → ℝ := fun p ↦ f (oneAndConst p.2 p.1)
  have hG_smooth : ContDiffAt ℝ 2 G (γ₁, β₁) := by
    have hswap : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ oneAndConst (n := n) p.2 p.1) :=
      contDiff_oneAndConst.comp (contDiff_snd.prodMk contDiff_fst)
    exact (((op_contDiffOn hf).of_le (by simp)).contDiffAt
      ((cone_isOpen (op_cone hf)).mem_nhds hmem₁)).comp (γ₁, β₁) (hswap.of_le le_top).contDiffAt
  have hD₂_pos : 0 < fderiv ℝ f (oneAndConst β₁ γ₁) (Pi.single (0 : Fin n) (1 : ℝ)) :=
    op_mono hf 0 hmem₁
  have hderiv_inr : (fderiv ℝ G (γ₁, β₁) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ) 1 =
      fderiv ℝ f (oneAndConst β₁ γ₁) (Pi.single (0 : Fin n) (1 : ℝ)) := by
    have hd : HasDerivAt (fun t : ℝ ↦ G (γ₁, t))
        (fderiv ℝ f (oneAndConst β₁ γ₁) (Pi.single (0 : Fin n) (1 : ℝ))) β₁ :=
      hasDerivAt_f_oneAndConst_fst hf hmem₁
    have hd2 : HasDerivAt (fun t : ℝ ↦ G (γ₁, t))
        ((fderiv ℝ G (γ₁, β₁) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ) 1) β₁ := by
      have hcurve : HasDerivAt (fun t : ℝ ↦ (γ₁, t)) (0, 1) β₁ :=
        (hasDerivAt_const β₁ γ₁).prodMk (hasDerivAt_id β₁)
      have hcomp := (hG_smooth.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt
        (f := fun t : ℝ ↦ (γ₁, t)) β₁ hcurve
      exact hcomp
    exact hd2.unique hd
  set L : ℝ →L[ℝ] ℝ := fderiv ℝ G (γ₁, β₁) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ
  have hL1_ne : L 1 ≠ 0 := by rw [hderiv_inr]; exact hD₂_pos.ne'
  have hL_apply : ∀ x : ℝ, L x = L 1 * x := fun x ↦ by
    have h := L.map_smul x (1 : ℝ)
    simp only [smul_eq_mul, mul_one] at h
    rw [h, mul_comm]
  have hif₂ : L.IsInvertible := by
    refine ⟨{
      toFun := L
      invFun := fun y ↦ (L 1)⁻¹ * y
      left_inv := fun x ↦ by dsimp only; rw [hL_apply x, inv_mul_cancel_left₀ hL1_ne]
      right_inv := fun y ↦ by
        dsimp only
        rw [hL_apply ((L 1)⁻¹ * y), mul_inv_cancel_left₀ hL1_ne]
      map_add' := L.map_add
      map_smul' := L.map_smul
      continuous_toFun := L.continuous
      continuous_invFun := continuous_const.mul continuous_id
    }, rfl⟩
  let ψ : ℝ → ℝ := hG_smooth.implicitFunction (by decide) hif₂
  have hψ_self : ψ γ₁ = β₁ := hG_smooth.implicitFunction_apply_self (by decide) hif₂
  have hψ_eq : ∀ᶠ γ in 𝓝 γ₁, G (γ, ψ γ) = G (γ₁, β₁) :=
    hG_smooth.eventually_apply_implicitFunction (by decide) hif₂
  have hψ_cont : ContinuousAt ψ γ₁ :=
    (hG_smooth.contDiffAt_implicitFunction (by decide) hif₂).continuousAt
  have hψ_mem : ∀ᶠ γ in 𝓝 γ₁, oneAndConst (ψ γ) γ ∈ Γ := by
    have ht : Filter.Tendsto (fun γ ↦ oneAndConst (n := n) (ψ γ) γ) (𝓝 γ₁)
        (𝓝 (oneAndConst (n := n) (ψ γ₁) γ₁)) := by
      have h1 : Filter.Tendsto (fun p : ℝ × ℝ ↦ oneAndConst (n := n) p.1 p.2)
          (𝓝 (ψ γ₁, γ₁)) (𝓝 (oneAndConst (n := n) (ψ γ₁) γ₁)) :=
        contDiff_oneAndConst.continuous.tendsto (ψ γ₁, γ₁)
      exact h1.comp (hψ_cont.prodMk_nhds continuousAt_id)
    rw [hψ_self] at ht
    exact ht ((cone_isOpen (op_cone hf)).mem_nhds hmem₁)
  filter_upwards [hψ_eq, hψ_mem] with γ hG_eq hmem_γ
  refine ⟨ψ γ, hmem_γ, ?_⟩
  change G (γ, ψ γ) = 1
  rw [hG_eq]
  exact hf₁

private lemma validSliceSet_convex {n : ℕ} [NeZero n] {Γ : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ} (hf : IsEllipticHessianOperator n Γ f)
    (hnd : NonDegenerateCone n Γ) :
    Convex ℝ (validSliceSet n Γ f) := by
  intro γ₁ ⟨β₁, hmem₁, hf₁⟩ γ₂ ⟨β₂, hmem₂, hf₂⟩ a b ha hb hab
  have hγ₁_pos : 0 < γ₁ := mem_cone_oneAndConst_pos_snd (op_cone hf) hnd hmem₁
  have hγ₂_pos : 0 < γ₂ := mem_cone_oneAndConst_pos_snd (op_cone hf) hnd hmem₂
  have hγ_pos : 0 < a * γ₁ + b * γ₂ := by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · simp only [zero_add] at hab; subst hab; simpa using hγ₂_pos
    · nlinarith
  have hcomb_eq : oneAndConst (n := n) (a * β₁ + b * β₂) (a * γ₁ + b * γ₂) =
      a • oneAndConst (n := n) β₁ γ₁ + b • oneAndConst (n := n) β₂ γ₂ := by
    ext j
    by_cases hj : j = 0
    · subst hj; simp
    · simp [hj]
  have hcomb_mem : oneAndConst (a * β₁ + b * β₂) (a * γ₁ + b * γ₂) ∈ Γ := by
    rw [hcomb_eq]
    exact cone_convex (op_cone hf) hmem₁ hmem₂ ha hb hab
  have hcomb_ge : 1 ≤ f (oneAndConst (a * β₁ + b * β₂) (a * γ₁ + b * γ₂)) := by
    rw [hcomb_eq]
    have hconc := (op_concaveOn hf).2 hmem₁ hmem₂ ha hb hab
    rw [hf₁, hf₂] at hconc
    simp only [smul_eq_mul, mul_one] at hconc
    linarith
  obtain ⟨β, _, hmem, hf_eq⟩ := exists_slice_between hf hγ_pos hcomb_mem hcomb_ge
  exact ⟨β, hmem, hf_eq⟩

private lemma validSliceSet_eq_Ioi {n : ℕ} [NeZero n] (hn : 2 ≤ n) {Γ : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ} {cStar : ℝ} (hf : IsEllipticHessianOperator n Γ f)
    (hnd : NonDegenerateCone n Γ) (hc : HasUnitDiagonalValue n Γ f cStar) :
    validSliceSet n Γ f = Set.Ioi (sliceThreshold n Γ f) := by
  have hopen := validSliceSet_isOpen hf
  have hconv := validSliceSet_convex hf hnd
  have hbdd : BddBelow (validSliceSet n Γ f) :=
    ⟨0, fun γ ⟨_, hmem, _⟩ ↦ le_of_lt (mem_cone_oneAndConst_pos_snd (op_cone hf) hnd hmem)⟩
  have hne : (validSliceSet n Γ f).Nonempty :=
    ⟨cStar, exists_slice_solution_of_ge hn hf hc le_rfl⟩
  ext γ
  constructor
  · intro hγ
    have hle : sliceThreshold n Γ f ≤ γ := csInf_le hbdd hγ
    refine lt_of_le_of_ne hle ?_
    intro heq
    rw [← heq] at hγ
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen (sliceThreshold n Γ f) hγ
    have hmem2 : sliceThreshold n Γ f - ε / 2 ∈ validSliceSet n Γ f := hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (by linarith)]
      linarith)
    have hle2 : sliceThreshold n Γ f ≤ sliceThreshold n Γ f - ε / 2 := csInf_le hbdd hmem2
    linarith
  · intro hγ
    obtain ⟨γ₁, hγ₁_mem, hγ₁_lt⟩ := exists_lt_of_csInf_lt hne hγ
    set γ₂ : ℝ := max γ cStar + 1
    have hγ₂_mem : γ₂ ∈ validSliceSet n Γ f :=
      exists_slice_solution_of_ge hn hf hc (by linarith [le_max_right γ cStar])
    exact hconv.ordConnected.out hγ₁_mem hγ₂_mem
      ⟨hγ₁_lt.le, by linarith [le_max_left γ cStar]⟩

/-- The threshold `γ₀` is non-negative (`0 ≤ γ₀`). -/
theorem sliceThreshold_nonneg {n : ℕ} [NeZero n] {Γ : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ} (hf : IsEllipticHessianOperator n Γ f)
    (hnd : NonDegenerateCone n Γ) :
    0 ≤ sliceThreshold n Γ f := by
  refine Real.sInf_nonneg fun γ hγ ↦ ?_
  rcases hγ with ⟨β, hmem, _⟩
  exact le_of_lt (mem_cone_oneAndConst_pos_snd (op_cone hf) hnd hmem)

/-- The threshold `γ₀` is strictly less than `c_*` (`γ₀ < c_*`). -/
theorem sliceThreshold_lt_cStar {n : ℕ} [NeZero n] (hn : 2 ≤ n) {Γ : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ} {cStar : ℝ} (hf : IsEllipticHessianOperator n Γ f)
    (hnd : NonDegenerateCone n Γ) (hc : HasUnitDiagonalValue n Γ f cStar) :
    sliceThreshold n Γ f < cStar := by
  rw [← Set.mem_Ioi, ← validSliceSet_eq_Ioi hn hf hnd hc]
  exact exists_slice_solution_of_ge hn hf hc le_rfl

/-- For every `γ > γ₀`, `(g(γ), γ, …, γ) ∈ Γ`. -/
theorem oneAndConst_sliceProfile_mem_cone {n : ℕ} [NeZero n] (hn : 2 ≤ n) {Γ : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ} {cStar : ℝ} (hf : IsEllipticHessianOperator n Γ f)
    (hnd : NonDegenerateCone n Γ) (hc : HasUnitDiagonalValue n Γ f cStar) {γ : ℝ}
    (hγ : sliceThreshold n Γ f < γ) :
    oneAndConst (sliceProfile n Γ f γ) γ ∈ Γ := by
  have hex : ∃ β : ℝ, oneAndConst β γ ∈ Γ ∧ f (oneAndConst β γ) = 1 := by
    change γ ∈ validSliceSet n Γ f
    rwa [validSliceSet_eq_Ioi hn hf hnd hc]
  exact (Classical.epsilon_spec hex).1

/-- For every `γ > γ₀`, `f(g(γ), γ, …, γ) = 1`. -/
theorem f_oneAndConst_sliceProfile {n : ℕ} [NeZero n] (hn : 2 ≤ n) {Γ : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ} {cStar : ℝ} (hf : IsEllipticHessianOperator n Γ f)
    (hnd : NonDegenerateCone n Γ) (hc : HasUnitDiagonalValue n Γ f cStar) {γ : ℝ}
    (hγ : sliceThreshold n Γ f < γ) :
    f (oneAndConst (sliceProfile n Γ f γ) γ) = 1 := by
  have hex : ∃ β : ℝ, oneAndConst β γ ∈ Γ ∧ f (oneAndConst β γ) = 1 := by
    change γ ∈ validSliceSet n Γ f
    rwa [validSliceSet_eq_Ioi hn hf hnd hc]
  exact (Classical.epsilon_spec hex).2

/-- Any `(β, γ, …, γ) ∈ Γ` with `f(β, γ, …, γ) = 1` satisfies `γ₀ < γ` and `β = g(γ)`. -/
theorem sliceProfile_unique {n : ℕ} [NeZero n] (hn : 2 ≤ n) {Γ : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ} {cStar : ℝ} (hf : IsEllipticHessianOperator n Γ f)
    (hnd : NonDegenerateCone n Γ) (hc : HasUnitDiagonalValue n Γ f cStar) {β γ : ℝ}
    (hmem : oneAndConst β γ ∈ Γ) (hf1 : f (oneAndConst β γ) = 1) :
    sliceThreshold n Γ f < γ ∧ β = sliceProfile n Γ f γ := by
  have hγ : sliceThreshold n Γ f < γ := by
    rw [← Set.mem_Ioi, ← validSliceSet_eq_Ioi hn hf hnd hc]
    exact ⟨β, hmem, hf1⟩
  refine ⟨hγ, ?_⟩
  have hmem_g := oneAndConst_sliceProfile_mem_cone hn hf hnd hc hγ
  have hf_g := f_oneAndConst_sliceProfile hn hf hnd hc hγ
  exact (strictMonoOn_f_fst hf γ).injOn hmem hmem_g (hf1.trans hf_g.symm)

/-- Lemma 2.2: on `{f(β, γ, …, γ) = 1} ∩ \overline{Γ}`, `(β, γ, …, γ) ∈ Γ`
if and only if `γ₀ < γ`. -/
theorem slice_mem_cone_iff {n : ℕ} [NeZero n] (hn : 2 ≤ n) {Γ : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ} {cStar : ℝ} (hf : IsEllipticHessianOperator n Γ f)
    (hnd : NonDegenerateCone n Γ) (hc : HasUnitDiagonalValue n Γ f cStar) {β γ : ℝ}
    (hmem_cl : oneAndConst β γ ∈ closure Γ) (hf1 : f (oneAndConst β γ) = 1) :
    oneAndConst β γ ∈ Γ ↔ sliceThreshold n Γ f < γ := by
  refine ⟨fun hmem ↦ (sliceProfile_unique hn hf hnd hc hmem hf1).1, fun _ ↦ ?_⟩
  by_contra hnot
  have hfr : oneAndConst β γ ∈ frontier Γ :=
    ⟨hmem_cl, by rwa [(cone_isOpen (op_cone hf)).interior_eq]⟩
  have hf0 : f (oneAndConst β γ) = 0 := op_frontier_zero hf hfr
  linarith

/-- Normalization `g(c_*) = c_*`. -/
theorem sliceProfile_cStar {n : ℕ} [NeZero n] (hn : 2 ≤ n) {Γ : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ} {cStar : ℝ} (hf : IsEllipticHessianOperator n Γ f)
    (hnd : NonDegenerateCone n Γ) (hc : HasUnitDiagonalValue n Γ f cStar) :
    sliceProfile n Γ f cStar = cStar := by
  have hmem : oneAndConst cStar cStar ∈ Γ := by simpa using hc.1
  have hf1 : f (oneAndConst cStar cStar) = 1 := by simpa using hc.2
  exact (sliceProfile_unique hn hf hnd hc hmem hf1).2.symm

/-- `g` is `C²` on `(γ₀, ∞)`. -/
theorem contDiffOn_sliceProfile {n : ℕ} [NeZero n] (hn : 2 ≤ n) {Γ : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ} {cStar : ℝ} (hf : IsEllipticHessianOperator n Γ f)
    (hnd : NonDegenerateCone n Γ) (hc : HasUnitDiagonalValue n Γ f cStar) :
    ContDiffOn ℝ 2 (sliceProfile n Γ f) (Set.Ioi (sliceThreshold n Γ f)) := by
  intro γ₁ hγ₁
  have hmem₁ := oneAndConst_sliceProfile_mem_cone hn hf hnd hc hγ₁
  let β₁ := sliceProfile n Γ f γ₁
  let G : ℝ × ℝ → ℝ := fun p ↦ f (oneAndConst p.2 p.1)
  have hG_smooth : ContDiffAt ℝ 2 G (γ₁, β₁) := by
    have hswap : ContDiff ℝ ⊤ (fun p : ℝ × ℝ ↦ oneAndConst (n := n) p.2 p.1) :=
      contDiff_oneAndConst.comp (contDiff_snd.prodMk contDiff_fst)
    exact (((op_contDiffOn hf).of_le (by simp)).contDiffAt
      ((cone_isOpen (op_cone hf)).mem_nhds hmem₁)).comp (γ₁, β₁) (hswap.of_le le_top).contDiffAt
  have hD₂_pos : 0 < fderiv ℝ f (oneAndConst β₁ γ₁) (Pi.single (0 : Fin n) (1 : ℝ)) :=
    op_mono hf 0 hmem₁
  have hderiv_inr : (fderiv ℝ G (γ₁, β₁) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ) 1 =
      fderiv ℝ f (oneAndConst β₁ γ₁) (Pi.single (0 : Fin n) (1 : ℝ)) := by
    have hd : HasDerivAt (fun t : ℝ ↦ G (γ₁, t))
        (fderiv ℝ f (oneAndConst β₁ γ₁) (Pi.single (0 : Fin n) (1 : ℝ))) β₁ :=
      hasDerivAt_f_oneAndConst_fst hf hmem₁
    have hd2 : HasDerivAt (fun t : ℝ ↦ G (γ₁, t))
        ((fderiv ℝ G (γ₁, β₁) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ) 1) β₁ := by
      have hcurve : HasDerivAt (fun t : ℝ ↦ (γ₁, t)) (0, 1) β₁ :=
        (hasDerivAt_const β₁ γ₁).prodMk (hasDerivAt_id β₁)
      have hcomp := (hG_smooth.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt
        (f := fun t : ℝ ↦ (γ₁, t)) β₁ hcurve
      exact hcomp
    exact hd2.unique hd
  set L : ℝ →L[ℝ] ℝ := fderiv ℝ G (γ₁, β₁) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ
  have hL1_ne : L 1 ≠ 0 := by rw [hderiv_inr]; exact hD₂_pos.ne'
  have hL_apply : ∀ x : ℝ, L x = L 1 * x := fun x ↦ by
    have h := L.map_smul x (1 : ℝ)
    simp only [smul_eq_mul, mul_one] at h
    rw [h, mul_comm]
  have hif₂ : L.IsInvertible := by
    refine ⟨{
      toFun := L
      invFun := fun y ↦ (L 1)⁻¹ * y
      left_inv := fun x ↦ by dsimp only; rw [hL_apply x, inv_mul_cancel_left₀ hL1_ne]
      right_inv := fun y ↦ by
        dsimp only
        rw [hL_apply ((L 1)⁻¹ * y), mul_inv_cancel_left₀ hL1_ne]
      map_add' := L.map_add
      map_smul' := L.map_smul
      continuous_toFun := L.continuous
      continuous_invFun := continuous_const.mul continuous_id
    }, rfl⟩
  let ψ : ℝ → ℝ := hG_smooth.implicitFunction (by decide) hif₂
  have hψ_self : ψ γ₁ = β₁ := hG_smooth.implicitFunction_apply_self (by decide) hif₂
  have hψ_eq : ∀ᶠ γ in 𝓝 γ₁, G (γ, ψ γ) = G (γ₁, β₁) :=
    hG_smooth.eventually_apply_implicitFunction (by decide) hif₂
  have hψ_cd : ContDiffAt ℝ 2 ψ γ₁ :=
    hG_smooth.contDiffAt_implicitFunction (by decide) hif₂
  have hψ_cont : ContinuousAt ψ γ₁ := hψ_cd.continuousAt
  have hψ_mem : ∀ᶠ γ in 𝓝 γ₁, oneAndConst (ψ γ) γ ∈ Γ := by
    have ht : Filter.Tendsto (fun γ ↦ oneAndConst (n := n) (ψ γ) γ) (𝓝 γ₁)
        (𝓝 (oneAndConst (n := n) (ψ γ₁) γ₁)) := by
      have h1 : Filter.Tendsto (fun p : ℝ × ℝ ↦ oneAndConst (n := n) p.1 p.2)
          (𝓝 (ψ γ₁, γ₁)) (𝓝 (oneAndConst (n := n) (ψ γ₁) γ₁)) :=
        contDiff_oneAndConst.continuous.tendsto (ψ γ₁, γ₁)
      exact h1.comp (hψ_cont.prodMk_nhds continuousAt_id)
    rw [hψ_self] at ht
    exact ht ((cone_isOpen (op_cone hf)).mem_nhds hmem₁)
  have hev : ψ =ᶠ[𝓝 γ₁] sliceProfile n Γ f := by
    filter_upwards [hψ_eq, hψ_mem] with γ hG_eq hmem_γ
    have hf1_γ : f (oneAndConst (ψ γ) γ) = 1 := by
      change G (γ, ψ γ) = 1
      rw [hG_eq]
      exact f_oneAndConst_sliceProfile hn hf hnd hc hγ₁
    exact (sliceProfile_unique hn hf hnd hc hmem_γ hf1_γ).2
  exact (ContDiffAt.congr_of_eventuallyEq hψ_cd hev.symm).contDiffWithinAt

private lemma deriv_sliceProfile_formula {n : ℕ} [NeZero n] (hn : 2 ≤ n) {Γ : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ} {cStar : ℝ} (hf : IsEllipticHessianOperator n Γ f)
    (hnd : NonDegenerateCone n Γ) (hc : HasUnitDiagonalValue n Γ f cStar) {γ : ℝ}
    (hγ : sliceThreshold n Γ f < γ) :
    deriv (sliceProfile n Γ f) γ =
      -(fderiv ℝ f (oneAndConst (sliceProfile n Γ f γ) γ) (oneAndConst (0 : ℝ) (1 : ℝ))) /
        (fderiv ℝ f (oneAndConst (sliceProfile n Γ f γ) γ) (Pi.single (0 : Fin n) (1 : ℝ))) := by
  have hmem := oneAndConst_sliceProfile_mem_cone hn hf hnd hc hγ
  have hg_diff : DifferentiableAt ℝ (sliceProfile n Γ f) γ :=
    ((contDiffOn_sliceProfile hn hf hnd hc).differentiableOn (by decide)).differentiableAt
      (isOpen_Ioi.mem_nhds hγ)
  have hcurve_deriv : HasDerivAt (fun s : ℝ ↦ oneAndConst (sliceProfile n Γ f s) s)
      ((deriv (sliceProfile n Γ f) γ) • Pi.single (0 : Fin n) (1 : ℝ) +
        oneAndConst (0 : ℝ) (1 : ℝ)) γ := by
    rw [hasDerivAt_pi]
    intro j
    by_cases hj : j = 0
    · subst hj
      simpa [oneAndConst_def] using hg_diff.hasDerivAt
    · simpa [oneAndConst_def, hj] using hasDerivAt_id' γ
  have hf_diff : DifferentiableAt ℝ f (oneAndConst (sliceProfile n Γ f γ) γ) :=
    ((op_contDiffOn hf).differentiableOn (by simp)).differentiableAt
      ((cone_isOpen (op_cone hf)).mem_nhds hmem)
  have hcomp_deriv : HasDerivAt (fun s : ℝ ↦ f (oneAndConst (sliceProfile n Γ f s) s))
      (fderiv ℝ f (oneAndConst (sliceProfile n Γ f γ) γ)
        ((deriv (sliceProfile n Γ f) γ) • Pi.single (0 : Fin n) (1 : ℝ) +
          oneAndConst (0 : ℝ) (1 : ℝ))) γ :=
    hf_diff.hasFDerivAt.comp_hasDerivAt
      (f := fun s : ℝ ↦ oneAndConst (sliceProfile n Γ f s) s) γ hcurve_deriv
  have hconst_ev : (fun s : ℝ ↦ f (oneAndConst (sliceProfile n Γ f s) s)) =ᶠ[𝓝 γ]
      fun _ ↦ (1 : ℝ) := by
    filter_upwards [isOpen_Ioi.mem_nhds hγ] with s hs
    exact f_oneAndConst_sliceProfile hn hf hnd hc hs
  have hzero : fderiv ℝ f (oneAndConst (sliceProfile n Γ f γ) γ)
      ((deriv (sliceProfile n Γ f) γ) • Pi.single (0 : Fin n) (1 : ℝ) +
        oneAndConst (0 : ℝ) (1 : ℝ)) = 0 := by
    rw [← hcomp_deriv.deriv, hconst_ev.deriv_eq, deriv_const]
  rw [map_add, map_smul, smul_eq_mul] at hzero
  have hA_ne : fderiv ℝ f (oneAndConst (sliceProfile n Γ f γ) γ)
      (Pi.single (0 : Fin n) (1 : ℝ)) ≠ 0 :=
    (op_mono hf 0 hmem).ne'
  field_simp [hA_ne]
  linarith

/-- `g'(γ) < 0` on `(γ₀, ∞)` (`\eqref{gprime}`). -/
theorem deriv_sliceProfile_neg {n : ℕ} [NeZero n] (hn : 2 ≤ n) {Γ : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ} {cStar : ℝ} (hf : IsEllipticHessianOperator n Γ f)
    (hnd : NonDegenerateCone n Γ) (hc : HasUnitDiagonalValue n Γ f cStar) {γ : ℝ}
    (hγ : sliceThreshold n Γ f < γ) :
    deriv (sliceProfile n Γ f) γ < 0 := by
  rw [deriv_sliceProfile_formula hn hf hnd hc hγ]
  have hmem := oneAndConst_sliceProfile_mem_cone hn hf hnd hc hγ
  have hA := op_mono hf 0 hmem
  have hB := fderiv_oneAndConst_zero_one_pos hn hf hmem
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hB) hA

/-- Slope at the unit diagonal point: `g'(c_*) = 1 - n` (`\eqref{gc*}`). -/
theorem deriv_sliceProfile_cStar {n : ℕ} [NeZero n] (hn : 2 ≤ n) {Γ : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ} {cStar : ℝ} (hf : IsEllipticHessianOperator n Γ f)
    (hnd : NonDegenerateCone n Γ) (hc : HasUnitDiagonalValue n Γ f cStar) :
    deriv (sliceProfile n Γ f) cStar = 1 - (n : ℝ) := by
  have hγ_c := sliceThreshold_lt_cStar hn hf hnd hc
  rw [deriv_sliceProfile_formula hn hf hnd hc hγ_c, sliceProfile_cStar hn hf hnd hc]
  have hdiag : oneAndConst cStar cStar = fun _ : Fin n ↦ cStar := oneAndConst_same cStar
  rw [hdiag]
  have hmem_c : (fun _ : Fin n ↦ cStar) ∈ Γ := hc.1
  have hdecomp : oneAndConst (0 : ℝ) (1 : ℝ) =
      ∑ j ∈ Finset.univ.erase (0 : Fin n), Pi.single j (1 : ℝ) := by
    ext k
    rw [Finset.sum_apply]
    by_cases hk : k = 0
    · subst hk; simp
    · rw [oneAndConst_of_ne hk, Finset.sum_eq_single k]
      · simp
      · intro b _ hbk; simp [Ne.symm hbk]
      · intro hk_not; exfalso; exact hk_not (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)
  have hpartial_eq : ∀ j : Fin n,
      fderiv ℝ f (fun _ ↦ cStar) (Pi.single j (1 : ℝ)) =
        fderiv ℝ f (fun _ ↦ cStar) (Pi.single (0 : Fin n) (1 : ℝ)) := by
    intro j
    let σ : Equiv.Perm (Fin n) := Equiv.swap 0 j
    let Lσ : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
      (LinearEquiv.funCongrLeft ℝ ℝ σ).toContinuousLinearEquiv.toContinuousLinearMap
    have hf_diff : DifferentiableAt ℝ f (fun _ : Fin n ↦ cStar) :=
      ((op_contDiffOn hf).differentiableOn (by simp)).differentiableAt
        ((cone_isOpen (op_cone hf)).mem_nhds hmem_c)
    have hcomp : HasFDerivAt (fun x : Fin n → ℝ ↦ f (Lσ x))
        ((fderiv ℝ f (fun _ ↦ cStar)).comp Lσ) (fun _ ↦ cStar) :=
      hf_diff.hasFDerivAt.comp (fun _ : Fin n ↦ cStar) Lσ.hasFDerivAt
    have hev : (fun x : Fin n → ℝ ↦ f (Lσ x)) =ᶠ[𝓝 (fun _ ↦ cStar)] f := by
      filter_upwards [(cone_isOpen (op_cone hf)).mem_nhds hmem_c] with x hx
      exact op_symm hf (subset_closure hx)
    have hfderiv_eq : (fderiv ℝ f (fun _ ↦ cStar)).comp Lσ = fderiv ℝ f (fun _ ↦ cStar) := by
      have h1 := hcomp.fderiv
      rw [hev.fderiv_eq] at h1
      exact h1.symm
    have hsingle : Lσ (Pi.single j (1 : ℝ)) = Pi.single (0 : Fin n) (1 : ℝ) := by
      ext k
      simp only [Lσ, ContinuousLinearEquiv.coe_coe, σ, Pi.single_apply]
      by_cases hk : k = 0
      · subst hk; simp
      · have hsw : Equiv.swap (0 : Fin n) j k ≠ j := by
          intro h; apply hk; simpa using Equiv.swap_apply_eq_iff.mp h
        simp [hk, hsw]
    have hap := DFunLike.congr_fun hfderiv_eq (Pi.single j (1 : ℝ))
    simpa [hsingle] using hap.symm
  rw [hdecomp, map_sum]
  have hsum : ∑ j ∈ Finset.univ.erase (0 : Fin n),
      fderiv ℝ f (fun _ ↦ cStar) (Pi.single j (1 : ℝ)) =
      ((n - 1 : ℕ) : ℝ) * fderiv ℝ f (fun _ ↦ cStar) (Pi.single (0 : Fin n) (1 : ℝ)) := by
    rw [Finset.sum_congr rfl (fun j _ ↦ hpartial_eq j), Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  rw [hsum]
  have hA_ne : fderiv ℝ f (fun _ ↦ cStar) (Pi.single (0 : Fin n) (1 : ℝ)) ≠ 0 :=
    (op_mono hf 0 hmem_c).ne'
  rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  field_simp [hA_ne]
  ring

/-- `g` is convex on `(γ₀, ∞)` (`\eqref{gconvex}`). -/
theorem convexOn_sliceProfile {n : ℕ} [NeZero n] (hn : 2 ≤ n) {Γ : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ} {cStar : ℝ} (hf : IsEllipticHessianOperator n Γ f)
    (hnd : NonDegenerateCone n Γ) (hc : HasUnitDiagonalValue n Γ f cStar) :
    ConvexOn ℝ (Set.Ioi (sliceThreshold n Γ f)) (sliceProfile n Γ f) := by
  refine ⟨convex_Ioi _, fun γ₁ hγ₁ γ₂ hγ₂ a b ha hb hab ↦ ?_⟩
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp only [zero_add] at hab; subst hab; simp
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simp only [add_zero] at hab; subst hab; simp
  have hγ_mem : a * γ₁ + b * γ₂ ∈ Set.Ioi (sliceThreshold n Γ f) :=
    (convex_Ioi _) hγ₁ hγ₂ ha hb hab
  have hmem₁ := oneAndConst_sliceProfile_mem_cone hn hf hnd hc hγ₁
  have hmem₂ := oneAndConst_sliceProfile_mem_cone hn hf hnd hc hγ₂
  have hf₁ := f_oneAndConst_sliceProfile hn hf hnd hc hγ₁
  have hf₂ := f_oneAndConst_sliceProfile hn hf hnd hc hγ₂
  set β_mid : ℝ := a * sliceProfile n Γ f γ₁ + b * sliceProfile n Γ f γ₂
  set γ_mid : ℝ := a * γ₁ + b * γ₂
  have hcomb_eq : oneAndConst (n := n) β_mid γ_mid =
      a • oneAndConst (n := n) (sliceProfile n Γ f γ₁) γ₁ +
        b • oneAndConst (n := n) (sliceProfile n Γ f γ₂) γ₂ := by
    ext j
    by_cases hj : j = 0
    · subst hj; simp [β_mid]
    · simp [hj, γ_mid]
  have hcomb_mem : oneAndConst β_mid γ_mid ∈ Γ := by
    rw [hcomb_eq]
    exact cone_convex (op_cone hf) hmem₁ hmem₂ ha hb hab
  have hcomb_ge : 1 ≤ f (oneAndConst β_mid γ_mid) := by
    rw [hcomb_eq]
    have hconc := (op_concaveOn hf).2 hmem₁ hmem₂ ha hb hab
    rw [hf₁, hf₂] at hconc
    simp only [smul_eq_mul, mul_one] at hconc
    linarith
  have hγ_pos : 0 < γ_mid :=
    lt_of_le_of_lt (sliceThreshold_nonneg hf hnd) hγ_mem
  obtain ⟨β, hβ_le, hmem, hf_eq⟩ := exists_slice_between hf hγ_pos hcomb_mem hcomb_ge
  have hβ_eq : β = sliceProfile n Γ f γ_mid :=
    (sliceProfile_unique hn hf hnd hc hmem hf_eq).2
  change sliceProfile n Γ f γ_mid ≤ β_mid
  linarith

/-- For `γ > c_*`, `1 - n ≤ g'(γ)` (`\eqref{j2}`). -/
theorem deriv_sliceProfile_ge_one_sub_n {n : ℕ} [NeZero n] (hn : 2 ≤ n) {Γ : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ} {cStar : ℝ} (hf : IsEllipticHessianOperator n Γ f)
    (hnd : NonDegenerateCone n Γ) (hc : HasUnitDiagonalValue n Γ f cStar) {γ : ℝ}
    (hγ : cStar < γ) :
    1 - (n : ℝ) ≤ deriv (sliceProfile n Γ f) γ := by
  have hconv := convexOn_sliceProfile hn hf hnd hc
  have hdiff : ∀ x ∈ Set.Ioi (sliceThreshold n Γ f),
      DifferentiableAt ℝ (sliceProfile n Γ f) x := fun x hx ↦
    ((contDiffOn_sliceProfile hn hf hnd hc).differentiableOn (by decide)).differentiableAt
      (isOpen_Ioi.mem_nhds hx)
  have hmono := hconv.monotoneOn_deriv hdiff
  have hc_mem : cStar ∈ Set.Ioi (sliceThreshold n Γ f) := sliceThreshold_lt_cStar hn hf hnd hc
  have hγ_mem : γ ∈ Set.Ioi (sliceThreshold n Γ f) := hc_mem.trans hγ
  rw [← deriv_sliceProfile_cStar hn hf hnd hc]
  exact hmono hc_mem hγ_mem hγ.le

/-- For `γ₀ < γ ≤ c_*`, `g'(γ) ≤ 1 - n`. -/
theorem deriv_sliceProfile_le_one_sub_n {n : ℕ} [NeZero n] (hn : 2 ≤ n) {Γ : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ} {cStar : ℝ} (hf : IsEllipticHessianOperator n Γ f)
    (hnd : NonDegenerateCone n Γ) (hc : HasUnitDiagonalValue n Γ f cStar) {γ : ℝ}
    (hγ0 : sliceThreshold n Γ f < γ) (hγ : γ ≤ cStar) :
    deriv (sliceProfile n Γ f) γ ≤ 1 - (n : ℝ) := by
  have hconv := convexOn_sliceProfile hn hf hnd hc
  have hdiff : ∀ x ∈ Set.Ioi (sliceThreshold n Γ f),
      DifferentiableAt ℝ (sliceProfile n Γ f) x := fun x hx ↦
    ((contDiffOn_sliceProfile hn hf hnd hc).differentiableOn (by decide)).differentiableAt
      (isOpen_Ioi.mem_nhds hx)
  have hmono := hconv.monotoneOn_deriv hdiff
  have hc_mem : cStar ∈ Set.Ioi (sliceThreshold n Γ f) := sliceThreshold_lt_cStar hn hf hnd hc
  rw [← deriv_sliceProfile_cStar hn hf hnd hc]
  exact hmono hγ0 hc_mem hγ

/-- Lower bound `g(γ) > (1 - n) γ` on `(γ₀, ∞)` (`\eqref{j1}`). -/
theorem sliceProfile_gt_one_sub_n_mul {n : ℕ} [NeZero n] (hn : 2 ≤ n) {Γ : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ} {cStar : ℝ} (hf : IsEllipticHessianOperator n Γ f)
    (hnd : NonDegenerateCone n Γ) (hc : HasUnitDiagonalValue n Γ f cStar) {γ : ℝ}
    (hγ : sliceThreshold n Γ f < γ) :
    (1 - (n : ℝ)) * γ < sliceProfile n Γ f γ := by
  have hmem := oneAndConst_sliceProfile_mem_cone hn hf hnd hc hγ
  have htrace := cone_trace_pos (op_cone hf) hmem
  change 0 < ∑ j : Fin n, oneAndConst (sliceProfile n Γ f γ) γ j at htrace
  rw [sum_oneAndConst, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at htrace
  linarith

/-- Blow-up `lim_{γ → γ₀⁺} g(γ) = +∞`. -/
theorem tendsto_sliceProfile_atTop_nhdsGT {n : ℕ} [NeZero n] (hn : 2 ≤ n) {Γ : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → ℝ} {cStar : ℝ} (hf : IsEllipticHessianOperator n Γ f)
    (hnd : NonDegenerateCone n Γ) (hc : HasUnitDiagonalValue n Γ f cStar) :
    Filter.Tendsto (sliceProfile n Γ f) (𝓝[>] (sliceThreshold n Γ f)) Filter.atTop := by
  set γ₀ : ℝ := sliceThreshold n Γ f
  have hanti : AntitoneOn (sliceProfile n Γ f) (Set.Ioi γ₀) := by
    refine (strictAntiOn_of_deriv_neg (convex_Ioi γ₀)
      ((contDiffOn_sliceProfile hn hf hnd hc).continuousOn) fun x hx ↦ ?_).antitoneOn
    rw [isOpen_Ioi.interior_eq] at hx
    exact deriv_sliceProfile_neg hn hf hnd hc hx
  have hunbdd : ∀ M : ℝ, ∃ γ₁ ∈ Set.Ioi γ₀, M ≤ sliceProfile n Γ f γ₁ := by
    intro M
    by_contra hbdd
    push Not at hbdd
    have hc_gt : γ₀ < cStar := sliceThreshold_lt_cStar hn hf hnd hc
    let seq : ℕ → ℝ := fun k ↦ γ₀ + (cStar - γ₀) / ((k : ℝ) + 2)
    have hseq_gt : ∀ k : ℕ, γ₀ < seq k := fun k ↦ by
      dsimp [seq]
      have : 0 < (cStar - γ₀) / ((k : ℝ) + 2) := div_pos (by linarith) (by positivity)
      linarith
    have hseq_lt : ∀ k : ℕ, seq k < cStar := fun k ↦ by
      dsimp [seq]
      have hk : (1 : ℝ) < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hdiv : (cStar - γ₀) / ((k : ℝ) + 2) < cStar - γ₀ :=
        div_lt_self (by linarith) hk
      linarith
    have hseq_tendsto : Filter.Tendsto seq Filter.atTop (𝓝 γ₀) := by
      have h1 : Filter.Tendsto (fun k : ℕ ↦ (cStar - γ₀) / ((k : ℝ) + 2)) Filter.atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (Filter.tendsto_atTop_add_const_right Filter.atTop 2 tendsto_natCast_atTop_atTop)
      simpa [seq] using tendsto_const_nhds.add h1
    have hbox : ∀ k : ℕ, sliceProfile n Γ f (seq k) ∈ Set.Icc cStar M := fun k ↦ by
      refine ⟨?_, (hbdd (seq k) (hseq_gt k)).le⟩
      rw [← sliceProfile_cStar hn hf hnd hc]
      exact hanti (hseq_gt k) hc_gt (hseq_lt k).le
    obtain ⟨β_lim, _, φ, hφ_mono, hβ_tendsto⟩ := isCompact_Icc.tendsto_subseq hbox
    have hseq_φ : Filter.Tendsto (fun k ↦ seq (φ k)) Filter.atTop (𝓝 γ₀) :=
      hseq_tendsto.comp hφ_mono.tendsto_atTop
    have hlam_tendsto : Filter.Tendsto
        (fun k ↦ oneAndConst (n := n) (sliceProfile n Γ f (seq (φ k))) (seq (φ k)))
        Filter.atTop (𝓝 (oneAndConst (n := n) β_lim γ₀)) := by
      have h1 : Filter.Tendsto (fun p : ℝ × ℝ ↦ oneAndConst (n := n) p.1 p.2)
          (𝓝 (β_lim, γ₀)) (𝓝 (oneAndConst (n := n) β_lim γ₀)) :=
        contDiff_oneAndConst.continuous.tendsto (β_lim, γ₀)
      exact h1.comp (hβ_tendsto.prodMk_nhds hseq_φ)
    have hlim_cl : oneAndConst β_lim γ₀ ∈ closure Γ :=
      mem_closure_of_tendsto hlam_tendsto (Filter.Eventually.of_forall fun k ↦
        oneAndConst_sliceProfile_mem_cone hn hf hnd hc (hseq_gt (φ k)))
    have hf_lim : f (oneAndConst β_lim γ₀) = 1 := by
      have hft := ((op_continuousOn hf).continuousWithinAt hlim_cl).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlam_tendsto
          (Filter.Eventually.of_forall fun k ↦
            subset_closure (oneAndConst_sliceProfile_mem_cone hn hf hnd hc (hseq_gt (φ k)))))
      have hconst : (f ∘ fun k ↦ oneAndConst (sliceProfile n Γ f (seq (φ k))) (seq (φ k))) =
          fun _ : ℕ ↦ (1 : ℝ) := by
        ext k
        exact f_oneAndConst_sliceProfile hn hf hnd hc (hseq_gt (φ k))
      rw [hconst] at hft
      exact (tendsto_const_nhds_iff.mp hft).symm
    have hnot_in : oneAndConst β_lim γ₀ ∉ Γ := by
      intro hmem
      have hgt := (sliceProfile_unique hn hf hnd hc hmem hf_lim).1
      exact lt_irrefl γ₀ hgt
    have hfr : oneAndConst β_lim γ₀ ∈ frontier Γ :=
      ⟨hlim_cl, by rwa [(cone_isOpen (op_cone hf)).interior_eq]⟩
    have hf0 : f (oneAndConst β_lim γ₀) = 0 := op_frontier_zero hf hfr
    linarith
  rw [Filter.tendsto_atTop]
  intro M
  obtain ⟨γ₁, hγ₁, hM⟩ := hunbdd M
  filter_upwards [Ioo_mem_nhdsGT hγ₁] with γ hγ
  exact hM.trans (hanti hγ.1 hγ₁ hγ.2.le)

end Papers.arxiv_2206_09095
