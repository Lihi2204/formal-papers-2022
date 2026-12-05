module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Huibin Chang, Li Yang, Stefano Marchesini, "Fast Iterative Algorithms for Blind Phase Retrieval: A
survey", arXiv:2211.06619 (v1), https://arxiv.org/abs/2211.06619. Original paper copyright (c)
2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2211_06619.BilinearOperators

/-!
# FROG, Convolutional Phase Retrieval, Feasibility/Ambiguities, Coded Ptychography, and Witnesses

This module completes the bilinear forward-model formalization of Chang–Yang–Marchesini
(arXiv:2211.06619v1, Sections 2.1, 3.7, 4.2.2, and 5) building on `BilinearOperators`:

1. **Case III (FROG and SHG-FROG)**: cyclic-shift patch realization on `ZMod L`, stacked FROG
   bilinear operator `frogOp`, quadratic SHG-FROG map `shgFrogOp`, linear slices
   `frogAw`/`frogAu`, and exact adjoint and normal-operator formulas (`frogAw_adjoint`,
   `frogAu_adjoint`, `frogAw_normal`, `frogAu_normal`).
2. **Case IV (Convolutional Phase Retrieval) & Erratum 1**: cyclic convolution `convOp`,
   Fourier-domain convolutional map `fourierConvOp`, Parseval norm-squared equivalence
   `norm_sq_fourierConvOp_eq`, conjugate reflection `conjReflect`, repaired exact adjoint and
   normal operators (`convAw_adjoint`, `convAu_adjoint`, `convAw_normal`, `convAu_normal`,
   `fourierConvAw_adjoint`, `fourierConvAu_adjoint`, `fourierConvAw_normal`,
   `fourierConvAu_normal`), and concrete `ZMod 3` counterexamples refuting the unreflected
   formulas (`erratum1_*`).
3. **General PR/BPR Feasibility & Ambiguities**: nonblind PR feasibility (`IsPRSolution`,
   `IsLinearPRSolution`), blind PR feasibility (`IsBPRSolution`), compatibility with ptychography,
   global complex scaling and phase ambiguities, and raster-scan periodic ambiguities for both
   Case I ptychography (`ptychoOp_periodic_ambiguity`) and FROG (`frogOp_periodic_ambiguity`,
   `frogOp_periodic_ambiguity_witness`).
4. **Section 5 Parallel Coded Ptychography**: double-convolution coded ptychography operator
   `codedPtychoOp`, bilinear map `codedPtychoBilinear`, linear slices `codedPtychoAw` and
   `codedPtychoAu`, and exact Hilbert-space adjoints (`codedPtychoAw_adjoint`,
   `codedPtychoAu_adjoint`).
5. **Concrete Non-Degenerate Witnesses**: 3-frame overlapping scan on `ZMod 4` (`witnessPatch`,
   `probeWitness`, `probeWitness4`, `sampleWitness`), nonzero forward witnesses across Cases I–IV
   (`ptychoOp_witness_ne_zero`, `fourierPtychoOp_witness_ne_zero`, `frogOp_witness_ne_zero`,
   `convOp_witness_ne_zero`), and strictly positive overlap illumination
   (`witness_overlap_illumination_pos`).

## Main declarations

* Case III: `Papers.arxiv_2211_06619.frogFrame`, `frogOp`, `shgFrogOp`, `frogAw`, `frogAu`,
  `frogAw_adjoint`, `frogAu_adjoint`, `frogAw_normal`, `frogAu_normal`.
* Case IV & Erratum 1: `conjReflect`, `convOp`, `fourierConvOp`, `norm_sq_fourierConvOp_eq`,
  `convAw_adjoint`, `convAu_adjoint`, `fourierConvAw_adjoint`, `fourierConvAu_adjoint`,
  `erratum1_conv_adjoint_counterexample`, `erratum1_conv_normal_counterexample`,
  `erratum1_fourierConv_adjoint_counterexample`.
* Feasibility & ambiguities: `IsPRSolution`, `IsLinearPRSolution`, `isPRSolution_witness`,
  `IsBPRSolution`, `ptychoOp_periodic_ambiguity`, `frogOp_periodic_ambiguity`,
  `frogOp_periodic_ambiguity_witness`.
* Coded ptychography: `codedPtychoOp`, `codedPtychoAw`, `codedPtychoAu`,
  `codedPtychoAw_adjoint`, `codedPtychoAu_adjoint`.
* Witnesses: `witnessPatch`, `probeWitness`, `probeWitness4`, `sampleWitness`,
  `ptychoOp_witness_ne_zero`, `fourierPtychoOp_witness_ne_zero`, `frogOp_witness_ne_zero`,
  `convOp_witness_ne_zero`.
-/

public section

namespace Papers.arxiv_2211_06619

open scoped BigOperators InnerProductSpace Matrix NNReal

private lemma inner_linearIsometryEquiv_left {E E' : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [NormedAddCommGroup E'] [InnerProductSpace ℂ E']
    (F : E ≃ₗᵢ[ℂ] E') (x : E) (y : E') :
    ⟪F x, y⟫_ℂ = ⟪x, F.symm y⟫_ℂ := by
  simpa only [LinearIsometryEquiv.apply_symm_apply] using F.inner_map_map x (F.symm y)

private lemma sum_zmod2 (f : ZMod 2 → ℂ) : ∑ t : ZMod 2, f t = f 0 + f 1 := by
  have h : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [h, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]

private lemma sum_zmod3 (f : ZMod 3 → ℂ) : ∑ t : ZMod 3, f t = f 0 + f 1 + f 2 := by
  have h : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
  rw [h, Finset.sum_insert (by decide), Finset.sum_pair (by decide : (1 : ZMod 3) ≠ 2), add_assoc]

private lemma sum_zmod4 (f : ZMod 4 → ℂ) : ∑ t : ZMod 4, f t = f 0 + f 1 + f 2 + f 3 := by
  have h : (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} := by decide
  rw [h, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_pair (by decide : (2 : ZMod 4) ≠ 3), add_assoc, add_assoc]

/-! ### 6. Case III: FROG and SHG-FROG -/

section CaseIIIDefs

variable {L : ℕ} [NeZero L] {ιJ : Type*}

/-- Cyclic translation `t ↦ t - m` on `EuclideanSpace ℂ (ZMod L)` equals `patchCLM (· - m)`. -/
theorem patchCLM_sub_eq_cyclicTranslate (m : ZMod L) (u : EuclideanSpace ℂ (ZMod L)) :
    WithLp.ofLp (patchCLM (fun t : ZMod L ↦ t - m) u) =
      ZMod.cyclicTranslate m (WithLp.ofLp u) := by
  ext t; rw [ZMod.cyclicTranslate_apply]; exact patchCLM_apply (fun t : ZMod L ↦ t - m) u t

/-- The adjoint of cyclic translation `t ↦ t - m` is cyclic translation by `-m` (`t ↦ t + m`). -/
theorem patchAdjCLM_sub_eq_translate_neg (m : ZMod L) (v : EuclideanSpace ℂ (ZMod L)) :
    patchAdjCLM (fun t : ZMod L ↦ t - m) v = patchCLM (fun t : ZMod L ↦ t + m) v := by
  ext k
  have h := patchAdjCLM_apply_of_injective (sub_left_injective (b := m)) v (k + m)
  rw [patchCLM_apply]
  simpa only [add_sub_cancel_right] using h

/-- Real-valued adjoint of cyclic translation `t ↦ t - m` shifts by `+m`. -/
theorem realPatchAdj_sub_apply (m : ZMod L) (r : ZMod L → ℝ) (k : ZMod L) :
    realPatchAdj (fun t : ZMod L ↦ t - m) r k = r (k + m) := by
  rw [realPatchAdj_apply, Finset.sum_eq_single (k + m)]
  · intro t ht htk; exact absurd (eq_add_of_sub_eq (Finset.mem_filter.mp ht).2) htk
  · intro hmem
    have h : k + m ∈ Finset.univ.filter (fun t : ZMod L ↦ t - m = k) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, add_sub_cancel_right k m⟩
    exact absurd h hmem

/-- Frame `j` of the Case III (FROG) bilinear operator on `ZMod L`:
$\mathcal{A}_j(w, u) = \mathcal{F}(w \circ \mathcal{T}_{s_j} u)$. -/
noncomputable def frogFrame (s : ιJ → ZMod L) (j : ιJ)
    (w u : EuclideanSpace ℂ (ZMod L)) : EuclideanSpace ℂ (ZMod L) :=
  ptychoFrame (ZMod.unitaryDFT L) (fun j t ↦ t - s j) j w u

/-- Definitional formula for `frogFrame` in terms of `ZMod.unitaryDFT` and `ZMod.cyclicTranslate`.
-/
theorem frogFrame_def (s : ιJ → ZMod L) (j : ιJ) (w u : EuclideanSpace ℂ (ZMod L)) :
    frogFrame s j w u =
      ZMod.unitaryDFT L
        (hadamard w (WithLp.toLp 2 (ZMod.cyclicTranslate (s j) (WithLp.ofLp u)))) := by
  rw [frogFrame, ptychoFrame_def]
  congr 2
  rw [← patchCLM_sub_eq_cyclicTranslate, WithLp.toLp_ofLp]

/-- Stacked Case III (FROG) bilinear operator $\mathcal{A}(w, u)$. -/
noncomputable def frogOp (s : ιJ → ZMod L) (w u : EuclideanSpace ℂ (ZMod L)) :
    EuclideanSpace ℂ (ιJ × ZMod L) :=
  ptychoOp (ZMod.unitaryDFT L) (fun j t ↦ t - s j) w u

theorem frogOp_def (s : ιJ → ZMod L) (w u : EuclideanSpace ℂ (ZMod L)) :
    frogOp s w u = ptychoOp (ZMod.unitaryDFT L) (fun j t ↦ t - s j) w u := by rfl

@[simp, grind =] theorem frameOf_frogOp (s : ιJ → ZMod L) (w u : EuclideanSpace ℂ (ZMod L))
    (j : ιJ) : frameOf (frogOp s w u) j = frogFrame s j w u := by
  rw [frogOp_def, frameOf_ptychoOp]; rfl

/-- SHG-FROG quadratic forward map $u \mapsto \mathcal{A}(u, u)$ where gate equals signal. -/
noncomputable def shgFrogOp (s : ιJ → ZMod L) (u : EuclideanSpace ℂ (ZMod L)) :
    EuclideanSpace ℂ (ιJ × ZMod L) := frogOp s u u

theorem shgFrogOp_def (s : ιJ → ZMod L) (u : EuclideanSpace ℂ (ZMod L)) :
    shgFrogOp s u = frogOp s u u := by rfl

@[simp, grind =] theorem frameOf_shgFrogOp (s : ιJ → ZMod L) (u : EuclideanSpace ℂ (ZMod L))
    (j : ιJ) : frameOf (shgFrogOp s u) j = frogFrame s j u u := by
  rw [shgFrogOp_def, frameOf_frogOp]

end CaseIIIDefs

section CaseIII

variable {L : ℕ} [NeZero L] {ιJ : Type*} [Fintype ιJ]

/-- Fixed-gate linear slice $A_w$ for Case III FROG. -/
noncomputable def frogAw (s : ιJ → ZMod L) (w : EuclideanSpace ℂ (ZMod L)) :
    EuclideanSpace ℂ (ZMod L) →L[ℂ] EuclideanSpace ℂ (ιJ × ZMod L) :=
  ptychoAw (ZMod.unitaryDFT L) (fun j t ↦ t - s j) w

@[simp, grind =] theorem frogAw_apply (s : ιJ → ZMod L) (w u : EuclideanSpace ℂ (ZMod L)) :
    frogAw s w u = frogOp s w u := by rw [frogAw, ptychoAw_apply, frogOp_def]

/-- Fixed-signal linear slice $A_u$ for Case III FROG. -/
noncomputable def frogAu (s : ιJ → ZMod L) (u : EuclideanSpace ℂ (ZMod L)) :
    EuclideanSpace ℂ (ZMod L) →L[ℂ] EuclideanSpace ℂ (ιJ × ZMod L) :=
  ptychoAu (ZMod.unitaryDFT L) (fun j t ↦ t - s j) u

@[simp, grind =] theorem frogAu_apply (s : ιJ → ZMod L) (u w : EuclideanSpace ℂ (ZMod L)) :
    frogAu s u w = frogOp s w u := by rw [frogAu, ptychoAu_apply, frogOp_def]

/-- Exact adjoint of $A_w$ for Case III FROG:
$A_w^* z = \sum_j \mathcal{T}_{s_j}^T (\overline{w} \circ \mathcal{F}^{-1} z_j)$. -/
theorem frogAw_adjoint (s : ιJ → ZMod L) (w : EuclideanSpace ℂ (ZMod L))
    (z : EuclideanSpace ℂ (ιJ × ZMod L)) :
    (frogAw s w).adjoint z =
      ∑ j : ιJ, patchCLM (fun t : ZMod L ↦ t + s j)
        (hadamard (vecConj w) ((ZMod.unitaryDFT L).symm (frameOf z j))) := by
  rw [frogAw, ptychoAw_adjoint]
  exact Finset.sum_congr rfl fun j _ ↦ patchAdjCLM_sub_eq_translate_neg (s j) _

/-- Exact adjoint of $A_u$ for Case III FROG:
$A_u^* z = \sum_j (\overline{\mathcal{T}_{s_j} u} \circ \mathcal{F}^{-1} z_j)$. -/
theorem frogAu_adjoint (s : ιJ → ZMod L) (u : EuclideanSpace ℂ (ZMod L))
    (z : EuclideanSpace ℂ (ιJ × ZMod L)) :
    (frogAu s u).adjoint z =
      ∑ j : ιJ, hadamard (vecConj (patchCLM (fun t : ZMod L ↦ t - s j) u))
        ((ZMod.unitaryDFT L).symm (frameOf z j)) :=
  ptychoAu_adjoint (ZMod.unitaryDFT L) (fun j t ↦ t - s j) u z

/-- Exact normal operator $A_w^* A_w$ for Case III FROG:
$A_w^* A_w u = \left(\sum_j \mathcal{T}_{s_j}^T |w|^2\right) \circ u$. -/
theorem frogAw_normal (s : ιJ → ZMod L) (w u : EuclideanSpace ℂ (ZMod L)) :
    (frogAw s w).adjoint (frogAw s w u) =
      realMulVec (fun k ↦ ∑ j : ιJ, vecNormSq w (k + s j)) u := by
  rw [frogAw, ptychoAw_normal]; congr 1; ext k
  exact Finset.sum_congr rfl fun j _ ↦ realPatchAdj_sub_apply (s j) (vecNormSq w) k

/-- Exact normal operator $A_u^* A_u$ for Case III FROG:
$A_u^* A_u w = \left(\sum_j \mathcal{T}_{s_j} |u|^2\right) \circ w$. -/
theorem frogAu_normal (s : ιJ → ZMod L) (u w : EuclideanSpace ℂ (ZMod L)) :
    (frogAu s u).adjoint (frogAu s u w) =
      realMulVec (fun t ↦ ∑ j : ιJ, vecNormSq u (t - s j)) w :=
  ptychoAu_normal (ZMod.unitaryDFT L) (fun j t ↦ t - s j) u w

end CaseIII

/-! ### 7. Case IV: Convolutional Phase Retrieval and Source Erratum Counterexamples -/

section ConjReflect

variable {L : ℕ}

/-- Conjugate-reflected kernel `conjReflect w` on `EuclideanSpace ℂ (ZMod L)`, defined by
`(conjReflect w) k = star (w (-k))`. -/
def conjReflect (w : EuclideanSpace ℂ (ZMod L)) : EuclideanSpace ℂ (ZMod L) :=
  WithLp.toLp 2 fun k ↦ star (w (-k))

theorem conjReflect_def (w : EuclideanSpace ℂ (ZMod L)) :
    conjReflect w = WithLp.toLp 2 (fun k ↦ star (w (-k))) := by rfl

@[simp, grind =] theorem conjReflect_apply (w : EuclideanSpace ℂ (ZMod L)) (k : ZMod L) :
    conjReflect w k = star (w (-k)) := by rfl

@[simp] theorem conjReflect_conjReflect (w : EuclideanSpace ℂ (ZMod L)) :
    conjReflect (conjReflect w) = w := by ext k; simp

end ConjReflect

section CaseIV

variable {L : ℕ} [NeZero L]

/-- Cyclic convolution bilinear operator $w \circledast u$ on `EuclideanSpace ℂ (ZMod L)`. -/
def convOp (w u : EuclideanSpace ℂ (ZMod L)) : EuclideanSpace ℂ (ZMod L) :=
  WithLp.toLp 2 (ZMod.cyclicConv (WithLp.ofLp w) (WithLp.ofLp u))

theorem convOp_def (w u : EuclideanSpace ℂ (ZMod L)) :
    convOp w u = WithLp.toLp 2 (ZMod.cyclicConv (WithLp.ofLp w) (WithLp.ofLp u)) := by rfl

@[simp, grind =] theorem convOp_apply (w u : EuclideanSpace ℂ (ZMod L)) (k : ZMod L) :
    convOp w u k = ∑ t : ZMod L, w t * u (k - t) := by
  rw [convOp_def, WithLp.ofLp_toLp, ZMod.cyclicConv_apply]

/-- Commutativity of `convOp`. -/
theorem convOp_comm (w u : EuclideanSpace ℂ (ZMod L)) : convOp w u = convOp u w := by
  ext k; exact congrFun (ZMod.cyclicConv_comm (WithLp.ofLp w) (WithLp.ofLp u)) k

/-- Left additivity of `convOp`. -/
theorem convOp_add_left (w₁ w₂ u : EuclideanSpace ℂ (ZMod L)) :
    convOp (w₁ + w₂) u = convOp w₁ u + convOp w₂ u := by
  ext k; simp [convOp_apply, add_mul, Finset.sum_add_distrib]

/-- Right additivity of `convOp`. -/
theorem convOp_add_right (w u₁ u₂ : EuclideanSpace ℂ (ZMod L)) :
    convOp w (u₁ + u₂) = convOp w u₁ + convOp w u₂ := by
  ext k; simp [convOp_apply, mul_add, Finset.sum_add_distrib]

/-- Left scalar equivariance of `convOp`. -/
theorem convOp_smul_left (c : ℂ) (w u : EuclideanSpace ℂ (ZMod L)) :
    convOp (c • w) u = c • convOp w u := by
  ext k; simp [convOp_apply, Finset.mul_sum, mul_assoc]

/-- Right scalar equivariance of `convOp`. -/
theorem convOp_smul_right (c : ℂ) (w u : EuclideanSpace ℂ (ZMod L)) :
    convOp w (c • u) = c • convOp w u := by
  ext k; simp [convOp_apply, Finset.mul_sum, mul_left_comm]

/-- Fourier-domain convolutional bilinear operator $\mathcal{F}(w \circledast u)$ on
`EuclideanSpace ℂ (ZMod L)`. -/
noncomputable def fourierConvOp (w u : EuclideanSpace ℂ (ZMod L)) : EuclideanSpace ℂ (ZMod L) :=
  ZMod.unitaryDFT L (convOp w u)

theorem fourierConvOp_def (w u : EuclideanSpace ℂ (ZMod L)) :
    fourierConvOp w u = ZMod.unitaryDFT L (convOp w u) := by rfl

/-- Pointwise evaluation of `fourierConvOp` via the cyclic convolution theorem. -/
theorem fourierConvOp_apply (w u : EuclideanSpace ℂ (ZMod L)) (k : ZMod L) :
    fourierConvOp w u k = (Real.sqrt L : ℂ) * (ZMod.unitaryDFT L w k * ZMod.unitaryDFT L u k) := by
  have hsqrt : (Real.sqrt L : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos L))).ne'
  rw [fourierConvOp_def, ZMod.unitaryDFT_apply, convOp_def, WithLp.ofLp_toLp,
    ZMod.dft_cyclicConv_apply, ZMod.unitaryDFT_apply, ZMod.unitaryDFT_apply]
  field_simp [hsqrt]

/-- Parseval norm-squared equivalence between Fourier-domain and spatial-domain Case IV
convolutional forward models: `‖fourierConvOp w u‖ ^ 2 = ‖convOp w u‖ ^ 2`. -/
theorem norm_sq_fourierConvOp_eq (w u : EuclideanSpace ℂ (ZMod L)) :
    ‖fourierConvOp w u‖ ^ 2 = ‖convOp w u‖ ^ 2 := by
  rw [fourierConvOp_def, LinearIsometryEquiv.norm_map]

/-- Fixed-kernel linear slice $A_w : u \mapsto w \circledast u$ for Case IV convolutional PR. -/
noncomputable def convAw (w : EuclideanSpace ℂ (ZMod L)) :
    EuclideanSpace ℂ (ZMod L) →L[ℂ] EuclideanSpace ℂ (ZMod L) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ convOp w u
      map_add' := convOp_add_right w
      map_smul' := fun c u ↦ by simpa using convOp_smul_right c w u }

@[simp, grind =] theorem convAw_apply (w u : EuclideanSpace ℂ (ZMod L)) : convAw w u =
  convOp w u := by rfl

/-- Fixed-sample linear slice $A_u : w \mapsto w \circledast u$ for Case IV convolutional PR. -/
noncomputable def convAu (u : EuclideanSpace ℂ (ZMod L)) :
    EuclideanSpace ℂ (ZMod L) →L[ℂ] EuclideanSpace ℂ (ZMod L) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ convOp w u
      map_add' := fun w₁ w₂ ↦ convOp_add_left w₁ w₂ u
      map_smul' := fun c w ↦ by simpa using convOp_smul_left c w u }

@[simp, grind =] theorem convAu_apply (u w : EuclideanSpace ℂ (ZMod L)) : convAu u w =
  convOp w u := by rfl

/-- Fixed-kernel slice $A_w : u \mapsto \mathcal{F}(w \circledast u)$ for Fourier Case IV. -/
noncomputable def fourierConvAw (w : EuclideanSpace ℂ (ZMod L)) :
    EuclideanSpace ℂ (ZMod L) →L[ℂ] EuclideanSpace ℂ (ZMod L) :=
  (ZMod.unitaryDFT L).toContinuousLinearMap.comp (convAw w)

@[simp, grind =] theorem fourierConvAw_apply (w u : EuclideanSpace ℂ (ZMod L)) :
    fourierConvAw w u = fourierConvOp w u := by rfl

/-- Fixed-sample slice $A_u : w \mapsto \mathcal{F}(w \circledast u)$ for Fourier Case IV. -/
noncomputable def fourierConvAu (u : EuclideanSpace ℂ (ZMod L)) :
    EuclideanSpace ℂ (ZMod L) →L[ℂ] EuclideanSpace ℂ (ZMod L) :=
  (ZMod.unitaryDFT L).toContinuousLinearMap.comp (convAu u)

@[simp, grind =] theorem fourierConvAu_apply (u w : EuclideanSpace ℂ (ZMod L)) :
    fourierConvAu u w = fourierConvOp w u := by rfl

/-- Repaired exact adjoint of $A_w : u \mapsto w \circledast u$:
$A_w^* z = w^\# \circledast z$, where $w^\#(k) = \overline{w(-k)}$. -/
theorem convAw_adjoint (w z : EuclideanSpace ℂ (ZMod L)) :
    (convAw w).adjoint z = convOp (conjReflect w) z := by
  refine ext_inner_left ℂ fun u ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, convAw_apply, PiLp.inner_apply, PiLp.inner_apply]
  calc
    ∑ k : ZMod L, ⟪convOp w u k, z k⟫_ℂ
        = ∑ k : ZMod L, ∑ t : ZMod L, star (w t) * star (u (k - t)) * z k := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [RCLike.inner_apply', convOp_apply, map_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun t _ ↦ by simp only [map_mul, Complex.star_def]
    _ = ∑ t : ZMod L, ∑ k : ZMod L, star (w t) * star (u (k - t)) * z k := Finset.sum_comm
    _ = ∑ t : ZMod L, ∑ s : ZMod L, star (w t) * star (u s) * z (s + t) :=
          Finset.sum_congr rfl fun t _ ↦
            Fintype.sum_equiv (Equiv.subRight t) _ _ fun k ↦ by
              simp only [Equiv.subRight_apply, sub_add_cancel]
    _ = ∑ s : ZMod L, ∑ t : ZMod L, star (w t) * star (u s) * z (s + t) := Finset.sum_comm
    _ = ∑ s : ZMod L, ∑ r : ZMod L, star (w (-r)) * star (u s) * z (s - r) :=
          Finset.sum_congr rfl fun s _ ↦
            Fintype.sum_equiv (Equiv.neg (ZMod L)) _ _ fun t ↦ by
              simp only [Equiv.neg_apply, neg_neg, sub_neg_eq_add]
    _ = ∑ s : ZMod L, ⟪u s, convOp (conjReflect w) z s⟫_ℂ := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [RCLike.inner_apply', convOp_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          simp only [conjReflect_apply, Complex.star_def]; ring

/-- Repaired exact adjoint of $A_u : w \mapsto w \circledast u$:
$A_u^* z = u^\# \circledast z$, where $u^\#(k) = \overline{u(-k)}$. -/
theorem convAu_adjoint (u z : EuclideanSpace ℂ (ZMod L)) :
    (convAu u).adjoint z = convOp (conjReflect u) z := by
  have heq : convAu u = convAw u := by
    ext w k; simp [convAu_apply, convAw_apply, convOp_comm]
  rw [heq]; exact convAw_adjoint u z

/-- Repaired exact normal operator $A_w^* A_w$ for Case IV convolutional PR:
$A_w^* A_w u = w^\# \circledast (w \circledast u)$. -/
theorem convAw_normal (w u : EuclideanSpace ℂ (ZMod L)) :
    (convAw w).adjoint (convAw w u) = convOp (conjReflect w) (convOp w u) := by
  rw [convAw_adjoint, convAw_apply]

/-- Repaired exact normal operator $A_u^* A_u$ for Case IV convolutional PR:
$A_u^* A_u w = u^\# \circledast (u \circledast w)$. -/
theorem convAu_normal (u w : EuclideanSpace ℂ (ZMod L)) :
    (convAu u).adjoint (convAu u w) = convOp (conjReflect u) (convOp u w) := by
  rw [convAu_adjoint, convAu_apply, convOp_comm w u]

/-- Repaired exact adjoint of $A_w : u \mapsto \mathcal{F}(w \circledast u)$:
$A_w^* z = w^\# \circledast (\mathcal{F}^{-1} z)$. -/
theorem fourierConvAw_adjoint (w z : EuclideanSpace ℂ (ZMod L)) :
    (fourierConvAw w).adjoint z = convOp (conjReflect w) ((ZMod.unitaryDFT L).symm z) := by
  refine ext_inner_left ℂ fun u ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, fourierConvAw_apply, fourierConvOp_def,
    inner_linearIsometryEquiv_left, ← convAw_apply, ← ContinuousLinearMap.adjoint_inner_right,
    convAw_adjoint]

/-- Repaired exact adjoint of $A_u : w \mapsto \mathcal{F}(w \circledast u)$:
$A_u^* z = u^\# \circledast (\mathcal{F}^{-1} z)$. -/
theorem fourierConvAu_adjoint (u z : EuclideanSpace ℂ (ZMod L)) :
    (fourierConvAu u).adjoint z = convOp (conjReflect u) ((ZMod.unitaryDFT L).symm z) := by
  refine ext_inner_left ℂ fun w ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, fourierConvAu_apply, fourierConvOp_def,
    inner_linearIsometryEquiv_left, ← convAu_apply, ← ContinuousLinearMap.adjoint_inner_right,
    convAu_adjoint]

/-- Repaired exact normal operator $A_w^* A_w$ for Fourier-domain Case IV convolutional PR:
$A_w^* A_w u = w^\# \circledast (w \circledast u)$. -/
theorem fourierConvAw_normal (w u : EuclideanSpace ℂ (ZMod L)) :
    (fourierConvAw w).adjoint (fourierConvAw w u) = convOp (conjReflect w) (convOp w u) := by
  rw [fourierConvAw_adjoint, fourierConvAw_apply, fourierConvOp_def,
    LinearIsometryEquiv.symm_apply_apply]

/-- Repaired exact normal operator $A_u^* A_u$ for Fourier-domain Case IV convolutional PR:
$A_u^* A_u w = u^\# \circledast (u \circledast w)$. -/
theorem fourierConvAu_normal (u w : EuclideanSpace ℂ (ZMod L)) :
    (fourierConvAu u).adjoint (fourierConvAu u w) = convOp (conjReflect u) (convOp u w) := by
  rw [fourierConvAu_adjoint, fourierConvAu_apply, fourierConvOp_def,
    LinearIsometryEquiv.symm_apply_apply, convOp_comm w u]

/-- Counterexample on `ZMod 3` to the unreflected Case IV adjoint formula `conj(w) ⊛ z`: for
`w = e₁` and `z = e₁`, `(convAw w).adjoint z = e₀ ≠ e₂ = convOp (vecConj w) z`. -/
theorem erratum1_conv_adjoint_counterexample :
    let w : EuclideanSpace ℂ (ZMod 3) := EuclideanSpace.single (1 : ZMod 3) 1
    let z : EuclideanSpace ℂ (ZMod 3) := EuclideanSpace.single (1 : ZMod 3) 1
    (convAw w).adjoint z ≠ convOp (vecConj w) z := by
  intro w z h
  have h0 : ((convAw w).adjoint z) (0 : ZMod 3) = (convOp (vecConj w) z) (0 : ZMod 3) :=
    congrFun (congrArg WithLp.ofLp h) (0 : ZMod 3)
  rw [convAw_adjoint, convOp_apply, convOp_apply, sum_zmod3, sum_zmod3] at h0
  have h01 : (0 : ZMod 3) ≠ 1 := by decide
  have h12 : (1 : ZMod 3) ≠ 2 := by decide
  have hneg2 : -(2 : ZMod 3) = 1 := by decide
  have hsub2 : (0 : ZMod 3) - 2 = 1 := by decide
  have hsub1 : (0 : ZMod 3) - 1 = 2 := by decide
  have hneg1 : -(1 : ZMod 3) = 2 := by decide
  simp only [conjReflect_apply, vecConj_apply, neg_zero, sub_zero, hneg1, hneg2, hsub1, hsub2,
    w, z, EuclideanSpace.single, PiLp.single_apply, h01, h12.symm, ↓reduceIte, star_one,
    star_zero, mul_one, mul_zero, add_zero, zero_add] at h0
  exact one_ne_zero h0

/-- Counterexample on `ZMod 3` to the unreflected Case IV normal formula `conj(w) ⊛ w ⊛ u`: for
`w = e₁`, `u = e₀`, `(convAw w).adjoint (convAw w u) = e₀ ≠ e₂ = convOp (vecConj w) (convOp w u)`.
-/
theorem erratum1_conv_normal_counterexample :
    let w : EuclideanSpace ℂ (ZMod 3) := EuclideanSpace.single (1 : ZMod 3) 1
    let u : EuclideanSpace ℂ (ZMod 3) := EuclideanSpace.single (0 : ZMod 3) 1
    (convAw w).adjoint (convAw w u) ≠ convOp (vecConj w) (convOp w u) := by
  intro w u
  have hconv : convOp w u = EuclideanSpace.single (1 : ZMod 3) 1 := by
    ext k
    rw [convOp_apply, Finset.sum_eq_single (1 : ZMod 3)]
    · simp only [w, u, EuclideanSpace.single, PiLp.single_apply, ↓reduceIte, one_mul]
      by_cases hk : k = 1
      · subst hk; simp
      · simp [hk, sub_ne_zero.mpr hk]
    · intro t _ ht; simp [w, EuclideanSpace.single, ht]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [convAw_apply, hconv]
  exact erratum1_conv_adjoint_counterexample

/-- Counterexample on `ZMod 3` to the unreflected Fourier Case IV adjoint formula
`conj(w) ⊛ F⁻¹ z`: for `w = e₁` and `z = F e₁`,
`(fourierConvAw w).adjoint z ≠ convOp (vecConj w) ((ZMod.unitaryDFT 3).symm z)`. -/
theorem erratum1_fourierConv_adjoint_counterexample :
    let w : EuclideanSpace ℂ (ZMod 3) := EuclideanSpace.single (1 : ZMod 3) 1
    let z : EuclideanSpace ℂ (ZMod 3) :=
      ZMod.unitaryDFT 3 (EuclideanSpace.single (1 : ZMod 3) 1)
    (fourierConvAw w).adjoint z ≠ convOp (vecConj w) ((ZMod.unitaryDFT 3).symm z) := by
  intro w z
  rw [fourierConvAw_adjoint, LinearIsometryEquiv.symm_apply_apply, ← convAw_adjoint]
  exact erratum1_conv_adjoint_counterexample

end CaseIV

/-! ### 8. General BPR Feasibility, Invariances, and Ambiguities -/

section FeasibilityAndAmbiguities

/-- General nonblind phase retrieval feasibility predicate: `u` solves `|A u|² = f`. -/
def IsPRSolution {U : Type*} {ι : Type*} (A : U → EuclideanSpace ℂ ι)
    (f : ι → ℝ) (u : U) : Prop :=
  vecNormSq (A u) = f

@[simp, grind =]
theorem isPRSolution_iff {U : Type*} {ι : Type*} (A : U → EuclideanSpace ℂ ι)
    (f : ι → ℝ) (u : U) : IsPRSolution A f u ↔ vecNormSq (A u) = f := Iff.rfl

/-- Nonblind phase retrieval feasibility predicate for a linear matrix operator
`A : Matrix ι β ℂ`: `u` solves `|A u|² = f`. -/
noncomputable def IsLinearPRSolution {ι β : Type*} [Fintype β] [DecidableEq β]
    (A : Matrix ι β ℂ) (f : ι → ℝ) (u : EuclideanSpace ℂ β) : Prop :=
  IsPRSolution (Matrix.toEuclideanLin A) f u

theorem isLinearPRSolution_def {ι β : Type*} [Fintype β] [DecidableEq β]
    (A : Matrix ι β ℂ) (f : ι → ℝ) (u : EuclideanSpace ℂ β) :
    IsLinearPRSolution A f u ↔ IsPRSolution (Matrix.toEuclideanLin A) f u := Iff.rfl

@[simp, grind =]
theorem isLinearPRSolution_iff {ι β : Type*} [Fintype β] [DecidableEq β]
    (A : Matrix ι β ℂ) (f : ι → ℝ) (u : EuclideanSpace ℂ β) :
    IsLinearPRSolution A f u ↔ vecNormSq (Matrix.toEuclideanLin A u) = f := Iff.rfl

/-- Non-degenerate `Fin 2` feasibility witness for nonblind linear phase retrieval: with `A = 1
: Matrix (Fin 2) (Fin 2) ℂ` and `u = (1, 2)`,
`IsLinearPRSolution A f u` holds with `A ≠ 0` and `u ≠ 0`. -/
theorem isPRSolution_witness :
    let A : Matrix (Fin 2) (Fin 2) ℂ := 1
    let u : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then 1 else 2
    let f : Fin 2 → ℝ := fun i : Fin 2 ↦ if i = 0 then 1 else 4
    IsLinearPRSolution A f u ∧ A ≠ 0 ∧ u ≠ 0 := by
  intro A u f
  refine ⟨?_, one_ne_zero, ?_⟩
  · rw [isLinearPRSolution_iff]
    ext i
    have hlin : Matrix.toEuclideanLin A u = u := by
      change Matrix.toLpLin 2 2 1 u = u
      rw [Matrix.toLpLin_one, LinearMap.id_apply]
    rw [hlin, vecNormSq_apply]
    fin_cases i <;> simp [u, f]; norm_num
  · intro hu
    have h0 := congrFun (congrArg WithLp.ofLp hu) (0 : Fin 2)
    simp [u] at h0

/-- General BPR feasibility predicate: `(w, u)` solves `|A w u|² = f`. -/
def IsBPRSolution {W U : Type*} {ι : Type*} (A : W → U → EuclideanSpace ℂ ι)
    (f : ι → ℝ) (w : W) (u : U) : Prop := vecNormSq (A w u) = f

@[simp, grind =] theorem isBPRSolution_iff {W U : Type*} {ι : Type*}
    (A : W → U → EuclideanSpace ℂ ι) (f : ι → ℝ) (w : W) (u : U) :
    IsBPRSolution A f w u ↔ vecNormSq (A w u) = f := Iff.rfl

/-- Compatibility between nonblind PR with `A = ptychoAw F σ w` and
blind ptychographic PR at `(w, u)`. -/
theorem isPRSolution_iff_isBPRSolution_ptycho {ιJ α β : Type*} [Fintype ιJ] [Fintype α]
    [Fintype β] (F : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α) (σ : ιJ → α → β)
    (f : ιJ × α → ℝ) (w : EuclideanSpace ℂ α) (u : EuclideanSpace ℂ β) :
    IsPRSolution (ptychoAw F σ w) f u ↔ IsBPRSolution (ptychoOp F σ) f w u := by
  rw [isPRSolution_iff, isBPRSolution_iff, ptychoAw_apply]

/-- Global complex scaling ambiguity: for any complex-bilinear map `A` and `α ≠ 0`, rescaling
`(w, u)` to `(α • w, α⁻¹ • u)` preserves `A` and `vecNormSq`. -/
theorem vecNormSq_bilinear_scale {W U : Type*} {ι : Type*}
    [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]
    (A : W →ₗ[ℂ] U →ₗ[ℂ] EuclideanSpace ℂ ι) {α : ℂ} (hα : α ≠ 0) (w : W) (u : U) :
    vecNormSq (A (α • w) (α⁻¹ • u)) = vecNormSq (A w u) := by
  rw [map_smul, map_smul, LinearMap.smul_apply, smul_smul, inv_mul_cancel₀ hα, one_smul]

/-- Global complex scaling invariance of `IsBPRSolution` for any bilinear operator `A`. -/
theorem isBPRSolution_scale {W U : Type*} {ι : Type*}
    [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]
    (A : W →ₗ[ℂ] U →ₗ[ℂ] EuclideanSpace ℂ ι) {f : ι → ℝ} {α : ℂ} (hα : α ≠ 0) {w : W} {u : U}
    (hsol : IsBPRSolution (fun w u ↦ A w u) f w u) :
    IsBPRSolution (fun w u ↦ A w u) f (α • w) (α⁻¹ • u) := by
  rw [isBPRSolution_iff, vecNormSq_bilinear_scale A hα w u]; exact hsol

/-- Global phase ambiguity: multiplying `w` by `α` with `‖α‖ = 1` preserves `vecNormSq (A w u)`. -/
theorem vecNormSq_bilinear_phase_left {W U : Type*} {ι : Type*}
    [AddCommGroup W] [Module ℂ W] [AddCommGroup U] [Module ℂ U]
    (A : W →ₗ[ℂ] U →ₗ[ℂ] EuclideanSpace ℂ ι) {α : ℂ} (hα : ‖α‖ = 1) (w : W) (u : U) :
    vecNormSq (A (α • w) u) = vecNormSq (A w u) := by
  ext t
  rw [map_smul, LinearMap.smul_apply, vecNormSq_apply, vecNormSq_apply, PiLp.smul_apply,
    smul_eq_mul, norm_mul, hα, one_mul]

/-- Raster-scan periodic ambiguity for Case I ptychography (Section 3.7 and Section 4.2.2):
if `g : β → ℂ` and `h : α → ℂ` satisfy `g (σ j t) = h t` and `h t ≠ 0` for all `j, t`, then
modulating `(w, u)` to `(h⁻¹ ∘ w, g ∘ u)` preserves `ptychoOp F σ`. -/
theorem ptychoOp_periodic_ambiguity {ιJ α β : Type*} [Fintype α] [Fintype β]
    (F : EuclideanSpace ℂ α ≃ₗᵢ[ℂ] EuclideanSpace ℂ α) (σ : ιJ → α → β)
    (g : β → ℂ) (h : α → ℂ) (hper : ∀ j t, g (σ j t) = h t) (hne : ∀ t, h t ≠ 0)
    (w : EuclideanSpace ℂ α) (u : EuclideanSpace ℂ β) :
    ptychoOp F σ (hadamard (WithLp.toLp 2 fun t ↦ (h t)⁻¹) w) (hadamard (WithLp.toLp 2 g) u) =
      ptychoOp F σ w u := by
  ext ⟨j, k⟩
  have hhad :
      hadamard (hadamard (WithLp.toLp 2 fun t ↦ (h t)⁻¹) w)
          (patchCLM (σ j) (hadamard (WithLp.toLp 2 g) u)) =
        hadamard w (patchCLM (σ j) u) := by
    ext t
    simp only [hadamard_apply, patchCLM_apply, hper j t]
    calc
      (h t)⁻¹ * w t * (h t * u (σ j t)) = ((h t)⁻¹ * h t) * (w t * u (σ j t)) := by ring
      _ = w t * u (σ j t) := by rw [inv_mul_cancel₀ (hne t), one_mul]
  simp only [ptychoOp_def, stackFrames_apply, ptychoFrame_def, hhad]

/-- Raster-scan periodic ambiguity (grid pathology): if a nonvanishing `g : ZMod L → ℂ` satisfies
`g (t - s j) = g t` for all `j, t`, then `(g⁻¹ ∘ w, g ∘ u)` yields identical FROG/periodic
ptychography exit waves and squared moduli. -/
theorem frogOp_periodic_ambiguity {L : ℕ} [NeZero L] {ιJ : Type*}
    (s : ιJ → ZMod L) (g : ZMod L → ℂ) (hg_per : ∀ j t, g (t - s j) = g t)
    (hg_ne : ∀ t, g t ≠ 0) (w u : EuclideanSpace ℂ (ZMod L)) :
    let gVec : EuclideanSpace ℂ (ZMod L) := WithLp.toLp 2 g
    let gInvVec : EuclideanSpace ℂ (ZMod L) := WithLp.toLp 2 fun t ↦ (g t)⁻¹
    frogOp s (hadamard gInvVec w) (hadamard gVec u) = frogOp s w u ∧
      vecNormSq (frogOp s (hadamard gInvVec w) (hadamard gVec u)) = vecNormSq (frogOp s w u) := by
  intro gVec gInvVec
  have hEq : frogOp s (hadamard gInvVec w) (hadamard gVec u) = frogOp s w u := by
    rw [frogOp_def, frogOp_def]
    exact ptychoOp_periodic_ambiguity (ZMod.unitaryDFT L) (fun j t ↦ t - s j) g g hg_per hg_ne w u
  exact ⟨hEq, congrArg vecNormSq hEq⟩

end FeasibilityAndAmbiguities

/-! ### 9. Section 5: Parallel Coded Ptychography -/

section CodedPtychography

variable {L : ℕ} [NeZero L] {ιJ β : Type*} [Fintype β]

/-- Frame `j` of Section 5 parallel coded ptychography:
$\mathcal{A}_j^{\mathrm{CP}}(w, u) = (w \circ (\mathcal{S}_j u \circledast \kappa_1)) \circledast
\kappa_2$. -/
noncomputable def codedPtychoFrame (σ : ιJ → ZMod L → β) (κ₁ κ₂ : EuclideanSpace ℂ (ZMod L))
    (j : ιJ) (w : EuclideanSpace ℂ (ZMod L)) (u : EuclideanSpace ℂ β) :
    EuclideanSpace ℂ (ZMod L) :=
  convOp (hadamard w (convOp (patchCLM (σ j) u) κ₁)) κ₂

theorem codedPtychoFrame_def (σ : ιJ → ZMod L → β) (κ₁ κ₂ : EuclideanSpace ℂ (ZMod L))
    (j : ιJ) (w : EuclideanSpace ℂ (ZMod L)) (u : EuclideanSpace ℂ β) :
    codedPtychoFrame σ κ₁ κ₂ j w u =
      convOp (hadamard w (convOp (patchCLM (σ j) u) κ₁)) κ₂ := by rfl

/-- Stacked parallel coded ptychography operator $\mathcal{A}^{\mathrm{CP}}(w, u)$. -/
noncomputable def codedPtychoOp (σ : ιJ → ZMod L → β) (κ₁ κ₂ : EuclideanSpace ℂ (ZMod L))
    (w : EuclideanSpace ℂ (ZMod L)) (u : EuclideanSpace ℂ β) :
    EuclideanSpace ℂ (ιJ × ZMod L) :=
  stackFrames fun j ↦ codedPtychoFrame σ κ₁ κ₂ j w u

theorem codedPtychoOp_def (σ : ιJ → ZMod L → β) (κ₁ κ₂ : EuclideanSpace ℂ (ZMod L))
    (w : EuclideanSpace ℂ (ZMod L)) (u : EuclideanSpace ℂ β) :
    codedPtychoOp σ κ₁ κ₂ w u = stackFrames fun j ↦ codedPtychoFrame σ κ₁ κ₂ j w u := by rfl

@[simp, grind =] theorem frameOf_codedPtychoOp (σ : ιJ → ZMod L → β)
    (κ₁ κ₂ : EuclideanSpace ℂ (ZMod L)) (w : EuclideanSpace ℂ (ZMod L)) (u : EuclideanSpace ℂ β)
    (j : ιJ) : frameOf (codedPtychoOp σ κ₁ κ₂ w u) j = codedPtychoFrame σ κ₁ κ₂ j w u := by
  rw [codedPtychoOp_def, frameOf_stackFrames]

/-- Coded ptychography bilinear operator (Section 5). -/
noncomputable def codedPtychoBilinear (σ : ιJ → ZMod L → β) (κ₁ κ₂ : EuclideanSpace ℂ (ZMod L)) :
    EuclideanSpace ℂ (ZMod L) →ₗ[ℂ] EuclideanSpace ℂ β →ₗ[ℂ] EuclideanSpace ℂ (ιJ × ZMod L) where
  toFun w :=
    { toFun := fun u ↦ codedPtychoOp σ κ₁ κ₂ w u
      map_add' := fun _ _ ↦ by
        ext ⟨j, k⟩
        simp only [codedPtychoOp_def, codedPtychoFrame_def, stackFrames_apply, PiLp.add_apply,
          map_add, convOp_add_left, hadamard_add_right]
      map_smul' := fun _ _ ↦ by
        ext ⟨j, k⟩
        simp only [codedPtychoOp_def, codedPtychoFrame_def, stackFrames_apply, PiLp.smul_apply,
          RingHom.id_apply, map_smul, convOp_smul_left, hadamard_smul_right] }
  map_add' _ _ := by
    ext u ⟨j, k⟩
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, PiLp.add_apply,
      codedPtychoOp_def, codedPtychoFrame_def, stackFrames_apply, hadamard_add_left,
      convOp_add_left]
  map_smul' _ _ := by
    ext u ⟨j, k⟩
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, PiLp.smul_apply,
      RingHom.id_apply, codedPtychoOp_def, codedPtychoFrame_def, stackFrames_apply,
      hadamard_smul_left, convOp_smul_left]

@[simp, grind =] theorem codedPtychoBilinear_apply (σ : ιJ → ZMod L → β)
    (κ₁ κ₂ : EuclideanSpace ℂ (ZMod L)) (w : EuclideanSpace ℂ (ZMod L)) (u : EuclideanSpace ℂ β) :
    codedPtychoBilinear σ κ₁ κ₂ w u = codedPtychoOp σ κ₁ κ₂ w u := by rfl

/-- Fixed-mask linear slice $A_w^{\mathrm{CP}} : u \mapsto \mathcal{A}^{\mathrm{CP}}(w, u)$ for
Section 5 parallel coded ptychography. -/
noncomputable def codedPtychoAw [Fintype ιJ] (σ : ιJ → ZMod L → β)
    (κ₁ κ₂ : EuclideanSpace ℂ (ZMod L)) (w : EuclideanSpace ℂ (ZMod L)) :
    EuclideanSpace ℂ β →L[ℂ] EuclideanSpace ℂ (ιJ × ZMod L) :=
  LinearMap.toContinuousLinearMap (codedPtychoBilinear σ κ₁ κ₂ w)

@[simp, grind =] theorem codedPtychoAw_apply [Fintype ιJ] (σ : ιJ → ZMod L → β)
    (κ₁ κ₂ : EuclideanSpace ℂ (ZMod L)) (w : EuclideanSpace ℂ (ZMod L))
    (u : EuclideanSpace ℂ β) : codedPtychoAw σ κ₁ κ₂ w u = codedPtychoOp σ κ₁ κ₂ w u := by rfl

/-- Fixed-sample linear slice $A_u^{\mathrm{CP}} : w \mapsto \mathcal{A}^{\mathrm{CP}}(w, u)$ for
Section 5 parallel coded ptychography. -/
noncomputable def codedPtychoAu [Fintype ιJ] (σ : ιJ → ZMod L → β)
    (κ₁ κ₂ : EuclideanSpace ℂ (ZMod L)) (u : EuclideanSpace ℂ β) :
    EuclideanSpace ℂ (ZMod L) →L[ℂ] EuclideanSpace ℂ (ιJ × ZMod L) :=
  LinearMap.toContinuousLinearMap ((codedPtychoBilinear σ κ₁ κ₂).flip u)

@[simp, grind =] theorem codedPtychoAu_apply [Fintype ιJ] (σ : ιJ → ZMod L → β)
    (κ₁ κ₂ : EuclideanSpace ℂ (ZMod L)) (u : EuclideanSpace ℂ β)
    (w : EuclideanSpace ℂ (ZMod L)) : codedPtychoAu σ κ₁ κ₂ u w = codedPtychoOp σ κ₁ κ₂ w u := by
      rfl

/-- Exact Hilbert-space adjoint of $A_w^{\mathrm{CP}}$ for Section 5 parallel coded ptychography:
$(A_w^{\mathrm{CP}})^* z = \sum_j \mathcal{S}_j^T (\kappa_1^\# \circledast
(\overline{w} \circ (\kappa_2^\# \circledast z_j)))$. -/
theorem codedPtychoAw_adjoint [Fintype ιJ] (σ : ιJ → ZMod L → β)
    (κ₁ κ₂ : EuclideanSpace ℂ (ZMod L)) (w : EuclideanSpace ℂ (ZMod L))
    (z : EuclideanSpace ℂ (ιJ × ZMod L)) :
    (codedPtychoAw σ κ₁ κ₂ w).adjoint z =
      ∑ j : ιJ, patchAdjCLM (σ j)
        (convOp (conjReflect κ₁) (hadamard (vecConj w) (convOp (conjReflect κ₂) (frameOf z j))))
          := by
  refine ext_inner_left ℂ fun u ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, codedPtychoAw_apply, codedPtychoOp_def,
    inner_stackFrames_left, inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [codedPtychoFrame_def, convOp_comm _ κ₂, ← convAw_apply,
    ← ContinuousLinearMap.adjoint_inner_right, convAw_adjoint, inner_hadamard_left,
    convOp_comm _ κ₁, ← convAw_apply, ← ContinuousLinearMap.adjoint_inner_right, convAw_adjoint,
    ← patchCLM_adjoint, ContinuousLinearMap.adjoint_inner_right]

/-- Exact Hilbert-space adjoint of $A_u^{\mathrm{CP}}$ for Section 5 parallel coded ptychography:
$(A_u^{\mathrm{CP}})^* z = \sum_j \overline{(\mathcal{S}_j u \circledast \kappa_1)} \circ
(\kappa_2^\# \circledast z_j)$. -/
theorem codedPtychoAu_adjoint [Fintype ιJ] (σ : ιJ → ZMod L → β)
    (κ₁ κ₂ : EuclideanSpace ℂ (ZMod L)) (u : EuclideanSpace ℂ β)
    (z : EuclideanSpace ℂ (ιJ × ZMod L)) :
    (codedPtychoAu σ κ₁ κ₂ u).adjoint z =
      ∑ j : ιJ, hadamard (vecConj (convOp (patchCLM (σ j) u) κ₁))
        (convOp (conjReflect κ₂) (frameOf z j)) := by
  refine ext_inner_left ℂ fun w ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, codedPtychoAu_apply, codedPtychoOp_def,
    inner_stackFrames_left, inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [codedPtychoFrame_def, convOp_comm _ κ₂, ← convAw_apply,
    ← ContinuousLinearMap.adjoint_inner_right, convAw_adjoint, hadamard_comm,
    inner_hadamard_left]

end CodedPtychography

/-! ### 10. Concrete Non-Degenerate Witnesses -/

section ConcreteWitness

/-- Patch index map for a 3-frame overlapping scan of `ZMod 4` by a 2-pixel probe on `ZMod 2`. -/
def witnessPatch (j : Fin 3) (t : ZMod 2) : ZMod 4 := (j.val : ZMod 4) + (t.val : ZMod 4)

theorem witnessPatch_def (j : Fin 3) (t : ZMod 2) :
    witnessPatch j t = (j.val : ZMod 4) + (t.val : ZMod 4) := by rfl

@[simp, grind =] theorem witnessPatch_apply (j : Fin 3) (t : ZMod 2) :
    witnessPatch j t = (j.val : ZMod 4) + (t.val : ZMod 4) := by rfl

/-- Non-degenerate 2-pixel probe on `ZMod 2`: `w = (1, 1 + i)`. -/
def probeWitness : EuclideanSpace ℂ (ZMod 2) :=
  WithLp.toLp 2 fun t : ZMod 2 ↦ if t = 0 then 1 else 1 + Complex.I

theorem probeWitness_def :
    probeWitness = WithLp.toLp 2 (fun t : ZMod 2 ↦ if t = 0 then 1 else 1 + Complex.I) := by rfl

@[simp, grind =] theorem probeWitness_apply (t : ZMod 2) :
    probeWitness t = if t = 0 then 1 else 1 + Complex.I := by rfl

/-- Non-degenerate 4-pixel probe on `ZMod 4`: `w = (1, 1 + i, 2, 1)`. -/
def probeWitness4 : EuclideanSpace ℂ (ZMod 4) :=
  WithLp.toLp 2 fun t : ZMod 4 ↦
    if t = 0 then 1 else if t = 1 then 1 + Complex.I else if t = 2 then 2 else 1

theorem probeWitness4_def :
    probeWitness4 = WithLp.toLp 2 (fun t : ZMod 4 ↦
      if t = 0 then 1 else if t = 1 then 1 + Complex.I else if t = 2 then 2 else 1) := by rfl

@[simp, grind =] theorem probeWitness4_apply (t : ZMod 4) :
    probeWitness4 t =
      if t = 0 then 1 else if t = 1 then 1 + Complex.I else if t = 2 then 2 else 1 := by rfl

/-- Non-degenerate 4-pixel sample on `ZMod 4`: `u = (1, 2, 1, 3)`. -/
def sampleWitness : EuclideanSpace ℂ (ZMod 4) :=
  WithLp.toLp 2 fun k : ZMod 4 ↦
    if k = 0 then 1 else if k = 1 then 2 else if k = 2 then 1 else 3

theorem sampleWitness_def :
    sampleWitness = WithLp.toLp 2 (fun k : ZMod 4 ↦
      if k = 0 then 1 else if k = 1 then 2 else if k = 2 then 1 else 3) := by rfl

@[simp, grind =] theorem sampleWitness_apply (k : ZMod 4) :
    sampleWitness k = if k = 0 then 1 else if k = 1 then 2 else if k = 2 then 1 else 3 := by rfl

/-- Each scan patch `witnessPatch j` is injective on `ZMod 2`. -/
theorem witnessPatch_injective (j : Fin 3) : Function.Injective (witnessPatch j) := by
  intro t₁ t₂ h
  fin_cases j <;> fin_cases t₁ <;> fin_cases t₂ <;> first | rfl | exact absurd h (by decide)

/-- Adjacent scan frames overlap at pixels `1` and `2` of `ZMod 4`. -/
theorem witnessPatch_overlap :
    witnessPatch 0 1 = witnessPatch 1 0 ∧ witnessPatch 1 1 = witnessPatch 2 0 := by
  constructor <;> decide

/-- `probeWitness` is nonzero. -/
theorem probeWitness_ne_zero : probeWitness ≠ 0 := by
  intro h; have h0 := congrFun (congrArg WithLp.ofLp h) (0 : ZMod 2); simp [probeWitness] at h0

/-- `probeWitness4` is nonzero. -/
theorem probeWitness4_ne_zero : probeWitness4 ≠ 0 := by
  intro h; have h0 := congrFun (congrArg WithLp.ofLp h) (0 : ZMod 4); simp [probeWitness4] at h0

/-- `sampleWitness` is nonzero. -/
theorem sampleWitness_ne_zero : sampleWitness ≠ 0 := by
  intro h; have h0 := congrFun (congrArg WithLp.ofLp h) (0 : ZMod 4); simp [sampleWitness] at h0

/-- Non-vacuity witness for `frogOp_periodic_ambiguity`: on `ZMod 4` with stride-2 scan
`s j = 2 * j.val` and non-constant 2-periodic modulation `g t = (-1)^(t.val % 2)`, the modulated
probe differs from `probeWitness4`, yet `frogOp s` produces the exact same output. -/
theorem frogOp_periodic_ambiguity_witness :
    let s : Fin 2 → ZMod 4 := fun j ↦ (2 * j.val : ZMod 4)
    let g : ZMod 4 → ℂ := fun t ↦ if t.val % 2 = 0 then 1 else -1
    hadamard (WithLp.toLp 2 fun t ↦ (g t)⁻¹) probeWitness4 ≠ probeWitness4 ∧
      frogOp s (hadamard (WithLp.toLp 2 fun t ↦ (g t)⁻¹) probeWitness4)
        (hadamard (WithLp.toLp 2 g) sampleWitness) =
      frogOp s probeWitness4 sampleWitness := by
  intro s g
  have hcases : ∀ x : ZMod 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide
  have hg0 : g 0 = 1 := by simp [g]
  have hg1 : g 1 = -1 := by
    have hv : (1 : ZMod 4).val % 2 ≠ 0 := by decide
    simp [g, hv]
  have hg2 : g 2 = 1 := by
    have hv : (2 : ZMod 4).val % 2 = 0 := by decide
    simp [g, hv]
  have hg3 : g 3 = -1 := by
    have hv : (3 : ZMod 4).val % 2 ≠ 0 := by decide
    simp [g, hv]
  refine ⟨?_, ?_⟩
  · intro h
    have h1 := congrFun (congrArg WithLp.ofLp h) (1 : ZMod 4)
    have h10 : (1 : ZMod 4) ≠ 0 := by decide
    simp only [hadamard_apply, hg1, probeWitness4_apply, h10, ↓reduceIte] at h1
    have him := congrArg Complex.im h1
    simp at him
    norm_num at him
  · have hneg1 : -(1 : ZMod 4) = 3 := by decide
    have hneg2 : -(2 : ZMod 4) = 2 := by decide
    have hg_per : ∀ (j : Fin 2) (t : ZMod 4), g (t - s j) = g t := by
      intro j t
      fin_cases j <;> rcases hcases t with rfl | rfl | rfl | rfl <;>
        simp only [s] <;> norm_num <;> simp only [hneg1, hneg2, hg0, hg1, hg2, hg3]
    have hg_ne : ∀ t : ZMod 4, g t ≠ 0 := by
      intro t
      rcases hcases t with rfl | rfl | rfl | rfl <;> simp only [hg0, hg1, hg2, hg3] <;> norm_num
    exact (frogOp_periodic_ambiguity s g hg_per hg_ne probeWitness4 sampleWitness).1

/-- The stacked ptychographic operator `ptychoOp (ZMod.unitaryDFT 2) witnessPatch probeWitness
sampleWitness` is nonzero. -/
theorem ptychoOp_witness_ne_zero :
    ptychoOp (ZMod.unitaryDFT 2) witnessPatch probeWitness sampleWitness ≠ 0 := by
  intro h0
  have hframe :
      frameOf (ptychoOp (ZMod.unitaryDFT 2) witnessPatch probeWitness sampleWitness) 0 = 0 := by
    rw [h0]; ext t; rw [frameOf_apply]; rfl
  rw [frameOf_ptychoOp, ptychoFrame_def] at hframe
  have hinner : hadamard probeWitness (patchCLM (witnessPatch 0) sampleWitness) = 0 := by
    simpa using congrArg (ZMod.unitaryDFT 2).symm hframe
  have hval := congrFun (congrArg WithLp.ofLp hinner) (0 : ZMod 2)
  simp [hadamard_apply, patchCLM_apply, probeWitness, sampleWitness] at hval

/-- The stacked Fourier ptychographic operator `fourierPtychoOp (ZMod.unitaryDFT 2)
(ZMod.unitaryDFT 4) witnessPatch probeWitness sampleWitness` is nonzero. -/
theorem fourierPtychoOp_witness_ne_zero :
    fourierPtychoOp (ZMod.unitaryDFT 2) (ZMod.unitaryDFT 4)
      witnessPatch probeWitness sampleWitness ≠ 0 := by
  intro h0
  have hframe :
      frameOf (fourierPtychoOp (ZMod.unitaryDFT 2) (ZMod.unitaryDFT 4)
        witnessPatch probeWitness sampleWitness) 0 = 0 := by
    rw [h0]; ext t; rw [frameOf_apply]; rfl
  rw [frameOf_fourierPtychoOp, fourierPtychoFrame_def] at hframe
  have hinner :
      hadamard (ZMod.unitaryDFT 2 probeWitness)
        (patchCLM (witnessPatch 0) (ZMod.unitaryDFT 4 sampleWitness)) = 0 := by
    simpa using congrArg (ZMod.unitaryDFT 2) hframe
  have hval := congrFun (congrArg WithLp.ofLp hinner) (0 : ZMod 2)
  have hp0 : witnessPatch 0 (0 : ZMod 2) = (0 : ZMod 4) := by decide
  simp only [hadamard_apply, patchCLM_apply, hp0, ZMod.unitaryDFT_apply,
    ZMod.dft_eq_addCharDft, map_zero, AddChar.dft_apply, AddChar.zero_apply, one_smul,
    WithLp.ofLp_zero, Pi.zero_apply] at hval
  have hs2 : (Real.sqrt 2 : ℂ)⁻¹ ≠ 0 := by
    refine inv_ne_zero ?_
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hs4 : (Real.sqrt 4 : ℂ)⁻¹ ≠ 0 := by
    refine inv_ne_zero ?_
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 4)).ne'
  rcases mul_eq_zero.mp hval with hA | hB
  · rcases mul_eq_zero.mp hA with h | h
    · exact hs2 h
    · have h01 : (0 : ZMod 2) ≠ 1 := by decide
      rw [sum_zmod2] at h
      simp only [probeWitness_apply, ↓reduceIte, h01.symm] at h
      have hre := congrArg Complex.re h
      norm_num at hre
  · rcases mul_eq_zero.mp hB with h | h
    · exact hs4 h
    · have h01 : (0 : ZMod 4) ≠ 1 := by decide
      have h02 : (0 : ZMod 4) ≠ 2 := by decide
      have h03 : (0 : ZMod 4) ≠ 3 := by decide
      have h12 : (1 : ZMod 4) ≠ 2 := by decide
      have h13 : (1 : ZMod 4) ≠ 3 := by decide
      have h23 : (2 : ZMod 4) ≠ 3 := by decide
      rw [sum_zmod4] at h
      simp only [sampleWitness_apply, ↓reduceIte,
        h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm] at h
      norm_num at h

/-- The stacked FROG operator `frogOp (fun j : Fin 2 ↦ (2 * j.val : ZMod 4)) probeWitness4
sampleWitness` is nonzero. -/
theorem frogOp_witness_ne_zero :
    frogOp (fun j : Fin 2 ↦ (2 * j.val : ZMod 4)) probeWitness4 sampleWitness ≠ 0 := by
  intro h0
  have hframe :
      frameOf (frogOp (fun j : Fin 2 ↦ (2 * j.val : ZMod 4)) probeWitness4 sampleWitness) 0 =
        0 := by
    rw [h0]; ext t; rw [frameOf_apply]; rfl
  rw [frameOf_frogOp, frogFrame, ptychoFrame_def] at hframe
  have hinner :
      hadamard probeWitness4
        (patchCLM (fun t : ZMod 4 ↦ t - (2 * (0 : Fin 2).val : ZMod 4)) sampleWitness) = 0 := by
    simpa using congrArg (ZMod.unitaryDFT 4).symm hframe
  have hval := congrFun (congrArg WithLp.ofLp hinner) (0 : ZMod 4)
  simp [hadamard_apply, patchCLM_apply, probeWitness4_apply, sampleWitness_apply] at hval

/-- The cyclic convolution operator `convOp probeWitness4 sampleWitness` is nonzero. -/
theorem convOp_witness_ne_zero :
    convOp probeWitness4 sampleWitness ≠ 0 := by
  intro h0
  have hval := congrFun (congrArg WithLp.ofLp h0) (0 : ZMod 4)
  rw [convOp_apply, sum_zmod4] at hval
  have h01 : (0 : ZMod 4) ≠ 1 := by decide
  have h02 : (0 : ZMod 4) ≠ 2 := by decide
  have h03 : (0 : ZMod 4) ≠ 3 := by decide
  have h12 : (1 : ZMod 4) ≠ 2 := by decide
  have h13 : (1 : ZMod 4) ≠ 3 := by decide
  have h23 : (2 : ZMod 4) ≠ 3 := by decide
  have hsub1 : (0 : ZMod 4) - 1 = 3 := by decide
  have hsub2 : (0 : ZMod 4) - 2 = 2 := by decide
  have hsub3 : (0 : ZMod 4) - 3 = 1 := by decide
  simp only [probeWitness4_apply, sampleWitness_apply,
    sub_zero, hsub1, hsub2, hsub3, ↓reduceIte,
    h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm] at hval
  have hre := congrArg Complex.re hval
  norm_num at hre

/-- Positive overlap illumination witness: pixel `1 : ZMod 4` receives strictly positive combined
probe intensity across the 3 scan frames. -/
theorem witness_overlap_illumination_pos :
    0 < ∑ j : Fin 3, realPatchAdj (witnessPatch j) (vecNormSq probeWitness) (1 : ZMod 4) := by
  have hterm : 0 < realPatchAdj (witnessPatch 1) (vecNormSq probeWitness) (1 : ZMod 4) := by
    have hp10 : witnessPatch 1 0 = 1 := by decide
    have hnorm :
        realPatchAdj (witnessPatch 1) (vecNormSq probeWitness) (witnessPatch 1 0) =
          vecNormSq probeWitness 0 := by
      rw [← vecNormSq_patchAdjCLM_of_injective (witnessPatch_injective 1), vecNormSq_apply,
        patchAdjCLM_apply_of_injective (witnessPatch_injective 1), vecNormSq_apply]
    rw [← hp10, hnorm, vecNormSq_apply]; simp [probeWitness]
  have hnonneg :
      ∀ j : Fin 3, 0 ≤ realPatchAdj (witnessPatch j) (vecNormSq probeWitness) (1 : ZMod 4) :=
    fun j ↦ by rw [realPatchAdj_apply]; exact Finset.sum_nonneg fun t _ ↦ vecNormSq_nonneg _ t
  exact Finset.sum_pos' (fun j _ ↦ hnonneg j) ⟨1, Finset.mem_univ 1, hterm⟩

end ConcreteWitness

end Papers.arxiv_2211_06619
