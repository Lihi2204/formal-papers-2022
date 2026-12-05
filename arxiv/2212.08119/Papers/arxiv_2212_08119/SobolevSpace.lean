module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sachin Shivakumar, Amritam Das, and Matthew M. Peet, "Representation of linear PDEs with spatial
integral terms as Partial Integral Equations", arXiv:2212.08119 (v1),
https://arxiv.org/abs/2212.08119. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2212_08119.SobolevTraces

/-!
# Primitive Constructors and Composite Sobolev State Space $W^n[a, b]$

This module constructs primitives in $W_1^m[a, b]$ and $W_2^m[a, b]$ from prescribed left endpoint
traces and highest weak derivatives, and defines the composite Sobolev state space
$W^n[a, b] = W_0^{n_0}[a, b] \times W_1^{n_1}[a, b] \times W_2^{n_2}[a, b]$, the differential
operator $\mathcal{D}$, the Sobolev norm $\|\cdot\|_H$, and the $X$-inner product
$\langle \cdot, \cdot \rangle_X$.

## Main declarations

- **Primitive constructors**: `IntervalH1.ofPrimitive`, `IntervalH1.deriv_ofPrimitive`,
  `IntervalH1.evalLeft_ofPrimitive`, `IntervalH2.ofPrimitive`, `IntervalH2.deriv2_ofPrimitive`,
  `IntervalH2.evalLeft_ofPrimitive`, `IntervalH2.derivEvalLeft_ofPrimitive`.
- **Composite Sobolev state space**: `SobolevState`, `SobolevState.toL2`, `SobolevState.diffOp`,
  `SobolevState.normH`, `SobolevState.innerX`, `SobolevState.normX`.

## Source correspondence

- `integral_representation_acc2023.tex` (`arXiv:2212.08119v1`):
  - Section IV: composite Sobolev state space $W^n[a, b]$ and differential
    operator $\mathcal{D}$.
  - Section VI: Sobolev norm $\|\cdot\|_H$ and $X$-inner product
    $\langle \cdot, \cdot \rangle_X$.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_08119

open MeasureTheory TauCeti

/-! ### Primitive constructors from $L_2^m[a, b]$ data -/

private lemma scalar_primitive_exists {a b : ℝ} (hab : a ≤ b) (c₀ : ℝ)
    (g : Lp ℝ 2 (volume.restrict (Set.Ioo a b))) :
    ∃ f : ScalarH1 a b,
      (W1p.value f : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo a b)] (fun s ↦ c₀ + ∫ θ in a..s, g θ) ∧
      W1p.gradient f = g := by
  have hint : IntegrableOn g (Set.Ioo a b) volume :=
    memLp_one_iff_integrable.mp ((Lp.memLp g).mono_exponent one_le_two)
  have hprim_weak : HasWeakLineDerivOn volume (openInterval a b)
      (fun s ↦ c₀ + ∫ θ in a..s, g θ) g 1 := by
    have h0 : HasWeakLineDerivOn volume (openInterval a b) (fun _ ↦ c₀) 0 1 :=
      hasWeakLineDerivOn_const c₀
    have h1 := hasWeakLineDerivOn_intervalIntegral_left hint
    convert h0.add h1 using 1
    ext x
    simp
  have hcont : ContinuousOn (fun s ↦ c₀ + ∫ θ in a..s, g θ) (Set.Icc a b) := by
    refine continuousOn_const.add ?_
    have hint_Icc : IntegrableOn (g : ℝ → ℝ) (Set.Icc a b) volume :=
      integrableOn_Icc_of_integrableOn_Ioo hint
    have hc := intervalIntegral.continuousOn_primitive_interval (a := a) (b := b)
      (by rwa [Set.uIcc_of_le hab])
    rwa [Set.uIcc_of_le hab] at hc
  have hmem_v : MemLp (fun s ↦ c₀ + ∫ θ in a..s, g θ) 2 (volume.restrict (openInterval a b)) := by
    rcases isCompact_Icc.exists_bound_of_continuousOn hcont with ⟨C, hC⟩
    refine (memLp_top_of_bound
      ((hcont.mono Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) C
      ?_).mono_exponent le_top
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact hC s (Set.Ioo_subset_Icc_self hs)
  have hweak_f : HasWeakFDerivOn volume (openInterval a b)
      (fun s ↦ c₀ + ∫ θ in a..s, g θ) (fun x ↦ innerSL ℝ (g x)) := by
    rw [hasWeakFDerivOn_iff]
    intro v
    convert hprim_weak.smul_direction v using 1
    · ext x
      simp
    · simp
  have hmem_g : MemLp (fun x ↦ innerSL ℝ (g x)) 2 (volume.restrict (openInterval a b)) := by
    have hclm := Lp.memLp (ContinuousLinearMap.compLpL (μ := volume.restrict (Set.Ioo a b)) 2
      (innerSL ℝ (E := ℝ)) g)
    refine hclm.ae_eq ?_
    exact ContinuousLinearMap.coeFn_compLpL (μ := volume.restrict (Set.Ioo a b)) (p := 2)
      (innerSL ℝ (E := ℝ)) g
  obtain ⟨f, hfval, hfgrad⟩ :=
    W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hmem_v hmem_g hweak_f
  refine ⟨f, hfval, Lp.ext_iff.mpr ?_⟩
  filter_upwards [hfgrad] with x hx
  apply ext_inner_right ℝ
  intro y
  rw [hx, InnerProductSpace.toDual_symm_apply, innerSL_apply_apply]

/-- Constructs `u : IntervalH1 a b m` with prescribed left trace `c₀` and weak derivative `g`. -/
def IntervalH1.ofPrimitive {a b : ℝ} {m : ℕ} (hab : a ≤ b)
    (c₀ : EuclideanSpace ℝ (Fin m)) (g : IntervalL2 a b m) : IntervalH1 a b m :=
  WithLp.toLp 2 (fun i : Fin m ↦
    Classical.choose (scalar_primitive_exists hab (c₀ i)
      ((euclidCoordCLM i).compLpL 2 (volume.restrict (Set.Ioo a b)) g)))

@[simp]
theorem IntervalH1.deriv_ofPrimitive {a b : ℝ} {m : ℕ} (hab : a ≤ b)
    (c₀ : EuclideanSpace ℝ (Fin m)) (g : IntervalL2 a b m) :
    IntervalH1.deriv (IntervalH1.ofPrimitive hab c₀ g) = g := by
  apply Lp.ext_iff.mpr
  have hcoord : ∀ i : Fin m, ∀ᵐ s ∂volume.restrict (Set.Ioo a b),
      IntervalH1.deriv (IntervalH1.ofPrimitive hab c₀ g) s i = g s i := by
    intro i
    have h1 := IntervalH1.coeFn_deriv_coord (IntervalH1.ofPrimitive hab c₀ g) i
    have h2 : W1p.gradient ((IntervalH1.ofPrimitive hab c₀ g) i) =
        (euclidCoordCLM i).compLpL 2 (volume.restrict (Set.Ioo a b)) g :=
      (Classical.choose_spec (scalar_primitive_exists hab (c₀ i)
        ((euclidCoordCLM i).compLpL 2 (volume.restrict (Set.Ioo a b)) g))).2
    have h3 := (euclidCoordCLM i).coeFn_compLpL g
    filter_upwards [h1, h3] with s hs1 hs3
    rw [hs1, h2, hs3, euclidCoordCLM_apply]
  have hall := ae_all_iff.mpr hcoord
  filter_upwards [hall] with s hs
  ext i
  exact hs i

theorem IntervalH1.value_ofPrimitive_ae {a b : ℝ} {m : ℕ} (hab : a ≤ b)
    (c₀ : EuclideanSpace ℝ (Fin m)) (g : IntervalL2 a b m) :
    (IntervalH1.value (IntervalH1.ofPrimitive hab c₀ g) : ℝ → EuclideanSpace ℝ (Fin m)) =ᵐ[
      volume.restrict (Set.Ioo a b)] fun s ↦ c₀ + ∫ θ in a..s, g θ := by
  have hcoord : ∀ i : Fin m, ∀ᵐ s ∂volume.restrict (Set.Ioo a b),
      IntervalH1.value (IntervalH1.ofPrimitive hab c₀ g) s i =
        (c₀ + ∫ θ in a..s, g θ) i := by
    intro i
    have h1 := IntervalH1.coeFn_value_coord (IntervalH1.ofPrimitive hab c₀ g) i
    have h2 := (Classical.choose_spec (scalar_primitive_exists hab (c₀ i)
      ((euclidCoordCLM i).compLpL 2 (volume.restrict (Set.Ioo a b)) g))).1
    have hint_ab := IntervalL2.intervalIntegrable hab g
    filter_upwards [h1, h2, ae_restrict_mem measurableSet_Ioo] with s hs1 hs2 hmem
    rw [hs1]
    have h2s : (W1p.value ((IntervalH1.ofPrimitive hab c₀ g) i) : ℝ → ℝ) s =
        c₀ i + ∫ θ in a..s,
          ((euclidCoordCLM i).compLpL 2 (volume.restrict (Set.Ioo a b)) g) θ := hs2
    rw [h2s, PiLp.add_apply]
    have hint_as : IntervalIntegrable g volume a s := by
      refine hint_ab.mono_set ?_
      rw [Set.uIcc_of_le hab, Set.uIcc_of_le hmem.1.le]
      exact Set.Icc_subset_Icc le_rfl hmem.2.le
    have hcomm : (∫ θ in a..s, g θ) i =
        ∫ θ in a..s,
          ((euclidCoordCLM i).compLpL 2 (volume.restrict (Set.Ioo a b)) g) θ := by
      have hc := ((euclidCoordCLM i).intervalIntegral_comp_comm hint_as).symm
      rw [euclidCoordCLM_apply] at hc
      rw [hc]
      refine intervalIntegral_congr_ae_Ioo (Set.left_mem_Icc.mpr hab)
        (Set.Ioo_subset_Icc_self hmem) ?_
      filter_upwards [(euclidCoordCLM i).coeFn_compLpL g] with θ hθ
      exact hθ.symm
    rw [hcomm]
  have hall := ae_all_iff.mpr hcoord
  filter_upwards [hall] with s hs
  ext i
  exact hs i

@[simp]
theorem IntervalH1.evalLeft_ofPrimitive {a b : ℝ} {m : ℕ} (hab : a < b)
    (c₀ : EuclideanSpace ℝ (Fin m)) (g : IntervalL2 a b m) :
    IntervalH1.evalLeft (IntervalH1.ofPrimitive hab.le c₀ g) = c₀ := by
  have hcont : ContinuousOn (fun s ↦ c₀ + ∫ θ in a..s, g θ) (Set.Icc a b) := by
    refine continuousOn_const.add ?_
    have hint_Icc : IntegrableOn (g : ℝ → EuclideanSpace ℝ (Fin m)) (Set.Icc a b) volume :=
      integrableOn_Icc_of_integrableOn_Ioo (IntervalL2.integrableOn_Ioo g)
    have hc := intervalIntegral.continuousOn_primitive_interval (a := a) (b := b)
      (by rwa [Set.uIcc_of_le hab.le])
    rwa [Set.uIcc_of_le hab.le] at hc
  have heq := IntervalH1.eqOn_contRep_of_ae_eq hab (IntervalH1.ofPrimitive hab.le c₀ g) hcont
    (IntervalH1.value_ofPrimitive_ae hab.le c₀ g) (Set.left_mem_Icc.mpr hab.le)
  simpa [IntervalH1.evalLeft_def] using heq

private def scalarH2_ofPrimitive {a b : ℝ} (u1i wi : ScalarH1 a b)
    (h : W1p.gradient u1i = W1p.value wi) : ScalarH2 a b :=
  Wkp.mk 0 u1i
    (ContinuousLinearMap.compLpL (μ := volume.restrict (Set.Ioo a b)) 2
      (innerSL ℝ (E := ℝ)) (W1p.gradient wi))
    (by
      rw [Wkp.iteratedGradient_zero u1i, h]
      refine (W1p.hasWeakFDerivOn wi).congr_ae_deriv ?_
      exact (ContinuousLinearMap.coeFn_compLpL (μ := volume.restrict (Set.Ioo a b)) (p := 2)
        (innerSL ℝ (E := ℝ)) (W1p.gradient wi)).symm)

/-- Constructs `u : IntervalH2 a b m` with prescribed left trace `c₀`, left derivative trace `c₁`,
and weak second derivative `g`. -/
def IntervalH2.ofPrimitive {a b : ℝ} {m : ℕ} (hab : a ≤ b)
    (c₀ c₁ : EuclideanSpace ℝ (Fin m)) (g : IntervalL2 a b m) : IntervalH2 a b m :=
  WithLp.toLp 2 (fun i : Fin m ↦
    scalarH2_ofPrimitive
      (IntervalH1.ofPrimitive hab c₀ (IntervalH1.value (IntervalH1.ofPrimitive hab c₁ g)) i)
      (IntervalH1.ofPrimitive hab c₁ g i)
      (by
        have h1 : W1p.gradient
            ((IntervalH1.ofPrimitive hab c₀
              (IntervalH1.value (IntervalH1.ofPrimitive hab c₁ g))) i) =
            (euclidCoordCLM i).compLpL 2 (volume.restrict (Set.Ioo a b))
              (IntervalH1.value (IntervalH1.ofPrimitive hab c₁ g)) :=
          (Classical.choose_spec (scalar_primitive_exists hab (c₀ i) _)).2
        rw [h1]
        apply Lp.ext_iff.mpr
        have ha := (euclidCoordCLM i).coeFn_compLpL
          (IntervalH1.value (IntervalH1.ofPrimitive hab c₁ g))
        have hb := IntervalH1.coeFn_value_coord (IntervalH1.ofPrimitive hab c₁ g) i
        filter_upwards [ha, hb] with s hsa hsb
        rw [hsa, euclidCoordCLM_apply, hsb]))

@[simp]
theorem IntervalH2.lowerOrder_ofPrimitive {a b : ℝ} {m : ℕ} (hab : a ≤ b)
    (c₀ c₁ : EuclideanSpace ℝ (Fin m)) (g : IntervalL2 a b m) :
    IntervalH2.lowerOrder (IntervalH2.ofPrimitive hab c₀ c₁ g) =
      IntervalH1.ofPrimitive hab c₀ (IntervalH1.value (IntervalH1.ofPrimitive hab c₁ g)) := by
  apply PiLp.ext
  intro i
  simp only [IntervalH2.lowerOrder_def, IntervalH2.ofPrimitive, scalarH2_ofPrimitive,
    WithLp.ofLp_toLp]
  exact Wkp.lowerOrder_mk 0 _ _ _

@[simp]
theorem IntervalH2.deriv2_ofPrimitive {a b : ℝ} {m : ℕ} (hab : a ≤ b)
    (c₀ c₁ : EuclideanSpace ℝ (Fin m)) (g : IntervalL2 a b m) :
    IntervalH2.deriv2 (IntervalH2.ofPrimitive hab c₀ c₁ g) = g := by
  apply Lp.ext_iff.mpr
  have hcoord : ∀ i : Fin m, ∀ᵐ s ∂volume.restrict (Set.Ioo a b),
      IntervalH2.deriv2 (IntervalH2.ofPrimitive hab c₀ c₁ g) s i = g s i := by
    intro i
    let wi : ScalarH1 a b := IntervalH1.ofPrimitive hab c₁ g i
    have h1 : Wkp.iteratedGradient 1 (IntervalH2.ofPrimitive hab c₀ c₁ g i) =
        ContinuousLinearMap.compLpL (μ := volume.restrict (Set.Ioo a b)) 2
          (innerSL ℝ (E := ℝ)) (W1p.gradient wi) := by
      simp only [IntervalH2.ofPrimitive, scalarH2_ofPrimitive, WithLp.ofLp_toLp]
      exact Wkp.iteratedGradient_mk 0 _ _ _
    have h2 : W1p.gradient wi =
        (euclidCoordCLM i).compLpL 2 (volume.restrict (Set.Ioo a b)) g :=
      (Classical.choose_spec (scalar_primitive_exists hab (c₁ i) _)).2
    have ha := IntervalH2.coeFn_deriv2_coord (IntervalH2.ofPrimitive hab c₀ c₁ g) i
    have hb := ContinuousLinearMap.coeFn_compLpL (μ := volume.restrict (Set.Ioo a b)) (p := 2)
      (innerSL ℝ (E := ℝ)) (W1p.gradient wi)
    have hc := (euclidCoordCLM i).coeFn_compLpL g
    filter_upwards [ha, hb, hc] with s hsa hsb hsc
    rw [hsa, h1, hsb, h2, hsc, euclidCoordCLM_apply, innerSL_apply_apply]
    simp
  have hall := ae_all_iff.mpr hcoord
  filter_upwards [hall] with s hs
  ext i
  exact hs i

@[simp]
theorem IntervalH2.evalLeft_ofPrimitive {a b : ℝ} {m : ℕ} (hab : a < b)
    (c₀ c₁ : EuclideanSpace ℝ (Fin m)) (g : IntervalL2 a b m) :
    IntervalH2.evalLeft (IntervalH2.ofPrimitive hab.le c₀ c₁ g) = c₀ := by
  rw [IntervalH2.evalLeft_def, IntervalH2.lowerOrder_ofPrimitive]
  exact IntervalH1.evalLeft_ofPrimitive hab c₀ _

@[simp]
theorem IntervalH2.derivEvalLeft_ofPrimitive {a b : ℝ} {m : ℕ} (hab : a < b)
    (c₀ c₁ : EuclideanSpace ℝ (Fin m)) (g : IntervalL2 a b m) :
    IntervalH2.derivEvalLeft (IntervalH2.ofPrimitive hab.le c₀ c₁ g) = c₁ := by
  have hdh1 : IntervalH2.derivH1 (IntervalH2.ofPrimitive hab.le c₀ c₁ g) =
      IntervalH1.ofPrimitive hab.le c₁ g := by
    apply PiLp.ext
    intro i
    apply W1p.ext_value
    apply Lp.ext_iff.mpr
    have ha := IntervalH1.coeFn_value_coord
      (IntervalH2.derivH1 (IntervalH2.ofPrimitive hab.le c₀ c₁ g)) i
    have hb := IntervalH1.coeFn_value_coord (IntervalH1.ofPrimitive hab.le c₁ g) i
    filter_upwards [ha, hb] with s hsa hsb
    rw [← hsa, IntervalH2.value_derivH1, IntervalH2.deriv_def, IntervalH2.lowerOrder_ofPrimitive,
      IntervalH1.deriv_ofPrimitive, hsb]
  rw [IntervalH2.derivEvalLeft_def, hdh1]
  exact IntervalH1.evalLeft_ofPrimitive hab c₁ g

/-! ### Composite Sobolev space $W^n[a, b]$, Sobolev norm $\|\cdot\|_H$, and $X$-inner product -/

/-- The composite Sobolev state space
$W^n[a, b] = W_0^{n_0}[a, b] \times W_1^{n_1}[a, b] \times W_2^{n_2}[a, b]$
for continuity index $n = (n_0, n_1, n_2) \in \mathbb{N}^3$. -/
@[ext]
structure SobolevState (a b : ℝ) (n₀ n₁ n₂ : ℕ) : Type where
  /-- Zero-order component $\mathbf{x}_0 \in W_0^{n_0}[a, b]$. -/
  x0 : IntervalH0 a b n₀
  /-- First-order component $\mathbf{x}_1 \in W_1^{n_1}[a, b]$. -/
  x1 : IntervalH1 a b n₁
  /-- Second-order component $\mathbf{x}_2 \in W_2^{n_2}[a, b]$. -/
  x2 : IntervalH2 a b n₂

instance {a b : ℝ} {n₀ n₁ n₂ : ℕ} : Zero (SobolevState a b n₀ n₁ n₂) :=
  ⟨⟨0, 0, 0⟩⟩

instance {a b : ℝ} {n₀ n₁ n₂ : ℕ} : Add (SobolevState a b n₀ n₁ n₂) :=
  ⟨fun x y ↦ ⟨x.x0 + y.x0, x.x1 + y.x1, x.x2 + y.x2⟩⟩

instance {a b : ℝ} {n₀ n₁ n₂ : ℕ} : Sub (SobolevState a b n₀ n₁ n₂) :=
  ⟨fun x y ↦ ⟨x.x0 - y.x0, x.x1 - y.x1, x.x2 - y.x2⟩⟩

instance {a b : ℝ} {n₀ n₁ n₂ : ℕ} : SMul ℝ (SobolevState a b n₀ n₁ n₂) :=
  ⟨fun c x ↦ ⟨c • x.x0, c • x.x1, c • x.x2⟩⟩

@[simp]
theorem SobolevState.zero_x0 {a b : ℝ} {n₀ n₁ n₂ : ℕ} :
    (0 : SobolevState a b n₀ n₁ n₂).x0 = 0 := rfl

@[simp]
theorem SobolevState.zero_x1 {a b : ℝ} {n₀ n₁ n₂ : ℕ} :
    (0 : SobolevState a b n₀ n₁ n₂).x1 = 0 := rfl

@[simp]
theorem SobolevState.zero_x2 {a b : ℝ} {n₀ n₁ n₂ : ℕ} :
    (0 : SobolevState a b n₀ n₁ n₂).x2 = 0 := rfl

@[simp]
theorem SobolevState.add_x0 {a b : ℝ} {n₀ n₁ n₂ : ℕ} (x y : SobolevState a b n₀ n₁ n₂) :
    (x + y).x0 = x.x0 + y.x0 := rfl

@[simp]
theorem SobolevState.add_x1 {a b : ℝ} {n₀ n₁ n₂ : ℕ} (x y : SobolevState a b n₀ n₁ n₂) :
    (x + y).x1 = x.x1 + y.x1 := rfl

@[simp]
theorem SobolevState.add_x2 {a b : ℝ} {n₀ n₁ n₂ : ℕ} (x y : SobolevState a b n₀ n₁ n₂) :
    (x + y).x2 = x.x2 + y.x2 := rfl

@[simp]
theorem SobolevState.smul_x0 {a b : ℝ} {n₀ n₁ n₂ : ℕ} (c : ℝ)
    (x : SobolevState a b n₀ n₁ n₂) :
    (c • x).x0 = c • x.x0 := rfl

@[simp]
theorem SobolevState.smul_x1 {a b : ℝ} {n₀ n₁ n₂ : ℕ} (c : ℝ)
    (x : SobolevState a b n₀ n₁ n₂) :
    (c • x).x1 = c • x.x1 := rfl

@[simp]
theorem SobolevState.smul_x2 {a b : ℝ} {n₀ n₁ n₂ : ℕ} (c : ℝ)
    (x : SobolevState a b n₀ n₁ n₂) :
    (c • x).x2 = c • x.x2 := rfl

/-- Embeds a composite Sobolev state $\mathbf{x} \in W^n[a, b]$ into
$L_2^{n_0 + n_1 + n_2}[a, b]$. -/
@[expose] def SobolevState.toL2 {a b : ℝ} {n₀ n₁ n₂ : ℕ} (x : SobolevState a b n₀ n₁ n₂) :
    IntervalL2 a b (n₀ + n₁ + n₂) :=
  IntervalL2.incl30 x.x0 + IntervalL2.incl31 (IntervalH1.value x.x1) +
    IntervalL2.incl32 (IntervalH2.value x.x2)

/-- Unfolding identity for `SobolevState.toL2`. -/
theorem SobolevState.toL2_def {a b : ℝ} {n₀ n₁ n₂ : ℕ} (x : SobolevState a b n₀ n₁ n₂) :
    SobolevState.toL2 x =
      IntervalL2.incl30 x.x0 + IntervalL2.incl31 (IntervalH1.value x.x1) +
        IntervalL2.incl32 (IntervalH2.value x.x2) := by
  rfl

/-- Highest-derivative differential operator
$\mathcal{D}\mathbf{x} = \mathrm{col}(\mathbf{x}_0, \partial_s \mathbf{x}_1,
\partial_s^2 \mathbf{x}_2) \in L_2^{n_0 + n_1 + n_2}[a, b]$. -/
@[expose] def SobolevState.diffOp {a b : ℝ} {n₀ n₁ n₂ : ℕ} (x : SobolevState a b n₀ n₁ n₂) :
    IntervalL2 a b (n₀ + n₁ + n₂) :=
  IntervalL2.incl30 x.x0 + IntervalL2.incl31 (IntervalH1.deriv x.x1) +
    IntervalL2.incl32 (IntervalH2.deriv2 x.x2)

/-- Unfolding identity for `SobolevState.diffOp`. -/
theorem SobolevState.diffOp_def {a b : ℝ} {n₀ n₁ n₂ : ℕ} (x : SobolevState a b n₀ n₁ n₂) :
    SobolevState.diffOp x =
      IntervalL2.incl30 x.x0 + IntervalL2.incl31 (IntervalH1.deriv x.x1) +
        IntervalL2.incl32 (IntervalH2.deriv2 x.x2) := by
  rfl

/-- Standard Sobolev norm
$\|\mathbf{x}\|_H = \sum_{i=0}^2 \sum_{j=0}^i \|\partial_s^j \mathbf{x}_i\|_{L_2}$
on $W^n[a, b]$. -/
@[expose] def SobolevState.normH {a b : ℝ} {n₀ n₁ n₂ : ℕ} (x : SobolevState a b n₀ n₁ n₂) : ℝ :=
  ‖x.x0‖ + (‖IntervalH1.value x.x1‖ + ‖IntervalH1.deriv x.x1‖) +
    (‖IntervalH2.value x.x2‖ + ‖IntervalH2.deriv x.x2‖ + ‖IntervalH2.deriv2 x.x2‖)

/-- Unfolding identity for `SobolevState.normH`. -/
theorem SobolevState.normH_def {a b : ℝ} {n₀ n₁ n₂ : ℕ} (x : SobolevState a b n₀ n₁ n₂) :
    SobolevState.normH x =
      ‖x.x0‖ + (‖IntervalH1.value x.x1‖ + ‖IntervalH1.deriv x.x1‖) +
        (‖IntervalH2.value x.x2‖ + ‖IntervalH2.deriv x.x2‖ + ‖IntervalH2.deriv2 x.x2‖) := by
  rfl

/-- The $X$-inner product $\langle \mathbf{x}, \mathbf{y} \rangle_X :=
\sum_{i=0}^2 \langle \partial_s^i \mathbf{x}_i, \partial_s^i \mathbf{y}_i \rangle_{L_2} =
\langle \mathcal{D}\mathbf{x}, \mathcal{D}\mathbf{y} \rangle_{L_2}$ on $W^n[a, b]$. -/
@[expose] def SobolevState.innerX {a b : ℝ} {n₀ n₁ n₂ : ℕ} (x y : SobolevState a b n₀ n₁ n₂) : ℝ :=
  inner ℝ x.x0 y.x0 + inner ℝ (IntervalH1.deriv x.x1) (IntervalH1.deriv y.x1) +
    inner ℝ (IntervalH2.deriv2 x.x2) (IntervalH2.deriv2 y.x2)

/-- The $X$-norm $\|\mathbf{x}\|_X := \|\mathcal{D}\mathbf{x}\|_{L_2}$ on $W^n[a, b]$. -/
@[expose] def SobolevState.normX {a b : ℝ} {n₀ n₁ n₂ : ℕ} (x : SobolevState a b n₀ n₁ n₂) : ℝ :=
  ‖SobolevState.diffOp x‖

/-- Unfolding identity for `SobolevState.normX`. -/
theorem SobolevState.normX_def {a b : ℝ} {n₀ n₁ n₂ : ℕ} (x : SobolevState a b n₀ n₁ n₂) :
    SobolevState.normX x = ‖SobolevState.diffOp x‖ := by
  rfl

@[simp]
theorem SobolevState.diffOp_zero {a b : ℝ} {n₀ n₁ n₂ : ℕ} :
    SobolevState.diffOp (0 : SobolevState a b n₀ n₁ n₂) = 0 := by
  simp [SobolevState.diffOp]

@[simp]
theorem SobolevState.diffOp_add {a b : ℝ} {n₀ n₁ n₂ : ℕ}
    (x y : SobolevState a b n₀ n₁ n₂) :
    SobolevState.diffOp (x + y) = SobolevState.diffOp x + SobolevState.diffOp y := by
  simp only [SobolevState.diffOp, SobolevState.add_x0, SobolevState.add_x1, SobolevState.add_x2,
    map_add, IntervalH1.deriv_add, IntervalH2.deriv2_add]
  abel

@[simp]
theorem SobolevState.diffOp_smul {a b : ℝ} {n₀ n₁ n₂ : ℕ} (c : ℝ)
    (x : SobolevState a b n₀ n₁ n₂) :
    SobolevState.diffOp (c • x) = c • SobolevState.diffOp x := by
  simp only [SobolevState.diffOp, SobolevState.smul_x0, SobolevState.smul_x1, SobolevState.smul_x2,
    map_smul, IntervalH1.deriv_smul, IntervalH2.deriv2_smul, smul_add]

@[simp]
theorem SobolevState.toL2_zero {a b : ℝ} {n₀ n₁ n₂ : ℕ} :
    SobolevState.toL2 (0 : SobolevState a b n₀ n₁ n₂) = 0 := by
  simp [SobolevState.toL2]

@[simp]
theorem SobolevState.toL2_add {a b : ℝ} {n₀ n₁ n₂ : ℕ}
    (x y : SobolevState a b n₀ n₁ n₂) :
    SobolevState.toL2 (x + y) = SobolevState.toL2 x + SobolevState.toL2 y := by
  simp only [SobolevState.toL2, SobolevState.add_x0, SobolevState.add_x1, SobolevState.add_x2,
    map_add, IntervalH1.value_add, IntervalH2.value_add]
  abel

@[simp]
theorem SobolevState.toL2_smul {a b : ℝ} {n₀ n₁ n₂ : ℕ} (c : ℝ)
    (x : SobolevState a b n₀ n₁ n₂) :
    SobolevState.toL2 (c • x) = c • SobolevState.toL2 x := by
  simp only [SobolevState.toL2, SobolevState.smul_x0, SobolevState.smul_x1, SobolevState.smul_x2,
    map_smul, IntervalH1.value_smul, IntervalH2.value_smul, smul_add]

/-- Identity $\langle \mathbf{x}, \mathbf{y} \rangle_X =
\langle \mathcal{D}\mathbf{x}, \mathcal{D}\mathbf{y} \rangle_{L_2}$. -/
theorem SobolevState.innerX_eq_inner_diffOp {a b : ℝ} {n₀ n₁ n₂ : ℕ}
    (x y : SobolevState a b n₀ n₁ n₂) :
    SobolevState.innerX x y = inner ℝ (SobolevState.diffOp x) (SobolevState.diffOp y) := by
  rw [IntervalL2.inner_split3 (SobolevState.diffOp x) (SobolevState.diffOp y)]
  simp [SobolevState.innerX, SobolevState.diffOp]

/-- Identity $\|\mathbf{x}\|_X^2 = \langle \mathbf{x}, \mathbf{x} \rangle_X$. -/
theorem SobolevState.normX_sq_eq_innerX {a b : ℝ} {n₀ n₁ n₂ : ℕ}
    (x : SobolevState a b n₀ n₁ n₂) :
    SobolevState.normX x ^ 2 = SobolevState.innerX x x := by
  rw [SobolevState.normX, ← real_inner_self_eq_norm_sq, SobolevState.innerX_eq_inner_diffOp]

end Papers.arxiv_2212_08119
