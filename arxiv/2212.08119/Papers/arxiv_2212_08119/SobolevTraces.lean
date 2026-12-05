module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sachin Shivakumar, Amritam Das, and Matthew M. Peet, "Representation of linear PDEs with spatial
integral terms as Partial Integral Equations", arXiv:2212.08119 (v1),
https://arxiv.org/abs/2212.08119. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.MeasureTheory.Integral.Prod
public import Papers.arxiv_2212_08119.BlockSplitting
public import TauCeti.Analysis.Sobolev.W1p.Basic
public import TauCeti.Analysis.Sobolev.Wkp.Basic
public import TauCeti.Analysis.Sobolev.WeakDeriv.Interval

/-!
# Sobolev Spaces $W_k^m[a, b]$, Continuous Representatives, and Taylor Formulas

This module formalizes the one-dimensional vector-valued Sobolev spaces $W_0^m[a, b] = L_2^m[a, b]$,
$W_1^m[a, b]$, and $W_2^m[a, b]$ on top of `TauCeti.W1p` and `TauCeti.Wkp` over `(a, b)`,
together with canonical continuous representatives, endpoint trace evaluations at `a` and `b`,
and first- and second-order Fundamental Theorem of Calculus / Taylor representations.

## Main declarations

- **Sobolev spaces**: `openInterval`, `ScalarH1`, `ScalarH2`, `IntervalH0`, `IntervalH1`,
  `IntervalH2`.
- **Componentwise derivatives**: `IntervalH1.value`, `IntervalH1.deriv`, `IntervalH2.lowerOrder`,
  `IntervalH2.value`, `IntervalH2.deriv`, `IntervalH2.deriv2`.
- **Continuous traces and Taylor formulas**: `IntervalH1.contRep`, `IntervalH1.evalLeft`,
  `IntervalH1.evalRight`, `IntervalH1.value_ae_eq_taylor`, `IntervalH2.evalLeft`,
  `IntervalH2.evalRight`, `IntervalH2.derivH1`, `IntervalH2.derivEvalLeft`,
  `IntervalH2.derivEvalRight`, `IntervalH2.deriv_ae_eq_taylor`, `IntervalH2.value_ae_eq_taylor`.

## Source correspondence

- `integral_representation_acc2023.tex` (`arXiv:2212.08119v1`):
  - Section II (`\label{sec:notation}`, `\eqref{eq:sobolev}`): Sobolev spaces $W_k^n[a, b]$.
  - Section IV (`\label{sec:PDE}`, `\eqref{eq:odepde_bc}`): continuous endpoint traces of $W_1$
    and $W_2$ state components.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_08119

open MeasureTheory TauCeti

/-! ### Open interval domain and componentwise Sobolev spaces -/

/-- The open interval $(a, b) \subseteq \mathbb{R}$ packaged as `TopologicalSpace.Opens ℝ`. -/
abbrev openInterval (a b : ℝ) : TopologicalSpace.Opens ℝ :=
  ⟨Set.Ioo a b, isOpen_Ioo⟩

/-- Scalar first-order Sobolev space $W_1^1(a, b)$ over `TauCeti.W1p`. -/
abbrev ScalarH1 (a b : ℝ) : Type :=
  W1p volume (openInterval a b) 2

/-- Scalar second-order Sobolev space $W_2^1(a, b)$ over `TauCeti.Wkp`. -/
abbrev ScalarH2 (a b : ℝ) : Type :=
  Wkp volume (openInterval a b) 2 2

/-- Zero-order vector Sobolev space $W_0^m[a, b] = L_2^m[a, b]$. -/
abbrev IntervalH0 (a b : ℝ) (m : ℕ) : Type :=
  IntervalL2 a b m

/-- First-order vector Sobolev space $W_1^m[a, b]$, represented as an $\ell^2$-product of `m`
copies of $W_1^1(a, b)$. -/
abbrev IntervalH1 (a b : ℝ) (m : ℕ) : Type :=
  PiLp 2 (fun _ : Fin m ↦ ScalarH1 a b)

/-- Second-order vector Sobolev space $W_2^m[a, b]$, represented as an $\ell^2$-product of `m`
copies of $W_2^1(a, b)$. -/
abbrev IntervalH2 (a b : ℝ) (m : ℕ) : Type :=
  PiLp 2 (fun _ : Fin m ↦ ScalarH2 a b)

/-- Embeds `u : IntervalH1 a b m` into `IntervalL2 a b m`. -/
@[expose] def IntervalH1.value {a b : ℝ} {m : ℕ} (u : IntervalH1 a b m) : IntervalL2 a b m :=
  (IntervalL2.piLpEquiv a b m).symm (WithLp.toLp 2 (fun i : Fin m ↦ W1p.value (u i)))

/-- First weak spatial derivative $\partial_s \mathbf{u} \in L_2^m[a, b]$ of
`u : IntervalH1 a b m`. -/
@[expose] def IntervalH1.deriv {a b : ℝ} {m : ℕ} (u : IntervalH1 a b m) : IntervalL2 a b m :=
  (IntervalL2.piLpEquiv a b m).symm (WithLp.toLp 2 (fun i : Fin m ↦ W1p.gradient (u i)))

@[simp]
theorem IntervalH1.value_zero {a b : ℝ} {m : ℕ} :
    IntervalH1.value (0 : IntervalH1 a b m) = 0 := by
  apply (IntervalL2.piLpEquiv a b m).injective
  apply PiLp.ext
  intro i
  simp only [IntervalH1.value, map_zero, LinearIsometryEquiv.apply_symm_apply, WithLp.ofLp_toLp,
    WithLp.ofLp_zero, Pi.zero_apply, ← W1p.valueL_apply]

@[simp]
theorem IntervalH1.value_add {a b : ℝ} {m : ℕ} (u v : IntervalH1 a b m) :
    IntervalH1.value (u + v) = IntervalH1.value u + IntervalH1.value v := by
  apply (IntervalL2.piLpEquiv a b m).injective
  apply PiLp.ext
  intro i
  simp only [IntervalH1.value, map_add, LinearIsometryEquiv.apply_symm_apply, WithLp.ofLp_toLp,
    WithLp.ofLp_add, Pi.add_apply, ← W1p.valueL_apply]

@[simp]
theorem IntervalH1.value_smul {a b : ℝ} {m : ℕ} (c : ℝ) (u : IntervalH1 a b m) :
    IntervalH1.value (c • u) = c • IntervalH1.value u := by
  apply (IntervalL2.piLpEquiv a b m).injective
  apply PiLp.ext
  intro i
  simp only [IntervalH1.value, map_smul, LinearIsometryEquiv.apply_symm_apply, WithLp.ofLp_toLp,
    WithLp.ofLp_smul, Pi.smul_apply, ← W1p.valueL_apply]

@[simp]
theorem IntervalH1.deriv_zero {a b : ℝ} {m : ℕ} :
    IntervalH1.deriv (0 : IntervalH1 a b m) = 0 := by
  apply (IntervalL2.piLpEquiv a b m).injective
  apply PiLp.ext
  intro i
  simp only [IntervalH1.deriv, map_zero, LinearIsometryEquiv.apply_symm_apply, WithLp.ofLp_toLp,
    WithLp.ofLp_zero, Pi.zero_apply, ← W1p.gradientL_apply]

@[simp]
theorem IntervalH1.deriv_add {a b : ℝ} {m : ℕ} (u v : IntervalH1 a b m) :
    IntervalH1.deriv (u + v) = IntervalH1.deriv u + IntervalH1.deriv v := by
  apply (IntervalL2.piLpEquiv a b m).injective
  apply PiLp.ext
  intro i
  simp only [IntervalH1.deriv, map_add, LinearIsometryEquiv.apply_symm_apply, WithLp.ofLp_toLp,
    WithLp.ofLp_add, Pi.add_apply, ← W1p.gradientL_apply]

@[simp]
theorem IntervalH1.deriv_smul {a b : ℝ} {m : ℕ} (c : ℝ) (u : IntervalH1 a b m) :
    IntervalH1.deriv (c • u) = c • IntervalH1.deriv u := by
  apply (IntervalL2.piLpEquiv a b m).injective
  apply PiLp.ext
  intro i
  simp only [IntervalH1.deriv, map_smul, LinearIsometryEquiv.apply_symm_apply, WithLp.ofLp_toLp,
    WithLp.ofLp_smul, Pi.smul_apply, ← W1p.gradientL_apply]

/-- Coordinate almost-everywhere evaluation of `IntervalH1.value u`. -/
theorem IntervalH1.coeFn_value_coord {a b : ℝ} {m : ℕ} (u : IntervalH1 a b m) (i : Fin m) :
    (fun s ↦ IntervalH1.value u s i) =ᵐ[volume.restrict (Set.Ioo a b)]
      (W1p.value (u i) : ℝ → ℝ) := by
  have h := (euclidCoordCLM i).coeFn_compLpL (IntervalH1.value u)
  have h2 : (euclidCoordCLM i).compLpL 2 (volume.restrict (Set.Ioo a b)) (IntervalH1.value u) =
      W1p.value (u i) := by
    simp [IntervalH1.value, IntervalL2.compLpL_euclidCoordCLM_piLpEquiv_symm]
  rw [h2] at h
  filter_upwards [h] with s hs
  rw [euclidCoordCLM_apply] at hs
  exact hs.symm

/-- Coordinate almost-everywhere evaluation of `IntervalH1.deriv u`. -/
theorem IntervalH1.coeFn_deriv_coord {a b : ℝ} {m : ℕ} (u : IntervalH1 a b m) (i : Fin m) :
    (fun s ↦ IntervalH1.deriv u s i) =ᵐ[volume.restrict (Set.Ioo a b)]
      (W1p.gradient (u i) : ℝ → ℝ) := by
  have h := (euclidCoordCLM i).coeFn_compLpL (IntervalH1.deriv u)
  have h2 : (euclidCoordCLM i).compLpL 2 (volume.restrict (Set.Ioo a b)) (IntervalH1.deriv u) =
      W1p.gradient (u i) := by
    simp [IntervalH1.deriv, IntervalL2.compLpL_euclidCoordCLM_piLpEquiv_symm]
  rw [h2] at h
  filter_upwards [h] with s hs
  rw [euclidCoordCLM_apply] at hs
  exact hs.symm

/-- Forgets the second weak derivative, mapping `IntervalH2 a b m` into `IntervalH1 a b m`. -/
@[expose] def IntervalH2.lowerOrder {a b : ℝ} {m : ℕ} (u : IntervalH2 a b m) : IntervalH1 a b m :=
  WithLp.toLp 2 (fun i : Fin m ↦ Wkp.lowerOrder 1 (u i))

/-- Unfolding identity for `IntervalH2.lowerOrder`. -/
theorem IntervalH2.lowerOrder_def {a b : ℝ} {m : ℕ} (u : IntervalH2 a b m) :
    IntervalH2.lowerOrder u = WithLp.toLp 2 (fun i : Fin m ↦ Wkp.lowerOrder 1 (u i)) := by
  rfl

/-- Embeds `u : IntervalH2 a b m` into `IntervalL2 a b m`. -/
@[expose] def IntervalH2.value {a b : ℝ} {m : ℕ} (u : IntervalH2 a b m) : IntervalL2 a b m :=
  IntervalH1.value (IntervalH2.lowerOrder u)

/-- First weak spatial derivative $\partial_s \mathbf{u} \in L_2^m[a, b]$ of
`u : IntervalH2 a b m`. -/
@[expose] def IntervalH2.deriv {a b : ℝ} {m : ℕ} (u : IntervalH2 a b m) : IntervalL2 a b m :=
  IntervalH1.deriv (IntervalH2.lowerOrder u)

/-- Unfolding identity for `IntervalH2.deriv`. -/
theorem IntervalH2.deriv_def {a b : ℝ} {m : ℕ} (u : IntervalH2 a b m) :
    IntervalH2.deriv u = IntervalH1.deriv (IntervalH2.lowerOrder u) := by
  rfl

/-- Second weak spatial derivative $\partial_s^2 \mathbf{u} \in L_2^m[a, b]$ of
`u : IntervalH2 a b m`. -/
@[expose] def IntervalH2.deriv2 {a b : ℝ} {m : ℕ} (u : IntervalH2 a b m) : IntervalL2 a b m :=
  (IntervalL2.piLpEquiv a b m).symm
    (WithLp.toLp 2 (fun i : Fin m ↦
      ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).compLpL 2
        (volume.restrict (Set.Ioo a b)) (Wkp.iteratedGradient 1 (u i)))))

@[simp]
theorem IntervalH2.lowerOrder_zero {a b : ℝ} {m : ℕ} :
    IntervalH2.lowerOrder (0 : IntervalH2 a b m) = 0 := by
  apply PiLp.ext
  intro i
  simp only [IntervalH2.lowerOrder, WithLp.ofLp_toLp, WithLp.ofLp_zero, Pi.zero_apply,
    ← Wkp.lowerOrderL_apply]
  exact map_zero (Wkp.lowerOrderL (mu := volume) (Omega := openInterval a b) (p := 2) 1)

@[simp]
theorem IntervalH2.lowerOrder_add {a b : ℝ} {m : ℕ} (u v : IntervalH2 a b m) :
    IntervalH2.lowerOrder (u + v) = IntervalH2.lowerOrder u + IntervalH2.lowerOrder v := by
  apply PiLp.ext
  intro i
  simp only [IntervalH2.lowerOrder, WithLp.ofLp_toLp, WithLp.ofLp_add, Pi.add_apply,
    ← Wkp.lowerOrderL_apply]
  exact map_add (Wkp.lowerOrderL (mu := volume) (Omega := openInterval a b) (p := 2) 1) (u i) (v i)

@[simp]
theorem IntervalH2.lowerOrder_smul {a b : ℝ} {m : ℕ} (c : ℝ) (u : IntervalH2 a b m) :
    IntervalH2.lowerOrder (c • u) = c • IntervalH2.lowerOrder u := by
  apply PiLp.ext
  intro i
  simp only [IntervalH2.lowerOrder, WithLp.ofLp_toLp, WithLp.ofLp_smul, Pi.smul_apply,
    ← Wkp.lowerOrderL_apply]
  exact map_smul (Wkp.lowerOrderL (mu := volume) (Omega := openInterval a b) (p := 2) 1) c (u i)

@[simp]
theorem IntervalH2.value_zero {a b : ℝ} {m : ℕ} :
    IntervalH2.value (0 : IntervalH2 a b m) = 0 := by
  simp [IntervalH2.value]

@[simp]
theorem IntervalH2.value_add {a b : ℝ} {m : ℕ} (u v : IntervalH2 a b m) :
    IntervalH2.value (u + v) = IntervalH2.value u + IntervalH2.value v := by
  simp [IntervalH2.value]

@[simp]
theorem IntervalH2.value_smul {a b : ℝ} {m : ℕ} (c : ℝ) (u : IntervalH2 a b m) :
    IntervalH2.value (c • u) = c • IntervalH2.value u := by
  simp [IntervalH2.value]

@[simp]
theorem IntervalH2.deriv_zero {a b : ℝ} {m : ℕ} :
    IntervalH2.deriv (0 : IntervalH2 a b m) = 0 := by
  simp [IntervalH2.deriv]

@[simp]
theorem IntervalH2.deriv_add {a b : ℝ} {m : ℕ} (u v : IntervalH2 a b m) :
    IntervalH2.deriv (u + v) = IntervalH2.deriv u + IntervalH2.deriv v := by
  simp [IntervalH2.deriv]

@[simp]
theorem IntervalH2.deriv_smul {a b : ℝ} {m : ℕ} (c : ℝ) (u : IntervalH2 a b m) :
    IntervalH2.deriv (c • u) = c • IntervalH2.deriv u := by
  simp [IntervalH2.deriv]

@[simp]
theorem IntervalH2.deriv2_zero {a b : ℝ} {m : ℕ} :
    IntervalH2.deriv2 (0 : IntervalH2 a b m) = 0 := by
  apply (IntervalL2.piLpEquiv a b m).injective
  apply PiLp.ext
  intro i
  simp only [IntervalH2.deriv2, map_zero, LinearIsometryEquiv.apply_symm_apply, WithLp.ofLp_toLp,
    WithLp.ofLp_zero, Pi.zero_apply, ← Wkp.iteratedGradientL_apply]

@[simp]
theorem IntervalH2.deriv2_add {a b : ℝ} {m : ℕ} (u v : IntervalH2 a b m) :
    IntervalH2.deriv2 (u + v) = IntervalH2.deriv2 u + IntervalH2.deriv2 v := by
  apply (IntervalL2.piLpEquiv a b m).injective
  apply PiLp.ext
  intro i
  simp only [IntervalH2.deriv2, map_add, LinearIsometryEquiv.apply_symm_apply, WithLp.ofLp_toLp,
    WithLp.ofLp_add, Pi.add_apply, ← Wkp.iteratedGradientL_apply]

@[simp]
theorem IntervalH2.deriv2_smul {a b : ℝ} {m : ℕ} (c : ℝ) (u : IntervalH2 a b m) :
    IntervalH2.deriv2 (c • u) = c • IntervalH2.deriv2 u := by
  apply (IntervalL2.piLpEquiv a b m).injective
  apply PiLp.ext
  intro i
  simp only [IntervalH2.deriv2, map_smul, LinearIsometryEquiv.apply_symm_apply, WithLp.ofLp_toLp,
    WithLp.ofLp_smul, Pi.smul_apply, ← Wkp.iteratedGradientL_apply]

/-- Coordinate almost-everywhere evaluation of `IntervalH2.deriv2 u`. -/
theorem IntervalH2.coeFn_deriv2_coord {a b : ℝ} {m : ℕ} (u : IntervalH2 a b m) (i : Fin m) :
    (fun s ↦ IntervalH2.deriv2 u s i) =ᵐ[volume.restrict (Set.Ioo a b)]
      fun s ↦ Wkp.iteratedGradient 1 (u i) s 1 := by
  have h := (euclidCoordCLM i).coeFn_compLpL (IntervalH2.deriv2 u)
  have h2 : (euclidCoordCLM i).compLpL 2 (volume.restrict (Set.Ioo a b)) (IntervalH2.deriv2 u) =
      (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).compLpL 2
        (volume.restrict (Set.Ioo a b)) (Wkp.iteratedGradient 1 (u i)) := by
    simp [IntervalH2.deriv2, IntervalL2.compLpL_euclidCoordCLM_piLpEquiv_symm]
  rw [h2] at h
  have h3 := (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).coeFn_compLpL
    (μ := volume.restrict (Set.Ioo a b)) (p := 2) (Wkp.iteratedGradient 1 (u i))
  filter_upwards [h, h3] with s hs1 hs2
  rw [euclidCoordCLM_apply] at hs1
  rw [← hs1, hs2]
  rfl

/-! ### Continuous representatives, endpoint traces, and Taylor formulas -/

/-- Integrability on `[a, b]` from integrability on `(a, b)`. -/
lemma integrableOn_Icc_of_integrableOn_Ioo {a b : ℝ} {E : Type*} [NormedAddCommGroup E]
    {f : ℝ → E} (hf : IntegrableOn f (Set.Ioo a b) volume) :
    IntegrableOn f (Set.Icc a b) volume := by
  have hsub : Set.Icc a b ⊆ Set.Ioo a b ∪ {a, b} := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with rfl | hxa
    · exact Or.inr (Or.inl rfl)
    · rcases eq_or_lt_of_le hx.2 with rfl | hxb
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl ⟨hxa, hxb⟩
  have hpair : IntegrableOn f ({a, b} : Set ℝ) volume :=
    (integrableOn_singleton (hx := by simp)).union (integrableOn_singleton (hx := by simp))
  exact (hf.union hpair).mono_set hsub

private lemma scalarH1_hasWeakLineDerivOn {a b : ℝ} (f : ScalarH1 a b) :
    HasWeakLineDerivOn volume (openInterval a b) (W1p.value f) (W1p.gradient f) 1 := by
  have h := (W1p.hasWeakFDerivOn f).hasWeakLineDerivOn (1 : ℝ)
  simpa using h

private lemma eqOn_Icc_of_ae_eq_Ioo {a b : ℝ} (hab : a < b) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) (hg : ContinuousOn g (Set.Icc a b))
    (hae : f =ᵐ[volume.restrict (Set.Ioo a b)] g) :
    Set.EqOn f g (Set.Icc a b) := by
  have hIoo : Set.EqOn f g (Set.Ioo a b) := by
    intro x hx
    by_contra hne
    have hcf : ContinuousAt f x :=
      (hf x (Set.Ioo_subset_Icc_self hx)).continuousAt (Icc_mem_nhds hx.1 hx.2)
    have hcg : ContinuousAt g x :=
      (hg x (Set.Ioo_subset_Icc_self hx)).continuousAt (Icc_mem_nhds hx.1 hx.2)
    obtain ⟨r, hrpos, hr⟩ := Metric.eventually_nhds_iff.mp
      (((ContinuousAt.ne_iff_eventually_ne hcf hcg).mp hne).and (Ioo_mem_nhds hx.1 hx.2))
    have hsub : Metric.ball x r ⊆ {y ∈ Set.Ioo a b | f y ≠ g y} := by
      intro y hy
      obtain ⟨h1, h2⟩ := hr (Metric.mem_ball.mp hy)
      exact ⟨h2, h1⟩
    have hpos : 0 < volume.restrict (Set.Ioo a b) (Metric.ball x r) := by
      rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet]
      have hinter : Metric.ball x r ∩ Set.Ioo a b = Metric.ball x r :=
        Set.inter_eq_left.mpr (fun y hy ↦ (hsub hy).1)
      rw [hinter]
      exact Metric.measure_ball_pos volume x hrpos
    have hzero : volume.restrict (Set.Ioo a b) (Metric.ball x r) = 0 := by
      have hae' : volume.restrict (Set.Ioo a b) {y | f y ≠ g y} = 0 := hae
      refine measure_mono_null (fun y hy ↦ (hsub hy).2) hae'
    exact (ne_of_gt hpos) hzero
  intro x hx
  have hxcl : x ∈ closure (Set.Ioo a b) := by
    rwa [closure_Ioo hab.ne]
  obtain ⟨u, huIoo, hulim⟩ := mem_closure_iff_seq_limit.mp hxcl
  have hflim : Filter.Tendsto (f ∘ u) Filter.atTop (nhds (f x)) :=
    (hf x hx).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hulim
      (Filter.Eventually.of_forall fun n ↦ Set.Ioo_subset_Icc_self (huIoo n)))
  have hglim : Filter.Tendsto (g ∘ u) Filter.atTop (nhds (g x)) :=
    (hg x hx).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hulim
      (Filter.Eventually.of_forall fun n ↦ Set.Ioo_subset_Icc_self (huIoo n)))
  have heq_seq : f ∘ u = g ∘ u := funext fun n ↦ hIoo (huIoo n)
  rw [heq_seq] at hflim
  exact tendsto_nhds_unique hflim hglim

private lemma scalarH1_exists_contRep {a b : ℝ} (f : ScalarH1 a b) :
    ∃ v : ℝ → ℝ, ContinuousOn v (Set.Icc a b) ∧
      (W1p.value f : ℝ → ℝ) =ᵐ[volume.restrict (Set.Ioo a b)] v := by
  have hfin : IsFiniteMeasure (volume.restrict (openInterval a b : Set ℝ)) :=
    ⟨by simp [openInterval]⟩
  have hw := scalarH1_hasWeakLineDerivOn f
  have hint : IntegrableOn (W1p.gradient f) (Set.Ioo a b) volume :=
    memLp_one_iff_integrable.mp ((Lp.memLp (W1p.gradient f)).mono_exponent one_le_two)
  exact hw.exists_continuousOn_ae_eq hint

/-- Almost-everywhere interval integral congruence on `[a, b]`. -/
lemma intervalIntegral_congr_ae_Ioo {a b s t : ℝ} {f g : ℝ → ℝ}
    (hs : s ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b)
    (hae : f =ᵐ[volume.restrict (Set.Ioo a b)] g) :
    ∫ θ in s..t, f θ = ∫ θ in s..t, g θ := by
  have hsub : ∀ {x y : ℝ}, x ∈ Set.Icc a b → y ∈ Set.Icc a b →
      ∫ θ in Set.Ioo x y, f θ = ∫ θ in Set.Ioo x y, g θ := by
    intro x y hx hy
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    have hmono : Set.Ioo x y ⊆ Set.Ioo a b :=
      fun z hz ↦ ⟨lt_of_le_of_lt hx.1 hz.1, lt_of_lt_of_le hz.2 hy.2⟩
    have hae' : ∀ᵐ z ∂volume.restrict (Set.Ioo x y), f z = g z :=
      ae_restrict_of_ae_restrict_of_subset hmono hae
    exact (ae_restrict_iff' measurableSet_Ioo).mp hae'
  rcases le_total s t with hst | hts
  · rw [intervalIntegral.integral_of_le hst, intervalIntegral.integral_of_le hst,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact hsub hs ht
  · rw [intervalIntegral.integral_of_ge hts, intervalIntegral.integral_of_ge hts,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact congrArg Neg.neg (hsub ht hs)

/-- Canonical continuous representative on `[a, b]` of `u : IntervalH1 a b m`. -/
def IntervalH1.contRep {a b : ℝ} {m : ℕ} (u : IntervalH1 a b m) :
    ℝ → EuclideanSpace ℝ (Fin m) :=
  fun s ↦ WithLp.toLp 2 (fun i : Fin m ↦ Classical.choose (scalarH1_exists_contRep (u i)) s)

/-- Continuity of `IntervalH1.contRep u` on `[a, b]`. -/
theorem IntervalH1.continuousOn_contRep {a b : ℝ} {m : ℕ} (u : IntervalH1 a b m) :
    ContinuousOn (IntervalH1.contRep u) (Set.Icc a b) := by
  have hpi : ContinuousOn (fun s (i : Fin m) ↦
      Classical.choose (scalarH1_exists_contRep (u i)) s) (Set.Icc a b) :=
    continuousOn_pi.mpr fun i ↦ (Classical.choose_spec (scalarH1_exists_contRep (u i))).1
  exact (EuclideanSpace.equiv (Fin m) ℝ).symm.continuous.comp_continuousOn hpi

/-- Almost-everywhere agreement of `IntervalH1.value u` and `IntervalH1.contRep u` on `(a, b)`. -/
theorem IntervalH1.value_ae_eq_contRep {a b : ℝ} {m : ℕ} (u : IntervalH1 a b m) :
    (IntervalH1.value u : ℝ → EuclideanSpace ℝ (Fin m)) =ᵐ[volume.restrict (Set.Ioo a b)]
      IntervalH1.contRep u := by
  have hcoord : ∀ i : Fin m, ∀ᵐ s ∂volume.restrict (Set.Ioo a b),
      IntervalH1.value u s i = IntervalH1.contRep u s i := by
    intro i
    exact (IntervalH1.coeFn_value_coord u i).trans
      (Classical.choose_spec (scalarH1_exists_contRep (u i))).2
  have hall : ∀ᵐ s ∂volume.restrict (Set.Ioo a b), ∀ i : Fin m,
      IntervalH1.value u s i = IntervalH1.contRep u s i := ae_all_iff.mpr hcoord
  filter_upwards [hall] with s hs
  ext i
  exact hs i

/-- Fundamental Theorem of Calculus along `IntervalH1.contRep u` on `[a, b]`. -/
theorem IntervalH1.contRep_sub_eq_integral {a b : ℝ} {m : ℕ} (hab : a ≤ b)
    (u : IntervalH1 a b m) {s t : ℝ} (hs : s ∈ Set.Icc a b) (ht : t ∈ Set.Icc a b) :
    IntervalH1.contRep u t - IntervalH1.contRep u s =
      ∫ θ in s..t, IntervalH1.deriv u θ := by
  have hfin : IsFiniteMeasure (volume.restrict (openInterval a b : Set ℝ)) :=
    ⟨by simp [openInterval]⟩
  ext i
  rw [PiLp.sub_apply]
  have hw := scalarH1_hasWeakLineDerivOn (u i)
  have hint : IntegrableOn (W1p.gradient (u i)) (Set.Ioo a b) volume :=
    memLp_one_iff_integrable.mp ((Lp.memLp (W1p.gradient (u i))).mono_exponent one_le_two)
  have hspec := Classical.choose_spec (scalarH1_exists_contRep (u i))
  have h1 := hw.integral_eq_sub hint hspec.1 hspec.2 hs ht
  have hint_st : IntervalIntegrable (IntervalH1.deriv u) volume s t := by
    refine (IntervalL2.intervalIntegrable hab (IntervalH1.deriv u)).mono_set ?_
    rw [Set.uIcc_of_le hab]
    exact Set.uIcc_subset_Icc hs ht
  have hcoord : (∫ θ in s..t, IntervalH1.deriv u θ) i = ∫ θ in s..t, IntervalH1.deriv u θ i := by
    simpa [euclidCoordCLM_apply] using
      ((euclidCoordCLM i).intervalIntegral_comp_comm hint_st).symm
  rw [hcoord]
  change Classical.choose (scalarH1_exists_contRep (u i)) t -
      Classical.choose (scalarH1_exists_contRep (u i)) s = _
  rw [← h1]
  exact intervalIntegral_congr_ae_Ioo hs ht (IntervalH1.coeFn_deriv_coord u i).symm

/-- Left endpoint evaluation $\mathbf{u}(a) \in \mathbb{R}^m$ of `u : IntervalH1 a b m`. -/
@[expose] def IntervalH1.evalLeft {a b : ℝ} {m : ℕ} (u : IntervalH1 a b m) :
    EuclideanSpace ℝ (Fin m) :=
  IntervalH1.contRep u a

/-- Unfolding identity for `IntervalH1.evalLeft`. -/
theorem IntervalH1.evalLeft_def {a b : ℝ} {m : ℕ} (u : IntervalH1 a b m) :
    IntervalH1.evalLeft u = IntervalH1.contRep u a := by
  rfl

/-- Right endpoint evaluation $\mathbf{u}(b) \in \mathbb{R}^m$ of `u : IntervalH1 a b m`. -/
@[expose] def IntervalH1.evalRight {a b : ℝ} {m : ℕ} (u : IntervalH1 a b m) :
    EuclideanSpace ℝ (Fin m) :=
  IntervalH1.contRep u b

/-- Unfolding identity for `IntervalH1.evalRight`. -/
theorem IntervalH1.evalRight_def {a b : ℝ} {m : ℕ} (u : IntervalH1 a b m) :
    IntervalH1.evalRight u = IntervalH1.contRep u b := by
  rfl

/-- On `[a, b]` with `a ≤ b`, `IntervalH1.contRep u s = u(a) + ∫ a..s, ∂_s u`. -/
theorem IntervalH1.contRep_eq_evalLeft_add_integral {a b : ℝ} {m : ℕ} (hab : a ≤ b)
    (u : IntervalH1 a b m) {s : ℝ} (hs : s ∈ Set.Icc a b) :
    IntervalH1.contRep u s = IntervalH1.evalLeft u + ∫ θ in a..s, IntervalH1.deriv u θ := by
  have h := IntervalH1.contRep_sub_eq_integral hab u (Set.left_mem_Icc.mpr hab) hs
  exact eq_add_of_sub_eq' h

/-- On `[a, b]` with `a ≤ b`, `u(b) = u(a) + ∫ a..b, ∂_s u`. -/
theorem IntervalH1.evalRight_eq_evalLeft_add_integral {a b : ℝ} {m : ℕ} (hab : a ≤ b)
    (u : IntervalH1 a b m) :
    IntervalH1.evalRight u = IntervalH1.evalLeft u + ∫ θ in a..b, IntervalH1.deriv u θ :=
  IntervalH1.contRep_eq_evalLeft_add_integral hab u (Set.right_mem_Icc.mpr hab)

/-- Almost-everywhere Taylor representation of `u : IntervalH1 a b m` on `(a, b)`. -/
theorem IntervalH1.value_ae_eq_taylor {a b : ℝ} {m : ℕ} (hab : a ≤ b) (u : IntervalH1 a b m) :
    (IntervalH1.value u : ℝ → EuclideanSpace ℝ (Fin m)) =ᵐ[volume.restrict (Set.Ioo a b)]
      fun s ↦ IntervalH1.evalLeft u + ∫ θ in a..s, IntervalH1.deriv u θ := by
  filter_upwards [IntervalH1.value_ae_eq_contRep u,
    ae_restrict_mem measurableSet_Ioo] with s hs hmem
  rw [hs, IntervalH1.contRep_eq_evalLeft_add_integral hab u (Set.Ioo_subset_Icc_self hmem)]

/-- Uniqueness of continuous representative on `[a, b]` when `a < b`. -/
theorem IntervalH1.eqOn_contRep_of_ae_eq {a b : ℝ} {m : ℕ} (hab : a < b)
    (u : IntervalH1 a b m) {g : ℝ → EuclideanSpace ℝ (Fin m)}
    (hg : ContinuousOn g (Set.Icc a b))
    (hae : (IntervalH1.value u : ℝ → EuclideanSpace ℝ (Fin m)) =ᵐ[volume.restrict (Set.Ioo a b)]
      g) :
    Set.EqOn (IntervalH1.contRep u) g (Set.Icc a b) := by
  intro s hs
  ext i
  have hcont_i : Continuous (fun x : EuclideanSpace ℝ (Fin m) ↦ x i) :=
    (continuous_apply i).comp (EuclideanSpace.equiv (Fin m) ℝ).continuous
  refine eqOn_Icc_of_ae_eq_Ioo hab
    (hcont_i.comp_continuousOn (IntervalH1.continuousOn_contRep u))
    (hcont_i.comp_continuousOn hg) ?_ hs
  filter_upwards [IntervalH1.value_ae_eq_contRep u, hae] with x hx1 hx2
  change (IntervalH1.contRep u x).ofLp i = (g x).ofLp i
  rw [← hx1, hx2]

@[simp]
theorem IntervalH1.evalLeft_zero {a b : ℝ} {m : ℕ} (hab : a < b) :
    IntervalH1.evalLeft (0 : IntervalH1 a b m) = 0 := by
  refine IntervalH1.eqOn_contRep_of_ae_eq hab 0 continuousOn_const ?_
    (Set.left_mem_Icc.mpr hab.le)
  rw [IntervalH1.value_zero]
  exact Lp.coeFn_zero _ _ _

@[simp]
theorem IntervalH1.evalRight_zero {a b : ℝ} {m : ℕ} (hab : a < b) :
    IntervalH1.evalRight (0 : IntervalH1 a b m) = 0 := by
  refine IntervalH1.eqOn_contRep_of_ae_eq hab 0 continuousOn_const ?_
    (Set.right_mem_Icc.mpr hab.le)
  rw [IntervalH1.value_zero]
  exact Lp.coeFn_zero _ _ _

@[simp]
theorem IntervalH1.evalLeft_add {a b : ℝ} {m : ℕ} (hab : a < b) (u v : IntervalH1 a b m) :
    IntervalH1.evalLeft (u + v) = IntervalH1.evalLeft u + IntervalH1.evalLeft v := by
  refine IntervalH1.eqOn_contRep_of_ae_eq hab (u + v)
    ((IntervalH1.continuousOn_contRep u).add (IntervalH1.continuousOn_contRep v)) ?_
    (Set.left_mem_Icc.mpr hab.le)
  rw [IntervalH1.value_add]
  filter_upwards [Lp.coeFn_add (IntervalH1.value u) (IntervalH1.value v),
    IntervalH1.value_ae_eq_contRep u, IntervalH1.value_ae_eq_contRep v] with s hadd hu hv
  rw [hadd, Pi.add_apply, hu, hv, Pi.add_apply]

@[simp]
theorem IntervalH1.evalRight_add {a b : ℝ} {m : ℕ} (hab : a < b) (u v : IntervalH1 a b m) :
    IntervalH1.evalRight (u + v) = IntervalH1.evalRight u + IntervalH1.evalRight v := by
  refine IntervalH1.eqOn_contRep_of_ae_eq hab (u + v)
    ((IntervalH1.continuousOn_contRep u).add (IntervalH1.continuousOn_contRep v)) ?_
    (Set.right_mem_Icc.mpr hab.le)
  rw [IntervalH1.value_add]
  filter_upwards [Lp.coeFn_add (IntervalH1.value u) (IntervalH1.value v),
    IntervalH1.value_ae_eq_contRep u, IntervalH1.value_ae_eq_contRep v] with s hadd hu hv
  rw [hadd, Pi.add_apply, hu, hv, Pi.add_apply]

@[simp]
theorem IntervalH1.evalLeft_smul {a b : ℝ} {m : ℕ} (hab : a < b) (c : ℝ) (u : IntervalH1 a b m) :
    IntervalH1.evalLeft (c • u) = c • IntervalH1.evalLeft u := by
  refine IntervalH1.eqOn_contRep_of_ae_eq hab (c • u)
    (ContinuousOn.const_smul (IntervalH1.continuousOn_contRep u) c) ?_
    (Set.left_mem_Icc.mpr hab.le)
  rw [IntervalH1.value_smul]
  filter_upwards [Lp.coeFn_smul c (IntervalH1.value u),
    IntervalH1.value_ae_eq_contRep u] with s hsmul hu
  rw [hsmul, Pi.smul_apply, hu, Pi.smul_apply]

@[simp]
theorem IntervalH1.evalRight_smul {a b : ℝ} {m : ℕ} (hab : a < b) (c : ℝ) (u : IntervalH1 a b m) :
    IntervalH1.evalRight (c • u) = c • IntervalH1.evalRight u := by
  refine IntervalH1.eqOn_contRep_of_ae_eq hab (c • u)
    (ContinuousOn.const_smul (IntervalH1.continuousOn_contRep u) c) ?_
    (Set.right_mem_Icc.mpr hab.le)
  rw [IntervalH1.value_smul]
  filter_upwards [Lp.coeFn_smul c (IntervalH1.value u),
    IntervalH1.value_ae_eq_contRep u] with s hsmul hu
  rw [hsmul, Pi.smul_apply, hu, Pi.smul_apply]

/-- Left endpoint evaluation $\mathbf{u}(a) \in \mathbb{R}^m$ of `u : IntervalH2 a b m`. -/
@[expose] def IntervalH2.evalLeft {a b : ℝ} {m : ℕ} (u : IntervalH2 a b m) :
    EuclideanSpace ℝ (Fin m) :=
  IntervalH1.evalLeft (IntervalH2.lowerOrder u)

/-- Unfolding identity for `IntervalH2.evalLeft`. -/
theorem IntervalH2.evalLeft_def {a b : ℝ} {m : ℕ} (u : IntervalH2 a b m) :
    IntervalH2.evalLeft u = IntervalH1.evalLeft (IntervalH2.lowerOrder u) := by
  rfl

/-- Right endpoint evaluation $\mathbf{u}(b) \in \mathbb{R}^m$ of `u : IntervalH2 a b m`. -/
@[expose] def IntervalH2.evalRight {a b : ℝ} {m : ℕ} (u : IntervalH2 a b m) :
    EuclideanSpace ℝ (Fin m) :=
  IntervalH1.evalRight (IntervalH2.lowerOrder u)

/-- Unfolding identity for `IntervalH2.evalRight`. -/
theorem IntervalH2.evalRight_def {a b : ℝ} {m : ℕ} (u : IntervalH2 a b m) :
    IntervalH2.evalRight u = IntervalH1.evalRight (IntervalH2.lowerOrder u) := by
  rfl

private def scalarH2_derivH1 {a b : ℝ} (ui : ScalarH2 a b) : ScalarH1 a b :=
  W1p.mk (W1p.gradient (Wkp.lowerOrder 1 ui))
    ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).compLpL 2
      (volume.restrict (Set.Ioo a b)) (Wkp.iteratedGradient 1 ui))
    (by
      rw [hasWeakFDerivOn_iff]
      intro v
      have hw := (Wkp.hasWeakLineDerivOn_gradient_lowerOrder ui).smul_direction v
      simp only [smul_eq_mul, mul_one] at hw
      refine hw.congr_ae_deriv ?_
      have hcomp := (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).coeFn_compLpL
        (μ := volume.restrict (Set.Ioo a b)) (p := 2) (Wkp.iteratedGradient 1 ui)
      filter_upwards [hcomp] with s hs
      have hs' : ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).compLpL 2
          (volume.restrict (Set.Ioo a b)) (Wkp.iteratedGradient 1 ui)) s =
          Wkp.iteratedGradient 1 ui s 1 := hs
      rw [hs', innerSL_apply_apply, real_inner_comm]
      simp [openInterval, mul_comm])

/-- Constructs the first-order Sobolev function $\partial_s \mathbf{u} \in W_1^m[a, b]$ from
`u : IntervalH2 a b m`. -/
def IntervalH2.derivH1 {a b : ℝ} {m : ℕ} (u : IntervalH2 a b m) : IntervalH1 a b m :=
  WithLp.toLp 2 (fun i : Fin m ↦ scalarH2_derivH1 (u i))

@[simp]
theorem IntervalH2.value_derivH1 {a b : ℝ} {m : ℕ} (u : IntervalH2 a b m) :
    IntervalH1.value (IntervalH2.derivH1 u) = IntervalH2.deriv u := by
  apply (IntervalL2.piLpEquiv a b m).injective
  apply PiLp.ext
  intro i
  simp only [IntervalH1.value, IntervalH2.derivH1, scalarH2_derivH1, IntervalH2.deriv,
    IntervalH1.deriv, IntervalH2.lowerOrder, LinearIsometryEquiv.apply_symm_apply,
    WithLp.ofLp_toLp, W1p.value_mk]

@[simp]
theorem IntervalH2.deriv_derivH1 {a b : ℝ} {m : ℕ} (u : IntervalH2 a b m) :
    IntervalH1.deriv (IntervalH2.derivH1 u) = IntervalH2.deriv2 u := by
  apply (IntervalL2.piLpEquiv a b m).injective
  apply PiLp.ext
  intro i
  simp only [IntervalH1.deriv, IntervalH2.derivH1, scalarH2_derivH1, IntervalH2.deriv2,
    LinearIsometryEquiv.apply_symm_apply, WithLp.ofLp_toLp, W1p.gradient_mk]

/-- Left endpoint evaluation $\partial_s \mathbf{u}(a) \in \mathbb{R}^m$ of
`u : IntervalH2 a b m`. -/
@[expose] def IntervalH2.derivEvalLeft {a b : ℝ} {m : ℕ} (u : IntervalH2 a b m) :
    EuclideanSpace ℝ (Fin m) :=
  IntervalH1.evalLeft (IntervalH2.derivH1 u)

/-- Unfolding identity for `IntervalH2.derivEvalLeft`. -/
theorem IntervalH2.derivEvalLeft_def {a b : ℝ} {m : ℕ} (u : IntervalH2 a b m) :
    IntervalH2.derivEvalLeft u = IntervalH1.evalLeft (IntervalH2.derivH1 u) := by
  rfl

/-- Right endpoint evaluation $\partial_s \mathbf{u}(b) \in \mathbb{R}^m$ of
`u : IntervalH2 a b m`. -/
@[expose] def IntervalH2.derivEvalRight {a b : ℝ} {m : ℕ} (u : IntervalH2 a b m) :
    EuclideanSpace ℝ (Fin m) :=
  IntervalH1.evalRight (IntervalH2.derivH1 u)

/-- Unfolding identity for `IntervalH2.derivEvalRight`. -/
theorem IntervalH2.derivEvalRight_def {a b : ℝ} {m : ℕ} (u : IntervalH2 a b m) :
    IntervalH2.derivEvalRight u = IntervalH1.evalRight (IntervalH2.derivH1 u) := by
  rfl

/-- Almost-everywhere Taylor representation of $\partial_s \mathbf{u}$ on `(a, b)` for
`u : IntervalH2 a b m`. -/
theorem IntervalH2.deriv_ae_eq_taylor {a b : ℝ} {m : ℕ} (hab : a ≤ b) (u : IntervalH2 a b m) :
    (IntervalH2.deriv u : ℝ → EuclideanSpace ℝ (Fin m)) =ᵐ[volume.restrict (Set.Ioo a b)]
      fun s ↦ IntervalH2.derivEvalLeft u + ∫ θ in a..s, IntervalH2.deriv2 u θ := by
  rw [← IntervalH2.value_derivH1, ← IntervalH2.deriv_derivH1]
  exact IntervalH1.value_ae_eq_taylor hab (IntervalH2.derivH1 u)

/-- Fubini identity $\int_a^s \left(\int_a^\tau g(\theta)\,d\theta\right)d\tau =
\int_a^s (s - \theta) g(\theta)\,d\theta$ for $g \in L_2^m[a, b]$ and $s \in [a, b]$. -/
theorem iterated_integral_eq_sub_smul {a b s : ℝ} {m : ℕ} (hs : s ∈ Set.Icc a b)
    (g : IntervalL2 a b m) :
    ∫ τ in a..s, (∫ θ in a..τ, g θ) = ∫ θ in a..s, (s - θ) • g θ := by
  have has : a ≤ s := hs.1
  let μa : Measure ℝ := volume.restrict (Set.Ioo a s)
  have hfin : IsFiniteMeasure μa := ⟨by simp [μa]⟩
  let E : Set (ℝ × ℝ) := {p : ℝ × ℝ | a < p.2 ∧ p.2 < p.1 ∧ p.1 < s}
  have hE : MeasurableSet E :=
    ((isOpen_lt continuous_const continuous_snd).inter
      ((isOpen_lt continuous_snd continuous_fst).inter
        (isOpen_lt continuous_fst continuous_const))).measurableSet
  have hg_int : Integrable g μa :=
    (IntervalL2.integrableOn_Ioo g).mono_set (Set.Ioo_subset_Ioo le_rfl hs.2)
  have hF_int : Integrable (Function.uncurry fun τ θ ↦ E.indicator (fun p : ℝ × ℝ ↦ g p.2) (τ, θ))
      (μa.prod μa) :=
    (Integrable.comp_snd hg_int μa).indicator hE
  have hswap := MeasureTheory.integral_integral_swap hF_int
  rw [intervalIntegral.integral_of_le has, intervalIntegral.integral_of_le has,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  have hLHS : ∫ τ in Set.Ioo a s, (∫ θ in a..τ, g θ) =
      ∫ τ in Set.Ioo a s, (∫ θ in Set.Ioo a s, E.indicator (fun p : ℝ × ℝ ↦ g p.2) (τ, θ)) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
    rw [intervalIntegral.integral_of_le hτ.1.le, integral_Ioc_eq_integral_Ioo]
    have hslice : (fun θ ↦ E.indicator (fun p : ℝ × ℝ ↦ g p.2) (τ, θ)) =
        (Set.Ioo a τ).indicator g := by
      ext θ
      by_cases h1 : a < θ <;> by_cases h2 : θ < τ <;> simp [E, h1, h2, hτ.2]
    rw [hslice, integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo]
    have hinter : Set.Ioo a τ ∩ Set.Ioo a s = Set.Ioo a τ :=
      Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo le_rfl hτ.2.le)
    rw [hinter]
  have hRHS : ∫ θ in Set.Ioo a s, (∫ τ in Set.Ioo a s, E.indicator (fun p : ℝ × ℝ ↦ g p.2) (τ, θ)) =
      ∫ θ in Set.Ioo a s, (s - θ) • g θ := by
    refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
    have hslice : (fun τ ↦ E.indicator (fun p : ℝ × ℝ ↦ g p.2) (τ, θ)) =
        (Set.Ioo θ s).indicator (fun _ ↦ g θ) := by
      ext τ
      by_cases h1 : θ < τ <;> by_cases h2 : τ < s <;> simp [E, hθ.1, h1, h2]
    rw [hslice, integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo]
    have hinter : Set.Ioo θ s ∩ Set.Ioo a s = Set.Ioo θ s :=
      Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo hθ.1.le le_rfl)
    rw [hinter, integral_const, Measure.real_def, Measure.restrict_apply_univ,
      ← Measure.real_def, Real.volume_real_Ioo_of_le hθ.2.le]
  rw [hLHS, hswap, hRHS]

/-- Second-order Taylor integral representation on `(a, b)` for `u : IntervalH2 a b m`. -/
theorem IntervalH2.value_ae_eq_taylor {a b : ℝ} {m : ℕ} (hab : a ≤ b) (u : IntervalH2 a b m) :
    (IntervalH2.value u : ℝ → EuclideanSpace ℝ (Fin m)) =ᵐ[volume.restrict (Set.Ioo a b)]
      fun s ↦ IntervalH2.evalLeft u + (s - a) • IntervalH2.derivEvalLeft u +
        ∫ θ in a..s, (s - θ) • IntervalH2.deriv2 u θ := by
  have h1 := IntervalH1.value_ae_eq_taylor hab (IntervalH2.lowerOrder u)
  have h2 := IntervalH2.deriv_ae_eq_taylor hab u
  filter_upwards [h1, ae_restrict_mem measurableSet_Ioo] with s hs1 hmem
  rw [IntervalH2.value, hs1]
  have hsIcc : s ∈ Set.Icc a b := Set.Ioo_subset_Icc_self hmem
  have hint_deriv : ∫ τ in a..s, IntervalH1.deriv (IntervalH2.lowerOrder u) τ =
      ∫ τ in a..s, (IntervalH2.derivEvalLeft u + ∫ θ in a..τ, IntervalH2.deriv2 u θ) := by
    rw [intervalIntegral.integral_of_le hmem.1.le, intervalIntegral.integral_of_le hmem.1.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    have hsub : Set.Ioo a s ⊆ Set.Ioo a b := Set.Ioo_subset_Ioo le_rfl hmem.2.le
    have h2' : ∀ᵐ τ ∂volume.restrict (Set.Ioo a s),
        IntervalH2.deriv u τ = IntervalH2.derivEvalLeft u + ∫ θ in a..τ, IntervalH2.deriv2 u θ :=
      ae_restrict_of_ae_restrict_of_subset hsub h2
    exact (ae_restrict_iff' measurableSet_Ioo).mp h2'
  have hint_const : IntervalIntegrable (fun _ : ℝ ↦ IntervalH2.derivEvalLeft u) volume a s :=
    intervalIntegrable_const
  have hint_iter : IntervalIntegrable (fun τ ↦ ∫ θ in a..τ, IntervalH2.deriv2 u θ) volume a s := by
    have hint_Icc : IntegrableOn (IntervalH2.deriv2 u) (Set.Icc a b) volume :=
      integrableOn_Icc_of_integrableOn_Ioo (IntervalL2.integrableOn_Ioo (IntervalH2.deriv2 u))
    have hcont : ContinuousOn (fun τ ↦ ∫ θ in a..τ, IntervalH2.deriv2 u θ) (Set.Icc a b) := by
      have hc := intervalIntegral.continuousOn_primitive_interval (a := a) (b := b)
        (by rwa [Set.uIcc_of_le hab])
      rwa [Set.uIcc_of_le hab] at hc
    refine (hcont.mono ?_).intervalIntegrable
    rw [Set.uIcc_of_le hmem.1.le]
    exact Set.Icc_subset_Icc le_rfl hmem.2.le
  rw [hint_deriv, intervalIntegral.integral_add hint_const hint_iter,
    intervalIntegral.integral_const,
    iterated_integral_eq_sub_smul hsIcc (IntervalH2.deriv2 u), ← add_assoc]
  rfl

end Papers.arxiv_2212_08119
