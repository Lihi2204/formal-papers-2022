module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gulcin Dinc Yalcin and Refail Kasimbeyli,
   "On radially epidifferentiable functions and regularity conditions in nonconvex optimization",
   arXiv:2209.02118 (v1, 2022-09-05), https://arxiv.org/abs/2209.02118. Original paper copyright
   (c) 2022 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4 (licensed
   under Apache-2.0); no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2209_02118.RadialProperties
public import PaperLib.Optimization.VariationalAnalysis.Subderivative

/-!
# Regularity Conditions via Generalized Derivatives (`arXiv:2209.02118v1`, Section 4)

Formalization of the regularity ordering chain, nonconvex regularity characterizations, and sharp
repairs in Section 4 of Gulcin Dinc Yalcin and Refail Kasimbeyli,
*On radially epidifferentiable functions and regularity conditions in nonconvex optimization*
(`arXiv:2209.02118v1`,
`gdy_rk_radial_epiderivatives_05_09_2022.tex`). Planar and
infinite-dimensional sharpness counterexamples appear in
`Papers.arxiv_2209_02118.RegularityCounterexamples`, and illustrative examples appear in the
companion Section 4 example modules. All declarations are proved under standard Lean axioms.

## Main declarations

- **Rockafellar–Wets regularity**: `rockafellar_wets_regularity_iff`,
  `rockafellar_wets_regularity_euclidean_iff`, `rockafellar_wets_regularity_moreover`.
- **Ordering chain**: `radialEpideriv_le_rockafellarSubderiv_ereal`,
  `radialEpideriv_le_rockafellarSubderiv`, `radialEpideriv_le_chain`,
  `radialEpideriv_sub_le_chain`, `disproof_raddirclarkederdir_mismatched_h`.
- **Subderivative & directional-derivative regularity**:
  `radialEpideriv_eq_rockafellarSubderiv_dir_iff`, `radialEpideriv_eq_rockafellarSubderiv_iff`,
  `radialEpideriv_eq_dirDeriv_iff`, `radialEpideriv_eq_rockafellarSubderiv_of_dirDeriv_le_sub`,
  `radialEpideriv_eq_dirDeriv_iff_of_isLocallyLipschitzAt`, `radialEpideriv_eq_dirDeriv_iff_real`.
- **Clarke regularity**: `clarkeDirDeriv_eq_dirDeriv_of_forall_le_sub`,
  `radialEpideriv_eq_clarkeDirDeriv_iff_of_lowerSemicontinuous`,
  `radialEpideriv_eq_clarkeDirDeriv_iff_of_isLocallyLipschitzAt`,
  `isLocallyLipschitzAt_of_forall_clarkeDirDeriv_ne_top`, `radialEpideriv_eq_clarkeDirDeriv_iff`,
  `radialEpideriv_eq_clarkeDirDeriv_euclidean_iff`, `norm_euclidean_two_regularity_witness`.

## Source correspondence

Anchored to `gdy_rk_radial_epiderivatives_05_09_2022.tex`
(`arXiv:2209.02118v1`, Section 4, , lines 714–835):

- Theorem  (Rockafellar–Wets 2009, Theorem 9.16):
  `rockafellar_wets_regularity_iff`, `rockafellar_wets_regularity_euclidean_iff`,
  `rockafellar_wets_regularity_moreover`.
- Equation `\eqref{raddirclarkederdir}`: `radialEpideriv_le_rockafellarSubderiv_ereal`,
  `radialEpideriv_le_rockafellarSubderiv`, `radialEpideriv_le_chain`,
  `radialEpideriv_sub_le_chain`, `disproof_raddirclarkederdir_mismatched_h`.
- Theorem  (`\eqref{radekclarkederdir}`, `\eqref{maindircondeqthm}`):
  `clarkeDirDeriv_eq_dirDeriv_of_forall_le_sub`,
  `isLocallyLipschitzAt_of_forall_clarkeDirDeriv_ne_top`, `radialEpideriv_eq_clarkeDirDeriv_iff`,
  `radialEpideriv_eq_clarkeDirDeriv_euclidean_iff`,
  `radialEpideriv_eq_clarkeDirDeriv_iff_of_isLocallyLipschitzAt`,
  `radialEpideriv_eq_clarkeDirDeriv_iff_of_lowerSemicontinuous`,
  `norm_euclidean_two_regularity_witness`.
- Corollary  (`\eqref{radekdirder}`, `\eqref{condradepidereqdirder}`):
  `radialEpideriv_eq_dirDeriv_iff_real`, `radialEpideriv_eq_dirDeriv_iff`,
  `radialEpideriv_eq_dirDeriv_iff_of_isLocallyLipschitzAt`,
  `radialEpideriv_eq_rockafellarSubderiv_of_dirDeriv_le_sub`.
- Corollary  (`\eqref{condradepidereqsubder}`):
  `radialEpideriv_eq_rockafellarSubderiv_dir_iff`, `radialEpideriv_eq_rockafellarSubderiv_iff`.

## Formalization Notes

1. **Equation `\eqref{raddirclarkederdir}` (line 731)**: prints `df(\overline{x}; h)` rather than
   `df(\overline{x}; x - \overline{x})` (`disproof_raddirclarkederdir_mismatched_h`; repaired in
   `radialEpideriv_le_chain` and `radialEpideriv_sub_le_chain`).
2. **Theorem  (lines 741–754)**: in infinite dimensions, global
   Clarke domination forces `f' = f^\circ` (`clarkeDirDeriv_eq_dirDeriv_of_forall_le_sub`) while
   `df = f'` can fail (`Papers.arxiv_2209_02118.RegularityCounterexamples`); finite dimensions,
   local Lipschitzness, or lower semicontinuity of `dirDeriv f x₀` restores the equivalence.
3. **Corollary  (lines 786–799)**: holds unconditionally on `ℝ`
   (`radialEpideriv_eq_dirDeriv_iff_real`), while in dimension `≥ 2` global `dirDeriv` domination
   yields `f^r = df` (`radialEpideriv_eq_rockafellarSubderiv_of_dirDeriv_le_sub`) and requires
   lower semicontinuity of `dirDeriv f x₀` or local Lipschitzness for `df = f'`.
-/

public section

open Filter Set VariationalAnalysis
open scoped Topology

namespace Papers.arxiv_2209_02118

/-! ### Private Helpers -/

private lemma le_of_epigraph_subset {E : Type*} {f₁ f₂ : E → EReal}
    (hsub : epigraph f₁ ⊆ epigraph f₂) (h : E) : f₂ h ≤ f₁ h := by
  cases hf₁ : f₁ h with
  | top => exact le_top
  | coe r =>
    have hmem : (h, r) ∈ epigraph f₁ := by simp [mem_epigraph_iff, hf₁]
    simpa [mem_epigraph_iff, hf₁] using hsub hmem
  | bot =>
    refine EReal.le_of_forall_lt_iff_le.mp fun y _ ↦ ?_
    have hmem : (h, y) ∈ epigraph f₁ := by simp [mem_epigraph_iff, hf₁]
    simpa [mem_epigraph_iff] using hsub hmem

private lemma isClosed_epigraph_of_lowerSemicontinuous {E : Type*} [TopologicalSpace E]
    {g : E → EReal} (hg : LowerSemicontinuous g) : IsClosed (epigraph g) := by
  rw [show epigraph g =
      (fun p : E × ℝ ↦ (p.1, (p.2 : EReal))) ⁻¹' {p : E × EReal | g p.1 ≤ p.2} by
    ext p; simp [mem_epigraph_iff]]
  exact hg.isClosed_epigraph.preimage
    (continuous_fst.prodMk (continuous_coe_real_ereal.comp continuous_snd))

private lemma lowerSemicontinuous_coe_ereal {E : Type*} [TopologicalSpace E] {φ : E → ℝ}
    (hφ : LowerSemicontinuous φ) : LowerSemicontinuous (fun x ↦ (φ x : EReal)) := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro b
  induction b with
  | bot =>
    rw [show (fun x ↦ (φ x : EReal)) ⁻¹' Ioi (⊥ : EReal) = univ by ext x; simp [EReal.bot_lt_coe]]
    exact isOpen_univ
  | top =>
    rw [show (fun x ↦ (φ x : EReal)) ⁻¹' Ioi (⊤ : EReal) = ∅ by ext x; simp]
    exact isOpen_empty
  | coe r =>
    rw [show (fun x ↦ (φ x : EReal)) ⁻¹' Ioi (r : EReal) = {x : E | r < φ x} by
      ext x; simp [EReal.coe_lt_coe_iff]]
    exact hφ.isOpen_preimage r

private lemma le_radialEpideriv_coe_of_lsc_posHom {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {f : E → ℝ} {x₀ : E} {g : E → EReal}
    (hg_lsc : LowerSemicontinuous g) (hg0 : g 0 ≤ 0)
    (hg_pos : ∀ ⦃c : ℝ⦄, 0 < c → ∀ v : E, g (c • v) = (c : EReal) * g v)
    (hle : ∀ x : E, g (x - x₀) ≤ ((f x - f x₀ : ℝ) : EReal)) (h : E) :
    g h ≤ radialEpideriv (fun z ↦ (f z : EReal)) x₀ h := by
  have hg_cone : ∀ ⦃c : ℝ⦄, 0 ≤ c → ∀ ⦃v : E × ℝ⦄, v ∈ epigraph g → c • v ∈ epigraph g := by
    intro c hc v hv
    rw [mem_epigraph_iff] at hv ⊢
    rcases hc.eq_or_lt with rfl | hc_pos
    · simpa using hg0
    · change g (c • v.1) ≤ ((c * v.2 : ℝ) : EReal)
      rw [hg_pos hc_pos v.1, EReal.coe_mul]
      exact mul_le_mul_of_nonneg_left hv (EReal.coe_nonneg.mpr hc_pos.le)
  have hsub_epi :
      closedRadialCone (epigraph (fun z ↦ (f z : EReal))) (x₀, f x₀) ⊆ epigraph g := by
    refine closedRadialCone_subset_of_sub_mem (isClosed_epigraph_of_lowerSemicontinuous hg_lsc)
      hg_cone fun p hp ↦ ?_
    rw [mem_epigraph_iff, EReal.coe_le_coe_iff] at hp
    exact mem_epigraph_iff.mpr ((hle p.1).trans (EReal.coe_le_coe_iff.mpr (sub_le_sub_right hp _)))
  have hepi_eq : epigraph (radialEpideriv (fun z ↦ (f z : EReal)) x₀) =
      closedRadialCone (epigraph (fun z ↦ (f z : EReal))) (x₀, f x₀) := by
    simpa only [EReal.toReal_coe] using epigraph_radialEpideriv_eq_closedRadialCone
      (f := fun z ↦ (f z : EReal)) (EReal.coe_ne_bot _) (EReal.coe_ne_top _)
  rw [← hepi_eq] at hsub_epi
  exact le_of_epigraph_subset hsub_epi h

private lemma hasDirDerivAt_eq_of_isLocallyLipschitzAt {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} {x₀ : E}
    (hdir : ∀ h : E, ∃ d : ℝ, HasDirDerivAt f d x₀ h) (hlip : IsLocallyLipschitzAt f x₀) (h : E) :
    rockafellarSubderiv (fun z ↦ (f z : EReal)) x₀ h = (dirDeriv f x₀ h : EReal) := by
  obtain ⟨d, hd⟩ := hdir h
  exact rockafellarSubderiv_eq_dirDeriv_of_hasDirDerivAt_of_isLocallyLipschitzAt hlip hd

private lemma lowerSemicontinuous_dirDeriv_of_rockafellarSubderiv_eq {E : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] {f : E → ℝ} {x₀ : E}
    (heq : ∀ h : E,
      rockafellarSubderiv (fun z ↦ (f z : EReal)) x₀ h = (dirDeriv f x₀ h : EReal)) :
    LowerSemicontinuous (dirDeriv f x₀) := by
  rw [lowerSemicontinuous_iff_isOpen_preimage]
  intro r
  rw [show dirDeriv f x₀ ⁻¹' Ioi r =
      {h : E | (r : EReal) < rockafellarSubderiv (fun z ↦ (f z : EReal)) x₀ h} by
    ext h; simp only [mem_preimage, mem_Ioi, Set.mem_ofPred_eq, heq h, EReal.coe_lt_coe_iff]]
  exact (lowerSemicontinuous_rockafellarSubderiv (fun z ↦ (f z : EReal)) x₀).isOpen_preimage _

/-! ### Rockafellar–Wets Regularity Criterion -/

/-- Regularity criterion on open subsets of finite-dimensional real normed spaces: a real-valued
function `f` on an open set `O` is locally Lipschitz on `O` and Clarke regular at every `x ∈ O` iff
`HasDirDerivAt f d x h` exists finitely for all `x ∈ O`, `h : E` and `x ↦ dirDeriv f x h` is upper
semicontinuous on `O` for each fixed `h : E`. -/
theorem rockafellar_wets_regularity_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {O : Set E} {f : E → ℝ} (hO : IsOpen O) :
    (LocallyLipschitzOn O f ∧ ∀ x ∈ O, IsClarkeRegularAt f x) ↔
      (∀ x ∈ O, ∀ h : E, ∃ d : ℝ, HasDirDerivAt f d x h) ∧
        ∀ h : E, UpperSemicontinuousOn (fun x ↦ dirDeriv f x h) O :=
  rockafellarWets_regularity_iff hO

/-- Finite-dimensional Euclidean specialization of `rockafellar_wets_regularity_iff` on
`EuclideanSpace ℝ (Fin n)`. -/
theorem rockafellar_wets_regularity_euclidean_iff {n : ℕ}
    {O : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ} (hO : IsOpen O) :
    (LocallyLipschitzOn O f ∧ ∀ x ∈ O, IsClarkeRegularAt f x) ↔
      (∀ x ∈ O, ∀ h : EuclideanSpace ℝ (Fin n), ∃ d : ℝ, HasDirDerivAt f d x h) ∧
        ∀ h : EuclideanSpace ℝ (Fin n), UpperSemicontinuousOn (fun x ↦ dirDeriv f x h) O :=
  rockafellarWets_regularity_iff hO

/-- Joint upper semicontinuity of `(x, h) ↦ dirDeriv f x h` on `O ×ˢ Set.univ`, joint directional
difference-quotient convergence, and equality `df(x; h) = f'(x; h) = f^\circ(x; h)` on an open set
`O` when directional derivatives exist finitely and are upper semicontinuous in `x` on `O`. -/
theorem rockafellar_wets_regularity_moreover {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {O : Set E} {f : E → ℝ} (hO : IsOpen O)
    (hEx : ∀ x ∈ O, ∀ h : E, ∃ d : ℝ, HasDirDerivAt f d x h)
    (hUsc : ∀ h : E, UpperSemicontinuousOn (fun x ↦ dirDeriv f x h) O) :
    UpperSemicontinuousOn (fun p : E × E ↦ dirDeriv f p.1 p.2) (O ×ˢ Set.univ) ∧
      ∀ x ∈ O, ∀ h : E,
        Tendsto (fun p : E × ℝ ↦ (f (x + p.2 • p.1) - f x) / p.2)
          (𝓝 h ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (dirDeriv f x h)) ∧
          rockafellarSubderiv (fun z ↦ (f z : EReal)) x h = (dirDeriv f x h : EReal) ∧
          clarkeDirDeriv f x h = (dirDeriv f x h : EReal) :=
  rockafellarWets_regularity_moreover_of_upperSemicontinuousOn hO hEx hUsc

/-! ### Fundamental Ordering Chain -/

/-- At any finite point `f x₀ ≠ ⊥` and `f x₀ ≠ ⊤` in a real topological vector space, the radial
epiderivative is bounded above by Rockafellar's lower subderivative in every direction `h : E`. -/
theorem radialEpideriv_le_rockafellarSubderiv_ereal {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {f : E → EReal} {x₀ : E} (hbot : f x₀ ≠ ⊥) (htop : f x₀ ≠ ⊤) (h : E) :
    radialEpideriv f x₀ h ≤ rockafellarSubderiv f x₀ h := by
  rw [← EReal.le_of_forall_lt_iff_le]
  intro y hy
  rw [rockafellarSubderiv_def, ite_eq_left_iff.mpr fun hc ↦ absurd ⟨hbot, htop⟩ hc] at hy
  have hfreq := frequently_lt_of_liminf_lt (by isBoundedDefault) hy
  rw [radialEpideriv_le_iff hbot htop, mem_closedRadialCone_iff, mem_closure_iff_nhds]
  intro W hW
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp hW
  obtain ⟨p, hp_lt, hpU, ht_pos⟩ :=
    (hfreq.and_eventually (prod_mem_prod hU (self_mem_nhdsWithin (s := Ioi (0 : ℝ))))).exists
  have hf_le : f (x₀ + p.2 • p.1) ≤ (((f x₀).toReal + p.2 * y : ℝ) : EReal) := by
    cases hfval : f (x₀ + p.2 • p.1) with
    | bot => exact bot_le
    | top => rw [hfval] at hp_lt; exact absurd hp_lt (not_lt_of_ge le_top)
    | coe r =>
      rw [hfval] at hp_lt
      exact EReal.coe_le_coe_iff.mpr
        (by linarith [(div_lt_iff₀ ht_pos).mp (EReal.coe_lt_coe_iff.mp hp_lt)])
  refine ⟨(p.2)⁻¹ • ((x₀ + p.2 • p.1, (f x₀).toReal + p.2 * y) - (x₀, (f x₀).toReal)),
    hUV ⟨?_, ?_⟩, (p.2)⁻¹, (x₀ + p.2 • p.1, (f x₀).toReal + p.2 * y),
    (inv_pos.mpr ht_pos).le, by simpa [mem_epigraph_iff] using hf_le, rfl⟩
  · simpa [smul_smul, inv_mul_cancel₀ ht_pos.ne'] using hpU
  · change (p.2)⁻¹ * ((f x₀).toReal + p.2 * y - (f x₀).toReal) ∈ V
    rw [show (p.2)⁻¹ * ((f x₀).toReal + p.2 * y - (f x₀).toReal) = y by
      field_simp [ht_pos.ne']; ring]
    exact mem_of_mem_nhds hV

/-- Unconditional inequality `f^r(x₀; h) ≤ df(x₀; h)` for a real-valued function `f : E → ℝ` in any
real topological vector space. -/
theorem radialEpideriv_le_rockafellarSubderiv {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] (f : E → ℝ) (x₀ h : E) :
    radialEpideriv (fun z ↦ (f z : EReal)) x₀ h ≤
      rockafellarSubderiv (fun z ↦ (f z : EReal)) x₀ h :=
  radialEpideriv_le_rockafellarSubderiv_ereal (f := fun z ↦ (f z : EReal))
    (EReal.coe_ne_bot _) (EReal.coe_ne_top _) h

/-- Fundamental ordering chain in direction `h` when `f'(x₀; h)` exists finitely:
`f^r(x₀; h) ≤ df(x₀; h) ≤ f'(x₀; h) ≤ f^\circ(x₀; h)`. -/
theorem radialEpideriv_le_chain {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x₀ h : E} (hd : ∃ d : ℝ, HasDirDerivAt f d x₀ h) :
    radialEpideriv (fun z ↦ (f z : EReal)) x₀ h ≤
        rockafellarSubderiv (fun z ↦ (f z : EReal)) x₀ h ∧
      rockafellarSubderiv (fun z ↦ (f z : EReal)) x₀ h ≤ (dirDeriv f x₀ h : EReal) ∧
      (dirDeriv f x₀ h : EReal) ≤ clarkeDirDeriv f x₀ h := by
  obtain ⟨d, hd⟩ := hd; rw [hd.dirDeriv_eq]
  exact ⟨radialEpideriv_le_rockafellarSubderiv f x₀ h,
    hd.rockafellarSubderiv_le, hd.le_clarkeDirDeriv⟩

/-- Fundamental ordering chain in uniform displacement direction `x - x₀` when `f'(x₀; x - x₀)`
exists finitely: `f^r(x₀; x - x₀) ≤ df(x₀; x - x₀) ≤ f'(x₀; x - x₀) ≤ f^\circ(x₀; x - x₀)`. -/
theorem radialEpideriv_sub_le_chain {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x₀ x : E} (hd : ∃ d : ℝ, HasDirDerivAt f d x₀ (x - x₀)) :
    radialEpideriv (fun z ↦ (f z : EReal)) x₀ (x - x₀) ≤
        rockafellarSubderiv (fun z ↦ (f z : EReal)) x₀ (x - x₀) ∧
      rockafellarSubderiv (fun z ↦ (f z : EReal)) x₀ (x - x₀) ≤
        (dirDeriv f x₀ (x - x₀) : EReal) ∧
      (dirDeriv f x₀ (x - x₀) : EReal) ≤ clarkeDirDeriv f x₀ (x - x₀) :=
  radialEpideriv_le_chain hd

/-- Counterexample showing that mismatching the subderivative direction `h` against the
displacement `x - x₀` fails: for `f = id : ℝ → ℝ`, `x₀ = 0`, `x = -1`, and `h = 1`,
`df(0; 1) = 1 > -1 = f'(0; -1)`. -/
theorem disproof_raddirclarkederdir_mismatched_h :
    rockafellarSubderiv (fun z : ℝ ↦ (z : EReal)) 0 1 = (1 : EReal) ∧
      (dirDeriv id 0 ((-1 : ℝ) - 0) : EReal) = (-1 : EReal) ∧
      ¬ (rockafellarSubderiv (fun z : ℝ ↦ (z : EReal)) 0 1 ≤
        (dirDeriv id 0 ((-1 : ℝ) - 0) : EReal)) := by
  have hid : ∀ w : ℝ, HasDirDerivAt id w 0 w := fun w ↦ hasDirDerivAt_iff.mpr <|
    tendsto_const_nhds.congr' <| by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t); simp [smul_eq_mul, ht.ne']
  have hlip : IsLocallyLipschitzAt (id : ℝ → ℝ) 0 := isLocallyLipschitzAt_iff.mpr
    ⟨1, isLocallyLipschitzWithAt_iff.mpr ⟨zero_le_one, univ, univ_mem, fun y _ z _ ↦ by
      rw [one_mul, Real.norm_eq_abs]; exact le_rfl⟩⟩
  have hrock : rockafellarSubderiv (fun z : ℝ ↦ (z : EReal)) 0 1 = (1 : EReal) := by
    have heq := rockafellarSubderiv_eq_dirDeriv_of_hasDirDerivAt_of_isLocallyLipschitzAt
      hlip (hid 1)
    rwa [(hid 1).dirDeriv_eq, EReal.coe_one] at heq
  have hdir : (dirDeriv id 0 ((-1 : ℝ) - 0) : EReal) = (-1 : EReal) := by
    rw [sub_zero, (hid (-1)).dirDeriv_eq, EReal.coe_neg, EReal.coe_one]
  refine ⟨hrock, hdir, ?_⟩
  rw [hrock, hdir, not_le]; exact EReal.coe_lt_coe_iff.mpr (by norm_num)

/-! ### Subderivative Regularity -/

section SubderivativeRegularity

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousSMul ℝ E]

/-- Direction-indexed subderivative regularity characterization: assuming finite Rockafellar
subderivatives in every direction at `x₀`, `f` is radially epidifferentiable at `x₀` and
`radialEpideriv` agrees with `rockafellarSubderiv` in every direction `h : E` iff
`rockafellarSubderiv (fun z ↦ (f z : EReal)) x₀ (x - x₀) ≤ ((f x - f x₀ : ℝ) : EReal)` for all
`x : E`. -/
theorem radialEpideriv_eq_rockafellarSubderiv_dir_iff {f : E → ℝ} {x₀ : E}
    (hsub : ∀ h : E, rockafellarSubderiv (fun z ↦ (f z : EReal)) x₀ h ≠ ⊥ ∧
      rockafellarSubderiv (fun z ↦ (f z : EReal)) x₀ h ≠ ⊤) :
    (IsRadiallyEpidifferentiableAt (fun z ↦ (f z : EReal)) x₀ ∧
      ∀ h : E, radialEpideriv (fun z ↦ (f z : EReal)) x₀ h =
        rockafellarSubderiv (fun z ↦ (f z : EReal)) x₀ h) ↔
      ∀ x : E, rockafellarSubderiv (fun z ↦ (f z : EReal)) x₀ (x - x₀) ≤
        ((f x - f x₀ : ℝ) : EReal) := by
  constructor
  · rintro ⟨_, heq⟩ x; rw [← heq (x - x₀)]; exact radialEpideriv_coe_le_sub f x₀ x
  · intro hle
    have heq : ∀ h : E, radialEpideriv (fun z ↦ (f z : EReal)) x₀ h =
        rockafellarSubderiv (fun z ↦ (f z : EReal)) x₀ h := fun h ↦
      le_antisymm (radialEpideriv_le_rockafellarSubderiv f x₀ h)
        (le_radialEpideriv_coe_of_lsc_posHom
          (lowerSemicontinuous_rockafellarSubderiv (fun z ↦ (f z : EReal)) x₀)
          (by simpa using (hasDirDerivAt_zero_right f x₀).rockafellarSubderiv_le)
          (fun c hc v ↦ rockafellarSubderiv_smul_of_pos (fun z ↦ (f z : EReal)) x₀ v hc) hle h)
    exact ⟨isRadiallyEpidifferentiableAt_iff.mpr ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _,
      fun h ↦ by rw [heq h]; exact hsub h⟩, heq⟩

/-- Subderivative regularity characterization in displacement form: assuming finite Rockafellar
subderivatives in every direction at `x₀`, `f` is radially epidifferentiable at `x₀` and
`f^r(x₀; x - x₀) = df(x₀; x - x₀)` for all `x : E` iff `df(x₀; x - x₀) ≤ f x - f x₀` for all
`x : E`. -/
theorem radialEpideriv_eq_rockafellarSubderiv_iff {f : E → ℝ} {x₀ : E}
    (hsub : ∀ h : E, rockafellarSubderiv (fun z ↦ (f z : EReal)) x₀ h ≠ ⊥ ∧
      rockafellarSubderiv (fun z ↦ (f z : EReal)) x₀ h ≠ ⊤) :
    (IsRadiallyEpidifferentiableAt (fun z ↦ (f z : EReal)) x₀ ∧
      ∀ x : E, radialEpideriv (fun z ↦ (f z : EReal)) x₀ (x - x₀) =
        rockafellarSubderiv (fun z ↦ (f z : EReal)) x₀ (x - x₀)) ↔
      ∀ x : E, rockafellarSubderiv (fun z ↦ (f z : EReal)) x₀ (x - x₀) ≤
        ((f x - f x₀ : ℝ) : EReal) := by
  refine ⟨fun ⟨_, heq⟩ x ↦ by rw [← heq x]; exact radialEpideriv_coe_le_sub f x₀ x, fun hle ↦ ?_⟩
  have hdir := (radialEpideriv_eq_rockafellarSubderiv_dir_iff hsub).mpr hle
  exact ⟨hdir.1, fun x ↦ hdir.2 (x - x₀)⟩

end SubderivativeRegularity

/-! ### Directional-Derivative Regularity and Sharp Repairs -/

/-- General-dimension directional-derivative regularity characterization under lower
semicontinuity of `dirDeriv f x₀`: `f` is radially epidifferentiable at `x₀` with
`f^r(x₀; x - x₀) = df(x₀; x - x₀) = f'(x₀; x - x₀)` for all `x : E` iff
`dirDeriv f x₀ (x - x₀) ≤ f x - f x₀` for all `x : E`. -/
theorem radialEpideriv_eq_dirDeriv_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {f : E → ℝ} {x₀ : E}
    (hdir : ∀ h : E, ∃ d : ℝ, HasDirDerivAt f d x₀ h) (hlsc : LowerSemicontinuous (dirDeriv f x₀)) :
    (IsRadiallyEpidifferentiableAt (fun z ↦ (f z : EReal)) x₀ ∧
      ∀ x : E, radialEpideriv (fun z ↦ (f z : EReal)) x₀ (x - x₀) =
          rockafellarSubderiv (fun z ↦ (f z : EReal)) x₀ (x - x₀) ∧
        rockafellarSubderiv (fun z ↦ (f z : EReal)) x₀ (x - x₀) =
          (dirDeriv f x₀ (x - x₀) : EReal)) ↔
      ∀ x : E, dirDeriv f x₀ (x - x₀) ≤ f x - f x₀ := by
  constructor
  · rintro ⟨_, heq⟩ x
    rw [← EReal.coe_le_coe_iff, ← (heq x).2, ← (heq x).1]
    exact radialEpideriv_coe_le_sub f x₀ x
  · intro hle
    have heq : ∀ h : E, radialEpideriv (fun z ↦ (f z : EReal)) x₀ h =
          rockafellarSubderiv (fun z ↦ (f z : EReal)) x₀ h ∧
        rockafellarSubderiv (fun z ↦ (f z : EReal)) x₀ h = (dirDeriv f x₀ h : EReal) := fun h ↦ by
      have hle_rad : (dirDeriv f x₀ h : EReal) ≤ radialEpideriv (fun z ↦ (f z : EReal)) x₀ h :=
        le_radialEpideriv_coe_of_lsc_posHom (lowerSemicontinuous_coe_ereal hlsc)
          (by simp [(hasDirDerivAt_zero_right f x₀).dirDeriv_eq])
          (fun c hc v ↦ by
            obtain ⟨d, hd⟩ := hdir v
            rw [hd.dirDeriv_eq, (hd.smul_right_of_pos hc).dirDeriv_eq, EReal.coe_mul])
          (fun x ↦ EReal.coe_le_coe_iff.mpr (hle x)) h
      have hrad_sub := radialEpideriv_le_rockafellarSubderiv f x₀ h
      obtain ⟨d, hd⟩ := hdir h
      have hsub_dir :
          rockafellarSubderiv (fun z ↦ (f z : EReal)) x₀ h ≤ (dirDeriv f x₀ h : EReal) := by
        rw [hd.dirDeriv_eq]; exact hd.rockafellarSubderiv_le
      exact ⟨le_antisymm hrad_sub (hsub_dir.trans hle_rad),
        le_antisymm hsub_dir (hle_rad.trans hrad_sub)⟩
    refine ⟨isRadiallyEpidifferentiableAt_iff.mpr ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _,
      fun h ↦ ?_⟩, fun x ↦ heq (x - x₀)⟩
    rw [(heq h).1, (heq h).2]; exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩

/-- Partial directional-derivative converse without extra continuity: global domination by
`dirDeriv f x₀` together with finite Rockafellar subderivatives forces radial epidifferentiability
and `radialEpideriv = rockafellarSubderiv` in every direction, even when `rockafellarSubderiv` is
strictly smaller than `dirDeriv`. -/
theorem radialEpideriv_eq_rockafellarSubderiv_of_dirDeriv_le_sub {E : Type*} [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E] [ContinuousSMul ℝ E] {f : E → ℝ} {x₀ : E}
    (hdir : ∀ h : E, ∃ d : ℝ, HasDirDerivAt f d x₀ h)
    (hsub : ∀ h : E, rockafellarSubderiv (fun z ↦ (f z : EReal)) x₀ h ≠ ⊥ ∧
      rockafellarSubderiv (fun z ↦ (f z : EReal)) x₀ h ≠ ⊤)
    (hle : ∀ x : E, dirDeriv f x₀ (x - x₀) ≤ f x - f x₀) :
    IsRadiallyEpidifferentiableAt (fun z ↦ (f z : EReal)) x₀ ∧
      ∀ h : E, radialEpideriv (fun z ↦ (f z : EReal)) x₀ h =
        rockafellarSubderiv (fun z ↦ (f z : EReal)) x₀ h := by
  refine (radialEpideriv_eq_rockafellarSubderiv_dir_iff hsub).mpr fun x ↦ ?_
  obtain ⟨d, hd⟩ := hdir (x - x₀)
  have h1 := hd.rockafellarSubderiv_le
  rw [← hd.dirDeriv_eq] at h1
  exact h1.trans (EReal.coe_le_coe_iff.mpr (hle x))

/-- General seminormed-space directional-derivative regularity characterization under local
Lipschitz continuity at `x₀`. -/
theorem radialEpideriv_eq_dirDeriv_iff_of_isLocallyLipschitzAt {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {x₀ : E}
    (hdir : ∀ h : E, ∃ d : ℝ, HasDirDerivAt f d x₀ h) (hlip : IsLocallyLipschitzAt f x₀) :
    (IsRadiallyEpidifferentiableAt (fun z ↦ (f z : EReal)) x₀ ∧
      ∀ x : E, radialEpideriv (fun z ↦ (f z : EReal)) x₀ (x - x₀) =
          rockafellarSubderiv (fun z ↦ (f z : EReal)) x₀ (x - x₀) ∧
        rockafellarSubderiv (fun z ↦ (f z : EReal)) x₀ (x - x₀) =
          (dirDeriv f x₀ (x - x₀) : EReal)) ↔
      ∀ x : E, dirDeriv f x₀ (x - x₀) ≤ f x - f x₀ :=
  radialEpideriv_eq_dirDeriv_iff hdir
    (lowerSemicontinuous_dirDeriv_of_rockafellarSubderiv_eq
      (hasDirDerivAt_eq_of_isLocallyLipschitzAt hdir hlip))

private lemma tendsto_quot_real_of_pos_dir {f : ℝ → ℝ} {x₀ h s d : ℝ}
    (hs : s = 1 ∨ s = -1) (hhs : 0 < h * s) (hd : HasDirDerivAt f d x₀ s) :
    Tendsto (fun p : ℝ × ℝ ↦ (f (x₀ + p.2 • p.1) - f x₀) / p.2)
      (𝓝 h ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (dirDeriv f x₀ h)) := by
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hh_dir : dirDeriv f x₀ h = (h * s) * d := by
    have harg : (h * s) • s = h := by rw [smul_eq_mul, mul_assoc, hs2, mul_one]
    exact (harg ▸ hd.smul_right_of_pos hhs).dirDeriv_eq
  rw [hh_dir]
  have hmem_hs : {u : ℝ | 0 < u * s} ∈ 𝓝 h :=
    (continuous_id.mul continuous_const).continuousAt.preimage_mem_nhds (Ioi_mem_nhds hhs)
  have hprod : Tendsto (fun p : ℝ × ℝ ↦ p.2 * (p.1 * s)) (𝓝 h ×ˢ 𝓝[>] (0 : ℝ)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h0 : Tendsto (fun p : ℝ × ℝ ↦ p.2 * (p.1 * s)) (𝓝 (h, (0 : ℝ))) (𝓝 (0 * (h * s))) :=
        (continuous_snd.mul (continuous_fst.mul continuous_const)).continuousAt.tendsto
      rw [zero_mul] at h0
      exact h0.mono_left (by rw [nhds_prod_eq]; exact prod_mono_right _ nhdsWithin_le_nhds)
    · filter_upwards [prod_mem_prod hmem_hs (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))]
        with p ⟨hp1, hp2⟩ using mul_pos hp2 hp1
  have hlim : Tendsto (fun p : ℝ × ℝ ↦ (p.1 * s) * ((f (x₀ + (p.2 * (p.1 * s)) • s) - f x₀) /
      (p.2 * (p.1 * s)))) (𝓝 h ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 ((h * s) * d)) :=
    (((continuous_id.mul continuous_const).tendsto h).comp tendsto_fst).mul (hd.comp hprod)
  refine hlim.congr' ?_
  filter_upwards [prod_mem_prod hmem_hs (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))]
    with p ⟨hp1, hp2⟩
  have hp1s_ne : p.1 * s ≠ 0 := ne_of_gt hp1
  have hp2_ne : p.2 ≠ 0 := hp2.ne'
  rw [show p.2 • p.1 = (p.2 * (p.1 * s)) • s by
    simp only [smul_eq_mul]
    calc p.2 * p.1 = p.2 * (p.1 * (s * s)) := by rw [hs2, mul_one]
      _ = (p.2 * (p.1 * s)) * s := by ring]
  field_simp [hp1s_ne, hp2_ne]; exact mul_div_cancel_left₀ _ hp1s_ne

private lemma rockafellarSubderiv_eq_dirDeriv_of_hasDirDerivAt_real {f : ℝ → ℝ} {x₀ : ℝ}
    (hdir : ∀ h : ℝ, ∃ d : ℝ, HasDirDerivAt f d x₀ h) (h : ℝ) :
    rockafellarSubderiv (fun z ↦ (f z : EReal)) x₀ h = (dirDeriv f x₀ h : EReal) := by
  obtain ⟨d₁, hd₁⟩ := hdir 1
  obtain ⟨d₂, hd₂⟩ := hdir (-1)
  have htend : Tendsto (fun p : ℝ × ℝ ↦ (f (x₀ + p.2 • p.1) - f x₀) / p.2)
      (𝓝 h ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (dirDeriv f x₀ h)) := by
    rcases lt_trichotomy h 0 with hh | rfl | hh
    · exact tendsto_quot_real_of_pos_dir (Or.inr rfl) (by linarith) hd₂
    · rw [(hasDirDerivAt_zero_right f x₀).dirDeriv_eq]
      obtain ⟨δ₁, hδ₁, hb₁⟩ :=
        Metric.mem_nhdsWithin_iff.mp (hd₁.eventually (Metric.ball_mem_nhds d₁ zero_lt_one))
      obtain ⟨δ₂, hδ₂, hb₂⟩ :=
        Metric.mem_nhdsWithin_iff.mp (hd₂.eventually (Metric.ball_mem_nhds d₂ zero_lt_one))
      let M : ℝ := max (|d₁| + 1) (|d₂| + 1)
      have hray : ∀ {y s d δs : ℝ}, 0 < y → y < δs → |d| + 1 ≤ M →
          (∀ w ∈ Metric.ball (0 : ℝ) δs ∩ Ioi 0, dist ((f (x₀ + w • s) - f x₀) / w) d < 1) →
          |f (x₀ + y * s) - f x₀| ≤ M * y := fun {y s d δs} hy hyδ hdM hb ↦ by
        have hq : |(f (x₀ + y • s) - f x₀) / y - d| < 1 := by
          simpa [Real.dist_eq] using hb y ⟨by
            rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hy]; exact hyδ, hy⟩
        have hle : |(f (x₀ + y • s) - f x₀) / y| ≤ M := by
          linarith [abs_sub_abs_le_abs_sub ((f (x₀ + y • s) - f x₀) / y) d]
        rwa [smul_eq_mul, abs_div, abs_of_pos hy, div_le_iff₀ hy] at hle
      have hz_bd : ∀ z : ℝ, |z| < min δ₁ δ₂ → |f (x₀ + z) - f x₀| ≤ M * |z| := fun z hz ↦ by
        rcases lt_trichotomy z 0 with hz_lt | rfl | hz_gt
        · rw [abs_of_neg hz_lt] at hz ⊢
          simpa using hray (neg_pos.mpr hz_lt) (hz.trans_le (min_le_right _ _))
            (le_max_right _ _) hb₂
        · simp
        · rw [abs_of_pos hz_gt] at hz ⊢
          simpa using hray hz_gt (hz.trans_le (min_le_left _ _)) (le_max_left _ _) hb₁
      have hup : Tendsto (fun p : ℝ × ℝ ↦ M * |p.1|) (𝓝 0 ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have h0 : Tendsto (fun p : ℝ × ℝ ↦ M * |p.1|) (𝓝 (0, (0 : ℝ))) (𝓝 (M * |(0 : ℝ)|)) :=
          (continuous_const.mul continuous_fst.abs).continuousAt.tendsto
        rw [abs_zero, mul_zero] at h0
        exact h0.mono_left (by rw [nhds_prod_eq]; exact prod_mono_right _ nhdsWithin_le_nhds)
      refine squeeze_zero_norm' ?_ hup
      filter_upwards [prod_mem_prod (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
        (Ioo_mem_nhdsGT (lt_min hδ₁ hδ₂))] with p ⟨hu, ht₀, ht₁⟩
      have hu1 : |p.1| < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hu
      rw [Real.norm_eq_abs, smul_eq_mul, abs_div, abs_of_pos ht₀, div_le_iff₀ ht₀]
      calc |f (x₀ + p.2 * p.1) - f x₀|
          ≤ M * |p.2 * p.1| := hz_bd _ (by rw [abs_mul, abs_of_pos ht₀]; nlinarith)
        _ = M * |p.1| * p.2 := by rw [abs_mul, abs_of_pos ht₀]; ring
    · exact tendsto_quot_real_of_pos_dir (Or.inl rfl) (by linarith) hd₁
  rw [rockafellarSubderiv_coe]
  exact ((continuous_coe_real_ereal.tendsto (dirDeriv f x₀ h)).comp htend).liminf_eq

/-- Unconditional one-dimensional directional-derivative regularity characterization on `ℝ`: for
`f : ℝ → ℝ` directionally differentiable in every direction at `x₀`, `f` is radially
epidifferentiable at `x₀` with `f^r = df = f'` iff `dirDeriv f x₀ (x - x₀) ≤ f x - f x₀` for all
`x : ℝ`. -/
theorem radialEpideriv_eq_dirDeriv_iff_real {f : ℝ → ℝ} {x₀ : ℝ}
    (hdir : ∀ h : ℝ, ∃ d : ℝ, HasDirDerivAt f d x₀ h) :
    (IsRadiallyEpidifferentiableAt (fun z ↦ (f z : EReal)) x₀ ∧
      ∀ x : ℝ, radialEpideriv (fun z ↦ (f z : EReal)) x₀ (x - x₀) =
          rockafellarSubderiv (fun z ↦ (f z : EReal)) x₀ (x - x₀) ∧
        rockafellarSubderiv (fun z ↦ (f z : EReal)) x₀ (x - x₀) =
          (dirDeriv f x₀ (x - x₀) : EReal)) ↔
      ∀ x : ℝ, dirDeriv f x₀ (x - x₀) ≤ f x - f x₀ :=
  radialEpideriv_eq_dirDeriv_iff hdir
    (lowerSemicontinuous_dirDeriv_of_rockafellarSubderiv_eq
      (rockafellarSubderiv_eq_dirDeriv_of_hasDirDerivAt_real hdir))

/-! ### Clarke Regularity and Sharp Repairs -/

section SeminormedClarke

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- In any real seminormed space, global domination
`∀ x : E, clarkeDirDeriv f x₀ (x - x₀) ≤ ((f x - f x₀ : ℝ) : EReal)` together with directional
differentiability forces `(dirDeriv f x₀ h : EReal) = clarkeDirDeriv f x₀ h` for all `h : E`. -/
theorem clarkeDirDeriv_eq_dirDeriv_of_forall_le_sub {f : E → ℝ} {x₀ : E}
    (hdir : ∀ h : E, ∃ d : ℝ, HasDirDerivAt f d x₀ h)
    (hle : ∀ x : E, clarkeDirDeriv f x₀ (x - x₀) ≤ ((f x - f x₀ : ℝ) : EReal)) (h : E) :
    (dirDeriv f x₀ h : EReal) = clarkeDirDeriv f x₀ h := by
  obtain ⟨d, hd⟩ := hdir h; rw [hd.dirDeriv_eq]
  refine le_antisymm hd.le_clarkeDirDeriv ?_
  have hquot : ∀ t : ℝ, 0 < t →
      clarkeDirDeriv f x₀ h ≤ (((f (x₀ + t • h) - f x₀) / t : ℝ) : EReal) := fun t ht ↦ by
    have h1 : clarkeDirDeriv f x₀ (t • h) ≤ ((f (x₀ + t • h) - f x₀ : ℝ) : EReal) := by
      simpa only [add_sub_cancel_left] using hle (x₀ + t • h)
    rw [clarkeDirDeriv_smul_right_of_pos f x₀ h ht] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 (EReal.coe_nonneg.mpr (inv_pos.mpr ht).le)
    rw [div_eq_inv_mul, EReal.coe_mul]; refine le_of_eq_of_le ?_ hmul
    cases clarkeDirDeriv f x₀ h with
    | bot => rw [EReal.coe_mul_bot_of_pos ht, EReal.coe_mul_bot_of_pos (inv_pos.mpr ht)]
    | top => rw [EReal.coe_mul_top_of_pos ht, EReal.coe_mul_top_of_pos (inv_pos.mpr ht)]
    | coe r => rw [← EReal.coe_mul, ← EReal.coe_mul, ← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul]
  exact ge_of_tendsto ((continuous_coe_real_ereal.tendsto d).comp hd)
    (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ hquot t ht)

/-- General seminormed-space Clarke regularity equivalence under lower semicontinuity of
`dirDeriv f x₀`. -/
theorem radialEpideriv_eq_clarkeDirDeriv_iff_of_lowerSemicontinuous {f : E → ℝ} {x₀ : E}
    (hdir : ∀ h : E, ∃ d : ℝ, HasDirDerivAt f d x₀ h) (hlsc : LowerSemicontinuous (dirDeriv f x₀)) :
    (IsRadiallyEpidifferentiableAt (fun z ↦ (f z : EReal)) x₀ ∧
      ∀ x : E, radialEpideriv (fun z ↦ (f z : EReal)) x₀ (x - x₀) =
          rockafellarSubderiv (fun z ↦ (f z : EReal)) x₀ (x - x₀) ∧
        rockafellarSubderiv (fun z ↦ (f z : EReal)) x₀ (x - x₀) =
          (dirDeriv f x₀ (x - x₀) : EReal) ∧
        (dirDeriv f x₀ (x - x₀) : EReal) = clarkeDirDeriv f x₀ (x - x₀)) ↔
      ∀ x : E, clarkeDirDeriv f x₀ (x - x₀) ≤ ((f x - f x₀ : ℝ) : EReal) := by
  constructor
  · rintro ⟨_, heq⟩ x; have hx := heq x
    rw [← hx.2.2, ← hx.2.1, ← hx.1]; exact radialEpideriv_coe_le_sub f x₀ x
  · intro hle
    have hcl_eq := clarkeDirDeriv_eq_dirDeriv_of_forall_le_sub hdir hle
    have hdir_res := (radialEpideriv_eq_dirDeriv_iff hdir hlsc).mpr fun x ↦ by
      rw [← EReal.coe_le_coe_iff, hcl_eq (x - x₀)]; exact hle x
    exact ⟨hdir_res.1, fun x ↦ ⟨(hdir_res.2 x).1, (hdir_res.2 x).2, hcl_eq (x - x₀)⟩⟩

/-- General seminormed-space Clarke regularity equivalence under local Lipschitz continuity at
`x₀`. -/
theorem radialEpideriv_eq_clarkeDirDeriv_iff_of_isLocallyLipschitzAt {f : E → ℝ} {x₀ : E}
    (hdir : ∀ h : E, ∃ d : ℝ, HasDirDerivAt f d x₀ h) (hlip : IsLocallyLipschitzAt f x₀) :
    (IsRadiallyEpidifferentiableAt (fun z ↦ (f z : EReal)) x₀ ∧
      ∀ x : E, radialEpideriv (fun z ↦ (f z : EReal)) x₀ (x - x₀) =
          rockafellarSubderiv (fun z ↦ (f z : EReal)) x₀ (x - x₀) ∧
        rockafellarSubderiv (fun z ↦ (f z : EReal)) x₀ (x - x₀) =
          (dirDeriv f x₀ (x - x₀) : EReal) ∧
        (dirDeriv f x₀ (x - x₀) : EReal) = clarkeDirDeriv f x₀ (x - x₀)) ↔
      ∀ x : E, clarkeDirDeriv f x₀ (x - x₀) ≤ ((f x - f x₀ : ℝ) : EReal) :=
  radialEpideriv_eq_clarkeDirDeriv_iff_of_lowerSemicontinuous hdir
    (lowerSemicontinuous_dirDeriv_of_rockafellarSubderiv_eq
      (hasDirDerivAt_eq_of_isLocallyLipschitzAt hdir hlip))

private lemma exists_clarke_step_bound {f : E → ℝ} {x₀ v : E} (hcl : clarkeDirDeriv f x₀ v ≠ ⊤) :
    ∃ M δ η : ℝ, 0 ≤ M ∧ 0 < δ ∧ 0 < η ∧
      ∀ y ∈ Metric.ball x₀ δ, ∀ t ∈ Set.Ioo (0 : ℝ) η, f (y + t • v) - f y ≤ M * t := by
  have hex : ∃ M : ℝ, 0 ≤ M ∧ clarkeDirDeriv f x₀ v < (M : EReal) := by
    cases hz : clarkeDirDeriv f x₀ v with
    | bot => exact ⟨0, le_rfl, EReal.bot_lt_coe 0⟩
    | top => exact absurd hz hcl
    | coe r => exact ⟨max 0 (r + 1), le_max_left _ _,
        EReal.coe_lt_coe_iff.2 ((lt_add_one r).trans_le (le_max_right _ _))⟩
  obtain ⟨M, hM, hlt⟩ := hex; rw [clarkeDirDeriv_def] at hlt
  rcases Filter.eventually_prod_iff.mp (Filter.eventually_lt_of_limsup_lt hlt)
    with ⟨P, hP, Q, hQ, hPQ⟩
  obtain ⟨δ, hδ, hPball⟩ := Metric.mem_nhds_iff.mp hP
  obtain ⟨η, hη, hQball⟩ := (nhdsGT_basis (0 : ℝ)).mem_iff.mp hQ
  exact ⟨M, δ, η, hM, hδ, hη, fun y hy t ht ↦
    ((div_lt_iff₀ ht.1).mp (EReal.coe_lt_coe_iff.mp (hPQ (hPball hy) (hQball ht)))).le⟩

private lemma exists_clarke_sym_bound {f : E → ℝ} {x₀ v : E}
    (hp : clarkeDirDeriv f x₀ v ≠ ⊤) (hn : clarkeDirDeriv f x₀ (-v) ≠ ⊤) :
    ∃ M δ η : ℝ, 0 ≤ M ∧ 0 < δ ∧ 0 < η ∧
      ∀ y ∈ Metric.ball x₀ δ, ∀ c : ℝ, y + c • v ∈ Metric.ball x₀ δ → |c| < η →
        |f (y + c • v) - f y| ≤ M * |c| := by
  obtain ⟨M₁, δ₁, η₁, hM₁, hδ₁, hη₁, hb₁⟩ := exists_clarke_step_bound hp
  obtain ⟨M₂, δ₂, η₂, _, hδ₂, hη₂, hb₂⟩ := exists_clarke_step_bound hn
  have hpos : ∀ {z : E} {t : ℝ}, z ∈ Metric.ball x₀ (min δ₁ δ₂) →
      z + t • v ∈ Metric.ball x₀ (min δ₁ δ₂) → 0 < t → t < min η₁ η₂ →
      |f (z + t • v) - f z| ≤ max M₁ M₂ * t := fun {z t} hz hzt ht₀ htη ↦ by
    have h1 := (hb₁ z (Metric.ball_subset_ball (min_le_left _ _) hz) t
      ⟨ht₀, htη.trans_le (min_le_left _ _)⟩).trans
      (mul_le_mul_of_nonneg_right (le_max_left M₁ M₂) ht₀.le)
    have h2 := (hb₂ (z + t • v) (Metric.ball_subset_ball (min_le_right _ _) hzt) t
      ⟨ht₀, htη.trans_le (min_le_right _ _)⟩).trans
      (mul_le_mul_of_nonneg_right (le_max_right M₁ M₂) ht₀.le)
    rw [smul_neg, add_assoc, add_neg_cancel, add_zero] at h2; exact abs_le.mpr ⟨by linarith, h1⟩
  refine ⟨max M₁ M₂, min δ₁ δ₂, min η₁ η₂, le_max_of_le_left hM₁, lt_min hδ₁ hδ₂,
    lt_min hη₁ hη₂, fun y hy c hyc hc ↦ ?_⟩
  rcases lt_trichotomy c 0 with hlt | rfl | hgt
  · rw [abs_of_neg hlt, ← abs_sub_comm]
    have hy' : (y + c • v) + (-c) • v ∈ Metric.ball x₀ (min δ₁ δ₂) := by
      simpa [add_assoc, neg_smul] using hy
    simpa [add_assoc, neg_smul] using hpos hyc hy' (neg_pos.mpr hlt) (by rwa [abs_of_neg hlt] at hc)
  · simp
  · rw [abs_of_pos hgt]; exact hpos hy hyc hgt (by rwa [abs_of_pos hgt] at hc)

end SeminormedClarke

section FiniteDimClarke

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- In a finite-dimensional real normed space, if `clarkeDirDeriv f x₀ h ≠ ⊤` in every direction
`h : E`, then `f` is automatically locally Lipschitz at `x₀`. -/
theorem isLocallyLipschitzAt_of_forall_clarkeDirDeriv_ne_top {f : E → ℝ} {x₀ : E}
    (hcl : ∀ h : E, clarkeDirDeriv f x₀ h ≠ ⊤) : IsLocallyLipschitzAt f x₀ := by
  let d : ℕ := Module.finrank ℝ E
  let b : Module.Basis (Fin d) ℝ E := Module.finBasis ℝ E
  let e : E ≃L[ℝ] (Fin d → ℝ) := b.equivFunL
  choose M δ_i η_i hM_nn hδ_pos hη_pos hsym using fun i : Fin d ↦
    exists_clarke_sym_bound (hcl (b i)) (hcl (-b i))
  let δ₀ : ℝ := Finset.univ.fold min 1 δ_i
  let η₀ : ℝ := Finset.univ.fold min 1 η_i
  have hδ₀ : 0 < δ₀ := (Finset.lt_fold_min 0).mpr ⟨zero_lt_one, fun i _ ↦ hδ_pos i⟩
  have hη₀ : 0 < η₀ := (Finset.lt_fold_min 0).mpr ⟨zero_lt_one, fun i _ ↦ hη_pos i⟩
  let u₀ : Fin d → ℝ := e x₀
  obtain ⟨r₀, hr₀, hball⟩ := Metric.mem_nhds_iff.mp
    (show e.symm ⁻¹' Metric.ball x₀ δ₀ ∈ 𝓝 u₀ from e.symm.continuous.continuousAt.preimage_mem_nhds
      (by simpa [u₀] using Metric.ball_mem_nhds x₀ hδ₀))
  let r : ℝ := min (r₀ / 2) (η₀ / 4)
  have hr : 0 < r := lt_min (half_pos hr₀) (by positivity)
  let B : Set (Fin d → ℝ) := Set.pi Set.univ fun i ↦ Set.Icc (u₀ i - r) (u₀ i + r)
  let Q : Set E := e.symm '' B
  have hQ_ball : Q ⊆ Metric.ball x₀ δ₀ := by
    rintro y ⟨u, huB, rfl⟩
    refine hball (Metric.mem_ball.mpr (((dist_pi_le_iff hr.le).mpr fun i ↦ ?_).trans_lt
      ((min_le_left _ _).trans_lt (half_lt_self hr₀))))
    rw [Real.dist_eq, abs_le]
    exact ⟨by linarith [(huB i (mem_univ i)).1], by linarith [(huB i (mem_univ i)).2]⟩
  have hQ_nhds : Q ∈ 𝓝 x₀ := Filter.mem_of_superset
    (e.continuous.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds u₀ hr)) fun y hy ↦ by
      refine ⟨e y, fun i _ ↦ ?_, e.symm_apply_apply y⟩
      have hdist := (dist_le_pi_dist (e y) u₀ i).trans_lt (Metric.mem_ball.mp hy)
      rw [Real.dist_eq, abs_lt] at hdist; exact ⟨by linarith [hdist.1], by linarith [hdist.2]⟩
  let Kreal : ℝ := (∑ i : Fin d, M i) * ‖(e : E →L[ℝ] (Fin d → ℝ))‖
  refine isLocallyLipschitzAt_iff.mpr ⟨Kreal, isLocallyLipschitzWithAt_iff.mpr
    ⟨mul_nonneg (Finset.sum_nonneg fun i _ ↦ hM_nn i) (norm_nonneg _),
      Q, hQ_nhds, fun z ⟨v, hvB, hz⟩ y ⟨u, huB, hy⟩ ↦ ?_⟩⟩
  subst hz hy
  let m : Finset (Fin d) → Fin d → ℝ := fun s j ↦ if j ∈ s then v j else u j
  have hmB : ∀ s, m s ∈ B := fun s j hj ↦ by
    dsimp only [m]; split_ifs <;> [exact hvB j hj; exact huB j hj]
  have hind : ∀ s : Finset (Fin d),
      |f (e.symm (m s)) - f (e.symm u)| ≤ ∑ i ∈ s, M i * |v i - u i| := by
    intro s; induction s using Finset.induction with
    | empty => rw [show m ∅ = u by ext j; simp [m], sub_self, abs_zero, Finset.sum_empty]
    | insert i s hi ih =>
      have hm_ins : e.symm (m (insert i s)) = e.symm (m s) + (v i - u i) • b i := by
        have h1 : m (insert i s) = m s + (v i - u i) • Pi.single i (1 : ℝ) := by
          ext j; by_cases hj : j = i <;> simp [m, hj, hi]
        have h2 : e.symm (Pi.single i (1 : ℝ)) = b i := e.injective <| by
          rw [e.apply_symm_apply]; ext j
          change (Pi.single i (1 : ℝ) : Fin d → ℝ) j = b.equivFun (b i) j
          rw [Module.Basis.equivFun_self, Pi.single_apply]; simp [eq_comm]
        rw [h1, map_add, map_smul, h2]
      have hδ_le : δ₀ ≤ δ_i i :=
        (Finset.fold_min_le (δ_i i)).mpr (Or.inr ⟨i, Finset.mem_univ i, le_rfl⟩)
      have hη_le : η₀ ≤ η_i i :=
        (Finset.fold_min_le (η_i i)).mpr (Or.inr ⟨i, Finset.mem_univ i, le_rfl⟩)
      have hc_lt : |v i - u i| < η_i i := by
        have hc_le : |v i - u i| ≤ 2 * r := abs_le.mpr
          ⟨by linarith [(hvB i (mem_univ i)).1, (huB i (mem_univ i)).2],
           by linarith [(hvB i (mem_univ i)).2, (huB i (mem_univ i)).1]⟩
        have h2r : 2 * r < η₀ := by dsimp [r]; linarith [min_le_right (r₀ / 2) (η₀ / 4)]
        exact (hc_le.trans_lt h2r).trans_le hη_le
      have hstep := hsym i (e.symm (m s))
        (Metric.ball_subset_ball hδ_le (hQ_ball ⟨m s, hmB s, rfl⟩)) (v i - u i)
        (hm_ins ▸ Metric.ball_subset_ball hδ_le (hQ_ball ⟨m (insert i s), hmB _, rfl⟩)) hc_lt
      rw [← hm_ins] at hstep; rw [Finset.sum_insert hi]
      exact (abs_sub_le _ (f (e.symm (m s))) _).trans (add_le_add hstep ih)
  calc |f (e.symm v) - f (e.symm u)|
      ≤ ∑ i : Fin d, M i * |v i - u i| := by
        simpa [show m Finset.univ = v by ext j; simp [m]] using hind Finset.univ
    _ ≤ ∑ i : Fin d, M i * ‖v - u‖ := Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
        (by simpa [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (v - u) i) (hM_nn i)
    _ = (∑ i : Fin d, M i) * ‖e (e.symm v - e.symm u)‖ := by
        rw [← Finset.sum_mul, map_sub, e.apply_symm_apply, e.apply_symm_apply]
    _ ≤ Kreal * ‖e.symm v - e.symm u‖ := by
        dsimp [Kreal]; rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left ((e : E →L[ℝ] (Fin d → ℝ)).le_opNorm _)
          (Finset.sum_nonneg fun i _ ↦ hM_nn i)

/-- Clarke regularity characterization in finite-dimensional real normed spaces: assuming finite
directional derivatives and finite Clarke directional derivatives at `x₀` (which in finite
dimensions automatically force local Lipschitzness and finite Rockafellar subderivatives at `x₀`),
`f` is radially epidifferentiable at `x₀` and `f^r = df = f' = f^\circ` in every displacement
`x - x₀` iff `clarkeDirDeriv f x₀ (x - x₀) ≤ ((f x - f x₀ : ℝ) : EReal)` for all `x : E`. -/
theorem radialEpideriv_eq_clarkeDirDeriv_iff {f : E → ℝ} {x₀ : E}
    (hdir : ∀ h : E, ∃ d : ℝ, HasDirDerivAt f d x₀ h)
    (hcl : ∀ h : E, clarkeDirDeriv f x₀ h ≠ ⊥ ∧ clarkeDirDeriv f x₀ h ≠ ⊤) :
    (IsRadiallyEpidifferentiableAt (fun z ↦ (f z : EReal)) x₀ ∧
      ∀ x : E, radialEpideriv (fun z ↦ (f z : EReal)) x₀ (x - x₀) =
          rockafellarSubderiv (fun z ↦ (f z : EReal)) x₀ (x - x₀) ∧
        rockafellarSubderiv (fun z ↦ (f z : EReal)) x₀ (x - x₀) =
          (dirDeriv f x₀ (x - x₀) : EReal) ∧
        (dirDeriv f x₀ (x - x₀) : EReal) = clarkeDirDeriv f x₀ (x - x₀)) ↔
      ∀ x : E, clarkeDirDeriv f x₀ (x - x₀) ≤ ((f x - f x₀ : ℝ) : EReal) :=
  radialEpideriv_eq_clarkeDirDeriv_iff_of_isLocallyLipschitzAt hdir
    (isLocallyLipschitzAt_of_forall_clarkeDirDeriv_ne_top fun h ↦ (hcl h).2)

end FiniteDimClarke

/-- Euclidean specialization of `radialEpideriv_eq_clarkeDirDeriv_iff` on
`EuclideanSpace ℝ (Fin n)`. -/
theorem radialEpideriv_eq_clarkeDirDeriv_euclidean_iff {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hdir : ∀ h : EuclideanSpace ℝ (Fin n), ∃ d : ℝ, HasDirDerivAt f d x₀ h)
    (hcl : ∀ h : EuclideanSpace ℝ (Fin n),
      clarkeDirDeriv f x₀ h ≠ ⊥ ∧ clarkeDirDeriv f x₀ h ≠ ⊤) :
    (IsRadiallyEpidifferentiableAt (fun z ↦ (f z : EReal)) x₀ ∧
      ∀ x : EuclideanSpace ℝ (Fin n),
        radialEpideriv (fun z ↦ (f z : EReal)) x₀ (x - x₀) =
            rockafellarSubderiv (fun z ↦ (f z : EReal)) x₀ (x - x₀) ∧
          rockafellarSubderiv (fun z ↦ (f z : EReal)) x₀ (x - x₀) =
            (dirDeriv f x₀ (x - x₀) : EReal) ∧
          (dirDeriv f x₀ (x - x₀) : EReal) = clarkeDirDeriv f x₀ (x - x₀)) ↔
      ∀ x : EuclideanSpace ℝ (Fin n),
        clarkeDirDeriv f x₀ (x - x₀) ≤ ((f x - f x₀ : ℝ) : EReal) :=
  radialEpideriv_eq_clarkeDirDeriv_iff hdir hcl

/-! ### Planar Norm Regularity Witness -/

/-- Non-smooth planar witness on `EuclideanSpace ℝ (Fin 2)`: the Euclidean norm `x ↦ ‖x‖` is not
Fréchet differentiable at `0`, yet is locally Lipschitz at `0` and jointly satisfies all hypotheses
and conclusions of `radialEpideriv_eq_clarkeDirDeriv_euclidean_iff`,
`radialEpideriv_eq_dirDeriv_iff_of_isLocallyLipschitzAt`, and
`radialEpideriv_eq_rockafellarSubderiv_iff` with common derivative value `‖h‖`. -/
theorem norm_euclidean_two_regularity_witness :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖
    ¬ DifferentiableAt ℝ f 0 ∧ IsLocallyLipschitzAt f 0 ∧
      IsRadiallyEpidifferentiableAt (fun z ↦ (f z : EReal)) 0 ∧
      ∀ h : EuclideanSpace ℝ (Fin 2), HasDirDerivAt f ‖h‖ 0 h ∧
        radialEpideriv (fun z ↦ (f z : EReal)) 0 h = (‖h‖ : EReal) ∧
        rockafellarSubderiv (fun z ↦ (f z : EReal)) 0 h = (‖h‖ : EReal) ∧
        dirDeriv f 0 h = ‖h‖ ∧ clarkeDirDeriv f 0 h = (‖h‖ : EReal) := by
  intro f
  have hdir : ∀ h : EuclideanSpace ℝ (Fin 2), HasDirDerivAt f ‖h‖ 0 h := fun h ↦ by
    rw [hasDirDerivAt_iff]; refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t); dsimp [f]
    rw [zero_add, norm_smul, Real.norm_of_nonneg ht.le, norm_zero, sub_zero,
      mul_div_cancel_left₀ _ ht.ne']
  have hndiff : ¬ DifferentiableAt ℝ f 0 := by
    intro hdf; let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    have h1 := (hasDirDerivAt_of_hasFDerivAt hdf.hasFDerivAt e₀).unique (hdir e₀)
    have h2 := (hasDirDerivAt_of_hasFDerivAt hdf.hasFDerivAt (-e₀)).unique (hdir (-e₀))
    have he₀ : ‖e₀‖ = 1 := by simp [e₀, PiLp.norm_single]
    rw [map_neg, norm_neg, he₀] at h2; rw [he₀] at h1; linarith
  have hlip : IsLocallyLipschitzAt f 0 :=
    (isLocallyLipschitzWithAt_norm (0 : EuclideanSpace ℝ (Fin 2))).isLocallyLipschitzAt
  have hcl_fin : ∀ h : EuclideanSpace ℝ (Fin 2),
      clarkeDirDeriv f 0 h ≠ ⊥ ∧ clarkeDirDeriv f 0 h ≠ ⊤ := fun h ↦ by
    rw [clarkeDirDeriv_norm_zero]; exact ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩
  have hreg := (radialEpideriv_eq_clarkeDirDeriv_euclidean_iff
    (fun h ↦ ⟨‖h‖, hdir h⟩) hcl_fin).mpr fun x ↦ by simp [f, clarkeDirDeriv_norm_zero]
  refine ⟨hndiff, hlip, hreg.1, fun h ↦ ?_⟩
  have hxh := hreg.2 h; rw [sub_zero] at hxh
  have hdd : dirDeriv f 0 h = ‖h‖ := (hdir h).dirDeriv_eq
  exact ⟨hdir h, by rw [hxh.1, hxh.2.1, hdd], by rw [hxh.2.1, hdd], hdd, clarkeDirDeriv_norm_zero h⟩

end Papers.arxiv_2209_02118
