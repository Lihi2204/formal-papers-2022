module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krzysztof Burdzy, Adam J. Ostaszewski,
   "Freezing in space-time: A functional equation linked with a PDE system", arXiv:2205.03141,
   https://arxiv.org/abs/2205.03141, DOI: https://doi.org/10.1016/j.jmaa.2023.127018. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_03141.Basic

/-!
# The Freezing Functional Equation and Interval Involutions

Complete formalization of the involution analysis, maximal continuity decomposition, errata
counterexamples, sharp repaired theorems, and Zampieri rotated-graph criterion for the composite
functional equation
$$F(x + F(x)) = -F(x)$$
on subsets and intervals of $\mathbb{R}$, from Section 2 (and the piecewise-constant global witness
of Section 3) of Burdzy and Ostaszewski, *"Freezing in space-time: A functional equation linked
with a PDE system"* (`arXiv:2205.03141`).

## Main declarations

- `IsMaximalFreezingInterval`, `isMaximalFreezingInterval_def`,
  `isMaximalFreezingInterval_iff`:
  domain-relative maximal order-connected continuity intervals for solutions of
  $F(x + F(x)) = -F(x)$.
- `SolvesFreezingEqOn.image_image_freezingAssocMap`,
  `SolvesFreezingEqOn.injOn_freezingAssocMap`,
  `continuousOn_freezingAssocMap_iff`,
  `continuousOn_freezingAssocMap`,
  `SolvesFreezingEqOn.strictMonoOn_or_strictAntiOn_freezingAssocMap`,
  `ordConnected_image_freezingAssocMap`,
  `SolvesFreezingEqOn.strictMonoOn_or_strictAntiOn_image_freezingAssocMap`,
  `SolvesFreezingEqOn.continuousOn_image_freezingAssocMap`,
  `SolvesFreezingEqOn.continuousOn_image`:
  involution identity, double-image recovery $\varphi(\varphi(I)) = I$, continuity, and strict
  monotonicity or antitonicity of $\varphi(x) = x + F(x)$ on both $I$ and $J = \varphi(I)$.
- `exists_counterexample_prop_m19_1_v_disjoint_union`,
  `exists_counterexample_prop_m19_1_v_zero`,
  `SolvesFreezingEqOn.eq_zero_or_strictAntiOn_freezingAssocMap_of_inter_nonempty`,
  `SolvesFreezingEqOn.continuousOn_and_strictAntiOn_freezingAssocMap_of_inter_nonempty`,
  `IsMaximalFreezingInterval.image_freezingAssocMap_eq_of_inter_nonempty`:
  disproofs of the unguarded union-interval claim (via adjacent disjoint intervals for
  $F(x) = (-1)^{\lceil x \rceil - 1}$ and via the identically zero solution $F \equiv 0$) together
  with the sharp repaired dichotomy and strict decreasing theorem under $(I \cap \varphi(I)) \neq
  \emptyset$.
- `tendsto_add_id_atTop_zero_iff_freezingAssocMap`,
  `tendsto_add_id_atBot_zero_iff_freezingAssocMap`,
  `SolvesFreezingEqOn.existsUnique_zero_and_sign_of_inter_nonempty`:
  asymptotic equivalence $\lim_{x \to \pm\infty} (F(x) + x) = 0 \iff \lim_{x \to \pm\infty}
  \varphi(x) = 0$ and existence, uniqueness, and strict left-positive / right-negative sign
  partition around the fixed point $x_0$ on $I \cup \varphi(I)$.
- `isFreezingEqOn_freezingOfInvolution_and_continuousOn_parts`,
  `exists_counterexample_prop_m19_3`,
  `continuousOn_union_freezingOfInvolution_and_isFreezingEqOn`:
  unconditional solution and separate-piece continuity properties of $F(x) = \varphi(x) - x$,
  counterexample on $I = (0, 1]$, $J = (1, 2]$ refuting automatic union continuity, and sharp
  repaired theorem under overlap or closure separation.
- `isInvolutionOn_zampieriInvolution_of_abs_deriv_lt_one`:
  Zampieri's rotated-graph construction of continuous strictly decreasing involutions and
  freezing-equation solutions on $[-a + \psi(a), a + \psi(a)]$ from even functions $\psi$ with
  $|\psi'| < 1$ on $(-a, a)$.

## Source correspondence

- `main.tex`:
  - Proposition 2.1 (lines 171–206):
    `IsMaximalFreezingInterval`,
    `SolvesFreezingEqOn.image_image_freezingAssocMap`,
    `continuousOn_freezingAssocMap`,
    `SolvesFreezingEqOn.strictMonoOn_or_strictAntiOn_freezingAssocMap`,
    `ordConnected_image_freezingAssocMap`,
    `SolvesFreezingEqOn.strictMonoOn_or_strictAntiOn_image_freezingAssocMap`,
    `SolvesFreezingEqOn.continuousOn_image_freezingAssocMap`,
    `SolvesFreezingEqOn.continuousOn_image`,
    `exists_counterexample_prop_m19_1_v_disjoint_union`,
    `exists_counterexample_prop_m19_1_v_zero`,
    `SolvesFreezingEqOn.eq_zero_or_strictAntiOn_freezingAssocMap_of_inter_nonempty`,
    `SolvesFreezingEqOn.continuousOn_and_strictAntiOn_freezingAssocMap_of_inter_nonempty`,
    `IsMaximalFreezingInterval.image_freezingAssocMap_eq_of_inter_nonempty`.
  - Remark 2.2 (lines 208–215):
    `tendsto_add_id_atTop_zero_iff_freezingAssocMap`,
    `tendsto_add_id_atBot_zero_iff_freezingAssocMap`,
    `SolvesFreezingEqOn.existsUnique_zero_and_sign_of_inter_nonempty`.
  - Corollary 2.3 and Remark 2.4 (lines 217–223): formalized in `InvolutionDecomposition.lean`.
  - Proposition 2.5 (lines 225–239):
    `isFreezingEqOn_freezingOfInvolution_and_continuousOn_parts`,
    `exists_counterexample_prop_m19_3`,
    `continuousOn_union_freezingOfInvolution_and_isFreezingEqOn`.
  - Lemma 2.7, Eq. (2.1) (lines 266–291):
    `isInvolutionOn_zampieriInvolution_of_abs_deriv_lt_one`.
  - Example 3.5 (lines 340–347):
    piecewise-constant global witness $F(x) = (-1)^{\lceil x \rceil - 1}$ used in
    `exists_counterexample_prop_m19_1_v_disjoint_union`.

## Formalization Notes

1. **Proposition 2.1 part (v) (`main.tex`, line 185)**:
   Assuming only that $I \cup J$ is an interval does not force $\varphi$ to be continuous on
   $I \cup J$ or strictly decreasing on $J$:
   - Disjoint adjacent intervals $I = (0, 1]$ and $J = (1, 2]$ for
     $F(x) = (-1)^{\lceil x \rceil - 1}$ satisfy global maximality on $\mathbb{R}$ and have
     $I \cup J = (0, 2]$ an interval, yet $\varphi$ jumps at $1$ and is strictly increasing on $J$
     (`exists_counterexample_prop_m19_1_v_disjoint_union`).
   - Even when $(I \cap J) \neq \emptyset$, the identically zero solution $F \equiv 0$ on
     $I = \mathbb{R}$ has $\varphi = \mathrm{id}$, which is strictly increasing rather than
     strictly decreasing (`exists_counterexample_prop_m19_1_v_zero`).
   Replacing "$I \cup J$ is an interval" by $(I \cap J) \neq \emptyset$ yields continuity of
   $\varphi$ on $I \cup J$ and the sharp dichotomy $F \equiv 0$ on $I \cup J$ or `StrictAntiOn φ
   (I ∪ J)`; adding $\exists x \in I, F(x) \neq 0$ forces $\varphi$ to be strictly decreasing on
   $I \cup J$ and on $J$.
2. **Remark 2.2 part (ii) (`main.tex`, line 214)**:
   Inherits the erratum of Proposition 2.1 part (v) when claiming that if $I \cup J$ is an interval
   then $\varphi$ is continuous and strictly decreasing on $I \cup J$ with a unique fixed point
   $x_0$ and strict sign partition (refuted by
   `exists_counterexample_prop_m19_1_v_disjoint_union` and
   `exists_counterexample_prop_m19_1_v_zero`); repaired under $(I \cap \varphi(I)) \neq
   \emptyset$ and $\exists x \in I, F(x) \neq 0$ in
   `SolvesFreezingEqOn.existsUnique_zero_and_sign_of_inter_nonempty`.
3. **Proposition 2.5 (`main.tex`, lines 225–232)**:
   Continuity of $\varphi$ on $I$ and on $J$ does not imply continuity of $\varphi$ (or $F$) on
   $I \cup J$ when $I$ and $J$ are disjoint adjacent half-open intervals, as shown by
   $I = (0, 1]$, $J = (1, 2]$, and $\varphi(x) = x + 1$ on $I$, $\varphi(x) = x - 1$ on $J$
   (`exists_counterexample_prop_m19_3`). Adding the sharp pasting condition
   $(I \cap J) \neq \emptyset \lor (\mathrm{Disjoint}(\overline{I}, J) \land
   \mathrm{Disjoint}(I, \overline{J}))$ restores continuity of $F$ on $I \cup J$.
-/

public section

namespace Papers.arxiv_2205_03141

open Real

section MaximalInterval

/-- A subset $I \subseteq \mathbb{R}$ is a maximal freezing continuity interval for
$F \colon \mathbb{R} \to \mathbb{R}$ inside $A \subseteq \mathbb{R}$ if $I \subseteq A$, $I$ is
order-connected, $F$ is continuous on $I$ and solves $F(x + F(x)) = -F(x)$ pointwise on $I$, and
no strictly larger order-connected subset $I' \subseteq A$ carries a continuous solution extending
$I$. Taking $A = \mathrm{Set.univ}$ expresses global maximality in $\mathbb{R}$. -/
@[expose, nolint defsWithUnderscore]
def IsMaximalFreezingInterval (F : ℝ → ℝ) (A I : Set ℝ) : Prop :=
  I ⊆ A ∧ I.OrdConnected ∧ ContinuousOn F I ∧ SolvesFreezingEqOn F I ∧
    ∀ I' : Set ℝ, I' ⊆ A → I'.OrdConnected → ContinuousOn F I' →
      SolvesFreezingEqOn F I' → I ⊆ I' → I' = I

/-- Definitional unfolding of `IsMaximalFreezingInterval`. -/
theorem isMaximalFreezingInterval_def (F : ℝ → ℝ) (A I : Set ℝ) :
    IsMaximalFreezingInterval F A I =
      (I ⊆ A ∧ I.OrdConnected ∧ ContinuousOn F I ∧ SolvesFreezingEqOn F I ∧
        ∀ I' : Set ℝ, I' ⊆ A → I'.OrdConnected → ContinuousOn F I' →
          SolvesFreezingEqOn F I' → I ⊆ I' → I' = I) :=
  rfl

/-- Logical characterization of `IsMaximalFreezingInterval`. -/
@[simp, grind =]
theorem isMaximalFreezingInterval_iff {F : ℝ → ℝ} {A I : Set ℝ} :
    IsMaximalFreezingInterval F A I ↔
      I ⊆ A ∧ I.OrdConnected ∧ ContinuousOn F I ∧ SolvesFreezingEqOn F I ∧
        ∀ I' : Set ℝ, I' ⊆ A → I'.OrdConnected → ContinuousOn F I' →
          SolvesFreezingEqOn F I' → I ⊆ I' → I' = I :=
  Iff.rfl

/-- Inclusion $I \subseteq A$ from `IsMaximalFreezingInterval`. -/
theorem IsMaximalFreezingInterval.subset {F : ℝ → ℝ} {A I : Set ℝ}
    (h : IsMaximalFreezingInterval F A I) : I ⊆ A :=
  h.1

/-- Order-connectedness of $I$ from `IsMaximalFreezingInterval`. -/
theorem IsMaximalFreezingInterval.ordConnected {F : ℝ → ℝ} {A I : Set ℝ}
    (h : IsMaximalFreezingInterval F A I) : I.OrdConnected :=
  h.2.1

/-- Continuity of $F$ on $I$ from `IsMaximalFreezingInterval`. -/
theorem IsMaximalFreezingInterval.continuousOn {F : ℝ → ℝ} {A I : Set ℝ}
    (h : IsMaximalFreezingInterval F A I) : ContinuousOn F I :=
  h.2.2.1

/-- Pointwise satisfaction of $F(x + F(x)) = -F(x)$ on $I$ from
`IsMaximalFreezingInterval`. -/
theorem IsMaximalFreezingInterval.solvesFreezingEqOn {F : ℝ → ℝ} {A I : Set ℝ}
    (h : IsMaximalFreezingInterval F A I) : SolvesFreezingEqOn F I :=
  h.2.2.2.1

/-- Maximality of $I$ among order-connected subsets $I' \subseteq A$ on which $F$ is continuous and
solves $F(x + F(x)) = -F(x)$. -/
theorem IsMaximalFreezingInterval.eq_of_subset {F : ℝ → ℝ} {A I I' : Set ℝ}
    (h : IsMaximalFreezingInterval F A I) (hI'A : I' ⊆ A) (hI'Ord : I'.OrdConnected)
    (hI'Cont : ContinuousOn F I') (hI'Sol : SolvesFreezingEqOn F I') (hSub : I ⊆ I') :
    I' = I :=
  h.2.2.2.2 I' hI'A hI'Ord hI'Cont hI'Sol hSub

end MaximalInterval

section Proposition21Parts

/-- Any strictly increasing map `g : ℝ → ℝ` on `J : Set ℝ` whose image `g '' J` is order-connected
is continuous on `J`. -/
private theorem continuousOn_of_strictMonoOn_ordConnected_image {g : ℝ → ℝ} {J : Set ℝ}
    (hmono : StrictMonoOn g J) (himg : (g '' J).OrdConnected) :
    ContinuousOn g J := by
  intro z₀ hz₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hδ₁ : ∃ δ₁ > 0, ∀ z ∈ J, z₀ - δ₁ < z → g z₀ - ε < g z := by
    by_cases hlow : ∀ z ∈ J, g z₀ - ε < g z
    · exact ⟨1, zero_lt_one, fun z hz _ ↦ hlow z hz⟩
    · push Not at hlow
      obtain ⟨z₁, hz₁, hgz₁⟩ := hlow
      have hy_mem : g z₀ - ε / 2 ∈ g '' J :=
        himg.out ⟨z₁, hz₁, rfl⟩ ⟨z₀, hz₀, rfl⟩ ⟨by linarith, by linarith⟩
      obtain ⟨w₁, hw₁, hgw₁⟩ := hy_mem
      have hw₁_lt : w₁ < z₀ := by
        by_contra hle
        have hgle : g z₀ ≤ g w₁ := hmono.monotoneOn hz₀ hw₁ (le_of_not_gt hle)
        linarith
      refine ⟨z₀ - w₁, sub_pos.mpr hw₁_lt, fun z hz hzlt ↦ ?_⟩
      have hw₁z : w₁ < z := by linarith
      have hgw₁z : g w₁ < g z := hmono hw₁ hz hw₁z
      linarith
  have hδ₂ : ∃ δ₂ > 0, ∀ z ∈ J, z < z₀ + δ₂ → g z < g z₀ + ε := by
    by_cases hhigh : ∀ z ∈ J, g z < g z₀ + ε
    · exact ⟨1, zero_lt_one, fun z hz _ ↦ hhigh z hz⟩
    · push Not at hhigh
      obtain ⟨z₂, hz₂, hgz₂⟩ := hhigh
      have hy_mem : g z₀ + ε / 2 ∈ g '' J :=
        himg.out ⟨z₀, hz₀, rfl⟩ ⟨z₂, hz₂, rfl⟩ ⟨by linarith, by linarith⟩
      obtain ⟨w₂, hw₂, hgw₂⟩ := hy_mem
      have hz₀_lt : z₀ < w₂ := by
        by_contra hle
        have hgle : g w₂ ≤ g z₀ := hmono.monotoneOn hw₂ hz₀ (le_of_not_gt hle)
        linarith
      refine ⟨w₂ - z₀, sub_pos.mpr hz₀_lt, fun z hz hzlt ↦ ?_⟩
      have hzw₂ : z < w₂ := by linarith
      have hgzw₂ : g z < g w₂ := hmono hz hw₂ hzw₂
      linarith
  obtain ⟨δ₁, hδ₁_pos, hδ₁_spec⟩ := hδ₁
  obtain ⟨δ₂, hδ₂_pos, hδ₂_spec⟩ := hδ₂
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun z hz hdist ↦ ?_⟩
  rw [Real.dist_eq, abs_lt] at hdist ⊢
  have h₁ : z₀ - δ₁ < z := by linarith [hdist.1, min_le_left δ₁ δ₂]
  have h₂ : z < z₀ + δ₂ := by linarith [hdist.2, min_le_right δ₁ δ₂]
  exact ⟨by linarith [hδ₁_spec z hz h₁], by linarith [hδ₂_spec z hz h₂]⟩

/-- Any strictly monotone or strictly antitone map `g : ℝ → ℝ` on `J : Set ℝ` whose image `g '' J`
is order-connected is continuous on `J`. -/
private theorem continuousOn_of_strictMonoOn_or_strictAntiOn_ordConnected_image
    {g : ℝ → ℝ} {J : Set ℝ}
    (hmono : StrictMonoOn g J ∨ StrictAntiOn g J) (himg : (g '' J).OrdConnected) :
    ContinuousOn g J := by
  rcases hmono with hm | ha
  · exact continuousOn_of_strictMonoOn_ordConnected_image hm himg
  · have hneg_mono : StrictMonoOn (fun z ↦ -g z) J :=
      fun x hx y hy hxy ↦ neg_lt_neg (ha hx hy hxy)
    have hneg_img : ((fun z ↦ -g z) '' J).OrdConnected := by
      have heq : (fun z ↦ -g z) '' J = Neg.neg '' (g '' J) := (Set.image_image Neg.neg g J).symm
      rw [heq]
      exact ordConnected_image_of_continuousOn himg continuous_neg.continuousOn
    have hcont_neg : ContinuousOn (fun z ↦ -g z) J :=
      continuousOn_of_strictMonoOn_ordConnected_image hneg_mono hneg_img
    exact hcont_neg.neg.congr fun z _ ↦ (neg_neg (g z)).symm

/-- Transfer of strict monotonicity or strict antitonicity from `I` to `J` along a map `φ` sending
`J` into `I` with `φ (φ z) = z` for all `z ∈ J`. -/
private theorem strictMonoOn_or_strictAntiOn_of_mapsTo_leftInv {φ : ℝ → ℝ} {I J : Set ℝ}
    (hJI : Set.MapsTo φ J I) (hinvJ : ∀ z ∈ J, φ (φ z) = z)
    (hMono : StrictMonoOn φ I ∨ StrictAntiOn φ I) :
    StrictMonoOn φ J ∨ StrictAntiOn φ J := by
  rcases hMono with hm | ha
  · refine Or.inl fun z₁ hz₁ z₂ hz₂ hz ↦ ?_
    by_contra hnot
    have hle : z₂ ≤ z₁ := by
      simpa only [hinvJ z₁ hz₁, hinvJ z₂ hz₂] using
        hm.monotoneOn (hJI hz₂) (hJI hz₁) (le_of_not_gt hnot)
    exact not_le_of_gt hz hle
  · refine Or.inr fun z₁ hz₁ z₂ hz₂ hz ↦ ?_
    by_contra hnot
    have hle : z₂ ≤ z₁ := by
      simpa only [hinvJ z₁ hz₁, hinvJ z₂ hz₂] using
        ha.antitoneOn (hJI hz₁) (hJI hz₂) (le_of_not_gt hnot)
    exact not_le_of_gt hz hle

/-- If $F$ solves $F(x + F(x)) = -F(x)$ pointwise on $I$, then applying the associated map
$\varphi(x) = x + F(x)$ to $J = \varphi(I)$ recovers $I$, i.e., $\varphi(\varphi(I)) = I$. -/
theorem SolvesFreezingEqOn.image_image_freezingAssocMap {F : ℝ → ℝ} {I : Set ℝ}
    (hSol : SolvesFreezingEqOn F I) :
    freezingAssocMap F '' (freezingAssocMap F '' I) = I := by
  ext y
  simp only [Set.mem_image]
  refine ⟨?_, fun hy ↦ ⟨freezingAssocMap F y, ⟨y, hy, rfl⟩, hSol.freezingAssocMap_apply_apply hy⟩⟩
  rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩
  rw [hSol.freezingAssocMap_apply_apply hx]
  exact hx

/-- If $F$ solves $F(x + F(x)) = -F(x)$ pointwise on $I$, then $\varphi(x) = x + F(x)$ is injective
on $I$. -/
theorem SolvesFreezingEqOn.injOn_freezingAssocMap {F : ℝ → ℝ} {I : Set ℝ}
    (hSol : SolvesFreezingEqOn F I) :
    Set.InjOn (freezingAssocMap F) I := by
  intro x hx y hy hxy
  rw [← hSol.freezingAssocMap_apply_apply hx, hxy, hSol.freezingAssocMap_apply_apply hy]

/-- Equivalence between continuity of $\varphi(x) = x + F(x)$ on $S$ and continuity of $F$ on
$S$. -/
theorem continuousOn_freezingAssocMap_iff {F : ℝ → ℝ} {S : Set ℝ} :
    ContinuousOn (freezingAssocMap F) S ↔ ContinuousOn F S := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hsub : ContinuousOn (fun x ↦ freezingAssocMap F x - x) S := h.sub continuousOn_id
    exact hsub.congr fun x _ ↦ by simp
  · rw [freezingAssocMap_def]
    exact continuousOn_id.add h

/-- If $F$ is continuous on $I$, then $\varphi(x) = x + F(x)$ is continuous on $I$. -/
theorem continuousOn_freezingAssocMap {F : ℝ → ℝ} {I : Set ℝ} (hCont : ContinuousOn F I) :
    ContinuousOn (freezingAssocMap F) I :=
  continuousOn_freezingAssocMap_iff.mpr hCont

/-- If $I$ is order-connected and $F$ is continuous on $I$ and solves $F(x + F(x)) = -F(x)$ on $I$,
then $\varphi(x) = x + F(x)$ is either strictly increasing on $I$ or strictly decreasing on $I$. -/
theorem SolvesFreezingEqOn.strictMonoOn_or_strictAntiOn_freezingAssocMap {F : ℝ → ℝ} {I : Set ℝ}
    (hI : I.OrdConnected) (hCont : ContinuousOn F I) (hSol : SolvesFreezingEqOn F I) :
    StrictMonoOn (freezingAssocMap F) I ∨ StrictAntiOn (freezingAssocMap F) I :=
  strictMonoOn_or_strictAntiOn_of_continuousOn_injOn hI (continuousOn_freezingAssocMap hCont)
    hSol.injOn_freezingAssocMap

/-- If $I$ is order-connected and $F$ is continuous on $I$, then the image
$J = \varphi(I)$ under $\varphi(x) = x + F(x)$ is order-connected. -/
theorem ordConnected_image_freezingAssocMap {F : ℝ → ℝ} {I : Set ℝ}
    (hI : I.OrdConnected) (hCont : ContinuousOn F I) :
    (freezingAssocMap F '' I).OrdConnected :=
  ordConnected_image_of_continuousOn hI (continuousOn_freezingAssocMap hCont)

/-- If $I$ is order-connected and $F$ is continuous on $I$ and solves $F(x + F(x)) = -F(x)$ on $I$,
then $\varphi(x) = x + F(x)$ is either strictly increasing or strictly decreasing on
$J = \varphi(I)$. -/
theorem SolvesFreezingEqOn.strictMonoOn_or_strictAntiOn_image_freezingAssocMap
    {F : ℝ → ℝ} {I : Set ℝ}
    (hI : I.OrdConnected) (hCont : ContinuousOn F I) (hSol : SolvesFreezingEqOn F I) :
    StrictMonoOn (freezingAssocMap F) (freezingAssocMap F '' I) ∨
      StrictAntiOn (freezingAssocMap F) (freezingAssocMap F '' I) := by
  have hJI : Set.MapsTo (freezingAssocMap F) (freezingAssocMap F '' I) I := by
    rintro z ⟨x, hx, rfl⟩
    rw [hSol.freezingAssocMap_apply_apply hx]
    exact hx
  have hinvJ : ∀ z ∈ freezingAssocMap F '' I,
      freezingAssocMap F (freezingAssocMap F z) = z := by
    intro z hz
    exact hSol.image_freezingAssocMap.freezingAssocMap_apply_apply hz
  exact strictMonoOn_or_strictAntiOn_of_mapsTo_leftInv hJI hinvJ
    (hSol.strictMonoOn_or_strictAntiOn_freezingAssocMap hI hCont)

/-- If $I$ is order-connected and $F$ is continuous on $I$ and solves $F(x + F(x)) = -F(x)$ on $I$,
then $\varphi(x) = x + F(x)$ is continuous on $J = \varphi(I)$. -/
theorem SolvesFreezingEqOn.continuousOn_image_freezingAssocMap {F : ℝ → ℝ} {I : Set ℝ}
    (hI : I.OrdConnected) (hCont : ContinuousOn F I) (hSol : SolvesFreezingEqOn F I) :
    ContinuousOn (freezingAssocMap F) (freezingAssocMap F '' I) := by
  have himg : (freezingAssocMap F '' (freezingAssocMap F '' I)).OrdConnected := by
    rw [hSol.image_image_freezingAssocMap]
    exact hI
  exact continuousOn_of_strictMonoOn_or_strictAntiOn_ordConnected_image
    (hSol.strictMonoOn_or_strictAntiOn_image_freezingAssocMap hI hCont) himg

/-- If $I$ is order-connected and $F$ is continuous on $I$ and solves $F(x + F(x)) = -F(x)$ on $I$,
then $F$ is automatically continuous on $J = \varphi(I)$. -/
theorem SolvesFreezingEqOn.continuousOn_image {F : ℝ → ℝ} {I : Set ℝ}
    (hI : I.OrdConnected) (hCont : ContinuousOn F I) (hSol : SolvesFreezingEqOn F I) :
    ContinuousOn F (freezingAssocMap F '' I) :=
  continuousOn_freezingAssocMap_iff.mp (hSol.continuousOn_image_freezingAssocMap hI hCont)

end Proposition21Parts

section Proposition21PartV

/-- Piecewise-constant global solution $F(x) = (-1)^{\lceil x \rceil - 1}$ taking alternating
values $\pm 1$ on half-open unit intervals $(k, k + 1]$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def piecewiseSignCeil (x : ℝ) : ℝ :=
  (-1 : ℝ) ^ (⌈x⌉ - 1)

/-- The alternating ceiling step function `piecewiseSignCeil` solves $F(x + F(x)) = -F(x)$ for
every $x \in \mathbb{R}$. -/
theorem isFreezingEq_piecewiseSignCeil : IsFreezingEq piecewiseSignCeil := by
  rw [isFreezingEq_iff]
  intro x
  dsimp only [piecewiseSignCeil]
  rcases Int.even_or_odd (⌈x⌉ - 1) with ⟨r, hr⟩ | ⟨r, hr⟩
  · have hpow : (-1 : ℝ) ^ (⌈x⌉ - 1) = 1 := by
      rw [hr, ← two_mul, zpow_mul]
      norm_num
    have hceil : ⌈x + 1⌉ - 1 = (⌈x⌉ - 1) + 1 := by
      rw [Int.ceil_add_one]
      ring
    rw [hpow, hceil, zpow_add₀ (by norm_num), hpow]
    norm_num
  · have hpow : (-1 : ℝ) ^ (⌈x⌉ - 1) = -1 := by
      rw [hr, zpow_add₀ (by norm_num), zpow_mul]
      norm_num
    have hceil : ⌈x + (-1 : ℝ)⌉ - 1 = (⌈x⌉ - 1) - 1 := by
      have hsub : x + (-1 : ℝ) = x - 1 := by ring
      rw [hsub, Int.ceil_sub_one]
    rw [hpow, hceil, zpow_sub₀ (by norm_num), hpow]
    norm_num

/-- Evaluation of `piecewiseSignCeil` on the unit half-open interval `(m, m + 1]`. -/
theorem piecewiseSignCeil_eq_of_mem_Ioc {m : ℤ} {x : ℝ}
    (hx : x ∈ Set.Ioc (m : ℝ) (m + 1)) :
    piecewiseSignCeil x = (-1 : ℝ) ^ m := by
  have hceil : ⌈x⌉ = m + 1 :=
    Int.ceil_eq_iff.mpr ⟨by push_cast; linarith [hx.1], by push_cast; linarith [hx.2]⟩
  rw [show piecewiseSignCeil x = (-1 : ℝ) ^ (⌈x⌉ - 1) from rfl, hceil]; simp

private theorem piecewiseSignCeil_eq_one_of_mem_Ioc {x : ℝ} (hx : x ∈ Set.Ioc (0 : ℝ) 1) :
    piecewiseSignCeil x = 1 := by
  simpa using piecewiseSignCeil_eq_of_mem_Ioc (m := 0) (by simpa using hx)

private theorem piecewiseSignCeil_eq_neg_one_of_mem_Ioc {x : ℝ} (hx : x ∈ Set.Ioc (1 : ℝ) 2) :
    piecewiseSignCeil x = -1 := by
  simpa using piecewiseSignCeil_eq_of_mem_Ioc (m := 1) (by norm_num; exact hx)

/-- No order-connected continuity interval for `piecewiseSignCeil` can cross an integer `n`. -/
theorem not_le_int_and_gt_int_of_continuousOn_piecewiseSignCeil {I : Set ℝ} {n : ℤ}
    (hOrd : I.OrdConnected) (hCont : ContinuousOn piecewiseSignCeil I)
    {u v : ℝ} (hu : u ∈ I) (hv : v ∈ I) (hun : u ≤ n) (hvn : (n : ℝ) < v) : False := by
  have hnI : (n : ℝ) ∈ I := hOrd.out hu hv ⟨hun, hvn.le⟩
  let b : ℝ := min v ((n : ℝ) + 1)
  have hb_gt : (n : ℝ) < b := lt_min hvn (by linarith)
  have hcw : ContinuousWithinAt piecewiseSignCeil (Set.Ioo (n : ℝ) b) n :=
    (hCont n hnI).mono fun t ht ↦ hOrd.out hnI hv ⟨ht.1.le, ht.2.le.trans (min_le_left _ _)⟩
  have hFn : piecewiseSignCeil n = (-1 : ℝ) ^ (n - 1) := by simp [piecewiseSignCeil]
  have htend1 : Filter.Tendsto piecewiseSignCeil (nhdsWithin (n : ℝ) (Set.Ioo (n : ℝ) b))
      (nhds ((-1 : ℝ) ^ (n - 1))) := by simpa only [hFn] using hcw.tendsto
  have htend2 : Filter.Tendsto piecewiseSignCeil (nhdsWithin (n : ℝ) (Set.Ioo (n : ℝ) b))
      (nhds ((-1 : ℝ) ^ n)) :=
    tendsto_const_nhds.congr' <| by
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (piecewiseSignCeil_eq_of_mem_Ioc ⟨ht.1, ht.2.le.trans (min_le_right _ _)⟩).symm
  have hne : (nhdsWithin (n : ℝ) (Set.Ioo (n : ℝ) b)).NeBot := left_nhdsWithin_Ioo_neBot hb_gt
  have heq : (-1 : ℝ) ^ (n - 1) = (-1 : ℝ) ^ n := tendsto_nhds_unique htend1 htend2
  have hsub : (-1 : ℝ) ^ (n - 1) = -((-1 : ℝ) ^ n) := by
    rw [zpow_sub₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_one]; ring
  exact zpow_ne_zero n (by norm_num : (-1 : ℝ) ≠ 0) (by linarith)

/-- Disproof of the unguarded union-interval claim via adjacent disjoint intervals: for
$F(x) = (-1)^{\lceil x \rceil - 1}$ and $I = (0, 1]$, $I$ is globally maximal on $\mathbb{R}$,
nonempty, and zero-free, and $I \cup \varphi(I) = (0, 2]$ is order-connected, yet $\varphi$ is
neither continuous on $I \cup \varphi(I)$ nor strictly decreasing on $\varphi(I) = (1, 2]$. -/
theorem exists_counterexample_prop_m19_1_v_disjoint_union :
    ∃ (F : ℝ → ℝ) (I : Set ℝ),
      IsMaximalFreezingInterval F Set.univ I ∧
        I.Nonempty ∧
        (∀ x ∈ I, F x ≠ 0) ∧
        (I ∪ freezingAssocMap F '' I).OrdConnected ∧
        ¬ ContinuousOn (freezingAssocMap F) (I ∪ freezingAssocMap F '' I) ∧
        ¬ StrictAntiOn (freezingAssocMap F) (freezingAssocMap F '' I) := by
  let I : Set ℝ := Set.Ioc 0 1
  have hContI : ContinuousOn piecewiseSignCeil I :=
    (continuousOn_const (c := (1 : ℝ))).congr fun x hx ↦ piecewiseSignCeil_eq_one_of_mem_Ioc hx
  have hSolI : SolvesFreezingEqOn piecewiseSignCeil I :=
    isFreezingEq_piecewiseSignCeil.solvesFreezingEqOn I
  have hImg : freezingAssocMap piecewiseSignCeil '' I = Set.Ioc 1 2 := by
    ext z; simp only [Set.mem_image, Set.mem_Ioc, freezingAssocMap_apply, I]
    refine ⟨?_, fun hz ↦ ⟨z - 1, ⟨by linarith [hz.1], by linarith [hz.2]⟩, ?_⟩⟩
    · rintro ⟨x, hx, rfl⟩
      rw [piecewiseSignCeil_eq_one_of_mem_Ioc hx]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    · rw [piecewiseSignCeil_eq_one_of_mem_Ioc ⟨by linarith [hz.1], by linarith [hz.2]⟩]; ring
  have hUnion : I ∪ freezingAssocMap piecewiseSignCeil '' I = Set.Ioc 0 2 :=
    hImg ▸ Set.Ioc_union_Ioc_eq_Ioc (by norm_num) (by norm_num)
  refine ⟨piecewiseSignCeil, I, ?_, ⟨1, by simp [I]⟩, ?_, ?_, ?_, ?_⟩
  · refine ⟨Set.subset_univ I, Set.ordConnected_Ioc, hContI, hSolI,
      fun I' _ hI'Ord hI'Cont _ hSub ↦ Set.Subset.antisymm (fun y hy ↦ ?_) hSub⟩
    have h1I' : (1 : ℝ) ∈ I' := hSub ⟨zero_lt_one, le_rfl⟩
    exact ⟨lt_of_not_ge fun hle ↦ not_le_int_and_gt_int_of_continuousOn_piecewiseSignCeil
        (n := 0) hI'Ord hI'Cont hy h1I' (by simpa using hle) (by norm_num),
      le_of_not_gt fun hgt ↦ not_le_int_and_gt_int_of_continuousOn_piecewiseSignCeil
        (n := 1) hI'Ord hI'Cont h1I' hy (by norm_num) (by simpa using hgt)⟩
  · intro x hx; rw [piecewiseSignCeil_eq_one_of_mem_Ioc hx]; exact one_ne_zero
  · rw [hUnion]
    exact Set.ordConnected_Ioc
  · rw [hUnion]
    intro hcont
    have hcw : ContinuousWithinAt (freezingAssocMap piecewiseSignCeil) (Set.Ioo 1 2) 1 :=
      (hcont 1 ⟨by norm_num, by norm_num⟩).mono fun t ht ↦ ⟨by linarith [ht.1], ht.2.le⟩
    have hφ1 : freezingAssocMap piecewiseSignCeil 1 = 2 := by
      rw [freezingAssocMap_apply, piecewiseSignCeil_eq_one_of_mem_Ioc ⟨zero_lt_one, le_rfl⟩]
      norm_num
    have htend2 : Filter.Tendsto (freezingAssocMap piecewiseSignCeil)
        (nhdsWithin 1 (Set.Ioo 1 2)) (nhds 2) := by
      simpa only [hφ1] using hcw.tendsto
    have htend0 : Filter.Tendsto (freezingAssocMap piecewiseSignCeil)
        (nhdsWithin 1 (Set.Ioo 1 2)) (nhds 0) := by
      have hid_sub : Filter.Tendsto (fun t : ℝ ↦ t + (-1 : ℝ))
          (nhdsWithin 1 (Set.Ioo 1 2)) (nhds 0) := by
        have h0 : (1 : ℝ) + (-1 : ℝ) = 0 := by norm_num
        rw [← h0]
        exact ((continuous_id.add continuous_const).continuousAt).tendsto.mono_left
          nhdsWithin_le_nhds
      refine hid_sub.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [freezingAssocMap_apply, piecewiseSignCeil_eq_neg_one_of_mem_Ioc ⟨ht.1, ht.2.le⟩]
    have hne : (nhdsWithin (1 : ℝ) (Set.Ioo 1 2)).NeBot :=
      left_nhdsWithin_Ioo_neBot (by norm_num)
    have h20 : (2 : ℝ) = 0 := tendsto_nhds_unique htend2 htend0
    norm_num at h20
  · rw [hImg]
    intro hanti
    have ha1 : (3 / 2 : ℝ) ∈ Set.Ioc (1 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
    have ha2 : (2 : ℝ) ∈ Set.Ioc (1 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
    have hlt := hanti ha1 ha2 (by norm_num)
    rw [freezingAssocMap_apply, freezingAssocMap_apply,
      piecewiseSignCeil_eq_neg_one_of_mem_Ioc ha1,
      piecewiseSignCeil_eq_neg_one_of_mem_Ioc ha2] at hlt
    norm_num at hlt

/-- Disproof of strict decreasing on $J = \varphi(I)$ for the identically zero solution: with
$F \equiv 0$ and $I = \mathbb{R}$, $I$ is globally maximal on $\mathbb{R}$, $I \cap \varphi(I)$ is
nonempty, and $\varphi = \mathrm{id}$ is continuous on $I \cup \varphi(I)$, yet $\varphi$ is not
strictly decreasing on $\varphi(I)$. -/
theorem exists_counterexample_prop_m19_1_v_zero :
    ∃ (F : ℝ → ℝ) (I : Set ℝ),
      IsMaximalFreezingInterval F Set.univ I ∧
        I.Nonempty ∧
        (I ∩ freezingAssocMap F '' I).Nonempty ∧
        (I ∪ freezingAssocMap F '' I).OrdConnected ∧
        ContinuousOn (freezingAssocMap F) (I ∪ freezingAssocMap F '' I) ∧
        ¬ StrictAntiOn (freezingAssocMap F) (freezingAssocMap F '' I) := by
  have hφ0 : freezingAssocMap (0 : ℝ → ℝ) = id := by
    ext x
    simp
  have himg : freezingAssocMap (0 : ℝ → ℝ) '' Set.univ = Set.univ := by
    rw [hφ0, Set.image_id]
  refine ⟨0, Set.univ, ?_, Set.univ_nonempty, ?_, ?_, ?_, ?_⟩
  · refine ⟨Set.Subset.rfl, Set.ordConnected_univ, continuousOn_const,
      isFreezingEq_zero.solvesFreezingEqOn Set.univ,
      fun I' _ _ _ _ hSub ↦ Set.eq_univ_of_univ_subset hSub⟩
  · rw [himg, Set.univ_inter]
    exact Set.univ_nonempty
  · rw [himg, Set.union_self]
    exact Set.ordConnected_univ
  · rw [hφ0]
    exact continuousOn_id
  · rw [hφ0, Set.image_id]
    intro hanti
    have hlt := hanti (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ)) zero_lt_one
    norm_num at hlt

/-- Sharp overlapping-interval dichotomy for $F(x + F(x)) = -F(x)$: if $I$ is order-connected, $F$
is continuous on $I$ and solves $F(x + F(x)) = -F(x)$ on $I$, and $I \cap \varphi(I)$ is nonempty,
then $I \cup \varphi(I)$ is order-connected, $\varphi$ is continuous on $I \cup \varphi(I)$, and
either $F$ vanishes identically on $I \cup \varphi(I)$ or $\varphi$ is strictly decreasing on
$I \cup \varphi(I)$. -/
theorem SolvesFreezingEqOn.eq_zero_or_strictAntiOn_freezingAssocMap_of_inter_nonempty
    {F : ℝ → ℝ} {I : Set ℝ}
    (hI : I.OrdConnected) (hCont : ContinuousOn F I) (hSol : SolvesFreezingEqOn F I)
    (hInter : (I ∩ freezingAssocMap F '' I).Nonempty) :
    (I ∪ freezingAssocMap F '' I).OrdConnected ∧
      ContinuousOn (freezingAssocMap F) (I ∪ freezingAssocMap F '' I) ∧
      ((∀ x ∈ I ∪ freezingAssocMap F '' I, F x = 0) ∨
        StrictAntiOn (freezingAssocMap F) (I ∪ freezingAssocMap F '' I)) := by
  have hJOrd : (freezingAssocMap F '' I).OrdConnected :=
    ordConnected_image_freezingAssocMap hI hCont
  have hUnionOrd : (I ∪ freezingAssocMap F '' I).OrdConnected :=
    ordConnected_union_of_inter_nonempty hI hJOrd hInter
  have hUnionCont : ContinuousOn (freezingAssocMap F) (I ∪ freezingAssocMap F '' I) :=
    continuousOn_union_of_ordConnected_inter_nonempty hI hJOrd hInter
      (continuousOn_freezingAssocMap hCont)
      (hSol.continuousOn_image_freezingAssocMap hI hCont)
  refine ⟨hUnionOrd, hUnionCont, ?_⟩
  rcases hSol.isInvolutionOn_union_image.eq_id_or_strictAntiOn hUnionOrd hUnionCont with hid | hanti
  · refine Or.inl fun x hx ↦ ?_
    have hxx := hid x hx
    rw [freezingAssocMap_apply] at hxx
    linarith
  · exact Or.inr hanti

/-- Sharp overlapping-interval antitonicity theorem: if $I$ is order-connected, $F$ is continuous on
$I$ and solves $F(x + F(x)) = -F(x)$ on $I$, $I \cap \varphi(I)$ is nonempty, and $F$ is not
identically zero on $I$, then $\varphi(x) = x + F(x)$ is continuous and strictly decreasing on both
$I \cup \varphi(I)$ and $\varphi(I)$. -/
theorem SolvesFreezingEqOn.continuousOn_and_strictAntiOn_freezingAssocMap_of_inter_nonempty
    {F : ℝ → ℝ} {I : Set ℝ}
    (hI : I.OrdConnected) (hCont : ContinuousOn F I) (hSol : SolvesFreezingEqOn F I)
    (hInter : (I ∩ freezingAssocMap F '' I).Nonempty) (hF_ne : ∃ x ∈ I, F x ≠ 0) :
    ContinuousOn (freezingAssocMap F) (I ∪ freezingAssocMap F '' I) ∧
      StrictAntiOn (freezingAssocMap F) (I ∪ freezingAssocMap F '' I) ∧
      ContinuousOn (freezingAssocMap F) (freezingAssocMap F '' I) ∧
      StrictAntiOn (freezingAssocMap F) (freezingAssocMap F '' I) := by
  obtain ⟨_, hContU, hZero | hAntiU⟩ :=
    hSol.eq_zero_or_strictAntiOn_freezingAssocMap_of_inter_nonempty hI hCont hInter
  · obtain ⟨x₀, hx₀, hne⟩ := hF_ne
    exact (hne (hZero x₀ (Or.inl hx₀))).elim
  · exact ⟨hContU, hAntiU, hContU.mono Set.subset_union_right, hAntiU.mono Set.subset_union_right⟩

/-- If $I$ is a maximal freezing continuity interval inside $A$ with $\varphi(I) \subseteq A$ and
$(I \cap \varphi(I)) \neq \emptyset$, then $\varphi(I) = I$. -/
theorem IsMaximalFreezingInterval.image_freezingAssocMap_eq_of_inter_nonempty
    {F : ℝ → ℝ} {A I : Set ℝ}
    (hMax : IsMaximalFreezingInterval F A I) (hJA : freezingAssocMap F '' I ⊆ A)
    (hInter : (I ∩ freezingAssocMap F '' I).Nonempty) :
    freezingAssocMap F '' I = I := by
  obtain ⟨hUnionOrd, hUnionContφ, _⟩ :=
    hMax.solvesFreezingEqOn.eq_zero_or_strictAntiOn_freezingAssocMap_of_inter_nonempty
      hMax.ordConnected hMax.continuousOn hInter
  have hUnionEq : I ∪ freezingAssocMap F '' I = I :=
    hMax.eq_of_subset (Set.union_subset hMax.subset hJA) hUnionOrd
      (continuousOn_freezingAssocMap_iff.mp hUnionContφ)
      (hMax.solvesFreezingEqOn.union hMax.solvesFreezingEqOn.image_freezingAssocMap)
      Set.subset_union_left
  have hSubJI : freezingAssocMap F '' I ⊆ I :=
    Set.subset_union_right.trans_eq hUnionEq
  have hSubIJ : I ⊆ freezingAssocMap F '' I :=
    calc I = freezingAssocMap F '' (freezingAssocMap F '' I) :=
          hMax.solvesFreezingEqOn.image_image_freezingAssocMap.symm
      _ ⊆ freezingAssocMap F '' I := Set.image_mono hSubJI
  exact Set.Subset.antisymm hSubJI hSubIJ

end Proposition21PartV

section Remark22

/-- Asymptotic equivalence at $+\infty$: $F(x)$ is asymptotic to $-x$ as $x \to +\infty$
(meaning $\lim_{x \to +\infty} (F(x) + x) = 0$) if and only if
$\lim_{x \to +\infty} \varphi(x) = 0$ where $\varphi(x) = x + F(x)$. -/
theorem tendsto_add_id_atTop_zero_iff_freezingAssocMap (F : ℝ → ℝ) :
    Filter.Tendsto (fun x ↦ F x + x) Filter.atTop (nhds 0) ↔
      Filter.Tendsto (freezingAssocMap F) Filter.atTop (nhds 0) := by
  have heq : (fun x ↦ F x + x) = freezingAssocMap F := by
    ext x
    simp [add_comm]
  rw [heq]

/-- Asymptotic equivalence at $-\infty$: $F(x)$ is asymptotic to $-x$ as $x \to -\infty$
(meaning $\lim_{x \to -\infty} (F(x) + x) = 0$) if and only if
$\lim_{x \to -\infty} \varphi(x) = 0$ where $\varphi(x) = x + F(x)$. -/
theorem tendsto_add_id_atBot_zero_iff_freezingAssocMap (F : ℝ → ℝ) :
    Filter.Tendsto (fun x ↦ F x + x) Filter.atBot (nhds 0) ↔
      Filter.Tendsto (freezingAssocMap F) Filter.atBot (nhds 0) := by
  have heq : (fun x ↦ F x + x) = freezingAssocMap F := by
    ext x
    simp [add_comm]
  rw [heq]

/-- Fixed-point uniqueness and strict sign partition on $I \cup \varphi(I)$: if $I$ is
order-connected, $F$ is continuous on $I$ and solves $F(x + F(x)) = -F(x)$ on $I$,
$I \cap \varphi(I)$ is nonempty, and $F$ is not identically zero on $I$, then there exists a unique
fixed point $x_0 \in I \cup \varphi(I)$ of $\varphi(x) = x + F(x)$ (equivalently, a unique zero of
$F$ in $I \cup \varphi(I)$), with $F(x) > 0$ for $x \in I \cup \varphi(I)$ to the left of $x_0$ and
$F(x) < 0$ for $x \in I \cup \varphi(I)$ to the right of $x_0$. -/
theorem SolvesFreezingEqOn.existsUnique_zero_and_sign_of_inter_nonempty
    {F : ℝ → ℝ} {I : Set ℝ}
    (hI : I.OrdConnected) (hCont : ContinuousOn F I) (hSol : SolvesFreezingEqOn F I)
    (hInter : (I ∩ freezingAssocMap F '' I).Nonempty) (hF_ne : ∃ x ∈ I, F x ≠ 0) :
    ∃ x₀ ∈ I ∪ freezingAssocMap F '' I,
      freezingAssocMap F x₀ = x₀ ∧
        F x₀ = 0 ∧
        (∀ y ∈ I ∪ freezingAssocMap F '' I, freezingAssocMap F y = y → y = x₀) ∧
        (∀ y ∈ I ∪ freezingAssocMap F '' I, F y = 0 → y = x₀) ∧
        (∀ x ∈ I ∪ freezingAssocMap F '' I, x < x₀ → 0 < F x) ∧
        (∀ x ∈ I ∪ freezingAssocMap F '' I, x₀ < x → F x < 0) := by
  let U := I ∪ freezingAssocMap F '' I
  obtain ⟨hUOrd, _, _⟩ :=
    hSol.eq_zero_or_strictAntiOn_freezingAssocMap_of_inter_nonempty hI hCont hInter
  obtain ⟨hUCont, hUAnti, _, _⟩ :=
    hSol.continuousOn_and_strictAntiOn_freezingAssocMap_of_inter_nonempty hI hCont hInter hF_ne
  have hUNe : U.Nonempty := hInter.mono (Set.inter_subset_left.trans Set.subset_union_left)
  obtain ⟨x₀, ⟨hx₀U, hfix⟩, huniq⟩ :=
    hSol.isInvolutionOn_union_image.existsUnique_fixed_of_strictAntiOn hUOrd hUNe hUCont hUAnti
  have hFx₀ : F x₀ = 0 := by
    have h := hfix
    rw [freezingAssocMap_apply] at h
    linarith
  refine ⟨x₀, hx₀U, hfix, hFx₀, fun y hyU hy ↦ huniq y ⟨hyU, hy⟩,
    fun y hyU hy0 ↦ huniq y ⟨hyU, by simp [hy0]⟩, ?_, ?_⟩
  · intro x hxU hlt
    have hltφ : x < freezingAssocMap F x :=
      IsInvolutionOn.lt_apply_of_lt_fixed hUAnti hx₀U hfix hxU hlt
    rw [freezingAssocMap_apply] at hltφ
    linarith
  · intro x hxU hgt
    have hgtφ : freezingAssocMap F x < x :=
      IsInvolutionOn.apply_lt_of_fixed_lt hUAnti hx₀U hfix hxU hgt
    rw [freezingAssocMap_apply] at hgtφ
    linarith

end Remark22

section Proposition25

/-- Continuity pasting on two separated subsets whose closures are disjoint from the opposite
set. -/
private theorem continuousOn_union_of_disjoint_closure {f : ℝ → ℝ} {I J : Set ℝ}
    (hClIJ : Disjoint (closure I) J) (hIClJ : Disjoint I (closure J))
    (hfI : ContinuousOn f I) (hfJ : ContinuousOn f J) :
    ContinuousOn f (I ∪ J) := by
  intro x hx
  rcases hx with hxI | hxJ
  · have hx_not_clJ : x ∉ closure J := Disjoint.notMem_of_mem_left hIClJ hxI
    have hnhds : (closure J)ᶜ ∈ nhds x :=
      isClosed_closure.isOpen_compl.mem_nhds hx_not_clJ
    have hinter : (I ∪ J) ∩ (closure J)ᶜ = I ∩ (closure J)ᶜ := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_compl_iff]
      refine ⟨fun ⟨hyIJ, hy_cl⟩ ↦ ⟨?_, hy_cl⟩, fun ⟨hyI, hy_cl⟩ ↦ ⟨Or.inl hyI, hy_cl⟩⟩
      rcases hyIJ with hyI | hyJ
      · exact hyI
      · exact (hy_cl (subset_closure hyJ)).elim
    rw [← continuousWithinAt_inter hnhds, hinter]
    exact (hfI x hxI).mono Set.inter_subset_left
  · have hx_not_clI : x ∉ closure I := Disjoint.notMem_of_mem_right hClIJ hxJ
    have hnhds : (closure I)ᶜ ∈ nhds x :=
      isClosed_closure.isOpen_compl.mem_nhds hx_not_clI
    have hinter : (I ∪ J) ∩ (closure I)ᶜ = J ∩ (closure I)ᶜ := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_compl_iff]
      refine ⟨fun ⟨hyIJ, hy_cl⟩ ↦ ⟨?_, hy_cl⟩, fun ⟨hyJ, hy_cl⟩ ↦ ⟨Or.inr hyJ, hy_cl⟩⟩
      rcases hyIJ with hyI | hyJ
      · exact (hy_cl (subset_closure hyI)).elim
      · exact hyJ
    rw [← continuousWithinAt_inter hnhds, hinter]
    exact (hfJ x hxJ).mono Set.inter_subset_left

/-- Unconditional reconstruction of a solution from an interval involution: if $I$ is
order-connected, $\varphi$ maps $I$ into $J$ and $J$ into $I$, $\varphi$ is continuous and strictly
monotone or strictly antitone on $I$, and $\varphi$ is an involution on $I \cup J$, then
$\varphi(I) = J$, $F(x) = \varphi(x) - x$ is continuous on $I$ and continuous on $J$, and $F$ is a
domain-invariant solution of $F(x + F(x)) = -F(x)$ on $I \cup J$. -/
theorem isFreezingEqOn_freezingOfInvolution_and_continuousOn_parts
    {φ : ℝ → ℝ} {I J : Set ℝ}
    (hI : I.OrdConnected) (hIJ : Set.MapsTo φ I J) (hJI : Set.MapsTo φ J I)
    (hCont : ContinuousOn φ I) (hMono : StrictMonoOn φ I ∨ StrictAntiOn φ I)
    (hInv : IsInvolutionOn φ (I ∪ J)) :
    φ '' I = J ∧
      ContinuousOn (freezingOfInvolution φ) I ∧
      ContinuousOn (freezingOfInvolution φ) J ∧
      IsFreezingEqOn (freezingOfInvolution φ) (I ∪ J) := by
  have hφI : φ '' I = J := by
    refine Set.Subset.antisymm hIJ.image_subset fun z hz ↦ ?_
    exact ⟨φ z, hJI hz, hInv.apply_apply (Or.inr hz)⟩
  have hφJ : φ '' J = I := by
    refine Set.Subset.antisymm hJI.image_subset fun x hx ↦ ?_
    exact ⟨φ x, hIJ hx, hInv.apply_apply (Or.inl hx)⟩
  have hMonoJ : StrictMonoOn φ J ∨ StrictAntiOn φ J :=
    strictMonoOn_or_strictAntiOn_of_mapsTo_leftInv hJI
      (fun z hz ↦ hInv.apply_apply (Or.inr hz)) hMono
  have hContJ : ContinuousOn φ J :=
    continuousOn_of_strictMonoOn_or_strictAntiOn_ordConnected_image hMonoJ (hφJ ▸ hI)
  rw [freezingOfInvolution_def]
  exact ⟨hφI, hCont.sub continuousOn_id, hContJ.sub continuousOn_id,
    isFreezingEqOn_freezingOfInvolution_iff.mpr hInv⟩

/-- Disproof of automatic continuity on $I \cup J$ for reconstructed involution solutions: for
$I = (0, 1]$, $J = (1, 2]$, and $\varphi(x) = x + 1$ for $x \le 1$, $\varphi(x) = x - 1$ for
$x > 1$, both $I$ and $J$ are order-connected, $\varphi$ maps $I$ to $J$ and $J$ to $I$, $\varphi$
is continuous and strictly increasing on $I$, and $\varphi$ is an involution on $I \cup J$, yet
$F(x) = \varphi(x) - x$ is not continuous on $I \cup J = (0, 2]$. -/
theorem exists_counterexample_prop_m19_3 :
    ∃ (I J : Set ℝ) (φ : ℝ → ℝ),
      I.OrdConnected ∧ J.OrdConnected ∧
        Set.MapsTo φ I J ∧ Set.MapsTo φ J I ∧
        ContinuousOn φ I ∧
        (StrictMonoOn φ I ∨ StrictAntiOn φ I) ∧
        IsInvolutionOn φ (I ∪ J) ∧
        ¬ ContinuousOn (freezingOfInvolution φ) (I ∪ J) := by
  let I : Set ℝ := Set.Ioc 0 1
  let J : Set ℝ := Set.Ioc 1 2
  let φ : ℝ → ℝ := fun x ↦ if x ≤ 1 then x + 1 else x - 1
  have hIJ : Set.MapsTo φ I J := by
    intro x hx
    have hφx : φ x = x + 1 := by simp [φ, hx.2]
    rw [hφx]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hJI : Set.MapsTo φ J I := by
    intro x hx
    have hnot : ¬ x ≤ 1 := not_le.mpr hx.1
    have hφx : φ x = x - 1 := by simp [φ, hnot]
    rw [hφx]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  refine ⟨I, J, φ, Set.ordConnected_Ioc, Set.ordConnected_Ioc, hIJ, hJI, ?_, ?_, ?_, ?_⟩
  · refine (continuousOn_id.add (continuousOn_const (c := (1 : ℝ)))).congr fun x hx ↦ ?_
    simp [φ, hx.2]
  · refine Or.inl fun x hx y hy hxy ↦ ?_
    have hφx : φ x = x + 1 := by simp [φ, hx.2]
    have hφy : φ y = y + 1 := by simp [φ, hy.2]
    linarith
  · rw [isInvolutionOn_iff]
    refine ⟨fun x hx ↦ hx.elim (fun hxI ↦ Or.inr (hIJ hxI)) (fun hxJ ↦ Or.inl (hJI hxJ)), ?_⟩
    rintro x (hxI | hxJ)
    · have hnot : ¬ x + 1 ≤ 1 := by linarith [hxI.1]
      simp [φ, hxI.2, hnot]
    · have hnot : ¬ x ≤ 1 := not_le.mpr hxJ.1
      have hle : x - 1 ≤ 1 := by linarith [hxJ.2]
      simp [φ, hnot, hle]
  · have hUnion : I ∪ J = Set.Ioc 0 2 :=
      Set.Ioc_union_Ioc_eq_Ioc (by norm_num) (by norm_num)
    rw [hUnion]
    intro hcont
    have hcw : ContinuousWithinAt (freezingOfInvolution φ) (Set.Ioo 1 2) 1 :=
      (hcont 1 ⟨by norm_num, by norm_num⟩).mono fun t ht ↦ ⟨by linarith [ht.1], ht.2.le⟩
    have hF1 : freezingOfInvolution φ 1 = 1 := by
      norm_num [freezingOfInvolution_apply, φ]
    have htend1 : Filter.Tendsto (freezingOfInvolution φ)
        (nhdsWithin 1 (Set.Ioo 1 2)) (nhds 1) := by
      simpa only [hF1] using hcw.tendsto
    have htendm1 : Filter.Tendsto (freezingOfInvolution φ)
        (nhdsWithin 1 (Set.Ioo 1 2)) (nhds (-1)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have hnot : ¬ t ≤ 1 := not_le.mpr ht.1
      simp [freezingOfInvolution_apply, φ, hnot]
    have hne : (nhdsWithin (1 : ℝ) (Set.Ioo 1 2)).NeBot :=
      left_nhdsWithin_Ioo_neBot (by norm_num)
    have h1m1 : (1 : ℝ) = -1 := tendsto_nhds_unique htend1 htendm1
    norm_num at h1m1

/-- Sharp repaired reconstruction theorem for interval involutions: if $I$ and $J$ are
order-connected, $\varphi$ maps $I$ into $J$ and $J$ into $I$, $\varphi$ is continuous and strictly
monotone or strictly antitone on $I$, $\varphi$ is an involution on $I \cup J$, and either
$I \cap J$ is nonempty or $\overline{I} \cap J = \emptyset = I \cap \overline{J}$, then
$F(x) = \varphi(x) - x$ is continuous on $I \cup J$ and is a domain-invariant solution of
$F(x + F(x)) = -F(x)$ on $I \cup J$. -/
theorem continuousOn_union_freezingOfInvolution_and_isFreezingEqOn
    {φ : ℝ → ℝ} {I J : Set ℝ}
    (hI : I.OrdConnected) (hJ : J.OrdConnected)
    (hIJ : Set.MapsTo φ I J) (hJI : Set.MapsTo φ J I)
    (hCont : ContinuousOn φ I) (hMono : StrictMonoOn φ I ∨ StrictAntiOn φ I)
    (hInv : IsInvolutionOn φ (I ∪ J))
    (hSep : (I ∩ J).Nonempty ∨ (Disjoint (closure I) J ∧ Disjoint I (closure J))) :
    ContinuousOn (freezingOfInvolution φ) (I ∪ J) ∧
      IsFreezingEqOn (freezingOfInvolution φ) (I ∪ J) := by
  obtain ⟨_, hContFI, hContFJ, hSol⟩ :=
    isFreezingEqOn_freezingOfInvolution_and_continuousOn_parts hI hIJ hJI hCont hMono hInv
  refine ⟨?_, hSol⟩
  rcases hSep with hInter | ⟨hClIJ, hIClJ⟩
  · exact continuousOn_union_of_ordConnected_inter_nonempty hI hJ hInter hContFI hContFJ
  · exact continuousOn_union_of_disjoint_closure hClIJ hIClJ hContFI hContFJ

end Proposition25

section ZampieriLemma

/-- Rotated-graph involution and freezing-equation construction: for $a > 0$ and an even function
$\psi \colon \mathbb{R} \to \mathbb{R}$ continuous on $[-a, a]$ and differentiable on $(-a, a)$
with $|\psi'(x)| < 1$ for all $x \in (-a, a)$, the map
$\varphi(u) = u - 2 (u + \psi(u))^{-1}$ (`Real.zampieriInvolution a ψ`) is continuous, strictly
decreasing, and an involution on $[-a + \psi(a), a + \psi(a)]$, and
$F(u) = \varphi(u) - u$ (`freezingOfInvolution (Real.zampieriInvolution a ψ)`) is continuous
and a domain-invariant solution of $F(u + F(u)) = -F(u)$ on $[-a + \psi(a), a + \psi(a)]$. -/
theorem isInvolutionOn_zampieriInvolution_of_abs_deriv_lt_one {a : ℝ} {ψ : ℝ → ℝ}
    (ha : 0 < a) (hCont : ContinuousOn ψ (Set.Icc (-a) a))
    (hDiff : DifferentiableOn ℝ ψ (Set.Ioo (-a) a))
    (hEven : ∀ x ∈ Set.Icc (-a) a, ψ (-x) = ψ x)
    (hDeriv : ∀ x ∈ Set.Ioo (-a) a, |deriv ψ x| < 1) :
    ContinuousOn (zampieriInvolution a ψ) (Set.Icc (-a + ψ a) (a + ψ a)) ∧
      StrictAntiOn (zampieriInvolution a ψ) (Set.Icc (-a + ψ a) (a + ψ a)) ∧
      IsInvolutionOn (zampieriInvolution a ψ) (Set.Icc (-a + ψ a) (a + ψ a)) ∧
      ContinuousOn (freezingOfInvolution (zampieriInvolution a ψ))
        (Set.Icc (-a + ψ a) (a + ψ a)) ∧
      IsFreezingEqOn (freezingOfInvolution (zampieriInvolution a ψ))
        (Set.Icc (-a + ψ a) (a + ψ a)) := by
  have hMono := strictMonoOn_id_add_of_abs_deriv_lt_one hCont hDiff hDeriv
  have hContφ := continuousOn_zampieriInvolution ha.le hEven hCont hMono
  have hAntiφ := strictAntiOn_zampieriInvolution ha.le hEven hCont hMono
  have hInvφ := isInvolutionOn_zampieriInvolution ha.le hEven hCont hMono
  have hContF : ContinuousOn (freezingOfInvolution (zampieriInvolution a ψ))
      (Set.Icc (-a + ψ a) (a + ψ a)) := by
    rw [freezingOfInvolution_def]
    exact hContφ.sub continuousOn_id
  exact ⟨hContφ, hAntiφ, hInvφ, hContF, isFreezingEqOn_freezingOfInvolution_iff.mpr hInvφ⟩

end ZampieriLemma

end Papers.arxiv_2205_03141
