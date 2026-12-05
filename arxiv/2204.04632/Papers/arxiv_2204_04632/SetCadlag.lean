module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ari-Pekka Perkkiö, Erick Treviño-Aguilar,
   "Michael selections and Castaing representations with cadlag functions", arXiv:2204.04632,
   https://arxiv.org/abs/2204.04632v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Papers.arxiv_2204_04632.Representation

/-!
# Set-Valued Càdlàg Correspondences and Metric-Projection Selections

This module formalizes the set-valued continuity definitions and Proposition 11 in Section 6 of
Perkkiö and Treviño-Aguilar
(`arXiv:2204.04632v1`):
1. Right- and left-outer semicontinuity ($\tau_r$-osc, $\tau_l$-osc), right- and left-continuity
   ($\cad$, $\cag$), left and right sequential limits ($\lag$, $\lad$), and set-valued $\cadlag$
   and $\caglad$ mappings.
2. Nearest-point metric-projection selections $y_x(t) = \mathrm{argmin}_{x' \in \Gamma(t)}
   \|x - x'\|$ of $\cadlag$ nonempty closed convex-valued correspondences, their left limits
   $y_x(t-) = \mathrm{argmin}_{x' \in \vec{\Gamma}(t)} \|x - x'\|$, generation of
   $\Gamma(t)$ and $\vec{\Gamma}(t)$ on $[0, T]$, $\caglad$ regularity of $\vec{\Gamma}$ on
   $[0, T]$, and an unbounded-fiber counterexample on $[0, 1]$ in dimension $d = 1$ refuting
   Proposition 11 when $\vec{\Gamma}$ fails to have full domain.

## Main declarations

- `Papers.arxiv_2204_04632.IsTauROsc`, `Papers.arxiv_2204_04632.IsCadSetMap`,
  `Papers.arxiv_2204_04632.tauLFlip`, `Papers.arxiv_2204_04632.IsTauLOpen`,
  `Papers.arxiv_2204_04632.IsTauLIsc`, `Papers.arxiv_2204_04632.IsTauLOsc`,
  `Papers.arxiv_2204_04632.IsCagSetMap`, `Papers.arxiv_2204_04632.HasSetLeftLimits`,
  `Papers.arxiv_2204_04632.HasSetRightLimits`, `Papers.arxiv_2204_04632.IsCadlagSetMap`,
  `Papers.arxiv_2204_04632.IsCagladSetMap`: set-valued continuity and one-sided limit notions.
- `Papers.arxiv_2204_04632.metricProj`, `Papers.arxiv_2204_04632.metricProj_isCadlag`,
  `Papers.arxiv_2204_04632.metricProj_mem_cadlagSelections`,
  `Papers.arxiv_2204_04632.cadlagLeftLim_metricProj`,
  `Papers.arxiv_2204_04632.eq_closure_range_metricProj`,
  `Papers.arxiv_2204_04632.leftLimitSetMap_eq_closure_range_metricProj`,
  `Papers.arxiv_2204_04632.hasCadlagRepresentation_of_isCadlagSetMap`,
  `Papers.arxiv_2204_04632.leftLimitSetMap_eq_closure_cadlagLeftLim_of_isCadlagSetMap`,
  `Papers.arxiv_2204_04632.leftLimitSetMap_isTauLOsc`,
  `Papers.arxiv_2204_04632.leftLimitSetMap_isTauLIsc`,
  `Papers.arxiv_2204_04632.leftLimitSetMap_hasSetRightLimits`,
  `Papers.arxiv_2204_04632.leftLimitSetMap_isCaglad`: metric-projection selection,
  representation, and $\caglad$ left-limit regularity of $\cadlag$ closed convex-valued
  correspondences (Proposition 11).
- `Papers.arxiv_2204_04632.counterexampleProp11`,
  `Papers.arxiv_2204_04632.isCadlagSetMap_counterexampleProp11`,
  `Papers.arxiv_2204_04632.leftLimitSetMap_counterexampleProp11_one`,
  `Papers.arxiv_2204_04632.not_hasFullDomain_leftLimitSetMap_counterexampleProp11`,
  `Papers.arxiv_2204_04632.not_hasCadlagRepresentation_counterexampleProp11`,
  `Papers.arxiv_2204_04632.not_isCadlag_metricProj_counterexampleProp11_zero`: unbounded
  dimension-$1$ counterexample on $[0, 1]$ refuting Proposition 11 without
  `HasFullDomain (leftLimitSetMap Γ)`.

## Source correspondence

- Source file: `MichaelSelections_11feb2022.tex`
  (`arXiv:2204.04632v1`)
- Section 6:
  - Set-valued $\cad$, $\cag$, $\lag$, $\lad$, $\cadlag$, $\caglad$ definitions:
    `Papers.arxiv_2204_04632.IsTauROsc`, `Papers.arxiv_2204_04632.IsCadSetMap`,
    `Papers.arxiv_2204_04632.IsTauLOsc`, `Papers.arxiv_2204_04632.IsCagSetMap`,
    `Papers.arxiv_2204_04632.HasSetLeftLimits`, `Papers.arxiv_2204_04632.HasSetRightLimits`,
    `Papers.arxiv_2204_04632.IsCadlagSetMap`, `Papers.arxiv_2204_04632.IsCagladSetMap`.
  - Proposition 11:
    `Papers.arxiv_2204_04632.metricProj_isCadlag`,
    `Papers.arxiv_2204_04632.metricProj_mem_cadlagSelections`,
    `Papers.arxiv_2204_04632.cadlagLeftLim_metricProj`,
    `Papers.arxiv_2204_04632.eq_closure_range_metricProj`,
    `Papers.arxiv_2204_04632.leftLimitSetMap_eq_closure_range_metricProj`,
    `Papers.arxiv_2204_04632.hasCadlagRepresentation_of_isCadlagSetMap`,
    `Papers.arxiv_2204_04632.leftLimitSetMap_eq_closure_cadlagLeftLim_of_isCadlagSetMap`,
    `Papers.arxiv_2204_04632.leftLimitSetMap_isTauLOsc`,
    `Papers.arxiv_2204_04632.leftLimitSetMap_isTauLIsc`,
    `Papers.arxiv_2204_04632.leftLimitSetMap_hasSetRightLimits`,
    `Papers.arxiv_2204_04632.leftLimitSetMap_isCaglad`,
    `Papers.arxiv_2204_04632.counterexampleProp11`,
    `Papers.arxiv_2204_04632.not_hasFullDomain_leftLimitSetMap_counterexampleProp11`,
    `Papers.arxiv_2204_04632.not_hasCadlagRepresentation_counterexampleProp11`,
    `Papers.arxiv_2204_04632.not_isCadlag_metricProj_counterexampleProp11_zero`.

## Formalization Notes

- In Proposition 11, when $\Gamma$ has unbounded values, the
  Painlevé–Kuratowski left limit $\vec{\Gamma}_t$ can be empty on $(0, T]$ even for a nonempty
  closed convex-valued $\cadlag$ correspondence (`counterexampleProp11`: $\Gamma_t =
  [1 / (1 - t), \infty)$ for $t \in [0, 1)$ and $\Gamma_1 = [0, \infty)$ has $\vec{\Gamma}_1 =
  \emptyset$, refuting `HasFullDomain (leftLimitSetMap Γ)`, `IsCadlag (metricProj ... 0)`, and
  `HasCadlagRepresentation Γ`). Assuming `HasFullDomain (leftLimitSetMap Γ)` restores all
  metric-projection and representation conclusions on $[0, T]$, while $\caglad$ regularity of
  $\vec{\Gamma}$ holds unconditionally on $[0, T]$ (`leftLimitSetMap_isCaglad`).
-/

@[expose] public section

open Filter Set Topology TopologicalSpace

namespace Papers.arxiv_2204_04632

/-! ### Set-valued $\cad$, $\cag$, $\lag$, $\lad$, $\cadlag$, and $\caglad$ notions -/

section SetValuedContinuity

/-- A correspondence $\Gamma : [0, T] \rightrightarrows \mathbb{R}^d$ is right-outer
semicontinuous ($\tau_r$-osc) if its graph is closed in the product of the relativized Sorgenfrey
topology $\tau_r$ on $[0, T]$ and the Euclidean topology on $\mathbb{R}^d$. -/
def IsTauROsc {d : ℕ} {T : ℝ}
    (Γ : Set.Icc (0 : ℝ) T → Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsClosed {p : sorgenfreySubtype T × EuclideanSpace ℝ (Fin d) |
    p.2 ∈ Γ ((sorgenfreyIntervalEquiv T).symm p.1)}

/-- A correspondence $\Gamma : [0, T] \rightrightarrows \mathbb{R}^d$ is right-continuous
($\cad$) if it is both $\tau_r$-inner-semicontinuous and $\tau_r$-outer-semicontinuous. -/
def IsCadSetMap {d : ℕ} {T : ℝ}
    (Γ : Set.Icc (0 : ℝ) T → Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsTauRIsc Γ ∧ IsTauROsc Γ

/-- Order-reversing involution $t \mapsto T - t$ on $[0, T]$, transporting the left half-open
topology $\tau_l$ to the right half-open topology $\tau_r$. -/
def tauLFlip (T : ℝ) : Set.Icc (0 : ℝ) T ≃ Set.Icc (0 : ℝ) T where
  toFun t := ⟨T - t.1, sub_nonneg.mpr t.2.2, sub_le_self T t.2.1⟩
  invFun t := ⟨T - t.1, sub_nonneg.mpr t.2.2, sub_le_self T t.2.1⟩
  left_inv t := Subtype.ext (sub_sub_cancel T t.1)
  right_inv t := Subtype.ext (sub_sub_cancel T t.1)

@[simp]
lemma tauLFlip_apply_coe (T : ℝ) (t : Set.Icc (0 : ℝ) T) :
    (tauLFlip T t : ℝ) = T - t.1 := rfl

@[simp]
lemma tauLFlip_apply_apply (T : ℝ) (t : Set.Icc (0 : ℝ) T) :
    tauLFlip T (tauLFlip T t) = t :=
  Subtype.ext (sub_sub_cancel T t.1)

/-- A subset $U \subseteq [0, T]$ is relatively $\tau_l$-open (in the left half-open interval
topology generated by $(a, b]$) if its image under $t \mapsto T - t$ is relatively
$\tau_r$-open. -/
def IsTauLOpen (T : ℝ) (U : Set (Set.Icc (0 : ℝ) T)) : Prop :=
  IsTauROpen T (tauLFlip T ⁻¹' U)

/-- A correspondence $\Gamma : [0, T] \rightrightarrows \mathbb{R}^d$ is $\tau_l$-inner
semicontinuous if $\Gamma^{-1}(O)$ is relatively $\tau_l$-open for every Euclidean open $O$. -/
def IsTauLIsc {d : ℕ} {T : ℝ}
    (Γ : Set.Icc (0 : ℝ) T → Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ O : Set (EuclideanSpace ℝ (Fin d)), IsOpen O → IsTauLOpen T (SetValuedMap.preimage Γ O)

/-- A correspondence $\Gamma : [0, T] \rightrightarrows \mathbb{R}^d$ is left-outer
semicontinuous ($\tau_l$-osc) if its graph is closed in $\tau_l \times \mathbb{R}^d$. -/
def IsTauLOsc {d : ℕ} {T : ℝ}
    (Γ : Set.Icc (0 : ℝ) T → Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsTauROsc (fun s ↦ Γ (tauLFlip T s))

/-- A correspondence $\Gamma : [0, T] \rightrightarrows \mathbb{R}^d$ is left-continuous ($\cag$)
if it is both $\tau_l$-isc and $\tau_l$-osc. -/
def IsCagSetMap {d : ℕ} {T : ℝ}
    (Γ : Set.Icc (0 : ℝ) T → Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsTauLIsc Γ ∧ IsTauLOsc Γ

/-- A correspondence $\Gamma : [0, T] \rightrightarrows \mathbb{R}^d$ has limits from the left
($\lag$) if for every $t \in (0, T]$ and every strictly increasing sequence $s_\nu \nearrow t$,
$\liminf_{\nu \to \infty} \Gamma(s_\nu) = \limsup_{\nu \to \infty} \Gamma(s_\nu)$. -/
def HasSetLeftLimits {d : ℕ} {T : ℝ}
    (Γ : Set.Icc (0 : ℝ) T → Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ t : Set.Icc (0 : ℝ) T, 0 < t.1 →
    ∀ s : ℕ → Set.Icc (0 : ℝ) T, StrictMono s → Tendsto s atTop (𝓝 t) →
      TopologicalSpace.seqSetLiminf (fun n ↦ Γ (s n)) =
        TopologicalSpace.seqSetLimsup (fun n ↦ Γ (s n))

/-- A correspondence $\Gamma : [0, T] \rightrightarrows \mathbb{R}^d$ has limits from the right
($\lad$) if for every $t \in [0, T)$ and every strictly decreasing sequence $s_\nu \searrow t$,
$\liminf_{\nu \to \infty} \Gamma(s_\nu) = \limsup_{\nu \to \infty} \Gamma(s_\nu)$. -/
def HasSetRightLimits {d : ℕ} {T : ℝ}
    (Γ : Set.Icc (0 : ℝ) T → Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ t : Set.Icc (0 : ℝ) T, t.1 < T →
    ∀ s : ℕ → Set.Icc (0 : ℝ) T, StrictAnti s → Tendsto s atTop (𝓝 t) →
      TopologicalSpace.seqSetLiminf (fun n ↦ Γ (s n)) =
        TopologicalSpace.seqSetLimsup (fun n ↦ Γ (s n))

/-- A correspondence $\Gamma : [0, T] \rightrightarrows \mathbb{R}^d$ is $\cadlag$ if it is both
right-continuous ($\cad$) and has limits from the left ($\lag$). -/
def IsCadlagSetMap {d : ℕ} {T : ℝ}
    (Γ : Set.Icc (0 : ℝ) T → Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsCadSetMap Γ ∧ HasSetLeftLimits Γ

/-- A correspondence $\Gamma : [0, T] \rightrightarrows \mathbb{R}^d$ is $\caglad$ if it is both
left-continuous ($\cag$) and has limits from the right ($\lad$). -/
def IsCagladSetMap {d : ℕ} {T : ℝ}
    (Γ : Set.Icc (0 : ℝ) T → Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsCagSetMap Γ ∧ HasSetRightLimits Γ

/-- Characterization of relative $\tau_l$-openness by left half-open intervals: $U \subseteq [0, T]$
is relatively $\tau_l$-open iff every $t \in U$ with $0 < t$ admits $\delta > 0$ such that
$(t - \delta, t] \cap [0, T] \subseteq U$. -/
theorem isTauLOpen_iff {T : ℝ} {U : Set (Set.Icc (0 : ℝ) T)} :
    IsTauLOpen T U ↔
      ∀ t ∈ U, 0 < t.1 →
        ∃ δ > 0, ∀ s : Set.Icc (0 : ℝ) T, t.1 - δ < s.1 → s.1 ≤ t.1 → s ∈ U := by
  rw [IsTauLOpen, isTauROpen_iff]
  constructor
  · intro h t ht hpos
    have ht' : tauLFlip T t ∈ tauLFlip T ⁻¹' U := by simpa using ht
    have hlt' : (tauLFlip T t).1 < T := by
      rw [tauLFlip_apply_coe]
      linarith
    rcases h (tauLFlip T t) ht' hlt' with ⟨δ, hδ, hsub⟩
    refine ⟨δ, hδ, fun s hs_gt hs_le ↦ ?_⟩
    have hmem := hsub (tauLFlip T s) (by rw [tauLFlip_apply_coe, tauLFlip_apply_coe]; linarith)
      (by rw [tauLFlip_apply_coe, tauLFlip_apply_coe]; linarith)
    simpa using hmem
  · intro h t ht hlt
    have ht' : tauLFlip T t ∈ U := ht
    have hpos' : 0 < (tauLFlip T t).1 := by
      rw [tauLFlip_apply_coe]
      linarith
    rcases h (tauLFlip T t) ht' hpos' with ⟨δ, hδ, hsub⟩
    refine ⟨δ, hδ, fun s hs_ge hs_lt ↦ ?_⟩
    have hmem := hsub (tauLFlip T s) (by rw [tauLFlip_apply_coe, tauLFlip_apply_coe]; linarith)
      (by rw [tauLFlip_apply_coe, tauLFlip_apply_coe]; linarith)
    simpa using hmem

/-- Sequential closedness of a $\tau_r$-outer-semicontinuous correspondence along right-convergent
sequences $s_n \to t$ with $t \le s_n$. -/
theorem IsTauROsc.mem_of_tendsto_ge {d : ℕ} {T : ℝ}
    {Γ : Set.Icc (0 : ℝ) T → Set (EuclideanSpace ℝ (Fin d))} (hosc : IsTauROsc Γ)
    {t : Set.Icc (0 : ℝ) T} {s : ℕ → Set.Icc (0 : ℝ) T} (hge : ∀ n, t.1 ≤ (s n).1)
    (hs : Tendsto s atTop (𝓝 t)) {x : ℕ → EuclideanSpace ℝ (Fin d)} (hxΓ : ∀ n, x n ∈ Γ (s n))
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx : Tendsto x atTop (𝓝 x₀)) :
    x₀ ∈ Γ t := by
  have hs_sorg : Tendsto (fun n ↦ sorgenfreyIntervalEquiv T (s n)) atTop
      (𝓝 (sorgenfreyIntervalEquiv T t)) := by
    rw [tendsto_subtype_rng, tendsto_nhds]
    intro U hU htU
    rcases SorgenfreyLine.isOpen_iff_forall_exists_Ico.mp hU _ htU with ⟨b, htb, hsub⟩
    have hval : Tendsto (fun n ↦ (s n).1) atTop (𝓝 t.1) :=
      (continuous_subtype_val.tendsto t).comp hs
    filter_upwards [hval.eventually (gt_mem_nhds htb)] with n hlt
    exact hsub ⟨hge n, hlt⟩
  have hp : Tendsto (fun n ↦ (sorgenfreyIntervalEquiv T (s n), x n)) atTop
      (𝓝 (sorgenfreyIntervalEquiv T t, x₀)) := hs_sorg.prodMk_nhds hx
  have hmem := hosc.mem_of_tendsto hp (Eventually.of_forall fun n ↦ by simpa using hxΓ n)
  simpa using hmem

/-- Sequential closedness of a $\tau_l$-outer-semicontinuous correspondence along left-convergent
sequences $s_n \to t$ with $s_n \le t$. -/
theorem IsTauLOsc.mem_of_tendsto_le {d : ℕ} {T : ℝ}
    {Γ : Set.Icc (0 : ℝ) T → Set (EuclideanSpace ℝ (Fin d))} (hosc : IsTauLOsc Γ)
    {t : Set.Icc (0 : ℝ) T} {s : ℕ → Set.Icc (0 : ℝ) T} (hle : ∀ n, (s n).1 ≤ t.1)
    (hs : Tendsto s atTop (𝓝 t)) {x : ℕ → EuclideanSpace ℝ (Fin d)} (hxΓ : ∀ n, x n ∈ Γ (s n))
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx : Tendsto x atTop (𝓝 x₀)) :
    x₀ ∈ Γ t := by
  have hs' : Tendsto (fun n ↦ tauLFlip T (s n)) atTop (𝓝 (tauLFlip T t)) := by
    rw [tendsto_subtype_rng]
    exact tendsto_const_nhds.sub ((continuous_subtype_val.tendsto t).comp hs)
  have hge' : ∀ n, (tauLFlip T t).1 ≤ (tauLFlip T (s n)).1 := fun n ↦ by
    rw [tauLFlip_apply_coe, tauLFlip_apply_coe]
    linarith [hle n]
  have hxΓ' : ∀ n, x n ∈ Γ (tauLFlip T (tauLFlip T (s n))) := fun n ↦ by simpa using hxΓ n
  have hres := hosc.mem_of_tendsto_ge hge' hs' hxΓ' hx
  simpa using hres

/-- Under $\tau_r$-outer semicontinuity, $\Gamma(t)$ contains every sequential right limit
$\limsup_{n \to \infty} \Gamma(s_n)$ for $s_n \to t$ with $t \le s_n$. -/
theorem IsTauROsc.seqSetLimsup_subset {d : ℕ} {T : ℝ}
    {Γ : Set.Icc (0 : ℝ) T → Set (EuclideanSpace ℝ (Fin d))} (hosc : IsTauROsc Γ)
    {t : Set.Icc (0 : ℝ) T} {s : ℕ → Set.Icc (0 : ℝ) T} (hge : ∀ n, t.1 ≤ (s n).1)
    (hs : Tendsto s atTop (𝓝 t)) :
    TopologicalSpace.seqSetLimsup (fun n ↦ Γ (s n)) ⊆ Γ t := by
  intro x₀ hx₀
  rcases TopologicalSpace.mem_seqSetLimsup_iff_exists_subseq.mp hx₀ with
    ⟨φ, y, hφ_mono, hy_lim, hyΓ⟩
  exact hosc.mem_of_tendsto_ge (fun k ↦ hge (φ k)) (hs.comp hφ_mono.tendsto_atTop) hyΓ hy_lim

private lemma exists_tendsto_of_forall_ball_eventually {d : ℕ}
    {S : ℕ → Set (EuclideanSpace ℝ (Fin d))} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hball : ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N, (S n ∩ Metric.ball x₀ (1 / ((k : ℝ) + 1))).Nonempty) :
    ∃ y : ℕ → EuclideanSpace ℝ (Fin d),
      Tendsto y atTop (𝓝 x₀) ∧ ∀ᶠ n in atTop, y n ∈ S n := by
  choose N hN using hball
  let M : ℕ → ℕ := Nat.rec (N 0) fun k prev ↦ max (prev + 1) (N (k + 1))
  have hM_mono : StrictMono M := strictMono_nat_of_lt_succ fun k ↦
    lt_of_lt_of_le (Nat.lt_succ_self (M k)) (le_max_left _ _)
  have hM_ge : ∀ k, N k ≤ M k := fun k ↦ by cases k <;> simp [M]
  have hy_ex : ∀ n : ℕ, ∃ y : EuclideanSpace ℝ (Fin d),
      ∀ k, M k ≤ n → y ∈ S n ∩ Metric.ball x₀ (1 / ((k : ℝ) + 1)) := by
    intro n
    cases Nat.decLe (M 0) n with
    | isTrue h0 =>
      let Sfin := (Finset.range (n + 1)).filter (fun k ↦ (Nat.decLe (M k) n).decide = true)
      have hS_ne : Sfin.Nonempty := ⟨0, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.zero_lt_succ n), by cases Nat.decLe (M 0) n <;> simp_all⟩⟩
      let kMax := Sfin.max' hS_ne
      have hkMax_le : M kMax ≤ n := by
        simpa using (Finset.mem_filter.mp (Finset.max'_mem Sfin hS_ne)).2
      rcases hN kMax n (le_trans (hM_ge kMax) hkMax_le) with ⟨y, hyS, hyB⟩
      refine ⟨y, fun k hk ↦ ⟨hyS, ?_⟩⟩
      have hk_in : k ∈ Sfin := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ((hM_mono.id_le k).trans hk)),
          by cases Nat.decLe (M k) n <;> simp_all⟩
      have hk_le_max : k ≤ kMax := Finset.le_max' Sfin k hk_in
      rw [Metric.mem_ball] at hyB ⊢
      have hdiv : (1 : ℝ) / ((kMax : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) := by gcongr
      exact lt_of_lt_of_le hyB hdiv
    | isFalse h0 =>
      exact ⟨0, fun k hk ↦ False.elim (h0 (le_trans (hM_mono.monotone (Nat.zero_le k)) hk))⟩
  choose y hy_spec using hy_ex
  refine ⟨y, ?_, Filter.eventually_atTop.mpr ⟨M 0, fun n hn ↦ (hy_spec n 0 hn).1⟩⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  rcases exists_nat_gt (1 / ε) with ⟨K, hK⟩
  refine ⟨M K, fun n hn ↦ ?_⟩
  have hB := (hy_spec n K hn).2
  rw [Metric.mem_ball] at hB
  have h1 : (1 : ℝ) / ((K : ℝ) + 1) < ε := by
    rw [div_lt_iff₀ (by positivity)]
    have hK' : 1 < (K : ℝ) * ε := (div_lt_iff₀ hε).mp hK
    linarith
  exact lt_trans hB h1

/-- Under $\tau_r$-inner semicontinuity, $\Gamma(t) \subseteq \liminf_{n \to \infty} \Gamma(s_n)$
for every sequence $s_n \to t$ with $t \le s_n$. -/
theorem IsTauRIsc.subset_seqSetLiminf {d : ℕ} {T : ℝ}
    {Γ : Set.Icc (0 : ℝ) T → Set (EuclideanSpace ℝ (Fin d))} (hisc : IsTauRIsc Γ)
    {t : Set.Icc (0 : ℝ) T} {s : ℕ → Set.Icc (0 : ℝ) T} (hge : ∀ n, t.1 ≤ (s n).1)
    (hs : Tendsto s atTop (𝓝 t)) :
    Γ t ⊆ TopologicalSpace.seqSetLiminf (fun n ↦ Γ (s n)) := by
  intro x₀ hx₀
  rw [TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto]
  refine exists_tendsto_of_forall_ball_eventually fun k ↦ ?_
  by_cases hlt : t.1 < T
  · have ht_mem : t ∈ SetValuedMap.preimage Γ (Metric.ball x₀ (1 / ((k : ℝ) + 1))) :=
      ⟨x₀, hx₀, Metric.mem_ball_self (by positivity)⟩
    rcases isTauROpen_iff.mp (hisc _ Metric.isOpen_ball) t ht_mem hlt with ⟨δ, hδ, hsub⟩
    have hs_val : Tendsto (fun n ↦ (s n).1) atTop (𝓝 t.1) :=
      (continuous_subtype_val.tendsto t).comp hs
    exact (hs_val.eventually (gt_mem_nhds (lt_add_of_pos_right t.1 hδ))).exists_forall_of_atTop.imp
      fun N hN n hn ↦ hsub (s n) (hge n) (hN n hn)
  · refine ⟨0, fun n _ ↦ ?_⟩
    have hst : s n = t := Subtype.ext (le_antisymm ((s n).2.2.trans (not_lt.mp hlt)) (hge n))
    rw [hst]
    exact ⟨x₀, hx₀, Metric.mem_ball_self (by positivity)⟩

/-- Under $\tau_r$-outer semicontinuity, every value $\Gamma(t)$ is closed in $\mathbb{R}^d$. -/
theorem IsTauROsc.isClosed_apply {d : ℕ} {T : ℝ}
    {Γ : Set.Icc (0 : ℝ) T → Set (EuclideanSpace ℝ (Fin d))} (hosc : IsTauROsc Γ)
    (t : Set.Icc (0 : ℝ) T) : IsClosed (Γ t) := by
  rw [← isSeqClosed_iff_isClosed]
  intro x x₀ hxΓ hx_lim
  exact hosc.mem_of_tendsto_ge (fun _ ↦ le_rfl) tendsto_const_nhds hxΓ hx_lim

/-- Sequential criterion for $\tau_r$-outer semicontinuity: $\Gamma$ is $\tau_r$-osc if its graph
is closed along every convergent sequence $(s_n, x_n) \to (t, x_0)$ with $t \le s_n$. -/
theorem IsTauROsc.of_forall_tendsto_ge {d : ℕ} {T : ℝ}
    {Γ : Set.Icc (0 : ℝ) T → Set (EuclideanSpace ℝ (Fin d))}
    (hseq : ∀ {t : Set.Icc (0 : ℝ) T} {s : ℕ → Set.Icc (0 : ℝ) T},
      (∀ n, t.1 ≤ (s n).1) → Tendsto s atTop (𝓝 t) →
      ∀ {x : ℕ → EuclideanSpace ℝ (Fin d)}, (∀ n, x n ∈ Γ (s n)) →
      ∀ {x₀ : EuclideanSpace ℝ (Fin d)}, Tendsto x atTop (𝓝 x₀) → x₀ ∈ Γ t) :
    IsTauROsc Γ := by
  have : FirstCountableTopology SorgenfreyLine :=
    ⟨fun x ↦ (SorgenfreyLine.hasBasis_nhds_Ico_nat x).isCountablyGenerated⟩
  rw [IsTauROsc, ← isSeqClosed_iff_isClosed]
  intro p p₀ hp hp_lim
  let t : Set.Icc (0 : ℝ) T := (sorgenfreyIntervalEquiv T).symm p₀.1
  let s : ℕ → Set.Icc (0 : ℝ) T := fun n ↦ (sorgenfreyIntervalEquiv T).symm (p n).1
  have hs_sorg : Tendsto (fun n ↦ (p n).1.1) atTop (𝓝 p₀.1.1) :=
    (continuous_subtype_val.tendsto p₀.1).comp (continuous_fst.tendsto p₀ |>.comp hp_lim)
  have hev_ge : ∀ᶠ n in atTop, t.1 ≤ (s n).1 := by
    have hIci : Set.Ici p₀.1.1 ∈ 𝓝 p₀.1.1 :=
      (SorgenfreyLine.isOpen_Ici p₀.1.1).mem_nhds Set.self_mem_Ici
    filter_upwards [hs_sorg.eventually hIci] with n hn
    exact hn
  rcases Filter.eventually_atTop.mp hev_ge with ⟨N, hN⟩
  have hs_lim : Tendsto s atTop (𝓝 t) := by
    rw [tendsto_subtype_rng]
    exact (SorgenfreyLine.continuous_toReal.tendsto p₀.1.1).comp hs_sorg
  have hx_lim : Tendsto (fun n ↦ (p n).2) atTop (𝓝 p₀.2) :=
    (continuous_snd.tendsto p₀).comp hp_lim
  exact hseq (fun k ↦ hN (k + N) (Nat.le_add_left N k))
    (hs_lim.comp (tendsto_add_atTop_nat N))
    (fun k ↦ hp (k + N))
    (hx_lim.comp (tendsto_add_atTop_nat N))

/-- Sequential criterion for $\tau_l$-outer semicontinuity: $\Gamma$ is $\tau_l$-osc if its graph
is closed along every convergent sequence $(s_n, x_n) \to (t, x_0)$ with $s_n \le t$. -/
theorem IsTauLOsc.of_forall_tendsto_le {d : ℕ} {T : ℝ}
    {Γ : Set.Icc (0 : ℝ) T → Set (EuclideanSpace ℝ (Fin d))}
    (hseq : ∀ {t : Set.Icc (0 : ℝ) T} {s : ℕ → Set.Icc (0 : ℝ) T},
      (∀ n, (s n).1 ≤ t.1) → Tendsto s atTop (𝓝 t) →
      ∀ {x : ℕ → EuclideanSpace ℝ (Fin d)}, (∀ n, x n ∈ Γ (s n)) →
      ∀ {x₀ : EuclideanSpace ℝ (Fin d)}, Tendsto x atTop (𝓝 x₀) → x₀ ∈ Γ t) :
    IsTauLOsc Γ := by
  refine IsTauROsc.of_forall_tendsto_ge fun {t s} hge hs {x} hxΓ {x₀} hx ↦ ?_
  have hs' : Tendsto (fun n ↦ tauLFlip T (s n)) atTop (𝓝 (tauLFlip T t)) := by
    rw [tendsto_subtype_rng]
    exact tendsto_const_nhds.sub ((continuous_subtype_val.tendsto t).comp hs)
  have hle' : ∀ n, (tauLFlip T (s n)).1 ≤ (tauLFlip T t).1 := fun n ↦ by
    rw [tauLFlip_apply_coe, tauLFlip_apply_coe]
    linarith [hge n]
  have hres := hseq hle' hs' hxΓ hx
  simpa using hres

/-- Under `HasSetLeftLimits Γ`, for every $t \in (0, T]$ and every strictly increasing sequence
$s_n \to t$, $\vec{\Gamma}(t)$ coincides with $\liminf_{n \to \infty} \Gamma(s_n) =
\limsup_{n \to \infty} \Gamma(s_n)$. -/
theorem HasSetLeftLimits.leftLimitSetMap_eq {d : ℕ} {T : ℝ}
    {Γ : Set.Icc (0 : ℝ) T → Set (EuclideanSpace ℝ (Fin d))}
    (hlag : HasSetLeftLimits Γ) {t : Set.Icc (0 : ℝ) T} (ht : 0 < t.1)
    {s : ℕ → Set.Icc (0 : ℝ) T} (hs_mono : StrictMono s) (hs_lim : Tendsto s atTop (𝓝 t)) :
    leftLimitSetMap Γ t = TopologicalSpace.seqSetLiminf (fun n ↦ Γ (s n)) := by
  refine Set.Subset.antisymm (fun v hv ↦ (mem_leftLimitSetMap_iff_of_pos ht).mp hv s hs_mono hs_lim)
    fun v hv ↦ (mem_leftLimitSetMap_iff_of_pos ht).mpr fun u hu_mono hu_lim ↦ ?_
  by_contra hv_notMem
  rw [TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto] at hv_notMem
  have hex_eps : ∃ ε > 0, ∀ N : ℕ, ∃ m ≥ N, Γ (u m) ∩ Metric.ball v ε = ∅ := by
    by_contra! hall
    exact hv_notMem (exists_tendsto_of_forall_ball_eventually
      fun k ↦ hall (1 / ((k : ℝ) + 1)) (by positivity))
  rcases hex_eps with ⟨ε, hε, hdisj⟩
  let mSub : ℕ → ℕ := Nat.rec (hdisj 0).choose fun _ prev ↦ (hdisj (prev + 1)).choose
  have hmSub_mono : StrictMono mSub := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_succ_le (hdisj (mSub k + 1)).choose_spec.1
  have hmSub_disj : ∀ k, Γ (u (mSub k)) ∩ Metric.ball v ε = ∅ := by
    intro k
    cases k with
    | zero => exact (hdisj 0).choose_spec.2
    | succ k => exact (hdisj (mSub k + 1)).choose_spec.2
  let u' : ℕ → Set.Icc (0 : ℝ) T := u ∘ mSub
  have hu'_mono : StrictMono u' := hu_mono.comp hmSub_mono
  have hu'_lim : Tendsto u' atTop (𝓝 t) := hu_lim.comp hmSub_mono.tendsto_atTop
  have hs_val : Tendsto (fun n ↦ (s n).1) atTop (𝓝 t.1) :=
    (continuous_subtype_val.tendsto t).comp hs_lim
  have hu'_val : Tendsto (fun n ↦ (u' n).1) atTop (𝓝 t.1) :=
    (continuous_subtype_val.tendsto t).comp hu'_lim
  have hs_lt_t : ∀ n, (s n).1 < t.1 := fun n ↦
    lt_of_lt_of_le (Subtype.coe_lt_coe.mpr (hs_mono (Nat.lt_succ_self n)))
      (ge_of_tendsto hs_val (Filter.eventually_atTop.mpr ⟨n + 1, fun m hm ↦
        Subtype.coe_le_coe.mpr (hs_mono.monotone hm)⟩))
  have hu'_lt_t : ∀ n, (u' n).1 < t.1 := fun n ↦
    lt_of_lt_of_le (Subtype.coe_lt_coe.mpr (hu'_mono (Nat.lt_succ_self n)))
      (ge_of_tendsto hu'_val (Filter.eventually_atTop.mpr ⟨n + 1, fun m hm ↦
        Subtype.coe_le_coe.mpr (hu'_mono.monotone hm)⟩))
  have hnext_u' : ∀ x : ℝ, x < t.1 → ∀ k : ℕ, ∃ m ≥ k, x < (u' m).1 := by
    intro x hx k
    rcases ((hu'_val.eventually (lt_mem_nhds hx)).and (eventually_ge_atTop k)).exists with
      ⟨m, h1, h2⟩
    exact ⟨m, h2, h1⟩
  have hnext_s : ∀ x : ℝ, x < t.1 → ∀ k : ℕ, ∃ n ≥ k, x < (s n).1 := by
    intro x hx k
    rcases ((hs_val.eventually (lt_mem_nhds hx)).and (eventually_ge_atTop k)).exists with
      ⟨n, h1, h2⟩
    exact ⟨n, h2, h1⟩
  let State := {p : Set.Icc (0 : ℝ) T × ℕ // p.1.1 < t.1}
  let st : ℕ → State := Nat.rec ⟨(s 0, 0), hs_lt_t 0⟩ fun k prev ↦
    if Even k then
      let m := (hnext_u' prev.1.1.1 prev.2 (k / 2)).choose
      ⟨(u' m, m), hu'_lt_t m⟩
    else
      let n := (hnext_s prev.1.1.1 prev.2 (k / 2)).choose
      ⟨(s n, n), hs_lt_t n⟩
  let w : ℕ → Set.Icc (0 : ℝ) T := fun k ↦ (st k).1.1
  have hw_mono : StrictMono w := by
    refine strictMono_nat_of_lt_succ fun k ↦ ?_
    dsimp only [w, st]
    split_ifs with hev
    · exact Subtype.coe_lt_coe.mp (hnext_u' (st k).1.1.1 (st k).2 (k / 2)).choose_spec.2
    · exact Subtype.coe_lt_coe.mp (hnext_s (st k).1.1.1 (st k).2 (k / 2)).choose_spec.2
  have hw_lim : Tendsto w atTop (𝓝 t) := by
    rw [tendsto_subtype_rng, Metric.tendsto_nhds]
    intro r hr
    rcases ((hs_val.eventually (lt_mem_nhds (sub_lt_self t.1 hr))).and
      (hu'_val.eventually (lt_mem_nhds (sub_lt_self t.1 hr)))).exists with ⟨K, _, _⟩
    filter_upwards [eventually_ge_atTop (2 * K + 2)] with k hk
    have hw_lt : (w k).1 < t.1 := (st k).2
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hw_lt)]
    have hk_ge : 2 * K + 1 ≤ k := by omega
    have hw_ge : (w (2 * K + 1)).1 ≤ (w k).1 :=
      Subtype.coe_le_coe.mpr (hw_mono.monotone hk_ge)
    have h2K_even : Even (2 * K) := even_two_mul K
    have hw_eq_u' : w (2 * K + 1) =
        u' (hnext_u' (st (2 * K)).1.1.1 (st (2 * K)).2 ((2 * K) / 2)).choose := by
      dsimp only [w, st]
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h2K_even hn)]
    have hm_ge : K ≤ (hnext_u' (st (2 * K)).1.1.1 (st (2 * K)).2 ((2 * K) / 2)).choose := by
      have h1 := ge_iff_le.mp
        (hnext_u' (st (2 * K)).1.1.1 (st (2 * K)).2 ((2 * K) / 2)).choose_spec.1
      exact (Nat.mul_div_right K zero_lt_two).symm.trans_le h1
    have hu'_ge : (u' K).1 ≤ (w (2 * K + 1)).1 := by
      rw [hw_eq_u']
      exact Subtype.coe_le_coe.mpr (hu'_mono.monotone hm_ge)
    linarith
  let nSub : ℕ → ℕ := fun k ↦
    (hnext_s (st (2 * k + 1)).1.1.1 (st (2 * k + 1)).2 ((2 * k + 1) / 2)).choose
  have hw_even_eq : ∀ k : ℕ, w (2 * k + 2) = s (nSub k) := by
    intro k
    dsimp only [w, st, nSub]
    have hnot_even : ¬ Even (2 * k + 1) := Nat.not_even_bit1 k
    rw [ite_eq_right_iff.mpr (fun hev ↦ absurd hev hnot_even)]
  have hnSub_mono : StrictMono nSub := by
    refine strictMono_nat_of_lt_succ fun k ↦ ?_
    rw [← hs_mono.lt_iff_lt, ← hw_even_eq k, ← hw_even_eq (k + 1)]
    exact hw_mono (Nat.add_lt_add_right (by omega : 2 * k < 2 * (k + 1)) 2)
  have hv_subseq : v ∈ TopologicalSpace.seqSetLiminf (fun k ↦ Γ (s (nSub k))) := by
    rcases TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto.mp hv with ⟨y, hy_lim, hyΓ⟩
    exact TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto.mpr
      ⟨fun k ↦ y (nSub k), hy_lim.comp hnSub_mono.tendsto_atTop,
        hnSub_mono.tendsto_atTop.eventually hyΓ⟩
  have hv_limsup_w : v ∈ TopologicalSpace.seqSetLimsup (fun k ↦ Γ (w k)) := by
    rcases TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto.mp hv_subseq with
      ⟨y, hy_lim, hyΓ⟩
    rcases Filter.eventually_atTop.mp hyΓ with ⟨K₀, hK₀⟩
    refine TopologicalSpace.mem_seqSetLimsup_iff_exists_subseq.mpr
      ⟨fun k ↦ 2 * (k + K₀) + 2, fun k ↦ y (k + K₀),
        strictMono_nat_of_lt_succ (fun k ↦ by omega),
        hy_lim.comp (tendsto_add_atTop_nat K₀), fun k ↦ ?_⟩
    rw [hw_even_eq (k + K₀)]
    exact hK₀ (k + K₀) (Nat.le_add_left K₀ k)
  rw [← hlag t ht w hw_mono hw_lim] at hv_limsup_w
  rcases TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto.mp hv_limsup_w with
    ⟨z, hz_lim, hzΓ⟩
  rcases Metric.tendsto_atTop.mp hz_lim ε hε with ⟨N_lim, hN_lim⟩
  rcases Filter.eventually_atTop.mp hzΓ with ⟨N_mem, hN_mem⟩
  let N₁ := max N_lim N_mem
  let k₀ := 2 * N₁ + 1
  have hz_ball : z k₀ ∈ Metric.ball v ε := by
    rw [Metric.mem_ball]
    exact hN_lim k₀ (by omega)
  have hz_mem : z k₀ ∈ Γ (w k₀) := hN_mem k₀ (by omega)
  have h2N_even : Even (2 * N₁) := even_two_mul N₁
  have hw_odd : w k₀ =
      u' (hnext_u' (st (2 * N₁)).1.1.1 (st (2 * N₁)).2 ((2 * N₁) / 2)).choose := by
    dsimp only [k₀, w, st]
    rw [ite_eq_left_iff.mpr (fun hn ↦ absurd h2N_even hn)]
  rw [hw_odd] at hz_mem
  have hempty :=
    hmSub_disj (hnext_u' (st (2 * N₁)).1.1.1 (st (2 * N₁)).2 ((2 * N₁) / 2)).choose
  exact Set.eq_empty_iff_forall_notMem.mp hempty (z k₀) ⟨hz_mem, hz_ball⟩

end SetValuedContinuity

/-! ### Proposition 11: Metric projection of a $\cadlag$
correspondence -/

section MetricProjectionCadlag

/-- Nearest-point Euclidean projection onto a nonempty closed convex subset $K \subseteq
\mathbb{R}^d$. -/
noncomputable def setProj {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    (hK_ne : K.Nonempty) (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (exists_norm_eq_iInf_of_complete_convex hK_ne hK_closed.isComplete hK_conv x).choose

lemma setProj_mem {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK_ne : K.Nonempty) (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    (x : EuclideanSpace ℝ (Fin d)) :
    setProj K hK_ne hK_closed hK_conv x ∈ K :=
  (exists_norm_eq_iInf_of_complete_convex hK_ne hK_closed.isComplete hK_conv x).choose_spec.1

lemma setProj_norm_le {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK_ne : K.Nonempty) (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    (x : EuclideanSpace ℝ (Fin d)) {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ K) :
    ‖x - setProj K hK_ne hK_closed hK_conv x‖ ≤ ‖x - w‖ := by
  let g : K → ℝ := fun y ↦ ‖x - (y : EuclideanSpace ℝ (Fin d))‖
  have hg_bdd : BddBelow (Set.range g) := ⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩
  have h1 : ‖x - setProj K hK_ne hK_closed hK_conv x‖ = ⨅ y : K, g y :=
    (exists_norm_eq_iInf_of_complete_convex hK_ne hK_closed.isComplete hK_conv x).choose_spec.2
  rw [h1]
  exact ciInf_le hg_bdd ⟨w, hw⟩

lemma setProj_eq_of_norm_le {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK_ne : K.Nonempty) (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    (x : EuclideanSpace ℝ (Fin d)) {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ K)
    (hle : ‖x - w‖ ≤ ‖x - setProj K hK_ne hK_closed hK_conv x‖) :
    w = setProj K hK_ne hK_closed hK_conv x := by
  set p := setProj K hK_ne hK_closed hK_conv x
  have hp : p ∈ K := setProj_mem hK_ne hK_closed hK_conv x
  have hm_mem : (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • w ∈ K :=
    hK_conv hp hw (by norm_num) (by norm_num) (by norm_num)
  have hm_le : ‖x - p‖ ≤ ‖x - ((1 / 2 : ℝ) • p + (1 / 2 : ℝ) • w)‖ :=
    setProj_norm_le hK_ne hK_closed hK_conv x hm_mem
  have hmid : (x - p) + (x - w) = (2 : ℝ) • (x - ((1 / 2 : ℝ) • p + (1 / 2 : ℝ) • w)) := by
    ext i
    simp
    ring
  have hdiff : (x - p) - (x - w) = w - p := by
    ext i
    simp
  have h1 := norm_add_sq_real (x - p) (x - w)
  have h2 := norm_sub_sq_real (x - p) (x - w)
  rw [hmid, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h1
  rw [hdiff] at h2
  have hsq1 : ‖x - p‖ ^ 2 ≤ ‖x - ((1 / 2 : ℝ) • p + (1 / 2 : ℝ) • w)‖ ^ 2 :=
    sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]; exact hm_le)
  have hsq2 : ‖x - w‖ ^ 2 ≤ ‖x - p‖ ^ 2 :=
    sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]; exact hle)
  have hnorm_sq : ‖w - p‖ ^ 2 = 0 :=
    le_antisymm (by nlinarith [sq_nonneg ‖x - p‖]) (sq_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm_sq))

/-- Nearest-point metric projection $y_x(t) = \mathrm{argmin}_{x' \in \Gamma(t)} \|x - x'\|$
onto a nonempty closed convex-valued correspondence $\Gamma : [0, T] \rightrightarrows
\mathbb{R}^d$. -/
noncomputable def metricProj {d : ℕ} {T : ℝ}
    (Γ : Set.Icc (0 : ℝ) T → Set (EuclideanSpace ℝ (Fin d)))
    (hclosed : ∀ t, IsClosed (Γ t)) (hconv : ∀ t, Convex ℝ (Γ t))
    (hfull : HasFullDomain Γ) (x : EuclideanSpace ℝ (Fin d))
    (t : Set.Icc (0 : ℝ) T) : EuclideanSpace ℝ (Fin d) :=
  setProj (Γ t) (hfull.nonempty t) (hclosed t) (hconv t) x

lemma metricProj_mem {d : ℕ} {T : ℝ}
    {Γ : Set.Icc (0 : ℝ) T → Set (EuclideanSpace ℝ (Fin d))}
    (hclosed : ∀ t, IsClosed (Γ t)) (hconv : ∀ t, Convex ℝ (Γ t))
    (hfull : HasFullDomain Γ) (x : EuclideanSpace ℝ (Fin d))
    (t : Set.Icc (0 : ℝ) T) :
    metricProj Γ hclosed hconv hfull x t ∈ Γ t :=
  setProj_mem (hfull.nonempty t) (hclosed t) (hconv t) x

lemma metricProj_norm_le {d : ℕ} {T : ℝ}
    {Γ : Set.Icc (0 : ℝ) T → Set (EuclideanSpace ℝ (Fin d))}
    (hclosed : ∀ t, IsClosed (Γ t)) (hconv : ∀ t, Convex ℝ (Γ t))
    (hfull : HasFullDomain Γ) (x : EuclideanSpace ℝ (Fin d))
    (t : Set.Icc (0 : ℝ) T) {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ Γ t) :
    ‖x - metricProj Γ hclosed hconv hfull x t‖ ≤ ‖x - w‖ :=
  setProj_norm_le (hfull.nonempty t) (hclosed t) (hconv t) x hw

/-- Uniqueness of the nearest point in a nonempty closed convex subset of Euclidean space. -/
lemma metricProj_eq_of_norm_le {d : ℕ} {T : ℝ}
    {Γ : Set.Icc (0 : ℝ) T → Set (EuclideanSpace ℝ (Fin d))}
    (hclosed : ∀ t, IsClosed (Γ t)) (hconv : ∀ t, Convex ℝ (Γ t))
    (hfull : HasFullDomain Γ) (x : EuclideanSpace ℝ (Fin d))
    (t : Set.Icc (0 : ℝ) T) {w : EuclideanSpace ℝ (Fin d)} (hw : w ∈ Γ t)
    (hle : ‖x - w‖ ≤ ‖x - metricProj Γ hclosed hconv hfull x t‖) :
    w = metricProj Γ hclosed hconv hfull x t :=
  setProj_eq_of_norm_le (hfull.nonempty t) (hclosed t) (hconv t) x hw hle

private lemma tendsto_setProj_of_seqSetLiminf_eq {d : ℕ} {T : ℝ}
    {Γ : Set.Icc (0 : ℝ) T → Set (EuclideanSpace ℝ (Fin d))}
    (hclosed : ∀ t, IsClosed (Γ t)) (hconv : ∀ t, Convex ℝ (Γ t))
    (hfull : HasFullDomain Γ) (x : EuclideanSpace ℝ (Fin d))
    {s : ℕ → Set.Icc (0 : ℝ) T} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hK_closed : IsClosed K) (hK_conv : Convex ℝ K) (hK_ne : K.Nonempty)
    (hsub_liminf : K ⊆ TopologicalSpace.seqSetLiminf (fun n ↦ Γ (s n)))
    (hlimsup_sub : TopologicalSpace.seqSetLimsup (fun n ↦ Γ (s n)) ⊆ K) :
    Tendsto (fun n ↦ setProj (Γ (s n)) (hfull.nonempty (s n)) (hclosed (s n)) (hconv (s n)) x)
      atTop (𝓝 (setProj K hK_ne hK_closed hK_conv x)) := by
  set pK := setProj K hK_ne hK_closed hK_conv x
  have hpK_mem : pK ∈ K := setProj_mem hK_ne hK_closed hK_conv x
  rcases TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto.mp (hsub_liminf hpK_mem) with
    ⟨w, hw_lim, hwΓ⟩
  have hnorm_ev : ∀ᶠ n in atTop,
      ‖x - setProj (Γ (s n)) (hfull.nonempty (s n)) (hclosed (s n)) (hconv (s n)) x‖ ≤
        ‖x - w n‖ := by
    filter_upwards [hwΓ] with n hwn
    exact setProj_norm_le (hfull.nonempty (s n)) (hclosed (s n)) (hconv (s n)) x hwn
  rcases Metric.tendsto_atTop.mp hw_lim 1 zero_lt_one with ⟨Nw, hNw⟩
  rcases Filter.eventually_atTop.mp hnorm_ev with ⟨N₀, hN₀⟩
  let N₁ := max N₀ Nw
  let R := ‖x - pK‖ + 1
  let M := max (max R 0)
    ((Finset.range (N₁ + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N₁)⟩
      (fun n ↦ dist (setProj (Γ (s n)) (hfull.nonempty (s n)) (hclosed (s n)) (hconv (s n)) x) x) +
        1)
  have hy_in_ball : ∀ n : ℕ,
      setProj (Γ (s n)) (hfull.nonempty (s n)) (hclosed (s n)) (hconv (s n)) x ∈
        Metric.closedBall x M := by
    intro n
    rw [Metric.mem_closedBall]
    by_cases hn : N₁ ≤ n
    · have h1 := hN₀ n (le_trans (le_max_left _ _) hn)
      rw [dist_comm, dist_eq_norm]
      have h2 : ‖x - w n‖ ≤ R := by
        have hw_dist : ‖w n - pK‖ < 1 := by
          simpa [dist_eq_norm] using hNw n (le_trans (le_max_right _ _) hn)
        have htri : ‖x - w n‖ ≤ ‖x - pK‖ + ‖pK - w n‖ := by
          simpa using norm_sub_le_norm_sub_add_norm_sub x pK (w n)
        rw [norm_sub_rev pK (w n)] at htri
        linarith
      exact le_trans (le_trans h1 h2) (le_trans (le_max_left _ _) (le_max_left _ _))
    · push Not at hn
      have hmem : n ∈ Finset.range (N₁ + 1) := Finset.mem_range.mpr (by omega)
      have hle := Finset.le_sup'
        (fun k ↦ dist (setProj (Γ (s k)) (hfull.nonempty (s k)) (hclosed (s k)) (hconv (s k)) x) x)
        hmem
      exact le_trans (le_add_of_nonneg_right zero_le_one) (le_trans (by gcongr) (le_max_right _ _))
  refine tendsto_of_subseq_tendsto fun φ hφ_atTop ↦ ?_
  have hstep : ∀ k : ℕ, ∃ m > k, φ k < φ m := by
    intro k
    rcases (tendsto_atTop.mp hφ_atTop (φ k + 1)).exists_forall_of_atTop with ⟨Nφ, hNφ⟩
    refine ⟨max Nφ (k + 1), by omega, ?_⟩
    have := hNφ (max Nφ (k + 1)) (le_max_left _ _)
    omega
  let α : ℕ → ℕ := Nat.rec 0 fun _ prev ↦ (hstep prev).choose
  have hα_mono : StrictMono α := strictMono_nat_of_lt_succ fun k ↦ (hstep (α k)).choose_spec.1
  have hφα_mono : StrictMono (φ ∘ α) := strictMono_nat_of_lt_succ fun k ↦
    (hstep (α k)).choose_spec.2
  rcases (isCompact_closedBall x M).tendsto_subseq (fun k ↦ hy_in_ball (φ (α k))) with
    ⟨z, -, ψ, hψ_mono, hz_lim⟩
  let sub := (φ ∘ α) ∘ ψ
  have hsub_mono : StrictMono sub := hφα_mono.comp hψ_mono
  have hzK : z ∈ K := by
    apply hlimsup_sub
    exact TopologicalSpace.mem_seqSetLimsup_iff_exists_subseq.mpr
      ⟨sub, fun k ↦ setProj (Γ (s (sub k))) (hfull.nonempty (s (sub k)))
          (hclosed (s (sub k))) (hconv (s (sub k))) x,
        hsub_mono, hz_lim, fun k ↦ setProj_mem (hfull.nonempty (s (sub k)))
          (hclosed (s (sub k))) (hconv (s (sub k))) x⟩
  have hz_norm : ‖x - z‖ ≤ ‖x - pK‖ := by
    have hlim1 : Tendsto (fun k ↦
        ‖x - setProj (Γ (s (sub k))) (hfull.nonempty (s (sub k)))
          (hclosed (s (sub k))) (hconv (s (sub k))) x‖) atTop (𝓝 ‖x - z‖) :=
      (tendsto_const_nhds.sub hz_lim).norm
    have hlim2 : Tendsto (fun k ↦ ‖x - w (sub k)‖) atTop (𝓝 ‖x - pK‖) :=
      (tendsto_const_nhds.sub (hw_lim.comp hsub_mono.tendsto_atTop)).norm
    refine le_of_tendsto_of_tendsto hlim1 hlim2 ?_
    filter_upwards [Filter.eventually_atTop.mpr ⟨N₀, fun k hk ↦
      hN₀ (sub k) (le_trans hk (hsub_mono.id_le k))⟩] with k hk
    exact hk
  have hzp : z = pK := setProj_eq_of_norm_le hK_ne hK_closed hK_conv x hzK hz_norm
  rw [hzp] at hz_lim
  exact ⟨α ∘ ψ, hz_lim⟩

private lemma exists_strictMono_subseq_of_lt_tendsto {T : ℝ} {t : Set.Icc (0 : ℝ) T}
    {u : ℕ → Set.Icc (0 : ℝ) T} (hu_lt : ∀ n, (u n).1 < t.1) (hu_lim : Tendsto u atTop (𝓝 t)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ StrictMono (u ∘ φ) := by
  have hu_val : Tendsto (fun n ↦ (u n).1) atTop (𝓝 t.1) :=
    (continuous_subtype_val.tendsto t).comp hu_lim
  have hstep : ∀ k : ℕ, ∃ m > k, (u k).1 < (u m).1 := by
    intro k
    have hev : ∀ᶠ n in atTop, (u k).1 < (u n).1 := hu_val.eventually (lt_mem_nhds (hu_lt k))
    rcases (hev.and (eventually_gt_atTop k)).exists with ⟨m, h1, h2⟩
    exact ⟨m, h2, h1⟩
  let φ : ℕ → ℕ := Nat.rec 0 fun _ prev ↦ (hstep prev).choose
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦ (hstep (φ k)).choose_spec.1
  have huφ_mono : StrictMono (u ∘ φ) := strictMono_nat_of_lt_succ fun k ↦
    Subtype.coe_lt_coe.mp (hstep (φ k)).choose_spec.2
  exact ⟨φ, hφ_mono, huφ_mono⟩

/-- For a $\cadlag$ nonempty closed convex-valued correspondence
$\Gamma : [0, T] \rightrightarrows \mathbb{R}^d$ with nonempty left-limit sets $\vec{\Gamma}_t$,
every nearest-point projection path $y_x(t) = \mathrm{argmin}_{x' \in \Gamma(t)} \|x - x'\|$ is a
càdlàg selection of $\Gamma$. -/
theorem metricProj_isCadlag {d : ℕ} {T : ℝ}
    {Γ : Set.Icc (0 : ℝ) T → Set (EuclideanSpace ℝ (Fin d))}
    (hcad : IsCadlagSetMap Γ) (hconv : ∀ t, Convex ℝ (Γ t))
    (hfull : HasFullDomain Γ) (hfullL : HasFullDomain (leftLimitSetMap Γ))
    (x : EuclideanSpace ℝ (Fin d)) :
    IsCadlag (metricProj Γ (fun t ↦ hcad.1.2.isClosed_apply t) hconv hfull x) := by
  have hclosed : ∀ t, IsClosed (Γ t) := fun t ↦ hcad.1.2.isClosed_apply t
  rw [isCadlag_iff_tendsto]
  refine ⟨fun t _ ↦ ?_, fun t hpos ↦ ?_⟩
  · dsimp only [ContinuousWithinAt]
    rw [Metric.tendsto_nhdsWithin_nhds]
    by_contra! hnot
    rcases hnot with ⟨ε, hε, hseq⟩
    choose u hu_mem hu_dist hu_ge using fun n : ℕ ↦ hseq (1 / ((n : ℝ) + 1)) (by positivity)
    have hu_lim : Tendsto u atTop (𝓝 t) := by
      rw [Metric.tendsto_atTop]
      intro r hr
      rcases exists_nat_gt (1 / r) with ⟨N, hN⟩
      refine ⟨N, fun n hn ↦ lt_trans (hu_dist n) ?_⟩
      rw [div_lt_iff₀ (by positivity)]
      have hN' : 1 < (N : ℝ) * r := (div_lt_iff₀ hr).mp hN
      have hn' : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      nlinarith
    have hlim := tendsto_setProj_of_seqSetLiminf_eq hclosed hconv hfull x (hclosed t) (hconv t)
      (hfull.nonempty t)
      (hcad.1.1.subset_seqSetLiminf (fun n ↦ le_of_lt (Subtype.coe_lt_coe.mp (hu_mem n))) hu_lim)
      (hcad.1.2.seqSetLimsup_subset (fun n ↦ le_of_lt (Subtype.coe_lt_coe.mp (hu_mem n))) hu_lim)
    rcases Metric.tendsto_atTop.mp hlim ε hε with ⟨n, hn⟩
    exact not_lt_of_ge (hu_ge n) (hn n le_rfl)
  · refine ⟨metricProj (leftLimitSetMap Γ) (isClosed_leftLimitSetMap Γ)
      (convex_leftLimitSetMap hconv) hfullL x t, ?_⟩
    rw [Metric.tendsto_nhdsWithin_nhds]
    by_contra! hnot
    rcases hnot with ⟨ε, hε, hseq⟩
    choose u hu_mem hu_dist hu_ge using fun n : ℕ ↦ hseq (1 / ((n : ℝ) + 1)) (by positivity)
    have hu_lim : Tendsto u atTop (𝓝 t) := by
      rw [Metric.tendsto_atTop]
      intro r hr
      rcases exists_nat_gt (1 / r) with ⟨N, hN⟩
      refine ⟨N, fun n hn ↦ lt_trans (hu_dist n) ?_⟩
      rw [div_lt_iff₀ (by positivity)]
      have hN' : 1 < (N : ℝ) * r := (div_lt_iff₀ hr).mp hN
      have hn' : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      nlinarith
    rcases exists_strictMono_subseq_of_lt_tendsto
        (fun n ↦ Subtype.coe_lt_coe.mp (hu_mem n)) hu_lim with
      ⟨φ, hφ_mono, huφ_mono⟩
    have huφ_lim : Tendsto (u ∘ φ) atTop (𝓝 t) := hu_lim.comp hφ_mono.tendsto_atTop
    have hL_eq : leftLimitSetMap Γ t = TopologicalSpace.seqSetLiminf (fun k ↦ Γ ((u ∘ φ) k)) :=
      hcad.2.leftLimitSetMap_eq hpos huφ_mono huφ_lim
    have hlim := tendsto_setProj_of_seqSetLiminf_eq hclosed hconv hfull x
      (isClosed_leftLimitSetMap Γ t) (convex_leftLimitSetMap hconv t) (hfullL.nonempty t)
      hL_eq.subset
      (by rw [← hcad.2 t hpos (u ∘ φ) huφ_mono huφ_lim, ← hL_eq])
    rcases Metric.tendsto_atTop.mp hlim ε hε with ⟨k, hk⟩
    exact not_lt_of_ge (hu_ge (φ k)) (hk k le_rfl)

/-- Under `HasFullDomain (leftLimitSetMap Γ)`, every nearest-point projection path $y_x$ onto a
$\cadlag$ convex-valued correspondence $\Gamma$ belongs to $\mathsf{D}(\Gamma)$. -/
theorem metricProj_mem_cadlagSelections {d : ℕ} {T : ℝ}
    {Γ : Set.Icc (0 : ℝ) T → Set (EuclideanSpace ℝ (Fin d))}
    (hcad : IsCadlagSetMap Γ) (hconv : ∀ t, Convex ℝ (Γ t))
    (hfull : HasFullDomain Γ) (hfullL : HasFullDomain (leftLimitSetMap Γ))
    (x : EuclideanSpace ℝ (Fin d)) :
    metricProj Γ (fun s ↦ hcad.1.2.isClosed_apply s) hconv hfull x ∈ cadlagSelections Γ :=
  ⟨metricProj_isCadlag hcad hconv hfull hfullL x,
    metricProj_mem (fun s ↦ hcad.1.2.isClosed_apply s) hconv hfull x⟩

/-- For all $t \in [0, T]$, the left limit $y_x(t-)$ of the nearest-point projection $y_x$ onto
$\Gamma$ equals the nearest-point projection of $x$ onto $\vec{\Gamma}(t)$ (with both sides equal
to $0$ at $t = 0$). -/
theorem cadlagLeftLim_metricProj {d : ℕ} {T : ℝ}
    {Γ : Set.Icc (0 : ℝ) T → Set (EuclideanSpace ℝ (Fin d))}
    (hcad : IsCadlagSetMap Γ) (hconv : ∀ t, Convex ℝ (Γ t))
    (hfull : HasFullDomain Γ) (hfullL : HasFullDomain (leftLimitSetMap Γ))
    (x : EuclideanSpace ℝ (Fin d)) (t : Set.Icc (0 : ℝ) T) :
    cadlagLeftLim (metricProj Γ (fun s ↦ hcad.1.2.isClosed_apply s) hconv hfull x) t =
      metricProj (leftLimitSetMap Γ) (isClosed_leftLimitSetMap Γ)
        (convex_leftLimitSetMap hconv) hfullL x t := by
  by_cases ht0 : t.1 = 0
  · rw [cadlagLeftLim_zero _ ht0]
    have hmem := metricProj_mem (isClosed_leftLimitSetMap Γ)
      (convex_leftLimitSetMap hconv) hfullL x t
    rw [leftLimitSetMap_zero Γ ht0, Set.mem_singleton_iff] at hmem
    exact hmem.symm
  · have ht : 0 < t.1 := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
    have hclosed : ∀ s, IsClosed (Γ s) := fun s ↦ hcad.1.2.isClosed_apply s
    have hy_cad := metricProj_isCadlag hcad hconv hfull hfullL x
    rcases exists_strictMono_tendsto_of_pos ht with ⟨s, hs_mono, hs_lim⟩
    have hL_eq : leftLimitSetMap Γ t = TopologicalSpace.seqSetLiminf (fun n ↦ Γ (s n)) :=
      hcad.2.leftLimitSetMap_eq ht hs_mono hs_lim
    have hlim1 := tendsto_setProj_of_seqSetLiminf_eq hclosed hconv hfull x
      (isClosed_leftLimitSetMap Γ t) (convex_leftLimitSetMap hconv t) (hfullL.nonempty t)
      hL_eq.subset (by rw [← hcad.2 t ht s hs_mono hs_lim, ← hL_eq])
    have hlim2 : Tendsto (fun n ↦ metricProj Γ hclosed hconv hfull x (s n)) atTop
        (𝓝 (cadlagLeftLim (metricProj Γ hclosed hconv hfull x) t)) :=
      (tendsto_cadlagLeftLim hy_cad ht).comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hs_lim
          (Eventually.of_forall fun n ↦ Subtype.coe_lt_coe.mp
            (lt_of_lt_of_le (Subtype.coe_lt_coe.mpr (hs_mono (Nat.lt_succ_self n)))
              (ge_of_tendsto ((continuous_subtype_val.tendsto t).comp hs_lim)
                (Filter.eventually_atTop.mpr ⟨n + 1, fun m hm ↦
                  Subtype.coe_le_coe.mpr (hs_mono.monotone hm)⟩)))))
    exact tendsto_nhds_unique hlim2 hlim1

/-- Every fiber $\Gamma(t)$ ($t \in [0, T]$) is recovered as the closure of the range of the
metric-projection selections $\{y_x(t) \mid x \in \mathbb{R}^d\}$. -/
theorem eq_closure_range_metricProj {d : ℕ} {T : ℝ}
    {Γ : Set.Icc (0 : ℝ) T → Set (EuclideanSpace ℝ (Fin d))}
    (hcad : IsCadlagSetMap Γ) (hconv : ∀ t, Convex ℝ (Γ t))
    (hfull : HasFullDomain Γ) (t : Set.Icc (0 : ℝ) T) :
    Γ t = closure (Set.range fun x : EuclideanSpace ℝ (Fin d) ↦
      metricProj Γ (fun s ↦ hcad.1.2.isClosed_apply s) hconv hfull x t) := by
  have hclosed : ∀ s, IsClosed (Γ s) := fun s ↦ hcad.1.2.isClosed_apply s
  refine Set.Subset.antisymm (fun x hx ↦ subset_closure ⟨x, ?_⟩)
    ((hclosed t).closure_subset_iff.mpr ?_)
  · symm
    refine metricProj_eq_of_norm_le hclosed hconv hfull x t hx ?_
    simp
  · rintro _ ⟨x, rfl⟩
    exact metricProj_mem hclosed hconv hfull x t

/-- Every left-limit fiber $\vec{\Gamma}(t)$ ($t \in [0, T]$) is recovered as the closure of the
range of $\{y_x(t-) \mid x \in \mathbb{R}^d\}$ over the metric-projection càdlàg selections. -/
theorem leftLimitSetMap_eq_closure_range_metricProj {d : ℕ} {T : ℝ}
    {Γ : Set.Icc (0 : ℝ) T → Set (EuclideanSpace ℝ (Fin d))}
    (hcad : IsCadlagSetMap Γ) (hconv : ∀ t, Convex ℝ (Γ t))
    (hfull : HasFullDomain Γ) (hfullL : HasFullDomain (leftLimitSetMap Γ))
    (t : Set.Icc (0 : ℝ) T) :
    leftLimitSetMap Γ t = closure (Set.range fun x : EuclideanSpace ℝ (Fin d) ↦
      cadlagLeftLim (metricProj Γ (fun s ↦ hcad.1.2.isClosed_apply s) hconv hfull x) t) := by
  refine Set.Subset.antisymm (fun x hx ↦ subset_closure ⟨x, ?_⟩)
    ((isClosed_leftLimitSetMap Γ t).closure_subset_iff.mpr ?_)
  · dsimp only
    rw [cadlagLeftLim_metricProj hcad hconv hfull hfullL x t]
    symm
    refine metricProj_eq_of_norm_le (isClosed_leftLimitSetMap Γ)
      (convex_leftLimitSetMap hconv) hfullL x t hx ?_
    simp
  · rintro _ ⟨x, rfl⟩
    dsimp only
    rw [cadlagLeftLim_metricProj hcad hconv hfull hfullL x t]
    exact metricProj_mem (isClosed_leftLimitSetMap Γ) (convex_leftLimitSetMap hconv) hfullL x t

/-- Proposition 11 càdlàg representation: every $\cadlag$ convex-valued correspondence $\Gamma$
with full domain of $\Gamma$ and $\vec{\Gamma}$ admits a càdlàg representation
$\Gamma(t) = \overline{\{y(t) \mid y \in \mathsf{D}(\Gamma)\}}$ on $[0, T]$. -/
theorem hasCadlagRepresentation_of_isCadlagSetMap {d : ℕ} {T : ℝ}
    {Γ : Set.Icc (0 : ℝ) T → Set (EuclideanSpace ℝ (Fin d))}
    (hcad : IsCadlagSetMap Γ) (hconv : ∀ t, Convex ℝ (Γ t))
    (hfull : HasFullDomain Γ) (hfullL : HasFullDomain (leftLimitSetMap Γ)) :
    HasCadlagRepresentation Γ := by
  intro t
  refine Set.Subset.antisymm ?_ ((hcad.1.2.isClosed_apply t).closure_subset_iff.mpr ?_)
  · rw [eq_closure_range_metricProj hcad hconv hfull t]
    exact closure_mono fun _ ⟨x, hx⟩ ↦
      ⟨_, metricProj_mem_cadlagSelections hcad hconv hfull hfullL x, hx⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact hy.2 t

/-- Proposition 11 left-limit representation: for every $\cadlag$ convex-valued correspondence
$\Gamma$ with full domain of $\Gamma$ and $\vec{\Gamma}$,
$\vec{\Gamma}(t) = \overline{\{y(t-) \mid y \in \mathsf{D}(\Gamma)\}}$ for all $t \in [0, T]$. -/
theorem leftLimitSetMap_eq_closure_cadlagLeftLim_of_isCadlagSetMap {d : ℕ} {T : ℝ}
    {Γ : Set.Icc (0 : ℝ) T → Set (EuclideanSpace ℝ (Fin d))}
    (hcad : IsCadlagSetMap Γ) (hconv : ∀ t, Convex ℝ (Γ t))
    (hfull : HasFullDomain Γ) (hfullL : HasFullDomain (leftLimitSetMap Γ))
    (t : Set.Icc (0 : ℝ) T) :
    leftLimitSetMap Γ t = closure {v | ∃ y ∈ cadlagSelections Γ, cadlagLeftLim y t = v} := by
  refine Set.Subset.antisymm ?_ ((isClosed_leftLimitSetMap Γ t).closure_subset_iff.mpr ?_)
  · rw [leftLimitSetMap_eq_closure_range_metricProj hcad hconv hfull hfullL t]
    exact closure_mono fun _ ⟨x, hx⟩ ↦
      ⟨_, metricProj_mem_cadlagSelections hcad hconv hfull hfullL x, hx⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact cadlagLeftLim_mem_leftLimitSetMap hy t

/-- Left-outer semicontinuity ($\tau_l$-osc) of $\vec{\Gamma}$ on $[0, T]$ whenever $\Gamma$ has
limits from the left ($\lag$). -/
theorem leftLimitSetMap_isTauLOsc {d : ℕ} {T : ℝ}
    {Γ : Set.Icc (0 : ℝ) T → Set (EuclideanSpace ℝ (Fin d))}
    (hlag : HasSetLeftLimits Γ) :
    IsTauLOsc (leftLimitSetMap Γ) := by
  refine IsTauLOsc.of_forall_tendsto_le fun {t s} hle hs_lim {x} hxL {x₀} hx_lim ↦ ?_
  by_cases hconst : ∃ N : ℕ, ∀ n ≥ N, s n = t
  · rcases hconst with ⟨N, hN⟩
    exact isSeqClosed_iff_isClosed.mpr (isClosed_leftLimitSetMap Γ t)
      (fun k ↦ by rw [← hN (k + N) (Nat.le_add_left N k)]; exact hxL (k + N))
      (hx_lim.comp (tendsto_add_atTop_nat N))
  · push Not at hconst
    have ht_pos : 0 < t.1 := by
      refine lt_of_le_of_ne t.2.1 fun h0 ↦ ?_
      rcases hconst 0 with ⟨n, _, hne⟩
      exact hne (Subtype.ext (by linarith [hle n, (s n).2.1]))
    let α : ℕ → ℕ := Nat.rec (hconst 0).choose fun _ prev ↦ (hconst (prev + 1)).choose
    have hα_mono : StrictMono α := strictMono_nat_of_lt_succ fun k ↦
      Nat.lt_of_succ_le (hconst (α k + 1)).choose_spec.1
    have hα_ne : ∀ k, s (α k) ≠ t := fun k ↦ by
      cases k with
      | zero => exact (hconst 0).choose_spec.2
      | succ k => exact (hconst (α k + 1)).choose_spec.2
    have hα_lt : ∀ k, (s (α k)).1 < t.1 := fun k ↦
      lt_of_le_of_ne (hle (α k)) (fun h ↦ hα_ne k (Subtype.ext h))
    rcases exists_strictMono_subseq_of_lt_tendsto hα_lt
        (hs_lim.comp hα_mono.tendsto_atTop) with
      ⟨β, hβ_mono, hsφ_mono⟩
    let φ : ℕ → ℕ := α ∘ β
    have hφ_mono : StrictMono φ := hα_mono.comp hβ_mono
    have hsφ_lim : Tendsto (fun k ↦ s (φ k)) atTop (𝓝 t) :=
      hs_lim.comp hφ_mono.tendsto_atTop
    have hsφ_val : Tendsto (fun k ↦ (s (φ k)).1) atTop (𝓝 t.1) :=
      (continuous_subtype_val.tendsto t).comp hsφ_lim
    have hxφ_lim : Tendsto (fun k ↦ x (φ (k + 1))) atTop (𝓝 x₀) :=
      hx_lim.comp (hφ_mono.tendsto_atTop.comp (tendsto_add_atTop_nat 1))
    have h_approx : ∀ k : ℕ, ∃ u : Set.Icc (0 : ℝ) T, ∃ w ∈ Γ u,
        (s (φ k)).1 < u.1 ∧ u.1 < (s (φ (k + 1))).1 ∧
        dist w (x (φ (k + 1))) < 1 / ((k : ℝ) + 1) := by
      intro k
      have hlt_k : (s (φ k)).1 < (s (φ (k + 1))).1 :=
        Subtype.coe_lt_coe.mp (hsφ_mono (Nat.lt_succ_self k))
      have hpos_k : 0 < (s (φ (k + 1))).1 := lt_of_le_of_lt (s (φ k)).2.1 hlt_k
      have hmem_ball : s (φ (k + 1)) ∈ SetValuedMap.preimage (leftLimitSetMap Γ)
          (Metric.ball (x (φ (k + 1))) (1 / ((k : ℝ) + 1))) :=
        ⟨x (φ (k + 1)), hxL (φ (k + 1)), Metric.mem_ball_self (by positivity)⟩
      rcases exists_Ioo_subset_preimage_of_mem_leftLimitSetMap Metric.isOpen_ball hpos_k
          hmem_ball with ⟨δ, hδ, -, hsub⟩
      let mid : ℝ := max ((s (φ k)).1 + ((s (φ (k + 1))).1 - (s (φ k)).1) / 2)
        ((s (φ (k + 1))).1 - δ / 2)
      have hmid_gt : (s (φ k)).1 < mid := lt_of_lt_of_le (by linarith) (le_max_left _ _)
      have hmid_lt : mid < (s (φ (k + 1))).1 := max_lt (by linarith) (by linarith)
      let uPt : Set.Icc (0 : ℝ) T :=
        ⟨mid, (s (φ k)).2.1.trans hmid_gt.le, hmid_lt.le.trans (s (φ (k + 1))).2.2⟩
      rcases hsub uPt (lt_of_lt_of_le (by linarith) (le_max_right _ _)) hmid_lt with
        ⟨w, hwΓ, hwB⟩
      exact ⟨uPt, w, hwΓ, hmid_gt, hmid_lt, Metric.mem_ball.mp hwB⟩
    choose u w hwΓ hu_gt hu_lt hw_dist using h_approx
    have hu_mono : StrictMono u := strictMono_nat_of_lt_succ fun k ↦
      Subtype.coe_lt_coe.mp ((hu_lt k).trans (hu_gt (k + 1)))
    have hu_lim : Tendsto u atTop (𝓝 t) := by
      rw [tendsto_subtype_rng]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le hsφ_val
        (hsφ_val.comp (tendsto_add_atTop_nat 1))
        (fun k ↦ (hu_gt k).le) (fun k ↦ (hu_lt k).le)
    have hw_lim : Tendsto w atTop (𝓝 x₀) := by
      rw [Metric.tendsto_atTop]
      intro r hr
      rcases Metric.tendsto_atTop.mp hxφ_lim (r / 2) (by positivity) with ⟨K₁, hK₁⟩
      rcases exists_nat_gt (2 / r) with ⟨K₂, hK₂⟩
      refine ⟨max K₁ K₂, fun k hk ↦ ?_⟩
      have h1 : dist (w k) (x (φ (k + 1))) < r / 2 := by
        refine lt_trans (hw_dist k) ?_
        rw [div_lt_iff₀ (by positivity)]
        have hK₂' : 2 < (K₂ : ℝ) * r := (div_lt_iff₀ hr).mp hK₂
        have hk' : (K₂ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (le_trans (le_max_right _ _) hk)
        nlinarith
      have h2 : dist (x (φ (k + 1))) x₀ < r / 2 := hK₁ k (le_trans (le_max_left _ _) hk)
      exact lt_of_le_of_lt (dist_triangle _ _ _) (by linarith)
    have hx₀_sup : x₀ ∈ TopologicalSpace.seqSetLimsup (fun k ↦ Γ (u k)) :=
      TopologicalSpace.mem_seqSetLimsup_iff_exists_subseq.mpr
        ⟨id, w, strictMono_id, hw_lim, hwΓ⟩
    rw [← hlag t ht_pos u hu_mono hu_lim, ← hlag.leftLimitSetMap_eq ht_pos hu_mono hu_lim]
      at hx₀_sup
    exact hx₀_sup

/-- Left-inner semicontinuity ($\tau_l$-isc) of $\vec{\Gamma}$ on $[0, T]$ whenever $\Gamma$ has
limits from the left ($\lag$). Note that $\{0\}$ is isolated in the relative $\tau_l$ topology on
$[0, T]$. -/
theorem leftLimitSetMap_isTauLIsc {d : ℕ} {T : ℝ}
    {Γ : Set.Icc (0 : ℝ) T → Set (EuclideanSpace ℝ (Fin d))}
    (hlag : HasSetLeftLimits Γ) :
    IsTauLIsc (leftLimitSetMap Γ) := by
  intro O hO
  rw [isTauLOpen_iff]
  intro t ht hpos
  rcases ht with ⟨z, hzL, hzO⟩
  rcases Metric.isOpen_iff.mp hO z hzO with ⟨ε, hε, hball⟩
  have ht_mem : t ∈ SetValuedMap.preimage (leftLimitSetMap Γ) (Metric.ball z (ε / 2)) :=
    ⟨z, hzL, Metric.mem_ball_self (by positivity)⟩
  rcases exists_Ioo_subset_preimage_of_mem_leftLimitSetMap Metric.isOpen_ball hpos ht_mem with
    ⟨δ, hδ, -, hsub⟩
  refine ⟨min δ (t.1 / 2), lt_min hδ (by positivity), fun s hs_gt hs_le ↦ ?_⟩
  have hs_gt_δ : t.1 - δ < s.1 := lt_of_le_of_lt (by linarith [min_le_left δ (t.1 / 2)]) hs_gt
  rcases eq_or_lt_of_le hs_le with hs_eq | hs_lt
  · have hst : s = t := Subtype.ext hs_eq
    subst hst
    exact ⟨z, hzL, hzO⟩
  · have hs_pos : 0 < s.1 := by linarith [min_le_right δ (t.1 / 2)]
    rcases exists_strictMono_tendsto_of_pos hs_pos with ⟨r, hr_mono, hr_lim⟩
    have hr_val : Tendsto (fun m ↦ (r m).1) atTop (𝓝 s.1) :=
      (continuous_subtype_val.tendsto s).comp hr_lim
    have hev_r : ∀ᶠ m in atTop, t.1 - δ < (r m).1 ∧ (r m).1 < s.1 :=
      (hr_val.eventually (lt_mem_nhds hs_gt_δ)).and
        (Eventually.of_forall fun m ↦ Subtype.coe_lt_coe.mpr
          (lt_of_lt_of_le (Subtype.coe_lt_coe.mpr (hr_mono (Nat.lt_succ_self m)))
            (ge_of_tendsto (f := fun j ↦ (r j).1) hr_val
              (Filter.eventually_atTop.mpr ⟨m + 1, fun j hj ↦
                Subtype.coe_le_coe.mpr (hr_mono.monotone hj)⟩))))
    rcases hev_r.exists_forall_of_atTop with ⟨M₀, hM₀⟩
    have hw_ex : ∀ m : ℕ, ∃ w : EuclideanSpace ℝ (Fin d),
        w ∈ Γ (r (m + M₀)) ∩ Metric.ball z (ε / 2) := by
      intro m
      have hm_ge := hM₀ (m + M₀) (Nat.le_add_left M₀ m)
      exact hsub (r (m + M₀)) hm_ge.1 (hm_ge.2.trans hs_lt)
    choose w hw_spec using hw_ex
    have hw_ball : ∀ m : ℕ, w m ∈ Metric.closedBall z (ε / 2) := fun m ↦
      Metric.ball_subset_closedBall (hw_spec m).2
    rcases (isCompact_closedBall z (ε / 2)).tendsto_subseq hw_ball with
      ⟨w₀, hw₀_ball, ψ, hψ_mono, hw₀_lim⟩
    let φ : ℕ → ℕ := fun j ↦ ψ j + M₀
    have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun j ↦
      Nat.add_lt_add_right (hψ_mono (Nat.lt_succ_self j)) M₀
    have hw₀L : w₀ ∈ leftLimitSetMap Γ s := by
      rw [hlag.leftLimitSetMap_eq hs_pos (hr_mono.comp hφ_mono)
        (hr_lim.comp hφ_mono.tendsto_atTop)]
      exact TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto.mpr
        ⟨fun j ↦ w (ψ j), hw₀_lim, Eventually.of_forall fun j ↦ (hw_spec (ψ j)).1⟩
    refine ⟨w₀, hw₀L, hball ?_⟩
    rw [Metric.mem_ball]
    have hd := Metric.mem_closedBall.mp hw₀_ball
    linarith

/-- Right-limit existence ($\lad$) on $[0, T)$ of $\vec{\Gamma}$ for every $\cadlag$ correspondence
$\Gamma$ (with $\lim_{s \downarrow t} \vec{\Gamma}(s) = \Gamma(t)$ for all $t \in [0, T)$). -/
theorem leftLimitSetMap_hasSetRightLimits {d : ℕ} {T : ℝ}
    {Γ : Set.Icc (0 : ℝ) T → Set (EuclideanSpace ℝ (Fin d))}
    (hcad : IsCadlagSetMap Γ) :
    HasSetRightLimits (leftLimitSetMap Γ) := by
  intro t hlt s hs_anti hs_lim
  have hs_val : Tendsto (fun n ↦ (s n).1) atTop (𝓝 t.1) :=
    (continuous_subtype_val.tendsto t).comp hs_lim
  have ht_lt_s : ∀ n, t.1 < (s n).1 := fun n ↦
    lt_of_le_of_lt (le_of_tendsto hs_val (Filter.eventually_atTop.mpr ⟨n + 1, fun m hm ↦
      Subtype.coe_le_coe.mpr (hs_anti.antitone hm)⟩))
      (Subtype.coe_lt_coe.mpr (hs_anti (Nat.lt_succ_self n)))
  have h_eq_G : TopologicalSpace.seqSetLiminf (fun n ↦ leftLimitSetMap Γ (s n)) = Γ t ∧
      TopologicalSpace.seqSetLimsup (fun n ↦ leftLimitSetMap Γ (s n)) = Γ t := by
    have h_sup : TopologicalSpace.seqSetLimsup (fun n ↦ leftLimitSetMap Γ (s n)) ⊆ Γ t := by
      intro z hz
      rcases TopologicalSpace.mem_seqSetLimsup_iff_exists_subseq.mp hz with
        ⟨φ, y, hφ_mono, hy_lim, hyL⟩
      have h_approx : ∀ k : ℕ, ∃ u : Set.Icc (0 : ℝ) T, ∃ w ∈ Γ u,
          t.1 < u.1 ∧ u.1 < (s (φ k)).1 ∧ dist w (y k) < 1 / ((k : ℝ) + 1) := by
        intro k
        have hpos_k : 0 < (s (φ k)).1 := lt_of_le_of_lt t.2.1 (ht_lt_s (φ k))
        have hmem_ball : s (φ k) ∈ SetValuedMap.preimage (leftLimitSetMap Γ)
            (Metric.ball (y k) (1 / ((k : ℝ) + 1))) :=
          ⟨y k, hyL k, Metric.mem_ball_self (by positivity)⟩
        rcases exists_Ioo_subset_preimage_of_mem_leftLimitSetMap Metric.isOpen_ball hpos_k
            hmem_ball with ⟨δ, hδ, -, hsub⟩
        let mid : ℝ := max (t.1 + ((s (φ k)).1 - t.1) / 2) ((s (φ k)).1 - δ / 2)
        have hmid_gt : t.1 < mid := lt_of_lt_of_le (by linarith [ht_lt_s (φ k)]) (le_max_left _ _)
        have hmid_lt : mid < (s (φ k)).1 := max_lt (by linarith [ht_lt_s (φ k)]) (by linarith)
        let uPt : Set.Icc (0 : ℝ) T :=
          ⟨mid, t.2.1.trans hmid_gt.le, hmid_lt.le.trans (s (φ k)).2.2⟩
        rcases hsub uPt (lt_of_lt_of_le (by linarith) (le_max_right _ _)) hmid_lt with
          ⟨w, hwΓ, hwB⟩
        exact ⟨uPt, w, hwΓ, hmid_gt, hmid_lt, Metric.mem_ball.mp hwB⟩
      choose u w hwΓ hu_gt hu_lt hw_dist using h_approx
      have hu_lim : Tendsto u atTop (𝓝 t) := by
        rw [tendsto_subtype_rng, Metric.tendsto_nhds]
        intro r hr
        rcases ((hs_val.comp hφ_mono.tendsto_atTop).eventually
          (gt_mem_nhds (lt_add_of_pos_right t.1 hr))).exists_forall_of_atTop with ⟨K, hK⟩
        refine Filter.eventually_atTop.mpr ⟨K, fun k hk ↦ ?_⟩
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr (hu_gt k))]
        have hsk : (s (φ k)).1 < t.1 + r := hK k hk
        linarith [hu_lt k]
      have hw_lim : Tendsto w atTop (𝓝 z) := by
        rw [Metric.tendsto_atTop]
        intro r hr
        rcases Metric.tendsto_atTop.mp hy_lim (r / 2) (by positivity) with ⟨K₁, hK₁⟩
        rcases exists_nat_gt (2 / r) with ⟨K₂, hK₂⟩
        refine ⟨max K₁ K₂, fun k hk ↦ ?_⟩
        have h1 : dist (w k) (y k) < r / 2 := by
          refine lt_trans (hw_dist k) ?_
          rw [div_lt_iff₀ (by positivity)]
          have hK₂' : 2 < (K₂ : ℝ) * r := (div_lt_iff₀ hr).mp hK₂
          have hk' : (K₂ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (le_trans (le_max_right _ _) hk)
          nlinarith
        have h2 : dist (y k) z < r / 2 := hK₁ k (le_trans (le_max_left _ _) hk)
        exact lt_of_le_of_lt (dist_triangle _ _ _) (by linarith)
      exact hcad.1.2.mem_of_tendsto_ge (fun k ↦ (hu_gt k).le) hu_lim hwΓ hw_lim
    have h_sub : Γ t ⊆ TopologicalSpace.seqSetLiminf (fun n ↦ leftLimitSetMap Γ (s n)) := by
      intro z hz
      rw [TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto]
      refine exists_tendsto_of_forall_ball_eventually fun k ↦ ?_
      let r_k : ℝ := 1 / (((k + 1 : ℕ) : ℝ) + 1)
      have hr_k_pos : 0 < r_k := by positivity
      have hr_k_lt : r_k < 1 / ((k : ℝ) + 1) := by
        dsimp only [r_k]
        push_cast
        gcongr
        linarith
      have ht_mem : t ∈ SetValuedMap.preimage Γ (Metric.ball z r_k) :=
        ⟨z, hz, Metric.mem_ball_self hr_k_pos⟩
      rcases isTauROpen_iff.mp (hcad.1.1 _ Metric.isOpen_ball) t ht_mem hlt with
        ⟨δ, hδ, hsub⟩
      rcases (hs_val.eventually (gt_mem_nhds (lt_add_of_pos_right t.1 hδ))).exists_forall_of_atTop
        with ⟨N, hN⟩
      refine ⟨N, fun n hn ↦ ?_⟩
      have hpos_n : 0 < (s n).1 := lt_of_le_of_lt t.2.1 (ht_lt_s n)
      rcases exists_strictMono_tendsto_of_pos hpos_n with ⟨r, hr_mono, hr_lim⟩
      have hr_val : Tendsto (fun m ↦ (r m).1) atTop (𝓝 (s n).1) :=
        (continuous_subtype_val.tendsto (s n)).comp hr_lim
      have hev_r : ∀ᶠ m in atTop, t.1 ≤ (r m).1 ∧ (r m).1 < t.1 + δ :=
        ((hr_val.eventually (lt_mem_nhds (ht_lt_s n))).mono fun _ h ↦ h.le).and
          (hr_val.eventually (gt_mem_nhds (hN n hn)))
      rcases hev_r.exists_forall_of_atTop with ⟨M₀, hM₀⟩
      have hw_ex : ∀ m : ℕ, ∃ w : EuclideanSpace ℝ (Fin d),
          w ∈ Γ (r (m + M₀)) ∩ Metric.ball z r_k := by
        intro m
        exact hsub (r (m + M₀)) (hM₀ (m + M₀) (Nat.le_add_left M₀ m)).1
          (hM₀ (m + M₀) (Nat.le_add_left M₀ m)).2
      choose w hw_spec using hw_ex
      have hw_ball : ∀ m : ℕ, w m ∈ Metric.closedBall z r_k := fun m ↦
        Metric.ball_subset_closedBall (hw_spec m).2
      rcases (isCompact_closedBall z r_k).tendsto_subseq hw_ball with
        ⟨w₀, hw₀_ball, ψ, hψ_mono, hw₀_lim⟩
      refine ⟨w₀, ?_, ?_⟩
      · let φ : ℕ → ℕ := fun j ↦ ψ j + M₀
        have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun j ↦
          Nat.add_lt_add_right (hψ_mono (Nat.lt_succ_self j)) M₀
        rw [hcad.2.leftLimitSetMap_eq hpos_n (hr_mono.comp hφ_mono)
          (hr_lim.comp hφ_mono.tendsto_atTop)]
        exact TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto.mpr
          ⟨fun j ↦ w (ψ j), hw₀_lim, Eventually.of_forall fun j ↦ (hw_spec (ψ j)).1⟩
      · rw [Metric.mem_ball]
        exact lt_of_le_of_lt (Metric.mem_closedBall.mp hw₀_ball) hr_k_lt
    exact ⟨Set.Subset.antisymm
        ((TopologicalSpace.seqSetLiminf_subset_seqSetLimsup _).trans h_sup) h_sub,
      Set.Subset.antisymm h_sup
        (h_sub.trans (TopologicalSpace.seqSetLiminf_subset_seqSetLimsup _))⟩
  exact h_eq_G.1.trans h_eq_G.2.symm

/-- Proposition 11 $\caglad$ regularity: for every $\cadlag$ correspondence
$\Gamma : [0, T] \rightrightarrows \mathbb{R}^d$, its left-limit mapping $\vec{\Gamma}$ is
$\caglad$ (`IsCagladSetMap`) on all of $[0, T]$. -/
theorem leftLimitSetMap_isCaglad {d : ℕ} {T : ℝ}
    {Γ : Set.Icc (0 : ℝ) T → Set (EuclideanSpace ℝ (Fin d))}
    (hcad : IsCadlagSetMap Γ) :
    IsCagladSetMap (leftLimitSetMap Γ) :=
  ⟨⟨leftLimitSetMap_isTauLIsc hcad.2, leftLimitSetMap_isTauLOsc hcad.2⟩,
    leftLimitSetMap_hasSetRightLimits hcad⟩

/-- Bundled closed-convex and $\caglad$ regularity of $\vec{\Gamma}$ on $[0, T]$ for a convex-valued
$\cadlag$ correspondence $\Gamma$. -/
theorem leftLimitSetMap_isCagladOnIoc {d : ℕ} {T : ℝ}
    {Γ : Set.Icc (0 : ℝ) T → Set (EuclideanSpace ℝ (Fin d))}
    (hcad : IsCadlagSetMap Γ) (hconv : ∀ t, Convex ℝ (Γ t)) :
    (∀ t, IsClosed (leftLimitSetMap Γ t) ∧ Convex ℝ (leftLimitSetMap Γ t)) ∧
    IsTauLOsc (leftLimitSetMap Γ) ∧
    HasSetRightLimits (leftLimitSetMap Γ) ∧
    (∀ O : Set (EuclideanSpace ℝ (Fin d)), IsOpen O →
      ∀ t ∈ SetValuedMap.preimage (leftLimitSetMap Γ) O, 0 < t.1 →
        ∃ δ > 0, ∀ s : Set.Icc (0 : ℝ) T, t.1 - δ < s.1 → s.1 ≤ t.1 →
          s ∈ SetValuedMap.preimage (leftLimitSetMap Γ) O) :=
  ⟨fun t ↦ ⟨isClosed_leftLimitSetMap Γ t, convex_leftLimitSetMap hconv t⟩,
    leftLimitSetMap_isTauLOsc hcad.2,
    leftLimitSetMap_hasSetRightLimits hcad,
    fun O hO ↦ isTauLOpen_iff.mp (leftLimitSetMap_isTauLIsc hcad.2 O hO)⟩

end MetricProjectionCadlag

/-! ### Counterexample to Proposition 11 without `HasFullDomain (leftLimitSetMap Γ)` -/

section CounterexampleProp11

/-- Lower endpoint $b(t) = 1 / (1 - t)$ on $[0, 1)$ and $b(1) = 0$ for `counterexampleProp11`. -/
noncomputable def counterexampleProp11LowerBound (t : Set.Icc (0 : ℝ) 1) : ℝ :=
  if t.1 < 1 then 1 / (1 - t.1) else 0

lemma counterexampleProp11LowerBound_nonneg (t : Set.Icc (0 : ℝ) 1) :
    0 ≤ counterexampleProp11LowerBound t := by
  dsimp only [counterexampleProp11LowerBound]
  split_ifs with ht
  · have hpos : 0 < 1 - t.1 := sub_pos.mpr ht
    positivity
  · exact le_rfl

/-- Unbounded dimension-$1$ correspondence $\Gamma : [0, 1] \rightrightarrows \mathbb{R}$ defined by
$\Gamma_t = [1 / (1 - t), \infty)$ for $t \in [0, 1)$ and $\Gamma_1 = [0, \infty)$, refuting
Proposition 11 when `HasFullDomain (leftLimitSetMap Γ)` is omitted. -/
noncomputable def counterexampleProp11 (t : Set.Icc (0 : ℝ) 1) :
    Set (EuclideanSpace ℝ (Fin 1)) :=
  {v | counterexampleProp11LowerBound t ≤ euclideanDim1Equiv.symm v}

lemma mem_counterexampleProp11_iff {t : Set.Icc (0 : ℝ) 1}
    {v : EuclideanSpace ℝ (Fin 1)} :
    v ∈ counterexampleProp11 t ↔ counterexampleProp11LowerBound t ≤ v 0 := Iff.rfl

/-- Every fiber of `counterexampleProp11` is closed. -/
theorem isClosed_counterexampleProp11 (t : Set.Icc (0 : ℝ) 1) :
    IsClosed (counterexampleProp11 t) :=
  isClosed_le continuous_const euclideanDim1Equiv.symm.continuous

/-- Every fiber of `counterexampleProp11` is convex. -/
theorem convex_counterexampleProp11 (t : Set.Icc (0 : ℝ) 1) :
    Convex ℝ (counterexampleProp11 t) :=
  (convex_Ici (counterexampleProp11LowerBound t)).linear_preimage
    euclideanDim1Equiv.symm.toLinearMap

/-- `counterexampleProp11` has full domain on $[0, 1]$. -/
theorem hasFullDomain_counterexampleProp11 : HasFullDomain counterexampleProp11 := by
  rw [hasFullDomain_iff]
  intro t
  refine ⟨euclideanDim1Equiv (counterexampleProp11LowerBound t), ?_⟩
  rw [mem_counterexampleProp11_iff, euclideanDim1Equiv_apply_zero]

/-- `counterexampleProp11` is $\tau_r$-inner-semicontinuous on $[0, 1]$. -/
theorem isTauRIsc_counterexampleProp11 : IsTauRIsc counterexampleProp11 := by
  intro O hO
  rw [isTauROpen_iff]
  intro t ht hlt
  rcases ht with ⟨v, hvΓ, hvO⟩
  rw [mem_counterexampleProp11_iff] at hvΓ
  have hbt : counterexampleProp11LowerBound t = 1 / (1 - t.1) := by
    dsimp only [counterexampleProp11LowerBound]
    exact ite_eq_left_iff.mpr fun h ↦ absurd hlt h
  rw [hbt] at hvΓ
  rcases Metric.isOpen_iff.mp hO v hvO with ⟨ε, hε, hball⟩
  let r : ℝ := v 0 + ε / 2
  have h1t : 0 < 1 - t.1 := sub_pos.mpr hlt
  have hdiv_pos : 0 < 1 / (1 - t.1) := by positivity
  have hr_gt : 1 / (1 - t.1) < r := by
    dsimp only [r]
    linarith
  have hr_pos : 0 < r := lt_trans hdiv_pos hr_gt
  have hinv_lt : 1 / r < 1 - t.1 := by
    rw [div_lt_iff₀ hr_pos]
    have hmul : 1 < r * (1 - t.1) := (div_lt_iff₀ h1t).mp hr_gt
    rw [mul_comm]
    exact hmul
  refine ⟨(1 - 1 / r) - t.1, by linarith, fun s _ hs_lt ↦ ?_⟩
  have hs_lt_one : s.1 < 1 := by
    have : 0 < 1 / r := by positivity
    linarith
  refine ⟨euclideanDim1Equiv r, ?_, hball ?_⟩
  · rw [mem_counterexampleProp11_iff, euclideanDim1Equiv_apply_zero]
    dsimp only [counterexampleProp11LowerBound]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hs_lt_one h]
    have h1s : 0 < 1 - s.1 := sub_pos.mpr hs_lt_one
    rw [div_le_iff₀ h1s]
    have hlt_s : 1 / r < 1 - s.1 := by linarith
    have hmul : 1 < (1 - s.1) * r := (div_lt_iff₀ hr_pos).mp hlt_s
    rw [mul_comm] at hmul
    exact hmul.le
  · rw [Metric.mem_ball, dist_eq_norm]
    have hv_eq : v = euclideanDim1Equiv (v 0) :=
      (euclideanDim1Equiv.apply_symm_apply v).symm
    rw [hv_eq, ← map_sub, euclideanDim1Equiv.norm_map, Real.norm_eq_abs]
    dsimp only [r]
    have hsub : v 0 + ε / 2 - v 0 = ε / 2 := by ring
    rw [hsub, abs_of_pos (by positivity)]
    linarith

/-- `counterexampleProp11` is $\tau_r$-outer-semicontinuous on $[0, 1]$. -/
theorem isTauROsc_counterexampleProp11 : IsTauROsc counterexampleProp11 := by
  refine IsTauROsc.of_forall_tendsto_ge fun {t s} _hge hs_lim {x} hxΓ {x₀} hx_lim ↦ ?_
  rw [mem_counterexampleProp11_iff]
  have hx0_lim : Tendsto (fun n ↦ x n 0) atTop (𝓝 (x₀ 0)) :=
    (euclideanDim1Equiv.symm.continuous.tendsto x₀).comp hx_lim
  by_cases ht : t.1 < 1
  · have hbt : counterexampleProp11LowerBound t = 1 / (1 - t.1) := by
      dsimp only [counterexampleProp11LowerBound]
      exact ite_eq_left_iff.mpr fun h ↦ absurd ht h
    rw [hbt]
    have hs_val : Tendsto (fun n ↦ (s n).1) atTop (𝓝 t.1) :=
      (continuous_subtype_val.tendsto t).comp hs_lim
    have hlim_inv : Tendsto (fun n ↦ 1 / (1 - (s n).1)) atTop (𝓝 (1 / (1 - t.1))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.sub hs_val) (sub_ne_zero.mpr (ne_of_gt ht))
    refine le_of_tendsto_of_tendsto hlim_inv hx0_lim ?_
    filter_upwards [hs_val.eventually (Iio_mem_nhds ht)] with n hsn
    have hbs : counterexampleProp11LowerBound (s n) = 1 / (1 - (s n).1) := by
      dsimp only [counterexampleProp11LowerBound]
      exact ite_eq_left_iff.mpr fun h ↦ absurd hsn h
    rw [← hbs]
    exact hxΓ n
  · have hbt : counterexampleProp11LowerBound t = 0 := by
      dsimp only [counterexampleProp11LowerBound]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h ht
    rw [hbt]
    exact ge_of_tendsto hx0_lim (Eventually.of_forall fun n ↦
      (counterexampleProp11LowerBound_nonneg (s n)).trans (hxΓ n))

private lemma seqSetLimsup_counterexampleProp11_eq_empty_of_lt_tendsto_one
    {s : ℕ → Set.Icc (0 : ℝ) 1} (hs_lt : ∀ n, (s n).1 < 1)
    (hs_lim : Tendsto (fun n ↦ (s n).1) atTop (𝓝 (1 : ℝ))) :
    TopologicalSpace.seqSetLimsup (fun n ↦ counterexampleProp11 (s n)) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro v hv
  rcases TopologicalSpace.mem_seqSetLimsup_iff_exists_subseq.mp hv with
    ⟨φ, y, hφ_mono, hy_lim, hyΓ⟩
  have hy0_lim : Tendsto (fun k ↦ y k 0) atTop (𝓝 (v 0)) :=
    (euclideanDim1Equiv.symm.continuous.tendsto v).comp hy_lim
  let M : ℝ := max (v 0 + 1) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hev1 : ∀ᶠ k in atTop, y k 0 < v 0 + 1 :=
    hy0_lim.eventually (Iio_mem_nhds (lt_add_one (v 0)))
  have hev2 : ∀ᶠ k in atTop, 1 - 1 / M < (s (φ k)).1 :=
    (hs_lim.comp hφ_mono.tendsto_atTop).eventually
      (Ioi_mem_nhds (sub_lt_self 1 (by positivity)))
  rcases (hev1.and hev2).exists with ⟨k, hyk_lt, hsk_gt⟩
  have hyk_ge : 1 / (1 - (s (φ k)).1) ≤ y k 0 := by
    have hm := hyΓ k
    rw [mem_counterexampleProp11_iff] at hm
    dsimp only [counterexampleProp11LowerBound] at hm
    rwa [ite_eq_left_iff.mpr fun h ↦ absurd (hs_lt (φ k)) h] at hm
  have h1s_pos : 0 < 1 - (s (φ k)).1 := sub_pos.mpr (hs_lt (φ k))
  have hM_lt : M < 1 / (1 - (s (φ k)).1) := by
    rw [lt_div_iff₀ h1s_pos]
    have hlt : 1 - (s (φ k)).1 < 1 / M := by linarith
    have hmul : (1 - (s (φ k)).1) * M < 1 := (lt_div_iff₀ hM_pos).mp hlt
    rw [mul_comm]
    exact hmul
  have hv_le_M : v 0 + 1 ≤ M := le_max_left _ _
  linarith

/-- `counterexampleProp11` has sequential left limits ($\lag$) at every $t \in (0, 1]$. -/
theorem hasSetLeftLimits_counterexampleProp11 : HasSetLeftLimits counterexampleProp11 := by
  intro t _ht s hs_mono hs_lim
  have hs_val : Tendsto (fun n ↦ (s n).1) atTop (𝓝 t.1) :=
    (continuous_subtype_val.tendsto t).comp hs_lim
  have hs_lt_t : ∀ n, (s n).1 < t.1 := fun n ↦
    Subtype.coe_lt_coe.mpr (strictMono_lt_of_tendsto hs_mono hs_lim n)
  have hs_lt_one : ∀ n, (s n).1 < 1 := fun n ↦ lt_of_lt_of_le (hs_lt_t n) t.2.2
  by_cases hlt1 : t.1 < 1
  · have hbt : counterexampleProp11LowerBound t = 1 / (1 - t.1) := by
      dsimp only [counterexampleProp11LowerBound]
      exact ite_eq_left_iff.mpr fun h ↦ absurd hlt1 h
    have hsub_inf : counterexampleProp11 t ⊆
        TopologicalSpace.seqSetLiminf (fun n ↦ counterexampleProp11 (s n)) := by
      intro v hv
      rw [mem_counterexampleProp11_iff, hbt] at hv
      refine TopologicalSpace.mem_seqSetLiminf_iff_exists_tendsto.mpr
        ⟨fun _ ↦ v, tendsto_const_nhds, Eventually.of_forall fun n ↦ ?_⟩
      rw [mem_counterexampleProp11_iff]
      dsimp only [counterexampleProp11LowerBound]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (hs_lt_one n) h]
      have hdiv : 1 / (1 - (s n).1) ≤ 1 / (1 - t.1) :=
        div_le_div_of_nonneg_left zero_le_one (sub_pos.mpr hlt1) (by linarith [hs_lt_t n])
      exact hdiv.trans hv
    have hsup_sub : TopologicalSpace.seqSetLimsup (fun n ↦ counterexampleProp11 (s n)) ⊆
        counterexampleProp11 t := by
      intro v hv
      rcases TopologicalSpace.mem_seqSetLimsup_iff_exists_subseq.mp hv with
        ⟨φ, y, hφ_mono, hy_lim, hyΓ⟩
      rw [mem_counterexampleProp11_iff, hbt]
      have hy0_lim : Tendsto (fun k ↦ y k 0) atTop (𝓝 (v 0)) :=
        (euclideanDim1Equiv.symm.continuous.tendsto v).comp hy_lim
      have hinv_lim : Tendsto (fun k ↦ 1 / (1 - (s (φ k)).1)) atTop (𝓝 (1 / (1 - t.1))) :=
        tendsto_const_nhds.div
          (tendsto_const_nhds.sub (hs_val.comp hφ_mono.tendsto_atTop))
          (sub_ne_zero.mpr (ne_of_gt hlt1))
      refine le_of_tendsto_of_tendsto hinv_lim hy0_lim (Eventually.of_forall fun k ↦ ?_)
      have hm := hyΓ k
      rw [mem_counterexampleProp11_iff] at hm
      dsimp only [counterexampleProp11LowerBound] at hm
      rwa [ite_eq_left_iff.mpr fun h ↦ absurd (hs_lt_one (φ k)) h] at hm
    exact Set.Subset.antisymm (TopologicalSpace.seqSetLiminf_subset_seqSetLimsup _)
      (hsup_sub.trans hsub_inf)
  · have ht1 : t.1 = 1 := le_antisymm t.2.2 (not_lt.mp hlt1)
    rw [ht1] at hs_val
    have hemp := seqSetLimsup_counterexampleProp11_eq_empty_of_lt_tendsto_one hs_lt_one hs_val
    rw [hemp]
    exact Set.subset_empty_iff.mp
      (hemp ▸ TopologicalSpace.seqSetLiminf_subset_seqSetLimsup _)

/-- `counterexampleProp11` is a set-valued $\cadlag$ correspondence on $[0, 1]$. -/
theorem isCadlagSetMap_counterexampleProp11 : IsCadlagSetMap counterexampleProp11 :=
  ⟨⟨isTauRIsc_counterexampleProp11, isTauROsc_counterexampleProp11⟩,
    hasSetLeftLimits_counterexampleProp11⟩

/-- At $t = 1$, the left-limit fiber $\vec{\Gamma}_1$ of `counterexampleProp11` is empty because
$\Gamma_s = [1 / (1 - s), \infty)$ escapes to $+\infty$ as $s \nearrow 1$. -/
theorem leftLimitSetMap_counterexampleProp11_one :
    leftLimitSetMap counterexampleProp11 ⟨1, zero_le_one, le_rfl⟩ = ∅ := by
  let onePt : Set.Icc (0 : ℝ) 1 := ⟨1, zero_le_one, le_rfl⟩
  have hpos : 0 < onePt.1 := zero_lt_one
  rcases exists_strictMono_tendsto_of_pos hpos with ⟨s, hs_mono, hs_lim⟩
  rw [hasSetLeftLimits_counterexampleProp11.leftLimitSetMap_eq hpos hs_mono hs_lim]
  have hs_lt : ∀ n, (s n).1 < 1 := fun n ↦
    Subtype.coe_lt_coe.mpr (strictMono_lt_of_tendsto hs_mono hs_lim n)
  have hs_val : Tendsto (fun n ↦ (s n).1) atTop (𝓝 (1 : ℝ)) :=
    (continuous_subtype_val.tendsto onePt).comp hs_lim
  have hemp := seqSetLimsup_counterexampleProp11_eq_empty_of_lt_tendsto_one hs_lt hs_val
  exact Set.subset_empty_iff.mp
    (hemp ▸ TopologicalSpace.seqSetLiminf_subset_seqSetLimsup _)

/-- Refutation of the `vec Γ` nonemptiness conclusion of Proposition 11 without assuming
`HasFullDomain (leftLimitSetMap Γ)`. -/
theorem not_hasFullDomain_leftLimitSetMap_counterexampleProp11 :
    ¬ HasFullDomain (leftLimitSetMap counterexampleProp11) := by
  intro hfullL
  rcases hfullL.nonempty ⟨1, zero_le_one, le_rfl⟩ with ⟨v, hv⟩
  rw [leftLimitSetMap_counterexampleProp11_one] at hv
  exact hv

/-- `counterexampleProp11` fails to admit a càdlàg representation on $[0, 1]$. -/
theorem not_hasCadlagRepresentation_counterexampleProp11 :
    ¬ HasCadlagRepresentation counterexampleProp11 := fun hrep ↦
  not_hasFullDomain_leftLimitSetMap_counterexampleProp11
    (hasFullDomain_leftLimitSetMap_of_hasCadlagRepresentation hrep
      hasFullDomain_counterexampleProp11)

/-- On $[0, 1)$, the metric projection of $0$ onto `counterexampleProp11 t` equals $1 / (1 - t)$. -/
theorem metricProj_counterexampleProp11_zero_of_lt_one {t : Set.Icc (0 : ℝ) 1} (ht : t.1 < 1) :
    metricProj counterexampleProp11 isClosed_counterexampleProp11 convex_counterexampleProp11
      hasFullDomain_counterexampleProp11 0 t =
      euclideanDim1Equiv (1 / (1 - t.1)) := by
  symm
  refine metricProj_eq_of_norm_le isClosed_counterexampleProp11 convex_counterexampleProp11
    hasFullDomain_counterexampleProp11 0 t ?_ ?_
  · rw [mem_counterexampleProp11_iff, euclideanDim1Equiv_apply_zero]
    dsimp only [counterexampleProp11LowerBound]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h]
  · set p := metricProj counterexampleProp11 isClosed_counterexampleProp11
      convex_counterexampleProp11 hasFullDomain_counterexampleProp11 0 t
    have hp : 1 / (1 - t.1) ≤ p 0 := by
      have hm := metricProj_mem isClosed_counterexampleProp11 convex_counterexampleProp11
        hasFullDomain_counterexampleProp11 0 t
      rw [mem_counterexampleProp11_iff] at hm
      dsimp only [counterexampleProp11LowerBound] at hm
      rwa [ite_eq_left_iff.mpr fun h ↦ absurd ht h] at hm
    have hpos : 0 < 1 / (1 - t.1) := div_pos zero_lt_one (sub_pos.mpr ht)
    rw [zero_sub, norm_neg, zero_sub, norm_neg, euclideanDim1Equiv.norm_map, Real.norm_eq_abs,
      abs_of_pos hpos]
    have hp_eq : p = euclideanDim1Equiv (p 0) :=
      (euclideanDim1Equiv.apply_symm_apply p).symm
    rw [hp_eq, euclideanDim1Equiv.norm_map, Real.norm_eq_abs]
    exact hp.trans (le_abs_self (p 0))

/-- Refutation of the metric-projection càdlàg conclusion of Proposition 11 without assuming
`HasFullDomain (leftLimitSetMap Γ)`: the nearest-point projection of $0$ onto
`counterexampleProp11` blows up as $1 / (1 - t)$ at $t = 1$ and is not càdlàg. -/
theorem not_isCadlag_metricProj_counterexampleProp11_zero :
    ¬ IsCadlag (metricProj counterexampleProp11 isClosed_counterexampleProp11
        convex_counterexampleProp11 hasFullDomain_counterexampleProp11 0) := fun hcad ↦ by
  have hmem := cadlagLeftLim_mem_leftLimitSetMap
    ⟨hcad, metricProj_mem isClosed_counterexampleProp11 convex_counterexampleProp11
      hasFullDomain_counterexampleProp11 0⟩ ⟨1, zero_le_one, le_rfl⟩
  rwa [leftLimitSetMap_counterexampleProp11_one] at hmem

end CounterexampleProp11

end Papers.arxiv_2204_04632
