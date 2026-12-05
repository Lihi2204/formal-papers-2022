module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ari-Pekka Perkkiö, Erick Treviño-Aguilar,
   "Michael selections and Castaing representations with cadlag functions", arXiv:2204.04632,
   https://arxiv.org/abs/2204.04632v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Topology.PartitionOfUnity
public import Papers.arxiv_2204_04632.CountableDiscontinuities
public import Papers.arxiv_2204_04632.RepairedNecessity

/-!
# Partition-of-Unity Gluing, $\varepsilon$-Selections, and Càdlàg Michael Selection

This module develops continuous partition-of-unity pasting of local càdlàg selections on $[0, T]$,
proves existence of $\varepsilon$-selections of $\Gamma + \varepsilon \mathbb{B}$ continuous outside
$D_1(\Gamma)$ (Lemma 7), proves the left-persistence regularity lemma for intersections with
selection fattenings (Lemma 8), and establishes the Michael selection theorem for càdlàg functions
continuous on $[0, T] \setminus D_1(\Gamma)$ (Theorem 9).

## Main declarations

- `Papers.arxiv_2204_04632.exists_cadlagSelection_of_local_convex`: continuous
  partition-of-unity gluing of local càdlàg selections into a global càdlàg selection of a
  convex-valued correspondence preserving continuity outside $D_1(\Gamma)$.
- `Papers.arxiv_2204_04632.exists_cadlagSelection_fattening`: existence of càdlàg selections of
  $\Gamma + \varepsilon \mathbb{B}$ continuous on $[0, T] \setminus D_1(\Gamma)$ whenever $\Gamma$
  is convex-valued, $\tau_r$-inner-semicontinuous, and both $\Gamma$ and $\vec{\Gamma}$ have full
  domain (Lemma 7).
- `Papers.arxiv_2204_04632.exists_Ico_mem_inter_fattening`: left-interval persistence for
  $\Gamma(z) \cap (g(z) + \varepsilon \mathbb{B})$ at continuity points $t \in (0, T] \setminus
  D_1(\Gamma)$ (Lemma 8).
- `Papers.arxiv_2204_04632.exists_cadlagSelection_closure`: Michael selection theorem for
  càdlàg functions continuous on $[0, T] \setminus D_1(\Gamma)$ (Theorem 9).

## Source correspondence

- Source file: `MichaelSelections_11feb2022.tex`
  (`arXiv:2204.04632v1`)
- Section 5:
  - Lemma 7: `Papers.arxiv_2204_04632.exists_cadlagSelection_fattening`.
  - Lemma 8: `Papers.arxiv_2204_04632.exists_Ico_mem_inter_fattening`.
  - Theorem 9:
    `Papers.arxiv_2204_04632.exists_cadlagSelection_closure`.

## Formalization Notes

- In Lemma 7, full domain of $\Gamma$ at $t \in D_1(\Gamma) \cup \{0\}$ is
  used in the source proof (`there exists y^r_t \in \Gamma_t since \Gamma has full domain`) and is
  stated explicitly in `Papers.arxiv_2204_04632.exists_cadlagSelection_fattening`.
-/

@[expose] public section

open Filter Set Topology TopologicalSpace

namespace Papers.arxiv_2204_04632

/-! ### Partition-of-unity pasting of local càdlàg selections -/

section PartitionOfUnityPasting

/-- If a convex-valued correspondence $\Psi : [0, T] \rightrightarrows \mathbb{R}^d$ admits around
every $t \in [0, T]$ a Euclidean-open neighborhood $U_t$ and a global càdlàg path $y_t$ that is
continuous outside $D \subseteq [0, T]$ and satisfies $y_t(s) \in \Psi(s)$ for all $s \in U_t$,
then $\Psi$ admits a global càdlàg selection $y \in \mathsf{D}(\Psi)$ continuous on
$[0, T] \setminus D$. -/
theorem exists_cadlagSelection_of_local_convex {d : ℕ} {T : ℝ}
    {Ψ : Set.Icc (0 : ℝ) T → Set (EuclideanSpace ℝ (Fin d))}
    (hconv : ∀ s, Convex ℝ (Ψ s)) {D : Set (Set.Icc (0 : ℝ) T)}
    (U : Set.Icc (0 : ℝ) T → Set (Set.Icc (0 : ℝ) T))
    (hU_open : ∀ t, IsOpen (U t)) (hU_mem : ∀ t, t ∈ U t)
    (yLoc : Set.Icc (0 : ℝ) T → Set.Icc (0 : ℝ) T → EuclideanSpace ℝ (Fin d))
    (hy_cad : ∀ t, IsCadlag (yLoc t))
    (hy_cont : ∀ t, ∀ s ∉ D, ContinuousAt (yLoc t) s)
    (hy_mem : ∀ t, ∀ s ∈ U t, yLoc t s ∈ Ψ s) :
    ∃ y ∈ cadlagSelections Ψ, ∀ s ∉ D, ContinuousAt y s := by
  classical
  rcases PartitionOfUnity.exists_isSubordinate (X := Set.Icc (0 : ℝ) T) (s := Set.univ)
      isClosed_univ U hU_open (fun t _ ↦ Set.mem_iUnion.mpr ⟨t, hU_mem t⟩) with ⟨ρ, hρ_sub⟩
  let y : Set.Icc (0 : ℝ) T → EuclideanSpace ℝ (Fin d) := fun s ↦ ∑ᶠ t, ρ t s • yLoc t s
  have h_eq_finset : ∀ s₀ : Set.Icc (0 : ℝ) T, ∀ᶠ s in 𝓝 s₀,
      y s = ∑ t ∈ ρ.fintsupport s₀, ρ t s • yLoc t s := by
    intro s₀
    filter_upwards [ρ.eventually_fintsupport_subset s₀] with s hs_sub
    dsimp only [y]
    rw [← ρ.sum_finsupport_smul_eq_finsum (fun t s ↦ yLoc t s)]
    refine Finset.sum_subset (fun t ht ↦ hs_sub ((ρ.mem_fintsupport_iff s t).mpr
      (subset_closure ((ρ.mem_finsupport s).mp ht)))) fun t _ ht_not ↦ ?_
    simp only [ρ.mem_finsupport, Function.mem_support, Classical.not_not] at ht_not
    rw [ht_not, zero_smul]
  have hy_sel : ∀ s, y s ∈ Ψ s := by
    intro s
    dsimp only [y]
    rw [← ρ.sum_finsupport_smul_eq_finsum (fun t s ↦ yLoc t s)]
    refine (hconv s).sum_mem (fun t _ ↦ ρ.nonneg t s) (ρ.sum_finsupport (Set.mem_univ s)) ?_
    intro t ht
    have hts : s ∈ tsupport (ρ t) := subset_closure ((ρ.mem_finsupport s).mp ht)
    exact hy_mem t s (hρ_sub t hts)
  have hy_isCadlag : IsCadlag y := by
    rw [isCadlag_iff_tendsto]
    refine ⟨fun s₀ _ ↦ ?_, fun s₀ _ ↦ ?_⟩
    · let yF : Set.Icc (0 : ℝ) T → EuclideanSpace ℝ (Fin d) :=
        fun s ↦ ∑ t ∈ ρ.fintsupport s₀, ρ t s • yLoc t s
      have hyF_cad : IsCadlag yF :=
        isCadlag_finset_sum _ fun t _ ↦ isCadlag_continuous_smul (ρ t).continuous (hy_cad t)
      have hev : y =ᶠ[𝓝[>] s₀] yF := nhdsWithin_le_nhds (h_eq_finset s₀)
      exact (hyF_cad.isRightContinuous s₀).congr_of_eventuallyEq hev (h_eq_finset s₀).self_of_nhds
    · let yF : Set.Icc (0 : ℝ) T → EuclideanSpace ℝ (Fin d) :=
        fun s ↦ ∑ t ∈ ρ.fintsupport s₀, ρ t s • yLoc t s
      have hyF_cad : IsCadlag yF :=
        isCadlag_finset_sum _ fun t _ ↦ isCadlag_continuous_smul (ρ t).continuous (hy_cad t)
      rcases hyF_cad.tendsto_nhdsLT s₀ with ⟨l, hl⟩
      have hev : yF =ᶠ[𝓝[<] s₀] y := nhdsWithin_le_nhds (EventuallyEq.symm (h_eq_finset s₀))
      exact ⟨l, hl.congr' hev⟩
  have hy_cont_out : ∀ s₀ ∉ D, ContinuousAt y s₀ := by
    intro s₀ hs₀
    let yF : Set.Icc (0 : ℝ) T → EuclideanSpace ℝ (Fin d) :=
      fun s ↦ ∑ t ∈ ρ.fintsupport s₀, ρ t s • yLoc t s
    have hyF_cont : ContinuousAt yF s₀ := by
      rw [ContinuousAt]
      dsimp only [yF]
      induction ρ.fintsupport s₀ using Finset.induction_on with
      | empty => simp
      | @insert a S ha ih =>
        simp only [Finset.sum_insert ha]
        exact (((ρ a).continuous.continuousAt.tendsto).smul (hy_cont a s₀ hs₀).tendsto).add ih
    exact hyF_cont.congr (EventuallyEq.symm (h_eq_finset s₀))
  exact ⟨y, ⟨hy_isCadlag, hy_sel⟩, hy_cont_out⟩

end PartitionOfUnityPasting

/-! ### Lemma 7 and Lemma 8 -/

section EpsilonSelectionsAndRegularity

private lemma isCadlag_twoStep {T : ℝ} {E : Type*} [TopologicalSpace E]
    (t₀ : ℝ) (v₁ v₂ : E) :
    IsCadlag (fun s : Set.Icc (0 : ℝ) T ↦ if s.1 < t₀ then v₁ else v₂) := by
  have heq : (fun s : Set.Icc (0 : ℝ) T ↦ if s.1 < t₀ then v₁ else v₂) =
      fun s : Set.Icc (0 : ℝ) T ↦ if 0 ≤ s.1 ∧ s.1 < t₀ then v₁ else v₂ := by
    ext s
    by_cases hs : s.1 < t₀
    · have h1 : 0 ≤ s.1 ∧ s.1 < t₀ := ⟨s.2.1, hs⟩
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hs h), ite_eq_left_iff.mpr (fun h ↦ absurd h1 h)]
    · have h1 : ¬ (0 ≤ s.1 ∧ s.1 < t₀) := fun h ↦ hs h.2
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hs), ite_eq_right_iff.mpr (fun h ↦ absurd h h1)]
  rw [heq]
  exact isCadlag_ite_Ico 0 t₀ v₁ v₂

private lemma continuousAt_twoStep_of_ne {T : ℝ} {E : Type*} [TopologicalSpace E]
    (t₀ : ℝ) (v₁ v₂ : E) {s₀ : Set.Icc (0 : ℝ) T} (hne : s₀.1 ≠ t₀) :
    ContinuousAt (fun s : Set.Icc (0 : ℝ) T ↦ if s.1 < t₀ then v₁ else v₂) s₀ := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hopen : IsOpen {s : Set.Icc (0 : ℝ) T | s.1 < t₀} :=
      isOpen_Iio.preimage continuous_subtype_val
    have hev : (fun s : Set.Icc (0 : ℝ) T ↦ if s.1 < t₀ then v₁ else v₂) =ᶠ[𝓝 s₀]
        fun _ ↦ v₁ :=
      Filter.mem_of_superset (hopen.mem_nhds hlt) fun s hs ↦
        ite_eq_left_iff.mpr (fun h ↦ absurd hs h)
    exact continuousAt_const.congr hev.symm
  · have hopen : IsOpen {s : Set.Icc (0 : ℝ) T | t₀ < s.1} :=
      isOpen_Ioi.preimage continuous_subtype_val
    have hev : (fun s : Set.Icc (0 : ℝ) T ↦ if s.1 < t₀ then v₁ else v₂) =ᶠ[𝓝 s₀]
        fun _ ↦ v₂ :=
      Filter.mem_of_superset (hopen.mem_nhds hgt) fun s hs ↦
        ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt_of_gt hs))
    exact continuousAt_const.congr hev.symm

/-- For every $\varepsilon > 0$, if $\Gamma : [0, T] \rightrightarrows \mathbb{R}^d$ is
convex-valued, $\tau_r$-inner-semicontinuous, and both $\Gamma$ and $\vec{\Gamma}$ have full domain,
then there exists a càdlàg selection $y \in \mathsf{D}(\Gamma + \varepsilon \mathbb{B})$ that is
continuous on $[0, T] \setminus D_1(\Gamma)$. -/
theorem exists_cadlagSelection_fattening {d : ℕ} {T : ℝ}
    {Γ : Set.Icc (0 : ℝ) T → Set (EuclideanSpace ℝ (Fin d))}
    (hconv : ∀ t, Convex ℝ (Γ t)) (hfull : HasFullDomain Γ)
    (hisc : IsTauRIsc Γ) (hfullL : HasFullDomain (leftLimitSetMap Γ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ y ∈ cadlagSelections (fun t ↦ fattening (Γ t) ε),
      ∀ s ∉ discontinuitySet Γ, ContinuousAt y s := by
  classical
  have hloc : ∀ t : Set.Icc (0 : ℝ) T,
      ∃ (U : Set (Set.Icc (0 : ℝ) T)) (y : Set.Icc (0 : ℝ) T → EuclideanSpace ℝ (Fin d)),
        IsOpen U ∧ t ∈ U ∧ IsCadlag y ∧
          (∀ s ∉ discontinuitySet Γ, ContinuousAt y s) ∧
          (∀ s ∈ U, y s ∈ fattening (Γ s) ε) := by
    intro t
    by_cases ht0 : t.1 = 0
    · rcases hfull.nonempty t with ⟨yr, hyr⟩
      have hpre : ∃ δ > 0, ∀ s : Set.Icc (0 : ℝ) T, s.1 < t.1 + δ →
          yr ∈ fattening (Γ s) ε := by
        by_cases hlt : t.1 < T
        · have ht_mem : t ∈ SetValuedMap.preimage Γ (Metric.ball yr ε) :=
            ⟨yr, hyr, Metric.mem_ball_self hε⟩
          rcases isTauROpen_iff.mp (hisc _ Metric.isOpen_ball) t ht_mem hlt with ⟨δ, hδ, hsub⟩
          refine ⟨δ, hδ, fun s hs ↦ ?_⟩
          have hts : t.1 ≤ s.1 := by linarith [s.2.1]
          rcases hsub s hts hs with ⟨w, hwΓ, hwB⟩
          exact mem_fattening_iff.mpr ⟨w, hwΓ, Metric.mem_ball'.mp hwB⟩
        · refine ⟨1, zero_lt_one, fun s _ ↦ ?_⟩
          have hst : s = t := Subtype.ext (by linarith [s.2.1, s.2.2, not_lt.mp hlt])
          subst hst
          exact subset_fattening hε hyr
      rcases hpre with ⟨δ, hδ, hδ_spec⟩
      refine ⟨{s : Set.Icc (0 : ℝ) T | s.1 < t.1 + δ}, fun _ ↦ yr,
        isOpen_Iio.preimage continuous_subtype_val, by simp [hδ], isCadlag_const yr,
        fun _ _ ↦ continuousAt_const, fun s hs ↦ hδ_spec s hs⟩
    · have hpos : 0 < t.1 := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
      by_cases htD : t ∈ discontinuitySet Γ
      · rcases hfull.nonempty t with ⟨yr, hyr⟩
        rcases hfullL.nonempty t with ⟨yl, hyl⟩
        have hleft_ex : ∃ δ₂ > 0, ∀ s : Set.Icc (0 : ℝ) T,
            t.1 - δ₂ < s.1 → s.1 < t.1 → yl ∈ fattening (Γ s) ε := by
          have htL_mem : t ∈ SetValuedMap.preimage (leftLimitSetMap Γ) (Metric.ball yl ε) :=
            ⟨yl, hyl, Metric.mem_ball_self hε⟩
          rcases exists_Ioo_subset_preimage_of_mem_leftLimitSetMap Metric.isOpen_ball hpos htL_mem
            with ⟨δ₂, hδ₂, -, hsub⟩
          refine ⟨δ₂, hδ₂, fun s hs1 hs2 ↦ ?_⟩
          rcases hsub s hs1 hs2 with ⟨w, hwΓ, hwB⟩
          exact mem_fattening_iff.mpr ⟨w, hwΓ, Metric.mem_ball'.mp hwB⟩
        have hright_ex : ∃ δ₁ > 0, ∀ s : Set.Icc (0 : ℝ) T,
            t.1 ≤ s.1 → s.1 < t.1 + δ₁ → yr ∈ fattening (Γ s) ε := by
          by_cases hlt : t.1 < T
          · have htR_mem : t ∈ SetValuedMap.preimage Γ (Metric.ball yr ε) :=
              ⟨yr, hyr, Metric.mem_ball_self hε⟩
            rcases isTauROpen_iff.mp (hisc _ Metric.isOpen_ball) t htR_mem hlt with
              ⟨δ₁, hδ₁, hsub⟩
            refine ⟨δ₁, hδ₁, fun s hs1 hs2 ↦ ?_⟩
            rcases hsub s hs1 hs2 with ⟨w, hwΓ, hwB⟩
            exact mem_fattening_iff.mpr ⟨w, hwΓ, Metric.mem_ball'.mp hwB⟩
          · refine ⟨1, zero_lt_one, fun s hs1 _ ↦ ?_⟩
            have hst : s = t := Subtype.ext (le_antisymm (s.2.2.trans (not_lt.mp hlt)) hs1)
            subst hst
            exact subset_fattening hε hyr
        rcases hleft_ex with ⟨δ₂, hδ₂, hleft⟩
        rcases hright_ex with ⟨δ₁, hδ₁, hright⟩
        refine ⟨{s : Set.Icc (0 : ℝ) T | t.1 - δ₂ < s.1 ∧ s.1 < t.1 + δ₁},
          fun s ↦ if s.1 < t.1 then yl else yr,
          (isOpen_Ioo.preimage continuous_subtype_val),
          ⟨by linarith, by linarith⟩,
          isCadlag_twoStep t.1 yl yr,
          fun s hs ↦ continuousAt_twoStep_of_ne t.1 yl yr (fun hst ↦ hs (Subtype.ext hst ▸ htD)),
          fun s hs ↦ ?_⟩
        dsimp only
        by_cases hslt : s.1 < t.1
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hslt h)]
          exact hleft s hs.1 hslt
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hslt)]
          exact hright s (not_lt.mp hslt) hs.2
      · rcases hfull.nonempty t with ⟨y₀, hy₀⟩
        have ht_mem : t ∈ SetValuedMap.preimage Γ (Metric.ball y₀ ε) :=
          ⟨y₀, hy₀, Metric.mem_ball_self hε⟩
        have hnhds : SetValuedMap.preimage Γ (Metric.ball y₀ ε) ∈ 𝓝 t :=
          preimage_mem_nhds_of_notMem_discontinuitySet hisc Metric.isOpen_ball hpos htD ht_mem
        refine ⟨interior (SetValuedMap.preimage Γ (Metric.ball y₀ ε)), fun _ ↦ y₀,
          isOpen_interior, mem_interior_iff_mem_nhds.mpr hnhds, isCadlag_const y₀,
          fun _ _ ↦ continuousAt_const, fun s hs ↦ ?_⟩
        rcases interior_subset hs with ⟨w, hwΓ, hwB⟩
        exact mem_fattening_iff.mpr ⟨w, hwΓ, Metric.mem_ball'.mp hwB⟩
  choose U yLoc hU_open htU hy_cad hy_cont hy_mem using hloc
  exact exists_cadlagSelection_of_local_convex (fun s ↦ convex_fattening (hconv s) ε)
    U hU_open htU yLoc hy_cad hy_cont hy_mem

/-- Left-interval persistence for intersections with selection fattenings at continuity points: if
$\Gamma$ is $\tau_r$-inner-semicontinuous, $g \in \mathsf{D}(\Gamma + \varepsilon \mathbb{B})$ is
continuous outside $D_1(\Gamma)$, $t \in (0, T] \setminus D_1(\Gamma)$, and
$y \in \Gamma(t) \cap (g(t) + \varepsilon \mathbb{B})$, then for every $\eta > 0$ there exists
$\delta \in (0, t]$ such that $y \in (\Gamma(z) + \eta \mathbb{B}) \cap (g(z) + \varepsilon
\mathbb{B})$ for all $z \in [t - \delta, t) \cap [0, T]$. -/
theorem exists_Ico_mem_inter_fattening {d : ℕ} {T : ℝ}
    {Γ : Set.Icc (0 : ℝ) T → Set (EuclideanSpace ℝ (Fin d))}
    {ε : ℝ} {g : Set.Icc (0 : ℝ) T → EuclideanSpace ℝ (Fin d)}
    (hg_cont : ∀ s ∉ discontinuitySet Γ, ContinuousAt g s)
    {t : Set.Icc (0 : ℝ) T} (ht : 0 < t.1) (htD : t ∉ discontinuitySet Γ)
    {y : EuclideanSpace ℝ (Fin d)} (hyΓ : y ∈ Γ t) (hyg : y ∈ fattening {g t} ε)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, δ ≤ t.1 ∧ ∀ z : Set.Icc (0 : ℝ) T, t.1 - δ ≤ z.1 → z.1 < t.1 →
      y ∈ fattening (Γ z) η ∧ y ∈ fattening {g z} ε := by
  have hdist_lt : dist y (g t) < ε := by
    rcases mem_fattening_iff.mp hyg with ⟨_, rfl, hd⟩
    exact hd
  let ρ : ℝ := (ε - dist y (g t)) / 2
  have hρ : 0 < ρ := by dsimp [ρ]; linarith
  have hg_nhds : ∀ᶠ z in 𝓝 t, dist (g z) (g t) < ρ :=
    Metric.tendsto_nhds.mp (hg_cont t htD).tendsto ρ hρ
  rcases Metric.mem_nhds_iff.mp hg_nhds with ⟨δ₁, hδ₁, hball₁⟩
  have hyL : y ∈ leftLimitSetMap Γ t :=
    subset_leftLimitSetMap_of_notMem_discontinuitySet ht htD hyΓ
  have htL_mem : t ∈ SetValuedMap.preimage (leftLimitSetMap Γ) (Metric.ball y η) :=
    ⟨y, hyL, Metric.mem_ball_self hη⟩
  rcases exists_Ioo_subset_preimage_of_mem_leftLimitSetMap Metric.isOpen_ball ht htL_mem with
    ⟨δ₂, hδ₂, hδ₂_le, hleft⟩
  let δ : ℝ := min (δ₁ / 2) (δ₂ / 2)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_le : δ ≤ t.1 := (min_le_right _ _).trans (by linarith)
  refine ⟨δ, hδ_pos, hδ_le, fun z hz_lo hz_hi ↦ ⟨?_, ?_⟩⟩
  · have hz_gt : t.1 - δ₂ < z.1 := by
      have hle : δ ≤ δ₂ / 2 := min_le_right _ _
      linarith
    rcases hleft z hz_gt hz_hi with ⟨w, hwΓ, hwB⟩
    exact mem_fattening_iff.mpr ⟨w, hwΓ, Metric.mem_ball'.mp hwB⟩
  · have hzd : dist z t < δ₁ := by
      rw [Subtype.dist_eq, Real.dist_eq, abs_of_neg (sub_neg.mpr hz_hi)]
      have hle : δ ≤ δ₁ / 2 := min_le_left _ _
      linarith
    have hgz : dist (g z) (g t) < ρ := hball₁ hzd
    refine mem_fattening_iff.mpr ⟨g z, Set.mem_singleton _, ?_⟩
    have htri : dist y (g z) ≤ dist y (g t) + dist (g t) (g z) := dist_triangle _ _ _
    rw [dist_comm (g t) (g z)] at htri
    dsimp [ρ] at hgz
    linarith

end EpsilonSelectionsAndRegularity

/-! ### Theorem 9: Càdlàg Michael Selection Theorem -/

section CadlagMichaelSelection

/-- Inductive refinement step for càdlàg Michael selections: given a càdlàg selection
$y_k \in \mathsf{D}(\Gamma + \varepsilon_k \mathbb{B})$ continuous outside $D_1(\Gamma)$ with
$\varepsilon_k > 0$, under convex left-oscillation exclusion (`IsNonOscillatingFromLeftOnConvex Γ`)
there exists a càdlàg selection $y_{k+1} \in \mathsf{D}(\Gamma + \varepsilon_{k+1} \mathbb{B})$
continuous outside $D_1(\Gamma)$ such that $y_{k+1}(s) \in y_k(s) + 2 \varepsilon_k \mathbb{B}$
for all $s \in [0, T]$. -/
theorem exists_next_cadlagSelection_fattening {d : ℕ} {T : ℝ}
    {Γ : Set.Icc (0 : ℝ) T → Set (EuclideanSpace ℝ (Fin d))}
    (hconv : ∀ t, Convex ℝ (Γ t)) (hisc : IsTauRIsc Γ)
    (hass : IsNonOscillatingFromLeftOnConvex Γ)
    {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hε₂_le : ε₂ ≤ ε₁)
    {yk : Set.Icc (0 : ℝ) T → EuclideanSpace ℝ (Fin d)}
    (hyk_cad : IsCadlag yk) (hyk_sel : ∀ t, yk t ∈ fattening (Γ t) ε₁)
    (hyk_cont : ∀ s ∉ discontinuitySet Γ, ContinuousAt yk s) :
    ∃ yNext : Set.Icc (0 : ℝ) T → EuclideanSpace ℝ (Fin d),
      IsCadlag yNext ∧
      (∀ s ∉ discontinuitySet Γ, ContinuousAt yNext s) ∧
      (∀ t, yNext t ∈ fattening (Γ t) ε₂) ∧
      (∀ t, yNext t ∈ fattening {yk t} (2 * ε₁)) := by
  classical
  let Γ' : Set.Icc (0 : ℝ) T → Set (EuclideanSpace ℝ (Fin d)) :=
    fun t ↦ Γ t ∩ fattening {yk t} ε₁
  let Ψ : Set.Icc (0 : ℝ) T → Set (EuclideanSpace ℝ (Fin d)) :=
    fun t ↦ fattening (Γ t) ε₂ ∩ fattening {yk t} (2 * ε₁)
  have hΨ_conv : ∀ t, Convex ℝ (Ψ t) := fun t ↦
    (convex_fattening (hconv t) ε₂).inter (convex_fattening (convex_singleton (yk t)) (2 * ε₁))
  have hΓ'_full : HasFullDomain Γ' := by
    rw [hasFullDomain_iff]
    intro t
    rcases mem_fattening_iff.mp (hyk_sel t) with ⟨w, hwΓ, hdist⟩
    refine ⟨w, hwΓ, mem_fattening_iff.mpr ⟨yk t, Set.mem_singleton _, ?_⟩⟩
    rwa [dist_comm]
  have hΓ'_isc : IsTauRIsc Γ' :=
    isTauRIsc_inter_fattening hisc
      (isTauRIsc_singleton_of_isRightContinuous hyk_cad.isRightContinuous) ε₁
  have hloc : ∀ t : Set.Icc (0 : ℝ) T,
      ∃ (U : Set (Set.Icc (0 : ℝ) T)) (y : Set.Icc (0 : ℝ) T → EuclideanSpace ℝ (Fin d)),
        IsOpen U ∧ t ∈ U ∧ IsCadlag y ∧
          (∀ s ∉ discontinuitySet Γ, ContinuousAt y s) ∧
          (∀ s ∈ U, y s ∈ Ψ s) := by
    intro t
    by_cases ht0 : t.1 = 0
    · rcases hΓ'_full.nonempty t with ⟨yr, hyrΓ, hyrk⟩
      let η : ℝ := min (ε₂ / 2) (ε₁ / 2)
      have hη : 0 < η := lt_min (by positivity) (by positivity)
      have hright_ex : ∃ δ > 0, ∀ s : Set.Icc (0 : ℝ) T, s.1 < t.1 + δ → yr ∈ Ψ s := by
        by_cases hlt : t.1 < T
        · have ht_mem : t ∈ SetValuedMap.preimage Γ' (Metric.ball yr η) :=
            ⟨yr, ⟨hyrΓ, hyrk⟩, Metric.mem_ball_self hη⟩
          rcases isTauROpen_iff.mp (hΓ'_isc _ Metric.isOpen_ball) t ht_mem hlt with
            ⟨δ, hδ, hsub⟩
          refine ⟨δ, hδ, fun s hs ↦ ?_⟩
          have hts : t.1 ≤ s.1 := by linarith [s.2.1]
          rcases hsub s hts hs with ⟨w, ⟨hwΓ, hwk⟩, hwB⟩
          have hwk_dist : dist w (yk s) < ε₁ := by
            rcases mem_fattening_iff.mp hwk with ⟨_, rfl, hd⟩
            exact hd
          have hwB_dist : dist w yr < η := Metric.mem_ball.mp hwB
          refine ⟨mem_fattening_iff.mpr ⟨w, hwΓ, ?_⟩,
            mem_fattening_iff.mpr ⟨yk s, Set.mem_singleton _, ?_⟩⟩
          · rw [dist_comm]
            have hη1 : η ≤ ε₂ / 2 := min_le_left _ _
            linarith
          · have htri : dist yr (yk s) ≤ dist yr w + dist w (yk s) := dist_triangle _ _ _
            rw [dist_comm yr w] at htri
            have hη2 : η ≤ ε₁ / 2 := min_le_right _ _
            linarith
        · refine ⟨1, zero_lt_one, fun s _ ↦ ?_⟩
          have hst : s = t := Subtype.ext (by linarith [s.2.1, s.2.2, not_lt.mp hlt])
          subst hst
          exact ⟨subset_fattening hε₂ hyrΓ, fattening_mono Subset.rfl (by linarith) hyrk⟩
      rcases hright_ex with ⟨δ, hδ, hδ_spec⟩
      refine ⟨{s : Set.Icc (0 : ℝ) T | s.1 < t.1 + δ}, fun _ ↦ yr,
        isOpen_Iio.preimage continuous_subtype_val, by simp [hδ], isCadlag_const yr,
        fun _ _ ↦ continuousAt_const, fun s hs ↦ hδ_spec s hs⟩
    · have hpos : 0 < t.1 := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
      by_cases htD : t ∈ discontinuitySet Γ
      · rcases hΓ'_full.nonempty t with ⟨yr, hyrΓ, hyrk⟩
        let η : ℝ := ε₂ / 3
        have hη : 0 < η := by positivity
        let ykL : EuclideanSpace ℝ (Fin d) := cadlagLeftLim yk t
        let O₁ : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball ykL (ε₁ + η)
        have hO₁_open : IsOpen O₁ := Metric.isOpen_ball
        have hO₁_bdd : Bornology.IsBounded O₁ := Metric.isBounded_ball
        have hpre_O₁ : ∃ δ₁ > 0, ∀ s : Set.Icc (0 : ℝ) T,
            t.1 - δ₁ < s.1 → s.1 < t.1 → s ∈ SetValuedMap.preimage Γ O₁ := by
          have hyk_lim : ∀ᶠ s in 𝓝[<] t, dist (yk s) ykL < η :=
            Metric.tendsto_nhds.mp (tendsto_cadlagLeftLim hyk_cad hpos) η hη
          rcases Metric.mem_nhdsWithin_iff.mp hyk_lim with ⟨δ₁, hδ₁, hball₁⟩
          refine ⟨δ₁, hδ₁, fun s hs_gt hs_lt ↦ ?_⟩
          rcases mem_fattening_iff.mp (hyk_sel s) with ⟨w, hwΓ, hdist⟩
          have hys : dist (yk s) ykL < η := hball₁ ⟨by
            rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_of_neg (sub_neg.mpr hs_lt)]
            linarith, Subtype.coe_lt_coe.mp hs_lt⟩
          refine ⟨w, hwΓ, ?_⟩
          rw [Metric.mem_ball]
          have htri : dist w ykL ≤ dist w (yk s) + dist (yk s) ykL := dist_triangle _ _ _
          rw [dist_comm w (yk s)] at htri
          linarith
        rcases hass t hpos O₁ (convex_ball _ _) hO₁_open hO₁_bdd hpre_O₁ with ⟨yl, hyl⟩
        have hyl_ball : t ∈ SetValuedMap.preimage (leftLimitSetMap (fun s ↦ Γ s ∩ O₁))
            (Metric.ball yl η) :=
          ⟨yl, hyl, Metric.mem_ball_self hη⟩
        rcases exists_Ioo_subset_preimage_of_mem_leftLimitSetMap Metric.isOpen_ball hpos hyl_ball
          with ⟨δ₂a, hδ₂a, -, hsub_a⟩
        have hyk_lim2 : ∀ᶠ s in 𝓝[<] t, dist (yk s) ykL < η :=
          Metric.tendsto_nhds.mp (tendsto_cadlagLeftLim hyk_cad hpos) η hη
        rcases Metric.mem_nhdsWithin_iff.mp hyk_lim2 with ⟨δ₂b, hδ₂b, hball₂⟩
        let δ₂ : ℝ := min δ₂a δ₂b
        have hδ₂ : 0 < δ₂ := lt_min hδ₂a hδ₂b
        have hleft : ∀ s : Set.Icc (0 : ℝ) T, t.1 - δ₂ < s.1 → s.1 < t.1 → yl ∈ Ψ s := by
          intro s hs_gt hs_lt
          have hs_a : t.1 - δ₂a < s.1 := lt_of_le_of_lt (by linarith [min_le_left δ₂a δ₂b]) hs_gt
          have hs_b : t.1 - δ₂b < s.1 := lt_of_le_of_lt (by linarith [min_le_right δ₂a δ₂b]) hs_gt
          rcases hsub_a s hs_a hs_lt with ⟨w, ⟨hwΓ, hwO₁⟩, hwB⟩
          have hys : dist (yk s) ykL < η := hball₂ ⟨by
            rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_of_neg (sub_neg.mpr hs_lt)]
            linarith, Subtype.coe_lt_coe.mp hs_lt⟩
          have hwO₁_dist : dist w ykL < ε₁ + η := Metric.mem_ball.mp hwO₁
          have hwB_dist : dist w yl < η := Metric.mem_ball.mp hwB
          refine ⟨mem_fattening_iff.mpr ⟨w, hwΓ, ?_⟩,
            mem_fattening_iff.mpr ⟨yk s, Set.mem_singleton _, ?_⟩⟩
          · rw [dist_comm]
            dsimp [η] at hwB_dist ⊢
            linarith
          · have htri : dist yl (yk s) ≤ dist yl w + dist w ykL + dist ykL (yk s) := by
              calc dist yl (yk s) ≤ dist yl ykL + dist ykL (yk s) := dist_triangle _ _ _
              _ ≤ (dist yl w + dist w ykL) + dist ykL (yk s) := by gcongr; exact dist_triangle _ _ _
            rw [dist_comm yl w, dist_comm ykL (yk s)] at htri
            dsimp [η] at hwB_dist hwO₁_dist hys
            linarith
        have hright_ex : ∃ δ₃ > 0, ∀ s : Set.Icc (0 : ℝ) T,
            t.1 ≤ s.1 → s.1 < t.1 + δ₃ → yr ∈ Ψ s := by
          by_cases hlt : t.1 < T
          · have ht_mem : t ∈ SetValuedMap.preimage Γ' (Metric.ball yr η) :=
              ⟨yr, ⟨hyrΓ, hyrk⟩, Metric.mem_ball_self hη⟩
            rcases isTauROpen_iff.mp (hΓ'_isc _ Metric.isOpen_ball) t ht_mem hlt with
              ⟨δ₃, hδ₃, hsub⟩
            refine ⟨δ₃, hδ₃, fun s hs1 hs2 ↦ ?_⟩
            rcases hsub s hs1 hs2 with ⟨w, ⟨hwΓ, hwk⟩, hwB⟩
            have hwk_dist : dist w (yk s) < ε₁ := by
              rcases mem_fattening_iff.mp hwk with ⟨_, rfl, hd⟩
              exact hd
            have hwB_dist : dist w yr < η := Metric.mem_ball.mp hwB
            refine ⟨mem_fattening_iff.mpr ⟨w, hwΓ, ?_⟩,
              mem_fattening_iff.mpr ⟨yk s, Set.mem_singleton _, ?_⟩⟩
            · rw [dist_comm]
              dsimp [η] at hwB_dist ⊢
              linarith
            · have htri : dist yr (yk s) ≤ dist yr w + dist w (yk s) := dist_triangle _ _ _
              rw [dist_comm yr w] at htri
              dsimp [η] at hwB_dist
              linarith
          · refine ⟨1, zero_lt_one, fun s hs1 _ ↦ ?_⟩
            have hst : s = t := Subtype.ext (le_antisymm (s.2.2.trans (not_lt.mp hlt)) hs1)
            subst hst
            exact ⟨subset_fattening hε₂ hyrΓ, fattening_mono Subset.rfl (by linarith) hyrk⟩
        rcases hright_ex with ⟨δ₃, hδ₃, hright⟩
        refine ⟨{s : Set.Icc (0 : ℝ) T | t.1 - δ₂ < s.1 ∧ s.1 < t.1 + δ₃},
          fun s ↦ if s.1 < t.1 then yl else yr,
          (isOpen_Ioo.preimage continuous_subtype_val),
          ⟨by linarith, by linarith⟩,
          isCadlag_twoStep t.1 yl yr,
          fun s hs ↦ continuousAt_twoStep_of_ne t.1 yl yr (fun hst ↦ hs (Subtype.ext hst ▸ htD)),
          fun s hs ↦ ?_⟩
        dsimp only
        by_cases hslt : s.1 < t.1
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hslt h)]
          exact hleft s hs.1 hslt
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hslt)]
          exact hright s (not_lt.mp hslt) hs.2
      · rcases hΓ'_full.nonempty t with ⟨yt, hytΓ, hytk⟩
        let η : ℝ := ε₂ / 2
        have hη : 0 < η := by positivity
        rcases exists_Ico_mem_inter_fattening hyk_cont hpos htD hytΓ hytk hη with
          ⟨δ₁, hδ₁, -, hleft⟩
        have hright_ex : ∃ δ₂ > 0, ∀ s : Set.Icc (0 : ℝ) T,
            t.1 ≤ s.1 → s.1 < t.1 + δ₂ → yt ∈ Ψ s := by
          by_cases hlt : t.1 < T
          · have ht_mem : t ∈ SetValuedMap.preimage Γ' (Metric.ball yt η) :=
              ⟨yt, ⟨hytΓ, hytk⟩, Metric.mem_ball_self hη⟩
            rcases isTauROpen_iff.mp (hΓ'_isc _ Metric.isOpen_ball) t ht_mem hlt with
              ⟨δ₂, hδ₂, hsub⟩
            refine ⟨δ₂, hδ₂, fun s hs1 hs2 ↦ ?_⟩
            rcases hsub s hs1 hs2 with ⟨w, ⟨hwΓ, hwk⟩, hwB⟩
            have hwk_dist : dist w (yk s) < ε₁ := by
              rcases mem_fattening_iff.mp hwk with ⟨_, rfl, hd⟩
              exact hd
            have hwB_dist : dist w yt < η := Metric.mem_ball.mp hwB
            refine ⟨mem_fattening_iff.mpr ⟨w, hwΓ, ?_⟩,
              mem_fattening_iff.mpr ⟨yk s, Set.mem_singleton _, ?_⟩⟩
            · rw [dist_comm]
              dsimp [η] at hwB_dist ⊢
              linarith
            · have htri : dist yt (yk s) ≤ dist yt w + dist w (yk s) := dist_triangle _ _ _
              rw [dist_comm yt w] at htri
              dsimp [η] at hwB_dist
              linarith
          · refine ⟨1, zero_lt_one, fun s hs1 _ ↦ ?_⟩
            have hst : s = t := Subtype.ext (le_antisymm (s.2.2.trans (not_lt.mp hlt)) hs1)
            subst hst
            exact ⟨subset_fattening hε₂ hytΓ, fattening_mono Subset.rfl (by linarith) hytk⟩
        rcases hright_ex with ⟨δ₂, hδ₂, hright⟩
        refine ⟨{s : Set.Icc (0 : ℝ) T | t.1 - δ₁ < s.1 ∧ s.1 < t.1 + δ₂}, fun _ ↦ yt,
          (isOpen_Ioo.preimage continuous_subtype_val),
          ⟨by linarith, by linarith⟩,
          isCadlag_const yt,
          fun _ _ ↦ continuousAt_const,
          fun s hs ↦ ?_⟩
        rcases lt_or_ge s.1 t.1 with hslt | hsge
        · rcases hleft s hs.1.le hslt with ⟨h1, h2⟩
          exact ⟨fattening_mono Subset.rfl (by dsimp [η]; linarith) h1,
            fattening_mono Subset.rfl (by linarith) h2⟩
        · exact hright s hsge hs.2
  choose U yLoc hU_open htU hy_cad hy_cont hy_mem using hloc
  rcases exists_cadlagSelection_of_local_convex hΨ_conv U hU_open htU yLoc hy_cad hy_cont hy_mem
    with ⟨yNext, ⟨hyNext_cad, hyNext_sel⟩, hyNext_cont⟩
  exact ⟨yNext, hyNext_cad, hyNext_cont, fun t ↦ (hyNext_sel t).1, fun t ↦ (hyNext_sel t).2⟩

/-- Michael selection theorem for càdlàg functions: if
$\Gamma : [0, T] \rightrightarrows \mathbb{R}^d$ is $\tau_r$-inner-semicontinuous, convex-valued,
has full domain, $\vec{\Gamma}$ has full domain, and convex left-oscillation exclusion
(`IsNonOscillatingFromLeftOnConvex Γ`, in particular `IsNonOscillatingFromLeft Γ`)
holds, then there exists a càdlàg selection $y \in \mathsf{D}(\overline{\Gamma})$ that is
continuous on $[0, T] \setminus D_1(\Gamma)$. -/
theorem exists_cadlagSelection_closure {d : ℕ} {T : ℝ}
    {Γ : Set.Icc (0 : ℝ) T → Set (EuclideanSpace ℝ (Fin d))}
    (hconv : ∀ t, Convex ℝ (Γ t)) (hfull : HasFullDomain Γ)
    (hisc : IsTauRIsc Γ) (hfullL : HasFullDomain (leftLimitSetMap Γ))
    (hass : IsNonOscillatingFromLeftOnConvex Γ) :
    ∃ y ∈ cadlagSelections (fun t ↦ closure (Γ t)),
      ∀ s ∉ discontinuitySet Γ, ContinuousAt y s := by
  classical
  let ε : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ k
  have hε_pos : ∀ k, 0 < ε k := fun k ↦ pow_pos (by norm_num) k
  have hε_step : ∀ k, ε (k + 1) ≤ ε k := fun k ↦
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ k)
  have h0 : ∃ y₀ : Set.Icc (0 : ℝ) T → EuclideanSpace ℝ (Fin d),
      IsCadlag y₀ ∧ (∀ s ∉ discontinuitySet Γ, ContinuousAt y₀ s) ∧
        ∀ t, y₀ t ∈ fattening (Γ t) (ε 0) := by
    rcases exists_cadlagSelection_fattening hconv hfull hisc hfullL (hε_pos 0) with
      ⟨y₀, ⟨hy₀_cad, hy₀_sel⟩, hy₀_cont⟩
    exact ⟨y₀, hy₀_cad, hy₀_cont, hy₀_sel⟩
  let Inv : ℕ → Type := fun k ↦
    {y : Set.Icc (0 : ℝ) T → EuclideanSpace ℝ (Fin d) //
      IsCadlag y ∧ (∀ s ∉ discontinuitySet Γ, ContinuousAt y s) ∧
        ∀ t, y t ∈ fattening (Γ t) (ε k)}
  let ySeq : ∀ k : ℕ, Inv k :=
    Nat.rec ⟨h0.choose, h0.choose_spec.1, h0.choose_spec.2.1, h0.choose_spec.2.2⟩ fun k prev ↦ by
      have hex := exists_next_cadlagSelection_fattening hconv hisc hass (hε_pos k) (hε_pos (k + 1))
        (hε_step k) prev.2.1 prev.2.2.2 prev.2.2.1
      exact ⟨hex.choose, hex.choose_spec.1, hex.choose_spec.2.1, hex.choose_spec.2.2.1⟩
  have hclose_step : ∀ k t, dist ((ySeq (k + 1)).1 t) ((ySeq k).1 t) < 2 * ε k := by
    intro k t
    have hex := (exists_next_cadlagSelection_fattening hconv hisc hass (hε_pos k) (hε_pos (k + 1))
      (hε_step k) (ySeq k).2.1 (ySeq k).2.2.2 (ySeq k).2.2.1).choose_spec.2.2.2 t
    rcases mem_fattening_iff.mp hex with ⟨_, rfl, hd⟩
    exact hd
  have hcauchy : ∀ t, CauchySeq (fun k ↦ (ySeq k).1 t) := by
    intro t
    refine cauchySeq_of_le_geometric (1 / 2) 2 (by norm_num) fun k ↦ ?_
    rw [dist_comm]
    have hlt := hclose_step k t
    dsimp [ε] at hlt
    linarith
  let y : Set.Icc (0 : ℝ) T → EuclideanSpace ℝ (Fin d) :=
    fun t ↦ limUnder atTop (fun k ↦ (ySeq k).1 t)
  have htendsto : ∀ t, Tendsto (fun k ↦ (ySeq k).1 t) atTop (𝓝 (y t)) := fun t ↦
    tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (hcauchy t))
  have hbound : ∀ k t, dist ((ySeq k).1 t) (y t) ≤ 4 * ε k := by
    intro k t
    have hle := dist_le_of_le_geometric_of_tendsto (1 / 2) 2 (by norm_num)
      (fun n ↦ by rw [dist_comm]; exact (hclose_step n t).le) (htendsto t) k
    have hsimp : 2 * (1 / 2 : ℝ) ^ k / (1 - 1 / 2) = 4 * ε k := by
      dsimp [ε]
      ring
    linarith
  have hunif : TendstoUniformly (fun k ↦ (ySeq k).1) y atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro δ hδ
    have ht0 : Tendsto (fun k ↦ 4 * ε k) atTop (𝓝 0) := by
      have hpow : Tendsto ε atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa using hpow.const_mul 4
    filter_upwards [ht0.eventually (gt_mem_nhds hδ)] with k hk t
    rw [dist_comm]
    exact lt_of_le_of_lt (hbound k t) hk
  have hy_cad : IsCadlag y :=
    isCadlag_of_tendstoUniformly (fun k ↦ (ySeq k).2.1) hunif
  have hy_cont : ∀ s ∉ discontinuitySet Γ, ContinuousAt y s := by
    intro s hs
    rw [Metric.continuousAt_iff]
    intro δ hδ
    have ht0 : Tendsto (fun k ↦ 4 * ε k) atTop (𝓝 0) := by
      have hpow : Tendsto ε atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa using hpow.const_mul 4
    rcases (ht0.eventually (gt_mem_nhds (div_pos hδ (by norm_num : (0 : ℝ) < 3)))).exists with
      ⟨N, hN⟩
    rcases Metric.continuousAt_iff.mp ((ySeq N).2.2.1 s hs) (δ / 3) (by positivity) with
      ⟨r, hr, hball⟩
    refine ⟨r, hr, fun z hz ↦ ?_⟩
    have h1 : dist (y z) ((ySeq N).1 z) ≤ 4 * ε N := by
      rw [dist_comm]; exact hbound N z
    have h2 : dist ((ySeq N).1 z) ((ySeq N).1 s) < δ / 3 := hball hz
    have h3 : dist ((ySeq N).1 s) (y s) ≤ 4 * ε N := hbound N s
    have htri : dist (y z) (y s) ≤
        dist (y z) ((ySeq N).1 z) + dist ((ySeq N).1 z) ((ySeq N).1 s) +
          dist ((ySeq N).1 s) (y s) :=
      calc dist (y z) (y s) ≤ dist (y z) ((ySeq N).1 s) + dist ((ySeq N).1 s) (y s) :=
            dist_triangle _ _ _
      _ ≤ dist (y z) ((ySeq N).1 z) + dist ((ySeq N).1 z) ((ySeq N).1 s) +
            dist ((ySeq N).1 s) (y s) := by gcongr; exact dist_triangle _ _ _
    linarith
  have hy_cl : ∀ t, y t ∈ closure (Γ t) := by
    intro t
    rw [Metric.mem_closure_iff]
    intro δ hδ
    have ht0 : Tendsto ε atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hdist0 : Tendsto (fun k ↦ dist ((ySeq k).1 t) (y t)) atTop (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.mp (htendsto t)
    rcases ((ht0.eventually (gt_mem_nhds (half_pos hδ))).and
      (hdist0.eventually (gt_mem_nhds (half_pos hδ)))).exists with ⟨k, hkε, hkd⟩
    rcases mem_fattening_iff.mp ((ySeq k).2.2.2 t) with ⟨w, hwΓ, hwk⟩
    refine ⟨w, hwΓ, ?_⟩
    have htri : dist (y t) w ≤ dist (y t) ((ySeq k).1 t) + dist ((ySeq k).1 t) w :=
      dist_triangle _ _ _
    rw [dist_comm (y t) ((ySeq k).1 t)] at htri
    linarith
  exact ⟨y, ⟨hy_cad, hy_cl⟩, hy_cont⟩

end CadlagMichaelSelection

end Papers.arxiv_2204_04632
