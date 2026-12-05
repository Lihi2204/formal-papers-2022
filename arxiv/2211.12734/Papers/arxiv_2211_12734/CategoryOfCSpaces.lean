module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Z. Lyu, X. Xie, H. Kou, "A note on the
   category of c-spaces", arXiv:2211.12734, https://arxiv.org/abs/2211.12734, DOI:
   https://doi.org/10.46298/entics.10362. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_12734.DirectedCone

/-!
# Section 3 (Part IIb): Claim 2, Theorem 3.1, and Corollary 3.3

This module completes the formalization of Section 3 ("The category of c-spaces") of Z. Lyu,
X. Xie, and H. Kou, *A Note on the Category of c-spaces* (`arXiv:2211.12734v2`):

- **Claim 2** (`claim2_directedConverges_of_isLUB`, `claim2_isDSpace_of_exponential_topology`,
  `scott_eq_of_isDirectedSpace_exponential_topology`):
  using the $c$-space `DirectedCone D` $= D \cup \{\infty\}$ and Corollary 2.9, every nonempty
  directed family $(g_i)_{i \in D}$ in $[\mathbb{Z}^- \to \mathbb{Z}^-]_\tau$ converges to its
  pointwise supremum $g = \bigvee^{\uparrow}_{i \in D} g_i$, so
  $[\mathbb{Z}^- \to \mathbb{Z}^-]_\tau$ is a $d$-space and (by Lemma 2.7) $\tau$ coincides with
  the Scott topology on $[\mathbb{Z}^- \to \mathbb{Z}^-]$.
- **Theorem 3.1** (`thm3_1_not_nonempty_exponentialObject_nonposInt_cSpaceCat`,
  `thm3_1_cSpaceCat_not_cartesianClosed`):
  in `CSpaceCat.{u}` (for any universe `u` and any `CartesianMonoidalCategory` structure),
  $\mathbb{Z}^-$ does not admit an exponential object, so $\mathbf{CS}$ is not cartesian closed.
- **Corollary 3.3** (`cor3_3_not_nonempty_exponentialObject_nonposInt_lfcSpaceCat`,
  `cor3_3_lfcSpaceCat_not_cartesianClosed`):
  in `LFCSpaceCat.{u}` (for any universe `u` and any `CartesianMonoidalCategory` structure),
  $\mathbb{Z}^-$ does not admit an exponential object, so $\mathbf{LFC}$ is not cartesian closed.
- **Intended-domain non-vacuity witnesses** (`directedCone_nat_nonvacuity`,
  `exponentialObject_directedTopCat_nonposInt_nonempty`): concrete nontrivial witnesses verifying
  that `DirectedCone` and `ExponentialObject` (on $\mathbb{Z}^-$ in `DirectedTopCat.{u}`) are
  jointly inhabited on non-degenerate spaces.
-/

public section

namespace Papers.arxiv_2211_12734

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open Order Set Topology TopologicalSpace

universe u

/-! ### Proof of Theorem 3.1 — Claim 2: $[\mathbb{Z}^- \to \mathbb{Z}^-]_\tau$ Is a $d$-Space -/

/-- **Claim 2, Convergence Step (Section 3, Proof of Theorem 3.1)**:
For any topology `τ` on $[\mathbb{Z}^- \to \mathbb{Z}^-]$ satisfying
`IsCSpaceExponentialTopology τ` and any nonempty directed subset
`D ⊆ C(NonposInt, NonposInt)` with least upper bound `g`, `D` directed-converges to `g` in
$[\mathbb{Z}^- \to \mathbb{Z}^-]_\tau$. -/
theorem claim2_directedConverges_of_isLUB {τ : TopologicalSpace C(NonposInt, NonposInt)}
    (hτ : IsCSpaceExponentialTopology τ) {D : Set C(NonposInt, NonposInt)}
    (hDne : D.Nonempty) (hDdir : DirectedOn (· ≤ ·) D) {g : C(NonposInt, NonposInt)}
    (hg : IsLUB D g) :
    @DirectedConverges C(NonposInt, NonposInt) τ D g := by
  let : TopologicalSpace C(NonposInt, NonposInt) := τ
  have hDdir_τ : @IsDirectedSet C(NonposInt, NonposInt) τ D := by
    refine ⟨hDne, fun a ha b hb ↦ ?_⟩
    obtain ⟨c, hc, hac, hbc⟩ := hDdir a ha b hb
    exact ⟨c, hc, (claim1_specializes_iff_le hτ a c).mpr hac,
      (claim1_specializes_iff_le hτ b c).mpr hbc⟩
  by_cases hgD : g ∈ D
  · exact ⟨hDdir_τ, fun U _ hgU ↦ ⟨g, hgD, hgU⟩⟩
  · have : Nonempty D := hDne.to_subtype
    have hIdir : Directed (· ≤ ·) (id : D → D) := by
      rintro ⟨a, ha⟩ ⟨b, hb⟩
      obtain ⟨c, hc, hac, hbc⟩ := hDdir a ha b hb
      exact ⟨⟨c, hc⟩, hac, hbc⟩
    have hNoMax : ∀ i : D, ∃ j : D, ¬ (j ≤ i) := by
      intro ⟨d, hdD⟩
      by_contra! hall
      have hgle : g ≤ d := hg.2 fun d' hd'D ↦ hall ⟨d', hd'D⟩
      have hdg : d ≤ g := hg.1 hdD
      exact hgD (le_antisymm hgle hdg ▸ hdD)
    let tY : TopologicalSpace (DirectedCone D) := DirectedCone.topologicalSpace hIdir
    have hT0_Y : @T0Space (DirectedCone D) tY := DirectedCone.t0Space hIdir hNoMax
    have hCS_Y : @IsCSpace (DirectedCone D) tY := DirectedCone.isCSpace hIdir
    let bar_f : DirectedCone D → C(NonposInt, NonposInt) :=
      DirectedCone.mapTopCoe g (fun i : D ↦ i.1)
    have hf_cont : @Continuous (DirectedCone D × NonposInt) NonposInt
        (@instTopologicalSpaceProd _ _ tY _) _ (fun p ↦ bar_f p.1 p.2) := by
      let : TopologicalSpace (DirectedCone D) := tY
      rw [cor2_9_continuous_iff_separatelyContinuous_of_isCSpace]
      refine ⟨fun x ↦ ?_, fun y ↦ (bar_f y).continuous⟩
      rw [continuous_def]
      intro V hV
      rw [NonposInt.isOpen_iff_isUpperSet] at hV
      rw [DirectedCone.isOpen_iff]
      refine ⟨fun y₁ y₂ hy₁₂ hy₁V ↦ hV ?_ hy₁V, fun htopV ↦ ?_⟩
      · induction y₁ using DirectedCone.recTopCoe with
        | htop =>
          induction y₂ using DirectedCone.recTopCoe with
          | htop => exact le_rfl
          | hof i₂ => exact absurd hy₁₂ (not_le_of_gt (DirectedCone.of_lt_top i₂))
        | hof i₁ =>
          induction y₂ using DirectedCone.recTopCoe with
          | htop =>
            simp only [bar_f, DirectedCone.mapTopCoe_of, DirectedCone.mapTopCoe_top]
            exact continuousMap_nonposInt_le_iff.mp (hg.1 i₁.2) x
          | hof i₂ =>
            simp only [bar_f, DirectedCone.mapTopCoe_of]
            exact continuousMap_nonposInt_le_iff.mp
              (Subtype.coe_le_coe.mpr (DirectedCone.of_le_of.mp hy₁₂)) x
      · obtain ⟨⟨h₀, hh₀D, hh₀eq⟩, _⟩ := exists_eval_eq_of_isLUB hDne hg x
        refine ⟨⟨h₀, hh₀D⟩, ?_⟩
        simpa [bar_f, hh₀eq] using htopV
    have hbar_cont : @Continuous (DirectedCone D) C(NonposInt, NonposInt) tY τ bar_f :=
      ((isCSpaceExponentialTopology_def τ).mp hτ (DirectedCone D) bar_f).mpr hf_cont
    have hconv_img : @DirectedConverges C(NonposInt, NonposInt) τ
        (bar_f '' range DirectedCone.of) (bar_f ⊤) :=
      @DirectedConverges.image (DirectedCone D) tY C(NonposInt, NonposInt) τ bar_f hbar_cont
        (range DirectedCone.of) ⊤ (DirectedCone.directedConverges_range_of hIdir)
    have himg_eq : bar_f '' range DirectedCone.of = D := by
      ext h
      simp only [mem_image, mem_range, exists_exists_eq_and, bar_f, DirectedCone.mapTopCoe_of]
      exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ i.2, fun hhD ↦ ⟨⟨h, hhD⟩, rfl⟩⟩
    have hbar_top : bar_f ⊤ = g := DirectedCone.mapTopCoe_top g fun i : D ↦ i.1
    rw [himg_eq, hbar_top] at hconv_img
    exact hconv_img

/-- **Claim 2 (Section 3, Proof of Theorem 3.1)**:
For any topology `τ` on $[\mathbb{Z}^- \to \mathbb{Z}^-] = C(\mathbb{Z}^-, \mathbb{Z}^-)$
satisfying `IsCSpaceExponentialTopology τ`, $[\mathbb{Z}^- \to \mathbb{Z}^-]_\tau$ is a $d$-space
(`@IsDSpace C(NonposInt, NonposInt) τ`). -/
theorem claim2_isDSpace_of_exponential_topology {τ : TopologicalSpace C(NonposInt, NonposInt)}
    (hτ : IsCSpaceExponentialTopology τ) :
    @IsDSpace C(NonposInt, NonposInt) τ := by
  let : TopologicalSpace C(NonposInt, NonposInt) := τ
  let e : C(NonposInt, NonposInt) ≃o Specialization C(NonposInt, NonposInt) :=
    claim1_specialization_orderIso hτ
  rw [isDSpace_iff_paper]
  have hdc : Order.IsDirectedComplete (Specialization C(NonposInt, NonposInt)) := by
    refine ⟨fun {S} hSne hSdir ↦ ?_⟩
    have hSne' : (e.symm '' S).Nonempty := hSne.image _
    have hSdir' : DirectedOn (· ≤ ·) (e.symm '' S) := by
      rintro _ ⟨a, haS, rfl⟩ _ ⟨b, hbS, rfl⟩
      obtain ⟨c, hcS, hac, hbc⟩ := hSdir a haS b hbS
      exact ⟨e.symm c, mem_image_of_mem _ hcS, e.symm.monotone hac, e.symm.monotone hbc⟩
    obtain ⟨g, hg⟩ := Order.IsDirectedComplete.exists_isLUB hSne' hSdir'
    have himg : e '' (e.symm '' S) = S := by
      ext s
      simp
    have hlub : IsLUB (e '' (e.symm '' S)) (e g) := e.isLUB_image'.mpr hg
    rw [himg] at hlub
    exact ⟨e g, hlub⟩
  refine ⟨hdc, fun U hU ↦ ?_⟩
  let tS : TopologicalSpace (Specialization C(NonposInt, NonposInt)) :=
    Topology.scott (Specialization C(NonposInt, NonposInt)) univ
  have hIS : @Topology.IsScott (Specialization C(NonposInt, NonposInt)) univ _ tS := ⟨rfl⟩
  rw [@Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn
    (Specialization C(NonposInt, NonposInt)) univ _ tS (Specialization.ofEquiv ⁻¹' U) hIS,
    dirSupInaccOn_univ]
  refine ⟨fun a b hab haU ↦ ?_, fun S hSne hSdir u hSlub huU ↦ ?_⟩
  · have hsp : Specialization.ofEquiv b ⤳ Specialization.ofEquiv a :=
      Specialization.ofEquiv_specializes_ofEquiv.mpr hab
    exact hsp.mem_open hU haU
  · have hSne' : (e.symm '' S).Nonempty := hSne.image _
    have hSdir' : DirectedOn (· ≤ ·) (e.symm '' S) := by
      rintro _ ⟨a, haS, rfl⟩ _ ⟨b, hbS, rfl⟩
      obtain ⟨c, hcS, hac, hbc⟩ := hSdir a haS b hbS
      exact ⟨e.symm c, mem_image_of_mem _ hcS, e.symm.monotone hac, e.symm.monotone hbc⟩
    have hSlub' : IsLUB (e.symm '' S) (e.symm u) := e.symm.isLUB_image'.mpr hSlub
    have hconv := claim2_directedConverges_of_isLUB hτ hSne' hSdir' hSlub'
    have huU' : e.symm u ∈ U := by simpa [e] using huU
    obtain ⟨_, ⟨s, hsS, rfl⟩, hsU⟩ := hconv.2 U hU huU'
    exact ⟨s, hsS, by simpa [e] using hsU⟩

/-- **Conclusion of Claim 2 + Lemma 2.7 (Section 3, Proof of Theorem 3.1, line 240)**:
"Therefore $\tau$ is just the Scott topology on $[\mathbb{Z}^- \to \mathbb{Z}^-]$."
For any directed-space topology `τ` on $C(\mathbb{Z}^-, \mathbb{Z}^-)$ satisfying
`IsCSpaceExponentialTopology τ`, `τ` equals `Topology.scott C(NonposInt, NonposInt) univ`. -/
theorem scott_eq_of_isDirectedSpace_exponential_topology
    {τ : TopologicalSpace C(NonposInt, NonposInt)}
    (hDir : @IsDirectedSpace C(NonposInt, NonposInt) τ)
    (hτ : IsCSpaceExponentialTopology τ) :
    τ = Topology.scott C(NonposInt, NonposInt) univ := by
  let : TopologicalSpace C(NonposInt, NonposInt) := τ
  have hDSpace : @IsDSpace C(NonposInt, NonposInt) τ :=
    claim2_isDSpace_of_exponential_topology hτ
  obtain ⟨_, hScott⟩ :=
    (lem2_7_isScott_iff_isDSpace C(NonposInt, NonposInt)).mpr hDSpace
  let e : C(NonposInt, NonposInt) ≃o Specialization C(NonposInt, NonposInt) :=
    claim1_specialization_orderIso hτ
  have hScott_eq :
      TopologicalSpace.induced Specialization.ofEquiv τ =
        Topology.scott (Specialization C(NonposInt, NonposInt)) univ :=
    @Topology.IsScott.topology_eq (Specialization C(NonposInt, NonposInt)) univ _
      (TopologicalSpace.induced Specialization.ofEquiv τ) hScott
  ext U
  have h1 : @IsOpen C(NonposInt, NonposInt) τ U ↔
      @IsOpen (Specialization C(NonposInt, NonposInt))
        (TopologicalSpace.induced Specialization.ofEquiv τ)
        (Specialization.ofEquiv ⁻¹' U) := by
    rw [isOpen_induced_iff]
    refine ⟨fun hU ↦ ⟨U, hU, rfl⟩, ?_⟩
    rintro ⟨V, hV, hVU⟩
    have hUV : U = V := by
      ext g
      exact Iff.of_eq (congrArg (Specialization.toEquiv g ∈ ·) hVU.symm)
    rwa [hUV]
  rw [h1, hScott_eq]
  have hS1 : @IsOpen (Specialization C(NonposInt, NonposInt))
      (Topology.scott (Specialization C(NonposInt, NonposInt)) univ)
      (Specialization.ofEquiv ⁻¹' U) ↔
      IsUpperSet (Specialization.ofEquiv ⁻¹' U) ∧
        ∀ ⦃D : Set (Specialization C(NonposInt, NonposInt))⦄,
          D.Nonempty → DirectedOn (· ≤ ·) D →
          ∀ ⦃u : Specialization C(NonposInt, NonposInt)⦄, IsLUB D u →
          u ∈ Specialization.ofEquiv ⁻¹' U →
          (D ∩ Specialization.ofEquiv ⁻¹' U).Nonempty := by
    let tS1 : TopologicalSpace (Specialization C(NonposInt, NonposInt)) :=
      Topology.scott (Specialization C(NonposInt, NonposInt)) univ
    have : @Topology.IsScott (Specialization C(NonposInt, NonposInt)) univ _ tS1 := ⟨rfl⟩
    rw [Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := univ), dirSupInaccOn_univ]
    exact Iff.rfl
  have hS2 : @IsOpen C(NonposInt, NonposInt)
      (Topology.scott C(NonposInt, NonposInt) univ) U ↔
      IsUpperSet U ∧
        ∀ ⦃D : Set C(NonposInt, NonposInt)⦄,
          D.Nonempty → DirectedOn (· ≤ ·) D →
          ∀ ⦃u : C(NonposInt, NonposInt)⦄, IsLUB D u →
          u ∈ U → (D ∩ U).Nonempty := by
    let tS2 : TopologicalSpace C(NonposInt, NonposInt) :=
      Topology.scott C(NonposInt, NonposInt) univ
    have : @Topology.IsScott C(NonposInt, NonposInt) univ _ tS2 := ⟨rfl⟩
    rw [Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := univ), dirSupInaccOn_univ]
    exact Iff.rfl
  rw [hS1, hS2]
  constructor
  · rintro ⟨hup, hinacc⟩
    refine ⟨fun a b hab haU ↦ ?_, fun D hDne hDdir u hDlub huU ↦ ?_⟩
    · have ha' : e a ∈ Specialization.ofEquiv ⁻¹' U := by simpa [e] using haU
      simpa [e] using hup (e.monotone hab) ha'
    · have hDne' : (e '' D).Nonempty := hDne.image e
      have hDdir' : DirectedOn (· ≤ ·) (e '' D) := by
        rintro _ ⟨a, haD, rfl⟩ _ ⟨b, hbD, rfl⟩
        obtain ⟨c, hcD, hac, hbc⟩ := hDdir a haD b hbD
        exact ⟨e c, mem_image_of_mem e hcD, e.monotone hac, e.monotone hbc⟩
      have hDlub' : IsLUB (e '' D) (e u) := e.isLUB_image'.mpr hDlub
      have hu' : e u ∈ Specialization.ofEquiv ⁻¹' U := by simpa [e] using huU
      obtain ⟨_, ⟨d, hdD, rfl⟩, hdU⟩ := hinacc hDne' hDdir' hDlub' hu'
      exact ⟨d, hdD, by simpa [e] using hdU⟩
  · rintro ⟨hup, hinacc⟩
    refine ⟨fun a b hab haU ↦ ?_, fun D hDne hDdir u hDlub huU ↦ ?_⟩
    · have ha' : e.symm a ∈ U := by simpa [e] using haU
      simpa [e] using hup (e.symm.monotone hab) ha'
    · have hDne' : (e.symm '' D).Nonempty := hDne.image e.symm
      have hDdir' : DirectedOn (· ≤ ·) (e.symm '' D) := by
        rintro _ ⟨a, haD, rfl⟩ _ ⟨b, hbD, rfl⟩
        obtain ⟨c, hcD, hac, hbc⟩ := hDdir a haD b hbD
        exact ⟨e.symm c, mem_image_of_mem e.symm hcD, e.symm.monotone hac, e.symm.monotone hbc⟩
      have hDlub' : IsLUB (e.symm '' D) (e.symm u) := e.symm.isLUB_image'.mpr hDlub
      have hu' : e.symm u ∈ U := by simpa [e] using huU
      obtain ⟨_, ⟨d, hdD, rfl⟩, hdU⟩ := hinacc hDne' hDdir' hDlub' hu'
      exact ⟨d, hdD, by simpa [e] using hdU⟩

/-! ### Theorem 3.1 and Corollary 3.3: Main Non-Cartesian-Closedness Results -/

/-- **Theorem 3.1 (Exponential Object Form)**:
In the category $\mathbf{CS}$ (`CSpaceCat.{u}`) of $c$-spaces with continuous maps (at any universe
`u` and for any `CartesianMonoidalCategory CSpaceCat.{u}` structure), the object $\mathbb{Z}^-$
(`nonposIntCSpace.{u}`) does not admit an exponential object $[\mathbb{Z}^- \to \mathbb{Z}^-]$. -/
theorem thm3_1_not_nonempty_exponentialObject_nonposInt_cSpaceCat
    [CartesianMonoidalCategory CSpaceCat.{u}] :
    ¬ Nonempty (ExponentialObject nonposIntCSpace.{u} nonposIntCSpace.{u}) := by
  rintro ⟨E⟩
  obtain ⟨τ, hT0_τ, hCS_τ, hτ⟩ := exists_isCSpace_and_exponentialTopology_of_exponentialObject E
  have hDir : @IsDirectedSpace C(NonposInt, NonposInt) τ :=
    @IsDirectedSpace.of_isCSpace C(NonposInt, NonposInt) τ hT0_τ hCS_τ
  have hτ_eq : τ = Topology.scott C(NonposInt, NonposInt) univ :=
    scott_eq_of_isDirectedSpace_exponential_topology hDir hτ
  rw [hτ_eq] at hCS_τ
  exact not_isCSpace_scott_continuousMap_nonposInt hCS_τ

/-- **Theorem 3.1 (`arXiv:2211.12734v2`, Main Theorem)**:
The category $\mathbf{CS}$ (`CSpaceCat.{u}`) of $c$-spaces with continuous maps is not cartesian
closed (`¬ Nonempty (MonoidalClosed CSpaceCat.{u})`), for any universe `u` and any
`CartesianMonoidalCategory` structure on `CSpaceCat.{u}`. -/
theorem thm3_1_cSpaceCat_not_cartesianClosed [CartesianMonoidalCategory CSpaceCat.{u}] :
    ¬ Nonempty (MonoidalClosed CSpaceCat.{u}) := by
  intro hCCC
  have hexp := (forall_nonempty_exponentialObject_iff_monoidalClosed CSpaceCat.{u}).mpr hCCC
  exact thm3_1_not_nonempty_exponentialObject_nonposInt_cSpaceCat
    (hexp nonposIntCSpace.{u} nonposIntCSpace.{u})

/-- **Corollary 3.3 (Exponential Object Form)**:
In the category $\mathbf{LFC}$ (`LFCSpaceCat.{u}`) of locally finitary compact spaces with
continuous maps (at any universe `u` and for any `CartesianMonoidalCategory LFCSpaceCat.{u}`
structure), the object $\mathbb{Z}^-$ (`nonposIntLFCSpace.{u}`) does not admit an exponential
object $[\mathbb{Z}^- \to \mathbb{Z}^-]$.

Proof follows Section 3, Corollary 3.3: any exponential topology $\tau$ on
$[\mathbb{Z}^- \to \mathbb{Z}^-]$ in $\mathbf{LFC}$ is a locally finitary compact $d$-space (and
hence $([\mathbb{Z}^- \to \mathbb{Z}^-], \le)$ is a quasicontinuous dcpo), contradicting
`not_isQuasicontinuous_continuousMap_nonposInt` (from Theorem 3.2 and Jung's theorem). -/
theorem cor3_3_not_nonempty_exponentialObject_nonposInt_lfcSpaceCat
    [CartesianMonoidalCategory LFCSpaceCat.{u}] :
    ¬ Nonempty (ExponentialObject nonposIntLFCSpace.{u} nonposIntLFCSpace.{u}) := by
  rintro ⟨E⟩
  obtain ⟨τ, hLFC_τ, hτ⟩ := exists_isLFC_and_exponentialTopology_of_exponentialObject E
  let : TopologicalSpace C(NonposInt, NonposInt) := τ
  have hT0 : T0Space C(NonposInt, NonposInt) := hLFC_τ.toT0Space
  have hDSpace : IsDSpace C(NonposInt, NonposInt) :=
    claim2_isDSpace_of_exponential_topology hτ
  have hQC_spec : Order.IsQuasicontinuous (Specialization C(NonposInt, NonposInt)) :=
    isQuasicontinuous_specialization_of_isLocallyFinitaryCompact C(NonposInt, NonposInt)
  let e : C(NonposInt, NonposInt) ≃o Specialization C(NonposInt, NonposInt) :=
    claim1_specialization_orderIso hτ
  have hQC : Order.IsQuasicontinuous C(NonposInt, NonposInt) := by
    obtain ⟨hqc⟩ := hQC_spec
    refine ⟨fun x ↦ ?_⟩
    obtain ⟨ℱ, hℱne, hℱprop, hℱfilt, hℱinter⟩ := hqc (e x)
    refine ⟨(Set.image e.symm) '' ℱ, hℱne.image _, ?_, ?_, ?_⟩
    · rintro _ ⟨F, hF, rfl⟩
      obtain ⟨hFne, hFfin, hFwb⟩ := hℱprop F hF
      refine ⟨hFne.image _, hFfin.image _, ?_⟩
      intro D u hDne hDdir hDlub ⟨g, hg, hgu⟩
      rw [mem_singleton_iff] at hg
      rw [hg] at hgu
      have hDne' : (e '' D).Nonempty := hDne.image e
      have hDdir' : DirectedOn (· ≤ ·) (e '' D) := by
        rintro _ ⟨a, haD, rfl⟩ _ ⟨b, hbD, rfl⟩
        obtain ⟨c, hcD, hac, hbc⟩ := hDdir a haD b hbD
        exact ⟨e c, mem_image_of_mem e hcD, e.monotone hac, e.monotone hbc⟩
      have hDlub' : IsLUB (e '' D) (e u) := e.isLUB_image'.mpr hDlub
      obtain ⟨_, ⟨d, hdD, rfl⟩, hdF⟩ :=
        hFwb (e u) hDne' hDdir' hDlub' ⟨e x, mem_singleton _, e.monotone hgu⟩
      obtain ⟨f, hfF, hfd⟩ := mem_upperClosure.mp hdF
      exact ⟨d, hdD, mem_upperClosure.mpr ⟨e.symm f, mem_image_of_mem _ hfF,
        by simpa using e.symm.monotone hfd⟩⟩
    · rintro _ ⟨F₁, hF₁, rfl⟩ _ ⟨F₂, hF₂, rfl⟩
      obtain ⟨F₃, hF₃, hF₃sub⟩ := hℱfilt F₁ hF₁ F₂ hF₂
      refine ⟨e.symm '' F₃, mem_image_of_mem _ hF₃, ?_⟩
      rintro _ ⟨z, hzF₃, rfl⟩
      obtain ⟨hz₁, hz₂⟩ := hF₃sub hzF₃
      obtain ⟨f₁, hf₁, h₁⟩ := mem_upperClosure.mp hz₁
      obtain ⟨f₂, hf₂, h₂⟩ := mem_upperClosure.mp hz₂
      exact ⟨mem_upperClosure.mpr ⟨e.symm f₁, mem_image_of_mem _ hf₁, e.symm.monotone h₁⟩,
        mem_upperClosure.mpr ⟨e.symm f₂, mem_image_of_mem _ hf₂, e.symm.monotone h₂⟩⟩
    · intro y hy
      rw [mem_Ici, ← e.map_rel_iff]
      apply hℱinter
      rw [mem_iInter₂]
      intro F hF
      have hyF : y ∈ (upperClosure (e.symm '' F) : Set C(NonposInt, NonposInt)) :=
        (mem_iInter₂.mp hy) (e.symm '' F) (mem_image_of_mem _ hF)
      obtain ⟨_, ⟨f, hfF, rfl⟩, hfy⟩ := mem_upperClosure.mp hyF
      exact mem_upperClosure.mpr ⟨f, hfF, by simpa using e.monotone hfy⟩
  exact not_isQuasicontinuous_continuousMap_nonposInt hQC

/-- **Corollary 3.3 (`arXiv:2211.12734v2`)**:
The category $\mathbf{LFC}$ (`LFCSpaceCat.{u}`) of locally finitary compact spaces with continuous
maps is not cartesian closed (`¬ Nonempty (MonoidalClosed LFCSpaceCat.{u})`), for any universe `u`
and any `CartesianMonoidalCategory` structure on `LFCSpaceCat.{u}`. -/
theorem cor3_3_lfcSpaceCat_not_cartesianClosed [CartesianMonoidalCategory LFCSpaceCat.{u}] :
    ¬ Nonempty (MonoidalClosed LFCSpaceCat.{u}) := by
  intro hCCC
  have hexp := (forall_nonempty_exponentialObject_iff_monoidalClosed LFCSpaceCat.{u}).mpr hCCC
  exact cor3_3_not_nonempty_exponentialObject_nonposInt_lfcSpaceCat
    (hexp nonposIntLFCSpace.{u} nonposIntLFCSpace.{u})

/-! ### Intended-Domain Non-Vacuity Witnesses -/

/-- Concrete intended-domain non-vacuity check for `DirectedCone`: `DirectedCone ℕ` is a
nontrivial $T_0$ $c$-space in which `range DirectedCone.of` directed-converges to `⊤`. -/
theorem directedCone_nat_nonvacuity :
    have hIdir : Directed (· ≤ ·) (id : ℕ → ℕ) :=
      fun a b ↦ ⟨max a b, le_max_left a b, le_max_right a b⟩
    @T0Space (DirectedCone ℕ) (DirectedCone.topologicalSpace hIdir) ∧
      @IsCSpace (DirectedCone ℕ) (DirectedCone.topologicalSpace hIdir) ∧
      Nontrivial (DirectedCone ℕ) ∧
      @DirectedConverges (DirectedCone ℕ) (DirectedCone.topologicalSpace hIdir)
        (range DirectedCone.of) ⊤ := by
  have hIdir : Directed (· ≤ ·) (id : ℕ → ℕ) :=
    fun a b ↦ ⟨max a b, le_max_left a b, le_max_right a b⟩
  have hNoMax : ∀ n : ℕ, ∃ m : ℕ, ¬ (m ≤ n) := fun n ↦ ⟨n + 1, by omega⟩
  refine ⟨DirectedCone.t0Space hIdir hNoMax, DirectedCone.isCSpace hIdir, ?_,
    DirectedCone.directedConverges_range_of hIdir⟩
  exact ⟨DirectedCone.of 0, ⊤, DirectedCone.of_ne_top 0⟩

/-- Concrete non-vacuity check for `ExponentialObject`: when viewed in `DirectedTopCat.{u}`
(Theorem 2.5), $\mathbb{Z}^-$ (`ULift.{u} NonposInt`) is nontrivial and admits an exponential
object `ExponentialObject X X`, showing that the failure in Theorem 3.1 / Corollary 3.3 is genuine
rather than a vacuous defect of `ExponentialObject`. -/
theorem exponentialObject_directedTopCat_nonposInt_nonempty :
    ∃ X : DirectedTopCat.{u}, Nontrivial X.obj ∧ Nonempty (ExponentialObject X X) := by
  have hDir : IsDirectedSpace (ULift.{u} NonposInt) := by
    have hT0 : T0Space (ULift.{u} NonposInt) := Homeomorph.ulift.isEmbedding.t0Space
    have hCS : IsCSpace (ULift.{u} NonposInt) := IsCSpace.of_homeomorph Homeomorph.ulift.symm
    exact IsDirectedSpace.of_isCSpace (ULift.{u} NonposInt)
  let X : DirectedTopCat.{u} :=
    ⟨TopCat.of (ULift.{u} NonposInt), (directedTopProperty_apply _).mpr hDir⟩
  have hXnt : Nontrivial X.obj :=
    ⟨⟨ULift.up ⊤, ULift.up (NonposInt.mk (-1) (by omega)), fun h ↦ by
      have hval : (0 : ℤ) = -1 := congrArg (fun z : ULift.{u} NonposInt ↦ z.down.val) h
      omega⟩⟩
  exact ⟨X, hXnt, thm2_5_directedTopCat_has_exponentials X X⟩

end Papers.arxiv_2211_12734
