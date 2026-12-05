module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Kariane Calta and Lauren L. Rose, "Determinantal Conditions for Modules of Generalized Splines",
   arXiv:2208.13062 (v1), https://arxiv.org/abs/2208.13062 (DOI: 10.1142/s0219498824502360).
   Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.RingTheory.HahnSeries.CoherentPowerSeries
public import Papers.arxiv_2208_13062.Determinants
public import Papers.arxiv_2208_13062.FlowUpBasis

/-!
# Three-Cycle Obstruction, Bézout Characterization, and Theorem 5.1 Counterexample

Formalization of Theorem 5.1 of Kariane Calta and Lauren L. Rose, *Determinantal Conditions for
Modules of Generalized Splines* (arXiv:2208.13062), together with the sharp Bézout-domain
characterization and the non-Noetherian valuation-ring counterexample to the literal non-PID GCD
domain claim:

1. **Three-cycle obstruction and exact Bézout characterization**:
   - `Papers.arxiv_2208_13062.not_hasFlowUpBasis_cycleThree_of_not_mem_span`: over a GCD domain
     $R$, if $a, b, c \in R$ are nonzero and pairwise relatively prime with
     $a \notin \langle b, c \rangle$, then the spline module on $(C_3, (a, b, c))$ has no flow-up
     class basis.
   - `Papers.arxiv_2208_13062.exists_cycleThree_free_and_not_hasFlowUpBasis_of_not_isBezout`,
     `Papers.arxiv_2208_13062.exists_cycleThree_not_hasFlowUpBasis_of_not_isBezout`: over any
     non-Bézout GCD domain $R$, there exist nonzero pairwise relatively prime edge labels
     $(1, b, c)$ on $C_3$ whose spline module is free yet admits no flow-up class basis.
   - `Papers.arxiv_2208_13062.isBezout_iff_forall_hasFlowUpBasis_splineModule`: over a GCD domain
     $R$, every generalized spline module with nonzero edge labels admits a flow-up class basis if
     and only if $R$ is a Bézout domain.
   - `Papers.arxiv_2208_13062.exists_cycleThree_not_hasFlowUpBasis_of_isNoetherianRing_not_pid`:
     specialization to Noetherian GCD domains (in particular UFDs) that are not PIDs.
2. **Counterexample to the literal statement of Theorem 5.1**:
   - `Papers.arxiv_2208_13062.erratum_thm5_1_counterexample`: the Hahn series valuation ring
     `HahnSeries.nonnegSubring ℝ ℚ` is a GCD domain that is not a PID (it is non-Noetherian), yet
     every generalized spline module with nonzero edge labels over it has a flow-up class basis.

## Main declarations

* `Papers.arxiv_2208_13062.not_hasFlowUpBasis_cycleThree_of_not_mem_span`,
  `Papers.arxiv_2208_13062.exists_cycleThree_free_and_not_hasFlowUpBasis_of_not_isBezout`,
  `Papers.arxiv_2208_13062.exists_cycleThree_not_hasFlowUpBasis_of_not_isBezout`,
  `Papers.arxiv_2208_13062.isBezout_iff_forall_hasFlowUpBasis_splineModule`,
  `Papers.arxiv_2208_13062.isBezout_iff_forall_connected_hasFlowUpBasis_splineModule`,
  `Papers.arxiv_2208_13062.exists_cycleThree_not_hasFlowUpBasis_of_isNoetherianRing_not_pid`:
  repaired Theorem 5.1 and exact Bézout characterization.
* `Papers.arxiv_2208_13062.erratum_thm5_1_counterexample`,
  `Papers.arxiv_2208_13062.erratum_thm5_1_witness`: non-PID GCD domain
  (`HahnSeries.nonnegSubring ℝ ℚ`) over which every spline module with nonzero edge labels admits a
  flow-up class basis, together with an explicit non-vacuity witness on $C_3$.

## Source correspondence

* Section 5 (Spline Modules with no Flow-up Class Bases,
  `main.tex`, lines 730–744):
  - Theorem 5.1 (`main.tex`, line 736): `not_hasFlowUpBasis_cycleThree_of_not_mem_span`,
    `exists_cycleThree_free_and_not_hasFlowUpBasis_of_not_isBezout`,
    `exists_cycleThree_not_hasFlowUpBasis_of_not_isBezout`,
    `isBezout_iff_forall_hasFlowUpBasis_splineModule`,
    `isBezout_iff_forall_connected_hasFlowUpBasis_splineModule`,
    `exists_cycleThree_not_hasFlowUpBasis_of_isNoetherianRing_not_pid`,
    `erratum_thm5_1_counterexample`, `erratum_thm5_1_witness`.

## Formalization Notes

* In Theorem 5.1 (`main.tex`, lines 736–744), the statement claims
  that every non-PID GCD domain admits a spline module with no flow-up class basis, and the proof
  assumes the existence of a non-principal two-generated ideal $\langle b, c \rangle$. A
  non-Noetherian Bézout domain (such as the valuation ring `HahnSeries.nonnegSubring ℝ ℚ`) is a
  GCD domain that is not a PID, yet every finitely generated ideal is principal and every
  generalized spline module with nonzero edge labels over it has a flow-up class basis
  (`erratum_thm5_1_counterexample`). The sharp hypothesis is that $R$ is a non-Bézout GCD domain
  (`isBezout_iff_forall_hasFlowUpBasis_splineModule`), which coincides with being a non-PID under
  the additional Noetherian (or UFD) assumption
  (`exists_cycleThree_not_hasFlowUpBasis_of_isNoetherianRing_not_pid`).
-/

@[expose] public section

namespace Papers.arxiv_2208_13062

/-! ### 1. Three-cycle obstruction and exact Bézout characterization -/

section ThreeCycleObstruction

variable {R : Type*} [CommRing R] [IsDomain R] [IsGCDMonoid R]

/-- Over a GCD domain $R$, if $a, b, c \in R$ are nonzero and pairwise relatively prime with
$a \notin \langle b, c \rangle$, then the generalized spline module on the $3$-cycle
$(C_3, (a, b, c))$ has no flow-up class basis. -/
theorem not_hasFlowUpBasis_cycleThree_of_not_mem_span {a b c : R}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : IsRelPrime a b) (hbc : IsRelPrime b c) (hca : IsRelPrime c a)
    (hna : a ∉ Ideal.span ({b, c} : Set R)) :
    ¬ HasFlowUpBasis (splineModule cycleThree (cycleThreeLabel a b c)) := by
  intro hflow
  rw [hasFlowUpBasis_iff] at hflow
  obtain ⟨B, hB⟩ := hflow
  have hne : ∀ e : cycleThree.edgeSet, cycleThreeLabel a b c e ≠ 0 :=
    cycleThreeLabel_ne_zero_iff.mpr ⟨ha, hb, hc⟩
  have hcop : Pairwise (Function.onFun IsRelPrime (cycleThreeLabel a b c)) :=
    pairwise_isRelPrime_cycleThreeLabel_iff.mpr ⟨hab, hbc, hca⟩
  obtain ⟨u, hu⟩ :=
    (isBasisFamily_splineModule_iff_exists_unit_mul_edgeLabelProd hne hcop B).mp hB.isBasisFamily
  rw [edgeLabelProd_cycleThreeLabel] at hu
  have hdet_prod : familyDet B =
      (B 0 : Fin 3 → R) 0 * (B 1 : Fin 3 → R) 1 * (B 2 : Fin 3 → R) 2 := by
    rw [familyDet_eq_prod_of_mem_flowUpClass hB.mem_flowUpClass, Fin.prod_univ_three]
  have hB1_0 : (B 1 : Fin 3 → R) 0 = 0 :=
    (mem_flowUpClass_iff.mp (hB.mem_flowUpClass 1)).1 0 (by decide)
  have hB2_0 : (B 2 : Fin 3 → R) 0 = 0 :=
    (mem_flowUpClass_iff.mp (hB.mem_flowUpClass 2)).1 0 (by decide)
  have hB2_1 : (B 2 : Fin 3 → R) 1 = 0 :=
    (mem_flowUpClass_iff.mp (hB.mem_flowUpClass 2)).1 1 (by decide)
  have hB1_sp := mem_splineModule_cycleThree_iff.mp (B 1).2
  have hB2_sp := mem_splineModule_cycleThree_iff.mp (B 2).2
  have ha_dvd : a ∣ (B 1 : Fin 3 → R) 1 := by
    have h0 : a ∣ 0 - (B 1 : Fin 3 → R) 1 := hB1_0 ▸ hB1_sp.1
    rw [zero_sub] at h0
    exact dvd_neg.mp h0
  have hc_dvd1 : c ∣ (B 1 : Fin 3 → R) 2 := by
    simpa [hB1_0] using hB1_sp.2.2
  have hb_dvd2 : b ∣ (B 2 : Fin 3 → R) 2 := by
    have h0 : b ∣ 0 - (B 2 : Fin 3 → R) 2 := hB2_1 ▸ hB2_sp.2.1
    rw [zero_sub] at h0
    exact dvd_neg.mp h0
  have hc_dvd2 : c ∣ (B 2 : Fin 3 → R) 2 := by
    simpa [hB2_0] using hB2_sp.2.2
  obtain ⟨x, hx⟩ := ha_dvd
  obtain ⟨y, hy⟩ := hc_dvd1
  have hbc_dvd2 : b * c ∣ (B 2 : Fin 3 → R) 2 := by
    obtain ⟨t, ht⟩ := hb_dvd2
    rw [ht] at hc_dvd2
    obtain ⟨z, hz⟩ := dvd_of_dvd_mul_left_of_isRelPrime hc_dvd2 hbc.symm
    exact ⟨z, by rw [ht, hz, mul_assoc]⟩
  obtain ⟨z, hz⟩ := hbc_dvd2
  have hfac : ((B 0 : Fin 3 → R) 0 * x * z) * (a * b * c) = (u : R) * (a * b * c) := by
    calc
      ((B 0 : Fin 3 → R) 0 * x * z) * (a * b * c)
          = (B 0 : Fin 3 → R) 0 * (a * x) * (b * c * z) := by ring
      _ = (B 0 : Fin 3 → R) 0 * (B 1 : Fin 3 → R) 1 * (B 2 : Fin 3 → R) 2 := by rw [← hx, ← hz]
      _ = familyDet B := hdet_prod.symm
      _ = (u : R) * (a * b * c) := hu
  have habc_ne : a * b * c ≠ 0 := mul_ne_zero (mul_ne_zero ha hb) hc
  have hprod_unit : (B 0 : Fin 3 → R) 0 * x * z = (u : R) :=
    mul_right_cancel₀ habc_ne hfac
  have hx_unit : IsUnit x := by
    have hprod_u : IsUnit ((B 0 : Fin 3 → R) 0 * x * z) := hprod_unit ▸ u.isUnit
    exact (isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left hprod_u))
  obtain ⟨ux, hux⟩ := hx_unit
  obtain ⟨w, hw⟩ := hB1_sp.2.1
  have hax_eq : a * x = b * w + c * y := by
    have hsub : a * x - c * y = b * w := by rw [← hx, ← hy, hw]
    exact eq_add_of_sub_eq hsub
  have ha_mem : a ∈ Ideal.span ({b, c} : Set R) := by
    have hax_mem : a * x ∈ Ideal.span ({b, c} : Set R) := by
      rw [hax_eq]
      refine Ideal.add_mem _ ?_ ?_
      · rw [mul_comm]
        exact Ideal.mul_mem_left _ w (Ideal.subset_span (Set.mem_insert b {c}))
      · rw [mul_comm]
        exact Ideal.mul_mem_left _ y
          (Ideal.subset_span (Set.mem_insert_of_mem b (Set.mem_singleton c)))
    have hmul := Ideal.mul_mem_left (Ideal.span ({b, c} : Set R)) (ux⁻¹ : Rˣ) hax_mem
    have hsimp : ((ux⁻¹ : Rˣ) : R) * (a * x) = a := by
      rw [← hux, mul_left_comm, Units.inv_mul, mul_one]
    rwa [hsimp] at hmul
  exact hna ha_mem

/-- In a non-Bézout GCD domain, there exist nonzero relatively prime elements $b, c$ with
$1 \notin \langle b, c \rangle$. -/
private theorem exists_isRelPrime_one_not_mem_span_of_not_isBezout (hR : ¬ IsBezout R) :
    ∃ b c : R, b ≠ 0 ∧ c ≠ 0 ∧ IsRelPrime b c ∧ (1 : R) ∉ Ideal.span ({b, c} : Set R) := by
  rw [IsBezout.iff_span_pair_isPrincipal] at hR
  push Not at hR
  obtain ⟨b₀, c₀, hnotp⟩ := hR
  have hb₀ : b₀ ≠ 0 := by
    intro h0
    apply hnotp
    refine ⟨c₀, ?_⟩
    ext x
    simp [h0]
  have hc₀ : c₀ ≠ 0 := by
    intro h0
    apply hnotp
    refine ⟨b₀, ?_⟩
    ext x
    simp [h0]
  obtain ⟨g, hgcd_iff⟩ := ((isGCDMonoid_iff_exists_gcd (α := R)).mp inferInstance).2 b₀ c₀
  have hgb : g ∣ b₀ := ((hgcd_iff g).mpr dvd_rfl).1
  have hgc : g ∣ c₀ := ((hgcd_iff g).mpr dvd_rfl).2
  have hgcd : ∀ {d : R}, d ∣ b₀ → d ∣ c₀ → d ∣ g := fun h1 h2 ↦ (hgcd_iff _).mp ⟨h1, h2⟩
  obtain ⟨b, hb_eq⟩ := hgb
  obtain ⟨c, hc_eq⟩ := hgc
  have hg_ne : g ≠ 0 := fun h0 ↦ hb₀ (by rw [hb_eq, h0, zero_mul])
  have hb_ne : b ≠ 0 := fun h0 ↦ hb₀ (by rw [hb_eq, h0, mul_zero])
  have hc_ne : c ≠ 0 := fun h0 ↦ hc₀ (by rw [hc_eq, h0, mul_zero])
  have hbc : IsRelPrime b c := by
    intro d hdb hdc
    have hgd : g * d ∣ g := hgcd (by rw [hb_eq]; exact mul_dvd_mul_left g hdb)
      (by rw [hc_eq]; exact mul_dvd_mul_left g hdc)
    have hd1 : d ∣ 1 := by
      have hgd' : g * d ∣ g * 1 := by simpa using hgd
      exact (mul_dvd_mul_iff_left hg_ne).mp hgd'
    exact isUnit_of_dvd_one hd1
  have h1_not : (1 : R) ∉ Ideal.span ({b, c} : Set R) := by
    intro h1
    rw [Ideal.mem_span_pair] at h1
    obtain ⟨r, s, hrs⟩ := h1
    apply hnotp
    refine ⟨g, ?_⟩
    apply le_antisymm
    · rw [Ideal.span_le]
      intro x hx
      rcases hx with rfl | rfl
      · exact Submodule.mem_span_singleton.mpr ⟨b, by rw [smul_eq_mul, hb_eq, mul_comm]⟩
      · exact Submodule.mem_span_singleton.mpr ⟨c, by rw [smul_eq_mul, hc_eq, mul_comm]⟩
    · rw [Submodule.span_singleton_le_iff_mem]
      rw [Ideal.mem_span_pair]
      refine ⟨r, s, ?_⟩
      calc
        r * b₀ + s * c₀ = g * (r * b + s * c) := by rw [hb_eq, hc_eq]; ring
        _ = g * 1 := by rw [hrs]
        _ = g := mul_one g
  exact ⟨b, c, hb_ne, hc_ne, hbc, h1_not⟩

/-- Over any non-Bézout GCD domain $R$, there exist nonzero pairwise relatively prime edge labels
$(a, b, c)$ on $C_3$ such that the spline module $R_{(C_3, (a, b, c))}$ is a free $R$-module of
rank $3$ yet admits no flow-up class basis. -/
theorem exists_cycleThree_free_and_not_hasFlowUpBasis_of_not_isBezout (hR : ¬ IsBezout R) :
    ∃ (a b c : R), a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧
      IsRelPrime a b ∧ IsRelPrime b c ∧ IsRelPrime c a ∧
      Module.Free R (splineModule cycleThree (cycleThreeLabel a b c)) ∧
      ¬ HasFlowUpBasis (splineModule cycleThree (cycleThreeLabel a b c)) := by
  obtain ⟨b, c, hb, hc, hbc, h1not⟩ := exists_isRelPrime_one_not_mem_span_of_not_isBezout hR
  refine ⟨1, b, c, one_ne_zero, hb, hc, isRelPrime_one_left, hbc, isRelPrime_one_right, ?_, ?_⟩
  · let M := splineModule cycleThree (cycleThreeLabel (1 : R) b c)
    have h0_mem : (![1, 1, 1] : Fin 3 → R) ∈ M := by
      rw [mem_splineModule_cycleThree_iff]
      simp
    have h1_mem : (![-c, 0, 0] : Fin 3 → R) ∈ M := by
      rw [mem_splineModule_cycleThree_iff]
      exact ⟨one_dvd _, by simp, by simp⟩
    have h2_mem : (![0, b, 0] : Fin 3 → R) ∈ M := by
      rw [mem_splineModule_cycleThree_iff]
      exact ⟨one_dvd _, by simp, by simp⟩
    let B : Fin 3 → M := ![⟨![1, 1, 1], h0_mem⟩, ⟨![-c, 0, 0], h1_mem⟩, ⟨![0, b, 0], h2_mem⟩]
    have hdet : familyDet B = ((-1 : Rˣ) : R) *
        edgeLabelProd cycleThree (cycleThreeLabel (1 : R) b c) := by
      rw [edgeLabelProd_cycleThreeLabel, familyDet_def, Matrix.det_fin_three]
      simp [B]
      ring
    have hne : ∀ e : cycleThree.edgeSet, cycleThreeLabel (1 : R) b c e ≠ 0 :=
      cycleThreeLabel_ne_zero_iff.mpr ⟨one_ne_zero, hb, hc⟩
    have hcop : Pairwise (Function.onFun IsRelPrime (cycleThreeLabel (1 : R) b c)) :=
      pairwise_isRelPrime_cycleThreeLabel_iff.mpr ⟨isRelPrime_one_left, hbc, isRelPrime_one_right⟩
    exact moduleFree_splineModule_of_exists_det_eq_unit_mul_edgeLabelProd hne hcop ⟨B, -1, hdet⟩
  · exact not_hasFlowUpBasis_cycleThree_of_not_mem_span one_ne_zero hb hc
      isRelPrime_one_left hbc isRelPrime_one_right h1not

/-- Over any non-Bézout GCD domain $R$, there exist nonzero pairwise relatively prime edge labels
$(a, b, c)$ on $C_3$ whose spline module admits no flow-up class basis. -/
theorem exists_cycleThree_not_hasFlowUpBasis_of_not_isBezout (hR : ¬ IsBezout R) :
    ∃ (a b c : R), a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧
      IsRelPrime a b ∧ IsRelPrime b c ∧ IsRelPrime c a ∧
      ¬ HasFlowUpBasis (splineModule cycleThree (cycleThreeLabel a b c)) := by
  obtain ⟨a, b, c, ha, hb, hc, hab, hbc, hca, _, hno⟩ :=
    exists_cycleThree_free_and_not_hasFlowUpBasis_of_not_isBezout hR
  exact ⟨a, b, c, ha, hb, hc, hab, hbc, hca, hno⟩

/-- Over a GCD domain $R$, every generalized spline module on a finite graph with nonzero edge
labels admits a flow-up class basis if and only if $R$ is a Bézout domain. -/
theorem isBezout_iff_forall_hasFlowUpBasis_splineModule :
    IsBezout R ↔
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (A : G.edgeSet → R),
        (∀ e : G.edgeSet, A e ≠ 0) → HasFlowUpBasis (splineModule G A) := by
  constructor
  · intro hbez n G A hA
    exact @hasFlowUpBasis_splineModule_of_isBezout R _ _ hbez n G A hA
  · intro hall
    by_contra hnot
    obtain ⟨a, b, c, ha, hb, hc, _, _, _, hno⟩ :=
      exists_cycleThree_not_hasFlowUpBasis_of_not_isBezout hnot
    exact hno (hall 3 cycleThree (cycleThreeLabel a b c)
      (cycleThreeLabel_ne_zero_iff.mpr ⟨ha, hb, hc⟩))

/-- Over a GCD domain $R$, every generalized spline module on a finite connected graph with nonzero
edge labels admits a flow-up class basis if and only if $R$ is a Bézout domain. -/
theorem isBezout_iff_forall_connected_hasFlowUpBasis_splineModule :
    IsBezout R ↔
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G.Connected →
        ∀ (A : G.edgeSet → R), (∀ e : G.edgeSet, A e ≠ 0) →
          HasFlowUpBasis (splineModule G A) := by
  constructor
  · intro hbez n G _ A hA
    exact isBezout_iff_forall_hasFlowUpBasis_splineModule.mp hbez n G A hA
  · intro hall
    by_contra hnot
    obtain ⟨a, b, c, ha, hb, hc, _, _, _, hno⟩ :=
      exists_cycleThree_not_hasFlowUpBasis_of_not_isBezout hnot
    exact hno (hall 3 cycleThree cycleThree_connected (cycleThreeLabel a b c)
      (cycleThreeLabel_ne_zero_iff.mpr ⟨ha, hb, hc⟩))

/-- Over any Noetherian GCD domain $R$ that is not a principal ideal domain, there exist nonzero
pairwise relatively prime edge labels $(a, b, c)$ on $C_3$ whose spline module has no flow-up class
basis. -/
theorem exists_cycleThree_not_hasFlowUpBasis_of_isNoetherianRing_not_pid [IsNoetherianRing R]
    (hnotpid : ¬ IsPrincipalIdealRing R) :
    ∃ (a b c : R), a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧
      IsRelPrime a b ∧ IsRelPrime b c ∧ IsRelPrime c a ∧
      ¬ HasFlowUpBasis (splineModule cycleThree (cycleThreeLabel a b c)) := by
  have hnotbez : ¬ IsBezout R := by
    intro hbez
    exact hnotpid ⟨fun I ↦ IsBezout.isPrincipal_of_FG I (IsNoetherian.noetherian I)⟩
  exact exists_cycleThree_not_hasFlowUpBasis_of_not_isBezout hnotbez

end ThreeCycleObstruction

/-! ### 2. Counterexample to the literal non-PID GCD domain claim -/

/-- The Hahn series valuation ring `HahnSeries.nonnegSubring ℝ ℚ` is a GCD domain that is not a
principal ideal domain, yet every generalized spline module with nonzero edge labels over it admits
a flow-up class basis. -/
theorem erratum_thm5_1_counterexample :
    IsGCDMonoid (HahnSeries.nonnegSubring ℝ ℚ) ∧
      ¬ IsPrincipalIdealRing (HahnSeries.nonnegSubring ℝ ℚ) ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (A : G.edgeSet → HahnSeries.nonnegSubring ℝ ℚ),
        (∀ e : G.edgeSet, A e ≠ 0) → HasFlowUpBasis (splineModule G A) := by
  refine ⟨inferInstance, ?_, fun n G A hA ↦ hasFlowUpBasis_splineModule_of_isBezout G A hA⟩
  intro hpid
  exact HahnSeries.not_isNoetherianRing_nonnegSubring_real_rat PrincipalIdealRing.isNoetherianRing

/-- Explicit standing-hypothesis non-vacuity witness for `erratum_thm5_1_counterexample` on $C_3$:
over `HahnSeries.nonnegSubring ℝ ℚ`, the nonzero non-unit edge labels $(t^1, t^2, t^3)$ yield a
generalized spline module admitting a flow-up class basis. -/
theorem erratum_thm5_1_witness :
    ∃ (A : cycleThree.edgeSet → HahnSeries.nonnegSubring ℝ ℚ),
      cycleThree.Connected ∧
        (∀ e : cycleThree.edgeSet, A e ≠ 0) ∧
        (∀ e : cycleThree.edgeSet, ¬ IsUnit (A e)) ∧
        HasFlowUpBasis (splineModule cycleThree A) := by
  let mkMon : ∀ {q : ℝ}, 0 < q → HahnSeries.nonnegSubring ℝ ℚ := fun {q} hq ↦
    ⟨HahnSeries.single q (1 : ℚ), HahnSeries.single_mem_nonnegSubring hq.le 1⟩
  have hmk_ne : ∀ {q : ℝ} (hq : 0 < q), mkMon hq ≠ 0 := by
    intro q hq h0
    exact HahnSeries.single_ne_zero (one_ne_zero : (1 : ℚ) ≠ 0) (Subtype.ext_iff.mp h0)
  have hmk_nonunit : ∀ {q : ℝ} (hq : 0 < q), ¬ IsUnit (mkMon hq) := by
    intro q hq hu
    rw [HahnSeries.isUnit_nonnegSubring_iff, HahnSeries.constantCoeffRingHom_apply] at hu
    change IsUnit ((HahnSeries.single q (1 : ℚ)).coeff 0) at hu
    rw [HahnSeries.coeff_single_of_ne hq.ne] at hu
    exact not_isUnit_zero hu
  let a := mkMon (by norm_num : (0 : ℝ) < 1)
  let b := mkMon (by norm_num : (0 : ℝ) < 2)
  let c := mkMon (by norm_num : (0 : ℝ) < 3)
  let A : cycleThree.edgeSet → HahnSeries.nonnegSubring ℝ ℚ := cycleThreeLabel a b c
  have hA_ne : ∀ e : cycleThree.edgeSet, A e ≠ 0 :=
    cycleThreeLabel_ne_zero_iff.mpr
      ⟨hmk_ne (by norm_num), hmk_ne (by norm_num), hmk_ne (by norm_num)⟩
  have hA_nonunit : ∀ e : cycleThree.edgeSet, ¬ IsUnit (A e) := by
    have habc : ∀ e : cycleThree.edgeSet, A e = a ∨ A e = b ∨ A e = c := by
      rintro ⟨s, hs⟩
      induction s using Sym2.ind with
      | _ u v =>
        have hne : u ≠ v := (cycleThree_adj u v).mp hs
        fin_cases u <;> fin_cases v
        · exact absurd rfl hne
        · simp [A]
        · simp [A]
        · simp [A]
        · exact absurd rfl hne
        · simp [A]
        · simp [A]
        · simp [A]
        · exact absurd rfl hne
    intro e
    rcases habc e with h | h | h <;> rw [h] <;> exact hmk_nonunit (by norm_num)
  exact ⟨A, cycleThree_connected, hA_ne, hA_nonunit,
    erratum_thm5_1_counterexample.2.2 3 cycleThree A hA_ne⟩

end Papers.arxiv_2208_13062
