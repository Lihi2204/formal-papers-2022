module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hossein Larki, "Exel-Pardo algebras of
   self-similar $k$-graphs", arXiv:2202.06906, https://arxiv.org/abs/2202.06906. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_06906.SteinbergAlgebra
public import Papers.arxiv_2202_06906.KumjianPaskEmbedding
import all Papers.arxiv_2202_06906.SteinbergGroupoid
import all Papers.arxiv_2202_06906.SteinbergTopology
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap

/-!
# Section 5 (Part 3): Dense Embedding into $\mathcal{O}_{G, \Lambda}$ and Cuntz-Krieger Uniqueness

This module formalizes the remaining results of Section 5 of Hossein Larki,
*Exel-Pardo algebras of self-similar $k$-graphs* (`arXiv:2202.06906v1`, `main.tex:511-555`):

* **Part 1 (Left Regular $*$-Representation and Corollary 5.6, `main.tex:511-515`)**:
  - `RegularHilbertSpace S := lp (fun _ : EPGroupoid S ↦ ℂ) 2`: the Hilbert space
    $\ell^2(\mathcal{G}_{G, \Lambda})$.
  - `bisectionLeftOp`: partial isometry on $\ell^2(\mathcal{G}_{G, \Lambda})$ acting by left
    translation by a compact open bisection $B \subseteq \mathcal{G}_{G, \Lambda}$.
  - `leftRegularRep`: faithful non-unital $*$-algebra representation
    $A_{\mathbb{C}}(\mathcal{G}_{G, \Lambda}) \to⋆ₙₐ[\mathbb{C}]
    \mathcal{B}(\ell^2(\mathcal{G}_{G, \Lambda}))$, with `leftRegularRep_injective`.
  - Corollary 5.6 (`toExelPardoCStarAlgebra_injective`,
    `epComplex_dense_subalgebra_of_cstarAlgebra`, `main.tex:513-515`): for every pseudo-free
    self-similar $k$-graph $(G, \Lambda)$ (and in particular whenever $G$ is amenable), the
    canonical $*$-homomorphism $\mathrm{EP}_{\mathbb{C}}(G, \Lambda) \to \mathcal{O}_{G, \Lambda}$
    is injective with dense image, realizing $\mathrm{EP}_{\mathbb{C}}(G, \Lambda)$ as a dense
    $*$-subalgebra of $\mathcal{O}_{G, \Lambda}$.
* **Part 2 (Definitions 5.8-5.9 and Theorem 5.10, `main.tex:530-555`)**:
  - Definition 5.8 (`EPGroupoid.trivialIsotropyUnits`, `EPGroupoid.IsTopologicallyPrincipal`,
    `main.tex:530-532`): topological principality of $\mathcal{G}_{G, \Lambda}$.
  - Definition 5.9 (`SelfSimilarKGraph.IsGAperiodic`, `main.tex:536-539`): $G$-aperiodicity of
    $(G, \Lambda)$.
  - `[li19, Lemma 3.12]` (`SelfSimilarKGraph.IsGAperiodic.isTopologicallyPrincipal`,
    `main.tex:547`): every pseudo-free $G$-aperiodic self-similar $k$-graph has topologically
    principal groupoid $\mathcal{G}_{G, \Lambda}$.
  - `[cla15, Theorem 3.2]` (`SteinbergAlgebra.exists_unitSpace_compactOpen_ker_of_not_injective`,
    `main.tex:549`): any non-injective $*$-homomorphism out of $A_R(\mathcal{G}_{G, \Lambda})$ for
    topologically principal $\mathcal{G}_{G, \Lambda}$ annihilates $r 1_K$ for some nonzero
    $r \in R$ and nonempty compact open $K \subseteq \mathcal{G}_{G, \Lambda}^{(0)}$.
  - Theorem 5.10 (`ExelPardoAlgebra.cuntzKrieger_uniqueness`, `main.tex:542-554`): the
    Cuntz-Krieger uniqueness theorem for $\mathrm{EP}_R(G, \Lambda)$.
-/

namespace Papers.arxiv_2202_06906

open scoped BigOperators InnerProductSpace
open Filter

universe u v w

public section

/-! ## Part 1: Left Regular $*$-Representation and Corollary 5.6 (`main.tex:511-515`) -/

section LeftRegularRepresentation

variable {k : ℕ} {G : Type v} [Group G] {Λ : Type u} [Countable Λ] [DecidableEq Λ]
  {Γ : KGraph k Λ}

/-- The Hilbert space $\ell^2(\mathcal{G}_{G, \Lambda})$ carrying the left regular
$*$-representation of the complex Steinberg algebra $A_{\mathbb{C}}(\mathcal{G}_{G, \Lambda})$. -/
abbrev RegularHilbertSpace (S : SelfSimilarKGraph G Γ) : Type (max u v) :=
  lp (fun _ : EPGroupoid S ↦ ℂ) 2

variable {S : SelfSimilarKGraph G Γ}

private theorem epGroupoid_comp_inv_cancel_left {α γ : EPGroupoid S} (hr : α.r = γ.r) :
    EPGroupoid.comp α (EPGroupoid.comp α.inv γ (by rw [EPGroupoid.s_inv]; exact hr))
      (by simp) = γ := by
  rw [← EPGroupoid.comp_assoc α α.inv γ (by simp) (by rw [EPGroupoid.s_inv]; exact hr)]
  exact EPGroupoid.ext_components (by simp [hr]) (by simp) (by simp)

private theorem epGroupoid_inv_comp_cancel_left {α δ : EPGroupoid S} (hs : α.s = δ.r) :
    EPGroupoid.comp α.inv (EPGroupoid.comp α δ hs) (by simp) = δ := by
  rw [← EPGroupoid.comp_assoc α.inv α δ (by simp) hs]
  exact EPGroupoid.ext_components (by simp [hs]) (by simp) (by simp)

private noncomputable def bisectionShiftFun (B : Set (EPGroupoid S))
    (ξ : EPGroupoid S → ℂ) (γ : EPGroupoid S) : ℂ :=
  by
    classical
    exact if h : ∃ α ∈ B, α.r = γ.r then
      ξ (EPGroupoid.comp h.choose.inv γ (by rw [EPGroupoid.s_inv]; exact h.choose_spec.2))
    else
      0

private theorem bisectionShiftFun_of_mem {B : Set (EPGroupoid S)}
    (hB : IsCompactOpenBisection S B) (ξ : EPGroupoid S → ℂ) {α γ : EPGroupoid S}
    (hα : α ∈ B) (hr : α.r = γ.r) :
    bisectionShiftFun B ξ γ =
      ξ (EPGroupoid.comp α.inv γ (by rw [EPGroupoid.s_inv]; exact hr)) := by
  classical
  have hex : ∃ a ∈ B, a.r = γ.r := ⟨α, hα, hr⟩
  simp only [bisectionShiftFun, hex, ↓reduceDIte]
  have hch : hex.choose = α :=
    hB.injOn_r hex.choose_spec.1 hα (hex.choose_spec.2.trans hr.symm)
  congr 1
  exact EPGroupoid.ext_components (by simp [hch]) (by simp [hch]) (by simp)

private theorem bisectionShiftFun_of_not_exists (B : Set (EPGroupoid S))
    (ξ : EPGroupoid S → ℂ) {γ : EPGroupoid S} (hnone : ∀ α ∈ B, α.r ≠ γ.r) :
    bisectionShiftFun B ξ γ = 0 := by
  classical
  have hnot : ¬ ∃ α ∈ B, α.r = γ.r := by
    rintro ⟨α, hα, hr⟩; exact hnone α hα hr
  simp only [bisectionShiftFun, hnot, ↓reduceDIte]

private theorem bisectionShiftFun_add {B : Set (EPGroupoid S)}
    (ξ η : EPGroupoid S → ℂ) :
    bisectionShiftFun B (ξ + η) = bisectionShiftFun B ξ + bisectionShiftFun B η := by
  classical
  ext γ
  by_cases h : ∃ α ∈ B, α.r = γ.r
  · simp [bisectionShiftFun, h]
  · simp [bisectionShiftFun, h]

private theorem bisectionShiftFun_smul {B : Set (EPGroupoid S)}
    (c : ℂ) (ξ : EPGroupoid S → ℂ) :
    bisectionShiftFun B (c • ξ) = c • bisectionShiftFun B ξ := by
  classical
  ext γ
  by_cases h : ∃ α ∈ B, α.r = γ.r
  · simp [bisectionShiftFun, h]
  · simp [bisectionShiftFun, h]

private def bisectionDom (B : Set (EPGroupoid S)) : Set (EPGroupoid S) :=
  { γ | ∃ α ∈ B, α.r = γ.r }

private noncomputable def bisectionMapBack {B : Set (EPGroupoid S)}
    (γ : bisectionDom B) : EPGroupoid S :=
  EPGroupoid.comp γ.2.choose.inv γ.1 (by rw [EPGroupoid.s_inv]; exact γ.2.choose_spec.2)

private theorem bisectionShiftFun_mem_dom {B : Set (EPGroupoid S)}
    (ξ : EPGroupoid S → ℂ) (γ : bisectionDom B) :
    bisectionShiftFun B ξ γ.1 = ξ (bisectionMapBack γ) := by
  classical
  have h : ∃ α ∈ B, α.r = γ.1.r := γ.2
  simp only [bisectionShiftFun, h, ↓reduceDIte]
  rfl

private theorem bisectionMapBack_injective {B : Set (EPGroupoid S)}
    (hB : IsCompactOpenBisection S B) :
    Function.Injective (bisectionMapBack (B := B)) := by
  intro γ₁ γ₂ hEq
  have hr : (bisectionMapBack γ₁).r = (bisectionMapBack γ₂).r := congrArg EPGroupoid.r hEq
  simp only [bisectionMapBack, EPGroupoid.r_comp, EPGroupoid.r_inv] at hr
  have hα : γ₁.2.choose = γ₂.2.choose :=
    hB.injOn_s γ₁.2.choose_spec.1 γ₂.2.choose_spec.1 hr
  have hγ_coc : (bisectionMapBack γ₁).gammaCocycle = (bisectionMapBack γ₂).gammaCocycle :=
    congrArg EPGroupoid.gammaCocycle hEq
  have hγ_s : (bisectionMapBack γ₁).s = (bisectionMapBack γ₂).s :=
    congrArg EPGroupoid.s hEq
  apply Subtype.ext
  have h1 : γ₁.1 = EPGroupoid.comp γ₁.2.choose (bisectionMapBack γ₁)
      (by simp [bisectionMapBack]) := (epGroupoid_comp_inv_cancel_left γ₁.2.choose_spec.2).symm
  have h2 : γ₂.1 = EPGroupoid.comp γ₂.2.choose (bisectionMapBack γ₂)
      (by simp [bisectionMapBack]) := (epGroupoid_comp_inv_cancel_left γ₂.2.choose_spec.2).symm
  rw [h1, h2]
  exact EPGroupoid.ext_components (by simp [hα]) (by simp [hα, hγ_coc]) (by simp [hγ_s])

private theorem memℓp_bisectionShiftFun {B : Set (EPGroupoid S)}
    (hB : IsCompactOpenBisection S B) (ξ : RegularHilbertSpace S) :
    Memℓp (bisectionShiftFun B ξ) 2 := by
  have hp0 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  rw [memℓp_gen_iff hp0]
  have hξ : Summable (fun δ : EPGroupoid S ↦ ‖ξ δ‖ ^ (2 : ENNReal).toReal) :=
    (memℓp_gen_iff hp0).mp ξ.2
  have hdom : Summable (fun γ : bisectionDom B ↦
      ‖bisectionShiftFun B ξ γ.1‖ ^ (2 : ENNReal).toReal) := by
    have hcomp := hξ.comp_injective (bisectionMapBack_injective hB)
    exact hcomp.congr fun γ ↦ by
      dsimp only [Function.comp_apply]
      rw [bisectionShiftFun_mem_dom]
  have hsupp : Set.indicator (bisectionDom B)
      (fun γ : EPGroupoid S ↦ ‖bisectionShiftFun B ξ γ‖ ^ (2 : ENNReal).toReal) =
      (fun γ : EPGroupoid S ↦ ‖bisectionShiftFun B ξ γ‖ ^ (2 : ENNReal).toReal) := by
    ext γ
    by_cases h : γ ∈ bisectionDom B
    · exact Set.indicator_of_mem h _
    · rw [Set.indicator_of_notMem h]
      have hnone : ∀ α ∈ B, α.r ≠ γ.r := fun α hα hr ↦ h ⟨α, hα, hr⟩
      rw [bisectionShiftFun_of_not_exists B ξ hnone, norm_zero, Real.zero_rpow (ne_of_gt hp0)]
  rw [← hsupp, ← summable_subtype_iff_indicator]
  exact hdom

private theorem norm_bisectionShift_le {B : Set (EPGroupoid S)}
    (hB : IsCompactOpenBisection S B) (ξ : RegularHilbertSpace S) :
    ‖(⟨bisectionShiftFun B ξ, memℓp_bisectionShiftFun hB ξ⟩ : RegularHilbertSpace S)‖ ≤
      ‖ξ‖ := by
  have hp0 : (0 : ℝ) < (2 : ENNReal).toReal := by norm_num
  let η : RegularHilbertSpace S := ⟨bisectionShiftFun B ξ, memℓp_bisectionShiftFun hB ξ⟩
  have hξ : Summable (fun δ : EPGroupoid S ↦ ‖ξ δ‖ ^ (2 : ENNReal).toReal) :=
    (memℓp_gen_iff hp0).mp ξ.2
  have hsq_le : ‖η‖ ^ (2 : ℝ) ≤ ‖ξ‖ ^ (2 : ℝ) := by
    have hη_eq : ‖η‖ ^ (2 : ENNReal).toReal =
        ∑' γ : EPGroupoid S, ‖η γ‖ ^ (2 : ENNReal).toReal := lp.norm_rpow_eq_tsum hp0 η
    have hξ_eq : ‖ξ‖ ^ (2 : ENNReal).toReal =
        ∑' δ : EPGroupoid S, ‖ξ δ‖ ^ (2 : ENNReal).toReal := lp.norm_rpow_eq_tsum hp0 ξ
    have htwo : (2 : ENNReal).toReal = (2 : ℝ) := by norm_num
    rw [← htwo, hη_eq, hξ_eq]
    have hsupp : Function.support (fun γ : EPGroupoid S ↦ ‖η γ‖ ^ (2 : ENNReal).toReal) ⊆
        bisectionDom B := by
      intro γ hγ
      by_contra hnot
      have hnone : ∀ α ∈ B, α.r ≠ γ.r := fun α hα hr ↦ hnot ⟨α, hα, hr⟩
      apply hγ
      change ‖bisectionShiftFun B ξ γ‖ ^ (2 : ENNReal).toReal = 0
      rw [bisectionShiftFun_of_not_exists B ξ hnone, norm_zero, Real.zero_rpow (ne_of_gt hp0)]
    rw [← tsum_subtype_eq_of_support_subset hsupp]
    have hcongr : (∑' γ : bisectionDom B, ‖η γ.1‖ ^ (2 : ENNReal).toReal) =
        ∑' γ : bisectionDom B, ‖ξ (bisectionMapBack γ)‖ ^ (2 : ENNReal).toReal :=
      tsum_congr fun γ ↦ by
        change ‖bisectionShiftFun B ξ γ.1‖ ^ (2 : ENNReal).toReal = _
        rw [bisectionShiftFun_mem_dom]
    rw [hcongr]
    exact tsum_comp_le_tsum_of_inj hξ (fun δ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      (bisectionMapBack_injective hB)
  rw [Real.rpow_two, Real.rpow_two] at hsq_le
  nlinarith [norm_nonneg η, norm_nonneg ξ]

/-- Left translation partial isometry on $\ell^2(\mathcal{G}_{G, \Lambda})$ associated to a
compact open bisection $B \subseteq \mathcal{G}_{G, \Lambda}$. -/
noncomputable def bisectionLeftOp (B : Set (EPGroupoid S))
    (hB : IsCompactOpenBisection S B) :
    RegularHilbertSpace S →L[ℂ] RegularHilbertSpace S :=
  LinearMap.mkContinuous
    { toFun := fun ξ ↦ ⟨bisectionShiftFun B ξ, memℓp_bisectionShiftFun hB ξ⟩
      map_add' := fun ξ η ↦ lp.ext (bisectionShiftFun_add (B := B) ξ η)
      map_smul' := fun c ξ ↦ lp.ext (bisectionShiftFun_smul (B := B) c ξ) }
    1
    (fun ξ ↦ by
      change ‖(⟨bisectionShiftFun B ξ, memℓp_bisectionShiftFun hB ξ⟩ : RegularHilbertSpace S)‖ ≤
        1 * ‖ξ‖
      rw [one_mul]
      exact norm_bisectionShift_le hB ξ)

theorem bisectionLeftOp_apply_of_mem {B : Set (EPGroupoid S)}
    (hB : IsCompactOpenBisection S B) (ξ : RegularHilbertSpace S) {α γ : EPGroupoid S}
    (hα : α ∈ B) (hr : α.r = γ.r) :
    bisectionLeftOp B hB ξ γ =
      ξ (EPGroupoid.comp α.inv γ (by rw [EPGroupoid.s_inv]; exact hr)) :=
  bisectionShiftFun_of_mem hB ξ hα hr

theorem bisectionLeftOp_apply_of_not_exists {B : Set (EPGroupoid S)}
    (hB : IsCompactOpenBisection S B) (ξ : RegularHilbertSpace S) {γ : EPGroupoid S}
    (hnone : ∀ α ∈ B, α.r ≠ γ.r) :
    bisectionLeftOp B hB ξ γ = 0 :=
  bisectionShiftFun_of_not_exists B ξ hnone

private theorem bisectionLeftOp_apply_mem_dom {B : Set (EPGroupoid S)}
    (hB : IsCompactOpenBisection S B) (ξ : RegularHilbertSpace S) (γ : bisectionDom B) :
    bisectionLeftOp B hB ξ γ.1 = ξ (bisectionMapBack γ) :=
  bisectionShiftFun_mem_dom ξ γ

private theorem bisectionLeftOp_apply_eq_finsum {B : Set (EPGroupoid S)}
    (hB : IsCompactOpenBisection S B) (ξ : RegularHilbertSpace S) (γ : EPGroupoid S) :
    bisectionLeftOp B hB ξ γ =
      ∑ᶠ α : { α : EPGroupoid S // α.r = γ.r },
        Set.indicator B (fun _ ↦ (1 : ℂ)) α.1 *
          ξ (EPGroupoid.comp α.1.inv γ (by rw [EPGroupoid.s_inv]; exact α.2)) := by
  by_cases hex : ∃ α ∈ B, α.r = γ.r
  · rcases hex with ⟨α, hα, hr⟩
    rw [bisectionLeftOp_apply_of_mem hB ξ hα hr,
      finsum_eq_single _ (⟨α, hr⟩ : { a : EPGroupoid S // a.r = γ.r })]
    · rw [Set.indicator_of_mem hα, one_mul]
    · intro a ha
      have hnot : a.1 ∉ B := fun hmem ↦
        ha (Subtype.ext (hB.injOn_r hmem hα (a.2.trans hr.symm)))
      rw [Set.indicator_of_notMem hnot, zero_mul]
  · push Not at hex
    rw [bisectionLeftOp_apply_of_not_exists hB ξ hex]
    symm
    refine finsum_eq_zero_of_forall_eq_zero fun α ↦ ?_
    rw [Set.indicator_of_notMem (fun hmem ↦ hex α.1 hmem α.2), zero_mul]

private theorem bisectionLeftOp_mul (hpf : S.IsPseudoFree) {B C : Set (EPGroupoid S)}
    (hB : IsCompactOpenBisection S B) (hC : IsCompactOpenBisection S C) :
    bisectionLeftOp (S.bisectionMul B C) (hB.mul hpf hC) =
      bisectionLeftOp B hB * bisectionLeftOp C hC := by
  ext ξ γ
  change bisectionLeftOp (S.bisectionMul B C) (hB.mul hpf hC) ξ γ =
    bisectionLeftOp B hB (bisectionLeftOp C hC ξ) γ
  by_cases hα : ∃ α ∈ B, α.r = γ.r
  · rcases hα with ⟨α, hαB, hαr⟩
    rw [bisectionLeftOp_apply_of_mem hB _ hαB hαr]
    set δ := EPGroupoid.comp α.inv γ (by rw [EPGroupoid.s_inv]; exact hαr)
    by_cases hβ : ∃ β ∈ C, β.r = δ.r
    · rcases hβ with ⟨β, hβC, hβr⟩
      rw [bisectionLeftOp_apply_of_mem hC ξ hβC hβr]
      have hαβ : α.s = β.r := by simpa [δ] using hβr.symm
      have hmem : EPGroupoid.comp α β hαβ ∈ S.bisectionMul B C :=
        S.mem_bisectionMul_iff.mpr ⟨α, hαB, β, hβC, hαβ, rfl⟩
      rw [bisectionLeftOp_apply_of_mem (hB.mul hpf hC) ξ hmem (by simp [hαr])]
      exact congrArg (fun x ↦ ξ x) (EPGroupoid.ext_components
        (by rw [EPGroupoid.r_comp, EPGroupoid.r_inv, EPGroupoid.s_comp,
          EPGroupoid.r_comp, EPGroupoid.r_inv])
        (by simp [δ, mul_inv_rev, mul_assoc])
        (by simp [δ]))
    · push Not at hβ
      rw [bisectionLeftOp_apply_of_not_exists hC ξ hβ]
      refine bisectionLeftOp_apply_of_not_exists (hB.mul hpf hC) ξ fun η hη hηr ↦ ?_
      rcases S.mem_bisectionMul_iff.mp hη with ⟨α', hα'B, β', hβ'C, hα'β', rfl⟩
      have hαeq : α' = α := hB.injOn_r hα'B hαB (by simpa using hηr.trans hαr.symm)
      subst hαeq
      exact hβ β' hβ'C (by simpa [δ] using hα'β'.symm)
  · push Not at hα
    rw [bisectionLeftOp_apply_of_not_exists hB _ hα]
    refine bisectionLeftOp_apply_of_not_exists (hB.mul hpf hC) ξ fun η hη hηr ↦ ?_
    rcases S.mem_bisectionMul_iff.mp hη with ⟨α', hα'B, _, _, _, rfl⟩
    exact hα α' hα'B (by simpa using hηr)

private theorem bisectionLeftOp_adjoint {B : Set (EPGroupoid S)}
    (hB : IsCompactOpenBisection S B) :
    ContinuousLinearMap.adjoint (bisectionLeftOp B hB) =
      bisectionLeftOp (EPGroupoid.inv '' B) hB.inv := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro ξ η
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  let e : bisectionDom (EPGroupoid.inv '' B) ≃ bisectionDom B :=
    { toFun := fun δ ↦
        ⟨bisectionMapBack δ, by
          rcases δ.2.choose_spec.1 with ⟨α, hαB, hαinv⟩
          refine ⟨α, hαB, ?_⟩
          rw [bisectionMapBack, EPGroupoid.r_comp, EPGroupoid.r_inv, ← hαinv, EPGroupoid.s_inv]⟩
      invFun := fun γ ↦
        ⟨bisectionMapBack γ, by
          refine ⟨γ.2.choose.inv, ⟨γ.2.choose, γ.2.choose_spec.1, rfl⟩, ?_⟩
          simp [bisectionMapBack]⟩
      left_inv := fun δ ↦ by
        apply Subtype.ext
        rcases δ.2.choose_spec.1 with ⟨α, hαB, hαinv⟩
        set γ : bisectionDom B :=
          ⟨bisectionMapBack δ, ⟨α, hαB, by
            rw [bisectionMapBack, EPGroupoid.r_comp, EPGroupoid.r_inv, ← hαinv, EPGroupoid.s_inv]⟩⟩
        have hch2 : γ.2.choose = α :=
          hB.injOn_r γ.2.choose_spec.1 hαB
            (γ.2.choose_spec.2.trans (by
              rw [show γ.1 = bisectionMapBack δ from rfl, bisectionMapBack,
                EPGroupoid.r_comp, EPGroupoid.r_inv, ← hαinv, EPGroupoid.s_inv]))
        change bisectionMapBack γ = δ.1
        have hδr : α.s = δ.1.r := by
          have := δ.2.choose_spec.2
          rw [← hαinv, EPGroupoid.r_inv] at this
          exact this
        have h1 : bisectionMapBack δ = EPGroupoid.comp α δ.1 hδr :=
          EPGroupoid.ext_components
            (by rw [bisectionMapBack, EPGroupoid.r_comp, EPGroupoid.r_inv, ← hαinv,
              EPGroupoid.s_inv, EPGroupoid.r_comp])
            (by rw [bisectionMapBack, EPGroupoid.gammaCocycle_comp, EPGroupoid.gammaCocycle_inv,
              ← hαinv, EPGroupoid.gammaCocycle_inv, inv_inv, EPGroupoid.gammaCocycle_comp])
            (by simp [bisectionMapBack])
        exact EPGroupoid.ext_components
          (by rw [bisectionMapBack, EPGroupoid.r_comp, EPGroupoid.r_inv, hch2, hδr])
          (by
            rw [bisectionMapBack, EPGroupoid.gammaCocycle_comp, EPGroupoid.gammaCocycle_inv,
              hch2, show γ.1 = bisectionMapBack δ from rfl, h1, EPGroupoid.gammaCocycle_comp,
              inv_mul_cancel_left])
          (by
            rw [bisectionMapBack, EPGroupoid.s_comp, show γ.1 = bisectionMapBack δ from rfl,
              bisectionMapBack, EPGroupoid.s_comp])
      right_inv := fun γ ↦ by
        apply Subtype.ext
        set α := γ.2.choose
        have hαB : α ∈ B := γ.2.choose_spec.1
        have hαr : α.r = γ.1.r := γ.2.choose_spec.2
        have hαs_eq : α.s = (bisectionMapBack γ).r := by
          rw [bisectionMapBack, EPGroupoid.r_comp, EPGroupoid.r_inv]
        set δ : bisectionDom (EPGroupoid.inv '' B) :=
          ⟨bisectionMapBack γ, ⟨α.inv, ⟨α, hαB, rfl⟩, by rw [EPGroupoid.r_inv]; exact hαs_eq⟩⟩
        have hch : δ.2.choose = α.inv :=
          hB.inv.injOn_r δ.2.choose_spec.1 ⟨α, hαB, rfl⟩
            (δ.2.choose_spec.2.trans (by rw [EPGroupoid.r_inv]; exact hαs_eq.symm))
        change bisectionMapBack δ = γ.1
        have h1 : bisectionMapBack δ = EPGroupoid.comp α (bisectionMapBack γ) hαs_eq :=
          EPGroupoid.ext_components
            (by rw [bisectionMapBack, EPGroupoid.r_comp, hch, EPGroupoid.inv_inv,
              EPGroupoid.r_comp])
            (by rw [bisectionMapBack, EPGroupoid.gammaCocycle_comp, hch, EPGroupoid.inv_inv,
              show δ.1 = bisectionMapBack γ from rfl, EPGroupoid.gammaCocycle_comp])
            (by rw [bisectionMapBack, EPGroupoid.s_comp, show δ.1 = bisectionMapBack γ from rfl,
              EPGroupoid.s_comp])
        rw [h1]
        exact epGroupoid_comp_inv_cancel_left hαr }
  have hsupp_l : Function.support
      (fun δ : EPGroupoid S ↦ ⟪bisectionLeftOp (EPGroupoid.inv '' B) hB.inv ξ δ, η δ⟫_ℂ) ⊆
      bisectionDom (EPGroupoid.inv '' B) := by
    intro δ hδ
    by_contra hnot
    have hnone : ∀ α ∈ EPGroupoid.inv '' B, α.r ≠ δ.r := fun α hα hr ↦ hnot ⟨α, hα, hr⟩
    apply hδ
    dsimp only
    rw [bisectionLeftOp_apply_of_not_exists hB.inv ξ hnone, inner_zero_left]
  have hsupp_r : Function.support
      (fun γ : EPGroupoid S ↦ ⟪ξ γ, bisectionLeftOp B hB η γ⟫_ℂ) ⊆
      bisectionDom B := by
    intro γ hγ
    by_contra hnot
    have hnone : ∀ α ∈ B, α.r ≠ γ.r := fun α hα hr ↦ hnot ⟨α, hα, hr⟩
    apply hγ
    dsimp only
    rw [bisectionLeftOp_apply_of_not_exists hB η hnone, inner_zero_right]
  rw [← tsum_subtype_eq_of_support_subset hsupp_l, ← tsum_subtype_eq_of_support_subset hsupp_r,
    ← e.tsum_eq]
  refine tsum_congr fun δ ↦ ?_
  rw [bisectionLeftOp_apply_mem_dom hB.inv ξ δ, bisectionLeftOp_apply_mem_dom hB η (e δ)]
  have heq_inv : bisectionMapBack (e δ) = δ.1 := congrArg Subtype.val (e.left_inv δ)
  rw [heq_inv]
  rfl

private theorem finite_r_fiber_support_complex {hpf : S.IsPseudoFree}
    (f : SteinbergAlgebra ℂ S hpf) (γ : EPGroupoid S) :
    Set.Finite { α : { α : EPGroupoid S // α.r = γ.r } | f.val α.1 ≠ 0 } := by
  induction f using SteinbergAlgebra.induction with
  | bisection B hB =>
    refine Set.Subsingleton.finite fun α₁ hα₁ α₂ hα₂ ↦ Subtype.ext ?_
    have h1 : α₁.1 ∈ B := by
      by_contra hnot
      exact hα₁ (by rw [SteinbergAlgebra.indicatorBisection_val, Set.indicator_of_notMem hnot])
    have h2 : α₂.1 ∈ B := by
      by_contra hnot
      exact hα₂ (by rw [SteinbergAlgebra.indicatorBisection_val, Set.indicator_of_notMem hnot])
    exact hB.injOn_r h1 h2 (α₁.2.trans α₂.2.symm)
  | zero => simp
  | add x y ihx ihy =>
    refine (ihx.union ihy).subset fun α hα ↦ ?_
    by_contra hnot
    rw [Set.mem_union, not_or] at hnot
    simp only [Set.mem_ofPred_eq, not_not] at hnot
    exact hα (by rw [SteinbergAlgebra.add_val, hnot.1, hnot.2, add_zero])
  | smul c x ih =>
    refine ih.subset fun α hα h0 ↦
      hα (by rw [SteinbergAlgebra.smul_val, h0, mul_zero])

private theorem finite_conv_hilbert_support {hpf : S.IsPseudoFree}
    (f : SteinbergAlgebra ℂ S hpf) (ξ : RegularHilbertSpace S) (γ : EPGroupoid S) :
    (Function.support fun α : { α : EPGroupoid S // α.r = γ.r } ↦
      f.val α.1 * ξ (EPGroupoid.comp α.1.inv γ (by rw [EPGroupoid.s_inv]; exact α.2))).Finite :=
  (finite_r_fiber_support_complex f γ).subset fun _ hα h0 ↦
    hα (by dsimp; rw [h0, zero_mul])

private theorem exists_leftRegularOp {hpf : S.IsPseudoFree}
    (f : SteinbergAlgebra ℂ S hpf) :
    ∃ T : RegularHilbertSpace S →L[ℂ] RegularHilbertSpace S,
      ∀ (ξ : RegularHilbertSpace S) (γ : EPGroupoid S),
        T ξ γ = ∑ᶠ α : { α : EPGroupoid S // α.r = γ.r },
          f.val α.1 * ξ (EPGroupoid.comp α.1.inv γ (by rw [EPGroupoid.s_inv]; exact α.2)) := by
  induction f using SteinbergAlgebra.induction with
  | bisection B hB =>
    refine ⟨bisectionLeftOp B hB, fun ξ γ ↦ ?_⟩
    rw [SteinbergAlgebra.indicatorBisection_val]
    exact bisectionLeftOp_apply_eq_finsum hB ξ γ
  | zero =>
    exact ⟨0, fun ξ γ ↦ by simp⟩
  | add x y ihx ihy =>
    rcases ihx with ⟨Tx, hTx⟩
    rcases ihy with ⟨Ty, hTy⟩
    refine ⟨Tx + Ty, fun ξ γ ↦ ?_⟩
    change Tx ξ γ + Ty ξ γ = _
    rw [hTx, hTy]
    simp_rw [SteinbergAlgebra.add_val, add_mul]
    exact (finsum_add_distrib (finite_conv_hilbert_support x ξ γ)
      (finite_conv_hilbert_support y ξ γ)).symm
  | smul c x ihx =>
    rcases ihx with ⟨Tx, hTx⟩
    refine ⟨c • Tx, fun ξ γ ↦ ?_⟩
    change c * Tx ξ γ = _
    rw [hTx]
    simp_rw [SteinbergAlgebra.smul_val, mul_assoc]
    exact mul_finsum' _ c (finite_conv_hilbert_support x ξ γ)

variable (S)

/-- The left regular operator of an element $f \in A_{\mathbb{C}}(\mathcal{G}_{G, \Lambda})$ on
$\ell^2(\mathcal{G}_{G, \Lambda})$, characterized by
$$(\lambda(f)\xi)(\gamma) = \sum_{r(\alpha) = r(\gamma)} f(\alpha)\,\xi(\alpha^{-1}\gamma).$$ -/
noncomputable def leftRegularOp (hpf : S.IsPseudoFree) (f : SteinbergAlgebra ℂ S hpf) :
    RegularHilbertSpace S →L[ℂ] RegularHilbertSpace S :=
  (exists_leftRegularOp f).choose

theorem leftRegularOp_apply {hpf : S.IsPseudoFree} (f : SteinbergAlgebra ℂ S hpf)
    (ξ : RegularHilbertSpace S) (γ : EPGroupoid S) :
    leftRegularOp S hpf f ξ γ =
      ∑ᶠ α : { α : EPGroupoid S // α.r = γ.r },
        f.val α.1 * ξ (EPGroupoid.comp α.1.inv γ (by rw [EPGroupoid.s_inv]; exact α.2)) :=
  (exists_leftRegularOp f).choose_spec ξ γ

private theorem leftRegularOp_indicatorBisection {hpf : S.IsPseudoFree}
    {B : Set (EPGroupoid S)} (hB : IsCompactOpenBisection S B) :
    leftRegularOp S hpf (SteinbergAlgebra.indicatorBisection ℂ S hpf B hB) =
      bisectionLeftOp B hB := by
  ext ξ γ
  rw [leftRegularOp_apply, SteinbergAlgebra.indicatorBisection_val,
    bisectionLeftOp_apply_eq_finsum hB]

private theorem leftRegularOp_zero (hpf : S.IsPseudoFree) :
    leftRegularOp S hpf 0 = 0 := by
  ext ξ γ; simp [leftRegularOp_apply]

private theorem leftRegularOp_add {hpf : S.IsPseudoFree}
    (f g : SteinbergAlgebra ℂ S hpf) :
    leftRegularOp S hpf (f + g) = leftRegularOp S hpf f + leftRegularOp S hpf g := by
  ext ξ γ
  change leftRegularOp S hpf (f + g) ξ γ =
    leftRegularOp S hpf f ξ γ + leftRegularOp S hpf g ξ γ
  rw [leftRegularOp_apply, leftRegularOp_apply, leftRegularOp_apply]
  simp_rw [SteinbergAlgebra.add_val, add_mul]
  exact finsum_add_distrib (finite_conv_hilbert_support f ξ γ)
    (finite_conv_hilbert_support g ξ γ)

private theorem leftRegularOp_smul {hpf : S.IsPseudoFree}
    (c : ℂ) (f : SteinbergAlgebra ℂ S hpf) :
    leftRegularOp S hpf (c • f) = c • leftRegularOp S hpf f := by
  ext ξ γ
  change leftRegularOp S hpf (c • f) ξ γ = c * leftRegularOp S hpf f ξ γ
  rw [leftRegularOp_apply, leftRegularOp_apply]
  simp_rw [SteinbergAlgebra.smul_val, mul_assoc]
  exact (mul_finsum' _ c (finite_conv_hilbert_support f ξ γ)).symm

private theorem leftRegularOp_mul {hpf : S.IsPseudoFree}
    (f g : SteinbergAlgebra ℂ S hpf) :
    leftRegularOp S hpf (f * g) = leftRegularOp S hpf f * leftRegularOp S hpf g := by
  induction f using SteinbergAlgebra.induction with
  | bisection B hB =>
    induction g using SteinbergAlgebra.induction with
    | bisection C hC =>
      rw [SteinbergAlgebra.indicatorBisection_mul_indicatorBisection,
        leftRegularOp_indicatorBisection, leftRegularOp_indicatorBisection,
        leftRegularOp_indicatorBisection]
      exact bisectionLeftOp_mul hpf hB hC
    | zero => simp [leftRegularOp_zero]
    | add x y ihx ihy =>
      rw [mul_add, leftRegularOp_add, leftRegularOp_add, mul_add, ihx, ihy]
    | smul c x ihx =>
      rw [mul_smul_comm, leftRegularOp_smul, leftRegularOp_smul, mul_smul_comm, ihx]
  | zero => simp [leftRegularOp_zero]
  | add x y ihx ihy =>
    rw [add_mul, leftRegularOp_add, leftRegularOp_add, add_mul, ihx, ihy]
  | smul c x ihx =>
    rw [smul_mul_assoc, leftRegularOp_smul, leftRegularOp_smul, smul_mul_assoc, ihx]

private theorem leftRegularOp_star {hpf : S.IsPseudoFree}
    (f : SteinbergAlgebra ℂ S hpf) :
    leftRegularOp S hpf (star f) = star (leftRegularOp S hpf f) := by
  induction f using SteinbergAlgebra.induction with
  | bisection B hB =>
    rw [SteinbergAlgebra.star_indicatorBisection, leftRegularOp_indicatorBisection,
      leftRegularOp_indicatorBisection, ContinuousLinearMap.star_eq_adjoint,
      bisectionLeftOp_adjoint]
  | zero =>
    rw [star_zero, leftRegularOp_zero, ContinuousLinearMap.star_eq_adjoint, map_zero]
  | add x y ihx ihy =>
    rw [star_add, leftRegularOp_add, leftRegularOp_add, ContinuousLinearMap.star_eq_adjoint,
      map_add, ← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint,
      ihx, ihy]
  | smul c x ihx =>
    rw [star_smul, leftRegularOp_smul, leftRegularOp_smul, star_smul, ihx]

/-- The left regular $*$-representation
$\lambda : A_{\mathbb{C}}(\mathcal{G}_{G, \Lambda}) \to⋆ₙₐ[\mathbb{C}]
\mathcal{B}(\ell^2(\mathcal{G}_{G, \Lambda}))$. -/
noncomputable def leftRegularRep (hpf : S.IsPseudoFree) :
    SteinbergAlgebra ℂ S hpf →⋆ₙₐ[ℂ]
      (RegularHilbertSpace S →L[ℂ] RegularHilbertSpace S) where
  toFun := leftRegularOp S hpf
  map_mul' := leftRegularOp_mul S
  map_zero' := leftRegularOp_zero S hpf
  map_add' := leftRegularOp_add S
  map_smul' := leftRegularOp_smul S
  map_star' := leftRegularOp_star S

@[simp]
theorem leftRegularRep_apply {hpf : S.IsPseudoFree} (f : SteinbergAlgebra ℂ S hpf) :
    leftRegularRep S hpf f = leftRegularOp S hpf f := by rfl

/-- Evaluation of $\lambda(f)$ on a unit basis vector $\delta_{s(\gamma)}$ recovers $f(\gamma)$. -/
theorem leftRegularRep_apply_single_unit [DecidableEq (EPGroupoid S)] {hpf : S.IsPseudoFree}
    (f : SteinbergAlgebra ℂ S hpf) (γ : EPGroupoid S) :
    leftRegularRep S hpf f (lp.single 2 (EPGroupoid.unit S γ.s) (1 : ℂ)) γ = f.val γ := by
  rw [leftRegularRep_apply, leftRegularOp_apply,
    finsum_eq_single _ (⟨γ, rfl⟩ : { α : EPGroupoid S // α.r = γ.r })]
  · simp
  · intro α hα
    have hne : EPGroupoid.comp α.1.inv γ (by rw [EPGroupoid.s_inv]; exact α.2) ≠
        EPGroupoid.unit S γ.s := by
      intro heq
      apply hα
      apply Subtype.ext
      have h1 : EPGroupoid.comp α.1
          (EPGroupoid.comp α.1.inv γ (by rw [EPGroupoid.s_inv]; exact α.2)) (by simp) = γ :=
        epGroupoid_comp_inv_cancel_left α.2
      have h2 : α.1 = EPGroupoid.comp α.1
          (EPGroupoid.comp α.1.inv γ (by rw [EPGroupoid.s_inv]; exact α.2)) (by simp) :=
        EPGroupoid.ext_components (by simp)
          (by rw [EPGroupoid.gammaCocycle_comp, congrArg EPGroupoid.gammaCocycle heq,
            EPGroupoid.gammaCocycle_unit, mul_one])
          (by rw [EPGroupoid.s_comp, congrArg EPGroupoid.s heq, EPGroupoid.s_unit,
            ← EPGroupoid.r_inv, ← EPGroupoid.r_comp α.1.inv γ (by rw [EPGroupoid.s_inv]; exact α.2),
            congrArg EPGroupoid.r heq, EPGroupoid.r_unit])
      exact h2.trans h1
    rw [lp.single_apply_ne (hij := hne), mul_zero]

/-- Faithfulness of the left regular $*$-representation
$\lambda : A_{\mathbb{C}}(\mathcal{G}_{G, \Lambda}) \to⋆ₙₐ[\mathbb{C}]
\mathcal{B}(\ell^2(\mathcal{G}_{G, \Lambda}))$. -/
theorem leftRegularRep_injective (hpf : S.IsPseudoFree) :
    Function.Injective (leftRegularRep S hpf) := by
  classical
  intro f g hfg
  ext γ
  have h1 := congrArg (fun T : RegularHilbertSpace S →L[ℂ] RegularHilbertSpace S ↦
    T (lp.single 2 (EPGroupoid.unit S γ.s) (1 : ℂ)) γ) hfg
  simpa only [leftRegularRep_apply_single_unit] using h1

/-- Corollary 5.6 (`main.tex:513-515`), injectivity part:
for every pseudo-free self-similar $k$-graph $(G, \Lambda)$ (and in particular whenever $G$ is
amenable, as in the paper's proof via `[li18, Theorem 5.9]` and `[ste10, Theorem 6.7]`), the
canonical $*$-algebra homomorphism $\mathrm{EP}_{\mathbb{C}}(G, \Lambda) \to
\mathcal{O}_{G, \Lambda}$ is injective. -/
theorem toExelPardoCStarAlgebra_injective (hpf : S.IsPseudoFree) :
    Function.Injective (toExelPardoCStarAlgebra S) := by
  let π : ExelPardoAlgebra ℂ S →⋆ₙₐ[ℂ]
      (RegularHilbertSpace S →L[ℂ] RegularHilbertSpace S) :=
    (leftRegularRep S hpf).comp
      (exelPardoStarAlgEquivSteinberg ℂ S hpf).toNonUnitalStarAlgHom
  have hπ : Function.Injective π :=
    (leftRegularRep_injective S hpf).comp (exelPardoStarAlgEquivSteinberg ℂ S hpf).injective
  exact toExelPardoCStarAlgebra_injective_of_exists_faithful_cstar_rep S π hπ

/-- Corollary 5.6 (`main.tex:513-515`):
for every pseudo-free self-similar $k$-graph $(G, \Lambda)$ (and in particular whenever $G$ is
amenable), $\mathrm{EP}_{\mathbb{C}}(G, \Lambda)$ embeds as a dense $*$-subalgebra of the
universal $C^*$-algebra $\mathcal{O}_{G, \Lambda}$. -/
theorem epComplex_dense_subalgebra_of_cstarAlgebra (hpf : S.IsPseudoFree) :
    Function.Injective (toExelPardoCStarAlgebra S) ∧
      DenseRange (toExelPardoCStarAlgebra S) :=
  ⟨toExelPardoCStarAlgebra_injective S hpf, denseRange_toExelPardoCStarAlgebra S⟩

end LeftRegularRepresentation

/-! ## Part 2: Definitions 5.8-5.9 and Cuntz-Krieger Uniqueness (Theorem 5.10) -/

section CuntzKriegerUniqueness

variable {k : ℕ} {G : Type v} [Group G] {Λ : Type u} [Countable Λ] [DecidableEq Λ]
  {Γ : KGraph k Λ}

namespace EPGroupoid

/-- The set of units in $\mathcal{G}_{G, \Lambda}^{(0)}$ with trivial isotropy group
$\{u \in \mathcal{G}_{G, \Lambda}^{(0)} : s^{-1}(u) \cap r^{-1}(u) = \{u\}\}$
(Definition 5.8, `main.tex:530-532`). -/
def trivialIsotropyUnits (S : SelfSimilarKGraph G Γ) : Set (EPGroupoid.unitSpace S) :=
  { u | ∀ α : EPGroupoid S, α.s = u.1.s → α.r = u.1.r → α = u.1 }

/-- Definition 5.8 (`main.tex:530-532`): the groupoid $\mathcal{G}_{G, \Lambda}$ is
*topologically principal* if the set of units with trivial isotropy group is dense in
$\mathcal{G}_{G, \Lambda}^{(0)}$. -/
def IsTopologicallyPrincipal (S : SelfSimilarKGraph G Γ) : Prop :=
  Dense (EPGroupoid.trivialIsotropyUnits S)

end EPGroupoid

namespace SelfSimilarKGraph

/-- Definition 5.9 (`main.tex:536-539`): a self-similar $k$-graph $(G, \Lambda)$ is
*$G$-aperiodic* if for every vertex $v \in \Lambda^0$ there exists an infinite path
$x \in v\Lambda^\infty$ such that $x(p, \infty) = g \cdot x(q, \infty)$ implies
$g = e_G$ and $p = q$ for all $g \in G$ and $p, q \in \mathbb{N}^k$. -/
def IsGAperiodic (S : SelfSimilarKGraph G Γ) : Prop :=
  ∀ v : Λ, Γ.d v = 0 →
    ∃ x : Γ.InfinitePath, x.r = v ∧
      ∀ (g : G) (p q : Fin k → ℕ),
        x.shift p = S.actInfinitePath g (x.shift q) → g = 1 ∧ p = q

private theorem unit_mem_basicSet_self_of_prepend {S : SelfSimilarKGraph G Γ}
    (μ : Λ) (x : Γ.InfinitePath) (hx : Γ.s μ = x.r) :
    EPGroupoid.unit S (x.prepend μ hx) ∈ S.basicSet μ 1 μ := by
  have hμ : Γ.s μ = S.act 1 (Γ.s μ) := by rw [S.one_act]
  have heq : EPGroupoid.unit S (x.prepend μ hx) = EPGroupoid.ofParams S μ μ 1 x hμ hx := by
    refine EPGroupoid.ext_components ?_ ?_ ?_
    · rw [EPGroupoid.r_unit, EPGroupoid.r_ofParams]
      simp only [S.one_actInfinitePath]
    · rw [EPGroupoid.gammaCocycle_unit, EPGroupoid.gammaCocycle_ofParams]
      apply TailSemidirect.ext
      · rw [TailSemidirect.one_tail, S.phiInfClass_one, map_one]
      · rw [TailSemidirect.one_deg, sub_self]
    · rw [EPGroupoid.s_unit, EPGroupoid.s_ofParams]
  rw [heq]
  exact S.ofParams_mem_basicSet μ μ 1 x hμ hx

private theorem unit_mem_basicSet_self_iff {S : SelfSimilarKGraph G Γ}
    (μ : Λ) (x : Γ.InfinitePath) :
    EPGroupoid.unit S x ∈ S.basicSet μ 1 μ ↔ x ∈ Γ.cylinder μ := by
  constructor
  · intro hmem
    have hseg := S.s_seg_of_mem_basicSet hmem
    simpa [KGraph.mem_cylinder_iff] using hseg
  · intro hcyl
    rw [KGraph.mem_cylinder_iff] at hcyl
    have hx : Γ.s μ = (x.shift (Γ.d μ)).r := by rw [x.r_shift, hcyl]
    have hpre : (x.shift (Γ.d μ)).prepend μ hx = x :=
      (KGraph.InfinitePath.prepend_congr_path hcyl.symm _ _).trans (x.prepend_seg_zero_shift _)
    rw [← hpre]
    exact unit_mem_basicSet_self_of_prepend μ (x.shift (Γ.d μ)) hx

/-- `[li19, Lemma 3.12]` (cited in `main.tex:547`):
if $(G, \Lambda)$ is pseudo-free and $G$-aperiodic, then the groupoid
$\mathcal{G}_{G, \Lambda}$ is topologically principal. -/
theorem IsGAperiodic.isTopologicallyPrincipal {S : SelfSimilarKGraph G Γ}
    (hpf : S.IsPseudoFree) (hap : S.IsGAperiodic) :
    EPGroupoid.IsTopologicallyPrincipal S := by
  rw [EPGroupoid.IsTopologicallyPrincipal, dense_iff_inter_open]
  intro U hUo ⟨u₀, hu₀U⟩
  rw [isOpen_induced_iff] at hUo
  rcases hUo with ⟨W, hWo, rfl⟩
  rw [hpf.isTopologicalBasis_basicSetFamily.isOpen_iff] at hWo
  rcases hWo u₀.1 hu₀U with ⟨_, ⟨μ, ν, g, _, rfl⟩, hu₀B, hBW⟩
  have hcond : μ = ν ∧ g = 1 := by
    by_contra hne
    exact Set.disjoint_left.mp (hpf.basicSet_disjoint_unitSpace_of_ne hne) hu₀B u₀.2
  rcases hcond with ⟨rfl, rfl⟩
  obtain ⟨x, hxr, hxap⟩ := hap (Γ.s μ) (Γ.d_s μ)
  let y : Γ.InfinitePath := x.prepend μ hxr.symm
  let u : EPGroupoid.unitSpace S :=
    ⟨EPGroupoid.unit S y, EPGroupoid.mem_unitSpace_iff_exists.mpr ⟨y, rfl⟩⟩
  refine ⟨u, ?_, ?_⟩
  · exact hBW (unit_mem_basicSet_self_of_prepend μ x hxr.symm)
  · intro α hαs hαr
    simp only [u, EPGroupoid.s_unit, EPGroupoid.r_unit] at hαs hαr ⊢
    rcases α.exists_params with ⟨μ', ν', g', z, hμ', hz, hval⟩
    have hα_eq : α = EPGroupoid.ofParams S μ' ν' g' z hμ' hz :=
      EPGroupoid.ext (hval.trans (EPGroupoid.val_ofParams μ' ν' g' z hμ' hz).symm)
    have hαr' : (S.actInfinitePath g' z).prepend μ' (by rw [hμ', hz, S.r_actInfinitePath]) =
        x.prepend μ hxr.symm := by
      rw [hα_eq, EPGroupoid.r_ofParams] at hαr
      exact hαr
    have hαs' : z.prepend ν' hz = x.prepend μ hxr.symm := by
      rw [hα_eq, EPGroupoid.s_ofParams] at hαs
      exact hαs
    have hshift : ∀ t : Fin k → ℕ, Γ.d μ ≤ t →
        S.phi g' (z.seg 0 t) = 1 ∧ (Γ.d μ' + t) - Γ.d μ = (Γ.d ν' + t) - Γ.d μ := by
      intro t ht
      let p : Fin k → ℕ := (Γ.d μ' + t) - Γ.d μ
      let q : Fin k → ℕ := (Γ.d ν' + t) - Γ.d μ
      have hp : Γ.d μ + p = Γ.d μ' + t := by
        ext i; exact Nat.add_sub_of_le (le_trans (ht i) (Nat.le_add_left (t i) (Γ.d μ' i)))
      have hq : Γ.d μ + q = Γ.d ν' + t := by
        ext i; exact Nat.add_sub_of_le (le_trans (ht i) (Nat.le_add_left (t i) (Γ.d ν' i)))
      have h1 : x.shift p = S.actInfinitePath (S.phi g' (z.seg 0 t)) (z.shift t) := by
        have hsh := congrArg (fun w : Γ.InfinitePath ↦ w.shift (Γ.d μ' + t)) hαr'
        rw [← KGraph.InfinitePath.shift_add, KGraph.InfinitePath.shift_prepend_d,
          S.shift_actInfinitePath, ← hp, ← KGraph.InfinitePath.shift_add,
          KGraph.InfinitePath.shift_prepend_d] at hsh
        exact hsh.symm
      have h2 : z.shift t = x.shift q := by
        have hsh := congrArg (fun w : Γ.InfinitePath ↦ w.shift (Γ.d ν' + t)) hαs'
        rw [← KGraph.InfinitePath.shift_add, KGraph.InfinitePath.shift_prepend_d,
          ← hq, ← KGraph.InfinitePath.shift_add, KGraph.InfinitePath.shift_prepend_d] at hsh
        exact hsh
      rw [h2] at h1
      exact hxap (S.phi g' (z.seg 0 t)) p q h1
    have hphi_one : S.phiInfClass g' z = 1 := by
      rw [SelfSimilarKGraph.phiInfClass_def, ← TailGroup.mk_one, TailGroup.mk_eq_mk_iff]
      exact ⟨Γ.d μ, fun t ht ↦ (hshift t ht).1⟩
    have hd_eq : Γ.d μ' = Γ.d ν' := by
      have heq := (hshift (Γ.d μ) le_rfl).2
      ext i
      have hi := congrFun heq i
      change (Γ.d μ' i + Γ.d μ i) - Γ.d μ i = (Γ.d ν' i + Γ.d μ i) - Γ.d μ i at hi
      omega
    refine EPGroupoid.ext_components (hαr.trans (EPGroupoid.r_unit y).symm) ?_
      (hαs.trans (EPGroupoid.s_unit y).symm)
    rw [hα_eq, EPGroupoid.gammaCocycle_ofParams, EPGroupoid.gammaCocycle_unit]
    apply TailSemidirect.ext
    · rw [TailSemidirect.one_tail, hphi_one, map_one]
    · rw [TailSemidirect.one_deg, hd_eq, sub_self]

end SelfSimilarKGraph

namespace SteinbergAlgebra

variable {R : Type w} [CommRing R] [StarRing R]
variable {A : Type*} [NonUnitalRing A] [StarRing A] [Module R A]
variable {S : SelfSimilarKGraph G Γ} {hpf : S.IsPseudoFree}

private theorem indicatorBasic_eq_indicatorBisection (μ : Λ) (g : G) (ν : Λ) :
    indicatorBasic R S hpf μ g ν =
      indicatorBisection R S hpf (S.basicSet μ g ν)
        (IsCompactOpenBisection.basicSet hpf μ g ν) :=
  ext fun γ ↦ by rw [indicatorBasic_val, indicatorBisection_val]

private theorem exists_unit_nbhd_constant_on_finset (hpf : S.IsPseudoFree)
    (I : Finset (Λ × G × Λ)) {u₀ : EPGroupoid S} (hu₀ : u₀ ∈ EPGroupoid.unitSpace S) :
    ∃ (U : Set (EPGroupoid S)),
      IsCompactOpenBisection S U ∧
      U ⊆ EPGroupoid.unitSpace S ∧
      u₀ ∈ U ∧
      ∀ t ∈ I, (u₀ ∈ S.basicSet t.1 t.2.1 t.2.2 → U ⊆ S.basicSet t.1 t.2.1 t.2.2) ∧
        (u₀ ∉ S.basicSet t.1 t.2.1 t.2.2 → Disjoint U (S.basicSet t.1 t.2.1 t.2.2)) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    rcases EPGroupoid.mem_unitSpace_iff_exists.mp hu₀ with ⟨x, rfl⟩
    exact ⟨S.basicSet x.r 1 x.r, IsCompactOpenBisection.basicSet hpf x.r 1 x.r,
      S.basicSet_self_subset_unitSpace x.r, S.unit_mem_basicSet x, by simp⟩
  | @insert a J _ ih =>
    rcases ih with ⟨U, hU, hU_sub, hu₀U, hJ⟩
    by_cases ha : u₀ ∈ S.basicSet a.1 a.2.1 a.2.2
    · refine ⟨U ∩ S.basicSet a.1 a.2.1 a.2.2,
        hU.inter hpf (IsCompactOpenBisection.basicSet hpf a.1 a.2.1 a.2.2),
        Set.inter_subset_left.trans hU_sub, ⟨hu₀U, ha⟩, fun t ht ↦ ?_⟩
      rcases Finset.mem_insert.mp ht with rfl | htJ
      · exact ⟨fun _ ↦ Set.inter_subset_right, fun hnot ↦ absurd ha hnot⟩
      · exact ⟨fun hmem ↦ Set.inter_subset_left.trans ((hJ t htJ).1 hmem),
          fun hnot ↦ ((hJ t htJ).2 hnot).mono_left Set.inter_subset_left⟩
    · refine ⟨U \ S.basicSet a.1 a.2.1 a.2.2,
        hU.sdiff hpf (IsCompactOpenBisection.basicSet hpf a.1 a.2.1 a.2.2),
        Set.sdiff_subset.trans hU_sub, ⟨hu₀U, ha⟩, fun t ht ↦ ?_⟩
      rcases Finset.mem_insert.mp ht with rfl | htJ
      · exact ⟨fun hmem ↦ absurd hmem ha, fun _ ↦ disjoint_sdiff_self_left⟩
      · exact ⟨fun hmem ↦ Set.sdiff_subset.trans ((hJ t htJ).1 hmem),
          fun hnot ↦ ((hJ t htJ).2 hnot).mono_left Set.sdiff_subset⟩

private theorem exists_unit_nbhd_disjoint_off_bisection (hpf : S.IsPseudoFree)
    {U D : Set (EPGroupoid S)} (hU : IsCompactOpenBisection S U)
    (hD : IsCompactOpenBisection S D) (hD_disj : Disjoint D (EPGroupoid.unitSpace S))
    {u : EPGroupoid.unitSpace S} (hu_triv : u ∈ EPGroupoid.trivialIsotropyUnits S)
    (huU : u.1 ∈ U) :
    ∃ K : Set (EPGroupoid S),
      IsCompactOpenBisection S K ∧ K ⊆ U ∧ u.1 ∈ K ∧
      S.bisectionMul (S.bisectionMul K D) K = ∅ := by
  have hux : u.1 = EPGroupoid.unit S u.1.s := by
    rcases EPGroupoid.mem_unitSpace_iff_exists.mp u.2 with ⟨x, hx⟩
    rw [← hx, EPGroupoid.s_unit]
  by_cases hs_mem : u.1.s ∈ EPGroupoid.s '' D
  · rcases hs_mem with ⟨α, hαD, hαs⟩
    have hαr_ne : α.r ≠ u.1.s := by
      intro hαr
      have hu_rs : u.1.r = u.1.s := by rw [hux, EPGroupoid.r_unit, EPGroupoid.s_unit]
      have hαeq : α = u.1 := hu_triv α hαs (hαr.trans hu_rs.symm)
      exact Set.disjoint_left.mp hD_disj hαD (hαeq ▸ u.2)
    obtain ⟨Vr, Vs, hVro, hVso, hαrVr, huVs, hVdisj⟩ := t2_separation hαr_ne
    let Wr : Set (EPGroupoid S) := EPGroupoid.r ⁻¹' Vr ∩ D
    have hWro : IsOpen Wr := (hVro.preimage EPGroupoid.continuous_r).inter hD.isOpen
    have hαWr : α ∈ Wr := ⟨hαrVr, hαD⟩
    let Ws : Set Γ.InfinitePath := Vs ∩ (EPGroupoid.s '' Wr)
    have hWso : IsOpen Ws := hVso.inter (hpf.isOpenMap_s Wr hWro)
    have huWs : u.1.s ∈ Ws := ⟨huVs, ⟨α, hαWr, hαs⟩⟩
    rw [Γ.isTopologicalBasis_cylinder.isOpen_iff] at hWso
    rcases hWso u.1.s huWs with ⟨_, ⟨η, rfl⟩, huη, hηWs⟩
    refine ⟨U ∩ S.basicSet η 1 η,
      hU.inter hpf (IsCompactOpenBisection.basicSet hpf η 1 η),
      Set.inter_subset_left,
      ⟨huU, by rw [hux]; exact (SelfSimilarKGraph.unit_mem_basicSet_self_iff η u.1.s).mpr huη⟩,
      ?_⟩
    ext γ
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨_, ⟨a, haK, β, hβD, haβ, rfl⟩, b, hbK, hβb, rfl⟩
    have hβr_cyl : β.r ∈ Γ.cylinder η := by
      have ha_s : a.s ∈ Γ.cylinder η := S.s_seg_of_mem_basicSet haK.2
      rwa [haβ] at ha_s
    have hβs_cyl : β.s ∈ Γ.cylinder η := by
      have hb_r : b.r ∈ Γ.cylinder η := S.r_seg_of_mem_basicSet hbK.2
      have hβb' : β.s = b.r := by simpa using hβb
      rwa [hβb']
    have hβr_Vs : β.r ∈ Vs := (hηWs hβr_cyl).1
    rcases (hηWs hβs_cyl).2 with ⟨β', ⟨hβ'Vr, hβ'D⟩, hβ's⟩
    have hβeq : β' = β := hD.injOn_s hβ'D hβD hβ's
    subst hβeq
    exact Set.disjoint_left.mp hVdisj hβ'Vr hβr_Vs
  · have hclosed : IsClosed (EPGroupoid.s '' D) :=
      (hD.isCompact.image EPGroupoid.continuous_s).isClosed
    have hopen : IsOpen (EPGroupoid.s '' D)ᶜ := hclosed.isOpen_compl
    rw [Γ.isTopologicalBasis_cylinder.isOpen_iff] at hopen
    rcases hopen u.1.s hs_mem with ⟨_, ⟨η, rfl⟩, huη, hηcompl⟩
    refine ⟨U ∩ S.basicSet η 1 η,
      hU.inter hpf (IsCompactOpenBisection.basicSet hpf η 1 η),
      Set.inter_subset_left,
      ⟨huU, by rw [hux]; exact (SelfSimilarKGraph.unit_mem_basicSet_self_iff η u.1.s).mpr huη⟩,
      ?_⟩
    ext γ
    simp only [Set.mem_empty_iff_false, iff_false]
    rintro ⟨_, ⟨_, _, β, hβD, _, rfl⟩, b, hbK, hβb, rfl⟩
    have hβs_cyl : β.s ∈ Γ.cylinder η := by
      have hb_r : b.r ∈ Γ.cylinder η := S.r_seg_of_mem_basicSet hbK.2
      have hβb' : β.s = b.r := by simpa using hβb
      rwa [hβb']
    exact hηcompl hβs_cyl ⟨β, hβD, rfl⟩

private theorem exists_unit_nbhd_disjoint_finset_off_bisections (hpf : S.IsPseudoFree)
    {U : Set (EPGroupoid S)} (hU : IsCompactOpenBisection S U)
    (I_off : Finset (Λ × G × Λ))
    (hI_off : ∀ t ∈ I_off, Disjoint (S.basicSet t.1 t.2.1 t.2.2) (EPGroupoid.unitSpace S))
    {u : EPGroupoid.unitSpace S} (hu_triv : u ∈ EPGroupoid.trivialIsotropyUnits S)
    (huU : u.1 ∈ U) :
    ∃ K : Set (EPGroupoid S),
      IsCompactOpenBisection S K ∧ K ⊆ U ∧ u.1 ∈ K ∧
      ∀ t ∈ I_off, S.bisectionMul (S.bisectionMul K (S.basicSet t.1 t.2.1 t.2.2)) K = ∅ := by
  classical
  induction I_off using Finset.induction_on with
  | empty =>
    exact ⟨U, hU, Set.Subset.rfl, huU, by simp⟩
  | @insert a J _ ih =>
    have hJ_disj : ∀ t ∈ J, Disjoint (S.basicSet t.1 t.2.1 t.2.2) (EPGroupoid.unitSpace S) :=
      fun t ht ↦ hI_off t (Finset.mem_insert_of_mem ht)
    rcases ih hJ_disj with ⟨K₁, hK₁, hK₁U, huK₁, hK₁_off⟩
    obtain ⟨K₂, hK₂, hK₂K₁, huK₂, hK₂_a⟩ := exists_unit_nbhd_disjoint_off_bisection hpf
      hK₁ (IsCompactOpenBisection.basicSet hpf a.1 a.2.1 a.2.2)
      (hI_off a (Finset.mem_insert_self a J)) hu_triv huK₁
    refine ⟨K₂, hK₂, hK₂K₁.trans hK₁U, huK₂, fun t ht ↦ ?_⟩
    rcases Finset.mem_insert.mp ht with rfl | htJ
    · exact hK₂_a
    · apply Set.eq_empty_of_subset_empty
      rw [← hK₁_off t htJ]
      rintro γ ⟨_, ⟨x, hx, α, hα, hxα, rfl⟩, y, hy, hαy, rfl⟩
      exact ⟨EPGroupoid.comp x α hxα, ⟨x, hK₂K₁ hx, α, hα, hxα, rfl⟩, y, hK₂K₁ hy, hαy, rfl⟩

/-- `[cla15, Theorem 3.2]` (cited in `main.tex:549`):
if $\mathcal{G}_{G, \Lambda}$ is topologically principal and
$\psi : A_R(\mathcal{G}_{G, \Lambda}) \to⋆ₙₐ[R] A$ is not injective, then there exist a nonempty
compact open subset $K \subseteq \mathcal{G}_{G, \Lambda}^{(0)}$ and a nonzero scalar $r \in R$
such that $\psi(r 1_K) = 0$. -/
theorem exists_unitSpace_compactOpen_ker_of_not_injective
    (htp : EPGroupoid.IsTopologicallyPrincipal S)
    (ψ : SteinbergAlgebra R S hpf →⋆ₙₐ[R] A)
    (hnot : ¬ Function.Injective ψ) :
    ∃ (K : Set (EPGroupoid S)) (hK : IsCompactOpenBisection S K) (r : R),
      K.Nonempty ∧ K ⊆ EPGroupoid.unitSpace S ∧ r ≠ 0 ∧
      ψ (r • indicatorBisection R S hpf K hK) = 0 := by
  classical
  have hex_ker : ∃ f : SteinbergAlgebra R S hpf, f ≠ 0 ∧ ψ f = 0 := by
    by_contra hall
    push Not at hall
    apply hnot
    intro a b hab
    have hsub : ψ (a - b) = 0 := by rw [map_sub, hab, sub_self]
    by_contra hne
    exact hall (a - b) (sub_ne_zero.mpr hne) hsub
  rcases hex_ker with ⟨f, hf_ne, hψf⟩
  have hex_γ : ∃ γ₀ : EPGroupoid S, f.val γ₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hf_ne (ext fun γ ↦ hall γ)
  rcases hex_γ with ⟨γ₀, hγ₀⟩
  rcases γ₀.exists_params with ⟨μ₀, ν₀, g₀, x₀, hμ₀, hx₀, hval₀⟩
  let B₀ : Set (EPGroupoid S) := S.basicSet μ₀ g₀ ν₀
  have hB₀ : IsCompactOpenBisection S B₀ := IsCompactOpenBisection.basicSet hpf μ₀ g₀ ν₀
  have hγ₀B₀ : γ₀ ∈ B₀ := S.mem_basicSet_iff.mpr ⟨hμ₀, x₀, hx₀, hval₀⟩
  let f' : SteinbergAlgebra R S hpf :=
    f * indicatorBisection R S hpf (EPGroupoid.inv '' B₀) hB₀.inv
  have hψf' : ψ f' = 0 := by rw [map_mul, hψf, zero_mul]
  let u₀ : EPGroupoid S := EPGroupoid.unit S γ₀.r
  have hu₀_mem : u₀ ∈ EPGroupoid.unitSpace S :=
    EPGroupoid.mem_unitSpace_iff_exists.mpr ⟨γ₀.r, rfl⟩
  let r : R := f'.val u₀
  have hr : r ≠ 0 := by
    have heval : f'.val u₀ = f.val γ₀ := by
      have h := eval_mul_indicatorBisection_right_of_mem f hB₀.inv
        (β := γ₀.inv) (γ := u₀) ⟨γ₀, hγ₀B₀, rfl⟩ (by simp [u₀])
      rw [h]
      congr 1
      exact EPGroupoid.ext_components (by simp [u₀]) (by simp [u₀]) (by simp)
    simpa only [r, heval] using hγ₀
  obtain ⟨I, c, _, hf'⟩ := exists_finset_sum_basicSet f'
  let I_unit : Finset (Λ × G × Λ) := I.filter (fun t ↦ t.1 = t.2.2 ∧ t.2.1 = 1)
  let I_off : Finset (Λ × G × Λ) := I.filter (fun t ↦ ¬ (t.1 = t.2.2 ∧ t.2.1 = 1))
  obtain ⟨U, hU, hU_sub, hu₀U, hU_const⟩ :=
    exists_unit_nbhd_constant_on_finset hpf I_unit hu₀_mem
  have hU_open_sub : IsOpen (Subtype.val ⁻¹' U : Set (EPGroupoid.unitSpace S)) :=
    hU.isOpen.preimage continuous_subtype_val
  have hU_nonempty_sub : (Subtype.val ⁻¹' U : Set (EPGroupoid.unitSpace S)).Nonempty :=
    ⟨⟨u₀, hu₀_mem⟩, hu₀U⟩
  obtain ⟨u, huU, hu_triv⟩ :=
    (dense_iff_inter_open.mp htp) (Subtype.val ⁻¹' U) hU_open_sub hU_nonempty_sub
  have hI_off_disj :
      ∀ t ∈ I_off, Disjoint (S.basicSet t.1 t.2.1 t.2.2) (EPGroupoid.unitSpace S) := by
    intro t ht
    exact hpf.basicSet_disjoint_unitSpace_of_ne (Finset.mem_filter.mp ht).2
  obtain ⟨K, hK, hKU, huK, hK_off⟩ :=
    exists_unit_nbhd_disjoint_finset_off_bisections hpf hU I_off hI_off_disj hu_triv huU
  have hK_sub : K ⊆ EPGroupoid.unitSpace S := hKU.trans hU_sub
  refine ⟨K, hK, r, ⟨u.1, huK⟩, hK_sub, hr, ?_⟩
  let eK : SteinbergAlgebra R S hpf := indicatorBisection R S hpf K hK
  have hterm : ∀ t ∈ I,
      eK * (c t • indicatorBasic R S hpf t.1 t.2.1 t.2.2) * eK =
        (if u₀ ∈ S.basicSet t.1 t.2.1 t.2.2 then c t else 0) • eK := by
    intro t ht
    rw [mul_smul_comm, smul_mul_assoc]
    by_cases hcond : t.1 = t.2.2 ∧ t.2.1 = 1
    · have ht_unit : t ∈ I_unit := Finset.mem_filter.mpr ⟨ht, hcond⟩
      have hBt_sub : S.basicSet t.1 t.2.1 t.2.2 ⊆ EPGroupoid.unitSpace S := by
        rcases hcond with ⟨h1, h2⟩
        rw [h1, h2]
        exact S.basicSet_self_subset_unitSpace t.2.2
      have hmul : eK * indicatorBasic R S hpf t.1 t.2.1 t.2.2 * eK =
          indicatorBisection R S hpf ((K ∩ S.basicSet t.1 t.2.1 t.2.2) ∩ K)
            ((hK.inter hpf
              (IsCompactOpenBisection.basicSet hpf t.1 t.2.1 t.2.2)).inter hpf hK) := by
        rw [indicatorBasic_eq_indicatorBisection,
          indicatorBisection_mul_indicatorBisection_of_subset_unitSpace hK _ hK_sub hBt_sub,
          indicatorBisection_mul_indicatorBisection_of_subset_unitSpace _ hK
            (Set.inter_subset_left.trans hK_sub) hK_sub]
      rw [hmul]
      by_cases hu₀t : u₀ ∈ S.basicSet t.1 t.2.1 t.2.2
      · simp only [hu₀t, ↓reduceIte]
        have hsub : K ⊆ S.basicSet t.1 t.2.1 t.2.2 := hKU.trans ((hU_const t ht_unit).1 hu₀t)
        have hset : (K ∩ S.basicSet t.1 t.2.1 t.2.2) ∩ K = K := by
          rw [Set.inter_eq_left.mpr hsub, Set.inter_self]
        rw [indicatorBisection_congr _ hK hset]
      · simp only [hu₀t, ↓reduceIte, zero_smul]
        have hdisj : Disjoint K (S.basicSet t.1 t.2.1 t.2.2) :=
          ((hU_const t ht_unit).2 hu₀t).mono_left hKU
        have hset : (K ∩ S.basicSet t.1 t.2.1 t.2.2) ∩ K = ∅ := by
          rw [hdisj.inter_eq, Set.empty_inter]
        rw [indicatorBisection_congr _ IsCompactOpenBisection.empty hset,
          indicatorBisection_empty, smul_zero]
    · have ht_off : t ∈ I_off := Finset.mem_filter.mpr ⟨ht, hcond⟩
      have hu₀_not : u₀ ∉ S.basicSet t.1 t.2.1 t.2.2 :=
        Set.disjoint_right.mp (hI_off_disj t ht_off) hu₀_mem
      simp only [hu₀_not, ↓reduceIte, zero_smul]
      rw [indicatorBasic_eq_indicatorBisection, indicatorBisection_mul_indicatorBisection,
        indicatorBisection_mul_indicatorBisection,
        indicatorBisection_congr _ IsCompactOpenBisection.empty (hK_off t ht_off),
        indicatorBisection_empty, smul_zero]
  have hsum_eq : eK * f' * eK = r • eK := by
    have hcoeff : ∑ t ∈ I, (if u₀ ∈ S.basicSet t.1 t.2.1 t.2.2 then c t else 0) = r := by
      change _ = f'.val u₀
      rw [hf', finset_sum_val]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [smul_val, indicatorBasic_val]
      by_cases hmem : u₀ ∈ S.basicSet t.1 t.2.1 t.2.2 <;> simp [hmem]
    rw [← hcoeff, Finset.sum_smul]
    conv_lhs => rw [hf']
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl hterm
  rw [← hsum_eq, map_mul, map_mul, hψf', mul_zero, zero_mul]

end SteinbergAlgebra

namespace ExelPardoAlgebra

variable {R : Type w} [CommRing R] [StarRing R]
variable {A : Type*} [NonUnitalRing A] [StarRing A] [Module R A]
variable {S : SelfSimilarKGraph G Γ}

/-- Theorem 5.10 (Cuntz-Krieger Uniqueness, `main.tex:542-554`):
let $(G, \Lambda)$ be a pseudo-free, $G$-aperiodic self-similar $k$-graph, and let
$\varphi : \mathrm{EP}_R(G, \Lambda) \to⋆ₙₐ[R] A$ be a $*$-algebra homomorphism such that
$\varphi(r s_v) \neq 0$ for all $v \in \Lambda^0$ and nonzero $r \in R$. Then $\varphi$ is
injective. -/
theorem cuntzKrieger_uniqueness (hpf : S.IsPseudoFree) (hap : S.IsGAperiodic)
    (φ : ExelPardoAlgebra R S →⋆ₙₐ[R] A)
    (hfaithful : ∀ {v : Λ}, Γ.d v = 0 → ∀ {r : R}, r ≠ 0 →
      φ (r • ExelPardoAlgebra.s R S v) ≠ 0) :
    Function.Injective φ := by
  by_contra hnot
  let e := exelPardoStarAlgEquivSteinberg R S hpf
  let ψ : SteinbergAlgebra R S hpf →⋆ₙₐ[R] A := φ.comp e.symm.toNonUnitalStarAlgHom
  have hψ_not : ¬ Function.Injective ψ := by
    intro hψ_inj
    apply hnot
    intro a b hab
    apply e.injective
    apply hψ_inj
    change φ (e.symm (e a)) = φ (e.symm (e b))
    simpa only [StarAlgEquiv.symm_apply_apply] using hab
  obtain ⟨K, hK, r, ⟨α, hαK⟩, hK_sub, hr, hψK⟩ :=
    SteinbergAlgebra.exists_unitSpace_compactOpen_ker_of_not_injective
      (hap.isTopologicallyPrincipal hpf) ψ hψ_not
  have hKo := hK.isOpen
  rw [hpf.isTopologicalBasis_basicSetFamily.isOpen_iff] at hKo
  rcases hKo α hαK with ⟨_, ⟨μ, ν, g, _, rfl⟩, hαB, hBK⟩
  have hcond : μ = ν ∧ g = 1 := by
    by_contra hne
    exact Set.disjoint_left.mp (hpf.basicSet_disjoint_unitSpace_of_ne hne) hαB (hK_sub hαK)
  rcases hcond with ⟨rfl, rfl⟩
  let hU : IsCompactOpenBisection S (S.basicSet μ 1 μ) :=
    IsCompactOpenBisection.basicSet hpf μ 1 μ
  have hU_sub : S.basicSet μ 1 μ ⊆ EPGroupoid.unitSpace S := S.basicSet_self_subset_unitSpace μ
  have hKU : SteinbergAlgebra.indicatorBisection R S hpf K hK *
      SteinbergAlgebra.indicatorBasic R S hpf μ 1 μ =
      SteinbergAlgebra.indicatorBasic R S hpf μ 1 μ := by
    rw [SteinbergAlgebra.indicatorBasic_eq_indicatorBisection,
      SteinbergAlgebra.indicatorBisection_mul_indicatorBisection_of_subset_unitSpace
        hK hU hK_sub hU_sub]
    exact SteinbergAlgebra.indicatorBisection_congr _ hU (Set.inter_eq_right.mpr hBK)
  have hψU : ψ (r • SteinbergAlgebra.indicatorBasic R S hpf μ 1 μ) = 0 := by
    rw [← hKU, ← smul_mul_assoc, map_mul, hψK, zero_mul]
  have he_proj : e (ExelPardoAlgebra.s R S μ * star (ExelPardoAlgebra.s R S μ)) =
      SteinbergAlgebra.indicatorBasic R S hpf μ 1 μ := by
    change exelPardoStarAlgEquivSteinberg R S hpf
      (ExelPardoAlgebra.s R S μ * star (ExelPardoAlgebra.s R S μ)) = _
    rw [map_mul, map_star, exelPardoStarAlgEquivSteinberg_s,
      SteinbergAlgebra.star_indicatorBasic, inv_one,
      SteinbergAlgebra.indicatorBasic_eq_indicatorBisection,
      SteinbergAlgebra.indicatorBasic_eq_indicatorBisection,
      SteinbergAlgebra.indicatorBasic_eq_indicatorBisection,
      SteinbergAlgebra.indicatorBisection_mul_indicatorBisection]
    exact SteinbergAlgebra.indicatorBisection_congr _ hU (S.basicSet_path_mul_star_path μ)
  have hφ_proj : φ (r • (ExelPardoAlgebra.s R S μ * star (ExelPardoAlgebra.s R S μ))) = 0 := by
    have h1 : ψ (e (r • (ExelPardoAlgebra.s R S μ * star (ExelPardoAlgebra.s R S μ)))) = 0 := by
      rw [map_smul, he_proj]
      exact hψU
    simpa [ψ] using h1
  have hKP := (ExelPardoAlgebra.isExelPardoFamily R S).kp
  have hsand : star (ExelPardoAlgebra.s R S μ) *
      (r • (ExelPardoAlgebra.s R S μ * star (ExelPardoAlgebra.s R S μ))) *
      ExelPardoAlgebra.s R S μ =
      r • ExelPardoAlgebra.s R S (Γ.s μ) := by
    rw [mul_smul_comm, smul_mul_assoc]
    congr 1
    calc
      star (ExelPardoAlgebra.s R S μ) *
          (ExelPardoAlgebra.s R S μ * star (ExelPardoAlgebra.s R S μ)) *
          ExelPardoAlgebra.s R S μ
          = (star (ExelPardoAlgebra.s R S μ) * ExelPardoAlgebra.s R S μ) *
              (star (ExelPardoAlgebra.s R S μ) * ExelPardoAlgebra.s R S μ) := by noncomm_ring
      _ = ExelPardoAlgebra.s R S (Γ.s μ) * ExelPardoAlgebra.s R S (Γ.s μ) := by rw [hKP.ck3]
      _ = ExelPardoAlgebra.s R S (Γ.s μ) := hKP.ck1_idem (Γ.d_s μ)
  have hφ_s : φ (r • ExelPardoAlgebra.s R S (Γ.s μ)) = 0 := by
    rw [← hsand, map_mul, map_mul, hφ_proj, mul_zero, zero_mul]
  exact hfaithful (Γ.d_s μ) hr hφ_s

end ExelPardoAlgebra

end CuntzKriegerUniqueness

end

end Papers.arxiv_2202_06906
