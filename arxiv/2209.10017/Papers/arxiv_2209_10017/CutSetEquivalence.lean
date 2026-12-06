module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Ponniah, "Compress-Forward Schemes
   for General Networks", arXiv:2209.10017 (v1), https://arxiv.org/abs/2209.10017. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_10017.Defs

/-!
# Factored Distribution Independence and Cut-Set Rate-Region Equivalence

This module proves the conditional independence properties of the factored compress-forward joint
distribution `cfJointPMF` and establishes the exact algebraic equivalence between the composite
compression rate region $\hat{\mathcal{R}}_d$ and the cut-set mutual-information condition under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2209_10017.condEntropyRVBits_xSubRV_of_disjoint`,
  `Papers.arxiv_2209_10017.entropyRVBits_xSubRV_eq_sum`: mutual independence and entropy
  additivity of channel inputs under `cfJointPMF`.
- `Papers.arxiv_2209_10017.condMutualInfoRVBits_yhatSubRV_eq_zero`,
  `Papers.arxiv_2209_10017.condEntropyRVBits_yhatSubRV_eq_sum`: Markov conditional independence
  and conditional entropy additivity of relay compressions under `cfJointPMF`.
- `Papers.arxiv_2209_10017.compositeRateBound_sub_sum_relayCondMI`: exact identity relating
  `compositeRateBound`, `InformationTheory.relayCondMI`, and the two-sided cut-set mutual
  informations (`cor1`–`cor9`).
- `Papers.arxiv_2209_10017.exists_mem_compositeRateRegion_of_cutSet`,
  `Papers.arxiv_2209_10017.exists_mem_compositeRateRegion_iff_cutSet`: existence and exact
  bidirectional equivalence between $\hat{\mathbf{R}} \in \hat{\mathcal{R}}_d$ satisfying
  $I(\hat{Y}_i; Y_i \mid X_i) < \hat{R}_i$ and the strict cut-set mutual-information condition.

## Source correspondence

In `arXiv:2209.10017`:
- `mainresult.tex:25-86` (`\label{cor1}`–`\label{cor9}`):
  `compositeRateBound_sub_sum_relayCondMI`, `exists_mem_compositeRateRegion_of_cutSet`,
  `exists_mem_compositeRateRegion_iff_cutSet`.

## Formalization notes

- In `mainresult.tex:37` (`\label{achievability}`), the right-hand side is printed with $Y_d$ on
  the right of the conditioning bar as $I(X_S; \hat{Y}_{\mathcal{S}(d)\setminus S} \mid
  X_{\mathcal{S}(d)\setminus S} Y_d)$, whereas `mainresult.tex:83` (`\label{cor9}`) and
  `introduction.tex:60` (`\label{compressionouter}`) place $Y_d$ on the left as
  $I(X_S; \hat{Y}_{\mathcal{S}(d)\setminus S} Y_d \mid X_{\mathcal{S}(d)\setminus S})$.
  `compositeRateBound_sub_sum_relayCondMI` proves the exact identity matching `cor9`.
- In `mainresult.tex:44` (`\label{typpiecomp}`), the covering inequality is printed with `>`
  instead of `<`; `exists_mem_compositeRateRegion_iff_cutSet` establishes the exact equivalence
  with $I(\hat{Y}_i; Y_i \mid X_i) < \hat{R}_i$ and $\hat{\mathbf{R}} \in \hat{\mathcal{R}}_d$.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2209_10017

open InformationTheory

section FactoredIdentities

variable {d : ℕ} (hd : 3 ≤ d) {X Y Yhat : Fin d → Type*}

private lemma pmf_pi_sub_marginal {ι : Type*} [Fintype ι] {α : ι → Type*}
    (q : ∀ i, PMF (α i)) (A : Finset ι) (xA : ∀ i : ↥A, α i.1) :
    ((PMF.pi q).map fun x : ∀ i, α i ↦ (fun i : ↥A ↦ x i.1)) xA =
      PMF.pi (fun i : ↥A ↦ q i.1) xA := by
  classical
  let e := piSubtypeSplitEquiv (α := α) (fun i ↦ i ∈ A)
  rw [PMF.map_apply, ← e.symm.tsum_eq, tsum_prod']
  trans ∑' (xA' : ∀ i : ↥A, α i.1) (xB : ∀ i : {i // i ∉ A}, α i.1),
      (if xA = xA' then PMF.pi (fun i : ↥A ↦ q i.1) xA' else 0) *
        PMF.pi (fun i : {i // i ∉ A} ↦ q i.1) xB
  · refine tsum_congr fun xA' ↦ tsum_congr fun xB ↦ ?_
    have hproj : (fun i : ↥A ↦ e.symm (xA', xB) i.1) = xA' :=
      funext fun i ↦ piSubtypeSplitEquiv_symm_apply_pos (fun i ↦ i ∈ A) (xA', xB) i.2
    rw [hproj]
    split_ifs with h
    · rw [PMF.pi_apply, PMF.pi_apply, PMF.pi_apply,
        ← Fintype.prod_subtype_mul_prod_subtype (fun i ↦ i ∈ A)]
      congr 1
      · refine Finset.prod_congr (by ext x; simp) fun i _ ↦ ?_
        dsimp only [e]
        rw [piSubtypeSplitEquiv_symm_apply_pos (fun i ↦ i ∈ A) (xA', xB) i.2]
      · refine Finset.prod_congr (by ext x; simp) fun i _ ↦ ?_
        dsimp only [e]
        rw [piSubtypeSplitEquiv_symm_apply_neg (fun i ↦ i ∈ A) (xA', xB) i.2]
    · simp
  · rw [tsum_eq_single xA]
    · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl)),
        ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]
    · intro xA' hxA'
      have hz : ∀ xB, (if xA = xA' then PMF.pi (fun i : ↥A ↦ q i.1) xA' else 0) *
          PMF.pi (fun i : {i // i ∉ A} ↦ q i.1) xB = 0 := fun xB ↦ by
        rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hxA' h.symm)), zero_mul]
      simp_rw [hz, tsum_zero]

private lemma pmf_pi_sub_disjoint_indep {ι : Type*} [Fintype ι] {α : ι → Type*}
    (q : ∀ i, PMF (α i)) {A B : Finset ι} (hdisj : Disjoint A B)
    (xA : ∀ i : ↥A, α i.1) (xB : ∀ i : ↥B, α i.1) :
    ((PMF.pi q).map fun x : ∀ i, α i ↦ (fun i : ↥A ↦ x i.1, fun j : ↥B ↦ x j.1)) (xA, xB) =
      ((PMF.pi q).map fun x : ∀ i, α i ↦ (fun i : ↥A ↦ x i.1)) xA *
        ((PMF.pi q).map fun x : ∀ i, α i ↦ (fun j : ↥B ↦ x j.1)) xB := by
  classical
  rw [pmf_pi_sub_marginal q A xA, pmf_pi_sub_marginal q B xB]
  let eAB := piFinsetUnionEquiv (α := α) hdisj
  have hcomp : ((PMF.pi q).map fun x : ∀ i, α i ↦ (fun i : ↥(A ∪ B) ↦ x i.1)).map eAB =
      (PMF.pi q).map fun x : ∀ i, α i ↦ (fun i : ↥A ↦ x i.1, fun j : ↥B ↦ x j.1) := by
    rw [PMF.map_comp]
    congr 1
    funext x
    exact Prod.ext (funext fun i ↦ piFinsetUnionEquiv_apply_fst hdisj _ i)
      (funext fun j ↦ piFinsetUnionEquiv_apply_snd hdisj _ j)
  rw [← hcomp, PMF.map_apply, tsum_eq_single (eAB.symm (xA, xB))]
  · split_ifs with h
    · rw [pmf_pi_sub_marginal q (A ∪ B), PMF.pi_apply, PMF.pi_apply, PMF.pi_apply,
        ← Fintype.prod_subtype_mul_prod_subtype (fun i : ↥(A ∪ B) ↦ i.1 ∈ A)]
      congr 1
      · refine Fintype.prod_equiv
          { toFun := fun i ↦ ⟨i.1.1, i.2⟩
            invFun := fun i ↦ ⟨⟨i.1, Finset.mem_union_left B i.2⟩, i.2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl } _ _ fun i ↦ ?_
        dsimp only [Equiv.coe_fn_mk, eAB]
        rw [piFinsetUnionEquiv_symm_apply_left hdisj (xA, xB) i.1 i.2]
      · refine Fintype.prod_equiv
          { toFun := fun j ↦ ⟨j.1.1, (Finset.mem_union.mp j.1.2).resolve_left j.2⟩
            invFun := fun j ↦
              ⟨⟨j.1, Finset.mem_union_right A j.2⟩, Finset.disjoint_right.mp hdisj j.2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl } _ _ fun j ↦ ?_
        dsimp only [Equiv.coe_fn_mk, eAB]
        have hjB : j.1.1 ∈ B := (Finset.mem_union.mp j.1.2).resolve_left j.2
        rw [piFinsetUnionEquiv_symm_apply_right hdisj (xA, xB) j.1 hjB]
    · exact False.elim (h (eAB.apply_symm_apply (xA, xB)).symm)
  · intro z hz
    split_ifs with h
    · exact False.elim (hz (eAB.injective (h.symm.trans (eAB.apply_symm_apply (xA, xB)).symm)))
    · rfl

/-- Under `cfJointPMF`, disjoint subsets of input variables $X_A$ and $X_B$ are independent:
$H(X_A \mid X_B) = H(X_A)$. -/
theorem condEntropyRVBits_xSubRV_of_disjoint [∀ i, Fintype (X i)]
    [Unique (X (destNode d hd))] (pX1 : PMF (X (sourceNode d hd)))
    (pX : ∀ i : relayNodes d, PMF (X i.1))
    (pYhat : ∀ i : relayNodes d, DiscreteChannel (X i.1 × Y i.1) (Yhat i.1))
    (W : DiscreteChannel (∀ i : Fin d, X i) (∀ i : Fin d, Y i))
    {A B : Finset (Fin d)} (hdisj : Disjoint A B) :
    condEntropyRVBits (cfJointPMF hd pX1 pX pYhat W) (xSubRV A) (xSubRV B) =
      entropyRVBits (cfJointPMF hd pX1 pX pYhat W) (xSubRV A) := by
  classical
  rw [condEntropyRVBits_eq_entropyRVBits_iff]
  intro xA xB
  set P := cfJointPMF hd pX1 pX pYhat W
  have hmap_x : P.map Prod.fst = cfInputPMF hd pX1 pX := cfJointPMF_map_x hd pX1 pX pYhat W
  have h1 : P.map (fun ω ↦ (xSubRV A ω, xSubRV B ω)) =
      (cfInputPMF hd pX1 pX).map (fun x ↦ (fun i : ↥A ↦ x i.1, fun j : ↥B ↦ x j.1)) := by
    rw [← hmap_x, PMF.map_comp]
    congr 1; funext ω; exact Prod.ext (funext fun i ↦ xSubRV_apply A ω i)
      (funext fun j ↦ xSubRV_apply B ω j)
  have h2 : P.map (xSubRV A) = (cfInputPMF hd pX1 pX).map (fun x ↦ fun i : ↥A ↦ x i.1) := by
    rw [← hmap_x, PMF.map_comp]; congr 1; funext ω; exact funext fun i ↦ xSubRV_apply A ω i
  have h3 : P.map (xSubRV B) = (cfInputPMF hd pX1 pX).map (fun x ↦ fun j : ↥B ↦ x j.1) := by
    rw [← hmap_x, PMF.map_comp]; congr 1; funext ω; exact funext fun j ↦ xSubRV_apply B ω j
  rw [h1, h2, h3, cfInputPMF_def]
  exact pmf_pi_sub_disjoint_indep _ hdisj xA xB

/-- Under `cfJointPMF`, $H(X_S) = \sum_{i \in S} H(X_i)$ for every $S \subseteq \mathrm{Fin}\, d$.
-/
theorem entropyRVBits_xSubRV_eq_sum [∀ i, Fintype (X i)]
    [Unique (X (destNode d hd))] (pX1 : PMF (X (sourceNode d hd)))
    (pX : ∀ i : relayNodes d, PMF (X i.1))
    (pYhat : ∀ i : relayNodes d, DiscreteChannel (X i.1 × Y i.1) (Yhat i.1))
    (W : DiscreteChannel (∀ i : Fin d, X i) (∀ i : Fin d, Y i))
    (S : Finset (Fin d)) :
    entropyRVBits (cfJointPMF hd pX1 pX pYhat W) (xSubRV S) =
      ∑ i ∈ S, entropyRVBits (cfJointPMF hd pX1 pX pYhat W) (fun ω ↦ ω.1 i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    have _ : Subsingleton (∀ i : ↥(∅ : Finset (Fin d)), X i.1) :=
      ⟨fun _ _ ↦ funext fun i ↦ False.elim (Finset.notMem_empty _ i.2)⟩
    exact entropyRVBits_of_subsingleton _ _
  | @insert a T ha ih =>
    rw [Finset.sum_insert ha]
    have hdisj : Disjoint ({a} : Finset (Fin d)) T := Finset.disjoint_singleton_left.mpr ha
    have hins : insert a T = ({a} : Finset (Fin d)) ∪ T := Finset.insert_eq a T
    let e := (piFinsetCongr (α := X) hins).trans (piFinsetUnionEquiv (α := X) hdisj)
    rw [entropyRVBits_equiv _ e (xSubRV (insert a T)) (fun ω ↦ (xSubRV {a} ω, xSubRV T ω))
        (fun ω ↦ Prod.ext
          (funext fun i ↦ by
            dsimp only [e]
            rw [Equiv.trans_apply, piFinsetUnionEquiv_apply_fst, piFinsetCongr_apply,
              xSubRV_apply, xSubRV_apply])
          (funext fun j ↦ by
            dsimp only [e]
            rw [Equiv.trans_apply, piFinsetUnionEquiv_apply_snd, piFinsetCongr_apply,
              xSubRV_apply, xSubRV_apply])),
      entropyRVBits_prod_eq_right, ih,
      condEntropyRVBits_xSubRV_of_disjoint hd pX1 pX pYhat W hdisj, add_comm]
    congr 1
    exact entropyRVBits_equiv _ (piFinsetSingletonEquiv (α := X) a) (xSubRV {a})
      (fun ω ↦ ω.1 a) (fun _ ↦ by simp)

private lemma cfJointPMF_yhat_marginal_helper [Unique (X (destNode d hd))]
    (pX1 : PMF (X (sourceNode d hd)))
    (pX : ∀ i : relayNodes d, PMF (X i.1))
    (pYhat : ∀ i : relayNodes d, DiscreteChannel (X i.1 × Y i.1) (Yhat i.1))
    (W : DiscreteChannel (∀ i : Fin d, X i) (∀ i : Fin d, Y i))
    (S : Finset (Fin d)) {β : Type*}
    (g : (∀ i : Fin d, X i) × (∀ i : Fin d, Y i) ×
      (∀ i : {i : relayNodes d // i.1 ∉ S}, Yhat i.1.1) → β)
    (u : ∀ i : {i : relayNodes d // i.1 ∈ S}, Yhat i.1.1) (v : β)
    (xS : ∀ i : ↥S, X i.1) (yS : ∀ i : ↥S, Y i.1) :
    ((cfJointPMF hd pX1 pX pYhat W).map fun ω ↦
        (yhatSubRV S ω, g (ω.1, ω.2.1, fun i ↦ ω.2.2 i.1), (xSubRV S ω, ySubRV S ω)))
      (u, v, (xS, yS)) =
    (∏ i : {i : relayNodes d // i.1 ∈ S},
      pYhat i.1 (xS ⟨i.1.1, i.2⟩, yS ⟨i.1.1, i.2⟩) (u i)) *
      ((cfJointPMF hd pX1 pX pYhat W).map fun ω ↦
        (g (ω.1, ω.2.1, fun i ↦ ω.2.2 i.1), (xSubRV S ω, ySubRV S ω))) (v, (xS, yS)) := by
  classical
  let eYh := piSubtypeSplitEquiv (α := fun i : relayNodes d ↦ Yhat i.1) (fun i ↦ i.1 ∈ S)
  have heYh_pos : ∀ p {i : relayNodes d} (hi : i.1 ∈ S), eYh.symm p i = p.1 ⟨i, hi⟩ :=
    fun p _ hi ↦ by
      dsimp only [eYh]
      exact piSubtypeSplitEquiv_symm_apply_pos (α := fun i : relayNodes d ↦ Yhat i.1)
        (fun i : relayNodes d ↦ i.1 ∈ S) p hi
  have heYh_neg : ∀ p {i : relayNodes d} (hi : i.1 ∉ S), eYh.symm p i = p.2 ⟨i, hi⟩ :=
    fun p _ hi ↦ by
      dsimp only [eYh]
      exact piSubtypeSplitEquiv_symm_apply_neg (α := fun i : relayNodes d ↦ Yhat i.1)
        (fun i : relayNodes d ↦ i.1 ∈ S) p hi
  let eΩ : ((∀ i : Fin d, X i) × (∀ i : Fin d, Y i) × (∀ i : relayNodes d, Yhat i.1)) ≃
      ((∀ i : Fin d, X i) × (∀ i : Fin d, Y i) ×
        (∀ i : {i : relayNodes d // i.1 ∉ S}, Yhat i.1.1)) ×
        (∀ i : {i : relayNodes d // i.1 ∈ S}, Yhat i.1.1) :=
    { toFun := fun ω ↦ ((ω.1, ω.2.1, (eYh ω.2.2).2), (eYh ω.2.2).1)
      invFun := fun p ↦ (p.1.1, p.1.2.1, eYh.symm (p.2, p.1.2.2))
      left_inv := fun ⟨_, _, _⟩ ↦ by simp
      right_inv := fun ⟨⟨_, _, _⟩, _⟩ ↦ by simp }
  let base : (∀ i : Fin d, X i) × (∀ i : Fin d, Y i) ×
      (∀ i : {i : relayNodes d // i.1 ∉ S}, Yhat i.1.1) → ℝ≥0∞ :=
    fun t ↦ pX1 (t.1 (sourceNode d hd)) * (∏ i : relayNodes d, pX i (t.1 i.1)) *
      W t.1 t.2.1 * (∏ i : {i : relayNodes d // i.1 ∉ S},
        pYhat i.1 (t.1 i.1, t.2.1 i.1) (t.2.2 i))
  let f : (∀ i : {i : relayNodes d // i.1 ∈ S}, Yhat i.1.1) → ℝ≥0∞ :=
    fun yhIn ↦ ∏ i : {i : relayNodes d // i.1 ∈ S},
      pYhat i.1 (xS ⟨i.1.1, i.2⟩, yS ⟨i.1.1, i.2⟩) (yhIn i)
  have hf_sum : ∑' yhIn, f yhIn = 1 := by
    have hpi : f = PMF.pi fun i : {i : relayNodes d // i.1 ∈ S} ↦
        pYhat i.1 (xS ⟨i.1.1, i.2⟩, yS ⟨i.1.1, i.2⟩) := funext fun _ ↦ (PMF.pi_apply _ _).symm
    rw [hpi, PMF.tsum_coe]
  have hP_eval : ∀ t yhIn,
      (fun i : ↥S ↦ t.1 i.1) = xS → (fun i : ↥S ↦ t.2.1 i.1) = yS →
      cfJointPMF hd pX1 pX pYhat W (eΩ.symm (t, yhIn)) = base t * f yhIn := by
    intro t yhIn hx hy
    have he1 : (eΩ.symm (t, yhIn)).1 = t.1 := rfl
    have he2 : (eΩ.symm (t, yhIn)).2.1 = t.2.1 := rfl
    have he3 : (eΩ.symm (t, yhIn)).2.2 = eYh.symm (yhIn, t.2.2) := rfl
    dsimp only [base, f]
    rw [cfJointPMF_apply, he1, he2, he3]
    conv_lhs =>
      enter [2]
      rw [← Fintype.prod_subtype_mul_prod_subtype (fun i : relayNodes d ↦ i.1 ∈ S)]
    have hIn : (∏ i : {i : relayNodes d // i.1 ∈ S},
        pYhat i.1 (t.1 i.1.1, t.2.1 i.1.1) (eYh.symm (yhIn, t.2.2) i.1)) =
        ∏ i : {i : relayNodes d // i.1 ∈ S},
          pYhat i.1 (xS ⟨i.1.1, i.2⟩, yS ⟨i.1.1, i.2⟩) (yhIn i) :=
      Fintype.prod_congr _ _ fun i ↦ by
        rw [congrFun hx ⟨i.1.1, i.2⟩, congrFun hy ⟨i.1.1, i.2⟩, heYh_pos (yhIn, t.2.2) i.2]
    have hOut : (∏ i : {i : relayNodes d // i.1 ∉ S},
        pYhat i.1 (t.1 i.1.1, t.2.1 i.1.1) (eYh.symm (yhIn, t.2.2) i.1)) =
        ∏ i : {i : relayNodes d // i.1 ∉ S}, pYhat i.1 (t.1 i.1, t.2.1 i.1) (t.2.2 i) :=
      Fintype.prod_congr _ _ fun i ↦ by rw [heYh_neg (yhIn, t.2.2) i.2]
    rw [hIn, hOut]
    ring
  have hProj : ∀ t yhIn,
      (g ((eΩ.symm (t, yhIn)).1, (eΩ.symm (t, yhIn)).2.1,
          fun i ↦ (eΩ.symm (t, yhIn)).2.2 i.1),
        (xSubRV S (eΩ.symm (t, yhIn)), ySubRV S (eΩ.symm (t, yhIn)))) =
      (g t, (fun i : ↥S ↦ t.1 i.1, fun i : ↥S ↦ t.2.1 i.1)) := fun t yhIn ↦ by
    have hyhOut : (fun i : {i : relayNodes d // i.1 ∉ S} ↦ (eΩ.symm (t, yhIn)).2.2 i.1) =
        t.2.2 :=
      funext fun i ↦ by
        dsimp only [eΩ]
        exact heYh_neg (yhIn, t.2.2) i.2
    exact Prod.ext (congrArg g (Prod.ext rfl (Prod.ext rfl hyhOut)))
      (Prod.ext (funext fun i ↦ xSubRV_apply S _ i) (funext fun i ↦ ySubRV_apply S _ i))
  have hyhIn : ∀ t yhIn, yhatSubRV S (eΩ.symm (t, yhIn)) = yhIn := fun t yhIn ↦
    funext fun i ↦ by
      rw [yhatSubRV_apply]
      dsimp only [eΩ]
      exact heYh_pos (yhIn, t.2.2) i.2
  have hRHS : ((cfJointPMF hd pX1 pX pYhat W).map fun ω ↦
        (g (ω.1, ω.2.1, fun i ↦ ω.2.2 i.1), (xSubRV S ω, ySubRV S ω))) (v, (xS, yS)) =
      ∑' t, if g t = v ∧ (fun i : ↥S ↦ t.1 i.1) = xS ∧ (fun i : ↥S ↦ t.2.1 i.1) = yS
        then base t else 0 := by
    rw [PMF.map_apply, ← eΩ.symm.tsum_eq, tsum_prod']
    refine tsum_congr fun t ↦ ?_
    have hcond_iff : (v, (xS, yS)) = (g t, (fun i : ↥S ↦ t.1 i.1, fun i : ↥S ↦ t.2.1 i.1)) ↔
        (g t = v ∧ (fun i : ↥S ↦ t.1 i.1) = xS ∧ (fun i : ↥S ↦ t.2.1 i.1) = yS) := by
      simp [Prod.mk.injEq, eq_comm]
    simp_rw [hProj, hcond_iff]
    by_cases hcond : g t = v ∧ (fun i : ↥S ↦ t.1 i.1) = xS ∧ (fun i : ↥S ↦ t.2.1 i.1) = yS
    · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hcond))]
      trans ∑' yhIn, base t * f yhIn
      · refine tsum_congr fun yhIn ↦ ?_
        rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hcond))]
        exact hP_eval t yhIn hcond.2.1 hcond.2.2
      · rw [ENNReal.tsum_mul_left, hf_sum, mul_one]
    · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hcond h))]
      refine tsum_eq_zero_iff.mpr fun yhIn ↦ ?_
      exact ite_eq_right_iff.mpr (fun h ↦ False.elim (hcond h))
  rw [hRHS, PMF.map_apply, ← eΩ.symm.tsum_eq, tsum_prod', ← ENNReal.tsum_mul_left]
  refine tsum_congr fun t ↦ ?_
  have hcond_iff : ∀ yhIn,
      ((u, v, (xS, yS)) = (yhIn, g t, (fun i : ↥S ↦ t.1 i.1, fun i : ↥S ↦ t.2.1 i.1))) ↔
      (yhIn = u ∧ g t = v ∧ (fun i : ↥S ↦ t.1 i.1) = xS ∧ (fun i : ↥S ↦ t.2.1 i.1) = yS) :=
    fun yhIn ↦ by simp [Prod.mk.injEq, eq_comm]
  simp_rw [hyhIn, hProj, hcond_iff]
  by_cases hcond : g t = v ∧ (fun i : ↥S ↦ t.1 i.1) = xS ∧ (fun i : ↥S ↦ t.2.1 i.1) = yS
  · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hcond)), tsum_eq_single u]
    · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h ⟨rfl, hcond⟩)),
        hP_eval t u hcond.2.1 hcond.2.2, mul_comm]
    · intro yhIn hyh
      exact ite_eq_right_iff.mpr (fun h ↦ False.elim (hyh h.1))
  · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hcond h)), mul_zero]
    refine tsum_eq_zero_iff.mpr fun yhIn ↦ ?_
    exact ite_eq_right_iff.mpr (fun h ↦ False.elim (hcond h.2))

/-- Under `cfJointPMF`, $\hat{Y}_S$ is conditionally independent of any function of
$(X, Y, \hat{Y}_{\mathcal{S}(d)\setminus S})$ given $(X_S, Y_S)$. -/
theorem condMutualInfoRVBits_yhatSubRV_eq_zero [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    [∀ i, Fintype (Yhat i)] [Unique (X (destNode d hd))] (pX1 : PMF (X (sourceNode d hd)))
    (pX : ∀ i : relayNodes d, PMF (X i.1))
    (pYhat : ∀ i : relayNodes d, DiscreteChannel (X i.1 × Y i.1) (Yhat i.1))
    (W : DiscreteChannel (∀ i : Fin d, X i) (∀ i : Fin d, Y i))
    (S : Finset (Fin d)) {β : Type*} [Fintype β]
    (g : (∀ i : Fin d, X i) × (∀ i : Fin d, Y i) ×
      (∀ i : {i : relayNodes d // i.1 ∉ S}, Yhat i.1.1) → β) :
    condMutualInfoRVBits (cfJointPMF hd pX1 pX pYhat W)
      (yhatSubRV S) (fun ω ↦ g (ω.1, ω.2.1, fun i ↦ ω.2.2 i.1))
      (fun ω ↦ (xSubRV S ω, ySubRV S ω)) = 0 := by
  classical
  rw [condMutualInfoRVBits_eq_zero_iff]
  intro u v ⟨xS, yS⟩
  have h1 := cfJointPMF_yhat_marginal_helper hd pX1 pX pYhat W S g u v xS yS
  have h2 := cfJointPMF_yhat_marginal_helper hd pX1 pX pYhat W S (fun _ ↦ ()) u () xS yS
  have hmapU : ((cfJointPMF hd pX1 pX pYhat W).map fun ω ↦
        (yhatSubRV S ω, (xSubRV S ω, ySubRV S ω))) (u, (xS, yS)) =
      ((cfJointPMF hd pX1 pX pYhat W).map fun ω ↦
        (yhatSubRV S ω, (), (xSubRV S ω, ySubRV S ω))) (u, (), (xS, yS)) := by
    rw [PMF.map_apply, PMF.map_apply]
    refine tsum_congr fun ω ↦ ?_
    simp only [Prod.mk.injEq, true_and]
  have hmapW :
      ((cfJointPMF hd pX1 pX pYhat W).map fun ω ↦ (xSubRV S ω, ySubRV S ω)) (xS, yS) =
      ((cfJointPMF hd pX1 pX pYhat W).map fun ω ↦
        ((), (xSubRV S ω, ySubRV S ω))) ((), (xS, yS)) := by
    rw [PMF.map_apply, PMF.map_apply]
    refine tsum_congr fun ω ↦ ?_
    simp only [Prod.mk.injEq, true_and]
  rw [h1, hmapU, h2, hmapW]
  ring

/-- Under `cfJointPMF`, $H(\hat{Y}_S \mid X_S Y_S) = \sum_{i \in S} H(\hat{Y}_i \mid X_i Y_i)$ for
every $S \subseteq \mathcal{S}(d)$. -/
theorem condEntropyRVBits_yhatSubRV_eq_sum [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    [∀ i, Fintype (Yhat i)] [Unique (X (destNode d hd))] (pX1 : PMF (X (sourceNode d hd)))
    (pX : ∀ i : relayNodes d, PMF (X i.1))
    (pYhat : ∀ i : relayNodes d, DiscreteChannel (X i.1 × Y i.1) (Yhat i.1))
    (W : DiscreteChannel (∀ i : Fin d, X i) (∀ i : Fin d, Y i))
    {S : Finset (Fin d)} (hS : S ⊆ relayNodes d) :
    condEntropyRVBits (cfJointPMF hd pX1 pX pYhat W)
      (yhatSubRV S) (fun ω ↦ (xSubRV S ω, ySubRV S ω)) =
    ∑ i : relayNodes d, if i.1 ∈ S then
      condEntropyRVBits (cfJointPMF hd pX1 pX pYhat W)
        (fun ω ↦ ω.2.2 i) (fun ω ↦ (ω.1 i.1, ω.2.1 i.1)) else 0 := by
  classical
  set P := cfJointPMF hd pX1 pX pYhat W
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, ↓reduceIte, Finset.sum_const_zero]
    have _ : Subsingleton (∀ i : {i : relayNodes d // i.1 ∈ (∅ : Finset (Fin d))}, Yhat i.1.1) :=
      ⟨fun _ _ ↦ funext fun i ↦ False.elim (Finset.notMem_empty _ i.2)⟩
    exact condEntropyRVBits_of_subsingleton_left P _ _
  | @insert a T ha ih =>
    have ha_rel : a ∈ relayNodes d := hS (Finset.mem_insert_self a T)
    have hT_rel : T ⊆ relayNodes d := (Finset.subset_insert a T).trans hS
    have hsum : (∑ i : relayNodes d, if i.1 ∈ insert a T then
          condEntropyRVBits P (fun ω ↦ ω.2.2 i) (fun ω ↦ (ω.1 i.1, ω.2.1 i.1)) else 0) =
        condEntropyRVBits P (fun ω ↦ ω.2.2 ⟨a, ha_rel⟩) (fun ω ↦ (ω.1 a, ω.2.1 a)) +
          ∑ i : relayNodes d, if i.1 ∈ T then
            condEntropyRVBits P (fun ω ↦ ω.2.2 i) (fun ω ↦ (ω.1 i.1, ω.2.1 i.1)) else 0 := by
      rw [Fintype.sum_eq_add_sum_compl ⟨a, ha_rel⟩,
        Fintype.sum_eq_add_sum_compl ⟨a, ha_rel⟩]
      simp only [Finset.mem_insert_self, ↓reduceIte, ha, zero_add]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne : i.1 ≠ a := fun h ↦
        (Finset.mem_compl.mp hi) (Finset.mem_singleton.mpr (Subtype.ext h))
      simp [Finset.mem_insert, hne]
    rw [hsum, ← ih hT_rel]
    have hdisj : Disjoint ({a} : Finset (Fin d)) T := Finset.disjoint_singleton_left.mpr ha
    have hins : insert a T = ({a} : Finset (Fin d)) ∪ T := Finset.insert_eq a T
    let eYh := (yhatSubCongr (Yhat := Yhat) hins).trans (yhatSubUnionEquiv (Yhat := Yhat) hdisj)
    let eX := (piFinsetCongr (α := X) hins).trans (piFinsetUnionEquiv (α := X) hdisj)
    let eY := (piFinsetCongr (α := Y) hins).trans (piFinsetUnionEquiv (α := Y) hdisj)
    let eCond : ((∀ i : ↥(insert a T), X i.1) × (∀ i : ↥(insert a T), Y i.1)) ≃
        ((∀ i : ↥({a} : Finset (Fin d)), X i.1) × (∀ i : ↥({a} : Finset (Fin d)), Y i.1)) ×
          ((∀ i : ↥T, X i.1) × (∀ i : ↥T, Y i.1)) :=
      { toFun := fun p ↦ (((eX p.1).1, (eY p.2).1), ((eX p.1).2, (eY p.2).2))
        invFun := fun q ↦ (eX.symm (q.1.1, q.2.1), eY.symm (q.1.2, q.2.2))
        left_inv := fun ⟨_, _⟩ ↦ by simp
        right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ by simp }
    rw [condEntropyRVBits_equiv_left P eYh (yhatSubRV (insert a T))
        (fun ω ↦ (yhatSubRV {a} ω, yhatSubRV T ω))
        (fun ω ↦ Prod.ext
          (funext fun i ↦ by
            dsimp only [eYh]
            rw [Equiv.trans_apply, yhatSubUnionEquiv_apply_fst, yhatSubCongr_apply,
              yhatSubRV_apply, yhatSubRV_apply])
          (funext fun j ↦ by
            dsimp only [eYh]
            rw [Equiv.trans_apply, yhatSubUnionEquiv_apply_snd, yhatSubCongr_apply,
              yhatSubRV_apply, yhatSubRV_apply])),
      condEntropyRVBits_equiv_right P eCond (fun ω ↦ (yhatSubRV {a} ω, yhatSubRV T ω))
        (fun ω ↦ (xSubRV (insert a T) ω, ySubRV (insert a T) ω))
        (fun ω ↦ ((xSubRV {a} ω, ySubRV {a} ω), (xSubRV T ω, ySubRV T ω)))
        (fun ω ↦ by
          change (((eX (xSubRV (insert a T) ω)).1, (eY (ySubRV (insert a T) ω)).1),
              ((eX (xSubRV (insert a T) ω)).2, (eY (ySubRV (insert a T) ω)).2)) =
            ((xSubRV {a} ω, ySubRV {a} ω), (xSubRV T ω, ySubRV T ω))
          refine Prod.ext (Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_))
            (Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_))
          · dsimp only [eX]
            rw [Equiv.trans_apply, piFinsetUnionEquiv_apply_fst, piFinsetCongr_apply,
              xSubRV_apply, xSubRV_apply]
          · dsimp only [eY]
            rw [Equiv.trans_apply, piFinsetUnionEquiv_apply_fst, piFinsetCongr_apply,
              ySubRV_apply, ySubRV_apply]
          · dsimp only [eX]
            rw [Equiv.trans_apply, piFinsetUnionEquiv_apply_snd, piFinsetCongr_apply,
              xSubRV_apply, xSubRV_apply]
          · dsimp only [eY]
            rw [Equiv.trans_apply, piFinsetUnionEquiv_apply_snd, piFinsetCongr_apply,
              ySubRV_apply, ySubRV_apply]),
      condEntropyRVBits_prod_left P]
    have hT_eq : condEntropyRVBits P (yhatSubRV T)
          (fun ω ↦ ((xSubRV {a} ω, ySubRV {a} ω), (xSubRV T ω, ySubRV T ω))) =
        condEntropyRVBits P (yhatSubRV T) (fun ω ↦ (xSubRV T ω, ySubRV T ω)) := by
      have hmiT := condMutualInfoRVBits_yhatSubRV_eq_zero hd pX1 pX pYhat W T
        (fun t ↦ (t.1 a, t.2.1 a))
      have hsub := condMutualInfoRVBits_eq_cond_sub P (yhatSubRV T)
        (fun ω ↦ (ω.1 a, ω.2.1 a)) (fun ω ↦ (xSubRV T ω, ySubRV T ω))
      let eSingle := ((piFinsetSingletonEquiv (α := X) a).prodCongr
        (piFinsetSingletonEquiv (α := Y) a)).prodCongr
        (Equiv.refl ((∀ i : ↥T, X i.1) × (∀ i : ↥T, Y i.1)))
      rw [condEntropyRVBits_equiv_right P eSingle (yhatSubRV T)
        (fun ω ↦ ((xSubRV {a} ω, ySubRV {a} ω), (xSubRV T ω, ySubRV T ω)))
        (fun ω ↦ ((ω.1 a, ω.2.1 a), (xSubRV T ω, ySubRV T ω)))
        (fun ω ↦ Prod.ext (Prod.ext
          (by dsimp only [eSingle]; simp [piFinsetSingletonEquiv_apply, xSubRV_apply])
          (by dsimp only [eSingle]; simp [piFinsetSingletonEquiv_apply, ySubRV_apply])) rfl)]
      linarith
    let gT : (∀ i : Fin d, X i) × (∀ i : Fin d, Y i) ×
        (∀ i : {i : relayNodes d // i.1 ∉ ({a} : Finset (Fin d))}, Yhat i.1.1) →
        (∀ i : ↥T, X i.1) × (∀ i : ↥T, Y i.1) ×
          (∀ i : {i : relayNodes d // i.1 ∈ T}, Yhat i.1.1) :=
      fun t ↦ (fun i ↦ t.1 i.1, fun i ↦ t.2.1 i.1,
        fun i ↦ t.2.2 ⟨i.1, Finset.notMem_singleton.mpr (fun h ↦ ha (h ▸ i.2))⟩)
    have ha_eq : condEntropyRVBits P (yhatSubRV {a})
          (fun ω ↦ (yhatSubRV T ω, (xSubRV {a} ω, ySubRV {a} ω), (xSubRV T ω, ySubRV T ω))) =
        condEntropyRVBits P (fun ω ↦ ω.2.2 ⟨a, ha_rel⟩) (fun ω ↦ (ω.1 a, ω.2.1 a)) := by
      have hmia := condMutualInfoRVBits_yhatSubRV_eq_zero hd pX1 pX pYhat W {a} gT
      have hsub := condMutualInfoRVBits_eq_cond_sub P (yhatSubRV {a})
        (fun ω ↦ gT (ω.1, ω.2.1, fun i ↦ ω.2.2 i.1))
        (fun ω ↦ (xSubRV {a} ω, ySubRV {a} ω))
      let ePerm : (((∀ i : ↥T, X i.1) × (∀ i : ↥T, Y i.1) ×
            (∀ i : {i : relayNodes d // i.1 ∈ T}, Yhat i.1.1)) ×
          ((∀ i : ↥({a} : Finset (Fin d)), X i.1) × (∀ i : ↥({a} : Finset (Fin d)), Y i.1))) ≃
          ((∀ i : {i : relayNodes d // i.1 ∈ T}, Yhat i.1.1) ×
          (((∀ i : ↥({a} : Finset (Fin d)), X i.1) × (∀ i : ↥({a} : Finset (Fin d)), Y i.1)) ×
            ((∀ i : ↥T, X i.1) × (∀ i : ↥T, Y i.1)))) :=
        { toFun := fun p ↦ (p.1.2.2, (p.2, (p.1.1, p.1.2.1)))
          invFun := fun q ↦ ((q.2.2.1, q.2.2.2, q.1), q.2.1)
          left_inv := fun ⟨⟨_, _, _⟩, ⟨_, _⟩⟩ ↦ rfl
          right_inv := fun ⟨_, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩ ↦ rfl }
      have he1 : condEntropyRVBits P (yhatSubRV {a})
            (fun ω ↦ (yhatSubRV T ω, (xSubRV {a} ω, ySubRV {a} ω), (xSubRV T ω, ySubRV T ω))) =
          condEntropyRVBits P (yhatSubRV {a}) (fun ω ↦ (xSubRV {a} ω, ySubRV {a} ω)) := by
        rw [← condEntropyRVBits_equiv_right P ePerm (yhatSubRV {a})
          (fun ω ↦ (gT (ω.1, ω.2.1, fun i ↦ ω.2.2 i.1), (xSubRV {a} ω, ySubRV {a} ω)))
          (fun ω ↦ (yhatSubRV T ω, (xSubRV {a} ω, ySubRV {a} ω), (xSubRV T ω, ySubRV T ω)))
          (fun ω ↦ by
            dsimp only [ePerm, gT]
            exact Prod.ext (funext fun i ↦ (yhatSubRV_apply T ω i).symm)
              (Prod.ext rfl (Prod.ext (funext fun i ↦ (xSubRV_apply T ω i).symm)
                (funext fun i ↦ (ySubRV_apply T ω i).symm))))]
        linarith
      rw [he1,
        condEntropyRVBits_equiv_left P (yhatSubSingletonEquiv (Yhat := Yhat) ha_rel)
          (yhatSubRV {a}) (fun ω ↦ ω.2.2 ⟨a, ha_rel⟩)
          (fun ω ↦ by rw [yhatSubSingletonEquiv_apply, yhatSubRV_apply]),
        condEntropyRVBits_equiv_right P
          ((piFinsetSingletonEquiv (α := X) a).prodCongr (piFinsetSingletonEquiv (α := Y) a))
          (fun ω ↦ ω.2.2 ⟨a, ha_rel⟩)
          (fun ω ↦ (xSubRV {a} ω, ySubRV {a} ω)) (fun ω ↦ (ω.1 a, ω.2.1 a))
          (fun ω ↦ by simp [piFinsetSingletonEquiv_apply, xSubRV_apply, ySubRV_apply])]
    rw [hT_eq, ha_eq, add_comm]

private lemma piFinsetUnion_symm_xSubRV {S : Finset (Fin d)} (hS : S ⊆ relayNodes d)
    (ω : (∀ i : Fin d, X i) × (∀ i : Fin d, Y i) × (∀ i : relayNodes d, Yhat i.1)) :
    ((piFinsetCongr (α := X) (Finset.union_sdiff_of_subset hS).symm).trans
      (piFinsetUnionEquiv (α := X) (Finset.disjoint_sdiff : Disjoint S (relayNodes d \ S)))).symm
      (xSubRV S ω, xSubRV (relayNodes d \ S) ω) = xSubRV (relayNodes d) ω := by
  ext i
  rw [Equiv.symm_trans_apply, piFinsetCongr_symm_apply]
  by_cases hiS : i.1 ∈ S
  · rw [piFinsetUnionEquiv_symm_apply_left _ _ _ hiS]
    exact (xSubRV_apply S ω _).trans (xSubRV_apply (relayNodes d) ω i).symm
  · have hiSc : i.1 ∈ relayNodes d \ S := Finset.mem_sdiff.mpr ⟨i.2, hiS⟩
    rw [piFinsetUnionEquiv_symm_apply_right _ _ _ hiSc]
    exact (xSubRV_apply (relayNodes d \ S) ω _).trans (xSubRV_apply (relayNodes d) ω i).symm

/-- Exact algebraic identity connecting the composite rate bound gap and the cut-set
mutual-information difference for every $S \subseteq \mathcal{S}(d)$ under `cfJointPMF`. -/
theorem compositeRateBound_sub_sum_relayCondMI [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    [∀ i, Fintype (Yhat i)] [Unique (X (destNode d hd))] (pX1 : PMF (X (sourceNode d hd)))
    (pX : ∀ i : relayNodes d, PMF (X i.1))
    (pYhat : ∀ i : relayNodes d, DiscreteChannel (X i.1 × Y i.1) (Yhat i.1))
    (W : DiscreteChannel (∀ i : Fin d, X i) (∀ i : Fin d, Y i))
    {S : Finset (Fin d)} (hS : S ⊆ relayNodes d) :
    compositeRateBound hd (cfJointPMF hd pX1 pX pYhat W) S -
        (∑ i : relayNodes d, if i.1 ∈ S then
          relayCondMI (cfJointPMF hd pX1 pX pYhat W) i else 0) =
      condMutualInfoRVBits (cfJointPMF hd pX1 pX pYhat W)
        (xSubRV S) (fun ω ↦ (yhatSubRV (relayNodes d \ S) ω, yDestRV hd ω))
        (xSubRV (relayNodes d \ S)) -
      condMutualInfoRVBits (cfJointPMF hd pX1 pX pYhat W)
        (yhatSubRV S) (ySubRV S)
        (fun ω ↦ (xSubRV (relayNodes d) ω, yhatSubRV (relayNodes d \ S) ω, yDestRV hd ω)) := by
  classical
  set P := cfJointPMF hd pX1 pX pYhat W
  have hnode : ∀ i : relayNodes d,
      nodeJointEntropyBits P i - relayCondMI P i =
        entropyRVBits P (fun ω ↦ ω.1 i.1) +
          condEntropyRVBits P (fun ω ↦ ω.2.2 i) (fun ω ↦ (ω.1 i.1, ω.2.1 i.1)) := fun i ↦ by
    rw [nodeJointEntropyBits_def, relayCondMI_def, condMutualInfoRVBits_eq_cond_sub,
      ← entropyRVBits_equiv P (Equiv.prodComm (Yhat i.1) (X i.1))
        (fun ω ↦ (ω.2.2 i, ω.1 i.1)) (fun ω ↦ (ω.1 i.1, ω.2.2 i)) (fun _ ↦ rfl),
      entropyRVBits_prod_eq_right P (fun ω ↦ ω.2.2 i) (fun ω ↦ ω.1 i.1),
      ← condEntropyRVBits_equiv_right P (Equiv.prodComm (Y i.1) (X i.1))
        (fun ω ↦ ω.2.2 i) (fun ω ↦ (ω.2.1 i.1, ω.1 i.1))
        (fun ω ↦ (ω.1 i.1, ω.2.1 i.1)) (fun _ ↦ rfl)]
    ring
  have hsum_node : sumNodeJointEntropyBits P S -
        (∑ i : relayNodes d, if i.1 ∈ S then relayCondMI P i else 0) =
      entropyRVBits P (xSubRV S) +
        condEntropyRVBits P (yhatSubRV S) (fun ω ↦ (xSubRV S ω, ySubRV S ω)) := by
    rw [sumNodeJointEntropyBits_def, ← Finset.sum_sub_distrib,
      condEntropyRVBits_yhatSubRV_eq_sum hd pX1 pX pYhat W hS,
      entropyRVBits_xSubRV_eq_sum hd pX1 pX pYhat W S]
    have hX_sum : (∑ i ∈ S, entropyRVBits P (fun ω ↦ ω.1 i)) =
        ∑ i : relayNodes d, if i.1 ∈ S then entropyRVBits P (fun ω ↦ ω.1 i.1) else 0 := by
      have hsub : (∑ i ∈ S, entropyRVBits P (fun ω ↦ ω.1 i)) =
          ∑ i ∈ relayNodes d, if i ∈ S then entropyRVBits P (fun ω ↦ ω.1 i) else 0 := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr (by
          ext i
          simp only [Finset.mem_filter]
          exact ⟨fun hi ↦ ⟨hS hi, hi⟩, fun h ↦ h.2⟩) (fun _ _ ↦ rfl)
      rw [hsub, ← Finset.sum_coe_sort (relayNodes d)
        (fun i ↦ if i ∈ S then entropyRVBits P (fun ω ↦ ω.1 i) else 0)]
    rw [hX_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with hi
    · exact hnode i
    · ring
  have hX_indep : entropyRVBits P (xSubRV S) =
      condEntropyRVBits P (xSubRV S) (xSubRV (relayNodes d \ S)) :=
    (condEntropyRVBits_xSubRV_of_disjoint hd pX1 pX pYhat W
      (Finset.disjoint_sdiff : Disjoint S (relayNodes d \ S))).symm
  let eXrel := (piFinsetCongr (α := X) (Finset.union_sdiff_of_subset hS).symm).trans
    (piFinsetUnionEquiv (α := X) (Finset.disjoint_sdiff : Disjoint S (relayNodes d \ S)))
  let gFull : (∀ i : Fin d, X i) × (∀ i : Fin d, Y i) ×
      (∀ i : {i : relayNodes d // i.1 ∉ S}, Yhat i.1.1) →
      (∀ i : ↥(relayNodes d \ S), X i.1) ×
        (∀ i : {i : relayNodes d // i.1 ∈ relayNodes d \ S}, Yhat i.1.1) ×
        Y (destNode d hd) :=
    fun t ↦ (fun i ↦ t.1 i.1, fun i ↦ t.2.2 ⟨i.1, (Finset.mem_sdiff.mp i.2).2⟩,
      t.2.1 (destNode d hd))
  have hYh_indep : condEntropyRVBits P (yhatSubRV S) (fun ω ↦ (xSubRV S ω, ySubRV S ω)) =
      condEntropyRVBits P (yhatSubRV S)
        (fun ω ↦ (ySubRV S ω,
          (xSubRV (relayNodes d) ω, yhatSubRV (relayNodes d \ S) ω, yDestRV hd ω))) := by
    have hmi := condMutualInfoRVBits_yhatSubRV_eq_zero hd pX1 pX pYhat W S gFull
    have hsub := condMutualInfoRVBits_eq_cond_sub P (yhatSubRV S)
      (fun ω ↦ gFull (ω.1, ω.2.1, fun i ↦ ω.2.2 i.1))
      (fun ω ↦ (xSubRV S ω, ySubRV S ω))
    let eCond : ((∀ i : ↥(relayNodes d \ S), X i.1) ×
          (∀ i : {i : relayNodes d // i.1 ∈ relayNodes d \ S}, Yhat i.1.1) ×
          Y (destNode d hd)) × ((∀ i : ↥S, X i.1) × (∀ i : ↥S, Y i.1)) ≃
        (∀ i : ↥S, Y i.1) ×
          ((∀ i : ↥(relayNodes d), X i.1) ×
            (∀ i : {i : relayNodes d // i.1 ∈ relayNodes d \ S}, Yhat i.1.1) ×
            Y (destNode d hd)) :=
      { toFun := fun p ↦ (p.2.2, (eXrel.symm (p.2.1, p.1.1), p.1.2))
        invFun := fun q ↦ (((eXrel q.2.1).2, q.2.2), ((eXrel q.2.1).1, q.1))
        left_inv := fun ⟨⟨_, _, _⟩, ⟨_, _⟩⟩ ↦ by simp
        right_inv := fun ⟨_, ⟨_, _, _⟩⟩ ↦ by simp }
    have heq_apply : ∀ ω,
        eCond (gFull (ω.1, ω.2.1, fun i ↦ ω.2.2 i.1), (xSubRV S ω, ySubRV S ω)) =
          (ySubRV S ω, (xSubRV (relayNodes d) ω, yhatSubRV (relayNodes d \ S) ω,
            yDestRV hd ω)) := fun ω ↦ by
      change (ySubRV S ω, (eXrel.symm (xSubRV S ω, fun i : ↥(relayNodes d \ S) ↦ ω.1 i.1),
          (fun i : {i : relayNodes d // i.1 ∈ relayNodes d \ S} ↦ ω.2.2 i.1,
            ω.2.1 (destNode d hd)))) =
        (ySubRV S ω, (xSubRV (relayNodes d) ω, yhatSubRV (relayNodes d \ S) ω,
          yDestRV hd ω))
      refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ ?_))
      · have hxSc : (fun i : ↥(relayNodes d \ S) ↦ ω.1 i.1) = xSubRV (relayNodes d \ S) ω :=
          funext fun i ↦ (xSubRV_apply (relayNodes d \ S) ω i).symm
        rw [hxSc]
        exact piFinsetUnion_symm_xSubRV hS ω
      · ext i
        exact (yhatSubRV_apply (relayNodes d \ S) ω i).symm
      · exact (yDestRV_apply hd ω).symm
    rw [← condEntropyRVBits_equiv_right P eCond (yhatSubRV S)
      (fun ω ↦ (gFull (ω.1, ω.2.1, fun i ↦ ω.2.2 i.1), (xSubRV S ω, ySubRV S ω)))
      (fun ω ↦ (ySubRV S ω, (xSubRV (relayNodes d) ω, yhatSubRV (relayNodes d \ S) ω,
        yDestRV hd ω)))
      heq_apply]
    linarith
  have hchain : condEntropyRVBits P (xySubRV S)
        (fun ω ↦ (xySubRV (relayNodes d \ S) ω, yDestRV hd ω)) =
      condEntropyRVBits P (xSubRV S)
        (fun ω ↦ (xSubRV (relayNodes d \ S) ω, yhatSubRV (relayNodes d \ S) ω, yDestRV hd ω)) +
      condEntropyRVBits P (yhatSubRV S)
        (fun ω ↦ (xSubRV (relayNodes d) ω, yhatSubRV (relayNodes d \ S) ω, yDestRV hd ω)) := by
    let eL : ((∀ i : ↥S, X i.1) × (∀ i : {i : relayNodes d // i.1 ∈ S}, Yhat i.1.1)) ≃
        ((∀ i : {i : relayNodes d // i.1 ∈ S}, Yhat i.1.1) × (∀ i : ↥S, X i.1)) :=
      Equiv.prodComm _ _
    let eR1 : ((∀ i : ↥(relayNodes d \ S), X i.1) ×
          (∀ i : {i : relayNodes d // i.1 ∈ relayNodes d \ S}, Yhat i.1.1)) ×
          Y (destNode d hd) ≃
        (∀ i : ↥(relayNodes d \ S), X i.1) ×
          (∀ i : {i : relayNodes d // i.1 ∈ relayNodes d \ S}, Yhat i.1.1) ×
          Y (destNode d hd) :=
      Equiv.prodAssoc _ _ _
    have heq_xy1 : xySubRV (X := X) (Y := Y) (Yhat := Yhat) S =
        (fun ω ↦ (xSubRV S ω, yhatSubRV S ω)) :=
      funext fun ω ↦ xySubRV_apply S ω
    have heq_xy2 : (fun ω : (∀ i : Fin d, X i) × (∀ i : Fin d, Y i) ×
          (∀ i : relayNodes d, Yhat i.1) ↦ (xySubRV (relayNodes d \ S) ω, yDestRV hd ω)) =
        (fun ω ↦ ((xSubRV (relayNodes d \ S) ω, yhatSubRV (relayNodes d \ S) ω),
          yDestRV hd ω)) :=
      funext fun ω ↦ Prod.ext (xySubRV_apply (relayNodes d \ S) ω) rfl
    rw [heq_xy1, heq_xy2,
      condEntropyRVBits_equiv_left P eL
        (fun ω ↦ (xSubRV S ω, yhatSubRV S ω)) (fun ω ↦ (yhatSubRV S ω, xSubRV S ω))
        (fun _ ↦ rfl),
      condEntropyRVBits_equiv_right P eR1
        (fun ω ↦ (yhatSubRV S ω, xSubRV S ω))
        (fun ω ↦ ((xSubRV (relayNodes d \ S) ω, yhatSubRV (relayNodes d \ S) ω), yDestRV hd ω))
        (fun ω ↦ (xSubRV (relayNodes d \ S) ω, yhatSubRV (relayNodes d \ S) ω, yDestRV hd ω))
        (fun _ ↦ rfl),
      condEntropyRVBits_prod_left P]
    congr 1
    let eR2 : (∀ i : ↥S, X i.1) × ((∀ i : ↥(relayNodes d \ S), X i.1) ×
          (∀ i : {i : relayNodes d // i.1 ∈ relayNodes d \ S}, Yhat i.1.1) ×
          Y (destNode d hd)) ≃
        (∀ i : ↥(relayNodes d), X i.1) ×
          (∀ i : {i : relayNodes d // i.1 ∈ relayNodes d \ S}, Yhat i.1.1) ×
          Y (destNode d hd) :=
      { toFun := fun p ↦ (eXrel.symm (p.1, p.2.1), p.2.2)
        invFun := fun q ↦ ((eXrel q.1).1, ((eXrel q.1).2, q.2))
        left_inv := fun ⟨_, ⟨_, _, _⟩⟩ ↦ by simp
        right_inv := fun ⟨_, _, _⟩ ↦ by simp }
    exact condEntropyRVBits_equiv_right P eR2 (yhatSubRV S)
      (fun ω ↦ (xSubRV S ω,
        (xSubRV (relayNodes d \ S) ω, yhatSubRV (relayNodes d \ S) ω, yDestRV hd ω)))
      (fun ω ↦ (xSubRV (relayNodes d) ω, yhatSubRV (relayNodes d \ S) ω, yDestRV hd ω))
      (fun ω ↦ by
        change (eXrel.symm (xSubRV S ω, xSubRV (relayNodes d \ S) ω),
            (yhatSubRV (relayNodes d \ S) ω, yDestRV hd ω)) =
          (xSubRV (relayNodes d) ω, (yhatSubRV (relayNodes d \ S) ω, yDestRV hd ω))
        exact Prod.ext (piFinsetUnion_symm_xSubRV hS ω) rfl)
  have hid : compositeRateBound hd P S -
        (∑ i : relayNodes d, if i.1 ∈ S then relayCondMI P i else 0) =
      (sumNodeJointEntropyBits P S -
        (∑ i : relayNodes d, if i.1 ∈ S then relayCondMI P i else 0)) -
      condEntropyRVBits P (xySubRV S)
        (fun ω ↦ (xySubRV (relayNodes d \ S) ω, yDestRV hd ω)) := by
    rw [compositeRateBound_def]; ring
  rw [hid, hsum_node, hX_indep, hYh_indep, hchain,
    condMutualInfoRVBits_eq_cond_sub P (xSubRV S)
      (fun ω ↦ (yhatSubRV (relayNodes d \ S) ω, yDestRV hd ω))
      (xSubRV (relayNodes d \ S)),
    condMutualInfoRVBits_eq_cond_sub P (yhatSubRV S) (ySubRV S)
      (fun ω ↦ (xSubRV (relayNodes d) ω, yhatSubRV (relayNodes d \ S) ω, yDestRV hd ω))]
  let eFlip : ((∀ i : ↥(relayNodes d \ S), X i.1) ×
        (∀ i : {i : relayNodes d // i.1 ∈ relayNodes d \ S}, Yhat i.1.1) ×
        Y (destNode d hd)) ≃
      ((∀ i : {i : relayNodes d // i.1 ∈ relayNodes d \ S}, Yhat i.1.1) ×
        Y (destNode d hd)) × (∀ i : ↥(relayNodes d \ S), X i.1) :=
    { toFun := fun p ↦ ((p.2.1, p.2.2), p.1)
      invFun := fun q ↦ (q.2, q.1.1, q.1.2)
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  rw [condEntropyRVBits_equiv_right P eFlip (xSubRV S)
    (fun ω ↦ (xSubRV (relayNodes d \ S) ω, yhatSubRV (relayNodes d \ S) ω, yDestRV hd ω))
    (fun ω ↦ ((yhatSubRV (relayNodes d \ S) ω, yDestRV hd ω), xSubRV (relayNodes d \ S) ω))
    (fun _ ↦ rfl)]
  ring

/-- Existence of a compression rate vector $\hat{\mathbf{R}} \in \hat{\mathcal{R}}_d$ satisfying
$I(\hat{Y}_i; Y_i \mid X_i) < \hat{R}_i$ for every relay $i \in \mathcal{S}(d)$ under the
cut-set mutual-information condition. -/
theorem exists_mem_compositeRateRegion_of_cutSet [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    [∀ i, Fintype (Yhat i)] [Unique (X (destNode d hd))] (pX1 : PMF (X (sourceNode d hd)))
    (pX : ∀ i : relayNodes d, PMF (X i.1))
    (pYhat : ∀ i : relayNodes d, DiscreteChannel (X i.1 × Y i.1) (Yhat i.1))
    (W : DiscreteChannel (∀ i : Fin d, X i) (∀ i : Fin d, Y i))
    (hcut : ∀ S : Finset (Fin d), S ⊆ relayNodes d → S.Nonempty →
      condMutualInfoRVBits (cfJointPMF hd pX1 pX pYhat W)
        (yhatSubRV S) (ySubRV S)
        (fun ω ↦ (xSubRV (relayNodes d) ω, yhatSubRV (relayNodes d \ S) ω, yDestRV hd ω)) <
      condMutualInfoRVBits (cfJointPMF hd pX1 pX pYhat W)
        (xSubRV S) (fun ω ↦ (yhatSubRV (relayNodes d \ S) ω, yDestRV hd ω))
        (xSubRV (relayNodes d \ S))) :
    ∃ Rhat : relayNodes d → ℝ,
      Rhat ∈ compositeRateRegion hd (cfJointPMF hd pX1 pX pYhat W) ∧
        ∀ i : relayNodes d, relayCondMI (cfJointPMF hd pX1 pX pYhat W) i < Rhat i := by
  classical
  set P := cfJointPMF hd pX1 pX pYhat W
  let F : Finset (Finset (Fin d)) := (relayNodes d).powerset.filter Finset.Nonempty
  have hF_ne : F.Nonempty := ⟨relayNodes d,
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, relayNodes_nonempty d hd⟩⟩
  let gap : Finset (Fin d) → ℝ := fun S ↦
    compositeRateBound hd P S - ∑ i : relayNodes d, if i.1 ∈ S then relayCondMI P i else 0
  let δ : ℝ := F.inf' hF_ne gap
  have hδ_pos : 0 < δ := by
    rw [Finset.lt_inf'_iff]
    intro S hSF
    obtain ⟨hS_sub, hS_ne⟩ := Finset.mem_filter.mp hSF
    rw [Finset.mem_powerset] at hS_sub
    have hid := compositeRateBound_sub_sum_relayCondMI hd pX1 pX pYhat W hS_sub
    have hlt := hcut S hS_sub hS_ne
    dsimp only [gap]
    linarith
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  let slack : ℝ := δ / (2 * (d : ℝ))
  have hslack_pos : 0 < slack := div_pos hδ_pos (by positivity)
  refine ⟨fun i ↦ relayCondMI P i + slack, ?_, fun i ↦ by linarith⟩
  rw [mem_compositeRateRegion_iff]
  intro S hS_sub hS_ne
  have hSF : S ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS_sub, hS_ne⟩
  have hδ_le : δ ≤ gap S := Finset.inf'_le gap hSF
  have hrate : rateSum (fun i ↦ relayCondMI P i + slack) S =
      (∑ i : relayNodes d, if i.1 ∈ S then relayCondMI P i else 0) +
        ((Finset.univ.filter fun i : relayNodes d ↦ i.1 ∈ S).card : ℝ) * slack := by
    rw [rateSum_def]
    have hsplit : (∑ i : relayNodes d, if i.1 ∈ S then relayCondMI P i + slack else 0) =
        (∑ i : relayNodes d, if i.1 ∈ S then relayCondMI P i else 0) +
          (∑ i : relayNodes d, if i.1 ∈ S then slack else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> ring
    rw [hsplit]
    congr 1
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard_le : ((Finset.univ.filter fun i : relayNodes d ↦ i.1 ∈ S).card : ℝ) ≤ (d : ℝ) := by
    exact_mod_cast (Finset.card_le_univ _).trans
      (by rw [Fintype.card_coe, card_relayNodes d hd]; omega)
  have hslack_lt :
      ((Finset.univ.filter fun i : relayNodes d ↦ i.1 ∈ S).card : ℝ) * slack < δ := by
    calc ((Finset.univ.filter fun i : relayNodes d ↦ i.1 ∈ S).card : ℝ) * slack
      _ ≤ (d : ℝ) * slack := mul_le_mul_of_nonneg_right hcard_le hslack_pos.le
      _ = δ / 2 := by dsimp only [slack]; field_simp [hd_pos.ne']
      _ < δ := by linarith
  dsimp only [gap] at hδ_le
  linarith

/-- **Cut-set equivalence**: a compression rate vector $\hat{\mathbf{R}} \in \hat{\mathcal{R}}_d$
satisfying $I(\hat{Y}_i; Y_i \mid X_i) < \hat{R}_i$ for all relays $i \in \mathcal{S}(d)$ exists
if and only if the strict cut-set mutual-information condition holds for every nonempty
$S \subseteq \mathcal{S}(d)$. -/
theorem exists_mem_compositeRateRegion_iff_cutSet [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    [∀ i, Fintype (Yhat i)] [Unique (X (destNode d hd))] (pX1 : PMF (X (sourceNode d hd)))
    (pX : ∀ i : relayNodes d, PMF (X i.1))
    (pYhat : ∀ i : relayNodes d, DiscreteChannel (X i.1 × Y i.1) (Yhat i.1))
    (W : DiscreteChannel (∀ i : Fin d, X i) (∀ i : Fin d, Y i)) :
    (∃ Rhat : relayNodes d → ℝ,
      Rhat ∈ compositeRateRegion hd (cfJointPMF hd pX1 pX pYhat W) ∧
        ∀ i : relayNodes d, relayCondMI (cfJointPMF hd pX1 pX pYhat W) i < Rhat i) ↔
    (∀ S : Finset (Fin d), S ⊆ relayNodes d → S.Nonempty →
      condMutualInfoRVBits (cfJointPMF hd pX1 pX pYhat W)
        (yhatSubRV S) (ySubRV S)
        (fun ω ↦ (xSubRV (relayNodes d) ω, yhatSubRV (relayNodes d \ S) ω, yDestRV hd ω)) <
      condMutualInfoRVBits (cfJointPMF hd pX1 pX pYhat W)
        (xSubRV S) (fun ω ↦ (yhatSubRV (relayNodes d \ S) ω, yDestRV hd ω))
        (xSubRV (relayNodes d \ S))) := by
  refine ⟨fun ⟨Rhat, hmem, hlt⟩ S hS_sub ⟨a, haS⟩ ↦ ?_,
    exists_mem_compositeRateRegion_of_cutSet hd pX1 pX pYhat W⟩
  set P := cfJointPMF hd pX1 pX pYhat W
  have hbound : rateSum Rhat S < compositeRateBound hd P S :=
    mem_compositeRateRegion_iff.mp hmem S hS_sub ⟨a, haS⟩
  have hsum_lt :
      (∑ i : relayNodes d, if i.1 ∈ S then relayCondMI P i else 0) < rateSum Rhat S := by
    rw [rateSum_def]
    refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨⟨a, hS_sub haS⟩, Finset.mem_univ _, ?_⟩
    · split_ifs
      · exact (hlt i).le
      · exact le_rfl
    · simp [haS, hlt ⟨a, hS_sub haS⟩]
  have hid := compositeRateBound_sub_sum_relayCondMI hd pX1 pX pYhat W hS_sub
  linarith

end FactoredIdentities

end Papers.arxiv_2209_10017
