module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Wan, Xin Yao, Hua Sun, Mingyue Ji,
   Giuseppe Caire, "On the Information Theoretic Secure Aggregation With Uncoded Groupwise
   Keys", arXiv:2204.11364, https://arxiv.org/abs/2204.11364, DOI:
   https://doi.org/10.1109/tit.2024.3422087. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_11364.Entropy

/-!
# Independence, One-Time-Pad Invariance, and Generalized Conditional Submodularity

Base-`q` entropy and mutual information identities under independence, finite-family
subadditivity and tensorization, one-time-pad joint uniformity, and the generalized conditional
submodularity inequality used in the secure aggregation converse and achievability proofs
(`arXiv:2204.11364`).

## Main declarations

- Independence and product bounds: `entQ_prod_eq_add_of_indepFun`,
  `condEntQ_prod_right_eq_of_indepFun`, `condMutQ_prod_right_eq_of_indepFun`,
  `condMutQ_eq_mutQ_of_indepFun`, `entQ_pi_le_sum`, `entQ_pi_eq_sum_iff_iIndepFun`,
  `entQ_pi_eq_sum_of_iIndepFun`, `mutQ_pi_eq_sum_of_iIndepFun`.
- One-time-pad invariance: `map_prod_add_eq_prod_uniform`,
  `indepFun_add_of_indepFun_uniform`.
- Generalized conditional submodularity: `condEntQ_submodular_sub_condMutQ`,
  `condMutQ_le_condMutQ_prod_left`, `condMutQ_le_entQ_sub_condEntQ`.

## Source correspondence

- `secure_aggregation_with_groupwise_keys_v7.tex`:
  - Appendix A, Eq. `\eqref{eq:derive conditional sub}`,
    `\eqref{eq:Wk's independent}`: `condEntQ_prod_right_eq_of_indepFun`,
    `condMutQ_prod_right_eq_of_indepFun`, `condMutQ_le_condMutQ_prod_left`,
    `condMutQ_le_entQ_sub_condEntQ`.
  - Appendix B, Eq. `\eqref{eq:from submodularity}`:
    `condEntQ_submodular_sub_condMutQ`.
  - Appendix C: `mutQ_pi_eq_sum_of_iIndepFun`,
    `map_prod_add_eq_prod_uniform`, `indepFun_add_of_indepFun_uniform`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory

namespace Papers.arxiv_2204_11364

private noncomputable def prodLeftCommEquiv' (α β γ : Type*)
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] :
    (α × β) × γ ≃ᵐ β × (α × γ) :=
  { toFun := fun p ↦ (p.1.2, (p.1.1, p.2))
    invFun := fun p ↦ ((p.2.1, p.1), p.2.2)
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl
    measurable_toFun := (measurable_snd.comp measurable_fst).prodMk
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
    measurable_invFun := ((measurable_fst.comp measurable_snd).prodMk measurable_fst).prodMk
      (measurable_snd.comp measurable_snd) }

section ConditionalIndependence

variable (F : Type*) [Fintype F]
variable {Ω X Y Z T : Type*} [MeasurableSpace Ω]
  [Fintype X] [Fintype Y] [Fintype Z] [Fintype T]
  [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] [MeasurableSpace T]
  [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
  [MeasurableSingletonClass Z] [MeasurableSingletonClass T]

/-- If $U \perp_P V$, then $H_q(U, V) = H_q(U) + H_q(V)$. -/
theorem entQ_prod_eq_add_of_indepFun [Field F] {U : Ω → X} {V : Ω → Y} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hind : U ⟂ᵢ[P] V) :
    entQ F (fun ω ↦ (U ω, V ω)) P = entQ F U P + entQ F V P := by
  rw [entQ_prod_eq_left F hU hV, (condEntQ_eq_entQ_iff F hV hU).mpr hind.symm]

/-- Dropping an independent random variable `T` from the conditioning side:
if $(U, V) \perp_P T$, then $H_q(U \mid V, T) = H_q(U \mid V)$. -/
theorem condEntQ_prod_right_eq_of_indepFun [Field F] {U : Ω → X} {V : Ω → Y} {T : Ω → T}
    {P : Measure Ω} [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hT : AEMeasurable T P) (hind : (fun ω ↦ (U ω, V ω)) ⟂ᵢ[P] T) :
    condEntQ F U (fun ω ↦ (V ω, T ω)) P = condEntQ F U V P := by
  have hindVT : V ⟂ᵢ[P] T := hind.comp measurable_snd measurable_id
  have hUVT : entQ F (fun ω ↦ (U ω, (V ω, T ω))) P =
      entQ F (fun ω ↦ ((U ω, V ω), T ω)) P := by
    have hcomp : (fun ω ↦ (U ω, (V ω, T ω))) =
        MeasurableEquiv.prodAssoc ∘ fun ω ↦ ((U ω, V ω), T ω) := rfl
    rw [hcomp, entQ_comp_equiv F MeasurableEquiv.prodAssoc ((hU.prodMk hV).prodMk hT)]
  have h1 := entQ_prod_eq_right F hU (hV.prodMk hT)
  have h2 := entQ_prod_eq_right F hU hV
  have h3 := entQ_prod_eq_add_of_indepFun F (hU.prodMk hV) hT hind
  have h4 := entQ_prod_eq_add_of_indepFun F hV hT hindVT
  linarith

/-- Dropping an independent random variable `T` from the conditioning side of conditional mutual
information: if $((U, V), W) \perp_P T$, then $I_q(U; V \mid W, T) = I_q(U; V \mid W)$. -/
theorem condMutQ_prod_right_eq_of_indepFun [Field F] {U : Ω → X} {V : Ω → Y} {W : Ω → Z}
    {T : Ω → T} {P : Measure Ω} [IsProbabilityMeasure P] (hU : AEMeasurable U P)
    (hV : AEMeasurable V P) (hW : AEMeasurable W P) (hT : AEMeasurable T P)
    (hind : (fun ω ↦ ((U ω, V ω), W ω)) ⟂ᵢ[P] T) :
    condMutQ F U V (fun ω ↦ (W ω, T ω)) P = condMutQ F U V W P := by
  have hindUW : (fun ω ↦ (U ω, W ω)) ⟂ᵢ[P] T :=
    hind.comp (measurable_fst.comp measurable_fst |>.prodMk measurable_snd) measurable_id
  have hindUVW : (fun ω ↦ (U ω, (V ω, W ω))) ⟂ᵢ[P] T :=
    hind.comp (Measurable.prodMk (measurable_fst.comp measurable_fst)
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)) measurable_id
  have h1 := condEntQ_prod_right_eq_of_indepFun F hU hW hT hindUW
  have h2 := condEntQ_prod_right_eq_of_indepFun F hU (hV.prodMk hW) hT hindUVW
  have hswap : condEntQ F U (fun ω ↦ (V ω, (W ω, T ω))) P =
      condEntQ F U (fun ω ↦ ((V ω, W ω), T ω)) P := by
    have hcomp : (fun ω ↦ (V ω, (W ω, T ω))) =
        MeasurableEquiv.prodAssoc ∘ fun ω ↦ ((V ω, W ω), T ω) := rfl
    rw [hcomp, condEntQ_comp_equiv_right F MeasurableEquiv.prodAssoc hU ((hV.prodMk hW).prodMk hT)]
  rw [condMutQ_eq_cond_sub F hU hV (hW.prodMk hT), hswap, h1, h2, ← condMutQ_eq_cond_sub F hU hV hW]

/-- Dropping an independent conditioning variable from `condMutQ`:
if `(U, V) ⟂ᵢ[P] W`, then `I_q(U; V | W) = I_q(U; V)`. -/
theorem condMutQ_eq_mutQ_of_indepFun [Field F] {U : Ω → X} {V : Ω → Y} {W : Ω → Z}
    {P : Measure Ω} [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (hW : AEMeasurable W P) (hind : (fun ω ↦ (U ω, V ω)) ⟂ᵢ[P] W) :
    condMutQ F U V W P = mutQ F U V P := by
  have hindUW : U ⟂ᵢ[P] W := hind.comp measurable_fst measurable_id
  rw [condMutQ_eq_cond_sub F hU hV hW, (condEntQ_eq_entQ_iff F hU hW).mpr hindUW,
    condEntQ_prod_right_eq_of_indepFun F hU hV hW hind, mutQ_eq_sub_condEntQ F hU hV]

/-- Subadditivity of base-`q` entropy over any finite family of random variables:
`H_q((U_i)_i) ≤ ∑ i, H_q(U_i)`. -/
theorem entQ_pi_le_sum [Field F] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSingletonClass (α i)] {U : ∀ i : ι, Ω → α i} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : ∀ i, AEMeasurable (U i) P) :
    entQ F (fun ω i ↦ U i ω) P ≤ ∑ i : ι, entQ F (U i) P := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let φ : (Π k : Fin (Fintype.card ι), α (e k)) ≃ᵐ Π i : ι, α i :=
    MeasurableEquiv.piCongrLeft α e
  have hcomp : (fun ω i ↦ U i ω) = φ ∘ fun ω k ↦ U (e k) ω := by
    funext ω i
    have h := MeasurableEquiv.piCongrLeft_apply_apply (β := α) e (fun k ↦ U (e k) ω) (e.symm i)
    rw [e.apply_symm_apply] at h
    exact h.symm
  rw [hcomp, entQ_comp_equiv F φ (AEMeasurable.of_eval fun k ↦ hU (e k)),
    ← e.sum_comp fun i ↦ entQ F (U i) P, entQ_def,
    shannonEntropyRVReal_pi_fin fun k ↦ hU (e k), Finset.sum_div]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [entQ_def]
  exact div_le_div_of_nonneg_right
    (condEntropyRVReal_le_shannonEntropyRVReal (hU (e k))
      (AEMeasurable.of_eval fun _ ↦ hU _))
    (log_card_field_pos F).le

private lemma entQ_pi_fin_eq_sum_iff_iIndepFun [Field F] {P : Measure Ω}
    [IsProbabilityMeasure P] :
    ∀ {n : ℕ} {α : Fin n → Type*} [∀ k, Fintype (α k)] [∀ k, MeasurableSpace (α k)]
      [∀ k, MeasurableSingletonClass (α k)] {U : ∀ k : Fin n, Ω → α k},
      (∀ k, AEMeasurable (U k) P) →
      (entQ F (fun ω k ↦ U k ω) P = ∑ k : Fin n, entQ F (U k) P ↔ iIndepFun U P)
  | 0, α, _, _, _, U, _ => by
    constructor
    · intro _
      rw [iIndepFun_iff _ _ _]
      intro s _ _
      rw [Finset.eq_empty_of_forall_notMem (s := s) fun i _ ↦ Fin.elim0 i]
      simp
    · intro _
      rw [Finset.univ_eq_empty, Finset.sum_empty, entQ_def, shannonEntropyRVReal_def]
      have hmap : (P.map fun ω (k : Fin 0) ↦ U k ω) = Measure.dirac (fun k ↦ Fin.elim0 k) := by
        ext s _
        rcases Set.eq_empty_or_nonempty s with rfl | ⟨x, hx⟩
        · simp
        · have huniv : s = Set.univ := Set.eq_univ_iff_forall.mpr fun y ↦ by
            simpa [Subsingleton.elim y x] using hx
          rw [huniv, measure_univ, measure_univ]
      rw [hmap, shannonEntropyReal_dirac, zero_div]
  | n + 1, α, _, _, _, U, hU => by
    let e : (∀ k : Fin (n + 1), α k) ≃ᵐ α 0 × (∀ j : Fin n, α j.succ) :=
      MeasurableEquiv.piFinSuccAbove α 0
    let U₀ : Ω → α 0 := U 0
    let U_tail : Ω → (∀ j : Fin n, α j.succ) := fun ω j ↦ U j.succ ω
    have hU_tail : AEMeasurable U_tail P := AEMeasurable.of_eval fun j ↦ hU j.succ
    have hcomp : (fun ω ↦ (U₀ ω, U_tail ω)) = e ∘ fun ω k ↦ U k ω := rfl
    have heq : entQ F (fun ω k ↦ U k ω) P = entQ F (fun ω ↦ (U₀ ω, U_tail ω)) P := by
      rw [hcomp, entQ_comp_equiv F e (AEMeasurable.of_eval hU)]
    rw [heq, Fin.sum_univ_succ]
    have hih := entQ_pi_fin_eq_sum_iff_iIndepFun (U := fun j : Fin n ↦ U j.succ) fun j ↦ hU j.succ
    constructor
    · intro hsum
      have hchain : entQ F (fun ω ↦ (U₀ ω, U_tail ω)) P =
          entQ F U₀ P + condEntQ F U_tail U₀ P :=
        entQ_prod_eq_left F (hU 0) hU_tail
      have hle_tail : entQ F U_tail P ≤ ∑ j : Fin n, entQ F (U j.succ) P :=
        entQ_pi_le_sum F fun j ↦ hU j.succ
      have hcond_le := condEntQ_le_entQ F hU_tail (hU 0)
      have hcond_eq : condEntQ F U_tail U₀ P = entQ F U_tail P := by linarith
      have htail_eq : entQ F U_tail P = ∑ j : Fin n, entQ F (U j.succ) P := by linarith
      have hind_pair : U_tail ⟂ᵢ[P] U₀ := (condEntQ_eq_entQ_iff F hU_tail (hU 0)).mp hcond_eq
      have hind_tail : iIndepFun (fun j : Fin n ↦ U j.succ) P := hih.mp htail_eq
      rw [iIndepFun_iff _ _ _]
      intro s f hf
      by_cases h0 : (0 : Fin (n + 1)) ∈ s
      · let s' : Finset (Fin n) := s.preimage Fin.succ (Fin.succ_injective n).injOn
        have hs' : ∀ j : Fin n, j ∈ s' ↔ j.succ ∈ s := fun j ↦ Finset.mem_preimage
        have hrec : (⋂ i ∈ s, f i) = f 0 ∩ ⋂ j ∈ s', f j.succ := by
          ext ω
          simp only [Set.mem_inter_iff, Set.mem_iInter, hs']
          exact ⟨fun h ↦ ⟨h 0 h0, fun j hj ↦ h j.succ hj⟩, fun h i hi ↦ by
            rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
            · exact h.1
            · exact h.2 j hi⟩
        have h0_set : MeasurableSet[MeasurableSpace.comap U₀ inferInstance] (f 0) := hf 0 h0
        have htail_set : MeasurableSet[MeasurableSpace.comap U_tail inferInstance]
            (⋂ j ∈ s', f j.succ) := by
          refine MeasurableSet.biInter s'.countable_toSet fun j hj ↦ ?_
          obtain ⟨t, ht, hft⟩ := hf j.succ ((hs' j).mp hj)
          refine ⟨(Function.eval j) ⁻¹' t, ht.preimage (measurable_pi_apply j), ?_⟩
          exact hft
        have hmul_pair := hind_pair.symm.meas_inter h0_set htail_set
        have hmul_tail := (iIndepFun_iff _ _ _).mp hind_tail s'
          (f' := fun j ↦ f j.succ) fun j hj ↦ hf j.succ ((hs' j).mp hj)
        rw [hrec, hmul_pair, hmul_tail]
        rw [← Finset.insert_erase h0, Finset.prod_insert (Finset.notMem_erase _ _)]
        congr 1
        refine Finset.prod_bij (fun j _ ↦ j.succ) ?_ ?_ ?_ ?_
        · intro j hj
          exact Finset.mem_erase.mpr ⟨Fin.succ_ne_zero j, (hs' j).mp hj⟩
        · intro a _ b _ hab
          exact Fin.succ_injective n hab
        · intro i hi
          rw [Finset.mem_erase] at hi
          exact ⟨i.pred hi.1, (hs' _).mpr (by simpa using hi.2), by simp⟩
        · intro j _
          rfl
      · let s' : Finset (Fin n) := s.preimage Fin.succ (Fin.succ_injective n).injOn
        have hs' : ∀ j : Fin n, j ∈ s' ↔ j.succ ∈ s := fun j ↦ Finset.mem_preimage
        have hrec : (⋂ i ∈ s, f i) = ⋂ j ∈ s', f j.succ := by
          ext ω
          simp only [Set.mem_iInter, hs']
          exact ⟨fun h j hj ↦ h j.succ hj, fun h i hi ↦ by
            rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
            · exact (h0 hi).elim
            · exact h j hi⟩
        have hmul_tail := (iIndepFun_iff _ _ _).mp hind_tail s'
          (f' := fun j ↦ f j.succ) fun j hj ↦ hf j.succ ((hs' j).mp hj)
        rw [hrec, hmul_tail]
        refine Finset.prod_bij (fun j _ ↦ j.succ) ?_ ?_ ?_ ?_
        · intro j hj
          exact (hs' j).mp hj
        · intro a _ b _ hab
          exact Fin.succ_injective n hab
        · intro i hi
          exact ⟨i.pred fun h0' ↦ h0 (h0' ▸ hi), (hs' _).mpr (by simpa using hi), by simp⟩
        · intro j _
          rfl
    · intro hind
      have hind_pair : U₀ ⟂ᵢ[P] U_tail := by
        have hsets : ({(0 : Fin (n + 1))} : Finset (Fin (n + 1))) ∩
            Finset.univ.erase 0 = ∅ := by simp
        have hblock := hind.indepFun_finset₀ {0} (Finset.univ.erase 0)
          (Finset.disjoint_iff_inter_eq_empty.mpr hsets) hU
        let p0 : (Π i : ({(0 : Fin (n + 1))} : Finset (Fin (n + 1))), α i) → α 0 :=
          fun z ↦ z ⟨0, Finset.mem_singleton_self 0⟩
        let pT : (Π i : Finset.univ.erase (0 : Fin (n + 1)), α i) →
            Π j : Fin n, α j.succ :=
          fun z j ↦ z ⟨j.succ, Finset.mem_erase.mpr ⟨Fin.succ_ne_zero j, Finset.mem_univ _⟩⟩
        exact hblock.comp (Measurable.of_discrete (f := p0)) (Measurable.of_discrete (f := pT))
      have hind_tail : iIndepFun (fun j : Fin n ↦ U j.succ) P :=
        hind.precomp (Fin.succ_injective n)
      rw [entQ_prod_eq_add_of_indepFun F (hU 0) hU_tail hind_pair, hih.mpr hind_tail]

/-- Joint base-`q` entropy of a finite family of random variables equals the sum of their
marginal entropies if and only if they are mutually independent. -/
theorem entQ_pi_eq_sum_iff_iIndepFun [Field F] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSingletonClass (α i)] {U : ∀ i : ι, Ω → α i} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : ∀ i, AEMeasurable (U i) P) :
    entQ F (fun ω i ↦ U i ω) P = ∑ i : ι, entQ F (U i) P ↔ iIndepFun U P := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let φ : (Π k : Fin (Fintype.card ι), α (e k)) ≃ᵐ Π i : ι, α i :=
    MeasurableEquiv.piCongrLeft α e
  have hcomp : (fun ω i ↦ U i ω) = φ ∘ fun ω k ↦ U (e k) ω := by
    funext ω i
    have h := MeasurableEquiv.piCongrLeft_apply_apply (β := α) e (fun k ↦ U (e k) ω) (e.symm i)
    rw [e.apply_symm_apply] at h
    exact h.symm
  rw [hcomp, entQ_comp_equiv F φ (AEMeasurable.of_eval fun k ↦ hU (e k)),
    ← e.sum_comp fun i ↦ entQ F (U i) P, entQ_pi_fin_eq_sum_iff_iIndepFun F fun k ↦ hU (e k)]
  exact iIndepFun_precomp_of_bijective e.bijective

/-- Joint base-`q` entropy of a finite family of mutually independent random variables equals the
sum of their marginal entropies. -/
theorem entQ_pi_eq_sum_of_iIndepFun [Field F] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)]
    [∀ i, MeasurableSingletonClass (α i)] {U : ∀ i : ι, Ω → α i} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : ∀ i, AEMeasurable (U i) P) (hind : iIndepFun U P) :
    entQ F (fun ω i ↦ U i ω) P = ∑ i : ι, entQ F (U i) P :=
  (entQ_pi_eq_sum_iff_iIndepFun F hU).mpr hind

/-- Mutual information between two finite families of jointly mutually independent pairs
$(U_i, V_i)$ tensorizes additively:
$I_q((U_i)_i; (V_i)_i) = \sum_i I_q(U_i; V_i)$. -/
theorem mutQ_pi_eq_sum_of_iIndepFun [Field F] {ι : Type*} [Fintype ι]
    {α β : ι → Type*} [∀ i, Finite (α i)] [∀ i, Finite (β i)]
    [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSpace (β i)]
    [∀ i, MeasurableSingletonClass (α i)] [∀ i, MeasurableSingletonClass (β i)]
    {U : ∀ i : ι, Ω → α i} {V : ∀ i : ι, Ω → β i} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : ∀ i, AEMeasurable (U i) P) (hV : ∀ i, AEMeasurable (V i) P)
    (hind : iIndepFun (fun i ω ↦ (U i ω, V i ω)) P) :
    mutQ F (fun ω i ↦ U i ω) (fun ω i ↦ V i ω) P = ∑ i : ι, mutQ F (U i) (V i) P := by
  classical
  let _ : ∀ i, Fintype (α i) := fun i ↦ Fintype.ofFinite (α i)
  let _ : ∀ i, Fintype (β i) := fun i ↦ Fintype.ofFinite (β i)
  have hindU : iIndepFun U P := hind.comp (fun _ p ↦ p.1) fun _ ↦ measurable_fst
  have hindV : iIndepFun V P := hind.comp (fun _ p ↦ p.2) fun _ ↦ measurable_snd
  let e : (Π i : ι, α i × β i) ≃ᵐ (Π i : ι, α i) × (Π i : ι, β i) :=
    { toFun := fun p ↦ (fun i ↦ (p i).1, fun i ↦ (p i).2)
      invFun := fun q i ↦ (q.1 i, q.2 i)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      measurable_toFun :=
        (Measurable.of_eval fun i ↦ measurable_fst.comp (measurable_pi_apply i)).prodMk
          (Measurable.of_eval fun i ↦ measurable_snd.comp (measurable_pi_apply i))
      measurable_invFun := Measurable.of_eval fun i ↦
        ((measurable_pi_apply i).comp measurable_fst).prodMk
          ((measurable_pi_apply i).comp measurable_snd) }
  have hcomp : (fun ω ↦ (fun i ↦ U i ω, fun i ↦ V i ω)) = e ∘ fun ω i ↦ (U i ω, V i ω) := rfl
  have hjoint : entQ F (fun ω ↦ (fun i ↦ U i ω, fun i ↦ V i ω)) P =
      ∑ i : ι, entQ F (fun ω ↦ (U i ω, V i ω)) P := by
    rw [hcomp, entQ_comp_equiv F e (AEMeasurable.of_eval fun i ↦ (hU i).prodMk (hV i))]
    exact entQ_pi_eq_sum_of_iIndepFun F (fun i ↦ (hU i).prodMk (hV i)) hind
  rw [mutQ_eq_add_sub_joint F (AEMeasurable.of_eval hU) (AEMeasurable.of_eval hV),
    entQ_pi_eq_sum_of_iIndepFun F hU hindU, entQ_pi_eq_sum_of_iIndepFun F hV hindV, hjoint,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact (mutQ_eq_add_sub_joint F (hU i) (hV i)).symm

/-- **One-time-pad joint distribution invariance.** If `U` is independent of a uniformly
distributed group element `Z : Ω → G` and `f : α → G` is measurable, then `(U, f ∘ U + Z)` has
law `(P.map U).prod (PMF.uniformFintype G).toMeasure`. -/
theorem map_prod_add_eq_prod_uniform {α G : Type*} [MeasurableSpace α] [AddGroup G] [Fintype G]
    [MeasurableSpace G] [MeasurableSingletonClass G] {U : Ω → α} {Z : Ω → G} {P : Measure Ω}
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hZ : AEMeasurable Z P)
    (hind : U ⟂ᵢ[P] Z) (hunif : P.map Z = (PMF.uniformFintype G).toMeasure)
    {f : α → G} (hf : Measurable f) :
    P.map (fun ω ↦ (U ω, f (U ω) + Z ω)) =
      (P.map U).prod (PMF.uniformFintype G).toMeasure := by
  let ν : Measure G := (PMF.uniformFintype G).toMeasure
  let φ : α × G → α × G := fun p ↦ (p.1, f p.1 + p.2)
  have hφ : Measurable φ := by
    refine measurable_fst.prodMk ?_
    intro t ht
    have hpre : (fun p : α × G ↦ f p.1 + p.2) ⁻¹' t =
        ⋃ g : G, (f ⁻¹' {a : G | a + g ∈ t}) ×ˢ {g} := by
      ext ⟨x, z⟩
      simp [Set.mem_iUnion, Set.mem_prod]
    rw [hpre]
    exact MeasurableSet.iUnion fun g ↦
      (hf (Set.Finite.measurableSet (Set.toFinite _))).prod (measurableSet_singleton g)
  have hpair : P.map (fun ω ↦ (U ω, Z ω)) = (P.map U).prod ν := by
    rw [hind.map_prod_eq_prod_map_map hU hZ, hunif]
  have hcomp : P.map (fun ω ↦ (U ω, f (U ω) + Z ω)) = (P.map (fun ω ↦ (U ω, Z ω))).map φ := by
    rw [AEMeasurable.map_map_of_aemeasurable hφ.aemeasurable (hU.prodMk hZ)]
    rfl
  rw [hcomp, hpair]
  have h_addLeft : ∀ (b : G) (t : Set G), ν (Equiv.addLeft b ⁻¹' t) = ν t := by
    intro b t
    have hpre : MeasurableSet (Equiv.addLeft b ⁻¹' t) := Set.Finite.measurableSet (Set.toFinite _)
    have ht : MeasurableSet t := Set.Finite.measurableSet (Set.toFinite _)
    rw [PMF.toMeasure_apply (PMF.uniformFintype G) hpre,
      PMF.toMeasure_apply (PMF.uniformFintype G) ht]
    refine (tsum_congr fun g ↦ ?_).trans
      ((Equiv.addLeft b).tsum_eq (t.indicator (⇑(PMF.uniformFintype G))))
    by_cases hg : b + g ∈ t <;> simp [hg]
  have : IsProbabilityMeasure (P.map U) :=
    (Measure.isProbabilityMeasure_map_iff hU).mpr inferInstance
  have : IsProbabilityMeasure ν := PMF.toMeasure.isProbabilityMeasure _
  refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
  rw [Measure.map_apply hφ (hs.prod ht), Measure.prod_apply (hφ (hs.prod ht))]
  have hconst : ∀ x : α, ν (Prod.mk x ⁻¹' (φ ⁻¹' (s ×ˢ t))) = s.indicator (fun _ ↦ ν t) x := by
    intro x
    by_cases hx : x ∈ s
    · simp only [Set.indicator_of_mem hx]
      have hset : Prod.mk x ⁻¹' (φ ⁻¹' (s ×ˢ t)) = Equiv.addLeft (f x) ⁻¹' t := by
        ext z
        simp [φ, hx]
      rw [hset, h_addLeft]
    · simp only [Set.indicator_of_notMem hx]
      have hset : Prod.mk x ⁻¹' (φ ⁻¹' (s ×ˢ t)) = ∅ := by
        ext z
        simp [φ, hx]
      rw [hset, measure_empty]
  simp_rw [hconst]
  rw [lintegral_indicator hs, lintegral_const, Measure.restrict_apply_univ, mul_comm]

/-- **One-time-pad independence and uniformity.** Under the hypotheses of
`map_prod_add_eq_prod_uniform`, `f ∘ U + Z` is independent of `U` and uniformly distributed
on `G`. -/
theorem indepFun_add_of_indepFun_uniform {α G : Type*} [MeasurableSpace α] [AddGroup G]
    [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G] {U : Ω → α} {Z : Ω → G}
    {P : Measure Ω} [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hZ : AEMeasurable Z P)
    (hind : U ⟂ᵢ[P] Z) (hunif : P.map Z = (PMF.uniformFintype G).toMeasure)
    {f : α → G} (hf : Measurable f) :
    U ⟂ᵢ[P] (fun ω ↦ f (U ω) + Z ω) ∧
      P.map (fun ω ↦ f (U ω) + Z ω) = (PMF.uniformFintype G).toMeasure := by
  have hprod := map_prod_add_eq_prod_uniform hU hZ hind hunif hf
  have hW_meas : AEMeasurable (fun ω ↦ f (U ω) + Z ω) P := by
    let φ : α × G → G := fun p ↦ f p.1 + p.2
    have hφ : Measurable φ := by
      intro t ht
      have hpre : φ ⁻¹' t = ⋃ g : G, (f ⁻¹' {a : G | a + g ∈ t}) ×ˢ {g} := by
        ext ⟨x, z⟩
        simp [φ, Set.mem_iUnion, Set.mem_prod]
      rw [hpre]
      exact MeasurableSet.iUnion fun g ↦
        (hf (Set.Finite.measurableSet (Set.toFinite _))).prod (measurableSet_singleton g)
    exact hφ.comp_aemeasurable (hU.prodMk hZ)
  have : IsProbabilityMeasure (P.map U) :=
    (Measure.isProbabilityMeasure_map_iff hU).mpr inferInstance
  have hmarg : P.map (fun ω ↦ f (U ω) + Z ω) = (PMF.uniformFintype G).toMeasure := by
    rw [← Measure.snd_map_prodMk₀ hU hW_meas, hprod, Measure.snd_prod]
  refine ⟨(indepFun_iff_map_prod_eq_prod_map_map hU hW_meas).mpr ?_, hmarg⟩
  rw [hprod, hmarg]

/-- **Generalized conditional submodularity** (Appendix B, Proposition 3 of Wan et al.):
$$H_q(W \mid A, K) + H_q(W \mid B, K) \ge H_q(W \mid A, B, K) + H_q(W \mid K) -
I_q(A; B \mid K).$$ -/
theorem condEntQ_submodular_sub_condMutQ [Field F] {A : Ω → X} {B : Ω → Y} {W : Ω → Z}
    {K : Ω → T} {P : Measure Ω} [IsProbabilityMeasure P] (hA : AEMeasurable A P)
    (hB : AEMeasurable B P) (hW : AEMeasurable W P) (hK : AEMeasurable K P) :
    condEntQ F W (fun ω ↦ ((A ω, B ω), K ω)) P + condEntQ F W K P - condMutQ F A B K P ≤
      condEntQ F W (fun ω ↦ (A ω, K ω)) P + condEntQ F W (fun ω ↦ (B ω, K ω)) P := by
  have h1 := condMutQ_chain_left F hA hW hB hK
  have h2 := condMutQ_chain_left F hW hA hB hK
  have hswap_lhs : condMutQ F (fun ω ↦ (A ω, W ω)) B K P =
      condMutQ F (fun ω ↦ (W ω, A ω)) B K P := by
    rw [condMutQ_comm F (hA.prodMk hW) hB hK, condMutQ_comm F (hW.prodMk hA) hB hK,
      condMutQ_eq_cond_sub F hB (hA.prodMk hW) hK, condMutQ_eq_cond_sub F hB (hW.prodMk hA) hK]
    have hcomp : (fun ω ↦ ((A ω, W ω), K ω)) =
        (MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl T)) ∘
          fun ω ↦ ((W ω, A ω), K ω) := rfl
    rw [hcomp, condEntQ_comp_equiv_right F
      (MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl T)) hB ((hW.prodMk hA).prodMk hK)]
  have hW_AK : condMutQ F W B (fun ω ↦ (A ω, K ω)) P =
      condEntQ F W (fun ω ↦ (A ω, K ω)) P - condEntQ F W (fun ω ↦ ((A ω, B ω), K ω)) P := by
    rw [condMutQ_eq_cond_sub F hW hB (hA.prodMk hK)]
    have hcomp : (fun ω ↦ (B ω, (A ω, K ω))) =
        prodLeftCommEquiv' X Y T ∘ fun ω ↦ ((A ω, B ω), K ω) := rfl
    rw [hcomp, condEntQ_comp_equiv_right F (prodLeftCommEquiv' X Y T) hW ((hA.prodMk hB).prodMk hK)]
  have hW_K := condMutQ_eq_cond_sub F hW hB hK
  have hnonneg := condMutQ_nonneg F hA hB (hW.prodMk hK)
  linarith

/-- Adding conditioning variables to the first argument bounds conditional mutual information:
$I_q(A; B \mid K, X) \le I_q((A, K); B \mid X)$. -/
theorem condMutQ_le_condMutQ_prod_left [Field F] {A : Ω → X} {B : Ω → Y} {K : Ω → Z}
    {X' : Ω → T} {P : Measure Ω} [IsProbabilityMeasure P] (hA : AEMeasurable A P)
    (hB : AEMeasurable B P) (hK : AEMeasurable K P) (hX : AEMeasurable X' P) :
    condMutQ F A B (fun ω ↦ (X' ω, K ω)) P ≤ condMutQ F (fun ω ↦ (A ω, K ω)) B X' P := by
  have hchain := condMutQ_chain_left F hK hA hB hX
  have hnonneg := condMutQ_nonneg F hK hB hX
  have hcomp_AK : (fun ω ↦ ((K ω, A ω), X' ω)) =
      (MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl T)) ∘
        fun ω ↦ ((A ω, K ω), X' ω) := rfl
  have hsw1 : condMutQ F (fun ω ↦ (K ω, A ω)) B X' P =
      condMutQ F (fun ω ↦ (A ω, K ω)) B X' P := by
    rw [condMutQ_comm F (hK.prodMk hA) hB hX, condMutQ_comm F (hA.prodMk hK) hB hX,
      condMutQ_eq_cond_sub F hB (hK.prodMk hA) hX, condMutQ_eq_cond_sub F hB (hA.prodMk hK) hX,
      hcomp_AK, condEntQ_comp_equiv_right F
        (MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl T)) hB
        ((hA.prodMk hK).prodMk hX)]
  have hsw2 : condMutQ F A B (fun ω ↦ (X' ω, K ω)) P =
      condMutQ F A B (fun ω ↦ (K ω, X' ω)) P := by
    have hcomp_KX : (fun ω ↦ (X' ω, K ω)) =
        MeasurableEquiv.prodComm ∘ fun ω ↦ (K ω, X' ω) := rfl
    have hcomp_BKX : (fun ω ↦ (B ω, (X' ω, K ω))) =
        ((MeasurableEquiv.refl Y).prodCongr MeasurableEquiv.prodComm) ∘
          fun ω ↦ (B ω, (K ω, X' ω)) := rfl
    rw [condMutQ_eq_cond_sub F hA hB (hX.prodMk hK), condMutQ_eq_cond_sub F hA hB (hK.prodMk hX),
      hcomp_KX, condEntQ_comp_equiv_right F MeasurableEquiv.prodComm hA (hK.prodMk hX),
      hcomp_BKX, condEntQ_comp_equiv_right F
        ((MeasurableEquiv.refl Y).prodCongr MeasurableEquiv.prodComm) hA
        (hB.prodMk (hK.prodMk hX))]
  linarith

/-- For independent `A` and `B`, conditioning on `X` yields
$I_q(A; B \mid X) \le H_q(X) - H_q(X \mid A, B)$. -/
theorem condMutQ_le_entQ_sub_condEntQ [Field F] {A : Ω → X} {B : Ω → Y} {X' : Ω → Z}
    {P : Measure Ω} [IsProbabilityMeasure P] (hA : AEMeasurable A P) (hB : AEMeasurable B P)
    (hX : AEMeasurable X' P) (hind : A ⟂ᵢ[P] B) :
    condMutQ F A B X' P ≤ entQ F X' P - condEntQ F X' (fun ω ↦ (A ω, B ω)) P := by
  have h1 := condMutQ_eq_add_sub F A B X' P
  have h2 := condEntQ_le_entQ F hA hX
  have h3 := condEntQ_le_entQ F hB hX
  have h4 := entQ_prod_eq_add_of_indepFun F hA hB hind
  have h5 := entQ_prod_eq_left F (hA.prodMk hB) hX
  have h6 := entQ_prod_eq_right F (hA.prodMk hB) hX
  linarith

end ConditionalIndependence

end Papers.arxiv_2204_11364
