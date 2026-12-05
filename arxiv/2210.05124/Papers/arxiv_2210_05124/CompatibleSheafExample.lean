module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Abigail Hickok, "Persistence Diagram Bundles: A
Multidimensional Generalization of Vineyards", arXiv:2210.05124 (v2),
https://arxiv.org/abs/2210.05124. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/


public import Papers.arxiv_2210_05124.MonodromyStratification

/-!
# Running Monodromy Compatible Cellular Sheaf Example and Unreduced-Chain Counterexample

Formalization of the running monodromy compatible cellular sheaf example (`\label{ex:sheaf}`,
`theory.tex:781-817`) and the unreduced-chain counterexample to Lemma 6.3
(`\label{lem:f_edge}`, `theory.tex:828-837`) of Hickok (`arXiv:2210.05124v2`), proved under standard
Lean axioms:

1. **Non-unique compatible sheaves and empty global sections**: `monodromyChains1`,
`monodromyChains2`, `monodromySheaf1`,
   `monodromySheaf2`, exact restriction formulas matching `theory.tex:792-815`, distinctness on
   `e_{(0, Q_1)}`, and `IsEmpty` of global sections around the 4-quadrant cycle.
2. **Refinement 3 counterexample**: `badChain` and `badSheaf` satisfying all
   non-reducedness clauses of Definition 6.1 while failing Lemma 6.3 on `e_{(A_{12}, Q_2)}` at
   `(0, 1) ∈ A_{12}` and `(a, c)`.

## Main declarations
- `Papers.arxiv_2210_05124.monodromyChains1`, `Papers.arxiv_2210_05124.monodromyChains2`,
  `Papers.arxiv_2210_05124.monodromySheaf1`, `Papers.arxiv_2210_05124.monodromySheaf2`,
  `Papers.arxiv_2210_05124.isCompatibleCellularSheaf_monodromySheaf1`,
  `Papers.arxiv_2210_05124.isCompatibleCellularSheaf_monodromySheaf2`,
  `Papers.arxiv_2210_05124.monodromySheaf_differ_on_edgeO_Q1`,
  `Papers.arxiv_2210_05124.isEmpty_globalSection_monodromySheaf1`,
  `Papers.arxiv_2210_05124.isEmpty_globalSection_monodromySheaf2`.
- `Papers.arxiv_2210_05124.badChain`, `Papers.arxiv_2210_05124.badSheaf`,
  `Papers.arxiv_2210_05124.not_isReducedTranspositionChain_badChain`,
  `Papers.arxiv_2210_05124.badSheaf_satisfies_unreduced_clauses`,
  `Papers.arxiv_2210_05124.badSheaf_counterexample_lemma_f_edge`,
  `Papers.arxiv_2210_05124.not_isCompatibleCellularSheaf_badSheaf`.

## Source correspondence
- Source file: `theory.tex` (`arXiv:2210.05124v2`, lines 781–868).
- `\label{ex:sheaf}`, `\label{rmk:nonunique}`: `monodromySheaf1`, `monodromySheaf2`,
  `isEmpty_globalSection_monodromySheaf1`, `isEmpty_globalSection_monodromySheaf2`.

## Formalization notes
- Domain/codomain display inversion in `theory.tex:794-796`: the displayed morphism
  `F_{v_{A_{23}} \leq e_{(A_{23}, Q_2)}}, F_{v_0 \leq e_{(0, Q_2)}}` lists
  `{(a, c), (b, d)} → {(a, d), (b, c)}` (`(a, c) ↦ (b, c)`, `(b, d) ↦ (a, d)`), whereas
  the domain stalks `S_{A_{23}}` and `S_0` are `{(a, d), (b, c)}` and the codomain stalk
  `S_{Q_2}` is `{(a, c), (b, d)}`, so the actual sheaf restriction map sends `(a, d) ↦ (b, d)`
  and `(b, c) ↦ (a, c)` (matching line 788, where `v_{34}` is also a typo for `v_{A_{34}}`).
- Unreduced adjacent-transposition chains in `\eqref{eq:bijection_def}` and Definition 6.1 fail
  Lemma 6.3 on `e_{(A_{12}, Q_2)}`; see `badChain`, `badSheaf`, and
  `badSheaf_counterexample_lemma_f_edge`.
-/

public section

namespace Papers.arxiv_2210_05124

open CategoryTheory Set Topology
open scoped ContDiff Manifold

/-! ### 2. Compatible Sheaves `monodromySheaf1` and `monodromySheaf2` and Empty Global Sections -/

section MonodromySheaves

private def castChain {V : Type*} {N : ℕ} {K : PreAbstractSimplicialComplex V}
    {idx₁ idx₂ idx₁' idx₂' : TauCeti.SetLike.Face K ≃ Fin N}
    (h₁ : idx₁ = idx₁') (h₂ : idx₂ = idx₂')
    (c : TranspositionChain K idx₁ idx₂) : TranspositionChain K idx₁' idx₂' :=
  h₁ ▸ h₂ ▸ c

private lemma isReduced_castChain {V : Type*} {N : ℕ} {K : PreAbstractSimplicialComplex V}
    {idx₁ idx₂ idx₁' idx₂' : TauCeti.SetLike.Face K ≃ Fin N}
    (h₁ : idx₁ = idx₁') (h₂ : idx₂ = idx₂') (c : TranspositionChain K idx₁ idx₂) :
    IsReducedTranspositionChain (idx_start := idx₁') (castChain h₁ h₂ c) ↔
      IsReducedTranspositionChain (idx_start := idx₁) c := by
  subst h₁; subst h₂; rfl

private lemma chainUpdateEquiv_castChain {V : Type*} {N : ℕ}
    {K : PreAbstractSimplicialComplex V}
    {idx₁ idx₂ idx₁' idx₂' : TauCeti.SetLike.Face K ≃ Fin N}
    (h₁ : idx₁ = idx₁') (h₂ : idx₂ = idx₂') (q : ℕ) (c : TranspositionChain K idx₁ idx₂)
    (x : {e : BirthDeathEntry K // e ∈ birthDeathTemplate (castChain h₁ h₂ c).startCompatible q}) :
    (chainUpdateEquiv q (castChain h₁ h₂ c) x).1 =
      (chainUpdateEquiv q c ⟨x.1, by subst h₁; exact x.2⟩).1 := by
  subst h₁; subst h₂; rfl

private def mkMonoEdge (α β : monodromyStratification.Stratum) (p : ℝ × ℝ)
    (hpα : p ∈ α.1) (hpβ : p ∉ β.1) (hcl : ∀ q : ℝ × ℝ, q ∈ α.1 → q ∈ closure β.1) :
    SheafGraphEdge monodromyStratification :=
  ⟨(α, β), fun h ↦ hpβ (by dsimp only at h; rw [← h]; exact hpα), fun q hq ↦ hcl q hq⟩

@[simp] private lemma mkMonoEdge_fst (α β : monodromyStratification.Stratum) (p : ℝ × ℝ)
    (hpα : p ∈ α.1) (hpβ : p ∉ β.1) (hcl : ∀ q : ℝ × ℝ, q ∈ α.1 → q ∈ closure β.1) :
    (mkMonoEdge α β p hpα hpβ hcl).1.1 = α := rfl

@[simp] private lemma mkMonoEdge_snd (α β : monodromyStratification.Stratum) (p : ℝ × ℝ)
    (hpα : p ∈ α.1) (hpβ : p ∉ β.1) (hcl : ∀ q : ℝ × ℝ, q ∈ α.1 → q ∈ closure β.1) :
    (mkMonoEdge α β p hpα hpβ hcl).1.2 = β := rfl

private def edgeFromOrigin (β : monodromyStratification.Stratum) (hnb : (0, 0) ∉ β.1)
    (hcl : (0, 0) ∈ closure β.1) : SheafGraphEdge monodromyStratification :=
  mkMonoEdge stratumOrigin β (0, 0) (by simp) hnb
    fun p hp ↦ by rw [stratumOrigin_coe, mem_monoOrigin_iff] at hp; exact hp ▸ hcl

@[simp] private lemma edgeFromOrigin_fst (β : monodromyStratification.Stratum)
    (hnb : (0, 0) ∉ β.1) (hcl : (0, 0) ∈ closure β.1) :
    (edgeFromOrigin β hnb hcl).1.1 = stratumOrigin := rfl

@[simp] private lemma edgeFromOrigin_snd (β : monodromyStratification.Stratum)
    (hnb : (0, 0) ∉ β.1) (hcl : (0, 0) ∈ closure β.1) :
    (edgeFromOrigin β hnb hcl).1.2 = β := rfl

/-- Edge `e_{(O, Q_1)}` from `stratumOrigin` to `stratumQ1`. -/
def edgeO_Q1 : SheafGraphEdge monodromyStratification :=
  edgeFromOrigin stratumQ1 (by simp) (by rw [stratumQ1_coe, closure_monoQ1]; simp)
/-- Edge `e_{(O, Q_2)}` from `stratumOrigin` to `stratumQ2`. -/
def edgeO_Q2 : SheafGraphEdge monodromyStratification :=
  edgeFromOrigin stratumQ2 (by simp) (by rw [stratumQ2_coe, closure_monoQ2]; simp)
/-- Edge `e_{(O, Q_3)}` from `stratumOrigin` to `stratumQ3`. -/
def edgeO_Q3 : SheafGraphEdge monodromyStratification :=
  edgeFromOrigin stratumQ3 (by simp) (by rw [stratumQ3_coe, closure_monoQ3]; simp)
/-- Edge `e_{(O, Q_4)}` from `stratumOrigin` to `stratumQ4`. -/
def edgeO_Q4 : SheafGraphEdge monodromyStratification :=
  edgeFromOrigin stratumQ4 (by simp) (by rw [stratumQ4_coe, closure_monoQ4]; simp)
/-- Edge `e_{(O, A_{12})}` from `stratumOrigin` to `stratumA12`. -/
def edgeO_A12 : SheafGraphEdge monodromyStratification :=
  edgeFromOrigin stratumA12 (by simp) (by rw [stratumA12_coe, closure_monoA12]; simp)
/-- Edge `e_{(O, A_{23})}` from `stratumOrigin` to `stratumA23`. -/
def edgeO_A23 : SheafGraphEdge monodromyStratification :=
  edgeFromOrigin stratumA23 (by simp) (by rw [stratumA23_coe, closure_monoA23]; simp)
/-- Edge `e_{(O, A_{34})}` from `stratumOrigin` to `stratumA34`. -/
def edgeO_A34 : SheafGraphEdge monodromyStratification :=
  edgeFromOrigin stratumA34 (by simp) (by rw [stratumA34_coe, closure_monoA34]; simp)
/-- Edge `e_{(O, A_{14})}` from `stratumOrigin` to `stratumA14`. -/
def edgeO_A14 : SheafGraphEdge monodromyStratification :=
  edgeFromOrigin stratumA14 (by simp) (by rw [stratumA14_coe, closure_monoA14]; simp)
/-- Edge `e_{(A_{12}, Q_1)}` from `stratumA12` to `stratumQ1`. -/
def edgeA12_Q1 : SheafGraphEdge monodromyStratification :=
  mkMonoEdge stratumA12 stratumQ1 (0, 1) (by simp) (by simp) fun _ hp ↦ by
    rw [stratumA12_coe, mem_monoA12_iff] at hp; rw [stratumQ1_coe, closure_monoQ1]
    exact ⟨hp.1.ge, hp.2.le⟩
/-- Edge `e_{(A_{14}, Q_1)}` from `stratumA14` to `stratumQ1`. -/
def edgeA14_Q1 : SheafGraphEdge monodromyStratification :=
  mkMonoEdge stratumA14 stratumQ1 (1, 0) (by simp) (by simp) fun _ hp ↦ by
    rw [stratumA14_coe, mem_monoA14_iff] at hp; rw [stratumQ1_coe, closure_monoQ1]
    exact ⟨hp.1.le, hp.2.ge⟩
/-- Edge `e_{(A_{12}, Q_2)}` from `stratumA12` to `stratumQ2`. -/
def edgeA12_Q2 : SheafGraphEdge monodromyStratification :=
  mkMonoEdge stratumA12 stratumQ2 (0, 1) (by simp) (by simp) fun _ hp ↦ by
    rw [stratumA12_coe, mem_monoA12_iff] at hp; rw [stratumQ2_coe, closure_monoQ2]
    exact ⟨hp.1.le, hp.2.le⟩
/-- Edge `e_{(A_{23}, Q_2)}` from `stratumA23` to `stratumQ2`. -/
def edgeA23_Q2 : SheafGraphEdge monodromyStratification :=
  mkMonoEdge stratumA23 stratumQ2 (-1, 0) (by simp) (by simp) fun _ hp ↦ by
    rw [stratumA23_coe, mem_monoA23_iff] at hp; rw [stratumQ2_coe, closure_monoQ2]
    exact ⟨hp.1.le, hp.2.ge⟩
/-- Edge `e_{(A_{23}, Q_3)}` from `stratumA23` to `stratumQ3`. -/
def edgeA23_Q3 : SheafGraphEdge monodromyStratification :=
  mkMonoEdge stratumA23 stratumQ3 (-1, 0) (by simp) (by simp) fun _ hp ↦ by
    rw [stratumA23_coe, mem_monoA23_iff] at hp; rw [stratumQ3_coe, closure_monoQ3]
    exact ⟨hp.1.le, hp.2.le⟩
/-- Edge `e_{(A_{34}, Q_3)}` from `stratumA34` to `stratumQ3`. -/
def edgeA34_Q3 : SheafGraphEdge monodromyStratification :=
  mkMonoEdge stratumA34 stratumQ3 (0, -1) (by simp) (by simp) fun _ hp ↦ by
    rw [stratumA34_coe, mem_monoA34_iff] at hp; rw [stratumQ3_coe, closure_monoQ3]
    exact ⟨hp.1.le, hp.2.le⟩
/-- Edge `e_{(A_{34}, Q_4)}` from `stratumA34` to `stratumQ4`. -/
def edgeA34_Q4 : SheafGraphEdge monodromyStratification :=
  mkMonoEdge stratumA34 stratumQ4 (0, -1) (by simp) (by simp) fun _ hp ↦ by
    rw [stratumA34_coe, mem_monoA34_iff] at hp; rw [stratumQ4_coe, closure_monoQ4]
    exact ⟨hp.1.ge, hp.2.le⟩
/-- Edge `e_{(A_{14}, Q_4)}` from `stratumA14` to `stratumQ4`. -/
def edgeA14_Q4 : SheafGraphEdge monodromyStratification :=
  mkMonoEdge stratumA14 stratumQ4 (1, 0) (by simp) (by simp) fun _ hp ↦ by
    rw [stratumA14_coe, mem_monoA14_iff] at hp; rw [stratumQ4_coe, closure_monoQ4]
    exact ⟨hp.1.le, hp.2.le⟩

private noncomputable def stratumBoolPair (α : monodromyStratification.Stratum) :
    Bool × Bool := by
  classical
  exact (decide (∃ p ∈ α.1, 0 < p.2), decide (∃ p ∈ α.1, 0 < p.1))

private lemma stratumBoolPair_eq {α : monodromyStratification.Stratum} {b₁ b₂ : Bool}
    (h₁ : b₁ = true ↔ ∃ p ∈ α.1, 0 < p.2) (h₂ : b₂ = true ↔ ∃ p ∈ α.1, 0 < p.1) :
    stratumBoolPair α = (b₁, b₂) := by
  classical
  rw [stratumBoolPair]
  exact Prod.ext (Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq, h₁]))
    (Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq, h₂]))

private lemma false_iff_not {P : Prop} (h : ¬ P) : false = true ↔ P :=
  iff_of_false Bool.false_ne_true h
private lemma true_iff_ex {P : Prop} (h : P) : true = true ↔ P := iff_of_true rfl h

@[simp] private lemma stratumBoolPair_eval :
    stratumBoolPair stratumOrigin = (false, false) ∧
    stratumBoolPair stratumA12 = (true, false) ∧
    stratumBoolPair stratumA23 = (false, false) ∧
    stratumBoolPair stratumA34 = (false, false) ∧
    stratumBoolPair stratumA14 = (false, true) ∧
    stratumBoolPair stratumQ1 = (true, true) ∧
    stratumBoolPair stratumQ2 = (true, false) ∧
    stratumBoolPair stratumQ3 = (false, false) ∧
    stratumBoolPair stratumQ4 = (false, true) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact stratumBoolPair_eq (false_iff_not (by simp)) (false_iff_not (by simp))
  · exact stratumBoolPair_eq (true_iff_ex ⟨(0, 1), by simp, zero_lt_one⟩)
      (false_iff_not fun ⟨_, h, _⟩ ↦ by rw [stratumA12_coe, mem_monoA12_iff] at h; linarith)
  · exact stratumBoolPair_eq
      (false_iff_not fun ⟨_, h, _⟩ ↦ by rw [stratumA23_coe, mem_monoA23_iff] at h; linarith)
      (false_iff_not fun ⟨_, h, _⟩ ↦ by rw [stratumA23_coe, mem_monoA23_iff] at h; linarith)
  · exact stratumBoolPair_eq
      (false_iff_not fun ⟨_, h, _⟩ ↦ by rw [stratumA34_coe, mem_monoA34_iff] at h; linarith)
      (false_iff_not fun ⟨_, h, _⟩ ↦ by rw [stratumA34_coe, mem_monoA34_iff] at h; linarith)
  · exact stratumBoolPair_eq
      (false_iff_not fun ⟨_, h, _⟩ ↦ by rw [stratumA14_coe, mem_monoA14_iff] at h; linarith)
      (true_iff_ex ⟨(1, 0), by simp, zero_lt_one⟩)
  · exact stratumBoolPair_eq (true_iff_ex ⟨(1, 1), by simp, zero_lt_one⟩)
      (true_iff_ex ⟨(1, 1), by simp, zero_lt_one⟩)
  · exact stratumBoolPair_eq (true_iff_ex ⟨(-1, 1), by simp, zero_lt_one⟩)
      (false_iff_not fun ⟨_, h, _⟩ ↦ by rw [stratumQ2_coe, mem_monoQ2_iff] at h; linarith)
  · exact stratumBoolPair_eq
      (false_iff_not fun ⟨_, h, _⟩ ↦ by rw [stratumQ3_coe, mem_monoQ3_iff] at h; linarith)
      (false_iff_not fun ⟨_, h, _⟩ ↦ by rw [stratumQ3_coe, mem_monoQ3_iff] at h; linarith)
  · exact stratumBoolPair_eq
      (false_iff_not fun ⟨_, h, _⟩ ↦ by rw [stratumQ4_coe, mem_monoQ4_iff] at h; linarith)
      (true_iff_ex ⟨(1, -1), by simp, zero_lt_one⟩)

private lemma stratumIdx_eq_stratumBoolPair {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) (α : monodromyStratification.Stratum) :
    stratumIdx monodromyIdx0 f monodromyStratification α =
      monodromyIdx (stratumBoolPair α).1 (stratumBoolPair α).2 := by
  rcases monodromyStratification_stratum_cases α with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hf]

private lemma stratumBoolPair_le_of_edge (e : SheafGraphEdge monodromyStratification) :
    ((stratumBoolPair e.1.1).1 = true → (stratumBoolPair e.1.2).1 = true) ∧
      ((stratumBoolPair e.1.1).2 = true → (stratumBoolPair e.1.2).2 = true) := by
  classical
  refine ⟨fun h1 ↦ by_contra fun h2 ↦ ?_, fun h1 ↦ by_contra fun h2 ↦ ?_⟩
  · obtain ⟨p, hp, hp2⟩ := decide_eq_true_eq.mp h1
    have hcl : closure e.1.2.1 ⊆ {q : ℝ × ℝ | q.2 ≤ 0} := closure_minimal (fun q hq ↦
      not_lt.mp fun hlt ↦ (decide_eq_false_iff_not.mp (Bool.eq_false_iff.mpr h2)) ⟨q, hq, hlt⟩)
      (isClosed_le continuous_snd continuous_const)
    exact not_lt_of_ge (hcl (e.2.2 hp)) hp2
  · obtain ⟨p, hp, hp1⟩ := decide_eq_true_eq.mp h1
    have hcl : closure e.1.2.1 ⊆ {q : ℝ × ℝ | q.1 ≤ 0} := closure_minimal (fun q hq ↦
      not_lt.mp fun hlt ↦ (decide_eq_false_iff_not.mp (Bool.eq_false_iff.mpr h2)) ⟨q, hq, hlt⟩)
      (isClosed_le continuous_fst continuous_const)
    exact not_lt_of_ge (hcl (e.2.2 hp)) hp1

private def chainStepAB (swapCD : Bool) :
    TranspositionChain monodromyComplex
      (monodromyIdx false swapCD) (monodromyIdx true swapCD) :=
  TranspositionChain.step (isFaceCompatibleOrder_monodromyIdx false swapCD)
    (isFaceCompatibleOrder_monodromyIdx true swapCD)
    (isAdjacentTransposition_monodromyIdx_ab swapCD)
    (TranspositionChain.refl _ (isFaceCompatibleOrder_monodromyIdx true swapCD))

private def chainStepCD (swapAB : Bool) :
    TranspositionChain monodromyComplex
      (monodromyIdx swapAB false) (monodromyIdx swapAB true) :=
  TranspositionChain.step (isFaceCompatibleOrder_monodromyIdx swapAB false)
    (isFaceCompatibleOrder_monodromyIdx swapAB true)
    (isAdjacentTransposition_monodromyIdx_cd swapAB)
    (TranspositionChain.refl _ (isFaceCompatibleOrder_monodromyIdx swapAB true))

private def chainABthenCD :
    TranspositionChain monodromyComplex (monodromyIdx false false) (monodromyIdx true true) :=
  TranspositionChain.step (isFaceCompatibleOrder_monodromyIdx false false)
    (isFaceCompatibleOrder_monodromyIdx true false) (isAdjacentTransposition_monodromyIdx_ab false)
    (chainStepCD true)

private def chainCDthenAB :
    TranspositionChain monodromyComplex (monodromyIdx false false) (monodromyIdx true true) :=
  TranspositionChain.step (isFaceCompatibleOrder_monodromyIdx false false)
    (isFaceCompatibleOrder_monodromyIdx false true) (isAdjacentTransposition_monodromyIdx_cd false)
    (chainStepAB true)

private def chainBetweenBools (choose1 : Bool) :
    ∀ (b₁ b₂ c₁ c₂ : Bool), (b₁ = true → c₁ = true) → (b₂ = true → c₂ = true) →
      TranspositionChain monodromyComplex (monodromyIdx b₁ b₂) (monodromyIdx c₁ c₂)
  | false, false, false, false, _, _ =>
      TranspositionChain.refl _ (isFaceCompatibleOrder_monodromyIdx false false)
  | false, false, true, false, _, _ => chainStepAB false
  | false, false, false, true, _, _ => chainStepCD false
  | false, false, true, true, _, _ => if choose1 then chainABthenCD else chainCDthenAB
  | true, false, true, false, _, _ =>
      TranspositionChain.refl _ (isFaceCompatibleOrder_monodromyIdx true false)
  | true, false, true, true, _, _ => chainStepCD true
  | false, true, false, true, _, _ =>
      TranspositionChain.refl _ (isFaceCompatibleOrder_monodromyIdx false true)
  | false, true, true, true, _, _ => chainStepAB true
  | true, true, true, true, _, _ =>
      TranspositionChain.refl _ (isFaceCompatibleOrder_monodromyIdx true true)
  | true, _, false, _, h1, _ => absurd (h1 rfl) Bool.false_ne_true
  | _, true, _, false, _, h2 => absurd (h2 rfl) Bool.false_ne_true

private lemma isReduced_chainBetweenBools (choose1 : Bool)
    (b₁ b₂ c₁ c₂ : Bool) (h1 : b₁ = true → c₁ = true) (h2 : b₂ = true → c₂ = true) :
    IsReducedTranspositionChain (idx_start := monodromyIdx b₁ b₂)
      (chainBetweenBools choose1 b₁ b₂ c₁ c₂ h1 h2) := by
  cases b₁ <;> cases b₂ <;> cases c₁ <;> cases c₂ <;> dsimp only [chainBetweenBools]
  all_goals first
    | exact absurd (h1 rfl) Bool.false_ne_true
    | exact absurd (h2 rfl) Bool.false_ne_true
    | exact isReducedTranspositionChain_refl _
    | (first | rw [chainStepAB] | rw [chainStepCD]
       rw [isReducedTranspositionChain_step_iff]
       exact ⟨⟨by simp, by simp⟩, isReducedTranspositionChain_refl _⟩)
    | (cases choose1 <;> simp only [↓reduceIte, Bool.false_eq_true]
       · unfold chainCDthenAB
         rw [isReducedTranspositionChain_step_iff, chainStepAB,
           isReducedTranspositionChain_step_iff]
         exact ⟨⟨by simp, by simp⟩, ⟨by simp, by simp⟩, isReducedTranspositionChain_refl _⟩
       · unfold chainABthenCD
         rw [isReducedTranspositionChain_step_iff, chainStepCD,
           isReducedTranspositionChain_step_iff]
         exact ⟨⟨by simp, by simp⟩, ⟨by simp, by simp⟩, isReducedTranspositionChain_refl _⟩)

private noncomputable def monodromyChains (choose1 : Bool)
    {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ} (hf : IsMonodromyFiltration f)
    (e : SheafGraphEdge monodromyStratification) :
    TranspositionChain monodromyComplex
      (stratumIdx monodromyIdx0 f monodromyStratification e.1.1)
      (stratumIdx monodromyIdx0 f monodromyStratification e.1.2) :=
  castChain (stratumIdx_eq_stratumBoolPair hf e.1.1).symm
    (stratumIdx_eq_stratumBoolPair hf e.1.2).symm
    (chainBetweenBools choose1 _ _ _ _
      (stratumBoolPair_le_of_edge e).1 (stratumBoolPair_le_of_edge e).2)

/-- First reduced transposition-chain assignment for `\label{ex:sheaf}` (`theory.tex:792-815`),
routing `e_{(O, Q_1)}` via swapping `(a, b)` first then `(c, d)`. -/
noncomputable def monodromyChains1 {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) (e : SheafGraphEdge monodromyStratification) :
    TranspositionChain monodromyComplex
      (stratumIdx monodromyIdx0 f monodromyStratification e.1.1)
      (stratumIdx monodromyIdx0 f monodromyStratification e.1.2) :=
  monodromyChains true hf e

/-- Second reduced transposition-chain assignment for `\label{ex:sheaf}` (`\label{rmk:nonunique}`,
`theory.tex:805-815`), routing `e_{(O, Q_1)}` via swapping `(c, d)` first then `(a, b)`. -/
noncomputable def monodromyChains2 {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) (e : SheafGraphEdge monodromyStratification) :
    TranspositionChain monodromyComplex
      (stratumIdx monodromyIdx0 f monodromyStratification e.1.1)
      (stratumIdx monodromyIdx0 f monodromyStratification e.1.2) :=
  monodromyChains false hf e

theorem isReduced_monodromyChains1 {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) (e : SheafGraphEdge monodromyStratification) :
    IsReducedTranspositionChain
      (idx_start := stratumIdx monodromyIdx0 f monodromyStratification e.1.1)
      (monodromyChains1 hf e) := by
  rw [monodromyChains1, monodromyChains, isReduced_castChain]
  exact isReduced_chainBetweenBools true _ _ _ _ _ _

theorem isReduced_monodromyChains2 {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) (e : SheafGraphEdge monodromyStratification) :
    IsReducedTranspositionChain
      (idx_start := stratumIdx monodromyIdx0 f monodromyStratification e.1.1)
      (monodromyChains2 hf e) := by
  rw [monodromyChains2, monodromyChains, isReduced_castChain]
  exact isReduced_chainBetweenBools false _ _ _ _ _ _

private noncomputable def monoSheaf (choose1 : Bool) {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) : SetCellularSheaf (SheafGraphCell monodromyStratification) :=
  mkCompatibleCellularSheafOfChains monodromyIdx0 isFaceCompatibleOrder_monodromyIdx0 f
    hf.faceMonotone 1 monodromyStratification (monodromyChains choose1 hf)

/-- First compatible cellular sheaf `F_1` (`\label{ex:sheaf}`, `(a, d) ↦ (b, d)` on `e_{(O, Q_1)}`).
Note: `theory.tex:794-796` has a display inversion typo writing
`{(a, c), (b, d)} → {(a, d), (b, c)}` for `F_{v_{A_{23}} ≤ e_{(A_{23}, Q_2)}}` and
`F_{v_0 ≤ e_{(0, Q_2)}}`; the actual domain stalk is `{(a, d), (b, c)}` and codomain stalk is
`{(a, c), (b, d)}`. -/
noncomputable def monodromySheaf1 {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) : SetCellularSheaf (SheafGraphCell monodromyStratification) :=
  monoSheaf true hf

/-- Second compatible cellular sheaf `F_2` (`\label{ex:sheaf}`,
`(a, d) ↦ (a, c)` on `e_{(O, Q_1)}`). -/
noncomputable def monodromySheaf2 {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) : SetCellularSheaf (SheafGraphCell monodromyStratification) :=
  monoSheaf false hf

@[simp] private lemma monoSheaf_stalk_inl (choose1 : Bool) {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) (α : monodromyStratification.Stratum) :
    (monoSheaf choose1 hf).stalk (.inl α) =
      {e : BirthDeathEntry monodromyComplex //
        e ∈ birthDeathTemplate (isFaceCompatibleOrder_stratumIdx
          isFaceCompatibleOrder_monodromyIdx0 hf.faceMonotone α) 1} := by
  rw [monoSheaf, mkCompatibleCellularSheafOfChains_stalk_inl]

@[simp] private lemma monoSheaf_stalk_inr (choose1 : Bool) {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) (e : SheafGraphEdge monodromyStratification) :
    (monoSheaf choose1 hf).stalk (.inr e) =
      {x : BirthDeathEntry monodromyComplex //
        x ∈ birthDeathTemplate (isFaceCompatibleOrder_stratumIdx
          isFaceCompatibleOrder_monodromyIdx0 hf.faceMonotone e.1.2) 1} := by
  rw [monoSheaf, mkCompatibleCellularSheafOfChains_stalk_inr]

@[simp] lemma monodromySheaf1_stalk_inl {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) (α : monodromyStratification.Stratum) :
    (monodromySheaf1 hf).stalk (.inl α) =
      {e : BirthDeathEntry monodromyComplex //
        e ∈ birthDeathTemplate (isFaceCompatibleOrder_stratumIdx
          isFaceCompatibleOrder_monodromyIdx0 hf.faceMonotone α) 1} :=
  monoSheaf_stalk_inl true hf α

@[simp] lemma monodromySheaf1_stalk_inr {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) (e : SheafGraphEdge monodromyStratification) :
    (monodromySheaf1 hf).stalk (.inr e) =
      {x : BirthDeathEntry monodromyComplex //
        x ∈ birthDeathTemplate (isFaceCompatibleOrder_stratumIdx
          isFaceCompatibleOrder_monodromyIdx0 hf.faceMonotone e.1.2) 1} :=
  monoSheaf_stalk_inr true hf e

@[simp] lemma monodromySheaf2_stalk_inl {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) (α : monodromyStratification.Stratum) :
    (monodromySheaf2 hf).stalk (.inl α) =
      {e : BirthDeathEntry monodromyComplex //
        e ∈ birthDeathTemplate (isFaceCompatibleOrder_stratumIdx
          isFaceCompatibleOrder_monodromyIdx0 hf.faceMonotone α) 1} :=
  monoSheaf_stalk_inl false hf α

@[simp] lemma monodromySheaf2_stalk_inr {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) (e : SheafGraphEdge monodromyStratification) :
    (monodromySheaf2 hf).stalk (.inr e) =
      {x : BirthDeathEntry monodromyComplex //
        x ∈ birthDeathTemplate (isFaceCompatibleOrder_stratumIdx
          isFaceCompatibleOrder_monodromyIdx0 hf.faceMonotone e.1.2) 1} :=
  monoSheaf_stalk_inr false hf e

theorem isCompatibleCellularSheaf_monodromySheaf1 {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) :
    IsCompatibleCellularSheaf monodromyIdx0 isFaceCompatibleOrder_monodromyIdx0 f
      hf.faceMonotone 1 monodromyStratification (monodromySheaf1 hf) :=
  isCompatibleCellularSheaf_mkCompatibleCellularSheafOfChains _ _ _ _ _ _ _
    (isReduced_monodromyChains1 hf)

theorem isCompatibleCellularSheaf_monodromySheaf2 {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) :
    IsCompatibleCellularSheaf monodromyIdx0 isFaceCompatibleOrder_monodromyIdx0 f
      hf.faceMonotone 1 monodromyStratification (monodromySheaf2 hf) :=
  isCompatibleCellularSheaf_mkCompatibleCellularSheafOfChains _ _ _ _ _ _ _
    (isReduced_monodromyChains2 hf)

private lemma adjEquiv_eq_swap_of_witness
    {idx₀ idx₁ : TauCeti.SetLike.Face monodromyComplex ≃ Fin 11}
    (hidx₀ : IsFaceCompatibleOrder monodromyComplex idx₀)
    (hidx₁ : IsFaceCompatibleOrder monodromyComplex idx₁)
    {σ τ : TauCeti.SetLike.Face monodromyComplex}
    (hadj : IsAdjacentTransposition idx₀ idx₁ σ τ)
    {w : BirthDeathEntry monodromyComplex}
    (hw0 : w ∈ birthDeathTemplate hidx₀ 1) (hw1 : w ∉ birthDeathTemplate hidx₁ 1) (x) :
    (adjacentUpdateEquiv hidx₀ hidx₁ hadj 1 x).1 = swapEntry σ τ x.1 := by
  rcases adjacentUpdateEquiv_eq_id_or_swapEntry hidx₀ hidx₁ hadj 1 with hid | hsw
  · exfalso; have hy := (adjacentUpdateEquiv hidx₀ hidx₁ hadj 1 ⟨w, hw0⟩).2
    rw [hid ⟨w, hw0⟩] at hy; exact hw1 hy
  · exact hsw x

private lemma adjEquiv_eq_id_of_witness
    {idx₀ idx₁ : TauCeti.SetLike.Face monodromyComplex ≃ Fin 11}
    (hidx₀ : IsFaceCompatibleOrder monodromyComplex idx₀)
    (hidx₁ : IsFaceCompatibleOrder monodromyComplex idx₁)
    {σ τ : TauCeti.SetLike.Face monodromyComplex}
    (hadj : IsAdjacentTransposition idx₀ idx₁ σ τ)
    {w : BirthDeathEntry monodromyComplex}
    (hw0 : w ∈ birthDeathTemplate hidx₀ 1)
    (hw1 : swapEntry σ τ w ∉ birthDeathTemplate hidx₁ 1) (x) :
    (adjacentUpdateEquiv hidx₀ hidx₁ hadj 1 x).1 = x.1 := by
  rcases adjacentUpdateEquiv_eq_id_or_swapEntry hidx₀ hidx₁ hadj 1 with hid | hsw
  · exact hid x
  · exfalso; have hy := (adjacentUpdateEquiv hidx₀ hidx₁ hadj 1 ⟨w, hw0⟩).2
    rw [hsw ⟨w, hw0⟩] at hy; exact hw1 hy

private lemma adjEquiv_ab_false_eq_swap (x) :
    (adjacentUpdateEquiv (isFaceCompatibleOrder_monodromyIdx false false)
      (isFaceCompatibleOrder_monodromyIdx true false)
      (isAdjacentTransposition_monodromyIdx_ab false) 1 x).1 = swapEntry monoA monoB x.1 :=
  adjEquiv_eq_swap_of_witness _ _ _ (w := (monoA, some monoD))
    (by rw [birthDeathTemplate_monodromyIdx]; simp)
    (by rw [birthDeathTemplate_monodromyIdx]; simp [monoA_ne_monoB, monoC_ne_monoD.symm]) x

private lemma adjEquiv_cd_false_eq_swap (x) :
    (adjacentUpdateEquiv (isFaceCompatibleOrder_monodromyIdx false false)
      (isFaceCompatibleOrder_monodromyIdx false true)
      (isAdjacentTransposition_monodromyIdx_cd false) 1 x).1 = swapEntry monoC monoD x.1 :=
  adjEquiv_eq_swap_of_witness _ _ _ (w := (monoA, some monoD))
    (by rw [birthDeathTemplate_monodromyIdx]; simp)
    (by rw [birthDeathTemplate_monodromyIdx]; simp [monoA_ne_monoB, monoC_ne_monoD.symm]) x

private lemma adjEquiv_cd_true_eq_id (x) :
    (adjacentUpdateEquiv (isFaceCompatibleOrder_monodromyIdx true false)
      (isFaceCompatibleOrder_monodromyIdx true true)
      (isAdjacentTransposition_monodromyIdx_cd true) 1 x).1 = x.1 := by
  classical
  exact adjEquiv_eq_id_of_witness _ _ _ (w := (monoA, some monoC))
    (by rw [birthDeathTemplate_monodromyIdx]; simp)
    (by rw [birthDeathTemplate_monodromyIdx]
        simp [swapEntry_apply, Equiv.swap_apply_of_ne_of_ne monoA_ne_monoC monoA_ne_monoD,
          monoA_ne_monoB, monoC_ne_monoD.symm]) x

private lemma adjEquiv_ab_true_eq_id (x) :
    (adjacentUpdateEquiv (isFaceCompatibleOrder_monodromyIdx false true)
      (isFaceCompatibleOrder_monodromyIdx true true)
      (isAdjacentTransposition_monodromyIdx_ab true) 1 x).1 = x.1 := by
  classical
  exact adjEquiv_eq_id_of_witness _ _ _ (w := (monoA, some monoC))
    (by rw [birthDeathTemplate_monodromyIdx]; simp)
    (by rw [birthDeathTemplate_monodromyIdx]
        simp [swapEntry_apply,
          Equiv.swap_apply_of_ne_of_ne monoA_ne_monoC.symm monoB_ne_monoC.symm,
          monoA_ne_monoB.symm]) x

private lemma chainUpdateEquiv_chainBetweenBools_eval (choose1 : Bool)
    (b₁ b₂ c₁ c₂ : Bool) (h₁ : b₁ = true → c₁ = true) (h₂ : b₂ = true → c₂ = true) (y) :
    (chainUpdateEquiv 1 (chainBetweenBools choose1 b₁ b₂ c₁ c₂ h₁ h₂) y).1 =
      if (b₁, b₂) = (false, false) ∧ (c₁, c₂) = (true, false) then swapEntry monoA monoB y.1
      else if (b₁, b₂) = (false, false) ∧ (c₁, c₂) = (false, true) then swapEntry monoC monoD y.1
      else if (b₁, b₂) = (false, false) ∧ (c₁, c₂) = (true, true) then
        (if choose1 then swapEntry monoA monoB else swapEntry monoC monoD) y.1
      else y.1 := by
  have hABf (z) : (chainUpdateEquiv 1 (chainStepAB false) z).1 = swapEntry monoA monoB z.1 := by
    rw [chainStepAB, chainUpdateEquiv_step, chainUpdateEquiv_refl, adjEquiv_ab_false_eq_swap]
  have hCDf (z) : (chainUpdateEquiv 1 (chainStepCD false) z).1 = swapEntry monoC monoD z.1 := by
    rw [chainStepCD, chainUpdateEquiv_step, chainUpdateEquiv_refl, adjEquiv_cd_false_eq_swap]
  have hCDt (z) : (chainUpdateEquiv 1 (chainStepCD true) z).1 = z.1 := by
    rw [chainStepCD, chainUpdateEquiv_step, chainUpdateEquiv_refl, adjEquiv_cd_true_eq_id]
  have hABt (z) : (chainUpdateEquiv 1 (chainStepAB true) z).1 = z.1 := by
    rw [chainStepAB, chainUpdateEquiv_step, chainUpdateEquiv_refl, adjEquiv_ab_true_eq_id]
  revert y; cases b₁ <;> cases b₂ <;> cases c₁ <;> cases c₂ <;> intro y
  all_goals first
    | exact absurd (h₁ rfl) Bool.false_ne_true
    | exact absurd (h₂ rfl) Bool.false_ne_true
    | (dsimp [chainBetweenBools]; simp [hABf, hCDf, hCDt, hABt])
    | (dsimp [chainBetweenBools]; cases choose1
       · simp [chainCDthenAB, chainUpdateEquiv_step, hABt, adjEquiv_cd_false_eq_swap]
       · simp [chainABthenCD, chainUpdateEquiv_step, hCDt, adjEquiv_ab_false_eq_swap])

private lemma swapEntry_ab_monoA_monoD :
    swapEntry monoA monoB (monoA, some monoD) = (monoB, some monoD) := by
  classical
  simp [swapEntry_apply, Equiv.swap_apply_of_ne_of_ne monoA_ne_monoD.symm monoB_ne_monoD.symm]

private lemma swapEntry_ab_monoB_monoC :
    swapEntry monoA monoB (monoB, some monoC) = (monoA, some monoC) := by
  classical
  simp [swapEntry_apply, Equiv.swap_apply_of_ne_of_ne monoA_ne_monoC.symm monoB_ne_monoC.symm]

private lemma swapEntry_cd_monoA_monoD :
    swapEntry monoC monoD (monoA, some monoD) = (monoA, some monoC) := by
  classical
  simp [swapEntry_apply, Equiv.swap_apply_of_ne_of_ne monoA_ne_monoC monoA_ne_monoD]

private lemma swapEntry_cd_monoB_monoC :
    swapEntry monoC monoD (monoB, some monoC) = (monoB, some monoD) := by
  classical
  simp [swapEntry_apply, Equiv.swap_apply_of_ne_of_ne monoB_ne_monoC monoB_ne_monoD]

private lemma monoSheaf_restrict_right_val (choose1 : Bool) {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) (e : SheafGraphEdge monodromyStratification)
    (h_right : (SheafGraphCell.inl e.1.2 : SheafGraphCell monodromyStratification) ≤ .inr e)
    (x : (monoSheaf choose1 hf).stalk (.inl e.1.2)) :
    (cast (monoSheaf_stalk_inr choose1 hf e) ((monoSheaf choose1 hf).restrict h_right x)).1 =
      (cast (monoSheaf_stalk_inl choose1 hf e.1.2) x).1 := by
  have hheq : HEq ((monoSheaf choose1 hf).restrict h_right x)
      (cast (monoSheaf_stalk_inl choose1 hf e.1.2) x) :=
    (mkCompatibleCellularSheafOfChains_restrict_right_heq
      _ _ _ _ _ _ _ e h_right x).trans (cast_heq _ _).symm
  exact congrArg Subtype.val (eq_of_heq ((cast_heq _ _).trans hheq))

private lemma cast_restrict_left_val_of_eq {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f)
    {chains : ∀ e : SheafGraphEdge monodromyStratification,
      TranspositionChain monodromyComplex
        (stratumIdx monodromyIdx0 f monodromyStratification e.1.1)
        (stratumIdx monodromyIdx0 f monodromyStratification e.1.2)}
    {F : SetCellularSheaf (SheafGraphCell monodromyStratification)}
    (hF : F = mkCompatibleCellularSheafOfChains monodromyIdx0
      isFaceCompatibleOrder_monodromyIdx0 f hf.faceMonotone 1 monodromyStratification chains)
    (e : SheafGraphEdge monodromyStratification)
    (h_left : (SheafGraphCell.inl e.1.1 : SheafGraphCell monodromyStratification) ≤ .inr e)
    (hinl : F.stalk (.inl e.1.1) = {x // x ∈ birthDeathTemplate
      (isFaceCompatibleOrder_stratumIdx isFaceCompatibleOrder_monodromyIdx0
        hf.faceMonotone e.1.1) 1})
    (hinr : F.stalk (.inr e) = {x // x ∈ birthDeathTemplate
      (isFaceCompatibleOrder_stratumIdx isFaceCompatibleOrder_monodromyIdx0
        hf.faceMonotone e.1.2) 1})
    (x : F.stalk (.inl e.1.1)) :
    (cast hinr (F.restrict h_left x)).1 = (chainUpdateEquiv 1 (chains e) (cast hinl x)).1 := by
  have hheq : HEq (F.restrict h_left x) (chainUpdateEquiv 1 (chains e) (cast hinl x)) := by
    subst hF
    exact mkCompatibleCellularSheafOfChains_restrict_left_heq
      _ _ _ _ _ _ _ e h_left x _ (cast_heq _ _).symm
  exact congrArg Subtype.val (eq_of_heq ((cast_heq _ _).trans hheq))

private lemma monoSheaf_restrict_left_eval (choose1 : Bool) {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) (e : SheafGraphEdge monodromyStratification)
    (h_left : (SheafGraphCell.inl e.1.1 : SheafGraphCell monodromyStratification) ≤ .inr e)
    (x : (monoSheaf choose1 hf).stalk (.inl e.1.1)) :
    (cast (monoSheaf_stalk_inr choose1 hf e) ((monoSheaf choose1 hf).restrict h_left x)).1 =
      (if stratumBoolPair e.1.1 = (false, false) ∧ stratumBoolPair e.1.2 = (true, false) then
        swapEntry monoA monoB (cast (monoSheaf_stalk_inl choose1 hf e.1.1) x).1
      else if stratumBoolPair e.1.1 = (false, false) ∧ stratumBoolPair e.1.2 = (false, true)
      then swapEntry monoC monoD (cast (monoSheaf_stalk_inl choose1 hf e.1.1) x).1
      else if stratumBoolPair e.1.1 = (false, false) ∧ stratumBoolPair e.1.2 = (true, true) then
        (if choose1 then swapEntry monoA monoB else swapEntry monoC monoD)
          (cast (monoSheaf_stalk_inl choose1 hf e.1.1) x).1
      else (cast (monoSheaf_stalk_inl choose1 hf e.1.1) x).1) := by
  rw [cast_restrict_left_val_of_eq hf (by rw [monoSheaf]) e h_left
      (monoSheaf_stalk_inl choose1 hf e.1.1) (monoSheaf_stalk_inr choose1 hf e) x,
    monodromyChains, chainUpdateEquiv_castChain, chainUpdateEquiv_chainBetweenBools_eval]

private lemma monoSheaf_all_edges_eval (choose1 : Bool) {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) :
    ((∀ e ∈ ({edgeA23_Q2, edgeO_Q2, edgeO_A12} : Finset (SheafGraphEdge monodromyStratification)),
      ∀ (h_left : (SheafGraphCell.inl e.1.1 : SheafGraphCell monodromyStratification) ≤ .inr e)
        (x : (monoSheaf choose1 hf).stalk (.inl e.1.1)),
        (cast (monoSheaf_stalk_inr choose1 hf e) ((monoSheaf choose1 hf).restrict h_left x)).1 =
          swapEntry monoA monoB (cast (monoSheaf_stalk_inl choose1 hf e.1.1) x).1) ∧
    (∀ e ∈ ({edgeA34_Q4, edgeO_Q4, edgeO_A14} : Finset (SheafGraphEdge monodromyStratification)),
      ∀ (h_left : (SheafGraphCell.inl e.1.1 : SheafGraphCell monodromyStratification) ≤ .inr e)
        (x : (monoSheaf choose1 hf).stalk (.inl e.1.1)),
        (cast (monoSheaf_stalk_inr choose1 hf e) ((monoSheaf choose1 hf).restrict h_left x)).1 =
          swapEntry monoC monoD (cast (monoSheaf_stalk_inl choose1 hf e.1.1) x).1)) ∧
    (∀ e ∈ ({edgeA12_Q1, edgeA14_Q1, edgeA12_Q2, edgeA23_Q3, edgeA34_Q3, edgeA14_Q4,
      edgeO_A23, edgeO_A34, edgeO_Q3} : Finset (SheafGraphEdge monodromyStratification)),
      ∀ (h_left : (SheafGraphCell.inl e.1.1 : SheafGraphCell monodromyStratification) ≤ .inr e)
        (x : (monoSheaf choose1 hf).stalk (.inl e.1.1)),
        (cast (monoSheaf_stalk_inr choose1 hf e) ((monoSheaf choose1 hf).restrict h_left x)).1 =
          (cast (monoSheaf_stalk_inl choose1 hf e.1.1) x).1) ∧
    (∀ (h_left : (SheafGraphCell.inl edgeO_Q1.1.1 : SheafGraphCell monodromyStratification) ≤
        .inr edgeO_Q1) (x : (monoSheaf choose1 hf).stalk (.inl edgeO_Q1.1.1)),
      (cast (monoSheaf_stalk_inr choose1 hf edgeO_Q1)
        ((monoSheaf choose1 hf).restrict h_left x)).1 =
        (if choose1 then swapEntry monoA monoB else swapEntry monoC monoD)
          (cast (monoSheaf_stalk_inl choose1 hf edgeO_Q1.1.1) x).1) := by
  refine ⟨⟨fun e he h_left x ↦ ?_, fun e he h_left x ↦ ?_⟩, fun e he h_left x ↦ ?_,
      fun h_left x ↦ ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rw [monoSheaf_restrict_left_eval choose1 hf e h_left x]
    rcases he with rfl | rfl | rfl <;> simp [edgeA23_Q2, edgeO_Q2, edgeO_A12]
  · simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rw [monoSheaf_restrict_left_eval choose1 hf e h_left x]
    rcases he with rfl | rfl | rfl <;> simp [edgeA34_Q4, edgeO_Q4, edgeO_A14]
  · simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rw [monoSheaf_restrict_left_eval choose1 hf e h_left x]
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [edgeA12_Q1, edgeA14_Q1, edgeA12_Q2, edgeA23_Q3, edgeA34_Q3, edgeA14_Q4,
        edgeO_A23, edgeO_A34, edgeO_Q3]
  · rw [monoSheaf_restrict_left_eval choose1 hf edgeO_Q1 h_left x]; simp [edgeO_Q1]

/-- Right restriction maps `F_{v_α ≤ e_{(β, α)}} = id` for both `monodromySheaf1` and
`monodromySheaf2` (`theory.tex:767`). -/
theorem monodromySheaf_restrict_right_eq_id {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) (e : SheafGraphEdge monodromyStratification)
    (h_right : (SheafGraphCell.inl e.1.2 : SheafGraphCell monodromyStratification) ≤ .inr e) :
    (∀ x : (monodromySheaf1 hf).stalk (.inl e.1.2),
      (cast (monodromySheaf1_stalk_inr hf e) ((monodromySheaf1 hf).restrict h_right x)).1 =
        (cast (monodromySheaf1_stalk_inl hf e.1.2) x).1) ∧
    (∀ x : (monodromySheaf2 hf).stalk (.inl e.1.2),
      (cast (monodromySheaf2_stalk_inr hf e) ((monodromySheaf2 hf).restrict h_right x)).1 =
        (cast (monodromySheaf2_stalk_inl hf e.1.2) x).1) :=
  ⟨monoSheaf_restrict_right_val true hf e h_right,
   monoSheaf_restrict_right_val false hf e h_right⟩

/-- Morphism formulas (`theory.tex:794-800`) for `monodromySheaf1`: `swapEntry monoA monoB` on
`e_{(A_{23}, Q_2)}`, `e_{(O, Q_2)}`, `e_{(O, A_{12})}` and `swapEntry monoC monoD` on
`e_{(A_{34}, Q_4)}`, `e_{(O, Q_4)}`, `e_{(O, A_{14})}` (correcting the display inversion typo
at `theory.tex:794`). -/
theorem monodromySheaf1_restrict_nonid_axes {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) :
    (∀ e ∈ ({edgeA23_Q2, edgeO_Q2, edgeO_A12} : Finset (SheafGraphEdge monodromyStratification)),
      ∀ (h_left : (SheafGraphCell.inl e.1.1 : SheafGraphCell monodromyStratification) ≤ .inr e)
        (x : (monodromySheaf1 hf).stalk (.inl e.1.1)),
        (cast (monodromySheaf1_stalk_inr hf e) ((monodromySheaf1 hf).restrict h_left x)).1 =
          swapEntry monoA monoB (cast (monodromySheaf1_stalk_inl hf e.1.1) x).1) ∧
    (∀ e ∈ ({edgeA34_Q4, edgeO_Q4, edgeO_A14} : Finset (SheafGraphEdge monodromyStratification)),
      ∀ (h_left : (SheafGraphCell.inl e.1.1 : SheafGraphCell monodromyStratification) ≤ .inr e)
        (x : (monodromySheaf1 hf).stalk (.inl e.1.1)),
        (cast (monodromySheaf1_stalk_inr hf e) ((monodromySheaf1 hf).restrict h_left x)).1 =
          swapEntry monoC monoD (cast (monodromySheaf1_stalk_inl hf e.1.1) x).1) :=
  (monoSheaf_all_edges_eval true hf).1

/-- Morphism formulas (`theory.tex:794-800`) for `monodromySheaf2` on the 6 non-identity axis
and origin-to-axis/Q2/Q4 edges. -/
theorem monodromySheaf2_restrict_nonid_axes {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) :
    (∀ e ∈ ({edgeA23_Q2, edgeO_Q2, edgeO_A12} : Finset (SheafGraphEdge monodromyStratification)),
      ∀ (h_left : (SheafGraphCell.inl e.1.1 : SheafGraphCell monodromyStratification) ≤ .inr e)
        (x : (monodromySheaf2 hf).stalk (.inl e.1.1)),
        (cast (monodromySheaf2_stalk_inr hf e) ((monodromySheaf2 hf).restrict h_left x)).1 =
          swapEntry monoA monoB (cast (monodromySheaf2_stalk_inl hf e.1.1) x).1) ∧
    (∀ e ∈ ({edgeA34_Q4, edgeO_Q4, edgeO_A14} : Finset (SheafGraphEdge monodromyStratification)),
      ∀ (h_left : (SheafGraphCell.inl e.1.1 : SheafGraphCell monodromyStratification) ≤ .inr e)
        (x : (monodromySheaf2 hf).stalk (.inl e.1.1)),
        (cast (monodromySheaf2_stalk_inr hf e) ((monodromySheaf2 hf).restrict h_left x)).1 =
          swapEntry monoC monoD (cast (monodromySheaf2_stalk_inl hf e.1.1) x).1) :=
  (monoSheaf_all_edges_eval false hf).1

/-- Identity restriction formulas on the remaining 9 edges of `monodromySheaf1`
(`theory.tex:792`). -/
theorem monodromySheaf1_restrict_id_edges {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) :
    ∀ e ∈ ({edgeA12_Q1, edgeA14_Q1, edgeA12_Q2, edgeA23_Q3, edgeA34_Q3, edgeA14_Q4,
      edgeO_A23, edgeO_A34, edgeO_Q3} : Finset (SheafGraphEdge monodromyStratification)),
      ∀ (h_left : (SheafGraphCell.inl e.1.1 : SheafGraphCell monodromyStratification) ≤ .inr e)
        (x : (monodromySheaf1 hf).stalk (.inl e.1.1)),
        (cast (monodromySheaf1_stalk_inr hf e) ((monodromySheaf1 hf).restrict h_left x)).1 =
          (cast (monodromySheaf1_stalk_inl hf e.1.1) x).1 :=
  (monoSheaf_all_edges_eval true hf).2.1

/-- Identity restriction formulas on the remaining 9 edges of `monodromySheaf2`
(`theory.tex:792`). -/
theorem monodromySheaf2_restrict_id_edges {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) :
    ∀ e ∈ ({edgeA12_Q1, edgeA14_Q1, edgeA12_Q2, edgeA23_Q3, edgeA34_Q3, edgeA14_Q4,
      edgeO_A23, edgeO_A34, edgeO_Q3} : Finset (SheafGraphEdge monodromyStratification)),
      ∀ (h_left : (SheafGraphCell.inl e.1.1 : SheafGraphCell monodromyStratification) ≤ .inr e)
        (x : (monodromySheaf2 hf).stalk (.inl e.1.1)),
        (cast (monodromySheaf2_stalk_inr hf e) ((monodromySheaf2 hf).restrict h_left x)).1 =
          (cast (monodromySheaf2_stalk_inl hf e.1.1) x).1 :=
  (monoSheaf_all_edges_eval false hf).2.1

/-- Exact restriction formulas on `e_{(O, Q_1)}` (`theory.tex:802-815`) showing `monodromySheaf1`
sends `(a, d) ↦ (b, d)`, `(b, c) ↦ (a, c)` while `monodromySheaf2` sends `(a, d) ↦ (a, c)`,
`(b, c) ↦ (b, d)`, and hence `monodromySheaf1` and `monodromySheaf2` differ on `e_{(O, Q_1)}`. -/
theorem monodromySheaf_differ_on_edgeO_Q1 {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) :
    (∀ (h_left : (SheafGraphCell.inl edgeO_Q1.1.1 : SheafGraphCell monodromyStratification) ≤
        .inr edgeO_Q1) (x : (monodromySheaf1 hf).stalk (.inl edgeO_Q1.1.1)),
      (cast (monodromySheaf1_stalk_inr hf edgeO_Q1)
        ((monodromySheaf1 hf).restrict h_left x)).1 =
        swapEntry monoA monoB (cast (monodromySheaf1_stalk_inl hf edgeO_Q1.1.1) x).1) ∧
    (∀ (h_left : (SheafGraphCell.inl edgeO_Q1.1.1 : SheafGraphCell monodromyStratification) ≤
        .inr edgeO_Q1) (x : (monodromySheaf2 hf).stalk (.inl edgeO_Q1.1.1)),
      (cast (monodromySheaf2_stalk_inr hf edgeO_Q1)
        ((monodromySheaf2 hf).restrict h_left x)).1 =
        swapEntry monoC monoD (cast (monodromySheaf2_stalk_inl hf edgeO_Q1.1.1) x).1) ∧
    (∃ (x₁ : (monodromySheaf1 hf).stalk (.inl edgeO_Q1.1.1))
        (x₂ : (monodromySheaf2 hf).stalk (.inl edgeO_Q1.1.1)),
      (cast (monodromySheaf1_stalk_inl hf edgeO_Q1.1.1) x₁).1 = (monoA, some monoD) ∧
      (cast (monodromySheaf2_stalk_inl hf edgeO_Q1.1.1) x₂).1 = (monoA, some monoD) ∧
      (cast (monodromySheaf1_stalk_inr hf edgeO_Q1)
        ((monodromySheaf1 hf).restrict (sheafGraphCell_edge_left_le edgeO_Q1) x₁)).1 ≠
      (cast (monodromySheaf2_stalk_inr hf edgeO_Q1)
        ((monodromySheaf2 hf).restrict (sheafGraphCell_edge_left_le edgeO_Q1) x₂)).1) := by
  have h1 : ∀ (h_left : (SheafGraphCell.inl edgeO_Q1.1.1 : SheafGraphCell monodromyStratification) ≤
      .inr edgeO_Q1) (x : (monodromySheaf1 hf).stalk (.inl edgeO_Q1.1.1)),
      (cast (monodromySheaf1_stalk_inr hf edgeO_Q1)
        ((monodromySheaf1 hf).restrict h_left x)).1 =
        swapEntry monoA monoB (cast (monodromySheaf1_stalk_inl hf edgeO_Q1.1.1) x).1 :=
    fun h_left x ↦ (monoSheaf_all_edges_eval true hf).2.2 h_left x
  have h2 : ∀ (h_left : (SheafGraphCell.inl edgeO_Q1.1.1 : SheafGraphCell monodromyStratification) ≤
      .inr edgeO_Q1) (x : (monodromySheaf2 hf).stalk (.inl edgeO_Q1.1.1)),
      (cast (monodromySheaf2_stalk_inr hf edgeO_Q1)
        ((monodromySheaf2 hf).restrict h_left x)).1 =
        swapEntry monoC monoD (cast (monodromySheaf2_stalk_inl hf edgeO_Q1.1.1) x).1 :=
    fun h_left x ↦ (monoSheaf_all_edges_eval false hf).2.2 h_left x
  refine ⟨h1, h2, ?_⟩
  have hmem : (monoA, some monoD) ∈ birthDeathTemplate (isFaceCompatibleOrder_stratumIdx
      isFaceCompatibleOrder_monodromyIdx0 hf.faceMonotone edgeO_Q1.1.1) 1 := by
    have hidx : stratumIdx monodromyIdx0 f monodromyStratification edgeO_Q1.1.1 =
        monodromyIdx false false := by
      rw [edgeO_Q1, edgeFromOrigin_fst, stratumIdx_stratumOrigin hf]
    rw [birthDeathTemplate_congr _ (isFaceCompatibleOrder_monodromyIdx false false) hidx 1,
      birthDeathTemplate_monodromyIdx]
    simp
  let x' : {e : BirthDeathEntry monodromyComplex // e ∈ birthDeathTemplate
      (isFaceCompatibleOrder_stratumIdx isFaceCompatibleOrder_monodromyIdx0
        hf.faceMonotone edgeO_Q1.1.1) 1} := ⟨(monoA, some monoD), hmem⟩
  let x₁ : (monodromySheaf1 hf).stalk (.inl edgeO_Q1.1.1) :=
    cast (monodromySheaf1_stalk_inl hf edgeO_Q1.1.1).symm x'
  let x₂ : (monodromySheaf2 hf).stalk (.inl edgeO_Q1.1.1) :=
    cast (monodromySheaf2_stalk_inl hf edgeO_Q1.1.1).symm x'
  have hx₁ : (cast (monodromySheaf1_stalk_inl hf edgeO_Q1.1.1) x₁).1 = (monoA, some monoD) :=
    congrArg Subtype.val (eq_of_heq ((cast_heq _ _).trans (cast_heq _ _)))
  have hx₂ : (cast (monodromySheaf2_stalk_inl hf edgeO_Q1.1.1) x₂).1 = (monoA, some monoD) :=
    congrArg Subtype.val (eq_of_heq ((cast_heq _ _).trans (cast_heq _ _)))
  refine ⟨x₁, x₂, hx₁, hx₂, ?_⟩
  rw [h1, h2, hx₁, hx₂, swapEntry_ab_monoA_monoD, swapEntry_cd_monoA_monoD]
  intro h; injection h with h1' _; exact monoA_ne_monoB h1'.symm

private lemma isEmpty_globalSection_monoSheaf (choose1 : Bool) {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) : IsEmpty (monoSheaf choose1 hf).GlobalSection := by
  refine ⟨fun s ↦ ?_⟩
  let v (α : monodromyStratification.Stratum) : BirthDeathEntry monodromyComplex :=
    (cast (monoSheaf_stalk_inl choose1 hf α) (s.val (.inl α))).1
  have compat_right (e : SheafGraphEdge monodromyStratification) :
      (cast (monoSheaf_stalk_inr choose1 hf e) (s.val (.inr e))).1 = v e.1.2 :=
    (congrArg (fun u ↦ (cast (monoSheaf_stalk_inr choose1 hf e) u).1)
      (s.compat (sheafGraphCell_edge_right_le e))).trans
      (monoSheaf_restrict_right_val choose1 hf e _ _)
  have compat_left (e : SheafGraphEdge monodromyStratification) :
      v e.1.2 = (if stratumBoolPair e.1.1 = (false, false) ∧
        stratumBoolPair e.1.2 = (true, false) then swapEntry monoA monoB (v e.1.1)
      else if stratumBoolPair e.1.1 = (false, false) ∧
        stratumBoolPair e.1.2 = (false, true) then swapEntry monoC monoD (v e.1.1)
      else if stratumBoolPair e.1.1 = (false, false) ∧
        stratumBoolPair e.1.2 = (true, true) then
        (if choose1 then swapEntry monoA monoB else swapEntry monoC monoD) (v e.1.1)
      else v e.1.1) := by
    have hl := congrArg (fun u ↦ (cast (monoSheaf_stalk_inr choose1 hf e) u).1)
      (s.compat (sheafGraphCell_edge_left_le e))
    rw [compat_right e, monoSheaf_restrict_left_eval choose1 hf e _ _] at hl; exact hl
  have hQ1_Q2 : v stratumQ1 = v stratumQ2 := by
    have h1 := compat_left edgeA12_Q1; have h2 := compat_left edgeA12_Q2
    simp only [edgeA12_Q1, edgeA12_Q2, mkMonoEdge_fst, mkMonoEdge_snd, stratumBoolPair_eval,
      ↓reduceIte, Prod.mk.injEq, Bool.true_eq_false, false_and, Bool.false_eq_true] at h1 h2
    exact h1.trans h2.symm
  have hQ2_Q3 : v stratumQ2 = swapEntry monoA monoB (v stratumQ3) := by
    have h1 := compat_left edgeA23_Q2; have h2 := compat_left edgeA23_Q3
    simp only [edgeA23_Q2, edgeA23_Q3, mkMonoEdge_fst, mkMonoEdge_snd, stratumBoolPair_eval,
      ↓reduceIte, Prod.mk.injEq, and_self, Bool.false_eq_true, false_and, and_false] at h1 h2
    rw [h1, h2]
  have hQ3_Q4 : v stratumQ4 = swapEntry monoC monoD (v stratumQ3) := by
    have h1 := compat_left edgeA34_Q3; have h2 := compat_left edgeA34_Q4
    simp only [edgeA34_Q3, edgeA34_Q4, mkMonoEdge_fst, mkMonoEdge_snd, stratumBoolPair_eval,
      ↓reduceIte, Prod.mk.injEq, and_self, Bool.false_eq_true, false_and, and_false] at h1 h2
    rw [h2, h1]
  have hQ4_Q1 : v stratumQ4 = v stratumQ1 := by
    have h1 := compat_left edgeA14_Q4; have h2 := compat_left edgeA14_Q1
    simp only [edgeA14_Q4, edgeA14_Q1, mkMonoEdge_fst, mkMonoEdge_snd, stratumBoolPair_eval,
      Prod.mk.injEq, Bool.true_eq_false, false_and, Bool.false_eq_true] at h1 h2
    exact h1.trans h2.symm
  have hQ3_mem : v stratumQ3 ∈
      birthDeathTemplate (isFaceCompatibleOrder_monodromyIdx false false) 1 :=
    (birthDeathTemplate_congr _ (isFaceCompatibleOrder_monodromyIdx false false)
      (stratumIdx_stratumQ3 hf) 1) ▸
        (cast (monoSheaf_stalk_inl choose1 hf stratumQ3) (s.val (.inl stratumQ3))).2
  rw [birthDeathTemplate_monodromyIdx] at hQ3_mem
  simp only [↓reduceIte, and_self, Finset.mem_insert, Finset.mem_singleton] at hQ3_mem
  have hloop : swapEntry monoA monoB (v stratumQ3) = swapEntry monoC monoD (v stratumQ3) := by
    rw [← hQ2_Q3, ← hQ1_Q2, ← hQ4_Q1, hQ3_Q4]
  rcases hQ3_mem with h | h
  · rw [h, swapEntry_ab_monoA_monoD, swapEntry_cd_monoA_monoD] at hloop
    injection hloop with h1 _; exact monoA_ne_monoB h1.symm
  · rw [h, swapEntry_ab_monoB_monoC, swapEntry_cd_monoB_monoC] at hloop
    injection hloop with h1 _; exact monoA_ne_monoB h1

/-- `monodromySheaf1` has no global section. -/
theorem isEmpty_globalSection_monodromySheaf1 {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) : IsEmpty (monodromySheaf1 hf).GlobalSection :=
  isEmpty_globalSection_monoSheaf true hf

/-- `monodromySheaf2` has no global section. -/
theorem isEmpty_globalSection_monodromySheaf2 {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) : IsEmpty (monodromySheaf2 hf).GlobalSection :=
  isEmpty_globalSection_monoSheaf false hf

/-- Specialization of `isCompatibleCellularSheaf_monodromySheaf1` and
`isEmpty_globalSection_monodromySheaf1` to `monodromyFiltration 1`. -/
theorem monodromySheaf1_filtration1_spec :
    IsCompatibleCellularSheaf monodromyIdx0 isFaceCompatibleOrder_monodromyIdx0
      (monodromyFiltration 1) (isMonodromyFiltration_monodromyFiltration zero_lt_one).faceMonotone
      1 monodromyStratification
      (monodromySheaf1 (isMonodromyFiltration_monodromyFiltration zero_lt_one)) ∧
    IsEmpty (monodromySheaf1
      (isMonodromyFiltration_monodromyFiltration zero_lt_one)).GlobalSection :=
  ⟨isCompatibleCellularSheaf_monodromySheaf1 _, isEmpty_globalSection_monodromySheaf1 _⟩

/-- Specialization of `isCompatibleCellularSheaf_monodromySheaf2` and
`isEmpty_globalSection_monodromySheaf2` to `monodromyFiltration 1`. -/
theorem monodromySheaf2_filtration1_spec :
    IsCompatibleCellularSheaf monodromyIdx0 isFaceCompatibleOrder_monodromyIdx0
      (monodromyFiltration 1) (isMonodromyFiltration_monodromyFiltration zero_lt_one).faceMonotone
      1 monodromyStratification
      (monodromySheaf2 (isMonodromyFiltration_monodromyFiltration zero_lt_one)) ∧
    IsEmpty (monodromySheaf2
      (isMonodromyFiltration_monodromyFiltration zero_lt_one)).GlobalSection :=
  ⟨isCompatibleCellularSheaf_monodromySheaf2 _, isEmpty_globalSection_monodromySheaf2 _⟩

end MonodromySheaves

/-! ### 3. Refinement 3 Counterexample: Unreduced Chains Fail Lemma 6.3 -/

section RefinementThreeCounterexample

/-- Explicit unreduced transposition chain looping
`(true, false) → (false, false) → (false, true) → (true, true) → (true, false)` on
`e_{(A_{12}, Q_2)}`, transporting `(a, c) ↦ (b, d)`. -/
def badChain :
    TranspositionChain monodromyComplex (monodromyIdx true false) (monodromyIdx true false) :=
  TranspositionChain.step (isFaceCompatibleOrder_monodromyIdx true false)
    (isFaceCompatibleOrder_monodromyIdx false false)
    (isAdjacentTransposition_symm (isAdjacentTransposition_monodromyIdx_ab false))
    (TranspositionChain.step (isFaceCompatibleOrder_monodromyIdx false false)
      (isFaceCompatibleOrder_monodromyIdx false true)
      (isAdjacentTransposition_monodromyIdx_cd false)
      (TranspositionChain.step (isFaceCompatibleOrder_monodromyIdx false true)
        (isFaceCompatibleOrder_monodromyIdx true true)
        (isAdjacentTransposition_monodromyIdx_ab true)
        (TranspositionChain.step (isFaceCompatibleOrder_monodromyIdx true true)
          (isFaceCompatibleOrder_monodromyIdx true false)
          (isAdjacentTransposition_symm (isAdjacentTransposition_monodromyIdx_cd true))
          (TranspositionChain.refl _ (isFaceCompatibleOrder_monodromyIdx true false)))))

/-- `badChain` is not reduced because `idx_start = idx_end` has no inversions. -/
theorem not_isReducedTranspositionChain_badChain :
    ¬ IsReducedTranspositionChain (idx_start := monodromyIdx true false) badChain := by
  rw [badChain, isReducedTranspositionChain_step_iff]
  rintro ⟨⟨h1, h2⟩, _⟩; exact lt_asymm h1 h2

private lemma adjEquiv_ba_false_eq_swap (x) :
    (adjacentUpdateEquiv (isFaceCompatibleOrder_monodromyIdx true false)
      (isFaceCompatibleOrder_monodromyIdx false false)
      (isAdjacentTransposition_symm (isAdjacentTransposition_monodromyIdx_ab false)) 1 x).1 =
      swapEntry monoB monoA x.1 :=
  adjEquiv_eq_swap_of_witness _ _ _ (w := (monoA, some monoC))
    (by rw [birthDeathTemplate_monodromyIdx]; simp)
    (by rw [birthDeathTemplate_monodromyIdx]; simp [monoA_ne_monoB]) x

private lemma adjEquiv_dc_true_eq_id (x) :
    (adjacentUpdateEquiv (isFaceCompatibleOrder_monodromyIdx true true)
      (isFaceCompatibleOrder_monodromyIdx true false)
      (isAdjacentTransposition_symm (isAdjacentTransposition_monodromyIdx_cd true)) 1 x).1 =
      x.1 := by
  classical
  exact adjEquiv_eq_id_of_witness _ _ _ (w := (monoA, some monoC))
    (by rw [birthDeathTemplate_monodromyIdx]; simp)
    (by rw [birthDeathTemplate_monodromyIdx]
        simp [swapEntry_apply, Equiv.swap_apply_of_ne_of_ne monoA_ne_monoD monoA_ne_monoC,
          monoA_ne_monoB, monoC_ne_monoD.symm]) x

private lemma chainUpdateEquiv_badChain_monoA_monoC :
    (chainUpdateEquiv 1 badChain ⟨(monoA, some monoC), by
      change (monoA, some monoC) ∈
        birthDeathTemplate (isFaceCompatibleOrder_monodromyIdx true false) 1
      rw [birthDeathTemplate_monodromyIdx]; simp⟩).1 = (monoB, some monoD) := by
  rw [badChain, chainUpdateEquiv_step, chainUpdateEquiv_step, chainUpdateEquiv_step,
    chainUpdateEquiv_step, chainUpdateEquiv_refl, adjEquiv_dc_true_eq_id,
    adjEquiv_ab_true_eq_id, adjEquiv_cd_false_eq_swap, adjEquiv_ba_false_eq_swap]
  classical
  simp [swapEntry_apply, Equiv.swap_apply_of_ne_of_ne monoB_ne_monoC.symm monoA_ne_monoC.symm,
    Equiv.swap_apply_of_ne_of_ne monoB_ne_monoC monoB_ne_monoD]

/-- Edge transposition-chain assignment matching `monodromyChains1` except for `badChain` on
`e_{(A_{12}, Q_2)}`. -/
noncomputable def badChains {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ} (hf : IsMonodromyFiltration f)
    (e : SheafGraphEdge monodromyStratification) :
    TranspositionChain monodromyComplex
      (stratumIdx monodromyIdx0 f monodromyStratification e.1.1)
      (stratumIdx monodromyIdx0 f monodromyStratification e.1.2) := by
  classical
  exact if h : e = edgeA12_Q2 then
    castChain (by rw [h, edgeA12_Q2, mkMonoEdge_fst, stratumIdx_stratumA12 hf])
      (by rw [h, edgeA12_Q2, mkMonoEdge_snd, stratumIdx_stratumQ2 hf]) badChain
  else monodromyChains1 hf e

/-- Cellular sheaf built from `badChains` satisfying all non-reducedness clauses of Definition 6.1
while failing Lemma 6.3 on `e_{(A_{12}, Q_2)}`. -/
noncomputable def badSheaf {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ} (hf : IsMonodromyFiltration f) :
    SetCellularSheaf (SheafGraphCell monodromyStratification) :=
  mkCompatibleCellularSheafOfChains monodromyIdx0 isFaceCompatibleOrder_monodromyIdx0 f
    hf.faceMonotone 1 monodromyStratification (badChains hf)

@[simp] lemma badSheaf_stalk_inl {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) (α : monodromyStratification.Stratum) :
    (badSheaf hf).stalk (.inl α) =
      {e : BirthDeathEntry monodromyComplex //
        e ∈ birthDeathTemplate (isFaceCompatibleOrder_stratumIdx
          isFaceCompatibleOrder_monodromyIdx0 hf.faceMonotone α) 1} := by
  rw [badSheaf, mkCompatibleCellularSheafOfChains_stalk_inl]

@[simp] lemma badSheaf_stalk_inr {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) (e : SheafGraphEdge monodromyStratification) :
    (badSheaf hf).stalk (.inr e) =
      {x : BirthDeathEntry monodromyComplex //
        x ∈ birthDeathTemplate (isFaceCompatibleOrder_stratumIdx
          isFaceCompatibleOrder_monodromyIdx0 hf.faceMonotone e.1.2) 1} := by
  rw [badSheaf, mkCompatibleCellularSheafOfChains_stalk_inr]

/-- `badSheaf` satisfies every clause of `IsCompatibleCellularSheaf` (Definition 6.1) except
reducedness of the chain on `e_{(A_{12}, Q_2)}` (which holds on all other edges). -/
theorem badSheaf_satisfies_unreduced_clauses {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) :
    (∀ α : monodromyStratification.Stratum, (badSheaf hf).stalk (.inl α) =
      {e : BirthDeathEntry monodromyComplex //
        e ∈ birthDeathTemplate (isFaceCompatibleOrder_stratumIdx
          isFaceCompatibleOrder_monodromyIdx0 hf.faceMonotone α) 1}) ∧
    (∀ e : SheafGraphEdge monodromyStratification, (badSheaf hf).stalk (.inr e) =
      {x : BirthDeathEntry monodromyComplex //
        x ∈ birthDeathTemplate (isFaceCompatibleOrder_stratumIdx
          isFaceCompatibleOrder_monodromyIdx0 hf.faceMonotone e.1.2) 1}) ∧
    (∀ (e : SheafGraphEdge monodromyStratification)
        (h_right : (SheafGraphCell.inl e.1.2 : SheafGraphCell monodromyStratification) ≤ .inr e)
        (x : (badSheaf hf).stalk (.inl e.1.2)),
      HEq ((badSheaf hf).restrict h_right x) x) ∧
    (∀ (e : SheafGraphEdge monodromyStratification)
        (h_left : (SheafGraphCell.inl e.1.1 : SheafGraphCell monodromyStratification) ≤ .inr e),
      ∃ c : TranspositionChain monodromyComplex
          (stratumIdx monodromyIdx0 f monodromyStratification e.1.1)
          (stratumIdx monodromyIdx0 f monodromyStratification e.1.2),
        (e ≠ edgeA12_Q2 →
          IsReducedTranspositionChain
            (idx_start := stratumIdx monodromyIdx0 f monodromyStratification e.1.1) c) ∧
        ∀ (x : (badSheaf hf).stalk (.inl e.1.1))
          (x' : {x' : BirthDeathEntry monodromyComplex //
            x' ∈ birthDeathTemplate (isFaceCompatibleOrder_stratumIdx
              isFaceCompatibleOrder_monodromyIdx0 hf.faceMonotone e.1.1) 1}),
          HEq x x' → HEq ((badSheaf hf).restrict h_left x) (chainUpdateEquiv 1 c x')) := by
  refine ⟨badSheaf_stalk_inl hf, badSheaf_stalk_inr hf, fun e h_right x ↦ ?_, fun e h_left ↦ ?_⟩
  · revert x; rw [badSheaf]; intro x
    exact mkCompatibleCellularSheafOfChains_restrict_right_heq _ _ _ _ _ _ _ e h_right x
  · refine ⟨badChains hf e, fun hne ↦ ?_, fun x x' hx ↦ ?_⟩
    · rw [badChains]; split_ifs with he
      · exact (hne he).elim
      · exact isReduced_monodromyChains1 hf e
    · revert x; rw [badSheaf]; intro x hx
      exact mkCompatibleCellularSheafOfChains_restrict_left_heq _ _ _ _ _ _ _ e h_left x x' hx

/-- Refinement 3 counterexample to Lemma 6.3: without
`IsReducedTranspositionChain`, `badSheaf` fails edge value preservation on `e_{(A_{12}, Q_2)}` at
`p = (0, 1) ∈ A_{12}` and `(a, c)`. -/
theorem badSheaf_counterexample_lemma_f_edge {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f)
    (h_left : (SheafGraphCell.inl edgeA12_Q2.1.1 :
      SheafGraphCell monodromyStratification) ≤ .inr edgeA12_Q2) :
    ∃ x : (badSheaf hf).stalk (.inl edgeA12_Q2.1.1),
      ((0, 1) : ℝ × ℝ) ∈ edgeA12_Q2.1.1.1 ∧
      (cast (badSheaf_stalk_inl hf edgeA12_Q2.1.1) x).1 = (monoA, some monoC) ∧
      evalBirthDeathEntry (fun σ ↦ f σ (0, 1))
        (cast (badSheaf_stalk_inr hf edgeA12_Q2) ((badSheaf hf).restrict h_left x)).1 ≠
      evalBirthDeathEntry (fun σ ↦ f σ (0, 1))
        (cast (badSheaf_stalk_inl hf edgeA12_Q2.1.1) x).1 := by
  have hmem : (monoA, some monoC) ∈ birthDeathTemplate (isFaceCompatibleOrder_stratumIdx
      isFaceCompatibleOrder_monodromyIdx0 hf.faceMonotone edgeA12_Q2.1.1) 1 := by
    have hidx : stratumIdx monodromyIdx0 f monodromyStratification edgeA12_Q2.1.1 =
        monodromyIdx true false := by
      rw [edgeA12_Q2, mkMonoEdge_fst, stratumIdx_stratumA12 hf]
    rw [birthDeathTemplate_congr _ (isFaceCompatibleOrder_monodromyIdx true false) hidx 1,
      birthDeathTemplate_monodromyIdx]; simp
  let x' : {e : BirthDeathEntry monodromyComplex // e ∈ birthDeathTemplate
      (isFaceCompatibleOrder_stratumIdx isFaceCompatibleOrder_monodromyIdx0
        hf.faceMonotone edgeA12_Q2.1.1) 1} := ⟨(monoA, some monoC), hmem⟩
  let x : (badSheaf hf).stalk (.inl edgeA12_Q2.1.1) :=
    cast (badSheaf_stalk_inl hf edgeA12_Q2.1.1).symm x'
  have hx : (cast (badSheaf_stalk_inl hf edgeA12_Q2.1.1) x).1 = (monoA, some monoC) :=
    congrArg Subtype.val (eq_of_heq ((cast_heq _ _).trans (cast_heq _ _)))
  have hchain : badChains hf edgeA12_Q2 =
      castChain (by rw [edgeA12_Q2, mkMonoEdge_fst, stratumIdx_stratumA12 hf])
        (by rw [edgeA12_Q2, mkMonoEdge_snd, stratumIdx_stratumQ2 hf]) badChain := by
    rw [badChains]; split_ifs with h <;> [rfl; exact absurd rfl h]
  have hres : (cast (badSheaf_stalk_inr hf edgeA12_Q2) ((badSheaf hf).restrict h_left x)).1 =
      (monoB, some monoD) := by
    have hr := cast_restrict_left_val_of_eq hf (by rw [badSheaf]) edgeA12_Q2 h_left
      (badSheaf_stalk_inl hf edgeA12_Q2.1.1) (badSheaf_stalk_inr hf edgeA12_Q2) x
    rw [hr, hchain, chainUpdateEquiv_castChain]
    exact Eq.trans (congrArg (fun u ↦ (chainUpdateEquiv 1 badChain u).1) (Subtype.ext hx))
      chainUpdateEquiv_badChain_monoA_monoC
  refine ⟨x, by rw [edgeA12_Q2, mkMonoEdge_fst]; simp, hx, ?_⟩
  rw [hres, hx, evalBirthDeathEntry_some, evalBirthDeathEntry_some]
  intro h
  have h1 : f monoB.1 (0, 1) = f monoA.1 (0, 1) := by
    simpa [EReal.coe_eq_coe_iff] using congrArg Prod.fst h
  exact (ne_of_lt (hf.b_lt_a_of_pos (zero_lt_one : (0 : ℝ) < 1))) h1

/-- Consequently, `badSheaf` is not a compatible cellular sheaf (`IsCompatibleCellularSheaf`). -/
theorem not_isCompatibleCellularSheaf_badSheaf {f : Finset (Fin 4) → (ℝ × ℝ) → ℝ}
    (hf : IsMonodromyFiltration f) :
    ¬ IsCompatibleCellularSheaf monodromyIdx0 isFaceCompatibleOrder_monodromyIdx0 f
      hf.faceMonotone 1 monodromyStratification (badSheaf hf) := by
  intro hF
  obtain ⟨x, hp, _, hne⟩ :=
    badSheaf_counterexample_lemma_f_edge hf (sheafGraphCell_edge_left_le edgeA12_Q2)
  exact hne (evalBirthDeathEntry_compatibleSheaf_edge hf.continuous
    (simplexOrder_const_of_isMonodromyFiltration hf) hF edgeA12_Q2
    (sheafGraphCell_edge_left_le edgeA12_Q2) hp x)

/-- Concrete specialization of the Refinement 3 counterexample to `monodromyFiltration 1`. -/
theorem badSheaf_filtration1_counterexample :
    ∃ x : (badSheaf (isMonodromyFiltration_monodromyFiltration zero_lt_one)).stalk
        (.inl edgeA12_Q2.1.1),
      ((0, 1) : ℝ × ℝ) ∈ edgeA12_Q2.1.1.1 ∧
      evalBirthDeathEntry (fun σ ↦ monodromyFiltration 1 σ (0, 1))
        (cast (badSheaf_stalk_inr (isMonodromyFiltration_monodromyFiltration zero_lt_one)
          edgeA12_Q2) ((badSheaf (isMonodromyFiltration_monodromyFiltration zero_lt_one)).restrict
            (sheafGraphCell_edge_left_le edgeA12_Q2) x)).1 ≠
      evalBirthDeathEntry (fun σ ↦ monodromyFiltration 1 σ (0, 1))
        (cast (badSheaf_stalk_inl (isMonodromyFiltration_monodromyFiltration zero_lt_one)
          edgeA12_Q2.1.1) x).1 := by
  obtain ⟨x, hp, _, hne⟩ :=
    badSheaf_counterexample_lemma_f_edge (isMonodromyFiltration_monodromyFiltration zero_lt_one)
      (sheafGraphCell_edge_left_le edgeA12_Q2)
  exact ⟨x, hp, hne⟩

end RefinementThreeCounterexample

end Papers.arxiv_2210_05124

end
