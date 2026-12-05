module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christo Kurisummoottil Thomas, Walid Saad,
   "Neuro-Symbolic Causal Reasoning Meets Signaling Game for Emergent Semantic Communications",
   arXiv:2210.12040 (v1), https://arxiv.org/abs/2210.12040. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2210_12040.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Syntax Categories, Semantic Categories, Semantic Information, and Similarity

Formalization of Section III.B and Appendix B of Thomas and Saad (`arXiv:2210.12040v1`):
1. Deductive logic conjunctions `deductiveLogic` and chain-like rule composition `chainLikeRule`
   (`main.tex:468-476`).
2. Syntax preorder category `syntaxPreorderCat` over `unitIntervalSMC`, semantic copresheaf
   category `semanticCategory`, co-Yoneda embedding `syntaxToSemanticFunctor`, and Lemma 1
   (`lemma1_semanticCat_isFullyFaithful`, `lemma1_coYoneda_hom_eq`,
   `lemma1_semanticCat_hom_representable`, `lemma1_opCopresheafCat_hom`,
   `lemma1_opCopresheafCat_hom_mem_Icc`, `main.tex:484-489`, Appendix B `main.tex:1080-1102`),
   together with formal refutations of Appendix B's candidate hom formulas Eq. `eq_morph_enrfunc`
   (`appendixB_eq_morph_enrfunc_exceeds_one`, `appendixB_eq_morph_enrfunc_not_enriched`,
   `main.tex:1096-1100`) and the sum-hom formula (`appendixB_sum_hom_not_enriched`,
   `appendixB_sum_hom_exceeds_one`, `main.tex:1103-1107`).
3. Lemma 2 on pointwise and expected semantic information (`pointwiseSemanticInfo_eq_zero_of_eq`,
   `semanticInfo_eq_sum_representableCopresheaf_mul_pointwise`, `semanticInfo_eq_discreteKLDiv`,
   `semanticInfo_nonneg`, `semanticInfo_eq_zero_of_eq`, `semanticInfo_eq_zero_iff`,
   `expectedSpeakerSemanticInfo_eq_sum_discreteKLDiv`, `expectedSpeakerSemanticInfo_nonneg`,
   `main.tex:496-534`, Eqs. (4)-(5)).
4. Corollary 1 on the semantic similarity metric (`semanticSimilarity_nonneg`,
   `semanticSimilarity_symm`, `semanticSimilarity_le_one`, `semanticSimilarity_eq_one_of_eq`,
   `semanticSimilarity_eq_one_iff_of_copresheafSupport`, `semanticSimilarity_eq_zero_of_disjoint`,
   `main.tex:545-552`, Eq. (7)).

## Source correspondence

- `main.tex` (`arXiv:2210.12040v1`): Section III.B
  (`main.tex:464-563`) and Appendix B (`main.tex:1076-1108`).
-/

public section

open scoped BigOperators unitInterval

namespace Papers.arxiv_2210_12040

open CategoryTheory.PosetEnriched InformationTheory ProbabilityTheory

/-! ### 1. Deductive Logic and Chain-Like Rules -/

section LogicAndChains

/-- Conjunction of `N` relational propositions `r 0 ∧ ... ∧ r (N - 1)`. -/
def deductiveLogic {N : ℕ} (r : Fin N → Prop) : Prop :=
  ∀ i : Fin N, r i

/-- Definitional equality for `deductiveLogic`. -/
lemma deductiveLogic_def {N : ℕ} (r : Fin N → Prop) :
    deductiveLogic r = ∀ i : Fin N, r i := by
  rfl

/-- Characterization of `deductiveLogic` as universal conjunction over `Fin N`. -/
@[simp] theorem deductiveLogic_iff {N : ℕ} (r : Fin N → Prop) :
    deductiveLogic r ↔ ∀ i : Fin N, r i := by
  rfl

/-- An empty deductive logic conjunction holds trivially. -/
theorem deductiveLogic_zero (r : Fin 0 → Prop) : deductiveLogic r :=
  fun i ↦ Fin.elim0 i

/-- Splitting a deductive logic conjunction on `Fin (M + N)` into prefix and suffix parts. -/
theorem deductiveLogic_add {M N : ℕ} (r : Fin (M + N) → Prop) :
    deductiveLogic r ↔
      deductiveLogic (fun i : Fin M ↦ r (i.castAdd N)) ∧
      deductiveLogic (fun j : Fin N ↦ r (j.natAdd M)) := by
  simp only [deductiveLogic_iff]
  constructor
  · intro h
    exact ⟨fun i ↦ h (i.castAdd N), fun j ↦ h (j.natAdd M)⟩
  · rintro ⟨h₁, h₂⟩ k
    refine Fin.addCases ?_ ?_ k
    · exact h₁
    · exact h₂

/-- Deductive logic on a concatenated tuple `Fin.append r₁ r₂`. -/
theorem deductiveLogic_append {M N : ℕ} (r₁ : Fin M → Prop) (r₂ : Fin N → Prop) :
    deductiveLogic (Fin.append r₁ r₂) ↔ deductiveLogic r₁ ∧ deductiveLogic r₂ := by
  rw [deductiveLogic_add]
  simp only [Fin.append_left, Fin.append_right]

/-- Associativity of splitting a deductive logic conjunction over `M + N + K` into three parts. -/
theorem deductiveLogic_add_assoc {M N K : ℕ} (r : Fin (M + N + K) → Prop) :
    (deductiveLogic (fun i : Fin (M + N) ↦ r (i.castAdd K)) ∧
      deductiveLogic (fun k : Fin K ↦ r (k.natAdd (M + N)))) ↔
    (deductiveLogic (fun i : Fin M ↦ r ((i.castAdd N).castAdd K)) ∧
      deductiveLogic (fun j : Fin N ↦ r ((j.natAdd M).castAdd K)) ∧
      deductiveLogic (fun k : Fin K ↦ r (k.natAdd (M + N)))) := by
  rw [deductiveLogic_add (fun i : Fin (M + N) ↦ r (i.castAdd K)), and_assoc]

/-- Chain-like rule holding when consecutive entity pairs `(e i, e (i + 1))` satisfy `Rel`
under relation label `r i` for all `i : Fin N`. -/
def chainLikeRule {W R : Type*} {N : ℕ} (Rel : W → R → W → Prop)
    (r : Fin N → R) (e : Fin (N + 1) → W) : Prop :=
  ∀ i : Fin N, Rel (e i.castSucc) (r i) (e i.succ)

/-- Definitional equality for `chainLikeRule`. -/
lemma chainLikeRule_def {W R : Type*} {N : ℕ} (Rel : W → R → W → Prop)
    (r : Fin N → R) (e : Fin (N + 1) → W) :
    chainLikeRule Rel r e = ∀ i : Fin N, Rel (e i.castSucc) (r i) (e i.succ) := by
  rfl

/-- Characterization of `chainLikeRule` as conjunction over steps `Fin N`. -/
@[simp] theorem chainLikeRule_iff {W R : Type*} {N : ℕ} (Rel : W → R → W → Prop)
    (r : Fin N → R) (e : Fin (N + 1) → W) :
    chainLikeRule Rel r e ↔ ∀ i : Fin N, Rel (e i.castSucc) (r i) (e i.succ) := by
  rfl

/-- Equivalence between `chainLikeRule` and `deductiveLogic` on the step predicates. -/
theorem chainLikeRule_eq_deductiveLogic {W R : Type*} {N : ℕ} (Rel : W → R → W → Prop)
    (r : Fin N → R) (e : Fin (N + 1) → W) :
    chainLikeRule Rel r e ↔
      deductiveLogic (fun i : Fin N ↦ Rel (e i.castSucc) (r i) (e i.succ)) := by
  rfl

/-- A zero-step chain-like rule holds trivially. -/
theorem chainLikeRule_zero {W R : Type*} (Rel : W → R → W → Prop)
    (r : Fin 0 → R) (e : Fin 1 → W) :
    chainLikeRule Rel r e :=
  fun i ↦ Fin.elim0 i

/-- A one-step chain-like rule reduces to a single relational triplet. -/
theorem chainLikeRule_one {W R : Type*} (Rel : W → R → W → Prop)
    (r : Fin 1 → R) (e : Fin 2 → W) :
    chainLikeRule Rel r e ↔ Rel (e 0) (r 0) (e 1) := by
  simp only [chainLikeRule_iff, Fin.forall_fin_one]
  rfl

/-- Glued vertex sequence for composing a chain of length `M` with a chain of length `N`. -/
def chainVertices {W : Type*} {M N : ℕ}
    (e₁ : Fin (M + 1) → W) (e₂ : Fin (N + 1) → W) : Fin (M + N + 1) → W :=
  fun k ↦ if hk : k.val ≤ M then e₁ ⟨k.val, Nat.lt_succ_of_le hk⟩ else e₂ ⟨k.val - M, by omega⟩

/-- Definitional equality for `chainVertices`. -/
lemma chainVertices_def {W : Type*} {M N : ℕ}
    (e₁ : Fin (M + 1) → W) (e₂ : Fin (N + 1) → W) :
    chainVertices e₁ e₂ = fun k ↦
      if hk : k.val ≤ M then e₁ ⟨k.val, Nat.lt_succ_of_le hk⟩ else e₂ ⟨k.val - M, by omega⟩ := by
  rfl

/-- Prefix vertices of `chainVertices e₁ e₂` recover `e₁`. -/
@[simp] theorem chainVertices_castLE {W : Type*} {M N : ℕ}
    (e₁ : Fin (M + 1) → W) (e₂ : Fin (N + 1) → W) (k : Fin (M + 1)) :
    chainVertices e₁ e₂ (Fin.castLE (by omega) k) = e₁ k := by
  rw [chainVertices_def]
  have hk : (Fin.castLE (by omega : M + 1 ≤ M + N + 1) k).val ≤ M := by
    simpa using Nat.le_of_lt_succ k.isLt
  dsimp only
  split_ifs
  · congr 1
  · contradiction

/-- Suffix vertices of `chainVertices e₁ e₂` recover `e₂` when the endpoints match. -/
theorem chainVertices_natAdd {W : Type*} {M N : ℕ}
    (e₁ : Fin (M + 1) → W) (e₂ : Fin (N + 1) → W) (hmid : e₁ (Fin.last M) = e₂ 0)
    (k : Fin (N + 1)) :
    chainVertices e₁ e₂ (k.natAdd M) = e₂ k := by
  rw [chainVertices_def]
  dsimp only
  split_ifs with hk
  · have hk0 : k = 0 := Fin.ext (by simp at hk; omega)
    subst hk0
    simpa [Fin.last] using hmid
  · congr 1
    ext
    simp

/-- Splitting a chain-like rule of length `M + N` into its prefix of length `M` and suffix of
length `N`. -/
theorem chainLikeRule_add {W R : Type*} {M N : ℕ} (Rel : W → R → W → Prop)
    (r : Fin (M + N) → R) (e : Fin (M + N + 1) → W) :
    chainLikeRule Rel r e ↔
      chainLikeRule Rel (fun i : Fin M ↦ r (i.castAdd N))
        (fun k : Fin (M + 1) ↦ e (Fin.castLE (by omega) k)) ∧
      chainLikeRule Rel (fun j : Fin N ↦ r (j.natAdd M))
        (fun k : Fin (N + 1) ↦ e (k.natAdd M)) := by
  rw [chainLikeRule_eq_deductiveLogic, deductiveLogic_add]
  refine and_congr ?_ ?_
  · refine forall_congr' fun i ↦ ?_
    have h₁ : (Fin.castLE (by omega : M + 1 ≤ M + N + 1) i.castSucc) = (i.castAdd N).castSucc :=
      Fin.ext rfl
    have h₂ : (Fin.castLE (by omega : M + 1 ≤ M + N + 1) i.succ) = (i.castAdd N).succ :=
      Fin.ext rfl
    dsimp only
    rw [h₁, h₂]
  · refine forall_congr' fun j ↦ ?_
    have h₁ : (j.castSucc.natAdd M : Fin (M + N + 1)) = (j.natAdd M).castSucc := Fin.ext rfl
    have h₂ : (j.succ.natAdd M : Fin (M + N + 1)) = (j.natAdd M).succ := by
      ext; simp [Nat.add_assoc]
    dsimp only
    rw [h₁, h₂]

/-- Prefix-suffix composition for chain-like rules with matching shared midpoint
`e₁ (Fin.last M) = e₂ 0`. -/
theorem chainLikeRule_append {W R : Type*} {M N : ℕ} (Rel : W → R → W → Prop)
    (r₁ : Fin M → R) (r₂ : Fin N → R) (e₁ : Fin (M + 1) → W) (e₂ : Fin (N + 1) → W)
    (hmid : e₁ (Fin.last M) = e₂ 0) :
    chainLikeRule Rel (Fin.append r₁ r₂) (chainVertices e₁ e₂) ↔
      chainLikeRule Rel r₁ e₁ ∧ chainLikeRule Rel r₂ e₂ := by
  rw [chainLikeRule_add]
  refine and_congr ?_ ?_
  · refine forall_congr' fun i ↦ ?_
    dsimp only
    rw [Fin.append_left, chainVertices_castLE, chainVertices_castLE]
  · refine forall_congr' fun j ↦ ?_
    dsimp only
    rw [Fin.append_right, chainVertices_natAdd e₁ e₂ hmid, chainVertices_natAdd e₁ e₂ hmid]

/-- Associativity of gluing vertex sequences along matched endpoints. -/
theorem chainVertices_assoc {W : Type*} {M N K : ℕ}
    (e₁ : Fin (M + 1) → W) (e₂ : Fin (N + 1) → W) (e₃ : Fin (K + 1) → W)
    (k : Fin (M + N + K + 1)) :
    chainVertices (chainVertices e₁ e₂) e₃ k =
      chainVertices e₁ (chainVertices e₂ e₃) (Fin.cast (by omega) k) := by
  simp only [chainVertices_def, Fin.val_cast]
  split_ifs <;> try omega
  all_goals (congr 1; first | done | exact Fin.ext (by dsimp only; omega))

/-- Associativity of splitting a chain-like rule over `M + N + K` into three subchains. -/
theorem chainLikeRule_assoc {W R : Type*} {M N K : ℕ} (Rel : W → R → W → Prop)
    (r : Fin (M + N + K) → R) (e : Fin (M + N + K + 1) → W) :
    (chainLikeRule Rel (fun i : Fin (M + N) ↦ r (i.castAdd K))
        (fun k : Fin (M + N + 1) ↦ e (Fin.castLE (by omega) k)) ∧
      chainLikeRule Rel (fun k : Fin K ↦ r (k.natAdd (M + N)))
        (fun k : Fin (K + 1) ↦ e (k.natAdd (M + N)))) ↔
    (chainLikeRule Rel (fun i : Fin M ↦ r ((i.castAdd N).castAdd K))
        (fun k : Fin (M + 1) ↦ e (Fin.castLE (by omega) k)) ∧
      chainLikeRule Rel (fun j : Fin N ↦ r ((j.natAdd M).castAdd K))
        (fun k : Fin (N + 1) ↦ e ((k.natAdd M).castLE (by omega))) ∧
      chainLikeRule Rel (fun k : Fin K ↦ r (k.natAdd (M + N)))
        (fun k : Fin (K + 1) ↦ e (k.natAdd (M + N)))) := by
  rw [chainLikeRule_add Rel (fun i : Fin (M + N) ↦ r (i.castAdd K))
    (fun k : Fin (M + N + 1) ↦ e (Fin.castLE (by omega) k)), and_assoc]
  rfl

end LogicAndChains

/-! ### 2. Lemma 1: Syntax Category, Semantic Category, and Appendix B Refutation -/

section SemanticCategory

/-- The `[0, 1]`-enriched syntax preorder category `mL` induced by a preorder `W` and a
submultiplicative self-normalized transition map `h : W → W → unitInterval`. -/
@[expose] noncomputable def syntaxPreorderCat {W : Type*} [Preorder W]
    (h : W → W → unitInterval) (h_refl : ∀ x : W, h x x = 1)
    (h_trans : ∀ {x y z : W}, x ≤ y → y ≤ z → h x y * h y z ≤ h x z) :
    PCat unitIntervalSMC.toSymMonPoset where
  Ob := W
  hom x y := by classical exact if x ≤ y then h x y else 0
  comp_le x y z := by
    classical
    rw [unitIntervalSMC_tensor]
    split_ifs with hxy hyz hxz
    · exact h_trans hxy hyz
    · exact absurd (hxy.trans hyz) hxz
    all_goals simp
  id_le x := by
    classical
    rw [unitIntervalSMC_unit]
    simp [h_refl x]

/-- Object type of `syntaxPreorderCat` is `W`. -/
@[simp] theorem syntaxPreorderCat_Ob {W : Type*} [Preorder W] (h : W → W → unitInterval)
    (h_refl : ∀ x : W, h x x = 1)
    (h_trans : ∀ {x y z : W}, x ≤ y → y ≤ z → h x y * h y z ≤ h x z) :
    (syntaxPreorderCat h h_refl h_trans).Ob = W := rfl

/-- Hom-object of `syntaxPreorderCat` when `x ≤ y`. -/
@[simp] theorem syntaxPreorderCat_hom_of_le {W : Type*} [Preorder W]
    (h : W → W → unitInterval) (h_refl : ∀ x : W, h x x = 1)
    (h_trans : ∀ {x y z : W}, x ≤ y → y ≤ z → h x y * h y z ≤ h x z)
    {x y : W} (hxy : x ≤ y) :
    (syntaxPreorderCat h h_refl h_trans).hom x y = h x y := by
  classical
  change (if x ≤ y then h x y else 0) = h x y
  simp [hxy]

/-- Hom-object of `syntaxPreorderCat` when `¬ x ≤ y`. -/
@[simp] theorem syntaxPreorderCat_hom_of_not_le {W : Type*} [Preorder W]
    (h : W → W → unitInterval) (h_refl : ∀ x : W, h x x = 1)
    (h_trans : ∀ {x y z : W}, x ≤ y → y ≤ z → h x y * h y z ≤ h x z)
    {x y : W} (hxy : ¬ x ≤ y) :
    (syntaxPreorderCat h h_refl h_trans).hom x y = 0 := by
  classical
  change (if x ≤ y then h x y else 0) = 0
  simp [hxy]

/-- Real coercion of `(syntaxPreorderCat h ...).hom x y` agrees with
`representableCopresheafFun`. -/
@[simp] theorem syntaxPreorderCat_hom_coe {W : Type*} [Preorder W] [DecidableLE W]
    (h : W → W → unitInterval) (h_refl : ∀ x : W, h x x = 1)
    (h_trans : ∀ {x y z : W}, x ≤ y → y ≤ z → h x y * h y z ≤ h x z) (x y : W) :
    (((syntaxPreorderCat h h_refl h_trans).hom x y : unitInterval) : ℝ) =
      representableCopresheafFun (· ≤ ·) (fun a b ↦ (h a b : ℝ)) x y := by
  rw [representableCopresheafFun_apply]
  by_cases hxy : x ≤ y <;> simp [hxy]

/-- The representable co-Yoneda copresheaf on `syntaxPreorderCat` coincides on `ℝ`-values with
`representableCopresheafFun`. -/
theorem syntaxPreorderCat_coYonedaObj_coe {W : Type*} [Preorder W] [DecidableLE W]
    (h : W → W → unitInterval) (h_refl : ∀ x : W, h x x = 1)
    (h_trans : ∀ {x y z : W}, x ≤ y → y ≤ z → h x y * h y z ≤ h x z) (x y : W) :
    Subtype.val
        ((coYonedaObj unitIntervalSMC (syntaxPreorderCat h h_refl h_trans) x).obj y) =
      representableCopresheafFun (· ≤ ·) (fun a b ↦ (h a b : ℝ)) x y := by
  have hc := coYonedaObj_obj unitIntervalSMC (syntaxPreorderCat h h_refl h_trans) x y
  rw [hc]
  exact syntaxPreorderCat_hom_coe h h_refl h_trans x y

/-- The `[0, 1]`-enriched semantic category `opCopresheafCat unitIntervalSMC mL` of copresheaves
over a `[0, 1]`-enriched syntax category `mL`. -/
noncomputable abbrev semanticCategory (mL : PCat unitIntervalSMC.toSymMonPoset) :
    PCat unitIntervalSMC.toSymMonPoset :=
  opCopresheafCat unitIntervalSMC mL

/-- The enriched co-Yoneda functor `mL → semanticCategory mL` mapping each syntactic object `x`
to its representable copresheaf `h^x`. -/
noncomputable def syntaxToSemanticFunctor (mL : PCat unitIntervalSMC.toSymMonPoset) :
    PFunctor mL (semanticCategory mL) :=
  coYoneda unitIntervalSMC mL

/-- Definitional equality for `syntaxToSemanticFunctor`. -/
lemma syntaxToSemanticFunctor_def (mL : PCat unitIntervalSMC.toSymMonPoset) :
    syntaxToSemanticFunctor mL = coYoneda unitIntervalSMC mL := by
  rfl

/-- Evaluation of `syntaxToSemanticFunctor` on objects. -/
@[simp] theorem syntaxToSemanticFunctor_obj (mL : PCat unitIntervalSMC.toSymMonPoset)
    (a : mL.Ob) :
    (syntaxToSemanticFunctor mL).obj a = coYonedaObj unitIntervalSMC mL a := by
  rw [syntaxToSemanticFunctor_def, coYoneda_obj]

/-- Lemma 1 (fully faithful co-Yoneda embedding): `syntaxToSemanticFunctor` embeds `mL` fully
faithfully into the `[0, 1]`-enriched category `semanticCategory mL` of copresheaves. -/
theorem lemma1_semanticCat_isFullyFaithful (mL : PCat unitIntervalSMC.toSymMonPoset) :
    (syntaxToSemanticFunctor mL).IsFullyFaithful := by
  rw [syntaxToSemanticFunctor_def]
  exact coYoneda_isFullyFaithful unitIntervalSMC mL

/-- Lemma 1 (enriched co-Yoneda identity): for any copresheaf `Q` and object `a`, the hom-object
in `semanticCategory mL` from `Q` to `h^a` equals `Q.obj a`. -/
theorem lemma1_coYoneda_hom_eq (mL : PCat unitIntervalSMC.toSymMonPoset)
    (a : mL.Ob) (Q : Copresheaf unitIntervalSMC mL) :
    (semanticCategory mL).hom Q ((syntaxToSemanticFunctor mL).obj a) = Q.obj a := by
  rw [syntaxToSemanticFunctor_obj]
  exact coYoneda_hom_eq unitIntervalSMC mL a Q

/-- Lemma 1 (hom-objects between representables): for any `a b : mL.Ob`, the hom-object in
`semanticCategory mL` from `h^b` to `h^a` equals `mL.hom b a`. -/
theorem lemma1_semanticCat_hom_representable (mL : PCat unitIntervalSMC.toSymMonPoset)
    (a b : mL.Ob) :
    (semanticCategory mL).hom ((syntaxToSemanticFunctor mL).obj b)
      ((syntaxToSemanticFunctor mL).obj a) = mL.hom b a := by
  refine (lemma1_coYoneda_hom_eq mL a ((syntaxToSemanticFunctor mL).obj b)).trans ?_
  rw [syntaxToSemanticFunctor_obj]
  exact coYonedaObj_obj unitIntervalSMC mL b a

/-- Helper relating `iInf` in `unitInterval` to `iInf` in `ℝ` over a nonempty index type. -/
private lemma unitInterval_coe_iInf {ι : Type*} [Nonempty ι] (f : ι → unitInterval) :
    ((⨅ i, f i : unitInterval) : ℝ) = ⨅ i, (f i : ℝ) := by
  refine le_antisymm ?_ ?_
  · exact le_ciInf fun i ↦ Subtype.coe_le_coe.mpr (iInf_le f i)
  · have hbdd : BddBelow (Set.range fun i : ι ↦ (f i : ℝ)) :=
      ⟨0, fun _ ⟨i, hi⟩ ↦ hi ▸ unitInterval.nonneg (f i)⟩
    have hge0 : 0 ≤ ⨅ i, (f i : ℝ) := le_ciInf fun i ↦ unitInterval.nonneg (f i)
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have hle1 : (⨅ i, (f i : ℝ)) ≤ 1 :=
      (ciInf_le hbdd i₀).trans (unitInterval.le_one (f i₀))
    let r : unitInterval := ⟨⨅ i, (f i : ℝ), hge0, hle1⟩
    change (r : ℝ) ≤ ((⨅ i, f i : unitInterval) : ℝ)
    exact Subtype.coe_le_coe.mpr (le_iInf fun i ↦ Subtype.coe_le_coe.mpr (ciInf_le hbdd i))

/-- Explicit real-valued infimum formula for the enriched hom-object between copresheaves in
`semanticCategory mL` when `mL.Ob` is nonempty. -/
theorem lemma1_opCopresheafCat_hom (mL : PCat unitIntervalSMC.toSymMonPoset) [Nonempty mL.Ob]
    (Q R : Copresheaf unitIntervalSMC mL) :
    (((semanticCategory mL).hom Q R : unitInterval) : ℝ) =
      ⨅ a : mL.Ob,
        let r : unitInterval := R.obj a
        let q : unitInterval := Q.obj a
        if r ≤ q then (1 : ℝ) else (q : ℝ) / (r : ℝ) := by
  rw [opCopresheafCat_hom, unitInterval_coe_iInf]
  congr 1
  ext a
  exact unitIntervalSMC_ihom_coe (R.obj a) (Q.obj a)

/-- For any nonempty `[0, 1]`-enriched category `mL` and copresheaves `Q, R`, the enriched
hom-object `(semanticCategory mL).hom Q R` and its infimum formula in `lemma1_opCopresheafCat_hom`
always lie in `[0, 1]`. -/
theorem lemma1_opCopresheafCat_hom_mem_Icc
    (mL : PCat unitIntervalSMC.toSymMonPoset) [Nonempty mL.Ob]
    (Q R : Copresheaf unitIntervalSMC mL) :
    (((semanticCategory mL).hom Q R : unitInterval) : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧
      (⨅ a : mL.Ob,
        let r : unitInterval := R.obj a
        let q : unitInterval := Q.obj a
        if r ≤ q then (1 : ℝ) else (q : ℝ) / (r : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := by
  have hmem : (((semanticCategory mL).hom Q R : unitInterval) : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨unitInterval.nonneg _, unitInterval.le_one _⟩
  exact ⟨hmem, (lemma1_opCopresheafCat_hom mL Q R) ▸ hmem⟩

/-- On `syntaxPreorderCat`, the object assignment `syntaxToSemanticFunctor` is injective. -/
theorem lemma1_syntaxToSemantic_injective {W : Type*} [PartialOrder W]
    (h : W → W → unitInterval) (h_refl : ∀ x : W, h x x = 1)
    (h_trans : ∀ {x y z : W}, x ≤ y → y ≤ z → h x y * h y z ≤ h x z) :
    Function.Injective (syntaxToSemanticFunctor (syntaxPreorderCat h h_refl h_trans)).obj := by
  intro a b hab
  let a' : W := a
  let b' : W := b
  have h1 : (syntaxPreorderCat h h_refl h_trans).hom a' a' =
      (syntaxPreorderCat h h_refl h_trans).hom b' a' := by
    have := congrArg (fun Q : Copresheaf unitIntervalSMC (syntaxPreorderCat h h_refl h_trans) ↦
      Q.obj a) hab
    rw [syntaxToSemanticFunctor_obj, syntaxToSemanticFunctor_obj,
      coYonedaObj_obj, coYonedaObj_obj] at this
    exact this
  have h2 : (syntaxPreorderCat h h_refl h_trans).hom b' b' =
      (syntaxPreorderCat h h_refl h_trans).hom a' b' := by
    have := congrArg (fun Q : Copresheaf unitIntervalSMC (syntaxPreorderCat h h_refl h_trans) ↦
      Q.obj b) hab
    rw [syntaxToSemanticFunctor_obj, syntaxToSemanticFunctor_obj,
      coYonedaObj_obj, coYonedaObj_obj] at this
    exact this.symm
  have hba : b' ≤ a' := by
    by_contra hnot
    rw [syntaxPreorderCat_hom_of_le h h_refl h_trans (le_refl a'),
      syntaxPreorderCat_hom_of_not_le h h_refl h_trans hnot, h_refl a'] at h1
    exact one_ne_zero h1
  have hab_le : a' ≤ b' := by
    by_contra hnot
    rw [syntaxPreorderCat_hom_of_le h h_refl h_trans (le_refl b'),
      syntaxPreorderCat_hom_of_not_le h h_refl h_trans hnot, h_refl b'] at h2
    exact one_ne_zero h2
  change a' = b'
  exact le_antisymm hab_le hba

/-- Candidate sum-hom formula `∑ d ∈ H y, h x d` from Appendix B (`main.tex:1104`). -/
def appendixBSumHom {W : Type*} (H : W → Finset W) (h : W → W → ℝ) (x y : W) : ℝ :=
  ∑ d ∈ H y, h x d

/-- Definitional equality for `appendixBSumHom`. -/
lemma appendixBSumHom_def {W : Type*} (H : W → Finset W) (h : W → W → ℝ) (x y : W) :
    appendixBSumHom H h x y = ∑ d ∈ H y, h x d := by
  rfl

/-- Evaluation lemma for `appendixBSumHom`. -/
@[simp] lemma appendixBSumHom_apply {W : Type*} (H : W → Finset W) (h : W → W → ℝ) (x y : W) :
    appendixBSumHom H h x y = ∑ d ∈ H y, h x d := by
  rfl

/-- Helper rewriting a finite-set sum as a `Finset.univ` conditional sum. -/
private lemma sum_finset_eq_univ_ite {α : Type*} [Fintype α] [DecidableEq α]
    (s : Finset α) (f : α → ℝ) :
    ∑ d ∈ s, f d = ∑ d, if d ∈ s then f d else 0 := by
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- Refutation of Appendix B's sum-hom formula (`main.tex:1103-1107`): there exists a valid
3-state syntactic transition kernel `h` whose rows are probability distributions supported on
`{y | x ≤ y}` and submultiplicative on chains `x ≤ y ≤ z` (and with `sumHom x x = 1`), yet
`appendixBSumHom` violates both `[0, 1]`-enriched composition and the multiplicative identity
claimed at `main.tex:1106`. -/
theorem appendixB_sum_hom_not_enriched :
    ∃ h : Fin 3 → Fin 3 → ℝ,
      (∀ x, IsProbDist (h x)) ∧
      (∀ x y, ¬ x ≤ y → h x y = 0) ∧
      (∀ x y z, x ≤ y → y ≤ z → h x y * h y z ≤ h x z) ∧
      (∀ x, appendixBSumHom (copresheafSupport (· ≤ ·) h) h x x = 1) ∧
      ¬ (appendixBSumHom (copresheafSupport (· ≤ ·) h) h 1 0 *
           appendixBSumHom (copresheafSupport (· ≤ ·) h) h 0 2 ≤
         appendixBSumHom (copresheafSupport (· ≤ ·) h) h 1 2) ∧
      appendixBSumHom (copresheafSupport (· ≤ ·) h) h 1 2 ≠
        appendixBSumHom (copresheafSupport (· ≤ ·) h) h 1 0 *
          appendixBSumHom (copresheafSupport (· ≤ ·) h) h 0 2 := by
  let h : Fin 3 → Fin 3 → ℝ := fun x ↦
    match x with
    | 0 => ![1 / 10, 1 / 10, 8 / 10]
    | 1 => ![0, 9 / 10, 1 / 10]
    | 2 => ![0, 0, 1]
  have eval_sum (x y : Fin 3) :
      appendixBSumHom (copresheafSupport (· ≤ ·) h) h x y =
        ∑ d : Fin 3, if y ≤ d ∧ 0 < h y d then h x d else 0 := by
    rw [appendixBSumHom_apply, sum_finset_eq_univ_ite]
    simp only [mem_copresheafSupport]
  refine ⟨h, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    refine isProbDist_iff.mpr ⟨fun y ↦ ?_, ?_⟩
    · fin_cases x <;> fin_cases y <;> norm_num [h]
    · fin_cases x <;> simp [h, Fin.sum_univ_three] <;> norm_num
  · intro x y hxy
    fin_cases x <;> fin_cases y <;> simp at hxy <;> norm_num [h]
  · intro x y z hxy hyz
    fin_cases x <;> fin_cases y <;> fin_cases z <;> simp at hxy hyz <;> norm_num [h]
  · intro x
    rw [eval_sum, Fin.sum_univ_three]
    fin_cases x <;> simp [h] <;> norm_num
  · rw [eval_sum, eval_sum, eval_sum]
    simp_rw [Fin.sum_univ_three]
    simp [h]
    norm_num
  · rw [eval_sum, eval_sum, eval_sum]
    simp_rw [Fin.sum_univ_three]
    simp [h]
    norm_num

/-- If `h x x = 1` and the support `H x` contains any `y ≠ x` with `0 < h x y`, then the
Appendix B sum-hom `appendixBSumHom H h x x` strictly exceeds `1`. -/
theorem appendixB_sum_hom_exceeds_one {W : Type*} (H : W → Finset W)
    (h : W → W → ℝ) {x y : W} (hx_mem : x ∈ H x) (hy_mem : y ∈ H x) (hyx : y ≠ x)
    (hnn : ∀ z ∈ H x, 0 ≤ h x z) (hxx : h x x = 1) (hy_pos : 0 < h x y) :
    1 < appendixBSumHom H h x x := by
  classical
  rw [appendixBSumHom_apply]
  have hsub : {x, y} ⊆ H x := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have hle : ∑ d ∈ {x, y}, h x d ≤ ∑ d ∈ H x, h x d :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun z hz _ ↦ hnn z hz
  rw [Finset.sum_pair hyx.symm, hxx] at hle
  linarith

/-- Candidate hom formula from Appendix B Eq. `eq_morph_enrfunc` (`main.tex:1096-1100`):
`1` if `x ≤ y` and `f x / f y` otherwise. -/
noncomputable def appendixBMorphEnrFunc {W : Type*} [Preorder W]
    (f : W → ℝ) (x y : W) : ℝ := by
  classical exact if x ≤ y then 1 else f x / f y

/-- Evaluation of `appendixBMorphEnrFunc` when `x ≤ y`. -/
@[simp] theorem appendixBMorphEnrFunc_of_le {W : Type*} [Preorder W]
    (f : W → ℝ) {x y : W} (hxy : x ≤ y) : appendixBMorphEnrFunc f x y = 1 := by
  classical change (if x ≤ y then (1 : ℝ) else f x / f y) = 1; simp [hxy]

/-- Evaluation of `appendixBMorphEnrFunc` when `¬ x ≤ y`. -/
@[simp] theorem appendixBMorphEnrFunc_of_not_le {W : Type*} [Preorder W]
    (f : W → ℝ) {x y : W} (hxy : ¬ x ≤ y) : appendixBMorphEnrFunc f x y = f x / f y := by
  classical change (if x ≤ y then (1 : ℝ) else f x / f y) = f x / f y; simp [hxy]

/-- Refutation of Appendix B's literal formula Eq. `eq_morph_enrfunc` (`main.tex:1096-1100`):
whenever `x > y` and `0 < f y < f x`, the candidate value `appendixBMorphEnrFunc f x y`
evaluates to `f x / f y` and strictly exceeds `1` (violating `[0, 1]`-enrichment), whereas
`lemma1_opCopresheafCat_hom` lies in `[0, 1]`. -/
theorem appendixB_eq_morph_enrfunc_exceeds_one {W : Type*} [Preorder W]
    (f : W → ℝ) {x y : W} (hxy : x > y) (hfy : 0 < f y) (hfx : f y < f x) :
    appendixBMorphEnrFunc f x y = f x / f y ∧
      1 < appendixBMorphEnrFunc f x y ∧
      appendixBMorphEnrFunc f x y ∉ Set.Icc (0 : ℝ) 1 := by
  rw [appendixBMorphEnrFunc_of_not_le f (not_le_of_gt hxy)]
  have hgt : 1 < f x / f y := (one_lt_div hfy).mpr hfx
  exact ⟨rfl, hgt, fun hmem ↦ hgt.not_ge hmem.2⟩

/-- Concrete 3-state `[0, 1]`-enriched syntax category witness showing that a valid representable
copresheaf `f = h^0` satisfies `2 > 1` and `0 < f 1 < f 2`, so Appendix B's Eq. `eq_morph_enrfunc`
produces `appendixBMorphEnrFunc f 2 1 > 1` (outside `[0, 1]`), whereas the true enriched hom-object
in `semanticCategory mL` given by `lemma1_opCopresheafCat_hom` lies in `[0, 1]`. -/
theorem appendixB_eq_morph_enrfunc_not_enriched :
    ∃ (h : Fin 3 → Fin 3 → unitInterval) (h_refl : ∀ x : Fin 3, h x x = 1)
      (h_trans : ∀ {x y z : Fin 3}, x ≤ y → y ≤ z → h x y * h y z ≤ h x z) (f : Fin 3 → ℝ),
      (∀ w : Fin 3, f w = Subtype.val ((coYonedaObj unitIntervalSMC
        (syntaxPreorderCat h h_refl h_trans) ((0 : Fin 3) : _)).obj w)) ∧
      (2 : Fin 3) > 1 ∧ 0 < f 1 ∧ f 1 < f 2 ∧
        1 < appendixBMorphEnrFunc f 2 1 ∧ appendixBMorphEnrFunc f 2 1 ∉ Set.Icc (0 : ℝ) 1 ∧
        (((semanticCategory (syntaxPreorderCat h h_refl h_trans)).hom
          ((syntaxToSemanticFunctor (syntaxPreorderCat h h_refl h_trans)).obj (2 : Fin 3))
          ((syntaxToSemanticFunctor (syntaxPreorderCat h h_refl h_trans)).obj (1 : Fin 3)) :
          unitInterval) : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
  let half : unitInterval := ⟨1 / 2, by norm_num⟩
  let h : Fin 3 → Fin 3 → unitInterval := fun x y ↦
    if x = y then 1 else if x = 0 ∧ y = 1 then half else if x ≤ y then 1 else 0
  have h_refl : ∀ x : Fin 3, h x x = 1 := fun x ↦ by simp [h]
  have h_trans : ∀ {x y z : Fin 3}, x ≤ y → y ≤ z → h x y * h y z ≤ h x z := by
    intro x y z hxy hyz
    fin_cases x <;> fin_cases y <;> fin_cases z <;> simp at hxy hyz <;>
      rw [← Subtype.coe_le_coe] <;> simp [h, half]; norm_num
  let f : Fin 3 → ℝ := representableCopresheafFun (· ≤ ·) (fun a b ↦ (h a b : ℝ)) 0
  have hfy : 0 < f 1 := by simp only [f, representableCopresheafFun_apply, h, half]; norm_num
  have hfx : f 1 < f 2 := by simp only [f, representableCopresheafFun_apply, h, half]; norm_num
  have hex := appendixB_eq_morph_enrfunc_exceeds_one f (by decide : (2 : Fin 3) > 1) hfy hfx
  have : Nonempty (syntaxPreorderCat h h_refl h_trans).Ob := ⟨(0 : Fin 3)⟩
  exact ⟨h, h_refl, h_trans, f,
    fun w ↦ (syntaxPreorderCat_coYonedaObj_coe h h_refl h_trans 0 w).symm,
    by decide, hfy, hfx, hex.2.1, hex.2.2,
    (lemma1_opCopresheafCat_hom_mem_Icc (syntaxPreorderCat h h_refl h_trans)
      ((syntaxToSemanticFunctor (syntaxPreorderCat h h_refl h_trans)).obj (2 : Fin 3))
      ((syntaxToSemanticFunctor (syntaxPreorderCat h h_refl h_trans)).obj (1 : Fin 3))).1⟩

end SemanticCategory

/-! ### 3. Lemma 2: Semantic Information and Expected Speaker Semantic Information -/

section SemanticInformation

/-- Pointwise semantic information vanishes when the conditional and prior probabilities agree. -/
theorem pointwiseSemanticInfo_eq_zero_of_eq {W : Type*} (le : W → W → Prop) [DecidableRel le]
    (condProb : W → W → ℝ) (prior : W → ℝ) {x y : W} (h : condProb x y = prior y) :
    pointwiseSemanticInfo le condProb prior y x = 0 := by
  rw [pointwiseSemanticInfo_def, h]
  split_ifs with hxy
  · by_cases hp0 : prior y = 0
    · simp [hp0]
    · rw [div_self hp0, Real.log_one]
  · rfl

/-- Pointwise semantic information vanishes whenever `¬ le x y`. -/
theorem pointwiseSemanticInfo_eq_zero_of_not_le {W : Type*} (le : W → W → Prop) [DecidableRel le]
    (condProb : W → W → ℝ) (prior : W → ℝ) {x y : W} (h : ¬ le x y) :
    pointwiseSemanticInfo le condProb prior y x = 0 := by
  rw [pointwiseSemanticInfo_def, ite_eq_right_iff.mpr fun hle ↦ absurd hle h]

/-- Derivation of Eq. (4) (`semanticInfo`) from Eq. (5) (`pointwiseSemanticInfo`) in Lemma 2
(`main.tex:509-521`): weighting pointwise semantic information by `representableCopresheafFun`
over `W` equals `semanticInfo` over `copresheafSupport le condProb x`. -/
theorem semanticInfo_eq_sum_representableCopresheaf_mul_pointwise {W : Type*} [Fintype W]
    (le : W → W → Prop) [DecidableRel le] (condProb : W → W → ℝ) (prior : W → ℝ) (x : W)
    (hnn : ∀ y, 0 ≤ condProb x y) :
    ∑ y : W, representableCopresheafFun le condProb x y *
        pointwiseSemanticInfo le condProb prior y x =
      semanticInfo (copresheafSupport le condProb) condProb prior x := by
  classical
  rw [semanticInfo_def, sum_finset_eq_univ_ite (copresheafSupport le condProb x)]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp only [representableCopresheafFun_apply, pointwiseSemanticInfo_def, mem_copresheafSupport]
  by_cases hle : le x y
  · rcases (hnn y).eq_or_lt with hy0 | hypos
    · simp [hle, ← hy0]
    · simp [hle, hypos]
  · simp [hle]

/-- Lemma 2 (KL identity): whenever `condProb x` vanishes outside `H x`, `semanticInfo` equals
the discrete Kullback-Leibler divergence `discreteKLDiv (condProb x) prior`. -/
theorem semanticInfo_eq_discreteKLDiv {W : Type*} [Fintype W] (H : W → Finset W)
    (condProb : W → W → ℝ) (prior : W → ℝ) (x : W)
    (hsupp : ∀ y, y ∉ H x → condProb x y = 0) :
    semanticInfo H condProb prior x = discreteKLDiv (condProb x) prior := by
  rw [semanticInfo_def, discreteKLDiv_eq_sum]
  refine Finset.sum_subset (Finset.subset_univ (H x)) fun y _ hy ↦ ?_
  simp [hsupp y hy]

/-- Nonnegativity of `semanticInfo` for probability distributions with `supp(condProb x) ⊆ H x`
and absolute continuity `condProb x ≪ prior`. -/
theorem semanticInfo_nonneg {W : Type*} [Fintype W] (H : W → Finset W)
    (condProb : W → W → ℝ) (prior : W → ℝ) (x : W)
    (hc : IsProbDist (condProb x)) (hp : IsProbDist prior)
    (habs : ∀ y, prior y = 0 → condProb x y = 0)
    (hsupp : ∀ y, condProb x y ≠ 0 → y ∈ H x) :
    0 ≤ semanticInfo H condProb prior x := by
  rw [semanticInfo_eq_discreteKLDiv H condProb prior x fun y hy ↦
    not_not.mp fun hne ↦ hy (hsupp y hne)]
  exact discreteKLDiv_nonneg hc.nonneg hp.nonneg hc.sum_eq_one hp.sum_eq_one habs

/-- Semantic information vanishes when `condProb x y = prior y` for all `y ∈ H x`. -/
theorem semanticInfo_eq_zero_of_eq {W : Type*} (H : W → Finset W)
    (condProb : W → W → ℝ) (prior : W → ℝ) (x : W)
    (heq : ∀ y ∈ H x, condProb x y = prior y) :
    semanticInfo H condProb prior x = 0 := by
  rw [semanticInfo_def]
  refine Finset.sum_eq_zero fun y hy ↦ ?_
  rw [heq y hy]
  by_cases hp0 : prior y = 0
  · simp [hp0]
  · rw [div_self hp0, Real.log_one, mul_zero]

/-- Sharp vanishing characterization for `semanticInfo` (`main.tex:523`): under
`IsProbDist (condProb x)`, `IsProbDist prior`, absolute continuity `condProb x ≪ prior`, and
support inclusion `supp(condProb x) ⊆ H x`, `semanticInfo H condProb prior x = 0` if and only if
`condProb x y = prior y` for all `y : W`. -/
theorem semanticInfo_eq_zero_iff {W : Type*} [Fintype W] (H : W → Finset W)
    (condProb : W → W → ℝ) (prior : W → ℝ) (x : W)
    (hc : IsProbDist (condProb x)) (hp : IsProbDist prior)
    (habs : ∀ y, prior y = 0 → condProb x y = 0)
    (hsupp : ∀ y, condProb x y ≠ 0 → y ∈ H x) :
    semanticInfo H condProb prior x = 0 ↔ ∀ y, condProb x y = prior y := by
  rw [semanticInfo_eq_discreteKLDiv H condProb prior x fun y hy ↦
    not_not.mp fun hne ↦ hy (hsupp y hne)]
  refine ⟨fun hkl ↦ ?_, fun heq ↦ by rw [funext heq, discreteKLDiv_self]⟩
  classical
  let term : W → ℝ := fun y ↦
    if prior y = 0 then 0 else prior y * klFun (condProb x y / prior y)
  have hterm_eq : ∀ y : W,
      term y = condProb x y * Real.log (condProb x y / prior y) - condProb x y + prior y := by
    intro y; by_cases hy : prior y = 0
    · simp [term, hy, habs y hy]
    · simp only [term, hy, ↓reduceIte, klFun_apply]; field_simp [hy]; ring
  have hterm_nn : ∀ y ∈ (Finset.univ : Finset W), 0 ≤ term y := fun y _ ↦ by
    by_cases hy : prior y = 0
    · simp [term, hy]
    · simp only [term, hy, ↓reduceIte]
      exact mul_nonneg (hp.nonneg y) (klFun_nonneg (div_nonneg (hc.nonneg y) (hp.nonneg y)))
  have hsum_zero : ∑ y : W, term y = 0 := by
    simp_rw [hterm_eq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← discreteKLDiv_eq_sum]
    rw [hkl, hc.sum_eq_one, hp.sum_eq_one]; ring
  have hall := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum_zero
  intro y; by_cases hy : prior y = 0
  · rw [hy, habs y hy]
  · have hy0 := hall y (Finset.mem_univ y)
    simp only [term, hy, ↓reduceIte, mul_eq_zero, false_or] at hy0
    exact (div_eq_one_iff_eq hy).mp
      ((klFun_eq_zero_iff (div_nonneg (hc.nonneg y) (hp.nonneg y))).mp hy0)

/-- For a valid speaker policy `πs`, the induced signal marginal `G.signalMarg πs c` is a valid
probability distribution over `U`. -/
theorem isProbDist_signalMarg {C W U : Type*} [Fintype C] [Fintype W] [Fintype U]
    (G : SignalingGame C W U) {πs : W → U → ℝ} (hπ : IsValidSpeakerPolicy πs) (c : C) :
    IsProbDist (G.signalMarg πs c) := by
  rw [isValidSpeakerPolicy_iff] at hπ
  rw [isProbDist_iff]
  refine ⟨fun u ↦ ?_, ?_⟩
  · rw [G.signalMarg_def]
    exact Finset.sum_nonneg fun z _ ↦ mul_nonneg ((hπ z).nonneg u) ((G.hStateCond c).nonneg z)
  · simp only [G.signalMarg_def]
    rw [Finset.sum_comm]
    calc
      ∑ z : W, ∑ u : U, πs z u * G.stateCond c z
        = ∑ z : W, (∑ u : U, πs z u) * G.stateCond c z := by
          refine Finset.sum_congr rfl fun z _ ↦ (Finset.sum_mul _ _ _).symm
      _ = ∑ z : W, G.stateCond c z := by
          refine Finset.sum_congr rfl fun z _ ↦ ?_
          rw [(hπ z).sum_eq_one, one_mul]
      _ = 1 := (G.hStateCond c).sum_eq_one

/-- Decomposition of `expectedSpeakerSemanticInfo` as a state-and-semantics-weighted sum of
discrete KL divergences `discreteKLDiv (πs z) (G.signalMarg πs c)`. -/
theorem expectedSpeakerSemanticInfo_eq_sum_discreteKLDiv
    {C W U : Type*} [Fintype C] [Fintype W] [Fintype U]
    (G : SignalingGame C W U) (πs : W → U → ℝ) (c : C) :
    G.expectedSpeakerSemanticInfo πs c =
      ∑ z : W, G.stateCond c z * discreteKLDiv (πs z) (G.signalMarg πs c) *
        G.stateSemanticInfo c z := by
  rw [G.expectedSpeakerSemanticInfo_def]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [discreteKLDiv_eq_sum]

/-- Expected speaker semantic information is nonnegative for every valid speaker policy `πs`. -/
theorem expectedSpeakerSemanticInfo_nonneg
    {C W U : Type*} [Fintype C] [Fintype W] [Fintype U]
    (G : SignalingGame C W U) {πs : W → U → ℝ} (hπ : IsValidSpeakerPolicy πs) (c : C) :
    0 ≤ G.expectedSpeakerSemanticInfo πs c := by
  rw [expectedSpeakerSemanticInfo_eq_sum_discreteKLDiv]
  have hmarg : IsProbDist (G.signalMarg πs c) := isProbDist_signalMarg G hπ c
  rw [isValidSpeakerPolicy_iff] at hπ
  refine Finset.sum_nonneg fun z _ ↦ ?_
  by_cases hz0 : G.stateCond c z = 0
  · simp [hz0]
  · have hsupp : ∀ u : U, G.signalMarg πs c u = 0 → πs z u = 0 := by
      intro u hu
      rw [G.signalMarg_def] at hu
      have hterm : πs z u * G.stateCond c z = 0 := by
        have hnn : ∀ z' ∈ (Finset.univ : Finset W), 0 ≤ πs z' u * G.stateCond c z' :=
          fun z' _ ↦ mul_nonneg ((hπ z').nonneg u) ((G.hStateCond c).nonneg z')
        exact (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hu z (Finset.mem_univ z)
      exact (mul_eq_zero.mp hterm).resolve_right hz0
    have hkl : 0 ≤ discreteKLDiv (πs z) (G.signalMarg πs c) :=
      discreteKLDiv_nonneg (hπ z).nonneg hmarg.nonneg (hπ z).sum_eq_one hmarg.sum_eq_one hsupp
    exact mul_nonneg (mul_nonneg ((G.hStateCond c).nonneg z) hkl) (G.hSemInfoNonneg c z)

end SemanticInformation

/-! ### 4. Corollary 1: Semantic Similarity Metric -/

section SemanticSimilarity

/-- Semantic similarity `Z_{xy}` is always nonnegative. -/
theorem semanticSimilarity_nonneg {W : Type*} [DecidableEq W] (H : W → Finset W)
    (h : W → W → ℝ) (x y : W) :
    0 ≤ semanticSimilarity H h x y := by
  rw [semanticSimilarity_def]
  exact Real.sqrt_nonneg _

/-- Semantic similarity `Z_{xy}` is symmetric in `x` and `y`. -/
theorem semanticSimilarity_symm {W : Type*} [DecidableEq W] (H : W → Finset W)
    (h : W → W → ℝ) (x y : W) :
    semanticSimilarity H h x y = semanticSimilarity H h y x := by
  rw [semanticSimilarity_def, semanticSimilarity_def, Finset.inter_comm (H x) (H y), mul_comm]

/-- Semantic similarity `Z_{xy}` is at most `1` whenever `h x` is nonnegative on `H x` and
`h y` is nonnegative on `H y`. -/
theorem semanticSimilarity_le_one {W : Type*} [DecidableEq W] (H : W → Finset W)
    (h : W → W → ℝ) (x y : W) (hx : ∀ z ∈ H x, 0 ≤ h x z) (hy : ∀ z ∈ H y, 0 ≤ h y z) :
    semanticSimilarity H h x y ≤ 1 := by
  rw [semanticSimilarity_def, Real.sqrt_le_one]
  have hnum_x_nn : 0 ≤ ∑ z ∈ H x ∩ H y, h x z :=
    Finset.sum_nonneg fun z hz ↦ hx z (Finset.inter_subset_left hz)
  have hden_x_nn : 0 ≤ ∑ z ∈ H x, h x z := Finset.sum_nonneg hx
  have hnum_y_nn : 0 ≤ ∑ z ∈ H x ∩ H y, h y z :=
    Finset.sum_nonneg fun z hz ↦ hy z (Finset.inter_subset_right hz)
  have hden_y_nn : 0 ≤ ∑ z ∈ H y, h y z := Finset.sum_nonneg hy
  have hle_x : ∑ z ∈ H x ∩ H y, h x z ≤ ∑ z ∈ H x, h x z :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left fun z hz _ ↦ hx z hz
  have hle_y : ∑ z ∈ H x ∩ H y, h y z ≤ ∑ z ∈ H y, h y z :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun z hz _ ↦ hy z hz
  simpa only [mul_one] using
    mul_le_mul (div_le_one_of_le₀ hle_x hden_x_nn) (div_le_one_of_le₀ hle_y hden_y_nn)
      (div_nonneg hnum_y_nn hden_y_nn) zero_le_one

/-- Semantic similarity equals `1` when `H x = H y` and both copresheaf total weights are
positive. -/
theorem semanticSimilarity_eq_one_of_eq {W : Type*} [DecidableEq W] (H : W → Finset W)
    (h : W → W → ℝ) (x y : W) (hxy : H x = H y)
    (hx : 0 < ∑ z ∈ H x, h x z) (hy : 0 < ∑ z ∈ H y, h y z) :
    semanticSimilarity H h x y = 1 := by
  rw [semanticSimilarity_def]
  have hix : H x ∩ H y = H x := by rw [← hxy, Finset.inter_self]
  rw [hix, ← hxy, div_self hx.ne', div_self (by simpa only [← hxy] using hy.ne')]
  norm_num

/-- Specialization of `semanticSimilarity_eq_one_of_eq` to `copresheafSupport`: when
`copresheafSupport le h x = copresheafSupport le h y` and `0 < ∑ z ∈ H x, h x z`, positivity of the
second sum follows automatically. -/
theorem semanticSimilarity_eq_one_of_copresheafSupport {W : Type*} [Fintype W] [DecidableEq W]
    (le : W → W → Prop) (h : W → W → ℝ) (x y : W)
    (hxy : copresheafSupport le h x = copresheafSupport le h y)
    (hx : 0 < ∑ z ∈ copresheafSupport le h x, h x z) :
    semanticSimilarity (copresheafSupport le h) h x y = 1 := by
  have hne_x : (copresheafSupport le h x).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hx
    exact lt_irrefl 0 hx
  have hne_y : (copresheafSupport le h y).Nonempty := hxy ▸ hne_x
  have hy : 0 < ∑ z ∈ copresheafSupport le h y, h y z :=
    Finset.sum_pos (fun z hz ↦ ((mem_copresheafSupport le h y z).mp hz).2) hne_y
  exact semanticSimilarity_eq_one_of_eq (copresheafSupport le h) h x y hxy hx hy

private lemma finset_subset_of_prod_div_eq_one {W : Type*} [DecidableEq W]
    (s t : Finset W) (f g : W → ℝ) (hf : ∀ z ∈ s, 0 < f z) (hg : ∀ z ∈ t, 0 < g z)
    (hs : 0 < ∑ z ∈ s, f z) (ht : 0 < ∑ z ∈ t, g z)
    (hprod : ((∑ z ∈ s ∩ t, f z) / ∑ z ∈ s, f z) *
      ((∑ z ∈ s ∩ t, g z) / ∑ z ∈ t, g z) = 1) : s ⊆ t := by
  have hq0 : 0 ≤ (∑ z ∈ s ∩ t, f z) / ∑ z ∈ s, f z := div_nonneg
    (Finset.sum_nonneg fun z hz ↦ (hf z (Finset.inter_subset_left hz)).le) hs.le
  have hq1 : (∑ z ∈ s ∩ t, f z) / ∑ z ∈ s, f z ≤ 1 := div_le_one_of_le₀
    (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left fun z hz _ ↦ (hf z hz).le)
    hs.le
  have hr1 : (∑ z ∈ s ∩ t, g z) / ∑ z ∈ t, g z ≤ 1 := div_le_one_of_le₀
    (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun z hz _ ↦ (hg z hz).le)
    ht.le
  have h1 : 1 ≤ (∑ z ∈ s ∩ t, f z) / ∑ z ∈ s, f z := by nlinarith
  have heq : ∑ z ∈ s ∩ t, f z = ∑ z ∈ s, f z :=
    (div_eq_one_iff_eq hs.ne').mp (le_antisymm hq1 h1)
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun z hz ↦
    (hf z (Finset.sdiff_subset hz)).le).mp (by
      linarith [Finset.sum_sdiff (Finset.inter_subset_left (s₁ := s) (s₂ := t)) (f := f)])
  intro z hz; by_contra hzt
  exact (hf z hz).ne' (hall z (Finset.mem_sdiff.mpr ⟨hz, fun h ↦ hzt (Finset.mem_inter.mp h).2⟩))

/-- Sharp characterization of unit semantic similarity (`main.tex:551`, Corollary 1) on
`copresheafSupport`: when both copresheaves have positive total weight,
`semanticSimilarity (copresheafSupport le h) h x y = 1` if and only if
`copresheafSupport le h x = copresheafSupport le h y`. -/
theorem semanticSimilarity_eq_one_iff_of_copresheafSupport
    {W : Type*} [Fintype W] [DecidableEq W]
    (le : W → W → Prop) (h : W → W → ℝ) (x y : W)
    (hx : 0 < ∑ z ∈ copresheafSupport le h x, h x z)
    (hy : 0 < ∑ z ∈ copresheafSupport le h y, h y z) :
    semanticSimilarity (copresheafSupport le h) h x y = 1 ↔
      copresheafSupport le h x = copresheafSupport le h y := by
  refine ⟨fun hsim ↦ ?_, fun heq ↦
    semanticSimilarity_eq_one_of_eq (copresheafSupport le h) h x y heq hx hy⟩
  set Hx := copresheafSupport le h x
  set Hy := copresheafSupport le h y
  have hx_pos : ∀ z ∈ Hx, 0 < h x z := fun z hz ↦ ((mem_copresheafSupport le h x z).mp hz).2
  have hy_pos : ∀ z ∈ Hy, 0 < h y z := fun z hz ↦ ((mem_copresheafSupport le h y z).mp hz).2
  rw [semanticSimilarity_def, Real.sqrt_eq_one] at hsim
  have hsim' : ((∑ z ∈ Hy ∩ Hx, h y z) / ∑ z ∈ Hy, h y z) *
      ((∑ z ∈ Hy ∩ Hx, h x z) / ∑ z ∈ Hx, h x z) = 1 := by
    rw [Finset.inter_comm, mul_comm]; exact hsim
  exact Finset.Subset.antisymm
    (finset_subset_of_prod_div_eq_one Hx Hy (h x) (h y) hx_pos hy_pos hx hy hsim)
    (finset_subset_of_prod_div_eq_one Hy Hx (h y) (h x) hy_pos hx_pos hy hx hsim')

/-- Semantic similarity equals `0` whenever `H x` and `H y` are disjoint. -/
theorem semanticSimilarity_eq_zero_of_disjoint {W : Type*} [DecidableEq W] (H : W → Finset W)
    (h : W → W → ℝ) (x y : W) (hdisj : Disjoint (H x) (H y)) :
    semanticSimilarity H h x y = 0 := by
  rw [semanticSimilarity_def, Finset.disjoint_iff_inter_eq_empty.mp hdisj]
  simp

end SemanticSimilarity

end Papers.arxiv_2210_12040
