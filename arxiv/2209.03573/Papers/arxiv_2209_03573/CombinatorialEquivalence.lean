module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fan Chung, Nicholas Sieger, "Quasi-Random
   Influences of Boolean Functions", arXiv:2209.03573 (v1), https://arxiv.org/abs/2209.03573v1.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Nat.Factorial.Basic
public import Papers.arxiv_2209_03573.AnalyticEquivalence

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Combinatorial Equivalence Cycle, Subgraph Expansion, and Main Equivalence Theorem

Formalizes the combinatorial quasi-randomness cycle (`LSR → DTH → RAIN → INF`),
injective-vs-all-maps total-variation bounds, subdivisions and subgraph multinomial expansion,
uniform 6-property and asymptotic 8-property equivalences, and statement-discrepancy
counterexamples from Sections 3 and 5 of `arXiv:2209.03573v1` under standard Lean axioms.

## Main declarations

- `HasLocalStrongRegularity.hasBalancedInfluences`, `quasiRandomImplies_lsr_inf`,
  `quasiRandomEquiv_inf_lsr`: direct `LSR → INF` and `INF ⇔ LSR`.
- `mul_pow_sub_descFactorial_le`, `one_sub_descFactorial_div_pow_le`,
  `abs_expect_embedding_sub_expect_fun_le`, `abs_bhomFixedLeft_sub_homFixedLeft_le`,
  `abs_rainbowEmbFixedVert_sub_homRainbowEmbFixedVert_le`: injective-vs-all-maps TV bounds.
- `rightVertHomDensity`, `homFixedLeft_bipartiteCayleyBip_eq_prod`,
  `abs_homFixedLeft_sub_cayleyPQ_lt`, `asymptoticQRImplies_lsr_boundedDegTwoHom`: product
  factorization, per-graph `LSR` bound, and `LSR →_asymp BoundedDTH`.
- `edgeMin`, `edgeMax`, `IsBipartiteSubgraph`, `subdivBipartite`, `subdivSubgraph`,
  `subdivSubgraphEquiv`, `sum_subdivDeg_pow`, `sum_subdivSubgraph_pow`: subdivisions and
  multinomial expansion.
- `rainbowEmbFixedVert_eq_sum_subdivSubgraph`, `homRainbowEmbFixedVert_eq_sum_subdivSubgraph`,
  `HasDegTwoHom.rainbowEmbFixedVert_sub_lt`, `HasAllMapsDegTwoHom.homRainbowEmbFixedVert_sub_lt`,
  `HasBoundedDegTwoHom.hasBoundedRainbowEmbeddings`,
  `quasiRandomImplies_boundedDegTwoHom_boundedRainbow`: subdivision expansion and `DTH → RAIN`.
- `HasRainbowEmbeddings.hasBalancedInfluences`,
  `HasBoundedRainbowEmbeddings.hasBalancedInfluences`,
  `HasAllMapsRainbowEmbeddings.hasBalancedInfluences`,
  `HasBoundedDegTwoHom.hasLocalStrongRegularity`, `quasiRandomEquiv_six_properties`,
  `asymptoticQREquiv_eight_properties`: `RAIN → INF`, `DTH → LSR`, and main equivalences.
- `not_hasDegTwoHom_innerProdBool_two`, `not_quasiRandomImplies_lsr_degTwoHom`,
  `subdiv_error_ratio_neg_innerProdBool_two`, `not_hasRainbowEmbeddings_innerProdBool_two`,
  `not_quasiRandomImplies_inf_rainbowEmbeddings`: counterexamples for literal `DTH`, literal
  `RAIN`, and the error-factor sign.

## Source correspondence

`booleanqr-v1.tex` (`arXiv:2209.03573v1`):
- `\label{thm local strong regularity to degree two embeddings}`,
  `\label{eqn use reverse bernoulli}` (L852–905): `homFixedLeft_bipartiteCayleyBip_eq_prod`,
  `abs_homFixedLeft_sub_cayleyPQ_lt`, `asymptoticQRImplies_lsr_boundedDegTwoHom`.
- `\label{lem subgraph expansion}` (L912–926): `subdivBipartite`, `subdivSubgraphEquiv`,
  `sum_subdivDeg_pow`, `sum_subdivSubgraph_pow`.
- `\label{thm degree two embeddings to rainbow embeddings}`,
  `\label{eqn subgraph sum to product}` (L929–978): `rainbowEmbFixedVert_eq_sum_subdivSubgraph`,
  `HasDegTwoHom.rainbowEmbFixedVert_sub_lt`, `quasiRandomImplies_boundedDegTwoHom_boundedRainbow`.
- `\label{thm rainbow embeddings to influences}` (L981–993):
  `HasRainbowEmbeddings.hasBalancedInfluences`, `quasiRandomImplies_rain_inf`.
- `\label{thm main result}`, `\label{figure diagram of main proof}` (L491–524):
  `quasiRandomEquiv_six_properties`, `asymptoticQREquiv_eight_properties`.

## Formalization Notes

- `\label{thm local strong regularity to degree two embeddings}` (L875–876): injective signed-sum
  bound fails on `n = 4`, `f = innerProdBool 2`, $G = K_{2, 3}$
  (`not_hasDegTwoHom_innerProdBool_two`, `not_quasiRandomImplies_lsr_degTwoHom`).
- `\label{thm degree two embeddings to rainbow embeddings}` (L930, L971–973):
  `1 + 2 * cayleyQ f + 2 * cayleyP f = 5 / 2 - 2 * fourierCoeff f 0` rather than
  `5 / 2 + fourierCoeff f 0` (`subdiv_error_ratio_neg_innerProdBool_two`), and literal
  `HasRainbowEmbeddings` fails on $2 K_2$ (`not_hasRainbowEmbeddings_innerProdBool_two`).
-/

public section

namespace Papers.arxiv_2209_03573

open scoped BigOperators SimpleGraph

private lemma ite_one_zero_congr {b c : Prop} {db : Decidable b} {dc : Decidable c}
    (h : b ↔ c) : @ite ℝ b db 1 0 = @ite ℝ c dc 1 0 := by
  cases db <;> cases dc <;> simp_all

private lemma ite_one_zero_of_true {b : Prop} {db : Decidable b} (h : b) :
    @ite ℝ b db 1 0 = 1 := by
  cases db with | isFalse hb => exact (hb h).elim | isTrue _ => rfl

private lemma ite_one_zero_of_false {b : Prop} {db : Decidable b} (h : ¬ b) :
    @ite ℝ b db 1 0 = 0 := by
  cases db with | isFalse _ => rfl | isTrue hb => exact (h hb).elim

private lemma expect_fintype_congr {α : Type*} (i₁ i₂ : Fintype α) {g : α → ℝ} :
    (@Finset.univ α i₁).expect g = (@Finset.univ α i₂).expect g := by
  cases Subsingleton.elim i₁ i₂; rfl

private lemma expect_ite_congr {α : Type*} {i₁ i₂ : Fintype α} {p : α → Prop}
    {dp : DecidablePred p} {g : α → ℝ}
    (h : ∀ x, @ite ℝ (p x) (Classical.propDecidable (p x)) 1 0 = g x) :
    (@Finset.univ α i₁).expect (fun x ↦ @ite ℝ (p x) (dp x) 1 0) =
      (@Finset.univ α i₂).expect g := by
  cases Subsingleton.elim i₁ i₂
  exact Finset.expect_congr rfl fun x _ ↦ (ite_one_zero_congr Iff.rfl).trans (h x)

private lemma expect_embedding_eq_expect_fun_of_subsingleton {α β : Type*} [Subsingleton α]
    {i₁ : Fintype (α ↪ β)} {i₂ : Fintype (α → β)} (P₁ : (α ↪ β) → Prop) (P₂ : (α → β) → Prop)
    {d₁ : DecidablePred P₁} {d₂ : DecidablePred P₂} (hP : ∀ f : α ↪ β, P₁ f ↔ P₂ f) :
    (@Finset.univ (α ↪ β) i₁).expect (fun f ↦ @ite ℝ (P₁ f) (d₁ f) 1 0) =
      (@Finset.univ (α → β) i₂).expect (fun f ↦ @ite ℝ (P₂ f) (d₂ f) 1 0) := by
  classical
  let E : (α → β) ≃ (α ↪ β) :=
    { toFun := fun f ↦ ⟨f, fun a b _ ↦ Subsingleton.elim a b⟩
      invFun := fun f ↦ ⇑f, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  exact (expect_fintype_congr i₁ inferInstance).trans
    ((Fintype.expect_equiv E _ _ fun f ↦ ite_one_zero_congr (hP (E f)).symm).symm.trans
      (expect_fintype_congr inferInstance i₂))

private lemma sym2_map_mk {α β : Type*} (f : α → β) (a b : α) :
    Sym2.map f s(a, b) = s(f a, f b) := rfl

private lemma rightDeg_completeBip {U V : Type*} [Fintype U] (v : V) :
    bipRightDeg (BipartiteGraph.completeGraph U V) v = Fintype.card U := by
  rw [bipRightDeg_def, show bipRightNeighbors (BipartiteGraph.completeGraph U V) v =
    Finset.univ by ext u; simp, Finset.card_univ]

private def pairEmb {n : ℕ} {u v : Fin n → ZMod 2} (huv : u ≠ v) : Fin 2 ↪ (Fin n → ZMod 2) :=
  ⟨fun i ↦ if i = 0 then u else v, fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [huv.symm]⟩

private lemma hasDiamLE_pairEmb {n d : ℕ} {u v : Fin n → ZMod 2} (huv : u ≠ v)
    (hd : hammingDist u v ≤ d) : HasDiamLE d (Set.range (pairEmb huv)) := by
  refine hasDiamLE_iff.mpr ?_; rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  fin_cases i <;> fin_cases j
  · change hammingDist u u ≤ d; simp
  · exact hd
  · change hammingDist v u ≤ d; rwa [hammingDist_comm]
  · change hammingDist v v ≤ d; simp

/-! ### 1. Direct `LSR → INF` and Uniform 6-Property Equivalence -/

/-- `HasLocalStrongRegularity d ε f` implies `HasBalancedInfluences d (2 * ε) f`. -/
theorem HasLocalStrongRegularity.hasBalancedInfluences {n d : ℕ} {ε : ℝ}
    {f : (Fin n → ZMod 2) → ℝ} (h : HasLocalStrongRegularity d ε f) :
    HasBalancedInfluences d (2 * ε) f := by
  rcases hasLocalStrongRegularity_iff.mp h with ⟨hf, hf0, hlsr⟩
  refine hasBalancedInfluences_iff.mpr ⟨hf, hf0, fun γ hγ0 hγ ↦ ?_⟩
  have hb := hlsr γ 0 hγ0 (by simpa [hammingDist_zero_right] using hγ)
  rw [commonNeighbors_div_sub_cayleyP hf γ 0, add_zero,
    hf.boolConv_self_eq_one_sub_two_dirInfluence,
    show (1 - 2 * dirInfluence γ f) / 4 = -(1 / 2 * (dirInfluence γ f - 1 / 2)) by ring,
    abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hb
  linarith

/-- Uniform quasi-random implication `LSR → INF`. -/
theorem quasiRandomImplies_lsr_inf :
    QuasiRandomImplies (@HasLocalStrongRegularity) (@HasBalancedInfluences) := by
  rw [quasiRandomImplies_def]; refine fun _ _ ε hε ↦ ⟨ε / 2, half_pos hε, fun _ _ hf ↦ ?_⟩
  simpa [mul_div_cancel₀ _ (two_ne_zero' ℝ)] using hf.hasBalancedInfluences

/-- Uniform quasi-random equivalence `INF ⇔ LSR`. -/
theorem quasiRandomEquiv_inf_lsr :
    QuasiRandomEquiv (@HasBalancedInfluences) (@HasLocalStrongRegularity) := by
  rw [quasiRandomEquiv_def]; exact ⟨quasiRandomImplies_inf_lsr, quasiRandomImplies_lsr_inf⟩

/-! ### 2. Falling-Factorial & Injective-vs-All-Maps Total-Variation Bounds -/

/-- Upper bound `N * (N^r - N.descFactorial r) ≤ r^2 * N^r`. -/
theorem mul_pow_sub_descFactorial_le (N r : ℕ) :
    (N : ℝ) * ((N : ℝ) ^ r - (Nat.descFactorial N r : ℝ)) ≤ (r : ℝ) ^ 2 * (N : ℝ) ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rcases le_or_gt (r + 1) N with hrN | hrN
    · have hdesc : (Nat.descFactorial N (r + 1) : ℝ) =
          ((N : ℝ) - (r : ℝ)) * (Nat.descFactorial N r : ℝ) := by
        rw [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub (by omega)]
      have hle : (Nat.descFactorial N r : ℝ) ≤ (N : ℝ) ^ r := by
        exact_mod_cast Nat.descFactorial_le_pow N r
      calc (N : ℝ) * ((N : ℝ) ^ (r + 1) - (Nat.descFactorial N (r + 1) : ℝ))
          = (N : ℝ) * ((N : ℝ) * ((N : ℝ) ^ r - (Nat.descFactorial N r : ℝ))) +
              (r : ℝ) * (N : ℝ) * (Nat.descFactorial N r : ℝ) := by rw [pow_succ, hdesc]; ring
        _ ≤ (N : ℝ) * ((r : ℝ) ^ 2 * (N : ℝ) ^ r) + (r : ℝ) * (N : ℝ) * (N : ℝ) ^ r :=
            add_le_add (mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg N))
              (mul_le_mul_of_nonneg_left hle (by positivity))
        _ = ((r : ℝ) ^ 2 + (r : ℝ)) * (N : ℝ) ^ (r + 1) := by rw [pow_succ']; ring
        _ ≤ ((r + 1 : ℕ) : ℝ) ^ 2 * (N : ℝ) ^ (r + 1) := by
            rw [Nat.cast_add, Nat.cast_one]
            exact mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) r])
              (by positivity)
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hrN, Nat.cast_zero, sub_zero, Nat.cast_add,
        Nat.cast_one]
      have hNr : (N : ℝ) ≤ (r : ℝ) + 1 := by exact_mod_cast hrN.le
      exact mul_le_mul_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) r]) (by positivity)

/-- Birthday-paradox non-injectivity bound `1 - N.descFactorial r / N^r ≤ r^2 / N` for `0 < N`. -/
theorem one_sub_descFactorial_div_pow_le {N : ℕ} (hN : 0 < N) (r : ℕ) :
    1 - (Nat.descFactorial N r : ℝ) / (N : ℝ) ^ r ≤ (r : ℝ) ^ 2 / (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hPpos : (0 : ℝ) < (N : ℝ) ^ r := pow_pos hNpos r
  rw [show 1 - (Nat.descFactorial N r : ℝ) / (N : ℝ) ^ r =
    ((N : ℝ) ^ r - (Nat.descFactorial N r : ℝ)) / (N : ℝ) ^ r by rw [sub_div, div_self hPpos.ne'],
    div_le_div_iff₀ hPpos hNpos]
  linarith [mul_pow_sub_descFactorial_le N r]

/-- Total-variation bound between uniform expectation over `V ↪ B` and `V → B` for `[0, 1]`-valued
observables. -/
theorem abs_expect_embedding_sub_expect_fun_le {V B : Type*} [Fintype V] [Fintype B]
    [DecidableEq V] (hVB : Fintype.card V ≤ Fintype.card B)
    (hB : 0 < Fintype.card B) (W : (V → B) → ℝ) (hW0 : ∀ φ, 0 ≤ W φ) (hW1 : ∀ φ, W φ ≤ 1) :
    |(𝔼 φ : V ↪ B, W φ) - (𝔼 φ : V → B, W φ)| ≤
      (Fintype.card V : ℝ) ^ 2 / (Fintype.card B : ℝ) := by
  let r := Fintype.card V; let N := Fintype.card B; let I := Fintype.card (V ↪ B)
  have hI_eq : I = Nat.descFactorial N r := Fintype.card_embedding_eq
  have hI_pos : (0 : ℝ) < (I : ℝ) := Nat.cast_pos.mpr (hI_eq ▸ Nat.descFactorial_pos.mpr hVB)
  have hFun : Fintype.card (V → B) = N ^ r := Fintype.card_fun
  have hP_pos : (0 : ℝ) < (N : ℝ) ^ r := pow_pos (Nat.cast_pos.mpr hB) r
  let emb : (V ↪ B) ↪ (V → B) := ⟨fun φ ↦ ⇑φ, fun _ _ h ↦ DFunLike.ext' h⟩
  let S : Finset (V → B) := Finset.univ.map emb
  have hS : S.card = I := Finset.card_map emb
  have hmap : (∑ φ : V ↪ B, W φ) = ∑ φ ∈ S, W φ := (Finset.sum_map Finset.univ emb W).symm
  classical
  have hsplit : (∑ φ : V → B, W φ) = (∑ φ ∈ S, W φ) + ∑ φ ∈ Finset.univ \ S, W φ := by
    rw [← Finset.sum_union Finset.disjoint_sdiff,
      Finset.union_sdiff_of_subset (Finset.subset_univ S)]
  let α : ℝ := (∑ φ ∈ S, W φ) / (I : ℝ); let β : ℝ := (∑ φ ∈ Finset.univ \ S, W φ) / (N : ℝ) ^ r
  have hα0 : 0 ≤ α := div_nonneg (Finset.sum_nonneg fun φ _ ↦ hW0 φ) hI_pos.le
  have hα1 : α ≤ 1 := (div_le_one hI_pos).mpr <| (Finset.sum_le_sum fun φ _ ↦ hW1 φ).trans_eq
    (by rw [Finset.sum_const, nsmul_eq_mul, mul_one, hS])
  have hβ0 : 0 ≤ β := div_nonneg (Finset.sum_nonneg fun φ _ ↦ hW0 φ) hP_pos.le
  have hβ_le : β ≤ 1 - (I : ℝ) / (N : ℝ) ^ r := by
    rw [show 1 - (I : ℝ) / (N : ℝ) ^ r = ((N : ℝ) ^ r - (I : ℝ)) / (N : ℝ) ^ r by
      rw [sub_div, div_self hP_pos.ne'], div_le_div_iff_of_pos_right hP_pos]
    exact (Finset.sum_le_sum fun φ _ ↦ hW1 φ).trans_eq <| by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_sdiff, Finset.inter_univ,
        Finset.card_univ, hFun, hS, Nat.cast_sub (hI_eq ▸ Nat.descFactorial_le_pow N r),
        Nat.cast_pow]
  have hdiff : (𝔼 φ : V ↪ B, W φ) - (𝔼 φ : V → B, W φ) = α * (1 - (I : ℝ) / (N : ℝ) ^ r) - β := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, hFun, Nat.cast_pow, hmap,
      hsplit, add_div]; change α - ((∑ φ ∈ S, W φ) / (N : ℝ) ^ r + β) = _
    rw [← div_mul_cancel₀ (∑ φ ∈ S, W φ) hI_pos.ne']
    change α - (α * (I : ℝ) / (N : ℝ) ^ r + β) = _; ring
  rw [hdiff]
  exact (abs_le.mpr ⟨by linarith [mul_nonneg hα0 (hβ0.trans hβ_le)],
    by linarith [mul_le_mul_of_nonneg_right hα1 (hβ0.trans hβ_le)]⟩).trans
    (hI_eq ▸ one_sub_descFactorial_div_pow_le hB r)

private lemma abs_expect_embedding_bitvec_le {n : ℕ} {α : Type*} [Fintype α]
    (P₁ : (α ↪ (Fin n → ZMod 2)) → Prop) (P₂ : (α → (Fin n → ZMod 2)) → Prop)
    {d₁ : DecidablePred P₁} {d₂ : DecidablePred P₂} (hP : ∀ φ : α ↪ (Fin n → ZMod 2), P₁ φ ↔ P₂ φ)
    {i₁ : Fintype (α ↪ (Fin n → ZMod 2))} {i₂ : Fintype (α → (Fin n → ZMod 2))}
    (hα : Fintype.card α ≤ 2 ^ n) :
    |(@Finset.univ _ i₁).expect (fun φ ↦ @ite ℝ (P₁ φ) (d₁ φ) 1 0) -
      (@Finset.univ _ i₂).expect (fun φ ↦ @ite ℝ (P₂ φ) (d₂ φ) 1 0)| ≤
      (Fintype.card α : ℝ) ^ 2 / (2 : ℝ) ^ n := by
  classical
  have hc : Fintype.card (Fin n → ZMod 2) = 2 ^ n := by simp [ZMod.card]
  have hcR : (Fintype.card (Fin n → ZMod 2) : ℝ) = (2 : ℝ) ^ n := by exact_mod_cast hc
  let W : (α → (Fin n → ZMod 2)) → ℝ := fun φ ↦ if P₂ φ then 1 else 0
  have hl : (@Finset.univ _ i₁).expect (fun φ ↦ @ite ℝ (P₁ φ) (d₁ φ) 1 0) =
      𝔼 φ : α ↪ (Fin n → ZMod 2), W φ := expect_ite_congr fun φ ↦ ite_one_zero_congr (hP φ)
  have hr : (@Finset.univ _ i₂).expect (fun φ ↦ @ite ℝ (P₂ φ) (d₂ φ) 1 0) =
      𝔼 φ : α → (Fin n → ZMod 2), W φ := expect_ite_congr fun _ ↦ ite_one_zero_congr Iff.rfl
  rw [hl, hr, ← hcR]
  convert abs_expect_embedding_sub_expect_fun_le (hc.symm ▸ hα) (hc.symm ▸ Nat.two_pow_pos n) W
    (fun φ ↦ by dsimp [W]; split_ifs <;> norm_num) (fun φ ↦ by dsimp [W]; split_ifs <;> norm_num)

/-- Total-variation comparison between `bhomFixedLeft` and `homFixedLeft` when
`Fintype.card V ≤ 2 ^ n`. -/
theorem abs_bhomFixedLeft_sub_homFixedLeft_le {n : ℕ} {U V : Type*} [Fintype V]
    (G : BipartiteGraph U V) (f : (Fin n → ZMod 2) → ℝ) (ψ : U ↪ (Fin n → ZMod 2))
    (hV : Fintype.card V ≤ 2 ^ n) :
    |bhomFixedLeft G (bipartiteCayleyBip f) ψ - homFixedLeft G (bipartiteCayleyBip f) ψ| ≤
      (Fintype.card V : ℝ) ^ 2 / (2 : ℝ) ^ n := by
  rw [bhomFixedLeft_def, homFixedLeft_def]
  exact abs_expect_embedding_bitvec_le _ _ (fun _ ↦ isBipartiteHom_iff) hV

/-- Total-variation comparison between `rainbowEmbFixedVert` and `homRainbowEmbFixedVert` when
`Nat.card ↥G.edgeSet ≤ 2 ^ n`. -/
theorem abs_rainbowEmbFixedVert_sub_homRainbowEmbFixedVert_le {n d : ℕ} {W : Type*} [Fintype W]
    (G : SimpleGraph W) (f : (Fin n → ZMod 2) → ℝ)
    (φ : W ↪ ↥(TauCeti.hammingBall (0 : Fin n → ZMod 2) d)) (hE : Nat.card ↥G.edgeSet ≤ 2 ^ n) :
    |rainbowEmbFixedVert G (rainbowHammingGraph d f) φ -
      homRainbowEmbFixedVert G (rainbowHammingGraph d f) φ| ≤
      (Nat.card ↥G.edgeSet : ℝ) ^ 2 / (2 : ℝ) ^ n := by
  classical
  have hcE : Nat.card ↥G.edgeSet = Fintype.card ↥G.edgeSet := Nat.card_eq_fintype_card
  rw [rainbowEmbFixedVert_def, homRainbowEmbFixedVert_def, hcE]
  exact abs_expect_embedding_bitvec_le _ _ (fun _ ↦ isRainbowEmbedding_iff) (hcE ▸ hE)

/-! ### 3. Degree-2 Homomorphism Factorization, `LSR → DTH`, & Counterexample -/

/-- Single-right-vertex homomorphism density
$\mathbb{E}_{x \in \mathbb{F}_2^n} [\forall u \in N_G(v), f(\psi(u) + x) = -1]$. -/
noncomputable def rightVertHomDensity {n : ℕ} {U V : Type*} (G : BipartiteGraph U V)
    (f : (Fin n → ZMod 2) → ℝ) (ψ : U ↪ (Fin n → ZMod 2)) (v : V) : ℝ := by
  classical exact 𝔼 x : Fin n → ZMod 2, if ∀ u, G.Adj u v → f (ψ u + x) = -1 then (1 : ℝ) else 0
theorem rightVertHomDensity_def {n : ℕ} {U V : Type*} (G : BipartiteGraph U V)
    (f : (Fin n → ZMod 2) → ℝ) (ψ : U ↪ (Fin n → ZMod 2)) (v : V) :
    rightVertHomDensity G f ψ v = (by classical
      exact 𝔼 x : Fin n → ZMod 2, if ∀ u, G.Adj u v → f (ψ u + x) = -1 then (1 : ℝ) else 0) :=
  by rfl

/-- Exact product factorization of `homFixedLeft G (bipartiteCayleyBip f) ψ` across `v : V`. -/
theorem homFixedLeft_bipartiteCayleyBip_eq_prod {n : ℕ} {U V : Type*} [Fintype V]
    (G : BipartiteGraph U V) (f : (Fin n → ZMod 2) → ℝ) (ψ : U ↪ (Fin n → ZMod 2)) :
    homFixedLeft G (bipartiteCayleyBip f) ψ = ∏ v : V, rightVertHomDensity G f ψ v := by
  classical
  rw [homFixedLeft_def]; simp_rw [rightVertHomDensity_def, Fintype.expect_eq_sum_div_card]
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fun,
    Nat.cast_pow, Fintype.prod_sum]
  congr 1; refine Finset.sum_congr rfl fun φ _ ↦ (ite_one_zero_congr
    ⟨fun h v _ u huv ↦ (bipartiteCayleyBip_adj f (ψ u) (φ v)).mp (h u v huv),
     fun h u v huv ↦ (bipartiteCayleyBip_adj f (ψ u) (φ v)).mpr
       (h v (Finset.mem_univ v) u huv)⟩).trans Finset.prod_boole.symm

/-- A right vertex of degree `0` contributes factor `1` to `rightVertHomDensity`. -/
theorem rightVertHomDensity_of_rightDeg_eq_zero {n : ℕ} {U V : Type*} [Fintype U]
    (G : BipartiteGraph U V) (f : (Fin n → ZMod 2) → ℝ) (ψ : U ↪ (Fin n → ZMod 2)) {v : V}
    (hv : bipRightDeg G v = 0) : rightVertHomDensity G f ψ v = 1 := by
  rw [rightVertHomDensity_def, bipRightDeg_def] at *
  have hempty : bipRightNeighbors G v = ∅ := Finset.card_eq_zero.mp hv
  refine (expect_ite_congr (i₂ := inferInstance) (g := fun _ ↦ 1) fun _ ↦
    ite_one_zero_of_true fun u huv ↦ ?_).trans Fintype.expect_one
  have : u ∈ (∅ : Finset U) := hempty ▸ mem_bipRightNeighbors_iff.mpr huv; simp at this

/-- A right vertex of degree `1` contributes factor `cayleyQ f` for `{1, -1}`-valued `f`. -/
theorem rightVertHomDensity_of_rightDeg_eq_one {n : ℕ} {U V : Type*} [Fintype U]
    (G : BipartiteGraph U V) {f : (Fin n → ZMod 2) → ℝ} (hf : IsBoolPM f)
    (ψ : U ↪ (Fin n → ZMod 2)) {v : V} (hv : bipRightDeg G v = 1) :
    rightVertHomDensity G f ψ v = cayleyQ f := by
  rw [rightVertHomDensity_def]; rw [bipRightDeg_def] at hv
  obtain ⟨u₀, hu₀⟩ := Finset.card_eq_one.mp hv
  have hadj : ∀ u, G.Adj u v ↔ u = u₀ := fun u ↦ by
    rw [← mem_bipRightNeighbors_iff, hu₀, Finset.mem_singleton]
  refine (expect_ite_congr (i₂ := inferInstance) (g := fun x ↦ (1 - f (ψ u₀ + x)) / 2) fun x ↦ by
    rw [ite_one_zero_congr (dc := Classical.propDecidable _)
      (by simp [hadj] : (∀ u, G.Adj u v → f (ψ u + x) = -1) ↔ f (ψ u₀ + x) = -1)]
    rcases isBoolPM_iff.mp hf (ψ u₀ + x) with h1 | h1 <;> (rw [h1]; norm_num)).trans ?_
  have hshift : (𝔼 x : Fin n → ZMod 2, f (ψ u₀ + x)) = fourierCoeff f 0 :=
    fourierCoeff_zero_right f ▸
      Fintype.expect_equiv (Equiv.addLeft (ψ u₀)) (fun x ↦ f (ψ u₀ + x)) f fun _ ↦ rfl
  simp_rw [sub_div, Finset.expect_sub_distrib, Fintype.expect_const, div_eq_mul_inv _ (2 : ℝ),
    ← Finset.expect_mul, hshift, cayleyQ_apply]; ring

/-- A right vertex of degree `2` with distinct neighbors `u₁ ≠ u₂` contributes the normalized
common-neighbor density of `ψ u₁` and `ψ u₂` in `bipartiteCayleyGraph f`. -/
theorem rightVertHomDensity_of_rightDeg_eq_two {n : ℕ} {U V : Type*} [Fintype U]
    (G : BipartiteGraph U V) (f : (Fin n → ZMod 2) → ℝ) (ψ : U ↪ (Fin n → ZMod 2)) {v : V}
    {u₁ u₂ : U} (hne : u₁ ≠ u₂) (hu₁ : G.Adj u₁ v) (hu₂ : G.Adj u₂ v)
    (hv : bipRightDeg G v = 2) :
    rightVertHomDensity G f ψ v =
      (((bipartiteCayleyGraph f).neighborFinset (Sum.inl (ψ u₁)) ∩
          (bipartiteCayleyGraph f).neighborFinset (Sum.inl (ψ u₂))).card : ℝ) / (2 : ℝ) ^ n := by
  classical
  rw [rightVertHomDensity_def, commonNeighbors_bipartiteCayleyGraph_inl_card]
  rw [bipRightDeg_def] at hv
  have hpair : bipRightNeighbors G v = {u₁, u₂} := (Finset.eq_of_subset_of_card_le (fun u hu ↦ by
    rcases Finset.mem_insert.mp hu with rfl | hu'
    · exact mem_bipRightNeighbors_iff.mpr hu₁
    · rw [Finset.mem_singleton.mp hu']; exact mem_bipRightNeighbors_iff.mpr hu₂)
    (by rw [hv, Finset.card_pair hne])).symm
  refine (expect_ite_congr (i₂ := inferInstance)
    (g := fun x ↦ if f (ψ u₁ + x) = -1 ∧ f (ψ u₂ + x) = -1 then (1 : ℝ) else 0) fun _ ↦
      ite_one_zero_congr <| by simp only [← mem_bipRightNeighbors_iff, hpair,
        Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]).trans ?_
  rw [Fintype.expect_eq_sum_div_card, Finset.sum_boole]
  congr 1; · (congr 1; congr 1; ext x; simp)
  · simp [ZMod.card]

private lemma abs_prod_sub_pow_le {α : Type*} (s : Finset α) (a : α → ℝ) {p δ : ℝ}
    (hp : 0 ≤ p) (hδ : 0 ≤ δ) (ha : ∀ v ∈ s, |a v - p| ≤ δ) :
    |(∏ v ∈ s, a v) - p ^ s.card| ≤ (p + δ) ^ s.card - p ^ s.card := by
  classical
  revert ha; refine Finset.induction_on s (by simp) fun v₀ s hv₀ ih hsa ↦ ?_
  rw [Finset.prod_insert hv₀, Finset.card_insert_of_notMem hv₀, pow_succ', pow_succ']
  have hv0 := hsa v₀ (Finset.mem_insert_self v₀ s)
  have ih' := ih fun v hv ↦ hsa v (Finset.mem_insert_of_mem hv)
  have hav0 : |a v₀| ≤ p + δ := by
    have := abs_add_le (a v₀ - p) p; rw [sub_add_cancel, abs_of_nonneg hp] at this; linarith
  calc |a v₀ * ∏ v ∈ s, a v - p * p ^ s.card|
      = |a v₀ * ((∏ v ∈ s, a v) - p ^ s.card) + (a v₀ - p) * p ^ s.card| := by ring_nf
    _ ≤ |a v₀| * |(∏ v ∈ s, a v) - p ^ s.card| + |a v₀ - p| * p ^ s.card :=
        (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hp _)])
    _ ≤ (p + δ) * ((p + δ) ^ s.card - p ^ s.card) + δ * p ^ s.card :=
        add_le_add (mul_le_mul hav0 ih' (abs_nonneg _) (by linarith))
          (mul_le_mul_of_nonneg_right hv0 (pow_nonneg hp s.card))
    _ = (p + δ) * (p + δ) ^ s.card - p * p ^ s.card := by ring

private lemma one_add_div_pow_sub_one_lt {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) {k : ℕ}
    (hk : 1 ≤ k) : (1 + ε / (2 * Real.exp 1 * (k : ℝ))) ^ k - 1 < ε := by
  have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  let t : ℝ := ε / (2 * Real.exp 1)
  have ht_pos : 0 ≤ t := by dsimp [t]; positivity
  have ht_half : t ≤ 1 / 2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hstep1 : (1 + ε / (2 * Real.exp 1 * (k : ℝ))) ^ k ≤ Real.exp t := by
    rw [show 1 + ε / (2 * Real.exp 1 * (k : ℝ)) = t / (k : ℝ) + 1 by
      dsimp [t]; rw [div_div]; ring]
    refine (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) k).trans_eq ?_
    rw [← Real.exp_nat_mul, mul_div_cancel₀ t hk_pos.ne']
  have hle : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
  have h1 := mul_le_mul_of_nonneg_right hle (Real.exp_pos t).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h1
  have h1sub : (1 - t) * (Real.exp t - 1) ≤ t := by
    calc (1 - t) * (Real.exp t - 1) = (1 - t) * Real.exp t - (1 - t) := by ring
      _ ≤ 1 - (1 - t) := sub_le_sub_right h1 _
      _ = t := by ring
  have hhalf : (1 / 2 : ℝ) * (Real.exp t - 1) ≤ (1 - t) * (Real.exp t - 1) :=
    mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr (Real.one_le_exp ht_pos))
  have h2t : 2 * t < ε := by
    rw [show 2 * t = ε / Real.exp 1 by dsimp [t]; field_simp]; exact div_lt_self hε0 (by linarith)
  linarith

/-- Per-graph all-maps degree-2 homomorphism bound under `HasLocalStrongRegularity`. -/
theorem abs_homFixedLeft_sub_cayleyPQ_lt {n d : ℕ} {ε : ℝ} {f : (Fin n → ZMod 2) → ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) {U V : Type*} [Fintype U] [Fintype V] (G : BipartiteGraph U V)
    (hG : HasMaxRightDegLE 2 G) (ψ : U ↪ (Fin n → ZMod 2)) (hψ : HasDiamLE d (Set.range ψ))
    (hlsr : HasLocalStrongRegularity d
      (ε * cayleyP f / (2 * Real.exp 1 * (max (bipRightDegFinset G 2).card 1 : ℕ))) f) :
    |homFixedLeft G (bipartiteCayleyBip f) ψ -
      (cayleyP f) ^ (bipRightDegFinset G 2).card * (cayleyQ f) ^ (bipRightDegFinset G 1).card| <
      ε * (cayleyP f) ^ (bipRightDegFinset G 2).card * (cayleyQ f) ^ (bipRightDegFinset G 1).card :=
  by
  classical
  rcases hasLocalStrongRegularity_iff.mp hlsr with ⟨hf, hf0, hreg⟩
  have hp : 0 < cayleyP f := cayleyP_pos_of_abs_lt_half hf0
  have hq : 0 < cayleyQ f := cayleyQ_pos_of_abs_lt_half hf0
  let s₂ := bipRightDegFinset G 2; let s₁ := bipRightDegFinset G 1
  have hprod : homFixedLeft G (bipartiteCayleyBip f) ψ =
      (∏ v ∈ s₂, rightVertHomDensity G f ψ v) * (cayleyQ f) ^ s₁.card := by
    rw [homFixedLeft_bipartiteCayleyBip_eq_prod, ← Finset.prod_fiberwise_of_maps_to
      (g := bipRightDeg G) (t := ({2, 1, 0} : Finset ℕ)) (fun v _ ↦ by
        have := hasMaxRightDegLE_iff.mp hG v; simp; omega)]
    simp only [Finset.prod_insert (by decide : (2 : ℕ) ∉ ({1, 0} : Finset ℕ)),
      Finset.prod_insert (by decide : (1 : ℕ) ∉ ({0} : Finset ℕ)), Finset.prod_singleton,
      ← bipRightDegFinset_def]
    rw [Finset.prod_congr rfl (fun v hv ↦ rightVertHomDensity_of_rightDeg_eq_one G hf ψ
        (mem_bipRightDegFinset_iff.mp hv)), Finset.prod_const,
      Finset.prod_eq_one (fun v hv ↦ rightVertHomDensity_of_rightDeg_eq_zero G f ψ
        (mem_bipRightDegFinset_iff.mp hv)), mul_one]
  rw [hprod, ← sub_mul, abs_mul, abs_of_pos (pow_pos hq s₁.card)]
  refine mul_lt_mul_of_pos_right ?_ (pow_pos hq s₁.card)
  rcases Nat.eq_zero_or_pos s₂.card with hs2 | hs2
  · rw [Finset.card_eq_zero.mp hs2, hs2]
    simp only [Finset.prod_empty, pow_zero, sub_self, abs_zero, mul_one]; exact hε0
  · let δ : ℝ := ε * cayleyP f / (2 * Real.exp 1 * (s₂.card : ℝ))
    have hδ : 0 < δ := div_pos (mul_pos hε0 hp) (mul_pos (by positivity) (Nat.cast_pos.mpr hs2))
    have hv_le : ∀ v ∈ s₂, |rightVertHomDensity G f ψ v - cayleyP f| ≤ δ := fun v hv ↦ by
      have hdeg : bipRightDeg G v = 2 := mem_bipRightDegFinset_iff.mp hv
      obtain ⟨u₁, u₂, hne, hpair⟩ := Finset.card_eq_two.mp (bipRightDeg_def G v ▸ hdeg)
      have hu₁ : G.Adj u₁ v :=
        mem_bipRightNeighbors_iff.mp (hpair ▸ Finset.mem_insert_self u₁ {u₂})
      have hu₂ : G.Adj u₂ v := mem_bipRightNeighbors_iff.mp
        (hpair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self u₂))
      rw [rightVertHomDensity_of_rightDeg_eq_two G f ψ hne hu₁ hu₂ hdeg]
      have hlt := hreg (ψ u₁) (ψ u₂) (fun h ↦ hne (ψ.injective h))
        (hasDiamLE_iff.mp hψ ⟨u₁, rfl⟩ ⟨u₂, rfl⟩)
      rw [Nat.max_eq_left hs2] at hlt; exact hlt.le
    calc |(∏ v ∈ s₂, rightVertHomDensity G f ψ v) - (cayleyP f) ^ s₂.card|
        ≤ (cayleyP f + δ) ^ s₂.card - (cayleyP f) ^ s₂.card :=
          abs_prod_sub_pow_le s₂ _ hp.le hδ.le hv_le
      _ = (cayleyP f) ^ s₂.card * ((1 + ε / (2 * Real.exp 1 * (s₂.card : ℝ))) ^ s₂.card - 1) := by
          rw [show cayleyP f + δ = cayleyP f * (1 + ε / (2 * Real.exp 1 * (s₂.card : ℝ))) by
            dsimp [δ]; rw [mul_div_right_comm]; ring, mul_pow]; ring
      _ < ε * (cayleyP f) ^ s₂.card := by
          rw [mul_comm ε]
          exact mul_lt_mul_of_pos_left (one_add_div_pow_sub_one_lt hε0 hε1 hs2)
            (pow_pos hp s₂.card)

private lemma nat_lt_two_pow (n : ℕ) : n < 2 ^ n := by
  induction n with | zero => simp | succ n ih => rw [pow_succ]; omega

/-- Asymptotic quasi-random implication `LSR →_asymp HasBoundedDegTwoHom M`. -/
theorem asymptoticQRImplies_lsr_boundedDegTwoHom (M : ℕ) :
    AsymptoticQRImplies (@HasLocalStrongRegularity) (fun ⦃_⦄ ↦ HasBoundedDegTwoHom M) := by
  rw [asymptoticQRImplies_def]; intro d _ ε hε η hη
  let ε₀ : ℝ := min (ε / 2) 1; let c : ℝ := min (η / 2) 1
  have hε₀ : 0 < ε₀ := lt_min (half_pos hε) zero_lt_one
  have hc0 : 0 < c := lt_min (half_pos hη) zero_lt_one
  let δ : ℝ := ε₀ * (η / 2) / (2 * Real.exp 1 * (max M 1 : ℕ))
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (max (M : ℝ) ((M : ℝ) ^ 2 / ((ε / 2) * c ^ (2 * M))))
  refine ⟨δ, N₀, div_pos (mul_pos hε₀ (half_pos hη)) (by positivity), fun n hn f hf0 hlsr ↦ ?_⟩
  rcases hasLocalStrongRegularity_iff.mp hlsr with ⟨hf, hf0_lt, _⟩
  refine hasBoundedDegTwoHom_iff.mpr ⟨hf, hf0_lt, fun _ _ G hG hvM ψ hψ ↦ ?_⟩
  have hp_ge : η / 2 ≤ cayleyP f := by rw [cayleyP_apply]; linarith [(abs_le.mp hf0).2]
  have hq_ge : η / 2 ≤ cayleyQ f := by rw [cayleyQ_apply]; linarith [(abs_le.mp hf0).2]
  have hp0 : 0 ≤ cayleyP f := (cayleyP_pos_of_abs_lt_half hf0_lt).le
  have hq0 : 0 ≤ cayleyQ f := (cayleyQ_pos_of_abs_lt_half hf0_lt).le
  have hD₂ : (bipRightDegFinset G 2).card ≤ M := (Finset.card_le_univ _).trans (by simpa using hvM)
  have hD₁ : (bipRightDegFinset G 1).card ≤ M := (Finset.card_le_univ _).trans (by simpa using hvM)
  have hden : (0 : ℝ) < 2 * Real.exp 1 * (max (bipRightDegFinset G 2).card 1 : ℕ) := by positivity
  have hδ : δ ≤ ε₀ * cayleyP f / (2 * Real.exp 1 * (max (bipRightDegFinset G 2).card 1 : ℕ)) :=
    (div_le_div_of_nonneg_left (by positivity) hden (mul_le_mul_of_nonneg_left
      (by exact_mod_cast max_le_max hD₂ (le_refl 1)) (by positivity))).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp_ge hε₀.le) hden.le)
  have hhom : |homFixedLeft G (bipartiteCayleyBip f) ψ -
      (cayleyP f) ^ (bipRightDegFinset G 2).card * (cayleyQ f) ^ (bipRightDegFinset G 1).card| <
      (ε / 2) * (cayleyP f) ^ (bipRightDegFinset G 2).card *
        (cayleyQ f) ^ (bipRightDegFinset G 1).card := by
    refine (abs_homFixedLeft_sub_cayleyPQ_lt hε₀ (min_le_right _ _) G hG ψ hψ
      (hlsr.mono_eps hδ)).trans_le ?_
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_right (min_le_left _ _)
      (mul_nonneg (pow_nonneg hp0 _) (pow_nonneg hq0 _))
  have h2n : max (M : ℝ) ((M : ℝ) ^ 2 / ((ε / 2) * c ^ (2 * M))) < (2 : ℝ) ^ n := by
    have : (N₀ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    have : (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast nat_lt_two_pow n
    linarith
  have hM2n : M < 2 ^ n := by exact_mod_cast (le_max_left _ _).trans_lt h2n
  have htv : |bhomFixedLeft G (bipartiteCayleyBip f) ψ -
      homFixedLeft G (bipartiteCayleyBip f) ψ| ≤ (M : ℝ) ^ 2 / (2 : ℝ) ^ n := by
    refine (abs_bhomFixedLeft_sub_homFixedLeft_le G f ψ (by simpa using hvM.trans hM2n.le)).trans ?_
    rw [Fintype.card_fin]
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hvM) 2) (by positivity)
  have hcpq : c ^ (2 * M) ≤
      (cayleyP f) ^ (bipRightDegFinset G 2).card * (cayleyQ f) ^ (bipRightDegFinset G 1).card := by
    rw [two_mul, pow_add]
    exact mul_le_mul
      ((pow_le_pow_of_le_one hc0.le (min_le_right _ _) hD₂).trans
        (pow_le_pow_left₀ hc0.le ((min_le_left _ _).trans hp_ge) _))
      ((pow_le_pow_of_le_one hc0.le (min_le_right _ _) hD₁).trans
        (pow_le_pow_left₀ hc0.le ((min_le_left _ _).trans hq_ge) _))
      (pow_nonneg hc0.le M) (pow_nonneg hp0 _)
  have hdiv : (M : ℝ) ^ 2 / ((ε / 2) * c ^ (2 * M)) < (2 : ℝ) ^ n :=
    (le_max_right _ _).trans_lt h2n
  have hM2_lt : (M : ℝ) ^ 2 < ((ε / 2) * c ^ (2 * M)) * (2 : ℝ) ^ n := by
    rw [mul_comm]; exact (div_lt_iff₀ (by positivity)).mp hdiv
  have hM2 : (M : ℝ) ^ 2 / (2 : ℝ) ^ n ≤ (ε / 2) * (cayleyP f) ^ (bipRightDegFinset G 2).card *
      (cayleyQ f) ^ (bipRightDegFinset G 1).card := by
    rw [div_le_iff₀ (by positivity), mul_assoc (ε / 2)]
    exact hM2_lt.le.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hcpq (by positivity)) (by positivity))
  linarith [abs_sub_le (bhomFixedLeft G (bipartiteCayleyBip f) ψ)
    (homFixedLeft G (bipartiteCayleyBip f) ψ)
    ((cayleyP f) ^ (bipRightDegFinset G 2).card * (cayleyQ f) ^ (bipRightDegFinset G 1).card)]

private lemma innerProdBool_two_eval (x : Fin 4 → ZMod 2) :
    innerProdBool 2 x = (-1 : ℝ) ^ (x 0 * x 2 + x 1 * x 3).val := by
  rw [innerProdBool_apply, Fin.sum_univ_two]; rfl
private lemma neg_one_pow_zmod2_val_eq_neg_one (z : ZMod 2) : (-1 : ℝ) ^ z.val = -1 ↔ z = 1 := by
  rcases zmod2_eq_zero_or_one z with rfl | rfl <;> [norm_num; norm_num [zmod2_val_one]]
private lemma neg_one_pow_zmod2_val_inj (z w : ZMod 2) :
    (-1 : ℝ) ^ z.val = (-1 : ℝ) ^ w.val ↔ z = w := by
  rcases zmod2_eq_zero_or_one z with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one w with rfl | rfl <;>
    [norm_num; norm_num [zmod2_val_one]; norm_num [zmod2_val_one]; norm_num]
private lemma innerProdBool_two_common_neighbor {x : Fin 4 → ZMod 2}
    (h0 : innerProdBool 2 (0 + x) = -1) (h1 : innerProdBool 2 (Pi.single 0 1 + x) = -1) :
    x 1 = 1 ∧ x 2 = 0 ∧ x 3 = 1 := by
  rw [zero_add, innerProdBool_two_eval, neg_one_pow_zmod2_val_eq_neg_one] at h0
  rw [innerProdBool_two_eval, neg_one_pow_zmod2_val_eq_neg_one] at h1
  revert x h0 h1; decide
private lemma fourierCoeff_innerProdBool_two_zero : fourierCoeff (innerProdBool 2) 0 = 1 / 4 := by
  rw [fourierCoeff_innerProdBool 2 0]; norm_num

/-- Counterexample on `n = 4` (`f = innerProdBool 2`) and $K_{2, 3}$: `innerProdBool 2` fails
literal `HasDegTwoHom d ε` for every `d ≥ 1` and `ε ≤ 1`. -/
theorem not_hasDegTwoHom_innerProdBool_two {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε : ε ≤ 1) :
    ¬ HasDegTwoHom d ε (innerProdBool 2) := by
  intro hdth
  let G : BipartiteGraph (Fin 2) (Fin 3) := BipartiteGraph.completeGraph (Fin 2) (Fin 3)
  have hne : (0 : Fin 4 → ZMod 2) ≠ Pi.single 0 1 := fun h ↦ by
    have := congrFun h 0; simp at this
  let ψ := pairEmb hne
  have hdeg : ∀ v : Fin 3, bipRightDeg G v = 2 := fun v ↦ rightDeg_completeBip (U := Fin 2) v
  have hv : (3 : ℝ) ≤ (2 : ℝ) ^ (((2 * 2 : ℕ) : ℝ) / 2) := by
    rw [show (((2 * 2 : ℕ) : ℝ) / 2) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
  have hdiam : HasDiamLE d (Set.range ψ) := hasDiamLE_pairEmb hne <|
    (by rw [hammingDist_zero_left]
        decide : hammingDist (0 : Fin 4 → ZMod 2) (Pi.single 0 1) ≤ 1).trans hd
  have hbhom_zero : bhomFixedLeft G (bipartiteCayleyBip (innerProdBool 2)) ψ = 0 := by
    rw [bhomFixedLeft_def]
    refine (expect_ite_congr (i₂ := inferInstance) (g := fun _ ↦ 0) fun φ ↦
      ite_one_zero_of_false fun hhom ↦ ?_).trans (by simp)
    have hc : ∀ v : Fin 3, (φ v) 1 = 1 ∧ (φ v) 2 = 0 ∧ (φ v) 3 = 1 := fun v ↦
      innerProdBool_two_common_neighbor
        ((bipartiteCayleyBip_adj _ _ _).mp (isBipartiteHom_iff.mp hhom 0 v trivial))
        ((bipartiteCayleyBip_adj _ _ _).mp (isBipartiteHom_iff.mp hhom 1 v trivial))
    have hinj : Function.Injective (fun v : Fin 3 ↦ (φ v) 0) := fun v w hvw ↦ φ.injective <| by
      ext k; fin_cases k <;> [exact hvw; exact (hc v).1.trans (hc w).1.symm;
        exact (hc v).2.1.trans (hc w).2.1.symm; exact (hc v).2.2.trans (hc w).2.2.symm]
    have hle := Fintype.card_le_of_injective _ hinj; simp [ZMod.card] at hle
  have hbound := (hasDegTwoHom_iff.mp hdth).2.2 2 3 G
    (hasMaxRightDegLE_iff.mpr fun v ↦ (hdeg v).le) hv ψ hdiam
  rw [hbhom_zero, show (bipRightDegFinset G 2).card = 3 by
      rw [show bipRightDegFinset G 2 = Finset.univ by ext v; simp [hdeg v]]; simp,
    show (bipRightDegFinset G 1).card = 0 by
      rw [show bipRightDegFinset G 1 = ∅ by ext v; simp [hdeg v]]; simp,
    cayleyP_apply, fourierCoeff_innerProdBool_two_zero] at hbound
  norm_num at hbound; linarith

/-- `HasLocalStrongRegularity` does not uniformly imply literal `HasDegTwoHom`. -/
theorem not_quasiRandomImplies_lsr_degTwoHom :
    ¬ QuasiRandomImplies (@HasLocalStrongRegularity) (@HasDegTwoHom) := by
  intro himp; rw [quasiRandomImplies_def] at himp
  obtain ⟨δ, _, h⟩ := himp (le_refl 1) zero_lt_one
  have hinf : HasBalancedInfluences 1 (2 * δ) (innerProdBool 2) :=
    (hasExactBalancedInfluences_iff_forall_pos.mp
      (hasExactBalancedInfluences_innerProdBool (le_refl 2) 1)) (2 * δ) (by positivity)
  exact not_hasDegTwoHom_innerProdBool_two (le_refl 1) (le_refl 1)
    (h (innerProdBool 2) hinf.hasLocalStrongRegularity)

/-! ### 4. Graph Subdivision, Subgraph Multinomial Lemma, `DTH → RAIN`, & Counterexamples -/

/-- Smaller endpoint of an edge `e : ↥G.edgeSet` in `G : SimpleGraph (Fin m)`. -/
def edgeMin {m : ℕ} {G : SimpleGraph (Fin m)} (e : ↥G.edgeSet) : Fin m :=
  Sym2.lift ⟨min, min_comm⟩ e.1
theorem edgeMin_def {m : ℕ} {G : SimpleGraph (Fin m)} (e : ↥G.edgeSet) :
    edgeMin e = Sym2.lift ⟨min, min_comm⟩ e.1 := by rfl

/-- Larger endpoint of an edge `e : ↥G.edgeSet` in `G : SimpleGraph (Fin m)`. -/
def edgeMax {m : ℕ} {G : SimpleGraph (Fin m)} (e : ↥G.edgeSet) : Fin m :=
  Sym2.lift ⟨max, max_comm⟩ e.1
theorem edgeMax_def {m : ℕ} {G : SimpleGraph (Fin m)} (e : ↥G.edgeSet) :
    edgeMax e = Sym2.lift ⟨max, max_comm⟩ e.1 := by rfl

/-- Strict ordering `edgeMin e < edgeMax e` for every edge `e : ↥G.edgeSet`. -/
theorem edgeMin_lt_edgeMax {m : ℕ} {G : SimpleGraph (Fin m)} (e : ↥G.edgeSet) :
    edgeMin e < edgeMax e := by
  rcases e with ⟨s, hs⟩; induction s using Sym2.ind with | _ u v =>
    exact min_lt_max.mpr (G.ne_of_adj (G.mem_edgeSet.mp hs))

/-- Reconstruction `e.1 = s(edgeMin e, edgeMax e)` for every edge `e : ↥G.edgeSet`. -/
theorem sym2_edgeMin_edgeMax {m : ℕ} {G : SimpleGraph (Fin m)} (e : ↥G.edgeSet) :
    s(edgeMin e, edgeMax e) = e.1 := by
  rcases e with ⟨s, _⟩; induction s using Sym2.ind with | _ u v =>
    change s(min u v, max u v) = s(u, v); rcases le_total u v with huv | hvu
    · rw [min_eq_left huv, max_eq_right huv]
    · rw [min_eq_right hvu, max_eq_left hvu, Sym2.eq_swap]

/-- Subgraph relation `H ≤ G` between `BipartiteGraph`s on shared vertex sets `U, V`. -/
def IsBipartiteSubgraph {U V : Type*} (H G : BipartiteGraph U V) : Prop :=
  ∀ u v, H.Adj u v → G.Adj u v
theorem isBipartiteSubgraph_def {U V : Type*} (H G : BipartiteGraph U V) :
    IsBipartiteSubgraph H G = ∀ u v, H.Adj u v → G.Adj u v := by rfl
@[simp, grind =] theorem isBipartiteSubgraph_iff {U V : Type*} {H G : BipartiteGraph U V} :
    IsBipartiteSubgraph H G ↔ ∀ u v, H.Adj u v → G.Adj u v := by exact Iff.rfl

/-- Bipartite subdivision $\mathrm{Subdiv}(G)$ with left part `Fin m` and right part `↥G.edgeSet`.
-/
def subdivBipartite {m : ℕ} (G : SimpleGraph (Fin m)) : BipartiteGraph (Fin m) ↥G.edgeSet :=
  BipartiteGraph.ofAdj (fun w e ↦ w = edgeMin e ∨ w = edgeMax e)
theorem subdivBipartite_def {m : ℕ} (G : SimpleGraph (Fin m)) :
    subdivBipartite G = BipartiteGraph.ofAdj (fun w e ↦ w = edgeMin e ∨ w = edgeMax e) := by rfl
@[simp, grind =] theorem subdivBipartite_adj {m : ℕ} (G : SimpleGraph (Fin m)) (w : Fin m)
    (e : ↥G.edgeSet) : (subdivBipartite G).Adj w e ↔ w = edgeMin e ∨ w = edgeMax e := by
  rw [subdivBipartite, BipartiteGraph.ofAdj_adj]

/-- Subgraph of `subdivBipartite G` specified by endpoint booleans `τ : ↥G.edgeSet → Bool × Bool`.
-/
def subdivSubgraph {m : ℕ} (G : SimpleGraph (Fin m)) (τ : ↥G.edgeSet → Bool × Bool) :
    BipartiteGraph (Fin m) ↥G.edgeSet :=
  BipartiteGraph.ofAdj (fun w e ↦ ((τ e).1 = true ∧ w = edgeMin e) ∨
    ((τ e).2 = true ∧ w = edgeMax e))
theorem subdivSubgraph_def {m : ℕ} (G : SimpleGraph (Fin m)) (τ : ↥G.edgeSet → Bool × Bool) :
    subdivSubgraph G τ = BipartiteGraph.ofAdj (fun w e ↦
      ((τ e).1 = true ∧ w = edgeMin e) ∨ ((τ e).2 = true ∧ w = edgeMax e)) := by rfl
@[simp, grind =] theorem subdivSubgraph_adj {m : ℕ} (G : SimpleGraph (Fin m))
    (τ : ↥G.edgeSet → Bool × Bool) (w : Fin m) (e : ↥G.edgeSet) :
    (subdivSubgraph G τ).Adj w e ↔
      ((τ e).1 = true ∧ w = edgeMin e) ∨ ((τ e).2 = true ∧ w = edgeMax e) := by
  rw [subdivSubgraph, BipartiteGraph.ofAdj_adj]

/-- Every `subdivSubgraph G τ` is a subgraph of `subdivBipartite G`. -/
theorem subdivSubgraph_isBipartiteSubgraph {m : ℕ} (G : SimpleGraph (Fin m))
    (τ : ↥G.edgeSet → Bool × Bool) :
    IsBipartiteSubgraph (subdivSubgraph G τ) (subdivBipartite G) := by
  intro w e h
  rcases (subdivSubgraph_adj G τ w e).mp h with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact (subdivBipartite_adj G _ e).mpr (Or.inl rfl)
  · exact (subdivBipartite_adj G _ e).mpr (Or.inr rfl)

/-- Bijection between `↥G.edgeSet → Bool × Bool` and subgraphs of `subdivBipartite G`. -/
noncomputable def subdivSubgraphEquiv {m : ℕ} (G : SimpleGraph (Fin m)) :
    (↥G.edgeSet → Bool × Bool) ≃
      {H : BipartiteGraph (Fin m) ↥G.edgeSet // IsBipartiteSubgraph H (subdivBipartite G)} where
  toFun τ := ⟨subdivSubgraph G τ, subdivSubgraph_isBipartiteSubgraph G τ⟩
  invFun H := by
    classical exact fun e ↦ (decide (H.1.Adj (edgeMin e) e), decide (H.1.Adj (edgeMax e) e))
  left_inv τ := by
    classical ext e <;> [simp [(edgeMin_lt_edgeMax e).ne]; simp [(edgeMin_lt_edgeMax e).ne']]
  right_inv := by
    classical rintro ⟨H, hH⟩; apply Subtype.ext; apply BipartiteGraph.ext_adj; intro w e
    simp only [subdivSubgraph_adj, decide_eq_true_eq]
    refine ⟨by rintro (⟨h1, rfl⟩ | ⟨h2, rfl⟩) <;> assumption, fun hw ↦ ?_⟩
    rcases (subdivBipartite_adj G w e).mp (hH w e hw) with rfl | rfl <;>
      [exact Or.inl ⟨hw, rfl⟩; exact Or.inr ⟨hw, rfl⟩]

private lemma rightDeg_subdivSubgraph {m : ℕ} (G : SimpleGraph (Fin m))
    (τ : ↥G.edgeSet → Bool × Bool) (e : ↥G.edgeSet) :
    bipRightDeg (subdivSubgraph G τ) e =
      (if (τ e).1 then 1 else 0) + (if (τ e).2 then 1 else 0) := by
  have hne := (edgeMin_lt_edgeMax e).ne
  rw [bipRightDeg_def]; rcases hτ : τ e with ⟨b₁, b₂⟩; cases b₁ <;> cases b₂
  · rw [show bipRightNeighbors (subdivSubgraph G τ) e = ∅ by ext; simp [hτ]]; simp
  · rw [show bipRightNeighbors (subdivSubgraph G τ) e = {edgeMax e} by ext; simp [hτ]]; simp
  · rw [show bipRightNeighbors (subdivSubgraph G τ) e = {edgeMin e} by ext; simp [hτ]]; simp
  · rw [show bipRightNeighbors (subdivSubgraph G τ) e = {edgeMin e, edgeMax e} by ext; simp [hτ],
      Finset.card_pair hne]; simp

/-- Every `subdivSubgraph G τ` has maximum right degree at most `2`. -/
theorem hasMaxRightDegLE_subdivSubgraph {m : ℕ} (G : SimpleGraph (Fin m))
    (τ : ↥G.edgeSet → Bool × Bool) : HasMaxRightDegLE 2 (subdivSubgraph G τ) :=
  hasMaxRightDegLE_iff.mpr fun e ↦ by
    rw [rightDeg_subdivSubgraph]; split_ifs <;> omega

section SubdivFinset
variable {m : ℕ} (G : SimpleGraph (Fin m)) [Fintype ↥G.edgeSet]

/-- Right vertices of degree `2` in `subdivSubgraph G τ` (`τ e = (true, true)`). -/
def subdivDegTwoSet (τ : ↥G.edgeSet → Bool × Bool) : Finset ↥G.edgeSet :=
  Finset.univ.filter (fun e ↦ τ e = (true, true))
/-- Right vertices of degree `1` in `subdivSubgraph G τ` incident to `edgeMin e`. -/
def subdivDegLeftSet (τ : ↥G.edgeSet → Bool × Bool) : Finset ↥G.edgeSet :=
  Finset.univ.filter (fun e ↦ τ e = (true, false))
/-- Right vertices of degree `1` in `subdivSubgraph G τ` incident to `edgeMax e`. -/
def subdivDegRightSet (τ : ↥G.edgeSet → Bool × Bool) : Finset ↥G.edgeSet :=
  Finset.univ.filter (fun e ↦ τ e = (false, true))
/-- Right vertices of degree `1` in `H` incident to `edgeMin`. -/
noncomputable def subdivSubgraphDegLeft (H : BipartiteGraph (Fin m) ↥G.edgeSet) :
    Finset ↥G.edgeSet := by
  classical exact Finset.univ.filter (fun e ↦ bipRightDeg H e = 1 ∧ H.Adj (edgeMin e) e)
/-- Right vertices of degree `1` in `H` incident to `edgeMax`. -/
noncomputable def subdivSubgraphDegRight (H : BipartiteGraph (Fin m) ↥G.edgeSet) :
    Finset ↥G.edgeSet := by
  classical exact Finset.univ.filter (fun e ↦ bipRightDeg H e = 1 ∧ H.Adj (edgeMax e) e)

private lemma rightDegFinset_two_subdivSubgraph (τ : ↥G.edgeSet → Bool × Bool) :
    bipRightDegFinset (subdivSubgraph G τ) 2 = subdivDegTwoSet G τ := by
  ext e; simp only [mem_bipRightDegFinset_iff, rightDeg_subdivSubgraph,
    subdivDegTwoSet, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases τ e with ⟨b₁, b₂⟩; cases b₁ <;> cases b₂ <;> simp

private lemma card_rightDegFinset_one_subdivSubgraph (τ : ↥G.edgeSet → Bool × Bool) :
    (bipRightDegFinset (subdivSubgraph G τ) 1).card =
      (subdivDegLeftSet G τ).card + (subdivDegRightSet G τ).card := by
  have hunion : bipRightDegFinset (subdivSubgraph G τ) 1 =
      subdivDegLeftSet G τ ∪ subdivDegRightSet G τ := by
    ext e; simp only [mem_bipRightDegFinset_iff, rightDeg_subdivSubgraph,
      Finset.mem_union, subdivDegLeftSet, subdivDegRightSet, Finset.mem_filter, Finset.mem_univ,
      true_and]; rcases τ e with ⟨b₁, b₂⟩; cases b₁ <;> cases b₂ <;> simp
  rw [hunion, Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun e hL hR ↦ by
    simp only [subdivDegLeftSet, subdivDegRightSet, Finset.mem_filter, Finset.mem_univ,
      true_and] at hL hR; rw [hL] at hR; simp at hR)]

private lemma subdivSubgraphDegLeft_eq (τ : ↥G.edgeSet → Bool × Bool) :
    subdivSubgraphDegLeft G (subdivSubgraph G τ) = subdivDegLeftSet G τ := by
  classical ext e; simp only [subdivSubgraphDegLeft, subdivDegLeftSet, Finset.mem_filter,
    Finset.mem_univ, true_and, rightDeg_subdivSubgraph, subdivSubgraph_adj]
  have hne := (edgeMin_lt_edgeMax e).ne; rcases τ e with ⟨b₁, b₂⟩; cases b₁ <;> cases b₂ <;>
    simp [hne]

private lemma subdivSubgraphDegRight_eq (τ : ↥G.edgeSet → Bool × Bool) :
    subdivSubgraphDegRight G (subdivSubgraph G τ) = subdivDegRightSet G τ := by
  classical ext e; simp only [subdivSubgraphDegRight, subdivDegRightSet, Finset.mem_filter,
    Finset.mem_univ, true_and, rightDeg_subdivSubgraph, subdivSubgraph_adj]
  have hne := (edgeMin_lt_edgeMax e).ne'; rcases τ e with ⟨b₁, b₂⟩; cases b₁ <;> cases b₂ <;>
    simp [hne]

private lemma prod_subdiv_four_part {R : Type*} [CommMonoid R] (g : Bool × Bool → R)
    (hg0 : g (false, false) = 1) (τ : ↥G.edgeSet → Bool × Bool) :
    ∏ e : ↥G.edgeSet, g (τ e) = g (true, true) ^ (subdivDegTwoSet G τ).card *
      g (true, false) ^ (subdivDegLeftSet G τ).card *
      g (false, true) ^ (subdivDegRightSet G τ).card := by
  rw [← Finset.prod_fiberwise' Finset.univ τ g, Fintype.prod_prod_type]
  simp only [Fintype.prod_bool, Finset.prod_const, hg0, one_pow, mul_one, subdivDegTwoSet,
    subdivDegLeftSet, subdivDegRightSet]

/-- Four-part multinomial subgraph expansion over `τ : ↥G.edgeSet → Bool × Bool`. -/
theorem sum_subdivDeg_pow {R : Type*} [CommSemiring R] (x y z : R) :
    (∑ τ : ↥G.edgeSet → Bool × Bool, x ^ (subdivDegTwoSet G τ).card *
      y ^ (subdivDegLeftSet G τ).card * z ^ (subdivDegRightSet G τ).card) =
      (1 + x + y + z) ^ Fintype.card ↥G.edgeSet := by
  let w : Bool × Bool → R
    | (false, false) => 1 | (true, true) => x | (true, false) => y | (false, true) => z
  rw [Finset.sum_congr rfl fun τ _ ↦ (prod_subdiv_four_part G w rfl τ).symm, ← Fintype.prod_sum,
    show ∑ b : Bool × Bool, w b = 1 + x + y + z by
      rw [Fintype.sum_prod_type]; simp only [Fintype.sum_bool, w]; ring,
    Finset.prod_const, Finset.card_univ]

/-- Subgraph multinomial expansion transported along `subdivSubgraphEquiv G`. -/
theorem sum_subdivSubgraph_pow
    [Fintype {H : BipartiteGraph (Fin m) ↥G.edgeSet // IsBipartiteSubgraph H (subdivBipartite G)}]
    {R : Type*} [CommSemiring R] (x y z : R) :
    (∑ H : {H : BipartiteGraph (Fin m) ↥G.edgeSet // IsBipartiteSubgraph H (subdivBipartite G)},
        x ^ (bipRightDegFinset H.1 2).card * y ^ (subdivSubgraphDegLeft G H.1).card *
          z ^ (subdivSubgraphDegRight G H.1).card) =
      (1 + x + y + z) ^ Fintype.card ↥G.edgeSet := by
  rw [← (subdivSubgraphEquiv G).sum_comp]; convert sum_subdivDeg_pow G x y z using 2 with τ
  dsimp [subdivSubgraphEquiv]
  rw [rightDegFinset_two_subdivSubgraph, subdivSubgraphDegLeft_eq, subdivSubgraphDegRight_eq]

private lemma rainbow_edge_indicator_eq_subdiv_sum {n d : ℕ} {f : (Fin n → ZMod 2) → ℝ}
    (hf : IsBoolPM f) (φ : Fin m ↪ ↥(TauCeti.hammingBall (0 : Fin n → ZMod 2) d))
    (χ : ↥G.edgeSet → (Fin n → ZMod 2)) :
    @ite ℝ (∀ e : ↥G.edgeSet, (rainbowHammingGraph d f).evalSym2 (Sym2.map φ e.1) (χ e))
        (Classical.propDecidable _) 1 0 =
      ∑ τ : ↥G.edgeSet → Bool × Bool, (2 : ℝ) ^ (bipRightDegFinset (subdivSubgraph G τ) 2).card *
        (-1 : ℝ) ^ (bipRightDegFinset (subdivSubgraph G τ) 1).card *
        @ite ℝ (∀ w e, (subdivSubgraph G τ).Adj w e →
            (bipartiteCayleyBip f).Adj ((φ.trans ⟨Subtype.val, Subtype.val_injective⟩) w) (χ e))
          (Classical.propDecidable _) 1 0 := by
  classical
  let ψ : Fin m ↪ (Fin n → ZMod 2) := φ.trans ⟨Subtype.val, Subtype.val_injective⟩
  let wt : Bool × Bool → ℝ := fun b ↦ if b.1 && b.2 then 2 else if b.1 || b.2 then -1 else 1
  let term : ↥G.edgeSet → Bool × Bool → ℝ := fun e b ↦ wt b *
    (if (b.1 = true → f (ψ (edgeMin e) + χ e) = -1) ∧
      (b.2 = true → f (ψ (edgeMax e) + χ e) = -1) then (1 : ℝ) else 0)
  have hedge : ∀ e : ↥G.edgeSet,
      (if (rainbowHammingGraph d f).evalSym2 (Sym2.map φ e.1) (χ e) then (1 : ℝ) else 0) =
        ∑ b : Bool × Bool, term e b := fun e ↦ by
    rw [show Sym2.map φ e.1 = s(φ (edgeMin e), φ (edgeMax e)) by
        rw [← sym2_edgeMin_edgeMax e]; rfl,
      ColoredMultigraph.evalSym2_mk, rainbowHammingGraph_hasEdge, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, term, wt]
    change (if f (ψ (edgeMin e) + χ e) = f (ψ (edgeMax e) + χ e) then (1 : ℝ) else 0) = _
    rcases isBoolPM_iff.mp hf (ψ (edgeMin e) + χ e) with hmin | hmin <;>
      rcases isBoolPM_iff.mp hf (ψ (edgeMax e) + χ e) with hmax | hmax <;>
        (rw [hmin, hmax]; norm_num)
  have hlhs : @ite ℝ (∀ e : ↥G.edgeSet, (rainbowHammingGraph d f).evalSym2 (Sym2.map φ e.1) (χ e))
        (Classical.propDecidable _) 1 0 =
      ∏ e : ↥G.edgeSet,
        if (rainbowHammingGraph d f).evalSym2 (Sym2.map φ e.1) (χ e) then (1 : ℝ) else 0 :=
    (ite_one_zero_congr ⟨fun h e _ ↦ h e, fun h e ↦ h e (Finset.mem_univ e)⟩).trans
      Finset.prod_boole.symm
  rw [hlhs]; simp_rw [hedge]; rw [Fintype.prod_sum]; refine Finset.sum_congr rfl fun τ _ ↦ ?_
  dsimp only [term]; rw [Finset.prod_mul_distrib, show ∏ e : ↥G.edgeSet, wt (τ e) =
      (2 : ℝ) ^ (bipRightDegFinset (subdivSubgraph G τ) 2).card *
        (-1 : ℝ) ^ (bipRightDegFinset (subdivSubgraph G τ) 1).card by
    rw [prod_subdiv_four_part G wt rfl τ, rightDegFinset_two_subdivSubgraph,
      card_rightDegFinset_one_subdivSubgraph, pow_add]; dsimp [wt]; ring]
  congr 1; refine Finset.prod_boole.trans (ite_one_zero_congr ⟨?_, ?_⟩)
  · intro h w e hw
    rcases (subdivSubgraph_adj G τ w e).mp hw with ⟨h1, rfl⟩ | ⟨h2, rfl⟩
    · exact (bipartiteCayleyBip_adj _ _ _).mpr ((h e (Finset.mem_univ e)).1 h1)
    · exact (bipartiteCayleyBip_adj _ _ _).mpr ((h e (Finset.mem_univ e)).2 h2)
  · intro h e _
    exact ⟨fun h1 ↦ (bipartiteCayleyBip_adj _ _ _).mp
        (h (edgeMin e) e ((subdivSubgraph_adj G τ (edgeMin e) e).mpr (Or.inl ⟨h1, rfl⟩))),
      fun h2 ↦ (bipartiteCayleyBip_adj _ _ _).mp
        (h (edgeMax e) e ((subdivSubgraph_adj G τ (edgeMax e) e).mpr (Or.inr ⟨h2, rfl⟩)))⟩

private lemma subdiv_expect_expansion {n d : ℕ} {f : (Fin n → ZMod 2) → ℝ} (hf : IsBoolPM f)
    (φ : Fin m ↪ ↥(TauCeti.hammingBall (0 : Fin n → ZMod 2) d)) (α : Type*) {i₁ i₂ : Fintype α}
    (toFun : α → ↥G.edgeSet → (Fin n → ZMod 2)) (lhs : ℝ) {g₁ : α → ℝ}
    (hlhs : lhs = (@Finset.univ α i₁).expect g₁)
    (hg₁ : ∀ a, g₁ a = @ite ℝ
      (∀ e : ↥G.edgeSet, (rainbowHammingGraph d f).evalSym2 (Sym2.map φ e.1) (toFun a e))
      (Classical.propDecidable _) 1 0)
    (rhs : (↥G.edgeSet → Bool × Bool) → ℝ) {g₂ : (↥G.edgeSet → Bool × Bool) → α → ℝ}
    (hrhs : ∀ τ, rhs τ = (@Finset.univ α i₂).expect (g₂ τ))
    (hg₂ : ∀ τ a, g₂ τ a = @ite ℝ
      (∀ w e, (subdivSubgraph G τ).Adj w e → (bipartiteCayleyBip f).Adj
        ((φ.trans ⟨Subtype.val, Subtype.val_injective⟩) w) (toFun a e))
      (Classical.propDecidable _) 1 0) :
    lhs = ∑ τ : ↥G.edgeSet → Bool × Bool,
      (2 : ℝ) ^ (bipRightDegFinset (subdivSubgraph G τ) 2).card *
      (-1 : ℝ) ^ (bipRightDegFinset (subdivSubgraph G τ) 1).card * rhs τ := by
  cases Subsingleton.elim i₁ i₂
  have h1 : lhs = (@Finset.univ α i₁).expect (fun a ↦
      ∑ τ : ↥G.edgeSet → Bool × Bool, (2 : ℝ) ^ (bipRightDegFinset (subdivSubgraph G τ) 2).card *
        (-1 : ℝ) ^ (bipRightDegFinset (subdivSubgraph G τ) 1).card * g₂ τ a) :=
    hlhs.trans <| Finset.expect_congr rfl fun a _ ↦ (hg₁ a).trans <|
      (rainbow_edge_indicator_eq_subdiv_sum G hf φ (toFun a)).trans <|
      Finset.sum_congr rfl fun τ _ ↦ congrArg _ (hg₂ τ a).symm
  rw [h1, Finset.expect_sum_comm]
  exact Finset.sum_congr rfl fun τ _ ↦ by rw [hrhs τ, ← Finset.mul_expect]

/-- Expansion of `rainbowEmbFixedVert` as a signed sum of `bhomFixedLeft` over
`subdivSubgraph G τ`. -/
theorem rainbowEmbFixedVert_eq_sum_subdivSubgraph {n d : ℕ} {f : (Fin n → ZMod 2) → ℝ}
    (hf : IsBoolPM f) (φ : Fin m ↪ ↥(TauCeti.hammingBall (0 : Fin n → ZMod 2) d)) :
    rainbowEmbFixedVert G (rainbowHammingGraph d f) φ =
      ∑ τ : ↥G.edgeSet → Bool × Bool, (2 : ℝ) ^ (bipRightDegFinset (subdivSubgraph G τ) 2).card *
        (-1 : ℝ) ^ (bipRightDegFinset (subdivSubgraph G τ) 1).card *
        bhomFixedLeft (subdivSubgraph G τ) (bipartiteCayleyBip f)
          (φ.trans ⟨Subtype.val, Subtype.val_injective⟩) :=
  subdiv_expect_expansion G hf φ (↥G.edgeSet ↪ (Fin n → ZMod 2)) (fun χ ↦ ⇑χ) _
    (rainbowEmbFixedVert_def _ _ _) (fun _ ↦ ite_one_zero_congr isRainbowEmbedding_iff) _
    (fun τ ↦ bhomFixedLeft_def (subdivSubgraph G τ) _ _)
    (fun _ _ ↦ ite_one_zero_congr isBipartiteHom_iff)

/-- Expansion of `homRainbowEmbFixedVert` as a signed sum of `homFixedLeft` over
`subdivSubgraph G τ`. -/
theorem homRainbowEmbFixedVert_eq_sum_subdivSubgraph {n d : ℕ} {f : (Fin n → ZMod 2) → ℝ}
    (hf : IsBoolPM f) (φ : Fin m ↪ ↥(TauCeti.hammingBall (0 : Fin n → ZMod 2) d)) :
    homRainbowEmbFixedVert G (rainbowHammingGraph d f) φ =
      ∑ τ : ↥G.edgeSet → Bool × Bool, (2 : ℝ) ^ (bipRightDegFinset (subdivSubgraph G τ) 2).card *
        (-1 : ℝ) ^ (bipRightDegFinset (subdivSubgraph G τ) 1).card *
        homFixedLeft (subdivSubgraph G τ) (bipartiteCayleyBip f)
          (φ.trans ⟨Subtype.val, Subtype.val_injective⟩) :=
  subdiv_expect_expansion G hf φ (↥G.edgeSet → (Fin n → ZMod 2)) id _
    (homRainbowEmbFixedVert_def _ _ _) (fun _ ↦ ite_one_zero_congr Iff.rfl) _
    (fun τ ↦ homFixedLeft_def (subdivSubgraph G τ) _ _) (fun _ _ ↦ ite_one_zero_congr Iff.rfl)

private lemma abs_subdiv_sum_sub_inv_two_pow_lt {n : ℕ} (ε : ℝ) {f : (Fin n → ZMod 2) → ℝ}
    (hf0 : |fourierCoeff f 0| < 1 / 2) (F : BipartiteGraph (Fin m) ↥G.edgeSet → ℝ)
    (hF : ∀ τ : ↥G.edgeSet → Bool × Bool,
      |F (subdivSubgraph G τ) - (cayleyP f) ^ (bipRightDegFinset (subdivSubgraph G τ) 2).card *
          (cayleyQ f) ^ (bipRightDegFinset (subdivSubgraph G τ) 1).card| <
        (ε * (5 / 2 - 2 * fourierCoeff f 0) ^ (-(Fintype.card ↥G.edgeSet : ℤ))) *
          (cayleyP f) ^ (bipRightDegFinset (subdivSubgraph G τ) 2).card *
          (cayleyQ f) ^ (bipRightDegFinset (subdivSubgraph G τ) 1).card) :
    |(∑ τ : ↥G.edgeSet → Bool × Bool, (2 : ℝ) ^ (bipRightDegFinset (subdivSubgraph G τ) 2).card *
        (-1 : ℝ) ^ (bipRightDegFinset (subdivSubgraph G τ) 1).card * F (subdivSubgraph G τ)) -
      ((2 : ℝ) ^ Fintype.card ↥G.edgeSet)⁻¹| < ε := by
  let coeff : (↥G.edgeSet → Bool × Bool) → ℝ := fun τ ↦
    (2 : ℝ) ^ (bipRightDegFinset (subdivSubgraph G τ) 2).card *
      (-1 : ℝ) ^ (bipRightDegFinset (subdivSubgraph G τ) 1).card
  let pq : (↥G.edgeSet → Bool × Bool) → ℝ := fun τ ↦
    (cayleyP f) ^ (bipRightDegFinset (subdivSubgraph G τ) 2).card *
      (cayleyQ f) ^ (bipRightDegFinset (subdivSubgraph G τ) 1).card
  have hmain : (∑ τ : ↥G.edgeSet → Bool × Bool, coeff τ * pq τ) =
      ((2 : ℝ) ^ Fintype.card ↥G.edgeSet)⁻¹ := by
    have hterm : ∀ τ, coeff τ * pq τ = (2 * cayleyP f) ^ (subdivDegTwoSet G τ).card *
        (-cayleyQ f) ^ (subdivDegLeftSet G τ).card *
        (-cayleyQ f) ^ (subdivDegRightSet G τ).card := fun τ ↦ by
      dsimp [coeff, pq]; rw [rightDegFinset_two_subdivSubgraph,
        card_rightDegFinset_one_subdivSubgraph, mul_pow, ← neg_one_mul (cayleyQ f), mul_pow,
        pow_add, pow_add]; ring
    simp_rw [hterm]; rw [sum_subdivDeg_pow, show 1 + 2 * cayleyP f + -cayleyQ f + -cayleyQ f =
      (2 : ℝ)⁻¹ by rw [cayleyP_apply, cayleyQ_apply]; ring, inv_pow]
  change |(∑ τ, coeff τ * F (subdivSubgraph G τ)) - ((2 : ℝ) ^ Fintype.card ↥G.edgeSet)⁻¹| < ε
  rw [← hmain, ← Finset.sum_sub_distrib]
  let δ : ℝ := ε * (5 / 2 - 2 * fourierCoeff f 0) ^ (-(Fintype.card ↥G.edgeSet : ℤ))
  have hbase_pos : 0 < 5 / 2 - 2 * fourierCoeff f 0 := by linarith [(abs_lt.mp hf0).2]
  calc |∑ τ, (coeff τ * F (subdivSubgraph G τ) - coeff τ * pq τ)|
      ≤ ∑ τ, |coeff τ * (F (subdivSubgraph G τ) - pq τ)| :=
        (Finset.abs_sum_le_sum_abs _ _).trans_eq
          (Finset.sum_congr rfl fun _ _ ↦ by rw [← mul_sub])
    _ < ∑ τ, δ * ((2 * cayleyP f) ^ (subdivDegTwoSet G τ).card *
          (cayleyQ f) ^ (subdivDegLeftSet G τ).card *
          (cayleyQ f) ^ (subdivDegRightSet G τ).card) := by
        refine Finset.sum_lt_sum_of_nonempty ⟨fun _ ↦ (false, false), Finset.mem_univ _⟩
          fun τ _ ↦ ?_
        dsimp [coeff, pq]; rw [abs_mul, abs_mul, abs_of_pos (by positivity), abs_neg_one_pow,
          mul_one]
        refine (mul_lt_mul_of_pos_left (hF τ) (by positivity)).trans_eq ?_
        rw [rightDegFinset_two_subdivSubgraph, card_rightDegFinset_one_subdivSubgraph, mul_pow,
          pow_add]; ring
    _ = δ * (5 / 2 - 2 * fourierCoeff f 0) ^ Fintype.card ↥G.edgeSet := by
        rw [← Finset.mul_sum, sum_subdivDeg_pow, show 1 + 2 * cayleyP f + cayleyQ f + cayleyQ f =
          5 / 2 - 2 * fourierCoeff f 0 by linarith [one_add_two_cayleyQ_add_two_cayleyP f]]
    _ = ε := by
        dsimp [δ]
        rw [zpow_neg, zpow_natCast, mul_assoc, inv_mul_cancel₀ (pow_pos hbase_pos _).ne', mul_one]

end SubdivFinset

private lemma range_trans_subtype_val {α β : Type*} {p : β → Prop} (φ : α ↪ Subtype p) :
    Set.range (φ.trans ⟨Subtype.val, Subtype.val_injective⟩) = Subtype.val '' Set.range φ := by
  ext x; simp

/-- Per-graph implication from `HasDegTwoHom` to rainbow embedding density when
`(Nat.card ↥G.edgeSet : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / 2)`. -/
theorem HasDegTwoHom.rainbowEmbFixedVert_sub_lt {n d m : ℕ} {ε : ℝ} {f : (Fin n → ZMod 2) → ℝ}
    (G : SimpleGraph (Fin m)) (hE : (Nat.card ↥G.edgeSet : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / 2))
    (φ : Fin m ↪ ↥(TauCeti.hammingBall (0 : Fin n → ZMod 2) d))
    (hφ : HasDiamLE d (Subtype.val '' Set.range φ))
    (hdth : HasDegTwoHom d
      (ε * (5 / 2 - 2 * fourierCoeff f 0) ^ (-(Nat.card ↥G.edgeSet : ℤ))) f) :
    |rainbowEmbFixedVert G (rainbowHammingGraph d f) φ -
      ((2 : ℝ) ^ Nat.card ↥G.edgeSet)⁻¹| < ε := by
  classical
  have hc : Nat.card ↥G.edgeSet = Fintype.card ↥G.edgeSet := Nat.card_eq_fintype_card
  let ψ := φ.trans ⟨Subtype.val, Subtype.val_injective⟩
  rw [rainbowEmbFixedVert_eq_sum_subdivSubgraph G (hasDegTwoHom_iff.mp hdth).1 φ, hc]
  exact abs_subdiv_sum_sub_inv_two_pow_lt G ε (hasDegTwoHom_iff.mp hdth).2.1
    (fun H ↦ bhomFixedLeft H (bipartiteCayleyBip f) ψ) fun τ ↦ by
      have hlt := hdth.apply_fintype (subdivSubgraph G τ) (hasMaxRightDegLE_subdivSubgraph G τ)
        (hc ▸ hE) ψ (range_trans_subtype_val φ ▸ hφ)
      rwa [hc] at hlt

/-- Per-graph all-maps implication from `HasAllMapsDegTwoHom` to `homRainbowEmbFixedVert`. -/
theorem HasAllMapsDegTwoHom.homRainbowEmbFixedVert_sub_lt {n d m : ℕ} {ε : ℝ}
    {f : (Fin n → ZMod 2) → ℝ} (G : SimpleGraph (Fin m))
    (hE : (Nat.card ↥G.edgeSet : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / 2))
    (φ : Fin m ↪ ↥(TauCeti.hammingBall (0 : Fin n → ZMod 2) d))
    (hφ : HasDiamLE d (Subtype.val '' Set.range φ))
    (hdth : HasAllMapsDegTwoHom d
      (ε * (5 / 2 - 2 * fourierCoeff f 0) ^ (-(Nat.card ↥G.edgeSet : ℤ))) f) :
    |homRainbowEmbFixedVert G (rainbowHammingGraph d f) φ -
      ((2 : ℝ) ^ Nat.card ↥G.edgeSet)⁻¹| < ε := by
  classical
  have hc : Nat.card ↥G.edgeSet = Fintype.card ↥G.edgeSet := Nat.card_eq_fintype_card
  let ψ := φ.trans ⟨Subtype.val, Subtype.val_injective⟩
  rw [homRainbowEmbFixedVert_eq_sum_subdivSubgraph G (hasAllMapsDegTwoHom_iff.mp hdth).1 φ, hc]
  exact abs_subdiv_sum_sub_inv_two_pow_lt G ε (hasAllMapsDegTwoHom_iff.mp hdth).2.1
    (fun H ↦ homFixedLeft H (bipartiteCayleyBip f) ψ) fun τ ↦ by
      have hlt := hdth.apply_fintype (subdivSubgraph G τ) (hasMaxRightDegLE_subdivSubgraph G τ)
        (hc ▸ hE) ψ (range_trans_subtype_val φ ▸ hφ)
      rwa [hc] at hlt

/-- Quantitative bounded-pattern implication from `HasBoundedDegTwoHom (M ^ 2)` to
`HasBoundedRainbowEmbeddings M`. -/
theorem HasBoundedDegTwoHom.hasBoundedRainbowEmbeddings {n M d : ℕ} {ε : ℝ}
    {f : (Fin n → ZMod 2) → ℝ} (hε : 0 < ε)
    (hdth : HasBoundedDegTwoHom (M ^ 2) d (ε * ((7 : ℝ) / 2) ^ (-((M ^ 2 : ℕ) : ℤ))) f) :
    HasBoundedRainbowEmbeddings M d ε f := by
  classical
  rcases hasBoundedDegTwoHom_iff.mp hdth with ⟨hf, hf0, _⟩
  refine hasBoundedRainbowEmbeddings_iff.mpr ⟨hf, hf0, fun m G hm _ φ hφ ↦ ?_⟩
  have hE_le : Fintype.card ↥G.edgeSet ≤ M ^ 2 :=
    (Fintype.card_le_of_injective (fun e : ↥G.edgeSet ↦ (edgeMin e, edgeMax e)) fun e₁ e₂ h ↦
      Subtype.ext (by rw [← sym2_edgeMin_edgeMax e₁, ← sym2_edgeMin_edgeMax e₂,
        (Prod.mk.inj h).1, (Prod.mk.inj h).2])).trans
      (by simpa [sq] using Nat.pow_le_pow_left hm 2)
  have hbase : 0 < 5 / 2 - 2 * fourierCoeff f 0 := by linarith [(abs_lt.mp hf0).2]
  have hinv_le : ((7 : ℝ) / 2) ^ (-((M ^ 2 : ℕ) : ℤ)) ≤
      (5 / 2 - 2 * fourierCoeff f 0) ^ (-(Fintype.card ↥G.edgeSet : ℤ)) := by
    rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast]
    exact inv_anti₀ (pow_pos hbase _) <|
      (pow_le_pow_left₀ hbase.le (by linarith [(abs_lt.mp hf0).1]) _).trans
        (pow_le_pow_right₀ (by norm_num) hE_le)
  have hdth' := hdth.mono_eps (mul_le_mul_of_nonneg_left hinv_le hε.le)
  let ψ := φ.trans ⟨Subtype.val, Subtype.val_injective⟩
  rw [rainbowEmbFixedVert_eq_sum_subdivSubgraph G hf φ, Nat.card_eq_fintype_card]
  exact abs_subdiv_sum_sub_inv_two_pow_lt G ε hf0
    (fun H ↦ bhomFixedLeft H (bipartiteCayleyBip f) ψ) fun τ ↦ hdth'.apply_fintype
      (subdivSubgraph G τ) (hasMaxRightDegLE_subdivSubgraph G τ) hE_le ψ
      (range_trans_subtype_val φ ▸ hφ)

/-- Uniform quasi-random implication `HasBoundedDegTwoHom (M ^ 2) →
HasBoundedRainbowEmbeddings M`. -/
theorem quasiRandomImplies_boundedDegTwoHom_boundedRainbow (M : ℕ) :
    QuasiRandomImplies (fun ⦃_⦄ ↦ HasBoundedDegTwoHom (M ^ 2))
      (fun ⦃_⦄ ↦ HasBoundedRainbowEmbeddings M) := by
  rw [quasiRandomImplies_def]
  exact fun _ _ ε hε ↦ ⟨ε * ((7 : ℝ) / 2) ^ (-((M ^ 2 : ℕ) : ℤ)), by positivity,
    fun _ _ hf ↦ hf.hasBoundedRainbowEmbeddings hε⟩

/-- Witness for the error-factor sign discrepancy on `f = -innerProdBool 2`:
`(5 / 2 + fourierCoeff f 0)⁻¹ * (1 + 2 * cayleyQ f + 2 * cayleyP f) = 4 / 3 > 1`. -/
theorem subdiv_error_ratio_neg_innerProdBool_two :
    IsBoolPM (-innerProdBool 2) ∧ |fourierCoeff (-innerProdBool 2) 0| < 1 / 2 ∧
      (5 / 2 + fourierCoeff (-innerProdBool 2) 0)⁻¹ *
        (1 + 2 * cayleyQ (-innerProdBool 2) + 2 * cayleyP (-innerProdBool 2)) = 4 / 3 := by
  refine ⟨(isBoolPM_innerProdBool 2).neg, ?_, ?_⟩
  · rw [fourierCoeff_neg, fourierCoeff_innerProdBool_two_zero]; norm_num
  · rw [one_add_two_cayleyQ_add_two_cayleyP, fourierCoeff_neg,
      fourierCoeff_innerProdBool_two_zero]; norm_num

/-- Graph $2 K_2$ on `Fin 4` consisting of the two disjoint edges `{0, 1}` and `{2, 3}`. -/
def twoDisjointEdgesGraph : SimpleGraph (Fin 4) where
  Adj i j := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2)
  symm := ⟨fun _ _ h ↦ by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp⟩
  loopless := ⟨fun i h ↦ by fin_cases i <;> simp at h⟩

/-- Vertex embedding of `Fin 4` into `TauCeti.hammingBall 0 2` mapping `(0, 1, 2, 3)`
to `(0, e₀, e₁, e₀ + e₁)`. -/
def twoDisjointEdgesEmb : Fin 4 ↪ ↥(TauCeti.hammingBall (0 : Fin 4 → ZMod 2) 2) where
  toFun
    | ⟨0, _⟩ => ⟨![0, 0, 0, 0], by rw [mem_hammingBall_zero_iff, hammingNorm]; decide⟩
    | ⟨1, _⟩ => ⟨![1, 0, 0, 0], by rw [mem_hammingBall_zero_iff, hammingNorm]; decide⟩
    | ⟨2, _⟩ => ⟨![0, 1, 0, 0], by rw [mem_hammingBall_zero_iff, hammingNorm]; decide⟩
    | ⟨3, _⟩ => ⟨![1, 1, 0, 0], by rw [mem_hammingBall_zero_iff, hammingNorm]; decide⟩
  inj' a b h := by
    have h0 := congrArg (fun x ↦ x.1 0) h; have h1 := congrArg (fun x ↦ x.1 1) h
    fin_cases a <;> fin_cases b <;> first | rfl | (exfalso; simp at h0 h1)

private def twoDisjointEdgesEquiv : Bool ≃ ↥twoDisjointEdgesGraph.edgeSet where
  toFun b := if b then ⟨s(2, 3), by simp [twoDisjointEdgesGraph]⟩
    else ⟨s(0, 1), by simp [twoDisjointEdgesGraph]⟩
  invFun e := decide (e.1 = s(2, 3))
  left_inv b := by cases b <;> decide
  right_inv := by
    rintro ⟨e, he⟩; induction e using Sym2.ind with | _ u v =>
      rw [SimpleGraph.mem_edgeSet] at he; fin_cases u <;> fin_cases v <;>
        simp [twoDisjointEdgesGraph] at he ⊢

private lemma rainbowHammingGraph_twoDisjointEdges_innerProdBool_two (c : Fin 4 → ZMod 2) :
    ((rainbowHammingGraph 2 (innerProdBool 2)).hasEdge
        (twoDisjointEdgesEmb 0) (twoDisjointEdgesEmb 1) c ↔ c 2 = 0) ∧
      ((rainbowHammingGraph 2 (innerProdBool 2)).hasEdge
        (twoDisjointEdgesEmb 2) (twoDisjointEdgesEmb 3) c ↔ c 2 = 0) := by
  have h0 : (twoDisjointEdgesEmb 0 : Fin 4 → ZMod 2) = ![0, 0, 0, 0] := rfl
  have h1 : (twoDisjointEdgesEmb 1 : Fin 4 → ZMod 2) = ![1, 0, 0, 0] := rfl
  have h2 : (twoDisjointEdgesEmb 2 : Fin 4 → ZMod 2) = ![0, 1, 0, 0] := rfl
  have h3 : (twoDisjointEdgesEmb 3 : Fin 4 → ZMod 2) = ![1, 1, 0, 0] := rfl
  rw [rainbowHammingGraph_hasEdge, rainbowHammingGraph_hasEdge, h0, h1, h2, h3,
    innerProdBool_two_eval, innerProdBool_two_eval, innerProdBool_two_eval,
    innerProdBool_two_eval, neg_one_pow_zmod2_val_inj, neg_one_pow_zmod2_val_inj]
  revert c; decide

/-- Exact evaluation on $2 K_2$: `56` of `240` injective edge-colorings in
`rainbowHammingGraph 2 (innerProdBool 2)` are rainbow embeddings (`7 / 30 ≠ 1 / 4`). -/
theorem rainbowEmbFixedVert_twoDisjointEdges_innerProdBool_two :
    rainbowEmbFixedVert twoDisjointEdgesGraph (rainbowHammingGraph 2 (innerProdBool 2))
      twoDisjointEdgesEmb = 7 / 30 := by
  classical
  rw [rainbowEmbFixedVert_def]
  let E := Equiv.embeddingCongr twoDisjointEdgesEquiv (Equiv.refl (Fin 4 → ZMod 2))
  refine (expect_fintype_congr _ inferInstance).trans
    ((Fintype.expect_equiv E _ _ fun _ ↦ rfl).symm.trans ?_)
  rw [Fintype.expect_eq_sum_div_card]
  have hcard_all : Fintype.card (Bool ↪ (Fin 4 → ZMod 2)) = 240 := by
    rw [Fintype.card_embedding_eq, Fintype.card_fun, ZMod.card, Fintype.card_fin,
      Fintype.card_bool]; rfl
  have hiff : ∀ χ₀ : Bool ↪ (Fin 4 → ZMod 2),
      IsRainbowEmbedding twoDisjointEdgesGraph (rainbowHammingGraph 2 (innerProdBool 2))
        twoDisjointEdgesEmb (E χ₀) ↔ (χ₀ false) 2 = 0 ∧ (χ₀ true) 2 = 0 := fun χ₀ ↦ by
    rw [isRainbowEmbedding_iff, ← twoDisjointEdgesEquiv.forall_congr_right, Bool.forall_bool,
      show (twoDisjointEdgesEquiv false).1 = s(0, 1) from rfl,
      show (twoDisjointEdgesEquiv true).1 = s(2, 3) from rfl,
      show E χ₀ (twoDisjointEdgesEquiv false) = χ₀ false by simp [E],
      show E χ₀ (twoDisjointEdgesEquiv true) = χ₀ true by simp [E], sym2_map_mk, sym2_map_mk,
      ColoredMultigraph.evalSym2_mk, ColoredMultigraph.evalSym2_mk]
    exact and_congr (rainbowHammingGraph_twoDisjointEdges_innerProdBool_two _).1
      (rainbowHammingGraph_twoDisjointEdges_innerProdBool_two _).2
  rw [Finset.sum_congr rfl fun χ₀ _ ↦ ite_one_zero_congr (dc := inferInstance) (hiff χ₀)]
  let lift0 : (Fin 3 → ZMod 2) ↪ (Fin 4 → ZMod 2) :=
    ⟨fun y ↦ ![y 0, y 1, 0, y 2], fun y₁ y₂ h ↦ by
      ext j; fin_cases j <;> [exact congrFun h 0; exact congrFun h 1; exact congrFun h 3]⟩
  have hcnt : (Finset.univ.filter (fun χ₀ : Bool ↪ (Fin 4 → ZMod 2) ↦
      (χ₀ false) 2 = 0 ∧ (χ₀ true) 2 = 0)).card = Fintype.card (Bool ↪ (Fin 3 → ZMod 2)) := by
    symm; refine Finset.card_bij (fun χ₁ _ ↦ χ₁.trans lift0)
      (fun _ _ ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨rfl, rfl⟩)
      (fun χ₁ _ χ₂ _ h ↦ ?_) (fun χ₀ hχ₀ ↦ ?_)
    · ext b j; have hb := congrArg (fun f : Bool ↪ (Fin 4 → ZMod 2) ↦ f b) h
      fin_cases j <;> [exact congrFun hb 0; exact congrFun hb 1; exact congrFun hb 3]
    · rcases (Finset.mem_filter.mp hχ₀).2 with ⟨hf0, ht0⟩
      have hc2 : ∀ b : Bool, (χ₀ b) 2 = 0 := fun b ↦ by cases b <;> assumption
      refine ⟨⟨fun b ↦ ![(χ₀ b) 0, (χ₀ b) 1, (χ₀ b) 3], fun b₁ b₂ hb ↦ χ₀.injective ?_⟩,
        Finset.mem_univ _, ?_⟩
      · ext k; fin_cases k <;> [exact congrFun hb 0; exact congrFun hb 1;
          exact (hc2 b₁).trans (hc2 b₂).symm; exact congrFun hb 2]
      · ext b k; fin_cases k <;> [rfl; rfl; exact (hc2 b).symm; rfl]
  have hcard_sub : Fintype.card (Bool ↪ (Fin 3 → ZMod 2)) = 56 := by
    rw [Fintype.card_embedding_eq, Fintype.card_fun, ZMod.card, Fintype.card_fin,
      Fintype.card_bool]; rfl
  rw [Finset.sum_boole, hcnt, hcard_sub, hcard_all]; norm_num

/-- Counterexample on $2 K_2$: `innerProdBool 2` fails literal `HasRainbowEmbeddings d ε` for
every `d ≥ 2` and `ε ≤ 1 / 60`. -/
theorem not_hasRainbowEmbeddings_innerProdBool_two {d : ℕ} (hd : 2 ≤ d) {ε : ℝ}
    (hε : ε ≤ 1 / 60) : ¬ HasRainbowEmbeddings d ε (innerProdBool 2) := by
  intro hrain
  have hdiam : HasDiamLE 2 (Subtype.val '' Set.range twoDisjointEdgesEmb) := by
    refine hasDiamLE_iff.mpr ?_; rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩ _ ⟨_, ⟨j, rfl⟩, rfl⟩
    fin_cases i <;> fin_cases j <;> decide
  have hcardE : Nat.card ↥twoDisjointEdgesGraph.edgeSet = 2 := by
    rw [Nat.card_congr twoDisjointEdgesEquiv.symm, Nat.card_eq_fintype_card, Fintype.card_bool]
  have hbound := (hasRainbowEmbeddings_iff.mp (hrain.mono_rank hd)).2.2 4 twoDisjointEdgesGraph
    twoDisjointEdgesEmb hdiam
  rw [rainbowEmbFixedVert_twoDisjointEdges_innerProdBool_two, hcardE] at hbound
  norm_num at hbound; linarith

/-- `HasBalancedInfluences` does not uniformly imply literal `HasRainbowEmbeddings`. -/
theorem not_quasiRandomImplies_inf_rainbowEmbeddings :
    ¬ QuasiRandomImplies (@HasBalancedInfluences) (@HasRainbowEmbeddings) := by
  intro himp; rw [quasiRandomImplies_def] at himp
  obtain ⟨δ, hδ, h⟩ := himp (by decide : 1 ≤ 2) (by norm_num : (0 : ℝ) < 1 / 60)
  exact not_hasRainbowEmbeddings_innerProdBool_two (le_refl 2) (le_refl _)
    (h (innerProdBool 2) ((hasExactBalancedInfluences_iff_forall_pos.mp
      (hasExactBalancedInfluences_innerProdBool (le_refl 2) 2)) δ hδ))

/-! ### 5. Implications `RAIN → INF`, `DTH → LSR`, and Full Main Equivalence Theorem -/

private def completeGraphFin2EdgeEquiv :
    Unit ≃ ↥(SimpleGraph.completeGraph (Fin 2)).edgeSet where
  toFun _ := ⟨s(0, 1), by simp⟩
  invFun _ := ()
  left_inv _ := rfl
  right_inv := by
    rintro ⟨e, he⟩; apply Subtype.ext; induction e using Sym2.ind with | _ u v =>
      rw [SimpleGraph.mem_edgeSet] at he; fin_cases u <;> fin_cases v <;>
        simp [Sym2.eq_swap] at he ⊢

private lemma card_edgeSet_completeGraphFin2 :
    Nat.card ↥(SimpleGraph.completeGraph (Fin 2)).edgeSet = 1 := by
  rw [Nat.card_congr completeGraphFin2EdgeEquiv.symm]; simp

private def completeGraphFin2VertEmb {n d : ℕ} {γ : Fin n → ZMod 2} (hγ0 : γ ≠ 0)
    (hγ : hammingNorm γ ≤ d) : Fin 2 ↪ ↥(TauCeti.hammingBall (0 : Fin n → ZMod 2) d) where
  toFun i := if i = 0 then ⟨γ, mem_hammingBall_zero_iff.mpr hγ⟩
    else ⟨0, TauCeti.self_mem_hammingBall 0 d⟩
  inj' i j hij := by
    have hval := congrArg Subtype.val hij; fin_cases i <;> fin_cases j <;> simp_all [hγ0.symm]

private lemma hasDiamLE_completeGraphFin2VertEmb {n d : ℕ} {γ : Fin n → ZMod 2} (hγ0 : γ ≠ 0)
    (hγ : hammingNorm γ ≤ d) :
    HasDiamLE d (Subtype.val '' Set.range (completeGraphFin2VertEmb hγ0 hγ)) := by
  refine hasDiamLE_iff.mpr ?_; rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩ _ ⟨_, ⟨j, rfl⟩, rfl⟩
  fin_cases i <;> fin_cases j
  · change hammingDist γ γ ≤ d; simp
  · change hammingDist γ 0 ≤ d; simpa [hammingDist_zero_right] using hγ
  · change hammingDist 0 γ ≤ d; simpa [hammingDist_zero_left] using hγ
  · change hammingDist 0 0 ≤ d; simp

private lemma homRainbowEmbFixedVert_completeGraphFin2 {n d : ℕ} (f : (Fin n → ZMod 2) → ℝ)
    {γ : Fin n → ZMod 2} (hγ0 : γ ≠ 0) (hγ : hammingNorm γ ≤ d) :
    homRainbowEmbFixedVert (SimpleGraph.completeGraph (Fin 2)) (rainbowHammingGraph d f)
        (completeGraphFin2VertEmb hγ0 hγ) = 1 - dirInfluence γ f := by
  classical
  let K₂ := SimpleGraph.completeGraph (Fin 2)
  have : Subsingleton ↥K₂.edgeSet := completeGraphFin2EdgeEquiv.symm.injective.subsingleton
  let E : (Fin n → ZMod 2) ≃ (↥K₂.edgeSet → (Fin n → ZMod 2)) :=
    { toFun := fun c _ ↦ c, invFun := fun χ ↦ χ (completeGraphFin2EdgeEquiv ())
      left_inv := fun _ ↦ rfl
      right_inv := fun χ ↦ funext fun e ↦ congrArg χ (Subsingleton.elim _ e) }
  rw [homRainbowEmbFixedVert_def, dirInfluence_def]
  refine (expect_fintype_congr _ inferInstance).trans
    ((Fintype.expect_equiv E _ _ fun _ ↦ rfl).symm.trans ?_)
  rw [show (1 : ℝ) - (𝔼 x : Fin n → ZMod 2, if f x ≠ f (x + γ) then (1 : ℝ) else 0) =
    𝔼 c : Fin n → ZMod 2, (1 - if f c ≠ f (c + γ) then (1 : ℝ) else 0) by
      rw [Finset.expect_sub_distrib, Fintype.expect_const]]
  refine Finset.expect_congr rfl fun c _ ↦ ?_
  have hiff : (∀ e : ↥K₂.edgeSet, (rainbowHammingGraph d f).evalSym2
      (Sym2.map (completeGraphFin2VertEmb hγ0 hγ) e.1) (E c e)) ↔ f c = f (c + γ) := by
    rw [← completeGraphFin2EdgeEquiv.forall_congr_right, Unique.forall_iff,
      show (completeGraphFin2EdgeEquiv default).1 = s(0, 1) from rfl, sym2_map_mk,
      ColoredMultigraph.evalSym2_mk, rainbowHammingGraph_hasEdge]
    change f (γ + c) = f (0 + c) ↔ f c = f (c + γ); rw [zero_add, add_comm γ c, eq_comm]
  rw [ite_one_zero_congr (dc := Classical.propDecidable _) hiff]
  by_cases h : f c = f (c + γ) <;> simp [h]

private lemma rainbowEmbFixedVert_completeGraphFin2 {n d : ℕ} (f : (Fin n → ZMod 2) → ℝ)
    {γ : Fin n → ZMod 2} (hγ0 : γ ≠ 0) (hγ : hammingNorm γ ≤ d) :
    rainbowEmbFixedVert (SimpleGraph.completeGraph (Fin 2)) (rainbowHammingGraph d f)
        (completeGraphFin2VertEmb hγ0 hγ) = 1 - dirInfluence γ f := by
  have : Subsingleton ↥(SimpleGraph.completeGraph (Fin 2)).edgeSet :=
    completeGraphFin2EdgeEquiv.symm.injective.subsingleton
  rw [← homRainbowEmbFixedVert_completeGraphFin2 f hγ0 hγ, rainbowEmbFixedVert_def,
    homRainbowEmbFixedVert_def]
  exact expect_embedding_eq_expect_fun_of_subsingleton _ _ fun _ ↦ isRainbowEmbedding_iff

/-- For `2 ≤ M`, `HasBoundedRainbowEmbeddings M d ε f` implies `HasBalancedInfluences d ε f`. -/
theorem HasBoundedRainbowEmbeddings.hasBalancedInfluences {n M d : ℕ} {ε : ℝ}
    {f : (Fin n → ZMod 2) → ℝ} (hM : 2 ≤ M) (h : HasBoundedRainbowEmbeddings M d ε f) :
    HasBalancedInfluences d ε f := by
  rcases hasBoundedRainbowEmbeddings_iff.mp h with ⟨hf, hf0, hrain⟩
  refine hasBalancedInfluences_iff.mpr ⟨hf, hf0, fun γ hγ0 hγ ↦ ?_⟩
  have hbound := hrain 2 (SimpleGraph.completeGraph (Fin 2)) hM
    (by rw [card_edgeSet_completeGraphFin2]; exact Nat.one_le_two_pow)
    (completeGraphFin2VertEmb hγ0 hγ) (hasDiamLE_completeGraphFin2VertEmb hγ0 hγ)
  rwa [rainbowEmbFixedVert_completeGraphFin2, card_edgeSet_completeGraphFin2,
    show 1 - dirInfluence γ f - ((2 : ℝ) ^ 1)⁻¹ = -(dirInfluence γ f - 1 / 2) by ring,
    abs_neg] at hbound

/-- `HasRainbowEmbeddings d ε f` implies `HasBalancedInfluences d ε f`. -/
theorem HasRainbowEmbeddings.hasBalancedInfluences {n d : ℕ} {ε : ℝ} {f : (Fin n → ZMod 2) → ℝ}
    (h : HasRainbowEmbeddings d ε f) : HasBalancedInfluences d ε f := by
  rcases hasRainbowEmbeddings_iff.mp h with ⟨hf, hf0, hrain⟩
  exact HasBoundedRainbowEmbeddings.hasBalancedInfluences (le_refl 2)
    (hasBoundedRainbowEmbeddings_iff.mpr ⟨hf, hf0, fun m G _ _ φ hφ ↦ hrain m G φ hφ⟩)

/-- `HasAllMapsRainbowEmbeddings d ε f` implies `HasBalancedInfluences d ε f`. -/
theorem HasAllMapsRainbowEmbeddings.hasBalancedInfluences {n d : ℕ} {ε : ℝ}
    {f : (Fin n → ZMod 2) → ℝ} (h : HasAllMapsRainbowEmbeddings d ε f) :
    HasBalancedInfluences d ε f := by
  rcases hasAllMapsRainbowEmbeddings_iff.mp h with ⟨hf, hf0, hrain⟩
  refine hasBalancedInfluences_iff.mpr ⟨hf, hf0, fun γ hγ0 hγ ↦ ?_⟩
  have hbound := hrain 2 (SimpleGraph.completeGraph (Fin 2))
    (by rw [card_edgeSet_completeGraphFin2, Nat.cast_one]
        exact Real.one_le_rpow (by norm_num) (by positivity))
    (completeGraphFin2VertEmb hγ0 hγ) (hasDiamLE_completeGraphFin2VertEmb hγ0 hγ)
  rwa [homRainbowEmbFixedVert_completeGraphFin2, card_edgeSet_completeGraphFin2,
    show 1 - dirInfluence γ f - ((2 : ℝ) ^ 1)⁻¹ = -(dirInfluence γ f - 1 / 2) by ring,
    abs_neg] at hbound

/-- Uniform quasi-random implication `RAIN → INF`. -/
theorem quasiRandomImplies_rain_inf :
    QuasiRandomImplies (@HasRainbowEmbeddings) (@HasBalancedInfluences) := by
  rw [quasiRandomImplies_def]; exact fun _ _ ε hε ↦ ⟨ε, hε, fun _ _ hf ↦ hf.hasBalancedInfluences⟩

/-- Uniform quasi-random implication `HasBoundedRainbowEmbeddings M → INF` for `2 ≤ M`. -/
theorem quasiRandomImplies_boundedRain_inf {M : ℕ} (hM : 2 ≤ M) :
    QuasiRandomImplies (fun ⦃_⦄ ↦ HasBoundedRainbowEmbeddings M) (@HasBalancedInfluences) := by
  rw [quasiRandomImplies_def]
  exact fun _ _ ε hε ↦ ⟨ε, hε, fun _ _ hf ↦ hf.hasBalancedInfluences hM⟩

/-- Uniform quasi-random implication `HasAllMapsRainbowEmbeddings → INF`. -/
theorem quasiRandomImplies_allMapsRain_inf :
    QuasiRandomImplies (@HasAllMapsRainbowEmbeddings) (@HasBalancedInfluences) := by
  rw [quasiRandomImplies_def]; exact fun _ _ ε hε ↦ ⟨ε, hε, fun _ _ hf ↦ hf.hasBalancedInfluences⟩

private lemma bhomFixedLeft_cherryBip {n : ℕ} (f : (Fin n → ZMod 2) → ℝ)
    {u v : Fin n → ZMod 2} (huv : u ≠ v) :
    bhomFixedLeft (BipartiteGraph.completeGraph (Fin 2) (Fin 1)) (bipartiteCayleyBip f)
      (pairEmb huv) =
      (((bipartiteCayleyGraph f).neighborFinset (Sum.inl u) ∩
          (bipartiteCayleyGraph f).neighborFinset (Sum.inl v)).card : ℝ) / (2 : ℝ) ^ n := by
  classical
  let G : BipartiteGraph (Fin 2) (Fin 1) := BipartiteGraph.completeGraph (Fin 2) (Fin 1)
  have hbhom_eq : bhomFixedLeft G (bipartiteCayleyBip f) (pairEmb huv) =
      homFixedLeft G (bipartiteCayleyBip f) (pairEmb huv) := by
    rw [bhomFixedLeft_def, homFixedLeft_def]
    exact expect_embedding_eq_expect_fun_of_subsingleton _ _ fun _ ↦ isBipartiteHom_iff
  rw [hbhom_eq, homFixedLeft_bipartiteCayleyBip_eq_prod, Fin.prod_univ_one,
    rightVertHomDensity_of_rightDeg_eq_two G f (pairEmb huv) (by decide : (0 : Fin 2) ≠ 1)
      trivial trivial (rightDeg_completeBip (U := Fin 2) (0 : Fin 1))]; rfl

/-- For `1 ≤ M`, `HasBoundedDegTwoHom M d ε f` implies `HasLocalStrongRegularity d (ε / 2) f`
via $K_{2, 1}$. -/
theorem HasBoundedDegTwoHom.hasLocalStrongRegularity {n M d : ℕ} {ε : ℝ}
    {f : (Fin n → ZMod 2) → ℝ} (hM : 1 ≤ M) (h : HasBoundedDegTwoHom M d ε f) :
    HasLocalStrongRegularity d (ε / 2) f := by
  rcases hasBoundedDegTwoHom_iff.mp h with ⟨hf, hf0, hdth⟩
  refine hasLocalStrongRegularity_iff.mpr ⟨hf, hf0, fun u v huv hd ↦ ?_⟩
  let G : BipartiteGraph (Fin 2) (Fin 1) := BipartiteGraph.completeGraph (Fin 2) (Fin 1)
  have hdeg : ∀ w : Fin 1, bipRightDeg G w = 2 := fun w ↦ rightDeg_completeBip (U := Fin 2) w
  have hbound := hdth 2 1 G (hasMaxRightDegLE_iff.mpr fun w ↦ (hdeg w).le) hM
    (pairEmb huv) (hasDiamLE_pairEmb huv hd)
  rw [bhomFixedLeft_cherryBip f huv,
    show (bipRightDegFinset G 2).card = 1 by
      rw [show bipRightDegFinset G 2 = Finset.univ by
          ext w; simp only [mem_bipRightDegFinset_iff, hdeg w, Finset.mem_univ],
        Finset.card_univ, Fintype.card_fin],
    show (bipRightDegFinset G 1).card = 0 by
      rw [show bipRightDegFinset G 1 = ∅ by ext w; simp [hdeg w], Finset.card_empty],
    pow_one, pow_zero, mul_one, mul_one] at hbound
  have hp_pos : 0 < cayleyP f := cayleyP_pos_of_abs_lt_half hf0
  have hp_lt : cayleyP f < 1 / 2 := cayleyP_lt_half_of_abs_lt_half hf0
  have hε_pos : 0 < ε := (mul_pos_iff_of_pos_right hp_pos).mp ((abs_nonneg _).trans_lt hbound)
  exact hbound.trans (by nlinarith)

/-- Uniform quasi-random implication `HasBoundedDegTwoHom M → LSR` for `1 ≤ M`. -/
theorem quasiRandomImplies_boundedDegTwoHom_lsr {M : ℕ} (hM : 1 ≤ M) :
    QuasiRandomImplies (fun ⦃_⦄ ↦ HasBoundedDegTwoHom M) (@HasLocalStrongRegularity) := by
  rw [quasiRandomImplies_def]; refine fun _ _ ε hε ↦ ⟨2 * ε, by positivity, fun _ _ hf ↦ ?_⟩
  simpa [mul_div_cancel_left₀ ε (two_ne_zero' ℝ)] using hf.hasLocalStrongRegularity hM

private lemma toAsymptoticEquiv {P Q : QRPropertyFamily} (h : QuasiRandomEquiv P Q) :
    AsymptoticQREquiv P Q := by
  rw [quasiRandomEquiv_def] at h; rw [asymptoticQREquiv_def]
  exact ⟨h.1.toAsymptotic, h.2.toAsymptotic⟩

/-- Uniform quasi-random equivalences connecting `HasBalancedInfluences` to `SD`, `RF`, `RC`,
`RI`, and `LSR`. -/
theorem quasiRandomEquiv_six_properties :
    QuasiRandomEquiv (@HasBalancedInfluences) (@HasSpectralDiscrepancy) ∧
      QuasiRandomEquiv (@HasBalancedInfluences) (@HasRestrictionFourier) ∧
      QuasiRandomEquiv (@HasBalancedInfluences) (@HasRestrictionConvolution) ∧
      QuasiRandomEquiv (@HasBalancedInfluences) (@HasRestrictionInfluences) ∧
      QuasiRandomEquiv (@HasBalancedInfluences) (@HasLocalStrongRegularity) :=
  ⟨quasiRandomEquiv_inf_sd, quasiRandomEquiv_inf_rf, quasiRandomEquiv_inf_rc,
    quasiRandomEquiv_inf_ri, quasiRandomEquiv_inf_lsr⟩

/-- List of the six uniformly equivalent quasi-random property families. -/
def uniformSixQRProperties : List QRPropertyFamily :=
  [@HasBalancedInfluences, @HasSpectralDiscrepancy, @HasRestrictionFourier,
    @HasRestrictionConvolution, @HasRestrictionInfluences, @HasLocalStrongRegularity]

/-- Pairwise uniform `QuasiRandomEquiv` across `uniformSixQRProperties`. -/
theorem quasiRandomEquiv_pairwise_six {P Q : QRPropertyFamily}
    (hP : P ∈ uniformSixQRProperties) (hQ : Q ∈ uniformSixQRProperties) :
    QuasiRandomEquiv P Q := by
  have hub : ∀ R ∈ uniformSixQRProperties, QuasiRandomEquiv (@HasBalancedInfluences) R := by
    rintro R hr
    simp only [uniformSixQRProperties, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [.refl _, quasiRandomEquiv_inf_sd, quasiRandomEquiv_inf_rf, quasiRandomEquiv_inf_rc,
      quasiRandomEquiv_inf_ri, quasiRandomEquiv_inf_lsr]
  exact (hub P hP).symm.trans (hub Q hQ)

/-- Asymptotic quasi-random implication `LSR →_asymp HasBoundedRainbowEmbeddings M`. -/
theorem asymptoticQRImplies_lsr_boundedRainbow (M : ℕ) :
    AsymptoticQRImplies (@HasLocalStrongRegularity)
      (fun ⦃_⦄ ↦ HasBoundedRainbowEmbeddings M) :=
  (asymptoticQRImplies_lsr_boundedDegTwoHom (M ^ 2)).trans
    (quasiRandomImplies_boundedDegTwoHom_boundedRainbow M).toAsymptotic

/-- Asymptotic quasi-random equivalence `INF ⇔_asymp HasBoundedDegTwoHom M` for `1 ≤ M`. -/
theorem asymptoticQREquiv_boundedDegTwoHom {M : ℕ} (hM : 1 ≤ M) :
    AsymptoticQREquiv (@HasBalancedInfluences) (fun ⦃_⦄ ↦ HasBoundedDegTwoHom M) := by
  rw [asymptoticQREquiv_def]
  exact ⟨quasiRandomImplies_inf_lsr.toAsymptotic.trans
      (asymptoticQRImplies_lsr_boundedDegTwoHom M),
    ((quasiRandomImplies_boundedDegTwoHom_lsr hM).trans quasiRandomImplies_lsr_inf).toAsymptotic⟩

/-- Asymptotic quasi-random equivalence `INF ⇔_asymp HasBoundedRainbowEmbeddings M` for
`2 ≤ M`. -/
theorem asymptoticQREquiv_boundedRainbowEmbeddings {M : ℕ} (hM : 2 ≤ M) :
    AsymptoticQREquiv (@HasBalancedInfluences) (fun ⦃_⦄ ↦ HasBoundedRainbowEmbeddings M) := by
  rw [asymptoticQREquiv_def]
  exact ⟨quasiRandomImplies_inf_lsr.toAsymptotic.trans (asymptoticQRImplies_lsr_boundedRainbow M),
    (quasiRandomImplies_boundedRain_inf hM).toAsymptotic⟩

/-- Asymptotic quasi-random equivalences connecting `HasBalancedInfluences` to all seven remaining
quasi-random properties for `2 ≤ M`. -/
theorem asymptoticQREquiv_eight_properties {M : ℕ} (hM : 2 ≤ M) :
    AsymptoticQREquiv (@HasBalancedInfluences) (@HasSpectralDiscrepancy) ∧
      AsymptoticQREquiv (@HasBalancedInfluences) (@HasRestrictionFourier) ∧
      AsymptoticQREquiv (@HasBalancedInfluences) (@HasRestrictionConvolution) ∧
      AsymptoticQREquiv (@HasBalancedInfluences) (@HasRestrictionInfluences) ∧
      AsymptoticQREquiv (@HasBalancedInfluences) (@HasLocalStrongRegularity) ∧
      AsymptoticQREquiv (@HasBalancedInfluences) (fun ⦃_⦄ ↦ HasBoundedDegTwoHom M) ∧
      AsymptoticQREquiv (@HasBalancedInfluences) (fun ⦃_⦄ ↦ HasBoundedRainbowEmbeddings M) :=
  ⟨toAsymptoticEquiv quasiRandomEquiv_inf_sd, toAsymptoticEquiv quasiRandomEquiv_inf_rf,
   toAsymptoticEquiv quasiRandomEquiv_inf_rc, toAsymptoticEquiv quasiRandomEquiv_inf_ri,
   toAsymptoticEquiv quasiRandomEquiv_inf_lsr,
   asymptoticQREquiv_boundedDegTwoHom (Nat.one_le_of_lt hM),
   asymptoticQREquiv_boundedRainbowEmbeddings hM⟩

/-- List of all eight asymptotically equivalent quasi-random property families at bound `M`. -/
def boundedEightQRProperties (M : ℕ) : List QRPropertyFamily :=
  [@HasBalancedInfluences, @HasSpectralDiscrepancy, @HasRestrictionFourier,
    @HasRestrictionConvolution, @HasRestrictionInfluences, @HasLocalStrongRegularity,
    (fun ⦃_⦄ ↦ HasBoundedDegTwoHom M), (fun ⦃_⦄ ↦ HasBoundedRainbowEmbeddings M)]

/-- Pairwise asymptotic `AsymptoticQREquiv` across `boundedEightQRProperties M` for `2 ≤ M`. -/
theorem asymptoticQREquiv_pairwise_eight {M : ℕ} (hM : 2 ≤ M) {P Q : QRPropertyFamily}
    (hP : P ∈ boundedEightQRProperties M) (hQ : Q ∈ boundedEightQRProperties M) :
    AsymptoticQREquiv P Q := by
  rcases asymptoticQREquiv_eight_properties hM with ⟨h1, h2, h3, h4, h5, h6, h7⟩
  have hub : ∀ R ∈ boundedEightQRProperties M, AsymptoticQREquiv (@HasBalancedInfluences) R := by
    rintro R hr
    simp only [boundedEightQRProperties, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [.refl _, h1, h2, h3, h4, h5, h6, h7]
  exact (hub P hP).symm.trans (hub Q hQ)

end Papers.arxiv_2209_03573
