module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noga Alon, Ehud Friedgut, Gil Kalai, Guy
   Kindler, "The Success Probability in Levine’s Hat Problem, and Independent Sets in Graphs",
   arXiv:2208.06858, https://arxiv.org/abs/2208.06858, DOI: https://doi.org/10.1137/22m1515975.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2208_06858.RandomSubgraphDefs
import Papers.arxiv_2208_06858.Defs
import PaperLib.Combinatorics.SimpleGraph.Kneser
import PaperLib.Combinatorics.SimpleGraph.MaxIndepHitting
import PaperLib.Combinatorics.SimpleGraph.RegularContainer
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic

/-!
# Random Subgraph Bounds for Graphs and Regular Graphs (Subsections 2.4--2.5)

This module formalizes Subsections 2.4--2.5 of Alon--Friedgut--Kalai--Kindler (`arXiv:2208.06858`):
- Elementary finite binomial tail estimates (`sum_exp_sub_half_card_le`,
  `card_filter_card_sub_half_ge`, `card_filter_inter_card_sub_half_ge`),
- 1-step deletion monotonicity and the universal injective-deletion lemma
  (`card_filter_inducedIndepNum_ge_of_deletion`),
- Theorem 2.10 (`theorem_t16`, `theorem_t16_le`) for `α(G) = (1/4 + τ) n`, plus the
  uniform `3/8` gap `alphaStarStar_gap_ge_three_eighths`,
- Theorem 2.11 (`theorem_p17`) for `d`-regular graphs with `α(G) = (1/8 + τ) n`,
- Finite upper-bound witnesses on `ε**(α)` (`barAlpha_sub_alphaStarStar_top_fin`,
  `epsStarStar_le_inv_two_pow_mul`).

All proofs rely strictly on standard Lean axioms.
-/

public section

namespace Papers.arxiv_2208_06858

open Finset

/-! ### 1. Elementary Binomial Size Tail Estimates -/

section BinomialTail

private lemma cosh_half_le_exp_half_sq (t : ℝ) :
    (Real.exp (-t) + Real.exp t) / 2 ≤ Real.exp (t ^ 2 / 2) := by
  have h1 : HasSum (fun n : ℕ ↦ (-t) ^ n / (n.factorial : ℝ)) (Real.exp (-t)) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp (-t)
  have h2 : HasSum (fun n : ℕ ↦ t ^ n / (n.factorial : ℝ)) (Real.exp t) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp t
  refine le_of_tendsto ((h1.add h2).div_const 2).tendsto_sum_nat ?_
  filter_upwards with N
  have hpart :
      (∑ n ∈ Finset.range N, ((-t) ^ n / (n.factorial : ℝ) + t ^ n / (n.factorial : ℝ)) / 2) ≤
        ∑ k ∈ (Finset.range N).filter Even, (t ^ 2 / 2) ^ (k / 2) / ((k / 2).factorial : ℝ) := by
    refine (Finset.sum_le_sum fun n _ ↦ ?_).trans_eq (Finset.sum_filter _ _).symm
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · simp only [even_two, Even.mul_right, ite_true, Nat.mul_div_right _ (by omega : 0 < 2)]
      have hfac : ((2 ^ k * k.factorial : ℕ) : ℝ) ≤ ((2 * k).factorial : ℝ) := by
        exact_mod_cast Nat.two_pow_mul_factorial_le_factorial_two_mul k
      rw [show (-t) ^ (2 * k) = (t ^ 2) ^ k by rw [pow_mul, neg_sq],
        show t ^ (2 * k) = (t ^ 2) ^ k by rw [pow_mul],
        show ((t ^ 2) ^ k / ((2 * k).factorial : ℝ) + (t ^ 2) ^ k / ((2 * k).factorial : ℝ)) / 2
          = (t ^ 2) ^ k / ((2 * k).factorial : ℝ) by ring,
        show (t ^ 2 / 2) ^ k / (k.factorial : ℝ) = (t ^ 2) ^ k / ((2 ^ k * k.factorial : ℕ) : ℝ)
          by rw [div_pow, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]; ring]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) hfac
    · have hodd : (-t) ^ (2 * k + 1) = -(t ^ (2 * k + 1)) := by
        rw [pow_add, pow_one, pow_mul, neg_sq, ← pow_mul]; ring
      simp only [Nat.not_even_iff_odd.mpr ⟨k, rfl⟩, ite_false, hodd]; ring_nf; exact le_rfl
  have hsub : ((Finset.range N).filter Even).image (· / 2) ⊆ Finset.range N := fun m hm ↦ by
    rcases Finset.mem_image.mp hm with ⟨k, hk, rfl⟩
    exact Finset.mem_range.mpr (by have := Finset.mem_range.mp (Finset.mem_filter.mp hk).1; omega)
  refine hpart.trans ((le_of_eq ?_).trans ((Finset.sum_le_sum_of_subset_of_nonneg hsub
    fun _ _ _ ↦ by positivity).trans (Real.sum_le_exp_of_nonneg (by positivity) N)))
  symm; rw [Finset.sum_image]
  intro a ha b hb hab; dsimp only at hab
  rcases (Finset.mem_filter.mp ha).2 with ⟨_, rfl⟩
  rcases (Finset.mem_filter.mp hb).2 with ⟨_, rfl⟩; omega

private lemma sum_powerset_exp_sub_half_card {U : Type*} (θ : ℝ) (A : Finset U) :
    ∑ W ∈ A.powerset, Real.exp (θ * ((W.card : ℝ) - (A.card : ℝ) / 2)) =
      (Real.exp (-θ / 2) + Real.exp (θ / 2)) ^ A.card := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hdisj : Disjoint s.powerset (s.powerset.image (insert a)) :=
      Finset.disjoint_left.mpr fun _ hW1 hW2 ↦ by
        rcases Finset.mem_image.mp hW2 with ⟨_, _, rfl⟩
        exact ha ((Finset.mem_powerset.mp hW1) (Finset.mem_insert_self a _))
    have hinj : Set.InjOn (insert a) (s.powerset : Set (Finset U)) := fun _ h1 _ h2 heq ↦ by
      rw [← Finset.erase_insert (fun h ↦ ha (Finset.mem_powerset.mp (Finset.mem_coe.mp h1) h)),
        ← Finset.erase_insert (fun h ↦ ha (Finset.mem_powerset.mp (Finset.mem_coe.mp h2) h)), heq]
    rw [Finset.powerset_insert, Finset.sum_union hdisj, Finset.sum_image hinj,
      Finset.card_insert_of_notMem ha, Nat.cast_add, Nat.cast_one]
    have hs1 : ∑ W ∈ s.powerset, Real.exp (θ * ((W.card : ℝ) - ((s.card : ℝ) + 1) / 2)) =
        Real.exp (-θ / 2) * ∑ W ∈ s.powerset, Real.exp (θ * ((W.card : ℝ) - (s.card : ℝ) / 2)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun W _ ↦ ?_
      rw [← Real.exp_add]; congr 1; ring
    have hs2 : ∑ W ∈ s.powerset,
        Real.exp (θ * (((insert a W).card : ℝ) - ((s.card : ℝ) + 1) / 2)) =
        Real.exp (θ / 2) * ∑ W ∈ s.powerset, Real.exp (θ * ((W.card : ℝ) - (s.card : ℝ) / 2)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun W hW ↦ ?_
      rw [Finset.card_insert_of_notMem (fun h ↦ ha (Finset.mem_powerset.mp hW h)),
        Nat.cast_add, Nat.cast_one, ← Real.exp_add]; congr 1; ring
    rw [hs1, hs2, ih, pow_succ']; ring

/-- Binomial moment-generating upper bound: for any finite `U` and `θ : ℝ`,
`∑ W : Finset U, exp (θ * (W.card - |U| / 2)) ≤ 2 ^ |U| * exp (|U| * θ ^ 2 / 8)`. -/
theorem sum_exp_sub_half_card_le {U : Type*} [Fintype U] (θ : ℝ) :
    ∑ W : Finset U, Real.exp (θ * ((W.card : ℝ) - (Fintype.card U : ℝ) / 2)) ≤
      2 ^ Fintype.card U * Real.exp ((Fintype.card U : ℝ) * θ ^ 2 / 8) := by
  classical
  rw [show (Finset.univ : Finset (Finset U)) = (Finset.univ : Finset U).powerset by ext; simp,
    ← Finset.card_univ (α := U), sum_powerset_exp_sub_half_card θ Finset.univ]
  have hbase : Real.exp (-θ / 2) + Real.exp (θ / 2) ≤ 2 * Real.exp (θ ^ 2 / 8) := by
    have hc := cosh_half_le_exp_half_sq (θ / 2)
    rw [show -(θ / 2) = -θ / 2 by ring, show (θ / 2) ^ 2 / 2 = θ ^ 2 / 8 by ring] at hc; linarith
  have hpow_le := pow_le_pow_left₀ (by positivity) hbase (Fintype.card U)
  rw [mul_pow, ← Real.exp_nat_mul] at hpow_le; simpa [mul_div_assoc] using hpow_le

private lemma card_filter_exp_tail_le {U : Type*} [Fintype U] {δ : ℝ} (hδ : 0 ≤ δ) (σ : ℝ)
    (hσ : σ = 1 ∨ σ = -1) :
    ((Finset.univ.filter fun W : Finset U ↦
        δ * (Fintype.card U : ℝ) ≤ σ * ((W.card : ℝ) - (Fintype.card U : ℝ) / 2)).card : ℝ) ≤
      2 ^ Fintype.card U * Real.exp (-2 * δ ^ 2 * (Fintype.card U : ℝ)) := by
  set n : ℕ := Fintype.card U
  set F := Finset.univ.filter fun W : Finset U ↦ δ * (n : ℝ) ≤ σ * ((W.card : ℝ) - (n : ℝ) / 2)
  have hmul : (F.card : ℝ) * Real.exp (4 * δ ^ 2 * (n : ℝ)) ≤
      ∑ W : Finset U, Real.exp ((4 * σ * δ) * ((W.card : ℝ) - (n : ℝ) / 2)) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine (Finset.sum_le_sum fun W hW ↦ Real.exp_le_exp.mpr <| by
      linarith [mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hW).2
        (by positivity : 0 ≤ 4 * δ)]).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun _ _ _ ↦ (Real.exp_pos _).le)
  have hsum := sum_exp_sub_half_card_le (U := U) (4 * σ * δ)
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  rw [show (n : ℝ) * (4 * σ * δ) ^ 2 / 8 = 2 * δ ^ 2 * (n : ℝ) by rw [mul_pow, mul_pow, hσ2]; ring]
    at hsum
  refine ((le_div_iff₀ (Real.exp_pos (4 * δ ^ 2 * (n : ℝ)))).mpr (hmul.trans hsum)).trans_eq ?_
  rw [mul_div_assoc, ← Real.exp_sub]; congr 2; ring

/-- Two-sided Chernoff tail bound on the cardinality of a uniform random subset of `U`. -/
theorem card_filter_card_sub_half_ge {U : Type*} [Fintype U] {δ : ℝ} (hδ : 0 ≤ δ) :
    ((Finset.univ.filter fun W : Finset U ↦
        δ * (Fintype.card U : ℝ) ≤
          |(W.card : ℝ) - (Fintype.card U : ℝ) / 2|).card : ℝ) ≤
      2 * 2 ^ Fintype.card U * Real.exp (-2 * δ ^ 2 * (Fintype.card U : ℝ)) := by
  classical
  set n : ℕ := Fintype.card U
  let Fpos := Finset.univ.filter fun W : Finset U ↦ δ * (n : ℝ) ≤ 1 * ((W.card : ℝ) - (n : ℝ) / 2)
  let Fneg :=
    Finset.univ.filter fun W : Finset U ↦ δ * (n : ℝ) ≤ (-1) * ((W.card : ℝ) - (n : ℝ) / 2)
  have hF_sub : (Finset.univ.filter fun W : Finset U ↦
      δ * (n : ℝ) ≤ |(W.card : ℝ) - (n : ℝ) / 2|) ⊆ Fpos ∪ Fneg := fun W hW ↦ by
    rcases le_abs'.mp (Finset.mem_filter.mp hW).2 with h | h
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩)
  have hcard : ((Finset.univ.filter fun W : Finset U ↦
      δ * (n : ℝ) ≤ |(W.card : ℝ) - (n : ℝ) / 2|).card : ℝ) ≤ (Fpos.card : ℝ) + (Fneg.card : ℝ) :=
    by exact_mod_cast (Finset.card_le_card hF_sub).trans (Finset.card_union_le _ _)
  linarith [card_filter_exp_tail_le (U := U) hδ 1 (Or.inl rfl),
    card_filter_exp_tail_le (U := U) hδ (-1) (Or.inr rfl)]

private lemma card_filter_subtype_mem_eq {V : Type*} [Fintype V] [DecidableEq V]
    (C : Finset V) (P : Finset {v : V // v ∈ C} → Prop) [DecidablePred P] :
    ((Finset.univ.filter fun W : Finset V ↦ P (W.subtype (· ∈ C))).card : ℝ) =
      ((Finset.univ.filter P).card : ℝ) * (2 : ℝ) ^ (Fintype.card V - C.card) := by
  let U := {v : V // v ∈ C}; let Uc := {v : V // v ∉ C}
  let E : Finset V ≃ Finset U × Finset Uc :=
    { toFun := fun W ↦ (W.subtype (· ∈ C), W.subtype (· ∉ C))
      invFun := fun p ↦ p.1.map ⟨Subtype.val, Subtype.val_injective⟩ ∪
        p.2.map ⟨Subtype.val, Subtype.val_injective⟩
      left_inv := fun W ↦ by ext v; by_cases hv : v ∈ C <;> simp [hv]
      right_inv := fun ⟨A, B⟩ ↦ Prod.ext
        (Finset.ext fun ⟨v, hv⟩ ↦ by
          dsimp only; rw [mem_subtype, mem_union, mem_map, mem_map]; simp [hv])
        (Finset.ext fun ⟨v, hv⟩ ↦ by
          dsimp only; rw [mem_subtype, mem_union, mem_map, mem_map]; simp [hv]) }
  have him : (Finset.univ.filter fun W : Finset V ↦ P (W.subtype (· ∈ C))).map E.toEmbedding =
      (Finset.univ.filter P) ×ˢ (Finset.univ : Finset (Finset Uc)) := by
    ext ⟨A, B⟩; simp only [mem_map, Equiv.coe_toEmbedding, mem_filter, mem_univ, true_and,
      mem_product, and_true]
    exact ⟨fun ⟨W, hW, hEW⟩ ↦ (show W.subtype (· ∈ C) = A from congrArg Prod.fst hEW) ▸ hW,
      fun hA ↦ ⟨E.symm (A, B), by rwa [show (E.symm (A, B)).subtype (· ∈ C) = A from
        congrArg Prod.fst (E.apply_symm_apply (A, B))], E.apply_symm_apply _⟩⟩
  exact_mod_cast show (Finset.univ.filter fun W : Finset V ↦ P (W.subtype (· ∈ C))).card =
      (Finset.univ.filter P).card * 2 ^ (Fintype.card V - C.card) by
    rw [← card_map E.toEmbedding, him, card_product, card_univ, Fintype.card_finset,
      Fintype.card_subtype_compl (fun v : V ↦ v ∈ C), Fintype.card_subtype,
      filter_mem_eq_inter, univ_inter]

/-- Two-sided Chernoff tail bound on `|(W ∩ C).card - C.card / 2|` for a fixed `C : Finset V`. -/
theorem card_filter_inter_card_sub_half_ge {V : Type*} [Fintype V] [DecidableEq V]
    (C : Finset V) {δ : ℝ} (hδ : 0 ≤ δ) :
    ((Finset.univ.filter fun W : Finset V ↦
        δ * (C.card : ℝ) ≤ |((W ∩ C).card : ℝ) - (C.card : ℝ) / 2|).card : ℝ) ≤
      2 * 2 ^ Fintype.card V * Real.exp (-2 * δ ^ 2 * (C.card : ℝ)) := by
  classical
  have hC_card : Fintype.card {v : V // v ∈ C} = C.card := Fintype.card_coe C
  let P : Finset {v : V // v ∈ C} → Prop := fun A ↦
    δ * (Fintype.card {v : V // v ∈ C} : ℝ) ≤
      |(A.card : ℝ) - (Fintype.card {v : V // v ∈ C} : ℝ) / 2|
  have heq : (Finset.univ.filter fun W : Finset V ↦
      δ * (C.card : ℝ) ≤ |((W ∩ C).card : ℝ) - (C.card : ℝ) / 2|) =
      Finset.univ.filter fun W : Finset V ↦ P (W.subtype (· ∈ C)) := by
    ext W; simp only [P, mem_filter, mem_univ, true_and, hC_card, card_subtype, filter_mem_eq_inter]
  rw [heq, card_filter_subtype_mem_eq C P]
  have hpow : (2 : ℝ) ^ C.card * (2 : ℝ) ^ (Fintype.card V - C.card) = (2 : ℝ) ^ Fintype.card V :=
    by rw [← pow_add, Nat.add_sub_of_le (Finset.card_le_univ C)]
  refine (mul_le_mul_of_nonneg_right (card_filter_card_sub_half_ge (U := {v : V // v ∈ C}) hδ)
    (by positivity)).trans_eq ?_
  rw [hC_card, ← hpow]; ring

end BinomialTail

/-! ### 2. One-Step Deletion and Universal Sequential-Deletion Lemma -/

section DeletionLemma

/-- Deleting a single vertex decreases `inducedIndepNum G S` by at most `1`. -/
theorem inducedIndepNum_sub_one_le_erase {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) (v : V) :
    inducedIndepNum G S - 1 ≤ inducedIndepNum G (S.erase v) := by
  obtain ⟨I, hI, hIS, hcard⟩ := exists_isIndepSet_subset_card_eq_inducedIndepNum G S
  exact (hcard ▸ Finset.pred_card_le_card_erase).trans
    (card_le_inducedIndepNum (hI.mono (Finset.coe_subset.mpr (Finset.erase_subset v I)))
      (Finset.erase_subset_erase v hIS))

/-- If `v` lies in every maximum independent set of `G` contained in `S`, then deleting `v`
strictly decreases `inducedIndepNum`. -/
theorem inducedIndepNum_erase_lt_of_forall_mem {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) {S : Finset V} {v : V}
    (hmax : ∀ I : Finset V, G.IsIndepSet (I : Set V) → I ⊆ S →
      I.card = inducedIndepNum G S → v ∈ I) :
    inducedIndepNum G (S.erase v) < inducedIndepNum G S := by
  refine lt_of_le_of_ne (inducedIndepNum_mono G (Finset.erase_subset v S)) fun heq ↦ ?_
  obtain ⟨I, hI, hISe, hcard⟩ := exists_isIndepSet_subset_card_eq_inducedIndepNum G (S.erase v)
  have hvI := hmax I hI (hISe.trans (Finset.erase_subset v S)) (hcard.trans heq)
  exact (Finset.mem_erase.mp (hISe hvI)).1 rfl

private lemma exists_subset_card_ge_inducedIndepNum_erase_lt {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) :
    ∃ H ⊆ S, 2 * (inducedIndepNum G S : ℤ) - (S.card : ℤ) ≤ (H.card : ℤ) ∧
      ∀ v ∈ H, inducedIndepNum G (S.erase v) < inducedIndepNum G S := by
  let G_S := G.induce (S : Set V)
  let I_core := G_S.maxIndepFamily.inf' G_S.maxIndepFamily_nonempty id
  let H : Finset V := I_core.map ⟨Subtype.val, Subtype.val_injective⟩
  refine ⟨H, fun _ hv ↦ by rcases Finset.mem_map.mp hv with ⟨⟨_, hu⟩, _, rfl⟩; exact hu,
    ?_, fun _ hv ↦ ?_⟩
  · have hhaj := SimpleGraph.hajnal_card_inter_maxIndepFamily_ge G_S
    rw [← inducedIndepNum_eq_indepNum_induce] at hhaj
    have h1 : 2 * inducedIndepNum G S ≤ H.card + S.card := by
      simpa [H, I_core, Fintype.card_coe] using hhaj
    omega
  · rcases Finset.mem_map.mp hv with ⟨⟨_, _⟩, hu_core, rfl⟩
    refine inducedIndepNum_erase_lt_of_forall_mem G fun I hI hIS hIcard ↦ ?_
    have hmem : I.subtype (· ∈ S) ∈ G_S.maxIndepFamily := by
      rw [SimpleGraph.mem_maxIndepFamily_iff, ← inducedIndepNum_eq_indepNum_induce]
      exact ⟨fun ⟨_, _⟩ h1 ⟨_, _⟩ h2 hab hadj ↦ hI (Finset.mem_subtype.mp h1)
          (Finset.mem_subtype.mp h2) (fun h ↦ hab (Subtype.ext h)) hadj,
        by rw [Finset.card_subtype, Finset.filter_eq_self.mpr fun _ hx ↦ hIS hx, hIcard]⟩
    exact Finset.mem_subtype.mp (Finset.inf'_le id hmem hu_core)

private lemma descFactorial_eq_mul_pred (n L : ℕ) :
    n.descFactorial (L + 1) = n * (n - 1).descFactorial L := by
  induction L with | zero => simp | succ L ih =>
    rw [Nat.descFactorial_succ, ih, Nat.descFactorial_succ, Nat.sub_sub, Nat.add_comm 1 L,
      Nat.mul_left_comm]

private def delStepTail {V' : Type*} [DecidableEq V'] {S : Finset V'} {L : ℕ}
    (ρ : Fin (L + 1) ↪ S) : Fin L ↪ S.erase (ρ 0).1 where
  toFun j := ⟨(ρ j.succ).1, Finset.mem_erase.mpr
    ⟨fun h ↦ absurd (ρ.injective (Subtype.ext h)) (Fin.succ_ne_zero j), (ρ j.succ).2⟩⟩
  inj' _ _ h := Fin.succ_injective L
    (ρ.injective (Subtype.ext (congrArg (Subtype.val : S.erase _ → V') h)))

private def delStepSplitEquiv {V' : Type*} [DecidableEq V'] (S : Finset V') (L : ℕ) :
    (Fin (L + 1) ↪ S) ≃ Σ v : S, (Fin L ↪ S.erase v.1) where
  toFun ρ := ⟨ρ 0, delStepTail ρ⟩
  invFun p :=
    { toFun := Fin.cases p.1 (fun j ↦ ⟨(p.2 j).1, Finset.mem_of_mem_erase (p.2 j).2⟩)
      inj' := fun i₁ i₂ h ↦ by
        dsimp only at h
        induction i₁ using Fin.cases <;> induction i₂ using Fin.cases <;>
          simp only [Fin.cases_zero, Fin.cases_succ] at h
        · rfl
        · exact absurd (congrArg Subtype.val h).symm (Finset.mem_erase.mp (p.2 _).2).1
        · exact absurd (congrArg Subtype.val h) (Finset.mem_erase.mp (p.2 _).2).1
        · exact congrArg Fin.succ
            (p.2.injective (Subtype.ext (congrArg (Subtype.val : S → V') h))) }
  left_inv ρ := by ext i; induction i using Fin.cases <;> rfl
  right_inv := fun ⟨_, _⟩ ↦ Sigma.ext rfl (heq_of_eq (by ext; rfl))

private def delRemSet {V' : Type*} [DecidableEq V'] {S : Finset V'} {L : ℕ}
    (ρ : Fin L ↪ S) : Finset V' := S \ Finset.univ.image (fun j ↦ (ρ j).1)

private lemma delRemSet_succ {V' : Type*} [DecidableEq V'] {S : Finset V'} {L : ℕ}
    (ρ : Fin (L + 1) ↪ S) : delRemSet ρ = delRemSet (delStepTail ρ) := by
  ext x; simp only [delRemSet, Finset.mem_sdiff, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_erase, delStepTail]
  refine ⟨fun ⟨hxS, hnot⟩ ↦ ⟨⟨fun hx0 ↦ hnot ⟨0, hx0.symm⟩, hxS⟩, fun ⟨j, hj⟩ ↦ hnot ⟨j.succ, hj⟩⟩,
    fun ⟨⟨hne0, hxS⟩, hnot⟩ ↦ ⟨hxS, fun ⟨i, hi⟩ ↦ ?_⟩⟩
  cases i using Fin.cases with | zero => exact hne0 hi.symm | succ j => exact hnot ⟨j, hi⟩

private noncomputable def delSuccessCount {V' : Type*} [DecidableEq V'] (G' : SimpleGraph V')
    (T : ℕ) : ∀ {L : ℕ} (S : Finset V'), (Fin L ↪ S) → ℕ
  | 0, _, _ => 0
  | _ + 1, S, ρ =>
    (if inducedIndepNum G' S < T then 1
      else if inducedIndepNum G' (S.erase (ρ 0).1) < inducedIndepNum G' S then 1 else 0) +
      delSuccessCount G' T (S.erase (ρ 0).1) (delStepTail ρ)

private lemma delSuccessCount_congr {V' : Type*} [DecidableEq V'] (G' : SimpleGraph V') (T : ℕ) :
    ∀ {L : ℕ} {S₁ S₂ : Finset V'}, S₁ = S₂ → {ρ₁ : Fin L ↪ S₁} → {ρ₂ : Fin L ↪ S₂} →
      (∀ j, (ρ₁ j).1 = (ρ₂ j).1) → delSuccessCount G' T S₁ ρ₁ = delSuccessCount G' T S₂ ρ₂
  | 0, _, _, _, _, _, _ => rfl
  | _ + 1, _, _, rfl, ρ₁, ρ₂, hρ => by
    have h0 := hρ 0; dsimp [delSuccessCount]
    rw [delSuccessCount_congr G' T (congrArg _ h0)
      (ρ₁ := delStepTail ρ₁) (ρ₂ := delStepTail ρ₂) (fun j ↦ hρ j.succ), h0]

private lemma delSuccessCount_split {V' : Type*} [DecidableEq V'] (G' : SimpleGraph V') (T : ℕ)
    {L : ℕ} {S : Finset V'} (v : S) (ρ' : Fin L ↪ S.erase v.1) :
    delSuccessCount G' T S ((delStepSplitEquiv S L).symm ⟨v, ρ'⟩) =
      (if inducedIndepNum G' S < T then 1
        else if inducedIndepNum G' (S.erase v.1) < inducedIndepNum G' S then 1 else 0) +
        delSuccessCount G' T (S.erase v.1) ρ' :=
  congrArg (_ + ·) (delSuccessCount_congr G' T (congrArg (S.erase ·) rfl)
    (ρ₁ := delStepTail ((delStepSplitEquiv S L).symm ⟨v, ρ'⟩)) (ρ₂ := ρ') (fun _ ↦ rfl))

private lemma inducedIndepNum_add_delSuccessCount_le {V' : Type*} [DecidableEq V']
    (G' : SimpleGraph V') (T : ℕ) :
    ∀ {L : ℕ} (S : Finset V') (ρ : Fin L ↪ S),
      T ≤ inducedIndepNum G' (delRemSet ρ) →
      inducedIndepNum G' (delRemSet ρ) + delSuccessCount G' T S ρ ≤ inducedIndepNum G' S
  | 0, _, _, _ => by
    rw [delSuccessCount, add_zero]; exact inducedIndepNum_mono G' Finset.sdiff_subset
  | _ + 1, S, ρ, hT => by
    rw [delRemSet_succ] at hT ⊢
    have hT_S : T ≤ inducedIndepNum G' S :=
      hT.trans (inducedIndepNum_mono G' (Finset.sdiff_subset.trans (Finset.erase_subset _ _)))
    have hih := inducedIndepNum_add_delSuccessCount_le G' T (S.erase (ρ 0).1) (delStepTail ρ) hT
    simp only [delSuccessCount, not_lt.mpr hT_S, ite_false]
    split_ifs <;> have hmono := inducedIndepNum_mono G' (Finset.erase_subset (ρ 0).1 S) <;> omega

private lemma sum_exp_neg_mul_delSuccessCount_le {V' : Type*} [DecidableEq V']
    (G' : SimpleGraph V') (T : ℕ) {p θ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hθ : 0 ≤ θ) :
    ∀ (L : ℕ) (S : Finset V'), L ≤ S.card →
      (∀ S' ⊆ S, S.card - L < S'.card → S'.card ≤ S.card → T ≤ inducedIndepNum G' S' →
        p * (S'.card : ℝ) ≤ ((S'.filter fun v ↦
            inducedIndepNum G' (S'.erase v) < inducedIndepNum G' S').card : ℝ)) →
      ∑ ρ : Fin L ↪ S, Real.exp (-θ * (delSuccessCount G' T S ρ : ℝ)) ≤
        (S.card.descFactorial L : ℝ) * Real.exp (-(L : ℝ) * p * (1 - Real.exp (-θ)))
  | 0, S, _, _ => by simp [delSuccessCount]
  | L + 1, S, hLS, hstep => by
    rw [← Equiv.sum_comp (delStepSplitEquiv S L).symm, Fintype.sum_sigma]
    have hih_each : ∀ v : S, ∑ ρ' : Fin L ↪ S.erase v.1,
        Real.exp (-θ * (delSuccessCount G' T (S.erase v.1) ρ' : ℝ)) ≤
          ((S.card - 1).descFactorial L : ℝ) * Real.exp (-(L : ℝ) * p * (1 - Real.exp (-θ))) :=
      fun v ↦ by
        have hcard_er : (S.erase v.1).card = S.card - 1 := Finset.card_erase_of_mem v.2
        simpa [hcard_er] using sum_exp_neg_mul_delSuccessCount_le G' T
          hp0 hp1 hθ L (S.erase v.1) (by omega) fun S' hS' hlt hle hT ↦
            hstep S' (hS'.trans (Finset.erase_subset _ _)) (by omega)
              (hle.trans (Finset.card_le_card (Finset.erase_subset _ _))) hT
    have h1e0 : 0 ≤ 1 - Real.exp (-θ) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
    have hdesc : (S.card.descFactorial (L + 1) : ℝ) =
        (S.card : ℝ) * ((S.card - 1).descFactorial L : ℝ) := by
      exact_mod_cast descFactorial_eq_mul_pred S.card L
    have hfinish : ∀ c : S → ℝ, (∀ v, 0 ≤ c v) →
        (∑ v : S, c v ≤ (S.card : ℝ) * Real.exp (-p * (1 - Real.exp (-θ)))) →
        (∀ v ρ', Real.exp (-θ * (delSuccessCount G' T S ((delStepSplitEquiv S L).symm ⟨v, ρ'⟩) : ℝ))
          = c v * Real.exp (-θ * (delSuccessCount G' T (S.erase v.1) ρ' : ℝ))) →
        ∑ v : S, ∑ ρ' : Fin L ↪ S.erase v.1,
            Real.exp (-θ * (delSuccessCount G' T S ((delStepSplitEquiv S L).symm ⟨v, ρ'⟩) : ℝ)) ≤
          (S.card.descFactorial (L + 1) : ℝ) *
            Real.exp (-((L + 1 : ℕ) : ℝ) * p * (1 - Real.exp (-θ))) := fun c hc0 hcsum hceval ↦
      (Finset.sum_le_sum fun v _ ↦ by
        simp_rw [hceval v, ← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hih_each v) (hc0 v)).trans <| by
        rw [← Finset.sum_mul]
        refine (mul_le_mul_of_nonneg_right hcsum (by positivity)).trans_eq ?_
        rw [hdesc, Nat.cast_add, Nat.cast_one, mul_mul_mul_comm, ← Real.exp_add]; congr 2; ring
    by_cases hT : inducedIndepNum G' S < T
    · refine hfinish (fun _ ↦ Real.exp (-θ)) (fun _ ↦ (Real.exp_pos _).le) ?_
        (fun v ρ' ↦ by simp [delSuccessCount_split, hT, mul_add, Real.exp_add])
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Nat.cast_nonneg _)
      linarith [Real.add_one_le_exp (-θ), mul_le_mul_of_nonneg_right hp1 h1e0]
    · have hgood := hstep S Finset.Subset.rfl (by omega) le_rfl (not_lt.mp hT)
      set H := S.filter fun v ↦ inducedIndepNum G' (S.erase v) < inducedIndepNum G' S
      have hH_sub : H ⊆ S := Finset.filter_subset _ _
      refine hfinish (fun v ↦ if v.1 ∈ H then Real.exp (-θ) else 1)
        (fun _ ↦ by split_ifs <;> positivity) ?_ fun v ρ' ↦ by
          by_cases hvH : v.1 ∈ H
          · simp [delSuccessCount_split, hT, hvH, (Finset.mem_filter.mp hvH).2, mul_add,
              Real.exp_add]
          · have hnlt : ¬inducedIndepNum G' (S.erase v.1) < inducedIndepNum G' S :=
              fun hlt ↦ hvH (Finset.mem_filter.mpr ⟨v.2, hlt⟩)
            simp [delSuccessCount_split, hT, hvH, hnlt]
      rw [show (∑ v : S, if v.1 ∈ H then Real.exp (-θ) else (1 : ℝ)) =
          ∑ v ∈ S, if v ∈ H then Real.exp (-θ) else 1 from
        by rw [Finset.univ_eq_attach, Finset.sum_attach S fun v ↦ if v ∈ H then _ else 1],
        Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
        Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hH_sub, ← Finset.sdiff_eq_filter,
        Finset.card_sdiff_of_subset hH_sub, Nat.cast_sub (Finset.card_le_card hH_sub)]
      have hmul_p := mul_le_mul_of_nonneg_right hgood h1e0
      nlinarith [Real.add_one_le_exp (-p * (1 - Real.exp (-θ)))]

private lemma sigma_emb_ext {α V : Type*} {P : α → V → Prop} {k : ℕ} {a₁ a₂ : α}
    (ha : a₁ = a₂) {f₁ : Fin k ↪ {v // P a₁ v}} {f₂ : Fin k ↪ {v // P a₂ v}}
    (hf : ∀ i, (f₁ i).1 = (f₂ i).1) :
    (⟨a₁, f₁⟩ : Σ a : α, (Fin k ↪ {v // P a v})) = ⟨a₂, f₂⟩ := by
  subst ha; congr 1; exact Function.Embedding.ext fun i ↦ Subtype.ext (hf i)

private def splitEmbSumEquiv {V' : Type*} [Fintype V'] [DecidableEq V'] (a b : ℕ) :
    (Fin (a + b) ↪ V') ≃
      Σ τ : (Fin a ↪ V'), (Fin b ↪ {v : V' // v ∈ Finset.univ \ Finset.univ.image τ}) where
  toFun σ :=
    ⟨⟨fun i ↦ σ (Fin.castAdd b i), fun _ _ h ↦
        Fin.ext (by simpa using congrArg Fin.val (σ.injective h))⟩,
     ⟨fun j ↦ ⟨σ (Fin.natAdd a j), Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by
        simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        intro i hi; have h := congrArg Fin.val (σ.injective hi)
        simp only [Fin.val_castAdd, Fin.val_natAdd] at h; omega⟩⟩,
      fun _ _ h ↦ Fin.ext (by
        have h1 := congrArg Fin.val (σ.injective (congrArg Subtype.val h))
        simp only [Fin.val_natAdd] at h1; omega)⟩⟩
  invFun p :=
    { toFun := Fin.addCases p.1 (fun j ↦ (p.2 j).1)
      inj' := fun i₁ i₂ h ↦ by
        dsimp only at h
        induction i₁ using Fin.addCases <;> induction i₂ using Fin.addCases <;>
          simp only [Fin.addCases_left, Fin.addCases_right] at h
        · exact congrArg (Fin.castAdd b) (p.1.injective h)
        · exact absurd (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, h⟩)
            (Finset.mem_sdiff.mp (p.2 _).2).2
        · exact absurd (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, h.symm⟩)
            (Finset.mem_sdiff.mp (p.2 _).2).2
        · exact congrArg (Fin.natAdd a) (p.2.injective (Subtype.ext h)) }
  left_inv σ := by
    ext i; change Fin.addCases (fun i ↦ σ (Fin.castAdd b i)) (fun j ↦ σ (Fin.natAdd a j)) i = σ i
    induction i using Fin.addCases <;> simp [Fin.addCases_left, Fin.addCases_right]
  right_inv := fun ⟨τ, ρ⟩ ↦ sigma_emb_ext
    (P := fun (τ : Fin a ↪ V') v ↦ v ∈ Finset.univ \ Finset.univ.image τ)
    (Function.Embedding.ext fun i ↦ by
      change Fin.addCases (⇑τ) (fun j ↦ (ρ j).1) (Fin.castAdd b i) = τ i
      exact Fin.addCases_left i)
    fun j ↦ by
      change Fin.addCases (⇑τ) (fun j ↦ (ρ j).1) (Fin.natAdd a j) = (ρ j).1
      exact Fin.addCases_right j

private def remPowersetEquiv {V' : Type*} [Fintype V'] [DecidableEq V'] (m : ℕ)
    (hm : m ≤ Fintype.card V') :
    (Fin (Fintype.card V' - m) ↪ V') ≃
      Σ W : ((Finset.univ : Finset V').powersetCard m),
        (Fin (Fintype.card V' - m) ↪ {v : V' // v ∉ W.1}) where
  toFun σ :=
    ⟨⟨Finset.univ \ Finset.univ.image σ, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Finset.card_image_of_injective _ σ.injective, Finset.card_univ, Fintype.card_fin]
        omega⟩⟩,
     ⟨fun i ↦ ⟨σ i, by simp⟩, fun _ _ h ↦ σ.injective (congrArg Subtype.val h)⟩⟩
  invFun p := ⟨fun i ↦ (p.2 i).1, fun _ _ h ↦ p.2.injective (Subtype.ext h)⟩
  left_inv _ := by ext; rfl
  right_inv := fun ⟨⟨W, hW⟩, ρ⟩ ↦ by
    have hbij : Function.Bijective ρ := (Fintype.bijective_iff_injective_and_card ρ).mpr
      ⟨ρ.injective, by rw [Fintype.card_fin, Fintype.card_subtype_compl (fun v : V' ↦ v ∈ W),
        Fintype.card_subtype, Finset.filter_mem_eq_inter, Finset.univ_inter,
        (Finset.mem_powersetCard.mp hW).2]⟩
    have him : Finset.univ \ Finset.univ.image (fun i ↦ (ρ i).1) = W := by
      ext v; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_image, not_exists]
      refine ⟨fun hv ↦ ?_, fun hvW i hi ↦ (ρ i).2 (hi ▸ hvW)⟩
      by_contra hvW; obtain ⟨i, hi⟩ := hbij.2 ⟨v, hvW⟩; exact hv i (congrArg Subtype.val hi)
    exact sigma_emb_ext
      (P := fun (W : ((Finset.univ : Finset V').powersetCard m)) v ↦ v ∉ W.1)
      (Subtype.ext him) fun _ ↦ rfl

/-- **Universal sequential-deletion tail bound**: if at every stage of deleting `L = |V'| - m - i₀`
vertices starting after `i₀` deletions, any remaining subset `S` with `inducedIndepNum G' S ≥ T`
contains at least `p * |S|` vertices whose deletion strictly decreases `inducedIndepNum`, then the
fraction of `m`-subsets `W ⊆ V'` having `max T (α(G') - s) ≤ α(G'[W])` is at most
`exp (θ * s - L * p * (1 - exp (-θ)))`. -/
theorem card_filter_inducedIndepNum_ge_of_deletion {V' : Type*} [Fintype V'] [DecidableEq V']
    (G' : SimpleGraph V') {m i₀ T : ℕ} (hm : m ≤ Fintype.card V')
    (hi₀ : i₀ ≤ Fintype.card V' - m) {p θ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hθ : 0 ≤ θ)
    (hstep : ∀ S : Finset V', m < S.card → S.card ≤ Fintype.card V' - i₀ →
      T ≤ inducedIndepNum G' S →
      p * (S.card : ℝ) ≤
        ((S.filter fun v ↦ inducedIndepNum G' (S.erase v) < inducedIndepNum G' S).card : ℝ))
    (s : ℝ) :
    (((((Finset.univ : Finset V').powersetCard m).filter fun W ↦
        max (T : ℝ) ((G'.indepNum : ℝ) - s) ≤ (inducedIndepNum G' W : ℝ)).card : ℝ) /
      (((Finset.univ : Finset V').powersetCard m).card : ℝ)) ≤
      Real.exp (θ * s - ((Fintype.card V' - m - i₀ : ℕ) : ℝ) * p * (1 - Real.exp (-θ))) := by
  set n : ℕ := Fintype.card V'; set k : ℕ := n - m; set L : ℕ := n - m - i₀
  set 𝒫m := (Finset.univ : Finset V').powersetCard m
  set badW : Finset (Finset V') :=
    𝒫m.filter fun W ↦ max (T : ℝ) ((G'.indepNum : ℝ) - s) ≤ (inducedIndepNum G' W : ℝ)
  have h𝒫m_pos : (0 : ℝ) < (𝒫m.card : ℝ) := by
    rw [card_powersetCard, card_univ]; exact_mod_cast Nat.choose_pos hm
  by_cases hs : s < 0
  · have hbad : badW = ∅ := eq_empty_of_forall_notMem fun W hW ↦ by
      have := (Nat.cast_le (α := ℝ)).mpr (inducedIndepNum_le_indepNum G' W)
      linarith [(le_max_right (T : ℝ) _).trans (mem_filter.mp hW).2]
    rw [hbad, card_empty, Nat.cast_zero, zero_div]; exact (Real.exp_pos _).le
  · have hk_le : k ≤ n := Nat.sub_le n m
    have hk_eq : i₀ + L = k := by omega
    let remOf : (Fin k ↪ V') → Finset V' := fun σ ↦ univ \ univ.image σ
    let badEmb : Finset (Fin k ↪ V') := univ.filter fun σ ↦
      max (T : ℝ) ((G'.indepNum : ℝ) - s) ≤ (inducedIndepNum G' (remOf σ) : ℝ)
    have hcard_emb : (badEmb.card : ℝ) * (𝒫m.card : ℝ) =
        (badW.card : ℝ) * (Fintype.card (Fin k ↪ V') : ℝ) := by
      have hfib : ∀ W : 𝒫m, Fintype.card (Fin k ↪ {v : V' // v ∉ W.1}) = k.factorial :=
        fun ⟨W, hW⟩ ↦ by rw [Fintype.card_embedding_eq, Fintype.card_fin,
          Fintype.card_subtype_compl (fun v : V' ↦ v ∈ W), Fintype.card_subtype,
          filter_mem_eq_inter, univ_inter, (mem_powersetCard.mp hW).2, Nat.descFactorial_self]
      let E := remPowersetEquiv (V' := V') m hm
      have hmap : badEmb.map E.toEmbedding =
          (univ.filter fun W : 𝒫m ↦ W.1 ∈ badW).sigma fun _ ↦ univ := by
        ext ⟨⟨W, hW⟩, ρ⟩
        simp only [mem_map, Equiv.coe_toEmbedding, mem_sigma, mem_filter, mem_univ, true_and,
          and_true]
        constructor
        · rintro ⟨σ, hσ, hEσ⟩
          have hW_eq : remOf σ = W := congrArg (fun p ↦ p.1.1) hEσ
          exact mem_filter.mpr ⟨hW, by rw [← hW_eq]; exact (mem_filter.mp hσ).2⟩
        · intro hWbad
          refine ⟨E.symm ⟨⟨W, hW⟩, ρ⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, E.apply_symm_apply _⟩
          have hW_eq : remOf (E.symm ⟨⟨W, hW⟩, ρ⟩) = W :=
            congrArg (fun p ↦ p.1.1) (E.apply_symm_apply ⟨⟨W, hW⟩, ρ⟩)
          rw [hW_eq]; exact (mem_filter.mp hWbad).2
      have hbp : (univ.filter fun W : 𝒫m ↦ W.1 ∈ badW).card = badW.card :=
        card_bij (fun W _ ↦ W.1) (fun _ hW ↦ (mem_filter.mp hW).2) (fun _ _ _ _ h ↦ Subtype.ext h)
          fun W hW ↦ ⟨⟨W, (mem_filter.mp hW).1⟩, mem_filter.mpr ⟨mem_univ _, hW⟩, rfl⟩
      have h1 : badEmb.card = badW.card * k.factorial := by
        rw [← card_map E.toEmbedding, hmap, card_sigma,
          sum_congr rfl (fun W _ ↦ by rw [card_univ, hfib W]), sum_const, smul_eq_mul, hbp]
      have h2 : Fintype.card (Fin k ↪ V') = 𝒫m.card * k.factorial := by
        rw [Fintype.card_congr E, Fintype.card_sigma, sum_congr rfl fun W _ ↦ hfib W, sum_const,
          card_univ, smul_eq_mul, Fintype.card_coe]
      rw [h1, h2]; push_cast; ring
    have hsplit_bound : (badEmb.card : ℝ) ≤ (Fintype.card (Fin k ↪ V') : ℝ) *
        Real.exp (θ * s - (L : ℝ) * p * (1 - Real.exp (-θ))) := by
      let castEmb : (Fin k ↪ V') ≃ (Fin (i₀ + L) ↪ V') :=
        { toFun := fun σ ↦ ⟨fun i ↦ σ (Fin.cast hk_eq i), fun _ _ h ↦
            Fin.ext (by simpa using congrArg Fin.val (σ.injective h))⟩
          invFun := fun σ ↦ ⟨fun i ↦ σ (Fin.cast hk_eq.symm i), fun _ _ h ↦
            Fin.ext (by simpa using congrArg Fin.val (σ.injective h))⟩
          left_inv := fun _ ↦ by ext; rfl
          right_inv := fun _ ↦ by ext; rfl }
      let E2 := castEmb.trans (splitEmbSumEquiv (V' := V') i₀ L)
      let S₀Of : (Fin i₀ ↪ V') → Finset V' := fun τ ↦ univ \ univ.image τ
      have hS₀_card : ∀ τ : Fin i₀ ↪ V', (S₀Of τ).card = n - i₀ := fun τ ↦ by
        rw [card_sdiff_of_subset (subset_univ _), card_univ, card_image_of_injective _ τ.injective,
          card_univ, Fintype.card_fin]
      have hrem_eq : ∀ (τ : Fin i₀ ↪ V') (ρ : Fin L ↪ S₀Of τ),
          remOf (E2.symm ⟨τ, ρ⟩) = delRemSet ρ := fun τ ρ ↦ Finset.ext fun v ↦ by
        have hev : ∀ x,
            E2.symm ⟨τ, ρ⟩ x = Fin.addCases τ (fun j ↦ (ρ j).1) (Fin.cast hk_eq.symm x) :=
          fun _ ↦ rfl
        simp only [remOf, delRemSet, S₀Of, mem_sdiff, mem_univ, true_and, mem_image, not_exists]
        refine ⟨fun h ↦ ⟨fun i hi ↦ h (Fin.cast hk_eq (Fin.castAdd L i))
            (by rw [hev, Fin.cast_cast, Fin.cast_refl]; exact (Fin.addCases_left i).trans hi),
          fun j hj ↦ h (Fin.cast hk_eq (Fin.natAdd i₀ j))
            (by rw [hev, Fin.cast_cast, Fin.cast_refl]; exact (Fin.addCases_right j).trans hj)⟩,
          fun ⟨h1, h2⟩ x hx ↦ ?_⟩
        rw [hev] at hx; induction hcx : Fin.cast hk_eq.symm x using Fin.addCases with
        | left i => rw [hcx, Fin.addCases_left] at hx; exact h1 i hx
        | right j => rw [hcx, Fin.addCases_right] at hx; exact h2 j hx
      have hmap2 : badEmb.map E2.toEmbedding = univ.sigma fun τ : Fin i₀ ↪ V' ↦
          univ.filter fun ρ : Fin L ↪ S₀Of τ ↦
            max (T : ℝ) ((G'.indepNum : ℝ) - s) ≤ (inducedIndepNum G' (delRemSet ρ) : ℝ) := by
        ext ⟨τ, ρ⟩
        simp only [badEmb, mem_map, Equiv.coe_toEmbedding, mem_filter, mem_univ, true_and,
          mem_sigma]
        exact ⟨fun ⟨σ, hσ, hEσ⟩ ↦ by rwa [E2.eq_symm_apply.mpr hEσ, hrem_eq] at hσ,
          fun hp ↦ ⟨E2.symm ⟨τ, ρ⟩, by rwa [hrem_eq], E2.apply_symm_apply _⟩⟩
      have hfiber_bound : ∀ τ : Fin i₀ ↪ V',
          ((univ.filter fun ρ : Fin L ↪ S₀Of τ ↦ max (T : ℝ) ((G'.indepNum : ℝ) - s) ≤
            (inducedIndepNum G' (delRemSet ρ) : ℝ)).card : ℝ) ≤
            ((S₀Of τ).card.descFactorial L : ℝ) *
              Real.exp (θ * s - (L : ℝ) * p * (1 - Real.exp (-θ))) := fun τ ↦ by
        have hdel := sum_exp_neg_mul_delSuccessCount_le G' T hp0 hp1 hθ L (S₀Of τ)
          (by rw [hS₀_card τ]; omega) fun S' _ hlt hle hTS' ↦
            hstep S' (by rw [hS₀_card τ] at hlt; omega) (by rw [hS₀_card τ] at hle; exact hle) hTS'
        have hFτ_exp : ((univ.filter fun ρ : Fin L ↪ S₀Of τ ↦ max (T : ℝ) ((G'.indepNum : ℝ) - s) ≤
            (inducedIndepNum G' (delRemSet ρ) : ℝ)).card : ℝ) * Real.exp (-θ * s) ≤
            ∑ ρ : Fin L ↪ S₀Of τ, Real.exp (-θ * (delSuccessCount G' T (S₀Of τ) ρ : ℝ)) := by
          rw [← nsmul_eq_mul, ← sum_const]
          refine (sum_le_sum fun ρ hρ ↦ Real.exp_le_exp.mpr <| by
            have hmax := (mem_filter.mp hρ).2
            have hadd : (inducedIndepNum G' (delRemSet ρ) : ℝ) +
                (delSuccessCount G' T (S₀Of τ) ρ : ℝ) ≤ (G'.indepNum : ℝ) := by
              exact_mod_cast (inducedIndepNum_add_delSuccessCount_le G' T (S₀Of τ) ρ
                (by exact_mod_cast (le_max_left _ _).trans hmax)).trans
                (inducedIndepNum_le_indepNum G' (S₀Of τ))
            nlinarith [(le_max_right _ _).trans hmax]).trans
            (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ (Real.exp_pos _).le)
        refine ((le_div_iff₀ (Real.exp_pos (-θ * s))).mpr (hFτ_exp.trans hdel)).trans_eq ?_
        rw [mul_div_assoc, ← Real.exp_sub]; congr 2; ring
      have htot_emb : (∑ τ : Fin i₀ ↪ V', ((S₀Of τ).card.descFactorial L : ℝ)) =
          (Fintype.card (Fin k ↪ V') : ℝ) := by exact_mod_cast (by
        rw [Fintype.card_congr E2, Fintype.card_sigma]
        exact sum_congr rfl fun τ _ ↦ by
          rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe] :
        ∑ τ : Fin i₀ ↪ V', (S₀Of τ).card.descFactorial L = Fintype.card (Fin k ↪ V'))
      have hsum1 : (badEmb.card : ℝ) ≤ ∑ τ : Fin i₀ ↪ V',
          ((univ.filter fun ρ : Fin L ↪ S₀Of τ ↦ max (T : ℝ) ((G'.indepNum : ℝ) - s) ≤
            (inducedIndepNum G' (delRemSet ρ) : ℝ)).card : ℝ) := by
        rw [← card_map E2.toEmbedding, hmap2, card_sigma]; push_cast; exact le_rfl
      refine (hsum1.trans (sum_le_sum fun τ _ ↦ hfiber_bound τ)).trans_eq ?_
      rw [← sum_mul, htot_emb]
    have hcard_emb_pos : (0 : ℝ) < (Fintype.card (Fin k ↪ V') : ℝ) := by
      rw [Fintype.card_embedding_eq, Fintype.card_fin]
      exact_mod_cast Nat.descFactorial_pos.mpr hk_le
    rw [div_le_iff₀ h𝒫m_pos]; refine le_of_mul_le_mul_right ?_ hcard_emb_pos
    rw [← hcard_emb]; linarith [mul_le_mul_of_nonneg_right hsplit_bound h𝒫m_pos.le]

private lemma card_filter_window_inducedIndepNum_ge {V' : Type*} [Fintype V']
    (G' : SimpleGraph V') {δ K E : ℝ} (hE : 0 ≤ E)
    (hm_bound : ∀ m : ℕ, m ≤ Fintype.card V' →
      |(m : ℝ) - (Fintype.card V' : ℝ) / 2| < δ * (Fintype.card V' : ℝ) →
      ((((Finset.univ : Finset V').powersetCard m).filter fun W ↦
          K ≤ (inducedIndepNum G' W : ℝ)).card : ℝ) /
        (((Finset.univ : Finset V').powersetCard m).card : ℝ) ≤ E) :
    ((Finset.univ.filter fun W : Finset V' ↦
        |(W.card : ℝ) - (Fintype.card V' : ℝ) / 2| < δ * (Fintype.card V' : ℝ) ∧
          K ≤ (inducedIndepNum G' W : ℝ)).card : ℝ) ≤
      (2 : ℝ) ^ Fintype.card V' * E := by
  classical
  set n : ℕ := Fintype.card V'
  set M := (range (n + 1)).filter fun m : ℕ ↦ |(m : ℝ) - (n : ℝ) / 2| < δ * (n : ℝ)
  let cnt : ℕ → ℝ := fun m ↦ (((univ : Finset V').powersetCard m).card : ℝ)
  have hsub : (univ.filter fun W : Finset V' ↦
      |(W.card : ℝ) - (n : ℝ) / 2| < δ * (n : ℝ) ∧ K ≤ (inducedIndepNum G' W : ℝ)) ⊆
      M.biUnion fun m ↦ ((univ : Finset V').powersetCard m).filter fun W ↦
        K ≤ (inducedIndepNum G' W : ℝ) := fun W hW ↦ by
    obtain ⟨_, hwin, hK⟩ := mem_filter.mp hW
    exact mem_biUnion.mpr ⟨W.card,
      mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (card_le_univ W)), hwin⟩,
      mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ W, rfl⟩, hK⟩⟩
  have hcard_le : ((univ.filter fun W : Finset V' ↦
      |(W.card : ℝ) - (n : ℝ) / 2| < δ * (n : ℝ) ∧ K ≤ (inducedIndepNum G' W : ℝ)).card : ℝ) ≤
      ∑ m ∈ M, ((((univ : Finset V').powersetCard m).filter fun W ↦
        K ≤ (inducedIndepNum G' W : ℝ)).card : ℝ) := by
    exact_mod_cast (card_le_card hsub).trans card_biUnion_le
  have hm_le : ∑ m ∈ M, ((((univ : Finset V').powersetCard m).filter fun W ↦
      K ≤ (inducedIndepNum G' W : ℝ)).card : ℝ) ≤ ∑ m ∈ M, cnt m * E :=
    sum_le_sum fun m hm ↦ by
      have ⟨hm1, hm2⟩ := mem_filter.mp hm
      have hmn := Nat.lt_succ_iff.mp (mem_range.mp hm1)
      have hpos : (0 : ℝ) < cnt m := by
        dsimp [cnt]; rw [card_powersetCard, card_univ]; exact_mod_cast Nat.choose_pos hmn
      exact (div_le_iff₀' hpos).mp (hm_bound m hmn hm2)
  have hsum_cnt : ∑ m ∈ M, cnt m ≤ (2 : ℝ) ^ n := by
    refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun _ _ _ ↦ Nat.cast_nonneg _).trans_eq ?_
    have hcnt : ∀ m, cnt m = ((n.choose m : ℕ) : ℝ) := fun m ↦ by
      dsimp [cnt]; rw [card_powersetCard, card_univ]
    rw [sum_congr rfl fun m _ ↦ hcnt m]
    exact_mod_cast Nat.sum_range_choose n
  exact hcard_le.trans (hm_le.trans ((sum_mul M cnt E).symm.trans_le
    (mul_le_mul_of_nonneg_right hsum_cnt hE)))

end DeletionLemma

/-! ### 3. Theorem 2.10 (`main.tex:437–443`) and the Uniform `[3/8, 1]` Gap -/

section TheoremT16

private lemma one_sub_exp_neg_one_gt_five_eighths : (5 / 8 : ℝ) ≤ 1 - Real.exp (-1) := by
  have hinv : Real.exp (-1) < (2.7 : ℝ)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_strictAnti₀ (by norm_num) (lt_trans (by norm_num) Real.exp_one_gt_d9)
  linarith

private lemma exists_nat_exp_neg_mul_lt {c η : ℝ} (hc : 0 < c) (hη : 0 < η) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → Real.exp (-c * (k : ℝ)) < η := by
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt (1 / (c * η))
  refine ⟨max 1 k₀, fun k hk ↦ ?_⟩
  have hck : 1 < c * (k : ℝ) * η := by
    have := (div_lt_iff₀ (mul_pos hc hη)).mp
      (lt_of_lt_of_le hk₀ (Nat.cast_le.mpr ((le_max_right 1 k₀).trans hk)))
    linarith
  have h1η : 1 / η < Real.exp (c * (k : ℝ)) :=
    ((div_lt_iff₀ hη).mpr hck).trans_le (by linarith [Real.add_one_le_exp (c * (k : ℝ))])
  simpa [neg_mul, Real.exp_neg] using
    (inv_lt_comm₀ hη (Real.exp_pos _)).mp (by simpa [one_div] using h1η)

private lemma step_from_hajnal_ceil {V' : Type*} [Fintype V'] [DecidableEq V']
    (Gk : SimpleGraph V') {a_i₀ t_lo p : ℝ} (hp0 : 0 ≤ p) (ha1 : a_i₀ ≤ 1)
    (hineq : (1 + p) * (1 - a_i₀) ≤ 2 * t_lo) {S : Finset V'}
    (hSi₀ : S.card ≤ Fintype.card V' - Nat.ceil (a_i₀ * (Fintype.card V' : ℝ)))
    (hTS : Nat.ceil (t_lo * (Fintype.card V' : ℝ)) ≤ inducedIndepNum Gk S) :
    p * (S.card : ℝ) ≤ ((S.filter fun v ↦
        inducedIndepNum Gk (S.erase v) < inducedIndepNum Gk S).card : ℝ) := by
  set N : ℕ := Fintype.card V'
  have hceil_le : Nat.ceil (a_i₀ * (N : ℝ)) ≤ N :=
    Nat.ceil_le.mpr (mul_le_of_le_one_left (Nat.cast_nonneg N) ha1)
  have hS_le : (S.card : ℝ) ≤ (1 - a_i₀) * (N : ℝ) := by
    have : (S.card : ℝ) ≤ (N : ℝ) - (Nat.ceil (a_i₀ * (N : ℝ)) : ℝ) := by
      rw [← Nat.cast_sub hceil_le]; exact Nat.cast_le.mpr hSi₀
    linarith [Nat.le_ceil (a_i₀ * (N : ℝ))]
  have hT_ge : t_lo * (N : ℝ) ≤ (inducedIndepNum Gk S : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hTS)
  obtain ⟨H, hHS, hHcard, hHlt⟩ := exists_subset_card_ge_inducedIndepNum_erase_lt Gk S
  have hle : (H.card : ℝ) ≤ ((S.filter fun v ↦
      inducedIndepNum Gk (S.erase v) < inducedIndepNum Gk S).card : ℝ) :=
    Nat.cast_le.mpr (card_le_card fun v hv ↦ mem_filter.mpr ⟨hHS hv, hHlt v hv⟩)
  have hH : 2 * (inducedIndepNum Gk S : ℝ) - (S.card : ℝ) ≤ (H.card : ℝ) := by
    exact_mod_cast hHcard
  have h1 := mul_le_mul_of_nonneg_left hS_le (by linarith : 0 ≤ 1 + p)
  nlinarith [mul_le_mul_of_nonneg_right hineq (Nat.cast_nonneg N)]

private lemma alphaStarStar_le_sub_of_blowup_deletion {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) (p a_i₀ δ t₀ s₀ s₁ : ℝ)
    (hp0 : 0 < p) (hp1 : p ≤ 1) (ha0 : 0 ≤ a_i₀) (hδ0 : 0 < δ)
    (hδ_lt : δ < 1 / 2 - a_i₀) (ht0 : s₀ < t₀) (hs0 : 0 < s₀) (hs1 : s₁ < s₀)
    (hs₀_bar : s₀ ≤ barAlpha G) (hcoef : s₀ < (1 / 2 - a_i₀ - δ) * p * (5 / 8))
    (hdel : ∀ (k : ℕ), 1 ≤ k → ∀ S : Finset (Σ _ : Fin k, V),
      (1 / 2 - δ) * (Fintype.card (Σ _ : Fin k, V) : ℝ) < (S.card : ℝ) →
      S.card ≤ Fintype.card (Σ _ : Fin k, V) -
        Nat.ceil (a_i₀ * (Fintype.card (Σ _ : Fin k, V) : ℝ)) →
      Nat.ceil ((barAlpha G - t₀) * (Fintype.card (Σ _ : Fin k, V) : ℝ)) ≤
        inducedIndepNum (SimpleGraph.disjointUnion fun _ : Fin k ↦ G) S →
      p * (S.card : ℝ) ≤
        ((S.filter fun v ↦
          inducedIndepNum (SimpleGraph.disjointUnion fun _ : Fin k ↦ G) (S.erase v) <
            inducedIndepNum (SimpleGraph.disjointUnion fun _ : Fin k ↦ G) S).card : ℝ)) :
    alphaStarStar G ≤ barAlpha G - s₁ := by
  set n : ℕ := Fintype.card V
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  set c_del : ℝ := (1 / 2 - a_i₀ - δ) * p * (5 / 8) - s₀
  have hc_del_pos : 0 < c_del := sub_pos.mpr hcoef
  have hmargin_pos : 0 < s₀ - s₁ := sub_pos.mpr hs1
  obtain ⟨k₁, hk₁⟩ := exists_nat_exp_neg_mul_lt (mul_pos (by positivity : 0 < 2 * δ ^ 2) hn_pos)
    (by linarith : 0 < (s₀ - s₁) / 4)
  obtain ⟨k₂, hk₂⟩ := exists_nat_exp_neg_mul_lt (mul_pos (by linarith : 0 < c_del / 2) hn_pos)
    (mul_pos (by linarith : 0 < (s₀ - s₁) / 2) (Real.exp_pos (-p * (5 / 8))))
  set thresh : ℝ := max (1 / ((1 / 2 - a_i₀ - δ) * (n : ℝ)))
    (max (2 * (p * (5 / 8)) / (c_del * (n : ℝ))) (1 / ((t₀ - s₀) * (n : ℝ))))
  set k : ℕ := max (max 1 k₁) (max k₂ (Nat.ceil thresh))
  have hk_ge1 : 1 ≤ k := (le_max_left 1 k₁).trans (le_max_left _ _)
  have hk_ge_k1 : k₁ ≤ k := (le_max_right 1 k₁).trans (le_max_left _ _)
  have hk_ge_k2 : k₂ ≤ k := (le_max_left _ _).trans (le_max_right _ _)
  have hk_big : thresh ≤ (k : ℝ) :=
    (Nat.le_ceil thresh).trans (by exact_mod_cast (le_max_right k₂ _).trans (le_max_right _ _))
  let Gk := SimpleGraph.disjointUnion fun _ : Fin k ↦ G
  let V' := Σ _ : Fin k, V
  set N : ℕ := Fintype.card V'
  have hN_real : (N : ℝ) = (k : ℝ) * (n : ℝ) := by simp [N, V', n]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by rw [hN_real]; positivity
  have hN_gap : 1 ≤ (1 / 2 - a_i₀ - δ) * (N : ℝ) := by
    have := (div_le_iff₀ (mul_pos (sub_pos.mpr hδ_lt) hn_pos)).mp ((le_max_left _ _).trans hk_big)
    rw [hN_real]; nlinarith
  have hN_ts : 1 ≤ (t₀ - s₀) * (N : ℝ) := by
    have := (div_le_iff₀ (mul_pos (sub_pos.mpr ht0) hn_pos)).mp
      (((le_max_right _ _).trans (le_max_right _ _)).trans hk_big)
    rw [hN_real]; nlinarith
  have hGk_bar : barAlpha Gk = barAlpha G := barAlpha_disjointUnion_const G hk_ge1
  have hGk_star : alphaStarStar Gk = alphaStarStar G := alphaStarStar_disjointUnion_const G hk_ge1
  have hGk_indep : (Gk.indepNum : ℝ) = barAlpha G * (N : ℝ) := by
    rw [← hGk_bar, barAlpha_def, div_mul_cancel₀ _ hN_pos.ne']
  set i₀ : ℕ := Nat.ceil (a_i₀ * (N : ℝ))
  set T : ℕ := Nat.ceil ((barAlpha G - t₀) * (N : ℝ))
  set K : ℝ := (barAlpha G - s₀) * (N : ℝ)
  have hT_le_K : (T : ℝ) ≤ K := by
    by_cases hneg : (barAlpha G - t₀) * (N : ℝ) ≤ 0
    · rw [show T = Nat.ceil ((barAlpha G - t₀) * (N : ℝ)) from rfl, Nat.ceil_eq_zero.mpr hneg,
        Nat.cast_zero]
      exact mul_nonneg (sub_nonneg.mpr hs₀_bar) hN_pos.le
    · linarith [Nat.ceil_lt_add_one (not_le.mp hneg).le]
  have hm_del : ∀ m : ℕ, m ≤ N → |(m : ℝ) - (N : ℝ) / 2| < δ * (N : ℝ) →
      ((((univ : Finset V').powersetCard m).filter fun W ↦
          K ≤ (inducedIndepNum Gk W : ℝ)).card : ℝ) /
        (((univ : Finset V').powersetCard m).card : ℝ) ≤
        Real.exp (p * (5 / 8) - (c_del / 2) * (N : ℝ)) := fun m hmN hwin ↦ by
    have hm_gt : (1 / 2 - δ) * (N : ℝ) < (m : ℝ) := by linarith [(abs_lt.mp hwin).1]
    have hi₀_lt : (i₀ : ℝ) < a_i₀ * (N : ℝ) + 1 := Nat.ceil_lt_add_one (mul_nonneg ha0 hN_pos.le)
    have hi₀_le : i₀ ≤ N - m := by
      have : i₀ + m ≤ N := by exact_mod_cast (by linarith [(abs_lt.mp hwin).2] : (i₀ : ℝ) + m ≤ N)
      omega
    have hL_ge : (1 / 2 - a_i₀ - δ) * (N : ℝ) - 1 ≤ ((N - m - i₀ : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub hmN]; linarith [(abs_lt.mp hwin).2]
    have hdel_bound := card_filter_inducedIndepNum_ge_of_deletion Gk hmN hi₀_le hp0.le hp1
      zero_le_one (fun S hmS hSi₀ hTS ↦ hdel k hk_ge1 S (hm_gt.trans (by exact_mod_cast hmS))
        hSi₀ hTS) (s₀ * (N : ℝ))
    rw [hGk_indep, show barAlpha G * (N : ℝ) - s₀ * (N : ℝ) = K by ring,
      max_eq_right hT_le_K] at hdel_bound
    refine hdel_bound.trans (Real.exp_le_exp.mpr ?_)
    have h58 := one_sub_exp_neg_one_gt_five_eighths
    have hmul1 : ((N - m - i₀ : ℕ) : ℝ) * p * (5 / 8) ≤
        ((N - m - i₀ : ℕ) : ℝ) * p * (1 - Real.exp (-1)) := by gcongr
    have hmul2 : ((1 / 2 - a_i₀ - δ) * (N : ℝ) - 1) * p * (5 / 8) ≤
        ((N - m - i₀ : ℕ) : ℝ) * p * (5 / 8) := by gcongr
    have hexp_arith : 1 * (s₀ * (N : ℝ)) - ((1 / 2 - a_i₀ - δ) * (N : ℝ) - 1) * p * (5 / 8) =
        p * (5 / 8) - c_del * (N : ℝ) := by dsimp [c_del]; ring
    linarith [show (0 : ℝ) ≤ (c_del / 2) * (N : ℝ) by positivity]
  set badSize := univ.filter fun W : Finset V' ↦ δ * (N : ℝ) ≤ |(W.card : ℝ) - (N : ℝ) / 2|
  set badWin := univ.filter fun W : Finset V' ↦
    |(W.card : ℝ) - (N : ℝ) / 2| < δ * (N : ℝ) ∧ K ≤ (inducedIndepNum Gk W : ℝ)
  have hsum_split : ∑ W : Finset V', (inducedIndepNum Gk W : ℝ) / (N : ℝ) ≤
      (2 : ℝ) ^ N * (barAlpha G - s₀) + s₀ * (badSize.card : ℝ) + s₀ * (badWin.card : ℝ) := by
    have hK_div : K / (N : ℝ) = barAlpha G - s₀ := by dsimp [K]; field_simp [hN_pos.ne']
    refine (sum_le_sum fun W _ ↦ show (inducedIndepNum Gk W : ℝ) / (N : ℝ) ≤
        (barAlpha G - s₀) + (if W ∈ badSize then s₀ else 0) +
          (if W ∈ badWin then s₀ else 0) by
      have hind_le_bar : (inducedIndepNum Gk W : ℝ) / (N : ℝ) ≤ barAlpha G := by
        rw [← hGk_bar, barAlpha_def]
        exact div_le_div_of_nonneg_right
          (Nat.cast_le.mpr (inducedIndepNum_le_indepNum Gk W)) hN_pos.le
      by_cases h1 : W ∈ badSize <;> by_cases h2 : W ∈ badWin <;>
        simp only [h1, h2, ite_true, ite_false] <;> try linarith
      have hnot_win : (inducedIndepNum Gk W : ℝ) < K := by
        by_contra hge; exact h2 (mem_filter.mpr ⟨mem_univ _,
          lt_of_not_ge fun hle ↦ h1 (mem_filter.mpr ⟨mem_univ _, hle⟩), not_lt.mp hge⟩)
      linarith [div_le_div_of_nonneg_right hnot_win.le hN_pos.le]).trans_eq ?_
    simp_rw [sum_add_distrib, sum_ite_mem, univ_inter, sum_const, card_univ, Fintype.card_finset,
      nsmul_eq_mul]
    rw [show ((2 ^ N : ℕ) : ℝ) = (2 : ℝ) ^ N by push_cast; rfl]; ring
  have hbadSize_exp : Real.exp (-2 * δ ^ 2 * (N : ℝ)) < (s₀ - s₁) / 4 :=
    (Real.exp_le_exp.mpr (by rw [hN_real]; linarith)).trans_lt (hk₁ k hk_ge_k1)
  have hbadWin_exp : Real.exp (p * (5 / 8) - (c_del / 2) * (N : ℝ)) < (s₀ - s₁) / 2 := by
    have hmul := mul_lt_mul_of_pos_left (hk₂ k hk_ge_k2) (Real.exp_pos (p * (5 / 8)))
    rwa [← Real.exp_add, show p * (5 / 8) + -(c_del / 2 * (n : ℝ)) * (k : ℝ) =
        p * (5 / 8) - (c_del / 2) * (N : ℝ) by rw [hN_real]; ring,
      mul_left_comm, ← Real.exp_add, show p * (5 / 8) + (-p * (5 / 8)) = 0 by ring,
      Real.exp_zero, mul_one] at hmul
  have hsz_bound : (badSize.card : ℝ) ≤ (2 : ℝ) ^ N * ((s₀ - s₁) / 2) := by
    have h1 := card_filter_card_sub_half_ge (U := V') hδ0.le
    linarith [show 2 * (2 : ℝ) ^ N * Real.exp (-2 * δ ^ 2 * (N : ℝ)) ≤
      2 * (2 : ℝ) ^ N * ((s₀ - s₁) / 4) by gcongr]
  have hwin_bound : (badWin.card : ℝ) ≤ (2 : ℝ) ^ N * ((s₀ - s₁) / 2) :=
    (card_filter_window_inducedIndepNum_ge Gk (Real.exp_pos _).le hm_del).trans (by gcongr)
  have hs₀_le_1 : s₀ ≤ 1 := by
    have : (1 / 2 - a_i₀ - δ) * p ≤ 1 * 1 := mul_le_mul (by linarith) hp1 hp0.le (by norm_num)
    linarith
  rw [← hGk_star, alphaStarStar_def, div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ N)]
  have hm1 := mul_le_mul_of_nonneg_left hsz_bound hs0.le
  have hm2 := mul_le_mul_of_nonneg_left hwin_bound hs0.le
  have hm3 := mul_le_mul_of_nonneg_right hs₀_le_1 hmargin_pos.le
  have hm4 : (2 : ℝ) ^ N * (barAlpha G - s₀ + s₀ * (s₀ - s₁)) ≤ (2 : ℝ) ^ N * (barAlpha G - s₁) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  linarith [show (2 : ℝ) ^ N * (barAlpha G - s₀) + s₀ * ((2 : ℝ) ^ N * ((s₀ - s₁) / 2)) +
      s₀ * ((2 : ℝ) ^ N * ((s₀ - s₁) / 2)) =
      (2 : ℝ) ^ N * (barAlpha G - s₀ + s₀ * (s₀ - s₁)) by ring]

/-- **Theorem 2.10 (`main.tex:437–443`)**: if `α(G) = (1 / 4 + τ) |V|` with `0 < τ < 1 / 4`, then
`α**(G) ≤ 1 / 4 + τ - τ ^ 2 / 3`. -/
theorem theorem_t16 {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) {τ : ℝ}
    (hτ0 : 0 < τ) (hτ4 : τ < 1 / 4)
    (hα : (G.indepNum : ℝ) = (1 / 4 + τ) * (Fintype.card V : ℝ)) :
    alphaStarStar G ≤ 1 / 4 + τ - τ ^ 2 / 3 := by
  classical
  have hbar : barAlpha G = 1 / 4 + τ := by
    rw [barAlpha_def, hα, mul_div_cancel_right₀ _ (by positivity)]
  rw [← hbar]
  refine alphaStarStar_le_sub_of_blowup_deletion G τ (1 / 2 - τ) (τ ^ 2 / 20) (τ ^ 2 / 2)
    ((2 / 5 : ℝ) * τ ^ 2) (τ ^ 2 / 3) hτ0 (by linarith) (by linarith) (by positivity)
    (by nlinarith) (by nlinarith) (by positivity) (by nlinarith) (by rw [hbar]; nlinarith) ?_ ?_
  · have h1 : (1 / 2 - (1 / 2 - τ) - τ ^ 2 / 20) * τ * (5 / 8) - (2 / 5 : ℝ) * τ ^ 2 =
        τ ^ 2 * (9 / 40 - τ / 32) := by ring
    nlinarith [show (0 : ℝ) < 9 / 40 - τ / 32 by linarith]
  · intro k _ S _ hSi₀ hTS
    rw [hbar] at hTS
    exact step_from_hajnal_ceil _ hτ0.le (by linarith) (by
      have hcomb : 2 * (1 / 4 + τ - τ ^ 2 / 2) - (1 + τ) * (1 - (1 / 2 - τ)) =
          τ * (1 / 2 - 2 * τ) := by ring
      nlinarith [mul_nonneg hτ0.le (by linarith : 0 ≤ 1 / 2 - 2 * τ)]) hSi₀ hTS

/-- Inequality variant of `theorem_t16` under `(G.indepNum : ℝ) ≤ (1 / 4 + τ) * |V|`. -/
theorem theorem_t16_le {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) {τ : ℝ}
    (hτ0 : 0 < τ) (hτ4 : τ < 1 / 4)
    (hα : (G.indepNum : ℝ) ≤ (1 / 4 + τ) * (Fintype.card V : ℝ)) :
    alphaStarStar G ≤ 1 / 4 + τ - τ ^ 2 / 3 := by
  by_cases h14 : barAlpha G ≤ 1 / 4
  · exact (alphaStarStar_le_barAlpha G).trans (by nlinarith)
  · set τ' : ℝ := barAlpha G - 1 / 4
    have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) := by positivity
    have hbar_le : barAlpha G ≤ 1 / 4 + τ := by rw [barAlpha_def]; exact (div_le_iff₀ hVpos).mpr hα
    have hτ'le : τ' ≤ τ := by dsimp [τ']; linarith
    have hα' : (G.indepNum : ℝ) = (1 / 4 + τ') * (Fintype.card V : ℝ) := by
      dsimp [τ']; rw [barAlpha_def]; field_simp [hVpos.ne']; ring
    have hres := theorem_t16 G (sub_pos.mpr (lt_of_not_ge h14)) (lt_of_le_of_lt hτ'le hτ4) hα'
    have hdiff : (τ - τ ^ 2 / 3) - (τ' - τ' ^ 2 / 3) = (τ - τ') * (1 - (τ + τ') / 3) := by ring
    nlinarith [mul_nonneg (sub_nonneg.mpr hτ'le) (by linarith : 0 ≤ 1 - (τ + τ') / 3)]

/-- Uniform `1 / 128` gap whenever `3 / 8 ≤ barAlpha G`. -/
theorem alphaStarStar_gap_ge_three_eighths {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (h38 : (3 / 8 : ℝ) ≤ barAlpha G) :
    alphaStarStar G ≤ barAlpha G - 1 / 128 := by
  classical
  by_cases h58 : (5 / 8 : ℝ) ≤ barAlpha G
  · linarith [alphaStarStar_le_half G]
  · refine alphaStarStar_le_sub_of_blowup_deletion G (1 / 8) (3 / 8) (1 / 1000) (1 / 64)
      (1 / 120) (1 / 128) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith) (by norm_num) ?_
    intro k _ S _ hSi₀ hTS
    exact step_from_hajnal_ceil _ (by norm_num) (by norm_num) (by linarith) hSi₀ hTS

end TheoremT16

/-! ### 4. Theorem 2.11 (`main.tex:445–453`) for Regular Graphs (`α(G) = (1/8 + τ) |V|`) -/

section TheoremP17

/-- Any finite `d`-regular graph contains a `2`-independent set `S` (pairwise disjoint closed
neighborhoods) of size at least `|V| / (d ^ 2 + 1)`. -/
theorem exists_two_indep_disjoint_closedNeighbor_finset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [G.LocallyFinite] {d : ℕ} (hreg : G.IsRegularOfDegree d) :
    ∃ S : Finset V,
      (∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ ≠ s₂ →
        Disjoint (insert s₁ (G.neighborFinset s₁)) (insert s₂ (G.neighborFinset s₂))) ∧
      Fintype.card V ≤ (d ^ 2 + 1) * S.card := by
  let closedN (v : V) : Finset V := insert v (G.neighborFinset v)
  let ball2 (v : V) : Finset V :=
    closedN v ∪ (G.neighborFinset v).biUnion fun u ↦ (G.neighborFinset u).erase v
  have hball_card : ∀ v : V, (ball2 v).card ≤ d ^ 2 + 1 := fun v ↦ by
    have hdeg_v : (G.neighborFinset v).card = d := by
      rw [SimpleGraph.card_neighborFinset_eq_degree, hreg v]
    rcases Nat.eq_zero_or_pos d with rfl | _
    · simp [ball2, closedN, card_eq_zero.mp hdeg_v]
    · have hc1 : (closedN v).card ≤ 1 + d := by simp [closedN, hdeg_v, add_comm]
      have hc2 : ((G.neighborFinset v).biUnion fun u ↦ (G.neighborFinset u).erase v).card ≤
          d * (d - 1) := card_biUnion_le.trans <| (sum_le_sum fun u hu ↦ by
        rw [card_erase_of_mem ((SimpleGraph.mem_neighborFinset G u v).mpr
            (G.adj_symm ((SimpleGraph.mem_neighborFinset G v u).mp hu))),
          SimpleGraph.card_neighborFinset_eq_degree, hreg u]).trans_eq
        (by rw [sum_const, hdeg_v, smul_eq_mul])
      have harith : 1 + d + d * (d - 1) = d ^ 2 + 1 := by
        cases d with | zero => omega | succ m => simp only [Nat.succ_sub_one]; ring
      exact (card_union_le _ _).trans (by linarith)
  have hball_disj : ∀ {v w : V}, w ∉ ball2 v → Disjoint (closedN v) (closedN w) :=
    fun {v w} hnw ↦ Finset.disjoint_left.mpr fun x hxv hxw ↦ hnw <| by
      simp only [ball2, closedN, mem_union, mem_insert, SimpleGraph.mem_neighborFinset,
        mem_biUnion, mem_erase] at hxv hxw ⊢
      rcases hxv with rfl | hvx <;> rcases hxw with rfl | hwx
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr hwx.symm)
      · exact Or.inl (Or.inr hvx)
      · exact (em (w = v)).elim (Or.inl ∘ Or.inl) fun h ↦ Or.inr ⟨x, hvx, h, hwx.symm⟩
  have hrec : ∀ k : ℕ, ∀ U : Finset V, U.card = k →
      ∃ S ⊆ U, (∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ ≠ s₂ → Disjoint (closedN s₁) (closedN s₂)) ∧
        U.card ≤ (d ^ 2 + 1) * S.card := fun k ↦ Nat.strong_induction_on k fun k ih U hUk ↦ by
    rcases U.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
    · exact ⟨∅, Subset.rfl, fun _ h ↦ absurd h (notMem_empty _), by simp⟩
    · have hv_ball : v ∈ ball2 v := mem_union_left _ (mem_insert_self _ _)
      have hlt : (U \ ball2 v).card < U.card := card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset, fun h ↦ (mem_sdiff.mp (h ▸ hv)).2 hv_ball⟩)
      obtain ⟨S', hS'sub, hS'disj, hS'card⟩ := ih (U \ ball2 v).card (hUk ▸ hlt) _ rfl
      have hvS' : v ∉ S' := fun h ↦ (mem_sdiff.mp (hS'sub h)).2 hv_ball
      refine ⟨insert v S', insert_subset_iff.mpr ⟨hv, hS'sub.trans sdiff_subset⟩,
        fun s₁ hs₁ s₂ hs₂ hne ↦ ?_, ?_⟩
      · rcases mem_insert.mp hs₁ with rfl | hs₁' <;> rcases mem_insert.mp hs₂ with rfl | hs₂'
        · exact absurd rfl hne
        · exact hball_disj (mem_sdiff.mp (hS'sub hs₂')).2
        · exact (hball_disj (mem_sdiff.mp (hS'sub hs₁')).2).symm
        · exact hS'disj s₁ hs₁' s₂ hs₂' hne
      · have := card_sdiff_add_card_inter U (ball2 v)
        have := (card_le_card (inter_subset_right (s₁ := U))).trans (hball_card v)
        rw [card_insert_of_notMem hvS', mul_add, mul_one]; omega
  simpa [closedN] using hrec (Fintype.card V) univ card_univ

/-- Deleting closed neighborhoods of a `2`-independent set `S` bounds `α**(G)` below `ᾱ(G)`. -/
theorem alphaStarStar_le_sub_of_two_indep {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [G.LocallyFinite] {d : ℕ} (hreg : G.IsRegularOfDegree d) {S : Finset V}
    (hdisj : ∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ ≠ s₂ →
      Disjoint (insert s₁ (G.neighborFinset s₁)) (insert s₂ (G.neighborFinset s₂))) :
    alphaStarStar G ≤
      barAlpha G - (S.card : ℝ) / ((Fintype.card V : ℝ) * (2 : ℝ) ^ (d + 1)) := by
  let closedN (s : V) : Finset V := insert s (G.neighborFinset s)
  let M (W : Finset V) : Finset V := S.filter fun s ↦ Disjoint W (closedN s)
  have hbound_W : ∀ W : Finset V,
      (inducedIndepNum G W : ℝ) + ((M W).card : ℝ) ≤ (G.indepNum : ℝ) := fun W ↦ by
    obtain ⟨I, hI, hIW, hIcard⟩ := exists_isIndepSet_subset_card_eq_inducedIndepNum G W
    have hdisj_IM : Disjoint I (M W) := Finset.disjoint_left.mpr fun s hsI hsM ↦
      Finset.disjoint_left.mp (mem_filter.mp hsM).2 (hIW hsI) (mem_insert_self s _)
    have hMW_adj : ∀ {a b}, a ∈ I → b ∈ M W → ¬G.Adj a b := fun ha hb had ↦
      Finset.disjoint_left.mp (mem_filter.mp hb).2 (hIW ha)
        (mem_insert_of_mem ((SimpleGraph.mem_neighborFinset G _ _).mpr had.symm))
    have hind : G.IsIndepSet ((I ∪ M W : Finset V) : Set V) := fun x hx y hy hxy hadj ↦ by
      rcases mem_union.mp (mem_coe.mp hx) with hxI | hxM <;>
        rcases mem_union.mp (mem_coe.mp hy) with hyI | hyM
      · exact hI hxI hyI hxy hadj
      · exact hMW_adj hxI hyM hadj
      · exact hMW_adj hyI hxM hadj.symm
      · exact Finset.disjoint_left.mp
          (hdisj x (mem_filter.mp hxM).1 y (mem_filter.mp hyM).1 hxy) (mem_insert_self x _)
          (mem_insert_of_mem ((SimpleGraph.mem_neighborFinset G y x).mpr hadj.symm))
    have hle := hind.card_le_indepNum
    rw [card_union_of_disjoint hdisj_IM, hIcard] at hle; exact_mod_cast hle
  have hsum_M : (S.card : ℝ) * ((2 : ℝ) ^ Fintype.card V / (2 : ℝ) ^ (d + 1)) ≤
      ∑ W : Finset V, ((M W).card : ℝ) := by
    simp_rw [show ∀ W : Finset V, ((M W).card : ℝ) = ∑ s ∈ S,
        if Disjoint W (closedN s) then (1 : ℝ) else 0 from fun W ↦ by
      simp only [M, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]]
    rw [sum_comm, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun s _ ↦ ?_
    have hfilt : (univ.filter fun W : Finset V ↦ Disjoint W (closedN s)) =
        (closedN s)ᶜ.powerset := by ext W; simp [mem_powerset, subset_compl_iff_disjoint_left,
      disjoint_comm]
    have hclosed_le : (closedN s).card ≤ d + 1 := (card_insert_le _ _).trans (by
      rw [SimpleGraph.card_neighborFinset_eq_degree, hreg s])
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, hfilt, card_powerset, card_compl,
      Nat.cast_pow, Nat.cast_ofNat,
      div_le_iff₀' (by positivity : (0 : ℝ) < (2 : ℝ) ^ (d + 1)), ← pow_add]
    have := card_le_univ (closedN s); exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega)
  have hsum_ind : ∑ W : Finset V, (inducedIndepNum G W : ℝ) ≤
      (2 : ℝ) ^ Fintype.card V * (G.indepNum : ℝ) -
        (S.card : ℝ) * ((2 : ℝ) ^ Fintype.card V / (2 : ℝ) ^ (d + 1)) := by
    have h1 := sum_le_sum fun W (_ : W ∈ univ) ↦ hbound_W W
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_finset, nsmul_eq_mul,
      show ((2 ^ Fintype.card V : ℕ) : ℝ) = (2 : ℝ) ^ Fintype.card V by push_cast; rfl] at h1
    linarith
  have hVpos : (0 : ℝ) < (Fintype.card V : ℝ) := by positivity
  rw [alphaStarStar_def, barAlpha_def, ← sum_div, div_div,
    div_le_iff₀ (mul_pos hVpos (by positivity : (0 : ℝ) < (2 : ℝ) ^ Fintype.card V))]
  have hsub_eq : ((G.indepNum : ℝ) / (Fintype.card V : ℝ) -
        (S.card : ℝ) / ((Fintype.card V : ℝ) * (2 : ℝ) ^ (d + 1))) *
      ((Fintype.card V : ℝ) * (2 : ℝ) ^ Fintype.card V) =
      (2 : ℝ) ^ Fintype.card V * (G.indepNum : ℝ) -
        (S.card : ℝ) * ((2 : ℝ) ^ Fintype.card V / (2 : ℝ) ^ (d + 1)) := by field_simp [hVpos.ne']
  linarith

private lemma isRegularOfDegree_disjointUnion {V : Type*} (G : SimpleGraph V)
    [G.LocallyFinite] {k d : ℕ} (hreg : G.IsRegularOfDegree d)
    [(SimpleGraph.disjointUnion fun _ : Fin k ↦ G).LocallyFinite] :
    (SimpleGraph.disjointUnion fun _ : Fin k ↦ G).IsRegularOfDegree d := fun ⟨i, v⟩ ↦ by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hcard : (G.neighborFinset v).card =
      ((SimpleGraph.disjointUnion fun _ : Fin k ↦ G).neighborFinset ⟨i, v⟩).card :=
    card_bij (fun u _ ↦ ⟨i, u⟩)
      (fun u hu ↦ by rw [SimpleGraph.mem_neighborFinset] at hu ⊢; exact ⟨rfl, hu⟩)
      (fun _ _ _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2) fun ⟨_, u⟩ hu ↦ by
        rw [SimpleGraph.mem_neighborFinset] at hu; rcases hu with ⟨h, hadj⟩
        dsimp only at h hadj; subst h
        exact ⟨u, (SimpleGraph.mem_neighborFinset G v u).mpr hadj, rfl⟩
  rw [← hcard, SimpleGraph.card_neighborFinset_eq_degree, hreg v]

private lemma binEntropyNat_cube_div_fifty_le {ε x : ℝ}
    (hε0 : 0 < ε) (hε4 : ε ≤ (10 : ℝ)⁻¹ ^ 4)
    (hx_lo : ε ^ 3 / 100 ≤ x) (hx_hi : x ≤ ε ^ 3 / 50) :
    Real.binEntropyNat x ≤ (1 / 500 : ℝ) * ε ^ 2 := by
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx_lo
  have hx1 : x < 1 := by have : ε ^ 3 ≤ 1 := pow_le_one₀ hε0.le (hε4.trans (by norm_num)); linarith
  have hlog_100 : Real.log 100 < 5 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr <|
    (lt_trans (by norm_num : (100 : ℝ) < (2.7 : ℝ) ^ 5) (pow_lt_pow_left₀
      (lt_trans (by norm_num) Real.exp_one_gt_d9) (by norm_num) (by norm_num))).trans_eq
      (by rw [← Real.exp_nat_mul]; norm_num)
  have hlog_inv : Real.log (1 / ε) ≤ 2 * Real.sqrt (1 / ε) := by
    have hs : 0 < Real.sqrt (1 / ε) := Real.sqrt_pos.mpr (by positivity)
    have hle := Real.log_le_sub_one_of_pos hs
    have h2 : 2 * Real.log (Real.sqrt (1 / ε)) = Real.log (1 / ε) := by
      rw [two_mul, ← Real.log_mul hs.ne' hs.ne', Real.mul_self_sqrt (by positivity)]
    linarith
  have hlog_x : -Real.log x ≤ 5 + 6 * Real.sqrt (1 / ε) := by
    have hle := Real.log_le_log (by positivity) hx_lo
    rw [Real.log_div (by positivity) (by norm_num), Real.log_pow, Nat.cast_ofNat] at hle
    have hneg : -Real.log ε = Real.log (1 / ε) := by rw [one_div, Real.log_inv]
    linarith
  have hsq_prod : ε * Real.sqrt (1 / ε) ≤ (10 : ℝ)⁻¹ ^ 2 := by
    have h1 : ε * Real.sqrt (1 / ε) = Real.sqrt ε := by
      calc ε * Real.sqrt (1 / ε)
          = Real.sqrt (ε ^ 2) * Real.sqrt (1 / ε) := by rw [Real.sqrt_sq hε0.le]
        _ = Real.sqrt (ε ^ 2 * (1 / ε)) := (Real.sqrt_mul (sq_nonneg ε) _).symm
        _ = Real.sqrt ε := by congr 1; field_simp [hε0.ne']
    have h10 : ((10 : ℝ)⁻¹ ^ 2 : ℝ) = Real.sqrt ((10 : ℝ)⁻¹ ^ 4) := by
      rw [show ((10 : ℝ)⁻¹ ^ 4 : ℝ) = ((10 : ℝ)⁻¹ ^ 2) ^ 2 by norm_num,
        Real.sqrt_sq (by positivity)]
    rw [h1, h10]
    exact Real.sqrt_le_sqrt hε4
  calc Real.binEntropyNat x ≤ x * (1 - Real.log x) := Real.binEntropyNat_le_mul_one_sub_log hx0 hx1
    _ ≤ (ε ^ 3 / 50) * (6 + 6 * Real.sqrt (1 / ε)) :=
        mul_le_mul hx_hi (by linarith) (by linarith [Real.log_neg hx0 hx1]) (by positivity)
    _ = ε ^ 2 * ((6 / 50 : ℝ) * ε + (6 / 50 : ℝ) * (ε * Real.sqrt (1 / ε))) := by ring
    _ ≤ ε ^ 2 * (1 / 500 : ℝ) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg ε)
    _ = (1 / 500 : ℝ) * ε ^ 2 := by ring

private lemma inducedIndepNum_induce_subtype {V' : Type*} [DecidableEq V']
    (G' : SimpleGraph V') (C W : Finset V') :
    inducedIndepNum (G'.induce (C : Set V')) (W.subtype (· ∈ C)) =
      inducedIndepNum G' (W ∩ C) := by
  let e : ((G'.induce (C : Set V')).induce ((W.subtype (· ∈ C) : Finset C) : Set C)) ≃g
      (G'.induce ((W ∩ C : Finset V') : Set V')) :=
    { toFun := fun ⟨⟨v, hvC⟩, hvW⟩ ↦ ⟨v, mem_inter.mpr ⟨mem_subtype.mp (mem_coe.mp hvW), hvC⟩⟩
      invFun := fun ⟨v, hvWC⟩ ↦ ⟨⟨v, (mem_inter.mp (mem_coe.mp hvWC)).2⟩,
        mem_coe.mpr (mem_subtype.mpr (mem_inter.mp (mem_coe.mp hvWC)).1)⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl
      map_rel_iff' := Iff.rfl }
  rw [inducedIndepNum_eq_indepNum_induce, inducedIndepNum_eq_indepNum_induce]
  convert SimpleGraph.indepNum_eq_of_iso e

private lemma high_deg_container_size_and_exp {V' : Type*} [Fintype V'] {d : ℕ} {ε : ℝ}
    (hε0 : 0 < ε) (hε4 : ε ≤ (10 : ℝ)⁻¹ ^ 4) (hd : 50 / ε ^ 4 < (d : ℝ))
    (hε3N : 100 ≤ ε ^ 3 * (Fintype.card V' : ℝ)) {𝒞 : Finset (Finset V')}
    (h𝒞_card : 𝒞.card ≤ ∑ i ∈ range (Nat.floor ((Fintype.card V' : ℝ) / (ε * (d : ℝ))) + 1),
      (Fintype.card V').choose i)
    (h𝒞_sz : ∀ C ∈ 𝒞, (C.card : ℝ) ≤
      (Fintype.card V' : ℝ) / (ε * (d : ℝ)) + (Fintype.card V' : ℝ) / (2 - ε)) :
    (𝒞.card : ℝ) ≤ Real.exp ((1 / 500 : ℝ) * ε ^ 2 * (Fintype.card V' : ℝ)) ∧
      ∀ C ∈ 𝒞, (C.card : ℝ) ≤ (1 / 2 + ε) * (Fintype.card V' : ℝ) := by
  set N : ℕ := Fintype.card V'
  have hε_le1 : ε ≤ 1 := hε4.trans (by norm_num)
  have hε3_le : ε ^ 3 ≤ 1 := pow_le_one₀ (n := 3) hε0.le hε_le1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    by_contra h0; nlinarith [pow_pos hε0 3, Nat.cast_nonneg (α := ℝ) N]
  have hd_pos : (0 : ℝ) < (d : ℝ) := lt_trans (by positivity) hd
  have h50d : 50 ≤ ε ^ 4 * (d : ℝ) := ((div_lt_iff₀ (pow_pos hε0 4)).mp hd).le.trans_eq (by ring)
  have hεd : (N : ℝ) / (ε * (d : ℝ)) ≤ (ε ^ 3 / 50) * (N : ℝ) := by
    rw [div_le_iff₀ (by positivity),
      show (ε ^ 3 / 50) * (N : ℝ) * (ε * (d : ℝ)) = (N : ℝ) * ((ε ^ 4 * (d : ℝ)) / 50) by ring]
    simpa using mul_le_mul_of_nonneg_left
      (show (1 : ℝ) ≤ ε ^ 4 * (d : ℝ) / 50 by linarith) hN_pos.le
  refine ⟨?_, fun C hC ↦ ?_⟩
  · set m₁ : ℕ := Nat.floor ((ε ^ 3 / 50) * (N : ℝ))
    have hm₁_lo : (ε ^ 3 / 100) * (N : ℝ) ≤ (m₁ : ℝ) := by
      linarith [Nat.sub_one_lt_floor ((ε ^ 3 / 50) * (N : ℝ))]
    have hm₁_hi : (m₁ : ℝ) ≤ (ε ^ 3 / 50) * (N : ℝ) := Nat.floor_le (by positivity)
    have hsum_le : (𝒞.card : ℝ) ≤ ∑ i ∈ range (m₁ + 1), (N.choose i : ℝ) := by
      exact_mod_cast h𝒞_card.trans (sum_le_sum_of_subset
        (range_mono (Nat.succ_le_succ (Nat.floor_mono hεd))))
    have hbin := Real.sum_choose_le_exp_mul_binEntropyNat
      (by exact_mod_cast (by linarith : (1 : ℝ) ≤ (m₁ : ℝ)))
      (by exact_mod_cast (by nlinarith : 2 * (m₁ : ℝ) ≤ (N : ℝ)))
    have hent := binEntropyNat_cube_div_fifty_le hε0 hε4
      ((le_div_iff₀ hN_pos).mpr hm₁_lo) ((div_le_iff₀ hN_pos).mpr hm₁_hi)
    refine hsum_le.trans (hbin.trans (Real.exp_le_exp.mpr ?_))
    nlinarith [mul_le_mul_of_nonneg_left hent hN_pos.le]
  · have h2sub : (N : ℝ) / (2 - ε) ≤ (1 / 2 + ε / 2) * (N : ℝ) := by
      rw [div_le_iff₀ (by linarith)]
      have hsq : ε ^ 2 ≤ ε := by rw [sq]; exact mul_le_of_le_one_right hε0.le hε_le1
      nlinarith [show 1 ≤ (1 / 2 + ε / 2) * (2 - ε) by
        rw [show (1 / 2 + ε / 2) * (2 - ε) = 1 + (ε - ε ^ 2) / 2 by ring]; linarith]
    have hcube : ε ^ 3 / 50 ≤ ε / 2 := by
      have : ε ^ 2 ≤ 1 := pow_le_one₀ hε0.le hε_le1
      nlinarith [show ε ^ 3 = ε * ε ^ 2 by ring]
    linarith [h𝒞_sz C hC, mul_le_mul_of_nonneg_right hcube hN_pos.le]

private lemma high_deg_badInd_card_le {V' : Type*} [Fintype V'] [DecidableEq V']
    (Gk : SimpleGraph V') {τ ε : ℝ} (hε0 : 0 < ε) (hε_le : ε ≤ τ) (hε4 : ε ≤ (10 : ℝ)⁻¹ ^ 4)
    (hε3N : 100 ≤ ε ^ 3 * (Fintype.card V' : ℝ))
    (hGk_indep : (Gk.indepNum : ℝ) = (1 / 8 + τ) * (Fintype.card V' : ℝ))
    {C : Finset V'} (hC8 : (Fintype.card V' : ℝ) / 8 ≤ (C.card : ℝ))
    (hC_sz : (C.card : ℝ) ≤ (1 / 2 + ε) * (Fintype.card V' : ℝ)) :
    ((univ.filter fun W : Finset V' ↦
        |((W ∩ C).card : ℝ) - (C.card : ℝ) / 2| < (ε / 5) * (C.card : ℝ) ∧
          (1 / 8 + τ - ε ^ 2 / 35) * (Fintype.card V' : ℝ) ≤
            (inducedIndepNum Gk (W ∩ C) : ℝ)).card : ℝ) ≤
      (2 : ℝ) ^ Fintype.card V' * Real.exp (-(1 / 100 : ℝ) * ε ^ 2 * (Fintype.card V' : ℝ)) := by
  set N : ℕ := Fintype.card V'; set nC : ℕ := C.card
  set K₀ : ℝ := (1 / 8 + τ - ε ^ 2 / 35) * (N : ℝ)
  have hε_le1 : ε ≤ 1 := hε4.trans (by norm_num)
  have hε2_le_ε : ε ^ 2 ≤ ε := by rw [sq]; exact mul_le_of_le_one_right hε0.le hε_le1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    by_contra h0; nlinarith [pow_pos hε0 3, Nat.cast_nonneg (α := ℝ) N]
  have hεN_ge1 : 1 ≤ ε ^ 2 * (N : ℝ) / 100 := by
    have : ε ^ 3 * (N : ℝ) ≤ ε ^ 2 * (N : ℝ) := by
      rw [pow_succ]; exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg ε]) hN_pos.le
    linarith
  let U := {v : V' // v ∈ C}; let Gk_C : SimpleGraph U := Gk.induce (C : Set V')
  have hC_sub : Fintype.card U = nC := Fintype.card_coe C
  let P : Finset U → Prop := fun A ↦
    |(A.card : ℝ) - (nC : ℝ) / 2| < (ε / 5) * (nC : ℝ) ∧ K₀ ≤ (inducedIndepNum Gk_C A : ℝ)
  have heq_bad : (univ.filter fun W : Finset V' ↦
      |((W ∩ C).card : ℝ) - (nC : ℝ) / 2| < (ε / 5) * (nC : ℝ) ∧
        K₀ ≤ (inducedIndepNum Gk (W ∩ C) : ℝ)) =
      univ.filter fun W : Finset V' ↦ P (W.subtype (· ∈ C)) := by
    ext W; simp only [P, mem_filter, mem_univ, true_and,
      show (W ∩ C).card = (W.subtype (· ∈ C)).card by rw [card_subtype, filter_mem_eq_inter]]
    rw [inducedIndepNum_induce_subtype Gk C W]
  rw [heq_bad, card_filter_subtype_mem_eq C P]
  set i₀ : ℕ := Nat.ceil ((1 / 2 - ε) * (Fintype.card U : ℝ))
  set T : ℕ := Nat.ceil ((1 / 4 + ε - ε ^ 2 / 2) * (Fintype.card U : ℝ))
  set sC : ℝ := (ε ^ 2 / 35) * (N : ℝ)
  have hwin_C := card_filter_window_inducedIndepNum_ge Gk_C (δ := ε / 5) (K := K₀)
    (E := Real.exp (-(1 / 100 : ℝ) * ε ^ 2 * (N : ℝ))) (Real.exp_pos _).le fun mC hmC hwin ↦ by
    have hmC' : mC ≤ nC := by simpa [hC_sub] using hmC
    have hwin' : |(mC : ℝ) - (nC : ℝ) / 2| < (ε / 5) * (nC : ℝ) := by simpa [hC_sub] using hwin
    have hmC_lt : (mC : ℝ) < (1 / 2 + ε / 5) * (nC : ℝ) := by linarith [(abs_lt.mp hwin').2]
    have hi₀_lt : (i₀ : ℝ) < (1 / 2 - ε) * (nC : ℝ) + 1 := by
      simpa [i₀, hC_sub] using Nat.ceil_lt_add_one (mul_nonneg (by linarith) (Nat.cast_nonneg _))
    have hε_nC : 100 ≤ ε * (nC : ℝ) := by
      have h8 : 8 * (ε ^ 3 * (N : ℝ)) ≤ ε * (N : ℝ) := by
        have := pow_le_pow_left₀ hε0.le hε4 2
        rw [show 8 * (ε ^ 3 * (N : ℝ)) = (8 * ε ^ 2) * (ε * (N : ℝ)) by ring]
        exact (mul_le_mul_of_nonneg_right (by linarith) (by positivity)).trans (one_mul _).le
      linarith [mul_le_mul_of_nonneg_left hC8 hε0.le]
    have hi₀_le : i₀ ≤ nC - mC := by
      have : i₀ + mC ≤ nC := by exact_mod_cast (by linarith : (i₀ : ℝ) + mC ≤ nC)
      omega
    have hstep_C : ∀ S : Finset U, mC < S.card → S.card ≤ Fintype.card U - i₀ →
        T ≤ inducedIndepNum Gk_C S → ε * (S.card : ℝ) ≤ ((S.filter fun v ↦
            inducedIndepNum Gk_C (S.erase v) < inducedIndepNum Gk_C S).card : ℝ) :=
      fun S _ hSi₀ hTS ↦ step_from_hajnal_ceil Gk_C hε0.le (by linarith) (by
        nlinarith [mul_nonneg hε0.le (by linarith : 0 ≤ 1 / 2 - 2 * ε),
          show 2 * (1 / 4 + ε - ε ^ 2 / 2) - (1 + ε) * (1 - (1 / 2 - ε)) =
            ε * (1 / 2 - 2 * ε) by ring]) hSi₀ hTS
    have hdel := card_filter_inducedIndepNum_ge_of_deletion Gk_C (m := mC) (i₀ := i₀) (T := T)
      hmC (by simpa [hC_sub] using hi₀_le) hε0.le hε_le1 zero_le_one hstep_C sC
    have hT_le : (T : ℝ) ≤ K₀ := by
      have h14_pos : 0 ≤ 1 / 4 + ε - ε ^ 2 / 2 := by linarith
      have hT_lt : (T : ℝ) < (1 / 4 + ε - ε ^ 2 / 2) * (nC : ℝ) + 1 := by
        simpa [T, hC_sub] using Nat.ceil_lt_add_one (mul_nonneg h14_pos (Nat.cast_nonneg _))
      have hmulC := mul_le_mul_of_nonneg_left hC_sz h14_pos
      have h1_le : 1 ≤ (1 / 8 : ℝ) * ε * (N : ℝ) := by
        linarith [mul_le_mul_of_nonneg_right hε2_le_ε hN_pos.le]
      have hgap1 : (1 / 8 : ℝ) * ε * (N : ℝ) ≤
          ((1 / 8 + ε - ε ^ 2 / 35) - (1 / 4 + ε - ε ^ 2 / 2) * (1 / 2 + ε)) * (N : ℝ) :=
        mul_le_mul_of_nonneg_right (by
          have hq : (1 / 8 : ℝ) * ε ≤ ε * (1 / 4 - (109 / 140 : ℝ) * ε) :=
            (show (1 / 8 : ℝ) * ε = ε * (1 / 8) by ring) ▸
              mul_le_mul_of_nonneg_left (by linarith) hε0.le
          linarith [show (0 : ℝ) ≤ ε ^ 3 / 2 by positivity]) hN_pos.le
      have hετN := mul_le_mul_of_nonneg_right hε_le hN_pos.le
      dsimp [K₀]; nlinarith [sq_nonneg ε]
    have hαC_le : (Gk_C.indepNum : ℝ) - sC ≤ K₀ := by
      have h1 : (Gk_C.indepNum : ℝ) ≤ (1 / 8 + τ) * (N : ℝ) := by
        rw [← inducedIndepNum_eq_indepNum_induce, ← hGk_indep]
        exact Nat.cast_le.mpr (inducedIndepNum_le_indepNum Gk C)
      dsimp [sC, K₀]; linarith
    have hcard_sub : (((univ : Finset U).powersetCard mC).filter fun A ↦
          K₀ ≤ (inducedIndepNum Gk_C A : ℝ)).card ≤
        (((univ : Finset U).powersetCard mC).filter fun A ↦
          max (T : ℝ) ((Gk_C.indepNum : ℝ) - sC) ≤ (inducedIndepNum Gk_C A : ℝ)).card :=
      card_le_card fun A hA ↦ mem_filter.mpr
        ⟨(mem_filter.mp hA).1, (max_le hT_le hαC_le).trans (mem_filter.mp hA).2⟩
    have hpos_pm : (0 : ℝ) < (((univ : Finset U).powersetCard mC).card : ℝ) := by
      rw [card_powersetCard, card_univ]; exact_mod_cast Nat.choose_pos hmC
    refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr hcard_sub) hpos_pm.le).trans
      (hdel.trans (Real.exp_le_exp.mpr ?_))
    have hL_ge : (4 / 5 : ℝ) * ε * (nC : ℝ) - 1 ≤ ((Fintype.card U - mC - i₀ : ℕ) : ℝ) := by
      rw [hC_sub, Nat.cast_sub hi₀_le, Nat.cast_sub hmC']; linarith
    have hL_geN : (1 / 10 : ℝ) * ε * (N : ℝ) - 1 ≤ ((Fintype.card U - mC - i₀ : ℕ) : ℝ) := by
      linarith [mul_le_mul_of_nonneg_left hC8 (by positivity : 0 ≤ (4 / 5 : ℝ) * ε)]
    have hmul1 : ((Fintype.card U - mC - i₀ : ℕ) : ℝ) * ε * (5 / 8) ≤
        ((Fintype.card U - mC - i₀ : ℕ) : ℝ) * ε * (1 - Real.exp (-1)) :=
      mul_le_mul_of_nonneg_left one_sub_exp_neg_one_gt_five_eighths (by positivity)
    have hmul2 : (1 / 16 : ℝ) * (ε ^ 2 * (N : ℝ)) - (5 / 8 : ℝ) * ε ≤
        ((Fintype.card U - mC - i₀ : ℕ) : ℝ) * ε * (5 / 8) := by
      rw [show (1 / 16 : ℝ) * (ε ^ 2 * (N : ℝ)) - (5 / 8 : ℝ) * ε =
        ((1 / 10 : ℝ) * ε * (N : ℝ) - 1) * ε * (5 / 8) by ring]; gcongr
    have h1e : (5 / 8 : ℝ) * ε ≤ (1 / 100 : ℝ) * (ε ^ 2 * (N : ℝ)) := by
      have hεN : 1 ≤ ε * (N : ℝ) / 100 := by
        have := mul_le_mul_of_nonneg_right hε2_le_ε hN_pos.le; linarith
      nlinarith
    dsimp [sC]; nlinarith [sq_nonneg ε, hN_pos]
  have hP_eq : (univ.filter fun A : Finset U ↦ |(A.card : ℝ) - (Fintype.card U : ℝ) / 2| <
      (ε / 5) * (Fintype.card U : ℝ) ∧ K₀ ≤ (inducedIndepNum Gk_C A : ℝ)) = univ.filter P := by
    ext A; simp [P, hC_sub]
  have hpow : (2 : ℝ) ^ nC * (2 : ℝ) ^ (N - nC) = (2 : ℝ) ^ N := by
    rw [← pow_add, Nat.add_sub_of_le (card_le_univ C)]
  rw [← hP_eq]
  refine (mul_le_mul_of_nonneg_right hwin_C (by positivity)).trans_eq ?_
  rw [hC_sub]; linear_combination Real.exp (-(1 / 100 : ℝ) * ε ^ 2 * (N : ℝ)) * hpow

private lemma alphaStarStar_le_of_high_degree_container {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [G.LocallyFinite] {d : ℕ} (hreg : G.IsRegularOfDegree d)
    {τ ε : ℝ} (hε0 : 0 < ε) (hε_le : ε ≤ τ) (hε4 : ε ≤ (10 : ℝ)⁻¹ ^ 4)
    (hd : 50 / ε ^ 4 < (d : ℝ)) (hbar : barAlpha G = 1 / 8 + τ) :
    alphaStarStar G ≤ 1 / 8 + τ - ε ^ 2 / 40 := by
  classical
  set n : ℕ := Fintype.card V
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hε_le1 : ε ≤ 1 := hε4.trans (by norm_num)
  have hd1 : 1 ≤ d := by
    have : ε ^ 4 ≤ 1 := pow_le_one₀ (n := 4) hε0.le hε_le1
    exact_mod_cast (lt_of_le_of_lt ((one_le_div (pow_pos hε0 4)).mpr (by linarith)) hd).le
  obtain ⟨k₁, hk₁⟩ := exists_nat_exp_neg_mul_lt
    (mul_pos (show 0 < (1 / 125 : ℝ) * ε ^ 2 by positivity) hn_pos)
    (by positivity : 0 < ε ^ 2 / 840)
  set k : ℕ := max (max 1 k₁) (Nat.ceil (100 / (ε ^ 3 * (n : ℝ))))
  have hk_ge1 : 1 ≤ k := (le_max_left 1 k₁).trans (le_max_left _ _)
  have hk_ge_k1 : k₁ ≤ k := (le_max_right 1 k₁).trans (le_max_left _ _)
  have hk_big : 100 / (ε ^ 3 * (n : ℝ)) ≤ (k : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
  let V' := Σ _ : Fin k, V; let Gk := SimpleGraph.disjointUnion fun _ : Fin k ↦ G
  set N : ℕ := Fintype.card V'
  have hN_real : (N : ℝ) = (k : ℝ) * (n : ℝ) := by simp [N, V', n]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by rw [hN_real]; positivity
  have hε3N : 100 ≤ ε ^ 3 * (N : ℝ) := by
    have := (div_le_iff₀ (mul_pos (pow_pos hε0 3) hn_pos)).mp hk_big; rw [hN_real]; linarith
  have hGk_bar : barAlpha Gk = 1 / 8 + τ := hbar ▸ barAlpha_disjointUnion_const G hk_ge1
  have hGk_star : alphaStarStar Gk = alphaStarStar G := alphaStarStar_disjointUnion_const G hk_ge1
  have hGk_indep : (Gk.indepNum : ℝ) = (1 / 8 + τ) * (N : ℝ) := by
    rw [← hGk_bar, barAlpha_def, div_mul_cancel₀ _ hN_pos.ne']
  obtain ⟨𝒞, h𝒞_card, h𝒞_sz, h𝒞_cov⟩ := SimpleGraph.exists_regular_container_finset Gk hd1
    (isRegularOfDegree_disjointUnion G hreg) hε0 (by linarith)
  obtain ⟨h𝒞_exp, hC_sz_bound⟩ :=
    high_deg_container_size_and_exp hε0 hε4 hd hε3N h𝒞_card h𝒞_sz
  set K₀ : ℝ := (1 / 8 + τ - ε ^ 2 / 35) * (N : ℝ)
  let 𝒞_big := 𝒞.filter fun C ↦
    (N : ℝ) / 8 ≤ (C.card : ℝ) ∧ (1 / 4 + ε) * (C.card : ℝ) ≤ (inducedIndepNum Gk C : ℝ)
  let badSz (C : Finset V') : Finset (Finset V') := univ.filter fun W : Finset V' ↦
    (ε / 5) * (C.card : ℝ) ≤ |((W ∩ C).card : ℝ) - (C.card : ℝ) / 2|
  let badInd (C : Finset V') : Finset (Finset V') := univ.filter fun W : Finset V' ↦
    |((W ∩ C).card : ℝ) - (C.card : ℝ) / 2| < (ε / 5) * (C.card : ℝ) ∧
      K₀ ≤ (inducedIndepNum Gk (W ∩ C) : ℝ)
  have hbadSz_le : ∀ C ∈ 𝒞_big, ((badSz C).card : ℝ) ≤
      2 * (2 : ℝ) ^ N * Real.exp (-(1 / 100 : ℝ) * ε ^ 2 * (N : ℝ)) := fun C hC ↦
    (card_filter_inter_card_sub_half_ge C (by positivity : 0 ≤ ε / 5)).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr <| by
        linarith [mul_le_mul_of_nonneg_left (mem_filter.mp hC).2.1
          (by positivity : 0 ≤ 2 * (ε / 5) ^ 2)]) (by positivity))
  have hbadInd_le : ∀ C ∈ 𝒞_big, ((badInd C).card : ℝ) ≤
      (2 : ℝ) ^ N * Real.exp (-(1 / 100 : ℝ) * ε ^ 2 * (N : ℝ)) := fun C hC ↦
    high_deg_badInd_card_le Gk hε0 hε_le hε4 hε3N hGk_indep
      (mem_filter.mp hC).2.1 (hC_sz_bound C (mem_filter.mp hC).1)
  set bad : Finset (Finset V') := 𝒞_big.biUnion fun C ↦ badSz C ∪ badInd C
  have hbad_card : (bad.card : ℝ) ≤ (2 : ℝ) ^ N * ((1 / 35 - 1 / 40) * ε ^ 2) := by
    have hexp_lt : Real.exp (-(1 / 125 : ℝ) * ε ^ 2 * (N : ℝ)) < ε ^ 2 / 840 :=
      (Real.exp_le_exp.mpr (by rw [hN_real]; linarith)).trans_lt (hk₁ k hk_ge_k1)
    calc (bad.card : ℝ)
        ≤ ∑ C ∈ 𝒞_big, (((badSz C).card : ℝ) + ((badInd C).card : ℝ)) := by
            exact_mod_cast card_biUnion_le.trans (sum_le_sum fun C _ ↦ card_union_le _ _)
      _ ≤ (𝒞.card : ℝ) * (3 * (2 : ℝ) ^ N * Real.exp (-(1 / 100 : ℝ) * ε ^ 2 * (N : ℝ))) :=
            ((sum_le_sum fun C hC ↦ show ((badSz C).card : ℝ) + ((badInd C).card : ℝ) ≤
                3 * (2 : ℝ) ^ N * Real.exp (-(1 / 100 : ℝ) * ε ^ 2 * (N : ℝ)) by
              linarith [hbadSz_le C hC, hbadInd_le C hC]).trans_eq
              (by rw [sum_const, nsmul_eq_mul])).trans (mul_le_mul_of_nonneg_right
                (Nat.cast_le.mpr (card_le_card (filter_subset _ _))) (by positivity))
      _ ≤ 3 * (2 : ℝ) ^ N * Real.exp (-(1 / 125 : ℝ) * ε ^ 2 * (N : ℝ)) :=
            (mul_le_mul_of_nonneg_right h𝒞_exp (by positivity)).trans_eq (by
              rw [mul_assoc, mul_left_comm (Real.exp _), ← Real.exp_add]; congr 2; ring)
      _ ≤ (2 : ℝ) ^ N * ((1 / 35 - 1 / 40) * ε ^ 2) := by
            rw [mul_assoc 3 ((2 : ℝ) ^ N) _, mul_left_comm 3 ((2 : ℝ) ^ N)]
            exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hgood_W : ∀ W : Finset V', W ∉ bad → (inducedIndepNum Gk W : ℝ) ≤ K₀ := fun W hWn ↦ by
    obtain ⟨I, hI, hIW, hIcard⟩ := exists_isIndepSet_subset_card_eq_inducedIndepNum Gk W
    obtain ⟨C, hC, hIC⟩ := h𝒞_cov I hI
    have hWC : (inducedIndepNum Gk W : ℝ) ≤ (inducedIndepNum Gk (W ∩ C) : ℝ) := by
      rw [← hIcard]; exact_mod_cast card_le_inducedIndepNum hI (subset_inter hIW hIC)
    by_cases hC8 : (C.card : ℝ) < (N : ℝ) / 8
    · have hle : (inducedIndepNum Gk (W ∩ C) : ℝ) ≤ (C.card : ℝ) := by
        exact_mod_cast (inducedIndepNum_le_card Gk (W ∩ C)).trans (card_le_card inter_subset_right)
      have : ε ^ 2 ≤ ε := by rw [sq]; exact mul_le_of_le_one_right hε0.le hε_le1
      exact hWC.trans (hle.trans (hC8.le.trans (by dsimp [K₀]; nlinarith [hε_le, hN_pos.le])))
    · by_cases hCα : (inducedIndepNum Gk C : ℝ) < (1 / 4 + ε) * (C.card : ℝ)
      · have hle : (inducedIndepNum Gk (W ∩ C) : ℝ) ≤ (inducedIndepNum Gk C : ℝ) :=
          Nat.cast_le.mpr (inducedIndepNum_mono Gk inter_subset_right)
        have h1 : (1 / 4 + ε) * (C.card : ℝ) ≤ (1 / 4 + ε) * ((1 / 2 + ε) * (N : ℝ)) :=
          mul_le_mul_of_nonneg_left (hC_sz_bound C hC) (by positivity)
        have h2 : (1 / 4 + ε) * ((1 / 2 + ε) * (N : ℝ)) ≤ K₀ := by
          have : (1 / 4 + ε) * (1 / 2 + ε) ≤ 1 / 8 + ε - ε ^ 2 / 35 := by nlinarith [hε4]
          dsimp [K₀]; nlinarith [mul_le_mul_of_nonneg_right hε_le hN_pos.le,
            mul_le_mul_of_nonneg_right this hN_pos.le]
        exact hWC.trans (hle.trans (hCα.le.trans (h1.trans h2)))
      · have hC_big : C ∈ 𝒞_big := mem_filter.mpr ⟨hC, not_lt.mp hC8, not_lt.mp hCα⟩
        refine hWC.trans (lt_of_not_ge fun hge ↦ hWn (mem_biUnion.mpr ⟨C, hC_big, ?_⟩)).le
        by_cases hwin : |((W ∩ C).card : ℝ) - (C.card : ℝ) / 2| < (ε / 5) * (C.card : ℝ)
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hwin, hge⟩)
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, not_lt.mp hwin⟩)
  have hsum_all : ∑ W : Finset V', (inducedIndepNum Gk W : ℝ) / (N : ℝ) ≤
      (2 : ℝ) ^ N * (1 / 8 + τ - ε ^ 2 / 35) + (bad.card : ℝ) := by
    have hK_div : K₀ / (N : ℝ) = 1 / 8 + τ - ε ^ 2 / 35 := by dsimp [K₀]; field_simp [hN_pos.ne']
    have hstep_b : (1 / 8 + τ : ℝ) ≤ (1 / 8 + τ - ε ^ 2 / 35) + 1 := by
      have : ε ^ 2 ≤ 1 := pow_le_one₀ (n := 2) hε0.le hε_le1; linarith
    refine (sum_le_sum fun W _ ↦ show (inducedIndepNum Gk W : ℝ) / (N : ℝ) ≤
        (1 / 8 + τ - ε ^ 2 / 35) + (if W ∈ bad then (1 : ℝ) else 0) by
      split_ifs with hW
      · exact ((div_le_div_of_nonneg_right
          (Nat.cast_le.mpr (inducedIndepNum_le_indepNum Gk W)) hN_pos.le).trans_eq
          (by rw [hGk_indep, mul_div_cancel_right₀ _ hN_pos.ne'])).trans hstep_b
      · exact ((div_le_div_of_nonneg_right (hgood_W W hW) hN_pos.le).trans_eq hK_div).trans
          (by linarith)).trans_eq ?_
    simp_rw [sum_add_distrib, sum_ite_mem, univ_inter, sum_const, card_univ, Fintype.card_finset,
      nsmul_eq_mul, mul_one]
    rw [show ((2 ^ N : ℕ) : ℝ) = (2 : ℝ) ^ N by push_cast; rfl]
  rw [← hGk_star, alphaStarStar_def, div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ N)]
  have hfin : (2 : ℝ) ^ N * (1 / 8 + τ - ε ^ 2 / 35) + (2 : ℝ) ^ N * ((1 / 35 - 1 / 40) * ε ^ 2) =
      (1 / 8 + τ - ε ^ 2 / 40) * (2 : ℝ) ^ N := by ring
  exact hsum_all.trans (by linarith [hbad_card, hfin])

/-- **Theorem 2.11 (`main.tex:445–453`)**: for every `τ > 0` there exists `g > 0` such that every
nonempty finite `d`-regular graph `G` with `α(G) = (1 / 8 + τ) |V|` satisfies
`α**(G) ≤ 1 / 8 + τ - g`. -/
theorem theorem_p17 {τ : ℝ} (hτ : 0 < τ) :
    ∃ g : ℝ, 0 < g ∧
      ∀ {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) [G.LocallyFinite] {d : ℕ},
        G.IsRegularOfDegree d →
        (G.indepNum : ℝ) = (1 / 8 + τ) * (Fintype.card V : ℝ) →
        alphaStarStar G ≤ 1 / 8 + τ - g := by
  classical
  let ε : ℝ := min τ ((10 : ℝ)⁻¹ ^ 4)
  have hε0 : 0 < ε := lt_min hτ (by positivity)
  let D : ℕ := Nat.ceil (50 / ε ^ 4)
  let g : ℝ := min (1 / 128) (min (1 / (((D : ℝ) ^ 2 + 1) * (2 : ℝ) ^ (D + 1))) (ε ^ 2 / 40))
  refine ⟨g, lt_min (by norm_num) (lt_min (by positivity) (by positivity)),
    fun {V} _ _ G _ d hreg hα ↦ ?_⟩
  have hbar : barAlpha G = 1 / 8 + τ := by
    rw [barAlpha_def, hα, mul_div_cancel_right₀ _ (by positivity)]
  by_cases hτ4 : 1 / 4 ≤ τ
  · linarith [alphaStarStar_gap_ge_three_eighths G (by linarith : (3 / 8 : ℝ) ≤ barAlpha G),
      (min_le_left _ _ : g ≤ 1 / 128)]
  · by_cases hdD : d ≤ D
    · obtain ⟨S, hSdisj, hScard⟩ := exists_two_indep_disjoint_closedNeighbor_finset G hreg
      have h2ind := alphaStarStar_le_sub_of_two_indep G hreg hSdisj
      have hden_le : ((d : ℝ) ^ 2 + 1) * (2 : ℝ) ^ (d + 1) ≤
          ((D : ℝ) ^ 2 + 1) * (2 : ℝ) ^ (D + 1) := mul_le_mul (by gcongr)
        (by exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_succ hdD))
        (by positivity) (by positivity)
      have hratio : 1 / (((D : ℝ) ^ 2 + 1) * (2 : ℝ) ^ (D + 1)) ≤
          (S.card : ℝ) / ((Fintype.card V : ℝ) * (2 : ℝ) ^ (d + 1)) := by
        have hmul : (Fintype.card V : ℝ) * (2 : ℝ) ^ (d + 1) ≤
            (S.card : ℝ) * (((D : ℝ) ^ 2 + 1) * (2 : ℝ) ^ (D + 1)) := calc
          (Fintype.card V : ℝ) * (2 : ℝ) ^ (d + 1)
              ≤ (((d : ℝ) ^ 2 + 1) * (S.card : ℝ)) * (2 : ℝ) ^ (d + 1) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hScard) (by positivity)
          _ = (S.card : ℝ) * (((d : ℝ) ^ 2 + 1) * (2 : ℝ) ^ (d + 1)) := by ring
          _ ≤ (S.card : ℝ) * (((D : ℝ) ^ 2 + 1) * (2 : ℝ) ^ (D + 1)) :=
            mul_le_mul_of_nonneg_left hden_le (Nat.cast_nonneg _)
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      have hg2 : g ≤ 1 / (((D : ℝ) ^ 2 + 1) * (2 : ℝ) ^ (D + 1)) :=
        (min_le_right _ _).trans (min_le_left _ _)
      linarith [hg2]
    · have hd_gt : 50 / ε ^ 4 < (d : ℝ) :=
        lt_of_le_of_lt (Nat.le_ceil (50 / ε ^ 4)) (by exact_mod_cast not_le.mp hdD)
      have hg3 : g ≤ ε ^ 2 / 40 := (min_le_right _ _).trans (min_le_right _ _)
      linarith [alphaStarStar_le_of_high_degree_container G hreg hε0 (min_le_left _ _)
        (min_le_right _ _) hd_gt hbar]

end TheoremP17

/-! ### 5. Finite Upper-Bound Witnesses for `ε**(α)` (`main.tex:455–459`) -/

section UpperBoundWitness

/-- Exact value of `α**(K_k)` for `1 ≤ k`: `1 / k - 2⁻¹ ^ k / k`. -/
theorem alphaStarStar_top_fin {k : ℕ} (hk : 1 ≤ k) :
    alphaStarStar (⊤ : SimpleGraph (Fin k)) = 1 / (k : ℝ) - (2 : ℝ)⁻¹ ^ k / (k : ℝ) := by
  classical
  have hsum : ∑ W : Finset (Fin k),
      (inducedIndepNum (⊤ : SimpleGraph (Fin k)) W : ℝ) / (Fintype.card (Fin k) : ℝ) =
      ((2 ^ k : ℝ) - 1) / (k : ℝ) := by
    have hterm : ∀ W : Finset (Fin k),
        (inducedIndepNum (⊤ : SimpleGraph (Fin k)) W : ℝ) / (Fintype.card (Fin k) : ℝ) =
          if W = ∅ then 0 else 1 / (k : ℝ) := fun W ↦ by
      by_cases hW : W = ∅ <;>
        simp [inducedIndepNum_top, Fintype.card_fin, hW, nonempty_iff_ne_empty]
    simp_rw [hterm, sum_ite, sum_const_zero, zero_add, sum_const, nsmul_eq_mul]
    have hsub : (univ.filter fun W : Finset (Fin k) ↦ ¬W = ∅) =
        univ.erase (∅ : Finset (Fin k)) := by ext W; simp [mem_erase]
    rw [hsub, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_finset, Fintype.card_fin,
      Nat.cast_sub (Nat.one_le_pow k 2 (by norm_num)), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    ring
  rw [alphaStarStar_def, hsum, Fintype.card_fin, inv_pow]; field_simp

/-- Exact gap `barAlpha - alphaStarStar = 2⁻¹ ^ k / k` on `⊤ : SimpleGraph (Fin k)`. -/
theorem barAlpha_sub_alphaStarStar_top_fin {k : ℕ} (hk : 1 ≤ k) :
    barAlpha (⊤ : SimpleGraph (Fin k)) - alphaStarStar (⊤ : SimpleGraph (Fin k)) =
      (2 : ℝ)⁻¹ ^ k / (k : ℝ) := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  rw [barAlpha_top, Fintype.card_fin, alphaStarStar_top_fin hk]; ring

/-- Exponential upper bound `ε**(α) ≤ 2⁻¹ ^ k / k` for `α ≤ 1 / k` (`1 ≤ k`), witnessed by
complete graphs `K_k`. -/
theorem epsStarStar_le_inv_two_pow_mul {k : ℕ} (hk : 1 ≤ k) {α : ℝ} (hα : α ≤ 1 / (k : ℝ)) :
    epsStarStar α ≤ (2 : ℝ)⁻¹ ^ k / (k : ℝ) := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hbar : barAlpha (⊤ : SimpleGraph (Fin k)) = 1 / (k : ℝ) := by simp
  have hle := epsStarStar_le_barAlpha_sub_alphaStarStar (⊤ : SimpleGraph (Fin k)) (hbar ▸ hα)
  rwa [barAlpha_sub_alphaStarStar_top_fin hk] at hle

end UpperBoundWitness

end Papers.arxiv_2208_06858
