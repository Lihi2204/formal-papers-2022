module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lampros Gavalakis, Ioannis Kontoyiannis,
   "Information in probability: Another information-theoretic proof of a finite de Finetti
   theorem", arXiv:2204.05033, https://arxiv.org/abs/2204.05033. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_05033.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.GroupTheory.Perm.Fin
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Random-Permutation Block Types and $\chi^2$ / KL Approximation (`arXiv:2204.05033`)

Formalizes the random-permutation construction from Subsection 2.1 of
Gavalakis and Kontoyiannis (`arXiv:2204.05033`): splitting a random permutation of an
$(l k)$-tuple $x_0$ of type $Q$ into $l$ blocks of length $k$ yields an $l$-type
`permBlockType l k x₀ σ` in $E_k(Q)$, whose first and second moments are bounded via exact
sampling-without-replacement formulas under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2204_05033.permBlocks`, `Papers.arxiv_2204_05033.permBlockType`:
  block partition of a permuted string and its empirical $l$-type on $A^k$.
* `Papers.arxiv_2204_05033.permBlockType_mem_avgMarginalSet`:
  membership of `permBlockType l k x₀ σ` in `avgMarginalSet k (empiricalMeasureOfFintype x₀)`.
* `Papers.arxiv_2204_05033.exists_avgMarginalSet_type_max_abs_sub_le`:
  Lemma 1, Part 1 (`L^∞` approximation to $Q^k$ within `permRadius l k`).
* `Papers.arxiv_2204_05033.exists_avgMarginalSet_type_klDiv_le_delta`:
  Regime B relative-entropy existence theorem via expected $\chi^2$ divergence and analytic
  logarithmic bounds.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory TauCeti.Probability Real Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2204_05033

section PermBlockType

variable {A : Type*}

/-- Partition of a permuted `(l * k)`-tuple `x₀ ∘ σ` into `l` contiguous blocks of length `k`. -/
def permBlocks (l k : ℕ) (x₀ : Fin (l * k) → A) (σ : Equiv.Perm (Fin (l * k))) :
    Fin l → Fin k → A := fun i j ↦ x₀ (σ (finProdFinEquiv (i, j)))

/-- Definitional unfolding of `permBlocks`. -/
lemma permBlocks_def (l k : ℕ) (x₀ : Fin (l * k) → A) (σ : Equiv.Perm (Fin (l * k))) :
    permBlocks l k x₀ σ = fun i j ↦ x₀ (σ (finProdFinEquiv (i, j))) := by rfl

/-- Pointwise evaluation of `permBlocks`. -/
@[simp, grind =]
lemma permBlocks_apply (l k : ℕ) (x₀ : Fin (l * k) → A) (σ : Equiv.Perm (Fin (l * k)))
    (i : Fin l) (j : Fin k) :
    permBlocks l k x₀ σ i j = x₀ (σ (finProdFinEquiv (i, j))) := by rfl

/-- Empirical `l`-type on `Fin k → A` induced by the `l` blocks of `permBlocks l k x₀ σ`. -/
def permBlockType [MeasurableSpace A] (l k : ℕ) [NeZero l] (x₀ : Fin (l * k) → A)
    (σ : Equiv.Perm (Fin (l * k))) : ProbabilityMeasure (Fin k → A) :=
  empiricalMeasureOfFintype (permBlocks l k x₀ σ)

/-- Definitional unfolding of `permBlockType`. -/
lemma permBlockType_def [MeasurableSpace A] (l k : ℕ) [NeZero l] (x₀ : Fin (l * k) → A)
    (σ : Equiv.Perm (Fin (l * k))) :
    permBlockType l k x₀ σ = empiricalMeasureOfFintype (permBlocks l k x₀ σ) := by rfl

private lemma empiricalMeasureOfFintype_real_singleton {α κ : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [Fintype κ] [Nonempty κ] (y : κ → α) (a : α) :
    (empiricalMeasureOfFintype y : Measure α).real {a} =
      ((Fintype.card κ : ℕ) : ℝ)⁻¹ * (Nat.card {i : κ // y i = a} : ℝ) := by
  classical
  rw [measureReal_def, empiricalMeasureOfFintype_apply (measurableSet_singleton a),
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  congr 1; simp_rw [show ∀ i : κ, ({a} : Set α).indicator (1 : α → ℝ≥0∞) (y i) =
      if y i = a then 1 else 0 from fun i ↦ by by_cases h : y i = a <;> simp [h],
    Finset.sum_boole, ENNReal.toReal_natCast, Nat.card_eq_fintype_card, Fintype.card_subtype]

private lemma pi_empirical_real_singleton [MeasurableSpace A] {N k : ℕ} [NeZero N]
    (x₀ : Fin N → A) (a : Fin k → A) :
    (Measure.pi fun _ : Fin k ↦ (empiricalMeasureOfFintype x₀ : Measure A)).real {a} =
      ∏ s : Fin k, (empiricalMeasureOfFintype x₀ : Measure A).real {a s} := by
  rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]; rfl

private lemma sum_measureReal_singleton_eq_one {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsProbabilityMeasure μ] :
    ∑ a : α, μ.real {a} = 1 := by
  have h1 : ∑ a : α, μ {a} = 1 := by rw [sum_measure_singleton, Finset.coe_univ, measure_univ]
  rw [← ENNReal.toReal_one, ← h1, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]; rfl

/-- Real-valued singleton probability of `permBlockType l k x₀ σ` at block `a : Fin k → A`. -/
lemma permBlockType_real_singleton [MeasurableSpace A] [MeasurableSingletonClass A]
    (l k : ℕ) [NeZero l] (x₀ : Fin (l * k) → A) (σ : Equiv.Perm (Fin (l * k)))
    (a : Fin k → A) :
    (permBlockType l k x₀ σ : Measure (Fin k → A)).real {a} =
      (l : ℝ)⁻¹ * (Nat.card {i : Fin l // permBlocks l k x₀ σ i = a} : ℝ) := by
  rw [permBlockType_def, empiricalMeasureOfFintype_real_singleton, Fintype.card_fin]

/-- Every random-permutation block type `permBlockType l k x₀ σ` belongs to `avgMarginalSet k`
of the empirical type of `x₀`. -/
theorem permBlockType_mem_avgMarginalSet [MeasurableSpace A] [MeasurableSingletonClass A]
    (l k : ℕ) [NeZero l] [NeZero k] (x₀ : Fin (l * k) → A) (σ : Equiv.Perm (Fin (l * k))) :
    permBlockType l k x₀ σ ∈ avgMarginalSet k (empiricalMeasureOfFintype x₀) := by
  classical
  rw [mem_avgMarginalSet_iff]; intro a
  have hmarg (j : Fin k) : ((permBlockType l k x₀ σ : Measure (Fin k → A)).map (· j)).real {a} =
      (l : ℝ)⁻¹ * ∑ i : Fin l, if x₀ (σ (finProdFinEquiv (i, j))) = a then (1 : ℝ) else 0 := by
    have hmap : ((permBlockType l k x₀ σ : Measure (Fin k → A)).map (· j)) =
        (empiricalMeasureOfFintype (fun i : Fin l ↦ permBlocks l k x₀ σ i j) : Measure A) := by
      rw [permBlockType_def, ← ProbabilityMeasure.toMeasure_map,
        map_empiricalMeasureOfFintype (measurable_pi_apply j)]; rfl
    rw [hmap, empiricalMeasureOfFintype_real_singleton, Fintype.card_fin,
      Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.sum_boole]; simp [permBlocks_apply]
  simp_rw [hmarg, ← Finset.mul_sum]
  rw [← mul_assoc, ← mul_inv, mul_comm (k : ℝ) (l : ℝ), Finset.sum_comm,
    ← Fintype.sum_prod_type' (fun i j ↦
      if x₀ (σ (finProdFinEquiv (i, j))) = a then (1 : ℝ) else 0),
    Equiv.sum_comp finProdFinEquiv (fun u ↦ if x₀ (σ u) = a then (1 : ℝ) else 0),
    Equiv.sum_comp σ (fun u ↦ if x₀ u = a then (1 : ℝ) else 0),
    empiricalMeasureOfFintype_real_singleton, Fintype.card_fin, Nat.cast_mul,
    Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.sum_boole]

end PermBlockType

section SamplingMoments

variable {A : Type*}

private def blockEmb (l k : ℕ) (i : Fin l) : Fin k ↪ Fin (l * k) :=
  ⟨fun s ↦ finProdFinEquiv (i, s), fun _ _ h ↦ (Prod.ext_iff.mp (finProdFinEquiv.injective h)).2⟩

/-- Fiber cardinality identity relating permutations of `Fin N` matching `b` on an injective
index tuple `j : Fin r ↪ Fin N` to embeddings `Fin r ↪ Fin N` matching `b`. -/
lemma card_perm_comp_emb_eq {N r : ℕ} (x₀ : Fin N → A) (j : Fin r ↪ Fin N) (b : Fin r → A) :
    Nat.card {σ : Equiv.Perm (Fin N) // ∀ s, x₀ (σ (j s)) = b s} =
      Nat.factorial (N - r) * Nat.card {e : Fin r ↪ Fin N // ∀ s, x₀ (e s) = b s} := by
  classical
  let Sj : Set (Fin N) := Set.range j
  let p : Fin N → Prop := (· ∉ Sj)
  have hcardC (f : Fin r ↪ Fin N) : Fintype.card ((Set.range f)ᶜ : Set (Fin N)) = N - r := by
    change Fintype.card {u : Fin N // ¬ u ∈ Set.range f} = N - r
    rw [Fintype.card_subtype_compl, Fintype.card_fin,
      (Fintype.card_congr (Equiv.ofInjective f f.injective).symm).trans (Fintype.card_fin r)]
  let basePerm : (Fin r ↪ Fin N) → Equiv.Perm (Fin N) := fun e ↦
    (Equiv.Set.sumCompl Sj).symm.trans ((Equiv.sumCongr
      ((Equiv.ofInjective j j.injective).symm.trans (Equiv.ofInjective e e.injective))
      (Fintype.equivOfCardEq (by rw [hcardC j, hcardC e]))).trans
      (Equiv.Set.sumCompl (Set.range e)))
  have hbase (e : Fin r ↪ Fin N) (s : Fin r) : basePerm e (j s) = e s := by
    have hs : j s ∈ Sj := ⟨s, rfl⟩
    simp [basePerm, Equiv.Set.sumCompl_symm_apply_of_mem hs]
  have hfix (σ : Equiv.Perm (Fin N)) (s : Fin r) :
      ((basePerm (j.trans σ.toEmbedding))⁻¹ * σ) (j s) = j s := by
    change (basePerm (j.trans σ.toEmbedding)).symm (σ (j s)) = j s
    rw [Equiv.symm_apply_eq]; exact (hbase (j.trans σ.toEmbedding) s).symm
  have hiff (τ : Equiv.Perm (Fin N)) (hτ : ∀ s, τ (j s) = j s) (u : Fin N) : p (τ u) ↔ p u :=
    not_congr ⟨fun ⟨s, hs⟩ ↦ ⟨s, τ.injective (by rw [hτ s, hs])⟩,
      fun ⟨s, hs⟩ ↦ ⟨s, by rw [← hs, hτ s]⟩⟩
  let Φ : {σ : Equiv.Perm (Fin N) // ∀ s, x₀ (σ (j s)) = b s} ≃
      {e : Fin r ↪ Fin N // ∀ s, x₀ (e s) = b s} × Equiv.Perm (Subtype p) :=
    { toFun := fun σ ↦ let τ := (basePerm (j.trans σ.1.toEmbedding))⁻¹ * σ.1
        (⟨j.trans σ.1.toEmbedding, σ.2⟩, τ.subtypePerm (hiff τ (hfix σ.1)))
      invFun := fun ⟨e, q⟩ ↦ ⟨basePerm e.1 * Equiv.Perm.ofSubtype q, fun s ↦ by
        rw [Equiv.Perm.mul_apply, Equiv.Perm.ofSubtype_apply_of_not_mem q (fun h ↦ h ⟨s, rfl⟩),
          hbase]; exact e.2 s⟩
      left_inv := fun σ ↦ Subtype.ext <| by
        dsimp only; rw [Equiv.Perm.ofSubtype_subtypePerm _ fun u hne ⟨s, hs⟩ ↦
          hne (by rw [← hs, hfix σ.1 s])]
        exact mul_inv_cancel_left _ σ.1
      right_inv := fun ⟨e, q⟩ ↦ by
        let σ' := basePerm e.1 * Equiv.Perm.ofSubtype q
        have he : j.trans σ'.toEmbedding = e.1 := by
          ext s; simp [σ', Equiv.Perm.ofSubtype_apply_of_not_mem q (fun h ↦ h ⟨s, rfl⟩), hbase]
        refine Prod.ext (Subtype.ext he) (Equiv.Perm.ofSubtype_injective ?_)
        dsimp only; rw [Equiv.Perm.ofSubtype_subtypePerm _ fun u hne ⟨s, hs⟩ ↦
          hne (by rw [← hs, hfix σ' s])]
        exact (show (basePerm (j.trans σ'.toEmbedding))⁻¹ * σ' = _ from by
          rw [he, inv_mul_cancel_left]) }
  rw [Nat.card_congr Φ, Nat.card_prod, mul_comm, Nat.card_eq_fintype_card, Fintype.card_perm,
    show Fintype.card (Subtype p) = N - r from hcardC j]

/-- Exact falling-count product formula for embeddings `Fin r ↪ Fin N` whose composition with
`x₀` matches `b : Fin r → A`. -/
lemma card_emb_comp_eq_prod {N r : ℕ} (x₀ : Fin N → A) (b : Fin r → A) :
    Nat.card {e : Fin r ↪ Fin N // ∀ s, x₀ (e s) = b s} =
      ∏ s : Fin r,
        (Nat.card {u : Fin N // x₀ u = b s} - Nat.card {t : Fin r // t < s ∧ b t = b s}) := by
  classical
  induction r with
  | zero =>
      simp only [Finset.univ_eq_empty, Finset.prod_empty]
      have : Unique {e : Fin 0 ↪ Fin N // ∀ s, x₀ (e s) = b s} :=
        ⟨⟨Function.Embedding.ofIsEmpty, fun s ↦ Fin.elim0 s⟩,
          fun _ ↦ Subtype.ext (Function.Embedding.ext fun s ↦ Fin.elim0 s)⟩
      exact Nat.card_unique
  | succ r ih =>
      let b' : Fin r → A := fun s ↦ b s.castSucc
      let Ψ : {e : Fin (r + 1) ↪ Fin N // ∀ s, x₀ (e s) = b s} ≃
          Σ e' : {e' : Fin r ↪ Fin N // ∀ s, x₀ (e' s) = b' s},
            {u : Fin N // x₀ u = b (Fin.last r) ∧ u ∉ Set.range e'.1} :=
        { toFun := fun e ↦ ⟨⟨Fin.castSuccEmb.trans e.1, fun s ↦ e.2 s.castSucc⟩,
            ⟨e.1 (Fin.last r), e.2 (Fin.last r),
              fun ⟨s, hs⟩ ↦ (Fin.castSucc_lt_last s).ne (e.1.injective hs)⟩⟩
          invFun := fun ⟨e', u⟩ ↦
            ⟨⟨Fin.lastCases u.1 e'.1, fun i₁ i₂ h ↦ by
              induction i₁ using Fin.lastCases <;> induction i₂ using Fin.lastCases <;>
                simp only [Fin.lastCases_last, Fin.lastCases_castSucc] at h
              · rfl
              · exact absurd ⟨_, h.symm⟩ u.2.2
              · exact absurd ⟨_, h⟩ u.2.2
              · exact congrArg Fin.castSucc (e'.1.injective h)⟩, fun s ↦ by
              induction s using Fin.lastCases with
              | last =>
                  change x₀ (Fin.lastCases u.1 e'.1 _) = _; rw [Fin.lastCases_last]; exact u.2.1
              | cast j =>
                  change x₀ (Fin.lastCases u.1 e'.1 _) = _
                  rw [Fin.lastCases_castSucc]; exact e'.2 j⟩
          left_inv := fun e ↦ Subtype.ext (Function.Embedding.ext fun s ↦ by
            induction s using Fin.lastCases <;> simp)
          right_inv := fun ⟨e', u⟩ ↦ by
            ext1
            · refine Subtype.ext (Function.Embedding.ext fun s ↦ ?_)
              change Fin.lastCases u.1 e'.1 s.castSucc = e'.1 s; exact Fin.lastCases_castSucc s
            · change Fin.lastCases u.1 e'.1 (Fin.last r) = u.1; exact Fin.lastCases_last }
      have hfib (e' : {e' : Fin r ↪ Fin N // ∀ s, x₀ (e' s) = b' s}) :
          Nat.card {u : Fin N // x₀ u = b (Fin.last r) ∧ u ∉ Set.range e'.1} =
            Nat.card {u : Fin N // x₀ u = b (Fin.last r)} -
              Nat.card {t : Fin (r + 1) // t < Fin.last r ∧ b t = b (Fin.last r)} := by
        let eqvSum : {u : Fin N // x₀ u = b (Fin.last r)} ≃
            {u : Fin N // x₀ u = b (Fin.last r) ∧ u ∈ Set.range e'.1} ⊕
              {u : Fin N // x₀ u = b (Fin.last r) ∧ u ∉ Set.range e'.1} :=
          { toFun := fun u ↦ if h : u.1 ∈ Set.range e'.1
              then Sum.inl ⟨u.1, u.2, h⟩ else Sum.inr ⟨u.1, u.2, h⟩
            invFun := fun | Sum.inl u => ⟨u.1, u.2.1⟩ | Sum.inr u => ⟨u.1, u.2.1⟩
            left_inv := fun u ↦ by dsimp only; split_ifs <;> rfl
            right_inv := fun | Sum.inl u => by simp [u.2.2] | Sum.inr u => by simp [u.2.2] }
        let eqvIn : {t : Fin (r + 1) // t < Fin.last r ∧ b t = b (Fin.last r)} ≃
            {u : Fin N // x₀ u = b (Fin.last r) ∧ u ∈ Set.range e'.1} :=
          { toFun := fun ⟨t, ht, hbt⟩ ↦ ⟨e'.1 (t.castPred ht.ne), by
              rw [e'.2]; simpa [b'] using hbt, ⟨t.castPred ht.ne, rfl⟩⟩
            invFun := fun u ↦ ⟨(Classical.choose u.2.2).castSucc, Fin.castSucc_lt_last _, by
              change b' (Classical.choose u.2.2) = b (Fin.last r)
              rw [← e'.2, Classical.choose_spec u.2.2]; exact u.2.1⟩
            left_inv := fun ⟨t, ht, _⟩ ↦ Subtype.ext <| by
              have h := e'.1.injective (Classical.choose_spec
                (⟨t.castPred ht.ne, rfl⟩ : _ ∈ Set.range e'.1))
              dsimp only; rw [h, Fin.castSucc_castPred]
            right_inv := fun u ↦ Subtype.ext (Classical.choose_spec u.2.2) }
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
          Fintype.card_congr eqvIn]
        exact Nat.eq_sub_of_add_eq'
          (Fintype.card_sum.symm.trans (Fintype.card_congr eqvSum).symm)
      rw [Nat.card_congr Ψ, Nat.card_eq_fintype_card, Fintype.card_sigma]
      simp_rw [← Nat.card_eq_fintype_card, hfib]
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
        ih b', Fin.prod_univ_castSucc]
      refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun s _ ↦ congrArg _ (Nat.card_congr
        { toFun := fun ⟨t, ht, hbt⟩ ↦ ⟨t.castSucc, Fin.castSucc_lt_castSucc_iff.mpr ht, hbt⟩
          invFun := fun ⟨t, ht, hbt⟩ ↦
            have hne : t ≠ Fin.last r := (ht.trans (Fin.castSucc_lt_last s)).ne
            ⟨t.castPred hne, (Fin.castPred_lt_iff hne).mpr ht, by
              change b (t.castPred hne).castSucc = b s.castSucc; rwa [Fin.castSucc_castPred]⟩
          left_inv := fun ⟨t, _, _⟩ ↦
            Subtype.ext (Fin.castPred_castSucc (Fin.castSucc_lt_last t).ne)
          right_inv := fun ⟨t, _, _⟩ ↦ Subtype.ext (Fin.castSucc_castPred t _) })) rfl

private lemma prob_perm_comp_emb_eq_prod {N r : ℕ} (hr : r ≤ N) (x₀ : Fin N → A)
    (j : Fin r ↪ Fin N) (b : Fin r → A) :
    (Nat.card {σ : Equiv.Perm (Fin N) // ∀ s, x₀ (σ (j s)) = b s} : ℝ) /
        (Nat.factorial N : ℝ) =
      (∏ s : Fin r, ((Nat.card {u : Fin N // x₀ u = b s} -
        Nat.card {t : Fin r // t < s ∧ b t = b s} : ℕ) : ℝ)) / (N.descFactorial r : ℝ) := by
  have hfac : (Nat.factorial N : ℝ) = (Nat.factorial (N - r) : ℝ) * (N.descFactorial r : ℝ) := by
    exact_mod_cast (Nat.factorial_mul_descFactorial hr).symm
  rw [card_perm_comp_emb_eq, Nat.cast_mul, hfac,
    mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (N - r))),
    card_emb_comp_eq_prod, Nat.cast_prod]

/-- Sampling-without-replacement upper bound for `P_σ(∀ s, x₀ (σ (j s)) = b s)`. -/
lemma prob_perm_comp_emb_le [MeasurableSpace A] [MeasurableSingletonClass A]
    {N r : ℕ} [NeZero N] (hr : r ≤ N) (x₀ : Fin N → A) (j : Fin r ↪ Fin N) (b : Fin r → A) :
    (Nat.card {σ : Equiv.Perm (Fin N) // ∀ s, x₀ (σ (j s)) = b s} : ℝ) /
        (Nat.factorial N : ℝ) ≤
      (∏ s : Fin r, (empiricalMeasureOfFintype x₀ : Measure A).real {b s}) *
        ((N : ℝ) ^ r / (N.descFactorial r : ℝ)) := by
  have hnum : (∏ s : Fin r, ((Nat.card {u : Fin N // x₀ u = b s} -
        Nat.card {t : Fin r // t < s ∧ b t = b s} : ℕ) : ℝ)) ≤
      ∏ s : Fin r, (Nat.card {u : Fin N // x₀ u = b s} : ℝ) :=
    Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun s _ ↦ by exact_mod_cast Nat.sub_le _ _
  rw [prob_perm_comp_emb_eq_prod hr]
  refine (div_le_div_of_nonneg_right hnum (Nat.cast_nonneg _)).trans_eq ?_
  simp_rw [empiricalMeasureOfFintype_real_singleton, Fintype.card_fin, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow]
  field_simp [(Nat.cast_pos.mpr (NeZero.pos N) : (0 : ℝ) < N).ne']

/-- Sampling-without-replacement lower bound for `P_σ(∀ s, x₀ (σ (j s)) = b s)`. -/
lemma prob_perm_comp_emb_ge [MeasurableSpace A] [MeasurableSingletonClass A]
    {N r : ℕ} [NeZero N] (hr : r ≤ N) (x₀ : Fin N → A) (j : Fin r ↪ Fin N) (b : Fin r → A) :
    (∏ s : Fin r, max 0 ((empiricalMeasureOfFintype x₀ : Measure A).real {b s} - (s : ℝ) / N)) ≤
      (Nat.card {σ : Equiv.Perm (Fin N) // ∀ s, x₀ (σ (j s)) = b s} : ℝ) /
        (Nat.factorial N : ℝ) := by
  classical
  by_cases hneg :
      ∃ s : Fin r, (empiricalMeasureOfFintype x₀ : Measure A).real {b s} - (s : ℝ) / N ≤ 0
  · obtain ⟨s₀, hs₀⟩ := hneg
    rw [show (∏ s : Fin r, max 0 ((empiricalMeasureOfFintype x₀ : Measure A).real {b s} -
      (s : ℝ) / N)) = 0 from Finset.prod_eq_zero (Finset.mem_univ s₀) (max_eq_left hs₀)]
    positivity
  · push Not at hneg
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
    have hle_count (s : Fin r) : Nat.card {t : Fin r // t < s ∧ b t = b s} ≤ s := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      exact (Finset.card_le_card fun t ht ↦
        Finset.mem_Iio.mpr (Finset.mem_filter.mp ht).2.1).trans_eq (Fin.card_Iio s)
    have hle_s (s : Fin r) : (s : ℕ) ≤ Nat.card {u : Fin N // x₀ u = b s} := by
      have hs := hneg s
      rw [empiricalMeasureOfFintype_real_singleton, Fintype.card_fin, div_eq_mul_inv,
        mul_comm (s : ℝ), ← mul_sub, mul_pos_iff_of_pos_left (inv_pos.mpr hNpos), sub_pos] at hs
      exact_mod_cast hs.le
    have hnum : (∏ s : Fin r, ((Nat.card {u : Fin N // x₀ u = b s} : ℝ) - (s : ℝ))) ≤
        ∏ s : Fin r, ((Nat.card {u : Fin N // x₀ u = b s} -
          Nat.card {t : Fin r // t < s ∧ b t = b s} : ℕ) : ℝ) :=
      Finset.prod_le_prod₀ (fun s _ ↦ sub_nonneg (α := ℝ).mpr (by exact_mod_cast hle_s s))
        fun s _ ↦ by
          rw [Nat.cast_sub ((hle_count s).trans (hle_s s))]
          linarith [show (Nat.card {t : Fin r // t < s ∧ b t = b s} : ℝ) ≤ s by
            exact_mod_cast hle_count s]
    have hdesc_pos : (0 : ℝ) < N.descFactorial r :=
      Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hr)
    have hterm (s : Fin r) :
        max 0 ((empiricalMeasureOfFintype x₀ : Measure A).real {b s} - (s : ℝ) / N) =
          ((Nat.card {u : Fin N // x₀ u = b s} : ℝ) - (s : ℝ)) * (N : ℝ)⁻¹ := by
      rw [max_eq_right (hneg s).le, empiricalMeasureOfFintype_real_singleton, Fintype.card_fin]
      ring
    simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, inv_pow, ← div_eq_mul_inv, prob_perm_comp_emb_eq_prod hr]
    exact (div_le_div_of_nonneg_left (Finset.prod_nonneg fun s _ ↦ sub_nonneg.mpr
      (by exact_mod_cast hle_s s)) hdesc_pos
        (by exact_mod_cast Nat.descFactorial_le_pow N r)).trans
      (div_le_div_of_nonneg_right hnum hdesc_pos.le)

/-- Upper bound `(N : ℝ) ^ r / N.descFactorial r ≤ exp (∑ i < r, i / (N - i))` for `r ≤ N`. -/
lemma pow_div_descFactorial_le_exp {N r : ℕ} (hr : r ≤ N) :
    (N : ℝ) ^ r / (N.descFactorial r : ℝ) ≤
      Real.exp (∑ i ∈ Finset.range r, (i : ℝ) / ((N : ℝ) - i)) := by
  rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod,
    show (N : ℝ) ^ r = ∏ _i ∈ Finset.range r, (N : ℝ) by simp, ← Finset.prod_div_distrib,
    Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i hi ↦ ?_
  have hi_lt : i < N := (Finset.mem_range.mp hi).trans_le hr
  rw [Nat.cast_sub hi_lt.le, show (N : ℝ) / ((N : ℝ) - i) = (i : ℝ) / ((N : ℝ) - i) + 1 by
    field_simp [(sub_pos.mpr (by exact_mod_cast hi_lt : (i : ℝ) < N)).ne']; ring]
  exact Real.add_one_le_exp _

private lemma exp_le_one_add_two_mul {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 2) :
    Real.exp u ≤ 1 + 2 * u := (Real.exp_bound_div_one_sub_of_interval hu0 (by linarith)).trans
  ((div_le_iff₀ (by linarith)).mpr (by nlinarith))

private lemma nine_mul_lt_of_permRadius_lt_one {l k : ℕ} (hl : 0 < l) (hk : 1 ≤ k)
    (hperm : permRadius l k < 1) : 9 * k < l := by
  by_contra hle; push Not at hle
  have hl0 : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  have hsqrt : (1 / 3 : ℝ) ≤ Real.sqrt ((k : ℝ) / l) := Real.le_sqrt_of_sq_le
    (by rw [le_div_iff₀ hl0]; nlinarith [show (l : ℝ) ≤ 9 * k by exact_mod_cast hle])
  have hsq : (1 : ℝ) < (permRadius l k) ^ 2 := by
    rw [permRadius_def, Real.sq_sqrt (by positivity), mul_div_assoc]
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ (k : ℝ) / l), show (0 : ℝ) < 2 / l by positivity]
  nlinarith [show 0 ≤ permRadius l k by rw [permRadius_def]; exact Real.sqrt_nonneg _]

private lemma sum_range_mul_div_sub_le {l k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (hm_lt_l : m < l) :
    ∑ i ∈ Finset.range (m * k), (i : ℝ) / ((l * k : ℕ) - i) ≤
      (m : ℝ) * ((m : ℝ) * k - 1) / (2 * ((l : ℝ) - m)) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hden_pos : (0 : ℝ) < ((l - m : ℕ) : ℝ) * k :=
    mul_pos (Nat.cast_pos.mpr (by omega)) hk_pos
  have hterm : ∀ i ∈ Finset.range (m * k),
      (i : ℝ) / ((l * k : ℕ) - i) ≤ (i : ℝ) / (((l - m : ℕ) : ℝ) * k) := fun i hi ↦
    div_le_div_of_nonneg_left (Nat.cast_nonneg i) hden_pos (by
      have hnat : (l - m) * k + i ≤ l * k := by
        rw [Nat.sub_mul]; have := Nat.mul_le_mul_right k hm_lt_l.le
        have := Finset.mem_range.mp hi; omega
      linarith [show (((l - m : ℕ) : ℝ) * k) + i ≤ ((l * k : ℕ) : ℝ) by exact_mod_cast hnat])
  have hreal : ((∑ i ∈ Finset.range (m * k), i : ℕ) : ℝ) * 2 =
      (((m * k) * (m * k - 1) : ℕ) : ℝ) := by exact_mod_cast Finset.sum_range_id_mul_two (m * k)
  push_cast [Nat.cast_sub (Nat.mul_pos hm hk)] at hreal
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_div, show (∑ i ∈ Finset.range (m * k), (i : ℝ)) =
      ((m : ℝ) * k) * ((m : ℝ) * k - 1) / 2 by linarith, Nat.cast_sub hm_lt_l.le, div_div]
  have hne : (l : ℝ) - m ≠ 0 := by linarith [show (m : ℝ) < l by exact_mod_cast hm_lt_l]
  exact le_of_eq (by field_simp [hk_pos.ne', hne])

private lemma sum_range_div_sub_le_half {l k : ℕ} (hl : 0 < l) (hk : 1 ≤ k) (hkl : k ≤ l) :
    ∑ i ∈ Finset.range k, (i : ℝ) / ((l * k : ℕ) - i) ≤ (k : ℝ) / (2 * l) := by
  rcases eq_or_lt_of_le hk with rfl | hk2; · simp
  have h := sum_range_mul_div_sub_le (l := l) (k := k) (m := 1) hk le_rfl (by omega)
  simp only [one_mul, Nat.cast_one] at h
  have hl0 : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  have hl1 : (0 : ℝ) < (l : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (by omega : 1 < l))
  exact h.trans ((div_le_div_iff₀ (by positivity) (by positivity)).mpr
    (by nlinarith [show (k : ℝ) ≤ l by exact_mod_cast hkl]))

private lemma sum_range_two_mul_div_sub_le {l k : ℕ} (hk : 1 ≤ k) (h4kl : 4 * k ≤ l) :
    ∑ i ∈ Finset.range (k + k), (i : ℝ) / ((l * k : ℕ) - i) ≤ 2 * (k : ℝ) / l := by
  have h := sum_range_mul_div_sub_le (l := l) (k := k) (m := 2) hk (by omega) (by omega)
  rw [two_mul] at h; refine h.trans ?_; push_cast
  have hl0 : (0 : ℝ) < l := Nat.cast_pos.mpr (by omega)
  have hl2 : (0 : ℝ) < (l : ℝ) - 2 := sub_pos.mpr (by exact_mod_cast (by omega : 2 < l))
  rw [div_le_div_iff₀ (by positivity) hl0]
  nlinarith [show 4 * (k : ℝ) ≤ l by exact_mod_cast h4kl]

/-- The expected `permBlockType` mass at `a : Fin k → A` equals the random-permutation
probability that the first block equals `a`. -/
lemma avg_permBlockType_real_singleton [MeasurableSpace A] [MeasurableSingletonClass A]
    (l k : ℕ) [NeZero l] (x₀ : Fin (l * k) → A) (a : Fin k → A) :
    (Fintype.card (Equiv.Perm (Fin (l * k))) : ℝ)⁻¹ *
        ∑ σ : Equiv.Perm (Fin (l * k)), (permBlockType l k x₀ σ : Measure (Fin k → A)).real {a} =
      (Nat.card {σ : Equiv.Perm (Fin (l * k)) //
          ∀ j : Fin k, x₀ (σ (finProdFinEquiv (0, j))) = a j} : ℝ) /
        (Nat.factorial (l * k) : ℝ) := by
  classical
  have hl_ne : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.pos l).ne'
  have hstep1 (σ : Equiv.Perm (Fin (l * k))) :
      (permBlockType l k x₀ σ : Measure (Fin k → A)).real {a} = (l : ℝ)⁻¹ * ∑ i : Fin l,
        if ∀ s : Fin k, x₀ (σ (blockEmb l k i s)) = a s then (1 : ℝ) else 0 := by
    rw [permBlockType_real_singleton, Nat.card_eq_fintype_card, Fintype.card_subtype,
      Finset.sum_boole, show (Finset.univ.filter fun i : Fin l ↦ permBlocks l k x₀ σ i = a) =
        Finset.univ.filter fun i : Fin l ↦ ∀ s : Fin k, x₀ (σ (blockEmb l k i s)) = a s by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, funext_iff]; rfl]
  have hconst (i : Fin l) : (∑ σ : Equiv.Perm (Fin (l * k)),
        if ∀ s : Fin k, x₀ (σ (blockEmb l k i s)) = a s then (1 : ℝ) else 0) =
      (Nat.card {σ : Equiv.Perm (Fin (l * k)) //
        ∀ s : Fin k, x₀ (σ (blockEmb l k 0 s)) = a s} : ℝ) := by
    rw [Finset.sum_boole, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
      card_perm_comp_emb_eq, card_perm_comp_emb_eq]
  simp_rw [hstep1, ← Finset.mul_sum]; rw [Finset.sum_comm]
  simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Fintype.card_perm, Fintype.card_fin, div_eq_inv_mul, inv_mul_cancel_left₀ hl_ne]; rfl

/-- Upper bound on the first moment `ρ₁(a)` when `permRadius l k < 1`. -/
lemma avg_permBlockType_real_singleton_le [MeasurableSpace A] [MeasurableSingletonClass A]
    (l k : ℕ) [NeZero l] [NeZero k] (hperm : permRadius l k < 1)
    (x₀ : Fin (l * k) → A) (a : Fin k → A) :
    (Fintype.card (Equiv.Perm (Fin (l * k))) : ℝ)⁻¹ *
        ∑ σ : Equiv.Perm (Fin (l * k)), (permBlockType l k x₀ σ : Measure (Fin k → A)).real {a} ≤
      (1 + (k : ℝ) / l) *
        (Measure.pi fun _ : Fin k ↦ (empiricalMeasureOfFintype x₀ : Measure A)).real {a} := by
  have hl := NeZero.pos l; have hk := NeZero.pos k
  have h9kl := nine_mul_lt_of_permRadius_lt_one hl hk hperm
  have hlk : k ≤ l * k := Nat.le_mul_of_pos_left k hl
  rw [avg_permBlockType_real_singleton]
  have hup := prob_perm_comp_emb_le hlk x₀ (blockEmb l k 0) a
  rw [← pi_empirical_real_singleton x₀ a] at hup
  have hexp : ((l * k : ℕ) : ℝ) ^ k / ((l * k).descFactorial k : ℝ) ≤ 1 + (k : ℝ) / l := by
    have hl0 : (0 : ℝ) < l := Nat.cast_pos.mpr hl
    have hu : (k : ℝ) / (2 * l) ≤ 1 / 2 := (div_le_iff₀ (by positivity)).mpr
      (by linarith [show 9 * (k : ℝ) < l by exact_mod_cast h9kl])
    refine (pow_div_descFactorial_le_exp hlk).trans
      ((Real.exp_le_exp.mpr (sum_range_div_sub_le_half hl hk (by omega))).trans ?_)
    linarith [exp_le_one_add_two_mul (by positivity) hu,
      show 2 * ((k : ℝ) / (2 * l)) = (k : ℝ) / l by field_simp [hl0.ne']]
  exact hup.trans ((mul_le_mul_of_nonneg_left hexp measureReal_nonneg).trans_eq (mul_comm _ _))

/-- Lower bound on the first moment `ρ₁(a)` when every coordinate mass `Q.real {a i} > β`. -/
lemma avg_permBlockType_real_singleton_ge [MeasurableSpace A] [MeasurableSingletonClass A]
    (l k : ℕ) [NeZero l] [NeZero k] (x₀ : Fin (l * k) → A) (a : Fin k → A)
    {β : ℝ} (hβ : 0 < β)
    (ha : ∀ i : Fin k, β < (empiricalMeasureOfFintype x₀ : Measure A).real {a i}) :
    (1 - (k : ℝ) / (l * β)) *
        (Measure.pi fun _ : Fin k ↦ (empiricalMeasureOfFintype x₀ : Measure A)).real {a} ≤
      (Fintype.card (Equiv.Perm (Fin (l * k))) : ℝ)⁻¹ *
        ∑ σ : Equiv.Perm (Fin (l * k)),
          (permBlockType l k x₀ σ : Measure (Fin k → A)).real {a} := by
  have hl := NeZero.pos l; have hk := NeZero.pos k
  have hl0 : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  by_cases hbig : 1 ≤ (k : ℝ) / (l * β)
  · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) measureReal_nonneg).trans
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg))
  · push Not at hbig
    have hinv_lβ : 1 / (l * β) < 1 := (div_lt_one (by positivity)).mpr
      (by linarith [(div_lt_one (by positivity)).mp hbig, show (1 : ℝ) ≤ k by exact_mod_cast hk])
    rw [avg_permBlockType_real_singleton]
    have hprod_le : (∏ s : Fin k,
        (empiricalMeasureOfFintype x₀ : Measure A).real {a s} * (1 - 1 / (l * β))) ≤
        ∏ s : Fin k, max 0
          ((empiricalMeasureOfFintype x₀ : Measure A).real {a s} - (s : ℝ) / (l * k : ℕ)) :=
      Finset.prod_le_prod₀ (fun _ _ ↦ mul_nonneg measureReal_nonneg (sub_nonneg.mpr hinv_lβ.le))
        fun s _ ↦ le_max_of_le_right <| by
          have hs_lt : (s : ℝ) / ((l * k : ℕ) : ℝ) < 1 / (l : ℝ) := by
            rw [Nat.cast_mul, div_lt_div_iff₀ (by positivity) hl0]
            nlinarith [show (s : ℝ) < k by exact_mod_cast s.isLt]
          have hsub1 : 1 / (l : ℝ) ≤
              (empiricalMeasureOfFintype x₀ : Measure A).real {a s} / (l * β) :=
            (div_le_div_iff₀ hl0 (by positivity)).mpr (by nlinarith [(ha s).le])
          rw [mul_sub, mul_one, mul_one_div]; linarith
    have hbern : 1 - (k : ℝ) / (l * β) ≤ (1 - 1 / (l * β)) ^ k := by
      have h := one_add_mul_le_pow (by linarith : -2 ≤ -(1 / (l * β))) k
      rwa [show 1 + -(1 / (l * β)) = 1 - 1 / (l * β) by ring,
        show 1 + (k : ℝ) * -(1 / (l * β)) = 1 - (k : ℝ) / (l * β) by ring] at h
    refine ((mul_le_mul_of_nonneg_right hbern measureReal_nonneg).trans_eq ?_).trans
      (hprod_le.trans (prob_perm_comp_emb_ge (Nat.le_mul_of_pos_left k hl) x₀
        (blockEmb l k 0) a))
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      mul_comm, ← pi_empirical_real_singleton]

private lemma avg_offdiag_perm_le [MeasurableSpace A] [MeasurableSingletonClass A]
    (l k : ℕ) [NeZero l] [NeZero k] (hperm : permRadius l k < 1)
    (x₀ : Fin (l * k) → A) (a : Fin k → A) {i₁ i₂ : Fin l} (hne : i₁ ≠ i₂) :
    (Nat.card {σ : Equiv.Perm (Fin (l * k)) //
        (∀ s : Fin k, x₀ (σ (blockEmb l k i₁ s)) = a s) ∧
        (∀ s : Fin k, x₀ (σ (blockEmb l k i₂ s)) = a s)} : ℝ) /
        (Nat.factorial (l * k) : ℝ) ≤
      (1 + 4 * (k : ℝ) / l) *
        ((Measure.pi fun _ : Fin k ↦
          (empiricalMeasureOfFintype x₀ : Measure A)).real {a}) ^ 2 := by
  have hl := NeZero.pos l; have hk := NeZero.pos k
  have h9kl := nine_mul_lt_of_permRadius_lt_one hl hk hperm
  have h2klk : k + k ≤ l * k := by rw [← two_mul]; exact Nat.mul_le_mul_right k (by omega)
  let jPair : Fin (k + k) ↪ Fin (l * k) :=
    ⟨fun s ↦ Sum.elim (blockEmb l k i₁) (blockEmb l k i₂) (finSumFinEquiv.symm s),
      fun s₁ s₂ h ↦ finSumFinEquiv.symm.injective <| by
        rcases h1 : finSumFinEquiv.symm s₁ with u₁ | u₁ <;>
          rcases h2 : finSumFinEquiv.symm s₂ with u₂ | u₂ <;>
          simp only [h1, h2, Sum.elim_inl, Sum.elim_inr] at h
        · exact congrArg Sum.inl ((blockEmb l k i₁).injective h)
        · exact absurd (Prod.ext_iff.mp (finProdFinEquiv.injective h)).1 hne
        · exact absurd (Prod.ext_iff.mp (finProdFinEquiv.injective h)).1.symm hne
        · exact congrArg Sum.inr ((blockEmb l k i₂).injective h)⟩
  let bPair : Fin (k + k) → A := Sum.elim a a ∘ finSumFinEquiv.symm
  have hiff (σ : Equiv.Perm (Fin (l * k))) :
      ((∀ s : Fin k, x₀ (σ (blockEmb l k i₁ s)) = a s) ∧
       (∀ s : Fin k, x₀ (σ (blockEmb l k i₂ s)) = a s)) ↔
        ∀ s : Fin (k + k), x₀ (σ (jPair s)) = bPair s :=
    ⟨fun ⟨h1, h2⟩ s ↦ by
      change x₀ (σ (Sum.elim (blockEmb l k i₁) (blockEmb l k i₂) (finSumFinEquiv.symm s))) =
        Sum.elim a a (finSumFinEquiv.symm s)
      cases finSumFinEquiv.symm s with | inl u => exact h1 u | inr u => exact h2 u,
     fun h ↦ ⟨fun u ↦ by
        have hs := h (finSumFinEquiv (Sum.inl u))
        change x₀ (σ (Sum.elim (blockEmb l k i₁) (blockEmb l k i₂) _)) = Sum.elim a a _ at hs
        rwa [Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inl] at hs, fun u ↦ by
        have hs := h (finSumFinEquiv (Sum.inr u))
        change x₀ (σ (Sum.elim (blockEmb l k i₁) (blockEmb l k i₂) _)) = Sum.elim a a _ at hs
        rwa [Equiv.symm_apply_apply, Sum.elim_inr, Sum.elim_inr] at hs⟩⟩
  rw [Nat.card_congr (Equiv.subtypeEquivRight hiff)]
  have hup := prob_perm_comp_emb_le h2klk x₀ jPair bPair
  have hprod_sq :
      (∏ s : Fin (k + k), (empiricalMeasureOfFintype x₀ : Measure A).real {bPair s}) =
      ((Measure.pi fun _ : Fin k ↦ (empiricalMeasureOfFintype x₀ : Measure A)).real {a}) ^ 2 := by
    dsimp only [bPair, Function.comp_apply]; rw [Equiv.prod_comp finSumFinEquiv.symm
      (fun s ↦ (empiricalMeasureOfFintype x₀ : Measure A).real {Sum.elim a a s}),
      Fintype.prod_sum_type]; simp only [Sum.elim_inl, Sum.elim_inr]
    rw [← pi_empirical_real_singleton, ← pow_two]
  have hexp : ((l * k : ℕ) : ℝ) ^ (k + k) / ((l * k).descFactorial (k + k) : ℝ) ≤
      1 + 4 * (k : ℝ) / l := by
    have hu : 2 * (k : ℝ) / l ≤ 1 / 2 := (div_le_iff₀ (Nat.cast_pos.mpr hl)).mpr
      (by linarith [show 9 * (k : ℝ) < l by exact_mod_cast h9kl])
    refine (pow_div_descFactorial_le_exp h2klk).trans ((Real.exp_le_exp.mpr
      (sum_range_two_mul_div_sub_le hk (by omega))).trans ?_)
    linarith [exp_le_one_add_two_mul (by positivity) hu,
      show 2 * (2 * (k : ℝ) / l) = 4 * (k : ℝ) / l by ring]
  rw [hprod_sq] at hup
  exact hup.trans ((mul_le_mul_of_nonneg_left hexp (sq_nonneg _)).trans_eq (mul_comm _ _))

/-- Sharp second-moment bound on `ρ₂(a)` when `permRadius l k < 1`. -/
lemma avg_sq_permBlockType_real_singleton_le [MeasurableSpace A] [MeasurableSingletonClass A]
    (l k : ℕ) [NeZero l] [NeZero k] (hperm : permRadius l k < 1)
    (x₀ : Fin (l * k) → A) (a : Fin k → A) :
    (Fintype.card (Equiv.Perm (Fin (l * k))) : ℝ)⁻¹ *
        ∑ σ : Equiv.Perm (Fin (l * k)),
          ((permBlockType l k x₀ σ : Measure (Fin k → A)).real {a}) ^ 2 ≤
      (l : ℝ)⁻¹ * (1 + (k : ℝ) / l) *
          (Measure.pi fun _ : Fin k ↦ (empiricalMeasureOfFintype x₀ : Measure A)).real {a} +
        (1 + 4 * (k : ℝ) / l) *
          ((Measure.pi fun _ : Fin k ↦
            (empiricalMeasureOfFintype x₀ : Measure A)).real {a}) ^ 2 := by
  classical
  have hl0 : (0 : ℝ) < l := Nat.cast_pos.mpr (NeZero.pos l)
  have hsq_expand (σ : Equiv.Perm (Fin (l * k))) :
      ((permBlockType l k x₀ σ : Measure (Fin k → A)).real {a}) ^ 2 = ((l : ℝ)⁻¹) ^ 2 *
        ∑ p : Fin l × Fin l, if (∀ s : Fin k, x₀ (σ (blockEmb l k p.1 s)) = a s) ∧
          (∀ s : Fin k, x₀ (σ (blockEmb l k p.2 s)) = a s) then (1 : ℝ) else 0 := by
    rw [permBlockType_real_singleton, mul_pow, Nat.card_eq_fintype_card, Fintype.card_subtype,
      show (Finset.univ.filter fun i : Fin l ↦ permBlocks l k x₀ σ i = a) = Finset.univ.filter
        fun i : Fin l ↦ ∀ s : Fin k, x₀ (σ (blockEmb l k i s)) = a s from by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, funext_iff]; rfl,
      ← Finset.sum_boole (R := ℝ), pow_two (∑ i : Fin l, _), Finset.sum_mul_sum,
      ← Fintype.sum_prod_type']
    congr 1; refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases h1 : ∀ s : Fin k, x₀ (σ (blockEmb l k p.1 s)) = a s <;>
      by_cases h2 : ∀ s : Fin k, x₀ (σ (blockEmb l k p.2 s)) = a s <;> simp [h1, h2]
  simp_rw [hsq_expand, ← Finset.mul_sum]; rw [Finset.sum_comm, mul_left_comm, Finset.mul_sum]
  let c₁ := (1 + (k : ℝ) / l) *
    (Measure.pi fun _ : Fin k ↦ (empiricalMeasureOfFintype x₀ : Measure A)).real {a}
  let c₂ := (1 + 4 * (k : ℝ) / l) *
    ((Measure.pi fun _ : Fin k ↦ (empiricalMeasureOfFintype x₀ : Measure A)).real {a}) ^ 2
  have hsplit : (∑ p : Fin l × Fin l, (Fintype.card (Equiv.Perm (Fin (l * k))) : ℝ)⁻¹ *
        ∑ σ : Equiv.Perm (Fin (l * k)),
          if (∀ s : Fin k, x₀ (σ (blockEmb l k p.1 s)) = a s) ∧
             (∀ s : Fin k, x₀ (σ (blockEmb l k p.2 s)) = a s) then (1 : ℝ) else 0) ≤
      ∑ p : Fin l × Fin l, if p.1 = p.2 then c₁ else c₂ := by
    refine Finset.sum_le_sum fun p _ ↦ ?_
    split_ifs with hp
    · simp_rw [hp, and_self, Finset.sum_boole, ← Fintype.card_subtype]
      nth_rw 2 [← Nat.card_eq_fintype_card]
      rw [card_perm_comp_emb_eq, ← card_perm_comp_emb_eq x₀ (blockEmb l k 0) a,
        Fintype.card_perm, Fintype.card_fin, ← div_eq_inv_mul]
      have h1 := avg_permBlockType_real_singleton_le l k hperm x₀ a
      rwa [avg_permBlockType_real_singleton] at h1
    · rw [Finset.sum_boole, ← Fintype.card_subtype]
      nth_rw 2 [← Nat.card_eq_fintype_card]
      rw [Fintype.card_perm, Fintype.card_fin, ← div_eq_inv_mul]
      exact avg_offdiag_perm_le l k hperm x₀ a hp
  have hpair : (∑ p : Fin l × Fin l, if p.1 = p.2 then c₁ else c₂) ≤
      (l : ℝ) * c₁ + (l : ℝ) ^ 2 * c₂ := by
    refine (Finset.sum_le_sum fun p _ ↦ show (if p.1 = p.2 then c₁ else c₂) ≤
        (if p.1 = p.2 then c₁ else 0) + c₂ by
      split_ifs <;> linarith [show 0 ≤ c₂ by dsimp [c₂]; positivity]).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, nsmul_eq_mul, Fintype.sum_prod_type]
    simp_rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]; ring
  exact (mul_le_mul_of_nonneg_left (hsplit.trans hpair) (sq_nonneg (l : ℝ)⁻¹)).trans_eq
    (by dsimp only [c₁, c₂]; field_simp [hl0.ne'])

/-- Weakened second-moment bound `ρ₂(a) ≤ (2 / l) * Q^k(a) + (1 + 4 * k / l) * Q^k(a)^2`
when `permRadius l k < 1`. -/
lemma avg_sq_permBlockType_real_singleton_le_two [MeasurableSpace A] [MeasurableSingletonClass A]
    (l k : ℕ) [NeZero l] [NeZero k] (hperm : permRadius l k < 1)
    (x₀ : Fin (l * k) → A) (a : Fin k → A) :
    (Fintype.card (Equiv.Perm (Fin (l * k))) : ℝ)⁻¹ *
        ∑ σ : Equiv.Perm (Fin (l * k)),
          ((permBlockType l k x₀ σ : Measure (Fin k → A)).real {a}) ^ 2 ≤
      2 / (l : ℝ) *
          (Measure.pi fun _ : Fin k ↦ (empiricalMeasureOfFintype x₀ : Measure A)).real {a} +
        (1 + 4 * (k : ℝ) / l) *
          ((Measure.pi fun _ : Fin k ↦
            (empiricalMeasureOfFintype x₀ : Measure A)).real {a}) ^ 2 := by
  have hl0 : (0 : ℝ) < l := Nat.cast_pos.mpr (NeZero.pos l)
  have h9kl := nine_mul_lt_of_permRadius_lt_one (NeZero.pos l) (NeZero.pos k) hperm
  have hle : (l : ℝ)⁻¹ * (1 + (k : ℝ) / l) ≤ 2 / (l : ℝ) := by
    rw [inv_eq_one_div, div_mul_eq_mul_div, one_mul]
    exact div_le_div_of_nonneg_right (by
      linarith [(div_le_one hl0).mpr (by exact_mod_cast (by omega : k ≤ l) : (k : ℝ) ≤ l)]) hl0.le
  exact (avg_sq_permBlockType_real_singleton_le l k hperm x₀ a).trans (by
    linarith [mul_le_mul_of_nonneg_right hle (measureReal_nonneg (μ := Measure.pi fun _ : Fin k ↦
      (empiricalMeasureOfFintype x₀ : Measure A)) (s := {a}))])

end SamplingMoments

section Lemma1

variable {A : Type*}

private lemma avg_sub_sq_eq {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ) (q : ℝ) :
    (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, (f i - q) ^ 2 =
      ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, f i ^ 2) -
        2 * q * ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, f i) + q ^ 2 := by
  have hN : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, show ∀ i : ι, 2 * f i * q = 2 * q * f i from fun _ ↦ by ring,
    ← Finset.mul_sum]
  field_simp [hN]

private lemma avg_sq_sub_permBlockType_le_of_avg_ge [MeasurableSpace A]
    [MeasurableSingletonClass A] {l k : ℕ} [NeZero l] [NeZero k] (hperm : permRadius l k < 1)
    (x₀ : Fin (l * k) → A) (a : Fin k → A) {c : ℝ}
    (hlow : c * (Measure.pi fun _ : Fin k ↦ (empiricalMeasureOfFintype x₀ : Measure A)).real {a} ≤
      (Fintype.card (Equiv.Perm (Fin (l * k))) : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin (l * k)),
        (permBlockType l k x₀ σ : Measure (Fin k → A)).real {a}) :
    (Fintype.card (Equiv.Perm (Fin (l * k))) : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin (l * k)),
        ((permBlockType l k x₀ σ : Measure (Fin k → A)).real {a} -
          (Measure.pi fun _ : Fin k ↦ (empiricalMeasureOfFintype x₀ : Measure A)).real {a}) ^ 2 ≤
      (Measure.pi fun _ : Fin k ↦ (empiricalMeasureOfFintype x₀ : Measure A)).real {a} *
        ((l : ℝ)⁻¹ * (1 + (k : ℝ) / l) + (2 + 4 * (k : ℝ) / l - 2 * c) *
          (Measure.pi fun _ : Fin k ↦ (empiricalMeasureOfFintype x₀ : Measure A)).real {a}) := by
  rw [avg_sub_sq_eq]
  let q := (Measure.pi fun _ : Fin k ↦ (empiricalMeasureOfFintype x₀ : Measure A)).real {a}
  have h2 := mul_le_mul_of_nonneg_left hlow
    (mul_nonneg (by norm_num) measureReal_nonneg : 0 ≤ 2 * q)
  linarith [avg_sq_permBlockType_real_singleton_le l k hperm x₀ a,
    show (l : ℝ)⁻¹ * (1 + (k : ℝ) / l) * q + (1 + 4 * (k : ℝ) / l) * q ^ 2 -
        2 * q * (c * q) + q ^ 2 =
      q * ((l : ℝ)⁻¹ * (1 + (k : ℝ) / l) + (2 + 4 * (k : ℝ) / l - 2 * c) * q) by ring]

private lemma exists_lt_of_avg_lt {ι : Type*} [Fintype ι] [Nonempty ι] {f : ι → ℝ} {c : ℝ}
    (havg : (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, f i < c) : ∃ i : ι, f i < c := by
  by_contra hnone; push Not at hnone
  have hle : (Fintype.card ι : ℝ) * c ≤ ∑ i : ι, f i := by
    simpa [Finset.card_univ, nsmul_eq_mul] using
      Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hnone i
  rw [inv_mul_lt_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)] at havg; linarith

private lemma exists_le_of_avg_le {ι : Type*} [Fintype ι] [Nonempty ι] {f : ι → ℝ} {c : ℝ}
    (havg : (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, f i ≤ c) : ∃ i : ι, f i ≤ c := by
  by_contra hnone; push Not at hnone
  have hlt : (Fintype.card ι : ℝ) * c < ∑ i : ι, f i := by
    simpa [Finset.card_univ, nsmul_eq_mul] using Finset.sum_lt_sum
      (fun i _ ↦ (hnone i).le) ⟨Classical.arbitrary ι, Finset.mem_univ _, hnone _⟩
  rw [inv_mul_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)] at havg; linarith

private lemma permBlockType_real_singleton_eq_zero_of_pi_zero [Finite A] [MeasurableSpace A]
    [MeasurableSingletonClass A] (l k : ℕ) [NeZero l] [NeZero k] (x₀ : Fin (l * k) → A)
    (σ : Equiv.Perm (Fin (l * k))) (a : Fin k → A)
    (h0 : (Measure.pi fun _ : Fin k ↦ (empiricalMeasureOfFintype x₀ : Measure A)).real {a} = 0) :
    (permBlockType l k x₀ σ : Measure (Fin k → A)).real {a} = 0 := by
  have hac := avgMarginalSet_ac_pi (NeZero.pos k) (permBlockType_mem_avgMarginalSet l k x₀ σ)
  rw [measureReal_def, ENNReal.toReal_eq_zero_iff, or_iff_left (measure_ne_top _ _)] at h0
  simp [measureReal_def, hac h0]

/-- Lemma 1, Part 1: for any `1 ≤ k < l` and any `(l * k)`-type `Q`, there
exists `x : Fin l → Fin k → A` whose empirical type lies in `avgMarginalSet k Q` and satisfies
`∀ a, |(empiricalMeasureOfFintype x).real {a} - Q^k.real {a}| ≤ permRadius l k`. -/
theorem exists_avgMarginalSet_type_max_abs_sub_le [Finite A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {l k : ℕ} [NeZero l] [NeZero k] (hk : 1 ≤ k) (hkl : k < l)
    {Q : ProbabilityMeasure A}
    (hQ : ∃ x₀ : Fin (l * k) → A, empiricalMeasureOfFintype x₀ = Q) :
    ∃ x : Fin l → Fin k → A,
      empiricalMeasureOfFintype x ∈ avgMarginalSet k Q ∧
        ∀ a : Fin k → A,
          |(empiricalMeasureOfFintype x : Measure (Fin k → A)).real {a} -
              (Measure.pi fun _ : Fin k ↦ (Q : Measure A)).real {a}| ≤
            permRadius l k := by
  cases nonempty_fintype A; classical
  obtain ⟨x₀, rfl⟩ := hQ
  have hl0 : (0 : ℝ) < l := Nat.cast_pos.mpr (NeZero.pos l)
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  by_cases hbig : 1 ≤ permRadius l k
  · refine ⟨permBlocks l k x₀ 1, permBlockType_mem_avgMarginalSet l k x₀ 1, fun a ↦ ?_⟩
    have h01 (μ : Measure (Fin k → A)) [IsProbabilityMeasure μ] :
        0 ≤ μ.real {a} ∧ μ.real {a} ≤ 1 := ⟨measureReal_nonneg, measureReal_le_one⟩
    rcases h01 (empiricalMeasureOfFintype (permBlocks l k x₀ 1) : Measure (Fin k → A)) with ⟨_, _⟩
    rcases h01 (Measure.pi fun _ : Fin k ↦ (empiricalMeasureOfFintype x₀ : Measure A)) with ⟨_, _⟩
    rw [abs_le]; constructor <;> linarith
  · push Not at hbig
    let β : ℝ := Real.sqrt ((k : ℝ) / l)
    have hβ_pos : 0 < β := Real.sqrt_pos.mpr (div_pos hk0 hl0)
    have hkl_div1 : (k : ℝ) / l < 1 := (div_lt_one hl0).mpr (by exact_mod_cast hkl)
    have hβ_lt_one : β < 1 := (Real.sqrt_lt' (by norm_num)).mpr (by linarith)
    have hk_div_lβ : 2 * (k : ℝ) / (l * β) = 2 * β := by
      rw [show 2 * (k : ℝ) / (l * β) = 2 * ((k : ℝ) / l) / β by ring,
        ← Real.sq_sqrt (by positivity : 0 ≤ (k : ℝ) / l)]
      change 2 * β ^ 2 / β = 2 * β; field_simp [hβ_pos.ne']
    have hperm_pos : 0 < permRadius l k := by rw [permRadius_def]; positivity
    have hperm_sq : permRadius l k ^ 2 = 2 / (l : ℝ) + 4 * (k : ℝ) / l + 2 * β := by
      rw [permRadius_def, Real.sq_sqrt (by positivity)]
    have hk_lt_l : (l : ℝ)⁻¹ * (1 + (k : ℝ) / l) < 2 / (l : ℝ) := by
      rw [inv_eq_one_div, div_mul_eq_mul_div, one_mul]; exact div_lt_div_of_pos_right
        (by linarith) hl0
    let Qk : (Fin k → A) → ℝ :=
      fun a ↦ (Measure.pi fun _ : Fin k ↦ (empiricalMeasureOfFintype x₀ : Measure A)).real {a}
    let Nperm : ℝ := Fintype.card (Equiv.Perm (Fin (l * k)))
    have hterm_lt (a : Fin k → A) (ha_pos : 0 < Qk a) :
        Nperm⁻¹ * ∑ σ : Equiv.Perm (Fin (l * k)),
          ((permBlockType l k x₀ σ : Measure (Fin k → A)).real {a} - Qk a) ^ 2 <
        Qk a * permRadius l k ^ 2 := by
      by_cases hcase : ∀ i : Fin k, β < (empiricalMeasureOfFintype x₀ : Measure A).real {a i}
      · have hcoef : (2 + 4 * (k : ℝ) / l - 2 * (1 - (k : ℝ) / (l * β))) * Qk a ≤
            4 * (k : ℝ) / l + 2 * β := by
          rw [show 2 + 4 * (k : ℝ) / l - 2 * (1 - (k : ℝ) / (l * β)) =
            4 * (k : ℝ) / l + 2 * (k : ℝ) / (l * β) by ring, hk_div_lβ]
          exact mul_le_of_le_one_right (by positivity) measureReal_le_one
        exact (avg_sq_sub_permBlockType_le_of_avg_ge hbig x₀ a
          (avg_permBlockType_real_singleton_ge l k x₀ a hβ_pos hcase)).trans_lt
          (mul_lt_mul_of_pos_left (by rw [hperm_sq]; linarith) ha_pos)
      · push Not at hcase; obtain ⟨i₀, hi₀⟩ := hcase
        have hq_le_β : Qk a ≤ β := by
          rw [show Qk a = _ from pi_empirical_real_singleton x₀ a,
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
          exact (mul_le_of_le_one_right measureReal_nonneg (Finset.prod_le_one₀
            (fun _ _ ↦ measureReal_nonneg) fun _ _ ↦ measureReal_le_one)).trans hi₀
        have h4kl_lt : (4 * (k : ℝ) / l) * β < 4 * (k : ℝ) / l :=
          mul_lt_of_lt_one_right (by positivity) hβ_lt_one
        have h024 : 0 ≤ 2 + 4 * (k : ℝ) / l := by positivity
        exact (avg_sq_sub_permBlockType_le_of_avg_ge (c := 0) hbig x₀ a (by
          rw [zero_mul]; exact mul_nonneg (by positivity)
            (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg))).trans_lt
          (mul_lt_mul_of_pos_left (by rw [hperm_sq]; nlinarith) ha_pos)
    obtain ⟨a₀, ha₀⟩ : ∃ a₀ : Fin k → A, 0 < Qk a₀ := by
      by_contra hnone; push Not at hnone
      have h1 : ∑ a : Fin k → A, Qk a = 1 :=
        sum_measureReal_singleton_eq_one (Measure.pi fun _ : Fin k ↦ _)
      linarith [Finset.sum_eq_zero fun a (_ : a ∈ Finset.univ) ↦
        le_antisymm (hnone a) measureReal_nonneg]
    have hterm_le (a : Fin k → A) : Nperm⁻¹ * ∑ σ : Equiv.Perm (Fin (l * k)),
          ((permBlockType l k x₀ σ : Measure (Fin k → A)).real {a} - Qk a) ^ 2 ≤
        Qk a * permRadius l k ^ 2 :=
      (eq_or_lt_of_le (measureReal_nonneg : 0 ≤ Qk a)).elim (fun hq0 ↦ by
        have hq0' : Qk a = 0 := hq0.symm
        simp [fun σ ↦ permBlockType_real_singleton_eq_zero_of_pi_zero l k x₀ σ a hq0', hq0'])
        fun hq_pos ↦ (hterm_lt a hq_pos).le
    obtain ⟨σ, hσ⟩ := exists_lt_of_avg_lt (by
      rw [Finset.sum_comm, Finset.mul_sum]; exact (Finset.sum_lt_sum (fun a _ ↦ hterm_le a)
        ⟨a₀, Finset.mem_univ a₀, hterm_lt a₀ ha₀⟩).trans_eq (by rw [← Finset.sum_mul,
        sum_measureReal_singleton_eq_one (Measure.pi fun _ : Fin k ↦ _), one_mul]) :
      Nperm⁻¹ * ∑ σ : Equiv.Perm (Fin (l * k)), ∑ a : Fin k → A,
        ((permBlockType l k x₀ σ : Measure (Fin k → A)).real {a} - Qk a) ^ 2 < permRadius l k ^ 2)
    exact ⟨permBlocks l k x₀ σ, permBlockType_mem_avgMarginalSet l k x₀ σ, fun a ↦
      abs_le.mpr (abs_le_of_sq_le_sq' (lt_of_le_of_lt (Finset.single_le_sum (f := fun b ↦
        ((permBlockType l k x₀ σ : Measure (Fin k → A)).real {b} - Qk b) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ a)) hσ).le hperm_pos.le)⟩

end Lemma1

section RegimeB

variable {A : Type*}

private lemma sum_filter_measureReal_singleton {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsProbabilityMeasure μ]
    (p : α → Prop) [DecidablePred p] :
    ∑ x ∈ Finset.univ.filter p, μ.real {x} = μ.real {x | p x} := by
  simp_rw [measureReal_def]; rw [← ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _,
    sum_measure_singleton]; congr 2; ext x; simp

private lemma sum_pi_real_singleton_le_margin [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {k : ℕ} (Q : ProbabilityMeasure A) {β : ℝ} (hβ : 0 ≤ β) :
    ∑ a ∈ Finset.univ.filter (fun a : Fin k → A ↦
        ∃ i : Fin k, (Q : Measure A).real {a i} ≤ β),
      (Measure.pi fun _ : Fin k ↦ (Q : Measure A)).real {a} ≤
      (k : ℝ) * (Fintype.card A : ℝ) * β := by
  classical
  let Qk : Measure (Fin k → A) := Measure.pi fun _ : Fin k ↦ (Q : Measure A)
  have hunion : (∑ a ∈ Finset.univ.filter (fun a : Fin k → A ↦
        ∃ i : Fin k, (Q : Measure A).real {a i} ≤ β), Qk.real {a}) ≤
      ∑ i : Fin k, ∑ a ∈ Finset.univ.filter (fun a : Fin k → A ↦
        (Q : Measure A).real {a i} ≤ β), Qk.real {a} := by
    simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]; refine Finset.sum_le_sum fun a _ ↦ ?_
    split_ifs with ha
    · obtain ⟨i₀, hi₀⟩ := ha
      exact (ite_eq_left hi₀).symm.trans_le (Finset.single_le_sum (f := fun i : Fin k ↦
        if (Q : Measure A).real {a i} ≤ β then Qk.real {a} else 0)
        (fun _ _ ↦ by split_ifs <;> positivity) (Finset.mem_univ i₀))
    · exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
  have hterm (i : Fin k) : ∑ a ∈ Finset.univ.filter (fun a : Fin k → A ↦
        (Q : Measure A).real {a i} ≤ β), Qk.real {a} ≤ (Fintype.card A : ℝ) * β := by
    let SA : Set A := {c : A | (Q : Measure A).real {c} ≤ β}
    rw [sum_filter_measureReal_singleton, show {a : Fin k → A | (Q : Measure A).real {a i} ≤ β} =
        (fun a : Fin k → A ↦ a i) ⁻¹' SA from rfl, measureReal_def,
      ← Measure.map_apply (measurable_pi_apply i) (Set.toFinite SA).measurableSet,
      (measurePreserving_eval (fun _ : Fin k ↦ (Q : Measure A)) i).map_eq, ← measureReal_def,
      ← sum_filter_measureReal_singleton (Q : Measure A)]
    exact (Finset.sum_le_sum fun c hc ↦ (Finset.mem_filter.mp hc).2).trans (by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le _ _) hβ)
  exact hunion.trans ((Finset.sum_le_sum fun i _ ↦ hterm i).trans
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]))

/-- Expected $\chi^2$ divergence bound over random permutations for Regime B. -/
lemma avg_chiSq_permBlockType_le [Fintype A] [Nonempty A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {l k : ℕ} [NeZero l] [NeZero k] (hk : 1 ≤ k)
    (hperm : permRadius l k < 1) (x₀ : Fin (l * k) → A) :
    (Fintype.card (Equiv.Perm (Fin (l * k))) : ℝ)⁻¹ *
        ∑ σ : Equiv.Perm (Fin (l * k)),
          ∑ a ∈ Finset.univ.filter (fun a : Fin k → A ↦
              0 < (Measure.pi fun _ : Fin k ↦
                (empiricalMeasureOfFintype x₀ : Measure A)).real {a}),
            ((permBlockType l k x₀ σ : Measure (Fin k → A)).real {a} -
              (Measure.pi fun _ : Fin k ↦
                (empiricalMeasureOfFintype x₀ : Measure A)).real {a}) ^ 2 /
              (Measure.pi fun _ : Fin k ↦ (empiricalMeasureOfFintype x₀ : Measure A)).real {a} ≤
      (Fintype.card A : ℝ) ^ k * (1 + (k : ℝ) / l) / l + 4 * (k : ℝ) / l +
        (4 + 4 * (k : ℝ) / l) * k * Real.sqrt ((Fintype.card A : ℝ) / l) := by
  classical
  have hl0 : (0 : ℝ) < l := Nat.cast_pos.mpr (NeZero.pos l)
  have hm0 : (0 : ℝ) < Fintype.card A := Nat.cast_pos.mpr Fintype.card_pos
  let Q : ProbabilityMeasure A := empiricalMeasureOfFintype x₀
  let Qk : (Fin k → A) → ℝ := fun a ↦ (Measure.pi fun _ : Fin k ↦ (Q : Measure A)).real {a}
  let S := Finset.univ.filter (fun a : Fin k → A ↦ 0 < Qk a)
  let Nperm : ℝ := Fintype.card (Equiv.Perm (Fin (l * k)))
  let β : ℝ := (Real.sqrt ((l : ℝ) * Fintype.card A))⁻¹
  have hβ_pos : 0 < β := inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos hl0 hm0))
  have hmβ : (Fintype.card A : ℝ) * β = Real.sqrt ((Fintype.card A : ℝ) / l) := by
    dsimp only [β]; rw [Real.sqrt_mul hl0.le, Real.sqrt_div hm0.le]
    nth_rw 1 [← Real.sq_sqrt hm0.le]; field_simp [(Real.sqrt_pos.mpr hm0).ne']
  have hk_div_lβ : (k : ℝ) / (l * β) = (k : ℝ) * Real.sqrt ((Fintype.card A : ℝ) / l) := by
    dsimp only [β]; rw [div_eq_mul_inv, mul_inv, inv_inv, Real.sqrt_mul hl0.le,
      Real.sqrt_div hm0.le]; nth_rw 1 [← Real.sq_sqrt hl0.le]
    field_simp [(Real.sqrt_pos.mpr hl0).ne']
  have hterm : ∀ a ∈ S, Nperm⁻¹ * ∑ σ : Equiv.Perm (Fin (l * k)),
        ((permBlockType l k x₀ σ : Measure (Fin k → A)).real {a} - Qk a) ^ 2 / Qk a ≤
      (1 + (k : ℝ) / l) / l +
        if ∀ i : Fin k, β < (Q : Measure A).real {a i}
        then (4 * (k : ℝ) / l + 2 * (k : ℝ) / (l * β)) * Qk a
        else (2 + 4 * (k : ℝ) / l) * Qk a := fun a ha ↦ by
    rw [← Finset.sum_div, ← mul_div_assoc, div_le_iff₀ (Finset.mem_filter.mp ha).2]
    split_ifs with hcase
    · exact (avg_sq_sub_permBlockType_le_of_avg_ge hperm x₀ a
        (avg_permBlockType_real_singleton_ge l k x₀ a hβ_pos hcase)).trans_eq
        (by field_simp [hl0.ne', hβ_pos.ne']; ring)
    · exact (avg_sq_sub_permBlockType_le_of_avg_ge (c := 0) hperm x₀ a (by
        rw [zero_mul]; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦
          measureReal_nonneg))).trans_eq (by field_simp [hl0.ne']; ring)
  have hsum_all : (∑ a ∈ S, Nperm⁻¹ * ∑ σ : Equiv.Perm (Fin (l * k)),
        ((permBlockType l k x₀ σ : Measure (Fin k → A)).real {a} - Qk a) ^ 2 / Qk a) ≤
      (S.card : ℝ) * ((1 + (k : ℝ) / l) / l) +
        (∑ a ∈ S.filter (fun a ↦ ∀ i : Fin k, β < (Q : Measure A).real {a i}),
          (4 * (k : ℝ) / l + 2 * (k : ℝ) / (l * β)) * Qk a) +
        (∑ a ∈ S.filter (fun a ↦ ¬ ∀ i : Fin k, β < (Q : Measure A).real {a i}),
          (2 + 4 * (k : ℝ) / l) * Qk a) := by
    refine (Finset.sum_le_sum hterm).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.sum_filter_add_sum_filter_not S
        (fun a ↦ ∀ i : Fin k, β < (Q : Measure A).real {a i}), ← add_assoc]
    exact congrArg₂ (· + ·) (congrArg _ (Finset.sum_congr rfl fun _ ha ↦
      ite_eq_left (Finset.mem_filter.mp ha).2)) (Finset.sum_congr rfl fun _ ha ↦
      ite_eq_right (Finset.mem_filter.mp ha).2)
  have hS_card : (S.card : ℝ) * ((1 + (k : ℝ) / l) / l) ≤
      (Fintype.card A : ℝ) ^ k * (1 + (k : ℝ) / l) / l := by
    rw [mul_div_assoc']; exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by exact_mod_cast (Finset.card_le_univ S).trans_eq (by simp)) (by positivity)) hl0.le
  have hcase1_le : (∑ a ∈ S.filter (fun a ↦ ∀ i : Fin k, β < (Q : Measure A).real {a i}),
        (4 * (k : ℝ) / l + 2 * (k : ℝ) / (l * β)) * Qk a) ≤
      4 * (k : ℝ) / l + 2 * ((k : ℝ) * Real.sqrt ((Fintype.card A : ℝ) / l)) := by
    rw [← Finset.mul_sum, mul_div_assoc 2 (k : ℝ) (l * β), hk_div_lβ]
    exact mul_le_of_le_one_right (by positivity) ((Finset.sum_le_univ_sum_of_nonneg
      fun _ ↦ measureReal_nonneg).trans_eq (sum_measureReal_singleton_eq_one _))
  have hcase2_le : (∑ a ∈ S.filter (fun a ↦ ¬ ∀ i : Fin k, β < (Q : Measure A).real {a i}),
        (2 + 4 * (k : ℝ) / l) * Qk a) ≤
      (2 + 4 * (k : ℝ) / l) * ((k : ℝ) * Real.sqrt ((Fintype.card A : ℝ) / l)) := by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (((Finset.sum_le_sum_of_subset_of_nonneg (fun a ha ↦ by
        have hnot := (Finset.mem_filter.mp ha).2; push Not at hnot
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ a, hnot⟩)
      fun _ _ _ ↦ measureReal_nonneg).trans (sum_pi_real_singleton_le_margin Q
      hβ_pos.le)).trans_eq (by rw [mul_assoc, hmβ])) (by positivity)
  rw [Finset.sum_comm, Finset.mul_sum]
  linarith [show 4 * (k : ℝ) / l + 2 * ((k : ℝ) * Real.sqrt ((Fintype.card A : ℝ) / l)) +
      (2 + 4 * (k : ℝ) / l) * ((k : ℝ) * Real.sqrt ((Fintype.card A : ℝ) / l)) =
    4 * (k : ℝ) / l + (4 + 4 * (k : ℝ) / l) * k * Real.sqrt ((Fintype.card A : ℝ) / l) by ring]

private lemma nat_pow_three_mul_sq_le {m k : ℕ} (hm : 2 ≤ m) (hk : 2 ≤ k) :
    k ^ 3 * m ^ 2 ≤ 16 * m ^ k := by
  induction k, hk using Nat.le_induction with
  | base => nlinarith
  | succ k hk ih =>
      rcases eq_or_lt_of_le hk with rfl | hk2
      · exact (Nat.mul_le_mul_right (m ^ 2) (by omega : 27 ≤ 16 * m)).trans_eq (by ring)
      · rcases eq_or_lt_of_le (by omega : 3 ≤ k) with rfl | hk3
        · have : 4 ≤ m ^ 2 := by nlinarith
          nlinarith [show (3 + 1 : ℕ) ^ 3 = 64 by norm_num,
            show m ^ (3 + 1) = m ^ 2 * m ^ 2 by ring]
        · have hstep : (k + 1) ^ 3 ≤ 2 * k ^ 3 := by nlinarith [show 16 ≤ k ^ 2 by nlinarith]
          exact (Nat.mul_le_mul_right (m ^ 2) hstep).trans ((by nlinarith : 2 * k ^ 3 * m ^ 2 ≤
            2 * (16 * m ^ k)).trans ((Nat.mul_le_mul_right (16 * m ^ k) hm).trans_eq
              (by rw [pow_succ']; ring)))

private lemma nat_mul_sq_le_two_pow {m k : ℕ} (hm : 2 ≤ m) (hk : 2 ≤ k) :
    k * m ^ 2 ≤ 2 * m ^ k := by
  induction k, hk using Nat.le_induction with
  | base => nlinarith
  | succ k hk ih =>
      exact (by nlinarith : (k + 1) * m ^ 2 ≤ 2 * (k * m ^ 2)).trans
        ((Nat.mul_le_mul_left 2 ih).trans ((Nat.mul_le_mul_right (2 * m ^ k) hm).trans_eq
          (by rw [pow_succ']; ring)))

private lemma div_lt_log_of_pow_lt {y : ℝ} (hy : 0 < y) {p q : ℕ} (hq : 0 < q)
    (hpow : (2.7182818286 : ℝ) ^ p < y ^ q) : (p : ℝ) / q < Real.log y := by
  rw [Real.lt_log_iff_exp_lt hy]
  have hpow_exp : Real.exp ((p : ℝ) / q) ^ q = Real.exp p := by
    rw [← Real.exp_nat_mul]; congr 1; field_simp [(Nat.cast_pos.mpr hq : (0 : ℝ) < q).ne']
  have hexp_lt : Real.exp p < y ^ q := by
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · simpa using hpow
    · rw [show (p : ℝ) = (p : ℕ) * 1 by ring, Real.exp_nat_mul]
      exact (pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le hp.ne').trans hpow
  exact lt_of_pow_lt_pow_left₀ q hy.le (hpow_exp ▸ hexp_lt)

private lemma chiSq_bound_core {m k : ℕ} (hm : 2 ≤ m) (hk : 2 ≤ k)
    {M α kl X t1 Ml : ℝ} (hM_eq : M = (m : ℝ) ^ k) (hM_pos : 0 < M)
    (hα_pos : 0 < α) (hα_lt : α < 41 / 100) (hkl_le : kl ≤ 1 / 200)
    (ht1 : t1 < (201 / 2200 : ℝ) * (α * Real.log (M / α)))
    (hMl : Ml < (α * Real.log (M / α)) / 11)
    (ht2 : 4 * kl < (59 / 1000 : ℝ) * α) (hX_nn : 0 ≤ X)
    (hX4_200 : X ^ 4 ≤ (M / 200) * α ^ 4) (hX4_Ml : X ^ 4 ≤ 4 * Ml * α ^ 4) :
    t1 + 4 * kl + (4 + 4 * kl) * X ≤ α * Real.log (M / α) := by
  have h4k_le : 4 + 4 * kl ≤ 402 / 100 := by linarith
  have hlog_lb : ∀ {a : ℝ} {p q : ℕ}, 0 < a → a ≤ M → 0 < q →
      (2.7182818286 : ℝ) ^ p < (a / (41 / 100 : ℝ)) ^ q →
      (p : ℝ) / q < Real.log (M / α) := fun ha_pos ha hq hpow ↦
    div_lt_log_of_pow_lt (div_pos hM_pos hα_pos) hq (hpow.trans (pow_lt_pow_left₀
      ((div_le_div_of_nonneg_right ha (by norm_num)).trans_lt
        (div_lt_div_of_pos_left hM_pos hα_pos hα_lt)) (by positivity) hq.ne'))
  have hcase_bd : ∀ {a Mmax xbd : ℝ} {p q : ℕ}, 0 < a → a ≤ M → M ≤ Mmax → 0 < p → 0 < q →
      (2.7182818286 : ℝ) ^ p < (a / (41 / 100 : ℝ)) ^ q → Mmax / 200 ≤ xbd ^ 4 → 0 ≤ xbd →
      (201 / 2200 : ℝ) + (59 / 1000 + (402 / 100) * xbd) / ((p : ℝ) / q) ≤ 1 →
      t1 + 4 * kl + (4 + 4 * kl) * X ≤ α * Real.log (M / α) := by
    intro a Mmax xbd p q ha_pos ha hMmax hp hq hpow hxbd4 hxbd0 htot
    let r : ℝ := (p : ℝ) / q; let c : ℝ := 59 / 1000 + (402 / 100) * xbd
    have hr_pos : 0 < r := by positivity
    have hlogM : r < Real.log (M / α) := hlog_lb ha_pos ha hq hpow
    have hX_le : X ≤ xbd * α := le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity)
      (hX4_200.trans ((mul_le_mul_of_nonneg_right (by linarith : M / 200 ≤ xbd ^ 4)
        (pow_nonneg hα_pos.le 4)).trans_eq (mul_pow _ _ _).symm))
    have hsum_c : 4 * kl + (4 + 4 * kl) * X ≤ c * α := by
      have : (4 + 4 * kl) * X ≤ (402 / 100) * xbd * α :=
        (mul_le_mul h4k_le hX_le hX_nn (by norm_num)).trans_eq (by ring)
      dsimp only [c]; linarith
    have hdiv : c * α ≤ (c / r) * (α * Real.log (M / α)) :=
      (by field_simp [hr_pos.ne'] : c * α = (c / r) * (α * r)).trans_le (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hlogM.le hα_pos.le) (by dsimp [c]; positivity))
    have htot' := (mul_le_mul_of_nonneg_right htot
      (mul_nonneg hα_pos.le (hr_pos.le.trans hlogM.le))).trans_eq (one_mul _)
    dsimp only [c, r] at hsum_c hdiv; rw [add_mul] at htot'; linarith
  rcases lt_or_ge (m ^ k) 16 with hM16 | hM16
  · have hM_ge4 : (4 : ℝ) ≤ M := hM_eq ▸ by exact_mod_cast
      (pow_le_pow_left₀ (by norm_num) hm 2).trans (Nat.pow_le_pow_right (by omega) hk)
    have hM9 : m ^ k ≤ 9 := by
      have hm3 : m ≤ 3 := by
        by_contra h
        have := (Nat.pow_le_pow_right (by norm_num) hk).trans
          (Nat.pow_le_pow_left (by omega : 4 ≤ m) k)
        omega
      have hk3 : k ≤ 3 := by
        by_contra h
        have := (Nat.pow_le_pow_left hm 4).trans
          (Nat.pow_le_pow_right (by omega : 0 < m) (by omega : 4 ≤ k))
        omega
      rcases (by omega : k = 2 ∨ k = 3) with rfl | rfl <;>
        rcases (by omega : m = 2 ∨ m = 3) with rfl | rfl <;>
        first | (norm_num at hM16; done) | norm_num
    refine hcase_bd (a := 4) (Mmax := 9) (xbd := 47 / 100) (p := 9) (q := 4) ?_ hM_ge4
      (hM_eq ▸ by exact_mod_cast hM9) ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num
  · rcases lt_or_ge (m ^ k) 200 with hM200 | hM200
    · have hM_ge16 : (16 : ℝ) ≤ M := hM_eq ▸ by exact_mod_cast hM16
      rcases le_or_gt (m ^ k) 60 with hM60 | hM60
      · refine hcase_bd (a := 16) (Mmax := 60) (xbd := 3 / 4) (p := 7) (q := 2) ?_ hM_ge16
          (hM_eq ▸ by exact_mod_cast hM60) ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num
      · refine hcase_bd (a := 60) (Mmax := 200) (xbd := 1) (p := 19) (q := 4) ?_
          (hM_eq ▸ by exact_mod_cast hM60.le) (hM_eq ▸ by exact_mod_cast hM200.le)
          ?_ ?_ ?_ ?_ ?_ ?_ <;> norm_num
    · have hlogM : (6 : ℝ) < Real.log (M / α) := by
        simpa using hlog_lb (a := 200) (p := 6) (q := 1) (by norm_num)
          (hM_eq ▸ by exact_mod_cast hM200) (by norm_num) (by norm_num)
      have hL3 : (6 : ℝ) ^ 3 ≤ (Real.log (M / α)) ^ 3 := pow_le_pow_left₀ (by norm_num) hlogM.le 3
      have hL4 : (3 / 20 : ℝ) * Real.log (M / α) ≤ (7 / 40 : ℝ) ^ 4 * (Real.log (M / α)) ^ 4 := by
        nlinarith [show (3 / 20 : ℝ) ≤ (7 / 40 : ℝ) ^ 4 * 6 ^ 3 by norm_num]
      have hX_le : X ≤ (7 / 40 : ℝ) * (α * Real.log (M / α)) :=
        le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) (hX4_Ml.trans
          ((mul_le_mul_of_nonneg_right ((by nlinarith : 4 * Ml ≤
            (3 / 20 : ℝ) * Real.log (M / α)).trans hL4) (pow_nonneg hα_pos.le 4)).trans_eq
            (by ring)))
      have hterm3 : (4 + 4 * kl) * X ≤ (402 / 100) * (7 / 40) * (α * Real.log (M / α)) :=
        (mul_le_mul h4k_le hX_le hX_nn (by norm_num)).trans_eq (by ring)
      nlinarith [show 4 * kl ≤ ((59 / 1000) / 6) * (α * Real.log (M / α)) by nlinarith,
        show 0 ≤ α * Real.log (M / α) by positivity]

/-- Analytic inequality establishing that the Regime B expected $\chi^2$ bound is at most
`deltaParam m (l * k) k`. -/
lemma chiSq_bound_le_deltaParam {m l k : ℕ} (hm : 2 ≤ m) (hk : 2 ≤ k)
    (hkl : (k : ℝ) ≤ Real.sqrt l / 10)
    (hreg : 2 * (m : ℝ) ^ k * Real.log (l + 1) < l * deltaParam m (l * k) k) :
    (m : ℝ) ^ k * (1 + (k : ℝ) / l) / l + 4 * (k : ℝ) / l +
        (4 + 4 * (k : ℝ) / l) * k * Real.sqrt ((m : ℝ) / l) ≤
      deltaParam m (l * k) k := by
  have h100 : 100 * k ^ 2 ≤ l := mul_sq_le_of_le_sqrt_div_ten hkl
  have hl400 : 400 ≤ l := by nlinarith [pow_le_pow_left₀ (by norm_num) hk 2]
  have hk1 : 1 ≤ k := by omega
  have hl0 : (0 : ℝ) < l := Nat.cast_pos.mpr (by omega)
  let M : ℝ := (m : ℝ) ^ k; let α : ℝ := permRadius l k
  have hα_pos : 0 < α := (permRadius_pos_and_lt_half hk hkl).1
  have hδ_eq : deltaParam m (l * k) k = α * Real.log (M / α) := by
    rw [deltaParam_def, alphaParam_mul_eq_permRadius l hk1]
  have hkl_div : (k : ℝ) / l ≤ 1 / 200 := (div_le_iff₀ hl0).mpr (by
    have h200 : 200 * k ≤ l := (by nlinarith : 200 * k ≤ 100 * k ^ 2).trans h100
    linarith [show (200 : ℝ) * k ≤ l by exact_mod_cast h200])
  have h2l_inv : 2 / (l : ℝ) ≤ 1 / 200 :=
    (div_le_iff₀ hl0).mpr (by linarith [show (400 : ℝ) ≤ l by exact_mod_cast hl400])
  have ht_lt : Real.sqrt ((k : ℝ) / l) < 71 / 1000 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by linarith)
  have hα_lt : α < 41 / 100 := by
    dsimp only [α]; rw [permRadius_def, Real.sqrt_lt' (by norm_num)]
    linarith [h2l_inv, show 4 * (k : ℝ) / l = 4 * ((k : ℝ) / l) by ring]
  have hlogl : 11 / 2 < Real.log ((l : ℝ) + 1) := div_lt_log_of_pow_lt (by positivity)
    (by norm_num) ((by norm_num : (2.7182818286 : ℝ) ^ 11 < 401 ^ 2).trans_le
      (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast (by omega : 401 ≤ l + 1)) 2))
  have hM_div_l : M / l < (α * Real.log (M / α)) / 11 := by
    have h1 : M / l < deltaParam m (l * k) k / (2 * Real.log ((l : ℝ) + 1)) := by
      rw [lt_div_iff₀ (by positivity), div_mul_eq_mul_div, div_lt_iff₀ hl0]; linarith [hreg]
    rw [← hδ_eq]; exact h1.trans (div_lt_div_of_pos_left
      (deltaParam_pos (by omega : 1 ≤ m) hk1 ((le_rpow_mul_iff_le_sqrt_div_ten hk1).mpr hkl))
      (by norm_num) (by linarith))
  have hterm1 : M * (1 + (k : ℝ) / l) / l < (201 / 2200 : ℝ) * (α * Real.log (M / α)) := by
    rw [mul_div_right_comm]; nlinarith [hM_div_l, show 0 ≤ M / l by positivity]
  have h2t_le : 2 * Real.sqrt ((k : ℝ) / l) ≤ α ^ 2 := by
    rw [show α = permRadius l k from rfl, permRadius_def, Real.sq_sqrt (by positivity)]
    linarith [show 0 ≤ 2 / (l : ℝ) + 4 * (k : ℝ) / l by positivity]
  have h4kl_eq : 4 * ((k : ℝ) / l) = (2 * Real.sqrt ((k : ℝ) / l)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; norm_num
  have hterm2 : 4 * ((k : ℝ) / l) < (59 / 1000 : ℝ) * α := by
    have : 4 * ((k : ℝ) / l) ≤ α ^ 2 * (142 / 1000) := by
      rw [h4kl_eq, sq]; exact mul_le_mul h2t_le (by linarith) (by positivity) (sq_nonneg α)
    nlinarith [show α ^ 2 < (41 / 100 : ℝ) * α by nlinarith]
  let X : ℝ := (k : ℝ) * Real.sqrt ((m : ℝ) / l)
  have hX4_le : ∀ {C : ℝ}, (k : ℝ) ^ 3 * (m : ℝ) ^ 2 / (4 * l) ≤ C → X ^ 4 ≤ C * α ^ 4 := by
    intro C hC
    have hα4 : 4 * ((k : ℝ) / l) ≤ α ^ 4 :=
      h4kl_eq ▸ (pow_le_pow_left₀ (by positivity) h2t_le 2).trans_eq (by ring)
    have hX4 : X ^ 4 = ((k : ℝ) ^ 3 * (m : ℝ) ^ 2 / (4 * l)) * (4 * ((k : ℝ) / l)) := by
      dsimp only [X]; rw [mul_pow, show Real.sqrt ((m : ℝ) / l) ^ 4 =
        (Real.sqrt ((m : ℝ) / l) ^ 2) ^ 2 by ring, Real.sq_sqrt (by positivity)]
      field_simp [hl0.ne']
    exact hX4 ▸ mul_le_mul hC hα4 (by positivity) ((by positivity :
      0 ≤ (k : ℝ) ^ 3 * (m : ℝ) ^ 2 / (4 * l)).trans hC)
  have hX_pow4_M200 : X ^ 4 ≤ (M / 200) * α ^ 4 := hX4_le <| by
    have hkm : (k : ℝ) * (m : ℝ) ^ 2 ≤ 2 * M := by
      dsimp only [M]; exact_mod_cast nat_mul_sq_le_two_pow hm hk
    rw [div_le_div_iff₀ (by positivity) (by norm_num),
      show (k : ℝ) ^ 3 * (m : ℝ) ^ 2 = (k : ℝ) ^ 2 * ((k : ℝ) * (m : ℝ) ^ 2) by ring]
    nlinarith [show 100 * (k : ℝ) ^ 2 ≤ l by exact_mod_cast h100, show 0 ≤ M by positivity]
  have hX_pow4_Ml : X ^ 4 ≤ 4 * (M / l) * α ^ 4 := hX4_le <|
    (show 4 * (M / l) = 16 * M / (4 * l) by ring) ▸ div_le_div_of_nonneg_right
      (by dsimp only [M]; exact_mod_cast nat_pow_three_mul_sq_le hm hk) (by positivity)
  rw [hδ_eq]
  exact le_of_eq_of_le (by dsimp only [X]; ring) (chiSq_bound_core hm hk (M := M) (α := α)
    (kl := (k : ℝ) / l) (X := X) (t1 := M * (1 + (k : ℝ) / l) / l) (Ml := M / l) rfl
    (by positivity) hα_pos hα_lt hkl_div hterm1 hM_div_l hterm2 (by positivity)
    hX_pow4_M200 hX_pow4_Ml)

/-- Relative entropy of any `W ∈ avgMarginalSet k Q` with respect to `Q^k` is bounded above by
its $\chi^2$ divergence against `Q^k`. -/
lemma klDiv_le_chiSq_of_avgMarginalSet [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {k : ℕ} (hk : 0 < k) {Q : ProbabilityMeasure A}
    {W : ProbabilityMeasure (Fin k → A)} (hW : W ∈ avgMarginalSet k Q) :
    klDiv (W : Measure (Fin k → A)) (Measure.pi fun _ : Fin k ↦ (Q : Measure A)) ≤
      ENNReal.ofReal
        (∑ a ∈ Finset.univ.filter (fun a : Fin k → A ↦
            0 < (Measure.pi fun _ : Fin k ↦ (Q : Measure A)).real {a}),
          ((W : Measure (Fin k → A)).real {a} -
              (Measure.pi fun _ : Fin k ↦ (Q : Measure A)).real {a}) ^ 2 /
            (Measure.pi fun _ : Fin k ↦ (Q : Measure A)).real {a}) := by
  classical
  let μ : Measure (Fin k → A) := (W : Measure (Fin k → A))
  let ν : Measure (Fin k → A) := Measure.pi fun _ : Fin k ↦ (Q : Measure A)
  have hac : μ ≪ ν := avgMarginalSet_ac_pi hk hW
  rw [klDiv_of_ac_of_integrable hac Integrable.of_finite, probReal_univ, probReal_univ,
    add_sub_cancel_right, integral_fintype (f := llr μ ν) (μ := μ) Integrable.of_finite]
  refine ENNReal.ofReal_le_ofReal ?_
  have hzero_of : ∀ x : Fin k → A, ¬ 0 < ν.real {x} → μ.real {x} = 0 ∧ ν.real {x} = 0 :=
    fun x hx ↦ let hv0 : ν.real {x} = 0 := le_antisymm (not_lt.mp hx) measureReal_nonneg
      ⟨by simp [measureReal_def, hac (by rwa [measureReal_def, ENNReal.toReal_eq_zero_iff,
          or_iff_left (measure_ne_top _ _)] at hv0 : ν {x} = 0)], hv0⟩
  let S : Finset (Fin k → A) := Finset.univ.filter (fun a : Fin k → A ↦ 0 < ν.real {a})
  have hdiff_zero : ∑ x ∈ S, (μ.real {x} - ν.real {x}) = 0 := by
    rw [Finset.sum_subset (s₁ := S) (Finset.filter_subset _ Finset.univ) fun x _ hx ↦ by
        obtain ⟨h1, h2⟩ := hzero_of x fun h ↦ hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩)
        rw [h1, h2, sub_self], Finset.sum_sub_distrib, sum_measureReal_singleton_eq_one μ,
      sum_measureReal_singleton_eq_one ν, sub_self]
  rw [← Finset.sum_subset (s₁ := S) (Finset.filter_subset _ Finset.univ) fun x _ hx ↦ by
    rw [(hzero_of x fun h ↦ hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h⟩)).1, zero_smul]]
  simp_rw [smul_eq_mul]
  have hterm_le : ∀ x ∈ S, μ.real {x} * llr μ ν x ≤
      (μ.real {x} - ν.real {x}) ^ 2 / ν.real {x} + (μ.real {x} - ν.real {x}) := fun x hx ↦ by
    have hv_pos : 0 < ν.real {x} := (Finset.mem_filter.mp hx).2
    have hν_ne : ν {x} ≠ 0 := fun h ↦ by simp [measureReal_def, h] at hv_pos
    rw [Measure.llr_eq_log_real_div_real_singleton μ ν x hν_ne (measure_ne_top _ _)]
    rcases eq_or_lt_of_le (measureReal_nonneg : 0 ≤ μ.real {x}) with hu0 | hu_pos
    · rw [← hu0, zero_mul, show (0 - ν.real {x}) ^ 2 / ν.real {x} + (0 - ν.real {x}) = 0 by
        field_simp [hv_pos.ne']; ring]
    · exact (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hu_pos hv_pos))
        hu_pos.le).trans_eq (by field_simp [hv_pos.ne']; ring)
  exact (Finset.sum_le_sum hterm_le).trans_eq
    (by rw [Finset.sum_add_distrib, hdiff_zero, add_zero])

/-- Regime B KL-divergence existence theorem: under `2 ≤ k ≤ √l / 10`, `2 ≤ |A|`, and the
Regime B condition `2 |A|^k \log(l + 1) < l \delta_{lk, k}`, there exists an $l$-type
$W \in E_k(Q)$ satisfying $D(W \Vert Q^k) \le \delta_{lk, k}$. -/
theorem exists_avgMarginalSet_type_klDiv_le_delta [Fintype A] [Nonempty A] [MeasurableSpace A]
    [MeasurableSingletonClass A] {l k : ℕ} [NeZero l] [NeZero k] (hk : 2 ≤ k)
    (hkl : (k : ℝ) ≤ Real.sqrt l / 10) (hm : 2 ≤ Fintype.card A)
    {Q : ProbabilityMeasure A}
    (hQ : ∃ x₀ : Fin (l * k) → A, empiricalMeasureOfFintype x₀ = Q)
    (hreg : 2 * (Fintype.card A : ℝ) ^ k * Real.log (l + 1) <
      l * deltaParam (Fintype.card A) (l * k) k) :
    ∃ W ∈ avgMarginalSet k Q ∩ Set.range (empiricalMeasureOfFintype : (Fin l → Fin k → A) → _),
      klDiv (W : Measure (Fin k → A)) (Measure.pi fun _ : Fin k ↦ (Q : Measure A)) ≤
        ENNReal.ofReal (deltaParam (Fintype.card A) (l * k) k) := by
  classical
  obtain ⟨x₀, rfl⟩ := hQ
  have hperm_lt : permRadius l k < 1 := (permRadius_pos_and_lt_half hk hkl).2.trans (by norm_num)
  obtain ⟨σ, hσ⟩ := exists_le_of_avg_le ((avg_chiSq_permBlockType_le (by omega) hperm_lt x₀).trans
    (chiSq_bound_le_deltaParam hm hk hkl hreg))
  have hmem := permBlockType_mem_avgMarginalSet l k x₀ σ
  exact ⟨permBlockType l k x₀ σ, ⟨hmem, ⟨permBlocks l k x₀ σ, rfl⟩⟩,
    (klDiv_le_chiSq_of_avgMarginalSet (by omega) hmem).trans (ENNReal.ofReal_le_ofReal hσ)⟩

end RegimeB

end Papers.arxiv_2204_05033
